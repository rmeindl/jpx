package io.jenetics.jpx;

import java.io.ByteArrayInputStream;
import java.io.ByteArrayOutputStream;
import java.io.DataInputStream;
import java.io.DataOutputStream;
import java.nio.file.Files;
import java.nio.file.Path;
import java.time.Duration;
import java.time.Instant;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.Optional;
import java.util.function.Consumer;
import java.util.function.Function;
import java.util.function.IntFunction;
import java.util.function.ToIntFunction;

import javax.xml.parsers.DocumentBuilderFactory;

public final class CoreVerification {
    private CoreVerification() {
    }

    public static void run(Path fixtures, VerificationReport report) throws Exception {
        checkModelCases(fixtures, report);
        checkAliasing(report);
        checkEmptyClassification(report);
        checkBuilderSnapshots();
        checkListViewsAndEquality();
        checkDaySplitting();
        report.passed("Builder snapshots, list equality, metadata, waypoints, and UTC grouping");
        checkWayPointPresence(report);
    }

    private static void checkModelCases(Path fixtures, VerificationReport report) throws Exception {
        int pipelines = 0;
        int segmentOperations = 0;
        for (final String line : Files.readAllLines(fixtures)) {
            final String[] fields = line.split("\t", -1);
            require(fields.length == 3, "Malformed Lean fixture " + line);
            switch (fields[0]) {
                case "pipeline" -> {
                    checkPipeline(decodePoints(fields[1]), decodePoints(fields[2]));
                    ++pipelines;
                }
                case "merge", "clean" -> {
                    final var input = decodeSegments(fields[1]);
                    final var expected = decodeSegments(fields[2]);
                    final var segments = input.stream().map(CoreVerification::segment).toList();
                    final var actual = fields[0].equals("merge")
                        ? Filters.mergeSegments(segments)
                        : Filters.nonEmptySegments(segments);
                    require(actual.stream().map(CoreVerification::segmentIds).toList().equals(expected),
                        "Unexpected " + fields[0] + " result for " + input);
                    ++segmentOperations;
                }
                default -> throw new AssertionError("Unknown fixture operation " + fields[0]);
            }
        }
        require(pipelines == 40 && segmentOperations == 366, "Lean fixture set is incomplete");
        report.passed("%d pipeline checks and %d segment checks agree with Lean"
            .formatted(6 * pipelines, segmentOperations));
    }

    private static void checkPipeline(List<Integer> input, List<Integer> expected) {
        final var points = input.stream().map(CoreVerification::point).toList();
        final var segments = input.stream().map(CoreVerification::taggedSegment).toList();
        final var routes = input.stream().map(CoreVerification::route).toList();
        final var tracks = input.stream().map(CoreVerification::track).toList();

        final var route = pipeline(Route.builder().points(points), CoreVerification::point,
            CoreVerification::pointId);
        final var segment = pipeline(TrackSegment.builder().points(points), CoreVerification::point,
            CoreVerification::pointId);
        final var track = pipeline(Track.builder().segments(segments), CoreVerification::taggedSegment,
            CoreVerification::segmentId);
        final var gpx = GPX.builder().wayPoints(points).routes(routes).tracks(tracks);
        pipeline(gpx.wayPointFilter(), CoreVerification::point, CoreVerification::pointId);
        pipeline(gpx.routeFilter(), CoreVerification::route, CoreVerification::routeId);
        pipeline(gpx.trackFilter(), CoreVerification::track, CoreVerification::trackId);
        final var output = gpx.build();
        final String context = " for Lean pipeline input " + input;
        require(route.points().map(CoreVerification::pointId).toList().equals(expected),
            "Route pipeline" + context);
        require(segmentIds(segment).equals(expected), "TrackSegment pipeline" + context);
        require(track.segments().map(CoreVerification::segmentId).toList().equals(expected),
            "Track pipeline" + context);
        require(output.wayPoints().map(CoreVerification::pointId).toList().equals(expected),
            "GPX waypoint pipeline" + context);
        require(output.routes().map(CoreVerification::routeId).toList().equals(expected),
            "GPX route pipeline" + context);
        require(output.tracks().map(CoreVerification::trackId).toList().equals(expected),
            "GPX track pipeline" + context);
    }

    private static <T, R> R pipeline(Filter<T, R> filter, IntFunction<T> element, ToIntFunction<T> id) {
        return filter
            .filter(value -> id.applyAsInt(value) % 2 == 0)
            .map(value -> element.apply(id.applyAsInt(value) + 1))
            .flatMap(value -> List.of(value, element.apply(id.applyAsInt(value) + 3)))
            .listMap(values -> List.copyOf(values.reversed()))
            .build();
    }

    private static void checkAliasing(VerificationReport report) {
        final var points = List.of(point(1), point(2));
        final var segments = List.of(TrackSegment.of(points));
        final var gpx = GPX.builder().wayPoints(points).routes(List.of(route(1))).tracks(List.of(track(1)));
        gpx.wayPointFilter().listMap(Function.identity()).build();
        gpx.routeFilter().listMap(Function.identity()).build();
        gpx.trackFilter().listMap(Function.identity()).build();
        final var mapped = gpx.build();
        report.witness("listMap(identity) clears GPX waypoints", () -> mapped.getWayPoints().isEmpty());
        report.witness("listMap(identity) clears GPX routes", () -> mapped.getRoutes().isEmpty());
        report.witness("listMap(identity) clears GPX tracks", () -> mapped.getTracks().isEmpty());
        report.witness("listMap(identity) clears route points",
            () -> Route.builder().points(points).listMap(Function.identity()).build().getPoints().isEmpty());
        report.witness("listMap(identity) clears segment points",
            () -> TrackSegment.builder().points(points).listMap(Function.identity()).build().getPoints().isEmpty());
        report.witness("listMap(identity) clears track segments",
            () -> Track.builder().segments(segments).listMap(Function.identity()).build().getSegments().isEmpty());

        final var builder = Route.builder().points(points);
        final var live = builder.points();
        expect(NullPointerException.class, () -> live.add(null));
        expect(NullPointerException.class, () -> live.listIterator().add(null));
        expect(NullPointerException.class, () -> builder.points(Arrays.asList(point(0), null)));
        require(live.equals(points), "A rejected replacement changed the existing points");
        report.witness("Builder list replaceAll admits null despite add rejecting it", () -> {
            VerificationReport.throwsType(NullPointerException.class, () -> live.replaceAll(ignored -> null));
            return live.stream().anyMatch(point -> point == null);
        });
    }

    private static void checkEmptyClassification(VerificationReport report) {
        final var route = Route.builder().type("cycling").build();
        final var track = Track.builder().type("cycling").build();
        require(route.getType().orElseThrow().equals("cycling") && track.getType().orElseThrow().equals("cycling"),
            "The source route and track must have a type");
        report.witness("Type-only route counts as empty", route::isEmpty);
        report.witness("Type-only track counts as empty", track::isEmpty);
        report.witness("Route.toBuilder drops the type", () -> route.toBuilder().build().getType().isEmpty());
        report.witness("Track.toBuilder drops the type", () -> track.toBuilder().build().getType().isEmpty());
        final var namedTrack = Track.builder().name("named").type("cycling").build();
        final var input = GPX.builder().addRoute(route).addTrack(track).addTrack(namedTrack).build();
        final var clean = Filters.nonEmptyGPX(input);
        report.witness("GPX cleanup removes a type-only route", () -> clean.getRoutes().isEmpty());
        report.witness("GPX cleanup removes a type-only track",
            () -> clean.tracks().noneMatch(entry -> entry.getName().isEmpty()));
        report.witness("GPX cleanup drops the type of a retained track", () -> clean.tracks()
            .filter(entry -> entry.getName().equals(namedTrack.getName())).findFirst().orElseThrow()
            .getType().isEmpty());
    }

    private static void checkBuilderSnapshots() {
        final var source = new ArrayList<>(List.of(point(2), point(1), point(2)));
        final var builder = Route.builder().points(source);
        source.clear();
        final var route = builder.build();
        builder.points().clear();
        require(route.points().map(CoreVerification::pointId).toList().equals(List.of(2, 1, 2)),
            "Route did not snapshot its input and builder lists");
        expect(UnsupportedOperationException.class, () -> route.getPoints().add(point(0)));

        final var emptyMetadata = Metadata.builder().build();
        require(emptyMetadata.isEmpty() && GPX.builder().metadata(emptyMetadata).build().getMetadata().isEmpty(),
            "GPX retained empty metadata");
        final var populatedMetadata = Metadata.builder().name("name").build();
        final var gpx = GPX.builder().metadata(populatedMetadata).addWayPoint(point(1)).build();
        final var cleaned = Filters.nonEmptyGPX(gpx);
        require(cleaned.getMetadata().orElseThrow().equals(populatedMetadata),
            "GPX cleanup changed populated metadata");
        require(cleaned.getWayPoints().equals(gpx.getWayPoints()), "GPX cleanup changed standalone points");

        expect(IllegalStateException.class, () -> WayPoint.builder().lat(10).build());
        expect(IllegalStateException.class, () -> WayPoint.builder().lon(20).build());
        final var time = Instant.ofEpochSecond(-1);
        final Point plain = new Point() {
            @Override
            public Latitude getLatitude() {
                return Latitude.ofDegrees(10);
            }

            @Override
            public Longitude getLongitude() {
                return Longitude.ofDegrees(20);
            }

            @Override
            public Optional<Instant> getTime() {
                return Optional.of(time);
            }
        };
        final var waypoint = WayPoint.of(plain);
        require(waypoint.getLatitude().equals(plain.getLatitude()) &&
                waypoint.getLongitude().equals(plain.getLongitude()) && waypoint.getTime().equals(plain.getTime()),
            "WayPoint.of(Point) did not preserve coordinates and time");
        require(waypoint.toBuilder().build().equals(waypoint), "WayPoint builder copy changed the point");
        require(plain.distance(waypoint).doubleValue() == 0.0, "Point.distance did not use the same coordinates");
    }

    private static void checkListViewsAndEquality() {
        final var first = point(1);
        final var second = point(2);
        final var route = Route.builder().points(List.of(first, second));
        final var view = route.points();
        final var iterator = view.iterator();
        require(iterator.hasNext() && iterator.next().equals(first), "Iterator changed builder order");
        iterator.remove();
        final var remaining = new ArrayList<WayPoint>();
        iterator.forEachRemaining(remaining::add);
        require(remaining.equals(List.of(second)), "Iterator did not visit the remaining point");
        final var editing = view.listIterator(view.size());
        require(editing.hasPrevious() && editing.previousIndex() == 0 && editing.nextIndex() == 1,
            "Builder list iterator has inconsistent cursor indices");
        require(editing.previous().equals(second) && editing.hasNext() && editing.next().equals(second),
            "Builder list iterator changed the point");
        editing.set(first);
        editing.add(second);
        require(view.equals(List.of(first, second)), "Builder list iterator changes were lost");
        editing.previous();
        editing.remove();
        view.subList(0, 1).add(second);
        require(route.build().getPoints().equals(List.of(first, second)),
            "Builder sublist was detached from the builder");

        final var a = Link.of("https://example.test/a");
        final var b = Link.of("https://example.test/b");
        final var original = Route.builder().points(List.of(first, second)).links(List.of(a, b, a)).build();
        final var linkPermutation = original.toBuilder().links(List.of(a, a, b)).build();
        final var linkMultiplicity = original.toBuilder().links(List.of(a, b, b)).build();
        final var pointPermutation = original.toBuilder().points(List.of(second, first)).build();
        require(original.equals(linkPermutation) && original.hashCode() == linkPermutation.hashCode(),
            "Reordering links changed equality or hash code");
        require(!original.equals(linkMultiplicity), "Link equality ignored duplicate counts");
        require(!original.equals(pointPermutation), "Route equality ignored point order");
    }

    private static void checkDaySplitting() {
        final var before = point(1).toBuilder().time(Instant.ofEpochSecond(-1)).build();
        final var midnight = point(2).toBuilder().time(Instant.EPOCH).build();
        final var after = point(3).toBuilder().time(Instant.ofEpochSecond(1)).build();
        final var missing = point(4);
        final var input = TrackSegment.of(List.of(after, before, midnight, missing));
        final var expected = List.of(List.of(4), List.of(1), List.of(3, 2));
        require(Filters.splitByDay(input).stream().map(CoreVerification::segmentIds).toList().equals(expected),
            "Segment UTC day grouping changed key order or within-day order");
        final var track = Track.builder().segments(List.of(TrackSegment.of(List.of(after)),
            TrackSegment.of(List.of(before, midnight, missing)))).build();
        require(Filters.splitByDay(track).stream().map(day -> segmentIds(day.getSegments().getFirst()))
                .toList().equals(expected),
            "Track UTC day grouping changed key order or within-day order");
    }

    private static void checkWayPointPresence(VerificationReport report) throws Exception {
        final var extensions = DocumentBuilderFactory.newNSInstance().newDocumentBuilder().newDocument();
        final var root = extensions.createElement("extensions");
        final var child = extensions.createElementNS("urn:jpx:verification", "audit:marker");
        child.setTextContent("payload");
        root.appendChild(child);
        extensions.appendChild(root);

        final List<Consumer<WayPoint.Builder>> fields = List.of(
            builder -> builder.ele(12.5),
            builder -> builder.speed(3.0),
            builder -> builder.time(Instant.ofEpochSecond(-1, 123_456_789)),
            builder -> builder.magvar(24.5),
            builder -> builder.geoidheight(-4.5),
            builder -> builder.name("waypoint"),
            builder -> builder.cmt("comment"),
            builder -> builder.desc("description"),
            builder -> builder.src("source"),
            builder -> builder.addLink("https://example.test/point"),
            builder -> builder.sym("symbol"),
            builder -> builder.type("survey"),
            builder -> builder.fix(Fix.DIM_3),
            builder -> builder.sat(7),
            builder -> builder.hdop(1.25),
            builder -> builder.vdop(2.5),
            builder -> builder.pdop(3.75),
            builder -> builder.ageofdgpsdata(Duration.ofMillis(1250)),
            builder -> builder.dgpsid(52),
            builder -> builder.course(145.5),
            builder -> builder.extensions(extensions)
        );

        final var masks = new ArrayList<Integer>();
        masks.add(0);
        for (int first = 0; first < fields.size(); ++first) {
            masks.add(1 << first);
            for (int second = first + 1; second < fields.size(); ++second) {
                masks.add((1 << first) | (1 << second));
            }
        }
        masks.add((1 << fields.size()) - 1);

        for (final int mask : masks) {
            final var builder = WayPoint.builder().lat(11.25).lon(-22.5);
            for (int bit = 0; bit < fields.size(); ++bit) {
                if ((mask & (1 << bit)) != 0) {
                    fields.get(bit).accept(builder);
                }
            }
            final var original = builder.build();
            final var bytes = new ByteArrayOutputStream();
            try (final var out = new DataOutputStream(bytes)) {
                original.write(out);
            }
            final var payload = bytes.toByteArray();
            try (final var in = new DataInputStream(new ByteArrayInputStream(payload))) {
                require(in.readInt() == mask, "Incorrect waypoint presence mask " + mask);
            }
            try (final var in = new DataInputStream(new ByteArrayInputStream(payload))) {
                final var decoded = WayPoint.read(in);
                require(in.read() == -1 && original.equals(decoded),
                    "Waypoint binary round-trip failed for presence mask " + mask);
                require(original.getExtensions().isPresent() == decoded.getExtensions().isPresent(),
                    "Waypoint extension presence changed for mask " + mask);
                decoded.getExtensions().ifPresent(document -> require(
                    document.getElementsByTagNameNS("urn:jpx:verification", "marker").item(0)
                        .getTextContent().equals("payload"),
                    "Waypoint extension payload changed"));
            }
        }
        report.passed("Waypoint binary codec preserved %d optional-field masks".formatted(masks.size()));
    }

    private static WayPoint point(int id) {
        return WayPoint.of(id, 0);
    }

    private static int pointId(WayPoint point) {
        return point.getLatitude().intValue();
    }

    private static TrackSegment segment(List<Integer> ids) {
        return TrackSegment.of(ids.stream().map(CoreVerification::point).toList());
    }

    private static TrackSegment taggedSegment(int id) {
        return TrackSegment.of(List.of(point(id)));
    }

    private static List<Integer> segmentIds(TrackSegment segment) {
        return segment.points().map(CoreVerification::pointId).toList();
    }

    private static int segmentId(TrackSegment segment) {
        return pointId(segment.getPoints().getFirst());
    }

    private static Route route(int id) {
        return Route.builder().name(Integer.toString(id)).build();
    }

    private static int routeId(Route route) {
        return Integer.parseInt(route.getName().orElseThrow());
    }

    private static Track track(int id) {
        return Track.builder().name(Integer.toString(id)).build();
    }

    private static int trackId(Track track) {
        return Integer.parseInt(track.getName().orElseThrow());
    }

    private static List<Integer> decodePoints(String input) {
        return input.equals("-") ? List.of() : Arrays.stream(input.split(",")).map(Integer::parseInt).toList();
    }

    private static List<List<Integer>> decodeSegments(String input) {
        return input.isEmpty() ? List.of() : Arrays.stream(input.split(";")).map(CoreVerification::decodePoints)
            .toList();
    }

    private static void expect(Class<? extends RuntimeException> type, Runnable action) {
        try {
            action.run();
        } catch (RuntimeException error) {
            if (type.isInstance(error)) {
                return;
            }
            throw error;
        }
        throw new AssertionError("Expected " + type.getSimpleName());
    }

    private static void require(boolean condition, String detail) {
        if (!condition) {
            throw new AssertionError(detail);
        }
    }
}
