import java.io.StringReader;
import java.math.BigDecimal;
import java.nio.file.Path;
import java.util.List;
import javax.xml.parsers.DocumentBuilderFactory;

import io.jenetics.jpx.CodecVerification;
import io.jenetics.jpx.CoreVerification;
import io.jenetics.jpx.Filters;
import io.jenetics.jpx.GPX;
import io.jenetics.jpx.Longitude;
import io.jenetics.jpx.Track;
import io.jenetics.jpx.TrackSegment;
import io.jenetics.jpx.VerificationReport;
import io.jenetics.jpx.WayPoint;

import org.w3c.dom.Element;
import org.xml.sax.InputSource;

final class JpxVerification {
    public static void main(String[] args) {
        require(args.length == 1 || args.length == 2 && args[1].equals("--findings-only"),
            "Usage: JpxVerification FIXTURES [--findings-only]");
        final var report = new VerificationReport(args.length == 2);
        report.section("Builders and filters", () -> {
            CoreVerification.run(Path.of(args[0]), report);
            checkFilters(report);
        });
        report.section("Longitude and GPX rounding", () -> checkLongitude(report));
        report.section("Values, units and timestamps", () -> ValuesVerification.run(report));
        report.section("Geometry and location formats", () -> GeomFormatVerification.run(report));
        report.section("XML and serialization", () -> CodecVerification.run(report));
        if (!report.finish()) {
            System.exit(1);
        }
    }

    private static void checkFilters(VerificationReport report) {
        final var a = WayPoint.of(10, 20);
        final var b = WayPoint.of(30, 40);
        final var first = TrackSegment.of(List.of(a));
        final var empty = TrackSegment.of(List.of());
        final var last = TrackSegment.of(List.of(b, a));
        final var segments = List.of(first, empty, last);

        require(Filters.mergeSegments(List.of()).equals(List.of(empty)),
            "mergeSegments must return one empty segment for empty input");
        require(Filters.mergeSegments(segments).equals(List.of(TrackSegment.of(List.of(a, b, a)))),
            "mergeSegments changed point order or duplicates");
        report.passed("mergeSegments preserves waypoint order and returns one segment");

        final var firstTrack = Track.builder().name("first").type("cycling")
            .segments(List.of(first, empty)).build();
        final var secondTrack = Track.builder().name("second").segments(List.of(last)).build();
        final var tracks = List.of(firstTrack, secondTrack);
        require(firstTrack.getType().orElseThrow().equals("cycling"), "The source track has no type");
        final var merged = Filters.mergeTracks(tracks).getFirst();
        final var fullyMerged = Filters.fullyMergeTracks(tracks).getFirst();
        require(merged.getSegments().equals(segments) && merged.getName().equals(firstTrack.getName()),
            "mergeTracks changed segment order or name");
        require(fullyMerged.getSegments().equals(List.of(TrackSegment.of(List.of(a, b, a)))) &&
                fullyMerged.getName().equals(firstTrack.getName()),
            "fullyMergeTracks changed the merged points or name");
        report.witness("mergeTracks drops the first track's type", () -> merged.getType().isEmpty());
        report.witness("fullyMergeTracks drops the first track's type", () -> fullyMerged.getType().isEmpty());
        report.witness("mergeTracks returns zero tracks for empty input",
            () -> Filters.mergeTracks(List.of()).isEmpty());
        report.witness("fullyMergeTracks returns zero tracks for empty input",
            () -> Filters.fullyMergeTracks(List.of()).isEmpty());
    }

    private static void checkLongitude(VerificationReport report) {
        final var inputs = new double[] {
            Double.NEGATIVE_INFINITY, Math.nextDown(-180.0), -180.0, Math.nextUp(-180.0),
            -0.0, 0.0, Math.nextDown(180.0), Math.nextUp(180.0),
            Double.POSITIVE_INFINITY, Double.NaN, Double.longBitsToDouble(0xfff0000000000001L)
        };
        for (final double value : inputs) {
            final boolean inGpxRange = -180.0 <= value && value < 180.0;
            require(javaAccepts(value) == inGpxRange,
                "Unexpected longitude acceptance for " + Double.toHexString(value));
        }
        report.passed("Longitude boundary controls agree with the GPX 1.1 range");
        report.witness("Longitude.ofDegrees(180) accepts the GPX 1.1 exclusive upper bound",
            () -> javaAccepts(180.0));
        report.witness("GPX 1.1 writer emits an out-of-range longitude for the double just below 180",
            () -> !inGpxDecimalRange(new BigDecimal(writeLongitude(Math.nextDown(180.0)))));
    }

    private static boolean javaAccepts(double value) {
        try {
            final double longitude = Longitude.ofDegrees(value).toDegrees();
            require(Double.doubleToRawLongBits(longitude) == Double.doubleToRawLongBits(value),
                "Longitude.ofDegrees changed the accepted value");
            return true;
        } catch (IllegalArgumentException e) {
            return false;
        }
    }

    private static boolean inGpxDecimalRange(BigDecimal value) {
        return value.compareTo(BigDecimal.valueOf(-180)) >= 0 &&
            value.compareTo(BigDecimal.valueOf(180)) < 0;
    }

    private static String writeLongitude(double longitude) throws Exception {
        final var gpx = GPX.builder().version(GPX.Version.V11)
            .addWayPoint(WayPoint.of(0, longitude))
            .build();
        final var xml = GPX.Writer.DEFAULT.toString(gpx);
        final var document = DocumentBuilderFactory.newNSInstance().newDocumentBuilder()
            .parse(new InputSource(new StringReader(xml)));
        final var waypoint = (Element) document
            .getElementsByTagNameNS("http://www.topografix.com/GPX/1/1", "wpt").item(0);
        return waypoint.getAttribute("lon");
    }

    private static void require(boolean condition, String message) {
        if (!condition) {
            throw new AssertionError(message);
        }
    }
}
