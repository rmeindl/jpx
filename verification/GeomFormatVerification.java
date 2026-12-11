import static io.jenetics.jpx.VerificationReport.throwsType;

import java.lang.reflect.Method;
import java.text.ParsePosition;
import java.util.List;

import io.jenetics.jpx.Latitude;
import io.jenetics.jpx.Length;
import io.jenetics.jpx.Longitude;
import io.jenetics.jpx.Point;
import io.jenetics.jpx.VerificationReport;
import io.jenetics.jpx.WayPoint;
import io.jenetics.jpx.format.FormatterException;
import io.jenetics.jpx.format.Location;
import io.jenetics.jpx.format.LocationFormatter;
import io.jenetics.jpx.format.ParseException;
import io.jenetics.jpx.geom.Ellipsoid;
import io.jenetics.jpx.geom.Geoid;

final class GeomFormatVerification {
    static void run(VerificationReport report) throws ReflectiveOperationException {
        checkGeometry(report);
        checkLocationFormat(report);
    }

    private static void checkGeometry(VerificationReport report) throws ReflectiveOperationException {
        final Point origin = WayPoint.of(0, 0);
        final Point east = WayPoint.of(0, 1);
        final Point north = WayPoint.of(1, 1);
        for (final Geoid geoid : List.of(Geoid.WGS84, Geoid.IERS_1989, Geoid.IERS_2003)) {
            require(geoid.distance(origin, origin).doubleValue() == 0, "Coincident distance is nonzero");
            final double measured = geoid.distance(origin, east).doubleValue();
            final double expected = geoid.ellipsoid().A() * Math.PI / 180;
            require(close(measured, expected, 0.001), "Equatorial arc differs by more than 1 mm");
            require(close(measured, geoid.distance(east, origin).doubleValue(), 0.001),
                "Equatorial distance is asymmetric");
        }
        require(Geoid.DEFAULT.ellipsoid().equals(Ellipsoid.DEFAULT), "Default ellipsoid changed");
        requireThrows(ArithmeticException.class,
            () -> Geoid.WGS84.distance(WayPoint.of(0, -90), WayPoint.of(0, 90)));

        final List<Point> path = List.of(origin, east, north, east);
        final Geoid geoid = Geoid.WGS84;
        double expectedPath = 0;
        for (int i = 1; i < path.size(); ++i) {
            expectedPath += geoid.distance(path.get(i - 1), path.get(i)).doubleValue();
        }
        final double expectedTour = expectedPath + geoid.distance(path.getLast(), path.getFirst()).doubleValue();
        require(close(path.stream().collect(geoid.toPathLength()).doubleValue(), expectedPath, 0.001),
            "Path collector did not add each adjacent edge");
        require(close(path.stream().collect(geoid.toTourLength()).doubleValue(), expectedTour, 0.001),
            "Tour collector did not add the closing edge");
        for (final List<Point> emptyOrSingle : List.of(List.<Point>of(), List.of(origin))) {
            final String size = emptyOrSingle.isEmpty() ? "an empty" : "a singleton";
            report.witness("Geoid path collector accepts " + size + " parallel stream",
                () -> !throwsType(UnsupportedOperationException.class,
                    () -> emptyOrSingle.parallelStream().collect(geoid.toPathLength())));
            report.witness("Geoid tour collector accepts " + size + " parallel stream",
                () -> !throwsType(UnsupportedOperationException.class,
                    () -> emptyOrSingle.parallelStream().collect(geoid.toTourLength())));
        }
        requireThrows(UnsupportedOperationException.class,
            () -> path.parallelStream().collect(geoid.toPathLength()));
        requireThrows(UnsupportedOperationException.class,
            () -> path.parallelStream().collect(geoid.toTourLength()));

        checkNumerics(report);
        report.passed("Reference distances, path and tour order, and numerical controls");
    }

    private static void checkNumerics(VerificationReport report) throws ReflectiveOperationException {
        final Method equal = declaredGeometryMethod("MathUtils", "equal", double.class, double.class, int.class);
        require((boolean) equal.invoke(null, -0.0, 0.0, 0), "ULP comparison splits signed zeros");
        require(!(boolean) equal.invoke(null, -Double.MIN_VALUE, Double.MIN_VALUE, 1),
            "The two-ULP gap was accepted with a one-ULP tolerance");
        require((boolean) equal.invoke(null, Double.MIN_VALUE, -Double.MIN_VALUE, 2),
            "The inclusive two-ULP boundary was rejected");
        require((boolean) equal.invoke(null, Double.MAX_VALUE, Double.POSITIVE_INFINITY, 1),
            "ULP comparison no longer accepts adjacent infinity");
        require(!(boolean) equal.invoke(null, Double.NaN, Double.NaN, 0), "NaN was treated as equal");

        final Method sum = declaredGeometryMethod("DoubleAdder", "sum", double[].class);
        require((double) sum.invoke(null, new double[] { -1e16, 1, 1, 1e16 }) == 2,
            "Compensated sum lost the two unit increments");
        require((double) sum.invoke(null, new double[] { 1, Double.POSITIVE_INFINITY }) ==
            Double.POSITIVE_INFINITY, "Compensated sum did not preserve an infinite simple sum");
        require(Double.isNaN((double) sum.invoke(null, new double[] {
            Double.NEGATIVE_INFINITY, Double.POSITIVE_INFINITY
        })), "Opposing infinities did not produce NaN");

        final Class<?> adder = sum.getDeclaringClass();
        final var constructor = adder.getDeclaredConstructor();
        constructor.setAccessible(true);
        final Number first = (Number) constructor.newInstance();
        final Number second = (Number) constructor.newInstance();
        final Method add = declaredGeometryMethod("DoubleAdder", "add", double.class);
        final Method combine = declaredGeometryMethod("DoubleAdder", "combine", adder);
        final Method set = declaredGeometryMethod("DoubleAdder", "set", adder);
        final Method compare = declaredGeometryMethod("DoubleAdder", "compareTo", adder);
        add.invoke(first, 9.0);
        add.invoke(second, 3.0);
        require(combine.invoke(first, second) == first && first.doubleValue() == 12,
            "Combining accumulators changed the total");
        require((int) compare.invoke(first, second) > 0 && !first.equals(second),
            "Distinct accumulators compared equal");
        require(set.invoke(second, first) == second && second.equals(first)
                && second.hashCode() == first.hashCode() && !second.equals("12"),
            "Copying and comparing accumulators changed their numeric equality");
        report.witness("DoubleAdder.set(this) resets a nonzero accumulator", () -> {
            set.invoke(second, second);
            return second.doubleValue() == 0;
        });
    }

    private static Method declaredGeometryMethod(String owner, String name, Class<?>... types)
        throws ReflectiveOperationException
    {
        final Class<?> type = Class.forName("io.jenetics.jpx.geom." + owner);
        final Method method = type.getDeclaredMethod(name, types);
        method.setAccessible(true);
        return method;
    }

    private static void checkLocationFormat(VerificationReport report) {
        final Latitude latitude = Latitude.ofDegrees(-0.5);
        final Longitude longitude = Longitude.ofDegrees(-0.5);
        final Length elevation = Length.of(12.5, Length.Unit.METER);
        require(Location.of(latitude).toPoint().isEmpty(), "Latitude-only location produced a point");
        require(Location.of(longitude).toPoint().isEmpty(), "Longitude-only location produced a point");
        final Location location = Location.of(latitude, longitude, elevation);
        require(Location.of(location.toPoint().orElseThrow()).equals(location), "Location projection lost values");
        require(Location.of(latitude, longitude).toPoint().orElseThrow().getElevation().isEmpty(),
            "An absent elevation was replaced while creating a point");
        require(!location.equals(null)
                && !location.equals(Location.of(Latitude.ofDegrees(0), longitude, elevation))
                && !location.equals(Location.of(latitude, Longitude.ofDegrees(0), elevation))
                && !location.equals(Location.of(latitude, longitude)),
            "Location equality ignored a field");

        for (final var formatter : List.of(LocationFormatter.ISO_LAT_MEDIUM, LocationFormatter.ISO_LAT_LONG)) {
            final String style = formatter == LocationFormatter.ISO_LAT_MEDIUM ? "medium" : "long";
            report.witness("ISO " + style + " latitude round-trip flips -0.5 to +0.5",
                () -> formatter.parse(formatter.format(latitude)).latitude().orElseThrow().toDegrees() == 0.5);
        }
        for (final var formatter : List.of(LocationFormatter.ISO_LON_MEDIUM, LocationFormatter.ISO_LON_LONG)) {
            final String style = formatter == LocationFormatter.ISO_LON_MEDIUM ? "medium" : "long";
            report.witness("ISO " + style + " longitude round-trip flips -0.5 to +0.5",
                () -> formatter.parse(formatter.format(longitude)).longitude().orElseThrow().toDegrees() == 0.5);
        }
        requireRoundTrip(LocationFormatter.ISO_HUMAN_LONG, location);
        requireRoundTrip(LocationFormatter.ISO_SHORT,
            Location.of(latitude, longitude, Length.of(12, Length.Unit.METER)));
        requireRoundTrip(LocationFormatter.ISO_MEDIUM,
            Location.of(Latitude.ofDegrees(-1.5), Longitude.ofDegrees(30.5), elevation));
        requireRoundTrip(LocationFormatter.ISO_LONG,
            Location.of(Latitude.ofDegrees(-1.5), Longitude.ofDegrees(30.5), elevation));

        final LocationFormatter optionalElevation = LocationFormatter.ofPattern("D[ E]");
        final Latitude twelve = Latitude.ofDegrees(12);
        require(optionalElevation.format(twelve).equals("12"), "Incomplete optional group emitted text");
        require(optionalElevation.parse("12 34").elevation().orElseThrow().doubleValue() == 34,
            "Present optional elevation was lost");
        requireThrows(FormatterException.class, () -> LocationFormatter.ofPattern("D E").format(twelve));
        final ParsePosition position = new ParsePosition(0);
        require(optionalElevation.parse("12 trailing", position).elevation().isEmpty()
                && position.getIndex() == 2 && position.getErrorIndex() == -1,
            "Failed optional group did not restore the cursor and error index");

        final LocationFormatter trailingLiteral = LocationFormatter.ofPattern("DD'end'");
        require(trailingLiteral.format(twelve).equals("12end"), "Required literal did not format");
        report.witness("Location parser accepts input missing a required trailing literal",
            () -> !throwsType(ParseException.class, () -> trailingLiteral.parse("12")));
        requireThrows(ParseException.class, () -> trailingLiteral.parse("12bad"));
        report.witness("Location formatter clips the quoted literal END to ND",
            () -> LocationFormatter.ofPattern("DD'END'").format(twelve).equals("12ND"));
        for (final String pattern : List.of("D[+ddd]", "D[X]")) {
            report.witness("Missing optional field throws an index error for " + pattern,
                () -> throwsType(IndexOutOfBoundsException.class, () -> LocationFormatter.ofPattern(pattern).parse("12")));
        }
        requireThrows(IllegalArgumentException.class, () -> LocationFormatter.ofPattern("M"));
        report.witness("Optional minutes bypass the degree-before-minutes check",
            () -> !throwsType(IllegalArgumentException.class, () -> LocationFormatter.ofPattern("[M]")));
        for (final String invalid : List.of("d.d:mm", "+DX", "+dx", "D M.MM S", "D D", "d d", "E E",
            "D[M", "D]", "D[[M]]", "D'letter"))
        {
            requireThrows(IllegalArgumentException.class, () -> LocationFormatter.ofPattern(invalid));
        }
        final double nearDegree = 12 + 59.0 / 60 + 59.999 / 3600;
        report.witness("Rounded seconds reach 60 without carrying to minutes",
            () -> LocationFormatter.ISO_LAT_LONG.format(Latitude.ofDegrees(nearDegree)).equals("+125960.00"));
        report.passed("Location projection, valid format round-trips, optional fields, and malformed patterns");
    }

    private static void requireRoundTrip(LocationFormatter formatter, Location expected) {
        final String text = formatter.format(expected);
        require(formatter.parse(text).equals(expected), "Location round trip failed for " + text);
    }

    private static boolean close(double actual, double expected, double tolerance) {
        return Math.abs(actual - expected) <= tolerance;
    }

    private static void requireThrows(Class<? extends RuntimeException> type, Runnable action) {
        try {
            action.run();
        } catch (RuntimeException e) {
            if (type.isInstance(e)) {
                return;
            }
            throw new AssertionError("Expected " + type.getSimpleName() + ", got " + e, e);
        }
        throw new AssertionError("Expected " + type.getSimpleName());
    }

    private static void require(boolean condition, String detail) {
        if (!condition) {
            throw new AssertionError(detail);
        }
    }
}

