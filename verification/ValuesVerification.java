import static io.jenetics.jpx.VerificationReport.throwsType;

import java.io.ByteArrayInputStream;
import java.io.ByteArrayOutputStream;
import java.io.IOException;
import java.io.ObjectInputStream;
import java.io.ObjectOutputStream;
import java.net.URI;
import java.nio.charset.StandardCharsets;
import java.time.Duration;
import java.time.Instant;
import java.time.Year;
import java.util.List;
import java.util.stream.Stream;

import io.jenetics.jpx.Bounds;
import io.jenetics.jpx.Copyright;
import io.jenetics.jpx.DGPSStation;
import io.jenetics.jpx.Degrees;
import io.jenetics.jpx.Email;
import io.jenetics.jpx.Fix;
import io.jenetics.jpx.GPX;
import io.jenetics.jpx.Latitude;
import io.jenetics.jpx.Length;
import io.jenetics.jpx.Link;
import io.jenetics.jpx.Metadata;
import io.jenetics.jpx.Person;
import io.jenetics.jpx.Speed;
import io.jenetics.jpx.UInt;
import io.jenetics.jpx.VerificationReport;
import io.jenetics.jpx.WayPoint;

final class ValuesVerification {
    static void run(VerificationReport report) throws Exception {
        checkCoordinateAndIntegerDomains(report);
        checkBounds();
        checkUnits(report);
        checkContactValues(report);
        checkXmlNumbersAndTime(report);
        report.passed("Bounds, nominal unit conversions, contact values, and timestamp controls");
    }

    private static void checkCoordinateAndIntegerDomains(VerificationReport report) throws Exception {
        for (final double value : new double[] {
            -90, Math.nextUp(-90.0), -0.0, 0.0, Math.nextDown(90.0), 90
        }) {
            require(Double.doubleToRawLongBits(Latitude.ofDegrees(value).toDegrees()) ==
                Double.doubleToRawLongBits(value), "Latitude changed an accepted value");
        }
        for (final double value : new double[] {
            Math.nextDown(-90.0), Math.nextUp(90.0), Double.NEGATIVE_INFINITY,
            Double.POSITIVE_INFINITY, Double.NaN, Double.longBitsToDouble(0xfff0000000000001L)
        }) {
            expect(IllegalArgumentException.class, () -> Latitude.ofDegrees(value));
        }
        require(Latitude.ofRadians(Math.PI / 2).toDegrees() == 90,
            "Latitude rejected its upper radians endpoint");
        report.witness("Latitude.ofRadians rejects the documented +pi endpoint",
            () -> throwsType(IllegalArgumentException.class, () -> Latitude.ofRadians(Math.PI)));

        require(Degrees.ofDegrees(0.0).toDegrees() == 0.0 &&
            Degrees.ofDegrees(Math.nextDown(360.0)).toDegrees() == Math.nextDown(360.0),
            "Degrees changed an accepted endpoint");
        for (final double value : new double[] {
            -Double.MIN_VALUE, Double.POSITIVE_INFINITY, Double.NaN
        }) {
            expect(IllegalArgumentException.class, () -> Degrees.ofDegrees(value));
        }
        report.witness("Degrees.ofDegrees rejects negative zero",
            () -> throwsType(IllegalArgumentException.class, () -> Degrees.ofDegrees(-0.0)));
        report.witness("Degrees.ofDegrees rejects the documented inclusive 360 endpoint",
            () -> throwsType(IllegalArgumentException.class, () -> Degrees.ofDegrees(360)));
        require(DGPSStation.of(0).intValue() == 0 && DGPSStation.of(1023).intValue() == 1023,
            "Wrong DGPS range");
        expect(IllegalArgumentException.class, () -> DGPSStation.of(-1));
        expect(IllegalArgumentException.class, () -> DGPSStation.of(1024));
        require(UInt.of(0).intValue() == 0 && UInt.of(Integer.MAX_VALUE).intValue() == Integer.MAX_VALUE,
            "Wrong UInt range");
        expect(IllegalArgumentException.class, () -> UInt.of(-1));
        for (final Fix fix : Fix.values()) {
            require(Fix.ofName(fix.getValue()).orElseThrow() == fix, "Fix lost its wire code");
        }
        require(Fix.ofName("PPS").isEmpty(), "Fix accepted an undescribed wire code");
        report.passed("Coordinate, integer range, and fix-code controls");
    }

    private static void checkBounds() {
        require(Stream.<WayPoint>empty().collect(Bounds.toBounds()) == null,
            "Empty bounds collection did not return null");
        final var points = List.of(
            WayPoint.of(2, 20), WayPoint.of(-2, 0), WayPoint.of(4, -10),
            WayPoint.of(4, -10), WayPoint.of(1, 25));
        final var expected = Bounds.of(-2, -10, 4, 25);
        require(points.stream().collect(Bounds.toBounds()).equals(expected), "Wrong sequential bounds");
        require(points.parallelStream().collect(Bounds.toBounds()).equals(expected),
            "Wrong partitioned bounds");
        final var signedZeros = Stream.of(WayPoint.of(0.0, -0.0), WayPoint.of(-0.0, 0.0))
            .collect(Bounds.toBounds());
        require(signedZeros.equals(Bounds.of(-0.0, -0.0, 0.0, 0.0)),
            "Bounds did not preserve the IEEE extrema of signed zero");
    }

    private static void checkUnits(VerificationReport report) {
        for (final var source : Length.Unit.values()) {
            final var length = Length.of(7.5, source);
            close(length.doubleValue(), 7.5 * lengthFactor(source), "Wrong length base factor");
            for (final var target : Length.Unit.values()) {
                close(length.to(target), 7.5 * lengthFactor(source) / lengthFactor(target),
                    "Wrong length conversion from " + source + " to " + target);
            }
        }
        for (final var source : Speed.Unit.values()) {
            final var speed = Speed.of(7.5, source);
            close(speed.doubleValue(), 7.5 * speedFactor(source), "Wrong speed base factor");
            for (final var target : Speed.Unit.values()) {
                close(speed.to(target), 7.5 * speedFactor(source) / speedFactor(target),
                    "Wrong speed conversion from " + source + " to " + target);
            }
        }
        require(Length.Unit.MILE.convert(Double.MAX_VALUE, Length.Unit.MILE) == Double.MAX_VALUE,
            "Same-unit Length conversion changed a finite value");
        report.witness("Mach-to-Mach conversion overflows Double.MAX_VALUE",
            () -> Double.isInfinite(Speed.Unit.MACH.convert(Double.MAX_VALUE, Speed.Unit.MACH)));
    }

    private static double lengthFactor(Length.Unit unit) {
        return switch (unit) {
            case METER -> 1;
            case KILOMETER -> 1_000;
            case INCH -> 0.0254;
            case FOOT -> 0.3048;
            case YARD -> 0.9144;
            case MILE -> 1_609.344;
            case FATHOM -> 1.853184;
            case CABLE -> 185.3184;
            case NAUTICAL_MILE -> 1_853.184;
        };
    }

    private static double speedFactor(Speed.Unit unit) {
        return switch (unit) {
            case METERS_PER_SECOND -> 1;
            case KILOMETERS_PER_HOUR -> 1 / 3.6;
            case MILES_PER_HOUR -> 0.44704;
            case KNOTS -> 1_852.0 / 3_600;
            case MACH -> 331.3;
        };
    }

    private static void checkContactValues(VerificationReport report) throws Exception {
        final var email = Email.of("a@example.com");
        require(email.equals(Email.of("a", "example.com")) && email.equals(serialRoundTrip(email)),
            "A conventional email failed its split or serialization round trip");
        report.witness("Email serialization changes an address with an at-sign in its local part",
            () -> emailRoundTripLosesValue("a@b", "c"));
        report.witness("Email serialization fails for an accepted address with an empty local part",
            () -> emailRoundTripLosesValue("", "x"));

        final var uri = URI.create("https://example.com/photo");
        final var link = Link.of(uri, "Photo", "image/jpeg");
        require(link.equals(Link.of(uri.toString(), "Photo", "image/jpeg")) &&
            link.equals(serialRoundTrip(link)), "Link changed its URI or optional metadata");
        final var contact = Person.of("Author", email, link);
        require(Person.of().isEmpty() && Person.of("", null, null).nonEmpty() && contact.nonEmpty() &&
            contact.equals(serialRoundTrip(contact)), "Person emptiness or serialization changed");
        final var copyright = Copyright.of("Author", 2024, uri);
        require(copyright.equals(Copyright.of("Author", Year.of(2024), uri)) &&
            copyright.equals(serialRoundTrip(copyright)) &&
            Copyright.of("Author").getLicense().isEmpty(), "Copyright values changed");
        final var earlyCopyright = GPX.builder().version(GPX.Version.V11)
            .metadata(Metadata.builder().copyright(Copyright.of("Author", 1)).build()).build();
        report.witness("GPX writes a one-digit copyright year instead of an XML Schema gYear",
            () -> GPX.Writer.DEFAULT.toString(earlyCopyright).contains("<year>1</year>"));
        report.witness("GPX rejects a copyright gYear with a timezone",
            () -> throwsType(IOException.class, () -> read(
                "<gpx version='1.1' creator='verification' xmlns='http://www.topografix.com/GPX/1/1'>" +
                "<metadata><copyright author='Author'><year>2024Z</year></copyright></metadata></gpx>")));
    }

    private static boolean emailRoundTripLosesValue(String localPart, String domain) throws Exception {
        final Email address;
        try {
            address = Email.of(localPart, domain);
        } catch (IllegalArgumentException rejectedAtConstruction) {
            return false;
        }
        try {
            return !address.equals(serialRoundTrip(address));
        } catch (IllegalArgumentException rejectedAtRead) {
            return true;
        }
    }

    private static void checkXmlNumbersAndTime(VerificationReport report) throws Exception {
        require(readWaypoint("<sat>2147483647</sat>").getSat().orElseThrow().intValue() == Integer.MAX_VALUE,
            "Strict GPX could not read the supported maximum satellite count");
        report.witness("Strict GPX rejects the schema-valid satellite count 2147483648",
            () -> throwsType(IOException.class, () -> readWaypoint("<sat>2147483648</sat>")));
        report.witness("Strict GPX rejects signed-zero magnetic variation",
            () -> throwsType(IOException.class, () -> readWaypoint("<magvar>-0</magvar>")));
        require(readWaypoint("<fix>\u2003pps\u2003</fix>").getFix().orElseThrow() == Fix.PPS &&
            readWaypoint("<fix>\u2003</fix>").getFix().isEmpty(), "Expected Unicode whitespace trimming");
        report.witness("Strict GPX accepts elevation with a non-decimal suffix (12meters)",
            () -> !throwsType(IOException.class, () -> readWaypoint("<ele>12meters</ele>")));
        report.witness("GPX writer emits NaN as elevation", () -> {
            try {
                return writePoint(WayPoint.builder().lat(0).lon(0).ele(Double.NaN).build())
                    .contains("<ele>NaN</ele>");
            } catch (IllegalArgumentException rejected) {
                return false;
            }
        });

        report.witness("GPX reader rejects fractional differential GPS age",
            () -> throwsType(IOException.class, () -> readWaypoint("<ageofdgpsdata>1.5</ageofdgpsdata>")));
        final var agePoint = WayPoint.builder().lat(0).lon(0)
            .ageofdgpsdata(Duration.ofSeconds(1, 500_500_000)).build();
        report.witness("GPX writer truncates fractional differential GPS age to whole seconds",
            () -> writePoint(agePoint).contains("<ageofdgpsdata>1</ageofdgpsdata>"));

        final var normalized = Instant.parse("2024-01-02T03:04:05.123456789Z");
        require(readWaypoint("<time>2024-01-02T04:34:05.123456789+01:30</time>")
            .getTime().orElseThrow().equals(normalized), "Offset GPX time lost instant or precision");
        final var beforeEpoch = WayPoint.builder().lat(0).lon(0)
            .time(Instant.ofEpochSecond(-1, 999_999_999)).build();
        require(((WayPoint) serialRoundTrip(beforeEpoch)).getTime().equals(beforeEpoch.getTime()),
            "Binary Instant round trip lost the epoch seconds or nanos");
        report.witness("GPX reader rejects the expanded year 10000",
            () -> throwsType(IOException.class, () -> readWaypoint("<time>10000-01-02T03:04:05Z</time>")));
        report.witness("GPX writer emits a leading plus on an expanded XML Schema dateTime year",
            () -> writePoint(WayPoint.builder().lat(0).lon(0)
                .time(Instant.parse("+10000-01-02T03:04:05Z")).build()).contains("<time>+10000-"));
        for (final String time : List.of("-0001-01-02T03:04:05Z", "+10000-01-02T03:04:05Z")) {
            report.witness("GPX reader rejects its writer's timestamp " + time, () -> {
                final String output = writePoint(WayPoint.builder().lat(0).lon(0).time(Instant.parse(time)).build());
                return throwsType(IOException.class, () -> read(output));
            });
        }
    }

    private static WayPoint readWaypoint(String content) throws IOException {
        return read("<gpx version=\"1.1\" creator=\"verification\" xmlns=\"http://www.topografix.com/GPX/1/1\">"
            + "<wpt lat=\"0\" lon=\"0\">" + content + "</wpt></gpx>").getWayPoints().getFirst();
    }

    private static GPX read(String xml) throws IOException {
        return GPX.Reader.DEFAULT.read(new ByteArrayInputStream(xml.getBytes(StandardCharsets.UTF_8)));
    }

    private static String writePoint(WayPoint point) {
        return GPX.Writer.DEFAULT.toString(GPX.builder().version(GPX.Version.V11).addWayPoint(point).build());
    }

    private static Object serialRoundTrip(Object value) throws IOException, ClassNotFoundException {
        final var bytes = new ByteArrayOutputStream();
        try (var output = new ObjectOutputStream(bytes)) {
            output.writeObject(value);
        }
        try (var input = new ObjectInputStream(new ByteArrayInputStream(bytes.toByteArray()))) {
            return input.readObject();
        }
    }

    private static void close(double observed, double expected, String message) {
        require(Math.abs(observed - expected) <= Math.abs(expected) * 1.0e-14, message);
    }

    private static void expect(Class<? extends Exception> expected, CheckedAction action) throws Exception {
        try {
            action.run();
        } catch (Exception observed) {
            if (expected.isInstance(observed)) {
                return;
            }
            throw observed;
        }
        throw new AssertionError("Expected " + expected.getSimpleName());
    }

    private static void require(boolean condition, String message) {
        if (!condition) {
            throw new AssertionError(message);
        }
    }

    @FunctionalInterface
    private interface CheckedAction {
        void run() throws Exception;
    }
}

