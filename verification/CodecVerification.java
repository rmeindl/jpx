package io.jenetics.jpx;

import static io.jenetics.jpx.VerificationReport.throwsType;
import static java.nio.charset.StandardCharsets.UTF_8;

import java.io.ByteArrayInputStream;
import java.io.ByteArrayOutputStream;
import java.io.DataInputStream;
import java.io.DataOutputStream;
import java.io.IOException;
import java.io.ObjectInputStream;
import java.io.ObjectOutputStream;
import java.io.Serializable;
import java.io.StringReader;
import java.nio.file.Files;
import java.nio.file.Path;
import java.time.Duration;
import java.time.Instant;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.List;
import java.util.Random;

import javax.xml.parsers.ParserConfigurationException;
import javax.xml.stream.XMLStreamException;
import javax.xml.transform.dom.DOMResult;

import org.w3c.dom.DOMException;
import org.w3c.dom.Element;

public final class CodecVerification {
    private static final Path FIXTURES = Path.of("jpx", "src", "test", "resources", "io", "jenetics", "jpx");

    private CodecVerification() {
    }

    public static void main(String[] args) {
        final var report = new VerificationReport(false);
        report.section("XML and serialization", () -> run(report));
        if (!report.finish()) {
            System.exit(1);
        }
    }

    public static void run(VerificationReport report) throws Exception {
        checkXmlRoundTrips(report);
        checkXmlModes(report);
        checkIgnoreReader();
        checkXmlDiscrepancies(report);
        checkBinaryIO(report);
        checkObjectSerialization(report);
    }

    private static void checkXmlRoundTrips(VerificationReport report) throws IOException, ParserConfigurationException {
        for (final GPX.Version version : GPX.Version.values()) {
            final var writer = GPX.Writer.of(GPX.Writer.Indent.SPACE4, 12);
            final var reader = GPX.Reader.of(version, GPX.Reader.Mode.STRICT);
            final var source = GPX.builder(version, "codec <&>")
                .metadata(metadata -> metadata.name("Tést metadata"))
                .addWayPoint(point -> point.lat(18.25).lon(-116.75).name("A <&>"))
                .addWayPoint(point -> point.lat(20.5).lon(71).name("B"))
                .addRoute(route -> route.name("route").addPoint(point -> point.lat(1.25).lon(2.5)))
                .addTrack(track -> track.name("track")
                    .addSegment(segment -> segment.addPoint(point -> point.lat(-3.25).lon(4.5))))
                .build();

            final var document = XMLProvider.provider().documentBuilderFactory().newDocumentBuilder()
                .newDocument();
            GPX.Writer.of(GPX.Writer.Indent.NULL, 12).write(source, new DOMResult(document));
            final var root = document.getDocumentElement();
            require(root.getNodeName().equals("gpx"), "GPX writer changed the XML root");
            require(version.getNamespaceURI().equals(root.getAttribute("xmlns")),
                "GPX writer changed the version namespace declaration");
            require(GPX.Version.of(root.getAttribute("version")) == version,
                "GPX writer changed the version attribute");
            require(root.getAttribute("creator").equals(source.getCreator()),
                "GPX writer changed creator escaping");

            try (
                final var input = new TrackedInput(XML.toString(document).getBytes(UTF_8));
                final var output = new TrackedOutput()
            ) {
                final var decoded = reader.read(input);
                require(!input.closed, "GPX reader closed the caller's input");
                require(decoded.equals(source), "DOM/XML round trip differed for " + version);
                writer.write(decoded, output);
                require(!output.closed, "GPX writer closed the caller's output");
                require(reader.fromString(output.toString(UTF_8)).equals(source),
                    "Stream XML round trip differed for " + version);
            }
        }

        final var external = "<extensions xmlns:a=\"urn:jpx-test\"><a:marker id=\"1\">x</a:marker></extensions>";
        final var extensions = XML.parse(external);
        final var gpx = GPX.builder().extensions(extensions).build();
        final var roundTrip = GPX.Reader.DEFAULT.fromString(GPX.Writer.DEFAULT.toString(gpx));
        final var copy = roundTrip.getExtensions().orElseThrow();
        final var marker = (Element) copy.getElementsByTagNameNS("urn:jpx-test", "marker").item(0);
        require(marker != null && marker.getAttribute("id").equals("1") &&
                marker.getTextContent().equals("x"),
            "GPX XML round trip changed extension content");
        copy.getDocumentElement().setAttribute("mutated", "yes");
        require(!roundTrip.getExtensions().orElseThrow().getDocumentElement().hasAttribute("mutated"),
            "GPX exposed its own extension DOM");

        final var v10 = GPX.Reader.of(GPX.Version.V10, GPX.Reader.Mode.STRICT);
        for (int i = 1; i <= 6; ++i) {
            final var fixture = v10.read(FIXTURES.resolve("GPX_10-" + i + ".gpx"));
            final var rewritten = v10.fromString(GPX.Writer.of(GPX.Writer.Indent.NULL, 25).toString(fixture));
            require(rewritten.getVersion().equals(fixture.getVersion()) &&
                    rewritten.getCreator().equals(fixture.getCreator()) &&
                    rewritten.getWayPoints().size() == fixture.getWayPoints().size() &&
                    rewritten.getRoutes().size() == fixture.getRoutes().size() &&
                    rewritten.getTracks().size() == fixture.getTracks().size(),
                "Rewriting a GPX 1.0 fixture changed its header or top-level counts");
        }
        report.passed("GPX 1.0 and 1.1 DOM and stream round-trips, extension cloning, and six GPX 1.0 fixtures");
    }

    private static void checkXmlModes(VerificationReport report) throws IOException {
        final String xml = """
            <gpx xmlns="http://www.topografix.com/GPX/1/1" version="1.1" creator="audit">
              <unexpected><deep><child/></deep></unexpected>
              <wpt lat="bad" lon="2"/>
              <wpt lat="3" lon="4"/>
            </gpx>
            """;
        assertStrictRejected(xml);
        final var result = GPX.Reader.of(GPX.Reader.Mode.LENIENT).fromString(xml);
        require(result.getWayPoints().equals(List.of(WayPoint.of(3, 4))),
            "Lenient GPX reader did not preserve the valid point after invalid content");
        report.passed("Strict rejects invalid content and lenient retains the valid point");
    }

    private static void checkIgnoreReader() throws XMLStreamException {
        final var valueReader = XMLReader.elem(values -> (String) values[1], "container",
            XMLReader.ignore("skip"), XMLReader.elem("keep"));
        final String xml = "<container><skip><nested/></skip><keep>pass</keep></container>";
        final var reader = XMLProvider.provider().xmlInputFactory().createXMLStreamReader(new StringReader(xml));
        try (final var adapter = new XMLStreamReaderAdapter(reader)) {
            adapter.nextTag();
            require(valueReader.read(adapter, false).equals("pass"),
                "IgnoreReader did not consume the ignored subtree and leave the next sibling");
        }
    }

    private static void checkXmlDiscrepancies(VerificationReport report) throws IOException {
        final var v10 = GPX.Reader.of(GPX.Version.V10, GPX.Reader.Mode.STRICT);
        final var bounds = Bounds.of(1, 2, 3, 4);
        report.witness("GPX 1.0 writer drops top-level bounds", () -> {
            final var bounded = v10.fromString("""
                <gpx xmlns="http://www.topografix.com/GPX/1/0" version="1.0" creator="audit">
                  <bounds minlat="1" minlon="2" maxlat="3" maxlon="4"/>
                </gpx>
                """);
            require(bounded.getMetadata().flatMap(Metadata::getBounds).orElseThrow().equals(bounds),
                "GPX 1.0 input bounds were not read");
            final var rewritten = v10.fromString(GPX.Writer.DEFAULT.toString(bounded));
            return rewritten.getMetadata().flatMap(Metadata::getBounds).isEmpty();
        });
        final var v11 = GPX.builder().metadata(metadata -> metadata.bounds(bounds)).build();
        require(GPX.Reader.DEFAULT.fromString(GPX.Writer.DEFAULT.toString(v11)).getMetadata()
                .flatMap(Metadata::getBounds).orElseThrow().equals(bounds),
            "GPX 1.1 lost metadata bounds");
        report.witness("GPX 1.1 writer emits a waypoint speed child outside the schema", () -> {
            final var withSpeed = GPX.builder().addWayPoint(point -> point.lat(1).lon(2).speed(2.5)).build();
            final var document = XML.parse(GPX.Writer.DEFAULT.toString(withSpeed));
            return document.getElementsByTagNameNS(GPX.Version.V11.getNamespaceURI(), "speed").getLength() > 0;
        });
        report.witness("Strict GPX 1.1 reader accepts a waypoint speed child outside the schema",
            () -> !throwsType(IOException.class, () -> readStrict("""
                <gpx xmlns="http://www.topografix.com/GPX/1/1" version="1.1" creator="audit">
                  <wpt lat="1" lon="2"><speed>2.5</speed></wpt>
                </gpx>
                """)));

        final String noCreator =
            "<gpx xmlns=\"http://www.topografix.com/GPX/1/1\" version=\"1.1\"/>";
        report.witness("Strict GPX reader accepts a missing creator",
            () -> !throwsType(IOException.class, () -> readStrict(noCreator)));
        final String otherNamespace = "<gpx xmlns=\"urn:jpx-other\" version=\"1.1\" creator=\"audit\"/>";
        report.witness("Strict GPX reader accepts a foreign root namespace",
            () -> !throwsType(IOException.class, () -> readStrict(otherNamespace)));
        final String crossVersion =
            "<gpx xmlns=\"http://www.topografix.com/GPX/1/0\" version=\"1.0\" creator=\"audit\"/>";
        report.witness("Strict GPX 1.1 reader accepts a GPX 1.0 header",
            () -> !throwsType(IOException.class, () -> readStrict(crossVersion)));

        final String validCompact = """
            <gpx xmlns="http://www.topografix.com/GPX/1/1" version="1.1" creator="audit"><wpt lat="1" lon="2"/></gpx>
            """;
        final String validCommented = validCompact.replace("<wpt", "<!-- well-formed comment --><wpt");
        require(GPX.Reader.DEFAULT.fromString(validCompact).getWayPoints().size() == 1,
            "Compact control input no longer parses");
        final String withLeadingSpace = validCommented.replace("<!--", " <!--");
        require(GPX.Reader.DEFAULT.fromString(withLeadingSpace).getWayPoints().size() == 1,
            "The same valid comment after a space no longer parses");
        report.witness("Strict GPX reader rejects a comment immediately before the first child",
            () -> throwsType(IOException.class, () -> readStrict(validCommented)));

        report.witness("Default indented GPX writer cannot write to an empty DOM Document", () -> {
            final var document = XMLProvider.provider().documentBuilderFactory().newDocumentBuilder().newDocument();
            return throwsType(DOMException.class, () -> GPX.Writer.DEFAULT.write(v11, new DOMResult(document)));
        });
        report.witness("Unindented GPX DOM writer leaves the root node without a namespace URI", () -> {
            final var document = XMLProvider.provider().documentBuilderFactory().newDocumentBuilder().newDocument();
            GPX.Writer.of(GPX.Writer.Indent.NULL).write(v11, new DOMResult(document));
            return document.getDocumentElement().getNamespaceURI() == null;
        });
    }

    private static void checkBinaryIO(VerificationReport report) throws IOException {
        final var values = new ArrayList<Long>(List.of(0L, 1L, -1L, Long.MIN_VALUE, Long.MAX_VALUE,
            (long) Integer.MIN_VALUE, (long) Integer.MAX_VALUE));
        for (int shift = 6; shift < 63; shift += 7) {
            final long boundary = 1L << shift;
            values.addAll(List.of(boundary - 1, boundary, boundary + 1,
                -boundary - 1, -boundary, -boundary + 1));
        }
        final var random = new Random(0x4a5058);
        for (int i = 0; i < 2048; ++i) {
            values.add(random.nextLong());
            values.add((long) random.nextInt());
        }
        for (final long value : values) {
            final byte[] encoded = writeBytes(out -> IO.writeLong(value, out));
            require(encoded.length >= 1 && encoded.length <= 10 &&
                    Arrays.equals(encoded, base128((value << 1) ^ (value >> 63))),
                "Long bytes differ from the canonical base-128 model for " + value);
            try (final var input = dataInput(encoded)) {
                require(IO.readLong(input) == value && input.read() == -1,
                    "IO long round trip failed for " + value);
            }
            if (value >= Integer.MIN_VALUE && value <= Integer.MAX_VALUE) {
                final int number = (int) value;
                final byte[] bytes = writeBytes(out -> IO.writeInt(number, out));
                require(bytes.length >= 1 && bytes.length <= 5 && Arrays.equals(bytes,
                        base128(Integer.toUnsignedLong((number << 1) ^ (number >> 31)))),
                    "Int bytes differ from the canonical base-128 model for " + number);
                try (final var input = dataInput(bytes)) {
                    require(IO.readInt(input) == number && input.read() == -1,
                        "IO int round trip failed for " + number);
                }
            }
        }

        final var extension = XML.parse("<extensions><sample>é</sample></extensions>");
        final byte[] bytes = writeBytes(out -> {
            IO.writeNullableString(null, out);
            IO.writeNullableString("", out);
            IO.writeString("é ∑ 🏔", out);
            IO.writes(List.of("a", "b", "a"), IO::writeString, out);
            IO.write(extension, out);
        });
        try (final var input = dataInput(bytes)) {
            require(IO.readNullableString(input) == null, "Nullable text did not preserve null");
            require(IO.readNullableString(input).isEmpty(), "Nullable text did not preserve empty text");
            require(IO.readString(input).equals("é ∑ 🏔"), "UTF-8 text did not round trip");
            require(IO.reads(IO::readString, input).equals(List.of("a", "b", "a")),
                "Counted-list codec did not preserve order and duplicates");
            require(XML.equals(extension, IO.readDoc(input)) && input.read() == -1,
                "Binary DOM codec round trip failed");
        }
        report.passed("Binary IO preserved " + values.size() + " numeric cases, UTF-8, lists, and DOM");
    }

    private static void checkObjectSerialization(VerificationReport report) throws IOException, ClassNotFoundException {
        final var points = List.of(WayPoint.of(1.25, 2.5), WayPoint.of(-3.75, -4.5));
        final var track = Track.builder().name("serialization").type("cycling")
            .addSegment(TrackSegment.of(points)).build();
        final var route = Route.builder().name("serialization").points(points).build();
        final var link = Link.of("https://example.test/a", "map", "text/plain");
        final var metadata = Metadata.builder().name("serial").addLink(link)
            .time(Instant.parse("2025-01-02T03:04:05.123456789Z")).build();
        final var gpx = GPX.builder().metadata(metadata).wayPoints(points)
            .addRoute(route).addTrack(track).build();
        final var cases = List.of(
            new ProxyCase(SerialProxy.BOUNDS, Bounds.of(-4, -5, 6, 7)),
            new ProxyCase(SerialProxy.COPYRIGHT, Copyright.of("audit", 2026)),
            new ProxyCase(SerialProxy.DEGREES, Degrees.ofDegrees(30)),
            new ProxyCase(SerialProxy.DGPS_STATION, DGPSStation.of(32)),
            new ProxyCase(SerialProxy.EMAIL, Email.of("audit", "example.test")),
            new ProxyCase(SerialProxy.GPX_TYPE, gpx),
            new ProxyCase(SerialProxy.LATITUDE, Latitude.ofDegrees(-15)),
            new ProxyCase(SerialProxy.LENGTH, Length.of(4, Length.Unit.METER)),
            new ProxyCase(SerialProxy.LINK, link),
            new ProxyCase(SerialProxy.LONGITUDE, Longitude.ofDegrees(151)),
            new ProxyCase(SerialProxy.METADATA, metadata),
            new ProxyCase(SerialProxy.PERSON, Person.of("audit", Email.of("audit", "example.test"), link)),
            new ProxyCase(SerialProxy.ROUTE, route),
            new ProxyCase(SerialProxy.SPEED, Speed.of(12, Speed.Unit.METERS_PER_SECOND)),
            new ProxyCase(SerialProxy.TRACK, track),
            new ProxyCase(SerialProxy.TRACK_SEGMENT, TrackSegment.of(points)),
            new ProxyCase(SerialProxy.UINT, UInt.of(Integer.MAX_VALUE)),
            new ProxyCase(SerialProxy.WAY_POINT, points.getFirst())
        );
        int expectedTag = 1;
        for (final var entry : cases) {
            require(entry.tag() == expectedTag++, "SerialProxy changed the registry of wire tags");
            require(entry.value().equals(objectRoundTrip(entry.value())),
                "Java object serialization changed " + entry.value().getClass().getSimpleName());
            final var bytes = new ByteArrayOutputStream();
            try (final var output = new ObjectOutputStream(bytes)) {
                new SerialProxy(entry.tag(), entry.value()).writeExternal(output);
            }
            try (final var input = new ObjectInputStream(new ByteArrayInputStream(bytes.toByteArray()))) {
                require(input.readByte() == entry.tag(), "SerialProxy wrote the wrong type tag");
            }
            try (final var input = new ObjectInputStream(new ByteArrayInputStream(bytes.toByteArray()))) {
                new SerialProxy().readExternal(input);
                require(input.read() == -1, "SerialProxy did not consume the full payload");
            }
        }

        for (int i = 0; i < 15; ++i) {
            final var path = FIXTURES.resolve("serialization").resolve("gpx_" + i + ".obj");
            try (final var input = new ObjectInputStream(Files.newInputStream(path))) {
                final var fixture = (GPX) input.readObject();
                require(fixture.equals(objectRoundTrip(fixture)),
                    "Legacy GPX fixture changed in current serialization: " + path.getFileName());
            }
        }

        final var exactAge = WayPoint.builder().lat(1).lon(2)
            .ageofdgpsdata(Duration.ofNanos(1_000_001)).build();
        report.witness("Java serialization loses sub-millisecond differential GPS age",
            () -> !((WayPoint) objectRoundTrip(exactAge)).getAgeOfGPSData().equals(exactAge.getAgeOfGPSData()));
        report.passed("Java serialization preserved all 18 proxy tags and 15 legacy fixtures");
    }

    private static void assertStrictRejected(String xml) throws IOException {
        try {
            readStrict(xml);
        } catch (IOException expected) {
            return;
        }
        throw new AssertionError("Strict GPX reader unexpectedly accepted the test document");
    }

    private static GPX readStrict(String xml) throws IOException {
        try (final var input = new ByteArrayInputStream(xml.getBytes(UTF_8))) {
            return GPX.Reader.DEFAULT.read(input);
        }
    }

    private static byte[] base128(long value) {
        final var bytes = new ByteArrayOutputStream();
        while (Long.compareUnsigned(value, 128) >= 0) {
            bytes.write((int) (value & 127) | 128);
            value >>>= 7;
        }
        bytes.write((int) value);
        return bytes.toByteArray();
    }

    private static DataInputStream dataInput(byte[] bytes) {
        return new DataInputStream(new ByteArrayInputStream(bytes));
    }

    private static byte[] writeBytes(IOAction action) throws IOException {
        final var bytes = new ByteArrayOutputStream();
        try (final var out = new DataOutputStream(bytes)) {
            action.run(out);
        }
        return bytes.toByteArray();
    }

    private static Object objectRoundTrip(Serializable value) throws IOException, ClassNotFoundException {
        final var bytes = new ByteArrayOutputStream();
        try (final var output = new ObjectOutputStream(bytes)) {
            output.writeObject(value);
        }
        try (final var input = new ObjectInputStream(new ByteArrayInputStream(bytes.toByteArray()))) {
            return input.readObject();
        }
    }

    private static void require(boolean condition, String message) {
        if (!condition) {
            throw new AssertionError(message);
        }
    }

    private record ProxyCase(byte tag, Serializable value) {
    }

    @FunctionalInterface
    private interface IOAction {
        void run(DataOutputStream out) throws IOException;
    }

    private static final class TrackedInput extends ByteArrayInputStream {
        private boolean closed;

        private TrackedInput(byte[] bytes) {
            super(bytes);
        }

        @Override
        public void close() {
            closed = true;
        }
    }

    private static final class TrackedOutput extends ByteArrayOutputStream {
        private boolean closed;

        @Override
        public void close() {
            closed = true;
        }
    }
}
