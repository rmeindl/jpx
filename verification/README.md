# JPX verification audit

The audit spans all three exported packages. Lean checks contracts of source-derived models. The Java probes compare generated cases with the compiled library and reproduce specific discrepancies. The combined JaCoCo report measures execution by the probes and the existing TestNG suite.

## Run

Install [Elan](https://lean-lang.org/install/) and use JDK 25. The Lean version is pinned in [lean-toolchain](lean-toolchain).

### Windows

Run from the repository root. Pass `-Lake lake` if you use the Lake executable on your `PATH`.

```powershell
.\verification\verify.ps1 -FindingsOnly
```

The script builds the proofs, generates fixtures, compiles JPX and the Java probes, and runs the probes. Omit `-FindingsOnly` to also see passing checks.

### Linux and WSL2

In WSL, run these Bash commands from the repository root inside your Linux distribution. Use Linux builds of `lake`, `javac`, and `java`. A separate Linux checkout or temporary copy keeps build outputs separate from the Windows run.

```bash
(cd verification && lake build && lake env lean --run Fixtures.lean .lake/fixtures.tsv) &&
mkdir -p verification/.lake/java &&
find jpx/src/main/java/io -name '*.java' -print0 |
    xargs -0 javac -encoding UTF-8 -d verification/.lake/java verification/*.java &&
java -cp verification/.lake/java JpxVerification verification/.lake/fixtures.tsv --findings-only
```

### Reading the report

`STILL PRESENT` means the concrete case reproduced the previously observed behavior. `NOT REPRODUCED` means that case no longer reproduced it. `CHECK FAILED` means the result is incomplete, and the command returns a nonzero exit code. The probes check runtime behavior. Changes limited to Javadocs or schemas require reviewing the corresponding contract.

### Combined Java coverage

After generating the Lean fixtures, run the Gradle wrapper from the repository root. Use `gradlew.bat` on Windows.

```sh
./gradlew -I verification/jacoco.init.gradle :jpx:verificationCoverage
```

Gradle runs the original tests and instrumented probes, then writes the combined [HTML report](../jpx/build/reports/jacoco/verification/html/index.html) and [XML report](../jpx/build/reports/jacoco/verification/coverage.xml).

## Coverage by subsystem

The audit run passed all 1,015 existing tests and the added Java probes on JDK 25. Lean 4.34.0 checked 108 public theorems with only standard Lean axioms.

| JaCoCo measure | Existing tests | Existing tests and probes |
| --- | ---: | ---: |
| Classes with executed code | 97 / 102 | 102 / 102 |
| Lines | 3,002 / 3,651 (82.22%) | 3,225 / 3,651 (88.33%) |
| Branches | 1,049 / 1,285 (81.63%) | 1,126 / 1,285 (87.63%) |

The source inventory includes 66 Java type files, excluding the module and package descriptors. Each file appears in one row. The listed evidence applies to selected behaviors within the row.

| JPX source types | Lean contracts and runtime evidence |
| --- | --- |
| `Filter`, `Filters`, `GPX`, `Lists`, `Metadata`, `NonNullList`, `Point`, `Route`, `Track`, `TrackSegment`, `WayPoint` | [Core models](JPX/Core.lean) check copy and alias semantics, ordered filter composition, cleanup, required coordinates, UTC day grouping, and the optional-field mask. [Merge models](JPX.lean) check singleton results, order, and duplicates. [Lean fixtures](Fixtures.lean) drive 240 Java pipeline cases across six filters and 366 segment cases. The [core probe](CoreVerification.java) also checks builder copies and mutations, metadata, UTC grouping, and 233 binary masks covering every single field and every pair of fields. |
| `Bounds`, `Copyright`, `Degrees`, `DGPSStation`, `Email`, `Fix`, `Format` (core number parsing), `Instants`, `Latitude`, `Length`, `Link`, `Longitude`, `Person`, `Speed`, `Strings`, `TimeFormat`, `UInt` | [Value models](JPX/Values.lean) check bound construction, numeric ranges, nominal unit conversion, fix codes, email parsing, and selected text and time rules. [Longitude proofs](JPX.lean) cover binary64 acceptance and the rounding witness. The [value probe](ValuesVerification.java) checks Java numeric boundaries and XML or binary representations. Link behavior is exercised on Java. |
| `IndentingXMLStreamWriter`, `IO`, `NonCloseableInputStream`, `NonCloseableOutputStream`, `SerialProxy`, `XML`, `XMLProvider`, `XMLReader`, `XMLReaders`, `XMLStreamReaderAdapter`, `XMLStreamWriterAdapter`, `XMLWriter`, `XMLWriters` | [Codec models](JPX/XmlCodec.lean) check version and header rules, bounds and speed projection, a comment-handling transition, fixed-width ZigZag and base-128 encoding, and age precision. The [codec probe](CodecVerification.java) checks real GPX streams and DOMs, parser modes, helpers, 4,157 seeded and boundary integer inputs, all 18 serialization proxy tags, and 15 legacy serialization fixtures. |
| `format.CompositeFormat`, `ConstFormat`, `Elevation`, `Field`, `Format`, `FormatterException`, `LatitudeDegree`, `LatitudeMinute`, `LatitudeNS`, `LatitudeSecond`, `Location`, `LocationBuilder`, `LocationFormatter`, `LongitudeDegree`, `LongitudeEW`, `LongitudeMinute`, `LongitudeSecond`, `OptionalFormat`, `ParseException`, `Plus` | [Location models](JPX/LocationFormat.lean) check coordinate presence, composite and optional states, end-of-input behavior, and sexagesimal arithmetic. The [geometry and format probe](GeomFormatVerification.java) exercises public patterns and edge cases. Package-private fields are also exercised through the existing format tests. |
| `geom.DoubleAdder`, `Ellipsoid`, `Geoid`, `LengthCollector`, `MathUtils` | [Geometry models](JPX/Geometry.lean) check the order of path and tour edges, the iteration counter, ULP comparison, ellipsoid constants, and aspects of compensated sums. The [geometry and format probe](GeomFormatVerification.java) checks equatorial reference distances, coincident and antipodal inputs, parallel collector behavior, and numerical edge cases. |

## Reproduced discrepancies

### Builders and filters

- `listMap(Function.identity())` clears the builder list in all six filter paths. The returned list is still backed by the target when the setter clears it. A detached result preserves the contents. [Lean model](JPX/Core.lean) · [Java probe](CoreVerification.java)
- A mutable builder list rejects null through `add` and iterator mutation, but `replaceAll` can insert null. Building afterward fails with `NullPointerException`. [List wrapper](../jpx/src/main/java/io/jenetics/jpx/NonNullList.java)
- `Track.toBuilder()` and `Route.toBuilder()` drop the type. Both `isEmpty()` methods treat a type-only object as empty, so GPX cleanup removes it. Cleanup also clears the type of tracks retained for other properties. [Track](../jpx/src/main/java/io/jenetics/jpx/Track.java) · [Route](../jpx/src/main/java/io/jenetics/jpx/Route.java) · [Filters](../jpx/src/main/java/io/jenetics/jpx/Filters.java)
- `mergeTracks` and `fullyMergeTracks` return zero tracks on empty input. Their Javadocs describe a singleton without stating that exception. The checked `mergeSegments` contract holds. [Filters](../jpx/src/main/java/io/jenetics/jpx/Filters.java)

### GPX XML and serialization

- The GPX 1.0 writer drops top-level bounds read by JPX. The GPX 1.1 writer can emit a waypoint `speed` child outside that version’s waypoint grammar. [Codec probe](CodecVerification.java) · [GPX 1.0 manual](https://www.topografix.com/gpx_manual.asp) · [GPX 1.1 schema](https://www.topografix.com/GPX/1/1/index.htm)
- The strict reader accepts a missing creator, a foreign root namespace, and a document whose version differs from the configured reader version. A valid comment immediately before the first child can cause a read failure. [Codec probe](CodecVerification.java)
- On the default JDK 25 XML provider, the documented default-writer call into an empty `DOMResult` fails. With indentation disabled, output succeeds, but the root DOM element has a null namespace URI despite its namespace declaration. [Codec probe](CodecVerification.java)
- Java accepts longitude `180`. The GPX 1.1 upper bound is exclusive, and the default writer also emits `lon="180"` from the closest valid double below that bound. [Longitude model](JPX.lean) · [GPX 1.1 schema](https://www.topografix.com/GPX/1/1/index.htm)
- Concrete scalar witnesses include a valid satellite count beyond Java’s signed integer range, signed-zero magnetic variation, invalid or nonfinite elevation, and GPX date/time or copyright year lexical forms. Fractional differential GPS age can be rejected or lost in XML, and binary serialization truncates it to milliseconds. [Value probe](ValuesVerification.java) · [GPX 1.1 schema](https://www.topografix.com/GPX/1/1/index.htm) · [XML Schema datatypes](https://www.w3.org/TR/xmlschema-2/)
- Java serialization of an email made with the two-string factory can reinterpret an embedded at-sign or reject an empty local part. [Email model](JPX/Values.lean) · [Java probe](ValuesVerification.java)

### Numerical values, location formats, and geometry

- The latitude radians Javadoc gives `±π`, while the latitude constructor only allows `±π/2`. The degrees constructor rejects `360` despite its inclusive wording, and the Mach-to-Mach conversion can overflow for a finite input. [Value probe](ValuesVerification.java)
- Signed medium and long location formats can turn `-0.5°` into `+0.5°` on round-trip. Absent trailing optional fields can throw an index error, and a required trailing literal can be skipped. The probe also reproduces quoted-literal tokenization, optional field validation bypass, and seconds rounding without carrying to minutes. [Location model](JPX/LocationFormat.lean) · [Java probe](GeomFormatVerification.java)
- Empty and singleton parallel path and tour streams return zero even though the collector Javadocs say parallel use throws. The package-private compensated accumulator loses its current value on self-assignment. [Geometry model](JPX/Geometry.lean) · [Java probe](GeomFormatVerification.java)

## Limits

The Lean statements are proofs about handwritten models. Java agreement is checked by generated fixtures and specific probes. JaCoCo measures executed bytecode, including package-private and nested classes with executable code. An executed branch can still have untested input combinations. The coverage report lists the remaining lines, classes, and branches.

The main open proof areas are source or bytecode correspondence, full XML schema validation and provider behavior, a complete location-format grammar and its Java decimal arithmetic, arbitrary legacy serialization input, and floating-point geodesic accuracy and convergence. The geometry models prove collector and numerical subproperties within those boundaries.
