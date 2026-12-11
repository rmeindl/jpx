import Lean.Elab.Tactic.Omega

namespace JPX.Values

set_option warningAsError true

section Numbers

private def signBit : Nat := 0x8000000000000000
private def infinity : Nat := 0x7ff0000000000000
private def latitudeLimit : Nat := 0x4056800000000000
private def degreesLimit : Nat := 0x4076800000000000

private def isNegative (bits : BitVec 64) : Prop := signBit ≤ bits.toNat

private def absBits (bits : BitVec 64) : Nat :=
  if signBit ≤ bits.toNat then bits.toNat - signBit else bits.toNat

private def isNaN (bits : BitVec 64) : Prop := infinity < absBits bits

-- Double.compare ranks every NaN above finite endpoints.
def latitudeAccepts (bits : BitVec 64) : Prop :=
  ¬ ((¬ isNaN bits ∧ isNegative bits ∧ latitudeLimit < absBits bits) ∨
    (isNaN bits ∨ (¬ isNegative bits ∧ latitudeLimit < absBits bits)))

def gpxLatitudeAccepts (bits : BitVec 64) : Prop := absBits bits ≤ latitudeLimit

theorem latitude_matches_schema (bits : BitVec 64) :
    latitudeAccepts bits ↔ gpxLatitudeAccepts bits := by
  by_cases negative : signBit ≤ bits.toNat <;>
    simp [latitudeAccepts, gpxLatitudeAccepts, isNaN, isNegative, absBits, negative] <;>
    unfold infinity latitudeLimit <;> omega

-- Double.compare orders negative zero below positive zero.
def degreesAccepts (bits : BitVec 64) : Prop :=
  ¬ ((¬ isNaN bits ∧ isNegative bits) ∨
    (isNaN bits ∨ (¬ isNegative bits ∧ degreesLimit ≤ absBits bits)))

def gpxDegreesAccepts (bits : BitVec 64) : Prop :=
  bits.toNat < degreesLimit ∨ bits.toNat = signBit

theorem degrees_matches_schema_except_negative_zero (bits : BitVec 64) :
    degreesAccepts bits ↔ gpxDegreesAccepts bits ∧ bits.toNat ≠ signBit := by
  by_cases negative : signBit ≤ bits.toNat <;>
    simp [degreesAccepts, gpxDegreesAccepts, isNaN, isNegative, absBits, negative] <;>
    unfold signBit infinity degreesLimit at * <;> omega

theorem degrees_rejects_negative_zero : ¬ degreesAccepts 0x8000000000000000#64 := by
  unfold degreesAccepts isNaN isNegative absBits
  decide

theorem degrees_rejects_360 : ¬ degreesAccepts 0x4076800000000000#64 := by
  unfold degreesAccepts isNaN isNegative absBits
  decide

-- Exact units of π/2 for the documented radians bounds. The Java probe checks
-- the conversion of the actual binary64 arguments Math.PI / 2 and Math.PI.
theorem latitude_radians_documentation_witness : (-(2 : Int) ≤ 2 ∧ (2 : Int) ≤ 2) ∧
    ¬ (-(1 : Int) ≤ 2 ∧ (2 : Int) ≤ 1) := by decide

def dgpsAccepts (value : Int) : Prop := ¬ (value < 0 ∨ value > 1023)

theorem dgps_matches_schema (value : Int) :
    dgpsAccepts value ↔ 0 ≤ value ∧ value ≤ 1023 := by
  unfold dgpsAccepts
  omega

-- Integer.parseInt reads a signed 32-bit value before the UInt constructor checks it.
def unsignedInputAccepted (value : Int) : Prop :=
  (-(2 ^ 31) ≤ value ∧ value < 2 ^ 31) ∧ ¬ value < 0

theorem unsigned_input_range (value : Int) :
    unsignedInputAccepted value ↔ 0 ≤ value ∧ value < 2 ^ 31 := by
  unfold unsignedInputAccepted
  omega

theorem first_unsupported_schema_integer :
    (0 : Int) ≤ 2 ^ 31 ∧ ¬ unsignedInputAccepted (2 ^ 31) := by
  rw [unsigned_input_range]
  decide

end Numbers

namespace Units

inductive LengthUnit where
  | meter | kilometer | inch | foot | yard | mile | fathom | cable | nauticalMile

inductive SpeedUnit where
  | metersPerSecond | kilometersPerHour | milesPerHour | knots | mach

-- These are the code's nominal factors, before conversion to Java binary64.
def lengthFactor : LengthUnit → Rat
  | .meter => 1
  | .kilometer => 1000
  | .inch => 127 / 5000
  | .foot => 3048 / 10000
  | .yard => 1143 / 1250
  | .mile => 201168 / 125
  | .fathom => 1853184 / 1000000
  | .cable => 1853184 / 10000
  | .nauticalMile => 1853184 / 1000

def speedFactor : SpeedUnit → Rat
  | .metersPerSecond => 1
  | .kilometersPerHour => 5 / 18
  | .milesPerHour => 1397 / 3125
  | .knots => 463 / 900
  | .mach => 3313 / 10

theorem length_factors_positive (unit : LengthUnit) : 0 < lengthFactor unit := by
  cases unit <;> unfold lengthFactor <;> decide +kernel

theorem speed_factors_positive (unit : SpeedUnit) : 0 < speedFactor unit := by
  cases unit <;> unfold speedFactor <;> decide +kernel

def convertExact (quantity sourceFactor targetFactor : Rat) : Rat :=
  quantity * sourceFactor / targetFactor

theorem exact_length_conversion_preserves_meters (quantity : Rat) (source target : LengthUnit) :
    convertExact quantity (lengthFactor source) (lengthFactor target) * lengthFactor target =
      quantity * lengthFactor source :=
  Rat.div_mul_cancel (Rat.ne_of_gt (length_factors_positive target))

theorem exact_speed_conversion_preserves_meters_per_second (quantity : Rat)
    (source target : SpeedUnit) :
    convertExact quantity (speedFactor source) (speedFactor target) * speedFactor target =
      quantity * speedFactor source :=
  Rat.div_mul_cancel (Rat.ne_of_gt (speed_factors_positive target))

theorem exact_same_speed_unit (quantity : Rat) (unit : SpeedUnit) :
    convertExact quantity (speedFactor unit) (speedFactor unit) = quantity :=
  Rat.mul_div_cancel (Rat.ne_of_gt (speed_factors_positive unit))

-- Max finite binary64 is (2^53 - 1) × 2^971. In units of 2^970 its
-- nearest-rounding overflow threshold is 2 × (2^53 - 1) + 1.
theorem mach_self_conversion_intermediate_exceeds_threshold :
    (2 * ((2 : Rat) ^ 53 - 1)) * speedFactor .mach > 2 * ((2 : Rat) ^ 53 - 1) + 1 := by
  unfold speedFactor
  decide +kernel

end Units

namespace Bounds

-- Math.min and Math.max over valid coordinates are modeled over integers here.
-- Signed zeros and representative binary64 coordinates are checked by the probe.
structure Interval where
  low : Int
  high : Int

def Interval.point (x : Int) : Interval := ⟨x, x⟩

def Interval.merge (a b : Interval) : Interval := ⟨min a.low b.low, max a.high b.high⟩

def Interval.inside (a b : Interval) : Prop := b.low ≤ a.low ∧ a.high ≤ b.high

def Interval.contains (range : Interval) (x : Int) : Prop := range.low ≤ x ∧ x ≤ range.high

private theorem interval_merge_inside (left right target : Interval) :
    (left.merge right).inside target ↔ left.inside target ∧ right.inside target := by
  simp only [Interval.merge, Interval.inside, Int.le_min, Int.max_le]
  omega

structure Point where
  latitude : Int
  longitude : Int

structure Box where
  latitudes : Interval
  longitudes : Interval

def Box.point (p : Point) : Box := ⟨Interval.point p.latitude, Interval.point p.longitude⟩

def Box.merge (a b : Box) : Box := ⟨a.latitudes.merge b.latitudes, a.longitudes.merge b.longitudes⟩

def Box.inside (a b : Box) : Prop :=
  a.latitudes.inside b.latitudes ∧ a.longitudes.inside b.longitudes

def Box.contains (box : Box) (p : Point) : Prop :=
  box.latitudes.contains p.latitude ∧ box.longitudes.contains p.longitude

def combine : Option Box → Option Box → Option Box
  | none, right => right
  | left, none => left
  | some left, some right => some (left.merge right)

def collect (points : List Point) : Option Box :=
  points.foldr (fun p box => combine (some (Box.point p)) box) none

def within (box : Box) : Option Box → Prop
  | none => True
  | some found => found.inside box

private theorem within_combine (box : Box) (left right : Option Box) :
    within box (combine left right) ↔ within box left ∧ within box right := by
  cases left <;> cases right <;>
    simp [within, combine, Box.inside, Box.merge, interval_merge_inside, and_assoc,
      and_left_comm, and_comm]

theorem collect_empty : collect [] = none := rfl

theorem collect_append (first second : List Point) :
    collect (first ++ second) = combine (collect first) (collect second) := by
  have assoc (a b c : Option Box) : combine (combine a b) c = combine a (combine b c) := by
    cases a <;> cases b <;> cases c <;>
      simp [combine, Box.merge, Interval.merge, Int.min_assoc, Int.max_assoc]
  induction first with
  | nil => rfl
  | cons p tail ih =>
    simp only [collect, List.cons_append, List.foldr_cons] at ih ⊢
    rw [ih, assoc]

theorem collect_within_iff (box : Box) (points : List Point) :
    within box (collect points) ↔ ∀ p ∈ points, box.contains p := by
  induction points with
  | nil => simp [collect, within]
  | cons p tail ih =>
    change within box (combine (some (Box.point p)) (collect tail)) ↔
      ∀ p' ∈ p :: tail, box.contains p'
    rw [within_combine, ih, List.forall_mem_cons]
    rfl

theorem collect_is_least (points : List Point) (out : Box) (found : collect points = some out) :
    (∀ p ∈ points, out.contains p) ∧
      ∀ box, (∀ p ∈ points, box.contains p) → out.inside box := by
  constructor
  · apply (collect_within_iff out points).mp
    rw [found]
    exact ⟨⟨Int.le_refl _, Int.le_refl _⟩, ⟨Int.le_refl _, Int.le_refl _⟩⟩
  · intro box covers
    have enclosed := (collect_within_iff box points).mpr covers
    rw [found] at enclosed
    exact enclosed

end Bounds

namespace Fix

inductive Kind where
  | none | dim2 | dim3 | dgps | pps
  deriving DecidableEq

def render : Kind → String
  | .none => "none"
  | .dim2 => "2d"
  | .dim3 => "3d"
  | .dgps => "dgps"
  | .pps => "pps"

def parse (name : String) : Option Kind :=
  if name = "none" then some .none else
  if name = "2d" then some .dim2 else
  if name = "3d" then some .dim3 else
  if name = "dgps" then some .dgps else
  if name = "pps" then some .pps else none

theorem parse_render (value : Kind) : parse (render value) = some value := by
  cases value <;> unfold parse render <;> decide

theorem parse_schema_codes (name : String) :
    (parse name).isSome = true ↔ name = "none" ∨ name = "2d" ∨ name = "3d" ∨
      name = "dgps" ∨ name = "pps" := by
  by_cases h0 : name = "none" <;> by_cases h1 : name = "2d" <;>
    by_cases h2 : name = "3d" <;> by_cases h3 : name = "dgps" <;>
    by_cases h4 : name = "pps" <;> simp [parse, h0, h1, h2, h3, h4]

end Fix

namespace Email

abbrev Address := List Char × List Char

private def splitFirstAt : List Char → Option Address
  | [] => none
  | c :: tail =>
    if c = '@' then some ([], tail)
    else (splitFirstAt tail).map (fun (localPart, domain) => (c :: localPart, domain))

def render (address : Address) : List Char := address.1 ++ '@' :: address.2

def parse (address : List Char) : Option Address :=
  match splitFirstAt address with
  | some ((c :: localPart), (d :: domain)) => some (c :: localPart, d :: domain)
  | _ => none

private theorem split_render (localPart domain : List Char) (noAt : '@' ∉ localPart) :
    splitFirstAt (render (localPart, domain)) = some (localPart, domain) := by
  induction localPart with
  | nil => simp [render, splitFirstAt]
  | cons c tail ih =>
    have head : c ≠ '@' := fun same => noAt (by simp [same])
    have rest : '@' ∉ tail := fun hit => noAt (List.mem_cons_of_mem _ hit)
    simp only [render, List.cons_append, splitFirstAt, head, ite_false] at ih ⊢
    rw [ih rest]
    rfl

theorem parse_render (localPart domain : List Char) (localNonempty : localPart ≠ [])
    (domainNonempty : domain ≠ []) (noAt : '@' ∉ localPart) :
    parse (render (localPart, domain)) = some (localPart, domain) := by
  unfold parse
  rw [split_render localPart domain noAt]
  cases localPart <;> cases domain <;> simp_all

theorem empty_local_serialization_witness : parse (render ([], ['x'])) = none := by decide

theorem at_in_local_serialization_witness :
    parse (render (['a', '@', 'b'], ['c'])) = some (['a'], ['b', '@', 'c']) := by decide

end Email

namespace TextAndTime

def trim (whitespace : Char → Bool) (value : Option (List Char)) : Option (List Char) :=
  match value with
  | none => none
  | some text =>
    if text.all whitespace then none
    else some (((text.dropWhile whitespace).reverse.dropWhile whitespace).reverse)

theorem trim_blank (whitespace : Char → Bool) (text : List Char)
    (blank : text.all whitespace = true) : trim whitespace (some text) = none := by
  simp [trim, blank]

-- XSD decimal allows these characters only. The full lexical grammar constrains
-- their placement too, which is not needed to reject these concrete witnesses.
def decimalCharacter (c : Char) : Bool := c.isDigit || c == '+' || c == '-' || c == '.'

theorem elevation_with_units_is_not_xsd_decimal : "12meters".toList.all decimalCharacter = false := by
  unfold decimalCharacter
  decide

theorem nan_is_not_xsd_decimal : "NaN".toList.all decimalCharacter = false := by
  unfold decimalCharacter
  decide

def personIsEmpty (name : Option String) (email : Option Email.Address)
    (link : Option String) : Bool := name.isNone && email.isNone && link.isNone

theorem person_empty_iff (name : Option String) (email : Option Email.Address)
    (link : Option String) :
    personIsEmpty name email link = true ↔ name = none ∧ email = none ∧ link = none := by
  cases name <;> cases email <;> cases link <;> simp [personIsEmpty]

def nanosecondsPerSecond : Int := 1000000000

-- Instants writes these two components separately and reads them using Instant.ofEpochSecond.
def normalizeInstant (seconds nanos : Int) : Int × Int :=
  (seconds + nanos / nanosecondsPerSecond, nanos % nanosecondsPerSecond)

theorem instant_components_roundtrip (seconds nanos : Int)
    (normalized : 0 ≤ nanos ∧ nanos < nanosecondsPerSecond) :
    normalizeInstant seconds nanos = (seconds, nanos) := by
  rw [normalizeInstant, Int.ediv_eq_zero_of_lt normalized.1 normalized.2,
    Int.emod_eq_of_lt normalized.1 normalized.2, Int.add_zero]

-- Format writes Duration.getSeconds and parses that integer with Duration.ofSeconds.
def gpxDurationRoundtrip (seconds : Int) : Int × Int := (seconds, 0)

theorem gpx_duration_preserves_only_whole_seconds (seconds nanos : Int) :
    gpxDurationRoundtrip seconds = (seconds, nanos) ↔ nanos = 0 := by
  simp [gpxDurationRoundtrip, eq_comm]

-- This projection models the millisecond-precision proxy for nonnegative durations
-- that fit in a signed Java long number of milliseconds.
def binaryDurationRoundtrip (nanos : Nat) : Nat := nanos / 1000000 * 1000000

theorem binary_duration_preserves_only_whole_milliseconds (nanos : Nat) :
    binaryDurationRoundtrip nanos = nanos ↔ nanos % 1000000 = 0 := by
  have normalized := Nat.mod_add_div nanos 1000000
  unfold binaryDurationRoundtrip
  omega

theorem copyright_single_digit_year_lacks_four_digits : ¬ (4 ≤ "1".toList.length) := by
  decide

theorem copyright_year_with_timezone_is_not_an_unsigned_integer :
    "2024Z".toList.all Char.isDigit = false := by decide

-- Both TimeFormat regexes require a four-digit year with no sign.
def dateTimeYearAccepted (year : String) : Prop :=
  year.toList.length = 4 ∧ year.toList.all Char.isDigit = true

theorem four_digit_year_accepted : dateTimeYearAccepted "2000" := by
  unfold dateTimeYearAccepted
  decide

theorem expanded_year_rejected : ¬ (dateTimeYearAccepted "+10000") := by
  unfold dateTimeYearAccepted
  decide

theorem bce_year_rejected : ¬ (dateTimeYearAccepted "-0001") := by
  unfold dateTimeYearAccepted
  decide

theorem unsigned_expanded_year_rejected : ¬ (dateTimeYearAccepted "10000") := by
  unfold dateTimeYearAccepted
  decide

end TextAndTime

end JPX.Values
