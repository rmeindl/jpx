import Lean.Elab.Tactic.Omega

namespace JPX.XmlCodec

set_option warningAsError true

inductive Version where
  | v10
  | v11
  deriving DecidableEq, Repr

def versionText : Version → String
  | .v10 => "1.0"
  | .v11 => "1.1"

def namespaceUri : Version → String
  | .v10 => "http://www.topografix.com/GPX/1/0"
  | .v11 => "http://www.topografix.com/GPX/1/1"

def parseVersion (value : String) : Option Version :=
  if value = "1.0" then some .v10
  else if value = "1.1" then some .v11
  else none

theorem parseVersion_roundTrip (version : Version) :
    parseVersion (versionText version) = some version := by
  cases version <;> decide

structure Root where
  localName : String
  uri : Option String
  version : Option String
  creator : Option String

structure Header where
  selectedGrammar : Version
  reportedVersion : Version
  creator : String
  deriving DecidableEq

def writeRoot (version : Version) (creator : String) : Root :=
  ⟨"gpx", some (namespaceUri version), some (versionText version), some creator⟩

-- This model starts at a well-formed XML root event and covers header handling alone.
def strictReadHeader (configuration : Version) (root : Root) : Option Header := do
  if root.localName != "gpx" then
    none
  else
    let text ← root.version
    let reported ← parseVersion text
    some ⟨configuration, reported, root.creator.getD "JPX - https://github.com/jenetics/jpx"⟩

def validRootHeader (version : Version) (root : Root) : Prop :=
  root.localName = "gpx" ∧ root.uri = some (namespaceUri version) ∧
    root.version = some (versionText version) ∧ root.creator.isSome = true

theorem strictReadHeader_roundTrip (version : Version) (creator : String) :
    strictReadHeader version (writeRoot version creator) = some ⟨version, version, creator⟩ := by
  simp [strictReadHeader, writeRoot, parseVersion_roundTrip]

theorem strictReadHeader_ignores_namespace (configuration : Version) (root : Root)
    (uri : Option String) :
    strictReadHeader configuration { root with uri := uri } =
      strictReadHeader configuration root := by
  rfl

theorem strictReadHeader_missing_creator_witness :
    let root : Root := { writeRoot .v11 "" with creator := none }
    strictReadHeader .v11 root =
      some ⟨.v11, .v11, "JPX - https://github.com/jenetics/jpx"⟩ ∧
      ¬ validRootHeader .v11 root := by
  unfold strictReadHeader writeRoot validRootHeader parseVersion versionText namespaceUri
  decide

theorem strictReadHeader_mixed_grammar_witness (creator : String) :
    strictReadHeader .v11 (writeRoot .v10 creator) = some ⟨.v11, .v10, creator⟩ := by
  simp [strictReadHeader, writeRoot, parseVersion_roundTrip]

structure BoundsFields (α : Type) where
  root : Option α
  metadata : Option α

def readBounds (version : Version) (fields : BoundsFields α) : Option α :=
  match version with
  | .v10 => fields.root
  | .v11 => fields.metadata

-- GPX.writers writes nested Metadata only in V11 and has no V10 root bounds entry.
def writeBounds (version : Version) (bounds : Option α) : BoundsFields α :=
  ⟨none, if version = .v11 then bounds else none⟩

theorem v10_bounds_are_dropped (bounds : α) :
    readBounds .v10 ⟨some bounds, none⟩ = some bounds ∧
      readBounds .v10 (writeBounds .v10 (some bounds)) = none :=
  ⟨rfl, rfl⟩

theorem v11_bounds_roundTrip (bounds : Option α) :
    readBounds .v11 (writeBounds .v11 bounds) = bounds := by
  rfl

-- GPX 1.1 wptType omits speed; the Java reader and writer both register it for V10 and V11.
def schemaAllowsSpeed (version : Version) : Bool :=
  version == .v10

def writerEmitsSpeed (speed : Option α) : Bool :=
  speed.isSome

theorem v11_waypoint_speed_witness (speed : α) :
    writerEmitsSpeed (some speed) = true ∧ schemaAllowsSpeed .v11 = false := by
  exact ⟨rfl, rfl⟩

inductive ElementEvent where
  | comment
  | characterData
  | child (hasNext : Bool)

-- ElemReader starts with hasNext = false. Its COMMENT branch consumes the event
-- without assigning hasNext, while its CHARACTERS branch sets the flag to true.
def shouldReadNext (continuing : Bool) : ElementEvent → Bool
  | .comment => continuing
  | .characterData => true
  | .child hasNext => hasNext

theorem first_comment_terminates :
    shouldReadNext false .comment = false ∧
      shouldReadNext (shouldReadNext false .characterData) .comment = true := by
  decide

namespace Binary

def zigZag (value : BitVec width) : BitVec width :=
  (value <<< 1) ^^^ (value.sshiftRight (width - 1))

def unZigZag (value : BitVec width) : BitVec width :=
  (value >>> 1) ^^^ -(value &&& 1)

private theorem shiftedSign (value : BitVec (width + 1)) (i : Nat) (inside : i < width + 1) :
    (value.sshiftRight width).getLsbD i = value.msb := by
  rw [BitVec.getLsbD_sshiftRight]
  by_cases first : i = 0
  · subst i
    simp [BitVec.msb_eq_getLsbD_last]
  · have beyond : ¬ width + i < width + 1 := by omega
    simp [beyond, show ¬ width + 1 ≤ i by omega]

private theorem negatedLowBit (value : BitVec (width + 1)) (i : Nat) (inside : i < width + 1) :
    (-(value &&& 1)).getLsbD i = value.getLsbD 0 := by
  change (-(value &&& 1#(width + 1))).getLsbD i = value.getLsbD 0
  rw [BitVec.and_one_eq_setWidth_ofBool_getLsbD]
  cases low : value.getLsbD 0
  · change (-(BitVec.setWidth (width + 1) 0#1)).getLsbD i = false
    simp
  · change (-(BitVec.setWidth (width + 1) 1#1)).getLsbD i = true
    rw [BitVec.setWidth_ofNat_one_eq_ofNat_one_of_lt (by decide : 0 < 1),
      BitVec.neg_one_eq_allOnes]
    simp [inside]

theorem unZigZag_zigZag (value : BitVec (width + 1)) :
    unZigZag (zigZag value) = value := by
  have low : (zigZag value).getLsbD 0 = value.msb := by
    change ((value <<< 1) ^^^ value.sshiftRight width).getLsbD 0 = value.msb
    rw [BitVec.getLsbD_xor, shiftedSign value 0 (by omega)]
    simp
  apply BitVec.eq_of_getLsbD_eq_iff.mpr
  intro i inside
  unfold unZigZag
  rw [BitVec.getLsbD_xor, negatedLowBit _ i inside, low, BitVec.getLsbD_ushiftRight]
  by_cases lower : 1 + i < width + 1
  · have sourceBit : (1 + i) - 1 = i := by omega
    change (((value <<< 1) ^^^ value.sshiftRight width).getLsbD (1 + i) ^^ value.msb) =
      value.getLsbD i
    rw [BitVec.getLsbD_xor, shiftedSign value (1 + i) lower, BitVec.getLsbD_shiftLeft]
    simp [lower, sourceBit]
  · have bound : width + 1 ≤ 1 + i := by omega
    rw [BitVec.getLsbD_of_ge _ _ bound]
    have last : i = width := by omega
    subst i
    simp [BitVec.msb_eq_getLsbD_last]

-- Java unrolls this base-128 digit loop 5 times for int and 10 times for long.
def writeDigits : Nat → Nat → List Nat
  | 0, _ => []
  | count + 1, n =>
    if n < 128 then [n]
    else (n % 128 + 128) :: writeDigits count (n / 128)

-- This reader models value recovery for canonical encodings, where each digit's
-- continuation flag agrees with whether another byte follows.
def readDigits : List Nat → Nat
  | [] => 0
  | byte :: rest =>
    byte % 128 + (if 128 ≤ byte then 128 * readDigits rest else 0)

theorem readDigits_writeDigits (count n : Nat) (fits : n < 128 ^ count) :
    readDigits (writeDigits count n) = n := by
  induction count generalizing n with
  | zero =>
    simp only [Nat.pow_zero] at fits
    have zero : n = 0 := by omega
    simp [writeDigits, readDigits, zero]
  | succ count ih =>
    by_cases small : n < 128
    · have low : ¬128 ≤ n := by omega
      simp [writeDigits, readDigits, small, low, Nat.mod_eq_of_lt small]
    · have fitsTail : n / 128 < 128 ^ count := by
        apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 128)).mpr
        simpa [Nat.pow_succ] using fits
      have continuation : 128 ≤ n % 128 + 128 := by omega
      simp only [writeDigits, small, ite_false, readDigits, continuation, ite_true,
        ih _ fitsTail]
      omega

theorem writeDigits_length (count n : Nat) :
    (writeDigits count n).length ≤ count := by
  induction count generalizing n with
  | zero => exact Nat.le_refl 0
  | succ count ih =>
    by_cases small : n < 128
    · simp [writeDigits, small]
    · simp [writeDigits, small, ih]

def writeInt (value : BitVec 32) : List Nat :=
  writeDigits 5 (zigZag value).toNat

def readInt (bytes : List Nat) : BitVec 32 :=
  unZigZag (BitVec.ofNat 32 (readDigits bytes))

def writeLong (value : BitVec 64) : List Nat :=
  writeDigits 10 (zigZag value).toNat

def readLong (bytes : List Nat) : BitVec 64 :=
  unZigZag (BitVec.ofNat 64 (readDigits bytes))

theorem int_roundTrip (value : BitVec 32) : readInt (writeInt value) = value := by
  have fits : (zigZag value).toNat < 128 ^ 5 :=
    Nat.lt_of_lt_of_le (zigZag value).isLt (by decide)
  simp [readInt, writeInt, readDigits_writeDigits 5 _ fits, unZigZag_zigZag]

theorem long_roundTrip (value : BitVec 64) : readLong (writeLong value) = value := by
  have fits : (zigZag value).toNat < 128 ^ 10 :=
    Nat.lt_of_lt_of_le (zigZag value).isLt (by decide)
  simp [readLong, writeLong, readDigits_writeDigits 10 _ fits, unZigZag_zigZag]

theorem int_length (value : BitVec 32) : (writeInt value).length ≤ 5 :=
  writeDigits_length 5 _

theorem long_length (value : BitVec 64) : (writeLong value).length ≤ 10 :=
  writeDigits_length 10 _

-- WayPoint stores the age of DGPS data in milliseconds. Nonnegative ages are
-- modeled in nanoseconds within Duration.toMillis's non-overflowing range.
def roundTripAgeNanos (age : Nat) : Nat :=
  age / 1000000 * 1000000

theorem age_roundTrip_iff_millisecond_aligned (age : Nat) :
    roundTripAgeNanos age = age ↔ age % 1000000 = 0 := by
  unfold roundTripAgeNanos
  omega

theorem age_roundTrip_loses_one_nanosecond : roundTripAgeNanos 1000001 = 1000000 := by
  decide

end Binary

namespace SerialProxy

inductive Kind where
  | bounds | copyright | degrees | dgpsStation | email | gpx
  | latitude | length | link | longitude | metadata | person
  | route | speed | track | trackSegment | uint | wayPoint
  deriving DecidableEq

def writeTag : Kind → Nat
  | .bounds => 1
  | .copyright => 2
  | .degrees => 3
  | .dgpsStation => 4
  | .email => 5
  | .gpx => 6
  | .latitude => 7
  | .length => 8
  | .link => 9
  | .longitude => 10
  | .metadata => 11
  | .person => 12
  | .route => 13
  | .speed => 14
  | .track => 15
  | .trackSegment => 16
  | .uint => 17
  | .wayPoint => 18

def readTag : Nat → Option Kind
  | 1 => some .bounds
  | 2 => some .copyright
  | 3 => some .degrees
  | 4 => some .dgpsStation
  | 5 => some .email
  | 6 => some .gpx
  | 7 => some .latitude
  | 8 => some .length
  | 9 => some .link
  | 10 => some .longitude
  | 11 => some .metadata
  | 12 => some .person
  | 13 => some .route
  | 14 => some .speed
  | 15 => some .track
  | 16 => some .trackSegment
  | 17 => some .uint
  | 18 => some .wayPoint
  | _ => none

theorem readTag_writeTag (kind : Kind) : readTag (writeTag kind) = some kind := by
  cases kind <;> rfl

theorem tags_are_unique (first second : Kind) (same : writeTag first = writeTag second) :
    first = second := by
  simpa only [readTag_writeTag, Option.some.injEq] using congrArg readTag same

theorem tags_fit_a_byte (kind : Kind) : writeTag kind < 256 := by
  cases kind <;> decide

end SerialProxy
end JPX.XmlCodec
