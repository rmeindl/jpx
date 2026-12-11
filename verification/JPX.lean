import Lean.Elab.Tactic.Omega
import JPX.Core
import JPX.Geometry
import JPX.LocationFormat
import JPX.Values
import JPX.XmlCodec

namespace JPX

set_option warningAsError true

namespace Filters

structure Track (Header Segment : Type) where
  header : Header
  classification : Option String
  segments : List Segment

-- Track.toBuilder copies the other fields and leaves the builder's type unset.
def toBuilderValues (track : Track Header Segment) : Track Header Segment :=
  { track with classification := none }

theorem toBuilder_drops_classification (track : Track Header Segment) (classification : String)
    (present : track.classification = some classification) :
    toBuilderValues track ≠ track := by
  intro same
  have mismatch : (none : Option String) = some classification :=
    (congrArg Track.classification same).trans present
  cases mismatch

def mergeSegments (segments : List (List Point)) : List (List Point) :=
  [segments.flatten]

private theorem flatten_eq_foldr (lists : List (List α)) :
    lists.flatten = lists.foldr List.append [] := by
  induction lists with
  | nil => rfl
  | cons head tail ih =>
    simp only [List.flatten_cons, List.foldr_cons, List.append_eq, ih]

theorem mergeSegments_spec (segments : List (List Point)) :
    mergeSegments segments = [segments.foldr List.append []] := by
  simp only [mergeSegments, flatten_eq_foldr]

private def trackSegments (tracks : List (Track Header Segment)) : List Segment :=
  (tracks.map Track.segments).flatten

private theorem trackSegments_eq_foldr (tracks : List (Track Header Segment)) :
    trackSegments tracks = tracks.foldr (fun track acc => track.segments ++ acc) [] := by
  induction tracks with
  | nil => rfl
  | cons first rest ih =>
    simp only [trackSegments, List.map_cons, List.flatten_cons, List.foldr_cons] at *
    rw [ih]

def mergeTracks (tracks : List (Track Header Segment)) : List (Track Header Segment) :=
  match tracks with
  | [] => []
  | first :: _ => [{ toBuilderValues first with segments := trackSegments tracks }]

def fullyMergeTracks (tracks : List (Track Header (List Point))) :
    List (Track Header (List Point)) :=
  match tracks with
  | [] => []
  | first :: _ => [{ toBuilderValues first with segments := [(trackSegments tracks).flatten] }]

theorem mergeTracks_nonempty (first : Track Header Segment) (rest : List (Track Header Segment)) :
    mergeTracks (first :: rest) =
      [⟨first.header, none, (first :: rest).foldr (fun track acc => track.segments ++ acc) []⟩] := by
  simp only [mergeTracks, toBuilderValues, trackSegments_eq_foldr]

theorem fullyMergeTracks_nonempty (first : Track Header (List Point))
    (rest : List (Track Header (List Point))) :
    let segments := (first :: rest).foldr (fun track acc => track.segments ++ acc) []
    fullyMergeTracks (first :: rest) =
      [⟨first.header, none, [segments.foldr List.append []]⟩] := by
  simp only [fullyMergeTracks, toBuilderValues, trackSegments_eq_foldr, flatten_eq_foldr]

theorem mergeTracks_empty (Header Segment : Type) :
    mergeTracks ([] : List (Track Header Segment)) = [] := by
  rfl

theorem fullyMergeTracks_empty (Header Point : Type) :
    fullyMergeTracks ([] : List (Track Header (List Point))) = [] := by
  rfl

end Filters

namespace Longitude

private def signMask : Nat := 0x8000000000000000
private def infinityMagnitude : Nat := 0x7ff0000000000000
private def maxMagnitude : Nat := 0x4066800000000000

private def negative (bits : BitVec 64) : Prop :=
  signMask ≤ bits.toNat

private def magnitude (bits : BitVec 64) : Nat :=
  if signMask ≤ bits.toNat then bits.toNat - signMask else bits.toNat

private def isNaN (bits : BitVec 64) : Prop :=
  infinityMagnitude < magnitude bits

-- Double.compare ranks every NaN above finite values, regardless of its sign bit.
private def javaBelowMinimum (bits : BitVec 64) : Prop :=
  ¬ isNaN bits ∧ negative bits ∧ maxMagnitude < magnitude bits

private def javaAboveMaximum (bits : BitVec 64) : Prop :=
  isNaN bits ∨ (¬ negative bits ∧ maxMagnitude < magnitude bits)

def javaAccepts (bits : BitVec 64) : Prop :=
  ¬ (javaBelowMinimum bits ∨ javaAboveMaximum bits)

-- This projects the XSD decimal range onto the numeric values of binary64 inputs.
def gpx11Accepts (bits : BitVec 64) : Prop :=
  if signMask ≤ bits.toNat then magnitude bits ≤ maxMagnitude
  else magnitude bits < maxMagnitude

theorem javaAccepts_iff_gpx11_or_positive180 (bits : BitVec 64) :
    javaAccepts bits ↔ gpx11Accepts bits ∨ bits.toNat = maxMagnitude := by
  by_cases sign : signMask ≤ bits.toNat <;>
    simp [javaAccepts, javaBelowMinimum, javaAboveMaximum, isNaN, negative,
      gpx11Accepts, magnitude, sign] <;>
    unfold signMask infinityMagnitude maxMagnitude at * <;>
    omega

theorem positive180_counterexample :
    javaAccepts 0x4066800000000000#64 ∧ ¬ gpx11Accepts 0x4066800000000000#64 := by
  unfold javaAccepts javaBelowMinimum javaAboveMaximum isNaN negative gpx11Accepts magnitude
  decide

-- Positive binary64 numbers in [128, 256) have 2^45 units per degree.
-- The strict distance bound places the input within half a decimal step of 180,
-- so 180 is the unique nearest output with eight fractional digits.
theorem nextDown180_rounding_witness :
    let bits := 0x40667fffffffffff#64
    let unitsPerDegree := 2 ^ 45
    let decimalScale := 10 ^ 8
    let scaledInput := (2 ^ 52 + bits.toNat % (2 ^ 52)) * decimalScale
    let scaled180 := 180 * unitsPerDegree * decimalScale
    gpx11Accepts bits ∧ bits.toNat / (2 ^ 52) = 1023 + 7 ∧
      scaledInput < scaled180 ∧ 2 * (scaled180 - scaledInput) < unitsPerDegree := by
  unfold gpx11Accepts magnitude
  decide

end Longitude
end JPX
