import Lean.Elab.Tactic.Omega

namespace JPX.LocationFormat

set_option warningAsError true

structure Location (Coordinate Elevation : Type) where
  latitude : Option Coordinate
  longitude : Option Coordinate
  elevation : Option Elevation

def toPoint (location : Location Coordinate Elevation) :
    Option (Coordinate × Coordinate × Option Elevation) :=
  location.latitude.bind fun lat =>
    location.longitude.map fun lon => (lat, lon, location.elevation)

theorem toPoint_iff_coordinates_present (location : Location Coordinate Elevation) :
    (toPoint location).isSome = (location.latitude.isSome && location.longitude.isSome) := by
  rcases location with ⟨lat, lon, elevation⟩
  cases lat <;> cases lon <;> rfl

theorem toPoint_keeps_optional_elevation (lat lon : Coordinate) (elevation : Option Elevation) :
    toPoint ⟨some lat, some lon, elevation⟩ = some (lat, lon, elevation) := by
  rfl

-- CompositeFormat joins all available pieces or reports an absent field.
-- OptionalFormat turns an absent composite into the empty output.
def composite : List (Option String) → Option String
  | [] => some ""
  | head :: tail => head.bind fun text => (composite tail).map (text ++ ·)

def optionalOutput (pieces : List (Option String)) : String :=
  (composite pieces).getD ""

theorem composite_requires_all_pieces (pieces : List (Option String)) :
    (composite pieces).isSome = pieces.all Option.isSome := by
  induction pieces with
  | nil => rfl
  | cons piece tail ih =>
    cases piece
    · rfl
    · simp [composite, ih]

theorem optional_output_omits_incomplete_group (pieces : List (Option String))
    (missing : pieces.all Option.isSome = false) : optionalOutput pieces = "" := by
  have absent : (composite pieces).isSome = false :=
    (composite_requires_all_pieces pieces).trans missing
  cases result : composite pieces <;> simp_all [optionalOutput]

-- Parsers share mutable cursor, error position and builder state. These
-- outcomes carry that state through success, a ParseException or a bounds
-- exception. Only the ParseException is caught by OptionalFormat.
inductive Outcome (State : Type) where
  | success (state : State)
  | mismatch (state : State)
  | outOfBounds (state : State)

def parseOptional (initial : State) : Outcome State → Outcome State
  | .success state => .success state
  | .mismatch _ => .success initial
  | .outOfBounds state => .outOfBounds state

theorem optional_parse_rolls_back_mismatch (initial partialState : State) :
    parseOptional initial (.mismatch partialState) = .success initial := by
  rfl

theorem optional_parse_propagates_bounds_error (initial partialState : State) :
    parseOptional initial (.outOfBounds partialState) = .outOfBounds partialState := by
  rfl

def fixedWidthSlice (inputLength cursor width : Nat) : Outcome Nat :=
  if inputLength < cursor + width then .outOfBounds cursor else .success (cursor + width)

theorem optional_fixed_width_field_fails_when_input_ends (inputLength width : Nat)
    (positive : 0 < width) :
    parseOptional inputLength (fixedWidthSlice inputLength inputLength width) =
      .outOfBounds inputLength := by
  have short : inputLength < inputLength + width := by omega
  simp [parseOptional, fixedWidthSlice, short]

-- ConstFormat.parse skips the comparison entirely when the slice is short.
def parseLiteral (literal input : List Char) (cursor : Nat) : Outcome Nat :=
  let finish := cursor + literal.length
  if finish ≤ input.length then
    if (input.drop cursor).take literal.length = literal then .success finish
    else .mismatch cursor
  else
    .success cursor

def wholeLiteralParseAccepted (literal input : List Char) (cursor : Nat) : Prop :=
  match parseLiteral literal input cursor with
  | .success position => position = input.length
  | _ => False

theorem required_trailing_literal_ignored_at_end (literal input : List Char)
    (nonempty : 0 < literal.length) :
    wholeLiteralParseAccepted literal input input.length := by
  have short : ¬ input.length + literal.length ≤ input.length := by omega
  simp [wholeLiteralParseAccepted, parseLiteral, short]

-- Exact integer arcseconds isolate the degree-token sign test from
-- DecimalFormat rounding and floating-point conversion. Java's check
-- `degrees < 0.0` is false for a parsed degree token of negative zero.
def parsedArcSeconds (minus : Bool) (degrees minutes seconds : Nat) : Int :=
  let magnitude : Int := (degrees * 3600 + minutes * 60 + seconds : Nat)
  if minus && degrees != 0 then -magnitude else magnitude

def intendedArcSeconds (minus : Bool) (degrees minutes seconds : Nat) : Int :=
  let magnitude : Int := (degrees * 3600 + minutes * 60 + seconds : Nat)
  if minus then -magnitude else magnitude

theorem negative_subdegree_sign_is_lost (minutes seconds : Nat)
    (positive : 0 < minutes * 60 + seconds) :
    parsedArcSeconds true 0 minutes seconds ≠ intendedArcSeconds true 0 minutes seconds := by
  simp [parsedArcSeconds, intendedArcSeconds]
  omega

theorem negative_half_degree_counterexample :
    parsedArcSeconds true 0 30 0 = 1800 ∧ intendedArcSeconds true 0 30 0 = -1800 := by
  unfold parsedArcSeconds intendedArcSeconds
  decide

-- Builder.validate collects numeric fields from the top-level list. The
-- optional composite is an individual format, so its children are hidden.
inductive AxisField where
  | degrees
  | minutes
  | seconds
  deriving BEq

inductive AxisFormat where
  | field (value : AxisField)
  | optional (children : List AxisField)

def topLevelFields : List AxisFormat → List AxisField
  | [] => []
  | .field value :: tail => value :: topLevelFields tail
  | .optional _ :: tail => topLevelFields tail

def fieldsIncludingOptional : List AxisFormat → List AxisField
  | [] => []
  | .field value :: tail => value :: fieldsIncludingOptional tail
  | .optional children :: tail => children ++ fieldsIncludingOptional tail

def unitDependencies (fields : List AxisField) : Bool :=
  (!fields.contains .minutes || fields.contains .degrees) &&
    (!fields.contains .seconds || fields.contains .minutes)

theorem optional_minute_field_bypasses_degree_requirement :
    unitDependencies (topLevelFields [.optional [.minutes]]) = true ∧
      unitDependencies (fieldsIncludingOptional [.optional [.minutes]]) = false := by
  decide

-- Exact decomposition before rendering latitude/longitude components.
def fromArcSeconds (ticks : Nat) : Nat × Nat × Nat :=
  (ticks / 3600, ticks / 60 % 60, ticks % 60)

theorem arcSeconds_decompose_and_recombine (ticks : Nat) :
    let (degrees, minutes, seconds) := fromArcSeconds ticks
    degrees * 3600 + minutes * 60 + seconds = ticks ∧ minutes < 60 ∧ seconds < 60 := by
  simp only [fromArcSeconds]
  omega

-- Half a centisecond is 5 milliseconds. 59.999 is past the midpoint
-- between 59.99 and 60, so independent seconds rounding prints 60.00.
theorem standalone_seconds_rounding_can_reach_60 :
    (59_999 + 5) / 10 = (6_000 : Nat) := by
  decide

end JPX.LocationFormat
