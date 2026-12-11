import Lean.Elab.Tactic.Omega

namespace JPX.Geometry

set_option warningAsError true

-- LengthCollector stores the first and most recent point. Edges stand for
-- successive calls to Geoid.distance (before floating-point summation).
structure CollectorState (Point : Type) where
  first : Option Point
  latest : Option Point
  reversedEdges : List (Point × Point)

def addPoint (state : CollectorState Point) (point : Point) : CollectorState Point :=
  { first := state.first.orElse (fun _ => some point)
    latest := some point
    reversedEdges := match state.latest with
      | none => state.reversedEdges
      | some previous => (previous, point) :: state.reversedEdges }

def collectPath (points : List Point) : CollectorState Point :=
  points.foldl addPoint ⟨none, none, []⟩

def edgesFrom (previous : Point) : List Point → List (Point × Point)
  | [] => []
  | point :: tail => (previous, point) :: edgesFrom point tail

def pathEdges : List Point → List (Point × Point)
  | [] => []
  | first :: tail => edgesFrom first tail

def tourEdges (state : CollectorState Point) : List (Point × Point) :=
  state.reversedEdges.reverse ++
    (match state.latest, state.first with
    | some latest, some first => [(latest, first)]
    | _, _ => [])

private theorem collectTail (first previous : Point) (tail : List Point)
    (reversedEdges : List (Point × Point)) :
    tail.foldl addPoint ⟨some first, some previous, reversedEdges⟩ =
      ⟨some first, some (tail.getLastD previous), (edgesFrom previous tail).reverse ++ reversedEdges⟩ := by
  induction tail generalizing previous reversedEdges with
  | nil => simp [edgesFrom]
  | cons point tail ih =>
    change tail.foldl addPoint ⟨some first, some point, (previous, point) :: reversedEdges⟩ = _
    rw [ih, List.getLastD_cons]
    simp [edgesFrom, List.append_assoc]

theorem openPath_calls_ordered_adjacent_edges (points : List Point) :
    (collectPath points).reversedEdges.reverse = pathEdges points := by
  cases points with
  | nil => rfl
  | cons first tail =>
    change (tail.foldl addPoint ⟨some first, some first, []⟩).reversedEdges.reverse = _
    rw [collectTail]
    simp [pathEdges]

theorem closedTour_adds_last_to_first (first : Point) (tail : List Point) :
    tourEdges (collectPath (first :: tail)) =
      pathEdges (first :: tail) ++ [(tail.getLastD first, first)] := by
  change tourEdges (tail.foldl addPoint ⟨some first, some first, []⟩) = _
  rw [collectTail]
  simp [tourEdges, pathEdges]

theorem emptyTour_has_no_edges (Point : Type) :
    tourEdges (collectPath ([] : List Point)) = [] := by
  rfl

-- Geoid.distance uses a postincrement guard, so the repeat condition can
-- allow body 1001, although any exit after body 999 reports nonconvergence.
def shouldRepeat (completedBodies : Nat) (stillChanging : Bool) : Bool :=
  decide (completedBodies ≤ 1000) && stillChanging

def acceptsOnExit (completedBodies : Nat) : Prop := completedBodies < 1000

theorem distance_can_attempt_body_1001 :
    shouldRepeat 1000 true = true ∧ shouldRepeat 1001 true = false := by
  decide

theorem distance_rejects_convergence_at_limit :
    shouldRepeat 1000 false = false ∧ ¬ acceptsOnExit 1000 := by
  unfold acceptsOnExit
  decide

-- Magnitude is the low 63 bits of a binary64 encoding. Signed long
-- subtraction within either sign bucket equals magnitude subtraction.
structure Encoding where
  negative : Bool
  magnitude : Nat

def ulpDistance (left right : Encoding) : Nat :=
  if left.negative = right.negative then
    (left.magnitude - right.magnitude) + (right.magnitude - left.magnitude)
  else
    left.magnitude + right.magnitude

def notNaN (word : Encoding) : Prop := word.magnitude ≤ 0x7ff0000000000000

private def withinTolerance (left right : Encoding) (tolerance : Nat) : Prop :=
  if left.negative = right.negative then
    if left.magnitude ≤ right.magnitude then right.magnitude - left.magnitude ≤ tolerance
    else left.magnitude - right.magnitude ≤ tolerance
  else
    left.magnitude ≤ tolerance ∧ right.magnitude ≤ tolerance - left.magnitude

def javaUlpEqual (left right : Encoding) (tolerance : Nat) : Prop :=
  withinTolerance left right tolerance ∧ notNaN left ∧ notNaN right

private theorem withinTolerance_iff (left right : Encoding) (tolerance : Nat) :
    withinTolerance left right tolerance ↔ ulpDistance left right ≤ tolerance := by
  by_cases sameSign : left.negative = right.negative
  · simp only [withinTolerance, ulpDistance, ite_eq_left sameSign]
    by_cases order : left.magnitude ≤ right.magnitude
    · rw [ite_eq_left order, Nat.sub_eq_zero_of_le order, Nat.zero_add]
    · have reversed : right.magnitude ≤ left.magnitude := by omega
      rw [ite_eq_right order, Nat.sub_eq_zero_of_le reversed, Nat.add_zero]
  · simp only [withinTolerance, ulpDistance, ite_eq_right sameSign]
    constructor
    · intro limits
      rw [Nat.add_comm]
      exact Nat.add_le_of_le_sub limits.1 limits.2
    · intro total
      have reversed : right.magnitude + left.magnitude ≤ tolerance := by omega
      exact ⟨by omega, Nat.le_sub_of_add_le reversed⟩

theorem ulp_equality_iff_distance_within_tolerance
    (left right : Encoding) (tolerance : Nat) :
    javaUlpEqual left right tolerance ↔
      ulpDistance left right ≤ tolerance ∧ notNaN left ∧ notNaN right := by
  exact and_congr (withinTolerance_iff left right tolerance) Iff.rfl

theorem signed_zeros_are_equal :
    javaUlpEqual ⟨false, 0⟩ ⟨true, 0⟩ 0 := by
  unfold javaUlpEqual withinTolerance notNaN
  decide

inductive SumResult where
  | finite (value : Int)
  | infinity (negative : Bool)
  | nan

-- DoubleAdder.value falls back to the simple sum only if it is infinite
-- and the compensated result is NaN.
def compensationFallback : SumResult → SumResult → SumResult
  | .nan, .infinity negative => .infinity negative
  | compensated, _ => compensated

theorem compensation_fallback_preserves_infinity (negative : Bool) :
    compensationFallback .nan (.infinity negative) = .infinity negative := by
  rfl

theorem finite_compensated_sum_wins (value : Int) (simple : SumResult) :
    compensationFallback (.finite value) simple = .finite value := by
  rfl

-- DoubleAdder.set resets the destination before reading the source.
-- The aliasing case therefore reads the reset fields.
def valueAfterSet (source : Int) (aliased : Bool) : Int :=
  if aliased then 0 else source

theorem self_set_loses_a_nonzero_value (source : Int) (nonzero : source ≠ 0) :
    valueAfterSet source true ≠ source := by
  simpa [valueAfterSet] using Ne.symm nonzero

-- The source decimal constants are expressed in micrometers and
-- billionths of inverse flattening. Check B = A(1 - 1/F) to the
-- published precision of the B field by cross multiplication.
def polarRadiusMatchesRounding (equatorial polar inverseFlattening resolution : Nat) : Prop :=
  let derived := equatorial * (inverseFlattening - 10^9)
  let supplied := polar * inverseFlattening
  2 * ((derived - supplied) + (supplied - derived)) ≤ resolution * inverseFlattening

theorem builtInEllipsoids_polarRadiusWithinSourcePrecision :
    polarRadiusMatchesRounding 6378137000000 6356752314245 298257223563 1 ∧
    polarRadiusMatchesRounding 6378136000000 6356751302000 298257000000 1000 ∧
    polarRadiusMatchesRounding 6378136600000 6356751900000 298256420000 100000 := by
  unfold polarRadiusMatchesRounding
  decide

end JPX.Geometry
