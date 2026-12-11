import Lean.Elab.Tactic.Omega

namespace JPX.Core

set_option warningAsError true

/-- The two source arrangements relevant to the builder list setters. -/
inductive CopySource (α : Type) where
  | detached (items : List (Option α))
  | targetView

private def validate : List (Option α) → Option (List α)
  | [] => some []
  | some item :: rest => (validate rest).map (item :: ·)
  | none :: _ => none

/-- A failed precheck preserves the target. A live source reads the cleared target. -/
def copyTo (target : List α) : CopySource α → Except (List α) (List α)
  | .detached items =>
    match validate items with
    | some values => .ok values
    | none => .error target
  | .targetView => .ok []

private theorem validate_some (items : List α) :
    validate (items.map some) = some items := by
  induction items with
  | nil => rfl
  | cons item rest ih => simp [validate, ih]

private theorem validate_null (items : List (Option α)) (containsNull : none ∈ items) :
    validate items = none := by
  induction items with
  | nil => simp at containsNull
  | cons item rest ih =>
    cases item with
    | none => rfl
    | some item =>
      have tailNull : none ∈ rest := by simpa using containsNull
      simp [validate, ih tailNull]

theorem copyTo_detached (target items : List α) :
    copyTo target (.detached (items.map some)) = .ok items := by
  simp [copyTo, validate_some]

theorem copyTo_null_before_clear (target : List α) (items : List (Option α))
    (containsNull : none ∈ items) :
    copyTo target (.detached items) = .error target := by
  simp [copyTo, validate_null items containsNull]

theorem listMap_identity_empties_nonempty_target (first : α) (rest : List α) :
    copyTo (first :: rest) .targetView ≠ .ok (first :: rest) := by
  simp [copyTo]

-- NonNullList delegates replaceAll directly to the backing list.
def replaceAll (mapper : α → Option α) (target : List α) : List (Option α) :=
  target.map mapper

theorem replaceAll_null_witness (item : α) :
    none ∈ replaceAll (fun _ => none) [item] := by
  simp [replaceAll]

def transform (keep : α → Bool) (mapItem : α → α) (expand : α → List α) (items : List α) :
    List α :=
  ((items.filter keep).map mapItem).flatMap expand

theorem transform_append (keep : α → Bool) (mapItem : α → α) (expand : α → List α)
    (left right : List α) :
    transform keep mapItem expand (left ++ right) =
      transform keep mapItem expand left ++ transform keep mapItem expand right := by
  simp [transform, List.filter_append, List.map_append, List.flatMap_append]

-- Lists.equals compares occurrence counts rather than element positions.
def linksEquivalent [BEq α] (left right : List α) : Prop :=
  ∀ item, left.count item = right.count item

theorem linksEquivalent_reverse [BEq α] [LawfulBEq α] (items : List α) :
    linksEquivalent items items.reverse := by
  intro item
  simp

def cleanSegments (segments : List (List α)) : List (List α) :=
  segments.filter (fun points => !points.isEmpty)

theorem cleanSegments_preserves_points (segments : List (List α)) :
    (cleanSegments segments).flatten = segments.flatten := by
  induction segments with
  | nil => rfl
  | cons points remaining ih =>
    cases points <;> simp [cleanSegments] at ih ⊢ <;> rw [ih]

theorem cleanSegments_idempotent (segments : List (List α)) :
    cleanSegments (cleanSegments segments) = cleanSegments segments := by
  induction segments with
  | nil => rfl
  | cons points remaining ih =>
    cases points <;> simp [cleanSegments] at ih ⊢ <;> exact ih

-- The Boolean represents the presence of any of the other properties inspected by isEmpty.
def routeIsEmpty (otherProperties : Bool) (_classification : Option String) (points : List α) :
    Bool :=
  !otherProperties && points.isEmpty

def trackIsEmpty (otherProperties : Bool) (_classification : Option String)
    (segments : List (List α)) : Bool :=
  !otherProperties && segments.all List.isEmpty

theorem type_only_route_reported_empty (classification : String) :
    routeIsEmpty false (some classification) ([] : List Nat) = true := by
  rfl

theorem type_only_track_reported_empty (classification : String) :
    trackIsEmpty false (some classification) ([] : List (List Nat)) = true := by
  rfl

theorem track_emptiness_preserved_by_segment_cleanup (otherProperties : Bool)
    (classification : Option String) (segments : List (List α)) :
    trackIsEmpty otherProperties classification (cleanSegments segments) =
      trackIsEmpty otherProperties classification segments := by
  induction segments with
  | nil => rfl
  | cons points remaining ih =>
    cases points <;> simp [trackIsEmpty, cleanSegments] at ih ⊢ <;> assumption

structure MetadataPresence where
  name : Bool
  description : Bool
  author : Bool
  copyright : Bool
  links : Bool
  time : Bool
  keywords : Bool
  bounds : Bool
  extensions : Bool

def metadataNonEmpty (presence : MetadataPresence) : Bool :=
  presence.name || presence.description || presence.author || presence.copyright ||
  presence.links || presence.time || presence.keywords || presence.bounds || presence.extensions

-- GPX.of and nonEmptyGPX project an empty Metadata value to the absent state.
def normalizeMetadata (metadata : Option MetadataPresence) : Option MetadataPresence :=
  metadata.filter metadataNonEmpty

theorem normalizeMetadata_idempotent (metadata : Option MetadataPresence) :
    normalizeMetadata (normalizeMetadata metadata) = normalizeMetadata metadata := by
  cases metadata with
  | none => rfl
  | some presence => simp [normalizeMetadata]

def buildPoint {Lat Lon Payload : Type} (latitude : Option Lat) (longitude : Option Lon)
    (payload : Payload) :
    Option (Lat × Lon × Payload) := do
  return (← latitude, ← longitude, payload)

theorem buildPoint_requires_both_coordinates {Lat Lon Payload : Type}
    (latitude : Option Lat) (longitude : Option Lon)
    (payload : Payload) :
    (buildPoint latitude longitude payload).isSome = (latitude.isSome && longitude.isSome) := by
  cases latitude <;> cases longitude <;> rfl

def utcDay (epochSecond : Int) : Int := epochSecond / 86400

theorem utcDay_interval (epochSecond : Int) :
    utcDay epochSecond * 86400 ≤ epochSecond ∧
      epochSecond < (utcDay epochSecond + 1) * 86400 := by
  unfold utcDay
  omega

def pointsOnDay (dayOf : α → Int) (day : Int) (points : List α) : List α :=
  points.filter (fun point => dayOf point == day)

theorem mem_pointsOnDay (dayOf : α → Int) (day : Int) (points : List α) (point : α) :
    point ∈ pointsOnDay dayOf day points ↔ point ∈ points ∧ dayOf point = day := by
  simp [pointsOnDay]

theorem pointsOnDay_append (dayOf : α → Int) (day : Int) (left right : List α) :
    pointsOnDay dayOf day (left ++ right) =
      pointsOnDay dayOf day left ++ pointsOnDay dayOf day right := by
  simp [pointsOnDay, List.filter_append]

namespace WayPointCodec

private def bit (present : Bool) : Nat := if present then 1 else 0

/-- The first optional field occupies the least significant bit. -/
def presenceMask : List Bool → Nat
  | [] => 0
  | present :: rest => bit present + 2 * presenceMask rest

def decodePresence : Nat → Nat → List Bool
  | 0, _ => []
  | count + 1, mask => (mask % 2 == 1) :: decodePresence count (mask / 2)

theorem presenceMask_roundTrip (fields : List Bool) :
    decodePresence fields.length (presenceMask fields) = fields := by
  induction fields with
  | nil => rfl
  | cons present rest ih =>
    have quotient : (bit present + 2 * presenceMask rest) / 2 = presenceMask rest := by
      cases present <;> simp [bit] <;> omega
    have remainder : (bit present + 2 * presenceMask rest) % 2 = bit present := by
      cases present <;> simp [bit] <;> omega
    simp only [List.length_cons, presenceMask, decodePresence, quotient, remainder, ih]
    cases present <;> rfl

theorem presenceMask_fits (fields : List Bool) : presenceMask fields < 2 ^ fields.length := by
  induction fields with
  | nil => decide
  | cons present rest ih =>
    simp only [presenceMask, List.length_cons, Nat.pow_succ]
    cases present <;> simp [bit] <;> omega

end WayPointCodec

end JPX.Core
