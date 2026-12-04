import Lovasz5.Witness

/-!
# The kernel-evaluated covering check behind "every 4-deletion keeps ν = 33"

A *member* is a list of 33 hyperedge indices, stored as 33 fields of 7 bits. `avoidOf` checks
that its hyperedges are pairwise disjoint and returns the 245-bit mask of labels that none of
them contains (or `0` if the check fails). `coverOK a r n D` checks a list of `n` members `D`:
every member avoids the labels `a` and `r`, and for every label `e2` the members avoiding `e2`
together avoid every label. Its meaning is proved in `CoverSound.lean`.
-/

namespace Lovasz5.Cover

/-- The mask of all 245 labels. -/
def FULL : Nat := 2 ^ 245 - 1

/-- Split `D` into `k` fields of `w` bits. -/
def decodeN (w : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, D => D % 2 ^ w :: decodeN w k (D >>> w)

/-- Accumulate the label masks of the hyperedges in `l`, failing on any overlap. -/
def accStars : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: l, acc => if v < 98 ∧ acc &&& inc v = 0 then accStars l (acc ||| inc v) else none

/-- The labels avoided by a valid member of size 33, or `0`. -/
def avoidOf (l : List Nat) : Nat :=
  if l.length = 33 then
    match accStars l 0 with
    | some acc => FULL ^^^ acc
    | none => 0
  else 0

/-- The union of the masks in `avs` that contain `e`. -/
def unionAt (avs : List Nat) (e : Nat) : Nat :=
  avs.foldl (fun acc av => if av.testBit e then acc ||| av else acc) 0

/-- The covering check for the labels `a, r` with `n` members packed in `D`. -/
def coverCheck (a r : Nat) (avs : List Nat) : Bool :=
  avs.all (fun av => av.testBit a && av.testBit r) &&
    (List.range 245).all (fun e => unionAt avs e == FULL)

/-- The covering check, on packed members. -/
def coverOK (a r n D : Nat) : Bool :=
  coverCheck a r ((decodeN 231 n D).map fun c => avoidOf (decodeN 7 33 c))

end Lovasz5.Cover
