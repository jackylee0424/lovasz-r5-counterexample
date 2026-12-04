import Lovasz5.GridData

/-!
# The kernel-evaluated computation behind `α(G) ≤ 33`

Everything here is a plain function on natural numbers (7-bit row masks and 49-bit
occupancy words), evaluated by the kernel with `decide +kernel`. Its meaning is
established in `GridSound.lean`; the lookup tables of `GridData.lean` are checked in
`GridSpec.lean`.
-/

namespace Lovasz5.Grid

/-- Rotate a 7-bit mask by one place. -/
def rot7 (s : Nat) : Nat := ((s <<< 1) ||| (s >>> 6)) &&& 127

/-- `s` is an independent set of the 7-cycle. -/
def isInd (s : Nat) : Bool := s &&& rot7 s == 0

/-- Decode a list stored as bytes `s + 1`, terminated by a zero byte. -/
def decodeList : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, n => if n % 256 = 0 then [] else (n % 256 - 1) :: decodeList k (n / 256)

/-- A list containing every independent subset of the 7-bit mask `f` (table lookup). -/
def optsList (f : Nat) : List Nat := decodeList 30 ((optsData >>> (240 * f)) % 2 ^ 240)

/-- An upper bound for the size of an independent subset of the 7-bit mask `f`. -/
def rowmax (f : Nat) : Nat := (rowmaxData >>> (2 * f)) % 4

/-- Popcount of a 7-bit mask. -/
def pc7 (s : Nat) : Nat := (pcData >>> (3 * s)) % 8

/-- B-cells blocked by row `x` of A (mask `s`), bit `7v + u` for the B-cell `(u, v)`. -/
def tr (x s : Nat) : Nat := (trData >>> (49 * (128 * x + s))) % 2 ^ 49

/-- B-cells blocked by row `x` of A (mask `s`), bit `7u + v` for the B-cell `(u, v)`. -/
def tc (x s : Nat) : Nat := (tcData >>> (49 * (128 * x + s))) % 2 ^ 49

/-- The free cells of line `v` of an occupancy word. -/
def freeOf (occ v : Nat) : Nat := 127 ^^^ ((occ >>> (7 * v)) % 128)

/-- An upper bound for the independent sets of a path of 7-cycles ("rows") whose free cells
are `fs`; the head row is further restricted to the mask `m`. The base-3 digits of `h` choose
how to treat each row: 0 = bound it alone, 1 = branch on the next row and then cut,
2 = branch on the next row and carry its choice into the row after. -/
def pathB : Nat → Nat → List Nat → Nat
  | _, _, [] => 0
  | h, m, f0 :: tl =>
    match tl with
    | [] => rowmax (f0 &&& m)
    | f1 :: rest =>
      if h % 3 = 0 then rowmax (f0 &&& m) + pathB (h / 3) 127 (f1 :: rest)
      else if h % 3 = 1 then
        (optsList f1).foldl (fun acc s => max acc (pc7 s + rowmax (f0 &&& m &&& (127 ^^^ s)))) 0
          + pathB (h / 3) 127 rest
      else
        (optsList f1).foldl
          (fun acc s => max acc (pc7 s + rowmax (f0 &&& m &&& (127 ^^^ s))
            + pathB (h / 3) (127 ^^^ s) rest)) 0

/-- The seven lines of an occupancy word, in the order chosen by the hint. -/
def leafRows (occ k d : Nat) : List Nat :=
  [freeOf occ ((k + d * 0) % 7), freeOf occ ((k + d * 1) % 7), freeOf occ ((k + d * 2) % 7),
   freeOf occ ((k + d * 3) % 7), freeOf occ ((k + d * 4) % 7), freeOf occ ((k + d * 5) % 7),
   freeOf occ ((k + d * 6) % 7)]

/-- The leaf test: the B-grid on the free cells has no independent set of size `need`. -/
def leafOK (occR occC need h : Nat) : Bool :=
  decide (pathB (h / 28) 127
    (leafRows (if h % 2 = 0 then occR else occC) ((h / 2) % 7) (if (h / 14) % 2 = 0 then 1 else 6))
    < need)

/-- Run `body` over `l`, threading the hint stream; stops at the first failure. -/
def forOpts (l : List Nat) (H : Nat) (body : Nat → Nat → Bool × Nat) : Bool × Nat :=
  l.foldl (fun acc s => if acc.1 then body s acc.2 else acc) (true, H)

/-- Row 0 of the A-grid after the symmetry reduction: `{0, 2, 4}`. -/
def a0 : Nat := 21

/-- All layer-0 patterns with rows `a0, a1, a2` and at least 17 points; `H` holds one 16-bit
hint per leaf. -/
def chunk (a1 a2 H : Nat) : Bool × Nat :=
  forOpts (optsList (127 ^^^ a2)) H fun a3 H =>
    if 3 + pc7 a1 + pc7 a2 + pc7 a3 + 9 < 17 then (true, H) else
    forOpts (optsList (127 ^^^ a3)) H fun a4 H =>
      if 3 + pc7 a1 + pc7 a2 + pc7 a3 + pc7 a4 + 6 < 17 then (true, H) else
      forOpts (optsList (127 ^^^ a4)) H fun a5 H =>
        if 3 + pc7 a1 + pc7 a2 + pc7 a3 + pc7 a4 + pc7 a5 + 3 < 17 then (true, H) else
        forOpts (optsList (127 ^^^ (a5 ||| a0))) H fun a6 H =>
          if 3 + pc7 a1 + pc7 a2 + pc7 a3 + pc7 a4 + pc7 a5 + pc7 a6 < 17 then (true, H) else
          (leafOK
            (tr 0 a0 ||| tr 1 a1 ||| tr 2 a2 ||| tr 3 a3 ||| tr 4 a4 ||| tr 5 a5 ||| tr 6 a6)
            (tc 0 a0 ||| tc 1 a1 ||| tc 2 a2 ||| tc 3 a3 ||| tc 4 a4 ||| tc 5 a5 ||| tc 6 a6)
            (34 - (3 + pc7 a1 + pc7 a2 + pc7 a3 + pc7 a4 + pc7 a5 + pc7 a6))
            (H % 65536), H / 65536)

end Lovasz5.Grid
