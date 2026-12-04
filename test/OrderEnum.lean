import PiNColl.Notation.OT

/-!
# Testing that the order is linear on all small terms of OT(I_N)

`gen N K` lists the terms of OT(I_N) of length at most K by length, built from smaller terms
of OT(I_N). (Finite functions with at most one pair, and S^{†⃗i}[ρ/S] with one †, are
generated.) For the atoms below I_N among them, `report N K` gives

* the number of terms of each length,
* the number of atoms,
* the number of ordered pairs (x, y) for which not exactly one of x < y, x = y, y < x holds,
* the length of the list sorted by `ltAtom`, and up to 3 pairs i < j of the sorted list with
  ¬ x_i < x_j. With trichotomy, no such pair means < is transitive on these atoms.

Expected output: no bad pairs and no unsorted pairs.
-/

namespace PiNColl.Test.OrderEnum

open PiNColl Term


/-- All pairs (i, j) with i + j = k, i, j ≥ 1. -/
def splits (k : ℕ) : List (ℕ × ℕ) := (List.range k).filterMap fun i =>
  if 1 ≤ i ∧ 1 ≤ k - i then some (i, k - i) else none

/-- Finite functions with at most `maxPairs` pairs over the given terms, by size. -/
def fterms (arr : Array (List Term)) (s : ℕ) : List FTerm :=
  if s = 0 then [.nil] else
  -- one pair: c.size + ξ.size + 1 = s
  (splits (s - 1)).flatMap fun (i, j) =>
    (arr.getD i []).flatMap fun c => (arr.getD j []).map fun ξ => FTerm.cons c ξ .nil

def isAtomLike (σ : Term) : Bool := σ.isAtom

def candidates (N : ℕ) (arr : Array (List Term)) (k : ℕ) : List Term :=
  let base : List Term := if k = 1 then [.zero, .Omega, .IN] else []
  let adds := (splits (k - 1)).flatMap fun (i, j) =>
    (arr.getD i []).flatMap fun a => (arr.getD j []).map fun b => Term.add a b
  let phis := (splits (k - 1)).flatMap fun (i, j) =>
    (arr.getD i []).flatMap fun a => (arr.getD j []).map fun b => Term.phi a b
  let dagsL := (arr.getD (k - 1) []).flatMap fun y => (List.range N).map fun j => Term.dag (j + 1) y
  let ibrs := (arr.getD (k - 1) []).filter (·.isPsi) |>.map Term.ibr
  let psis := (List.range k).flatMap fun i => (List.range k).flatMap fun s =>
    if i ≥ 1 ∧ i + s + 1 < k then
      let j := k - 1 - i - s
      (arr.getD i []).filter isAtomLike |>.flatMap fun σ =>
        (if (σ == .Omega || σ == .IN) && s ≠ 0 then [] else fterms arr s).flatMap fun f =>
          (arr.getD j []).map fun a => Term.psi σ f a
    else []
  -- coll a ρ S with a = S^{†i}: size a = size S + 1 (one dag) for the search
  let colls := (List.range k).flatMap fun i => (List.range k).flatMap fun r =>
    if i ≥ 1 ∧ r ≥ 1 ∧ (i + 1) + r + i + 1 = k then
      (arr.getD i []).filter (fun S => match S with | .dag _ _ => true | .coll _ _ _ => true | _ => false)
        |>.flatMap fun S => (arr.getD r []).filter (fun ρ => ρ.isPsi && prec ρ S)
        |>.flatMap fun ρ => (List.range N).map fun j => Term.coll (.dag (j + 1) S) ρ S
    else []
  base ++ adds ++ phis ++ dagsL ++ ibrs ++ psis ++ colls

def gen (N K : ℕ) : Array (List Term) := Id.run do
  let mut arr : Array (List Term) := #[[]]
  for k in [1:K+1] do
    let c := (candidates N arr k).filter (inOT N)
    arr := arr.push c
  return arr

/-- Atoms of OT up to size K below I_N. -/
def atomsUpTo (N K : ℕ) : List Term :=
  ((gen N K).toList.flatten).filter (fun x => x.isAtom && x != .IN)

/-- Pairs violating trichotomy or asymmetry. -/
def badPairs (N : ℕ) (xs : List Term) : List (Term × Term) :=
  xs.flatMap fun x => xs.filterMap fun y =>
    if x == y then (if ltAtom N x y then some (x, y) else none)
    else
      let a := ltAtom N x y
      let b := ltAtom N y x
      if a == b then some (x, y) else none

/-- Triples violating transitivity (x < y < z but not x < z). -/
def badTriples (N : ℕ) (xs : List Term) : List (Term × Term × Term) :=
  xs.flatMap fun x => xs.flatMap fun y =>
    if ltAtom N x y then
      xs.filterMap fun z => if ltAtom N y z && !ltAtom N x z then some (x, y, z) else none
    else []

/-- Insertion sort by `ltAtom`, then the pairs i < j of the result that are not increasing. -/
def sortCheck (N : ℕ) (xs : List Term) : ℕ × List (Term × Term) :=
  let ins : Term → List Term → List Term := fun x l =>
    let (lo, hi) := l.span (fun y => ltAtom N y x)
    lo ++ x :: hi
  let sorted := xs.foldl (fun l x => ins x l) []
  let bad := sorted.zipIdx.flatMap fun (x, i) => sorted.zipIdx.filterMap fun (y, j) =>
    if i < j && !ltAtom N x y then some (x, y) else none
  (sorted.length, bad.take 3)
def report (N K : ℕ) := let xs := atomsUpTo N K
  let (n, bad) := sortCheck N xs
  ((gen N K).toList.map (fun l : List Term => l.length), xs.length, (badPairs N xs).length, n, bad.map (fun (p : Term × Term) => (repr p.1, repr p.2)))

mutual
partial def pp : Term → String
  | .zero => "0" | .Omega => "Ω" | .IN => "I"
  | .add a b => s!"({pp a}+{pp b})"
  | .phi a b => s!"φ({pp a},{pp b})"
  | .psi σ f a => s!"ψ[{pp σ}]{ppF f}({pp a})"
  | .dag i a => s!"{pp a}†{i}"
  | .ibr a => s!"I[{pp a}]"
  | .coll a r S => s!"{pp a}[{pp r}/{pp S}]"
partial def ppF : FTerm → String
  | .nil => ""
  | .cons c x f => "<" ++ pp c ++ "↦" ++ pp x ++ ">" ++ ppF f
end

#eval report 1 8
#eval report 2 7

end PiNColl.Test.OrderEnum
