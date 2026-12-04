import PiNColl.Notation.OT

/-!
# The order on ψ_π^g(a) with g ≠ ∅ (cases 5(b)–(f) and f <^0_lx g)

For N = 1, S = 0^{†1}, π = ψ_S^{1↦I_N+1}(I_N·2) and π' = ψ_S^{ω↦I_N}(I_N·2), the terms
ψ_π^g(a) and ψ_{π'}^g(a) of OT(I_N) with g of one or two pairs from a list of values and a
from a list of arguments (Definition 3.31.6), together with π, π' and a few other atoms.
The output is

* (number of terms, pairs violating trichotomy, length after sorting, unsorted pairs),
* the number of terms with g ≠ ∅,
* (ordered pairs with the same π and a and different g, those with β < α, those with
  f <^0_lx g). The last two agree: <_lx decides these pairs alone.

Expected output: `(108, 0, 108, 0)`, `100`, `(2794, 1397, 1397)`.
-/
namespace PiNColl.Test.Lx
open PiNColl Term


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


abbrev N := 1
def I := Term.IN
def two : Term := .add one one
def w : Term := .phi .zero one
def IN1 : Term := .add I one
def IN2 : Term := .add I I
def ac := atomCmp N
def S0 := Term.dag 1 .zero
def π : Term := .psi S0 (.cons one IN1 .nil) IN2
def π' : Term := .psi S0 (.cons w I .nil) IN2
def vals : List Term := [one, two, w, .Omega, .psi .Omega .nil .zero, I, IN1, powAtom ac I w,
  powAtom ac I two, powAtom ac I I, powAtom ac I (.add two one)]
def wvals : List Term := [one, w, I]
def gs (keys : List Term) : List FTerm :=
  FTerm.nil :: (keys.flatMap fun k => vals.map fun v => FTerm.cons k v .nil) ++
    (vals.flatMap fun v => wvals.map fun x => FTerm.cons .zero v (.cons one x .nil))
def args : List Term := [.add IN2 one, .add IN2 two, .add IN2 w, .add I IN2, powAtom ac I two]
def fam (p : Term) (keys : List Term) : List Term :=
  (gs keys).flatMap fun g => args.map fun a => Term.psi p g a
def terms : List Term :=
  ([π, π', S0, .psi S0 .nil IN2, .psi S0 .nil (.add IN2 one), .psi .IN .nil .zero, .Omega] ++
    fam π [.zero, w] ++ fam π' [.zero, one, two]).filter (inOT N)
#eval (terms.length, (badPairs N terms).length, (sortCheck N terms).1, (sortCheck N terms).2.length)
#eval ((terms.filter (fun t => match t with | .psi _ g _ => g != .nil | _ => false)).length)
def samePairs : List (Term × Term) := terms.flatMap fun x => terms.filterMap fun y =>
  match x, y with
  | .psi p f b, .psi q g a => if p == q && b == a && f != g then some (x, y) else none
  | _, _ => none
def byLx : ℕ := (samePairs.filter fun (x, y) => match x, y with
  | .psi _ f _, .psi _ g _ => lxLt (atomCmp N) (baseOf x) f.toList g.toList
  | _, _ => false).length
#eval (samePairs.length, (samePairs.filter fun (x, y) => ltAtom N x y).length, byLx)
end PiNColl.Test.Lx
