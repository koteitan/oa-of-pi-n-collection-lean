import PiNColl.Notation.OT

/-!
# The order on the family of a †-term S (Definition 3.31.6)

For N = 1 and S = 0^{†1}, the terms of OT(I_N) of the following three kinds, with arguments
from a fixed list:

* tops: ψ_S^f(b) with f = ∅ or f = {(d, ξ)} (Definition 3.31.5);
* children: ψ_π^g(a) for a top π (Definition 3.31.6), g = ∅ or one pair;
* grandchildren: ψ_κ^g(a) for a child κ, g = ∅ or g = {(0, 1)}.

The family of S is ordered as a tree. For a term x let its chain be [x_m, …, x_1, x_0 = x],
where x_m is a top and x_{i+1} is the subscript of x_i. For x ≠ y in the family, x < y iff
either the chain of y is a proper initial segment of the chain of x, or at the first index where
the chains differ the two terms u (of x) and v (of y) satisfy u < v; u and v have a common
subscript. This is the Kleene–Brouwer order of the chains with the order of siblings at the
first difference (`treeLt`).

Terms with a common subscript σ (σ = S or a ψ-term) are ordered by the rule of
Definition 3.35(5b), (5c) and (5e) in which K looks at the arguments only (`sibRule`):
β = ψ_σ^f(b) < α = ψ_σ^g(a) iff b < a and K_α(b) < a, or a < b and b ≤ K_β(a), or b = a and
f <^0_lx g.

The output is

* the numbers of tops, children and grandchildren,
* (the size of a sample of the family, ordered pairs of the sample where `ltAtom` and `treeLt`
  differ),
* (ordered pairs of siblings in a sample, those where `ltAtom` and `sibRule` differ).

Expected output: `(77, 1045, 1320)`, `(373, 0)`, `(9158, 0)` (about 40 seconds).
-/
namespace PiNColl.Test.Fam
open PiNColl Term

abbrev N := 1
def I := Term.IN
def two : Term := .add one one
def w : Term := .phi .zero one
def ac := atomCmp N
def S0 := Term.dag 1 .zero
def lt (x y : Term) : Bool := ltAtom N x y

/-- Arguments. -/
def A : List Term := [.zero, one, two, w, .Omega, .psi .Omega .nil .zero, I, .add I one, .add I I,
  .psi .IN .nil .zero, .psi .IN .nil one, .psi .IN .nil I]

def fs : List FTerm := [.nil, .cons one one .nil, .cons one I .nil, .cons w one .nil,
  .cons .zero one .nil, .cons two one .nil, .cons two I .nil]

def tops : List Term := (fs.flatMap fun f => A.map fun b => Term.psi S0 f b).filter (inOT N)

def gs : List FTerm := [.nil, .cons .zero one .nil, .cons .zero I .nil, .cons one one .nil]

def kids : List Term :=
  (tops.flatMap fun p => gs.flatMap fun g => A.map fun a => Term.psi p g a).filter (inOT N)

def gkids : List Term := (kids.flatMap fun p => [FTerm.nil, .cons .zero one .nil].flatMap fun g =>
  A.map fun a => Term.psi p g a).filter (inOT N)

#eval (tops.length, kids.length, gkids.length)

/-- The chain of subscripts from the top of the family down to x: [x_m, …, x_0 = x]. -/
partial def chainOf : Term → List Term
  | x@(.psi σ _ _) => if σ.isPsi then chainOf σ ++ [x] else [x]
  | x => [x]

/-- The Kleene–Brouwer order of chains with the order of siblings at the first difference. -/
def kbLt : List Term → List Term → Bool
  | [], _ => false
  | _ :: _, [] => true
  | u :: us, v :: vs => if u == v then kbLt us vs else lt u v

def treeLt (x y : Term) : Bool := kbLt (chainOf x) (chainOf y)

def every (k : ℕ) (xs : List Term) : List Term :=
  (xs.zipIdx.filter fun (_, i) => i % k == 0).map (·.1)

def sample : List Term := tops ++ every 8 kids ++ every 8 gkids

def treeBad : List (Term × Term) := sample.flatMap fun x => sample.filterMap fun y =>
  if x != y && lt x y != treeLt x y then some (x, y) else none

#eval (sample.length, treeBad.length)

/-- Definition 3.35(5b), (5c), (5e) with K on the arguments only. -/
def sibRule (β α : Term) : Bool :=
  match β, α with
  | .psi _ f b, .psi _ g a =>
    (cmpA ac b a == .lt && kLt ac α [b] a) || (cmpA ac a b == .lt && kGe ac β [a] b) ||
      (b == a && lxLt ac .IN f.toList g.toList)
  | _, _ => false

def sibSample : List Term := every 2 kids ++ every 2 gkids

def sibs : List (Term × Term) := sibSample.flatMap fun x => sibSample.filterMap fun y =>
  match x, y with
  | .psi p _ _, .psi q _ _ => if p == q && x != y then some (x, y) else none
  | _, _ => none

#eval (sibs.length, (sibs.filter fun (x, y) => lt x y != sibRule x y).length)

end PiNColl.Test.Fam
