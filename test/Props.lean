import PiNColl.Notation.OT

/-!
# Testing Propositions 3.36, 3.38, 3.39, 3.41 and Lemmas 3.42.1, 3.43 on small terms

The terms of OT(I_N) of length at most K are listed as in `OrderEnum.lean`, together with the
terms T^{†⃗j}[ρ/S] (T < S < T^{†⃗j}) that the extension of Definition 3.31.8 adds. `run N K`
gives the number of terms and, for each statement, the number of counterexamples and up to
three of them:

* Lemma 3.43: α = ψ_κ^f(a) with {κ, a} ∪ fld(f) ⊂ C_a(α), and β ∈ C_a(α) ∩ κ with β ≮ α
  (β ∈ C_a(α) iff K_α(β) < a);
* Lemma 3.42.1: ρ ∈ Ψ_S, β, α ∈ M_ρ, and β < α ⇔ β[ρ/S] < α[ρ/S] fails;
* Proposition 3.36: ρ ≺ T ∈ SSt, β ∈ M_ρ, ρ < S ∈ St, and β[ρ/T] ≮ S;
* Proposition 3.38: S ∈ St_{i+1}, α < S, α^{†i} ∈ OT(I_N) and α^{†i} ≮ S;
* Proposition 3.39: ρ ∈ Ψ_S with {S} ∪ fld(m(ρ)) ∪ {p_0(ρ)} ⊄ M_ρ;
* Proposition 3.41: ψ_π^f(a) < ψ_κ^g(b) < π < κ, but the ψ-chains of π and κ end in different
  terms;
* the terms β ∈ M_ρ whose collapse β[ρ/S] is not in OT(I_N).

`runImg N K` adds the collapses β[ρ/S] of the atoms β ∈ M_ρ to the atoms below I_N and checks
trichotomy and transitivity as in `OrderEnum.lean`.

Expected output: no counterexamples. The four runs take about 150 s; `runImg 1 6` (821 atoms,
also without counterexamples) needs a longer timeout (LEANMAN_TIMEOUT=1500).

-/

namespace PiNColl.Test.Props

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
  -- T^{†⃗j}[ρ/S] with T < S < T^{†⃗j} (the extension of Definition 3.31.8)
  let colls2 := (List.range k).flatMap fun i => (List.range k).flatMap fun r =>
    if i ≥ 1 ∧ r ≥ 1 ∧ i + r + 1 < k then
      (arr.getD i []).filter (fun S => match S with | .dag _ _ => true | .coll _ _ _ => true | _ => false)
        |>.flatMap fun S => (arr.getD r []).filter (fun ρ => ρ.isPsi && prec ρ S)
        |>.flatMap fun ρ => (arr.getD (k - 1 - i - r) []).filter (fun a => a.isDag && (dagsOver S a).isNone)
        |>.map fun a => Term.coll a ρ S
    else []
  base ++ adds ++ phis ++ dagsL ++ ibrs ++ psis ++ colls ++ colls2

def gen (N K : ℕ) : Array (List Term) := Id.run do
  let mut arr : Array (List Term) := #[[]]
  for k in [1:K+1] do
    let c := (candidates N arr k).filter (inOT N)
    arr := arr.push c
  return arr

/-- Atoms of OT up to size K below I_N. -/
def atomsUpTo (N K : ℕ) : List Term :=
  ((gen N K).toList.flatten).filter (fun x => x.isAtom && x != .IN)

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


def lt (N : ℕ) (x y : Term) : Bool := cmpOT N x y == .lt
def allUpTo (N K : ℕ) : List Term := (gen N K).toList.flatten
/-- ρ ∈ Ψ_S for an S ∈ SSt^M: the ψ-chain of ρ ends in a †-term or a collapsed †-term. -/
def isPsiS (ρ : Term) : Bool := ρ.isPsi && match chainEnd ρ with
  | .dag _ _ => true | .coll _ _ _ => true | _ => false

/-- Lemma 3.43: α = ψ_κ^f(a) with {κ, a} ∪ fld(f) ⊂ C_a(α), and β ∈ C_a(α) ∩ κ, but not β < α. -/
def lem343 (N : ℕ) (xs : List Term) : List (Term × Term) :=
  xs.flatMap fun α => match α with
  | .psi κ f a =>
    if kLt (atomCmp N) α (κ :: a :: f.fld) a then
      xs.filterMap fun β =>
        if lt N β κ && kLt (atomCmp N) α [β] a && !(lt N β α) then some (α, β) else none
    else []
  | _ => []

/-- Lemma 3.42.1 for β, α ∈ M_ρ, and Def 3.31.9: α[ρ/S] ∈ OT(I_N). -/
def lem342 (N : ℕ) (xs : List Term) : List (Term × Term × Term) :=
  (xs.filter isPsiS).flatMap fun ρ =>
    let S := chainEnd ρ
    let c := fun x => collT (ltOT N) ρ S x
    let M := xs.filter (fun x => inM N ρ x && inOT N (c x))
    M.flatMap fun β => M.filterMap fun α =>
      if β != α && (lt N β α != lt N (c β) (c α)) then some (ρ, β, α) else none

/-- Prop 3.36: β ∈ M_ρ and ρ < S ∈ St, but not β[ρ/T] < S. -/
def prop336 (N : ℕ) (xs : List Term) : List (Term × Term × Term) :=
  let sts := xs.filter (isStT N)
  (xs.filter isPsiS).flatMap fun ρ =>
    let T := chainEnd ρ
    (xs.filter (fun x => inM N ρ x && inOT N (collT (ltOT N) ρ T x))).flatMap fun β =>
      let c := collT (ltOT N) ρ T β
      sts.filterMap fun S => if lt N ρ S && !(lt N c S) then some (ρ, β, S) else none

/-- The level l with S ∈ St_l. -/
def stLevel (N : ℕ) (S : Term) : Option ℕ :=
  match sstLevel S with
  | some l => some l
  | none => if S.isPsi then lstLevel N S else none

/-- Prop 3.38: S ∈ St_{i+1}, α < S, α^{†i} ∈ OT(I_N), but not α^{†i} < S. -/
def prop338 (N : ℕ) (xs : List Term) : List (Term × Term) :=
  (xs.filter (isStT N)).flatMap fun S => match stLevel N S with
  | some l => if 2 ≤ l then xs.filterMap fun α =>
        let a := Term.dag (l - 1) α
        if lt N α S && inOT N a && !(lt N a S) then some (S, α) else none
      else []
  | none => []

/-- Prop 3.39: {S} ∪ fld(m(ρ)) ∪ {p0(ρ)} ⊂ M_ρ fails. -/
def prop339 (N : ℕ) (xs : List Term) : List Term :=
  (xs.filter isPsiS).filter fun ρ =>
    !(((chainEnd ρ :: (m ρ).fld) ++ [p0 ρ]).all (fun x => inM N ρ x))

/-- Prop 3.41: ψ_π^f(a) < ψ_κ^g(b) < π < κ with different chain ends. -/
def prop341 (N : ℕ) (xs : List Term) : List (Term × Term) :=
  let ps := xs.filter (·.isPsi)
  ps.flatMap fun x => ps.filterMap fun y => match x, y with
    | .psi π _ _, .psi κ _ _ =>
      if lt N x y && lt N y π && lt N π κ && chainEnd π != chainEnd κ then some (x, y) else none
    | _, _ => none

/-- β ∈ M_ρ whose collapse is not in OT(I_N). -/
def uncovered (N : ℕ) (xs : List Term) : List (Term × Term) :=
  (xs.filter isPsiS).flatMap fun ρ =>
    (xs.filter (fun x => inM N ρ x && !inOT N (collT (ltOT N) ρ (chainEnd ρ) x))).map (ρ, ·)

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

/-- The atoms of OT(I_N) up to length K below I_N together with the collapses of the atoms in M_ρ. -/
def withImages (N : ℕ) (xs : List Term) : List Term :=
  let ats := xs.filter (fun x => x.isAtom && x != .IN)
  let imgs := (xs.filter isPsiS).flatMap fun ρ =>
    (ats.filter (fun x => inM N ρ x)).map fun x => collT (ltOT N) ρ (chainEnd ρ) x
  (ats ++ imgs.filter (fun y => y.isAtom && y != .IN)).eraseDups

def runImg (N K : ℕ) := let ys := withImages N (allUpTo N K)
  let (n, bad) := sortCheck N ys
  (ys.length, (badPairs N ys).length, n, bad.map (fun (p : Term × Term) => (pp p.1, pp p.2)))

def show2 (l : List (Term × Term)) : List String := (l.take 3).map fun (a, b) => pp a ++ "  |  " ++ pp b
def show3 (l : List (Term × Term × Term)) : List String :=
  (l.take 3).map fun (a, b, c) => pp a ++ "  |  " ++ pp b ++ "  |  " ++ pp c

def run (N K : ℕ) := let xs := allUpTo N K
  (xs.length, (lem343 N xs).length, show2 (lem343 N xs),
   (lem342 N xs).length, show3 (lem342 N xs),
   (prop336 N xs).length, show3 (prop336 N xs),
   (prop338 N xs).length, show2 (prop338 N xs),
   (prop339 N xs).length, ((prop339 N xs).take 3).map pp,
   (prop341 N xs).length, show2 (prop341 N xs),
   (uncovered N xs).length, show2 ((uncovered N xs).filter (fun p => p.2.size ≤ 3)))

#eval run 1 6
#eval run 2 5
#eval runImg 1 5
#eval runImg 2 5

end PiNColl.Test.Props
