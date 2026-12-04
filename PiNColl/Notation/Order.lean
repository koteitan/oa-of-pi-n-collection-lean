import PiNColl.Notation.FinOps
import PiNColl.Notation.Syntax

/-!
# The order < on OT(I_N) (Definitions 3.25, 3.33–3.35), executable

The comparison of terms is `cmpA` (§3.4) with the comparison of atoms given by Definition 3.35.
Definition 3.35 refers back to the order on smaller pairs of terms. `ltAtom` is defined by
well-founded recursion on `measure`: the comparisons inside the cases are answered by
`ltAtom` on pairs with a smaller `measure`, and with `.eq` on the others. `Notation.OrderUnfold`
shows that the cases compare only pairs with a smaller `measure` (`Term.ltAtom_eq`).

Readings of the paper used here (see notes/00-paper-map-en.md):

* A strongly critical term x is a collapsed term x0[ρ/T] when it is built over I_N[τ] or
  T'^{†⃗i}[τ/T'] along ψ-subscripts and †-bases (`marker`). For nested collapses the outermost
  one, with T ∈ SSt not a collapsed term, is used (`outerMarker`), and x0 is read off the
  syntax (`uncoll`): the subterms of x not containing ρ are fixed. This is the remark after
  Definition 3.34: α ∈ L(S) iff α = α0[ρ/S] with ρ ≺ S ≤ α0.
* ρ itself is ρ = T[ρ/T] (`decomp` with the flag `true`). Cases 6 and 8 of Definition 3.35
  would compare (β, α) itself for this decomposition, so it is not used there.
* Case 5(a) is used for every α: ψ_π^f(b) < π ≤ α. Otherwise ψ_Ω(b) < Ω would not be derived.
* Cases 5(c)–(f) also require β < κ, as 5(b) does. Without it, β = ψ_{I_N}(I_N) and
  α = ψ_Ω(β) satisfy 5(c), although α < Ω < β.
* In case 2, T may be 0 (β = 0^{†i}).
* Cases 2–4 are used only when neither β nor α is a collapsed term: they assume S, T ∈ St.
  Otherwise ψ_{0^{†1}}(I_N) < (ψ_{I_N[ρ]}(0))^{†1} would follow from case 4(b) with T = 0,
  for ρ = ψ_{0^{†1}}(Ω), although the right side is a collapsed term below ρ's successors.
* The finite functions of ψ_π^f(b) have base Λ = I_N[τ] for the innermost collapse marker τ
  of ψ_π^f(b), and Λ = I_N if there is none (`baseOf`).
-/

namespace PiNColl

namespace FTerm

/-- The pairs of a finite function. -/
def toList : FTerm → List (Term × Term)
  | .nil => []
  | .cons c ξ f => (c, ξ) :: f.toList

end FTerm

namespace Term

/-! ### Collapsed terms -/

mutual

/-- ρ occurs in x as a subterm. -/
def occurs (ρ : Term) : Term → Bool
  | .zero => ρ == .zero
  | .Omega => ρ == .Omega
  | .IN => ρ == .IN
  | x@(.add a b) => x == ρ || occurs ρ a || occurs ρ b
  | x@(.phi a b) => x == ρ || occurs ρ a || occurs ρ b
  | x@(.psi σ f a) => x == ρ || occurs ρ σ || occursF ρ f || occurs ρ a
  | x@(.dag _ a) => x == ρ || occurs ρ a
  | x@(.ibr a) => x == ρ || occurs ρ a
  | x@(.coll a b c) => x == ρ || occurs ρ a || occurs ρ b || occurs ρ c

/-- ρ occurs in a finite function. -/
def occursF (ρ : Term) : FTerm → Bool
  | .nil => false
  | .cons c ξ f => occurs ρ c || occurs ρ ξ || occursF ρ f

end

mutual

/-- The term x0 with x = x0[ρ/S] (Definition 3.33 read backwards): ρ ↦ S, I_N[ρ] ↦ I_N,
S^{†⃗i}[ρ/S] ↦ S^{†⃗i}, and the subterms not containing ρ are fixed. -/
def uncoll (ρ S : Term) : Term → Term
  | .zero => .zero
  | .Omega => .Omega
  | .IN => .IN
  | x@(.add a b) => if occurs ρ x then .add (uncoll ρ S a) (uncoll ρ S b) else x
  | x@(.phi a b) => if occurs ρ x then .phi (uncoll ρ S a) (uncoll ρ S b) else x
  | x@(.psi σ f a) =>
      if x == ρ then S
      else if occurs ρ x then .psi (uncoll ρ S σ) (uncollF ρ S f) (uncoll ρ S a) else x
  | x@(.dag j a) => if occurs ρ x then .dag j (uncoll ρ S a) else x
  | x@(.ibr τ) => if τ == ρ then .IN else if occurs ρ x then .ibr (uncoll ρ S τ) else x
  | x@(.coll a τ T) =>
      if τ == ρ && T == S then a
      else if occurs ρ x then .coll (uncoll ρ S a) (uncoll ρ S τ) (uncoll ρ S T) else x

/-- `uncoll` on a finite function. -/
def uncollF (ρ S : Term) : FTerm → FTerm
  | .nil => .nil
  | .cons c ξ f => .cons (uncoll ρ S c) (uncoll ρ S ξ) (uncollF ρ S f)

end

/-- The innermost collapse of a strongly critical term: `some (τ, T)` when x is built over
I_N[τ] (with T the end of the ψ-subscript chain of τ) or over T^{†⃗i}[τ/T], along
ψ-subscripts and †-bases. -/
def marker : Term → Option (Term × Term)
  | .ibr τ => some (τ, chainEnd τ)
  | .coll _ τ T => some (τ, T)
  | .psi σ _ _ => marker σ
  | .dag _ τ => marker τ
  | _ => none

theorem size_chainEnd_le (α : Term) : (chainEnd α).size ≤ α.size := by
  cases α with
  | psi σ f a =>
    have := size_chainEnd_le σ
    simp only [chainEnd, size]
    omega
  | _ => simp [chainEnd]
termination_by α.size
decreasing_by all_goals (subst_vars; simp only [size]; omega)

theorem marker_size {x τ T : Term} (h : marker x = some (τ, T)) :
    T.size < x.size ∧ τ.size < x.size := by
  cases x with
  | ibr σ =>
    simp only [marker, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1, ← h.2]
    have := size_chainEnd_le σ
    simp only [size]
    omega
  | coll a σ S =>
    simp only [marker, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1, ← h.2]
    simp only [size]
    omega
  | psi σ f a =>
    have := marker_size (x := σ) h
    simp only [size]
    omega
  | dag i σ =>
    have := marker_size (x := σ) h
    simp only [size]
    omega
  | _ => simp [marker] at h
termination_by x.size
decreasing_by all_goals (subst_vars; simp only [size]; omega)

/-- The outermost collapse: follow `marker` while the T found is itself a collapsed term. -/
def outerMarker (x : Term) : Option (Term × Term) :=
  match h : marker x with
  | none => none
  | some (τ, T) =>
    match outerMarker T with
    | none => some (τ, T)
    | some m => some m
termination_by x.size
decreasing_by exact (marker_size h).1

/-- x = x0[ρ/T] with T ∈ SSt, ρ ≺ T and T ≤ x0: `some (T, ρ, x0, trivial)`, where `trivial`
means x = ρ ≺ T and x0 = T. -/
def decomp (x : Term) : Option (Term × Term × Term × Bool) :=
  match outerMarker x with
  | some (ρ, T) => if prec ρ T then some (T, ρ, uncoll ρ T x, false) else none
  | none =>
    match chainEnd x with
    | T@(.dag _ _) => if x.isPsi then some (T, x, T, true) else none
    | _ => none

/-- The S ∈ SSt with x ∈ L(S), if any. -/
def layerOf (x : Term) : Option Term := (decomp x).map (·.1)

/-- x ∈ St = SSt ∪ LSt (levels 0 < i ≤ N) and x is not a collapsed term. -/
def isStT (N : ℕ) (x : Term) : Bool :=
  (marker x).isNone &&
    match x with
    | .dag _ _ => true
    | .psi _ _ _ =>
      match lstLevel N x with
      | some l => 0 < l
      | none => false
    | _ => false

/-- The base Λ of the finite functions of x: I_N[τ] for the innermost marker τ, else I_N. -/
def baseOf (x : Term) : Term :=
  match marker x with
  | some (τ, _) => .ibr τ
  | none => .IN

/-! ### K_X(α) (Definitions 3.31, 3.33) -/

mutual

/-- K_X(x), with X given by `below`. -/
def Kset (below : Term → Bool) : Term → List Term
  | .zero => []
  | .Omega => []
  | .IN => []
  | .add a b => Kset below a ++ Kset below b
  | .phi a b => Kset below a ++ Kset below b
  | x@(.psi σ f a) =>
      if below x then [] else a :: (Kset below σ ++ Kset below a ++ KsetF below f)
  | x@(.dag _ a) => if below x then [] else Kset below a
  | x@(.ibr τ) => if below x then [] else Kset below τ
  | x@(.coll _ ρ _) => if below x then [] else Kset below ρ

/-- K_X(fld(f)). -/
def KsetF (below : Term → Bool) : FTerm → List Term
  | .nil => []
  | .cons c ξ f => Kset below c ++ Kset below ξ ++ KsetF below f

end

/-! ### f <^b_lx g (Definition 3.25) on lists of pairs -/

section Lx

variable (ac : Term → Term → Ordering)

/-- e - c for c ≤ e in normal form. -/
def subT : Term → Term → Term
  | .zero, _ => .zero
  | e, .zero => e
  | .add p r, .add q s => if cmpA ac p q = .eq then subT r s else .add p r
  | .add p r, q => if cmpA ac p q = .eq then r else .add p r
  | p, .add q _ => if cmpA ac p q = .eq then .zero else p
  | p, q => if cmpA ac p q = .eq then .zero else p

/-- The least key c ≥ b with f(c) ≠ g(c). -/
def diffKey (f g : List (Term × Term)) (b : Term) : Option Term :=
  ((f.map (·.1) ++ g.map (·.1)).filter fun c ↦
      cmpA ac b c != .gt && cmpA ac (lookupT ac c f) (lookupT ac c g) != .eq).foldl
    (fun acc c ↦
      match acc with
      | none => some c
      | some d => if cmpA ac c d == .lt then some c else some d) none

/-- f <^b_lx g with fuel. -/
def lxF (L : Term) (f g : List (Term × Term)) : ℕ → Term → Bool
  | 0, _ => false
  | m + 1, b =>
    match diffKey ac f g b with
    | none => false
    | some c =>
      if cmpA ac (lookupT ac c f) (lookupT ac c g) == .lt then
        match (segsT ac L (lookupT ac c g)).find? (fun μ ↦ cmpA ac (lookupT ac c f) μ == .lt)
        with
        | none => false
        | some μ => f.all fun p ↦
            cmpA ac c p.1 != .lt ||
              cmpA ac (tlT ac L μ) (thetaTT ac L (subT ac p.1 c) p.2) == .gt ||
              lxF L f g m p.1
      else
        match (segsT ac L (lookupT ac c f)).find? (fun ν ↦ cmpA ac (lookupT ac c g) ν == .lt)
        with
        | none => false
        | some ν => g.any fun p ↦
            cmpA ac c p.1 == .lt && lxF L f g m p.1 &&
              cmpA ac (tlT ac L ν) (thetaTT ac L (subT ac p.1 c) p.2) != .gt

/-- f <^0_lx g (Definition 3.25) with base L. -/
def lxLt (L : Term) (f g : List (Term × Term)) : Bool :=
  lxF ac L f g (f.length + g.length + 1) .zero

end Lx

/-! ### The cases of Definition 3.35 -/

section Cases

variable (N : ℕ) (ac : Term → Term → Ordering)

/-- x < y with atoms compared by `ac`. -/
def ltW (x y : Term) : Bool := cmpA ac x y == .lt

/-- x ≤ y with atoms compared by `ac`. -/
def leW (x y : Term) : Bool := cmpA ac x y != .gt

/-- K_δ(xs) < a. -/
def kLt (δ : Term) (xs : List Term) (a : Term) : Bool :=
  (xs.flatMap (Kset (fun y ↦ ltW ac y δ))).all (fun y ↦ ltW ac y a)

/-- b ≤ K_δ(xs). -/
def kGe (δ : Term) (xs : List Term) (b : Term) : Bool :=
  (xs.flatMap (Kset (fun y ↦ ltW ac y δ))).any (fun y ↦ leW ac b y)

/-- Case 1: β = Ω and Ω ≠ α ≠ ψ_Ω(a). -/
def case1 (β α : Term) : Bool :=
  β == .Omega && α != .Omega && !(match α with | .psi .Omega _ _ => true | _ => false)

/-- Case 2: β = T^{†i}, α = S^{†k}. -/
def case2 (β α : Term) : Bool :=
  match β, α with
  | .dag i T, .dag k S => (i < k && ltW ac T α) || (k ≤ i && leW ac β S)
  | _, _ => false

/-- Case 3: one side ≺ I_N, the other a †-term. -/
def case3 (β α : Term) : Bool :=
  match β, α with
  | .dag _ T, .psi .IN .nil _ => ltW ac T α
  | .psi .IN .nil _, .dag _ S => leW ac β S
  | _, _ => false

/-- Case 4(a): α ≺ S^{†(k+1)}, β = T^{†i}. -/
def case4a (β α : Term) : Bool :=
  match β, chainEnd α with
  | .dag i T, .dag k1 S =>
    α.isPsi && 0 < k1 && ((i ≤ k1 - 1 && ltW ac T α) || (k1 - 1 < i && leW ac β S))
  | _, _ => false

/-- Case 4(b): β ≺ T^{†(i+1)}, α = S^{†k}. -/
def case4b (β α : Term) : Bool :=
  match chainEnd β, α with
  | .dag i1 T, .dag k S =>
    β.isPsi && 0 < i1 && ((k ≤ i1 - 1 && leW ac β S) || (i1 - 1 < k && ltW ac T α))
  | _, _ => false

/-- Case 5(a), for every α: β = ψ_π^f(b) and π ≤ α. -/
def case5a (β α : Term) : Bool :=
  match β with
  | .psi π _ _ => leW ac π α
  | _ => false

/-- Cases 5(b)–(f): β = ψ_π^f(b), α = ψ_κ^g(a). Every case requires β < κ, which 5(b) states:
if κ ≤ β, then α < κ ≤ β. -/
def case5 (β α : Term) : Bool :=
  match β, α with
  | .psi π f b, .psi κ g a =>
    ltW ac β κ &&
      ((ltW ac b a && kLt ac α (π :: b :: f.fld) a) ||
        (ltW ac a b && kGe ac β (κ :: a :: g.fld) b) ||
        (b == a && ltW ac κ π && kGe ac β [κ] b) ||
        (b == a && π == κ && kLt ac α f.fld a && lxLt ac (baseOf β) f.toList g.toList) ||
        (b == a && π == κ && kGe ac β g.fld b))
  | _, _ => false

/-- Case 6: one side in St, the other a collapsed term. -/
def case6 (β α : Term) : Bool :=
  (isStT N α && match decomp β with
    | some (_, ρ, _, false) => ltW ac ρ α
    | _ => false) ||
  (isStT N β && match decomp α with
    | some (_, τ, _, false) => leW ac β τ
    | _ => false)

/-- Case 7: β ∈ L(T), α ∈ L(S) with T ≠ S. -/
def case7 (β α : Term) : Bool :=
  match layerOf β, layerOf α with
  | some T, some S => T != S && (ltW ac T α || (ltW ac β S && ltW ac S T))
  | _, _ => false

/-- Case 8: β = β0[ρ/S], α = α0[τ/S]. -/
def case8 (β α : Term) : Bool :=
  match decomp β, decomp α with
  | some (T, ρ, β0, tβ), some (S, τ, α0, tα) =>
    T == S && !(tβ && tα) && (ltW ac ρ τ || (ρ == τ && ltW ac β0 α0))
  | _, _ => false

/-- β < α for atoms β ≠ α below I_N (Definition 3.35). Cases 2–4 are about S, T ∈ St, so they
are used only when neither β nor α is a collapsed term. -/
def ltCases (β α : Term) : Bool :=
  case1 β α ||
    ((marker β).isNone && (marker α).isNone &&
      (case2 ac β α || case3 ac β α || case4a ac β α || case4b ac β α)) ||
    case5a ac β α || case5 ac β α || case6 N ac β α || case7 ac β α || case8 ac β α

end Cases

/-! ### The order -/

/-- The comparison of atoms given by a strict order `lt`. -/
def atomCmpOf (lt : Term → Term → Bool) (x y : Term) : Ordering :=
  if x == y then .eq else if lt x y then .lt else .gt

/-- The measure of the recursion: (max(ℓx, ℓy), ℓx + ℓy) ordered lexicographically, as one
number. Each pair that Definition 3.35 compares directly for (β, α), such as (β, κ) in 5(b),
has the same max and a smaller sum. Each pair of proper subterms of β and α has a smaller
max. -/
def measure (x y : Term) : ℕ := 3 * max x.size y.size ^ 2 + (x.size + y.size)

/-- β < α for atoms (Definition 3.35). I_N is the largest atom. The comparisons that the cases
make are on pairs with a smaller `measure`; the others are cut off (`.eq`), which never matters
(`Term.ltAtom_eq`). -/
def ltAtom (N : ℕ) (β α : Term) : Bool :=
  if β == α then false
  else if α == .IN then true
  else if β == .IN then false
  else ltCases N (fun x y ↦
    if _h : measure x y < measure β α then
      (if x == y then .eq else if ltAtom N x y then .lt else .gt)
    else .eq) β α
termination_by measure β α

/-- The comparison of atoms. -/
def atomCmp (N : ℕ) (x y : Term) : Ordering := atomCmpOf (ltAtom N) x y

/-- The comparison of terms in OT(I_N). -/
def cmpOT (N : ℕ) (x y : Term) : Ordering := cmpA (atomCmp N) x y

end Term

end PiNColl
