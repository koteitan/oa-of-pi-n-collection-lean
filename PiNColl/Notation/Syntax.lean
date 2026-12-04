import PiNColl.Notation.Term
import Mathlib.Logic.Relation

/-!
# Syntactic notions of §3.4 (Definitions 3.28, 3.29, Proposition 3.32)

Everything here is computable and reads only the shape of terms.

* `FTerm.fld`, `FTerm.supp`: fld(f) and supp(f) of a finite function in a term.
* `Term.prec ρ σ`: ρ ≺ σ of Definition 3.28, computed along the ψ-subscripts of ρ.
  `Term.prec_iff_transGen` shows that it is the transitive closure of
  {(ρ, σ) : ∃ f a, ρ = ψ_σ^f(a)}.
* `Term.chainEnd α`: the last term of the ψ-subscript chain of α. For α ∈ Ψ it is the unique
  κ ∉ Ψ with α ≺ κ (`Term.prec_chainEnd`, `Term.eq_chainEnd_of_prec`).
* `Term.dags α ⃗i` = α^{†⃗i} (Definition 3.29.2), with `Term.dagBase` and `Term.dagSeq` reading
  α^{†⃗i} back (`Term.dags_dagBase_dagSeq`). `Term.DagSeqLe ⃗i i` is ⃗i ≤ i (Definition 3.29.3).
* `Term.sstLevel`, `Term.lstLevel`: the levels i of SSt_i and LSt_i read off a term as in
  Proposition 3.32 and Definition 3.31.8.
* `Term.SC`, `Term.k`, `Term.m`: SC(α), the immediate subterms k(α) and m(α) of §3.4.
-/

namespace PiNColl

namespace FTerm

/-- fld(f) = ⋃ {{c, f(c)} : c ∈ supp(f)}. -/
def fld : FTerm → List Term
  | .nil => []
  | .cons c ξ f => c :: ξ :: fld f

/-- supp(f). -/
def supp : FTerm → List Term
  | .nil => []
  | .cons c _ f => c :: supp f

/-- f(c), with f(c) = 0 off the support. -/
def app : FTerm → Term → Term
  | .nil, _ => .zero
  | .cons c ξ f, d => if c = d then ξ else app f d

end FTerm

namespace Term

/-! ### ρ ≺ σ (Definition 3.28) -/

/-- The relation of Definition 3.28 before the transitive closure: ρ = ψ_σ^f(a). -/
def PrecStep (ρ σ : Term) : Prop := ∃ f a, ρ = .psi σ f a

/-- ρ ≺ σ (Definition 3.28): σ is reached from ρ by taking ψ-subscripts. -/
def prec : Term → Term → Bool
  | .psi σ _ _, τ => σ == τ || prec σ τ
  | _, _ => false

@[simp] theorem prec_psi (σ : Term) (f : FTerm) (a τ : Term) :
    prec (.psi σ f a) τ = (σ == τ || prec σ τ) := by
  simp [prec]

theorem prec_of_not_psi {ρ : Term} (h : ∀ σ f a, ρ ≠ .psi σ f a) (τ : Term) :
    prec ρ τ = false := by
  cases ρ <;> simp_all [prec]

theorem transGen_of_prec {ρ τ : Term} (h : prec ρ τ) : Relation.TransGen PrecStep ρ τ := by
  cases ρ with
  | psi σ f a =>
    rw [prec_psi, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with rfl | h
    · exact Relation.TransGen.single ⟨f, a, rfl⟩
    · exact Relation.TransGen.head ⟨f, a, rfl⟩ (transGen_of_prec h)
  | _ => simp [prec] at h
termination_by ρ.size
decreasing_by all_goals (subst_vars; simp only [size]; omega)

theorem prec_iff_transGen (ρ τ : Term) : prec ρ τ ↔ Relation.TransGen PrecStep ρ τ := by
  constructor
  · exact transGen_of_prec
  · intro h
    induction h using Relation.TransGen.head_induction_on with
    | single h =>
      obtain ⟨f, a, rfl⟩ := h
      simp
    | head h _ ih =>
      obtain ⟨f, a, rfl⟩ := h
      simp [ih]

theorem prec_trans {ρ σ τ : Term} (h1 : prec ρ σ) (h2 : prec σ τ) : prec ρ τ :=
  (prec_iff_transGen ρ τ).2
    (((prec_iff_transGen ρ σ).1 h1).trans ((prec_iff_transGen σ τ).1 h2))

theorem size_lt_of_prec {ρ τ : Term} (h : prec ρ τ) : τ.size < ρ.size := by
  cases ρ with
  | psi σ f a =>
    rw [prec_psi, Bool.or_eq_true, beq_iff_eq] at h
    simp only [size]
    rcases h with rfl | h
    · omega
    · have := size_lt_of_prec h
      omega
  | _ => simp [prec] at h
termination_by ρ.size
decreasing_by all_goals (subst_vars; simp only [size]; omega)

theorem not_prec_self (ρ : Term) : ¬ prec ρ ρ := fun h ↦ lt_irrefl _ (size_lt_of_prec h)

/-- ≺ is well-founded: it decreases the size. -/
theorem wellFounded_prec : WellFounded (fun ρ σ : Term ↦ prec σ ρ) :=
  Subrelation.wf (fun h ↦ size_lt_of_prec h) (measure size).wf

/-- ρ ⪯ σ. -/
def precEq (ρ σ : Term) : Bool := ρ == σ || prec ρ σ

/-- α ∈ Ψ: α is a ψ-term. -/
def isPsi : Term → Bool
  | .psi _ _ _ => true
  | _ => false

/-- The last term of the ψ-subscript chain: chainEnd(ψ_σ^f(a)) = chainEnd(σ), and α itself
for α ∉ Ψ. -/
def chainEnd : Term → Term
  | .psi σ _ _ => chainEnd σ
  | α => α

theorem chainEnd_of_not_psi {α : Term} (h : α.isPsi = false) : chainEnd α = α := by
  cases α <;> simp_all [isPsi, chainEnd]

theorem chainEnd_not_psi (α : Term) : (chainEnd α).isPsi = false := by
  cases α with
  | psi σ _ _ => simpa [chainEnd] using chainEnd_not_psi σ
  | _ => simp [chainEnd, isPsi]
termination_by α.size
decreasing_by all_goals (subst_vars; simp only [size]; omega)

theorem prec_chainEnd {α : Term} (h : α.isPsi) : prec α (chainEnd α) := by
  cases α with
  | psi σ f a =>
    simp only [chainEnd, prec_psi, Bool.or_eq_true, beq_iff_eq]
    by_cases hσ : σ.isPsi
    · exact Or.inr (prec_chainEnd hσ)
    · exact Or.inl (chainEnd_of_not_psi (by simpa using hσ)).symm
  | _ => simp [isPsi] at h
termination_by α.size
decreasing_by all_goals (subst_vars; simp only [size]; omega)

/-- For α ∈ Ψ, chainEnd(α) is the only κ ∉ Ψ with α ≺ κ. -/
theorem eq_chainEnd_of_prec {α κ : Term} (h : prec α κ) (hκ : κ.isPsi = false) :
    κ = chainEnd α := by
  cases α with
  | psi σ f a =>
    rw [prec_psi, Bool.or_eq_true, beq_iff_eq] at h
    simp only [chainEnd]
    rcases h with rfl | h
    · exact (chainEnd_of_not_psi hκ).symm
    · exact eq_chainEnd_of_prec h hκ
  | _ => simp [prec] at h
termination_by α.size
decreasing_by all_goals (subst_vars; simp only [size]; omega)

/-! ### α^{†⃗i} (Definition 3.29) -/

/-- α^{†⃗i} = (⋯((α^{†i_0})^{†i_1})⋯)^{†i_n} for ⃗i = (i_0, …, i_n). -/
def dags (α : Term) : List ℕ → Term
  | [] => α
  | i :: is => dags (.dag i α) is

/-- The term T with α = T^{†⃗i} and T not of the form β^{†j}. -/
def dagBase : Term → Term
  | .dag _ α => dagBase α
  | α => α

/-- The sequence ⃗i with α = T^{†⃗i} and T not of the form β^{†j}. -/
def dagSeq : Term → List ℕ
  | .dag i α => dagSeq α ++ [i]
  | _ => []

theorem dags_append (α : Term) (is js : List ℕ) :
    dags α (is ++ js) = dags (dags α is) js := by
  induction is generalizing α with
  | nil => rfl
  | cons i is ih => exact ih _

theorem dags_dagBase_dagSeq (α : Term) : dags (dagBase α) (dagSeq α) = α := by
  cases α with
  | dag i β => simp only [dagBase, dagSeq, dags_append, dags_dagBase_dagSeq β, dags]
  | _ => simp [dagBase, dagSeq, dags]
termination_by α.size
decreasing_by all_goals (subst_vars; simp only [size]; omega)

theorem dagSeq_dags {α : Term} (hα : ∀ j β, α ≠ .dag j β) (is : List ℕ) :
    dagSeq (dags α is) = is := by
  induction is using List.reverseRecOn with
  | nil => cases α <;> simp_all [dags, dagSeq]
  | append_singleton is i ih => rw [dags_append]; simp [dags, dagSeq, ih]

theorem dagBase_dags {α : Term} (hα : ∀ j β, α ≠ .dag j β) (is : List ℕ) :
    dagBase (dags α is) = α := by
  induction is using List.reverseRecOn with
  | nil => cases α <;> simp_all [dags, dagBase]
  | append_singleton is i ih => rw [dags_append]; simp [dags, dagBase, ih]

/-- ⃗i ≤ i (Definition 3.29.3): ⃗i = (i_0, …, i_n) is non-empty and
0 < i_n ≤ ⋯ ≤ i_1 ≤ i_0 ≤ i. -/
def DagSeqLe (is : List ℕ) (i : ℕ) : Prop :=
  is ≠ [] ∧ is.Pairwise (· ≥ ·) ∧ ∀ j ∈ is, 0 < j ∧ j ≤ i

instance (is : List ℕ) (i : ℕ) : Decidable (DagSeqLe is i) := by
  unfold DagSeqLe; infer_instance

/-! ### Levels of SSt_i and LSt_i (Proposition 3.32, Definition 3.31.8) -/

/-- The level i of S ∈ SSt^M_i read off the syntax: the last † of S = T^{†⃗i} or of
S^{†⃗i}[ρ/S] (Proposition 3.32.2, 3.32.4). -/
def sstLevel : Term → Option ℕ
  | .dag i _ => some i
  | .coll (.dag i _) _ _ => some i
  | _ => none

section Level

variable (N : ℕ)

/-- The level i of α ∈ LSt_i ∩ Ψ read off the syntax (Proposition 3.32.1):
ψ_{I_N}(a) ∈ LSt_N, and α ∈ LSt_i if α ≺ S ∈ SSt_{i+1}. The ψ-subscript chain of α ends in
the only S ∈ SSt with α ≺ S. -/
def lstLevel : Term → Option ℕ
  | .psi .IN .nil _ => some N
  | .psi σ _ _ => (sstLevel (chainEnd σ)).bind fun j ↦ if 0 < j then some (j - 1) else none
  | _ => none

end Level

/-! ### SC(α), k(α), m(α) (§3.4) -/

/-- SC(α): the strongly critical components of α, with SC(Ω) = SC(I_N) = ∅. -/
def SC : Term → List Term
  | .zero => []
  | .Omega => []
  | .IN => []
  | .add α β => SC α ++ SC β
  | .phi β γ => SC β ++ SC γ
  | α => [α]

/-- The immediate subterms k(α) of §3.4, extended to all constructors. -/
def k : Term → List Term
  | .add α β => [α, β]
  | .phi β γ => [β, γ]
  | .psi σ f a => σ :: a :: f.fld
  | .dag _ α => [α]
  | .ibr τ => [τ]
  | .coll α ρ S => [α, ρ, S]
  | _ => []

/-- m(α) = f for α = ψ_π^f(a), and ∅ otherwise. -/
def m : Term → FTerm
  | .psi _ f _ => f
  | _ => .nil

theorem isAtom_of_mem_SC {α A : Term} (h : A ∈ SC α) : A.isAtom := by
  cases α with
  | add α β =>
    simp only [SC, List.mem_append] at h
    exact h.elim isAtom_of_mem_SC isAtom_of_mem_SC
  | phi β γ =>
    simp only [SC, List.mem_append] at h
    exact h.elim isAtom_of_mem_SC isAtom_of_mem_SC
  | zero | Omega | IN => simp [SC] at h
  | _ => simp_all [SC, isAtom]
termination_by α.size
decreasing_by all_goals (subst_vars; simp only [size]; omega)

end Term

end PiNColl
