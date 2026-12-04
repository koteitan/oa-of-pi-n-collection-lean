import PiNColl.Notation.Arith

/-!
# The arithmetic layer is a linear order

* `Term.NFc cmp α` is the normal form condition of §3.4 stated with a comparison `cmp`. It
  compares proper subterms only, so it can be used inside a recursive definition of `cmp`:
  - α + β: α is additive principal, β ≠ 0 and the first summand of β is at most α;
  - φβγ: not (γ = 0 and β an atom), γ an atom ⇒ ¬ β < γ, and γ = φδε ⇒ ¬ β < δ.
  `Term.NFc_iff_NF` shows that with `cmp = cmpA ac` this is the condition β, γ < φβγ.
* `Term.IsLinOn ac S`: `ac` is a linear order on the finite set `S` of atoms.
  `Term.exists_interp` interprets the atoms of `S` by strongly critical numbers Γ_k in order.
* `Term.cmpA_swap`, `Term.cmpA_eq_iff` and `Term.cmpA_trans`: if `ac` is a linear order on the
  atoms, then `cmpA ac` is a linear order on the terms in normal form over these atoms.
-/

namespace PiNColl

open Ordinal

universe u

namespace Term

/-- The first summand of a term. -/
def head : Term → Term
  | .add α _ => α
  | α => α

theorem head_of_not_add {α : Term} (h : ∀ a b, α ≠ .add a b) : α.head = α := by
  cases α <;> simp_all [head]

/-- The side condition on φβγ in terms of a comparison `cmp`. -/
def phiArgOK (cmp : Term → Term → Ordering) (β γ : Term) : Prop :=
  (γ.isAtom → cmp β γ ≠ .lt) ∧ (∀ δ ε, γ = .phi δ ε → cmp β δ ≠ .lt)

/-- The normal form condition of §3.4 in terms of a comparison `cmp`. -/
def NFc (cmp : Term → Term → Ordering) : Term → Prop
  | .zero => True
  | .add α β => α.isPrincipal ∧ NFc cmp α ∧ NFc cmp β ∧ β ≠ .zero ∧ cmp β.head α ≠ .gt
  | .phi β γ => NFc cmp β ∧ NFc cmp γ ∧ ¬(γ = .zero ∧ β.isAtom) ∧ phiArgOK cmp β γ
  | _ => True

theorem NFc_of_isAtom {cmp : Term → Term → Ordering} {α : Term} (h : α.isAtom) : α.NFc cmp := by
  cases α <;> simp_all [isAtom, NFc]

theorem atoms_head_subset (α : Term) : ∀ A ∈ α.head.atoms, A ∈ α.atoms := by
  intro A hA
  cases α <;> simp_all [head, atoms]

section Semantics

variable {ι : Term → Ordinal.{u}}

theorem headVal_eq_eval_head (α : Term) : α.headVal ι = α.head.eval ι := by
  cases α <;> simp [headVal, head]

theorem NF_head {α : Term} (h : α.NF ι) : α.head.NF ι := by
  cases α <;> simp_all [head, NF]

theorem NF_of_isAtom {α : Term} (h : α.isAtom) : α.NF ι := by
  cases α <;> simp_all [isAtom, NF]

variable (hι : ∀ A : Term, A.isAtom → IsStronglyCritical (ι A))

include hι

/-- A term in normal form whose value is strongly critical is an atom. -/
theorem isAtom_of_sc {β : Term} (hβ : β.NF ι) (hsc : IsStronglyCritical (β.eval ι)) :
    β.isAtom := by
  rcases kind_cases β with rfl | ⟨a1, a2, rfl⟩ | ⟨a1, a2, rfl⟩ | hA
  · exact absurd hsc.pos (by simp)
  · exfalso
    have hp := hsc.isPrincipal_add
    have hα' := hβ
    simp only [NF] at hα'
    rw [eval_add] at hp
    have h1 : eval ι a1 < eval ι a1 + eval ι a2 :=
      lt_add_of_pos_right _ (eval_pos hι hα'.2.2.1 hα'.2.2.2.1)
    have h2 : eval ι a2 < eval ι a1 + eval ι a2 := tail_lt hβ _ hp h1
    exact lt_irrefl _ (hp h1 h2)
  · exfalso
    have hβ' := hβ
    simp only [NF] at hβ'
    rw [eval_phi] at hsc
    exact lt_irrefl _ (hsc.veblen_lt hβ'.2.2.1 hβ'.2.2.2)
  · exact hA

/-- β < φβγ iff not (γ = 0 and β is an atom). -/
theorem lt_veblen_left_iff {β γ : Term} (hβ : β.NF ι) (hγ : γ.NF ι) :
    β.eval ι < veblen (β.eval ι) (γ.eval ι) ↔ ¬(γ = .zero ∧ β.isAtom) := by
  constructor
  · rintro h ⟨rfl, hA⟩
    rw [eval_zero, eval_of_isAtom ι hA] at h
    obtain ⟨o, ho⟩ := hι β hA
    rw [ho, veblen_gamma_zero] at h
    exact lt_irrefl _ h
  · intro h
    by_contra hle
    have heq : veblen (β.eval ι) (γ.eval ι) = β.eval ι :=
      le_antisymm (not_lt.1 hle) (left_le_veblen _ _)
    have hγ0 : γ = .zero := by
      by_contra hne
      have hlt : veblen (β.eval ι) 0 < veblen (β.eval ι) (γ.eval ι) :=
        veblen_lt_veblen_iff_right.2 (eval_pos hι hγ hne)
      exact lt_irrefl _ (lt_of_le_of_lt (left_le_veblen (β.eval ι) 0) (hlt.trans_eq heq))
    subst hγ0
    rw [eval_zero] at heq
    have hsc : IsStronglyCritical (β.eval ι) := by
      obtain ⟨o, ho⟩ := mem_range_gamma.2 heq
      exact ⟨o, ho.symm⟩
    exact h ⟨rfl, isAtom_of_sc hι hβ hsc⟩

/-- γ < φβγ iff (γ an atom ⇒ ¬ β < γ) and (γ = φδε ⇒ ¬ β < δ). -/
theorem lt_veblen_right_iff {β γ : Term} (_hβ : β.NF ι) (hγ : γ.NF ι) :
    γ.eval ι < veblen (β.eval ι) (γ.eval ι) ↔
      (γ.isAtom → ¬ β.eval ι < γ.eval ι) ∧
        (∀ δ ε, γ = .phi δ ε → ¬ β.eval ι < δ.eval ι) := by
  rcases kind_cases γ with rfl | ⟨g1, g2, rfl⟩ | ⟨d, e, rfl⟩ | hA
  · simp only [eval_zero]
    exact ⟨fun _ ↦ ⟨fun h ↦ by simp [isAtom] at h, fun δ ε h ↦ by cases h⟩,
      fun _ ↦ veblen_pos⟩
  · refine ⟨fun _ ↦ ⟨fun h ↦ by simp [isAtom] at h, fun δ ε h ↦ by cases h⟩, fun _ ↦ ?_⟩
    refine lt_of_le_of_ne (right_le_veblen _ _) (fun heq ↦ ?_)
    obtain ⟨x, hx⟩ := veblen_mem_range_opow (β.eval ι) ((Term.add g1 g2).eval ι)
    have hp : IsPrincipal (· + ·) ((Term.add g1 g2).eval ι) := by
      rw [heq, ← hx]
      exact isPrincipal_add_omega0_opow x
    have hγ' := hγ
    simp only [NF] at hγ'
    rw [eval_add] at hp
    have h1 : eval ι g1 < eval ι g1 + eval ι g2 :=
      lt_add_of_pos_right _ (eval_pos hι hγ'.2.2.1 hγ'.2.2.2.1)
    exact lt_irrefl _ (hp h1 (tail_lt hγ _ hp h1))
  · have hγ' := hγ
    simp only [NF] at hγ'
    simp only [eval_phi]
    constructor
    · intro hlt
      refine ⟨fun h ↦ by simp [isAtom] at h, fun δ ε h ↦ ?_⟩
      cases h
      intro hbd
      rw [veblen_veblen_of_lt hbd] at hlt
      exact lt_irrefl _ hlt
    · rintro ⟨-, h⟩
      have hdb : d.eval ι ≤ β.eval ι := not_lt.1 (h d e rfl)
      refine lt_of_le_of_ne (right_le_veblen _ _) (fun heq ↦ ?_)
      have h1 : veblen (β.eval ι) (e.eval ι) = e.eval ι :=
        (veblen_veblen_eq_veblen_iff hdb).1 heq.symm
      have h2 : veblen (d.eval ι) (e.eval ι) = e.eval ι := veblen_eq_self_of_le hdb h1
      exact lt_irrefl _ (h2 ▸ hγ'.2.2.2)
  · have hsc := hι γ hA
    rw [eval_of_isAtom ι hA]
    constructor
    · intro hlt
      refine ⟨fun _ hbg ↦ ?_, fun δ ε h ↦ by simp [h, isAtom] at hA⟩
      rw [hsc.veblen_self hbg] at hlt
      exact lt_irrefl _ hlt
    · rintro ⟨h, -⟩
      have hgb : ι γ ≤ β.eval ι := not_lt.1 (h hA)
      refine lt_of_le_of_ne (right_le_veblen _ _) (fun heq ↦ ?_)
      have hbg : β.eval ι ≤ ι γ := heq ▸ left_le_veblen _ _
      have hbg' : β.eval ι = ι γ := le_antisymm hbg hgb
      rw [hbg'] at heq
      exact (lt_veblen (ι γ)).ne heq

/-- With `cmp = cmpA ac`, the comparison form of the normal form condition is the semantic one. -/
theorem NFc_iff_NF (ac : Term → Term → Ordering) (α : Term)
    (hac : ∀ A ∈ α.atoms, ∀ B ∈ α.atoms, ac A B = compare (ι A) (ι B)) :
    α.NFc (cmpA ac) ↔ α.NF ι := by
  rcases kind_cases α with rfl | ⟨a, b, rfl⟩ | ⟨b, g, rfl⟩ | hA
  · simp [NFc, NF]
  · have iha := NFc_iff_NF ac a
      (fun A hA B hB ↦ hac A (by simp [atoms, hA]) B (by simp [atoms, hB]))
    have ihb := NFc_iff_NF ac b
      (fun A hA B hB ↦ hac A (by simp [atoms, hA]) B (by simp [atoms, hB]))
    simp only [NFc, NF]
    rw [iha, ihb, headVal_eq_eval_head]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩
      refine ⟨h1, h2, h3, h4, ?_⟩
      rw [cmpA_eq_compare hι ac (NF_head h3) h2
        (fun A hA B hB ↦ hac A (by simp [atoms, atoms_head_subset b A hA])
          B (by simp [atoms, hB]))] at h5
      exact not_lt.1 (fun h ↦ h5 (compare_gt_iff_gt.2 h))
    · rintro ⟨h1, h2, h3, h4, h5⟩
      refine ⟨h1, h2, h3, h4, ?_⟩
      rw [cmpA_eq_compare hι ac (NF_head h3) h2
        (fun A hA B hB ↦ hac A (by simp [atoms, atoms_head_subset b A hA])
          B (by simp [atoms, hB]))]
      exact fun h ↦ not_lt.2 h5 (compare_gt_iff_gt.1 h)
  · have ihb := NFc_iff_NF ac b
      (fun A hA B hB ↦ hac A (by simp [atoms, hA]) B (by simp [atoms, hB]))
    have ihg := NFc_iff_NF ac g
      (fun A hA B hB ↦ hac A (by simp [atoms, hA]) B (by simp [atoms, hB]))
    simp only [NFc, NF]
    rw [ihb, ihg]
    constructor
    · rintro ⟨h1, h2, h3, h4a, h4b⟩
      refine ⟨h1, h2, (lt_veblen_left_iff hι h1 h2).2 h3, (lt_veblen_right_iff hι h1 h2).2
        ⟨fun hA hlt ↦ h4a hA ?_, fun δ ε he hlt ↦ h4b δ ε he ?_⟩⟩
      · rw [cmpA_eq_compare hι ac h1 h2
          (fun A hA B hB ↦ hac A (by simp [atoms, hA]) B (by simp [atoms, hB]))]
        exact compare_lt_iff_lt.2 hlt
      · subst he
        have hδ : δ.NF ι := by simp only [NF] at h2; exact h2.1
        rw [cmpA_eq_compare hι ac h1 hδ
          (fun A hA B hB ↦ hac A (by simp [atoms, hA]) B (by simp [atoms, hB]))]
        exact compare_lt_iff_lt.2 hlt
    · rintro ⟨h1, h2, h3, h4⟩
      obtain ⟨h4a, h4b⟩ := (lt_veblen_right_iff hι h1 h2).1 h4
      refine ⟨h1, h2, (lt_veblen_left_iff hι h1 h2).1 h3, fun hA hc ↦ h4a hA ?_,
        fun δ ε he hc ↦ h4b δ ε he ?_⟩
      · rw [cmpA_eq_compare hι ac h1 h2
          (fun A hA B hB ↦ hac A (by simp [atoms, hA]) B (by simp [atoms, hB]))] at hc
        exact compare_lt_iff_lt.1 hc
      · subst he
        have hδ : δ.NF ι := by simp only [NF] at h2; exact h2.1
        rw [cmpA_eq_compare hι ac h1 hδ
          (fun A hA B hB ↦ hac A (by simp [atoms, hA]) B (by simp [atoms, hB]))] at hc
        exact compare_lt_iff_lt.1 hc
  · exact ⟨fun _ ↦ NF_of_isAtom hA, fun _ ↦ NFc_of_isAtom hA⟩
termination_by α.size
decreasing_by all_goals (subst_vars; simp only [size]; omega)

end Semantics

/-- `cmpA ac α β = .eq` only for α = β, if `ac` returns `.eq` only on equal atoms. -/
theorem eq_of_cmpA_eq (ac : Term → Term → Ordering) (α β : Term)
    (hac : ∀ A ∈ α.atoms, ∀ B ∈ β.atoms, ac A B = .eq → A = B) (h : cmpA ac α β = .eq) :
    α = β := by
  rcases kind_cases α with rfl | ⟨a1, a2, rfl⟩ | ⟨a1, a2, rfl⟩ | hαA <;>
  rcases kind_cases β with rfl | ⟨b1, b2, rfl⟩ | ⟨b1, b2, rfl⟩ | hβA
  · rfl
  · simp [cmpA_zero_left] at h
  · simp [cmpA_zero_left] at h
  · rw [cmpA_zero_left (fun h' ↦ by simp [h', isAtom] at hβA)] at h
    cases h
  · simp [cmpA_zero_right] at h
  · rw [cmpA_add_add, Ordering.then_eq_eq] at h
    rw [eq_of_cmpA_eq ac a1 b1
        (fun A hA B hB ↦ hac A (by simp [atoms, hA]) B (by simp [atoms, hB])) h.1,
      eq_of_cmpA_eq ac a2 b2
        (fun A hA B hB ↦ hac A (by simp [atoms, hA]) B (by simp [atoms, hB])) h.2]
  · rw [cmpA_add_prin a1 a2 (by simp [isPrincipal])] at h
    split_ifs at h
  · rw [cmpA_add_prin a1 a2 (isPrincipal_of_isAtom hβA)] at h
    split_ifs at h
  · simp [cmpA_zero_right] at h
  · rw [cmpA_prin_add (by simp [isPrincipal]) b1 b2] at h
    split_ifs at h
  · rw [cmpA_phi_phi] at h
    rcases h1 : cmpA ac a1 b1 with _ | _ | _ <;> rw [h1] at h <;> simp only [Ordering.select3]
      at h
    · split_ifs at h
    · rw [eq_of_cmpA_eq ac a1 b1
          (fun A hA B hB ↦ hac A (by simp [atoms, hA]) B (by simp [atoms, hB])) h1,
        eq_of_cmpA_eq ac a2 b2
          (fun A hA B hB ↦ hac A (by simp [atoms, hA]) B (by simp [atoms, hB])) h]
    · split_ifs at h
  · rw [cmpA_phi_atom a1 a2 hβA] at h
    split_ifs at h
  · rw [cmpA_zero_right (fun h' ↦ by simp [h', isAtom] at hαA)] at h
    cases h
  · rw [cmpA_prin_add (isPrincipal_of_isAtom hαA) b1 b2] at h
    split_ifs at h
  · rw [cmpA_atom_phi hαA b1 b2] at h
    split_ifs at h
  · rw [cmpA_atom_atom hαA hβA] at h
    exact hac α (by simp [atoms_of_isAtom hαA]) β (by simp [atoms_of_isAtom hβA]) h
termination_by α.size + β.size
decreasing_by all_goals (subst_vars; simp only [size]; omega)

/-- `ac` is a linear order on the finite set `S` of atoms. -/
structure IsLinOn (ac : Term → Term → Ordering) (S : Finset Term) : Prop where
  eq_iff : ∀ A ∈ S, ∀ B ∈ S, ac A B = .eq ↔ A = B
  swap : ∀ A ∈ S, ∀ B ∈ S, ac B A = (ac A B).swap
  trans : ∀ A ∈ S, ∀ B ∈ S, ∀ C ∈ S, ac A B = .lt → ac B C = .lt → ac A C = .lt

/-- The number of atoms of `S` below `A`. -/
def rank (ac : Term → Term → Ordering) (S : Finset Term) (A : Term) : ℕ :=
  (S.filter (fun B ↦ ac B A = .lt)).card

theorem rank_lt {ac : Term → Term → Ordering} {S : Finset Term} (h : IsLinOn ac S) {A B : Term}
    (hA : A ∈ S) (hB : B ∈ S) (hlt : ac A B = .lt) : rank ac S A < rank ac S B := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨A, Finset.mem_filter.2 ⟨hA, hlt⟩, fun hmem ↦ ?_⟩
    have hAA : ac A A = .eq := (h.eq_iff A hA A hA).2 rfl
    rw [(Finset.mem_filter.1 hmem).2] at hAA
    cases hAA
  · intro C hC
    obtain ⟨hCS, hCA⟩ := Finset.mem_filter.1 hC
    exact Finset.mem_filter.2 ⟨hCS, h.trans C hCS A hA B hB hCA hlt⟩

/-- A linear order on finitely many atoms is induced by strongly critical numbers. -/
theorem exists_interp {ac : Term → Term → Ordering} {S : Finset Term} (h : IsLinOn ac S) :
    ∃ ι : Term → Ordinal.{u}, (∀ A, A.isAtom → IsStronglyCritical (ι A)) ∧
      ∀ A ∈ S, ∀ B ∈ S, ac A B = compare (ι A) (ι B) := by
  refine ⟨fun A ↦ Γ_ (rank ac S A : Ordinal.{u}), fun A _ ↦ ⟨_, rfl⟩, fun A hA B hB ↦ ?_⟩
  rcases hc : ac A B with _ | _ | _
  · exact (compare_lt_iff_lt.2 (gamma_lt_gamma.2 (by exact_mod_cast rank_lt h hA hB hc))).symm
  · rw [(h.eq_iff A hA B hB).1 hc]
    exact (compare_eq_iff_eq.2 rfl).symm
  · have hBA : ac B A = .lt := by rw [h.swap A hA B hB, hc]; rfl
    exact (compare_gt_iff_gt.2 (gamma_lt_gamma.2 (by exact_mod_cast rank_lt h hB hA hBA))).symm

section Linear

variable {ac : Term → Term → Ordering} {S : Finset Term}

private theorem compat_of_subset {ι : Term → Ordinal.{u}}
    (hι : ∀ A ∈ S, ∀ B ∈ S, ac A B = compare (ι A) (ι B)) {α β : Term}
    (hα : ∀ A ∈ α.atoms, A ∈ S) (hβ : ∀ A ∈ β.atoms, A ∈ S) :
    ∀ A ∈ α.atoms, ∀ B ∈ β.atoms, ac A B = compare (ι A) (ι B) :=
  fun A hA B hB ↦ hι A (hα A hA) B (hβ B hB)

/-- `cmpA ac` is antisymmetric on terms in normal form over `S`. -/
theorem cmpA_swap (h : IsLinOn ac S) {α β : Term} (hαS : ∀ A ∈ α.atoms, A ∈ S)
    (hβS : ∀ A ∈ β.atoms, A ∈ S) (hα : α.NFc (cmpA ac)) (hβ : β.NFc (cmpA ac)) :
    cmpA ac β α = (cmpA ac α β).swap := by
  obtain ⟨ι, hι, hS⟩ := exists_interp.{0} h
  have hα' := (NFc_iff_NF hι ac α (compat_of_subset hS hαS hαS)).1 hα
  have hβ' := (NFc_iff_NF hι ac β (compat_of_subset hS hβS hβS)).1 hβ
  rw [cmpA_eq_compare hι ac hβ' hα' (compat_of_subset hS hβS hαS),
    cmpA_eq_compare hι ac hα' hβ' (compat_of_subset hS hαS hβS)]
  rcases lt_trichotomy (α.eval ι) (β.eval ι) with hl | he | hl
  · rw [compare_gt_iff_gt.2 hl, compare_lt_iff_lt.2 hl]; rfl
  · rw [he, compare_eq_iff_eq.2 rfl]; rfl
  · rw [compare_lt_iff_lt.2 hl, compare_gt_iff_gt.2 hl]; rfl

/-- `cmpA ac α β = .eq` iff α = β, for terms in normal form over `S`. -/
theorem cmpA_eq_iff (h : IsLinOn ac S) {α β : Term} (hαS : ∀ A ∈ α.atoms, A ∈ S)
    (hβS : ∀ A ∈ β.atoms, A ∈ S) (hα : α.NFc (cmpA ac)) :
    cmpA ac α β = .eq ↔ α = β := by
  constructor
  · exact eq_of_cmpA_eq ac α β
      (fun A hA B hB ↦ (h.eq_iff A (hαS A hA) B (hβS B hB)).1)
  · rintro rfl
    obtain ⟨ι, hι, hS⟩ := exists_interp.{0} h
    have hα' := (NFc_iff_NF hι ac α (compat_of_subset hS hαS hαS)).1 hα
    rw [cmpA_eq_compare hι ac hα' hα' (compat_of_subset hS hαS hαS)]
    exact compare_eq_iff_eq.2 rfl

/-- `cmpA ac` is transitive on terms in normal form over `S`. -/
theorem cmpA_trans (h : IsLinOn ac S) {α β γ : Term} (hαS : ∀ A ∈ α.atoms, A ∈ S)
    (hβS : ∀ A ∈ β.atoms, A ∈ S) (hγS : ∀ A ∈ γ.atoms, A ∈ S) (hα : α.NFc (cmpA ac))
    (hβ : β.NFc (cmpA ac)) (hγ : γ.NFc (cmpA ac)) (h1 : cmpA ac α β = .lt)
    (h2 : cmpA ac β γ = .lt) : cmpA ac α γ = .lt := by
  obtain ⟨ι, hι, hS⟩ := exists_interp.{0} h
  have hα' := (NFc_iff_NF hι ac α (compat_of_subset hS hαS hαS)).1 hα
  have hβ' := (NFc_iff_NF hι ac β (compat_of_subset hS hβS hβS)).1 hβ
  have hγ' := (NFc_iff_NF hι ac γ (compat_of_subset hS hγS hγS)).1 hγ
  rw [cmpA_eq_compare hι ac hα' hβ' (compat_of_subset hS hαS hβS)] at h1
  rw [cmpA_eq_compare hι ac hβ' hγ' (compat_of_subset hS hβS hγS)] at h2
  rw [cmpA_eq_compare hι ac hα' hγ' (compat_of_subset hS hαS hγS)]
  exact compare_lt_iff_lt.2 ((compare_lt_iff_lt.1 h1).trans (compare_lt_iff_lt.1 h2))

end Linear

end Term

end PiNColl
