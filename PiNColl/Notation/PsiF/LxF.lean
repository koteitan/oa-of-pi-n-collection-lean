import PiNColl.Notation.PsiF.Lin

/-!
# The fragment with ψ_S^f for †-terms S: f <^0_lx g on the fragment

On the finite functions of the fragment, f <^0_lx g with base I_N (Definition 3.25) is the
lexicographic order of (d, ξ) for f = {(d, ξ)}, with ∅ the least (`Term.F4.lxLt_iff_lexF`).
The proof reads the terms through an interpretation of their atoms by strongly critical numbers
(`Term.exists_interp`) and uses `Term.lxLt_single`.
-/

namespace PiNColl

namespace Term

universe u

theorem eval_two (ι : Term → Ordinal.{u}) : (Term.add one one).eval ι = 2 := by
  simp [one, Ordinal.veblen_zero_apply, one_add_one_eq_two]

theorem nf_two (ι : Term → Ordinal.{u}) : (Term.add one one).NF ι := by
  simp [NF, one, isPrincipal, headVal, Ordinal.veblen_zero_apply]

theorem atomsIn_two (S : Set Term) : AtomsIn S (Term.add one one) := by
  simp [AtomsIn, atoms, one]

namespace F4

section LxF

variable {N n : ℕ}

/-- The lexicographic order of the finite functions of the fragment: ∅ < {(d, ξ)}, and
{(d, ξ)} < {(d', ξ')} iff d < d', or d = d' and ξ < ξ'. -/
def LexF (N : ℕ) : FTerm → FTerm → Prop
  | .nil, .cons _ _ _ => True
  | .cons d ξ _, .cons d' ξ' _ =>
      cmpA (atomCmp N) d d' = .lt ∨ (d = d' ∧ cmpA (atomCmp N) ξ ξ' = .lt)
  | _, _ => False

/-- The finite function of a ψ-term of the fragment of length at most n + 1: ∅ or {(d, ξ)} with
d, ξ in the fragment of length at most n. -/
def FOKn (N n : ℕ) (f : FTerm) : Prop :=
  f = .nil ∨ ∃ d ξ, f = .cons d ξ .nil ∧ FragS N d ∧ FragS N ξ ∧ d.size ≤ n ∧ ξ.size ≤ n ∧
    ξ ≠ .zero ∧ cmpA (atomCmp N) ξ (powAtom (atomCmp N) .IN (.add one one)) = .lt

theorem FragS.fokn {σ : Term} {f : FTerm} {a : Term} (h : FragS N (.psi σ f a))
    (hn : (Term.psi σ f a).size ≤ n + 1) : FOKn N n f := by
  rcases h.fok with rfl | ⟨d, ξ, rfl, hξ0, hξL, -, -⟩
  · exact Or.inl rfl
  · obtain ⟨hd, hξ, -⟩ := h.psi_cases.1
    have := size_pos σ
    have := size_pos a
    simp only [size, FTerm.size] at hn
    exact Or.inr ⟨d, ξ, rfl, hd, hξ, by omega, by omega, hξ0, hξL⟩

/-- An interpretation of the atoms of terms of length at most n and of I_N. -/
theorem exists_interp_F (H : LinLeS N n) (hn : 1 ≤ n) (ts : List Term)
    (hts : ∀ t ∈ ts, FragS N t ∧ t.size ≤ n) :
    ∃ ι : Term → Ordinal.{0}, (∀ A, A.isAtom → IsStronglyCritical (ι A)) ∧
      Agree (atomCmp N) ι ↑((ts.flatMap atoms ++ [Term.IN]).toFinset) ∧
      .IN ∈ (↑((ts.flatMap atoms ++ [Term.IN]).toFinset) : Set Term) ∧
      ∀ t ∈ ts, AtomsIn ↑((ts.flatMap atoms ++ [Term.IN]).toFinset) t ∧ t.NF ι := by
  have hlin : IsLinOn (atomCmp N) (ts.flatMap atoms ++ [Term.IN]).toFinset := by
    refine H.isLinOn fun A hA ↦ ?_
    rw [List.mem_toFinset, List.mem_append, List.mem_flatMap] at hA
    rcases hA with ⟨t, ht, hAt⟩ | hA
    · exact mem_atoms_goodS (hts t ht).1 (hts t ht).2 hAt
    · simp only [List.mem_singleton] at hA
      subst hA
      exact ⟨⟨rfl, trivial⟩, by simp only [size]; omega⟩
  obtain ⟨ι, hι, hS⟩ := exists_interp.{0} hlin
  have hmem : ∀ t ∈ ts, ∀ A ∈ t.atoms,
      A ∈ (ts.flatMap atoms ++ [Term.IN]).toFinset := fun t ht A hA ↦ by
    simp only [List.mem_toFinset, List.mem_append, List.mem_flatMap]
    exact Or.inl ⟨t, ht, hA⟩
  refine ⟨ι, hι, fun A hA B hB ↦ hS A hA B hB, by simp, fun t ht ↦ ⟨fun A hA ↦ hmem t ht A hA, ?_⟩⟩
  exact (NFc_iff_NF hι (atomCmp N) t
    (fun A hA B hB ↦ hS A (hmem t ht A hA) B (hmem t ht B hB))).1 (hts t ht).1.nfc

/-- The facts of `Term.PairOK` for a pair of a finite function of the fragment. -/
theorem pairOK_of {ι : Term → Ordinal.{0}} (hι : ∀ A, A.isAtom → IsStronglyCritical (ι A))
    {S : Set Term} (hag : Agree (atomCmp N) ι S) (hIN : .IN ∈ S) {d ξ : Term}
    (hd : AtomsIn S d ∧ d.NF ι) (hξ : AtomsIn S ξ ∧ ξ.NF ι) (hξ0 : ξ ≠ .zero)
    (hξL : cmpA (atomCmp N) ξ (powAtom (atomCmp N) .IN (.add one one)) = .lt) :
    PairOK ι S .IN d ξ := by
  obtain ⟨p1, p2, p3⟩ := powAtom_spec hι hag (L := .IN) rfl hIN (nf_two ι) (atomsIn_two S)
  rw [cmpA_eq_of_agree hag hι hξ.2 p2 hξ.1 p3, p1, eval_two] at hξL
  exact ⟨hd.2, hξ.2, hd.1, hξ.1, (eval_pos hι hξ.2 hξ0).ne', compare_lt_iff_lt.1 hξL⟩

/-- On the finite functions of the fragment, f <^0_lx g is `LexF`. -/
theorem lxLt_iff_lexF (H : LinLeS N n) {f g : FTerm} (hf : FOKn N n f) (hg : FOKn N n g) :
    lxLt (atomCmp N) .IN f.toList g.toList = true ↔ LexF N f g := by
  rcases hf with rfl | ⟨d, ξ, rfl, hd, hξ, hdn, hξn, hξ0, hξL⟩ <;>
    rcases hg with rfl | ⟨d', ξ', rfl, hd', hξ', hdn', hξn', hξ0', hξL'⟩
  · simp [FTerm.toList, lxLt_nil_nil, LexF]
  · have hn : 1 ≤ n := le_trans (size_pos ξ') hξn'
    obtain ⟨ι, hι, hag, hIN, hts⟩ := exists_interp_F H hn [d', ξ']
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro t (rfl | rfl) <;> simp_all)
    have q := pairOK_of hι hag hIN (hts d' (by simp)) (hts ξ' (by simp)) hξ0' hξL'
    simp [FTerm.toList, lxLt_nil_single hι hag rfl hIN q, LexF]
  · have hn : 1 ≤ n := le_trans (size_pos ξ) hξn
    obtain ⟨ι, hι, hag, hIN, hts⟩ := exists_interp_F H hn [d, ξ]
      (by simp only [List.mem_cons, List.not_mem_nil, or_false]; rintro t (rfl | rfl) <;> simp_all)
    have p := pairOK_of hι hag hIN (hts d (by simp)) (hts ξ (by simp)) hξ0 hξL
    simp [FTerm.toList, lxLt_single_nil hι hag rfl hIN p, LexF]
  · have hn : 1 ≤ n := le_trans (size_pos ξ) hξn
    obtain ⟨ι, hι, hag, hIN, hts⟩ := exists_interp_F H hn [d, ξ, d', ξ']
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro t (rfl | rfl | rfl | rfl) <;> simp_all)
    have p := pairOK_of hι hag hIN (hts d (by simp)) (hts ξ (by simp)) hξ0 hξL
    have q := pairOK_of hι hag hIN (hts d' (by simp)) (hts ξ' (by simp)) hξ0' hξL'
    simp only [FTerm.toList, LexF]
    rw [lxLt_single hι hag rfl hIN p q]
    have c1 := cmpA_eq_of_agree hag hι p.dN q.dN p.dS q.dS
    have c2 := cmpA_eq_of_agree hag hι p.xN q.xN p.xS q.xS
    have e1 : d.eval ι = d'.eval ι ↔ d = d' := by
      rw [← compare_eq_iff_eq, ← c1]
      exact H.cmp_eq_iff hd hd' hdn hdn'
    rw [c1, c2, compare_lt_iff_lt, compare_lt_iff_lt, e1]

theorem LexF.tri (H : LinLeS N n) {f g : FTerm} (hf : FOKn N n f) (hg : FOKn N n g)
    (hne : f ≠ g) : LexF N f g ∨ LexF N g f := by
  rcases hf with rfl | ⟨d, ξ, rfl, hd, hξ, hdn, hξn, -, -⟩ <;>
    rcases hg with rfl | ⟨d', ξ', rfl, hd', hξ', hdn', hξn', -, -⟩
  · exact absurd rfl hne
  · exact Or.inl trivial
  · exact Or.inr trivial
  · simp only [LexF]
    have s1 := H.cmp_swap hd hd' hdn hdn'
    have s2 := H.cmp_swap hξ hξ' hξn hξn'
    rcases h1 : cmpA (atomCmp N) d d' with _ | _ | _
    · exact Or.inl (Or.inl rfl)
    · have e1 := (H.cmp_eq_iff hd hd' hdn hdn').1 h1
      subst e1
      rcases h2 : cmpA (atomCmp N) ξ ξ' with _ | _ | _
      · exact Or.inl (Or.inr ⟨rfl, rfl⟩)
      · exact absurd (by rw [(H.cmp_eq_iff hξ hξ' hξn hξn').1 h2]) hne
      · refine Or.inr (Or.inr ⟨rfl, ?_⟩)
        rw [s2, h2]; rfl
    · refine Or.inr (Or.inl ?_)
      rw [s1, h1]; rfl

theorem LexF.asymm (H : LinLeS N n) {f g : FTerm} (hf : FOKn N n f) (hg : FOKn N n g)
    (h : LexF N f g) : ¬ LexF N g f := by
  rcases hf with rfl | ⟨d, ξ, rfl, hd, hξ, hdn, hξn, -, -⟩ <;>
    rcases hg with rfl | ⟨d', ξ', rfl, hd', hξ', hdn', hξn', -, -⟩
  · exact h.elim
  · simp [LexF]
  · exact h.elim
  · simp only [LexF] at h ⊢
    have s1 := H.cmp_swap hd hd' hdn hdn'
    have s2 := H.cmp_swap hξ hξ' hξn hξn'
    rintro (h' | ⟨rfl, h'⟩)
    · rcases h with h | ⟨rfl, -⟩
      · rw [s1, h] at h'; cases h'
      · rw [cmpA_root_self] at h'; cases h'
    · rcases h with h | ⟨-, h⟩
      · rw [cmpA_root_self] at h; cases h
      · rw [s2, h] at h'; cases h'

theorem LexF.trans (H : LinLeS N n) {f g h : FTerm} (hf : FOKn N n f) (hg : FOKn N n g)
    (hh : FOKn N n h) (h1 : LexF N f g) (h2 : LexF N g h) : LexF N f h := by
  rcases hf with rfl | ⟨d, ξ, rfl, hd, hξ, hdn, hξn, -, -⟩ <;>
    rcases hg with rfl | ⟨d', ξ', rfl, hd', hξ', hdn', hξn', -, -⟩ <;>
    rcases hh with rfl | ⟨d'', ξ'', rfl, hd'', hξ'', hdn'', hξn'', -, -⟩ <;>
    simp only [LexF] at h1 h2 ⊢
  · rcases h1 with h1 | ⟨rfl, h1⟩ <;> rcases h2 with h2 | ⟨rfl, h2⟩
    · exact Or.inl (H.cmp_trans hd hd' hd'' hdn hdn' hdn'' h1 h2)
    · exact Or.inl h1
    · exact Or.inl h2
    · exact Or.inr ⟨rfl, H.cmp_trans hξ hξ' hξ'' hξn hξn' hξn'' h1 h2⟩

end LxF

end F4

end Term

end PiNColl
