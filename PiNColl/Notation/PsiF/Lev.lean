import PiNColl.Notation.PsiF.CB

/-!
# The fragment with ψ_S^f for †-terms S: tools for the inner induction

* `Term.F4.lt_of_lvS`: atoms on different levels
  ψ_Ω(a) < Ω < {ψ_{I_N}(a), S^{†j}, ψ_S^f(a)} < I_N compare by their levels.
* `Term.F4.famKey`: an atom whose ψ-terms ψ_σ^h(e) on its chain are below ψ_σ^g(b) is below
  ψ_σ^g(b) in the key order.
* Comparisons of keys of the atoms on the level of I_N with their links.

`Term.OccNB.split`, `Term.lex_nil_left_iff`, `Term.keyLtS_psiI_left`, `Term.keyLtS_dag_psiI`,
`Term.Chain.dag_inv` and `Term.Chain.size_lt` do not depend on the fragment and are reused.
-/

namespace PiNColl

namespace Term

namespace F4

section Lev

variable {N : ℕ}

theorem lt_of_lvS {x y : Term} (hx : AtomS N x) (hy : AtomS N y) (h : lvS x < lvS y) :
    ltAtom N x y = true ∧ ltAtom N y x = false := by
  rcases hx.2.atom_cases hx.1 with rfl | rfl | ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨j, U, rfl⟩ |
      ⟨j, U, f, c, rfl⟩ <;>
    rcases hy.2.atom_cases hy.1 with rfl | rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨k, T, rfl⟩ |
      ⟨k, T, g, a, rfl⟩ <;>
    simp only [lvS] at h <;> (try omega)
  · exact ⟨ltAtom_IN N (by simp), IN_ltAtom N _⟩
  · exact ⟨ltAtom_Omega_psiI N a, ltAtom_psiI_Omega N a⟩
  · exact ⟨ltAtom_Omega_dag N k T, ltAtom_dag_Omega N hy.2.2.2.marker_eq⟩
  · exact ⟨ltAtom_Omega_psiD N k T g a, ltAtom_psiD_Omega N hy.2.psiD_sub.2.2.marker_eq g a⟩
  · exact ⟨ltAtom_psi_sub N _ _ c, ltAtom_Omega_psiW N c⟩
  · exact ⟨ltAtom_IN N (by simp), IN_ltAtom N _⟩
  · exact ⟨ltAtom_psiW_psiI N c a, ltAtom_psiI_psiW N a c⟩
  · exact ⟨ltAtom_psiW_dag N c k T, ltAtom_dag_psiW N hy.2.2.2.marker_eq c⟩
  · exact ⟨ltAtom_psiW_psiD N c k T g a, ltAtom_psiD_psiW N hy.2.psiD_sub.2.2.marker_eq g a c⟩
  · exact ⟨ltAtom_IN N (by simp), IN_ltAtom N _⟩
  · exact ⟨ltAtom_IN N (by simp), IN_ltAtom N _⟩
  · exact ⟨ltAtom_IN N (by simp), IN_ltAtom N _⟩

theorem lvS_le_of_lt {x y : Term} (hx : AtomS N x) (hy : AtomS N y) (h : ltAtom N x y = true) :
    lvS x ≤ lvS y := by
  by_contra h'
  rw [(lt_of_lvS hy hx (by omega)).2] at h
  cases h

/-- Atoms on the same level: two ψ_Ω-terms, Ω, I_N, or two atoms on the level of I_N. -/
theorem lvS_eq_cases {x y : Term} (hx : AtomS N x) (hy : AtomS N y) (h : lvS x = lvS y) :
    (∃ c b, x = .psi .Omega .nil c ∧ y = .psi .Omega .nil b) ∨ (x = .Omega ∧ y = .Omega) ∨
      (x = .IN ∧ y = .IN) ∨ (L2S N x ∧ L2S N y) := by
  rcases hx.2.atom_cases hx.1 with rfl | rfl | ⟨c, rfl⟩ | h1 <;>
    rcases hy.2.atom_cases hy.1 with rfl | rfl | ⟨a, rfl⟩ | h2
  all_goals first
    | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    | exact Or.inl ⟨_, _, rfl, rfl⟩
    | skip
  all_goals
    try rcases h1 with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
  all_goals
    try rcases h2 with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩
  all_goals
    simp only [lvS] at h
  all_goals first
    | omega
    | exact Or.inr (Or.inr (Or.inr ⟨⟨hx, rfl⟩, ⟨hy, rfl⟩⟩))

/-- An atom on the level of I_N whose ψ-terms ψ_σ^h(e) on its chain are below ψ_σ^g(b), and
which is below σ in the key order if σ is a †-term, is below ψ_σ^g(b) in the key order. -/
theorem famKey {σ b v : Term} {g : FTerm} (hβ : FragS N (.psi σ g b)) (hσ : SubL2 σ)
    (hv : L2S N v) (hvσ : σ = .IN ∨ KeyLtS N v σ)
    (hsib : ∀ h e, Chain (.psi σ h e) v → ltAtom N (.psi σ h e) (.psi σ g b) = true) :
    KeyLtS N v (.psi σ g b) := by
  obtain ⟨-, -, ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨k, T, rfl, hσf, -, -⟩⟩ := hβ.psi_cases
  · rcases hσ with h | h <;> simp [isDag] at h
  · rw [keyLtS_psiI_right]
    have hvb : B2S N v := Or.inr hv
    have hρ := hvb.chain_root
    rcases hvb.root with h0 | ⟨r, hr, -⟩
    · rw [h0]; exact cmpA_zero_left (by simp)
    · rw [hr] at hρ ⊢
      have h1 := hsib .nil r hρ
      exact cmpA_lt_of N rfl rfl (by intro h; rw [h] at h1; simp at h1) h1
  · by_cases hfam : ∃ h e', Chain (.psi (.dag k T) h e') v
    · obtain ⟨h, e', hc⟩ := hfam
      exact keyLtS_desc ((Chain.b2s hc (Or.inr hv)).frag) (Or.inr rfl) (hsib h e' hc) hc
    · have hk : KeyLtS N v (.dag k T) := hvσ.resolve_left (by simp)
      exact keyLtS_low (Or.inr hv) hσf.dag_base hσf.1 hk (fun h e' hc ↦ hfam ⟨h, e', hc⟩) .refl

theorem stepsS_ne_nil {x : Term} (hx : L2S N x) (h : rootS x ≠ x) : stepsS x ≠ [] := by
  rcases hx.cases with ⟨a, rfl, -⟩ | ⟨j, T, rfl, -⟩ | ⟨k, T, f, a, rfl, -⟩
  · simp at h
  · simp
  · simp

theorem L2S.rootS_ne {x : Term} (hx : L2S N x) (h : ¬ ∃ a, x = .psi .IN .nil a) : rootS x ≠ x := by
  rcases hx.cases with ⟨a, rfl, -⟩ | ⟨j, T, rfl, hf⟩ | ⟨k, T, f, a, rfl, hf⟩
  · exact absurd ⟨a, rfl⟩ h
  · intro h'
    have := size_rootS_le T
    rw [rootS_dag] at h'
    rw [h'] at this
    simp only [size] at this
    omega
  · intro h'
    have := size_rootS_le T
    rw [rootS_psiD] at h'
    rw [h'] at this
    simp only [size] at this
    omega

/-- 0 is below the atoms on the level of I_N in the key order. -/
theorem keyLtS_zero_left {y : Term} (hy : L2S N y) : KeyLtS N .zero y := by
  unfold KeyLtS
  by_cases h : rootS y = .zero
  · refine Or.inr ⟨by rw [h]; rfl, ?_⟩
    rw [stepsS_zero, lex_nil_left_iff]
    refine stepsS_ne_nil hy (fun h' ↦ ?_)
    rw [h'] at h
    subst h
    exact absurd hy.1.1 (by simp [isAtom])
  · rw [rootS_zero]
    exact Or.inl (cmpA_zero_left h)

/-- ψ_{I_N}(a) < ψ_S(b) iff ψ_{I_N}(a) < S, in the key order. -/
theorem keyLtS_psiI_psiD {a b : Term} {k : ℕ} {T : Term} {f : FTerm} :
    KeyLtS N (.psi .IN .nil a) (.psi (.dag k T) f b) ↔
      KeyLtS N (.psi .IN .nil a) (.dag k T) := by
  rw [keyLtS_psiI_left, keyLtS_psiI_left]
  simp

/-- ψ_S(b) < ψ_{I_N}(a) iff S < ψ_{I_N}(a), in the key order. -/
theorem keyLtS_psiD_psiI {a b : Term} {k : ℕ} {T : Term} {f : FTerm} :
    KeyLtS N (.psi (.dag k T) f b) (.psi .IN .nil a) ↔
      KeyLtS N (.dag k T) (.psi .IN .nil a) := by
  rw [keyLtS_psiI_right, keyLtS_psiI_right]
  simp

/-- The steps of the base T of T^{†j} are on levels at least 2j. -/
theorem steps_lvl_base {j : ℕ} {T : Term} (h : FragS N (.dag j T)) :
    ∀ s ∈ stepsS T, 2 * j ≤ s.lvl := by
  intro s hs
  have := B2S.steps_lvl h.dag_base s hs
  have := h.2.1
  omega

/-- The steps of an atom on the level of I_N are on levels at least 2·dl. -/
theorem steps_lvl_dag {j : ℕ} {T : Term} (h : FragS N (.dag j T)) :
    ∀ s ∈ stepsS (.dag j T), 2 * j ≤ s.lvl := by
  intro s hs
  simp only [stepsS_dag, List.mem_append, List.mem_singleton] at hs
  rcases hs with hs | rfl
  · exact steps_lvl_base h s hs
  · simp [Step.lvl]

theorem steps_lvl_psiD {k : ℕ} {T b : Term} {f : FTerm} (h : FragS N (.psi (.dag k T) f b)) :
    ∀ s ∈ stepsS (.psi (.dag k T) f b), 2 * k - 1 ≤ s.lvl := by
  have hσ := h.psiD_sub
  intro s hs
  simp only [stepsS_psiD, List.mem_append, List.mem_singleton] at hs
  rcases hs with hs | rfl
  · have := steps_lvl_base hσ s hs
    omega
  · simp only [Step.lvl]
    have := hσ.1
    omega

theorem Chain.psi_inv {u : Term} {k : ℕ} {T b : Term} {f : FTerm}
    (h : Chain u (.psi (.dag k T) f b)) (hne : u ≠ .psi (.dag k T) f b) : Chain u T := by
  cases h with
  | refl => exact absurd rfl hne
  | psi h => exact h

end Lev

end F4

end Term

end PiNColl
