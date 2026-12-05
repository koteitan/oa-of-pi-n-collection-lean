import PiNColl.Notation.PsiS.CB

/-!
# The fragment with ψ_S for †-terms S: tools for the inner induction

* `Term.lt_of_lvS`: atoms on different levels ψ_Ω(a) < Ω < {ψ_{I_N}(a), S^{†j}, ψ_S(a)} < I_N
  compare by their levels.
* `Term.OccNB.split`: a way through atoms not below X splits at the first atom below Y.
* `Term.famKey`: an atom whose ψ-terms ψ_σ(e) on its chain are below ψ_σ(b) is below ψ_σ(b) in
  the key order.
* Comparisons of keys of the atoms on the level of I_N with their links.
-/

namespace PiNColl

namespace Term

section Lev

variable {N : ℕ}

/-- Atoms on different levels compare by their levels. -/
theorem lt_of_lvS {x y : Term} (hx : AtomS N x) (hy : AtomS N y) (h : lvS x < lvS y) :
    ltAtom N x y = true ∧ ltAtom N y x = false := by
  rcases hx.2.atom_cases hx.1 with rfl | rfl | ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨j, U, rfl⟩ |
      ⟨j, U, c, rfl⟩ <;>
    rcases hy.2.atom_cases hy.1 with rfl | rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨k, T, rfl⟩ |
      ⟨k, T, a, rfl⟩ <;>
    simp only [lvS] at h <;> (try omega)
  · exact ⟨ltAtom_IN N (by simp), IN_ltAtom N _⟩
  · exact ⟨ltAtom_Omega_psiI N a, ltAtom_psiI_Omega N a⟩
  · exact ⟨ltAtom_Omega_dag N k T, ltAtom_dag_Omega N hy.2.2.2.marker_eq⟩
  · exact ⟨ltAtom_Omega_psiD N k T a, ltAtom_psiD_Omega N hy.2.psiD_sub.2.2.marker_eq a⟩
  · exact ⟨ltAtom_psi_sub N _ _ c, ltAtom_Omega_psiW N c⟩
  · exact ⟨ltAtom_IN N (by simp), IN_ltAtom N _⟩
  · exact ⟨ltAtom_psiW_psiI N c a, ltAtom_psiI_psiW N a c⟩
  · exact ⟨ltAtom_psiW_dag N c k T, ltAtom_dag_psiW N hy.2.2.2.marker_eq c⟩
  · exact ⟨ltAtom_psiW_psiD N c k T a, ltAtom_psiD_psiW N hy.2.psiD_sub.2.2.marker_eq a c⟩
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
    try rcases h1 with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩
  all_goals
    try rcases h2 with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩
  all_goals
    simp only [lvS] at h
  all_goals first
    | omega
    | exact Or.inr (Or.inr (Or.inr ⟨⟨hx, rfl⟩, ⟨hy, rfl⟩⟩))

/-- A way through atoms not below X to an atom u not below X either avoids the atoms below Y,
or meets a first atom below Y. -/
theorem OccNB.split {B : Term → Bool} (B' : Term → Bool) {u : Term} (hu : u.isAtom = true)
    (huB : B u = false) : ∀ {c : Term}, OccNB B u c →
    (OccNB B' u c ∧ B' u = false) ∨
      ∃ w, OccNB B' w c ∧ w.isAtom = true ∧ B' w = true ∧ B w = false
  | _, .refl => by
    cases h : B' u
    · exact Or.inl ⟨.refl, rfl⟩
    · exact Or.inr ⟨u, .refl, hu, h, huB⟩
  | _, .addL h => by
    rcases OccNB.split B' hu huB h with ⟨h1, h2⟩ | ⟨w, h1, h2⟩
    · exact Or.inl ⟨.addL h1, h2⟩
    · exact Or.inr ⟨w, .addL h1, h2⟩
  | _, .addR h => by
    rcases OccNB.split B' hu huB h with ⟨h1, h2⟩ | ⟨w, h1, h2⟩
    · exact Or.inl ⟨.addR h1, h2⟩
    · exact Or.inr ⟨w, .addR h1, h2⟩
  | _, .phiL h => by
    rcases OccNB.split B' hu huB h with ⟨h1, h2⟩ | ⟨w, h1, h2⟩
    · exact Or.inl ⟨.phiL h1, h2⟩
    · exact Or.inr ⟨w, .phiL h1, h2⟩
  | _, .phiR h => by
    rcases OccNB.split B' hu huB h with ⟨h1, h2⟩ | ⟨w, h1, h2⟩
    · exact Or.inl ⟨.phiR h1, h2⟩
    · exact Or.inr ⟨w, .phiR h1, h2⟩
  | .psi τ f a, .sub hB h => by
    cases h' : B' (.psi τ f a)
    · rcases OccNB.split B' hu huB h with ⟨h1, h2⟩ | ⟨w, h1, h2⟩
      · exact Or.inl ⟨.sub h' h1, h2⟩
      · exact Or.inr ⟨w, .sub h' h1, h2⟩
    · exact Or.inr ⟨_, .refl, rfl, h', hB⟩
  | .psi τ f a, .arg hB h => by
    cases h' : B' (.psi τ f a)
    · rcases OccNB.split B' hu huB h with ⟨h1, h2⟩ | ⟨w, h1, h2⟩
      · exact Or.inl ⟨.arg h' h1, h2⟩
      · exact Or.inr ⟨w, .arg h' h1, h2⟩
    · exact Or.inr ⟨_, .refl, rfl, h', hB⟩
  | .dag j T, .base hB h => by
    cases h' : B' (.dag j T)
    · rcases OccNB.split B' hu huB h with ⟨h1, h2⟩ | ⟨w, h1, h2⟩
      · exact Or.inl ⟨.base h' h1, h2⟩
      · exact Or.inr ⟨w, .base h' h1, h2⟩
    · exact Or.inr ⟨_, .refl, rfl, h', hB⟩

/-- An atom on the level of I_N whose ψ-terms ψ_σ(e) on its chain are below ψ_σ(b), and which
is below σ in the key order if σ is a †-term, is below ψ_σ(b) in the key order. -/
theorem famKey {σ b v : Term} (hβ : FragS N (.psi σ .nil b)) (hσ : SubL2 σ) (hv : L2S N v)
    (hvσ : σ = .IN ∨ KeyLtS N v σ)
    (hsib : ∀ e, Chain (.psi σ .nil e) v → ltAtom N (.psi σ .nil e) (.psi σ .nil b) = true) :
    KeyLtS N v (.psi σ .nil b) := by
  obtain ⟨-, -, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨k, T, rfl, hσf, -, -⟩⟩ := hβ.psi_cases
  · rcases hσ with h | h <;> simp [isDag] at h
  · rw [keyLtS_psiI_right]
    have hvb : B2S N v := Or.inr hv
    have hρ := hvb.chain_root
    rcases hvb.root with h0 | ⟨r, hr, -⟩
    · rw [h0]; exact cmpA_zero_left (by simp)
    · rw [hr] at hρ ⊢
      have h1 := hsib r hρ
      exact cmpA_lt_of N rfl rfl (by intro h; rw [h] at h1; simp at h1) h1
  · by_cases hfam : ∃ e', Chain (.psi (.dag k T) .nil e') v
    · obtain ⟨e', hc⟩ := hfam
      exact keyLtS_desc ((hc.b2s (Or.inr hv)).frag) (Or.inr rfl) (hsib e' hc) hc
    · have hk : KeyLtS N v (.dag k T) := hvσ.resolve_left (by simp)
      exact keyLtS_low (Or.inr hv) hσf.dag_base hσf.1 hk (fun e' hc ↦ hfam ⟨e', hc⟩) .refl

theorem lex_nil_left_iff {α : Type*} {r : α → α → Prop} {l : List α} :
    List.Lex r [] l ↔ l ≠ [] := by
  cases l with
  | nil => simp
  | cons a l => simp

theorem stepsS_ne_nil {x : Term} (hx : L2S N x) (h : rootS x ≠ x) : stepsS x ≠ [] := by
  rcases hx.cases with ⟨a, rfl, -⟩ | ⟨j, T, rfl, -⟩ | ⟨k, T, a, rfl, -⟩
  · simp at h
  · simp
  · simp

theorem L2S.rootS_ne {x : Term} (hx : L2S N x) (h : ¬ ∃ a, x = .psi .IN .nil a) : rootS x ≠ x := by
  rcases hx.cases with ⟨a, rfl, -⟩ | ⟨j, T, rfl, hf⟩ | ⟨k, T, a, rfl, hf⟩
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
    simp only [size, FTerm.size] at this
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

/-- ψ_{I_N}(a) < w in the key order. -/
theorem keyLtS_psiI_left {a w : Term} :
    KeyLtS N (.psi .IN .nil a) w ↔ cmpA (atomCmp N) (.psi .IN .nil a) (rootS w) = .lt ∨
      (Term.psi .IN .nil a = rootS w ∧ stepsS w ≠ []) := by
  unfold KeyLtS
  simp only [rootS_psiI, stepsS_psiI, lex_nil_left_iff]

/-- ψ_{I_N}(a) < ψ_S(b) iff ψ_{I_N}(a) < S, in the key order. -/
theorem keyLtS_psiI_psiD {a b : Term} {k : ℕ} {T : Term} :
    KeyLtS N (.psi .IN .nil a) (.psi (.dag k T) .nil b) ↔
      KeyLtS N (.psi .IN .nil a) (.dag k T) := by
  rw [keyLtS_psiI_left, keyLtS_psiI_left]
  simp

/-- ψ_S(b) < ψ_{I_N}(a) iff S < ψ_{I_N}(a), in the key order. -/
theorem keyLtS_psiD_psiI {a b : Term} {k : ℕ} {T : Term} :
    KeyLtS N (.psi (.dag k T) .nil b) (.psi .IN .nil a) ↔
      KeyLtS N (.dag k T) (.psi .IN .nil a) := by
  rw [keyLtS_psiI_right, keyLtS_psiI_right]
  simp

/-- T^{†j} < ψ_{I_N}(a) iff T < ψ_{I_N}(a), in the key order. -/
theorem keyLtS_dag_psiI {a : Term} {j : ℕ} {T : Term} :
    KeyLtS N (.dag j T) (.psi .IN .nil a) ↔ KeyLtS N T (.psi .IN .nil a) := by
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

theorem steps_lvl_psiD {k : ℕ} {T b : Term} (h : FragS N (.psi (.dag k T) .nil b)) :
    ∀ s ∈ stepsS (.psi (.dag k T) .nil b), 2 * k - 1 ≤ s.lvl := by
  have hσ := h.psiD_sub
  intro s hs
  simp only [stepsS_psiD, List.mem_append, List.mem_singleton] at hs
  rcases hs with hs | rfl
  · have := steps_lvl_base hσ s hs
    omega
  · simp only [Step.lvl]
    have := hσ.1
    omega

theorem Chain.psi_inv {u : Term} {k : ℕ} {T b : Term} (h : Chain u (.psi (.dag k T) .nil b))
    (hne : u ≠ .psi (.dag k T) .nil b) : Chain u T := by
  cases h with
  | refl => exact absurd rfl hne
  | psi h => exact h

theorem Chain.dag_inv {u : Term} {j : ℕ} {T : Term} (h : Chain u (.dag j T))
    (hne : u ≠ .dag j T) : Chain u T := by
  cases h with
  | refl => exact absurd rfl hne
  | dag h => exact h

theorem Chain.size_lt {u x : Term} (h : Chain u x) (hne : u ≠ x) : u.size < x.size :=
  lt_of_le_of_ne h.size_le (fun hs ↦ hne (h.eq_of_size (by omega)))

end Lev

end Term

end PiNColl
