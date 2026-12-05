import PiNColl.Notation.PsiF.Frag

/-!
# The fragment with ψ_S^f for †-terms S: paths on the level of I_N

The atoms of the fragment, and the facts on their roots and steps (`Term.rootS`,
`Term.stepsS`, `Term.KeyLtS` of `PiNColl.Notation.PsiS.Key`) that depend on the fragment.
-/

namespace PiNColl

namespace Term

namespace F4

section Key

variable {N : ℕ}

/-- An atom of the fragment. -/
def AtomS (N : ℕ) (x : Term) : Prop := x.isAtom = true ∧ FragS N x

/-- An atom of the fragment on the level of I_N. -/
def L2S (N : ℕ) (x : Term) : Prop := AtomS N x ∧ lvS x = 2

/-- 0 or an atom on the level of I_N: the possible bases T of T^{†j}. -/
def B2S (N : ℕ) (x : Term) : Prop := x = .zero ∨ L2S N x

/-- The possible roots: 0 and ψ_{I_N}(r). -/
def RootS (N : ℕ) (u : Term) : Prop :=
  u = .zero ∨ ∃ r, u = .psi .IN .nil r ∧ FragS N (.psi .IN .nil r)

/-- The three kinds of atoms on the level of I_N. -/
theorem L2S.cases {x : Term} (h : L2S N x) :
    (∃ a, x = .psi .IN .nil a ∧ FragS N (.psi .IN .nil a)) ∨
      (∃ j T, x = .dag j T ∧ FragS N (.dag j T)) ∨
      ∃ k T f a, x = .psi (.dag k T) f a ∧ FragS N (.psi (.dag k T) f a) := by
  obtain ⟨⟨hx, hf⟩, h2⟩ := h
  rcases hf.atom_cases hx with rfl | rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨j, T, rfl⟩ | ⟨k, T, f, a, rfl⟩
  · simp [lvS] at h2
  · simp [lvS] at h2
  · simp [lvS] at h2
  · exact Or.inl ⟨a, rfl, hf⟩
  · exact Or.inr (Or.inl ⟨j, T, rfl, hf⟩)
  · exact Or.inr (Or.inr ⟨k, T, f, a, rfl, hf⟩)

theorem L2S.psiI {a : Term} (h : FragS N (.psi .IN .nil a)) : L2S N (.psi .IN .nil a) :=
  ⟨⟨rfl, h⟩, rfl⟩

theorem L2S.dag {j : ℕ} {T : Term} (h : FragS N (.dag j T)) : L2S N (.dag j T) :=
  ⟨⟨rfl, h⟩, rfl⟩

theorem L2S.psiD {k : ℕ} {T : Term} {f : FTerm} {a : Term} (h : FragS N (.psi (.dag k T) f a)) :
    L2S N (.psi (.dag k T) f a) :=
  ⟨⟨rfl, h⟩, rfl⟩

/-- The base T of a †-term T^{†j} of the fragment is 0 or on the level of I_N. -/
theorem FragS.dag_base {j : ℕ} {T : Term} (h : FragS N (.dag j T)) : B2S N T := by
  obtain ⟨hj, hjT, hT⟩ := h
  match T, hT, hjT with
  | .zero, _, _ => exact Or.inl rfl
  | .psi σ f a, hT, hjT =>
    obtain ⟨-, -, ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨k, T', rfl, -⟩⟩ := hT.psi_cases
    · simp [dlS] at hjT; omega
    · exact Or.inr (L2S.psiI hT)
    · exact Or.inr (L2S.psiD hT)
  | .dag i T', hT, _ => exact Or.inr (L2S.dag hT)
  | .Omega, _, hjT => simp [dlS] at hjT; omega
  | .IN, _, hjT => simp [dlS] at hjT; omega
  | .add _ _, _, hjT => simp [dlS] at hjT; omega
  | .phi _ _, _, hjT => simp [dlS] at hjT; omega

/-- The subscript T^{†k} of ψ_{T^{†k}}(a) in the fragment is in the fragment. -/
theorem FragS.psiD_sub {k : ℕ} {T : Term} {f : FTerm} {a : Term}
    (h : FragS N (.psi (.dag k T) f a)) :
    FragS N (.dag k T) := by
  obtain ⟨-, -, ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨k', T', h1, hσ, -⟩⟩ := h.psi_cases
  · cases h1
  · cases h1
  · cases h1
    exact hσ

theorem B2S.frag {x : Term} (h : B2S N x) : FragS N x := by
  rcases h with rfl | h
  · trivial
  · exact h.1.2

/-- The root of 0 or an atom on the level of I_N is 0 or ψ_{I_N}(r). -/
theorem B2S.root {x : Term} (h : B2S N x) : RootS N (rootS x) := by
  rcases h with rfl | h
  · exact Or.inl rfl
  rcases h.cases with ⟨a, rfl, ha⟩ | ⟨j, T, rfl, hf⟩ | ⟨k, T, f, a, rfl, hf⟩
  · exact Or.inr ⟨a, rfl, ha⟩
  · rw [rootS_dag]
    exact B2S.root hf.dag_base
  · rw [rootS_psiD]
    exact B2S.root hf.psiD_sub.dag_base
termination_by x.size
decreasing_by all_goals (subst_vars; simp only [size]; omega)

/-- Every step of x is on a level at least 2·dl(x). -/
theorem B2S.steps_lvl {x : Term} (h : B2S N x) : ∀ s ∈ stepsS x, 2 * dlS N x ≤ s.lvl := by
  rcases h with rfl | h
  · simp
  rcases h.cases with ⟨a, rfl, -⟩ | ⟨j, T, rfl, hf⟩ | ⟨k, T, f, a, rfl, hf⟩
  · simp
  · have ih := B2S.steps_lvl hf.dag_base
    intro s hs
    simp only [stepsS_dag, List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | rfl
    · have := ih s hs
      have := hf.2.1
      simp only [dlS]
      omega
    · simp [dlS, Step.lvl]
  · have hσ := hf.psiD_sub
    have ih := B2S.steps_lvl hσ.dag_base
    intro s hs
    simp only [stepsS_psiD, List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | rfl
    · have := ih s hs
      have := hσ.2.1
      simp only [dlS]
      omega
    · simp only [dlS, Step.lvl]
      omega
termination_by x.size
decreasing_by all_goals (subst_vars; simp only [size]; omega)

/-- 0 and the atoms on the level of I_N are determined by their roots and steps. -/
theorem B2S.eq_of_key {x y : Term} (hx : B2S N x) (hy : B2S N y) (hr : rootS x = rootS y)
    (hs : stepsS x = stepsS y) : x = y := by
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · rfl
  · rcases hy.cases with ⟨a, rfl, -⟩ | ⟨j, T, rfl, -⟩ | ⟨k, T, f, a, rfl, -⟩
    · simp at hr
    · simp at hs
    · simp at hs
  · rcases hx.cases with ⟨a, rfl, -⟩ | ⟨j, T, rfl, -⟩ | ⟨k, T, f, a, rfl, -⟩
    · simp at hr
    · simp at hs
    · simp at hs
  rcases hx.cases with ⟨a, rfl, -⟩ | ⟨j, T, rfl, hfx⟩ | ⟨k, T, f, a, rfl, -⟩ <;>
    rcases hy.cases with ⟨b, rfl, -⟩ | ⟨j', U, rfl, hfy⟩ | ⟨k', U, g, b, rfl, -⟩
  · simpa using hr
  · simp at hs
  · simp at hs
  · simp at hs
  · simp only [stepsS_dag] at hs
    obtain ⟨h1, h2⟩ := List.append_inj' hs rfl
    simp only [List.cons.injEq, Step.D.injEq, and_true] at h2
    subst h2
    rw [B2S.eq_of_key hfx.dag_base hfy.dag_base hr h1]
  · simp only [stepsS_dag, stepsS_psiD] at hs
    have := (List.append_inj' hs rfl).2
    simp at this
  · simp at hs
  · simp only [stepsS_dag, stepsS_psiD] at hs
    have := (List.append_inj' hs rfl).2
    simp at this
  · simp only [stepsS_psiD] at hs
    have := (List.append_inj' hs rfl).2
    simp only [List.cons.injEq, Step.P.injEq, and_true] at this
    exact this.2
termination_by x.size
decreasing_by all_goals (subst_vars; simp only [size]; omega)

/-- u < S' iff u ≤ S, for the key of S' the key of S followed by a step s, if no step of u is
below s. -/
theorem keyLtS_append_high {u S S' : Term} {s : Step} (hu : B2S N u) (hS : B2S N S)
    (hr : rootS S' = rootS S) (hs : stepsS S' = stepsS S ++ [s])
    (hlow : ∀ t ∈ stepsS u, ¬ StepLt N t s) :
    (u = S ∨ KeyLtS N u S) ↔ KeyLtS N u S' := by
  unfold KeyLtS
  rw [hr, hs, ← lex_append_high hlow]
  constructor
  · rintro (rfl | h | ⟨h1, h2⟩)
    · exact Or.inr ⟨rfl, Or.inl rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨h1, Or.inr h2⟩
  · rintro (h | ⟨h1, h2 | h2⟩)
    · exact Or.inr (Or.inl h)
    · exact Or.inl (B2S.eq_of_key hu hS h1 h2)
    · exact Or.inr (Or.inr ⟨h1, h2⟩)

end Key

end F4

end Term

end PiNColl
