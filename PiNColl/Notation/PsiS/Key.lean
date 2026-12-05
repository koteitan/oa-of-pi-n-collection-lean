import PiNColl.Notation.PsiS.Frag

/-!
# The fragment with ψ_S for †-terms S: paths on the level of I_N

Every atom x on the level of I_N has a root, 0 or ψ_{I_N}(r), and a list of steps
(`Term.rootS`, `Term.stepsS`):

* T^{†j} has the root of T and the steps of T followed by `D j`;
* x = ψ_{T^{†k}}(a) has the root of T and the steps of T followed by `P (k - 1) x`.

The key order (`Term.KeyLtS`) compares the roots, and for equal roots the steps
lexicographically (`Term.StepLt`), with a proper initial segment below the longer list.
-/

namespace PiNColl

namespace Term

section Key

variable {N : ℕ}

/-- The root of an atom on the level of I_N: 0 or ψ_{I_N}(r). -/
def rootS : Term → Term
  | .dag _ y => rootS y
  | .psi (.dag _ y) _ _ => rootS y
  | x => x

/-- The steps of an atom on the level of I_N. -/
def stepsS : Term → List Step
  | .dag j y => stepsS y ++ [.D j]
  | x@(.psi (.dag k y) _ _) => stepsS y ++ [.P (k - 1) x]
  | _ => []

/-- The level of an atom of the fragment: ψ_Ω(a) < Ω < {ψ_{I_N}(a), S^{†j}, ψ_S(a)} < I_N. -/
def lvS : Term → ℕ
  | .Omega => 1
  | .IN => 3
  | .psi .IN _ _ => 2
  | .psi (.dag _ _) _ _ => 2
  | .dag _ _ => 2
  | _ => 0

/-- An atom of the fragment. -/
def AtomS (N : ℕ) (x : Term) : Prop := x.isAtom = true ∧ FragS N x

/-- An atom of the fragment on the level of I_N. -/
def L2S (N : ℕ) (x : Term) : Prop := AtomS N x ∧ lvS x = 2

/-- 0 or an atom on the level of I_N: the possible bases T of T^{†j}. -/
def B2S (N : ℕ) (x : Term) : Prop := x = .zero ∨ L2S N x

/-- The possible roots: 0 and ψ_{I_N}(r). -/
def RootS (N : ℕ) (u : Term) : Prop :=
  u = .zero ∨ ∃ r, u = .psi .IN .nil r ∧ FragS N (.psi .IN .nil r)

/-- The key order on the level of I_N. -/
def KeyLtS (N : ℕ) (x y : Term) : Prop :=
  cmpA (atomCmp N) (rootS x) (rootS y) = .lt ∨
    (rootS x = rootS y ∧ List.Lex (StepLt N) (stepsS x) (stepsS y))

@[simp] theorem rootS_dag (j : ℕ) (y : Term) : rootS (.dag j y) = rootS y := rfl

@[simp] theorem rootS_psiD (k : ℕ) (y : Term) (f : FTerm) (a : Term) :
    rootS (.psi (.dag k y) f a) = rootS y := rfl

@[simp] theorem rootS_psiI (f : FTerm) (a : Term) :
    rootS (.psi .IN f a) = .psi .IN f a := rfl

@[simp] theorem rootS_zero : rootS .zero = .zero := rfl

@[simp] theorem stepsS_dag (j : ℕ) (y : Term) : stepsS (.dag j y) = stepsS y ++ [.D j] := rfl

@[simp] theorem stepsS_psiD (k : ℕ) (y : Term) (f : FTerm) (a : Term) :
    stepsS (.psi (.dag k y) f a) = stepsS y ++ [.P (k - 1) (.psi (.dag k y) f a)] := rfl

@[simp] theorem stepsS_psiI (f : FTerm) (a : Term) : stepsS (.psi .IN f a) = [] := rfl

@[simp] theorem stepsS_zero : stepsS .zero = [] := rfl

@[simp] theorem lvS_psiI (f : FTerm) (a : Term) : lvS (.psi .IN f a) = 2 := rfl

@[simp] theorem lvS_psiD (k : ℕ) (y : Term) (f : FTerm) (a : Term) :
    lvS (.psi (.dag k y) f a) = 2 := rfl

@[simp] theorem lvS_dag (j : ℕ) (y : Term) : lvS (.dag j y) = 2 := rfl

/-- The three kinds of atoms on the level of I_N. -/
theorem L2S.cases {x : Term} (h : L2S N x) :
    (∃ a, x = .psi .IN .nil a ∧ FragS N (.psi .IN .nil a)) ∨
      (∃ j T, x = .dag j T ∧ FragS N (.dag j T)) ∨
      ∃ k T a, x = .psi (.dag k T) .nil a ∧ FragS N (.psi (.dag k T) .nil a) := by
  obtain ⟨⟨hx, hf⟩, h2⟩ := h
  rcases hf.atom_cases hx with rfl | rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨j, T, rfl⟩ | ⟨k, T, a, rfl⟩
  · simp [lvS] at h2
  · simp [lvS] at h2
  · simp [lvS] at h2
  · exact Or.inl ⟨a, rfl, hf⟩
  · exact Or.inr (Or.inl ⟨j, T, rfl, hf⟩)
  · exact Or.inr (Or.inr ⟨k, T, a, rfl, hf⟩)

theorem L2S.psiI {a : Term} (h : FragS N (.psi .IN .nil a)) : L2S N (.psi .IN .nil a) :=
  ⟨⟨rfl, h⟩, rfl⟩

theorem L2S.dag {j : ℕ} {T : Term} (h : FragS N (.dag j T)) : L2S N (.dag j T) :=
  ⟨⟨rfl, h⟩, rfl⟩

theorem L2S.psiD {k : ℕ} {T a : Term} (h : FragS N (.psi (.dag k T) .nil a)) :
    L2S N (.psi (.dag k T) .nil a) :=
  ⟨⟨rfl, h⟩, rfl⟩

/-- The base T of a †-term T^{†j} of the fragment is 0 or on the level of I_N. -/
theorem FragS.dag_base {j : ℕ} {T : Term} (h : FragS N (.dag j T)) : B2S N T := by
  obtain ⟨hj, hjT, hT⟩ := h
  match T, hT, hjT with
  | .zero, _, _ => exact Or.inl rfl
  | .psi σ f a, hT, hjT =>
    obtain ⟨rfl, -, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨k, T', rfl, -⟩⟩ := hT.psi_cases
    · simp [dlS] at hjT; omega
    · exact Or.inr (L2S.psiI hT)
    · exact Or.inr (L2S.psiD hT)
  | .dag i T', hT, _ => exact Or.inr (L2S.dag hT)
  | .Omega, _, hjT => simp [dlS] at hjT; omega
  | .IN, _, hjT => simp [dlS] at hjT; omega
  | .add _ _, _, hjT => simp [dlS] at hjT; omega
  | .phi _ _, _, hjT => simp [dlS] at hjT; omega

/-- The subscript T^{†k} of ψ_{T^{†k}}(a) in the fragment is in the fragment. -/
theorem FragS.psiD_sub {k : ℕ} {T a : Term} (h : FragS N (.psi (.dag k T) .nil a)) :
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

theorem size_rootS_le (x : Term) : (rootS x).size ≤ x.size := by
  fun_induction rootS x <;> simp_all [size] <;> omega

/-- The root of 0 or an atom on the level of I_N is 0 or ψ_{I_N}(r). -/
theorem B2S.root {x : Term} (h : B2S N x) : RootS N (rootS x) := by
  rcases h with rfl | h
  · exact Or.inl rfl
  rcases h.cases with ⟨a, rfl, ha⟩ | ⟨j, T, rfl, hf⟩ | ⟨k, T, a, rfl, hf⟩
  · exact Or.inr ⟨a, rfl, ha⟩
  · rw [rootS_dag]
    exact B2S.root hf.dag_base
  · rw [rootS_psiD]
    exact B2S.root hf.psiD_sub.dag_base
termination_by x.size
decreasing_by all_goals (subst_vars; simp only [size, FTerm.size]; omega)

/-- Every step of x is on a level at least 2·dl(x). -/
theorem B2S.steps_lvl {x : Term} (h : B2S N x) : ∀ s ∈ stepsS x, 2 * dlS N x ≤ s.lvl := by
  rcases h with rfl | h
  · simp
  rcases h.cases with ⟨a, rfl, -⟩ | ⟨j, T, rfl, hf⟩ | ⟨k, T, a, rfl, hf⟩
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
decreasing_by all_goals (subst_vars; simp only [size, FTerm.size]; omega)

/-- 0 and the atoms on the level of I_N are determined by their roots and steps. -/
theorem B2S.eq_of_key {x y : Term} (hx : B2S N x) (hy : B2S N y) (hr : rootS x = rootS y)
    (hs : stepsS x = stepsS y) : x = y := by
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · rfl
  · rcases hy.cases with ⟨a, rfl, -⟩ | ⟨j, T, rfl, -⟩ | ⟨k, T, a, rfl, -⟩
    · simp at hr
    · simp at hs
    · simp at hs
  · rcases hx.cases with ⟨a, rfl, -⟩ | ⟨j, T, rfl, -⟩ | ⟨k, T, a, rfl, -⟩
    · simp at hr
    · simp at hs
    · simp at hs
  rcases hx.cases with ⟨a, rfl, -⟩ | ⟨j, T, rfl, hfx⟩ | ⟨k, T, a, rfl, -⟩ <;>
    rcases hy.cases with ⟨b, rfl, -⟩ | ⟨j', U, rfl, hfy⟩ | ⟨k', U, b, rfl, -⟩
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

/-! ### Lexicographic order: prefixes -/

section LexPrefix

variable {α : Type*} {r : α → α → Prop}

/-- A proper initial segment is below the longer list. -/
theorem lex_prefix : ∀ (l : List α) (s : α) (t : List α), List.Lex r l (l ++ s :: t)
  | [], _, _ => List.Lex.nil
  | _ :: l, s, t => List.Lex.cons (lex_prefix l s t)

/-- A common initial segment does not matter, for r irreflexive on it. -/
theorem lex_append_left_iff : ∀ {l p q : List α}, (∀ a ∈ l, ¬ r a a) →
    (List.Lex r (l ++ p) (l ++ q) ↔ List.Lex r p q)
  | [], _, _, _ => Iff.rfl
  | a :: l, p, q, h => by
    simp only [List.cons_append, List.cons_lex_cons_iff, true_and]
    rw [lex_append_left_iff (fun b hb ↦ h b (by simp [hb]))]
    exact ⟨fun h' ↦ h'.resolve_left (h a (by simp)), Or.inr⟩

/-- List.Lex r is irreflexive for r irreflexive. -/
theorem lex_irrefl : ∀ {l : List α}, (∀ a ∈ l, ¬ r a a) → ¬ List.Lex r l l
  | [], _, h => by cases h
  | a :: l, H, h => by
    rw [List.cons_lex_cons_iff] at h
    rcases h with h | ⟨-, h⟩
    · exact H a (by simp) h
    · exact lex_irrefl (fun b hb ↦ H b (by simp [hb])) h

end LexPrefix

/-! ### The key order -/

theorem cmpA_root_self (u : Term) : cmpA (atomCmp N) u u = .eq :=
  cmpA_self _ _ (fun A _ ↦ atomCmp_self N A)

theorem KeyLtS.irrefl (x : Term) : ¬ KeyLtS N x x := by
  rintro (h | ⟨-, h⟩)
  · rw [cmpA_root_self] at h
    cases h
  · exact lex_irrefl (fun s _ ↦ StepLt.irrefl N s) h

/-- x is below the atoms whose keys extend the key of x. -/
theorem keyLtS_prefix {x y : Term} {s : Step} {t : List Step} (hr : rootS y = rootS x)
    (hs : stepsS y = stepsS x ++ s :: t) : KeyLtS N x y :=
  Or.inr ⟨hr.symm, by rw [hs]; exact lex_prefix _ _ _⟩

/-- Appending a step s to the key of x keeps the comparison with v if s is below every step
of v. -/
theorem keyLtS_append_low {x x' v : Term} {s : Step} (hr : rootS x' = rootS x)
    (hs : stepsS x' = stepsS x ++ [s]) (hv : ∀ t ∈ stepsS v, StepLt N s t) :
    KeyLtS N x' v ↔ KeyLtS N x v := by
  unfold KeyLtS
  rw [hr, hs, ← lex_append_low hv]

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

end Term

end PiNColl
