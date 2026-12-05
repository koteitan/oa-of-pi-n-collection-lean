import PiNColl.Notation.LinearDag

/-!
# The fragment with ψ_S for †-terms S: terms and the order on atoms

The fragment of this directory adds to the fragment of `PiNColl.Notation.LinearDag` the terms
ψ_S(a) for a †-term S = T^{†k} (Definition 3.31.5 with f = ∅). This file defines the fragment
(`Term.FragS`), the steps of the paths on the level of I_N (`Term.Step`) and the order of
Definition 3.35 on pairs of atoms of the fragment.
-/

namespace PiNColl

namespace Term

/-! ### Lexicographic order with a positional hypothesis -/

section LexPos

variable {α : Type*} {r : α → α → Prop}

/-- `List.Lex r` is transitive if r is transitive on the elements at the same position after a
common prefix. -/
theorem lex_trans_pos : ∀ {p q s : List α},
    (∀ pre a b c p' q' s', p = pre ++ a :: p' → q = pre ++ b :: q' → s = pre ++ c :: s' →
      r a b → r b c → r a c) →
    List.Lex r p q → List.Lex r q s → List.Lex r p s
  | [], _, [], _, h1, h2 => by cases h2
  | [], _, _ :: _, _, _, _ => List.Lex.nil
  | _ :: _, [], _, _, h1, _ => by cases h1
  | _ :: _, _ :: _, [], _, _, h2 => by cases h2
  | a :: p, b :: q, c :: s, H, h1, h2 => by
    rw [List.cons_lex_cons_iff] at h1 h2 ⊢
    rcases h1 with h1 | ⟨rfl, h1⟩ <;> rcases h2 with h2 | ⟨rfl, h2⟩
    · exact Or.inl (H [] a b c p q s rfl rfl rfl h1 h2)
    · exact Or.inl h1
    · exact Or.inl h2
    · refine Or.inr ⟨rfl, lex_trans_pos (fun pre a' b' c' p' q' s' e1 e2 e3 ↦ ?_) h1 h2⟩
      exact H (a :: pre) a' b' c' p' q' s' (by simp [e1]) (by simp [e2]) (by simp [e3])

/-- `List.Lex r` is trichotomous if r is on the elements at the same position after a common
prefix. -/
theorem lex_tri_pos : ∀ {p q : List α},
    (∀ pre a b p' q', p = pre ++ a :: p' → q = pre ++ b :: q' → a ≠ b → r a b ∨ r b a) →
    p ≠ q → List.Lex r p q ∨ List.Lex r q p
  | [], [], _, h => absurd rfl h
  | [], _ :: _, _, _ => Or.inl List.Lex.nil
  | _ :: _, [], _, _ => Or.inr List.Lex.nil
  | a :: p, b :: q, H, h => by
    simp only [List.cons_lex_cons_iff]
    by_cases hab : a = b
    · subst hab
      have hpq : p ≠ q := fun e ↦ h (by rw [e])
      rcases lex_tri_pos (fun pre a' b' p' q' e1 e2 ↦ H (a :: pre) a' b' p' q'
          (by simp [e1]) (by simp [e2])) hpq with h' | h'
      · exact Or.inl (Or.inr ⟨rfl, h'⟩)
      · exact Or.inr (Or.inr ⟨rfl, h'⟩)
    · rcases H [] a b p q rfl rfl hab with h' | h'
      · exact Or.inl (Or.inl h')
      · exact Or.inr (Or.inl h')

/-- `List.Lex r` is asymmetric if r is on the elements at the same position after a common
prefix. -/
theorem lex_asymm_pos : ∀ {p q : List α},
    (∀ pre a b p' q', p = pre ++ a :: p' → q = pre ++ b :: q' → r a b → ¬ r b a) →
    (∀ pre a p' q', p = pre ++ a :: p' → q = pre ++ a :: q' → ¬ r a a) →
    List.Lex r p q → ¬ List.Lex r q p
  | [], _, _, _, _, h2 => by cases h2
  | _ :: _, [], _, _, h1, _ => by cases h1
  | a :: p, b :: q, H, Hi, h1, h2 => by
    rw [List.cons_lex_cons_iff] at h1 h2
    rcases h1 with h1 | ⟨e, h1⟩
    · rcases h2 with h2 | ⟨e', -⟩
      · exact H [] a b p q rfl rfl h1 h2
      · subst e'
        exact Hi [] b p q rfl rfl h1
    · subst e
      rcases h2 with h2 | ⟨-, h2⟩
      · exact Hi [] a p q rfl rfl h2
      · exact lex_asymm_pos (fun pre a' b' p' q' e1 e2 ↦ H (a :: pre) a' b' p' q'
          (by simp [e1]) (by simp [e2])) (fun pre a' p' q' e1 e2 ↦ Hi (a :: pre) a' p' q'
          (by simp [e1]) (by simp [e2])) h1 h2

/-- Appending a step below all of q keeps p < q. -/
theorem lex_append_low {s : α} : ∀ {p q : List α}, (∀ b ∈ q, r s b) →
    (List.Lex r p q ↔ List.Lex r (p ++ [s]) q)
  | [], [], _ => by simp
  | [], b :: q, h => by
    simp only [List.nil_append, List.cons_lex_cons_iff, List.Lex.nil, true_iff]
    exact Or.inl (h b (by simp))
  | _ :: _, [], _ => by simp
  | a :: p, b :: q, h => by
    have ih := lex_append_low (p := p) (q := q) (fun x hx ↦ h x (by simp [hx]))
    simp only [List.cons_append, List.cons_lex_cons_iff, ih]

/-- p ≤ q iff p < q ++ [s], if no element of p is below s. -/
theorem lex_append_high {s : α} : ∀ {p q : List α}, (∀ a ∈ p, ¬ r a s) →
    (p = q ∨ List.Lex r p q ↔ List.Lex r p (q ++ [s]))
  | [], [], _ => by simp
  | [], _ :: _, _ => by simp
  | a :: p, [], h => by
    simp only [List.nil_append, List.cons_lex_cons_iff, List.not_lex_nil, and_false, or_false,
      reduceCtorEq, false_iff]
    exact h a (by simp)
  | a :: p, b :: q, h => by
    have ih := lex_append_high (p := p) (q := q) (fun x hx ↦ h x (by simp [hx]))
    simp only [List.cons_append, List.cons_lex_cons_iff, List.cons.injEq, ← ih]
    tauto

end LexPos

/-! ### Steps -/

/-- A step of a path on the level of I_N: x^{†j} (`D j`), or the ψ-term
x' = ψ_{y^{†(k+1)}}(a) itself (`P k x'`). -/
inductive Step
  | D (j : ℕ)
  | P (k : ℕ) (x : Term)
  deriving DecidableEq

namespace Step

/-- The level of a step: 2j for x^{†j}, and 2k + 1 for ψ_{y^{†(k+1)}}(a), which lies between
y^{†k} and y^{†(k+1)}. -/
def lvl : Step → ℕ
  | D j => 2 * j
  | P k _ => 2 * k + 1

end Step

/-- The order of steps: by level, and two ψ-terms of the same level by `ltAtom`. -/
def StepLt (N : ℕ) (s t : Step) : Prop :=
  s.lvl < t.lvl ∨ ∃ k x y, s = .P k x ∧ t = .P k y ∧ ltAtom N x y = true

theorem StepLt.irrefl (N : ℕ) (s : Step) : ¬ StepLt N s s := by
  rintro (h | ⟨k, x, y, rfl, h1, h2⟩)
  · omega
  · cases h1
    simp at h2

theorem StepLt.lvl_le {N : ℕ} {s t : Step} (h : StepLt N s t) : s.lvl ≤ t.lvl := by
  rcases h with h | ⟨k, x, y, rfl, rfl, -⟩
  · omega
  · rfl

theorem StepLt.of_lvl {N : ℕ} {s t : Step} (h : s.lvl < t.lvl) : StepLt N s t := Or.inl h

/-- Transitivity of steps, given transitivity of `ltAtom` on ψ-terms of the same level. -/
theorem StepLt.trans {N : ℕ} {s t u : Step}
    (H : ∀ k x y z, s = .P k x → t = .P k y → u = .P k z → ltAtom N x y = true →
      ltAtom N y z = true → ltAtom N x z = true)
    (h1 : StepLt N s t) (h2 : StepLt N t u) : StepLt N s u := by
  rcases h1 with h1 | ⟨k, x, y, rfl, rfl, h1⟩
  · exact Or.inl (lt_of_lt_of_le h1 h2.lvl_le)
  · rcases h2 with h2 | ⟨k', y', z, e, rfl, h2⟩
    · exact Or.inl h2
    · cases e
      exact Or.inr ⟨k, x, z, rfl, rfl, H k x y z rfl rfl rfl h1 h2⟩

/-- Trichotomy of steps, given trichotomy of `ltAtom` on ψ-terms of the same level. -/
theorem StepLt.tri {N : ℕ} {s t : Step}
    (H : ∀ k x y, s = .P k x → t = .P k y → x ≠ y → ltAtom N x y = true ∨ ltAtom N y x = true)
    (h : s ≠ t) : StepLt N s t ∨ StepLt N t s := by
  rcases Nat.lt_trichotomy s.lvl t.lvl with hl | hl | hl
  · exact Or.inl (Or.inl hl)
  · cases s with
    | D j =>
      cases t with
      | D j' =>
        simp only [Step.lvl] at hl
        exact absurd (by rw [show j = j' by omega]) h
      | P k y => simp only [Step.lvl] at hl; omega
    | P k x =>
      cases t with
      | D j' => simp only [Step.lvl] at hl; omega
      | P k' y =>
        simp only [Step.lvl] at hl
        obtain rfl : k = k' := by omega
        have hxy : x ≠ y := fun e ↦ h (by rw [e])
        rcases H k x y rfl rfl hxy with h' | h'
        · exact Or.inl (Or.inr ⟨k, x, y, rfl, rfl, h'⟩)
        · exact Or.inr (Or.inr ⟨k, y, x, rfl, rfl, h'⟩)
  · exact Or.inr (Or.inl hl)

/-- Asymmetry of steps, given asymmetry of `ltAtom` on ψ-terms of the same level. -/
theorem StepLt.asymm {N : ℕ} {s t : Step}
    (H : ∀ k x y, s = .P k x → t = .P k y → ltAtom N x y = true → ltAtom N y x = false)
    (h : StepLt N s t) : ¬ StepLt N t s := by
  rcases h with h | ⟨k, x, y, rfl, rfl, h⟩
  · intro h'
    have := h'.lvl_le
    omega
  · rintro (h' | ⟨k', y', x', e1, e2, h'⟩)
    · exact lt_irrefl _ h'
    · cases e1
      cases e2
      rw [H k x y rfl rfl h] at h'
      cases h'


/-! ### The fragment -/

section Frag

variable (N : ℕ)

/-- The largest j with S^{†j} in the fragment: N for S = 0 and S = ψ_{I_N}(a), i for
S = T^{†i}, and k - 1 for S = ψ_{T^{†k}}(a) (Definition 3.31.8). -/
def dlS : Term → ℕ
  | .zero => N
  | .psi .IN _ _ => N
  | .psi (.dag k _) _ _ => k - 1
  | .dag i _ => i
  | _ => 0

/-- The condition of Definition 3.31.5 on the base: S = ψ_{I_N}(b)^{†⃗i} gives b < a. -/
def BaseOK (S a : Term) : Prop :=
  ∀ b, dagBase S = .psi .IN .nil b → cmpA (atomCmp N) b a = .lt

/-- x is in the fragment of OT(I_N) built from 0, Ω, I_N, +, φ, ψ_Ω, ψ_{I_N}, † and ψ_S for
†-terms S, with the conditions of Definition 3.31 on them. -/
def FragS : Term → Prop
  | .zero => True
  | .Omega => True
  | .IN => True
  | .add a b => (Term.add a b).NFc (cmpA (atomCmp N)) ∧ FragS a ∧ FragS b
  | .phi a b => (Term.phi a b).NFc (cmpA (atomCmp N)) ∧ FragS a ∧ FragS b
  | .psi σ f a => f = .nil ∧ FragS a ∧
      (((σ = .Omega ∨ σ = .IN) ∧ kLt (atomCmp N) (.psi σ .nil a) [a] a = true) ∨
        (σ.isDag = true ∧ FragS σ ∧ kLt (atomCmp N) σ [σ, a] a = true ∧ BaseOK N σ a))
  | .dag j a => 0 < j ∧ j ≤ dlS N a ∧ FragS a
  | _ => False

variable {N}

theorem FragS.nfc {x : Term} (h : FragS N x) : x.NFc (cmpA (atomCmp N)) := by
  match x, h with
  | .zero, _ => trivial
  | .Omega, _ => trivial
  | .IN, _ => trivial
  | .add _ _, h => exact h.1
  | .phi _ _, h => exact h.1
  | .psi _ _ _, _ => trivial
  | .dag _ _, _ => trivial

/-- No term of the fragment contains a collapse. -/
theorem FragS.marker_eq : ∀ {x : Term}, FragS N x → marker x = none
  | .zero, _ => by simp [marker]
  | .Omega, _ => by simp [marker]
  | .IN, _ => by simp [marker]
  | .add _ _, _ => by simp [marker]
  | .phi _ _, _ => by simp [marker]
  | .psi σ _ _, h => by
    rcases h.2.2 with ⟨rfl | rfl, -⟩ | ⟨-, hσ, -⟩
    · simp [marker]
    · simp [marker]
    · simp only [marker]
      exact FragS.marker_eq hσ
  | .dag _ _, h => by
    simp only [marker]
    exact FragS.marker_eq h.2.2

/-- A ψ-term of the fragment is ψ_Ω(a), ψ_{I_N}(a) or ψ_{T^{†k}}(a). -/
theorem FragS.psi_cases {σ : Term} {f : FTerm} {a : Term} (h : FragS N (.psi σ f a)) :
    f = .nil ∧ FragS N a ∧
      ((σ = .Omega ∧ kLt (atomCmp N) (.psi σ .nil a) [a] a = true) ∨
        (σ = .IN ∧ kLt (atomCmp N) (.psi σ .nil a) [a] a = true) ∨
        (∃ k T, σ = .dag k T ∧ FragS N (.dag k T) ∧
          kLt (atomCmp N) σ [σ, a] a = true ∧ BaseOK N σ a)) := by
  obtain ⟨rfl, ha, ⟨rfl | rfl, hK⟩ | ⟨hd, hσ, hK, hB⟩⟩ := h
  · exact ⟨rfl, ha, Or.inl ⟨rfl, hK⟩⟩
  · exact ⟨rfl, ha, Or.inr (Or.inl ⟨rfl, hK⟩)⟩
  · cases σ with
    | dag k T => exact ⟨rfl, ha, Or.inr (Or.inr ⟨k, T, rfl, hσ, hK, hB⟩)⟩
    | _ => simp [isDag] at hd

/-- An atom of the fragment. -/
theorem FragS.atom_cases {x : Term} (h : FragS N x) (hx : x.isAtom) :
    x = .Omega ∨ x = .IN ∨ (∃ a, x = .psi .Omega .nil a) ∨ (∃ a, x = .psi .IN .nil a) ∨
      (∃ j T, x = .dag j T) ∨ ∃ k T a, x = .psi (.dag k T) .nil a := by
  match x, h, hx with
  | .Omega, _, _ => exact Or.inl rfl
  | .IN, _, _ => exact Or.inr (Or.inl rfl)
  | .psi _ _ _, h, _ =>
    obtain ⟨rfl, -, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨k, T, rfl, -⟩⟩ := h.psi_cases
    · exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, T, _, rfl⟩))))
  | .dag j T, _, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, T, rfl⟩))))

end Frag

/-! ### The order on pairs of atoms of the fragment -/

section Eval

variable (N : ℕ)

theorem decomp_psiD {k : ℕ} {T : Term} (hT : marker T = none) (b : Term) :
    decomp (.psi (.dag k T) .nil b) =
      some (.dag k T, .psi (.dag k T) .nil b, .dag k T, true) := by
  have h : marker (Term.psi (.dag k T) .nil b) = none := by simpa [marker] using hT
  simp [decomp, outerMarker_of_marker h, chainEnd, isPsi]

theorem ltAtom_Omega_psiD (k : ℕ) (T b : Term) :
    ltAtom N .Omega (.psi (.dag k T) .nil b) = true := by
  rw [ltAtom_eq]
  simp [ltCases, case1]

theorem ltAtom_psiD_Omega {k : ℕ} {T : Term} (hT : marker T = none) (b : Term) :
    ltAtom N (.psi (.dag k T) .nil b) .Omega = false := by
  have h1 : cmpA (atomCmp N) (.dag k T) .Omega = .gt :=
    cmpA_gt_of N rfl rfl (by simp) (ltAtom_dag_Omega N hT)
  rw [ltAtom_eq]
  simp [ltCases, case1, case2, case3, case4a, case4b, case5a, case5, case6, case7, case8,
    layerOf, isStT, marker, chainEnd, decomp_psiD hT, hT, leW, h1]

theorem ltAtom_psiW_psiD (c : Term) (k : ℕ) (T b : Term) :
    ltAtom N (psiL .W c) (.psi (.dag k T) .nil b) = true := by
  have h : cmpA (atomCmp N) .Omega (.psi (.dag k T) .nil b) = .lt :=
    cmpA_lt_of N rfl rfl (by simp) (ltAtom_Omega_psiD N k T b)
  rw [ltAtom_eq]
  simp [ltCases, case5a, leW, h, Lev.term, psiL]

theorem ltAtom_psiD_psiW {k : ℕ} {T : Term} (hT : marker T = none) (b c : Term) :
    ltAtom N (.psi (.dag k T) .nil b) (psiL .W c) = false := by
  have h1 : cmpA (atomCmp N) (.dag k T) (psiL .W c) = .gt :=
    cmpA_gt_of N rfl rfl (by simp) (ltAtom_dag_psiW N hT c)
  have h2 : cmpA (atomCmp N) (.psi (.dag k T) .nil b) .Omega = .gt :=
    cmpA_gt_of N rfl rfl (by simp) (ltAtom_psiD_Omega N hT b)
  simp only [psiL, Lev.term] at h1 ⊢
  rw [ltAtom_eq]
  simp [ltCases, case1, case2, case3, case4a, case4b, case5a, case5, case6, case7, case8,
    layerOf, isStT, marker, chainEnd, decomp_psiD hT, hT, leW, ltW, h1, h2]

/-- Cases 4(b) and 5(a): ψ_{T^{†k}}(b) < U^{†j}. -/
theorem ltAtom_psiD_dag {k : ℕ} {T : Term} (hT : marker T = none) (b : Term) {j : ℕ}
    {U : Term} (hU : marker U = none) :
    ltAtom N (.psi (.dag k T) .nil b) (.dag j U) =
      (leW (atomCmp N) (.dag k T) (.dag j U) ||
        (decide (0 < k) && ((decide (j ≤ k - 1) &&
          leW (atomCmp N) (.psi (.dag k T) .nil b) U) ||
          (decide (k - 1 < j) && ltW (atomCmp N) T (.dag j U))))) := by
  have h0 : ((Term.psi (.dag k T) .nil b) == .Omega) = false := by simp
  rw [ltAtom_eq]
  simp only [ltCases, case1, case2, case3, case4a, case4b, case5a, case5, case6, case7, case8,
    layerOf, isStT, marker, chainEnd, decomp_psiD hT, decomp_dag hU, hT, hU, isPsi, h0]
  cases leW (atomCmp N) (.dag k T) (.dag j U) <;> simp

/-- Case 4(a): U^{†j} < ψ_{T^{†k}}(b). -/
theorem ltAtom_dag_psiD {j : ℕ} {U : Term} (hU : marker U = none) {k : ℕ} {T : Term}
    (hT : marker T = none) (b : Term) :
    ltAtom N (.dag j U) (.psi (.dag k T) .nil b) =
      (decide (0 < k) && ((decide (j ≤ k - 1) &&
          ltW (atomCmp N) U (.psi (.dag k T) .nil b)) ||
        (decide (k - 1 < j) && leW (atomCmp N) (.dag j U) T))) := by
  rw [ltAtom_eq]
  simp [ltCases, case1, case2, case3, case4a, case4b, case5a, case5, case6, case7, case8,
    layerOf, isStT, marker, chainEnd, decomp_psiD hT, decomp_dag hU, hT, hU, isPsi]

theorem cmpA_psiD_IN (k : ℕ) (T b : Term) :
    cmpA (atomCmp N) (.psi (.dag k T) .nil b) .IN = .lt :=
  cmpA_lt_of N rfl rfl (by simp) (ltAtom_IN N (by simp))

theorem cmpA_IN_dag (k : ℕ) (T : Term) : cmpA (atomCmp N) .IN (.dag k T) = .gt :=
  cmpA_gt_of N rfl rfl (by simp) (IN_ltAtom N _)

theorem cmpA_dag_IN (k : ℕ) (T : Term) : cmpA (atomCmp N) (.dag k T) .IN = .lt :=
  cmpA_lt_of N rfl rfl (by simp) (ltAtom_IN N (by simp))

theorem cmpA_IN_psiD (k : ℕ) (T b : Term) :
    cmpA (atomCmp N) .IN (.psi (.dag k T) .nil b) = .gt :=
  cmpA_gt_of N rfl rfl (by simp) (IN_ltAtom N _)

/-- Cases 5(a)–(c): ψ_{T^{†k}}(b) < ψ_{I_N}(a). -/
theorem ltAtom_psiD_psiI {k : ℕ} {T : Term} (hT : marker T = none) (b a : Term) :
    ltAtom N (.psi (.dag k T) .nil b) (psiL .I a) =
      (leW (atomCmp N) (.dag k T) (psiL .I a) ||
        (ltW (atomCmp N) b a && kLt (atomCmp N) (psiL .I a) [.dag k T, b] a) ||
        (ltW (atomCmp N) a b && kGe (atomCmp N) (.psi (.dag k T) .nil b) [a] b)) := by
  have h0 : ((Term.psi (.dag k T) .nil b) == .Omega) = false := by simp
  have kg := kGe_term_cons (atomCmp N) .I (.psi (.dag k T) .nil b) [a] b
  simp only [Lev.term] at kg
  have h2 : (Term.dag k T == .IN) = false := by simp
  rw [ltAtom_eq]
  simp only [ltCases, case1, case2, case3, case4a, case4b, case5a, case5, case6, case7, case8,
    layerOf, isStT, marker, chainEnd, decomp_psiD hT, hT, h0, h2, psiL, Lev.term,
    decomp_psiI, ltW, cmpA_psiD_IN, cmpA_IN_dag, kg, FTerm.fld, FTerm.toList]
  simp [Bool.or_assoc]

/-- Cases 5(b)–(d): ψ_{I_N}(a) < ψ_{T^{†k}}(b). -/
theorem ltAtom_psiI_psiD (a : Term) {k : ℕ} {T : Term} (hT : marker T = none) (b : Term) :
    ltAtom N (psiL .I a) (.psi (.dag k T) .nil b) =
      (ltW (atomCmp N) (psiL .I a) (.dag k T) &&
        ((ltW (atomCmp N) a b && kLt (atomCmp N) (.psi (.dag k T) .nil b) [a] b) ||
          (ltW (atomCmp N) b a && kGe (atomCmp N) (psiL .I a) [.dag k T, b] a) ||
          (a == b && kGe (atomCmp N) (psiL .I a) [.dag k T] a))) := by
  have kl := kLt_term_cons (atomCmp N) .I (.psi (.dag k T) .nil b) [a] b
  simp only [Lev.term] at kl
  have h0 : (Term.psi .IN .nil a == .Omega) = false := by simp
  have h1 : (Term.IN == .dag k T) = false := by simp
  rw [ltAtom_eq]
  simp only [ltCases, case1, case2, case3, case4a, case4b, case5a, case5, case6, case7, case8,
    layerOf, isStT, marker, chainEnd, decomp_psiD hT, hT, psiL, Lev.term,
    decomp_psiI, ltW, leW, cmpA_dag_IN, cmpA_IN_psiD, kl, FTerm.fld, FTerm.toList, h0, h1]
  simp

/-- Cases 5(a)–(d) and 7: ψ_{T^{†k}}(b) < ψ_{T'^{†k'}}(a). -/
theorem ltAtom_psiD_psiD {k : ℕ} {T : Term} (hT : marker T = none) (b : Term) {k' : ℕ}
    {T' : Term} (hT' : marker T' = none) (a : Term)
    (hne : Term.psi (.dag k T) .nil b ≠ .psi (.dag k' T') .nil a) :
    ltAtom N (.psi (.dag k T) .nil b) (.psi (.dag k' T') .nil a) =
      (leW (atomCmp N) (.dag k T) (.psi (.dag k' T') .nil a) ||
        (ltW (atomCmp N) (.psi (.dag k T) .nil b) (.dag k' T') &&
          ((ltW (atomCmp N) b a &&
              kLt (atomCmp N) (.psi (.dag k' T') .nil a) [.dag k T, b] a) ||
            (ltW (atomCmp N) a b &&
              kGe (atomCmp N) (.psi (.dag k T) .nil b) [.dag k' T', a] b) ||
            (b == a && ltW (atomCmp N) (.dag k' T') (.dag k T) &&
              kGe (atomCmp N) (.psi (.dag k T) .nil b) [.dag k' T'] b))) ||
        (Term.dag k T != .dag k' T' &&
          (ltW (atomCmp N) (.dag k T) (.psi (.dag k' T') .nil a) ||
            (ltW (atomCmp N) (.psi (.dag k T) .nil b) (.dag k' T') &&
              ltW (atomCmp N) (.dag k' T') (.dag k T))))) := by
  have h0 : ((Term.psi (.dag k T) .nil b) == .Omega) = false := by simp
  have h1 : (Term.psi (.dag k T) .nil b == .psi (.dag k' T') .nil a) = false := by
    simpa using hne
  rw [ltAtom_eq]
  simp only [ltCases, case1, case2, case3, case4a, case4b, case5a, case5, case6, case7, case8,
    layerOf, isStT, marker, chainEnd, decomp_psiD hT, decomp_psiD hT', hT, hT', h0, h1,
    FTerm.fld, FTerm.toList, lxLt_nil]
  simp [kGe]

end Eval

end Term

end PiNColl
