import PiNColl.Notation.PsiS.Main
import PiNColl.Notation.PsiF.FinLx

/-!
# The fragment with ψ_S^f for †-terms S: terms and the order on atoms

The fragment of this directory adds to the fragment of `PiNColl.Notation.PsiS` the finite
functions of Definition 3.31.5: ψ_S^f(a) for a †-term S and f = ∅ or f = {(d, ξ)}.
The declarations live in the namespace `Term.F4`; those that do not depend on f are the ones of
`PiNColl.Notation.PsiS`.
-/

namespace PiNColl

namespace Term

namespace F4

/-! ### The fragment -/

section Frag

variable (N : ℕ)

/-- The finite function f of ψ_S^f(a) (Definition 3.31.5): f = ∅, or f = {(d, ξ)} with
0 < ξ < I_N^2 and SC(d) ∪ SC(ξ) ⊆ SC(a). -/
def FOK (f : FTerm) (a : Term) : Prop :=
  f = .nil ∨ ∃ d ξ, f = .cons d ξ .nil ∧ ξ ≠ .zero ∧
    cmpA (atomCmp N) ξ (powAtom (atomCmp N) .IN (.add one one)) = .lt ∧
    (∀ A ∈ SC d, A ∈ SC a) ∧ (∀ A ∈ SC ξ, A ∈ SC a)

mutual

/-- x is in the fragment of OT(I_N) built from 0, Ω, I_N, +, φ, ψ_Ω, ψ_{I_N}, † and ψ_S^f for
†-terms S, with the conditions of Definition 3.31 on them. -/
def FragS : Term → Prop
  | .zero => True
  | .Omega => True
  | .IN => True
  | .add a b => (Term.add a b).NFc (cmpA (atomCmp N)) ∧ FragS a ∧ FragS b
  | .phi a b => (Term.phi a b).NFc (cmpA (atomCmp N)) ∧ FragS a ∧ FragS b
  | .psi σ f a => FragFT f ∧ FragS a ∧
      (((σ = .Omega ∨ σ = .IN) ∧ f = .nil ∧ kLt (atomCmp N) (.psi σ .nil a) [a] a = true) ∨
        (σ.isDag = true ∧ FragS σ ∧ kLt (atomCmp N) σ (σ :: a :: f.fld) a = true ∧
          BaseOK N σ a ∧ FOK N f a))
  | .dag j a => 0 < j ∧ j ≤ dlS N a ∧ FragS a
  | _ => False

/-- The terms of a finite function are in the fragment. -/
def FragFT : FTerm → Prop
  | .nil => True
  | .cons d ξ g => FragS d ∧ FragS ξ ∧ FragFT g

end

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

/-- A ψ-term of the fragment is ψ_Ω(a), ψ_{I_N}(a) or ψ_{T^{†k}}^f(a). -/
theorem FragS.psi_cases {σ : Term} {f : FTerm} {a : Term} (h : FragS N (.psi σ f a)) :
    FragFT N f ∧ FragS N a ∧
      ((σ = .Omega ∧ f = .nil ∧ kLt (atomCmp N) (.psi σ .nil a) [a] a = true) ∨
        (σ = .IN ∧ f = .nil ∧ kLt (atomCmp N) (.psi σ .nil a) [a] a = true) ∨
        (∃ k T, σ = .dag k T ∧ FragS N (.dag k T) ∧
          kLt (atomCmp N) σ (σ :: a :: f.fld) a = true ∧ BaseOK N σ a ∧ FOK N f a)) := by
  obtain ⟨hf, ha, ⟨rfl | rfl, hK⟩ | ⟨hd, hσ, hK, hB, hF⟩⟩ := h
  · exact ⟨hf, ha, Or.inl ⟨rfl, hK⟩⟩
  · exact ⟨hf, ha, Or.inr (Or.inl ⟨rfl, hK⟩)⟩
  · cases σ with
    | dag k T => exact ⟨hf, ha, Or.inr (Or.inr ⟨k, T, rfl, hσ, hK, hB, hF⟩)⟩
    | _ => simp [isDag] at hd

/-- An atom of the fragment. -/
theorem FragS.atom_cases {x : Term} (h : FragS N x) (hx : x.isAtom) :
    x = .Omega ∨ x = .IN ∨ (∃ a, x = .psi .Omega .nil a) ∨ (∃ a, x = .psi .IN .nil a) ∨
      (∃ j T, x = .dag j T) ∨ ∃ k T f a, x = .psi (.dag k T) f a := by
  match x, h, hx with
  | .Omega, _, _ => exact Or.inl rfl
  | .IN, _, _ => exact Or.inr (Or.inl rfl)
  | .psi _ _ _, h, _ =>
    obtain ⟨-, -, ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨k, T, rfl, -⟩⟩ := h.psi_cases
    · exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k, T, _, _, rfl⟩))))
  | .dag j T, _, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j, T, rfl⟩))))

end Frag

/-! ### The order on pairs of atoms of the fragment -/

section Eval

variable (N : ℕ)

theorem decomp_psiD {k : ℕ} {T : Term} (hT : marker T = none) (f : FTerm) (b : Term) :
    decomp (.psi (.dag k T) f b) = some (.dag k T, .psi (.dag k T) f b, .dag k T, true) := by
  have h : marker (Term.psi (.dag k T) f b) = none := by simpa [marker] using hT
  simp [decomp, outerMarker_of_marker h, chainEnd, isPsi]

theorem ltAtom_Omega_psiD (k : ℕ) (T : Term) (f : FTerm) (b : Term) :
    ltAtom N .Omega (.psi (.dag k T) f b) = true := by
  rw [ltAtom_eq]
  simp [ltCases, case1]

theorem ltAtom_psiD_Omega {k : ℕ} {T : Term} (hT : marker T = none) (f : FTerm) (b : Term) :
    ltAtom N (.psi (.dag k T) f b) .Omega = false := by
  have h1 : cmpA (atomCmp N) (.dag k T) .Omega = .gt :=
    cmpA_gt_of N rfl rfl (by simp) (ltAtom_dag_Omega N hT)
  rw [ltAtom_eq]
  simp [ltCases, case1, case2, case3, case4a, case4b, case5a, case5, case6, case7, case8,
    layerOf, isStT, marker, chainEnd, decomp_psiD hT, hT, leW, h1]

theorem ltAtom_psiW_psiD (c : Term) (k : ℕ) (T : Term) (f : FTerm) (b : Term) :
    ltAtom N (psiL .W c) (.psi (.dag k T) f b) = true := by
  have h : cmpA (atomCmp N) .Omega (.psi (.dag k T) f b) = .lt :=
    cmpA_lt_of N rfl rfl (by simp) (ltAtom_Omega_psiD N k T f b)
  rw [ltAtom_eq]
  simp [ltCases, case5a, leW, h, Lev.term, psiL]

theorem ltAtom_psiD_psiW {k : ℕ} {T : Term} (hT : marker T = none) (f : FTerm) (b c : Term) :
    ltAtom N (.psi (.dag k T) f b) (psiL .W c) = false := by
  have h1 : cmpA (atomCmp N) (.dag k T) (psiL .W c) = .gt :=
    cmpA_gt_of N rfl rfl (by simp) (ltAtom_dag_psiW N hT c)
  have h2 : cmpA (atomCmp N) (.psi (.dag k T) f b) .Omega = .gt :=
    cmpA_gt_of N rfl rfl (by simp) (ltAtom_psiD_Omega N hT f b)
  simp only [psiL, Lev.term] at h1 ⊢
  rw [ltAtom_eq]
  simp [ltCases, case1, case2, case3, case4a, case4b, case5a, case5, case6, case7, case8,
    layerOf, isStT, marker, chainEnd, decomp_psiD hT, hT, leW, ltW, h1, h2]

/-- Cases 4(b) and 5(a): ψ_{T^{†k}}^f(b) < U^{†j}. -/
theorem ltAtom_psiD_dag {k : ℕ} {T : Term} (hT : marker T = none) (f : FTerm) (b : Term)
    {j : ℕ} {U : Term} (hU : marker U = none) :
    ltAtom N (.psi (.dag k T) f b) (.dag j U) =
      (leW (atomCmp N) (.dag k T) (.dag j U) ||
        (decide (0 < k) && ((decide (j ≤ k - 1) &&
          leW (atomCmp N) (.psi (.dag k T) f b) U) ||
          (decide (k - 1 < j) && ltW (atomCmp N) T (.dag j U))))) := by
  have h0 : ((Term.psi (.dag k T) f b) == .Omega) = false := by simp
  rw [ltAtom_eq]
  simp only [ltCases, case1, case2, case3, case4a, case4b, case5a, case5, case6, case7, case8,
    layerOf, isStT, marker, chainEnd, decomp_psiD hT, decomp_dag hU, hT, hU, isPsi, h0]
  cases leW (atomCmp N) (.dag k T) (.dag j U) <;> simp

/-- Case 4(a): U^{†j} < ψ_{T^{†k}}^f(b). -/
theorem ltAtom_dag_psiD {j : ℕ} {U : Term} (hU : marker U = none) {k : ℕ} {T : Term}
    (hT : marker T = none) (f : FTerm) (b : Term) :
    ltAtom N (.dag j U) (.psi (.dag k T) f b) =
      (decide (0 < k) && ((decide (j ≤ k - 1) &&
          ltW (atomCmp N) U (.psi (.dag k T) f b)) ||
        (decide (k - 1 < j) && leW (atomCmp N) (.dag j U) T))) := by
  rw [ltAtom_eq]
  simp [ltCases, case1, case2, case3, case4a, case4b, case5a, case5, case6, case7, case8,
    layerOf, isStT, marker, chainEnd, decomp_psiD hT, decomp_dag hU, hT, hU, isPsi]

theorem cmpA_psiD_IN (k : ℕ) (T : Term) (f : FTerm) (b : Term) :
    cmpA (atomCmp N) (.psi (.dag k T) f b) .IN = .lt :=
  cmpA_lt_of N rfl rfl (by simp) (ltAtom_IN N (by simp))

theorem cmpA_IN_psiD (k : ℕ) (T : Term) (f : FTerm) (b : Term) :
    cmpA (atomCmp N) .IN (.psi (.dag k T) f b) = .gt :=
  cmpA_gt_of N rfl rfl (by simp) (IN_ltAtom N _)

/-- Cases 5(a)–(c): ψ_{T^{†k}}^f(b) < ψ_{I_N}(a). -/
theorem ltAtom_psiD_psiI {k : ℕ} {T : Term} (hT : marker T = none) (f : FTerm) (b a : Term) :
    ltAtom N (.psi (.dag k T) f b) (psiL .I a) =
      (leW (atomCmp N) (.dag k T) (psiL .I a) ||
        (ltW (atomCmp N) b a && kLt (atomCmp N) (psiL .I a) (.dag k T :: b :: f.fld) a) ||
        (ltW (atomCmp N) a b && kGe (atomCmp N) (.psi (.dag k T) f b) [a] b)) := by
  have h0 : ((Term.psi (.dag k T) f b) == .Omega) = false := by simp
  have kg := kGe_term_cons (atomCmp N) .I (.psi (.dag k T) f b) [a] b
  simp only [Lev.term] at kg
  have h2 : (Term.dag k T == .IN) = false := by simp
  rw [ltAtom_eq]
  simp only [ltCases, case1, case2, case3, case4a, case4b, case5a, case5, case6, case7, case8,
    layerOf, isStT, marker, chainEnd, decomp_psiD hT, hT, h0, h2, psiL, Lev.term,
    decomp_psiI, ltW, cmpA_psiD_IN, cmpA_IN_dag, kg, FTerm.fld, FTerm.toList]
  simp [Bool.or_assoc]

/-- Cases 5(b)–(d): ψ_{I_N}(a) < ψ_{T^{†k}}^f(b). -/
theorem ltAtom_psiI_psiD (a : Term) {k : ℕ} {T : Term} (hT : marker T = none) (f : FTerm)
    (b : Term) :
    ltAtom N (psiL .I a) (.psi (.dag k T) f b) =
      (ltW (atomCmp N) (psiL .I a) (.dag k T) &&
        ((ltW (atomCmp N) a b && kLt (atomCmp N) (.psi (.dag k T) f b) [a] b) ||
          (ltW (atomCmp N) b a && kGe (atomCmp N) (psiL .I a) (.dag k T :: b :: f.fld) a) ||
          (a == b && kGe (atomCmp N) (psiL .I a) [.dag k T] a))) := by
  have kl := kLt_term_cons (atomCmp N) .I (.psi (.dag k T) f b) [a] b
  simp only [Lev.term] at kl
  have h0 : (Term.psi .IN .nil a == .Omega) = false := by simp
  have h1 : (Term.IN == .dag k T) = false := by simp
  rw [ltAtom_eq]
  simp only [ltCases, case1, case2, case3, case4a, case4b, case5a, case5, case6, case7, case8,
    layerOf, isStT, marker, chainEnd, decomp_psiD hT, hT, psiL, Lev.term,
    decomp_psiI, ltW, leW, cmpA_dag_IN, cmpA_IN_psiD, kl, FTerm.fld, FTerm.toList, h0, h1]
  simp

/-- Cases 5(a)–(f) and 7: ψ_{T^{†k}}^f(b) < ψ_{T'^{†k'}}^g(a). -/
theorem ltAtom_psiD_psiD {k : ℕ} {T : Term} (hT : marker T = none) (f : FTerm) (b : Term)
    {k' : ℕ} {T' : Term} (hT' : marker T' = none) (g : FTerm) (a : Term)
    (hne : Term.psi (.dag k T) f b ≠ .psi (.dag k' T') g a) :
    ltAtom N (.psi (.dag k T) f b) (.psi (.dag k' T') g a) =
      (leW (atomCmp N) (.dag k T) (.psi (.dag k' T') g a) ||
        (ltW (atomCmp N) (.psi (.dag k T) f b) (.dag k' T') &&
          ((ltW (atomCmp N) b a &&
              kLt (atomCmp N) (.psi (.dag k' T') g a) (.dag k T :: b :: f.fld) a) ||
            (ltW (atomCmp N) a b &&
              kGe (atomCmp N) (.psi (.dag k T) f b) (.dag k' T' :: a :: g.fld) b) ||
            (b == a && ltW (atomCmp N) (.dag k' T') (.dag k T) &&
              kGe (atomCmp N) (.psi (.dag k T) f b) [.dag k' T'] b) ||
            (b == a && Term.dag k T == .dag k' T' &&
              kLt (atomCmp N) (.psi (.dag k' T') g a) f.fld a &&
              lxLt (atomCmp N) .IN f.toList g.toList) ||
            (b == a && Term.dag k T == .dag k' T' &&
              kGe (atomCmp N) (.psi (.dag k T) f b) g.fld b))) ||
        (Term.dag k T != .dag k' T' &&
          (ltW (atomCmp N) (.dag k T) (.psi (.dag k' T') g a) ||
            (ltW (atomCmp N) (.psi (.dag k T) f b) (.dag k' T') &&
              ltW (atomCmp N) (.dag k' T') (.dag k T))))) := by
  have h0 : ((Term.psi (.dag k T) f b) == .Omega) = false := by simp
  have h1 : (Term.psi (.dag k T) f b == .psi (.dag k' T') g a) = false := by
    simpa using hne
  have hb : baseOf (.psi (.dag k T) f b) = .IN := by simp [baseOf, marker, hT]
  rw [ltAtom_eq]
  simp only [ltCases, case1, case2, case3, case4a, case4b, case5a, case5, case6, case7, case8,
    layerOf, isStT, marker, chainEnd, decomp_psiD hT, decomp_psiD hT', hT, hT', h0, h1, hb]
  simp

end Eval

end F4

end Term

end PiNColl
