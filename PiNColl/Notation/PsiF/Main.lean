import PiNColl.Notation.PsiF.Inner

/-!
# The fragment with ψ_S^f for †-terms S: Lemma 3.37

Lemma 3.37 on the fragment of OT(I_N) built from 0, Ω, I_N, +, φ, ψ_Ω, ψ_{I_N}, † and ψ_S^f
for †-terms S, where f is ∅ or a single pair {(d, ξ)} (rule 5 of Definition 3.31): the order of
atoms is linear on any finite set of atoms of the fragment (`Term.F4.isLinOn_FragS`), and so on
the terms of OT(I_N) built from these constructors (`Term.F4.isLinOn_inOT_fragF`).

For a common subscript and a common argument the order is f <^0_lx g
(`Term.F4.ltAtom_sib_iff_lexF`): ∅ < {(d, ξ)}, and {(d, ξ)} < {(d', ξ')} iff d < d', or d = d'
and ξ < ξ'.
-/

namespace PiNColl

namespace Term

namespace F4

/-! ### Lemma 3.37 on the fragment -/

section MainS

variable (N : ℕ)

/-- Lemma 3.37 on the fragment: the order of atoms is linear on any finite set of atoms of
the fragment. -/
theorem isLinOn_FragS {S : Finset Term} (hS : ∀ A ∈ S, A.isAtom = true ∧ FragS N A) :
    IsLinOn (atomCmp N) S :=
  (full_all N (S.sup size)).lin.isLinOn fun A hA ↦ ⟨hS A hA, Finset.le_sup (f := size) hA⟩

variable {N}

/-- Trichotomy and asymmetry on the atoms of the fragment. -/
theorem ltAtom_tri_FragS {x y : Term} (hx : AtomS N x) (hy : AtomS N y) (hne : x ≠ y) :
    ltAtom N y x = !ltAtom N x y :=
  (full_all N (max x.size y.size)).lin.tri hx hy (le_max_left _ _) (le_max_right _ _) hne

/-- Transitivity on the atoms of the fragment. -/
theorem ltAtom_trans_FragS {x y z : Term} (hx : AtomS N x) (hy : AtomS N y) (hz : AtomS N z)
    (h1 : ltAtom N x y = true) (h2 : ltAtom N y z = true) : ltAtom N x z = true :=
  (full_all N (max x.size (max y.size z.size))).lin.trans hx hy hz (by omega) (by omega)
    (by omega) h1 h2

/-- The key characterization on the level of I_N: x < y iff x is below y in the key order. -/
theorem ltAtom_iff_keyLtS {x y : Term} (hx : L2S N x) (hy : L2S N y) :
    ltAtom N x y = true ↔ KeyLtS N x y :=
  (full_all N (max x.size y.size)).pf hx hy (le_max_left _ _) (le_max_right _ _)

/-- For a common subscript and a common argument, ψ_σ^f(a) < ψ_σ^g(a) iff f <^0_lx g. -/
theorem ltAtom_sib_iff_lexF {σ a : Term} {f g : FTerm} (hu : FragS N (.psi σ f a))
    (hv : FragS N (.psi σ g a)) (hne : f ≠ g) :
    ltAtom N (.psi σ f a) (.psi σ g a) = true ↔ LexF N f g := by
  have H := full_all N (max (Term.psi σ f a).size (Term.psi σ g a).size)
  rw [H.sib_lt_iff hu hv (by omega) (by omega) (fun e ↦ hne (by cases e; rfl))]
  simp

/-- The comparison of terms of the fragment is antisymmetric. -/
theorem cmpOT_swap_FragS {x y : Term} (hx : FragS N x) (hy : FragS N y) :
    cmpOT N y x = (cmpOT N x y).swap :=
  (full_all N (max x.size y.size)).lin.cmp_swap hx hy (le_max_left _ _) (le_max_right _ _)

/-- Two terms of the fragment are equal iff they compare equal. -/
theorem cmpOT_eq_iff_FragS {x y : Term} (hx : FragS N x) (hy : FragS N y) :
    cmpOT N x y = .eq ↔ x = y :=
  (full_all N (max x.size y.size)).lin.cmp_eq_iff hx hy (le_max_left _ _) (le_max_right _ _)

/-- The comparison of terms of the fragment is transitive. -/
theorem cmpOT_trans_FragS {x y z : Term} (hx : FragS N x) (hy : FragS N y) (hz : FragS N z)
    (h1 : cmpOT N x y = .lt) (h2 : cmpOT N y z = .lt) : cmpOT N x z = .lt :=
  (full_all N (max x.size (max y.size z.size))).lin.cmp_trans hx hy hz (by omega) (by omega)
    (by omega) h1 h2

end MainS

/-! ### The fragment of OT(I_N) -/

section OTF

variable {N : ℕ}

mutual
/-- x is built from 0, Ω, I_N, +, φ, ψ_Ω, ψ_{I_N}, † and ψ_S^f for †-terms S. -/
def InFragF : Term → Prop
  | .zero => True
  | .Omega => True
  | .IN => True
  | .add a b => InFragF a ∧ InFragF b
  | .phi a b => InFragF a ∧ InFragF b
  | .psi σ f a => (σ = .Omega ∨ σ = .IN ∨ (σ.isDag = true ∧ InFragF σ)) ∧ InFragFT f ∧ InFragF a
  | .dag _ a => InFragF a
  | _ => False

/-- The components of a finite function are built from these constructors. -/
def InFragFT : FTerm → Prop
  | .nil => True
  | .cons d ξ g => InFragF d ∧ InFragF ξ ∧ InFragFT g
end

theorem InFragF.marker_eq : ∀ {x : Term}, InFragF x → marker x = none
  | .zero, _ => by simp [marker]
  | .Omega, _ => by simp [marker]
  | .IN, _ => by simp [marker]
  | .add _ _, _ => by simp [marker]
  | .phi _ _, _ => by simp [marker]
  | .psi _ _ _, h => by
    rcases h.1 with rfl | rfl | ⟨-, hσ⟩
    · simp [marker]
    · simp [marker]
    · simp only [marker]
      exact InFragF.marker_eq hσ
  | .dag _ _, h => by
    simp only [marker]
    exact InFragF.marker_eq (x := _) h

/-- Every term of OT(I_N) built from 0, Ω, I_N, +, φ, ψ_Ω, ψ_{I_N}, † and ψ_S^f for †-terms S
is in the fragment. -/
theorem FragS_of_inOTF : ∀ (n : ℕ) (x : Term), InFragF x → inOTF N n x = true → FragS N x
  | 0, _, _, h => by simp [inOTF] at h
  | _ + 1, .zero, _, _ => trivial
  | _ + 1, .Omega, _, _ => trivial
  | _ + 1, .IN, _, _ => trivial
  | n + 1, .add a b, hf, h => by
    simp only [inOTF, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    have ha := FragS_of_inOTF n a hf.1 h4
    have hb := FragS_of_inOTF n b hf.2 h5
    exact ⟨⟨h1, ha.nfc, hb.nfc, h2, h3⟩, ha, hb⟩
  | n + 1, .phi b c, hf, h => by
    simp only [inOTF, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := h
    have hb := FragS_of_inOTF n b hf.1 h1
    have hc := FragS_of_inOTF n c hf.2 h2
    have := nfc_phi_of_phiOK h3
    exact ⟨⟨hb.nfc, hc.nfc, this.1, this.2⟩, hb, hc⟩
  | n + 1, .psi σ f a, hf, h => by
    obtain ⟨hσ, hfF, ha⟩ := hf
    rcases hσ with rfl | rfl | ⟨hd, hσf⟩
    · cases f with
      | nil =>
        simp only [inOTF, marker, Option.isSome_none, Bool.false_eq_true, if_false,
          Bool.and_eq_true] at h
        exact ⟨trivial, FragS_of_inOTF n a ha h.1, Or.inl ⟨Or.inl rfl, rfl, h.2⟩⟩
      | cons d ξ g => simp [inOTF, marker] at h
    · cases f with
      | nil =>
        simp only [inOTF, marker, Option.isSome_none, Bool.false_eq_true, if_false,
          Bool.and_eq_true] at h
        exact ⟨trivial, FragS_of_inOTF n a ha h.1, Or.inl ⟨Or.inr rfl, rfl, h.2⟩⟩
      | cons d ξ g => simp [inOTF, marker] at h
    · cases σ with
      | dag j T =>
        have hm : marker T = none := InFragF.marker_eq (x := T) hσf
        simp only [inOTF, marker, hm, Option.isSome_none, Bool.false_eq_true, if_false,
          Bool.and_eq_true] at h
        obtain ⟨⟨h1, h2⟩, h3⟩ := h
        simp only [rule5, Bool.and_eq_true] at h3
        obtain ⟨⟨h3f, h3k⟩, h3b⟩ := h3
        have hσF := FragS_of_inOTF n _ hσf h1
        have haF := FragS_of_inOTF n a ha h2
        have hB : BaseOK N (.dag j T) a := fun b hb ↦ by
          rw [hb] at h3b
          simpa [ltOT, cmpOT] using h3b
        cases f with
        | nil => exact ⟨trivial, haF, Or.inr ⟨rfl, hσF, h3k, hB, Or.inl rfl⟩⟩
        | cons d ξ g =>
          cases g with
          | nil =>
            simp only [FTerm.toList, Bool.and_eq_true] at h3f
            obtain ⟨⟨⟨⟨⟨⟨hd1, hξ1⟩, hξ0⟩, hξL⟩, -⟩, -⟩, hSC⟩ := h3f
            obtain ⟨hdF, hξF, -⟩ := hfF
            have hdS := FragS_of_inOTF n d hdF hd1
            have hξS := FragS_of_inOTF n ξ hξF hξ1
            have hSC' := List.all_eq_true.1 hSC
            refine ⟨⟨hdS, hξS, trivial⟩, haF,
              Or.inr ⟨rfl, hσF, h3k, hB, Or.inr ⟨d, ξ, rfl, ?_, ?_, ?_, ?_⟩⟩⟩
            · rintro rfl
              simp [ltOT, cmpOT] at hξ0
            · simpa [ltOT, cmpOT] using hξL
            · intro A hA
              simpa using hSC' A (List.mem_append_left _ hA)
            · intro A hA
              simpa using hSC' A (List.mem_append_right _ hA)
          | cons _ _ _ => simp [FTerm.toList] at h3f
      | _ => simp [isDag] at hd
  | n + 1, .dag j y, hf, h => by
    have hm : marker y = none := InFragF.marker_eq hf
    simp only [inOTF, marker, hm, Option.isSome_none, Bool.false_eq_true, if_false,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨hj, h⟩ := h
    rcases h with ⟨rfl, hjN⟩ | ⟨hy, h⟩
    · exact ⟨hj, hjN, trivial⟩
    · have hY := FragS_of_inOTF n y hf hy
      refine ⟨hj, ?_, hY⟩
      cases y with
      | psi σ f b =>
        obtain ⟨-, -, ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨k, T, rfl, hT, -, -⟩⟩ := hY.psi_cases
        · simp_all [isPsi, lstLevel, sstLevel, chainEnd]
        · simp_all [isPsi, lstLevel, sstLevel, dlS]
        · have hk : 0 < k := hT.1
          simp_all [isPsi, lstLevel, sstLevel, chainEnd, dlS]
      | dag i z => simp_all [isPsi, sstLevel, dlS]
      | _ => simp_all [isPsi, lstLevel, sstLevel, FragS]

theorem FragS_of_inOT {x : Term} (hf : InFragF x) (h : inOT N x = true) : FragS N x :=
  FragS_of_inOTF _ x hf h

/-- Lemma 3.37 on the terms of OT(I_N) built from 0, Ω, I_N, +, φ, ψ_Ω, ψ_{I_N}, † and ψ_S^f
for †-terms S: the order of atoms is linear on any finite set of such atoms. -/
theorem isLinOn_inOT_fragF (N : ℕ) {S : Finset Term}
    (hS : ∀ A ∈ S, A.isAtom = true ∧ InFragF A ∧ inOT N A = true) :
    IsLinOn (atomCmp N) S :=
  isLinOn_FragS N fun A hA ↦ ⟨(hS A hA).1, FragS_of_inOT (hS A hA).2.1 (hS A hA).2.2⟩

end OTF

end F4

end Term

end PiNColl
