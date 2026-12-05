import PiNColl.Notation.PsiS.Inner

/-!
# The fragment with ψ_S for †-terms S: Lemma 3.37

Lemma 3.37 on the fragment of OT(I_N) built from 0, Ω, I_N, +, φ, ψ_Ω, ψ_{I_N}, † and ψ_S for
†-terms S with no finite function: the order of atoms is linear on any finite set of atoms of
the fragment (`Term.isLinOn_FragS`), and so on the terms of OT(I_N) built from these
constructors (`Term.isLinOn_inOT_fragS`).
-/

namespace PiNColl

namespace Term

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

section OTS

variable {N : ℕ}

/-- x is built from 0, Ω, I_N, +, φ, ψ_Ω, ψ_{I_N}, † and ψ_S for †-terms S, with no finite
function. -/
def InFragS : Term → Prop
  | .zero => True
  | .Omega => True
  | .IN => True
  | .add a b => InFragS a ∧ InFragS b
  | .phi a b => InFragS a ∧ InFragS b
  | .psi σ f a => (σ = .Omega ∨ σ = .IN ∨ (σ.isDag = true ∧ InFragS σ)) ∧ f = .nil ∧ InFragS a
  | .dag _ a => InFragS a
  | _ => False

theorem InFragS.marker_eq : ∀ {x : Term}, InFragS x → marker x = none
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
      exact InFragS.marker_eq hσ
  | .dag _ _, h => by
    simp only [marker]
    exact InFragS.marker_eq (x := _) h

/-- Every term of OT(I_N) built from 0, Ω, I_N, +, φ, ψ_Ω, ψ_{I_N}, † and ψ_S for †-terms S
(with no finite function) is in the fragment. -/
theorem FragS_of_inOTF : ∀ (n : ℕ) (x : Term), InFragS x → inOTF N n x = true → FragS N x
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
    obtain ⟨hσ, rfl, ha⟩ := hf
    rcases hσ with rfl | rfl | ⟨hd, hσf⟩
    · simp only [inOTF, marker, Option.isSome_none, Bool.false_eq_true, if_false,
        Bool.and_eq_true] at h
      exact ⟨rfl, FragS_of_inOTF n a ha h.1, Or.inl ⟨Or.inl rfl, h.2⟩⟩
    · simp only [inOTF, marker, Option.isSome_none, Bool.false_eq_true, if_false,
        Bool.and_eq_true] at h
      exact ⟨rfl, FragS_of_inOTF n a ha h.1, Or.inl ⟨Or.inr rfl, h.2⟩⟩
    · cases σ with
      | dag j T =>
        have hm : marker T = none := InFragS.marker_eq (x := T) hσf
        simp only [inOTF, marker, hm, Option.isSome_none, Bool.false_eq_true, if_false,
          Bool.and_eq_true] at h
        obtain ⟨⟨h1, h2⟩, h3⟩ := h
        simp only [rule5, FTerm.toList, FTerm.fld, Bool.and_eq_true, Bool.true_and] at h3
        obtain ⟨h3, h4⟩ := h3
        refine ⟨rfl, FragS_of_inOTF n a ha h2,
          Or.inr ⟨rfl, FragS_of_inOTF n _ hσf h1, h3, fun b hb ↦ ?_⟩⟩
        rw [hb] at h4
        simpa [ltOT, cmpOT] using h4
      | _ => simp [isDag] at hd
  | n + 1, .dag j y, hf, h => by
    have hm : marker y = none := InFragS.marker_eq hf
    simp only [inOTF, marker, hm, Option.isSome_none, Bool.false_eq_true, if_false,
      Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨hj, h⟩ := h
    rcases h with ⟨rfl, hjN⟩ | ⟨hy, h⟩
    · exact ⟨hj, hjN, trivial⟩
    · have hY := FragS_of_inOTF n y hf hy
      refine ⟨hj, ?_, hY⟩
      cases y with
      | psi σ f b =>
        obtain ⟨rfl, -, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨k, T, rfl, hT, -, -⟩⟩ := hY.psi_cases
        · simp_all [isPsi, lstLevel, sstLevel, chainEnd]
        · simp_all [isPsi, lstLevel, sstLevel, dlS]
        · have hk : 0 < k := hT.1
          simp_all [isPsi, lstLevel, sstLevel, chainEnd, dlS]
      | dag i z => simp_all [isPsi, sstLevel, dlS]
      | _ => simp_all [isPsi, lstLevel, sstLevel, FragS]

theorem FragS_of_inOT {x : Term} (hf : InFragS x) (h : inOT N x = true) : FragS N x :=
  FragS_of_inOTF _ x hf h

/-- Lemma 3.37 on the terms of OT(I_N) built from 0, Ω, I_N, +, φ, ψ_Ω, ψ_{I_N}, † and ψ_S for
†-terms S with no finite function: the order of atoms is linear on any finite set of such
atoms. -/
theorem isLinOn_inOT_fragS (N : ℕ) {S : Finset Term}
    (hS : ∀ A ∈ S, A.isAtom = true ∧ InFragS A ∧ inOT N A = true) :
    IsLinOn (atomCmp N) S :=
  isLinOn_FragS N fun A hA ↦ ⟨(hS A hA).1, FragS_of_inOT (hS A hA).2.1 (hS A hA).2.2⟩

end OTS

end Term

end PiNColl
