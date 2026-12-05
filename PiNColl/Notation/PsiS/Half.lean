import PiNColl.Notation.PsiS.Ind

/-!
# The fragment with ψ_S for †-terms S: half of the key characterization at length n + 1

From `Term.Full N n`: for an atom v of length at most n on the level of I_N and a ψ-term
q = ψ_σ(a) of length at most n + 1 (σ = I_N or a †-term), v below q in the key order gives
v < q (`Term.Full.half`).
-/

namespace PiNColl

namespace Term

section Half

variable {N n : ℕ}

theorem Chain.l2_of_ne {x y : Term} (h : Chain x y) (hne : x ≠ y) (hy : FragS N y) :
    L2S N y := by
  cases h with
  | refl => exact absurd rfl hne
  | dag _ => exact L2S.dag hy
  | psi _ =>
    obtain ⟨rfl, -, -⟩ := hy.psi_cases
    exact L2S.psiD hy

theorem keyLtS_psiI_right {x a : Term} :
    KeyLtS N x (.psi .IN .nil a) ↔ cmpA (atomCmp N) (rootS x) (.psi .IN .nil a) = .lt := by
  unfold KeyLtS
  simp

theorem not_keyLtS_zero {x : Term} : ¬ KeyLtS N x .zero := by
  rintro (h | ⟨-, h⟩)
  · exact cmpA_zero_ne_lt (N := N) _ h
  · simp at h

theorem ltW_of_ltAtom {x y : Term} (hx : x.isAtom = true) (hy : y.isAtom = true)
    (h : ltAtom N x y = true) : ltW (atomCmp N) x y = true := by
  rw [ltW_atoms N hx hy]; exact h

theorem leW_of_ltAtom {x y : Term} (hx : x.isAtom = true) (hy : y.isAtom = true)
    (h : ltAtom N x y = true) : leW (atomCmp N) x y = true := by
  have hne : x ≠ y := by rintro rfl; simp at h
  simp [leW, cmpA_lt_of N hx hy hne h]

/-- Half of the key characterization at length n + 1. -/
theorem Full.half (H : Full N n) {σ a : Term} (hq : FragS N (.psi σ .nil a)) (hσ : SubL2 σ)
    (hqn : (Term.psi σ .nil a).size ≤ n + 1) (v : Term) (hv : L2S N v) (hvn : v.size ≤ n)
    (hk : KeyLtS N v (.psi σ .nil a)) : ltAtom N v (.psi σ .nil a) = true := by
  revert v
  suffices H' : ∀ m v, v.size ≤ m → L2S N v → v.size ≤ n → KeyLtS N v (.psi σ .nil a) →
      ltAtom N v (.psi σ .nil a) = true from fun v hv hvn hk ↦ H' _ v le_rfl hv hvn hk
  intro m
  induction m with
  | zero => intro v hm; exact absurd hm (by have := size_pos v; omega)
  | succ m IH =>
  intro v hm hv hvn hk
  have IH' : ∀ w, L2S N w → w.size < v.size → KeyLtS N w (.psi σ .nil a) →
      ltAtom N w (.psi σ .nil a) = true :=
    fun w hw hws hwk ↦ IH w (by omega) hw (by omega) hwk
  clear IH
  have hapos := size_pos a
  obtain ⟨-, ha, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨k, T, rfl, hσf, hKq, -⟩⟩ := hq.psi_cases
  · rcases hσ with h | h <;> simp [isDag] at h
  · -- σ = I_N
    rcases hv.cases with ⟨c, rfl, hvf⟩ | ⟨j, U, rfl, hvf⟩ | ⟨m', U, c, rfl, hvf⟩
    · exact (keyLtS_sib hvf (Or.inl rfl)).1 hk
    · have hU := hvf.dag_base
      have h := ltAtom_dag_psiI N (j := j) hU.frag.marker_eq a
      simp only [psiL, Lev.term] at h
      rw [h]
      by_cases hU0 : U = .zero
      · subst hU0
        simp [ltW, cmpA_zero_left]
      · have hU2 := hU.l2 hU0
        exact ltW_of_ltAtom hU2.1.1 rfl
          (IH' U hU2 (by simp [size]) (hk.chain_left (Chain.dag .refl)))
    · have hσv := hvf.psiD_sub
      have hU := hσv.dag_base
      have h := ltAtom_psiD_psiI N (k := m') hU.frag.marker_eq c a
      simp only [psiL, Lev.term] at h
      rw [h]
      have hS2 : L2S N (.dag m' U) := L2S.dag hσv
      have hkS : KeyLtS N (.dag m' U) (.psi .IN .nil a) := by
        rw [keyLtS_psiI_right] at hk ⊢
        simpa using hk
      have := IH' _ hS2 (by simp [size]; omega) hkS
      simp [leW_of_ltAtom rfl rfl this]
  · -- σ = T^{†k}
    have hk0 : 0 < k := hσf.1
    have hT := hσf.dag_base
    have hTm := hT.frag.marker_eq
    have hσn : (Term.dag k T).size ≤ n := by simp only [size, FTerm.size] at hqn ⊢; omega
    have hσ2 : L2S N (.dag k T) := L2S.dag hσf
    have hq2 : L2S N (.psi (.dag k T) .nil a) := L2S.psiD hq
    rcases hv.cases with ⟨c, rfl, hvf⟩ | ⟨j, U, rfl, hvf⟩ | ⟨m', U, c, rfl, hvf⟩
    · -- v = ψ_{I_N}(c)
      have h := ltAtom_psiI_psiD N (k := k) c hTm a
      simp only [psiL, Lev.term] at h
      rw [h]
      have hvσ : ltW (atomCmp N) (.psi .IN .nil c) (.dag k T) = true :=
        ltW_of_ltAtom rfl rfl ((H.pf hv hσ2 hvn hσn).2 (keyLtS_sub_of_psi a hk0 hk))
      rw [hvσ, Bool.true_and]
      have hγ : Chain (rootS T) (.dag k T) := .dag hT.chain_root
      have hvγ : rootS T = .psi .IN .nil c ∨
          cmpA (atomCmp N) (.psi .IN .nil c) (rootS T) = .lt := by
        unfold KeyLtS at hk
        simp only [rootS_psiI, rootS_psiD, stepsS_psiI] at hk
        rcases hk with h | ⟨h, -⟩
        · exact Or.inr h
        · exact Or.inl h.symm
      obtain ⟨r, hr, hrf⟩ : ∃ r, rootS T = .psi .IN .nil r ∧ FragS N (.psi .IN .nil r) := by
        rcases hT.root with h0 | h
        · rw [h0] at hvγ
          rcases hvγ with h | h
          · cases h
          · exact absurd h (cmpA_zero_ne_lt (N := N) _)
        · exact h
      rw [hr] at hγ hvγ
      have hvγ' : c = r ∨ ltAtom N (.psi .IN .nil c) (.psi .IN .nil r) = true := by
        rcases hvγ with h | h
        · left
          simp only [psi.injEq, true_and] at h
          exact h.symm
        · exact Or.inr ((cmpA_lt_iff_ltAtom (N := N) rfl rfl).1 h)
      have hγn : (Term.psi .IN .nil r).size ≤ n := le_trans hγ.size_le hσn
      have hnb : ∀ c', Chain (.psi .IN .nil r) c' → FragS N c' →
          c'.size ≤ (Term.dag k T).size → Bl N (.psi .IN .nil c) c' = false := by
        intro c' hc' hc'f hc's
        by_cases he : c' = .psi .IN .nil r
        · subst he
          rcases hvγ' with rfl | h
          · simp [ltW, cmpA_root_self]
          · have := H.lin.asymm hv.1 ⟨rfl, hrf⟩ hvn hγn h
            simp only [Bl]
            rw [ltW_atoms N rfl rfl, this]
        · have hc'2 : L2S N c' := hc'.l2_of_ne (Ne.symm he) hc'f
          have hkey : KeyLtS N (.psi .IN .nil c) c' := by
            have h1 : KeyLtS N _ c' := hc'.keyLtS (Ne.symm he)
            rcases hvγ' with rfl | h
            · exact h1
            · exact ((keyLtS_sib hvf (Or.inl rfl)).2 h).chain_right hc'
          have := H.not_lt_of_key hc'2 hv (by omega) hvn hkey
          simp only [Bl]
          rw [ltW_atoms N hc'2.1.1 rfl, this]
      have hA : ∃ t ∈ Kset (Bl N (.psi .IN .nil c)) (.dag k T),
          cmpA (atomCmp N) c t ≠ .gt := by
        have hsub := Kset_chain (B := Bl N (.psi .IN .nil c)) hγ hσf hnb
        have hγB := hnb _ .refl hrf hγ.size_le
        rcases hvγ' with rfl | h
        · exact ⟨c, hsub c (by simp [Kset_psi_nil, hγB]), by simp [cmpA_root_self]⟩
        · obtain ⟨-, h1 | h1⟩ := (lt_sib_iff hvf (fun _ _ h ↦ by cases h)).1 h
          · exact ⟨r, hsub r (by simp [Kset_psi_nil, hγB]), by rw [h1.1]; simp⟩
          · obtain ⟨x, hx, t, ht, hct⟩ := kGe_iff.1 h1.2
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · simp [Kset] at ht
            · exact ⟨t, hsub t (by simp [Kset_psi_nil, hγB, ht]), hct⟩
      have hcn : c.size ≤ n := by simp only [size, FTerm.size] at hvn ⊢; omega
      have han : a.size ≤ n := by simp only [size, FTerm.size] at hqn ⊢; omega
      have hcf := hvf.psi_arg
      rcases hca : cmpA (atomCmp N) c a with _ | _ | _
      · -- c < a: K_q(c) is empty
        have hK0 : ∀ t, t ∉ Kset (Bl N (.psi (.dag k T) .nil a)) c := by
          intro t ht
          have := Kset_subset_of (Bl N .IN) (Bl N (.psi (.dag k T) .nil a)) hcf
            (fun w hw hwa hwB ↦ ?_) t ht
          · rw [Kset_IN_nil hcf] at this
            simp at this
          · have hwf : FragS N w := hcf.of_occNB hw
            have hws : w.size < (Term.psi .IN .nil c).size := by
              have := hw.size_le
              simp only [size, FTerm.size]
              omega
            rcases hwf.atom_cases hwa with rfl | rfl | ⟨e, rfl⟩ | h2
            · exact ltW_of_ltAtom rfl rfl (ltAtom_Omega_psiD N k T a)
            · simp [Bl, ltW, cmpA_root_self] at hwB
            · exact ltW_of_ltAtom rfl rfl (ltAtom_psiW_psiD N e k T a)
            · have hw2 : L2S N w := by
                rcases h2 with ⟨e, rfl⟩ | ⟨j, U, rfl⟩ | ⟨m', U, e, rfl⟩ <;>
                  exact ⟨⟨rfl, hwf⟩, rfl⟩
              refine ltW_of_ltAtom hw2.1.1 rfl (IH' _ hw2 hws ?_)
              have hwb : B2S N w := Or.inr hw2
              have hρ := hwb.chain_root
              rcases hwb.root with h0 | ⟨r', hr', hr'f⟩
              · refine Or.inl ?_
                rw [h0, rootS_psiD, hr]
                exact cmpA_zero_left (by simp)
              · refine Or.inl ?_
                rw [hr'] at hρ ⊢
                rw [rootS_psiD, hr]
                have hocc : OccF (Bl N .IN) .IN (.psi .IN .nil r') c :=
                  hρ.occF.trans hw.toF
                have h1 := H.cb hvf hvn hocc
                have hr'n : (Term.psi .IN .nil r').size ≤ n := by
                  have := hρ.size_le
                  omega
                have h2 : ltAtom N (.psi .IN .nil r') (.psi .IN .nil r) = true := by
                  rcases hvγ' with rfl | h
                  · exact h1
                  · exact H.lin.trans ⟨rfl, hr'f⟩ hv.1 ⟨rfl, hrf⟩ hr'n hvn hγn h1 h
                exact cmpA_lt_of N rfl rfl (by intro h; rw [h] at h2; simp at h2) h2
        have hkl : kLt (atomCmp N) (.psi (.dag k T) .nil a) [c] a = true :=
          kLt_iff.2 fun x hx t ht ↦ by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            subst hx
            exact absurd ht (hK0 t)
        simp [ltW, hca, hkl]
      · -- c = a
        have := (H.lin.cmp_eq_iff hcf ha hcn han).1 hca
        subst this
        obtain ⟨t, ht, hct⟩ := hA
        have hkg : kGe (atomCmp N) (.psi .IN .nil c) [.dag k T] c = true :=
          kGe_iff.2 ⟨_, by simp, t, ht, hct⟩
        simp [hkg]
      · -- a < c
        have hac : cmpA (atomCmp N) a c = .lt := by
          rw [H.lin.cmp_swap hcf ha hcn han, hca]
          rfl
        obtain ⟨t, ht, hct⟩ := hA
        have hkg : kGe (atomCmp N) (.psi .IN .nil c) [.dag k T, a] c = true :=
          kGe_iff.2 ⟨_, by simp, t, ht, hct⟩
        simp [ltW, hac, hkg]
    · -- v = U^{†j}
      have hU := hvf.dag_base
      rw [ltAtom_dag_psiD N hU.frag.marker_eq hTm a]
      by_cases hjk : j ≤ k - 1
      · have hlt : ltW (atomCmp N) U (.psi (.dag k T) .nil a) = true := by
          by_cases hU0 : U = .zero
          · subst hU0
            simp [ltW, cmpA_zero_left]
          · have hU2 := hU.l2 hU0
            exact ltW_of_ltAtom hU2.1.1 rfl
              (IH' U hU2 (by simp [size]) (hk.chain_left (Chain.dag .refl)))
        simp [hk0, hjk, hlt]
      · have hlow : ∀ t ∈ stepsS (.dag j U),
            ¬ StepLt N t (.P (k - 1) (.psi (.dag k T) .nil a)) := by
          intro t ht hst
          have h1 := B2S.steps_lvl (Or.inr hv) t ht
          have h2 := hst.lvl_le
          simp only [dlS, Step.lvl] at h1 h2
          omega
        have := (keyLtS_append_high (Or.inr hv) hT (by simp) (by simp) hlow).2 hk
        have hle : leW (atomCmp N) (.dag j U) T = true := by
          rcases this with h | h
          · rw [← h]
            simp [leW, cmpA_root_self]
          · have hT0 : T ≠ .zero := by
              rintro rfl
              exact not_keyLtS_zero h
            have hT2 := hT.l2 hT0
            exact leW_of_ltAtom rfl hT2.1.1
              ((H.pf hv hT2 hvn (by simp only [size] at hσn; omega)).2 h)
        have hjk' : k - 1 < j := by omega
        simp [hk0, hjk, hjk', hle]
    · -- v = ψ_{U^{†m'}}(c)
      have hσv := hvf.psiD_sub
      have hU := hσv.dag_base
      by_cases he : Term.dag m' U = .dag k T
      · simp only [dag.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        exact (keyLtS_sib hvf (Or.inr rfl)).1 hk
      · have hne : Term.psi (.dag m' U) .nil c ≠ .psi (.dag k T) .nil a := by
          intro h
          simp only [psi.injEq] at h
          exact he h.1
        rw [ltAtom_psiD_psiD N hU.frag.marker_eq c hTm a hne]
        have hS2 : L2S N (.dag m' U) := L2S.dag hσv
        have hSn : (Term.dag m' U).size < (Term.psi (.dag m' U) .nil c).size := by
          have := size_pos c
          simp only [size, FTerm.size]
          omega
        have hb : (Term.dag m' U != Term.dag k T) = true := by simpa using he
        by_cases hkS : KeyLtS N (.dag m' U) (.psi (.dag k T) .nil a)
        · have := ltW_of_ltAtom rfl rfl (IH' _ hS2 hSn hkS)
          simp [hb, this]
        · have hqS : KeyLtS N (.psi (.dag k T) .nil a) (.dag m' U) :=
            (H.keyTri (Or.inr hq2) (Or.inr hS2) hqn (by omega) (by simp)).resolve_right hkS
          obtain ⟨e, he1, he2⟩ := keyLtS_interval (Or.inr hq2) hvf
            (fun u w hu hw hs huw ↦ H.sibAsym hs (hu.frag_size (Or.inr hv)).1
              (hw.frag_size (Or.inr hq2)).1 (by have := hu.size_le; omega)
              (le_trans hw.size_le hqn) huw) hk hqS
          have hv'T : Chain (.psi (.dag m' U) .nil e) T := by
            cases he1 with
            | refl => exact absurd rfl he
            | psi h => exact h
          have hv'σ : Chain (.psi (.dag m' U) .nil e) (.dag k T) := .dag hv'T
          have h1 : ltAtom N (.psi (.dag m' U) .nil c) (.dag k T) = true := by
            refine (H.pf hv hσ2 hvn hσn).2 ?_
            rcases he2 with rfl | h
            · exact hv'σ.keyLtS (by simp)
            · exact ((keyLtS_sib hvf (Or.inr rfl)).2 h).chain_right hv'σ
          have h2 : ltAtom N (.dag k T) (.dag m' U) = true :=
            (H.pf hσ2 hS2 hσn (by omega)).2 (keyLtS_desc_sub hσv.1 hv'σ)
          have h1' := ltW_of_ltAtom rfl rfl h1
          have h2' := ltW_of_ltAtom rfl rfl h2
          simp [hb, h1', h2']

end Half

end Term

end PiNColl
