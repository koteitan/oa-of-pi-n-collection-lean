import PiNColl.Notation.PsiF.PF

/-!
# The fragment with ψ_S^f for †-terms S: the inner induction at length n + 1

From `Term.F4.Full N n` and the four statements of the inner induction for the measure k, the
four statements for k + 1: the key characterization (`Term.F4.Full.pf_step`), Sub1
(`Term.F4.Full.s1_step`), Sub2 (`Term.F4.Full.s2_step`) and transitivity
(`Term.F4.Full.tr_step`). They give `Term.F4.Full N (n + 1)` (`Term.F4.Full.succ`) and
`Term.F4.Full N n` for every n (`Term.F4.full_all`).

For three ψ-terms with a common subscript, transitivity also covers a common argument: there the
order is f <^0_lx g (`Term.F4.Full.sib_lt_iff`), which is transitive (`Term.F4.LexF.trans`).
-/

namespace PiNColl

namespace Term

namespace F4

section Inner

variable {N n k : ℕ}

theorem FragS.psi_sub_atom {σ a : Term} {f : FTerm} (h : FragS N (.psi σ f a)) :
    σ.isAtom = true := by
  obtain ⟨-, -, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨k, T, rfl, -, -, -⟩⟩ := h.psi_cases <;> rfl

theorem psi_ne_of_ne {σ c z : Term} {f h : FTerm} (hz : z ≠ c) :
    Term.psi σ f c ≠ .psi σ h z :=
  fun h' ↦ hz (by simp only [psi.injEq] at h'; exact h'.2.2.symm)

/-- An atom w < σ that occurs in c through atoms not below σ is below β = ψ_σ^g(b), if
γ = ψ_σ^f(c) < ψ_σ^h(z) ⊑_F b. -/
theorem below_sub (IH : IkS N (n + 1) k) {σ c z b w : Term} {f h g : FTerm}
    (hγ : FragS N (.psi σ f c)) (hβ : FragS N (.psi σ g b))
    (hγm : (Term.psi σ f c).size ≤ n + 1) (hβm : (Term.psi σ g b).size ≤ n + 1)
    (hocc : OccF (Bl N σ) σ (.psi σ h z) b)
    (hlt : ltAtom N (.psi σ f c) (.psi σ h z) = true)
    (hk : (Term.psi σ f c).size + (Term.psi σ g b).size ≤ k)
    (hw : OccF (Bl N σ) σ w c) (hwa : w.isAtom = true) (hwσ : ltAtom N w σ = true) :
    ltAtom N w (.psi σ g b) = true := by
  have hc := hγ.psi_arg
  have hb := hβ.psi_arg
  have hwf : FragS N w := hc.of_occF hw
  have hwA : AtomS N w := ⟨hwa, hwf⟩
  have hws := hw.size_le
  have hzs := hocc.size_le
  have hzf : FragS N (.psi σ h z) := hb.of_occF hocc
  have hsib : ∀ h' e, OccF (Bl N σ) σ (.psi σ h' e) c →
      ltAtom N (.psi σ h' e) (.psi σ g b) = true := fun h' e he ↦ by
    have hes := he.size_le
    have h1 := IH.s1 hγ hzf hγm (by psz) he hlt (by psz)
    exact IH.s2 (hc.of_occF he) hβ (by psz) hβm hocc h1 (by psz)
  have hL2 : SubL2 σ → (σ = .IN ∨ L2S N σ) → ltAtom N w (.psi σ g b) = true :=
    fun hσ hvσ ↦ by
      have hβ2 := psi_l2 hσ hβ
      rcases Nat.lt_or_ge (lvS w) 2 with hl | hl
      · exact (lt_of_lvS hwA hβ2.1 (by rw [hβ2.2]; exact hl)).1
      have hw2 : L2S N w := by
        refine ⟨hwA, ?_⟩
        rcases hvσ with rfl | hσ2
        · have hIN : AtomS N .IN := ⟨rfl, trivial⟩
          have h3 := lvS_le_of_lt hwA hIN hwσ
          by_contra hne
          have e : lvS Term.IN = 3 := rfl
          have h4 : lvS w = lvS .IN := by omega
          rcases lvS_eq_cases hwA hIN h4 with ⟨_, _, -, h⟩ | ⟨-, h⟩ | ⟨rfl, -⟩ | ⟨-, h⟩
          · cases h
          · cases h
          · simp at hwσ
          · exact absurd h.2 (by simp [lvS])
        · have h3 := lvS_le_of_lt hwA hσ2.1 hwσ
          rw [hσ2.2] at h3
          omega
      have hσs : σ.size < (Term.psi σ f c).size := by psz
      refine (IH.pf hw2 hβ2 (by psz) hβm (by psz)).2
        (famKey hβ hσ hw2 ?_ fun h' e he ↦ hsib h' e (he.occF.trans hw))
      rcases hvσ with h | hσ2
      · exact Or.inl h
      · exact Or.inr ((IH.pf hw2 hσ2 (by psz) (by psz) (by psz)).1 hwσ)
  obtain ⟨-, -, ⟨rfl, rfl, -⟩ | ⟨rfl, -⟩ | ⟨j, T, rfl, hσf, -, -⟩⟩ := hγ.psi_cases
  · -- σ = Ω: w is a ψ_Ω-term
    have hΩ : AtomS N .Omega := ⟨rfl, trivial⟩
    have hγA : AtomS N (.psi .Omega .nil c) := ⟨rfl, hγ⟩
    have h3 := lvS_le_of_lt hwA hΩ hwσ
    have e1 : lvS (Term.psi .Omega .nil c) = 0 := rfl
    have e2 : lvS Term.Omega = 1 := rfl
    rcases Nat.lt_or_ge (lvS w) 1 with hl | hl
    · rcases lvS_eq_cases hwA hγA (by omega) with
        ⟨e, _, rfl, -⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
      · exact hsib .nil e hw
      · cases h
      · cases h
      · exact absurd h.2 (by simp [lvS])
    · rcases lvS_eq_cases hwA hΩ (by omega) with
        ⟨_, _, -, h⟩ | ⟨rfl, -⟩ | ⟨-, h⟩ | ⟨-, h⟩
      · cases h
      · simp at hwσ
      · cases h
      · exact absurd h.2 (by simp [lvS])
  · exact hL2 (Or.inl rfl) (Or.inl rfl)
  · exact hL2 (Or.inr rfl) (Or.inr (L2S.dag hσf))

theorem Full.s1_step (H : Full N n) (IH : IkS N (n + 1) k) : S1kS N (n + 1) (k + 1) := by
  intro σ y c b h f g hγ hβ hγm hβm hocc hlt hμ
  have hc := hγ.psi_arg
  have hb := hβ.psi_arg
  have hok := H.subOK_psi hγ hγm
  have hys := hocc.size_le
  have hyf : FragS N (.psi σ h y) := hc.of_occF hocc
  have := size_pos σ
  have := size_pos c
  have := size_pos b
  have hcn : c.size ≤ n := by psz
  have hbn : b.size ≤ n := by psz
  by_cases hcb : c = b
  · subst hcb
    exact H.cb_succ hβ hβm hocc
  rcases (lt_sib_iff_ne hγ hβ hok hcb).1 hlt with ⟨-, hK⟩ | ⟨hbc, hK⟩
  · rcases Kset_reachF (H.reachHyp IH.pf hβ hβm (m0 := c.size) (by psz) hcn) hc le_rfl hocc with
      ⟨g', z, hz, hB, ⟨rfl, rfl⟩ | hz'⟩ | ⟨-, hy, hsub⟩
    · exact lt_of_Bl rfl rfl hB
    · have hzs := hz.size_le
      exact IH.s1 (hc.of_occF hz) hβ (by psz) hβm hz' (lt_of_Bl rfl rfl hB) (by psz)
    · have hK' := kLt_iff.1 hK
      have hyb : cmpA (atomCmp N) y b = .lt := hK' c (by simp) y hy
      refine (lt_sib_iff_ne hyf hβ hok (ne_of_cmp_lt hyb)).2
        (Or.inl ⟨hyb, kLt_iff.2 fun x hx t ht ↦ ?_⟩)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx | hx <;> rw [hx] at ht
      · exact hK' σ (by simp) t ht
      · exact hK' c (by simp) t (hsub t ht)
  · obtain ⟨h'', z, hz, hzB⟩ := H.w2 IH.pf hγ hβ hγm hβm (by psz) hbc hK
    have hzs := hz.size_le
    have hzf : FragS N (.psi σ h'' z) := hb.of_occF hz
    have hxt : ltAtom N (.psi σ h y) (.psi σ h'' z) = true := by
      by_cases hzc : z = c
      · subst hzc
        exact H.cb_succ hzf (by psz) hocc
      · have hγw : ltAtom N (.psi σ f c) (.psi σ h'' z) = true := by
          rcases H.sibTri ⟨σ, f, c, h'', z, rfl, rfl⟩ hγ hzf hγm (by psz)
            (psi_ne_of_ne hzc) with h1 | h1
          · exact h1
          · rw [h1] at hzB
            cases hzB
        exact IH.s1 hγ hzf hγm (by psz) hocc hγw (by psz)
    exact IH.s2 hyf hβ (by psz) hβm hz hxt (by psz)

theorem Full.s2_step (H : Full N n) (IH : IkS N (n + 1) k) : S2kS N (n + 1) (k + 1) := by
  intro σ c z b f h g hγ hβ hγm hβm hocc hlt hμ
  have hc := hγ.psi_arg
  have hb := hβ.psi_arg
  have hok := H.subOK_psi hγ hγm
  have hσa := hγ.psi_sub_atom
  have hzs := hocc.size_le
  have hzf : FragS N (.psi σ h z) := hb.of_occF hocc
  have := size_pos σ
  have := size_pos c
  have := size_pos b
  have hcn : c.size ≤ n := by psz
  have hbn : b.size ≤ n := by psz
  have hasym : ltAtom N (.psi σ h z) (.psi σ f c) = false :=
    H.sibAsym1 ⟨σ, f, c, h, z, rfl, rfl⟩ hγ hzf hγm (by psz) hlt
  rcases hcmp : cmpA (atomCmp N) c b with _ | _ | _
  · refine (lt_sib_iff_ne hγ hβ hok (ne_of_cmp_lt hcmp)).2
      (Or.inl ⟨hcmp, kLt_iff.2 fun x hx t ht ↦ ?_⟩)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | hx <;> rw [hx] at ht
    · rw [H.Kset_q_sub hβ hβm] at ht
      simp at ht
    · obtain ⟨htf, hts⟩ := frag_of_mem_KsetS _ hc ht
      obtain ⟨τ, g', hτ, hτB⟩ := occ_of_mem_KsetS _ hc ht
      rcases OccNB.split (Bl N σ) rfl hτB hτ with ⟨h1, h2⟩ | ⟨w, hw, hwa, hwσ, hwB⟩
      · have htc := Kset_sib_lt hγ t (mem_Kset_of_occNB h1 hc h2)
        exact H.lin.cmp_trans htf hc hb (by omega) hcn hbn htc hcmp
      · exfalso
        have h3 := below_sub IH hγ hβ hγm hβm hocc hlt (by psz) hw.toF hwa
          (lt_of_Bl hwa hσa hwσ)
        rw [not_lt_of_Bl hwa rfl hwB] at h3
        cases h3
  · exfalso
    have hcb := (H.lin.cmp_eq_iff hc hb hcn hbn).1 hcmp
    subst hcb
    rw [H.cb_succ hγ hγm hocc] at hasym
    cases hasym
  · have hbc : cmpA (atomCmp N) b c = .lt := by
      rw [H.lin.cmp_swap hc hb hcn hbn, hcmp]
      rfl
    refine (lt_sib_iff_ne hγ hβ hok (ne_of_cmp_lt hbc).symm).2 (Or.inr ⟨hbc, kGe_iff.2 ?_⟩)
    rcases Kset_reachF (H.reachHyp IH.pf hγ hγm (m0 := b.size) (by psz) hbn) hb le_rfl hocc with
      ⟨g', z', hz, hB, ⟨rfl, rfl⟩ | hz'⟩ | ⟨-, hy, hsub⟩
    · rw [lt_of_Bl rfl rfl hB] at hasym
      cases hasym
    · exfalso
      have hz's := hz.size_le
      have hv : FragS N (.psi σ g' z') := hb.of_occF hz
      have hcv := IH.s2 hγ hv hγm (by psz) hz' hlt (by psz)
      rw [H.sibAsym1 ⟨σ, g', z', f, c, rfl, rfl⟩ hv hγ (by psz) hγm (lt_of_Bl rfl rfl hB)] at hcv
      cases hcv
    · by_cases hzc : z = c
      · exact ⟨b, by simp, z, hy, by rw [hzc]; simp [cmpA_root_self]⟩
      rcases (lt_sib_iff_ne hγ hzf hok (Ne.symm hzc)).1 hlt with ⟨hcz, -⟩ | ⟨-, hK⟩
      · exact ⟨b, by simp, z, hy, by rw [hcz]; simp⟩
      · obtain ⟨x, hx, t, ht, hct⟩ := kGe_iff.1 hK
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with hx | hx <;> rw [hx] at ht
        · rw [H.Kset_q_sub hγ hγm] at ht
          simp at ht
        · exact ⟨b, by simp, t, hsub t ht, hct⟩

/-- Transitivity for three ψ-terms with a common subscript. -/
theorem Full.tr_sib (H : Full N n) (IH : IkS N (n + 1) k) {σ c b a : Term} {f1 f2 f3 : FTerm}
    (hγ : FragS N (.psi σ f1 c)) (hβ : FragS N (.psi σ f2 b))
    (hα : FragS N (.psi σ f3 a)) (hγm : (Term.psi σ f1 c).size ≤ n + 1)
    (hβm : (Term.psi σ f2 b).size ≤ n + 1) (hαm : (Term.psi σ f3 a).size ≤ n + 1)
    (h1 : ltAtom N (.psi σ f1 c) (.psi σ f2 b) = true)
    (h2 : ltAtom N (.psi σ f2 b) (.psi σ f3 a) = true)
    (hμ : (Term.psi σ f1 c).size + (Term.psi σ f2 b).size + (Term.psi σ f3 a).size <
      k + 1) :
    ltAtom N (.psi σ f1 c) (.psi σ f3 a) = true := by
  have hc := hγ.psi_arg
  have hb := hβ.psi_arg
  have ha := hα.psi_arg
  have hok := H.subOK_psi hγ hγm
  have := size_pos σ
  have := size_pos c
  have := size_pos b
  have := size_pos a
  have hcn : c.size ≤ n := by psz
  have hbn : b.size ≤ n := by psz
  have han : a.size ≤ n := by psz
  have hne1 : Term.psi σ f1 c ≠ .psi σ f2 b := fun e ↦ by rw [e] at h1; simp at h1
  have hne2 : Term.psi σ f2 b ≠ .psi σ f3 a := fun e ↦ by rw [e] at h2; simp at h2
  -- β < α by the second clause: β ≤ ψ_σ^h(p) ⊑_F a
  have case2 : cmpA (atomCmp N) a b = .lt →
      kGe (atomCmp N) (.psi σ f2 b) [σ, a] b = true →
      ltAtom N (.psi σ f1 c) (.psi σ f3 a) = true := fun hab hK2 ↦ by
    obtain ⟨h', p, hpo, hpB⟩ := H.w2 IH.pf hβ hα hβm hαm (by psz) hab hK2
    have hps := hpo.size_le
    have hpf : FragS N (.psi σ h' p) := ha.of_occF hpo
    have hγp : ltAtom N (.psi σ f1 c) (.psi σ h' p) = true := by
      by_cases hpb : Term.psi σ h' p = .psi σ f2 b
      · rw [hpb]
        exact h1
      · rcases H.sibTri ⟨σ, f2, b, h', p, rfl, rfl⟩ hβ hpf hβm (by psz) (Ne.symm hpb)
          with h | h
        · exact IH.tr ⟨rfl, hγ⟩ ⟨rfl, hβ⟩ ⟨rfl, hpf⟩ hγm hβm (by psz) h1 h (by psz)
        · rw [h] at hpB
          cases hpB
    exact IH.s2 hγ hα hγm hαm hpo hγp (by psz)
  -- K_α(c) ⊆ K_β(c), since β < α
  have hKsub : ∀ t ∈ Kset (Bl N (.psi σ f3 a)) c, t ∈ Kset (Bl N (.psi σ f2 b)) c :=
    Kset_subset_of (B := Bl N (.psi σ f2 b)) (Bl N (.psi σ f3 a)) hc (fun v hv hva hB ↦ by
      have hvs := hv.size_le
      have hvf : FragS N v := hc.of_occNB hv
      have := IH.tr ⟨hva, hvf⟩ ⟨rfl, hβ⟩ ⟨rfl, hα⟩ (by psz) hβm hαm (lt_of_Bl hva rfl hB)
        h2 (by psz)
      rw [← ltW_atoms N hva rfl] at this
      exact this)
  rcases (H.sib_lt_iff hγ hβ hγm hβm hne1).1 h1 with
    ⟨rfl, hl1⟩ | ⟨hcb0, ⟨hcb, hK1⟩ | ⟨hbc, hK1⟩⟩
  · -- c = b and f1 <lx f2
    rcases (H.sib_lt_iff hβ hα hβm hαm hne2).1 h2 with
      ⟨rfl, hl2⟩ | ⟨hba0, ⟨hba, hK2⟩ | ⟨hab, hK2⟩⟩
    · exact H.sib_lt_of_lex hγ hα hγm hαm
        (LexF.trans H.lin (hγ.fokn hγm) (hβ.fokn hβm) (hα.fokn hαm) hl1 hl2)
    · exact (lt_sib_iff_ne hγ hα hok hba0).2 (Or.inl ⟨hba, hK2⟩)
    · exact case2 hab hK2
  · -- γ < β by the first clause
    have hKca : ∀ t ∈ Kset (Bl N (.psi σ f3 a)) c, cmpA (atomCmp N) t b = .lt :=
      fun t ht ↦ kLt_iff.1 hK1 c (by simp) t (hKsub t ht)
    have hKl : (∀ t ∈ Kset (Bl N (.psi σ f3 a)) c, cmpA (atomCmp N) t b = .lt →
          cmpA (atomCmp N) t a = .lt) →
        cmpA (atomCmp N) c a = .lt → ltAtom N (.psi σ f1 c) (.psi σ f3 a) = true :=
      fun hba' hca ↦ by
        refine (lt_sib_iff_ne hγ hα hok (ne_of_cmp_lt hca)).2
          (Or.inl ⟨hca, kLt_iff.2 fun x hx t ht ↦ ?_⟩)
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with hx | hx <;> rw [hx] at ht
        · rw [H.Kset_q_sub hα hαm] at ht
          simp at ht
        · exact hba' t ht (hKca t ht)
    rcases (H.sib_lt_iff hβ hα hβm hαm hne2).1 h2 with
      ⟨rfl, hl2⟩ | ⟨hba0, ⟨hba, hK2⟩ | ⟨hab, hK2⟩⟩
    · exact hKl (fun _ _ ht ↦ ht) hcb
    · refine hKl (fun t ht htb ↦ ?_) (H.lin.cmp_trans hc hb ha hcn hbn han hcb hba)
      obtain ⟨htf, hts⟩ := frag_of_mem_KsetS _ hc (hKsub t ht)
      exact H.lin.cmp_trans htf hb ha (by omega) hbn han htb hba
    · exact case2 hab hK2
  · -- γ < β by the second clause: γ ≤ ψ_σ^h(p) ⊑_F b
    obtain ⟨h', p, hpo, hpB⟩ := H.w2 IH.pf hγ hβ hγm hβm (by psz) hbc hK1
    have hps := hpo.size_le
    have hpf : FragS N (.psi σ h' p) := hb.of_occF hpo
    have hpα := IH.s1 hβ hα hβm hαm hpo h2 (by psz)
    by_cases hpc : Term.psi σ h' p = .psi σ f1 c
    · rw [← hpc]
      exact hpα
    · rcases H.sibTri ⟨σ, f1, c, h', p, rfl, rfl⟩ hγ hpf hγm (by psz) (Ne.symm hpc) with h | h
      · exact IH.tr ⟨rfl, hγ⟩ ⟨rfl, hpf⟩ ⟨rfl, hα⟩ hγm (by psz) hαm h hpα (by psz)
      · rw [h] at hpB
        cases hpB

theorem Full.tr_step (H : Full N n) (IH : IkS N (n + 1) k) : TrkS N (n + 1) (k + 1) := by
  intro x y z hx hy hz hxm hym hzm h1 h2 hμ
  have l1 := lvS_le_of_lt hx hy h1
  have l2 := lvS_le_of_lt hy hz h2
  rcases Nat.lt_or_ge (lvS x) (lvS z) with hl | hl
  · exact (lt_of_lvS hx hz hl).1
  by_cases hs : Sib x y ∧ Sib y z
  · obtain ⟨⟨σ, f1, c, f2, b, rfl, rfl⟩, ⟨σ', f2', b', f3, a, hbb, rfl⟩⟩ := hs
    simp only [psi.injEq] at hbb
    obtain ⟨rfl, rfl, rfl⟩ := hbb
    exact H.tr_sib IH hx.2 hy.2 hz.2 hxm hym hzm h1 h2 hμ
  have hxy : lvS x = lvS y := by omega
  have hyz : lvS y = lvS z := by omega
  rcases lvS_eq_cases hx hy hxy with ⟨c, b, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hx2, hy2⟩
  · exfalso
    rcases lvS_eq_cases hy hz hyz with ⟨_, a, -, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact hs ⟨⟨_, _, _, _, _, rfl, rfl⟩, ⟨_, _, _, _, _, rfl, rfl⟩⟩
    · cases h
    · cases h
    · exact absurd h.2 (by simp [lvS])
  · simp at h1
  · simp at h1
  · have hz2 : L2S N z := ⟨hz, by rw [← hyz, hy2.2]⟩
    have := size_pos x
    have := size_pos y
    have := size_pos z
    have hk1 := (IH.pf hx2 hy2 hxm hym (by omega)).1 h1
    have hk2 := (IH.pf hy2 hz2 hym hzm (by omega)).1 h2
    refine (IH.pf hx2 hz2 hxm hzm (by omega)).2
      (keyLtS_trans hx2.b2 hy2.b2 hz2.b2 (fun u v w hu hv hw huv hvw l1 l2 ↦ ?_) hk1 hk2)
    have hus := hu.size_le
    have hvs := hv.size_le
    have hws := hw.size_le
    have hsum : u.size + v.size + w.size < k := by
      by_contra hge
      have hux : u = x := hu.eq_of_size (by omega)
      have hvy : v = y := hv.eq_of_size (by omega)
      have hwz : w = z := hw.eq_of_size (by omega)
      subst hux hvy hwz
      exact hs ⟨huv, hvw⟩
    have hua : u.isAtom = true := by
      obtain ⟨_, _, _, _, _, rfl, -⟩ := huv
      rfl
    have hva : v.isAtom = true := by
      obtain ⟨_, _, _, _, _, rfl, -⟩ := hvw
      rfl
    have hwa : w.isAtom = true := by
      obtain ⟨_, _, _, _, _, -, rfl⟩ := hvw
      rfl
    exact IH.tr ⟨hua, (Chain.frag_size hu hx2.b2).1⟩ ⟨hva, (Chain.frag_size hv hy2.b2).1⟩
      ⟨hwa, (Chain.frag_size hw hz2.b2).1⟩ (by omega) (by omega) (by omega) l1 l2 hsum

/-- The inner induction at length n + 1. -/
theorem Full.ik_all (H : Full N n) : ∀ k, IkS N (n + 1) k
  | 0 => ⟨fun _ _ _ _ h ↦ absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ _ _ h ↦ absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ _ _ h ↦ absurd h (Nat.not_lt_zero _),
      fun _ _ _ _ _ _ _ _ h ↦ absurd h (Nat.not_lt_zero _)⟩
  | k + 1 =>
    have IH := H.ik_all k
    ⟨H.pf_step IH, H.s1_step IH, H.s2_step IH, H.tr_step IH⟩

/-- Trichotomy at length n + 1. -/
theorem Full.tri_succ (H : Full N n) {x y : Term} (hx : AtomS N x) (hy : AtomS N y)
    (hxm : x.size ≤ n + 1) (hym : y.size ≤ n + 1) (hne : x ≠ y) :
    ltAtom N y x = !ltAtom N x y := by
  rcases Nat.lt_trichotomy (lvS x) (lvS y) with hl | hl | hl
  · rw [(lt_of_lvS hx hy hl).1, (lt_of_lvS hx hy hl).2]
    rfl
  · rcases lvS_eq_cases hx hy hl with ⟨c, b, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hx2, hy2⟩
    · exact H.lin.triSib hx.2 hy.2 hxm hym (fun h ↦ hne (h ▸ rfl)) (H.subOK_psi hx.2 hxm)
    · exact absurd rfl hne
    · exact absurd rfl hne
    · have hPF : PFk N (n + 1) (x.size + y.size + 1) := (H.ik_all _).pf
      have e1 := hPF hx2 hy2 hxm hym (by omega)
      have e2 := hPF hy2 hx2 hym hxm (by omega)
      rcases H.keyTri hx2.b2 hy2.b2 hxm hym hne with h | h
      · rw [e1.2 h]
        cases h' : ltAtom N y x
        · rfl
        · exact (H.keyAsym1 hx2.b2 hy2.b2 hxm hym h (e2.1 h')).elim
      · rw [e2.2 h]
        cases h' : ltAtom N x y
        · rfl
        · exact (H.keyAsym1 hy2.b2 hx2.b2 hym hxm h (e1.1 h')).elim
  · rw [(lt_of_lvS hy hx hl).1, (lt_of_lvS hy hx hl).2]
    rfl

/-- The outer step: everything at length n + 1. -/
theorem Full.succ (H : Full N n) : Full N (n + 1) where
  lin :=
    { tri := H.tri_succ
      trans := fun hx hy hz hxm hym hzm h1 h2 ↦
        (H.ik_all _).tr hx hy hz hxm hym hzm h1 h2 (Nat.lt_succ_self _) }
  pf := fun hx hy hxm hym ↦ (H.ik_all _).pf hx hy hxm hym (Nat.lt_succ_self _)
  cb := H.cb_succ
  kf := H.kf_succ

theorem full_zero (N : ℕ) : Full N 0 where
  lin :=
    { tri := fun {x} _ _ hxm _ _ ↦ absurd hxm (by have := size_pos x; omega)
      trans := fun {x} _ _ _ hxm _ _ _ _ ↦ absurd hxm (by have := size_pos x; omega) }
  pf := fun {x} _ _ hxm _ ↦ absurd hxm (by have := size_pos x; omega)
  cb := fun _ hqn _ ↦ by simp only [size] at hqn; omega
  kf := fun {x} _ hxn ↦ absurd hxn (by have := size_pos x; omega)

/-- Everything at every length. -/
theorem full_all (N : ℕ) : ∀ n, Full N n
  | 0 => full_zero N
  | n + 1 => (full_all N n).succ

end Inner

end F4

end Term

end PiNColl
