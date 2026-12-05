import PiNColl.Notation.PsiS.PF

/-!
# The fragment with ψ_S for †-terms S: the inner induction at length n + 1

From `Term.Full N n` and the four statements of the inner induction for the measure k, the four
statements for k + 1: the key characterization (`Term.Full.pf_step`), Sub1
(`Term.Full.s1_step`), Sub2 (`Term.Full.s2_step`) and transitivity (`Term.Full.tr_step`).
They give `Term.Full N (n + 1)` (`Term.Full.succ`) and `Term.Full N n` for every n
(`Term.full_all`).
-/

namespace PiNColl

namespace Term

section Inner

variable {N n k : ℕ}

theorem lt_of_Bl {δ y : Term} (hy : y.isAtom = true) (hδ : δ.isAtom = true)
    (h : Bl N δ y = true) : ltAtom N y δ = true := by
  rw [← ltW_atoms N hy hδ]
  exact h

theorem not_lt_of_Bl {δ y : Term} (hy : y.isAtom = true) (hδ : δ.isAtom = true)
    (h : Bl N δ y = false) : ltAtom N y δ = false := by
  rw [← ltW_atoms N hy hδ]
  exact h

theorem FragS.psi_sub_atom {σ a : Term} (h : FragS N (.psi σ .nil a)) : σ.isAtom = true := by
  obtain ⟨-, -, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨k, T, rfl, -, -, -⟩⟩ := h.psi_cases <;> rfl

theorem psi_ne_of_ne {σ c z : Term} (h : z ≠ c) : Term.psi σ .nil c ≠ .psi σ .nil z :=
  fun h' ↦ h (by simp only [psi.injEq] at h'; exact h'.2.2.symm)

/-- An atom w < σ that occurs in c through atoms not below σ is below β = ψ_σ(b), if
γ = ψ_σ(c) < ψ_σ(z) ⊑_F b. -/
theorem below_sub (IH : IkS N (n + 1) k) {σ c z b w : Term}
    (hγ : FragS N (.psi σ .nil c)) (hβ : FragS N (.psi σ .nil b))
    (hγm : (Term.psi σ .nil c).size ≤ n + 1) (hβm : (Term.psi σ .nil b).size ≤ n + 1)
    (hocc : OccF (Bl N σ) σ (.psi σ .nil z) b)
    (hlt : ltAtom N (.psi σ .nil c) (.psi σ .nil z) = true)
    (hk : (Term.psi σ .nil c).size + (Term.psi σ .nil b).size ≤ k)
    (hw : OccF (Bl N σ) σ w c) (hwa : w.isAtom = true) (hwσ : ltAtom N w σ = true) :
    ltAtom N w (.psi σ .nil b) = true := by
  have hc := hγ.psi_arg
  have hb := hβ.psi_arg
  have hwf : FragS N w := hc.of_occF hw
  have hwA : AtomS N w := ⟨hwa, hwf⟩
  have hws := hw.size_le
  have hzs := hocc.size_le
  have hzf : FragS N (.psi σ .nil z) := hb.of_occF hocc
  have hsib : ∀ e, OccF (Bl N σ) σ (.psi σ .nil e) c →
      ltAtom N (.psi σ .nil e) (.psi σ .nil b) = true := fun e he ↦ by
    have hes := he.size_le
    have h1 := IH.s1 hγ hzf hγm (by psz) he hlt (by psz)
    exact IH.s2 (hc.of_occF he) hβ (by psz) hβm hocc h1 (by psz)
  have hL2 : SubL2 σ → (σ = .IN ∨ L2S N σ) → ltAtom N w (.psi σ .nil b) = true :=
    fun hσ hvσ ↦ by
      have hβ2 := hσ.psi_l2 hβ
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
      have hσs : σ.size < (Term.psi σ .nil c).size := by psz
      refine (IH.pf hw2 hβ2 (by psz) hβm (by psz)).2
        (famKey hβ hσ hw2 ?_ fun e he ↦ hsib e (he.occF.trans hw))
      rcases hvσ with h | hσ2
      · exact Or.inl h
      · exact Or.inr ((IH.pf hw2 hσ2 (by psz) (by psz) (by psz)).1 hwσ)
  obtain ⟨-, -, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨j, T, rfl, hσf, -, -⟩⟩ := hγ.psi_cases
  · -- σ = Ω: w is a ψ_Ω-term
    have hΩ : AtomS N .Omega := ⟨rfl, trivial⟩
    have hγA : AtomS N (.psi .Omega .nil c) := ⟨rfl, hγ⟩
    have h3 := lvS_le_of_lt hwA hΩ hwσ
    have e1 : lvS (Term.psi .Omega .nil c) = 0 := rfl
    have e2 : lvS Term.Omega = 1 := rfl
    rcases Nat.lt_or_ge (lvS w) 1 with hl | hl
    · rcases lvS_eq_cases hwA hγA (by omega) with
        ⟨e, _, rfl, -⟩ | ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
      · exact hsib e hw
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
  intro σ y c b hγ hβ hγm hβm hocc hlt hμ
  have hc := hγ.psi_arg
  have hb := hβ.psi_arg
  have hok := H.subOK_psi hγ hγm
  have hys := hocc.size_le
  have hyf : FragS N (.psi σ .nil y) := hc.of_occF hocc
  have := size_pos σ
  have := size_pos c
  have := size_pos b
  have hcn : c.size ≤ n := by psz
  have hbn : b.size ≤ n := by psz
  obtain ⟨-, ⟨hcb, hK⟩ | ⟨hbc, hK⟩⟩ := (lt_sib_iff hγ hok).1 hlt
  · rcases Kset_reachF (H.reachHyp IH.pf hβ hβm (m0 := c.size) (by psz) hcn) hc le_rfl hocc with
      ⟨z, hz, hB, rfl | hz'⟩ | ⟨-, hy, hsub⟩
    · exact lt_of_Bl rfl rfl hB
    · have hzs := hz.size_le
      exact IH.s1 (hc.of_occF hz) hβ (by psz) hβm hz' (lt_of_Bl rfl rfl hB) (by psz)
    · have hK' := kLt_iff.1 hK
      have hyb : cmpA (atomCmp N) y b = .lt := hK' c (by simp) y hy
      refine (lt_sib_iff hyf hok).2 ⟨ne_of_cmp_lt hyb, Or.inl ⟨hyb, kLt_iff.2 fun x hx t ht ↦ ?_⟩⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx | hx <;> rw [hx] at ht
      · exact hK' σ (by simp) t ht
      · exact hK' c (by simp) t (hsub t ht)
  · obtain ⟨z, hz, hzB⟩ := H.w2 IH.pf hγ hβ hγm hβm (by psz) hbc hK
    have hzs := hz.size_le
    have hzf : FragS N (.psi σ .nil z) := hb.of_occF hz
    have hxt : ltAtom N (.psi σ .nil y) (.psi σ .nil z) = true := by
      by_cases hzc : z = c
      · rw [hzc]
        exact H.cb_succ hγ hγm hocc
      · have hγw : ltAtom N (.psi σ .nil c) (.psi σ .nil z) = true := by
          rcases H.sibTri ⟨σ, c, z, rfl, rfl⟩ hγ hzf hγm (by psz) (psi_ne_of_ne hzc) with h | h
          · exact h
          · rw [h] at hzB
            cases hzB
        exact IH.s1 hγ hzf hγm (by psz) hocc hγw (by psz)
    exact IH.s2 hyf hβ (by psz) hβm hz hxt (by psz)

theorem Full.s2_step (H : Full N n) (IH : IkS N (n + 1) k) : S2kS N (n + 1) (k + 1) := by
  intro σ c z b hγ hβ hγm hβm hocc hlt hμ
  have hc := hγ.psi_arg
  have hb := hβ.psi_arg
  have hok := H.subOK_psi hγ hγm
  have hσa := hγ.psi_sub_atom
  have hzs := hocc.size_le
  have hzf : FragS N (.psi σ .nil z) := hb.of_occF hocc
  have := size_pos σ
  have := size_pos c
  have := size_pos b
  have hcn : c.size ≤ n := by psz
  have hbn : b.size ≤ n := by psz
  have hasym : ltAtom N (.psi σ .nil z) (.psi σ .nil c) = false :=
    H.sibAsym ⟨σ, c, z, rfl, rfl⟩ hγ hzf hγm (by psz) hlt
  rcases hcmp : cmpA (atomCmp N) c b with _ | _ | _
  · refine (lt_sib_iff hγ hok).2 ⟨ne_of_cmp_lt hcmp, Or.inl ⟨hcmp, kLt_iff.2 fun x hx t ht ↦ ?_⟩⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | hx <;> rw [hx] at ht
    · rw [H.Kset_q_sub hβ hβm] at ht
      simp at ht
    · obtain ⟨htf, hts⟩ := frag_of_mem_KsetS _ hc ht
      obtain ⟨τ, hτ, hτB⟩ := occ_of_mem_KsetS _ hc ht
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
    refine (lt_sib_iff hγ hok).2 ⟨(ne_of_cmp_lt hbc).symm, Or.inr ⟨hbc, kGe_iff.2 ?_⟩⟩
    rcases Kset_reachF (H.reachHyp IH.pf hγ hγm (m0 := b.size) (by psz) hbn) hb le_rfl hocc with
      ⟨z', hz, hB, rfl | hz'⟩ | ⟨-, hy, hsub⟩
    · rw [lt_of_Bl rfl rfl hB] at hasym
      cases hasym
    · exfalso
      have hz's := hz.size_le
      have hv : FragS N (.psi σ .nil z') := hb.of_occF hz
      have hcv := IH.s2 hγ hv hγm (by psz) hz' hlt (by psz)
      rw [H.sibAsym ⟨σ, z', c, rfl, rfl⟩ hv hγ (by psz) hγm (lt_of_Bl rfl rfl hB)] at hcv
      cases hcv
    · obtain ⟨-, ⟨hcz, -⟩ | ⟨-, hK⟩⟩ := (lt_sib_iff hγ hok).1 hlt
      · exact ⟨b, by simp, z, hy, by rw [hcz]; simp⟩
      · obtain ⟨x, hx, t, ht, hct⟩ := kGe_iff.1 hK
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with hx | hx <;> rw [hx] at ht
        · rw [H.Kset_q_sub hγ hγm] at ht
          simp at ht
        · exact ⟨b, by simp, t, hsub t ht, hct⟩

/-- Transitivity for three ψ-terms with a common subscript. -/
theorem Full.tr_sib (H : Full N n) (IH : IkS N (n + 1) k) {σ c b a : Term}
    (hγ : FragS N (.psi σ .nil c)) (hβ : FragS N (.psi σ .nil b))
    (hα : FragS N (.psi σ .nil a)) (hγm : (Term.psi σ .nil c).size ≤ n + 1)
    (hβm : (Term.psi σ .nil b).size ≤ n + 1) (hαm : (Term.psi σ .nil a).size ≤ n + 1)
    (h1 : ltAtom N (.psi σ .nil c) (.psi σ .nil b) = true)
    (h2 : ltAtom N (.psi σ .nil b) (.psi σ .nil a) = true)
    (hμ : (Term.psi σ .nil c).size + (Term.psi σ .nil b).size + (Term.psi σ .nil a).size <
      k + 1) :
    ltAtom N (.psi σ .nil c) (.psi σ .nil a) = true := by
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
  obtain ⟨-, ⟨hcb, hK1⟩ | ⟨hbc, hK1⟩⟩ := (lt_sib_iff hγ hok).1 h1
  · obtain ⟨-, ⟨hba, hK2⟩ | ⟨hab, hK2⟩⟩ := (lt_sib_iff hβ hok).1 h2
    · -- both by the first clause
      have hca := H.lin.cmp_trans hc hb ha hcn hbn han hcb hba
      refine (lt_sib_iff hγ hok).2 ⟨ne_of_cmp_lt hca, Or.inl ⟨hca, kLt_iff.2 fun x hx t ht ↦ ?_⟩⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with hx | hx <;> rw [hx] at ht
      · rw [H.Kset_q_sub hα hαm] at ht
        simp at ht
      · have ht' : t ∈ Kset (Bl N (.psi σ .nil b)) c :=
          Kset_subset_of (B := Bl N (.psi σ .nil b)) (Bl N (.psi σ .nil a)) hc (fun v hv hva hB ↦ by
            have hvs := hv.size_le
            have hvf : FragS N v := hc.of_occNB hv
            have := IH.tr ⟨hva, hvf⟩ ⟨rfl, hβ⟩ ⟨rfl, hα⟩ (by psz) hβm hαm (lt_of_Bl hva rfl hB)
              h2 (by psz)
            rw [← ltW_atoms N hva rfl] at this
            exact this) t ht
        obtain ⟨htf, hts⟩ := frag_of_mem_KsetS _ hc ht'
        have htb := kLt_iff.1 hK1 c (by simp) t ht'
        exact H.lin.cmp_trans htf hb ha (by omega) hbn han htb hba
    · -- β < α by the second clause: β ≤ ψ_σ(p) ⊑_F a
      obtain ⟨p, hpo, hpB⟩ := H.w2 IH.pf hβ hα hβm hαm (by psz) hab hK2
      have hps := hpo.size_le
      have hpf : FragS N (.psi σ .nil p) := ha.of_occF hpo
      have hγp : ltAtom N (.psi σ .nil c) (.psi σ .nil p) = true := by
        by_cases hpb : p = b
        · rw [hpb]
          exact h1
        · rcases H.sibTri ⟨σ, b, p, rfl, rfl⟩ hβ hpf hβm (by psz) (psi_ne_of_ne hpb) with h | h
          · exact IH.tr ⟨rfl, hγ⟩ ⟨rfl, hβ⟩ ⟨rfl, hpf⟩ hγm hβm (by psz) h1 h (by psz)
          · rw [h] at hpB
            cases hpB
      exact IH.s2 hγ hα hγm hαm hpo hγp (by psz)
  · -- γ < β by the second clause: γ ≤ ψ_σ(p) ⊑_F b
    obtain ⟨p, hpo, hpB⟩ := H.w2 IH.pf hγ hβ hγm hβm (by psz) hbc hK1
    have hps := hpo.size_le
    have hpf : FragS N (.psi σ .nil p) := hb.of_occF hpo
    have hpα := IH.s1 hβ hα hβm hαm hpo h2 (by psz)
    by_cases hpc : p = c
    · rw [← hpc]
      exact hpα
    · rcases H.sibTri ⟨σ, c, p, rfl, rfl⟩ hγ hpf hγm (by psz) (psi_ne_of_ne hpc) with h | h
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
  · obtain ⟨⟨σ, c, b, rfl, rfl⟩, ⟨σ', b', a, hbb, rfl⟩⟩ := hs
    simp only [psi.injEq] at hbb
    obtain ⟨rfl, -, rfl⟩ := hbb
    exact H.tr_sib IH hx.2 hy.2 hz.2 hxm hym hzm h1 h2 hμ
  have hxy : lvS x = lvS y := by omega
  have hyz : lvS y = lvS z := by omega
  rcases lvS_eq_cases hx hy hxy with ⟨c, b, rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hx2, hy2⟩
  · exfalso
    rcases lvS_eq_cases hy hz hyz with ⟨_, a, -, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · exact hs ⟨⟨_, _, _, rfl, rfl⟩, ⟨_, _, _, rfl, rfl⟩⟩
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
      obtain ⟨_, _, _, rfl, -⟩ := huv
      rfl
    have hva : v.isAtom = true := by
      obtain ⟨_, _, _, rfl, -⟩ := hvw
      rfl
    have hwa : w.isAtom = true := by
      obtain ⟨_, _, _, -, rfl⟩ := hvw
      rfl
    exact IH.tr ⟨hua, (hu.frag_size hx2.b2).1⟩ ⟨hva, (hv.frag_size hy2.b2).1⟩
      ⟨hwa, (hw.frag_size hz2.b2).1⟩ (by omega) (by omega) (by omega) l1 l2 hsum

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
        · exact (H.keyAsym hx2.b2 hy2.b2 hxm hym h (e2.1 h')).elim
      · rw [e2.2 h]
        cases h' : ltAtom N x y
        · rfl
        · exact (H.keyAsym hy2.b2 hx2.b2 hym hxm h (e1.1 h')).elim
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

theorem full_zero (N : ℕ) : Full N 0 where
  lin :=
    { tri := fun {x} _ _ hxm _ _ ↦ absurd hxm (by have := size_pos x; omega)
      trans := fun {x} _ _ _ hxm _ _ _ _ ↦ absurd hxm (by have := size_pos x; omega) }
  pf := fun {x} _ _ hxm _ ↦ absurd hxm (by have := size_pos x; omega)
  cb := fun {σ a} _ hqn _ ↦ absurd hqn (by have := size_pos (Term.psi σ .nil a); omega)

/-- Everything at every length. -/
theorem full_all (N : ℕ) : ∀ n, Full N n
  | 0 => full_zero N
  | n + 1 => (full_all N n).succ

end Inner

end Term

end PiNColl
