import PiNColl.Notation.PsiS.Half

/-!
# The fragment with ψ_S for †-terms S: ψ_σ(e) ⊑_F a is below ψ_σ(a) at length n + 1

From `Term.Full N n`: for q = ψ_σ(a) of length at most n + 1 and ψ_σ(e) ⊑_F a,
ψ_σ(e) < q (`Term.Full.cb_succ`). The proof is by induction on the length of ψ_σ(e):

* a < e: no atom on the way from ψ_σ(e) to a is below ψ_σ(e), so e ∈ K_{ψ_σ(e)}(a)
  (case 5(c));
* e < a: K_q(e) ⊆ K_σ(e) < e < a, and K_q(σ) is empty (case 5(b)).
-/

namespace PiNColl

namespace Term

section CB

variable {N n : ℕ}

/-- An atom d with ψ_σ(e) ⊑_F d is ψ_σ(e) or above it. -/
theorem Full.occF_above (H : Full N n) {σ e : Term} (hσn : σ.size ≤ n)
    (hσa : σ.isAtom = true) {d : Term} (h : OccF (Bl N σ) σ (.psi σ .nil e) d)
    (hd : FragS N d) (hdn : d.size ≤ n) (hda : d.isAtom = true) :
    d = .psi σ .nil e ∨ ltAtom N (.psi σ .nil e) d = true := by
  induction h with
  | refl => exact Or.inl rfl
  | addL _ _ => simp [isAtom] at hda
  | addR _ _ => simp [isAtom] at hda
  | phiL _ _ => simp [isAtom] at hda
  | phiR _ _ => simp [isAtom] at hda
  | sib h _ =>
    obtain ⟨rfl, -, -⟩ := hd.psi_cases
    exact Or.inr (H.cb hd hdn h)
  | @hsub τ f c hb h _ =>
    right
    have hzf : FragS N (.psi σ .nil e) := hd.of_occF (OccF.hsub hb h)
    have hzs : (Term.psi σ .nil e).size ≤ n := by
      have := h.size_le
      have := size_pos c
      simp only [size] at hdn
      omega
    have hσA : AtomS N σ := ⟨hσa, hzf.psi_sub⟩
    have hσd : ltAtom N (.psi τ f c) σ = false := by rw [← ltW_atoms N rfl hσa]; exact hb
    rcases H.lin.eq_or_lt ⟨rfl, hd⟩ hσA hdn hσn hσd with h1 | h1
    · rw [h1]; exact ltAtom_psi_sub N σ .nil e
    · exact H.lin.trans ⟨rfl, hzf⟩ hσA ⟨rfl, hd⟩ hzs hσn hdn (ltAtom_psi_sub N σ .nil e) h1
  | @harg τ f c hb h _ =>
    right
    have hzf : FragS N (.psi σ .nil e) := hd.of_occF (OccF.harg hb h)
    have hzs : (Term.psi σ .nil e).size ≤ n := by
      have := h.size_le
      have := size_pos τ
      simp only [size] at hdn
      omega
    have hσA : AtomS N σ := ⟨hσa, hzf.psi_sub⟩
    have hσd : ltAtom N (.psi τ f c) σ = false := by rw [← ltW_atoms N rfl hσa]; exact hb
    rcases H.lin.eq_or_lt ⟨rfl, hd⟩ hσA hdn hσn hσd with h1 | h1
    · rw [h1]; exact ltAtom_psi_sub N σ .nil e
    · exact H.lin.trans ⟨rfl, hzf⟩ hσA ⟨rfl, hd⟩ hzs hσn hdn (ltAtom_psi_sub N σ .nil e) h1
  | @link k T f c h ih =>
    obtain ⟨rfl, -, -⟩ := hd.psi_cases
    have hσT := hd.psiD_sub
    rcases hσT.dag_base with rfl | hT2
    · exfalso
      have h1 := h.size_le
      have := size_pos σ
      have := size_pos e
      simp only [size, FTerm.size] at h1
      omega
    have hd2 : L2S N (.psi (.dag k T) .nil c) := L2S.psiD hd
    have hTn : T.size ≤ n := by simp only [size, FTerm.size] at hdn; omega
    have hne : T ≠ .psi (.dag k T) .nil c := fun h ↦ by
      have := congrArg size h
      simp only [size, FTerm.size] at this
      omega
    have hTd : ltAtom N T (.psi (.dag k T) .nil c) = true :=
      (H.pf hT2 hd2 hTn hdn).2 ((Chain.psi .refl).keyLtS hne)
    have hzA : AtomS N (.psi σ .nil e) := ⟨rfl, hT2.1.2.of_occF h⟩
    rcases ih hT2.1.2 hTn hT2.1.1 with h1 | h1
    · right; rw [← h1]; exact hTd
    · exact Or.inr (H.lin.trans hzA hT2.1 hd2.1 (le_trans h.size_le hTn) hTn hdn h1 hTd)
  | @base j T h ih =>
    rcases hd.dag_base with rfl | hT2
    · exfalso
      have h1 := h.size_le
      have := size_pos σ
      have := size_pos e
      simp only [size, FTerm.size] at h1
      omega
    have hd2 : L2S N (.dag j T) := L2S.dag hd
    have hTn : T.size ≤ n := by simp only [size] at hdn; omega
    have hne : T ≠ .dag j T := fun h ↦ by
      have := congrArg size h
      simp only [size] at this
      omega
    have hTd : ltAtom N T (.dag j T) = true :=
      (H.pf hT2 hd2 hTn hdn).2 ((Chain.dag .refl).keyLtS hne)
    have hzA : AtomS N (.psi σ .nil e) := ⟨rfl, hT2.1.2.of_occF h⟩
    rcases ih hT2.1.2 hTn hT2.1.1 with h1 | h1
    · right; rw [← h1]; exact hTd
    · exact Or.inr (H.lin.trans hzA hT2.1 hd2.1 (le_trans h.size_le hTn) hTn hdn h1 hTd)

/-- K_σ(e) < e for ψ_σ(e) of the fragment. -/
theorem Kset_sib_lt {σ e : Term} (hz : FragS N (.psi σ .nil e)) :
    ∀ t ∈ Kset (Bl N σ) e, cmpA (atomCmp N) t e = .lt := by
  obtain ⟨-, he, ⟨rfl, hK⟩ | ⟨rfl, -⟩ | ⟨k, T, rfl, -, hK, -⟩⟩ := hz.psi_cases
  · intro t ht
    refine kLt_iff.1 hK e (by simp) t
      (Kset_subset_of (B := Bl N (.psi .Omega .nil e)) (Bl N .Omega) he
        (fun v hv hva hB ↦ ?_) t ht)
    have hvf := he.of_occNB hv
    simp only [Bl] at hB ⊢
    rw [ltW_atoms N hva rfl] at hB ⊢
    rcases hvf.atom_cases hva with rfl | rfl | ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨j, U, rfl⟩ |
        ⟨m, U, c, rfl⟩
    · exact absurd hB (ne_true_of_eq_false (ltAtom_Omega_psiW N e))
    · simp at hB
    · exact ltAtom_psi_sub N _ _ c
    · exact absurd hB (ne_true_of_eq_false (ltAtom_psiI_psiW N c e))
    · exact absurd hB (ne_true_of_eq_false (ltAtom_dag_psiW N hvf.2.2.marker_eq e))
    · exact absurd hB (ne_true_of_eq_false
        (ltAtom_psiD_psiW N hvf.psiD_sub.2.2.marker_eq c e))
  · intro t ht
    rw [Kset_IN_nil he] at ht
    simp at ht
  · exact fun t ht ↦ kLt_iff.1 hK e (by simp) t ht

/-- K_q(σ) is empty for q = ψ_σ(a). -/
theorem Full.Kset_q_sub (H : Full N n) {σ a : Term} (hq : FragS N (.psi σ .nil a))
    (hqn : (Term.psi σ .nil a).size ≤ n + 1) : Kset (Bl N (.psi σ .nil a)) σ = [] := by
  obtain ⟨-, -, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨k, T, rfl, hσf, -, -⟩⟩ := hq.psi_cases
  · simp [Kset]
  · simp [Kset]
  · rw [Kset_dag']
    split
    · rfl
    · rcases hσf.dag_base with rfl | hT2
      · simp [Kset]
      · have hTn : T.size ≤ n := by simp only [size, FTerm.size] at hqn; omega
        have hne : T ≠ .psi (.dag k T) .nil a := fun h ↦ by
          have := congrArg size h
          simp only [size, FTerm.size] at this
          omega
        have h1 := H.half hq (Or.inr rfl) hqn T hT2 hTn ((Chain.psi .refl).keyLtS hne)
        exact Kset_of_below hT2.1.2 hT2.1.1 (ltW_of_ltAtom hT2.1.1 rfl h1)

/-- Atoms below σ that occur in e through atoms not below σ are below q = ψ_σ(a), for
ψ_σ(e) ⊑_F a, given the claim for the shorter ψ-terms ψ_σ(e') ⊑_F a. -/
theorem Full.cb_bound (H : Full N n) {σ a e : Term} (hq : FragS N (.psi σ .nil a))
    (hqn : (Term.psi σ .nil a).size ≤ n + 1) (hz : OccF (Bl N σ) σ (.psi σ .nil e) a)
    (IH : ∀ e', (Term.psi σ .nil e').size < (Term.psi σ .nil e).size →
      OccF (Bl N σ) σ (.psi σ .nil e') a → ltAtom N (.psi σ .nil e') (.psi σ .nil a) = true)
    (v : Term) (hv : OccNB (Bl N σ) v e) (hva : v.isAtom = true) (hB : Bl N σ v = true) :
    Bl N (.psi σ .nil a) v = true := by
  have ha := hq.psi_arg
  have hvz : OccF (Bl N σ) σ v a := (OccF.sib hv.toF).trans hz
  have hvf : FragS N v := ha.of_occF hvz
  have hvs : v.size < (Term.psi σ .nil e).size := by
    have := hv.size_le
    have := size_pos σ
    simp only [size, FTerm.size]
    omega
  have hvn : v.size ≤ n := by
    have := hz.size_le
    have := size_pos σ
    simp only [size, FTerm.size] at hqn
    omega
  simp only [Bl] at hB ⊢
  rw [ltW_atoms N hva rfl]
  obtain ⟨-, -, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨k, T, rfl, hσf, -, -⟩⟩ := hq.psi_cases
  · -- σ = Ω
    rw [ltW_atoms N hva rfl] at hB
    rcases hvf.atom_cases hva with rfl | rfl | ⟨c, rfl⟩ | ⟨c, rfl⟩ | ⟨j, U, rfl⟩ |
        ⟨m, U, c, rfl⟩
    · simp at hB
    · simp at hB
    · exact IH c hvs hvz
    · exact absurd hB (ne_true_of_eq_false (ltAtom_psiI_Omega N c))
    · exact absurd hB (ne_true_of_eq_false (ltAtom_dag_Omega N hvf.2.2.marker_eq))
    · exact absurd hB (ne_true_of_eq_false (ltAtom_psiD_Omega N hvf.psiD_sub.2.2.marker_eq c))
  · -- σ = I_N
    rw [ltW_atoms N hva rfl] at hB
    rcases hvf.atom_cases hva with rfl | rfl | ⟨c, rfl⟩ | h2
    · exact ltAtom_Omega_psiI N a
    · simp at hB
    · exact ltAtom_psiW_psiI N c a
    · have hv2 : L2S N v := by
        rcases h2 with ⟨c, rfl⟩ | ⟨j, U, rfl⟩ | ⟨m, U, c, rfl⟩ <;> exact ⟨⟨rfl, hvf⟩, rfl⟩
      refine H.half hq (Or.inl rfl) hqn v hv2 hvn ?_
      rw [keyLtS_psiI_right]
      have hvb : B2S N v := Or.inr hv2
      have hρ := hvb.chain_root
      rcases hvb.root with h0 | ⟨r, hr, -⟩
      · rw [h0]; exact cmpA_zero_left (by simp)
      · rw [hr] at hρ ⊢
        have h1 := IH r (lt_of_le_of_lt hρ.size_le hvs) (hρ.occF.trans hvz)
        exact cmpA_lt_of N rfl rfl (by intro h; rw [h] at h1; simp at h1) h1
  · -- σ = T^{†k}
    have hk0 : 0 < k := hσf.1
    have hT := hσf.dag_base
    have hσn : (Term.dag k T).size ≤ n := by simp only [size, FTerm.size] at hqn ⊢; omega
    rw [ltW_atoms N hva rfl] at hB
    rcases hvf.atom_cases hva with rfl | rfl | ⟨c, rfl⟩ | h2
    · exact ltAtom_Omega_psiD N k T a
    · simp at hB
    · exact ltAtom_psiW_psiD N c k T a
    · have hv2 : L2S N v := by
        rcases h2 with ⟨c, rfl⟩ | ⟨j, U, rfl⟩ | ⟨m, U, c, rfl⟩ <;> exact ⟨⟨rfl, hvf⟩, rfl⟩
      refine H.half hq (Or.inr rfl) hqn v hv2 hvn ?_
      by_cases hfam : ∃ e', Chain (.psi (.dag k T) .nil e') v
      · obtain ⟨e', hc⟩ := hfam
        have hcf : FragS N (.psi (.dag k T) .nil e') := (hc.b2s (Or.inr hv2)).frag
        have h1 := IH e' (lt_of_le_of_lt hc.size_le hvs) (hc.occF.trans hvz)
        exact keyLtS_desc hcf (Or.inr rfl) h1 hc
      · have hk := (H.pf hv2 (L2S.dag hσf) hvn hσn).1 hB
        exact keyLtS_low (Or.inr hv2) hT hk0 hk (fun e' hc ↦ hfam ⟨e', hc⟩) .refl

/-- ψ_σ(e) ⊑_F a is below ψ_σ(a), for ψ_σ(a) of length at most n + 1. -/
theorem Full.cb_succ (H : Full N n) : CBle N (n + 1) := by
  intro σ a e hq hqn hz
  have hok := H.subOK_psi hq hqn
  have ha := hq.psi_arg
  have hσa : σ.isAtom = true := by
    obtain ⟨-, -, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨k, T, rfl, -, -, -⟩⟩ := hq.psi_cases <;> rfl
  have hσn : σ.size ≤ n := by
    have := size_pos a
    simp only [size, FTerm.size] at hqn
    omega
  have han : a.size ≤ n := by
    have := size_pos σ
    simp only [size, FTerm.size] at hqn
    omega
  suffices hm : ∀ m e, (Term.psi σ .nil e).size ≤ m → OccF (Bl N σ) σ (.psi σ .nil e) a →
      ltAtom N (.psi σ .nil e) (.psi σ .nil a) = true from hm _ e le_rfl hz
  intro m
  induction m with
  | zero => intro e hm; have := size_pos (Term.psi σ .nil e); omega
  | succ m IH =>
  intro e hm hz
  have IH' : ∀ e', (Term.psi σ .nil e').size < (Term.psi σ .nil e).size →
      OccF (Bl N σ) σ (.psi σ .nil e') a → ltAtom N (.psi σ .nil e') (.psi σ .nil a) = true :=
    fun e' hs h ↦ IH e' (by omega) h
  have hzf : FragS N (.psi σ .nil e) := ha.of_occF hz
  have he := hzf.psi_arg
  have hzs : (Term.psi σ .nil e).size ≤ a.size := hz.size_le
  have hzn : (Term.psi σ .nil e).size ≤ n := by omega
  have hen : e.size < a.size := by
    have := size_pos σ
    simp only [size, FTerm.size] at hzs
    omega
  have hne : e ≠ a := by rintro rfl; omega
  rw [lt_sib_iff hzf hok]
  refine ⟨hne, ?_⟩
  rcases hcmp : cmpA (atomCmp N) e a with _ | _ | _
  · -- e < a: case 5(b)
    refine Or.inl ⟨by simp, kLt_iff.2 fun x hx t ht ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | hx
    · rw [hx, H.Kset_q_sub hq hqn] at ht
      simp at ht
    · rw [hx] at ht
      have ht' := Kset_subset_of (B := Bl N σ) (Bl N (.psi σ .nil a)) he
        (H.cb_bound hq hqn hz IH') t ht
      have h1 := Kset_sib_lt hzf t ht'
      obtain ⟨htf, hts⟩ := frag_of_mem_KsetS (Bl N σ) he ht'
      exact H.lin.cmp_trans htf he ha (by omega) (by omega) han h1 hcmp
  · exact absurd ((H.lin.cmp_eq_iff he ha (by omega) han).1 hcmp) hne
  · -- a < e: case 5(c)
    have hae : cmpA (atomCmp N) a e = .lt := by
      rw [H.lin.cmp_swap he ha (by omega) han, hcmp]
      rfl
    refine Or.inr ⟨hae, kGe_iff.2 ⟨a, by simp, e, ?_, by simp [cmpA_root_self]⟩⟩
    have hzB : Bl N (.psi σ .nil e) (.psi σ .nil e) = false := by simp [ltW, cmpA_root_self]
    refine mem_Kset_of_occNB (hz.toNB (Bl N (.psi σ .nil e)) ha fun d h1 h2 h3 h4 ↦ ?_) ha hzB
    rcases H.occF_above hσn hσa h1 h2 (by omega) h3 with rfl | h5
    · exact hzB
    · simp only [Bl]
      rw [ltW_atoms N h3 rfl]
      exact H.lin.asymm ⟨rfl, hzf⟩ ⟨h3, h2⟩ hzn (by omega) h5

end CB

end Term

end PiNColl
