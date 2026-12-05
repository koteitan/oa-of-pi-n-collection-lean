import PiNColl.Notation.PsiS.Lev

/-!
# The fragment with ψ_S for †-terms S: the inner induction and its tools

At length m = n + 1 the inner induction on k proves, for measures below k:

* `Term.PFk`: on the level of I_N the order of atoms is the key order (measure |x| + |y|);
* `Term.S1kS`, `Term.S2kS`: ψ_σ(y) ⊑_F c and ψ_σ(c) < ψ_σ(b) give ψ_σ(y) < ψ_σ(b), and
  ψ_σ(c) < ψ_σ(z) ⊑_F b gives ψ_σ(c) < ψ_σ(b) (measure |ψ_σ(c)| + |ψ_σ(b)|);
* `Term.TrkS`: transitivity (measure |x| + |y| + |z|).

The tools for a ψ-term q = ψ_σ(a) and an atom p with a ψ-term γ = ψ_σ(e) ≥ q strictly on its
chain (the case C2 of the plan):

* `Term.Full.kitA`: some t ∈ K_q(c) is at least a, for c on the chain of p above γ;
* `Term.Full.kitE`: K_p(σ) is empty;
* `Term.Full.kitL`: K_p(a) < a.

Also `Term.Full.reachHyp` (the hypotheses of `Term.Kset_reachF` for X = ψ_σ(c)) and
`Term.Full.w2` (a ψ-term ψ_σ(z) ⊑_F b not below ψ_σ(c) for ψ_σ(c) < ψ_σ(b) by case 5(c)).
-/

namespace PiNColl

namespace Term

section Defs

/-- On the level of I_N the order of atoms is the key order, for |x| + |y| < k. -/
def PFk (N m k : ℕ) : Prop :=
  ∀ {x y : Term}, L2S N x → L2S N y → x.size ≤ m → y.size ≤ m → x.size + y.size < k →
    (ltAtom N x y = true ↔ KeyLtS N x y)

/-- Sub1 for |ψ_σ(c)| + |ψ_σ(b)| < k: ψ_σ(y) ⊑_F c and ψ_σ(c) < ψ_σ(b) give
ψ_σ(y) < ψ_σ(b). -/
def S1kS (N m k : ℕ) : Prop :=
  ∀ {σ y c b : Term}, FragS N (.psi σ .nil c) → FragS N (.psi σ .nil b) →
    (Term.psi σ .nil c).size ≤ m → (Term.psi σ .nil b).size ≤ m →
    OccF (Bl N σ) σ (.psi σ .nil y) c → ltAtom N (.psi σ .nil c) (.psi σ .nil b) = true →
    (Term.psi σ .nil c).size + (Term.psi σ .nil b).size < k →
    ltAtom N (.psi σ .nil y) (.psi σ .nil b) = true

/-- Sub2 for |ψ_σ(c)| + |ψ_σ(b)| < k: ψ_σ(c) < ψ_σ(z) ⊑_F b gives ψ_σ(c) < ψ_σ(b). -/
def S2kS (N m k : ℕ) : Prop :=
  ∀ {σ c z b : Term}, FragS N (.psi σ .nil c) → FragS N (.psi σ .nil b) →
    (Term.psi σ .nil c).size ≤ m → (Term.psi σ .nil b).size ≤ m →
    OccF (Bl N σ) σ (.psi σ .nil z) b → ltAtom N (.psi σ .nil c) (.psi σ .nil z) = true →
    (Term.psi σ .nil c).size + (Term.psi σ .nil b).size < k →
    ltAtom N (.psi σ .nil c) (.psi σ .nil b) = true

/-- Transitivity for |x| + |y| + |z| < k. -/
def TrkS (N m k : ℕ) : Prop :=
  ∀ {x y z : Term}, AtomS N x → AtomS N y → AtomS N z → x.size ≤ m → y.size ≤ m →
    z.size ≤ m → ltAtom N x y = true → ltAtom N y z = true → x.size + y.size + z.size < k →
    ltAtom N x z = true

/-- The four statements of the inner induction. -/
structure IkS (N m k : ℕ) : Prop where
  pf : PFk N m k
  s1 : S1kS N m k
  s2 : S2kS N m k
  tr : TrkS N m k

end Defs

section Derived

variable {N n k : ℕ}

theorem L2S.b2 {x : Term} (h : L2S N x) : B2S N x := Or.inr h

/-- Atoms on the level of I_N not below each other in the key order. -/
theorem Full.not_lt_of_keyk (H : Full N n) (hPF : PFk N (n + 1) k) {x y : Term} (hx : L2S N x)
    (hy : L2S N y) (hxm : x.size ≤ n + 1) (hym : y.size ≤ n + 1) (hk : x.size + y.size < k)
    (h : KeyLtS N y x) : ltAtom N x y = false := by
  cases hl : ltAtom N x y
  · rfl
  · exact absurd ((hPF hx hy hxm hym hk).1 hl) (H.keyAsym hy.b2 hx.b2 hym hxm h)

/-- ψ_σ(e) on the chain of the atom p, other than p, is shorter than p. -/
theorem ltW_false_of_lt {x y : Term} (hx : x.isAtom = true) (hy : y.isAtom = true)
    (h : ltAtom N x y = false) : ltW (atomCmp N) x y = false := by
  rw [ltW_atoms N hx hy]; exact h

theorem ltW_self' (x : Term) : ltW (atomCmp N) x x = false := by
  simp [ltW, cmpA_root_self]

theorem SubL2.isAtom {σ : Term} (hσ : SubL2 σ) : σ.isAtom = true := by
  rcases hσ with rfl | h
  · rfl
  · cases σ <;> simp [isDag] at h; rfl

theorem SubL2.psi_l2 {σ a : Term} (hσ : SubL2 σ) (h : FragS N (.psi σ .nil a)) :
    L2S N (.psi σ .nil a) := by
  obtain ⟨-, -, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨k, T, rfl, -, -, -⟩⟩ := h.psi_cases
  · rcases hσ with h | h <;> simp [isDag] at h
  · exact L2S.psiI h
  · exact L2S.psiD h

end Derived

/-! ### The tools for C2 -/

section Kit

variable {N n k : ℕ}

/-- [A]: for q = ψ_σ(a) ≤ γ = ψ_σ(e) and c with γ on its chain, some t ∈ K_q(c) is at least
a. -/
theorem Full.kitA (H : Full N n) (hPF : PFk N (n + 1) k) {σ a e c : Term}
    (hq : FragS N (.psi σ .nil a)) (hσ : SubL2 σ) (hqm : (Term.psi σ .nil a).size ≤ n + 1)
    (hγ : FragS N (.psi σ .nil e)) (hγm : (Term.psi σ .nil e).size ≤ n + 1)
    (hqγ : e = a ∨ ltAtom N (.psi σ .nil a) (.psi σ .nil e) = true)
    (hc : Chain (.psi σ .nil e) c) (hcf : FragS N c) (hcm : c.size ≤ n + 1)
    (hk : c.size + (Term.psi σ .nil a).size < k) :
    ∃ t ∈ Kset (Bl N (.psi σ .nil a)) c, cmpA (atomCmp N) a t ≠ .gt := by
  have hq2 := hσ.psi_l2 hq
  have hγ2 := hσ.psi_l2 hγ
  have hnb : ∀ c', Chain (.psi σ .nil e) c' → FragS N c' → c'.size ≤ c.size →
      Bl N (.psi σ .nil a) c' = false := by
    intro c' hc' hc'f hc's
    by_cases he : c' = .psi σ .nil e
    · subst he
      rcases hqγ with rfl | h
      · exact ltW_self' _
      · exact ltW_false_of_lt rfl rfl
          (H.sibAsym ⟨σ, a, e, rfl, rfl⟩ hq hγ hqm hγm h)
    · have hc'2 : L2S N c' := hc'.l2_of_ne (Ne.symm he) hc'f
      have h1 : KeyLtS N (.psi σ .nil e) c' := hc'.keyLtS (Ne.symm he)
      have h2 : KeyLtS N (.psi σ .nil a) c' := by
        rcases hqγ with rfl | h
        · exact h1
        · exact ((keyLtS_sib hq hσ).2 h).chain_right hc'
      exact ltW_false_of_lt hc'2.1.1 rfl
        (H.not_lt_of_keyk hPF hc'2 hq2 (by omega) hqm (by omega) h2)
  have hsub := Kset_chain (B := Bl N (.psi σ .nil a)) hc hcf hnb
  have hγB := hnb _ .refl hγ hc.size_le
  rcases hqγ with rfl | h
  · exact ⟨e, hsub e (by simp [Kset_psi_nil, hγB]), by simp [cmpA_root_self]⟩
  · obtain ⟨-, h1 | h1⟩ := (lt_sib_iff hq (H.subOK_psi hq hqm)).1 h
    · exact ⟨e, hsub e (by simp [Kset_psi_nil, hγB]), by rw [h1.1]; simp⟩
    · obtain ⟨x, hx, t, ht, hct⟩ := kGe_iff.1 h1.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · rw [H.Kset_q_sub hq hqm] at ht
        simp at ht
      · exact ⟨t, hsub t (by simp [Kset_psi_nil, hγB, ht]), hct⟩

/-- Empty: for γ = ψ_σ(e) on the chain of p, other than p, K_p(σ) is empty. -/
theorem Full.kitE (hPF : PFk N (n + 1) k) {σ a e p : Term}
    (hq : FragS N (.psi σ .nil a)) (hσ : SubL2 σ) (hp : L2S N p) (hpm : p.size ≤ n + 1)
    (hγp : Chain (.psi σ .nil e) p) (hk : p.size + (Term.psi σ .nil a).size ≤ k) :
    Kset (Bl N p) σ = [] := by
  obtain ⟨-, -, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨k', T, rfl, hσf, -, -⟩⟩ := hq.psi_cases
  · rcases hσ with h | h <;> simp [isDag] at h
  · simp [Kset]
  · rw [Kset_dag']
    split
    · rfl
    · rcases hσf.dag_base with rfl | hT2
      · simp [Kset]
      · have hTp : Chain T p := (Chain.psi (k := k') (f := .nil) (a := e) .refl).trans hγp
        have hs := hγp.size_le
        have hne : T ≠ p := fun h ↦ by
          subst h
          simp only [size, FTerm.size] at hs
          omega
        have h1 := (hPF hT2 hp (by have := hTp.size_le; omega) hpm (by
          simp only [size, FTerm.size] at hk hs ⊢; omega)).2 (hTp.keyLtS hne)
        exact Kset_of_below hT2.1.2 hT2.1.1 (ltW_of_ltAtom hT2.1.1 hp.1.1 h1)

/-- Lift': for q = ψ_σ(a) ≤ γ = ψ_σ(e) with γ on the chain of p, other than p, K_p(a) < a. -/
theorem Full.kitL (H : Full N n) (IH : IkS N (n + 1) k) {σ a e p : Term}
    (hq : FragS N (.psi σ .nil a)) (hσ : SubL2 σ) (hqm : (Term.psi σ .nil a).size ≤ n + 1)
    (hγ : FragS N (.psi σ .nil e)) (hqγ : e = a ∨ ltAtom N (.psi σ .nil a) (.psi σ .nil e) = true)
    (hp : L2S N p) (hpm : p.size ≤ n + 1) (hγp : Chain (.psi σ .nil e) p)
    (hγne : Term.psi σ .nil e ≠ p) (hk : p.size + (Term.psi σ .nil a).size ≤ k) :
    ∀ t ∈ Kset (Bl N p) a, cmpA (atomCmp N) t a = .lt := by
  intro t ht
  have ha := hq.psi_arg
  have hγs := hγp.size_lt hγne
  have hσf := hq.psi_sub
  have hσa := hσ.isAtom
  refine Kset_sib_lt hq t (Kset_subset_of (B := Bl N σ) (Bl N p) ha (fun v hv hva hB ↦ ?_) t ht)
  have hvF : OccF (Bl N σ) σ v a := hv.toF
  have hvf : FragS N v := ha.of_occF hvF
  have hvs := hv.size_le
  have han : a.size ≤ n := by
    have := size_pos σ
    simp only [size, FTerm.size] at hqm
    omega
  simp only [Bl] at hB ⊢
  rw [ltW_atoms N hva hp.1.1]
  rw [ltW_atoms N hva hσa] at hB
  rcases hvf.atom_cases hva with rfl | rfl | ⟨c, rfl⟩ | h2
  · exact (lt_of_lvS ⟨rfl, hvf⟩ hp.1 (by rw [hp.2]; simp [lvS])).1
  · simp at hB
  · exact (lt_of_lvS ⟨rfl, hvf⟩ hp.1 (by rw [hp.2]; simp [lvS])).1
  · have hv2 : L2S N v := by
      rcases h2 with ⟨c, rfl⟩ | ⟨j, U, rfl⟩ | ⟨m, U, c, rfl⟩ <;> exact ⟨⟨rfl, hvf⟩, rfl⟩
    have hvσ : σ = .IN ∨ KeyLtS N v σ := by
      rcases hσ with h | h
      · exact Or.inl h
      · right
        obtain ⟨-, -, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨k', T, rfl, hσf', -, -⟩⟩ := hq.psi_cases
        · simp [isDag] at h
        · simp [isDag] at h
        · have hσn : (Term.dag k' T).size ≤ n := by
            have := size_pos a
            simp only [size, FTerm.size] at hqm ⊢
            omega
          exact (H.pf hv2 (L2S.dag hσf') (by omega) hσn).1 hB
    have hsib : ∀ e', Chain (.psi σ .nil e') v →
        ltAtom N (.psi σ .nil e') (.psi σ .nil e) = true := by
      intro e' hc
      have hδF : OccF (Bl N σ) σ (.psi σ .nil e') a := hc.occF.trans hvF
      have h1 := H.cb_succ hq hqm hδF
      rcases hqγ with rfl | h
      · exact h1
      · exact IH.s1 hq hγ hqm (by omega) hδF h (by omega)
    have hkey := famKey hγ hσ hv2 hvσ hsib
    exact (IH.pf hv2 hp (by omega) hpm (by simp only [size, FTerm.size] at hk; omega)).2
      (hkey.chain_right hγp)

/-! ### Reaching ψ-terms by K_X, and w2 -/

/-- The hypotheses of `Term.Kset_reachF` for X = ψ_σ(c), for the atoms of length at most m0. -/
theorem Full.reachHyp (H : Full N n) (hPF : PFk N (n + 1) k) {σ c : Term}
    (hX : FragS N (.psi σ .nil c)) (hXm : (Term.psi σ .nil c).size ≤ n + 1) {m0 : ℕ}
    (hm0 : m0 + (Term.psi σ .nil c).size < k) (hm0n : m0 ≤ n) :
    ReachHyp N m0 (Bl N (.psi σ .nil c)) (Bl N σ) := by
  have hXa : AtomS N (.psi σ .nil c) := ⟨rfl, hX⟩
  obtain ⟨-, -, ⟨rfl, -⟩ | hσ'⟩ := hX.psi_cases
  · -- σ = Ω: X is below every atom on a higher level
    have hlow : ∀ v, AtomS N v → 0 < lvS v → Bl N (.psi .Omega .nil c) v = false := by
      intro v hv hl
      simp only [Bl]
      rw [ltW_atoms N hv.1 rfl]
      exact (lt_of_lvS hXa hv (by simpa [lvS] using hl)).2
    refine ⟨fun v hvf hva _ hB ↦ ?_, fun k T a hd _ hB _ ↦ ?_, fun j T hd _ hB _ ↦ ?_,
      fun k T a hd _ hB ↦ ?_⟩
    · rcases hvf.atom_cases hva with rfl | rfl | ⟨e, rfl⟩ | h2
      · exact hlow _ ⟨rfl, hvf⟩ (by simp [lvS])
      · exact hlow _ ⟨rfl, hvf⟩ (by simp [lvS])
      · simp only [Bl] at hB
        rw [ltW_atoms N rfl rfl, ltAtom_psi_sub] at hB
        cases hB
      · refine hlow _ ⟨hva, hvf⟩ ?_
        rcases h2 with ⟨e, rfl⟩ | ⟨j, U, rfl⟩ | ⟨m, U, e, rfl⟩ <;> simp
    · rw [hlow _ ⟨rfl, hd⟩ (by simp)] at hB; cases hB
    · rw [hlow _ ⟨rfl, hd⟩ (by simp)] at hB; cases hB
    · rw [hlow _ ⟨rfl, hd.psiD_sub⟩ (by simp)] at hB; cases hB
  -- σ = I_N or a †-term: X is on the level of I_N
  have hσ : SubL2 σ := by
    rcases hσ' with ⟨rfl, -⟩ | ⟨k', T, rfl, -⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hX2 := hσ.psi_l2 hX
  have pfX : ∀ v, L2S N v → v.size ≤ m0 →
      (ltAtom N v (.psi σ .nil c) = true ↔ KeyLtS N v (.psi σ .nil c)) :=
    fun v hv hvm ↦ hPF hv hX2 (by omega) hXm (by omega)
  have hBl : ∀ v, v.isAtom = true →
      Bl N (.psi σ .nil c) v = ltAtom N v (.psi σ .nil c) := fun v hv ↦ ltW_atoms N hv rfl
  refine ⟨fun v hvf hva hvm hB ↦ ?_, fun k T a hd hdm hB hT0 ↦ ?_, fun j T hd hdm hB hT0 ↦ ?_,
    fun k T a hd hdm hB ↦ ?_⟩
  · rw [hBl v hva]
    rcases hvf.atom_cases hva with rfl | rfl | ⟨e, rfl⟩ | h2
    · exact (lt_of_lvS ⟨rfl, hvf⟩ hX2.1 (by rw [hX2.2]; simp [lvS])).1 ▸ by
        have := (lt_of_lvS (x := .Omega) (y := σ) ⟨rfl, hvf⟩ ⟨hσ.isAtom, hX.psi_sub⟩
          (by rcases hσ' with ⟨rfl, -⟩ | ⟨k', T, rfl, -⟩ <;> simp [lvS])).1
        simp only [Bl] at hB
        rw [ltW_atoms N rfl (hσ.isAtom), this] at hB
        cases hB
    · simp
    · have := (lt_of_lvS (x := .psi .Omega .nil e) (y := σ) ⟨rfl, hvf⟩
        ⟨hσ.isAtom, hX.psi_sub⟩
        (by rcases hσ' with ⟨rfl, -⟩ | ⟨k', T, rfl, -⟩ <;> simp [lvS])).1
      simp only [Bl] at hB
      rw [ltW_atoms N rfl (hσ.isAtom), this] at hB
      cases hB
    · have hv2 : L2S N v := by
        rcases h2 with ⟨e, rfl⟩ | ⟨j, U, rfl⟩ | ⟨m, U, e, rfl⟩ <;> exact ⟨⟨rfl, hvf⟩, rfl⟩
      simp only [Bl] at hB
      rw [ltW_atoms N hva (hσ.isAtom)] at hB
      rcases hσ' with ⟨rfl, -⟩ | ⟨k', T, rfl, hσf, -, -⟩
      · rw [ltAtom_IN N (fun h ↦ by rw [h] at hv2; exact absurd hv2.2 (by simp [lvS]))] at hB
        cases hB
      · -- v is σ or above σ, hence above X
        have hσn : (Term.dag k' T).size ≤ n := by
          have := size_pos c
          simp only [size, FTerm.size] at hXm ⊢
          omega
        have hσ2 : L2S N (.dag k' T) := L2S.dag hσf
        have hkv : KeyLtS N (.psi (.dag k' T) .nil c) v := by
          by_cases he : v = .dag k' T
          · subst he
            exact keyLtS_psi_sub c hσf.1
          · have h1 : ¬ KeyLtS N v (.dag k' T) := fun h ↦ by
              rw [(H.pf hv2 hσ2 (by omega) hσn).2 h] at hB
              cases hB
            have h2 := (H.keyTri hσ2.b2 hv2.b2 (by omega) (by omega) (Ne.symm he)).resolve_right h1
            exact keyLtS_psi_of_sub c hσf.1 h2
        exact H.not_lt_of_keyk hPF hv2 hX2 (by omega) hXm (by omega) hkv
  · rw [hBl _ rfl] at hB
    rw [hBl _ (hd.psiD_sub.dag_base.isAtom_of_ne hT0)]
    have hd2 : L2S N (.psi (.dag k T) .nil a) := L2S.psiD hd
    have hT2 : L2S N T := hd.psiD_sub.dag_base.resolve_left hT0
    have hTs : T.size ≤ m0 := by simp only [size, FTerm.size] at hdm; omega
    exact (pfX T hT2 hTs).2 (((pfX _ hd2 hdm).1 hB).chain_left (Chain.psi .refl))
  · rw [hBl _ rfl] at hB
    rw [hBl _ (hd.dag_base.isAtom_of_ne hT0)]
    have hd2 : L2S N (.dag j T) := L2S.dag hd
    have hT2 : L2S N T := hd.dag_base.resolve_left hT0
    have hTs : T.size ≤ m0 := by simp only [size] at hdm; omega
    exact (pfX T hT2 hTs).2 (((pfX _ hd2 hdm).1 hB).chain_left (Chain.dag .refl))
  · rw [hBl _ rfl] at hB ⊢
    have hS2 : L2S N (.dag k T) := L2S.dag hd.psiD_sub
    have hSs : (Term.dag k T).size ≤ m0 := by
      have := size_pos a
      simp only [size, FTerm.size] at hdm ⊢
      omega
    exact (pfX _ (L2S.psiD hd) hdm).2 (keyLtS_psi_of_sub a hd.psiD_sub.1 ((pfX _ hS2 hSs).1 hB))

/-- w2: if γ = ψ_σ(c) < β = ψ_σ(b) holds by case 5(c), some ψ_σ(z) ⊑_F b is not below γ. -/
theorem Full.w2 (H : Full N n) (hPF : PFk N (n + 1) k) {σ c b : Term}
    (hγ : FragS N (.psi σ .nil c)) (hβ : FragS N (.psi σ .nil b))
    (hγm : (Term.psi σ .nil c).size ≤ n + 1) (hβm : (Term.psi σ .nil b).size ≤ n + 1)
    (hk : (Term.psi σ .nil c).size + (Term.psi σ .nil b).size ≤ k)
    (hbc : cmpA (atomCmp N) b c = .lt) (hK : kGe (atomCmp N) (.psi σ .nil c) [σ, b] c = true) :
    ∃ z, OccF (Bl N σ) σ (.psi σ .nil z) b ∧
      ltAtom N (.psi σ .nil z) (.psi σ .nil c) = false := by
  have hb := hβ.psi_arg
  have hc := hγ.psi_arg
  have hσf := hγ.psi_sub
  have hbn : b.size ≤ n := by
    have := size_pos σ
    simp only [size, FTerm.size] at hβm
    omega
  have hcn : c.size ≤ n := by
    have := size_pos σ
    simp only [size, FTerm.size] at hγm
    omega
  obtain ⟨x, hx, t, ht, hct⟩ := kGe_iff.1 hK
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with hx | hx
  · rw [hx, H.Kset_q_sub hγ hγm] at ht
    simp at ht
  rw [hx] at ht
  obtain ⟨τ, hu, huB⟩ := occ_of_mem_KsetS (Bl N (.psi σ .nil c)) hb ht
  rcases hu.split (Bl N σ) rfl huB with ⟨h1, h2⟩ | ⟨w, h1, hwa, hwσ, hwγ⟩
  · -- t ∈ K_σ(b) < b < c ≤ t: impossible
    exfalso
    have htK : t ∈ Kset (Bl N σ) b := mem_Kset_of_occNB h1 hb h2
    have htb := Kset_sib_lt hβ t htK
    obtain ⟨htf, hts⟩ := frag_of_mem_KsetS (Bl N σ) hb htK
    have htc := H.lin.cmp_trans htf hb hc (by omega) hbn hcn htb hbc
    rw [H.lin.cmp_swap htf hc (by omega) hcn, htc] at hct
    exact hct rfl
  have hwF : OccF (Bl N σ) σ w b := h1.toF
  have hwf : FragS N w := hb.of_occF hwF
  have hws : w.size ≤ b.size := h1.size_le
  have hγa : AtomS N (.psi σ .nil c) := ⟨rfl, hγ⟩
  simp only [Bl] at hwσ hwγ
  rw [ltW_atoms N hwa rfl] at hwγ
  obtain ⟨-, -, ⟨rfl, -⟩ | hσ'⟩ := hγ.psi_cases
  · -- σ = Ω: w is a ψ_Ω-term
    rw [ltW_atoms N hwa rfl] at hwσ
    rcases hwf.atom_cases hwa with rfl | rfl | ⟨z, rfl⟩ | h2
    · simp at hwσ
    · simp at hwσ
    · exact ⟨z, hwF, hwγ⟩
    · exfalso
      have : lvS w = 2 := by
        rcases h2 with ⟨e, rfl⟩ | ⟨j, U, rfl⟩ | ⟨m, U, e, rfl⟩ <;> rfl
      rw [(lt_of_lvS ⟨rfl, hσf⟩ ⟨hwa, hwf⟩ (by rw [this]; simp [lvS])).2] at hwσ
      cases hwσ
  have hσ : SubL2 σ := by
    rcases hσ' with ⟨rfl, -⟩ | ⟨k', T, rfl, -⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hσa := hσ.isAtom
  rw [ltW_atoms N hwa hσa] at hwσ
  have hγ2 := hσ.psi_l2 hγ
  -- w is on the level of I_N
  have hw2 : L2S N w := by
    rcases hwf.atom_cases hwa with rfl | rfl | ⟨z, rfl⟩ | h2
    · rw [(lt_of_lvS ⟨rfl, hwf⟩ hγ2.1 (by rw [hγ2.2]; simp [lvS])).1] at hwγ; cases hwγ
    · simp at hwσ
    · rw [(lt_of_lvS ⟨rfl, hwf⟩ hγ2.1 (by rw [hγ2.2]; simp [lvS])).1] at hwγ; cases hwγ
    · rcases h2 with ⟨e, rfl⟩ | ⟨j, U, rfl⟩ | ⟨m, U, e, rfl⟩ <;> exact ⟨⟨rfl, hwf⟩, rfl⟩
  have hwn : w.size ≤ n := by omega
  have hnk : ¬ KeyLtS N w (.psi σ .nil c) := fun h ↦ by
    rw [(hPF hw2 hγ2 (by omega) hγm (by simp only [size, FTerm.size] at hk ⊢; omega)).2 h] at hwγ
    cases hwγ
  by_cases hwe : w = .psi σ .nil c
  · subst hwe
    exact ⟨c, hwF, by simp⟩
  have hkγ := (H.keyTri hγ2.b2 hw2.b2 hγm (by omega) (Ne.symm hwe)).resolve_right hnk
  have hasym : ∀ e, e = c ∨ ltAtom N (.psi σ .nil c) (.psi σ .nil e) = true →
      FragS N (.psi σ .nil e) → (Term.psi σ .nil e).size ≤ n + 1 →
      ltAtom N (.psi σ .nil e) (.psi σ .nil c) = false := by
    intro e he hef hem
    rcases he with rfl | h
    · simp
    · exact H.sibAsym ⟨σ, c, e, rfl, rfl⟩ hγ hef hγm hem h
  rcases hσ' with ⟨rfl, -⟩ | ⟨k', T, rfl, -, -, -⟩
  · -- σ = I_N: the root of w
    rw [keyLtS_psiI_left] at hkγ
    have hρ := hw2.b2.chain_root
    rcases hw2.b2.root with h0 | ⟨r, hr, hrf⟩
    · rw [h0] at hkγ
      rcases hkγ with h | ⟨h, -⟩
      · exact absurd h (cmpA_zero_ne_lt (N := N) _)
      · cases h
    rw [hr] at hρ hkγ
    refine ⟨r, hρ.occF.trans hwF, hasym r ?_ hrf (le_trans hρ.size_le (by omega))⟩
    rcases hkγ with h | ⟨h, -⟩
    · exact Or.inr ((cmpA_lt_iff_ltAtom (N := N) rfl rfl).1 h)
    · left
      simp only [psi.injEq, true_and] at h
      exact h.symm
  · -- σ = T^{†k'}: the interval lemma
    have hσ2 : L2S N (.dag k' T) := L2S.dag hσf
    have hσn : (Term.dag k' T).size ≤ n := by
      have := size_pos c
      simp only [size, FTerm.size] at hγm ⊢
      omega
    have hwS := (H.pf hw2 hσ2 hwn hσn).1 hwσ
    obtain ⟨e, he, he'⟩ := keyLtS_interval hw2.b2 hγ
      (fun u v hu hv hs huv ↦ H.sibAsym hs (hu.frag_size hγ2.b2).1 (hv.frag_size hw2.b2).1
        (le_trans hu.size_le hγm) (by have := hv.size_le; omega) huv) hkγ hwS
    exact ⟨e, he.occF.trans hwF, hasym e he' ((he.b2s hw2.b2).frag)
      (by have := he.size_le; omega)⟩

end Kit

end Term

end PiNColl
