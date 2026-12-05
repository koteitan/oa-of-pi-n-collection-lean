import PiNColl.Notation.PsiF.Lev

/-!
# The fragment with ψ_S^f for †-terms S: the inner induction and its tools

At length m = n + 1 the inner induction on k proves, for measures below k:

* `Term.F4.PFk`: on the level of I_N the order of atoms is the key order (measure |x| + |y|);
* `Term.F4.S1kS`, `Term.F4.S2kS`: ψ_σ^h(y) ⊑_F c and ψ_σ^f(c) < ψ_σ^g(b) give
  ψ_σ^h(y) < ψ_σ^g(b), and ψ_σ^f(c) < ψ_σ^h(z) ⊑_F b gives ψ_σ^f(c) < ψ_σ^g(b) (measure
  |ψ_σ^f(c)| + |ψ_σ^g(b)|);
* `Term.F4.TrkS`: transitivity (measure |x| + |y| + |z|).

At length n + 1 the order of ψ-terms with a common subscript is: for different arguments the
order of Definition 3.35(5b)–(5c), and for a common argument f <^0_lx g
(`Term.F4.Full.sib_lt_iff`), since K_q(a) < a (`Term.F4.Full.kf_succ`).

The tools for a ψ-term q = ψ_σ^g(a) and an atom p with a ψ-term γ = ψ_σ^h(e) ≥ q strictly on
its chain:

* `Term.F4.Full.kitA`: some t ∈ K_q(c) is at least a, for c on the chain of p above γ;
* `Term.F4.Full.kitE`: K_p(σ) is empty;
* `Term.F4.Full.kitL`: K_p(a) < a.

Also `Term.F4.Full.reachHyp` (the hypotheses of `Term.F4.Kset_reachF` for X = ψ_σ^f(c)) and
`Term.F4.Full.w2` (a ψ-term ψ_σ^h(z) ⊑_F b not below ψ_σ^f(c) for ψ_σ^f(c) < ψ_σ^g(b) by
case 5(c)).
-/

namespace PiNColl

namespace Term

namespace F4

section Defs

/-- On the level of I_N the order of atoms is the key order, for |x| + |y| < k. -/
def PFk (N m k : ℕ) : Prop :=
  ∀ {x y : Term}, L2S N x → L2S N y → x.size ≤ m → y.size ≤ m → x.size + y.size < k →
    (ltAtom N x y = true ↔ KeyLtS N x y)

/-- Sub1 for |ψ_σ^f(c)| + |ψ_σ^g(b)| < k: ψ_σ^h(y) ⊑_F c and ψ_σ^f(c) < ψ_σ^g(b) give
ψ_σ^h(y) < ψ_σ^g(b). -/
def S1kS (N m k : ℕ) : Prop :=
  ∀ {σ y c b : Term} {h f g : FTerm}, FragS N (.psi σ f c) → FragS N (.psi σ g b) →
    (Term.psi σ f c).size ≤ m → (Term.psi σ g b).size ≤ m →
    OccF (Bl N σ) σ (.psi σ h y) c → ltAtom N (.psi σ f c) (.psi σ g b) = true →
    (Term.psi σ f c).size + (Term.psi σ g b).size < k →
    ltAtom N (.psi σ h y) (.psi σ g b) = true

/-- Sub2 for |ψ_σ^f(c)| + |ψ_σ^g(b)| < k: ψ_σ^f(c) < ψ_σ^h(z) ⊑_F b gives
ψ_σ^f(c) < ψ_σ^g(b). -/
def S2kS (N m k : ℕ) : Prop :=
  ∀ {σ c z b : Term} {f h g : FTerm}, FragS N (.psi σ f c) → FragS N (.psi σ g b) →
    (Term.psi σ f c).size ≤ m → (Term.psi σ g b).size ≤ m →
    OccF (Bl N σ) σ (.psi σ h z) b → ltAtom N (.psi σ f c) (.psi σ h z) = true →
    (Term.psi σ f c).size + (Term.psi σ g b).size < k →
    ltAtom N (.psi σ f c) (.psi σ g b) = true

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

/-- Asymmetry of ψ-terms with a common subscript at length n + 1. -/
theorem Full.sibAsym1 (H : Full N n) {u v : Term} (hs : Sib u v) (hu : FragS N u)
    (hv : FragS N v) (hun : u.size ≤ n + 1) (hvn : v.size ≤ n + 1)
    (h : ltAtom N u v = true) : ltAtom N v u = false :=
  H.sibAsym hs hu hv hun hvn (Or.inl (H.kf_succ hu hun)) h

/-- Asymmetry of the key order at length n + 1. -/
theorem Full.keyAsym1 (H : Full N n) {x y : Term} (hx : B2S N x) (hy : B2S N y)
    (hxn : x.size ≤ n + 1) (hyn : y.size ≤ n + 1) (h : KeyLtS N x y) : ¬ KeyLtS N y x :=
  H.keyAsym H.kf_succ hx hy hxn hyn (Or.inl hxn) h

/-- Atoms on the level of I_N not below each other in the key order. -/
theorem Full.not_lt_of_keyk (H : Full N n) (hPF : PFk N (n + 1) k) {x y : Term} (hx : L2S N x)
    (hy : L2S N y) (hxm : x.size ≤ n + 1) (hym : y.size ≤ n + 1) (hk : x.size + y.size < k)
    (h : KeyLtS N y x) : ltAtom N x y = false := by
  cases hl : ltAtom N x y
  · rfl
  · exact absurd ((hPF hx hy hxm hym hk).1 hl) (H.keyAsym1 hy.b2 hx.b2 hym hxm h)

theorem psi_l2 {σ a : Term} {f : FTerm} (hσ : SubL2 σ) (h : FragS N (.psi σ f a)) :
    L2S N (.psi σ f a) := by
  obtain ⟨-, -, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨k, T, rfl, -, -, -⟩⟩ := h.psi_cases
  · rcases hσ with h | h <;> simp [isDag] at h
  · exact ⟨⟨rfl, h⟩, rfl⟩
  · exact L2S.psiD h

/-- ψ-terms with a common subscript and different functions have a †-term as subscript. -/
theorem sib_dag_of_ne {σ a b : Term} {f g : FTerm} (hu : FragS N (.psi σ f a))
    (hv : FragS N (.psi σ g b)) (hfg : f ≠ g) : ∃ k T, σ = .dag k T := by
  obtain ⟨-, -, ⟨-, hf, -⟩ | ⟨-, hf, -⟩ | ⟨k, T, hσ, -⟩⟩ := hu.psi_cases
  · obtain ⟨-, -, ⟨-, hg, -⟩ | ⟨-, hg, -⟩ | ⟨k, T, hσ, -⟩⟩ := hv.psi_cases
    · exact absurd (hf.trans hg.symm) hfg
    · exact absurd (hf.trans hg.symm) hfg
    · exact ⟨k, T, hσ⟩
  · obtain ⟨-, -, ⟨-, hg, -⟩ | ⟨-, hg, -⟩ | ⟨k, T, hσ, -⟩⟩ := hv.psi_cases
    · exact absurd (hf.trans hg.symm) hfg
    · exact absurd (hf.trans hg.symm) hfg
    · exact ⟨k, T, hσ⟩
  · exact ⟨k, T, hσ⟩

/-- The order of ψ-terms with a common subscript at length n + 1: for a common argument it is
f <^0_lx g, and for different arguments the order of Definition 3.35(5b)–(5c). -/
theorem Full.sib_lt_iff (H : Full N n) {σ b a : Term} {f g : FTerm}
    (hu : FragS N (.psi σ f b)) (hv : FragS N (.psi σ g a))
    (hun : (Term.psi σ f b).size ≤ n + 1) (hvn : (Term.psi σ g a).size ≤ n + 1)
    (hne : Term.psi σ f b ≠ .psi σ g a) :
    ltAtom N (.psi σ f b) (.psi σ g a) = true ↔
      (b = a ∧ LexF N f g) ∨
      (b ≠ a ∧ ((cmpA (atomCmp N) b a = .lt ∧ kLt (atomCmp N) (.psi σ g a) [σ, b] a = true) ∨
        (cmpA (atomCmp N) a b = .lt ∧ kGe (atomCmp N) (.psi σ f b) [σ, a] b = true))) := by
  by_cases hba : b = a
  · subst hba
    have hfg : f ≠ g := fun h ↦ hne (by rw [h])
    obtain ⟨k, T, rfl⟩ := sib_dag_of_ne hu hv hfg
    have hA := kLt_fld_of_kf hu (H.kf_succ hv hvn k T g b rfl)
    have hB := kLt_fld_of_kf hv (H.kf_succ hu hun k T f b rfl)
    rw [H.sib_eq_iff hu hv hun hvn hfg, hA, hB]
    simp
  · rw [lt_sib_iff_ne hu hv (H.subOK_psi hu hun) hba]
    simp [hba]

/-- ψ_σ^f(a) < ψ_σ^g(a) for f <^0_lx g, at length n + 1. -/
theorem Full.sib_lt_of_lex (H : Full N n) {σ a : Term} {f g : FTerm}
    (hu : FragS N (.psi σ f a)) (hv : FragS N (.psi σ g a))
    (hun : (Term.psi σ f a).size ≤ n + 1) (hvn : (Term.psi σ g a).size ≤ n + 1)
    (h : LexF N f g) : ltAtom N (.psi σ f a) (.psi σ g a) = true := by
  have hne : Term.psi σ f a ≠ .psi σ g a := by
    intro e
    cases e
    exact LexF.asymm H.lin (hu.fokn hun) (hu.fokn hun) h h
  exact (H.sib_lt_iff hu hv hun hvn hne).2 (Or.inl ⟨rfl, h⟩)

end Derived

/-! ### The tools for C2 -/

section Kit

variable {N n k : ℕ}

/-- [A]: for q = ψ_σ^g(a) ≤ γ = ψ_σ^h(e) and c with γ on its chain, some t ∈ K_q(c) is at
least a. -/
theorem Full.kitA (H : Full N n) (hPF : PFk N (n + 1) k) {σ a e c : Term} {g h : FTerm}
    (hq : FragS N (.psi σ g a)) (hσ : SubL2 σ) (hqm : (Term.psi σ g a).size ≤ n + 1)
    (hγ : FragS N (.psi σ h e)) (hγm : (Term.psi σ h e).size ≤ n + 1)
    (hqγ : (h = g ∧ e = a) ∨ ltAtom N (.psi σ g a) (.psi σ h e) = true)
    (hc : Chain (.psi σ h e) c) (hcf : FragS N c) (hcm : c.size ≤ n + 1)
    (hk : c.size + (Term.psi σ g a).size < k) :
    ∃ t ∈ Kset (Bl N (.psi σ g a)) c, cmpA (atomCmp N) a t ≠ .gt := by
  have hq2 := psi_l2 hσ hq
  have hnb : ∀ c', Chain (.psi σ h e) c' → FragS N c' → c'.size ≤ c.size →
      Bl N (.psi σ g a) c' = false := by
    intro c' hc' hc'f hc's
    by_cases he : c' = .psi σ h e
    · subst he
      rcases hqγ with ⟨rfl, rfl⟩ | h1
      · exact ltW_self' _
      · exact ltW_false_of_lt rfl rfl
          (H.sibAsym1 ⟨σ, g, a, h, e, rfl, rfl⟩ hq hγ hqm hγm h1)
    · have hc'2 : L2S N c' := Chain.l2_of_ne hc' (Ne.symm he) hc'f
      have h1 : KeyLtS N (.psi σ h e) c' := hc'.keyLtS (Ne.symm he)
      have h2 : KeyLtS N (.psi σ g a) c' := by
        rcases hqγ with ⟨rfl, rfl⟩ | h3
        · exact h1
        · exact ((keyLtS_sib hq hσ).2 h3).chain_right hc'
      exact ltW_false_of_lt hc'2.1.1 rfl
        (H.not_lt_of_keyk hPF hc'2 hq2 (by omega) hqm (by omega) h2)
  have hsub := Kset_chain (B := Bl N (.psi σ g a)) hc hcf hnb
  have hγB := hnb _ .refl hγ hc.size_le
  by_cases hea : e = a
  · subst hea
    exact ⟨e, hsub e (by simp [Kset_psi, hγB]), by simp [cmpA_root_self]⟩
  · have h1 : ltAtom N (.psi σ g a) (.psi σ h e) = true :=
      hqγ.resolve_left (fun h' ↦ hea h'.2)
    rcases (lt_sib_iff_ne hq hγ (H.subOK_psi hq hqm) (Ne.symm hea)).1 h1 with h2 | h2
    · exact ⟨e, hsub e (by simp [Kset_psi, hγB]), by rw [h2.1]; simp⟩
    · obtain ⟨x, hx, t, ht, hct⟩ := kGe_iff.1 h2.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · rw [H.Kset_q_sub hq hqm] at ht
        simp at ht
      · exact ⟨t, hsub t (by simp [Kset_psi, hγB, ht]), hct⟩

/-- Empty: for γ = ψ_σ^h(e) on the chain of p, other than p, K_p(σ) is empty. -/
theorem Full.kitE (hPF : PFk N (n + 1) k) {σ a e p : Term} {g h : FTerm}
    (hq : FragS N (.psi σ g a)) (hσ : SubL2 σ) (hp : L2S N p) (hpm : p.size ≤ n + 1)
    (hγp : Chain (.psi σ h e) p) (hk : p.size + (Term.psi σ g a).size ≤ k) :
    Kset (Bl N p) σ = [] := by
  obtain ⟨-, -, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨k', T, rfl, hσf, -, -⟩⟩ := hq.psi_cases
  · rcases hσ with h | h <;> simp [isDag] at h
  · simp [Kset]
  · rw [Kset_dag']
    split
    · rfl
    · rcases hσf.dag_base with rfl | hT2
      · simp [Kset]
      · have hTp : Chain T p := (Chain.psi (k := k') (f := h) (a := e) .refl).trans hγp
        have hs := hγp.size_le
        have hne : T ≠ p := fun h ↦ by
          subst h
          simp only [size] at hs
          omega
        have h1 := (hPF hT2 hp (by have := hTp.size_le; omega) hpm (by
          simp only [size] at hk hs ⊢; omega)).2 (hTp.keyLtS hne)
        exact Kset_of_below hT2.1.2 hT2.1.1 (ltW_of_ltAtom hT2.1.1 hp.1.1 h1)

/-- Lift': for q = ψ_σ^g(a) ≤ γ = ψ_σ^h(e) with γ on the chain of p, other than p,
K_p(a) < a. -/
theorem Full.kitL (H : Full N n) (IH : IkS N (n + 1) k) {σ a e p : Term} {g h : FTerm}
    (hq : FragS N (.psi σ g a)) (hσ : SubL2 σ) (hqm : (Term.psi σ g a).size ≤ n + 1)
    (hγ : FragS N (.psi σ h e))
    (hqγ : (h = g ∧ e = a) ∨ ltAtom N (.psi σ g a) (.psi σ h e) = true)
    (hp : L2S N p) (hpm : p.size ≤ n + 1) (hγp : Chain (.psi σ h e) p)
    (hγne : Term.psi σ h e ≠ p) (hk : p.size + (Term.psi σ g a).size ≤ k) :
    ∀ t ∈ Kset (Bl N p) a, cmpA (atomCmp N) t a = .lt := by
  intro t ht
  have ha := hq.psi_arg
  have hγs := hγp.size_lt hγne
  have hσa := hσ.isAtom
  refine Kset_sib_lt hq t (Kset_subset_of (B := Bl N σ) (Bl N p) ha (fun v hv hva hB ↦ ?_) t ht)
  have hvF : OccF (Bl N σ) σ v a := hv.toF
  have hvf : FragS N v := ha.of_occF hvF
  have hvs := hv.size_le
  have han : a.size ≤ n := by
    have := size_pos σ
    simp only [size] at hqm
    omega
  simp only [Bl] at hB ⊢
  rw [ltW_atoms N hva hp.1.1]
  rw [ltW_atoms N hva hσa] at hB
  rcases hvf.atom_cases hva with rfl | rfl | ⟨c, rfl⟩ | h2
  · exact (lt_of_lvS ⟨rfl, hvf⟩ hp.1 (by rw [hp.2]; simp [lvS])).1
  · simp at hB
  · exact (lt_of_lvS ⟨rfl, hvf⟩ hp.1 (by rw [hp.2]; simp [lvS])).1
  · have hv2 : L2S N v := by
      rcases h2 with ⟨c, rfl⟩ | ⟨j, U, rfl⟩ | ⟨m, U, f', c, rfl⟩ <;> exact ⟨⟨rfl, hvf⟩, rfl⟩
    have hvσ : σ = .IN ∨ KeyLtS N v σ := by
      rcases hσ with h | h
      · exact Or.inl h
      · right
        obtain ⟨-, -, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨k', T, rfl, hσf', -, -⟩⟩ := hq.psi_cases
        · simp [isDag] at h
        · simp [isDag] at h
        · have hσn : (Term.dag k' T).size ≤ n := by
            have := size_pos a
            simp only [size] at hqm ⊢
            omega
          exact (H.pf hv2 (L2S.dag hσf') (by omega) hσn).1 hB
    have hsib : ∀ h' e', Chain (.psi σ h' e') v →
        ltAtom N (.psi σ h' e') (.psi σ h e) = true := by
      intro h' e' hc
      have hδF : OccF (Bl N σ) σ (.psi σ h' e') a := hc.occF.trans hvF
      have h1 := H.cb_succ hq hqm hδF
      rcases hqγ with ⟨rfl, rfl⟩ | h2
      · exact h1
      · exact IH.s1 hq hγ hqm (by omega) hδF h2 (by omega)
    have hkey := famKey hγ hσ hv2 hvσ hsib
    exact (IH.pf hv2 hp (by omega) hpm (by simp only [size] at hk; omega)).2
      (hkey.chain_right hγp)

/-! ### Reaching ψ-terms by K_X, and w2 -/

/-- The hypotheses of `Term.F4.Kset_reachF` for X = ψ_σ^f(c), for the atoms of length at most
m0. -/
theorem Full.reachHyp (H : Full N n) (hPF : PFk N (n + 1) k) {σ c : Term} {f : FTerm}
    (hX : FragS N (.psi σ f c)) (hXm : (Term.psi σ f c).size ≤ n + 1) {m0 : ℕ}
    (hm0 : m0 + (Term.psi σ f c).size < k) (hm0n : m0 ≤ n) :
    ReachHyp N m0 (Bl N (.psi σ f c)) (Bl N σ) := by
  have hXa : AtomS N (.psi σ f c) := ⟨rfl, hX⟩
  obtain ⟨-, -, ⟨rfl, rfl, -⟩ | hσ'⟩ := hX.psi_cases
  · -- σ = Ω: X is below every atom on a higher level
    have hlow : ∀ v, AtomS N v → 0 < lvS v → Bl N (.psi .Omega .nil c) v = false := by
      intro v hv hl
      simp only [Bl]
      rw [ltW_atoms N hv.1 rfl]
      exact (lt_of_lvS hXa hv (by simpa [lvS] using hl)).2
    refine ⟨fun v hvf hva _ hB ↦ ?_, fun k T f' a hd _ hB _ ↦ ?_, fun j T hd _ hB _ ↦ ?_,
      fun k T f' a hd _ hB ↦ ?_⟩
    · rcases hvf.atom_cases hva with rfl | rfl | ⟨e, rfl⟩ | h2
      · exact hlow _ ⟨rfl, hvf⟩ (by simp [lvS])
      · exact hlow _ ⟨rfl, hvf⟩ (by simp [lvS])
      · simp only [Bl] at hB
        rw [ltW_atoms N rfl rfl, ltAtom_psi_sub] at hB
        cases hB
      · refine hlow _ ⟨hva, hvf⟩ ?_
        rcases h2 with ⟨e, rfl⟩ | ⟨j, U, rfl⟩ | ⟨m, U, f', e, rfl⟩ <;> simp
    · rw [hlow _ ⟨rfl, hd⟩ (by simp)] at hB; cases hB
    · rw [hlow _ ⟨rfl, hd⟩ (by simp)] at hB; cases hB
    · rw [hlow _ ⟨rfl, hd.psiD_sub⟩ (by simp)] at hB; cases hB
  -- σ = I_N or a †-term: X is on the level of I_N
  have hσ : SubL2 σ := by
    rcases hσ' with ⟨rfl, -⟩ | ⟨k', T, rfl, -⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hX2 := psi_l2 hσ hX
  have pfX : ∀ v, L2S N v → v.size ≤ m0 →
      (ltAtom N v (.psi σ f c) = true ↔ KeyLtS N v (.psi σ f c)) :=
    fun v hv hvm ↦ hPF hv hX2 (by omega) hXm (by omega)
  have hBl : ∀ v, v.isAtom = true →
      Bl N (.psi σ f c) v = ltAtom N v (.psi σ f c) := fun v hv ↦ ltW_atoms N hv rfl
  refine ⟨fun v hvf hva hvm hB ↦ ?_, fun k T f' a hd hdm hB hT0 ↦ ?_, fun j T hd hdm hB hT0 ↦ ?_,
    fun k T f' a hd hdm hB ↦ ?_⟩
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
        rcases h2 with ⟨e, rfl⟩ | ⟨j, U, rfl⟩ | ⟨m, U, f', e, rfl⟩ <;> exact ⟨⟨rfl, hvf⟩, rfl⟩
      simp only [Bl] at hB
      rw [ltW_atoms N hva (hσ.isAtom)] at hB
      rcases hσ' with ⟨rfl, -⟩ | ⟨k', T, rfl, hσf, -, -⟩
      · rw [ltAtom_IN N (fun h ↦ by rw [h] at hv2; exact absurd hv2.2 (by simp [lvS]))] at hB
        cases hB
      · -- v is σ or above σ, hence above X
        have hσn : (Term.dag k' T).size ≤ n := by
          have := size_pos c
          simp only [size] at hXm ⊢
          omega
        have hσ2 : L2S N (.dag k' T) := L2S.dag hσf
        have hkv : KeyLtS N (.psi (.dag k' T) f c) v := by
          by_cases he : v = .dag k' T
          · subst he
            exact keyLtS_psi_sub f c hσf.1
          · have h1 : ¬ KeyLtS N v (.dag k' T) := fun h ↦ by
              rw [(H.pf hv2 hσ2 (by omega) hσn).2 h] at hB
              cases hB
            have h2 := (H.keyTri hσ2.b2 hv2.b2 (by omega) (by omega) (Ne.symm he)).resolve_right h1
            exact keyLtS_psi_of_sub f c hσf.1 h2
        exact H.not_lt_of_keyk hPF hv2 hX2 (by omega) hXm (by omega) hkv
  · rw [hBl _ rfl] at hB
    rw [hBl _ (hd.psiD_sub.dag_base.isAtom_of_ne hT0)]
    have hd2 : L2S N (.psi (.dag k T) f' a) := L2S.psiD hd
    have hT2 : L2S N T := hd.psiD_sub.dag_base.resolve_left hT0
    have hTs : T.size ≤ m0 := by simp only [size] at hdm; omega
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
      simp only [size] at hdm ⊢
      omega
    exact (pfX _ (L2S.psiD hd) hdm).2
      (keyLtS_psi_of_sub f' a hd.psiD_sub.1 ((pfX _ hS2 hSs).1 hB))

/-- w2: if γ = ψ_σ^f(c) < β = ψ_σ^g(b) holds by case 5(c), some ψ_σ^h(z) ⊑_F b is not below
γ. -/
theorem Full.w2 (H : Full N n) (hPF : PFk N (n + 1) k) {σ c b : Term} {f g : FTerm}
    (hγ : FragS N (.psi σ f c)) (hβ : FragS N (.psi σ g b))
    (hγm : (Term.psi σ f c).size ≤ n + 1) (hβm : (Term.psi σ g b).size ≤ n + 1)
    (hk : (Term.psi σ f c).size + (Term.psi σ g b).size ≤ k)
    (hbc : cmpA (atomCmp N) b c = .lt) (hK : kGe (atomCmp N) (.psi σ f c) [σ, b] c = true) :
    ∃ h z, OccF (Bl N σ) σ (.psi σ h z) b ∧
      ltAtom N (.psi σ h z) (.psi σ f c) = false := by
  have hb := hβ.psi_arg
  have hc := hγ.psi_arg
  have hσf := hγ.psi_sub
  have hbn : b.size ≤ n := by
    have := size_pos σ
    simp only [size] at hβm
    omega
  have hcn : c.size ≤ n := by
    have := size_pos σ
    simp only [size] at hγm
    omega
  obtain ⟨x, hx, t, ht, hct⟩ := kGe_iff.1 hK
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with hx | hx
  · rw [hx, H.Kset_q_sub hγ hγm] at ht
    simp at ht
  rw [hx] at ht
  obtain ⟨τ, g', hu, huB⟩ := occ_of_mem_KsetS (Bl N (.psi σ f c)) hb ht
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
  have hγa : AtomS N (.psi σ f c) := ⟨rfl, hγ⟩
  simp only [Bl] at hwσ hwγ
  rw [ltW_atoms N hwa rfl] at hwγ
  obtain ⟨-, -, ⟨rfl, rfl, -⟩ | hσ'⟩ := hγ.psi_cases
  · -- σ = Ω: w is a ψ_Ω-term
    rw [ltW_atoms N hwa rfl] at hwσ
    rcases hwf.atom_cases hwa with rfl | rfl | ⟨z, rfl⟩ | h2
    · simp at hwσ
    · simp at hwσ
    · exact ⟨.nil, z, hwF, hwγ⟩
    · exfalso
      have : lvS w = 2 := by
        rcases h2 with ⟨e, rfl⟩ | ⟨j, U, rfl⟩ | ⟨m, U, f', e, rfl⟩ <;> rfl
      rw [(lt_of_lvS ⟨rfl, hσf⟩ ⟨hwa, hwf⟩ (by rw [this]; simp [lvS])).2] at hwσ
      cases hwσ
  have hσ : SubL2 σ := by
    rcases hσ' with ⟨rfl, -⟩ | ⟨k', T, rfl, -⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hσa := hσ.isAtom
  rw [ltW_atoms N hwa hσa] at hwσ
  have hγ2 := psi_l2 hσ hγ
  -- w is on the level of I_N
  have hw2 : L2S N w := by
    rcases hwf.atom_cases hwa with rfl | rfl | ⟨z, rfl⟩ | h2
    · rw [(lt_of_lvS ⟨rfl, hwf⟩ hγ2.1 (by rw [hγ2.2]; simp [lvS])).1] at hwγ; cases hwγ
    · simp at hwσ
    · rw [(lt_of_lvS ⟨rfl, hwf⟩ hγ2.1 (by rw [hγ2.2]; simp [lvS])).1] at hwγ; cases hwγ
    · rcases h2 with ⟨e, rfl⟩ | ⟨j, U, rfl⟩ | ⟨m, U, f', e, rfl⟩ <;> exact ⟨⟨rfl, hwf⟩, rfl⟩
  have hwn : w.size ≤ n := by omega
  have hnk : ¬ KeyLtS N w (.psi σ f c) := fun h ↦ by
    rw [(hPF hw2 hγ2 (by omega) hγm (by simp only [size] at hk ⊢; omega)).2 h] at hwγ
    cases hwγ
  by_cases hwe : w = .psi σ f c
  · subst hwe
    exact ⟨f, c, hwF, by simp⟩
  have hkγ := (H.keyTri hγ2.b2 hw2.b2 hγm (by omega) (Ne.symm hwe)).resolve_right hnk
  have hasym : ∀ h e, (h = f ∧ e = c) ∨ ltAtom N (.psi σ f c) (.psi σ h e) = true →
      FragS N (.psi σ h e) → (Term.psi σ h e).size ≤ n + 1 →
      ltAtom N (.psi σ h e) (.psi σ f c) = false := by
    intro h e he hef hem
    rcases he with ⟨rfl, rfl⟩ | h1
    · simp
    · exact H.sibAsym1 ⟨σ, f, c, h, e, rfl, rfl⟩ hγ hef hγm hem h1
  rcases hσ' with ⟨rfl, rfl, -⟩ | ⟨k', T, rfl, -, -, -⟩
  · -- σ = I_N: the root of w
    rw [keyLtS_psiI_left] at hkγ
    have hρ := hw2.b2.chain_root
    rcases hw2.b2.root with h0 | ⟨r, hr, hrf⟩
    · rw [h0] at hkγ
      rcases hkγ with h | ⟨h, -⟩
      · exact absurd h (cmpA_zero_ne_lt (N := N) _)
      · cases h
    rw [hr] at hρ hkγ
    refine ⟨.nil, r, hρ.occF.trans hwF, hasym .nil r ?_ hrf (le_trans hρ.size_le (by omega))⟩
    rcases hkγ with h | ⟨h, -⟩
    · exact Or.inr ((cmpA_lt_iff_ltAtom (N := N) rfl rfl).1 h)
    · left
      simp only [psi.injEq, true_and] at h
      exact ⟨rfl, h.symm⟩
  · -- σ = T^{†k'}: the interval lemma
    have hσ2 : L2S N (.dag k' T) := L2S.dag hσf
    have hσn : (Term.dag k' T).size ≤ n := by
      have := size_pos c
      simp only [size] at hγm ⊢
      omega
    have hwS := (H.pf hw2 hσ2 hwn hσn).1 hwσ
    obtain ⟨h, e, he, he'⟩ := keyLtS_interval hw2.b2 hγ
      (fun u v hu hv hs huv ↦ H.sibAsym1 hs (Chain.frag_size hu hγ2.b2).1
        (Chain.frag_size hv hw2.b2).1 (le_trans hu.size_le hγm) (by have := hv.size_le; omega)
        huv) hkγ hwS
    exact ⟨h, e, he.occF.trans hwF, hasym h e he' ((Chain.b2s he hw2.b2).frag)
      (by have := he.size_le; omega)⟩

end Kit

end F4

end Term

end PiNColl
