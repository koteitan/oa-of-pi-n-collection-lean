import PiNColl.Notation.PsiF.LxF

/-!
# The fragment with ψ_S^f for †-terms S: the statements of the induction

`Term.F4.Full N n` collects what the induction on the length n proves:
* the order of atoms is a strict linear order on the atoms of length at most n;
* on the level of I_N it is the key order (`Term.F4.PFle`);
* a ψ-term ψ_σ^h(e) ⊑_F a is below ψ_σ^g(a) (`Term.F4.CBle`);
* K_q(a) < a for q = ψ_{T^{†k}}^g(a) (`Term.F4.KFle`).

The last one gives the order of ψ-terms with a common subscript and a common argument:
ψ_σ^f(a) < ψ_σ^g(a) iff f <^0_lx g (`Term.F4.Full.sib_eq_iff`).
-/

namespace PiNColl

namespace Term

namespace F4

section KFacts

variable {N : ℕ}

/-- K_X of an atom below X is empty. -/
theorem Kset_of_below {B : Term → Bool} {c : Term} (hc : FragS N c) (ha : c.isAtom = true)
    (hB : B c = true) : Kset B c = [] := by
  rcases hc.atom_cases ha with rfl | rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨j, T, rfl⟩ | ⟨k, T, f, a, rfl⟩
  · rfl
  · rfl
  · simp [Kset_psi, hB]
  · simp [Kset_psi, hB]
  · simp [hB]
  · simp [Kset_psi, hB]

/-- Every atom of the fragment other than I_N is below I_N, so K_{I_N} is empty. -/
theorem Kset_IN_nil : ∀ {c : Term}, FragS N c → Kset (Bl N .IN) c = []
  | .zero, _ => rfl
  | .Omega, _ => rfl
  | .IN, _ => rfl
  | .add a b, hc => by simp [Kset, Kset_IN_nil hc.2.1, Kset_IN_nil hc.2.2]
  | .phi a b, hc => by simp [Kset, Kset_IN_nil hc.2.1, Kset_IN_nil hc.2.2]
  | .psi σ f a, hc => by
    refine Kset_of_below hc rfl ?_
    have := cmpA_lt_of N (x := .psi σ f a) (y := .IN) rfl rfl (by simp) (ltAtom_IN N (by simp))
    simp [ltW, this]
  | .dag j a, hc => by
    refine Kset_of_below hc rfl ?_
    have := cmpA_lt_of N (x := .dag j a) (y := .IN) rfl rfl (by simp) (ltAtom_IN N (by simp))
    simp [ltW, this]

/-- K_X(u) ⊆ K_X(c) for u occurring in c through atoms not below X. -/
theorem Kset_of_occNB {B : Term → Bool} {u : Term} : ∀ {c : Term}, OccNB B u c → FragS N c →
    ∀ t ∈ Kset B u, t ∈ Kset B c
  | _, .refl, _, t, ht => ht
  | _, .addL h, hc, t, ht => by simp [Kset, Kset_of_occNB h hc.2.1 t ht]
  | _, .addR h, hc, t, ht => by simp [Kset, Kset_of_occNB h hc.2.2 t ht]
  | _, .phiL h, hc, t, ht => by simp [Kset, Kset_of_occNB h hc.2.1 t ht]
  | _, .phiR h, hc, t, ht => by simp [Kset, Kset_of_occNB h hc.2.2 t ht]
  | _, .sub hB h, hc, t, ht => by
    simp [Kset_psi, hB, Kset_of_occNB h hc.psi_sub t ht]
  | _, .arg hB h, hc, t, ht => by
    simp [Kset_psi, hB, Kset_of_occNB h hc.psi_arg t ht]
  | _, .base hB h, hc, t, ht => by
    simp [hB, Kset_of_occNB h hc.2.2 t ht]

/-- The argument of a ψ-term not below X that occurs in c through atoms not below X is in
K_X(c). -/
theorem mem_Kset_of_occNB {B : Term → Bool} {τ : Term} {g : FTerm} {e c : Term}
    (h : OccNB B (.psi τ g e) c) (hc : FragS N c) (hB : B (.psi τ g e) = false) :
    e ∈ Kset B c :=
  Kset_of_occNB h hc e (by simp [Kset_psi, hB])

/-- An occurrence through +, φ, the arguments of ψ_σ, the atoms not below σ and the links is an
occurrence through atoms not below X, if every atom that contains x so is not below X. -/
theorem OccF.toNB {Bσ : Term → Bool} {σ x : Term} (B : Term → Bool) {c : Term}
    (h : OccF Bσ σ x c) (hc : FragS N c)
    (hB : ∀ d, OccF Bσ σ x d → FragS N d → d.isAtom = true → d.size ≤ c.size → B d = false) :
    OccNB B x c := by
  induction h with
  | refl => exact .refl
  | addL h ih =>
    exact .addL (ih hc.2.1 fun d h1 h2 h3 h4 ↦ hB d h1 h2 h3 (by simp only [size]; omega))
  | addR h ih =>
    exact .addR (ih hc.2.2 fun d h1 h2 h3 h4 ↦ hB d h1 h2 h3 (by simp only [size]; omega))
  | phiL h ih =>
    exact .phiL (ih hc.2.1 fun d h1 h2 h3 h4 ↦ hB d h1 h2 h3 (by simp only [size]; omega))
  | phiR h ih =>
    exact .phiR (ih hc.2.2 fun d h1 h2 h3 h4 ↦ hB d h1 h2 h3 (by simp only [size]; omega))
  | sib h ih =>
    exact .arg (hB _ (.sib h) hc rfl le_rfl)
      (ih hc.psi_arg fun d h1 h2 h3 h4 ↦ hB d h1 h2 h3 (by simp only [size]; omega))
  | hsub hb h ih =>
    exact .sub (hB _ (.hsub hb h) hc rfl le_rfl)
      (ih hc.psi_sub fun d h1 h2 h3 h4 ↦ hB d h1 h2 h3 (by simp only [size]; omega))
  | harg hb h ih =>
    exact .arg (hB _ (.harg hb h) hc rfl le_rfl)
      (ih hc.psi_arg fun d h1 h2 h3 h4 ↦ hB d h1 h2 h3 (by simp only [size]; omega))
  | @link k T f a h ih =>
    have hσ := hc.psi_sub
    exact .sub (hB _ (.link h) hc rfl le_rfl) (.base (hB _ (.base h) hσ rfl
      (by simp only [size]; omega))
      (ih hσ.2.2 fun d h1 h2 h3 h4 ↦ hB d h1 h2 h3 (by simp only [size]; omega)))
  | base h ih =>
    exact .base (hB _ (.base h) hc rfl le_rfl)
      (ih hc.2.2 fun d h1 h2 h3 h4 ↦ hB d h1 h2 h3 (by simp only [size]; omega))

/-- K_X along a chain: K_X(γ) ⊆ K_X(p) if the terms on the way are not below X. -/
theorem Kset_chain {B : Term → Bool} {γ : Term} : ∀ {p : Term}, Chain γ p → FragS N p →
    (∀ c, Chain γ c → FragS N c → c.size ≤ p.size → B c = false) →
    ∀ t ∈ Kset B γ, t ∈ Kset B p
  | _, .refl, _, _, t, ht => ht
  | _, @Chain.dag _ j T h, hp, hB, t, ht => by
    have h1 := hB _ (.dag h) hp le_rfl
    rw [Kset_dag', h1]
    exact Kset_chain h hp.2.2 (fun c hc hf hs ↦ hB c hc hf (by simp only [size]; omega)) t ht
  | _, @Chain.psi _ k T f a h, hp, hB, t, ht => by
    have hσ := hp.psiD_sub
    have h1 := hB _ (.psi h) hp le_rfl
    have h2 := hB _ (.dag h) hσ (by simp only [size]; omega)
    rw [Kset_psi, h1]
    simp only [Bool.false_eq_true, if_false, List.mem_cons, List.mem_append]
    refine Or.inr (Or.inl (Or.inl ?_))
    rw [Kset_dag', h2]
    exact Kset_chain h hσ.2.2 (fun c hc hf hs ↦ hB c hc hf (by simp only [size]; omega)) t ht

end KFacts

/-! ### Keys of ψ-terms with a common subscript -/

section SibKeys

variable {N : ℕ}

/-- For ψ-terms with a common subscript, the key order is the order of atoms. -/
theorem keyLtS_sib {σ b a : Term} {f g : FTerm} (hb : FragS N (.psi σ f b)) (hσ : SubL2 σ) :
    KeyLtS N (.psi σ f b) (.psi σ g a) ↔ ltAtom N (.psi σ f b) (.psi σ g a) = true := by
  obtain ⟨-, -, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨k, T, rfl, hσ', -⟩⟩ := hb.psi_cases
  · rcases hσ with h | h <;> simp [isDag] at h
  · unfold KeyLtS
    simp only [rootS_psiI, stepsS_psiI, List.not_lex_nil, and_false, or_false]
    exact cmpA_lt_iff_ltAtom (N := N) rfl rfl
  · unfold KeyLtS
    simp only [rootS_psiD, stepsS_psiD, cmpA_root_self, reduceCtorEq, true_and, false_or]
    rw [lex_append_left_iff (fun s _ ↦ StepLt.irrefl N s)]
    simp only [List.cons_lex_cons_iff, List.not_lex_nil, and_false, or_false]
    constructor
    · rintro (h | ⟨k', x, y, e1, e2, h⟩)
      · simp [Step.lvl] at h
      · simp only [Step.P.injEq] at e1 e2
        rw [e1.2, e2.2]
        exact h
    · exact fun h ↦ Or.inr ⟨_, _, _, rfl, rfl, h⟩

/-- An atom with ψ_σ^f(b) < ψ_σ^g(a) on its chain is below ψ_σ^g(a). -/
theorem keyLtS_desc {σ b a w : Term} {f g : FTerm} (hb : FragS N (.psi σ f b)) (hσ : SubL2 σ)
    (h : ltAtom N (.psi σ f b) (.psi σ g a) = true) (hw : Chain (.psi σ f b) w) :
    KeyLtS N w (.psi σ g a) := by
  have hk := (keyLtS_sib (g := g) (a := a) hb hσ).2 h
  obtain ⟨l, hl⟩ := hw.steps
  unfold KeyLtS at hk ⊢
  rw [hw.rootS_eq, hl]
  rcases hk with hk | ⟨h1, h2⟩
  · exact Or.inl hk
  · refine Or.inr ⟨h1, ?_⟩
    obtain ⟨-, -, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨k, T, rfl, -, -⟩⟩ := hb.psi_cases
    · rcases hσ with h | h <;> simp [isDag] at h
    · simp at h2
    · simp only [stepsS_psiD, List.append_assoc, List.singleton_append] at h2 ⊢
      rw [lex_append_left_iff (fun s _ ↦ StepLt.irrefl N s)] at h2 ⊢
      simp only [List.cons_lex_cons_iff, List.not_lex_nil, and_false, or_false] at h2
      exact List.Lex.rel h2

/-- An atom with ψ_{U^{†m}}^f(e) on its chain is below U^{†m}. -/
theorem keyLtS_desc_sub {m : ℕ} {U : Term} {f : FTerm} {e w : Term} (hm : 0 < m)
    (hw : Chain (.psi (.dag m U) f e) w) : KeyLtS N w (.dag m U) := by
  obtain ⟨l, hl⟩ := hw.steps
  unfold KeyLtS
  rw [hw.rootS_eq, hl]
  simp only [rootS_psiD, rootS_dag, stepsS_psiD, stepsS_dag, List.append_assoc,
    List.singleton_append]
  refine Or.inr ⟨by simp, ?_⟩
  rw [lex_append_left_iff (fun s _ ↦ StepLt.irrefl N s)]
  exact List.Lex.rel (StepLt.of_lvl (by simp [Step.lvl]; omega))

end SibKeys

/-! ### The statements -/

section Stmt

/-- On the level of I_N the order of atoms of length at most n is the key order. -/
def PFle (N n : ℕ) : Prop :=
  ∀ {x y : Term}, L2S N x → L2S N y → x.size ≤ n → y.size ≤ n →
    (ltAtom N x y = true ↔ KeyLtS N x y)

/-- ψ_σ^h(e) ⊑_F a is below ψ_σ^g(a), for ψ_σ^g(a) of length at most n. -/
def CBle (N n : ℕ) : Prop :=
  ∀ {σ a e : Term} {g h : FTerm}, FragS N (.psi σ g a) → (Term.psi σ g a).size ≤ n →
    OccF (Bl N σ) σ (.psi σ h e) a → ltAtom N (.psi σ h e) (.psi σ g a) = true

/-- K_q(a) < a for q = ψ_{T^{†k}}^g(a). -/
def KFat (N : ℕ) (x : Term) : Prop :=
  ∀ k T g a, x = .psi (.dag k T) g a → ∀ t ∈ Kset (Bl N x) a, cmpA (atomCmp N) t a = .lt

/-- K_q(a) < a for q = ψ_{T^{†k}}^g(a) of length at most n. -/
def KFle (N n : ℕ) : Prop := ∀ {x : Term}, FragS N x → x.size ≤ n → KFat N x

/-- What the induction proves for the length n. -/
structure Full (N n : ℕ) : Prop where
  lin : LinLeS N n
  pf : PFle N n
  cb : CBle N n
  kf : KFle N n

variable {N n : ℕ}

theorem Chain.frag_size {u x : Term} (hu : Chain u x) (hx : B2S N x) :
    FragS N u ∧ u.size ≤ x.size :=
  ⟨(Chain.b2s hu hx).frag, hu.size_le⟩

theorem L2S.ne_zero {x : Term} (h : L2S N x) : x ≠ .zero := by
  rintro rfl
  exact absurd h.1.1 (by simp [isAtom])

theorem B2S.l2 {x : Term} (h : B2S N x) (h0 : x ≠ .zero) : L2S N x := h.resolve_left h0

/-- The link of σ = T^{†k} is below σ. -/
theorem Full.subOK (H : Full N n) {σ : Term} (hσ : FragS N σ) (hs : σ.size ≤ n) :
    SubOK N σ := by
  rintro k T rfl
  have hT := hσ.dag_base
  by_cases h0 : T = .zero
  · subst h0
    exact cmpA_zero_right (by simp)
  have hT2 := hT.l2 h0
  have hσ2 : L2S N (.dag k T) := L2S.dag hσ
  have hne : T ≠ .dag k T := fun h ↦ by
    have := congrArg size h
    simp only [size] at this
    omega
  have hTs : T.size ≤ n := by simp only [size] at hs; omega
  have hlt := (H.pf hT2 hσ2 hTs hs).2 ((Chain.dag .refl).keyLtS hne)
  exact cmpA_gt_of N rfl hT2.1.1 (Ne.symm hne) (H.lin.asymm hT2.1 hσ2.1 hTs hs hlt)

theorem Full.subOK_psi (H : Full N n) {σ : Term} {f : FTerm} {a : Term}
    (h : FragS N (.psi σ f a)) (hs : (Term.psi σ f a).size ≤ n + 1) : SubOK N σ := by
  rintro k T rfl
  have hσ := h.psi_sub
  have := size_pos a
  exact H.subOK hσ (by simp only [size] at hs ⊢; omega) k T rfl

/-- For ψ-terms with a common subscript and a common argument at length n + 1: K_δ(fld f) ≥ a iff
not K_δ(fld f) < a. -/
theorem Full.kGe_fld_eq (H : Full N n) {σ a δ : Term} {f : FTerm} (hu : FragS N (.psi σ f a))
    (hun : (Term.psi σ f a).size ≤ n + 1) :
    kGe (atomCmp N) δ f.fld a = !kLt (atomCmp N) δ f.fld a := by
  have ha := hu.psi_arg
  have := size_pos σ
  have hsz : a.size ≤ n := by simp only [size] at hun; omega
  refine kGe_eq_not_kLt' δ a f.fld fun x hx t ht ↦ ?_
  have ht' : t ∈ Kset (Bl N δ) a := KsetF_sub (Bl N δ) hu t ((mem_flatMap_fld _ f t).1
    (List.mem_flatMap.2 ⟨x, hx, ht⟩))
  obtain ⟨htf, hts⟩ := frag_of_mem_KsetS (Bl N δ) ha ht'
  exact H.lin.cmp_swap htf ha (by omega) hsz

/-- K_q(fld f) < a for q = ψ_σ^g(a) with K_q(a) < a. -/
theorem kLt_fld_of_kf {σ a : Term} {f g : FTerm} (hu : FragS N (.psi σ f a))
    (hk : ∀ t ∈ Kset (Bl N (.psi σ g a)) a, cmpA (atomCmp N) t a = .lt) :
    kLt (atomCmp N) (.psi σ g a) f.fld a = true :=
  kLt_iff.2 fun x hx t ht ↦ hk t (KsetF_sub _ hu t ((mem_flatMap_fld _ f t).1
    (List.mem_flatMap.2 ⟨x, hx, ht⟩)))

/-- ψ-terms with a common subscript and a common argument at length n + 1:
ψ_σ^f(a) < ψ_σ^g(a) iff K_{ψ_σ^g(a)}(fld f) < a and f <_lx g, or K_{ψ_σ^f(a)}(fld g) ≮ a. -/
theorem Full.sib_eq_iff (H : Full N n) {σ a : Term} {f g : FTerm} (hu : FragS N (.psi σ f a))
    (hv : FragS N (.psi σ g a)) (hun : (Term.psi σ f a).size ≤ n + 1)
    (hvn : (Term.psi σ g a).size ≤ n + 1) (hfg : f ≠ g) :
    ltAtom N (.psi σ f a) (.psi σ g a) = true ↔
      (kLt (atomCmp N) (.psi σ g a) f.fld a = true ∧ LexF N f g) ∨
        kLt (atomCmp N) (.psi σ f a) g.fld a = false := by
  have hok := H.subOK_psi hu hun
  have hne : Term.psi σ f a ≠ .psi σ g a := fun e ↦ hfg (by cases e; rfl)
  rw [lt_sib_iff hu hv hok hne, H.kGe_fld_eq hv hvn,
    lxLt_iff_lexF H.lin (hu.fokn hun) (hv.fokn hvn)]
  simp

/-- Trichotomy of ψ-terms with a common subscript at length n + 1. -/
theorem Full.sibTri (H : Full N n) {u v : Term} (hs : Sib u v) (hu : FragS N u)
    (hv : FragS N v) (hun : u.size ≤ n + 1) (hvn : v.size ≤ n + 1) (hne : u ≠ v) :
    ltAtom N u v = true ∨ ltAtom N v u = true := by
  obtain ⟨σ, f, b, g, a, rfl, rfl⟩ := hs
  by_cases hba : b = a
  · subst hba
    have hfg : f ≠ g := fun e ↦ hne (by rw [e])
    rw [H.sib_eq_iff hu hv hun hvn hfg, H.sib_eq_iff hv hu hvn hun (Ne.symm hfg)]
    rcases hA : kLt (atomCmp N) (.psi σ g b) f.fld b <;>
      rcases hB : kLt (atomCmp N) (.psi σ f b) g.fld b
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl (Or.inr rfl)
    · rcases LexF.tri H.lin (hu.fokn hun) (hv.fokn hvn) hfg with h | h
      · exact Or.inl (Or.inl ⟨rfl, h⟩)
      · exact Or.inr (Or.inl ⟨rfl, h⟩)
  have := H.lin.triSib hu hv hun hvn hba (H.subOK_psi hu hun)
  cases h : ltAtom N (.psi σ f b) (.psi σ g a)
  · rw [h] at this; exact Or.inr this
  · exact Or.inl rfl

/-- Asymmetry of ψ-terms with a common subscript at length n + 1, if K_q(a) < a for one of
them. -/
theorem Full.sibAsym (H : Full N n) {u v : Term} (hs : Sib u v) (hu : FragS N u)
    (hv : FragS N v) (hun : u.size ≤ n + 1) (hvn : v.size ≤ n + 1) (hk : KFat N u ∨ KFat N v)
    (h : ltAtom N u v = true) : ltAtom N v u = false := by
  obtain ⟨σ, f, b, g, a, rfl, rfl⟩ := hs
  by_cases hba : b = a
  · subst hba
    by_cases hfg : f = g
    · subst hfg; simp at h
    have hσd : ∃ k T, σ = .dag k T := by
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
    obtain ⟨k, T, rfl⟩ := hσd
    have hAB : kLt (atomCmp N) (.psi (.dag k T) g b) f.fld b = true ∨
        kLt (atomCmp N) (.psi (.dag k T) f b) g.fld b = true :=
      (hk.imp (fun hk ↦ kLt_fld_of_kf hv (hk k T f b rfl))
        (fun hk ↦ kLt_fld_of_kf hu (hk k T g b rfl))).symm
    rw [H.sib_eq_iff hu hv hun hvn hfg] at h
    cases hl : ltAtom N (.psi (.dag k T) g b) (.psi (.dag k T) f b)
    · rfl
    rw [H.sib_eq_iff hv hu hvn hun (Ne.symm hfg)] at hl
    rcases hA : kLt (atomCmp N) (.psi (.dag k T) g b) f.fld b <;>
      rcases hB : kLt (atomCmp N) (.psi (.dag k T) f b) g.fld b <;>
      simp [hA, hB] at hAB h hl
    exact absurd hl (LexF.asymm H.lin (hu.fokn hun) (hv.fokn hvn) h)
  rw [H.lin.triSib hu hv hun hvn hba (H.subOK_psi hu hun), h]
  rfl

theorem Full.keyTri (H : Full N n) {x y : Term} (hx : B2S N x) (hy : B2S N y)
    (hxn : x.size ≤ n + 1) (hyn : y.size ≤ n + 1) (hne : x ≠ y) :
    KeyLtS N x y ∨ KeyLtS N y x :=
  keyLtS_tri hx hy hne fun _ _ hu hv hs huv ↦
    H.sibTri hs (Chain.frag_size hu hx).1 (Chain.frag_size hv hy).1 (le_trans hu.size_le hxn)
      (le_trans hv.size_le hyn) huv

/-- Asymmetry of the key order at length n + 1, given K_q(a) < a at a length m that covers x or
y. -/
theorem Full.keyAsym (H : Full N n) {m : ℕ} (hk : KFle N m) {x y : Term} (hx : B2S N x)
    (hy : B2S N y) (hxn : x.size ≤ n + 1) (hyn : y.size ≤ n + 1) (hm : x.size ≤ m ∨ y.size ≤ m)
    (h : KeyLtS N x y) : ¬ KeyLtS N y x :=
  keyLtS_asymm hx hy (fun _ _ hu hv hs huv ↦
    H.sibAsym hs (Chain.frag_size hu hx).1 (Chain.frag_size hv hy).1 (le_trans hu.size_le hxn)
      (le_trans hv.size_le hyn)
      (hm.imp (fun h' ↦ hk (Chain.frag_size hu hx).1 (le_trans hu.size_le h'))
        (fun h' ↦ hk (Chain.frag_size hv hy).1 (le_trans hv.size_le h'))) huv) h

/-- On atoms of length at most n: not below iff above or equal. -/
theorem Full.not_lt_of_key (H : Full N n) {x y : Term} (hx : L2S N x) (hy : L2S N y)
    (hxn : x.size ≤ n) (hyn : y.size ≤ n) (h : KeyLtS N y x) : ltAtom N x y = false := by
  cases hl : ltAtom N x y
  · rfl
  · exact absurd ((H.pf hx hy hxn hyn).1 hl)
      (H.keyAsym H.kf (Or.inr hy) (Or.inr hx) (by omega) (by omega) (Or.inl hyn) h)

end Stmt

end F4

end Term

end PiNColl
