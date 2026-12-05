import PiNColl.Notation.PsiF.Chain

/-!
# The fragment with ψ_S^f for †-terms S: linearity up to a length

`Term.F4.LinLeS N n` states that the order of atoms is a strict linear order on the atoms of the
fragment of length at most n. This file derives from it the comparison of terms of length at most
n, and the order of ψ-terms with a common subscript: for different arguments it is the order of
Definition 3.35(5b)–(5c) as for f = ∅, and for equal arguments it is given by 5(e)–(f).
-/

namespace PiNColl

namespace Term

namespace F4

section Lin

variable {N : ℕ}

/-- < is a strict linear order on the atoms of the fragment of length at most n. -/
structure LinLeS (N n : ℕ) : Prop where
  tri : ∀ {x y : Term}, AtomS N x → AtomS N y → x.size ≤ n → y.size ≤ n → x ≠ y →
    ltAtom N y x = !ltAtom N x y
  trans : ∀ {x y z : Term}, AtomS N x → AtomS N y → AtomS N z → x.size ≤ n → y.size ≤ n →
    z.size ≤ n → ltAtom N x y = true → ltAtom N y z = true → ltAtom N x z = true

variable {n : ℕ}

theorem LinLeS.asymm (H : LinLeS N n) {x y : Term} (hx : AtomS N x) (hy : AtomS N y)
    (hxn : x.size ≤ n) (hyn : y.size ≤ n) (h : ltAtom N x y = true) : ltAtom N y x = false := by
  by_cases he : x = y
  · subst he; simp at h
  · rw [H.tri hx hy hxn hyn he, h]; rfl

theorem LinLeS.eq_or_lt (H : LinLeS N n) {x y : Term} (hx : AtomS N x) (hy : AtomS N y)
    (hxn : x.size ≤ n) (hyn : y.size ≤ n) (h : ltAtom N x y = false) :
    x = y ∨ ltAtom N y x = true := by
  by_cases he : x = y
  · exact Or.inl he
  · rw [H.tri hx hy hxn hyn he, h]; exact Or.inr rfl

theorem LinLeS.mono (H : LinLeS N n) {m : ℕ} (hm : m ≤ n) : LinLeS N m where
  tri hx hy hxm hym := H.tri hx hy (by omega) (by omega)
  trans hx hy hz hxm hym hzm := H.trans hx hy hz (by omega) (by omega) (by omega)

theorem LinLeS.isLinOn (H : LinLeS N n) {S : Finset Term}
    (hS : ∀ A ∈ S, AtomS N A ∧ A.size ≤ n) : IsLinOn (atomCmp N) S where
  eq_iff A _ B _ := by
    unfold atomCmp atomCmpOf
    by_cases h : A = B
    · subst h; simp
    · cases ltAtom N A B <;> simp [h]
  swap A hA B hB := by
    by_cases h : A = B
    · subst h; simp
    · have ht := H.tri (hS A hA).1 (hS B hB).1 (hS A hA).2 (hS B hB).2 h
      cases hl : ltAtom N A B <;>
        simp [atomCmp, atomCmpOf, h, Ne.symm h, hl, ht]
  trans A hA B hB C hC h1 h2 := by
    rw [atomCmp_eq_lt_iff] at h1 h2 ⊢
    refine ⟨fun hAC ↦ ?_, H.trans (hS A hA).1 (hS B hB).1 (hS C hC).1 (hS A hA).2 (hS B hB).2
      (hS C hC).2 h1.2 h2.2⟩
    subst hAC
    have ht := H.tri (hS A hA).1 (hS B hB).1 (hS A hA).2 (hS B hB).2 h1.1
    rw [h1.2] at ht
    rw [ht] at h2
    cases h2.2

theorem mem_atoms_goodS {x A : Term} (hx : FragS N x) (hxn : x.size ≤ n) (hA : A ∈ x.atoms) :
    AtomS N A ∧ A.size ≤ n :=
  ⟨⟨isAtom_of_mem_atoms hA, hx.of_occF (occF_of_mem_atoms (Bσ := fun _ ↦ true) (σ := .zero) hA)⟩,
    le_trans (occF_of_mem_atoms (Bσ := fun _ ↦ true) (σ := .zero) hA).size_le hxn⟩

theorem LinLeS.cmp_swap (H : LinLeS N n) {x y : Term} (hx : FragS N x) (hy : FragS N y)
    (hxn : x.size ≤ n) (hyn : y.size ≤ n) :
    cmpA (atomCmp N) y x = (cmpA (atomCmp N) x y).swap :=
  cmpA_swap (S := (x.atoms ++ y.atoms).toFinset)
    (H.isLinOn fun A hA ↦ by
      rcases List.mem_append.1 (List.mem_toFinset.1 hA) with h | h
      exacts [mem_atoms_goodS hx hxn h, mem_atoms_goodS hy hyn h])
    (fun A hA ↦ by simp [hA]) (fun A hA ↦ by simp [hA]) hx.nfc hy.nfc

theorem LinLeS.cmp_eq_iff (H : LinLeS N n) {x y : Term} (hx : FragS N x) (hy : FragS N y)
    (hxn : x.size ≤ n) (hyn : y.size ≤ n) : cmpA (atomCmp N) x y = .eq ↔ x = y :=
  cmpA_eq_iff (S := (x.atoms ++ y.atoms).toFinset)
    (H.isLinOn fun A hA ↦ by
      rcases List.mem_append.1 (List.mem_toFinset.1 hA) with h | h
      exacts [mem_atoms_goodS hx hxn h, mem_atoms_goodS hy hyn h])
    (fun A hA ↦ by simp [hA]) (fun A hA ↦ by simp [hA]) hx.nfc

theorem LinLeS.cmp_trans (H : LinLeS N n) {x y z : Term} (hx : FragS N x) (hy : FragS N y)
    (hz : FragS N z) (hxn : x.size ≤ n) (hyn : y.size ≤ n) (hzn : z.size ≤ n)
    (h1 : cmpA (atomCmp N) x y = .lt) (h2 : cmpA (atomCmp N) y z = .lt) :
    cmpA (atomCmp N) x z = .lt :=
  cmpA_trans (S := (x.atoms ++ y.atoms ++ z.atoms).toFinset)
    (H.isLinOn fun A hA ↦ by
      rcases List.mem_append.1 (List.mem_toFinset.1 hA) with h | h
      · rcases List.mem_append.1 h with h | h
        exacts [mem_atoms_goodS hx hxn h, mem_atoms_goodS hy hyn h]
      · exact mem_atoms_goodS hz hzn h)
    (fun A hA ↦ by simp [hA]) (fun A hA ↦ by simp [hA]) (fun A hA ↦ by simp [hA])
    hx.nfc hy.nfc hz.nfc h1 h2

/-- t < a < b, or t < a = b, give t < b. -/
theorem LinLeS.cmp_lt_of_lt_le (H : LinLeS N n) {x y z : Term} (hx : FragS N x)
    (hy : FragS N y) (hz : FragS N z) (hxn : x.size ≤ n) (hyn : y.size ≤ n) (hzn : z.size ≤ n)
    (h1 : cmpA (atomCmp N) x y = .lt) (h2 : cmpA (atomCmp N) y z ≠ .gt) :
    cmpA (atomCmp N) x z = .lt := by
  rcases h : cmpA (atomCmp N) y z with _ | _ | _
  · exact H.cmp_trans hx hy hz hxn hyn hzn h1 h
  · rw [← (H.cmp_eq_iff hy hz hyn hzn).1 h]; exact h1
  · exact absurd h h2

/-- The elements of K_X(xs ++ fld f). -/
theorem mem_flatMap_fld (B : Term → Bool) : ∀ (f : FTerm) (t : Term),
    t ∈ f.fld.flatMap (Kset B) ↔ t ∈ KsetF B f
  | .nil, t => by simp [FTerm.fld, KsetF]
  | .cons c ξ g, t => by
    simp only [FTerm.fld, List.flatMap_cons, List.mem_append, KsetF, mem_flatMap_fld B g t,
      or_assoc]

theorem kLt_fld {δ σ b a : Term} {f : FTerm} {τ : Term} (hb : FragS N (.psi τ f b)) :
    kLt (atomCmp N) δ (σ :: b :: f.fld) a = kLt (atomCmp N) δ [σ, b] a := by
  have key : ∀ t, t ∈ (σ :: b :: f.fld).flatMap (Kset (Bl N δ)) ↔
      t ∈ [σ, b].flatMap (Kset (Bl N δ)) := by
    intro t
    simp only [List.flatMap_cons, List.flatMap_nil, List.mem_append, mem_flatMap_fld,
      List.append_nil]
    constructor
    · rintro (h | h | h)
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inr (KsetF_sub (Bl N δ) hb t h)
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  unfold kLt
  rw [Bool.eq_iff_iff, List.all_eq_true, List.all_eq_true]
  exact ⟨fun h t ht ↦ h t ((key t).2 ht), fun h t ht ↦ h t ((key t).1 ht)⟩

theorem kGe_fld {δ σ b a : Term} {f : FTerm} {τ : Term} (hb : FragS N (.psi τ f b)) :
    kGe (atomCmp N) δ (σ :: b :: f.fld) a = kGe (atomCmp N) δ [σ, b] a := by
  have key : ∀ t, t ∈ (σ :: b :: f.fld).flatMap (Kset (Bl N δ)) ↔
      t ∈ [σ, b].flatMap (Kset (Bl N δ)) := by
    intro t
    simp only [List.flatMap_cons, List.flatMap_nil, List.mem_append, mem_flatMap_fld,
      List.append_nil]
    constructor
    · rintro (h | h | h)
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inr (KsetF_sub (Bl N δ) hb t h)
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  unfold kGe
  rw [Bool.eq_iff_iff, List.any_eq_true, List.any_eq_true]
  exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨t, (key t).1 ht, h⟩, fun ⟨t, ht, h⟩ ↦ ⟨t, (key t).2 ht, h⟩⟩

theorem ltAtom_dag_psi_self {k : ℕ} {T : Term} (hT : marker T = none) (hk : 0 < k) (f : FTerm)
    (a : Term) :
    ltAtom N (.dag k T) (.psi (.dag k T) f a) = leW (atomCmp N) (.dag k T) T := by
  rw [ltAtom_dag_psiD N hT hT f a]
  have h1 : decide (k ≤ k - 1) = false := by simp; omega
  have h2 : decide (k - 1 < k) = true := by simp; omega
  simp [hk, h1]

/-- σ is not below ψ_σ^f(a). -/
theorem leW_sub_psi {σ : Term} {f : FTerm} {a : Term} (hσ : FragS N σ) (hσd : σ.isDag = true)
    (hok : SubOK N σ) : leW (atomCmp N) σ (.psi σ f a) = false := by
  cases σ with
  | dag k T =>
    have hT := hσ.2.2.marker_eq
    have h1 : ltAtom N (.dag k T) (.psi (.dag k T) f a) = false := by
      rw [ltAtom_dag_psi_self hT hσ.1 f a]
      simp [leW, hok k T rfl]
    have := cmpA_gt_of N (x := .dag k T) (y := .psi (.dag k T) f a) rfl rfl (by simp) h1
    simp [leW, this]
  | _ => simp [isDag] at hσd

/-- ψ_σ^f(b) < ψ_σ^g(a) (Definition 3.35(5b)–(5f)) on the fragment. -/
theorem ltAtom_sib {σ b a : Term} {f g : FTerm} (hb : FragS N (.psi σ f b))
    (ha : FragS N (.psi σ g a)) (hok : SubOK N σ) (hne : Term.psi σ f b ≠ .psi σ g a) :
    ltAtom N (.psi σ f b) (.psi σ g a) =
      ((b != a && ((ltW (atomCmp N) b a && kLt (atomCmp N) (.psi σ g a) [σ, b] a) ||
        (ltW (atomCmp N) a b && kGe (atomCmp N) (.psi σ f b) [σ, a] b))) ||
      (b == a && ((kLt (atomCmp N) (.psi σ g a) f.fld a &&
          lxLt (atomCmp N) .IN f.toList g.toList) ||
        kGe (atomCmp N) (.psi σ f b) g.fld b))) := by
  obtain ⟨-, -, ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨k, T, rfl, hσ, -⟩⟩ := hb.psi_cases
  · obtain ⟨-, -, ⟨-, rfl, -⟩ | ⟨h, -⟩ | ⟨k, T, h, -⟩⟩ := ha.psi_cases
    · have hba : b ≠ a := fun e ↦ hne (by rw [e])
      have h := ltAtom_psiL_psiL N .W b a
      have kl := kLt_term_cons (atomCmp N) .W (psiL .W a) [b] a
      have kg := kGe_term_cons (atomCmp N) .W (psiL .W b) [a] b
      simp only [psiL, Lev.term] at h kl kg
      rw [h, kl, kg]
      have h3 : (b == a) = false := by simpa using hba
      simp [h3]
    · cases h
    · cases h
  · obtain ⟨-, -, ⟨h, -⟩ | ⟨-, rfl, -⟩ | ⟨k, T, h, -⟩⟩ := ha.psi_cases
    · cases h
    · have hba : b ≠ a := fun e ↦ hne (by rw [e])
      have h := ltAtom_psiL_psiL N .I b a
      have kl := kLt_term_cons (atomCmp N) .I (psiL .I a) [b] a
      have kg := kGe_term_cons (atomCmp N) .I (psiL .I b) [a] b
      simp only [psiL, Lev.term] at h kl kg
      rw [h, kl, kg]
      have h3 : (b == a) = false := by simpa using hba
      simp [h3]
    · cases h
  · have hT := hσ.2.2.marker_eq
    have h1 := leW_sub_psi (f := g) (a := a) hσ rfl hok
    have h2 : ltW (atomCmp N) (.psi (.dag k T) f b) (.dag k T) = true := by
      have := cmpA_lt_of N (x := .psi (.dag k T) f b) (y := .dag k T) rfl rfl (by simp)
        (ltAtom_psi_sub N _ _ b)
      simp [ltW, this]
    rw [ltAtom_psiD_psiD N hT f b hT g a hne, h1, h2, kLt_fld hb, kGe_fld ha]
    by_cases hba : b = a
    · subst hba
      simp [ltW_self']
    · have h3 : (b == a) = false := by simpa using hba
      simp [h3, hba]

theorem lt_sib_iff {σ b a : Term} {f g : FTerm} (hb : FragS N (.psi σ f b))
    (ha : FragS N (.psi σ g a)) (hok : SubOK N σ) (hne : Term.psi σ f b ≠ .psi σ g a) :
    ltAtom N (.psi σ f b) (.psi σ g a) = true ↔
      (b ≠ a ∧ ((cmpA (atomCmp N) b a = .lt ∧ kLt (atomCmp N) (.psi σ g a) [σ, b] a = true) ∨
        (cmpA (atomCmp N) a b = .lt ∧ kGe (atomCmp N) (.psi σ f b) [σ, a] b = true))) ∨
      (b = a ∧ ((kLt (atomCmp N) (.psi σ g a) f.fld a = true ∧
          lxLt (atomCmp N) .IN f.toList g.toList = true) ∨
        kGe (atomCmp N) (.psi σ f b) g.fld b = true)) := by
  rw [ltAtom_sib hb ha hok hne]
  simp [ltW]

/-- ψ_σ^f(b) < ψ_σ^g(a) for b ≠ a: the order of Definition 3.35(5b)–(5c). -/
theorem lt_sib_iff_ne {σ b a : Term} {f g : FTerm} (hb : FragS N (.psi σ f b))
    (ha : FragS N (.psi σ g a)) (hok : SubOK N σ) (hba : b ≠ a) :
    ltAtom N (.psi σ f b) (.psi σ g a) = true ↔
      (cmpA (atomCmp N) b a = .lt ∧ kLt (atomCmp N) (.psi σ g a) [σ, b] a = true) ∨
        (cmpA (atomCmp N) a b = .lt ∧ kGe (atomCmp N) (.psi σ f b) [σ, a] b = true) := by
  have hne : Term.psi σ f b ≠ .psi σ g a := fun e ↦ hba (by cases e; rfl)
  rw [lt_sib_iff hb ha hok hne]
  simp [hba]

/-- Trichotomy for ψ-terms with a common subscript and different arguments at length n + 1
needs linearity at length n only. -/
theorem LinLeS.triSib (H : LinLeS N n) {σ b a : Term} {f g : FTerm}
    (hx : FragS N (.psi σ f b)) (hy : FragS N (.psi σ g a))
    (hxm : (Term.psi σ f b).size ≤ n + 1)
    (hym : (Term.psi σ g a).size ≤ n + 1) (hba : b ≠ a) (hok : SubOK N σ) :
    ltAtom N (.psi σ g a) (.psi σ f b) = !ltAtom N (.psi σ f b) (.psi σ g a) := by
  have hb := hx.psi_arg
  have ha := hy.psi_arg
  have hσ := hx.psi_sub
  have := size_pos a
  have := size_pos b
  have := size_pos σ
  simp only [size] at hxm hym
  have hsw := H.cmp_swap hb ha (by omega) (by omega)
  have hne' := (H.cmp_eq_iff hb ha (by omega) (by omega)).not.2 hba
  have hsize : ∀ c t, c.size ≤ n - 1 → FragS N c → ∀ δ, t ∈ Kset (Bl N δ) c →
      FragS N t ∧ t.size ≤ n := by
    intro c t hc hcf δ ht
    have := frag_of_mem_KsetS (Bl N δ) hcf ht
    exact ⟨this.1, by omega⟩
  have hK1 := kGe_eq_not_kLt' (N := N) (.psi σ g a) a [σ, b] fun x hx t ht ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · have := hsize x t (by omega) hσ _ ht
      exact H.cmp_swap this.1 ha this.2 (by omega)
    · have := hsize x t (by omega) hb _ ht
      exact H.cmp_swap this.1 ha this.2 (by omega)
  have hK2 := kGe_eq_not_kLt' (N := N) (.psi σ f b) b [σ, a] fun x hx t ht ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · have := hsize x t (by omega) hσ _ ht
      exact H.cmp_swap this.1 hb this.2 (by omega)
    · have := hsize x t (by omega) ha _ ht
      exact H.cmp_swap this.1 hb this.2 (by omega)
  have hne1 : Term.psi σ f b ≠ .psi σ g a := fun e ↦ hba (by cases e; rfl)
  rw [ltAtom_sib hx hy hok hne1, ltAtom_sib hy hx hok (Ne.symm hne1), hK1, hK2]
  have hab : (a != b) = true := by simpa using Ne.symm hba
  have hba' : (b != a) = true := by simpa using hba
  have hab2 : (a == b) = false := by simpa using Ne.symm hba
  have hba2 : (b == a) = false := by simpa using hba
  rw [hab, hba', hab2, hba2]
  simp only [ltW, hsw]
  cases hc : cmpA (atomCmp N) b a
  · simp
  · exact absurd hc hne'
  · simp

end Lin

end F4

end Term

end PiNColl
