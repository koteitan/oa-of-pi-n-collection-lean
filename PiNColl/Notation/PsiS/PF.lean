import PiNColl.Notation.PsiS.Kit

/-!
# The fragment with ψ_S for †-terms S: the key characterization at length n + 1

The step of the inner induction for `Term.PFk`: on the level of I_N, x < y iff x is below y in
the key order, for atoms x, y of length at most n + 1 (`Term.Full.pf_step`). The proof goes
through the nine pairs of kinds of atoms: ψ_{I_N}(a), T^{†j} and ψ_{T^{†k}}(b).
-/

/-- Arithmetic on the lengths of terms. -/
macro "psz" : tactic =>
  `(tactic| first | omega | (simp only [PiNColl.Term.size, PiNColl.FTerm.size] at *; omega))

namespace PiNColl

namespace Term

section PF

variable {N n k : ℕ}

theorem Step.lvl_D (j : ℕ) : (Step.D j).lvl = 2 * j := rfl

theorem Step.lvl_P (i : ℕ) (x : Term) : (Step.P i x).lvl = 2 * i + 1 := rfl

theorem leW_atoms_iff {x y : Term} (hx : x.isAtom = true) (hy : y.isAtom = true) :
    leW (atomCmp N) x y = true ↔ x = y ∨ ltAtom N x y = true := by
  by_cases he : x = y
  · subst he
    simp [leW, cmpA_root_self]
  · cases hl : ltAtom N x y
    · simp [leW, cmpA_gt_of N hx hy he hl, he]
    · simp [leW, cmpA_lt_of N hx hy he hl, he]

theorem PFk.false_of {m : ℕ} (hPF : PFk N m k) {x y : Term} (hx : L2S N x) (hy : L2S N y)
    (hxm : x.size ≤ m) (hym : y.size ≤ m) (hk : x.size + y.size < k) (h : ¬ KeyLtS N x y) :
    ltAtom N x y = false := by
  cases hl : ltAtom N x y
  · rfl
  · exact absurd ((hPF hx hy hxm hym hk).1 hl) h

/-- U < y for U = 0 or an atom on the level of I_N. -/
theorem ltW_base_iff {m : ℕ} (hPF : PFk N m k) {U y : Term} (hU : B2S N U) (hy : L2S N y)
    (hUm : U.size ≤ m) (hym : y.size ≤ m) (hk : U.size + y.size < k) :
    ltW (atomCmp N) U y = true ↔ KeyLtS N U y := by
  rcases hU with rfl | hU2
  · simp [ltW, cmpA_zero_left hy.ne_zero, keyLtS_zero_left hy]
  · rw [ltW_atoms N hU2.1.1 hy.1.1]
    exact hPF hU2 hy hUm hym hk

/-- x ≤ V for V = 0 or an atom on the level of I_N. -/
theorem leW_base_iff {m : ℕ} (hPF : PFk N m k) {x V : Term} (hx : L2S N x) (hV : B2S N V)
    (hxm : x.size ≤ m) (hVm : V.size ≤ m) (hk : x.size + V.size < k) :
    leW (atomCmp N) x V = true ↔ x = V ∨ KeyLtS N x V := by
  rcases hV with rfl | hV2
  · simp [leW, cmpA_zero_right hx.ne_zero, hx.ne_zero, not_keyLtS_zero]
  · rw [leW_atoms_iff hx.1.1 hV2.1.1, hPF hx hV2 hxm hVm hk]

/-- Asymmetry of ψ-terms with a common subscript on the chains of x and y. -/
theorem Full.posAsym (H : Full N n) {x y : Term} (hx : B2S N x) (hy : B2S N y)
    (hxm : x.size ≤ n + 1) (hym : y.size ≤ n + 1) :
    ∀ u v, Chain u x → Chain v y → Sib u v → ltAtom N u v = true → ltAtom N v u = false :=
  fun _ _ hu hv hs huv ↦ H.sibAsym hs (hu.frag_size hx).1 (hv.frag_size hy).1
    (le_trans hu.size_le hxm) (le_trans hv.size_le hym) huv

/-- x < y iff x is below y in the key order follows from both directions on the keys. -/
theorem Full.iff_of_two (H : Full N n) {x y : Term} (hx : L2S N x) (hy : L2S N y)
    (hxm : x.size ≤ n + 1) (hym : y.size ≤ n + 1) (hne : x ≠ y)
    (h1 : KeyLtS N x y → ltAtom N x y = true) (h2 : KeyLtS N y x → ltAtom N x y = false) :
    ltAtom N x y = true ↔ KeyLtS N x y := by
  refine ⟨fun hl ↦ ?_, h1⟩
  by_contra hn
  have := (H.keyTri hx.b2 hy.b2 hxm hym hne).resolve_left hn
  rw [h2 this] at hl
  cases hl

/-- The root ψ_{I_N}(r) of T if ψ_{I_N}(a) ≤ the root of T. -/
theorem root_of_keyI {a T : Term} (hT : B2S N T)
    (h : cmpA (atomCmp N) (.psi .IN .nil a) (rootS T) = .lt ∨
      (Term.psi .IN .nil a = rootS T ∧ True)) :
    ∃ r, rootS T = .psi .IN .nil r ∧ FragS N (.psi .IN .nil r) ∧
      (r = a ∨ ltAtom N (.psi .IN .nil a) (.psi .IN .nil r) = true) := by
  rcases hT.root with h0 | ⟨r, hr, hrf⟩
  · rw [h0] at h
    rcases h with h | ⟨h, -⟩
    · exact absurd h (cmpA_zero_ne_lt (N := N) _)
    · cases h
  · refine ⟨r, hr, hrf, ?_⟩
    rw [hr] at h
    rcases h with h | ⟨h, -⟩
    · exact Or.inr ((cmpA_lt_iff_ltAtom (N := N) rfl rfl).1 h)
    · left
      simp only [psi.injEq, true_and] at h
      exact h.symm

/-! ### The nine pairs -/

theorem pf_II {a c : Term} (hx : FragS N (.psi .IN .nil c)) :
    ltAtom N (.psi .IN .nil c) (.psi .IN .nil a) = true ↔
      KeyLtS N (.psi .IN .nil c) (.psi .IN .nil a) :=
  (keyLtS_sib hx (Or.inl rfl)).symm

theorem pf_ID (hPF : PFk N (n + 1) k) {a V : Term} {j : ℕ} (hx : FragS N (.psi .IN .nil a))
    (hy : FragS N (.dag j V)) (hxm : (Term.psi .IN .nil a).size ≤ n + 1)
    (hym : (Term.dag j V).size ≤ n + 1)
    (hk : (Term.psi .IN .nil a).size + (Term.dag j V).size ≤ k) :
    ltAtom N (.psi .IN .nil a) (.dag j V) = true ↔ KeyLtS N (.psi .IN .nil a) (.dag j V) := by
  have hV := hy.dag_base
  have h := ltAtom_psiI_dag N a (k := j) hV.frag.marker_eq
  simp only [psiL, Lev.term] at h
  rw [h, ← keyLtS_append_high (u := .psi .IN .nil a) (S := V) (S' := .dag j V) (s := .D j)
    (L2S.psiI hx).b2 hV (by simp) (by simp) (by simp)]
  exact leW_base_iff hPF (L2S.psiI hx) hV hxm (by psz) (by psz)

theorem pf_DI (hPF : PFk N (n + 1) k) {a U : Term} {j : ℕ} (hx : FragS N (.dag j U))
    (hy : FragS N (.psi .IN .nil a)) (hxm : (Term.dag j U).size ≤ n + 1)
    (hym : (Term.psi .IN .nil a).size ≤ n + 1)
    (hk : (Term.dag j U).size + (Term.psi .IN .nil a).size ≤ k) :
    ltAtom N (.dag j U) (.psi .IN .nil a) = true ↔ KeyLtS N (.dag j U) (.psi .IN .nil a) := by
  have hU := hx.dag_base
  have h := ltAtom_dag_psiI N (j := j) hU.frag.marker_eq a
  simp only [psiL, Lev.term] at h
  rw [h, keyLtS_dag_psiI]
  exact ltW_base_iff hPF hU (L2S.psiI hy) (by psz) hym (by psz)

theorem pf_DD (hPF : PFk N (n + 1) k) {U V : Term} {i j : ℕ} (hx : FragS N (.dag i U))
    (hy : FragS N (.dag j V)) (hxm : (Term.dag i U).size ≤ n + 1)
    (hym : (Term.dag j V).size ≤ n + 1) (hk : (Term.dag i U).size + (Term.dag j V).size ≤ k)
    (hne : Term.dag i U ≠ .dag j V) :
    ltAtom N (.dag i U) (.dag j V) = true ↔ KeyLtS N (.dag i U) (.dag j V) := by
  have hU := hx.dag_base
  have hV := hy.dag_base
  rw [ltAtom_dag_dag N hU.frag.marker_eq hV.frag.marker_eq hne]
  by_cases hij : i < j
  · have hl : ∀ t ∈ stepsS (.dag j V), StepLt N (.D i) t := fun t ht ↦
      StepLt.of_lvl (by have := steps_lvl_dag hy t ht; rw [Step.lvl_D]; omega)
    rw [keyLtS_append_low (x' := .dag i U) (x := U) (v := .dag j V) (by simp) (by simp) hl]
    have h2 : ¬ j ≤ i := by omega
    simp only [hij, h2, decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.or_false]
    exact ltW_base_iff hPF hU (L2S.dag hy) (by psz) hym (by psz)
  · have hji : j ≤ i := by omega
    have hl : ∀ t ∈ stepsS (.dag i U), ¬ StepLt N t (.D j) := fun t ht h ↦ by
      have := steps_lvl_dag hx t ht
      have := step_lvl_D_lt h
      omega
    rw [← keyLtS_append_high (u := .dag i U) (S := V) (S' := .dag j V) (s := .D j)
      (L2S.dag hx).b2 hV (by simp) (by simp) hl]
    simp only [hij, hji, decide_true, decide_false, Bool.false_and, Bool.true_and,
      Bool.false_or]
    exact leW_base_iff hPF (L2S.dag hx) hV hxm (by psz) (by psz)

theorem pf_DP (hPF : PFk N (n + 1) k) {U T b : Term} {j i : ℕ} (hx : FragS N (.dag j U))
    (hy : FragS N (.psi (.dag i T) .nil b)) (hxm : (Term.dag j U).size ≤ n + 1)
    (hym : (Term.psi (.dag i T) .nil b).size ≤ n + 1)
    (hk : (Term.dag j U).size + (Term.psi (.dag i T) .nil b).size ≤ k) :
    ltAtom N (.dag j U) (.psi (.dag i T) .nil b) = true ↔
      KeyLtS N (.dag j U) (.psi (.dag i T) .nil b) := by
  have hU := hx.dag_base
  have hS := hy.psiD_sub
  have hT := hS.dag_base
  have hi0 : 0 < i := hS.1
  rw [ltAtom_dag_psiD N hU.frag.marker_eq hT.frag.marker_eq b]
  by_cases hji : j ≤ i - 1
  · have hl : ∀ t ∈ stepsS (.psi (.dag i T) .nil b), StepLt N (.D j) t := fun t ht ↦
      StepLt.of_lvl (by have := steps_lvl_psiD hy t ht; rw [Step.lvl_D]; omega)
    rw [keyLtS_append_low (x' := .dag j U) (x := U) (v := .psi (.dag i T) .nil b)
      (by simp) (by simp) hl]
    have h2 : ¬ i - 1 < j := by omega
    simp only [hi0, hji, h2, decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.or_false]
    exact ltW_base_iff hPF hU (L2S.psiD hy) (by psz) hym (by psz)
  · have hl : ∀ t ∈ stepsS (.dag j U), ¬ StepLt N t (.P (i - 1) (.psi (.dag i T) .nil b)) :=
      fun t ht h ↦ by
        have := steps_lvl_dag hx t ht
        have := h.lvl_le
        rw [Step.lvl_P] at this
        omega
    rw [← keyLtS_append_high (u := .dag j U) (S := T) (S' := .psi (.dag i T) .nil b)
      (s := .P (i - 1) (.psi (.dag i T) .nil b)) (L2S.dag hx).b2 hT (by simp) (by simp) hl]
    have h2 : i - 1 < j := by omega
    simp only [hi0, hji, h2, decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.false_or]
    exact leW_base_iff hPF (L2S.dag hx) hT hxm (by psz) (by psz)

theorem pf_PD (hPF : PFk N (n + 1) k) {T b V : Term} {i j : ℕ}
    (hx : FragS N (.psi (.dag i T) .nil b)) (hy : FragS N (.dag j V))
    (hxm : (Term.psi (.dag i T) .nil b).size ≤ n + 1) (hym : (Term.dag j V).size ≤ n + 1)
    (hk : (Term.psi (.dag i T) .nil b).size + (Term.dag j V).size ≤ k) :
    ltAtom N (.psi (.dag i T) .nil b) (.dag j V) = true ↔
      KeyLtS N (.psi (.dag i T) .nil b) (.dag j V) := by
  have hS := hx.psiD_sub
  have hT := hS.dag_base
  have hV := hy.dag_base
  have hi0 : 0 < i := hS.1
  have hS2 : L2S N (.dag i T) := L2S.dag hS
  have hy2 : L2S N (.dag j V) := L2S.dag hy
  rw [ltAtom_psiD_dag N hT.frag.marker_eq b hV.frag.marker_eq]
  by_cases hij : i - 1 < j
  · have hl : ∀ t ∈ stepsS (.dag j V), StepLt N (.P (i - 1) (.psi (.dag i T) .nil b)) t :=
      fun t ht ↦ StepLt.of_lvl (by have := steps_lvl_dag hy t ht; rw [Step.lvl_P]; omega)
    rw [keyLtS_append_low (x' := .psi (.dag i T) .nil b) (x := T) (v := .dag j V)
      (by simp) (by simp) hl]
    have h2 : ¬ j ≤ i - 1 := by omega
    simp only [hi0, hij, h2, decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.false_or]
    rw [Bool.or_eq_true, ltW_base_iff hPF hT hy2 (by psz) hym (by psz)]
    constructor
    · rintro (h | h)
      · rw [leW_atoms_iff rfl rfl] at h
        rcases h with h | h
        · rw [← h]
          exact (Chain.dag .refl).keyLtS (fun h' ↦ by
            have := congrArg size h'
            simp only [size] at this
            omega)
        · exact ((hPF hS2 hy2 (by psz) hym (by psz)).1 h).chain_left (Chain.dag .refl)
      · exact h
    · exact Or.inr
  · have hji : j ≤ i - 1 := by omega
    have hl : ∀ t ∈ stepsS (.psi (.dag i T) .nil b), ¬ StepLt N t (.D j) := fun t ht h ↦ by
      have := steps_lvl_psiD hx t ht
      have := step_lvl_D_lt h
      omega
    have hiff := keyLtS_append_high (u := .psi (.dag i T) .nil b) (S := V) (S' := .dag j V)
      (s := .D j) (L2S.psiD hx).b2 hV (by simp) (by simp) hl
    simp only [hi0, hij, hji, decide_true, decide_false, Bool.true_and, Bool.false_and,
      Bool.or_false]
    rw [Bool.or_eq_true, leW_base_iff hPF (L2S.psiD hx) hV hxm (by psz) (by psz), hiff]
    constructor
    · rintro (h | h)
      · rw [leW_atoms_iff rfl rfl] at h
        rcases h with h | h
        · simp only [dag.injEq] at h
          omega
        · exact keyLtS_psi_of_sub b hi0 ((hPF hS2 hy2 (by psz) hym (by psz)).1 h)
      · exact h
    · exact Or.inr

theorem Full.pf_IP (H : Full N n) (IH : IkS N (n + 1) k) {a T b : Term} {i : ℕ}
    (hx : FragS N (.psi .IN .nil a)) (hy : FragS N (.psi (.dag i T) .nil b))
    (hxm : (Term.psi .IN .nil a).size ≤ n + 1)
    (hym : (Term.psi (.dag i T) .nil b).size ≤ n + 1)
    (hk : (Term.psi .IN .nil a).size + (Term.psi (.dag i T) .nil b).size ≤ k) :
    ltAtom N (.psi .IN .nil a) (.psi (.dag i T) .nil b) = true ↔
      KeyLtS N (.psi .IN .nil a) (.psi (.dag i T) .nil b) := by
  have hx2 := L2S.psiI hx
  have hy2 := L2S.psiD hy
  have hS := hy.psiD_sub
  have hS2 := L2S.dag hS
  have hT := hS.dag_base
  have ha := hx.psi_arg
  have hb := hy.psi_arg
  have := size_pos T
  have := size_pos b
  have := size_pos a
  have han : a.size ≤ n := by psz
  have hbn : b.size ≤ n := by psz
  have hl := ltAtom_psiI_psiD N a (k := i) hT.frag.marker_eq b
  simp only [psiL, Lev.term] at hl
  refine H.iff_of_two hx2 hy2 hxm hym (by simp) (fun hkey ↦ ?_) (fun hkey ↦ ?_) <;> rw [hl]
  · have hkS := keyLtS_psiI_psiD.1 hkey
    have hxS := (IH.pf hx2 hS2 hxm (by psz) (by psz)).2 hkS
    rw [ltW_of_ltAtom rfl rfl hxS, Bool.true_and]
    rw [keyLtS_psiI_left] at hkS
    simp only [rootS_dag] at hkS
    obtain ⟨r, hr, hrf, hqγ⟩ := root_of_keyI hT (hkS.imp_right fun h ↦ ⟨h.1, trivial⟩)
    have hγT : Chain (.psi .IN .nil r) T := hr ▸ hT.chain_root
    have hγs := hγT.size_le
    obtain ⟨t, ht, hat⟩ := H.kitA IH.pf hx (Or.inl rfl) hxm hrf (by psz) hqγ (Chain.dag hγT) hS
      (by psz) (by psz)
    have hL := H.kitL IH hx (Or.inl rfl) hxm hrf hqγ hy2 hym (Chain.psi hγT) (by simp)
      (by psz)
    rcases hcmp : cmpA (atomCmp N) a b with _ | _ | _
    · have hkl : kLt (atomCmp N) (.psi (.dag i T) .nil b) [a] b = true :=
        kLt_iff.2 fun x' hx' t' ht' ↦ by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
          subst hx'
          obtain ⟨htf, hts⟩ := frag_of_mem_KsetS _ ha ht'
          exact H.lin.cmp_trans htf ha hb (by omega) han hbn (hL t' ht') hcmp
      simp [ltW, hcmp, hkl]
    · have hab := (H.lin.cmp_eq_iff ha hb han hbn).1 hcmp
      subst hab
      have hkg : kGe (atomCmp N) (.psi .IN .nil a) [.dag i T] a = true :=
        kGe_iff.2 ⟨_, by simp, t, ht, hat⟩
      simp [hkg]
    · have hba : cmpA (atomCmp N) b a = .lt := by
        rw [H.lin.cmp_swap ha hb han hbn, hcmp]
        rfl
      have hkg : kGe (atomCmp N) (.psi .IN .nil a) [.dag i T, b] a = true :=
        kGe_iff.2 ⟨_, by simp, t, ht, hat⟩
      simp [ltW, hba, hkg]
  · have hn : ¬ KeyLtS N (.psi .IN .nil a) (.dag i T) := fun h ↦
      H.keyAsym hy2.b2 hx2.b2 hym hxm hkey (keyLtS_psiI_psiD.2 h)
    have h1 := PFk.false_of IH.pf hx2 hS2 hxm (by psz) (by psz) hn
    have h2 : ltW (atomCmp N) (.psi .IN .nil a) (.dag i T) = false := ltW_false_of_lt rfl rfl h1
    rw [h2]
    simp

theorem Full.pf_PI (H : Full N n) (IH : IkS N (n + 1) k) {a T b : Term} {i : ℕ}
    (hx : FragS N (.psi (.dag i T) .nil b)) (hy : FragS N (.psi .IN .nil a))
    (hxm : (Term.psi (.dag i T) .nil b).size ≤ n + 1)
    (hym : (Term.psi .IN .nil a).size ≤ n + 1)
    (hk : (Term.psi (.dag i T) .nil b).size + (Term.psi .IN .nil a).size ≤ k) :
    ltAtom N (.psi (.dag i T) .nil b) (.psi .IN .nil a) = true ↔
      KeyLtS N (.psi (.dag i T) .nil b) (.psi .IN .nil a) := by
  have hx2 := L2S.psiD hx
  have hy2 := L2S.psiI hy
  have hS := hx.psiD_sub
  have hS2 := L2S.dag hS
  have hT := hS.dag_base
  have ha := hy.psi_arg
  have hb := hx.psi_arg
  have := size_pos T
  have := size_pos b
  have := size_pos a
  have han : a.size ≤ n := by psz
  have hbn : b.size ≤ n := by psz
  have hl := ltAtom_psiD_psiI N (k := i) hT.frag.marker_eq b a
  simp only [psiL, Lev.term] at hl
  refine H.iff_of_two hx2 hy2 hxm hym (by simp) (fun hkey ↦ ?_) (fun hkey ↦ ?_) <;> rw [hl]
  · have hkS := keyLtS_psiD_psiI.1 hkey
    have := (IH.pf hS2 hy2 (by psz) hym (by psz)).2 hkS
    simp [leW_of_ltAtom rfl rfl this]
  · have hn : ¬ KeyLtS N (.dag i T) (.psi .IN .nil a) := fun h ↦
      H.keyAsym hy2.b2 hx2.b2 hym hxm hkey (keyLtS_psiD_psiI.2 h)
    have hSy := PFk.false_of IH.pf hS2 hy2 (by psz) hym (by psz) hn
    have h1 : leW (atomCmp N) (.dag i T) (.psi .IN .nil a) = false := by
      rw [Bool.eq_false_iff, ne_eq, leW_atoms_iff rfl rfl]
      rintro (h | h)
      · cases h
      · rw [hSy] at h
        cases h
    rw [keyLtS_psiI_left] at hkey
    simp only [rootS_psiD] at hkey
    obtain ⟨r, hr, hrf, hqγ⟩ := root_of_keyI hT (hkey.imp_right fun h ↦ ⟨h.1, trivial⟩)
    have hγT : Chain (.psi .IN .nil r) T := hr ▸ hT.chain_root
    have hγs := hγT.size_le
    obtain ⟨t, ht, hat⟩ := H.kitA IH.pf hy (Or.inl rfl) hym hrf (by psz) hqγ (Chain.dag hγT) hS
      (by psz) (by psz)
    have hL := H.kitL IH hy (Or.inl rfl) hym hrf hqγ hx2 hxm (Chain.psi hγT) (by simp)
      (by psz)
    have h2 : kLt (atomCmp N) (.psi .IN .nil a) [.dag i T, b] a = false := by
      rw [Bool.eq_false_iff, ne_eq, kLt_iff]
      intro hall
      have h3 := hall _ (by simp) t ht
      obtain ⟨htf, hts⟩ := frag_of_mem_KsetS _ hS ht
      rw [H.lin.cmp_swap htf ha (by psz) han, h3] at hat
      exact hat rfl
    have h3 : (ltW (atomCmp N) a b && kGe (atomCmp N) (.psi (.dag i T) .nil b) [a] b) = false := by
      cases hab : ltW (atomCmp N) a b
      · rfl
      · simp only [Bool.true_and]
        rw [Bool.eq_false_iff, ne_eq, kGe_iff]
        rintro ⟨x', hx', t', ht', hbt⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
        rw [hx'] at ht'
        have hab' : cmpA (atomCmp N) a b = .lt := by simpa [ltW] using hab
        obtain ⟨htf, hts⟩ := frag_of_mem_KsetS _ ha ht'
        have htb := H.lin.cmp_trans htf ha hb (by omega) han hbn (hL t' ht') hab'
        rw [H.lin.cmp_swap htf hb (by omega) hbn, htb] at hbt
        exact hbt rfl
    rw [h1, h2, h3]
    simp

theorem Full.pf_PP (H : Full N n) (IH : IkS N (n + 1) k) {T b T' b' : Term} {i j : ℕ}
    (hx : FragS N (.psi (.dag i T) .nil b)) (hy : FragS N (.psi (.dag j T') .nil b'))
    (hxm : (Term.psi (.dag i T) .nil b).size ≤ n + 1)
    (hym : (Term.psi (.dag j T') .nil b').size ≤ n + 1)
    (hk : (Term.psi (.dag i T) .nil b).size + (Term.psi (.dag j T') .nil b').size ≤ k)
    (hSS : Term.dag i T ≠ .dag j T') :
    ltAtom N (.psi (.dag i T) .nil b) (.psi (.dag j T') .nil b') = true ↔
      KeyLtS N (.psi (.dag i T) .nil b) (.psi (.dag j T') .nil b') := by
  have hx2 := L2S.psiD hx
  have hy2 := L2S.psiD hy
  have hS := hx.psiD_sub
  have hS' := hy.psiD_sub
  have hS2 := L2S.dag hS
  have hS'2 := L2S.dag hS'
  have hT := hS.dag_base
  have hT' := hS'.dag_base
  have hi0 : 0 < i := hS.1
  have hj0 : 0 < j := hS'.1
  have hb := hx.psi_arg
  have hb' := hy.psi_arg
  have := size_pos T
  have := size_pos b
  have := size_pos T'
  have := size_pos b'
  have hbn : b.size ≤ n := by psz
  have hb'n : b'.size ≤ n := by psz
  have hne : Term.psi (.dag i T) .nil b ≠ .psi (.dag j T') .nil b' := fun h ↦ by
    simp only [psi.injEq] at h
    exact hSS h.1
  have hl := ltAtom_psiD_psiD N hT.frag.marker_eq b hT'.frag.marker_eq b' hne
  refine H.iff_of_two hx2 hy2 hxm hym hne (fun hkey ↦ ?_) (fun hkey ↦ ?_) <;> rw [hl]
  · by_cases hSy : KeyLtS N (.dag i T) (.psi (.dag j T') .nil b')
    · have := (IH.pf hS2 hy2 (by psz) hym (by psz)).2 hSy
      simp [leW_of_ltAtom rfl rfl this]
    · have hyS := (H.keyTri hS2.b2 hy2.b2 (by psz) hym (by simp)).resolve_left hSy
      obtain ⟨e, he, he'⟩ := keyLtS_interval hy2.b2 hx
        (H.posAsym hx2.b2 hy2.b2 hxm hym) hkey hyS
      have hγne : Term.psi (.dag i T) .nil e ≠ .psi (.dag j T') .nil b' := fun h ↦ by
        simp only [psi.injEq] at h
        exact hSS h.1
      have hγS' : Chain (.psi (.dag i T) .nil e) (.dag j T') := Chain.dag (he.psi_inv hγne)
      have hkx : KeyLtS N (.psi (.dag i T) .nil b) (.dag j T') := by
        have h1 : KeyLtS N (.psi (.dag i T) .nil e) (.dag j T') := hγS'.keyLtS (by simp)
        rcases he' with rfl | h
        · exact h1
        · exact ((keyLtS_sib hx (Or.inr rfl)).2 h).chain_right hγS'
      have h1 := (IH.pf hx2 hS'2 hxm (by psz) (by psz)).2 hkx
      have h2 := (IH.pf hS'2 hS2 (by psz) (by psz) (by psz)).2 (keyLtS_desc_sub hi0 hγS')
      have e1 := ltW_of_ltAtom rfl rfl h1
      have e2 := ltW_of_ltAtom rfl rfl h2
      have e3 : (Term.dag i T != Term.dag j T') = true := by simpa using hSS
      simp [e1, e2, e3]
  · have hyS : KeyLtS N (.psi (.dag j T') .nil b') (.dag i T) := keyLtS_sub_of_psi b hi0 hkey
    have hSy := H.not_lt_of_keyk IH.pf hS2 hy2 (by psz) hym (by psz) hyS
    have f1 : leW (atomCmp N) (.dag i T) (.psi (.dag j T') .nil b') = false := by
      rw [Bool.eq_false_iff, ne_eq, leW_atoms_iff rfl rfl]
      rintro (h | h)
      · cases h
      · rw [hSy] at h
        cases h
    have f2 : ltW (atomCmp N) (.dag i T) (.psi (.dag j T') .nil b') = false :=
      ltW_false_of_lt rfl rfl hSy
    cases hxS' : ltW (atomCmp N) (.psi (.dag i T) .nil b) (.dag j T')
    · rw [f1, f2]
      simp
    · have hxS'' : ltAtom N (.psi (.dag i T) .nil b) (.dag j T') = true := by
        rwa [ltW_atoms N rfl rfl] at hxS'
      have hkx := (IH.pf hx2 hS'2 hxm (by psz) (by psz)).1 hxS''
      obtain ⟨e, he, he'⟩ := keyLtS_interval hx2.b2 hy
        (H.posAsym hy2.b2 hx2.b2 hym hxm) hkey hkx
      have hγne : Term.psi (.dag j T') .nil e ≠ .psi (.dag i T) .nil b := fun h ↦ by
        simp only [psi.injEq] at h
        exact hSS h.1.symm
      have hγS : Chain (.psi (.dag j T') .nil e) (.dag i T) := Chain.dag (he.psi_inv hγne)
      have hγf : FragS N (.psi (.dag j T') .nil e) := (he.b2s hx2.b2).frag
      have hγs := he.size_le
      have f3 : ltW (atomCmp N) (.dag j T') (.dag i T) = false := ltW_false_of_lt rfl rfl
        (H.not_lt_of_keyk IH.pf hS'2 hS2 (by psz) (by psz) (by psz) (keyLtS_desc_sub hj0 hγS))
      obtain ⟨t, ht, hbt⟩ := H.kitA IH.pf hy (Or.inr rfl) hym hγf (by psz) he' hγS hS
        (by psz) (by psz)
      have f4 : kLt (atomCmp N) (.psi (.dag j T') .nil b') [.dag i T, b] b' = false := by
        rw [Bool.eq_false_iff, ne_eq, kLt_iff]
        intro hall
        have h3 := hall _ (by simp) t ht
        obtain ⟨htf, hts⟩ := frag_of_mem_KsetS _ hS ht
        rw [H.lin.cmp_swap htf hb' (by psz) hb'n, h3] at hbt
        exact hbt rfl
      have hE := Full.kitE IH.pf hy (Or.inr rfl) hx2 hxm he (by psz)
      have hL := H.kitL IH hy (Or.inr rfl) hym hγf he' hx2 hxm he hγne (by psz)
      have f5 : (ltW (atomCmp N) b' b &&
          kGe (atomCmp N) (.psi (.dag i T) .nil b) [.dag j T', b'] b) = false := by
        cases hbb : ltW (atomCmp N) b' b
        · rfl
        · simp only [Bool.true_and]
          rw [Bool.eq_false_iff, ne_eq, kGe_iff]
          rintro ⟨x', hx', t', ht', hbt'⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
          rcases hx' with hx' | hx' <;> rw [hx'] at ht'
          · rw [hE] at ht'
            simp at ht'
          · have hbb' : cmpA (atomCmp N) b' b = .lt := by simpa [ltW] using hbb
            obtain ⟨htf, hts⟩ := frag_of_mem_KsetS _ hb' ht'
            have htb := H.lin.cmp_trans htf hb' hb (by omega) hb'n hbn (hL t' ht') hbb'
            rw [H.lin.cmp_swap htf hb (by omega) hbn, htb] at hbt'
            exact hbt' rfl
      rw [f1, f2, f3, f4, f5]
      simp

/-- The step of the inner induction for the key characterization. -/
theorem Full.pf_step (H : Full N n) (IH : IkS N (n + 1) k) : PFk N (n + 1) (k + 1) := by
  intro x y hx hy hxm hym hk
  by_cases hxy : x = y
  · subst hxy
    constructor
    · intro h
      simp at h
    · intro h
      exact absurd h (KeyLtS.irrefl _)
  rcases hx.cases with ⟨a, rfl, hxf⟩ | ⟨i, U, rfl, hxf⟩ | ⟨i, T, b, rfl, hxf⟩ <;>
    rcases hy.cases with ⟨a', rfl, hyf⟩ | ⟨j, V, rfl, hyf⟩ | ⟨j, T', b', rfl, hyf⟩
  · exact pf_II hxf
  · exact pf_ID IH.pf hxf hyf hxm hym (by omega)
  · exact H.pf_IP IH hxf hyf hxm hym (by omega)
  · exact pf_DI IH.pf hxf hyf hxm hym (by omega)
  · exact pf_DD IH.pf hxf hyf hxm hym (by omega) hxy
  · exact pf_DP IH.pf hxf hyf hxm hym (by omega)
  · exact H.pf_PI IH hxf hyf hxm hym (by omega)
  · exact pf_PD IH.pf hxf hyf hxm hym (by omega)
  · by_cases hS : Term.dag i T = .dag j T'
    · simp only [dag.injEq] at hS
      obtain ⟨rfl, rfl⟩ := hS
      exact (keyLtS_sib hxf (Or.inr rfl)).symm
    · exact H.pf_PP IH hxf hyf hxm hym (by omega) hS

end PF

end Term

end PiNColl
