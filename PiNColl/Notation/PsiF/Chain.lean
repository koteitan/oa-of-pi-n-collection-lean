import PiNColl.Notation.PsiF.Occ

/-!
# The fragment with ψ_S^f for †-terms S: chains and the key order

The facts on chains (`Term.Chain`) and the key order of `PiNColl.Notation.PsiS.Chain` that depend
on the fragment. Two ψ-terms are siblings (`Term.F4.Sib`) if they have a common subscript; their
finite functions may differ.
-/

namespace PiNColl

namespace Term

namespace F4

/-- Two ψ-terms with a common subscript. -/
def Sib (u v : Term) : Prop := ∃ σ f e g e', u = .psi σ f e ∧ v = .psi σ g e'

section Chain

variable {N : ℕ}

theorem Chain.b2s {x y : Term} (h : Chain x y) (hy : B2S N y) : B2S N x := by
  induction h with
  | refl => exact hy
  | dag _ ih => exact ih (hy.frag.dag_base)
  | psi _ ih =>
    exact ih hy.frag.psiD_sub.dag_base

/-- The root lies on the chain. -/
theorem B2S.chain_root {x : Term} (hx : B2S N x) : Chain (rootS x) x := by
  rcases hx with rfl | hx
  · exact .refl
  rcases hx.cases with ⟨a, rfl, -⟩ | ⟨j, T, rfl, hf⟩ | ⟨k, T, f, a, rfl, hf⟩
  · exact .refl
  · rw [rootS_dag]
    exact .dag (B2S.chain_root hf.dag_base)
  · rw [rootS_psiD]
    exact .psi (B2S.chain_root hf.psiD_sub.dag_base)
termination_by x.size
decreasing_by all_goals (subst_vars; simp only [size]; omega)

/-- An initial segment of the steps of x ending with s is the key of a member of the chain. -/
theorem B2S.prefix_chain {x : Term} (hx : B2S N x) {pre l : List Step} {s : Step}
    (h : stepsS x = pre ++ s :: l) : ∃ c, Chain c x ∧ stepsS c = pre ++ [s] := by
  rcases hx with rfl | hx
  · simp at h
  rcases hx.cases with ⟨a, rfl, -⟩ | ⟨j, T, rfl, hf⟩ | ⟨k, T, f, a, rfl, hf⟩
  · simp at h
  · rw [stepsS_dag] at h
    rcases append_single_eq h with ⟨rfl, h1, rfl⟩ | ⟨l', rfl, h1⟩
    · exact ⟨_, .refl, by simp [h1]⟩
    · obtain ⟨c, hc, hs⟩ := B2S.prefix_chain hf.dag_base h1
      exact ⟨c, .dag hc, hs⟩
  · rw [stepsS_psiD] at h
    rcases append_single_eq h with ⟨rfl, h1, rfl⟩ | ⟨l', rfl, h1⟩
    · exact ⟨_, .refl, by simp [h1]⟩
    · obtain ⟨c, hc, hs⟩ := B2S.prefix_chain hf.psiD_sub.dag_base h1
      exact ⟨c, .psi hc, hs⟩
termination_by x.size
decreasing_by all_goals (subst_vars; simp only [size]; omega)

/-- A member of the chain whose key ends with a step P k w is w = ψ_{U^{†(k+1)}}(e). -/
theorem B2S.last_P {c : Term} (hc : B2S N c) {pre : List Step} {k : ℕ} {w : Term}
    (h : stepsS c = pre ++ [.P k w]) :
    c = w ∧ ∃ U g e, w = .psi (.dag (k + 1) U) g e ∧ stepsS U = pre ∧ rootS U = rootS c ∧
      B2S N U ∧ FragS N w := by
  rcases hc with rfl | hc
  · simp at h
  rcases hc.cases with ⟨a, rfl, -⟩ | ⟨j, T, rfl, -⟩ | ⟨k', T, f, a, rfl, hf⟩
  · simp at h
  · simp only [stepsS_dag] at h
    have := (List.append_inj' h rfl).2
    simp at this
  · simp only [stepsS_psiD] at h
    obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    simp only [List.cons.injEq, Step.P.injEq, and_true] at h2
    obtain ⟨hk, rfl⟩ := h2
    have hk0 := hf.psiD_sub.1
    obtain rfl : k' = k + 1 := by omega
    exact ⟨rfl, T, f, a, rfl, h1, by simp, hf.psiD_sub.dag_base, hf⟩

/-- Two members of chains with the same root whose keys end with P-steps of the same level after
a common initial segment have a common subscript. -/
theorem sib_of_steps {x y u v : Term} (hx : B2S N x) (hy : B2S N y) (hr : rootS x = rootS y)
    (hu : Chain u x) (hv : Chain v y) {pre : List Step} {k : ℕ} {w w' : Term}
    (h1 : stepsS u = pre ++ [.P k w]) (h2 : stepsS v = pre ++ [.P k w']) :
    u = w ∧ v = w' ∧ Sib w w' := by
  obtain ⟨rfl, U, f, e, rfl, hU, hrU, hUb, -⟩ := (Chain.b2s hu hx).last_P h1
  obtain ⟨rfl, U', g, e', rfl, hU', hrU', hUb', -⟩ := (Chain.b2s hv hy).last_P h2
  have hUU : U = U' := B2S.eq_of_key hUb hUb'
    (by rw [hrU, hrU', hu.rootS_eq.symm, hv.rootS_eq.symm, hr]) (by rw [hU, hU'])
  subst hUU
  exact ⟨rfl, rfl, _, f, e, g, e', rfl, rfl⟩

/-- The member of the chain of x at an initial segment of its steps. -/
theorem B2S.step_chain {x : Term} (hx : B2S N x) {pre l : List Step} {s : Step}
    (h : stepsS x = pre ++ s :: l) :
    ∃ c, Chain c x ∧ stepsS c = pre ++ [s] ∧ rootS c = rootS x := by
  obtain ⟨c, hc, hs⟩ := hx.prefix_chain h
  exact ⟨c, hc, hs, hc.rootS_eq.symm⟩

end Chain

/-! ### The key order -/

section KeyOrder

variable {N : ℕ}

/-- Trichotomy of the key order, given trichotomy of `ltAtom` on ψ-terms with a common subscript
on the chains. -/
theorem keyLtS_tri {x y : Term} (hx : B2S N x) (hy : B2S N y) (hne : x ≠ y)
    (H : ∀ u v, Chain u x → Chain v y → Sib u v → u ≠ v →
      ltAtom N u v = true ∨ ltAtom N v u = true) :
    KeyLtS N x y ∨ KeyLtS N y x := by
  unfold KeyLtS
  by_cases hr : rootS x = rootS y
  · have hs : stepsS x ≠ stepsS y := fun h ↦ hne (B2S.eq_of_key hx hy hr h)
    rcases lex_tri_pos (r := StepLt N) (fun pre a b p q e1 e2 hab ↦ StepLt.tri (fun k w w' ha hb
        hww ↦ by
          subst ha hb
          obtain ⟨u, hu, hu1, -⟩ := hx.step_chain e1
          obtain ⟨v, hv, hv1, -⟩ := hy.step_chain e2
          obtain ⟨rfl, rfl, hs⟩ := sib_of_steps hx hy hr hu hv hu1 hv1
          exact H _ _ hu hv hs hww) hab) hs with h | h
    · exact Or.inl (Or.inr ⟨hr, h⟩)
    · exact Or.inr (Or.inr ⟨hr.symm, h⟩)
  · rcases hx.root with h0 | ⟨b, hb, -⟩ <;> rcases hy.root with h0' | ⟨a, ha, -⟩
    · exact absurd (h0.trans h0'.symm) hr
    · exact Or.inl (Or.inl (by rw [h0, ha]; exact cmpA_zero_left (by simp)))
    · exact Or.inr (Or.inl (by rw [h0', hb]; exact cmpA_zero_left (by simp)))
    · have hrx := hx.chain_root
      have hry := hy.chain_root
      rw [hb] at hrx hr
      rw [ha] at hry hr
      rcases H _ _ hrx hry ⟨_, _, b, _, a, rfl, rfl⟩ hr with h | h
      · exact Or.inl (Or.inl (by rw [hb, ha]; exact cmpA_lt_of N rfl rfl hr h))
      · exact Or.inr (Or.inl (by rw [hb, ha]; exact cmpA_lt_of N rfl rfl (Ne.symm hr) h))

/-- Asymmetry of the key order, given asymmetry of `ltAtom` on ψ-terms with a common subscript on
the chains. -/
theorem keyLtS_asymm {x y : Term} (hx : B2S N x) (hy : B2S N y)
    (H : ∀ u v, Chain u x → Chain v y → Sib u v → ltAtom N u v = true → ltAtom N v u = false)
    (h : KeyLtS N x y) : ¬ KeyLtS N y x := by
  unfold KeyLtS at h ⊢
  rintro (h' | ⟨hr', h'⟩)
  · rcases h with h | ⟨hr, -⟩
    · rcases hx.root with h0 | ⟨b, hb, -⟩
      · rw [h0] at h'
        exact cmpA_zero_ne_lt (N := N) _ h'
      rcases hy.root with h0' | ⟨a, ha, -⟩
      · rw [h0'] at h
        exact cmpA_zero_ne_lt (N := N) _ h
      rw [hb, ha] at h h'
      rw [cmpA_lt_iff_ltAtom (N := N) rfl rfl] at h h'
      have := H _ _ (hb ▸ hx.chain_root) (ha ▸ hy.chain_root) ⟨_, _, b, _, a, rfl, rfl⟩ h
      rw [this] at h'
      cases h'
    · rw [hr, cmpA_root_self] at h'
      cases h'
  · rcases h with h | ⟨-, h⟩
    · rw [hr', cmpA_root_self] at h
      cases h
    · refine lex_asymm_pos (r := StepLt N) (fun pre a b p q e1 e2 hab ↦ StepLt.asymm
        (fun k w w' ha hb hww ↦ ?_) hab) (fun _ a _ _ _ _ ↦ StepLt.irrefl N a) h h'
      subst ha hb
      obtain ⟨u, hu, hu1, -⟩ := hx.step_chain e1
      obtain ⟨v, hv, hv1, -⟩ := hy.step_chain e2
      obtain ⟨rfl, rfl, hs⟩ := sib_of_steps hx hy hr'.symm hu hv hu1 hv1
      exact H _ _ hu hv hs hww

/-- Transitivity of the key order, given transitivity of `ltAtom` on ψ-terms with a common
subscript on the chains. -/
theorem keyLtS_trans {x y z : Term} (hx : B2S N x) (hy : B2S N y) (hz : B2S N z)
    (H : ∀ u v w, Chain u x → Chain v y → Chain w z → Sib u v → Sib v w →
      ltAtom N u v = true → ltAtom N v w = true → ltAtom N u w = true)
    (h1 : KeyLtS N x y) (h2 : KeyLtS N y z) : KeyLtS N x z := by
  unfold KeyLtS at h1 h2 ⊢
  rcases h1 with h1 | ⟨e1, s1⟩ <;> rcases h2 with h2 | ⟨e2, s2⟩
  · left
    rcases hx.root with h0 | ⟨c, hc, -⟩
    · rw [h0]
      refine cmpA_zero_left fun h ↦ ?_
      rw [h] at h2
      exact cmpA_zero_ne_lt (N := N) _ h2
    rcases hy.root with h0 | ⟨b, hb, -⟩
    · rw [h0] at h1
      exact absurd h1 (cmpA_zero_ne_lt (N := N) _)
    rcases hz.root with h0 | ⟨a, ha, -⟩
    · rw [h0] at h2
      exact absurd h2 (cmpA_zero_ne_lt (N := N) _)
    rw [hc, hb] at h1
    rw [hb, ha] at h2
    rw [hc, ha]
    rw [cmpA_lt_iff_ltAtom (N := N) rfl rfl] at h1 h2 ⊢
    exact H _ _ _ (hc ▸ hx.chain_root) (hb ▸ hy.chain_root) (ha ▸ hz.chain_root)
      ⟨_, _, c, _, b, rfl, rfl⟩ ⟨_, _, b, _, a, rfl, rfl⟩ h1 h2
  · exact Or.inl (by rw [← e2]; exact h1)
  · exact Or.inl (by rw [e1]; exact h2)
  · refine Or.inr ⟨e1.trans e2, lex_trans_pos (r := StepLt N)
      (fun pre a b c p q s ea eb ec hab hbc ↦ StepLt.trans (fun k w w' w'' ha hb hc h h' ↦ ?_)
        hab hbc) s1 s2⟩
    subst ha hb hc
    obtain ⟨u, hu, hu1, -⟩ := hx.step_chain ea
    obtain ⟨v, hv, hv1, -⟩ := hy.step_chain eb
    obtain ⟨t, ht, ht1, -⟩ := hz.step_chain ec
    obtain ⟨rfl, rfl, hs⟩ := sib_of_steps hx hy e1 hu hv hu1 hv1
    obtain ⟨-, rfl, hs'⟩ := sib_of_steps hy hz e2 hv ht hv1 ht1
    exact H _ _ _ hu hv ht hs hs' h h'

/-- ψ_σ(a) < σ for σ = U^{†m}. -/
theorem keyLtS_psi_sub {m : ℕ} {U : Term} (f : FTerm) (a : Term) (hm : 0 < m) :
    KeyLtS N (.psi (.dag m U) f a) (.dag m U) := by
  unfold KeyLtS
  simp only [rootS_psiD, rootS_dag, stepsS_psiD, stepsS_dag]
  refine Or.inr ⟨by simp, ?_⟩
  rw [lex_append_left_iff (fun s _ ↦ StepLt.irrefl N s)]
  exact List.Lex.rel (StepLt.of_lvl (by simp [Step.lvl]; omega))

/-- σ < w gives ψ_σ(a) < w. -/
theorem keyLtS_psi_of_sub {m : ℕ} {U w : Term} (f : FTerm) (a : Term) (hm : 0 < m)
    (h : KeyLtS N (.dag m U) w) : KeyLtS N (.psi (.dag m U) f a) w := by
  unfold KeyLtS at h ⊢
  simp only [rootS_psiD, rootS_dag, stepsS_psiD, stepsS_dag] at h ⊢
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl h
  · refine Or.inr ⟨h1, lex_lower_last (StepLt.of_lvl (by simp [Step.lvl]; omega))
      (fun c _ _ hc ↦ StepLt.of_lvl ?_) h2⟩
    have := step_lvl_D_gt hc
    simp only [Step.lvl] at this ⊢
    omega

/-- w < ψ_σ(a) gives w < σ. -/
theorem keyLtS_sub_of_psi {m : ℕ} {U w : Term} (f : FTerm) (a : Term) (hm : 0 < m)
    (h : KeyLtS N w (.psi (.dag m U) f a)) : KeyLtS N w (.dag m U) := by
  unfold KeyLtS at h ⊢
  simp only [rootS_psiD, rootS_dag, stepsS_psiD, stepsS_dag] at h ⊢
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl h
  · refine Or.inr ⟨h1, ?_⟩
    have := lex_replace_tail (t := []) (a := Step.D m) (fun c _ _ hc ↦ StepLt.of_lvl ?_) h2
    · simpa using this
    · have := hc.lvl_le
      simp only [Step.lvl] at this ⊢
      omega

/-- The ψ-terms ψ_σ(e) for σ = U^{†m}: their keys are the key of U followed by P (m - 1). -/
theorem sib_of_step {x : Term} (hx : B2S N x) {m : ℕ} {U w : Term} (hU : B2S N U) (hm : 0 < m)
    (hr : rootS x = rootS U) {l : List Step} (h : stepsS x = stepsS U ++ .P (m - 1) w :: l) :
    Chain w x ∧ ∃ g e, w = .psi (.dag m U) g e := by
  obtain ⟨c, hc, hs, hrc⟩ := hx.step_chain h
  obtain ⟨rfl, U', g, e, rfl, hU', hrU', hU'b, -⟩ := (Chain.b2s hc hx).last_P hs
  have := B2S.eq_of_key hU'b hU (by rw [hrU', hrc, hr]) hU'
  subst this
  have hm' : m - 1 + 1 = m := by omega
  rw [hm'] at hc ⊢
  exact ⟨hc, g, e, rfl⟩

/-- Below σ = U^{†m} and with no ψ_σ(e) on the chain: below every atom with a ψ_σ(e) on its
chain. -/
theorem keyLtS_low {v w : Term} {m : ℕ} {U : Term} {f : FTerm} {e : Term} (hv : B2S N v)
    (hU : B2S N U) (hm : 0 < m)
    (h : KeyLtS N v (.dag m U)) (hnf : ∀ g e', ¬ Chain (.psi (.dag m U) g e') v)
    (hw : Chain (.psi (.dag m U) f e) w) : KeyLtS N v w := by
  obtain ⟨l, hl⟩ := hw.steps
  have hrw := hw.rootS_eq
  unfold KeyLtS at h ⊢
  simp only [rootS_dag, stepsS_dag] at h
  rw [hrw, hl]
  simp only [rootS_psiD, stepsS_psiD, List.append_assoc, List.singleton_append]
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl h
  · refine Or.inr ⟨h1, lex_replace_tail (fun c X' hX hc ↦ ?_) h2⟩
    have hlt := step_lvl_D_lt hc
    cases c with
    | D j =>
      exact StepLt.of_lvl (by simp only [Step.lvl] at hlt ⊢; omega)
    | P k w' =>
      by_cases hk : k = m - 1
      · subst hk
        obtain ⟨hc', g', e', rfl⟩ := sib_of_step hv hU hm h1 hX
        exact absurd hc' (hnf g' e')
      · exact StepLt.of_lvl (by simp only [Step.lvl] at hlt ⊢; omega)

/-- Between ψ_σ(a) and σ = U^{†m}: an atom with ψ_σ(e) ≥ ψ_σ(a) on its chain. -/
theorem keyLtS_interval {x U : Term} {f : FTerm} {a : Term} {m : ℕ} (hx : B2S N x)
    (hy : FragS N (.psi (.dag m U) f a))
    (H : ∀ u v, Chain u (.psi (.dag m U) f a) → Chain v x → Sib u v →
      ltAtom N u v = true → ltAtom N v u = false)
    (h1 : KeyLtS N (.psi (.dag m U) f a) x) (h2 : KeyLtS N x (.dag m U)) :
    ∃ g e, Chain (.psi (.dag m U) g e) x ∧
      ((g = f ∧ e = a) ∨ ltAtom N (.psi (.dag m U) f a) (.psi (.dag m U) g e) = true) := by
  have hU : B2S N U := hy.psiD_sub.dag_base
  have hm : 0 < m := hy.psiD_sub.1
  unfold KeyLtS at h1 h2
  simp only [rootS_psiD, rootS_dag, stepsS_psiD, stepsS_dag] at h1 h2
  have hr : rootS x = rootS U := by
    rcases h1 with h1 | ⟨h1, -⟩ <;> rcases h2 with h2 | ⟨h2, -⟩
    · exfalso
      rcases hU.root with h0 | ⟨b, hb, -⟩
      · rw [h0] at h2
        exact cmpA_zero_ne_lt (N := N) _ h2
      rcases hx.root with h0 | ⟨c, hc, -⟩
      · rw [h0] at h1
        exact cmpA_zero_ne_lt (N := N) _ h1
      rw [hb, hc] at h1 h2
      rw [cmpA_lt_iff_ltAtom (N := N) rfl rfl] at h1 h2
      have hrU : Chain (rootS U) (.psi (.dag m U) f a) := .psi hU.chain_root
      rw [hb] at hrU
      have := H _ _ hrU (hc ▸ hx.chain_root) ⟨_, _, b, _, c, rfl, rfl⟩ h1
      rw [this] at h2
      cases h2
    · exact h2
    · exact h1.symm
    · exact h2
  have l1 : List.Lex (StepLt N) (stepsS U ++ [.P (m - 1) (.psi (.dag m U) f a)]) (stepsS x) := by
    rcases h1 with h1 | ⟨-, h1⟩
    · rw [hr, cmpA_root_self] at h1
      cases h1
    · exact h1
  have l2 : List.Lex (StepLt N) (stepsS x) (stepsS U ++ [.D m]) := by
    rcases h2 with h2 | ⟨-, h2⟩
    · rw [hr, cmpA_root_self] at h2
      cases h2
    · exact h2
  obtain ⟨c, X', hX, h3, h4⟩ := lex_between (r := StepLt N) (fun pre e e' p q e1 e2 hee ↦ StepLt.asymm
      (fun k w w' he he' hww ↦ by
        subst he he'
        obtain ⟨u, hu, hu1, -⟩ := hU.step_chain e1
        obtain ⟨v, hv, hv1, -⟩ := hx.step_chain e2
        obtain ⟨rfl, rfl, hs⟩ := sib_of_steps hU hx hr.symm hu hv hu1 hv1
        exact H _ _ (.psi hu) hv hs hww) hee) (fun e _ ↦ StepLt.irrefl N e) l1 l2
  have hlt := step_lvl_D_lt h4
  rcases h3 with h3 | ⟨rfl, -⟩
  · have hle := h3.lvl_le
    cases c with
    | D j => simp only [Step.lvl] at hlt hle; omega
    | P k w' =>
      simp only [Step.lvl] at hlt hle
      obtain rfl : k = m - 1 := by omega
      obtain ⟨hc, g, e, rfl⟩ := sib_of_step hx hU hm hr hX
      refine ⟨g, e, hc, Or.inr ?_⟩
      rcases h3 with h3 | ⟨k', y1, y2, e1, e2, h5⟩
      · simp [Step.lvl] at h3
      · simp only [Step.P.injEq] at e1 e2
        rw [e1.2, e2.2]
        exact h5
  · obtain ⟨hc, -⟩ := sib_of_step hx hU hm hr hX
    exact ⟨f, a, hc, Or.inl ⟨rfl, rfl⟩⟩

end KeyOrder

end F4

end Term

end PiNColl
