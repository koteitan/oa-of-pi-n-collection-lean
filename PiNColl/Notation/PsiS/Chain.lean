import PiNColl.Notation.PsiS.Occ

/-!
# The fragment with ψ_S for †-terms S: chains and the key order

The chain of an atom x on the level of I_N consists of x, its link T (for x = T^{†j} and
x = ψ_{T^{†k}}(a)), the link of T, and so on (`Term.Chain`). The keys of the members of the chain
of x are the initial segments of the key of x.

This file proves the trichotomy, the asymmetry and the transitivity of the key order, given the
corresponding properties of `ltAtom` on the ψ-terms with a common subscript on the chains.
-/

namespace PiNColl

namespace Term

/-- x lies on the chain of y. -/
inductive Chain (x : Term) : Term → Prop
  | refl : Chain x x
  | dag {j : ℕ} {T : Term} : Chain x T → Chain x (.dag j T)
  | psi {k : ℕ} {T : Term} {f : FTerm} {a : Term} : Chain x T → Chain x (.psi (.dag k T) f a)

/-- Two ψ-terms with a common subscript (and no finite function). -/
def Sib (u v : Term) : Prop := ∃ σ e e', u = .psi σ .nil e ∧ v = .psi σ .nil e'

section Lists

variable {α : Type*} {r : α → α → Prop}

theorem lex_append_right : ∀ {A B : List α} (l : List α), List.Lex r A B → List.Lex r A (B ++ l)
  | [], _ :: _, _, _ => List.Lex.nil
  | _ :: _, _ :: _, l, h => by
    rw [List.cons_lex_cons_iff] at h
    rcases h with h | ⟨rfl, h⟩
    · exact List.Lex.rel h
    · exact List.Lex.cons (lex_append_right l h)

theorem lex_of_append_left : ∀ {A B : List α} (l : List α), List.Lex r (A ++ l) B → List.Lex r A B
  | [], [], _, h => by simp at h
  | [], _ :: _, _, _ => List.Lex.nil
  | _ :: _, [], _, h => by cases h
  | a :: A, b :: B, l, h => by
    rw [List.cons_append, List.cons_lex_cons_iff] at h
    rcases h with h | ⟨rfl, h⟩
    · exact List.Lex.rel h
    · exact List.Lex.cons (lex_of_append_left l h)

theorem not_lex_append_self (hi : ∀ e, ¬ r e e) : ∀ (A l : List α), ¬ List.Lex r (A ++ l) A
  | [], _, h => by cases h
  | a :: A, l, h => by
    rw [List.cons_append, List.cons_lex_cons_iff] at h
    rcases h with h | ⟨-, h⟩
    · exact hi a h
    · exact not_lex_append_self hi A l h

/-- Below L ++ [b], and every c at the position of b below b is below a: below L ++ a :: t. -/
theorem lex_replace_tail {a b : α} {t : List α} :
    ∀ {L X : List α}, (∀ c X', X = L ++ c :: X' → r c b → r c a) →
      List.Lex r X (L ++ [b]) → List.Lex r X (L ++ a :: t)
  | [], [], _, _ => List.Lex.nil
  | [], c :: X', H, h => by
    simp only [List.nil_append, List.cons_lex_cons_iff, List.not_lex_nil, and_false,
      or_false] at h
    exact List.Lex.rel (H c X' rfl h)
  | _ :: _, [], _, _ => List.Lex.nil
  | e :: L, c :: X', H, h => by
    simp only [List.cons_append, List.cons_lex_cons_iff] at h ⊢
    rcases h with h | ⟨rfl, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨rfl, lex_replace_tail (fun c' X'' e' hc ↦ H c' X'' (by simp [e']) hc) h⟩

/-- Between L ++ [a] and L ++ [b]: L followed by an element between a and b. -/
theorem lex_between {a b : α} :
    ∀ {L X : List α}, (∀ pre e e' p q, L = pre ++ e :: p → X = pre ++ e' :: q → r e e' →
      ¬ r e' e) → (∀ e ∈ L, ¬ r e e) →
      List.Lex r (L ++ [a]) X → List.Lex r X (L ++ [b]) →
      ∃ c X', X = L ++ c :: X' ∧ (r a c ∨ (a = c ∧ X' ≠ [])) ∧ r c b
  | [], [], _, _, h1, _ => by cases h1
  | [], c :: X', _, _, h1, h2 => by
    simp only [List.nil_append, List.cons_lex_cons_iff, List.not_lex_nil, and_false,
      or_false] at h1 h2
    refine ⟨c, X', rfl, ?_, h2⟩
    rcases h1 with h1 | ⟨rfl, h1⟩
    · exact Or.inl h1
    · exact Or.inr ⟨rfl, by rintro rfl; cases h1⟩
  | _ :: _, [], _, _, h1, _ => by cases h1
  | e :: L, e' :: X', Ha, Hi, h1, h2 => by
    simp only [List.cons_append, List.cons_lex_cons_iff] at h1 h2
    rcases h1 with h1 | ⟨rfl, h1⟩
    · rcases h2 with h2 | ⟨rfl, -⟩
      · exact absurd h2 (Ha [] e e' L X' rfl rfl h1)
      · exact absurd h1 (Hi _ (by simp))
    · rcases h2 with h2 | ⟨-, h2⟩
      · exact absurd h2 (Hi _ (by simp))
      · obtain ⟨c, X'', rfl, h3, h4⟩ := lex_between
          (fun pre f f' p q e1 e2 ↦ Ha (e :: pre) f f' p q (by simp [e1]) (by simp [e2]))
          (fun f hf ↦ Hi f (by simp [hf])) h1 h2
        exact ⟨c, X'', by simp, h3, h4⟩

/-- A list that splits as `pre ++ s :: l` and ends with d. -/
theorem append_single_eq {L pre l : List α} {d s : α} (h : L ++ [d] = pre ++ s :: l) :
    (l = [] ∧ L = pre ∧ s = d) ∨ ∃ l', l = l' ++ [d] ∧ L = pre ++ s :: l' := by
  rcases List.eq_nil_or_concat l with rfl | ⟨l', x, rfl⟩
  · have := List.append_inj' h rfl
    simp only [List.cons.injEq, and_true] at this
    exact Or.inl ⟨rfl, this.1, this.2.symm⟩
  · right
    rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at h
    have := List.append_inj' h rfl
    simp only [List.cons.injEq, and_true] at this
    exact ⟨l', by rw [List.concat_eq_append, this.2], this.1⟩

/-- Below the last element b, and every c above b at its position is above a: L ++ [a] is below
too. -/
theorem lex_lower_last {a b : α} (hab : r a b) :
    ∀ {L X : List α}, (∀ c X', X = L ++ c :: X' → r b c → r a c) →
      List.Lex r (L ++ [b]) X → List.Lex r (L ++ [a]) X
  | [], [], _, h => by cases h
  | [], c :: X', H, h => by
    simp only [List.nil_append, List.cons_lex_cons_iff] at h ⊢
    rcases h with h | ⟨rfl, -⟩
    · exact Or.inl (H c X' rfl h)
    · exact Or.inl hab
  | _ :: _, [], _, h => by cases h
  | e :: L, c :: X', H, h => by
    simp only [List.cons_append, List.cons_lex_cons_iff] at h ⊢
    rcases h with h | ⟨rfl, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨rfl, lex_lower_last hab (fun c' X'' e' hc ↦ H c' X'' (by simp [e']) hc) h⟩

end Lists

section Chain

variable {N : ℕ}

theorem Chain.trans {x y z : Term} (h1 : Chain x y) (h2 : Chain y z) : Chain x z := by
  induction h2 with
  | refl => exact h1
  | dag _ ih => exact .dag ih
  | psi _ ih => exact .psi ih

theorem Chain.size_le {x y : Term} (h : Chain x y) : x.size ≤ y.size := by
  induction h <;> (try simp only [size]) <;> omega

theorem Chain.eq_of_size {x y : Term} (h : Chain x y) (hs : y.size ≤ x.size) : x = y := by
  cases h with
  | refl => rfl
  | dag h => have := h.size_le; simp only [size] at hs; omega
  | psi h => have := h.size_le; simp only [size] at hs; omega

theorem Chain.occF {Bσ : Term → Bool} {σ x y : Term} (h : Chain x y) : OccF Bσ σ x y := by
  induction h with
  | refl => exact .refl
  | dag _ ih => exact .base ih
  | psi _ ih => exact .link ih

theorem Chain.rootS_eq {x y : Term} (h : Chain x y) : rootS y = rootS x := by
  induction h with
  | refl => rfl
  | dag _ ih => simpa using ih
  | psi _ ih => simpa using ih

theorem Chain.steps {x y : Term} (h : Chain x y) : ∃ l, stepsS y = stepsS x ++ l := by
  induction h with
  | refl => exact ⟨[], by simp⟩
  | @dag j T _ ih =>
    obtain ⟨l, hl⟩ := ih
    exact ⟨l ++ [.D j], by simp [hl]⟩
  | @psi k T f a _ ih =>
    obtain ⟨l, hl⟩ := ih
    exact ⟨l ++ [.P (k - 1) (.psi (.dag k T) f a)], by simp [hl]⟩

/-- A proper member of the chain of y has a proper initial segment of the steps of y. -/
theorem Chain.steps_ne {x y : Term} (h : Chain x y) (hne : x ≠ y) :
    ∃ s l, stepsS y = stepsS x ++ s :: l := by
  induction h with
  | refl => exact absurd rfl hne
  | @dag j T h ih =>
    by_cases hT : x = T
    · subst hT
      exact ⟨.D j, [], by simp⟩
    · obtain ⟨s, l, hl⟩ := ih hT
      exact ⟨s, l ++ [.D j], by simp [hl]⟩
  | @psi k T f a h ih =>
    by_cases hT : x = T
    · subst hT
      exact ⟨.P (k - 1) (.psi (.dag k x) f a), [], by simp⟩
    · obtain ⟨s, l, hl⟩ := ih hT
      exact ⟨s, l ++ [.P (k - 1) (.psi (.dag k T) f a)], by simp [hl]⟩

theorem Chain.b2s {x y : Term} (h : Chain x y) (hy : B2S N y) : B2S N x := by
  induction h with
  | refl => exact hy
  | dag _ ih => exact ih (hy.frag.dag_base)
  | psi _ ih =>
    have := hy.frag
    obtain ⟨rfl, -, -⟩ := this.psi_cases
    exact ih this.psiD_sub.dag_base

/-- The root lies on the chain. -/
theorem B2S.chain_root {x : Term} (hx : B2S N x) : Chain (rootS x) x := by
  rcases hx with rfl | hx
  · exact .refl
  rcases hx.cases with ⟨a, rfl, -⟩ | ⟨j, T, rfl, hf⟩ | ⟨k, T, a, rfl, hf⟩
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
  rcases hx.cases with ⟨a, rfl, -⟩ | ⟨j, T, rfl, hf⟩ | ⟨k, T, a, rfl, hf⟩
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
    c = w ∧ ∃ U e, w = .psi (.dag (k + 1) U) .nil e ∧ stepsS U = pre ∧ rootS U = rootS c ∧
      B2S N U ∧ FragS N w := by
  rcases hc with rfl | hc
  · simp at h
  rcases hc.cases with ⟨a, rfl, -⟩ | ⟨j, T, rfl, -⟩ | ⟨k', T, a, rfl, hf⟩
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
    exact ⟨rfl, T, a, rfl, h1, by simp, hf.psiD_sub.dag_base, hf⟩

/-- Two members of chains with the same root whose keys end with P-steps of the same level after
a common initial segment have a common subscript. -/
theorem sib_of_steps {x y u v : Term} (hx : B2S N x) (hy : B2S N y) (hr : rootS x = rootS y)
    (hu : Chain u x) (hv : Chain v y) {pre : List Step} {k : ℕ} {w w' : Term}
    (h1 : stepsS u = pre ++ [.P k w]) (h2 : stepsS v = pre ++ [.P k w']) :
    u = w ∧ v = w' ∧ Sib w w' := by
  obtain ⟨rfl, U, e, rfl, hU, hrU, hUb, -⟩ := (hu.b2s hx).last_P h1
  obtain ⟨rfl, U', e', rfl, hU', hrU', hUb', -⟩ := (hv.b2s hy).last_P h2
  have hUU : U = U' := B2S.eq_of_key hUb hUb'
    (by rw [hrU, hrU', hu.rootS_eq.symm, hv.rootS_eq.symm, hr]) (by rw [hU, hU'])
  subst hUU
  exact ⟨rfl, rfl, _, e, e', rfl, rfl⟩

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
      rcases H _ _ hrx hry ⟨_, b, a, rfl, rfl⟩ hr with h | h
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
      have := H _ _ (hb ▸ hx.chain_root) (ha ▸ hy.chain_root) ⟨_, b, a, rfl, rfl⟩ h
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
      ⟨_, c, b, rfl, rfl⟩ ⟨_, b, a, rfl, rfl⟩ h1 h2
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

/-- A proper member of the chain of y is below y. -/
theorem Chain.keyLtS {x y : Term} (h : Chain x y) (hne : x ≠ y) : KeyLtS N x y := by
  obtain ⟨s, l, hl⟩ := h.steps_ne hne
  exact keyLtS_prefix h.rootS_eq hl

/-- Below a member of the chain of y: below y. -/
theorem KeyLtS.chain_right {x c y : Term} (h : KeyLtS N x c) (hc : Chain c y) :
    KeyLtS N x y := by
  obtain ⟨l, hl⟩ := hc.steps
  unfold KeyLtS at h ⊢
  rw [hc.rootS_eq, hl]
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, lex_append_right l h2⟩

/-- Below y: the members of the chain of x are below y. -/
theorem KeyLtS.chain_left {u x y : Term} (h : KeyLtS N x y) (hu : Chain u x) :
    KeyLtS N u y := by
  obtain ⟨l, hl⟩ := hu.steps
  unfold KeyLtS at h ⊢
  rw [hu.rootS_eq, hl] at h
  rcases h with h | ⟨h1, h2⟩
  · exact Or.inl h
  · exact Or.inr ⟨h1, lex_of_append_left l h2⟩

/-! ### The subscript σ = U^{†m} and its ψ-terms -/

theorem step_lvl_D_lt {N : ℕ} {c : Step} {m : ℕ} (h : StepLt N c (.D m)) : c.lvl < 2 * m := by
  rcases h with h | ⟨k, x, y, -, h, -⟩
  · simpa [Step.lvl] using h
  · cases h

theorem step_lvl_D_gt {N : ℕ} {c : Step} {m : ℕ} (h : StepLt N (.D m) c) : 2 * m < c.lvl := by
  rcases h with h | ⟨k, x, y, h, -, -⟩
  · simpa [Step.lvl] using h
  · cases h

/-- ψ_σ(a) < σ for σ = U^{†m}. -/
theorem keyLtS_psi_sub {m : ℕ} {U : Term} (a : Term) (hm : 0 < m) :
    KeyLtS N (.psi (.dag m U) .nil a) (.dag m U) := by
  unfold KeyLtS
  simp only [rootS_psiD, rootS_dag, stepsS_psiD, stepsS_dag]
  refine Or.inr ⟨by simp, ?_⟩
  rw [lex_append_left_iff (fun s _ ↦ StepLt.irrefl N s)]
  exact List.Lex.rel (StepLt.of_lvl (by simp [Step.lvl]; omega))

/-- σ < w gives ψ_σ(a) < w. -/
theorem keyLtS_psi_of_sub {m : ℕ} {U w : Term} (a : Term) (hm : 0 < m)
    (h : KeyLtS N (.dag m U) w) : KeyLtS N (.psi (.dag m U) .nil a) w := by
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
theorem keyLtS_sub_of_psi {m : ℕ} {U w : Term} (a : Term) (hm : 0 < m)
    (h : KeyLtS N w (.psi (.dag m U) .nil a)) : KeyLtS N w (.dag m U) := by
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
    Chain w x ∧ ∃ e, w = .psi (.dag m U) .nil e := by
  obtain ⟨c, hc, hs, hrc⟩ := hx.step_chain h
  obtain ⟨rfl, U', e, rfl, hU', hrU', hU'b, -⟩ := (hc.b2s hx).last_P hs
  have := B2S.eq_of_key hU'b hU (by rw [hrU', hrc, hr]) hU'
  subst this
  have hm' : m - 1 + 1 = m := by omega
  rw [hm'] at hc ⊢
  exact ⟨hc, e, rfl⟩

/-- Below σ = U^{†m} and with no ψ_σ(e) on the chain: below every atom with a ψ_σ(e) on its
chain. -/
theorem keyLtS_low {v w : Term} {m : ℕ} {U e : Term} (hv : B2S N v) (hU : B2S N U) (hm : 0 < m)
    (h : KeyLtS N v (.dag m U)) (hnf : ∀ e', ¬ Chain (.psi (.dag m U) .nil e') v)
    (hw : Chain (.psi (.dag m U) .nil e) w) : KeyLtS N v w := by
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
        obtain ⟨hc', e', rfl⟩ := sib_of_step hv hU hm h1 hX
        exact absurd hc' (hnf e')
      · exact StepLt.of_lvl (by simp only [Step.lvl] at hlt ⊢; omega)

/-- Between ψ_σ(a) and σ = U^{†m}: an atom with ψ_σ(e) ≥ ψ_σ(a) on its chain. -/
theorem keyLtS_interval {x U a : Term} {m : ℕ} (hx : B2S N x)
    (hy : FragS N (.psi (.dag m U) .nil a))
    (H : ∀ u v, Chain u (.psi (.dag m U) .nil a) → Chain v x → Sib u v →
      ltAtom N u v = true → ltAtom N v u = false)
    (h1 : KeyLtS N (.psi (.dag m U) .nil a) x) (h2 : KeyLtS N x (.dag m U)) :
    ∃ e, Chain (.psi (.dag m U) .nil e) x ∧
      (e = a ∨ ltAtom N (.psi (.dag m U) .nil a) (.psi (.dag m U) .nil e) = true) := by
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
      have hrU : Chain (rootS U) (.psi (.dag m U) .nil a) := .psi hU.chain_root
      rw [hb] at hrU
      have := H _ _ hrU (hc ▸ hx.chain_root) ⟨_, b, c, rfl, rfl⟩ h1
      rw [this] at h2
      cases h2
    · exact h2
    · exact h1.symm
    · exact h2
  have l1 : List.Lex (StepLt N) (stepsS U ++ [.P (m - 1) (.psi (.dag m U) .nil a)]) (stepsS x) := by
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
      obtain ⟨hc, e, rfl⟩ := sib_of_step hx hU hm hr hX
      refine ⟨e, hc, Or.inr ?_⟩
      rcases h3 with h3 | ⟨k', y1, y2, e1, e2, h5⟩
      · simp [Step.lvl] at h3
      · simp only [Step.P.injEq] at e1 e2
        rw [e1.2, e2.2]
        exact h5
  · obtain ⟨hc, -⟩ := sib_of_step hx hU hm hr hX
    exact ⟨a, hc, Or.inl rfl⟩

end KeyOrder

end Term

end PiNColl
