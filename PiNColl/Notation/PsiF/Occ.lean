import PiNColl.Notation.PsiF.Key

/-!
# The fragment with ψ_S^f for †-terms S: occurrences and K_X

The facts on `Term.OccF`, `Term.OccNB` and K_X of `PiNColl.Notation.PsiS.Occ` that depend on the
fragment. A ψ-term ψ_σ^f(a) of the fragment has SC(fld f) ⊆ SC(a), so K_X(fld f) ⊆ K_X(a)
(`Term.F4.KsetF_sub`), and K_X(ψ_σ^f(a)) has the same elements as for f = ∅.
-/

namespace PiNColl

namespace Term

/-! ### K_X through the strongly critical components -/

section KSC

variable (B : Term → Bool)

/-- K_X(x) is the union of K_X(A) over the strongly critical components A of x. -/
theorem mem_Kset_iff_SC : ∀ (x t : Term), t ∈ Kset B x ↔ ∃ A ∈ SC x, t ∈ Kset B A
  | .zero, t => by simp [Kset, SC]
  | .Omega, t => by simp [Kset, SC]
  | .IN, t => by simp [Kset, SC]
  | .add a b, t => by
    simp only [Kset, SC, List.mem_append, mem_Kset_iff_SC a t, mem_Kset_iff_SC b t]
    constructor
    · rintro (⟨A, h1, h2⟩ | ⟨A, h1, h2⟩)
      · exact ⟨A, Or.inl h1, h2⟩
      · exact ⟨A, Or.inr h1, h2⟩
    · rintro ⟨A, h1 | h1, h2⟩
      · exact Or.inl ⟨A, h1, h2⟩
      · exact Or.inr ⟨A, h1, h2⟩
  | .phi a b, t => by
    simp only [Kset, SC, List.mem_append, mem_Kset_iff_SC a t, mem_Kset_iff_SC b t]
    constructor
    · rintro (⟨A, h1, h2⟩ | ⟨A, h1, h2⟩)
      · exact ⟨A, Or.inl h1, h2⟩
      · exact ⟨A, Or.inr h1, h2⟩
    · rintro ⟨A, h1 | h1, h2⟩
      · exact Or.inl ⟨A, h1, h2⟩
      · exact Or.inr ⟨A, h1, h2⟩
  | .psi σ f a, t => by simp [SC]
  | .dag j a, t => by simp [SC]
  | .ibr τ, t => by simp [SC]
  | .coll α ρ S, t => by simp [SC]

/-- SC(x) ⊆ SC(y) gives K_X(x) ⊆ K_X(y). -/
theorem Kset_sub_of_SC {x y : Term} (h : ∀ A ∈ SC x, A ∈ SC y) :
    ∀ t ∈ Kset B x, t ∈ Kset B y := by
  intro t ht
  rw [mem_Kset_iff_SC] at ht ⊢
  obtain ⟨A, h1, h2⟩ := ht
  exact ⟨A, h A h1, h2⟩

theorem Kset_psi (τ : Term) (f : FTerm) (a : Term) :
    Kset B (.psi τ f a) =
      if B (.psi τ f a) then [] else a :: (Kset B τ ++ Kset B a ++ KsetF B f) := by
  by_cases h : B (.psi τ f a) = true <;> simp_all [Kset]

end KSC

namespace F4

section Occ

variable {N : ℕ} {Bσ B : Term → Bool} {σ : Term}

/-- The subscript of a ψ-term of the fragment is in the fragment. -/
theorem FragS.psi_sub {τ : Term} {f : FTerm} {a : Term} (h : FragS N (.psi τ f a)) :
    FragS N τ := by
  obtain ⟨-, -, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨k, T, rfl, hσ, -⟩⟩ := h.psi_cases
  · trivial
  · trivial
  · exact hσ

theorem FragS.psi_arg {τ : Term} {f : FTerm} {a : Term} (h : FragS N (.psi τ f a)) :
    FragS N a :=
  h.psi_cases.2.1

/-- The finite function of a ψ-term of the fragment is ∅ or {(d, ξ)} with SC(d) ∪ SC(ξ) ⊆
SC(a). -/
theorem FragS.fok {τ : Term} {f : FTerm} {a : Term} (h : FragS N (.psi τ f a)) : FOK N f a := by
  obtain ⟨-, -, ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨k, T, rfl, -, -, -, hF⟩⟩ := h.psi_cases
  · exact Or.inl rfl
  · exact Or.inl rfl
  · exact hF

theorem FragS.of_occF {x c : Term} (hc : FragS N c) (h : OccF Bσ σ x c) : FragS N x := by
  induction h with
  | refl => exact hc
  | addL _ ih => exact ih hc.2.1
  | addR _ ih => exact ih hc.2.2
  | phiL _ ih => exact ih hc.2.1
  | phiR _ ih => exact ih hc.2.2
  | sib _ ih => exact ih hc.psi_arg
  | hsub _ _ ih => exact ih hc.psi_sub
  | harg _ _ ih => exact ih hc.psi_arg
  | link _ ih => exact ih hc.psi_sub.2.2
  | base _ ih => exact ih hc.2.2

theorem FragS.of_occNB {x c : Term} (hc : FragS N c) (h : OccNB B x c) : FragS N x :=
  hc.of_occF (h.toF (σ := .zero))

end Occ

/-! ### K_X on the fragment -/

section K

variable {N : ℕ} (B : Term → Bool)

/-- K_X(fld f) ⊆ K_X(a) for ψ_σ^f(a) in the fragment. -/
theorem KsetF_sub {τ : Term} {f : FTerm} {a : Term} (hc : FragS N (.psi τ f a)) :
    ∀ t ∈ KsetF B f, t ∈ Kset B a := by
  rcases hc.fok with rfl | ⟨d, ξ, rfl, -, -, hd, hξ⟩
  · simp [KsetF]
  · intro t ht
    simp only [KsetF, List.append_nil, List.mem_append] at ht
    rcases ht with ht | ht
    · exact Kset_sub_of_SC B hd t ht
    · exact Kset_sub_of_SC B hξ t ht

/-- The elements of K_X(ψ_σ^f(a)) for ψ_σ^f(a) in the fragment. -/
theorem mem_Kset_psi {τ : Term} {f : FTerm} {a : Term} (hc : FragS N (.psi τ f a)) (t : Term) :
    t ∈ Kset B (.psi τ f a) ↔
      B (.psi τ f a) = false ∧ (t = a ∨ t ∈ Kset B τ ∨ t ∈ Kset B a) := by
  rw [Kset_psi]
  by_cases hB : B (.psi τ f a) = true
  · simp [hB]
  · have hB' : B (.psi τ f a) = false := by simpa using hB
    simp only [hB', Bool.false_eq_true, if_false, List.mem_cons, List.mem_append, true_and]
    constructor
    · rintro (h | (h | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inr (KsetF_sub B hc t h))
    · rintro (h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl (Or.inl h))
      · exact Or.inr (Or.inl (Or.inr h))

theorem Kset_dag' (j : ℕ) (a : Term) :
    Kset B (.dag j a) = if B (.dag j a) then [] else Kset B a := by
  by_cases h : B (.dag j a) = true <;> simp_all [Kset]

/-- t ∈ K_X(c) is the argument of a ψ-term ψ_τ^g(t) not below X that occurs in c through atoms
not below X. -/
theorem occ_of_mem_KsetS {t : Term} : ∀ {c : Term}, FragS N c → t ∈ Kset B c →
    ∃ τ g, OccNB B (.psi τ g t) c ∧ B (.psi τ g t) = false
  | .zero, _, h => by simp [Kset] at h
  | .Omega, _, h => by simp [Kset] at h
  | .IN, _, h => by simp [Kset] at h
  | .add a b, hc, h => by
    simp only [Kset, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨τ, g, h1, h2⟩ := occ_of_mem_KsetS hc.2.1 h; exact ⟨τ, g, .addL h1, h2⟩
    · obtain ⟨τ, g, h1, h2⟩ := occ_of_mem_KsetS hc.2.2 h; exact ⟨τ, g, .addR h1, h2⟩
  | .phi a b, hc, h => by
    simp only [Kset, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨τ, g, h1, h2⟩ := occ_of_mem_KsetS hc.2.1 h; exact ⟨τ, g, .phiL h1, h2⟩
    · obtain ⟨τ, g, h1, h2⟩ := occ_of_mem_KsetS hc.2.2 h; exact ⟨τ, g, .phiR h1, h2⟩
  | .psi σ f a, hc, h => by
    have ha := hc.psi_arg
    rw [mem_Kset_psi B hc] at h
    obtain ⟨hB', h | h | h⟩ := h
    · subst h
      exact ⟨σ, f, .refl, hB'⟩
    · obtain ⟨τ, g, h1, h2⟩ := occ_of_mem_KsetS hc.psi_sub h
      exact ⟨τ, g, .sub hB' h1, h2⟩
    · obtain ⟨τ, g, h1, h2⟩ := occ_of_mem_KsetS ha h
      exact ⟨τ, g, .arg hB' h1, h2⟩
  | .dag j a, hc, h => by
    rw [Kset_dag'] at h
    by_cases hB : B (.dag j a) = true
    · simp [hB] at h
    · have hB' : B (.dag j a) = false := by simpa using hB
      simp only [hB', Bool.false_eq_true, if_false] at h
      obtain ⟨τ, g, h1, h2⟩ := occ_of_mem_KsetS hc.2.2 h
      exact ⟨τ, g, .base hB' h1, h2⟩

/-- An element t of K_X(c) is a term of the fragment, shorter than c by at least 2. -/
theorem frag_of_mem_KsetS {c t : Term} (hc : FragS N c) (ht : t ∈ Kset B c) :
    FragS N t ∧ t.size + 2 ≤ c.size := by
  obtain ⟨τ, g, h1, -⟩ := occ_of_mem_KsetS B hc ht
  have h2 := h1.size_le
  have := size_pos τ
  simp only [size] at h2
  exact ⟨(hc.of_occNB h1).psi_arg, by omega⟩

/-- K_X(c) ⊆ K_Y(c) if every atom below Y that occurs in c through atoms not below Y is below
X. -/
theorem Kset_subset_of (B' : Term → Bool) : ∀ {c : Term}, FragS N c →
    (∀ v, OccNB B v c → v.isAtom = true → B v = true → B' v = true) →
    ∀ t ∈ Kset B' c, t ∈ Kset B c
  | .zero, _, _, t, ht => by simp [Kset] at ht
  | .Omega, _, _, t, ht => by simp [Kset] at ht
  | .IN, _, _, t, ht => by simp [Kset] at ht
  | .add a b, hc, hB, t, ht => by
    simp only [Kset, List.mem_append] at ht ⊢
    exact ht.imp (Kset_subset_of B' hc.2.1 (fun v hv ↦ hB v (.addL hv)) t)
      (Kset_subset_of B' hc.2.2 (fun v hv ↦ hB v (.addR hv)) t)
  | .phi a b, hc, hB, t, ht => by
    simp only [Kset, List.mem_append] at ht ⊢
    exact ht.imp (Kset_subset_of B' hc.2.1 (fun v hv ↦ hB v (.phiL hv)) t)
      (Kset_subset_of B' hc.2.2 (fun v hv ↦ hB v (.phiR hv)) t)
  | .psi σ f a, hc, hB, t, ht => by
    have ha := hc.psi_arg
    rw [mem_Kset_psi B' hc] at ht
    rw [mem_Kset_psi B hc]
    obtain ⟨hB', ht⟩ := ht
    have hBa : B (.psi σ f a) = false := by
      by_contra h
      have := hB _ .refl rfl (by simpa using h)
      rw [hB'] at this
      cases this
    refine ⟨hBa, ?_⟩
    rcases ht with rfl | ht | ht
    · exact Or.inl rfl
    · exact Or.inr (Or.inl
        (Kset_subset_of B' hc.psi_sub (fun v hv ↦ hB v (.sub hBa hv)) t ht))
    · exact Or.inr (Or.inr (Kset_subset_of B' ha (fun v hv ↦ hB v (.arg hBa hv)) t ht))
  | .dag j a, hc, hB, t, ht => by
    rw [Kset_dag'] at ht ⊢
    by_cases hB' : B' (.dag j a) = true
    · simp [hB'] at ht
    · have hBa : B (.dag j a) = false := by
        by_contra h
        exact hB' (hB _ .refl rfl (by simpa using h))
      simp only [hB', Bool.false_eq_true, if_false] at ht
      simp only [hBa, Bool.false_eq_true, if_false]
      exact Kset_subset_of B' hc.2.2 (fun v hv ↦ hB v (.base hBa hv)) t ht

end K

/-! ### Reaching a ψ-term ψ_σ^h(y) by K_X -/

section Reach

variable {N : ℕ} (B Bσ : Term → Bool) {σ : Term}

theorem B2S.isAtom_of_ne {T : Term} (h : B2S N T) (h0 : T ≠ .zero) : T.isAtom = true :=
  (h.resolve_left h0).1.1

/-- The hypotheses on "below X" for X = ψ_σ^g(·) that `Term.F4.Kset_reachF` needs, for the
atoms of length at most m: the atoms not below σ are not below X, and the link T of
ψ_{T^{†k}}^f(a) and of T^{†j} is below X if they are. -/
structure ReachHyp (N m : ℕ) (B Bσ : Term → Bool) : Prop where
  high : ∀ v, FragS N v → v.isAtom = true → v.size ≤ m → Bσ v = false → B v = false
  link : ∀ k T f a, FragS N (.psi (.dag k T) f a) → (Term.psi (.dag k T) f a).size ≤ m →
    B (.psi (.dag k T) f a) = true → T ≠ .zero → B T = true
  base : ∀ j T, FragS N (.dag j T) → (Term.dag j T).size ≤ m → B (.dag j T) = true →
    T ≠ .zero → B T = true
  sub : ∀ k T f a, FragS N (.psi (.dag k T) f a) → (Term.psi (.dag k T) f a).size ≤ m →
    B (.dag k T) = true → B (.psi (.dag k T) f a) = true

variable {B Bσ} {m : ℕ}

/-- A ψ-term ψ_σ^h(y) that occurs in an atom c below X lies in (or is) a ψ-term ψ_σ^g(z)
below X on the way. -/
theorem reach_belowF (H : ReachHyp N m B Bσ) {h : FTerm} {y : Term} : ∀ {c : Term},
    FragS N c → c.size ≤ m → c.isAtom = true → B c = true → OccF Bσ σ (.psi σ h y) c →
    ∃ g z, OccF Bσ σ (.psi σ g z) c ∧ B (.psi σ g z) = true ∧
      ((g = h ∧ z = y) ∨ OccF Bσ σ (.psi σ h y) z)
  | _, _, _, _, hB, .refl => ⟨h, y, .refl, hB, Or.inl ⟨rfl, rfl⟩⟩
  | _, _, _, _, hB, .sib h' => ⟨_, _, .refl, hB, Or.inr h'⟩
  | _, hc, hm, ha, hB, .hsub hh _ => by
    rw [H.high _ hc ha hm hh] at hB
    cases hB
  | _, hc, hm, ha, hB, .harg hh _ => by
    rw [H.high _ hc ha hm hh] at hB
    cases hB
  | .psi (.dag k T) f a, hc, hm, _, hB, .link h' => by
    have hT0 : T ≠ .zero := by
      rintro rfl
      cases h'.eq_zero
    have hTf := hc.psi_sub.dag_base
    obtain ⟨g, z, h1, h2, h3⟩ := reach_belowF H hTf.frag
      (by simp only [size] at hm; omega) (hTf.isAtom_of_ne hT0)
      (H.link k T f a hc hm hB hT0) h'
    exact ⟨g, z, .link h1, h2, h3⟩
  | .dag j T, hc, hm, _, hB, .base h' => by
    have hT0 : T ≠ .zero := by
      rintro rfl
      cases h'.eq_zero
    have hTf := hc.dag_base
    obtain ⟨g, z, h1, h2, h3⟩ := reach_belowF H hTf.frag (by simp only [size] at hm; omega)
      (hTf.isAtom_of_ne hT0) (H.base j T hc hm hB hT0) h'
    exact ⟨g, z, .base h1, h2, h3⟩

/-- A ψ-term ψ_σ^h(y) ⊑_F c lies in (or is) a ψ-term ψ_σ^g(z) ⊑_F c below X, or is reached by
K_X(c): y ∈ K_X(c) and K_X(y) ⊆ K_X(c). -/
theorem Kset_reachF (H : ReachHyp N m B Bσ) {h : FTerm} {y : Term} : ∀ {c : Term},
    FragS N c → c.size ≤ m → OccF Bσ σ (.psi σ h y) c →
    (∃ g z, OccF Bσ σ (.psi σ g z) c ∧ B (.psi σ g z) = true ∧
        ((g = h ∧ z = y) ∨ OccF Bσ σ (.psi σ h y) z)) ∨
      (B (.psi σ h y) = false ∧ y ∈ Kset B c ∧ ∀ t ∈ Kset B y, t ∈ Kset B c)
  | _, _, _, .refl => by
    by_cases hB : B (.psi σ h y) = true
    · exact Or.inl ⟨h, y, .refl, hB, Or.inl ⟨rfl, rfl⟩⟩
    · have hB' : B (.psi σ h y) = false := by simpa using hB
      exact Or.inr ⟨hB', by simp [Kset_psi, hB'],
        fun t ht ↦ by simp [Kset_psi, hB', ht]⟩
  | .add a b, hc, hm, .addL h' => by
    rcases Kset_reachF H hc.2.1 (by simp only [size] at hm; omega) h' with
      ⟨g, z, h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨g, z, .addL h1, h2, h3⟩
    · exact Or.inr ⟨h1, by simp [Kset, h2], fun t ht ↦ by simp [Kset, h3 t ht]⟩
  | .add a b, hc, hm, .addR h' => by
    rcases Kset_reachF H hc.2.2 (by simp only [size] at hm; omega) h' with
      ⟨g, z, h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨g, z, .addR h1, h2, h3⟩
    · exact Or.inr ⟨h1, by simp [Kset, h2], fun t ht ↦ by simp [Kset, h3 t ht]⟩
  | .phi a b, hc, hm, .phiL h' => by
    rcases Kset_reachF H hc.2.1 (by simp only [size] at hm; omega) h' with
      ⟨g, z, h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨g, z, .phiL h1, h2, h3⟩
    · exact Or.inr ⟨h1, by simp [Kset, h2], fun t ht ↦ by simp [Kset, h3 t ht]⟩
  | .phi a b, hc, hm, .phiR h' => by
    rcases Kset_reachF H hc.2.2 (by simp only [size] at hm; omega) h' with
      ⟨g, z, h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨g, z, .phiR h1, h2, h3⟩
    · exact Or.inr ⟨h1, by simp [Kset, h2], fun t ht ↦ by simp [Kset, h3 t ht]⟩
  | .psi _ f a, hc, hm, .sib h' => by
    have ha := hc.psi_arg
    by_cases hB : B (.psi σ f a) = true
    · exact Or.inl ⟨f, a, .refl, hB, Or.inr h'⟩
    · have hB' : B (.psi σ f a) = false := by simpa using hB
      rcases Kset_reachF H ha (by simp only [size] at hm; omega) h' with
        ⟨g, z, h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨g, z, .sib h1, h2, h3⟩
      · exact Or.inr ⟨h1, by simp [Kset_psi, hB', h2],
          fun t ht ↦ by simp [Kset_psi, hB', h3 t ht]⟩
  | .psi τ f a, hc, hm, .hsub hh h' => by
    have hB' := H.high _ hc rfl hm hh
    rcases Kset_reachF H hc.psi_sub (by simp only [size] at hm; omega) h' with
      ⟨g, z, h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨g, z, .hsub hh h1, h2, h3⟩
    · exact Or.inr ⟨h1, by simp [Kset_psi, hB', h2],
        fun t ht ↦ by simp [Kset_psi, hB', h3 t ht]⟩
  | .psi τ f a, hc, hm, .harg hh h' => by
    have ha := hc.psi_arg
    have hB' := H.high _ hc rfl hm hh
    rcases Kset_reachF H ha (by simp only [size] at hm; omega) h' with
      ⟨g, z, h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨g, z, .harg hh h1, h2, h3⟩
    · exact Or.inr ⟨h1, by simp [Kset_psi, hB', h2],
        fun t ht ↦ by simp [Kset_psi, hB', h3 t ht]⟩
  | .psi (.dag k T) f a, hc, hm, .link h' => by
    have hT0 : T ≠ .zero := by
      rintro rfl
      cases h'.eq_zero
    have hσ := hc.psi_sub
    by_cases hB : B (.psi (.dag k T) f a) = true
    · exact Or.inl ((reach_belowF H hc hm rfl hB (.link h')))
    · have hB' : B (.psi (.dag k T) f a) = false := by simpa using hB
      have hBS : B (.dag k T) = false := by
        by_contra h''
        rw [H.sub k T f a hc hm (by simpa using h'')] at hB'
        cases hB'
      rcases Kset_reachF H hσ.2.2 (by simp only [size] at hm; omega) h' with
        ⟨g, z, h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨g, z, .link h1, h2, h3⟩
      · exact Or.inr ⟨h1, by simp [Kset_psi, hB', hBS, h2],
          fun t ht ↦ by simp [Kset_psi, hB', hBS, h3 t ht]⟩
  | .dag j T, hc, hm, .base h' => by
    by_cases hB : B (.dag j T) = true
    · exact Or.inl ((reach_belowF H hc hm rfl hB (.base h')))
    · have hB' : B (.dag j T) = false := by simpa using hB
      rcases Kset_reachF H hc.2.2 (by simp only [size] at hm; omega) h' with
        ⟨g, z, h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨g, z, .base h1, h2, h3⟩
      · exact Or.inr ⟨h1, by simp [hB', h2],
          fun t ht ↦ by simp [hB', h3 t ht]⟩

end Reach

end F4

end Term

end PiNColl
