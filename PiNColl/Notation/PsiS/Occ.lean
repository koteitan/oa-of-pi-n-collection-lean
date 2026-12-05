import PiNColl.Notation.PsiS.Key

/-!
# The fragment with ψ_S for †-terms S: occurrences and K_X

For a family of ψ-terms ψ_σ(·) with the same subscript σ, `Term.OccF Bσ σ x c` states that x
occurs in c through +, φ, the arguments of ψ_σ(·), all components of the atoms that are not
below σ (`Bσ` is "below σ"), and the links T of ψ_{T^{†k}}(a) and T^{†j} to their keys' initial
segments. It does not pass through the arguments of the other ψ-terms below σ.

`Term.OccNB B x c` states that x occurs in c through +, φ and all components of atoms that are
not below X (`B` is "below X"): the occurrences that K_X(c) looks at.
-/

namespace PiNColl

namespace Term

/-- x occurs in c through +, φ, the arguments of ψ_σ(·), all components of the atoms that are
not below σ, and the links of ψ_{T^{†k}}(a) and T^{†j} to T. -/
inductive OccF (Bσ : Term → Bool) (σ x : Term) : Term → Prop
  | refl : OccF Bσ σ x x
  | addL {a b : Term} : OccF Bσ σ x a → OccF Bσ σ x (.add a b)
  | addR {a b : Term} : OccF Bσ σ x b → OccF Bσ σ x (.add a b)
  | phiL {a b : Term} : OccF Bσ σ x a → OccF Bσ σ x (.phi a b)
  | phiR {a b : Term} : OccF Bσ σ x b → OccF Bσ σ x (.phi a b)
  | sib {f : FTerm} {a : Term} : OccF Bσ σ x a → OccF Bσ σ x (.psi σ f a)
  | hsub {τ : Term} {f : FTerm} {a : Term} : Bσ (.psi τ f a) = false → OccF Bσ σ x τ →
      OccF Bσ σ x (.psi τ f a)
  | harg {τ : Term} {f : FTerm} {a : Term} : Bσ (.psi τ f a) = false → OccF Bσ σ x a →
      OccF Bσ σ x (.psi τ f a)
  | link {k : ℕ} {T : Term} {f : FTerm} {a : Term} : OccF Bσ σ x T →
      OccF Bσ σ x (.psi (.dag k T) f a)
  | base {j : ℕ} {T : Term} : OccF Bσ σ x T → OccF Bσ σ x (.dag j T)

/-- x occurs in c through +, φ and all components of the atoms that are not below X. -/
inductive OccNB (B : Term → Bool) (x : Term) : Term → Prop
  | refl : OccNB B x x
  | addL {a b : Term} : OccNB B x a → OccNB B x (.add a b)
  | addR {a b : Term} : OccNB B x b → OccNB B x (.add a b)
  | phiL {a b : Term} : OccNB B x a → OccNB B x (.phi a b)
  | phiR {a b : Term} : OccNB B x b → OccNB B x (.phi a b)
  | sub {τ : Term} {f : FTerm} {a : Term} : B (.psi τ f a) = false → OccNB B x τ →
      OccNB B x (.psi τ f a)
  | arg {τ : Term} {f : FTerm} {a : Term} : B (.psi τ f a) = false → OccNB B x a →
      OccNB B x (.psi τ f a)
  | base {j : ℕ} {T : Term} : B (.dag j T) = false → OccNB B x T → OccNB B x (.dag j T)

section Occ

variable {N : ℕ} {Bσ B : Term → Bool} {σ : Term}

theorem OccF.size_le {x c : Term} (h : OccF Bσ σ x c) : x.size ≤ c.size := by
  induction h <;> (try simp only [size]) <;> omega

theorem OccNB.size_le {x c : Term} (h : OccNB B x c) : x.size ≤ c.size := by
  induction h <;> (try simp only [size]) <;> omega

theorem OccF.trans {x y z : Term} (h1 : OccF Bσ σ x y) (h2 : OccF Bσ σ y z) :
    OccF Bσ σ x z := by
  induction h2 with
  | refl => exact h1
  | addL _ ih => exact .addL ih
  | addR _ ih => exact .addR ih
  | phiL _ ih => exact .phiL ih
  | phiR _ ih => exact .phiR ih
  | sib _ ih => exact .sib ih
  | hsub h _ ih => exact .hsub h ih
  | harg h _ ih => exact .harg h ih
  | link _ ih => exact .link ih
  | base _ ih => exact .base ih

theorem OccNB.trans {x y z : Term} (h1 : OccNB B x y) (h2 : OccNB B y z) : OccNB B x z := by
  induction h2 with
  | refl => exact h1
  | addL _ ih => exact .addL ih
  | addR _ ih => exact .addR ih
  | phiL _ ih => exact .phiL ih
  | phiR _ ih => exact .phiR ih
  | sub h _ ih => exact .sub h ih
  | arg h _ ih => exact .arg h ih
  | base h _ ih => exact .base h ih

/-- The occurrences through atoms not below σ are occurrences of `OccF`. -/
theorem OccNB.toF {x c : Term} (h : OccNB Bσ x c) : OccF Bσ σ x c := by
  induction h with
  | refl => exact .refl
  | addL _ ih => exact .addL ih
  | addR _ ih => exact .addR ih
  | phiL _ ih => exact .phiL ih
  | phiR _ ih => exact .phiR ih
  | sub h _ ih => exact .hsub h ih
  | arg h _ ih => exact .harg h ih
  | base _ _ ih => exact .base ih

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

theorem Kset_psi_nil (τ a : Term) :
    Kset B (.psi τ .nil a) = if B (.psi τ .nil a) then [] else a :: (Kset B τ ++ Kset B a) := by
  by_cases h : B (.psi τ .nil a) = true <;> simp_all [Kset, KsetF]

theorem Kset_dag' (j : ℕ) (a : Term) :
    Kset B (.dag j a) = if B (.dag j a) then [] else Kset B a := by
  by_cases h : B (.dag j a) = true <;> simp_all [Kset]

/-- t ∈ K_X(c) is the argument of a ψ-term ψ_τ(t) not below X that occurs in c through atoms not
below X. -/
theorem occ_of_mem_KsetS {t : Term} : ∀ {c : Term}, FragS N c → t ∈ Kset B c →
    ∃ τ, OccNB B (.psi τ .nil t) c ∧ B (.psi τ .nil t) = false
  | .zero, _, h => by simp [Kset] at h
  | .Omega, _, h => by simp [Kset] at h
  | .IN, _, h => by simp [Kset] at h
  | .add a b, hc, h => by
    simp only [Kset, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨τ, h1, h2⟩ := occ_of_mem_KsetS hc.2.1 h; exact ⟨τ, .addL h1, h2⟩
    · obtain ⟨τ, h1, h2⟩ := occ_of_mem_KsetS hc.2.2 h; exact ⟨τ, .addR h1, h2⟩
  | .phi a b, hc, h => by
    simp only [Kset, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨τ, h1, h2⟩ := occ_of_mem_KsetS hc.2.1 h; exact ⟨τ, .phiL h1, h2⟩
    · obtain ⟨τ, h1, h2⟩ := occ_of_mem_KsetS hc.2.2 h; exact ⟨τ, .phiR h1, h2⟩
  | .psi σ f a, hc, h => by
    obtain ⟨rfl, ha, -⟩ := hc.psi_cases
    rw [Kset_psi_nil] at h
    by_cases hB : B (.psi σ .nil a) = true
    · simp [hB] at h
    · have hB' : B (.psi σ .nil a) = false := by simpa using hB
      simp only [hB', Bool.false_eq_true, if_false, List.mem_cons, List.mem_append] at h
      rcases h with rfl | h | h
      · exact ⟨σ, .refl, hB'⟩
      · obtain ⟨τ, h1, h2⟩ := occ_of_mem_KsetS hc.psi_sub h
        exact ⟨τ, .sub hB' h1, h2⟩
      · obtain ⟨τ, h1, h2⟩ := occ_of_mem_KsetS ha h
        exact ⟨τ, .arg hB' h1, h2⟩
  | .dag j a, hc, h => by
    rw [Kset_dag'] at h
    by_cases hB : B (.dag j a) = true
    · simp [hB] at h
    · have hB' : B (.dag j a) = false := by simpa using hB
      simp only [hB', Bool.false_eq_true, if_false] at h
      obtain ⟨τ, h1, h2⟩ := occ_of_mem_KsetS hc.2.2 h
      exact ⟨τ, .base hB' h1, h2⟩

/-- An element t of K_X(c) is a term of the fragment, shorter than c by at least 2. -/
theorem frag_of_mem_KsetS {c t : Term} (hc : FragS N c) (ht : t ∈ Kset B c) :
    FragS N t ∧ t.size + 2 ≤ c.size := by
  obtain ⟨τ, h1, -⟩ := occ_of_mem_KsetS B hc ht
  have h2 := h1.size_le
  have := size_pos τ
  simp only [size, FTerm.size] at h2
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
    obtain ⟨rfl, ha, -⟩ := hc.psi_cases
    rw [Kset_psi_nil] at ht ⊢
    by_cases hB' : B' (.psi σ .nil a) = true
    · simp [hB'] at ht
    · have hBa : B (.psi σ .nil a) = false := by
        by_contra h
        exact hB' (hB _ .refl rfl (by simpa using h))
      simp only [hB', Bool.false_eq_true, if_false, List.mem_cons, List.mem_append] at ht
      simp only [hBa, Bool.false_eq_true, if_false, List.mem_cons, List.mem_append]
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


/-! ### Reaching a ψ-term ψ_σ(y) by K_X -/

section Reach

variable {N : ℕ} (B Bσ : Term → Bool) {σ : Term}

theorem OccF.eq_zero {x : Term} (h : OccF Bσ σ x .zero) : x = .zero := by
  cases h
  rfl

theorem B2S.isAtom_of_ne {T : Term} (h : B2S N T) (h0 : T ≠ .zero) : T.isAtom = true :=
  (h.resolve_left h0).1.1

/-- The hypotheses on "below X" for X = ψ_σ(·) that `Term.Kset_reachF` needs, for the atoms of
length at most m: the atoms not below σ are not below X, and the link T of ψ_{T^{†k}}(a) and of
T^{†j} is below X if they are. -/
structure ReachHyp (N m : ℕ) (B Bσ : Term → Bool) : Prop where
  high : ∀ v, FragS N v → v.isAtom = true → v.size ≤ m → Bσ v = false → B v = false
  link : ∀ k T a, FragS N (.psi (.dag k T) .nil a) → (Term.psi (.dag k T) .nil a).size ≤ m →
    B (.psi (.dag k T) .nil a) = true → T ≠ .zero → B T = true
  base : ∀ j T, FragS N (.dag j T) → (Term.dag j T).size ≤ m → B (.dag j T) = true →
    T ≠ .zero → B T = true
  sub : ∀ k T a, FragS N (.psi (.dag k T) .nil a) → (Term.psi (.dag k T) .nil a).size ≤ m →
    B (.dag k T) = true → B (.psi (.dag k T) .nil a) = true

variable {B Bσ} {m : ℕ}

/-- A ψ-term ψ_σ(y) that occurs in an atom c below X lies in (or is) a ψ-term ψ_σ(z) below X
on the way. -/
theorem reach_belowF (H : ReachHyp N m B Bσ) {y : Term} : ∀ {c : Term}, FragS N c →
    c.size ≤ m → c.isAtom = true → B c = true → OccF Bσ σ (.psi σ .nil y) c →
    ∃ z, OccF Bσ σ (.psi σ .nil z) c ∧ B (.psi σ .nil z) = true ∧
      (z = y ∨ OccF Bσ σ (.psi σ .nil y) z)
  | _, _, _, _, hB, .refl => ⟨y, .refl, hB, Or.inl rfl⟩
  | _, hc, _, _, hB, .sib h => by
    obtain ⟨rfl, -, -⟩ := hc.psi_cases
    exact ⟨_, .refl, hB, Or.inr h⟩
  | _, hc, hm, ha, hB, .hsub hh _ => by
    rw [H.high _ hc ha hm hh] at hB
    cases hB
  | _, hc, hm, ha, hB, .harg hh _ => by
    rw [H.high _ hc ha hm hh] at hB
    cases hB
  | .psi (.dag k T) f a, hc, hm, _, hB, .link h => by
    obtain ⟨rfl, -, -⟩ := hc.psi_cases
    have hT0 : T ≠ .zero := by
      rintro rfl
      cases h.eq_zero
    have hTf := hc.psi_sub.dag_base
    obtain ⟨z, h1, h2, h3⟩ := reach_belowF H hTf.frag
      (by simp only [size, FTerm.size] at hm; omega) (hTf.isAtom_of_ne hT0)
      (H.link k T a hc hm hB hT0) h
    exact ⟨z, .link h1, h2, h3⟩
  | .dag j T, hc, hm, _, hB, .base h => by
    have hT0 : T ≠ .zero := by
      rintro rfl
      cases h.eq_zero
    have hTf := hc.dag_base
    obtain ⟨z, h1, h2, h3⟩ := reach_belowF H hTf.frag (by simp only [size] at hm; omega)
      (hTf.isAtom_of_ne hT0) (H.base j T hc hm hB hT0) h
    exact ⟨z, .base h1, h2, h3⟩

/-- A ψ-term ψ_σ(y) ⊑_F c lies in (or is) a ψ-term ψ_σ(z) ⊑_F c below X, or is reached by
K_X(c): y ∈ K_X(c) and K_X(y) ⊆ K_X(c). -/
theorem Kset_reachF (H : ReachHyp N m B Bσ) {y : Term} : ∀ {c : Term}, FragS N c →
    c.size ≤ m → OccF Bσ σ (.psi σ .nil y) c →
    (∃ z, OccF Bσ σ (.psi σ .nil z) c ∧ B (.psi σ .nil z) = true ∧
        (z = y ∨ OccF Bσ σ (.psi σ .nil y) z)) ∨
      (B (.psi σ .nil y) = false ∧ y ∈ Kset B c ∧ ∀ t ∈ Kset B y, t ∈ Kset B c)
  | _, _, _, .refl => by
    by_cases hB : B (.psi σ .nil y) = true
    · exact Or.inl ⟨y, .refl, hB, Or.inl rfl⟩
    · have hB' : B (.psi σ .nil y) = false := by simpa using hB
      exact Or.inr ⟨hB', by simp [Kset_psi_nil, hB'],
        fun t ht ↦ by simp [Kset_psi_nil, hB', ht]⟩
  | .add a b, hc, hm, .addL h => by
    rcases Kset_reachF H hc.2.1 (by simp only [size] at hm; omega) h with
      ⟨z, h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨z, .addL h1, h2, h3⟩
    · exact Or.inr ⟨h1, by simp [Kset, h2], fun t ht ↦ by simp [Kset, h3 t ht]⟩
  | .add a b, hc, hm, .addR h => by
    rcases Kset_reachF H hc.2.2 (by simp only [size] at hm; omega) h with
      ⟨z, h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨z, .addR h1, h2, h3⟩
    · exact Or.inr ⟨h1, by simp [Kset, h2], fun t ht ↦ by simp [Kset, h3 t ht]⟩
  | .phi a b, hc, hm, .phiL h => by
    rcases Kset_reachF H hc.2.1 (by simp only [size] at hm; omega) h with
      ⟨z, h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨z, .phiL h1, h2, h3⟩
    · exact Or.inr ⟨h1, by simp [Kset, h2], fun t ht ↦ by simp [Kset, h3 t ht]⟩
  | .phi a b, hc, hm, .phiR h => by
    rcases Kset_reachF H hc.2.2 (by simp only [size] at hm; omega) h with
      ⟨z, h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨z, .phiR h1, h2, h3⟩
    · exact Or.inr ⟨h1, by simp [Kset, h2], fun t ht ↦ by simp [Kset, h3 t ht]⟩
  | .psi _ f a, hc, hm, .sib h => by
    obtain ⟨rfl, ha, -⟩ := hc.psi_cases
    by_cases hB : B (.psi σ .nil a) = true
    · exact Or.inl ⟨a, .refl, hB, Or.inr h⟩
    · have hB' : B (.psi σ .nil a) = false := by simpa using hB
      rcases Kset_reachF H ha (by simp only [size, FTerm.size] at hm; omega) h with
        ⟨z, h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨z, .sib h1, h2, h3⟩
      · exact Or.inr ⟨h1, by simp [Kset_psi_nil, hB', h2],
          fun t ht ↦ by simp [Kset_psi_nil, hB', h3 t ht]⟩
  | .psi τ f a, hc, hm, .hsub hh h => by
    obtain ⟨rfl, -, -⟩ := hc.psi_cases
    have hB' := H.high _ hc rfl hm hh
    rcases Kset_reachF H hc.psi_sub (by simp only [size, FTerm.size] at hm; omega) h with
      ⟨z, h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨z, .hsub hh h1, h2, h3⟩
    · exact Or.inr ⟨h1, by simp [Kset_psi_nil, hB', h2],
        fun t ht ↦ by simp [Kset_psi_nil, hB', h3 t ht]⟩
  | .psi τ f a, hc, hm, .harg hh h => by
    obtain ⟨rfl, ha, -⟩ := hc.psi_cases
    have hB' := H.high _ hc rfl hm hh
    rcases Kset_reachF H ha (by simp only [size, FTerm.size] at hm; omega) h with
      ⟨z, h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact Or.inl ⟨z, .harg hh h1, h2, h3⟩
    · exact Or.inr ⟨h1, by simp [Kset_psi_nil, hB', h2],
        fun t ht ↦ by simp [Kset_psi_nil, hB', h3 t ht]⟩
  | .psi (.dag k T) f a, hc, hm, .link h => by
    obtain ⟨rfl, -, -⟩ := hc.psi_cases
    have hT0 : T ≠ .zero := by
      rintro rfl
      cases h.eq_zero
    have hσ := hc.psi_sub
    by_cases hB : B (.psi (.dag k T) .nil a) = true
    · exact Or.inl ((reach_belowF H hc hm rfl hB (.link h)))
    · have hB' : B (.psi (.dag k T) .nil a) = false := by simpa using hB
      have hBS : B (.dag k T) = false := by
        by_contra h'
        rw [H.sub k T a hc hm (by simpa using h')] at hB'
        cases hB'
      rcases Kset_reachF H hσ.2.2 (by simp only [size, FTerm.size] at hm; omega) h with
        ⟨z, h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨z, .link h1, h2, h3⟩
      · exact Or.inr ⟨h1, by simp [Kset_psi_nil, hB', hBS, h2],
          fun t ht ↦ by simp [Kset_psi_nil, hB', hBS, h3 t ht]⟩
  | .dag j T, hc, hm, .base h => by
    by_cases hB : B (.dag j T) = true
    · exact Or.inl ((reach_belowF H hc hm rfl hB (.base h)))
    · have hB' : B (.dag j T) = false := by simpa using hB
      rcases Kset_reachF H hc.2.2 (by simp only [size] at hm; omega) h with
        ⟨z, h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨z, .base h1, h2, h3⟩
      · exact Or.inr ⟨h1, by simp [hB', h2],
          fun t ht ↦ by simp [hB', h3 t ht]⟩

end Reach

end Term

end PiNColl
