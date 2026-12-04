import PiNColl.Notation.OrderUnfold

/-!
# Towards Lemma 3.37: the order is linear

Lemma 3.37 states that `<` is a computable linear order on OT(I_N). The paper gives no proof:
it reads the order off the large cardinal interpretation of §3.1–3.3. This file proves the
first facts syntactically, from `Term.ltAtom_eq`.

* `Term.cmpA_self`: `cmpA ac x x = .eq` when `ac` is reflexive on the atoms of x.
* `Term.ltAtom_irrefl`, `Term.ltAtom_IN`, `Term.IN_ltAtom`: < is irreflexive on atoms, and
  I_N is the largest atom.
* `Term.ltAtom_psi_sub`: ψ_κ^f(a) < κ (the remark after Definition 3.33).
-/

namespace PiNColl

namespace Term

/-- `cmpA ac` is reflexive on the terms over atoms where `ac` is reflexive. -/
theorem cmpA_self (ac : Term → Term → Ordering) :
    ∀ x : Term, (∀ A ∈ x.atoms, ac A A = .eq) → cmpA ac x x = .eq
  | .zero, _ => by simp
  | .add a b, h => by
    rw [cmpA_add_add, cmpA_self ac a (fun A hA ↦ h A (by simp [atoms, hA])),
      cmpA_self ac b (fun A hA ↦ h A (by simp [atoms, hA]))]
    rfl
  | .phi a b, h => by
    rw [cmpA_phi_phi, cmpA_self ac a (fun A hA ↦ h A (by simp [atoms, hA])), Ordering.select3_eq,
      cmpA_self ac b (fun A hA ↦ h A (by simp [atoms, hA]))]
  | .Omega, h => by rw [cmpA_atom_atom (by rfl) (by rfl)]; exact h _ (by simp [atoms])
  | .IN, h => by rw [cmpA_atom_atom (by rfl) (by rfl)]; exact h _ (by simp [atoms])
  | .psi σ f a, h => by rw [cmpA_atom_atom (by rfl) (by rfl)]; exact h _ (by simp [atoms])
  | .dag i a, h => by rw [cmpA_atom_atom (by rfl) (by rfl)]; exact h _ (by simp [atoms])
  | .ibr τ, h => by rw [cmpA_atom_atom (by rfl) (by rfl)]; exact h _ (by simp [atoms])
  | .coll a ρ S, h => by rw [cmpA_atom_atom (by rfl) (by rfl)]; exact h _ (by simp [atoms])

@[simp] theorem atomCmp_self (N : ℕ) (x : Term) : atomCmp N x x = .eq := by
  simp [atomCmp, atomCmpOf]

@[simp] theorem cmpOT_self (N : ℕ) (x : Term) : cmpOT N x x = .eq :=
  cmpA_self _ x (fun A _ ↦ atomCmp_self N A)

theorem leW_self (N : ℕ) (x : Term) : leW (atomCmp N) x x = true := by
  simp [leW, cmpA_self _ x (fun A _ ↦ atomCmp_self N A)]

/-- < is irreflexive on atoms. -/
@[simp] theorem ltAtom_irrefl (N : ℕ) (x : Term) : ltAtom N x x = false := by
  simp [ltAtom_eq]

/-- Every atom other than I_N is below I_N. -/
theorem ltAtom_IN (N : ℕ) {β : Term} (h : β ≠ .IN) : ltAtom N β .IN = true := by
  simp [ltAtom_eq, h]

/-- No atom is above I_N. -/
@[simp] theorem IN_ltAtom (N : ℕ) (α : Term) : ltAtom N .IN α = false := by
  rw [ltAtom_eq]
  by_cases h : α = .IN <;> simp [h]

theorem psi_ne_sub (κ : Term) (f : FTerm) (a : Term) : Term.psi κ f a ≠ κ := by
  intro h
  have := congrArg Term.size h
  simp only [size] at this
  omega

/-- ψ_κ^f(a) < κ: Definition 3.35(5a) with π = κ. -/
theorem ltAtom_psi_sub (N : ℕ) (κ : Term) (f : FTerm) (a : Term) :
    ltAtom N (.psi κ f a) κ = true := by
  rw [ltAtom_eq]
  have h1 : (Term.psi κ f a == κ) = false := by simpa using psi_ne_sub κ f a
  by_cases hκ : κ = .IN
  · simp [hκ]
  · simp [h1, hκ, ltCases, case5a, leW_self]

end Term

end PiNColl
