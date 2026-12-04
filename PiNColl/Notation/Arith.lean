import PiNColl.Notation.Term
import Mathlib.SetTheory.Ordinal.Principal

/-!
# Comparison of terms in normal form

`Term.cmpA ac α β` compares two terms in normal form, given a comparison `ac` of atoms. It is the
usual comparison of Veblen normal forms, with the atoms as extra strongly critical numbers:

* α_m + ⋯ + α_0 against β_n + ⋯ + β_0 lexicographically;
* a sum α_1 + α_2 against an additive principal β: α_1 + α_2 < β iff α_1 < β;
* φ_{a_1}(a_2) against φ_{b_1}(b_2):
  if a_1 < b_1, then φ_{a_1}(a_2) < φ_{b_1}(b_2) iff a_2 < φ_{b_1}(b_2);
  if a_1 = b_1, compare a_2 with b_2;
  if a_1 > b_1, then φ_{a_1}(a_2) < φ_{b_1}(b_2) iff φ_{a_1}(a_2) < b_2;
* an atom A against φ_{b_1}(b_2): A < φ_{b_1}(b_2) iff A ≤ b_1 or A ≤ b_2;
* two atoms by `ac`.

`Term.cmpA_eq_compare` is the correctness theorem: if every atom is interpreted by a strongly
critical number and `ac` agrees with the interpretation on the atoms of α and β, then
`cmpA ac α β = compare (α.eval ι) (β.eval ι)` for α, β in normal form.
-/

namespace PiNColl

open Ordinal

universe u

/-- Selects one of three results by an `Ordering`. -/
def Ordering.select3 {X : Type*} (o : Ordering) (x y z : X) : X :=
  match o with
  | .lt => x
  | .eq => y
  | .gt => z

@[simp] theorem Ordering.select3_lt {X : Type*} (x y z : X) : Ordering.select3 .lt x y z = x := rfl
@[simp] theorem Ordering.select3_eq {X : Type*} (x y z : X) : Ordering.select3 .eq x y z = y := rfl
@[simp] theorem Ordering.select3_gt {X : Type*} (x y z : X) : Ordering.select3 .gt x y z = z := rfl

namespace Term

/-- Comparison of terms in normal form, given a comparison of atoms. -/
def cmpA (ac : Term → Term → Ordering) (α β : Term) : Ordering :=
  match α, β with
  | .zero, .zero => .eq
  | .zero, _ => .lt
  | _, .zero => .gt
  | .add a1 a2, .add b1 b2 => (cmpA ac a1 b1).then (cmpA ac a2 b2)
  | .add a1 _, β => if cmpA ac a1 β = .lt then .lt else .gt
  | α, .add b1 _ => if cmpA ac α b1 = .gt then .gt else .lt
  | .phi a1 a2, .phi b1 b2 =>
      Ordering.select3 (cmpA ac a1 b1)
        (if cmpA ac a2 (.phi b1 b2) = .lt then .lt else .gt)
        (cmpA ac a2 b2)
        (if cmpA ac (.phi a1 a2) b2 = .lt then .lt else .gt)
  | .phi a1 a2, β => if cmpA ac a1 β = .lt ∧ cmpA ac a2 β = .lt then .lt else .gt
  | α, .phi b1 b2 => if cmpA ac α b1 = .gt ∧ cmpA ac α b2 = .gt then .gt else .lt
  | α, β => ac α β
termination_by α.size + β.size
decreasing_by all_goals simp only [size]; omega

section Equations

variable {ac : Term → Term → Ordering}

theorem ne_zero_of_isPrincipal {α : Term} (h : α.isPrincipal) : α ≠ .zero := by
  rintro rfl
  simp [isPrincipal] at h

theorem not_add_of_isPrincipal {α : Term} (h : α.isPrincipal) (a b : Term) : α ≠ .add a b := by
  rintro rfl
  simp [isPrincipal] at h

@[simp] theorem cmpA_zero_zero : cmpA ac .zero .zero = .eq := by
  simp [cmpA]

theorem cmpA_zero_left {β : Term} (h : β ≠ .zero) : cmpA ac .zero β = .lt := by
  cases β <;> simp_all [cmpA]

theorem cmpA_zero_right {α : Term} (h : α ≠ .zero) : cmpA ac α .zero = .gt := by
  cases α <;> simp_all [cmpA]

theorem cmpA_add_add (a1 a2 b1 b2 : Term) :
    cmpA ac (.add a1 a2) (.add b1 b2) = (cmpA ac a1 b1).then (cmpA ac a2 b2) := by
  simp [cmpA]

theorem cmpA_add_prin (a1 a2 : Term) {β : Term} (h : β.isPrincipal) :
    cmpA ac (.add a1 a2) β = if cmpA ac a1 β = .lt then .lt else .gt := by
  cases β <;> simp_all [cmpA, isPrincipal]

theorem cmpA_prin_add {α : Term} (h : α.isPrincipal) (b1 b2 : Term) :
    cmpA ac α (.add b1 b2) = if cmpA ac α b1 = .gt then .gt else .lt := by
  cases α <;> simp_all [cmpA, isPrincipal]

theorem cmpA_phi_phi (a1 a2 b1 b2 : Term) :
    cmpA ac (.phi a1 a2) (.phi b1 b2) =
      Ordering.select3 (cmpA ac a1 b1)
        (if cmpA ac a2 (.phi b1 b2) = .lt then .lt else .gt)
        (cmpA ac a2 b2)
        (if cmpA ac (.phi a1 a2) b2 = .lt then .lt else .gt) := by
  rw [cmpA]

theorem cmpA_phi_atom (a1 a2 : Term) {β : Term} (h : β.isAtom) :
    cmpA ac (.phi a1 a2) β = if cmpA ac a1 β = .lt ∧ cmpA ac a2 β = .lt then .lt else .gt := by
  cases β <;> simp_all [cmpA, isAtom]

theorem cmpA_atom_phi {α : Term} (h : α.isAtom) (b1 b2 : Term) :
    cmpA ac α (.phi b1 b2) = if cmpA ac α b1 = .gt ∧ cmpA ac α b2 = .gt then .gt else .lt := by
  cases α <;> simp_all [cmpA, isAtom]

theorem cmpA_atom_atom {α β : Term} (hα : α.isAtom) (hβ : β.isAtom) :
    cmpA ac α β = ac α β := by
  cases α <;> cases β <;> simp_all [cmpA, isAtom]

end Equations

section OrdinalFacts

variable {a b c A1 A2 B1 B2 : Ordinal.{u}}

theorem compare_add_left (a b c : Ordinal.{u}) : compare (a + b) (a + c) = compare b c := by
  rcases lt_trichotomy b c with h | rfl | h
  · rw [compare_lt_iff_lt.2 h, compare_lt_iff_lt.2 ((add_lt_add_iff_left a).2 h)]
  · simp
  · rw [compare_gt_iff_gt.2 h, compare_gt_iff_gt.2 ((add_lt_add_iff_left a).2 h)]

/-- Sums with additive principal first summands compare lexicographically. -/
theorem compare_add_add (hA1 : IsPrincipal (· + ·) A1) (hB1 : IsPrincipal (· + ·) B1)
    (hA2 : ∀ p, IsPrincipal (· + ·) p → A1 < p → A2 < p)
    (hB2 : ∀ p, IsPrincipal (· + ·) p → B1 < p → B2 < p) :
    compare (A1 + A2) (B1 + B2) = (compare A1 B1).then (compare A2 B2) := by
  rcases lt_trichotomy A1 B1 with h | rfl | h
  · rw [compare_lt_iff_lt.2 h, Ordering.lt_then]
    exact compare_lt_iff_lt.2 (lt_of_lt_of_le (hB1 h (hA2 B1 hB1 h)) le_self_add)
  · rw [compare_eq_iff_eq.2 rfl, Ordering.eq_then, compare_add_left]
  · rw [compare_gt_iff_gt.2 h, Ordering.gt_then]
    exact compare_gt_iff_gt.2 (lt_of_lt_of_le (hA1 h (hB2 A1 hA1 h)) le_self_add)

/-- A sum α_1 + α_2 against an additive principal β. -/
theorem compare_add_prin (hB : IsPrincipal (· + ·) B1) (hA2pos : 0 < A2)
    (hA2 : ∀ p, IsPrincipal (· + ·) p → A1 < p → A2 < p) :
    compare (A1 + A2) B1 = if compare A1 B1 = .lt then .lt else .gt := by
  by_cases h : A1 < B1
  · rw [if_pos (compare_lt_iff_lt.2 h)]
    exact compare_lt_iff_lt.2 (hB h (hA2 B1 hB h))
  · rw [if_neg (fun h' ↦ h (compare_lt_iff_lt.1 h'))]
    exact compare_gt_iff_gt.2 (lt_of_le_of_lt (not_lt.1 h) (lt_add_of_pos_right A1 hA2pos))

/-- An additive principal α against a sum β_1 + β_2. -/
theorem compare_prin_add (hA : IsPrincipal (· + ·) A1) (hB2pos : 0 < B2)
    (hB2 : ∀ p, IsPrincipal (· + ·) p → B1 < p → B2 < p) :
    compare A1 (B1 + B2) = if compare A1 B1 = .gt then .gt else .lt := by
  by_cases h : B1 < A1
  · rw [if_pos (compare_gt_iff_gt.2 h)]
    exact compare_gt_iff_gt.2 (hA h (hB2 A1 hA h))
  · rw [if_neg (fun h' ↦ h (compare_gt_iff_gt.1 h'))]
    exact compare_lt_iff_lt.2 (lt_of_le_of_lt (not_lt.1 h) (lt_add_of_pos_right B1 hB2pos))

/-- Two φ-terms in normal form. -/
theorem compare_veblen_veblen (_hA1 : A1 < veblen A1 A2) (hA2 : A2 < veblen A1 A2)
    (hB1 : B1 < veblen B1 B2) (hB2 : B2 < veblen B1 B2) :
    compare (veblen A1 A2) (veblen B1 B2) =
      Ordering.select3 (compare A1 B1)
        (if compare A2 (veblen B1 B2) = .lt then .lt else .gt)
        (compare A2 B2)
        (if compare (veblen A1 A2) B2 = .lt then .lt else .gt) := by
  rcases lt_trichotomy A1 B1 with h | rfl | h
  · rw [compare_lt_iff_lt.2 h, Ordering.select3_lt]
    by_cases h2 : A2 < veblen B1 B2
    · rw [if_pos (compare_lt_iff_lt.2 h2)]
      exact compare_lt_iff_lt.2 (veblen_lt_veblen_iff.2 (Or.inr (Or.inl ⟨h, h2⟩)))
    · rw [if_neg (fun h' ↦ h2 (compare_lt_iff_lt.1 h'))]
      have hne : A2 ≠ veblen B1 B2 := by
        intro he
        have hfix : veblen A1 A2 = A2 := by rw [he]; exact veblen_veblen_of_lt h B2
        exact (lt_irrefl _ (hfix ▸ hA2))
      have hgt : veblen B1 B2 < A2 := lt_of_le_of_ne (not_lt.1 h2) hne.symm
      exact compare_gt_iff_gt.2
        (veblen_lt_veblen_iff.2 (Or.inr (Or.inr ⟨h, hgt⟩)))
  · rw [compare_eq_iff_eq.2 rfl, Ordering.select3_eq]
    rcases lt_trichotomy A2 B2 with h2 | rfl | h2
    · rw [compare_lt_iff_lt.2 h2, compare_lt_iff_lt.2 (veblen_lt_veblen_iff_right.2 h2)]
    · simp
    · rw [compare_gt_iff_gt.2 h2, compare_gt_iff_gt.2 (veblen_lt_veblen_iff_right.2 h2)]
  · rw [compare_gt_iff_gt.2 h, Ordering.select3_gt]
    by_cases h2 : veblen A1 A2 < B2
    · rw [if_pos (compare_lt_iff_lt.2 h2)]
      exact compare_lt_iff_lt.2 (veblen_lt_veblen_iff.2 (Or.inr (Or.inr ⟨h, h2⟩)))
    · rw [if_neg (fun h' ↦ h2 (compare_lt_iff_lt.1 h'))]
      have hne : veblen A1 A2 ≠ B2 := by
        intro he
        have hfix : veblen B1 B2 = B2 := by rw [← he]; exact veblen_veblen_of_lt h A2
        exact (lt_irrefl _ (hfix ▸ hB2))
      have hgt : B2 < veblen A1 A2 := lt_of_le_of_ne (not_lt.1 h2) hne.symm
      exact compare_gt_iff_gt.2
        (veblen_lt_veblen_iff.2 (Or.inr (Or.inl ⟨h, hgt⟩)))

/-- A φ-term in normal form against a strongly critical number. -/
theorem compare_veblen_sc (hB : IsStronglyCritical B1) (hA1 : A1 < veblen A1 A2)
    (hA2 : A2 < veblen A1 A2) :
    compare (veblen A1 A2) B1 =
      if compare A1 B1 = .lt ∧ compare A2 B1 = .lt then .lt else .gt := by
  by_cases h : A1 < B1 ∧ A2 < B1
  · rw [if_pos ⟨compare_lt_iff_lt.2 h.1, compare_lt_iff_lt.2 h.2⟩]
    exact compare_lt_iff_lt.2 (hB.veblen_lt h.1 h.2)
  · rw [if_neg (fun h' ↦ h ⟨compare_lt_iff_lt.1 h'.1, compare_lt_iff_lt.1 h'.2⟩)]
    apply compare_gt_iff_gt.2
    rcases not_and_or.1 h with h1 | h1
    · exact lt_of_le_of_lt (not_lt.1 h1) hA1
    · exact lt_of_le_of_lt (not_lt.1 h1) hA2

/-- A strongly critical number against a φ-term in normal form. -/
theorem compare_sc_veblen (hA : IsStronglyCritical A1) (hB1 : B1 < veblen B1 B2)
    (hB2 : B2 < veblen B1 B2) :
    compare A1 (veblen B1 B2) =
      if compare A1 B1 = .gt ∧ compare A1 B2 = .gt then .gt else .lt := by
  by_cases h : B1 < A1 ∧ B2 < A1
  · rw [if_pos ⟨compare_gt_iff_gt.2 h.1, compare_gt_iff_gt.2 h.2⟩]
    exact compare_gt_iff_gt.2 (hA.veblen_lt h.1 h.2)
  · rw [if_neg (fun h' ↦ h ⟨compare_gt_iff_gt.1 h'.1, compare_gt_iff_gt.1 h'.2⟩)]
    apply compare_lt_iff_lt.2
    rcases not_and_or.1 h with h1 | h1
    · exact lt_of_le_of_lt (not_lt.1 h1) hB1
    · exact lt_of_le_of_lt (not_lt.1 h1) hB2

end OrdinalFacts

section Semantics

variable {ι : Term → Ordinal.{u}} (hι : ∀ A : Term, A.isAtom → IsStronglyCritical (ι A))

include hι

theorem eval_pos {α : Term} (hα : α.NF ι) (h0 : α ≠ .zero) : 0 < α.eval ι := by
  rcases kind_cases α with rfl | ⟨a1, a2, rfl⟩ | ⟨a1, a2, rfl⟩ | hA
  · exact absurd rfl h0
  · simp only [NF] at hα
    have h1 := eval_pos hα.2.1 (ne_zero_of_isPrincipal hα.1)
    rw [eval_add]
    exact lt_of_lt_of_le h1 le_self_add
  · rw [eval_phi]
    exact veblen_pos
  · rw [eval_of_isAtom ι hA]
    exact (hι _ hA).pos
termination_by α.size
decreasing_by all_goals (subst_vars; simp only [size]; omega)

theorem isPrincipal_eval {α : Term} (hp : α.isPrincipal) : IsPrincipal (· + ·) (α.eval ι) := by
  rcases kind_cases α with rfl | ⟨a1, a2, rfl⟩ | ⟨a1, a2, rfl⟩ | hA
  · simp [isPrincipal] at hp
  · simp [isPrincipal] at hp
  · rw [eval_phi]
    obtain ⟨x, hx⟩ := veblen_mem_range_opow (eval ι a1) (eval ι a2)
    rw [← hx]
    exact isPrincipal_add_omega0_opow x
  · rw [eval_of_isAtom ι hA, ← (hι _ hA).omega0_opow]
    exact isPrincipal_add_omega0_opow _

omit hι in
theorem headVal_of_not_add {α : Term} (h : ∀ a b, α ≠ .add a b) : α.headVal ι = α.eval ι := by
  cases α <;> simp_all [headVal]

omit hι in
theorem eval_lt_of_headVal_lt {α : Term} (hα : α.NF ι) {p : Ordinal.{u}}
    (hp : IsPrincipal (· + ·) p) (h : α.headVal ι < p) : α.eval ι < p := by
  rcases kind_cases α with rfl | ⟨a1, a2, rfl⟩ | ⟨a1, a2, rfl⟩ | hA
  · simpa [headVal] using h
  · simp only [NF] at hα
    have h1 : eval ι a1 < p := by simpa [headVal] using h
    have h2 : eval ι a2 < p := eval_lt_of_headVal_lt hα.2.2.1 hp (lt_of_le_of_lt hα.2.2.2.2 h1)
    rw [eval_add]
    exact hp h1 h2
  · rwa [headVal_of_not_add (by simp)] at h
  · rwa [headVal_of_not_add (fun a b h' ↦ by simp [h', isAtom] at hA)] at h
termination_by α.size
decreasing_by all_goals (subst_vars; simp only [size]; omega)

omit hι in
/-- The summands after the first are below every additive principal number above the first. -/
theorem tail_lt {a1 a2 : Term} (hα : (Term.add a1 a2).NF ι) :
    ∀ p, IsPrincipal (· + ·) p → a1.eval ι < p → a2.eval ι < p := by
  intro p hp h
  simp only [NF] at hα
  exact eval_lt_of_headVal_lt hα.2.2.1 hp (lt_of_le_of_lt hα.2.2.2.2 h)

/-- Correctness of `cmpA`: it agrees with the comparison of values. -/
theorem cmpA_eq_compare_aux (ac : Term → Term → Ordering) :
    ∀ (n : ℕ) (α β : Term), α.size + β.size ≤ n → α.NF ι → β.NF ι →
      (∀ A ∈ α.atoms, ∀ B ∈ β.atoms, ac A B = compare (ι A) (ι B)) →
      cmpA ac α β = compare (α.eval ι) (β.eval ι) := by
  intro n
  induction n with
  | zero =>
    intro α β h
    have := α.size_pos
    omega
  | succ n ih =>
    intro α β hsize hα hβ hac
    rcases kind_cases α with rfl | ⟨a1, a2, rfl⟩ | ⟨a1, a2, rfl⟩ | hαA <;>
    rcases kind_cases β with rfl | ⟨b1, b2, rfl⟩ | ⟨b1, b2, rfl⟩ | hβA
    -- α = 0
    · simp
    · rw [cmpA_zero_left (by simp), eval_zero]
      exact (compare_lt_iff_lt.2 (eval_pos hι hβ (by simp))).symm
    · rw [cmpA_zero_left (by simp), eval_zero]
      exact (compare_lt_iff_lt.2 (eval_pos hι hβ (by simp))).symm
    · have hne : β ≠ .zero := fun h ↦ by simp [h, isAtom] at hβA
      rw [cmpA_zero_left hne, eval_zero]
      exact (compare_lt_iff_lt.2 (eval_pos hι hβ hne)).symm
    -- α = a1 + a2
    · rw [cmpA_zero_right (by simp), eval_zero]
      exact (compare_gt_iff_gt.2 (eval_pos hι hα (by simp))).symm
    · have hα' := hα
      have hβ' := hβ
      simp only [NF] at hα' hβ'
      simp only [size] at hsize
      rw [cmpA_add_add,
        ih a1 b1 (by omega) hα'.2.1 hβ'.2.1
          (fun A hA B hB ↦ hac A (by simp [atoms, hA]) B (by simp [atoms, hB])),
        ih a2 b2 (by omega) hα'.2.2.1 hβ'.2.2.1
          (fun A hA B hB ↦ hac A (by simp [atoms, hA]) B (by simp [atoms, hB])),
        eval_add, eval_add]
      exact (compare_add_add (isPrincipal_eval hι hα'.1) (isPrincipal_eval hι hβ'.1)
        (tail_lt hα) (tail_lt hβ)).symm
    · have hα' := hα
      simp only [NF] at hα'
      simp only [size] at hsize
      rw [cmpA_add_prin a1 a2 (by simp [isPrincipal]),
        ih a1 (.phi b1 b2) (by simp only [size]; omega) hα'.2.1 hβ
          (fun A hA B hB ↦ hac A (by simp [atoms, hA]) B hB),
        eval_add]
      exact (compare_add_prin (isPrincipal_eval hι (by simp [isPrincipal]))
        (eval_pos hι hα'.2.2.1 hα'.2.2.2.1) (tail_lt hα)).symm
    · have hα' := hα
      simp only [NF] at hα'
      simp only [size] at hsize
      rw [cmpA_add_prin a1 a2 (isPrincipal_of_isAtom hβA),
        ih a1 β (by omega) hα'.2.1 hβ
          (fun A hA B hB ↦ hac A (by simp [atoms, hA]) B hB),
        eval_add]
      exact (compare_add_prin (isPrincipal_eval hι (isPrincipal_of_isAtom hβA))
        (eval_pos hι hα'.2.2.1 hα'.2.2.2.1) (tail_lt hα)).symm
    -- α = φ a1 a2
    · rw [cmpA_zero_right (by simp), eval_zero]
      exact (compare_gt_iff_gt.2 (eval_pos hι hα (by simp))).symm
    · have hβ' := hβ
      simp only [NF] at hβ'
      simp only [size] at hsize
      rw [cmpA_prin_add (by simp [isPrincipal]) b1 b2,
        ih (.phi a1 a2) b1 (by simp only [size]; omega) hα hβ'.2.1
          (fun A hA B hB ↦ hac A hA B (by simp [atoms, hB])),
        eval_add]
      exact (compare_prin_add (isPrincipal_eval hι (by simp [isPrincipal]))
        (eval_pos hι hβ'.2.2.1 hβ'.2.2.2.1) (tail_lt hβ)).symm
    · have hα' := hα
      have hβ' := hβ
      simp only [NF] at hα' hβ'
      simp only [size] at hsize
      rw [cmpA_phi_phi,
        ih a1 b1 (by omega) hα'.1 hβ'.1
          (fun A hA B hB ↦ hac A (by simp [atoms, hA]) B (by simp [atoms, hB])),
        ih a2 (.phi b1 b2) (by simp only [size]; omega) hα'.2.1 hβ
          (fun A hA B hB ↦ hac A (by simp [atoms, hA]) B hB),
        ih a2 b2 (by omega) hα'.2.1 hβ'.2.1
          (fun A hA B hB ↦ hac A (by simp [atoms, hA]) B (by simp [atoms, hB])),
        ih (.phi a1 a2) b2 (by simp only [size]; omega) hα hβ'.2.1
          (fun A hA B hB ↦ hac A hA B (by simp [atoms, hB]))]
      simp only [eval_phi]
      exact (compare_veblen_veblen hα'.2.2.1 hα'.2.2.2 hβ'.2.2.1 hβ'.2.2.2).symm
    · have hα' := hα
      simp only [NF] at hα'
      simp only [size] at hsize
      rw [cmpA_phi_atom a1 a2 hβA,
        ih a1 β (by omega) hα'.1 hβ
          (fun A hA B hB ↦ hac A (by simp [atoms, hA]) B hB),
        ih a2 β (by omega) hα'.2.1 hβ
          (fun A hA B hB ↦ hac A (by simp [atoms, hA]) B hB),
        eval_phi, eval_of_isAtom ι hβA]
      exact (compare_veblen_sc (hι _ hβA) hα'.2.2.1 hα'.2.2.2).symm
    -- α an atom
    · have hne : α ≠ .zero := fun h ↦ by simp [h, isAtom] at hαA
      rw [cmpA_zero_right hne, eval_zero]
      exact (compare_gt_iff_gt.2 (eval_pos hι hα hne)).symm
    · have hβ' := hβ
      simp only [NF] at hβ'
      simp only [size] at hsize
      rw [cmpA_prin_add (isPrincipal_of_isAtom hαA) b1 b2,
        ih α b1 (by omega) hα hβ'.2.1
          (fun A hA B hB ↦ hac A hA B (by simp [atoms, hB])),
        eval_add]
      exact (compare_prin_add (isPrincipal_eval hι (isPrincipal_of_isAtom hαA))
        (eval_pos hι hβ'.2.2.1 hβ'.2.2.2.1) (tail_lt hβ)).symm
    · have hβ' := hβ
      simp only [NF] at hβ'
      simp only [size] at hsize
      rw [cmpA_atom_phi hαA b1 b2,
        ih α b1 (by omega) hα hβ'.1
          (fun A hA B hB ↦ hac A hA B (by simp [atoms, hB])),
        ih α b2 (by omega) hα hβ'.2.1
          (fun A hA B hB ↦ hac A hA B (by simp [atoms, hB])),
        eval_phi, eval_of_isAtom ι hαA]
      exact (compare_sc_veblen (hι _ hαA) hβ'.2.2.1 hβ'.2.2.2).symm
    · rw [cmpA_atom_atom hαA hβA, eval_of_isAtom ι hαA, eval_of_isAtom ι hβA]
      exact hac α (by simp [atoms_of_isAtom hαA]) β (by simp [atoms_of_isAtom hβA])

/-- Correctness of `cmpA`: if every atom is interpreted by a strongly critical number and `ac`
agrees with `ι` on the atoms of α and β, then `cmpA` compares the values of α and β. -/
theorem cmpA_eq_compare (ac : Term → Term → Ordering) {α β : Term} (hα : α.NF ι) (hβ : β.NF ι)
    (hac : ∀ A ∈ α.atoms, ∀ B ∈ β.atoms, ac A B = compare (ι A) (ι B)) :
    cmpA ac α β = compare (α.eval ι) (β.eval ι) :=
  cmpA_eq_compare_aux hι ac _ α β le_rfl hα hβ hac

end Semantics

end Term

end PiNColl
