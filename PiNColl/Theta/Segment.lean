import PiNColl.Theta.NormalForm
import Mathlib.SetTheory.Ordinal.Principal

/-!
# log_Λ, tl and segments of sums (Definition 3.2)

Facts that let the base-Λ notions of Definition 3.2 be computed summand by summand on terms
(`PiNColl.Notation.BaseOps`). Here P is a summand of the Cantor normal form, so
Λ^{log_Λ P} divides P, and P + R is the rest of the normal form after it:

* `log_eq_log_omega0_div`: log_Λ x = log_ω x / Λ for Λ strongly critical.
* `tl_add_of_dvd`: tl(P + M) = tl(M) when M ≠ 0 and Λ^{log_Λ(P+M)} divides P.
* `isSegment_add_iff`: the segments of P + R are 0, P (when R < tl(P)) and P + μ' for the
  segments μ' ≠ 0 of R.
* `isSegment_of_isPrincipal_iff`: the segments of an additive principal P are 0 and P.
-/

noncomputable section

namespace PiNColl

open Ordinal Order

universe u

variable {Λ : Ordinal.{u}}

theorem log_eq_log_omega0_div (hΛ : IsStronglyCritical Λ) (x : Ordinal.{u}) :
    log Λ x = log ω x / Λ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [log_zero_right]
  have hpow : ∀ q, Λ ^ q = ω ^ (Λ * q) := fun q ↦ by rw [opow_mul, hΛ.omega0_opow]
  rw [log_eq_iff hΛ.one_lt hx, hpow, hpow]
  constructor
  · exact (opow_le_opow_right omega0_pos (mul_div_le _ _)).trans (opow_log_le_self ω hx)
  · refine (lt_opow_succ_log_self one_lt_omega0 x).trans_le (opow_le_opow_right omega0_pos ?_)
    rw [mul_add_one]
    exact succ_le_of_lt (lt_mul_div_add _ hΛ.pos.ne')

/-- Λ^{log_Λ ω^x} divides ω^x. -/
theorem opow_log_dvd_omega0_opow (hΛ : IsStronglyCritical Λ) (x : Ordinal.{u}) :
    Λ ^ log Λ (ω ^ x) ∣ ω ^ x := by
  have hpow : Λ ^ log Λ (ω ^ x) = ω ^ (Λ * log Λ (ω ^ x)) := by
    rw [opow_mul, hΛ.omega0_opow]
  have hle : Λ * log Λ (ω ^ x) ≤ x := by
    have h := opow_log_le_self Λ (opow_pos x omega0_pos).ne'
    rw [hpow] at h
    exact (opow_le_opow_iff_right one_lt_omega0).1 h
  rw [hpow]
  exact opow_dvd_opow ω hle

theorem tl_of_dvd {P : Ordinal.{u}} (hdvd : Λ ^ log Λ P ∣ P) : tl Λ P = hd Λ P := by
  rw [tl, dif_pos (mod_eq_zero_of_dvd hdvd), hd]

theorem tl_zero : tl Λ 0 = 1 := by
  rw [tl, dif_pos (by simp), log_zero_right, opow_zero]

theorem tl_add_of_dvd (hΛ : 1 < Λ) {P M : Ordinal.{u}} (hM : M ≠ 0)
    (hdvd : Λ ^ log Λ (P + M) ∣ P) : tl Λ (P + M) = tl Λ M := by
  generalize hz : log Λ (P + M) = z at hdvd
  obtain ⟨k, rfl⟩ := hdvd
  have hle : log Λ M ≤ z := hz ▸ log_mono_right _ le_add_self
  rw [tl, hz, mul_add_mod_self]
  rcases hle.lt_or_eq with hlt | heq
  · rw [mod_eq_of_lt ((lt_opow_iff_log_lt hΛ hM).2 hlt), dif_neg hM]
  · conv_rhs => rw [tl, heq]

theorem log_add_eq (hΛ : 1 < Λ) {P M : Ordinal.{u}} (hP : P ≠ 0)
    (hlt : P + M < Λ ^ (log Λ P + 1)) : log Λ (P + M) = log Λ P := by
  have hne : P + M ≠ 0 := fun h ↦ hP (Ordinal.add_eq_zero_iff.1 h).1
  rw [log_eq_iff hΛ hne]
  exact ⟨(opow_log_le_self Λ hP).trans le_self_add, hlt⟩

theorem isSegment_of_isPrincipal_iff (hΛ : 1 < Λ) {P μ : Ordinal.{u}}
    (hP : IsPrincipal (· + ·) P) : IsSegment Λ μ P ↔ μ = 0 ∨ μ = P := by
  constructor
  · rintro ⟨r, hr, hc⟩
    rcases eq_or_ne μ 0 with h0 | h0
    · exact Or.inl h0
    rcases eq_or_ne r 0 with hr0 | hr0
    · right
      rw [hr, hr0, add_zero]
    exfalso
    have hcl : r < tl Λ μ := hc.resolve_left h0
    have hμP : μ < P := by
      rw [hr]
      exact lt_add_of_pos_right μ (pos_iff_ne_zero.2 hr0)
    have hrP : r < P := (hcl.trans_le ((tl_le_hd hΛ μ).trans (hd_le_self h0))).trans hμP
    exact (hP hμP hrP).ne hr.symm
  · rintro (rfl | h)
    · exact isSegment_zero P
    · rw [h]
      exact isSegment_self hΛ P

theorem isSegment_add_iff (hΛ : 1 < Λ) {P R μ : Ordinal.{u}} (hP : IsPrincipal (· + ·) P)
    (hP0 : P ≠ 0) (hlt : P + R < Λ ^ (log Λ P + 1)) (hdvd : Λ ^ log Λ P ∣ P) :
    IsSegment Λ μ (P + R) ↔
      μ = 0 ∨ (μ = P ∧ R < tl Λ P) ∨ ∃ μ', μ' ≠ 0 ∧ IsSegment Λ μ' R ∧ μ = P + μ' := by
  have htl : ∀ M, M ≠ 0 → M ≤ R → tl Λ (P + M) = tl Λ M := by
    intro M hM hMR
    refine tl_add_of_dvd hΛ hM ?_
    rw [log_add_eq hΛ hP0 ((add_le_add_right hMR P).trans_lt hlt)]
    exact hdvd
  constructor
  · rintro ⟨r, hr, hc⟩
    rcases eq_or_ne μ 0 with h0 | h0
    · exact Or.inl h0
    have hcl : r < tl Λ μ := hc.resolve_left h0
    have hrμ : r < μ := hcl.trans_le ((tl_le_hd hΛ μ).trans (hd_le_self h0))
    have hPμ : P ≤ μ := by
      by_contra hn
      have hμP : μ < P := not_le.1 hn
      have h : μ + r < P := hP hμP (hrμ.trans hμP)
      rw [← hr] at h
      exact (not_lt.2 le_self_add) h
    obtain ⟨μ', rfl⟩ : ∃ μ', μ = P + μ' := ⟨μ - P, (Ordinal.add_sub_cancel_of_le hPμ).symm⟩
    rw [add_assoc] at hr
    have hR : R = μ' + r := add_left_cancel hr
    rcases eq_or_ne μ' 0 with h0' | h0'
    · subst h0'
      rw [add_zero] at hcl ⊢
      rw [zero_add] at hR
      refine Or.inr (Or.inl ⟨rfl, ?_⟩)
      rw [hR]
      exact hcl
    · refine Or.inr (Or.inr ⟨μ', h0', ⟨r, hR, Or.inr ?_⟩, rfl⟩)
      rwa [htl μ' h0' (by rw [hR]; exact le_self_add)] at hcl
  · rintro (rfl | ⟨rfl, h⟩ | ⟨μ', h0', ⟨r, hR, hc⟩, rfl⟩)
    · exact isSegment_zero _
    · exact ⟨R, rfl, Or.inr h⟩
    · refine ⟨r, by rw [hR, add_assoc], Or.inr ?_⟩
      rw [htl μ' h0' (by rw [hR]; exact le_self_add)]
      exact hc.resolve_left h0'

end PiNColl
