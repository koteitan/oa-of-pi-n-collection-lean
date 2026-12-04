import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.SetTheory.Ordinal.Principal

/-!
# The functions θ_b and θ̃_b (Arai, Definition 3.1)

Arai, "An ordinal analysis of Π_N-Collection", arXiv:2311.12459v4, Definition 3.1.

* `theta b ξ` is θ_b(ξ), the b-th iterate of ξ ↦ ω^ξ.
* `phiT Λ b ξ` is φ̃_b(ξ; Λ) = φ_b(Λ · ξ).
* `thetaT Λ b ξ` is θ̃_b(ξ; Λ), the b-th iterate of ξ ↦ Λ^ξ.

The paper defines θ_b by recursion on the last term of the Cantor normal form of b:
θ_0(ξ) = ξ, θ_{ω^b}(ξ) = φ_b(ξ), θ_{c +̇ ω^b}(ξ) = θ_c(θ_{ω^b}(ξ)).
Here the recursion peels off the first term instead:
θ_b(ξ) = φ_e(θ_{b - ω^e}(ξ)) for b ≠ 0 and e = log_ω b.
Both give φ_{e_m}(φ_{e_{m-1}}(… φ_{e_0}(ξ))) for b = ω^{e_m} + ⋯ + ω^{e_0}.
-/

noncomputable section

namespace PiNColl

open Ordinal

universe u

/-- Λ is strongly critical: Λ is a value of the Γ-function, i.e. a nonzero ordinal closed
under the binary Veblen function. -/
def IsStronglyCritical (Λ : Ordinal.{u}) : Prop :=
  ∃ o, Λ = Γ_ o

namespace IsStronglyCritical

variable {Λ : Ordinal.{u}}

theorem pos (h : IsStronglyCritical Λ) : 0 < Λ := by
  obtain ⟨o, rfl⟩ := h
  rw [← veblen_gamma_zero o]
  exact veblen_pos

/-- φ_a(Λ) = Λ for every a < Λ. -/
theorem veblen_self (h : IsStronglyCritical Λ) {a : Ordinal.{u}} (ha : a < Λ) :
    veblen a Λ = Λ := by
  obtain ⟨o, rfl⟩ := h
  have h0 := veblen_veblen_of_lt ha 0
  rwa [veblen_gamma_zero] at h0

/-- A strongly critical number is closed under the binary Veblen function. -/
theorem veblen_lt (h : IsStronglyCritical Λ) {a b : Ordinal.{u}} (ha : a < Λ) (hb : b < Λ) :
    veblen a b < Λ := by
  calc veblen a b < veblen a Λ := veblen_lt_veblen_iff_right.2 hb
    _ = Λ := h.veblen_self ha

/-- A strongly critical number is an epsilon number: ω^Λ = Λ. -/
theorem omega0_opow (h : IsStronglyCritical Λ) : ω ^ Λ = Λ := by
  rw [← veblen_zero_apply]
  exact h.veblen_self h.pos

/-- A strongly critical number is additive principal. -/
theorem isPrincipal_add (h : IsStronglyCritical Λ) : IsPrincipal (· + ·) Λ := by
  have hp := isPrincipal_add_omega0_opow Λ
  rwa [h.omega0_opow] at hp

end IsStronglyCritical

/-- b - ω^(log_ω b) < b for b ≠ 0. This is the termination measure of `theta`. -/
theorem sub_opow_log_lt {b : Ordinal.{u}} (hb : b ≠ 0) : b - ω ^ log ω b < b := by
  set e := log ω b
  have h1 : ω ^ e ≤ b := opow_log_le_self ω hb
  rw [sub_lt_of_le h1]
  have hq : ω ^ e * (b / ω ^ e) + b % ω ^ e = b := div_add_mod b (ω ^ e)
  obtain ⟨n, hn⟩ := lt_omega0.1 (div_opow_log_lt b one_lt_omega0)
  rw [hn] at hq
  have hr : b % ω ^ e < ω ^ e := mod_lt b (opow_ne_zero e omega0_ne_zero)
  have hcomm : (n : Ordinal.{u}) + 1 = 1 + n := by
    rw [← Nat.cast_one, ← Nat.cast_add, ← Nat.cast_add, Nat.add_comm]
  calc b = ω ^ e * n + b % ω ^ e := hq.symm
    _ < ω ^ e * n + ω ^ e := (add_lt_add_iff_left _).2 hr
    _ = ω ^ e * ((n : Ordinal.{u}) + 1) := by rw [mul_add_one]
    _ = ω ^ e * (1 + n) := by rw [hcomm]
    _ = ω ^ e + ω ^ e * n := by rw [mul_add, mul_one]
    _ ≤ ω ^ e + (ω ^ e * n + b % ω ^ e) := (add_le_add_iff_left _).2 le_self_add
    _ = ω ^ e + b := by rw [hq]

/-- θ_b(ξ): the b-th iterate of ξ ↦ ω^ξ (Definition 3.1). -/
def theta (b ξ : Ordinal.{u}) : Ordinal.{u} :=
  if _hb : b = 0 then ξ else veblen (log ω b) (theta (b - ω ^ log ω b) ξ)
termination_by b
decreasing_by exact sub_opow_log_lt _hb

/-- φ̃_b(ξ; Λ) := φ_b(Λ · ξ) (Definition 3.1). -/
def phiT (Λ b ξ : Ordinal.{u}) : Ordinal.{u} :=
  veblen b (Λ * ξ)

/-- θ̃_b(ξ; Λ): the b-th iterate of ξ ↦ Λ^ξ (Definition 3.1). -/
def thetaT (Λ b ξ : Ordinal.{u}) : Ordinal.{u} :=
  if _hb : b = 0 then ξ else phiT Λ (log ω b) (thetaT Λ (b - ω ^ log ω b) ξ)
termination_by b
decreasing_by exact sub_opow_log_lt _hb

section Unfold

variable {Λ b ξ : Ordinal.{u}}

@[simp] theorem theta_zero_left (ξ : Ordinal.{u}) : theta 0 ξ = ξ := by
  rw [theta]; simp

theorem theta_of_ne_zero (hb : b ≠ 0) :
    theta b ξ = veblen (log ω b) (theta (b - ω ^ log ω b) ξ) := by
  rw [theta]; simp [hb]

@[simp] theorem thetaT_zero_left (Λ ξ : Ordinal.{u}) : thetaT Λ 0 ξ = ξ := by
  rw [thetaT]; simp

theorem thetaT_of_ne_zero (hb : b ≠ 0) :
    thetaT Λ b ξ = phiT Λ (log ω b) (thetaT Λ (b - ω ^ log ω b) ξ) := by
  rw [thetaT]; simp [hb]

/-- θ_{ω^e}(ξ) = φ_e(ξ) (Definition 3.1). -/
@[simp] theorem theta_opow (e ξ : Ordinal.{u}) : theta (ω ^ e) ξ = veblen e ξ := by
  rw [theta_of_ne_zero (opow_ne_zero e omega0_ne_zero), log_opow one_lt_omega0, sub_self,
    theta_zero_left]

/-- θ̃_{ω^e}(ξ; Λ) = φ̃_e(ξ; Λ) (Definition 3.1). -/
@[simp] theorem thetaT_opow (Λ e ξ : Ordinal.{u}) : thetaT Λ (ω ^ e) ξ = phiT Λ e ξ := by
  rw [thetaT_of_ne_zero (opow_ne_zero e omega0_ne_zero), log_opow one_lt_omega0, sub_self,
    thetaT_zero_left]

/-- θ_1(ξ) = ω^ξ. -/
theorem theta_one (ξ : Ordinal.{u}) : theta 1 ξ = ω ^ ξ := by
  rw [← opow_zero ω, theta_opow, veblen_zero_apply]

/-- θ_n(ξ) is the n-fold tower ω^ω^…^ξ for finite n. -/
theorem theta_natCast (n : ℕ) (ξ : Ordinal.{u}) : theta n ξ = (fun x ↦ ω ^ x)^[n] ξ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hne : ((n + 1 : ℕ) : Ordinal.{u}) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hlog : log ω ((n + 1 : ℕ) : Ordinal.{u}) = 0 := log_eq_zero (natCast_lt_omega0 _)
    have hsub : ((n + 1 : ℕ) : Ordinal.{u}) - 1 = n := by
      rw [← Nat.cast_one (R := Ordinal.{u}), ← natCast_sub, Nat.add_sub_cancel]
    rw [theta_of_ne_zero hne, hlog, opow_zero, hsub, ih, veblen_zero_apply,
      Function.iterate_succ_apply']

/-- θ̃_1(ξ; Λ) = Λ^ξ for strongly critical Λ (Definition 3.1: θ̃ iterates ξ ↦ Λ^ξ). -/
theorem thetaT_one (hΛ : IsStronglyCritical Λ) (ξ : Ordinal.{u}) :
    thetaT Λ 1 ξ = Λ ^ ξ := by
  rw [← opow_zero ω, thetaT_opow, phiT, veblen_zero_apply, opow_mul, hΛ.omega0_opow]

end Unfold

section Paper

/-! ### The paper's defining clauses

The paper defines θ_b by θ_0(ξ) = ξ, θ_{ω^b}(ξ) = φ_b(ξ) and
θ_{c +̇ ω^b}(ξ) = θ_c(θ_{ω^b}(ξ)), where c +̇ ω^b means that c + ω^b is the natural sum,
i.e. c = 0 or every exponent in the Cantor normal form of c is ≥ b. That condition is
`ω ^ b ∣ c`. The two theorems below show that `theta` and `thetaT` satisfy these clauses. -/

/-- Facts about peeling the first term of c + ω^b when ω^b ∣ c and c ≠ 0. -/
private theorem peel {b c : Ordinal.{u}} (hc : c ≠ 0) (hdvd : ω ^ b ∣ c) :
    c + ω ^ b ≠ 0 ∧ log ω (c + ω ^ b) = log ω c ∧
      c + ω ^ b - ω ^ log ω c = (c - ω ^ log ω c) + ω ^ b ∧
      ω ^ b ∣ c - ω ^ log ω c := by
  set e := log ω c
  have hbe : b ≤ e := le_log_of_opow_le one_lt_omega0 (le_of_dvd hc hdvd)
  have hce : ω ^ e ≤ c := opow_log_le_self ω hc
  have hcb : c + ω ^ b ≠ 0 := fun h ↦ hc (le_antisymm (h ▸ le_self_add) zero_le)
  have hsplit : c = ω ^ e + (c - ω ^ e) := (Ordinal.add_sub_cancel_of_le hce).symm
  refine ⟨hcb, ?_, ?_, ?_⟩
  · rw [log_eq_iff one_lt_omega0 hcb]
    refine ⟨hce.trans le_self_add, ?_⟩
    have h1 : c < ω ^ (e + 1) := by
      rw [← Order.succ_eq_add_one]; exact lt_opow_succ_log_self one_lt_omega0 c
    have h2 : ω ^ b < ω ^ (e + 1) :=
      (opow_lt_opow_iff_right one_lt_omega0).2 (lt_of_le_of_lt hbe (lt_add_one e))
    exact isPrincipal_add_omega0_opow (e + 1) h1 h2
  · conv_lhs => rw [hsplit]
    rw [add_assoc, Ordinal.add_sub_cancel]
  · have h := hdvd
    rw [hsplit] at h
    exact (dvd_add_iff (opow_dvd_opow ω hbe)).1 h

/-- θ_{c +̇ ω^b}(ξ) = θ_c(θ_{ω^b}(ξ)) (Definition 3.1). -/
theorem theta_add_opow {b : Ordinal.{u}} (ξ : Ordinal.{u}) :
    ∀ c : Ordinal.{u}, ω ^ b ∣ c → theta (c + ω ^ b) ξ = theta c (theta (ω ^ b) ξ) := by
  intro c
  induction c using WellFoundedLT.induction with
  | _ c ih =>
  intro hdvd
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  obtain ⟨hcb, hlog, hsub, hdvd'⟩ := peel hc hdvd
  rw [theta_of_ne_zero hcb, hlog, hsub, ih _ (sub_opow_log_lt hc) hdvd',
    theta_of_ne_zero hc]

/-- θ̃_{c +̇ ω^b}(ξ; Λ) = θ̃_c(θ̃_{ω^b}(ξ; Λ); Λ) (Definition 3.1). -/
theorem thetaT_add_opow (Λ : Ordinal.{u}) {b : Ordinal.{u}} (ξ : Ordinal.{u}) :
    ∀ c : Ordinal.{u}, ω ^ b ∣ c → thetaT Λ (c + ω ^ b) ξ = thetaT Λ c (thetaT Λ (ω ^ b) ξ) := by
  intro c
  induction c using WellFoundedLT.induction with
  | _ c ih =>
  intro hdvd
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  obtain ⟨hcb, hlog, hsub, hdvd'⟩ := peel hc hdvd
  rw [thetaT_of_ne_zero hcb, hlog, hsub, ih _ (sub_opow_log_lt hc) hdvd',
    thetaT_of_ne_zero hc]

end Paper

end PiNColl
