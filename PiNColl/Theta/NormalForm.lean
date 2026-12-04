import PiNColl.Theta.Basic

/-!
# Base-Λ normal forms (Arai, Definition 3.2 and Proposition 3.5)

Fix a base Λ > 1. Every ξ ≠ 0 decomposes uniquely as ξ = Λ^e · a + r with e = log_Λ ξ,
0 < a < Λ and r < Λ^e (`decomp`, `log_decomp`, `div_decomp`, `mod_decomp`). Iterating on r gives
the base-Λ Cantor normal form ξ = Λ^{ζ_m}·a_m + ⋯ + Λ^{ζ_0}·a_0 with ζ_m > ⋯ > ζ_0.

## The reading of the paper used here

For ξ < ε(Λ) every power Λ^ζ in this normal form satisfies ζ < Λ^ζ, so its normal form in the
sense of Definition 3.1 is θ̃_1(ζ; Λ): every b_i in (6) equals 1. All ordinal terms of OT(I_N)
lie below ε(I_N) (Definition 3.31.2), and so do the values of their finite functions. This file
therefore takes b_i = 1 throughout:

* `hd Λ ξ = Λ^{ζ_m}` and `tl Λ ξ = Λ^{ζ_0}` (Definition 3.2);
* μ is a segment of ξ iff ξ = μ + r with μ = 0 or r < tl(μ) (`IsSegment`, Definition 3.2.1);
* θ̃^{-c}(ζ; Λ) = log_Λ^n(ζ) for c = n < ω, and 0 for c ≥ ω (`thetaInv`, Definition 3.2.2).
  `thetaInv_zero`, `thetaInv_one`, `thetaInv_of_one_lt` and `thetaInv_of_one_lt_of_log_eq_zero`
  show that `thetaInv` satisfies the recursive clauses of Definition 3.2.2 with b = 1.

## A correction to Proposition 3.5.2

Proposition 3.5.2 states θ̃_c(θ̃^{-c}(ζ; Λ); Λ) ≤ ζ. It fails for ζ = 1 = θ̃_1(0; Λ) and c = 2:
θ̃^{-2}(1; Λ) = 0 and θ̃_2(0; Λ) = Λ > 1 (`thetaT_thetaInv_counterexample`). The proof of
Proposition 2.3.3 in [4] assumes that ζ_0 > 0 in ζ =_NF θ̃_{b_0}(ζ_0). The statement holds when
θ̃^{-c}(ζ; Λ) > 0 (`thetaT_thetaInv_le`). The paper uses Proposition 3.5.2 only in the proof of
Proposition 3.62.2, where θ̃^{-d}(tl(μ_i)) > α_{i+1} ≥ 0, so the corrected form suffices there.
-/

noncomputable section

namespace PiNColl

open Ordinal

universe u

theorem IsStronglyCritical.one_lt {Λ : Ordinal.{u}} (h : IsStronglyCritical Λ) : 1 < Λ := by
  have h1 : (1 : Ordinal.{u}) ≤ Λ := Order.one_le_iff_pos.2 h.pos
  calc (1 : Ordinal.{u}) < ω := one_lt_omega0
    _ = ω ^ (1 : Ordinal.{u}) := (opow_one ω).symm
    _ ≤ ω ^ Λ := opow_le_opow_right omega0_pos h1
    _ = Λ := h.omega0_opow

section Decomp

variable {Λ e a r : Ordinal.{u}}

/-- The head decomposition ξ = Λ^e · a + r with e = log_Λ ξ. -/
theorem decomp (Λ ξ : Ordinal.{u}) :
    Λ ^ log Λ ξ * (ξ / Λ ^ log Λ ξ) + ξ % Λ ^ log Λ ξ = ξ :=
  div_add_mod ξ _

theorem log_decomp (hΛ : 1 < Λ) (ha : a ≠ 0) (haΛ : a < Λ) (hr : r < Λ ^ e) :
    log Λ (Λ ^ e * a + r) = e := by
  rw [log_opow_mul_add hΛ ha hr, log_eq_zero haΛ, add_zero]

theorem div_decomp (hΛ : 1 < Λ) (hr : r < Λ ^ e) : (Λ ^ e * a + r) / Λ ^ e = a := by
  rw [mul_add_div a (opow_ne_zero e (zero_lt_one.trans hΛ).ne') r, div_eq_zero_of_lt hr,
    add_zero]

theorem mod_decomp (hr : r < Λ ^ e) : (Λ ^ e * a + r) % Λ ^ e = r := by
  rw [mul_add_mod_self, mod_eq_of_lt hr]

/-- The components of the head decomposition of ξ ≠ 0. -/
theorem decomp_spec (hΛ : 1 < Λ) {ξ : Ordinal.{u}} (hξ : ξ ≠ 0) :
    ξ / Λ ^ log Λ ξ ≠ 0 ∧ ξ / Λ ^ log Λ ξ < Λ ∧ ξ % Λ ^ log Λ ξ < Λ ^ log Λ ξ :=
  ⟨(div_opow_log_pos Λ hξ).ne', div_opow_log_lt ξ hΛ,
    mod_lt ξ (opow_ne_zero _ (zero_lt_one.trans hΛ).ne')⟩

end Decomp

section HeadTail

variable {Λ e a r : Ordinal.{u}}

/-- hd(ξ) = Λ^{ζ_m}, the head power of ξ in base Λ (Definition 3.2). -/
def hd (Λ ξ : Ordinal.{u}) : Ordinal.{u} := Λ ^ log Λ ξ

/-- tl(ξ) = Λ^{ζ_0}, the tail power of ξ in base Λ (Definition 3.2). -/
def tl (Λ ξ : Ordinal.{u}) : Ordinal.{u} :=
  if _h : ξ % Λ ^ log Λ ξ = 0 then Λ ^ log Λ ξ else tl Λ (ξ % Λ ^ log Λ ξ)
termination_by ξ
decreasing_by
  refine mod_opow_log_lt_self Λ ?_
  rintro rfl
  exact _h (zero_mod _)

theorem hd_le_self {ξ : Ordinal.{u}} (hξ : ξ ≠ 0) : hd Λ ξ ≤ ξ := opow_log_le_self Λ hξ

theorem tl_decomp (hΛ : 1 < Λ) (ha : a ≠ 0) (haΛ : a < Λ) (hr : r < Λ ^ e) :
    tl Λ (Λ ^ e * a + r) = if r = 0 then Λ ^ e else tl Λ r := by
  rw [tl, log_decomp hΛ ha haΛ hr, mod_decomp hr]
  split_ifs <;> rfl

theorem tl_opow_mul (hΛ : 1 < Λ) (ha : a ≠ 0) (haΛ : a < Λ) : tl Λ (Λ ^ e * a) = Λ ^ e := by
  have h := tl_decomp (e := e) (r := 0) hΛ ha haΛ (opow_pos e (zero_lt_one.trans hΛ))
  simpa using h

theorem tl_decomp_of_ne_zero (hΛ : 1 < Λ) (ha : a ≠ 0) (haΛ : a < Λ) (hr : r < Λ ^ e)
    (hr0 : r ≠ 0) : tl Λ (Λ ^ e * a + r) = tl Λ r := by
  rw [tl_decomp hΛ ha haΛ hr, if_neg hr0]

theorem tl_eq_opow (Λ ξ : Ordinal.{u}) : ∃ x : Ordinal.{u}, tl Λ ξ = Λ ^ x := by
  induction ξ using WellFoundedLT.induction with
  | _ ξ ih =>
  rw [tl]
  split_ifs with h
  · exact ⟨_, rfl⟩
  · refine ih _ (mod_opow_log_lt_self Λ ?_)
    rintro rfl
    exact h (zero_mod _)

theorem tl_pos (hΛ : 1 < Λ) (ξ : Ordinal.{u}) : 0 < tl Λ ξ := by
  obtain ⟨x, hx⟩ := tl_eq_opow Λ ξ
  rw [hx]
  exact opow_pos x (zero_lt_one.trans hΛ)

theorem tl_le_hd (hΛ : 1 < Λ) (ξ : Ordinal.{u}) : tl Λ ξ ≤ hd Λ ξ := by
  induction ξ using WellFoundedLT.induction with
  | _ ξ ih =>
  rw [tl]
  split_ifs with h
  · exact le_rfl
  · have hξ : ξ ≠ 0 := by rintro rfl; exact h (zero_mod _)
    have hlt := mod_opow_log_lt_self Λ hξ
    calc tl Λ (ξ % Λ ^ log Λ ξ) ≤ hd Λ (ξ % Λ ^ log Λ ξ) := ih _ hlt
      _ ≤ ξ % Λ ^ log Λ ξ := hd_le_self h
      _ ≤ hd Λ ξ := (decomp_spec hΛ hξ).2.2.le

end HeadTail

section Segment

variable {Λ : Ordinal.{u}}

/-- μ is a segment of ξ: ξ = μ + r with μ = 0 or r < tl(μ). In the normal form (6) this says
that μ = θ̃_{b_m}(ξ_m)·a_m + ⋯ + θ̃_{b_n}(ξ_n)·a_n for some n ≤ m + 1 (Definition 3.2.1). -/
def IsSegment (Λ μ ξ : Ordinal.{u}) : Prop :=
  ∃ r, ξ = μ + r ∧ (μ = 0 ∨ r < tl Λ μ)

theorem IsSegment.le {μ ξ : Ordinal.{u}} (h : IsSegment Λ μ ξ) : μ ≤ ξ := by
  obtain ⟨r, rfl, -⟩ := h
  exact le_self_add

theorem isSegment_zero (ξ : Ordinal.{u}) : IsSegment Λ 0 ξ :=
  ⟨ξ, (zero_add ξ).symm, Or.inl rfl⟩

theorem isSegment_self (hΛ : 1 < Λ) (ξ : Ordinal.{u}) : IsSegment Λ ξ ξ :=
  ⟨0, (add_zero ξ).symm, Or.inr (tl_pos hΛ ξ)⟩

/-- For 0 < μ ≤ ζ there is a segment ν of ζ with μ ≤ ν and tl(μ) ≤ tl(ν).
This is the step in the proof of Proposition 3.6. -/
theorem exists_segment_ge (hΛ : 1 < Λ) {μ ζ : Ordinal.{u}} (hμ : μ ≠ 0) (hle : μ ≤ ζ) :
    ∃ ν, IsSegment Λ ν ζ ∧ μ ≤ ν ∧ tl Λ μ ≤ tl Λ ν := by
  induction ζ using WellFoundedLT.induction generalizing μ with
  | _ ζ ih =>
  have hΛ0 : 0 < Λ := zero_lt_one.trans hΛ
  have hζ : ζ ≠ 0 := by
    rintro rfl
    exact hμ (le_antisymm hle zero_le)
  -- head decomposition of ζ
  obtain ⟨ha, haΛ, hr⟩ := decomp_spec hΛ hζ
  have hζeq := decomp Λ ζ
  have hrζ : ζ % Λ ^ log Λ ζ < ζ := mod_opow_log_lt_self Λ hζ
  generalize log Λ ζ = e at ha haΛ hr hζeq hrζ
  generalize ζ / Λ ^ e = a at ha haΛ hζeq
  generalize ζ % Λ ^ e = r at hr hζeq hrζ
  subst hζeq
  -- head decomposition of μ
  obtain ⟨ha', ha'Λ, hr'⟩ := decomp_spec hΛ hμ
  have hμeq := decomp Λ μ
  have hee : log Λ μ ≤ log Λ (Λ ^ e * a + r) := log_mono_right Λ hle
  rw [log_decomp hΛ ha haΛ hr] at hee
  have htlμ : tl Λ μ ≤ Λ ^ log Λ μ := tl_le_hd hΛ μ
  have hμlt : μ < Λ ^ Order.succ (log Λ μ) := lt_opow_succ_log_self hΛ μ
  generalize log Λ μ = e' at ha' ha'Λ hr' hμeq hee htlμ hμlt
  generalize μ / Λ ^ e' = a' at ha' ha'Λ hμeq
  generalize μ % Λ ^ e' = r' at hr' hμeq
  -- the segment Λ^e · a
  have hseg0 : IsSegment Λ (Λ ^ e * a) (Λ ^ e * a + r) :=
    ⟨r, rfl, Or.inr (by rw [tl_opow_mul hΛ ha haΛ]; exact hr)⟩
  have htl0 : tl Λ (Λ ^ e * a) = Λ ^ e := tl_opow_mul hΛ ha haΛ
  rcases hee.lt_or_eq with hlt | rfl
  · refine ⟨Λ ^ e * a, hseg0, ?_, ?_⟩
    · calc μ ≤ Λ ^ Order.succ e' := hμlt.le
        _ ≤ Λ ^ e := opow_le_opow_right hΛ0 (Order.succ_le_of_lt hlt)
        _ ≤ Λ ^ e * a := Ordinal.le_mul_left _ (pos_iff_ne_zero.2 ha)
    · rw [htl0]
      exact htlμ.trans (opow_le_opow_right hΛ0 hlt.le)
  · subst hμeq
    rcases lt_trichotomy a' a with hlt' | rfl | hgt'
    · refine ⟨Λ ^ e' * a, hseg0, ?_, ?_⟩
      · calc Λ ^ e' * a' + r' ≤ Λ ^ e' * a' + Λ ^ e' := add_le_add_right hr'.le _
          _ = Λ ^ e' * (a' + 1) := (mul_add_one _ _).symm
          _ ≤ Λ ^ e' * a := mul_le_mul_right (Order.add_one_le_of_lt hlt') _
      · rw [htl0]
        exact htlμ
    · have hr'r : r' ≤ r := (add_le_add_iff_left _).1 hle
      rcases eq_or_ne r' 0 with rfl | hr0
      · exact ⟨Λ ^ e' * a', hseg0, by rw [add_zero], by rw [add_zero]⟩
      · have hrlt : r < Λ ^ e' * a' + r := hrζ
        obtain ⟨ν, ⟨s, hs, hstl⟩, hrν, htl⟩ := ih r hrlt hr0 hr'r
        have hν0 : ν ≠ 0 := by
          rintro rfl
          exact hr0 (le_antisymm hrν zero_le)
        have hνlt : ν < Λ ^ e' := lt_of_le_of_lt (hs ▸ le_self_add) hr
        have htlν : tl Λ (Λ ^ e' * a' + ν) = tl Λ ν :=
          tl_decomp_of_ne_zero hΛ ha' ha'Λ hνlt hν0
        refine ⟨Λ ^ e' * a' + ν, ⟨s, ?_, Or.inr ?_⟩, add_le_add_right hrν _, ?_⟩
        · rw [hs, add_assoc]
        · rw [htlν]
          exact hstl.resolve_left hν0
        · rw [htlν, tl_decomp_of_ne_zero hΛ ha' ha'Λ hr' hr0]
          exact htl
    · exfalso
      have : Λ ^ e' * a' + r' < Λ ^ e' * a' + r' :=
        calc Λ ^ e' * a' + r' ≤ Λ ^ e' * a + r := hle
          _ < Λ ^ e' * a + Λ ^ e' := (add_lt_add_iff_left _).2 hr
          _ = Λ ^ e' * (a + 1) := (mul_add_one _ _).symm
          _ ≤ Λ ^ e' * a' := mul_le_mul_right (Order.add_one_le_of_lt hgt') _
          _ ≤ Λ ^ e' * a' + r' := le_self_add
      exact lt_irrefl _ this

end Segment

section ThetaInv

variable {Λ c ζ : Ordinal.{u}}

open Classical in
/-- θ̃^{-c}(ζ; Λ) with every b_i = 1: the c-fold iterate of log_Λ for finite c, and 0 for
c ≥ ω (Definition 3.2.2). -/
def thetaInv (Λ c ζ : Ordinal.{u}) : Ordinal.{u} :=
  if h : ∃ n : ℕ, c = n then (log Λ)^[h.choose] ζ else 0

theorem thetaInv_natCast (Λ : Ordinal.{u}) (n : ℕ) (ζ : Ordinal.{u}) :
    thetaInv Λ n ζ = (log Λ)^[n] ζ := by
  have h : ∃ m : ℕ, (n : Ordinal.{u}) = m := ⟨n, rfl⟩
  rw [thetaInv, dif_pos h]
  have hn : h.choose = n := by exact_mod_cast h.choose_spec.symm
  rw [hn]

theorem thetaInv_of_omega0_le (hc : ω ≤ c) (ζ : Ordinal.{u}) : thetaInv Λ c ζ = 0 := by
  rw [thetaInv, dif_neg]
  rintro ⟨n, rfl⟩
  exact absurd hc (not_le.2 (natCast_lt_omega0 n))

@[simp] theorem thetaInv_zero (Λ ζ : Ordinal.{u}) : thetaInv Λ 0 ζ = ζ := by
  simpa using thetaInv_natCast Λ 0 ζ

@[simp] theorem thetaInv_one (Λ ζ : Ordinal.{u}) : thetaInv Λ 1 ζ = log Λ ζ := by
  simpa using thetaInv_natCast Λ 1 ζ

private theorem omega0_le_sub_one (hc : ω ≤ c) : ω ≤ c - 1 := by
  by_contra h
  obtain ⟨n, hn⟩ := lt_omega0.1 (not_le.1 h)
  have h1 : (1 : Ordinal.{u}) ≤ c := one_lt_omega0.le.trans hc
  have hc' : c = ((1 + n : ℕ) : Ordinal.{u}) := by
    rw [Nat.cast_add, Nat.cast_one, ← hn, Ordinal.add_sub_cancel_of_le h1]
  exact absurd hc (not_le.2 (hc' ▸ natCast_lt_omega0 _))

private theorem log_iterate_zero (Λ : Ordinal.{u}) (n : ℕ) : (log Λ)^[n] 0 = 0 :=
  Function.iterate_fixed (log_zero_right Λ) n

/-- The clause c > b = 1, ξ > 0 of Definition 3.2.2: for ζ = Λ^ξ·a,
θ̃^{-c}(ζ) = θ̃^{-(c-1)}(hd(ξ)). -/
theorem thetaInv_of_one_lt (hΛ : 1 < Λ) (hc : 1 < c) (ζ : Ordinal.{u}) :
    thetaInv Λ c ζ = thetaInv Λ (c - 1) (hd Λ (log Λ ζ)) := by
  by_cases hfin : c < ω
  · obtain ⟨n, rfl⟩ := lt_omega0.1 hfin
    have hn : 1 < n := by exact_mod_cast hc
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    have hk : k + 2 - 1 = k + 1 := by omega
    have hsub : ((k + 2 : ℕ) : Ordinal.{u}) - 1 = ((k + 1 : ℕ) : Ordinal.{u}) := by
      rw [← Nat.cast_one (R := Ordinal.{u}), ← natCast_sub, hk]
    rw [hsub, thetaInv_natCast, thetaInv_natCast, Function.iterate_succ_apply,
      Function.iterate_succ_apply, Function.iterate_succ_apply, hd, log_opow hΛ]
  · have hω : ω ≤ c := not_lt.1 hfin
    rw [thetaInv_of_omega0_le hω, thetaInv_of_omega0_le (omega0_le_sub_one hω)]

/-- The clause c > b = 1, ξ = 0 of Definition 3.2.2: θ̃^{-c}(Λ^0·a) = 0. -/
theorem thetaInv_of_one_lt_of_log_eq_zero (hc : 1 < c) (h : log Λ ζ = 0) :
    thetaInv Λ c ζ = 0 := by
  by_cases hfin : c < ω
  · obtain ⟨n, rfl⟩ := lt_omega0.1 hfin
    have hn : 1 < n := by exact_mod_cast hc
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
    rw [thetaInv_natCast, Function.iterate_succ_apply, h, log_iterate_zero]
  · exact thetaInv_of_omega0_le (not_lt.1 hfin) ζ

/-- Proposition 3.5.1: ζ ≤ ξ ⇒ θ̃^{-c}(ζ; Λ) ≤ θ̃^{-c}(ξ; Λ). -/
theorem thetaInv_mono (Λ c : Ordinal.{u}) {ζ ξ : Ordinal.{u}} (h : ζ ≤ ξ) :
    thetaInv Λ c ζ ≤ thetaInv Λ c ξ := by
  by_cases hfin : c < ω
  · obtain ⟨n, rfl⟩ := lt_omega0.1 hfin
    rw [thetaInv_natCast, thetaInv_natCast]
    exact Monotone.iterate (fun _ _ hxy ↦ log_mono_right Λ hxy) n h
  · rw [thetaInv_of_omega0_le (not_lt.1 hfin), thetaInv_of_omega0_le (not_lt.1 hfin)]

/-- θ̃^{-c}(ζ; Λ) ≤ ζ ([4], Proposition 2.3.1). -/
theorem thetaInv_le_self (Λ c ζ : Ordinal.{u}) : thetaInv Λ c ζ ≤ ζ := by
  by_cases hfin : c < ω
  · obtain ⟨n, rfl⟩ := lt_omega0.1 hfin
    rw [thetaInv_natCast]
    clear hfin
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact (log_le_self Λ _).trans ih
  · rw [thetaInv_of_omega0_le (not_lt.1 hfin)]
    exact zero_le

end ThetaInv

section ThetaTNat

variable {Λ : Ordinal.{u}}

/-- φ̃_0(ξ; Λ) = Λ^ξ for strongly critical Λ. -/
theorem phiT_zero (hΛ : IsStronglyCritical Λ) (ξ : Ordinal.{u}) : phiT Λ 0 ξ = Λ ^ ξ := by
  rw [phiT, veblen_zero_apply, opow_mul, hΛ.omega0_opow]

/-- θ̃_n(ξ; Λ) is the n-fold iterate of ξ ↦ Λ^ξ for finite n. -/
theorem thetaT_natCast (hΛ : IsStronglyCritical Λ) (n : ℕ) (ξ : Ordinal.{u}) :
    thetaT Λ n ξ = (fun x ↦ Λ ^ x)^[n] ξ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hne : ((n + 1 : ℕ) : Ordinal.{u}) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hlog : log ω ((n + 1 : ℕ) : Ordinal.{u}) = 0 := log_eq_zero (natCast_lt_omega0 _)
    have hsub : ((n + 1 : ℕ) : Ordinal.{u}) - 1 = n := by
      rw [← Nat.cast_one (R := Ordinal.{u}), ← natCast_sub, Nat.add_sub_cancel]
    rw [thetaT_of_ne_zero hne, hlog, opow_zero, hsub, ih, phiT_zero hΛ,
      Function.iterate_succ_apply']

/-- Proposition 3.5.2, corrected: if θ̃^{-c}(ζ; Λ) > 0, then θ̃_c(θ̃^{-c}(ζ; Λ); Λ) ≤ ζ. -/
theorem thetaT_thetaInv_le (hΛ : IsStronglyCritical Λ) {c ζ : Ordinal.{u}}
    (hpos : 0 < thetaInv Λ c ζ) : thetaT Λ c (thetaInv Λ c ζ) ≤ ζ := by
  by_cases hfin : c < ω
  · obtain ⟨n, rfl⟩ := lt_omega0.1 hfin
    rw [thetaInv_natCast] at hpos ⊢
    rw [thetaT_natCast hΛ]
    clear hfin
    induction n generalizing ζ with
    | zero => exact le_rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply (log Λ)] at hpos ⊢
      rw [Function.iterate_succ_apply' (fun x ↦ Λ ^ x)]
      have hζ : ζ ≠ 0 := by
        rintro rfl
        rw [log_zero_right, log_iterate_zero] at hpos
        exact lt_irrefl _ hpos
      calc Λ ^ ((fun x ↦ Λ ^ x)^[n] ((log Λ)^[n] (log Λ ζ)))
          ≤ Λ ^ log Λ ζ := opow_le_opow_right hΛ.pos (ih hpos)
        _ ≤ ζ := opow_log_le_self Λ hζ
  · rw [thetaInv_of_omega0_le (not_lt.1 hfin)] at hpos
    exact absurd hpos (lt_irrefl 0)

/-- Proposition 3.5.2 as stated fails: θ̃_2(θ̃^{-2}(1; Λ); Λ) = Λ > 1. -/
theorem thetaT_thetaInv_counterexample (hΛ : IsStronglyCritical Λ) :
    1 < thetaT Λ ((2 : ℕ) : Ordinal.{u}) (thetaInv Λ ((2 : ℕ) : Ordinal.{u}) 1) := by
  rw [thetaInv_natCast, thetaT_natCast hΛ]
  simp [log_one_right, log_zero_right, hΛ.one_lt]

end ThetaTNat

end PiNColl
