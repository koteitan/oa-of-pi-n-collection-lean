import PiNColl.Theta.NormalForm
import Mathlib.Data.Finsupp.Single
import Mathlib.Data.Finset.Max

/-!
# Finite functions (Arai, Definitions 3.4, 3.24, 3.25 and Proposition 3.6)

A finite function f : Λ → Γ(Λ) is a function with finite support; here it is a
`Ordinal →₀ Ordinal`. As in `PiNColl.Theta.NormalForm`, normal forms are taken with every
b_i = 1, which is the case for all values below ε(Λ).

* `FinLt Λ f c ξ` is f <^c_Λ ξ (Definition 3.4.2).
* `FinLt.mono` is Proposition 3.6: f <^c_Λ ξ ≤ ζ ⇒ f <^c_Λ ζ.
* `IsFinVal Λ ξ` says that every coefficient of the normal form of ξ except the last is 1
  (the condition on the values of a finite function in Definition 3.4.1).
* `FinIrred Λ f` is the irreducibility of Definition 3.24.
* `LxLt Λ f g b` is f <^b_lx g (Definition 3.25).
-/

noncomputable section

namespace PiNColl

open Ordinal

open scoped Classical

universe u

/-- A finite function Λ → Γ(Λ) (Definition 3.4.1). -/
abbrev FinFun := Ordinal.{u} →₀ Ordinal.{u}

/-- If q implies p and c satisfies p but not q, then filtering by q leaves fewer elements. -/
theorem card_filter_lt_of_mem {s : Finset Ordinal.{u}} {p q : Ordinal.{u} → Prop}
    [DecidablePred p] [DecidablePred q] (hpq : ∀ x, q x → p x) {c : Ordinal.{u}} (hc : c ∈ s) (hp : p c) (hq : ¬ q c) :
    (s.filter q).card < (s.filter p).card := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨c, Finset.mem_filter.2 ⟨hc, hp⟩, fun h ↦ hq (Finset.mem_filter.1 h).2⟩
  · intro x hx
    obtain ⟨hxs, hqx⟩ := Finset.mem_filter.1 hx
    exact Finset.mem_filter.2 ⟨hxs, hpq x hqx⟩

section FinLt

variable {Λ : Ordinal.{u}}

/-- supp(f) ∩ (c, ∞). -/
def above (f : FinFun.{u}) (c : Ordinal.{u}) : Finset Ordinal.{u} :=
  f.support.filter (c < ·)

theorem above_card_lt {f : FinFun.{u}} {c : Ordinal.{u}} (h : (above f c).Nonempty) :
    (above f ((above f c).min' h)).card < (above f c).card := by
  have hmem := Finset.min'_mem (above f c) h
  obtain ⟨hsupp, hlt⟩ := Finset.mem_filter.1 hmem
  exact card_filter_lt_of_mem (p := (c < ·)) (q := ((above f c).min' h < ·))
    (fun x hx ↦ hlt.trans hx) hsupp hlt (lt_irrefl _)

/-- f <^c_Λ ξ (Definition 3.4.2). Let d' = min (supp(f) ∩ (c, ∞)) and d = d' - c.
If there is no such d', then f <^c_Λ ξ iff f(c) = 0 (i.e. f^c = ∅) or f(c) < ξ.
Otherwise f <^c_Λ ξ iff there is a segment μ of ξ with f(c) < μ and
f <^{d'}_Λ θ̃^{-d}(tl(μ); Λ). -/
def FinLt (Λ : Ordinal.{u}) (f : FinFun.{u}) (c ξ : Ordinal.{u}) : Prop :=
  if h : (above f c).Nonempty then
    ∃ μ, IsSegment Λ μ ξ ∧ f c < μ ∧
      FinLt Λ f ((above f c).min' h) (thetaInv Λ ((above f c).min' h - c) (tl Λ μ))
  else
    f c = 0 ∨ f c < ξ
termination_by (above f c).card
decreasing_by exact above_card_lt h

theorem finLt_of_not_nonempty {f : FinFun.{u}} {c ξ : Ordinal.{u}}
    (h : ¬ (above f c).Nonempty) : FinLt Λ f c ξ ↔ f c = 0 ∨ f c < ξ := by
  rw [FinLt, dif_neg h]

theorem finLt_of_nonempty {f : FinFun.{u}} {c ξ : Ordinal.{u}} (h : (above f c).Nonempty) :
    FinLt Λ f c ξ ↔ ∃ μ, IsSegment Λ μ ξ ∧ f c < μ ∧
      FinLt Λ f ((above f c).min' h) (thetaInv Λ ((above f c).min' h - c) (tl Λ μ)) := by
  rw [FinLt, dif_pos h]

/-- Proposition 3.6: f <^c_Λ ξ ≤ ζ ⇒ f <^c_Λ ζ. -/
theorem FinLt.mono (hΛ : 1 < Λ) {f : FinFun.{u}} {c ξ ζ : Ordinal.{u}} (h : FinLt Λ f c ξ)
    (hle : ξ ≤ ζ) : FinLt Λ f c ζ := by
  by_cases hne : (above f c).Nonempty
  · obtain ⟨μ, hμ, hfμ, hrec⟩ := (finLt_of_nonempty hne).1 h
    have hμ0 : μ ≠ 0 := (lt_of_le_of_lt zero_le hfμ).ne'
    obtain ⟨ν, hν, hμν, htl⟩ := exists_segment_ge hΛ hμ0 (hμ.le.trans hle)
    refine (finLt_of_nonempty hne).2 ⟨ν, hν, hfμ.trans_le hμν, ?_⟩
    exact FinLt.mono hΛ hrec (thetaInv_mono Λ _ htl)
  · rw [finLt_of_not_nonempty hne] at h ⊢
    exact h.imp_right (fun h' ↦ h'.trans_le hle)
termination_by (above f c).card
decreasing_by exact above_card_lt hne

end FinLt

section FinVal

variable {Λ : Ordinal.{u}}

/-- Every coefficient of the base-Λ normal form of ξ except the last one is 1
(the condition on the values f(c) in Definition 3.4.1, with every b_i = 1). -/
def IsFinVal (Λ ξ : Ordinal.{u}) : Prop :=
  if _h : ξ % Λ ^ log Λ ξ = 0 then True
  else ξ / Λ ^ log Λ ξ = 1 ∧ IsFinVal Λ (ξ % Λ ^ log Λ ξ)
termination_by ξ
decreasing_by
  refine mod_opow_log_lt_self Λ ?_
  rintro rfl
  exact _h (zero_mod _)

/-- A finite function with base Λ (Definition 3.4.1). -/
def IsFinFun (Λ : Ordinal.{u}) (f : FinFun.{u}) : Prop :=
  ∀ c ∈ f.support, c < Λ ∧ IsFinVal Λ (f c)

end FinVal

section Irred

variable {Λ : Ordinal.{u}}

theorem support_card_erase_update {f : FinFun.{u}} {top c v : Ordinal.{u}}
    (htop : top ∈ f.support) (hc : c ∈ f.support) (hct : c ≠ top) (hv : v ≠ 0) :
    ((f.erase top).update c v).support.card < f.support.card := by
  rw [Finsupp.support_update_ne_zero (h := hv), Finsupp.support_erase]
  have hc' : c ∈ f.support.erase top := Finset.mem_erase.2 ⟨hct, hc⟩
  rw [Finset.insert_eq_of_mem hc']
  exact Finset.card_erase_lt_of_mem htop

/-- Irreducibility of finite functions (Definition 3.24). If #supp(f) ≤ 1, f is irreducible.
Otherwise let c < c + d be the two largest elements of supp(f), and g the function with
supp(g) = supp(f_c) ∪ {c}, g_c = f_c and g(c) = f(c) + θ̃_d(f(c + d); Λ). Then f is
irreducible iff tl(f(c)) > θ̃_d(f(c + d); Λ) and g is irreducible. -/
def FinIrred (Λ : Ordinal.{u}) (f : FinFun.{u}) : Prop :=
  if h : 2 ≤ f.support.card then
    have hne : f.support.Nonempty := Finset.card_pos.1 (by omega)
    have hne' : (f.support.erase (f.support.max' hne)).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (f.support.max'_mem hne)]
      omega
    thetaT Λ (f.support.max' hne - (f.support.erase (f.support.max' hne)).max' hne')
        (f (f.support.max' hne)) <
      tl Λ (f ((f.support.erase (f.support.max' hne)).max' hne')) ∧
    FinIrred Λ ((f.erase (f.support.max' hne)).update
      ((f.support.erase (f.support.max' hne)).max' hne')
      (f ((f.support.erase (f.support.max' hne)).max' hne') +
        thetaT Λ (f.support.max' hne - (f.support.erase (f.support.max' hne)).max' hne')
          (f (f.support.max' hne))))
  else True
termination_by f.support.card
decreasing_by
  have hcmem := Finset.max'_mem _ hne'
  obtain ⟨hct, hc⟩ := Finset.mem_erase.1 hcmem
  refine support_card_erase_update (f.support.max'_mem hne) hc hct ?_
  intro h0
  have hfc : f ((f.support.erase (f.support.max' hne)).max' hne') ≠ 0 :=
    Finsupp.mem_support_iff.1 hc
  exact hfc (le_antisymm (h0 ▸ le_self_add) zero_le)

end Irred

section Lx

variable {Λ : Ordinal.{u}}

/-- The shortest segment μ of ζ with ξ < μ (used in Definition 3.25). -/
def shortestSeg (Λ ξ ζ : Ordinal.{u}) : Ordinal.{u} :=
  sInf {μ | IsSegment Λ μ ζ ∧ ξ < μ}

theorem shortestSeg_spec (hΛ : 1 < Λ) {ξ ζ : Ordinal.{u}} (h : ξ < ζ) :
    IsSegment Λ (shortestSeg Λ ξ ζ) ζ ∧ ξ < shortestSeg Λ ξ ζ :=
  csInf_mem (s := {μ | IsSegment Λ μ ζ ∧ ξ < μ}) ⟨ζ, isSegment_self hΛ ζ, h⟩

theorem shortestSeg_le {ξ ζ μ : Ordinal.{u}} (hμ : IsSegment Λ μ ζ) (h : ξ < μ) :
    shortestSeg Λ ξ ζ ≤ μ :=
  csInf_le' ⟨hμ, h⟩

/-- {c ≥ b : f(c) ≠ g(c)}, a subset of supp(f) ∪ supp(g). -/
def diffFrom (f g : FinFun.{u}) (b : Ordinal.{u}) : Finset Ordinal.{u} :=
  (f.support ∪ g.support).filter (fun c ↦ b ≤ c ∧ f c ≠ g c)

/-- (supp(f) ∪ supp(g)) ∩ [b, ∞), the measure of the recursion in Definition 3.25. -/
def unionFrom (f g : FinFun.{u}) (b : Ordinal.{u}) : Finset Ordinal.{u} :=
  (f.support ∪ g.support).filter (b ≤ ·)

theorem unionFrom_card_lt {f g : FinFun.{u}} {b e : Ordinal.{u}} (h : (diffFrom f g b).Nonempty)
    (he : (diffFrom f g b).min' h < e) : (unionFrom f g e).card < (unionFrom f g b).card := by
  have hmem := Finset.min'_mem (diffFrom f g b) h
  obtain ⟨hs, hbc, -⟩ := Finset.mem_filter.1 hmem
  exact card_filter_lt_of_mem (fun x hx ↦ hbc.trans (he.le.trans hx)) hs hbc
    (fun h' ↦ lt_irrefl _ (he.trans_le h'))

/-- f <^b_lx g (Definition 3.25). Let c = min{c ≥ b : f(c) ≠ g(c)}. Then f <^b_lx g iff
1. f(c) < g(c), and for the shortest segment μ of g(c) with f(c) < μ and every
   c < c + d ∈ supp(f), tl(μ) ≤ θ̃_d(f(c + d)) implies f <^{c+d}_lx g; or
2. f(c) > g(c), and for the shortest segment ν of f(c) with ν > g(c) there is
   c < c + d ∈ supp(g) with f <^{c+d}_lx g and tl(ν) ≤ θ̃_d(g(c + d)).
If f^b = g^b, then f <^b_lx g fails. -/
def LxLt (Λ : Ordinal.{u}) (f g : FinFun.{u}) (b : Ordinal.{u}) : Prop :=
  if h : (diffFrom f g b).Nonempty then
    (f ((diffFrom f g b).min' h) < g ((diffFrom f g b).min' h) ∧
      ∀ e ∈ f.support, ∀ _he : (diffFrom f g b).min' h < e,
        tl Λ (shortestSeg Λ (f ((diffFrom f g b).min' h)) (g ((diffFrom f g b).min' h))) ≤
          thetaT Λ (e - (diffFrom f g b).min' h) (f e) → LxLt Λ f g e) ∨
    (g ((diffFrom f g b).min' h) < f ((diffFrom f g b).min' h) ∧
      ∃ e ∈ g.support, ∃ _he : (diffFrom f g b).min' h < e, LxLt Λ f g e ∧
        tl Λ (shortestSeg Λ (g ((diffFrom f g b).min' h)) (f ((diffFrom f g b).min' h))) ≤
          thetaT Λ (e - (diffFrom f g b).min' h) (g e))
  else False
termination_by (unionFrom f g b).card
decreasing_by
  all_goals exact unionFrom_card_lt h _he

end Lx

end PiNColl
