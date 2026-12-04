import PiNColl.Notation.OT

/-!
# The order on a chain of terms from the paper

After Definition 3.33 the paper lists the chain
S < S^{†i} < ψ_{S^{†(i+1)}}(b) < S^{†(i+1)} < ψ_{I_N}(c) < ψ_{ψ_{I_N}(c)^†}(d) < ψ_{I_N}(c)^† < I_N
and its image under the collapse [ρ/S]. This file puts these terms (for N = 2) together with
ψ_Ω-terms, Ω, 0^{†i} and ψ-terms whose order is decided by f <^0_lx g into one chain, and checks
that `ltAtom` agrees with the chain on every ordered pair, that it agrees with the
evaluation of Definition 3.35 by fuel ℓβ + ℓα + 1 (`ltAtomF`), and that every term is in
OT(I_N).

Expected output: `[]`, `(32, 0)`, `[]`.
-/

namespace PiNColl.Test.OrderChain

open PiNColl Term

abbrev N := 2
def two : Term := .add one one
def w : Term := .phi .zero one
def w1 : Term := .add w one
def w2 : Term := .add w (.add one one)
def psiIN (a : Term) : Term := .psi .IN .nil a
def psiO (a : Term) : Term := .psi .Omega .nil a
def t0 := psiIN .zero
def S := Term.dag 2 t0
def S1 := Term.dag 1 S
def P := Term.psi (.dag 2 S) .nil one
def S2 := Term.dag 2 S
def τ0 := psiIN one
def Q := Term.psi (.dag 1 τ0) .nil two
def τ0d := Term.dag 1 τ0
def ρ := Term.psi S .nil w
def C1 := Term.coll (.dag 1 S) ρ S
def C2 := Term.coll (.dag 2 S) ρ S
def P' := Term.psi C2 .nil one
def τ' := Term.psi (.ibr ρ) .nil one
def Q' := Term.psi (.dag 1 τ') .nil two
def τ'd := Term.dag 1 τ'
def Iρ := Term.ibr ρ
def π := Term.psi S (.cons one one .nil) w            -- ψ_S^{1↦1}(ω)
def g1 : FTerm := .cons .zero one .nil
def g2 : FTerm := .cons .zero two .nil
def z1 := Term.dag 1 .zero
def z2 := Term.dag 2 .zero
def chain : List (String × Term) :=
  [("ψΩ0", psiO .zero), ("ψΩ1", psiO one), ("ψΩw", psiO w), ("ψΩI", psiO .IN), ("Ω", .Omega),
   ("ψz1", .psi z1 .nil one), ("z1", z1), ("ψz2", .psi z2 .nil one), ("z2", z2),
   ("t0", t0), ("t0+", .dag 1 t0), ("ρ", ρ), ("C1", C1), ("P'", P'), ("C2", C2), ("τ'", τ'),
   ("Q'", Q'), ("τ'+", τ'd), ("Iρ", Iρ),
   ("ψπ(w+1)", .psi π .nil w1), ("ψπg1(w+1)", .psi π g1 w1), ("ψπg2(w+1)", .psi π g2 w1),
   ("ψπ(w+2)", .psi π .nil w2), ("π", π),
   ("S", S), ("S1", S1), ("P", P), ("S2", S2),
   ("τ0", τ0), ("Q", Q), ("τ0+", τ0d), ("IN", .IN)]
/-- Definition 3.35 evaluated with fuel: every comparison inside uses fuel n - 1. -/
def ltAtomF (N : ℕ) : ℕ → Term → Term → Bool
  | 0, _, _ => false
  | n + 1, β, α =>
    if β == α then false
    else if α == .IN then true
    else if β == .IN then false
    else ltCases N (atomCmpOf (ltAtomF N n)) β α

def idx : List (ℕ × String × Term) := chain.zipIdx.map (fun ((n, t), i) => (i, n, t))
def bad : List String := Id.run do
  let mut out := []
  for (i, nx, x) in idx do
    for (j, ny, y) in idx do
      if i != j then
        let r := ltAtom N x y
        if r != decide (i < j) then out := out ++ [s!"{nx} < {ny} : {r}"]
        let r2 := ltAtomF N (x.size + y.size + 1) x y
        if r2 != r then out := out ++ [s!"fuel {nx} {ny}"]
  return out
#eval bad
#eval (idx.length, bad.length)
#eval chain.filter (fun p => !inOT N p.2) |>.map (·.1)

end PiNColl.Test.OrderChain
