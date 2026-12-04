import PiNColl.Theta.FiniteFunction

/-!
# Ordinal terms (Arai, §3.4)

Terms over the constants 0, Ω, I_N and the constructors +, φ, ψ, ∗^{†i}, I_N[∗] and
∗0[∗1/∗2] (Definition 3.31).

* `Term.add α β` is α + β. A sum α_m + ⋯ + α_0 is written `add α_m (add α_{m-1} (⋯ α_0))`.
* `Term.phi β γ` is φ β γ = φ_β(γ).
* `Term.psi σ f a` is ψ_σ^f(a); ψ_Ω(a) and ψ_{I_N}(a) have f = ∅.
* `Term.dag i α` is α^{†i}.
* `Term.ibr τ` is I_N[τ].
* `Term.coll α ρ S` is α[ρ/S]; Definition 3.31.8 builds it only for α = S^{†i⃗}.
* `FTerm` is a finite function, the list of its pairs (c, f(c)).

## The arithmetic layer

The atoms (`Term.isAtom`) are the terms that denote strongly critical numbers: Ω, I_N and the
terms built by ψ, †, I_N[·] and ·[·/·]. Every term is built from atoms and 0 by + and φ.
`Term.eval ι` evaluates a term with the atoms interpreted by `ι`, and `Term.NF ι` is the normal
form condition of §3.4 (α =_NF α_m + ⋯ + α_0 and α =_NF φβγ), read through `ι`.
`PiNColl.Notation.Arith` compares terms in normal form by comparing atoms only.
-/

namespace PiNColl

mutual

/-- Ordinal terms (Definition 3.31). -/
inductive Term where
  | zero : Term
  | Omega : Term
  | IN : Term
  | add (α β : Term) : Term
  | phi (β γ : Term) : Term
  | psi (σ : Term) (f : FTerm) (a : Term) : Term
  | dag (i : ℕ) (α : Term) : Term
  | ibr (τ : Term) : Term
  | coll (α ρ S : Term) : Term
  deriving DecidableEq, Repr

/-- Finite functions in terms, as lists of pairs (c, f(c)). -/
inductive FTerm where
  | nil : FTerm
  | cons (c ξ : Term) (f : FTerm) : FTerm
  deriving DecidableEq, Repr

end

mutual

/-- The number of constructors in a term. -/
def Term.size : Term → ℕ
  | .zero => 1
  | .Omega => 1
  | .IN => 1
  | .add α β => α.size + β.size + 1
  | .phi β γ => β.size + γ.size + 1
  | .psi σ f a => σ.size + f.size + a.size + 1
  | .dag _ α => α.size + 1
  | .ibr τ => τ.size + 1
  | .coll α ρ S => α.size + ρ.size + S.size + 1

/-- The number of constructors in a finite function. -/
def FTerm.size : FTerm → ℕ
  | .nil => 0
  | .cons c ξ f => c.size + ξ.size + f.size + 1

end

namespace Term

theorem size_pos (α : Term) : 0 < α.size := by
  cases α <;> simp [size]

/-- Atoms: the terms that denote strongly critical numbers. -/
def isAtom : Term → Bool
  | .zero => false
  | .add _ _ => false
  | .phi _ _ => false
  | _ => true

/-- Additive principal terms: atoms and φ-terms. -/
def isPrincipal : Term → Bool
  | .zero => false
  | .add _ _ => false
  | _ => true

theorem isPrincipal_of_isAtom {α : Term} (h : α.isAtom) : α.isPrincipal := by
  cases α <;> simp_all [isAtom, isPrincipal]

/-- Every term is 0, a sum, a φ-term or an atom. -/
theorem kind_cases (α : Term) :
    α = .zero ∨ (∃ a b, α = .add a b) ∨ (∃ a b, α = .phi a b) ∨ α.isAtom := by
  cases α <;> simp [isAtom]

/-- The atoms of the arithmetic skeleton of a term. -/
def atoms : Term → List Term
  | .zero => []
  | .add α β => α.atoms ++ β.atoms
  | .phi β γ => β.atoms ++ γ.atoms
  | α => [α]

theorem atoms_of_isAtom {α : Term} (h : α.isAtom) : α.atoms = [α] := by
  cases α <;> simp_all [isAtom, atoms]

section Eval

universe u

/-- The value of a term with the atoms interpreted by `ι`. -/
noncomputable def eval (ι : Term → Ordinal.{u}) : Term → Ordinal.{u}
  | .zero => 0
  | .add α β => α.eval ι + β.eval ι
  | .phi β γ => Ordinal.veblen (β.eval ι) (γ.eval ι)
  | α => ι α

variable (ι : Term → Ordinal.{u})

@[simp] theorem eval_zero : eval ι .zero = 0 := by simp [eval]

@[simp] theorem eval_add (α β : Term) : eval ι (.add α β) = eval ι α + eval ι β := by
  simp [eval]

@[simp] theorem eval_phi (β γ : Term) :
    eval ι (.phi β γ) = Ordinal.veblen (eval ι β) (eval ι γ) := by
  simp [eval]

theorem eval_of_isAtom {α : Term} (h : α.isAtom) : eval ι α = ι α := by
  cases α <;> simp_all [isAtom, eval]

/-- The value of the first summand. -/
noncomputable def headVal : Term → Ordinal.{u}
  | .add α _ => eval ι α
  | α => eval ι α

/-- The normal form condition of §3.4 read through `ι`:
α + β with α additive principal, β ≠ 0 and the first summand of β at most α;
φβγ with β, γ < φβγ. -/
def NF : Term → Prop
  | .zero => True
  | .add α β => α.isPrincipal ∧ NF α ∧ NF β ∧ β ≠ .zero ∧ headVal ι β ≤ eval ι α
  | .phi β γ => NF β ∧ NF γ ∧ eval ι β < Ordinal.veblen (eval ι β) (eval ι γ) ∧
      eval ι γ < Ordinal.veblen (eval ι β) (eval ι γ)
  | _ => True

end Eval

end Term

end PiNColl
