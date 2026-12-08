import Mathlib.Analysis.CStarAlgebra.ContinuousMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

open scoped BigOperators

universe u

/-- The formal derivative of the ordered factorization in Conjecture 2.5.
In each term, only the indicated factor is erased. -/
def cstarSendovDerivative {A : Type*} [Ring A] {n : ℕ} (a : Fin n → A) (z : A) : A :=
  ∑ j : Fin n, ((List.ofFn fun i => z - a i).eraseIdx j).prod

/-- Definition 2.3 at radius one. -/
def cstarSendovUnitDisc {A : Type*} [Ring A] [Star A] [LE A] (a z : A) : Prop :=
  (z - a) * star (z - a) ≤ 1

/-- Equation (1), with nonnegative weights multiplying on the left. -/
def cstarSendovRootCondition {A : Type*} [Ring A] [LE A] {n : ℕ}
    (a : Fin n → A) (b : A) : Prop :=
  ∃ w : Fin n → A, (∀ j, 0 ≤ w j) ∧ b = ∑ j, w j * a j ∧ (∑ j, w j) = 1

/-- Krishna's C*-algebraic Sendov conjecture, arXiv:2203.06916v1, Conjecture 2.5. -/
def wishpool_target_prop : Prop :=
  ∀ (A : Type u) [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    (n : ℕ), 2 ≤ n → ∀ (a : Fin n → A) (b : Fin (n - 1) → A),
    (∀ j, cstarSendovUnitDisc 0 (a j)) →
    (∀ k, cstarSendovDerivative a (b k) = 0 ∧ cstarSendovUnitDisc 0 (b k) ∧
      cstarSendovRootCondition a (b k)) →
    ∀ j, ∃ z : A, cstarSendovDerivative a z = 0 ∧ cstarSendovUnitDisc (a j) z
