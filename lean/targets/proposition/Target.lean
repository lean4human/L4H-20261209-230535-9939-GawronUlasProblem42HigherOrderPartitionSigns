import Mathlib

open scoped BigOperators

/-- Gawron–Ulas Problem 4.2, arXiv:2202.05221v1, §4, p. 11. -/
def wishpool_target_prop : Prop :=
  let c (A : Set ℕ) (j n : ℕ) : ℕ :=
    Nat.card {p : Nat.Partition n // (∀ a ∈ p.parts, a ∈ A) ∧ p.parts.card = j}
  let S (A : Set ℕ) (k n : ℕ) : ℤ :=
    ∑ j ∈ Finset.range (n + 1), (-1 : ℤ) ^ j * (j : ℤ) ^ k * (c A j n : ℤ)
  let eventuallyNonnegative (A : Set ℕ) (k : ℕ) : Prop :=
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 ≤ (-1 : ℤ) ^ n * S A k n
  ∀ (A : Set ℕ), (∀ a ∈ A, 0 < a) →
    ∀ k : ℕ, eventuallyNonnegative A k →
      ∀ i : ℕ, eventuallyNonnegative A (k + i)
