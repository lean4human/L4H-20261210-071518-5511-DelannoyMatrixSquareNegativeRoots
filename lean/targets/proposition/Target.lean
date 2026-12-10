import Mathlib

def delannoyPathCount (a b : ℕ) : ℕ :=
  Finset.sum (Finset.range (Nat.min a b + 1)) fun d =>
    Nat.choose (a + b - d) d * Nat.choose (a + b - 2 * d) (a - d)

def delannoyEntry (n k : ℕ) : ℕ :=
  if k ≤ n then delannoyPathCount (n - k) k else 0

def squaredEntry (n k : ℕ) : ℕ :=
  Finset.sum (Finset.Icc k n) fun j => delannoyEntry n j * delannoyEntry j k

def squaredRow (n : ℕ) (z : ℂ) : ℂ :=
  Finset.sum (Finset.range (n + 1)) fun k => (squaredEntry n k : ℂ) * z ^ k

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, ∀ z : ℂ,
    squaredRow n z = 0 →
      Complex.im z = 0 ∧ Complex.re z < 0
