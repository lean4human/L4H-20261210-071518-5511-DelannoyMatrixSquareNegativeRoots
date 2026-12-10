import Mathlib

def delannoyPathCount (a b : ℕ) : ℕ :=
  ∑ d in Finset.range (Nat.min a b + 1),
    Nat.choose (a + b - d) d * Nat.choose (a + b - 2 * d) (a - d)

def delannoyEntry (n k : ℕ) : ℕ :=
  if k ≤ n then delannoyPathCount (n - k) k else 0

def squaredEntry (n k : ℕ) : ℕ :=
  ∑ j in Finset.Icc k n, delannoyEntry n j * delannoyEntry j k

def squaredRow (n : ℕ) (z : ℂ) : ℂ :=
  ∑ k in Finset.range (n + 1), (squaredEntry n k : ℂ) * z ^ k

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, ∀ z : ℂ,
    squaredRow n z = 0 →
      Complex.im z = 0 ∧ Complex.re z < 0
