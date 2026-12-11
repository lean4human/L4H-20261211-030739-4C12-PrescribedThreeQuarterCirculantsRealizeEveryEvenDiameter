import Mathlib

def wishpool_target_prop : Prop :=
  let hasExactSectorDiameter (N b k : ℕ) : Prop :=
    let inBall (r : ℕ) (z : ZMod N) : Prop :=
      ∃ m n : ℕ, m + n ≤ r ∧
        (z = (m : ZMod N) + (n : ZMod N) * (b : ZMod N) ∨
         z = -(m : ZMod N) + (n : ZMod N) * (b : ZMod N) ∨
         z = (m : ZMod N) - (n : ZMod N) * (b : ZMod N))
    1 < b ∧ b < N ∧
      (∀ z : ZMod N, inBall k z) ∧
      (∃ z : ZMod N, ¬ inBall (k - 1) z)
  (∀ s : ℕ, 1 ≤ s →
    hasExactSectorDiameter (18 * s ^ 2 + 11 * s + 1) (18 * s ^ 2 + 5 * s - 1) (4 * s)) ∧
  (∀ s : ℕ,
    hasExactSectorDiameter (18 * s ^ 2 + 29 * s + 11) (18 * s ^ 2 + 23 * s + 7) (4 * s + 2))
