import Mathlib

/-! Specification for Lake Comparator. This module deliberately contains an
unproved challenge statement; it is not part of the solution or default build.
Review the definitions and statement independently before judging the solution. -/
namespace CordicBound
open scoped BigOperators

def gainSq (i : ℕ) : ℚ :=
  ((4 ^ i + 1 : ℕ) : ℚ) / ((4 ^ i : ℕ) : ℚ)

def gainProduct (c : ℕ → ℕ) : ℕ → ℚ
  | 0 => 1
  | n + 1 => gainProduct c n * gainSq n ^ c n

noncomputable def countAngle (n : ℕ) (c a : ℕ → ℕ) : ℝ :=
  ∑ i : Fin n, (2 * (a i.val : ℝ) - (c i.val : ℝ)) *
    Real.arctan (1 / (2 : ℝ) ^ i.val)

noncomputable def quarterWeight (i : ℕ) : ℝ := (1 / 4 : ℝ)^i

theorem cordic_closed_residue_bound (n p L m K : ℕ)
    (center : Fin L → ℝ) (delta : ℝ)
    (hK : 2*delta < (K : ℝ) * ((8/3 : ℝ)*quarterWeight n))
    (cover : ∀ x : ℝ, 0 ≤ x → x ≤ 2*((2^p : ℕ) : ℝ) →
      ∃ (g : Fin L) (c a : ℕ → ℕ),
        (∑ i : Fin n, c i.val) ≤ m ∧
        |(gainProduct c n : ℝ)-center g| ≤ delta ∧
        (∀ i : Fin n, a i.val ≤ c i.val) ∧
        |x - ((2^p : ℕ) : ℝ) * (countAngle n c a + 1)| ≤ 1) :
    2^p ≤ L * (K * ∑ s : Fin (m/3+1), Nat.choose (n+s.val-1) s.val * 2^(m-s.val)) := by
  sorry

end CordicBound
