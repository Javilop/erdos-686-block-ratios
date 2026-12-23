module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Linarith

/-! Two possible phases for a resonant pair in Erdős problem 686. -/

public section

set_option autoImplicit false

namespace Erdos686

/-- Two fixed choices of the first phase suffice for every translate of a line
of slope at least one. Both phases lie strictly inside the no-carry triangle. -/
theorem two_choices {b : ℝ} (hb : 1 ≤ b) (z : ℝ) :
    ∃ x : ℝ, (x = 1 / (8 * b) ∨ x = 3 / (8 * b)) ∧
      1 / (8 * b) ≤ x ∧ 0 < Int.fract (b * x + z) ∧
      x + Int.fract (b * x + z) < 1 := by
  have hp : 0 < 8 * b := by linarith
  have scale (c : ℝ) : b * (c / (8 * b)) = c / 8 := by
    rw [← mul_div_assoc, div_eq_iff hp.ne']
    ring
  let y := Int.fract (1 / 8 + z)
  have hy : 0 ≤ y := Int.fract_nonneg _
  have hy' : y < 1 := Int.fract_lt_one _
  by_cases good : 0 < y ∧ y ≤ 3 / 4
  · have hx : 1 / (8 * b) ≤ 1 / 8 := (div_le_iff₀ hp).mpr (by linarith)
    refine ⟨1 / (8 * b), Or.inl rfl, le_rfl, ?_⟩
    rw [scale]
    exact ⟨good.1, by change 1 / (8 * b) + y < 1; linarith [good.2]⟩
  have hx : 3 / (8 * b) ≤ 3 / 8 := (div_le_iff₀ hp).mpr (by linarith)
  have shift : Int.fract (3 / 8 + z) = Int.fract (y + 1 / 4) := by
    unfold y
    rw [Int.fract_fract_add]
    congr 1
    ring
  refine ⟨3 / (8 * b), Or.inr rfl, div_le_div_of_nonneg_right (by linarith) hp.le, ?_⟩
  rw [scale, shift]
  rcases hy.eq_or_lt with h | h
  · rw [← h, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    constructor <;> linarith
  · have high : 3 / 4 < y := lt_of_not_ge (fun h' => good ⟨h, h'⟩)
    rw [← Int.fract_sub_one, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    constructor <;> linarith

/-- Just below an integer the chosen phase forces a carry for the lower block
and prevents one for the upper block, with strict inequalities on both sides. -/
theorem two_choices_with_carry {b : ℝ} (hb : 1 ≤ b) (z : ℝ) {a : ℤ} {t : ℝ}
    (ht : (a : ℝ) - 1 / (16 * b) < t) (ht' : t < (a : ℝ)) :
    ∃ x : ℝ, (x = 1 / (8 * b) ∨ x = 3 / (8 * b)) ∧
      1 < x + Int.fract t ∧ 0 < Int.fract (b * x + z) ∧
      x + Int.fract (b * x + z) < 1 := by
  obtain ⟨x, hx, hmin, hy, hsum⟩ := two_choices hb z
  have hp : 0 < 16 * b := by linarith
  have hsmall : 1 / (16 * b) ≤ 1 := (div_le_iff₀ hp).mpr (by linarith)
  have hgap : 1 / (16 * b) < 1 / (8 * b) := by
    exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  refine ⟨x, hx, ?_, hy, hsum⟩
  rw [← Int.fract_sub_intCast t a, ← Int.fract_add_one,
    Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
  linarith

end Erdos686

end
