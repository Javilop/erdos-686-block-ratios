module
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Data.Nat.Choose.Factorization
public import Mathlib.Data.Rat.Lemmas

/-!
For the integer-ratio construction let the lower and upper blocks start at
`n + 1` and `k + 2*n + 1`. The basic step compares carries at each prime power.
-/

public section
set_option autoImplicit false

namespace Erdos686
open Finset

/-- At every modulus, a carry for the lower binomial implies one for the upper. -/
theorem carry_transfer {n k r : ℕ} (hr : 0 < r) (hk : r ≤ 2*n → r ∣ k)
    (hc : r ≤ k % r + n % r) : r ≤ k % r + (k + 2*n) % r := by
  by_cases hs : r ≤ 2*n
  · rw [Nat.mod_eq_zero_of_dvd (hk hs), zero_add] at hc
    exact (Nat.not_le.mpr (Nat.mod_lt n hr) hc).elim
  · rw [Nat.mod_eq_of_lt (show n < r by omega)] at hc
    rw [Nat.add_mod_eq_sub, Nat.mod_eq_of_lt (show 2*n < r by omega)]
    split <;> omega

/-- Kummer's formula counts the carries on the same finite set of exponents. -/
theorem choose_dvd {n k : ℕ} (hk : ∀ r : ℕ, 0 < r → r ≤ 2*n → r ∣ k) :
    (n + k).choose k ∣ (k + 2*n + k).choose k := by
  apply (Nat.factorization_prime_le_iff_dvd
    (Nat.choose_pos (show k ≤ n + k by omega)).ne'
    (Nat.choose_pos (show k ≤ k + 2*n + k by omega)).ne').mp
  intro p hp
  have hb := Nat.lt_succ_self (Nat.log p (k + 2*n + k))
  have ha := (Nat.log_mono_right (show n + k ≤ k + 2*n + k by omega)).trans_lt hb
  rw [Nat.factorization_choose' hp ha, Nat.factorization_choose' hp hb]
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hi, hc⟩ := Finset.mem_filter.mp hi
  have hr := pow_pos hp.pos i
  exact Finset.mem_filter.mpr ⟨hi, carry_transfer hr (hk _ hr) hc⟩

/-- The factorial quotients are integers with the first dividing the second. -/
theorem construction {n k : ℕ} (hk : ∀ r : ℕ, 0 < r → r ≤ 2*n → r ∣ k) :
    (n + k).factorial / n.factorial ∣
      (2*k + 2*n).factorial / (k + 2*n).factorial := by
  rw [show 2*k + 2*n = k + 2*n + k by omega, ← Nat.ascFactorial_eq_div,
    ← Nat.ascFactorial_eq_div, Nat.ascFactorial_eq_factorial_mul_choose,
    Nat.ascFactorial_eq_factorial_mul_choose]
  exact mul_dvd_mul_left _ (choose_dvd hk)

/-- Match the interval convention in the original problem. -/
theorem block_eq (n k : ℕ) :
    (∏ i ∈ Icc 1 k, (n + i)) = (n + k).factorial / n.factorial := by
  rw [← Nat.ascFactorial_eq_div]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_Icc_succ_top (by omega), ih, Nat.ascFactorial_succ]
    rw [show n + 1 + k = n + (k + 1) by omega, mul_comm]

/-- At the least common multiple the length is admissible and the blocks are disjoint. -/
theorem lcm_construction (n : ℕ) (hn : 1 ≤ n) :
    let k := (Icc 1 (2*n)).lcm id
    let m := k + 2*n
    2 ≤ k ∧ n + k ≤ m ∧ (∏ i ∈ Icc 1 k, (n + i)) ∣ (∏ i ∈ Icc 1 k, (m + i)) := by
  let k := (Icc 1 (2*n)).lcm id
  have hk : ∀ r : ℕ, 0 < r → r ≤ 2*n → r ∣ k := by
    intro r hr hrn
    exact Finset.dvd_lcm (f := id) (mem_Icc.mpr ⟨hr, hrn⟩)
  have hk0 : k ≠ 0 := by
    apply Finset.lcm_ne_zero_iff.mpr
    intro r hr
    exact Nat.ne_of_gt (mem_Icc.mp hr).1
  refine ⟨Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) (hk 2 (by omega) (by omega)), ?_, ?_⟩
  · omega
  · change (∏ i ∈ Icc 1 k, (n + i)) ∣ (∏ i ∈ Icc 1 k, (k + 2*n + i))
    rw [block_eq, block_eq, show k + 2*n + k = 2*k + 2*n by omega]
    exact construction hk

/-- The construction also gives an integer target in the original rational equality. -/
theorem lcm_witness (n : ℕ) (hn : 1 ≤ n) :
    let k := (Icc 1 (2*n)).lcm id
    let m := k + 2*n
    2 ≤ k ∧ n + k ≤ m ∧ ∃ N : ℕ, 2 ≤ N ∧
      (N : ℚ) = (∏ i ∈ Icc 1 k, (m + i) : ℕ) / (∏ i ∈ Icc 1 k, (n + i) : ℕ) := by
  let k := (Icc 1 (2*n)).lcm id
  let m := k + 2*n
  let P (x : ℕ) := ∏ i ∈ Icc 1 k, (x + i)
  obtain ⟨hk, hm, hd⟩ := lcm_construction n hn
  have hlt : P n < P m := by
    unfold P
    rw [block_eq, block_eq, ← Nat.ascFactorial_eq_div, ← Nat.ascFactorial_eq_div]
    exact (Nat.ascFactorial_lt_pow_add n hk).trans_le
      ((Nat.pow_le_pow_left (show n + k ≤ m + 1 from hm.trans (Nat.le_succ m)) k).trans
        (Nat.pow_succ_le_ascFactorial (m + 1) k))
  refine ⟨hk, hm, P m / P n, ?_, Rat.natCast_div _ _ hd⟩
  by_contra! h
  have hle : P m / P n * P n ≤ 1 * P n := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.div_mul_cancel hd, one_mul] at hle
  exact hlt.not_ge hle

/-- Exact valuation of the actual reduced denominator of a positive rational. -/
theorem denominator_factorization {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (p : ℕ) :
    ((a : ℚ) / b).den.factorization p = b.factorization p - a.factorization p := by
  have he : (a : ℚ) / b = mkRat (a : ℤ) b := by
    rw [Rat.mkRat_eq_div, Int.cast_natCast]
  rw [he, Rat.den_mkRat, ite_eq_right hb, Int.natAbs_natCast,
      Nat.factorization_div (Nat.gcd_dvd_left b a), Nat.factorization_gcd hb ha]
  change b.factorization p - min (b.factorization p) (a.factorization p) =
      b.factorization p - a.factorization p
  omega

/-- A strictly larger exponent below survives cancellation. -/
theorem prime_dvd_denominator {a b p : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hp : p.Prime)
    (h : a.factorization p < b.factorization p) : p ∣ ((a : ℚ) / b).den := by
  rw [hp.dvd_iff_one_le_factorization (Rat.den_ne_zero _), denominator_factorization ha hb]
  omega

/-- A carry at the first power below and none at any power above
forces a prime in the reduced denominator of the two block products. -/
theorem carry_dvd_denominator {n m k p : ℕ} (hp : p.Prime)
    (hlo : p ≤ k % p + n % p)
    (hhi : ∀ i : ℕ, 1 ≤ i → k % p^i + m % p^i < p^i) :
    p ∣ ((∏ i ∈ Icc 1 k, (m + i) : ℕ) / (∏ i ∈ Icc 1 k, (n + i) : ℕ) : ℚ).den := by
  rw [block_eq, block_eq, ← Nat.ascFactorial_eq_div, ← Nat.ascFactorial_eq_div]
  apply prime_dvd_denominator (Nat.ascFactorial_pos m k).ne' (Nat.ascFactorial_pos n k).ne' hp
  have hm := (Nat.choose_pos (show k ≤ m + k by omega)).ne'
  have hn := (Nat.choose_pos (show k ≤ n + k by omega)).ne'
  rw [Nat.ascFactorial_eq_factorial_mul_choose, Nat.ascFactorial_eq_factorial_mul_choose,
      Nat.factorization_mul (Nat.factorial_ne_zero k) hm,
      Nat.factorization_mul (Nat.factorial_ne_zero k) hn,
      Finsupp.coe_add, Finsupp.coe_add, Pi.add_apply, Pi.add_apply, add_lt_add_iff_left]
  rw [Nat.factorization_choose' hp (Nat.lt_succ_self _),
      Nat.factorization_choose' hp (Nat.lt_succ_self _)]
  have he : {i ∈ Ico 1 (Nat.log p (m+k) + 1) | p^i ≤ k % p^i + m % p^i} = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hi, hc⟩ := mem_filter.mp hi
    exact (hhi i (mem_Ico.mp hi).1).not_ge hc
  rw [he, card_empty, card_pos]
  have hpk : p ≤ n + k := by
    have := Nat.mod_le k p
    have := Nat.mod_le n p
    omega
  have hl := Nat.log_pos_iff.mpr ⟨hpk, hp.one_lt⟩
  exact ⟨1, mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl, by omega⟩, by simpa using hlo⟩⟩

end Erdos686
