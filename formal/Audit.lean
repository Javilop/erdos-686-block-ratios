module
public import Construction
public import Choices
public section

/- The explicit public statements are independent of proof bodies. -/
set_option autoImplicit false
open Finset
namespace Interfaces

theorem carry_transfer {n k r : ℕ} (hr : 0 < r) (hk : r ≤ 2*n → r ∣ k)
    (hc : r ≤ k % r + n % r) : r ≤ k % r + (k + 2*n) % r :=
  Erdos686.carry_transfer hr hk hc

theorem choose_dvd {n k : ℕ} (hk : ∀ r : ℕ, 0 < r → r ≤ 2*n → r ∣ k) :
    (n + k).choose k ∣ (k + 2*n + k).choose k :=
  Erdos686.choose_dvd hk

theorem construction {n k : ℕ} (hk : ∀ r : ℕ, 0 < r → r ≤ 2*n → r ∣ k) :
    (n + k).factorial / n.factorial ∣
      (2*k + 2*n).factorial / (k + 2*n).factorial :=
  Erdos686.construction hk

theorem block_eq (n k : ℕ) :
    (∏ i ∈ Icc 1 k, (n + i)) = (n + k).factorial / n.factorial :=
  Erdos686.block_eq n k

theorem lcm_construction (n : ℕ) (hn : 1 ≤ n) :
    let k := (Icc 1 (2*n)).lcm id
    let m := k + 2*n
    2 ≤ k ∧ n + k ≤ m ∧ (∏ i ∈ Icc 1 k, (n + i)) ∣ (∏ i ∈ Icc 1 k, (m + i)) :=
  Erdos686.lcm_construction n hn

theorem lcm_witness (n : ℕ) (hn : 1 ≤ n) :
    let k := (Icc 1 (2*n)).lcm id
    let m := k + 2*n
    2 ≤ k ∧ n + k ≤ m ∧ ∃ N : ℕ, 2 ≤ N ∧
      (N : ℚ) = (∏ i ∈ Icc 1 k, (m + i) : ℕ) / (∏ i ∈ Icc 1 k, (n + i) : ℕ) :=
  Erdos686.lcm_witness n hn

theorem denominator_factorization {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (p : ℕ) :
    ((a : ℚ) / b).den.factorization p = b.factorization p - a.factorization p :=
  Erdos686.denominator_factorization ha hb p

theorem prime_dvd_denominator {a b p : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (hp : p.Prime)
    (h : a.factorization p < b.factorization p) : p ∣ ((a : ℚ) / b).den :=
  Erdos686.prime_dvd_denominator ha hb hp h

theorem carry_dvd_denominator {n m k p : ℕ} (hp : p.Prime)
    (hlo : p ≤ k % p + n % p)
    (hhi : ∀ i : ℕ, 1 ≤ i → k % p^i + m % p^i < p^i) :
    p ∣ ((∏ i ∈ Icc 1 k, (m + i) : ℕ) / (∏ i ∈ Icc 1 k, (n + i) : ℕ) : ℚ).den :=
  Erdos686.carry_dvd_denominator hp hlo hhi

theorem two_choices {b : ℝ} (hb : 1 ≤ b) (z : ℝ) :
    ∃ x : ℝ, (x = 1 / (8 * b) ∨ x = 3 / (8 * b)) ∧
      1 / (8 * b) ≤ x ∧ 0 < Int.fract (b * x + z) ∧
      x + Int.fract (b * x + z) < 1 :=
  Erdos686.two_choices hb z

theorem two_choices_with_carry {b : ℝ} (hb : 1 ≤ b) (z : ℝ) {a : ℤ} {t : ℝ}
    (ht : (a : ℝ) - 1 / (16 * b) < t) (ht' : t < (a : ℝ)) :
    ∃ x : ℝ, (x = 1 / (8 * b) ∨ x = 3 / (8 * b)) ∧
      1 < x + Int.fract t ∧ 0 < Int.fract (b * x + z) ∧
      x + Int.fract (b * x + z) < 1 :=
  Erdos686.two_choices_with_carry hb z ht ht'

end Interfaces

#print axioms Erdos686.carry_transfer
#print axioms Erdos686.choose_dvd
#print axioms Erdos686.construction
#print axioms Erdos686.block_eq
#print axioms Erdos686.lcm_construction
#print axioms Erdos686.lcm_witness
#print axioms Erdos686.denominator_factorization
#print axioms Erdos686.prime_dvd_denominator
#print axioms Erdos686.carry_dvd_denominator
#print axioms Erdos686.two_choices
#print axioms Erdos686.two_choices_with_carry
