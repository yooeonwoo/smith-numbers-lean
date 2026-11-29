/-
Copyright 2026 Eonwoo Yoo.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import SmithNumbers.Defs
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Proof of McDaniel's Theorem (1987): Infinitely Many Base-10 Smith Numbers

We prove that `{n : ℕ | SmithNumber.IsSmithNumber 10 n}` is infinite using a pure
integer-arithmetic proof: for every `m ≥ 2`, `10 ^ (2 * m) - 1` satisfies
`primeFactorsDigitSum 10 (10 ^ (2 * m) - 1) + 10 ≤ 18 * m`, and multiplying by an
explicit factor `c ∈ {1, 2, 3, 4, 5, 8, 16}` and a suitable power `10 ^ t` yields a
base-10 Smith number exceeding any given bound.
-/

namespace SmithNumberProof

open SmithNumber

private theorem primeFactorsDigitSum_of_prime (b : ℕ) {p : ℕ} (hp : p.Prime) :
    primeFactorsDigitSum b p = digitSum b p := by
  rw [primeFactorsDigitSum, Nat.primeFactorsList_prime hp, List.map_singleton, List.sum_singleton]

private lemma digitSum_ten_mul_add (n d : ℕ) (hd : d < 10) :
    digitSum 10 (10 * n + d) = digitSum 10 n + d := by
  unfold digitSum
  by_cases h : n = 0 ∧ d = 0
  · rcases h with ⟨rfl, rfl⟩
    simp
  · have h' : d ≠ 0 ∨ 0 < n := by omega
    have hdig : Nat.digits 10 (d + 10 * n) = d :: Nat.digits 10 n := by
      rcases h' with hd0 | hn0
      · exact Nat.digits_add 10 (by omega) d n hd (Or.inl hd0)
      · exact Nat.digits_add 10 (by omega) d n hd (Or.inr hn0.ne')
    rw [Nat.add_comm (10 * n) d, hdig, List.sum_cons, Nat.add_comm]

private lemma digitSum_of_lt_ten {d : ℕ} (hd : d < 10) :
    digitSum 10 d = d := by
  have := digitSum_ten_mul_add 0 d hd
  simpa [digitSum] using this

private lemma digitSum_mul_ten_pow (n t : ℕ) :
    digitSum 10 (n * 10 ^ t) = digitSum 10 n := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h : n * 10 ^ (t + 1) = 10 * (n * 10 ^ t) + 0 := by ring
    rw [h, digitSum_ten_mul_add _ 0 (by omega), Nat.add_zero, ih]

private lemma digitSum_mul_pow_add (a b k : ℕ) (hb : b < 10 ^ k) :
    digitSum 10 (a * 10 ^ k + b) = digitSum 10 a + digitSum 10 b := by
  induction k generalizing b with
  | zero =>
    have hb0 : b = 0 := by simpa using hb
    subst hb0
    simp [digitSum]
  | succ k ih =>
    have hq : b / 10 < 10 ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 10)]
      simpa [pow_succ] using hb
    have hr : b % 10 < 10 := Nat.mod_lt b (by omega)
    have hb_eq : b = 10 * (b / 10) + b % 10 := (Nat.div_add_mod b 10).symm
    have hLHS : a * 10 ^ (k + 1) + b = 10 * (a * 10 ^ k + b / 10) + b % 10 := by
      calc a * 10 ^ (k + 1) + b
          = a * (10 ^ k * 10) + (10 * (b / 10) + b % 10) := by rw [pow_succ, ← hb_eq]
        _ = 10 * (a * 10 ^ k + b / 10) + b % 10 := by ring
    rw [hLHS, digitSum_ten_mul_add _ _ hr, ih (b / 10) hq]
    conv_rhs => rw [hb_eq, digitSum_ten_mul_add _ _ hr]
    omega

private lemma digitSum_complement_add (k x : ℕ) (hx : x < 10 ^ k) :
    digitSum 10 (10 ^ k - 1 - x) + digitSum 10 x = 9 * k := by
  induction k generalizing x with
  | zero =>
    have hx0 : x = 0 := by simpa using hx
    subst hx0
    simp [digitSum]
  | succ k ih =>
    have hq : x / 10 < 10 ^ k := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 10)]
      simpa [pow_succ] using hx
    have hr : x % 10 < 10 := Nat.mod_lt x (by omega)
    have hx_eq : x = 10 * (x / 10) + x % 10 := (Nat.div_add_mod x 10).symm
    have hcomp : 10 ^ (k + 1) - 1 - x = 10 * (10 ^ k - 1 - x / 10) + (9 - x % 10) := by
      have hpow : 10 ^ (k + 1) = 10 * 10 ^ k := by ring
      omega
    rw [hcomp, digitSum_ten_mul_add _ _ (by omega)]
    conv_lhs => arg 2; rw [hx_eq, digitSum_ten_mul_add _ _ hr]
    have hih := ih (x / 10) hq
    omega

private lemma digitSum_mul_repnine (c k : ℕ) (hc1 : 1 ≤ c) (hck : c ≤ 10 ^ k) :
    digitSum 10 (c * (10 ^ k - 1)) = 9 * k := by
  have hx : c - 1 < 10 ^ k := by omega
  have hpow : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by omega)
  have hdecomp : c * (10 ^ k - 1) = (c - 1) * 10 ^ k + (10 ^ k - 1 - (c - 1)) := by
    zify [hc1, hpow, (show c - 1 ≤ 10 ^ k - 1 by omega)]
    ring
  rw [hdecomp, digitSum_mul_pow_add _ _ k (by omega), Nat.add_comm]
  exact digitSum_complement_add k (c - 1) hx

private lemma primeFactorsDigitSum_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    primeFactorsDigitSum 10 (a * b) =
      primeFactorsDigitSum 10 a + primeFactorsDigitSum 10 b := by
  unfold primeFactorsDigitSum
  have hperm := (Nat.perm_primeFactorsList_mul ha hb).map (digitSum 10)
  rw [hperm.sum_eq, List.map_append, List.sum_append]

private lemma primeFactorsDigitSum_one : primeFactorsDigitSum 10 1 = 0 := by
  simp [primeFactorsDigitSum]

private lemma primeFactorsDigitSum_two : primeFactorsDigitSum 10 2 = 2 := by
  rw [primeFactorsDigitSum_of_prime 10 Nat.prime_two, digitSum_of_lt_ten (by omega)]

private lemma primeFactorsDigitSum_three : primeFactorsDigitSum 10 3 = 3 := by
  rw [primeFactorsDigitSum_of_prime 10 Nat.prime_three, digitSum_of_lt_ten (by omega)]

private lemma primeFactorsDigitSum_five : primeFactorsDigitSum 10 5 = 5 := by
  rw [primeFactorsDigitSum_of_prime 10 Nat.prime_five, digitSum_of_lt_ten (by omega)]

private lemma primeFactorsDigitSum_eleven : primeFactorsDigitSum 10 11 = 2 := by
  rw [primeFactorsDigitSum_of_prime 10 (by decide)]
  have h : 11 = 10 * 1 + 1 := rfl
  rw [h, digitSum_ten_mul_add 1 1 (by omega), digitSum_of_lt_ten (by omega)]

private lemma primeFactorsDigitSum_four : primeFactorsDigitSum 10 4 = 4 := by
  rw [show (4 : ℕ) = 2 * 2 from rfl, primeFactorsDigitSum_mul (by omega) (by omega),
    primeFactorsDigitSum_two]

private lemma primeFactorsDigitSum_eight : primeFactorsDigitSum 10 8 = 6 := by
  rw [show (8 : ℕ) = 4 * 2 from rfl, primeFactorsDigitSum_mul (by omega) (by omega),
    primeFactorsDigitSum_four, primeFactorsDigitSum_two]

private lemma primeFactorsDigitSum_sixteen : primeFactorsDigitSum 10 16 = 8 := by
  rw [show (16 : ℕ) = 8 * 2 from rfl, primeFactorsDigitSum_mul (by omega) (by omega),
    primeFactorsDigitSum_eight, primeFactorsDigitSum_two]

private lemma primeFactorsDigitSum_ten : primeFactorsDigitSum 10 10 = 7 := by
  rw [show (10 : ℕ) = 2 * 5 from rfl, primeFactorsDigitSum_mul (by omega) (by omega),
    primeFactorsDigitSum_two, primeFactorsDigitSum_five]

private lemma primeFactorsDigitSum_99 : primeFactorsDigitSum 10 99 = 8 := by
  rw [show (99 : ℕ) = 3 * (3 * 11) from rfl, primeFactorsDigitSum_mul (by omega) (by omega),
    primeFactorsDigitSum_mul (by omega) (by omega),
    primeFactorsDigitSum_three, primeFactorsDigitSum_eleven]

private lemma primeFactorsDigitSum_mul_ten_pow {n : ℕ} (hn : n ≠ 0) (t : ℕ) :
    primeFactorsDigitSum 10 (n * 10 ^ t) = primeFactorsDigitSum 10 n + 7 * t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h : n * 10 ^ (t + 1) = (n * 10 ^ t) * 10 := by ring
    have hnt : n * 10 ^ t ≠ 0 := by positivity
    rw [h, primeFactorsDigitSum_mul hnt (by omega), primeFactorsDigitSum_ten, ih]
    omega

private lemma pow_digitSum_le_succ_pow_nine (n : ℕ) :
    10 ^ (digitSum 10 n) ≤ (n + 1) ^ 9 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hlt : n < 10
    · rw [digitSum_of_lt_ten hlt]
      interval_cases n <;> norm_num
    · have hq_pos : 1 ≤ n / 10 := by omega
      have hq_lt : n / 10 < n := Nat.div_lt_self (by omega) (by omega)
      have hr : n % 10 < 10 := Nat.mod_lt n (by omega)
      have hn_eq : n = 10 * (n / 10) + n % 10 := (Nat.div_add_mod n 10).symm
      rw [hn_eq, digitSum_ten_mul_add _ _ hr, pow_add]
      have hih := ih (n / 10) hq_lt
      calc 10 ^ digitSum 10 (n / 10) * 10 ^ (n % 10)
          ≤ (n / 10 + 1) ^ 9 * 10 ^ (n % 10) := Nat.mul_le_mul_right _ hih
        _ ≤ (10 * (n / 10) + n % 10 + 1) ^ 9 := by
            set q := n / 10
            set d := n % 10
            by_cases hd9 : d = 9
            · rw [hd9]
              have : (q + 1) ^ 9 * 10 ^ 9 = (10 * q + 9 + 1) ^ 9 := by
                rw [← mul_pow]; ring_nf
              exact this.le
            · have hd8 : d ≤ 8 := by omega
              have hnum : 2 ^ 9 * 10 ^ d ≤ (11 + d) ^ 9 := by
                interval_cases d <;> norm_num
              have hlin : (q + 1) * (11 + d) ≤ 2 * (10 * q + d + 1) := by
                nlinarith
              have hpow9 : (q + 1) ^ 9 * (11 + d) ^ 9 ≤ 2 ^ 9 * (10 * q + d + 1) ^ 9 := by
                calc (q + 1) ^ 9 * (11 + d) ^ 9
                    = ((q + 1) * (11 + d)) ^ 9 := (mul_pow _ _ _).symm
                  _ ≤ (2 * (10 * q + d + 1)) ^ 9 := Nat.pow_le_pow_left hlin 9
                  _ = 2 ^ 9 * (10 * q + d + 1) ^ 9 := mul_pow _ _ _
              have hmul : 2 ^ 9 * ((q + 1) ^ 9 * 10 ^ d) ≤
                  2 ^ 9 * (10 * q + d + 1) ^ 9 := by
                calc 2 ^ 9 * ((q + 1) ^ 9 * 10 ^ d)
                    = (q + 1) ^ 9 * (2 ^ 9 * 10 ^ d) := by ring
                  _ ≤ (q + 1) ^ 9 * (11 + d) ^ 9 := Nat.mul_le_mul_left _ hnum
                  _ ≤ 2 ^ 9 * (10 * q + d + 1) ^ 9 := hpow9
              exact Nat.le_of_mul_le_mul_left hmul (by positivity)

private lemma pow_digitSum_le_pow_nine {n : ℕ} (hn : 2 ≤ n) (hnot : ∀ k, n + 1 ≠ 10 ^ k) :
    10 ^ (digitSum 10 n) ≤ n ^ 9 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hlt : n < 10
    · have hne9 : n ≠ 9 := fun h => hnot 1 (by omega)
      rw [digitSum_of_lt_ten hlt]
      interval_cases n <;> first | contradiction | norm_num
    · have hq_pos : 1 ≤ n / 10 := by omega
      have hq_lt : n / 10 < n := Nat.div_lt_self (by omega) (by omega)
      have hr : n % 10 < 10 := Nat.mod_lt n (by omega)
      have hn_eq : n = 10 * (n / 10) + n % 10 := (Nat.div_add_mod n 10).symm
      rw [hn_eq, digitSum_ten_mul_add _ _ hr, pow_add]
      set q := n / 10
      set d := n % 10
      by_cases hd9 : d = 9
      · rw [hd9]
        by_cases hq1 : q = 1
        · rw [hq1, digitSum_of_lt_ten (by omega)]
          norm_num
        · have hq2 : 2 ≤ q := by omega
          have hqnot : ∀ k, q + 1 ≠ 10 ^ k := by
            intro k hk
            apply hnot (k + 1)
            have : n + 1 = 10 * (q + 1) := by omega
            rw [this, hk, pow_succ']
          have hih := ih q hq_lt hq2 hqnot
          calc 10 ^ digitSum 10 q * 10 ^ 9
              ≤ q ^ 9 * 10 ^ 9 := Nat.mul_le_mul_right _ hih
            _ = (10 * q) ^ 9 := by rw [← mul_pow]; ring_nf
            _ ≤ (10 * q + 9) ^ 9 := Nat.pow_le_pow_left (by omega) 9
      · have hd8 : d ≤ 8 := by omega
        have hqbound := pow_digitSum_le_succ_pow_nine q
        have hnum : 2 ^ 9 * 10 ^ d ≤ (10 + d) ^ 9 := by
          interval_cases d <;> norm_num
        have hlin : (q + 1) * (10 + d) ≤ 2 * (10 * q + d) := by
          nlinarith
        have hpow9 : (q + 1) ^ 9 * (10 + d) ^ 9 ≤ 2 ^ 9 * (10 * q + d) ^ 9 := by
          calc (q + 1) ^ 9 * (10 + d) ^ 9
              = ((q + 1) * (10 + d)) ^ 9 := (mul_pow _ _ _).symm
            _ ≤ (2 * (10 * q + d)) ^ 9 := Nat.pow_le_pow_left hlin 9
            _ = 2 ^ 9 * (10 * q + d) ^ 9 := mul_pow _ _ _
        have hmul : 2 ^ 9 * ((q + 1) ^ 9 * 10 ^ d) ≤ 2 ^ 9 * (10 * q + d) ^ 9 := by
          calc 2 ^ 9 * ((q + 1) ^ 9 * 10 ^ d)
              = (q + 1) ^ 9 * (2 ^ 9 * 10 ^ d) := by ring
            _ ≤ (q + 1) ^ 9 * (10 + d) ^ 9 := Nat.mul_le_mul_left _ hnum
            _ ≤ 2 ^ 9 * (10 * q + d) ^ 9 := hpow9
        have hstep := Nat.le_of_mul_le_mul_left hmul (by positivity : 0 < 2 ^ 9)
        exact le_trans (Nat.mul_le_mul_right _ hqbound) hstep

private lemma three_dvd_ten_pow_sub_one (k : ℕ) : 3 ∣ 10 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow : 1 ≤ 10 ^ k := Nat.one_le_pow k 10 (by omega)
    have hpow2 : 1 ≤ 10 ^ (k + 1) := Nat.one_le_pow (k + 1) 10 (by omega)
    have heq : 10 ^ (k + 1) - 1 = 10 * (10 ^ k - 1) + 9 := by
      zify [hpow, hpow2]
      ring
    rw [heq]
    exact Nat.dvd_add (dvd_mul_of_dvd_right ih 10) (by decide)

private lemma prime_add_one_ne_ten_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    p + 1 ≠ 10 ^ k := by
  intro hk
  have hp3 : 3 ∣ p := by
    have : p = 10 ^ k - 1 := by omega
    rw [this]; exact three_dvd_ten_pow_sub_one k
  have hp_eq : p = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp hp3).symm
  subst hp_eq
  rcases k with _ | _ | k
  · norm_num at hk
  · norm_num at hk
  · have : 100 ≤ 10 ^ (k + 2) := by
      calc 100 = 10 ^ 2 := by norm_num
        _ ≤ 10 ^ (k + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    omega

private lemma pow_list_digitSum_le_prod_pow_nine (l : List ℕ) (hl : ∀ p ∈ l, p.Prime) :
    10 ^ (l.map (digitSum 10)).sum ≤ l.prod ^ 9 := by
  induction l with
  | nil => simp
  | cons p tl ih =>
    simp only [List.map_cons, List.sum_cons, List.prod_cons, pow_add, mul_pow]
    have hp : p.Prime := hl p (by simp)
    have hp_bound : 10 ^ digitSum 10 p ≤ p ^ 9 :=
      pow_digitSum_le_pow_nine hp.two_le (prime_add_one_ne_ten_pow hp)
    have htl_bound := ih (fun q hq => hl q (by simp [hq]))
    exact Nat.mul_le_mul hp_bound htl_bound

private lemma pow_primeFactorsDigitSum_le_pow_nine {n : ℕ} (hn : n ≠ 0) :
    10 ^ (primeFactorsDigitSum 10 n) ≤ n ^ 9 := by
  unfold primeFactorsDigitSum
  have hprod : n.primeFactorsList.prod = n := Nat.prod_primeFactorsList hn
  have hprime : ∀ p ∈ n.primeFactorsList, p.Prime :=
    fun p hp => Nat.prime_of_mem_primeFactorsList hp
  calc 10 ^ (n.primeFactorsList.map (digitSum 10)).sum
      ≤ n.primeFactorsList.prod ^ 9 := pow_list_digitSum_le_prod_pow_nine _ hprime
    _ = n ^ 9 := by rw [hprod]

private lemma dvd_repnine_even (m : ℕ) : 99 ∣ 10 ^ (2 * m) - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hpow : 1 ≤ 10 ^ (2 * m) := Nat.one_le_pow _ 10 (by omega)
    have hpow2 : 1 ≤ 10 ^ (2 * (m + 1)) := Nat.one_le_pow _ 10 (by omega)
    have heq : 10 ^ (2 * (m + 1)) - 1 = 100 * (10 ^ (2 * m) - 1) + 99 := by
      zify [hpow, hpow2]
      ring
    rw [heq]
    exact Nat.dvd_add (dvd_mul_of_dvd_right ih 100) (dvd_refl 99)

private lemma primeFactorsDigitSum_repnine_even_le {m : ℕ} (hm : 2 ≤ m) :
    primeFactorsDigitSum 10 (10 ^ (2 * m) - 1) + 10 ≤ 18 * m := by
  obtain ⟨Q, hQ⟩ := dvd_repnine_even m
  have hN_ge : 9999 ≤ 10 ^ (2 * m) - 1 := by
    have : 10 ^ 4 ≤ 10 ^ (2 * m) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hQ_ne : Q ≠ 0 := by omega
  have hSp : primeFactorsDigitSum 10 (10 ^ (2 * m) - 1) =
      8 + primeFactorsDigitSum 10 Q := by
    rw [hQ, primeFactorsDigitSum_mul (by omega) hQ_ne, primeFactorsDigitSum_99]
  have hQ_bound := pow_primeFactorsDigitSum_le_pow_nine hQ_ne
  have h99_pow : 10 ^ 17 ≤ 99 ^ 9 := by norm_num
  have hpow_lt : 10 ^ (17 + primeFactorsDigitSum 10 Q) < 10 ^ (18 * m) := by
    calc 10 ^ (17 + primeFactorsDigitSum 10 Q)
        = 10 ^ 17 * 10 ^ primeFactorsDigitSum 10 Q := pow_add _ _ _
      _ ≤ 99 ^ 9 * 10 ^ primeFactorsDigitSum 10 Q := Nat.mul_le_mul_right _ h99_pow
      _ ≤ 99 ^ 9 * Q ^ 9 := Nat.mul_le_mul_left _ hQ_bound
      _ = (99 * Q) ^ 9 := (mul_pow _ _ _).symm
      _ = (10 ^ (2 * m) - 1) ^ 9 := by rw [← hQ]
      _ < (10 ^ (2 * m)) ^ 9 := Nat.pow_lt_pow_left (by omega) (by omega)
      _ = 10 ^ (18 * m) := by rw [← pow_mul]; ring_nf
  have hlt : 17 + primeFactorsDigitSum 10 Q < 18 * m :=
    (Nat.pow_lt_pow_iff_right (by omega : 1 < 10)).mp hpow_lt
  omega

private lemma exists_multiplier (r : ℕ) (hr : r < 7) :
    ∃ c : ℕ, 1 ≤ c ∧ c ≤ 16 ∧ primeFactorsDigitSum 10 c ≤ 8 ∧
      primeFactorsDigitSum 10 c % 7 = r := by
  interval_cases r
  · exact ⟨1, by omega, by omega, by rw [primeFactorsDigitSum_one]; omega,
      by rw [primeFactorsDigitSum_one]⟩
  · exact ⟨16, by omega, by omega, by rw [primeFactorsDigitSum_sixteen],
      by rw [primeFactorsDigitSum_sixteen]⟩
  · exact ⟨2, by omega, by omega, by rw [primeFactorsDigitSum_two]; omega,
      by rw [primeFactorsDigitSum_two]⟩
  · exact ⟨3, by omega, by omega, by rw [primeFactorsDigitSum_three]; omega,
      by rw [primeFactorsDigitSum_three]⟩
  · exact ⟨4, by omega, by omega, by rw [primeFactorsDigitSum_four]; omega,
      by rw [primeFactorsDigitSum_four]⟩
  · exact ⟨5, by omega, by omega, by rw [primeFactorsDigitSum_five]; omega,
      by rw [primeFactorsDigitSum_five]⟩
  · exact ⟨8, by omega, by omega, by rw [primeFactorsDigitSum_eight]; omega,
      by rw [primeFactorsDigitSum_eight]⟩

private lemma exists_smith_number_gt (B : ℕ) :
    ∃ n : ℕ, IsSmithNumber 10 n ∧ B < n := by
  set m := max (B + 2) 2
  have hm : 2 ≤ m := le_max_right _ _
  have hBm : B + 2 ≤ m := le_max_left _ _
  set N0 := 10 ^ (2 * m) - 1
  have hSp0 : primeFactorsDigitSum 10 N0 + 10 ≤ 18 * m :=
    primeFactorsDigitSum_repnine_even_le hm
  have hN0_ge : 9999 ≤ N0 := by
    have : 10 ^ 4 ≤ 10 ^ (2 * m) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  set r := (18 * m - primeFactorsDigitSum 10 N0) % 7
  obtain ⟨c, hc1, hc16, hSpc_le, hSpc_mod⟩ := exists_multiplier r (Nat.mod_lt _ (by omega))
  set M := c * N0
  have hM_ne : M ≠ 0 := by positivity
  have hSpM : primeFactorsDigitSum 10 M =
      primeFactorsDigitSum 10 c + primeFactorsDigitSum 10 N0 :=
    primeFactorsDigitSum_mul (by omega) (by omega)
  have hSpM_le : primeFactorsDigitSum 10 M ≤ 18 * m := by omega
  have hdiv7 : 7 ∣ (18 * m - primeFactorsDigitSum 10 M) := by omega
  set t := (18 * m - primeFactorsDigitSum 10 M) / 7
  have ht : 7 * t = 18 * m - primeFactorsDigitSum 10 M := by omega
  set N := M * 10 ^ t
  have hN_ge_N0 : N0 ≤ N := by
    have h1 : 1 ≤ c * 10 ^ t := Nat.mul_pos hc1 (by positivity)
    calc N0 = N0 * 1 := (Nat.mul_one _).symm
      _ ≤ N0 * (c * 10 ^ t) := Nat.mul_le_mul_left _ h1
      _ = N := by dsimp [N, M]; ring
  refine ⟨N, ⟨by omega, ?_, ?_⟩, ?_⟩
  · refine ⟨by omega, ?_⟩
    intro hprime
    have h99 : 99 ∣ N := by
      have h1 : 99 ∣ N0 := dvd_repnine_even m
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h1 c) (10 ^ t)
    have h3 : 3 ∣ N := dvd_trans (by decide : 3 ∣ 99) h99
    have hNeq3 : N = 3 := ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hprime).mp h3).symm
    omega
  · have hc_le_pow : c ≤ 10 ^ (2 * m) := by
      have : 10 ^ 4 ≤ 10 ^ (2 * m) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hdig : digitSum 10 N = 18 * m := by
      rw [show N = M * 10 ^ t from rfl, digitSum_mul_ten_pow,
        show M = c * (10 ^ (2 * m) - 1) from rfl, digitSum_mul_repnine c (2 * m) hc1 hc_le_pow]
      ring
    have hpf : primeFactorsDigitSum 10 N = 18 * m := by
      rw [show N = M * 10 ^ t from rfl, primeFactorsDigitSum_mul_ten_pow hM_ne t, ht]
      omega
    rw [hdig, hpf]
  · have hpow_ge : m < 10 ^ (2 * m) := by
      have h1 : m < 2 ^ m := Nat.lt_two_pow_self
      have h2 : 2 ^ m ≤ 10 ^ m := Nat.pow_le_pow_left (by omega) m
      have h3 : 10 ^ m ≤ 10 ^ (2 * m) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    omega

end SmithNumberProof

public theorem SmithNumberProof.mcdaniel_infinitely_many_smith_numbers_proof :
    {n : ℕ | SmithNumber.IsSmithNumber 10 n}.Infinite :=
  Set.infinite_of_forall_exists_gt SmithNumberProof.exists_smith_number_gt
