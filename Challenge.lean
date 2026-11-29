/-
Copyright 2025-2026 The Formal Conjectures Authors.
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

public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Factors
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Finite.Basic

@[expose] public section

abbrev Nat.Composite (n : ℕ) : Prop := 1 < n ∧ ¬n.Prime

namespace SmithNumber

/-- Base-$b$ digit sum of $n$. -/
def digitSum (b n : ℕ) : ℕ :=
  (Nat.digits b n).sum

/-- Total base-$b$ digit sum across the prime factors of $n$ counted with multiplicity. -/
def primeFactorsDigitSum (b n : ℕ) : ℕ :=
  (n.primeFactorsList.map (digitSum b)).sum

/-- Predicate asserting that $n$ is composite and its base-$b$ digit sum ($b \ge 2$) matches
`primeFactorsDigitSum b n`. -/
def IsSmithNumber (b n : ℕ) : Prop :=
  2 ≤ b ∧ n.Composite ∧ digitSum b n = primeFactorsDigitSum b n

/--
**McDaniel's Theorem (1987)**: Infinitely many base-$10$ Smith numbers exist.
-/
theorem mcdaniel_infinitely_many_smith_numbers :
    {n : ℕ | IsSmithNumber 10 n}.Infinite := by
  sorry

end SmithNumber
