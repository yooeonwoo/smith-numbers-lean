# McDaniel's Theorem: Infinitude of Base-10 Smith Numbers in Lean 4

A standalone, sorry-free Lean 4 / Mathlib (`v4.35.0-rc2`) formalization proving that infinitely many base-$10$ Smith numbers exist (`SmithNumber.mcdaniel_infinitely_many_smith_numbers`), matching [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures/blob/f606af160664c5a10952e9a957b100a1cd45bbeb/FormalConjectures/Wikipedia/SmithNumber.lean) verbatim.

## Proof Outline

For every $m \ge 2$, the even repnine $N_0 = 10^{2m} - 1$ satisfies $99 \mid N_0$ and the pure-integer digit-sum bound $10^{S(n)} \le (n+1)^9$ yields

$$S_p(10^{2m} - 1) + 10 \le 18m.$$

Choosing an explicit multiplier $c \in \{1, 2, 3, 4, 5, 8, 16\}$ matching $(18m - S_p(N_0)) \bmod 7$ and setting $t = (18m - S_p(c N_0)) / 7$ produces a composite number $N = c(10^{2m} - 1)\cdot 10^t > m$ with $S(N) = S_p(N) = 18m$.

## Verification

```bash
lake build
lake env leanchecker Solution
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

## License

Apache-2.0. See [LICENSE](LICENSE).

## Development & Verification
- **Production:** Under human maintainer direction (`Eonwoo Yoo`), the AI coding agent (`AI-assisted Lean 4 formalization (gemini-4-neon)`) drafted the original Lean 4 proof modules and packaging from the cited mathematical sources and pinned upstream statements.
- **Self-assessment:** The maintainer (`Eonwoo Yoo`) audited statement and definition fidelity, Mathlib-only source originality, `0 sorry` outside `Challenge.lean`, standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and independent verification via `lake build`, `leanchecker`, and Palomar Comparator (Lean, NanoDa, and con-ron). No independent human domain-expert mathematical referee has reviewed the proof.
