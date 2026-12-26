# Review status

**Two substring weight moments per length determine most binary words up to reversal.** The informal proof covers every fixed iid Bernoulli bias strictly between zero and one. For large lengths the probability of any competing reversal orbit is exponentially small. The fixed-alphabet extension uses singleton and pair indicators. On valid inputs the binary decoder returns an exact list or failure in polynomial bit time. Its failure probability is at most C(p)/log n for large n.

## Prior work

[Blanchi, Theorem 1.3](https://hexagonmath.org/pdf/2612.02151v1#page=2) gives a known answer to the uniform full-composition question of [Acharya et al.](https://arxiv.org/pdf/1403.2439#page=24). For fixed bias, the weaker vanishing full-data conclusion also follows from [Blanchi, Corollary 1.2](https://lucablanchi.it/ai-math/irreducibility-independent-integer-coefficients.html). These Blanchi results are AI-produced preprints. Earlier work covers [first moments and mirror sums](https://arxiv.org/pdf/2003.02121#page=4) and [full-data algorithms](https://arxiv.org/abs/2201.09955). The comparison with [Fathi on maximum multiplicity](https://doi.org/10.5281/zenodo.25112025) uses the abstract only. No priority is claimed for every lemma.

## Paper proofs

Two independent AI readings rederived the proofs of Sections 1–7. The first reading corrected the full-cycle estimate of Section 4 to 4r/N. It also fixed the scope of Section 7 and the common-zero rule of Section 2. The second reading found no further gap. The programs agree with each other on all shared lengths. The finite table decoder through length 12 tests both orientations. The programs do not verify the general running time or the asymptotic probability bounds. Section 8, a second proof of Theorem 1, was added after these readings. It is the proof formalized in Lean. A third, separate AI reading then rederived Sections 2–8, recomputed the steps of Sections 5, 6 and 8 on small cases with its own code, and found no gap.

## Lean

The folder [lean](lean/README.md) contains a Lean 4.19.0 development using the core library only. It has no `sorry`, no `native_decide`, no added axioms and no unproved hypothesis. `sh lean/build.sh` checks it.

The paper's abstract and formal-check section describe the earlier version, which covered rational probabilities only. The extension to real probabilities was added later and is in Lean.

**Proved in Lean:**
* **Theorem 1 for real 0 < p < 1**, with constants uniform over p in [1/(K+1), K/(K+1)] for each integer K ≥ 1. The same bound holds for ambiguity with full data.
* The fixed-alphabet version, for all positive real letter probabilities summing to one. The probability bound carries the alphabet-size-squared factor.
* The definitions, and the fact that full data determine both moments.
* The mirror sums, the antisymmetric ternary split, and the exact reformulation of equal moments.
* Identity (1), the rows of Section 3, and the cyclic product hg ≡ 0 mod z^(n+1) − 1.
* The ingredients of Section 8: factorization modulo 3, the number of divisor pairs, prefix injection, and the two bounds for one pair.
* The fact that the data fix D (Section 5).
* The Section 7 interleaving for every separator length.
* The alphabet orientation step.
* The length-8 and length-11 examples.

**On paper only:**
* Writing the geometric bound with natural logarithms and exponentials.
* The first proof of Theorem 1: the cyclotomic split of Section 2 and the estimates of Sections 3–4. The formal proof does not use them.
* All of Theorem 2 (Sections 5–6: algorithm, bit cost, failure probability).
* The counts of readouts, and the lower bound on the number of ambiguous words in Section 7.
* The full-data remarks of Section 1.

The new modules RealMass, RealBinary and RealAlphabet prove a transfer inequality, a uniform bound on lists of ambiguous words and the bound on the full event over Cauchy reals. The strengthened alphabet_uniform lemma keeps the constants independent of the rounding denominator. The new proofs are by dIHlHIb, AI-assisted. An independent AI reader compared the added Lean statements with the text. They reuse the same author's MIT-licensed core arithmetic. The proofs, programs and text were produced with heavy use of AI systems. No human expert or journal has reviewed this work.
