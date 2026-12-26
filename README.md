# Two substring weight moments per length determine most binary words up to reversal

[Acharya et al.](https://arxiv.org/pdf/1403.2439#page=24) asked whether the multiset of all substring compositions determines most binary words up to reversal. **The fair-bit full-data answer is known.** The exponential bound follows from [Blanchi, Theorem 1.3](https://hexagonmath.org/pdf/2612.02151v1#page=2). The suffix parity signs of a fair word, ending with the empty suffix, give a uniform monic sign polynomial. Full compositions give its aperiodic autocorrelations by summing the parity signs at each length. Adjacent sign products recover the bits, and reversing the signs in order reverses the word.

For any fixed nondegenerate bias, vanishing ambiguity with full data also follows from [Blanchi, Corollary 1.2 on bounded coefficients](https://lucablanchi.it/ai-math/irreducibility-independent-integer-coefficients.html). Section 1 gives the conditioning argument and its polynomial error bound.

## A smaller record

For every k from 1 through n, take **all** contiguous windows of length k, including repeats. For a window of weight w (number of ones), add w to Aₖ and w² to Bₖ. The record contains just these n pairs of integers.

* For independent bits with any fixed common probability 0 < p < 1 of a one, the probability that **any** other length-n word outside the reversal orbit matches this record is at most exp(−c(p)n) for all sufficiently large n, with c(p) positive.
* For fair bits, the numbers of distinct moment records and full records are both asymptotic to 2^(n−1). The interleavings of [Acharya et al.](https://doi.org/10.1137/140962486) give an exponential lower bound on ambiguity along n = 3t−1.
* On valid binary records a deterministic algorithm lists **all** matching words or declares failure. Its worst-case bit cost is polynomial in n. For each such source the failure probability is at most C(p)/log n for all sufficiently large n.
* For a fixed finite alphabet of iid letters with fixed positive probabilities, record both moments for each singleton and each two-symbol union. The exponential uniqueness conclusion holds for this joint record.

The words `00100111001` and `00110110001` agree in both moments at every length. For windows of length three their histograms in increasing weight order are (0, 6, 2, 1) and (1, 3, 5, 0). The parity sums are −5 and 3. The two moments therefore need not supply the exact autocorrelations used in the known implication.

[Paper](paper.pdf) · [TeX source](paper.tex) · [Review status](STATUS.md) · [Lean check](lean/README.md)

## Related work

[Pattabiraman, Gabrys and Milenkovic](https://arxiv.org/pdf/2003.02121#page=4) already use cumulative weights by length and mirror pairs. [Gupta and Mahdavifar](https://arxiv.org/abs/2201.09955) treat full-data algorithms and codes. [Ye and Elishco](https://arxiv.org/abs/2208.14963) treat prefix and suffix observations. [Fathi's abstract](https://doi.org/10.5281/zenodo.25112025) concerns maximum full-data multiplicity and describes parity, mixed prefix identities and Fourier methods. The comparison is limited to the abstract. For autocorrelations of binary coefficients see [Kogler](https://arxiv.org/abs/2609.26771) and [Blanchi on biased binary polynomials](https://lucablanchi.it/ai-math/biased-random-binary-polynomials.html).

## Lean check

The folder [lean](lean/README.md) contains a Lean 4.19.0 development that uses the core library only. Run `sh lean/build.sh` to check it. It has no `sorry`, no `native_decide`, no added axioms and no unproved hypothesis.

**Theorem 1 is proved in Lean for all real 0 < p < 1.** The bound is geometric and covers the probability of the entire ambiguity event, both for the two moments and for full composition data. The constants are uniform over p in [1/(K+1), K/(K+1)] for each integer K ≥ 1. The alphabet version covers every positive real letter distribution. The paper's abstract and formal-check section describe the earlier version, which covered rational probabilities only. The extension to real probabilities was added later and is in Lean.

The formal proof is the second proof of Theorem 1, written out in Section 8 of the paper. It factors z^(n+1) − 1 modulo 3 and counts prefixes, so it needs neither the irreducibility of cyclotomic polynomials (Section 2) nor the Fourier estimates (Sections 3–4). Those parts of the first proof are checked on paper only.

Also proved in Lean are the mirror sums and the split h = x − y, g = x − y^R, identity (1) and the rows of Section 3, the Section 5 fact that the data fix D, the Section 7 interleavings, the alphabet orientation step and the worked examples.

**On paper only:** the logarithmic rewriting of the geometric rate, the counts of readouts, and all of Theorem 2. [lean/README.md](lean/README.md) compares the formal statement with Theorem 1 line by line.

## Reproduce

Run the following command with Python 3.9 or later and the standard library.

```sh
python3 check.py && python3 statement_check.py
```

The first program groups reversal representatives by direct slicing, tests the ordinary and cyclic identities on tied representatives, checks interleavings, and compares both orientations of the finite decoder output with exhaustive classes through length 12. The second visits every word through length 14, counts windows by translated bit masks, and tests each class against each member's reversal orbit. It also sums exact source masses at p = 1/3.

| n | Ambiguous words by moments | Ambiguous words by full data | Moment records | Full records | Moment ambiguity at p = 1/3 |
|---|---:|---:|---:|---:|---:|
| 8 | 4 | 4 | 135 | 135 | 64 / 3⁸ |
| 11 | 24 | 16 | 1,050 | 1,052 | 1,344 / 3¹¹ |
| 12 | 0 | 0 | 2,080 | 2,080 | 0 |
| 14 | 96 | 48 | 8,232 | 8,244 | 20,608 / 3¹⁴ |

Counts include both orientations. To rebuild the paper with Latin Modern available, run `SOURCE_DATE_EPOCH=1798156800 pdflatex paper.tex` twice.

## Limits

The theorems assume exact observations at all lengths. They give no optimal exponent, finite-length performance recommendation, noise tolerance or efficient encoder. The decoder can decline exceptional inputs even when the answer is unique. For example, the 59-bit all-zero word loses seven edges with a cutoff of five, although its total weight fixes every bit. The failure bound is separate from the exponential ambiguity bound.

The finite decoder in `check.py` uses tables for root finding and Chinese remaindering, tries all local signs, and tests edge compatibility without the asymptotic cutoff. The general polynomial-time algorithm is proved in the paper. Neither program establishes the probability bounds or the bit complexity.

## Authorship and licenses

The author is dIHlHIb. The proofs, programs and text were produced with heavy use of AI systems. Independent AI reviews rederived the proofs of Sections 1–7 and corrected the full-cycle estimate in Section 4. Section 8 was added later together with the Lean development, which was also written with AI systems and verifies only the parts listed above. A later separate AI reading rederived Sections 2–8 and recomputed the steps of Sections 5, 6 and 8 on small cases with its own code. No human expert or journal has reviewed this work.

The real-probability extension is by dIHlHIb, with AI assistance. An independent AI reader compared the added Lean statements with the text. Its Cauchy reals use the same author's MIT-licensed arithmetic from reliability-roots-high-connectivity. All required sources are included.

[MIT for code and CC BY 4.0 for text](LICENSE)
