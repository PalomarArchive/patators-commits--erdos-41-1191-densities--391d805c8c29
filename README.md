# Lower Densities of Infinite $B_{2k+1}$ Sets and Sidon / $g$-Golomb Sequences (`Erdős #41`, `#1191`, `#158`)

Machine-checked **Lean 4** (`leanprover/lean4:v4.37.0` / `Mathlib v4.37.0`, **`0 sorry`**, **`0 native_decide`**) formalization of ten theorems on **Erdős Problem #41** (`$500` prize), **Erdős Problem #1191** (`$1,000` prize), and **Erdős Problem #158**, aligned with verbatim definitions (`Erdos41.NtupleCondition`, `IsSidon`, `Erdos158.B2`) from Google DeepMind's [`formal-conjectures`](https://github.com/google-deepmind/formal-conjectures).

- **Companion Preprint (Zenodo, `CC-BY-4.0`):** Aleksei Voskresenskii, *"Upper Bounds, Coupling Laws, and First-Moment Barriers for Lower Densities of Infinite $B_{2k+1}$ Sets and Sidon Sequences (Erdős Problems #41 and #1191)"*, December 2026 — Version DOI [`10.5281/zenodo.25465347`](https://doi.org/10.5281/zenodo.25465347) (Concept DOI [`10.5281/zenodo.25465346`](https://doi.org/10.5281/zenodo.25465346)).

## Main Formalized Theorems (`Challenge.lean` / `Solution.lean`)

1. **`Erdos41.erdos_41.variants.signed_multiset_diff_injective`** (*Global Signed $(p,q)$-Multiset Difference Injectivity*):
   For any $B_{p+q}$ set $A \subseteq \mathbb{N}$ (`NtupleCondition A (p + q)`), the signed difference map $(P, Q) \mapsto \sum P - \sum Q \in \mathbb{Z}$ is strictly injective on disjoint multisets supported in $A$ with $|P| = p$ and $|Q| = q$.
2. **`Erdos41.erdos_41.variants.no_positive_regular_limit_odd`** & **`Erdos41.erdos_41.variants.no_positive_regular_limit`** (*Impossibility of Positive Regular Growth for All Odd $B_{2k+1}$ Sets, `Erdős #41`*):
   For every odd $h = 2k + 1 \ge 3$ ($k \ge 1$) and every $B_{2k+1}$ set $A \subseteq \mathbb{N}$ (in particular, every infinite $B_3$ set in `FormalConjectures/ErdosProblems/41.lean`), if
   $$\lim_{N \to \infty} \frac{|A \cap [1, N]|}{N^{1/h}} = c$$
   exists, then $c = 0$. Proved via an integral-free single-last-variable dyadic shell argument.
3. **`Erdos1191.erdos_1191.variants.golomb_liminf_le`** & **`Erdos1191.erdos_1191.variants.liminf_le_two_div_sqrt_log_two`** (*Sharp Lower-Density Bound for Infinite $g$-Golomb Rulers and Sidon Sets, `Erdős #1191`*):
   For every $g \ge 1$ and every $g$-Golomb ruler $A \subseteq \mathbb{N}$ (and in particular every infinite Sidon set, $g = 1$),
   $$\liminf_{x \to \infty} \frac{|A \cap [1, x]|}{\sqrt{x}}\sqrt{\log x} \;\le\; \frac{2\sqrt{g}}{\sqrt{\log 2}}$$
   (establishing O'Bryant's sharp constant $\frac{2}{\sqrt{\log 2}} \approx 2.402265$ in `ENNReal`).
4. **`Erdos1191.erdos_1191.variants.liminf_le`**, **`Erdos158.erdos_158.variants.isSidon_sharp`**, & **`Erdos158.erdos_158.variants.isSidon'`**:
   Resolves the open `sorry` declaration `erdos_1191.variants.liminf_le` in `FormalConjectures/ErdosProblems/1191.lean` and sharpens `erdos_158.variants.isSidon'` in `FormalConjectures/ErdosProblems/158.lean` to the explicit constant $2 / \sqrt{\log 2}$ (improving $30$ in `PALOMAR-2026-12-15-000008`).
5. **`Erdos1191.erdos_1191.variants.lagrange_sq_polynomial_iff`** (*Unscaled $\mathbb{Q}[X]$ Squared-Polynomial Kernel Equivalence*):
   Proves $\forall P \in \mathbb{Q}[X], \sum_{d=1}^{L-1} r(d) P(d)^2 \le g \sum_{d=1}^{L-1} P(d)^2 \iff \forall 1 \le d \le L - 1, r(d) \le g$.
6. **`Erdos1191.erdos_1191.variants.multi_block_bessel`** (*Multi-Block Sidon Bessel Orthogonality*):
   For pairwise disjoint finite subsets $B_0, \dots, B_{s-1}$ ($|B_i| \ge 2$) of a Sidon set $A \subseteq \mathbb{N}$ with positive difference sets $D_i = \{a - b : a, b \in B_i,\ b < a\} \subseteq D$,
   $$\sum_{i < s} \frac{\left(\sum_{d \in D_i} w_d\right)^2}{\binom{|B_i|}{2}} \;\le\; \sum_{d \in D} w_d^2.$$

## Module Layout (`Erdos41And1191/`)

- `Erdos41And1191/Defs.lean`: Verbatim `formal-conjectures` definitions (`IsSidon`, `Erdos41.NtupleCondition`, `Erdos158.B2`, `IsGolombRuler`).
- `Erdos41And1191/OddRegularGrowth.lean`: Global $(p,q)$-multiset difference injectivity and integral-free proof of regular-growth impossibility for all odd $B_{2k+1}$ sets ($k \ge 1$).
- `Erdos41And1191/GolombLiminf.lean`: Integral-free sliding-window and Abel-summation proof of the sharp $2\sqrt{g}/\sqrt{\log 2}$ lower-density bound for $g$-Golomb rulers and Sidon sets (`1191.lean`, `158.lean`).
- `Erdos41And1191/PolynomAndBessel.lean`: Sidon / $1$-Golomb equivalence, Lagrange $\mathbb{Q}[X]$ extraction, and multi-block Bessel orthogonality.

## Build & Verification

```bash
lake --wfail build Erdos41And1191 Solution
lake build Challenge
```

Every theorem in `Solution.lean` depends exclusively on the standard Lean 4 kernel axioms `[propext, Classical.choice, Quot.sound]`. Submissions to the Palomar Registry are handled via <https://submit.palomar-registry.org/>.
