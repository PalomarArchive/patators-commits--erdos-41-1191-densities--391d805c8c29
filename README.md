# Lower Densities of Infinite $B_3$ / $B_{2k+1}$ Sets and Sidon / $g$-Golomb Sequences (`Erdős #41`, `#1191`, `#158`)

Machine-checked **Lean 4** (`leanprover/lean4:v4.37.0` / `Mathlib v4.37.0`, **`0 sorry`**, **`0 native_decide`**) formalization of nine research theorems on **Erdős Problem #41** (`$500` prize), **Erdős Problem #1191** (`$1,000` prize), and **Erdős Problem #158**, aligned with verbatim definitions (`Erdos41.NtupleCondition`, `IsSidon`) from Google DeepMind's [`formal-conjectures`](https://github.com/google-deepmind/formal-conjectures).

- **Companion Preprint (Zenodo, `CC-BY-4.0`):** Aleksei Voskresenskii, *"Upper Bounds, Coupling Laws, and First-Moment Barriers for Lower Densities of Infinite $B_{2k+1}$ Sets and Sidon Sequences (Erdős Problems #41 and #1191)"*, December 2026 — Version DOI [`10.5281/zenodo.25465347`](https://doi.org/10.5281/zenodo.25465347) (Concept DOI [`10.5281/zenodo.25465346`](https://doi.org/10.5281/zenodo.25465346)).

## Main Formalized Theorems (`Challenge.lean` / `Solution.lean`)

1. **`Erdos41.erdos_41.variants.liminf_lt_53_div_46`** & **`Erdos41.erdos_41.variants.ennreal_liminf_lt_53_div_46`** (*Unconditional Variational Upper Bound $< 53/46$ on Infinite $B_3$ Lower Density, `Erdős #41`, Theorem 2*):
   For every infinite $B_3$ set $A \subseteq \mathbb{N}$ (`NtupleCondition A 3`),
   $$\liminf_{N \to \infty} \frac{|A \cap [1, N]|}{N^{1/3}} \;<\; \frac{53}{46} \;\approx\; 1.152174,$$
   proved unconditionally in both the verbatim `ℝ` signature of `FormalConjectures/ErdosProblems/41.lean` (accompanied by explicit `IsBoundedUnder (· ≤ ·)` and `IsBoundedUnder (· ≥ ·)` verification in `B3Liminf53Div46.lean`) and in `CompleteLattice ENNReal`, breaking below the Green finite-$B_3$ ceiling $(4/\pi)^{1/3} \approx 1.08385$ is open while breaking below $6^{1/3} \approx 1.8171$ and the symmetric $(2,1)$ threshold $3^{1/3} \approx 1.44225$ down to $< 53/46$.
2. **`Erdos41.erdos_41.variants.no_positive_regular_limit_odd`** & **`Erdos41.erdos_41.variants.no_positive_regular_limit`** (*Impossibility of Positive Regular Growth for All Odd $B_{2k+1}$ Sets, `Erdős #41`, Theorem 1(b)*):
   For every odd $h = 2k + 1 \ge 3$ ($k \ge 1$) and every $B_{2k+1}$ set $A \subseteq \mathbb{N}$ (in particular, every infinite $B_3$ set in `FormalConjectures/ErdosProblems/41.lean`), if
   $$\lim_{N \to \infty} \frac{|A \cap [1, N]|}{N^{1/h}} = c$$
   exists, then $c = 0$. Proved via an integral-free single-last-variable dyadic shell argument.
3. **`Erdos1191.erdos_1191.variants.golomb_liminf_le`** & **`Erdos1191.erdos_1191.variants.liminf_le_two_div_sqrt_log_two`** (*O'Bryant's Explicit Lower-Density Upper Bound for Infinite $g$-Golomb Rulers and Sidon Sets, `Erdős #1191`, Proposition 2*):
   For every $g \ge 1$ and every $g$-Golomb ruler $A \subseteq \mathbb{N}$ (and in particular every infinite Sidon set, $g = 1$),
   $$\liminf_{x \to \infty} \frac{|A \cap [1, x]|}{\sqrt{x}}\sqrt{\log x} \;\le\; \frac{2\sqrt{g}}{\sqrt{\log 2}}$$
   (establishing O'Bryant's explicit upper bound $\frac{2}{\sqrt{\log 2}} \approx 2.402265$ in `ENNReal`).
4. **`Erdos1191.erdos_1191.variants.liminf_le`**, **`Erdos158.erdos_158.variants.isSidon_two_div_sqrt_log_two`**, & **`Erdos158.erdos_158.variants.isSidon'`**:
   Resolves the open `sorry` declaration `erdos_1191.variants.liminf_le` in `FormalConjectures/ErdosProblems/1191.lean` and establishes the explicit constant $2 / \sqrt{\log 2}$ for `erdos_158.variants.isSidon'` in `FormalConjectures/ErdosProblems/158.lean` (improving constant $30$ in `PALOMAR-2026-12-15-000008`).

## Module Layout (`Erdos41And1191/`)

- `Erdos41And1191/Defs.lean`: Verbatim `formal-conjectures` definitions (`IsSidon`, `Erdos41.NtupleCondition`, `Erdos158.B2`, `IsGolombRuler`).
- `Erdos41And1191/B3Kernel.lean`: Asymmetric $(2,1)$ harmonic penalty $P_\lambda$ at $\lambda = 64/169$, continuous decreasing profile $f_\lambda$, $C^1$-convexity and negative increasing derivative of $H_\lambda(d) = d^{-2/3} F_\lambda(d^{-1/3})$, supporting tangent inequality, and discrete Riemann-sum transfer.
- `Erdos41And1191/B3CertData.lean`: Pure-rational (`norm_num` / `linarith`, `0 native_decide`) certificate bounding `K_shell_val` (`402` shells) and `J_shell_rat` (`135 × 20` box shells) and verifying the strict variational budget margin at $c_2 = 144/125 < 11521/10000 < 53/46$.
- `Erdos41And1191/B3Liminf53Div46.lean`: Clean-set elimination of $0 \in A$ and $x + y = z$ triples, joint $(2,1)$ harmonic budget, finite-$R$ $O(1)$-error shell transfer with `H_opt_deriv` cancellation, and proofs of `liminf_lt_53_div_46` and `ennreal_liminf_lt_53_div_46`.
- `Erdos41And1191/OddRegularGrowth.lean`: Global $(p,q)$-multiset difference injectivity and integral-free proof of regular-growth impossibility for all odd $B_{2k+1}$ sets ($k \ge 1$).
- `Erdos41And1191/GolombLiminf.lean`: Integral-free sliding-window and Abel-summation proof of O'Bryant's $2\sqrt{g}/\sqrt{\log 2}$ lower-density upper bound for $g$-Golomb rulers and Sidon sets (`1191.lean`, `158.lean`).
- `Erdos41And1191/PolynomAndBessel.lean`: Sidon / $1$-Golomb equivalence plus supporting polynomial and Bessel lemmas from Sections 4.2–4.3 of the companion paper.

## Build & Verification

```bash
lake --wfail build Erdos41And1191 Solution
lake build Challenge
```

Every theorem in `Solution.lean` depends exclusively on the standard Lean 4 kernel axioms `[propext, Classical.choice, Quot.sound]`. Submissions to the Palomar Registry are handled via <https://submit.palomar-registry.org/>.
