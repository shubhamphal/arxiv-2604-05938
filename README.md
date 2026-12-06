# Heavy-Tailed Probabilistic Well-Posedness and Sharp Critical Moments for Periodic Cubic and Fractional Nonlinear Wave Equations (arXiv:2604.05938)

This repository contains a self-contained Lean 4 (`v4.35.0-rc2` / Mathlib) formalization and companion AMS LaTeX paper (`paper/arxiv_2604_05938.{tex,pdf}`) resolving open conjectures and moment questions from [arXiv:2604.05938](https://arxiv.org/abs/2604.05938) (*Numerical study of probabilistic well-posedness of one dimensional fractional nonlinear wave equations*, by Wandrille Ruffenach and Nikolay Tzvetkov, 2026).

## Mathematical Summary

On the unit torus $\mathbb{T}^d = (\mathbb{R}/\mathbb{Z})^d$, consider the periodic cubic defocusing fractional nonlinear wave equation $\partial_t^2 u + D_x^{2\beta} u + u^3 = 0$ with Euclidean-ball truncated random Fourier initial data $(u_{0, N}^\omega, v_{0, N}^\omega)$ of regularity exponent $\alpha \in (d/2, d/2 + \beta)$ whose independent Hermitian real and imaginary Fourier coordinates follow a Borel probability law $\theta$ on $\mathbb{R}$. Ruffenach and Tzvetkov conjectured that sub-Gaussianity of $\theta$ can be replaced by the sole hypothesis that $\theta$ is centered with finite variance both for global three-dimensional probabilistic well-posedness at $\beta = 1$ (Conjecture 1.5, $\alpha \in (3/2, 2)$, $s \in (0, \alpha - 3/2)$) and for global energy-subcritical ($\beta \in (1/4, 1/2)$) and local energy-supercritical ($\beta \in (0, 1/4)$) one-dimensional probabilistic well-posedness (Conjecture 1.7, $\alpha \in (1/2, 1 - \beta)$, $s \in (0, \alpha - 1/2)$), and asked in Section 3 how many moments of $\theta$ are required and whether global well-posedness survives heavy-tailed energy fluctuations.

In [`Arxiv260405938.lean`](Arxiv260405938.lean) (22 exported theorems and 39 public definitions, relying solely on the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`), we prove:

1. **Heavy-Tailed Spacetime Free Waves and Harmonic-Analysis Foundations (Theorem 1.1, Section 2)**: Exact moment and non-sub-Gaussianity properties of the unit-variance Student-$t_3$ law and symmetric Pareto laws (`studentT3Law_properties`, `#L448`; `paretoLaw_properties`, `#L501`), Kolmogorov product realization of Hermitian i.i.d. data (`exists_hermitianIIDRandomData`, `#L558`), periodic Holder-to-Sobolev embedding $C^{0, \eta}(\mathbb{T}^d) \hookrightarrow H^s(\mathbb{T}^d)$ (`holder_embeds_sobolev`, `#L1337`), and unified critical Sobolev embedding $H^\beta(\mathbb{T}^d) \hookrightarrow L^6(\mathbb{T}^d)$ for $\beta \ge d/3$ (`periodic_sobolev_L6_all_dim`, `#L1448`). Via frequency-dependent spike/drift/bulk truncation with exact Rosenthal block-multiplicity cancellation and anisotropic spacetime Sobolev estimates, centered $L^p$ free fractional waves converge almost surely in $C^0_{\mathrm{loc}}(\mathbb{R}, C^{0, \eta}(\mathbb{T}^d) \cap H^s(\mathbb{T}^d))$ with $O((1 + |t|)^\delta)$ growth for all $p \in [1, 2]$ and $s, \eta < \alpha - d/p$ (`heavyTail_freeWave_holder_sobolev_convergence`, `#L2474`), and finite-variance randomizations of arbitrary deterministic data in $H^s(\mathbb{T}^d) \times H^{s - \beta}(\mathbb{T}^d)$ ($s > 0$) converge almost surely in $L^\infty$ and $H^s$ (`general_Hs_randomization_freeWave_convergence`, `#L2495`).
2. **Unconditional Global Resolution of Conjecture 1.5 and Infinite-Variance Extension (Theorem 1.2, Section 4)**: Global $C^\infty$ Cauchy theory (`cubicWave3D_global_smooth_cauchy`, `#L4110`) and time-derivative-free modified-energy Da Prato--Debussche globalization and distributional uniqueness on $\mathbb{R} \times \mathbb{T}^3$ (`cubicWave3D_daPrato_debussche_global`, `#L4131`), resolving Conjecture 1.5 and Section 3 Question 2 unconditionally for all centered finite-variance laws (`conjecture_1_5_heavyTail_3d_global`, `#L6737`), extending down into the infinite-variance window $p \in (3/(\alpha - s), 2]$ (`conjecture_1_5_infiniteVariance_3d_global`, `#L6645`), instantiating to the non-sub-Gaussian Student-$t_3$ law (`studentT3_conjecture_1_5_global`, `#L6778`), and removing sub-Gaussianity for arbitrary deterministic $(c_0, c_1) \in H^s(\mathbb{T}^3) \times H^{s - 1}(\mathbb{T}^3)$ across all $s > 0$ (`burq_tzvetkov_general_Hs_finiteVariance_global`, `#L6815`).
3. **Periodic Fractional Sine Propagator and One-Dimensional Conjecture 1.7 (Theorem 1.3, Sections 4--5)**: Global one-dimensional smooth and Da Prato--Debussche theory across $\beta \in [1/3, 1)$ (`fractionalWave1D_subcritical_global`, `#L4169`), resolving Conjecture 1.7 Item 1 globally for all $\beta \in [1/3, 1/2)$ and $p \in (1/(\alpha - s), 2]$ (`conjecture_1_7_subcritical_1d_global`, `#L6982`); scale-invariant periodic fractional sine kernel bound $\|K_{\beta, t}\|_{L^1(\mathbb{T})} \le C_\beta |t|$ for all $\beta \in (0, 1)$ (`fractionalSinePropagator_uniform_L1_and_holder`, `#L6221`) and local $C^{0, \eta}(\mathbb{T})$ contraction with $+\beta$ remainder smoothing (`fractionalWave1D_all_beta_local_holder`, `#L6241`), resolving Conjecture 1.7 Item 2 across all energy-supercritical $0 < \beta < 1/4$, critical $\beta = 1/4$, and full $\beta \in (0, 1/2)$ (`conjecture_1_7_supercritical_and_all_beta_1d_local`, `#L7079`), plus Student-$t_3$ and Pareto-$2$ benchmark instantiations at $(\beta, \alpha, s) \in \{(1/3, 3/5, 1/30), (1/8, 3/5, 1/30)\}$ where $p_* = 30/17$ (`studentT3_conjecture_1_7_1d`, `#L7188`). Extending local solutions to global time on the remaining subcritical sub-window $1/4 < \beta < 1/3$ remains open (Remark 1.5).
4. **Sharp Critical Moment $p_*(\alpha, s, d) = d/(\alpha - s)$ and Necessity of Centering (Theorem 1.4, Section 3.3)**: Almost sure divergence of symmetric Pareto truncated Sobolev norms at $p = p_*(\alpha, s, d) \in (1, 2)$ despite finiteness of all moments $q < p_*$ (`criticalMoment_pareto_divergence`, `#L2539`), exact equivalence $p \ge 2$ for uniform three-dimensional well-posedness across all $(\alpha, s)$ (`uniform_moment_iff_finite_variance_3d`, `#L6915`), and almost sure $L^3(\mathbb{T}^3)$ blow-up for non-centered finite-variance data across $\alpha \in (3/2, 2)$ (`noncentered_L3_blowup_three_dim`, `#L2609`).

## Repository Layout

- `Arxiv260405938.lean` -- Complete, self-contained, `sorry`-free Lean 4 library proving all 22 main theorems.
- `Challenge.lean`, `Solution.lean`, `comparator.json`, `scripts/verify-comparator.sh` -- Independent kernel verification harness for [`lean4lean` / `comparator`](https://github.com/leanprover/comparator).
- `paper/arxiv_2604_05938.tex`, `paper/arxiv_2604_05938.pdf` -- Companion AMS LaTeX article with complete proofs, quantitative tables, and verification ledger.
- `formalization.yaml` -- Machine-validated [Palomar Registry](https://submit.palomar-registry.org/) `v0.4` metadata record.
- `lakefile.toml`, `lake-manifest.json`, `lean-toolchain`, `docbuild/` -- Pinned `leanprover/lean4:v4.35.0-rc2` and Mathlib `v4.35.0-rc2` build and documentation configuration.
- `scripts/check-lean-sources.py`, `scripts/validate-formalization.rb`, `test/validate_formalization_test.rb`, `.github/workflows/` -- Automated source hygiene, metadata validation, and CI workflows.

## Building and Verification

```bash
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
bundle exec ruby scripts/validate-formalization.rb formalization.yaml
bundle exec ruby -Itest test/validate_formalization_test.rb
```

To register or inspect metadata compatibility, visit <https://submit.palomar-registry.org/>.

## Authors and License

Authored by Shubham Milind Phal and Gemini (Google DeepMind). Released under the [Apache License 2.0](LICENSE).
