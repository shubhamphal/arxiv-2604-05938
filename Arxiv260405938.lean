module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.ODE.PicardLindelof
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Probability.BorelCantelli
public import Mathlib.Probability.ProductMeasure

@[expose] public section

namespace Arxiv260405938

/-- Unit-period `ℤ^d`-periodicity of a real-valued function on `ℝ^d`, representing a function on
the flat torus `𝕋^d = (ℝ / ℤ)^d`. -/
def IsPeriodic (d : ℕ) (v : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ x : Fin d → ℝ, ∀ m : Fin d → ℤ, v (fun j => x j + (m j : ℝ)) = v x

/-- Fundamental domain `[0, 1)^d` of the torus `𝕋^d = (ℝ / ℤ)^d`. -/
def UnitCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ (fun _ : Fin d => Set.Ico (0 : ℝ) 1)

/-- Japanese bracket `⟨n⟩ = √((2π |n|)^2 + 1)` on `ℤ^d`. -/
noncomputable def japaneseBracket {d : ℕ} (n : Fin d → ℤ) : ℝ :=
  Real.sqrt ((2 * Real.pi) ^ 2 * (∑ j : Fin d, (n j : ℝ) ^ 2) + 1)

/-- Fractional dispersion frequency `|2π n|^β` on `ℤ^d` (vanishing at `n = 0`). -/
noncomputable def fractionalFreq {d : ℕ} (β : ℝ) (n : Fin d → ℤ) : ℝ :=
  if n = 0 then 0 else (2 * Real.pi * Real.sqrt (∑ j : Fin d, (n j : ℝ) ^ 2)) ^ β

/-- Periodic Fourier coefficient `v̂_n = ∫_{[0, 1)^d} v(x) e^{-2π i n · x} dx` for `n ∈ ℤ^d`. -/
noncomputable def fourierCoeff {d : ℕ} (v : (Fin d → ℝ) → ℝ) (n : Fin d → ℤ) : ℂ :=
  ∫ x in UnitCube d,
    (v x : ℂ) * Complex.exp
      (-(2 * (Real.pi : ℂ) * Complex.I * ∑ j : Fin d, (n j : ℂ) * (x j : ℂ)))

/-- Membership in the periodic Sobolev space `H^s(𝕋^d)` (`s ≥ 0`). -/
def InPeriodicSobolev (d : ℕ) (s : ℝ) (v : (Fin d → ℝ) → ℝ) : Prop :=
  IsPeriodic d v ∧
    MeasureTheory.MemLp v 2 (MeasureTheory.volume.restrict (UnitCube d)) ∧
    Summable (fun n : Fin d → ℤ => japaneseBracket n ^ (2 * s) * ‖fourierCoeff v n‖ ^ 2)

/-- Periodic Sobolev norm `‖v‖_{H^s(𝕋^d)} = (∑_{n ∈ ℤ^d} ⟨n⟩^{2s} |v̂_n|^2)^{1/2}` (defined for
every `s ∈ ℝ`, including negative regularity `s - β < 0` on integrable periodic functions). -/
noncomputable def sobolevNorm (d : ℕ) (s : ℝ) (v : (Fin d → ℝ) → ℝ) : ℝ :=
  Real.sqrt (∑' n : Fin d → ℤ, japaneseBracket n ^ (2 * s) * ‖fourierCoeff v n‖ ^ 2)

/-- Fractional wave phase-space norm
`‖(u, v)‖_{H_{s, β}(𝕋^d)} = ‖u‖_{H^s(𝕋^d)} + ‖v‖_{H^{s - β}(𝕋^d)}`. -/
noncomputable def wavePhaseNorm (d : ℕ) (s β : ℝ) (u v : (Fin d → ℝ) → ℝ) : ℝ :=
  sobolevNorm d s u + sobolevNorm d (s - β) v

/-- Continuity of a trajectory `u : ℝ → H^s(𝕋^3)` in the `H^s(𝕋^3)` norm. -/
def IsContinuousInSobolev (s : ℝ) (u : ℝ → (Fin 3 → ℝ) → ℝ) : Prop :=
  (∀ t : ℝ, InPeriodicSobolev 3 s (u t)) ∧
    ∀ t : ℝ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ t' : ℝ, |t' - t| < δ → sobolevNorm 3 s (fun x => u t' x - u t x) < ε

/-- Continuity of a trajectory `u : I → H^s(𝕋^d)` on a time set `I ⊆ ℝ`. -/
def IsContinuousInSobolevOn (d : ℕ) (s : ℝ) (I : Set ℝ) (u : ℝ → (Fin d → ℝ) → ℝ) : Prop :=
  (∀ t ∈ I, InPeriodicSobolev d s (u t)) ∧
    ∀ t ∈ I, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ t' ∈ I, |t' - t| < δ → sobolevNorm d s (fun x => u t' x - u t x) < ε

/-- Periodic `η`-Holder membership `v ∈ C^{0, η}(𝕋^d)` (`0 < η ≤ 1`). -/
def IsHolderPeriodic (d : ℕ) (η : ℝ) (v : (Fin d → ℝ) → ℝ) : Prop :=
  IsPeriodic d v ∧ Continuous v ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : Fin d → ℝ,
      |v x - v y| ≤ C * Real.sqrt (∑ j : Fin d, (x j - y j) ^ 2) ^ η

/-- Periodic `η`-Holder norm
`‖v‖_{C^{0, η}(𝕋^d)} = sup_x |v(x)| + sup_{x ≠ y} |v(x) - v(y)| / |x - y|^η`. -/
noncomputable def holderNorm (d : ℕ) (η : ℝ) (v : (Fin d → ℝ) → ℝ) : ℝ :=
  sSup (Set.range (fun x : Fin d → ℝ => |v x|)) +
    sSup { q : ℝ | ∃ x y : Fin d → ℝ, x ≠ y ∧
      q = |v x - v y| / Real.sqrt (∑ j : Fin d, (x j - y j) ^ 2) ^ η }

/-- Sub-Gaussian probability measure `θ` on `ℝ`: `∃ c > 0, ∀ γ ∈ ℝ, ∫ e^{γ x} dθ(x) ≤ e^{c γ^2}`. -/
def IsSubGaussian (θ : MeasureTheory.Measure ℝ) : Prop :=
  MeasureTheory.IsProbabilityMeasure θ ∧
    ∃ c : ℝ, 0 < c ∧ ∀ γ : ℝ,
      MeasureTheory.Integrable (fun x : ℝ => Real.exp (γ * x)) θ ∧
        (∫ x : ℝ, Real.exp (γ * x) ∂θ) ≤ Real.exp (c * γ ^ 2)

/-- Centered Borel probability measure `θ` on `ℝ` with finite absolute `p`-th moment (`p ≥ 1`):
`∫ x dθ(x) = 0` and `∫ |x|^p dθ(x) < ∞`. -/
def IsCenteredFiniteMoment (p : ℝ) (θ : MeasureTheory.Measure ℝ) : Prop :=
  MeasureTheory.IsProbabilityMeasure θ ∧
    MeasureTheory.Integrable id θ ∧
    (∫ x : ℝ, x ∂θ) = 0 ∧
    MeasureTheory.Integrable (fun x : ℝ => |x| ^ p) θ

/-- A Borel probability measure `θ` on `ℝ` is centered with finite variance if `∫ x dθ(x) = 0` and
`∫ x^2 dθ(x) < ∞`. -/
def IsCenteredFiniteVariance (θ : MeasureTheory.Measure ℝ) : Prop :=
  MeasureTheory.IsProbabilityMeasure θ ∧
    MeasureTheory.Integrable id θ ∧
    (∫ x : ℝ, x ∂θ) = 0 ∧
    MeasureTheory.Integrable (fun x : ℝ => x ^ 2) θ

/-- Unit-variance rescaled Student distribution with three degrees of freedom,
`dθ_s(x) = (2 / π) (1 + x^2)^{-2} dx` (Ruffenach-Tzvetkov, equation (12)). -/
noncomputable def studentT3Law : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.withDensity
    (fun x : ℝ => ENNReal.ofReal (2 / (Real.pi * (1 + x ^ 2) ^ 2)))

/-- Symmetric Pareto probability measure of tail index `p > 0`,
`dθ_p(x) = (p / 2) |x|^{-(1 + p)} 1_{|x| ≥ 1} dx`, centered for `p > 1` with `∫ |x|^q dθ_p < ∞`
if and only if `q < p`. -/
noncomputable def paretoLaw (p : ℝ) : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.withDensity
    (fun x : ℝ => if 1 ≤ |x| then ENNReal.ofReal (p / 2 * |x| ^ (-(1 + p))) else 0)

/-- Sharp critical moment exponent `p_*(α, s, d) = d / (α - s)` governing almost sure `H^s(𝕋^d)`
and nonlinear wave convergence at fixed parameters `(d, α, s)`. -/
noncomputable def criticalMoment (d : ℕ) (α s : ℝ) : ℝ :=
  (d : ℝ) / (α - s)

/-- Strict lexicographic positive half-lattice `ℤ^d_+`, partitioning `ℤ^d` into `{0}`, `ℤ^d_+`,
and `-ℤ^d_+`. -/
def InPositiveHalfLattice {d : ℕ} (n : Fin d → ℤ) : Prop :=
  ∃ i : Fin d, 0 < n i ∧ ∀ j : Fin d, j < i → n j = 0

/-- Canonical family of independent real coordinates of a Hermitian-symmetric random Fourier pair
`(g, h)` on `ℤ^d`: the real zero modes `(g(0).re, h(0).re)` together with
`(g(n).re, g(n).im, h(n).re, h(n).im)` for `n ∈ ℤ^d_+`. -/
def hermitianCoord {d : ℕ} {Ω : Type} (g h : Ω → (Fin d → ℤ) → ℂ) :
    (Bool ⊕ ({ n : Fin d → ℤ // InPositiveHalfLattice n } × Fin 4)) → Ω → ℝ
  | Sum.inl false => fun ω => (g ω 0).re
  | Sum.inl true => fun ω => (h ω 0).re
  | Sum.inr (n, ⟨0, _⟩) => fun ω => (g ω n.1).re
  | Sum.inr (n, ⟨1, _⟩) => fun ω => (g ω n.1).im
  | Sum.inr (n, ⟨2, _⟩) => fun ω => (h ω n.1).re
  | Sum.inr (n, ⟨_ + 3, _⟩) => fun ω => (h ω n.1).im

/-- Hermitian-symmetric independent identically distributed complex Fourier coefficients `(g, h)`
on `ℤ^d` with single-coordinate law `θ`. -/
def IsHermitianIIDRandomData {d : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (μ : MeasureTheory.Measure Ω) (θ : MeasureTheory.Measure ℝ)
    (g h : Ω → (Fin d → ℤ) → ℂ) : Prop :=
  MeasureTheory.IsProbabilityMeasure μ ∧
    (∀ ω : Ω, ∀ n : Fin d → ℤ,
      g ω (-n) = starRingEnd ℂ (g ω n) ∧ h ω (-n) = starRingEnd ℂ (h ω n)) ∧
    ProbabilityTheory.iIndepFun (hermitianCoord g h) μ ∧
    ∀ idx : Bool ⊕ ({ n : Fin d → ℤ // InPositiveHalfLattice n } × Fin 4),
      Measurable (hermitianCoord g h idx) ∧
        MeasureTheory.Measure.map (hermitianCoord g h idx) μ = θ

/-- Euclidean lattice ball `{n ∈ ℤ^d : |n| ≤ N}`. -/
noncomputable def euclideanModes (d N : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(N : ℤ)) (N : ℤ))).filter
    (fun n => (∑ j : Fin d, n j ^ 2) ≤ (N : ℤ) ^ 2)

/-- Fourier-truncated random initial displacement
`u_{0, N}(x) = ∑_{|n| ≤ N} g(n) ⟨n⟩^{-α} e^{2π i n · x}`. -/
noncomputable def truncatedInitialDisp {d : ℕ} (g : (Fin d → ℤ) → ℂ)
    (α : ℝ) (N : ℕ) (x : Fin d → ℝ) : ℝ :=
  ∑ n ∈ euclideanModes d N,
    ((g n / ((japaneseBracket n ^ α : ℝ) : ℂ)) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ∑ j : Fin d, (n j : ℂ) * (x j : ℂ))).re

/-- Fourier-truncated random initial velocity
`v_{0, N}(x) = ∑_{|n| ≤ N} h(n) ⟨n⟩^{-(α - β)} e^{2π i n · x}`. -/
noncomputable def truncatedInitialVel {d : ℕ} (h : (Fin d → ℤ) → ℂ)
    (α β : ℝ) (N : ℕ) (x : Fin d → ℝ) : ℝ :=
  ∑ n ∈ euclideanModes d N,
    ((h n / ((japaneseBracket n ^ (α - β) : ℝ) : ℂ)) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ∑ j : Fin d, (n j : ℂ) * (x j : ℂ))).re

/-- Free linear fractional wave evolution on `ℝ × 𝕋^d` solving `(∂_t^2 + D_x^{2β}) u = 0` with
truncated initial data `(truncatedInitialDisp g α N, truncatedInitialVel h α β N)`. -/
noncomputable def truncatedFractionalFreeWave {d : ℕ} (g h : (Fin d → ℤ) → ℂ)
    (α β : ℝ) (N : ℕ) (t : ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ n ∈ euclideanModes d N,
    let ωn : ℝ := fractionalFreq β n
    let sinKer : ℝ := if n = 0 then t else Real.sin (ωn * t) / ωn
    (((Real.cos (ωn * t) : ℂ) * (g n / ((japaneseBracket n ^ α : ℝ) : ℂ)) +
      (sinKer : ℂ) * (h n / ((japaneseBracket n ^ (α - β) : ℝ) : ℂ))) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ∑ j : Fin d, (n j : ℂ) * (x j : ℂ))).re

/-- Free linear wave evolution on `ℝ × 𝕋^3` with truncated initial data
`(truncatedInitialDisp g α N, truncatedInitialVel h α 1 N)`. -/
noncomputable def truncatedLinearWave (g h : (Fin 3 → ℤ) → ℂ)
    (α : ℝ) (N : ℕ) (t : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ n ∈ euclideanModes 3 N,
    let freq : ℝ := 2 * Real.pi * Real.sqrt (∑ j : Fin 3, (n j : ℝ) ^ 2)
    let sinKer : ℝ := if n = 0 then t else Real.sin (freq * t) / freq
    (((Real.cos (freq * t) : ℂ) * (g n / ((japaneseBracket n ^ α : ℝ) : ℂ)) +
      (sinKer : ℂ) * (h n / ((japaneseBracket n ^ (α - 1) : ℝ) : ℂ))) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ∑ j : Fin 3, (n j : ℂ) * (x j : ℂ))).re

/-- Burq-Tzvetkov randomized free fractional wave evolution on `ℝ × 𝕋^d` obtained by multiplying
each real cosine and sine Fourier coefficient of a deterministic pair `(c₀, c₁)` on `ℤ^d` by
independent real coordinates of `(g, h)`. -/
noncomputable def truncatedRandomizedFreeWave {d : ℕ} (c₀ c₁ : (Fin d → ℤ) → ℂ)
    (g h : (Fin d → ℤ) → ℂ) (β : ℝ) (N : ℕ) (t : ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ n ∈ euclideanModes d N,
    let ωn : ℝ := fractionalFreq β n
    let sinKer : ℝ := if n = 0 then t else Real.sin (ωn * t) / ωn
    let gMod : ℂ := ⟨(g n).re * (c₀ n).re, (g n).im * (c₀ n).im⟩
    let hMod : ℂ := ⟨(h n).re * (c₁ n).re, (h n).im * (c₁ n).im⟩
    (((Real.cos (ωn * t) : ℂ) * gMod + (sinKer : ℂ) * hMod) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ∑ j : Fin d, (n j : ℂ) * (x j : ℂ))).re

/-- D'Alembertian `(∂_t^2 - Δ_x) u(t, x)` on `ℝ × ℝ^3`. -/
noncomputable def waveBox (u : ℝ → (Fin 3 → ℝ) → ℝ) (t : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  deriv (fun s => deriv (fun r => u r x) s) t -
    ∑ j : Fin 3, deriv (fun s => deriv (fun r => u t (Function.update x j r)) s) (x j)

/-- Global smooth periodic solution of the 3D cubic defocusing nonlinear wave equation
`(∂_t^2 - Δ) u + u^3 = 0` on `ℝ × 𝕋^3`. -/
def IsSmoothCubicWaveSolution (u : ℝ → (Fin 3 → ℝ) → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry u) ∧
    (∀ t : ℝ, IsPeriodic 3 (u t)) ∧
    ∀ t : ℝ, ∀ x : Fin 3 → ℝ, waveBox u t x + u t x ^ 3 = 0

/-- Smooth spatially periodic test function `φ ∈ C_c^∞(ℝ × 𝕋^3)` with compact support in time. -/
def IsSmoothCompactTest (φ : ℝ → (Fin 3 → ℝ) → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry φ) ∧
    (∀ t : ℝ, IsPeriodic 3 (φ t)) ∧
    ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, ∀ x : Fin 3 → ℝ, T < |t| → φ t x = 0

/-- Global distributional solution of `(∂_t^2 - Δ) u + u^3 = 0` on `ℝ × 𝕋^3`. -/
def IsDistributionalCubicWaveSolution (u : ℝ → (Fin 3 → ℝ) → ℝ) : Prop :=
  (∀ t : ℝ, IsPeriodic 3 (u t)) ∧
    (∀ T : ℝ, 0 < T →
      MeasureTheory.IntegrableOn (Function.uncurry u) (Set.Icc (-T) T ×ˢ UnitCube 3) ∧
      MeasureTheory.IntegrableOn (fun p : ℝ × (Fin 3 → ℝ) => u p.1 p.2 ^ 3)
        (Set.Icc (-T) T ×ˢ UnitCube 3)) ∧
    ∀ φ : ℝ → (Fin 3 → ℝ) → ℝ, IsSmoothCompactTest φ →
      (∫ t : ℝ, ∫ x in UnitCube 3, (u t x * waveBox φ t x + u t x ^ 3 * φ t x)) = 0

/-- Zero-initial-data finite-energy remainder class `C^0(ℝ, H^1(𝕋^3)) ∩ C^1(ℝ, L^2(𝕋^3))`. -/
def IsZeroDataEnergyRemainder (w : ℝ → (Fin 3 → ℝ) → ℝ) : Prop :=
  IsContinuousInSobolev 1 w ∧
    (∀ᵐ x ∂MeasureTheory.volume.restrict (UnitCube 3), w 0 x = 0) ∧
    ∃ wVel : ℝ → (Fin 3 → ℝ) → ℝ,
      IsContinuousInSobolev 0 wVel ∧
      (∀ T : ℝ, 0 < T →
        MeasureTheory.IntegrableOn (Function.uncurry wVel) (Set.Icc (-T) T ×ˢ UnitCube 3)) ∧
      (∀ᵐ x ∂MeasureTheory.volume.restrict (UnitCube 3), wVel 0 x = 0) ∧
      ∀ φ : ℝ → (Fin 3 → ℝ) → ℝ, IsSmoothCompactTest φ →
        (∫ t : ℝ, ∫ x in UnitCube 3,
          (w t x * deriv (fun s => φ s x) t + wVel t x * φ t x)) = 0

/-- One-dimensional periodic fractional Laplacian
`D_x^{2β} v(x) = ∑_{n ∈ ℤ} |2π n|^{2β} v̂_n e^{2π i n x}`. -/
noncomputable def fractionalLaplacian1D (β : ℝ) (v : (Fin 1 → ℝ) → ℝ) (x : Fin 1 → ℝ) : ℝ :=
  ∑' n : Fin 1 → ℤ,
    ((fractionalFreq (2 * β) n : ℂ) * fourierCoeff v n *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n 0 : ℂ) * (x 0 : ℂ))).re

/-- One-dimensional periodic fractional wave sine propagator
`(sin(t D_x^β) / D_x^β) F(x) = ∑_{n ∈ ℤ} (sin(|2π n|^β t) / |2π n|^β) F̂_n e^{2π i n x}`. -/
noncomputable def fractionalSinePropagator (β t : ℝ) (F : (Fin 1 → ℝ) → ℝ)
    (x : Fin 1 → ℝ) : ℝ :=
  ∑' n : Fin 1 → ℤ,
    let ωn : ℝ := fractionalFreq β n
    let sinKer : ℝ := if n = 0 then t else Real.sin (ωn * t) / ωn
    ((sinKer : ℂ) * fourierCoeff F n *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n 0 : ℂ) * (x 0 : ℂ))).re

/-- Smooth spatially periodic solution of the 1D fractional cubic defocusing nonlinear wave
equation `∂_t^2 u + D_x^{2β} u + u^3 = 0` on an open interval `(-T, T) × 𝕋` (continuous up to
`[-T, T] × 𝕋`). -/
def IsSmoothFractionalWaveOn (β T : ℝ) (u : ℝ → (Fin 1 → ℝ) → ℝ) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry u) (Set.Ioo (-T) T ×ˢ Set.univ) ∧
    ContinuousOn (Function.uncurry u) (Set.Icc (-T) T ×ˢ Set.univ) ∧
    (∀ t ∈ Set.Icc (-T) T, IsPeriodic 1 (u t) ∧ ContDiff ℝ (⊤ : ℕ∞) (u t)) ∧
    (∀ x : Fin 1 → ℝ, ContDiffOn ℝ 2 (fun t => u t x) (Set.Icc (-T) T)) ∧
    ∀ t ∈ Set.Ioo (-T) T, ∀ x : Fin 1 → ℝ,
      deriv (fun s => deriv (fun r => u r x) s) t + fractionalLaplacian1D β (u t) x +
        u t x ^ 3 = 0

/-- Global smooth periodic solution of `∂_t^2 u + D_x^{2β} u + u^3 = 0` on `ℝ × 𝕋`. -/
def IsSmoothFractionalWaveGlobal (β : ℝ) (u : ℝ → (Fin 1 → ℝ) → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry u) ∧
    (∀ t : ℝ, IsPeriodic 1 (u t)) ∧
    ∀ t : ℝ, ∀ x : Fin 1 → ℝ,
      deriv (fun s => deriv (fun r => u r x) s) t + fractionalLaplacian1D β (u t) x +
        u t x ^ 3 = 0

/-- Smooth spatially periodic test function `φ ∈ C_c^∞((-T, T) × 𝕋)`. -/
def IsSmoothCompactTest1DOn (T : ℝ) (φ : ℝ → (Fin 1 → ℝ) → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry φ) ∧
    (∀ t : ℝ, IsPeriodic 1 (φ t)) ∧
    ∃ T₀ : ℝ, 0 < T₀ ∧ T₀ < T ∧ ∀ t : ℝ, ∀ x : Fin 1 → ℝ, T₀ < |t| → φ t x = 0

/-- Distributional solution of `∂_t^2 u + D_x^{2β} u + u^3 = 0` on `(-T, T) × 𝕋`. -/
def IsDistributionalFractionalWaveOn (β T : ℝ) (u : ℝ → (Fin 1 → ℝ) → ℝ) : Prop :=
  (∀ t ∈ Set.Icc (-T) T, IsPeriodic 1 (u t)) ∧
    MeasureTheory.IntegrableOn (Function.uncurry u) (Set.Icc (-T) T ×ˢ UnitCube 1) ∧
    MeasureTheory.IntegrableOn (fun p : ℝ × (Fin 1 → ℝ) => u p.1 p.2 ^ 3)
      (Set.Icc (-T) T ×ˢ UnitCube 1) ∧
    ∀ φ : ℝ → (Fin 1 → ℝ) → ℝ, IsSmoothCompactTest1DOn T φ →
      (∫ t : ℝ, ∫ x in UnitCube 1,
        (u t x * (deriv (fun s => deriv (fun r => φ r x) s) t +
          fractionalLaplacian1D β (φ t) x) + u t x ^ 3 * φ t x)) = 0

/-- Zero-initial-data fractional-energy remainder `w ∈ C^0([-T, T], H^β(𝕋)) ∩ C^1([-T, T], L^2(𝕋))`
on `[-T, T] × 𝕋`. -/
def IsZeroDataFractionalRemainderOn (β T : ℝ) (w : ℝ → (Fin 1 → ℝ) → ℝ) : Prop :=
  IsContinuousInSobolevOn 1 β (Set.Icc (-T) T) w ∧
    (∀ᵐ x ∂MeasureTheory.volume.restrict (UnitCube 1), w 0 x = 0) ∧
    ∃ wVel : ℝ → (Fin 1 → ℝ) → ℝ,
      IsContinuousInSobolevOn 1 0 (Set.Icc (-T) T) wVel ∧
      MeasureTheory.IntegrableOn (Function.uncurry wVel) (Set.Icc (-T) T ×ˢ UnitCube 1) ∧
      (∀ᵐ x ∂MeasureTheory.volume.restrict (UnitCube 1), wVel 0 x = 0) ∧
      ∀ φ : ℝ → (Fin 1 → ℝ) → ℝ, IsSmoothCompactTest1DOn T φ →
        (∫ t : ℝ, ∫ x in UnitCube 1,
          (w t x * deriv (fun s => φ s x) t + wVel t x * φ t x)) = 0

noncomputable section

open MeasureTheory Filter Finset Real Function Eventually
open Set (EqOn)
open Measure (restrict_apply restrict_congr_set)
open Int (fract)
open Metric
open smoothTransition (zero_of_nonpos one_of_one_le)
open intervalIntegral (integral_of_le integral_congr)
open ENNReal (ofReal_one ofReal_lt_top ofReal_ne_top ofReal_le_ofReal ofReal_mul toReal_ofReal
 tsum_toReal_eq)
open Complex (I norm_real abs_re_le_norm hasDerivAt_exp)
open scoped Real
open Arxiv260405938 renaming UnitCube -> s1g_U, fourierCoeff -> s1g_c,
 japaneseBracket -> s1g_j,sobolevNorm -> s1g_n,holderNorm -> s1g_h
private abbrev s1g_L := @mul_le_mul_of_nonneg_left
private abbrev s1g_R := @mul_le_mul_of_nonneg_right
private abbrev s1g_o := @ofReal_integral_eq_lintegral_ofReal
private abbrev s1g_y := @ENNReal.ofReal_tsum_of_nonneg
private abbrev s1g_d := @intervalIntegral.integral_eq_sub_of_hasDerivAt
private abbrev s1g_Z := @integrableOn_Ioi_rpow_iff
private abbrev s1g_X := @summable_of_sum_le
private abbrev s1g_g := @integral_const_mul
private abbrev s1g_w := @pow_le_pow_left₀
private abbrev s1g_r := @rpow_natCast
private abbrev s1g_k := @sqrt_nonneg
private abbrev s1g_b := @norm_nonneg
private abbrev s1g_a := @mul_nonneg
private abbrev s1g_u := @sum_le_sum
private abbrev s1g_q := @sq_nonneg
private abbrev s1g_f := @of_forall
private abbrev s1g_C := @Continuous
private abbrev s1g_A := @Summable
private abbrev s1g_S := InPeriodicSobolev
private abbrev s1g_P := IsPeriodic
private abbrev s1g_H := IsHolderPeriodic
private abbrev s1g_K {d} := @InPositiveHalfLattice d
private abbrev s1g_z (d : ℕ) := Fin d → ℤ
private abbrev s1g_x (d : ℕ) := Fin d → ℝ
private abbrev s1g_v (d : ℕ) := (Fin d → ℝ) → ℝ
private abbrev s1g_2 : (1 : ENNReal) ≤ 2 := one_le_two
private abbrev s1g_G {a : ℝ} : MeasurableSet (Set.Ioi a) := measurableSet_Ioi
private abbrev s1g_B := @continuous_const
private abbrev s1g_s := starRingEnd ℂ
private abbrev s1g_nn := @norm_of_nonneg
private abbrev s1g_il := @integral_of_le
private abbrev s1g_ii := @Continuous.intervalIntegrable
private abbrev s1g_3 := @ae_restrict_mem
private abbrev s1g_6 := @summable_geometric_of_lt_one
private abbrev s1g_7 := @rpow_lt_one_of_one_lt_of_neg
private abbrev s1g_sr := @sum_range_succ
private def s1g_t (x : ℝ) : ℝ := 2 / (π * (1 + x ^ 2) ^ 2)
private lemma s1g_tn (x : ℝ) : 0 ≤ s1g_t x := by unfold s1g_t; positivity
private lemma s1g_tc : s1g_C s1g_t :=
 continuous_const.div (continuous_const.mul ((continuous_const.add (continuous_id.pow 2)).pow 2))
  fun _=>by positivity
private lemma s1g_wi {ρ f : ℝ → ℝ} (hm : Measurable ρ) (hn : ∀ x, 0 ≤ ρ x) :
  Integrable f (volume.withDensity fun x => .ofReal (ρ x)) ↔ Integrable fun x => f x * ρ x := by
 rw[integrable_withDensity_iff hm.ennreal_ofReal (s1g_f fun _=>ofReal_lt_top)]
 exact⟨fun h=>h.congr (s1g_f fun x=>by simp[toReal_ofReal (hn x)]),
  fun h=>h.congr (s1g_f fun x=>by simp[toReal_ofReal (hn x)])⟩
private lemma s1g_wd {ρ : ℝ → ℝ} (hm : Measurable ρ) (hn : ∀ x, 0 ≤ ρ x) (f : ℝ → ℝ) :
  (∫ x, f x ∂volume.withDensity fun y => .ofReal (ρ y)) = ∫ x, f x * ρ x :=
 (integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
  (s1g_f fun _=>ofReal_lt_top) f).trans
  (congr_arg _ (funext fun x=>by simp[toReal_ofReal (hn x),mul_comm]))
private lemma s1g_od {g : ℝ → ℝ} (ho : ∀ x, g (-x) = -g x) : (∫ x, g x) = 0 := by
 have h:=integral_neg_eq_self g volume;simp_rw[ho,integral_neg] at h;linarith
private lemma s1g_ev {g : ℝ → ℝ} (he : ∀ x, g (-x) = g x) (hm : IntegrableOn g (Set.Icc 0 1))
  (hi : IntegrableOn g (Set.Ioi 1)) : Integrable g := by
 have hp:IntegrableOn g (Set.Ici 0):=Set.Icc_union_Ioi_eq_Ici (zero_le_one:(0:ℝ)≤1)▸hm.union hi
 have hn:=((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
  (MeasurableEquiv.neg ℝ).measurableEmbedding).mpr hp
 rw[show Neg.neg ⁻¹' Set.Ici (0:ℝ)=Set.Iic 0 by ext;simp] at hn
 rw[← integrableOn_univ,← Set.Iic_union_Ici]
 exact(hn.congr_fun (fun x _=>he x) measurableSet_Iic).union hp
private lemma s1g_rl {g : ℝ → ℝ} {c r : ℝ} (hc : 0 < c) (hi : IntegrableOn g (Set.Ioi 1))
  (h : ∀ x > 1, c * x ^ r ≤ g x) : r < -1 :=
 (s1g_Z zero_lt_one).mp <| IntegrableOn.congr_fun ((hi.mono' (by fun_prop)
  ((s1g_3 s1g_G).mono fun x (hx:1<x) =>
   have:=zero_lt_one.trans hx;(s1g_nn (by positivity)).trans_le (h x hx))).const_mul
  c⁻¹) (fun _ _=>inv_mul_cancel_left₀ hc.ne' _) s1g_G
private lemma s1g_ti (s : ℝ) {f} (hc : s1g_C f) (hn : ∀ x, 0 ≤ f x)
  (hf : ∀ x, f x = (1 + s + (1 - s) * x ^ 2) / 2 * s1g_t x) : Integrable f ∧ (∫ x, f x) = 1 := by
 let F (y:ℝ):=(arctan y+s*(y/(1+y^2)))/π
 have hd:∀ x,HasDerivAt F (f x) x:=fun x=>by
  have p:(1+x^2:ℝ)≠0:=by positivity
  exact(((hasDerivAt_arctan x).add (((hasDerivAt_id' x).div
   (by simpa using (hasDerivAt_pow 2 x).const_add 1) p).const_mul s)).div_const π).congr_deriv
   (by rw[hf x];unfold s1g_t;field_simp[p,pi_ne_zero];ring)
 have hq:Tendsto (fun y:ℝ=>y/(1+y^2)) atTop (nhds 0):=squeeze_zero_norm'
  ((eventually_ge_atTop 1).mono fun y hy=>(s1g_nn (by positivity)).trans_le
   (one_div y▸(div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith)))
  tendsto_inv_atTop_zero
 have hl:Tendsto (fun k:ℝ=>F k-F (-k)) atTop (nhds 1):=by
  have ht:Tendsto F atTop (nhds 2⁻¹):=by simpa[div_right_comm,pi_ne_zero] using
   ((tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).add (hq.const_mul s)).div_const π
  simpa[show ∀ k,F (-k) = -F k from fun _=>by simp only[F,arctan_neg];ring,← two_mul]
   using ht.add ht
 have he:∀ k,(∫ x in (-k)..k,f x)=F k-F (-k):=fun _ =>
  s1g_d (fun x _=>hd x) (hc.intervalIntegrable _ _)
 have hi:=integrable_of_intervalIntegral_norm_tendsto 1 (fun _=>hc.integrableOn_Ioc)
  tendsto_neg_atTop_atBot tendsto_id
  (hl.congr fun k=>((integral_congr fun x _=>s1g_nn (hn x)).trans (he k)).symm)
 exact⟨hi,tendsto_nhds_unique (intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot
  tendsto_id) (hl.congr fun k=>(he k).symm)⟩
private lemma s1g_to (p : ℝ) (hp : 0 ≤ p) :
  Integrable (fun x : ℝ => |x| ^ p) studentT3Law ↔ p < 3 := by
 rw[show studentT3Law=volume.withDensity fun x=>.ofReal (s1g_t x) from rfl,
  s1g_wi s1g_tc.measurable s1g_tn]
 have hc:s1g_C fun x:ℝ=>|x|^p*s1g_t x:=(continuous_abs.rpow_const fun _=>.inr hp).mul s1g_tc
 have hx4:∀ {x:ℝ},0<x→x^(p-4)=x^p/x^4:=fun h=>by
  rw[rpow_sub h];norm_cast
 refine⟨fun hi=>by
   have:=s1g_rl (c:=(2*π)⁻¹) (r:=p-4) (by positivity) hi.integrableOn fun x hx=>by
    have h0:=zero_lt_one.trans hx;rw[hx4 h0,abs_of_pos h0,s1g_t,mul_div_assoc',
     show(2*π)⁻¹*x^p/x^4=x^p*(1/(2*π*x^4)) by ring]
    exact s1g_L ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by
     have:1≤x^2:=by nlinarith
     nlinarith[pi_pos,s1g_a (s1g_q (x^2-1)) pi_pos.le])) (by positivity)
   linarith,
  fun _=>s1g_ev (fun x=>by simp[s1g_t]) hc.integrableOn_Icc <|
   (((s1g_Z zero_lt_one).mpr (by linarith:p-4 < -1)).const_mul (2/π))
   |>.mono' hc.aestronglyMeasurable ((s1g_3 s1g_G).mono fun x (hx:1<x) =>
    by have h0:=zero_lt_one.trans hx;rw[s1g_nn (s1g_a (by positivity) (s1g_tn x)),
        abs_of_pos h0,hx4 h0,s1g_t,show 2/π*(x^p/x^4)=x^p*(2/(π*x^4)) by
         ring]
       exact s1g_L ((div_le_div_iff₀ (by positivity) (by positivity)).mpr
        (by nlinarith[s1g_q x,pi_pos])) (by positivity))⟩

/-- The rescaled three-degree-of-freedom Student law `dθ_s(x) = (2 / π) (1 + x^2)^{-2} dx`
(Ruffenach-Tzvetkov, equation (12)) is centered with unit variance, is not sub-Gaussian, and has
finite absolute `p`-th moment (`p ≥ 0`) if and only if `p < 3`. -/
theorem studentT3Law_properties :
    IsCenteredFiniteVariance studentT3Law ∧
      (∫ x : ℝ, x ^ 2 ∂studentT3Law) = 1 ∧
      ¬ IsSubGaussian studentT3Law ∧
      ∀ p : ℝ, 0 ≤ p →
        (MeasureTheory.Integrable (fun x : ℝ => |x| ^ p) studentT3Law ↔ p < 3) := by
 have i0:=s1g_ti 1 s1g_tc s1g_tn fun _=>by ring
 have i2:=s1g_ti (-1) (f:=fun x=>x^2*s1g_t x) (by have:=s1g_tc;fun_prop)
  (fun x=>s1g_a (s1g_q x) (s1g_tn x)) fun _=>by ring
 have wi:=fun {f}=>s1g_wi (f:=f) s1g_tc.measurable s1g_tn
 have wd:=s1g_wd s1g_tc.measurable s1g_tn
 refine ⟨⟨⟨by change (volume.withDensity fun y=>.ofReal (s1g_t y)) Set.univ=1
              rw[withDensity_apply _ .univ,Measure.restrict_univ,
               ← s1g_o i0.1 (s1g_f s1g_tn),i0.2,ofReal_one]⟩,
  ((s1g_to 1 zero_le_one).mpr (by norm_num)).mono' measurable_id.aestronglyMeasurable
   (s1g_f fun _=>by simp),(wd id).trans (s1g_od fun _=>by simp[s1g_t]),wi.mpr i2.1⟩,
  (wd (·^2)).trans i2.2,fun⟨_,_,_,hγ⟩=>?_,s1g_to⟩
 have c3:s1g_C fun x:ℝ=>|x|^(3:ℝ)*s1g_t x :=
  (continuous_abs.rpow_const fun _=>.inr (by positivity)).mul s1g_tc
 have hx:Integrable fun x=>exp x*s1g_t x:=by simpa using wi.mp (hγ 1).1
 exact lt_irrefl 3 <| (s1g_to 3 (by norm_num)).mp <| wi.mpr <| s1g_ev (fun _=>by simp[s1g_t])
  c3.integrableOn_Icc <| (hx.integrableOn.const_mul 6).mono' c3.aestronglyMeasurable
  ((s1g_3 s1g_G).mono fun x (h:1<x)=>by
   have h0:0≤x:=by linarith
   have hs:=pow_div_factorial_le_exp x h0 3;norm_num[Nat.factorial] at hs
   rw[s1g_nn (s1g_a (by positivity) (s1g_tn x)),abs_of_nonneg h0,rpow_ofNat]
   nlinarith[s1g_a (show 0≤6*exp x-x^3 by linarith) (s1g_tn x)])
private def s1g_pd (p x : ℝ) : ℝ := if 1 ≤ |x| then p / 2 * |x| ^ (-(1 + p)) else 0
private lemma s1g_pe (p : ℝ) : paretoLaw p = volume.withDensity fun y => .ofReal (s1g_pd p y) := by
 unfold paretoLaw s1g_pd;congr 1;ext;split_ifs <;> simp
private lemma s1g_pt {p} (hp : 0 < p) {x} (hx : 1 ≤ x) :
  paretoLaw p {y | x ≤ |y|} = .ofReal (x ^ (-p)) := by
 have x0:=zero_lt_one.trans_le hx
 rw[s1g_pe,withDensity_apply _ (isClosed_le s1g_B continuous_abs).measurableSet,
  show {y:ℝ | x≤|y|}=Set.Iic (-x)∪Set.Ici x by ext;simp[le_abs,le_neg,or_comm],
  lintegral_union measurableSet_Ici (Set.disjoint_left.mpr fun _ a b=>by linarith[a.out,b.out]),
  show(∫⁻ y in Set.Iic (-x),.ofReal (s1g_pd p y))=∫⁻ y in Set.Ici x,.ofReal (s1g_pd p y) by
   rw[show Set.Iic (-x)=Neg.neg ⁻¹' Set.Ici x by ext;simp,
    ← (Measure.measurePreserving_neg volume).setLIntegral_comp_preimage_emb
     (MeasurableEquiv.neg ℝ).measurableEmbedding];simp[s1g_pd],
  show(∫⁻ y in Set.Ici x,.ofReal (s1g_pd p y)) = .ofReal (2⁻¹*x^(-p)) by
   rw[restrict_congr_set Ioi_ae_eq_Ici.symm,
    setLIntegral_congr_fun (g:=fun y=>.ofReal (p/2*y^(-(1+p)))) s1g_G
     fun y (h:x<y)=>by simp[s1g_pd,abs_of_pos (x0.trans h),if_pos (hx.trans h.le)],
    ← s1g_o (((s1g_Z x0).mpr (by linarith)).const_mul _) ((s1g_3 s1g_G).mono fun y (h:x<y)=>by
      have:=x0.trans h;positivity),s1g_g,integral_Ioi_rpow_of_lt (by linarith) x0,
    show -(1+p)+1 = -p by ring];congr 1;field_simp[hp.ne'],
  ← ENNReal.ofReal_add (by positivity) (by positivity)];congr 1;ring

/-- Exact tail and moment characterization of the symmetric Pareto probability measure
`paretoLaw p` (`p > 1`): `paretoLaw p {|y| ≥ x} = x^{-p}` for all `x ≥ 1`, `∫ |y|^q dθ_p < ∞`
if and only if `q < p` (`q ≥ 0`), `paretoLaw p` is centered with finite `q`-th moment (`q ≥ 1`) if
and only if `q < p`, and has finite variance if and only if `2 < p`. -/
theorem paretoLaw_properties (p : ℝ) (hp : 1 < p) :
    MeasureTheory.IsProbabilityMeasure (paretoLaw p) ∧
      (∀ x : ℝ, 1 ≤ x →
        paretoLaw p { y : ℝ | x ≤ |y| } = ENNReal.ofReal (x ^ (-p))) ∧
      (∀ q : ℝ, 0 ≤ q →
        (MeasureTheory.Integrable (fun y : ℝ => |y| ^ q) (paretoLaw p) ↔ q < p)) ∧
      (∀ q : ℝ, 1 ≤ q → (IsCenteredFiniteMoment q (paretoLaw p) ↔ q < p)) ∧
      (IsCenteredFiniteVariance (paretoLaw p) ↔ 2 < p) := by
 have p0:=zero_lt_one.trans hp
 have hm:MeasurableSet {y:ℝ | 1≤|y|}:=(isClosed_le s1g_B continuous_abs).measurableSet
 have hn:∀ x,0≤s1g_pd p x:=fun _=>by unfold s1g_pd;split_ifs <;> positivity
 have hs:Measurable (s1g_pd p):=.ite hm (by fun_prop) measurable_const
 have pr:IsProbabilityMeasure (paretoLaw p):=⟨by
  rw[← measure_add_measure_compl hm,s1g_pt p0 le_rfl,one_rpow,ofReal_one,
   show paretoLaw p {y | 1≤|y|}ᶜ = 0 by
    rw[s1g_pe,withDensity_apply _ hm.compl]
    exact(setLIntegral_congr_fun hm.compl fun y (h:¬ 1≤|y|)=>by simp[s1g_pd,h]).trans
     lintegral_zero,add_zero]⟩
 have mo:∀ q:ℝ,0≤q→(Integrable (fun y=>|y|^q) (paretoLaw p)↔q<p):=fun q _=>by
  rw[s1g_pe,s1g_wi hs hn]
  have io:∀ y∈Set.Ioi (1:ℝ),|y|^q*s1g_pd p y=p/2*y^(q-1 - p) :=
   fun y (h:1<y)=>by
    have y0:=zero_lt_one.trans h;simp only[s1g_pd,abs_of_pos y0,if_pos h.le]
    rw[mul_comm,mul_assoc,← rpow_add y0];congr 2;ring
  refine⟨fun hi=>by
   have:=s1g_rl (by positivity:0<p/2) hi.integrableOn fun y h=>(io y h).ge;linarith,
   fun _=>s1g_ev (fun _=>by simp[s1g_pd]) ?_ (IntegrableOn.congr_fun
    (((s1g_Z zero_lt_one).mpr (by linarith)).const_mul _)
    (fun y h=>(io y h).symm) s1g_G)⟩
  change Integrable _ _;rw[restrict_congr_set Ioo_ae_eq_Icc.symm]
  exact integrableOn_zero.congr_fun (fun _ h=>by simp[s1g_pd,abs_of_pos h.1,h.2.not_ge])
   measurableSet_Ioo
 have cm:∀ q≥1,IsCenteredFiniteMoment q (paretoLaw p)↔q<p:=fun q hq =>
  ⟨fun h=>(mo q (by linarith)).mp h.2.2.2,fun h=>⟨pr,((mo 1 zero_le_one).mpr hp).mono'
   measurable_id.aestronglyMeasurable (s1g_f fun _=>by simp),
   (s1g_pe p▸s1g_wd hs hn id).trans (s1g_od fun _=>by simp only[id,s1g_pd,abs_neg];ring),
   (mo q (by linarith)).mpr h⟩⟩
 exact⟨pr,fun _=>s1g_pt p0,mo,cm,(show IsCenteredFiniteVariance (paretoLaw p) ↔
  IsCenteredFiniteMoment 2 (paretoLaw p) by
   simp[IsCenteredFiniteVariance,IsCenteredFiniteMoment]).trans (cm 2 one_le_two)⟩
private theorem s1_halfLattice_trichotomy {d : ℕ} (n : s1g_z d) :
  (n = 0 ∧ ¬ s1g_K n ∧ ¬ s1g_K (-n)) ∨ (n ≠ 0 ∧ s1g_K n ∧ ¬ s1g_K (-n)) ∨
   (n ≠ 0 ∧ ¬ s1g_K n ∧ s1g_K (-n)) := by
 have hd:¬ (s1g_K n∧s1g_K (-n)):=by
  rintro⟨⟨i,_,hi⟩,⟨k,hk,hjk⟩⟩;simp only[Pi.neg_apply] at hk hjk
  rcases lt_trichotomy i k with h | rfl | h <;> [have:=hjk i h;skip;have:=hi k h] <;> omega
 by_cases hn:n=0;· simp[hn,s1g_K,InPositiveHalfLattice]
 let S:=univ.filter fun i=>n i≠0
 have ne:S.Nonempty:=let⟨j,h⟩:=ne_iff.mp hn;⟨j,by simpa[S] using h⟩
 have hm:∀ k<S.min' ne,n k=0:=fun k l=>by_contra fun h=>l.not_ge (min'_le S k (by simp[S,h]))
 rcases lt_or_gt_of_ne (mem_filter.mp (min'_mem S ne)).2 with h | h
 · exact .inr (.inr ⟨hn,fun q=>hd ⟨q,_,neg_pos.mpr h,by simp_all⟩,_,neg_pos.mpr h,by simp_all⟩)
 · exact .inr (.inl ⟨hn,⟨_,h,hm⟩,fun q=>hd ⟨⟨_,h,hm⟩,q⟩⟩)

/-- Canonical realization of Hermitian-symmetric i.i.d. random Fourier coefficients `(g, h)` on
`ℤ^d` with any prescribed Borel probability law `θ` on `ℝ`, confirming non-vacuity of
`IsHermitianIIDRandomData` in every dimension `d` and for every probability measure `θ`. -/
theorem exists_hermitianIIDRandomData (d : ℕ) (θ : MeasureTheory.Measure ℝ)
    (hθ : MeasureTheory.IsProbabilityMeasure θ) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
      (g h : Ω → (Fin d → ℤ) → ℂ),
      @IsHermitianIIDRandomData d Ω mΩ μ θ g h := by
 classical
 let I₀:=Bool ⊕ ({n:s1g_z d // s1g_K n} × Fin 4)
 let mk (b:Bool) (u v:Fin 4) (ω:I₀→ℝ) (n:s1g_z d):ℂ :=
  if h:s1g_K n then ⟨ω (.inr (⟨n,h⟩,u)),ω (.inr (⟨n,h⟩,v))⟩
  else if h':s1g_K (-n) then ⟨ω (.inr (⟨-n,h'⟩,u)),-ω (.inr (⟨-n,h'⟩,v))⟩
  else ⟨ω (.inl b),0⟩
 have h0:¬ s1g_K (0:s1g_z d):=fun⟨_,h,_⟩=>by simp at h
 have hc:hermitianCoord (mk false 0 1) (mk true 2 3)=fun i (ω:I₀→ℝ)=>ω i:=by
  funext i ω;rcases i with (_ | _) | ⟨⟨_,hn⟩,k⟩
  · simp[hermitianCoord,mk,h0]
  · simp[hermitianCoord,mk,h0]
  · fin_cases k <;> simp[hermitianCoord,mk,hn]
 have mp:=fun i:I₀=>_root_.measurePreserving_eval_infinitePi (fun _:I₀=>θ) i
 refine⟨I₀→ℝ,inferInstance,.infinitePi fun _=>θ,mk false 0 1,mk true 2 3,inferInstance,
  fun _ n=>by rcases s1_halfLattice_trichotomy n with ⟨rfl,a,_⟩ | ⟨_,a,b⟩ | ⟨_,a,b⟩ <;>
   simp_all [mk,Complex.ext_iff],
  hc▸ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul.mpr fun S s hs=>by
   rw[show(⋂ i∈S,(fun ω:I₀→ℝ=>ω i) ⁻¹' s i)=(S:Set I₀).pi s by
    ext;simp only[Set.mem_iInter,Set.mem_preimage,Set.mem_pi,mem_coe];rfl,
    Measure.infinitePi_pi (μ:=fun _:I₀=>θ) hs]
   exact prod_congr rfl fun i hi=>((mp i).measure_preimage (hs i hi).nullMeasurableSet).symm,
  fun i=>hc▸⟨measurable_pi_apply i,(mp i).map_eq⟩⟩
private def s1_expMode {d : ℕ} (n : s1g_z d) (x : s1g_x d) : ℂ :=
 Complex.exp (2*(π:ℂ)*I*∑ j:Fin d,(n j:ℂ)*(x j:ℂ))
open Arxiv260405938 renaming s1_expMode -> s1g_e
private abbrev s1g_m (d : ℕ) : Measure (s1g_x d) := volume.restrict (UnitCube d)
private lemma s1g_cs {α} (F : Finset α) (a b : α → ℝ) {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y)
  (ha : ∑ i ∈ F, a i ^ 2 ≤ X ^ 2) (hb : ∑ i ∈ F, b i ^ 2 ≤ Y ^ 2) : ∑ i ∈ F, a i * b i ≤ X * Y :=
 le_of_sq_le_sq (mul_pow X Y 2▸(sum_mul_sq_le_sq_mul_sq F a b).trans
  (mul_le_mul ha hb (sum_nonneg fun _ _=>s1g_q _) (s1g_q X))) (s1g_a hX hY)
private lemma s1g_eh {α} {f : α → ℝ} {a : ℝ} (hf : ∀ x, 0 ≤ f x) (ha : 0 ≤ a)
  (h : (∑' x, ENNReal.ofReal (f x)) = .ofReal a) : HasSum f a := by
 have p:=ENNReal.hasSum_toReal (h.symm▸ofReal_ne_top)
 rwa[← tsum_toReal_eq fun _=>ofReal_ne_top,h,toReal_ofReal ha,
  show(fun x=>(ENNReal.ofReal (f x)).toReal)=f from funext fun x=>toReal_ofReal (hf x)]
  at p
private lemma s1g_el {α} {f : α → ℝ} {b : ℝ} (hf : ∀ x, 0 ≤ f x) (hb : 0 ≤ b)
  (h : (∑' x, ENNReal.ofReal (f x)) ≤ .ofReal b) : s1g_A f ∧ ∑' x, f x ≤ b := by
 have ne:=(h.trans_lt ofReal_lt_top).ne
 simpa[toReal_ofReal (hf _)] using And.intro (ENNReal.summable_toReal ne)
  ((tsum_toReal_eq fun _=>ofReal_ne_top).symm.trans_le
   ((ENNReal.toReal_mono ofReal_ne_top h).trans_eq (toReal_ofReal hb)))
private theorem s1_expMode_norm {d} (n) (x : s1g_x d) : ‖s1g_e n x‖ = 1 := by
 simpa[s1_expMode,show 2*(π:ℂ)*I*∑ j,(n j:ℂ)*x j =
  ((2*π*∑ j,(n j:ℝ)*x j:ℝ):ℂ)*I by push_cast;ring] using
  Complex.norm_exp_ofReal_mul_I (2*π*∑ j,(n j:ℝ)*x j)
private abbrev s1g_N {d} := @s1_expMode_norm d
private theorem s1_expMode_neg {d} (n) (x : s1g_x d) : s1g_e (-n) x = starRingEnd ℂ (s1g_e n x) :=
 by
 unfold s1_expMode;rw[← Complex.exp_conj];congr 1;simp[mul_sum,map_ofNat]
private theorem s1_expMode_periodic {d} (n) (x) (m : s1g_z d) :
  s1g_e n (fun j => x j + (m j : ℝ)) = s1g_e n x := by
 unfold s1_expMode;rw[show 2*(π:ℂ)*I*∑ j,(n j:ℂ)*((x j+m j:ℝ):ℂ) =
  2*(π:ℂ)*I*(∑ j,(n j:ℂ)*x j)+((∑ j,n j*m j:ℤ):ℂ)*(2*(π:ℂ)*I) by
   push_cast;simp only[mul_add,sum_add_distrib];ring,
  Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]
private abbrev s1g_ep {d} := @s1_expMode_periodic d
private theorem s1_expMode_add_mode {d} (m n) (x : s1g_x d) :
  s1g_e (m + n) x = s1g_e m x * s1g_e n x := by
 simp only[s1_expMode,← Complex.exp_add,Pi.add_apply,Int.cast_add,add_mul,sum_add_distrib,
  mul_add]
private theorem s1_expMode_add_arg {d} (n) (x y : s1g_x d) :
  s1g_e n (x + y) = s1g_e n x * s1g_e n y := by
 simp only[s1_expMode,← Complex.exp_add,Pi.add_apply,Complex.ofReal_add,mul_add,
  sum_add_distrib]
private lemma s1g_ec {d} (n : s1g_z d) : s1g_C (s1g_e n) := by unfold s1_expMode;fun_prop
private lemma s1g_fq {d} (v) (n) : s1g_c v n = ∫ x in s1g_U d, (v x : ℂ) * s1g_e (-n) x := by
 unfold fourierCoeff s1_expMode;congr 1;ext;congr 2;simp[mul_sum]
private theorem s1_unitCube_measurableSet (d : ℕ) : MeasurableSet (s1g_U d) :=
 .univ_pi fun _=>measurableSet_Ico
private theorem s1_unitCube_volume (d : ℕ) :
  volume (s1g_U d) = 1 ∧ IsProbabilityMeasure (s1g_m d) :=
 have h:volume (s1g_U d)=1:=by simp[UnitCube,volume_pi_Ico]
 ⟨h,⟨by rw[Measure.restrict_apply_univ,h]⟩⟩
private abbrev s1g_V := s1_unitCube_volume
private lemma s1g_cp (d) : s1g_m d = .pi fun _ : Fin d => volume.restrict (Set.Ico (0 : ℝ) 1) := by
 unfold s1g_m UnitCube;rw[volume_pi,← Measure.restrict_pi_pi]
private lemma s1g_sp {d} (j : Fin (d + 1)) :
  MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) => ℝ) j).symm
   ((volume.restrict (Set.Ico 0 1)).prod (s1g_m d)) (s1g_m (d + 1)) := by
 rw[s1g_cp (d+1),s1g_cp d];exact(measurePreserving_piFinSuccAbove (fun _=>_) j).symm
private lemma s1g_fm {d} (y : s1g_x d) :
  MeasurePreserving (fun x (j) => fract (x j + y j)) (s1g_m d) (s1g_m d) := by
 let ν:Measure ℝ:=volume.restrict (Set.Ico 0 1);have:IsProbabilityMeasure ν:=⟨by simp[ν]⟩
 have mf:Measurable (fract:ℝ→ℝ) :=
  measurable_id.sub (Monotone.measurable fun _ _ h=>Int.cast_le.mpr (Int.floor_mono h))
 rw[s1g_cp];refine measurePreserving_pi _ _ fun j:Fin d =>
  (by have hm:Measurable fun x:ℝ=>fract (x+y j):=mf.comp (measurable_add_const _)
      refine⟨hm,Measure.ext fun s hs=>(ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
       (measure_ne_top _ _)).mp ?_⟩
      have hi:∀ (g:ℝ→ℝ) (h:MeasurableSet (g ⁻¹' s)),
        (ν (g ⁻¹' s)).toReal=∫ x in (0:ℝ)..1,s.indicator (1:ℝ→ℝ) (g x):=fun g h=>by
       rw[s1g_il zero_le_one,← integral_Ico_eq_integral_Ioc,
        show(fun x=>s.indicator (1:ℝ→ℝ) (g x))=(g ⁻¹' s).indicator 1 from rfl,
        integral_indicator h];simp[ν,Measure.real,restrict_apply h]
      rw[Measure.map_apply hm hs,hi _ (hm hs),show ν s = ν (fract ⁻¹' s) by
       have r:=restrict_congr_set (μ:=(volume:Measure ℝ)) (Ioo_ae_eq_Ico (a:=(0:ℝ)) (b:=1))
       simp only[ν,←r,restrict_apply hs,restrict_apply (mf hs)]
       exact congr_arg _ (Set.ext fun x=>and_congr_left fun h=>by
        simp[Int.fract_eq_self.mpr ⟨h.1.le,h.2⟩]),hi _ (mf hs)]
      rw[intervalIntegral.integral_comp_add_right
       (fun x=>s.indicator (1:ℝ→ℝ) (fract x)) (y j),zero_add,add_comm (1:ℝ)]
      simpa only[zero_add] using Periodic.intervalIntegral_add_eq (T:=1)
       (fun x=>by rw[Int.fract_add_one]) (y j) 0 :
   MeasurePreserving (fun x=>fract (x+y j)) ν ν)
private lemma s1g_fr {d} {α} {f : (s1g_x d) → α}
  (hf : ∀ x (m : s1g_z d), f (fun j => x j + m j) = f x) (x) : f (fun j => fract (x j)) = f x := by
 simpa[fract,sub_eq_add_neg] using hf x fun j=>-⌊x j⌋
private lemma s1g_sf {d} {E} [NormedAddCommGroup E] {f : (s1g_x d) → E}
  (hf : ∀ x (m : s1g_z d), f (fun j => x j + m j) = f x) (hi : Integrable f (s1g_m d))
  (y) : Integrable (fun x => f (x + y)) (s1g_m d) :=
 ((s1g_fm y).integrable_comp_of_integrable hi).congr (s1g_f fun x=>s1g_fr hf (x+y))
private lemma s1g_ih {d} {E} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : (s1g_x d) → E} (hf : ∀ x (m : s1g_z d), f (fun j => x j + m j) = f x)
  (y) : (∫ x in s1g_U d, f (x + y)) = ∫ x in s1g_U d, f x := by
 by_cases hi:Integrable f (s1g_m d)
 · have h:=s1g_fm y;simp_rw[← s1g_fr hf (_+y)]
   exact(integral_map h.1.aemeasurable (h.2.symm▸hi.1)).symm.trans (by rw[h.2])
 · rw[integral_undef fun hc=>hi ((s1g_sf (fun x m=>(congr_arg f (funext fun j =>
    add_right_comm (x j) (m j:ℝ) (y j))).trans (hf (x+y) m)) hc (-y)).congr
    (s1g_f fun _=>by simp)),integral_undef hi]
private theorem s1_periodic_integrableOn_shift {d} {f} (hf : s1g_P d f)
  (hfi : IntegrableOn f (s1g_U d)) (y) :
  IntegrableOn (fun x => f (x + y)) (s1g_U d) := s1g_sf hf hfi y
private theorem s1_periodic_integral_shift {d} {f} (hf : s1g_P d f)
  (y) : (∫ x in s1g_U d, f (x + y)) = ∫ x in s1g_U d, f x := s1g_ih hf y
private lemma s1g_cb {d} {v : s1g_v d} (hc : s1g_C v) :
  ∃ M ≥ 0, ∀ x, (∀ j, x j ∈ Set.Icc 0 1) → |v x| ≤ M :=
 let⟨x₀,_,h⟩:=(isCompact_univ_pi fun _:Fin d=>isCompact_Icc (a:=(0:ℝ)) (b:=1))
  |>.exists_isMaxOn ⟨0,fun _ _=>⟨le_rfl,zero_le_one⟩⟩ hc.norm.continuousOn
 ⟨|v x₀|,abs_nonneg _,fun _ m=>h fun j _=>m j⟩
private theorem s1_periodic_continuous_bounded {d} {v} (hp : s1g_P d v) (hc : s1g_C v) :
  ∃ M, 0 ≤ M ∧ ∀ x, |v x| ≤ M :=
 let⟨M,h0,h⟩:=s1g_cb hc
 ⟨M,h0,fun x=>s1g_fr hp x▸h _ fun _=>⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩⟩
private lemma s1g_pm {d} {v : s1g_v d} (hc : s1g_C v) : MemLp v 2 (s1g_m d) :=
 have:=(s1g_V d).2;let⟨M,_,h⟩:=s1g_cb hc
 .of_bound hc.aestronglyMeasurable M ((s1g_3 (s1_unitCube_measurableSet d)).mono
  fun _ m=>h _ fun j=>⟨(m j ⟨⟩).1,(m j ⟨⟩).2.le⟩)
private lemma s1g_pi {d} {v : s1g_v d} (hc : s1g_C v) :
  IntegrableOn v (s1g_U d) := have := (s1g_V d).2; (s1g_pm hc).integrable s1g_2
private theorem s1_expMode_orthog {d} (m n) :
  (∫ x in s1g_U d, s1g_e m x * s1g_e (-n) x) = if m = n then 1 else 0 := by
 simp_rw[← s1_expMode_add_mode];let k:=m+-n;let f (j) (t:ℝ):ℂ:=Complex.exp (2*π*I*k j*t)
 change(∫ x,s1g_e k x ∂s1g_m d)=_
 rw[s1g_cp,show s1g_e k=fun x:s1g_x d=>∏ j,f j (x j) by
  ext;simp[f,s1g_e,s1_expMode,← Complex.exp_sum,mul_sum,mul_assoc],
  integral_fintype_prod_eq_prod f]
 simp_rw[show ∀ j,(∫ t in Set.Ico (0:ℝ) 1,f j t)=if k j=0 then 1 else 0 from fun j=>by
  rw[integral_Ico_eq_integral_Ioo,← integral_Ioc_eq_integral_Ioo,← s1g_il zero_le_one]
  by_cases r:k j=0;· simp[f,r]
  let c:ℂ:=2*π*I*k j;have hc:c≠0:=by simp[c,pi_ne_zero,r]
  dsimp only[f];rw[if_neg r,s1g_d (f:=fun s:ℝ=>Complex.exp (c*s)/c) (f':=fun s=>Complex.exp (c*s))
   (fun t _=>by simpa[f,c,mul_div_cancel_right₀ _ hc] using
    ((hasDerivAt_exp (c*t)).comp t ((Complex.ofRealCLM.hasDerivAt (x:=t)).const_mul c)).div_const c)
   ((s1g_ii (by fun_prop)) 0 1),
   show c*((1:ℝ):ℂ)=k j*(2*(π:ℂ)*I) by simp[c];ring,Complex.exp_int_mul_two_pi_mul_I]
  simp]
 by_cases h:m=n;· simp[show k=0 from add_neg_eq_zero.mpr h,h]
 obtain⟨j,hj⟩:=ne_iff.mp (mt add_neg_eq_zero.mp h)
 exact(prod_eq_zero (mem_univ j) (if_neg hj)).trans (if_neg h).symm
private lemma s1g_p1 {g : ℝ → ℂ} (hg : MemLp g 2 (volume.restrict (Set.Ico (0 : ℝ) 1))) :
  HasSum (fun k : ℤ => ‖∫ t in Set.Ico (0 : ℝ) 1, g t * s1g_e (fun _ : Fin 1 => -k) fun _ => t‖ ^ 2)
   (∫ t in Set.Ico (0 : ℝ) 1, ‖g t‖ ^ 2) := by
 have hr:volume.restrict (Set.Ioc (0:ℝ) 1)=volume.restrict (Set.Ico (0:ℝ) 1) :=
  restrict_congr_set (Ioo_ae_eq_Ioc.symm.trans Ioo_ae_eq_Ico)
 convert _root_.hasSum_sq_fourierCoeffOn zero_lt_one (hr.symm▸hg) using 1
 · ext k;rw[_root_.fourierCoeffOn_eq_integral,sub_zero,div_one,one_smul,
    s1g_il zero_le_one,hr];congr 3;ext t;rw[_root_.fourier_coe_apply]
   simp only[s1_expMode,smul_eq_mul,Fintype.sum_unique,Int.cast_neg,
    Complex.ofReal_one];rw[mul_comm];congr 2;ring
 · rw[sub_zero,inv_one,one_smul,s1g_il zero_le_one,hr]
private lemma s1g_pC {d} : ∀ {w : (s1g_x d) → ℂ}, MemLp w 2 (s1g_m d) →
  HasSum (fun n : s1g_z d => ‖∫ x in s1g_U d, w x * s1g_e (-n) x‖ ^ 2)
   (∫ x in s1g_U d, ‖w x‖ ^ 2) := by
 induction d with
 | zero =>
  intro w _;have hu:s1g_U 0={![]}:=Set.ext fun x=>by
   simp[UnitCube,Subsingleton.elim x ![]]
  have hv:volume ({(![]:Fin 0→ℝ)}:Set _)=1:=hu▸(s1g_V 0).1
  exact(show(∑ n:Fin 0→ℤ,‖∫ x in s1g_U 0,w x*s1g_e (-n) x‖^2) =
   ∫ x in s1g_U 0,‖w x‖^2 by rw[Fintype.sum_unique,hu];simp[hv,s1g_N]) ▸
   hasSum_fintype _
 | succ d ih =>
  intro w hw;let μ₁:Measure ℝ:=volume.restrict (Set.Ico 0 1)
  have:IsProbabilityMeasure μ₁:=⟨by simp[μ₁]⟩;have:=(s1g_V d).2
  let e:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (d+1)=>ℝ) 0;have hs:=s1g_sp (d:=d) 0
  let W:=w∘e.symm;have Wm:=hw.comp_measurePreserving hs
  have W2:=Wm.integrable_norm_pow (by norm_num:(2:ℕ)≠0);have Wi:=Wm.integrable s1g_2
  let em (k:ℤ) (t:ℝ):=s1g_e (fun _:Fin 1=>-k) fun _=>t
  have ec:∀ k,s1g_C (em k):=fun k=>by have:=s1g_ec (fun _:Fin 1=>-k);fun_prop
  let c₁ (k:ℤ) (y:s1g_x d):=∫ t,W (t,y)*em k t ∂μ₁
  have ae:∀ᵐ y ∂s1g_m d,MemLp (fun t=>W (t,y)) 2 μ₁:=by
   filter_upwards [W2.prod_left_ae,Wi.prod_left_ae] with _ a b
   exact(memLp_two_iff_integrable_sq_norm b.1).mpr a
  have cm:∀ k,MemLp (c₁ k) 2 (s1g_m d):=fun k =>
   have m:=(Wi.norm.mono' (Wi.1.mul ((ec k).comp continuous_fst).aestronglyMeasurable)
    (s1g_f fun _=>by simp[em,s1g_N])).integral_prod_right.aestronglyMeasurable
   (memLp_two_iff_integrable_sq_norm m).mpr <| W2.integral_prod_right.mono' (m.norm.pow 2)
    (ae.mono fun _ h=>(s1g_nn (s1g_q _)).trans_le
     (((s1g_p1 h).summable.le_tsum k fun _ _=>s1g_q _).trans_eq (s1g_p1 h).tsum_eq))
  refine s1g_eh (fun _=>s1g_q _) (integral_nonneg fun _=>s1g_q _) ?_
  rw[← (Equiv.mk (fun p:ℤ × _=>Fin.cons p.1 p.2) (fun n=>(n 0,Fin.tail n))
    (fun⟨_,_⟩=>by simp) fun n=>Fin.cons_self_tail n).tsum_eq,ENNReal.tsum_prod',
   tsum_congr fun k=>show _=∫⁻ y,.ofReal (‖c₁ k y‖^2) ∂s1g_m d by
    simp only[Equiv.coe_fn_mk]
    simp_rw[show ∀ n',(∫ x in s1g_U (d+1),w x*s1g_e (-(Fin.cons k n')) x) =
      ∫ y,c₁ k y*s1g_e (-n') y ∂s1g_m d from fun n'=>by
     have eq:(fun q:ℝ × _=>w (e.symm q)*s1g_e (-(Fin.cons k n')) (e.symm q)) =
       fun q=>W q*em k q.1*s1g_e (-n') q.2:=funext fun⟨t,y⟩=>by
      simp only[W,comp_apply,mul_assoc,em,s1g_e,s1_expMode,← Complex.exp_add];congr 2
      rw[Fin.sum_univ_succ];simp[e,MeasurableEquiv.piFinSuccAbove_symm_apply];ring
     rw[← hs.integral_comp e.symm.measurableEmbedding,eq,integral_prod_symm
      (fun q=>W q*em k q.1*s1g_e (-n') q.2) (Wi.norm.mono'
      ((Wi.1.mul ((ec k).comp continuous_fst).aestronglyMeasurable).mul ((s1g_ec _).comp
       continuous_snd).aestronglyMeasurable) (s1g_f fun _=>by
        simp only[norm_mul,em,s1g_N,mul_one];exact le_rfl))]
     simp_rw[integral_mul_const];rfl,← s1g_y (fun _=>s1g_q _)
      (ih (cm k)).summable,(ih (cm k)).tsum_eq,s1g_o
      ((cm k).integrable_norm_pow (by norm_num)) (s1g_f fun _=>s1g_q _)],
   ← lintegral_tsum (f:=fun k y=>.ofReal (‖c₁ k y‖^2))
    fun k=>((cm k).aestronglyMeasurable.norm.pow 2).aemeasurable.ennreal_ofReal,
   lintegral_congr_ae (ae.mono fun _ h=>by
    rw[← s1g_y (fun _=>s1g_q _) (s1g_p1 h).summable,(s1g_p1 h).tsum_eq]),
   ← s1g_o (Integrable.integral_prod_right (f:=fun q=>‖W q‖^2)
    W2) (s1g_f fun _=>integral_nonneg fun _=>s1g_q _),←integral_prod_symm (fun q=>‖W q‖^2) W2]
  exact congr_arg _ (hs.integral_comp e.symm.measurableEmbedding fun x=>‖w x‖^2)
private theorem s1_periodic_parseval {d} {v} (hv : MemLp v 2 (s1g_m d)) :
  HasSum (fun n => ‖s1g_c v n‖ ^ 2) (∫ x in s1g_U d, v x ^ 2) := by
 convert s1g_pC hv.ofReal using 1 <;> simp[s1g_fq]
private abbrev s1g_pp {d} := @s1_periodic_parseval d
private theorem s1_fourierCoeff_eq_zero_ae {d} {v}
  (hv : MemLp v 2 (s1g_m d)) (h0 : ∀ n, s1g_c v n = 0) : ∀ᵐ x ∂s1g_m d, v x = 0 := by
 have p:=s1g_pp hv;simp only[h0,norm_zero,zero_pow two_ne_zero] at p
 exact((integral_eq_zero_iff_of_nonneg_ae (s1g_f fun x=>s1g_q (v x))
  hv.integrable_sq).mp (p.unique hasSum_zero)).mono fun _=>sq_eq_zero_iff.mp
private theorem s1_fourierCoeff_eq_zero_of_cont {d} {v}
  (hp : s1g_P d v) (hc : s1g_C v) (h0 : ∀ n, s1g_c v n = 0) : ∀ x, v x = 0 := by
 let U:Set (s1g_x d):=Set.univ.pi fun _=>Set.Ioo (0:ℝ) 1
 have cl:=EqOn.closure (s:=U) (fun x hx=>by_contra fun hn:v x≠0 =>
  (((isOpen_set_pi Set.finite_univ fun _ _=>isOpen_Ioo).inter
   (isOpen_ne_fun hc s1g_B)).measure_pos volume ⟨x,hx,hn⟩).ne' <| by
   have mz:=measure_mono_null (Set.inter_subset_right (s:=U))
    (s1_fourierCoeff_eq_zero_ae (s1g_pm hc) h0)
   rwa[Measure.restrict_apply' (s1_unitCube_measurableSet d),Set.inter_eq_left.mpr
    (show U∩_⊆s1g_U d from Set.inter_subset_left.trans fun _ h j _ =>
     Set.Ioo_subset_Ico_self (h j ⟨⟩))] at mz) hc s1g_B
 exact fun x=>s1g_fr hp x▸cl (by
  rw[closure_pi_set];intro _ _;rw[closure_Ioo zero_ne_one]
  exact⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩)
private theorem s1_fourierCoeff_neg {d} (v : s1g_v d) (n) : s1g_c v (-n) = starRingEnd ℂ (s1g_c v
 n) := by
 simp only[s1g_fq,← integral_conj,map_mul,Complex.conj_ofReal,← s1_expMode_neg,neg_neg]
private abbrev s1g_fn {d} := @s1_fourierCoeff_neg d
private theorem s1_fourierCoeff_norm_le {d} (v) (n) : ‖s1g_c v n‖ ≤ ∫ x in s1g_U d, |v x| :=
 s1g_fq v n▸(norm_integral_le_integral_norm _).trans_eq (by simp[s1g_N,norm_real])
private lemma s1g_ie {d} {v : s1g_v d} (hv : IntegrableOn v (s1g_U d))
  (n) : IntegrableOn (fun x => (v x : ℂ) * s1g_e n x) (s1g_U d) :=
 hv.norm.mono' ((Complex.continuous_ofReal.comp_aestronglyMeasurable hv.1).mul
  (s1g_ec n).aestronglyMeasurable) (s1g_f fun _=>by simp[s1g_N])
private theorem s1_fourierCoeff_add {d} {u v}
  (hu : IntegrableOn u (s1g_U d)) (hv : IntegrableOn v (s1g_U d)) (n) :
  s1g_c (fun x => u x + v x) n = s1g_c u n + s1g_c v n := by
 simp_rw[s1g_fq,Complex.ofReal_add,add_mul];exact integral_add (s1g_ie hu _) (s1g_ie hv _)
private theorem s1_fourierCoeff_sub {d} {u v}
  (hu : IntegrableOn u (s1g_U d)) (hv : IntegrableOn v (s1g_U d)) (n) :
  s1g_c (fun x => u x - v x) n = s1g_c u n - s1g_c v n := by
 simp_rw[s1g_fq,Complex.ofReal_sub,sub_mul];exact integral_sub (s1g_ie hu _) (s1g_ie hv _)
private abbrev s1g_F {d} := @s1_fourierCoeff_sub d
private theorem s1_fourierCoeff_smul {d} (a) (v : s1g_v d) (n) :
  s1g_c (fun x => a * v x) n = (a : ℂ) * s1g_c v n := by
 simp only[s1g_fq,Complex.ofReal_mul,mul_assoc];exact s1g_g _ _
private lemma s1g_fs {d} {v} (hp : s1g_P d v) (y)
  (n) : s1g_c (fun x => v (x + y)) n = s1g_e n y * s1g_c v n := by
 simp_rw[s1g_fq,show ∀ x,(v (x+y):ℂ)*s1g_e (-n) x =
  s1g_e n y*((v (x+y):ℂ)*s1g_e (-n) (x+y)) from fun x=>by
   rw[s1_expMode_add_arg,mul_left_comm (s1g_e n y),mul_left_comm (s1g_e n y),
    ← s1_expMode_add_mode];simp[s1g_e,s1_expMode]]
 rw[s1g_g,s1g_ih (f:=fun x=>(v x:ℂ)*s1g_e (-n) x) (fun x m=>by simp only[hp x m,s1g_ep]) y]
private theorem s1_fourierCoeff_hermitian_finset {d} (F : Finset (s1g_z d))
  (hF : ∀ n ∈ F, -n ∈ F) (c : (s1g_z d) → ℂ) (hc : ∀ n ∈ F, c (-n) = s1g_s (c n)) (m) :
  s1g_c (fun x => ∑ n ∈ F, (c n * s1g_e n x).re) m = if m ∈ F then c m else 0 := by
 have:=(s1g_V d).2
 simp_rw[s1g_fq,show ∀ x,((∑ n∈F,(c n*s1g_e n x).re:ℝ):ℂ) =
  ∑ n∈F,c n*s1g_e n x from fun x=>Complex.re_sum F _▸Complex.conj_eq_iff_re.mp
   ((map_sum _ _ _).trans (sum_bij (fun n _=>-n) hF (fun _ _ _ _=>neg_inj.mp)
    (fun n hn=>⟨-n,hF n hn,neg_neg n⟩) fun n hn=>by
     rw[map_mul,← hc n hn,← s1_expMode_neg])),sum_mul]
 rw[integral_finsetSum _ fun n _=>.of_bound (f:=fun x=>c n*s1g_e n x *
  s1g_e (-m) x) (by have:=@s1g_ec d;fun_prop) ‖c n‖ (s1g_f fun _=>by simp[s1g_N])]
 simp_rw[mul_assoc,s1g_g,s1_expMode_orthog,mul_ite,mul_one,mul_zero,sum_ite_eq']
private abbrev s1g_hf {d} := @s1_fourierCoeff_hermitian_finset d
private lemma s1g_ht {d} {c : (s1g_z d) → ℂ} (hc : ∀ n, c (-n) = s1g_s (c n))
  (hs : s1g_A fun n => ‖c n‖) (x) :
  ((∑' n, (c n * s1g_e n x).re : ℝ) : ℂ) = ∑' n, c n * s1g_e n x := by
 rw[show(∑' n,(c n*s1g_e n x).re)=(∑' n,c n*s1g_e n x).re from
  (Complex.reCLM.map_tsum (f:=fun n=>c n*s1g_e n x)
   (.of_norm (by simpa[s1g_N] using hs))).symm]
 refine Complex.conj_eq_iff_re.mp ((Complex.conj_tsum _).trans ?_);rw[← (Equiv.neg (s1g_z
  d)).tsum_eq]
 exact tsum_congr fun n=>by simp[hc n,s1_expMode_neg]
private theorem s1_fourierCoeff_hermitian_tsum {d} (c : (s1g_z d) → ℂ)
  (hc : ∀ n, c (-n) = s1g_s (c n)) (hs : s1g_A (fun n => ‖c n‖)) (m) :
  s1g_c (fun x => ∑' n, (c n * s1g_e n x).re) m = c m := by
 simp_rw[s1g_fq,s1g_ht hc hs,← tsum_mul_right]
 rw[integral_tsum (f:=fun n x=>c n*s1g_e n x*s1g_e (-m) x)
  (fun _=>by have:=@s1g_ec d;fun_prop) (ne_top_of_le_ne_top
   ((s1g_y (fun _=>s1g_b _) hs).symm▸ofReal_ne_top) <|
   ENNReal.tsum_le_tsum fun n=>(lintegral_mono fun _=>by
    simp only[← ofReal_norm,norm_mul,s1g_N,mul_one];exact le_rfl).trans_eq
    (by simp[(s1g_V d).1]))]
 simp_rw[mul_assoc,s1g_g,s1_expMode_orthog,mul_ite,mul_one,mul_zero,tsum_ite_eq]
private theorem s1_fourier_inversion {d} {v} (hp : s1g_P d v) (hc : s1g_C v)
  (hs : s1g_A (fun n => ‖s1g_c v n‖)) (x) : v x = (∑' n, (s1g_c v n * s1g_e n x).re) ∧
   (v x : ℂ) = ∑' n, s1g_c v n * s1g_e n x := by
 let w (y:s1g_x d):=∑' n,(s1g_c v n*s1g_e n y).re
 have wc:s1g_C w:=continuous_tsum (fun _=>by have:=@s1g_ec d;fun_prop)
  hs fun _ _=>(abs_re_le_norm _).trans_eq (by simp[s1g_N])
 have wp:s1g_P d w:=fun _ _=>tsum_congr fun _=>by rw[s1g_ep]
 have e:v x=w x:=sub_eq_zero.mp <| s1_fourierCoeff_eq_zero_of_cont (v:=fun y=>v y-w y)
  (fun y m=>by simp[hp y m,wp y m]) (hc.sub wc) (fun n=>by
   rw[s1g_F (s1g_pi hc) (s1g_pi wc),s1_fourierCoeff_hermitian_tsum _ (s1g_fn v) hs,sub_self]) x
 exact⟨e,e▸s1g_ht (s1g_fn v) hs x⟩
private lemma s1g_es {d} (n : s1g_z d) (j) (r : ℝ) :
  s1g_e n (Pi.single j r) = Complex.exp (2 * π * I * n j * r) := by
 unfold s1_expMode;congr 1
 rw[Fintype.sum_eq_single j fun i h=>by simp[Pi.single_eq_of_ne h]];simp[mul_assoc]
private theorem s1_fourierCoeff_partial_deriv {d} {v}
  (hp : s1g_P d v) (hc : ContDiff ℝ 1 v) (j) (n) :
  s1g_c (fun x => deriv (fun r => v (update x j r)) (x j)) n =
   2 * (π : ℂ) * I * (n j : ℂ) * s1g_c v n := by
 cases d with | zero=>exact j.elim0 | succ m =>
 let dv (x:Fin (m+1)→ℝ):=fderiv ℝ v x (Pi.single j 1)
 have d1:∀ x r,HasDerivAt (fun s=>v (update x j s)) (dv (update x j r)) r:=fun x r =>
  (hc.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt r <|
   (show update x j=fun s=>x+(s-x j)•Pi.single j (1:ℝ) by
    ext s i;by_cases e:i=j <;> simp[e])▸by
    simpa using (((hasDerivAt_id' r).sub_const (x j)).smul_const (Pi.single j (1:ℝ))).const_add x
 let c:ℂ:=2*π*I*n j;let e:=MeasurableEquiv.piFinSuccAbove (fun _=>ℝ) j
 have mp:=s1g_sp j;have i1:=s1g_ie (s1g_pi (v:=dv) ((hc.continuous_fderiv one_ne_zero).clm_apply
  s1g_B)) (-n)
 have i2:=(s1g_ie (s1g_pi hc.continuous) (-n)).const_mul c;refine sub_eq_zero.mp ?_
 rw[show(fun x=>deriv (fun r=>v (update x j r)) (x j))=dv from
   funext fun x=>by simpa[update_eq_self] using (d1 x (x j)).deriv,
  s1g_fq,s1g_fq,← s1g_g,← integral_sub i1 i2,
  ← mp.integral_comp e.symm.measurableEmbedding,integral_prod_symm
   (fun q=>(dv (e.symm q):ℂ)*s1g_e (-n) (e.symm q)-c*(v (e.symm q)*s1g_e (-n)
    (e.symm q))) (mp.integrable_comp_of_integrable (i1.sub i2))]
 refine integral_eq_zero_of_ae (s1g_f fun y=>?_);let z:Fin (m+1)→ℝ:=j.insertNth 0 y
 have es:∀ s,s1g_e (-n) (update z j s)=Complex.exp (-c*s) *
   s1g_e (fun i=>-n (j.succAbove i)) y:=fun s=>by
  simp only[s1_expMode,← Complex.exp_add,z,j.update_insertNth];congr 1
  rw[j.sum_univ_succAbove,mul_add];simp[c];ring
 simp only[integral_Ico_eq_integral_Ioo,← integral_Ioc_eq_integral_Ioo,
  ← s1g_il zero_le_one,show ∀ t,e.symm (t,y)=update z j t from fun _=>by
   simp[e,z,MeasurableEquiv.piFinSuccAbove_symm_apply];rfl]
 have de:∀ t,HasDerivAt (fun s=>s1g_e (-n) (update z j s))
   (-c*s1g_e (-n) (update z j t)) t:=fun t=>by
  simp_rw[es];exact(((hasDerivAt_exp (-c*t)).comp t
   ((Complex.ofRealCLM.hasDerivAt (x:=t)).const_mul (-c))).mul_const _).congr_deriv (by simp;ring)
 rw[s1g_d (f:=fun s=>(v (update z j s):ℂ)*s1g_e (-n)
   (update z j s)) (fun t _=>((d1 z t).ofReal_comp.mul (de t)).congr_deriv (by ring))
  ((s1g_ii (by have:=s1g_ec (-n);have:=hc.continuous;fun_prop)) 0 1),show update z j 1=fun i=>z
   i+((Pi.single j 1:_→ℤ) i:ℝ) by
   ext i;by_cases h:i=j <;> simp[z,h],show update z j 0=z by simp[z],hp,s1g_ep,
  sub_self,Pi.zero_apply]
private theorem s1_japaneseBracket_one_le {d} (n : s1g_z d) : 1 ≤ s1g_j n := le_sqrt_of_sq_le <| by
 nlinarith[sum_nonneg fun j (_:j∈univ)=>s1g_q (n j:ℝ),s1g_q (2*π)]
private abbrev s1g_J {d} := @s1_japaneseBracket_one_le d
private lemma s1g_jp {d} (n : s1g_z d) : 0 < s1g_j n := zero_lt_one.trans_le (s1g_J n)
private theorem s1_japaneseBracket_neg {d} (n : s1g_z d) :
  s1g_j (-n) = s1g_j n := by simp [s1g_j, japaneseBracket]
private lemma s1g_jn {d} (n : s1g_z d) (r : ℝ) : 0 ≤ s1g_j n ^ r :=
 (rpow_pos_of_pos (s1g_jp n) r).le
private lemma s1g_js {d} (n : s1g_z d) (s : ℝ) : s1g_j n ^ (2 * s) = (s1g_j n ^ s) ^ 2 := by
 rw[← s1g_r,← rpow_mul (s1g_jp n).le];congr 1;ring
private lemma s1g_tl {α} {f : α → ℝ} {a : ℝ} (hf : ∀ x, 0 ≤ f x) (h : HasSum f a)
  {ε} (hε : 0 < ε) : ∃ S : Finset α, ∀ T, S ⊆ T → a - ∑ x ∈ T, f x < ε :=
 let⟨S,hS⟩:=eventually_atTop.mp (tendsto_nhds.mp h ε hε)
 ⟨S,fun T hT=>by have u:=hS T hT;rw[dist_eq,abs_of_nonpos (sub_nonpos.mpr
  ((h.summable.sum_le_tsum T fun x _=>hf x).trans_eq h.tsum_eq))] at u;linarith⟩
private def s1g_sh (d j : ℕ) : Finset (s1g_z d) :=
 (Fintype.piFinset fun _:Fin d=>Icc (-(2^j:ℤ)) (2^j)).filter
  fun n=>(2:ℝ)^j≤s1g_j n∧s1g_j n<(2:ℝ)^(j+1)
private lemma s1g_jc {d} (n) (i : Fin d) : 2 * π * |(n i : ℝ)| ≤ s1g_j n := le_sqrt_of_sq_le <| by
 rw[mul_pow,sq_abs];linarith[s1g_L (single_le_sum (fun k _=>s1g_q (n k:ℝ)) (mem_univ i))
  (s1g_q (2*π))]
private lemma s1g_ms {d j} {n} :
  n ∈ s1g_sh d j ↔ (2 : ℝ) ^ j ≤ s1g_j n ∧ s1g_j n < (2 : ℝ) ^ (j + 1) := by
 simp only[s1g_sh,mem_filter,Fintype.mem_piFinset,mem_Icc]
 exact⟨And.right,fun h=>⟨fun i=>abs_le.mp (by exact_mod_cast (by
  nlinarith[s1g_jc n i,h.2,two_le_pi,abs_nonneg (n i:ℝ),pow_succ' (2:ℝ) j]:|(n i:ℝ)|≤2^j)),h⟩⟩
private lemma s1g_ch (d j : ℕ) : ((s1g_sh d j).card : ℝ) ≤ 3 ^ d * ((2 : ℝ) ^ d) ^ j :=
 (Nat.cast_le.mpr <| (card_filter_le _ _).trans (by
  simp only[Fintype.card_piFinset,Int.card_Icc,sub_neg_eq_add,prod_const,card_fin]
  refine Nat.pow_le_pow_left (m:=3*2^j) ?_ d;have:=Nat.one_le_pow j 2 zero_lt_two
  have:(2^j+1+2^j:ℤ)=(2*2^j+1:ℕ):=by push_cast;ring
  omega)).trans_eq (by push_cast;rw[mul_pow,pow_right_comm])
private def s1g_ix {d} (n : s1g_z d) : ℕ := Nat.log 2 ⌊s1g_j n⌋₊
private lemma s1g_mi {d} (n) : n ∈ s1g_sh d (s1g_ix n) := by
 have p:=(Nat.floor_pos.mpr (s1g_J n)).ne'
 exact s1g_ms.mpr ⟨(by exact_mod_cast Nat.pow_log_le_self 2 p:(2:ℝ)^s1g_ix n≤_).trans
  (Nat.floor_le (s1g_jp n).le),(Nat.lt_floor_add_one _).trans_le
  (by exact_mod_cast Nat.lt_pow_succ_log_self one_lt_two _)⟩
private lemma s1g_dj (d) {a b} (h : a ≠ b) : Disjoint (s1g_sh d a) (s1g_sh d b) :=
 disjoint_left.mpr fun _ u v=>by
  rcases lt_or_gt_of_ne h with h | h
  · linarith[(s1g_ms.mp u).2,(s1g_ms.mp v).1,(pow_le_pow_right₀ one_le_two h:(2:ℝ)^(a+1)≤2^b)]
  · linarith[(s1g_ms.mp v).2,(s1g_ms.mp u).1,(pow_le_pow_right₀ one_le_two h:(2:ℝ)^(b+1)≤2^a)]
private theorem s1_lattice_rpow_summable {d : ℕ} {r} (hr : (d : ℝ) < r) :
  s1g_A (fun n : s1g_z d => s1g_j n ^ (-r)) := by
 have hg:=(s1g_6 (by positivity:(0:ℝ)≤2^(d-r))
  (s1g_7 one_lt_two (by linarith))).mul_left ((3:ℝ)^d)
 exact s1g_X (fun n=>s1g_jn n _) fun F =>
  (((sum_le_sum_of_subset_of_nonneg (fun n hn=>mem_biUnion.mpr
   ⟨s1g_ix n,mem_range.mpr (Nat.lt_succ_of_le (le_sup hn)),s1g_mi n⟩)
   fun m _ _=>s1g_jn m _).trans_eq (sum_biUnion fun _ _ _ _=>s1g_dj d)).trans
   (s1g_u fun j _=>((s1g_u fun _ hn=>rpow_le_rpow_of_nonpos (by positivity)
    (s1g_ms.mp hn).1 (neg_nonpos.mpr (d.cast_nonneg.trans hr.le))).trans
    (by have:=s1g_R (s1g_ch d j) (by positivity:0≤((2:ℝ)^j)^(-r))
        simpa using this)).trans_eq
    (by simp only[mul_assoc,← s1g_r,← rpow_mul zero_le_two,← rpow_add two_pos]
        congr 2;ring))).trans (hg.sum_le_tsum _ fun _ _=>by positivity)
private theorem s1_lattice_rpow_not_summable {d : ℕ} (hd : 1 ≤ d) :
  ¬ s1g_A (fun n : s1g_z d => s1g_j n ^ (-(d : ℝ))) := fun hs => by
 let S (k:ℕ):Finset (s1g_z d):=Fintype.piFinset fun _=>Icc (2^k) (2^(k+1)-1)
 let c₀:ℝ:=(18*d)^(-(d:ℝ));have hc:0<c₀:=by positivity
 have dp:(1:ℝ)≤d:=by exact_mod_cast hd
 have hb:∀ k,c₀≤∑ n∈S k,s1g_j n^(-(d:ℝ)):=fun k=>(le_of_eq <| by
  have cd:(S k).card=(2^k)^d:=by
   simp only[S,Fintype.card_piFinset,Int.card_Icc,prod_const,card_fin,
    show(2:ℤ)^(k+1)-1+1-2^k=(2^k:ℕ) by push_cast;ring,Int.toNat_natCast]
  rw[sum_const,cd,nsmul_eq_mul,mul_rpow (by positivity) (by positivity),Nat.cast_pow,
   Nat.cast_pow,Nat.cast_ofNat,← s1g_r ((2:ℝ)^k),mul_left_comm,
   ← rpow_add (by positivity),add_neg_cancel,rpow_zero,mul_one]).trans <|
  s1g_u fun n hn=>rpow_le_rpow_of_nonpos (s1g_jp n) ((sqrt_le_left (show(0:ℝ)≤18*d*2^k by
   positivity)).mpr <| by
    have q:∑ j,(n j:ℝ)^2≤d*(2*2^k)^2:=(s1g_u fun j _=>by
     obtain⟨u,v⟩:=mem_Icc.mp (Fintype.mem_piFinset.mp hn j)
     exact s1g_w (by exact_mod_cast (by positivity:(0:ℤ)≤2^k).trans u)
      (by exact_mod_cast (by rw[pow_succ'] at v;omega:n j≤2*2^k) :
       (n j:ℝ)≤2*2^k) 2).trans_eq (by simp)
    nlinarith[one_le_pow₀ (a:=(2:ℝ)) one_le_two (n:=k),s1g_L q (s1g_q (2*π)),s1g_R
      (by nlinarith[pi_le_four,pi_pos]:(2*π)^2≤64)
      (by positivity:(0:ℝ)≤d*(2*2^k)^2),
     s1g_R (by nlinarith:(d:ℝ)≤d^2) (s1g_q ((2:ℝ)^k))]) (neg_nonpos.mpr d.cast_nonneg)
 obtain⟨M,hM⟩:=exists_nat_gt ((∑' n:s1g_z d,s1g_j n^(-(d:ℝ)))/c₀)
 have hu:=((s1g_u fun k (_:k∈range M)=>hb k).trans_eq (sum_biUnion fun a _ b _ h =>
  disjoint_left.mpr fun n u v=>by
   have p:=mem_Icc.mp (Fintype.mem_piFinset.mp u ⟨0,hd⟩)
   have q:=mem_Icc.mp (Fintype.mem_piFinset.mp v ⟨0,hd⟩)
   rcases lt_or_gt_of_ne h with h | h <;>
    have:=pow_le_pow_right₀ (a:=(2:ℤ)) one_le_two (Nat.succ_le_of_lt h) <;> omega).symm)
  |>.trans (hs.sum_le_tsum _ fun m _=>s1g_jn m _)
 simp only[sum_const,card_range,nsmul_eq_mul] at hu;linarith[(div_lt_iff₀ hc).mp hM]
private lemma s1g_lp {d} {f g} (hf : MemLp f 2 (s1g_m d)) (hg : MemLp g 2 (s1g_m d)) :
  ‖hf.toLp f - hg.toLp g‖ ^ 2 = ∫ x in s1g_U d, (f x - g x) ^ 2 := by
 rw[← MemLp.toLp_sub,← real_inner_self_eq_norm_sq,L2.inner_def]
 exact integral_congr_ae ((hf.sub hg).coeFn_toLp.mono fun _ h=>by simp[h,sq])
private lemma s1g_l2 {d} {f} (hf : MemLp f 2 (s1g_m d)) :
  ‖hf.toLp f‖ = sqrt (∫ x in s1g_U d, f x ^ 2) := by
 have:=(s1g_V d).2
 rw[eq_comm,sqrt_eq_iff_eq_sq (integral_nonneg fun _=>s1g_q _) (s1g_b _)]
 simpa using (s1g_lp hf (memLp_const 0)).symm
private lemma s1g_ls {d} {ι} (R : Finset ι) (f : ι → s1g_v d) (hf : ∀ i, MemLp (f i) 2 (s1g_m d)) :
  sqrt (∫ x in s1g_U d, (∑ i ∈ R, f i x) ^ 2) ≤ ∑ i ∈ R, sqrt (∫ x in s1g_U d, f i x ^ 2) := by
 classical
 simp_rw[← fun i=>s1g_l2 (hf i),← s1g_l2 (memLp_finsetSum R fun i _=>hf i)]
 refine(le_of_eq (congr_arg norm ?_)).trans (norm_sum_le R _)
 induction R using Finset.induction_on with
 | empty=>exact MemLp.toLp_zero _
 | insert a s ha ih =>
  exact((MemLp.toLp_congr _ _ (s1g_f fun _=>sum_insert ha)).trans
   (MemLp.toLp_add (hf a) (memLp_finsetSum s fun i _=>hf i))).trans (by rw[ih,sum_insert ha])
private lemma s1g_wn {d} (s : ℝ) (c : (s1g_z d) → ℂ) (n) :
  0 ≤ s1g_j n ^ (2 * s) * ‖c n‖ ^ 2 := s1g_a (s1g_jn n _) (s1g_q _)
private lemma s1g_sq {d} {s} {v}
  (hs : s1g_A fun n => s1g_j n ^ (2 * s) * ‖s1g_c v n‖ ^ 2) (F : Finset (s1g_z d)) :
  ∑ n ∈ F, s1g_j n ^ (2 * s) * ‖s1g_c v n‖ ^ 2 ≤ s1g_n d s v ^ 2 := by
 rw[sobolevNorm,sq_sqrt (tsum_nonneg (s1g_wn s _))]
 exact hs.sum_le_tsum F fun m _=>s1g_wn s _ m
private lemma s1g_hi {d} {v} (hv : MemLp v 2 (s1g_m d)) (c : (s1g_z d) → ℂ) (F : Finset (s1g_z d))
  (hf : ∀ n, ‖s1g_c v n‖ ^ 2 = if n ∈ F then ‖c n‖ ^ 2 else 0) :
  (∫ x in s1g_U d, v x ^ 2) = ∑ n ∈ F, ‖c n‖ ^ 2 :=
 (((hasSum_sum_of_ne_finset_zero fun _ h=>if_neg h).unique
  ((s1g_pp hv).congr_fun fun n=>(hf n).symm)).symm).trans
  (sum_congr rfl fun _ h=>if_pos h)
private lemma s1g_tm {d} (F : Finset (s1g_z d)) (c : (s1g_z d) → ℂ) :
  MemLp (fun x => ∑ n ∈ F, (c n * s1g_e n x).re) 2 (s1g_m d) :=
 s1g_pm (by have:=@s1g_ec d;fun_prop)
private def s1g_bl (d J : ℕ) : Finset (s1g_z d) := (range (J + 1)).biUnion (s1g_sh d)
private lemma s1g_bi {d K} {n} (h : s1g_ix n ≤ K) : n ∈ s1g_bl d K :=
 mem_biUnion.mpr ⟨_,mem_range.mpr (Nat.lt_succ_of_le h),s1g_mi _⟩
private lemma s1g_bf (d J : ℕ) {c : (s1g_z d) → ℂ} (hc : ∀ n, c (-n) = s1g_s (c n))
  (n) : s1g_c (fun x => ∑ m ∈ s1g_bl d J, (c m * s1g_e m x).re) n =
   if n ∈ s1g_bl d J then c n else 0 :=
 s1g_hf _ (fun _ h=>let⟨j,u,w⟩:=mem_biUnion.mp h
  mem_biUnion.mpr ⟨j,u,s1g_ms.mpr (by simpa[s1_japaneseBracket_neg] using s1g_ms.mp w)⟩)
  c (fun m _=>hc m) n
private theorem s1_sobolev_of_hermitian_coeffs {d} {s} (hs : 0 ≤ s)
  (c : (s1g_z d) → ℂ) (hc : ∀ n, c (-n) = s1g_s (c n))
  (hsum : s1g_A (fun n => s1g_j n ^ (2 * s) * ‖c n‖ ^ 2)) :
  ∃ v, s1g_S d s v ∧ ∀ n, s1g_c v n = c n := by
 have:=(s1g_V d).2
 have c2:=hsum.of_nonneg_of_le (fun _=>s1g_q _) fun n =>
  le_mul_of_one_le_left (s1g_q _) (one_le_rpow (s1g_J n) (by linarith))
 let pm (K:ℕ):=s1g_tm (s1g_bl d K) c;let L (K:ℕ):=(pm K).toLp _
 obtain⟨vL,hv⟩:=cauchySeq_tendsto_of_complete <| cauchySeq_iff.mpr fun ε hε =>
  let⟨S,hS⟩:=s1g_tl (fun _=>s1g_q _) c2.hasSum (sq_pos_of_pos hε)
  have bd:∀ {K M},S.sup s1g_ix≤M→M≤K→dist (L K) (L M)<ε:=fun {K M} hM hMK=>by
   have bm:s1g_bl d M⊆s1g_bl d K:=fun _ q=>let⟨j,u,w⟩:=mem_biUnion.mp q
    mem_biUnion.mpr ⟨j,range_mono (Nat.succ_le_succ hMK) u,w⟩
   have eq:=(s1g_lp (pm K) (pm M)).trans <| s1g_hi ((pm K).sub (pm M)) c
    (s1g_bl d K \ s1g_bl d M) fun n=>by
     change ‖s1g_c (fun x=>_-_) n‖^2=_
     rw[s1g_F ((pm K).integrable s1g_2) ((pm M).integrable s1g_2),s1g_bf d K hc,s1g_bf d M hc]
     by_cases b:n∈s1g_bl d M <;> [simp[b,bm b];by_cases a:n∈s1g_bl d K <;> simp[a,b]]
   have u:=(sum_union (f:=fun n=>‖c n‖^2) (s₁:=s1g_bl d M) (s₂:=s1g_bl d K \ s1g_bl d M)
    disjoint_sdiff).symm.trans_le (c2.sum_le_tsum _ fun _ _=>s1g_q _)
   rw[dist_eq_norm];nlinarith[s1g_b (L K-L M),hS _ fun n hn=>s1g_bi ((le_sup hn).trans hM)]
  ⟨S.sup s1g_ix,fun K hK M hM=>(le_total M K).elim (bd hM) fun h=>dist_comm (L K) (L M)▸bd hK h⟩
 let v (x:s1g_x d):=(vL:s1g_v d) fun j=>fract (x j)
 have va:v =ᵐ[s1g_m d] vL:=(s1g_3 (s1_unitCube_measurableSet d)).mono fun x hx =>
  congr_arg _ (funext fun j=>Int.fract_eq_self.mpr (hx j ⟨⟩))
 have vm:MemLp v 2 (s1g_m d):=(Lp.memLp vL).ae_eq va.symm
 have vf:∀ n,s1g_c v n=c n:=fun n=>tendsto_nhds_unique
  (tendsto_atTop.mpr fun ε hε=>let⟨K₀,hK⟩:=tendsto_atTop.mp hv ε hε;⟨K₀,fun K h=>by
    have p:=s1g_pp ((pm K).sub vm);rw[dist_eq_norm,← s1g_F ((pm K).integrable s1g_2)
     (vm.integrable s1g_2)]
    exact(le_of_sq_le_sq ((p.summable.le_tsum n fun _ _=>s1g_q _).trans_eq (p.tsum_eq.trans
     ((s1g_lp (pm K) vm).symm.trans (by rw[Lp.ext (vm.coeFn_toLp.trans va)]))))
     (s1g_b _)).trans_lt (by simpa only[dist_eq_norm] using hK K h)⟩)
  (tendsto_const_nhds.congr' ((eventually_ge_atTop _).mono fun K h =>
   ((s1g_bf d K hc n).trans (if_pos (s1g_bi h))).symm))
 exact⟨v,⟨fun _ _=>congr_arg (vL:s1g_v d) (funext fun _=>Int.fract_add_intCast _ _),
  vm,by simpa[vf] using hsum⟩,vf⟩
private theorem s1_sobolevNorm_add_le {d} (s : ℝ) {u v}
  (hu : IntegrableOn u (s1g_U d)) (hv : IntegrableOn v (s1g_U d))
  (hsu : s1g_A (fun n => s1g_j n ^ (2 * s) * ‖s1g_c u n‖ ^ 2))
  (hsv : s1g_A (fun n => s1g_j n ^ (2 * s) * ‖s1g_c v n‖ ^ 2)) : s1g_A (fun n : s1g_z d =>
   s1g_j n ^ (2 * s) * ‖s1g_c (fun x => u x + v x) n‖ ^ 2) ∧
   s1g_n d s (fun x => u x + v x) ≤ s1g_n d s u + s1g_n d s v := by
 let a (n:s1g_z d):=s1g_j n^s*‖s1g_c u n‖;let b (n:s1g_z d):=s1g_j n^s*‖s1g_c v n‖
 have hf:∀ F:Finset (s1g_z d),∑ n∈F,s1g_j n^(2*s) *
   ‖s1g_c (fun x=>u x+v x) n‖^2≤(s1g_n d s u+s1g_n d s v)^2:=fun F=>by
  have q:∀ {w},s1g_A (fun n=>s1g_j n^(2*s)*‖s1g_c w n‖^2) →
    ∑ n∈F,(s1g_j n^s*‖s1g_c w n‖)^2≤s1g_n d s w^2:=fun h =>
   (sum_congr rfl fun _ _=>by simp[mul_pow,s1g_js]).trans_le (s1g_sq h F)
  have hc:∑ n∈F,a n*b n≤s1g_n d s u*s1g_n d s v:=s1g_cs F a b (s1g_k _) (s1g_k _) (q hsu) (q hsv)
  refine(s1g_u fun n _=>show _≤(a n+b n)^2 by
   rw[s1_fourierCoeff_add hu hv,s1g_js,← mul_pow];exact s1g_w (s1g_a (s1g_jn n s) (s1g_b _))
    (mul_add (s1g_j n^s) ‖s1g_c u n‖ ‖s1g_c v n‖ ▸ s1g_L (norm_add_le _ _) (s1g_jn n s)) 2).trans ?_
  have:=q hsu;have:=q hsv;rw[show ∑ n∈F,(a n+b n)^2=∑ n∈F,a n^2 +
   ∑ n∈F,b n^2+2*∑ n∈F,a n*b n by
    simp only[add_sq,sum_add_distrib,mul_assoc,← mul_sum];ring]
  linarith[add_sq (s1g_n d s u) (s1g_n d s v)]
 have m:=s1g_X (s1g_wn s _) hf;exact⟨m,sqrt_le_iff.mpr ⟨add_nonneg (s1g_k _) (s1g_k _),
  m.tsum_le_of_sum_le hf⟩⟩
private theorem s1_sobolev_add {d} {s} {u v} (hu : s1g_S d s u) (hv : s1g_S d s v) :
  s1g_S d s (fun x => u x + v x) ∧ s1g_n d s (fun x => u x + v x) ≤ s1g_n d s u + s1g_n d s v :=
 have:=(s1g_V d).2
 let⟨a,b⟩:=s1_sobolevNorm_add_le s (hu.2.1.integrable s1g_2)
  (hv.2.1.integrable s1g_2) hu.2.2 hv.2.2
 ⟨⟨fun x m=>by simp[hu.1 x m,hv.1 x m],hu.2.1.add hv.2.1,a⟩,b⟩
private theorem s1_sobolev_smul {d} {s} (a) {v} (hv : s1g_S d s v) : s1g_S d s (fun x => a * v x) ∧
   s1g_n d s (fun x => a * v x) = |a| * s1g_n d s v := by
 have e:(fun n=>s1g_j n^(2*s)*‖s1g_c (fun x=>a*v x) n‖^2) =
   fun n=>a^2*(s1g_j n^(2*s)*‖s1g_c v n‖^2):=funext fun n=>by
  rw[s1_fourierCoeff_smul,norm_mul,norm_real,norm_eq_abs,mul_pow,sq_abs];ring
 exact⟨⟨fun x m=>by simp[hv.1 x m],hv.2.1.const_mul a,e▸hv.2.2.mul_left _⟩,by
  unfold sobolevNorm;change sqrt (∑' n,s1g_j n^(2*s)*‖s1g_c _ n‖^2)=_
  rw[e,tsum_mul_left,sqrt_mul (s1g_q a),sqrt_sq_eq_abs]⟩
private theorem s1_sobolev_sub {d} {s} {u v} (hu : s1g_S d s u) (hv : s1g_S d s v) :
  s1g_S d s (fun x => u x - v x) ∧ s1g_n d s (fun x => u x - v x) ≤ s1g_n d s u + s1g_n d s v := by
 obtain⟨n,e⟩:=s1_sobolev_smul (-1) hv;simp only[neg_one_mul,abs_neg,abs_one,one_mul] at n e
 simpa only[← sub_eq_add_neg,e] using s1_sobolev_add hu n
private theorem s1_sobolev_mono {d} {s₁ s₂} (hs : s₁ ≤ s₂) {v} (hv : s1g_S d s₂ v) :
  s1g_S d s₁ v ∧ s1g_n d s₁ v ≤ s1g_n d s₂ v :=
 have l:∀ n,s1g_j n^(2*s₁)*‖s1g_c v n‖^2≤s1g_j n^(2*s₂)*‖s1g_c v n‖^2 :=
  fun n=>s1g_R (rpow_le_rpow_of_exponent_le (s1g_J n) (by linarith)) (s1g_q _)
 have m:=hv.2.2.of_nonneg_of_le (s1g_wn s₁ _) l
 ⟨⟨hv.1,hv.2.1,m⟩,sqrt_le_sqrt (m.tsum_le_tsum l hv.2.2)⟩
private theorem s1_sobolev_complete {d} {s} (hs : 0 ≤ s)
  (vSeq : ℕ → s1g_v d) (hv : ∀ k, s1g_S d s (vSeq k))
  (hcauchy : ∀ ε, 0 < ε → ∃ K, ∀ k l, K ≤ k → K ≤ l →
   s1g_n d s (fun x => vSeq k x - vSeq l x) < ε) : ∃ v, s1g_S d s v ∧ ∀ ε, 0 < ε → ∃ K, ∀ k, K ≤ k →
   s1g_n d s (fun x => vSeq k x - v x) < ε := by
 have:=(s1g_V d).2
 have fs:∀ k l (F:Finset (s1g_z d)),∑ n∈F,s1g_j n^(2*s) *
   ‖s1g_c (vSeq k) n-s1g_c (vSeq l) n‖^2≤s1g_n d s (fun x=>vSeq k x-vSeq l x)^2 :=
  fun k l F=>(sum_congr rfl fun _ _=>by rw[← s1g_F
   ((hv k).2.1.integrable s1g_2) ((hv l).2.1.integrable s1g_2)]).trans_le
   (s1g_sq (s1_sobolev_sub (hv k) (hv l)).1.2.2 F)
 choose c ct using fun n=>cauchySeq_tendsto_of_complete (u:=fun k=>s1g_c (vSeq k) n) <|
  cauchySeq_iff.mpr fun ε hε=>let⟨K,hK⟩:=hcauchy ε hε;⟨K,fun k hk l hl=>by
   rw[dist_eq_norm];exact(le_of_sq_le_sq (b:=s1g_n d s fun x=>vSeq k x-vSeq l x)
    ((le_mul_of_one_le_left (s1g_q _) (one_le_rpow (s1g_J n)
     (s1g_a zero_le_two hs))).trans (by simpa only[sum_singleton] using fs k l {n}))
    (s1g_k _)).trans_lt (hK k l hk hl)⟩
 have ft:∀ {ε:ℝ} {K:ℕ},(∀ k l,K≤k→K≤l→s1g_n d s (fun x=>vSeq k x-vSeq l x)<ε)→∀ k≥K,
   ∀ F:Finset (s1g_z d),∑ n∈F,s1g_j n^(2*s)*‖s1g_c (vSeq k) n-c n‖^2≤ε^2 :=
  fun hK k hk F=>le_of_tendsto (tendsto_finsetSum F fun n _ =>
   ((tendsto_const_nhds.sub (ct n)).norm.pow 2).const_mul _) ((eventually_ge_atTop _).mono
   fun l hl=>(fs k l F).trans (s1g_w (s1g_k _) (hK k l hk hl).le 2))
 obtain⟨K₀,h0⟩:=hcauchy 1 zero_lt_one
 have ds:=s1g_X (fun n=>s1g_a (s1g_jn n _) (s1g_q _)) (ft h0 K₀ le_rfl)
 obtain⟨v,vs,vf⟩:=s1_sobolev_of_hermitian_coeffs hs c
  (fun n=>tendsto_nhds_unique (by have h:=ct (-n);simp_rw[s1g_fn] at h;exact h)
   (Complex.continuous_conj.continuousAt.tendsto.comp (ct n))) <|
  ((ds.add (hv K₀).2.2).mul_left 2).of_nonneg_of_le (s1g_wn s c) fun n=>by
   dsimp only;rw[← mul_add,mul_left_comm];refine s1g_L ?_ (s1g_jn n _)
   have t:=norm_sub_le (s1g_c (vSeq K₀) n) (s1g_c (vSeq K₀) n-c n);rw[sub_sub_cancel] at t
   exact(s1g_w (s1g_b _) t 2).trans
    (by linarith[s1g_q (‖s1g_c (vSeq K₀) n-c n‖-‖s1g_c (vSeq K₀) n‖)])
 exact⟨v,vs,fun ε hε=>let⟨K,hK⟩:=hcauchy (ε/2) (half_pos hε);⟨K,fun k hk =>
  (sqrt_le_iff.mpr ⟨(half_pos hε).le,(s1_sobolev_sub (hv k) vs).1.2.2.tsum_le_of_sum_le fun F =>
   (sum_congr rfl fun n _=>by
    rw[← vf,← s1g_F ((hv k).2.1.integrable s1g_2)
     (vs.2.1.integrable s1g_2)]).trans_le (ft hK k hk F)⟩).trans_lt (half_lt_self hε)⟩⟩
private lemma s1g_em {d : ℕ} {s} (hs : (d : ℝ) / 2 < s) :
  let C := sqrt (∑' n : s1g_z d, s1g_j n ^ (-(2 * s)))
  0<C∧∀ v,s1g_S d s v→s1g_A (fun n=>‖s1g_c v n‖) ∧
   (∑' n,‖s1g_c v n‖)≤C*s1g_n d s v∧(s1g_C v→∀ x,|v x|≤C*s1g_n d s v):=by
 have hw:s1g_A fun n:s1g_z d=>s1g_j n^(-(2*s)):=s1_lattice_rpow_summable (by linarith)
 intro C;have hC:0<C:=sqrt_pos.mpr <| (rpow_pos_of_pos (s1g_jp (0:s1g_z d)) _).trans_le
  (hw.le_tsum 0 fun m _=>s1g_jn m _)
 refine⟨hC,fun v hv=>?_⟩
 have hf:∀ F:Finset (s1g_z d),∑ n∈F,‖s1g_c v n‖≤C*s1g_n d s v:=fun F =>
  (sum_congr rfl fun n _=>show ‖s1g_c v n‖=s1g_j n^(-s)*(s1g_j n^s*‖s1g_c v n‖) by
   rw[← mul_assoc,← rpow_add (s1g_jp n),neg_add_cancel,rpow_zero,one_mul]).trans_le <|
   s1g_cs F _ _ hC.le (s1g_k _)
    ((sum_congr rfl fun n _=>by rw[← s1g_js,mul_neg]).trans_le ((hw.sum_le_tsum F
     fun m _=>s1g_jn m _).trans_eq (sq_sqrt (tsum_nonneg fun m=>s1g_jn m _)).symm))
    ((sum_congr rfl fun n _=>by rw[mul_pow,← s1g_js]).trans_le (s1g_sq hv.2.2 F))
 have l:=s1g_X (fun _=>s1g_b _) hf;have t:=l.tsum_le_of_sum_le hf
 exact⟨l,t,fun hc x=>by
  rw[← norm_eq_abs,← norm_real,(s1_fourier_inversion hv.1 hc l x).2]
  exact(norm_tsum_le_tsum_norm (by simpa[s1g_N] using l)).trans (by simpa[s1g_N] using t)⟩
private theorem s1_sobolev_algebra {d : ℕ} {s} (hs : (d : ℝ) / 2 < s) : ∃ A, 0 < A ∧ ∀ u v,
   s1g_C u → s1g_C v → s1g_S d s u → s1g_S d s v → s1g_S d s (fun x => u x * v x) ∧
    s1g_n d s (fun x => u x * v x) ≤ A * s1g_n d s u * s1g_n d s v := by
 have s0:0<s:=(by positivity:(0:ℝ)≤d/2).trans_lt hs
 have hw:s1g_A fun n:s1g_z d=>s1g_j n^(-(2*s)):=s1_lattice_rpow_summable (by linarith)
 obtain⟨hC,ce⟩:=s1g_em (d:=d) hs;set C:=sqrt (∑' n:s1g_z d,s1g_j n^(-(2*s)))
 let A:ℝ:=2^(s+1)*C;refine⟨A,by positivity,fun u v cu cv hu hv=>?_⟩
 obtain⟨lu,_,us⟩:=ce u hu;obtain⟨lv,_,_⟩:=ce v hv;have h1:∀ {a b:s1g_z d},s1g_j a≤s1g_j b →
   (s1g_j (a+b)^s/(s1g_j a^s*s1g_j b^s))^2≤(2^s)^2*s1g_j a^(-(2*s)):=fun {a b} h=>by
  have q:∑ j,((a+b) j:ℝ)^2≤2*(∑ j,(a j:ℝ)^2+∑ j,(b j:ℝ)^2):=by
   rw[← sum_add_distrib,mul_sum];exact s1g_u fun j _=>by
    simp only[Pi.add_apply,Int.cast_add];nlinarith[s1g_q ((a j:ℝ)-b j)]
  have pa:=s1g_jp a;have pb:=s1g_jp b;have pab:=s1g_jp (a+b)
  have ea:s1g_j a^2=_:=sq_sqrt (by positivity);have eb:s1g_j b^2=_:=sq_sqrt (by positivity)
  have t:s1g_j (a+b)≤2*s1g_j b:=(sqrt_le_left (by positivity)).mpr
   (by nlinarith[s1g_L q (s1g_q (2*π)),mul_le_mul h h pa.le pb.le])
  exact(s1g_w (by positivity) (((div_le_div_of_nonneg_right
   ((rpow_le_rpow pab.le t s0.le).trans_eq (mul_rpow zero_le_two pb.le))
   (by positivity)).trans_eq (mul_div_mul_right (2^s) (s1g_j a^s) (by positivity)))) 2).trans_eq
   (by rw[div_pow,← s1g_js,rpow_neg pa.le,div_eq_mul_inv])
 let W (f:s1g_v d) (n:s1g_z d):=ENNReal.ofReal (s1g_j n^(2*s)*‖s1g_c f n‖^2)
 have ws:∀ {f},s1g_S d s f→(∑' n,W f n) = .ofReal (s1g_n d s f^2):=fun h =>
  (s1g_y (s1g_wn s _) h.2.2).symm.trans
   (by rw[sobolevNorm,sq_sqrt (tsum_nonneg (s1g_wn s _))])
 have un:0≤s1g_n d s u:=s1g_k _
 have pt:∀ n,W (fun x=>u x*v x) n≤.ofReal (A^2)*∑' l,W u (n-l)*W v l:=fun n=>by
  have fc:s1g_c (fun x=>u x*v x) n=∑' l,s1g_c v l*s1g_c u (n-l):=by
   rw[s1g_fq];simp_rw[Complex.ofReal_mul,(s1_fourier_inversion hv.1 cv lv _).2,
    mul_comm (u _:ℂ),mul_assoc,← tsum_mul_right]
   rw[integral_tsum (fun _=>by have:=@s1g_ec d;fun_prop)
    (ne_top_of_le_ne_top ((s1g_y (fun _=>s1g_a (s1g_b _)
     (s1g_a hC.le un)) (lv.mul_right (C*s1g_n d s u))).symm▸ofReal_ne_top) <|
     ENNReal.tsum_le_tsum fun l=>(lintegral_mono fun x=>by
      simp only[← ofReal_norm,norm_mul,s1g_N,mul_one,norm_real,norm_eq_abs]
      exact ofReal_le_ofReal (s1g_L (us cu x) (s1g_b _))).trans_eq
      (by simp[(s1g_V d).1]))]
   refine tsum_congr fun l=>?_
   rw[show(fun x=>s1g_c v l*s1g_e l x*((u x:ℂ)*s1g_e (-n) x)) =
    fun x=>s1g_c v l*((u x:ℂ)*s1g_e (-(n-l)) x) from funext fun x=>by
     rw[mul_assoc,mul_left_comm (s1g_e l x),← s1_expMode_add_mode,
      show l+-n = -(n-l) by abel],s1g_g,← s1g_fq]
  have fg:∀ G:Finset (s1g_z d),ENNReal.ofReal ((∑ l∈G,s1g_j n^s *
    ‖s1g_c v l*s1g_c u (n-l)‖)^2)≤.ofReal (A^2)*∑' l,W u (n-l)*W v l:=fun G=>by
   let K (l:s1g_z d):=s1g_j n^s/(s1g_j (n-l)^s*s1g_j l^s)
   let Z (l:s1g_z d):=s1g_j (n-l)^s*‖s1g_c u (n-l)‖*(s1g_j l^s*‖s1g_c v l‖)
   have kb:∑ l∈G,K l^2≤A^2:=by
    refine((s1g_u fun l _=>show K l^2≤(2^s)^2*(s1g_j (n-l)^(-(2*s))+s1g_j l^(-(2*s))) by
      rw[mul_add];rcases le_total (s1g_j (n-l)) (s1g_j l) with h | h
      · have:=h1 h;rw[sub_add_cancel] at this
        exact this.trans (le_add_of_nonneg_right (s1g_a (s1g_q _) (s1g_jn l _)))
      · have:=h1 h;rw[add_sub_cancel,mul_comm (s1g_j l^s)] at this
        exact this.trans (le_add_of_nonneg_left (s1g_a (s1g_q _) (s1g_jn _ _)))).trans_eq
     (by rw[← mul_sum,sum_add_distrib])).trans ?_
    have s2:=(((Equiv.subLeft n).summable_iff.mpr hw).sum_le_tsum G fun m _=>s1g_jn _ _)
     |>.trans_eq ((Equiv.subLeft n).tsum_eq fun m=>s1g_j m^(-(2*s)))
    rw[show A^2=((2:ℝ)^s)^2*(4*C^2) by dsimp[A];rw[rpow_add two_pos];ring]
    exact s1g_L (by
     have s1:=hw.sum_le_tsum G fun m _=>s1g_jn m _
     have hC2:C^2=_:=sq_sqrt (tsum_nonneg fun m:s1g_z d=>s1g_jn m (-(2*s)))
     simp only[Equiv.subLeft_apply] at s2;rw[← hC2] at s1 s2;linarith[s1g_q C]) (s1g_q _)
   rw[show(∑ l∈G,s1g_j n^s*‖s1g_c v l*s1g_c u (n-l)‖)=∑ l∈G,K l*Z l from
    sum_congr rfl fun l _=>by
     have:=(rpow_pos_of_pos (s1g_jp (n-l)) s).ne';have:=(rpow_pos_of_pos (s1g_jp l) s).ne'
     dsimp[K,Z];rw[norm_mul];field_simp]
   exact((ofReal_le_ofReal ((sum_mul_sq_le_sq_mul_sq G K Z).trans (s1g_R kb
    (sum_nonneg fun _ _=>s1g_q _)))).trans_eq (ofReal_mul (s1g_q A))).trans
    (mul_le_mul_right ((ENNReal.ofReal_sum_of_nonneg fun _ _=>s1g_q _).trans_le
     ((sum_congr rfl fun _ _=>by simp only[Z,W,mul_pow,← s1g_js,
      ofReal_mul (s1g_wn s _ _)]).trans_le (ENNReal.sum_le_tsum G))) _)
  have sc:s1g_A fun l=>‖s1g_c v l*s1g_c u (n-l)‖ :=
   (lv.mul_right (∑' m,‖s1g_c u m‖)).of_nonneg_of_le (fun _=>s1g_b _) fun l =>
    norm_mul (s1g_c v l) _▸s1g_L (lu.le_tsum _ fun _ _=>s1g_b _) (s1g_b _)
  dsimp only[W];rw[s1g_js,← mul_pow,fc];exact(ofReal_le_ofReal (s1g_w
   (s1g_a (s1g_jn n s) (s1g_b _)) ((s1g_L
   (norm_tsum_le_tsum_norm sc) (s1g_jn n s)).trans_eq tsum_mul_left.symm) 2)).trans
   (le_of_tendsto (ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    ((sc.mul_left _).hasSum.pow 2)) (s1g_f fg))
 obtain⟨hm,ht⟩:=s1g_el (s1g_wn s _) (s1g_q (A*s1g_n d s u*s1g_n d s v)) <|
  (ENNReal.tsum_le_tsum pt).trans_eq <| by
   rw[ENNReal.tsum_mul_left,ENNReal.tsum_comm]
   simp_rw[ENNReal.tsum_mul_right,show ∀ l,(∑' n,W u (n-l)) = .ofReal (s1g_n d s u^2) from
    fun l=>((Equiv.subRight l).tsum_eq _).trans (ws hu),ENNReal.tsum_mul_left,ws hv]
   rw[← ofReal_mul (s1g_q _),← ofReal_mul (s1g_q A)];congr 1;ring
 exact⟨⟨fun x m=>by simp[hu.1 x m,hv.1 x m],s1g_pm (cu.mul cv),hm⟩,
  sqrt_le_iff.mpr ⟨s1g_a (s1g_a (by positivity) un) (s1g_k _),ht⟩⟩
private lemma s1g_dp {d} {η : ℝ} {x y : s1g_x d} (h : x ≠ y) :
  0 < sqrt (∑ j, (x j - y j) ^ 2) ^ η :=
 let⟨j,hj⟩:=ne_iff.mp h;rpow_pos_of_pos (sqrt_pos.mpr (sum_pos' (fun i _=>s1g_q (x i-y i))
  ⟨j,mem_univ j,sq_pos_of_ne_zero (sub_ne_zero.mpr hj)⟩)) η
private lemma s1g_hp {d} {η} (hη : 0 < η) {v} (hv : s1g_H d η v) :
  ∃ A C, 0 ≤ A ∧ 0 ≤ C ∧ s1g_h d η v = A + C ∧ (∀ x, |v x| ≤ A) ∧
   ∀ x y, |v x - v y| ≤ C * sqrt (∑ j, (x j - y j) ^ 2) ^ η := by
 obtain⟨M,_,hM⟩:=s1_periodic_continuous_bounded hv.1 hv.2.1;obtain⟨B,_,hd⟩:=hv.2.2
 have b1:BddAbove (Set.range fun x=>|v x|):=⟨M,by rintro _ ⟨x,rfl⟩;exact hM x⟩
 let S:={q | ∃ x y,x≠y∧q = |v x-v y|/sqrt (∑ j,(x j-y j)^2)^η}
 have b2:BddAbove S:=⟨B,by rintro _ ⟨x,y,h,rfl⟩;exact(div_le_iff₀ (s1g_dp h)).mpr (hd x y)⟩
 refine⟨_,sSup S,(abs_nonneg _).trans (le_csSup b1 ⟨0,rfl⟩),?_,rfl,
  fun x=>le_csSup b1 ⟨x,rfl⟩,fun x y=>?_⟩
 · rcases S.eq_empty_or_nonempty with e | ⟨_,x,y,h,rfl⟩;· simp[e]
   exact(by positivity:(0:ℝ)≤_).trans (le_csSup b2 ⟨x,y,h,rfl⟩)
 · by_cases h:x=y;· simp[h,zero_rpow hη.ne']
   exact(div_le_iff₀ (s1g_dp h)).mp (le_csSup b2 ⟨x,y,h,rfl⟩)
private theorem s1_holderNorm_le_of_bounds {d} {η A B} (hη : 0 < η) (hA : 0 ≤ A)
  (hB : 0 ≤ B) {v} (hp : s1g_P d v) (hc : s1g_C v) (hsup : ∀ x, |v x| ≤ A)
  (hdiff : ∀ x y : s1g_x d, |v x - v y| ≤ B * sqrt (∑ j, (x j - y j) ^ 2) ^ η) :
  s1g_H d η v ∧ s1g_h d η v ≤ A + B := by
 have _:=hη;have _:=hA;refine⟨⟨hp,hc,B,hB,hdiff⟩,
  add_le_add (csSup_le (Set.range_nonempty _) fun _ ⟨x,e⟩=>e▸hsup x) ?_⟩
 rcases Set.eq_empty_or_nonempty
  {q | ∃ x y,x≠y∧q = |v x-v y|/sqrt (∑ j,(x j-y j)^2)^η} with e | n
 · simpa[e] using hB
 · exact csSup_le n fun _ ⟨x,y,h,e⟩=>e▸(div_le_iff₀ (s1g_dp h)).mpr (hdiff x y)
private theorem s1_holderNorm_controls {d} {η} (hη : 0 < η) {v} (hv : s1g_H d η v) :
  0 ≤ s1g_h d η v ∧ (∀ x, |v x| ≤ s1g_h d η v) ∧ ∀ x y : s1g_x d,
   |v x - v y| ≤ s1g_h d η v * sqrt (∑ j, (x j - y j) ^ 2) ^ η :=
 let⟨_,_,_,_,_,s,f⟩:=s1g_hp hη hv
 ⟨by linarith,fun x=>(s x).trans (by linarith),fun x y =>
  (f x y).trans (s1g_R (by linarith) (by positivity))⟩
private theorem s1_holder_add {d} {η} (hη : 0 < η) {u v} (hu : s1g_H d η u) (hv : s1g_H d η v) :
  s1g_H d η (fun x => u x + v x) ∧ s1g_h d η (fun x => u x + v x) ≤ s1g_h d η u + s1g_h d η v := by
 obtain⟨_,_,a1,c1,_,su,du⟩:=s1g_hp hη hu;obtain⟨_,_,a2,c2,_,sv,dv⟩:=s1g_hp hη hv
 obtain⟨h,l⟩:=s1_holderNorm_le_of_bounds (v:=fun x=>u x+v x) hη (add_nonneg a1 a2)
  (add_nonneg c1 c2)
  (fun x m=>by simp[hu.1 x m,hv.1 x m]) (hu.2.1.add hv.2.1)
  (fun x=>(abs_add_le _ _).trans (add_le_add (su x) (sv x))) fun x y=>by
   rw[add_sub_add_comm,add_mul];exact(abs_add_le _ _).trans (add_le_add (du x y) (dv x y))
 exact⟨h,l.trans_eq (by linarith)⟩
private theorem s1_holder_neg {d} {η} {v} (hv : s1g_H d η v) :
  s1g_H d η (fun x => -v x) ∧ s1g_h d η (fun x => -v x) = s1g_h d η v :=
 let⟨B,hB,hd⟩:=hv.2.2
 have e:∀ x y,|-v x - -v y| = |v x-v y|:=fun _ _=>by rw[← abs_neg];congr 1;ring
 ⟨⟨fun x m=>by simp[hv.1 x m],hv.2.1.neg,B,hB,fun x y=>(e x y).symm▸hd x y⟩,
  by simp only[holderNorm,abs_neg,e]⟩

/-- Periodic Holder-to-Sobolev embedding `C^{0, η}(𝕋^d) ↪ H^s(𝕋^d)` for all `d ≥ 1` and
`0 < s < η ≤ 1`. -/
theorem holder_embeds_sobolev (d : ℕ) (hd : 1 ≤ d) (s η : ℝ)
    (hs : 0 < s) (hsη : s < η) (hη : η ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : (Fin d → ℝ) → ℝ, IsHolderPeriodic d η v →
      InPeriodicSobolev d s v ∧ sobolevNorm d s v ≤ C * holderNorm d η v := by
 have _:=hd;have _:=hη;have η0:=hs.trans hsη;have:=(s1g_V d).2
 have sn:∀ (g:s1g_v d) (B:ℝ),(∀ x,|g x|≤B)→(∫ x in s1g_U d,g x^2)≤B^2 :=
  fun g B h=>(le_abs_self _).trans ((norm_setIntegral_le_of_norm_le_const
   ((s1g_V d).1.trans_lt ENNReal.one_lt_top) fun x _=>(s1g_nn (s1g_q _))
    |>.trans_le (sq_abs (g x)▸s1g_w (abs_nonneg _) (h x) 2)).trans_eq
   (by simp[Measure.real,(s1g_V d).1]))
 let r:ℝ:=2^(2*(s - η));have r0:0≤r:=by positivity
 have r1:r<1:=s1g_7 one_lt_two (by linarith);let K₀:ℝ:=4*π^2/3*d;let C₂:=(2:ℝ)^(2*s)+K₀/(1-r)
 have Cp:0<C₂:=by have:=sub_pos.mpr r1;positivity
 refine⟨sqrt C₂,sqrt_pos.mpr Cp,fun v hv=>?_⟩
 obtain⟨H0,hsup,hdf⟩:=s1_holderNorm_controls η0 hv;let H:=s1g_h d η v
 have vm:=s1g_pm hv.2.1;have vi:=vm.integrable s1g_2
 have sb:∀ k,∑ n∈s1g_sh d (k+1),s1g_j n^(2*s)*‖s1g_c v n‖^2≤K₀*H^2*r^k :=
  fun k=>by
   let a:ℝ:=2^(k+2);let hk:=a⁻¹;have kp:0<hk:=by positivity
   have lo:3/(4*π^2)*∑ n∈s1g_sh d (k+1),‖s1g_c v n‖^2≤d*(H*hk^η)^2:=by
    rw[mul_sum];refine(((s1g_u (g:=fun n=>∑ j:Fin d,
     ‖s1g_e n (Pi.single j hk)-1‖^2*‖s1g_c v n‖^2) fun n hn=>?_).trans_eq sum_comm).trans
     (s1g_u (s:=univ) (g:=fun _:Fin d=>(H*hk^η)^2) fun j _=>?_)).trans_eq
     (by simp)
    · obtain⟨l1,l2⟩:=s1g_ms.mp hn;rw[← sum_mul]
      refine s1g_R ?_ (s1g_q _)
      have q1:=(s1g_w (by positivity) l1 2).trans_eq (sq_sqrt (by positivity))
      have q2:(4:ℝ)≤a:=(by norm_num:(4:ℝ)=2^2)▸pow_le_pow_right₀ one_le_two (by omega)
      refine(show 3/(4*π^2)≤∑ j:Fin d,4/π^2*(2*π*n j*hk)^2 by
       rw[show(∑ j:Fin d,4/π^2*(2*π*n j*hk)^2)=4/π^2*(hk^2 *
        ((2*π)^2*∑ j,(n j:ℝ)^2)) by simp_rw[mul_sum];exact sum_congr rfl fun _ _=>by ring,
        show(3:ℝ)/(4*π^2)=4/π^2*(3/16) by ring]
       have:a=2*2^(k+1):=by dsimp[a];ring
       exact s1g_L (by
        rw[← div_le_iff₀' (sq_pos_of_pos kp),show 3/16/hk^2=3/16*a^2 by
         dsimp[hk];rw[inv_pow,div_inv_eq_mul]]
        nlinarith)
        (by positivity)).trans (s1g_u fun j _=>?_)
      let θ:ℝ:=2*π*n j*hk
      have c1:=cos_le_one_sub_mul_cos_sq (x:=θ) (by
       rw[abs_mul,abs_mul,abs_of_pos (by positivity),abs_of_pos kp]
       exact((s1g_R ((s1g_jc n j).trans l2.le) kp.le).trans_eq
        (mul_inv_cancel₀ (by positivity))).trans (by linarith[two_le_pi]))
      rw[s1g_es,show 2*(π:ℂ)*I*n j*hk = θ*I by push_cast [θ];ring,Complex.exp_mul_I,
       ← Complex.normSq_eq_norm_sq,Complex.normSq_apply]
      change 4/π^2*θ^2≤_
      have:4/π^2*θ^2=2*(2/π^2*θ^2):=by ring
      simp[Complex.cos_ofReal_re,Complex.sin_ofReal_re,Complex.sin_ofReal_im,
       Complex.cos_ofReal_im]
      nlinarith[sin_sq_add_cos_sq θ]
    · have fd:HasSum (fun n=>‖s1g_e n (Pi.single j hk)-1‖^2*‖s1g_c v n‖^2) _ :=
       (s1g_pp ((s1g_pm (hv.2.1.comp (continuous_add_const
        (Pi.single j hk)))).sub vm)).congr_fun fun n=>by
         rw[← mul_pow,← norm_mul,sub_one_mul,← s1g_fs hv.1,
          ← s1g_F (s1_periodic_integrableOn_shift hv.1 vi _) vi];rfl
      exact((fd.summable.sum_le_tsum _ fun _ _=>by positivity).trans_eq fd.tsum_eq).trans
       (sn _ _ fun x=>by
        refine(hdf (x+Pi.single j hk) x).trans_eq ?_
        rw[Fintype.sum_eq_single j fun i h=>by simp[h]];simp[H,sqrt_sq kp.le])
   refine((s1g_u fun n hn=>s1g_R (rpow_le_rpow (s1g_jp n).le
    (s1g_ms.mp hn).2.le (by positivity)) (s1g_q _)).trans_eq (mul_sum _ _ _).symm).trans
    (((s1g_L ((le_div_iff₀' (by positivity)).mpr lo) (by positivity)).trans_eq
     (by have ar:a^(2*s)*(hk^η)^2=r^(k+2):=by
          simp only[a,hk,r,← rpow_neg zero_le_two,← s1g_r,
           ← rpow_mul zero_le_two,← rpow_add two_pos];congr 1;ring
         rw[show a^(2*s)*(d*(H*hk^η)^2/(3/(4*π^2))) =
          K₀*H^2*(a^(2*s)*(hk^η)^2) by dsimp[K₀];field_simp[pi_ne_zero],
          ar])).trans
     (s1g_L (pow_le_pow_of_le_one r0 r1.le (k.le_add_right 2)) (by positivity)))
 have hf:∀ F:Finset (s1g_z d),∑ n∈F,s1g_j n^(2*s)*‖s1g_c v n‖^2≤C₂*H^2 :=
  fun F=>by
   refine((sum_le_sum_of_subset_of_nonneg (fun n hn=>s1g_bi (le_sup hn))
    fun m _ _=>s1g_wn s _ m).trans_eq (sum_biUnion fun _ _ _ _=>s1g_dj d)).trans ?_
   rw[sum_range_succ',add_comm];have vp:=s1g_pp vm;refine(add_le_add
    (((s1g_u fun n hn=>s1g_R (rpow_le_rpow (s1g_jp n).le
     (by simpa using (s1g_ms.mp hn).2.le) (by positivity)) (s1g_q _)).trans_eq
     (mul_sum _ _ _).symm).trans (s1g_L (((vp.summable.sum_le_tsum _
      fun _ _=>s1g_q _).trans_eq vp.tsum_eq).trans (sn v H hsup)) (by positivity)))
    ((s1g_u fun k _=>sb k).trans (((s1g_6 r0 r1).mul_left
     (K₀*H^2)).sum_le_tsum _ fun _ _=>by positivity))).trans_eq
    (by dsimp[C₂];rw[tsum_mul_left,tsum_geometric_of_lt_one r0 r1];ring)
 have m:=s1g_X (s1g_wn s _) hf;exact⟨⟨hv.1,vm,m⟩,(sqrt_le_sqrt (m.tsum_le_of_sum_le hf)).trans_eq
  (by rw[sqrt_mul Cp.le,sqrt_sq H0])⟩
private lemma s1g_da {d} {v} (hv : MemLp v 2 (s1g_m d)) :
  ∃ φ : ℕ → ℕ, ∀ᵐ x ∂s1g_m d, Tendsto (fun k => ∑ j ∈ range (φ k + 1),
   ∑ n ∈ s1g_sh d j, (s1g_c v n * s1g_e n x).re) atTop (nhds (v x)) := by
 have:=(s1g_V d).2;let hm (J:ℕ):=s1g_tm (s1g_bl d J) (s1g_c v)
 have v2:=s1g_pp hv
 obtain⟨φ,_,hφ⟩:=(tendstoInMeasure_of_tendsto_Lp (f:=fun J=>(hm J).toLp _) (g:=hv.toLp v)
  <| tendsto_atTop.mpr fun ε hε =>
  let⟨S,hS⟩:=s1g_tl (fun _=>s1g_q _) v2 (sq_pos_of_pos hε)
  ⟨S.sup s1g_ix,fun J hJ=>by
   have f1:HasSum (fun n=>if n∈s1g_bl d J then ‖s1g_c v n‖^2 else 0)
     (∑ n∈s1g_bl d J,‖s1g_c v n‖^2):=by
    simpa[sum_congr rfl fun _ h=>if_pos h] using hasSum_sum_of_ne_finset_zero (s:=s1g_bl d J)
      (f:=fun n=>if n∈s1g_bl d J then ‖s1g_c v n‖^2 else 0) fun _ h=>if_neg h
   have sp:=((((s1g_pp ((hm J).sub hv)).congr_fun fun n=>(by
    change ‖s1g_c (fun x=>_-v x) n‖^2=_
    rw[s1g_F ((hm J).integrable s1g_2) (hv.integrable s1g_2),s1g_bf d J (s1g_fn v)]
    split_ifs <;> simp:_=if n∈s1g_bl d J then 0 else ‖s1g_c v n‖^2).symm).add f1)
    |>.congr_fun fun _=>by split_ifs <;> simp).unique v2
   have tl:=hS (s1g_bl d J) fun n hn=>s1g_bi ((le_sup hn).trans hJ)
   dsimp only[Pi.sub_apply] at sp;rw[← s1g_lp (hm J) hv] at sp;rw[dist_eq_norm]
   exact lt_of_not_ge fun h=>by linarith[s1g_w hε.le h 2]⟩).exists_seq_tendsto_ae
 refine⟨φ,?_⟩
 filter_upwards [hφ,ae_all_iff.mpr fun k=>(hm (φ k)).coeFn_toLp,hv.coeFn_toLp] with x a b c
 exact(a.congr fun k=>(b k).trans (sum_biUnion fun _ _ _ _=>s1g_dj d)).trans (by rw[c])

/-- Sharp-threshold periodic Sobolev embedding `H^β(𝕋^d) ↪ L^6(𝕋^d)` in every dimension `d ≥ 1`
and for every `β ≥ d / 3`, including the critical endpoints `(d, β) = (3, 1)` on `𝕋^3` and
`(d, β) = (1, 1 / 3)` on `𝕋`. -/
theorem periodic_sobolev_L6_all_dim (d : ℕ) (hd : 1 ≤ d) (β : ℝ)
    (hβ : (d : ℝ) / 3 ≤ β) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : (Fin d → ℝ) → ℝ, InPeriodicSobolev d β v →
      MeasureTheory.MemLp v 6 (MeasureTheory.volume.restrict (UnitCube d)) ∧
        (∫ x in UnitCube d, v x ^ 6) ^ ((1 : ℝ) / 6) ≤ C * sobolevNorm d β v := by
 have:=(s1g_V d).2;have dp:(0:ℝ)<d:=Nat.cast_pos.mpr hd
 let q:ℝ:=2^(-((d:ℝ)/6));have hq:0<q:=by positivity
 have q1:q<1:=s1g_7 one_lt_two (by linarith)
 let K:ℝ:=3^(d+1)/(1-q)^2;refine⟨K^((1:ℝ)/3),by positivity,fun v hv=>?_⟩
 let N:=s1g_n d β v;have N0:0≤N:=s1g_k _
 let vp (j:ℕ) (x:s1g_x d):=∑ n∈s1g_sh d j,(s1g_c v n*s1g_e n x).re
 let A (j:ℕ):=sqrt (∑ n∈s1g_sh d j,s1g_j n^(2*β)*‖s1g_c v n‖^2)
 have As:∀ J,∑ j∈range (J+1),A j^2≤N^2:=fun _=>by
  simp_rw[A,sq_sqrt (sum_nonneg fun m _=>s1g_wn β _ m),← sum_biUnion fun _ _ _ _=>s1g_dj d]
  exact s1g_sq hv.2.2 _
 have sh:∀ j,∑ n∈s1g_sh d j,‖s1g_c v n‖^2≤(q^(2*j)*A j)^2:=fun j=>by
  rw[mul_pow,← pow_mul,sq_sqrt (sum_nonneg fun m _=>s1g_wn β _ m),mul_sum]
  refine s1g_u fun n hn=>?_
  have h1:1≤q^(2*j*2)*s1g_j n^(2*β):=(le_of_eq (by
   simp only[q,← s1g_r,← rpow_mul zero_le_two,← rpow_add two_pos]
   exact((congr_arg _ (by push_cast;ring)).trans (rpow_zero 2)).symm)).trans
   (s1g_L ((rpow_le_rpow (by positivity) (s1g_ms.mp hn).1
    (by positivity:(0:ℝ)≤2*d/3)).trans (rpow_le_rpow_of_exponent_le
     (s1g_J n) (by linarith))) (by positivity))
  simpa[mul_assoc] using s1g_R h1 (s1g_q ‖s1g_c v n‖)
 have vs:∀ j x,|vp j x|≤sqrt (3^d)*q⁻¹^j*A j:=fun j _ =>
  ((abs_sum_le_sum_abs _ _).trans (s1g_u fun _ _=>((abs_re_le_norm _).trans_eq
   (by simp[s1g_N])).trans_eq (one_mul _).symm)).trans <|
   (s1g_cs (s1g_sh d j) (fun _=>1) (fun n=>‖s1g_c v n‖) (s1g_k (3^d*((2:ℝ)^d)^j))
    (by positivity) (by rw[sq_sqrt (by positivity)];simpa using s1g_ch d j) (sh j)).trans_eq <| by
    have e:sqrt (((2:ℝ)^d)^j)*q^(2*j)=q⁻¹^j:=by
     have p1:=pow_nonneg hq.le (2*j);have p2:=pow_nonneg (inv_nonneg.mpr hq.le) j
     rw[← sqrt_sq p1,← sqrt_mul (by positivity:(0:ℝ)≤((2:ℝ)^d)^j)]
     refine(sqrt_eq_iff_eq_sq (by positivity) p2).mpr ?_;rw[inv_pow,← pow_mul,← pow_mul]
     simp only[q,← s1g_r,← rpow_mul zero_le_two,← rpow_neg zero_le_two,
      ← rpow_add two_pos];congr 1;push_cast;ring
    rw[sqrt_mul (by positivity)];linear_combination sqrt (3^d)*A j*e
 have vc:∀ j,s1g_C (vp j):=fun _=>by have:=@s1g_ec d;fun_prop
 have v2:∀ j,sqrt (∫ x in s1g_U d,vp j x^2)≤q^(2*j)*A j:=fun j =>
  sqrt_le_iff.mpr ⟨by positivity,(s1g_hi (s1g_tm _ _) (s1g_c v) _ fun n=>by
   rw[s1g_hf _ (fun _ h=>s1g_ms.mpr (by simpa[s1_japaneseBracket_neg] using s1g_ms.mp h)) _
    fun m _=>s1g_fn v m];split_ifs <;> simp).trans_le (sh j)⟩
 have h6:∀ r:ℝ,0≤r^6:=fun _=>Even.pow_nonneg ⟨3,rfl⟩ _
 have p6:∀ J,(∫ x in s1g_U d,(∑ j∈range (J+1),vp j x)^6)≤K^2*N^6:=fun J=>by
  let R:=range (J+1);let S (a:ℕ):=∑ b∈range (a+1),sqrt (3^d)*q⁻¹^b*A b
  let E (a:ℕ):=∑ b∈range (a+1),q^(a-b)*A b^2
  have eq:∀ M,(1-q)*(∑ a∈range (M+1),E a)+q*E M=∑ a∈range (M+1),A a^2 :=
   fun M=>by
    induction M with
    | zero=>simp[E];ring
    | succ M ih =>
     rw[s1g_sr,s1g_sr (f:=fun a=>A a^2),show E (M+1)=q*E M+A (M+1)^2 by
       simp only[E,s1g_sr (n:=M+1),tsub_self,pow_zero,one_mul,mul_sum];congr 1
       exact sum_congr rfl fun b h=>by
        rw[← mul_assoc,← pow_succ',Nat.sub_add_comm (Nat.lt_succ_iff.mp (mem_range.mp h))]]
     linarith
  have se:∀ a,S a^2*q^(2*a)≤3^d*(1-q)⁻¹*E a:=fun a=>by
   rw[pow_mul',← mul_pow,show S a*q^a=sqrt (3^d)*∑ b∈range (a+1),
    sqrt (q^(a-b))*(sqrt (q^(a-b))*A b) by
     simp only[S,sum_mul,mul_sum];refine sum_congr rfl fun b hb=>?_
     rw[← mul_assoc (sqrt (q^_)),mul_self_sqrt (by positivity),show q^a=q^(a-b)*q^b
      by rw[← pow_add,Nat.sub_add_cancel (Nat.lt_succ_iff.mp (mem_range.mp hb))],inv_pow]
     field_simp[pow_ne_zero b hq.ne'],mul_pow,sq_sqrt (by positivity),mul_assoc]
   refine s1g_L ((sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_) (by positivity)
   simp only[sq_sqrt (pow_nonneg hq.le _),mul_pow]
   exact s1g_R ((sum_range_reflect (q^·) (a+1)).trans_le
    (((s1g_6 hq.le q1).sum_le_tsum _ fun _ _=>by positivity).trans_eq
     (tsum_geometric_of_lt_one hq.le q1))) (sum_nonneg fun _ _=>by positivity)
  have q0:=sub_pos.mpr q1;have es:∑ a∈R,E a≤(1-q)⁻¹*N^2:=(le_inv_mul_iff₀ q0).mpr
   (by linarith[eq J,As J,s1g_a hq.le (show 0≤E J from sum_nonneg fun _ _=>by positivity)])
  let w (x:s1g_x d):=3*∑ a∈R,S a^2*|vp a x|
  have wb:sqrt (∫ x in s1g_U d,w x^2)≤K*N^3:=by
   simp_rw[w,mul_pow,s1g_g,sqrt_mul (s1g_q 3),sqrt_sq zero_le_three]
   refine(s1g_L ((s1g_ls R (fun a x=>S a^2*|vp a x|) fun a =>
    (s1g_tm (s1g_sh d a) (s1g_c v)).abs.const_mul _).trans ((s1g_u (g:=fun a =>
     (3:ℝ)^d*(1-q)⁻¹*E a*N) fun a _=>by
      simp_rw[mul_pow,sq_abs,s1g_g,sqrt_mul (s1g_q _),sqrt_sq (s1g_q _)]
      exact(s1g_L (v2 a) (s1g_q _)).trans (mul_assoc (S a^2) _ _ ▸
       mul_le_mul (se a) (le_of_sq_le_sq ((single_le_sum (fun i _=>s1g_q (A i))
        (mem_range.mpr a.lt_succ_self)).trans (As a)) N0) (s1g_k _)
        (s1g_a (s1g_a (by positivity) (inv_nonneg.mpr q0.le))
         (sum_nonneg fun _ _=>by positivity)))).trans_eq
     (by simp_rw[mul_assoc ((3:ℝ)^d*(1-q)⁻¹),← mul_sum,← sum_mul]))) zero_le_three).trans
    ((s1g_L (s1g_L (s1g_R es N0) (s1g_a (by positivity:(0:ℝ)≤(3:ℝ)^d) (inv_nonneg.mpr q0.le)))
     zero_le_three).trans_eq
     (by dsimp[K];rw[pow_succ',div_eq_mul_inv,sq ((1-q):ℝ),mul_inv];ring))
  have cb:∀ M x,(∑ j∈range (M+1),|vp j x|)^3 ≤
    3*∑ a∈range (M+1),S a^2*|vp a x|:=fun M x=>by
   induction M with
   | zero =>
    simp only[zero_add,range_one,sum_singleton,S]
    nlinarith[abs_nonneg (vp 0 x),s1g_w (abs_nonneg _) (vs 0 x) 2]
   | succ M ih =>
    rw[s1g_sr,s1g_sr (n:=M+1),mul_add]
    have X0:0≤∑ j∈range (M+1),|vp j x|:=sum_nonneg fun _ _=>abs_nonneg _
    have y0:=abs_nonneg (vp (M+1) x)
    nlinarith[s1g_q (∑ j∈range (M+1),|vp j x|),s1g_q |vp (M+1) x|,
     s1g_a X0 y0,s1g_R (s1g_w (add_nonneg X0 y0)
      (s1g_sr (fun j=>|vp j x|) (M+1)▸s1g_u fun b _=>vs b x) 2) y0]
  exact(integral_mono (s1g_pi ((continuous_finsetSum R fun j _=>vc j).pow 6))
   (s1g_pi (((continuous_finsetSum R fun a _=>(vc a).abs.const_mul _).const_mul 3).pow 2))
   fun x=>by
    change(∑ j∈R,vp j x)^6≤w x^2
    rw[show(∑ j∈R,vp j x)^6=(|∑ j∈R,vp j x|^3)^2 by
     rw[← pow_mul,Even.pow_abs ⟨3,rfl⟩]]
    exact s1g_w (by positivity)
     ((s1g_w (abs_nonneg _) (abs_sum_le_sum_abs _ _) 3).trans (cb J x)) 2).trans
   ((sq_sqrt (integral_nonneg fun _=>s1g_q _)).symm.trans_le
    ((s1g_w (s1g_k _) wb 2).trans_eq (by ring)))
 obtain⟨φ,ae⟩:=s1g_da hv.2.1;have:=sub_pos.mpr q1;have pK:0≤K^2*N^6:=by positivity
 have pc:∀ k,s1g_C fun x=>(∑ j∈range (k+1),vp j x)^6 :=
  fun _=>(continuous_finsetSum _ fun j _=>vc j).pow 6
 have li:(∫⁻ x in s1g_U d,.ofReal (v x^6))≤.ofReal (K^2*N^6) :=
  ((lintegral_congr_ae (ae.mono fun _ h=>(ENNReal.continuous_ofReal.continuousAt.tendsto.comp
   (h.pow 6)).liminf_eq.symm)).trans_le (lintegral_liminf_le fun k =>
    (pc (φ k)).measurable.ennreal_ofReal)).trans <|
   liminf_le_of_frequently_le' (s1g_f fun k=>(s1g_o
    (s1g_pi (pc (φ k))) (s1g_f fun _=>h6 _)).symm.trans_le
    (ofReal_le_ofReal (p6 (φ k)))).frequently
 have e6:∀ r:ℝ,|r|^6=r^6:=Even.pow_abs ⟨3,rfl⟩
 have ml:MemLp v 6 (s1g_m d):=by
  rw[memLp_iff,eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofNat_ne_top
   hv.2.1.aestronglyMeasurable];exact ENNReal.rpow_lt_top_of_nonneg (by norm_num)
   (((lintegral_congr fun r=>by rw[ENNReal.toReal_ofNat,enorm_eq_ofReal_abs,
    ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)];exact_mod_cast congr_arg _ (e6 _))
   |>.trans_le li).trans_lt ofReal_lt_top).ne
 have i6:Integrable (fun x=>v x^6) (s1g_m d) :=
  (ml.integrable_norm_pow (by norm_num:(6:ℕ)≠0)).congr (s1g_f fun x=>by simp[e6])
 refine⟨ml,(rpow_le_rpow (integral_nonneg fun _=>h6 _) ((ENNReal.ofReal_le_ofReal_iff pK).mp
  ((s1g_o i6 (s1g_f fun _=>h6 _)).trans_le li))
  (by positivity)).trans_eq ?_⟩
 rw[mul_rpow (by positivity) (by positivity),← s1g_r K,← s1g_r N,
  ← rpow_mul (by positivity),← rpow_mul N0];norm_num;exact .inl rfl
private theorem s1_duBoisReymond_1d {T} (hT : 0 < T) {f g}
  (hf : ContinuousOn f (Set.Icc (-T) T)) (hg : ContinuousOn g (Set.Icc (-T) T))
  (hweak : ∀ χ, ContDiff ℝ (⊤ : ℕ∞) χ → (∃ T₀, 0 < T₀ ∧ T₀ < T ∧ ∀ t : ℝ, T₀ < |t| → χ t = 0) →
   (∫ t : ℝ, (f t * ((deriv χ t : ℝ) : ℂ) + g t * (χ t : ℂ))) = 0) :
  ∀ t ∈ Set.Icc (-T) T, f t = f 0 + ∫ s in (0 : ℝ)..t, g s := by
 let cl (s:ℝ):=max (-T) (min T s);have:=Complex.continuous_ofReal
 have cm:∀ s,cl s∈Set.Icc (-T) T :=
  fun _=>⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
 have ci:∀ {s},s∈Set.Icc (-T) T→cl s=s :=
  fun h=>by dsimp[cl];rw[min_eq_right h.2,max_eq_right h.1]
 have fc:s1g_C (f∘cl):=hf.comp_continuous (by fun_prop) cm
 have gc:s1g_C (g∘cl):=hg.comp_continuous (by fun_prop) cm
 let G (t:ℝ):=f 0+∫ s in (0:ℝ)..t,(g∘cl) s
 have gd:∀ t,HasDerivAt G (g (cl t)) t :=
  fun t=>(gc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add (f 0)
 have Gc:s1g_C G:=continuous_iff_continuousAt.mpr fun t=>(gd t).continuousAt
 let F (t:ℝ):=(f∘cl) t-G t;have Fc:s1g_C F:=fc.sub Gc
 let ρ:ℝ→ℝ:=smoothTransition;have ρc:ContDiff ℝ (⊤:ℕ∞) ρ:=smoothTransition.contDiff
 have ρd:s1g_C (deriv ρ):=ρc.continuous_deriv (by simp)
 have ρ0:∀ u∉Set.Icc (0:ℝ) 1,deriv ρ u=0:=fun u hu=>(not_and_or.mp hu).elim
  (fun h=>by simpa using EventuallyEq.deriv_eq ((gt_mem_nhds (lt_of_not_ge h)).mono
   fun _ s=>zero_of_nonpos s.le))
  (fun h=>by simpa using EventuallyEq.deriv_eq ((lt_mem_nhds (lt_of_not_ge h)).mono
   fun _ s=>one_of_one_le s.le))
 have hF:∀ (χ:ℝ→ℝ) {T₀},ContDiff ℝ (⊤:ℕ∞) χ→0<T₀→T₀<T →
   (∀ t,T₀ < |t|→χ t=0)→(∫ t in (-T)..T,F t*((deriv χ t:ℝ):ℂ))=0 :=
  fun χ {T₀} hχ p0 pT h0=>by
   have cd:=Complex.continuous_ofReal.comp (hχ.continuous_deriv (by simp))
   have ch:=Complex.continuous_ofReal.comp hχ.continuous
   have w1:(∫ t in (-T)..T,(f∘cl) t*((deriv χ t:ℝ):ℂ)+(g∘cl) t*χ t)=0:=by
    rw[← hweak χ hχ ⟨T₀,p0,pT,h0⟩,s1g_il (by linarith),
     ← integral_indicator measurableSet_Ioc];congr 1;ext t
    by_cases m:t∈Set.Ioc (-T) T;· simp[m,ci ⟨m.1.le,m.2⟩]
    have o:T₀ < |t| :=
     lt_abs.mpr ((not_and_or.mp m).symm.imp (fun _=>by linarith) fun _=>by linarith)
    have dz:deriv χ t=0:=by
     simpa using EventuallyEq.deriv_eq
      (mem_of_superset ((isOpen_lt s1g_B continuous_abs).mem_nhds o) h0)
    simp[m,h0 t o,dz]
   have ii:∀ {h:ℝ→ℂ},s1g_C h→IntervalIntegrable
     (fun t=>h t*((deriv χ t:ℝ):ℂ)+(g∘cl) t*χ t) volume (-T) T :=
    fun h=>((h.mul cd).add (gc.mul ch)).intervalIntegrable _ _
   have w2:(∫ t in (-T)..T,G t*((deriv χ t:ℝ):ℂ)+(g∘cl) t*χ t)=0:=by
    rw[s1g_d (f:=fun t=>G t*χ t) (fun t _ =>
      ((gd t).mul (hχ.differentiable (by simp) t).hasDerivAt.ofReal_comp).congr_deriv (by
       dsimp;ring))
     (ii Gc),h0 T (by rwa[abs_of_pos hT]),h0 (-T) (by rwa[abs_neg,abs_of_pos hT])];simp
   rw[← sub_eq_zero.mpr (w1.trans w2.symm),← intervalIntegral.integral_sub (ii fc) (ii Gc)]
   exact integral_congr fun _ _=>by dsimp[F];ring
 let P (b e:ℝ):ℂ:=∫ u in (0:ℝ)..1,F (b+e*u)*deriv ρ u
 have P0:∀ b,P b 0=F b:=fun b=>by
  simp[P,intervalIntegral.integral_const_mul,intervalIntegral.integral_ofReal,
   s1g_d (fun u _=>(ρc.differentiable (by simp) u).hasDerivAt)
    (ρd.intervalIntegrable 0 1),ρ,one_of_one_le (le_rfl:(1:ℝ)≤1),zero_of_nonpos (le_rfl:(0:ℝ)≤0)]
 have Pc:∀ b,s1g_C (P b):=fun _ =>
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) 0 1
 have fz:EqOn F 0 (Set.Icc (-T) T):=(EqOn.closure (fun a (ha:a∈Set.Ioo (-T) T)=>by
  have aT:=abs_lt.mpr ha;have a0:=abs_nonneg a;change F a=0
  have pe:EqOn (P 0) (P a) (Set.Ioo 0 ((T - |a|)/3)):=fun e ⟨he,er⟩=>by
   have cv:∀ b,|b|≤|a|→(∫ t in (-T)..T,F t*(e⁻¹*deriv ρ ((t-b)/e):ℝ))=P b e :=
    fun b hb=>by
     obtain⟨_,_⟩:=abs_le.mp hb;let φ (u:ℝ):ℂ:=F (b+e*u)*deriv ρ u
     rw[s1g_il (by linarith),← integral_indicator measurableSet_Ioc,
      show Set.indicator (Set.Ioc (-T) T) _=fun t=>(e⁻¹:ℂ)*φ ((t-b)/e) from funext
       fun t=>by
        by_cases m:(t-b)/e∈Set.Icc (0:ℝ) 1
        · have q:=s1g_a m.1 he.le;rw[div_mul_cancel₀ _ he.ne'] at q
          simp[show t∈Set.Ioc (-T) T from ⟨by linarith,by linarith[(div_le_one he).mp m.2]⟩,
           φ,mul_div_cancel₀ _ he.ne',mul_left_comm]
        · simp[φ,ρ0 _ m],s1g_g,integral_sub_right_eq_self (fun t=>φ (t/e)) b,
      Measure.integral_comp_div,abs_of_pos he,Complex.real_smul,inv_mul_cancel_left₀
      (by exact_mod_cast he.ne'),eq_comm];dsimp only[P]
     rw[s1g_il zero_le_one,← integral_Icc_eq_integral_Ioc,←integral_indicator measurableSet_Icc]
     exact congr_arg _ (funext fun u=>by by_cases m:u∈Set.Icc (0:ℝ) 1 <;> simp[m,φ,ρ0])
   have dp:∀ b t,HasDerivAt (fun s=>ρ ((s-b)/e)) (e⁻¹*deriv ρ ((t-b)/e)) t :=
    fun b t=>(((ρc.differentiable (by simp) _).hasDerivAt).comp t
     (((hasDerivAt_id' t).sub_const b).div_const e)).congr_deriv (by ring)
   rw[← cv 0 (by simp),← cv a le_rfl];refine sub_eq_zero.mp <|
    (intervalIntegral.integral_sub (s1g_ii (by fun_prop) _ _)
     (s1g_ii (by fun_prop) _ _)).symm.trans <|
    (integral_congr fun t _=>by
     have d:=((dp 0 t).sub (dp a t)).deriv;simp only[sub_zero] at d ⊢
     rw[← mul_sub,← Complex.ofReal_sub,← d];rfl).trans <|
    hF (fun s=>ρ (s/e) - ρ ((s-a)/e)) (T₀:=|a|+2*e) (by fun_prop) (by linarith)
     (by linarith) fun s hs=>(lt_abs.mp hs).elim (fun _=>sub_eq_zero.mpr <| (one_of_one_le
       ((one_le_div he).mpr (by linarith))).trans (one_of_one_le
       ((one_le_div he).mpr (by linarith[le_abs_self a]))).symm)
      fun _=>sub_eq_zero.mpr <| (zero_of_nonpos
       (div_nonpos_of_nonpos_of_nonneg (by linarith) he.le)).trans
       (zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith[neg_le_abs a]) he.le)).symm
  have z:=pe.closure (Pc 0) (Pc a) (by rw[closure_Ioo (by linarith)];exact⟨le_rfl,by linarith⟩)
  exact(P0 a).symm.trans (z.symm.trans ((P0 0).trans (by
   simp[F,G,ci ⟨by linarith,hT.le⟩])))) Fc s1g_B).mono
  (by rw[closure_Ioo (by linarith:(-T:ℝ)≠T)])
 intro t ht;have e:=sub_eq_zero.mp (fz ht);dsimp only[F,G,comp_apply] at e;rw[ci ht] at e
 exact e.trans (congr_arg (f 0+·) (integral_congr
  fun _ hs=>congr_arg g (ci (Set.uIcc_subset_Icc ⟨by linarith,hT.le⟩ ht hs))))

end

noncomputable section

open MeasureTheory ProbabilityTheory Filter Real Finset
open Complex (ofReal_re ofReal_im conj_ofReal norm_real abs_re_le_norm mul_re mul_im add_re add_im
 sub_re conj_re re_ofReal_mul one_re one_im)
open ENNReal (ofReal ofReal_le_ofReal ofReal_mul toReal_ofReal)
open HasDerivAt (fun_sum)
open Function (ne_iff uncurry)
open scoped ENNReal Topology Real
private abbrev s2_Z (d : ℕ) := Fin d → ℤ
private abbrev s2_P (d : ℕ) := { n : s2_Z d // InPositiveHalfLattice n }
private abbrev s2_j {d} := @japaneseBracket d
private abbrev s2_f {d} := @fractionalFreq d
private abbrev s2_e {d} := euclideanModes d
private abbrev s2_m {d} := @s1_expMode d
private abbrev s2_D {d} := @truncatedInitialDisp d
private abbrev s2_h {d} := @hermitianCoord d
private abbrev s2_o {d f g} a b c := @Summable.of_nonneg_of_le d f g b c a
private abbrev s2_1 {d} := @s1_japaneseBracket_one_le d
private abbrev s2_g {d} := @s1_japaneseBracket_neg d
private abbrev s2_G {d} := @s1_fourierCoeff_hermitian_finset d
private abbrev s2_7 {d} := @s1_fourierCoeff_sub d
private abbrev s2_6 := @rpow_le_rpow_of_exponent_le
private abbrev s2_R {x y z : ℝ} := @rpow_le_rpow x y z
private abbrev s2_4 := @pow_le_pow_left₀
private abbrev s2_v := @eventually_atTop
private abbrev s2_i := @ofReal_integral_eq_lintegral_ofReal
private lemma s2_r {a b c : ℝ} (h : a ≤ b) (g : 0 ≤ c) : a * c ≤ b * c := by gcongr
private lemma s2_l {a b c : ℝ} (h : b ≤ c) (g : 0 ≤ a) : a * b ≤ a * c := by gcongr
private abbrev s2_5 {a b : ℝ} := mul_le_of_le_one_right (a := a) (b := b)
private abbrev s2_2 := abs_cos_le_one
private abbrev s2_a' := @abs_nonneg ℝ
private abbrev s2_b' := @mul_nonneg ℝ
private abbrev s2_c' := @integrable_const
private abbrev s2_e' := @sq_nonneg ℝ
private abbrev s2_k' := @abs_of_nonneg ℝ
private abbrev s2_h' := @le_mul_of_one_le_right ℝ
private abbrev s2_m0 := MeasurableSpace
private abbrev s2_c1 := @continuous_const
private abbrev s2_f0 := IsCenteredFiniteMoment
private abbrev s2_d0 := @IsHermitianIIDRandomData
private lemma s2_q' : (2 * π) ^ 2 ≤ 64 := by nlinarith [pi_le_four, two_le_pi]
private lemma s2_l' {d} (x : Fin d → ℝ) (i) : x i ^ 2 ≤ ∑ j, x j ^ 2 :=
 single_le_sum (fun _ _=>s2_e' _) (mem_univ i)
private lemma s2_n' {d} (b : ℝ) (n : s2_Z d) : s2_f b (-n) = s2_f b n := by
 simp[fractionalFreq,neg_eq_zero]
private lemma s2_d {a : ℝ} (h : |a| ≤ 1) : a ^ 2 ≤ 1 := by nlinarith [abs_le.mp h]
private lemma s2_s {a b : ℝ} (h : 0 ≤ b) (g : a ≤ b ^ 2) : sqrt a ≤ b :=
 sqrt_sq h ▸ sqrt_le_sqrt g
private lemma s2_U {d} (x : Fin d → ℝ) (i) : |x i| ≤ sqrt (∑ j, x j ^ 2) :=
 sqrt_sq_eq_abs _ ▸ sqrt_le_sqrt (s2_l' x i)
private lemma s2_E {a} [s2_m0 a] {u : Measure a} {p : a → Prop} (h : ∀ᵐ w ∂u, p w) :
 ∃ E, MeasurableSet E ∧ u Eᶜ = 0 ∧ ∀ w ∈ E, p w :=
 let⟨t,s,m,_⟩:=exists_measurable_superset_of_null h
 ⟨tᶜ,m.compl,by simpa,fun _ w=>by_contra fun g=>w (s g)⟩
private lemma s2_0 {d} (n : s2_P d) : n.1 ≠ 0 := fun h => by obtain ⟨_, g, _⟩ := n.2; simp [h] at g
private lemma s2_q {d N} {n : s2_Z d} : n ∈ s2_e N ↔ (∑ j, n j ^ 2) ≤ (N : ℤ) ^ 2 := by
 simp only[euclideanModes,mem_filter,Fintype.mem_piFinset,mem_Icc,and_iff_right_iff_imp]
 intro h j;refine abs_le.mp ?_;simpa[abs_of_nonneg (N.cast_nonneg (α:=ℤ))] using
  sq_le_sq.mp ((single_le_sum (fun i _=>sq_nonneg (n i)) (mem_univ j)).trans h)
private lemma s2_z {d N} : (0 : s2_Z d) ∈ s2_e N := s2_q.mpr (by simp)
private lemma s2_8 {d N} {n : s2_Z d} (h : n ∈ s2_e N) : -n ∈ s2_e N :=
 s2_q.mpr (by simpa using s2_q.mp h)
private lemma s2_9 {d a b} (h : a ≤ b) : s2_e (d := d) a ⊆ s2_e b := fun _ g =>
 s2_q.mpr ((s2_q.mp g).trans (by gcongr))
private def s2_M {d} (N : ℕ) : Finset (s2_P d) := by
 classical exact(s2_e N).subtype _
private lemma s2_k {d N} {n : s2_P d} : n ∈ s2_M N ↔ n.1 ∈ s2_e N := by classical simp [s2_M]
private lemma s2_p {d} (n : s2_Z d) : 0 < s2_j n := one_pos.trans_le (s2_1 n)
private lemma s2_n {d} (n : s2_Z d) (r : ℝ) : 0 ≤ s2_j n ^ r := rpow_nonneg (s2_p n).le r
private lemma s2_A {d} (n : s2_Z d) (a b : ℝ) : s2_j n ^ a * s2_j n ^ b = s2_j n ^ (a + b) :=
 (rpow_add (s2_p n) a b).symm
private lemma s2_w {d} (s x : ℝ) (n : s2_Z d) : 0 ≤ s2_j n ^ s * x ^ 2 :=
 s2_b' (s2_n n s) (s2_e' x)
private lemma s2_3 {x : ℝ} (h : 0 ≤ x) (r : ℝ) : (x ^ r) ^ 2 = x ^ (2 * r) := by
 rw[← rpow_natCast,←rpow_mul h];ring_nf
private lemma s2_Q {d} {b : ℝ} {n : s2_Z d} (h : n ≠ 0) : 0 < s2_f b n := by
 obtain⟨j,g⟩:=ne_iff.mp h;rw[s2_f,fractionalFreq,if_neg h]
 have:=(sq_pos_of_ne_zero (Int.cast_ne_zero (α:=ℝ).mpr g)).trans_le (s2_l' (n ·) j);positivity
private lemma s2_V {d} {b : ℝ} (p : 0 < b) {n : s2_Z d} (h : n ≠ 0) : (s2_f b n)⁻¹ ≤ 2 ^ b * s2_j n
 ^ (-b) ∧ s2_f b n ≤ s2_j n ^ b := by
 obtain⟨i,g⟩:=ne_iff.mp h;have j:=s2_p n
 have S:(1:ℝ)≤∑ k,(n k:ℝ)^2:=(show(1:ℝ)≤(n i:ℝ)^2 from mod_cast
  (sq_pos_of_ne_zero g:1≤n i^2)).trans (s2_l' (n ·) i)
 set q:=2*π*sqrt (∑ k,(n k:ℝ)^2)
 have e:q^2=(2*π)^2*∑ k,(n k:ℝ)^2:=by rw[mul_pow,sq_sqrt (by linarith)]
 have r:0<q:=by have:=sqrt_pos.mpr (one_pos.trans_le S);positivity
 rw[s2_f,fractionalFreq,if_neg h,rpow_neg j.le,←div_eq_mul_inv,←inv_div,
  ← div_rpow j.le two_pos.le];exact⟨inv_anti₀ (by positivity) (s2_R (by positivity)
  ((div_le_iff₀ two_pos).mpr (s2_s (by positivity) (show _≤(q*2)^2 by
   nlinarith[s2_l S (s2_e' (2*π)),two_le_pi]))) p.le),s2_R r.le (le_sqrt_of_sq_le (by
   linarith)) p.le⟩
private def s2_H {d} (e B : ℝ) (v : (Fin d → ℝ) → ℝ) :=
 (∀ x,|v x|≤B)∧∀ x y,|v x-v y|≤B*sqrt (∑ j,(x j-y j)^2)^e
private lemma s2_H' {d} {e A B : ℝ} {v} (h : s2_H (d := d) e A v) (f : A ≤ B) : s2_H e B v :=
 ⟨fun x=>(h.1 x).trans f,fun x y=>(h.2 x y).trans (by gcongr)⟩
private lemma s2_B {d} {e A B : ℝ} {u v : (Fin d → ℝ) → ℝ} (f : s2_H e A u) (g : s2_H e B v) : s2_H
 e (A + B) (fun x => u x + v x) :=
 ⟨fun x=>(abs_add_le ..).trans (add_le_add (f.1 x) (g.1 x)),fun x y=>by
  dsimp;rw[add_sub_add_comm,add_mul]
  exact(abs_add_le ..).trans (add_le_add (f.2 ..) (g.2 ..))⟩
private lemma s2_N {d} {e B : ℝ} {v : (Fin d → ℝ) → ℝ} (h : s2_H e B v) : s2_H e B (-v) :=
 ⟨fun x=>(abs_neg _).trans_le (h.1 x),fun x y =>
  (by dsimp;rw[← abs_neg];congr 1;ring:|_-_| = _).trans_le (h.2 x y)⟩
private lemma s2_F {d b} {e : ℝ} (F : Finset b) (B : b → ℝ) (f : b → (Fin d → ℝ) → ℝ) (c : ∀ i ∈ F,
 s2_H e (B i) (f i)) : s2_H e (∑ i ∈ F, B i) (fun x => ∑ i ∈ F, f i x) := by
 classical induction F using Finset.induction with
 | empty=>exact⟨by simp,by simp⟩
 | insert a G h s =>
   simpa[sum_insert h] using
    s2_B (c a (mem_insert_self ..)) (s fun _ m=>c _ (mem_insert_of_mem m))
private def s2_u {d} (n : s2_Z d) (x : Fin d → ℝ) := 2 * π * ∑ j, (n j : ℝ) * x j
private def s2_C {d} (q) (c : s2_P d → ℝ) (F) (x : Fin d → ℝ) :=
 ∑ n∈F,c n*cos (s2_u n.1 x+q)
private def s2_S {d} (b p q) (f : s2_P d → ℝ) (F) (t) :=
 s2_C q (fun n=>f n*cos (s2_f b n.1*t+p)) F
private lemma s2_x' {d a b} (h : a ≤ b) {q c} : (fun x => s2_C (d := d) q c (s2_M b) x - s2_C q c
 (s2_M a) x)=s2_C q c (s2_M b \ s2_M a) :=
 funext fun _=>(sum_sdiff_eq_sub fun _ m=>s2_k.mpr (s2_9 h (s2_k.mp m))).symm
private lemma s2_x {d} (n : s2_Z d) : ∃ N, ∀ M ≥ N, n ∈ s2_e M := ⟨(∑ j, n j ^ 2).toNat, fun M m =>
 s2_q.mpr <| by
  have h:∑ j,n j^2≤M :=
   Int.toNat_of_nonneg (sum_nonneg fun j _=>sq_nonneg (n j)) ▸ Nat.cast_le.mpr m
  rcases M with _ | _;exacts[by simpa using h,h.trans (by push_cast;nlinarith)]⟩
private def s2_t {d} (b : s2_P d → ℝ) (M : ℕ) (n) := by
 classical exact if n∈s2_M M then 0 else b n
private lemma s2_K {d M} {b : s2_P d → ℝ} (s : Summable b) (a : ∀ n, 0 ≤ b n) : (∀ n, 0 ≤ s2_t b M
 n) ∧ Summable (s2_t b M) :=
 have p n:0≤s2_t b M n:=by dsimp[s2_t];split_ifs <;> simp[a n]
 ⟨p,s2_o s p fun n=>by dsimp[s2_t];split_ifs <;> simp[a n]⟩
private lemma s2_L {d} (b : s2_P d → ℝ) : Tendsto (fun M => ∑' n, s2_t b M n) atTop (nhds 0) := by
 classical choose K k using s2_x (d:=d)
 refine((tendsto_tsum_compl_atTop_zero b).comp (tendsto_atTop.mpr fun F=>s2_v.mpr
  ⟨F.sup (K ·.1),fun _ m _ h=>s2_k.mpr (k _ _ ((le_sup h).trans m))⟩)).congr fun M =>
  (_root_.tsum_subtype ((s2_M (d:=d) M:Set (s2_P d))ᶜ) b).trans
   (by simp[s2_t,Set.indicator])
private lemma s2_O {d} {e R A} (p : 0 < e) (o : e ≤ 1) (r : 1 ≤ R) (q) (c : s2_P d → ℝ) (F) (a : ∀
 x, |s2_C q c F x| ≤ A) (b : ∀ l x, |s2_C (q + π / 2) (fun n => c n * (2 * π * n.1 l)) F x| ≤ R * A)
 : s2_H e ((d + 2) * R ^ e * A) (s2_C q c F) := by
 have t:=one_pos.trans_le r;have k:=(s2_a' _).trans (a 0)
 refine⟨fun x=>(a x).trans (le_mul_of_one_le_left k
  (by nlinarith[one_le_rpow r p.le,d.cast_nonneg (α:=ℝ)])),fun x y=>?_⟩
 set D:=sqrt (∑ j,(x j-y j)^2);have f:0≤D:=sqrt_nonneg _
 rw[mul_right_comm _ _ A,mul_assoc (_*A),←mul_rpow t.le f]
 by_cases h:1<R*D
 · exact((abs_sub ..).trans (by nlinarith[a x,a y]:_≤((d:ℝ)+2)*A)).trans
    (s2_h' (by positivity) (one_le_rpow h.le p.le))
 let u (s:ℝ) i:=y i+s*(x i-y i)
 refine(show _≤((d:ℝ)+2)*A*(R*D) by
  simpa[u,s2_C,s2_u] using norm_image_sub_le_of_norm_deriv_le_segment' (a:=0) (b:=1)
   (fun s _=>((fun_sum (u:=F) fun n _=>(((fun_sum fun l _ =>
    (((hasDerivAt_id' s).mul_const (x l-y l)).const_add (y l)).const_mul (n.1 l:ℝ)).const_mul
     (2*π)).add_const q).cos.const_mul (c n)).congr_deriv (show _=∑ l,(x l-y l) *
      s2_C (q+π/2) (fun n=>c n*(2*π*n.1 l)) F (u s) by
     simp only[s2_C,s2_u,u,←add_assoc,cos_add_pi_div_two,one_mul,mul_sum]
     rw[sum_comm];exact sum_congr rfl fun _ _=>sum_congr rfl fun _ _=>by ring))
    |>.hasDerivWithinAt) (fun s _=>(norm_eq_abs _).trans_le <| ((abs_sum_le_sum_abs ..).trans
    (sum_le_sum fun l _=>(abs_mul ..).trans_le (mul_le_mul (s2_U (fun j=>x j-y j) l)
     (b l (u s)) (by positivity) f))).trans (by
     simp only[sum_const,card_fin,nsmul_eq_mul]
     nlinarith[s2_b' k (s2_b' t.le f)])) 1 (by norm_num)) |>.trans <| s2_l (by
   rcases eq_or_lt_of_le (s2_b' t.le f) with g | g;exacts[by rw[← g];positivity,
    (rpow_one _).symm.trans_le (rpow_le_rpow_of_exponent_ge g (not_lt.mp h) o)]) (by positivity)
private lemma s2_b {c a} [Countable c] [s2_m0 a] {u : Measure a} {f : c → a → ℝ} {B : c → ℝ}
 (p : ∀ i w, 0 ≤ f i w) (m : ∀ i, Measurable (f i)) (q : ∀ i, 0 ≤ B i) (s : Summable B)
 (b : ∀ i, (∫⁻ w, ofReal (f i w) ∂u) ≤ ofReal (B i)) : ∀ᵐ w ∂u, Summable (f · w) :=
 (ae_lt_top (.tsum fun i=>(m i).ennreal_ofReal) (((lintegral_tsum fun i =>
  (m i).ennreal_ofReal.aemeasurable).trans_le (ENNReal.tsum_le_tsum b)).trans_lt
  (ENNReal.ofReal_tsum_of_nonneg q s ▸ ENNReal.ofReal_lt_top)).ne).mono fun _ h =>
  (ENNReal.summable_toReal h.ne).congr fun i=>toReal_ofReal (p i _)
private lemma s2_i' {a} [s2_m0 a] {u : Measure a} [IsProbabilityMeasure u] {f : a → ℝ} (m :
 Measurable f) (C) (h : ∀ x, |f x| ≤ C) : Integrable f u :=
 .of_bound m.aestronglyMeasurable C (.of_forall fun x=>(norm_eq_abs _).trans_le (h x))
private abbrev s2_Y (d q : ℕ) :=
 Σ j:ℕ,Fin (2^j) × Bool × Option (Fin d) × (Fin (d+1)→Fin (2^((j+4)*q)))
private lemma s2_p' (d q : ℕ) : Summable fun i : s2_Y d q => exp (-((4 * q * (d + 1) + 2 : ℕ) * (i.1
 + 1) : ℝ)) := by
 set A:=4*q*(d+1)+2;have p (i:s2_Y d q):=exp_nonneg (-(A*(i.1+1):ℝ))
 refine(summable_sigma_of_nonneg p).mpr ⟨fun _=>(hasSum_fintype _).summable,s2_o
  ((summable_geometric_of_lt_one (exp_nonneg (-1)) (by simp)).mul_left (2*(d+1):ℝ))
  (fun _=>tsum_nonneg fun _=>p _) fun j=>?_⟩
 rw[tsum_fintype];simp only[sum_const,card_univ,nsmul_eq_mul]
 rw[show(Fintype.card _:ℝ)*_ =
  2*(d+1)*(2^(j+(j+4)*q*(d+1))*exp (-(A*(j+1):ℝ))) by
   simp only[Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Fintype.card_option,
    Fintype.card_pi,prod_const,card_fin,pow_add,←pow_mul];push_cast;ring];gcongr
 grw [show(2:ℝ)≤exp 1 by linarith[add_one_le_exp (1:ℝ)]]
 rw[← exp_nat_mul,←exp_add,←exp_nat_mul];gcongr;dsimp[A];push_cast
 nlinarith[show(0:ℝ)≤j*(q*(d+1)) by positivity]
private def s2_D' (L x : ℝ) := if |x| ≤ L then x else 0
private lemma s2_g' {r L : ℝ} (a : 1 ≤ r) (b : r ≤ 2) (l : 0 < L) {q}
 (g : s2_f0 r q) : let D := s2_D' L; let K x := D x - ∫ y, D y ∂q
 let E:=∫ x,|x|^r ∂q;Measurable K∧(∀ x,|K x|≤2*L)∧|∫ x,D x ∂q|≤L^(1-r)*E ∧
  (∫ x,K x ∂q)=0∧(∫ x,K x^2 ∂q)≤L^(2-r)*E:=by
 obtain⟨p,k,z,n⟩:=g;have:=p;intro D K E;set c:=∫ x,D x ∂q
 have m:Measurable D :=
  .ite (measurableSet_le measurable_norm measurable_const) measurable_id measurable_const
 have f (x):|D x|≤L:=by dsimp[D,s2_D'];split_ifs with h;exacts[h,by simp[l.le]]
 have i:=s2_i' (u:=q) m L f;have j:=i.const_mul (2*c)
 have o:=s2_i' (u:=q) (m.pow_const 2) _ fun x=>by
  simpa[sq_abs] using s2_4 (s2_a' _) (f x) 2
 have s:=integral_sub k i;simp only[id,z,zero_sub] at s
 exact⟨m.sub_const _,fun x=>(abs_sub ..).trans (by
  linarith[f x,abs_integral_le_integral_abs.trans
   ((integral_mono i.abs (s2_c' L) f).trans_eq (by simp:_=L))]),by
  rw[show c = -∫ y,y-D y ∂q by linarith,abs_neg,←integral_const_mul _]
  refine abs_integral_le_integral_abs.trans (integral_mono (k.sub i).abs (n.const_mul _) fun x =>
   ?_);dsimp[D,s2_D'];split_ifs with h;· rw[sub_self,abs_zero];positivity
  have u:=not_le.mp h;simpa[← rpow_add (l.trans u)] using
   s2_r (rpow_le_rpow_of_nonpos l u.le (by linarith:1-r≤0)) (rpow_nonneg (s2_a' x) r),
  by simp[K,integral_sub i (s2_c' _)],by
  rw[show(∫ x,K x^2 ∂q)=(∫ x,D x^2 ∂q)-2*c*c+c^2 by
   simpa[integral_sub o j,integral_const_mul] using (integral_congr_ae (.of_forall fun x =>
    show K x^2=(D x^2-2*c*D x)+c^2 by dsimp[K];ring)).trans
    (integral_add (o.sub j) (s2_c' _)),←integral_const_mul (L^(2-r))]
  exact(show _≤∫ x,D x^2 ∂q by nlinarith[s2_e' c]).trans (integral_mono o (n.const_mul _)
   fun x=>by
    dsimp[D,s2_D'];split_ifs with h;swap;· rw[zero_pow two_ne_zero];positivity
    rcases eq_or_ne x 0 with rfl | u;· simp[zero_rpow (one_pos.trans_le a).ne']
    simpa[← sq_abs,←rpow_two,←rpow_add (abs_pos.mpr u)] using
     s2_r (s2_R (s2_a' x) h (by linarith:0≤2-r)) (rpow_nonneg (s2_a' x) r))⟩
private lemma s2_m' {I S} [s2_m0 S] {v : Measure S} [IsProbabilityMeasure v] {Z : I → S → ℝ}
 (u : ∀ n, Measurable (Z n)) (P : iIndepFun Z v) (z : ∀ n, (∫ w, Z n w ∂v) = 0) (F : Finset I)
 (b : ∀ n ∈ F, ∀ w, |Z n w| ≤ 1) :
 (∫⁻ w, ofReal (exp (∑ n ∈ F, Z n w)) ∂v) ≤ ofReal (exp (∑ n ∈ F, ∫ w, Z n w ^ 2 ∂v)) := by
 classical have O:=measurable_exp.ennreal_ofReal;induction F using Finset.induction with
 | empty=>simp
 | insert x H y s =>
   have F:=b x (mem_insert_self ..);have C:=O.comp (u x)
   have T:=O.comp (measurable_sum H fun n _=>u n)
   have l:IndepFun (Z x) (fun w=>∑ n∈H,Z n w) v:=by
    simpa[sum_fn] using (P.indepFun_finsetSum_of_notMem u y).symm
   simp_rw[sum_insert y,exp_add,ofReal_mul (exp_nonneg _)]
   refine((lintegral_map (f:=fun n:ℝ≥0∞ × ℝ≥0∞=>n.1*n.2) (by fun_prop)
    (C.prodMk T)).symm.trans (by
     rw[(indepFun_iff_map_prod_eq_prod_map_map C.aemeasurable T.aemeasurable).mp (l.comp O O),
      lintegral_prod_mul measurable_id'.aemeasurable measurable_id'.aemeasurable,
      lintegral_map measurable_id' C,lintegral_map measurable_id' T];rfl)).trans_le
    (mul_le_mul' ?_ (s fun _ m=>b _ (mem_insert_of_mem m)))
   have n:=s2_i' (u:=v) (u x).exp (exp 1) fun w =>
    (abs_of_pos (exp_pos _)).trans_le (exp_le_exp.mpr (le_of_abs_le (F w)))
   have i:=s2_i' (u:=v) (u x) 1 F;have t:=s2_i' (u:=v) ((u x).pow_const 2) 1 fun w=>by
    simpa[sq_abs] using s2_d (F w)
   have C:=s2_c' (μ:=v) (1:ℝ);dsimp;rw[← s2_i n (.of_forall fun _=>exp_nonneg _)]
   refine ofReal_le_ofReal ((integral_mono n ((C.add i).add t) fun w=>by
    dsimp;linarith[le_of_abs_le (abs_exp_sub_one_sub_id_le (F w))]).trans ?_)
   rw[integral_add' (C.add i) t,integral_add' C i,z x]
   simpa[add_comm] using add_one_le_exp (∫ w,Z x w^2 ∂v)
private def s2_Q' {d} j N := s2_M (d := d) N \ s2_M (2 ^ j - 1)
private abbrev s2_M' (j : ℕ) : ℝ := 2 ^ (j + 4)
private abbrev s2_U' (k : ℝ) (j : ℕ) := 2 * (2 : ℝ) ^ (-(j : ℝ) * k)
private abbrev s2_G' (d : ℕ) (b : ℝ) := ⌈b⌉₊ + 2 * d + 2
private abbrev s2_I' {d} (q : ℝ) (o : Option (Fin d)) := o.elim q fun _ => q + π / 2
private lemma s2_d' {d j N} (h : N ≤ 2 ^ (j + 1)) : s2_Q' (d := d) j N ⊆ s2_Q' j (2 ^ (j + 1)) :=
 sdiff_subset_sdiff (fun _ m=>s2_k.mpr (s2_9 h (s2_k.mp m))) Subset.rfl
private lemma s2_S' {d j N} {b : ℝ} (p : 0 < b) (h : N ≤ 2 ^ (j + 1)) {n : s2_P d} (T : n ∈ s2_Q' j
 N) : (2 : ℝ) ^ j ≤ s2_j n.1 ∧ (∀ l, |2 * π * (n.1 l : ℝ)| ≤ s2_M' j) ∧ s2_f b n.1 ≤ s2_M' j ^ b :=
 by
 obtain⟨f,g⟩:=mem_sdiff.mp T;set S:=∑ i,(n.1 i:ℝ)^2
 have:((2:ℝ)^j-1)^2+1≤S:=by simpa[S,Nat.cast_sub j.one_le_two_pow] using
  (mod_cast Int.add_one_le_iff.mpr (not_le.mp (mt (s2_k.mpr∘s2_q.mpr) g)) :
   (((2^j-1:ℕ):ℤ)^2+1:ℝ)≤_)
 have m:2*π*sqrt S≤s2_M' j:=by
  have:=s2_s (a:=S) (by positivity:(0:ℝ)≤2^(j+1))
   (by dsimp[S];exact_mod_cast s2_q.mp (s2_9 h (s2_k.mp f)))
  linarith[s2_r pi_le_four (sqrt_nonneg S),show s2_M' j=8*2^(j+1) by ring]
 exact⟨le_sqrt_of_sq_le (by
  nlinarith[s2_e' (3*(2:ℝ)^j-4),s2_r (show 4≤(2*π)^2 by nlinarith[two_le_pi])
   (show 0≤S by nlinarith)]),fun l=>by
  rw[abs_mul,s2_k' (by positivity)];exact(s2_l (s2_U _ l) (by positivity)).trans m,
  by have:=p.le;rw[s2_f,fractionalFreq,if_neg (s2_0 n)];gcongr⟩
private def s2_u' {d} (k) (a : s2_P d → ℝ) (j) (o : Option (Fin d)) (n) :=
 (s2_U' k j)⁻¹*a n*o.elim 1 fun l=>2*π*n.1 l/s2_M' j
private def s2_j' {d} (b k p q : ℝ) (y a : s2_P d → ℝ) (i : s2_Y d (s2_G' d b) × (Fin 1 → ℤ)) :=
 let ⟨⟨j, m, f, o, g⟩, l⟩ := i; let G : ℝ := 2 ^ ((j + 4) * s2_G' d b)
 exp ((bif f then 1 else -1)*s2_S b p (s2_I' q o) (fun n=>y n*s2_u' k a j o n)
  (s2_Q' j (2^j+m.1)) (l 0+(g 0).1/G) (fun c=>(g c.succ).1/G) -
  (4*s2_G' d b*(d+1)+2:ℕ)*(j+1))*s2_j l^(-2:ℝ)
private def s2_R' {d} (b e z p q : ℝ) (f : s2_P d → ℝ) :=
 ∃ A:ℕ→ℝ,(∀ i,0≤A i)∧Tendsto A atTop (nhds 0)∧∀ i N,i≤N→∀ t,
  s2_H e (A i*(1+|t|)^z) (s2_S b p q f (s2_M N) t-s2_S b p q f (s2_M i) t)
private lemma s2_w' {d} {b e k z : ℝ} (K : 0 < b) (O : 0 < e) (I : e ≤ 1) (B : e < k) (V : 0 <
 z) (p q) (X y a : s2_P d → ℝ) (T : ∀ j o {n}, n ∈ s2_Q' j (2 ^ (j + 1)) → |y n * s2_u' k a j o n|
 ≤ 1) (R : Summable (s2_j' b k p q y a)) (S : Summable fun n => s2_j n.1 ^ e * |(X n - y n) * a
 n|) : s2_R' b e z p q (fun n => X n * a n) := by
 classical
 let G j:=2^((j+4)*s2_G' d b);let U:=4*s2_G' d b*(d+1)+2
 have E (i):0≤s2_j' b k p q y a i:=s2_b' (exp_nonneg _) (s2_n ..)
 set H:=1+∑' i,s2_j' b k p q y a i;have D:1≤H:=le_add_of_nonneg_right (tsum_nonneg E)
 set C:=log H+U+1+2*(9^z/z);have:=log_nonneg D;have:0≤C:=by positivity
 have L (t:ℝ):1≤(1+|t|)^z:=one_le_rpow (by linarith[s2_a' t]) V.le
 have Q (j N) (S:2^j≤N) (M:N<2^(j+1)) (o) (t:ℝ) (x:Fin d→ℝ) :
     |s2_S b p (s2_I' q o) (fun n=>y n*s2_u' k a j o n) (s2_Q' j N) t x| ≤
      C*(j+1)*(1+|t|)^z:=by
  let f i:=Int.fract (Fin.cases t x i:ℝ);have P:(0:ℝ)<G j:=by positivity
  have w (i):0≤f i*G j:=s2_b' (Int.fract_nonneg _) P.le
  let g i:Fin (G j):=⟨⌊f i*G j⌋₊,(Nat.floor_lt (w i)).mpr
   (by simpa using mul_lt_mul_of_pos_right (Int.fract_lt_one _) P)⟩
  have h (i):|f i-(g i).1/G j|≤(G j:ℝ)⁻¹:=by
   rw[s2_k' (sub_nonneg.mpr ((div_le_iff₀ P).mpr (Nat.floor_le (w i)))),sub_div' P.ne',
    inv_eq_one_div];gcongr;linarith[Nat.lt_floor_add_one (f i*G j)]
  let l:Fin 1→ℤ:=fun _=>⌊t⌋;let s:=(l 0:ℝ)+(g 0).1/G j
  let r (i:Fin d):ℝ:=(g i.succ).1/G j;let v i:=Int.fract (x i)
  let F:=s2_S b p (s2_I' q o) (fun n=>y n*s2_u' k a j o n) (s2_Q' j N)
  have u (c):(bif c then 1 else -1)*F s r≤log H+U*(j+1)+2*log (s2_j l):=by
   have B:_≤H:=(R.le_tsum (⟨j,⟨N-2^j,by rw[pow_succ] at M;omega⟩,c,o,g⟩,l)
    fun _ _=>E _).trans (le_add_of_nonneg_left one_pos.le)
   have A:=rpow_pos_of_pos (s2_p l) 2;have n:=one_pos.trans_le D
   dsimp only[s2_j'] at B;rw[Nat.add_sub_cancel' S,rpow_neg (s2_p l).le,mul_inv_le_iff₀ A,
    ← le_log_iff_exp_le (mul_pos n A),log_mul n.ne' A.ne',log_rpow (s2_p l)] at B
   simp only[F,s,r,G,U,Nat.cast_pow,Nat.cast_ofNat] at B ⊢;linarith
  have B:|F t v-F s r|≤1:=by
   have J:2≤s2_M' j:=le_self_pow₀ one_le_two (by simp)
   have m:1≤s2_M' j:=by linarith
   simp only[F,s2_S,s2_C,←sum_sub_distrib];simp_rw[mul_assoc (y _*_),←mul_sub]
   refine((abs_sum_le_sum_abs ..).trans (sum_le_sum fun n c=>show _ ≤
       (s2_M' j^b+d*s2_M' j)*(G j:ℝ)⁻¹ by
    obtain⟨_,a,k⟩:=s2_S' K M.le c;rw[abs_mul,add_mul]
    refine(mul_le_of_le_one_left (by positivity) (T j o (s2_d' M.le c))).trans ?_
    rw[← sub_add_sub_cancel (_*_) (_*_) _,←sub_mul,←mul_sub]
    refine(abs_add_le ..).trans (add_le_add ?_ ?_)
    · grw [abs_mul,s2_2,mul_one,abs_cos_sub_cos_le,add_sub_add_right_eq_sub,←mul_sub,abs_mul,
       s2_k' (s2_Q (s2_0 n)).le,k]
      exact s2_l (by have:=h 0;dsimp only[f,s,l] at this;rwa[Int.fract,sub_sub] at this)
       (by positivity)
    · grw [abs_mul,s2_2,one_mul,abs_cos_sub_cos_le,add_sub_add_right_eq_sub]
      rw[s2_u,s2_u,←mul_sub,←sum_sub_distrib,mul_sum]
      exact(abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _ =>
       show _≤s2_M' j*(G j:ℝ)⁻¹ by
        rw[← mul_sub,←mul_assoc,abs_mul]
        exact mul_le_mul (a i) (h i.succ) (s2_a' _) (by positivity)).trans_eq
       (by simp[mul_assoc])))).trans ?_
   let A:=⌈b⌉₊+d+1;rw[sum_const,nsmul_eq_mul,←mul_assoc,mul_inv_le_iff₀ P,one_mul,
    show(G j:ℝ)=s2_M' j^d*(s2_M' j^A*s2_M' j) by
     simp only[G,s2_M',←pow_add,←pow_mul,Nat.cast_pow,Nat.cast_ofNat];congr 2
     dsimp[s2_G',A];ring]
   exact mul_le_mul (mod_cast (((card_le_card sdiff_subset).trans (card_subtype ..).le).trans
    ((card_filter_le ..).trans (card_filter_le ..))).trans (by
     simp only[Fintype.card_piFinset,Int.card_Icc,prod_const,card_fin];gcongr
     rw[pow_add];rw[pow_succ'] at M;have:=j.two_pow_pos;omega):_≤((2^(j+4))^d:ℝ))
    ((add_le_add ((s2_6 m (Nat.le_ceil b)).trans ((rpow_natCast _ _).trans_le (pow_le_pow_right₀ m
     (by omega)))) ((s2_r ((s2_4 two_pos.le J d).trans' (mod_cast d.lt_two_pow_self.le))
      (by positivity)).trans ((pow_succ _ d).symm.trans_le (pow_le_pow_right₀ m (by omega))))).trans
     (mul_two (s2_M' j^A) ▸ s2_l J (by positivity))) (by positivity) (by positivity)
  have Z:log (s2_j l)≤9^z/z*(1+|t|)^z:=by
   rw[div_mul_eq_mul_div,←mul_rpow (by norm_num) (by positivity),le_div_iff₀ V,mul_comm,
    ← log_rpow (s2_p l)];refine(log_le_self (s2_n l z)).trans (s2_R (s2_p l).le
    (s2_s (by positivity) (by
     simp only[l,univ_unique,sum_singleton]
     nlinarith[s2_r s2_q' (s2_e' ⌊t⌋),s2_a' t,s2_e' |t|,sq_abs (⌊t⌋:ℝ),
      s2_4 (s2_a' (⌊t⌋:ℝ)) (abs_le.mpr ⟨by linarith[Int.lt_floor_add_one t,neg_abs_le t],
       by linarith[Int.floor_le t,le_abs_self t]⟩:_≤1+|t|) 2])) V.le)
  change |F t x|≤_;rw[show F t x=F t v from sum_congr rfl fun n _=>by
   dsimp;rw[show s2_u n.1 x+s2_I' q o=s2_u n.1 v+s2_I' q o +
     (∑ i,n.1 i*⌊x i⌋:ℤ)*(2*π) by
    simp only[s2_u,v,Int.fract,Int.cast_sum,Int.cast_mul,mul_sum,sum_mul,mul_sub,
     sum_sub_distrib];ring_nf,cos_add_int_mul_two_pi]]
  have:|F s r|≤log H+U*(j+1)+2*log (s2_j l):=abs_le.mpr
   ⟨neg_le.mp (by simpa using u false),by simpa using u true⟩
  nlinarith[sub_add_cancel (F t v) (F s r) ▸ abs_add_le (F t v-F s r) (F s r),
   s2_h' (by positivity:0≤(log H+U+1)*(j+1)) (L t),
   show 0≤9^z/z*(1+|t|)^z by positivity,j.cast_nonneg (α:=ℝ)]
 set g:=(k-e)/2
 have T:0<g*log 2:=mul_pos (by dsimp[g];linarith) (log_pos one_lt_two)
 set f:=1+(g*log 2)⁻¹
 set o:=(2:ℝ)^(-g);have s:0<o:=by positivity
 have w:o<1:=rpow_lt_one_of_one_lt_of_neg one_lt_two (by dsimp[g];linarith)
 set J:=((d:ℝ)+2)*32*C*f;let W P:=s2_S b p q (fun n=>y n*a n) (s2_M P)
 have E (t j N) (S:2^j≤N) (M:N<2^(j+1)) :
     s2_H e (J*(1+|t|)^z*o^j) (fun x=>W N t x-W (2^j-1) t x):=by
  dsimp only[W,s2_S];rw[s2_x' ((Nat.sub_le ..).trans S)]
  have P:0<s2_M' j:=by positivity
  have D:0<s2_U' k j:=by positivity
  have c (o x):|s2_C (s2_I' q o) (fun n=>y n*a n*cos (s2_f b n.1*t+p) *
      o.elim 1 fun l=>2*π*n.1 l) (s2_Q' j N) x| ≤
      o.elim 1 (fun _=>s2_M' j)*(s2_U' k j*(C*(j+1)*(1+|t|)^z)):=by
   set m:=o.elim 1 (fun _=>s2_M' j)*s2_U' k j
   have Z:0<m:=by cases o <;> dsimp[m] <;> positivity
   rw[← mul_assoc];refine(s2_l (Q j N S M o t x) Z.le).trans_eq' ?_
   rw[← abs_of_pos Z,←abs_mul];congr 1;simp only[m,s2_S,s2_C,mul_sum,s2_u']
   exact sum_congr rfl fun _ _=>by cases o <;> dsimp <;> field_simp[D.ne',P.ne']
  refine s2_H' (s2_O O I (one_le_pow₀ one_le_two) q _ (s2_Q' j N)
   (by simpa using c none) fun l=>by simpa using c (some l)) ?_
  grw [show s2_M' j^e≤16*2^((j:ℝ)*e) by
    rw[s2_M',←rpow_natCast 2,←rpow_mul two_pos.le,Nat.cast_add,add_mul,rpow_add two_pos,
     mul_comm];exact s2_r ((s2_6 one_le_two (by push_cast;linarith:_≤(4:ℝ))).trans_eq
     (by norm_num)) (by positivity),
   show(j+1:ℝ)≤f*2^((j:ℝ)*g) by
    have:(j:ℝ)≤(g*log 2)⁻¹*2^((j:ℝ)*g):=(le_inv_mul_iff₀ T).mpr
     (by rw[rpow_def_of_pos two_pos];linarith[add_one_le_exp (log 2*(j*g))])
    rw[add_mul,one_mul];linarith[one_le_rpow (one_le_two (α:=ℝ)) (by positivity:0≤j*g)]]
  rw[show o^j=2^((j:ℝ)*e)*2^(-(j:ℝ)*k)*2^((j:ℝ)*g) by
   simp only[o,←rpow_natCast,←rpow_mul two_pos.le,←rpow_add two_pos];congr 1;dsimp[g]
   ring];dsimp[s2_U',J];ring_nf;rfl
 set B:=J*(1-o)⁻¹;have:0≤B:=by have:=sub_pos.mpr w;positivity
 have K (t) (i P:ℕ) (h:2^i-1≤P) :
     s2_H e (B*o^i*(1+|t|)^z) (fun x=>W P t x-W (2^i-1) t x):=by
  rcases eq_or_lt_of_le h with rfl | _
  · exact⟨fun _=>by dsimp;rw[sub_self,abs_zero];positivity,
     fun _ _=>by simp only[sub_self,abs_zero];positivity⟩
  set j:=Nat.log 2 P
  have A:=Nat.le_log_of_pow_le one_lt_two (show 2^i≤P by have:=i.two_pow_pos;omega)
  rw[show(fun x=>W P t x-W (2^i-1) t x)=fun x=>(∑ l∈Ico i j,
   (W (2^(l+1)-1) t x-W (2^l-1) t x))+(W P t x-W (2^j-1) t x) by
    ext;rw[sum_Ico_sub (fun l=>W (2^l-1) t _) A];ring]
  refine s2_H' (s2_B (s2_F _ _ _ fun l _=>E t l _
   (by have:=l.two_pow_pos;rw[pow_succ];omega) (Nat.sub_lt (by positivity) one_pos))
   (E t j P (Nat.pow_log_le_self 2 (by omega)) (Nat.lt_pow_succ_log_self one_lt_two P))) ?_
  rw[← mul_sum,←mul_add,←sum_Ico_succ_top A,sum_Ico_eq_sum_range]
  simp_rw[pow_add,←mul_sum];grw [(summable_geometric_of_lt_one s.le w).sum_le_tsum _
   fun _ _=>by positivity];rw[tsum_geometric_of_lt_one s.le w];dsimp[B];ring_nf;rfl
 let D n:=(X n-y n)*a n;let u n:=((d:ℝ)+2)*(s2_j n.1^e*|D n|)
 have R:=S.mul_left ((d:ℝ)+2);have A (n):0≤u n:=by have:=s2_n n.1 e;positivity
 have T (i):0≤∑' n,s2_t u i n:=tsum_nonneg (s2_K R A).1
 refine⟨fun i=>2*B*o^Nat.log 2 i+∑' n,s2_t u i n,fun i=>add_nonneg (by positivity)
  (T i),by
   simpa using (((tendsto_pow_atTop_nhds_zero_of_lt_one s.le w).comp (tendsto_atTop.mpr fun c =>
    s2_v.mpr ⟨2^c,fun _=>Nat.le_log_of_pow_le one_lt_two⟩)).const_mul (2*B)).add (s2_L u),
  fun i N Y t=>?_⟩
 have c (P r):s2_S b p q (fun n=>X n*a n) (s2_M P) t r =
     W P t r+s2_S b p q D (s2_M P) t r:=by
  simp only[W,s2_S,s2_C,D,←sum_add_distrib];exact sum_congr rfl fun _ _=>by ring
 have Z : 2 ^ Nat.log 2 i - 1 ≤ i:=by
  cases i <;> [exact Nat.zero_le _;exact(Nat.sub_le ..).trans (Nat.pow_log_le_self 2 (by omega))]
 rw[Pi.sub_def];simp_rw[c,add_sub_add_comm,add_mul];refine s2_B (by
  simpa[sub_sub_sub_cancel_right,two_mul,add_mul,mul_assoc] using
   s2_B (K t _ N (Z.trans Y)) (s2_N (K t _ i Z))) ?_;dsimp only[s2_S];rw[s2_x' Y]
 let F m:=D m*cos (s2_f b m.1*t+p)
 have l (m):|F m|≤|D m|:=(abs_mul ..).trans_le (s2_5 (s2_a' _) (s2_2 _))
 exact s2_H' (s2_F _ u _ fun n _=>by
  rw[show(fun x=>F n*cos (s2_u n.1 x+q))=s2_C q F {n} by ext;simp[s2_C]]
  simpa[u,mul_assoc] using s2_O O I (s2_1 n.1) q F {n}
   (fun _=>by rw[s2_C,sum_singleton,abs_mul];exact(s2_5 (s2_a' _) (s2_2 _)).trans (l n))
    fun j _=>by
    rw[s2_C,sum_singleton,abs_mul,abs_mul,mul_comm (s2_j _)]
    exact(s2_5 (by positivity) (s2_2 _)).trans (mul_le_mul (l n) (le_sqrt_of_sq_le (by
     rw[sq_abs,mul_pow];linarith[s2_l (s2_l' (fun r=>(n.1 r:ℝ)) j) (s2_e' (2*π))]))
     (s2_a' _) (s2_a' _)))
  (((sum_congr rfl fun _ m=>(if_neg (mem_sdiff.mp m).2).symm).trans_le
   ((s2_K (M:=i) R A).2.sum_le_tsum _ fun _ _=>(s2_K R A).1 _)).trans (s2_h' (T i) (L t)))
private lemma s2_W {d C} [s2_m0 C] {b r e k z : ℝ} (g : 0 < b) (j : 1 ≤ r) (o : r ≤ 2)
 (e0 : 0 < e) (c : e ≤ 1) (ek : e < k) (hz : 0 < z) (p q : ℝ) {H}
 (x : s2_f0 r H) {F : Measure C} {B R : C → s2_Z d → ℂ}
 (hd : s2_d0 F H B R) (ci) {a : s2_P d → ℝ} (y : Summable fun n => s2_j n.1 ^ (r * k) * |a n| ^ r) :
 ∀ᵐ w ∂F, let X n := s2_h B R (.inr (n, ci))
  Summable (fun n=>s2_j n.1^(2*k)*a n^2*X n w^2) ∧
   s2_R' b e z p q (fun n=>X n w*a n):=by
 classical
 have:=x.1;have:=hd.1;let X n:=s2_h B R (.inr (n,ci))
 have I (n):=hd.2.2.2 (.inr (n,ci))
 have r0:=one_pos.trans_le j;set E:=∫ x,|x|^r ∂H
 let v n:=s2_j n.1^(r*k)*|a n|^r;have s:=y.mul_left E
 let L n:=if a n=0 then 1 else (|a n| * s2_j n.1^k)⁻¹
 have S (n):0<L n:=by
  dsimp[L];split_ifs;exacts[one_pos,by have:=s2_p n.1;positivity]
 have lr (n m) (f:0<m):s2_j n.1^(m*k)*(L n^(m-r)*|a n|^m)=v n:=by
  by_cases g:a n=0;· simp[v,g,zero_rpow f.ne',zero_rpow r0.ne']
  have u:=abs_pos.mpr g;have:=s2_n n.1 k;dsimp[L,v]
  rw[if_neg g,inv_rpow (by positivity),←rpow_neg (by positivity),neg_sub,mul_rpow u.le this,
   ← rpow_mul (s2_p _).le,mul_right_comm,←rpow_add u,sub_add_cancel,mul_comm (_^r),
   ← mul_assoc,s2_A];ring_nf
 let D n:=s2_D' (L n);let K n x:=D n x-∫ y,D n y ∂H;have N (n):=s2_g' j o (S n) x
 let Y n w:=K n (X n w);have m (n):Measurable (Y n):=(N n).1.comp (I n).1
 have B (n) {f:ℝ→ℝ} (g:Measurable f):(∫ w,f (X n w) ∂F)=∫ y,f y ∂H :=
  (integral_map (I n).1.aemeasurable g.aestronglyMeasurable).symm.trans (by rw[(I n).2])
 have P (n):0≤v n:=s2_b' (s2_n ..) (by positivity)
 have U (n):0≤E*v n:=s2_b' (integral_nonneg fun _=>by positivity) (P n)
 let V n w:=s2_j n.1^k*|a n| * |X n w|;let f n w:=min (V n w) (V n w^2)
 have Q (n w):0≤V n w:=s2_b' (s2_b' (s2_n ..) (s2_a' _)) (s2_a' _)
 have O (n w):0≤f n w:=le_min (Q n w) (s2_e' _)
 have t:=s2_b (u:=F) O (fun n=>let u:=(I n).1.norm.const_mul _;u.min (u.pow_const 2))
  U s fun n=>(lintegral_mono fun w=>ofReal_le_ofReal <| (show f n w≤V n w^r by
   rcases eq_or_lt_of_le (Q n w) with g | g;· simp[f,←g,zero_rpow r0.ne']
   rcases le_or_gt (V n w) 1 with h | h
   · exact(min_le_right ..).trans ((rpow_two _).symm.trans_le (rpow_le_rpow_of_exponent_ge g h o))
   · exact(min_le_left ..).trans ((rpow_one _).symm.trans_le (s2_6 h.le j))).trans_eq
   (show _=v n*|X n w|^r by
    rw[mul_rpow (s2_b' (s2_n ..) (s2_a' _)) (s2_a' _),
     mul_rpow (s2_n ..) (s2_a' _),←rpow_mul (s2_p _).le,mul_comm k])).trans_eq <| by
   have u:=(continuous_abs.measurable.pow_const r).ennreal_ofReal;simp_rw[ofReal_mul (P n)]
   rw[lintegral_const_mul _ (show Measurable fun w=>ofReal (|X n w|^r) from u.comp (I n).1),
    ← lintegral_map u (I n).1,(I n).2,
    ← s2_i x.2.2.2 (.of_forall fun _=>by positivity),←ofReal_mul (P n),mul_comm E]
 let J:=s2_u' k a
 have a1 (j o) {n} (T:n∈s2_Q' j (2^(j+1))) :
     |J j o n|≤2⁻¹*s2_j n.1^k*|a n|:=by
  dsimp only[J,s2_u'];rw[abs_mul,abs_mul,abs_inv,s2_k' (by positivity)]
  refine(s2_5 (by positivity) (by
   cases o with
   | none=>simp
   | some l =>
     simpa[abs_div] using (div_le_one₀ (by positivity)).mpr
      ((s2_S' g le_rfl T).2.1 l))).trans (s2_r ?_ (s2_a' _))
  rw[s2_U',mul_inv,←rpow_neg two_pos.le,neg_mul,neg_neg,rpow_mul two_pos.le,rpow_natCast]
  exact s2_l (s2_R (by positivity) (s2_S' g le_rfl T).1 (e0.trans ek).le) (by norm_num)
 have T (j o w) {n} (T:n∈s2_Q' j (2^(j+1))):|Y n w*J j o n|≤1:=by
  have:=S n;have:=s2_p n.1;rw[abs_mul];grw [(N n).2.1,a1 j o T]
  by_cases g:a n=0;· simp[g]
  have:=abs_pos.mpr g;dsimp only[L];rw[if_neg g];field_simp;rfl
 let M:=s2_G' d b;let x:=4*M*(d+1)+2;let u i w:=s2_j' b k p q (Y · w) a i
 let A (i:s2_Y d M):=exp (∑' n,E*v n)*exp (-(x*(i.1+1):ℝ))
 have i (m):0≤A m:=s2_b' (exp_nonneg _) (exp_nonneg _)
 have l:=s2_b (u:=F) (f:=u) (B:=fun i=>A i.1*s2_j i.2^(-2:ℝ))
  (fun i _=>s2_b' (exp_nonneg _) (s2_n ..))
  (fun⟨⟨_,_,_,_,_⟩,_⟩=>by dsimp only[u,s2_j',s2_S,s2_C];fun_prop)
  (fun m=>s2_b' (i m.1) (s2_n ..))
  (summable_mul_of_summable_norm (f:=A) (g:=fun l=>s2_j l^(-2:ℝ))
   (((s2_p' d M).mul_left _).congr fun m=>(norm_of_nonneg (i m)).symm)
   ((s1_lattice_rpow_summable (by norm_num)).congr fun m=>(norm_of_nonneg (s2_n m (-2))).symm))
  fun⟨⟨j,n,f,o,g⟩,l⟩=>by
   have h:=s2_d' (d:=d) (show 2^j+n.1≤2^(j+1) by have:=n.2;rw[pow_succ];omega)
   let P:ℝ:=bif f then 1 else -1;let G:ℝ:=2^((j+4)*M)
   let c n:=P*J j o n*cos (s2_f b n.1*(l 0+(g 0).1/G)+p) *
    cos (s2_u n.1 (fun r=>(g r.succ).1/G)+s2_I' q o)
   have W (n):|c n|≤|J j o n|:=by
    simp only[c,abs_mul,show |P| = 1 by cases f <;> simp[P],one_mul]
    exact(s2_5 (by positivity) (s2_2 _)).trans (s2_5 (s2_a' _) (s2_2 _))
   let Z n w:=Y n w*c n
   rw[ofReal_mul (i _),ofReal_mul (exp_nonneg _),mul_assoc]
   dsimp only[u,s2_j',A,s2_S,s2_C]
   simp_rw[sub_eq_add_neg,exp_add,mul_assoc,ofReal_mul (exp_nonneg _)]
   rw[lintegral_mul_const _ ((measurable_sum _ fun n _=>(m n).mul_const _).const_mul
    _).exp.ennreal_ofReal];simp only[x,M,mul_assoc];gcongr
   refine((s2_m' (v:=F) (Z:=Z) (fun n=>(m n).mul_const _)
    (((hd.2.2.1.precomp (g:=fun x=>.inr (x,ci)) fun _ _ s =>
     (Prod.mk.inj (Sum.inr.inj s)).1).comp _ fun n=>(N n).1).comp (fun n s=>s*c n)
     fun _=>measurable_id.mul_const _)
    (fun n=>by rw[integral_mul_const,B n (N n).1,(N n).2.2.2.1,zero_mul]) _
    fun n R w=>(abs_mul ..).trans_le ((s2_l (W n) (s2_a' _)).trans
     ((abs_mul ..).symm.trans_le (T j o w (h R))))).trans_eq'
     (by simp only[mul_sum,Z,c,P,G,M,J,mul_assoc,mul_left_comm P])).trans <|
    ofReal_le_ofReal <| exp_le_exp.mpr <| (sum_le_sum fun n R=>by
     have:=S n;dsimp only[Z];simp_rw[mul_pow]
     rw[integral_mul_const,B n ((N n).1.pow_const 2),←sq_abs (c n)]
     grw [(N n).2.2.2.2,(W n).trans (a1 j o (h R))]
     refine(s2_5 (U n) (by norm_num:(4⁻¹:ℝ)≤1)).trans_eq' ?_
     simp only[mul_pow,s2_3 (s2_p _).le,←lr n 2 two_pos,←rpow_two |a n|]
     dsimp only[E];ring).trans (s.sum_le_tsum _ fun _ _=>U _)
 refine(t.and l).mono fun w ⟨x,y⟩=>⟨s2_o (x.mul_left (1+∑' m,f m w))
  (fun n=>s2_b' (s2_w (2*k) (a n) n.1) (s2_e' _)) fun n =>
   have:=tsum_nonneg (O · w);have l:=x.le_tsum n fun _ _=>O _ w
   (show _=V n w^2 by
    simp only[X,V,mul_pow,sq_abs,s2_3 (s2_p n.1).le]).trans_le <| by
    rw[add_mul,one_mul];dsimp[f] at l ⊢;rcases le_total (V n w) (V n w^2) with e | e
    · rw[min_eq_left e] at l ⊢;linarith[sq (V n w) ▸ s2_r l (Q n w),Q n w]
    · rw[min_eq_right e];linarith[s2_b' this (s2_e' (V n w))],
  s2_w' g e0 c ek hz p q (X · w) (Y · w) a (fun j o _=>T j o w) y <| s2_o (s.add x)
   (fun n=>s2_b' (s2_n ..) (s2_a' _)) fun n=>?_⟩
 have:=s2_n n.1 k;grw [s2_6 (s2_1 n.1) ek.le]
 rw[show(X n w-Y n w)*a n=(∫ c,D n c ∂H)*a n+(X n w-D n (X n w))*a n by
  dsimp[Y,K];ring];grw [abs_add_le];simp only[mul_add,abs_mul];refine add_le_add (by
  grw [(N n).2.2.1];exact(by
   rw[← lr n 1 one_pos,one_mul,rpow_one]
   dsimp only[E];ring:_=E*v n).le) ?_
 by_cases c:a n=0;· simp[c,O n w]
 dsimp[D,s2_D'];split_ifs with h;· simp[O n w]
 rw[sub_zero,mul_left_comm,mul_comm];refine le_min le_rfl ?_
 refine sq (V n w) ▸ s2_h' (Q n w) ?_;have g:=(not_le.mp h).le;dsimp only[L] at g
 rwa[if_neg c,inv_le_iff_one_le_mul₀' (mul_pos (abs_pos.mpr c) (rpow_pos_of_pos (s2_p _) k)),
  mul_comm |a n|] at g
private lemma s2_J {d N} (f : s2_Z d → ℝ) : (∑ n ∈ s2_e N, f n) = f 0 + ∑ n ∈ s2_M N, (f n.1 + f
 (-n.1)) := by
 classical
 set p:=InPositiveHalfLattice (d:=d)
 have q (g:s2_Z d→ℝ):(∑ n∈s2_M N,g n.1)=∑ n∈s2_e N,if p n then g n else 0:=by
  simp[s2_M,p,sum_filter]
 rw[sum_add_distrib,q f,q fun n=>f (-n),show(∑ n∈s2_e N,if p n then f (-n) else 0) =
  ∑ n∈s2_e N,if p (-n) then f n else 0 from sum_bij (fun n _=>-n) (fun _=>s2_8)
   (fun _ _ _ _=>neg_inj.mp) (fun n h=>⟨-n,s2_8 h,neg_neg n⟩) (by simp),←sum_add_distrib,
  show f 0=∑ n∈s2_e N,if n=0 then f n else 0 by simp[s2_z],←sum_add_distrib]
 exact sum_congr rfl fun n _=>by
  rcases s1_halfLattice_trichotomy n with ⟨rfl,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_⟩ <;> simp[p, *]
private lemma s2_I {d} {g : s2_Z d → ℝ} (p : ∀ m, 0 ≤ g m) (e : ∀ m, g (-m) = g m) {b : s2_P d → ℝ}
 (s : Summable b) (f : ∀ n, g n.1 ≤ b n) : Summable g ∧ (∑' m, g m) ≤ g 0 + 2 * ∑' n, b n := by
 choose K k using s2_x (d:=d)
 have u (F):(∑ m∈F,g m)≤g 0+2*∑' n,b n:=by
  refine((sum_le_sum_of_subset_of_nonneg (fun m h=>k m _ (le_sup h))
   fun _ _ _=>p _).trans_eq (s2_J g)).trans ?_;simp_rw[e,←two_mul,←mul_sum]
  linarith[(sum_le_sum fun n _=>f n).trans (s.sum_le_tsum (s2_M (F.sup K)) fun n _ =>
   (p n.1).trans (f n))]
 have q:=summable_of_sum_le p u;exact⟨q,q.tsum_le_of_sum_le u⟩
private lemma s2_y {d} (n : s2_Z d) (x) : s2_m n x = .exp ((s2_u n x : ℂ) * .I) := by
 simp only[s1_expMode,s2_u];push_cast;simp only[mul_sum,sum_mul]
 exact congrArg _ (sum_congr rfl fun _ _=>by ring)
private lemma s2_T {d N} (c : s2_Z d → ℂ) :
 let v x := ∑ n ∈ s2_e N, (c n * s2_m n x).re; IsPeriodic d v ∧ Continuous v :=
 ⟨fun _ _=>sum_congr rfl fun _ _=>by simp[s1_expMode_periodic],
  by unfold s2_m s1_expMode;fun_prop⟩
private def s2_a {d} (b : ℝ) (u v : s2_Z d → ℂ) (c : Fin 4) (n : s2_P d) :=
 match c with
 | 0=>2*(u n.1).re | 1=>-2*(u n.1).im
 | 2=>2*(v n.1).re/s2_f b n.1 | 3=>-2*(v n.1).im/s2_f b n.1
private def s2_c {d} (u v : s2_Z d → ℂ) (b t : ℝ) (n : s2_Z d) : ℂ :=
 (cos (s2_f b n*t):ℝ)*u n+(if n=0 then t else sin (s2_f b n*t)/s2_f b n:ℝ)*v n
private def s2_X' (d) {m} [s2_m0 m] (b s e z : ℝ) (v : Measure m) (U V : m → s2_Z d → ℂ) :=
 ∃ E,MeasurableSet E∧v Eᶜ = 0∧∀ w∈E,
  let u N t x:=∑ n∈s2_e N,(s2_c (U w) (V w) b t n*s2_m n x).re
  ∃ f,Continuous (uncurry f)∧(∀ t,IsHolderPeriodic d e (f t)) ∧
   IsContinuousInSobolevOn d s .univ f∧(∀ (T) {q},0<q→∃ J,∀ N≥J,∀ t∈Set.Icc (-T) T,
    (∀ x,|u N t x-f t x|<q)∧holderNorm d e (fun x=>u N t x-f t x)<q ∧
     sobolevNorm d s (fun x=>u N t x-f t x)<q)∧(∀ {q},0<q→∃ J,∀ N≥J,∀ P≥J,∀ t,
    sobolevNorm d (s-b) (fun x=>deriv (u N · x) t-deriv (u P · x) t)<q)∧∃ C>0,∀ t,
   holderNorm d e (fun x=>f t x-(U w 0).re-t*(V w 0).re)≤C*(1+|t|)^z
private lemma s2_X {d C} [s2_m0 C] {b r s e k z : ℝ} (hb : 0 < b) (i : 1 ≤ r) (j : r ≤ 2)
 (e0 : 0 < e) (l : e ≤ 1) (m : e < k) (n : s ≤ k) (hz : 0 < z) {D} (o : s2_f0 r D)
 {F : Measure C} {g h : C → s2_Z d → ℂ} (p : s2_d0 F D g h) (U V : C → s2_Z d → ℂ)
 (h0 : ∀ w n, U w (-n) = starRingEnd ℂ (U w n) ∧ V w (-n) = starRingEnd ℂ (V w n))
 (a : Fin 4 → s2_P d → ℝ) (hw : ∀ w c n, s2_a b (U w) (V w) c n = s2_h g h (.inr (n, c)) w * a c n)
 (q : ∀ c, Summable fun n => s2_j n.1 ^ (r * k) * |a c n| ^ r) : s2_X' d b s e z F U V := by
 classical
 have:=(s1_unitCube_volume d).2
 let P:Fin 4→ℝ:=![0,0,-π/2,-π/2];let Q:Fin 4→ℝ:=![0,-π/2,0,-π/2]
 refine s2_E <| (ae_all_iff.mpr fun c =>
  s2_W hb i j e0 l m hz (P c) (Q c) o p c (q c)).mono fun w hm=>?_
 intro u;set c:=s2_c (U w) (V w) b
 have x {B v} (p:IsPeriodic d v) (q:Continuous v) (f:s2_H e B v):=by
  have m:=(s2_a' _).trans (f.1 0)
  exact(s1_holderNorm_le_of_bounds e0 m m p q f.1 f.2).imp_right fun _ =>
   show _≤2*B by linarith
 have v (t n):c t (-n)=starRingEnd ℂ (c t n):=by
  simp only[c,s2_c,s2_n',neg_eq_zero,map_add,map_mul,conj_ofReal,(h0 w n).1,(h0 w n).2]
 have l (N t x):u N t x=(U w 0).re+t*(V w 0).re +
     ∑ i,s2_S b (P i) (Q i) (s2_a b (U w) (V w) i) (s2_M N) t x:=by
  dsimp only[u];rw[s2_J,show(c t 0*s2_m 0 x).re=(U w 0).re+t*(V w 0).re by
   simp[c,s2_c,fractionalFreq,s1_expMode],Fin.sum_univ_four]
  simp only[s2_S,s2_C,←sum_add_distrib,add_right_inj];refine sum_congr rfl fun n _=>?_
  change(c t n.1*_).re+(c t (-n.1)*_).re=_
  rw[v,s2_m,s1_expMode_neg,←map_mul,conj_re,←two_mul,mul_re,←s2_m,s2_y]
  simp only[c,s2_c,if_neg (s2_0 n),s2_a,P,Q,Fin.isValue,Matrix.cons_val_zero,
   Matrix.cons_val_one,Matrix.cons_val,add_zero,neg_div,←sub_eq_add_neg,cos_sub_pi_div_two,
   Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im,add_re,add_im,mul_re,mul_im,
   ofReal_re,ofReal_im];ring
 have y {v} (p:IsPeriodic d v) (q:Continuous v):MemLp v 2 (volume.restrict (UnitCube d)) :=
  let⟨M,_,f⟩:=s1_periodic_continuous_bounded p q
  .of_bound q.aestronglyMeasurable M (.of_forall f)
 have sd (n:s2_Z d) (t):HasDerivAt (fun q=>if n=0 then q else sin (s2_f b n*q) /
     s2_f b n) (cos (s2_f b n*t)) t:=by
  by_cases f:n=0;· simpa[f,fractionalFreq] using hasDerivAt_id' t
  have:=(s2_Q (b:=b) f).ne';simp only[if_neg f]
  exact(((hasDerivAt_id' t).const_mul _).sin.div_const _).congr_deriv (by field_simp)
 have Q (n):Continuous (c · n):=((by fun_prop:Continuous _).mul s2_c1).add
  ((Complex.continuous_ofReal.comp (continuous_iff_continuousAt.mpr fun t =>
   (sd n t).continuousAt)).mul s2_c1)
 choose f r M B using fun c=>(hm c).2
 let A c:=∑ j,f j c;have i (c):0≤A c:=sum_nonneg fun j _=>r j c
 have m {i N} (H:i≤N) (t):s2_H e (A i*(1+|t|)^z) (fun x=>u N t x-u i t x):=by
  simp_rw[l,funext (hw w _),add_sub_add_left_eq_sub,←sum_sub_distrib,A,sum_mul]
  exact s2_F univ _ _ fun j _=>B j i N H t
 have p (C) {q} (D:0<q):∃ J,∀ i≥J,A i*C<q:=s2_v.mp <|
  ((tendsto_finsetSum univ fun j _=>M j).mul_const C).eventually (gt_mem_nhds (by simpa))
 choose W E using fun t x=>cauchySeq_tendsto_of_complete <| Metric.cauchySeq_iff'.mpr
  fun q C=>let⟨J,I⟩:=p ((1+|t|)^z) C
   ⟨J,fun _ y=>(dist_eq ..).trans_lt (((m y t).1 x).trans_lt (I J le_rfl))⟩
 have R (i t):s2_H e (A i*(1+|t|)^z) (fun x=>u i t x-W t x) :=
  let g x:=tendsto_const_nhds.sub (E t x)
  ⟨fun x=>le_of_tendsto (g x).abs (s2_v.mpr ⟨i,fun N H=>abs_sub_comm (u N t x) _ ▸
   (m H t).1 x⟩),fun x y=>le_of_tendsto ((g x).sub (g y)).abs (s2_v.mpr ⟨i,fun _ H =>
   (by rw[← abs_neg];congr 1;ring:|_-_| = _).trans_le ((m H t).2 x y)⟩)⟩
 have I:Continuous (uncurry W):=continuous_iff_continuousAt.mpr fun y =>
  ((Metric.tendstoUniformlyOn_iff.mpr fun q D=>s2_v.mpr <| (p ((2+|y.1|)^z)
   D).imp fun _ C c m x (n:|x.1|<_)=>(dist_eq ..).trans_lt <| (abs_sub_comm ..).trans_lt <|
    ((R c x.1).1 x.2).trans_lt ((s2_l (s2_R (by positivity) (by linarith) hz.le) (i c)).trans_lt
     (C c m))).continuousOn (.of_forall fun _ =>
   (continuous_finsetSum _ fun n _=>Complex.continuous_re.comp (((Q n).comp continuous_fst).mul
    (by unfold s2_m s1_expMode;fun_prop))).continuousOn)).continuousAt
   ((isOpen_lt continuous_fst.abs s2_c1).mem_nhds (lt_add_one |y.1|))
 have Y (t):IsPeriodic d (W t):=fun x m =>
  tendsto_nhds_unique (E t _) ((E t x).congr fun _=>((s2_T (c t)).1 x m).symm)
 have O (t):Continuous (W t):=I.comp (s2_c1.prodMk continuous_id)
 have Z {N} (C:s2_Z d→ℂ):=(y (s2_T (N:=N) C).1 (s2_T C).2).integrable one_le_two
 have X (t):=(y (Y t) (O t)).integrable one_le_two
 have P (N t):=s2_G (s2_e N) (fun _=>s2_8) (c t) fun m _=>v t m
 have K (t n):fourierCoeff (W t) n=c t n:=dist_le_zero.mp <| le_of_forall_pos_le_add
  fun q D=>let⟨J,o⟩:=p ((1+|t|)^z) D;let⟨L,m⟩:=s2_x n;let N:=max J L;by
   rw[zero_add,dist_eq_norm,←(P N t n).trans (if_pos (m N (le_max_right ..))),
    ← s2_7 (X t) (Z (c t))];exact(s1_fourierCoeff_norm_le _ n).trans (by
    simpa using integral_mono ((X t).sub (Z (c t))).abs (s2_c' q) fun x =>
     abs_sub_comm (u N t x) _ ▸ ((R N t).1 x).trans (o N (le_max_left ..)).le)
 have B (x y:ℂ):‖x+y‖^2≤2*(‖x‖^2+‖y‖^2) :=
  (s2_4 (by positivity) (norm_add_le ..) 2).trans (by nlinarith[s2_e' (‖x‖-‖y‖)])
 let g:=s2_a b (U w) (V w);let S n:=∑ j,s2_j n.1^(2*s)*g j n^2
 have r (n):0≤S n:=sum_nonneg fun _ _=>s2_w _ _ _
 have k:Summable S:=summable_sum fun j _=>s2_o (hm j).1 (fun _=>s2_w _ _ _) fun n=>by
  rw[show g j n=_ from hw w j n,mul_comm _ (a j n),mul_pow,←mul_assoc]
  exact s2_r (s2_r (s2_6 (s2_1 _) (by linarith)) (s2_e' _)) (s2_e' _)
 have M (n):2*s2_j n.1^(2*s)*(‖U w n.1‖^2+‖V w n.1‖^2/s2_f b n.1^2) ≤
     S n:=(s2_r (s2_r (by norm_num:(2:ℝ)≤4) (s2_n ..)) (by positivity)).trans_eq <| by
  simp only[S,g,Fin.sum_univ_four,s2_a,div_pow,←Complex.normSq_eq_norm_sq,
   Complex.normSq_apply];ring
 have j {y v b}:=s2_I (d:=d) (g:=fun m=>s2_j m^(2*y)*‖fourierCoeff v m‖^2) (b:=b)
  (fun _=>s2_w _ _ _) fun _=>by simp[s2_g,s1_fourierCoeff_neg]
 have o {y q} (D:0<q) {v B} (u:Summable B) f
  (i:‖fourierCoeff v 0‖^2+2*(∑' n,B n)<q^2) :
  sobolevNorm d y v<q:=sqrt_sq D.le ▸ sqrt_lt_sqrt (tsum_nonneg fun _=>s2_w _ _ _)
   (((j u f).2.trans_eq (by simp[japaneseBracket])).trans_lt i)
 have f {q} (D:0<q):∃ J,∀ N≥J,2*(∑' n,s2_t S N n)<q^2:=s2_v.mp <|
  ((s2_L S).const_mul 2).eventually (gt_mem_nhds (by simpa using sq_pos_of_pos D))
 have G (t n):s2_j n.1^(2*s)*‖c t n.1‖^2≤S n:=(M n).trans' <| by
  have:=s2_n n.1 (2*s);dsimp[c,s2_c];grw [B];simp only[if_neg (s2_0 n),norm_mul,
   norm_real,norm_eq_abs,mul_pow,sq_abs,div_pow]
  grw [s2_d (s2_2 _),s2_d (abs_sin_le_one _)];ring_nf;rfl
 have L (t):=x (v:=fun x=>W t x-(U w 0).re-t*(V w 0).re)
  (fun x m=>by simp only[Y t x m]) (by have:=O t;fun_prop) (by
   have C:s2_M (d:=d) 0 = ∅:=eq_empty_of_forall_notMem fun x j=>s2_0 x <| funext fun i =>
    by simpa using (s2_l' (fun r=>x.1 r) i).trans (mod_cast s2_q.mp (s2_k.mp j):_≤(0:ℝ))
   convert s2_N (R 0 t) using 1
   ext q;have:=l 0 t q;simp[s2_S,s2_C,C] at this;dsimp;linarith)
 refine⟨W,I,fun t=>⟨Y t,O t,(L t).1.2.2.imp fun _ ⟨n,o⟩ =>
  ⟨n,fun x y=>by simpa using o x y⟩⟩,⟨fun t _=>⟨Y t,y (Y t) (O t),
   (j k fun n=>K t n.1 ▸ G t n).1⟩,fun t _ q D=>?_⟩,fun T q D=>?_,fun D=>?_,
  2*A 0+1,by linarith[i 0],fun t=>(L t).2.trans (by
   nlinarith[show(0:ℝ)≤(1+|t|)^z by positivity])⟩
 · let F (n:s2_P d) y:=s2_j n.1^(2*s)*‖c y n.1-c t n.1‖^2
   have q (n y):F n y≤4*S n:=by
    have:=s2_n n.1 (2*s);dsimp[F];rw[sub_eq_add_neg];grw [B];rw[norm_neg]
    linarith[G y n,G t n]
   obtain⟨v,i,j⟩:=Metric.eventually_nhds_iff.mp <| ((((Q 0).sub
    (s2_c1 (y:=c t 0))).norm.pow 2 |>.add ((continuous_tsum (f:=F) (fun n =>
     (((Q n.1).sub s2_c1).norm.pow 2).const_mul _) (k.mul_left 4) fun n y =>
     (norm_of_nonneg (s2_w _ _ _)).trans_le (q n y)).const_mul 2)).continuousAt (x:=t)).eventually
    (gt_mem_nhds (by simpa[F] using sq_pos_of_pos D))
   exact⟨v,i,fun y _ m=>o D (s2_o (k.mul_left 4) (fun _=>s2_w _ _ _) (q · y))
    (fun _=>by simp[s2_7 (X y) (X t),K]) (by simpa[s2_7 (X y) (X t),K] using j m)⟩
 · obtain⟨J,l⟩:=p (2*(1+T)^z) D;obtain⟨C,j⟩:=f D
   refine⟨max J C,fun N H t v=>?_⟩
   have:A N*(1+|t|)^z<q/2:=by
    nlinarith[i N,l N ((le_max_left ..).trans H),
     s2_R (by positivity) (show 1+|t|≤1+T by linarith[abs_le.mpr v]) hz.le]
   have e (m):fourierCoeff (fun r=>u N t r-W t r) m=_ :=
    (s2_7 (Z (N:=N) (c t)) (X t) m).trans (by rw[P,K])
   exact⟨fun x=>((R N t).1 x).trans_lt (by linarith),(x (v:=fun x=>u N t x-W t x)
    (fun x m=>by dsimp;rw[show u N t _=_ from (s2_T (N:=N) (c t)).1 x m,Y t x m])
    ((s2_T (c t)).2.sub (O t)) (R N t)).2.trans_lt (by linarith),o D (s2_K k (M:=N) r).2
    (fun n=>by
     by_cases m:n∈s2_M N
     exacts[by simp[e,s2_t,m,s2_k.mp m],by simp[e,s2_t,m,mt s2_k.mpr m,G t n]])
    (by simpa[e,s2_z] using j N ((le_max_right ..).trans H))⟩
 · refine(f D).imp fun J i N H C y t=>?_
   let F n:ℂ:=(-s2_f b n*sin (s2_f b n*t):ℝ)*U w n+(cos (s2_f b n*t):ℝ)*V w n
   have v (m):fourierCoeff (fun x=>deriv (u N · x) t-deriv (u C · x) t) m =
       (if m∈s2_e N then F m else 0)-if m∈s2_e C then F m else 0:=by
    have j (T x):deriv (u T · x) t=∑ n∈s2_e T,(F n*s2_m n x).re :=
     ((fun_sum (u:=s2_e T) fun n _=>((((hasDerivAt_id' t).const_mul _).cos.mul_const
      (U w n*s2_m n x).re).add ((sd n t).mul_const (V w n*s2_m n x).re)).congr_of_eventuallyEq
      (.of_forall fun r=>show(c r n*s2_m n x).re=_ by
       simp only[c,s2_c,add_mul,mul_assoc,add_re,re_ofReal_mul];rfl)).deriv).trans
      (sum_congr rfl fun _ _=>by simp only[F,add_mul,mul_assoc,add_re,re_ofReal_mul];ring)
    have q (T):=s2_G (s2_e T) (fun _=>s2_8) F fun i _=>by
     simp only[F,s2_n',(h0 w i).1,(h0 w i).2,map_add,map_mul,conj_ofReal]
    simp_rw[j];rw[s2_7 (Z _) (Z _),q,q]
   refine o D (s2_K k r).2 (fun n=>?_) (by simpa[v,s2_z] using i J le_rfl)
   by_cases m:n∈s2_M J;· simp[v,s2_t,m,s2_9 H (s2_k.mp m),s2_9 y (s2_k.mp m)]
   rw[v,s2_t,if_neg m];have j:=s2_p n.1
   have q:=s2_Q (b:=b) (s2_0 n);have:=s2_n n.1 (2*(s-b));have:=s2_n n.1 (2*s)
   have i:=(s2_4 q.le (s2_V hb (s2_0 n)).2 2).trans_eq (s2_3 j.le b)
   grw [show ‖_-_‖≤‖F n.1‖ by split_ifs <;> simp,B];refine(M n).trans' ?_
   simp only[norm_mul,norm_real,norm_eq_abs,mul_pow,sq_abs,neg_mul,neg_sq]
   grw [s2_d (abs_sin_le_one _),s2_d (s2_2 _)]
   rw[mul_one,one_mul,mul_sub,rpow_sub j,div_eq_mul_inv,mul_left_comm,
    mul_assoc (s2_j n.1^_),←mul_assoc 2,mul_add]
   exact s2_l (add_le_add (by
     rw[← mul_assoc]
     exact mul_le_of_le_one_left (s2_e' _) ((inv_mul_le_one₀ (by positivity)).mpr i))
    ((inv_mul_eq_div _ _).trans_le
     (div_le_div_of_nonneg_left (s2_e' _) (sq_pos_of_pos q) i))) (by positivity)
private lemma s2_h0 {d : ℕ} {M} [s2_m0 M] {b a p s e z : ℝ} (B : 0 < b) (P : 1 ≤ p) (Q : p ≤ 2)
 (S : s < a - d / p) (E : 0 < e) (H : e < min 1 (a - d / p)) (Z : 0 < z) {t} (T : s2_f0 p t)
 {u : Measure M} {g h : M → s2_Z d → ℂ} (D : s2_d0 u t g h) : s2_X' d b s e z u
 (fun w n => g w n / (s2_j n ^ a : ℝ)) (fun w n => h w n / (s2_j n ^ (a - b) : ℝ)) := by
 obtain⟨y,v⟩:=lt_min_iff.mp H;set q:=(a-d/p-max s e)/2
 have:0<q:=by dsimp[q];linarith[max_lt S v]
 set K:=2*(2:ℝ)^b;set k:=a-d/p-q
 let A (c:Fin 4) (n:s2_P d):=2*(-1:ℝ)^c.1 *
  if c.1<2 then s2_j n.1^(-a) else s2_j n.1^(b-a)/s2_f b n.1
 exact s2_X (s:=s) (k:=k) B P Q E y.le (by dsimp[k,q];linarith[le_max_right s e])
  (by dsimp[k,q];linarith[le_max_left s e]) Z T D _ _
  (fun w n=>by simp[s2_g,(D.2.1 w n).1,(D.2.1 w n).2,conj_ofReal]) A
  (fun w c n=>by fin_cases c <;> dsimp[s2_a,A,s2_h,hermitianCoord] <;> simp only
   [show b-a = -(a-b) by ring,rpow_neg (s2_p n.1).le,div_eq_mul_inv] <;> norm_num <;> ring)
  fun c=>s2_o (((s1_lattice_rpow_summable (show(d:ℝ)<d+p*q by nlinarith)).subtype
   _).mul_left (K^p)) (fun _=>s2_b' (s2_n ..) (by positivity)) fun n=>by
   refine(s2_l (s2_R (s2_a' _) (show |A c n|≤K*s2_j n.1^(-a) by
    rw[abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,mul_one,s2_k' two_pos.le]
    split_ifs
    · rw[s2_k' (s2_n ..)]
      exact s2_r (by dsimp[K];linarith[one_le_rpow (one_le_two (α:=ℝ)) B.le]) (s2_n ..)
    · have:=s2_n n.1 (b-a);rw[abs_div,s2_k' this,s2_k' (s2_Q (s2_0 n)).le,div_eq_mul_inv]
      grw [(s2_V B (s2_0 n)).1];rw[mul_left_comm (s2_j _^_),s2_A];dsimp[K];ring_nf;rfl)
    (by linarith)) (s2_n ..)).trans_eq ?_
   rw[mul_rpow (by positivity) (s2_n ..),←rpow_mul (s2_p n.1).le,mul_left_comm,s2_A]
   congr 2;dsimp[k];field_simp;ring

/-- Fit. -/
theorem heavyTail_freeWave_holder_sobolev_convergence (d : ℕ) (hd : 1 ≤ d) (β α p s η δ : ℝ) (hβ : 0
 < β) (hα : (d : ℝ) / 2 < α) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (hs0 : 0 < s) (hs : s < α - (d : ℝ) / p)
 (hη0 : 0 < η) (hη : η < min 1 (α - (d : ℝ) / p)) (hδ : 0 < δ) (θ : MeasureTheory.Measure ℝ) (hθ :
 IsCenteredFiniteMoment p θ) (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (g h : Ω →
 (Fin d → ℤ) → ℂ) (hdata : IsHermitianIIDRandomData μ θ g h) : ∃ E : Set Ω, MeasurableSet E ∧ μ Eᶜ =
 0 ∧ ∀ ω ∈ E, ∃ uLin : ℝ → (Fin d → ℝ) → ℝ, Continuous (Function.uncurry uLin) ∧ (∀ t : ℝ,
 IsHolderPeriodic d η (uLin t) ∧ InPeriodicSobolev d s (uLin t)) ∧ IsContinuousInSobolevOn d s
 Set.univ uLin ∧ (∀ T : ℝ, 0 < T → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Set.Icc (-T)
 T, holderNorm d η (fun x => truncatedFractionalFreeWave (g ω) (h ω) α β N t x - uLin t x) < ε ∧
 sobolevNorm d s (fun x => truncatedFractionalFreeWave (g ω) (h ω) α β N t x - uLin t x) < ε) ∧ (∀ T
 : ℝ, 0 < T → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N N' : ℕ, N₀ ≤ N → N₀ ≤ N' → ∀ t ∈ Set.Icc (-T) T,
 sobolevNorm d (s - β) (fun x => deriv (fun r => truncatedFractionalFreeWave (g ω) (h ω) α β N r x)
 t - deriv (fun r => truncatedFractionalFreeWave (g ω) (h ω) α β N' r x) t) < ε) ∧ ∃ C : ℝ, 0 < C ∧
 ∀ t : ℝ, holderNorm d η (fun x => uLin t x - (g ω 0).re - t * (h ω 0).re) ≤ C * (1 + |t|) ^ δ := by
 have _:=hd;have _:=hα;have _:=hs0
 obtain⟨E,U,V,F⟩:=s2_h0 hβ hp1 hp2 hs hη0 hη hδ hθ hdata
 exact⟨E,U,V,fun w o=>(F w o).imp fun _ ⟨W,X,Y,B,z,Z⟩=>⟨W,fun t=>⟨X t,Y.1 t
  trivial⟩,Y,fun T _ _ q=>(B T q).imp fun _ f N R t S=>(f N R t S).2,fun _ _ _ q =>
  (z q).imp fun _ f N P R Q t _=>f N R P Q t,by simpa[japaneseBracket] using Z⟩⟩

/-- Sum. -/
theorem general_Hs_randomization_freeWave_convergence (d : ℕ) (hd : 1 ≤ d) (β s : ℝ) (hβ : 0 < β)
 (hs : 0 < s) (c₀ c₁ : (Fin d → ℤ) → ℂ) (hcsym : ∀ n : Fin d → ℤ, c₀ (-n) = starRingEnd ℂ (c₀ n) ∧
 c₁ (-n) = starRingEnd ℂ (c₁ n)) (hc₀ : Summable (fun n : Fin d → ℤ => japaneseBracket n ^ (2 * s) *
 ‖c₀ n‖ ^ 2)) (hc₁ : Summable (fun n : Fin d → ℤ => japaneseBracket n ^ (2 * (s - β)) * ‖c₁ n‖ ^ 2))
 (θ : MeasureTheory.Measure ℝ) (hθ : IsCenteredFiniteVariance θ) (Ω : Type) [MeasurableSpace Ω] (μ :
 MeasureTheory.Measure Ω) (g h : Ω → (Fin d → ℤ) → ℂ) (hdata : IsHermitianIIDRandomData μ θ g h) : ∃
 E : Set Ω, MeasurableSet E ∧ μ Eᶜ = 0 ∧ ∀ ω ∈ E, ∃ uLin : ℝ → (Fin d → ℝ) → ℝ, Continuous
 (Function.uncurry uLin) ∧ (∀ t : ℝ, IsPeriodic d (uLin t)) ∧ IsContinuousInSobolevOn d s Set.univ
 uLin ∧ ∀ T : ℝ, 0 < T → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Set.Icc (-T) T, (∀ x :
 Fin d → ℝ, |truncatedRandomizedFreeWave c₀ c₁ (g ω) (h ω) β N t x - uLin t x| < ε) ∧ sobolevNorm d
 s (fun x => truncatedRandomizedFreeWave c₀ c₁ (g ω) (h ω) β N t x - uLin t x) < ε := by
 have _:=hd;let a (c:Fin 4) (n:s2_P d):ℝ :=
  match c with | 0=>2*(c₀ n.1).re | 2=>2*(c₁ n.1).re/s2_f β n.1 | 1 | 3=>0
 let G (w:Ω) n:ℂ:=((g w n).re*(c₀ n).re:ℝ)
 let K (w:Ω) n:ℂ:=((h w n).re*(c₁ n).re:ℝ)
 obtain⟨E,U,V,F⟩:=s2_X (s:=s) (e:=min 1 (s/2)) (k:=s) hβ one_le_two le_rfl
  (lt_min one_pos (by positivity)) (min_le_left ..) ((min_le_right ..).trans_lt (by linarith))
  le_rfl one_pos ⟨hθ.1,hθ.2.1,hθ.2.2.1,hθ.2.2.2.congr (.of_forall fun _=>by simp[sq_abs])⟩
  hdata G K (fun w n=>by
   simp[G,K,(hcsym n).1,(hcsym n).2,(hdata.2.1 w n).1,(hdata.2.1 w n).2,conj_ofReal])
  a (fun w c n=>by fin_cases c <;> simp[G,K,s2_a,a,s2_h,hermitianCoord] <;> ring)
  fun c=>by
   simp_rw[rpow_two,sq_abs];fin_cases c <;> [skip;simp[a];skip;simp[a]]
   · exact s2_o ((hc₀.subtype _).mul_left 4) (fun _=>s2_w _ _ _) fun n=>by
      have:=s2_n n.1 (2*s);dsimp[a];rw[mul_pow,←sq_abs ((c₀ _).re)]
      grw [abs_re_le_norm];ring_nf;rfl
   · refine s2_o ((hc₁.subtype _).mul_left (4*2^(2*β))) (fun _=>s2_w _ _ _) fun n=>?_
     have:=s2_n n.1 (2*s);have:=s2_Q (b:=β) (s2_0 n);dsimp[a]
     rw[← sq_abs (_/_),abs_div,abs_mul,s2_k' two_pos.le,s2_k' this.le,div_eq_mul_inv]
     grw [abs_re_le_norm,(s2_V hβ (s2_0 n)).1];simp only[mul_pow,s2_3 two_pos.le,
      s2_3 (s2_p n.1).le,show 2*(s - β)=2*s+2*-β by ring,←s2_A];ring_nf;rfl
 refine⟨E,U,V,fun w o=>(F w o).imp fun _ ⟨W,X,Y,B,_⟩=>⟨W,fun t=>(X t).1,Y,
  fun T _ _ r=>(B T r).imp fun _ q N H t k=>?_⟩⟩
 rw[show truncatedRandomizedFreeWave c₀ c₁ (g w) (h w) β N t=fun x =>
     ∑ n∈s2_e N,(s2_c (G w) (K w) β t n*s2_m n x).re by
  ext x;unfold truncatedRandomizedFreeWave;change(∑ n∈s2_e N,_)=_;rw[s2_J,s2_J]
  refine congrArg₂ (·+·) (by simp[G,K,s2_c,s1_expMode,fractionalFreq])
   (sum_congr rfl fun n _=>by
   have e:=s1_expMode_neg n.1 x;dsimp only[s1_expMode] at e
   simp only[G,K,s2_c,s2_n',s2_m,s1_expMode,e,neg_eq_zero,(hcsym n.1).1,
    (hcsym n.1).2,(hdata.2.1 w n.1).1,(hdata.2.1 w n.1).2,mul_re,mul_im,add_re,add_im,
    ofReal_re,ofReal_im,conj_re,Complex.conj_im];ring)];exact⟨(q N H t k).1,(q N H t k).2.2⟩

/-- Law. -/
theorem criticalMoment_pareto_divergence (d : ℕ) (hd : 1 ≤ d) (α s : ℝ) (hα : (d : ℝ) / 2 < α) (hs0
 : 0 < s) (hs : s < α - (d : ℝ) / 2) (hαs : α - s < (d : ℝ)) (Ω : Type) [MeasurableSpace Ω] (μ :
 MeasureTheory.Measure Ω) (g h : Ω → (Fin d → ℤ) → ℂ) (hdata : IsHermitianIIDRandomData μ (paretoLaw
 (criticalMoment d α s)) g h) : 1 < criticalMoment d α s ∧ criticalMoment d α s < 2 ∧ (∀ q : ℝ, 1 ≤
 q → q < criticalMoment d α s → IsCenteredFiniteMoment q (paretoLaw (criticalMoment d α s))) ∧ ∃ E :
 Set Ω, MeasurableSet E ∧ μ Eᶜ = 0 ∧ ∀ ω ∈ E, ∀ M : ℝ, 0 < M → ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧ 1 ≤ N ∧ M
 < sobolevNorm d s (fun x => truncatedInitialDisp (g ω) α N x - truncatedInitialDisp (g ω) α (N - 1)
 x) ∧ M < sobolevNorm d s (truncatedInitialDisp (g ω) α N) := by
 classical
 have:=hdata.1;have _:=hα;have _:=hs0;set p:=criticalMoment d α s
 have a:0<α - s:=by linarith
 have Q:1<p:=(one_lt_div a).mpr hαs;have R:=paretoLaw_properties p Q
 refine⟨Q,(div_lt_iff₀ a).mpr (by linarith),fun q x=>(R.2.2.2.1 q x).mpr,?_⟩
 have O:¬ Summable fun n:s2_P d=>s2_j n.1^(-(d:ℝ)):=fun x =>
  s1_lattice_rpow_not_summable hd (s2_I (s2_n · (-d)) (fun _=>by simp[s2_g]) x
   fun _=>le_rfl).1
 have:Infinite (s2_P d):=not_finite_iff_infinite.mp fun _=>by
  cases nonempty_fintype (s2_P d);exact O (hasSum_fintype _).summable
 obtain⟨e⟩:=nonempty_equiv_of_countable (α:=ℕ) (β:=s2_P d)
 let f k:=s2_h g h (.inr (e k,0));have X (k):=hdata.2.2.2 (.inr (e k,0))
 have I:iIndepFun f μ:=hdata.2.2.1.precomp (g:=fun k=>.inr (e k,0)) fun _ _ q =>
  e.injective (Prod.mk.inj (Sum.inr.inj q)).1
 let S (K k:ℕ):={ y:ℝ | (K+1:ℝ)*s2_j (e k).1^(α - s)≤|y| }
 have B (K k):MeasurableSet (S K k):=measurableSet_le measurable_const measurable_norm
 have C (K k):MeasurableSet (f k ⁻¹' S K k):=(B K k).preimage (X k).1
 refine s2_E <| (ae_all_iff.mpr fun K:ℕ=>ae_iff.mpr <| (prob_compl_eq_zero_iff (by
  rw[limsup_eq_iInf_iSup_of_nat];exact .iInter fun _=>.iUnion fun _=>.iUnion fun _ =>
   C K _)).mpr <| measure_limsup_eq_one (C K) ((iIndepSet_iff_meas_biInter (C K)).mpr fun u =>
   (iIndepFun_iff_measure_inter_preimage_eq_mul.mp I) u (sets:=S K) fun k _=>B K k)
  (by_contra fun x=>O <| e.summable_iff.mp <| by
   set c:=(K+1:ℝ)^(-p);have D:0<c:=by positivity
   have T (k):μ (f k ⁻¹' S K k)=ofReal (c*s2_j (e k).1^(-(d:ℝ))):=by
    rw[← Measure.map_apply (X k).1 (B K k),(X k).2,R.2.1 _ (one_le_mul_of_one_le_of_one_le
     (by linarith[K.cast_nonneg (α:=ℝ)]) (one_le_rpow (s2_1 (e k).1) a.le)),
     mul_rpow (by positivity) (s2_n ..),←rpow_mul (s2_p (e k).1).le,mul_neg,
     show(α - s)*p=d from mul_div_cancel₀ _ a.ne']
   simp_rw[T] at x;exact(((ENNReal.summable_toReal x).congr fun i =>
    toReal_ofReal (s2_b' D.le (s2_n ..))).mul_left c⁻¹).congr
    fun _=>inv_mul_cancel_left₀ D.ne' _)).mono fun w Y M _ z=>?_
 obtain⟨k,V,W⟩:=((mem_limsup_iff_frequently_mem.mp (Y ⌊M⌋₊)).and_eventually
  (Nat.cofinite_eq_atTop ▸ ((s2_M (max z 1)).finite_toSet.preimage
   e.injective.injOn).compl_mem_cofinite)).exists
 set n:=(e k).1;set q:=sqrt (∑ j,(n j:ℝ)^2);let N:=⌈q⌉₊
 have J {P}:n∈s2_e P↔q≤P:=s2_q.trans ⟨fun u=>s2_s P.cast_nonneg (mod_cast u),fun u =>
  by exact_mod_cast (sq_sqrt (sum_nonneg fun _ _=>s2_e' _)).symm.trans_le
      (s2_4 (sqrt_nonneg _) u 2)⟩
 have o:n∈s2_e N:=J.mpr (Nat.le_ceil q)
 have L:max z 1<N:=not_le.mp fun h=>W (s2_k.mpr (s2_9 h o))
 have G:1≤N:=(le_max_right ..).trans L.le;let c m:ℂ:=g w m/(s2_j m^α:ℝ)
 have H (F:Finset (s2_Z d)) (t:∀ m∈F,-m∈F) (r:n∈F) :
     M<sobolevNorm d s (fun x=>∑ m∈F,(c m*s2_m m x).re):=by
  have l:(⌊M⌋₊+1:ℝ)≤s2_j n^s*‖c n‖:=by
   rw[norm_div,norm_real,norm_eq_abs,s2_k' (s2_n ..),mul_div_assoc',le_div_iff₀
    (rpow_pos_of_pos (s2_p n) α),←sub_add_cancel α s,←s2_A,←mul_assoc,mul_comm (s2_j n^s)]
   exact s2_r ((V:_≤|(g w n).re|).trans (abs_re_le_norm _)) (s2_n n s)
  refine(Nat.lt_floor_add_one M).trans_le (le_sqrt_of_sq_le ((s2_4 (by positivity) l 2).trans ?_))
  simp_rw[s2_G F t c fun m _=>by simp[c,(hdata.2.1 w m).1,s2_g,conj_ofReal],mul_pow,
   s2_3 (s2_p n).le]
  let v m:=s2_j m^(2*s)*‖if m∈F then c m else 0‖^2
  simpa[v,r] using (summable_of_ne_finset_zero (f:=v) (s:=F) fun m Z =>
   by simp[v,Z]).le_tsum n fun m _=>s2_w _ _ m
 refine⟨N,(le_max_left ..).trans L.le,G,?_,H (s2_e N) (fun _=>s2_8) o⟩
 let F:=s2_e (d:=d) N \ s2_e (N-1)
 rw[show(fun x=>s2_D (g w) α N x-s2_D (g w) α (N-1) x)=fun x =>
  ∑ m∈F,(c m*s2_m m x).re from funext fun _=>(sum_sdiff_eq_sub (s2_9 (N.sub_le 1))).symm]
 exact H F (fun m Z=>let⟨a,b⟩:=mem_sdiff.mp Z;mem_sdiff.mpr ⟨s2_8 a,fun u =>
  b (neg_neg m ▸ s2_8 u)⟩) (mem_sdiff.mpr ⟨o,mt J.mp
   (by rw[Nat.cast_sub G,Nat.cast_one];linarith[Nat.ceil_lt_add_one (sqrt_nonneg _:_≤q)])⟩)

/-- Gap. -/
theorem noncentered_L3_blowup_three_dim (θ : MeasureTheory.Measure ℝ) (hprob :
 MeasureTheory.IsProbabilityMeasure θ) (hsq : MeasureTheory.Integrable (fun x : ℝ => x ^ 2) θ)
 (hmean : (∫ x : ℝ, x ∂θ) ≠ 0) (α : ℝ) (hα1 : 3 / 2 < α) (hα2 : α < 2) (Ω : Type) [MeasurableSpace
 Ω] (μ : MeasureTheory.Measure Ω) (g h : Ω → (Fin 3 → ℤ) → ℂ) (hdata : IsHermitianIIDRandomData μ θ
 g h) : ∃ E : Set Ω, MeasurableSet E ∧ μ Eᶜ = 0 ∧ ∀ ω ∈ E, ∀ M : ℝ, 0 < M → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤
 N → M < (∫ x in UnitCube 3, |truncatedInitialDisp (g ω) α N x| ^ 3) ^ ((1 : ℝ) / 3) := by
 classical
 have:=hprob;set m:=∫ x,x ∂θ;have I:=abs_pos.mpr hmean;set e:=(α - 3/2)/3
 have i:0<e:=by dsimp[e];linarith
 have u:=measurable_id.sub_const m;have d:=u.aemeasurable (μ:=θ)
 have l:=((memLp_two_iff_integrable_sq aestronglyMeasurable_id).mpr hsq).integrable one_le_two
 let C (n:s2_Z 3):ℂ:=if n=0 then 1 else ⟨1,if InPositiveHalfLattice n then 1 else -1⟩
 have f (n):C (-n)=starRingEnd ℂ (C n):=by
  rcases s1_halfLattice_trichotomy n with ⟨rfl,_⟩ | ⟨_,_,_⟩ | ⟨_,_,_⟩ <;>
   simp[*,C,neg_eq_zero,Complex.ext_iff]
 let B w n:=g w n-m*C n;let V w n:=h w n-m*C n
 have y (k):hermitianCoord B V k=fun w=>s2_h g h k w-m:=by
  rcases k with (_ | _) | ⟨_,c⟩ <;> [skip;skip;fin_cases c] <;> ext <;>
   simp[s2_h,hermitianCoord,B,V,C,s2_0,Subtype.prop]
 have R:=hdata.2.2
 have q:e<α - 3/2:=by dsimp[e];linarith
 obtain⟨E,b,k,a⟩:=s2_h0 (b:=1) (a:=α) (s:=e) one_pos one_le_two le_rfl q i
  (lt_min (by dsimp[e];linarith) q) one_pos
  ⟨(Measure.isProbabilityMeasure_map_iff d).2 ‹_›,
   (integrable_map_measure aestronglyMeasurable_id d).mpr
   (l.sub (s2_c' m)),by
    rw[integral_map d (f:=fun x=>x) aestronglyMeasurable_id]
    simpa[m] using integral_sub l (s2_c' m),
   (integrable_map_measure (measurable_norm.pow_const _).aestronglyMeasurable d).mpr <|
    ((hsq.sub (l.const_mul (2*m))).add (s2_c' (m^2))).congr (.of_forall fun _=>by
     dsimp;rw[rpow_two,sq_abs];ring)⟩
  (g:=B) (h:=V) ⟨hdata.1,fun w n=>by
   simp[B,V,(hdata.2.1 w n).1,(hdata.2.1 w n).2,f n,conj_ofReal],
   (R.1.comp _ fun _=>u).congr fun s=>.of_forall (congrFun (y s).symm),fun s=>by
    rw[y s];exact⟨(R.2 s).1.sub_const _,(Measure.map_map u (R.2 s).1).symm ▸ (R.2 s).2 ▸
     rfl⟩⟩
 refine⟨E,b,k,fun w s M x=>?_⟩
 obtain⟨L,_,j,_,p,_⟩:=a w s;obtain⟨J,o⟩:=p 0 one_pos
 set c:=|m|/(16*9^α);have D:0<c:=by positivity
 obtain⟨K,z⟩:=s2_v.mp <| ((tendsto_rpow_atTop (by linarith:0<2 - α)).comp
  (Nat.mono_cast.tendsto_atTop_atTop exists_nat_ge)).eventually
  (eventually_gt_atTop (max (2*(holderNorm 3 e (L 0)+1)/c) (192*M/c)))
 refine⟨max K (max J 1),fun N G=>?_⟩
 have Z:_<(N:ℝ)^(2 - α):=z N ((le_max_left ..).trans G)
 have F:=(le_max_right ..).trans G
 have A:1≤N:=(le_max_right ..).trans F;have P:(0:ℝ)<N:=Nat.cast_pos.mpr A
 set r:=((N:ℝ)*96)⁻¹;let Q:Set (Fin 3→ℝ):=.pi .univ fun _=>.Ico 0 r
 have Y:Q⊆UnitCube 3:=fun x q j _ =>
  ⟨(q j trivial).1,(q j trivial).2.trans_le (inv_le_one_of_one_le₀
   (by linarith[Nat.one_le_cast (α:=ℝ).mpr A]))⟩
 have s (x) (q:x∈Q):c/2*(N:ℝ)^(3 - α)≤|s2_D (g w) α N x|:=by
  set z:=(2*(9*(N:ℝ))^α)⁻¹
  have W {n} (k:n∈s2_e N):z≤(C n/(s2_j n^α:ℝ)*s2_m n x).re:=by
   have s:∑ j,(n j:ℝ)^2≤N^2:=mod_cast s2_q.mp k
   set v:=s2_u n x;have a:|v|≤4⁻¹:=by
    have f:=(abs_sum_le_sum_abs _ univ).trans (sum_le_sum fun j _ =>
     show |(n j:ℝ)*x j|≤96⁻¹ by
      obtain⟨g,h⟩:=q j trivial;rw[abs_mul,s2_k' g]
      exact(mul_le_mul ((s2_U _ j).trans (s2_s P.le s)) h.le g P.le).trans_eq
       (by dsimp[r];field_simp))
    simp only[sum_const,card_fin,nsmul_eq_mul] at f
    dsimp[v,s2_u];rw[abs_mul,s2_k' (by positivity)]
    nlinarith[pi_le_four,s2_a' (∑ j,(n j:ℝ)*x j)]
   have T:2⁻¹≤(C n*s2_m n x).re:=by
    have:=abs_le.mp ((abs_cos_sub_cos_le v 0).trans (by simpa using a));rw[cos_zero] at this
    have:=abs_le.mp (abs_sin_le_abs.trans a)
    rw[mul_re,s2_y,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im];dsimp[C]
    split_ifs <;> simp only[one_re,one_im] <;> linarith
   dsimp only[z];rw[div_mul_eq_mul_div,Complex.div_ofReal_re,mul_inv,div_eq_mul_inv]
   exact mul_le_mul T (inv_anti₀ (by have:=s2_p n;positivity) (s2_R (s2_p n).le (s2_s
    (by positivity) (by
     nlinarith[s2_l s (s2_e' (2*π)),s2_r s2_q' (s2_e' N),show(1:ℝ)≤N from mod_cast A]))
    (by linarith))) (by positivity) (by linarith)
  set H:=N/2
  have S:(16*(9:ℝ)^α)⁻¹*(N:ℝ)^(3 - α)≤s2_D C α N x :=
   (by dsimp[z];rw[mul_rpow (by norm_num) P.le,rpow_sub P,rpow_ofNat]
       field_simp;ring:_=((N:ℝ)/2)^3*z).trans_le
    ((s2_r ((s2_4 (by positivity) (show(N:ℝ)/2≤(H+1:ℕ) by
     rw[div_le_iff₀ two_pos];exact_mod_cast (by omega:N≤(H+1)*2)) 3).trans
     (show _≤((s2_e N).card:ℝ) from mod_cast (by
      simpa[Int.card_Icc] using card_le_card (s:=Fintype.piFinset fun _:Fin 3 =>
       Icc (0:ℤ) H) fun n k=>s2_q.mpr <| (sum_le_sum fun j _=>show n j^2≤(H:ℤ)^2 by
        nlinarith[mem_Icc.mp (Fintype.mem_piFinset.mp k j)]).trans (by
         simp only[sum_const,card_fin,nsmul_eq_mul];push_cast
         nlinarith[show 2*(H:ℤ)≤N by omega,show(0:ℤ)≤H by omega]) :
       (H+1)^3≤(s2_e N).card))) (by positivity)).trans
     (by rw[← nsmul_eq_mul,←sum_const];exact sum_le_sum fun _=>W))
  set u:=s2_D (B w) α N x
  have v:|u-L 0 x|<1:=by
   simpa[u,truncatedInitialDisp,s2_c,s1_expMode] using
    (o N ((le_max_left ..).trans F) 0 (by norm_num)).1 x
  have X:=abs_sub (s2_D (g w) α N x) u
  rw[show s2_D (g w) α N x-u=m*s2_D C α N x by
   simp only[u,truncatedInitialDisp,B,mul_sum,←sum_sub_distrib,←sub_re,←sub_mul,
    ← sub_div,sub_sub_cancel,mul_div_assoc,mul_assoc,re_ofReal_mul],abs_mul,
   s2_k' ((by positivity:(0:ℝ)≤_).trans S)] at X
  linarith[X,(s2_l S I.le).trans_eq' (by dsimp[c];ring:_=c*N^(3 - α)),
   (div_lt_iff₀' D).mp ((le_max_left ..).trans_lt (Z.trans_le
    (s2_6 (Nat.one_le_cast.mpr A) (by linarith:2 - α≤3 - α)))),
   abs_sub_abs_le_abs_sub u (L 0 x),(s1_holderNorm_controls i (j 0)).2.1 x]
 have U:IntegrableOn (|s2_D (g w) α N ·|^3) (UnitCube 3) :=
  (((s2_T (N:=N) fun n=>g w n/(s2_j n^α:ℝ)).2.abs.pow 3).continuousOn
   |>.integrableOn_compact (isCompact_univ_pi fun _=>isCompact_Icc)).mono_set
   (Set.pi_mono fun _ _=>Set.Ico_subset_Icc_self)
 have V:volume Q=ofReal r^3:=by simp[Q,volume_pi_pi]
 rw[show M=(M^3)^(1/3:ℝ) by rw[← rpow_natCast,←rpow_mul x.le];norm_num]
 exact rpow_lt_rpow (by positivity) ((pow_lt_pow_left₀ (show M<c/192*N^(2 - α) by
  linarith[(div_lt_iff₀' D).mp ((le_max_right ..).trans_lt Z)]) x.le (by norm_num)).trans_le <|
  ((setIntegral_mono_on (integrableOn_const (by simp[V]))
   (U.mono_set Y) (.univ_pi fun _=>measurableSet_Ico) fun x q=>s2_4 (by positivity) (s x q)
   3).trans_eq' (by
   simp only[setIntegral_const,smul_eq_mul,Measure.real,V,ENNReal.toReal_pow,
    toReal_ofReal (by positivity:0≤r),←mul_pow,r];congr 1
   simp_rw[rpow_sub P,rpow_ofNat];field_simp;ring)).trans
  (setIntegral_mono_set U (.of_forall fun _=>by positivity) (.of_forall Y))) (by positivity)

end

section
open Arxiv260405938 renaming fractionalFreq->A1,fourierCoeff->A,sobolevNorm->C,japaneseBracket->F,
 s1_expMode->E,IsPeriodic->V,InPeriodicSobolev->Y,IsContinuousInSobolevOn->O,s1_fourierCoeff_sub->j,
 s1_fourierCoeff_add->A9,s1_fourierCoeff_smul->Ce,s1_fourierCoeff_norm_le->B5,
 s1_fourierCoeff_neg->Bj,s1_fourierCoeff_hermitian_finset->Bk,s1_fourierCoeff_hermitian_tsum->Cf,
 s1_fourierCoeff_eq_zero_of_cont->Bl,s1_fourierCoeff_partial_deriv->Bm,s1_fourier_inversion->Cg,
 s1_sobolev_sub->a,s1_sobolev_add->B6,s1_sobolev_mono->Ar,s1_periodic_parseval->Ak,
 s1_expMode_norm->Aa,s1_expMode_periodic->B7,s1_expMode_add_mode->Ch,s1_unitCube_measurableSet->As,
 s1_unitCube_volume->At,s1_lattice_rpow_summable->Bn,s1_japaneseBracket_one_le->Ci,
 periodic_sobolev_L6_all_dim->Cj,IsSmoothFractionalWaveGlobal->Ck,
 IsDistributionalFractionalWaveOn->Cl,IsZeroDataFractionalRemainderOn->Cm,IsSmoothCompactTest->Cn,
 IsSmoothCompactTest1DOn->Co,IsContinuousInSobolev->Cp
open MeasureTheory renaming integral_congr_ae->b,integral_const_mul->m,integral_add->n,
 integral_sub->Al,integral_mono->Bo,integral_mono_ae->Bp,integral_nonneg->Au,
 abs_integral_le_integral_abs->Cq,tendsto_integral_filter_of_dominated_convergence->Bq,
 setIntegral_eq_integral_of_forall_compl_eq_zero->Cr,ofReal_integral_norm_eq_lintegral_enorm->Cs,
 ae_of_all->J,ae_restrict_mem->Av,AEStronglyMeasurable->Am,IntegrableOn->Aw,MemLp->e,volume->Ab
open MeasureTheory.Measure renaming volume_eq_prod->B8,prod_restrict->Br
open Filter renaming mem_of_superset->Ac,Tendsto->B9
open Filter.Eventually renaming of_forall->i
open Set renaming uIcc_subset_Icc->Bs,Icc_subset_Icc->Bt,Icc_subset_Icc_left->Ct,univ->q
open Function renaming uncurry->R,comp_def->t,update->U,update_eq_self->Bu
open Real renaming norm_eq_abs->Q,pi->w,sqrt->A2,exp->Ba,smoothTransition->Bb,rpow_add->Ad,
 rpow_nonneg->Ax,rpow_natCast->Bc,rpow_mul->Ay,rpow_two->Az,rpow_zero->Bd,rpow_le_rpow->Bv,
 one_le_rpow->Bx,rpow_ofNat->Cu,le_sqrt_of_sq_le->B0,sq_sqrt->B1,sqrt_nonneg->By,norm_of_nonneg->Ae,
 dist_eq->Be,volume_Icc->Cv,pi_nonneg->Cx
open Finset renaming sum_congr->W,mul_sum->k,sum_mul->Bf,sum_le_sum->An,sum_coe_sort->Cy,
 sum_nonneg->Ao,sum_add_distrib->B2,single_le_sum->Bz,univ->l,mem_univ->Bg,abs_sum_le_sum_abs->Cz,
 sum_range_sub->D0,sum_attach->D1,le_sup->D2
open Complex renaming mul_re->y,mul_im->D3,norm_real->A3,abs_re_le_norm->Ap,real_smul->C0,
 normSq_eq_norm_sq->C1,normSq_apply->C2,reCLM->A4,imCLM->D4,ofRealCLM->C4,continuous_re->C5,
 continuous_ofReal->Bh,ofReal_mul->D5,I->D6,re_ofReal_mul->D7
open intervalIntegral renaming integral_hasDerivWithinAt_right->D8,integral_hasDerivAt_right->Di,
 integral_eq_sub_of_hasDerivAt->D9,integral_same->Da,integral_of_le->Dj,
 tendsto_integral_filter_of_dominated_convergence->Dk
open Convex renaming norm_image_sub_le_of_norm_hasDerivWithin_le->B3
open ContinuousLinearMap renaming proj->C6,ext->Dl,hasFDerivAt->Af,contDiff->A5,opNorm_le_bound->Dm,
 fst->Dn,snd->Do,mul->Dp
open Metric renaming cauchySeq_iff->Db,continuousWithinAt_iff->C7
open ENNReal renaming ofReal_div_of_pos->Dc,ofReal_le_ofReal->Dd
open Nat renaming cast_ofNat->De,le_add_left->C8,le_succ_of_le->C9,lt_floor_add_one->Df,
 add_assoc->Dg,abs_ofNat->Dh
open Pi renaming add_apply->A6,sub_apply->Ag,mul_apply->Ca,neg_apply->Bi,zero_apply->Cb
open And renaming intro->A0
open Summable renaming of_nonneg_of_le->A7,tsum_finsetSum->Dq,of_abs->Cc
open HasDerivAt renaming fun_sum->Cd,hasDerivWithinAt->Z,congr_deriv->Ah,deriv->M,mul_const->Ai
open Continuous renaming continuousOn->S,continuousAt->Aj,aestronglyMeasurable->Aq
open ContDiff renaming continuous->G
open MeasureTheory.MemLp renaming integrable_mul->A8,integrable_sq->B4
open MeasureTheory.Integrable renaming const_mul->z
open LE.le renaming trans_eq->N,trans_lt->X,trans->H
open Eq renaming trans_le->P,symm->D
open MeasureTheory Set Filter Function
private abbrev s3_K (d : ℕ) :=Fin d->ℝ
private abbrev s3_i (d : ℕ) :=Fin d->ℤ
private abbrev s3_o (d : ℕ) :=s3_K d->ℝ
private abbrev s3_f (d : ℕ) :=ℝ->s3_o d
private abbrev s3_ag (d : ℕ) :=s3_i d->ℂ
private abbrev s3_5 :=NormedAddCommGroup
private abbrev s3_9 :=NormedSpace
private abbrev s3_an :=TopologicalSpace
private abbrev s3_x {b a} [s3_an b] [s3_an a] :=@Continuous b a _ _
private abbrev s3_Q {b a} [s3_an b] [s3_an a] :=@ContinuousOn b a _ _
private abbrev s3_s {a} [s3_5 a] [s3_9 ℝ a] :=@HasDerivAt ℝ _ a _ _
private abbrev s3_0 {a} [s3_5 a] [s3_9 ℝ a] :=@HasDerivWithinAt ℝ _ a _ _
private lemma s3_y {a} [SeminormedAddCommGroup a] (x : a) :0<=‖x‖:=norm_nonneg x
private lemma s3_l {c b a : ℝ} :c<=b->0<=a->a*c<=a*b:=mul_le_mul_of_nonneg_left
private lemma s3_D {c b a : ℝ} :c<=b->0<=a->c*a<=b*a:=mul_le_mul_of_nonneg_right
private lemma s3_b (a : ℝ) :0<=a^2:=sq_nonneg a
private lemma s3_n {b c} {x a : b} (f : b → c) :x=a->f x=f a:=congrArg f
private lemma s3_m {b a : ℝ} :0<=b->0<=a->0<=b*a:=mul_nonneg
private lemma s3_R {a c : ℝ} :0<=a->a<=c->∀b:ℕ,a^b<=c^b:=pow_le_pow_left₀
private lemma s3_U (a : ℝ) :a<=|a|:=le_abs_self a
private lemma s3_z (a : ℝ) :0<=|a|:=abs_nonneg a
private lemma s3_1 {a : ℝ} :0<=a-> |a|=a:=abs_of_nonneg
private lemma s3_ah {b a : ℝ} :0<=b->a<=b+a:=le_add_of_nonneg_left
private lemma s3_ao {b a : ℝ} :0<=a->b<=b+a:=le_add_of_nonneg_right
private lemma s3_F {b} [LinearOrder b] (x a : b) :x<=max x a:=le_max_left x a
private lemma s3_G {b} [LinearOrder b] (x a : b) :a<=max x a:=le_max_right x a
private abbrev s3_S {d} :=UnitCube d
private abbrev s3_a (T : ℝ) :=Icc (-T) T
private noncomputable abbrev s3_k {d} :=Ab.restrict (s3_S (d:=d))
private noncomputable abbrev s3_d {d} (f : s3_o d) :=∫ x in s3_S,f x
private noncomputable abbrev s3_j {d} (a : ℝ) :=@A1 d (2*a)
private noncomputable abbrev s3_q :=starRingEnd ℂ
private abbrev s3_L {b a} [s3_5 b] [s3_9 ℝ b] [s3_5 a] [s3_9 ℝ a] (f : b → a) :=ContDiff ℝ (⊤:ℕ∞) f
private abbrev s3_h {d} (u : s3_f d) :=s3_L (R u)/\∀a,V _ (u a)
private abbrev s3_u {d a} [s3_5 a] (v : s3_K d → a) :=Aw v s3_S Ab
private abbrev s3_r {d} (T : ℝ) (f : s3_f d) :=Aw (R f) (s3_a T×ˢs3_S) Ab
private noncomputable def s3_H {d} (b : ℝ) (v : s3_o d) (x) :=∑' a,((s3_j b a:ℂ)*A v a*E a x).re
private noncomputable def s3_v {d} (b : ℝ) (u : s3_f d) (a : ℝ) (x : s3_K d) :=deriv (fun s=>deriv (
 u · x) s) a+s3_H b (u a) x
private def s3_6 {d} (b : ℝ) (u : s3_f d) :=s3_h u/\∀a x,s3_v b u a x+u a x^3=0
private def s3_V {d} (T : ℝ) (p : s3_f d) :=s3_h p/\∃b>0,b<T/\∀a x,b< |a| ->p a x=0
private def s3_2 {d} (b T : ℝ) (u : s3_f d) :=(∀a∈s3_a T,V _ (u a))/\s3_r T u/\s3_r T (fun a x=>u a
 x^3)/\∀p,s3_V T p->(∫ a,s3_d fun x=>u a x*s3_v b p a x+u a x^3*p a x)=0
private def s3_ai {d} (c T : ℝ) (b : s3_f d) :=O _ c (s3_a T) b/\(∀ᵐ x ∂s3_k,b 0 x=0)/\∃v,O _ 0 (
 s3_a T) v/\s3_r T v/\(∀ᵐ x ∂s3_k,v 0 x=0)/\∀p,s3_V T p->(∫ a,s3_d fun x=>b a x*deriv (p · x) a+v a
  x*p a x)=0
private noncomputable def s3_c {d} :ℕ->s3_f d->s3_f d
 | 0,u=>u | r+1,u=>fun a x=>deriv (s3_c r u · x) a
private noncomputable def s3_A {d} (a : Fin d) (v : s3_o d) (x : s3_K d) :=deriv (v∘U x a) (x a)
private lemma s3_aa {d} {u v : s3_f d} (e : s3_h u) (c : s3_h v) :s3_h (fun a x=>u a x-v a x):=⟨
 e.1.sub c.1,fun a x b=>congrArg₂ (· - ·) (e.2 a x b) (c.2 a x b)⟩
private lemma s3_B {d} (b : ℕ) {u : s3_f d} (c : s3_h u) :s3_h (fun a x=>u a x^b):=⟨c.1.pow b,fun a
 x e=>s3_n (· ^b) (c.2 a x e)⟩
private lemma s3_C (a : ℝ) :a∈s3_a (|a|+1):=abs_le.1 (lt_add_one _).le
private lemma s3_M (a : ℝ) :0< |a|+1/\s3_a (|a|+1)∈nhds a:=⟨by
 positivity,Icc_mem_nhds (by linarith[neg_le_abs a]) (by linarith[s3_U a])⟩
private lemma s3_N {d} (a : s3_i d) :0<F a:=one_pos.trans_le (Ci a)
private lemma s3_w {d} (r : ℝ) (a : s3_i d) :0<=F a^r:=Ax (s3_N a).le r
private lemma s3_aw {d} (a : s3_i d) :F a^2=(2*w)^2*(∑ b,(a b:ℝ)^2)+1:=B1 (by positivity)
private lemma s3_aE {d} (a : s3_i d) (s : ℝ) :(F a^s)^2=F a^(2*s):=by
 rw[<-Bc,<-Ay (s3_N a).le,mul_comm];norm_num
private lemma s3_W {d} (b : ℝ) (a : s3_i d) :0<=s3_j b a:=by
 dsimp only[s3_j,A1];split_ifs<;>positivity
private lemma s3_3 {d} {a : ℝ} (e : 0 ≤ a) (b : s3_i d) :s3_j a b<=F b^(2*a)/\F b^(2*a)<=2^a*(1+s3_j
 a b):=by
 rw[Ay (s3_N b).le,Az,s3_aw];by_cases g:b=0
 · simp[g,s3_j,A1,Bx one_le_two e]
 · set r:=(2*w)^2*∑ h,(b h:ℝ)^2;have f:0<=r:=by positivity
   rw[s3_j,A1,if_neg g,Ay (by positivity),Az,mul_pow,B1 (Ao fun _ _=>s3_b _)];refine⟨Bv f (
    lt_add_one _).le e,?_⟩;rcases le_total r 1 with i | c
   · exact(Bv (by positivity) (by linarith:r+1<=2) e).trans (by nlinarith[Ax f a,Ax zero_le_two a])
   · exact(N (Bv (by positivity) (by linarith:r+1<=2*r) e) (Real.mul_rpow zero_le_two f)).trans (by
     nlinarith[Ax zero_le_two a])
private lemma s3_O {d} (B : ℝ) :s3_u (d:=d) (fun _=>B)/\s3_d (d:=d) (fun _=>B)=B:=by
 have:=(At d).2;exact⟨integrable_const B,by simp⟩
private lemma s3_ax :∀{d} {v a:s3_o d} (B:ℝ),s3_u v->s3_u a->(∀x,v x<=B+a x)->s3_d v<=B+s3_d a:=fun
 B e b c=>(N (Bo e ((s3_O B).1.add b) c)) ((n (s3_O B).1 b).trans (s3_n (· +_) (s3_O B).2))
private lemma s3_E {d} (s : ℝ) (v : s3_o d) :0<=C _ s v:=By _
private lemma s3_Y {d} {s : ℝ} {v : s3_o d} :C _ s v^2=∑' a,F a^(2*s)*‖A v a‖^2:=B1 (tsum_nonneg
 fun _=>s3_m (s3_w _ _) (s3_b _))
private lemma s3_ap :∀{d} {s B:ℝ} {v:s3_o d},0<=B->C _ s v^2<=B^2->C _ s v<=B:=fun b a=>(N (B0 a)) (
 Real.sqrt_sq b)
private lemma s3_ay {d} {v : s3_o d} (a : e v 2 s3_k) :C _ 0 v^2=s3_d fun x=>v x^2:=by
 simpa[s3_Y]using(Ak a).tsum_eq
private lemma s3_t {d} {v : s3_o d} (a : e v 2 s3_k) :s3_u v:=by
 have:=(At d).2;exact a.integrable one_le_two
private lemma s3_az {d} {v : s3_o d} (b : e v 2 s3_k) :(s3_d fun x=>|v x|)<=C _ 0 v:=
 le_of_forall_pos_le_add fun f g=>by
  set a:=C _ 0 v+f;have:0<a:=add_pos_of_nonneg_of_pos (s3_E _ _) g
  have c:=s3_ax (a^2) ((z (s3_t b).abs) (2*a)) (B4 b) fun x=>by
   nlinarith[s3_b (|v x| - a),sq_abs (v x)]
  rw[s3_d,m,<-s3_ay b]at c;nlinarith[s3_E 0 v]
private lemma s3_aj {d} {s : ℝ} (c : 0 ≤ s) {v : s3_o d} (b : Y _ s v) :(s3_d fun x=>|v x|)<=C _ s
 v:=let a:=Ar c b;(H (s3_az a.1.2.1)) a.2
private lemma s3_aA {d} {u v : s3_o d} (c : u =ᵐ[s3_k] v) (a : s3_i d) :A u a=A v a:=b (c.mono fun _
 e=>by dsimp only;rw[e])
private lemma s3_ak :∀{d} {s:ℝ} {b:s3_o d},(Summable fun a=>F a^(2*s)*‖A b a‖^2)->∀(c:Finset (s3_i
 d)),(∑ a∈c,F a^(2*s)*‖A b a‖^2)<=C _ s b^2:=fun e c=>(N (e.sum_le_tsum c fun _ _=>s3_m (s3_w _ _) (
 s3_b _))) (D s3_Y)
private lemma s3_aF :∀{d} {s:ℝ} {e c b:s3_o d},Y _ s e->Y _ s c->Y _ s b->C _ s (fun x=>e x-b x)<=C
 _ s (fun x=>e x-c x)+C _ s (fun x=>c x-b x):=fun h f g=>by
 simpa only[sub_add_sub_cancel]using(B6 (a h f).1 (a f g).1).2
private lemma s3_aB :∀{d} {u v:s3_o d},e u 2 s3_k->e v 2 s3_k->(s3_d fun x=>u x*v x)=∑' f,(s3_q (A u
 f)*A v f).re:=fun c a=>((b (J _ fun _=>by dsimp only[A6,Ag];ring)).trans ((integral_div 4 _).trans
 (s3_n (· /4) (Al (B4 (c.add a)) (B4 (c.sub a)))))).trans
 (D ((((Ak (c.add a)).sub (Ak (c.sub a))).div_const 4).congr_fun fun f=>by
  erw[A9 (s3_t c) (s3_t a) f,j (s3_t c) (s3_t a) f];simp[<-C1,C2,y];ring).tsum_eq)
private lemma s3_aG :∀{d} {f g:s3_o d} {b B:ℝ},0<=b->e f 6 s3_k->e g 6 s3_k->((s3_d fun x=>f x^6)^(
 1/6:ℝ)<=b)->((s3_d fun x=>g x^6)^(1/6:ℝ)<=B)->s3_u (fun x=>f x^4*g x^2)/\(s3_d fun x=>f x^4*g
 x^2)<=b^4*B^2:=fun{d f g _ _} r h c q o=>by
 have k {u:s3_o d} {j} (a:ℕ) (p:ℝ) (kp:a*p=3) (n:(s3_d fun x=>u x^6)^(1/6:ℝ)<=j):(∫ x,(u x^(2*a))^p
  ∂s3_k)^(1/p)<=j^(2*a):=by
  simp_rw[show∀x,(u x^(2*a))^p=u x^6 from fun _=>by rw[pow_mul,<-Bc _ a,<-Ay (s3_b _),kp,Cu];ring]
  have m:=s3_R (by positivity) n (2*a);rwa[s3_d,<-Bc _ (2*a),<-Ay (Au fun _=>by positivity),show(
   1/6:ℝ)*(2*a:ℕ)=1/p from(eq_div_iff fun l=>by simp[l]at kp).2 (by push_cast;linarith)]at m
 exact⟨((h.integrable_norm_pow (by norm_num)).add (c.integrable_norm_pow (by norm_num))).mono' ((
  h.aestronglyMeasurable.pow 4).mul (c.aestronglyMeasurable.pow 2)) (J _ fun x=>by
   simp only[A6,Q,s3_1 (by positivity:0<=f x^4*g x^2),show∀i:ℝ,|i|^6=i^6 from Even.pow_abs ⟨3,rfl⟩]
   nlinarith[s3_m (s3_b (f x^2-g x^2)) (add_nonneg (s3_b (f x)) (s3_b (g x))),s3_m (s3_b (f x)) (
    s3_b (g x^2))]),
  (integral_mul_le_Lp_mul_Lq_of_nonneg (Real.holderConjugate_iff.2 ⟨by norm_num,by norm_num⟩) (J _
   fun _=>by positivity) (J _ fun _=>s3_b _) (by
    rw[show(3/2:ℝ)=6/4 by norm_num,Dc (by norm_num)];simpa[Cu,Even.pow_abs ⟨2,rfl⟩]using
    h.norm_rpow_div 4) (by
     rw[show(3:ℝ)=6/2 by norm_num,Dc zero_lt_two];simpa[sq_abs]using c.norm_rpow_div 2)).trans (
   mul_le_mul (k 2 (3/2) (by norm_num) q) (k 1 3 (by norm_num) o) (by positivity) (pow_nonneg r 4))⟩
private lemma s3_aH {d : ℕ} (hd : 1 ≤ d) {b c : ℝ} (hb : (d : ℝ) / 3 ≤ b) (s : 0 ≤ c) :∃k>0,(∀{fa fb
 wa wb:s3_o d} {o:ℝ},0<=o->Am fa s3_k->Am fb s3_k->(∀x∈s3_S,|fa x|<=c/\ |fb x|<=c/\ |fa x-fb x|<=
  o)->Y _ b wa->Y _ b wb->C _ b wa<=c->C _ b wb<=c->(e (fun x=>(fa x+wa x)^3-(fb x+wb x)^3) 2 s3_k/\
   C _ 0 (fun x=>(fa x+wa x)^3-(fb x+wb x)^3)<=k*(o+C _ b fun x=>wa x-wb x)))/\
  ∀{f g:s3_o d},Am f s3_k->(∀x,|f x|<=c)->Y _ b g->C _ b g<=c->s3_u (fun x=>(f x+g x)^3)/\(s3_d
   fun x=>|(f x+g x)^3|)<=2*k*c:=by
 obtain⟨K,G,r⟩:=Cj d hd b hb;have:=(At d).2;set k:=A2 (1+144*(1+K^4)*c^4*(1+K^2));have O:0<k:=(by
  positivity);have U {fa fb wa wb:s3_o d} {o} (ho:0<=o) (a1:Am fa s3_k) (a2:Am fb s3_k) (hf:∀x∈s3_S,
  |fa x|<=c/\ |fb x|<=c/\ |fa x-fb x|<=o) (s1:Y _ b wa) (s2:Y _ b wb) (n1:C _ b wa<=c) (n2:C _ b
  wb<=c):=by
  have Q:e (fun _:s3_K d=>(1:ℝ)) 6 s3_k:=memLp_const 1;have V:(s3_d (d:=d) fun _=>(1:ℝ)^6)^(1/6:ℝ)<=
   1:=(by simp[(s3_O 1).2]);let i x:=wa x-wb x;have T:=r i (a s1 s2).1;
   let j (u:s3_o d) x:=u x^4*(o^2+i x^2);have B {u y} (pA:0<=y) (mu:e u 6 s3_k) (hu:(s3_d fun x=>u
   x^6)^(1/6:ℝ)<=y):s3_u (j u)/\s3_d (j u)<=y^4*(o^2+(K*C _ b i)^2):=by
   have l:=s3_aG pA mu Q hu V;have t:=s3_aG pA mu T.1 hu T.2;simp only[one_pow,mul_one]at l;dsimp
    only[j];simp_rw[mul_add,mul_comm _ (o^2)]
   exact⟨((z l.1) _).add t.1,by
    rw[s3_d,n ((z l.1) _) t.1,m];dsimp only[s3_d]at l t;nlinarith[l.2,t.2,s3_b o]⟩
  have D:=B zero_le_one Q V;have S:=(z D.1) (2*c^4);have R:=s3_m G.le s;have v:=B R (r _ s1).1 ((r _
   s1).2.trans (s3_l n1 G.le));have q:=B R (r _ s2).1 ((r _ s2).2.trans (s3_l n2 G.le));have F:=
   S.add v.1;have M:=(Av (μ:=Ab) (As d)).mono fun x hx=>show((fa x+wa x)^3-(fb x+wb x)^3)^2<=72*((2*
   c^4*j (fun _=>1) x+j wa x)+j wb x) by
    have w:=hf x hx;set p:=fa x+wa x;set h:=fb x+wb x;have J {f} (g:ℝ) (I: |f|<=c):(f+g)^4<=8*(c^4+
     g^4):=by
     have:(f+g)^2<=2*(f^2+g^2):=(by linarith[s3_b (f-g)]);nlinarith[s3_b (f^2-g^2),s3_b (f+g),(show
      |f|^4=f^4 from Even.pow_abs ⟨2,rfl⟩ f)▸s3_R (s3_z f) I 4]
    dsimp only[j];rw[one_pow,one_mul,show(p^3-h^3)^2=(p-h)^2*(p^2+p*h+h^2)^2 by ring]
    exact N (mul_le_mul (by
     dsimp only[p,h,i];nlinarith[sq_abs (fa x-fb x),s3_R (s3_z _) w.2.2 2,s3_b (fa x-fb x-(wa x-wb
      x))]:_<=2*(o^2+i x^2)) (by
      nlinarith[s3_b (p-h),s3_b (p+h),s3_b (p^2-h^2),J (wa x) w.1,J (wb x) w.2.1]:_<=36*(2*c^4+wa
       x^4+wb x^4)) (s3_b _) (by positivity)) (by ring)
  have W:=((a1.add s1.2.1.aestronglyMeasurable).pow 3).sub
   ((a2.add s2.2.1.aestronglyMeasurable).pow 3);have E:=(
   memLp_two_iff_integrable_sq W).2 (((z (F.add q.1)) 72).mono' (W.pow 2) (M.mono fun _=>P (Ae (s3_b
   _))));refine A0 E (s3_ap (s3_m O.le (add_nonneg ho (s3_E b i))) (P (s3_ay E) ((Bp (B4 E) ((z (
   F.add q.1)) 72) M).trans ?_)))
  have nz:=s3_m ho (s3_E b i)
  have Z:=s3_l (by
   nlinarith[s3_b (K*o-C _ b i),s3_m (s3_b K) nz]:o^2+(K*C _ b i)^2<=(1+K^2)*(o+C _ b i)^2) (by
    positivity:0<=(1+K^4)*c^4)
  rw[m,mul_pow,B1 (by positivity)];erw[n F q.1,n S v.1,m];dsimp only[s3_d,i]at*;simp only[one_pow,
   one_mul,mul_pow]at D v q;nlinarith[s3_l D.2 (pow_nonneg s 4),v.2,q.2,Z,s3_b (o+C _ b fun x=>wa
   x-wb x)]
 exact⟨k,O,U,fun{_ g} af I X bw=>by
  have h:=U (fb:=0) (wb:=0) s af aestronglyMeasurable_const (fun x _=>by simp[I x,s]) X ⟨fun _ _=>
   rfl,.zero,by simp[A]⟩ bw (by simpa[C,A]using s);simp only[zero_pow (by norm_num:3≠0),Cb,
   zero_add,sub_zero]at h;exact⟨s3_t h.1,(H (s3_az h.1)) (h.2.trans (by nlinarith[s3_E b g]))⟩⟩
private lemma s3_aq {b} [s3_5 b] [s3_9 ℝ b] {f d : ℝ → b} (c : ∀ a, s3_s f (d a) a) :s3_x f:=
 Differentiable.continuous fun a=>(c a).differentiableAt
private lemma s3_aI {d} [s3_5 d] [s3_9 ℝ d] {T K c : ℝ} (t : 0 ≤ K) (q : 0 ≤ c) {f p : ℝ → d} (u
 : f 0 = 0) (i : ∀ r ∈ s3_a T, s3_0 f (p r) (s3_a T) r ∧ ‖p r‖ ≤ K * ‖f r‖ + c) {e : ℝ} (h
 : e ∈ s3_a T) :‖f e‖<=gronwallBound 0 K c T:=by
 have o {g g':ℝ->d} (g0:g 0=0) (k:∀r∈Icc 0 T,s3_0 g (g' r) (Icc 0 T) r/\‖g' r‖<=K*‖g r‖+c) {s} (
  hs:s∈Icc 0 T):‖g s‖<=gronwallBound 0 K c T:=(norm_zero (E:=d)▸g0▸
  norm_le_gronwallBound_of_norm_deriv_right_le (fun r a=>(k r a).1.continuousWithinAt) (fun r a=>((k
   r ⟨a.1,a.2.le⟩).1.mono (Ct a.1)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE a.2)) le_rfl (fun r a=>(k
   r ⟨a.1,a.2.le⟩).2) _ hs).trans (gronwallBound_mono le_rfl q t (by linarith[hs.2]))
 have l:=Ct (b:=T) (by linarith[h.1,h.2]: -T<=0);exact(le_total 0 e).elim (fun n=>o u (fun r a=>⟨(i
  r (l a)).1.mono l,(i r (l a)).2⟩) ⟨n,h.2⟩) fun n=>by
   simpa using o (g:=fun r=>f (-r)) (by simpa) (fun r a=>
   have m: -r∈s3_a T:=⟨neg_le_neg a.2,by linarith[a.1,a.2]⟩;⟨(i (-r) m).1.scomp r (Z (hasDerivAt_neg
    r)) fun _ j=>⟨neg_le_neg j.2,by linarith[j.1,j.2]⟩,by simpa using(i _ m).2⟩) (s:= -e) ⟨by
     linarith,by linarith[h.1]⟩
private lemma s3_aP {d I} {c : Filter I} [c.NeBot] [c.IsCountablyGenerated] {f : s3_i d → I → ℝ}
 {g B : s3_i d → ℝ} (l : Summable B) (k : ∀ a, B9 (f a) c (nhds (g a))) (h
 : ∀ᶠ e in c, ∀ a, |f a e| ≤ B a) :B9 (fun e=>∑' a,f a e) c (nhds (∑' a,g a)):=
 have j {b:s3_i d->ℝ} (m:∀a,|b a|<=B a):(∫ a,b a ∂.count)=∑' a,b a:=(integral_countable (
  integrable_count_iff.2 (A7 (fun _=>s3_y _) (fun a=>P (Q _) (m a)) l))).trans (by simp);j (fun a=>
  le_of_tendsto (k a).abs (h.mono fun _ b=>b a))▸(Bq B (i fun _=> .of_discrete) (h.mono fun _ b=>J _
   fun a=>P (Q _) (b a)) (integrable_count_iff.2 l.norm) (J _ k)).congr' (h.mono fun _=>j)
private lemma s3_aJ :∀{d} {b:ℝ} {f c:s3_i d->ℝ->ℝ} {B:s3_i d->ℝ},Summable B->(∀s,Summable (f · s))->
 (∀s a,s3_s (f a) (c a s) s)->(∀s∈s3_a (|b|+1),∀a,|c a s|<=B a)->s3_s (fun s=>∑' a,f a s) (∑' a,c a
 b) b:=fun{_ b _ _ _} k g h l=>hasDerivAt_iff_tendsto_slope.2<| (s3_aP k (fun a=>
 hasDerivAt_iff_tendsto_slope.1 (h b a)) (Ac (sdiff_mem_nhdsWithin_compl (s3_M b).2 {b}) fun s e
 a=>by
  rw[slope_def_field,abs_div,div_le_iff₀ (abs_pos.2 (sub_ne_zero.2 e.2)),<-Q,<-Q];exact B3 (fun r
   _=>Z (h r a)) (fun r j=>P (Q _) (l r j a)) (convex_Icc _ _) (s3_C b) e.1)).congr'
 (i fun s=>by simp[slope_def_field,div_eq_mul_inv,<-(g s).tsum_sub (g b),<-tsum_mul_right])
private lemma s3_aQ {d e} [s3_5 e] [s3_9 ℝ e] {a : ℝ} (B : ℝ) {c f : ℝ → s3_K d → e} (b : ∀ s, s3_u
 (c s)) (h : ∀ s x, s3_s (c · x) (f s x) s) (j : ∀ s ∈ s3_a (|a| + 1), ∀ x, ‖f s x‖ ≤ B) :s3_s (fun
 s=>∫ x in s3_S,c s x) (∫ x in s3_S,f a x) a:=hasDerivAt_iff_tendsto_slope.2<| (Bq (fun _=>B) (i
 fun s=>((b s).1.sub (b a).1).const_smul _) (Ac (sdiff_mem_nhdsWithin_compl (s3_M a).2 {a}) fun s
 g=>J _ fun x=>by
  rw[Pi.smul_apply,Ag,norm_smul,norm_inv,Q,inv_mul_le_iff₀ (abs_pos.2 (sub_ne_zero.2 g.2)),
   mul_comm,<-Q];exact B3 (fun r _=>Z (h r x)) (j · · x) (convex_Icc _ _) (s3_C a) g.1)
 (s3_O B).1 (J _ fun x=>hasDerivAt_iff_tendsto_slope.1 (h a x))).congr'
 (i fun s=>(integral_smul _ _).trans (s3_n _ (Al (b s) (b a))))
private lemma s3_ar {d} (a : s3_i d) :s3_L (E a):=(contDiff_const.mul (.sum fun b _=>
 contDiff_const.mul ((A5 C4).comp (contDiff_apply ℝ ℝ b)))).cexp
private lemma s3_4 {d} (T : ℝ) {u : s3_f d} (j : s3_Q (R u) (s3_a T ×ˢ q)) (i : ∀ c ∈ s3_a T, V _
 (u c)) :∃e≥0,∀c∈s3_a T,∀x,|u c x|<=e:=by
 obtain⟨e,k⟩:=(isCompact_Icc.prod (isCompact_univ_pi fun _:Fin d=>isCompact_Icc (a:=0) (b:=
  1))).exists_bound_of_continuousOn (j.mono fun _ h=>⟨h.1,trivial⟩)
 exact⟨max e 0,s3_G _ _,fun c f x=>(show u c x=u c (Int.fract∘x) by
  simpa[t,Int.fract_add_floor]using i c f (Int.fract∘x) fun g=>⌊x g⌋)▸(P (D (Q (u c _)))) ((k (c,_)
   ⟨f,fun _ _=>⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩⟩).trans (s3_F _ _))⟩
private lemma s3_P {d} {v : s3_o d} (c : V _ v) (a : s3_x v) :e v 2 s3_k:=by
 have:=(At d).2;obtain⟨b,_,f⟩:=s1_periodic_continuous_bounded c a;exact .of_bound (Aq a) b (J _ f)
private lemma s3_aK {d} (T : ℝ) {u : s3_f d} (c : s3_Q (R u) (s3_a T ×ˢ q)) (g : ∀ e ∈ s3_a T, V _
 (u e)) :s3_r T u:=by
 have b:=(measurableSet_Icc:MeasurableSet (s3_a T)).prod (As d);have:IsFiniteMeasure (Ab.restrict (
  s3_a T×ˢs3_S (d:=d))):=⟨by simp[B8,Measure.prod_prod,(At d).1]⟩;obtain⟨f,_,h⟩:=s3_4 T c g;exact(
  integrable_const f).mono' ((c.mono fun _ a=>⟨a.1,trivial⟩).aestronglyMeasurable b) ((Av b).mono
  fun p a=>P (Q _) (h p.1 a.1 p.2))
private lemma s3_ab {d} (T) {u : s3_f d} (a : s3_h u) :s3_r T u:=s3_aK T (S (G a.1)) fun b _=>a.2 b
private lemma s3_I {d} {u : s3_f d} (b : s3_L (R u)) (a) :s3_L (u a):=b.comp (contDiff_const.prodMk
 contDiff_id)
private lemma s3_p {d} {u : s3_f d} (b : s3_h u) (a) :s3_u (u a):=s3_t (s3_P (b.2 a) (G (s3_I b.1
 a)))
private lemma s3_aL {d} (x : s3_K d) (a : Fin d) (r : ℝ) :s3_s (U x a) (Pi.single a 1) r:=
 hasDerivAt_pi.2 fun b=>if c:b=a then by
  subst c;simpa using hasDerivAt_id' r else by simpa[c]using hasDerivAt_const r (x b)
private lemma s3_Z {d} (a : Fin d) {u : s3_f d} (g : s3_h u) :s3_h (fun b=>s3_A a (u b)):=by
 have e b x:s3_s (u b∘U x a) (fderiv ℝ (R u) (b,x) (0,Pi.single a 1)) (x a):=by
  have h:=(g.1.differentiable (by simp) (b,U x a (x a))).hasFDerivAt.comp_hasDerivAt (x a) ((
   hasDerivAt_const (x a) b).prodMk (s3_aL x a (x a)));rwa[Bu]at h
 refine⟨(funext fun p=>(M (e p.1 p.2)):(R fun b=>s3_A a (u b))=_)▸(g.1.fderiv_right (by
  simp)).clm_apply contDiff_const,fun b x f=> ?_⟩
 have k:=((e b fun c=>x c+f c).comp (x a) ((hasDerivAt_id' _).add_const (f
  a:ℝ))).congr_of_eventuallyEq (i fun r=>((s3_n (u b) (funext fun c=>by
   by_cases j:c=a<;>simp[j])).trans (g.2 b (U x a r) f)).symm)
 simpa only[s3_A,(M (e b _)),mul_one]using k.unique (e b x)
private lemma s3_e {d} (r : ℕ) {u : s3_f d} (f : s3_h u) :s3_h (s3_c r u)/\∀a x,s3_s (s3_c r u · x)
 (s3_c (r+1) u a x) a:=by
 have c {b:s3_f d} (hw:s3_h b):s3_h (s3_c 1 b)/\∀a x,s3_s (b · x) (s3_c 1 b a x) a:=
  have e:=fun a x=>(hw.1.differentiable (by simp) (a,x)).hasFDerivAt.comp_hasDerivAt a ((
   hasDerivAt_id a).prodMk (hasDerivAt_const a x));⟨⟨(funext fun p=>(M (e p.1 p.2)):R (s3_c 1 b)=_)▸
   (hw.1.fderiv_right (by simp)).clm_apply contDiff_const,fun a x h=>by
    dsimp only[s3_c];simp_rw[hw.2 _ x h]⟩,fun a x=>Ah (e a x) (D (M (e a x)))⟩
 induction r with | zero=>exact⟨f,(c f).2⟩ | succ _ g=>exact⟨(c g.1).1,(c (c g.1).1).2⟩
private lemma s3_al {d} (v : s3_o d) (a : s3_i d) :A v a=∫ x in s3_S,(v x:ℂ)*E (-a) x:=
 setIntegral_congr_fun (As d) fun _ _=>by simp[E,k]
private lemma s3_as {d} {v : s3_o d} (b : s3_u v) (a : s3_i d) :s3_u (fun x=>(v x:ℂ)*E a x):=
 b.norm.mono' ((Bh.comp_aestronglyMeasurable b.1).mul (Aq (G (s3_ar a)))) (J _ fun _=>by simp[Aa])
private lemma s3_aR {d} {u : s3_f d} (f : s3_h u) (e : ℝ) (c : s3_i d) :A (fun x=>∑ a,s3_A a (s3_A a
 (u e)) x) c= -(((2*w)^2*∑ a,(c a:ℝ)^2:ℝ):ℂ)*A (u e) c:=by
 have g:=fun a=>s3_Z a f;refine((s3_al _ c).trans ((b (J _ fun _=>by simp[Bf])).trans ((
  integral_finsetSum l fun a _=>s3_as (s3_p (s3_Z a (g a)) e) _).trans (W rfl fun a _=>(D (s3_al _
   c)).trans ((Bm ((g a).2 e) ((s3_I (g a).1 e).of_le (by simp)) a c).trans (show _= -((2*(w:ℂ))^2*(
    c a:ℂ)^2)*A (u e) c by
     erw[Bm (f.2 e) ((s3_I f.1 e).of_le (by simp)) a c];linear_combination (4*(w:ℂ)^2*(c a:ℂ)^2*A (u
      e) c)*Complex.I_mul_I)))))).trans
  (by push_cast;simp only[k,Bf,<-Finset.sum_neg_distrib])
private lemma s3_at {d} (r T : ℝ) {u : s3_f d} (o : s3_h u) :∃B:s3_i d->ℝ,Summable B/\(∀b,0<=B b)/\
 ∀a∈s3_a T,∀b,F b^r*‖A (u a) b‖<=B b:=by
 obtain⟨g,s⟩:=exists_nat_gt ((r+d+1)/2);obtain⟨f,e,i⟩:∃f,s3_h f/\∀a b,A (f a) b=((F b^2:ℝ):ℂ)^g*A (u
  a) b:=by
  clear s;induction g with
  | zero=>exact⟨u,o,fun _ _=>by simp⟩
  | succ _ p=>
   obtain⟨f,e,i⟩:=p;have l:=fun c=>s3_Z c (s3_Z c e);
    have m:s3_h fun a x=>∑ c,s3_A c (s3_A c (f a)) x:=⟨.sum fun c _=>(l c).1,fun a x n=>W rfl fun c
    _=>(l c).2 a x n⟩;exact⟨_,s3_aa e m,fun a b=>(j (s3_p e a) (s3_p m a) b).trans (by
     rw[s3_aR e a,i,s3_aw];push_cast;ring)⟩
 obtain⟨h,t,v⟩:=s3_4 T (S (G e.1)) fun a _=>e.2 a;refine⟨_,(show r-2*g= -(2*g-r) by ring)▸(Bn (by
  linarith)).mul_left h,fun _=>s3_m t (s3_w _ _),fun a q b=> ?_⟩
 have k:=H (B5 (f a) b) (N (Bo (s3_p e a).abs (s3_O h).1 (v a q)) (s3_O h).2);rw[i,norm_mul,
  norm_pow,A3,Ae (s3_b _),<-pow_mul,<-Bc]at k;push_cast at k;simpa only[mul_right_comm _ _ (F b^(
  r-2*g)),<-Ad (s3_N b),add_sub_cancel]using s3_D k (s3_w (r-2*g) b)
private lemma s3_aS {d} {B : s3_i d → ℝ} (c : Summable B) (g : ∀ a, 0 ≤ B a) {s : ℝ} {f : s3_ag d}
 (j : ∀ a, F a ^ s * ‖f a‖ ≤ B a) :Summable (fun a=>F a^(2*s)*‖f a‖^2)/\(∑' a,F a^(2*s)*‖f a‖^2)<=(
  ∑' a,B a)^2:=by
 let b:=∑' i,B i;have h a:F a^(2*s)*‖f a‖^2<=b*B a:=(by
  simpa only[<-s3_aE,<-mul_pow]using s3_R (s3_m (s3_w _ _) (s3_y _)) (j a) 2:_<=B a^2).trans (sq (B
   a)▸s3_D (c.le_tsum a fun _ _=>g _) (g a));have e:=A7 (fun _=>s3_m (s3_w _ _) (s3_b _)) h (
  c.mul_left b);exact⟨e,(N (e.tsum_le_tsum h (c.mul_left b))) (by rw[tsum_mul_left,sq])⟩
private lemma s3_g {d} {u : s3_f d} (b : s3_h u) (a s : ℝ) :Y _ s (u a):=
 let⟨_,c,e,f⟩:=s3_at s (|a|+1) b;⟨b.2 a,s3_P (b.2 a) (G (s3_I b.1 a)),(s3_aS c e (f a (s3_C a))).1⟩
private lemma s3_X {d} {u : s3_f d} (a : s3_h u) (c : s3_i d) (b : ℝ) :s3_s (fun s=>A (u s) c) (A (
 s3_c 1 u b) c) b:=by
 obtain⟨f,_,g⟩:=s3_4 (|b|+1) (S (G (s3_e 1 a).1.1)) fun s _=>(s3_e 1 a).1.2 s;simp_rw[s3_al];exact
  s3_aQ f (fun s=>s3_as (s3_p a s) _) (fun s x=>Ai ((Af C4).comp_hasDerivAt s ((s3_e 0 a).2 s x)) _)
  fun s e x=>by simpa[Aa]using g s e x
private lemma s3_aT :∀{d} (c:s3_i d->ℝ->ℂ),(∀a,s3_x (c a))->(∀b,∃B,Summable B/\∀s∈s3_a (|b|+1),∀a,‖c
 a s‖<=B a)->s3_x (fun p:ℝ×s3_K d=>∑' a,(c a p.1*E a p.2).re):=fun _ j i=>
 continuous_iff_continuousAt.2 fun⟨b,_⟩=>let⟨B,h,g⟩:=i b
  (continuousOn_tsum (s:=s3_a (|b|+1)×ˢq) (fun a=>S (C5.comp (((j a).comp continuous_fst).mul ((G (
   s3_ar a)).comp continuous_snd)))) h fun a e f=>(P (Q _)) (H (Ap _) (by
    simpa[Aa]using g e.1 f.1 a))).continuousAt (prod_mem_nhds (s3_M b).2 univ_mem)
private lemma s3_7 {d} {c : ℝ} (m : 0 ≤ c) {u : s3_f d} (g : s3_h u) :s3_x (R fun a=>s3_H c (u a))/\
 ∀a,V _ (s3_H c (u a))/\s3_x (s3_H c (u a))/\s3_u (s3_H c (u a))/\∀b,A (s3_H c (u a)) b=(s3_j c
  b:ℂ)*A (u a) b:=by
 have k a:∃B,Summable B/\∀s∈s3_a (|a|+1),∀b,‖(s3_j c b:ℂ)*A (u s) b‖<=B b:=
  let⟨B,f,_,e⟩:=s3_at (2*c) (|a|+1) g;⟨B,f,fun s l b=>by
   simpa[A3,s3_1 (s3_W c b)]using(H (s3_D (s3_3 m b).1 (s3_y _))) (e s l b)⟩
 have i:=s3_aT _ (fun b=>continuous_const.mul (s3_aq (s3_X g b))) k;exact⟨i,fun a=>let⟨_,f,e⟩:=k a;
  let j:=i.comp (.prodMk_right a)
  have h:V _ _:=fun _ _=>tsum_congr fun _=>(by rw[B7]);⟨h,j,s3_t (s3_P h j),Cf _ (fun _=>by
   simp[Bj,s3_j,A1]) (A7 (fun _=>s3_y _) (e a (s3_C a)) f)⟩⟩
private lemma s3_am {u : s3_f 3} (g : s3_h u) (b : ℝ) (x : s3_K 3) :s3_v 1 u b x=waveBox u b x:=by
 have e:=(s3_7 zero_le_one g).2 b;have h:=fun a=>s3_Z a (s3_Z a g);
  let f:=fun c=>∑ a,s3_A a (s3_A a (u b)) c;have j:s3_x f:=continuous_finsetSum _ fun a _=>G (s3_I (
  h a).1 b);have i:V _ f:=fun c d=>W rfl fun a _=>(h a).2 b c d;have k:=Bl (fun c d=>congrArg₂ (· +
  ·) (e.1 c d) (i c d)) (e.2.1.add j) (fun n=>(A9 e.2.2.1 (s3_t (s3_P i j)) n).trans<| by
   rw[e.2.2.2,s3_aR g b,s3_j,A1];split_ifs with m<;>[simp[m];skip]
   rw[mul_one,Az,mul_pow,B1 (Ao fun _ _=>s3_b _)];push_cast;ring) x
 have o:=W (s₁:=l) rfl fun a _=>s3_n (deriv · (x a)) (funext fun s=>show s3_A a (u b) (U x a s)=
  deriv (fun r=>u b (U x a r)) s by simp[s3_A,t]);dsimp only[A6,Cb,s3_v,waveBox,s3_A,t,f]at k o ⊢;
  linarith
private lemma s3_aU {d} {c : ℝ} (k : 0 ≤ c) {u v : s3_f d} (f : s3_h u) (e : s3_h v) (a : ℝ) (x
 : s3_K d) :s3_v c (fun s g=>u s g-v s g) a x=s3_v c u a x-s3_v c v a x:=by
 have i {h} (hw:s3_h (d:=d) h):Summable fun b=>((s3_j c b:ℂ)*A (h a) b*E b x).re:=
  let⟨_,l,_,m⟩:=s3_at (2*c) (|a|+1) hw;Cc<| A7 (fun _=>s3_z _) (fun b=>(H (Ap _)) (by
    simpa[Aa,A3,s3_1 (s3_W c b)]using
    (H (s3_D (s3_3 k b).1 (s3_y _))) (m a (s3_C a) b))) l
 dsimp only[s3_v];rw[show s3_H c _ x=_ from(tsum_congr fun b=>by
  simp[j (s3_p f a) (s3_p e a),mul_sub,sub_mul]).trans ((i f).tsum_sub (i e))]
 erw[funext fun s=>M (((s3_e 0 f).2 s x).sub ((s3_e 0 e).2 s x)),(M (((s3_e 1 f).2 a x).sub ((s3_e 1
  e).2 a x)))];dsimp only[s3_c,s3_H];ring
private lemma s3_aM {d} (a : ℕ) {u : s3_f d} (b : s3_h u) (c : ℝ) :s3_s (fun s=>s3_d fun x=>u s x^a)
 ((a:ℝ)*s3_d fun x=>u c x^(a-1)*s3_c 1 u c x) c:=by
 obtain⟨f,g,i⟩:=s3_4 (|c|+1) (S (G b.1)) fun s _=>b.2 s;obtain⟨B,_,h⟩:=s3_4 (|c|+1) (S (G (s3_e 1
  b).1.1)) fun s _=>(s3_e 1 b).1.2 s;rw[s3_d,<-m];exact s3_aQ (a*(f^(a-1)*B)) (s3_p (s3_B a b)) (fun
  s x=>Ah (((s3_e 0 b).2 s x).pow a) (mul_assoc _ _ _)) fun s e x=>by
   simpa[abs_mul,s3_c]using s3_l (mul_le_mul
   (s3_R (s3_z _) (i s e x) (a-1)) (h s e x) (s3_z _) (pow_nonneg g _)) a.cast_nonneg
private lemma s3_aC {f : ℝ → ℂ} {c : ℂ} {e : Set ℝ} {a : ℝ} (d : s3_0 f c e a) :s3_0 (fun s=>‖f
 s‖^2) (2*(s3_q c*f a).re) e a:=
 have g (b:ℂ):b.re^2+b.im^2=‖b‖^2:=by rw[<-C1,C2];ring
 (((((Af A4).comp_hasDerivWithinAt a d).pow 2).add (((Af D4).comp_hasDerivWithinAt a d).pow
  2)).congr_deriv (by simp[y];ring)).congr (fun s _=>D (g (f s))) (D (g (f a)))
private lemma s3_aV {d} (s : ℝ) {u v : s3_o d} (b : s3_u u) (a : s3_u v) :C _ s (fun x=>u x-v x)=C _
 s (fun x=>v x-u x):=by simp only[C,j b a,j a b,norm_sub_rev]
private lemma s3_au {d} {s : ℝ} {l : Set ℝ} {h : s3_f d} (f : O _ s l h) :s3_Q (fun b=>C _ s (h b))
 l:=fun b n=>C7.2 fun q w=>
 let⟨o,p,k⟩:=f.2 b n q w;⟨o,p,fun r g i=>(Be _ _).trans_lt<| abs_lt.2<| by
  have m {u v} (t:Y d s u) (j:Y _ s v):C _ s u<=C _ s (fun x=>u x-v x)+C _ s v:=by
   simpa using(B6 (a t j).1 j).2
  have e:=f.1 r g;have c:=f.1 b n;exact⟨by
   linarith[m c e,k r g i,s3_aV s (s3_t c.2.1) (s3_t e.2.1)],by linarith[m e c,k r g i]⟩⟩
private lemma s3_ac {d} (s : ℝ) {u : s3_f d} (c : s3_h u) :O _ s q u:=⟨fun b _=>s3_g c b s,fun b _ l
 m=>by
 obtain⟨B,n,g,o⟩:=s3_at s (|b|+1) (s3_e 1 c).1;set h:=(∑' a,B a)+1;have f:0<h:=
  add_pos_of_nonneg_of_pos (tsum_nonneg g) one_pos;refine⟨min 1 (l/h),lt_min one_pos (div_pos m f),
  fun r _ i=> ?_⟩;obtain⟨_,_⟩:=abs_lt.1 (i.trans_le (min_le_left _ _))
 refine(X (s3_ap (s3_m f.le (s3_z _)) (P s3_Y ((N (s3_aS (n.mul_right |r-b|) (fun a=>s3_m (g a) (
  s3_z _)) fun a=>by
   erw[j (s3_p c r) (s3_p c b) a];exact N (s3_l (Q (r-b)▸B3 (C:=F a^(-s)*B a) (fun e _=>Z (s3_X c a
    e)) (fun e k=>by simpa[<-mul_assoc,<-Ad (s3_N a)]using s3_l (o e k a) (s3_w (-s) a)) (convex_Icc
     _ _) (s3_C b) ⟨by linarith[neg_le_abs b],by linarith[s3_U b]⟩) (s3_w s a)) (by
      rw[<-mul_assoc,<-mul_assoc,<-Ad (s3_N a),add_neg_cancel,Bd,one_mul])).2
  (by rw[tsum_mul_right,mul_pow])).trans (by nlinarith[(tsum_nonneg g:0<=∑' a,B a),s3_b (r-b)])))))
  ((lt_div_iff₀' f).1 (i.trans_le (min_le_right _ _)))⟩
private lemma s3_J {d} {s T : ℝ} {g : s3_f d} (b : O _ s q g) :O _ s (s3_a T) g:=⟨fun a _=>b.1 a
 trivial,fun a _ e p=>let⟨o,c,f⟩:=b.2 a trivial e p;⟨o,c,fun r _=>f r trivial⟩⟩
private lemma s3_aN {d} {e s T K o : ℝ} (w : 0 ≤ e) (hT : 0 ≤ T) (hK : 0 ≤ K) (ho : 0 ≤ o) {u v
 : s3_f d} {g : s3_i d → ℝ → ℂ} (I : O _ (s + e) (s3_a T) u) (G : O _ s (s3_a T) v) (hd
 : ∀ a, ∀ r ∈ s3_a T, s3_0 (fun q => A (u q) a) (A (v r) a) (s3_a T) r ∧ s3_0 (fun q => A (v q) a)
 (-((s3_j e a : ℂ) * A (u r) a) + g a r) (s3_a T) r) (hg : ∀ r ∈ s3_a T, ∀ i, (∑ a ∈ i, F a ^
 (2 * s) * ‖g a r‖ ^ 2) ≤ K * (C _ (s + e) (u r) ^ 2 + C _ s (v r) ^ 2) + o) {q : ℝ} (ht
 : q ∈ s3_a T) :C _ (s+e) (u q)^2+C _ s (v q)^2<=2^e*(2*(C _ (s+e) (u 0)^2+C _ s (v 0)^2)+o*T)*Ba (
  2^e*(K+2)*T):=by
 have z:(0:ℝ)∈s3_a T:=⟨by linarith,hT⟩;let n b:=C _ (s+e) (u b)^2+C _ s (v b)^2;
  let m b:=∫ x in(0:ℝ)..b,n x;set E:=2^e*(2*n 0+o*T);set B:=2^e*(K+2);have M:0<B:=(by positivity);
  have S:=((s3_au I).pow 2).add ((s3_au G).pow 2);have R (a:s3_i d):F a^(2*(s+e))=_:=(by
   rw[mul_add,Ad (s3_N a)]);have J {b} (j:b∈s3_a T) i:(∑ a∈i,(F a^(2*(s+e))*‖A (u b) a‖^2+F a^(2*s)*
  ‖A (v b) a‖^2))<=n b:=by rw[B2];exact add_le_add (s3_ak (I.1 _ j).2.2 i) (s3_ak (G.1 _ j).2.2 i)
 have gd b (c:b∈s3_a T):s3_0 m (n b) (s3_a T) b:=let _:Fact (b∈s3_a T):=⟨c⟩
  D8 (S.mono (Bs z c)).intervalIntegrable (S.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc
   b) (S b c)
 have eb {b} (hy:b∈s3_a T):‖n b‖<=B*‖m b‖+E:=by
  rw[Ae (add_nonneg (s3_b _) (s3_b _)),Q,s3_Y,s3_Y,<-(I.1 _ hy).2.2.tsum_add (G.1 _ hy).2.2];refine
   Real.tsum_le_of_sum_le (fun _=>add_nonneg (s3_m (s3_w _ _) (s3_b _)) (s3_m (s3_w _ _) (s3_b _)))
   fun i=> ?_
  let f a x:=F a^(2*s)*(‖A (v x) a‖^2+(1+s3_j e a)*‖A (u x) a‖^2);have Y (a:s3_i d) {r} (j:0<=r):=
   s3_D (Bx (Ci a) (s3_m zero_le_two w)) j
  have W:=(N (An fun a _=>show f a 0<=_ by
   simp only[f,R a,mul_assoc];nlinarith[s3_w (2*s) a,s3_b ‖A (v 0) a‖,Y a (s3_b ‖A (u 0) a‖),s3_D (
    s3_3 w a).1 (s3_b ‖A (u 0) a‖)]) (D (k _ _ _))).trans
   (s3_l (J z i) zero_le_two)
  let df a x:=F a^(2*s)*(2*(s3_q (-(↑(s3_j e a)*A (u x) a)+g a x)*A (v x) a).re+(1+s3_j e a)*(2*(
   s3_q (A (v x) a)*A (u x) a).re));have t x (c:x∈s3_a T):_/\_/\ |∑ a∈i,df a x|<=(K+2)*n x+o:=⟨
   HasDerivWithinAt.fun_sum fun a (_:a∈i)=>((s3_aC (hd a x c).2).add ((s3_aC (hd a x c).1).const_mul
   (1+s3_j e a))).const_mul (F a^(2*s)),((gd x c).const_mul (K+2)).add ((Z ((hasDerivAt_id
    x).const_mul o)).congr_deriv (mul_one o)),(H (Cz _ _)) ((N (An (g:=fun a=>2*(F a^(2*(s+e))*‖A (u
     x) a‖^2+F a^(2*s)*‖A (v x) a‖^2)+F a^(2*s)*‖g a x‖^2) fun a _=>by
     have V (l h:ℂ):2*|(s3_q l*h).re|<=‖l‖^2+‖h‖^2:=by
      nlinarith[(N (Ap (s3_q l*h))) (by simp:_=‖l‖*‖h‖),s3_b (‖l‖-‖h‖)]
     dsimp only[df];rw[abs_mul,s3_1 (s3_w (2*s) a),show 2*(s3_q (_+g a x)*A (v x) a).re+(1+s3_j e
      a)*(2*(s3_q (A (v x) a)*A (u x) a).re)=2*((s3_q (A (v x) a)*A (u x) a).re+(s3_q (g a x)*A (v
       x) a).re) by simp[s3_q,y,D3];ring,abs_mul,Dh,R a]
     nlinarith[abs_add_le (s3_q (A (v x) a)*A (u x) a).re (s3_q (g a x)*A (v x) a).re,V (A (v x) a)
      (A (u x) a),V (g a x) (A (v x) a),s3_w (2*s) a,Y a (s3_b ‖A (u x) a‖)])
     B2).trans (by rw[<-k];dsimp only[n]at J ⊢;linarith[J c i,hg x c i]))⟩
  have X {l h} {p U:ℝ->ℝ} (ac:l<=h) (sb:Icc l h⊆s3_a T) (j:∀x∈s3_a T,s3_0 p (U x) (s3_a T) x/\U x<=
   0):=antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) (fun r c=>((j r (sb c)).1.mono
   sb).continuousWithinAt) (fun r c=>(j r (sb (interior_subset c))).1.mono (interior_subset.trans
   sb)) (fun r c=>(j r (sb (interior_subset c))).2) ⟨le_rfl,ac⟩ ⟨ac,le_rfl⟩ ac;have g0:m 0=0:=Da;
   have gb:=s3_l (abs_le.2 hy) ho;have hF:(∑ a∈i,f a b)<=2*n 0+((K+2)*|m b|+o*T):=(le_total 0
   b).elim (fun h=>by
    have:=X (p:=fun r=>(∑ a∈i,f a r)-((K+2)*m r+o*r)) h (Bt z.1 hy.2) fun r c=>⟨(t r c).1.sub (t r
     c).2.1,by linarith[(abs_le.1 (t r c).2.2).2]⟩;nlinarith[W,s3_U (m b),s3_1 h,gb,g0])
   fun h=>by
    have:=X (p:=fun r=> -((∑ a∈i,f a r)+((K+2)*m r+o*r))) h (Bt hy.1 z.2) fun r c=>⟨((t r c).1.add (
     t r c).2.1).neg,by linarith[(abs_le.1 (t r c).2.2).1]⟩;nlinarith[W,neg_le_abs (m b),
     abs_of_nonpos h,gb,g0]
  exact N ((N (An fun a _=>show _<=2^e*f a b from by
   simp only[f,R a,mul_assoc];rw[<-mul_add,mul_left_comm (2^e)]
   exact s3_l (by
    nlinarith[Bx one_le_two w,s3_b ‖A (v b) a‖,s3_D (s3_3 w a).2 (s3_b ‖A (u b) a‖)]) (s3_w _ a))
   (D (k _ _ _))).trans (s3_l hF (Ax zero_le_two e))) (by dsimp only[E,B];ring)
 exact N (P (D (Ae (add_nonneg (s3_b _) (s3_b _)))) ((eb ht).trans (add_le_add_left (s3_l (s3_aI
  M.le (by positivity) Da (fun b c=>⟨gd b c,eb c⟩) ht) M.le) E))) (by
   rw[gronwallBound_of_K_ne_0 M.ne'];dsimp only;field_simp;ring)
private lemma s3_aW {d} {c : ℝ} (h : 0 ≤ c) {u : s3_f d} (g : s3_h u) (a : ℝ) :(∑' b,‖A (u a)
 b‖^2)<=1+(s3_d fun x=>u a x^4)/\C _ c (u a)^2<=2^c*(1+(s3_d fun x=>u a x^4)+∑' b,s3_j c b*‖A (u a)
  b‖^2):=by
 have e:=s3_g g a c;have f:=Ak e.2.1;have i:=P f.tsum_eq (s3_ax 1 (B4 e.2.1) (s3_p (s3_B 4 g) a)
  fun x=>by nlinarith[s3_b (u a x^2-1)]);have sq:=A7 (fun _=>s3_m (s3_W c _) (s3_b _)) (fun b=>s3_D
  (s3_3 h b).1 (s3_b _)) e.2.2;refine⟨i,(P s3_Y) ((e.2.2.tsum_le_tsum (fun b=> ?_) ((f.summable.add
  sq).mul_left (2^c))).trans ?_)⟩
 · simpa only[mul_add,add_mul,one_mul,mul_one,mul_assoc]using s3_D (s3_3 h b).2 (s3_b _)
 · rw[tsum_mul_left,f.summable.tsum_add sq];exact s3_l (by linarith) (by positivity)
private lemma s3_8 :∀{f:ℝ->ℝ} {b a:ℝ},b< |a| ->(∀s,b< |s| ->f s=0)->deriv f a=0:=fun{_ _ a} d c=>(
 EventuallyEq.deriv_eq (Ac ((isOpen_lt continuous_const continuous_abs).mem_nhds d) c)).trans (
 deriv_const a 0)
private lemma s3_ad {b T a : ℝ} (e : b < T) (d : a ∉ s3_a T) :b< |a|:=by
 rw[mem_Icc,not_and_or]at d;rcases d with f | c<;>linarith[neg_le_abs a,s3_U a]
private lemma s3_aX {d} {T O : ℝ} (hT : 0 < T) (Z : O < T) {p h j i : s3_f d} (X : s3_x (R p)) (pp
 : ∀ a, V _ (p a)) (U : s3_x (R h)) (qp : ∀ a, V _ (h a)) (W
 : ∀ a x, O < |a| → p a x = 0 ∧ h a x = 0) (A : s3_r T j) (y : s3_r T i) (cv
 : ∀ r > 0, ∃ l k, s3_r T l ∧ s3_r T k ∧
 (∫ a, s3_d fun x => l a x * p a x + k a x * h a x) = 0 ∧ ∀ a ∈ s3_a T,
 (s3_d fun x => |l a x - j a x|) ≤ r ∧ (s3_d fun x => |k a x - i a x|) ≤ r) :(∫ a,s3_d fun x=>j a x*
 p a x+i a x*h a x)=0:=by
 have F:=(measurableSet_Icc:MeasurableSet (s3_a T)).prod (As d);have G {f:s3_f d} (e:s3_r T f):Aw (
  fun a=>s3_d (f a)) (s3_a T)/\(∫ c in s3_a T×ˢs3_S,f c.1 c.2)=∫ a in s3_a T,s3_d (f a):=by
  dsimp only[s3_r,Aw,s3_d]at e ⊢;rw[B8,<-Br]at e ⊢;exact⟨e.integral_prod_left,integral_prod _ e⟩
 obtain⟨a0,_,b0⟩:=s3_4 T (u:=fun a x=>max |p a x| |h a x|) (S (X.abs.max U.abs)) fun a _ x M=>by
  dsimp only;rw[pp a x M,qp a x M]
 set o:=a0+1;have w (c:ℝ×(s3_K d)) (e:c.1∈s3_a T): |p c.1 c.2|<=o/\ |h c.1 c.2|<=o:=
  have s:=H (s3_U _) ((b0 c.1 e c.2).trans (lt_add_one _).le);⟨(s3_F _ _).trans s,(s3_G _ _).trans
   s⟩
 have bm {B f} (wc:s3_x (R B)) (bw:∀c:ℝ×_,c.1∈s3_a T-> |B c.1 c.2|<=o) (fi:s3_r T f):s3_r T fun a
  x=>f a x*B a x:=(fi.bdd_mul ((S wc).aestronglyMeasurable F) ((Av F).mono fun c e=>P (Q _) (bw c
  e.1))).congr (J _ fun _=>mul_comm _ _);have q {f g} (fi:s3_r T f) (gi:s3_r T g):s3_r T fun a x=>f
  a x*p a x+g a x*h a x:=(bm X (fun c e=>(w c e).1) fi).add (bm U (fun c e=>(w c e).2) gi)
 have eq {f g} (fi:s3_r T f) (gi:s3_r T g):=(D (Cr fun a e=>by
  simp[(W a _ (s3_ad Z e)).1,(W a _ (s3_ad Z e)).2])).trans (D (G (q fi gi)).2)
 refine eq_of_abs_sub_nonpos (le_of_forall_pos_le_add fun s hs=> ?_);set r:=s/(4*T*o)
 obtain⟨l,k,v,t,c,bd⟩:=cv r (by positivity);have K:s3_r T fun a x=>|l a x-j a x|:=(v.sub A).abs;have
  I:s3_r T fun a x=>|k a x-i a x|:=(t.sub y).abs;have Y {f} (fi:s3_r T f) (e:∀a∈s3_a T,s3_d (f a)<=
  r):=P (G fi).2 (N (setIntegral_mono_on (G fi).1 (integrableOn_const (C:=r) measure_Icc_lt_top.ne)
  measurableSet_Icc e) (by
   rw[setIntegral_const,smul_eq_mul,Measure.real_def,Cv,ENNReal.toReal_ofReal (by linarith)]));rw[
  sub_zero,zero_add,eq A y,<-sub_zero (∫ b in _,_),<-c,eq v t];erw[<-Al (q A y) (q v t)];refine(H
  Cq) ((N (Bp ((q A y).sub (q v t)).abs ((z (K.add I)) o) ((Av F).mono fun b e=> ?_)) ((m _ _).trans
  (s3_n _ (n K I)))).trans (N (s3_l (add_le_add (Y K fun a E=>(bd a E).1) (Y I fun a E=>(bd a E).2))
  (by positivity)) (by dsimp only[r];field_simp[show o≠0 by positivity];ring)))
 dsimp only[Ag,A6,R];rw[show j b.1 b.2*p b.1 b.2+i b.1 b.2*h b.1 b.2-_=(j b.1 b.2-l b.1 b.2)*p b.1
  b.2+(i b.1 b.2-k b.1 b.2)*h b.1 b.2 by ring];exact H (abs_add_le _ _) (by
   simp only[abs_mul,abs_sub_comm (j _ _),abs_sub_comm (i _ _)];nlinarith[s3_z (l b.1 b.2-j b.1
    b.2),s3_z (k b.1 b.2-i b.1 b.2),(w b e.1).1,(w b e.1).2])
private def s3_av {d} (T : ℝ) (a : s3_i d) (f e : ℝ → ℝ) (p b : s3_f d) :=(∀s∈s3_a T,s3_u (p s)/\
 s3_u (b s))/\s3_Q (fun s=>A (p s) a) (s3_a T)/\s3_Q (fun s=>A (b s) a) (s3_a T)/\∀c,(∫ s,s3_d
  fun x=>p s x*(f s*(c*E (-a) x).re)+b s x*(e s*(c*E (-a) x).re))=0
private lemma s3_aY {d} {T H : ℝ} (c : s3_i d) {m l k i : s3_f d} {g e : ℝ → ℝ} (r : H < T) (Q
 : s3_x g) (P : s3_x e) (t : ∀ s, H < |s| → g s = 0 ∧ e s = 0) (n : s3_av T c g e m k) (F
 : s3_av T c g e l i) :Integrable (fun s=>A (fun x=>m s x-l s x) c*g s+A (fun x=>k s x-i s x) c*e
 s)/\(∫ s,A (fun x=>m s x-l s x) c*g s+A (fun x=>k s x-i s x) c*e s)=0:=by
 let f (p h:s3_f d) s:=A (p s) c*(g s:ℂ)+A (h s) c*e s;have q p h {s} (a:s∉s3_a T):f p h s=0:=by
  dsimp only[f];rw[(t s (s3_ad r a)).1,(t s (s3_ad r a)).2,Complex.ofReal_zero,mul_zero,mul_zero,
   add_zero]
 have I {p h} (o:s3_av T c g e p h):Integrable (f p h)/\(∫ s,f p h s)=0:=by
  have K:=(integrableOn_iff_integrable_of_support_subset (μ:=Ab) fun s a=>by_contra fun O=>a (q p h
   O)).1 (((o.2.1.mul (S (Bh.comp Q))).add (o.2.2.1.mul (S (Bh.comp P)))).integrableOn_compact
    isCompact_Icc);have n v:(v*∫ s,f p h s).re=0:=by
   let w:ℂ→L[ℝ] ℝ:=A4.comp (Dp ℝ ℂ v);refine(D (w.integral_comp_comm K)).trans ((b (J _ fun s=>
    ?_)).trans (o.2.2.2 v))
   by_cases u:s∈s3_a T;swap;· simp[f,(t s (s3_ad r u)).1,(t s (s3_ad r u)).2]
   have N:=(o.1 s u).1.const_mul (g s);have M:=(o.1 s u).2.const_mul (e s);dsimp only[f];rw[mul_comm
    _ (g s:ℂ),mul_comm _ (e s:ℂ),<-Ce,<-Ce,<-A9 N M,s3_al];erw[<-w.integral_comp_comm (s3_as (N.add
    M) (-c))];exact b (J _ fun _=>by simp[w,y];ring)
  exact⟨K,Complex.ext (by simpa using n 1) (by simpa[y]using n (-D6))⟩
 have E:=I n;have C:=I F;let B s x:=m s x-l s x;let z s x:=k s x-i s x
 have G:f m k-f l i=ᵐ[Ab] f B z:=J _ fun s=>if a:s∈s3_a T then by
  dsimp only[f,B,z,Ag];rw[j (n.1 s a).1 (F.1 s a).1,j (n.1 s a).2 (F.1 s a).2,sub_mul,sub_mul,
   add_sub_add_comm]
  else by rw[Ag,q m k a,q l i a,q B z a,sub_zero]
 exact⟨(E.1.sub C.1).congr G,(D (b G)).trans ((Al E.1 C.1).trans (sub_eq_zero.2 (E.2.trans (D
  C.2))))⟩
private lemma s3_aZ {d} {T m : ℝ} (l : ℝ) (a : s3_i d) {f : ℝ → ℝ} (q : s3_L f) (C : 0 < m) (B
 : m < T) (F : ∀ s, m < |s| → f s = 0) (i : ℂ) :s3_V T (fun s x=>f s*(i*E (-a) x).re)/\∀s x,s3_v l (
  fun e r=>f e*(i*E (-a) r).re) s x=(deriv (deriv f) s+s3_j l a*f s)*(i*E (-a) x).re:=⟨⟨⟨(q.comp
 contDiff_fst).mul (((A5 A4).comp (contDiff_const.mul (s3_ar (-a)))).comp contDiff_snd),fun _ _ _=>
  by simp[B7]⟩,m,C,B,fun s _ g=>by simp[F s g]⟩,fun s x=>by
  have v:=contDiff_infty_iff_deriv.1 q;have G:=contDiff_infty_iff_deriv.1 v.2;let e:ℂ:=f s*i;let
   h:Finset _:={-a,a};let g c:=if a=0 then(e.re:ℂ)else if c= -a then e/2 else s3_q e/2;have o (
   b:a≠0): -a≠a:=fun w=>b (funext fun z=>by have:=congr_fun w z;simp only[Bi,Cb]at this ⊢;omega)
  have p r:(∑ j∈h,(g j*E j r).re)=(e*E (-a) r).re:=by
   by_cases b:a=0;· simp[h,g,b,E]
   rw[Finset.sum_pair (o b)];simp[g,b,Ne.symm (o b),s1_expMode_neg,y,Complex.div_ofNat_re,
    Complex.div_ofNat_im];ring
  have u c:=(s3_n (A · c) (D (funext p))).trans (Bk h (by simp[h,or_comm]) g (fun j b=>by
    by_cases n:a=0;· simp[g,n]
    rcases(by simpa[h]using b:j= -a\/j=a)with rfl | rfl<;>simp[g,n,Ne.symm (o n),map_div₀,
     map_ofNat]) c)
  have t:s3_H l (fun r=>(e*E (-a) r).re) x=s3_j l a*(e*E (-a) x).re:=by
   rw[s3_H,tsum_eq_sum (s:=h) fun c b=>by rw[u c,if_neg b];simp,<-p x,k]
   exact W rfl fun c b=>by
    rw[u c,if_pos b,mul_assoc,D7];rcases(by simpa[h]using b:c= -a\/c=a)with rfl | rfl<;>[simp[s3_j,
     A1];rfl]
  simp only[s3_v,funext fun r=>M (Ai (v.1 r).hasDerivAt (i*E (-a) x).re),(M (Ai (G.1 s).hasDerivAt
   _))];simp only[e,mul_assoc,D7]at t;rw[t];ring⟩
private lemma s3_ae {d} {s T : ℝ} {u : s3_f d} (m : 0 ≤ s) (c : O _ s (s3_a T) u) (e) :s3_Q (fun b=>
 A (u b) e) (s3_a T):=fun b g=>C7.2 fun k p=>
 let⟨o,h,l⟩:=c.2 b g k p;⟨o,h,fun s f i=>(dist_eq_norm _ _).trans_lt<| (D (j (s3_t (c.1 s f).2.1) (
  s3_t (c.1 b g).2.1) e))▸X (B5 _ e) (X (s3_aj m (a (c.1 s f) (c.1 b g)).1) (l s f i))⟩
private lemma s3_a8 {d} {j T K : ℝ} (B : 0 ≤ j) (z : 0 < T) {i v g : s3_f d} (n : O _ j (s3_a T) i)
 (w : O _ 0 (s3_a T) v) (U : ∀ a, s3_Q (fun s => A (g s) a) (s3_a T)) (M : ∀ b ∈ s3_a T, e
 (g b) 2 s3_k ∧ C _ 0 (g b) ≤ K * C _ j (i b)) (G : i 0 =ᵐ[s3_k] 0) (I : v 0 =ᵐ[s3_k] 0) (F : ∀ (a
 : s3_i d) (f : ℝ → ℝ) {c}, s3_L f → 0 < c → c < T → (∀ s, c < |s| → f s = 0) → (∫ s, A (i s) a *
 ((deriv f s : ℝ) : ℂ) + A (v s) a * f s) = 0 ∧ (∫ s, A (v s) a * ((deriv f s : ℝ) : ℂ) +
 (-((s3_j j a : ℂ) * A (i s) a) + -A (g s) a) * f s) = 0) {b} (y : b ∈ s3_a T) :∀ᵐ x ∂s3_k,i b x=0:=
 by
 have t {u} (Q:u=ᵐ[s3_k] (0:s3_o d)) a:A u a=0:=(s3_aA Q a).trans (by simp[A]);have N {p E:ℝ->ℂ} (
  p0:p 0=0) (pc:s3_Q p (s3_a T)) (qc:s3_Q E (s3_a T)) (R:∀f:ℝ->ℝ,s3_L f->∀{c},0<c->c<T->(∀s,c<
  |s| ->f s=0)->(∫ s,p s*((deriv f s:ℝ):ℂ)+E s*f s)=0) {r} (h:r∈s3_a T):=by
  have:Fact (r∈s3_a T):=⟨h⟩;exact(D8 (qc.mono (Bs ⟨by linarith,z.le⟩ h)).intervalIntegrable (
   qc.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r) (qc r h)).congr_of_mem (fun s q=>(
   s1_duBoisReymond_1d z pc qc (fun f o ⟨_,m,l,k⟩=>R f o m l k) s q).trans (by rw[p0,zero_add])) h
 have J:=s3_aN (s:=0) (K:=K^2) (g:=fun a r=> -A (g r) a) B z.le (s3_b K) le_rfl ((D (zero_add j))▸n)
  w (fun a r h=>⟨N (t G a) (s3_ae B n a) (s3_ae le_rfl w a) (fun f o _ m l k=>(F a f o m l k).1) h,N
   (t I a) (s3_ae le_rfl w a) ((continuousOn_const.mul (s3_ae B n a)).neg.add (U a).neg) (fun f o _
    m l k=>(F a f o m l k).2) h⟩) (fun r q S=>by
   simp only[norm_neg];exact H (s3_ak (by simpa using(Ak (M r q).1).summable) S) (H (s3_R (s3_E _ _)
    (M r q).2 2) (by rw[zero_add,add_zero,mul_pow,mul_add];exact s3_ao (s3_m (s3_b _) (s3_b _))))) y
 simp only[zero_add,s3_Y,t G,t I,norm_zero,zero_pow two_ne_zero,mul_zero,Bd,one_mul,tsum_zero,
  add_zero,zero_mul]at J;exact s1_fourierCoeff_eq_zero_ae (n.1 b y).2.1 fun a=>norm_eq_zero.1<|
  sq_eq_zero_iff.1<| le_antisymm (nonpos_of_mul_nonpos_right (((n.1 b y).2.2.le_tsum a fun _ _=>s3_m
  (s3_w _ _) (s3_b _)).trans ((s3_ao (tsum_nonneg fun P=>s3_b ‖A (v b) P‖)).trans J)) (
   Real.rpow_pos_of_pos (s3_N a) (2*j))) (s3_b _)
private abbrev s3_aD {d} (T : ℝ) (a : s3_f d) :=(∀s∈s3_a T,s3_u (a s)/\s3_u fun x=>a s x^3)/\∀b,s3_Q
 (fun s=>A (a s) b) (s3_a T)/\s3_Q (fun s=>A (fun x=>a s x^3) b) (s3_a T)
private lemma s3_a9 {d : ℕ} (hd : 1 ≤ d) {k T : ℝ} (hb : (d : ℝ) / 3 ≤ k) (hT : 0 < T) {i y w
 : s3_f d} (U : s3_x (R i)) (Lp : ∀ c ∈ s3_a T, V _ (i c)) (P : O _ k
 (s3_a T) fun c x => y c x - i c x) (N : O _ k (s3_a T) fun c x => w c x - i c x) :s3_aD T y/\s3_aD
 T w/\∃K,∀c∈s3_a T,e (fun x=>y c x^3-w c x^3) 2 s3_k/\C _ 0 (fun x=>y c x^3-w c x^3)<=K*C _ k (fun
  x=>y c x-w c x):=by
 have bp:0<=k:=le_trans (by positivity) hb;obtain⟨ML,M,bL⟩:=s3_4 T (S U) Lp;obtain⟨q,_,Y⟩:=
  isCompact_Icc.exists_isMaxOn ⟨0,by linarith,hT.le⟩ ((s3_au P).sup (s3_au N));have p0:0<=max (C _ k
  fun x=>y q x-i q x) (C _ k fun x=>w q x-i q x):=(s3_E k _).trans (s3_F _ _);set a1:=ML+max (C _ k
  fun x=>y q x-i q x) (C _ k fun x=>w q x-i q x);obtain⟨K,pK,W,a2⟩:=s3_aH hd hb (add_nonneg M p0);
  have cL c:=U.comp (.prodMk_right c);have G c f:=s3_t (s3_P (Lp c f) (cL c));have F c:Am (i c)
  s3_k:=Aq (cL c);have m c (h:c∈s3_a T):=A0 (fun x=>(bL c h x).trans (s3_ao p0)) (A0 (((s3_F _
  _).trans (Y h)).trans (s3_ah M)) (((s3_G _ _).trans (Y h)).trans (s3_ah M)));have Z r (
  hr:0<r):∃o>0,∀{s c},s∈s3_a T->c∈s3_a T-> |s-c| <o->∀x∈s3_S,|i s x-i c x| <r:=
  let⟨o,po,h⟩:=Metric.uniformContinuousOn_iff.1 ((isCompact_Icc.prod (isCompact_univ_pi fun _:Fin
   d=>isCompact_Icc (a:=0) (b:=1))).uniformContinuousOn_of_continuous (S U)) r hr;⟨o,po,fun B z t x
   f=>Be (i _ x) _▸h (_,x) ⟨B,fun l _=>⟨(f l trivial).1,(f l trivial).2.le⟩⟩ (_,x) ⟨z,fun l _=>⟨(f l
   trivial).1,(f l trivial).2.le⟩⟩ (by simpa[Prod.dist_eq,Be]using t)⟩
 have fc {u:s3_f d} (l:∀c∈s3_a T,s3_u (u c)) (h:∀c∈s3_a T,∀v>0,∃o>0,∀s∈s3_a T,|s-c| <o->(s3_d
  fun x=>|u s x-u c x|)<v) n:s3_Q (fun c=>A (u c) n) (s3_a T):=fun c f=>C7.2 fun v p=>
  let⟨o,I,a0⟩:=h c f v p;⟨o,I,fun s t J=>(dist_eq_norm _ _).trans_lt<| (D (j (l s t) (l c f) n))▸X (
   B5 _ n) (a0 s t J)⟩;have a3:=fc G fun c f v p=>let⟨o,I,h⟩:=Z _ (half_pos p);⟨o,I,fun s t J=>(X (
  Bp ((G s t).sub (G c f)).abs (s3_O _).1 ((Av (As d)).mono fun x l=>(h t f J x l).le))) (by
   simp[(s3_O _).2,half_lt_self p])⟩;have ui {E:s3_f d} (wc:O _ k (s3_a T) fun s x=>E s x-i s x) (
  bu:∀s∈s3_a T,C _ k (fun x=>E s x-i s x)<=a1):s3_aD T E:=
  have hi s (f:s∈s3_a T):s3_u (E s)/\s3_u fun x=>E s x^3:=⟨(show _=E s from funext fun _=>
   add_sub_cancel _ _)▸(G s f).add (s3_t (wc.1 s f).2.1),by
    simpa using(a2 (F s) (m s f).1 (wc.1 s f) (bu s f)).1⟩
  ⟨hi,fun n=>⟨((a3 n).add (s3_ae bp wc n)).congr fun s f=>by
   simpa using A9 (G s f) (s3_t (wc.1 s f).2.1) n,fc (fun s f=>(hi s f).2) (fun c z v g=>by
    set r:=v/(2*K+1);have p:0<r:=(by positivity);obtain⟨o1,p1,u1⟩:=Z r p;obtain⟨o2,p2,u2⟩:=wc.2 c z
     r p;refine⟨min o1 o2,lt_min p1 p2,fun s B h=> ?_⟩
    have Q:=W p.le (F s) (F c) (fun x f=>⟨(m s B).1 x,(m c z).1 x,(u1 B z (h.trans_le (min_le_left _
     _)) x f).le⟩) (wc.1 s B) (wc.1 c z) (bu s B) (bu c z);simp only[add_sub_cancel]at Q;exact X (H
     (s3_az Q.1) Q.2) (X (s3_l (add_le_add le_rfl (u2 s B (h.trans_le (min_le_right _ _))).le)
     pK.le) (by linarith[mul_div_cancel₀ v (show 2*K+1≠0 by positivity)]))) n⟩⟩
 exact⟨ui P fun s f=>(m s f).2.1,ui N fun s f=>(m s f).2.2,K,fun c h=>by
  simpa only[add_sub_cancel,sub_sub_sub_cancel_right,zero_add]using W le_rfl (F c) (F c) (fun x _=>⟨
   (m c h).1 x,(m c h).1 x,by simp⟩) (P.1 c h) (N.1 c h) (m c h).2.1 (m c h).2.2⟩
private lemma s3_a0 {d} {s T : ℝ} {p e : s3_f d} (h : O _ s (s3_a T) p) (g : O _ s (s3_a T) e) :O _
 s (s3_a T) (fun b x=>p b x-e b x):=⟨fun b c=>(a (h.1 b c) (g.1 b c)).1,fun b c k j=>by
 obtain⟨o,m,t⟩:=h.2 b c _ (half_pos j);obtain⟨n,l,q⟩:=g.2 b c _ (half_pos j);exact⟨min o n,lt_min m
  l,fun r f i=>X (P (D (s3_n (C _ s) (funext fun x=>sub_sub_sub_comm (p r x) (p b x) (e r x) (e b
  x)))) (a (a (h.1 r f) (h.1 b c)).1 (a (g.1 r f) (g.1 b c)).1).2) (add_halves k▸add_lt_add (t r f (
  i.trans_le (min_le_left _ _))) (q r f (i.trans_le (min_le_right _ _))))⟩⟩
private lemma s3_a1 {d : ℕ} (hd : 1 ≤ d) {k T : ℝ} (hb : (d : ℝ) / 3 ≤ k) (hT : 0 < T) {q y w
 : s3_f d} (Lc : s3_x (R q)) (Lp : ∀ i ∈ s3_a T, V _ (q i)) (a7 : s3_2 k T y) (a6 : s3_2 k T w) (v
 : s3_ai k T (fun i x => y i x - q i x)) (u : s3_ai k T (fun i x => w i x - q i x)) :∀i∈s3_a T,∀ᵐ x
 ∂s3_k,y i x=w i x:=by
 have bp:0<=k:=le_trans (by positivity) hb;obtain⟨P,N,K,gb⟩:=s3_a9 hd hb hT Lc Lp v.1 u.1;obtain⟨C,
  W,_,a4,a2⟩:=v.2.2;obtain⟨vb,U,_,a3,a1⟩:=u.2.2;have Y s:(fun x=>y s x-q s x-(w s x-q s x))=fun x=>y
  s x-w s x:=funext fun _=>sub_sub_sub_cancel_right _ _ _;have F {f:ℝ->ℝ} (h:s3_L f):=
  let t:=contDiff_infty_iff_deriv.1 h;A0 t.2 fun r=>(t.1 r).hasDerivAt;have ig {e c:s3_f d} (a0:∀s
  x,e s x=c s x):(∫ s,s3_d (e s))=∫ s,s3_d (c s):=s3_n (fun g=>∫ s,g s) (funext fun s=>s3_n s3_d (
  funext (a0 s)));have Z (a:s3_i d) {f:ℝ->ℝ} {o} (h:s3_L f) (z:0<o) (n:o<T) (l:∀s,o< |s| ->f s=0):=
  by
  have A {wa C} (e:O d k (s3_a T) wa) (c:O _ 0 (s3_a T) C) (vw:∀p,s3_V T p->(∫ s,s3_d fun x=>wa s x*
   deriv (p · x) s+C s x*p s x)=0):s3_av T a _ _ wa C:=⟨fun s m=>⟨s3_t (e.1 s m).2.1,s3_t (c.1 s
   m).2.1⟩,s3_ae bp e a,s3_ae le_rfl c a,fun B=>(D (ig fun s x=>s3_n (· +_) (s3_n (wa s x* ·) (M (Ai
    ((F h).2 s) (B*E (-a) x).re))))).trans (vw _ (s3_aZ k a h z n l B).1)⟩;have r:=s3_aY a n (G (F
   h).1) (G h) (fun s Q=>⟨s3_8 Q l,l s Q⟩) (A v.1 W a2) (A u.1 U a1);simp_rw[Y]at r;exact r
 have a5 (x H g r f S m:ℂ):x*S+(-(r*H)+ -g)*f=H*m+x*S-(H*(m+r*f)+g*f):=(by ring);exact fun i ht=>(
  s3_a8 bp hT (funext Y▸s3_a0 v.1 u.1) (s3_a0 W U) (fun a=>((P.2 a).2.sub (N.2 a).2).congr fun s m=>
  j (P.1 s m).2 (N.1 s m).2 a) gb ((v.2.1.and u.2.1).mono fun _ ⟨e,c⟩=>sub_eq_zero.2 ((sub_eq_zero.1
  e).trans (D (sub_eq_zero.1 c)))) ((a4.and a3).mono fun _ ⟨e,c⟩=>sub_eq_zero.2 (e.trans (D c))) (
  fun a f o h z n l=>⟨(Z a h z n l).2,by
   have c1:=(F h).1;have X s (c:o< |s|):=s3_8 c l;have z2 s (c:o< |s|):=s3_8 c X;have d1:=Z a c1 z n
    X;have A {e} (I:s3_aD T e) (hu:s3_2 (d:=d) k T e):s3_av T a _ _ e _:=⟨I.1,(I.2 a).1,(I.2 a).2,
    fun B=>
    let t:=s3_aZ k a h z n l B;(D (ig fun s x=>s3_n (· +_) (s3_n (e s x* ·) (t.2 s x)))).trans (
     hu.2.2.2 _ t.1)⟩
   have d2:=s3_aY a n ((G (F c1).1).add (continuous_const.mul (G h))) (G h) (fun s c=>⟨by
    simp[z2 s c,l s c],l s c⟩) (A P a7) (A N a6);refine(b (J _ fun s=> ?_)).trans ((Al d1.1
    d2.1).trans (sub_eq_zero.2 (d1.2.trans (D d2.2))))
   rw[A6,Ca,Complex.ofReal_add,D5];exact a5 _ _ _ _ _ _ _⟩) ht).mono fun _=>sub_eq_zero.1
private lemma s3_a2 {d} {T g : ℝ} (n : 0 < T) (j : g < T) {f c : s3_f d} (i : ∀ a x, s3_s (f · x)
 (c a x) a) (k : s3_x (R c)) (m : ∀ a, V _ (c a)) (l : ∀ a x, g < |a| → f a x = 0) :(∫ a,s3_d (c
 a))=0:=by
 have h:∀s,T<=|s| ->∀x,f s x=0:=fun s e x=>l s x (j.trans_le e)
 rw[<-Cr fun a e=>by
  simp[s3_d,fun x=>(D (M (i a x))).trans (s3_8 (s3_ad j e) (l · x))],show(∫ a in s3_a T,s3_d (c a))=
   _ from integral_integral_swap (by rw[Br,<-B8];exact s3_aK T (S k) fun a _=>m a)]
 exact(b (J _ fun x=>by rw[integral_Icc_eq_integral_Ioc,<-Dj (by linarith),
   D9 (fun a _=>i a x) ((k.comp (.prodMk_left x)).intervalIntegrable _ _),h T (s3_U T),h (-T) (by
    simpa using s3_U T),sub_self])).trans (integral_zero _ _)
private lemma s3_a3 {d} {T : ℝ} (j : 0 < T) {u p : s3_f d} (e : s3_h u) (b : s3_V T p) :(∫ a,s3_d
 fun x=>u a x*s3_c 1 p a x+s3_c 1 u a x*p a x)=0:=
 let⟨_,_,k,h⟩:=b.2;have f:=(s3_e 1 e).1;have g:=(s3_e 1 b.1).1;s3_a2 j k (fun a x=>Ah (((s3_e 0 e).2
  a x).mul ((s3_e 0 b.1).2 a x)) (by dsimp only[s3_c];ring)) (((G e.1).mul (G g.1)).add ((G f.1).mul
  (G b.1.1))) (fun a x c=>by rw[e.2 a x c,g.2 a x c,f.2 a x c,b.1.2 a x c]) fun a x i=>by
   simp[s3_c,h a x i]
private lemma s3_aO {d} {f T : ℝ} (r : 0 ≤ f) (v : 0 < T) {u : s3_f d} (c : s3_6 f u) :s3_2 f T u:=
 by
 refine⟨fun a _=>c.1.2 a,s3_ab T c.1,s3_ab T (s3_B 3 c.1),fun p e=> ?_⟩
 obtain⟨_,_,w,o⟩:=e.2;have j:=(s3_e 2 c.1).1;have k:=(s3_e 2 e.1).1;refine(b (J _ fun a=> ?_)).trans
  (s3_a2 v w (fun a x=>Ah ((((s3_e 0 c.1).2 a x).mul ((s3_e 1 e.1).2 a x)).sub (((s3_e 1 c.1).2 a
  x).mul ((s3_e 0 e.1).2 a x))) (show _=u a x*s3_c 2 p a x-s3_c 2 u a x*p a x by
   dsimp only[s3_c];ring)) (((G c.1.1).mul (G k.1)).sub ((G j.1).mul (G e.1.1))) (fun a x i=>by
    rw[c.1.2 a x i,k.2 a x i,j.2 a x i,e.1.2 a x i]) fun a x q=>by
     simp[s3_c,o a x q,s3_8 q (o · x)])
 have g:=(s3_7 r c.1).2 a;have h:=(s3_7 r e.1).2 a;have m:=(s3_g c.1 a 0).2.1;have l:=(s3_g e.1 a
  0).2.1;have t:=A8 m (s3_P h.1 h.2.1);have s:=A8 (s3_P g.1 g.2.1) l;refine(b (J _ fun x=>show _=(u
  a x*s3_c 2 p a x-s3_c 2 u a x*p a x)+(u a x*s3_H f (p a) x-s3_H f (u a) x*p a x)from by
   have:=c.2 a x;dsimp only[s3_v,s3_c]at this ⊢;linear_combination p a x*this)).trans
  ((n ((A8 m (s3_g k a 0).2.1).sub (A8 (s3_g j a 0).2.1 l)) (t.sub s)).trans (add_eq_left.2 ((Al t
   s).trans (sub_eq_zero.2 ((s3_aB m (s3_P h.1 h.2.1)).trans ((tsum_congr fun _=>by
    simp[g.2.2.2,h.2.2.2,y];ring).trans (D (s3_aB (s3_P g.1 g.2.1) l))))))))
private lemma s3_a4 {d} {s : ℝ} (U : 0 ≤ s) {j : ℕ → s3_f d} (S : ∀ e, s3_h
 (j e) ∧ ∀ x, j e 0 x = 0) (A : ∀ T > 0, ∀ g > 0, ∃ f, ∀ e ≥ f, ∀ i ≥ f, ∀ b ∈ s3_a T, C _ s
 (fun x => j e b x - j i b x) < g) :∃k,Measurable (R k)/\O _ s q k/\(∀ᵐ x ∂s3_k,k 0 x=0)/\∀T>0,∀g>0,
  ∃f,∀e≥f,∀b∈s3_a T,C _ s (fun x=>j e b x-k b x)<g:=by
 choose z a1 using fun c:ℕ=>A (c+1) c.cast_add_one_pos ((1/2)^c) (by positivity);
  let p:ℕ->ℕ:=fun c=>Nat.rec (z 0) (fun a0 y=>max (y+1) (z (a0+1))) c;have l e:=(S e).1
 have w c:z c<=p c/\p c<p (c+1)/\c<=p c:=by induction c with
  | zero=>simp[p]
  | succ _ h=>exact⟨s3_G _ _,lt_of_lt_of_le (Nat.lt_succ_self _) (s3_F _ _),(X h.2.2) h.2.1⟩
 let k b x:=(limsup (fun i=>(j (p i) b x:EReal)) atTop).toReal;have I:Measurable (R k):=(
  Measurable.limsup fun i=>continuous_coe_real_ereal.measurable.comp (G (l (p
  i)).1).measurable).ereal_toReal;have F {E} {v} (hv:Y d s v) (h:C _ s v<=E):(∫⁻ x,‖v x‖ₑ ∂s3_k)<=
  .ofReal E:=Cs (s3_t hv.2.1)▸Dd (H (s3_aj U hv) h);have N b:∀ᵐ x ∂s3_k,B9 (fun i=>j (p i) b x)
  atTop (nhds (k b x)):=by
  obtain⟨K,hK⟩:=exists_nat_gt |b|;have W c:=s3_aa (l (p (c+1))) (l (p c));have Q c:=(G (s3_I (W (c+
   K)).1 b)).measurable.enorm;have ft:=ae_lt_top (.tsum Q) ((lt_of_le_of_lt (P (lintegral_tsum
   fun c=>(Q c).aemeasurable) (ENNReal.tsum_le_tsum fun c=>F (s3_g (W _) b s) (a1 (c+K) _ ((w
   _).1.trans (w _).2.1.le) _ (w _).1 b (abs_le.1 (by
    push_cast;linarith[(c.cast_nonneg:(0:ℝ)<=c)]))).le)) (ENNReal.ofReal_tsum_of_nonneg (fun _=>by
     positivity) ((summable_nat_add_iff K).2 summable_geometric_two)▸ENNReal.ofReal_lt_top)).ne)
  filter_upwards[ft]with x hx
  have td:=((Cc<| (summable_nat_add_iff K).1<| by
   simpa using ENNReal.summable_toReal hx.ne:Summable fun c=>j (p (c+1)) b x-j (p c) b
    x).hasSum.tendsto_sum_nat.const_add (j (p 0) b x)).congr fun i=>by
    rw[D0 fun c=>j (p c) b x,add_sub_cancel]
  rwa[show k b x=_ from(s3_n _ ((Aj continuous_coe_real_ereal).tendsto.comp td).limsup_eq).trans (
   EReal.toReal_coe _)]
 have t b:Y _ s (k b)/\∀g>0,∃f,∀e≥f,C _ s (fun x=>j e b x-k b x)<g:=by
  obtain⟨vt,u,J⟩:=s1_sobolev_complete U (j · b) (fun c=>s3_g (l c) b s) fun g m=>
   let⟨f,h⟩:=A _ (s3_M b).1 g m;⟨f,fun c Z hk hl=>h c hk Z hl b (s3_C b)⟩
  have B:vt=ᵐ[s3_k] k b:=((lintegral_eq_zero_iff' ((I.comp (measurable_const.prodMk
   measurable_id)).aemeasurable.sub u.2.1.aemeasurable).enorm).1 (nonpos_iff_eq_zero.1<|
   ENNReal.le_of_forall_pos_le_add fun g m _=>let⟨f,n⟩:=J g (mod_cast m)
    (((lintegral_mono_ae ((N b).mono fun _ h=>(D (h.sub_const _).enorm.liminf_eq).le)).trans (
     lintegral_liminf_le' fun i=>((s3_p (l (p i)) b).1.aemeasurable.sub
     u.2.1.aemeasurable).enorm)).trans (liminf_le_liminf ((eventually_ge_atTop f).mono fun i c=>F (a
     (s3_g (l _) b s) u).1 (n _ (c.trans (w i).2.2)).le))).trans (by
      simp[liminf_const,ENNReal.ofReal_coe_nnreal]))).mono
   fun _ h=>D (sub_eq_zero.1 (enorm_eq_zero.1 h))
  exact⟨⟨fun x y=>by simp only[k,(l _).2 b x y],u.2.1.ae_eq B,by simpa[<-s3_aA B]using u.2.2⟩,fun g
   m=>let⟨f,n⟩:=J g m;⟨f,fun e h=>by
    simpa only[C,s3_aA (B.mono fun x=>s3_n (j e b x - ·))]using n e h⟩⟩
 have M T (hT:0<T) g (m:0<g):∃f,∀e≥f,∀b∈s3_a T,C _ s (fun x=>j e b x-k b x)<g:=
  let⟨f,n⟩:=A T hT _ (half_pos m);⟨f,fun e h b ht=>let⟨i,hM⟩:=(t b).2 _ (half_pos m);(X (s3_aF (
   s3_g (l e) b s) (s3_g (l (max f i)) b s) (t b).1)) (by
    linarith[n e h _ (s3_F f i) b ht,hM _ (s3_G f i)])⟩;refine⟨k,I,⟨fun b _=>(t b).1,fun b _ g m=>
  ?_⟩,(N 0).mono fun x h=>tendsto_nhds_unique h (by simp[(S _).2]),M⟩
 obtain⟨e,n⟩:=M _ (s3_M b).1 (g/3) (by positivity);obtain⟨o,po,bo⟩:=(s3_ac s (l e)).2 b trivial (
  g/3) (by positivity);refine⟨min 1 o,lt_min one_pos po,fun r _ V=> ?_⟩
 exact X ((s3_aF (t r).1 (s3_g (l e) r s) (t b).1).trans (add_le_add_right (s3_aF (s3_g (l e) r s) (
  s3_g (l e) b s) (t b).1) _)) (by
   linarith[s3_aV s (s3_t (t r).1.2.1) (s3_p (l e) r),n e le_rfl r (abs_le.1 (by
    linarith[abs_sub_abs_le_abs_sub r b,V.trans_le (min_le_left 1 o)])),bo r trivial (V.trans_le (
    min_le_right _ _)),n e le_rfl b (s3_C b)])
private lemma s3_a5 {d : ℕ} (hd : 1 ≤ d) {i : ℝ} (hb : (d : ℝ) / 3 ≤ i) (fS uS : ℕ → s3_f d) (E
 : s3_f d) (hf : ∀ e ≥ 1, s3_h (fS e) ∧ ∀ c x, s3_v i (fS e) c x = 0) (hu : ∀ e ≥ 1, s3_6 i
 (uS e) ∧ ∀ x, uS e 0 x = fS e 0 x ∧ deriv (uS e · x) 0 = deriv (fS e · x) 0) (Lc : s3_x (R E)) (Lp
 : ∀ c, V _ (E c)) (cv : ∀ T > 0, ∀ t > 0, ∃ F, ∀ e ≥ F, ∀ c ∈ s3_a T, ∀ x, |fS e c x - E c x| < t)
 :∃W v,O _ i q W/\(∀ᵐ x ∂s3_k,W 0 x=0)/\O _ 0 q v/\(∀ᵐ x ∂s3_k,v 0 x=0)/\(∀T>0,s3_r T v/\(∀p,s3_V T
  p->(∫ c,s3_d fun x=>W c x*deriv (p · x) c+v c x*p c x)=0)/\s3_2 i T (fun c x=>E c x+W c x))/\(
  ∀T>0,∀t>0,∃F,∀e≥F,∀c∈s3_a T,C _ i (fun x=>(uS e c x-fS e c x)-W c x)<t)/\∀T>0,∀u',s3_2 i T u'->
  s3_ai i T (fun c x=>u' c x-E c x)->∀c∈s3_a T,∀ᵐ x ∂s3_k,u' c x=E c x+W c x:=by
 have U:0<= i:=le_trans (by positivity) hb;let I e:=fS (e+1);let u1 e:=uS (e+1);have a5 e:=hf _ (C8
  1 e);have a3 e:=hu _ (C8 1 e);have b7 {T t} (p:0<T) (j:0<t):∃F,∀e≥F,∀c∈s3_a T,∀x,|I e c x-E c
  x| <t:=let⟨F,h⟩:=cv _ p _ j;⟨F,fun _ a0=>h _ (C9 a0)⟩;let l e c x:=u1 e c x-I e c x;have w e:=
  s3_aa (a3 e).1.1 (a5 e).1;have w0 e x:l e 0 x=0/\s3_c 1 (l e) 0 x=0:=⟨sub_eq_zero.2 ((a3 e).2
  x).1,(M (((s3_e 0 (a3 e).1.1).2 0 x).sub ((s3_e 0 (a5 e).1).2 0 x))).trans (sub_eq_zero.2 ((a3
  e).2 x).2)⟩;have wp e c x:s3_v i (l e) c x= -(I e c x+l e c x)^3:=by
  rw[s3_aU U (a3 e).1.1 (a5 e).1,(a5 e).2,sub_zero,add_sub_cancel];linarith[(a3 e).1.2 c x]
 have fb T (hT:0<T):∃u>0,∃F,∀e≥F,∀c∈s3_a T,∀x,|I e c x|<=u/\ |E c x|<=u:=
  let⟨ML,_,bL⟩:=s3_4 T (S Lc) fun c _=>Lp c;let⟨F,hN⟩:=b7 hT one_pos
  ⟨ML+1,by positivity,F,fun e h c a0 x=>
         ⟨by
          linarith[hN e h c a0 x,abs_sub_abs_le_abs_sub (I e c x) (E c x),bL c a0 x],(bL c a0
          x).trans (lt_add_one _).le⟩⟩
 have ca:=fun T (hT:0<T) (t:ℝ) (he:0<t)=>show∃F,∀e≥F,∀u≥F,∀c∈s3_a T,C _ i (l e c-l u c)<t/\C _ 0 (
   s3_c 1 (l e) c-s3_c 1 (l u) c)<t by
   obtain⟨Mf,a9,Na,bf⟩:=fb T hT;set K:=5*Mf*(Mf^2+1);have pK:0<K:=by positivity
   set Mw:=Mf+A2 (2^i*(1+6*gronwallBound 0 (4*K) K T))
   have wb:∀e≥Na,∀c∈s3_a T,C _ i (l e c)<=Mw:=fun e hN c ht=>by
    have h:=w e;let d1:=s3_c 1 (l e);have p1:=(s3_e 1 h).1;have i2:=s3_p (s3_B 2 p1);have i4:=s3_p (
     s3_B 4 h);
     let a6:=fun s=>1/2*((s3_d fun x=>d1 s x^2)+∑' k,s3_j i k*‖A (l e s) k‖^2)+1/4*s3_d fun x=>l e s
     x^4;have nn s:(0<=s3_d fun x=>d1 s x^2)/\(0<=s3_d fun x=>l e s x^4)/\0<=∑' k,s3_j i k*‖A (l e
     s) k‖^2:=⟨Au fun _=>s3_b _,Au fun _=>by positivity,
      tsum_nonneg fun _=>s3_m (s3_W i _) (s3_b _)⟩
    have ed s:s3_s a6 (s3_d fun x=>d1 s x*(s3_v i (l e) s x+l e s x^3)) s:=by
     obtain⟨B,bs,_,bd⟩:=s3_at (2*i) (|s|+1) h;obtain⟨u,pM,bM⟩:=s3_4 (|s|+1) (S (G p1.1)) fun r _=>
      p1.2 r;have ds:=s3_aJ (bs.mul_left (2*u)) (fun r=>A7 (fun _=>s3_m (s3_W i _) (s3_b _)) (fun
      k=>s3_D (s3_3 U k).1 (s3_b _)) (s3_g h r i).2.2) (fun r k=>((hasDerivWithinAt_univ.1 (s3_aC (Z
      (s3_X h k r)))).const_mul (s3_j i k)).congr_deriv (show _=2*(s3_q (A (d1 r) k)*((s3_j i k:ℂ)*A
       (l e r) k)).re by simp[d1,y];ring)) fun r hr k=>by
       rw[abs_mul,Dh,mul_assoc];refine s3_l (H (Ap _) ?_) zero_le_two
       rw[norm_mul,Complex.norm_conj,norm_mul,A3,Ae (s3_W i k)];exact mul_le_mul (H (B5 _ k) (N (Bo
        (s3_p p1 r).abs (s3_O u).1 (bM r hr)) (s3_O u).2)) (H (s3_D (s3_3 U k).1 (s3_y _)) (bd r hr
        k)) (s3_m (s3_W i k) (s3_y _)) pM
     have fp:=(s3_7 U h).2 s;have m1:=(s3_g p1 s 0).2.1;have j1:=A8 m1 (s3_g (s3_e 2 h).1 s 0).2.1;
      have j2:=A8 m1 (s3_P fp.1 fp.2.1);refine(Ah ((((s3_aM 2 p1 s).add ds).const_mul (1/2)).add ((
      s3_aM 4 h s).const_mul (1/4)))) ?_
     rw[tsum_mul_left,<-(s3_aB m1 (s3_P fp.1 fp.2.1)).trans (tsum_congr fun k=>by rw[fp.2.2.2])];
      simp only[De,show 2-1=1 from rfl,show 4-1=3 from rfl,pow_one,mul_add,<-mul_assoc,s3_d,s3_v,d1]
     norm_num;erw[<-n j1 j2,<-n (j1.add j2) (A8 (s3_g (s3_B 3 h) s 0).2.1 m1)]
     exact b (J _ fun _=>by dsimp only[A6,Ca,s3_c];ring)
    have eg:=s3_aI (f:=a6) (K:=4*K) (by positivity) pK.le (by simp[a6,d1,A,(w0 e _).1,(w0 e _).2]) (
     fun s hs=>⟨Z (ed s),(P (Q _))<| H Cq<| (H (s3_ax K ((A8 (s3_g p1 s 0).2.1 (s3_g (s3_aa (s3_B 3
      h) (s3_B 3 (a3 e).1.1)) s 0).2.1).abs.congr (J _ fun x=>s3_n abs (by
       simp only[Ca,wp e s x,I,l,u1];ring))) ((z ((i2 s).add (i4 s))) K) fun x=>by
        rw[wp e s x];set f:=I e s x;set j:=l e s x;set a1:=d1 s x;have fm:=(bf e hN s hs x).1;have
         g0:0<=f^2+3*f*j+3*j^2:=(by nlinarith[s3_b (f+3/2*j),s3_b j]);dsimp only[A6,K];rw[show a1*
         (-(f+j)^3+j^3)= -(a1*(f*(f^2+3*f*j+3*j^2))) by ring,abs_neg,abs_mul,abs_mul,s3_1 g0]
        nlinarith[s3_l (mul_le_mul fm (by
         nlinarith[s3_b (f-3/4*j),sq_abs f,s3_R (s3_z f) fm 2]:_<=3*Mf^2+5*j^2) g0 a9.le) (s3_z a1),
         s3_l (by
          nlinarith[s3_b (|a1| - 1),s3_b (|a1| - j^2),sq_abs a1,s3_z a1,s3_m (s3_b Mf) (s3_b (
           j^2))]: |a1| *(3*Mf^2+5*j^2)<=5*(Mf^2+1)*(1+(a1^2+j^4))) a9.le]))<| by
       have ns:=nn s;rw[Ae (by dsimp only[a6];linarith[ns.1,ns.2.1,ns.2.2]),s3_d]
       erw[m,n (i2 s) (i4 s)];dsimp only[a6,s3_d]at ns ⊢;nlinarith[ns.1,ns.2.1,ns.2.2,pK]⟩) ht
    exact(B0 ((s3_aW U h c).2.trans (s3_l (by
      have nt:=nn c;rw[Ae (by dsimp only[a6];linarith[nt.1,nt.2.1,nt.2.2])]at eg
      dsimp only[a6]at eg;linarith[eg,nt.1,nt.2.1,nt.2.2]) (by positivity)))).trans (s3_ah a9.le)
   obtain⟨b2,_,b6,_⟩:=s3_aH hd hb (by positivity:0<=Mw);set a7:=2*b2^2;
    let Cw:=4*(2^i*(a7*T)*Ba (2^i*(a7+2)*T))+1;set r:=t/Cw;have hr:0<r:=div_pos he (by positivity);
    obtain⟨Nb,c0⟩:=b7 hT hr;refine⟨max Na Nb,fun e hN u hM c ht=> ?_⟩;
    let Y:=fun s x=>l e s x-l u s x
   have n1:=(s3_F _ _).trans hN;have m1:=(s3_F _ _).trans hM;have dw:=s3_aa (w e) (w u);have de:∀s,
    s3_c 1 Y s=fun x=>s3_c 1 (l e) s x-s3_c 1 (l u) s x:=fun s=>funext fun x=>M (((s3_e 0 (w e)).2 s
    x).sub ((s3_e 0 (w u)).2 s x));have wd:=s3_aN (s:=0) (K:=a7) (o:=4*a7*r^2) U hT.le (by
     positivity) (by positivity) (s3_J (s3_ac _ dw)) (s3_J (s3_ac 0 (s3_e 1 dw).1)) (fun k s _=>⟨Z (
    s3_X dw k s),(show A (s3_c 2 Y s) k= -((s3_j i k:ℂ)*A (Y s) k)+A (s3_v i Y s) k by
     have:A (s3_v i Y s) k=_:=(A9 (s3_p (s3_e 2 dw).1 s) ((s3_7 U dw).2 s).2.2.1 k).trans (s3_n (_+
      ·) (((s3_7 U dw).2 s).2.2.2 k));linear_combination -this)▸(Z (s3_X (s3_e 1 dw).1 k s))⟩)
    (fun s hs c2=>by
     have q0:Mf<=Mw:=s3_ao (By _);have cd:=b6 (o:=2*r) (s3_m zero_le_two hr.le) (s3_p (a5 e).1 s).1
      (s3_p (a5 u).1 s).1 (fun x _=>⟨(bf e n1 s hs x).1.trans q0,(bf u m1 s hs x).1.trans q0,by
       linarith[c0 e ((s3_G _ _).trans hN) s hs x,c0 u ((s3_G _ _).trans hM) s hs x,abs_sub_le (I e
        s x) (E s x) (I u s x),abs_sub_comm (E s x) (I u s x)]⟩)
      (s3_g (w e) s i) (s3_g (w u) s i) (wb e n1 s hs) (wb u m1 s hs)
     simp only[add_sub_cancel]at cd;rw[show s3_v i Y s= -fun x=>u1 e s x^3-u1 u s x^3 from funext
      fun x=>by rw[s3_aU U (w e) (w u),wp,wp];simp[Bi,l];ring]
     exact H (s3_ak (by simpa using(Ak cd.1.neg).summable) c2) ((show C _ 0 _^2<=(b2*(2*r+C _ i (Y
      s)))^2 by
       simp only[C,A,Bi,Complex.ofReal_neg,neg_mul,integral_neg,norm_neg];exact s3_R (s3_E 0 _) cd.2
        2).trans (by
        dsimp only[a7];rw[zero_add];nlinarith[s3_b (2*r-C _ i (Y s)),s3_b (C _ 0 (s3_c 1 Y s)),s3_b
         b2]))) ht
   have n0 r:C d r 0=0:=(by simp[C,A])
   have z0:Y 0=0:=funext fun x=>by simp[Y,(w0 _ x).1]
   have z1:s3_c 1 Y 0=0:=funext fun x=>by simp[de 0,(w0 _ x).2]
   dsimp only[Y,l,u1,I]at z0 z1 de;simp only[z0,z1,de c,n0,zero_add,zero_pow two_ne_zero,
    mul_zero]at wd
   have s2:=X wd (show _<t^2 by
    rw[show 2^i*(4*a7*r^2*T)*Ba (2^i*(a7+2)*T)=(Cw-1)*r^2 by ring];nlinarith[show Cw*r=t
     from mul_div_cancel₀ t (by positivity),sq_pos_of_pos hr,s3_b (Cw-1)])
   have lp {p j} (h:p^2+j^2<t^2):p<t:=lt_of_pow_lt_pow_left₀ 2 he.le (by linarith[s3_b j]);exact⟨lp
    s2,lp (by rwa[add_comm]at s2)⟩
 obtain⟨W,wm,b4,b8,b3⟩:=s3_a4 U (fun e=>⟨w e,fun x=>(w0 e x).1⟩) fun T p t j=>
  let⟨e,h⟩:=ca T p t j;⟨e,fun a0 a1 a8 a2 c a4=>(h a0 a1 a8 a2 c a4).1⟩
 obtain⟨v,vm,b5,b9,c3⟩:=s3_a4 le_rfl (fun e=>⟨(s3_e 1 (w e)).1,fun x=>(w0 e x).2⟩) fun T p t j=>
  let⟨e,h⟩:=ca T p t j;⟨e,fun a0 a1 a8 a2 c a4=>(h a0 a1 a8 a2 c a4).2⟩
 have b0:=fun T (hT:0<T)=>show s3_r T v/\(∀p,s3_V T p->_)/\s3_2 i T (fun c x=>E c x+W c x) by
  have wI:=s3_J (T:=T) b4;have vI:=s3_J (T:=T) b5;have tn {B} {f:s3_f d} (hm:Measurable (R f)) (
   h:∀c∈s3_a T,s3_u (f c)/\(s3_d fun x=>|f c x|)<=B):s3_r T f:=⟨hm.aestronglyMeasurable,by
   rw[hasFiniteIntegral_def,B8,<-Br,lintegral_prod _ hm.enorm.aemeasurable];exact lt_of_le_of_lt (
    setLIntegral_mono' measurableSet_Icc fun c a0=>Cs (h c a0).1▸Dd (h c a0).2) (by
     simp[lintegral_const,Cv,ENNReal.mul_lt_top])⟩
  have tj {s g} (hs:0<=s) (gm:Measurable (R g)) (gc:O d s (s3_a T) g):∃B,s3_r T g/\∀c∈s3_a T,C _ s (
   g c)<=B:=
   let⟨_,_,bt⟩:=isCompact_Icc.exists_isMaxOn ⟨0,by linarith,hT.le⟩ (s3_au gc);⟨_,tn gm fun c h=>⟨
    s3_t (gc.1 c h).2.1,(H (s3_aj hs (gc.1 c h))) (bt h)⟩,fun _ h=>bt h⟩
  obtain⟨Bw,wi,bw⟩:=tj U wm wI;obtain⟨_,vi,_⟩:=tj le_rfl vm vI
  obtain⟨Mf,a9,Na,bf⟩:=fb T hT;set u:=Mf+Bw+1;have mM:Mf<=u:=by
   linarith[bw 0 ⟨by linarith,hT.le⟩,s3_E i (W 0)]
  obtain⟨Kd,c5,b6,c4⟩:=s3_aH hd hb (a9.le.trans mM);have cL:=fun c=>Lc.comp (.prodMk_right c);have
   ui:=(s3_aK T (S Lc) fun c _=>Lp c).add wi;have u3:=tn ((Lc.measurable.add wm).pow_const 3) fun c
   h=>c4 (Aq (cL c)) (fun x=>(bf Na le_rfl c h x).2.trans mM) (wI.1 c h) (by linarith[bw c h]);
   refine⟨vi,fun p j=>have⟨ps,_,_,pT,pz⟩:=j;have p1:=(s3_e 1 ps).1;s3_aX hT pT (G p1.1) p1.2 (G
   ps.1) ps.2 (fun c x a2=>⟨s3_8 a2 (pz · x),pz c x a2⟩) wi vi fun t he=>
    let⟨Nb,h1⟩:=b3 T hT t he;let⟨Nc,h2⟩:=c3 T hT t he;let e:=max Nb Nc;⟨_,_,s3_ab T (w e),s3_ab T (
     s3_e 1 (w e)).1,s3_a3 hT (w e) j,fun c h=>⟨H (s3_aj U (a (s3_g (w e) c i) (wI.1 c h)).1) (h1 e
     (s3_F _ _) c h).le,(H (s3_aj le_rfl (a (s3_g (s3_e 1 (w e)).1 c 0) (vI.1 c h)).1)) (h2 e (s3_G
      _ _) c h).le⟩⟩,
   fun c h x a4=>congrArg₂ (·+·) (Lp c x a4) ((wI.1 c h).1 x a4),ui,u3,fun p hp=> ?_⟩
  obtain⟨_,_,pT,pz⟩:=hp.2;have p2:=(s3_e 2 hp.1).1;have fp:=s3_7 U hp.1;refine s3_aX hT pT ((G
   p2.1).add fp.1) (fun c x a4=>congrArg₂ (·+·) (p2.2 c x a4) ((fp.2 c).1 x a4)) (G hp.1.1) hp.1.2
   (fun c x a2=>⟨by
    simp[s3_v,s3_8 a2 fun _ j=>s3_8 j (pz · x),s3_H,A,fun c1=>pz c c1 a2],pz c x a2⟩) ui u3 fun t
   he=>by
   set r:=min 1 (t/(2*(Kd+1)));have hr:0<r:=(by positivity);obtain⟨Nb,h2⟩:=b7 hT hr;obtain⟨Nc,h3⟩:=
    b3 T hT r hr;set e:=max Na (max Nb Nc);refine⟨_,_,s3_ab T (a3 e).1.1,s3_ab T (s3_B 3 (a3
    e).1.1),(s3_aO U hT (a3 e).1).2.2.2 p hp,fun c ht=> ?_⟩
   have fr:=fun x=>(h2 e ((s3_F _ _).trans (s3_G _ _)) c ht x).le;have dw:=(a (s3_g (w e) c i) (wI.1
    c ht)).1;have wr:=(h3 e ((s3_G _ _).trans (s3_G _ _)) c ht).le;have re:=N (s3_l (min_le_right 1
    _) (by positivity)) (mul_div_cancel₀ t (by positivity:2*(Kd+1)≠0));have b1:=bf e (s3_F _ _) c
    ht;simp_rw[show∀x,uS (e+1) c x=I e c x+l e c x from fun _=>(D (add_sub_cancel _ _))];have cd:=b6
    hr.le (s3_p (a5 e).1 c).1 (Aq (cL c)) (fun x _=>⟨(b1 x).1.trans mM,(b1 x).2.trans mM,fr x⟩) (
    s3_g (w e) c i) (wI.1 c ht) (by
     linarith[show C _ i (l e c)<=_ by
      simpa using(B6 dw (wI.1 c ht)).2,bw c ht,min_le_left 1 (t/(2*(Kd+1)))]) (by linarith[bw c ht])
   exact⟨H (s3_ax r (((s3_p (a5 e).1 c).add (s3_p (w e) c)).sub ((s3_t (s3_P (Lp c) (cL c))).add (
    s3_t (wI.1 c ht).2.1))).abs (s3_t dw.2.1).abs fun x=>by
     rw[show I e c x+l e c x-(E c x+W c x)=I e c x-E c x+(l e c x-W c x) by ring];exact H (
     abs_add_le _ _) (add_le_add (fr x) le_rfl)) (by nlinarith[s3_aj U dw]),(H (s3_az cd.1)) (
    cd.2.trans (by nlinarith))⟩
 exact⟨W,v,b4,b8,b5,b9,b0,fun T p t j=>let⟨F,h⟩:=b3 T p t j;⟨F+1,fun e a0 c a8=>by
  simpa[l,u1,I,Nat.sub_add_cancel (by omega:1<=e)]using h (e-1) (by omega) c a8⟩,fun T p _ u1 r1=>
  s3_a1 hd hb p Lc (fun c _=>Lp c) u1 (b0 T p).2.2 r1 ((D (by
   ext;simp:(fun c x=>E c x+W c x-E c x)=W))▸⟨s3_J b4,b8,v,s3_J b5,(b0 T p).1,b9,(b0 T p).2.1⟩)⟩
private noncomputable def s3_T {d} (K : ℕ) :Finset (s3_i d):=Fintype.piFinset fun _=>Finset.Icc (-(
 K:ℤ)) K
private lemma s3_af {d} :(∀{K},∀c∈s3_T (d:=d) K, -c∈s3_T K)/\(∀{K L},K<=L->s3_T (d:=d) K⊆s3_T L)/\
  ∀h:Finset (s3_i d),∃j,h⊆s3_T j:=by
 simp only[s3_T,Fintype.mem_piFinset,Finset.mem_Icc,Finset.subset_iff,Bi]
 exact⟨fun _ b a=>by have:=b a;omega,fun _ _ b a=>by have:=b a;omega,fun h=>
                   let g (i:s3_i d):=l.sup fun e=>(i e).natAbs;⟨h.sup g,fun c b a=>by
                    have:=(D2 (f:=fun e=>(c e).natAbs) (Bg a)).trans (D2 (f:=g) b);omega⟩⟩
private lemma s3_ba :∀{d K:ℕ} {Q:ℝ},0<=Q->∀p0 q0:s3_ag d,(∀e,p0 (-e)=s3_q (p0 e)/\q0 (-e)=s3_q (q0
 e))->∃u:s3_f d,s3_h u/\(∀x,u 0 x=(∑ e∈s3_T K,(p0 e*E e x).re)/\s3_c 1 u 0 x=∑ e∈s3_T K,(q0 e*E e
  x).re)/\(∀c e,A (s3_c 2 u c) e= -((s3_j Q e:ℂ)*A (u c) e) - if e∈s3_T K then A (fun i=>u c i^3) e
  else 0)/\∀c,C _ Q (u c)^2<=2^Q*(1+3*(∑ e∈s3_T K,(‖q0 e‖^2+s3_j Q e*‖p0 e‖^2))+2*s3_d fun x=>u 0
  x^4):=fun{d K Q} hb p0 q0 b0=>by
 let U:=s3_T (d:=d) K;let w:={e:s3_i d//e∈U};let ng:w->w:=fun a=>⟨-a.1,s3_af.1 _ a.2⟩;let
  q:Submodule ℝ (w->ℂ):=⟨⟨⟨{p | ∀a,p (ng a)=s3_q (p a)},fun a7 a1 a=>by simp[a7 a,a1 a]⟩,fun _=>by
   simp⟩,fun _ _ a7 a=>by simp[a7 a,C0]⟩;let v:=q×q;
  let F:q->s3_o d:=fun p x=>∑ a:w,(p.1 a*E a.1 x).re;
  let C3:q->s3_ag d:=fun p e=>∑ j:w×w×w,if j.1.1+j.2.1.1+j.2.2.1=e then p.1 j.1*p.1 j.2.1*p.1 j.2.2
  else 0;have Up (p:q):=A0 (show V _ (F p)from fun _ _=>W rfl fun _ _=>by rw[B7]) (
  continuous_finsetSum l fun(a:w) _=>C5.comp ((continuous_const (y:=p.1 a)).mul (G (s3_ar a.1))));
  have f1 (p:q) e:A (F p) e=if o:e∈U then p.1 ⟨e,o⟩else 0:=by
  let a1 N:=if o:N∈U then p.1 ⟨N,o⟩else 0;exact((s3_n (A · e) (funext fun x=>show F p x=_ from(W rfl
   fun a _=>by simp[a1,a.2]).trans (D1 U fun N=>(a1 N*E N x).re))).trans (Bk U s3_af.1 a1 (fun N O=>
    by dsimp only[a1];rw[dif_pos (s3_af.1 N O),dif_pos O];exact p.2 ⟨N,O⟩) e)).trans (by
     split_ifs<;>simp[a1, *])
 have a5 {a3} [AddCommMonoid a3] [s3_an a3] (p:q) (f:s3_i d->ℂ->a3) (h:∀e,f e 0=0):(∑' e,f e (A (F
  p) e))=∑ a:w,f a.1 (p.1 a):=(tsum_eq_sum (s:=U) fun e o=>by simp[f1 p e,o,h]).trans ((D (D1 U
  _)).trans (W rfl fun a _=>by simp[f1 p,a.2]));have f3 (p:q) e:A (fun x=>F p x^3) e=C3 p e:=
  have ue x:=((Cg (Up p).1 (Up p).2 (summable_of_ne_finset_zero (s:=U) fun N o=>by simp[f1 p N,o])
   x).2).trans (a5 p (fun N h=>h*E N x) fun _=>zero_mul _);(s3_al _ e).trans (((b (J _ fun x=>show
   _=∑ j:w×w×w,p.1 j.1*p.1 j.2.1*p.1 j.2.2*(E (j.1.1+j.2.1.1+j.2.2.1) x*E (-e) x) by
    simp only[pow_three,D5,ue x,Bf,k,Fintype.sum_prod_type];exact W rfl fun a _=>W rfl fun a6 _=>W
     rfl fun O _=>by simp only[Ch];ring)).trans
   (integral_finsetSum l fun j _=>z (by
    simpa[s3_u,Aw,Ch]using
    s3_as (s3_O 1).1 (j.1.1+j.2.1.1+j.2.2.1+ -e)) _)).trans
   (W rfl fun _ _=>(m _ _).trans (by rw[s1_expMode_orthog];split_ifs<;>simp)))
 let pr:(w->ℂ)→L[ℝ] q:=LinearMap.toContinuousLinearMap ⟨⟨fun p=>⟨fun a=>(p a+s3_q (p (ng a)))/2,fun
  a=>by simp[ng,map_add,map_div₀,map_ofNat,add_comm]⟩,fun _ _=>Subtype.ext (funext fun _=>by
   simp[add_div];ring)⟩,fun _ _=>Subtype.ext (funext fun _=>by simp[C0];ring)⟩
 let a0:v->v:=fun h=>(h.2,pr fun a=> -((s3_j Q a.1:ℂ)*h.1.1 a)-C3 h.1 a.1);have v2 (h:v) a:(a0
  h).2.1 a= -((s3_j Q a.1:ℂ)*h.1.1 a)-A (fun x=>F h.1 x^3) a.1:=by
  change(_+s3_q (-((s3_j Q (-a.1):ℂ)*h.1.1 (ng a))-C3 h.1 (-a.1)))/2=_
  simp[h.1.2 a,<-f3,s3_j,A1,Bj]
 let Y:=Dn ℝ q q;let p2:=Do ℝ q q;have pa (f:v→L[ℝ] q) a:s3_L fun h=>(f h).1 a:=(contDiff_apply ℝ ℂ
  a).comp ((A5 q.subtypeL).comp (A5 f));have Vc:s3_L a0:=contDiff_snd.prodMk<| (A5 pr).comp<|
  contDiff_pi.2 fun a=>(contDiff_const.mul (pa Y a)).neg.sub (.sum fun j _=>by
   split_ifs<;>[exact((pa Y j.1).mul (pa Y j.2.1)).mul (pa Y j.2.2);exact contDiff_const])
 let yz:v:=(⟨(p0 ·.1),fun a=>(b0 _).1⟩,⟨(q0 ·.1),fun a=>(b0 _).2⟩);
  let a4:v->ℝ:=fun h=>1/2*(∑ a:w,(‖h.2.1 a‖^2+s3_j Q a.1*‖h.1.1 a‖^2))+1/4*s3_d fun x=>F h.1 x^4;
  have:0<=a4 yz:=add_nonneg (s3_m (by positivity) (Ao fun _ _=>add_nonneg (s3_b _) (s3_m (s3_W Q _)
  (s3_b _)))) (s3_m (by positivity) (Au fun _=>by positivity));set B:=2+6*a4 yz;
  let ns (I:ℂ):=I.re^2+I.im^2
 have b1 (I:ℂ):ns I=‖I‖^2:=by rw[<-C1,C2];ring
 let a2:v->ℝ:=fun h=>∑ a:w,(ns (h.1.1 a)+ns (h.2.1 a));let X:v->v:=fun h=>Bb (B-a2 h)•a0 h;have nc f
  a:=(((A5 A4).pow 2).add ((A5 D4).pow 2)).comp (pa f a);have Wc:s3_L X:=(Bb.contDiff.comp (
  contDiff_const.sub (.sum fun a _=>(nc Y a).add (nc p2 a)))).smul Vc;have Wz:∀{h:v},A2 B<‖h‖->X=ᶠ[
  nhds h] 0:=fun hz=>Ac ((isOpen_lt continuous_const continuous_norm).mem_nhds hz) fun I (hw:A2
  B<‖I‖)=>by
   have s:=fun a=>Bz (f:=fun a6=>ns (I.1.1 a6)+ns (I.2.1 a6)) (fun _ _=>by
    dsimp only[ns];positivity) (Bg a)
   have nb:∀{p:q},(∀a,ns (p.1 a)<=a2 I)->‖p‖<=A2 (a2 I):=fun o=>(pi_norm_le_iff_of_nonneg (By _)).2
    fun a=>B0 (b1 _▸o a);have:=(Real.sqrt_lt_sqrt_iff (by positivity)).1<| hw.trans_le<| max_le (nb
    fun a=>(s3_ao (by dsimp only[ns];positivity)).trans (s a)) (nb fun a=>(s3_ah (by
     dsimp only[ns];positivity)).trans (s a))
   simp[X,this.le]
 have:ProperSpace v:=FiniteDimensional.proper ℝ v;have W1:ContDiff ℝ 1 X:=Wc.of_le (by simp);obtain⟨
  a3,bM⟩:=(isCompact_closedBall (0:v) (A2 B)).exists_bound_of_continuousOn (S ((G Wc).norm.max (
  W1.continuous_fderiv one_ne_zero).norm));let L:NNReal:=⟨max a3 0,s3_G _ _⟩;have bL:∀h,‖X h‖<=L/\
  ‖fderiv ℝ X h‖<=L:=fun h=>if o:‖h‖<=A2 B then
  let j:=H (s3_U _) ((bM h (by simpa using o)).trans (s3_F a3 0));⟨(s3_F _ _).trans j,(s3_G _
   _).trans j⟩ else let a9:=Wz (lt_of_not_ge o);⟨by
   simp[a9.self_of_nhds],by
    rw[a9.fderiv_eq,show(0:v->v)=fun _=>0 from rfl,fderiv_const_apply (0:v)];exact Dm _ L.2 fun x=>
     by simpa using s3_m L.2 (s3_y x)⟩
 have lp:=lipschitzWith_of_nnnorm_fderiv_le (W1.differentiable one_ne_zero) fun h=>(bL h).2
 choose g g0 gd using fun O:ℕ=>show∃g:ℝ->v,g 0=yz/\∀c∈s3_a (O+1),s3_0 g (X (g c)) (s3_a (O+1)) c by
  set T:ℝ:=O+1;let tz:s3_a T:=⟨0,neg_nonpos.2 (by positivity),by positivity⟩;have
   pl:IsPicardLindelof (fun _=>X) tz yz ⟨L*T,by positivity⟩ 0 L L:=
   IsPicardLindelof.of_time_independent (fun h _=>(bL h).1) lp.lipschitzOnWith (by
    change(L:ℝ)*max _ _<=(L:ℝ)*T-0;simp[tz])
  obtain⟨f,hf⟩:=ODE.FunSpace.exists_isFixedPt_next pl (Metric.mem_closedBall_self le_rfl);exact⟨
   f.compProj,(f.compProj_val (t:=tz)).trans f.apply_of_zero,fun c N=>(
   ODE.hasDerivWithinAt_picard_Icc tz.2 pl.continuousOn_uncurry (S f.continuous_compProj) (fun _ _=>
    f.compProj_mem_closedBall pl.mul_max_le) yz N).congr_of_mem (fun s a8=>(
    ODE.FunSpace.compProj_of_mem a8).trans (D (s3_n (· ⟨s,a8⟩) hf.eq))) N⟩
 let i:=fun c=>g ⌊|c|⌋₊ c;have y0:i 0=yz:=(by simpa[i]using g0 0);have yd c:s3_s i (X (i c)) c:=by
  have lt:=Df |c|;have nh:=(isOpen_lt continuous_abs (continuous_const (y:=(⌊|c|⌋₊:ℝ)+1))).mem_nhds
   lt;refine((gd _ c (abs_le.1 lt.le)).hasDerivAt (Ac nh fun _ o=>abs_le.1
   o.le)).congr_of_eventuallyEq (Ac nh fun s (hs: |s| <_)=>sub_eq_zero.1 ?_)
  have:(⌊|s|⌋₊:ℝ)<=⌊|c|⌋₊:=mod_cast Nat.le_of_lt_succ ((Nat.floor_lt (s3_z s)).2 (by
   exact_mod_cast hs));have sb:s3_a (⌊|s|⌋₊+1)⊆s3_a (⌊|c|⌋₊+1):=Bt (by linarith) (by linarith)
  exact norm_le_zero_iff.1 (by
   simpa only[gronwallBound_ε0_δ0,Ag,i]using s3_aI L.2 le_rfl (by simp[g0]) (fun r O=>⟨(gd _ r
    O).sub ((gd _ r (sb O)).mono sb),by simpa using lp.norm_sub_le _ _⟩) (abs_le.1 (Df |s|).le))
 have ys:s3_L i:=contDiff_infty.2 fun O=>by induction O with
  | zero=>exact contDiff_zero.2 (s3_aq yd)
  | succ O ih=>exact(contDiff_succ_iff_deriv (n:=(O:ℕ∞))).2 ⟨fun c=>(yd c).differentiableAt,by
   simp,(D (show deriv i=_ from funext fun c=>M (yd c)))▸(Wc.of_le (mod_cast le_top)).comp ih⟩
 let u:=fun c=>F (i c).1;have us:s3_h u:=⟨.sum fun a _=>(A5 A4).comp (((pa Y a).comp (ys.comp
  contDiff_fst)).mul ((s3_ar a.1).comp contDiff_snd)),fun _=>(Up _).1⟩;have pj (f:v→L[ℝ] q) a {I c}
  (o:s3_s i I c):=(((C6 (R:=ℝ) a).comp q.subtypeL).comp f).hasFDerivAt.comp_hasDerivAt c o;have du (
  f:v→L[ℝ] q) {I c} (o:s3_s i I c) x:=Cd fun a (_:a∈l)=>(Af A4).comp_hasDerivAt c (Ai (pj f a o) (E
  a.1 x));have hd s:s3_s (a4∘i) 0 s:=by
  set r:=Bb (B-a2 (i s));have nd f a:=hasDerivWithinAt_univ.1 (s3_aC (Z (pj f a (yd s))));refine(Ah
   (((Cd fun a (_:a∈l)=>(nd p2 a).add ((nd Y a).const_mul _)).const_mul (1/2)).add ((s3_aM 4 us
   s).const_mul (1/4)))) ?_
  rw[show 4-1=3 from rfl,De,show(s3_d fun x=>u s x^3*s3_c 1 u s x)=r*_ by
   simp_rw[show∀x,s3_c 1 u s x=r*F (i s).2 x from fun x=>(M (du Y (yd s) x)).trans (by
    simp[X,a0,Y,r,F,k,C0,mul_sub,mul_assoc];rfl),mul_left_comm _ r];rw[s3_d,m,<-s3_d,s3_aB (s3_g (
    s3_B 3 us) s 0).2.1 (s3_P (Up _).1 (Up _).2),a5 (i s).2 (fun e h=>(s3_q (A (fun x=>u s x^3) e)*
    h).re) fun _=>by simp],<-mul_assoc]
  norm_num;rw[k,k,<-B2];exact Finset.sum_eq_zero fun _ _=>by
   simp only[show∀h,Y h=h.1 from fun _=>rfl,show∀h,p2 h=h.2 from fun _=>rfl,X];rw[show(↑(r•a0 (i
    s)).2:w->ℂ)=r• ↑(a0 (i s)).2 from rfl,show(↑(r•a0 (i s)).1:w->ℂ)=r• ↑(i s).2 from rfl];simp
    only[Pi.smul_apply,v2];dsimp only[r,u];simp;ring
 have yH c:=(is_const_of_deriv_eq_zero (fun s=>(hd s).differentiableAt) (fun s=>M (hd s)) c 0).trans
  (s3_n a4 y0)
 have nb c:=s3_aW hb us c;have n4 c:0<=s3_d fun x=>u c x^4:=Au fun _=>by positivity
 have n2 c:=A0 (Ao fun a (_:a∈l)=>s3_b ‖(i c).2.1 a‖) (Ao fun a (_:a∈l)=>s3_m (s3_W Q a.1) (s3_b ‖(i
  c).1.1 a‖));have yv c:s3_s i (a0 (i c)) c:=by
  have l1:=P (D (a5 (i c).1 (fun _ h=>‖h‖^2) fun _=>by simp)) (nb c).1
  have ht:=yH c;simpa only[X,Bb.one_of_one_le (show 1<=B-a2 (i c) by
   dsimp only[a4,u,B,a2,comp_apply]at ht l1 ⊢;simp only[b1,B2]at ht ⊢;linarith[(n2 c).1,(n2 c).2,n4
    c]),one_smul]using yd c
 have u1 c x:s3_c 1 u c x=F (i c).2 x:=(M (du Y (yv c) x)).trans (by simp[a0,Y,F];rfl);have s0 (
  j:s3_ag d) x:=Cy U fun e=>(j e*E e x).re;refine⟨u,us,fun x=>⟨by
   simpa only[u,F,y0]using s0 p0 x,(u1 0 x).trans (by simpa only[F,y0]using s0 q0 x)⟩,fun c e=>by
   rw[show s3_c 2 u c=F (a0 (i c)).2 from funext fun x=>(s3_n (deriv · c) (funext (u1 · x))).trans (
    (M (du p2 (yv c) x)).trans (by simp[a0,p2,F];rfl)),f1]
   by_cases o:e∈U<;>simp[f1 (i c).1 e,v2,o,u,U],
  fun c=>(nb c).2.trans (s3_l ?_ (by positivity))⟩
 have ht:=yH c;have n0:=n4 0;rw[a5 (i c).1 (fun e h=>s3_j Q e*‖h‖^2) fun _=>by simp];dsimp only[a4,
  u,comp_apply]at ht n0 ⊢;rw[y0]at n0 ⊢;dsimp only[yz]at ht n0;rw[Cy U fun e=>‖q0 e‖^2+s3_j Q e*‖p0
  e‖^2,B2]at ht;linarith[(n2 c).1,(n2 c).2,n4 c,n0,Ao fun e (_:e∈U)=>add_nonneg (s3_b ‖q0 e‖) (s3_m
  (s3_W Q e) (s3_b ‖p0 e‖))]
private lemma s3_a6 {d r : ℕ} {s T : ℝ} (hs : (d : ℝ) / 2 < s) {y : ℕ → s3_f d} (v : ∀ K, s3_h
 (y K)) (z : ∀ b ≤ r, ∃ t > 0, ∀ K, ∀ c ∈ s3_a T, C _ s (s3_c b (y K) c) ≤ t) :∃t>0,∀K,∀c∈s3_a T,C _
 s (s3_c r (fun u a=>y K u a^3) c)<=t:=by
 obtain⟨X,hA,Y⟩:=s1_sobolev_algebra (d:=d) hs;
  let l:=fun b (f:ℕ->s3_f d)=>∃t>0,∀K,∀c∈s3_a T,C _ s (s3_c b (f K) c)<=t;have O b (o:s3_f d):s3_c b
  (s3_c 1 o)=s3_c (b+1) o:=by
  induction b with | zero=>rfl | succ _ e=>exact s3_n (fun m c x=>deriv (m · x) c) e
 have W {i}:∀{f g},(∀K,s3_h (f K))->(∀K,s3_h (g K))->(∀b≤ i,l b f)->(∀b≤ i,l b g)->l i (fun K u a=>f
  K u a*g K u a):=by induction i with
  | zero=>exact fun k j p m=>let⟨H,Z,E⟩:=p 0 le_rfl;let⟨F,_,D⟩:=m 0 le_rfl;⟨X*(H*F),by
    positivity,fun K c q=>(N (Y _ _ (G (s3_I (k K).1 c)) (G (s3_I (j K).1 c)) (s3_g (k K) c s) (s3_g
    (j K) c s)).2 (mul_assoc _ _ _)).trans (s3_l (mul_le_mul (E K c q) (D K c q) (s3_E _ _) Z.le)
    hA.le)⟩
  | succ i U=>
   intro f g k j p m;have S {J I:s3_f d} (x:s3_h J) (a:s3_h I):s3_h fun u n=>J u n*I u n:=⟨x.1.mul
    a.1,fun u n h=>congrArg₂ (·*·) (x.2 u n h) (a.2 u n h)⟩;have P {o} (e:∀b≤ i+1,l b o) b (h:b<=
    i):l b fun K=>s3_c 1 (o K):=(by simpa[l,O b]using e (b+1) (Nat.succ_le_succ h));obtain⟨H,_,E⟩:=U
    (fun K=>(s3_e 1 (k K)).1) j (P p) fun b e=>m b (C9 e);obtain⟨F,_,D⟩:=U k (fun K=>(s3_e 1 (j
    K)).1) (fun b e=>p b (C9 e)) (P m);refine⟨H+F,by positivity,fun K c q=> ?_⟩
   let B:=fun u a=>s3_c 1 (f K) u a*g K u a;let A:=fun u a=>f K u a*s3_c 1 (g K) u a;have R:=S (s3_e
    1 (k K)).1 (j K);have Q:=S (k K) (s3_e 1 (j K)).1;have it h:s3_c h (fun u a=>B u a+A u a)=fun u
    a=>s3_c h B u a+s3_c h A u a:=by induction h with
    | zero=>rfl
    | succ h e=>ext u a;change deriv _ u=_;rw[e];exact M (((s3_e h R).2 u a).add ((s3_e h Q).2 u a))
   rw[<-O i,show s3_c 1 (fun u a=>f K u a*g K u a)=fun u a=>B u a+A u a from funext fun u=>funext
    fun a=>M (((s3_e 0 (k K)).2 u a).mul ((s3_e 0 (j K)).2 u a)),it i];exact(B6 (s3_g (s3_e i R).1 c
    s) (s3_g (s3_e i Q).1 c s)).2.trans (add_le_add (E K c q) (D K c q))
 simpa only[l,pow_succ,sq]using W (fun K=>s3_B 2 (v K)) v (fun b V=>by
  simpa only[l,sq]using W v v (fun w e=>z w (e.trans V)) fun w e=>z w (e.trans V)) z
private lemma s3_bb {d : ℕ} (R : 1 ≤ d) {g n : ℝ} (S : (d : ℝ) / 3 ≤ g) (T : 0 ≤ n) :∃O≥0,∀{u:s3_f
 d},s3_h u->∀c,C _ g (u c)<=n->C _ 1 (fun o=>u c o^3)^2<=O*(1+C _ (1+g) (u c)^2):=by
 obtain⟨K,p,B⟩:=Cj d R g S;refine⟨(1+9*d)*K^6*n^4,by positivity,fun{u} v c V=> ?_⟩
 let h:=fun o=>u c o^3;have i:=s3_B 3 v;have Q:=s3_I v.1 c;set j:=K^6*n^4*C _ (1+g) (u c)^2;have z {
  f} (fs:s3_h (d:=d) f) a e:‖A (s3_A a (f c)) e‖^2=(2*w*e a)^2*‖A (f c) e‖^2:=by
   erw[Bm (fs.2 c) ((s3_I fs.1 c).of_le (by simp)) a e];simp[A3,s3_1 Cx,mul_pow]
 have y {f} (fs:s3_h (d:=d) f):Summable fun e=>‖A (f c) e‖^2:=(by simpa using(s3_g fs c 0).2.2);have
  s:=fun a=>y (s3_Z a i);have r:=B _ (s3_g v c g);have D {f} (fs:s3_h f) (I:C _ g (f c)<=C _ (1+g) (
  u c)):(s3_d fun x=>u c x^4*f c x^2)<=j:=
  let q:=B _ (s3_g fs c g);(N (s3_aG (s3_m p.le T) r.1 q.1 (r.2.trans (s3_l V p.le)) (q.2.trans (
   s3_l I p.le))).2) (by dsimp only[j];ring)
 have W:=P (s3_ay (s3_g i c 0).2.1) (P (b (J _ fun _=>by ring)) (D v (Ar (s3_ah zero_le_one) (s3_g v
  c (1+g))).2))
 have U:∀a,C _ 0 (s3_A a h)^2<=9*j:=fun a=>by
  rw[s3_ay (s3_g (s3_Z a i) c 0).2.1,show(fun x=>s3_A a h x^2)=fun x=>9*(u c x^4*s3_A a (u c)
   x^2)from funext fun x=>by
    have E:=(Q.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt (x a) (s3_aL x a (x a));dsimp
     only[s3_A,t,h];erw[(M (E.pow 3))];rw[<-(M E)];dsimp only[t];rw[Bu];ring,
   s3_d,m]
  exact s3_l (D (s3_Z a v)<| Real.sqrt_le_sqrt<| (s3_g (s3_Z a v) c g).2.2.tsum_le_tsum (fun e=>by
   rw[z v a e,mul_pow,mul_add,mul_one,add_comm (2:ℝ),Ad (s3_N e),Az,s3_aw,mul_assoc (F e^(2*g))];
    exact s3_l (s3_D (H (s3_l (Bz (fun G _=>s3_b (e G:ℝ)) (Bg a)) (s3_b _)) (lt_add_one _).le) (s3_b
    _)) (s3_w _ e))
   (s3_g v c (1+g)).2.2) (by positivity)
 rw[show C _ 1 h^2=C _ 0 h^2+∑ a,C _ 0 (s3_A a h)^2 by
  simp only[s3_Y,mul_one,mul_zero,Az,Bd,one_mul,s3_aw];rw[<-Dq fun a _=>s a,<-(y i).tsum_add (
   summable_sum fun a _=>s a)];exact tsum_congr fun e=>by simp_rw[z i _ e,mul_pow,<-Bf,<-k];ring]
 exact(add_le_add W (N (An fun a (_:a∈l)=>U a) (by simp;ring:_=9*(d:ℝ)*j))).trans (by
  dsimp only[j];linarith[show 0<=(1+9*(d:ℝ))*K^6*n^4 by positivity])
private lemma s3_bc :∀{d} (m:ℕ->s3_i d->ℝ->ℂ),(∀r b c,s3_s (m r b) (m (r+1) b c) c)->(∀r k:ℕ,∀T>0,
 ∃J>0,∀c∈s3_a T,∀b,‖m r b c‖<=J*F b^(-((k+d+1:ℕ):ℝ)))->(∀r b c,m r (-b) c=s3_q (m r b c))->∃u:ℕ->
 s3_f d,s3_h (u 0)/\(∀r c x,s3_s (u r · x) (u (r+1) c x) c)/\∀r c x,(u r c x=∑' b,(m r b c*E b
  x).re)/\∀b,A (u r c) b=m r b c:=fun{d} m cd cb sy=>by
 have pd {f:(Fin (d+1)->ℝ)->ℝ} {g:Fin (d+1)->(Fin (d+1)->ℝ)->ℝ} {x} (gc:∀a,ContinuousAt (g a) x) (
  gd:∀a q,s3_s (f∘U q a) (g a q) (q a)):HasFDerivAt f (∑ a,g a x•C6 (R:=ℝ) (φ:=fun _=>ℝ) a) x:=
  hasFDerivAt_iff_isLittleO_nhds_zero.2<| Asymptotics.isLittleO_iff.2 fun a0 he=>by
   set r:=a0/(d+2);choose o po ho using fun a=>Metric.continuousAt_iff.1 (gc a) r (by positivity)
   filter_upwards[iInter_mem.2 fun a=>Metric.ball_mem_nhds (0:Fin (d+1)->ℝ) (po a)]with h hh
   let j:ℕ->Fin (d+1)->ℝ:=fun k e=>if e.1<k then x e+h e else x e;have mv (a:Fin (d+1)): |f (j (a+
    1))-f (j a)-h a*g a x|<=r*‖h‖:=by
    rw[show j a=U (j a) a (x a) by ext e;by_cases m:e=a<;>simp[j,m],
     show j (a+1)=U (j a) a (x a+h a) by
      ext e;by_cases m:e=a;· simp[j,m]
      have:=Fin.val_ne_of_ne m;simp only[j,update_of_ne m];split_ifs<;>[rfl;omega;omega;rfl]]
    have V:=B3 (f:=fun s=>f (U (j a) a s)-s*g a x) (C:=r) (s:=uIcc (x a) (x a+h a)) (fun s _=>Z ((
     show s3_s _ _ s by simpa[t]using gd a (U (j a) a s)).sub (Ai (hasDerivAt_id s) _))) (fun s ks=>
     by
      simpa only[one_mul,Q,<-Be]using(ho a
      (X (P (dist_eq_norm (U (j a) a s) x)<| (pi_norm_le_iff_of_nonneg (s3_y h)).2 fun e=>if m:e=a
       then by
       subst m;have hi: |h e|<=‖h‖:=Q (h e)▸norm_le_pi_norm h e
       rcases mem_uIcc.1 ks with⟨_,_⟩ | ⟨_,_⟩<;>
        simpa[Q,abs_le]using⟨by
         linarith[hi,neg_le_abs (h e),s3_y h],by linarith[hi,s3_U (h e),s3_y h]⟩
       else by simp only[Ag,update_of_ne m,j];split_ifs<;>[simpa using norm_le_pi_norm h e;simp])
       (by simpa using mem_iInter.1 hh a))).le) (convex_uIcc _ _) left_mem_uIcc right_mem_uIcc
    exact(P (s3_n abs (by ring):_=|f (U (j a) a (x a+h a))-(x a+h a)*g a x-(f (U (j a) a (x a))-x
     a*g a x)|) (by simpa[Q]using V)).trans (s3_l (Q _▸norm_le_pi_norm h a) (by positivity))
   rw[show f (x+h)-f x=∑ a:Fin (d+1),(f (j (a+1))-f (j a)) by
    simpa[show j (d+1)=x+h from funext fun e=>if_pos e.2,show j 0=x from rfl]using (D ((
     Finset.sum_fin_eq_sum_range fun k=>f (j (k+1))-f (j k)).trans ((W rfl fun _ G=>dif_pos (
      Finset.mem_range.1 G)).trans (D0 (f∘j) (d+1)))))]
   simpa[Q,mul_comm (g _ x),<-Finset.sum_sub_distrib]using (H (Cz _ _) (An fun a _=>mv a)).trans (by
      simp only[Finset.sum_const,Finset.card_fin,nsmul_eq_mul];push_cast;nlinarith[mul_div_cancel₀
       a0 (show(d+2:ℝ)≠0 by positivity),s3_y h,(by positivity:0<r)])
 let I (i:ℕ->s3_i d->ℝ->ℂ):=(∀r b c,s3_s (i r b) (i (r+1) b c) c)/\∀r k:ℕ,∀T>0,∃J>0,∀c∈s3_a T,∀b,‖i
  r b c‖<=J*F b^(-((k+d+1:ℕ):ℝ));
  let v (i:ℕ->s3_i d->ℝ->ℂ) (p:ℝ×(s3_K d)):=∑' b,(i 0 b p.1*E b p.2).re;let S (a:Fin d) (i:ℕ->s3_i
  d->ℝ->ℂ) r b c:=(2*w*D6*b a:ℂ)*i r b c;have sr a {i} (ha:I i):I (S a i):=⟨fun r b c=>(ha.1 r b
  c).const_mul _,fun r k T p=>
  let⟨J,V,n⟩:=ha.2 r (k+1) T p;⟨J,V,fun c M b=>N (P (norm_mul _ _) (H (s3_D (B0<| show _<=(2*w)^2*(∑
   e,(b e:ℝ)^2)+1 by
    simp[A3,s3_1 Cx,mul_pow]
    linarith[s3_l (Bz (fun e _=>s3_b (b e:ℝ)) (Bg a)) (s3_b (2*w))])
   (s3_y _)) (s3_l (n c M b) (s3_N b).le)))
   (by
    rw[show A2 _=F b from rfl,mul_left_comm,mul_comm (F b),<-Real.rpow_add_one (s3_N b).ne'];exact
     s3_n (fun r=>J*F b^r) (by push_cast;ring))⟩⟩
 have O {i} (ha:I i) c:∃B,Summable B/\∀s∈s3_a (|c|+1),∀b,‖i 0 b s‖<=B b:=
  let⟨J,_,n⟩:=ha.2 0 0 _ (s3_M c).1;⟨_,(Bn (lt_add_one _)).mul_left J,fun s k b=>by
   simpa using n s k b⟩
 have Uc {i} (ha:I i):s3_x (v i):=s3_aT _ (fun b=>s3_aq (ha.1 0 b)) (O ha);
  let z:=(Fin.consEquivL ℝ fun _:Fin (d+1)=>ℝ).symm;have rb {j:ℂ} {n} {b:s3_i d} {x} (h:‖j‖<=n): |(
  j*E b x).re|<=n:=(H (Ap _)) (by simpa[Aa]using h);have Y {i} (h:I i):I fun r=>i (r+1):=⟨fun r=>h.1
  (r+1),fun r=>h.2 (r+1)⟩;have Ud {i} (ha:I i) p:HasFDerivAt (v i) (v (fun r=>i (r+1)) p• .fst ℝ ℝ
  _+∑ a,v (S a i) p•(C6 (R:=ℝ) (φ:=fun _=>ℝ) a).comp (.snd ℝ ℝ _)) p:=
  have gs c x:Summable fun b=>(i 0 b c*E b x).re:=
   let⟨_,K,n⟩:=O ha c;Cc (A7 (fun _=>s3_z _) (fun b=>rb (n c (s3_C c) b)) K)
  ((pd (f:=v i∘z) (g:=Fin.cases (v (fun r=>i (r+1))∘z) fun e=>v (S e i)∘z) (x:=z.symm p) (Fin.cases
   (Aj ((Uc (Y ha)).comp z.continuous)) fun e=>Aj ((Uc (sr e ha)).comp z.continuous)) fun a q=>by
    cases a using Fin.cases with
    | zero=>
     obtain⟨_,K,n⟩:=O (Y ha) (q 0);simpa[v,z,t,Fin.update_cons_zero]using s3_aJ K (gs · (Fin.tail
      q)) (fun s b=>(Af A4).comp_hasDerivAt s (Ai (ha.1 0 b s) _)) fun s k b=>rb (n s k b)
    | succ e=>
     obtain⟨_,K,n⟩:=O (sr e ha) (q 0);set x:=Fin.tail q;have dt:s3_s _ _ (q e.succ):=s3_aJ K (fun
      r=>gs (q 0) (U x e r)) (fun r b=>Ah ((Af A4).comp_hasDerivAt r ((((Cd fun M (_:M∈l)=>((Af
      C4).comp_hasDerivAt r (hasDerivAt_pi.1 (s3_aL x e r) M)).const_mul (b M:ℂ)).const_mul
       _).cexp).const_mul _)) (by simp[S,E,Pi.single_apply,y,D3];ring)) fun _ _ b=>rb (n (q 0) (s3_C
      _) b)
     have ey:q e.succ=x e:=rfl;rw[ey,Bu,<-ey]at dt;simpa[v,z,t,x,update_of_ne (Ne.symm (
      Fin.succ_ne_zero _))]using dt).comp
   p z.symm.hasFDerivAt).congr_fderiv (Dl fun _=>by simp[z,Fin.sum_univ_succ])
 have Um (k:ℕ):∀{i},I i->ContDiff ℝ k (v i):=by induction k with
  | zero=>exact fun h=>contDiff_zero.2 (Uc h)
  | succ _ ih=>exact fun h=>contDiff_succ_iff_fderiv.2 ⟨fun p=>(Ud h p).differentiableAt,by
   simp,(funext fun p=>(Ud h p).fderiv)▸((ih (Y h)).smul contDiff_const).add (.sum fun a _=>(ih (sr
    a h)).smul contDiff_const)⟩
 have a1 r:I fun G=>m (r+G):=⟨fun G b c=>by simpa only[Dg]using cd (r+G) b c,fun G=>cb (r+G)⟩;exact⟨
  fun r c x=>v (fun G=>m (r+G)) (c,x),⟨contDiff_infty.2 fun k=>Um k ⟨cd,cb⟩,fun _ _ _=>tsum_congr
  fun _=>by simp[B7]⟩,fun r c x=>by
   simpa[t,Dg,Nat.add_comm 1]using
   (Ud (a1 r) (c,x)).comp_hasDerivAt c ((hasDerivAt_id c).prodMk (hasDerivAt_const c x)),
  fun r c _=>⟨rfl,let⟨_,K,n⟩:=O (a1 r) c;Cf _ (sy r · c) (A7 (fun _=>s3_y _) (n c (s3_C c)) K)⟩⟩
private lemma s3_bd {d : ℕ} (hd : 1 ≤ d) {n : ℝ} (hb : (d : ℝ) / 3 ≤ n) (Y : 0 < n)
 {u v : s3_f d} (sm : s3_6 n u) (hv : s3_6 n v)
 (h0 : ∀ f, v 0 f = u 0 f ∧ deriv (v · f) 0 = deriv (u · f) 0) : v = u := by
 funext c x;refine sub_eq_zero.1 ?_;have z:=sm.1
 have pT:=(s3_M c).1;have ws:=s3_aa hv.1 z;have rm {a2} (hw:s3_h a2) (h:∀f,a2 0 f=u 0 f/\deriv (
  a2 · f) 0=deriv (u · f) 0):s3_ai n _ _:=
  let U:=s3_aa hw z;⟨s3_J (s3_ac n U),J _ fun f=>sub_eq_zero.2 (h f).1,_,s3_J (s3_ac 0 (s3_e 1
   U).1),s3_ab _ (s3_e 1 U).1,J _ fun f=>(M (((s3_e 0 hw).2 0 f).sub ((s3_e 0 z).2 0 f))).trans (
    sub_eq_zero.2 (h f).2),fun _=>s3_a3 pT U⟩
 exact Bl (ws.2 c) (G (s3_I ws.1 c)) (fun b=>by
  simpa[A]using
  s3_aA (v:=0) ((s3_a1 hd hb pT (G z.1) (fun s _=>z.2 s) (s3_aO Y.le pT hv) (s3_aO Y.le pT sm) (rm
   hv.1 h0) (rm z fun _=>⟨rfl,rfl⟩) c (s3_C c)).mono fun _=>sub_eq_zero.2) b) x
private lemma s3_a7 {d : ℕ} (hd : 1 ≤ d) (b7 : d ≤ 3) {n : ℝ} (hb : (d : ℝ) / 3 ≤ n) (t : Finset
 (s3_i d)) (hF : ∀ b ∈ t, -b ∈ t) (p0 q0 : s3_ag d) (a4 : ∀ b ∈ t, p0 (-b) = s3_q (p0 b) ∧ q0
 (-b) = s3_q (q0 b)) :∃u:s3_f d,s3_6 n u/\(∀x,u 0 x=(∑ b∈t,(p0 b*E b x).re)/\deriv (u · x) 0=∑ b∈t,(
  q0 b*E b x).re)/\∀v,s3_6 n v->(∀x,v 0 x=(∑ b∈t,(p0 b*E b x).re)/\deriv (v · x) 0=∑ b∈t,(q0 b*E b
   x).re)->v=u:=by
 have Y:0<n:=lt_of_lt_of_le (div_pos (Nat.cast_pos.2 hd) (by norm_num)) hb;obtain⟨Kz,b9⟩:=s3_af.2.2
  t;let P0:=fun b=>if b∈t then p0 b else 0;let Q0:=fun b=>if b∈t then q0 b else 0;have fs {K} (
  g:s3_i d->ℝ) (U:∀b∉t,g b=0):=(D (Finset.sum_subset (b9.trans (s3_af.2.1 (C8 Kz K))) fun _ _=>U _))
 choose o q a0 a5 c4 using fun K=>s3_ba (K:=K+Kz) Y.le P0 Q0 fun b=>by
  by_cases m:b∈t<;>simp[P0,Q0,show -b∈t<->b∈t from⟨fun e=>neg_neg b▸hF _ e,hF b⟩,m,a4]
 have ig {K} (l:s3_ag d) (x):=(fs (K:=K) (fun b=>((if b∈t then l b else 0)*E b x).re) fun b m=>by
  simp[m]).trans (W rfl fun b m=>by rw[if_pos m]);have a1 K x:=A0 ((a0 K x).1.trans (ig p0 x)) ((a0
  K x).2.trans (ig q0 x));have u0 K:=A0 (funext fun x=>(a1 K x).1.trans (D (a1 0 x).1)) (funext
  fun x=>(a1 K x).2.trans (D (a1 0 x).2));let u3 K c f:=o K c f^3
 have bb K c:=B0<| N (c4 K c)<| by
  rw[(u0 K).1,fs (fun b=>‖Q0 b‖^2+s3_j n b*‖P0 b‖^2) fun b m=>by simp[P0,Q0,m]]
 obtain⟨c7,b5,c1⟩:=s3_bb hd hb ((s3_E _ _).trans (bb 0 0));have a8 {s B T:ℝ} (hT:0<T) (hB:0<=B) (
  V:∀K,∀c∈s3_a T,C _ s (u3 K c)^2<=B*(1+C _ (s+n) (o K c)^2)):∃k>0,∀K,∀c∈s3_a T,C _ (s+n) (o K c)<=
  k/\C _ s (s3_c 1 (o K) c)<=k:=by
  set k:=2^n*(2*(C _ (s+n) (o 0 0)^2+C _ s (s3_c 1 (o 0) 0)^2)+B*T)*Ba (2^n*(B+2)*T)+1;refine⟨k,by
   positivity,fun K c ht=> ?_⟩
  have m:=s3_aN Y.le hT.le hB hB (s3_J (s3_ac _ (q K))) (s3_J (s3_ac s (s3_e 1 (q K)).1)) (fun b r
   _=>⟨Z (s3_X (q K) b r),((a5 K r b).trans (sub_eq_add_neg _ _))▸(Z (s3_X (s3_e 1 (q K)).1 b r))⟩)
    (fun r e sF=>(H (An fun b _=>s3_l (by rw[norm_neg];split_ifs<;>simp) (s3_w _ b)) (s3_ak (s3_g (
     s3_B 3 (q K)) r s).2.2 sF)).trans ((V K r e).trans (by
      nlinarith[s3_b (C _ s (s3_c 1 (o K) r))]))) ht
  rw[(u0 K).1,(u0 K).2]at m;have:1<=k:=s3_ah (by positivity);exact⟨s3_ap (by positivity) (by
   nlinarith[s3_b (C _ s (s3_c 1 (o K) c))]),s3_ap (by positivity) (by
    nlinarith[s3_b (C _ (s+n) (o K c))])⟩
 have a9 (j:ℕ):∀T>0,∃k>0,∀K,∀c∈s3_a T,C _ (1+(j+1)*n) (o K c)<=k/\C _ (1+j*n) (s3_c 1 (o K) c)<=k:=
  by
  induction j with
  | zero=>exact fun T p=>by simpa using a8 p b5 fun K c _=>c1 (q K) c (bb K c)
  | succ j ih=>
   intro T p;obtain⟨Mm,b6,c6⟩:=ih T p;obtain⟨M3,_,b3⟩:=s3_a6 (r:=0) (s:=1+(j+1)*n) (T:=T) (by
    linarith[show(d:ℝ)<=3 by exact_mod_cast b7,s3_m j.cast_nonneg Y.le]) q fun a6 m=>⟨Mm,b6,fun K c
    e=>Nat.le_zero.1 m▸(c6 K c e).1⟩;obtain⟨k,l,m⟩:=a8 (B:=M3^2) p (s3_b _) fun K c e=>(H (s3_R (
    s3_E _ _) (b3 K c e) 2)) (by nlinarith[s3_b (M3*C _ (1+(j+1)*n+n) (o K c))]);exact⟨k,l,fun K c
    e=>by simpa[Nat.cast_succ,add_mul,one_mul,add_assoc]using m K c e⟩
 have c2:∀K r c b,A (s3_c (r+2) (o K) c) b= -((s3_j n b:ℂ)*A (s3_c r (o K) c) b)-(if b∈s3_T (K+
  Kz)then 1 else 0)*A (s3_c r (u3 K) c) b:=fun K r=>by induction r with
  | zero=>exact fun c b=>by change A (s3_c 2 (o K) c) b=_;rw[a5 K c b];split_ifs<;>simp[u3,s3_c]
  | succ r ih=>exact fun c b=>(D (M (s3_X (s3_e (r+2) (q K)).1 b c))).trans ((s3_n (deriv · c) (
    funext (ih · b))).trans (M (((s3_X (s3_e r (q K)).1 b c).const_mul _).neg.sub ((s3_X (s3_e r (
   s3_B 3 (q K))).1 b c).const_mul _))))
 have ha r:∀(s:ℝ),∀T>0,∃k>0,∀K,∀c∈s3_a T,C _ s (s3_c r (o K) c)<=k:=by
  induction r using Nat.strong_induction_on with | h r ih=>
   intro s0 T p;set j:=⌈|s0|/n⌉₊;have bs:s0<=1+j*n:=by
    linarith[(div_le_iff₀ Y).1 (Nat.le_ceil (|s0|/n)),s3_U s0]
   match r with
   | 0=>exact let⟨k,l,m⟩:=a9 j T p;⟨k,l,fun K c e=>(Ar (by linarith) (s3_g (q K) c _)).2.trans (m K
     c e).1⟩
   | 1=>exact let⟨k,l,m⟩:=a9 j T p;⟨k,l,fun K c e=>(Ar bs (s3_g (s3_e 1 (q K)).1 c _)).2.trans (m K
     c e).2⟩
   | r+2=>
    set s:=max s0 (d/2+1);obtain⟨Ma,_,b1⟩:=ih r (by omega) (s+2*n) T p;obtain⟨Mb,_,b2⟩:=s3_a6 (r:=r)
     ((lt_add_of_pos_right _ one_pos).trans_le (s3_G _ _)) q fun R hi=>ih R (by omega) s T p
    refine⟨2*(Ma+Mb),by
     positivity,fun K c e=>(Ar (s3_F _ _) (s3_g (s3_e (r+2) (q K)).1 c s)).2.trans (s3_ap (by
      positivity) (P s3_Y ?_))⟩
    have sr:=(s3_g (s3_e r (q K)).1 c (s+2*n)).2.2;have s3:=(s3_g (s3_e r (s3_B 3 (q K))).1 c s).2.2
    refine((s3_g (s3_e (r+2) (q K)).1 c s).2.2.tsum_le_tsum (fun b=> ?_) ((sr.add s3).mul_left
     2)).trans (by
      simp only[tsum_mul_left,sr.tsum_add s3,<-s3_Y];nlinarith[b1 K c e,b2 K c e,s3_E (s+2*n) (s3_c
       r (o K) c),s3_E s (s3_c r (u3 K) c)])
    have h1:=(c2 K r c b▸norm_sub_le _ _).trans (add_le_add (show _<=F b^(2*n)*‖A (s3_c r (o K) c)
     b‖ by
     simpa[A3,s3_1 (s3_W n b)]using s3_D (s3_3 Y.le b).1 (s3_y _))
     (show _<=‖A (s3_c r (u3 K) c) b‖ by split_ifs<;>simp))
    refine(N (s3_l (show _<=2*((F b^(2*n)*‖A (s3_c r (o K) c) b‖)^2+‖A (s3_c r (u3 K) c) b‖^2) by
      nlinarith[s3_R (s3_y _) h1 2,s3_b (F b^(2*n)*‖A (s3_c r (o K) c) b‖-‖A (s3_c r (u3 K) c)
       b‖)]) (s3_w _ b))) ?_
    rw[mul_pow,s3_aE,mul_left_comm _ (2:ℝ),mul_add,<-mul_assoc,<-Ad (s3_N b),<-mul_add]
 let w K r b c:=A (s3_c r (o K) c) b;have dk K r b:=s3_X (s3_e r (q K)).1 b;have V r (s T:ℝ) (
  p:0<T):∃k>0,∀K,∀c∈s3_a T,∀b,‖w K r b c‖<=k*F b^(-s):=
  let⟨k,l,m⟩:=ha r s T p;⟨k,l,fun K c e b=>by
   have U:=s3_D (nonneg_le_nonneg_of_sq_le_sq l.le<| by
    simpa[<-sq,<-s3_aE,<-mul_pow]using
    (H (s3_ak (s3_g (s3_e r (q K)).1 c s).2.2 {b})) (s3_R (s3_E s _) (m K c e) 2)) (s3_w (-s) b)
   rwa[mul_right_comm,<-Ad (s3_N b),add_neg_cancel,Bd,one_mul]at U⟩
 choose Mq _ c5 using fun R:ℕ×s3_i d×ℚ=>V R.1 0 _ (s3_M R.2.2).1;obtain⟨_,_,p,hp,hz⟩:=(
  isCompact_univ_pi fun R=>isCompact_closedBall (0:ℂ) (Mq R)).tendsto_subseq fun K R _=>by
   simpa using c5 R K _ (s3_C _) R.2.1
 have kl r b {T k} (S:∀K,∀s∈s3_a T,∀j,‖w K (r+1) j s‖<=k*F j^(-(0:ℝ))) {c s} (ht:c∈s3_a T) (
  hs:s∈s3_a T) e:=Q (s-c)▸B3 (C:=k) (fun l _=>Z (dk (p e) r b l)) (fun l O=>by
   simpa[w,s3_c]using S (p e) l O b) (convex_Icc _ _) ht hs
 choose a3 I using fun r b c=>cauchySeq_tendsto_of_complete<| Db.2 fun a7 he=>by
  obtain⟨k,pM,S⟩:=V (r+1) 0 (|c|+2) (by positivity);obtain⟨l,lq,uq⟩:=exists_rat_btwn (
   lt_add_of_pos_right c (lt_min one_pos (div_pos he (by positivity:0<3*k))));have su:=
   sub_lt_iff_lt_add'.2 uq;have d1:=su.trans_le (min_le_left _ _);have tI:c∈s3_a (|c|+2):=abs_le.1 (
   by linarith);have lp e:=X (kl r b S (s:=l) tI ⟨by linarith[neg_le_abs c],by linarith[s3_U c]⟩ e)
   (show _<a7/3 by
    rw[abs_of_pos (sub_pos.2 lq)];nlinarith[(lt_div_iff₀' (by positivity:0<3*k)).1 (su.trans_le (
    min_le_right _ _))])
  obtain⟨b4,hN⟩:=Db.1 (tendsto_pi_nhds.1 hz (r,b,l)).cauchySeq (a7/3) (by positivity);exact⟨b4,fun e
   b0 O j=>X (dist_triangle4 (w (p e) r b c) (w (p e) r b l) (w (p O) r b l) (w (p O) r b c)) (by
    rw[dist_comm (w (p e) r b c),dist_eq_norm,dist_eq_norm,dist_eq_norm];linarith[lp e,lp O,
     dist_eq_norm (w (p e) r b l) (w (p O) r b l)▸hN e b0 O j])⟩
 have cc r b:s3_x (a3 r b):=continuous_iff_continuousAt.2 fun c=>by
  obtain⟨k,_,S⟩:=V (r+1) 0 _ (s3_M c).1
  exact tendsto_iff_norm_sub_tendsto_zero.2<| squeeze_zero' (i fun _=>
   s3_y _) (Ac (s3_M c).2 fun _ m=>le_of_tendsto ((I r b _).sub (I r b c)).norm (i (kl r b S (s3_C
    c) m))) (by
     simpa using(((continuous_id.sub (continuous_const (y:=c))).abs.const_mul k).continuousAt (x:=
     c)).tendsto)
 obtain⟨u,z,ud,uf⟩:=s3_bc a3 (fun r b c=>by
  have ft s:a3 r b s=a3 r b 0+∫ l in 0..s,a3 (r+1) b l:=by
   obtain⟨k,_,S⟩:=V (r+1) 0 _ (s3_M s).1
   exact tendsto_nhds_unique (I r b s) (((I r b 0).add (Dk (
   a:=0) (fun _=>k) (i fun e=>Aq (s3_aq (dk (p e) (r+1) b))) (i fun e=>J _ fun l hq=>by
     simpa using S (p e) l (Bs ⟨by linarith[s3_z s],by linarith[s3_z s]⟩ (s3_C s) (uIoc_subset_uIcc
      hq)) b)
    intervalIntegrable_const (J _ fun l _=>I (r+1) b l))).congr fun e=>
     (congrArg (_+·) (D9 (fun x _=>dk (p e) r b x)
      ((s3_aq (dk (p e) (r+1) b)).intervalIntegrable 0 s))).trans (add_sub_cancel _ _))
  simpa only[<-funext ft]using(Di ((cc (r+1) b).intervalIntegrable 0 c) ((cc (r+1)
   b).stronglyMeasurableAtFilter _ _) (Aj (cc (r+1) b))).const_add (a3 r b 0))
  (fun r e T l=>by
   obtain⟨k,O,m⟩:=V r (e+d+1:ℕ) T l;exact⟨k,O,fun _ j b=>le_of_tendsto (I r b _).norm (i
   fun a6=>m (p a6) _ j b)⟩)
  fun r b c=>tendsto_nhds_unique (I r (-b) c)<| ((Aj Complex.continuous_conj).tendsto.comp (I r b
   c)).congr fun _=>D (Bj _ b)
 have i0 (r:ℕ) (l:s3_ag d) (hq:∀b∈t,l (-b)=s3_q (l b))
  (he:∀e x,s3_c r (o (p e)) 0 x=∑ b∈t,(l b*E b x).re) (x:s3_K d):
  u r 0 x=∑ b∈t,(l b*E b x).re:=by
  have c0 (b:s3_i d):a3 r b 0=if b∈t then l b else 0:=
   tendsto_nhds_unique (I r b 0) (tendsto_const_nhds.congr fun e=>
    ((s3_n (A · b) (funext (he e))).trans (Bk t hF l hq b)).symm)
  rw[(uf r 0 x).1,tsum_eq_sum (f:=fun b=>(a3 r b 0*E b x).re) (s:=t)
   fun b m=>by rw[c0 b,if_neg m,zero_mul,Complex.zero_re]]
  exact W rfl fun b m=>by rw[c0 b,if_pos m]
 have a0 x:=A0 (i0 0 p0 (fun b m=>(a4 b m).1) (fun e f=>(a1 (p e) f).1) x) ((M (ud 0 0 x)).trans (i0
  1 q0 (fun b m=>(a4 b m).2) (fun e f=>(a1 (p e) f).2) x))
 have sm:s3_6 n (u 0):=⟨z,fun c x=>by
  have fp:=(s3_7 Y.le z).2 c;have p2:=(s3_e 2 z).1;refine Bl (fun f j=>by
   dsimp only[A6,Pi.pow_apply];rw[p2.2 c f j,fp.1 f j,z.2 c f j]) (((G (s3_I p2.1 c)).add
   fp.2.1).add ((G (s3_I z.1 c)).pow 3)) (fun b=> ?_) x
  obtain⟨k,_,S⟩:=V 0 (d+1) _ (s3_M c).1;obtain⟨Kn,b8⟩:=s3_af.2.2 {b};have bs:=(Bn (d:=d) (lt_add_one
   _)).mul_left k;have nb e j:=S (p e) c (s3_C c) j;have rb e j (f:s3_K d):=(N (Ap (w (p e) 0 j c*E
   j f)) (by simp[Aa])).trans (nb e j);have fi e f:=D ((Cg ((q (p e)).2 c) (G (s3_I (q (p e)).1 c))
   (bs.of_nonneg_of_le (fun _=>s3_y _) (nb e)) f).1)
  have c3:B9 (fun e=>A (fun f=>o (p e) c f^3) b) atTop (nhds (A (fun f=>u 0 c f^3) b)):=by
   simp_rw[s3_al];exact Bq (fun _=>(∑' j,k*F j^(-(d+1:ℝ)))^3) (i fun e=>(s3_as (s3_p (s3_B 3 (q (p
    e))) c) _).1) (i fun e=>J _ fun f=>
     let sr:=bs.of_nonneg_of_le (fun _=>s3_z _) (rb e · f)
     by
      simpa only[norm_mul,A3,Q,abs_pow,Aa,mul_one]using
      s3_R (s3_z _) (fi e f▸(P (D (Q _))
      (norm_tsum_le_tsum_norm (by simpa[w,s3_c]using sr))).trans (sr.tsum_le_tsum (rb e · f) bs)) 3)
       (s3_O _).1
    (J _ fun f=>((Aj Bh).tendsto.comp (((uf 0 c f).1▸s3_aP bs (fun j=>(Aj C5).tendsto.comp ((I 0 j
     c).mul_const (E j f))) (i fun e j=>rb e j f)).congr (fi · f) |>.pow 3)).mul_const _)
  trans A (s3_c 2 (u 0) c) b+A (s3_H n (u 0 c)) b+A (fun x=>u 0 c x^3) b
  · exact(A9 ((s3_p p2 c).add fp.2.2.1) (s3_p (s3_B 3 z) c) b).trans
     (congrArg (·+_) (A9 (s3_p p2 c) fp.2.2.1 b))
  rw[fp.2.2.2,show s3_c 2 (u 0) c=u 2 c from funext fun f=>(s3_n (deriv · c) (
   funext fun s=>M (ud 0 s f))).trans (M (ud 1 c f)),(uf 2 c x).2,(uf 0 c x).2];exact
   tendsto_nhds_unique (((I 2 b c).add ((I 0 b c).const_mul _)).add c3) (tendsto_const_nhds.congr'<|
   eventually_atTop.2 ⟨Kn,fun e O=>by
    simp[w,s3_c,a5 (p e) c b,s3_af.2.1 ((O.trans (hp.id_le e)).trans (Nat.le_add_right _ Kz)) (b8 (
    Finset.mem_singleton_self b))];ring⟩)⟩
 exact⟨u 0,sm,a0,fun v hv iv=>s3_bd hd hb Y sm hv fun f=>
  ⟨(iv f).1.trans (D (a0 f).1),(iv f).2.trans (D (a0 f).2)⟩⟩

/-- Global smooth well-posedness and uniqueness of the 3D cubic defocusing nonlinear wave equation
on the torus for Hermitian trigonometric polynomial Cauchy data. -/
theorem cubicWave3D_global_smooth_cauchy
    (F : Finset (Fin 3 → ℤ)) (hF : ∀ n ∈ F, -n ∈ F)
    (a b : (Fin 3 → ℤ) → ℂ)
    (hsym : ∀ n ∈ F, a (-n) = starRingEnd ℂ (a n) ∧ b (-n) = starRingEnd ℂ (b n)) :
    ∃ u : ℝ → (Fin 3 → ℝ) → ℝ,
      IsSmoothCubicWaveSolution u ∧
      (∀ x : Fin 3 → ℝ, u 0 x = (∑ n ∈ F, (a n * Complex.exp
          (2 * (Real.pi : ℂ) * Complex.I * ∑ j : Fin 3, (n j : ℂ) * (x j : ℂ))).re) ∧
        deriv (fun t => u t x) 0 = (∑ n ∈ F, (b n * Complex.exp
          (2 * (Real.pi : ℂ) * Complex.I * ∑ j : Fin 3, (n j : ℂ) * (x j : ℂ))).re)) ∧
      ∀ v : ℝ → (Fin 3 → ℝ) → ℝ, IsSmoothCubicWaveSolution v →
        (∀ x : Fin 3 → ℝ, v 0 x = (∑ n ∈ F, (a n * Complex.exp
          (2 * (Real.pi : ℂ) * Complex.I * ∑ j : Fin 3, (n j : ℂ) * (x j : ℂ))).re) ∧
          deriv (fun t => v t x) 0 = (∑ n ∈ F, (b n * Complex.exp
          (2 * (Real.pi : ℂ) * Complex.I * ∑ j : Fin 3, (n j : ℂ) * (x j : ℂ))).re)) → v = u := by
 have e (w):IsSmoothCubicWaveSolution w<->s3_6 1 w:=⟨fun⟨c,p,d⟩=>⟨⟨c,p⟩,fun t x=>(s3_am ⟨c,p⟩ t
  x).symm▸d t x⟩,fun⟨c,d⟩=>⟨c.1,c.2,fun t x=>s3_am c t x▸d t x⟩⟩;simpa only[e,E]using s3_a7 (by
   norm_num) le_rfl (by norm_num) F hF a b hsym

/-- Global Da Prato and Debussche energy-space remainder limit and distributional uniqueness for
the 3D cubic defocusing nonlinear wave equation on the torus. -/
theorem cubicWave3D_daPrato_debussche_global
    (fSeq uSeq : ℕ → ℝ → (Fin 3 → ℝ) → ℝ) (uLin : ℝ → (Fin 3 → ℝ) → ℝ)
    (hf : ∀ N : ℕ, 1 ≤ N → ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (fSeq N)) ∧
      (∀ t : ℝ, IsPeriodic 3 (fSeq N t)) ∧ ∀ t : ℝ, ∀ x : Fin 3 → ℝ, waveBox (fSeq N) t x = 0)
    (hu : ∀ N : ℕ, 1 ≤ N → IsSmoothCubicWaveSolution (uSeq N) ∧
      ∀ x : Fin 3 → ℝ, uSeq N 0 x = fSeq N 0 x ∧
        deriv (fun t => uSeq N t x) 0 = deriv (fun t => fSeq N t x) 0)
    (hlin_cont : Continuous (Function.uncurry uLin))
    (hlin_per : ∀ t : ℝ, IsPeriodic 3 (uLin t))
    (hconv : ∀ T : ℝ, 0 < T → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ t ∈ Set.Icc (-T) T, ∀ x : Fin 3 → ℝ, |fSeq N t x - uLin t x| < ε) :
    ∃ w : ℝ → (Fin 3 → ℝ) → ℝ,
      IsZeroDataEnergyRemainder w ∧
      IsDistributionalCubicWaveSolution (fun t x => uLin t x + w t x) ∧
      (∀ T : ℝ, 0 < T → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∀ t ∈ Set.Icc (-T) T,
          sobolevNorm 3 1 (fun x => (uSeq N t x - fSeq N t x) - w t x) < ε) ∧
      ∀ u' : ℝ → (Fin 3 → ℝ) → ℝ,
        IsDistributionalCubicWaveSolution u' →
        IsZeroDataEnergyRemainder (fun t x => u' t x - uLin t x) →
        ∀ t : ℝ, ∀ᵐ x ∂MeasureTheory.volume.restrict (UnitCube 3),
          u' t x = uLin t x + w t x := by
 have m {s g}:O 3 s q g<->Cp s g:=(by simp[Cp,O]);have n {T p}:s3_V T p->Cn p:=fun⟨e,_,o,_,k⟩=>⟨e.1,
  e.2,_,o,k⟩;have y {p}:Cn p->∃j,0<j+1/\s3_V (j+1) p:=fun⟨e,h,j,o,k⟩=>⟨j,by
   linarith,⟨e,h⟩,j,o,lt_add_one j,k⟩;obtain⟨w,v,a,b,B,A,o,s,k⟩:=s3_a5 (by norm_num) (by norm_num)
  fSeq uSeq uLin (fun N c=>let⟨e,p,h⟩:=hf N c;⟨⟨e,p⟩,fun t x=>(s3_am ⟨e,p⟩ t x).trans (h t x)⟩) (fun
  N c=>let⟨⟨e,p,h⟩,l⟩:=hu N c;⟨⟨⟨e,p⟩,fun t x=>(s3_am ⟨e,p⟩ t x).symm▸h t x⟩,l⟩) hlin_cont hlin_per
  hconv;exact⟨w,⟨m.1 a,b,v,m.1 B,fun T p=>(o T p).1,A,fun f c=>let⟨_,p,i⟩:=y c;(o _ p).2.1 f i⟩,⟨fun
  t x i=>congrArg₂ (·+·) (hlin_per t x i) ((a.1 t trivial).1 x i),fun T p=>let h:=(o T p).2.2.2;⟨
   h.1,h.2.1⟩,fun f c=>
    let⟨_,p,i⟩:=y c;by simpa only[s3_am i.1]using(o _ p).2.2.2.2.2 f i⟩,
  s,fun u ⟨p,l,h⟩ ⟨e,z,g,d,C,x,D⟩ t=>have r:=(s3_M t).1;k _ r u ⟨fun i _=>p i,(l _ r).1,(l _ r).2,
   fun f c=>by simpa only[s3_am c.1]using h f (n c)⟩ ⟨s3_J (m.2 e),z,g,s3_J (m.2 d),C _ r,x,fun f
    c=>D f (n c)⟩ t (s3_C t)⟩

/-- Global smooth well-posedness and global Da Prato and Debussche stability and distributional
uniqueness for the 1D subcritical cubic defocusing fractional nonlinear wave equation on the circle
for dispersion exponent `1 / 3 ≤ β < 1`. -/
theorem fractionalWave1D_subcritical_global (β : ℝ) (hβ1 : 1 / 3 ≤ β) (hβ2 : β < 1) :
    (∀ (F : Finset (Fin 1 → ℤ)), (∀ n ∈ F, -n ∈ F) →
      ∀ (a b : (Fin 1 → ℤ) → ℂ),
        (∀ n ∈ F, a (-n) = starRingEnd ℂ (a n) ∧ b (-n) = starRingEnd ℂ (b n)) →
      ∃ u : ℝ → (Fin 1 → ℝ) → ℝ, IsSmoothFractionalWaveGlobal β u ∧
        (∀ x : Fin 1 → ℝ, u 0 x = (∑ n ∈ F, (a n * Complex.exp
            (2 * (Real.pi : ℂ) * Complex.I * ∑ j : Fin 1, (n j : ℂ) * (x j : ℂ))).re) ∧
          deriv (fun t => u t x) 0 = (∑ n ∈ F, (b n * Complex.exp
            (2 * (Real.pi : ℂ) * Complex.I * ∑ j : Fin 1, (n j : ℂ) * (x j : ℂ))).re)) ∧
        ∀ v : ℝ → (Fin 1 → ℝ) → ℝ, IsSmoothFractionalWaveGlobal β v →
          (∀ x : Fin 1 → ℝ, v 0 x = (∑ n ∈ F, (a n * Complex.exp
            (2 * (Real.pi : ℂ) * Complex.I * ∑ j : Fin 1, (n j : ℂ) * (x j : ℂ))).re) ∧
            deriv (fun t => v t x) 0 = (∑ n ∈ F, (b n * Complex.exp
            (2 * (Real.pi : ℂ) * Complex.I * ∑ j : Fin 1, (n j : ℂ) * (x j : ℂ))).re)) → v = u) ∧
    (∀ (fSeq uSeq : ℕ → ℝ → (Fin 1 → ℝ) → ℝ) (uLin : ℝ → (Fin 1 → ℝ) → ℝ),
      (∀ N : ℕ, 1 ≤ N → ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (fSeq N)) ∧
        (∀ t : ℝ, IsPeriodic 1 (fSeq N t)) ∧
        ∀ t : ℝ, ∀ x : Fin 1 → ℝ,
          deriv (fun s => deriv (fun r => fSeq N r x) s) t +
            fractionalLaplacian1D β (fSeq N t) x = 0) →
      (∀ N : ℕ, 1 ≤ N → IsSmoothFractionalWaveGlobal β (uSeq N) ∧
        ∀ x : Fin 1 → ℝ, uSeq N 0 x = fSeq N 0 x ∧
          deriv (fun t => uSeq N t x) 0 = deriv (fun t => fSeq N t x) 0) →
      Continuous (Function.uncurry uLin) →
      (∀ t : ℝ, IsPeriodic 1 (uLin t)) →
      (∀ T : ℝ, 0 < T → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        ∀ t ∈ Set.Icc (-T) T, ∀ x : Fin 1 → ℝ, |fSeq N t x - uLin t x| < ε) →
      ∃ w : ℝ → (Fin 1 → ℝ) → ℝ,
        IsContinuousInSobolevOn 1 β Set.univ w ∧
        (∀ T : ℝ, 0 < T → IsZeroDataFractionalRemainderOn β T w ∧
          IsDistributionalFractionalWaveOn β T (fun t x => uLin t x + w t x)) ∧
        (∀ T : ℝ, 0 < T → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
          ∀ t ∈ Set.Icc (-T) T,
            sobolevNorm 1 β (fun x => (uSeq N t x - fSeq N t x) - w t x) < ε) ∧
        ∀ T : ℝ, 0 < T → ∀ u' : ℝ → (Fin 1 → ℝ) → ℝ,
          IsDistributionalFractionalWaveOn β T u' →
          IsZeroDataFractionalRemainderOn β T (fun t x => u' t x - uLin t x) →
          ∀ t ∈ Set.Icc (-T) T, ∀ᵐ x ∂MeasureTheory.volume.restrict (UnitCube 1),
            u' t x = uLin t x + w t x) := by
 let _:=hβ2;have e (v x):s3_H (d:=1) β v x=fractionalLaplacian1D β v x:=tsum_congr fun _=>by
  simp[E,mul_assoc]
 have i {w}:Ck β w<->s3_6 (d:=1) β w:=(by simp[Ck,s3_6,s3_v,e,and_assoc]);have k {T w}:s3_2 (d:=1) β
  T w<->Cl β T w:=by simp only[s3_2,Cl,Co,s3_V,s3_v,e,and_assoc];rfl
 have j {T w}:s3_ai (d:=1) β T w<->Cm β T w:=by simp[s3_ai,Cm,Co,s3_V,and_assoc]
 exact⟨fun F f a b c=>by
  simpa only[i,E]using
   s3_a7 le_rfl (by norm_num) (by simpa using hβ1) F f a b c,fun f u t g B C n y=>
  let⟨w,v,h,q,o,A,z,s,l⟩:=s3_a5 le_rfl (by simpa using hβ1) f u t (fun N c=>by
   simpa only[s3_v,e,and_assoc]using g N c) (fun N c=>by simpa only[i]using B N c) C n y;⟨w,h,fun T
   p=>let a:=z T p;⟨j.1 ⟨s3_J h,q,v,s3_J o,a.1,A,a.2.1⟩,k.1 a.2.2⟩,s,fun T p m d r=>l T p m (k.2 d)
   (j.2 r)⟩⟩
end

noncomputable section
open Arxiv260405938 renaming fourierCoeff->H,japaneseBracket->O,s1_expMode->Q,fractionalFreq->V,
 fractionalLaplacian1D->Af,s1_holderNorm_controls->Aj,s1_fourierCoeff_sub->Aq,s1_sobolev_sub->Aw,
 fractionalSinePropagator->A7,s1_expMode_norm->A8,s1_holder_add->A9,s1_periodic_parseval->AC,
 IsSmoothFractionalWaveOn->AI,s1_holderNorm_le_of_bounds->AM,s1_fourierCoeff_norm_le->AN,
 s1_sobolev_mono->AO,IsDistributionalFractionalWaveOn->AV,s1_expMode_periodic->AX,
 IsZeroDataFractionalRemainderOn->Bi,s1_unitCube_measurableSet->Bj,s1_japaneseBracket_one_le->Bk,
 s1_fourierCoeff_add->Bm,s1_fourier_inversion->BB,sobolevNorm->BM,
 s1_fourierCoeff_hermitian_finset->BW,s1_fourierCoeff_neg->Cj,s1_sobolev_add->Co,s1_holder_neg->Cr,
 s1_fourierCoeff_eq_zero_of_cont->C6,s1_fourierCoeff_hermitian_tsum->C8,IsSmoothCompactTest1DOn->CF,
 holder_embeds_sobolev->CM,s1_fourierCoeff_smul->CQ,s1_expMode_add_mode->CR
open Real renaming pi->X,norm_eq_abs->Ad,sin->Ae,sqrt->Ag,cos->Ao,sqrt_nonneg->A4,sq_sqrt->A5,
 rpow_pos_of_pos->AE,rpow_two->AT,rpow_le_rpow_of_exponent_le->AW,rpow_natCast->AZ,two_pi_pos->Bb,
 rpow_mul->Be,rpow_le_rpow->Bs,sqrt_le_sqrt->BL,sqrt_mul->BP,rpow_neg->BQ,rpow_one->BR,pi_pos->BS,
 abs_cos_le_one->Cn,abs_sin_le_one->Cp,mul_rpow->Cu,volume_uIoc->CJ,volume_Icc->CN,
 sqrt_sq_eq_abs->CZ,hasDerivAt_sin->Da,abs_sin_le_abs->Db
open LE.le renaming trans_eq->Y
open MeasureTheory renaming ae_of_all->Aa,integral_congr_ae->Ah,Integrable->Ai,MemLp->An,volume->Ar,
 integral_const_mul->Av,integral_sub->A3,Measure->AB,integral_add->AG,integral_nonneg->AK,
 IntegrableOn->AL,setIntegral_mono_on->Bl,integrable_const->Bn,integral_mono->Bq,
 memLp_one_iff_integrable->B9,integral_mul_const->BC,integral_mono_ae->BE,ae_restrict_mem->BF,
 norm_integral_le_integral_norm->BX,integral_eq_zero_of_ae->Cb,setIntegral_congr_fun->Cd,
 integrable_finsetSum->Cf,integrableOn_const->Ck,
 tendsto_integral_filter_of_dominated_convergence->Cz,integral_tsum_of_summable_integral_norm->C1,
 ofReal_integral_norm_eq_lintegral_enorm->C2,integral_eq_zero_iff_of_nonneg_ae->C5,
 integral_integral_swap->CH,setIntegral_nonneg->CT,setIntegral_const->CV,IsFiniteMeasure->CX
open Function renaming uncurry->Ab,update->AH,comp_def->CC
open Set renaming Ioo_subset_Icc_self->Ac,uIoc->Ak,uIcc_subset_Icc->AF,prod_mono->AR,
 uIoc_subset_uIcc->AY,univ->Bd,prod_mono_right->BG,Icc->BO,Ico_subset_Icc_self->Ch,
 Ioo_subset_Ioo->Cm,subset_univ->Cs,uIcc_of_le->CU
open Int renaming natAbs->Al,natCast_natAbs->Cg,ofNat_lt->CW
open HasDerivAt renaming congr_deriv->Am,congr_of_eventuallyEq->Au,hasDerivWithinAt->BV
open Summable renaming of_nonneg_of_le->Ap,of_norm->A2,tsum_le_of_sum_le->C4
open Complex renaming reCLM->Ax,norm_real->AA,continuous_ofReal->AD,exp->AP,ofRealCLM->Bc,
 abs_re_le_norm->Bp,continuous_re->Br,ofReal_mul->Bw,re_ofReal_mul->BA,add_re->BD,conj_ofReal->BJ,
 reCLM_apply->Ca,ofReal_eq_zero->C7,real_smul->CD,conjCLE->CE,neg_re->CG,ext->CS
open intervalIntegral renaming integral_congr->Ay,norm_integral_le_of_norm_le_const->B2,
 integral_eq_sub_of_hasDerivAt->B3,integral_of_le->B6,integral_sub->B7,
 integral_add_adjacent_intervals->Cx,integral_const_mul->Cy,
 continuous_parametric_intervalIntegral_of_continuous->Dg,integral_hasDerivAt_right->Dh,
 integral_finsetSum->Di,integral_mul_const->Dj,integral_zero->Dk,integral_add->Dl,
 integral_comp_sub_left->Dm,integral_mono_on->Dn,norm_integral_le_integral_norm_uIoc->Dp,
 integral_comp_neg->Dq,integral_comp_sub_right->Dr
open Filter renaming eventually_of_mem->Az,atTop->Bg,Tendsto->Bx,tendsto_add_atTop_iff_nat->BZ
open Filter.Eventually renaming of_forall->A6
open Nat renaming succ_le_succ->AJ,factorial->BH,le_succ_of_le->Ci,cast_ofNat->Cl,cast_pow->Cq,
 eq_zero_of_le_zero->C9,lt_of_succ_lt_succ->CA,le_of_succ_le_succ->CB,one_le_two_pow->CI,
 lt_succ_of_le->CL,succ_lt_succ->CP
open Set.Subset renaming rfl->AQ
open Finset renaming sum_congr->AS,Icc->Ba,mem_Icc->Bo,mem_range->Bt,mul_sum->Bz,sum_range_succ->BI,
 mem_image->BN,sum_le_sum->Ct,sum_singleton->CO,sum_sub_distrib->CY
open MeasureTheory.MemLp renaming integrable_sq->AU,mono_exponent->BU
open ContinuousLinearMap renaming integrable_comp->Bh,integral_comp_comm->B4,
 intervalIntegral_comp_comm->BT,ext->C0,opNorm_le_bound->Dd,proj->De,norm_smulRight_apply->Df
open IsCompact renaming exists_bound_of_continuousOn->B5
open Continuous renaming aestronglyMeasurable->B8
open Pi renaming sub_apply->BK
open Metric renaming continuousOn_iff->BY
open Exists renaming choose_spec->Cc
open MeasureTheory.Integrable renaming integral_prod_left->Cv
open ContinuousLinearEquiv renaming toContinuousLinearMap->Cw
open HasFDerivAt renaming congr_fderiv->C3
open MeasureTheory Filter Real Function Finset
open Set hiding pi
open Complex (I re imCLM ofReal_sum ofReal_tsum)
open Complex (ofReal_add ofReal_sub ofReal_neg ofReal_pow)
private abbrev s4_u:=Fin 1->ℝ
private abbrev s4_i:=Fin 1->ℤ
private abbrev s4_H:=@tsum_congr
private abbrev s4_y:=@norm_mul
private abbrev s4_U:=@le_max_left
private abbrev s4_9:=@le_max_right
private abbrev s4_V:=@abs_add_le
private abbrev s4_I:=@abs_of_pos
private abbrev s4_av:=@abs_of_nonneg
private abbrev s4_al:=@abs_sub_comm
private abbrev s4_z:=@mul_pow
private abbrev s4_O:=@ContinuousOn
private abbrev s4_aw:=@hasDerivAt_const
private abbrev s4_aD:=@add_sub_add_comm
private abbrev s4_aY:=@continuousOn_const
private abbrev s4_aZ:=@mul_le_of_le_one_left
private abbrev s4_a0:=@pow_le_pow_of_le_one
private abbrev s4_a1:=@summable_nat_add_iff
private abbrev s4_ax:=@tsum_mul_left
private abbrev s4_aE:=@div_eq_mul_inv
private abbrev s4_aF:=@lt_of_le_of_lt
private abbrev s4_ay:=@Ioo_mem_nhds
private abbrev s4_aG:=@mul_div_cancel₀
private abbrev s4_az:=@IntervalIntegrable
private abbrev s4_aP:=@continuous_snd
private abbrev s4_aQ:=@le_of_tendsto'
private abbrev s4_a2:=@isCompact_univ_pi
private abbrev s4_aq:=@zero_le_two
private abbrev s4_aA:=@zero_le_one
private abbrev s4_ar:=@pow_nonneg
private abbrev s4_0 {a b} [NormedAddCommGroup a] [NormedSpace ℝ a] [NormedAddCommGroup b]
 [NormedSpace ℝ b]:=@ContDiff ℝ _ a _ _ b _ _ (⊤:ℕ∞)
private abbrev s4_w {a b c d : ℝ} (h : a ≤ b) (g : c ≤ d) := add_le_add h g
private abbrev s4_m {a b}:=@congrArg a b
private abbrev s4_1 {a b c}:=@congrArg₂ a b c
private abbrev s4_aB {a b : ℝ}:=@measurableSet_uIoc ℝ _ _ _ _ a b
private abbrev s4_ag (x : ℝ):=hasDerivAt_id' x
private abbrev s4_as:=starRingEnd ℂ
private abbrev s4_b:=s4_u->ℝ
private abbrev s4_E:=s4_i->ℂ
private abbrev s4_P:Set s4_u:=UnitCube 1
private abbrev s4_c:AB s4_u:=Ar.restrict s4_P
private abbrev s4_a (T : ℝ):Set ℝ:=BO (-T) T
private abbrev s4_j (T : ℝ):Set ℝ:=Ioo (-T) T
private abbrev s4_W (u : ℝ):s4_u:=fun _=>u
private abbrev s4_ah (k : ℤ):s4_i:=fun _=>k
private abbrev s4_v:=IsPeriodic 1
private abbrev s4_q:=IsHolderPeriodic 1
private abbrev s4_e:=holderNorm 1
private abbrev s4_J:=InPeriodicSobolev 1
private abbrev s4_x:=BM 1
private abbrev s4_2:=IsContinuousInSobolevOn 1
private abbrev s4_o {α} [SeminormedAddGroup α]:=@norm_nonneg α _
private abbrev s4_k (a : ℝ):=abs_nonneg a
private abbrev s4_r {a b : ℝ}:=mul_nonneg (a:=a) (b:=b)
private abbrev s4_s (a : ℝ):=sq_nonneg a
private abbrev s4_F {a b : ℝ}:=pow_le_pow_left₀ (a:=a) (b:=b)
private abbrev s4_Q:=@continuous_const
private abbrev s4_am:=@continuous_id
private abbrev s4_aa:IsProbabilityMeasure s4_c:=(s1_unitCube_volume 1).2
private lemma s4_h {a b c : ℝ} (h : b <= c) (g : 0 <= a):a*b<=a*c:=by gcongr
private lemma s4_n {a b c : ℝ} (h : a <= b) (g : 0 <= c):a*c<=b*c:=by gcongr
private lemma s4_ab {a b : ℝ} (h : 0 <= b) (g : a <= b ^ 2):√a<=b:=sqrt_sq h▸BL g
private lemma s4_an {α} {x y : Fin 1 -> α} (h : x 0 = y 0):x=y:=funext fun i=>Fin.eq_zero i▸h
private lemma s4_a3 {n : s4_i} (h : n ≠ 0):(1:ℝ)<= |(n 0:ℝ)| :=by
 exact_mod_cast Int.one_le_abs fun e=>h (s4_an e)
private def s4_l (β t : ℝ) (n : s4_i):ℝ:=if n=0 then t else Ae (V β n*t)/V β n
private lemma s4_t (n : s4_i):0<O n:=one_pos.trans_le (Bk n)
private lemma s4_K (n : s4_i) (r : ℝ):0<=O n^r:=rpow_nonneg (s4_t n).le r
private lemma s4_aR (n : s4_i):O n^2=1+4*X^2*(n 0:ℝ)^2:=by
 simp[O,A5 (by positivity :0<=(2*X)^2*(n 0:ℝ)^2+1)];ring
private lemma s4_a4 (n : s4_i):2*X* |(n 0:ℝ)| <=O n/\(n≠0->O n<=4*X* |(n 0:ℝ)|):=⟨by
 nlinarith[s4_aR n,s4_t n,sq_abs (n 0:ℝ),s4_r pi_nonneg (s4_k (n 0:ℝ))],fun h=>
 have:1<=X^2*(n 0:ℝ)^2:=by
   simpa[s4_z,sq_abs] using s4_F s4_aA (by nlinarith[two_le_pi,s4_a3 h]:1<=X* |(n 0:ℝ)|) 2
 by
   have e:=s4_aR n;have:(4*X* |(n 0:ℝ)|)^2=16*(X^2*(n 0:ℝ)^2):=(by rw[s4_z,s4_z,sq_abs];ring);
   nlinarith[s4_t n,s4_r pi_nonneg (s4_k (n 0:ℝ))]⟩
private lemma s4_X:Summable fun n:s4_i=>(O n^2)⁻¹:=(s1_lattice_rpow_summable (d:=1) (r:=2) (by
 norm_num)).congr fun n=>by rw[BQ (s4_t n).le,AT]
private lemma s4_R (v : s4_b) (n : s4_i):H v n=∫ x,(v x:ℂ)*Q (-n) x ∂s4_c:=by
 simp[H,Q,neg_mul]
private lemma s4_3 (n : s4_i):Continuous (Q n):=Complex.continuous_exp.comp (by fun_prop)
private lemma s4_ai {α} [NormedAddCommGroup α] {v : s4_u -> α} (h : Continuous v) (p : ENNReal):An v
 p s4_c:=
 let _:=s4_aa
 let⟨C,b⟩:=(B5 (s4_a2 fun _:Fin 1=>isCompact_Icc (a:=(0:ℝ)) (b:=1))) h.continuousOn;.of_bound (B8 h)
  C ((BF (Bj 1)).mono fun x m=>b x fun i _=>Ch (m i trivial))
private lemma s4_f {α} [NormedAddCommGroup α] {v : s4_u -> α} (h : Continuous v):Ai v s4_c:=B9.1
 (s4_ai h 1)
private lemma s4_a5 {α β} [MeasurableSpace α] [NormedDivisionRing β] {a : AB α} {f g : α -> β} {C :
 ℝ} (b : Ai f a) (c : AEStronglyMeasurable g a) (d : ∀ᵐ x ∂a, ‖g x‖ <= C):Ai (fun x=>f x*g x) a:=
 (b.norm.mul_const C).mono' (b.1.mul c) (d.mono fun _ h=>(s4_y ..).trans_le (s4_h h (s4_o _)))
private lemma s4_at {v : s4_b} {B : ℝ} (a : Ai v s4_c) (h : ∀ x, |v x| <= B):(∫ x, |v x| ∂s4_c)<=B:=
 let _:=s4_aa;(Bq a.abs (Bn B) h).trans (by simp)
private lemma s4_4:(Summable fun j:ℕ=>(1/2:ℝ)^j)/\(∑' j:ℕ,(1/2:ℝ)^j)=2/\∀c:ℝ,Bx (fun k:ℕ=>c*(1/2)^k)
 Bg (nhds 0):=⟨summable_geometric_of_lt_one (by norm_num) (by norm_num),(tsum_geometric_of_lt_one
 (by norm_num) (by norm_num)).trans (by norm_num),fun c=>by
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r:=(1/2:ℝ)) (by norm_num) (by
    norm_num)).const_mul c⟩
private lemma s4_aH (c : ℝ) {a : ℝ} (h : 0 < a):∃k:ℕ,c*(1/2)^k<a:=((tendsto_order.1 (s4_4.2.2 c)).2
 a h).exists
private lemma s4_a6 {α} [MeasurableSpace α] {a : AB α} {g : ℕ -> α -> ℝ} {b : ℕ -> ℝ} (c : ∀ j, Ai
 (g j) a) (l : Summable b) (d : ∀ j, (∫ x, |g j x| ∂a) <= b j):Ai (fun x=>∑' j,g j x) a/\(∫ x, |∑'
 j,g j x| ∂a)<=∑' j,b j/\∀ᵐ x ∂a,Summable fun j=>‖g j x‖:=by
 have e:(∫⁻ x,∑' j,‖g j x‖ₑ ∂a)<= .ofReal (∑' j,b j):=(lintegral_tsum fun j=>(c j).1.enorm).trans_le
  (ENNReal.ofReal_tsum_of_nonneg (fun j=>(AK fun _=>abs_nonneg _).trans (d j)) l▸
  ENNReal.tsum_le_tsum fun j=>(C2 (c j)).symm.trans_le (ENNReal.ofReal_le_ofReal (by
   simpa only[Ad] using d j)))
 have k:∀ᵐ x ∂a,Summable fun j=>‖g j x‖:=(ae_lt_top' (.tsum fun j=>(c j).1.enorm) (e.trans_lt
  ENNReal.ofReal_lt_top).ne).mono fun _ h=>by
   simpa[Real.enorm_eq_ofReal (abs_nonneg _)] using ENNReal.summable_toReal h.ne
 have le:=(lintegral_mono fun x=>enorm_tsum_le_tsum_enorm (f:=fun j=>g j x)).trans e;have i:Ai (fun
  x=>∑' j,g j x) a:=⟨aestronglyMeasurable_of_tendsto_ae Bg (fun _=>aestronglyMeasurable_fun_sum _
  fun j _=>(c j).1) (k.mono fun _ h=>(HasSum.tendsto_sum_nat (A2 h).hasSum)),
  hasFiniteIntegral_iff_enorm.2 (le.trans_lt ENNReal.ofReal_lt_top)⟩;exact⟨i,
  (ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun j=>(AK fun _=>abs_nonneg _).trans (d j))).1 (by
   simpa only[Ad] using (C2 i).trans_le le),k⟩
private lemma s4_bd {α} [MeasurableSpace α] {a : AB α} [CX a] {f g : α -> ℝ} (c : An f 2 a) (b : An
 g 2 a):(∫ x,f x*g x ∂a)<=Ag (∫ x,f x^2 ∂a)*Ag (∫ x,g x^2 ∂a):=by
 have e:ENNReal.ofReal 2=2:=by norm_num
 have q:=integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two (e.symm▸c) (e.symm▸b);simp only
  [Ad,show(2:ℝ)=(2:ℕ) from rfl,AZ,sq_abs,one_div]at q;simp only[sqrt_eq_rpow,one_div];exact
  ((le_abs_self _).trans (Y (Ad _▸BX _) (Ah (Aa _ fun _=>abs_mul ..)))).trans q
private lemma s4_aI (β : ℝ) {n : s4_i} (h : n ≠ 0):V β n=(2*X* |(n 0:ℝ)|)^β:=by simp[V,h,CZ]
private lemma s4_aS {β : ℝ} {n : s4_i} (h : n ≠ 0):0<V β n:=s4_aI β h▸AE (mul_pos Bb
 (one_pos.trans_le (s4_a3 h))) β
private lemma s4_5 {β : ℝ} (a : 0 < β) (n : s4_i):0<=V (2*β) n/\V β (-n)=V β n/\V (2*β) n=V β n^2/\V
 (2*β) n<=O n^(2*β):=if h:n=0 then by simp[V,h,s4_K] else
 have p:=s4_r Bb.le (s4_k (n 0:ℝ));⟨(s4_aS h).le,by
   simp[V],by
     rw[s4_aI _ h,s4_aI _ h,mul_comm 2 β,Be (by positivity),AT],s4_aI _ h▸Bs p (s4_a4 n).1 (by
       linarith)⟩
private lemma s4_6 (β : ℝ) (n : s4_i):Continuous fun t=>s4_l β t n:=by
 unfold s4_l;split_ifs<;>fun_prop
private lemma s4_aT {β : ℝ} (b : 0 < β) (a : β <= 1) (t : ℝ) (n : s4_i): |s4_l β t n| <= |t| /\
 |s4_l β t n| <=(|t| +2)*O n^(-β):=by
 by_cases h:n=0;· simp[s4_l,h,O]
 have w:=s4_aS (β:=β) h;have:O n^β<=2*V β n:=(Bs (s4_t n).le (show _<=2*(2*X* |(n 0:ℝ)|) by
   linarith[(s4_a4 n).2 h]) b.le).trans (by
   rw[Cu s4_aq (s4_r Bb.le (s4_k _)),<-s4_aI β h];exact s4_n (Y (AW one_le_two a) (BR 2)) w.le)
 exact⟨by
   rw[s4_l,if_neg h,abs_div,s4_I w,div_le_iff₀ w];simpa[abs_mul,s4_I w,mul_comm] using Db (x:=V β n*
    t),by
     rw[s4_l,if_neg h,abs_div,s4_I w,BQ (s4_t n).le,<-s4_aE,le_div_iff₀ (AE (s4_t n) β),
      div_mul_eq_mul_div,div_le_iff₀ w];nlinarith[s4_n (Cp (V β n*t)) (s4_K n β),s4_k t]⟩
private def s4_ac (M : ℕ):Finset s4_i:=(Ba (-(M:ℤ)) M).image s4_ah
private lemma s4_aj {M : ℕ} {n : s4_i}:n∈s4_ac M<-> |n 0| <=(M:ℤ):=⟨fun h=>let⟨_,k,e⟩:=BN.1 h;e▸
 abs_le.2 (Bo.1 k),fun h=>BN.2 ⟨n 0,Bo.2 (abs_le.1 h),s4_an rfl⟩⟩
private lemma s4_aJ {c a b : ℝ} (d : 0 < c) (h : a < b) (e : 0 < b):a*(c/b)<c:=
 (mul_lt_mul_of_pos_right h (div_pos d e)).trans_eq (s4_aG c e.ne')
private lemma s4_bm {a b : ℝ} (h : a <= b):s4_a a⊆s4_a b:=fun _ m=>⟨by linarith[m.1],m.2.trans h⟩
private lemma s4_aK {a b : ℝ} (h : a < b):s4_a a⊆s4_j b:=fun _ m=>⟨by linarith[m.1],m.2.trans_lt h⟩
private def s4_ak (M : ℕ) (c : ℤ -> ℂ) (x : s4_u):ℝ:=∑ n∈s4_ac M,(c (n 0)*Q n x).re
private abbrev s4_7 (M : ℕ) (c : ℤ -> ℝ):s4_b:=s4_ak M fun k=>(c k:ℂ)
private lemma s4_a7 (M : ℕ) {c : ℤ -> ℂ} (e : ∀ k, c (-k) = s4_as (c k)) (b : ∀ k : ℤ, (M : ℤ) < |k|
 -> c k = 0):s4_v (s4_ak M c)/\Continuous (s4_ak M c)/\(∀n,H (s4_ak M c) n=c (n 0))/\∀{i},(∀k,‖c k‖
 <=i)->(∫ x,s4_ak M c x^2 ∂s4_c)<=(2*M+1)*i^2:=by
 have d:Continuous (s4_ak M c):=continuous_finsetSum _ fun _ _=>Br.comp (s4_Q.mul (s4_3 _));have a:∀
  n,H (s4_ak M c) n=c (n 0):=fun n=>(BW _ (fun _ h=>s4_aj.2 (by simpa using s4_aj.1 h)) (fun n=>c (n
  0)) (fun _ _=>e _) n).trans (if h:n∈s4_ac M then if_pos h else(if_neg h).trans (b _ (not_le.1 (mt
  s4_aj.2 h))).symm);refine⟨fun _ _=>by simp[s4_ak,AX],d,a,fun{i} f=> ?_⟩;rw[<-(AC (s4_ai d
  2)).tsum_eq,tsum_eq_sum (s:=s4_ac M) fun n h=>by simp[a,b _ (not_le.1 (mt s4_aj.2 h))]];exact(Y
  (Ct (g:=fun _=>i^2) fun n _=>a n▸s4_F (s4_o _) (f _) 2) (by rw[sum_const,nsmul_eq_mul])).trans
  (s4_n (by exact_mod_cast card_image_le.trans (by rw[Int.card_Icc];omega:_<=2*M+1)) (s4_s i))
private lemma s4_bn {M : ℕ} {c : ℕ -> ℝ} {A B : ℝ} (hM : 1 <= M) (hA : 0 < A) (hB : 0 < B) (hs : ∀
 k, M < k -> c k = 0) (ha : ∀ k, |c k| <= A) (hb : ∀ k, |c (k + 1) - c k| <= B):(∫ x, |s4_7 M (fun
 k=>c (Al k)) x| ∂s4_c)<=5*Ag (M*A*B):=by
 have _:=s4_aa;have m1:(1:ℝ)<=M:=by exact_mod_cast hM
 let g (k:ℤ):=c (Al k);have na:∀{k:ℤ},(M:ℤ)< |k| ->M<(Al k):=fun h=>CW.1 (by rwa[Cg]);have r:∀k:ℤ,
  (M:ℤ)< |k| ->g k=0:=fun _ h=>hs _ (na h)
 have hd (k:ℤ): |g (k+1)-g k| <=B:=by
   cases k with | ofNat k=>exact hb k | negSucc k=>rw[show g (Int.negSucc k+1)=c k by
     simp[g,Int.negSucc_eq],show g (Int.negSucc k)=c (k+1) from rfl,s4_al];exact hb k
 obtain⟨_,pc,_,pl⟩:=s4_a7 M (c:=fun k=>g k) (by simp[g]) fun k h=>by simp[r k h]
 let d (k:ℤ):ℂ:=(g (k-1)-g (k+1):ℝ)*(-I)
 obtain⟨_,_,_,ql⟩:=s4_a7 (M+1) (c:=d) (fun k=>by
   simp[d,g,Complex.conj_I,show(Al (-k-1))=(Al (k+1)) by omega,show(Al (-k+1))=(Al (k-1)) by omega];
   ring) fun k h=>by
   rw[lt_abs]at h;push_cast at h;simp[d,r _ (lt_abs.2 (by omega :(M:ℤ)<k-1\/_)),r _ (lt_abs.2 (by
     omega :(M:ℤ)<k+1\/_))]
 have z:∀(x) (s:ℤ),|s| =1->∑ k∈Ba (-((M+1:ℕ):ℤ)) (M+1),(g (k-s):ℂ)*Q (s4_ah k) x=(∑ k∈Ba (-(M:ℤ))
  M,(g k:ℂ)*Q (s4_ah k) x)*Q (s4_ah s) x:=fun x s p=>by
  have:=abs_le.1 p.le;rw[sum_mul,<-sum_subset (s₁:=(Ba (-(M:ℤ)) M).image (· +s)) (fun _ u=>
    let⟨_,j,e⟩:=BN.1 u;e▸Bo.2 (by have:=Bo.1 j;push_cast;omega))
   (fun k _ u=>by
     have:¬(-(M:ℤ)<=k-s/\k-s<=M):=fun q=>u (BN.2 ⟨_,Bo.2 q,sub_add_cancel ..⟩);simp[r (k-s)
      (lt_abs.2 (by omega))]),
   sum_image fun _ _ _ _=>add_right_cancel];exact AS rfl fun _ _=>by
     rw[add_sub_cancel_right,mul_assoc,<-CR];rfl
 have qp (x):s4_ak (M+1) d x=2*Ae (2*X*x 0)*s4_7 M g x:=by
  have im:∀N (f:ℤ->ℂ),s4_ak N f x=(∑ k∈Ba (-(N:ℤ)) N,f k*Q (s4_ah k) x).re:=fun _ _=>(sum_image fun
   _ _ _ _ h=>congrFun h 0).trans (Complex.re_sum ..).symm;rw[im,show s4_7 M g x=_ from im M fun k=>
   (g k:ℂ),<-BA];congr 1;simp_rw[d,ofReal_sub,sub_mul,CY,mul_right_comm _ (-I),<-sum_mul];have p:=z
   x 1 rfl;have o:=z x (-1) rfl;simp only[sub_neg_eq_add]at o;push_cast at p o⊢;rw[p,o];have ex:∀s:
   ℤ,Q (s4_ah s) x=Ao (s*(2*X*x 0))+Ae (s*(2*X*x 0))*I:=fun s=>(s4_m AP (by simp;ring)).trans
   (Complex.exp_ofReal_mul_I (s*(2*X*x 0)))
  rw[ex 1,ex (-1)];simp only[Int.cast_one,Int.cast_neg,one_mul,neg_one_mul,Real.cos_neg,sin_neg,
   ofReal_neg];push_cast;linear_combination -2*Complex.sin (2*↑X*↑(x 0))*(∑ k∈Ba (-(M:ℤ)) M,(g k:ℂ)*
   Q (s4_ah k) x)*Complex.I_sq
 set i:=B/A;have l:=div_pos hB hA;let w u:=i^2+4*Ae (2*X*u)^2;have m:∀u,0<w u:=fun _=>
  add_pos_of_pos_of_nonneg (sq_pos_of_pos l) (s4_r four_pos.le (s4_s _))
 have wx:Continuous w:=by fun_prop
 have n:∀a b,s4_az (fun u=>(w u)⁻¹) Ar a b:=(wx.inv₀ fun u=>(m u).ne').intervalIntegrable
 have p1:(∫ x,4*Ae (2*X*x 0)^2*s4_7 M g x^2 ∂s4_c)<=20*M*B^2:=(Ah (Aa _ fun x=>by
   linarith[s4_m (· ^2) (qp x)])).trans_le ((ql fun k=>by
   have h1:=hd (k-1);rw[sub_add_cancel]at h1;rw[show ‖d k‖= |g (k-1)-g (k+1)| by
     simp only[d,s4_y,norm_neg,Complex.norm_I,mul_one,AA,Ad],show g (k-1)-g (k+1)= -(g k-g (k-1))-
      (g (k+1)-g k) by ring]
   exact(abs_sub ..).trans (Y (s4_w ((abs_neg _).trans_le h1) (hd k)) (two_mul B).symm)).trans (by
     push_cast;nlinarith[s4_s B]))
 have wb:(∫ x,(Ag (w (x 0))* |s4_7 M g x|)^2 ∂s4_c)<=23*M*B^2:=by
  simp_rw[s4_z,A5 (m _).le,sq_abs,w,add_mul];rw[AG ((s4_f (v:=fun x=>s4_7 M g x^2) (pc.pow
   2)).const_mul _) (s4_f (v:=fun x=>_*_) (by fun_prop)),Av];exact(Y (s4_w (s4_h ((pl fun k=>by
    simpa using ha (Al k)).trans (s4_n (show 2*(M:ℝ)+1<=3*M by linarith) (s4_s A))) (s4_s i)) p1))
   (by dsimp only[i];have:=hA.ne';field_simp;ring)
 have wi:(∫ x,((Ag (w (x 0)))⁻¹)^2 ∂s4_c)<=i⁻¹:=by
  simp_rw[inv_pow,A5 (m _).le];let e:=(MeasurableEquiv.funUnique (Fin 1) ℝ).symm;have u1:(∫ x,(w (x
   0))⁻¹ ∂s4_c)=∫ u in (0:ℝ)..1,(w u)⁻¹:=((volume_preserving_funUnique (Fin 1)
   ℝ).symm.setIntegral_preimage_emb e.measurableEmbedding (fun x:s4_u=>(w (x 0))⁻¹) s4_P).symm.trans
   (by
    change(∫ u in e ⁻¹' s4_P,_)=_;rw[show e ⁻¹' s4_P=Set.Ico 0 1 by
      ext;simp[e,UnitCube],integral_Ico_eq_integral_Ioc,<-B6 s4_aA];rfl);have e2:(∫ u in (1/2:ℝ)..1,
   (w u)⁻¹)=∫ u in (0:ℝ)..(1/2),(w u)⁻¹:=(Ay fun u _=>by
    simp[w,show 2*X*u=2*X*(u-1/2)+X by ring]).trans ((Dr (fun u=>(w u)⁻¹) (1/2)).trans (by
    norm_num));have e4:(∫ u in (1/4:ℝ)..(1/2),(w u)⁻¹)=∫ u in (0:ℝ)..(1/4),(w u)⁻¹:=(Ay fun u _=>by
    dsimp only[w];rw[<-sin_pi_sub,show X-2*X*u=2*X*(1/2-u) by ring]).trans ((Dm (fun u=>(w u)⁻¹) (1
   /2)).trans (by norm_num));have q0:s4_az (fun u=>(i^2+64*u^2)⁻¹) Ar 0 (1/4):=((by fun_prop :
   Continuous _).inv₀ fun _=>by positivity).intervalIntegrable ..
  have w4:(∫ u in (0:ℝ)..(1/4),(w u)⁻¹)<=i⁻¹/4:=(Dn (by norm_num) (n ..) q0 fun u t=>inv_anti₀ (by
    positivity) (by
    have s:=mul_le_sin (s4_r Bb.le t.1) (by nlinarith[BS,t.2]);rw[show 2/X*(2*X*u)=4*u by
      have:=BS.ne';field_simp;ring]at s;have o:16*u^2<=Ae (2*X*u)^2:=(show 16*u^2=(4*u)^2 by
      ring).trans_le (s4_F (by linarith[t.1]) s 2);dsimp only[w];linarith)).trans (by
    rw[B3 (f:=fun u=>arctan (8*u/i)/(8*i)) (fun u _=>(Am ((((s4_ag u).const_mul 8).div_const
     i).arctan.div_const (8*i))) (by
      have d0:i≠0:=l.ne';have w0:i^2+64*u^2≠0:=by
        {positivity};rw[show 1+(8*u/i)^2=(i^2+64*u^2)/i^2 by field_simp[d0];ring,one_div_div];
        field_simp[d0,w0])) q0]
    simpa[div_le_iff₀ (show 0<8*i by linarith)] using (arctan_lt_pi_div_two (8*(1/4:ℝ)/i)).le.trans
     (by linarith[pi_le_four,mul_inv_cancel₀ l.ne']))
  linarith[Cx (n 0 (1/2)) (n (1/2) 1),Cx (n 0 (1/4)) (n (1/4) (1/2))]
 have y:Continuous fun x:s4_u=>Ag (w (x 0)):=by fun_prop
 exact(Ah (Aa _ fun x=>show |s4_7 M g x| =Ag (w (x 0))* |s4_7 M g x| *(Ag (w (x 0)))⁻¹ by
   rw[mul_right_comm,mul_inv_cancel₀ (sqrt_pos.2 (m _)).ne',one_mul])).trans_le ((s4_bd (s4_ai
  (y.mul pc.abs) 2) (s4_ai (y.inv₀ fun _=>(sqrt_pos.2 (m _)).ne') 2)).trans ((Y (mul_le_mul (BL wb)
  (BL wi) (A4 _) (A4 _)) (by
   rw[<-BP (by positivity),show 23*↑M*B^2*i⁻¹=23*(↑M*A*B) by
     dsimp only[i];field_simp,BP (by norm_num)])).trans (s4_n (s4_ab (by norm_num) (by norm_num :
  (23:ℝ)<=5^2)) (A4 _))))
private lemma s4_bo (β : ℝ) (h0 : 0 < β) (h1 : β < 1):∃C>0,∀t,∃K:s4_b,s4_v K/\AL K s4_P/\(∫ x, |K x|
 ∂s4_c)<=C* |t| /\(∀n,H K n=(s4_l β t n:ℂ))/\∀F,s4_v F->Continuous F->(Summable fun n=>‖H F n‖)->(∀
 x,A7 β t F x=∫ y,K y*F (s4_W (x 0-y 0)) ∂s4_c)/\(∀x, |A7 β t F x| <=C* |t| *sSup (range fun y=> |F
 y|))/\∀η,0<η->η<=1->s4_q η F->s4_q η (A7 β t F)/\s4_e η (A7 β t F)<=C* |t| *s4_e η F:=by
 have _:=s4_aa;let e (u:ℝ):=max 0 (min 1 (2-2*u));let ht u:=e (u/2)-e u;have o:∀u,0<=e u/\e u<=1/\(u
  <=1/2->e u=1)/\(1<=u->e u=0):=fun _=>⟨s4_U ..,max_le s4_aA (min_le_left ..),fun _=>show max 0 (min
  1 _)=1 by
   rw[min_eq_left (by linarith),max_eq_right s4_aA],fun _=>max_eq_left (min_le_of_right_le (by
     linarith))⟩;have tl:∀u v,|e u-e v| <=2* |u-v| :=fun _ _=>(abs_max_sub_max_le_max ..).trans
  (max_le (by simp) ((abs_min_sub_min_le_max ..).trans (by simp[<-mul_sub,abs_mul,s4_al])))
 have hz:∀{u},u<=1/2\/2<=u->ht u=0:=fun h=>h.elim (fun _=>by
   rw[sub_eq_zero,(o _).2.2.1 (by linarith),(o _).2.2.1 (by linarith)]) fun _=>by
   rw[sub_eq_zero,(o _).2.2.2 (by linarith),(o _).2.2.2 (by linarith)]
 have hl (u v): |ht u| <=1/\ |ht u-ht v| <=3* |u-v| :=⟨abs_le.2 ⟨by
   linarith[(o (u/2)).1,(o u).2.1],by linarith[(o (u/2)).2.1,(o u).1]⟩,(by
   rw[show ht u-ht v=(e (u/2)-e (v/2))-(e u-e v) by ring];exact(abs_sub ..).trans ((s4_w (Y (tl (u/
    2) (v/2)) (by rw[<-sub_div,abs_div,s4_I (by norm_num :(0:ℝ)<2),s4_aG _ two_ne_zero])) (tl u
    v)).trans_eq (by ring)))⟩
 have ts (u) (m):∑ j∈range m,ht (u/2^j)=e (u/2^m)-e u:=by
   induction m with | zero=>simp | succ m ih=>rw[BI,ih,pow_succ,<-div_div];ring
 let dz z:=(z*Ao z-Ae z)/z^2
 have sc:∀{z},0<z-> |Ae z/z| <=z⁻¹/\ |Ae z/z-1| <=2*z/\HasDerivAt (fun x=>Ae x/x) (dz z) z/\ |z*dz
  z| <=min (2*z) 2:=fun{z} zp=>by
  have:=abs_le.1 (Cn z);have:=abs_le.1 (Cp z);have s1:=abs_le.1 (Db (x:=z));rw[s4_I zp]at s1
  have b1: |Ae z-z| <=2*z^2/\ |z*Ao z-Ae z| <=2*z^2:=by
   by_cases z<=1
   · have:=sin_ge_sub_cube zp.le;have:=sin_le zp.le;have:=Real.one_sub_sq_div_two_le_cos (x:=z);
     exact⟨abs_le.2 ⟨by nlinarith,by nlinarith⟩,abs_le.2 ⟨by nlinarith,by nlinarith⟩⟩
   · exact⟨abs_le.2 ⟨by nlinarith,by nlinarith⟩,abs_le.2 ⟨by nlinarith,by nlinarith⟩⟩
  exact⟨by
    simpa[abs_div,s4_I zp,s4_aE] using s4_n (Cp z) (inv_nonneg.2 zp.le),by
      rw[div_sub_one zp.ne',abs_div,s4_I zp,div_le_iff₀ zp];linarith[b1.1],(Am ((Da z).div (s4_ag z)
       zp.ne')) (by dsimp only[dz];ring),by
        rw[show z*dz z=(z*Ao z-Ae z)/z by
          dsimp only[dz];field_simp,abs_div,s4_I zp,le_min_iff,div_le_iff₀ zp,div_le_iff₀ zp];exact
         ⟨(b1.2).trans_eq (by ring),abs_le.2 ⟨by nlinarith,by nlinarith⟩⟩⟩
 let ψ α (j:ℕ) σ (u:ℝ):=ht (u/2^j)*(Ae (α*u^β)/(α*u^β)-σ)
 have sb:∀{α σ G D} (j:ℕ),0<α->0<G->0<D->(∀{z},α*(2^j/4)^β<=z->z<=α*(3*2^j)^β-> |Ae z/z-σ| <=G/\ |z*
  dz z| <=D)->(∫ x,|s4_7 (2^(j+1)) (fun k=>ψ α j σ (Al k)) x| ∂s4_c)<=20*Ag (G*(G+D)):=fun{α σ G D}
  j d hG hD h=>by
  have j0:(0:ℝ)<2^j:=pow_pos two_pos j
  have zr:∀{u},u<=2^j/2\/2*2^j<=u->ψ α j σ u=0:=fun u=>by
    simp[ψ,hz (u.imp (fun _=>(div_le_div_iff₀ j0 two_pos).2 (by linarith)) (le_div_iff₀ j0).2)]
  have rg:∀{u},u∈BO (2^j/4) (3*2^j)-> |Ae (α*u^β)/(α*u^β)-σ| <=G/\ |α*u^β*dz (α*u^β)| <=D:=fun a=>
   have p:=(div_pos j0 four_pos).le;h (s4_h (Bs p a.1 h0.le) d.le) (s4_h (Bs (p.trans a.1) a.2
   h0.le) d.le)
  have ev:∀{u},|ψ α j σ u| <=G:=fun{u}=>if g:u<=2^j/2\/2*2^j<=u then by
    simp[zr g,hG.le] else(abs_mul ..).trans_le ((s4_aZ (s4_k _) (hl _ 0).1).trans (rg ⟨by
      linarith[not_or.1 g],by linarith[not_or.1 g]⟩).1)
  refine(s4_bn CI hG (div_pos (by linarith :0<8*(G+D)) j0) (fun _ k=>zr (.inr (by
    rw[pow_succ,mul_comm]at k;exact_mod_cast k.le))) (fun _=>ev) fun k=> ?_).trans (by
    rw[Cq,Cl,pow_succ,show(2:ℝ)^j*2*G*(8*(G+D)/2^j)=16*(G*(G+D)) by
      field_simp;ring,BP (by norm_num)];exact(Y (s4_h (s4_n (s4_ab (by norm_num) (by norm_num :(16:
     ℝ)<=4^2)) (A4 _)) (by norm_num))) (by ring))
  by_cases hj:j=0;· subst hj;exact((abs_sub ..).trans (s4_w ev ev)).trans (by norm_num;linarith)
  have j2:(2:ℝ)<=2^j:=by
    simpa using pow_le_pow_right₀ (a:=(2:ℝ)) one_le_two (Nat.one_le_iff_ne_zero.2 hj)
  by_cases hk:(k:ℝ)+1<=2^j/2\/(2:ℝ)*2^j<=k
  · push_cast;rcases hk with g |g<;>[rw[zr (.inl g),zr (.inl (by linarith))];rw[zr (.inr (by
     linarith)),zr (.inr g)]]<;>(rw[sub_self,abs_zero];positivity)
  have hu:(k:ℝ)+1∈BO (2^j/4) (3*2^j):=⟨by linarith[not_or.1 hk],by linarith[not_or.1 hk]⟩;have hv:
   (k:ℝ)∈BO (2^j/4) (3*2^j):=⟨by
    have:(1:ℝ)<=k:=by
      {exact_mod_cast Nat.pos_of_ne_zero fun z=>by subst z;norm_num at hk;linarith};linarith
       [not_or.1 hk],by linarith[not_or.1 hk]⟩
  have pm: |Ae (α*(k+1)^β)/(α*(k+1)^β)-Ae (α*k^β)/(α*k^β)| <=4*D/2^j:=by
   simpa using (convex_Icc (2^j/4) (3*2^j)).norm_image_sub_le_of_norm_hasDerivWithin_le (f:=fun x=>
    Ae (α*x^β)/(α*x^β)) (fun x a=>let xp:=(div_pos j0 four_pos).trans_le a.1;(BV (HasDerivAt.comp
    (h₂:=fun z=>Ae z/z) x (sc (mul_pos d (AE xp β))).2.2.1 ((hasDerivAt_rpow_const (p:=β) (.inl
    xp.ne')).const_mul α))))
    (fun x a=>by
      have xp:=(div_pos j0 four_pos).trans_le a.1;rw[Ad,show dz (α*x^β)*(α*(β*x^(β-1)))=β*(α*x^β*dz
       (α*x^β))/x by rw[rpow_sub xp,BR];field_simp,abs_div,abs_mul,s4_I h0,s4_I xp];exact
       (div_le_div₀ hD.le ((s4_aZ (s4_k _) h1.le).trans (rg a).2) (div_pos j0 four_pos)
       a.1).trans_eq (by rw[div_div_eq_mul_div];ring)) hv hu
  push_cast;rw[show ψ α j σ (k+1)-ψ α j σ k=(ht ((k+1)/2^j)-ht (k/2^j))*(Ae (α*(k+1)^β)/(α*(k+1)^β)-
   σ)+ht (k/2^j)*(Ae (α*(k+1)^β)/(α*(k+1)^β)-Ae (α*k^β)/(α*k^β)) by ring];refine((s4_V ..).trans
   (s4_w ((abs_mul ..).trans_le (mul_le_mul (by
    simpa[<-sub_div,s4_I j0] using (hl ((k+1)/2^j) (k/2^j)).2) (rg hu).1 (s4_k _) (by positivity)))
   ((abs_mul ..).trans_le ((s4_aZ (s4_k _) (hl _ 0).1).trans pm)))).trans (by
    simp_rw[s4_aE];exact(by ring :3*((2:ℝ)^j)⁻¹*G+4*D*((2:ℝ)^j)⁻¹=(3*G+4*D)*((2:ℝ)^j)⁻¹).trans_le
     (s4_n (by linarith) (inv_nonneg.2 j0.le)))
 set r:ℝ:=2^(-β/2);have r0:0<r:=AE two_pos _;have r1:r<1:=rpow_lt_one_of_one_lt_of_neg one_lt_two
  (by linarith)
 have rs:r^2=((2:ℝ)^β)⁻¹:=by rw[<-AT,<-Be s4_aq,<-BQ s4_aq];ring_nf
 have p4 (a:ℝ) (ha:1<=a):a^β<=a:=(Y (AW ha h1.le)) (BR a);set w:=8+800/(1-r);have hC:0<w:=add_pos
  (by norm_num) (div_pos (by norm_num) (sub_pos.2 r1))
 have ko:∀t,∃K:s4_b,s4_v K/\AL K s4_P/\(∫ x,|K x| ∂s4_c)<=w* |t| /\∀n,H K n=(s4_l β t n:ℂ):=fun t=>
  by
  by_cases ht0:t=0;· exact⟨0,fun _ _=>rfl,integrableOn_zero,by
    simp[ht0],fun _=>by simp[ht0,s4_l,H]⟩
  set α:=(2*X)^β* |t|;have d:=mul_pos (AE Bb β) (abs_pos.2 ht0);let Z (j:ℕ):=α*((2:ℝ)^β)^j
  have ze:∀j,α*((2:ℝ)^j)^β=Z j:=fun j=>by rw[<-AZ,<-Be s4_aq,mul_comm (j:ℝ),Be s4_aq,AZ]
  have lp:∀k,1<=Z k->∃m,1<=Z m/\∀j<m,Z j<1:=fun k=>by
   induction k with
   | zero=>exact fun h=>⟨0,h,by simp⟩
   | succ k ih=>
    intro hk;if h:1<=Z k then exact ih h else
     exact⟨k+1,hk,fun j hj=>s4_aF (s4_h (pow_le_pow_right₀ (one_le_rpow one_le_two h0.le)
      (Nat.lt_succ_iff.1 hj)) d.le) (not_le.1 h)⟩
  obtain⟨k0,gk⟩:=exists_pow_lt_of_lt_one d (rs▸pow_lt_one₀ r0.le r1 two_ne_zero);obtain⟨m,m1,mlt⟩:=
   lp k0 (by
    dsimp only[Z];rw[mul_comm];exact((inv_lt_iff_one_lt_mul₀' (by positivity :0<((2:ℝ)^β)^k0)).1
     (by rwa[inv_pow]at gk)).le);have mj:(0:ℝ)<2^m:=pow_pos two_pos m;have vz:∀k:ℕ,2^m<k->e (k/2^m)=
   0:=fun _ k=>(o _).2.2.2 ((one_le_div mj).2 (by exact_mod_cast k.le))
  obtain⟨vp,vc,vf,_⟩:=s4_a7 (2^m) (c:=fun k=>e (Al k/(2:ℝ)^m)) (by simp) fun k h=>by
    simp only[C7];exact vz _ (CW.1 (by rwa[Cg,Cq,Cl]))
  have vb:(∫ x,|s4_7 (2^m) (fun k=>e (Al k/(2:ℝ)^m)) x| ∂s4_c)<=8:=(s4_bn CI one_pos (div_pos
   two_pos mj) vz (fun _=>(s4_av (o _).1).trans_le (o _).2.1) fun k=>(Y (tl (((k+1:ℕ):ℝ)/2^m) (k/2^
   m))) (by rw[<-sub_div,abs_div,s4_I mj];push_cast;rw[add_sub_cancel_left,abs_one];ring)).trans (by
    rw[Cq,Cl,mul_one,s4_aG _ mj.ne'];linarith[s4_ab (by norm_num :(0:ℝ)<=3/2) (by norm_num :(2:ℝ)<=
     (3/2)^2)])
  let cf j (k:ℤ):=ψ α j (if j<m then 1 else 0) (Al k)
  let P j:=s4_7 (2^(j+1)) (cf j)
  let b j:=400*r^(if j<m then m-j else j-m)
  have pb:∀j,s4_v (P j)/\Continuous (P j)/\(∫ x,|P j x| ∂s4_c)<=b j/\∀n,H (P j) n=(cf j (n 0):ℂ):=
   fun j=>by
   have z0:0<Z j:=mul_pos d (pow_pos (AE two_pos β) j)
   obtain⟨pp,pc,pf,_⟩:=s4_a7 (2^(j+1)) (c:=fun k=>cf j k) (by simp[cf]) fun k g=>by
     simp only[cf,ψ,C7,mul_eq_zero];exact .inl (hz (.inr ((le_div_iff₀ (pow_pos two_pos j)).2 (by
       exact_mod_cast (show 2*2^j<=(Al k) from Int.ofNat_le.1 (by
         rw[Cg,mul_comm,<-pow_succ];exact g.le)):(2:ℝ)*2^j<=(Al k)))))
   refine⟨pp,pc,?_,pf⟩;by_cases hj:j<m
   · have lj:Z j<=2*r^(m-j):=((le_div_iff₀ (by positivity :0<((2:ℝ)^β)^(m-j))).2 ((show Z j*((2:ℝ)^
     β)^(m-j)=Z (m-1)*(2:ℝ)^β by
      dsimp only[Z];rw[mul_assoc,<-pow_add,show j+(m-j)=m-1+1 by
        omega,pow_succ,<-mul_assoc]).trans_le ((mul_le_mul (mlt _ (by omega)).le (p4 2 one_le_two)
     (by positivity) s4_aA).trans_eq (one_mul 2)))).trans (by
      rw[s4_aE,<-inv_pow,<-rs,<-pow_mul];exact s4_h (s4_a0 r0.le r1.le (by omega)) s4_aq);simpa[P,
     cf,b,hj] using (sb j d (by linarith :0<6*Z j) (by linarith :0<6*Z j) fun{z} zl zu=>
    have zb:2*z<=6*Z j:=by
      linarith[zu.trans ((show α*(3*(2:ℝ)^j)^β=3^β*Z j by
        rw[Cu (by norm_num) (by positivity),<-ze];ring).trans_le (s4_n (p4 3 (by norm_num)) z0.le))]
    let s:=sc ((mul_pos d (AE (by positivity) β)).trans_le zl);⟨s.2.1.trans zb,(s.2.2.2.trans
     (min_le_left ..)).trans zb⟩).trans (by
      rw[show 6*Z j*(6*Z j+6*Z j)=72*Z j^2 by ring,BP (by norm_num),sqrt_sq z0.le];nlinarith[s4_ab
       (by norm_num :(0:ℝ)<=9) (by norm_num :(72:ℝ)<=9^2)])
   · have lj:(Z j)⁻¹<=r^(2*(j-m)):=by
      {rw[pow_mul,rs,inv_pow];exact inv_anti₀ (by positivity) (by
        rw[show Z j=Z m*((2:ℝ)^β)^(j-m) by
          dsimp only[Z];rw[mul_assoc α,<-pow_add,Nat.add_sub_of_le (not_lt.1 hj)]];exact
         le_mul_of_one_le_left (by positivity) m1)};simpa[P,cf,b,hj] using (sb j d (mul_pos four_pos
       (inv_pos.2 z0)) two_pos fun{z} zl _=>
    have l:Z j/4<=z:=((div_le_div_of_nonneg_left z0.le (AE four_pos β) (p4 4 (by
      norm_num))).trans_eq (by rw[div_rpow (by positivity) (by norm_num),<-mul_div_assoc,ze])).trans
     zl
    let s:=sc ((div_pos z0 four_pos).trans_le l);⟨by
      rw[sub_zero];exact s.1.trans ((inv_anti₀ (div_pos z0 four_pos) l).trans_eq (by
        rw[inv_div,s4_aE])),s.2.2.2.trans (min_le_right ..)⟩).trans (by
      nlinarith[s4_ab (by positivity :0<=5*r^(j-m)) (show 4*(Z j)⁻¹*(4*(Z j)⁻¹+2)<=(5*r^(j-m))^2 by
        rw[s4_z,<-pow_mul,mul_comm _ 2];nlinarith[inv_nonneg.2 z0.le,lj,lj.trans (pow_le_one₀ r0.le
         r1.le)]),s4_ar r0.le (j-m)])
  have sg:=summable_geometric_of_lt_one r0.le r1;have sr:∀k,∑ j∈range k,r^(k-j)<=(1-r)⁻¹:=fun k=>by
   induction k with | zero=>simp[sub_nonneg.2 r1.le] | succ k ih=>
    rw[BI,Nat.add_sub_cancel_left,pow_one,show ∑ j∈range k,r^(k+1-j)=r*∑ j∈range k,r^(k-j) by
      rw[Bz];exact AS rfl fun j h=>by rw[show k+1-j=k-j+1 by have:=Bt.1 h;omega,pow_succ']]
    exact(Y (s4_w (s4_h ih r0.le) r1.le)) (by have:=(sub_pos.2 r1).ne';field_simp;ring)
  have bs:Summable b:=(s4_a1 m).1 ((sg.mul_left 400).congr fun k=>by simp[b,show ¬k+m<m by omega])
  have bt:∑' j,b j<=800/(1-r):=by
   rw[<-bs.sum_add_tsum_nat_add m,show ∑' k,b (k+m)=400*(1-r)⁻¹ by
     simp[b,show ∀k,¬k+m<m by omega,s4_ax,tsum_geometric_of_lt_one r0.le r1],show ∑ j∈range m,b j=
      400*∑ j∈range m,r^(m-j) by rw[Bz];exact AS rfl fun j h=>by simp[b,Bt.1 h],s4_aE];linarith[sr
    m]
  obtain⟨si,sl,sa⟩:=s4_a6 (fun j=>s4_f (pb j).2.1) bs fun j=>(pb j).2.2.1;have vi:=s4_f vc
  refine⟨fun x=>t*(s4_7 (2^m) (fun k=>e (Al k/(2:ℝ)^m)) x+∑' j,P j x),fun x k=>s4_m (t* ·) (s4_1 (·
   + ·) (vp x k) (s4_H fun j=>(pb j).1 x k)),(vi.add si).const_mul t,by
   simp_rw[abs_mul,Av,mul_comm _ |t|]
   exact s4_h ((Bq (vi.add si).abs (vi.abs.add si.abs) fun _=>s4_V ..).trans ((AG vi.abs
    si.abs).trans_le (by linarith))) (s4_k t),fun n=> ?_⟩
  rw[CQ,Bm vi si,vf,show H (fun x=>∑' j,P j x) n=∑' j,H (P j) n by
   simp_rw[s4_R];rw[Ah (sa.mono fun _ _=>by rw[ofReal_tsum,<-tsum_mul_right]),<-C1 (fun j=>s4_f (v:=
    fun x=>(P j x:ℂ)*Q (-n) x) ((AD.comp (pb j).2.1).mul (s4_3 (-n)))) (Ap (fun _=>AK fun _=>s4_o _)
    (fun j=>by simpa[s4_y,A8] using (pb j).2.2.1) bs)]]
  simp_rw[(pb _).2.2.2];by_cases hn:n=0;· simp[hn,s4_l,(o 0).2.2.1 (by norm_num),cf,ψ,hz (.inl (by
    norm_num :(0:ℝ)<=1/2))]
  set u:ℝ:=(Al (n 0):ℝ);have ua:u= |(n 0:ℝ)|:=by simp[u,<-Int.cast_abs]
  set z:=V β n* |t|;obtain⟨M,hM⟩:=exists_nat_gt (2*u+m);have u2:∀{j},M<=j->u/2^j<=1/2:=fun{j} hj=>
   (div_le_div_iff₀ (pow_pos two_pos j) two_pos).2 (by
    linarith[show(M:ℝ)<=2^j by
      exact_mod_cast M.lt_two_pow_self.le.trans (Nat.pow_le_pow_right Nat.zero_lt_two hj),s4_k (n 0:
       ℝ)])
  rw[tsum_eq_sum (s:=range M) fun j h=>by
    simp[cf,ψ,<-ua,hz (.inl (u2 (not_lt.1 (mt Bt.2 h))))],<-ofReal_sum,show ∑ j∈range M,cf j (n 0)=
     Ae z/z*(∑ j∈range M,ht (u/2^j))-∑ j∈range m,ht (u/2^j) by
    simp_rw[cf,ψ,show(Al (n 0):ℝ)=u from rfl,show α*u^β=z by
      dsimp only[α,z];rw[ua,s4_aI β hn,Cu Bb.le (s4_k _),mul_right_comm],mul_sub,CY,mul_comm _ (Ae
       z/z),<-Bz,mul_ite,mul_one,mul_zero,<-sum_filter];congr 2;ext;simp only[Finset.mem_filter,
     Bt];have:m<M:=Nat.cast_lt (α:=ℝ).1 (by linarith[s4_a3 hn]);omega,
   ts u M,ts u m,(o u).2.2.2 (ua▸s4_a3 hn),(o _).2.2.1 (u2 le_rfl),<-ofReal_add,<-Bw]
  congr 1;have:=(s4_aS (β:=β) hn).ne';simp only[sub_zero,mul_one,add_sub_cancel,s4_l,if_neg hn,z]
  rcases lt_or_gt_of_ne ht0 with g | g<;>[rw[abs_of_neg g,mul_neg,sin_neg];rw[s4_I g]]<;>field_simp
 refine⟨2*w,by
   linarith,fun t=>let⟨K,kp,ki,kb,kf⟩:=ko t;⟨K,kp,ki,kb.trans (by nlinarith[s4_k t]),kf,fun F fp fc
    fs=> ?_⟩⟩;obtain⟨M,hM,fM⟩:=s1_periodic_continuous_bounded fp fc;let G (x:s4_u):=∫ y,K y*F (s4_W
  (x 0-y 0)) ∂s4_c
 have ig:∀{B} {g:s4_b},0<=B->Continuous g->(∀y,|g y| <=B)->Ai (fun y=>K y*g y) s4_c/\ |∫ y,K y*g y
  ∂s4_c| <=w* |t| *B:=fun hB gc gb=>let i:=s4_a5 ki (B8 gc) (Aa _ gb)
   ⟨i,(BX _).trans ((Y (Bq i.norm (ki.norm.mul_const _) fun _=>by
     simpa[abs_mul] using s4_h (gb _) (s4_k _)) (BC ..)).trans (s4_n kb hB))⟩
 have gp:s4_v G:=fun _ m=>Ah (Aa _ fun _=>s4_m (K _* ·) ((s4_m F (s4_an (add_sub_right_comm
  ..))).trans (fp _ m)));have gc:Continuous G:=continuous_iff_continuousAt.2 fun x=>Cz (‖K ·‖*M) (A6
  fun _=>(ig hM (by fun_prop) fun _=>fM _).1.1) (A6 fun _=>Aa _ fun _=>by
   simpa[abs_mul] using s4_h (fM _) (s4_k _)) (ki.norm.mul_const M) (Aa _ fun _=>
  tendsto_const_nhds.mul ((fc.comp (by fun_prop)).tendsto x))
 have gf:∀n,H G n=(s4_l β t n:ℂ)*H F n:=fun n=>by
  simp_rw[s4_R,G,<-integral_complex_ofReal,<-BC,Bw,mul_assoc];rw[CH (s4_a5 (ki.comp_snd s4_c).ofReal
   (by have:=s4_3 (-n);fun_prop) (Aa _ fun _=>by simpa[s4_y,A8] using fM _)),<-kf];refine(Ah (Aa _
   fun y=>(Av _ _).trans (s4_m ((K y:ℂ)* ·) (show ∫ x,(F (s4_W (x 0-y 0)):ℂ)*Q (-n) x ∂s4_c=Q (-n) y
   *H F n from ?_)))).trans (by simp_rw[<-mul_assoc];rw[BC,<-s4_R K,<-s4_R F]);
    let q x:=(F x:ℂ)*Q (-n) x;have qc:Continuous q:=(AD.comp fc).mul (s4_3 _);have sh:∀l:ℂ→L[ℝ] ℝ,l
   (∫ x,q (x-y) ∂s4_c)=l (∫ x,q x ∂s4_c):=fun l=>(B4 l (s4_f (qc.comp (continuous_sub_right
   y)))).symm.trans ((s1_periodic_integral_shift (f:=l∘q) (fun x k=>s4_m l (by simp[q,fp x k,AX]))
   (-y)).trans (B4 l (s4_f qc)));rw[Ah (Aa _ fun x=>show(F (s4_W (x 0-y 0)):ℂ)*Q (-n) x=Q (-n) y*q
   (x-y) by
    rw[show s4_W (x 0-y 0)=x-y from s4_an rfl,show Q (-n) x=Q (-n) y*Q (-n) (x-y) by
      rw[<-s1_expMode_add_arg,add_sub_cancel]];dsimp only[q];ring),Av,s4_R];exact s4_m _ (CS (by
    simpa using sh Ax) (by simpa using sh imCLM))
 have eq:A7 β t F=G:=funext fun x=>((BB gp gc (Ap (fun _=>s4_o _) (fun n=>by
   rw[gf n,s4_y,AA,Ad];exact s4_n (s4_aT h0 h1.le t n).1 (s4_o _)) (fs.mul_left |t|)) x).1.trans
  (s4_H fun n=>by simp[gf n,s4_l,Q,mul_assoc])).symm
 have bb:BddAbove (range fun y=> |F y|):=⟨M,by rintro _ ⟨y,rfl⟩;exact fM y⟩;have s0:=(s4_k (F
  0)).trans (le_csSup bb ⟨0,rfl⟩)
 rw[eq];exact⟨fun _=>rfl,fun _=>(ig s0 (by fun_prop) fun _=>le_csSup bb ⟨_,rfl⟩).2.trans (s4_n (by
   nlinarith[s4_k t]) s0),fun η hη _ hF=>let⟨fn,fs',fd⟩:=Aj hη hF;
   let p:=s4_r (s4_r hC.le (s4_k t)) fn;
   (AM hη p p gp gc (fun _=>(ig fn (by fun_prop) fun _=>fs' _).2) fun x z=>by
    dsimp only[G];rw[<-A3 (ig hM (by fun_prop) fun _=>fM _).1 (ig hM (by fun_prop) fun _=>fM _).1];
     simp_rw[<-mul_sub]
    exact(ig (g:=fun y=>F _-F _) (by positivity) (by fun_prop) fun y=>by
      simpa[s4_W] using fd (s4_W (x 0-y 0)) (s4_W (z 0-y 0))).2.trans_eq (mul_assoc
     ..).symm).imp_right fun h=>(Y h) (by ring)⟩
private def s4_p (T : ℝ) (g : ℝ -> s4_b):Prop:=s4_O (Ab g) (s4_a T×ˢuniv)/\∀t∈s4_a T,s4_v (g t)
private lemma s4_au {R T : ℝ} (h : s4_a R ⊆ s4_a T) {g : ℝ -> s4_b} (p : s4_p T g):s4_p R g:=
 ⟨p.1.mono (AR h AQ),fun t m=>p.2 t (h m)⟩
private lemma s4_d {T t : ℝ} {g : ℝ -> s4_b} (h : s4_p T g) (a : t ∈ s4_a T):Continuous (g t):=
 h.1.comp_continuous (s4_Q.prodMk s4_am) fun _=>⟨a,trivial⟩
private lemma s4_L {T : ℝ} {g : ℝ -> s4_b} (j : s4_p T g):(∃r≥0,∀t∈s4_a T,∀x, |g t x| <=r)/\(∀f>0,∃e
 >0,∀s∈s4_a T,∀t∈s4_a T, |s-t| <e->∀x, |g s x-g t x| <=f)/\∀n,s4_O (fun t=>H (g t) n) (s4_a T):=by
 let q:Set (ℝ×s4_u):=s4_a T×ˢuniv.pi fun _=>Icc 0 1;have o:IsCompact q:=isCompact_Icc.prod (s4_a2
  fun _=>isCompact_Icc);have p:s4_O (Ab g) q:=j.1.mono (BG (Cs _))
 let k (x:s4_u):=s4_W (Int.fract (x 0));have h:∀x,k x∈univ.pi (fun _:Fin 1=>Icc (0:ℝ) 1)/\∀{t},t∈
  s4_a T->g t (k x)=g t x:=fun x=>⟨fun _ _=>⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,fun a=>(j.2
  _ a _ (s4_ah ⌊x 0⌋)).symm.trans (s4_m (g _) (s4_an (Int.fract_add_floor _)))⟩
 have m:∀f>0,∃e>0,∀s∈s4_a T,∀t∈s4_a T,|s-t| <e->∀x,|g s x-g t x| <=f:=fun f c=>
  let⟨e,d0,d⟩:=Metric.uniformContinuousOn_iff.1 (o.uniformContinuousOn_of_continuous p) f c;⟨e,d0,
   fun s i t a l x=>by
    rw[<-(h x).2 i,<-(h x).2 a];exact(d (s,k x) ⟨i,(h x).1⟩ (t,k x) ⟨a,(h x).1⟩ (max_lt l (by
      simpa))).le⟩
 exact⟨let⟨r,b⟩:=(B5 o) p;⟨max r 0,s4_9 ..,fun t a x=>((h x).2 a▸show |g t (k x)| <=r from b (t,k x)
  ⟨a,(h x).1⟩).trans (s4_U ..)⟩,m,fun n=>BY.2 fun t a f c=>let⟨e,d0,d⟩:=m _ (half_pos c);⟨e,d0,fun s
  i l=>by
   rw[dist_eq_norm,<-Aq (s4_f (s4_d j i)) (s4_f (s4_d j a))]
   exact((AN _ n).trans (s4_at (s4_f ((s4_d j i).sub (s4_d j a))) (d s i t a l))).trans_lt
    (half_lt_self c)⟩⟩
private lemma s4_be {u v : s4_b} (f : s4_v u) (g : Continuous u) (c : Continuous v) (d : Summable
 fun n => ‖H u n‖) (n : s4_i):H (fun x=>u x*v x) n=∑' p,H u p*H v (n-p):=by
 obtain⟨h,b⟩:=(B5 (s4_a2 fun _:Fin 1=>isCompact_Icc (a:=(0:ℝ)) (b:=1))) c.continuousOn;simp_rw
  [s4_R];have e:∀p,Continuous fun x=>H u p*Q p x*((v x:ℂ)*Q (-n) x):=fun p=>(s4_Q.mul (s4_3 p)).mul
  ((AD.comp c).mul (s4_3 (-n)));rw[Ah (Aa _ fun x=>by
   rw[Bw,(BB f g d x).2,mul_assoc,<-tsum_mul_right]),<-C1 (fun p=>s4_f (e p)) (Ap (fun _=>AK fun _=>
  s4_o _) (fun p=>(by
   have _:=s4_aa;exact(BE (s4_f (e p)).norm (Bn _) ((BF (Bj 1)).mono fun x m=>by
     simpa[s4_y,A8] using s4_h (b x fun i _=>Ch (m i trivial)) (s4_o _))).trans (by simp)))
  (d.mul_right h))]
 exact s4_H fun p=>(Ah (Aa _ fun x=>by
   rw[mul_assoc (H u p),mul_left_comm (Q p x),<-CR,show p+ -n= -(n-p) by abel])).trans ((Av
  ..).trans (by rw[<-s4_R v (n-p),<-s4_R u p]))
private lemma s4_bp {u : ℕ -> s4_b} {v : s4_b} {b : ℕ -> ℝ} (c : ∀ k, Continuous (u k)) (a :
 Continuous v) (e : Bx b Bg (nhds 0)) (d : ∀ k x, |u k x - v x| <= b k) (n : s4_i):Bx (fun k=>H (u
 k) n) Bg (nhds (H v n)):=tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _=>s4_o _) (fun k=>
 by rw[<-Aq (s4_f (c k)) (s4_f a)];exact(AN _ n).trans (s4_at (s4_f ((c k).sub a)) (d k))) e)
private lemma s4_a8 {b B : ℝ} (a : 0 < b) (e : 0 <= B) {u : ℕ -> s4_b} {v : s4_b} (f : s4_v v) (g :
 Continuous v) (c : ∀ k, s4_q b (u k) /\ s4_e b (u k) <= B) (d : ∀ x, Bx (u · x) Bg (nhds (v x))):
 s4_q b v/\s4_e b v<=2*B:=(AM a e e f g (fun x=>s4_aQ (d x).abs fun k=>((Aj a (c k).1).2.1 x).trans
 (c k).2) fun x y=>s4_aQ ((d x).sub (d y)).abs fun k=>((Aj a (c k).1).2.2 x y).trans (s4_n (c k).2
 (by positivity))).imp_right fun h=>(Y h) (two_mul B).symm
private lemma s4_a9 {a : ℝ} (h : 0 < a):s4_q a 0/\s4_e a 0=0:=
 let z:=AM (v:=0) h le_rfl le_rfl (fun _ _=>rfl) s4_Q (by simp) fun _ _=>by simp
 ⟨z.1,le_antisymm (by simpa using z.2) (Aj h z.1).1⟩
private lemma s4_G {a : ℝ} (h : 0 < a) {u v : s4_b} (d : s4_q a u) (c : s4_q a v):s4_q a (fun x=>u x
 -v x)/\s4_e a (fun x=>u x-v x)<=s4_e a u+s4_e a v:=by
 have b:=Cr c;simpa only[sub_eq_add_neg,b.2] using A9 h d b.1
private lemma s4_bq {R a b : ℝ} (d : |a| <= R) (c : |b| <= R): |a^2+a*b+b^2| <=3*R^2:=abs_le.2 (by
 have:=sq_le_sq.2 (d.trans (le_abs_self R));have:=sq_le_sq.2 (c.trans (le_abs_self R));exact⟨by
   nlinarith[sq_nonneg (a+b)],by nlinarith[sq_nonneg (a-b)]⟩)
private lemma s4_ao {R a b : ℝ} (d : |a| <= R) (c : |b| <= R): |a^3-b^3| <=3*R^2* |a-b| :=(by ring :
 a^3-b^3=(a^2+a*b+b^2)*(a-b))▸(abs_mul ..).trans_le (s4_n (s4_bq d c) (s4_k _))
private lemma s4_br {d R : ℝ} (e : 0 < d) (s : 0 <= R) {u v : s4_b} (j : s4_q d u) (i : s4_q d v) (g
 : ∀ x, |u x| <= R) (f : ∀ x, |v x| <= R):s4_q d (fun x=>u x^3-v x^3)/\s4_e d (fun x=>u x^3-v x^3)<=
 6*R*(R+s4_e d u+s4_e d v)*s4_e d (fun x=>u x-v x):=by
 have o:=Aj e j;have n:=Aj e i;have k:=Aj e (s4_G e j i).1;have r:=o.1;have q:=n.1;have l:=k.1;
  refine(AM e (by positivity :0<=3*R^2*s4_e d (fun x=>u x-v x)) (by positivity :0<=(3*R^2+3*R*(s4_e
  d u+s4_e d v))*s4_e d (fun x=>u x-v x)) (fun x m=>by simp[j.1 x m,i.1 x m]) ((j.2.1.pow 3).sub
  (i.2.1.pow 3)) (fun x=>(s4_ao (g x) (f x)).trans (s4_h (k.2.1 x) (by positivity))) fun x y=>
  ?_).imp_right fun h=>h.trans (by nlinarith[s4_r s (s4_r (add_nonneg r q) l)]);have p:∀{a b c},|a|
  <=R-> |b| <=R-> |c| <=R-> |a+b+c| <=3*R:=fun a b c=>abs_le.2 ⟨by
   linarith[(abs_le.1 a).1,(abs_le.1 b).1,(abs_le.1 c).1],by
     linarith[(abs_le.1 a).2,(abs_le.1 b).2,(abs_le.1 c).2]⟩;change |u x^3-v x^3-(u y^3-v y^3)| <=_;
  rw[show u x^3-v x^3-(u y^3-v y^3)=(u x^2+u x*v x+v x^2)*(u x-v x-(u y-v y))+(u y-v y)*((u x+u y+v
  x)*(u x-u y)+(u y+v x+v y)*(v x-v y)) by ring];refine((s4_V ..).trans (s4_w ((abs_mul ..).trans_le
  (mul_le_mul (s4_bq (g x) (f x)) (k.2.2 x y) (s4_k _) (by positivity))) ((abs_mul ..).trans_le
  (mul_le_mul (k.2.1 y) ((s4_V ..).trans (s4_w ((abs_mul ..).trans_le (mul_le_mul (p (g x) (g y) (f
  x)) (o.2.2 x y) (s4_k _) (by positivity))) ((abs_mul ..).trans_le (mul_le_mul (p (g y) (f x) (f
  y)) (n.2.2 x y) (s4_k _) (by positivity))))) (s4_k _) l)))).trans_eq ?_;dsimp only[s4_e];ring
private lemma s4_ap {T : ℝ} (d : 0 <= T) {κ : ℝ -> s4_i -> ℝ} (a : ∀ n, Continuous (κ · n)) {g : ℝ
 -> s4_b} (e : s4_p T g) {t : ℝ} (c : t ∈ s4_a T) (n : s4_i):s4_az (fun b=>(κ (t-b) n:ℂ)*H (g b) n)
 Ar 0 t:=(((AD.comp ((a n).comp (s4_Q.sub s4_am))).continuousOn.mul ((s4_L e).2.2 n)).mono (AF ⟨by
 linarith,d⟩ c)).intervalIntegrable
private lemma s4_bs {A : ℝ} {u : ℕ -> ℝ} (a : ∀ j, |u (j + 1) - u j| <= A * (1 / 2) ^ j):Bx u Bg
 (nhds (u 0+∑' j,(u (j+1)-u j)))/\∀k, |u k-(u 0+∑' j,(u (j+1)-u j))| <=2*A*(1/2)^k:=by
 have b:=s4_4.1.mul_left A;have f:=Ap (fun _=>s4_o _) (fun j=>(Ad _).trans_le (a j)) b;have e:=(A2
  f)
 have c:∀k,u 0+∑ j∈range k,(u (j+1)-u j)=u k:=fun k=>by
   induction k with | zero=>simp | succ j h=>rw[BI,<-add_assoc,h,add_sub_cancel]
 refine⟨((HasSum.tendsto_sum_nat e.hasSum).const_add _).congr c,fun k=> ?_⟩;have d:=(s4_a1 k).2 f;
  have g:=(s4_a1 k).2 b;rw[<-c,add_sub_add_left_eq_sub,<-e.sum_add_tsum_nat_add k,
  sub_add_cancel_left,abs_neg,<-Ad];refine(Y ((norm_tsum_le_tsum_norm d).trans (d.tsum_le_tsum (fun
  j=>(Ad _).trans_le (a (j+k))) g))) ?_
 calc (∑' j,A*(1/2:ℝ)^(j+k))=∑' j,A*(1/2)^k*(1/2:ℝ)^j:=s4_H fun j=>by rw[pow_add];ring
  _=2*A*(1/2)^k:=by rw[s4_ax,s4_4.2.1];ring
private def s4_aL (T : ℝ) (g : ℝ -> s4_b):Prop:=s4_p T g/\∃a:ℕ,∀t∈s4_a T,∀n,(a:ℤ)< |n 0| ->H (g t) n
 =0
private def s4_D (T M a : ℝ) (f : ℝ -> s4_b):Prop:=s4_aL T f/\∀t∈s4_a T,s4_q a (f t)/\s4_e a (f t)<=
 M
private def s4_ba (a : (ℝ -> s4_b) -> ℝ -> s4_b):ℕ->ℝ->s4_b | 0=>0 | k+1=>a (s4_ba a k)
private lemma s4_bE {β C T M η : ℝ} (h0 : 0 < β) (h1 : β < 1) (hC : 0 < C) (hT : 0 < T) (hM : 0 < M)
 (a4 : 0 < η) (hη1 : η <= 1) (hs0 : 600 * C * T ^ 2 * M ^ 2 <= 1) (hS : ∀ t F, s4_v F -> Continuous
 F -> (Summable fun n => ‖H F n‖) -> ∀ α, 0 < α -> α <= 1 -> s4_q α F ->s4_q α (A7 β t F) /\ s4_e α
 (A7 β t F) <= C * |t| * s4_e α F):∃W:(ℝ->s4_b)->ℝ->s4_b,(∀f,s4_D T M η f->s4_p T (W f)/\(∀x,W f 0 x
 =0)/\(∀t∈s4_a T,s4_q η (W f t)/\s4_e η (W f t)<=2*M)/\(∀{L},0<=L->(∀t∈s4_a T,s4_q 1 (f t)/\s4_e 1
 (f t)<=L)->∀t∈s4_a T,s4_q 1 (W f t)/\s4_e 1 (W f t)<=2*L)/\∀t∈s4_a T,∀n,H (W f t) n= -∫ i in 0..t,
 (s4_l β (t-i) n:ℂ)*H (fun y=>(f i y+W f i y)^3) n)/\∀{a3 w δ},s4_D T M η a3->s4_D T M η w->0<=δ->(∀
 t∈s4_a T,s4_e η (fun x=>a3 t x-w t x)<=δ)->∀t∈s4_a T,s4_e η (fun x=>W a3 t x-W w t x)<=2*δ:=by
 have sj:∀{t},t∈s4_a T->uIcc 0 t⊆s4_a T:=fun d=>AF ⟨by linarith,hT.le⟩ d
 have smf:∀{v:s4_b} {R:ℕ},(∀n,(R:ℤ)< |n 0| ->H v n=0)->Summable fun n=>‖H v n‖:=fun{v R} hz=>
  summable_of_ne_finset_zero (s:=s4_ac R) fun _ m=>by simp[hz _ (not_le.1 (mt s4_aj.2 m))]
 let du (g:ℝ->s4_b) t x:= -∫ i in 0..t,A7 β (t-i) (g i) x
 have dup:∀{g},s4_aL T g->s4_aL T (du g)/\(∀t∈s4_a T,∀n,H (du g t) n= -∫ i in 0..t,(s4_l β (t-i) n:
  ℂ)*H (g i) n)/\∀{α B},0<α->α<=1->0<=B->(∀i∈s4_a T,s4_q α (g i)/\s4_e α (g i)<=B)->∀t∈s4_a T,s4_q α
  (du g t)/\s4_e α (du g t)<=4*C*T^2*B:=fun{g} ⟨gp,R,hz⟩=>by
  have fc:=(s4_L gp).2.2;have fe:∀{i},i∈s4_a T->∀s x,A7 β s (g i) x=∑ n∈s4_ac R,((s4_l β s n:ℂ)*H (g
   i) n*Q n x).re:=fun h _ _=>(tsum_eq_sum (s:=s4_ac R) fun _ m=>by
    simp[hz _ h _ (not_le.1 (mt s4_aj.2 m))]).trans (AS rfl fun _ _=>by simp[s4_l,Q,mul_assoc]);have
   fi:∀{t},t∈s4_a T->∀n x,s4_az (fun i=>(s4_l β (t-i) n:ℂ)*H (g i) n*Q n x) Ar 0 t:=fun d n _=>
   (s4_ap hT.le (s4_6 β) gp d n).mul_const _
  have se:∀{t},t∈s4_a T->∀x,du g t x=∑ n∈s4_ac R,(-(∫ i in 0..t,(s4_l β (t-i) n:ℂ)*H (g i) n)*Q n
   x).re:=fun{t} d x=>by
   rw[show du g t x= -∫ i in 0..t,_ from rfl,Ay fun _ h=>fe (sj d h) _ x,Di fun n _=>show s4_az (fun
    i=>((s4_l β (t-i) n:ℂ)*H (g i) n*Q n x).re) Ar 0 t from⟨Bh Ax (fi d n x).1,(Bh Ax) (fi d n
    x).2⟩,<-sum_neg_distrib]
   refine AS rfl fun n _=>by
    simp_rw[← Complex.reCLM_apply];rw[BT Ax (fi d n x),Ca,Dj,<-CG,neg_mul];rfl
  have dp:s4_p T (du g):=⟨(continuous_finsetSum (s4_ac R) fun n _=>Br.comp (((Dg (f:=fun r i=>(s4_l
   β (r-i) n:ℂ)*H (g (max (-T) (min T i))) n) (show Continuous fun q:ℝ×ℝ=>_ from(AD.comp ((s4_6 β
   n).comp (continuous_fst.sub s4_aP))).mul ((fc n).comp_continuous ((s4_Q:Continuous fun _:ℝ×ℝ=> -
   T).max ((s4_Q:Continuous fun _:ℝ×ℝ=>T).min s4_aP)) fun _=>⟨s4_U ..,max_le (by linarith)
   (min_le_left ..)⟩)) s4_am).neg.comp continuous_fst).mul ((s4_3 n).comp
   s4_aP))).continuousOn.congr fun p hp=>(se hp.1 p.2).trans (AS rfl fun n _=>s4_m (fun z:ℂ=>(-z*Q n
   p.2).re) (Ay fun _ h=>by rw[min_eq_right (sj hp.1 h).2,max_eq_right (sj hp.1 h).1])),fun _ d _
   _=>by simp only[se d,AX]⟩;have zt:∀{t},t∈s4_a T->∀{n},(R:ℤ)< |n 0| -> -∫ i in 0..t,(s4_l β (t-i)
   n:ℂ)*H (g i) n=0:=fun{t} d {n} hn=>neg_eq_zero.2 ((Ay fun i hτ=>show(s4_l β (t-i) n:ℂ)*H (g i) n=
   0 by rw[hz i (sj d hτ) n hn,mul_zero]).trans Dk);have df (t) (d:t∈s4_a T) (n):H (du g t) n=_:=
   (s4_m (H · n) (funext (se d))).trans ((BW _ (fun _ h=>s4_aj.2 (by simpa using s4_aj.1 h)) _ (fun
   m _=>by
    rw[map_neg,neg_inj,show(s4_as) (∫ i in 0..t,(s4_l β (t-i) m:ℂ)*H (g i) m)=_ from(BT (Cw CE)
     (s4_ap hT.le (s4_6 β) gp d m)).symm];exact Ay fun i _=>by
      change _=s4_as _;rw[map_mul,BJ,<-Cj];congr 2;dsimp only[s4_l];exact if mz:m=0 then by
        simp[mz] else by rw[if_neg (neg_eq_zero.not.2 mz),if_neg mz,(s4_5 h0 m).2.1]) n).trans (if
   h:n∈s4_ac R then if_pos h else(if_neg h).trans (zt d (not_le.1 (mt s4_aj.2 h))).symm))
  refine⟨⟨dp,R,fun t d _ hn=>(df t d _).trans (zt d hn)⟩,df,fun{α B} hα hα1 hB gb t d=> ?_⟩;have si:
   ∀x,s4_az (fun i=>A7 β (t-i) (g i) x) Ar 0 t:=fun x=>IntervalIntegrable.congr (fun _ h=>(fe (sj d
   (AY h)) _ x).symm) ⟨Cf _ fun n _=>(Bh Ax) (fi d n x).1,Cf _ fun n _=>(Bh Ax) (fi d n x).2⟩
  have sh {i} (hτ:i∈Ak 0 t):s4_q α _/\s4_e α _<=2*C*T*B:=
   let h':=sj d (AY hτ);(hS _ _ (gp.2 i h') (s4_d gp h') (smf (hz i h')) α hα hα1 (gb i
    h').1).imp_right fun b=>
    b.trans ((mul_le_mul (s4_h (show |t-i| <=2*T from(abs_sub ..).trans (by
      linarith[abs_le.2 d,abs_le.2 h'])) hC.le) (gb i h').2 (Aj hα (gb i h').1).1 (by
      positivity)).trans_eq (by ring))
  have bd {D} {q:ℝ->ℝ} (hD:0<=D) (qb:∀i∈Ak 0 t,|q i| <=2*C*T*B*D): |-∫ i in 0..t,q i| <=2*C*T^2*B*
   D:=((abs_neg _).trans_le (B2 fun i hτ=>(Ad _).trans_le (qb i hτ))).trans (by
    rw[sub_zero];exact(s4_h (abs_le.2 d) (by positivity)).trans_eq (by ring))
  exact(AM hα (by positivity :0<=2*C*T^2*B) (by positivity :0<=2*C*T^2*B) (dp.2 t d) (s4_d dp d)
   (fun x=>by
    simpa only[mul_one] using bd s4_aA fun _ h=>by
      simpa using ((Aj hα (sh h).1).2.1 x).trans (sh h).2) fun x y=>by
    dsimp only[du];rw[neg_sub_neg,<-neg_sub,<-B7 (si x) (si y)];exact bd (by positivity) fun _ h=>
     ((Aj hα (sh h).1).2.2 x y).trans (s4_n (sh h).2 (by positivity))).imp_right fun h=>(Y h) (by
    ring)
 let cb (f v:ℝ->s4_b) s y:=(f s y+v s y)^3;let Φ f v:=du (cb f v)
 let it f:=s4_ba (Φ f)
 let W f t x:=it f 0 t x+∑' k,(it f (k+1) t x-it f k t x);have cp:0<=C*T^2*M^2:=by positivity
 have bm:∀{f v},s4_aL T f->s4_aL T v->s4_aL T (cb f v):=fun{f v} ⟨p1,R1,z1⟩ ⟨p2,R2,z2⟩=>by
  have ml:∀{a b:s4_b} {A B:ℕ},s4_v a->Continuous a->Continuous b->(∀n,(A:ℤ)< |n 0| ->H a n=0)->(∀n,
   (B:ℤ)< |n 0| ->H b n=0)->∀n,((A+B:ℕ):ℤ)< |n 0| ->H (fun x=>a x*b x) n=0:=fun{a b A B} ap ac bc za
   zb n hn=>(s4_be ap ac bc (smf za) n).trans ((s4_H fun p=>if g:(A:ℤ)< |p 0| then by
    simp[za p g] else by
    have q:=s4_V (p 0) (n 0-p 0);rw[add_sub_cancel]at q;have:(A:ℤ)+B< |n 0|:=by
      {exact_mod_cast hn};rw[zb (n-p) (by simp only[BK];omega),mul_zero]).trans tsum_zero)
  set R:=max R1 R2;refine⟨⟨(p1.1.add p2.1).pow 3,fun t d x m=>by
    simp[cb,p1.2 t d x m,p2.2 t d x m]⟩,R+(R+R),fun t d n hn=> ?_⟩
  have uc:=(s4_d p1 d).add (s4_d p2 d);have up:s4_v fun x=>f t x+v t x:=fun x m=>by
    simp[p1.2 t d x m,p2.2 t d x m]
  have uz:∀p,(R:ℤ)< |p 0| ->H (fun x=>f t x+v t x) p=0:=fun p h=>by
   rw[Bm (s4_f (s4_d p1 d)) (s4_f (s4_d p2 d)),z1 t d p (s4_aF (by exact_mod_cast s4_U ..) h),z2 t d
    p (s4_aF (by exact_mod_cast s4_9 ..) h),add_zero]
  simpa only[cb,pow_succ,pow_zero,one_mul,mul_assoc] using ml up uc (show Continuous fun y=>(f t y+
   v t y)*(f t y+v t y) from uc.mul uc) uz (ml up uc uc uz uz) n hn
 have ub:∀{f v},s4_D T M η f->s4_D T M η v->∀t∈s4_a T,∀x,|f t x+v t x| <=2*M:=fun a b t d x=>(s4_V
  ..).trans (by
   linarith[((Aj a4 (a.2 t d).1).2.1 x).trans (a.2 t d).2,((Aj a4 (b.2 t d).1).2.1 x).trans (b.2 t
    d).2])
 have df:∀{a3 w v₁ v₂ A B},s4_D T M η a3->s4_D T M η w->s4_D T M η v₁->s4_D T M η v₂->0<=A->0<=B->(∀
  t∈s4_a T,s4_e η (fun x=>a3 t x-w t x)<=A)->(∀t∈s4_a T,s4_e η (fun x=>v₁ t x-v₂ t x)<=B)->∀t∈s4_a
  T,s4_e η (fun x=>Φ a3 v₁ t x-Φ w v₂ t x)<=(A+B)/2:=fun{a3 w v₁ v₂ A B} a1 a2 k1 k2 hA hB af bv t
  d=>by
  have b1:=bm a1.1 k1.1;have b2:=bm a2.1 k2.1;obtain⟨R1,z1⟩:=b1.2;obtain⟨R2,z2⟩:=b2.2
  have dd:=dup (g:=fun s y=>cb a3 v₁ s y-cb w v₂ s y) ⟨⟨b1.1.1.sub b2.1.1,fun s hs y m=>s4_1 (· - ·)
   (b1.1.2 s hs y m) (b2.1.2 s hs y m)⟩,max R1 R2,fun s hs n h=>by
   rw[Aq (s4_f (s4_d b1.1 hs)) (s4_f (s4_d b2.1 hs)),z1 s hs n (s4_aF (by exact_mod_cast s4_U ..)
    h),z2 s hs n (s4_aF (by exact_mod_cast s4_9 ..) h),sub_self]⟩
  have d1:=dup b1;have d2:=dup b2;have c1:=s4_d d1.1.1 d;have c2:=s4_d d2.1.1 d;have c3:=s4_d dd.1.1
   d
  rw[show(fun x=>Φ a3 v₁ t x-Φ w v₂ t x)=du (fun s y=>cb a3 v₁ s y-cb w v₂ s y) t from funext fun
   x=>sub_eq_zero.1 (C6 (fun y m=>by simp[d1.1.1.2 t d y m,d2.1.1.2 t d y m,dd.1.1.2 t d y m])
   ((c1.sub c2).sub c3) (fun n=>by
    have e:=(B7 (s4_ap hT.le (s4_6 β) b1.1 d n) (s4_ap hT.le (s4_6 β) b2.1 d n)).symm.trans (Ay fun
     i hτ=>by rw[<-mul_sub,<-Aq (s4_f (s4_d b1.1 (sj d hτ))) (s4_f (s4_d b2.1 (sj d hτ)))])
    rw[show H (_-_) n=_ from Aq (s4_f (c1.sub c2)) (s4_f c3) n,show H (_-_) n=_ from Aq (s4_f c1)
     (s4_f c2) n,d1.2.1 t d n,d2.2.1 t d n,dd.2.1 t d n,<-e];ring) x)]
  exact(dd.2.2 (B:=72*M^2*(A+B)) a4 hη1 (by positivity) (fun s a=>by
   have u1:=A9 a4 (a1.2 s a).1 (k1.2 s a).1;have u2:=A9 a4 (a2.2 s a).1 (k2.2 s a).1
   have ds:s4_e η (fun y=>a3 s y+v₁ s y-(w s y+v₂ s y))<=A+B:=by
     simpa only[s4_aD] using (A9 a4 (s4_G a4 (a1.2 s a).1 (a2.2 s a).1).1 (s4_G a4 (k1.2 s a).1
      (k2.2 s a).1).1).2.trans (s4_w (af s a) (bv s a))
   exact(s4_br a4 (by positivity) u1.1 u2.1 (ub a1 k1 s a) (ub a2 k2 s a)).imp_right fun h=>h.trans
    ((mul_le_mul (by
     nlinarith[hM,show s4_e η (fun y=>a3 s y+v₁ s y)+s4_e η (fun y=>w s y+v₂ s y)<=4*M by
       linarith[u1.2,u2.2,(a1.2 s a).2,(k1.2 s a).2,(a2.2 s a).2,(k2.2 s a).2]]) ds (Aj a4 (s4_G a4
    u1.1 u2.1).1).1 (by positivity :0<=72*M^2)).trans_eq (by ring))) t d).2.trans (by
     nlinarith[s4_r cp (add_nonneg hA hB)])
 have sh:∀{f v α L},s4_D T M η f->s4_D T M η v->0<α->α<=1->0<=L->(∀t∈s4_a T,(s4_q α (f t)/\s4_e α (f
  t)<=L)/\s4_q α (v t)/\s4_e α (v t)<=L)->∀t∈s4_a T,s4_q α (Φ f v t)/\s4_e α (Φ f v t)<=L:=fun{f v α
  L} o hv a0 a1 hL hb t d=>((dup (bm o.1 hv.1)).2.2 (B:=48*M^2*L) a0 a1 (by positivity) (fun s a=>by
   have u:=A9 a0 (hb s a).1.1 (hb s a).2.1;have c:=Aj a0 u.1;have m:=u.2.trans (s4_w (hb s a).1.2
    (hb s a).2.2);have r0:0<=3*(2*M)^2:=by positivity
   exact(AM a0 (by positivity :0<=24*M^2*L) (by positivity :0<=24*M^2*L) (fun x k=>by
     simp[u.1.1 x k]) (u.1.2.1.pow 3) (fun x=>by
     have b:=s4_ao (ub o hv s a x) (show |(0:ℝ)| <=2*M by rw[abs_zero];positivity);simp only
      [zero_pow (by norm_num :3≠0),sub_zero]at b;exact b.trans ((s4_h ((c.2.1 x).trans m)
      r0).trans_eq (by ring))) fun x y=>(s4_ao (ub o hv s a x) (ub o hv s a y)).trans ((s4_h ((c.2.2
    x y).trans (s4_n m (by positivity))) r0).trans_eq (by
     set D:=Ag (∑ j:Fin 1,(x j-y j)^2)^α;ring))).imp_right fun h=>(Y h) (by ring)) t d).imp_right
    fun h=>h.trans (by nlinarith[s4_r cp hL])
 have z0:s4_D T M η 0:=⟨⟨⟨s4_aY,fun _ _ _ _=>rfl⟩,0,fun _ _ _ _=>by simp[H]⟩,fun _ _=>(s4_a9
  a4).imp_right fun h=>h.trans_le hM.le⟩
 have io:∀{f},s4_D T M η f->∀k,s4_D T M η (it f k)/\∀t∈s4_a T,s4_e η (fun x=>it f (k+1) t x-it f k t
  x)<=M*(1/2)^k:=fun{f} o k=>by
  have sm:∀{v},s4_D T M η v->s4_D T M η (Φ f v):=fun hv=>⟨(dup (bm o.1 hv.1)).1,sh o hv a4 hη1 hM.le
   fun s hs=>⟨o.2 s hs,hv.2 s hs⟩⟩
  induction k with
  | zero=>exact⟨z0,fun t d=>by
     simpa only[it,s4_ba,Pi.zero_apply,sub_zero,pow_zero,mul_one] using ((sm z0).2 t d).2⟩
  | succ k ih=>exact⟨sm ih.1,fun t d=>(df o o (sm ih.1) ih.1 le_rfl (by positivity) (fun s _=>by
     rw[show(fun x=>f s x-f s x)=0 from funext fun _=>sub_self _];exact(s4_a9 a4).2.le) ih.2 t
    d).trans_eq (by rw[pow_succ];ring)⟩
 have bd {f} (o:s4_D T M η f) (k) (t) (d:t∈s4_a T) (x):=((Aj a4 (s4_G a4 ((io o (k+1)).1.2 t d).1
  ((io o k).1.2 t d).1).1).2.1 x).trans ((io o k).2 t d);have tl {f} (o:s4_D T M η f) (t) (d:t∈s4_a
  T) (x):=s4_bs (u:=fun k=>it f k t x) fun k=>bd o k t d x;have wp {f} (o:s4_D T M η f):s4_p T (W
  f):=⟨continuousOn_const.add (continuousOn_tsum (fun k=>(io o (k+1)).1.1.1.1.sub (io o k).1.1.1.1)
  (s4_4.1.mul_left M) fun k p hp=>bd o k p.1 hp.1 p.2),fun t d x m=>s4_1 (·+·) rfl (s4_H fun k=>
  s4_1 (· - ·) ((io o (k+1)).1.1.1.2 t d x m) ((io o k).1.1.1.2 t d x m))⟩
 refine⟨W,fun f o=>let p:=wp o;⟨p,fun x=>by
   simp[W,show ∀k,it f k 0 x=0 from fun k=>by
     induction k with | zero=>rfl | succ=>simp[it,s4_ba,Φ,du]],fun t d=>s4_a8 a4 hM.le (p.2 t d)
    (s4_d p d) (fun k=>(io o k).1.2 t d) (fun x=>(tl o t d x).1),fun hL fL t d=>s4_a8 one_pos hL
    (p.2 t d) (s4_d p d) (fun k=>by
   induction k generalizing t with
   | zero=>exact(s4_a9 one_pos).imp_right fun h=>h.trans_le hL
   | succ k ih=>exact sh o (io o k).1 one_pos le_rfl hL (fun s a=>⟨fL s a,ih s a⟩) t d) (fun x=>(tl
     o t d x).1),
  fun t d n=> ?_⟩,fun{a3 w δ} a1 a2 hδ af t d=>(s4_a8 a4 hδ (fun x m=>by
    simp[(wp a1).2 t d x m,(wp a2).2 t d x m]) ((s4_d (wp a1) d).sub (s4_d (wp a2) d)) (fun k=>by
    induction k generalizing t with
    | zero=>rw[show(fun x=>it a3 0 t x-it w 0 t x)=0 from funext fun _=>sub_self 0];exact(s4_a9
      a4).imp_right fun e=>e.trans_le hδ
    | succ k ih=>exact⟨(s4_G a4 ((io a1 (k+1)).1.2 t d).1 ((io a2 (k+1)).1.2 t d).1).1,(df a1 a2 (io
      a1 k).1 (io a2 k).1 hδ hδ af (fun s a=>(ih s a).2) t d).trans_eq (by ring)⟩)
   fun x=>(tl a1 t d x).1.sub (tl a2 t d x).1).2⟩
 have gp:s4_p T (cb f (W f)):=⟨(o.1.1.1.add (wp o).1).pow 3,fun s hs x m=>by
   simp[cb,o.1.1.2 s hs x m,(wp o).2 s hs x m]⟩;refine tendsto_nhds_unique ((BZ 1).2 (s4_bp (fun k=>
  s4_d (io o k).1.1.1 d) (s4_d (wp o) d) (s4_4.2.2 (2*M)) (fun k x=>(tl o t d x).2 k) n)) ?_;simp_rw
  [show ∀k,H (it f (k+1) t) n=_ from fun k=>(dup (bm o.1 (io o k).1.1)).2.1 t d n];refine(
  tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _=>s4_o _) (fun k=> ?_) (s4_4.2.2 (2*T*(54*
  M^3)* |t|)))).neg;rw[<-B7 (s4_ap hT.le (s4_6 β) (bm o.1 (io o k).1.1).1 d n) (s4_ap hT.le (s4_6 β)
  gp d n)];refine(Y (B2 (C:=2*T*(54*M^3)*(1/2)^k) fun i hτ=> ?_)) (by rw[sub_zero];ring)
 have j:=sj d (AY hτ);have bk:=(bm o.1 (io o k).1.1).1;rw[<-mul_sub,s4_y,AA,Ad,<-Aq (s4_f (s4_d bk
  j)) (s4_f (s4_d gp j))]
 exact(mul_le_mul ((s4_aT h0 h1.le _ n).1.trans ((abs_sub ..).trans (by
   linarith[abs_le.2 d,abs_le.2 j]: _<=2*T))) ((AN _ n).trans (s4_at (s4_f ((s4_d bk j).sub (s4_d gp
  j))) fun x=>by
  have wM: |W f i x| <=M:=s4_aQ (tl o i j x).1.abs fun l=>((Aj a4 ((io o l).1.2 i j).1).2.1 x).trans
   ((io o l).1.2 i j).2
  exact(s4_ao (R:=3*M) ((ub o (io o k).1 i j x).trans (by linarith)) ((s4_V ..).trans (by
    linarith[wM,((Aj a4 (o.2 i j).1).2.1 x).trans (o.2 i j).2]))).trans (by
    rw[add_sub_add_left_eq_sub];exact s4_h ((tl o i j x).2 k) (by positivity)))) (s4_o _) (by
    positivity)).trans_eq (by ring)
private lemma s4_bt {r α T C₀ : ℝ} (u : 0 <= T) (y : 0 <= C₀) {f : ℝ -> s4_E} {B : ℝ -> ℝ} {κ : ℝ ->
 s4_i -> ℝ} (e : ∀ n, s4_O (f · n) (s4_a T)) (x : AL B (s4_a T)) (i : ∀ n, Continuous (κ · n)) (j :
 ∀ s, |s| <= 2 * T -> ∀ n, |κ s n| <= C₀ * O n ^ (-α)) (p : ∀ a ∈ s4_a T, ∀ z : Finset s4_i, ∑ n ∈
 z, O n ^ (2 * r) * ‖f a n‖ ^ 2 <= B a) {t : ℝ} (o : t ∈ s4_a T):(Summable fun n=>O n^(2*(r+α))*‖∫ a
 in 0..t,(κ (t-a) n:ℂ)*f a n‖^2)/\Ag (∑' n,O n^(2*(r+α))*‖∫ a in 0..t,(κ (t-a) n:ℂ)*f a n‖^2)<=C₀*Ag
 (|t| *∫ a in Ak 0 t,B a):=by
 have c:Ak 0 t⊆s4_a T:=AY.trans (AF ⟨by linarith,u⟩ o);have _:CX (Ar.restrict (Ak 0 t)):=⟨by simp⟩
 have d:∀{g:ℝ->ℝ},s4_O g (s4_a T)->An g 2 (Ar.restrict (Ak 0 t)):=fun g=>
  let⟨M,b⟩:=(B5 isCompact_Icc) g;.of_bound ((g.mono c).aestronglyMeasurable s4_aB) M ((BF
   s4_aB).mono fun _ h=>b _ (c h))
 have w:0<=∫ a in Ak 0 t,B a:=CT s4_aB fun a h=>by simpa using p a (c h) ∅
 have k:∀z:Finset s4_i,∑ n∈z,O n^(2*(r+α))*‖∫ a in 0..t,(κ (t-a) n:ℂ)*f a n‖^2<=(C₀*Ag (|t| *∫ a in
  Ak 0 t,B a))^2:=fun z=>by
  have m:∀n∈z,AL (fun a=>O n^(2*r)*‖f a n‖^2) (Ak 0 t):=fun n _=>((AU (d (e n).norm)).const_mul _);
   rw[s4_z,A5 (s4_r (s4_k t) w),<-mul_assoc];refine(Ct fun n _=> ?_).trans (by
    rw[<-Bz,<-integral_finsetSum z m];exact s4_h (Bl (Cf z m) (x.mono_set c) s4_aB fun _ h=>p _ (c
     h) z) (by positivity))
  have l:=d (e n).norm
  have q:=Dp.trans ((Bl (B9.1 (BU (d ((AD.comp ((i n).comp (s4_Q.sub s4_am))).continuousOn.mul (e
   n)).norm) one_le_two)) ((B9.1 (BU l one_le_two)).const_mul _) s4_aB fun _ h=>by
    simpa[s4_y] using s4_n (j _ ((abs_sub ..).trans (by linarith[abs_le.2 o,abs_le.2 (c h)])) n)
     (s4_o _)).trans (Av ..).le)
  have v:(∫ a in Ak 0 t,‖f a n‖)^2<= |t| *∫ a in Ak 0 t,‖f a n‖^2:=by
   have h:=s4_F (AK fun _=>s4_o _) (by simpa using s4_bd l (memLp_const 1)) 2;simpa[s4_z,A5 (AK fun
    _=>s4_s _),AB.real,CJ,mul_comm _ |t|] using h
  calc _<=O n^(2*(r+α))*(C₀*O n^(-α)*∫ a in Ak 0 t,‖f a n‖)^2:=s4_h (s4_F (s4_o _) q 2) (s4_K _ _)
   _=C₀^2*(∫ a in Ak 0 t,‖f a n‖)^2*O n^(2*r):=by
     rw[s4_z,s4_z,<-AT (O n^_),<-Be (s4_t n).le,show 2*(r+α)=2*r+2*α by
       ring,show -α*2= -(2*α) by ring,rpow_add (s4_t n),BQ (s4_t n).le];linear_combination C₀^2*(∫ a
      in Ak 0 t,‖f a n‖)^2*O n^(2*r)*mul_inv_cancel₀ (AE (s4_t n) (2*α)).ne'
   _<=C₀^2* |t| *∫ a in Ak 0 t,O n^(2*r)*‖f a n‖^2:=by
     rw[Av];exact(Y (s4_n (s4_h v (s4_s C₀)) (s4_K _ _))) (by ring)
 have s:=summable_of_sum_le (fun _=>s4_r (s4_K _ _) (s4_s _)) k;exact⟨s,s4_ab (by positivity) (C4 s
  k)⟩
private lemma s4_bf {r α T B C₀ : ℝ} (e : 0 <= T) (j : 0 <= B) (f : 0 <= C₀) {κ : ℝ -> s4_i -> ℝ} {g
 : ℝ -> s4_b} (b : ∀ n, Continuous (κ · n)) (c : ∀ q, |q| <= 2 * T -> ∀ n, |κ q n| <= C₀ * O n ^ (-
 α)) (k : s4_p T g) (i : ∀ a ∈ s4_a T, s4_J r (g a) /\ s4_x r (g a) <= B) {t : ℝ} (d : t ∈ s4_a T):
 (Summable fun n=>O n^(2*(r+α))*‖∫ a in 0..t,(κ (t-a) n:ℂ)*H (g a) n‖^2)/\Ag (∑' n,O n^(2*(r+α))*‖∫
 a in 0..t,(κ (t-a) n:ℂ)*H (g a) n‖^2)<=C₀*T*B:=(s4_bt e f (s4_L k).2.2 (Ck (by simp)) b c (fun a h
 l=>((i a h).1.2.2.sum_le_tsum l fun _ _=>s4_r (s4_K _ _) (s4_s _)).trans ((A5 (tsum_nonneg fun _=>
 s4_r (s4_K _ _) (s4_s _))).symm.trans_le (s4_F (A4 _) (i a h).2 2))) d).imp_right fun h=>h.trans
 ((s4_h (s4_ab (s4_r e j) (by
  rw[CV,smul_eq_mul,AB.real,CJ,sub_zero,ENNReal.toReal_ofReal (s4_k t),<-mul_assoc,<-sq];exact(s4_n
   (s4_F (s4_k t) (abs_le.2 d) 2) (s4_s B)).trans_eq (s4_z T B 2).symm)) f).trans_eq (by ring))
private lemma s4_aM {r : ℕ} {M : ℝ} {n : s4_i} {z : ℂ} (h : O n ^ (r + 2) * ‖z‖ <= M):O n^r*‖z‖<=M*
 (O n^2)⁻¹:=(le_div_iff₀ (pow_pos (s4_t n) 2)).2 ((by rw[pow_add];ring : _=O n^(r+2)*‖z‖).trans_le
 h)
private lemma s4_aU {β : ℝ} (a : 0 < β) (b : β < 1) (n : s4_i):V (2*β) n<=O n^2:=((s4_5 a
 n).2.2.2.trans (AW (Bk n) (by linarith))).trans_eq (AT _)
private lemma s4_aV {M : ℝ} {c : s4_E} (h : ∀ n, O n ^ 2 * ‖c n‖ <= M):Summable fun n=>‖c n‖:=Ap
 (fun _=>s4_o _) (fun n=>by simpa using s4_aM (r:=0) (by simpa using h n)) (s4_X.mul_left M)
private lemma s4_bg {β M : ℝ} (e : 0 < β) (g : β < 1) {v : s4_b} (b : ∀ n, O n ^ 4 * ‖H v n‖ <= M):
 s4_v (Af β v)/\Continuous (Af β v)/\∀n,H (Af β v) n=(V (2*β) n:ℂ)*H v n:=by
 have f:∀n,‖(V (2*β) n:ℂ)*H v n‖<=M*(O n^2)⁻¹:=fun n=>by
  rw[s4_y,AA,Ad,s4_av (s4_5 e n).1];exact(s4_n (s4_aU e g n) (s4_o _)).trans (s4_aM (b n))
 have a:Af β v=fun x=>∑' n,((V (2*β) n:ℂ)*H v n*Q n x).re:=funext fun _=>s4_H fun _=>s4_m re (by
   simp[Q,mul_assoc]);exact⟨fun x m=>by
   simp only[a,AX _ x m],a.symm▸continuous_tsum (fun n=>Br.comp (s4_Q.mul (s4_3 n))) (s4_X.mul_left
    M) fun n _=>(Bp _).trans (by rw[s4_y,A8,mul_one];exact f n),fun n=>a.symm▸C8 (d:=1) (c:=fun m=>
    (V (2*β) m:ℂ)*H v m) (fun m=>by rw[map_mul,Cj,(s4_5 (by linarith :0<2*β) m).2.1,BJ]) (Ap (fun
    _=>s4_o _) f (s4_X.mul_left M)) n⟩
private lemma s4_bh {r M : ℝ} {g : ℕ} (h : r + 1 <= 2 * g) (f : 0 <= M) {u : s4_b} (c : s4_v u) (d :
 Continuous u) (e : ∀ n, O n ^ (2 * g) * ‖H u n‖ <= M):s4_J r u/\s4_x r u<=Ag (∑' n:s4_i,(O n^2)⁻¹)*
 M:=by
 have b:∀n,O n^(2*r)*‖H u n‖^2<=M^2*(O n^2)⁻¹:=fun n=>by
  have q:=s4_F (s4_r (s4_ar (s4_t n).le _) (s4_o _)) (e n) 2;rw[le_mul_inv_iff₀ (pow_pos (s4_t n)
   2),mul_right_comm,<-AT,<-rpow_add (s4_t n)];rw[s4_z,<-pow_mul,<-AZ]at q;exact(s4_n (AW (Bk n) (by
    push_cast;linarith)) (s4_s _)).trans q
 have a:=Ap (fun _=>s4_r (s4_K _ _) (s4_s _)) b (s4_X.mul_left _);exact⟨⟨c,s4_ai d 2,a⟩,s4_ab (s4_r
  (A4 _) f) (Y (a.tsum_le_tsum b (s4_X.mul_left _)) (by
   rw[s4_ax,s4_z,A5 (tsum_nonneg fun _=>by positivity),mul_comm]))⟩
private lemma s4_bu {D E} [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup E]
 [NormedSpace ℝ E] [CompleteSpace E] {s : Set D} (hs : IsOpen s) {p : D} (c : p ∈ s) {M : ℝ} {f :
 s4_i -> D -> E} {f' : s4_i -> D -> D →L[ℝ] E} {u : D →L[ℝ] E} (v : ∀ q ∈ s, Summable fun n => ‖f n
 q‖) (f1 : ∀ h, u h = ∑' n, f' n p h) (w : ∀ n, ∀ q ∈ s, HasFDerivAt (f n) (f' n q) q) (k : ∀ n, ∀ q
 ∈ s,‖f' n q‖<= M * (O n ^ 2)⁻¹):HasFDerivAt (fun q=>∑' n,f n q) u p:=by
 obtain⟨δ,d0,l⟩:=Metric.isOpen_iff.1 hs p c;have e:=(s4_X.mul_left M).mul_left 2;refine
  .of_isLittleO (Asymptotics.isLittleO_iff.2 fun d m=> ?_);have y:=half_pos m;obtain⟨F,hF⟩:=
  eventually_atTop.1 ((tendsto_order.1 e.hasSum).1 _ (sub_lt_self _ y));have c0:(0:ℝ)<F.card+1:=
  Nat.cast_add_one_pos F.card
 filter_upwards [Metric.ball_mem_nhds p d0,(eventually_all_finset F).2 fun n _=>(w n p
  c).isLittleO.def (div_pos y c0)] with q hq qf
 have sp:=(A2 (Ap (fun _=>s4_o _) (fun n=>((f' n p).le_opNorm _).trans (s4_n (k n p c) (s4_o _)))
  ((s4_X.mul_left M).mul_right ‖q-p‖)))
 have z (n):‖f n q-f n p-f' n p (q-p)‖<=2*(M*(O n^2)⁻¹)*‖q-p‖:=by
  have h:=(convex_ball p δ).norm_image_sub_le_of_norm_hasFDerivWithin_le (f:=fun r=>f n r-f' n p r)
   (fun r j=>((w n r (l j)).sub (f' n p).hasFDerivAt).hasFDerivWithinAt) (fun r j=>(norm_sub_le
   ..).trans (Y (s4_w (k n r (l j)) (k n p c)) (two_mul _).symm)) (Metric.mem_ball_self d0) hq;rwa
   [sub_sub_sub_comm,<-map_sub]at h
 have o:=e.mul_right ‖q-p‖;have i:=Ap (fun _=>s4_o _) z o;have sq:=(A2 (v q (l hq)));have t:=(A2 (v
  p c));have b1:‖∑ n∈F,(f n q-f n p-f' n p (q-p))‖<=d/2*‖q-p‖:=(norm_sum_le ..).trans ((Ct qf).trans
  (by
   simp only[sum_const,nsmul_eq_mul,<-mul_assoc];exact s4_n (by
     rw[<-mul_div_assoc];exact(div_le_iff₀ c0).2 (by linarith)) (s4_o _)))
 have tl:∑' n:{x//x∉F},2*(M*(O n.1^2)⁻¹)<=d/2:=by
  have a:(∑ n∈F,2*(M*(O n^2)⁻¹))+∑' n:{x//x∉F},2*(M*(O n.1^2)⁻¹)=_:=e.sum_add_tsum_compl (s:=F);have
   b: _<∑ n∈F,2*(M*(O n^2)⁻¹):=hF F le_rfl;linarith
 have b2:‖∑' n:{x//x∉F},(f n q-f n p-f' n p (q-p))‖<=d/2*‖q-p‖:=(norm_tsum_le_tsum_norm (i.subtype
  (· ∉F))).trans ((Summable.tsum_le_tsum (f:=fun n:{x//x∉F}=>‖f n.1 q-f n.1 p-f' n.1 p (q-p)‖) (g:=
  fun n:{x//x∉F}=>2*(M*(O n.1^2)⁻¹)*‖q-p‖) (fun n=>z n.1) (i.subtype _) (o.subtype _)).trans
  ((tsum_mul_right ..).trans_le (s4_n tl (s4_o _))))
 rw[f1,<-sq.tsum_sub t,<-(sq.sub t).tsum_sub sp,<-(A2 i).sum_add_tsum_compl (s:=F)];exact
  (norm_add_le ..).trans (Y (s4_w b1 b2) (by ring))
private def s4_g:ℕ->(ℝ->s4_b)->ℝ->s4_b | 0,u=>u | k+1,u=>fun t x=>deriv (s4_g k u · x) t
private def s4_S (T : ℝ) (u : ℝ -> s4_b):Prop:=ContDiffOn ℝ (⊤:ℕ∞) (Ab u) (s4_j T×ˢuniv)/\∀t∈s4_j T,
 s4_v (u t)
private lemma s4_Y {R T : ℝ} (h : s4_a R ⊆ s4_j T) {u : ℝ -> s4_b} (s : s4_S T u):s4_p R u:=
 ⟨s.1.continuousOn.mono (AR h AQ),fun t m=>s.2 t (h m)⟩
private lemma s4_bv {R : ℝ} {u v : ℝ -> s4_b} (i : s4_p R u) (h : s4_p R v) (j : ∀ q ∈ s4_a R, ∀ x,
 HasDerivAt (u · x) (v q x) q) {t : ℝ} (e : t ∈ s4_j R) (n : s4_i):HasDerivAt (fun q=>H (u q) n) (H
 (v t) n) t:=by
 have _:=s4_aa;obtain⟨⟨m,k,l⟩,_,_⟩:=s4_L h;have d:=nhdsWithin_le_nhds (s:={t} ᶜ) (s4_ay e.1 e.2);
  have b:=Ac e;have g:∀x q,q∈s4_a R->HasDerivAt (fun r=>(u r x:ℂ)*Q (-n) x) ((v q x:ℂ)*Q (-n) x) q:=
  fun x q a=>(Bc.hasFDerivAt.comp_hasDerivAt q (j q a x)).mul_const _;have c:∀{q},q∈s4_a R->Ai (fun
  x=>(u q x:ℂ)*Q (-n) x) s4_c:=fun a=>s4_f ((AD.comp (s4_d i a)).mul (s4_3 _))
 rw[hasDerivAt_iff_tendsto_slope,s4_R (v t) n];exact(Cz (μ:=s4_c) (F:=fun q x=>(q-t)⁻¹•((u q x:ℂ)*Q
  (-n) x-(u t x:ℂ)*Q (-n) x)) (fun _=>m) (Az d fun q a=>((c (Ac a)).1.sub (c b).1).const_smul (q-
  t)⁻¹) (Az d fun q a=>Aa _ fun x=>by
   rw[norm_smul,norm_inv,Ad];by_cases z:q=t;· simp[z,k]
   rw[inv_mul_le_iff₀ (abs_pos.2 (sub_ne_zero.2 z)),<-Ad,mul_comm _ m]
   exact(convex_Icc (-R) R).norm_image_sub_le_of_norm_hasDerivWithin_le (fun r f=>(BV (g x r f)))
    (fun r f=>by rw[s4_y,A8,mul_one,AA,Ad];exact l r f x) b (Ac a))
  (Bn m) (Aa _ fun x=>hasDerivAt_iff_tendsto_slope.1 (g x t b))).congr'
  (Az d fun q a=>by simp only[slope_def_module,s4_R,<-A3 (c (Ac a)) (c b),<-integral_smul])
private lemma s4_ad {u : ℝ -> s4_b} (l : s4_0 (Ab u)) (i : ∀ t, s4_v (u t)) (k : ℕ):s4_0 (Ab (s4_g k
 u))/\(∀t,s4_v (s4_g k u t))/\(∀t x,HasDerivAt (s4_g k u · x) (s4_g (k+1) u t x) t)/\∀t n,HasDerivAt
 (fun q=>H (s4_g k u q) n) (H (s4_g (k+1) u t) n) t:=by
 have e:∀{v:ℝ->s4_b},s4_0 (Ab v)->(∀t,s4_v (v t))->s4_0 (Ab fun t x=>deriv (v · x) t)/\(∀t,s4_v fun
  x=>deriv (v · x) t)/\(∀t x,HasDerivAt (v · x) (deriv (v · x) t) t)/\∀t n,HasDerivAt (fun q=>H (v
  q) n) (H (fun x=>deriv (v · x) t) n) t:=fun{v} d f=>by
  have a:∀t x,HasDerivAt (v · x) (fderiv ℝ (Ab v) (t,x) (1,0)) t:=fun t x=>(d.differentiable (by
    simp) _).hasFDerivAt.comp_hasDerivAt t ((s4_ag t).prodMk (s4_aw t x))
  have h:s4_0 (Ab fun t x=>deriv (v · x) t):=by
    simpa only[show(Ab fun t x=>deriv (v · x) t)=_ from funext fun p=>(a p.1 p.2).deriv] using
     (d.fderiv_right (m:=(⊤:ℕ∞)) (by simp)).clm_apply contDiff_const
  have g:∀t,s4_v fun x=>deriv (v · x) t:=fun _ _ m=>Filter.EventuallyEq.deriv_eq (A6 fun s=>f s _ m)
  exact⟨h,g,fun t x=>(Am (a t x)) (a t x).deriv.symm,fun t=>s4_bv (R:= |t| +1)
   ⟨d.continuous.continuousOn,fun s _=>f s⟩ ⟨h.continuous.continuousOn,fun s _=>g s⟩ (fun s _ x=>(Am
   (a s x)) (a s x).deriv.symm) ⟨by linarith[neg_le_abs t],by linarith[le_abs_self t]⟩⟩
 have b:∀j,s4_0 (Ab (s4_g j u))/\∀t,s4_v (s4_g j u t):=fun j=>by
  induction j with | zero=>exact⟨l,i⟩ | succ j c=>exact⟨(e c.1 c.2).1,(e c.1 c.2).2.1⟩
 exact⟨(b k).1,(b k).2,(e (b k).1 (b k).2).2.2⟩
private lemma s4_bi (β : ℝ) (n : s4_i) (r : ℝ):HasDerivAt (s4_l β · n) (Ao (V β n*r)) r/\HasDerivAt
 (fun q=>Ao (V β n*q)) (-V β n^2*s4_l β r n) r:=if h:n=0 then⟨by
  simpa[s4_l,h,V] using s4_ag r,by simpa[h,V] using s4_aw r (1:ℝ)⟩ else let a:=(s4_aS (β:=β) h).ne';
 ⟨(show(s4_l β · n)=fun q=>Ae (V β n*q)/V β n from funext fun _=>if_neg h)▸(Am (((Da _).comp r
 ((s4_ag r).const_mul _)).div_const _)) (by rw[mul_one,mul_div_cancel_right₀ _ a]),(Am
 ((hasDerivAt_cos _).comp r ((s4_ag r).const_mul _))) (by simp only[s4_l,if_neg h];field_simp[a])⟩
private lemma s4_bw {β T : ℝ} (h0 : 0 < β) {n : s4_i} {b : ℝ -> ℂ} (bc : s4_O b (s4_a T)) {t : ℝ} (k
 : t ∈ s4_j T):HasDerivAt (fun q=>∫ a in 0..q,(s4_l β (q-a) n:ℂ)*b a) (∫ a in 0..t,(Ao (V β n*(t-
 a)):ℂ)*b a) t/\HasDerivAt (fun q=>∫ a in 0..q,(Ao (V β n*(q-a)):ℂ)*b a) (b t-(V (2*β) n:ℂ)*∫ a in
 0..t,(s4_l β (t-a) n:ℂ)*b a) t:=by
 set g:=V β n;let i:=fun r=>s4_l β r n;let j:=fun r=>Ao (g*r);have sc':(∀r,j r^2+g^2*i r^2=1)/\∀q r,
  i (q-r)=i q*j r-j q*i r/\j (q-r)=j q*j r+g^2*i q*i r:=if h:n=0 then⟨fun _=>by
   simp[j,g,V,h],fun _ _=>by simp[i,j,s4_l,g,V,h]⟩ else let u:V β n≠0:=(s4_aS (β:=β) h).ne';⟨fun r=>
  by
   dsimp only[j,i,s4_l,g];rw[if_neg h,div_pow,s4_aG _ (pow_ne_zero 2 u)];linarith[sin_sq_add_cos_sq
    (g*r)],fun q r=>⟨by
     simp only[i,j,s4_l,if_neg h,mul_sub,sin_sub,g];field_simp[u],by
       simp only[i,j,s4_l,if_neg h,mul_sub,cos_sub,g];field_simp[u]⟩⟩;let s:ℝ->ℂ:=fun r=>i r;
   let c:ℝ->ℂ:=fun r=>j r;let w:ℂ:=(g^2:ℝ);have nh:=s4_ay k.1 k.2;have ic:=Icc_mem_nhds k.1 k.2;have
  v:=Ac k
 have x:Continuous s:=AD.comp (s4_6 β n);have z:Continuous c:=by fun_prop
 have y:∀{f:ℝ->ℂ},Continuous f->∀{q},q∈s4_a T->s4_az (fun a=>f a*b a) Ar 0 q:=fun{f} o {q} l=>
  ((o.continuousOn.mul bc).mono (AF ⟨by linarith[k.1,k.2],by linarith[k.1,k.2]⟩
  l)).intervalIntegrable
 have p {f:ℝ->ℂ} (o:Continuous f):=
  let m:=o.continuousOn.mul bc;Dh (y o v) (by
    have h:=m.stronglyMeasurableAtFilter_nhdsWithin (μ:=Ar) measurableSet_Icc t;rwa
     [nhdsWithin_eq_nhds.2 ic]at h) (m.continuousAt ic)
 have sp:∀(e d:ℂ) {q},q∈s4_a T->(∫ a in 0..q,(e*c a+d*s a)*b a)=e*(∫ a in 0..q,c a*b a)+d*∫ a in
  0..q,s a*b a:=fun e d {q} l=>by
   simp_rw[add_mul,mul_assoc];exact(Dl ((y z l).const_mul e) ((y x l).const_mul d)).trans (by
     rw[Cy,Cy])
 have ds:HasDerivAt s (c t) t:=Bc.hasFDerivAt.comp_hasDerivAt t (s4_bi β n t).1;have dc:HasDerivAt c
  (-(w*s t)) t:=(Am (Bc.hasFDerivAt.comp_hasDerivAt t (s4_bi β n t).2)) (by simp[s,w,i,g]);have e1:∀
  {q},q∈s4_a T->(∫ a in 0..q,s (q-a)*b a)=s q*(∫ a in 0..q,c a*b a)+ -c q*∫ a in 0..q,s a*b a:=fun
  l=>(Ay fun _ _=>by simp only[s,c,(sc'.2 _ _).1,ofReal_sub,Bw];ring).trans (sp _ _ l)
 have e2:∀{q},q∈s4_a T->(∫ a in 0..q,c (q-a)*b a)=c q*(∫ a in 0..q,c a*b a)+w*s q*∫ a in 0..q,s a*b
  a:=fun l=>(Ay fun _ _=>by simp only[s,c,w,(sc'.2 _ _).2,ofReal_add,Bw,ofReal_pow]).trans (sp _ _
  l);exact⟨Am (Au ((ds.mul (p z)).add (dc.neg.mul (p x))) (Az nh fun _ h=>e1 (Ac h))) (by
   dsimp only[Pi.neg_apply];rw[e2 v];ring),(Am (Au ((dc.mul (p z)).add ((ds.const_mul w).mul (p
  x))) (Az nh fun _ h=>e2 (Ac h)))) (by
   rw[(s4_5 h0 n).2.2.1,show((g^2:ℝ):ℂ)=w from rfl,e1 v];linear_combination b t*(by
     simpa[c,s,w] using s4_m Complex.ofReal (sc'.1 t):c t^2+w*s t^2=1))⟩
private def s4_B (T : ℝ) (m : ℕ) (c : ℕ -> ℝ -> s4_E):Prop:=(∀k<m,∀t∈s4_j T,∀n,HasDerivAt (c k · n)
 (c (k+1) t n) t)/\∀k≤m,∀r:ℕ,∃a≥0,∀t∈s4_j T,∀n,O n^r*‖c k t n‖<=a
private def s4_8 (c d : ℕ -> ℝ -> s4_E):ℕ->ℝ->s4_E
 | 0=>fun t n=>∑' p,c 0 t p*d 0 t (n-p)
 | k+1=>fun t n=>s4_8 (fun j=>c (j+1)) d k t n+s4_8 c (fun j=>d (j+1)) k t n
private lemma s4_bb:∀k {c e d b:ℕ->ℝ->s4_E} {t n},(∀j≤k,c j t=e j t/\d j t=b j t)->s4_8 c d k t n=
 s4_8 e b k t n
 | 0,_,_,_,_,_,_,h=>s4_H fun p=>by rw[(h 0 le_rfl).1,(h 0 le_rfl).2]
 | k+1,_,_,_,_,_,_,h=>s4_1 (· + ·) (s4_bb k fun j a=>⟨(h _ (AJ a)).1,(h _ (Ci a)).2⟩) (s4_bb k fun j
   a=>⟨(h _ (Ci a)).1,(h _ (AJ a)).2⟩)
private lemma s4_bx {T : ℝ}:∀{m:ℕ} {c d:ℕ->ℝ->s4_E},s4_B T m c->s4_B T m d->s4_B T m (s4_8 c d):=by
 have z:∀{r A B} {a b:ℝ->s4_E},0<=A->(∀t∈s4_j T,∀n,O n^(r+2)*‖a t n‖<=A)->(∀t∈s4_j T,∀n,O n^r*‖b t
  n‖<=B)->∀t∈s4_j T,∀n p,O n^r*‖a t p*b t (n-p)‖<=2^r*A*B*(O p^2)⁻¹:=fun{r A B a b} o w u t e n p=>
  by
  have jp:=s4_t p;have jq:=s4_t (n-p)
  have jn:O n<=2*O p*O (n-p):=(sqrt_sq (s4_t n).le).symm.trans_le (s4_ab (by positivity) (by
   rw[s4_z,s4_z,s4_aR n,s4_aR p,s4_aR (n-p),BK,Int.cast_sub];set x:=(p 0:ℝ);set y:ℝ:=(n 0:ℝ)-x
   rw[show(n 0:ℝ)=x+y by simp[y]];nlinarith[s4_s (X*x),s4_s (X*y),s4_s (X*(x-y)),s4_s (X^2*x*y)]))
  rw[s4_y];exact(s4_n (s4_F (s4_t n).le jn r) (by positivity)).trans ((by ring:_=2^r*((O p^r*‖a t
   p‖)*(O (n-p)^r*‖b t (n-p)‖))).trans_le ((s4_h (mul_le_mul (s4_aM (w t e p)) (u t e (n-p)) (by
    positivity) (by positivity)) (by positivity)).trans_eq (by ring)))
 have b0:∀{c d:ℕ->ℝ->s4_E},s4_B T 0 c->s4_B T 0 d->∀r,∃M≥0,∀t∈s4_j T,∀n,O n^r*‖s4_8 c d 0 t n‖<=M:=
  fun g f r=>by
  obtain⟨A,o,w⟩:=g.2 0 le_rfl (r+2);obtain⟨B,b0',u⟩:=f.2 0 le_rfl r;obtain⟨A',a0',ba'⟩:=g.2 0 le_rfl
   2;obtain⟨B',_,bb'⟩:=f.2 0 le_rfl 0
  exact⟨2^r*A*B*∑' p:s4_i,(O p^2)⁻¹,by positivity,fun t e n=>by
   have j0:=s4_ar (s4_t n).le r;have tb':=z o w u t e n
   exact(Y (s4_h (norm_tsum_le_tsum_norm (Ap (fun _=>s4_o _) (fun p=>by
     simpa using z (r:=0) a0' ba' bb' t e n p) (s4_X.mul_left _))) j0) (s4_ax ..).symm).trans (Y
    ((Ap (fun _=>s4_r j0 (s4_o _)) tb' (s4_X.mul_left _)).tsum_le_tsum tb' (s4_X.mul_left _)) (s4_ax
    ..))⟩
 have l:∀{m} {a:ℕ->ℝ->s4_E},s4_B T (m+1) a->s4_B T m a/\s4_B T m (fun j=>a (j+1)):=fun h=>⟨⟨fun _
  j=>h.1 _ (CL j.le),fun _ j=>h.2 _ (Ci j)⟩,⟨fun _ j=>h.1 _ (CP j),fun _ j=>h.2 _ (AJ j)⟩⟩
 intro m;induction m with
 | zero=>exact fun g f=>⟨by simp,fun k s=>C9 s▸b0 g f⟩
 | succ m ih=>
  intro c d g f
  have sm:∀{i j},i<=1->j<=1->∀t∈s4_j T,∀n,Summable fun p=>‖c i t p*d j t (n-p)‖:=fun hi hj t e n=>
   let⟨A,o,w⟩:=g.2 _ (hi.trans (AJ m.zero_le)) 2;let⟨B,_,u⟩:=f.2 _ (hj.trans (AJ m.zero_le)) 0;Ap
    (fun _=>s4_o _) (fun p=>by simpa using z (r:=0) o w u t e n p) (s4_X.mul_left _)
  refine⟨fun k s t e n=> ?_,fun k s r=> ?_⟩
  · cases k with
   | zero=>
    obtain⟨A0,o,c0⟩:=g.2 0 m.succ.zero_le 2;obtain⟨A1,a1,c1⟩:=g.2 1 (AJ m.zero_le) 2;obtain⟨B0,_,
     d0⟩:=f.2 0 m.succ.zero_le 0;obtain⟨B1,_,d1⟩:=f.2 1 (AJ m.zero_le) 0;have z1:=Nat.zero_le 1;
     exact hasDerivAt_iff_hasFDerivAt.2 (s4_bu isOpen_Ioo e (M:=A1*B0+A0*B1) (fun r q=>sm z1 z1 r q
     n) (fun v=>by
      change v•s4_8 c d 1 t n=_;dsimp only[s4_8];rw[CD,mul_add,<-s4_ax,<-s4_ax,<-((A2 (sm le_rfl z1
       t e n)).mul_left (v:ℂ)).tsum_add ((A2 (sm z1 le_rfl t e n)).mul_left (v:ℂ))];exact s4_H fun
       _=>by simp only[zero_add];change _=(v:ℂ)*(_+_);ring) (fun p r q=>((g.1 0 m.succ_pos r q
     p).mul (f.1 0 m.succ_pos r q (n-p))).hasFDerivAt) fun p r q=>(Df (1:ℝ→L[ℝ] ℝ) _).trans_le (by
      simpa[add_mul] using (norm_add_le ..).trans (s4_w (by simpa using z (r:=0) a1 c1 d0 r q n p)
       (by simpa using z (r:=0) o c0 d1 r q n p))))
   | succ k=>
    exact((ih (l g).2 (l f).1).1 k (CA s) t e n).add ((ih (l g).1 (l f).2).1 k (CA s) t e n)
  · cases k with
   | zero=>exact b0 ⟨by simp,fun j hj=>g.2 j (hj.trans m.succ.zero_le)⟩ ⟨by
      simp,fun j hj=>f.2 j (hj.trans m.succ.zero_le)⟩ r
   | succ k=>
    obtain⟨A,o,w⟩:=(ih (l g).2 (l f).1).2 k (CB s) r;obtain⟨B,b0',u⟩:=(ih (l g).1 (l f).2).2 k (CB
     s) r;exact⟨A+B,add_nonneg o b0',fun t e n=>(Y (s4_h (norm_add_le ..) (s4_ar (s4_t n).le r))
     (mul_add ..)).trans (s4_w (w t e n) (u t e n))⟩
private def s4_C (c : s4_E) (x : s4_u):ℝ:=∑' n,(c n*Q n x).re
private lemma s4_bF {T : ℝ} {c : ℕ -> ℝ -> s4_E} (hc : ∀ m, s4_B T m c):ContDiffOn ℝ (⊤:ℕ∞) (Ab fun
 t=>s4_C (c 0 t)) (s4_j T×ˢuniv)/\∀k,∀t∈s4_j T,∀x,HasDerivAt (fun q=>s4_C (c k q) x) (s4_C (c (k+1)
 t) x) t:=by
 let d:ℝ×s4_u→L[ℝ] ℝ:=.fst ℝ ℝ s4_u
 let e:=(De (R:=ℝ) (0:Fin 1)).comp (.snd ℝ ℝ s4_u);set S:=s4_j T×ˢ(univ:Set s4_u)
 have sh:∀{a},(∀l,s4_B T l a)->(∀l,s4_B T l fun k=>a (k+1))/\∀l,s4_B T l fun k t n=>2*X*I*n 0*a k t
  n:=fun h=>⟨fun l=>⟨fun _ j=>(h (l+1)).1 _ (CP j),fun _ j=>(h (l+1)).2 _ (AJ j)⟩,fun l=>⟨fun k hk t
  u n=>((h l).1 k hk t u n).const_mul _,fun k hk r=>let⟨M,hM,b⟩:=(h l).2 k hk (r+1);⟨M,hM,fun t u
  n=>by
    rw[s4_y,show ‖2*(X:ℂ)*I*n 0‖=2*X* |(n 0:ℝ)| by simp[s4_I BS,mul_assoc],<-mul_assoc]
    exact(s4_n (s4_h (s4_a4 n).1 (s4_ar (s4_t n).le r)) (s4_o _)).trans ((by ring:_=O n^(r+1)*
     _).trans_le (b t u n))⟩⟩⟩
 have w:∀{a},(∀m,s4_B T m a)->∀p∈S,HasFDerivAt (Ab fun t=>s4_C (a 0 t)) (s4_C (a 1 p.1) p.2•d+s4_C
  (fun n=>2*X*I*n 0*a 0 p.1 n) p.2•e) p:=fun{a} h p i=>by
  obtain⟨_,_,b0⟩:=(h 0).2 0 le_rfl 2;obtain⟨M1,_,b1⟩:=(h 1).2 1 le_rfl 2;obtain⟨M2,_,b2⟩:=((sh h).2
   0).2 0 le_rfl 2;have j0:∀{M} {g:ℝ->s4_E},(∀t∈s4_j T,∀n,O n^2*‖g t n‖<=M)->∀{q:ℝ×s4_u},q∈S->∀{n},
   |(g q.1 n*Q n q.2).re| <=M*(O n^2)⁻¹:=fun{M g} b {q} o {n}=>(Bp _).trans (by
    simpa[A8] using s4_aM (r:=0) (by simpa using b _ o.1 n));have z:∀{M} {g:ℝ->s4_E},(∀t∈s4_j T,∀n,O
   n^2*‖g t n‖<=M)->∀q∈S,Summable fun n=>‖(g q.1 n*Q n q.2).re‖:=fun b _ o=>Ap (fun _=>s4_o _) (fun
   _=>j0 b o) (s4_X.mul_left _)
  exact s4_bu (f:=fun n q=>(a 0 q.1 n*Q n q.2).re) (f':=fun n q=>(a 1 q.1 n*Q n q.2).re•d+(2*X*I*n 0
   *a 0 q.1 n*Q n q.2).re•e) (isOpen_Ioo.prod isOpen_univ) i (M:=M1*‖d‖+M2*‖e‖) (z b0) (fun v=>by
    change s4_C _ p.2*d v+s4_C _ p.2*e v=_;simp_rw[s4_C,<-tsum_mul_right,<-((A2 (z b1 p
     i)).mul_right (d v)).tsum_add ((A2 (z b2 p i)).mul_right (e v))];exact s4_H fun _=>by
      simp[mul_comm]) (fun n q o=>by
    let c:ℂ:=2*X*I*n 0;have ee:∀y:s4_u,AP (c*y 0)=Q n y:=fun _=>by simp[c,Q,mul_assoc]
    have d0:HasDerivAt (fun r=>a 0 r n) (a 1 q.1 n) (d q):=(h 1).1 0 one_pos q.1 o.1 n;have de:
     HasFDerivAt (fun r:ℝ×s4_u=>Q n r.2) ((Q n q.2*c)•(Bc.comp e)) q:=(C3 (((Complex.hasDerivAt_exp
     (c*q.2 0)).comp_hasFDerivAt q ((Bc.comp e).hasFDerivAt.const_mul c)).congr_of_eventuallyEq (A6
     fun r=>show Q n r.2=AP (c*r.2 0) from(ee r.2).symm))) (C0 fun v=>by simp[ee q.2,mul_assoc]);
     have da:HasFDerivAt (fun r:ℝ×s4_u=>a 0 r.1 n) (d.smulRight (a 1 q.1 n)) q:=HasFDerivAt.comp
     (g:=fun r=>a 0 r n) q d0.hasFDerivAt d.hasFDerivAt
    exact(C3 (Ax.hasFDerivAt.comp q (da.mul de))) (C0 fun v=>(s4_m re (show a 0 q.1 n*(Q n q.2*c*e
     v)+Q n q.2*(d v•a 1 q.1 n)=d v*(a 1 q.1 n*Q n q.2)+e v*(c*a 0 q.1 n*Q n q.2) by
      rw[CD];ring)).trans (by simp only[BD,BA,add_apply,smul_apply,smul_eq_mul,c];ring)))
   fun n q o=>Dd _ (by positivity) fun v=>(s4_V (_*d v) (_*e v)).trans ((s4_w ((abs_mul ..).trans_le
    (mul_le_mul (j0 b1 o) (d.le_opNorm v) (s4_k _) (by positivity))) ((abs_mul ..).trans_le
    (mul_le_mul (j0 b2 o) (e.le_opNorm v) (s4_k _) (by positivity)))).trans_eq (by ring))
 have cd:∀(m:ℕ) {a},(∀l,s4_B T l a)->ContDiffOn ℝ m (Ab fun t=>s4_C (a 0 t)) S:=by
  intro m;induction m with
  | zero=>exact fun h=>contDiffOn_zero.2 fun p i=>(w h p i).continuousAt.continuousWithinAt
  | succ m ih=>exact fun{a} h=>(contDiffOn_succ_iff_fderiv_of_isOpen (s:=S) (n:=(m:ℕ∞))
    (isOpen_Ioo.prod isOpen_univ)).2 ⟨fun p i=>(w h p i).differentiableAt.differentiableWithinAt,by
     simp,(((ih (sh h).1).smul contDiffOn_const).add ((ih (sh h).2).smul contDiffOn_const)).congr
      fun p i=>(w h p i).fderiv⟩
 exact⟨contDiffOn_infty.2 fun m=>cd m hc,fun k t u x=>by
  have q:=((w (a:=fun j=>c (j+k)) (fun l=>⟨fun j hj=>by
    simpa[Nat.add_right_comm j 1 k] using (hc (l+k)).1 _ (Nat.add_lt_add_right hj k),fun _ hj=>(hc
     (l+k)).2 _ (Nat.add_le_add_right hj k)⟩) (t,x) ⟨u,trivial⟩).comp_hasDerivAt t ((s4_ag t).prodMk
   (s4_aw t x)))
  exact(Au (Am q (by change s4_C _ x*1+_*0=_;rw[mul_one,mul_zero,add_zero,add_comm 1 k]))) (A6 fun
   _=>by simp only[CC,Ab,zero_add])⟩
private def s4_aN (β : ℝ) (a : ℕ -> ℝ -> s4_E) (w g : ℝ -> s4_b):ℕ->ℝ->s4_E
 | 0=>fun t=>H (w t)
 | 1=>fun t n=> -∫ b in 0..t,(Ao (V β n*(t-b)):ℂ)*H (g b) n
 | k+2=>fun t n=>let u:=fun j=>if j<k+2 then fun q m=>a j q m+s4_aN β a w g j q m else 0;-s4_8 u
  (s4_8 u u) k t n-(V (2*β) n:ℂ)*s4_aN β a w g k t n
private lemma s4_bG {β T : ℝ} (l : 0 < β) (v : β < 1) {g w : ℝ -> s4_b} (m : s4_p T g) {a e : ℕ -> ℝ
 -> s4_E} (o : s4_B T 0 a) (u : s4_B T 0 e) (f : ∀ t n, a 0 t n = H (w t) n) (y : a 2 = fun q n => -
 e 0 q n - (V (2 * β) n : ℂ) * a 0 q n) (d : ∀ t ∈ s4_j T, ∀ n, e 0 t n = H (g t) n) (d1 : ∀ t ∈
 s4_j T, ∀ x, HasDerivAt (w · x) (s4_C (a 1 t) x) t) (d2 : ∀ t ∈ s4_j T, ∀ x, HasDerivAt (fun q =>
 s4_C (a 1 q) x) (s4_C (a 2 t) x) t) (t : ℝ) (b : t ∈ s4_j T) (x : s4_u):s4_g 2 w t x+Af β (w t) x+g
 t x=0:=by
 obtain⟨M,_,bM⟩:=o.2 0 le_rfl 4;obtain⟨Mg,_,h⟩:=u.2 0 le_rfl 2;have i:=Ac b;have j:∀{c:s4_E},
  (Summable fun n=>‖c n‖)->Summable fun n=>(c n*Q n x).re:=fun s=>.of_norm (Ap (fun _=>s4_o _) (fun
  _=>(Ad _).trans_le ((Bp _).trans (by rw[s4_y,A8,mul_one]))) s);have k:=s4_aV (M:=Mg) fun n=>d t b
  n▸h t b n
 have p:Summable fun n=>‖(V (2*β) n:ℂ)*a 0 t n‖:=s4_aV (M:=M) fun n=>by
  rw[s4_y,AA,Ad,s4_av (s4_5 l n).1,<-mul_assoc];exact(s4_n (s4_h (s4_aU l v n) (s4_s _)) (s4_o
   _)).trans ((by ring:_=O n^4*_).trans_le (bM t b n))
 have z:s4_g 2 w t x=s4_C (a 2 t) x:=(Au (d2 t b x) (Az (s4_ay b.1 b.2) fun q r=>(d1 q r
  x).deriv)).deriv;have el:Af β (w t) x=∑' n,((V (2*β) n:ℂ)*a 0 t n*Q n x).re:=s4_H fun n=>s4_m re
  (by rw[<-f t,show AP (2*X*I*n 0*x 0)=Q n x by simp[Q,mul_assoc]]);rw[z,y,s4_C,(BB (m.2 t i) (s4_d
  m i) k x).1];simp_rw[d t b,sub_eq_add_neg,add_mul,BD,neg_mul,CG];rw[(j k).neg.tsum_add (j p).neg,
  tsum_neg,tsum_neg];linarith
private lemma s4_bH {β T : ℝ} (h0 : 0 < β) (h1 : β < 1) (hT : 0 < T) (hT1 : T <= 1) {f w : ℝ ->
 s4_b} (fc : s4_0 (Ab f)) (fp : ∀ t, s4_v (f t)) (fb : ∃ R : ℕ, ∀ t n, (R : ℤ) < |n 0| -> H (f t) n
 = 0) (y : s4_p T w) (wh : ∃ L≥ 0, ∀ t ∈ s4_a T, s4_q 1 (w t) /\ s4_e 1 (w t) <= L) (wf : ∀ t ∈ s4_a
 T, ∀ n, H (w t) n = -∫ o in 0..t, (s4_l β (t - o) n : ℂ) * H (fun x => (f o x + w o x) ^ 3) n):s4_S
 T w/\(∀x,w 0 x=0/\deriv (w · x) 0=0)/\(∀t∈s4_j T,∀x,s4_g 2 w t x+Af β (w t) x+(f t x+w t x)^3=0)/\∀
 t∈s4_j T,∀n,H (s4_g 1 w t) n= -∫ o in 0..t,(Ao (V β n*(t-o)):ℂ)*H (fun x=>(f o x+w o x)^3) n:=by
 obtain⟨R,hR⟩:=fb;let g t x:=(f t x+w t x)^3;let cf k t:=H (s4_g k f t);have gp:s4_p T g:=
  ⟨(fc.continuous.continuousOn.add y.1).pow 3,fun t c x m=>by simp[g,fp t x m,y.2 t c x m]⟩;have fz
  (k:ℕ):∀t n,(R:ℤ)< |n 0| ->cf k t n=0:=Nat.rec hR (fun j a t n b=>((s4_ad fc fp j).2.2.2 t
  n).unique (Au (s4_aw t 0) (A6 fun s=>a s n b))) k
 have fbd (k:ℕ) {r:ℝ} (hr:0<=r):∃M≥0,∀t∈s4_a T,∀n,O n^r*‖cf k t n‖<=M:=
  let df:=s4_ad fc fp k
  let⟨B,hB,bB⟩:=(s4_L (T:=T) ⟨df.1.continuous.continuousOn,fun s _=>df.2.1 s⟩).1;⟨O (s4_ah R)^r*B,
   s4_r (s4_K _ _) hB,fun t c n=>if q:(R:ℤ)< |n 0| then by
    simp[fz k t n q,s4_r (s4_K _ _) hB] else mul_le_mul (Bs (s4_t n).le (by
      {have a:(n 0:ℝ)^2<=R^2:=by
        {rw[<-sq_abs];exact s4_F (s4_k _) (by exact_mod_cast not_lt.1 q) 2};exact BL (by
          {simp only[Finset.univ_unique,CO,s4_ah,Int.cast_natCast];exact add_le_add_left (s4_h a
           (s4_s _)) 1})}) hr) ((AN _ n).trans (s4_at (s4_f (df.1.continuous.comp (s4_Q.prodMk
     s4_am))) (bB t c))) (s4_o _) (s4_K _ _)⟩
 have it (k:ℕ):∃M≥0,∀t∈s4_a T,s4_J (3/4+k*β) (w t)/\s4_x (3/4+k*β) (w t)<=M:=by
  induction k with
  | zero=>
   obtain⟨C,hC,em⟩:=CM 1 le_rfl (3/4) 1 (by norm_num) (by norm_num) le_rfl;obtain⟨L,_,bL⟩:=wh;exact
    ⟨C*L,by
     positivity,fun t c=>by
       simpa using (em (w t) (bL t c).1).imp_right fun h=>h.trans (s4_h (bL t c).2 hC.le)⟩
  | succ k ih=>
   set v:ℝ:=3/4+k*β;obtain⟨Mw,hMw,bw⟩:=ih;obtain⟨A,hA,al⟩:=s1_sobolev_algebra (d:=1) (s:=v) (by
     dsimp[v];linarith[s4_r (k.cast_nonneg (α:=ℝ)) h0.le])
   obtain⟨Bf,hBf,bf⟩:=fbd 0 (r:=2*(v+2)) (by positivity);set U:=Ag (∑' n:s4_i,(O n^2)⁻¹)*Bf+Mw;
    refine⟨4*(A^2*U^3),by positivity,fun t c=> ?_⟩
   have d:=s4_bf (α:=β) (C₀:=4) hT.le (by positivity :0<=A^2*U^3) zero_le_four (s4_6 β) (fun q a n=>
    (s4_aT h0 h1.le q n).2.trans (s4_n (by linarith) (s4_K _ _))) gp (fun s hs=>by
    have fc':Continuous (f s):=fc.continuous.comp (s4_Q.prodMk s4_am);have z:=fc'.add (s4_d y hs)
    have fs:=s4_bh (r:=v) (g:=⌈v+1⌉₊) (by
      have:=Nat.le_ceil (v+1);have:(0:ℝ)<=⌈v+1⌉₊:=Nat.cast_nonneg _;linarith) hBf (fp s) fc' fun n=>
     by
     rw[<-AZ];exact(s4_n (AW (Bk n) (by
       have:(⌈v+1⌉₊:ℝ)<v+1+1:=Nat.ceil_lt_add_one (by positivity);push_cast;linarith)) (s4_o
      _)).trans (bf s hs n)
    have us:=Co fs.1 (bw s hs).1;have ub:s4_x v _<=U:=us.2.trans (s4_w fs.2 (bw s hs).2);have u2:=al
     _ _ z z us.1 us.1
    simpa[g,pow_succ,pow_zero,mul_assoc] using (al _ _ z (z.mul z) us.1 u2.1).imp_right fun h=>
     have b0:0<=U:=(A4 _).trans ub
     h.trans (by
       {have q2:s4_x v ((f s+w s)*(f s+w s))<=A*U^2:=u2.2.trans (by
         {rw[mul_assoc,sq];exact s4_h (mul_le_mul ub ub (A4 _) b0) hA.le});rw[mul_assoc];exact(Y
        (s4_h (mul_le_mul ub q2 (A4 _) b0) hA.le)) (by ring)})) c
   exact(show 3/4+↑(k+1)*β=v+β by push_cast;ring)▸⟨⟨y.2 t c,s4_ai (s4_d y c) 2,by
     simpa[wf t c] using d.1⟩,(show s4_x (v+β) (w t)<=4*T*(A^2*U^3) by
     simpa[BM,wf t c] using d.2).trans (by nlinarith[show 0<=A^2*U^3 by positivity])⟩
 let l:=s4_aN β cf w g;have z0' (t) (n):l 0 t n=H (w t) n:=by dsimp only[l];rw[s4_aN]
 have z1' (t) (n):l 1 t n= -∫ o in 0..t,(Ao (V β n*(t-o)):ℂ)*H (g o) n:=by dsimp only[l];rw[s4_aN]
 have cg (m:ℕ) (hw:s4_B T m l):∃e:ℕ->ℝ->s4_E,s4_B T m e/\(∀k≤m,l (k+2)=fun q n=> -e k q n-(V (2*β)
  n:ℂ)*l k q n)/\∀t∈s4_j T,∀n,e 0 t n=H (g t) n:=by
  let u k t n:=cf k t n+l k t n
  have hu:s4_B T m u:=⟨fun k hk t c n=>((s4_ad fc fp k).2.2.2 t n).add (hw.1 k hk t c n),fun k hk
   r=>let⟨A,a0,ba⟩:=fbd k r.cast_nonneg
   let⟨B,b0,bb⟩:=hw.2 k hk r
   ⟨A+B,add_nonneg a0 b0,fun t c n=>(Y (s4_h (norm_add_le ..) (s4_ar (s4_t n).le r)) (mul_add
    ..)).trans (s4_w (by simpa using ba t (Ac c) n) (bb t c n))⟩⟩
  refine⟨s4_8 u (s4_8 u u),s4_bx hu (s4_bx hu hu),fun k _=>funext fun t=>funext fun n=>by
    dsimp only[l];rw[s4_aN];dsimp only;congr 2;exact s4_bb k fun j hj=>⟨congrFun (show(if j<k+2
     then u j else 0)=u j from if_pos (by omega)) t,funext fun _=>s4_bb j fun i hi=>⟨congrFun (show
     (if i<k+2 then u i else 0)=u i from if_pos (by omega)) t,congrFun (show(if i<k+2 then u i else
     0)=u i from if_pos (by omega)) t⟩⟩,fun t c n=> ?_⟩
  have ti:=Ac c;obtain⟨M,_,bM⟩:=hu.2 0 m.zero_le 2
  have fc':Continuous (f t):=fc.continuous.comp (s4_Q.prodMk s4_am);have z:=fc'.add (s4_d y ti);have
   up:s4_v fun x=>f t x+w t x:=fun x k=>by simp[fp t x k,y.2 t ti x k]
  have uf (p):u 0 t p=H (fun x=>f t x+w t x) p:=by
    dsimp[u];rw[z0'];exact(Bm (s4_f fc') (s4_f (s4_d y ti)) p).symm
  have su:=s4_aV (M:=M) fun p=>uf p▸bM t c p;exact((s4_H fun p=>s4_1 (·*·) (uf p) ((s4_H fun q=>
   s4_1 (·*·) (uf q) (uf (n-p-q))).trans (s4_be up z z su (n-p)).symm)).trans (s4_be up z (z.mul
   z) su n).symm).trans (s4_m (H · n) (funext fun x=>show(f t x+w t x)*((f t x+w t x)*(f t x+w t x))
   =g t x by ring))
 have w0:s4_B T 0 l:=⟨fun _ h=>absurd h (Nat.not_lt_zero _),fun k hk r=>by
  obtain rfl:=C9 hk;obtain⟨j,hj⟩:=exists_nat_gt ((r:ℝ)/β);obtain⟨M,hM,bM⟩:=it j
  exact⟨M,hM,fun t c n=>((s4_n ((AZ _ r).symm.trans_le (AW (Bk n) (by
    linarith[(div_lt_iff₀ h0).1 hj]))) (s4_o _)).trans (le_sqrt_of_sq_le ((by
    rw[s4_z,<-AT (O n^_),<-Be (s4_t n).le,mul_comm _ (2:ℝ)]:(O n^(3/4+↑j*β)*‖l 0 t n‖)^2=O n^(2*(3/4
     +↑j*β))*‖l 0 t n‖^2).trans_le (z0' t n▸Summable.le_tsum (bM t (Ac c)).1.2.2 n fun _ _=>s4_r
   (s4_K _ _) (s4_s _))))).trans (bM t (Ac c)).2⟩⟩
 have all (m:ℕ):s4_B T m l:=by
  induction m using Nat.strongRecOn with | ind m ih=>
  rcases m with _ | _ | m;· exact w0
  · obtain⟨e,he,_,eg⟩:=cg 0 w0;refine⟨fun k hk t c n=>by
     obtain rfl:=Nat.lt_one_iff.1 hk;exact(Au (z1' t n▸(s4_bw h0 ((s4_L gp).2.2 n) c).1.neg)) (Az
      (s4_ay c.1 c.2) fun q hq=>(z0' q n).trans (wf q (Ac hq) n)),fun k hk r=>by
   rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with rfl | rfl;· exact w0.2 0 le_rfl r
   obtain⟨M,hM,bM⟩:=he.2 0 le_rfl r;exact⟨T*M,by positivity,fun t c n=>by
   have sj:Ak 0 t⊆s4_j T:=fun _ h=>let⟨a,b⟩:=AY h;⟨lt_of_lt_of_le (lt_min (by linarith) c.1) a,s4_aF
    b (max_lt hT c.2)⟩;have jp:=pow_pos (s4_t n) r
   rw[z1'];exact((s4_h ((norm_neg _).trans_le (B2 (C:=M/O n^r) fun o hτ=>by
    rw[s4_y,AA,Ad,<-eg o (sj hτ) n];exact(le_div_iff₀' jp).2 ((s4_h (s4_aZ (s4_o _) (Cn _))
     jp.le).trans (bM o (sj hτ) n)))) jp.le).trans_eq
    (by rw[<-mul_assoc,s4_aG _ jp.ne',sub_zero])).trans ((s4_h (abs_le.2 (Ac c)) hM.le).trans_eq
     (mul_comm ..))⟩⟩
  · have hm:=ih (m+1) (by omega);obtain⟨e,he,ec,eg⟩:=cg (m+1) hm;refine⟨fun k hk t c n=>by
   if q:k<m+1 then exact hm.1 k q t c n else
    obtain rfl :k=m+1:=by omega
    rcases m with _ | m
    · exact(Am (Au (s4_bw h0 ((s4_L gp).2.2 n) c).2.neg (A6 (z1' · n)))) (by
       rw[congrFun (congrFun (ec 0 (by omega)) t) n,<-eg t c n,z0' t n,wf t (Ac c) n];ring)
    · exact(Am (Au ((he.1 m (by omega) t c n).neg.sub ((hm.1 m (by omega) t c n).const_mul _)) (A6
      fun q=>congrFun (congrFun (ec m (by omega)) q) n))) (congrFun (congrFun (ec (m+1) (by omega))
      t) n).symm,fun k hk r=>by
    rcases k with _ | _ | k
    · exact hm.2 0 (by omega) r
    · exact hm.2 1 (by omega) r
    · obtain⟨A,a0,ba⟩:=he.2 k (by omega) r;obtain⟨B,b0,bb⟩:=hm.2 k (by omega) (r+2);exact⟨A+B,
      add_nonneg a0 b0,fun t c n=>by
     rw[congrFun (congrFun (ec k (by omega)) t) n,sub_eq_add_neg];exact(Y (s4_h (norm_add_le ..)
      (s4_ar (s4_t n).le r)) (mul_add ..)).trans (s4_w (by simpa using ba t c n) (by
       rw[norm_neg,s4_y,AA,Ad,s4_av (s4_5 h0 n).1,<-mul_assoc];exact(s4_n (s4_h (s4_aU h0 h1 n)
        (s4_ar (s4_t n).le r)) (s4_o _)).trans ((by rw[pow_add,mul_assoc]: _=O n^(r+2)*_).trans_le
        (bb t c n))))⟩⟩
 obtain⟨cd,hd⟩:=s4_bF all;obtain⟨e,he,ec,eg⟩:=cg 0 w0;have z0:(0:ℝ)∈s4_j T:=⟨by linarith,hT⟩;have we
  (t) (c:t∈s4_j T):w t=s4_C (l 0 t):=let⟨_,_,b⟩:=w0.2 0 le_rfl 2;funext fun x=>((BB (y.2 t (Ac c))
  (s4_d y (Ac c)) (s4_aV fun n=>z0' t n▸b t c n) x).1).trans (s4_H fun _=>by rw[z0']);have d1 (t)
  (c:t∈s4_j T) (x):HasDerivAt (w · x) (s4_C (l 1 t) x) t:=(Au (hd 0 t c x)) (Az (s4_ay c.1 c.2) fun
  q hq=>congrFun (we q hq) x)
 refine⟨⟨cd.congr fun p hp=>congrFun (we p.1 hp.1) p.2,fun t c=>y.2 t (Ac c)⟩,fun x=>⟨(congrFun (we
  0 z0) x).trans (by simp[s4_C,fun n=>(z0' 0 n).trans (wf 0 (Ac z0) n)]),(d1 0 z0 x).deriv.trans (by
   simp[s4_C,z1' 0])⟩,s4_bG h0 h1 gp w0 he z0' (ec 0 le_rfl) eg d1 (hd 1),fun t c n=> ?_⟩;obtain⟨_,
  _,b1⟩:=(all 1).2 1 le_rfl 2;rw[show s4_g 1 w t=s4_C (l 1 t) from funext fun x=>(d1 t c x).deriv,<-
  z1' t n]
 exact C8 (d:=1) (l 1 t) (fun m=>by
  have cj:(s4_as) (∫ o in 0..t,_)=∫ o in 0..t,(s4_as) _:=(BT (Cw CE) (s4_ap (κ:=fun r k=>Ao (V β k*
   r)) hT.le (fun _=>by fun_prop) gp (Ac c) m)).symm
  rw[z1' t (-m),z1' t m,map_neg,neg_inj,cj];exact Ay fun _ _=>by
    rw[map_mul,BJ,<-Cj,(s4_5 h0 m).2.1]) (s4_aV (b1 t c)) n
private lemma s4_M {v : s4_b} (h : An v 2 s4_c):Ai v s4_c:=let _:=s4_aa;B9.1 (BU h one_le_two)
private abbrev s4_ae (T : ℝ) (g : ℝ -> s4_b):Prop:=AL (Ab g) (s4_a T×ˢs4_P)
private lemma s4_A {T : ℝ} {g : ℝ -> s4_b} (h : s4_O (Ab g) (s4_a T ×ˢ Bd)):s4_ae T g:=((h.mono (BG
 (Cs _))).integrableOn_compact (isCompact_Icc.prod (s4_a2 fun _=>isCompact_Icc))).mono_set (BG fun _
 m i _=>Ch (m i trivial))
private lemma s4_aW {T : ℝ} {f : ℝ × s4_u -> ℝ} (a : AL f (s4_a T ×ˢ s4_P)):Ai f ((Ar.restrict (s4_a
 T)).prod s4_c)/\(∫ p in s4_a T×ˢs4_P,f p)=∫ t in s4_a T,∫ x,f (t,x) ∂s4_c:=by
 have i:Ai f ((Ar.restrict (s4_a T)).prod s4_c):=by rwa[AB.prod_restrict]
 exact⟨i,by change(∫ p,f p ∂(Ar.prod Ar).restrict _)=_;rw[<-AB.prod_restrict,integral_prod _ i]⟩
private lemma s4_aO {u : s4_b} (h : s4_J 0 u):(∫ x, |u x| ∂s4_c)<=s4_x 0 u:=by
 have _:=s4_aa;simpa[sq_abs,(AC h.2.1).tsum_eq,BM] using s4_bd h.2.1.abs (memLp_const 1)
private lemma s4_bj {B : ℝ} (d : 0 <= B) {u : s4_b} (a : s4_v u) (b : Continuous u) (c : ∀ x, |u x|
 <= B):s4_J 0 u/\s4_x 0 u<=B:=by
 have _:=s4_aa;have m:=s4_ai b 2;exact⟨⟨a,m,by simpa using (AC m).summable⟩,s4_ab d (by
   simpa[(AC m).tsum_eq] using (Bq (AU m) (Bn (B^2)) fun x=>by
     simpa only[sq_abs] using s4_F (s4_k _) (c x) 2).trans (by simp))⟩
private lemma s4_aC {R : ℝ} {v : ℝ -> s4_b} (h : s4_p R v):s4_2 0 (s4_a R) v:=
 let⟨⟨B,hB,bB⟩,uc,_⟩:=s4_L h;⟨fun t a=>(s4_bj hB (h.2 t a) (s4_d h a) (bB t a)).1,fun t a f b=>
   let⟨δ,d0,d⟩:=uc _ (half_pos b);⟨δ,d0,fun s c e=>(s4_bj (half_pos b).le (fun x m=>by
   simp[h.2 s c x m,h.2 t a x m]) ((s4_d h c).sub (s4_d h a)) (d s c t a e)).2.trans_lt
  (half_lt_self b)⟩⟩
private lemma s4_N {T : ℝ} {u : ℝ -> s4_b} (f : s4_S T u):(∃w,s4_S T w/\(∀t∈s4_j T,∀x,HasDerivAt
 (fun r=>u t (AH x 0 r)) (w t x) (x 0))/\∀t∈s4_j T,∀n,H (w t) n=2*X*I*n 0*H (u t) n)/\(s4_S T (s4_g
 1 u)/\∀t∈s4_j T,∀x,HasDerivAt (u · x) (s4_g 1 u t x) t)/\∀{R},R<T->∃M≥0,∀t∈s4_a R,∀n,O n^4*‖H (u t)
 n‖<=M:=by
 have g:∀{w:ℝ->s4_b},s4_S T w->∀v:ℝ×s4_u,ContDiffOn ℝ (⊤:ℕ∞) (fun p=>fderiv ℝ (Ab w) p v) (s4_j T×ˢ
  Bd)/\∀p∈s4_j T×ˢ(Bd:Set s4_u),∀r:ℝ,HasDerivAt (fun s=>Ab w (p+(s-r)•v)) (fderiv ℝ (Ab w) p v) r:=
  fun e v=>⟨(ContDiffOn.fderiv_of_isOpen e.1 (isOpen_Ioo.prod isOpen_univ) (by simp)).clm_apply
  contDiffOn_const,fun p l r=>
   have q:HasDerivAt (fun s:ℝ=>p+(s-r)•v) v r:=(Am ((s4_aw r p).add (((s4_ag r).sub_const
    r).smul_const v))) (by simp);have h0:=((ContDiffOn.differentiableOn e.1 (by
     simp)).differentiableAt ((isOpen_Ioo.prod isOpen_univ).mem_nhds (show p+(r-r)•v∈_ by
     simpa using l))).hasFDerivAt.comp_hasDerivAt r q
   by simpa only[sub_self,zero_smul,add_zero,CC] using h0⟩
 have o:∀{v},s4_S T v->∃w,s4_S T w/\(∀t∈s4_j T,∀x,HasDerivAt (fun r=>v t (AH x 0 r)) (w t x) (x 0))
  /\∀t∈s4_j T,∀n,H (w t) n=2*X*I*n 0*H (v t) n:=fun{v} d=>by
  have c:∀t∈s4_j T,∀x,HasDerivAt (fun r=>v t (AH x 0 r)) (fderiv ℝ (Ab v) (t,x) (0,s4_W 1)) (x 0):=
   fun t a x=>(Au (by
    simpa[Prod.smul_mk] using (g d (0,s4_W 1)).2 (t,x) ⟨a,trivial⟩ (x 0):HasDerivAt (fun r=>v t (x+
     (r-x 0)•s4_W 1)) _ _)) (A6 fun r=>s4_m (v t) (s4_an (by simp)));exact⟨fun t x=>fderiv ℝ (Ab v)
   (t,x) (0,s4_W 1),⟨(g d (0,s4_W 1)).1,fun t a x m=>(c t a (fun j=>x j+m j)).unique (Au (Am
   (HasDerivAt.comp (h₂:=fun r=>v t (AH x 0 r)) (x 0+m 0) (by simpa using c t a x) ((s4_ag
   _).sub_const (m 0:ℝ))) (mul_one _)) (A6 fun r=>(s4_m (v t) (s4_an (by simp))).trans (d.2 t a (AH
   x 0 (r-m 0)) m)))⟩,c,fun t a n=>(s4_m (H · n) (funext fun x=>(c t a x).deriv.symm)).trans
   (s1_fourierCoeff_partial_deriv (d.2 t a) (contDiff_iff_contDiffAt.2 fun x=>((d.1.contDiffAt
   ((isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨a,trivial⟩)).comp x (contDiff_const.prodMk
   contDiff_id).contDiffAt).of_le (WithTop.coe_le_coe.2 le_top)) 0 n)⟩
 have dt:s4_S T (s4_g 1 u)/\∀t∈s4_j T,∀x,HasDerivAt (u · x) (s4_g 1 u t x) t:=by
  have c:∀t∈s4_j T,∀x,HasDerivAt (u · x) (fderiv ℝ (Ab u) (t,x) (1,0)) t:=fun t a x=>by
    simpa using (g f (1,0)).2 (t,x) ⟨a,trivial⟩ t
  exact⟨⟨(g f (1,0)).1.congr fun p l=>(c p.1 l.1 p.2).deriv,fun t a x m=>(Au (c t a _) (Az (s4_ay
   a.1 a.2) fun s hs=>f.2 s hs x m)).deriv.trans (c t a x).deriv.symm⟩,fun t a x=>by
    simpa only[s4_g,(c t a x).deriv] using c t a x⟩
 refine⟨o f,dt,fun{R} hR=> ?_⟩
 have it:∀k:ℕ,∃w,s4_S T w/\∀t∈s4_j T,∀n,H (w t) n=(2*X*I*n 0)^k*H (u t) n:=fun k=>by
  induction k with | zero=>exact⟨u,f,fun _ _ _=>by simp⟩ | succ k ih=>
   obtain⟨v,d,vf⟩:=ih;obtain⟨w,e,_,i⟩:=o d;exact⟨w,e,fun t a n=>by rw[i t a,vf t a,pow_succ'];ring⟩
 obtain⟨w,e,i⟩:=it 4;have y:=s4_aK hR
 have z:∀{v},s4_S T v->∃B≥0,∀t∈s4_a R,∀n,‖H (v t) n‖<=B:=fun d=>
  let p:=s4_Y y d
  let⟨B,hB,b⟩:=(s4_L p).1;⟨B,hB,fun t a n=>(AN _ n).trans (s4_at (s4_f (s4_d p a)) (b t a))⟩
 obtain⟨A,hA,bA⟩:=z f;obtain⟨B,_,bB⟩:=z e
 exact⟨A+256*B,by positivity,fun t a n=>by
  by_cases h:n=0;· simpa[h,O] using (bA t a 0).trans (by linarith)
  have q:=bB t a n;rw[i t (y a) n,s4_y,norm_pow,show ‖2*(X:ℂ)*I*n 0‖=2*X* |(n 0:ℝ)| by
    simp[s4_I BS,mul_assoc]]at q
  exact((s4_n (s4_F (s4_t n).le ((s4_a4 n).2 h) 4) (s4_o _)).trans_eq (by ring :(4*X* |(n 0:ℝ)|)^4*
   ‖H (u t) n‖=16*((2*X* |(n 0:ℝ)|)^4*‖H (u t) n‖))).trans (by linarith[hA,q])⟩
private lemma s4_by {R T i : ℝ} (o : R < T) (hσ : i <= 2) {u : ℝ -> s4_b} (f : s4_S T u):s4_2 i
 (s4_a R) u:=by
 let R':=(R+T)/2;have j:=s4_aK o
 by_cases r0:R<0;· exact⟨fun _ a=>absurd (a.1.trans a.2) (by linarith),fun _ a=>absurd (a.1.trans
  a.2) (by linarith)⟩
 have d:=(s4_N f).2.1;obtain⟨M0,h0,b0⟩:=(s4_N f).2.2 o;obtain⟨M1,z,b1⟩:=(s4_N d.1).2.2 (by
   dsimp[R'];linarith :R'<T);have c:=s4_Y j f;set K:=Ag (∑' n:s4_i,(O n^2)⁻¹)*M1;refine⟨fun t a=>
  (s4_bh (g:=2) (by push_cast;linarith) h0 (c.2 t a) (s4_d c a) (b0 t a)).1,fun t a v e=>⟨v/(K+1),
  div_pos e (by positivity),fun s b w=> ?_⟩⟩
 refine((s4_bh (g:=2) (by push_cast;linarith) (s4_r z (s4_k (s-t))) (fun x m=>by
   simp[c.2 s b x m,c.2 t a x m]) ((s4_d c b).sub (s4_d c a)) fun n=> ?_).2.trans_eq (by
   ring)).trans_lt ((s4_h w.le (by positivity)).trans_lt (s4_aJ e (lt_add_one K) (by positivity)))
 have k:=pow_pos (s4_t n) 4;have h:=s4_aK (by dsimp[R'];linarith :R'<T);rw[show H (u s-u t) n=_ from
  Aq (s4_f (s4_d c b)) (s4_f (s4_d c a)) n,<-B3 (fun r l=>s4_bv (s4_Y h f) (s4_Y h d.1) (fun _ p=>
  d.2 _ (h p)) ⟨by dsimp[R'];linarith[(AF a b l).1],by dsimp[R'];linarith[(AF a b l).2]⟩ n) (((s4_L
  (s4_Y j d.1)).2.2 n).mono (AF a b)).intervalIntegrable]
 exact(s4_h ((B2 fun q y=>(le_div_iff₀' k).2 (b1 q (by
   have m:=AF a b (AY y);exact⟨by
     dsimp[R'];linarith[m.1,a.1,b.1],by dsimp[R'];linarith[m.2,a.2,b.2]⟩) n)).trans_eq (mul_comm
  ..)) k.le).trans_eq (by have:=(s4_t n).ne';field_simp)
private lemma s4_Z {a : ℝ} {f : ℝ -> ℝ} (d : ∀ t, a < |t| -> f t = 0) {t : ℝ} (b : a < |t|):deriv f
 t=0:=(Au (s4_aw t (0:ℝ)) (Az ((isOpen_lt s4_Q continuous_abs).mem_nhds b) fun s c=>d s c)).deriv
private def s4_T (T a : ℝ) (b : ℝ -> s4_b):Prop:=s4_p T b/\∀t,a< |t| ->∀x,b t x=0
private lemma s4_aX {β T : ℝ} (l : 0 < β) (z : β < 1) {b : ℝ -> s4_b} (r : CF T b):∃a,(0<a
  /\a<T)/\(∃
 M≥0,∀t∈s4_a T,∀n,O n^4*‖H (b t) n‖<=M)/\s4_T T a b/\s4_T T a (s4_g 1 b)/\s4_T T a (s4_g 2 b)/\s4_T
 T a (fun t x=>s4_g 2 b t x+Af β (b t) x):=by
 obtain⟨j,g,a,t0,tT,o⟩:=r;obtain⟨M,hM,q⟩:=(s4_N (T:=T+1) ⟨j.contDiffOn,fun t _=>g t⟩).2.2
  (lt_add_one T);have w:∀t,a< |t| ->∀x,s4_g 1 b t x=0:=fun _ h x=>s4_Z (o · x) h
 have v:∀t,a< |t| ->∀x,s4_g 2 b t x=0:=fun _ h x=>s4_Z (fun s a=>w s a x) h;have d:∀{u:ℝ->s4_b},s4_0
  (Ab u)->(∀t,s4_v (u t))->s4_p T u:=fun c p=>⟨c.continuous.continuousOn,fun t _=>p t⟩;have k:s4_T T
  a fun t=>Af β (b t):=⟨⟨continuousOn_tsum (fun n=>Br.comp_continuousOn (((((s4_L (d j g)).2.2
  n).const_mul _).comp continuousOn_fst fun _ h=>h.1).mul (((s4_3 n).comp s4_aP).continuousOn.congr
  fun p _=>by simp[Q,mul_assoc]))) (s4_X.mul_left M) fun n p hp=>(Bp _).trans (by
   rw[show AP _=Q n p.2 by simp[Q,mul_assoc],s4_y,A8,mul_one,s4_y,AA,Ad,s4_av (s4_5 l n).1];exact
    (s4_n (s4_aU l z n) (s4_o _)).trans (s4_aM (q p.1 hp.1 n))),fun t f=>(s4_bg l z (q t f)).1⟩,fun
  t f _=>by simp[Af,show ∀n,H (b t) n=0 from fun n=>by simp[s4_R,o t _ f]]⟩
 have y:=s4_ad j g 1;have e:=s4_ad j g 2;exact⟨a,⟨t0,tT⟩,⟨M,hM,q⟩,⟨d j g,fun t h x=>o t x h⟩,⟨d y.1
  y.2.1,w⟩,⟨d e.1 e.2.1,v⟩,⟨⟨(d e.1 e.2.1).1.add k.1.1,fun t f x m=>by
   simp[show s4_g 2 b t (fun i=>x i+m i)=s4_g 2 b t x from e.2.1 t x m,k.1.2 t f x m]⟩,fun t h x=>by
   simp[v t h x,k.2 t h x]⟩⟩
private lemma s4_af {T c : ℝ} (o : c < T) {a b i j : ℝ -> s4_b} (v : s4_ae T a) (u : s4_ae T b) (d :
 s4_T T c i) (e : s4_T T c j):(AL (fun p:ℝ×s4_u=>a p.1 p.2*i p.1 p.2) (s4_a T×ˢs4_P)/\AL (fun p:ℝ×
 s4_u=>b p.1 p.2*j p.1 p.2) (s4_a T×ˢs4_P))/\(∫ t,∫ x,(a t x*i t x+b t x*j t x) ∂s4_c)=(∫ p in s4_a
 T×ˢs4_P,a p.1 p.2*i p.1 p.2)+∫ p in s4_a T×ˢs4_P,b p.1 p.2*j p.1 p.2:=by
 have m {g n:ℝ->s4_b} (s:s4_ae T g) (f:s4_p T n):=
  let⟨B,_,b⟩:=(s4_L f).1;s4_a5 s ((f.1.mono (BG (Cs _))).aestronglyMeasurable
   (measurableSet_Icc.prod (Bj 1))) ((BF (measurableSet_Icc.prod (Bj 1))).mono fun p r=>b p.1 r.1
   p.2)
 have l:=m v d.1;have k:=m u e.1
 exact⟨⟨l,k⟩,(setIntegral_eq_integral_of_forall_compl_eq_zero fun t q=>by
  have z:=not_le.1 fun h=>q (abs_le.1 (h.trans o.le));simp[d.2 t z,e.2 t z]).symm.trans ((s4_aW
   (l.add k)).2.symm.trans (AG l k))⟩
private lemma s4_bz {T a : ℝ} (i : 0 < a) (g : a < T) {F G : ℝ -> s4_b} (_ : s4_O (Ab F) (s4_a T ×ˢ
 Bd)) (d : s4_O (Ab G) (s4_a T ×ˢ Bd)) (e : ∀ t, a < |t| -> ∀ x, F t x = 0) (h : ∀ t ∈ s4_a T, ∀ x,
 HasDerivAt (F · x) (G t x) t):(∫ p in s4_a T×ˢs4_P,G p.1 p.2)=0:=by
 have p:=s4_aW (f:=Ab G) (s4_A d);have c:=i.trans g;refine p.2.trans ((CH p.1).trans ?_)
 exact Cb (Aa _ fun x=>by
  dsimp only;rw[integral_Icc_eq_integral_Ioc,<-B6 (by linarith:-T<=T),B3 (fun t b=>h t (by
    rwa[CU (by linarith)]at b) x) (ContinuousOn.intervalIntegrable (by
    {rw[CU (by linarith)];exact d.comp (continuousOn_id.prodMk s4_aY) fun t b=>⟨b,trivial⟩}))]
  simp[e T (by rwa[s4_I c]),e (-T) (by rwa[abs_neg,s4_I c])])
private lemma s4_bA {T a : ℝ} (l : 0 < a) (j : a < T) {u v c e : ℝ -> s4_b} (f : s4_p T u) (i : s4_p
 T v) (b : s4_T T a c) (d : s4_T T a e) (m : ∀ t ∈ s4_a T, ∀ x, HasDerivAt (u · x) (v t x) t) (g : ∀
 t ∈ s4_a T, ∀ x, HasDerivAt (c · x) (e t x) t):(∫ t,∫ x,(u t x*e t x+v t x*c t x) ∂s4_c)=0:=
 let s:=s4_af j (s4_A f.1) (s4_A i.1) d b;s.2.trans ((AG s.1.1 s.1.2).symm.trans (s4_bz (F:=fun t
  x=>u t x*c t x) (G:=fun t x=>u t x*e t x+v t x*c t x) l j (f.1.mul b.1.1) ((f.1.mul d.1.1).add
  (i.1.mul b.1.1)) (fun t h x=>by simp[b.2 t h x]) fun t k x=>by
   {have q:=(m t k x).mul (g t k x);rwa[add_comm]at q}))
private lemma s4_bB {T c : ℝ} (hT : 0 <= T) (q : c < T) {u v : ℝ -> s4_b} {o vn : ℕ -> ℝ -> s4_b} {m
 n : ℝ -> s4_b} (z : s4_ae T u) (y : s4_ae T v) (j : ∀ k, s4_ae T (o k)) (i : ∀ k, s4_ae T (vn k))
 (d : s4_T T c m) (e : s4_T T c n) (ze : ∀ k, (∫ t, ∫ x, (o k t x * m t x + vn k t x * n t x) ∂s4_c)
 = 0) (ut : ∀ f > 0, ∃ k, ∀ t ∈ s4_a T, (∫ x, |u t x - o k t x| ∂s4_c) <= f /\ (∫ x, |v t x - vn k t
 x| ∂s4_c) <= f):(∫ t,∫ x,(u t x*m t x+v t x*n t x) ∂s4_c)=0:=by
 obtain⟨A,hA,bA⟩:=(s4_L d.1).1;obtain⟨B,hB,bB⟩:=(s4_L e.1).1;refine eq_of_forall_dist_le fun f r=>
  ?_;set D:=2*T*(A+B)+1;obtain⟨k,hk⟩:=ut (f/D) (div_pos r (by positivity))
 have bd:∀{a b g C},0<=C->s4_ae T a->s4_ae T b->s4_T T c g->(∀t∈s4_a T,∀x,|g t x| <=C)->(∀t∈s4_a T,
  (∫ x,|a t x-b t x| ∂s4_c)<=f/D)-> |(∫ p in s4_a T×ˢs4_P,a p.1 p.2*g p.1 p.2)-∫ p in s4_a T×ˢs4_P,
  b p.1 p.2*g p.1 p.2| <=2*T*C*(f/D):=fun{a b g C} hC ai bi l w ab=>by
   have s:=(s4_af q ai bi l l).1;have di:=(ai.sub bi).abs;rw[<-A3 s.1 s.2];refine(BX _).trans (((Bl
    (s.1.sub s.2).norm (di.const_mul C) (measurableSet_Icc.prod (Bj 1)) fun p hp=>by
     dsimp only[BK];rw[Ad,<-sub_mul,abs_mul,mul_comm];exact s4_n (w p.1 hp.1 p.2) (s4_k
      _)).trans_eq (Av C _)).trans ?_)
   have p:=s4_aW di;exact(s4_h (p.2.trans_le (Y (Bl (Cv p.1) (Ck (by simp)) measurableSet_Icc ab)
    (by
     rw[CV,smul_eq_mul,AB.real,CN,sub_neg_eq_add,<-two_mul,ENNReal.toReal_ofReal (by linarith :0<=2*
      T)]))) hC).trans_eq (by ring)
 rw[Real.dist_eq,sub_zero,<-sub_zero (∫ t,∫ x,(u t x*m t x+v t x*n t x) ∂s4_c),<-ze k,(s4_af q z y d
  e).2,(s4_af q (j k) (i k) d e).2,s4_aD];exact((s4_V ..).trans (s4_w (bd hA z (j k) d bA fun t h=>
  (hk t h).1) (bd hB y (i k) e bB fun t h=>(hk t h).2))).trans ((by ring:_=2*T*(A+B)*(f/
  D)).trans_le ((s4_n (by linarith :2*T*(A+B)<=D) (by positivity)).trans_eq (s4_aG _ (by
   positivity))))
private lemma s4_bk {β T : ℝ} (h0 : 0 < β) (h1 : β < 1) {u : ℝ -> s4_b} (hu : AI β T u):AV β T u:=by
 obtain⟨uo,uc,up,_,ue⟩:=hu;refine⟨fun t i=>(up t i).1,s4_A uc,s4_A (g:=fun t x=>u t x^3) (uc.pow 3),
  fun c f=> ?_⟩
 obtain⟨d,⟨t0,tT⟩,⟨_,_,bφ⟩,p0,p1,p2,pw⟩:=s4_aX h0 h1 f;let R:=(d+T)/2;have tR:d<R:=by
   dsimp[R];linarith
 have rT:R<T:=by {dsimp[R];linarith};have k:=s4_aK rT;have sJ:s4_a R⊆s4_a T:=fun _ h=>Ac (k h)
 have y:s4_S T u:=⟨uo,fun t h=>(up t (Ac h)).1⟩;have d1:=(s4_N y).2.1;have d2:=(s4_N d1.1).2.1;
  obtain⟨_,_,bu⟩:=(s4_N y).2.2 rT;have w:=s4_ad f.1 f.2.1 0;have r:=s4_ad f.1 f.2.1 1;have j:∀{ψ},
  s4_T T d ψ->s4_T R d ψ:=fun h=>⟨s4_au sJ h.1,h.2⟩
 have ip {a b:s4_b} (o:Continuous a) (m:Continuous b):(∫ x,a x*b x ∂s4_c)=∑' n,(H a n*s4_as (H b
  n)).re:=(by
   rw[<-A3 (s4_f (v:=fun x=>(a x+b x)^2) ((o.add m).pow 2)) (s4_f (v:=fun x=>(a x-b x)^2) ((o.sub
    m).pow 2)),<-integral_div];exact Ah (Aa _ fun _=>by ring): _=((∫ x,(a x+b x)^2 ∂s4_c)-∫ x,(a x-b
    x)^2 ∂s4_c)/4).trans ((((AC (s4_ai (o.add m) 2)).sub (AC (s4_ai (o.sub m) 2))).div_const
  4).congr_fun fun n=>by
    rw[show H (a+b) n=_ from Bm (s4_f o) (s4_f m) n,show H (a-b) n=_ from Aq (s4_f o) (s4_f m) n];
     simp[<-Complex.normSq_eq_norm_sq,Complex.normSq_apply];ring).tsum_eq.symm
 have e:=(s4_Y k y).1;have c1:=(s4_Y k d1.1).1;have c2:=(s4_Y k d2.1).1;have wr:=s4_bz (F:=fun t x=>
  u t x*s4_g 1 c t x-s4_g 1 u t x*c t x) (G:=fun t x=>u t x*s4_g 2 c t x-s4_g 2 u t x*c t x) t0 tR
  ((e.mul (j p1).1.1).sub (c1.mul (j p0).1.1)) ((e.mul (j p2).1.1).sub (c2.mul (j p0).1.1)) (fun t h
  x=>by simp[p0.2 t h x,p1.2 t h x]) fun t i x=>(Am (((d1.2 t (k i) x).mul (r.2.2.1 t x)).sub ((d2.2
  t (k i) x).mul (w.2.2.1 t x)))) (by dsimp only[s4_g];ring)
 have s:=s4_af (b:=fun t x=>u t x^3) tR (s4_A e) (s4_A (g:=fun t x=>u t x^3) (show s4_O (fun p:ℝ×
  s4_u=>u p.1 p.2^3) _ from e.pow 3)) (j pw) (j p0);have wi:=(s4_A (g:=fun t x=>u t x*s4_g 2 c t x)
  (e.mul (j p2).1.1)).sub (s4_A (g:=fun t x=>s4_g 1 (s4_g 1 u) t x*c t x) (c2.mul (j p0).1.1));
  refine s.2.trans ?_;rw[<-AG s.1.1 s.1.2];refine sub_eq_zero.1 ((s4_m (_- ·) wr.symm).trans ((A3
  (s.1.1.add s.1.2) wi).symm.trans ((s4_aW ((s.1.1.add s.1.2).sub wi)).2.trans (
  setIntegral_eq_zero_of_forall_eq_zero fun t i=> ?_))));have z:=s4_bg h0 h1 (bu t i);have l:=s4_bg
  h0 h1 (bφ t (sJ i));have ut:=s4_d (s4_Y k y) i;have q:=s4_d (j p0).1 i;refine(Ah (Aa _ fun x=>show
  (u t x*(s4_g 2 c t x+Af β (c t) x)+u t x^3*c t x)-(u t x*s4_g 2 c t x-s4_g 1 (s4_g 1 u) t x*c t x)
  =u t x*Af β (c t) x-Af β (u t) x*c t x by
   have h:=ue t (k i) x;dsimp only[s4_g]at h⊢;linear_combination c t x*h)).trans ?_
 rw[A3 (s4_f (v:=fun x=>u t x*Af β (c t) x) (ut.mul l.2.1)) (s4_f (v:=fun x=>Af β (u t) x*c t x)
  (z.2.1.mul q)),ip ut l.2.1,ip z.2.1 q,sub_eq_zero]
 exact s4_H fun n=>by rw[z.2.2 n,l.2.2 n,map_mul,BJ];exact s4_m re (by ring)
private lemma s4_bC {β T M : ℝ} (h0 : 0 < β) (h1 : β < 1) (hT : 0 < T) {u v : ℝ -> s4_b} (hu : AV β
 T u) (hv : AV β T v) (hr : Bi β T fun t x => u t x - v t x) (vp : s4_p T v) (hb : ∀ t ∈ s4_a T, ∀ᵐ
 x ∂s4_c, |u t x| <= M /\ |v t x| <= M):∀t∈s4_a T,∀ᵐ x ∂s4_c,u t x=v t x:=by
 have _:=s4_aa;set J:=s4_a T;let r t x:=u t x-v t x;let q t x:=u t x^3-v t x^3;obtain⟨rc,r0,rv,vc',
  _,vz,vw⟩:=hr;have v0:=s4_aC vp;have r2:∀{t},t∈J->s4_J 0 (r t):=fun i=>(AO h0.le (rc.1 _ i)).1;have
  cd1:∀{j:ℝ->ℝ},s4_0 j->s4_0 (deriv j):=fun h=>(contDiff_infty_iff_deriv.1 h).2
 have qm:∀l∈J,An (q l) 2 s4_c/\(∫ x,q l x^2 ∂s4_c)<=9*M^4*∫ x,r l x^2 ∂s4_c:=fun l a1=>
  let vc:=(B8 (s4_d vp a1))
  let m2:An (q l) 2 s4_c:=.of_bound ((((vc.add (r2 a1).2.1.aestronglyMeasurable).pow 3).sub
   (vc.pow 3)).congr (Aa _ fun
   _=>by simp[q,r])) (2*M^3)
   ((hb l a1).mono fun _ h=>(Ad _).trans_le ((abs_sub ..).trans (by
     rw[abs_pow,abs_pow];linarith[s4_F (s4_k _) h.1 3,s4_F (s4_k _) h.2 3])))
  ⟨m2,(BE (AU m2) ((AU (r2 a1).2.1).const_mul _) ((hb l a1).mono fun _ h=>by
   simpa[sq_abs,s4_z,show(3:ℝ)^2*(M^2)^2=9*M^4 by ring] using s4_F (s4_k _) (s4_ao h.1 h.2)
    2)).trans (Av ..).le⟩
 have cf:∀{σ w},0<=σ->s4_2 σ J w->∀n,s4_O (fun t=>H (w t) n) J:=fun hσ hw n=>BY.2 fun t i ε hε=>
   let⟨δ,d0,d⟩:=hw.2 t i ε hε;⟨δ,d0,fun s hs st=>by
   have p:=AO hσ (Aw (hw.1 s hs) (hw.1 t i)).1;rw[dist_eq_norm,<-Aq (s4_M (AO hσ (hw.1 s hs)).1.2.1)
    (s4_M (AO hσ (hw.1 t i)).1.2.1)]
   exact((AN _ n).trans ((s4_aO p.1).trans p.2)).trans_lt (d s hs st)⟩
 have qc:∀n,s4_O (fun t=>H (q t) n) J:=fun n=>BY.2 fun t i ε hε=>by
  set D:=9*M^2+1;have ed:0<ε/D:=div_pos hε (by positivity);obtain⟨d1,p1,h1'⟩:=rc.2 t i _ ed;obtain
   ⟨d2,p2,h2'⟩:=v0.2 t i _ ed;refine⟨min d1 d2,lt_min p1 p2,fun s hs st=> ?_⟩;have dr:=AO h0.le (Aw
   (rc.1 s hs) (rc.1 t i)).1;have dv:=Aw (v0.1 s hs) (v0.1 t i);have ir:=(s4_M dr.1.2.1).abs;have
   iv:=(s4_M dv.1.2.1).abs.const_mul 2;rw[dist_eq_norm,<-Aq (s4_M (qm s hs).1) (s4_M (qm t i).1)];
   refine((AN _ n).trans ((Y (BE ((s4_M (qm s hs).1).sub (s4_M (qm t i).1)).abs ((ir.add
   iv).const_mul (3*M^2)) (((hb s hs).and (hb t i)).mono fun x ⟨a,b⟩=> ?_)) (by
    change(∫ x,(3*M^2)*(|r s x-r t x| +2* |v s x-v t x|) ∂s4_c)=_;rw[Av,AG ir iv,Av])).trans (s4_h
   (s4_w ((s4_aO dr.1).trans (dr.2.trans (h1' s hs (st.trans_le (min_le_left ..))).le)) (s4_h
   ((s4_aO dv.1).trans (h2' s hs (st.trans_le (min_le_right ..))).le) s4_aq)) (by
    positivity)))).trans_lt ((by ring :3*M^2*(ε/D+2*(ε/D))=9*M^2*(ε/D)).trans_lt (s4_aJ hε (by
    linarith) (by positivity)));change|u s x^3-v s x^3-(u t x^3-v t x^3)|<=_;rw[sub_sub_sub_comm];
   exact((abs_sub ..).trans (s4_w (s4_ao a.1 b.1) (s4_ao a.2 b.2))).trans (by
    rw[<-mul_add];exact s4_h (show|u s x-u t x|+ |v s x-v t x|<= |r s x-r t x|+2* |v s x-v t x|by
      linarith[(show u s x-u t x=r s x-r t x+(v s x-v t x) by dsimp[r];ring)▸s4_V (r s x-r t x) (v s
       x-v t x),s4_k (v s x-v t x)]) (by positivity))
 have ig {T₀} {f:ℝ->ℂ} {α:ℝ->ℝ} (tT:T₀<T) (fc:s4_O f J) (αc:Continuous α) (αz:∀s,T₀< |s| ->α s=0):Ai
  fun s=>f s*(α s:ℂ):=((fc.mul (AD.comp αc).continuousOn).integrableOn_compact
  isCompact_Icc).integrable_of_forall_notMem_eq_zero fun s h=>by
   simp[αz s (not_le.1 fun g=>h (abs_le.1 (g.trans tT.le)))]
 have md (n) (j:ℝ->ℝ) (χc:s4_0 j) {T₀} (t0:0<T₀) (tT:T₀<T) (a0:∀t,T₀< |t| ->j t=0):(∫ t,(H (r t) n*
  ((deriv j t:ℝ):ℂ)+H (rv t) n*(j t:ℂ)))=0/\(∫ t,(H (r t) n*((deriv (deriv j) t+V (2*β) n*j t:ℝ):ℂ)+
  H (q t) n*(j t:ℂ)))=0:=by
  have d1c:=cd1 χc;have d2c:=cd1 d1c;let md' (z:ℂ) x:=(z*Q (-n) x).re;have ts:∀z,CF T fun t x=>j t*
   md' z x:=fun _=>⟨(χc.comp contDiff_fst).mul (Ax.contDiff.comp (contDiff_const.mul ((show Q (-n)=
   fun x:s4_u=>.exp (2*X*I*(-n) 0*x 0) from funext fun _=>by simp[Q,mul_assoc])▸
   Complex.contDiff_exp.comp ((contDiff_const.mul (Bc.contDiff.comp (contDiff_apply ℝ ℝ 0))).comp
   contDiff_snd)))),fun _ _ _=>by simp[md',AX],T₀,t0,tT,fun t _ h=>by simp[a0 t h]⟩
  have lp (z:ℂ) (t:ℝ) (x:s4_u):Af β (fun y=>j t*md' z y) x=V (2*β) n*j t*md' z x:=by
   have e:md' z=fun y=>∑ m∈({-n,n}:Finset s4_i),(((if m= -n then z/2 else 0)+if m=n then s4_as z/2
    else 0)*Q m y).re:=
    funext fun x=>by
     have h0':∀(w:ℂ) (m:s4_i),(w/2*Q m x).re=(w*Q m x).re/2:=fun w m=>by
       rw[div_mul_eq_mul_div];exact Complex.div_ofNat_re _ 2
     have cj:(s4_as z*Q n x).re=(z*Q (-n) x).re:=by
       rw[<-Complex.conj_re (z*Q (-n) x),map_mul,<-s1_expMode_neg (-n) x,neg_neg]
     by_cases h: -n=n
     · rw[show({-n,n}:Finset s4_i)={n} by ext m;simp[h],CO];simp only[h,↓reduceIte,add_mul,BD,h0',
       cj,md'];ring
     · rw[Finset.sum_pair h];simp only[↓reduceIte,h,Ne.symm h,zero_add,add_zero,h0',cj,md'];ring
   have f1:=e▸BW ({-n,n}:Finset s4_i) (by simp[or_comm]) _ fun m _=>by
    have e1:(-m= -n)=(m=n):=propext neg_inj;have e2:(-m=n)=(m= -n):=propext ⟨fun h=>by
      rw[<-h,neg_neg],fun h=>by rw[h,neg_neg]⟩
    simp only[e1,e2];rw[map_add,add_comm];congr 1<;>split_ifs<;>simp[map_div₀,map_ofNat]
   dsimp only[Af];simp_rw[CQ,f1];rw[tsum_eq_sum (s:={-n,n}) fun m h=>by simp[h],e,Bz];exact AS rfl
    fun m h=>by
    have ew:V (2*β) m=V (2*β) n:=by
     rcases mem_insert.1 h with rfl | h
     · exact(s4_5 (by linarith) n).2.1
     · rw[mem_singleton.1 h]
    rw[if_pos h,ew,show AP (2*X*I*m 0*x 0)=Q m x by simp[Q,mul_assoc],<-BA];exact s4_m re (by
      push_cast;ring)
  have cb:∀{a b:ℝ->s4_b} {α:ℝ->ℝ},(∀t∈J,Ai (a t) s4_c/\Ai (b t) s4_c)->s4_O (fun t=>H (a t) n) J->
   s4_O (fun t=>H (b t) n) J->Continuous α->(∀t,T₀< |t| ->α t=0)->(∀z,(∫ t,∫ x,(a t x*(α t*md' z x)+
   b t x*(j t*md' z x)) ∂s4_c)=0)->(∫ t,(H (a t) n*(α t:ℂ)+H (b t) n*(j t:ℂ)))=0:=fun{a b α} ab ac
   bc αc αz hz=>by
   have sl:∀{g:s4_b} (gi:Ai g s4_c) (c:ℝ) (z:ℂ),Ai (fun x=>g x*(c*md' z x)) s4_c/\(∫ x,g x*(c*md' z
    x) ∂s4_c)=(z*(H g n*c)).re:=fun{g} gi c z=>by
    have ci:=((s4_a5 gi.ofReal (B8 (s4_3 (-n))) (Aa _ fun _=>(A8 (-n) _).le)).mul_const (c:
     ℂ)).const_mul z
    have eq:(fun x=>g x*(c*md' z x))=fun x=>Ax (z*((g x:ℂ)*Q (-n) x*c)):=funext fun _=>by
      simp only[md',Ca,<-BA];exact s4_m re (by ring)
    exact⟨eq▸(Bh Ax) ci,((s4_m (fun f:s4_b=>∫ x,f x ∂s4_c) eq).trans (B4 Ax ci)).trans (by
      rw[Ca,Av,BC,<-s4_R])⟩
   have rn:∀z:ℂ,(z*∫ t,(H (a t) n*(α t:ℂ)+H (b t) n*(j t:ℂ))).re=0:=fun z=>((s4_m Complex.re (Av
    ..).symm).trans (B4 Ax (((ig tT ac αc αz).add (ig tT bc χc.continuous a0)).const_mul
    z)).symm).trans ((Ah (Aa _ fun t=>by
      by_cases i:t∈J;· simp[mul_add,<-(sl (ab t i).1 (α t) z).2,<-(sl (ab t i).2 (j t) z).2,<-AG
       (sl (ab t i).1 (α t) z).1 (sl (ab t i).2 (j t) z).1]
      have g:=not_le.1 fun h=>i (abs_le.1 (h.trans tT.le));simp[αz t g,a0 t g])).trans (hz z))
   exact CS (by simpa using rn 1) (by simpa using rn (-I))
  have d1 (z) (t) (x):deriv (fun s=>j s*md' z x) t=_:=deriv_mul_const (χc.differentiable (by simp)
   _) _;have mt:∀(z:ℂ) {α:ℝ->ℝ},Continuous α->(∀t,T₀< |t| ->α t=0)->s4_T T T₀ fun t x=>α t*md' z x:=
   fun _ {_} αc αz=>⟨⟨(αc.comp continuous_fst).continuousOn.mul ((Br.comp (s4_Q.mul (s4_3 (-
   n)))).comp s4_aP).continuousOn,fun _ _ _ _=>by simp[md',AX]⟩,fun t h _=>by simp[αz t h]⟩
  exact⟨cb (fun t i=>⟨s4_M (r2 i).2.1,s4_M (vc'.1 t i).2.1⟩) (cf h0.le rc n) (cf le_rfl vc' n)
   d1c.continuous (fun _=>s4_Z a0) fun z=>by
    simpa only[d1 z] using vw _ (ts z),cb (fun t i=>⟨s4_M (r2 i).2.1,s4_M (qm t i).1⟩) (cf h0.le rc
     n) (qc n) (by fun_prop) (fun t h=>by simp[a0 t h,s4_Z (fun _=>s4_Z a0) h]) fun z=>by
    have t1:=mt (α:=fun s=>deriv (deriv j) s+V (2*β) n*j s) z (by fun_prop) fun t h=>by
      simp[a0 t h,s4_Z (fun _=>s4_Z a0) h]
    have t2:=mt z χc.continuous a0;have su:=s4_af (b:=fun t x=>u t x^3) tT hu.2.1 hu.2.2.1 t1 t2;
     have sv:=s4_af (b:=fun t x=>v t x^3) tT hv.2.1 hv.2.2.1 t1 t2;have e:∀{w:ℝ->s4_b},(∫ t,∫ x,(w t
     x*((deriv (deriv j) t+V (2*β) n*j t)*md' z x)+w t x^3*(j t*md' z x)) ∂s4_c)=∫ t,∫ x,(w t x*
     (deriv (fun s=>deriv (fun a=>j a*md' z x) s) t+Af β (fun y=>j t*md' z y) x)+w t x^3*(j t*md' z
     x)) ∂s4_c:=Ah (Aa _ fun t=>Ah (Aa _ fun _=>by
      simp only[d1 z,deriv_mul_const (d1c.differentiable (by simp) t),lp z,add_mul,mul_assoc]));
     have:=(s4_af (a:=r) (b:=q) tT (hu.2.1.sub hv.2.1) (hu.2.2.1.sub hv.2.2.1) t1 t2).2
    simp_rw[r,q,sub_mul]at this⊢;rw[this,A3 su.1.1 sv.1.1,A3 su.1.2 sv.1.2,<-s4_aD,<-su.2,<-sv.2,e,
     e,hu.2.2.2 _ (ts z),hv.2.2.2 _ (ts z),sub_self]⟩
 have du (n) (t) (i:t∈J):H (r t) n= -∫ l in 0..t,(s4_l β (t-l) n:ℂ)*H (q l) n:=by
  let ω:=V β n
  let sn s:=s4_l β (t-s) n
  let cn s:=Ao (ω*(t-s));have ac:=cf h0.le rc n;have bc:=cf le_rfl vc' n
  have snc:ContDiff ℝ (⊤:ℕ∞) sn:=by
    dsimp only[sn,s4_l];by_cases h:n=0<;>simp only[h,↓reduceIte]<;>fun_prop
  have cnc:ContDiff ℝ (⊤:ℕ∞) cn:=by fun_prop
  have sd:=s4_bi β n
  have eq:=s1_duBoisReymond_1d hT (f:=fun s=>(cn s:ℂ)*H (r s) n+(sn s:ℂ)*H (rv s) n) (g:=fun s=> -
   ((sn s:ℂ)*H (q s) n)) (((by fun_prop :Continuous _).continuousOn.mul ac).add ((by fun_prop :
   Continuous _).continuousOn.mul bc)) ((by fun_prop :Continuous _).continuousOn.mul (qc n)).neg
   (fun j χc ⟨T₀,t0,tT,a0⟩=>by
    let φ s:=sn s*j s
    let ψ s:=cn s*j s;have φc:=snc.mul χc;have ψc:=cnc.mul χc;have φ1c:=cd1 φc;have dv:∀{a a'} s,
     HasDerivAt a a' (t-s)->deriv (fun r=>a (t-r)*j r) s= -a'*j s+a (t-s)*deriv j s:=fun s h=>
     ((h.comp s ((s4_aw s t).sub (s4_ag s))).mul (χc.differentiable (by simp)
     s).hasDerivAt).deriv.trans (by dsimp;ring)
    have zφ (s) (h:T₀< |s|):φ s=0:=by
      {simp[φ,a0 s h]};have zψ (s) (h:T₀< |s|):ψ s=0:=by {simp[ψ,a0 s h]}
    have i1:=(ig tT ac (cd1 φ1c).continuous fun _=>s4_Z fun _=>s4_Z zφ).add (ig tT bc φ1c.continuous
     fun _=>s4_Z zφ);have i2:=(ig tT ac (cd1 ψc).continuous fun _=>s4_Z zψ).add (ig tT bc
     ψc.continuous zψ);have i3:=(ig (α:=fun s=>deriv (deriv φ) s+V (2*β) n*φ s) tT ac (by fun_prop)
     fun s h=>by simp[zφ s h,s4_Z (fun _=>s4_Z zφ) h]).add (ig tT (qc n) φc.continuous zφ)
    exact(Ah (Aa _ fun s=>by
      dsimp only[BK,Pi.add_apply];simp only[φ,(s4_5 h0 n).2.2.1,show ω=V β n from rfl,dv s (sd
       _).1,dv s (sd _).2,sn,cn];push_cast;ring)).trans ((A3 (i1.add i2) i3).trans (sub_eq_zero.2
     (((AG i1 i2).trans ((s4_1 (·+·) (md n _ φ1c t0 tT fun _=>s4_Z zφ).1 (md n ψ ψc t0 tT
     zψ).1).trans (add_zero 0))).trans (md n φ φc t0 tT zφ).2.symm)))) t i
  have zf {g:s4_b} (h:∀ᵐ x ∂s4_c,g x=0):H g n=0:=s4_R _ n▸Cb (h.mono fun _ e=>by simp[e]);have r0f:H
   (r 0) n=0:=zf r0;have v0f:H (rv 0) n=0:=zf vz;simpa[cn,sn,s4_l,r0f,v0f] using eq
 set K:=(2*T)^2*T*(9*M^4);set A:=(2*M)^2
 have eb:∀k:ℕ,∀t∈J,(∫ x,r t x^2 ∂s4_c)<=A*((K* |t|)^k/(BH k)):=fun k=>by
  induction k with
  | zero=>
   exact fun t i=>by
     simpa[A] using (BE (AU (r2 i).2.1) (Bn _) ((hb t i).mono fun _ h=>by
       simpa only[sq_abs] using s4_F (s4_k _) ((abs_sub ..).trans (s4_w h.1 h.2)) 2)).trans (by
       simp;ring_nf;rfl)
  | succ k ih=>
   intro t i;have d:=s4_bt (r:=0) (α:=0) (C₀:=2*T) (B:=fun l=>9*M^4*(A*((K* |l|)^k/(BH k)))) hT.le
    (by positivity) qc ((by fun_prop :Continuous _).continuousOn.integrableOn_compact isCompact_Icc)
    (s4_6 β) (fun s a _=>by simpa using (s4_aT h0 h1.le s _).1.trans a) (fun l a F=>by
     simpa using ((AC (qm l a).1).summable.sum_le_tsum F fun _ _=>s4_s _).trans (((AC (qm l
      a).1).tsum_eq.trans_le (qm l a).2).trans (s4_h (ih l a) (by positivity)))) i;have pw:∀{y:ℝ},0
    <=y->(∫ l in (0:ℝ)..y,l^k)=y^(k+1)/(k+1):=fun _=>(B3 (f:=fun l=>l^(k+1)/(k+1)) (fun l _=>(Am
    ((hasDerivAt_pow (k+1) l).div_const _)) (by push_cast;field_simp)) ((continuous_pow
    k).intervalIntegrable ..)).trans (by simp)
   have ip:(∫ l in Ak 0 t,|l| ^k)= |t| ^(k+1)/(k+1):=(le_total 0 t).elim (fun o=>by
     rw[uIoc_of_le o,Cd measurableSet_Ioc fun x (h:x∈Ioc 0 t)=>show |x| ^k=x^k by
       rw[s4_I h.1],<-B6 o,pw o,s4_av o]) fun o=>by
     rw[uIoc_of_ge o,Cd measurableSet_Ioc fun x (h:x∈Ioc t 0)=>show |x| ^k=(-x)^k by
       rw[abs_of_nonpos h.2],<-B6 o,(by
         simpa using Dq (a:=t) (b:=0) (fun x:ℝ=>x^k):(∫ x in t..0,(-x)^k)=∫ x in (0:ℝ)..(-t),x^k),pw
        (neg_nonneg.2 o),abs_of_nonpos o]
   have d2:=s4_F (A4 _) d.2 2;rw[A5 (tsum_nonneg fun _=>s4_r (s4_K _ _) (s4_s _)),s4_z,A5 (s4_r
    (s4_k t) (CT s4_aB fun _ _=>by positivity))]at d2;refine(by
     simp[<-(AC (r2 i).2.1).tsum_eq,du _ t i]:(∫ x,r t x^2 ∂s4_c)=_).trans_le (d2.trans ?_)
   rw[show(∫ l in Ak 0 t,9*M^4*(A*((K* |l|)^k/(BH k))))=9*M^4*A*K^k/(BH k)*(|t| ^(k+1)/(k+1)) by
    rw[<-ip,<-Av];exact Cd s4_aB fun _ _=>by rw[s4_z];ring,<-mul_assoc]
   exact(s4_n (s4_h (abs_le.2 i) (s4_s _)) (by positivity)).trans_eq (by
    have:=Nat.cast_ne_zero (R:=ℝ).2 k.factorial_ne_zero;rw[Nat.factorial_succ,s4_z K |t|,pow_succ'
     K];push_cast;dsimp only[K];field_simp)
 exact fun t i=>((C5 (Aa _ fun _=>s4_s _) (AU (r2 i).2.1)).1 (le_antisymm (le_of_tendsto_of_tendsto'
  tendsto_const_nhds (by
   simpa using (Real.summable_pow_div_factorial (K* |t|)).tendsto_atTop_zero.const_mul A) fun k=>eb
  k t i) (AK fun _=>s4_s _))).mono fun _ h=>sub_eq_zero.1 (sq_eq_zero_iff.1 h)
private lemma s4_bl {r : ℝ} {u v : s4_b} (b : s4_J r u) (a : s4_J r v):s4_x r (fun x=>u x-v x)=s4_x
 r (fun x=>v x-u x):=s4_m Ag (s4_H fun n=>by
 rw[Aq (s4_M b.2.1) (s4_M a.2.1),Aq (s4_M a.2.1) (s4_M b.2.1),norm_sub_rev])
private lemma s4_bc {r : ℝ} {u v w : s4_b} (c : s4_J r u) (a : s4_J r v) (b : s4_J r w):s4_x r (fun
 x=>u x-w x)<=s4_x r (fun x=>u x-v x)+s4_x r (fun x=>v x-w x):=by
 simpa only[sub_add_sub_cancel] using (Co (Aw c a).1 (Aw a b).1).2
private lemma s4_bD {r : ℝ} {I : Set ℝ} {u : ℕ -> ℝ -> s4_b} {v : ℝ -> s4_b} (c : ∀ k, s4_2 r I (u
 k)) (b : ∀ t ∈ I, s4_J r (v t)) (h : ∀ f > 0, ∃ k, ∀ t ∈ I, s4_x r (fun x => u k t x - v t x) < f):
 s4_2 r I v:=⟨b,fun t e f i=>let⟨k,hk⟩:=h (f/3) (by linarith);let⟨δ,d0,d⟩:=(c k).2 t e (f/3) (by
 linarith)
 ⟨δ,d0,fun q a g=>((s4_bc (b q a) ((c k).1 q a) (b t e)).trans (s4_w le_rfl (s4_bc ((c k).1 q a)
  ((c k).1 t e) (b t e)))).trans_lt (by
   rw[s4_bl (b q a) ((c k).1 q a)];have:=hk q a;have:=hk t e;have:=d q a g;dsimp only[s4_x]at*;
   linarith)⟩⟩
private lemma s4_bI {β T T' : ℝ} (h0 : 0 < β) (h1 : β < 1) (hT : 0 < T) (tT' : T < T') {w : ℝ ->
 s4_b} {s : ℕ -> ℝ -> s4_b} (wp : s4_p T w) (wc : s4_2 β (s4_a T) w) (w0 : ∀ x, w 0 x = 0) (ws : ∀
 k, s4_S T' (s k) /\ ∀ x, s k 0 x = 0 /\ deriv (s k · x) 0 = 0) (ww : ∀ k, ∀ t ∈ s4_a T, ∀ x, |s k t
 x - w t x| <= 2 * (1 / 2) ^ k) (vd : ∀ {k m}, k <= m -> ∀ t ∈ s4_a T, s4_x 0 (fun x => s4_g 1 (s k)
 t x - s4_g 1 (s m) t x) <= (1 / 2) ^ k):Bi β T w:=by
 have sO:=s4_aK tT';let u k:=s4_g 1 (s k);let d j t x:=u (j+1) t x-u j t x;
   let i t x:=u 0 t x+∑' j,d j t x;have c:∀k,s4_p T (u k):=fun k=>s4_Y sO (s4_N (ws k).1).2.1.1;have
  kp:∀k,s4_p T (s k):=fun k=>s4_Y sO (ws k).1;have db:∀j,∀t∈s4_a T,(∫ x,|d j t x| ∂s4_c)<=(1/2)^j:=
  fun j t a=>(Ah (Aa _ fun _=>s4_al ..)).trans_le ((s4_aO (Aw ((s4_aC (c j)).1 t a) ((s4_aC (c (j+
  1))).1 t a)).1).trans (vd j.le_succ t a))
 have vs:∀t∈s4_a T,s4_J 0 (i t)/\∀k,s4_x 0 (fun x=>u k t x-i t x)<=(1/2)^k:=fun t a=>by
  have q:∀k,s4_J 0 (u k t):=fun k=>(s4_aC (c k)).1 t a
  obtain⟨v0,o,a0⟩:=s1_sobolev_complete (d:=1) le_rfl (u · t) q fun y b=>let⟨K,hK⟩:=s4_aH 1 (half_pos
   b)
   ⟨K,fun k l z hl=>(s4_bc (q k) (q K) (q l)).trans_lt (by
     rw[s4_bl (q k) (q K)];linarith[vd z t a,vd hl t a,hK])⟩
  have di:∀j,Ai (d j t) s4_c:=fun j=>s4_f ((s4_d (c (j+1)) a).sub (s4_d (c j) a));have sm:=s4_a6 di
   s4_4.1 (db · t a);have wi:=(s4_f (s4_d (c 0) a)).add sm.1;have r:=s4_M o.2.1
  have tl:∀k,(∫ x,|u k t x-i t x| ∂s4_c)<=2*(1/2)^k:=fun k=>(Ah (sm.2.2.mono fun x hx=>by
    have ps:u 0 t x+∑ j∈range k,d j t x=u k t x:=by
      induction k with | zero=>simp | succ l ih=>rw[BI,<-add_assoc,ih];simp[d]
    rw[<-ps,show u 0 t x+∑ j∈range k,d j t x-i t x= -∑' j,d (j+k) t x by
      dsimp only[i];rw[<-(A2 hx).sum_add_tsum_nat_add k];ring,abs_neg])).trans_le
    ((s4_a6 (fun j=>di (j+k)) ((s4_a1 k).2 s4_4.1) fun j=>db (j+k) t a).2.1.trans_eq ((s4_H fun j=>
     pow_add (1/2:ℝ) j k).trans ((tsum_mul_right ..).trans (by rw[s4_4.2.1,mul_comm]))))
  have ae:v0=ᵐ[s4_c] i t:=((C5 (Aa _ fun _=>s4_k _) (r.sub wi).abs).1 (le_antisymm
   (le_of_forall_pos_le_add fun y b=>by
   obtain⟨K1,h1'⟩:=a0 _ (half_pos b);obtain⟨K2,h2'⟩:=s4_aH 2 (half_pos b);let k:=max K1 K2;have ik:=
    s4_f (s4_d (c k) a);refine(Y (Bq (g:=fun x=> |u k t x-v0 x|+|u k t x-i t x|) (r.sub wi).abs
    ((ik.sub r).abs.add (ik.sub wi).abs) fun x=>by
     dsimp only;rw[s4_al (u k t x)];exact abs_sub_le _ (u k t x) _) (AG (f:=fun x=> |u k t x-v0 x|)
    (g:=fun x=> |u k t x-i t x|) (ik.sub r).abs (ik.sub wi).abs)).trans ?_
   linarith[(s4_aO (Aw (q k) o).1).trans_lt (h1' k (s4_U ..)),(tl k).trans_lt ((s4_h (s4_a0 (by
     norm_num) (by norm_num) (s4_9 ..)) s4_aq).trans_lt h2')]) (AK fun _=>s4_k _))).mono fun _ h=>
    sub_eq_zero.1 (abs_eq_zero.1 h)
  have fe:∀{g:s4_b} n,H (fun x=>g x-i t x) n=H (fun x=>g x-v0 x) n:=fun n=>by
    simp_rw[s4_R];exact Ah (ae.mono fun _ e=>by simp[e])
  exact⟨⟨fun x m=>by
    simp only[i,d,(c _).2 t a x m],o.2.1.ae_eq ae,o.2.2.congr fun n=>by
      simp_rw[s4_R];exact s4_m _ (s4_m (‖ ·‖^2) (Ah (ae.mono fun _ e=>by simp[e])))⟩,fun k=>
   le_of_forall_pos_le_add fun y b=>let⟨K,hK⟩:=a0 y b;let l:=max k K;by
    simpa only[BM,fe,zero_add] using (s4_bc (q k) (q l) o).trans (s4_w (vd (s4_U ..) t a) (hK l
     (s4_9 ..)).le)⟩
 have dj (j):=(s4_A (c (j+1)).1).sub (s4_A (c j).1)
 have vi:s4_ae T i:=(s4_A (c 0).1).add (s4_a6 dj (s4_4.1.mul_left (2*T)) fun j=>let p:=s4_aW (dj
  j).abs
  p.2.trans_le ((Bl (Cv p.1) (Ck (by simp)) measurableSet_Icc (db j)).trans (by
    simp[AB.real,CN,hT.le,two_mul,add_mul]))).1
 refine⟨wc,Aa _ w0,i,s4_bD (fun k=>s4_aC (c k)) (fun t a=>(vs t a).1) (fun y b=>let⟨k,z⟩:=s4_aH 1 b;
  ⟨k,fun t a=>((vs t a).2 k).trans_lt (by simpa using z)⟩),vi,Aa _ fun x=>by
   simp[i,d,u,s4_g,fun k=>((ws k).2 x).2],fun φ v=> ?_⟩;obtain⟨T₀,⟨t0,tT⟩,_,p0,p1,_⟩:=s4_aX h0 h1 v;
  exact s4_bB hT.le tT (s4_A wp.1) vi (fun k=>s4_A (kp k).1) (fun k=>s4_A (c k).1) p1 p0 (fun k=>
  s4_bA t0 tT (kp k) (c k) p0 p1 (fun t a=>(s4_N (ws k).1).2.1.2 t (sO a)) fun t _=>(s4_ad v.1 v.2.1
  0).2.2.1 t) fun y b=>let⟨k,z⟩:=s4_aH 2 b;⟨k,fun t a=>⟨s4_at (s4_f ((s4_d wp a).sub (s4_d (kp k)
  a))) fun x=>((s4_al (w t x) _).trans_le (ww k t a x)).trans z.le,(Ah (Aa _ fun _=>s4_al
  ..)).trans_le ((s4_aO (Aw ((s4_aC (c k)).1 t a) (vs t a).1).1).trans (((vs t a).2 k).trans (by
   linarith[show(0:ℝ)<=(1/2)^k by positivity])))⟩⟩
private lemma s4_bJ (β s η : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) (hs0 : 0 < s) (hsη : s < η) (hη1 : η <=
 1) (o : ℕ -> ℝ -> s4_b) (uLin : ℝ -> s4_b) (hf : ∀ N, 1 <= N -> s4_0 (Ab (o N)) /\ (∀ t, s4_v (o N
 t)) /\(∃ R : ℕ, ∀ t n, (R : ℤ) < |n 0| -> H (o N t) n = 0) /\ ∀ t x, s4_g 2 (o N) t x + Af β (o N
 t) x = 0) (hc0 : Continuous (Ab uLin)) (hh0 : ∀ t, s4_q η (uLin t)) (hcv : ∀ ε > 0, ∃ N₀, ∀ N≥ N₀,
 ∀ t ∈ s4_a 1, s4_e η (fun x => o N t x - uLin t x) < ε):∃T>0,T<=1/\∃(i:ℕ->ℝ->s4_b) (w:ℝ->s4_b),(∀N,
 1<=N->AI β T (i N)/\(∀x,i N 0 x=o N 0 x/\deriv (i N · x) 0=deriv (o N · x) 0)/\∀v,AI β T v->(∀x,v 0
 x=o N 0 x/\deriv (v · x) 0=deriv (o N · x) 0)->∀t∈s4_a T,∀x,v t x=i N t x)/\s4_O (Ab w) (s4_a T×ˢ
 Bd)/\(∀t∈s4_a T,s4_q η (w t)/\s4_J (s+β) (w t))/\s4_2 (s+β) (s4_a T) w/\Bi β T w/\AV β T (fun t x=>
 uLin t x+w t x)/\(∀ε>0,∃N₀,∀N≥N₀,∀t∈s4_a T,s4_e η (fun x=>(i N t x-o N t x)-w t x)<ε/\s4_x (s+β)
 (fun x=>(i N t x-o N t x)-w t x)<ε)/\∀u',AV β T u'->Bi β T (fun t x=>u' t x-uLin t x)->(∃M',∀t∈s4_a
 T,∀ᵐ x ∂s4_c, |u' t x-uLin t x| <=M')->∀t∈s4_a T,∀ᵐ x ∂s4_c,u' t x=uLin t x+w t x:=by
 have _:=s4_aa;have a2:=hs0.trans hsη;set I1:=s4_a 1;obtain⟨CK,hCK,hK⟩:=s4_bo β hβ0 hβ1;obtain⟨Ce,
  hCe,emb⟩:=CM 1 le_rfl s η hs0 hsη hη1
 have htr {a b c} (ha:s4_q η a) (hb:s4_q η b) (hc:s4_q η c):s4_e η (fun x=>a x-b x)<=s4_e η (fun x=>
  a x-c x)+s4_e η (fun x=>b x-c x):=by
   have n:=Cr (s4_G a2 hb hc).1;simpa only[show(fun x=>a x-c x+ -(b x-c x))=fun x=>a x-b x from
    funext fun _=>by ring,n.2] using (A9 a2 (s4_G a2 ha hc).1 n.1).2
 have hpt:∀{u},s4_q η u->∀x,|u x| <=s4_e η u:=fun h=>(Aj a2 h).2.1
 have fl (N) (hN:1<=N):∃L>0,∀{α},0<α->α<=1->∀t∈I1,s4_q α (o N t)/\s4_e α (o N t)<=L:=by
  obtain⟨fc,fp,_⟩:=hf N hN;obtain⟨w,hw,hd,_⟩:=(s4_N (T:=2) ⟨fc.contDiffOn,fun t _=>fp t⟩).1;obtain
   ⟨A,hA,bA⟩:=(s4_L (T:=1) ⟨fc.continuous.continuousOn,fun t _=>fp t⟩).1;obtain⟨B,hB,bB⟩:=(s4_L (T:=
   1) ⟨hw.1.continuousOn.mono (AR (fun _ h=>⟨by linarith[h.1],by linarith[h.2]⟩) AQ),fun t h=>hw.2 t
   ⟨by linarith[h.1],by linarith[h.2]⟩⟩).1;refine⟨3*A+2*B+1,by
    positivity,fun{α} a0 a1 t l=>(AM a0 hA (by positivity :0<=2*(A+B)) (fp t) (fc.continuous.comp
     (s4_Q.prodMk s4_am)) (bA t l) fun x y=> ?_).imp_right fun h=>h.trans (by linarith)⟩;set d:= |x
   0-y 0|;rw[show Ag (∑ j:Fin 1,(x j-y j)^2)=d by simp[d,CZ]]
  by_cases g:1<=d;· exact((abs_sub ..).trans (s4_w (bA t l x) (bA t l y))).trans ((by linarith :A+A
   <=2*(A+B)).trans (le_mul_of_one_le_right (by positivity) (one_le_rpow g a0.le)))
  have lip: |o N t x-o N t y| <=B*d:=by
    simpa only[Ad,show AH x 0 (x 0)=x from s4_an rfl,show AH x 0 (y 0)=y from s4_an rfl] using
     convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f:=fun r=>o N t (AH x 0 r)) (fun r _=>
     (BV (by
      simpa only[update_idem,update_self] using hd t ⟨by linarith[l.1],by linarith[l.2]⟩ (AH x 0
       r):HasDerivAt _ _ r))) (fun r _=>(Ad _).trans_le (bB t l _)) (mem_univ (y 0)) (mem_univ (x
     0))
  by_cases d0:d=0;· simpa[d0,zero_rpow a0.ne'] using lip
  exact lip.trans (by
    {have dge:0<=d:=s4_k (x 0-y 0);have rd:d<=d^α:=by
      {simpa only[BR] using rpow_le_rpow_of_exponent_ge (lt_of_le_of_ne dge (Ne.symm d0)) (not_le.1
       g).le a1};nlinarith[rpow_nonneg dge α,hA,hB]})
 obtain⟨N₁,hN₁⟩:=hcv 1 one_pos;obtain⟨L₁,hL₁,bL₁⟩:=fl (max N₁ 1) (s4_9 ..)
 have uM (t) (l:t∈I1):s4_e η (uLin t)<=L₁+1:=by
  have q:=bL₁ a2 hη1 t l;have n:=Cr (s4_G a2 q.1 (hh0 t)).1;exact((A9 a2 q.1 n.1).2.trans_eq' (s4_m
   (s4_e η) (funext fun _=>by ring))).trans (by linarith[n.2,hN₁ (max N₁ 1) (s4_U N₁ 1) t l,q.2])
 let gf (k:ℕ):ℝ:=if g:1<=k then(fl k g).choose else 0
 let S₁:=(range (N₁+1)).sup' nonempty_range_add_one gf
 set M:=max (L₁+2) S₁;have hM:0<M:=lt_max_of_lt_left (by linarith);have lM:L₁+1<=M:=by
   linarith[s4_U (L₁+2) S₁]
 have fM (N) (hN:1<=N) (t) (l:t∈I1):s4_q η (o N t)/\s4_e η (o N t)<=M:=
   let p:=(Cc (fl N hN)).2 a2 hη1 t l;⟨p.1,if g:N<=N₁ then p.2.trans (((dif_pos hN).symm.trans_le
  (le_sup' gf (Bt.2 (CL g)))).trans (s4_9 ..))else((A9 a2 (s4_G a2 p.1 (hh0 t)).1 (hh0
  t)).2.trans_eq' (s4_m (s4_e η) (funext fun _=>by ring))).trans (by
   linarith[hN₁ N (by omega) t l,uM t l,s4_U (L₁+2) S₁])⟩;set T':=min 1 (1/(25*M*√CK));have hT':0<
  T':=lt_min one_pos (by positivity);have hT1':T'<=1:=min_le_left ..;let T:=T'/2;have hT:0<T:=
  half_pos hT';have tT':T<T':=half_lt_self hT';have hT1:T<=1:=tT'.le.trans hT1';set J:=s4_a T;have
  sO:=s4_aK tT';have sJ:=s4_bm tT'.le;have s1:=s4_bm hT1'
 obtain⟨W,Wp,Wl⟩:=s4_bE hβ0 hβ1 hCK hT' hM a2 hη1 (by
  have q:=s4_F (by positivity) ((s4_n (min_le_right 1 (1/(25*M*√CK))) (by positivity)).trans_eq
   (one_div_mul_cancel (by positivity :25*M*√CK≠0))) 2
  rw[one_pow,s4_z,s4_z,s4_z,A5 hCK.le]at q;nlinarith[show 0<=CK*T'^2*M^2 by positivity]) fun t F fp
   fc fs=>((Cc (hK t)).2.2.2.2 F fp fc fs).2.2
 have fo {N} (hN:1<=N):s4_D T' M η (o N):=let⟨fc,fp,⟨R,zR⟩,_⟩:=hf _ hN;
  ⟨⟨⟨fc.continuous.continuousOn,fun t _=>fp t⟩,R,fun t _=>zR t⟩,fun t l=>fM _ hN t (s1 l)⟩;
   let wN N:=W (o N);let i N t x:=o N t x+wN N t x;let vt N:=s4_g 1 (wN N);have wn {N} (hN:1<=N):=Wp
  _ (fo hN)
 have wm {N} (hN:1<=N):=let⟨fc,fp,fb,_⟩:=hf N hN;let⟨L,hL,bL⟩:=fl N hN;let p:=Wp _ (fo hN)
  s4_bH hβ0 hβ1 hT' hT1' fc fp fb p.1 ⟨2*L,by
    positivity,p.2.2.2.1 hL.le fun q hq=>bL one_pos le_rfl q (s1 hq)⟩ p.2.2.2.2
 have smN (N) (hN:1<=N):AI β T (i N)/\(∀x,i N 0 x=o N 0 x/\deriv (i N · x) 0=deriv (o N · x) 0)/\∀v,
  AI β T v->(∀x,v 0 x=o N 0 x/\deriv (v · x) 0=deriv (o N · x) 0)->∀t∈J,∀x,v t x=i N t x:=by
  obtain⟨fc,fp,⟨R,hR⟩,fe⟩:=hf N hN;obtain⟨ws,wz,we,_⟩:=wm hN;have wp:=(wn hN).1;set f:=o N;set w:=wN
   N;have us':ContDiffOn ℝ (⊤:ℕ∞) (Ab (i N)) (s4_j T'×ˢSet.univ):=fc.contDiffOn.add ws.1;have d1f:=
   s4_ad fc fp 0;have d2f:=s4_ad fc fp 1;have d1w:=(s4_N ws).2.1;have d2w:=(s4_N d1w.1).2.1
  have sw:AI β T _:=⟨us'.mono (AR (Cm (by linarith[hT',tT']) tT'.le) AQ),
   fc.continuous.continuousOn.add (wp.1.mono (AR sJ AQ)),fun t l=>⟨fun x m=>s4_1 (·+·) (fp t x m)
   (wp.2 t (sJ l) x m),contDiffOn_univ.1 (us'.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ _=>
   ⟨sO l,trivial⟩)⟩,fun x=>(us'.of_le (WithTop.coe_le_coe.2 le_top)).comp (contDiffOn_id.prodMk
   contDiffOn_const) fun _ l=>⟨sO l,trivial⟩,fun t l x=>by
    obtain⟨_,_,bw⟩:=(s4_N ws).2.2 tT';have ti:=Ac l;have to':=sO ti;have d2u:s4_g 2 (i N) t x=s4_g 2
     f t x+s4_g 2 w t x:=(Au ((d2f.2.2.1 t x).add (d2w.2 t to' x)) (Az (s4_ay to'.1 to'.2) fun q
     hq=>((d1f.2.2.1 q x).add (d1w.2 q hq x)).deriv)).deriv;have lf:=Bm (u:=f t) (v:=w t) (s4_f
     (fc.continuous.comp (s4_Q.prodMk s4_am))) (s4_f (s4_d wp (sJ ti)))
    have sf:Summable fun n=>((V (2*β) n:ℂ)*H (f t) n* .exp (2*X*I*n 0*x 0)).re:=
     summable_of_ne_finset_zero (s:=s4_ac R) fun _ m=>by simp[hR t _ (not_le.1 (mt s4_aj.2 m))]
    have sw':Summable fun n=>((V (2*β) n:ℂ)*H (w t) n* .exp (2*X*I*n 0*x 0)).re:=.of_norm (Ap (fun
     _=>s4_k _) (fun n=>(Bp _).trans (by
      rw[show AP _=Q n x by simp[Q,mul_assoc],s4_y,A8,mul_one,s4_y,AA,Ad,s4_av (s4_5 hβ0 n).1];exact
       (s4_n (s4_aU hβ0 hβ1 n) (s4_o _)).trans (s4_aM (bw t ti n)))) (s4_X.mul_left _))
    change s4_g 2 (i N) t x+Af β (i N t) x+i N t x^3=0
    rw[d2u,show Af β (i N t) x=Af β (f t) x+Af β (w t) x from(s4_H fun n=>by
      rw[lf n];exact(s4_m re (by ring)).trans (BD ..)).trans (sf.tsum_add sw')];dsimp only[i,f,w];
     linarith[fe t x,we t to' x]⟩
  have id0 (x):i N 0 x=f 0 x/\deriv (i N · x) 0=deriv (f · x) 0:=⟨(s4_m (f 0 x+ ·) (wz x).1).trans
   (add_zero _),((d1f.2.2.1 0 x).add (d1w.2 0 (sO ⟨by linarith[hT],hT.le⟩) x)).deriv.trans (by
    simp[s4_g,(wz x).2])⟩
  refine⟨sw,id0,fun v hv vid t l x=> ?_⟩;have up:s4_p T (i N):=⟨sw.2.1,fun q hq=>(sw.2.2.1 q hq).1⟩;
   have vp:s4_p T v:=⟨hv.2.1,fun q hq=>(hv.2.2.1 q hq).1⟩;obtain⟨Bu,_,bU⟩:=(s4_L up).1;obtain⟨Bv,_,
   bV⟩:=(s4_L vp).1;refine Set.EqOn.of_subset_closure ?_ (vp.1.comp (continuousOn_id.prodMk s4_aY)
   fun _ h=>⟨h,trivial⟩) (up.1.comp (continuousOn_id.prodMk s4_aY) fun _ h=>⟨h,trivial⟩) Ac (by
    rw[closure_Ioo (by linarith[hT])]) l;intro q qT;set r:=(|q| +T)/2;have hr:r∈Ioo 0 T:=⟨by
    dsimp[r];linarith[hT,s4_k q],by dsimp[r];linarith[abs_lt.2 qT]⟩
  have sr:s4_a r⊆s4_j T:=fun _ h=>⟨by linarith[h.1,hr.2],by linarith[h.2,hr.2]⟩;have sj:s4_a r⊆J:=
   fun _ h=>Ac (sr h);have rsw {g} (hg:AI β T g):AI β r g:=⟨hg.1.mono (AR (Cm (by linarith[hr.2])
   hr.2.le) AQ),hg.2.1.mono (AR sj AQ),fun q hq=>hg.2.2.1 q (sj hq),fun y=>(hg.2.2.2.1 y).mono sj,
   fun q hq=>hg.2.2.2.2 q (Cm (by linarith[hr.2]) hr.2.le hq)⟩;have ds:s4_S T fun q y=>v q y-i N q
   y:=⟨hv.1.sub sw.1,fun q hq y m=>by simp[(hv.2.2.1 q (Ac hq)).1 y m,(sw.2.2.1 q (Ac hq)).1 y m]⟩;
   have dd:=(s4_N ds).2.1;have dp:=s4_Y sr dd.1;have zT:(0:ℝ)∈s4_j T:=⟨by linarith[hT],hT⟩
  have aq:=s4_bC (M:=max Bu Bv) hβ0 hβ1 hr.1 (s4_bk hβ0 hβ1 (rsw hv)) (s4_bk hβ0 hβ1 (rsw sw))
   ⟨s4_by hr.2 (by linarith[hr.1]) ds,Aa _ fun y=>by
    simp[(vid y).1,(id0 y).1],_,s4_aC dp,s4_A dp.1,Aa _ fun y=>(((s4_N (T:=T) ⟨hv.1,fun q hq=>
     (hv.2.2.1 q (Ac hq)).1⟩).2.1.2 0 zT y).sub ((s4_N (T:=T) ⟨sw.1,fun q hq=>(sw.2.2.1 q (Ac
     hq)).1⟩).2.1.2 0 zT y)).deriv.trans (sub_eq_zero.2 ((vid y).2.trans (id0 y).2.symm)),fun φ hφ=>
     let⟨T₀,⟨t0,tR⟩,_,p0,p1,_⟩:=s4_aX hβ0 hβ1 hφ
     s4_bA t0 tR (s4_Y sr ds) dp p0 p1 (fun q a=>dd.2 q (sr a)) fun q _=>(s4_ad hφ.1 hφ.2.1 0).2.2.1
      q⟩
   (s4_au sj up) (fun q a=>Aa _ fun y=>⟨(bV q (sj a) y).trans (s4_9 ..),(bU q (sj a) y).trans (s4_U
    ..)⟩) q (abs_le.1 (by dsimp[r];linarith[abs_lt.2 qT]))
  have qi:=Ac qT;exact sub_eq_zero.1 (C6 (fun z m=>by simp[vp.2 q qi z m,up.2 q qi z m]) ((s4_d vp
   qi).sub (s4_d up qi)) (fun n=>s4_R _ n▸Cb (aq.mono fun _ e=>by simp[e])) x)
 have gp {N} (hN:1<=N):s4_p T' fun t x=>i N t x^3:=⟨((fo hN).1.1.1.add (wn hN).1.1).pow 3,fun t l x
  m=>s4_m (· ^3) (s4_1 (·+·) ((hf N hN).2.1 t x m) ((wn hN).1.2 t l x m))⟩
 have fsb {R} {κ:ℝ->s4_i->ℝ} {a b g1 g2} (hR:0<=R) (κc:∀n,Continuous (κ · n)) (pa:s4_p R a) (pb:s4_p
  R b) (p1:s4_p R g1) (p2:s4_p R g2) (e1:∀t∈s4_a R,∀n,H (a t) n= -∫ τ in 0..t,(κ (t-τ) n:ℂ)*H (g1 τ)
  n) (e2:∀t∈s4_a R,∀n,H (b t) n= -∫ τ in 0..t,(κ (t-τ) n:ℂ)*H (g2 τ) n) (t) (l:t∈s4_a R) (n):H (fun
  x=>a t x-b t x) n= -∫ τ in 0..t,(κ (t-τ) n:ℂ)*H (fun x=>g1 τ x-g2 τ x) n:=by
  rw[Aq (s4_f (s4_d pa l)) (s4_f (s4_d pb l)),e1 t l n,e2 t l n,sub_neg_eq_add,neg_add_eq_sub,<-
   neg_sub,<-B7 (s4_ap hR κc p1 l n) (s4_ap hR κc p2 l n)];exact s4_m (- ·) (Ay fun τ hτ=>by
    have j:=AF ⟨by linarith,hR⟩ l hτ;rw[<-mul_sub,<-Aq (s4_f (s4_d p1 j)) (s4_f (s4_d p2 j))])
 have dm {δ N K} (hδ:0<=δ) (hN:1<=N) (hK:1<=K) (df:∀t∈I1,s4_e η (fun x=>o N t x-o K t x)<=δ) (t) (l:
  t∈J):s4_e η (fun x=>wN N t x-wN K t x)<=2*δ/\s4_x (s+β) (fun x=>wN N t x-wN K t x)<=1944*Ce*M^2*δ
  /\s4_x 0 (fun x=>vt N t x-vt K t x)<=81*M^2*δ:=by
  have hd:=Wl (fo hN) (fo hK) hδ fun q hq=>df q (s1 hq)
  have c3 (τ) (hτ:τ∈s4_a T'):(s4_J s (fun x=>i N τ x^3-i K τ x^3)/\s4_x s (fun x=>i N τ x^3-i K τ x^
   3)<=486*Ce*M^2*δ)/\∀x,|i N τ x^3-i K τ x^3| <=81*M^2*δ:=by
   have ub {L} (hL:1<=L):(s4_q η (i L τ)/\s4_e η (i L τ)<=3*M)/\∀x,|i L τ x| <=3*M:=
    let f0:=fM _ hL τ (s1 hτ)
    let w0:=(wn hL).2.2.1 τ hτ
    let a:=(A9 a2 f0.1 w0.1).imp_right fun h=>h.trans (by linarith[f0.2,w0.2]);⟨a,fun x=>(hpt a.1
     x).trans a.2⟩
   have u1:=ub hN;have u2:=ub hK
   have ds:s4_e η (fun x=>i N τ x-i K τ x)<=3*δ:=by
     simpa only[i,s4_aD] using (A9 a2 (s4_G a2 (fM N hN τ (s1 hτ)).1 (fM K hK τ (s1 hτ)).1).1 (s4_G
      a2 ((wn hN).2.2.1 τ hτ).1 ((wn hK).2.2.1 τ hτ).1).1).2.trans (by
       linarith[df τ (s1 hτ),hd τ hτ])
   have ch:=s4_br a2 (by positivity) u1.1.1 u2.1.1 u1.2 u2.2;exact⟨(emb _ ch.1).imp_right fun h=>
    h.trans ((s4_h (ch.2.trans ((mul_le_mul (by nlinarith[hM,u1.1.2,u2.1.2]) ds (Aj a2 (s4_G a2
    u1.1.1 u2.1.1).1).1 (by positivity :0<=162*M^2)).trans_eq (by ring:_=486*M^2*δ)))
    hCe.le).trans_eq (by ring)),fun x=>(s4_ao (u1.2 x) (u2.2 x)).trans ((s4_h ((hpt (s4_G a2 u1.1.1
    u2.1.1).1 x).trans ds) (by positivity)).trans_eq (by ring))⟩
  have gd:s4_p T' fun τ x=>i N τ x^3-i K τ x^3:=⟨(gp hN).1.sub (gp hK).1,fun τ hτ x m=>s4_1 (· - ·)
   ((gp hN).2 τ hτ x m) ((gp hK).2 τ hτ x m)⟩
  have vp {L} (hL:1<=L):=s4_Y sO (s4_N (wm hL).1).2.1.1;have d1:=s4_bf (r:=s) (α:=β) (C₀:=4) hT'.le
   (by positivity) zero_le_four (s4_6 β) (fun q a n=>(s4_aT hβ0 hβ1.le q n).2.trans (s4_n (by
    linarith) (s4_K n _))) gd (fun b a=>(c3 b a).1) (sJ l);have d2:=s4_bf (r:=0) (α:=0) (B:=81*M^2*
   δ) (C₀:=1) (κ:=fun q n=>Ao (V β n*q)) hT.le (by positivity) s4_aA (fun _=>by fun_prop) (fun _ _
   _=>by simpa using Cn _) (s4_au sJ gd) (fun b a=>s4_bj (by positivity) (gd.2 b (sJ a)) (s4_d gd
   (sJ a)) (c3 b (sJ a)).2) l;exact⟨hd t (sJ l),((s4_m (fun c:s4_i->ℝ=>Ag (∑' n,c n)) (funext fun
   n=>s4_m (_* · ^2) ((s4_m norm (fsb hT'.le (s4_6 β) (wn hN).1 (wn hK).1 (gp hN) (gp hK) (wn
   hN).2.2.2.2 (wn hK).2.2.2.2 t (sJ l) n)).trans (norm_neg _)))).trans_le d1.2).trans (by
    nlinarith[show 0<=Ce*M^2*δ by positivity]),((s4_m (fun c:s4_i->ℝ=>Ag (∑' n,c n)) (funext fun n=>
   s4_1 (·*· ^2) (by rw[zero_add]) ((s4_m norm (fsb hT.le (κ:=fun q n=>Ao (V β n*q)) (fun _=>by
    fun_prop) (vp hN) (vp hK) (s4_au sJ (gp hN)) (s4_au sJ (gp hK)) (fun q h=>(wm hN).2.2.2 q (sO
   h)) (fun q h=>(wm hK).2.2.2 q (sO h)) t l n)).trans (norm_neg _)))).trans_le d2.2).trans (by
    nlinarith[show 0<=M^2*δ by positivity])⟩
 set Dc:=4+162*M^2;let ek (k:ℕ):=(1/2:ℝ)^k/Dc;
   let nk (k:ℕ):=max (k+1) (hcv (ek k) (by positivity)).choose;have np:∀k,1<=nk k:=fun k=>
  k.succ_pos.trans_le (s4_U ..);have ekb (k):=(Cc (hcv (ek k) (by positivity))) (nk k) (s4_9 (k+1)
  _)
 have kd:∀{k m},k<=m->∀t∈J,s4_e η (fun x=>wN (nk k) t x-wN (nk m) t x)<=(1/2)^k/\s4_x 0 (fun x=>vt
  (nk k) t x-vt (nk m) t x)<=(1/2)^k:=fun{k m} hkm t l=>by
  have q:=dm (by positivity :0<=2*ek k) (np k) (np m) (fun r a=>(htr (fM _ (np k) r a).1 (fM _ (np
   m) r a).1 (hh0 r)).trans (by
    linarith[ekb k r a,(ekb m r a).trans_le (div_le_div_of_nonneg_right (s4_a0 (by norm_num) (by
      norm_num) hkm) (by positivity))])) t l;exact⟨q.1.trans ((by ring :2*(2*ek k)=4*ek k).trans_le
   (s4_aJ (by positivity) (by linarith[sq_pos_of_pos hM]) (by positivity)).le),q.2.2.trans ((by ring
   :81*M^2*(2*ek k)=162*M^2*ek k).trans_le (s4_aJ (by positivity) (by linarith) (by
    positivity)).le)⟩
 let w t x:=wN (nk 0) t x+∑' j,(wN (nk (j+1)) t x-wN (nk j) t x);have wb:∀j,∀t∈J,∀x,|wN (nk (j+1))
  t x-wN (nk j) t x| <=(1/2)^j:=fun j t l x=>(s4_al ..).trans_le ((hpt (s4_G a2 ((wn (np j)).2.2.1 t
  (sJ l)).1 ((wn (np (j+1))).2.2.1 t (sJ l)).1).1 x).trans (kd j.le_succ t l).1);have wp:s4_p T w:=
  ⟨(s4_au sJ (wn (np 0)).1).1.add (continuousOn_tsum (fun j=>(s4_au sJ (wn (np (j+1))).1).1.sub
  (s4_au sJ (wn (np j)).1).1) s4_4.1 fun j p hp=>wb j p.1 hp.1 p.2),fun t l x m=>by
   have e k:=(wn (np k)).1.2 t (sJ l) x m;simp only[w,wN,e]⟩;have wt (t) (l:t∈J) (x):=(s4_bs (u:=
  fun k=>wN (nk k) t x) (A:=1) fun j=>(Y (wb j t l x)) (one_mul _).symm).imp_right fun h k=>(Y (h
  k)) (s4_m (· *_) (mul_one 2))
 have wns:∀{N},1<=N->s4_2 (s+β) J (wN N):=fun hN=>s4_by tT' (by linarith) (wm hN).1
 have cwN:∀{δ N},0<δ->1<=N->(∀t∈I1,s4_e η (fun x=>o N t x-uLin t x)<=δ)->∀t∈J,(s4_q η (w t)/\s4_e η
  (fun x=>wN N t x-w t x)<=8*δ)/\s4_J (s+β) (w t)/\s4_x (s+β) (fun x=>wN N t x-w t x)<=3888*Ce*M^2*
  δ:=fun{δ N} hδ hN df t l=>by
  obtain⟨K,hK⟩:=s4_aH (1/Dc) hδ;have dK:∀k,∀q∈I1,s4_e η (fun x=>o N q x-o (nk (k+K)) q x)<=2*δ:=fun
   k q hq=>(htr (fM N hN q hq).1 (fM _ (np _) q hq).1 (hh0 q)).trans (by
    linarith[df q hq,(ekb (k+K) q hq).trans (((div_le_div_of_nonneg_right (s4_a0 (by norm_num) (by
      norm_num) (Nat.le_add_left K k)) (by positivity)).trans_eq (div_eq_inv_mul ..)).trans_lt (by
      simpa only[one_div] using hK))])
  have dp:s4_v fun x=>wN N t x-w t x:=fun x m=>by simp[wN,(wn hN).1.2 t (sJ l) x m,wp.2 t l x m]
  have dc:=(s4_d (wn hN).1 (sJ l)).sub (s4_d wp l);have dh:=s4_a8 a2 (by positivity :0<=4*δ) dp dc
   (fun k=>⟨(s4_G a2 ((wn hN).2.2.1 t (sJ l)).1 ((wn (np _)).2.2.1 t (sJ l)).1).1,(dm (by
    positivity) hN (np _) (dK k) t l).1.trans_eq (by ring)⟩) fun x=>tendsto_const_nhds.sub ((BZ K).2
   (wt t l x).1);set B:=3888*Ce*M^2*δ;have fs:∀F:Finset s4_i,∑ n∈F,O n^(2*(s+β))*‖H (fun x=>wN N t x
   -w t x) n‖^2<=B^2:=fun F=>s4_aQ (tendsto_finsetSum F fun n _=>(((BZ K).2 (s4_bp (fun k=>(s4_d (wn
   hN).1 (sJ l)).sub (s4_d (wn (np k)).1 (sJ l))) dc (s4_4.2.2 2) (fun k x=>by
    change |wN N t x-wN (nk k) t x-(wN N t x-w t x)| <=_;rw[sub_sub_sub_cancel_left,s4_al];exact(wt
     t l x).2 k) n)).norm.pow 2).const_mul _) fun k=>((Aw ((wns hN).1 t l) ((wns (np (k+K))).1 t
   l)).1.2.2.sum_le_tsum F fun _ _=>s4_r (s4_K _ _) (s4_s _)).trans ((A5 (tsum_nonneg fun _=>s4_r
   (s4_K _ _) (s4_s _))).symm.trans_le (s4_F (A4 _) ((dm (by positivity) hN (np _) (dK k) t
   l).2.1.trans_eq (by ring)) 2))
  have sm:=summable_of_sum_le (fun _=>s4_r (s4_K _ _) (s4_s _)) fs;exact⟨⟨by
    simpa only[wN,sub_sub_cancel] using (s4_G a2 ((wn hN).2.2.1 t (sJ l)).1 dh.1).1,dh.2.trans_eq
     (by ring)⟩,by
    simpa only[sub_sub_cancel] using (Aw ((wns hN).1 t l) ⟨dp,s4_ai dc 2,sm⟩).1,s4_ab (by
      positivity) (C4 sm fs)⟩
 have hw0:∀t∈J,s4_q η (w t)/\s4_J (s+β) (w t):=fun t l=>
  let q:=cwN (by positivity :0<2*M) le_rfl (fun q a=>(s4_G a2 (fM 1 le_rfl q a).1 (hh0 q)).2.trans
   (by linarith[(fM 1 le_rfl q a).2,uM q a])) t l;⟨q.1.1,q.2.1⟩
 have cv:∀ε>0,∃N₀,∀N≥N₀,∀t∈J,s4_e η (fun x=>wN N t x-w t x)<ε/\s4_x (s+β) (fun x=>wN N t x-w t x)<
  ε:=fun ε hε=>
  let D:=9+3888*Ce*M^2;let⟨N₀,hN₀⟩:=hcv (ε/D) (div_pos hε (by positivity))
  ⟨max N₀ 1,fun N hN t l=>
    let q:=cwN (div_pos hε (by positivity)) ((s4_9 ..).trans hN) (fun r a=>(hN₀ N ((s4_U ..).trans
     hN) r a).le) t l
   ⟨q.1.2.trans_lt (s4_aJ hε (by linarith[s4_r hCe.le (s4_s M)]) (by positivity)),q.2.2.trans_lt
    (s4_aJ hε (by linarith) (by positivity))⟩⟩
 have wsc:s4_2 (s+β) J w:=s4_bD (fun k=>wns k.succ_pos) (fun t l=>(hw0 t l).2) fun ε hε=>
   let⟨N₀,h⟩:=cv ε hε;⟨N₀,fun t l=>(h (N₀+1) N₀.le_succ t l).2⟩
 have zr:=s4_bI hβ0 hβ1 hT tT' wp ⟨fun t l=>(AO (by linarith) (hw0 t l).2).1,fun t l ε hε=>
   let⟨δ,d0,d⟩:=wsc.2 t l ε hε;⟨δ,d0,fun q hq qt=>(AO (by linarith) (Aw (hw0 q hq).2 (hw0 t
  l).2).1).2.trans_lt (d q hq qt)⟩⟩
  (fun x=>by have e k:=(wn (np k)).2.1 x;simp only[w,wN,e,sub_self,tsum_zero,add_zero]) (fun k=>
   ⟨(wm (np k)).1,(wm (np k)).2.1⟩) (fun k t l x=>(wt t l x).2 k) fun hkm t l=>(kd hkm t l).2
 let u t x:=uLin t x+w t x;have up:s4_p T u:=⟨hc0.continuousOn.add wp.1,fun t l x m=>by
   simp[u,(hh0 t).1 x m,wp.2 t l x m]⟩
 have ub:∀t∈J,∀x,|u t x| <=3*M:=fun t l x=>(s4_V ..).trans (by
  linarith[(hpt (hh0 t) x).trans ((uM t (s1 (sJ l))).trans lM),s4_aQ (wt t l x).1.abs fun k=>(hpt
   ((wn (np k)).2.2.1 t (sJ l)).1 x).trans ((wn (np k)).2.2.1 t (sJ l)).2])
 have dw:AV β T u:=⟨up.2,s4_A up.1,s4_A (g:=fun t x=>u t x^3) (up.1.pow 3),fun φ hφ=>by
  obtain⟨T₀,⟨_,tT⟩,_,p0,_,_,pw⟩:=s4_aX hβ0 hβ1 hφ;have sw:=fun k=>s4_bk hβ0 hβ1 (smN _ (np k)).1;
   refine s4_bB (vn:=fun k t x=>i (nk k) t x^3) hT.le tT (s4_A up.1) (s4_A (g:=fun t x=>u t x^3)
   (up.1.pow 3)) (fun k=>(sw k).2.1) (fun k=>(sw k).2.2.1) pw p0 (fun k=>(sw k).2.2.2 φ hφ) fun ε
   hε=> ?_;obtain⟨k,hk⟩:=s4_aH (3*(1+27*M^2)) hε;refine⟨k,fun t l=> ?_⟩;have fk:=fM _ (np k) t (s1
   (sJ l));have wk:=(wn (np k)).2.2.1 t (sJ l)
  have du:∀x,|u t x-i (nk k) t x| <=3*(1/2)^k:=fun x=>by
   dsimp only[u,i];rw[s4_al,s4_aD];exact(s4_V ..).trans (by
     linarith[(hpt (s4_G a2 fk.1 (hh0 t)).1 x).trans ((ekb k t (s1 (sJ l))).le.trans (div_le_self
      (by positivity) (by linarith[s4_s M]))),(wt t l x).2 k])
  have c1:=s4_d up l;have c2:=fk.1.2.1.add wk.1.2.1
  exact⟨s4_at (s4_f (c1.sub c2)) fun x=>(du x).trans (by
    nlinarith[s4_r (s4_s M) (show(0:ℝ)<=(1/2)^k by positivity)]),s4_at (s4_f ((c1.pow 3).sub (c2.pow
   3))) fun x=>((s4_ao (ub t l x) ((s4_V ..).trans (by
    linarith[(hpt fk.1 x).trans fk.2,(hpt wk.1 x).trans wk.2]))).trans (s4_h (du x) (by
    positivity))).trans (by nlinarith)⟩⟩
 exact⟨T,hT,hT1,i,w,smN,wp.1,hw0,wsc,zr,dw,fun ε hε=>by
   simpa only[i,add_sub_cancel_left] using cv ε hε,fun u' hu' hr' ⟨M',hM'⟩=>s4_bC (M:=max M' 0+3*M)
    hβ0 hβ1 hT hu' dw (by
     simpa only[u,sub_add_eq_sub_sub] using (show Bi β T fun t x=>u' t x-uLin t x-w t x by
    have ai:=hu'.2.1.sub (s4_A hc0.continuousOn);have bi:=s4_A wp.1;obtain⟨c1,z1,v1,vc1,vi1,vz1,
     w1⟩:=hr';obtain⟨c2,z2,v2,vc2,vi2,vz2,w2⟩:=zr
    have sc {r p q} (hp:s4_2 r J p) (hq:s4_2 r J q):s4_2 r J fun t x=>p t x-q t x:=⟨fun t l=>(Aw
     (hp.1 t l) (hq.1 t l)).1,fun t l ε hε=>by
     obtain⟨d1,p1,h1'⟩:=hp.2 t l _ (half_pos hε);obtain⟨d2,p2,h2'⟩:=hq.2 t l _ (half_pos hε)
     exact⟨min d1 d2,lt_min p1 p2,fun k hk kt=>by
      have c:=(Co (Aw (hp.1 k hk) (hp.1 t l)).1 (Aw (hq.1 t l) (hq.1 k hk)).1).2;rw[show(fun x=>p k
       x-p t x+(q t x-q k x))=fun x=>p k x-q k x-(p t x-q t x) from funext fun _=>by ring]at c
      have e:=s4_bl (hq.1 t l) (hq.1 k hk);dsimp only[s4_x]at e;linarith[h1' k hk (kt.trans_le
       (min_le_left ..)),h2' k hk (kt.trans_le (min_le_right ..))]⟩⟩
    refine⟨sc c1 c2,(z1.and z2).mono fun _ ⟨e,f⟩=>by
      simp[e,f],fun t x=>v1 t x-v2 t x,sc vc1 vc2,vi1.sub vi2,(vz1.and vz2).mono fun _ ⟨e,f⟩=>by
        simp[e,f],fun φ hφ=> ?_⟩;obtain⟨T₀,⟨_,tT⟩,_,p0,p1,_⟩:=s4_aX hβ0 hβ1 hφ;
      let a1 t x:=u' t x-uLin t x;have s1:=s4_af (a:=a1) tT ai vi1 p1 p0;have s2:=s4_af tT bi vi2 p1
     p0;have s3:=s4_af (a:=fun t x=>a1 t x-w t x) (b:=fun t x=>v1 t x-v2 t x) tT (ai.sub bi)
     (vi1.sub vi2) p1 p0
    refine s3.2.trans ?_;simp_rw[sub_mul];rw[A3 s1.1.1 s2.1.1,A3 s1.1.2 s2.1.2,<-s4_aD,<-s1.2,<-
     s2.2];exact sub_eq_zero.2 ((w1 φ hφ).trans (w2 φ hφ).symm))) up
   fun t l=>(hM' t l).mono fun x hx=>⟨(show u' t x=u' t x-uLin t x+uLin t x by ring)▸(s4_V ..).trans
    (by linarith[s4_U M' 0,(hpt (hh0 t) x).trans ((uM t (s1 (sJ l))).trans lM)]),(ub t l x).trans
    (by linarith[s4_9 M' 0])⟩⟩
end

noncomputable section

/-- Uniform `L^1` kernel and Holder bound for the 1D fractional wave sine propagator. -/
theorem fractionalSinePropagator_uniform_L1_and_holder (β : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, ∃ K : (Fin 1 → ℝ) → ℝ,
      IsPeriodic 1 K ∧
      MeasureTheory.IntegrableOn K (UnitCube 1) ∧
      (∫ x in UnitCube 1, |K x|) ≤ C * |t| ∧
      (∀ n : Fin 1 → ℤ, fourierCoeff K n =
        ((if n = 0 then t else Real.sin (fractionalFreq β n * t) / fractionalFreq β n : ℝ) : ℂ)) ∧
      ∀ F : (Fin 1 → ℝ) → ℝ, IsPeriodic 1 F → Continuous F →
        Summable (fun n : Fin 1 → ℤ => ‖fourierCoeff F n‖) →
        (∀ x : Fin 1 → ℝ, fractionalSinePropagator β t F x =
          ∫ y in UnitCube 1, K y * F (fun _ => x 0 - y 0)) ∧
        (∀ x : Fin 1 → ℝ, |fractionalSinePropagator β t F x| ≤
          C * |t| * sSup (Set.range fun y : Fin 1 → ℝ => |F y|)) ∧
        ∀ η : ℝ, 0 < η → η ≤ 1 → IsHolderPeriodic 1 η F →
          IsHolderPeriodic 1 η (fractionalSinePropagator β t F) ∧
            holderNorm 1 η (fractionalSinePropagator β t F) ≤ C * |t| * holderNorm 1 η F :=
 s4_bo β hβ0 hβ1

/-- All-`β ∈ (0, 1)` local well-posedness and distributional uniqueness for the 1D cubic
defocusing fractional nonlinear wave equation in the periodic Holder class `C^{0, η}(𝕋)`. -/
theorem fractionalWave1D_all_beta_local_holder
    (β s η : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1) (hs0 : 0 < s) (hsη : s < η) (hη1 : η ≤ 1)
    (fSeq : ℕ → ℝ → (Fin 1 → ℝ) → ℝ) (uLin : ℝ → (Fin 1 → ℝ) → ℝ)
    (hf : ∀ N : ℕ, 1 ≤ N →
      ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (fSeq N)) ∧
      (∀ t : ℝ, IsPeriodic 1 (fSeq N t)) ∧
      (∃ R : ℕ, ∀ t : ℝ, ∀ n : Fin 1 → ℤ, (R : ℤ) < |n 0| → fourierCoeff (fSeq N t) n = 0) ∧
      ∀ t : ℝ, ∀ x : Fin 1 → ℝ,
        deriv (fun s => deriv (fun r => fSeq N r x) s) t +
          fractionalLaplacian1D β (fSeq N t) x = 0)
    (hlin_cont : Continuous (Function.uncurry uLin))
    (hlin_hol : ∀ t : ℝ, IsHolderPeriodic 1 η (uLin t))
    (hconv : ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ t ∈ Set.Icc (-1) 1, holderNorm 1 η (fun x => fSeq N t x - uLin t x) < ε) :
    ∃ T : ℝ, 0 < T ∧ T ≤ 1 ∧
      ∃ (uSeq : ℕ → ℝ → (Fin 1 → ℝ) → ℝ) (w : ℝ → (Fin 1 → ℝ) → ℝ),
        (∀ N : ℕ, 1 ≤ N →
          IsSmoothFractionalWaveOn β T (uSeq N) ∧
          (∀ x : Fin 1 → ℝ,
            uSeq N 0 x = fSeq N 0 x ∧
              deriv (fun t => uSeq N t x) 0 = deriv (fun t => fSeq N t x) 0) ∧
          ∀ v : ℝ → (Fin 1 → ℝ) → ℝ, IsSmoothFractionalWaveOn β T v →
            (∀ x : Fin 1 → ℝ,
              v 0 x = fSeq N 0 x ∧
                deriv (fun t => v t x) 0 = deriv (fun t => fSeq N t x) 0) →
            ∀ t ∈ Set.Icc (-T) T, ∀ x : Fin 1 → ℝ, v t x = uSeq N t x) ∧
        ContinuousOn (Function.uncurry w) (Set.Icc (-T) T ×ˢ Set.univ) ∧
        (∀ t ∈ Set.Icc (-T) T, IsHolderPeriodic 1 η (w t) ∧ InPeriodicSobolev 1 (s + β) (w t)) ∧
        IsContinuousInSobolevOn 1 (s + β) (Set.Icc (-T) T) w ∧
        IsZeroDataFractionalRemainderOn β T w ∧
        IsDistributionalFractionalWaveOn β T (fun t x => uLin t x + w t x) ∧
        (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ t ∈ Set.Icc (-T) T,
          holderNorm 1 η (fun x => (uSeq N t x - fSeq N t x) - w t x) < ε ∧
            sobolevNorm 1 (s + β) (fun x => (uSeq N t x - fSeq N t x) - w t x) < ε) ∧
        ∀ u' : ℝ → (Fin 1 → ℝ) → ℝ,
          IsDistributionalFractionalWaveOn β T u' →
          IsZeroDataFractionalRemainderOn β T (fun t x => u' t x - uLin t x) →
          (∃ M' : ℝ, ∀ t ∈ Set.Icc (-T) T,
            ∀ᵐ x ∂MeasureTheory.volume.restrict (UnitCube 1), |u' t x - uLin t x| ≤ M') →
          ∀ t ∈ Set.Icc (-T) T,
            ∀ᵐ x ∂MeasureTheory.volume.restrict (UnitCube 1), u' t x = uLin t x + w t x :=
 s4_bJ β s η hβ0 hβ1 hs0 hsη hη1 fSeq uLin hf hlin_cont hlin_hol hconv

end

section
open MeasureTheory Filter Finset Real Function
open scoped Real
open Arxiv260405938 renaming s1_expMode->s5E,fractionalFreq->s5Q,euclideanModes->s5M,
 s1_sobolev_sub->s5S,s1_sobolev_add->s5A,s1_sobolev_mono->s5N,japaneseBracket->s5J,
 s1_japaneseBracket_neg->s5G,s1_fourierCoeff_hermitian_finset->s5F,
 s1_periodic_continuous_bounded->s5B,s1_holderNorm_controls->s5K,s1_holder_add->s5H,
 s1_holder_neg->s5L,s1_expMode_periodic->s5P,s1_unitCube_volume->s5V,s1_periodic_parseval->s5R,
 s1_fourierCoeff_partial_deriv->s5d,s1_expMode_neg->s5g,IsContinuousInSobolevOn->s5O,
 IsContinuousInSobolev->s5C,InPeriodicSobolev->s5I,IsHolderPeriodic->s5D,IsPeriodic->s5U,
 truncatedInitialDisp->s5X,truncatedFractionalFreeWave->s5W,truncatedRandomizedFreeWave->s5Y,
 truncatedLinearWave->s5T,criticalMoment->s5Z,sobolevNorm->s5n,holderNorm->s5h,fourierCoeff->s5c,
 UnitCube->s5u,heavyTail_freeWave_holder_sobolev_convergence->s5v,
 general_Hs_randomization_freeWave_convergence->s5k,criticalMoment_pareto_divergence->s5m,
 exists_hermitianIIDRandomData->s5x,cubicWave3D_global_smooth_cauchy->s5y,
 cubicWave3D_daPrato_debussche_global->s5z,fractionalWave1D_subcritical_global->s5f,
 fractionalWave1D_all_beta_local_holder->s5l,fractionalLaplacian1D->s5p,
 IsCenteredFiniteVariance->s5q,IsCenteredFiniteMoment->s5r,IsSmoothCubicWaveSolution->s5s,
 studentT3Law_properties->s5t,studentT3Law->s5w,paretoLaw_properties->s5a,paretoLaw->s5b,
 holder_embeds_sobolev->s5e
open Complex renaming continuous_ofReal->s51,continuous_exp->s52,continuous_re->s53,ofRealCLM->s54,
 reCLM->s55,conj_ofReal->s56,hasDerivAt_exp->s57,ofReal_re->s58,ofReal_im->s59,I->s50
private abbrev s5_z := starRingEnd ℂ
private lemma s5_t {d : ℕ} {f : ℝ → (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) (uncurry f)) (t : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (f t) :=
 hf.comp (contDiff_const.prodMk contDiff_id)
private noncomputable def s5_u {d : ℕ} (β : ℝ) (n : Fin d → ℤ) (t : ℝ) : ℝ :=
 if n=0 then t else sin (s5Q β n*t)/s5Q β n
private noncomputable def s5_w {d : ℕ} (β t : ℝ) (a b : (Fin d → ℤ) → ℂ) (n : Fin d → ℤ) : ℂ :=
 (cos (s5Q β n*t):ℂ)*a n+(s5_u β n t:ℂ)*b n
private lemma s5_m {d : ℕ} (β : ℝ) (n : Fin d → ℤ) :
    s5Q β (-n) = s5Q β n := by
 unfold fractionalFreq;by_cases h:n=0 <;> simp[h,neg_eq_zero]
private lemma s5_n {d : ℕ} (β : ℝ) (n : Fin d → ℤ) (t : ℝ) :
    s5_u β (-n) t = s5_u β n t := by
 unfold s5_u;simp[neg_eq_zero,s5_m]
private lemma s5_s {d : ℕ} (β t : ℝ) {a b : (Fin d → ℤ) → ℂ} {n : Fin d → ℤ}
    (ha : a (-n) = s5_z (a n)) (hb : b (-n) = s5_z (b n)) :
    s5_w β t a b (-n) = s5_z (s5_w β t a b n) := by
 unfold s5_w;rw[s5_m,s5_n,ha,hb]
 simp only[map_add,map_mul,s56]
private lemma s5_e {d : ℕ} {v : (Fin d → ℝ) → ℝ}
    (hp : s5U d v) (hc : ContDiff ℝ (⊤ : ℕ∞) v) : s5I d 1 v := by
 have:=(s5V d).2
 have hm2:∀ {w:(Fin d→ℝ)→ℝ},s5U d w→Continuous w →
     MemLp w 2 (volume.restrict (s5u d)):=fun hw hwc =>
   let⟨M,_,hM⟩:=s5B hw hwc
   MemLp.of_bound hwc.aestronglyMeasurable M (.of_forall hM)
 have hm:=hm2 hp hc.continuous
 refine⟨hp,hm,((s5R hm).summable.add
   (summable_sum (s:=(Finset.univ:Finset (Fin d)))
     (f:=fun j n=>(2*π*(n j:ℝ))^2*‖s5c v n‖^2)
     fun j _=>?_)).congr fun n=>?_⟩
 · let dv:(Fin d→ℝ)→ℝ:=fun x=>deriv (fun r=>v (update x j r)) (x j)
   have hdvc:Continuous dv:=by
     have:dv=fun x=>fderiv ℝ v x (Pi.single j 1):=funext fun x=>by
       have h1:HasDerivAt (update x j) (Pi.single j 1) (x j):=by
         rw[show update x j=fun r:ℝ=>x+(r-x j)•Pi.single j (1:ℝ) by
           ext r i;by_cases hij:i=j <;> simp[hij]]
         simpa using (((hasDerivAt_id (x j)).sub_const (x j)).smul_const
           (Pi.single j (1:ℝ))).const_add x
       have h2:HasFDerivAt v (fderiv ℝ v x) (update x j (x j)):=by
         rw[update_eq_self];exact(hc.differentiable (by simp) x).hasFDerivAt
       exact(h2.comp_hasDerivAt (x j) h1).deriv
     rw[this];exact(hc.continuous_fderiv (by simp)).clm_apply continuous_const
   have hdvp:s5U d dv:=fun x m=>by
     dsimp only[dv]
     have:(fun r=>v (update (fun i=>x i+(m i:ℝ)) j r)) =
         fun r=>v (update x j (r-(m j:ℝ))):=funext fun r =>
       (congr_arg v (funext fun i=>by by_cases hij:i=j <;> simp[hij])).trans (hp _ m)
     rw[this,deriv_comp_sub_const (fun r=>v (update x j r)) (m j:ℝ),add_sub_cancel_right]
   refine(s5R (hm2 hdvp hdvc)).summable.congr fun n=>?_
   rw[s5d hp (hc.of_le (by simp)) j n]
   simp[mul_pow]
 · rw[show s5J n^(2*(1:ℝ))=s5J n^2 by norm_num,
     s5J,sq_sqrt (by positivity),add_mul,one_mul,mul_assoc,sum_mul,mul_sum,
     add_comm]
   congr 1;exact sum_congr rfl fun j _=>by ring
private lemma s5_k {d : ℕ} (F : Finset (Fin d → ℤ)) (hF : ∀ n ∈ F, -n ∈ F)
    (c : (Fin d → ℤ) → ℂ) (hc : ∀ n ∈ F, c (-n) = s5_z (c n)) (r : ℝ) :
    s5I d r (fun x => ∑ m ∈ F, (c m * s5E m x).re) := by
 have:=(s5V d).2
 have hp:s5U d (fun x=>∑ m∈F,(c m*s5E m x).re):=fun x k =>
   sum_congr rfl fun m _=>by rw[s5P]
 have hct:Continuous (fun x=>∑ m∈F,(c m*s5E m x).re) :=
   continuous_finsetSum _ fun m _=>s53.comp (continuous_const.mul
     (s52.comp (continuous_const.mul (continuous_finsetSum _ fun j _ =>
       continuous_const.mul (s51.comp (continuous_apply j))))))
 obtain⟨M,_,hM⟩:=s5B hp hct
 refine⟨hp,MemLp.of_bound hct.aestronglyMeasurable M (.of_forall hM),
   summable_of_ne_finset_zero (s:=F) fun n hn=>?_⟩
 rw[s5F F hF c hc n,if_neg hn];simp
private lemma s5_a {d : ℕ} {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    {g : (Fin d → ℝ) → ℝ} (hgp : s5U d g) (hgc : ContDiff ℝ (⊤ : ℕ∞) g) :
    s5D d η g := by
 have hc1:ContDiff ℝ 1 g:=hgc.of_le (by simp)
 obtain⟨M₀,_,hM₀⟩:=s5B hgp hc1.continuous
 obtain⟨y₀,_,hy₀⟩:=(isCompact_univ_pi fun _:Fin d=>isCompact_Icc (a:=(0:ℝ))
   (b:=1)).exists_isMaxOn ⟨0,fun _ _=>⟨le_rfl,zero_le_one⟩⟩
   (hc1.continuous_fderiv one_ne_zero).norm.continuousOn
 have hfb:∀ y,‖fderiv ℝ g y‖≤‖fderiv ℝ g y₀‖:=fun y=>by
   let sh:Fin d→ℝ:=fun j=>((-Int.floor (y j):ℤ):ℝ)
   have h2:fderiv ℝ (fun z=>g (z+sh)) y=fderiv ℝ g y:=by
     rw[show(fun z=>g (z+sh))=g from funext fun z=>hgp z _]
   rw[fderiv_comp_add_right] at h2
   rw[← h2,show y+sh=fun j=>Int.fract (y j) from funext fun j=>by
     simp only[Pi.add_apply,sh,Int.fract];push_cast;ring]
   exact hy₀ fun _ _=>⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩
 refine⟨hgp,hc1.continuous,2*M₀+‖fderiv ℝ g y₀‖,by positivity,fun y z=>?_⟩
 set r:=sqrt (∑ j:Fin d,(y j-z j)^2);have hr:0≤r:=sqrt_nonneg _
 have hlip:|g y-g z|≤‖fderiv ℝ g y₀‖*r:=by
   have hmv:=Convex.norm_image_sub_le_of_norm_fderiv_le
     (fun q _=>hc1.differentiable one_ne_zero q) (fun q _=>hfb q) convex_univ
     (Set.mem_univ z) (Set.mem_univ y)
   rw[Real.norm_eq_abs] at hmv
   exact hmv.trans (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg hr).mpr fun j=>by
     rw[Real.norm_eq_abs,←sqrt_sq_eq_abs]
     exact sqrt_le_sqrt (single_le_sum (fun i _=>sq_nonneg (y i-z i)) (mem_univ j)))
     (norm_nonneg _))
 by_cases hr1:r≤1
 · rcases eq_or_lt_of_le hr with hr0 | hrp
   · simpa[← hr0,zero_rpow hη0.ne'] using hlip
   · have:r≤r^η:=by simpa using rpow_le_rpow_of_exponent_ge hrp hr1 hη1
     nlinarith[mul_le_mul_of_nonneg_left this (norm_nonneg (fderiv ℝ g y₀)),rpow_nonneg hr η]
 · nlinarith[abs_sub (g y) (g z),hM₀ y,hM₀ z,norm_nonneg (fderiv ℝ g y₀),
     one_le_rpow (le_of_not_ge hr1) hη0.le]
private lemma s5_o {θ : Measure ℝ} (h : s5q θ) :
    s5r 2 θ :=
 ⟨h.1,h.2.1,h.2.2.1,by
   simpa[show(fun x:ℝ=>|x|^(2:ℝ))=fun x=>x^2 from
     funext fun x=>by norm_cast;exact sq_abs x] using h.2.2.2⟩
private lemma s5_p {p : ℝ} (hp : 2 ≤ p) {θ : Measure ℝ}
    (h : s5r p θ) : s5q θ := by
 have:=h.1;refine⟨h.1,h.2.1,h.2.2.1,((integrable_const (1:ℝ)).add h.2.2.2).mono'
   (continuous_id.pow 2).aestronglyMeasurable (.of_forall fun x=>?_)⟩
 change ‖x^2‖≤1+|x|^p;rw[Real.norm_of_nonneg (sq_nonneg x),←sq_abs x]
 by_cases hx:|x|≤1
 · nlinarith[abs_nonneg x,rpow_nonneg (abs_nonneg x) p]
 · have:|x|^2≤|x|^p:=by
     rw[show |x|^2 = |x|^(2:ℝ) by norm_cast]
     exact rpow_le_rpow_of_exponent_le (le_of_not_ge hx) hp
   linarith
private lemma s5_i (d N : ℕ) : ∀ n ∈ s5M d N, -n ∈ s5M d N := by
 intro n hn;obtain⟨h1,h2⟩:=mem_filter.mp hn
 refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j=>?_,by simpa using h2⟩
 obtain⟨ha,hb⟩:=mem_Icc.mp (Fintype.mem_piFinset.mp h1 j)
 exact mem_Icc.mpr ⟨by simp only[Pi.neg_apply];omega,by simp only[Pi.neg_apply];omega⟩
private lemma s5_g (g h : (Fin 3 → ℤ) → ℂ) (α : ℝ) (N : ℕ) (t : ℝ) (x : Fin 3 → ℝ) :
    s5T g h α N t x = s5W g h α 1 N t x :=
 sum_congr rfl fun n _=>by by_cases hn:n=0 <;> simp[s5Q,hn]
private lemma s5_q {d : ℕ} {α s p : ℝ} (hαs : 0 < α - s) (hαd : α - s < d)
    (hp : s5Z d α s < p) : 1 ≤ p ∧ s < α - (d : ℝ) / p := by
 have hp1:1≤p:=le_of_lt (lt_trans (by rw[s5Z,one_lt_div hαs];linarith) hp)
 have h1:(d:ℝ)<p*(α - s):=(div_lt_iff₀ hαs).mp hp
 have hp0:0<p:=by linarith
 have h2:(d:ℝ)/p<α - s:=(div_lt_iff₀ hp0).mpr (by linarith)
 exact⟨hp1,by linarith⟩
private lemma s5_l {d : ℕ} {σ s₁ s₂ : ℝ} {I : Set ℝ} {f g : ℝ → (Fin d → ℝ) → ℝ}
    (h1 : σ ≤ s₁) (h2 : σ ≤ s₂) (hf : s5O d s₁ I f)
    (hg : s5O d s₂ I g) :
    s5O d σ I (fun t x => f t x + g t x) := by
 refine⟨fun t ht=>(s5A (s5N h1 (hf.1 t ht)).1
   (s5N h2 (hg.1 t ht)).1).1,fun t ht ε hε=>?_⟩
 obtain⟨δ₁,hδ₁,hf'⟩:=hf.2 t ht (ε/2) (half_pos hε)
 obtain⟨δ₂,hδ₂,hg'⟩:=hg.2 t ht (ε/2) (half_pos hε)
 refine⟨min δ₁ δ₂,lt_min hδ₁ hδ₂,fun t' ht' hlt=>?_⟩
 have hd1:=s5N h1 (s5S (hf.1 t' ht') (hf.1 t ht)).1
 have hd2:=s5N h2 (s5S (hg.1 t' ht') (hg.1 t ht)).1
 rw[show(fun x=>(f t' x+g t' x)-(f t x+g t x)) =
   fun x=>(f t' x-f t x)+(g t' x-g t x) by ext x;ring]
 exact(s5A hd1.1 hd2.1).2.trans_lt
   (by linarith[hd1.2.trans_lt (hf' t' ht' (lt_of_lt_of_le hlt (min_le_left _ _))),
     hd2.2.trans_lt (hg' t' ht' (lt_of_lt_of_le hlt (min_le_right _ _)))])
private lemma s5_j {s : ℝ} {f : ℝ → (Fin 3 → ℝ) → ℝ}
    (hf : s5O 3 s Set.univ f) : s5C s f :=
 ⟨fun t=>hf.1 t trivial,fun t ε hε=>let⟨δ,hδ,h⟩:=hf.2 t trivial ε hε
   ⟨δ,hδ,fun t' ht'=>h t' trivial ht'⟩⟩
private lemma s5_h {s : ℝ} {f : ℝ → (Fin 3 → ℝ) → ℝ}
    (hf : s5C s f) : s5O 3 s Set.univ f :=
 ⟨fun t _=>hf.1 t,fun t _ ε hε=>let⟨δ,hδ,h⟩:=hf.2 t ε hε
   ⟨δ,hδ,fun t' _ ht'=>h t' ht'⟩⟩
private lemma s5_r {d : ℕ} (β : ℝ) (n : Fin d → ℤ) (a b : ℂ) (x : Fin d → ℝ) :
    let ω := s5Q β n
   let φ:ℝ→ℝ:=fun t=>(s5_w β t (fun _=>a) (fun _=>b) n*s5E n x).re
   (∀ t,HasDerivAt φ ((((-(ω*sin (ω*t)):ℝ):ℂ)*a +
     (cos (ω*t):ℂ)*b)*s5E n x).re t) ∧
   (∀ t,HasDerivAt (deriv φ) (-(ω^2)*φ t) t):=by
 intro ω φ
 have hω:n≠0→ω≠0:=fun hn=>by
   dsimp only[ω,s5Q];rw[if_neg hn]
   obtain⟨j,hj⟩:=ne_iff.mp hn
   exact(rpow_pos_of_pos (mul_pos (mul_pos zero_lt_two pi_pos)
     (sqrt_pos.mpr (sum_pos' (fun i _=>sq_nonneg (n i:ℝ))
       ⟨j,mem_univ j,sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hj)⟩))) β).ne'
 have hc1:∀ t,HasDerivAt (fun s=>cos (ω*s)) (-(ω*sin (ω*t))) t:=fun t=>by
   have h:=(hasDerivAt_cos (ω*t)).comp t ((hasDerivAt_id t).const_mul ω)
   rwa[show -sin (ω*t)*(ω*1) = -(ω*sin (ω*t)) by ring] at h
 have hs1:∀ t,HasDerivAt (s5_u β n) (cos (ω*t)) t:=fun t=>by
   unfold s5_u;by_cases hn:n=0
   · subst hn;simpa[ω,s5Q] using hasDerivAt_id' t
   · simp only[if_neg hn];simpa[ω,mul_div_cancel_right₀ _ (hω hn)] using
       ((hasDerivAt_sin (ω*t)).comp t ((hasDerivAt_id t).const_mul ω)).div_const ω
 have hd1:∀ t,HasDerivAt φ _ t:=fun t=>s55.hasFDerivAt.comp_hasDerivAt t
   ((((hc1 t).ofReal_comp.mul_const a).add ((hs1 t).ofReal_comp.mul_const b)).mul_const _)
 refine⟨hd1,fun t=>?_⟩
 have hds:HasDerivAt (fun s=>-(ω*sin (ω*s))) (-(ω^2*cos (ω*t))) t:=by
   have h:=(((hasDerivAt_sin (ω*t)).comp t
     ((hasDerivAt_id t).const_mul ω)).const_mul ω).neg
   rwa[show -(ω*(cos (ω*t)*(ω*1))) = -(ω^2*cos (ω*t)) by ring] at h
 rw[show deriv φ = _ from funext fun s=>(hd1 s).deriv]
 have h2:=s55.hasFDerivAt.comp_hasDerivAt t
   (((hds.ofReal_comp.mul_const a).add ((hc1 t).ofReal_comp.mul_const b)).mul_const
     (s5E n x))
 suffices hv:(((-(ω^2*cos (ω*t)):ℝ):ℂ)*a +
     ((-(ω*sin (ω*t)):ℝ):ℂ)*b)*s5E n x =
     ((-(ω^2):ℝ):ℂ)*(s5_w β t (fun _=>a) (fun _=>b) n*s5E n x) by
   rwa[show s55 ((((-(ω^2*cos (ω*t)):ℝ):ℂ)*a +
       ((-(ω*sin (ω*t)):ℝ):ℂ)*b)*s5E n x) = -(ω^2)*φ t from by
     change Complex.re _=_;rw[hv,Complex.mul_re,s58,s59,
       zero_mul,sub_zero]] at h2
 dsimp only[s5_w,s5_u];by_cases hn:n=0
 · subst hn;simp[ω,s5Q]
 · rw[if_neg hn,←show -(ω^2)*(sin (ω*t)/ω) = -(ω*sin (ω*t)) by
     field_simp[hω hn]];push_cast;ring
private lemma s5_b {d : ℕ} (β : ℝ) (F : Finset (Fin d → ℤ))
    (a b : (Fin d → ℤ) → ℂ) :
    let f : ℝ → (Fin d → ℝ) → ℝ := fun t x => ∑ n ∈ F, (s5_w β t a b n * s5E n x).re
   ContDiff ℝ (⊤:ℕ∞) (uncurry f)∧(∀ t,s5U d (f t)) ∧
     (∀ x,f 0 x=(∑ n∈F,(a n*s5E n x).re) ∧
       deriv (fun t=>f t x) 0=(∑ n∈F,(b n*s5E n x).re)) ∧
     ∀ t x,deriv (fun s=>deriv (fun r=>f r x) s) t =
       ∑ n∈F,-(s5Q β n^2)*(s5_w β t a b n*s5E n x).re:=by
 intro f
 refine⟨ContDiff.sum fun n _=>?_,
   fun t x m=>sum_congr rfl fun n _=>by rw[s5P],fun x=>?_,fun t x=>?_⟩
 · have hsin:ContDiff ℝ (⊤:ℕ∞) (fun p:ℝ × (Fin d→ℝ)=>(s5_u β n p.1:ℂ)):=by
     unfold s5_u;by_cases hn:n=0
     · simp only[if_pos hn];exact s54.contDiff.comp contDiff_fst
     · simp only[if_neg hn];exact s54.contDiff.comp
         ((contDiff_sin.comp (contDiff_const.mul contDiff_fst)).div_const _)
   exact s55.contDiff.comp (((((s54.contDiff.comp
     (contDiff_cos.comp (contDiff_const.mul contDiff_fst))).mul contDiff_const).add
     (hsin.mul contDiff_const))).mul (Complex.contDiff_exp.comp (contDiff_const.mul
       (ContDiff.sum fun j _=>contDiff_const.mul (s54.contDiff.comp
         ((contDiff_apply ℝ ℝ j).comp contDiff_snd))))))
 · refine⟨sum_congr rfl fun n _=>by simp[s5_w,s5_u],?_⟩
   exact(HasDerivAt.fun_sum fun n (_:n∈F) =>
     (s5_r β n (a n) (b n) x).1 0).deriv.trans (sum_congr rfl fun n _=>by simp)
 · have h1:(fun s=>deriv (fun r=>f r x) s)=fun s=>∑ n∈F,
       deriv (fun r=>(s5_w β r (fun _=>a n) (fun _=>b n) n*s5E n x).re) s :=
     funext fun s=>(HasDerivAt.fun_sum fun n (_:n∈F) =>
       (s5_r β n (a n) (b n) x).1 s).deriv.trans (sum_congr rfl fun n _ =>
         ((s5_r β n (a n) (b n) x).1 s).deriv.symm)
   rw[h1];exact(HasDerivAt.fun_sum fun n (_:n∈F) =>
     (s5_r β n (a n) (b n) x).2 t).deriv
private lemma s5_c (F : Finset (Fin 3 → ℤ)) (a b : (Fin 3 → ℤ) → ℂ) :
    let f : ℝ → (Fin 3 → ℝ) → ℝ := fun t x => ∑ n ∈ F, (s5_w 1 t a b n * s5E n x).re
   ContDiff ℝ (⊤:ℕ∞) (uncurry f)∧(∀ t,s5U 3 (f t)) ∧
     (∀ x,f 0 x=(∑ n∈F,(a n*s5E n x).re) ∧
       deriv (fun t=>f t x) 0=(∑ n∈F,(b n*s5E n x).re)) ∧
     ∀ t x,waveBox f t x=0:=by
 obtain⟨hc,hp,hi,hdt2⟩:=s5_b 1 F a b
 refine⟨hc,hp,hi,fun t x=>?_⟩
 unfold waveBox;rw[hdt2 t x]
 have hdx:∀ (n:Fin 3→ℤ) (j:Fin 3) (c:ℂ) (s:ℝ),
     HasDerivAt (fun r=>(c*s5E n (update x j r)).re)
       ((2*(π:ℂ)*s50*(n j:ℂ)*c*s5E n (update x j s)).re) s :=
   fun n j c s=>by
   set κ:ℂ:=2*(π:ℂ)*s50*(n j:ℂ)
   set rs:ℂ:=2*(π:ℂ)*s50*∑ i∈Finset.univ.erase j,(n i:ℂ)*(x i:ℂ)
   have hfn:(fun r=>s5E n (update x j r))=fun r:ℝ=>Complex.exp (κ*r+rs):=by
     ext r;unfold s1_expMode;congr 1
     rw[← add_sum_erase _ _ (mem_univ j),mul_add];congr 1
     · simp[κ,mul_assoc]
     · exact congr_arg _ (sum_congr rfl fun i hi=>by simp[ne_of_mem_erase hi])
   have he:HasDerivAt (fun r=>s5E n (update x j r))
       (κ*s5E n (update x j s)) s:=by
     have h1:HasDerivAt (fun r:ℝ=>κ*r+rs) κ s:=by
       simpa using ((s54.hasDerivAt (x:=s)).const_mul κ).add_const rs
     have h2:=(s57 (κ*s+rs)).comp s h1
     rw[hfn];rwa[← congr_fun hfn s,mul_comm _ κ] at h2
   have he':HasDerivAt (fun r=>c*s5E n (update x j r))
       (κ*c*s5E n (update x j s)) s:=by
     have h:=he.const_mul c;rwa[mul_left_comm c κ,←mul_assoc] at h
   exact s55.hasFDerivAt.comp_hasDerivAt s he'
 have hdx2:∀ j:Fin 3,deriv (fun s=>deriv (fun r=>(∑ n∈F,
       (s5_w 1 t a b n*s5E n (update x j r)).re)) s) (x j) =
     ∑ n∈F,-((2*π*(n j:ℝ))^2)*(s5_w 1 t a b n*s5E n x).re:=fun j=>by
   have h1:(fun s=>deriv (fun r=>∑ n∈F,
         (s5_w 1 t a b n*s5E n (update x j r)).re) s)=fun s=>∑ n∈F,
       ((2*(π:ℂ)*s50*(n j:ℂ)*s5_w 1 t a b n *
         s5E n (update x j s)).re) :=
     funext fun s=>(HasDerivAt.fun_sum fun n (_:n∈F)=>hdx n j _ s).deriv
   rw[h1,(HasDerivAt.fun_sum fun n (_:n∈F)=>hdx n j _ (x j)).deriv]
   refine sum_congr rfl fun n _=>?_
   rw[update_eq_self,show 2*(π:ℂ)*s50*(n j:ℂ) *
       (2*(π:ℂ)*s50*(n j:ℂ)*s5_w 1 t a b n)*s5E n x =
     ((-((2*π*(n j:ℝ))^2):ℝ):ℂ)*(s5_w 1 t a b n*s5E n x) by
       push_cast;linear_combination
         4*(π:ℂ)^2*(n j:ℂ)^2*s5_w 1 t a b n*s5E n x*Complex.I_sq]
   rw[Complex.mul_re,s58,s59,zero_mul,sub_zero]
 simp_rw[hdx2];rw[sum_comm,←sum_sub_distrib]
 refine sum_eq_zero fun n _=>?_
 have hω:s5Q 1 n^2=∑ j:Fin 3,(2*π*(n j:ℝ))^2:=by
   by_cases hn:n=0 <;> simp[s5Q,hn,mul_pow,
     sq_sqrt (sum_nonneg fun _ _=>sq_nonneg _),mul_sum]
 simp only[neg_mul,sum_neg_distrib,←sum_mul,hω];ring
private lemma s5_d (β : ℝ) (F : Finset (Fin 1 → ℤ)) (hF : ∀ n ∈ F, -n ∈ F)
    (a b : (Fin 1 → ℤ) → ℂ)
    (hsy : ∀ n ∈ F, a (-n) = s5_z (a n) ∧ b (-n) = s5_z (b n)) :
    let f : ℝ → (Fin 1 → ℝ) → ℝ := fun t x => ∑ n ∈ F, (s5_w β t a b n * s5E n x).re
   ContDiff ℝ (⊤:ℕ∞) (uncurry f)∧(∀ t,s5U 1 (f t)) ∧
     (∃ R:ℕ,∀ t (n:Fin 1→ℤ),(R:ℤ) < |n 0|→s5c (f t) n=0) ∧
     (∀ x,f 0 x=(∑ n∈F,(a n*s5E n x).re) ∧
       deriv (fun t=>f t x) 0=(∑ n∈F,(b n*s5E n x).re)) ∧
     ∀ t x,deriv (fun s=>deriv (fun r=>f r x) s) t+s5p β (f t) x=0:=by
 obtain⟨hc,hp,hi,hdt2⟩:=s5_b β F a b
 have hfc:∀ t n,s5c (fun x=>∑ m∈F,(s5_w β t a b m*s5E m x).re) n =
     if n∈F then s5_w β t a b n else 0:=fun t =>
   s5F F hF _ fun n hn=>s5_s β t (hsy n hn).1 (hsy n hn).2
 refine⟨hc,hp,⟨F.sup fun m=>(m 0).natAbs,fun t n hn=>by
   rw[hfc t n,if_neg];intro hm
   have:|n 0|≤((F.sup fun m:Fin 1→ℤ=>(m 0).natAbs:ℕ):ℤ):=by
     rw[← Int.natCast_natAbs];exact_mod_cast le_sup (f:=fun m:Fin 1→ℤ=>(m 0).natAbs) hm
   omega⟩,hi,fun t x=>?_⟩
 rw[hdt2 t x];unfold fractionalLaplacian1D
 rw[tsum_eq_sum (s:=F) fun n hn=>by rw[hfc t n,if_neg hn];simp,←sum_add_distrib]
 refine sum_eq_zero fun n hn=>?_
 have hω2:s5Q (2*β) n=s5Q β n^2:=by
   unfold fractionalFreq;by_cases h0:n=0
   · simp[h0]
   · simp only[if_neg h0]
     have hn0:n 0≠0:=fun e=>h0 (funext fun j=>Fin.fin_one_eq_zero j ▸ e)
     have hpos:0<2*π*sqrt (∑ j:Fin 1,(n j:ℝ)^2) :=
       mul_pos (mul_pos zero_lt_two pi_pos)
       (sqrt_pos.mpr (by
         rw[Fin.sum_univ_one];exact sq_pos_of_ne_zero (Int.cast_ne_zero.mpr hn0)))
     rw[← rpow_natCast,←rpow_mul hpos.le,mul_comm β];norm_cast
 have he:Complex.exp (2*(π:ℂ)*s50*(n 0:ℂ)*(x 0:ℂ))=s5E n x:=by
   unfold s1_expMode;simp[mul_assoc]
 rw[hfc t n,if_pos hn,hω2,he,mul_assoc,Complex.re_ofReal_mul];ring
private lemma s5_f {d : ℕ} {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1)
    {fS : ℕ → ℝ → (Fin d → ℝ) → ℝ} {uL : ℝ → (Fin d → ℝ) → ℝ}
    (hf : ∀ N, ContDiff ℝ (⊤ : ℕ∞) (uncurry (fS N)) ∧ ∀ t, s5U d (fS N t))
    (hl : ∀ t, s5D d η (uL t))
    (hc : ∀ T, 0 < T → ∀ ε, 0 < ε → ∃ N₀, ∀ N, N₀ ≤ N → ∀ t ∈ Set.Icc (-T) T,
      s5h d η (fun x => fS N t x - uL t x) < ε) :
    ∀ T, 0 < T → ∀ ε, 0 < ε → ∃ N₀, ∀ N, N₀ ≤ N → ∀ t ∈ Set.Icc (-T) T, ∀ x,
      |fS N t x - uL t x| < ε := fun T hT ε hε =>
 let⟨N₀,hN₀⟩:=hc T hT ε hε
 ⟨N₀,fun N hN t ht x=>((s5K hη0 (s5H hη0
   (s5_a hη0 hη1 ((hf N).2 t) (s5_t (hf N).1 t))
   (s5L (hl t)).1).1).2.1 x).trans_lt (hN₀ N hN t ht)⟩

/-- Global probabilistic well-posedness of the 3D periodic cubic defocusing nonlinear wave equation
`(∂_t^2 - Δ) u + u^3 = 0` in the supercritical range `α ∈ (3/2, 2)`, `s ∈ (0, α - 3/2)` for every
centered single-coordinate law `θ` with finite absolute `p`-th moment at any exponent
`p ∈ (p_*(α, s, 3), 2]`, where `p_*(α, s, 3) = 3 / (α - s) < 2`, including infinite-variance
distributions with `p < 2` as well as all centered finite-variance distributions (`p = 2`). -/
theorem conjecture_1_5_infiniteVariance_3d_global
    (θ : MeasureTheory.Measure ℝ) (α s p : ℝ)
    (hα1 : 3 / 2 < α) (hα2 : α < 2) (hs0 : 0 < s) (hs : s < α - 3 / 2)
    (hp_crit : criticalMoment 3 α s < p) (hp2 : p ≤ 2)
    (hθ : IsCenteredFiniteMoment p θ)
    (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (g h : Ω → (Fin 3 → ℤ) → ℂ) (hdata : IsHermitianIIDRandomData μ θ g h) :
    ∃ E : Set Ω, MeasurableSet E ∧ μ Eᶜ = 0 ∧
      ∀ ω ∈ E,
        ∃ (uSeq : ℕ → ℝ → (Fin 3 → ℝ) → ℝ) (u uLin : ℝ → (Fin 3 → ℝ) → ℝ),
          (∀ N : ℕ, 1 ≤ N →
            IsSmoothCubicWaveSolution (uSeq N) ∧
            (∀ x : Fin 3 → ℝ, uSeq N 0 x = truncatedInitialDisp (g ω) α N x ∧
              deriv (fun t => uSeq N t x) 0 = truncatedInitialVel (h ω) α 1 N x) ∧
            ∀ v : ℝ → (Fin 3 → ℝ) → ℝ, IsSmoothCubicWaveSolution v →
              (∀ x : Fin 3 → ℝ, v 0 x = truncatedInitialDisp (g ω) α N x ∧
                deriv (fun t => v t x) 0 = truncatedInitialVel (h ω) α 1 N x) →
              v = uSeq N) ∧
          IsContinuousInSobolev s u ∧
          IsContinuousInSobolev s uLin ∧
          IsDistributionalCubicWaveSolution u ∧
          (∀ T : ℝ, 0 < T → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
            ∀ t ∈ Set.Icc (-T) T,
              sobolevNorm 3 s (fun x => uSeq N t x - u t x) < ε ∧
              sobolevNorm 3 s
                (fun x => truncatedLinearWave (g ω) (h ω) α N t x - uLin t x) < ε ∧
              sobolevNorm 3 1
                (fun x => (uSeq N t x - truncatedLinearWave (g ω) (h ω) α N t x) -
                  (u t x - uLin t x)) < ε) ∧
          IsZeroDataEnergyRemainder (fun t x => u t x - uLin t x) ∧
          ∀ u' : ℝ → (Fin 3 → ℝ) → ℝ,
            IsDistributionalCubicWaveSolution u' →
            IsZeroDataEnergyRemainder (fun t x => u' t x - uLin t x) →
            ∀ t : ℝ, ∀ᵐ x ∂MeasureTheory.volume.restrict (UnitCube 3), u' t x = u t x := by
 have _:=hα1;obtain⟨hp1,hsp⟩:=s5_q (by linarith) (by norm_num;linarith) hp_crit
 set η:=min 1 (α - 3/p)/2
 have hηm:0<min 1 (α - 3/p):=lt_min zero_lt_one (by linarith)
 have hη0:0<η:=half_pos hηm;have hη:η<min 1 (α - 3/p):=half_lt_self hηm
 obtain⟨E,hm,hn,hE⟩:=s5v
   3 (by norm_num) 1 α p s η (1/2) zero_lt_one (by norm_num;linarith) hp1 hp2 hs0
   (by simpa using hsp) hη0 (by simpa using hη) (by norm_num) θ hθ Ω μ g h hdata
 refine⟨E,hm,hn,fun ω hω=>?_⟩
 obtain⟨uL,hlc,hlh,hcs,hcv,_,_⟩:=hE ω hω
 let a:(Fin 3→ℤ)→ℂ:=fun n=>g ω n/((s5J n^α:ℝ):ℂ)
 let b:(Fin 3→ℤ)→ℂ:=fun n=>h ω n/((s5J n^(α - 1):ℝ):ℂ)
 have hsy:∀ n,a (-n)=s5_z (a n)∧b (-n)=s5_z (b n):=fun n=>by
   simp[a,b,s5G,(hdata.2.1 ω n).1,(hdata.2.1 ω n).2]
 have hcN:=fun N=>s5y (s5M 3 N)
   (s5_i 3 N) a b fun n _=>hsy n
 let uS:=fun N=>(hcN N).choose
 let fS:=fun N=>s5T (g ω) (h ω) α N
 have hfe:∀ N,fS N=fun t x =>
     ∑ n∈s5M 3 N,(s5_w 1 t a b n*s5E n x).re :=
   fun N=>funext fun t=>funext fun x=>s5_g (g ω) (h ω) α N t x
 have hfp:=fun N=>(hfe N).symm ▸ s5_c (s5M 3 N) a b
 obtain⟨w,hwr,hud,hwv,huq⟩:=s5z fS uS uL
   (fun N _=>⟨(hfp N).1,(hfp N).2.1,(hfp N).2.2.2⟩)
   (fun N _=>⟨(hcN N).choose_spec.1,fun x=>by
     rw[((hfp N).2.2.1 x).1,((hfp N).2.2.1 x).2];exact(hcN N).choose_spec.2.1 x⟩)
   hlc (fun t=>(hlh t).1.1) (s5_f hη0 (hη.le.trans (min_le_left _ _))
     (fun N=>⟨(hfp N).1,(hfp N).2.1⟩) (fun t=>(hlh t).1) fun T hT ε hε =>
     let⟨N₀,hN₀⟩:=hcv T hT ε hε
     ⟨N₀,fun N hN t ht=>by simpa only[fS,s5_g] using (hN₀ N hN t ht).1⟩)
 let u:ℝ→(Fin 3→ℝ)→ℝ:=fun t x=>uL t x+w t x
 have hs1:s≤1:=by linarith
 have hre:(fun t x=>u t x-uL t x)=w:=by ext t x;simp[u]
 refine⟨uS,u,uL,fun N _=>(hcN N).choose_spec,
   s5_j (s5_l le_rfl hs1 hcs (s5_h hwr.1)),s5_j hcs,
   hud,fun T hT ε hε=>?_,hre ▸ hwr,huq⟩
 obtain⟨N₁,hN₁⟩:=hcv T hT (ε/2) (half_pos hε)
 obtain⟨N₂,hN₂⟩:=hwv T hT (ε/2) (half_pos hε)
 refine⟨max N₁ N₂,fun N hN t ht=>?_⟩
 have hfl:s5n 3 s (fun x=>fS N t x-uL t x)<ε/2:=by
   simpa only[fS,s5_g] using (hN₁ N ((le_max_left _ _).trans hN) t ht).2
 have hwl:=hN₂ N ((le_max_right _ _).trans hN) t ht
 have hfs:∀ r,s5I 3 r (fS N t):=fun r=>by
   rw[hfe N];exact s5_k _ (s5_i 3 N) _
     (fun m _=>s5_s 1 t (hsy m).1 (hsy m).2) r
 have hus:=s5_e ((hcN N).choose_spec.1.2.1 t) (s5_t (hcN N).choose_spec.1.1 t)
 have hd2:=s5N hs1 (s5S (s5S hus (hfs 1)).1 (hwr.1.1 t)).1
 refine⟨?_,hfl.trans (half_lt_self hε),by
   simpa only[fS,u,add_sub_cancel_left] using hwl.trans (half_lt_self hε)⟩
 rw[show(fun x=>uS N t x-u t x) =
   fun x=>(fS N t x-uL t x)+((uS N t x-fS N t x)-w t x) by ext;dsimp[u];ring]
 exact(s5A (s5S (hfs s) (hcs.1 t trivial)).1 hd2.1).2.trans_lt
   (by linarith[hd2.2])

/-- Unconditional resolution of Ruffenach-Tzvetkov Conjecture 1.5 (arXiv:2604.05938, Section 1.2,
page 4): global probabilistic well-posedness and distributional uniqueness of the 3D periodic cubic
defocusing nonlinear wave equation `(∂_t^2 - Δ) u + u^3 = 0` for all `α ∈ (3/2, 2)` and
`s ∈ (0, α - 3/2)` under the sole assumption that the single-coordinate law `θ` is centered with
finite variance. -/
theorem conjecture_1_5_heavyTail_3d_global
    (θ : MeasureTheory.Measure ℝ) (hθ : IsCenteredFiniteVariance θ)
    (α s : ℝ) (hα1 : 3 / 2 < α) (hα2 : α < 2) (hs0 : 0 < s) (hs : s < α - 3 / 2)
    (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (g h : Ω → (Fin 3 → ℤ) → ℂ) (hdata : IsHermitianIIDRandomData μ θ g h) :
    ∃ E : Set Ω, MeasurableSet E ∧ μ Eᶜ = 0 ∧
      ∀ ω ∈ E,
        ∃ (uSeq : ℕ → ℝ → (Fin 3 → ℝ) → ℝ) (u uLin : ℝ → (Fin 3 → ℝ) → ℝ),
          (∀ N : ℕ, 1 ≤ N →
            IsSmoothCubicWaveSolution (uSeq N) ∧
            (∀ x : Fin 3 → ℝ, uSeq N 0 x = truncatedInitialDisp (g ω) α N x ∧
              deriv (fun t => uSeq N t x) 0 = truncatedInitialVel (h ω) α 1 N x) ∧
            ∀ v : ℝ → (Fin 3 → ℝ) → ℝ, IsSmoothCubicWaveSolution v →
              (∀ x : Fin 3 → ℝ, v 0 x = truncatedInitialDisp (g ω) α N x ∧
                deriv (fun t => v t x) 0 = truncatedInitialVel (h ω) α 1 N x) →
              v = uSeq N) ∧
          IsContinuousInSobolev s u ∧
          IsContinuousInSobolev s uLin ∧
          IsDistributionalCubicWaveSolution u ∧
          (∀ T : ℝ, 0 < T → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
            ∀ t ∈ Set.Icc (-T) T,
              sobolevNorm 3 s (fun x => uSeq N t x - u t x) < ε ∧
              sobolevNorm 3 s
                (fun x => truncatedLinearWave (g ω) (h ω) α N t x - uLin t x) < ε) ∧
          IsZeroDataEnergyRemainder (fun t x => u t x - uLin t x) ∧
          ∀ u' : ℝ → (Fin 3 → ℝ) → ℝ,
            IsDistributionalCubicWaveSolution u' →
            IsZeroDataEnergyRemainder (fun t x => u' t x - uLin t x) →
            ∀ t : ℝ, ∀ᵐ x ∂MeasureTheory.volume.restrict (UnitCube 3), u' t x = u t x := by
 have hpc:s5Z 3 α s<2:=by
   rw[s5Z,div_lt_iff₀ (by linarith)];norm_num;linarith
 obtain⟨E,hm,hn,hE⟩:=conjecture_1_5_infiniteVariance_3d_global θ α s 2
   hα1 hα2 hs0 hs hpc le_rfl (s5_o hθ) Ω μ g h hdata
 exact⟨E,hm,hn,fun ω hω=>let⟨uS,u,uL,h1,h2,h3,h4,h5,h6,h7⟩:=hE ω hω
   ⟨uS,u,uL,h1,h2,h3,h4,fun T hT ε hε=>let⟨N₀,h⟩:=h5 T hT ε hε
     ⟨N₀,fun N hN t ht=>⟨(h N hN t ht).1,(h N hN t ht).2.1⟩⟩,h6,h7⟩⟩

/-- Explicit non-vacuous instantiation of Conjecture 1.5 to the non-sub-Gaussian unit-variance
three-degree-of-freedom Student distribution `studentT3Law` (Ruffenach-Tzvetkov, equation (12)) on
a concrete probability space across the entire supercritical window `α ∈ (3/2, 2)`,
`s ∈ (0, α - 3/2)`. -/
theorem studentT3_conjecture_1_5_global (α s : ℝ)
    (hα1 : 3 / 2 < α) (hα2 : α < 2) (hs0 : 0 < s) (hs : s < α - 3 / 2) :
    IsCenteredFiniteVariance studentT3Law ∧
      ¬ IsSubGaussian studentT3Law ∧
      ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
        (g h : Ω → (Fin 3 → ℤ) → ℂ),
        @IsHermitianIIDRandomData 3 Ω mΩ μ studentT3Law g h ∧
        ∃ E : Set Ω, @MeasurableSet Ω mΩ E ∧ μ Eᶜ = 0 ∧
          ∀ ω ∈ E,
            ∃ (uSeq : ℕ → ℝ → (Fin 3 → ℝ) → ℝ) (u uLin : ℝ → (Fin 3 → ℝ) → ℝ),
              (∀ N : ℕ, 1 ≤ N →
                IsSmoothCubicWaveSolution (uSeq N) ∧
                (∀ x : Fin 3 → ℝ, uSeq N 0 x = truncatedInitialDisp (g ω) α N x ∧
                  deriv (fun t => uSeq N t x) 0 = truncatedInitialVel (h ω) α 1 N x)) ∧
              IsContinuousInSobolev s u ∧
              IsDistributionalCubicWaveSolution u ∧
              (∀ T : ℝ, 0 < T → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
                ∀ t ∈ Set.Icc (-T) T,
                  sobolevNorm 3 s (fun x => uSeq N t x - u t x) < ε) ∧
              IsZeroDataEnergyRemainder (fun t x => u t x - uLin t x) ∧
              ∀ u' : ℝ → (Fin 3 → ℝ) → ℝ,
                IsDistributionalCubicWaveSolution u' →
                IsZeroDataEnergyRemainder (fun t x => u' t x - uLin t x) →
                ∀ t : ℝ, ∀ᵐ x ∂MeasureTheory.volume.restrict (UnitCube 3), u' t x = u t x := by
 obtain⟨hcv,_,hns,_⟩:=s5t
 obtain⟨Ω,mΩ,μ,g,h,hd⟩:=s5x 3 s5w hcv.1
 obtain⟨E,hm,hn,hE⟩:=@conjecture_1_5_heavyTail_3d_global s5w hcv α s
   hα1 hα2 hs0 hs Ω mΩ μ g h hd
 exact⟨hcv,hns,Ω,mΩ,μ,g,h,hd,E,hm,hn,fun ω hω =>
   let⟨uS,u,uL,h1,h2,_,h4,h5,h6,h7⟩:=hE ω hω
   ⟨uS,u,uL,fun N hN=>⟨(h1 N hN).1,(h1 N hN).2.1⟩,h2,h4,fun T hT ε hε =>
     let⟨N₀,h⟩:=h5 T hT ε hε;⟨N₀,fun N hN t ht=>(h N hN t ht).1⟩,h6,h7⟩⟩

/-- Global probabilistic well-posedness of `(∂_t^2 - Δ) u + u^3 = 0` on `ℝ × 𝕋^3` for arbitrary
deterministic Hermitian Fourier data `(c₀, c₁) ∈ H^s(𝕋^3) × H^{s - 1}(𝕋^3)` (`s > 0`, including
sparse or lacunary data) randomized by any centered finite-variance law `θ`, removing the
sub-Gaussianity condition from Burq-Tzvetkov (2014, Theorem 1). -/
theorem burq_tzvetkov_general_Hs_finiteVariance_global
    (s : ℝ) (hs0 : 0 < s) (c₀ c₁ : (Fin 3 → ℤ) → ℂ)
    (hcsym : ∀ n : Fin 3 → ℤ, c₀ (-n) = starRingEnd ℂ (c₀ n) ∧ c₁ (-n) = starRingEnd ℂ (c₁ n))
    (hc₀ : Summable (fun n : Fin 3 → ℤ => japaneseBracket n ^ (2 * s) * ‖c₀ n‖ ^ 2))
    (hc₁ : Summable (fun n : Fin 3 → ℤ => japaneseBracket n ^ (2 * (s - 1)) * ‖c₁ n‖ ^ 2))
    (θ : MeasureTheory.Measure ℝ) (hθ : IsCenteredFiniteVariance θ)
    (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (g h : Ω → (Fin 3 → ℤ) → ℂ) (hdata : IsHermitianIIDRandomData μ θ g h) :
    ∃ E : Set Ω, MeasurableSet E ∧ μ Eᶜ = 0 ∧
      ∀ ω ∈ E,
        ∃ (uSeq : ℕ → ℝ → (Fin 3 → ℝ) → ℝ) (u uLin : ℝ → (Fin 3 → ℝ) → ℝ),
          (∀ N : ℕ, 1 ≤ N →
            IsSmoothCubicWaveSolution (uSeq N) ∧
            ∀ x : Fin 3 → ℝ,
              uSeq N 0 x = truncatedRandomizedFreeWave c₀ c₁ (g ω) (h ω) 1 N 0 x ∧
              deriv (fun t => uSeq N t x) 0 =
                deriv (fun t => truncatedRandomizedFreeWave c₀ c₁ (g ω) (h ω) 1 N t x) 0) ∧
          IsContinuousInSobolev (min s 1) u ∧
          IsContinuousInSobolev s uLin ∧
          IsDistributionalCubicWaveSolution u ∧
          (∀ T : ℝ, 0 < T → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
            ∀ t ∈ Set.Icc (-T) T,
              sobolevNorm 3 (min s 1) (fun x => uSeq N t x - u t x) < ε ∧
              sobolevNorm 3 s
                (fun x => truncatedRandomizedFreeWave c₀ c₁ (g ω) (h ω) 1 N t x - uLin t x) < ε) ∧
          IsZeroDataEnergyRemainder (fun t x => u t x - uLin t x) ∧
          ∀ u' : ℝ → (Fin 3 → ℝ) → ℝ,
            IsDistributionalCubicWaveSolution u' →
            IsZeroDataEnergyRemainder (fun t x => u' t x - uLin t x) →
            ∀ t : ℝ, ∀ᵐ x ∂MeasureTheory.volume.restrict (UnitCube 3), u' t x = u t x := by
 obtain⟨E,hm,hn,hE⟩:=s5k
   3 (by norm_num) 1 s zero_lt_one hs0 c₀ c₁ hcsym hc₀ hc₁ θ hθ Ω μ g h hdata
 refine⟨E,hm,hn,fun ω hω=>?_⟩
 obtain⟨uL,hlc,hlp,hcs,hcv⟩:=hE ω hω
 let a:(Fin 3→ℤ)→ℂ:=fun n=>⟨(g ω n).re*(c₀ n).re,0⟩
 let b:(Fin 3→ℤ)→ℂ:=fun n=>⟨(h ω n).re*(c₁ n).re,0⟩
 have hsy:∀ n,a (-n)=s5_z (a n)∧b (-n)=s5_z (b n):=fun n=>by
   simp[a,b,(hdata.2.1 ω n).1,(hdata.2.1 ω n).2,(hcsym n).1,(hcsym n).2,Complex.ext_iff]
 let fS:=fun N=>s5Y c₀ c₁ (g ω) (h ω) 1 N
 have hfe:∀ N,fS N=fun t x =>
     ∑ n∈s5M 3 N,(s5_w 1 t a b n*s5E n x).re:=fun N=>by
   ext t x
   let gI:(Fin 3→ℤ)→ℂ:=fun n =>
     s5_w 1 t (fun m=>⟨0,(g ω m).im*(c₀ m).im⟩)
       (fun m=>⟨0,(h ω m).im*(c₁ m).im⟩) n*s5E n x
   have hsp:fS N t x=(∑ n∈s5M 3 N,(s5_w 1 t a b n*s5E n x).re) +
       ∑ n∈s5M 3 N,(gI n).re:=by
     rw[← sum_add_distrib];refine sum_congr rfl fun n _=>?_
     have h1:(⟨(g ω n).re*(c₀ n).re,(g ω n).im*(c₀ n).im⟩:ℂ) =
         a n+⟨0,(g ω n).im*(c₀ n).im⟩:=Complex.ext (by simp[a]) (by simp[a])
     have h2:(⟨(h ω n).re*(c₁ n).re,(h ω n).im*(c₁ n).im⟩:ℂ) =
         b n+⟨0,(h ω n).im*(c₁ n).im⟩:=Complex.ext (by simp[b]) (by simp[b])
     dsimp only[fS,s5Y,s5E]
     rw[← Complex.add_re];congr 1;simp only[gI,s5_w,s5_u,s5E,h1,h2];ring
   have hneg:∑ n∈s5M 3 N,(gI n).re=∑ n∈s5M 3 N,-(gI n).re :=
     sum_bij (fun n _=>-n) (s5_i 3 N) (fun _ _ _ _=>neg_inj.mp)
       (fun n hn=>⟨-n,s5_i 3 N n hn,neg_neg n⟩) fun n _=>by
       simp only[gI,s5_w,s5_m,s5_n,s5g,
         (hdata.2.1 ω n).1,(hdata.2.1 ω n).2,(hcsym n).1,(hcsym n).2,
         Complex.conj_im,neg_mul_neg,Complex.mul_re,Complex.mul_im,Complex.add_re,
         Complex.add_im,s58,s59,Complex.conj_re];ring
   rw[sum_neg_distrib] at hneg;linarith
 have hfp:=fun N=>(hfe N).symm ▸ s5_c (s5M 3 N) a b
 have hcN:∀ N,∃ uN,s5s uN∧∀ x,uN 0 x=fS N 0 x ∧
     deriv (fun t=>uN t x) 0=deriv (fun t=>fS N t x) 0:=fun N =>
   let⟨uN,hu,hi,_⟩:=s5y (s5M 3 N)
     (s5_i 3 N) a b fun n _=>hsy n
   ⟨uN,hu,fun x=>by rw[((hfp N).2.2.1 x).1,((hfp N).2.2.1 x).2];exact hi x⟩
 let uS:=fun N=>(hcN N).choose
 obtain⟨w,hwr,hud,hwv,huq⟩:=s5z fS uS uL
   (fun N _=>⟨(hfp N).1,(hfp N).2.1,(hfp N).2.2.2⟩) (fun N _=>(hcN N).choose_spec)
   hlc hlp fun T hT ε hε=>let⟨N₀,h⟩:=hcv T hT ε hε
     ⟨N₀,fun N hN t ht=>(h N hN t ht).1⟩
 let u:ℝ→(Fin 3→ℝ)→ℝ:=fun t x=>uL t x+w t x
 have hre:(fun t x=>u t x-uL t x)=w:=by ext t x;simp[u]
 refine⟨uS,u,uL,fun N _=>(hcN N).choose_spec,
   s5_j (s5_l (min_le_left s 1) (min_le_right s 1) hcs (s5_h hwr.1)),
   s5_j hcs,hud,fun T hT ε hε=>?_,hre ▸ hwr,huq⟩
 obtain⟨N₁,hN₁⟩:=hcv T hT (ε/2) (half_pos hε)
 obtain⟨N₂,hN₂⟩:=hwv T hT (ε/2) (half_pos hε)
 refine⟨max N₁ N₂,fun N hN t ht=>?_⟩
 have hfs:∀ r,s5I 3 r (fS N t):=fun r=>by
   rw[hfe N];exact s5_k _ (s5_i 3 N) _
     (fun m _=>s5_s 1 t (hsy m).1 (hsy m).2) r
 have hus:=s5_e ((hcN N).choose_spec.1.2.1 t) (s5_t (hcN N).choose_spec.1.1 t)
 have hd1:=s5N (min_le_left s 1) (s5S (hfs s) (hcs.1 t trivial)).1
 have hd2:=s5N (min_le_right s 1)
   (s5S (s5S hus (hfs 1)).1 (hwr.1.1 t)).1
 have h1:=(hN₁ N ((le_max_left _ _).trans hN) t ht).2
 have h2:=hN₂ N ((le_max_right _ _).trans hN) t ht
 refine⟨?_,h1.trans (half_lt_self hε)⟩
 rw[show(fun x=>uS N t x-u t x) =
   fun x=>(fS N t x-uL t x)+((uS N t x-fS N t x)-w t x) by ext;dsimp[u];ring]
 exact(s5A hd1.1 hd2.1).2.trans_lt (by linarith[hd1.2,hd2.2])

/-- Sharp uniform-in-`(α, s)` characterization of the second moment for 3D cubic defocusing
probabilistic well-posedness (answering Ruffenach-Tzvetkov, Section 3, Question 1, page 18): for
`p ≥ 1`, every centered probability law `θ` with finite absolute `p`-th moment yields almost sure
global `C^0(ℝ, H^s(𝕋^3))` convergence of the truncated smooth solutions across all `α ∈ (3/2, 2)`
and `s ∈ (0, α - 3/2)` if and only if `2 ≤ p`. -/
theorem uniform_moment_iff_finite_variance_3d (p : ℝ) (hp1 : 1 ≤ p) :
    (∀ (θ : MeasureTheory.Measure ℝ), IsCenteredFiniteMoment p θ →
      ∀ (α s : ℝ), 3 / 2 < α → α < 2 → 0 < s → s < α - 3 / 2 →
      ∀ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
        (g h : Ω → (Fin 3 → ℤ) → ℂ),
        @IsHermitianIIDRandomData 3 Ω mΩ μ θ g h →
        ∃ E : Set Ω, @MeasurableSet Ω mΩ E ∧ μ Eᶜ = 0 ∧
          ∀ ω ∈ E, ∃ (uSeq : ℕ → ℝ → (Fin 3 → ℝ) → ℝ) (u : ℝ → (Fin 3 → ℝ) → ℝ),
            (∀ N : ℕ, 1 ≤ N → IsSmoothCubicWaveSolution (uSeq N) ∧
              ∀ x : Fin 3 → ℝ, uSeq N 0 x = truncatedInitialDisp (g ω) α N x) ∧
            IsContinuousInSobolev s u ∧
            IsDistributionalCubicWaveSolution u ∧
            ∀ T : ℝ, 0 < T → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
              ∀ t ∈ Set.Icc (-T) T,
                sobolevNorm 3 s (fun x => uSeq N t x - u t x) < ε) ↔
      2 ≤ p := by
 refine⟨fun hall=>?_,fun hp2 θ hθ α s hα1 hα2 hs0 hs Ω mΩ μ g h hd=>?_⟩
 · by_contra hlt;have hp2:=lt_of_not_ge hlt;have hp0:0<p:=by linarith
   have hgt:(3:ℝ)/2<3/p:=by rw[div_lt_div_iff₀ (by norm_num) hp0];linarith
   set α:=(3/2+min 2 (3/p))/2;set s:=(α - 3/2)/2
   have hα1:3/2<α:=by dsimp[α];linarith[lt_min (by norm_num:(3:ℝ)/2<2) hgt]
   have hα2:α<2:=by dsimp[α];linarith[min_le_left (2:ℝ) (3/p)]
   have hαp:α*p<3:=(lt_div_iff₀ hp0).mp
     (by dsimp[α];linarith[min_le_right (2:ℝ) (3/p)])
   have hs0:0<s:=by dsimp[s];linarith
   have hs:s<α - 3/2:=by dsimp[s];linarith
   have hpl:p<s5Z 3 α s:=by
     rw[s5Z,show((3:ℕ):ℝ)=3 by norm_num,lt_div_iff₀ (by linarith)];nlinarith
   obtain⟨hpr,_,_,hcm,_⟩:=s5a _ (lt_of_le_of_lt hp1 hpl)
   obtain⟨Ω,mΩ,μ,g,h,hd⟩:=s5x 3 _ hpr
   let _:MeasurableSpace Ω:=mΩ;have:=hd.1
   obtain⟨E₁,hm₁,hn₁,hE₁⟩:=hall _ ((hcm p hp1).mpr hpl) α s hα1 hα2 hs0 hs Ω mΩ μ g h hd
   obtain⟨_,_,_,E₂,hm₂,hn₂,hE₂⟩:=s5m
     3 (by norm_num) α s (by norm_num;linarith) hs0 (by norm_num;linarith)
     (by norm_num;linarith) Ω μ g h hd
   have hne:(E₁∩E₂).Nonempty:=Set.nonempty_iff_ne_empty.mpr fun he=>by
     have hle:μ (E₁∩E₂)ᶜ≤μ E₁ᶜ+μ E₂ᶜ:=Set.compl_inter E₁ E₂ ▸
       measure_union_le _ _
     rw[(prob_compl_eq_one_iff (hm₁.inter hm₂)).mpr (by simp[he]),
       hn₁,hn₂,add_zero] at hle
     exact zero_lt_one.not_ge hle
   obtain⟨ω,hω₁,hω₂⟩:=hne
   obtain⟨uS,u,hui,hucs,_,hucv⟩:=hE₁ ω hω₁
   obtain⟨N₀,hN₀⟩:=hucv 1 zero_lt_one 1 zero_lt_one
   obtain⟨N,hN,hN1,_,hbig⟩:=hE₂ ω hω₂ (s5n 3 s (u 0)+2)
     (by linarith[sqrt_nonneg (∑' n,s5J n^(2*s) *
       ‖s5c (u 0) n‖^2),show 0≤s5n 3 s (u 0) from sqrt_nonneg _])
     (max N₀ 1)
   have hlt1:=hN₀ N ((le_max_left _ _).trans hN) 0 ⟨by norm_num,by norm_num⟩
   rw[show uS N 0=s5X (g ω) α N from funext (hui N hN1).2] at hlt1
   have hds:s5I 3 s (s5X (g ω) α N):=s5_k _
     (s5_i 3 N) _ (fun m _=>by simp[s5G,(hd.2.1 ω m).1]) s
   have htri:=(s5A (s5S hds (hucs.1 0)).1 (hucs.1 0)).2
   rw[show(fun x=>s5X (g ω) α N x-u 0 x+u 0 x) =
     s5X (g ω) α N by ext x;ring] at htri
   linarith
 · let _:MeasurableSpace Ω:=mΩ
   obtain⟨E,hm,hn,hE⟩:=conjecture_1_5_heavyTail_3d_global θ (s5_p hp2 hθ)
     α s hα1 hα2 hs0 hs Ω μ g h hd
   exact⟨E,hm,hn,fun ω hω=>let⟨uS,u,_,h1,h2,_,h4,h5,_,_⟩:=hE ω hω
     ⟨uS,u,fun N hN=>⟨(h1 N hN).1,fun x=>((h1 N hN).2.1 x).1⟩,h2,h4,
       fun T hT ε hε=>let⟨N₀,h⟩:=h5 T hT ε hε;⟨N₀,fun N hN t ht=>(h N hN t ht).1⟩⟩⟩

/-- Global resolution of the energy-subcritical one-dimensional fractional wave conjecture
(Ruffenach-Tzvetkov, Conjecture 1.7, Item 1, Section 1.2.2, page 5) across `β ∈ [1/3, 1/2)` and
its infinite-variance extension down to `p_*(α, s, 1) = 1 / (α - s) < 2` (including every centered
finite-variance law at `p = 2`). -/
theorem conjecture_1_7_subcritical_1d_global
    (β α s p : ℝ) (hβ1 : 1 / 3 ≤ β) (hβ2 : β < 1 / 2)
    (hα1 : 1 / 2 < α) (hα2 : α < 1 - β) (hs0 : 0 < s) (hs : s < α - 1 / 2)
    (hp_crit : criticalMoment 1 α s < p) (hp2 : p ≤ 2)
    (θ : MeasureTheory.Measure ℝ) (hθ : IsCenteredFiniteMoment p θ)
    (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (g h : Ω → (Fin 1 → ℤ) → ℂ) (hdata : IsHermitianIIDRandomData μ θ g h) :
    ∃ E : Set Ω, MeasurableSet E ∧ μ Eᶜ = 0 ∧
      ∀ ω ∈ E,
        ∃ (uSeq : ℕ → ℝ → (Fin 1 → ℝ) → ℝ) (u uLin : ℝ → (Fin 1 → ℝ) → ℝ),
          (∀ N : ℕ, 1 ≤ N →
            IsSmoothFractionalWaveGlobal β (uSeq N) ∧
            (∀ x : Fin 1 → ℝ, uSeq N 0 x = truncatedInitialDisp (g ω) α N x ∧
              deriv (fun t => uSeq N t x) 0 = truncatedInitialVel (h ω) α β N x) ∧
            ∀ v : ℝ → (Fin 1 → ℝ) → ℝ, IsSmoothFractionalWaveGlobal β v →
              (∀ x : Fin 1 → ℝ, v 0 x = truncatedInitialDisp (g ω) α N x ∧
                deriv (fun t => v t x) 0 = truncatedInitialVel (h ω) α β N x) →
              v = uSeq N) ∧
          IsContinuousInSobolevOn 1 s Set.univ u ∧
          IsContinuousInSobolevOn 1 s Set.univ uLin ∧
          (∀ T : ℝ, 0 < T →
            IsDistributionalFractionalWaveOn β T u ∧
            IsZeroDataFractionalRemainderOn β T (fun t x => u t x - uLin t x)) ∧
          (∀ T : ℝ, 0 < T → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
            ∀ t ∈ Set.Icc (-T) T,
              sobolevNorm 1 s (fun x => uSeq N t x - u t x) < ε ∧
              sobolevNorm 1 s
                (fun x => truncatedFractionalFreeWave (g ω) (h ω) α β N t x - uLin t x) < ε ∧
              sobolevNorm 1 β
                (fun x => (uSeq N t x - truncatedFractionalFreeWave (g ω) (h ω) α β N t x) -
                  (u t x - uLin t x)) < ε) ∧
          ∀ T : ℝ, 0 < T → ∀ u' : ℝ → (Fin 1 → ℝ) → ℝ,
            IsDistributionalFractionalWaveOn β T u' →
            IsZeroDataFractionalRemainderOn β T (fun t x => u' t x - uLin t x) →
            ∀ t ∈ Set.Icc (-T) T,
              ∀ᵐ x ∂MeasureTheory.volume.restrict (UnitCube 1), u' t x = u t x := by
 have _:=hβ2;have _:=hα1
 have hβ0:0<β:=by linarith
 have hsβ:s≤β:=by linarith
 obtain⟨hp1,hsp⟩:=s5_q (by linarith) (by push_cast;linarith) hp_crit
 set η:=(s+min 1 (α - 1/p))/2
 have hsp1:s<α - 1/p:=by simpa using hsp
 have hsm:s<min 1 (α - 1/p):=lt_min (by linarith) hsp1
 have hη0:0<η:=by dsimp[η];linarith
 have hη:η<min 1 (α - 1/p):=by dsimp[η];linarith
 obtain⟨E,hm,hn,hE⟩:=s5v
   1 (by norm_num) β α p s η (1/2) hβ0 (by norm_num;linarith) hp1 hp2 hs0 hsp
   hη0 (by simpa using hη) (by norm_num) θ hθ Ω μ g h hdata
 obtain⟨hc1,hd1⟩:=s5f β hβ1 (by linarith)
 refine⟨E,hm,hn,fun ω hω=>?_⟩
 obtain⟨uL,hlc,hlh,hcs,hcv,_,_⟩:=hE ω hω
 let a:(Fin 1→ℤ)→ℂ:=fun n=>g ω n/((s5J n^α:ℝ):ℂ)
 let b:(Fin 1→ℤ)→ℂ:=fun n=>h ω n/((s5J n^(α - β):ℝ):ℂ)
 have hsy:∀ n,a (-n)=s5_z (a n)∧b (-n)=s5_z (b n):=fun n=>by
   simp[a,b,s5G,(hdata.2.1 ω n).1,(hdata.2.1 ω n).2]
 let fS:=fun N=>s5W (g ω) (h ω) α β N
 have hsol:=fun N=>hc1 (s5M 1 N) (s5_i 1 N) a b fun n _=>hsy n
 let uS:=fun N=>(hsol N).choose
 have hfa:=fun N=>s5_d β (s5M 1 N) (s5_i 1 N) a b
   fun n _=>hsy n
 obtain⟨w,hws,hwd,hwv,hwq⟩:=hd1 fS uS uL
   (fun N _=>⟨(hfa N).1,(hfa N).2.1,(hfa N).2.2.2.2⟩)
   (fun N _=>⟨(hsol N).choose_spec.1,fun x =>
     ⟨((hsol N).choose_spec.2.1 x).1.trans ((hfa N).2.2.2.1 x).1.symm,
       ((hsol N).choose_spec.2.1 x).2.trans ((hfa N).2.2.2.1 x).2.symm⟩⟩)
   hlc (fun t=>(hlh t).1.1) (s5_f hη0 (hη.le.trans (min_le_left _ _))
     (fun N=>⟨(hfa N).1,(hfa N).2.1⟩) (fun t=>(hlh t).1) fun T hT ε hε =>
     let⟨N₀,h⟩:=hcv T hT ε hε;⟨N₀,fun N hN t ht=>(h N hN t ht).1⟩)
 let u:ℝ→(Fin 1→ℝ)→ℝ:=fun t x=>uL t x+w t x
 have hre:(fun t x=>u t x-uL t x)=w:=by ext t x;simp[u]
 refine⟨uS,u,uL,fun N _=>(hsol N).choose_spec,s5_l le_rfl hsβ hcs hws,
   hcs,fun T hT=>⟨(hwd T hT).2,hre ▸ (hwd T hT).1⟩,fun T hT ε hε=>?_,hwq⟩
 obtain⟨N₁,hN₁⟩:=hcv T hT (ε/2) (half_pos hε)
 obtain⟨N₂,hN₂⟩:=hwv T hT (ε/2) (half_pos hε)
 refine⟨max N₁ N₂,fun N hN t ht=>?_⟩
 have hfs:∀ r,s5I 1 r (fS N t):=s5_k _ (s5_i 1 N) _
   fun m _=>s5_s β t (hsy m).1 (hsy m).2
 have hus:=(s5N (by linarith:β≤1)
   (s5_e ((hsol N).choose_spec.1.2.1 t) (s5_t (hsol N).choose_spec.1.1 t))).1
 have hd2:=s5N hsβ
   (s5S (s5S hus (hfs β)).1 (hws.1 t trivial)).1
 have h1:=(hN₁ N ((le_max_left _ _).trans hN) t ht).2
 have h2:=hN₂ N ((le_max_right _ _).trans hN) t ht
 refine⟨?_,h1.trans (half_lt_self hε),by
   simpa only[fS,u,add_sub_cancel_left] using h2.trans (half_lt_self hε)⟩
 rw[show(fun x=>uS N t x-u t x) =
   fun x=>(fS N t x-uL t x)+((uS N t x-fS N t x)-w t x) by ext;dsimp[u];ring]
 exact(s5A (s5S (hfs s) (hcs.1 t trivial)).1 hd2.1).2.trans_lt
   (by linarith[hd2.2])

/-- Local probabilistic well-posedness and `+β` nonlinear smoothing of the 1D fractional cubic
defocusing nonlinear wave equation `∂_t^2 u + D_x^{2β} u + u^3 = 0` on `[-T_ω, T_ω] × 𝕋` across
the entire dispersion range `β ∈ (0, 1/2)` — resolving Conjecture 1.7, Item 2 (arXiv:2604.05938,
Section 1.2.2, page 5) across the entire energy-supercritical range `0 < β < 1/4` as well as the
energy-critical point `β = 1/4` — and extending to all infinite-variance centered laws with finite
`p`-th moment for `p ∈ (p_*(α, s, 1), 2]` (including every centered finite-variance law at
`p = 2`). -/
theorem conjecture_1_7_supercritical_and_all_beta_1d_local
    (β α s p η : ℝ) (hβ0 : 0 < β) (hβ1 : β < 1 / 2)
    (hα1 : 1 / 2 < α) (hα2 : α < 1 - β) (hs0 : 0 < s) (hs : s < α - 1 / 2)
    (hp_crit : criticalMoment 1 α s < p) (hp2 : p ≤ 2)
    (hsη : s < η) (hη : η < min 1 (α - 1 / p))
    (θ : MeasureTheory.Measure ℝ) (hθ : IsCenteredFiniteMoment p θ)
    (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    (g h : Ω → (Fin 1 → ℤ) → ℂ) (hdata : IsHermitianIIDRandomData μ θ g h) :
    ∃ E : Set Ω, MeasurableSet E ∧ μ Eᶜ = 0 ∧
      ∀ ω ∈ E,
        ∃ T : ℝ, 0 < T ∧ T ≤ 1 ∧
          ∃ (uSeq : ℕ → ℝ → (Fin 1 → ℝ) → ℝ) (u uLin : ℝ → (Fin 1 → ℝ) → ℝ),
            (∀ N : ℕ, 1 ≤ N →
              IsSmoothFractionalWaveOn β T (uSeq N) ∧
              (∀ x : Fin 1 → ℝ, uSeq N 0 x = truncatedInitialDisp (g ω) α N x ∧
                deriv (fun t => uSeq N t x) 0 = truncatedInitialVel (h ω) α β N x) ∧
              ∀ v : ℝ → (Fin 1 → ℝ) → ℝ, IsSmoothFractionalWaveOn β T v →
                (∀ x : Fin 1 → ℝ, v 0 x = truncatedInitialDisp (g ω) α N x ∧
                  deriv (fun t => v t x) 0 = truncatedInitialVel (h ω) α β N x) →
                ∀ t ∈ Set.Icc (-T) T, ∀ x : Fin 1 → ℝ, v t x = uSeq N t x) ∧
            IsContinuousInSobolevOn 1 s (Set.Icc (-T) T) u ∧
            IsContinuousInSobolevOn 1 s (Set.Icc (-T) T) uLin ∧
            IsContinuousInSobolevOn 1 (s + β) (Set.Icc (-T) T) (fun t x => u t x - uLin t x) ∧
            IsZeroDataFractionalRemainderOn β T (fun t x => u t x - uLin t x) ∧
            IsDistributionalFractionalWaveOn β T u ∧
            (∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
              ∀ t ∈ Set.Icc (-T) T,
                holderNorm 1 η (fun x => uSeq N t x - u t x) < ε ∧
                sobolevNorm 1 s (fun x => uSeq N t x - u t x) < ε ∧
                sobolevNorm 1 (s + β)
                  (fun x => (uSeq N t x - truncatedFractionalFreeWave (g ω) (h ω) α β N t x) -
                    (u t x - uLin t x)) < ε) ∧
            ∀ u' : ℝ → (Fin 1 → ℝ) → ℝ,
              IsDistributionalFractionalWaveOn β T u' →
              IsZeroDataFractionalRemainderOn β T (fun t x => u' t x - uLin t x) →
              (∃ M' : ℝ, ∀ t ∈ Set.Icc (-T) T,
                ∀ᵐ x ∂MeasureTheory.volume.restrict (UnitCube 1), |u' t x - uLin t x| ≤ M') →
              ∀ t ∈ Set.Icc (-T) T,
                ∀ᵐ x ∂MeasureTheory.volume.restrict (UnitCube 1), u' t x = u t x := by
 have _:=hβ1;have _:=hα1;have _:=hα2
 obtain⟨hp1,_⟩:=s5_q (by linarith) (by push_cast;linarith) hp_crit
 have hη0:=hs0.trans hsη;have hη1:=hη.le.trans (min_le_left _ _)
 obtain⟨E,hm,hn,hE⟩:=s5v
   1 (by norm_num) β α p s η (1/2) hβ0 (by norm_num;linarith) hp1 hp2 hs0
   (by simpa using hsη.trans (hη.trans_le (min_le_right _ _))) hη0 (by simpa using hη)
   (by norm_num) θ hθ Ω μ g h hdata
 obtain⟨Ce,hCe,hemb⟩:=s5e 1 (by norm_num) s η hs0 hsη hη1
 refine⟨E,hm,hn,fun ω hω=>?_⟩
 obtain⟨uL,hlc,hlh,hcs,hcv,_,_⟩:=hE ω hω
 let a:(Fin 1→ℤ)→ℂ:=fun n=>g ω n/((s5J n^α:ℝ):ℂ)
 let b:(Fin 1→ℤ)→ℂ:=fun n=>h ω n/((s5J n^(α - β):ℝ):ℂ)
 have hsy:∀ n,a (-n)=s5_z (a n)∧b (-n)=s5_z (b n):=fun n=>by
   simp[a,b,s5G,(hdata.2.1 ω n).1,(hdata.2.1 ω n).2]
 let fS:=fun N=>s5W (g ω) (h ω) α β N
 have hfa:=fun N=>s5_d β (s5M 1 N) (s5_i 1 N) a b
   fun n _=>hsy n
 obtain⟨T,hT0,hT1,uS,w,hus,_,hwh,hws,hwr,hud,hwv,huq⟩ :=
   s5l β s η hβ0 (by linarith) hs0 hsη hη1 fS uL
     (fun N _=>⟨(hfa N).1,(hfa N).2.1,(hfa N).2.2.1,(hfa N).2.2.2.2⟩)
     hlc (fun t=>(hlh t).1) fun ε hε=>let⟨N₀,h⟩:=hcv 1 zero_lt_one ε hε
       ⟨N₀,fun N hN t ht=>(h N hN t ht).1⟩
 let u:ℝ→(Fin 1→ℝ)→ℝ:=fun t x=>uL t x+w t x
 have hre:(fun t x=>u t x-uL t x)=w:=by ext t x;simp[u]
 have hlon:s5O 1 s (Set.Icc (-T) T) uL :=
   ⟨fun t _=>hcs.1 t trivial,fun t _ ε hε=>let⟨δ,hδ,h⟩:=hcs.2 t trivial ε hε
     ⟨δ,hδ,fun t' _=>h t' trivial⟩⟩
 refine⟨T,hT0,hT1,uS,u,uL,fun N hN =>
   let⟨h1,h2,h3⟩:=hus N hN;let hi:=(hfa N).2.2.2.1
   ⟨h1,fun x=>⟨(h2 x).1.trans (hi x).1,(h2 x).2.trans (hi x).2⟩,fun v hv hvi =>
     h3 v hv fun x=>⟨(hvi x).1.trans (hi x).1.symm,(hvi x).2.trans (hi x).2.symm⟩⟩,
   s5_l le_rfl (by linarith) hlon hws,hlon,hre ▸ hws,hre ▸ hwr,hud,
   fun ε hε=>?_,huq⟩
 set ε':=min (ε/2) (ε/(2*Ce))
 have hε':0<ε':=lt_min (half_pos hε) (div_pos hε (by positivity))
 obtain⟨N₁,hN₁⟩:=hcv T hT0 ε' hε';obtain⟨N₂,hN₂⟩:=hwv ε' hε'
 refine⟨max 1 (max N₁ N₂),fun N hN t ht=>?_⟩
 have hN1:1≤N:=(le_max_left _ _).trans hN
 have hNa:N₁≤N:=((le_max_left _ _).trans (le_max_right _ _)).trans hN
 have hNb:N₂≤N:=((le_max_right _ _).trans (le_max_right _ _)).trans hN
 have hfh:s5D 1 η (fS N t) :=
   s5_a hη0 hη1 ((hfa N).2.1 t) (s5_t (hfa N).1 t)
 have huh:=s5_a hη0 hη1 ((hus N hN1).1.2.2.1 t ht).1 ((hus N hN1).1.2.2.1 t ht).2
 have hdu:=s5H hη0 (s5H hη0 hfh (s5L (hlh t).1).1).1
   (s5H hη0 (s5H hη0 huh (s5L hfh).1).1
     (s5L (hwh t ht).1).1).1
 have hrw:(fun x=>uS N t x-u t x) =
     fun x=>(fS N t x-uL t x)+((uS N t x-fS N t x)-w t x):=by
   ext x;dsimp[u];ring
 have hhl:s5h 1 η (fun x=>uS N t x-u t x)<2*ε':=by
   have h1:s5h 1 η (fun x=>fS N t x+-uL t x)<ε':=by
     simpa only[fS,sub_eq_add_neg] using (hN₁ N hNa t ht).1
   have h2:s5h 1 η (fun x=>uS N t x+-fS N t x+-w t x)<ε':=by
     simpa only[sub_eq_add_neg] using (hN₂ N hNb t ht).1
   rw[hrw];simpa only[sub_eq_add_neg] using hdu.2.trans_lt (by linarith)
 have hε1:ε'≤ε/2:=min_le_left _ _;have hε2:ε'≤ε/(2*Ce):=min_le_right _ _
 refine⟨hhl.trans_le (by linarith[hε1]),((hemb _ (hrw ▸ hdu.1)).2.trans_lt
   (mul_lt_mul_of_pos_left (hhl.trans_le (by
     calc 2*ε'≤2*(ε/(2*Ce)):=mul_le_mul_of_nonneg_left hε2 zero_le_two
       _ = ε/Ce:=by field_simp[hCe.ne'])) hCe)).trans_eq (mul_div_cancel₀ ε hCe.ne'),by
   simpa only[fS,u,add_sub_cancel_left] using
     (hN₂ N hNb t ht).2.trans (hε1.trans_lt (half_lt_self hε))⟩

/-- Non-vacuous resolution of Conjecture 1.7 at the exact numerical simulation benchmarks
`(β, α, s) = (1/3, 3/5, 1/30)` (energy-subcritical, global on `ℝ × 𝕋`) and
`(β, α, s) = (1/8, 3/5, 1/30)` (energy-supercritical, local on `[-T_ω, T_ω] × 𝕋` with nonlinear
smoothing into `H^{19/120}(𝕋)`) of Ruffenach-Tzvetkov (Sections 2.3-2.4, pages 10-13), where the
critical moment is `p_*(3/5, 1/30, 1) = 30/17 < 2`: proved explicitly for the non-sub-Gaussian
unit-variance Student law `studentT3Law` (equation (12)) and the infinite-variance symmetric Pareto
law `paretoLaw 2`. -/
theorem studentT3_conjecture_1_7_1d :
    criticalMoment 1 (3 / 5) (1 / 30) = 30 / 17 ∧
      ¬ IsSubGaussian studentT3Law ∧
      ¬ IsCenteredFiniteVariance (paretoLaw 2) ∧
      (∀ θ ∈ ({studentT3Law, paretoLaw 2} : Set (MeasureTheory.Measure ℝ)),
        (∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
          (g h : Ω → (Fin 1 → ℤ) → ℂ),
          @IsHermitianIIDRandomData 1 Ω mΩ μ θ g h ∧
          ∃ E : Set Ω, @MeasurableSet Ω mΩ E ∧ μ Eᶜ = 0 ∧
            ∀ ω ∈ E, ∃ (uSeq : ℕ → ℝ → (Fin 1 → ℝ) → ℝ) (u : ℝ → (Fin 1 → ℝ) → ℝ),
              (∀ N : ℕ, 1 ≤ N → IsSmoothFractionalWaveGlobal (1 / 3) (uSeq N) ∧
                ∀ x : Fin 1 → ℝ, uSeq N 0 x = truncatedInitialDisp (g ω) (3 / 5) N x ∧
                  deriv (fun t => uSeq N t x) 0 =
                    truncatedInitialVel (h ω) (3 / 5) (1 / 3) N x) ∧
              IsContinuousInSobolevOn 1 (1 / 30) Set.univ u ∧
              (∀ T : ℝ, 0 < T → IsDistributionalFractionalWaveOn (1 / 3) T u) ∧
              ∀ T : ℝ, 0 < T → ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
                ∀ t ∈ Set.Icc (-T) T,
                  sobolevNorm 1 (1 / 30) (fun x => uSeq N t x - u t x) < ε) ∧
        (∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
          (g h : Ω → (Fin 1 → ℤ) → ℂ),
          @IsHermitianIIDRandomData 1 Ω mΩ μ θ g h ∧
          ∃ E : Set Ω, @MeasurableSet Ω mΩ E ∧ μ Eᶜ = 0 ∧
            ∀ ω ∈ E, ∃ T : ℝ, 0 < T ∧
              ∃ (uSeq : ℕ → ℝ → (Fin 1 → ℝ) → ℝ) (u uLin : ℝ → (Fin 1 → ℝ) → ℝ),
                (∀ N : ℕ, 1 ≤ N → IsSmoothFractionalWaveOn (1 / 8) T (uSeq N) ∧
                  ∀ x : Fin 1 → ℝ, uSeq N 0 x = truncatedInitialDisp (g ω) (3 / 5) N x ∧
                    deriv (fun t => uSeq N t x) 0 =
                      truncatedInitialVel (h ω) (3 / 5) (1 / 8) N x) ∧
                IsContinuousInSobolevOn 1 (1 / 30) (Set.Icc (-T) T) u ∧
                IsContinuousInSobolevOn 1 (19 / 120) (Set.Icc (-T) T)
                  (fun t x => u t x - uLin t x) ∧
                IsDistributionalFractionalWaveOn (1 / 8) T u ∧
                ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
                  ∀ t ∈ Set.Icc (-T) T,
                    sobolevNorm 1 (1 / 30) (fun x => uSeq N t x - u t x) < ε)) := by
 have hpc:s5Z 1 (3/5) (1/30)=30/17:=by unfold criticalMoment;norm_num
 obtain⟨hcv,_,hns,htm⟩:=s5t
 obtain⟨_,_,_,hpm,hpv⟩:=s5a 2 (by norm_num)
 refine⟨hpc,hns,by rw[hpv];norm_num,fun θ hθ=>?_⟩
 have hm0:s5r (32/17) θ:=by
   rcases hθ with rfl | rfl
   · exact⟨hcv.1,hcv.2.1,hcv.2.2.1,(htm _ (by norm_num)).mpr (by norm_num)⟩
   · exact(hpm _ (by norm_num)).mpr (by norm_num)
 obtain⟨Ω,mΩ,μ,g,h,hd⟩:=s5x 1 θ hm0.1
 let _:MeasurableSpace Ω:=mΩ
 refine⟨?_,?_⟩
 · obtain⟨E,hm,hn,hE⟩:=conjecture_1_7_subcritical_1d_global (1/3) (3/5) (1/30)
     (32/17) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
     (by norm_num) (by rw[hpc];norm_num) (by norm_num) θ hm0 Ω μ g h hd
   exact⟨Ω,mΩ,μ,g,h,hd,E,hm,hn,fun ω hω =>
     let⟨uS,u,_,h1,h2,_,h4,h5,_⟩:=hE ω hω
     ⟨uS,u,fun N hN=>⟨(h1 N hN).1,(h1 N hN).2.1⟩,h2,fun T hT=>(h4 T hT).1,
       fun T hT ε hε=>let⟨N₀,h⟩:=h5 T hT ε hε;⟨N₀,fun N hN t ht=>(h N hN t ht).1⟩⟩⟩
 · obtain⟨E,hm,hn,hE⟩:=conjecture_1_7_supercritical_and_all_beta_1d_local (1/8) (3/5)
     (1/30) (32/17) (1/20) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
     (by norm_num) (by norm_num) (by rw[hpc];norm_num) (by norm_num) (by norm_num)
     (by norm_num) θ hm0 Ω μ g h hd
   exact⟨Ω,mΩ,μ,g,h,hd,E,hm,hn,fun ω hω =>
     let⟨T,hT,_,uS,u,uL,h1,h2,_,h4,_,h6,h7,_⟩:=hE ω hω
     ⟨T,hT,uS,u,uL,fun N hN=>⟨(h1 N hN).1,(h1 N hN).2.1⟩,h2,
       (by norm_num:(1:ℝ)/30+1/8=19/120) ▸ h4,h6,
       fun ε hε=>let⟨N₀,h⟩:=h7 ε hε;⟨N₀,fun N hN t ht=>(h N hN t ht).2.1⟩⟩⟩
end

end Arxiv260405938

end
