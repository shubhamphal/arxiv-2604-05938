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

set_option maxSynthPendingDepth 3

namespace Arxiv260405938

def IsPeriodic (d : ℕ) (v : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ x : Fin d → ℝ, ∀ m : Fin d → ℤ, v (fun j => x j + (m j : ℝ)) = v x

def UnitCube (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ (fun _ : Fin d => Set.Ico (0 : ℝ) 1)

noncomputable def japaneseBracket {d : ℕ} (n : Fin d → ℤ) : ℝ :=
  Real.sqrt ((2 * Real.pi) ^ 2 * (∑ j : Fin d, (n j : ℝ) ^ 2) + 1)

noncomputable def fractionalFreq {d : ℕ} (β : ℝ) (n : Fin d → ℤ) : ℝ :=
  if n = 0 then 0 else (2 * Real.pi * Real.sqrt (∑ j : Fin d, (n j : ℝ) ^ 2)) ^ β

noncomputable def fourierCoeff {d : ℕ} (v : (Fin d → ℝ) → ℝ) (n : Fin d → ℤ) : ℂ :=
  ∫ x in UnitCube d,
    (v x : ℂ) * Complex.exp
      (-(2 * (Real.pi : ℂ) * Complex.I * ∑ j : Fin d, (n j : ℂ) * (x j : ℂ)))

def InPeriodicSobolev (d : ℕ) (s : ℝ) (v : (Fin d → ℝ) → ℝ) : Prop :=
  IsPeriodic d v ∧
    MeasureTheory.MemLp v 2 (MeasureTheory.volume.restrict (UnitCube d)) ∧
    Summable (fun n : Fin d → ℤ => japaneseBracket n ^ (2 * s) * ‖fourierCoeff v n‖ ^ 2)

noncomputable def sobolevNorm (d : ℕ) (s : ℝ) (v : (Fin d → ℝ) → ℝ) : ℝ :=
  Real.sqrt (∑' n : Fin d → ℤ, japaneseBracket n ^ (2 * s) * ‖fourierCoeff v n‖ ^ 2)

noncomputable def wavePhaseNorm (d : ℕ) (s β : ℝ) (u v : (Fin d → ℝ) → ℝ) : ℝ :=
  sobolevNorm d s u + sobolevNorm d (s - β) v

def IsContinuousInSobolev (s : ℝ) (u : ℝ → (Fin 3 → ℝ) → ℝ) : Prop :=
  (∀ t : ℝ, InPeriodicSobolev 3 s (u t)) ∧
    ∀ t : ℝ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ t' : ℝ, |t' - t| < δ → sobolevNorm 3 s (fun x => u t' x - u t x) < ε

def IsContinuousInSobolevOn (d : ℕ) (s : ℝ) (I : Set ℝ) (u : ℝ → (Fin d → ℝ) → ℝ) : Prop :=
  (∀ t ∈ I, InPeriodicSobolev d s (u t)) ∧
    ∀ t ∈ I, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ t' ∈ I, |t' - t| < δ → sobolevNorm d s (fun x => u t' x - u t x) < ε

def IsHolderPeriodic (d : ℕ) (η : ℝ) (v : (Fin d → ℝ) → ℝ) : Prop :=
  IsPeriodic d v ∧ Continuous v ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x y : Fin d → ℝ,
      |v x - v y| ≤ C * Real.sqrt (∑ j : Fin d, (x j - y j) ^ 2) ^ η

noncomputable def holderNorm (d : ℕ) (η : ℝ) (v : (Fin d → ℝ) → ℝ) : ℝ :=
  sSup (Set.range (fun x : Fin d → ℝ => |v x|)) +
    sSup { q : ℝ | ∃ x y : Fin d → ℝ, x ≠ y ∧
      q = |v x - v y| / Real.sqrt (∑ j : Fin d, (x j - y j) ^ 2) ^ η }

def IsSubGaussian (θ : MeasureTheory.Measure ℝ) : Prop :=
  MeasureTheory.IsProbabilityMeasure θ ∧
    ∃ c : ℝ, 0 < c ∧ ∀ γ : ℝ,
      MeasureTheory.Integrable (fun x : ℝ => Real.exp (γ * x)) θ ∧
        (∫ x : ℝ, Real.exp (γ * x) ∂θ) ≤ Real.exp (c * γ ^ 2)

def IsCenteredFiniteMoment (p : ℝ) (θ : MeasureTheory.Measure ℝ) : Prop :=
  MeasureTheory.IsProbabilityMeasure θ ∧
    MeasureTheory.Integrable id θ ∧
    (∫ x : ℝ, x ∂θ) = 0 ∧
    MeasureTheory.Integrable (fun x : ℝ => |x| ^ p) θ

def IsCenteredFiniteVariance (θ : MeasureTheory.Measure ℝ) : Prop :=
  MeasureTheory.IsProbabilityMeasure θ ∧
    MeasureTheory.Integrable id θ ∧
    (∫ x : ℝ, x ∂θ) = 0 ∧
    MeasureTheory.Integrable (fun x : ℝ => x ^ 2) θ

noncomputable def studentT3Law : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.withDensity
    (fun x : ℝ => ENNReal.ofReal (2 / (Real.pi * (1 + x ^ 2) ^ 2)))

noncomputable def paretoLaw (p : ℝ) : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.withDensity
    (fun x : ℝ => if 1 ≤ |x| then ENNReal.ofReal (p / 2 * |x| ^ (-(1 + p))) else 0)

noncomputable def criticalMoment (d : ℕ) (α s : ℝ) : ℝ :=
  (d : ℝ) / (α - s)

def InPositiveHalfLattice {d : ℕ} (n : Fin d → ℤ) : Prop :=
  ∃ i : Fin d, 0 < n i ∧ ∀ j : Fin d, j < i → n j = 0

def hermitianCoord {d : ℕ} {Ω : Type} (g h : Ω → (Fin d → ℤ) → ℂ) :
    (Bool ⊕ ({ n : Fin d → ℤ // InPositiveHalfLattice n } × Fin 4)) → Ω → ℝ
  | Sum.inl false => fun ω => (g ω 0).re
  | Sum.inl true => fun ω => (h ω 0).re
  | Sum.inr (n, ⟨0, _⟩) => fun ω => (g ω n.1).re
  | Sum.inr (n, ⟨1, _⟩) => fun ω => (g ω n.1).im
  | Sum.inr (n, ⟨2, _⟩) => fun ω => (h ω n.1).re
  | Sum.inr (n, ⟨_ + 3, _⟩) => fun ω => (h ω n.1).im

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

noncomputable def euclideanModes (d N : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(N : ℤ)) (N : ℤ))).filter
    (fun n => (∑ j : Fin d, n j ^ 2) ≤ (N : ℤ) ^ 2)

noncomputable def truncatedInitialDisp {d : ℕ} (g : (Fin d → ℤ) → ℂ)
    (α : ℝ) (N : ℕ) (x : Fin d → ℝ) : ℝ :=
  ∑ n ∈ euclideanModes d N,
    ((g n / ((japaneseBracket n ^ α : ℝ) : ℂ)) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ∑ j : Fin d, (n j : ℂ) * (x j : ℂ))).re

noncomputable def truncatedInitialVel {d : ℕ} (h : (Fin d → ℤ) → ℂ)
    (α β : ℝ) (N : ℕ) (x : Fin d → ℝ) : ℝ :=
  ∑ n ∈ euclideanModes d N,
    ((h n / ((japaneseBracket n ^ (α - β) : ℝ) : ℂ)) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ∑ j : Fin d, (n j : ℂ) * (x j : ℂ))).re

noncomputable def truncatedFractionalFreeWave {d : ℕ} (g h : (Fin d → ℤ) → ℂ)
    (α β : ℝ) (N : ℕ) (t : ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ n ∈ euclideanModes d N,
    let ωn : ℝ := fractionalFreq β n
    let sinKer : ℝ := if n = 0 then t else Real.sin (ωn * t) / ωn
    (((Real.cos (ωn * t) : ℂ) * (g n / ((japaneseBracket n ^ α : ℝ) : ℂ)) +
      (sinKer : ℂ) * (h n / ((japaneseBracket n ^ (α - β) : ℝ) : ℂ))) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ∑ j : Fin d, (n j : ℂ) * (x j : ℂ))).re

noncomputable def truncatedLinearWave (g h : (Fin 3 → ℤ) → ℂ)
    (α : ℝ) (N : ℕ) (t : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  ∑ n ∈ euclideanModes 3 N,
    let freq : ℝ := 2 * Real.pi * Real.sqrt (∑ j : Fin 3, (n j : ℝ) ^ 2)
    let sinKer : ℝ := if n = 0 then t else Real.sin (freq * t) / freq
    (((Real.cos (freq * t) : ℂ) * (g n / ((japaneseBracket n ^ α : ℝ) : ℂ)) +
      (sinKer : ℂ) * (h n / ((japaneseBracket n ^ (α - 1) : ℝ) : ℂ))) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ∑ j : Fin 3, (n j : ℂ) * (x j : ℂ))).re

noncomputable def truncatedRandomizedFreeWave {d : ℕ} (c₀ c₁ : (Fin d → ℤ) → ℂ)
    (g h : (Fin d → ℤ) → ℂ) (β : ℝ) (N : ℕ) (t : ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ n ∈ euclideanModes d N,
    let ωn : ℝ := fractionalFreq β n
    let sinKer : ℝ := if n = 0 then t else Real.sin (ωn * t) / ωn
    let gMod : ℂ := ⟨(g n).re * (c₀ n).re, (g n).im * (c₀ n).im⟩
    let hMod : ℂ := ⟨(h n).re * (c₁ n).re, (h n).im * (c₁ n).im⟩
    (((Real.cos (ωn * t) : ℂ) * gMod + (sinKer : ℂ) * hMod) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ∑ j : Fin d, (n j : ℂ) * (x j : ℂ))).re

noncomputable def waveBox (u : ℝ → (Fin 3 → ℝ) → ℝ) (t : ℝ) (x : Fin 3 → ℝ) : ℝ :=
  deriv (fun s => deriv (fun r => u r x) s) t -
    ∑ j : Fin 3, deriv (fun s => deriv (fun r => u t (Function.update x j r)) s) (x j)

def IsSmoothCubicWaveSolution (u : ℝ → (Fin 3 → ℝ) → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry u) ∧
    (∀ t : ℝ, IsPeriodic 3 (u t)) ∧
    ∀ t : ℝ, ∀ x : Fin 3 → ℝ, waveBox u t x + u t x ^ 3 = 0

def IsSmoothCompactTest (φ : ℝ → (Fin 3 → ℝ) → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry φ) ∧
    (∀ t : ℝ, IsPeriodic 3 (φ t)) ∧
    ∃ T : ℝ, 0 < T ∧ ∀ t : ℝ, ∀ x : Fin 3 → ℝ, T < |t| → φ t x = 0

def IsDistributionalCubicWaveSolution (u : ℝ → (Fin 3 → ℝ) → ℝ) : Prop :=
  (∀ t : ℝ, IsPeriodic 3 (u t)) ∧
    (∀ T : ℝ, 0 < T →
      MeasureTheory.IntegrableOn (Function.uncurry u) (Set.Icc (-T) T ×ˢ UnitCube 3) ∧
      MeasureTheory.IntegrableOn (fun p : ℝ × (Fin 3 → ℝ) => u p.1 p.2 ^ 3)
        (Set.Icc (-T) T ×ˢ UnitCube 3)) ∧
    ∀ φ : ℝ → (Fin 3 → ℝ) → ℝ, IsSmoothCompactTest φ →
      (∫ t : ℝ, ∫ x in UnitCube 3, (u t x * waveBox φ t x + u t x ^ 3 * φ t x)) = 0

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

noncomputable def fractionalLaplacian1D (β : ℝ) (v : (Fin 1 → ℝ) → ℝ) (x : Fin 1 → ℝ) : ℝ :=
  ∑' n : Fin 1 → ℤ,
    ((fractionalFreq (2 * β) n : ℂ) * fourierCoeff v n *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n 0 : ℂ) * (x 0 : ℂ))).re

noncomputable def fractionalSinePropagator (β t : ℝ) (F : (Fin 1 → ℝ) → ℝ)
    (x : Fin 1 → ℝ) : ℝ :=
  ∑' n : Fin 1 → ℤ,
    let ωn : ℝ := fractionalFreq β n
    let sinKer : ℝ := if n = 0 then t else Real.sin (ωn * t) / ωn
    ((sinKer : ℂ) * fourierCoeff F n *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (n 0 : ℂ) * (x 0 : ℂ))).re

def IsSmoothFractionalWaveOn (β T : ℝ) (u : ℝ → (Fin 1 → ℝ) → ℝ) : Prop :=
  ContDiffOn ℝ (⊤ : ℕ∞) (Function.uncurry u) (Set.Ioo (-T) T ×ˢ Set.univ) ∧
    ContinuousOn (Function.uncurry u) (Set.Icc (-T) T ×ˢ Set.univ) ∧
    (∀ t ∈ Set.Icc (-T) T, IsPeriodic 1 (u t) ∧ ContDiff ℝ (⊤ : ℕ∞) (u t)) ∧
    (∀ x : Fin 1 → ℝ, ContDiffOn ℝ 2 (fun t => u t x) (Set.Icc (-T) T)) ∧
    ∀ t ∈ Set.Ioo (-T) T, ∀ x : Fin 1 → ℝ,
      deriv (fun s => deriv (fun r => u r x) s) t + fractionalLaplacian1D β (u t) x +
        u t x ^ 3 = 0

def IsSmoothFractionalWaveGlobal (β : ℝ) (u : ℝ → (Fin 1 → ℝ) → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry u) ∧
    (∀ t : ℝ, IsPeriodic 1 (u t)) ∧
    ∀ t : ℝ, ∀ x : Fin 1 → ℝ,
      deriv (fun s => deriv (fun r => u r x) s) t + fractionalLaplacian1D β (u t) x +
        u t x ^ 3 = 0

def IsSmoothCompactTest1DOn (T : ℝ) (φ : ℝ → (Fin 1 → ℝ) → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry φ) ∧
    (∀ t : ℝ, IsPeriodic 1 (φ t)) ∧
    ∃ T₀ : ℝ, 0 < T₀ ∧ T₀ < T ∧ ∀ t : ℝ, ∀ x : Fin 1 → ℝ, T₀ < |t| → φ t x = 0

def IsDistributionalFractionalWaveOn (β T : ℝ) (u : ℝ → (Fin 1 → ℝ) → ℝ) : Prop :=
  (∀ t ∈ Set.Icc (-T) T, IsPeriodic 1 (u t)) ∧
    MeasureTheory.IntegrableOn (Function.uncurry u) (Set.Icc (-T) T ×ˢ UnitCube 1) ∧
    MeasureTheory.IntegrableOn (fun p : ℝ × (Fin 1 → ℝ) => u p.1 p.2 ^ 3)
      (Set.Icc (-T) T ×ˢ UnitCube 1) ∧
    ∀ φ : ℝ → (Fin 1 → ℝ) → ℝ, IsSmoothCompactTest1DOn T φ →
      (∫ t : ℝ, ∫ x in UnitCube 1,
        (u t x * (deriv (fun s => deriv (fun r => φ r x) s) t +
          fractionalLaplacian1D β (φ t) x) + u t x ^ 3 * φ t x)) = 0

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

theorem studentT3Law_properties :
    IsCenteredFiniteVariance studentT3Law ∧
      (∫ x : ℝ, x ^ 2 ∂studentT3Law) = 1 ∧
      ¬ IsSubGaussian studentT3Law ∧
      ∀ p : ℝ, 0 ≤ p →
        (MeasureTheory.Integrable (fun x : ℝ => |x| ^ p) studentT3Law ↔ p < 3) := by
  sorry

theorem paretoLaw_properties (p : ℝ) (hp : 1 < p) :
    MeasureTheory.IsProbabilityMeasure (paretoLaw p) ∧
      (∀ x : ℝ, 1 ≤ x →
        paretoLaw p { y : ℝ | x ≤ |y| } = ENNReal.ofReal (x ^ (-p))) ∧
      (∀ q : ℝ, 0 ≤ q →
        (MeasureTheory.Integrable (fun y : ℝ => |y| ^ q) (paretoLaw p) ↔ q < p)) ∧
      (∀ q : ℝ, 1 ≤ q → (IsCenteredFiniteMoment q (paretoLaw p) ↔ q < p)) ∧
      (IsCenteredFiniteVariance (paretoLaw p) ↔ 2 < p) := by
  sorry

theorem exists_hermitianIIDRandomData (d : ℕ) (θ : MeasureTheory.Measure ℝ)
    (hθ : MeasureTheory.IsProbabilityMeasure θ) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (μ : MeasureTheory.Measure Ω)
      (g h : Ω → (Fin d → ℤ) → ℂ),
      @IsHermitianIIDRandomData d Ω mΩ μ θ g h := by
  sorry

theorem holder_embeds_sobolev (d : ℕ) (hd : 1 ≤ d) (s η : ℝ)
    (hs : 0 < s) (hsη : s < η) (hη : η ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : (Fin d → ℝ) → ℝ, IsHolderPeriodic d η v →
      InPeriodicSobolev d s v ∧ sobolevNorm d s v ≤ C * holderNorm d η v := by
  sorry

theorem periodic_sobolev_L6_all_dim (d : ℕ) (hd : 1 ≤ d) (β : ℝ)
    (hβ : (d : ℝ) / 3 ≤ β) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : (Fin d → ℝ) → ℝ, InPeriodicSobolev d β v →
      MeasureTheory.MemLp v 6 (MeasureTheory.volume.restrict (UnitCube d)) ∧
        (∫ x in UnitCube d, v x ^ 6) ^ ((1 : ℝ) / 6) ≤ C * sobolevNorm d β v := by
  sorry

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
  sorry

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
  sorry

theorem criticalMoment_pareto_divergence (d : ℕ) (hd : 1 ≤ d) (α s : ℝ) (hα : (d : ℝ) / 2 < α) (hs0
 : 0 < s) (hs : s < α - (d : ℝ) / 2) (hαs : α - s < (d : ℝ)) (Ω : Type) [MeasurableSpace Ω] (μ :
 MeasureTheory.Measure Ω) (g h : Ω → (Fin d → ℤ) → ℂ) (hdata : IsHermitianIIDRandomData μ (paretoLaw
 (criticalMoment d α s)) g h) : 1 < criticalMoment d α s ∧ criticalMoment d α s < 2 ∧ (∀ q : ℝ, 1 ≤
 q → q < criticalMoment d α s → IsCenteredFiniteMoment q (paretoLaw (criticalMoment d α s))) ∧ ∃ E :
 Set Ω, MeasurableSet E ∧ μ Eᶜ = 0 ∧ ∀ ω ∈ E, ∀ M : ℝ, 0 < M → ∀ N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧ 1 ≤ N ∧ M
 < sobolevNorm d s (fun x => truncatedInitialDisp (g ω) α N x - truncatedInitialDisp (g ω) α (N - 1)
 x) ∧ M < sobolevNorm d s (truncatedInitialDisp (g ω) α N) := by
  sorry

theorem noncentered_L3_blowup_three_dim (θ : MeasureTheory.Measure ℝ) (hprob :
 MeasureTheory.IsProbabilityMeasure θ) (hsq : MeasureTheory.Integrable (fun x : ℝ => x ^ 2) θ)
 (hmean : (∫ x : ℝ, x ∂θ) ≠ 0) (α : ℝ) (hα1 : 3 / 2 < α) (hα2 : α < 2) (Ω : Type) [MeasurableSpace
 Ω] (μ : MeasureTheory.Measure Ω) (g h : Ω → (Fin 3 → ℤ) → ℂ) (hdata : IsHermitianIIDRandomData μ θ
 g h) : ∃ E : Set Ω, MeasurableSet E ∧ μ Eᶜ = 0 ∧ ∀ ω ∈ E, ∀ M : ℝ, 0 < M → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤
 N → M < (∫ x in UnitCube 3, |truncatedInitialDisp (g ω) α N x| ^ 3) ^ ((1 : ℝ) / 3) := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
            holderNorm 1 η (fractionalSinePropagator β t F) ≤ C * |t| * holderNorm 1 η F := by
  sorry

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
            ∀ᵐ x ∂MeasureTheory.volume.restrict (UnitCube 1), u' t x = uLin t x + w t x := by
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

end Arxiv260405938

end
