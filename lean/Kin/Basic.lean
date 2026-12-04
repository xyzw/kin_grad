module

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Periodic densities and the constrained search

We use the probability Haar measure on the unit three-torus. A mixed state is
described by its occupied Bloch orbitals, with dimensionless quasi-momentum
`q` in the unit Brillouin zone. Thus the physical momentum of a Fourier
mode `k` is `2π(k+q)`. This is the Bloch--Floquet representation of (1). -/

@[expose] public section

noncomputable section

open scoped ContDiff

open MeasureTheory
open scoped ENNReal FourierTransform

namespace Kin

abbrev Torus := UnitAddTorus (Fin 3)
abbrev Field := Torus → ℝ
abbrev Mode := Fin 3 → ℤ
abbrev Momentum := Fin 3 → ℝ

def cellMeasure : Measure Torus := Measure.pi fun _ => AddCircle.haarAddCircle

def cellIntegral (f : Field) : ℝ := ∫ x, f x ∂cellMeasure

def liftPoint (x : Momentum) : Torus := fun i => (x i : UnitAddCircle)

def liftField (f : Field) (x : Momentum) : ℝ := f (liftPoint x)

def Smooth (f : Field) : Prop := ContDiff ℝ ∞ (liftField f)

/-- Coordinate derivatives on periodic representatives. Under the hypotheses
of Theorem 1.1 Sobolev embedding identifies these with the weak derivatives. -/
def partialD (i : Fin 3) (f : Field) (x : Torus) : ℝ :=
  deriv (fun t : ℝ => f (x + Pi.single i (t : UnitAddCircle))) 0

def gradSq (f : Field) (x : Torus) : ℝ := ∑ i, (partialD i f x)^2

def laplacian (f : Field) (x : Torus) : ℝ := ∑ i, partialD i (partialD i f) x

def fourierCoeff (f : Field) (k : Mode) : ℂ :=
  UnitAddTorus.mFourierCoeff (fun x => (f x : ℂ)) k

def frequencySq (k : Mode) : ℝ := ∑ i, (2 * Real.pi * (k i : ℝ))^2

/-- A continuous representative in the closed H^s ball. The summability
clause excludes the default value of Lean's totalized infinite sum. -/
def InSobolevBall (s R : ℝ) (f : Field) : Prop :=
  let weights := fun k : Mode => (1 + frequencySq k)^s * ‖fourierCoeff f k‖^2
  Continuous f ∧ Summable weights ∧ Real.sqrt (∑' k, weights k) ≤ R

def profile (ρ₀ θ h : ℝ) (σ : Field) : Field := fun x => ρ₀ + h^θ * σ x

/-- Normalized quasi-momentum measure, after dividing the paper's q by 2π. -/
def zoneMeasure : Measure Momentum :=
  volume.restrict (Set.pi Set.univ (fun _ => Set.Ico (-(1/2 : ℝ)) (1/2 : ℝ)))

def blochMomentumSq (q : Momentum) (k : Mode) : ℝ :=
  ∑ i, (2 * Real.pi * ((k i : ℝ) + q i))^2

/-- Spectral data in the Bloch fibers. Indices with zero occupation can be
used to complete the orthonormal family. -/
structure BlochOrbitals where
  occupation : Momentum → ℕ → ℝ
  orbital : Momentum → ℕ → Torus → ℂ

namespace BlochOrbitals

def particleNumber (b : BlochOrbitals) : ℝ≥0∞ :=
  ∫⁻ q, ∑' j, ENNReal.ofReal (b.occupation q j) ∂zoneMeasure

def kineticTrace (b : BlochOrbitals) : ℝ≥0∞ :=
  ∫⁻ q, ∑' j, ENNReal.ofReal (b.occupation q j) *
    ∑' k : Mode, ENNReal.ofReal (blochMomentumSq q k *
      ‖UnitAddTorus.mFourierCoeff (b.orbital q j) k‖^2) ∂zoneMeasure

end BlochOrbitals

/-- Fiberwise diagonalization of a locally trace-class periodic positive
contraction with finite kinetic trace per cell. -/
structure BlochState extends BlochOrbitals where
  measurableOccupation : ∀ j, AEMeasurable (fun q => occupation q j) zoneMeasure
  measurableOrbital : ∀ j, AEStronglyMeasurable
    (fun p : Momentum × Torus => orbital p.1 j p.2) (zoneMeasure.prod cellMeasure)
  pauli : ∀ᵐ q ∂zoneMeasure, ∀ j, occupation q j ∈ Set.Icc (0 : ℝ) 1
  squareIntegrable : ∀ᵐ q ∂zoneMeasure, ∀ j, MemLp (orbital q j) 2 cellMeasure
  orthonormal : ∀ᵐ q ∂zoneMeasure, ∀ i j,
    (∫ x, star (orbital q i x) * orbital q j x ∂cellMeasure) = if i = j then 1 else 0
  finiteMass : toBlochOrbitals.particleNumber ≠ ⊤
  finiteKinetic : toBlochOrbitals.kineticTrace ≠ ⊤

def stateDensity (γ : BlochState) : Field := fun x =>
  (∫⁻ q, ∑' j, ENNReal.ofReal (γ.occupation q j * ‖γ.orbital q j x‖^2) ∂zoneMeasure).toReal

def stateKinetic (γ : BlochState) : ℝ := γ.kineticTrace.toReal

theorem stateKinetic_nonneg (γ : BlochState) : 0 ≤ stateKinetic γ := ENNReal.toReal_nonneg

/-- Equation (1), with the density constraint imposed almost everywhere. -/
def kineticEnergy (ρ : Field) : ℝ :=
  sInf {t | ∃ γ : BlochState, stateDensity γ =ᵐ[cellMeasure] ρ ∧ stateKinetic γ = t}

def scaledKinetic (h : ℝ) (ρ : Field) : ℝ :=
  h^5 * kineticEnergy (fun x => (h⁻¹)^3 * ρ x)

end Kin
