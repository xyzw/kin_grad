module

public import Kin.Potential
public import Kin.Variational

/-! # From the local pressure expansion to the trace estimate

The diagonal coefficients are those of Proposition 2.3 applied to the free pressure.
Lemma 2.5 gives their cell integrals after periodic integration by parts.
The trace estimate in Step 3 then follows from Theorem 2.6 on this
probability space.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal
namespace Kin

/-- Order-two local pressure coefficient before integration by parts. -/
def localPressure₂ (u : Field) (x : Torus) : ℝ :=
  let r := freeDensity (u x)
  Coeff.p2 r (u x) * laplacian u x / 6 + Coeff.p3 r (u x) * gradSq u x / 12

/-- Order-four local pressure coefficient before integration by parts. -/
def localPressure₄ (u : Field) (x : Torus) : ℝ :=
  let r := freeDensity (u x)
  let l := laplacian u x
  let g := gradSq u x
  let hess := fun i j : Fin 3 => partialD i (partialD j u) x
  let hessSq := ∑ i, ∑ j, (hess i j)^2
  let gradLap := ∑ i, partialD i u x * partialD i (laplacian u) x
  let gradHessGrad := ∑ i, ∑ j, partialD i u x * hess i j * partialD j u x
  Coeff.p3 r (u x) * laplacian (laplacian u) x / 60 +
    Coeff.p4 r (u x) * (l^2/72 + hessSq/90 + gradLap/30) +
    Coeff.p5 r (u x) * (g*l/72 + gradHessGrad/60) + Coeff.p6 r (u x) * g^2/288

/-- Spectral resolution of the periodic Bloch fibers of −h²Δ−u. Testing
the eigenvalue equation against each Fourier mode k gives the kinetic
multiplier h²|2π(k+q)|². Continuous representatives fix the pointwise
values of the eigenfunctions in the kernel diagonal. -/
structure PressureEigenfamily (h : ℝ) (u : Field) where
  eigenvalue : Momentum → ℕ → ℝ
  orbital : Momentum → ℕ → Torus → ℂ
  measurableEigenvalue : ∀ j, Measurable (fun q => eigenvalue q j)
  measurableOrbital : ∀ j,
    Measurable (fun z : Momentum × Torus => orbital z.1 j z.2)
  continuousFiber : ∀ᵐ q ∂zoneMeasure, ∀ j, Continuous (orbital q j)
  squareIntegrable : ∀ᵐ q ∂zoneMeasure, ∀ j, MemLp (orbital q j) 2 cellMeasure
  orthonormal : ∀ᵐ q ∂zoneMeasure, ∀ i j,
    (∫ x, star (orbital q i x) * orbital q j x ∂cellMeasure) = if i = j then 1 else 0
  complete : ∀ᵐ q ∂zoneMeasure, ∀ f : Torus → ℂ, MemLp f 2 cellMeasure →
    (∀ j, (∫ x, star (orbital q j x) * f x ∂cellMeasure) = 0) → f =ᵐ[cellMeasure] 0
  eigenEquation : ∀ᵐ q ∂zoneMeasure, ∀ j (k : Mode),
    (h^2 * blochMomentumSq q k) • UnitAddTorus.mFourierCoeff (orbital q j) k -
      UnitAddTorus.mFourierCoeff (fun x => (u x : ℂ) * orbital q j x) k =
      eigenvalue q j • UnitAddTorus.mFourierCoeff (orbital q j) k

/-- Trace per cell of the normalized negative part, summed over Bloch bands. -/
def spectralPressureTrace {h : ℝ} {u : Field} (S : PressureEigenfamily h u) : ℝ≥0∞ :=
  ENNReal.ofReal (h^3) * ∫⁻ q, ∑' j, ENNReal.ofReal (max (-(S.eigenvalue q j)) 0) ∂zoneMeasure

/-- Normalized diagonal of the negative part, prior to conversion to a real
number. Nonnegative extended reals retain information about convergence. -/
def spectralPressureMass {h : ℝ} {u : Field} (S : PressureEigenfamily h u)
    (x : Torus) : ℝ≥0∞ :=
  ENNReal.ofReal (h^3) * ∫⁻ q, ∑' j,
    ENNReal.ofReal (max (-(S.eigenvalue q j)) 0 * ‖S.orbital q j x‖^2) ∂zoneMeasure

def spectralPressureDiagonal {h : ℝ} {u : Field} (S : PressureEigenfamily h u) : Field :=
  fun x => (spectralPressureMass S x).toReal

/-- Spectral trace identities and the local pressure assertion of Theorem
2.6. The trace and every pointwise diagonal are finite. -/
structure DiagonalPressureEstimate (P h : ℝ) (u : Field) where
  spectrum : PressureEigenfamily h u
  trace_finite : spectralPressureTrace spectrum ≠ ⊤
  diagonal_finite : ∀ x, spectralPressureMass spectrum x ≠ ⊤
  integrable : Integrable (spectralPressureDiagonal spectrum) cellMeasure
  trace_integral : cellIntegral (spectralPressureDiagonal spectrum) =
    (spectralPressureTrace spectrum).toReal
  trace_variational : (spectralPressureTrace spectrum).toReal = pressure h u
  local_bound : ∀ x, |spectralPressureDiagonal spectrum x -
    (Coeff.freePressure (u x) + h^2 * localPressure₂ u x +
      h^4 * localPressure₄ u x)| ≤ P * h^6

/-- Theorem 2.6 and the coefficient identities of Lemma 2.5.
The zeroth coefficient is the free pressure itself. -/
structure LocalPressureInput (P h : ℝ) (u : Field) : Prop where
  zeroth_integrable : Integrable (fun x => Coeff.freePressure (u x)) cellMeasure
  second_integrable : Integrable (localPressure₂ u) cellMeasure
  fourth_integrable : Integrable (localPressure₄ u) cellMeasure
  second_integral : cellIntegral (localPressure₂ u) = pressure₂ u
  fourth_integral : cellIntegral (localPressure₄ u) = pressure₄ u
  diagonal : Nonempty (DiagonalPressureEstimate P h u)

/-- Integrated fourth-order pressure expansion from Theorem 2.6. -/
def SharpPressureBound (P h : ℝ) (u : Field) : Prop :=
  |pressure h u - (cellIntegral (fun x => Coeff.freePressure (u x)) +
     h^2 * pressure₂ u + h^4 * pressure₄ u)| ≤ P * h^6

/-- The probability normalization of each circle gives the full cell mass one. -/
theorem cellMeasure_probability : IsProbabilityMeasure cellMeasure := by
  unfold cellMeasure
  infer_instance

/-- Integrating the pointwise remainder on one cell preserves its constant. -/
theorem LocalPressureInput.integrated {P h : ℝ} {u : Field} (L : LocalPressureInput P h u) :
    SharpPressureBound P h u := by
  obtain ⟨D⟩ := L.diagonal
  let p := spectralPressureDiagonal D.spectrum
  have hp : Integrable p cellMeasure := D.integrable
  have htrace : cellIntegral p = pressure h u := D.trace_integral.trans D.trace_variational
  let : IsProbabilityMeasure cellMeasure := cellMeasure_probability
  let e : Field := fun x => p x - (Coeff.freePressure (u x) +
    h^2 * localPressure₂ u x + h^4 * localPressure₄ u x)
  have he : |cellIntegral e| ≤ P * h^6 := by
    have hbound : ∀ᵐ x ∂cellMeasure, ‖e x‖ ≤ P * h^6 :=
      ae_of_all _ (fun x => by simpa only [Real.norm_eq_abs] using D.local_bound x)
    simpa only [cellIntegral, Real.norm_eq_abs, probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const hbound)
  have h₂ := L.second_integrable.const_mul (h^2)
  have h₄ := L.fourth_integrable.const_mul (h^4)
  have h₀₂ : Integrable (fun x => Coeff.freePressure (u x) + h^2 * localPressure₂ u x) cellMeasure :=
    L.zeroth_integrable.add h₂
  have hsplit : cellIntegral e = pressure h u -
      (cellIntegral (fun x => Coeff.freePressure (u x)) + h^2 * pressure₂ u + h^4 * pressure₄ u) := by
    rw [← htrace, ← L.second_integral, ← L.fourth_integral]
    unfold cellIntegral
    exact calc
      _ = _ := integral_sub hp (h₀₂.add h₄)
      _ = _ := by
        simp only [Pi.add_apply]
        rw [integral_add h₀₂ h₄, integral_add L.zeroth_integrable h₂,
          integral_const_mul, integral_const_mul]
  unfold SharpPressureBound
  rwa [← hsplit]

end Kin
