module

public import Kin.SharpPressure
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # The polynomial class and the two local spectral observables

Quasi-momenta and Bloch functions use the conventions of `Kin.Basic`. Both
observables use the same local spectral measure, including at a possible atom
at the Fermi energy. The projector occupies the strict negative half-line. -/

@[expose] public section
noncomputable section

open scoped ContDiff

open MeasureTheory Set
open scoped ENNReal
namespace Kin

/-- Fixed data of the Fourier-polynomial class in Theorem 2.6. -/
structure PolynomialRegime where
  background : ℝ
  θ : ℝ
  δ : ℝ
  M : ℝ
  background_pos : 0 < background
  theta_pos : 0 < θ
  theta_lt : θ < 1 / 2
  delta_lower : (3 - θ) * θ / 12 < δ
  delta_upper : δ < θ / 4
  radius_pos : 0 < M

theorem PolynomialRegime.delta_pos (g : PolynomialRegime) : 0 < g.δ := by
  have ht : 0 < 3 - g.θ := by linarith [g.theta_lt]
  exact lt_trans (div_pos (mul_pos ht g.theta_pos) (by norm_num)) g.delta_lower

/-- The factor 2π converts from integer Fourier indices to `frequencySq`. -/
def PolynomialRegime.contains (g : PolynomialRegime) (h : ℝ) (u : Field) : Prop :=
  ∃ w : Field, u = profile g.background g.θ h w ∧ Smooth w ∧
    InSobolevBall (12/g.θ) g.M w ∧
    ∀ k, (2 * Real.pi * h^(-g.δ))^2 < frequencySq k → fourierCoeff w k = 0

def PolynomialRegime.rescaled (g : PolynomialRegime) (h : ℝ) : ℝ := h^(1-g.δ)

theorem PolynomialRegime.scale_bounds (g : PolynomialRegime) {h : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) :
    0 < g.rescaled h ∧ g.rescaled h ≤ 1 ∧ h ≤ g.rescaled h ∧ (g.rescaled h)^8 ≤ h^6 := by
  have hd : g.δ < 1/4 := by linarith [g.delta_upper, g.theta_lt]
  have he : 0 ≤ 1-g.δ := by linarith
  refine ⟨Real.rpow_pos_of_pos hh _, Real.rpow_le_one hh.le hh₁ he, ?_, ?_⟩
  · unfold rescaled
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hh hh₁ (show 1-g.δ ≤ 1 by linarith [g.delta_pos])
  · unfold rescaled
    rw [← Real.rpow_mul_natCast hh.le, ← Real.rpow_natCast h 6]
    exact Real.rpow_le_rpow_of_exponent_ge hh hh₁ (by push_cast; linarith)

/-- The normalized spectral measure is the sum of the pushforwards under the
band energies of h³ |ψ_j(q,x)|² dq. -/
def localSpectralMeasure {h : ℝ} {u : Field} (S : PressureEigenfamily h u) (x : Torus) :
    Measure ℝ :=
  ENNReal.ofReal (h^3) • Measure.sum fun j => Measure.map (fun q => S.eigenvalue q j)
    (zoneMeasure.withDensity fun q => ENNReal.ofReal (‖S.orbital q j x‖^2))

inductive SpectralObservable | density | pressure
  deriving DecidableEq

namespace SpectralObservable

def weight : SpectralObservable → ℝ → ℝ
  | density, _ => 1
  | pressure, E => -E

def sharpTest (o : SpectralObservable) (E : ℝ) : ℝ := if E < 0 then o.weight E else 0

end SpectralObservable

/-- Occupied projector diagonal, as the mass of its strict spectral interval. -/
def spectralDensityDiagonal {h : ℝ} {u : Field} (S : PressureEigenfamily h u) (x : Torus) : ℝ :=
  (localSpectralMeasure S x).real (Iio 0)

def spectralDiagonal {h : ℝ} {u : Field} (S : PressureEigenfamily h u) :
    SpectralObservable → Field
  | .density => spectralDensityDiagonal S
  | .pressure => spectralPressureDiagonal S

def heatSecond (u : Field) (x : Torus) (a b : ℝ) : ℝ :=
  a * laplacian u x / 6 + b * gradSq u x / 12

def heatFourth (u : Field) (x : Torus) (a b c d : ℝ) : ℝ :=
  let l := laplacian u x
  let g := gradSq u x
  let hess := fun i j : Fin 3 => partialD i (partialD j u) x
  let hessSq := ∑ i, ∑ j, (hess i j)^2
  let gradLap := ∑ i, partialD i u x * partialD i (laplacian u) x
  let gradHessGrad := ∑ i, ∑ j, partialD i u x * hess i j * partialD j u x
  a * laplacian (laplacian u) x / 60 + b * (l^2/72 + hessSq/90 + gradLap/30) +
    c * (g*l/72 + gradHessGrad/60) + d * g^2/288

def localDensity₂ (u : Field) (x : Torus) : ℝ :=
  let v := u x
  let r := freeDensity v
  heatSecond u x (Coeff.p3 r v) (Coeff.p4 r v)

def localDensity₄ (u : Field) (x : Torus) : ℝ :=
  let v := u x
  let r := freeDensity v
  heatFourth u x (Coeff.p4 r v) (Coeff.p5 r v) (Coeff.p6 r v)
    (315 * r / (64 * v^6))

/-- The coefficients at degrees zero, two and four. -/
def spectralPolynomial (o : SpectralObservable) (h : ℝ) (u : Field) (x : Torus) : ℝ :=
  match o with
  | .density => freeDensity (u x) + h^2 * localDensity₂ u x + h^4 * localDensity₄ u x
  | .pressure => Coeff.freePressure (u x) + h^2 * localPressure₂ u x + h^4 * localPressure₄ u x

/-- On the regular energy shell the distribution coefficients ν₀,ν₂,ν₄
are ordinary functions. Each derivative in a heat coefficient acts on
ν₀(E) = p''(E+u(x)). -/
def shellPolynomial (h : ℝ) (u : Field) (x : Torus) (E : ℝ) : ℝ :=
  let d := fun n : ℕ => iteratedDeriv n Coeff.freePressure (E + u x)
  d 2 + h^2 * heatSecond u x (d 4) (d 5) +
    h^4 * heatFourth u x (d 5) (d 6) (d 7) (d 8)

/-- An energy cutoff supported strictly inside a fixed regular energy window. -/
structure EnergyWindow (g : PolynomialRegime) where
  width : ℝ
  width_pos : 0 < width
  below_turning : width < g.background / 4
  η : ℝ → ℝ
  smooth : ContDiff ℝ ∞ η
  nonnegative : ∀ E, 0 ≤ η E
  bounded : ∀ E, η E ≤ 1
  plateau : ∀ E, |E| ≤ width / 4 → η E = 1
  support : ∀ E, width / 2 < |E| → η E = 0

def EnergyWindow.localized {g : PolynomialRegime} (W : EnergyWindow g) (μ : Measure ℝ) :
    Measure ℝ := μ.withDensity fun E => ENNReal.ofReal (W.η E)

def EnergyWindow.awayTest {g : PolynomialRegime} (W : EnergyWindow g) (o : SpectralObservable)
    (E : ℝ) : ℝ := (1 - W.η E) * o.sharpTest E

def EnergyWindow.away {g : PolynomialRegime} (W : EnergyWindow g) (o : SpectralObservable)
    (μ : Measure ℝ) : ℝ := ∫ E, W.awayTest o E ∂μ

/-- Normalized Fourier transform of the cut-off spectral measure at time τ
in the dilated variables, for either observable. -/
def spectralSignal (p : ℝ) (μ : Measure ℝ) (o : SpectralObservable) (τ : ℝ) : ℂ :=
  ∫ E, (o.weight E : ℂ) * Complex.exp (-(τ * E / p : ℝ) * Complex.I) ∂μ

/-- Test the local spectral measure against a nonnegative Borel function.
This identity also applies to discontinuous tests. -/
theorem localSpectral_lintegral {h : ℝ} {u : Field} (S : PressureEigenfamily h u)
    (x : Torus) (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ E, f E ∂(localSpectralMeasure S x) = ENNReal.ofReal (h^3) *
      ∫⁻ q, ∑' j, ENNReal.ofReal (‖S.orbital q j x‖^2) * f (S.eigenvalue q j) ∂zoneMeasure := by
  have hm (j : ℕ) : Measurable (fun q => S.orbital q j x) :=
    (S.measurableOrbital j).comp (measurable_id.prodMk measurable_const)
  unfold localSpectralMeasure
  rw [lintegral_smul_measure, lintegral_sum_measure, lintegral_tsum]
  · congr 1
    apply tsum_congr
    intro j
    rw [lintegral_map hf (S.measurableEigenvalue j)]
    exact lintegral_withDensity_eq_lintegral_mul zoneMeasure
      ((hm j).norm.pow_const 2).ennreal_ofReal (hf.comp (S.measurableEigenvalue j))
  · intro j
    exact (((hm j).norm.pow_const 2).ennreal_ofReal.mul (hf.comp (S.measurableEigenvalue j))).aemeasurable

private theorem density_test_eq : SpectralObservable.density.sharpTest =
    (Iio (0:ℝ)).indicator (fun _ => (1:ℝ)) := by
  funext E
  simp only [SpectralObservable.sharpTest, SpectralObservable.weight, Set.indicator, mem_Iio]

private theorem pressure_test_eq : SpectralObservable.pressure.sharpTest = fun E => max (-E) 0 := by
  funext E
  by_cases hE : E < 0
  · simp [SpectralObservable.sharpTest,SpectralObservable.weight,hE,max_eq_left (neg_nonneg.mpr hE.le)]
  · simp [SpectralObservable.sharpTest,hE,max_eq_right (neg_nonpos.mpr (le_of_not_gt hE))]

/-- The diagonal of the strict spectral projector as the occupied Bloch band sum. -/
theorem spectralDensityDiagonal_bands {h : ℝ} {u : Field} (S : PressureEigenfamily h u)
    (x : Torus) : spectralDensityDiagonal S x = (ENNReal.ofReal (h^3) *
      ∫⁻ q, ∑' j, if S.eigenvalue q j < 0 then ENNReal.ofReal (‖S.orbital q j x‖^2)
        else 0 ∂zoneMeasure).toReal := by
  unfold spectralDensityDiagonal Measure.real
  rw [← lintegral_indicator_one measurableSet_Iio,
    localSpectral_lintegral S x ((Iio (0:ℝ)).indicator (1 : ℝ → ℝ≥0∞))
      (measurable_const.indicator measurableSet_Iio)]
  congr 2
  apply lintegral_congr
  intro q
  apply tsum_congr
  intro j
  by_cases hE : S.eigenvalue q j < 0 <;> simp [Set.indicator, hE]

private theorem lintegral_pressure {h : ℝ} {u : Field} (S : PressureEigenfamily h u)
    (x : Torus) : (∫⁻ E, ENNReal.ofReal (max (-E) 0) ∂localSpectralMeasure S x) =
      spectralPressureMass S x := by
  have hm : Measurable (fun E : ℝ => max (-E) 0) := by fun_prop
  rw [localSpectral_lintegral S x _ hm.ennreal_ofReal]
  simp only [spectralPressureMass, ENNReal.ofReal_mul (le_max_right _ _)]
  congr 1
  apply lintegral_congr
  intro q
  apply tsum_congr
  intro j
  exact mul_comm _ _

theorem spectralDiagonal_integral {h : ℝ} {u : Field} (S : PressureEigenfamily h u)
    (o : SpectralObservable) (x : Torus) :
    spectralDiagonal S o x = ∫ E, o.sharpTest E ∂localSpectralMeasure S x := by
  cases o with
  | density =>
    rw [density_test_eq, integral_indicator measurableSet_Iio, setIntegral_const]
    simp [spectralDiagonal, spectralDensityDiagonal]
  | pressure =>
    have hm : Measurable (fun E : ℝ => max (-E) 0) := by fun_prop
    rw [pressure_test_eq, integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (fun E => le_max_right (-E) 0))
      hm.aestronglyMeasurable, lintegral_pressure]
    rfl

/-- Finiteness of the low-energy projector and negative part, and the spectral
variational principle at fixed h. Integrability and the cell trace formula
follow from these data and the orthonormality of the Bloch eigenfunctions. -/
structure SpectralTraceFacts {h : ℝ} {u : Field} (S : PressureEigenfamily h u) : Prop where
  spectrum_below : ∀ x, (localSpectralMeasure S x) (Iio 0) ≠ ⊤
  trace_finite : spectralPressureTrace S ≠ ⊤
  diagonal_finite : ∀ x, spectralPressureMass S x ≠ ⊤
  trace_variational : (spectralPressureTrace S).toReal = pressure h u

theorem SpectralTraceFacts.observable_integrable {h : ℝ} {u : Field} {S : PressureEigenfamily h u}
    (F : SpectralTraceFacts S) (o : SpectralObservable) (x : Torus) :
    Integrable o.sharpTest (localSpectralMeasure S x) := by
  cases o with
  | density =>
    rw [density_test_eq, integrable_indicator_iff measurableSet_Iio]
    exact integrableOn_const (F.spectrum_below x)
  | pressure =>
    rw [pressure_test_eq]
    have hm : Measurable (fun E : ℝ => max (-E) 0) := by fun_prop
    refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun E => le_max_right (-E) 0)).mpr ?_⟩
    rw [lintegral_pressure]
    exact (F.diagonal_finite x).lt_top

private def bandMass {h : ℝ} {u : Field} (S : PressureEigenfamily h u) (j : ℕ)
    (z : Momentum × Torus) : ℝ≥0∞ :=
  ENNReal.ofReal (max (-(S.eigenvalue z.1 j)) 0 * ‖S.orbital z.1 j z.2‖^2)

private theorem measurable_bandMass {h : ℝ} {u : Field} (S : PressureEigenfamily h u) (j : ℕ) :
    Measurable (bandMass S j) := by
  unfold bandMass
  exact ((((S.measurableEigenvalue j).comp measurable_fst).neg.max measurable_const).mul
    ((S.measurableOrbital j).norm.pow_const 2)) |>.ennreal_ofReal

private theorem spectralPressureMass_measurable {h : ℝ} {u : Field} (S : PressureEigenfamily h u) :
    Measurable (spectralPressureMass S) := by
  let : SFinite zoneMeasure := by unfold zoneMeasure; infer_instance
  exact measurable_const.mul ((Measurable.tsum (measurable_bandMass S)).lintegral_prod_left')

private theorem normalized_orbitals {h : ℝ} {u : Field} (S : PressureEigenfamily h u) :
    ∀ᵐ q ∂zoneMeasure, ∀ j, (∫⁻ x, ENNReal.ofReal (‖S.orbital q j x‖^2) ∂cellMeasure) = 1 := by
  filter_upwards [S.orthonormal,S.squareIntegrable] with q ho hi
  intro j
  have hnorm := ho j j
  simp only [ite_true] at hnorm
  have he (x : Torus) : star (S.orbital q j x) * S.orbital q j x = (‖S.orbital q j x‖^2 : ℝ) := by
    rw [Complex.sq_norm,Complex.normSq_eq_conj_mul_self]
    rfl
  simp_rw [he] at hnorm
  rw [integral_complex_ofReal, ← Complex.ofReal_one, Complex.ofReal_inj] at hnorm
  rw [← ofReal_integral_eq_lintegral_ofReal ((hi j).integrable_norm_pow (p := 2) (by decide))
    (ae_of_all _ fun _ => sq_nonneg _),hnorm,ENNReal.ofReal_one]

/-- Tonelli's theorem integrates each band density to its occupation weight. -/
theorem spectralPressureMass_cell {h : ℝ} {u : Field} (S : PressureEigenfamily h u) :
    (∫⁻ x, spectralPressureMass S x ∂cellMeasure) = spectralPressureTrace S := by
  let : SFinite zoneMeasure := by unfold zoneMeasure; infer_instance
  let : IsProbabilityMeasure cellMeasure := cellMeasure_probability
  change (∫⁻ x, ENNReal.ofReal (h^3) * ∫⁻ q, ∑' j, bandMass S j (q,x) ∂zoneMeasure ∂cellMeasure) = _
  rw [lintegral_const_mul _ ((Measurable.tsum (measurable_bandMass S)).lintegral_prod_left'),
    lintegral_lintegral_swap (μ := cellMeasure) (ν := zoneMeasure)
      (f := fun x q => ∑' j, bandMass S j (q,x))
      ((Measurable.tsum (measurable_bandMass S)).comp measurable_swap |>.aemeasurable)]
  unfold spectralPressureTrace
  congr 1
  apply lintegral_congr_ae
  filter_upwards [normalized_orbitals S] with q hq
  rw [lintegral_tsum (f := fun j x => bandMass S j (q,x)) (fun j => ((measurable_bandMass S j).comp (measurable_const.prodMk measurable_id)).aemeasurable)]
  apply tsum_congr
  intro j
  simp only [bandMass, ENNReal.ofReal_mul (le_max_right _ _)]
  rw [lintegral_const_mul (f := fun x => ENNReal.ofReal (‖S.orbital q j x‖^2)) _
    (((S.measurableOrbital j).comp (measurable_const.prodMk measurable_id)).norm.pow_const 2 |>.ennreal_ofReal),hq,mul_one]

theorem SpectralTraceFacts.integrable {h : ℝ} {u : Field} {S : PressureEigenfamily h u}
    (F : SpectralTraceFacts S) : Integrable (spectralPressureDiagonal S) cellMeasure := by
  apply integrable_toReal_of_lintegral_ne_top (spectralPressureMass_measurable S).aemeasurable
  rw [spectralPressureMass_cell]
  exact F.trace_finite

theorem SpectralTraceFacts.trace_integral {h : ℝ} {u : Field} {S : PressureEigenfamily h u}
    (F : SpectralTraceFacts S) :
    cellIntegral (spectralPressureDiagonal S) = (spectralPressureTrace S).toReal := by
  unfold cellIntegral spectralPressureDiagonal
  rw [integral_toReal (spectralPressureMass_measurable S).aemeasurable
    (ae_of_all _ fun x => (F.diagonal_finite x).lt_top), spectralPressureMass_cell]

theorem EnergyWindow.split {g : PolynomialRegime} (W : EnergyWindow g)
    {h : ℝ} {u : Field} {S : PressureEigenfamily h u} (F : SpectralTraceFacts S)
    (o : SpectralObservable) (x : Torus) :
    spectralDiagonal S o x = W.away o (localSpectralMeasure S x) +
      ∫ E, o.sharpTest E ∂(W.localized (localSpectralMeasure S x)) := by
  let μ := localSpectralMeasure S x
  have hi : Integrable (fun E => W.η E * o.sharpTest E) μ :=
    (F.observable_integrable o x).bdd_mul W.smooth.continuous.aestronglyMeasurable
      (c := 1) (ae_of_all _ (fun E => by
        simpa [Real.norm_eq_abs, abs_of_nonneg (W.nonnegative E)] using W.bounded E))
  have hs : Integrable (fun E => (1 - W.η E) * o.sharpTest E) μ := by
    apply ((F.observable_integrable o x).sub hi).congr
    filter_upwards with E
    change o.sharpTest E - W.η E * o.sharpTest E = (1 - W.η E) * o.sharpTest E
    ring
  rw [spectralDiagonal_integral, EnergyWindow.away, EnergyWindow.localized,
    integral_withDensity_eq_integral_toReal_smul (W.smooth.continuous.measurable.ennreal_ofReal)
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [EnergyWindow.awayTest, ENNReal.toReal_ofReal (W.nonnegative _), smul_eq_mul]
  rw [← integral_add hs hi]
  apply integral_congr_ae
  filter_upwards with E
  ring

end Kin
