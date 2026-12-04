module

public import Kin.LocalSpectralMeasure
public import Kin.SpectralRounding

/-! # Sharp primitives from a rounded local spectral measure -/

@[expose] public section
noncomputable section

open MeasureTheory Set
namespace Kin

theorem EnergyWindow.ae_support {g : PolynomialRegime} (W : EnergyWindow g) (μ : Measure ℝ) :
    ∀ᵐ E ∂(W.localized μ), |E| ≤ W.width/2 := by
  apply (ae_withDensity_iff W.smooth.continuous.measurable.ennreal_ofReal).2
  filter_upwards with E hE
  by_contra! h
  exact hE (by simp [W.support E h])

theorem SpectralObservable.weight_measurable (o : SpectralObservable) : Measurable o.weight := by
  cases o <;> unfold weight <;> fun_prop

theorem SpectralObservable.weight_le (o : SpectralObservable) {E b : ℝ} (hb : 0 ≤ b)
    (hE : |E| ≤ b) : |o.weight E| ≤ 1+b := by
  cases o
  · simpa [weight] using hb
  · simpa [weight] using (show |E| ≤ 1+b by linarith)

theorem SpectralObservable.sharpTest_eq (o : SpectralObservable) (E : ℝ) :
    o.sharpTest E = o.weight E * SpectralRounding.sharpStep E := by
  unfold sharpTest SpectralRounding.sharpStep
  split <;> simp

/-- After an O(d) pointwise estimate for the rounded spectral distribution,
restriction to an energy interval of length b costs the factor b. -/
theorem spectral_integral_error {f v : ℝ → ℝ} {b D : ℝ} (hb : 0 < b)
    (hf : IntegrableOn f (Icc (-b) 0)) (hv : IntegrableOn v (Icc (-b) 0))
    (herr : ∀ z ∈ Icc (-b) 0, |f z - v z| ≤ D) :
    |(∫ z in Icc (-b) 0, f z) - ∫ z in Icc (-b) 0, v z| ≤ D*b := by
  rw [← integral_sub hf hv]
  have H := norm_setIntegral_le_of_norm_le_const (μ := volume) (f := fun z => f z - v z)
    ((isCompact_Icc (a := -b) (b := 0)).measure_lt_top) (by simpa only [Real.norm_eq_abs] using herr)
  simpa only [Real.norm_eq_abs, Real.volume_real_Icc_of_le (show -b ≤ 0 by linarith),
    zero_sub, neg_neg] using H

/-- Constant obtained from desmoothing, remote kernel tails, and integration
on the regular energy shell. W is the uniform bound on the test weight. -/
def sharpComparisonConstant (K : SpectralRounding.Kernel) (b mass M W D₀ D₁ : ℝ) : ℝ :=
  D₀ + SpectralRounding.roundingConstant K M W +
    W * mass * SpectralRounding.moment K * (2/b)^2 + D₁*b

/-- Compare the two primitives at a point of the torus. The density convolution
bound controls both unsmoothing steps by positivity of the same local measure. -/
theorem sharp_comparison {g : PolynomialRegime} (W : EnergyWindow g)
    (K : SpectralRounding.Kernel) {h : ℝ} {u : Field} {S : PressureEigenfamily h u}
    (T : SpectralTraceFacts S) (x : Torus) (o : SpectralObservable)
    (ε scale mass M D₀ D₁ : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hscale : ε ≤ scale)
    (hM : 0 ≤ M) (nearCoeff : ℝ → ℝ) (awayCoeff : ℝ)
    (finite : IsFiniteMeasure (W.localized (localSpectralMeasure S x)))
    (hmass : (W.localized (localSpectralMeasure S x)).real univ ≤ mass)
    (hm : ∀ z ∈ Icc (-W.width) W.width,
      SpectralRounding.convolution K ε (W.localized (localSpectralMeasure S x)) z ≤ M)
    (hd : ∀ z ∈ Icc (-W.width) 0,
      |SpectralRounding.weightedConvolution K ε (W.localized (localSpectralMeasure S x))
        o.weight z - nearCoeff z| ≤ D₁ * scale)
    (hc : IntegrableOn nearCoeff (Icc (-W.width) 0))
    (ha : |W.away o (localSpectralMeasure S x) - awayCoeff| ≤ D₀ * scale)
    (hp : awayCoeff + (∫ z in Icc (-W.width) 0, nearCoeff z) = spectralPolynomial o h u x) :
    |spectralDiagonal S o x - spectralPolynomial o h u x| ≤
      sharpComparisonConstant K W.width mass M (1+W.width) D₀ D₁ * scale := by
  let μ := W.localized (localSpectralMeasure S x)
  let : IsFiniteMeasure μ := finite
  have hb := W.width_pos
  have hw : 0 ≤ 1+W.width := by linarith
  have hs := W.ae_support (localSpectralMeasure S x)
  have he : ∀ᵐ z ∂μ, z ∈ Icc (-W.width) W.width := by
    filter_upwards [hs] with z hz
    exact abs_le.mp (hz.trans (by linarith))
  have hm' := he.mono (fun z hz => hm z hz)
  have hw' : ∀ᵐ z ∂μ, |o.weight z| ≤ 1+W.width :=
    he.mono (fun _ hz => o.weight_le hb.le (abs_le.mpr hz))
  have hleft := hs.mono (fun z hz => (abs_le.mp hz).1)
  have rd := SpectralRounding.sharp_rounding_of_bounded K hε hM hw μ o.weight
    o.weight_measurable hm' hw'
  have tr := SpectralRounding.truncated_primitive K hε hb hw μ o.weight
    o.weight_measurable hw' hleft
  have hi : Integrable o.weight μ := (integrable_const (1+W.width)).mono'
    o.weight_measurable.aestronglyMeasurable (by simpa only [Real.norm_eq_abs] using hw')
  have cv := spectral_integral_error hb
    (SpectralRounding.weightedConvolution_integrable K hε μ o.weight o.weight_measurable hi).integrableOn hc hd
  have m₁ := mul_le_mul_of_nonneg_left hscale (SpectralRounding.roundingConstant_nonneg K hM hw)
  have ht : ε^2 ≤ scale := (by nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hε₁)] : ε^2 ≤ ε).trans hscale
  have m₂ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hmass hw) (SpectralRounding.moment_nonneg K)) (sq_nonneg (2/W.width)))
    (sq_nonneg ε)
  have hmass₀ : 0 ≤ mass := measureReal_nonneg.trans hmass
  have m₃ := mul_le_mul_of_nonneg_left ht (mul_nonneg (mul_nonneg (mul_nonneg hw hmass₀)
    (SpectralRounding.moment_nonneg K)) (sq_nonneg (2/W.width)))
  have split := W.split T o x
  simp only [SpectralObservable.sharpTest_eq] at split
  rw [split, ← hp]
  unfold sharpComparisonConstant
  apply abs_le.mpr
  rcases abs_le.mp rd with ⟨r₁,r₂⟩
  rcases abs_le.mp tr with ⟨t₁,t₂⟩
  rcases abs_le.mp cv with ⟨c₁,c₂⟩
  rcases abs_le.mp ha with ⟨a₁,a₂⟩
  dsimp only [μ] at *
  constructor <;> linarith only [r₁,r₂,t₁,t₂,c₁,c₂,a₁,a₂,m₁,m₂,m₃]

end Kin
