module

public import Kin.FourierWindow
public import Kin.SpectralPrimitives
public import Kin.SpectralIdentification
public import Kin.HeatCoefficients

/-! # The pointwise spectral expansion of Theorem 2.6

The two estimates are obtained for the same Bloch eigenfamily. The analytic
inputs are the smooth multiplier calculus away from the Fermi level, the
fixed-short-time parametrix on the regular shell, and the operator estimates
used in normal form and propagation. Sharp spectral projectors do not serve
as test functions in either parametrix. -/

@[expose] public section
noncomputable section

open scoped ContDiff

open MeasureTheory Set Filter
open scoped Topology
namespace Kin

/-- Sixth-order coefficient densities have uniformly bounded spatial jets
in the original variables. The short-time parametrix is retained through
degree seven in h' before discarding the sixth-order term in h. -/
def mollifiedSymbol {g : PolynomialRegime} (W : EnergyWindow g) (o : SpectralObservable)
    (h : ℝ) (u : Field) (sixth : Torus → ℝ → ℝ) (x : Torus) (z : ℝ) : ℝ :=
  (W.η z * o.weight z) * (HeatCoefficients.wickShell h u x z + h^6 * sixth x z)

/-- The order-j coefficient for the frozen dilated potential. A spatial
derivative contributes one factor of the dilation scale a. Odd coefficients
vanish. The sixth-order coefficient is bounded separately. -/
def frozenWickCoefficient {g : PolynomialRegime} (W : EnergyWindow g) (o : SpectralObservable)
    (a : ℝ) (u : Field) (sixth : Torus → ℝ → ℝ) (x : Torus) (j : ℕ) (z : ℝ) : ℝ :=
  let d := fun n : ℕ => iteratedDeriv n Coeff.freePressure (z + u x)
  (W.η z * o.weight z) * a^j * match j with
    | 0 => d 2
    | 2 => HeatCoefficients.wickSecond u x (d 4) (d 5)
    | 4 => HeatCoefficients.wickFourth u x (d 5) (d 6) (d 7) (d 8)
    | 6 => sixth x z
    | _ => 0

theorem frozenWick_sum {g : PolynomialRegime} (W : EnergyWindow g) (o : SpectralObservable)
    (p a : ℝ) (u : Field) (sixth : Torus → ℝ → ℝ) (x : Torus) (z : ℝ) :
    ∑ j ∈ Finset.range 8, p^j * frozenWickCoefficient W o a u sixth x j z =
      mollifiedSymbol W o (p*a) u sixth x z := by
  simp [Finset.sum_range_succ, frozenWickCoefficient, mollifiedSymbol, HeatCoefficients.wickShell]
  ring

/-- Smooth tests of the short-time inversion with the potential frozen while
the auxiliary semiclassical parameter q varies independently. -/
def shortTimeTests (radius : ℝ) (cutoff : ℝ → ℝ) (family : ℝ → ℝ → ℂ)
    (φ : ℝ → ℝ) (q : ℝ) : ℝ :=
  ∫ z, φ z * SpectralPropagation.fourierPiece q z radius (fun t => (cutoff t : ℂ) * family q t)

/-- The stationary-phase and smooth functional calculus estimates of Step
3(iv) act on the same frozen family. Its value at p is the physical signal. -/
structure FrozenShortTime (p A : ℝ) (signal : ℝ → ℂ)
    (smoothCoeff : ℕ → ℝ → ℝ) (energies : Set ℝ) where
  regular : Set ℝ
  regular_open : IsOpen regular
  contains : energies ⊆ regular
  stationaryCoeff : ℕ → ℝ → ℝ
  family : ℝ → ℝ → ℂ
  at_scale : family p = signal
  raw : SpectralPropagation.ShortParametrix p A (family p)
    (fun z => ∑ j ∈ Finset.range 8, p^j * stationaryCoeff j z) energies
  tested_stationary : SpectralIdentification.TestedExpansion regular 7
    (shortTimeTests raw.outer raw.cutoff family) stationaryCoeff
  tested_smooth : SpectralIdentification.TestedExpansion regular 7
    (shortTimeTests raw.outer raw.cutoff family) smoothCoeff

/-- Testing and uniqueness identify the pointwise coefficients on the physical
energy window before the rounding kernel or any sharp test is introduced. -/
def FrozenShortTime.identify {p A : ℝ} {signal : ℝ → ℂ} {smoothCoeff : ℕ → ℝ → ℝ}
    {energies : Set ℝ} (F : FrozenShortTime p A signal smoothCoeff energies)
    (symbol : ℝ → ℝ)
    (reconstruct : ∀ z ∈ energies, ∑ j ∈ Finset.range 8, p^j * smoothCoeff j z = symbol z) :
    SpectralPropagation.ShortParametrix p A signal symbol energies :=
  { F.raw with
    continuous_signal := F.at_scale ▸ F.raw.continuous_signal
    short_calculus := fun z hz => by
      have hsum : ∑ j ∈ Finset.range 8, p^j * F.stationaryCoeff j z = symbol z := by
        rw [← reconstruct z hz]
        apply Finset.sum_congr rfl
        intro j hj
        have hle : j ≤ 7 := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        rw [F.tested_stationary.unique F.tested_smooth F.regular_open hle (F.contains hz)]
      simpa only [F.at_scale, hsum] using F.raw.short_calculus z hz }

def nearSymbol {g : PolynomialRegime} (W : EnergyWindow g) (o : SpectralObservable)
    (h : ℝ) (u : Field) (x : Torus) (z : ℝ) : ℝ :=
  (W.η z * o.weight z) * shellPolynomial h u x z

theorem nearSymbol_integrable {g : PolynomialRegime} (W : EnergyWindow g)
    (o : SpectralObservable) (h : ℝ) (u : Field) (x : Torus) (hp : W.width < u x) :
    IntegrableOn (nearSymbol W o h u x) (Icc (-W.width) 0) := by
  have hc : ContinuousOn (pressureEnergyJet 2 h u x) (Icc (-W.width) 0) := by
    intro z hz
    exact (hasDerivAt_pressureEnergyJet 2 h u x (by linarith [hz.1])).continuousAt.continuousWithinAt
  rw [pressureEnergyJet_two] at hc
  have hw : Continuous o.weight := by cases o <;> unfold SpectralObservable.weight <;> fun_prop
  exact (((W.smooth.continuous.mul hw).continuousOn).mul hc).integrableOn_compact
    (μ := volume) isCompact_Icc

/-- Scalar smooth functional calculus for the test (1−η) w 1_{E<0} and the
short-time Fourier integral for η w. The first test vanishes near the jump.
All constants are shared over the specified potential class. -/
structure FixedTimeCalculus {g : PolynomialRegime} (W : EnergyWindow g)
    (F : MomentumConfinement.PatchFamily)
    (A h : ℝ) (u : Field) where
  spectrum : PressureEigenfamily h u
  traces : SpectralTraceFacts spectrum
  finite_window : ∀ x, IsFiniteMeasure (W.localized (localSpectralMeasure spectrum x))
  /-- The zeroth-order smooth majorant estimate of Step 3(iii), for each
  of the two localized spectral weights. -/
  weighted_mass : ∀ o : SpectralObservable, ∀ x,
    ∫ E, |o.weight E| ∂(W.localized (localSpectralMeasure spectrum x)) ≤ A
  sixth : Torus → ℝ → ℝ
  sixthAway : SpectralObservable → Field
  symbol_bound : ∀ x z, |z| ≤ W.width → |shellPolynomial h u x z| ≤ A
  sixth_bound : ∀ x z, |z| ≤ W.width → |sixth x z| ≤ A
  sixth_away_bound : ∀ o x, |sixthAway o x| ≤ A
  smooth_away : ∀ o, ContDiff ℝ ∞ (W.awayTest o) → ∀ x, |W.away o (localSpectralMeasure spectrum x) -
    (awayPolynomial W o h u x + h^6 * sixthAway o x)| ≤ A * (g.rescaled h)^8
  parametrix : ∀ o x, let p := g.rescaled h
    let μ := W.localized (localSpectralMeasure spectrum x)
    FrozenShortTime p A (spectralSignal p μ o)
      (frozenWickCoefficient W o (h^g.δ) u sixth x) (Icc (-W.width) W.width)
  packet_partition : ∀ o x,
    SpectralPropagation.FixedTimePartitions F h (g.rescaled h) A (h^g.δ) u
      (parametrix o x).raw.inner
      (spectralSignal (g.rescaled h) (W.localized (localSpectralMeasure spectrum x)) o)
      (MomentumConfinement.momentumBallCover g.background_pos)

/-- The window and the convolution are constructed from one fixed kernel.
The normalized change of variables and the spectral Fubini identity are
independent of the short-time approximation. -/
def FixedTimeCalculus.short_time {g : PolynomialRegime} {W : EnergyWindow g}
    {K : SpectralRounding.Kernel} {F : MomentumConfinement.PatchFamily}
    {A h : ℝ} {u : Field} (D : FixedTimeCalculus W F A h u)
    (kernel : FourierWindow.KernelFacts K A) (hh : 0 < h)
    (o : SpectralObservable) (x : Torus) :
    let p := g.rescaled h
    let μ := W.localized (localSpectralMeasure D.spectrum x)
    SpectralPropagation.ShortTimeData p A (spectralSignal p μ o)
      (SpectralRounding.weightedConvolution K (SpectralPropagation.timeWidth p) μ o.weight)
      (mollifiedSymbol W o h u D.sixth x) (Icc (-W.width) W.width) := by
  let μ := W.localized (localSpectralMeasure D.spectrum x)
  letI : IsFiniteMeasure μ := D.finite_window x
  have hw : Integrable o.weight μ := (integrable_const (1 + W.width/2)).mono'
    o.weight_measurable.aestronglyMeasurable (by
      filter_upwards [W.ae_support (localSpectralMeasure D.spectrum x)] with E hE
      exact o.weight_le (half_pos W.width_pos).le hE)
  have hp : 0 < g.rescaled h := Real.rpow_pos_of_pos hh _
  have hscale : g.rescaled h * h^g.δ = h := by
    rw [PolynomialRegime.rescaled, ← Real.rpow_add hh, sub_add_cancel, Real.rpow_one]
  let identified := (D.parametrix o x).identify (mollifiedSymbol W o h u D.sixth x) (fun z _ => by
    rw [frozenWick_sum, hscale])
  exact { identified with
    window := FourierWindow.angular K
    continuous_window := FourierWindow.continuous_angular K
    window_norm := FourierWindow.norm_angular K
    window_second_moment := kernel.second_moment
    signal_bound := fun t => by
      apply (norm_integral_le_integral_norm _).trans
      have hphase (E : ℝ) :
          ‖Complex.exp (-(t*E/g.rescaled h : ℝ) * Complex.I)‖ = 1 := by
        simpa only [Complex.ofReal_neg] using Complex.norm_exp_ofReal_mul_I (-(t*E/g.rescaled h))
      simpa only [norm_mul, hphase, mul_one, Complex.norm_real, Real.norm_eq_abs]
        using D.weighted_mass o x
    fourier_inversion := fun z _ => kernel.weighted_inversion hp μ o hw z }

def spectralErrorConstant (K : SpectralRounding.Kernel) (b A B : ℝ) : ℝ :=
  let r := |SpectralPropagation.roundingConstant A B|
  sharpComparisonConstant K b A (r + 2*A) (1+b) (2*A) (r+(1+b)*A)

/-- At fixed h, integrate the rounded parametrix and undo the rounding. -/
theorem FixedTimeCalculus.sharp {g : PolynomialRegime} {W : EnergyWindow g}
    {K : SpectralRounding.Kernel} {F : MomentumConfinement.PatchFamily}
    {A B h : ℝ} {u : Field} (D : FixedTimeCalculus W F A h u)
    (kernel : FourierWindow.KernelFacts K A)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hA : 1 ≤ A) (hB : 0 ≤ B)
    (hLeak : F.leakage h ≤ B * (g.rescaled h)^33) (x : Torus) (hx : W.width < u x)
    (o : SpectralObservable) :
    |spectralDiagonal D.spectrum o x - spectralPolynomial o h u x| ≤
      spectralErrorConstant K W.width A B * h^6 := by
  let p := g.rescaled h
  let ε := SpectralPropagation.timeWidth p
  let μ := W.localized (localSpectralMeasure D.spectrum x)
  let r := |SpectralPropagation.roundingConstant A B|
  have hr : 0 ≤ r := abs_nonneg _
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hb := W.width_pos
  obtain ⟨hp, hp₁, _, hp₈⟩ := g.scale_bounds hh hh₁
  have hp₈₁ : p^8 ≤ 1 := pow_le_one₀ hp.le hp₁
  have h₆ : 0 ≤ h^6 := pow_nonneg hh.le _
  have h₆₁ : h^6 ≤ 1 := pow_le_one₀ hh.le hh₁
  have heq : ε = p^13 := SpectralPropagation.width_eq _
  have hε : 0 < ε := heq ▸ pow_pos hp _
  have hεs : ε ≤ h^6 := heq ▸ (pow_le_pow_of_le_one hp.le hp₁ (by decide : 8 ≤ 13)).trans hp₈
  have rounded (a : SpectralObservable) {z : ℝ} (hz : z ∈ Icc (-W.width) W.width) :
      |SpectralRounding.weightedConvolution K ε μ a.weight z -
        mollifiedSymbol W a h u D.sixth x z| ≤ r*p^8 :=
    (SpectralPropagation.rounded_pointwise_of_fixed (D.short_time kernel hh a x) hp hp₁ hA
      (D.packet_partition a x) hLeak hB hz).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (pow_nonneg hp.le _))
  have mass : μ.real univ ≤ A := by
    simpa [SpectralObservable.weight, μ] using D.weighted_mass .density x
  have weightBound {a : SpectralObservable} {z : ℝ} (hz : |z| ≤ W.width) :
      |W.η z * a.weight z| ≤ 1+W.width := by
    rw [abs_mul, abs_of_nonneg (W.nonnegative z)]
    exact (mul_le_mul_of_nonneg_right (W.bounded z) (abs_nonneg _)).trans
      (by simpa using a.weight_le hb.le hz)
  have convBound (z : ℝ) (hz : z ∈ Icc (-W.width) W.width) :
      SpectralRounding.convolution K ε μ z ≤ r+2*A := by
    have H := (abs_le.mp (rounded .density hz)).2
    have hsymbol := D.symbol_bound x z (abs_le.mpr hz)
    have htail := D.sixth_bound x z (abs_le.mpr hz)
    have hm : |mollifiedSymbol W .density h u D.sixth x z| ≤ 2*A := by
      unfold mollifiedSymbol SpectralObservable.weight
      rw [HeatCoefficients.wickShell_eq, mul_one, abs_mul, abs_of_nonneg (W.nonnegative z)]
      calc
        _ ≤ 1 * |shellPolynomial h u x z + h^6 * D.sixth x z| :=
          mul_le_mul_of_nonneg_right (W.bounded z) (abs_nonneg _)
        _ ≤ A + A := by
          rw [one_mul]
          apply (abs_add_le ..).trans (add_le_add hsymbol _)
          rw [abs_mul, abs_of_nonneg h₆]
          exact (mul_le_mul_of_nonneg_left htail h₆).trans
            (by simpa using mul_le_mul_of_nonneg_right h₆₁ hA₀)
        _ = _ := by ring
    change SpectralRounding.weightedConvolution K ε μ (fun _ => 1) z -
      mollifiedSymbol W .density h u D.sixth x z ≤ r*p^8 at H
    rw [SpectralRounding.weightedConvolution_one] at H
    linarith [(abs_le.mp hm).2, mul_le_mul_of_nonneg_left hp₈₁ hr]
  have convError (z : ℝ) (hz : z ∈ Icc (-W.width) 0) :
      |SpectralRounding.weightedConvolution K ε μ o.weight z - nearSymbol W o h u x z| ≤
        (r + (1+W.width)*A)*h^6 := by
    have hz' : z ∈ Icc (-W.width) W.width := ⟨hz.1, hz.2.trans hb.le⟩
    have H := rounded o hz'
    have hmul := mul_le_mul (weightBound (a := o) (abs_le.mpr hz'))
      (D.sixth_bound x z (abs_le.mpr hz')) (abs_nonneg _) (by linarith)
    have t : |mollifiedSymbol W o h u D.sixth x z - nearSymbol W o h u x z| ≤
        ((1+W.width)*A)*h^6 := by
      have he : mollifiedSymbol W o h u D.sixth x z - nearSymbol W o h u x z =
          ((W.η z * o.weight z) * D.sixth x z) * h^6 := by
        unfold mollifiedSymbol nearSymbol
        rw [HeatCoefficients.wickShell_eq]
        ring
      rw [he, abs_mul, abs_of_nonneg h₆, abs_mul]
      exact mul_le_mul_of_nonneg_right hmul h₆
    calc
      _ ≤ _ := abs_sub_le _ (mollifiedSymbol W o h u D.sixth x z) _
      _ ≤ _ := (add_le_add (H.trans (mul_le_mul_of_nonneg_left hp₈ hr)) t).trans_eq (by ring)
  have awayErr : |W.away o (localSpectralMeasure D.spectrum x) - awayPolynomial W o h u x| ≤
      (2*A)*h^6 := by
    have H := (D.smooth_away o (W.smooth_awayTest o) x).trans (mul_le_mul_of_nonneg_left hp₈ hA₀)
    have H' := mul_le_mul_of_nonneg_left (D.sixth_away_bound o x) h₆
    have eq : h^6 * |D.sixthAway o x| = |h^6 * D.sixthAway o x| := by
      rw [abs_mul, abs_of_nonneg h₆]
    rw [eq] at H'
    exact abs_le.mpr ⟨by linarith [(abs_le.mp H).1,(abs_le.mp H').1],
      by linarith [(abs_le.mp H).2,(abs_le.mp H').2]⟩
  apply sharp_comparison W K D.traces x o ε (h^6) A (r+2*A) (2*A)
    (r+(1+W.width)*A) hε (hεs.trans h₆₁) hεs (by positivity)
    (nearSymbol W o h u x) (awayPolynomial W o h u x) (D.finite_window x) mass
    convBound convError (nearSymbol_integrable W o h u x hx) awayErr
  exact awayPolynomial_add_near W o h u x hx

end Kin
