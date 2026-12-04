module

public import Kin.SpectralPropagation
public import Kin.SharpComparison
public import Mathlib.Analysis.Fourier.Inversion
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.MeasureTheory.Integral.Prod

/-! # The angular Fourier window of the rounding kernel

The transform uses the character `exp(-i v E)`. Changing variables from unit
frequency to physical time gives the factor `1 / (2π p)`. Fubini then applies
to the same real spectral weight on both sides, including the signed pressure
weight `-E`. -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped FourierTransform
namespace Kin.FourierWindow

open SpectralPropagation

def phase (s : ℝ) : ℂ := Complex.exp ((s : ℂ) * Complex.I)

@[fun_prop] theorem continuous_phase : Continuous phase := by unfold phase; fun_prop

@[simp] theorem norm_phase (s : ℝ) : ‖phase s‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private theorem phase_add (a b : ℝ) : phase (a+b) = phase a * phase b := by
  simp [phase, add_mul, Complex.exp_add]

def angular (K : SpectralRounding.Kernel) (s : ℝ) : ℂ :=
  ∫ E, (K.κ E : ℂ) * phase (-(s*E))

private theorem norm_integrand (K : SpectralRounding.Kernel) (s E : ℝ) :
    ‖(K.κ E : ℂ) * phase (-(s*E))‖ = K.κ E := by
  simp [abs_of_nonneg (K.nonneg E)]

theorem continuous_angular (K : SpectralRounding.Kernel) : Continuous (angular K) := by
  apply continuous_of_dominated (bound := K.κ)
  · intro s
    exact ((Complex.continuous_ofReal.comp K.continuous).mul
      (continuous_phase.comp (continuous_const.mul continuous_id).neg)).aestronglyMeasurable
  · intro s
    exact ae_of_all _ fun E => (norm_integrand K s E).le
  · exact K.integrable
  · filter_upwards with E
    fun_prop

theorem norm_angular (K : SpectralRounding.Kernel) (s : ℝ) : ‖angular K s‖ ≤ 1 := by
  apply (norm_integral_le_integral_norm _).trans
  simpa only [norm_integrand, K.normalized] using (le_refl (1:ℝ))

/-- The window properties chosen once for the polynomial class. -/
structure KernelFacts (K : SpectralRounding.Kernel) (A : ℝ) : Prop where
  even : Function.Even K.κ
  band : ∀ s, 1 < |s| → angular K s = 0
  moment_le : SpectralRounding.moment K ≤ A

theorem KernelFacts.first_moment {K : SpectralRounding.Kernel} {A : ℝ}
    (D : KernelFacts K A) (s : ℝ) : ‖angular K s - 1‖ ≤ A*|s| := by
  let f := fun E : ℝ => (K.κ E : ℂ) * phase (-(s*E))
  have hf : Integrable f := K.integrable.mono'
    (((Complex.continuous_ofReal.comp K.continuous).mul
      (continuous_phase.comp (continuous_const.mul continuous_id).neg)).aestronglyMeasurable)
    (ae_of_all _ fun E => (norm_integrand K s E).le)
  have hk : (∫ E, (K.κ E : ℂ)) = 1 := by rw [integral_complex_ofReal, K.normalized]; norm_num
  change ‖(∫ E, f E) - 1‖ ≤ _
  have hg : Integrable (fun E : ℝ => (K.κ E : ℂ)) := K.integrable.ofReal
  rw [← hk, ← integral_sub hf hg]
  apply (norm_integral_le_integral_norm _).trans
  calc
    _ ≤ ∫ E, ((1+|E|)^2 * K.κ E) * |s| := by
      apply integral_mono (hf.sub hg).norm (K.finiteMoment.mul_const _)
      intro E
      change ‖(K.κ E : ℂ) * phase (-(s*E)) - (K.κ E : ℂ)‖ ≤ _
      rw [← mul_sub_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (K.nonneg E)]
      have he : ‖phase (-(s*E)) - 1‖ ≤ |s| * |E| := by
        simpa [phase,mul_comm Complex.I,Real.norm_eq_abs] using
          (Real.norm_exp_I_mul_ofReal_sub_one_le (x := -(s*E)))
      apply (mul_le_mul_of_nonneg_left he (K.nonneg E)).trans
      have he' : |E| ≤ (1+|E|)^2 := by nlinarith [abs_nonneg E, sq_nonneg |E|]
      nlinarith only [mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right he' (K.nonneg E)) (abs_nonneg s)]
    _ ≤ A*|s| := by rw [integral_mul_const]; exact mul_le_mul_of_nonneg_right D.moment_le (abs_nonneg s)

private theorem angular_eq_cos (K : SpectralRounding.Kernel) (heven : Function.Even K.κ) (s : ℝ) :
    angular K s = ((∫ E, K.κ E * Real.cos (s*E)) : ℝ) := by
  let f := fun E : ℝ => (K.κ E : ℂ) * phase (-(s*E))
  have hf : Integrable f := K.integrable.mono'
    (((Complex.continuous_ofReal.comp K.continuous).mul
      (continuous_phase.comp (continuous_const.mul continuous_id).neg)).aestronglyMeasurable)
    (ae_of_all _ fun E => by simp [f, abs_of_nonneg (K.nonneg E)])
  have hsin : (∫ E, K.κ E * Real.sin (s*E)) = 0 := by
    have h := integral_neg_eq_self (fun E : ℝ => K.κ E * Real.sin (s*E)) volume
    have hodd (E : ℝ) : K.κ (-E) * Real.sin (s * -E) = -(K.κ E * Real.sin (s*E)) := by
      rw [heven E, mul_neg, Real.sin_neg, mul_neg]
    change (∫ E, K.κ (-E) * Real.sin (s * -E)) = _ at h
    simp_rw [hodd] at h
    rw [integral_neg] at h
    linarith
  have hre (v : ℝ) : (phase v).re = Real.cos v := Complex.exp_ofReal_mul_I_re v
  have him (v : ℝ) : (phase v).im = Real.sin v := Complex.exp_ofReal_mul_I_im v
  change (∫ E, f E) = _
  apply Complex.ext
  · rw [← RCLike.re_eq_complex_re, ← integral_re hf]
    simp [f, hre]
  · rw [← RCLike.im_eq_complex_im, ← integral_im hf]
    simp [f, him, integral_neg, hsin]

/-- Evenness cancels the sine term. The second moment controls the
quadratic error of the Fourier multiplier in Step 3(iii). -/
theorem KernelFacts.second_moment {K : SpectralRounding.Kernel} {A : ℝ}
    (D : KernelFacts K A) (s : ℝ) : ‖angular K s - 1‖ ≤ A*s^2 := by
  have hc : Integrable (fun E : ℝ => K.κ E * Real.cos (s*E)) := by
    apply K.integrable.mono'
    · exact (K.continuous.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).aestronglyMeasurable
    · filter_upwards with E
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (K.nonneg E)]
      exact mul_le_of_le_one_right (K.nonneg E) (Real.abs_cos_le_one _)
  have hc₁ : ∫ E, K.κ E * Real.cos (s*E) ≤ ∫ E, K.κ E :=
    integral_mono hc K.integrable fun E => mul_le_of_le_one_right (K.nonneg E) (Real.cos_le_one _)
  rw [angular_eq_cos K D.even, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, ← K.normalized, abs_of_nonpos (sub_nonpos.mpr hc₁), neg_sub,
    ← integral_sub K.integrable hc]
  calc
    _ ≤ ∫ E, ((1+|E|)^2 * K.κ E)*s^2 := by
      apply integral_mono (K.integrable.sub hc) (K.finiteMoment.mul_const _)
      intro E
      have hcos : 1 - Real.cos (s*E) ≤ s^2*(1+|E|)^2 := calc
        _ ≤ (s*E)^2/2 := by linarith [Real.one_sub_sq_div_two_le_cos (x := s*E)]
        _ ≤ s^2*E^2 := by rw [mul_pow]; nlinarith [mul_nonneg (sq_nonneg s) (sq_nonneg E)]
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (sq_nonneg s)
          nlinarith [sq_abs E, abs_nonneg E]
      change K.κ E - K.κ E * Real.cos (s*E) ≤ ((1+|E|)^2 * K.κ E)*s^2
      nlinarith only [mul_le_mul_of_nonneg_right hcos (K.nonneg E)]
    _ ≤ _ := by
      rw [integral_mul_const]
      exact mul_le_mul_of_nonneg_right D.moment_le (sq_nonneg s)

/-- Mathlib uses frequency in cycles per unit. Its transform at frequency
`r` is the angular transform at `2πr`. -/
private theorem cycles_eq (K : SpectralRounding.Kernel) (r : ℝ) :
    𝓕 (fun E : ℝ => (K.κ E : ℂ)) r = angular K (2*Real.pi*r) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  unfold angular
  apply integral_congr_ae
  filter_upwards with E
  rw [smul_eq_mul, mul_comm]
  congr 3
  push_cast
  ring

/-- Inversion of the scalar rounding kernel in the angular convention. -/
theorem KernelFacts.inverse {K : SpectralRounding.Kernel} {A : ℝ} (D : KernelFacts K A) (y : ℝ) :
    K.κ y = (∫ s, (phase (y*s) * angular K s).re) / (2*Real.pi) := by
  let k := fun E : ℝ => (K.κ E : ℂ)
  let c := 2*Real.pi
  let f := fun s : ℝ => phase (y*s) * angular K s
  have hc : 0 < c := by dsimp [c]; positivity
  have hf (r : ℝ) : 𝓕 k r = angular K (c*r) := cycles_eq K r
  have hfc : Continuous (𝓕 k) := by
    rw [show 𝓕 k = fun r => angular K (c*r) from funext hf]
    exact (continuous_angular K).comp (continuous_const.mul continuous_id)
  have hi : Integrable (𝓕 k) := by
    apply (integrableOn_iff_integrable_of_support_subset (s := Icc (-1/c) (1/c)) ?_).mp
      hfc.integrableOn_Icc
    intro r hr
    by_contra hn
    have hb : 1 < |c*r| := by
      rw [abs_mul, abs_of_pos hc]
      apply lt_of_not_ge
      intro h
      apply hn
      have h' : |r| ≤ 1/c := (le_div_iff₀ hc).2 (by linarith)
      simpa only [Set.mem_Icc, neg_div] using abs_le.mp h'
    exact hr ((hf r).trans (D.band _ hb))
  have hv := (K.integrable.ofReal (𝕜 := ℂ)).fourierInv_fourier_eq hi
    (v := y) (Complex.continuous_ofReal.comp K.continuous).continuousAt
  change 𝓕⁻ (𝓕 k) y = k y at hv
  rw [Real.fourierInv_eq'] at hv
  have harg (r : ℝ) : Complex.exp (↑(2*Real.pi*inner ℝ r y)*Complex.I) • 𝓕 k r = f (c*r) := by
    rw [hf, smul_eq_mul]; dsimp [f,phase,c]; simp only [starRingEnd_apply, star_trivial]
    congr 4
    ring
  simp_rw [harg] at hv
  rw [Measure.integral_comp_mul_left, abs_of_pos (inv_pos.mpr hc)] at hv
  have hfi : Integrable f := by
    apply (integrableOn_iff_integrable_of_support_subset (s := Icc (-1:ℝ) 1) ?_).mp
      (((continuous_phase.comp (continuous_const.mul continuous_id)).mul
        (continuous_angular K)).integrableOn_Icc)
    intro s hs
    by_contra hn
    exact hs (by simp [D.band s (lt_of_not_ge (fun h => hn (abs_le.mp h)))])
  have hre := congrArg Complex.re hv.symm
  change K.κ y = (∫ s, (f s).re)/c
  rw [← RCLike.re_eq_complex_re, integral_re hfi]
  simp [k, div_eq_inv_mul] at hre ⊢
  field_simp [hc.ne'] at hre ⊢
  linarith

theorem KernelFacts.scaled {K : SpectralRounding.Kernel} {A p : ℝ} (D : KernelFacts K A)
    (hp : 0 < p) (d : ℝ) : K.κ (d/timeWidth p)/timeWidth p =
      fourierPiece p d (timeHorizon p) (fun t => angular K (t/timeHorizon p)) := by
  let T := timeHorizon p
  let ε := timeWidth p
  let f := fun s : ℝ => (phase ((d/ε)*s) * angular K s).re
  have hT : 0 < T := by dsimp [T,timeHorizon]; positivity
  have hε : 0 < ε := div_pos hp hT
  have hs : ∫ s in Icc (-1:ℝ) 1, f s = ∫ s, f s := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro s hs
    simp [f, D.band s (lt_of_not_ge (fun h => hs (abs_le.mp h)))]
  have he (t : ℝ) : d*t/p = (d/ε)*(t/T) := by
    dsimp [ε,timeWidth,T] at *
    field_simp
  have hi : ∫ t in Icc (-T) T, f (t/T) = T * ∫ s in Icc (-1:ℝ) 1, f s := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    simp [hT.ne', smul_eq_mul]
  change K.κ (d/ε)/ε = (∫ t in Icc (-T) T, (phase (d*t/p) * angular K (t/T)).re)/(2*Real.pi*p)
  simp_rw [he]
  change K.κ (d/ε)/ε = (∫ t in Icc (-T) T, f (t/T))/(2*Real.pi*p)
  rw [hi, hs, D.inverse]
  change (∫ s, f s)/(2*Real.pi)/(p/T) = T*(∫ s, f s)/(2*Real.pi*p)
  field_simp

@[fun_prop] private theorem weight_continuous (o : SpectralObservable) : Continuous o.weight := by
  cases o <;> unfold SpectralObservable.weight <;> fun_prop

/-- Fourier inversion against a finite measure with integrable spectral weight.
No differentiability or absolute continuity of the spectral measure is needed. -/
theorem KernelFacts.weighted_inversion {K : SpectralRounding.Kernel} {A p : ℝ}
    (D : KernelFacts K A) (hp : 0 < p) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (o : SpectralObservable) (hw : Integrable o.weight μ) (z : ℝ) :
    SpectralRounding.weightedConvolution K (timeWidth p) μ o.weight z =
      fourierPiece p z (timeHorizon p) (fun t => angular K (t/timeHorizon p) * spectralSignal p μ o t) := by
  let T := timeHorizon p
  let ν := (volume : Measure ℝ).restrict (Icc (-T) T)
  let W := fun t => angular K (t/T)
  let J := fun (t E : ℝ) => o.weight E * (phase ((z-E)*t/p) * W t).re
  let v := fun (t E : ℝ) => (o.weight E : ℂ) * phase (-(t*E/p))
  have hW : Continuous W := (continuous_angular K).comp (continuous_id.div_const T)
  have hJ : Continuous (Function.uncurry J) := by
    dsimp [J, Function.uncurry]; fun_prop
  have hj : Integrable (Function.uncurry J) (ν.prod μ) := by
    apply (hw.abs.comp_snd ν).mono' hJ.aestronglyMeasurable
    filter_upwards with q
    change ‖o.weight q.2 * (phase ((z-q.2)*q.1/p) * W q.1).re‖ ≤ |o.weight q.2|
    rw [norm_mul, Real.norm_eq_abs (o.weight _)]
    apply mul_le_of_le_one_right (abs_nonneg _)
    apply (Complex.abs_re_le_norm _).trans
    simpa [W] using norm_angular K (q.1/T)
  have seam (t E : ℝ) : (phase (z*t/p) * W t) * v t E =
      (o.weight E : ℂ) * (phase ((z-E)*t/p) * W t) := by
    rw [show (z-E)*t/p = z*t/p + -(t*E/p) by ring, phase_add]
    dsimp [v]; ring
  have hinner (t : ℝ) : ∫ E, J t E ∂μ = (phase (z*t/p)*(W t*spectralSignal p μ o t)).re := by
    have hv : Integrable (v t) μ := by
      apply hw.abs.mono'
      · exact (((Complex.continuous_ofReal.comp (weight_continuous o)).mul
          (continuous_phase.comp ((continuous_const.mul continuous_id).div_const p).neg))).aestronglyMeasurable
      · filter_upwards with E
        simp [v]
    have he (E : ℝ) : J t E = ((phase (z*t/p) * W t)*v t E).re := by
      rw [seam]; simp [J]
    simp_rw [he]
    rw [← RCLike.re_eq_complex_re, integral_re (hv.const_mul _), integral_const_mul, mul_assoc]
    simp [v,phase,spectralSignal]
  unfold SpectralRounding.weightedConvolution
  simp_rw [D.scaled hp]
  calc
    _ = ∫ E, (∫ t, J t E ∂ν)/(2*Real.pi*p) ∂μ := by
      apply integral_congr_ae
      filter_upwards with E
      dsimp [J,W,fourierPiece,ν,T,phase]
      rw [integral_const_mul]; ring
    _ = (∫ E, ∫ t, J t E ∂ν ∂μ)/(2*Real.pi*p) := integral_div _ _
    _ = (∫ t, ∫ E, J t E ∂μ ∂ν)/(2*Real.pi*p) := by rw [integral_integral_swap hj]
    _ = _ := by simp_rw [hinner]; rfl

end Kin.FourierWindow
