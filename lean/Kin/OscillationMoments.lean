module

public import Kin.OscillationProfile
public import Kin.PressureTaylor
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Integral.Pi

/-! # Cell integrals for the coordinatewise sinusoidal deformation -/

@[expose] public section
noncomputable section

open MeasureTheory Set
namespace Kin.Oscillation
namespace Moments

private abbrev μ : Measure UnitAddCircle := AddCircle.haarAddCircle
private def wave (m : ℤ) (x : UnitAddCircle) : ℝ := (fourier m x).re
private def factor (m : ℤ) (a : ℝ) (x : UnitAddCircle) := 1+a*wave m x

private theorem wave_cont (m : ℤ) : Continuous (wave m) :=
  Complex.continuous_re.comp (fourier m).continuous

private theorem int_of_cont {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [T2Space X] {ν : Measure X} [IsFiniteMeasure ν]
    {f : X → ℝ} (hf : Continuous f) : Integrable f ν :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem factor_cont (m : ℤ) (a : ℝ) : Continuous (factor m a) :=
  continuous_const.add (continuous_const.mul (wave_cont m))

private theorem wave_mean (m : ℤ) (hm : m ≠ 0) : ∫ x, wave m x ∂μ = 0 := by
  apply integral_eq_zero_of_add_right_eq_neg (g := (((1:ℝ)/2/m : ℝ) : UnitAddCircle))
  intro x
  simp only [wave,fourier_add_half_inv_index hm (by norm_num : (0:ℝ)<1),Complex.neg_re]

private theorem wave_cubic (m : ℤ) (hm : m ≠ 0) : ∫ x, (wave m x)^3 ∂μ = 0 := by
  apply integral_eq_zero_of_add_right_eq_neg (g := (((1:ℝ)/2/m : ℝ) : UnitAddCircle))
  intro x
  simp only [wave,fourier_add_half_inv_index hm (by norm_num : (0:ℝ)<1),Complex.neg_re]
  ring

private theorem wave_square (m : ℤ) (hm : m ≠ 0) : ∫ x, (wave m x)^2 ∂μ = 1/2 := by
  have eqn (x : UnitAddCircle) : (wave m x)^2 = (1/2:ℝ)*(1+wave (m+m) x) := by
    have hu := Complex.sq_norm (fourier m x)
    have hnorm : ‖fourier m x‖ = 1 := Circle.norm_coe _
    rw [hnorm,one_pow,Complex.normSq_apply] at hu
    simp only [wave,fourier_add,Complex.mul_re]
    nlinarith
  simp_rw [eqn]
  rw [integral_const_mul,integral_add (integrable_const _) (int_of_cont (wave_cont _)),
    wave_mean _ (by omega)]
  simp

private theorem factor_mean {m : ℤ} (hm : m ≠ 0) (a : ℝ) : ∫ x, factor m a x ∂μ = 1 := by
  unfold factor
  rw [integral_add (integrable_const _) ((int_of_cont (wave_cont _)).const_mul _),
    integral_const_mul,wave_mean _ hm]
  simp

private def HasMean (f : UnitAddCircle → ℝ) (b : ℝ) : Prop :=
  Integrable f μ ∧ ∫ x, f x ∂μ = b

private theorem HasMean.add {f g : UnitAddCircle → ℝ} {a b : ℝ}
    (hf : HasMean f a) (hg : HasMean g b) : HasMean (fun x => f x+g x) (a+b) :=
  ⟨hf.1.add hg.1,(integral_add hf.1 hg.1).trans (congrArg₂ (·+·) hf.2 hg.2)⟩

private theorem HasMean.scale {f : UnitAddCircle → ℝ} {b : ℝ} (hf : HasMean f b) (a : ℝ) :
    HasMean (fun x => a*f x) (a*b) :=
  ⟨hf.1.const_mul a,(integral_const_mul a f).trans (congrArg (a*·) hf.2)⟩

private theorem factor_cubic {m : ℤ} (hm : m ≠ 0) (a : ℝ) :
    ∫ x, (factor m a x)^3 ∂μ = 1+3*a^2/2 := by
  have H₀ : HasMean (fun _ => 1) 1 := ⟨integrable_const _,by simp⟩
  have H₁ : HasMean (wave m) 0 := ⟨int_of_cont (wave_cont m),wave_mean m hm⟩
  have H₂ : HasMean (fun x => (wave m x)^2) (1/2) := ⟨int_of_cont ((wave_cont m).pow 2),wave_square m hm⟩
  have H₃ : HasMean (fun x => (wave m x)^3) 0 := ⟨int_of_cont ((wave_cont m).pow 3),wave_cubic m hm⟩
  have H := (((H₀.add (H₁.scale (3*a))).add (H₂.scale (3*a^2))).add (H₃.scale (a^3))).2
  calc
    _ = ∫ x, 1+3*a*wave m x+3*a^2*(wave m x)^2+a^3*(wave m x)^3 ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by unfold factor; ring
    _ = _ := H.trans (by ring)

/-- Each of the three diagonal terms in the free-sea kinetic moment has this exact mean. -/
theorem directional_mean (n : ℕ) (a : ℝ) (j : Fin 3) : cellIntegral (fun x =>
    jacobian n a x*(1+a*(fourier (n+1 : ℤ) (x j)).re)^2) = 1+3*a^2/2 := by
  let m : ℤ := n+1
  have hm : m ≠ 0 := by dsimp [m]; omega
  let f (i : Fin 3) (y : UnitAddCircle) := if i=j then (factor m a y)^3 else factor m a y
  have prod (x : Torus) : (∏ i, factor m a (x i))*(factor m a (x j))^2 = ∏ i, f i (x i) := by
    have e (i : Fin 3) : f i (x i) = factor m a (x i)*(if i=j then (factor m a (x j))^2 else 1) := by
      by_cases h : i=j
      · subst i; simp [f]; ring
      · simp [f,h]
    simp only [e,Finset.prod_mul_distrib]
    simp
  change (∫ x, (∏ i, factor m a (x i))*(factor m a (x j))^2 ∂cellMeasure) = _
  simp_rw [prod]
  rw [cellMeasure,integral_fintype_prod_eq_prod]
  have hi (i : Fin 3) : (∫ y, f i y ∂μ) = if i=j then 1+3*a^2/2 else 1 := by
    by_cases h : i=j
    · simpa only [f,ite_eq_left h] using factor_cubic hm a
    · simpa only [f,ite_eq_right h] using factor_mean hm a
  change (∏ i, ∫ y, f i y ∂μ) = _
  simp_rw [hi]
  simp

theorem isotropic_mean (n : ℕ) (a : ℝ) :
    cellIntegral (fun x => jacobian n a x/3 * ∑ i : Fin 3, (1+a*(fourier (n+1 : ℤ) (x i)).re)^2) =
      1+3*a^2/2 := by
  let : IsProbabilityMeasure cellMeasure := cellMeasure_probability
  have H := PressureTaylor.continuous_lift_iff.mp (jacobian_smooth n a).continuous
  let f (i : Fin 3) (x : Torus) := jacobian n a x*(factor (n+1) a (x i))^2
  have hi (i : Fin 3) : Integrable (f i) cellMeasure :=
    int_of_cont (H.mul (((factor_cont _ a).comp (continuous_apply i)).pow 2))
  have eqn (x : Torus) : jacobian n a x/3 * (∑ i : Fin 3, (factor (n+1) a (x i))^2) =
      (1/3:ℝ)*(∑ i : Fin 3, f i x) := by simp [f,← Finset.mul_sum]; ring
  change (∫ x, jacobian n a x/3*(∑ i, (factor (n+1) a (x i))^2) ∂cellMeasure) = _
  simp_rw [eqn]
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => hi i)]
  have he (i : Fin 3) : (∫ x, f i x ∂cellMeasure) = 1+3*a^2/2 := directional_mean n a i
  simp_rw [he]
  simp
  ring

end Moments

/-- Convexity at the cell mean gives the homogeneous Thomas–Fermi lower bound. -/
theorem tf_lower {ρ₀ a : ℝ} (hρ₀ : 0 < ρ₀) (n : ℕ) (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (mean : cellIntegral (jacobian n a) = 1) : Coeff.tf ρ₀ ≤ thomasFermi (density ρ₀ n a) := by
  let : IsProbabilityMeasure cellMeasure := cellMeasure_probability
  let ρ := density ρ₀ n a
  have hc : Continuous ρ := continuous_const.mul (PressureTaylor.continuous_lift_iff.mp (jacobian_smooth n a).continuous)
  have hp (x : Torus) : 0 ≤ ρ x := (by positivity : 0 ≤ ρ₀/8).trans (density_range hρ₀ ha ha' n x).1
  have hd : (∫ x, ρ x ∂cellMeasure) = ρ₀ := by
    change (∫ x, ρ₀*jacobian n a x ∂cellMeasure) = ρ₀
    rw [integral_const_mul,show (∫ x, jacobian n a x ∂cellMeasure) = 1 from mean,mul_one]
  let q : ℝ := 5/3
  have hq : 0 ≤ q := by norm_num [q]
  have J := (convexOn_rpow (show 1 ≤ q by norm_num [q])).map_integral_le
    (μ := cellMeasure) (f := ρ) (Real.continuous_rpow_const hq).continuousOn isClosed_Ici
    (Filter.Eventually.of_forall hp) (Moments.int_of_cont hc)
    (Moments.int_of_cont ((Real.continuous_rpow_const hq).comp hc))
  rw [hd] at J
  unfold thomasFermi cellIntegral Coeff.tf
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left J Coeff.cTF_pos.le

/-- The fourth-order integrand of every positive smooth density is continuous on the compact cell. -/
theorem hodges_integrable (ρ : Field) (hs : Smooth ρ) (hp : ∀ x, 0 < ρ x) :
    Integrable (fun x => Coeff.hodges (ρ x) (normalizedLaplacian ρ x) (normalizedGradSq ρ x)) cellMeasure := by
  let : IsProbabilityMeasure cellMeasure := cellMeasure_probability
  have H : DensityMatching.Regular 2 ρ := hs.of_le (by simp)
  have hr := PressureTaylor.continuous_lift_iff.mp hs.continuous
  have first i := DensityMatching.regular_partialD (n := 1) H i
  have d i := PressureTaylor.continuous_lift_iff.mp (first i).continuous
  have dd i := PressureTaylor.continuous_lift_iff.mp
    (DensityMatching.regular_partialD (n := 0) (first i) i).continuous
  have hl : Continuous (laplacian ρ) := continuous_finsetSum _ (fun i _ => dd i)
  have hg : Continuous (gradSq ρ) := continuous_finsetSum _ (fun i _ => (d i).pow 2)
  have hX : Continuous (normalizedLaplacian ρ) := hl.div hr (fun x => (hp x).ne')
  have hY : Continuous (normalizedGradSq ρ) := hg.div (hr.pow 2) (fun x => pow_ne_zero _ (hp x).ne')
  have hpow : Continuous (fun x => ρ x ^ (1/3:ℝ)) := (Real.continuous_rpow_const (by norm_num)).comp hr
  apply Moments.int_of_cont
  exact (continuous_const.mul hpow).mul (((hX.pow 2).sub ((continuous_const.mul hX).mul hY)).add
    (continuous_const.mul (hY.pow 2)))

end Kin.Oscillation
