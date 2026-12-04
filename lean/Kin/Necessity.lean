module

public import Kin.OscillationFourier
public import Kin.OscillationLaplacian
public import Kin.OscillationMoments
public import Kin.TransportedSea

/-! # The necessary Sobolev exponent

The witnesses are Jacobian densities of coordinatewise sinusoidal deformations.
Their frequencies go to infinity as the semiclassical parameter tends to zero.
Their Fourier and energy estimates are derived from the explicit deformation. -/

@[expose] public section

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace Kin

/-- Uniform sixth-order estimate on smooth members of every bounded Sobolev ball. -/
def SmoothUniformSix (ρ₀ θ s : ℝ) : Prop :=
  ∀ R > 0, ∃ C > 0, ∃ h₀ > 0, ∀ h, 0 < h → h ≤ h₀ →
    ∀ σ, Smooth σ → InSobolevBall s R σ → (∀ x, 0 < profile ρ₀ θ h σ x) →
      |scaledKinetic h (profile ρ₀ θ h σ) - gradientExpansion h (profile ρ₀ θ h σ)| ≤ C * h^6

/-- The uniform little-o version, with the scale allowed to depend on ε and R. -/
def SmoothUniformLittleSix (ρ₀ θ s : ℝ) : Prop :=
  ∀ R > 0, ∀ ε > 0, ∃ h₀ > 0, ∀ h, 0 < h → h ≤ h₀ →
    ∀ σ, Smooth σ → InSobolevBall s R σ → (∀ x, 0 < profile ρ₀ θ h σ x) →
      |scaledKinetic h (profile ρ₀ θ h σ) - gradientExpansion h (profile ρ₀ θ h σ)| ≤ ε * h^6


open Kin.Oscillation

/-- The free Fermi sea and its unitary action under arbitrary smooth periodic
deformations supply the mathematical-physics input to Proposition 1.2. -/
abbrev OscillationInputs := TransportedSea.Calculus

namespace Oscillation

/-- Apply the exact free-sea trace at the diagonal deformation, evaluate
the three moments, then use Jensen at the homogeneous density. -/
theorem transportedSea (inputs : TransportedSea.Calculus) (ρ₀ : ℝ) (hρ₀ : 0 < ρ₀) :
    ∃ C > (0:ℝ), ∀ (n : ℕ) (a h : ℝ), 0 ≤ a → a ≤ 1/2 → 0 < h →
      scaledKinetic h (density ρ₀ n a) - thomasFermi (density ρ₀ n a) ≤
        C*a^2*(1+(h*frequency n)^2) := by
  let : MeasureTheory.IsProbabilityMeasure cellMeasure := cellMeasure_probability
  let t := Coeff.tf ρ₀
  let C := 2*t+32*ρ₀+1
  have ht : 0 < t := mul_pos Coeff.cTF_pos (Real.rpow_pos_of_pos hρ₀ _)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro n a h ha ha₁ hh
  have raw := TransportedSea.raw_bound inputs hρ₀ n ha ha₁ hh
  rw [Moments.isotropic_mean] at raw
  have low := tf_lower hρ₀ n ha ha₁ (jacobian_mean n a)
  have hj (x : Torus) : (1:ℝ)/8 ≤ jacobian n a x := by
    simpa [density] using (density_range (ρ₀ := 1) zero_lt_one ha ha₁ n x).1
  let K := frequency n
  have point (x : Torus) : gradSq (jacobian n a) x/jacobian n a x ≤ 128*(a*K)^2 := by
    apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num : (0:ℝ)<1/8) (hj x))).mpr
    have H := mul_le_mul_of_nonneg_left (hj x) (show 0 ≤ 128*(a*K)^2 by positivity)
    linarith only [jacobian_gradient_bound n ha ha₁ x, H]
  have grad : cellIntegral (fun x => gradSq (jacobian n a) x/jacobian n a x) ≤ 128*(a*K)^2 := by
    have hn (x : Torus) : 0 ≤ gradSq (jacobian n a) x/jacobian n a x :=
      div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) ((by norm_num : (0:ℝ) ≤ 1/8).trans (hj x))
    calc
      _ ≤ (∫ _, 128*(a*K)^2 ∂cellMeasure) := MeasureTheory.integral_mono_of_nonneg
        (Filter.Eventually.of_forall hn) (MeasureTheory.integrable_const _) (Filter.Eventually.of_forall point)
      _ = _ := by simp
  have hbulk : 3*t/2 ≤ C := by dsimp [C]; linarith
  have hgrad : 32*ρ₀ ≤ C := by dsimp [C]; linarith
  calc
    _ ≤ t*(1+3*a^2/2) + (h^2*ρ₀/4)*(128*(a*K)^2) - t :=
      sub_le_sub (raw.trans (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left grad
        (show 0 ≤ h^2*ρ₀/4 by positivity)))) low
    _ = (3*t/2)*a^2+(32*ρ₀)*(a^2*(h*K)^2) := by ring
    _ ≤ C*a^2 + C*(a^2*(h*K)^2) := add_le_add
      (mul_le_mul_of_nonneg_right hbulk (sq_nonneg _))
      (mul_le_mul_of_nonneg_right hgrad (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    _ = _ := by ring

/-- Integrating the coercive scalar inequality on a compact density interval. -/
theorem compactCoercivity (m M : ℝ) (hm : 0 < m) (hmM : m ≤ M) :
    ∃ b > 0, ∀ ρ : Field, Smooth ρ → (∀ x, m ≤ ρ x ∧ ρ x ≤ M) →
      b * cellIntegral (fun x => (laplacian ρ x)^2) ≤ fourthOrder ρ := by
  let d := 1 / (450 * Coeff.cTF)
  have hd : 0 < d := div_pos (by norm_num) (mul_pos (by norm_num) Coeff.cTF_pos)
  have hM : 0 < M := hm.trans_le hmM
  let b := d * (13/256) * M^(-(5/3) : ℝ)
  have hb : 0 < b := by dsimp [b]; positivity
  refine ⟨b, hb, ?_⟩
  intro ρ hρ hrange
  have hr (x : Torus) : 0 < ρ x := hm.trans_le (hrange x).1
  unfold cellIntegral fourthOrder
  rw [← MeasureTheory.integral_const_mul]
  apply MeasureTheory.integral_mono_of_nonneg
    (Filter.Eventually.of_forall (fun x => mul_nonneg hb.le (sq_nonneg _)))
    (hodges_integrable ρ hρ hr)
  apply Filter.Eventually.of_forall
  intro x
  have hpow := Real.rpow_le_rpow_of_nonpos (hr x) (hrange x).2 (by norm_num : -(5/3 : ℝ) ≤ 0)
  change b * (laplacian ρ x)^2 ≤ d * (ρ x)^(1/3 : ℝ) *
    Coeff.hodgesPolynomial (normalizedLaplacian ρ x) (normalizedGradSq ρ x)
  calc b * (laplacian ρ x)^2
      ≤ d * (13/256) * (ρ x)^(-(5/3) : ℝ) * (laplacian ρ x)^2 := by unfold b; gcongr
    _ = d * (ρ x)^(1/3 : ℝ) * (13/256 * (normalizedLaplacian ρ x)^2) := by
      rw [show -(5/3 : ℝ) = 1/3 - 2 by norm_num, Real.rpow_sub (hr x), Real.rpow_ofNat]
      unfold normalizedLaplacian
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (Coeff.hodges_coercive _ _)
      (mul_nonneg hd.le (Real.rpow_nonneg (hr x).le _))

private theorem choose_frequency_factor {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) :
    ∃ L > 0, 1 ≤ c * L^4 - C * (1 + L^2) := by
  obtain ⟨L, hL⟩ := exists_gt (max 1 ((2*C+1)/c))
  have hL₁ := (le_max_left 1 ((2*C+1)/c)).trans_lt hL
  have hL₂ := (le_max_right 1 ((2*C+1)/c)).trans_lt hL
  have hsq : 1 ≤ L^2 := by nlinarith [sq_nonneg (L-1)]
  have hlarge : 2*C+1 ≤ c * L^2 := by
    have h := (div_lt_iff₀ hc).mp hL₂
    nlinarith [mul_nonneg hc.le (show 0 ≤ L^2-L by nlinarith [sq_nonneg (L-1)])]
  refine ⟨L, by linarith, ?_⟩
  nlinarith [mul_nonneg (sub_nonneg.mpr hlarge) (sq_nonneg L),
    mul_nonneg hC (sub_nonneg.mpr hsq)]

/-- A fixed scale factor produces a bounded family whose excess over the exact
energy is bounded below by a positive constant times h^(2(t+θ)). -/
theorem witness (inputs : OscillationInputs) {ρ₀ θ s t : ℝ} (hρ₀ : 0 < ρ₀)
    (hθ : 0 < θ) (ht : 0 ≤ t) (hst : s ≤ t) :
    ∃ L > 0, ∃ R > 0, ∃ A > 0, ∀ᶠ n in atTop,
      let h := scale L n
      let σ := perturbation ρ₀ θ h n (amplitude θ t L n)
      InSobolevBall s R σ ∧ (∀ x, 0 < profile ρ₀ θ h σ x) ∧ A * h^(2*(θ+t)) ≤
        |scaledKinetic h (profile ρ₀ θ h σ) - gradientExpansion h (profile ρ₀ θ h σ)| := by
  obtain ⟨R, hR, hball⟩ := fourierBall ρ₀ θ s t hρ₀ hθ ht hst
  obtain ⟨C, hC, hsea⟩ := transportedSea inputs ρ₀ hρ₀
  obtain ⟨b, hb, hcoerc⟩ := compactCoercivity (ρ₀/8) (27*ρ₀/8) (by linarith) (by linarith)
  let c := b * (3/2 * ρ₀^2)
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨L, hL, hgap⟩ := choose_frequency_factor hc hC.le
  refine ⟨L, hL, R, hR, (L^(-t))^2, by positivity, ?_⟩
  have ha0 : Tendsto (amplitude θ t L) atTop (𝓝 0) := by
    change Tendsto (fun n => L^(-t) * (scale L n)^(θ+t)) atTop (𝓝 0)
    simpa only [mul_zero] using ((scale_tendsto_zero L).rpow_const_nhds_zero
      (show 0 < θ+t by linarith)).const_mul (L^(-t))
  filter_upwards [ha0.eventually_le_const (by norm_num : (0 : ℝ) < 1/2)] with n ha
  let a := amplitude θ t L n
  let h := scale L n
  let ρ := density ρ₀ n a
  have hh : 0 < h := scale_pos hL n
  have ha' : 0 ≤ a := by dsimp [a, amplitude]; positivity
  have hbounds := density_range hρ₀ ha' ha n
  have hρ : Smooth ρ := contDiff_const.mul (jacobian_smooth n a)
  have hlap := axialModes ρ₀ n a
  have hfour : c * a^2 * (frequency n)^4 ≤ fourthOrder ρ := by
    calc c * a^2 * (frequency n)^4 = b * (3/2 * (ρ₀*a)^2 * (frequency n)^4) := by dsimp [c]; ring
         _ ≤ _ := (mul_le_mul_of_nonneg_left hlap hb.le).trans (hcoerc ρ hρ hbounds)
  have hscaled : c * a^2 * L^4 ≤ h^4 * fourthOrder ρ := by
    calc c * a^2 * L^4 = h^4 * (c * a^2 * (frequency n)^4) := by
           calc c * a^2 * L^4 = c * a^2 * (h * frequency n)^4 := by rw [show h * frequency n = L from scale_frequency L n]
                _ = _ := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hfour (by positivity)
  have htrial := hsea n a h ha' ha hh
  change scaledKinetic h ρ - thomasFermi ρ ≤ C*a^2*(1+(h * frequency n)^2) at htrial
  rw [show h * frequency n = L from scale_frequency L n] at htrial
  have hw : 0 ≤ h^2 * weizsaecker ρ := mul_nonneg (sq_nonneg _) (weizsaecker_nonneg _)
  constructor
  · rw [amplitude_eq hL n] at ha ⊢
    exact hball h n hh ha
  · rw [profile_perturbation hh, ← amplitude_sq hL n]
    refine ⟨fun x => (show 0 < ρ₀/8 by positivity).trans_le (hbounds x).1, ?_⟩
    change a^2 ≤ |scaledKinetic h ρ - gradientExpansion h ρ|
    calc a^2 ≤ gradientExpansion h ρ - scaledKinetic h ρ := by
           unfold gradientExpansion
           nlinarith [mul_le_mul_of_nonneg_left hgap (sq_nonneg a)]
         _ ≤ _ := by rw [← abs_sub_comm]; exact le_abs_self _

end Oscillation

/-- Proposition 1.2, the necessary exponent for a uniform O(h^6) error. -/
theorem necessary_sobolev_exponent (inputs : OscillationInputs) {ρ₀ θ s : ℝ}
    (hρ₀ : 0 < ρ₀) (hθ : 0 < θ) (hθ' : θ < 1/2) (H : SmoothUniformSix ρ₀ θ s) :
    3 - θ ≤ s := by
  by_contra! hlow
  let t := max s 0
  have ht : 0 ≤ t := le_max_right _ _
  have ht' : t < 3 - θ := max_lt hlow (by linarith)
  obtain ⟨L, hL, R, hR, A, hA, hw⟩ := witness inputs hρ₀ hθ ht (le_max_left s 0)
  obtain ⟨C, hC, h₀, hh₀, hupper⟩ := H R hR
  let q := 2*(θ+t)
  have he : 0 < 6-q := by dsimp [q]; linarith
  have zero := ((scale_tendsto_zero L).rpow_const_nhds_zero he).const_mul C
  rw [mul_zero] at zero
  have both := hw.and (((scale_tendsto_zero L).eventually_le_const hh₀).and
    (zero.eventually_lt_const hA))
  obtain ⟨n, hn, hhsmall, hsmall⟩ := both.exists
  let h := scale L n
  let a := amplitude θ t L n
  have hh : 0 < h := scale_pos hL n
  have hu := hupper h hh hhsmall _ (perturbation_smooth ρ₀ θ h n a) hn.1 hn.2.1
  have hre : h^6 = h^q * h^(6-q) := by
    rw [← Real.rpow_add hh, add_sub_cancel, Real.rpow_ofNat]
  have hcomp : A * h^q ≤ C * h^6 := hn.2.2.trans hu
  rw [hre] at hcomp
  have : C*h^(6-q)*h^q < A*h^q :=
    mul_lt_mul_of_pos_right hsmall (Real.rpow_pos_of_pos hh q)
  exact (not_lt_of_ge hcomp) (by simpa only [mul_assoc, mul_comm, mul_left_comm] using this)

/-- Proposition 1.2, failure of a uniform o(h^6) estimate at the endpoint. -/
theorem endpoint_not_little_o (inputs : OscillationInputs) {ρ₀ θ : ℝ}
    (hρ₀ : 0 < ρ₀) (hθ : 0 < θ) (hθ' : θ < 1/2) :
    ¬ SmoothUniformLittleSix ρ₀ θ (3-θ) := by
  intro H
  let t := 3-θ
  have ht : 0 ≤ t := by dsimp [t]; linarith
  obtain ⟨L, hL, R, hR, A, hA, hw⟩ := witness inputs hρ₀ hθ ht (le_refl t)
  obtain ⟨h₀, hh₀, hupper⟩ := H R hR (A/2) (by positivity)
  obtain ⟨n, hn, hhsmall⟩ := (hw.and ((scale_tendsto_zero L).eventually_le_const hh₀)).exists
  let h := scale L n
  have hh : 0 < h := scale_pos hL n
  have hu := hupper h hh hhsmall _ (perturbation_smooth _ _ _ _ _) hn.1 hn.2.1
  have hexp : 2*(θ+t) = (6 : ℝ) := by dsimp [t]; ring
  have hl := hn.2.2
  rw [hexp, Real.rpow_ofNat] at hl
  have : A*h^6 ≤ A/2*h^6 := hl.trans hu
  exact (not_lt_of_ge this) (mul_lt_mul_of_pos_right (by linarith) (pow_pos hh 6))

end Kin
