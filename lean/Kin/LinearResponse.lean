module

public import Kin.OscillationProfile
public import Kin.LindhardBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! # The Lindhard quadratic response (Remark 1.3)

The two quadratic forms use the inverse Lindhard multiplier and its Taylor
polynomial. At the endpoint the error is controlled by the Sobolev norm.
For necessity a real cosine at the Fermi scale probes the explicit value
of the multiplier at one. -/

@[expose] public section

noncomputable section

open scoped ContDiff

open Filter
open scoped Topology
namespace Kin.LinearResponse

def fermiWaveNumber (ρ₀ : ℝ) : ℝ := (6 * Real.pi ^ 2 * ρ₀) ^ (1 / 3 : ℝ)

def zValue (h kF F : ℝ) : ℝ := h * Real.sqrt F / (2*kF)

def factor (kF : ℝ) : ℝ := 2*Real.pi^2/kF

def summand (m : ℝ → ℝ) (kF θ h : ℝ) (σ : Field) (k : Mode) : ℝ :=
  factor kF * h^(2*θ) * m (zValue h kF (frequencySq k)) * ‖fourierCoeff σ k‖^2

def quadraticForm (m : ℝ → ℝ) (kF θ h : ℝ) (σ : Field) : ℝ :=
  ∑' k, summand m kF θ h σ k

private theorem frequencySq_nonneg (k : Mode) : 0 ≤ frequencySq k :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem interpolate {z θ : ℝ} (hz : 0 ≤ z) (hθ : 0 < θ) (hθ' : θ < 1/2) :
    min (z^6) (z^4) ≤ z^(6-2*θ) := by
  by_cases hz' : z ≤ 1
  · apply (min_le_left _ _).trans
    rw [← Real.rpow_ofNat z 6]
    exact Real.rpow_le_rpow_of_exponent_ge' hz hz' (by linarith) (by linarith)
  · apply (min_le_right _ _).trans
    rw [← Real.rpow_ofNat z 4]
    exact Real.rpow_le_rpow_of_exponent_le (le_of_not_ge hz') (by linarith)

private theorem mode_bound {A θ h kF : ℝ} (hA : 0 < A) (hh : 0 < h) (hkF : 0 < kF)
    (hθ : 0 < θ) (hθ' : θ < 1/2) (H : ∀ z ≥ 0, |defect z| ≤ A * min (z^6) (z^4))
    {F : ℝ} (hF : 0 ≤ F) :
    h^(2*θ)*|defect (zValue h kF F)| ≤
      A*(1/(2*kF))^(6-2*θ)*h^6*(1+F)^(3-θ) := by
  let q := 6-2*θ
  have hc : 0 < 1/(2*kF) := by positivity
  have hz : 0 ≤ zValue h kF F := by unfold zValue; positivity
  have hb := (H _ hz).trans (mul_le_mul_of_nonneg_left (interpolate hz hθ hθ') hA.le)
  have he : h^(2*θ) * h^q = h^6 := by
    rw [← Real.rpow_add hh, show 2*θ + q = (6 : ℝ) by dsimp [q]; ring, Real.rpow_ofNat]
  have hs : (Real.sqrt F)^q = F^(3-θ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hF]
    congr 1
    dsimp [q]
    ring
  have hz' : (zValue h kF F)^q = (1/(2*kF))^q * h^q * F^(3-θ) := by
    rw [show zValue h kF F = (1/(2*kF)*h)*Real.sqrt F by unfold zValue; ring,
      Real.mul_rpow (mul_pos hc hh).le (Real.sqrt_nonneg _), Real.mul_rpow hc.le hh.le, hs]
  calc
    _ ≤ h^(2*θ) * (A * (zValue h kF F)^q) :=
      mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hh.le _)
    _ = A * (1/(2*kF))^q * h^6 * F^(3-θ) := by rw [hz', ← he]; ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hF (by linarith : F ≤ 1+F)
        (by linarith : 0 ≤ 3-θ)) (by positivity)

private theorem gradient_summable {kF θ h R : ℝ} {σ : Field} (hkF : 0 < kF)
    (hh : 0 < h) (hθ : θ < 1/2) (hσ : InSobolevBall (3-θ) R σ) :
    Summable (summand gradientMultiplier kF θ h σ) := by
  let B := (h/(2*kF))^2
  let C := factor kF * h^(2*θ)
  have hC : 0 ≤ C := by dsimp [C, factor]; positivity
  have hB : 0 ≤ B := sq_nonneg _
  apply Summable.of_nonneg_of_le (f := fun k =>
    (C*(1+B+B^2))*((1+frequencySq k)^(3-θ)*‖fourierCoeff σ k‖^2))
  · intro k
    unfold summand gradientMultiplier factor
    positivity
  · intro k
    let F := frequencySq k
    have hF : 0 ≤ F := frequencySq_nonneg k
    have hz : (zValue h kF F)^2 = B*F := by
      dsimp [B, zValue]
      rw [div_pow, mul_pow, Real.sq_sqrt hF, div_pow]
      ring
    have hz4 : (zValue h kF F)^4 = (B*F)^2 := by rw [← hz]; ring
    have hg : gradientMultiplier (zValue h kF F) ≤ (1+B+B^2)*(1+F)^2 := by
      unfold gradientMultiplier
      rw [hz4, hz]
      apply sub_nonneg.mp
      ring_nf
      positivity
    have hp : (1+F)^2 ≤ (1+F)^(3-θ) := by
      rw [← Real.rpow_ofNat (1+F) 2]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    change C * _ * _ ≤ C*(1+B+B^2)*(_*_)
    calc
      _ ≤ C*((1+B+B^2)*(1+F)^2)*‖fourierCoeff σ k‖^2 := by gcongr
      _ ≤ C*((1+B+B^2)*(1+F)^(3-θ))*‖fourierCoeff σ k‖^2 := by gcongr
      _ = _ := by ring
  · exact hσ.2.1.mul_left _

/-- Uniform endpoint bound for the difference of the two convergent quadratic forms. -/
theorem endpoint_bound {ρ₀ θ : ℝ} (hρ₀ : 0 < ρ₀)
    (hθ : 0 < θ) (hθ' : θ < 1/2) :
    ∃ C > 0, ∀ {R h : ℝ} {σ : Field}, 0 < h → InSobolevBall (3-θ) R σ →
      let kF := fermiWaveNumber ρ₀
      |quadraticForm (fun z => (lindhard z)⁻¹) kF θ h σ -
        quadraticForm gradientMultiplier kF θ h σ| ≤ C*h^6*R^2 := by
  obtain ⟨A, hA, HA⟩ := lindhard_bound
  let kF := fermiWaveNumber ρ₀
  have hkF : 0 < kF := by dsimp [kF, fermiWaveNumber]; positivity
  have hfac : 0 < factor kF := by unfold factor; positivity
  let C := factor kF * (A*(1/(2*kF))^(6-2*θ))
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro R h σ hh hσ
  let w := fun k : Mode => (1+frequencySq k)^(3-θ)*‖fourierCoeff σ k‖^2
  have hw : Summable w := hσ.2.1
  have hterm (k : Mode) : ‖summand defect kF θ h σ k‖ ≤ (C*h^6)*w k := by
    have hb := mode_bound hA hh hkF hθ hθ' HA (frequencySq_nonneg k)
    rw [Real.norm_eq_abs, summand, abs_mul, abs_mul, abs_mul, abs_of_pos hfac,
      abs_of_pos (Real.rpow_pos_of_pos hh _), abs_of_nonneg (sq_nonneg ‖fourierCoeff σ k‖)]
    calc
      _ = factor kF * (h^(2*θ)*|defect (zValue h kF (frequencySq k))|) *
        ‖fourierCoeff σ k‖^2 := by ring
      _ ≤ factor kF * (A*(1/(2*kF))^(6-2*θ)*h^6*(1+frequencySq k)^(3-θ)) *
        ‖fourierCoeff σ k‖^2 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hb hfac.le) (sq_nonneg _)
      _ = _ := by dsimp [C,w]; ring
  have hd := Summable.of_norm_bounded (hw.mul_left (C*h^6)) hterm
  have hg := gradient_summable hkF hh hθ' hσ
  have hadd (k : Mode) : summand (fun z => (lindhard z)⁻¹) kF θ h σ k =
      summand defect kF θ h σ k + summand gradientMultiplier kF θ h σ k := by
    simp only [summand, defect]
    ring
  have hsum : quadraticForm (fun z => (lindhard z)⁻¹) kF θ h σ -
      quadraticForm gradientMultiplier kF θ h σ = quadraticForm defect kF θ h σ := by
    simp only [quadraticForm, hadd, hd.tsum_add hg, add_sub_cancel_right]
  change |_ - quadraticForm gradientMultiplier kF θ h σ| ≤ _
  rw [hsum]
  have ht := tsum_of_norm_bounded (hw.hasSum.mul_left (C*h^6)) hterm
  have hw0 : 0 ≤ ∑' k, w k := tsum_nonneg fun k => by dsimp [w]; positivity [frequencySq_nonneg k]
  have hsqrt : Real.sqrt (∑' k, w k) ≤ R := hσ.2.2
  have hR : (∑' k, w k) ≤ R^2 := by
    calc _ = (Real.sqrt (∑' k, w k))^2 := (Real.sq_sqrt hw0).symm
         _ ≤ R^2 := by gcongr
  exact ht.trans (mul_le_mul_of_nonneg_left hR (by positivity))

open Kin.Oscillation

/-- A real cosine at axial wave number 2π(n+1). -/
def cosine (n : ℕ) (a : ℝ) : Field := fun x => a * (fourier (n + 1 : ℤ) (x 0)).re

open MeasureTheory UnitAddTorus

private def axis (n : ℕ) : Mode := ![(n+1 : ℤ), 0, 0]

private theorem axial_mode (n : ℕ) (x : Torus) :
    mFourier (axis n) x = fourier (n + 1 : ℤ) (x 0) := by
  simp [axis, mFourier, Fin.prod_univ_three]

private theorem exponential_coefficient (m k : Mode) :
    mFourierCoeff (mFourier m) k = if m = k then 1 else 0 := by
  rw [← mFourierCoeff_toLp, ← mFourierBasis_repr]
  change mFourierBasis.repr (mFourierLp 2 m) k = _
  rw [← coe_mFourierBasis, HilbertBasis.repr_self, lp.single_apply]
  simp [Pi.single_apply, eq_comm]

private theorem cosine_coefficient (n : ℕ) (a : ℝ) (k : Mode) :
    fourierCoeff (cosine n a) k = (a:ℂ)/2 *
      ((if axis n = k then 1 else 0) + (if -(axis n) = k then 1 else 0)) := by
  let : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  let : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
  let m := axis n
  have hex (x : Torus) : (cosine n a x : ℂ) =
      (a:ℂ)/2*(mFourier m x + mFourier (-m) x) := by
    rw [mFourier_neg, Complex.add_conj, show mFourier m x = _ from axial_mode n x, cosine,
      Complex.ofReal_mul]
    push_cast
    ring
  have hint (l : Mode) : Integrable (fun x : Torus => mFourier (-k) x * mFourier l x) := by
    exact ((mFourier (-k)).continuous.mul (mFourier l).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc
    fourierCoeff (cosine n a) k =
        ∫ x : Torus, (a : ℂ)/2 * (mFourier (-k) x * mFourier m x +
            mFourier (-k) x * mFourier (-m) x) := by
      unfold fourierCoeff mFourierCoeff
      apply integral_congr_ae
      filter_upwards with x
      rw [smul_eq_mul, hex]
      ring
    _ = (a:ℂ)/2*(mFourierCoeff (mFourier m) k + mFourierCoeff (mFourier (-m)) k) := by
      rw [integral_const_mul, integral_add (hint m) (hint (-m))]
      rfl
    _ = _ := by rw [exponential_coefficient, exponential_coefficient]

/-- Haar orthogonality leaves exactly two coefficients a/2 at opposite axial modes. -/
theorem cosine_spectrum (n : ℕ) (a : ℝ) (w : ℝ → ℝ) :
    HasSum (fun k : Mode => w (frequencySq k) * ‖fourierCoeff (cosine n a) k‖^2)
      (w ((frequency n)^2) * a^2/2) := by
  let m := axis n
  have hd : m ≠ -m := by
    intro he
    have := congrFun he 0
    simp [m,axis] at this
    omega
  have hm : frequencySq m = (frequency n)^2 := by simp [m, axis, frequency, frequencySq, Fin.sum_univ_three]
  have hn : frequencySq (-m) = frequencySq m := by simp [frequencySq, mul_neg]
  let f := fun k : Mode => w (frequencySq k) * ‖fourierCoeff (cosine n a) k‖^2
  have hs : HasSum f (∑ k ∈ ({m,-m} : Finset Mode), f k) := by
    apply hasSum_sum_of_ne_finset_zero
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [f,cosine_coefficient,m,Ne.symm hk.1,Ne.symm hk.2]
  have hc (k : Mode) : fourierCoeff (cosine n a) k = (a:ℂ)/2 *
      ((if m = k then 1 else 0) + (if -m = k then 1 else 0)) := cosine_coefficient n a k
  convert hs using 1
  rw [Finset.sum_pair hd]
  simp [f, hc, hn, hm, hd, Ne.symm hd, div_pow, sq_abs]
  ring

private theorem cosine_smooth (n : ℕ) (a : ℝ) : Smooth (cosine n a) := by
  change ContDiff ℝ ∞ (fun x : Momentum => a * (fourier (n+1 : ℤ) ((x 0 : ℝ) : UnitAddCircle)).re)
  simp_rw [fourier_coe_apply]
  have hre : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have hcoe : ContDiff ℝ ∞ ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  have hexp : ContDiff ℝ ∞ Complex.exp := Complex.contDiff_exp
  fun_prop

private theorem cosine_ball (n : ℕ) {s t : ℝ} (ht : 0 ≤ t) (hst : s ≤ t) :
    InSobolevBall s (Real.sqrt ((2 : ℝ)^t)) (cosine n ((frequency n)^(-t))) := by
  let K := frequency n
  have hK : 0 < K := frequency_pos n
  have hK₁ : 1 ≤ K := by
    change 1 ≤ 2*Real.pi*(↑n+1)
    nlinarith [Real.pi_gt_three, mul_nonneg Real.pi_pos.le (Nat.cast_nonneg (α := ℝ) n)]
  have hs := cosine_spectrum n (K^(-t)) (fun F => (1+F)^s)
  refine ⟨?_, hs.summable, ?_⟩
  · exact continuous_const.mul (Complex.continuous_re.comp
      ((fourier (n+1 : ℤ)).continuous.comp (continuous_apply 0)))
  · rw [hs.tsum_eq]
    apply Real.sqrt_le_sqrt
    have hp : (1+K^2)^s ≤ (2*K^2)^t :=
      (Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg K]) hst).trans
        (Real.rpow_le_rpow (by positivity) (by nlinarith [sq_nonneg (K-1)]) ht)
    have hprod : (2*K^2)^t * (K^(-t))^2 = (2 : ℝ)^t := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg K),
        Real.rpow_neg hK.le, ← Real.rpow_ofNat K 2, ← Real.rpow_mul hK.le,
        mul_comm (2 : ℝ) t, Real.rpow_mul hK.le, Real.rpow_ofNat]
      field_simp [(Real.rpow_pos_of_pos hK t).ne']
    change (1+K^2)^s * (K^(-t))^2/2 ≤ _
    have hb := (mul_le_mul_of_nonneg_right hp (sq_nonneg (K^(-t)))).trans_eq hprod
    linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) t]

private theorem cosine_value (n : ℕ) {kF : ℝ} (hkF : 0 < kF)
    (θ a : ℝ) (m : ℝ → ℝ) :
    let h := scale (2*kF) n
    quadraticForm m kF θ h (cosine n a) = factor kF*h^(2*θ)*m 1*a^2/2 := by
  let h := scale (2*kF) n
  have hz : zValue h kF ((frequency n)^2) = 1 := by
    rw [zValue, Real.sqrt_sq (frequency_pos n).le, scale_frequency, div_self (by positivity)]
  have hs := cosine_spectrum n a (fun F => factor kF*h^(2*θ)*m (zValue h kF F))
  simpa only [quadraticForm, summand, hz] using hs.tsum_eq

/-- Necessity in Remark 1.3, even if the uniform estimate is only imposed on smooth tests. -/
theorem necessary_exponent {ρ₀ θ s : ℝ} (hρ₀ : 0 < ρ₀)
    (hθ : 0 < θ) (hθ' : θ < 1/2)
    (H : ∀ R > 0, ∃ C > 0, ∃ h₀ > 0, ∀ h, 0 < h → h ≤ h₀ →
      ∀ σ, Smooth σ → InSobolevBall s R σ →
      |quadraticForm (fun z => (lindhard z)⁻¹) (fermiWaveNumber ρ₀) θ h σ -
        quadraticForm gradientMultiplier (fermiWaveNumber ρ₀) θ h σ| ≤ C*h^6) :
    3-θ ≤ s := by
  by_contra! hlow
  let kF := fermiWaveNumber ρ₀
  let L := 2*kF
  let t := max s 0
  let q := 2*(θ+t)
  have hkF : 0 < kF := by dsimp [kF,fermiWaveNumber]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have hfac : 0 < factor kF := by dsimp [factor]; positivity
  have ht : 0 ≤ t := le_max_right _ _
  have ht' : t < 3-θ := max_lt hlow (by linarith)
  have hq : 0 < 6-q := by dsimp [q]; linarith
  let A := factor kF*(22/45)/2*(L^(-t))^2
  have hA : 0 < A := by dsimp [A]; positivity
  obtain ⟨C, hC, h₀, hh₀, hbound⟩ := H (Real.sqrt ((2 : ℝ)^t)) (by positivity)
  have hzero := ((scale_tendsto_zero L).rpow_const_nhds_zero hq).const_mul C
  rw [mul_zero] at hzero
  obtain ⟨n, hn, hsmall⟩ :=
    (((scale_tendsto_zero L).eventually_le_const hh₀).and (hzero.eventually_lt_const hA)).exists
  let h := scale L n
  let a := (frequency n)^(-t)
  have hh : 0 < h := scale_pos hL n
  have hu := hbound h hh hn _ (cosine_smooth n a) (cosine_ball n ht (le_max_left s 0))
  change |quadraticForm _ kF θ (scale (2*kF) n) _ - quadraticForm _ kF θ _ _| ≤ _ at hu
  rw [cosine_value n hkF θ a _, cosine_value n hkF θ a _] at hu
  have h2 : h^(2*θ) = (h^θ)^2 := by rw [mul_comm (2 : ℝ), Real.rpow_mul hh.le, Real.rpow_ofNat]
  have hval : factor kF*h^(2*θ)*(lindhard 1)⁻¹*a^2/2 -
      factor kF*h^(2*θ)*gradientMultiplier 1*a^2/2 = A*h^q := by
    calc
      _ = factor kF*(22/45)/2*(h^θ*a)^2 := by
        rw [h2]
        norm_num [lindhard, gradientMultiplier]
        ring
      _ = _ := by
        change _*(scale L n ^ θ * frequency n ^ (-t))^2 = _
        rw [← amplitude_eq hL n, amplitude_sq hL n]
        dsimp [A, q, h]
        ring
  change |factor kF*h^(2*θ)*(lindhard 1)⁻¹*a^2/2 -
      factor kF*h^(2*θ)*gradientMultiplier 1*a^2/2| ≤ C*h^6 at hu
  rw [hval, abs_of_pos (mul_pos hA (Real.rpow_pos_of_pos hh _))] at hu
  have hre : h^6 = h^q*h^(6-q) := by rw [← Real.rpow_add hh, add_sub_cancel, Real.rpow_ofNat]
  rw [hre] at hu
  have hlt : (C*h^(6-q))*h^q < A*h^q := mul_lt_mul_of_pos_right hsmall (Real.rpow_pos_of_pos hh _)
  linarith only [hu, show C*(h^q*h^(6-q)) < A*h^q by linarith only [hlt]]

end Kin.LinearResponse
