module

public import Kin.OscillationProfile
public import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Fourier coefficients of the oscillatory Jacobian

Each circle factor has three coefficients. Fubini gives their product on
the torus, hence the mean, the six axial amplitudes, and the uniform
Sobolev bound for the perturbations in Proposition 1.2. -/

@[expose] public section
noncomputable section

open MeasureTheory Finset ComplexConjugate
namespace Kin.Oscillation

def axisCoeff (n : ℕ) (a : ℝ) (z : ℤ) : ℝ :=
  if z=0 then 1 else if z=n+1 ∨ z=-(n+1 : ℤ) then a/2 else 0

def axisSet (n : ℕ) : Finset ℤ := {0,(n+1 : ℤ),-(n+1 : ℤ)}

def modeCube (n : ℕ) : Finset Mode := Fintype.piFinset (fun _ : Fin 3 => axisSet n)

theorem axis_mem_modeCube (n : ℕ) (i : Fin 3) (z : ℤ) (hz : z=n+1 ∨ z=-(n+1:ℤ)) :
    Pi.single i z ∈ modeCube n := by
  apply Fintype.mem_piFinset.mpr
  intro j
  by_cases h : j=i
  · subst j; simpa [axisSet,Pi.single_eq_same] using (Or.inr hz : z=0 ∨ z=n+1 ∨ z=-(n+1:ℤ))
  · simp [axisSet,Pi.single_eq_of_ne h]

private theorem circle_inner (k m : ℤ) : (∫ x : UnitAddCircle, fourier (-k) x*fourier m x ∂AddCircle.haarAddCircle) =
    if k=m then 1 else 0 := by
  simpa only [_root_.fourierCoeff,smul_eq_mul,Pi.single_apply] using congrFun (fourierCoeff_fourier (T := 1) m) k

private theorem factor_coeff (n : ℕ) (a : ℝ) (k : ℤ) :
    (∫ x : UnitAddCircle, fourier (-k) x * ((1+a*(fourier (n+1:ℤ) x).re : ℝ) : ℂ) ∂AddCircle.haarAddCircle) =
      (axisCoeff n a k : ℂ) := by
  let N := (n+1:ℤ)
  let A := (a/2 : ℝ)
  let term (m : ℤ) (x : UnitAddCircle) : ℂ := fourier (-k) x * fourier m x
  have ht (m : ℤ) : Integrable (term m) AddCircle.haarAddCircle :=
    ((fourier (-k)).continuous.mul (fourier m).continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he (x : UnitAddCircle) : fourier (-k) x * ((1+a*(fourier N x).re : ℝ):ℂ) =
      term 0 x + (A:ℂ)*term N x + (A:ℂ)*term (-N) x := by
    have H := Complex.add_conj (fourier N x)
    push_cast at H
    unfold term A
    rw [show fourier (-N) x = conj (fourier N x) from fourier_neg]
    simp only [fourier_zero,mul_one,Complex.ofReal_add,Complex.ofReal_one,
      Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_ofNat]
    linear_combination -(fourier (-k) x * (a:ℂ) / 2) * H
  change (∫ x : UnitAddCircle, fourier (-k) x * ((1+a*(fourier N x).re : ℝ) : ℂ) ∂AddCircle.haarAddCircle) = _
  simp_rw [he]
  rw [integral_add (f := fun x => term 0 x+(A:ℂ)*term N x) (g := fun x => (A:ℂ)*term (-N) x) ((ht 0).add ((ht N).const_mul (A:ℂ))) ((ht (-N)).const_mul (A:ℂ)),
    integral_add (ht 0) ((ht N).const_mul (A:ℂ)),integral_const_mul,integral_const_mul]
  have tm (m : ℤ) : (∫ x, term m x ∂AddCircle.haarAddCircle) = if k=m then 1 else 0 := circle_inner k m
  rw [tm,tm,tm]
  dsimp [N,A,axisCoeff]
  split_ifs <;> (try omega) <;> norm_num

theorem jacobian_coeff (n : ℕ) (a : ℝ) (k : Mode) :
    fourierCoeff (jacobian n a) k = ((∏ i, axisCoeff n a (k i) : ℝ):ℂ) := by
  change (∫ x : Torus, UnitAddTorus.mFourier (-k) x * (jacobian n a x : ℂ) ∂cellMeasure) = _
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk,Pi.neg_apply,jacobian,Complex.ofReal_prod,
    ← Finset.prod_mul_distrib]
  unfold cellMeasure
  rw [integral_fintype_prod_eq_prod (fun (i : Fin 3) (x : UnitAddCircle) =>
    fourier (-(k i)) x * ((1+a*(fourier (n+1:ℤ) x).re : ℝ):ℂ))]
  exact Finset.prod_congr rfl fun i _ => factor_coeff n a (k i)

theorem jacobian_mean (n : ℕ) (a : ℝ) : cellIntegral (jacobian n a) = 1 := by
  have H := jacobian_coeff n a 0
  change (∫ x, UnitAddTorus.mFourier (-(0:Mode)) x*(jacobian n a x:ℂ) ∂cellMeasure) = _ at H
  simpa only [neg_zero,UnitAddTorus.mFourier_zero,ContinuousMap.one_apply,one_mul,integral_complex_ofReal,
    Pi.zero_apply,axisCoeff,ite_true,Finset.prod_const_one,Complex.ofReal_inj,cellIntegral] using H

theorem density_coeff (ρ₀ : ℝ) (n : ℕ) (a : ℝ) (k : Mode) : fourierCoeff (density ρ₀ n a) k =
    ((ρ₀*∏ i, axisCoeff n a (k i) : ℝ):ℂ) := by
  have H : fourierCoeff (density ρ₀ n a) k = (ρ₀:ℂ) * fourierCoeff (jacobian n a) k := by
    change (∫ x, UnitAddTorus.mFourier (-k) x * ((ρ₀*jacobian n a x:ℝ):ℂ) ∂cellMeasure) = _
    simp only [Complex.ofReal_mul,mul_left_comm (UnitAddTorus.mFourier (-k) _) (ρ₀:ℂ),integral_const_mul]
    rfl
  rw [H,jacobian_coeff,Complex.ofReal_mul]

theorem density_coeff_axis (ρ₀ : ℝ) (n : ℕ) (a : ℝ) (i : Fin 3) (z : ℤ)
    (hz : z=n+1 ∨ z=-(n+1:ℤ)) : fourierCoeff (density ρ₀ n a) (Pi.single i z) = ((ρ₀*a/2 : ℝ):ℂ) := by
  have hn : z≠0 := by rcases hz with h|h <;> omega
  rw [density_coeff,Finset.prod_eq_single_of_mem i (Finset.mem_univ _)
    (fun j _ hj => by simp [Pi.single_eq_of_ne hj,axisCoeff]), Pi.single_eq_same]
  rw [axisCoeff,ite_eq_right hn,ite_eq_left hz,mul_div_assoc]

private theorem outside (n : ℕ) (a : ℝ) (k : Mode) (hk : k ∉ modeCube n) :
    ∏ i, axisCoeff n a (k i) = 0 := by
  have he : ¬ ∀ i, k i ∈ axisSet n := fun H => hk (Fintype.mem_piFinset.mpr H)
  obtain ⟨i,hi⟩ := not_forall.mp he
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  simp only [axisSet,Finset.mem_insert,Finset.mem_singleton] at hi
  rw [axisCoeff,ite_eq_right (not_or.mp hi).1,ite_eq_right (not_or.mp hi).2]

private theorem jacobian_cont (n : ℕ) (a : ℝ) : Continuous (jacobian n a) := by
  apply continuous_finsetProd
  intro i _
  exact continuous_const.add (continuous_const.mul (Complex.continuous_re.comp
    ((fourier (n+1:ℤ)).continuous.comp (continuous_apply i))))

theorem density_synthesis (ρ₀ : ℝ) (n : ℕ) (a : ℝ) (x : Torus) : (density ρ₀ n a x:ℂ) =
    ∑ k ∈ modeCube n, fourierCoeff (density ρ₀ n a) k * UnitAddTorus.mFourier k x := by
  let f : C(Torus,ℂ) := ⟨fun x => (density ρ₀ n a x:ℂ),Complex.continuous_ofReal.comp (continuous_const.mul (jacobian_cont n a))⟩
  have hs k (hk : k ∉ modeCube n) : fourierCoeff (density ρ₀ n a) k = 0 := by rw [density_coeff,outside n a k hk,mul_zero,Complex.ofReal_zero]
  have hm : Summable (fourierCoeff (density ρ₀ n a)) := (hasSum_sum_of_ne_finset_zero hs).summable
  have H := UnitAddTorus.hasSum_mFourier_series_apply_of_summable (f := f) hm
  calc
    _ = ∑' k, fourierCoeff (density ρ₀ n a) k * UnitAddTorus.mFourier k x := (H x).tsum_eq.symm
    _ = _ := tsum_eq_sum (fun k hk => by rw [hs k hk,zero_mul])

private theorem perturbation_coeff (ρ₀ θ h : ℝ) (n : ℕ) (a : ℝ) (k : Mode) :
    fourierCoeff (perturbation ρ₀ θ h n a) k = ((ρ₀/h^θ : ℝ):ℂ)*
      (((∏ i, axisCoeff n a (k i)) - ∏ i, axisCoeff n 0 (k i) : ℝ):ℂ) := by
  let e := UnitAddTorus.mFourier (-k)
  have he (x : Torus) : e x*(perturbation ρ₀ θ h n a x:ℂ) =
      ((ρ₀/h^θ:ℝ):ℂ)*(e x*(jacobian n a x:ℂ)- e x*(jacobian n 0 x:ℂ)) := by
    have H : jacobian n 0 x = 1 := by simp [jacobian]
    rw [H]
    unfold perturbation density
    push_cast
    ring
  change (∫ x, e x * (perturbation ρ₀ θ h n a x:ℂ) ∂cellMeasure) = _
  simp_rw [he]
  let : IsProbabilityMeasure cellMeasure := by unfold cellMeasure; infer_instance
  have hi (b : ℝ) : Integrable (fun x => e x*(jacobian n b x:ℂ)) cellMeasure :=
    (e.continuous.mul (Complex.continuous_ofReal.comp (jacobian_cont n b))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_const_mul,integral_sub (hi a) (hi 0)]
  change _*(fourierCoeff (jacobian n a) k - fourierCoeff (jacobian n 0) k) = _
  rw [jacobian_coeff,jacobian_coeff,Complex.ofReal_sub]

private theorem perturbation_outside (ρ₀ θ h : ℝ) (n : ℕ) (a : ℝ) (k : Mode) (hk : k ∉ modeCube n) :
    fourierCoeff (perturbation ρ₀ θ h n a) k = 0 := by
  rw [perturbation_coeff,outside n a k hk,outside n 0 k hk,sub_zero,Complex.ofReal_zero,mul_zero]

private theorem coeff_bound {ρ₀ θ h a : ℝ} (hρ : 0 < ρ₀) (hh : 0 < h) (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (n : ℕ) (k : Mode) : ‖fourierCoeff (perturbation ρ₀ θ h n a) k‖ ≤ (ρ₀/h^θ)*a := by
  have hm : 0 ≤ ρ₀/h^θ := div_nonneg hρ.le (Real.rpow_nonneg hh.le _)
  rw [perturbation_coeff,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hm,
    Complex.norm_real,Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ hm
  by_cases hk : k=0
  · subst k
    simpa [axisCoeff] using ha
  · obtain ⟨i,hi⟩ : ∃ i, k i ≠ 0 := by
      by_contra! h
      exact hk (funext h)
    have hzero : (∏ j, axisCoeff n 0 (k j)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      rw [axisCoeff,ite_eq_right hi]
      split <;> norm_num
    have hb (j : Fin 3) : 0 ≤ axisCoeff n a (k j) ∧ axisCoeff n a (k j) ≤ 1 := by
      unfold axisCoeff
      split_ifs <;> constructor <;> linarith
    rw [hzero,sub_zero,abs_of_nonneg (Finset.prod_nonneg (fun j _ => (hb j).1))]
    calc
      _ ≤ ∏ j : Fin 3, (if j=i then a else 1) := by
        apply Finset.prod_le_prod₀ (fun j _ => (hb j).1)
        intro j _
        by_cases hj : j=i
        · subst j
          rw [ite_eq_left rfl,axisCoeff,ite_eq_right hi]
          split <;> linarith
        · rw [ite_eq_right hj]
          exact (hb j).2
      _ = a := by simp

private theorem cube_card (n : ℕ) : (modeCube n).card = 27 := by
  have h₁ : (0:ℤ) ∉ ({(n+1:ℤ),-(n+1:ℤ)} : Finset ℤ) := by
    simp only [Finset.mem_insert,Finset.mem_singleton]; omega
  have h₂ : (n+1:ℤ) ∉ ({-(n+1:ℤ)} : Finset ℤ) := by rw [Finset.mem_singleton]; omega
  have hcard : (axisSet n).card = 3 := by
    unfold axisSet
    rw [Finset.card_insert_of_notMem h₁,Finset.card_insert_of_notMem h₂,Finset.card_singleton]
  simp [modeCube,hcard]

private theorem cube_frequency (n : ℕ) {k : Mode} (hk : k ∈ modeCube n) : frequencySq k ≤ 3*(frequency n)^2 := by
  calc
    _ ≤ ∑ _i : Fin 3, (frequency n)^2 := by
      apply Finset.sum_le_sum
      intro i _
      have H := Fintype.mem_piFinset.mp hk i
      simp only [axisSet,Finset.mem_insert,Finset.mem_singleton] at H
      rcases H with H|H|H <;> rw [H] <;> unfold frequency <;> push_cast <;> ring_nf <;> first | rfl | positivity
    _ = _ := by simp

/-- The nonzero amplitudes are bounded by ρ₀K⁻ᵗ and the physical frequencies
in the fixed 27-mode cube obey 1+|2πk|² ≤ 4K². -/
theorem fourierBall (ρ₀ θ s t : ℝ) (hρ : 0 < ρ₀) (_hθ : 0 < θ) (ht : 0 ≤ t) (hst : s ≤ t) :
    ∃ R > 0, ∀ (h : ℝ) (n : ℕ), 0 < h → h^θ*(frequency n)^(-t) ≤ 1/2 →
      InSobolevBall s R (perturbation ρ₀ θ h n (h^θ*(frequency n)^(-t))) := by
  let B := (4:ℝ)^t*ρ₀^2
  refine ⟨Real.sqrt (27*B)+1, by positivity, ?_⟩
  intro h n hh ha
  let K := frequency n
  let a := h^θ*K^(-t)
  let σ := perturbation ρ₀ θ h n a
  let W := fun k : Mode => (1+frequencySq k)^s*‖fourierCoeff σ k‖^2
  have hp : 0 < K := frequency_pos n
  have hK : 1 ≤ K := by
    dsimp [K,frequency]
    nlinarith [Real.pi_gt_three, Nat.cast_nonneg (α := ℝ) n, mul_nonneg Real.pi_pos.le (Nat.cast_nonneg (α := ℝ) n)]
  have ha₀ : 0 ≤ a := mul_nonneg (Real.rpow_nonneg hh.le _) (Real.rpow_nonneg hp.le _)
  have hs : HasSum W (∑ k ∈ modeCube n, W k) := by
    apply hasSum_sum_of_ne_finset_zero
    intro k hk
    simp [W,σ,perturbation_outside _ _ _ n a k hk]
  have bound k (hk : k ∈ modeCube n) : W k ≤ B := by
    have hc : ‖fourierCoeff σ k‖ ≤ ρ₀*K^(-t) := (coeff_bound hρ hh ha₀ ha n k).trans_eq (by
      dsimp [a]; field_simp [(Real.rpow_pos_of_pos hh θ).ne'])
    have h₁ : 1 ≤ 1+frequencySq k := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h₂ : 1+frequencySq k ≤ 4*K^2 := by nlinarith [cube_frequency n hk,one_le_pow₀ (n := 2) hK]
    have hwt := (Real.rpow_le_rpow_of_exponent_le h₁ hst).trans (Real.rpow_le_rpow (by linarith) h₂ ht)
    calc
      W k ≤ (4*K^2)^t * (ρ₀*K^(-t))^2 := mul_le_mul hwt (pow_le_pow_left₀ (norm_nonneg _) hc 2)
        (sq_nonneg _) (Real.rpow_nonneg (by positivity) _)
      _ = B := by
        rw [Real.mul_rpow (by norm_num) (sq_nonneg _),Real.rpow_neg hp.le,
          show (K^2)^t = (K^t)^2 by simp only [← Real.rpow_two, ← Real.rpow_mul hp.le, mul_comm (2:ℝ) t]]
        dsimp [B]
        field_simp [(Real.rpow_pos_of_pos hp t).ne']
  have hsum : ∑ k ∈ modeCube n, W k ≤ 27*B := by
    apply (Finset.sum_le_sum bound).trans_eq
    simp [cube_card]
  refine ⟨?_,hs.summable,?_⟩
  · exact ((continuous_const.mul (jacobian_cont n a)).sub continuous_const).div_const _
  · change Real.sqrt (∑' k, W k) ≤ _
    rw [hs.tsum_eq]
    linarith [Real.sqrt_le_sqrt hsum]

end Kin.Oscillation
