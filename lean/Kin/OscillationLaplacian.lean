module

public import Kin.OscillationFourier
public import Kin.CoordinateRegularity
public import Kin.FourierDilation

/-! # The spatial derivatives of the explicit oscillating Jacobian

The squared Laplacian integral contains the contributions of all six axial
Fourier modes. Only their coefficients are needed for its lower bound. -/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ComplexConjugate
namespace Kin.Oscillation

private def line (x : Torus) (i : Fin 3) (t : ℝ) : Torus := x+Pi.single i (t : UnitAddCircle)
private def factor (n : ℕ) (a : ℝ) (x : UnitAddCircle) : ℝ :=
  1+a*(fourier (n+1 : ℤ) x).re

private theorem factor_bound (n : ℕ) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2) (x : UnitAddCircle) :
    |factor n a x| ≤ 3/2 := by
  have h := (Complex.abs_re_le_norm (fourier (n+1 : ℤ) x)).trans_eq (Circle.norm_coe _)
  unfold factor
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_nonneg ha,abs_one]
  linarith [mul_le_mul_of_nonneg_left h ha]

private theorem factor_derivative (n : ℕ) (a : ℝ) (x : UnitAddCircle) :
    HasDerivAt (fun t : ℝ => factor n a (x+(t:UnitAddCircle)))
      (a*((frequency n : ℂ)*Complex.I*fourier (n+1 : ℤ) x).re) 0 := by
  let y : ℝ := AddCircle.equivIco 1 0 x
  have hy : (y : UnitAddCircle) = x := AddCircle.coe_equivIco
  have h := (hasDerivAt_fourier (1:ℝ) (n+1:ℤ) (y+0)).scomp 0
    (show HasDerivAt (fun t : ℝ => y+t) 1 0 by simpa using (hasDerivAt_id (0:ℝ)).const_add y)
  have he : HasDerivAt (fun t : ℝ => fourier (n+1:ℤ) (x+(t:UnitAddCircle)))
      ((frequency n : ℂ)*Complex.I*fourier (n+1:ℤ) x) 0 := by
    convert h using 1
    · funext t
      change fourier (n+1:ℤ) (x+(t:UnitAddCircle)) = fourier (n+1:ℤ) ((y+t:ℝ):UnitAddCircle)
      rw [←hy]
      rfl
    · simp only [add_zero,hy,one_smul]; dsimp [frequency]; push_cast; ring
  exact ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt 0 he).const_mul a).const_add 1

/-- The two untouched factors in each partial derivative are at most 3/2.
Thus the explicit numerical constant can be taken to be 16. -/
theorem jacobian_gradient_bound (n : ℕ) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2) (x : Torus) :
    gradSq (jacobian n a) x ≤ 16*(a*frequency n)^2 := by
  have hp := (frequency_pos n).le
  have bound (i : Fin 3) : |partialD i (jacobian n a) x| ≤ (a*frequency n)*(3/2)^2 := by
    let b := ∏ j ∈ Finset.univ.erase i, factor n a (x j)
    have hb : |b| ≤ (3/2 : ℝ)^2 := by
      dsimp [b]
      rw [Finset.abs_prod]
      calc
        _ ≤ ∏ _j ∈ Finset.univ.erase i, (3/2 : ℝ) := Finset.prod_le_prod₀
          (fun _ _ => abs_nonneg _) (fun j _ => factor_bound n ha ha' _)
        _ = _ := by simp; norm_num
    have hl (t : ℝ) : jacobian n a (line x i t) = factor n a (x i+(t:UnitAddCircle))*b := by
      change ∏ j : Fin 3, factor n a ((line x i t) j) = _
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
      have hn (j : Fin 3) (hj : j ∈ Finset.univ.erase i) : (line x i t) j = x j := by
        simp [line,Pi.single_eq_of_ne (Finset.mem_erase.mp hj).1]
      simp only [line,Pi.add_apply,Pi.single_eq_same]
      congr 1
      exact Finset.prod_congr rfl fun j hj => congrArg (factor n a) (hn j hj)
    have he := ((factor_derivative n a (x i)).mul_const b).deriv
    change |deriv (fun t => jacobian n a (line x i t)) 0| ≤ _
    simp_rw [hl]
    rw [he,abs_mul,abs_mul,abs_of_nonneg ha]
    have hc : |((frequency n : ℂ)*Complex.I*fourier (n+1:ℤ) (x i)).re| ≤ frequency n :=
      (Complex.abs_re_le_norm _).trans_eq (by simp [abs_of_nonneg hp, fourier_apply])
    exact mul_le_mul (mul_le_mul_of_nonneg_left hc ha) hb (abs_nonneg _) (mul_nonneg ha hp)
  have bd (i : Fin 3) : (partialD i (jacobian n a) x)^2 ≤ ((a*frequency n)*(3/2)^2)^2 := by
    simpa using pow_le_pow_left₀ (abs_nonneg _) (bound i) 2
  unfold gradSq
  rw [Fin.sum_univ_three]
  linarith only [bd 0,bd 1,bd 2,sq_nonneg (a*frequency n)]

private theorem character_derivative (k : Mode) (x : Torus) (i : Fin 3) :
    HasDerivAt (fun t => UnitAddTorus.mFourier k (line x i t))
      (FourierDilation.multiplier 1 k i * UnitAddTorus.mFourier k x) 0 := by
  let y : Momentum := fun j => (AddCircle.equivIco 1 0 (x j) : ℝ)
  have hy : liftPoint y = x := funext fun _ => AddCircle.coe_equivIco
  have torus (z : Momentum) : UnitAddTorus.mFourier k (liftPoint z) = FourierDilation.character 1 k z := by
    simpa using FourierDilation.character_torus 1 k z
  have shift (t : ℝ) : liftPoint (y+Pi.single i t) = line x i t := by
    rw [←hy]
    funext j
    by_cases hj : j=i
    · subst j; simp [liftPoint,line]
    · simp [liftPoint,line,Pi.single_eq_of_ne hj]
  simpa only [←torus,hy,shift] using FourierDilation.character_hasDerivAt 1 k y i

private theorem partial_sum (f : Field) (S : Finset Mode) (c : Mode → ℂ) (hf : HasPartials f)
    (H : ∀ x, (f x : ℂ) = ∑ k ∈ S, c k*UnitAddTorus.mFourier k x) (i : Fin 3) (x : Torus) :
    (partialD i f x : ℂ) = ∑ k ∈ S, (c k*FourierDilation.multiplier 1 k i)*UnitAddTorus.mFourier k x := by
  have hreal := (hf x i).hasDerivAt.ofReal_comp
  have hc := HasDerivAt.fun_sum (u:=S) (fun k _ => (character_derivative k x i).const_mul (c k))
  change HasDerivAt (fun t : ℝ => (f (line x i t) : ℂ)) (partialD i f x : ℂ) 0 at hreal
  simp_rw [H] at hreal
  simpa [mul_assoc] using hreal.unique hc

/-- On a finite Fourier series the physical Laplacian multiplies each mode
by minus the squared frequency, including the factor (2π)². -/
private theorem laplacian_sum (f : Field) (S : Finset Mode) (c : Mode → ℂ) (hf : Smooth f)
    (H : ∀ x, (f x : ℂ) = ∑ k ∈ S, c k*UnitAddTorus.mFourier k x) (x : Torus) :
    (laplacian f x : ℂ) = ∑ k ∈ S, (-(frequencySq k : ℂ)*c k)*UnitAddTorus.mFourier k x := by
  have hd := DensityMatching.regular_hasPartials (f:=f) (hf.of_le (by simp))
  have d₂ (i : Fin 3) := partial_sum (partialD i f) S (fun k => c k*FourierDilation.multiplier 1 k i)
    (DensityMatching.regular_hasPartials (DensityMatching.regular_partialD (n:=1) (hf.of_le (by simp)) i))
    (partial_sum f S c hd H i) i x
  unfold laplacian
  push_cast
  simp_rw [d₂]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [←Finset.sum_mul]
  congr 1
  unfold FourierDilation.multiplier FourierDilation.coordinateFrequency frequencySq
  push_cast
  rw [neg_mul,Finset.sum_mul, ←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  linear_combination c k * (2*(Real.pi:ℂ)*(k i : ℂ))^2 * Complex.I_sq

/-- Orthogonality in probability Haar measure gives the norm of the finite
series without any summability or spectral-regularity hypothesis. -/
private theorem sum_square (f : Field) (S : Finset Mode) (c : Mode → ℂ)
    (H : ∀ x, (f x : ℂ) = ∑ k ∈ S, c k*UnitAddTorus.mFourier k x) :
    ∑ k ∈ S, ‖c k‖^2 = cellIntegral (fun x => (f x)^2) := by
  let : MeasureSpace UnitAddCircle := instMeasureSpaceUnitAddCircle
  let : IsProbabilityMeasure (volume : Measure UnitAddCircle) := inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
  let F : C(Torus,ℂ) := ∑ k ∈ S, c k • UnitAddTorus.mFourier k
  have hF (x : Torus) : F x = (f x : ℂ) := by simpa [F,smul_eq_mul] using (H x).symm
  have hlp : ContinuousMap.toLp 2 volume ℂ F = ∑ k ∈ S, c k • UnitAddTorus.mFourierLp 2 k := by
    simp [F,UnitAddTorus.mFourierLp]
  have orth := UnitAddTorus.orthonormal_mFourier.inner_sum c c S
  rw [←hlp,ContinuousMap.inner_toLp (μ := (volume : Measure Torus))] at orth
  have hz (k : Mode) : conj (c k)*c k = (‖c k‖^2 : ℝ) := by
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
  simp_rw [hF,hz,Complex.conj_ofReal,←Complex.ofReal_mul,←pow_two] at orth
  rw [integral_complex_ofReal,←Complex.ofReal_sum] at orth
  exact Complex.ofReal_injective orth.symm

private def signedFrequency (n : ℕ) (s : Bool) : ℤ := if s then (n:ℤ)+1 else -((n:ℤ)+1)

private theorem sign_cases (n : ℕ) (s : Bool) : signedFrequency n s = (n:ℤ)+1 ∨
    signedFrequency n s = -((n:ℤ)+1) := by cases s <;> simp [signedFrequency]

private def signedAxis (n : ℕ) : (Fin 3 × Bool) ↪ Mode where
  toFun p := Pi.single p.1 (signedFrequency n p.2)
  inj' := by
    rintro ⟨i,s⟩ ⟨j,t⟩ he
    change (Pi.single i (signedFrequency n s) : Mode) = (Pi.single j (signedFrequency n t) : Mode) at he
    have hi := congrFun he i
    rw [Pi.single_eq_same] at hi
    by_cases hij : i=j
    · subst j
      rw [Pi.single_eq_same] at hi
      cases s <;> cases t <;> simp_all [signedFrequency] <;> omega
    · rw [Pi.single_eq_of_ne hij] at hi
      rcases sign_cases n s with h|h <;> omega

private theorem freq_axis (n : ℕ) (v : Fin 3 × Bool) : frequencySq (signedAxis n v) = (frequency n)^2 := by
  rcases v with ⟨i,s⟩
  unfold frequencySq
  rw [Finset.sum_eq_single i]
  · change (2*Real.pi*(((Pi.single i (signedFrequency n s) : Mode) i : ℤ) : ℝ))^2 = _
    rw [Pi.single_eq_same]
    rcases sign_cases n s with h|h <;> rw [h] <;> push_cast <;> unfold frequency <;> ring
  · intro j _ hj
    change (2*Real.pi*(((Pi.single i (signedFrequency n s) : Mode) j : ℤ) : ℝ))^2 = 0
    simp [Pi.single_eq_of_ne hj]
  · simp

/-- The six frequencies ±(n+1)eᵢ each have density coefficient ρ₀a/2.
The other modes of the squared Laplacian integral are nonnegative. -/
theorem axialModes (ρ₀ : ℝ) (n : ℕ) (a : ℝ) :
    3/2*(ρ₀*a)^2*(frequency n)^4 ≤ cellIntegral (fun x => (laplacian (density ρ₀ n a) x)^2) := by
  let f := density ρ₀ n a
  let b := fun k : Mode => -(frequencySq k : ℂ)*fourierCoeff f k
  have smooth : Smooth f := contDiff_const.mul (jacobian_smooth n a)
  have parseval := sum_square (laplacian f) (modeCube n) b
    (laplacian_sum f _ _ smooth (density_synthesis ρ₀ n a))
  have sub : Finset.univ.map (signedAxis n) ⊆ modeCube n := by
    intro k hk
    obtain ⟨v,_,rfl⟩ := Finset.mem_map.mp hk
    exact axis_mem_modeCube n v.1 _ (sign_cases n v.2)
  have term (v : Fin 3 × Bool) : ‖b (signedAxis n v)‖^2 = (ρ₀*a/2)^2*(frequency n)^4 := by
    have H := density_coeff_axis ρ₀ n a v.1 (signedFrequency n v.2) (sign_cases n v.2)
    change fourierCoeff f (signedAxis n v) = _ at H
    dsimp only [b]
    rw [freq_axis,H,norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs,sq_abs]
    ring
  calc
    _ = ∑ k ∈ Finset.univ.map (signedAxis n), ‖b k‖^2 := by
      rw [Finset.sum_map]
      simp only [term,Finset.sum_const,Finset.card_univ,Fintype.card_prod,
        Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,Nat.cast_mul,Nat.cast_ofNat]
      ring
    _ ≤ _ := (Finset.sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _)).trans_eq parseval

end Kin.Oscillation
