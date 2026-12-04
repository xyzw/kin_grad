module

public import Kin.ShiftedPolynomial

/-! # The real Fourier projection on the physical frequency ball

Negation preserves the ball and conjugates the Fourier coefficients of a
real field. The finite synthesis is therefore real, and the real-part
operation in `fourierCut` preserves each retained coefficient. -/

@[expose] public section
noncomputable section

open scoped ContDiff

open MeasureTheory Finset ComplexConjugate
namespace Kin.TrialFourier

def retained (h δ : ℝ) (k : Mode) : Prop := frequencySq k ≤ (2*Real.pi*h^(-δ))^2

instance (h δ : ℝ) (k : Mode) : Decidable (retained h δ k) :=
  inferInstanceAs (Decidable (frequencySq k ≤ _))

theorem zero_retained (h δ : ℝ) : retained h δ 0 := by
  simpa [retained,frequencySq] using sq_nonneg (2*Real.pi*h^(-δ))

@[simp] theorem retained_neg (h δ : ℝ) (k : Mode) : retained h δ (-k) ↔ retained h δ k := by
  simp [retained,frequencySq,mul_neg]

def modes (h δ : ℝ) : Finset Mode :=
  (Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-⌈h^(-δ)⌉) ⌈h^(-δ)⌉)).filter (retained h δ)

theorem mem_modes {h δ : ℝ} (hh : 0 < h) (k : Mode) : k ∈ modes h δ ↔ retained h δ k := by
  rw [modes,Finset.mem_filter]
  refine ⟨And.right, fun hk => ⟨Fintype.mem_piFinset.mpr (fun i => ?_),hk⟩⟩
  have H := Finset.single_le_sum (f := fun j : Fin 3 => (2*Real.pi*(k j:ℝ))^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  have H' := Real.sqrt_le_sqrt (H.trans hk)
  have hr := Real.rpow_pos_of_pos hh (-δ)
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_sq (by positivity),abs_mul,abs_of_pos (by positivity : 0 < 2*Real.pi)] at H'
  have Hk := ((mul_le_mul_iff_right₀ (by positivity : 0 < 2*Real.pi)).mp H').trans (Int.le_ceil _)
  obtain ⟨hl,hu⟩ := abs_le.mp Hk
  exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩

theorem coeff_neg (v : Field) (k : Mode) : fourierCoeff v (-k) = conj (fourierCoeff v k) := by
  unfold fourierCoeff UnitAddTorus.mFourierCoeff
  rw [← integral_conj]
  simp only [smul_eq_mul, map_mul,Complex.conj_ofReal,← UnitAddTorus.mFourier_neg]

private theorem cut_real {h δ : ℝ} (hh : 0 < h) (v : Field) (x : Torus) :
    conj (∑ k ∈ modes h δ, fourierCoeff v k*UnitAddTorus.mFourier k x) =
      ∑ k ∈ modes h δ, fourierCoeff v k*UnitAddTorus.mFourier k x := by
  rw [map_sum]
  have H (k : Mode) (hk : k ∈ modes h δ) : -k ∈ modes h δ :=
    (mem_modes hh _).mpr ((retained_neg h δ k).mpr ((mem_modes hh _).mp hk))
  refine Finset.sum_bij' (fun k _ => -k) (fun k _ => -k) H H (fun k _ => neg_neg k) (fun k _ => neg_neg k) ?_
  intro k _
  rw [map_mul,coeff_neg,UnitAddTorus.mFourier_neg]

theorem finite_synthesis {h δ : ℝ} (hh : 0 < h) (v : Field) (x : Torus) :
    (fourierCut h δ v x : ℂ) = ∑ k ∈ modes h δ, fourierCoeff v k*UnitAddTorus.mFourier k x := by
  unfold fourierCut
  have he : (∑' k : Mode, if retained h δ k then fourierCoeff v k*UnitAddTorus.mFourier k x else 0) =
      ∑ k ∈ modes h δ, fourierCoeff v k*UnitAddTorus.mFourier k x := by
    rw [tsum_eq_sum (s := modes h δ) (fun k hk => ite_eq_right (fun H => hk ((mem_modes hh k).mpr H)))]
    exact Finset.sum_congr rfl fun k hk => ite_eq_left ((mem_modes hh k).mp hk)
  rw [show (∑' k : Mode, if frequencySq k ≤ (2*Real.pi*h^(-δ))^2 then fourierCoeff v k*UnitAddTorus.mFourier k x else 0) = _ from he]
  exact Complex.conj_eq_iff_re.mp (cut_real hh v x)

theorem continuous_cut {h δ : ℝ} (hh : 0 < h) (v : Field) : Continuous (fourierCut h δ v) := by
  have eq : fourierCut h δ v = fun x => (∑ k ∈ modes h δ, fourierCoeff v k*UnitAddTorus.mFourier k x).re :=
    funext fun x => by simpa only [Complex.ofReal_re] using congrArg Complex.re (finite_synthesis (δ := δ) hh v x)
  rw [eq]
  exact Complex.continuous_re.comp (continuous_finsetSum _ (fun k _ => continuous_const.mul (UnitAddTorus.mFourier k).continuous))

theorem smooth_cut {h δ : ℝ} (hh : 0 < h) (v : Field) : Smooth (fourierCut h δ v) := by
  have he : liftField (fourierCut h δ v) = fun y =>
      (∑ k ∈ modes h δ, fourierCoeff v k * FourierDilation.character 1 k y).re := by
    funext y
    have H : (fourierCut h δ v (liftPoint y) : ℂ) =
        ∑ k ∈ modes h δ, fourierCoeff v k * FourierDilation.character 1 k y := by
      rw [finite_synthesis hh]
      apply Finset.sum_congr rfl
      intro k _
      simpa using congrArg (fourierCoeff v k * ·) (FourierDilation.character_torus 1 k y)
    simpa only [liftField,Complex.ofReal_re] using congrArg Complex.re H
  unfold Smooth
  rw [he]
  apply Complex.reCLM.contDiff.comp
  apply ContDiff.sum
  intro k _
  unfold FourierDilation.character FourierDilation.phase FourierDilation.coordinateFrequency
  have hcoe : ContDiff ℝ ∞ ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  fun_prop

private theorem mode_coeff (m k : Mode) : UnitAddTorus.mFourierCoeff (UnitAddTorus.mFourier m) k =
    if m = k then 1 else 0 := by
  open UnitAddTorus in
  rw [← mFourierCoeff_toLp, ← mFourierBasis_repr]
  change UnitAddTorus.mFourierBasis.repr (UnitAddTorus.mFourierLp 2 m) k = _
  rw [← UnitAddTorus.coe_mFourierBasis, HilbertBasis.repr_self, lp.single_apply]
  simp [Pi.single_apply,eq_comm]

/-- The multiplier acts also at equality on the cutoff sphere. -/
theorem coeff_cut {h δ : ℝ} (hh : 0 < h) (v : Field) (k : Mode) :
    fourierCoeff (fourierCut h δ v) k = if retained h δ k then fourierCoeff v k else 0 := by
  let : IsProbabilityMeasure cellMeasure := cellMeasure_probability
  change (∫ x, UnitAddTorus.mFourier (-k) x * (fourierCut h δ v x : ℂ) ∂cellMeasure) = _
  simp_rw [finite_synthesis hh,Finset.mul_sum]
  rw [integral_finsetSum]
  · have H (m : Mode) : (∫ x, UnitAddTorus.mFourier (-k) x * (fourierCoeff v m*UnitAddTorus.mFourier m x) ∂cellMeasure) =
        if m = k then fourierCoeff v m else 0 := by
      simp_rw [mul_left_comm (UnitAddTorus.mFourier (-k) _) (fourierCoeff v m)]
      rw [integral_const_mul]
      change fourierCoeff v m * UnitAddTorus.mFourierCoeff (UnitAddTorus.mFourier m) k = _
      rw [mode_coeff]
      split <;> simp
    simp only [H,Finset.sum_ite_eq',mem_modes hh]
  · intro m _
    exact ((UnitAddTorus.mFourier (-k)).continuous.mul (continuous_const.mul (UnitAddTorus.mFourier m).continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem coeff_lin (f g : Field) (hf : Continuous f) (hg : Continuous g) (a b : ℝ) (k : Mode) :
    fourierCoeff (fun x => a*f x + b*g x) k = (a:ℂ)*fourierCoeff f k + (b:ℂ)*fourierCoeff g k := by
  let : IsProbabilityMeasure cellMeasure := cellMeasure_probability
  let e := UnitAddTorus.mFourier (-k)
  change (∫ x, e x * ((a*f x+b*g x : ℝ) : ℂ) ∂cellMeasure) = _
  have he x : e x * ((a*f x+b*g x : ℝ) : ℂ) =
      (a:ℂ)*(e x*(f x:ℂ)) + (b:ℂ)*(e x*(g x:ℂ)) := by push_cast; ring
  simp_rw [he]
  rw [integral_add,integral_const_mul,integral_const_mul]
  · rfl
  · exact (continuous_const.mul (e.continuous.mul (Complex.continuous_ofReal.comp hf))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact (continuous_const.mul (e.continuous.mul (Complex.continuous_ofReal.comp hg))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

end Kin.TrialFourier
