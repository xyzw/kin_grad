module

public import Kin.Potential
public import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds

/-! # The uniform H² to C⁰ estimate on the three-torus

Finite Cauchy–Schwarz bounds the absolute Fourier series. The inverse
squared Sobolev weight is summable by comparison with the product of three
one-dimensional p-series of exponent 4/3. -/

@[expose] public section
noncomputable section

open Finset
namespace Kin

private def axisEnvelope (n : ℤ) := (1+(n:ℝ)^2)^(-(2/3):ℝ)

private theorem envelope_nonneg (n : ℤ) : 0 ≤ axisEnvelope n := by unfold axisEnvelope; positivity

private theorem envelope_summable : Summable axisEnvelope := by
  have H := (hasSum_ite_eq (0:ℤ) (1:ℝ)).summable.add
    (Real.summable_abs_int_rpow (show 1 < 4/3 by norm_num))
  apply Summable.of_nonneg_of_le envelope_nonneg _ H
  intro n
  by_cases hn : n=0
  · subst n; norm_num [axisEnvelope]
  · have hn' : 0 < (n:ℝ)^2 := sq_pos_of_ne_zero (by exact_mod_cast hn)
    simp only [ite_eq_right hn,zero_add]
    calc
      axisEnvelope n ≤ ((n:ℝ)^2)^(-(2/3):ℝ) := Real.rpow_le_rpow_of_nonpos hn' (by linarith) (by norm_num)
      _ = |(n:ℝ)|^(-(4/3):ℝ) := by
        rw [← sq_abs (n:ℝ), ← Real.rpow_natCast |(n:ℝ)| 2, ← Real.rpow_mul (abs_nonneg _)]
        norm_num

private def envelope (k : Mode) : ℝ := ∏ i, axisEnvelope (k i)

private theorem product_summable : Summable envelope := by
  let A := ∑' n, axisEnvelope n
  apply summable_of_sum_le (c := A^3) (fun k => Finset.prod_nonneg (fun _ _ => envelope_nonneg _))
  intro S
  let box := fun i : Fin 3 => S.image (fun k => k i)
  have hs : S ⊆ Fintype.piFinset box := fun k hk =>
    Fintype.mem_piFinset.mpr fun i => Finset.mem_image_of_mem _ hk
  calc
    _ ≤ ∑ k ∈ Fintype.piFinset box, envelope k := Finset.sum_le_sum_of_subset_of_nonneg hs
      (fun _ _ _ => Finset.prod_nonneg (fun _ _ => envelope_nonneg _))
    _ = ∏ i, ∑ j ∈ box i, axisEnvelope j := (Finset.prod_univ_sum box (fun _ => axisEnvelope)).symm
    _ ≤ ∏ _i : Fin 3, A := Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ => envelope_nonneg _)
      (fun i _ => envelope_summable.sum_le_tsum (box i) (fun _ _ => envelope_nonneg _))
    _ = _ := by simp

private def inverseWeight (k : Mode) : ℝ := (1+frequencySq k)⁻¹

private theorem inverse_square_summable : Summable (fun k => (inverseWeight k)^2) := by
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ product_summable
  intro k
  let X := 1+frequencySq k
  have hX : 0 < X := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hcoord (i : Fin 3) : (k i:ℝ)^2 ≤ frequencySq k := by
    have H := Finset.single_le_sum (f := fun j : Fin 3 => (2*Real.pi*(k j:ℝ))^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    calc
      _ ≤ (2*Real.pi)^2*(k i:ℝ)^2 := le_mul_of_one_le_left (sq_nonneg _)
        (one_le_pow₀ (by linarith [Real.pi_gt_three] : 1 ≤ 2*Real.pi))
      _ = _ := (mul_pow ..).symm
      _ ≤ _ := H
  calc
    (inverseWeight k)^2 = (X^(-(2/3):ℝ))^3 := by
      rw [← Real.rpow_mul_natCast hX.le, show (-(2/3):ℝ)*(3:ℕ) = -(2:ℝ) by norm_num,
        Real.rpow_neg hX.le, Real.rpow_two]
      exact inv_pow X 2
    _ = ∏ _i : Fin 3, X^(-(2/3):ℝ) := by simp
    _ ≤ envelope k := Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg hX.le _)
      (fun i _ => Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 1+(k i:ℝ)^2)
        (add_le_add_right (hcoord i) 1) (by norm_num))

theorem sobolev_sup_bound : ∃ K > (0:ℝ), ∀ {R : ℝ} {f : Field}, InSobolevBall 2 R f → supSize f ≤ K*R := by
  let K := Real.sqrt (∑' k, (inverseWeight k)^2)
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  refine ⟨K+1,by linarith,?_⟩
  intro R f hf
  let B := fun k : Mode => (1+frequencySq k)*‖fourierCoeff f k‖
  have he (k : Mode) : (B k)^2 = (1+frequencySq k)^(2:ℝ)*‖fourierCoeff f k‖^2 := by
    rw [Real.rpow_two]; exact mul_pow ..
  have hs : Summable (fun k => (B k)^2) := hf.2.1.congr (fun k => (he k).symm)
  have hR : Real.sqrt (∑' k, (B k)^2) ≤ R := by simp_rw [he]; exact hf.2.2
  have finiteBound (S : Finset Mode) : ∑ k ∈ S, ‖fourierCoeff f k‖ ≤ K*R := by
    have h₁ := Real.sqrt_le_sqrt (inverse_square_summable.sum_le_tsum S (fun _ _ => sq_nonneg _))
    have h₂ := (Real.sqrt_le_sqrt (hs.sum_le_tsum S (fun _ _ => sq_nonneg _))).trans hR
    calc
      _ = ∑ k ∈ S, inverseWeight k*B k := by
        apply Finset.sum_congr rfl
        intro k _
        have hX : 0 < 1+frequencySq k := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        simp [inverseWeight,B,hX.ne']
      _ ≤ _ := (Real.sum_mul_le_sqrt_mul_sqrt S inverseWeight B).trans
        (mul_le_mul h₁ h₂ (Real.sqrt_nonneg _) hK)
  have hsum : Summable (fun k => ‖fourierCoeff f k‖) := summable_of_sum_le (fun _ => norm_nonneg _) finiteBound
  let v : C(Torus,ℂ) := ⟨fun x => (f x:ℂ),Complex.continuous_ofReal.comp hf.1⟩
  have H := UnitAddTorus.hasSum_mFourier_series_apply_of_summable (f := v) hsum.of_norm
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨x,rfl⟩
  have h := (H x).norm
  change Filter.Tendsto (fun S : Finset Mode => ‖∑ k ∈ S, fourierCoeff f k*UnitAddTorus.mFourier k x‖)
    Filter.atTop (nhds ‖(f x:ℂ)‖) at h
  rw [Complex.norm_real,Real.norm_eq_abs] at h
  have hbound : |f x| ≤ K*R := by
    apply le_of_tendsto_of_tendsto' h tendsto_const_nhds
    intro S
    apply (norm_sum_le _ _).trans
    apply le_trans _ (finiteBound S)
    apply Finset.sum_le_sum
    intro k _
    rw [norm_mul]
    apply mul_le_of_le_one_right (norm_nonneg _)
    exact ((UnitAddTorus.mFourier k).norm_coe_le_norm x).trans_eq UnitAddTorus.mFourier_norm
  linarith [((Real.sqrt_nonneg _).trans hR : 0 ≤ R)]

end Kin
