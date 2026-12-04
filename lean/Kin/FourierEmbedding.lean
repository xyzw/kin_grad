module

public import Kin.FourierDilation
public import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Weighted absolute Fourier convergence on the Sobolev ball

For the sufficient Sobolev exponent, each Fourier coefficient is bounded by
the Sobolev norm times a summable envelope, even after six derivatives. -/

@[expose] public section
noncomputable section

open Finset
namespace Kin.FourierDilation

private def axisWeight (n : ℤ) : ℝ := ((1:ℝ)+(n:ℝ)^2)⁻¹

private theorem axisWeight_nonneg (n : ℤ) : 0 ≤ axisWeight n := by unfold axisWeight; positivity

private theorem axisWeight_summable : Summable axisWeight := by
  have H := ((hasSum_ite_eq (0:ℤ) (1:ℝ)).summable).add
    (Real.summable_one_div_int_pow.mpr (by decide : 1 < 2))
  apply Summable.of_nonneg_of_le axisWeight_nonneg _ H
  intro n
  by_cases hn : n=0
  · subst n
    simp [axisWeight]
  · have hn' : 0 < (n:ℝ)^2 := sq_pos_of_ne_zero (by exact_mod_cast hn)
    simp only [ite_eq_right hn, zero_add, axisWeight, one_div]
    exact inv_anti₀ hn' (by linarith)

private def latticeWeight (k : Mode) : ℝ := ∏ i, axisWeight (k i)

private theorem latticeWeight_summable : Summable latticeWeight := by
  let A := ∑' n, axisWeight n
  apply summable_of_sum_le (c := A^3) (fun k => Finset.prod_nonneg (fun _ _ => axisWeight_nonneg _))
  intro S
  let box := fun i : Fin 3 => S.image (fun k => k i)
  have hsub : S ⊆ Fintype.piFinset box := fun k hk =>
    Fintype.mem_piFinset.mpr fun i => Finset.mem_image_of_mem _ hk
  calc
    _ ≤ ∑ k ∈ Fintype.piFinset box, latticeWeight k :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun k _ _ => Finset.prod_nonneg (fun _ _ => axisWeight_nonneg _))
    _ = ∏ i, ∑ j ∈ box i, axisWeight j := (Finset.prod_univ_sum box (fun _ => axisWeight)).symm
    _ ≤ ∏ _i : Fin 3, A := Finset.prod_le_prod₀
      (fun i _ => Finset.sum_nonneg fun _ _ => axisWeight_nonneg _)
      (fun i _ => axisWeight_summable.sum_le_tsum (box i) (fun _ _ => axisWeight_nonneg _))
    _ = _ := by simp

/-- On each mode the Sobolev norm controls the coefficient, including
the derivatives. A product of three convergent one-dimensional p-series
gives a common summable majorant. -/
private theorem mode_sobolev_bound (g : PolynomialRegime) (w : Field)
    (hw : InSobolevBall (12/g.θ) g.M w) (k : Mode) :
    sobolevWeight w k ≤ 8*g.M*latticeWeight k := by
  let F := frequencySq k
  let X := 1+F
  have hF : 0 ≤ F := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hX : 1 ≤ X := by dsimp [X]; linarith
  have hreg : (12:ℝ) ≤ 12/g.θ := (le_div_iff₀ g.theta_pos).mpr (by linarith [g.theta_lt])
  let sqw := fun k : Mode => (1+frequencySq k)^(12/g.θ)*‖fourierCoeff w k‖^2
  have hpos : ∀ j, 0 ≤ sqw j := fun j => mul_nonneg
    (Real.rpow_nonneg (show 0 ≤ 1 + frequencySq j from add_nonneg zero_le_one
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)) _) (sq_nonneg _)
  have Hsum : sqw k ≤ ∑' j, sqw j := by
    simpa only [Finset.sum_singleton] using hw.2.1.sum_le_tsum {k} (fun j _ => hpos j)
  have Hroot : Real.sqrt (∑' j, sqw j) ≤ g.M := hw.2.2
  have Hsq : ∑' j, sqw j ≤ g.M^2 := by
    rw [← Real.sq_sqrt (tsum_nonneg hpos)]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) Hroot 2
  have Hcoeff : X^6 * ‖fourierCoeff w k‖ ≤ g.M := by
    apply le_of_sq_le_sq _ g.radius_pos.le
    calc
      _ = X^12 * ‖fourierCoeff w k‖^2 := by ring
      _ ≤ sqw k := by
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        rw [← Real.rpow_natCast X 12]
        exact Real.rpow_le_rpow_of_exponent_le hX (by simpa using hreg)
      _ ≤ _ := Hsum.trans Hsq
  have hder : (1+Real.sqrt F)^6 ≤ 8*X^3 := by
    have H : (1+Real.sqrt F)^2 ≤ 2*X := by
      dsimp [X]
      nlinarith [sq_nonneg (1-Real.sqrt F),Real.sq_sqrt hF]
    calc
      _ = ((1+Real.sqrt F)^2)^3 := by ring
      _ ≤ (2*X)^3 := pow_le_pow_left₀ (sq_nonneg _) H 3
      _ = _ := by ring
  let P := ∏ i, (1+(k i:ℝ)^2)
  have hp : 0 < P := Finset.prod_pos fun _ _ => by positivity
  have hp_le : P ≤ X^3 := by
    have hπ : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
    have H (i : Fin 3) : (k i:ℝ)^2 ≤ F := by
      have h := Finset.single_le_sum (f := fun j : Fin 3 => (2*Real.pi*(k j:ℝ))^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      calc
        _ ≤ (2*Real.pi)^2 * (k i:ℝ)^2 := le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ hπ)
        _ = _ := (mul_pow ..).symm
        _ ≤ _ := h
    calc
      P ≤ ∏ _i : Fin 3, X := Finset.prod_le_prod₀ (fun _ _ => by positivity)
        (fun i _ => add_le_add_right (H i) 1)
      _ = X^3 := by simp
  have hL : latticeWeight k = P⁻¹ := by simp [latticeWeight, axisWeight, P]
  rw [hL, ← div_eq_mul_inv]
  apply (le_div_iff₀ hp).mpr
  change (1+Real.sqrt F)^6 * ‖fourierCoeff w k‖ * P ≤ _
  calc
    _ ≤ (8*X^3*‖fourierCoeff w k‖)*X^3 :=
      mul_le_mul (mul_le_mul_of_nonneg_right hder (norm_nonneg _)) hp_le hp.le
        (by have := norm_nonneg (fourierCoeff w k); positivity)
    _ = 8*(X^6*‖fourierCoeff w k‖) := by ring
    _ ≤ _ := by linarith

theorem fourierEmbedding : FourierEmbedding := by
  intro g
  let B := 8*g.M * ∑' k, latticeWeight k
  have hB : 0 ≤ B := mul_nonneg (by positivity [g.radius_pos]) (tsum_nonneg
    fun k => Finset.prod_nonneg (fun _ _ => axisWeight_nonneg _))
  refine ⟨B+1, by linarith, ?_⟩
  intro w hw
  have major := latticeWeight_summable.mul_left (8*g.M)
  have hsum : Summable (sobolevWeight w) :=
    Summable.of_nonneg_of_le (fun _ => by unfold sobolevWeight; positivity)
      (mode_sobolev_bound g w hw) major
  refine ⟨hsum, ?_⟩
  have HB : ∑' k, sobolevWeight w k ≤ B := calc
    _ ≤ ∑' k, 8*g.M*latticeWeight k := hsum.tsum_le_tsum (mode_sobolev_bound g w hw) major
    _ = B := tsum_mul_left
  linarith

/-- The order-zero estimate keeps the whole family uniformly away from the
turning surface near zero energy. -/
theorem profile_deviation {g : PolynomialRegime} {B h : ℝ} {u : Field}
    (hh : 0 < h) (H : RescaledSymbolBounds g B h u) (x : Torus) :
    |u x - g.background| ≤ h^g.θ * B := by
  obtain ⟨w, rfl, _, hbounded⟩ := H
  let y : Momentum := fun i => (AddCircle.equivIco 1 0 (x i) : ℝ)
  have hy : liftPoint y = x := by
    funext i
    exact AddCircle.coe_equivIco
  have hw := hbounded [] y (by decide)
  simp only [coordWord,dilatedLift,liftField,one_mul,hy,Complex.norm_real,Real.norm_eq_abs] at hw
  simp only [profile,add_sub_cancel_left,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hh _)]
  exact mul_le_mul_of_nonneg_left hw (Real.rpow_nonneg hh.le _)

open Filter
open scoped Topology

theorem positive_uniformly (g : PolynomialRegime) (B : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ u, RescaledSymbolBounds g B h u → ∀ x, g.background/2 < u x := by
  have hscale : Tendsto (fun h : ℝ => h^g.θ) (𝓝[>]0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.rpow_const_nhds_zero g.theta_pos
  have hsmall := hscale.mul_const B
  rw [zero_mul] at hsmall
  filter_upwards [hsmall.eventually_lt_const (show 0 < g.background/2 by linarith [g.background_pos]),
    (self_mem_nhdsWithin : Set.Ioi (0:ℝ) ∈ 𝓝[>]0)] with h hs hh
  intro u H x
  have hdev := (abs_le.mp (profile_deviation hh H x)).1
  linarith

end Kin.FourierDilation
