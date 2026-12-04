module

public import Kin.LindhardFunction
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-! # The sixth-order remainder for the inverse Lindhard multiplier at zero -/

@[expose] public section
noncomputable section

namespace Kin.LinearResponse

theorem lindhard_half_le {z : ℝ} (hz : 0 < z) (hu : z < 1) : 1/2 ≤ lindhard z := by
  have hm : 0 < 1-z := by linarith
  have hq : 1 ≤ (1+z)/(1-z) := (le_div_iff₀ hm).mpr (by linarith)
  rw [lindhard,ite_eq_right hz.ne',ite_eq_right hu.ne,abs_of_pos (zero_lt_one.trans_le hq)]
  apply le_add_of_nonneg_right
  exact mul_nonneg (div_nonneg (by nlinarith [mul_pos hz hm]) (by positivity)) (Real.log_nonneg hq)

/-- The first discrepancy in Figure 1. The tail after the third term of
the logarithmic series yields an explicit eighth-order remainder. -/
theorem inverse_sixth_remainder {z : ℝ} (hz : 0 < z) (hs : z ≤ 1/2)
    (series : HasSum (fun n : ℕ => z^(2*n+2)/((2*(n:ℝ)+1)*(2*(n:ℝ)+3))) (1-lindhard z)) :
    |defect z - (104/945)*z^6| ≤ 10*z^8 := by
  let w := fun n : ℕ => z^(2*n+2)/((2*(n:ℝ)+1)*(2*(n:ℝ)+3))
  let T := ∑' n : ℕ, w (n+3)
  let P := gradientMultiplier z + (104/945)*z^6
  let R := (823/14175:ℝ) + (176/14175)*z^2 + (104/33075)*z^4
  have terms (n : ℕ) : 0 ≤ w n := by dsimp [w]; positivity
  have hT : 0 ≤ T := tsum_nonneg fun n => terms (n+3)
  have hhalf : z^2 ≤ 1/2 := by nlinarith [mul_nonneg hz.le (sub_nonneg.mpr hs)]
  have geom := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1:ℝ)/2 < 1)).mul_left (z^8)
  have hsumm : Summable w := series.summable
  have hsplit := (hsumm.sum_add_tsum_nat_add 3).trans series.tsum_eq
  have first : ∑ i ∈ Finset.range 3, w i = z^2/3+z^4/15+z^6/35 := by
    norm_num [Finset.sum_range_succ,w]
  rw [first] at hsplit
  have eqD : lindhard z = 1-z^2/3-z^4/15-z^6/35-T := by dsimp only [T]; linarith only [hsplit]
  have major (n : ℕ) : w (n+3) ≤ z^8*(1/2:ℝ)^n := by
    have d : 1 ≤ (2*((n+3:ℕ):ℝ)+1)*(2*((n+3:ℕ):ℝ)+3) := by
      push_cast; nlinarith [sq_nonneg (n:ℝ), Nat.cast_nonneg (α := ℝ) n]
    apply (div_le_self (by positivity : 0 ≤ z^(2*(n+3)+2)) d).trans
    rw [show 2*(n+3)+2 = 8+2*n by omega,pow_add,pow_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg z) hhalf n) (by positivity)
  have upper : T ≤ 2*z^8 := by
    have U := ((summable_nat_add_iff 3).mpr hsumm).tsum_le_tsum major geom.summable
    exact U.trans_eq (geom.tsum_eq.trans (by ring))
  have D := lindhard_half_le hz (by linarith)
  have z₁ : z ≤ 1 := by linarith
  have P₀ : 0 ≤ P := by dsimp [P, gradientMultiplier]; positivity
  have P₂ : P ≤ 2 := by
    dsimp [P, gradientMultiplier]
    linarith [pow_le_one₀ hz.le z₁ (n := 2), pow_le_one₀ hz.le z₁ (n := 4),
      pow_le_one₀ hz.le z₁ (n := 6)]
  have R₀ : 0 ≤ R := by dsimp [R]; positivity
  have R₁ : R ≤ 1 := by
    dsimp [R]; linarith [pow_le_one₀ hz.le z₁ (n := 2), pow_le_one₀ hz.le z₁ (n := 4)]
  have poly : 1-lindhard z * P = z^8*R + T*P := by
    rw [eqD]; dsimp [P, R, gradientMultiplier]; ring
  have nonneg : 0 ≤ 1-lindhard z*P := by rw [poly]; positivity
  have total : 1-lindhard z*P ≤ 5*z^8 := by
    rw [poly]
    linarith [mul_le_mul upper P₂ P₀ (by positivity : 0 ≤ 2*z^8),
      mul_le_mul_of_nonneg_left R₁ (pow_nonneg hz.le 8)]
  have hD : 0 < lindhard z := by linarith
  have E : defect z - (104/945)*z^6 = (1-lindhard z*P)/lindhard z := by
    dsimp [defect, P]; field_simp [hD.ne']; ring
  rw [E,abs_of_nonneg (div_nonneg nonneg hD.le)]
  exact (div_le_iff₀ hD).mpr (total.trans (by
    nlinarith [mul_le_mul_of_nonneg_left D (by positivity : 0 ≤ 10*z^8)]))

theorem inverse_remainder {z : ℝ} (hz : 0 < z) (hs : z ≤ 1/2)
    (series : HasSum (fun n : ℕ => z^(2*n+2)/((2*(n:ℝ)+1)*(2*(n:ℝ)+3))) (1-lindhard z)) :
    |defect z| ≤ 10*z^6 := by
  have H := inverse_sixth_remainder hz hs series
  have z₂ : z^2 ≤ 1/2 := by nlinarith [mul_nonneg hz.le (sub_nonneg.mpr hs)]
  have z₈ : z^8 ≤ z^6*(1/2) := by
    rw [show (8:ℕ) = 6+2 by decide, pow_add]
    exact mul_le_mul_of_nonneg_left z₂ (pow_nonneg hz.le 6)
  have tri := abs_sub_le (defect z) ((104/945)*z^6) 0
  simp only [sub_zero, abs_of_nonneg (show 0 ≤ (104/945:ℝ)*z^6 by positivity)] at tri
  linarith [pow_nonneg hz.le 6]

end Kin.LinearResponse
