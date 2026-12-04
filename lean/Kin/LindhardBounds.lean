module

public import Kin.LindhardSmall
public import Kin.LindhardLarge
public import Kin.LindhardSeries

/-! # The global inverse Lindhard multiplier estimate from Remark 1.3 -/

@[expose] public section
noncomputable section

namespace Kin.LinearResponse

/-- Quantitative version of the sixth-order coefficient displayed in Figure 1. -/
theorem lindhard_sixth_coefficient {z : ℝ} (hz : 0 ≤ z) (hs : z ≤ 1/2) :
    |defect z - (104/945)*z^6| ≤ 10*z^8 := by
  rcases eq_or_lt_of_le hz with rfl | hz
  · norm_num [defect, lindhard, gradientMultiplier]
  · exact inverse_sixth_remainder hz hs (lindhard_complement_series hz (by linarith))

/-- Two terms of the logarithmic series fix the coefficients at zero. Beyond
the Fermi threshold the lower bound on D controls its reciprocal. -/
theorem lindhard_multiplier_bound {z : ℝ} (hz : 0 ≤ z) :
    |defect z| ≤ 256 * min (z^6) (z^4) := by
  rcases eq_or_lt_of_le hz with rfl | hz
  · norm_num [defect,lindhard,gradientMultiplier]
  by_cases hu : z < 1
  · have hsmall : z^6 ≤ z^4 := by
      rw [show (6:ℕ)=4+2 by decide,pow_add]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ hz.le hu.le)
    rw [min_eq_left hsmall]
    by_cases hhalf : z ≤ 1/2
    · exact (inverse_remainder hz hhalf (lindhard_complement_series hz hu)).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hz.le 6))
    · have hD := lindhard_half_le hz hu
      have hI : (lindhard z)⁻¹ ≤ 2 := by
        simpa using inv_anti₀ (by norm_num : (0:ℝ) < 1/2) hD
      have G : gradientMultiplier z ≤ 2 := by
        unfold gradientMultiplier
        linarith [pow_le_one₀ hz.le hu.le (n := 2),pow_le_one₀ hz.le hu.le (n := 4)]
      have hg : 0 ≤ gradientMultiplier z := by unfold gradientMultiplier; positivity
      have hd : 0 ≤ (lindhard z)⁻¹ := inv_nonneg.mpr (by linarith)
      have bound : |defect z| ≤ 2 := abs_le.mpr ⟨by unfold defect; linarith,by unfold defect; linarith⟩
      have power := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (le_of_not_ge hhalf) 6
      norm_num at power
      linarith
  · have h1 : 1 ≤ z := le_of_not_gt hu
    rcases eq_or_lt_of_le h1 with rfl | h1
    · norm_num [defect_one]
    have h6 : z^4 ≤ z^6 := by
      rw [show (6:ℕ)=4+2 by decide,pow_add]
      exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1.le)
    rw [min_eq_right h6]
    exact (lindhard_defect_large h1).trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))

theorem lindhard_bound : LindhardBound := ⟨256,by norm_num,fun _ => lindhard_multiplier_bound⟩

end Kin.LinearResponse
