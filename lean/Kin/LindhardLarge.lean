module

public import Kin.LindhardFunction
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The large-frequency Lindhard bound

For x = 1/z in (0,1), the bound reduces to a logarithmic inequality.
Differentiating its remainder leaves the elementary lower bound
log((1+x)/(1-x)) ≥ 2x.
-/

@[expose] public section
noncomputable section

open Set
namespace Kin.LinearResponse

private def logRatio (x : ℝ) := Real.log (1+x) - Real.log (1-x)

private theorem ratio_deriv {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    HasDerivAt logRatio (2/(1-x^2)) x := by
  have p : 0 < 1+x := by linarith [hx.1]
  have m : 0 < 1-x := sub_pos.mpr hx.2
  have H := (((hasDerivAt_id x).const_add 1).log p.ne').sub
    (((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x)).log m.ne')
  have nz : 1-x^2 ≠ 0 := by nlinarith [mul_pos p m]
  convert H using 1
  · rfl
  · simp only [id_eq,Pi.sub_apply,zero_sub]
    field_simp [nz,p.ne',m.ne']
    ring

private theorem from_zero {f d : ℝ → ℝ}
    (hd : ∀ t ∈ Ico (0:ℝ) 1, HasDerivAt f (d t) t)
    (hp : ∀ t ∈ Ico (0:ℝ) 1, 0 ≤ d t) {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    f 0 ≤ f x := by
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico (0:ℝ) 1)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
    (fun t ht => hp t (interior_subset ht))
  exact hm (by norm_num) hx hx.1

private theorem log_lower {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) : 2*x ≤ logRatio x := by
  let f := fun t => logRatio t-2*t
  have der (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : HasDerivAt f (2/(1-t^2)-2) t := by
    simpa [f,Pi.sub_def] using (ratio_deriv ht).sub ((hasDerivAt_id t).const_mul 2)
  have nonneg (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : 0 ≤ 2/(1-t^2)-2 := by
    have H : 0 < 1-t^2 := by nlinarith [mul_pos (sub_pos.mpr ht.2) (show 0 < 1+t by linarith [ht.1])]
    apply sub_nonneg.mpr
    rw [le_div_iff₀ H]
    nlinarith [sq_nonneg t]
  have H := from_zero der nonneg hx
  simpa [f,logRatio] using H

private theorem cubic_remainder {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    0 ≤ 2*x - (1-x^2)*logRatio x - 4*x^3/3 := by
  let f := fun t => 2*t-(1-t^2)*logRatio t-4*t^3/3
  have der (t : ℝ) (ht : t ∈ Ico (0:ℝ) 1) : HasDerivAt f (2*t*(logRatio t-2*t)) t := by
    have H := (((hasDerivAt_id t).const_mul 2).sub
      (((hasDerivAt_const t (1:ℝ)).sub ((hasDerivAt_id t).pow 2)).mul (ratio_deriv ht))).sub
      ((((hasDerivAt_id t).pow 3).const_mul 4).div_const 3)
    have nz : 1-t^2 ≠ 0 := by nlinarith [mul_pos (sub_pos.mpr ht.2) (show 0 < 1+t by linarith [ht.1])]
    convert H using 1
    · rfl
    · dsimp
      field_simp [nz]
      ring
  have H := from_zero der (fun t ht => mul_nonneg (mul_nonneg (by norm_num) ht.1)
    (sub_nonneg.mpr (log_lower ht))) hx
  simpa [f,logRatio] using H

/-- Beyond the Kohn anomaly the Lindhard function is bounded below by
the first term of its large-momentum expansion. -/
theorem lindhard_large {z : ℝ} (hz : 1 < z) : 1/(3*z^2) ≤ lindhard z := by
  let x := z⁻¹
  have zp : 0 < z := by linarith
  have xp : 0 < x := inv_pos.mpr zp
  have xl : x < 1 := (inv_lt_one₀ zp).mpr hz
  have R := cubic_remainder (x := x) ⟨xp.le,xl⟩
  have hlog : Real.log |(1+z)/(1-z)| = logRatio x := by
    have hn : (1+z)/(1-z) < 0 := div_neg_of_pos_of_neg (by linarith) (by linarith)
    rw [abs_of_neg hn, logRatio,← Real.log_div (by linarith : 1+x ≠ 0) (sub_ne_zero.mpr xl.ne')]
    congr 1
    dsimp [x]
    field_simp [zp.ne',sub_ne_zero.mpr hz.ne]
    ring
  have weight : (1-z^2)/(4*z) = -(1-x^2)/(4*x) := by
    dsimp [x]
    field_simp
    ring
  have leading : 1/(3*z^2) = x^2/3 := by dsimp [x]; ring
  rw [leading,lindhard,ite_eq_right zp.ne',ite_eq_right hz.ne',hlog,weight]
  apply (mul_le_mul_iff_of_pos_right (show 0 < 4*x by positivity)).mp
  field_simp [xp.ne'] at ⊢
  linarith only [R]

/-- Fourth-power control of the inverse-multiplier defect at large frequency. -/
theorem lindhard_defect_large {z : ℝ} (hz : 1 < z) : |defect z| ≤ 3*z^4 := by
  have bound := lindhard_large hz
  have zpos : 0 < z := by linarith
  have dpos : 0 < lindhard z := lt_of_lt_of_le (by positivity) bound
  have hi : (lindhard z)⁻¹ ≤ 3*z^2 := by
    have H := inv_anti₀ (show 0 < 1/(3*z^2) by positivity) bound
    simpa using H
  have z₂ : 1 ≤ z^2 := by nlinarith [sq_nonneg (z-1)]
  have z₄ : z^2 ≤ z^4 := by nlinarith only [mul_nonneg (sq_nonneg z) (sub_nonneg.mpr z₂)]
  unfold defect gradientMultiplier
  apply abs_le.mpr
  constructor <;> linarith [inv_pos.mpr dpos]

end Kin.LinearResponse
