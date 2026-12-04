module

public import Kin.LindhardFunction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The Lindhard power series below the Fermi threshold

Shifting the odd logarithm series by one place and subtracting gives
positive coefficients with two consecutive odd factors in the denominator. -/

@[expose] public section
noncomputable section

namespace Kin.LinearResponse

theorem lindhard_complement_series {x : ℝ} (hx : 0 < x) (h1 : x < 1) :
    HasSum (fun n : ℕ => x^(2*n+2) / ((2*(n:ℝ)+1)*(2*(n:ℝ)+3))) (1-lindhard x) := by
  let f := fun n : ℕ => x^(2*n) / (2*(n:ℝ)+1)
  let A := (2*x)⁻¹ * (Real.log (1+x)-Real.log (1-x))
  have hlog := Real.hasSum_log_sub_log_of_abs_lt_one (show |x| < 1 by rwa [abs_of_pos hx])
  have h : HasSum f A := by
    convert hlog.mul_left ((2*x)⁻¹) using 1
    funext n
    change x^(2*n)/(2*(n:ℝ)+1) = (2*x)⁻¹*(2*(1/(2*(n:ℝ)+1))*x^(2*n+1))
    rw [pow_succ]
    field_simp [hx.ne']
  have htail : HasSum (fun n => f (n+1)) (A-1) := by
    simpa [f] using (hasSum_nat_add_iff' (f := f) 1).2 h
  have H := (h.mul_left (x^2/2)).sub (htail.mul_left (1/2:ℝ))
  convert H using 1
  · funext n
    change _ = (x^2/2)*f n - (1/2)*f (n+1)
    dsimp [f]
    rw [show 2*(n+1) = 2*n+2 by omega, pow_add]
    push_cast
    have ho₁ : 2*(n:ℝ)+1 ≠ 0 := by positivity
    have ho₃ : 2*(n:ℝ)+3 ≠ 0 := by positivity
    rw [show 2*((n:ℝ)+1)+1 = 2*(n:ℝ)+3 by ring]
    field_simp
    ring
  · have hm : 0 < 1-x := sub_pos.mpr h1
    have hp : 0 < 1+x := by linarith
    rw [lindhard,ite_eq_right hx.ne',ite_eq_right h1.ne,abs_of_pos (div_pos hp hm),Real.log_div hp.ne' hm.ne']
    dsimp [A]
    field_simp [hx.ne']
    ring

end Kin.LinearResponse
