module

public import Kin.DensityMismatch
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Derivatives on coordinate lines of the torus

On the periodic lift, each torus coordinate derivative is the ordinary
Fréchet derivative evaluated at the corresponding unit coordinate vector. -/

@[expose] public section
noncomputable section

namespace Kin.DensityMatching

private def axis (i : Fin 3) : Momentum := Pi.single i 1

private theorem lift_line (y : Momentum) (i : Fin 3) (t : ℝ) :
    liftPoint (y+t • axis i) = liftPoint y + Pi.single i (t : UnitAddCircle) := by
  funext j
  by_cases hj : j=i
  · subst j; simp [liftPoint,axis]
  · simp [liftPoint,axis,Pi.single_eq_of_ne hj]

private theorem coordinate_derivative {f : Field} (hf : Differentiable ℝ (liftField f))
    (y : Momentum) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => f (liftPoint y + Pi.single i (t : UnitAddCircle)))
      (fderiv ℝ (liftField f) y (axis i)) 0 := by
  let line := fun t : ℝ => y + t • axis i
  have hline : HasDerivAt line (axis i) 0 := by
    simpa [line] using (((hasDerivAt_id (0:ℝ)).smul_const (axis i)).const_add y)
  have he : line 0 = y := by simp [line]
  have h := (hf (line 0)).hasFDerivAt.comp_hasDerivAt 0 hline
  simpa only [he,Function.comp_def,line,liftField,lift_line] using h

theorem regular_hasPartials {f : Field} (hf : Regular 1 f) : HasPartials f := by
  intro x i
  let y : Momentum := fun j => (AddCircle.equivIco 1 0 (x j) : ℝ)
  have hy : liftPoint y = x := funext fun _ => AddCircle.coe_equivIco
  rw [← hy]
  exact (coordinate_derivative (hf.differentiable (by simp)) y i).differentiableAt

/-- A coordinate derivative of a Cⁿ⁺¹ lifted field is Cⁿ on the lift. -/
theorem regular_partialD {n : ℕ} {f : Field} (hf : Regular (n+1) f) (i : Fin 3) :
    Regular n (partialD i f) := by
  have hd : Differentiable ℝ (liftField f) := hf.differentiable (by simp)
  have H : liftField (partialD i f) = fun y => fderiv ℝ (liftField f) y (axis i) :=
    funext fun y => (coordinate_derivative hd y i).deriv
  unfold Regular
  rw [H]
  exact (hf.fderiv_right (by simp)).clm_apply contDiff_const

theorem regular_hasSecondPartials {f : Field} (hf : Regular 2 f) : HasSecondPartials f where
  first := regular_hasPartials (hf.of_le (by norm_num))
  second x i := regular_hasPartials (regular_partialD (n := 1) hf i) x i

end Kin.DensityMatching
