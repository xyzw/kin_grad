module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.NormNum

/-! # The scalar Lindhard function and its fourth-order gradient approximation -/

@[expose] public section
noncomputable section
namespace Kin.LinearResponse

def lindhard (z : ℝ) : ℝ :=
  if z = 0 then 1 else if z = 1 then 1/2
  else 1/2 + (1-z^2)/(4*z) * Real.log |(1+z)/(1-z)|

def gradientMultiplier (z : ℝ) : ℝ := 1 + z^2/3 + 8*z^4/45

def defect (z : ℝ) : ℝ := (lindhard z)⁻¹ - gradientMultiplier z

theorem defect_one : defect 1 = 22/45 := by norm_num [defect, lindhard, gradientMultiplier]

/-- Global scale of the error in the inverse Lindhard multiplier. -/
def LindhardBound : Prop := ∃ A > 0, ∀ z ≥ 0, |defect z| ≤ A * min (z^6) (z^4)

end Kin.LinearResponse
