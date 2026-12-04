module

public import Kin.Basic
public import Kin.Coefficients

/-! # The three gradient functionals in equation (2) -/

@[expose] public section

noncomputable section

open MeasureTheory
namespace Kin

def normalizedLaplacian (ρ : Field) (x : Torus) : ℝ := laplacian ρ x / ρ x

def normalizedGradSq (ρ : Field) (x : Torus) : ℝ := gradSq ρ x / (ρ x)^2

def thomasFermi (ρ : Field) : ℝ := cellIntegral (fun x => Coeff.tf (ρ x))

def weizsaecker (ρ : Field) : ℝ := (1/9) * cellIntegral (gradSq (fun x => Real.sqrt (ρ x)))

def fourthOrder (ρ : Field) : ℝ :=
  cellIntegral (fun x => Coeff.hodges (ρ x) (normalizedLaplacian ρ x) (normalizedGradSq ρ x))

def gradientExpansion (h : ℝ) (ρ : Field) : ℝ :=
  thomasFermi ρ + h^2 * weizsaecker ρ + h^4 * fourthOrder ρ

theorem weizsaecker_nonneg (ρ : Field) : 0 ≤ weizsaecker ρ := by
  apply mul_nonneg (by norm_num)
  exact integral_nonneg (fun _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))

/-- The coordinate curves have ordinary derivatives for the representatives
supplied by Sobolev embedding. -/
def HasPartials (ρ : Field) : Prop :=
  ∀ (x : Torus) (i : Fin 3),
    DifferentiableAt ℝ (fun t : ℝ => ρ (x + Pi.single i (t : UnitAddCircle))) 0

theorem gradSq_sqrt {ρ : Field} (hρ : ∀ x, 0 < ρ x) (hd : HasPartials ρ) (x : Torus) :
    gradSq (fun y => Real.sqrt (ρ y)) x = gradSq ρ x / (4 * ρ x) := by
  unfold gradSq
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  have hx : ρ (x + Pi.single i ((0 : ℝ) : UnitAddCircle)) = ρ x := by simp
  have hp := ((hd x i).hasDerivAt.sqrt (hx.trans_ne (hρ x).ne')).deriv
  change (deriv _ 0)^2 = (deriv _ 0)^2 / (4 * ρ x)
  rw [hp, hx, div_pow, mul_pow, Real.sq_sqrt (hρ x).le]
  ring

theorem integrated_legendre_second {ρ : Field} (hρ : ∀ x, 0 < ρ x) (hd : HasPartials ρ) :
    cellIntegral (fun x => Coeff.legendreSecond (ρ x) (normalizedGradSq ρ x)) =
      weizsaecker ρ := by
  unfold weizsaecker cellIntegral
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [Coeff.legendreSecond_eq (hρ x), gradSq_sqrt hρ hd]
  unfold Coeff.weiz normalizedGradSq
  field_simp [(hρ x).ne']
  ring

end Kin
