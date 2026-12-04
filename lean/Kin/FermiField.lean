module

public import Kin.Potential
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! # The chain rule at the local Fermi potential

For positive densities the coordinate derivatives of u₀ = (6π²ρ)^(2/3)
give the gradient and Laplacian entering the pressure coefficients. -/

@[expose] public section

noncomputable section

open MeasureTheory
namespace Kin

/-- Only the pure second partials enter the Laplacian in the pressure. -/
structure HasSecondPartials (ρ : Field) : Prop where
  first : HasPartials ρ
  second : ∀ (x : Torus) (i : Fin 3),
    DifferentiableAt ℝ (fun t : ℝ => partialD i ρ (x + Pi.single i (t : UnitAddCircle))) 0

private def slope (r : ℝ) : ℝ := (2/3) * Coeff.fermiPotential r / r

private def curvature (r : ℝ) : ℝ := -(2/9) * Coeff.fermiPotential r / r^2

private theorem fermi_deriv {r : ℝ} (hr : 0 < r) :
    HasDerivAt Coeff.fermiPotential (slope r) r := by
  let k := 6 * Real.pi^2
  have hk : 0 < k := by dsimp [k]; positivity
  have hlin : HasDerivAt (fun y : ℝ => k*y) k r := by
    simpa using (hasDerivAt_id r).const_mul k
  have deriv := hlin.rpow_const (p := (2/3 : ℝ)) (Or.inl (mul_pos hk hr).ne')
  convert deriv using 1
  · rfl
  unfold slope Coeff.fermiPotential
  change 2 / 3 * (k*r)^(2/3 : ℝ) / r = k * (2/3) * (k*r)^((2/3 : ℝ)-1)
  rw [Real.rpow_sub_one (mul_pos hk hr).ne']
  field_simp [hk.ne', hr.ne']

private theorem slope_deriv {r : ℝ} (hr : 0 < r) : HasDerivAt slope (curvature r) r := by
  have h := ((fermi_deriv hr).const_mul (2/3 : ℝ)).div (hasDerivAt_id r) hr.ne'
  convert h using 1
  · rfl
  unfold slope curvature
  change -(2/9) * Coeff.fermiPotential r / r^2 =
    ((2/3) * ((2/3) * Coeff.fermiPotential r / r) * r - (2/3) * Coeff.fermiPotential r * 1)/r^2
  field_simp [hr.ne']
  ring

private def coordLine (x : Torus) (i : Fin 3) (t : ℝ) : Torus :=
  x + Pi.single i (t : UnitAddCircle)

@[simp] private theorem coordLine_zero (x : Torus) (i : Fin 3) : coordLine x i 0 = x := by
  simp [coordLine]

private theorem coordinate_deriv {ρ : Field} (hd : HasPartials ρ) (x : Torus) (i : Fin 3) :
    HasDerivAt (fun t => ρ (coordLine x i t)) (partialD i ρ x) 0 := (hd x i).hasDerivAt

private theorem partial_fermi {ρ : Field} (hp : ∀ x, 0 < ρ x) (hd : HasPartials ρ)
    (x : Torus) (i : Fin 3) :
    partialD i (fermiField ρ) x = slope (ρ x) * partialD i ρ x := by
  have hd' := (fermi_deriv (hp (coordLine x i 0))).comp 0 (coordinate_deriv hd x i)
  change deriv (fun t => Coeff.fermiPotential (ρ (coordLine x i t))) 0 = _
  simpa only [Function.comp_def, coordLine_zero] using hd'.deriv

private theorem partial_partial_fermi {ρ : Field} (hp : ∀ x, 0 < ρ x) (hd : HasSecondPartials ρ)
    (x : Torus) (i : Fin 3) :
    partialD i (partialD i (fermiField ρ)) x =
      curvature (ρ x) * (partialD i ρ x)^2 + slope (ρ x) * partialD i (partialD i ρ) x := by
  have hfirst : partialD i (fermiField ρ) = fun y => slope (ρ y) * partialD i ρ y := by
    funext y
    exact partial_fermi hp hd.first y i
  rw [hfirst]
  have hs := (slope_deriv (hp (coordLine x i 0))).comp 0 (coordinate_deriv hd.first x i)
  have hg : HasDerivAt (fun t => partialD i ρ (coordLine x i t)) (partialD i (partialD i ρ) x) 0 :=
    (hd.second x i).hasDerivAt
  have hz := (hs.mul hg).deriv
  simp only [Function.comp_apply, coordLine_zero] at hz
  change deriv (fun t => slope (ρ (coordLine x i t)) * partialD i ρ (coordLine x i t)) 0 = _
  change deriv (fun t => slope (ρ (coordLine x i t)) * partialD i ρ (coordLine x i t)) 0 = _ at hz
  rw [hz]
  ring

theorem gradSq_fermi {ρ : Field} (hp : ∀ x, 0 < ρ x) (hd : HasPartials ρ) (x : Torus) :
    gradSq (fermiField ρ) x = fermiGradSq ρ x := by
  have hsum : gradSq (fermiField ρ) x = (slope (ρ x))^2 * gradSq ρ x := by
    unfold gradSq
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [partial_fermi hp hd, mul_pow]
  rw [hsum]
  unfold slope fermiGradSq Coeff.potentialGradSq fermiField normalizedGradSq
  ring

theorem laplacian_fermi {ρ : Field} (hp : ∀ x, 0 < ρ x) (hd : HasSecondPartials ρ) (x : Torus) :
    laplacian (fermiField ρ) x = fermiLaplacian ρ x := by
  have hsum : laplacian (fermiField ρ) x =
      curvature (ρ x) * gradSq ρ x + slope (ρ x) * laplacian ρ x := by
    unfold laplacian gradSq
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact partial_partial_fermi hp hd x i
  rw [hsum]
  unfold curvature slope fermiLaplacian Coeff.potentialLaplacian fermiField normalizedLaplacian
    normalizedGradSq
  ring

theorem freeDensity_fermi {r : ℝ} (hr : 0 < r) : freeDensity (Coeff.fermiPotential r) = r := by
  unfold freeDensity
  rw [max_eq_left (Coeff.fermiPotential_pos hr).le]
  unfold Coeff.fermiPotential
  rw [← Real.rpow_mul (by positivity)]
  norm_num

/-- At u₀ the integrated second-order pressure term is the frozen coefficient. -/
theorem pressure₂_fermi {ρ : Field} (hp : ∀ x, 0 < ρ x) (hd : HasPartials ρ) :
    pressure₂ (fermiField ρ) = frozen₂ ρ := by
  unfold pressure₂ frozen₂ cellIntegral
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  rw [gradSq_fermi hp hd, show freeDensity (fermiField ρ x) = ρ x from freeDensity_fermi (hp x)]
  simp [Coeff.legendreSecond, fermiGradSq, fermiField]

/-- At u₀ the integrated fourth-order pressure term is the frozen coefficient. -/
theorem pressure₄_fermi {ρ : Field} (hp : ∀ x, 0 < ρ x) (hd : HasSecondPartials ρ) :
    pressure₄ (fermiField ρ) = cellIntegral (frozenFourthDensity ρ) := by
  apply congrArg cellIntegral
  funext x
  unfold frozenFourthDensity
  rw [gradSq_fermi hp hd.first, laplacian_fermi hp hd,
    show freeDensity (fermiField ρ x) = ρ x from freeDensity_fermi (hp x)]

end Kin
