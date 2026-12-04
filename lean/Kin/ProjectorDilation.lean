module

public import Kin.DensityMismatch
public import Kin.FermiKinetics
import Mathlib.Analysis.Calculus.Deriv.CompMul

/-! # Returning projector kernel estimates to the physical cell

In Step 2 of Theorem 1.1 the normalized projector density in the dilated
variable is the lift of the physical density evaluated at `h^δ y`.
Appendix A gives the elliptic derivative estimates at parameter `h^(1-δ)`. -/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal
namespace Kin.ProjectorDilation

/-- Iterated coordinate derivatives in the dilated Euclidean variable. -/
def coordWord : List (Fin 3) → (Momentum → ℝ) → Momentum → ℝ
  | [], f => f
  | i :: I, f => fun y => deriv (fun t : ℝ => coordWord I f (y + Pi.single i t)) 0

private theorem lift_scaled_line (a : ℝ) (y : Momentum) (i : Fin 3) (t : ℝ) :
    liftPoint (a • (y + Pi.single i t)) =
      liftPoint (a • y) + Pi.single i ((a*t : ℝ) : UnitAddCircle) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [liftPoint, mul_add]
  · simp [liftPoint, Pi.single_eq_of_ne hj]

theorem coordWord_dilate (a : ℝ) (m : Field) (I : List (Fin 3)) (y : Momentum) :
    coordWord I (fun z => liftField m (a • z)) y =
      a^I.length * DensityMatching.word I m (liftPoint (a • y)) := by
  induction I generalizing y with
  | nil => simp [coordWord, DensityMatching.word, liftField]
  | cons i I ih =>
    simp only [coordWord, ih, lift_scaled_line, deriv_const_mul_field,
      DensityMatching.word, partialD, List.length_cons, pow_succ]
    let F (t : ℝ) := DensityMatching.word I m
      (liftPoint (a • y) + Pi.single i (t : UnitAddCircle))
    change a^I.length * deriv (fun t => F (a*t)) 0 = a^I.length*a*deriv F 0
    rw [deriv_comp_mul_left a F 0, mul_zero, smul_eq_mul, mul_assoc]

/-- The spatial dilation and the small parameter multiply to the physical h. -/
theorem scale_product {h : ℝ} (hh : 0 < h) (δ : ℝ) :
    h^δ * h^(1-δ) = h := by
  rw [← Real.rpow_add hh, add_sub_cancel, Real.rpow_one]

/-- The representative in the physical unit cell at which a lifted
periodic kernel can be evaluated. -/
def cellPoint (x : Torus) : Momentum := fun j => (AddCircle.equivIco 1 0 (x j) : ℝ)

/-- An order-j derivative estimated at the dilated parameter costs h⁻ʲ on
the physical cell. Taking j ≤ 4 yields the bound used for interpolation. -/
theorem physical_jet {K h δ : ℝ} {m : Field} (hh : 0 < h) (hh₁ : h ≤ 1)
    (elliptic : ∀ I : List (Fin 3), I.length ≤ 4 → ∀ y : Momentum,
      |coordWord I (fun z => liftField m (h^δ • z)) y| ≤ K/(h^(1-δ))^I.length) :
    DensityMatching.JetBound 4 m (K/h^4) := by
  intro I hI x
  let a := h^δ
  let p := h^(1-δ)
  have ha : 0 < a := Real.rpow_pos_of_pos hh _
  have hp : 0 < p := Real.rpow_pos_of_pos hh _
  let z := cellPoint x
  have hz : liftPoint z = x := funext fun _ => AddCircle.coe_equivIco
  have he := elliptic I hI (a⁻¹ • z)
  rw [coordWord_dilate, show h^δ = a from rfl, smul_inv_smul₀ ha.ne', hz,
    abs_mul, abs_of_pos (pow_pos ha _)] at he
  change a^I.length * |DensityMatching.word I m x| ≤ K/p^I.length at he
  have prod := (le_div_iff₀ (pow_pos hp _)).mp he
  have hap : a*p = h := scale_product hh δ
  have hj : |DensityMatching.word I m x| * h^I.length ≤ K := by
    rw [← hap, mul_pow]
    linarith only [prod]
  exact (le_div_iff₀ (pow_pos hh 4)).mpr
    ((mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hh.le hh₁ hI) (abs_nonneg _)).trans hj)

def lineDeriv (i : Fin 3) (f : Momentum → ℝ) (x : Momentum) :=
  deriv (fun t : ℝ => f (x + Pi.single i t)) 0

private theorem lineDeriv_dilate (i : Fin 3) (c a : ℝ) (f : Momentum → ℝ) (x : Momentum) :
    lineDeriv i (fun y => c * f (a • y)) x = c*a * lineDeriv i f (a • x) := by
  have line (t : ℝ) : a • (x + Pi.single i t) = a • x + Pi.single i (a*t) := by
    funext j
    by_cases hj : j = i
    · subst j; simp [mul_add]
    · simp [Pi.single_eq_of_ne hj]
  let F (t : ℝ) := f (a • x + Pi.single i t)
  simp only [lineDeriv, line, deriv_const_mul_field]
  change c * deriv (fun t => F (a*t)) 0 = c*a * deriv F 0
  rw [deriv_comp_mul_left a F 0, mul_zero, smul_eq_mul, mul_assoc]

/-- Mixed gradient trace of the real part of a projector kernel. -/
def mixedDiagonal (k : Momentum → Momentum → ℝ) (y : Momentum) :=
  ∑ i, lineDeriv i (fun x => lineDeriv i (k x) y) y

/-- The factor in the unitary kernel change of variables is a⁻³. -/
def physicalKernel (a : ℝ) (k : Momentum → Momentum → ℝ) (x y : Momentum) :=
  (a^3)⁻¹ * k (a⁻¹ • x) (a⁻¹ • y)

theorem mixedDiagonal_dilate (a : ℝ) (k : Momentum → Momentum → ℝ) (y : Momentum) :
    mixedDiagonal (physicalKernel a k) y = (a^5)⁻¹ * mixedDiagonal k (a⁻¹ • y) := by
  unfold mixedDiagonal physicalKernel
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [lineDeriv_dilate]
  let F (z : Momentum) := lineDeriv i (k z) (a⁻¹ • y)
  change lineDeriv i (fun x => ((a^3)⁻¹*a⁻¹) * F (a⁻¹ • x)) y =
    (a^5)⁻¹ * lineDeriv i F (a⁻¹ • y)
  rw [lineDeriv_dilate]
  ring

/-- The elliptic estimate for the rescaled mixed diagonal and the unitary
kernel change of variables imply a uniform bound on the physical h⁵τ. -/
theorem physical_kinetic {γ : BlochState} (G : SymmetricTransport.OrbitalGradient γ)
    {K h δ : ℝ} (hh : 0 < h) (kernel : Momentum → Momentum → ℝ)
    (dilation : ∀ᵐ x ∂cellMeasure, FermiMixture.kineticMass G 1 x =
      ENNReal.ofReal (mixedDiagonal (physicalKernel (h^δ) kernel) (cellPoint x)))
    (elliptic : ∀ y, mixedDiagonal kernel y ≤ K/(h^(1-δ))^5) :
    ∀ᵐ x ∂cellMeasure, FermiMixture.kineticMass G h x ≤ ENNReal.ofReal K := by
  filter_upwards [dilation] with x hx
  have ha := Real.rpow_pos_of_pos hh δ
  have hp := Real.rpow_pos_of_pos hh (1-δ)
  rw [mixedDiagonal_dilate, ENNReal.ofReal_mul (by positivity)] at hx
  have cancel : h^5 * ((h^δ)^5)⁻¹ * (K/(h^(1-δ))^5) = K := by
    conv_lhs => lhs; lhs; rw [← scale_product hh δ, mul_pow]
    field_simp
  calc
    FermiMixture.kineticMass G h x = ENNReal.ofReal (h^5) * FermiMixture.kineticMass G 1 x := by
      simp [FermiMixture.kineticMass]
    _ ≤ ENNReal.ofReal (h^5) * (ENNReal.ofReal (((h^δ)^5)⁻¹) * ENNReal.ofReal (K/(h^(1-δ))^5)) := by
      rw [hx]
      exact mul_le_mul_right (mul_le_mul_right (ENNReal.ofReal_le_ofReal (elliptic _)) _) _
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hh.le _),
        ← ENNReal.ofReal_mul (by positivity), cancel]

end Kin.ProjectorDilation
