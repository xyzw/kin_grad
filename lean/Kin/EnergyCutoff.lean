module

public import Kin.LocalSpectralMeasure
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.ZPow

/-! # Smooth cutoffs for the Fermi energy and the homological equation -/

@[expose] public section
noncomputable section

open scoped ContDiff Topology

namespace Kin

/-- A bump around zero with a plateau of radius a quarter of the
window width and support contained in half that width. -/
def EnergyWindow.standard (g : PolynomialRegime) : EnergyWindow g := by
  let w := g.background / 8
  have hw : 0 < w := div_pos g.background_pos (by norm_num)
  let χ : ContDiffBump (0:ℝ) :=
    ⟨w/4, w/2, by positivity, by linarith⟩
  refine ⟨w, hw, by dsimp [w]; linarith [g.background_pos], χ, χ.contDiff,
    χ.nonneg', fun _ => χ.le_one, ?_, ?_⟩
  · intro E hE
    apply χ.one_of_mem_closedBall
    simpa [Metric.mem_closedBall,Real.dist_eq,χ] using hE
  · intro E hE
    apply χ.zero_of_le_dist
    simpa [Real.dist_eq,χ] using hE.le

/-- Every polynomial regime has an energy window independently of spectral assumptions. -/
theorem EnergyWindow.nonempty (g : PolynomialRegime) : Nonempty (EnergyWindow g) :=
  ⟨standard g⟩

namespace MomentumConfinement

/-- The real even cutoff for the divisor ξ·k in the Weyl homological equation. -/
def resonanceCutoff : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, by norm_num, by norm_num⟩

theorem resonanceCutoff_smooth : ContDiff ℝ ∞ (fun x => resonanceCutoff x) :=
  resonanceCutoff.contDiff

theorem resonanceCutoff_even (x : ℝ) : resonanceCutoff (-x) = resonanceCutoff x :=
  resonanceCutoff.neg x

theorem resonanceCutoff_inner {x : ℝ} (hx : |x| ≤ 1) : resonanceCutoff x = 1 := by
  apply resonanceCutoff.one_of_mem_closedBall
  simpa [Metric.mem_closedBall, Real.dist_eq, resonanceCutoff] using hx

theorem resonanceCutoff_outer {x : ℝ} (hx : 2 ≤ |x|) : resonanceCutoff x = 0 := by
  apply resonanceCutoff.zero_of_le_dist
  simpa [Real.dist_eq, resonanceCutoff] using hx

/-- The smooth reciprocal vanishes near zero and equals 1/x for |x| ≥ 2. -/
def cutoffReciprocal (x : ℝ) : ℝ := (1 - resonanceCutoff x) / x

theorem cutoffReciprocal_inner {x : ℝ} (hx : |x| ≤ 1) : cutoffReciprocal x = 0 := by
  simp [cutoffReciprocal, resonanceCutoff_inner hx]

theorem cutoffReciprocal_outer {x : ℝ} (hx : 2 ≤ |x|) : cutoffReciprocal x = x⁻¹ := by
  simp [cutoffReciprocal, resonanceCutoff_outer hx]

theorem cutoffReciprocal_smooth : ContDiff ℝ ∞ cutoffReciprocal := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1)] with y hy
    have h : |y| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hy
    exact cutoffReciprocal_inner h.le
  · exact (contDiffAt_const.sub resonanceCutoff.contDiffAt).div contDiffAt_id hx

theorem cutoffReciprocal_cancel (x : ℝ) : x * cutoffReciprocal x = 1 - resonanceCutoff x := by
  by_cases hx : x = 0
  · subst x
    rw [resonanceCutoff_inner (by norm_num : |(0 : ℝ)| ≤ 1)]
    simp
  · dsimp [cutoffReciprocal]
    field_simp

theorem cutoffReciprocal_bound (x : ℝ) : |cutoffReciprocal x| ≤ 1 := by
  by_cases hx : |x| ≤ 1
  · simp [cutoffReciprocal_inner hx]
  · have H : 1 < |x| := lt_of_not_ge hx
    rw [cutoffReciprocal, abs_div, abs_of_nonneg (sub_nonneg.mpr resonanceCutoff.le_one)]
    apply (div_le_iff₀ (lt_trans zero_lt_one H)).2
    linarith [resonanceCutoff.nonneg' x]

/-- On the two outer rays the derivatives coincide with derivatives of 1/x.
Compactness supplies the bound on the transition interval. -/
theorem cutoffReciprocal_bounded_jet (n : ℕ) :
    BddAbove (Set.range fun x : ℝ => |iteratedDeriv n cutoffReciprocal x|) := by
  have hc := (cutoffReciprocal_smooth.continuous_iteratedDeriv n (by simp)).abs
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).bddAbove_image hc.continuousOn
  refine ⟨max C (n.factorial : ℝ), ?_⟩
  rintro _ ⟨x, rfl⟩
  by_cases hx : |x| ≤ 2
  · exact (hC (Set.mem_image_of_mem _ (abs_le.mp hx))).trans (le_max_left _ _)
  · have houter : 2 < |x| := lt_of_not_ge hx
    have heq : cutoffReciprocal =ᶠ[nhds x] (Inv.inv : ℝ → ℝ) := by
      filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds houter)] with y hy
      exact cutoffReciprocal_outer hy.le
    change |iteratedDeriv n cutoffReciprocal x| ≤ max C (n.factorial : ℝ)
    rw [heq.iteratedDeriv_eq n, iteratedDeriv_eq_iterate, iter_deriv_inv, abs_mul,
      abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_zpow,
      abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_of_le_one_right (Nat.cast_nonneg _)
      (zpow_le_one_of_nonpos₀ (by linarith) (by omega))).trans (le_max_right _ _)

/-- The scale λ is h^(-a). This formula also holds for zero divisors. -/
theorem scaled_reciprocal_cancel (scale d : ℝ) :
    d * (scale * cutoffReciprocal (scale*d)) = 1 - resonanceCutoff (scale*d) := by
  rw [← cutoffReciprocal_cancel]
  ring

/-- The generator coefficient for a residual mode with divisor d = ξ·k. -/
def homologicalCoefficient (scale d : ℝ) (r : ℂ) : ℂ :=
  (scale * cutoffReciprocal (scale*d) : ℝ) • (r / (4 * (Real.pi : ℂ) * Complex.I))

/-- Exact division of the discarded part of the mode by 4πi d. -/
theorem homologicalCoefficient_mul (scale d : ℝ) (r : ℂ) :
    (4 * (Real.pi : ℂ) * Complex.I * (d : ℂ)) * homologicalCoefficient scale d r =
      (1 - resonanceCutoff (scale*d) : ℝ) • r := by
  rw [homologicalCoefficient, ← scaled_reciprocal_cancel, Complex.real_smul, Complex.real_smul]
  push_cast
  field_simp [Real.pi_ne_zero, Complex.I_ne_zero]

end MomentumConfinement

end Kin
