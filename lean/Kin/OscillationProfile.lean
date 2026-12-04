module

public import Kin.Functionals
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-! # The oscillating Jacobian profiles and their semiclassical scale -/

@[expose] public section

noncomputable section

open scoped ContDiff

open Filter
open scoped Topology

namespace Kin

namespace Oscillation

/-- Indexing by n+1 keeps every frequency strictly positive. -/
def frequency (n : ℕ) : ℝ := 2 * Real.pi * ((n : ℝ) + 1)

def scale (L : ℝ) (n : ℕ) : ℝ := L / frequency n

def jacobian (n : ℕ) (a : ℝ) : Field := fun x =>
  ∏ i : Fin 3, (1 + a * (fourier (n + 1 : ℤ) (x i)).re)

def density (ρ₀ : ℝ) (n : ℕ) (a : ℝ) : Field := fun x => ρ₀ * jacobian n a x

def perturbation (ρ₀ θ h : ℝ) (n : ℕ) (a : ℝ) : Field :=
  fun x => (density ρ₀ n a x - ρ₀) / h^θ

theorem profile_perturbation {ρ₀ θ h : ℝ} (hh : 0 < h) (n : ℕ) (a : ℝ) :
    profile ρ₀ θ h (perturbation ρ₀ θ h n a) = density ρ₀ n a := by
  funext x
  unfold profile perturbation
  field_simp [(Real.rpow_pos_of_pos hh θ).ne']
  ring

theorem jacobian_smooth (n : ℕ) (a : ℝ) : Smooth (jacobian n a) := by
  change ContDiff ℝ ∞ (fun x : Momentum =>
    ∏ i : Fin 3, (1 + a * (fourier (n + 1 : ℤ) ((x i : ℝ) : UnitAddCircle)).re))
  simp_rw [fourier_coe_apply]
  have hre : ContDiff ℝ ∞ Complex.re := Complex.reCLM.contDiff
  have hcoe : ContDiff ℝ ∞ ((↑) : ℝ → ℂ) := Complex.ofRealCLM.contDiff
  have hexp : ContDiff ℝ ∞ Complex.exp := Complex.contDiff_exp
  fun_prop

theorem perturbation_smooth (ρ₀ θ h : ℝ) (n : ℕ) (a : ℝ) :
    Smooth (perturbation ρ₀ θ h n a) :=
  (((contDiff_const.mul (jacobian_smooth n a)).sub contDiff_const).div_const _)

theorem density_range {ρ₀ a : ℝ} (hρ₀ : 0 < ρ₀) (ha : 0 ≤ a) (ha' : a ≤ 1/2)
    (n : ℕ) (x : Torus) : ρ₀ / 8 ≤ density ρ₀ n a x ∧ density ρ₀ n a x ≤ 27 * ρ₀ / 8 := by
  let f := fun i : Fin 3 => 1 + a * (fourier (n + 1 : ℤ) (x i)).re
  have bounds (i : Fin 3) : 1/2 ≤ f i ∧ f i ≤ 3/2 := by
    have hc := Complex.abs_re_le_norm (fourier (n + 1 : ℤ) (x i))
    rw [fourier_apply, Circle.norm_coe] at hc
    obtain ⟨hl, hu⟩ := abs_le.mp hc
    dsimp [f]
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left hl ha]
    · nlinarith [mul_le_mul_of_nonneg_left hu ha]
  have bot : (∏ _ : Fin 3, (1/2 : ℝ)) ≤ ∏ i, f i :=
    Finset.prod_le_prod₀ (by intros; norm_num) (fun i _ => (bounds i).1)
  have top : (∏ i, f i) ≤ ∏ _ : Fin 3, (3/2 : ℝ) :=
    Finset.prod_le_prod₀ (fun i _ => by linarith [(bounds i).1]) (fun i _ => (bounds i).2)
  norm_num at bot top
  change ρ₀ / 8 ≤ ρ₀ * (∏ i, f i) ∧ ρ₀ * (∏ i, f i) ≤ 27 * ρ₀ / 8
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left bot hρ₀.le,
    mul_le_mul_of_nonneg_left top hρ₀.le]

theorem frequency_pos (n : ℕ) : 0 < frequency n := by unfold frequency; positivity

theorem scale_pos {L : ℝ} (hL : 0 < L) (n : ℕ) : 0 < scale L n :=
  div_pos hL (frequency_pos n)

theorem scale_frequency (L : ℝ) (n : ℕ) : scale L n * frequency n = L :=
  div_mul_cancel₀ _ (frequency_pos n).ne'

theorem scale_tendsto_zero (L : ℝ) : Tendsto (scale L) atTop (𝓝 0) := by
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (L / (2 * Real.pi))
  simpa only [mul_zero] using ht.congr (fun n => by simp only [scale, frequency, div_eq_mul_inv, mul_inv_rev]; ring)

/-- This equals h^θ K^(-t) when h K = L. The expression in h makes its decay explicit. -/
def amplitude (θ t L : ℝ) (n : ℕ) : ℝ := L^(-t) * (scale L n)^(θ+t)

theorem amplitude_eq {θ t L : ℝ} (hL : 0 < L) (n : ℕ) :
    amplitude θ t L n = (scale L n)^θ * (frequency n)^(-t) := by
  have hh := scale_pos hL n
  have hsplit : L^(-t) = (scale L n)^(-t) * (frequency n)^(-t) := by
    calc L^(-t) = (scale L n * frequency n)^(-t) := by rw [scale_frequency]
         _ = _ := Real.mul_rpow hh.le (frequency_pos n).le
  rw [amplitude, Real.rpow_add hh, hsplit, Real.rpow_neg hh.le]
  field_simp [(Real.rpow_pos_of_pos hh t).ne']

theorem amplitude_sq {θ t L : ℝ} (hL : 0 < L) (n : ℕ) :
    (amplitude θ t L n)^2 = (L^(-t))^2 * (scale L n)^(2*(θ+t)) := by
  rw [amplitude, mul_pow, mul_comm 2 (θ+t), Real.rpow_mul (scale_pos hL n).le]
  norm_num

end Oscillation

end Kin
