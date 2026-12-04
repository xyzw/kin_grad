module

public import Kin.LocalSpectralMeasure
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Derivative bounds after the Fourier dilation

The scaled exponential of a mode k acquires the factor 2πih^δ kᵢ under a
coordinate derivative. All derivative bounds below follow from the finite
sum and the original Sobolev norm. The common constant is independent of
the Fourier bandwidth, h and the potential chosen from the class. -/

@[expose] public section
noncomputable section

open Finset
namespace Kin.FourierDilation

/-- Coordinate derivatives of a complexified lift, in the order of the word. -/
def coordWord : List (Fin 3) → (Momentum → ℂ) → Momentum → ℂ
  | [], f => f
  | i :: I, f => fun y => deriv (fun t : ℝ => coordWord I f (y + Pi.single i t)) 0

def dilatedLift (a : ℝ) (w : Field) (y : Momentum) : ℂ :=
  liftField w (fun i => a*y i)

def coordinateFrequency (a : ℝ) (k : Mode) (i : Fin 3) : ℝ := 2*Real.pi*(k i:ℝ)*a

def multiplier (a : ℝ) (k : Mode) (i : Fin 3) : ℂ := (coordinateFrequency a k i : ℂ)*Complex.I

def phase (a : ℝ) (k : Mode) (y : Momentum) := ∑ i, coordinateFrequency a k i * y i

def character (a : ℝ) (k : Mode) (y : Momentum) : ℂ := Complex.exp ((phase a k y : ℂ)*Complex.I)

theorem character_norm (a : ℝ) (k : Mode) (y : Momentum) : ‖character a k y‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem character_torus (a : ℝ) (k : Mode) (y : Momentum) :
    UnitAddTorus.mFourier k (liftPoint (fun i => a*y i)) = character a k y := by
  unfold character phase UnitAddTorus.mFourier liftPoint coordinateFrequency
  simp only [ContinuousMap.coe_mk, fourier_coe_apply, Complex.ofReal_one,div_one,← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem phase_line (a : ℝ) (k : Mode) (y : Momentum) (i : Fin 3) (t : ℝ) :
    phase a k (y + Pi.single i t) = phase a k y + coordinateFrequency a k i*t := by
  unfold phase
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, add_right_inj]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [Pi.single_eq_of_ne hji]
  · simp

theorem character_hasDerivAt (a : ℝ) (k : Mode) (y : Momentum) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => character a k (y + Pi.single i t)) (multiplier a k i*character a k y) 0 := by
  have he : HasDerivAt (fun z : ℂ => Complex.exp (multiplier a k i*z)) (multiplier a k i) 0 := by
    simpa [Function.comp_def] using! ((Complex.hasDerivAt_exp (multiplier a k i * (0:ℂ))).comp 0
      ((hasDerivAt_id (0:ℂ)).const_mul (multiplier a k i)))
  have he' := (he.comp_ofReal (z := (0:ℝ))).const_mul (character a k y)
  convert he' using 1
  · funext t
    unfold character
    rw [phase_line, Complex.ofReal_add, add_mul, Complex.exp_add]
    unfold multiplier
    push_cast
    ring_nf
  · ring

def wordMultiplier (a : ℝ) (k : Mode) (I : List (Fin 3)) : ℂ := (I.map (multiplier a k)).prod

/-- Differentiation under the finite Fourier sum, for arbitrary ordered mixed partials. -/
theorem derivative_sum (a : ℝ) (S : Finset Mode) (c : Mode → ℂ) (I : List (Fin 3)) (y : Momentum) :
    coordWord I (fun z => ∑ k ∈ S, c k * character a k z) y =
      ∑ k ∈ S, c k * wordMultiplier a k I * character a k y := by
  induction I generalizing y with
  | nil => simp [coordWord,wordMultiplier]
  | cons i I ih =>
    simp only [coordWord, ih, wordMultiplier, List.map_cons, List.prod_cons]
    have H := HasDerivAt.fun_sum (u := S) (fun k _ =>
      (character_hasDerivAt a k y i).const_mul (c k*wordMultiplier a k I))
    dsimp only [wordMultiplier] at H
    rw [H.deriv]
    apply Finset.sum_congr rfl
    intro k _
    ring

private theorem freq_component (k : Mode) (i : Fin 3) : |coordinateFrequency 1 k i| ≤ Real.sqrt (frequencySq k) := by
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [sq_abs,Real.sq_sqrt (show 0 ≤ frequencySq k from Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  simpa only [coordinateFrequency,frequencySq,mul_one] using! Finset.single_le_sum
    (f := fun j : Fin 3 => (2*Real.pi*(k j:ℝ))^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

private theorem component_le {R : ℝ} (hR : 0 ≤ R) {k : Mode}
    (hk : frequencySq k ≤ (2*Real.pi*R)^2) (i : Fin 3) : |(k i:ℝ)| ≤ R := by
  have H := (freq_component k i).trans (Real.sqrt_le_sqrt hk)
  rw [Real.sqrt_sq (by positivity), coordinateFrequency, mul_one, abs_mul,
    abs_of_pos (by positivity : 0 < 2*Real.pi)] at H
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < 2*Real.pi)).mp H

private theorem norm_word_le {a B : ℝ} {k : Mode} (hB : 0 ≤ B)
    (H : ∀ i, |coordinateFrequency a k i| ≤ B) (I : List (Fin 3)) :
    ‖wordMultiplier a k I‖ ≤ B^I.length := by
  induction I with
  | nil => simp [wordMultiplier]
  | cons i I ih =>
    change ‖multiplier a k i * wordMultiplier a k I‖ ≤ B^(I.length+1)
    rw [norm_mul, pow_succ']
    apply mul_le_mul _ ih (norm_nonneg _) hB
    simpa only [multiplier,norm_mul,Complex.norm_real,Real.norm_eq_abs,Complex.norm_I,mul_one] using H i

def sobolevWeight (w : Field) (k : Mode) : ℝ := (1+Real.sqrt (frequencySq k))^6 * ‖fourierCoeff w k‖

/-- The single Sobolev embedding used here is the weighted absolute
convergence of the Fourier series in order six (s>6+3/2). -/
def FourierEmbedding : Prop := ∀ g : PolynomialRegime, ∃ B > (0:ℝ),
  ∀ w, InSobolevBall (12/g.θ) g.M w → Summable (sobolevWeight w) ∧ ∑' k, sobolevWeight w k ≤ B

private theorem norm_coeff_le (w : Field) (k : Mode) : ‖fourierCoeff w k‖ ≤ sobolevWeight w k := by
  exact le_mul_of_one_le_left (norm_nonneg _)
    (one_le_pow₀ (by linarith [Real.sqrt_nonneg (frequencySq k)]) : 1 ≤ (1+Real.sqrt (frequencySq k))^6)

/-- A finite box carrying the full Fourier support. It may also contain
zero coefficients. -/
private theorem band_box {R : ℝ} (hR : 0 ≤ R) (w : Field)
    (hc : ∀ k, (2*Real.pi*R)^2 < frequencySq k → fourierCoeff w k = 0) :
    ∃ S : Finset Mode, ∀ k ∉ S, fourierCoeff w k = 0 := by
  let N := ⌈R⌉
  let S : Finset Mode := Fintype.piFinset (fun _ : Fin 3 => Finset.Icc (-N) N)
  refine ⟨S, ?_⟩
  intro k hk
  apply hc
  by_contra! hsmall
  apply hk
  apply Fintype.mem_piFinset.mpr
  intro i
  have HR := (component_le hR hsmall i).trans (Int.le_ceil R)
  obtain ⟨h₁,h₂⟩ := abs_le.mp HR
  apply Finset.mem_Icc.mpr
  constructor
  · exact_mod_cast h₁
  · exact_mod_cast h₂

private theorem synthesis (w : Field) (hw : Continuous w)
    (hs : Summable (sobolevWeight w)) (S : Finset Mode) (hsupp : ∀ k ∉ S, fourierCoeff w k = 0)
    (a : ℝ) :
    dilatedLift a w = fun y => ∑ k ∈ S, fourierCoeff w k * character a k y := by
  let f : C(Torus,ℂ) := ⟨fun x => (w x:ℂ), Complex.continuous_ofReal.comp hw⟩
  have hnorm : Summable (fun k => ‖fourierCoeff w k‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (norm_coeff_le w) hs
  have hinv := UnitAddTorus.hasSum_mFourier_series_apply_of_summable (f := f) hnorm.of_norm
  funext y
  let x := liftPoint (fun i => a*y i)
  calc
    dilatedLift a w y = ∑' k, fourierCoeff w k * UnitAddTorus.mFourier k x := (hinv x).tsum_eq.symm
    _ = ∑ k ∈ S, fourierCoeff w k * UnitAddTorus.mFourier k x :=
      tsum_eq_sum (fun k hk => by rw [hsupp k hk, zero_mul])
    _ = _ := Finset.sum_congr rfl (fun k _ => by rw [show UnitAddTorus.mFourier k x = _ from character_torus a k y])

/-- Bounds for the rescaled perturbation and for the original six derivatives
that control the degree-six coefficient after returning to x. -/
def RescaledSymbolBounds (g : PolynomialRegime) (B h : ℝ) (u : Field) : Prop :=
  ∃ w : Field, u = profile g.background g.θ h w ∧
    (∀ I y, ‖coordWord I (dilatedLift (h^g.δ) w) y‖ ≤ B*(2*Real.pi)^I.length) ∧
    (∀ I y, I.length ≤ 6 → ‖coordWord I (dilatedLift 1 w) y‖ ≤ B)

theorem symbol_bounds (F : FourierEmbedding) (g : PolynomialRegime) :
    ∃ B > (0:ℝ), ∀ {h u}, 0 < h → g.contains h u → RescaledSymbolBounds g B h u := by
  obtain ⟨B,hB,embed⟩ := F g
  refine ⟨B,hB,?_⟩
  intro h u hh hu
  obtain ⟨w, hprof, _, hball, hband⟩ := hu
  obtain ⟨hs,hsize⟩ := embed w hball
  obtain ⟨S,hS⟩ := band_box (Real.rpow_nonneg hh.le (-g.δ)) w hband
  have hterm (a : ℝ) (I : List (Fin 3)) (y : Momentum) :
      ‖coordWord I (dilatedLift a w) y‖ ≤ ∑ k ∈ S, ‖fourierCoeff w k‖ * ‖wordMultiplier a k I‖ := by
    rw [synthesis w hball.1 hs S hS, derivative_sum]
    apply (norm_sum_le _ _).trans
    simp only [norm_mul,character_norm,mul_one,le_refl]
  have hfin : ∑ k ∈ S, sobolevWeight w k ≤ B :=
    (hs.sum_le_tsum S (fun k _ => by unfold sobolevWeight; positivity)).trans hsize
  refine ⟨w,hprof, ?_, ?_⟩
  · intro I y
    apply (hterm _ I y).trans
    calc
      _ ≤ ∑ k ∈ S, sobolevWeight w k * (2*Real.pi)^I.length := by
        apply Finset.sum_le_sum
        intro k _
        by_cases hcoef : fourierCoeff w k = 0
        · simp [hcoef,sobolevWeight]
        have hk : frequencySq k ≤ (2*Real.pi*h^(-g.δ))^2 := le_of_not_gt (fun H => hcoef (hband k H))
        apply mul_le_mul (norm_coeff_le w k) _ (norm_nonneg _) (by unfold sobolevWeight; positivity)
        apply norm_word_le (by positivity) _ I
        intro i
        have hki := component_le (Real.rpow_nonneg hh.le _) hk i
        unfold coordinateFrequency
        rw [abs_mul,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hh _), abs_of_pos (by positivity : 0 < 2*Real.pi)]
        calc
          _ ≤ 2*Real.pi*h^(-g.δ)*h^g.δ := by gcongr
          _ = _ := by rw [mul_assoc, ← Real.rpow_add hh,neg_add_cancel,Real.rpow_zero,mul_one]
      _ = (∑ k ∈ S, sobolevWeight w k)*(2*Real.pi)^I.length := (Finset.sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hfin (by positivity)
  · intro I y hI
    apply (hterm _ I y).trans
    apply le_trans _ hfin
    apply Finset.sum_le_sum
    intro k _
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    calc
      _ ≤ (1+Real.sqrt (frequencySq k))^I.length :=
        norm_word_le (by positivity) (fun i => (freq_component k i).trans (by linarith)) I
      _ ≤ _ := pow_le_pow_right₀ (by linarith [Real.sqrt_nonneg (frequencySq k)]) hI

end Kin.FourierDilation
