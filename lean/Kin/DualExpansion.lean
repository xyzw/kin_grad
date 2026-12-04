module

public import Kin.SharpPressure
public import Kin.FermiField

/-! # The expansion at the truncated trial potential

This module implements Steps 1, 3 and 4 of the proof of Theorem 1.1.
The analytic estimates are stated for the pressure and its separate Taylor
terms. The cancellation of the linear variation, the resulting Fourier-tail
cost, and the conversion to density functionals are used below. -/

@[expose] public section

noncomputable section

open MeasureTheory
namespace Kin

/-- The uniform H² and supremum estimates on u-u₀, together with the L²
Fourier tail in Step 1 of Theorem 1.1. The L² estimate on u-u₀ is included explicitly. -/
structure CutoffBounds (A h : ℝ) (ρ u : Field) : Prop where
  partials : HasSecondPartials ρ
  sup_change : supSize (potentialChange ρ u) ≤ A * h^2
  h2_change : h2Size (potentialChange ρ u) ≤ A * h^2
  l2_change : l2Size (potentialChange ρ u) ≤ A * h^2
  l2_tail : l2Size (discardedTail h ρ u) ≤ A * h^3

/-- Analytic Taylor estimates on a bounded positive set of potentials.
The first variation of the second-order pressure coefficient is the
density correction D₂ from Lemma 2.5. -/
structure TaylorBounds (B h : ℝ) (ρ u : Field) : Prop where
  local_remainder :
    |localDual ρ u - cellIntegral (fun x => Coeff.legendreZero (ρ x)) +
      cellIntegral (quadraticCost ρ (potentialChange ρ u))| ≤
      B * supSize (potentialChange ρ u) * (l2Size (potentialChange ρ u))^2
  second_remainder :
    |pressure₂ u - pressure₂ (fermiField ρ) - cellIntegral (firstVariation ρ u)| ≤
      B * (h2Size (potentialChange ρ u))^2
  fourth_remainder :
    |pressure₄ u - pressure₄ (fermiField ρ)| ≤ B * h2Size (potentialChange ρ u)
  tail_weight :
    |cellIntegral (quadraticCost ρ (discardedTail h ρ u))| ≤
      B * (l2Size (discardedTail h ρ u))^2
  quadratic_integrable : Integrable (quadraticCost ρ (potentialChange ρ u)) cellMeasure
  variation_integrable : Integrable (firstVariation ρ u) cellMeasure
  relaxation_integrable : Integrable (relaxation ρ) cellMeasure
  tail_integrable : Integrable (quadraticCost ρ (discardedTail h ρ u)) cellMeasure
  fourth_integrable : Integrable (frozenFourthDensity ρ) cellMeasure

theorem integrated_square_completion {B h : ℝ} {ρ u : Field}
    (hp : ∀ x, 0 < ρ x) (T : TaylorBounds B h ρ u) :
    -cellIntegral (quadraticCost ρ (potentialChange ρ u)) -
      h^2 * cellIntegral (firstVariation ρ u) =
    h^4 * cellIntegral (relaxation ρ) - cellIntegral (quadraticCost ρ (discardedTail h ρ u)) := by
  have hn : Integrable (fun x => -quadraticCost ρ (potentialChange ρ u) x) cellMeasure :=
    T.quadratic_integrable.neg
  have hl : Integrable (fun x => h^2 * firstVariation ρ u x) cellMeasure :=
    T.variation_integrable.const_mul _
  have hr : Integrable (fun x => h^4 * relaxation ρ x) cellMeasure :=
    T.relaxation_integrable.const_mul _
  unfold cellIntegral
  rw [← integral_neg, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub hn hl, ← integral_sub hr T.tail_integrable]
  apply integral_congr_ae
  filter_upwards with x
  have hb : 0 < compressibility ρ x :=
    div_pos (mul_pos (by norm_num) (hp x)) (mul_pos (by norm_num) (Coeff.fermiPotential_pos (hp x)))
  have hv : potentialChange ρ u x =
      -(h^2 * d₂ ρ x / compressibility ρ x) + discardedTail h ρ u x := by
    unfold potentialChange discardedTail uncutPotential
    ring
  unfold quadraticCost firstVariation relaxation
  rw [hv]
  convert Coeff.complete_square h (d₂ ρ x) (compressibility ρ x)
    (discardedTail h ρ u x) hb.ne' using 1
  ring

private theorem integrated_fourth_eq {B h : ℝ} {ρ u : Field} (hp : ∀ x, 0 < ρ x)
    (T : TaylorBounds B h ρ u) :
    cellIntegral (relaxation ρ) - cellIntegral (frozenFourthDensity ρ) = fourthOrder ρ := by
  unfold cellIntegral fourthOrder
  rw [← integral_sub T.relaxation_integrable T.fourth_integrable]
  apply integral_congr_ae
  filter_upwards with x
  exact Coeff.legendreFourth_eq (hp x)

/-- A constant for the pressure error, three Taylor remainders and the
quadratic contribution of the discarded Fourier tail. -/
def dualErrorConstant (A B P : ℝ) : ℝ := P + B * (A^3 + 2*A^2 + A)

/-- Steps 3–4. All inputs are bounds at a potential or on its displacement. -/
theorem dual_gradient_expansion {A B P h : ℝ} {ρ u : Field}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hh : 0 < h) (hp : ∀ x, 0 < ρ x) (F : CutoffBounds A h ρ u)
    (S : SharpPressureBound P h u) (T : TaylorBounds B h ρ u) :
    |dualEnergy h ρ u - gradientExpansion h ρ| ≤ dualErrorConstant A B P * h^6 := by
  have sqL := pow_le_pow_left₀ (Real.sqrt_nonneg _) F.l2_change 2
  have sqH := pow_le_pow_left₀ (Real.sqrt_nonneg _) F.h2_change 2
  have sqTail := pow_le_pow_left₀ (Real.sqrt_nonneg _) F.l2_tail 2
  have e₀ := T.local_remainder.trans
    (mul_le_mul (mul_le_mul_of_nonneg_left F.sup_change hB) sqL (sq_nonneg _)
      (mul_nonneg hB (mul_nonneg hA (sq_nonneg h))))
  have e₂ := mul_le_mul_of_nonneg_left
    (T.second_remainder.trans (mul_le_mul_of_nonneg_left sqH hB)) (sq_nonneg h)
  have e₄ := mul_le_mul_of_nonneg_left
    (T.fourth_remainder.trans (mul_le_mul_of_nonneg_left F.h2_change hB)) (pow_nonneg hh.le 4)
  have eTail := T.tail_weight.trans (mul_le_mul_of_nonneg_left sqTail hB)
  have eSquare := integrated_square_completion hp T
  have eFourth := integrated_fourth_eq hp T
  have eZero : cellIntegral (fun x => Coeff.legendreZero (ρ x)) = thomasFermi ρ := by
    unfold thomasFermi
    congr 1
    funext x
    exact Coeff.legendreZero_eq (hp x)
  have eSecond : frozen₂ ρ = -weizsaecker ρ :=
    congrArg Neg.neg (integrated_legendre_second hp F.partials.first)
  rw [eZero] at e₀
  rw [pressure₂_fermi hp F.partials.first, eSecond] at e₂
  rw [pressure₄_fermi hp F.partials] at e₄
  rw [← abs_of_nonneg (sq_nonneg h), ← abs_mul] at e₂
  rw [← abs_of_nonneg (pow_nonneg hh.le 4), ← abs_mul] at e₄
  simp only [abs_of_nonneg (sq_nonneg h), abs_of_nonneg (pow_nonneg hh.le 4)] at e₂ e₄
  have hFourth := congrArg (h^4 * ·) eFourth
  unfold SharpPressureBound at S
  unfold gradientExpansion dualErrorConstant dualEnergy
  unfold localDual at e₀
  rcases abs_le.mp S with ⟨s₁,s₂⟩
  rcases abs_le.mp e₀ with ⟨a₁,a₂⟩
  rcases abs_le.mp e₂ with ⟨b₁,b₂⟩
  rcases abs_le.mp e₄ with ⟨c₁,c₂⟩
  rcases abs_le.mp eTail with ⟨t₁,t₂⟩
  apply abs_le.mpr
  constructor <;> linarith only [s₁,s₂,a₁,a₂,b₁,b₂,c₁,c₂,t₁,t₂,eSquare,hFourth]

end Kin
