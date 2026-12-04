module

public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Identifying the short-time coefficients in Theorem 2.6

The potential and observation point are fixed. The auxiliary semiclassical
parameter tends to zero through positive values. Testing the stationary-phase
expansion and the smooth functional calculus gives two expansions of the same
scalar signal. Their coefficients are continuous on the regular energy window.
-/

@[expose] public section
noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped Topology ContDiff

namespace Kin.SpectralIdentification

/-- Every smooth test supported compactly in the window gives a scalar expansion
through each order up to J. The coefficients are independent of q, while the
remainder constant may depend on the test and order. -/
structure TestedExpansion (U : Set ℝ) (J : ℕ) (signal : (ℝ → ℝ) → ℝ → ℝ)
    (coeff : ℕ → ℝ → ℝ) : Prop where
  continuous : ∀ j ≤ J, ContinuousOn (coeff j) U
  remainder : ∀ (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    ∀ j ≤ J, (fun q : ℝ => signal φ q -
        ∑ k ∈ Finset.range (j+1), q^k * ∫ z, φ z * coeff k z) =O[𝓝[>] 0]
      (fun q : ℝ => q^(j+1))

private theorem coefficient_zero {j : ℕ} {d : ℝ}
    (H : (fun q : ℝ => q^j * d) =O[𝓝[>] 0] (fun q : ℝ => q^(j+1))) : d = 0 := by
  obtain ⟨C, _, hC⟩ := H.exists_pos
  have limit : Tendsto (fun q : ℝ => C*q) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id (α := ℝ) (x := 𝓝 0))).const_mul C
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  apply ge_of_tendsto limit
  filter_upwards [hC.bound, self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with q bound hq
  change 0 < q at hq
  change |q^j*d| ≤ C * |q^(j+1)| at bound
  rw [abs_mul, abs_of_pos (pow_pos hq j), abs_of_pos (pow_pos hq (j+1)), pow_succ] at bound
  apply le_of_mul_le_mul_left _ (pow_pos hq j)
  linarith only [bound]

private theorem scalar_coefficients_unique {J : ℕ} {F : ℝ → ℝ} {a b : ℕ → ℝ}
    (ha : ∀ j ≤ J, (fun q : ℝ => F q - ∑ k ∈ Finset.range (j+1), q^k*a k)
      =O[𝓝[>] 0] (fun q : ℝ => q^(j+1)))
    (hb : ∀ j ≤ J, (fun q : ℝ => F q - ∑ k ∈ Finset.range (j+1), q^k*b k)
      =O[𝓝[>] 0] (fun q : ℝ => q^(j+1))) :
    ∀ j ≤ J, a j = b j := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj
    apply sub_eq_zero.mp
    apply coefficient_zero (j := j)
    apply ((hb j hj).sub (ha j hj)).congr_left
    intro q
    simp only [Finset.sum_range_succ]
    have lower : (∑ k ∈ Finset.range j, q^k*a k) = ∑ k ∈ Finset.range j, q^k*b k := by
      apply Finset.sum_congr rfl
      intro k hk
      have hkj := Finset.mem_range.mp hk
      rw [ih k hkj (hkj.le.trans hj)]
    rw [lower]
    ring

private theorem integrable_test {U : Set ℝ} {f φ : ℝ → ℝ} (hf : ContinuousOn f U)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ U) :
    Integrable (fun z => φ z * f z) := by
  apply (integrableOn_iff_integrable_of_support_subset (s := tsupport φ) ?_).mp
  · exact (hφ.continuousOn.mul (hf.mono hs)).integrableOn_compact hc
  · intro z hz
    apply subset_tsupport φ
    exact fun h => hz (by simp [h])

/-- Agreement of both tested expansions at a fixed potential determines each
coefficient pointwise throughout the open regular energy window. -/
theorem TestedExpansion.unique {U : Set ℝ} {J : ℕ} {signal : (ℝ → ℝ) → ℝ → ℝ}
    {a b : ℕ → ℝ → ℝ} (hs : TestedExpansion U J signal a)
    (ht : TestedExpansion U J signal b) (hU : IsOpen U) {j : ℕ} (hj : j ≤ J) :
    EqOn (a j) (b j) U := by
  have ha := hs.continuous j hj
  have hb := ht.continuous j hj
  have ae : ∀ᵐ z ∂(volume : Measure ℝ), z ∈ U → (a j z - b j z) = 0 := by
    apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((ha.sub hb).locallyIntegrableOn hU.measurableSet)
    intro φ hφ hc hcut
    simp only [Pi.sub_apply, smul_eq_mul, mul_sub]
    rw [integral_sub (integrable_test ha hφ.continuous hc hcut)
      (integrable_test hb hφ.continuous hc hcut), sub_eq_zero]
    exact scalar_coefficients_unique (hs.remainder φ hφ hc hcut)
      (ht.remainder φ hφ hc hcut) j hj
  apply Measure.eqOn_open_of_ae_eq (μ := volume) _ hU ha hb
  rw [Filter.EventuallyEq, ae_restrict_iff' hU.measurableSet]
  simpa only [sub_eq_zero] using ae

end Kin.SpectralIdentification
