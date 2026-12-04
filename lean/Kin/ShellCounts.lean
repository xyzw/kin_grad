module

public import Kin.ShiftedPolynomial
public import Kin.Compressibility
public import Kin.FermiMixture

/-! # Counting the states between two neighboring Fermi levels -/

@[expose] public section
noncomputable section

open MeasureTheory Set
namespace Kin

/-- Two pointwise sharp errors lose at most 2Ch⁶ in a shell count. With a
window of length Λh³ this loss fits within half the compressibility bound. -/
theorem shell_mass_bounds {m₀ m₁ q₀ q₁ : Field} {k K a ε : ℝ}
    (hm₀ : Continuous m₀) (hm₁ : Continuous m₁)
    (lo : ∀ x, k*a ≤ q₁ x - q₀ x) (hi : ∀ x, q₁ x-q₀ x ≤ K*a)
    (s₀ : ∀ x, |m₀ x-q₀ x| ≤ ε) (s₁ : ∀ x, |m₁ x-q₁ x| ≤ ε)
    (small : 2*ε ≤ (k/2)*a) :
    (k/2)*a ≤ cellIntegral m₁ - cellIntegral m₀ ∧
    cellIntegral m₁ - cellIntegral m₀ ≤ (K+k/2)*a := by
  let : IsProbabilityMeasure cellMeasure := cellMeasure_probability
  have intg {f : Field} (hf : Continuous f) : Integrable f cellMeasure :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold cellIntegral
  rw [← integral_sub (intg hm₁) (intg hm₀)]
  constructor
  · have H := integral_mono (μ := cellMeasure) (integrable_const ((k/2)*a)) ((intg hm₁).sub (intg hm₀))
      (show ∀ x, (k/2)*a ≤ (m₁-m₀) x by
        intro x
        change _ ≤ m₁ x - m₀ x
        linarith only [lo x,(abs_le.mp (s₁ x)).1,(abs_le.mp (s₀ x)).2,small])
    simpa using H
  · have H := integral_mono (μ := cellMeasure) ((intg hm₁).sub (intg hm₀)) (integrable_const ((K+k/2)*a))
      (show ∀ x, (m₁-m₀) x ≤ (K+k/2)*a by
        intro x
        change m₁ x - m₀ x ≤ _
        linarith only [hi x,(abs_le.mp (s₁ x)).2,(abs_le.mp (s₀ x)).1,small])
    simpa using H

end Kin
