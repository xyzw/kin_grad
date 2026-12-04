module

public import Kin.FermiMixture
public import Kin.SymmetricTransport

/-! # The mixed local kinetic density

Only the upper projector's orbitals are needed for the mixture. Its mixed
spatial derivative bound passes to the mixture by positivity. -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal
namespace Kin.FermiMixture
open SymmetricTransport

/-- The nonnegative local kinetic mass, before taking its finite real value. -/
def kineticMass {γ : BlochState} (G : OrbitalGradient γ) (h : ℝ) (x : Torus) : ℝ≥0∞ :=
  ENNReal.ofReal (h^5) * G.localKinetic x

theorem kineticMass_toReal {γ : BlochState} (G : OrbitalGradient γ) {h : ℝ} (hh : 0 ≤ h) (x : Torus) :
    (kineticMass G h x).toReal = G.scaledTau h x := by
  simp [kineticMass,OrbitalGradient.scaledTau, ENNReal.toReal_mul,ENNReal.toReal_ofReal (pow_nonneg hh 5)]

namespace BandFacts

variable {h : ℝ} {u : Field} {S : PressureEigenfamily h u} (D : BandFacts S)

def mixtureGradient {a : ℝ} (ha : 0 ≤ a) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    (G : OrbitalGradient (D.projector a)) : OrbitalGradient (D.mixture a t) where
  component := G.component
  measurable := G.measurable
  memLp := by
    filter_upwards [G.memLp] with q H
    exact fun j hj => H j (hj.trans_le (D.mixture_le_upper ha t ht q j))
  fourier := by
    filter_upwards [G.fourier] with q H
    intro j hj i k
    rw [D.mixture_orbital a t ht]
    exact H j (hj.trans_le (D.mixture_le_upper ha t ht q j)) i k

theorem kinetic_bound {a M : ℝ} (ha : 0 ≤ a) (hh : 0 ≤ h) (hM : 0 ≤ M) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    (G : OrbitalGradient (D.projector a)) (hi : ∀ᵐ x ∂cellMeasure, kineticMass G h x ≤ ENNReal.ofReal M) :
    ∃ Gm : OrbitalGradient (D.mixture a t), ∀ᵐ x ∂cellMeasure, Gm.scaledTau h x ≤ M := by
  refine ⟨D.mixtureGradient ha t ht G, ?_⟩
  filter_upwards [hi] with x hx
  have H : kineticMass (D.mixtureGradient ha t ht G) h x ≤ kineticMass G h x := by
    unfold kineticMass OrbitalGradient.localKinetic
    apply mul_le_mul_right
    apply lintegral_mono
    intro q
    apply tsum_le_tsum
    intro j
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right (D.mixture_le_upper ha t ht q j) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [← kineticMass_toReal _ hh]
  simpa only [ENNReal.toReal_ofReal hM] using ENNReal.toReal_mono ENNReal.ofReal_ne_top (H.trans hx)

end BandFacts
end Kin.FermiMixture
