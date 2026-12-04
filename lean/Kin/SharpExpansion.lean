module

public import Kin.PolynomialSpectrum
public import Kin.FourierEmbedding
public import Kin.MomentumConfinement

/-! # Uniform sharp spectral expansion in the Fourier-polynomial class -/

@[expose] public section
noncomputable section

open Filter Set
open scoped Topology
namespace Kin

/-- Smooth calculus and Bloch evolution data for a polynomial family with
fixed bounds on the derivatives in the dilated variables. The same momentum
patches occur in the normal-form estimates and in the half-space iteration.
The time exponent is fixed before requesting the normal-form accuracy. -/
structure PolynomialMicrolocalData (g : PolynomialRegime) (derivativeBound : ℝ) where
  window : EnergyWindow g
  kernel : SpectralRounding.Kernel
  patches : MomentumConfinement.PatchFamily
  normal_form : MomentumConfinement.FamilyCalculus g.θ g.δ 12 g.background patches
  constant : ℝ
  constant_ge : 1 ≤ constant
  kernel_fourier : FourierWindow.KernelFacts kernel constant
  smooth_calculus : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ u, g.contains h u →
    FourierDilation.RescaledSymbolBounds g derivativeBound h u →
    Nonempty (FixedTimeCalculus window patches constant h u)

/-- Background spectral and microlocal estimates. The derived
estimate for the step and the negative part is `polynomial_sharp_expansion`. -/
structure PolynomialSpectralInputs : Prop where
  microlocal : ∀ (g : PolynomialRegime) (B : ℝ), 0 < B → Nonempty (PolynomialMicrolocalData g B)

/-- Theorem 2.6, the fourth-order expansion for Fourier-polynomial potentials. The two diagonals arise
from the same full Bloch spectral resolution. The constants are selected
before h, the polynomial perturbation and the spatial point. -/
theorem polynomial_sharp_expansion (inputs : PolynomialSpectralInputs) (g : PolynomialRegime) :
    ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∀ u : Field, g.contains h u →
      (∀ x, 0 < u x) ∧ ∃ S : PressureEigenfamily h u, SpectralTraceFacts S ∧ ∀ x,
        |spectralDensityDiagonal S x -
          (freeDensity (u x) + h^2 * localDensity₂ u x + h^4 * localDensity₄ u x)| ≤ C*h^6 ∧
        |spectralPressureDiagonal S x -
          (Coeff.freePressure (u x) + h^2 * localPressure₂ u x + h^4 * localPressure₄ u x)| ≤
            C*h^6 := by
  obtain ⟨B, hB, hFourier⟩ := FourierDilation.symbol_bounds FourierDilation.fourierEmbedding g
  obtain ⟨D⟩ := inputs.microlocal g B hB
  have rapid := MomentumConfinement.bound_family g.theta_pos g.theta_lt g.delta_pos
    g.delta_upper D.normal_form
  obtain ⟨L,hL,hDecay⟩ := rapid 33
  let c := spectralErrorConstant D.kernel D.window.width D.constant L
  have hsmall : ∀ᶠ h in 𝓝[>] (0:ℝ), h ≤ 1 :=
    mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one)
  obtain ⟨h₀,hh₀,hAll⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (D.smooth_calculus.and (hDecay.and (hsmall.and (FourierDilation.positive_uniformly g B))))
  refine ⟨|c|+1,h₀,by positivity,hh₀,?_⟩
  intro h hh hh' u hu
  obtain ⟨hTime,hOp,hh₁,hpositive⟩ := hAll ⟨hh,hh'⟩
  have hSymbol := hFourier hh hu
  obtain ⟨E⟩ := hTime u hu hSymbol
  have hregular (x : Torus) : D.window.width < u x := by
    linarith [D.window.below_turning, g.background_pos, hpositive u hSymbol x]
  obtain ⟨_,_,hle,_⟩ := g.scale_bounds hh hh₁
  have hl : D.patches.leakage h ≤ L*(g.rescaled h)^33 :=
    ((le_abs_self _).trans hOp).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh.le hle _) hL.le)
  refine ⟨fun x => D.window.width_pos.trans (hregular x),E.spectrum,E.traces,?_⟩
  intro x
  have hb : c*h^6 ≤ (|c|+1)*h^6 :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self c]) (pow_nonneg hh.le _)
  exact ⟨(E.sharp D.kernel_fourier hh hh₁ D.constant_ge hL.le hl x (hregular x) .density).trans hb,
         (E.sharp D.kernel_fourier hh hh₁ D.constant_ge hL.le hl x (hregular x) .pressure).trans hb⟩

end Kin
