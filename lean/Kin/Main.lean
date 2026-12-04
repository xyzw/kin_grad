module

public import Kin.TrialPreparation
public import Kin.TrialCoefficientEstimates
public import Kin.PressureTaylor
public import Kin.DualExpansion
public import Kin.SharpExpansion
public import Kin.PressureIntegration

/-! # The uniform gradient expansion, Theorem 1.1 -/

@[expose] public section

noncomputable section

namespace Kin

private theorem PolynomialRegime.smooth_of_contains {g : PolynomialRegime} {h : ℝ}
    {u : Field} (hu : g.contains h u) : Smooth u := by
  obtain ⟨w, rfl, hw, _, _⟩ := hu
  exact contDiff_const.add (contDiff_const.mul hw)

/-- Uniform positivity follows by choosing h₀ so that h₀^θ M = ρ₀/2. -/
theorem positive_on_ball (p : Regime) {M : ℝ} (hM : 0 < M)
    (bound : ∀ σ, InSobolevBall p.s p.R σ → ∀ x, |σ x| ≤ M) :
    OnBall p (fun _ ρ => ∀ x, 0 < ρ x) := by
  let r := p.ρ₀ / (2*M)
  have hr : 0 < r := div_pos p.density_pos (by positivity)
  refine ⟨r^(p.θ⁻¹), Real.rpow_pos_of_pos hr _, ?_⟩
  intro σ hσ h hh hh' x
  have hscale : h^p.θ ≤ r := calc
    _ ≤ (r^(p.θ⁻¹))^p.θ := Real.rpow_le_rpow hh.le hh' p.theta_pos.le
    _ = r := by rw [← Real.rpow_mul hr.le, inv_mul_cancel₀ p.theta_pos.ne', Real.rpow_one]
  have hsize := mul_le_mul_of_nonneg_right hscale hM.le
  have hsmall : r*M = p.ρ₀/2 := by dsimp [r]; field_simp
  have hpoint := mul_le_mul_of_nonneg_left (abs_le.mp (bound σ hσ x)).1
    (Real.rpow_nonneg hh.le p.θ)
  unfold profile
  linarith [p.density_pos]

/-- Background analytic facts for Theorem 1.1. The cutoff, coefficient and
pressure estimates for its particular trial potential are derived below. -/
structure GradientInputs : Prop where
  sobolev : SobolevCalculus
  coefficient_calculus : TrialCoefficients.Rules
  pressure_calculus : Nonempty PressureTaylor.Calculus
  trial_analysis : TrialAnalyticInputs
  spectral_calculus : PolynomialSpectralInputs
  periodic_calculus : Nonempty PeriodicCalculus

theorem GradientInputs.sobolev_embedding (_I : GradientInputs) (p : Regime) :
    ∃ M > (0:ℝ), ∀ σ, InSobolevBall p.s p.R σ → ∀ x, |σ x| ≤ M := p.uniform_embedding

theorem GradientInputs.trial_class (I : GradientInputs) (p : Regime) (δ : ℝ) (hd : CutoffRange p δ) :
    ∃ M : ℝ, ∃ hM : 0 < M, OnBall p
      (fun h ρ => (p.polynomial δ M hd hM).contains h (trialPotential h δ ρ)) :=
  SobolevPreparation.polynomial_class I.sobolev p δ hd

theorem GradientInputs.sobolev_cutoff (I : GradientInputs) (p : Regime) (δ : ℝ) (hd : CutoffRange p δ) :
    ∃ A ≥ (0:ℝ), OnBall p (fun h ρ => CutoffBounds A h ρ (trialPotential h δ ρ)) :=
  SobolevPreparation.cutoff I.sobolev p δ hd

theorem GradientInputs.trial_coefficients (I : GradientInputs) (p : Regime) (δ : ℝ) (hd : CutoffRange p δ) :
    ∃ A ≥ (0:ℝ), OnBall p (fun h ρ => TrialCoefficientData A p δ h ρ (trialPotential h δ ρ)) := by
  obtain ⟨c,hc,M,hM,H⟩ := SobolevPreparation.uniform_fields I.sobolev p δ hd
  obtain ⟨A,hA,bound⟩ := TrialCoefficients.uniform I.coefficient_calculus I.trial_analysis.norms hc hM.le
  refine ⟨A,hA,H.of_small ?_⟩
  intro h ρ hh hh₁ D
  have reg : DensityMatching.Regular 2 ρ := D.target.regular.of_le (by norm_num)
  exact bound hh hh₁ ⟨D.base,D.uncut,D.trial,D.correction_regular.of_le (by norm_num),
    D.correction_jets.mono (by decide) le_rfl,reg,D.target.jets.mono (by decide) le_rfl,
    fun x => hc.trans_le (D.target.floor x),D.base_sobolev,D.correction_sobolev⟩

theorem GradientInputs.taylor (I : GradientInputs) (p : Regime) (δ : ℝ) (hd : CutoffRange p δ) :
    ∃ B ≥ (0:ℝ), OnBall p (fun h ρ => TaylorBounds B h ρ (trialPotential h δ ρ)) := by
  obtain ⟨c,hc,M,_,H⟩ := SobolevPreparation.uniform_fields I.sobolev p δ hd
  obtain ⟨P⟩ := I.pressure_calculus
  obtain ⟨B,hB,bound⟩ := PressureTaylor.uniform_bounds (M := M) P hc
  refine ⟨B,hB,H.of_small ?_⟩
  intro h ρ _ _ D
  have c2 {f : Field} (F : DensityMatching.PositiveJet 8 c M f) : SymmetricTransport.BoundedC2 f M :=
    DensityMatching.boundedC2_of_jet (F.regular.of_le (by norm_num)) (F.jets.mono (by decide) le_rfl)
  exact bound (fun x => hc.trans_le (D.target.floor x)) (DensityMatching.regular_hasSecondPartials (c2 D.target).regular)
    (c2 D.base) (c2 D.trial) D.base.floor D.trial.floor

/-- The two Fermi edges and their mass-matching mixture are constructed
from the uniform sharp expansion and the transport calculus of Theorem 2.2. -/
theorem GradientInputs.fermi_trials (I : GradientInputs) (p : Regime) (δ : ℝ)
    (hd : CutoffRange p δ) :
    ∃ b : TrialConstants, OnBall p (fun h ρ => Nonempty (FermiTrialWitness b h ρ (trialPotential h δ ρ))) := by
  obtain ⟨_,_,embed⟩ := I.sobolev_embedding p
  exact spectral_transport_on_ball I.trial_analysis I.spectral_calculus p δ hd
    (I.trial_coefficients p δ hd) (p.uniform_floor embed) (I.trial_class p δ hd)

theorem GradientInputs.spectral_transport (I : GradientInputs) (p : Regime) (δ : ℝ)
    (hd : CutoffRange p δ) :
    ∃ b : TrialConstants, OnBall p (fun h ρ => TrialEstimates b h ρ (trialPotential h δ ρ)) := by
  obtain ⟨b,a,ha,H⟩ := I.fermi_trials p δ hd
  refine ⟨b,a,ha,?_⟩
  intro σ hs h hh hh'
  obtain ⟨B⟩ := H σ hs h hh hh'
  exact ⟨B.toBracketedTrials⟩

/-- The pressure estimate used in Step 3 follows from the sharp spectral
theorem and the integration-by-parts identities. -/
theorem GradientInputs.sharp_pressure (I : GradientInputs) (p : Regime) (δ : ℝ)
    (hd : CutoffRange p δ) :
    ∃ P : ℝ, 0 ≤ P ∧ OnBall p (fun h ρ => LocalPressureInput P h (trialPotential h δ ρ)) := by
  obtain ⟨M,hM,a,ha,hclass⟩ := I.trial_class p δ hd
  let g := p.polynomial δ M hd hM
  obtain ⟨P,b,hP,hb,hsharp⟩ := polynomial_sharp_expansion I.spectral_calculus g
  refine ⟨P,hP.le,min a b,lt_min ha hb,?_⟩
  intro σ hσ h hh hh'
  let u := trialPotential h δ (profile p.ρ₀ p.θ h σ)
  have hu : g.contains h u := hclass σ hσ h hh (hh'.trans (min_le_left ..))
  obtain ⟨positive,S,traces,bounds⟩ := hsharp h hh (hh'.trans (min_le_right ..)) u hu
  obtain ⟨calcTorus⟩ := I.periodic_calculus
  have coeff := integratedPressureCoefficients calcTorus
    (PolynomialRegime.smooth_of_contains hu) positive
  exact ⟨coeff.zeroth_integrable,coeff.second_integrable,coeff.fourth_integrable,
    coeff.second_integral,coeff.fourth_integral,
    ⟨S,traces.trace_finite,traces.diagonal_finite,traces.integrable,traces.trace_integral,
      traces.trace_variational,fun x => (bounds x).2⟩⟩

/-- The dual energy at the truncated trial potential has a uniform sixth-order
remainder after the three density terms. -/
theorem GradientInputs.dual_expansion (I : GradientInputs) (p : Regime) (δ : ℝ) (hd : CutoffRange p δ) :
    ∃ K ≥ (0:ℝ), OnBall p (fun h ρ =>
      |dualEnergy h ρ (trialPotential h δ ρ) - gradientExpansion h ρ| ≤ K*h^6) := by
  obtain ⟨M,hM,embed⟩ := I.sobolev_embedding p
  obtain ⟨A,hA,F⟩ := I.sobolev_cutoff p δ hd
  obtain ⟨P,hP,H⟩ := I.sharp_pressure p δ hd
  obtain ⟨B,hB,T⟩ := I.taylor p δ hd
  refine ⟨dualErrorConstant A B P,by unfold dualErrorConstant; positivity,?_⟩
  apply ((positive_on_ball p hM embed).and (F.and (H.and T))).of_small
  rintro h ρ hh _ ⟨hp,hf,hs,ht⟩
  exact dual_gradient_expansion hA hB hh hp hf hs.integrated ht

/-- Theorem 1.1 of kin.tex, conditional on the analytic inputs above.
The constants work simultaneously for the entire closed Sobolev ball. -/
theorem gradient_expansion (inputs : GradientInputs) {ρ₀ θ s R : ℝ}
    (hρ₀ : 0 < ρ₀) (hR : 0 < R) (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hs : 12 / θ ≤ s) :
    ∃ C h₀ : ℝ, 0 < C ∧ 0 < h₀ ∧ ∀ σ : Field, InSobolevBall s R σ →
      ∀ h : ℝ, 0 < h → h ≤ h₀ →
        let ρ := profile ρ₀ θ h σ
        (∀ x, 0 < ρ x) ∧ |scaledKinetic h ρ - gradientExpansion h ρ| ≤ C * h^6 := by
  let p : Regime := ⟨ρ₀, θ, s, R, hρ₀, hθ, hθ', hs, hR⟩
  obtain ⟨δ, hδ⟩ := exists_cutoff_exponent hθ hθ' hs
  obtain ⟨M, hM, embed⟩ := inputs.sobolev_embedding p
  obtain ⟨b, V⟩ := inputs.spectral_transport p δ hδ
  obtain ⟨K, hK, D⟩ := inputs.dual_expansion p δ hδ
  obtain ⟨h₀, hh₀, allEstimates⟩ := (positive_on_ball p hM embed).and (V.and D)
  let C := b.gap + K
  have hC : 0 ≤ C := add_nonneg b.gap_nonneg hK
  refine ⟨C + 1, h₀, by linarith, hh₀, ?_⟩
  intro σ hσ h hh hh'
  let ρ := profile ρ₀ θ h σ
  let u := trialPotential h δ ρ
  obtain ⟨hp, hV, hD⟩ := allEstimates σ hσ h hh hh'
  refine ⟨hp, ?_⟩
  calc
    |scaledKinetic h ρ - gradientExpansion h ρ| ≤
        |scaledKinetic h ρ - dualEnergy h ρ u| + |dualEnergy h ρ u - gradientExpansion h ρ| :=
      abs_sub_le _ _ _
    _ ≤ b.gap * h^6 + K * h^6 := add_le_add (variationalGap hh hV) hD
    _ ≤ (C+1) * h^6 := by dsimp [C]; nlinarith [pow_nonneg hh.le 6]

end Kin
