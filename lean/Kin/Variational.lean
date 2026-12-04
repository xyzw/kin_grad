module

public import Kin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variational bounds and the mass correction

The pressure is given by the spectral variational principle. The trace and
transport estimates used in Steps 1–2 of the main proof are recorded in
`BracketedTrials`. From those estimates we choose the spectral mixture, match
its mass, apply the symmetric transport bound, and prove equation (T=J).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set

namespace Kin

/-- Admissible frequency scales for the Fourier cutoff in Step 1. -/
theorem exists_cutoff_exponent {θ s : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2)
    (hs : 12 / θ ≤ s) :
    ∃ δ : ℝ, (3 - θ) * θ / 12 < δ ∧ δ < θ / 4 ∧ 0 < δ ∧ 3 ≤ θ + δ * s := by
  have hinterval : (3 - θ) * θ / 12 < θ / 4 := by nlinarith [sq_pos_of_pos hθ]
  obtain ⟨δ, hlo, hhi⟩ := exists_between hinterval
  have hthree : 0 < 3 - θ := by linarith
  have hδ : 0 < δ := lt_trans (by positivity : 0 < (3 - θ) * θ / 12) hlo
  refine ⟨δ, hlo, hhi, hδ, ?_⟩
  have hmul := (div_le_iff₀ hθ).mp hs
  have hcompare := mul_le_mul_of_nonneg_left hmul hδ.le
  by_contra! hsmall
  have := mul_lt_mul_of_pos_right hsmall hθ
  nlinarith

/-- Semiclassically normalized density of a state. -/
def normalizedDensity (h : ℝ) (γ : BlochState) : Field :=
  fun x => h ^ 3 * stateDensity γ x

def normalizedMass (h : ℝ) (γ : BlochState) : ℝ :=
  cellIntegral (normalizedDensity h γ)

/-- Negative grand energy of a trial state. Its supremum is the pressure. -/
def pressureTrial (h : ℝ) (u : Field) (γ : BlochState) : ℝ :=
  cellIntegral (fun x => u x * normalizedDensity h γ x) - h ^ 5 * stateKinetic γ

def pressure (h : ℝ) (u : Field) : ℝ := sSup (Set.range (pressureTrial h u))

def dualEnergy (h : ℝ) (ρ u : Field) : ℝ :=
  cellIntegral (fun x => u x * ρ x) - pressure h u

def excess (h : ℝ) (u : Field) (γ : BlochState) : ℝ :=
  pressure h u - pressureTrial h u γ

theorem excess_nonneg {h : ℝ} {u : Field} (hfinite : BddAbove (range (pressureTrial h u)))
    (γ : BlochState) : 0 ≤ excess h u γ :=
  sub_nonneg.mpr (le_csSup hfinite ⟨γ, rfl⟩)

/-- The density of a state attaining the pressure gives a subgradient at
the potential. This is the supporting inequality following Proposition 2.1. -/
theorem pressure_subgradient_of_maximizer {h : ℝ} {u v : Field} {γ : BlochState}
    (hmax : pressure h u = pressureTrial h u γ)
    (hfinite : BddAbove (range (pressureTrial h v)))
    (hu : Integrable (fun x => u x * normalizedDensity h γ x) cellMeasure)
    (hv : Integrable (fun x => v x * normalizedDensity h γ x) cellMeasure) :
    pressure h u + cellIntegral (fun x => (v x - u x) * normalizedDensity h γ x) ≤
      pressure h v := by
  have htrial : pressureTrial h v γ ≤ pressure h v := le_csSup hfinite ⟨γ, rfl⟩
  rw [hmax]
  unfold pressureTrial cellIntegral at *
  simp_rw [sub_mul]
  rw [integral_sub hv hu]
  linarith

/-- The scaled weak dual bound (Proposition 2.1). The feasible state is used
only to ensure the constrained search is nonempty. -/
theorem dual_le_scaledKinetic {h : ℝ} (hh : 0 < h) {ρ u : Field}
    (hfinite : BddAbove (range (pressureTrial h u))) (γ₀ : BlochState)
    (hfeas : normalizedDensity h γ₀ =ᵐ[cellMeasure] ρ) :
    dualEnergy h ρ u ≤ scaledKinetic h ρ := by
  have hh5 : 0 < h ^ 5 := by positivity
  have hraw : stateDensity γ₀ =ᵐ[cellMeasure] (fun x => h⁻¹ ^ 3 * ρ x) := by
    filter_upwards [hfeas] with x hx
    dsimp [normalizedDensity] at hx
    rw [← hx]
    field_simp
  rw [scaledKinetic, ← div_le_iff₀' hh5]
  unfold kineticEnergy
  apply le_csInf
  · exact ⟨stateKinetic γ₀, γ₀, hraw, rfl⟩
  rintro t ⟨γ, hγ, rfl⟩
  have hpair : cellIntegral (fun x => u x * normalizedDensity h γ x) =
      cellIntegral (fun x => u x * ρ x) := by
    apply integral_congr_ae
    filter_upwards [hγ] with x hx
    dsimp [normalizedDensity]
    rw [hx]
    field_simp
  apply (div_le_iff₀' hh5).mpr
  have he := excess_nonneg hfinite γ
  unfold excess pressureTrial at he
  rw [hpair] at he
  unfold dualEnergy
  linarith

/-- An admissible competitor bounds the constrained infimum from above. -/
theorem scaledKinetic_le_state {h : ℝ} (hh : 0 < h) {ρ : Field}
    (γ : BlochState) (hγ : normalizedDensity h γ =ᵐ[cellMeasure] ρ) :
    scaledKinetic h ρ ≤ h ^ 5 * stateKinetic γ := by
  unfold scaledKinetic
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro t ⟨ψ, _, rfl⟩
    exact stateKinetic_nonneg ψ
  refine ⟨γ, ?_, rfl⟩
  filter_upwards [hγ] with x hx
  dsimp [normalizedDensity] at hx
  rw [← hx]
  field_simp

def densityError (h : ℝ) (ρ : Field) (γ : BlochState) : ℝ :=
  Real.sqrt (cellIntegral (fun x => (normalizedDensity h γ x - ρ x) ^ 2))

def gradientError (h : ℝ) (ρ : Field) (γ : BlochState) : ℝ :=
  Real.sqrt (cellIntegral (gradSq (fun x => normalizedDensity h γ x - ρ x)))

/-- The order-h³ norm estimate obtained after Fourier truncation. -/
def densityMismatch (h : ℝ) (ρ : Field) (γ : BlochState) : ℝ :=
  densityError h ρ γ + h * gradientError h ρ γ

/-- The quadratic expression in the transport upper bound. -/
def transportError (h : ℝ) (ρ : Field) (γ : BlochState) : ℝ :=
  densityError h ρ γ ^ 2 + h ^ 2 * gradientError h ρ γ ^ 2

theorem densityMismatch_nonneg {h : ℝ} (hh : 0 ≤ h) (ρ : Field) (γ : BlochState) :
    0 ≤ densityMismatch h ρ γ :=
  add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hh (Real.sqrt_nonneg _))

theorem transportError_le_sq {h : ℝ} (hh : 0 ≤ h) (ρ : Field) (γ : BlochState) :
    transportError h ρ γ ≤ densityMismatch h ρ γ ^ 2 := by
  have hd : 0 ≤ densityError h ρ γ := Real.sqrt_nonneg _
  have hg : 0 ≤ gradientError h ρ γ := Real.sqrt_nonneg _
  unfold transportError densityMismatch
  nlinarith [mul_nonneg hd (mul_nonneg hh hg)]

/-- Theorem 2.2 from the second-difference bound for symmetric
transports. Only the forward transport must achieve the prescribed density. -/
theorem transportBounds {h C : ℝ} (hh : 0 < h) {ρ u : Field}
    {γ corrected reflected : BlochState} (hfinite : BddAbove (range (pressureTrial h u)))
    (hγ : normalizedDensity h corrected =ᵐ[cellMeasure] ρ)
    (hcost : excess h u corrected + excess h u reflected - 2 * excess h u γ ≤
      C * transportError h ρ γ) :
    dualEnergy h ρ u ≤ scaledKinetic h ρ ∧
    scaledKinetic h ρ ≤ dualEnergy h ρ u + 2 * excess h u γ + C * transportError h ρ γ := by
  have hpair : cellIntegral (fun x => u x * normalizedDensity h corrected x) =
      cellIntegral (fun x => u x * ρ x) := by
    apply integral_congr_ae
    filter_upwards [hγ] with x hx using congrArg (u x * ·) hx
  have henergy : h ^ 5 * stateKinetic corrected = dualEnergy h ρ u + excess h u corrected := by
    unfold dualEnergy excess pressureTrial
    rw [hpair]
    ring
  have hupper := scaledKinetic_le_state hh corrected hγ
  rw [henergy] at hupper
  exact ⟨dual_le_scaledKinetic hh hfinite corrected hγ, by linarith [excess_nonneg hfinite reflected]⟩

/-- Uniform constants in the spectral window, approximation and transport
estimates. The spectral shift is chosen after the central mass error. -/
structure TrialConstants where
  massError : ℝ
  slope : ℝ
  shell : ℝ
  mismatch : ℝ
  transport : ℝ
  massError_nonneg : 0 ≤ massError
  slope_pos : 0 < slope
  shell_nonneg : 0 ≤ shell
  mismatch_nonneg : 0 ≤ mismatch
  transport_nonneg : 0 ≤ transport

def TrialConstants.width (b : TrialConstants) : ℝ := (b.massError + 1) / b.slope

theorem TrialConstants.width_nonneg (b : TrialConstants) : 0 ≤ b.width :=
  div_nonneg (by linarith [b.massError_nonneg]) b.slope_pos.le

def TrialConstants.gap (b : TrialConstants) : ℝ :=
  2 * b.width * b.shell + b.transport * b.mismatch ^ 2

theorem TrialConstants.gap_nonneg (b : TrialConstants) : 0 ≤ b.gap := by
  unfold TrialConstants.gap
  exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) b.width_nonneg) b.shell_nonneg)
    (mul_nonneg b.transport_nonneg (sq_nonneg _))

/-- Analytic data at one potential. The central, lower and upper states are
the Fermi projections at energies 0 and ±Λh³ in the application. The two
shell counts have a positive lower bound by compressibility and an upper
bound by the local density expansion. The final field is the symmetric
second-difference estimate for the forward and reflected transports,
specialized to these mixtures. -/
structure BracketedTrials (b : TrialConstants) (h : ℝ) (ρ u : Field) where
  central : BlochState
  lower : BlochState
  upper : BlochState
  mixture : ℝ → BlochState
  pressure_finite : BddAbove (range (pressureTrial h u))
  central_mass : |normalizedMass h central - cellIntegral ρ| ≤ b.massError * h ^ 3
  count_lower : b.slope * b.width * h ^ 3 ≤ normalizedMass h central - normalizedMass h lower
  count_upper : b.slope * b.width * h ^ 3 ≤ normalizedMass h upper - normalizedMass h central
  shell_lower : normalizedMass h central - normalizedMass h lower ≤ b.shell * h ^ 3
  shell_upper : normalizedMass h upper - normalizedMass h central ≤ b.shell * h ^ 3
  excess_lower : excess h u lower ≤
    b.width * h ^ 3 * (normalizedMass h central - normalizedMass h lower)
  excess_upper : excess h u upper ≤
    b.width * h ^ 3 * (normalizedMass h upper - normalizedMass h central)
  mismatch_lower : densityMismatch h ρ lower ≤ b.mismatch * h ^ 3
  mismatch_upper : densityMismatch h ρ upper ≤ b.mismatch * h ^ 3
  mass_affine : ∀ t ∈ Icc (0 : ℝ) 1, normalizedMass h (mixture t) =
    (1 - t) * normalizedMass h lower + t * normalizedMass h upper
  excess_affine : ∀ t ∈ Icc (0 : ℝ) 1, excess h u (mixture t) =
    (1 - t) * excess h u lower + t * excess h u upper
  mismatch_convex : ∀ t ∈ Icc (0 : ℝ) 1, densityMismatch h ρ (mixture t) ≤
    (1 - t) * densityMismatch h ρ lower + t * densityMismatch h ρ upper
  transport_difference : ∀ t ∈ Icc (0 : ℝ) 1,
    normalizedMass h (mixture t) = cellIntegral ρ →
    ∃ corrected reflected : BlochState, normalizedDensity h corrected =ᵐ[cellMeasure] ρ ∧
      excess h u corrected + excess h u reflected - 2 * excess h u (mixture t) ≤
        b.transport * transportError h ρ (mixture t)

abbrev TrialEstimates (b : TrialConstants) (h : ℝ) (ρ u : Field) : Prop :=
  Nonempty (BracketedTrials b h ρ u)

/-- Exact interpolation of the mass, including coincident endpoints. -/
theorem mass_matching_weight {lo hi m : ℝ} (hl : lo ≤ m) (hu : m ≤ hi) :
    ∃ t ∈ Icc (0 : ℝ) 1, (1 - t) * lo + t * hi = m := by
  rcases (hl.trans hu).eq_or_lt with he | he
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    simp only [sub_zero, one_mul, zero_mul, add_zero]
    linarith
  · have hd : 0 < hi - lo := sub_pos.mpr he
    refine ⟨(m - lo) / (hi - lo), ⟨div_nonneg (sub_nonneg.mpr hl) hd.le, ?_⟩, ?_⟩
    · apply (div_le_iff₀ hd).mpr
      linarith
    · field_simp
      ring

private theorem convex_upper {t x y c : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hx : x ≤ c) (hy : y ≤ c) : (1 - t) * x + t * y ≤ c := by
  calc
    _ ≤ (1 - t) * c + t * c := add_le_add
      (mul_le_mul_of_nonneg_left hx (sub_nonneg.mpr ht.2)) (mul_le_mul_of_nonneg_left hy ht.1)
    _ = _ := by ring

/-- The selected mixture has exactly the prescribed mass, a quadratic shell
energy cost, and the same mismatch bound as the two endpoint states. -/
theorem BracketedTrials.matched {b : TrialConstants} {h : ℝ} {ρ u : Field}
    (B : BracketedTrials b h ρ u) (hh : 0 < h) :
    ∃ t ∈ Icc (0:ℝ) 1, normalizedMass h (B.mixture t) = cellIntegral ρ ∧
      excess h u (B.mixture t) ≤ b.width * b.shell * h^6 ∧
      densityMismatch h ρ (B.mixture t) ≤ b.mismatch * h^3 := by
  have hwidth : b.massError ≤ b.slope * b.width := by
    unfold TrialConstants.width
    field_simp [b.slope_pos.ne']
    linarith [b.slope_pos]
  have hw := mul_le_mul_of_nonneg_right hwidth (pow_nonneg hh.le 3)
  obtain ⟨t, ht, hmass⟩ := mass_matching_weight
    (by linarith [(abs_le.mp B.central_mass).2, B.count_lower] :
      normalizedMass h B.lower ≤ cellIntegral ρ)
    (by linarith [(abs_le.mp B.central_mass).1, B.count_upper] :
      cellIntegral ρ ≤ normalizedMass h B.upper)
  have shellCost {g count : ℝ} (hx : g ≤ b.width * h ^ 3 * count)
      (hc : count ≤ b.shell * h ^ 3) : g ≤ b.width * b.shell * h ^ 6 := calc
    _ ≤ b.width * h ^ 3 * (b.shell * h ^ 3) := hx.trans
      (mul_le_mul_of_nonneg_left hc (mul_nonneg b.width_nonneg (pow_nonneg hh.le _)))
    _ = _ := by ring
  have hmixed : excess h u (B.mixture t) ≤ b.width * b.shell * h ^ 6 := by
    rw [B.excess_affine t ht]
    exact convex_upper ht (shellCost B.excess_lower B.shell_lower)
      (shellCost B.excess_upper B.shell_upper)
  have hmis := (B.mismatch_convex t ht).trans
    (convex_upper ht B.mismatch_lower B.mismatch_upper)
  exact ⟨t,ht,(B.mass_affine t ht).trans hmass,hmixed,hmis⟩

/-- Uniform sixth-order cost of the variational mass correction, equation (T=J). -/
theorem variationalGap {b : TrialConstants} {h : ℝ} {ρ u : Field} (hh : 0 < h)
    (e : TrialEstimates b h ρ u) :
    |scaledKinetic h ρ - dualEnergy h ρ u| ≤ b.gap * h ^ 6 := by
  obtain ⟨B⟩ := e
  obtain ⟨t,ht,hmass,hmixed,hmis⟩ := B.matched hh
  obtain ⟨γ,ψ,hγ,hcost⟩ := B.transport_difference t ht hmass
  have hsquare := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (densityMismatch_nonneg hh.le ρ _) hmis 2) b.transport_nonneg
  have htransport := mul_le_mul_of_nonneg_left (transportError_le_sq hh.le ρ (B.mixture t))
    b.transport_nonneg
  obtain ⟨hl, hu⟩ := transportBounds hh B.pressure_finite hγ hcost
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  unfold TrialConstants.gap
  linarith

end Kin
