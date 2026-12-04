module

public import Kin.Basic

/-! # The orbital kinetic density in Appendix B

The covariant Fourier derivatives determine the local kinetic density. Its
cell integral equals the Bloch kinetic trace. -/

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal BigOperators

namespace Kin.SymmetricTransport

abbrev Axis := Fin 3

/-- Weak derivatives of quasiperiodic orbitals, represented in the original
periodic Bloch gauge. Only occupied orbitals enter the kinetic trace. -/
structure OrbitalGradient (γ : BlochState) where
  component : Momentum → ℕ → Axis → Torus → ℂ
  measurable : ∀ j i, AEStronglyMeasurable
    (fun p : Momentum × Torus => component p.1 j i p.2) (zoneMeasure.prod cellMeasure)
  memLp : ∀ᵐ q ∂zoneMeasure, ∀ j, 0 < γ.occupation q j →
    ∀ i, MemLp (component q j i) 2 cellMeasure
  fourier : ∀ᵐ q ∂zoneMeasure, ∀ j, 0 < γ.occupation q j →
    ∀ i (k : Mode), UnitAddTorus.mFourierCoeff (component q j i) k =
      Complex.I * ((2 * Real.pi * ((k i : ℝ) + q i) : ℝ) : ℂ) *
        UnitAddTorus.mFourierCoeff (γ.orbital q j) k

namespace OrbitalGradient

/-- Kinetic-energy density before taking its finite real representative. -/
def localKinetic {γ : BlochState} (G : OrbitalGradient γ) (x : Torus) : ℝ≥0∞ :=
  ∫⁻ q, ∑' j, ENNReal.ofReal
    (γ.occupation q j * ∑ i, ‖G.component q j i x‖^2) ∂zoneMeasure

def scaledTau {γ : BlochState} (G : OrbitalGradient γ) (h : ℝ) (x : Torus) : ℝ :=
  h^5 * (G.localKinetic x).toReal

def stress {γ : BlochState} (G : OrbitalGradient γ) (h : ℝ) (x : Torus) (i j : Axis) : ℝ :=
  h^5 * ∫ q, ∑' n, γ.occupation q n *
    (star (G.component q n i x) * G.component q n j x).re ∂zoneMeasure

def current {γ : BlochState} (G : OrbitalGradient γ) (h : ℝ) (x : Torus) (i : Axis) : ℝ :=
  h^4 * ∫ q, ∑' n, γ.occupation q n *
    (star (γ.orbital q n x) * G.component q n i x).re ∂zoneMeasure

private theorem gradient_sum_measurable {γ : BlochState} (G : OrbitalGradient γ) :
    AEMeasurable (fun p : Momentum × Torus => ∑' j, ENNReal.ofReal
      (γ.occupation p.1 j * ∑ i, ‖G.component p.1 j i p.2‖^2)) (zoneMeasure.prod cellMeasure) := by
  apply AEMeasurable.tsum
  intro j
  exact ((γ.measurableOccupation j).comp_fst.mul
    (Finset.aemeasurable_fun_sum _ fun i _ => (G.measurable j i).norm.aemeasurable.pow_const 2)).ennreal_ofReal

theorem localKinetic_aemeasurable {γ : BlochState} (G : OrbitalGradient γ) :
    AEMeasurable G.localKinetic cellMeasure := by
  let : SFinite zoneMeasure := by unfold zoneMeasure; infer_instance
  let : IsProbabilityMeasure cellMeasure := by unfold cellMeasure; infer_instance
  exact G.gradient_sum_measurable.lintegral_prod_left'

private theorem parseval_lintegral {f : Torus → ℂ} (hf : MemLp f 2 cellMeasure) :
    (∫⁻ x, ENNReal.ofReal (‖f x‖^2) ∂cellMeasure) =
      ∑' k : Mode, ENNReal.ofReal (‖UnitAddTorus.mFourierCoeff f k‖^2) := by
  let F := hf.toLp f
  have ae : (F : Torus → ℂ) =ᵐ[cellMeasure] f := hf.coeFn_toLp
  have coeff (k : Mode) : UnitAddTorus.mFourierCoeff F k = UnitAddTorus.mFourierCoeff f k := by
    apply integral_congr_ae
    filter_upwards [ae] with x hx
    rw [hx]
  have sq : (∫ x, ‖F x‖^2 ∂cellMeasure) = ∫ x, ‖f x‖^2 ∂cellMeasure := by
    apply integral_congr_ae
    filter_upwards [ae] with x hx
    rw [hx]
  have hs := UnitAddTorus.hasSum_sq_mFourierCoeff F
  change HasSum (fun k : Mode => ‖UnitAddTorus.mFourierCoeff F k‖^2)
    (∫ x, ‖F x‖^2 ∂cellMeasure) at hs
  rw [sq] at hs
  simp only [coeff] at hs
  rw [← ofReal_integral_eq_lintegral_ofReal (hf.integrable_norm_pow (p := 2) (by decide))
    (ae_of_all _ fun _ => sq_nonneg _), ← hs.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hs.summable]

/-- Integrating the orbital kinetic density gives the Bloch kinetic trace.
Parseval applies separately to the three covariant derivatives. -/
theorem localKinetic_cell {γ : BlochState} (G : OrbitalGradient γ) :
    ∫⁻ x, G.localKinetic x ∂cellMeasure = γ.kineticTrace := by
  let : SFinite zoneMeasure := by unfold zoneMeasure; infer_instance
  let : IsProbabilityMeasure cellMeasure := by unfold cellMeasure; infer_instance
  unfold localKinetic BlochOrbitals.kineticTrace
  rw [lintegral_lintegral_swap (μ := cellMeasure) (ν := zoneMeasure)
    (f := fun x q => ∑' j, ENNReal.ofReal (γ.occupation q j * ∑ i, ‖G.component q j i x‖^2))
    G.gradient_sum_measurable.prod_swap]
  apply lintegral_congr_ae
  filter_upwards [γ.pauli,G.memLp,G.fourier] with q occ lp fourier
  have meas (j : ℕ) : AEMeasurable
      (fun x => ENNReal.ofReal (γ.occupation q j * ∑ i, ‖G.component q j i x‖^2)) cellMeasure := by
    by_cases hj : 0 < γ.occupation q j
    · exact (aemeasurable_const.mul (Finset.aemeasurable_fun_sum _ fun i _ =>
        ((lp j hj i).aestronglyMeasurable.norm.aemeasurable.pow_const 2))).ennreal_ofReal
    · simp [le_antisymm (le_of_not_gt hj) (occ j).1]
  rw [lintegral_tsum meas]
  apply tsum_congr
  intro j
  by_cases hj : 0 < γ.occupation q j
  · simp_rw [ENNReal.ofReal_mul hj.le, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1
    rw [lintegral_finsetSum' _ (fun i _ =>
      ((lp j hj i).aestronglyMeasurable.norm.aemeasurable.pow_const 2).ennreal_ofReal)]
    simp_rw [parseval_lintegral (lp j hj _)]
    rw [Fin.sum_univ_three]
    rw [← tsum_add, ← tsum_add]
    apply tsum_congr
    intro k
    simp only [fourier j hj, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs, blochMomentumSq, Fin.sum_univ_three, add_mul]
    rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]
  · simp [le_antisymm (le_of_not_gt hj) (occ j).1]

theorem localKinetic_ae_finite {γ : BlochState} (G : OrbitalGradient γ) :
    ∀ᵐ x ∂cellMeasure, G.localKinetic x < ⊤ :=
  ae_lt_top' G.localKinetic_aemeasurable (G.localKinetic_cell ▸ γ.finiteKinetic)

theorem integrable_scaledTau {γ : BlochState} (G : OrbitalGradient γ) (h : ℝ) :
    Integrable (G.scaledTau h) cellMeasure :=
  (integrable_toReal_of_lintegral_ne_top G.localKinetic_aemeasurable
    (G.localKinetic_cell ▸ γ.finiteKinetic)).const_mul _

theorem scaledTau_cell {γ : BlochState} (G : OrbitalGradient γ) (h : ℝ) :
    cellIntegral (G.scaledTau h) = h^5 * stateKinetic γ := by
  change (∫ x, h^5 * (G.localKinetic x).toReal ∂cellMeasure) = _
  rw [integral_const_mul, integral_toReal G.localKinetic_aemeasurable G.localKinetic_ae_finite,
    G.localKinetic_cell]
  rfl

/-- The diagonal of the real orbital stress tensor sums to the local kinetic
density. Finite total kinetic energy makes every component integrable. -/
theorem sum_stress_diag {γ : BlochState} (G : OrbitalGradient γ) (h : ℝ) :
    (fun x => ∑ i, G.stress h x i i) =ᵐ[cellMeasure] G.scaledTau h := by
  let : SFinite zoneMeasure := by unfold zoneMeasure; infer_instance
  let : IsProbabilityMeasure cellMeasure := by unfold cellMeasure; infer_instance
  let w (i : Axis) (p : Momentum × Torus) := ∑' j, ENNReal.ofReal
    (γ.occupation p.1 j * ‖G.component p.1 j i p.2‖^2)
  have meas (i : Axis) : AEMeasurable (w i) (zoneMeasure.prod cellMeasure) :=
    AEMeasurable.tsum fun j => ((γ.measurableOccupation j).comp_fst.mul
      ((G.measurable j i).norm.aemeasurable.pow_const 2)).ennreal_ofReal
  have slice : ∀ᵐ x ∂cellMeasure, ∀ i, AEMeasurable (fun q => w i (q,x)) zoneMeasure :=
    ae_all_iff.mpr fun i => (meas i).aestronglyMeasurable.prodMk_right.mono fun _ hx => hx.aemeasurable
  filter_upwards [G.localKinetic_ae_finite,slice] with x finite hx
  let M (i : Axis) := ∫⁻ q, w i (q,x) ∂zoneMeasure
  have split : G.localKinetic x = ∑ i, M i := by
    unfold localKinetic M
    rw [← lintegral_finsetSum' _ (fun i _ => hx i)]
    apply lintegral_congr_ae
    filter_upwards [γ.pauli] with q occ
    simp only [w,Fin.sum_univ_three,mul_add,ENNReal.ofReal_add (add_nonneg
      (mul_nonneg (occ _).1 (sq_nonneg _)) (mul_nonneg (occ _).1 (sq_nonneg _)))
      (mul_nonneg (occ _).1 (sq_nonneg _)),ENNReal.ofReal_add
      (mul_nonneg (occ _).1 (sq_nonneg _)) (mul_nonneg (occ _).1 (sq_nonneg _)),tsum_add]
  have finiteM (i : Axis) : M i < ⊤ := by
    rw [split] at finite
    exact (Finset.single_le_sum (f := M) (fun _ _ => zero_le) (Finset.mem_univ i)).trans_lt finite
  have diag (i : Axis) : G.stress h x i i = h^5 * (M i).toReal := by
    unfold stress
    congr 1
    rw [← integral_toReal (hx i) (ae_lt_top' (hx i) (finiteM i).ne)]
    apply integral_congr_ae
    filter_upwards [γ.pauli] with q occ
    rw [show (w i (q,x)).toReal = ∑' j, (ENNReal.ofReal
        (γ.occupation q j * ‖G.component q j i x‖^2)).toReal from
      ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top)]
    apply tsum_congr
    intro j
    rw [ENNReal.toReal_ofReal (mul_nonneg (occ j).1 (sq_nonneg _)), Complex.sq_norm]
    exact congrArg (γ.occupation q j * ·)
      (congrArg Complex.re (Complex.normSq_eq_conj_mul_self (z := G.component q j i x))).symm
  change _ = h^5 * (G.localKinetic x).toReal
  simp_rw [diag]
  rw [← Finset.mul_sum,split,ENNReal.toReal_sum (fun i _ => (finiteM i).ne)]

end OrbitalGradient

end Kin.SymmetricTransport
