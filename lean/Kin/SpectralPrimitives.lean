module

public import Kin.LocalSpectralMeasure
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-! # Energy primitives of the local distribution coefficients

On the window around zero the Fermi energy E+u(x) is positive. Two energy
derivatives of the local pressure polynomial give the smooth shell polynomial.
Partial integration against the energy cutoff identifies the constants of
integration for both the sharp projector and the negative part. -/

@[expose] public section
noncomputable section

open scoped ContDiff

open MeasureTheory Set
open scoped Topology
namespace Kin

/-- The order-j energy derivative of the pressure coefficient polynomial,
with spatial derivatives of the potential frozen at x. -/
def pressureEnergyJet (j : ℕ) (h : ℝ) (u : Field) (x : Torus) (E : ℝ) : ℝ :=
  let d := fun k : ℕ => iteratedDeriv (j+k) Coeff.freePressure (E+u x)
  d 0 + h^2 * heatSecond u x (d 2) (d 3) +
    h^4 * heatFourth u x (d 3) (d 4) (d 5) (d 6)

theorem freePressure_smooth {v : ℝ} (hv : 0 < v) (j : ℕ) :
    ContDiffAt ℝ ∞ (iteratedDeriv j Coeff.freePressure) v := by
  induction j with
  | zero =>
    simp only [iteratedDeriv_zero]
    have he : Coeff.freePressure =ᶠ[𝓝 v] (fun w : ℝ => w^(5/2 : ℝ)/(15*Real.pi^2)) :=
      (lt_mem_nhds hv).mono (fun w hw => by simp [Coeff.freePressure,max_eq_left hw.le])
    exact ((Real.contDiffAt_rpow_const_of_ne hv.ne').div_const _).congr_of_eventuallyEq he
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact ih.derivWithin (by simp)

private theorem hasDerivAt_heatSecond {u : Field} {x : Torus} {E : ℝ}
    {a b : ℝ → ℝ} {a' b' : ℝ} (ha : HasDerivAt a a' E) (hb : HasDerivAt b b' E) :
    HasDerivAt (fun z => heatSecond u x (a z) (b z)) (heatSecond u x a' b') E :=
  ((ha.mul_const _).div_const _).add ((hb.mul_const _).div_const _)

private theorem hasDerivAt_heatFourth {u : Field} {x : Torus} {E : ℝ}
    {a b c d : ℝ → ℝ} {a' b' c' d' : ℝ} (ha : HasDerivAt a a' E)
    (hb : HasDerivAt b b' E) (hc : HasDerivAt c c' E) (hd : HasDerivAt d d' E) :
    HasDerivAt (fun z => heatFourth u x (a z) (b z) (c z) (d z))
      (heatFourth u x a' b' c' d') E :=
  ((((ha.mul_const _).div_const _).add (hb.mul_const _)).add
    (hc.mul_const _)).add ((hd.mul_const _).div_const _)

theorem hasDerivAt_pressureEnergyJet (j : ℕ) (h : ℝ) (u : Field) (x : Torus)
    {E : ℝ} (hv : 0 < E+u x) :
    HasDerivAt (pressureEnergyJet j h u x) (pressureEnergyJet (j+1) h u x E) E := by
  have H (k : ℕ) : HasDerivAt
      (fun z : ℝ => iteratedDeriv (j+k) Coeff.freePressure (z+u x))
      (iteratedDeriv ((j+1)+k) Coeff.freePressure (E+u x)) E := by
    rw [show (j+1)+k=(j+k)+1 by omega,iteratedDeriv_succ]
    have hd := ((freePressure_smooth hv (j+k)).differentiableAt (by simp)).hasDerivAt
    simpa only [Function.comp_def,id_eq,one_mul,mul_one] using hd.comp E ((hasDerivAt_id E).add_const (u x))
  exact ((H 0).add ((hasDerivAt_heatSecond (u := u) (x := x) (H 2) (H 3)).const_mul _)).add
    ((hasDerivAt_heatFourth (u := u) (x := x) (H 3) (H 4) (H 5) (H 6)).const_mul _)

theorem pressureEnergyJet_two (h : ℝ) (u : Field) (x : Torus) :
    pressureEnergyJet 2 h u x = shellPolynomial h u x := rfl

private theorem fermi_inverse {v : ℝ} (hv : 0 < v) :
    Coeff.fermiPotential (freeDensity v) = v := by
  unfold Coeff.fermiPotential freeDensity
  rw [max_eq_left hv.le, show 6*Real.pi^2 * (v^(3/2 : ℝ)/(6*Real.pi^2)) = v^(3/2 : ℝ) by
    field_simp, ← Real.rpow_mul hv.le]
  norm_num

theorem energyJet_endpoints {v : ℝ} (hv : 0 < v) :
    let d := fun k : ℕ => iteratedDeriv k Coeff.freePressure v
    let r := freeDensity v
    d 1 = r ∧ d 2 = Coeff.p2 r v ∧ d 3 = Coeff.p3 r v ∧ d 4 = Coeff.p4 r v ∧
    d 5 = Coeff.p5 r v ∧ d 6 = Coeff.p6 r v ∧ d 7 = 315*r/(64*v^6) := by
  have hr : 0 < freeDensity v := by unfold freeDensity; rw [max_eq_left hv.le]; positivity
  have hj := Coeff.pressure_jet hr
  dsimp only at hj ⊢
  rw [fermi_inverse hv] at hj
  simp only [List.cons.injEq, and_true] at hj
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := hj
  refine ⟨h1,h2,h3,h4,h5,h6,?_⟩
  have h7 := Coeff.pressure_deriv_at_density 6 hr
  rw [fermi_inverse hv] at h7
  rw [h7]
  norm_num [descPochhammer_succ_eval]
  ring

theorem pressureEnergyJet_pressure {h : ℝ} {u : Field} {x : Torus} (hu : 0 < u x) :
    pressureEnergyJet 0 h u x 0 = spectralPolynomial .pressure h u x := by
  obtain ⟨_,h₂,h₃,h₄,h₅,h₆,_⟩ := energyJet_endpoints hu
  simp only [pressureEnergyJet,zero_add,iteratedDeriv_zero,h₂,h₃,h₄,h₅,h₆]
  rfl

theorem pressureEnergyJet_density {h : ℝ} {u : Field} {x : Torus} (hu : 0 < u x) :
    pressureEnergyJet 1 h u x 0 = spectralPolynomial .density h u x := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := energyJet_endpoints hu
  simp only [pressureEnergyJet,Nat.reduceAdd,zero_add,h₁,h₃,h₄,h₅,h₆,h₇]
  rfl

def weightedCut {g : PolynomialRegime} (W : EnergyWindow g) (o : SpectralObservable)
    (E : ℝ) : ℝ := W.η E * o.weight E

/-- Removing the energy window makes each of the two sharp tests smooth,
including at the common threshold. -/
theorem EnergyWindow.smooth_awayTest {g : PolynomialRegime} (W : EnergyWindow g)
    (o : SpectralObservable) : ContDiff ℝ ∞ (W.awayTest o) := by
  have hw : ContDiff ℝ ∞ o.weight := by
    cases o <;> unfold SpectralObservable.weight <;> fun_prop
  rw [contDiff_iff_contDiffAt]
  intro E
  rcases lt_trichotomy E 0 with hE | rfl | hE
  · apply ((((contDiff_const (c := (1 : ℝ))).sub W.smooth).mul hw).contDiffAt).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hE] with z hz
    simp [EnergyWindow.awayTest, SpectralObservable.sharpTest, hz]
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    have hb := W.width_pos
    filter_upwards [Ioo_mem_nhds (show -(W.width/4) < 0 by linarith)
      (show 0 < W.width/4 by linarith)] with z hz
    simp [EnergyWindow.awayTest, W.plateau z (abs_le.mpr ⟨hz.1.le, hz.2.le⟩)]
  · apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hE] with z hz
    simp [EnergyWindow.awayTest, SpectralObservable.sharpTest, not_lt.mpr hz.le]

private theorem weightedCut_smooth {g : PolynomialRegime} (W : EnergyWindow g)
    (o : SpectralObservable) : ContDiff ℝ ∞ (weightedCut W o) := by
  apply W.smooth.mul
  cases o <;> unfold SpectralObservable.weight <;> fun_prop

/-- Smooth multiplier (1−η) times the sharp observable, evaluated on the
distribution coefficients by moving its two energy derivatives to the
weighted cutoff. The differentiated cutoff is supported away from the turning energy. -/
def awayPolynomial {g : PolynomialRegime} (W : EnergyWindow g) (o : SpectralObservable)
    (h : ℝ) (u : Field) (x : Torus) : ℝ :=
  -(∫ E in Icc (-W.width) 0,
    pressureEnergyJet 0 h u x E * deriv (deriv (weightedCut W o)) E)

theorem awayPolynomial_add_near {g : PolynomialRegime} (W : EnergyWindow g)
    (o : SpectralObservable) (h : ℝ) (u : Field) (x : Torus) (hp : W.width < u x) :
    awayPolynomial W o h u x + (∫ E in Icc (-W.width) 0,
      (W.η E * o.weight E) * shellPolynomial h u x E) = spectralPolynomial o h u x := by
  let a := -W.width
  let χ := weightedCut W o
  let Q := fun j => pressureEnergyJet j h u x
  have ha : a < 0 := neg_lt_zero.mpr W.width_pos
  have hq (j : ℕ) (E : ℝ) (hE : E ∈ Icc a 0) : HasDerivAt (Q j) (Q (j+1) E) E :=
    hasDerivAt_pressureEnergyJet _ _ _ _ (by linarith [hE.1,show a = -W.width from rfl])
  have hχ : ContDiff ℝ ∞ χ := weightedCut_smooth W o
  have dχ (E : ℝ) := (hχ.differentiable (by simp) E).hasDerivAt
  have hχ' : ContDiff ℝ ∞ (deriv χ) := hχ.deriv'
  have ddχ (E : ℝ) := (hχ'.differentiable (by simp) E).hasDerivAt
  let F := fun E => χ E * Q 1 E - deriv χ E * Q 0 E
  let f := fun E => χ E * Q 2 E - Q 0 E * deriv (deriv χ) E
  have dF (E : ℝ) (hE : E ∈ Icc a 0) : HasDerivAt F (f E) E := by
    convert ((dχ E).mul (hq 1 E hE)).sub ((ddχ E).mul (hq 0 E hE)) using 1
    dsimp [f]
    ring
  have hcQ (j : ℕ) : ContinuousOn (Q j) (Icc a 0) :=
    fun E hE => (hq j E hE).continuousAt.continuousWithinAt
  have hcχ'' : Continuous (deriv (deriv χ)) := (hχ'.deriv' (n := ∞)).continuous
  have hi₀ := ((hcQ 0).mul hcχ''.continuousOn).integrableOn_compact (μ := volume) isCompact_Icc
  have hi₂ := (hχ.continuous.continuousOn.mul (hcQ 2)).integrableOn_compact (μ := volume) isCompact_Icc
  have hf : ContinuousOn f (Icc a 0) :=
    (hχ.continuous.continuousOn.mul (hcQ 2)).sub ((hcQ 0).mul hcχ''.continuousOn)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := a) (b := 0) (f := F) (f' := f) (by rwa [uIcc_of_le ha.le])
    ((by rwa [uIcc_of_le ha.le] : ContinuousOn f (uIcc a 0)).intervalIntegrable)
  rw [intervalIntegral.integral_of_le ha.le, ← integral_Icc_eq_integral_Ioc] at he
  have hnear : χ =ᶠ[𝓝 0] o.weight := by
    filter_upwards [Ioo_mem_nhds (show -(W.width/4) < 0 by linarith [W.width_pos])
      (show 0 < W.width/4 by positivity [W.width_pos])] with E hE
    dsimp [χ,weightedCut]
    rw [W.plateau E (abs_le.mpr ⟨hE.1.le,hE.2.le⟩),one_mul]
  have hfar : χ =ᶠ[𝓝 a] (fun _ => 0) := by
    filter_upwards [gt_mem_nhds (show a < -(W.width/2) by dsimp [a]; linarith [W.width_pos])]
      with E hE
    dsimp [χ,weightedCut]
    rw [W.support E (by rw [abs_of_neg (by linarith [W.width_pos] : E < 0)]; linarith),zero_mul]
  have hzero : F a = 0 := by
    dsimp [F]
    rw [hfar.eq_of_nhds,hfar.deriv_eq]
    simp
  have hp0 : 0 < u x := W.width_pos.trans hp
  have hend : F 0 = spectralPolynomial o h u x := by
    dsimp [F]
    rw [hnear.eq_of_nhds,hnear.deriv_eq]
    cases o with
    | density =>
      have hw : deriv SpectralObservable.density.weight 0 = 0 := deriv_const _ _
      simpa [SpectralObservable.weight,Q,hw] using pressureEnergyJet_density (h := h) hp0
    | pressure =>
      have hw : deriv SpectralObservable.pressure.weight 0 = -1 := ((hasDerivAt_id (0 : ℝ)).neg).deriv
      simpa [SpectralObservable.weight,Q,hw] using pressureEnergyJet_pressure (h := h) hp0
  rw [hend,hzero,sub_zero] at he
  change (∫ E in Icc a 0, χ E * Q 2 E - Q 0 E * deriv (deriv χ) E) = _ at he
  have hiN : IntegrableOn (fun E => χ E * Q 2 E) (Icc a 0) := hi₂
  have hiA : IntegrableOn (fun E => Q 0 E * deriv (deriv χ) E) (Icc a 0) := hi₀
  rw [integral_sub hiN hiA] at he
  unfold awayPolynomial
  change -(∫ E in Icc a 0, Q 0 E * deriv (deriv χ) E) +
    (∫ E in Icc a 0, χ E * Q 2 E) = _
  linarith only [he]

end Kin
