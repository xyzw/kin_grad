module

public import Kin.SpectralPrimitives
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Compressibility of the fourth-order polynomial density -/

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology
namespace Kin

/-- Operator bounds for the two finite linear forms in derivatives of the free pressure.
Their coefficients are spatial derivatives of the classical trial potential through order four. -/
structure DensityJetBound (A : ℝ) (u : Field) : Prop where
  second : ∀ x a b, |heatSecond u x a b| ≤ A*(|a|+|b|)
  fourth : ∀ x a b c d, |heatFourth u x a b c d| ≤ A*(|a|+|b|+|c|+|d|)

private theorem partial_shift (u : Field) (E : ℝ) (i : Fin 3) :
    partialD i (fun x => u x+E) = partialD i u := by
  funext x
  exact deriv_add_const _

private theorem laplacian_shift (u : Field) (E : ℝ) :
    laplacian (fun x => u x+E) = laplacian u := by
  funext x
  simp [laplacian,partial_shift]

/-- A constant potential shift translates the energy argument while fixing all spatial jets. -/
theorem shifted_density_jet {u : Field} {x : Torus} {h E : ℝ} (hv : 0 < E+u x) :
    spectralPolynomial .density h (fun y => u y+E) x = pressureEnergyJet 1 h u x E := by
  rw [← pressureEnergyJet_density (by linarith : 0 < u x+E)]
  simp [pressureEnergyJet, heatSecond, heatFourth, gradSq, partial_shift, laplacian_shift, add_comm E]

/-- On a compact positive interval the compressibility is positive and all the
energy derivatives appearing in the shell polynomial are uniformly bounded. -/
private theorem free_jet_bounds {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∃ k B : ℝ, 0 < k ∧ 0 < B ∧ ∀ v ∈ Icc a b,
      k ≤ iteratedDeriv 2 Coeff.freePressure v ∧
      ∀ j : ℕ, j ≤ 8 → |iteratedDeriv j Coeff.freePressure v| ≤ B := by
  let d := fun (j : ℕ) v => iteratedDeriv j Coeff.freePressure v
  have hc (j) : ContinuousOn (d j) (Icc a b) := fun v hv =>
    (freePressure_smooth (ha.trans_le hv.1) j).continuousAt.continuousWithinAt
  have hn := nonempty_Icc.mpr hab
  obtain ⟨v,hv,hmin⟩ := isCompact_Icc.exists_isMinOn hn (hc 2)
  let maj := fun v => ∑ j ∈ Finset.range 9, |d j v|
  have hm : ContinuousOn maj (Icc a b) := continuousOn_finsetSum _ (fun j _ => (hc j).abs)
  obtain ⟨w,hw,hmax⟩ := isCompact_Icc.exists_isMaxOn hn hm
  have hpos : 0 < d 2 v := by
    have H := (energyJet_endpoints (ha.trans_le hv.1)).2.1
    change 0 < iteratedDeriv 2 Coeff.freePressure v
    dsimp only at H
    rw [H]
    unfold Coeff.p2 freeDensity
    rw [max_eq_left (ha.trans_le hv.1).le]
    positivity [ha.trans_le hv.1]
  refine ⟨d 2 v, |maj w|+1,hpos,by positivity,?_⟩
  intro y hy
  refine ⟨hmin hy,?_⟩
  intro j hj
  have hle : |d j y| ≤ maj y := Finset.single_le_sum (f := fun i => |d i y|)
    (fun i _ => abs_nonneg _) (Finset.mem_range.mpr (by omega))
  exact hle.trans ((hmax hy).trans ((le_abs_self _).trans (by linarith)))

private theorem jet_perturbation {j : ℕ} (hj : j ≤ 2) {h A B z : ℝ} {u : Field} {x : Torus}
    (U : DensityJetBound A u) (hA : 0 ≤ A) (hh : 0 ≤ h) (hh₁ : h ≤ 1)
    (H : ∀ i : ℕ, i ≤ 8 → |iteratedDeriv i Coeff.freePressure (z+u x)| ≤ B) :
    |pressureEnergyJet j h u x z - iteratedDeriv j Coeff.freePressure (z+u x)| ≤ h^2*(6*A*B) := by
  let d := fun i => iteratedDeriv (j+i) Coeff.freePressure (z+u x)
  have bd (i : ℕ) (hi : i ≤ 6) : |d i| ≤ B := H (j+i) (by omega)
  have h₂ := (U.second x (d 2) (d 3)).trans (mul_le_mul_of_nonneg_left
    (show |d 2|+|d 3| ≤ 2*B by linarith [bd 2 (by decide),bd 3 (by decide)]) hA)
  have h₄ := (U.fourth x (d 3) (d 4) (d 5) (d 6)).trans (mul_le_mul_of_nonneg_left
    (show |d 3|+|d 4|+|d 5|+|d 6| ≤ 4*B by linarith [bd 3 (by decide),bd 4 (by decide),bd 5 (by decide),bd 6 (by decide)]) hA)
  change |d 0 + h^2*heatSecond u x (d 2) (d 3) + h^4*heatFourth u x (d 3) (d 4) (d 5) (d 6) - d 0| ≤ _
  rw [show ∀ l r s : ℝ, l+r+s-l=r+s by intros; ring]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg h),abs_of_nonneg (pow_nonneg hh 4)]
  have hs : h^4 ≤ h^2 := pow_le_pow_of_le_one hh hh₁ (by decide)
  linarith only [mul_le_mul hs h₄ (abs_nonneg _) (sq_nonneg _),mul_le_mul_of_nonneg_left h₂ (sq_nonneg h)]

/-- On the same positive interval the zeroth order density supplies a
uniform lower bound for all the polynomial densities. -/
theorem uniform_symbol_lower {a b A : ℝ} (ha : 0 < a) (hab : a ≤ b) (hA : 0 ≤ A) :
    ∃ c > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ u, DensityJetBound A u → ∀ x E,
      E+u x ∈ Icc a b → 2*c ≤ spectralPolynomial .density h (fun y => u y+E) x := by
  obtain ⟨_,B,_,hB,bounds⟩ := free_jet_bounds ha hab
  have hp : 0 < freeDensity a := by
    unfold freeDensity
    rw [max_eq_left ha.le]
    positivity
  have ht : Tendsto (fun h : ℝ => h^2*(6*A*B)) (𝓝[>]0) (𝓝 0) := by
    have H : Continuous (fun h : ℝ => h^2*(6*A*B)) := by fun_prop
    simpa [ContinuousWithinAt] using H.continuousAt.continuousWithinAt (x := (0:ℝ)) (s := Ioi 0)
  refine ⟨freeDensity a/4,by positivity,?_⟩
  filter_upwards [ht.eventually_lt_const (show 0 < freeDensity a/2 by positivity),
    (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>]0), mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one)]
    with h he hh hh₁
  intro u U x E hv
  have pos := ha.trans_le hv.1
  have hj := jet_perturbation (j := 1) (by decide) U hA (le_of_lt hh) hh₁ (bounds _ hv).2
  have hmono : freeDensity a ≤ freeDensity (E+u x) := by
    unfold freeDensity
    rw [max_eq_left ha.le,max_eq_left pos.le]
    gcongr
    exact hv.1
  have h₁ := (energyJet_endpoints pos).1
  dsimp only at h₁
  rw [shifted_density_jet pos]
  linarith [(abs_le.mp hj).1]

/-- The constants bounding the response to an energy shift are fixed before
the width Λ of the mass-bracketing window is chosen. -/
theorem uniform_symbol_slope {a b A : ℝ} (ha : 0 < a) (hab : a ≤ b) (hA : 0 ≤ A) :
    ∃ k K : ℝ, 0 < k ∧ 0 < K ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
    ∀ u, DensityJetBound A u → ∀ x (e f : ℝ), e ≤ f → a ≤ u x+e → u x+f ≤ b →
      k*(f-e) ≤ spectralPolynomial .density h (fun y => u y+f) x -
        spectralPolynomial .density h (fun y => u y+e) x ∧
      spectralPolynomial .density h (fun y => u y+f) x -
        spectralPolynomial .density h (fun y => u y+e) x ≤ K*(f-e) := by
  obtain ⟨k,B,hk,hB,bounds⟩ := free_jet_bounds ha hab
  have ht : Tendsto (fun h : ℝ => h^2*(6*A*B)) (𝓝[>]0) (𝓝 0) := by
    have H : Continuous (fun h : ℝ => h^2*(6*A*B)) := by fun_prop
    simpa [ContinuousWithinAt] using H.continuousAt.continuousWithinAt (x := (0:ℝ)) (s := Ioi 0)
  refine ⟨k/2,B+k,by positivity,by positivity,?_⟩
  filter_upwards [ht.eventually_lt_const (show 0 < k/2 by positivity),
    (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>]0), mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one)]
    with h he hh hh₁
  intro u U x e f hef hae hfb
  rcases hef.eq_or_lt with rfl | hef
  · simp
  have hv (z : ℝ) (hz : z ∈ Icc e f) : z+u x ∈ Icc a b := ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have diff (z : ℝ) (hz : z ∈ Icc e f) := hasDerivAt_pressureEnergyJet 1 h u x
    (ha.trans_le (hv z hz).1)
  obtain ⟨z,hz,hz'⟩ := exists_hasDerivAt_eq_slope (pressureEnergyJet 1 h u x)
    (pressureEnergyJet 2 h u x) hef
    (fun z hz => (diff z hz).continuousAt.continuousWithinAt)
    (fun z hz => diff z (Ioo_subset_Icc_self hz))
  rw [eq_div_iff (sub_ne_zero.mpr hef.ne')] at hz'
  let d := fun j => iteratedDeriv j Coeff.freePressure (z+u x)
  obtain ⟨hlo,H⟩ := bounds _ (hv z (Ioo_subset_Icc_self hz))
  have heps := jet_perturbation (j := 2) (by decide) U hA (le_of_lt hh) hh₁ H
  change k ≤ d 2 at hlo
  rw [shifted_density_jet (by linarith : 0 < f+u x),shifted_density_jet (by linarith : 0 < e+u x),← hz']
  constructor
  · exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp heps).1]) (sub_nonneg.mpr hef.le)
  · have H₂ := (le_abs_self (d 2)).trans (H 2 (by decide))
    exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp heps).2]) (sub_nonneg.mpr hef.le)

end Kin
