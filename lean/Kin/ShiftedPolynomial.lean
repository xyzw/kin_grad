module

public import Kin.SharpExpansion
import Mathlib.Analysis.Calculus.MeanValue

/-! # The polynomial expansion on a Fermi energy window -/

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped Topology
namespace Kin

/-- Adding a constant changes only the coefficient of the zero Fourier mode. -/
theorem fourierCoeff_add_real {w : Field} (hw : Continuous w) (b : ℝ) (k : Mode) :
    fourierCoeff (fun x => w x + b) k = fourierCoeff w k + (if k = 0 then (b:ℂ) else 0) := by
  classical
  let : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
  let : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
    inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
  open UnitAddTorus in
  have H (m : Mode) : mFourierCoeff (mFourier m) k = if m = k then 1 else 0 := by
    rw [← mFourierCoeff_toLp, ← mFourierBasis_repr]
    change mFourierBasis.repr (mFourierLp 2 m) k = _
    rw [← coe_mFourierBasis, HilbertBasis.repr_self, lp.single_apply]
    simp [Pi.single_apply,eq_comm]
  have H₀ := H 0
  simp only [UnitAddTorus.mFourierCoeff, UnitAddTorus.mFourier_zero, ContinuousMap.one_apply,
    smul_eq_mul, mul_one] at H₀
  unfold fourierCoeff UnitAddTorus.mFourierCoeff
  simp only [Complex.ofReal_add,smul_eq_mul,mul_add]
  rw [integral_add,integral_mul_const,H₀]
  · by_cases hk : k = 0
    · simp [hk]
    · simp [hk,Ne.symm hk]
  · exact ((UnitAddTorus.mFourier (-k)).continuous.mul (Complex.continuous_ofReal.comp hw)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact ((UnitAddTorus.mFourier (-k)).continuous.mul continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- A fixed radius accommodates the zero-mode shifts after choosing the energy window. -/
def PolynomialRegime.enlarge (g : PolynomialRegime) (L : ℝ) : PolynomialRegime :=
  { g with M := 2*(g.M+|L|+1), radius_pos := by nlinarith [g.radius_pos, abs_nonneg L] }

theorem PolynomialRegime.shift_contains (g : PolynomialRegime) {h : ℝ} {u : Field}
    (hu : g.contains h u) (hh : 0 < h) (hh₁ : h ≤ 1) {E L : ℝ} (hL : 0 ≤ L)
    (hE : |E| ≤ L*h^3) : (g.enlarge L).contains h (fun x => u x + E) := by
  classical
  obtain ⟨w,rfl,hw,hball,hband⟩ := hu
  obtain ⟨hcont, hs, hnorm⟩ := hball
  let b := E / h^g.θ
  have hp := Real.rpow_pos_of_pos hh g.θ
  have hb : |b| ≤ L := by
    rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact hE.trans (mul_le_mul_of_nonneg_left (by
      rw [← Real.rpow_natCast h 3]
      exact Real.rpow_le_rpow_of_exponent_ge hh hh₁ (by norm_num; linarith [g.theta_lt])) hL)
  have fshift := fourierCoeff_add_real hcont b
  let weight (k : Mode) := (1 + frequencySq k)^(12/g.θ) * ‖fourierCoeff w k‖^2
  let shift (k : Mode) := (1 + frequencySq k)^(12/g.θ) * ‖fourierCoeff (fun x => w x+b) k‖^2
  let major (k : Mode) := 2 * weight k + if k = 0 then 2*b^2 else 0
  have point : HasSum (fun k : Mode => if k = 0 then 2*b^2 else 0) (2*b^2) :=
    hasSum_ite_eq 0 _
  have major_s : Summable major := (hs.mul_left 2).add point.summable
  have wpos (k : Mode) : 0 ≤ (1+frequencySq k)^(12/g.θ) := by
    have := Finset.sum_nonneg (s := Finset.univ) (f := fun i : Fin 3 => (2*Real.pi*(k i:ℝ))^2) (fun _ _ => sq_nonneg _)
    apply Real.rpow_nonneg
    unfold frequencySq
    linarith
  have shpos (k : Mode) : 0 ≤ shift k := mul_nonneg (wpos k) (sq_nonneg _)
  have hmaj (k : Mode) : shift k ≤ major k := by
    unfold shift major weight
    rw [fshift]
    split_ifs with hk
    · subst k
      simp only [frequencySq,Pi.zero_apply,Int.cast_zero,mul_zero,zero_pow (by decide : 2 ≠ 0),
        Finset.sum_const_zero,add_zero,Real.one_rpow,one_mul]
      have h := norm_add_le (fourierCoeff w 0) (b:ℂ)
      rw [Complex.norm_real,Real.norm_eq_abs] at h
      nlinarith [sq_abs b, sq_nonneg (‖fourierCoeff w 0‖-|b|),
        pow_le_pow_left₀ (norm_nonneg _) h 2]
    · simp only [add_zero]
      linarith [mul_nonneg (wpos k) (sq_nonneg ‖fourierCoeff w k‖)]
  have hs' := Summable.of_nonneg_of_le shpos hmaj major_s
  have hsum : ∑' k, shift k ≤ 2*(∑' k,weight k) + 2*b^2 := by
    apply (hs'.tsum_le_tsum hmaj major_s).trans_eq
    exact ((hs.hasSum.mul_left 2).add point).tsum_eq
  refine ⟨fun x => w x+b, ?_, hw.add contDiff_const, ⟨hcont.add continuous_const, hs', ?_⟩, ?_⟩
  · funext x
    dsimp [profile,PolynomialRegime.enlarge,b]
    field_simp
    ring
  · change Real.sqrt (∑' k, shift k) ≤ 2*(g.M+|L|+1)
    apply (Real.sqrt_le_iff).mpr
    have hpos := g.radius_pos
    rw [abs_of_nonneg hL]
    have hn : (∑' k, weight k) ≤ g.M^2 :=
      (Real.sqrt_le_iff.mp hnorm).2
    have hb' : b^2 ≤ L^2 := by nlinarith [sq_abs b,pow_le_pow_left₀ (abs_nonneg b) hb 2]
    constructor <;> nlinarith [mul_nonneg hpos.le hL]
  · intro k hk
    rw [fshift, hband k hk]
    have hk' : k ≠ 0 := by
      rintro rfl
      simp [frequencySq,PolynomialRegime.enlarge] at hk
      linarith [sq_nonneg (2*Real.pi*h^(-g.δ))]
    simp [hk']

theorem PolynomialRegime.uniform_range (g : PolynomialRegime) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ u, g.contains h u → ∀ x,
      u x ∈ Icc (g.background/2) (3*g.background/2) := by
  obtain ⟨B,_,H⟩ := FourierDilation.symbol_bounds FourierDilation.fourierEmbedding g
  have ht : Tendsto (fun h : ℝ => h^g.θ) (𝓝[>]0) (𝓝 0) :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).rpow_const_nhds_zero g.theta_pos
  have hs := ht.mul_const B
  rw [zero_mul] at hs
  filter_upwards [hs.eventually_lt_const (show 0 < g.background/2 by linarith [g.background_pos]),
    (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>]0)] with h hsize hh
  intro u hu x
  have H := abs_le.mp (FourierDilation.profile_deviation hh (H hh hu) x)
  exact ⟨by linarith [H.1],by linarith [H.2]⟩

/-- Theorem 2.6 applies with one constant throughout a fixed h³ energy window. -/
theorem shifted_density_expansion (I : PolynomialSpectralInputs) (g : PolynomialRegime)
    (L : ℝ) (hL : 0 ≤ L) : ∃ C > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ),
    ∀ u, g.contains h u → ∀ E, |E| ≤ L*h^3 →
    ∃ S : PressureEigenfamily h (fun x => u x+E), SpectralTraceFacts S ∧ ∀ x,
      |spectralDensityDiagonal S x - spectralPolynomial .density h (fun y => u y+E) x| ≤ C*h^6 := by
  obtain ⟨C,a,hC,ha,H⟩ := polynomial_sharp_expansion I (g.enlarge L)
  refine ⟨C,hC,mem_nhdsGT_iff_exists_Ioc_subset.mpr ⟨min a 1,lt_min ha zero_lt_one,?_⟩⟩
  intro h hh u hu E hE
  obtain ⟨_,S,hs,hb⟩ := H h hh.1 (hh.2.trans (min_le_left ..)) _ <|
    g.shift_contains hu hh.1 (hh.2.trans (min_le_right ..)) hL hE
  exact ⟨S,hs,fun x => (hb x).1⟩

end Kin
