module

public import Kin.TrialCutoff
public import Kin.DensityMismatch

/-! # Weighted Fourier norm estimates for the trial potential -/

@[expose] public section
noncomputable section

open MeasureTheory Finset
namespace Kin.TrialFourier

def mass (s : ℝ) (f : Field) (k : Mode) : ℝ := (1+frequencySq k)^s * ‖fourierCoeff f k‖^2

theorem freq_nonneg (k : Mode) : 0 ≤ frequencySq k := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem mass_nonneg (s : ℝ) (f : Field) (k : Mode) : 0 ≤ mass s f k :=
  mul_nonneg (Real.rpow_nonneg (add_nonneg zero_le_one (freq_nonneg k)) _) (sq_nonneg _)

theorem sqrt_mass (s : ℝ) (f : Field) (k : Mode) : Real.sqrt (mass s f k) =
    Real.sqrt ((1+frequencySq k)^s) * ‖fourierCoeff f k‖ := by
  rw [mass,Real.sqrt_mul (Real.rpow_nonneg (add_nonneg zero_le_one (freq_nonneg k)) _),Real.sqrt_sq (norm_nonneg _)]

/-- Minkowski's inequality in a weighted mode sum, by finite Cauchy-Schwarz
and convergence of the two squared norms. -/
theorem sqrt_triangle {a b c : Mode → ℝ} (ha : Summable a) (hb : Summable b)
    (ha₀ : ∀ k, 0 ≤ a k) (hb₀ : ∀ k, 0 ≤ b k) (hc₀ : ∀ k, 0 ≤ c k)
    (hc : ∀ k, Real.sqrt (c k) ≤ Real.sqrt (a k) + Real.sqrt (b k)) :
    Summable c ∧ Real.sqrt (∑' k, c k) ≤ Real.sqrt (∑' k, a k) + Real.sqrt (∑' k, b k) := by
  let X := ∑' k, a k
  let Y := ∑' k, b k
  have hfin (S : Finset Mode) : ∑ k ∈ S, c k ≤ (Real.sqrt X+Real.sqrt Y)^2 := by
    have h₁ : ∑ k ∈ S, a k ≤ X := ha.sum_le_tsum S (fun k _ => ha₀ k)
    have h₂ : ∑ k ∈ S, b k ≤ Y := hb.sum_le_tsum S (fun k _ => hb₀ k)
    have hcauchy := (Real.sum_sqrt_mul_sqrt_le S ha₀ hb₀).trans (mul_le_mul
      (Real.sqrt_le_sqrt h₁) (Real.sqrt_le_sqrt h₂) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    have hp (k : Mode) : c k ≤ a k+b k+2*(Real.sqrt (a k)*Real.sqrt (b k)) := by
      have H := pow_le_pow_left₀ (Real.sqrt_nonneg _) (hc k) 2
      nlinarith [Real.sq_sqrt (ha₀ k),Real.sq_sqrt (hb₀ k),Real.sq_sqrt (hc₀ k)]
    have H := Finset.sum_le_sum (s := S) (fun k _ => hp k)
    simp only [Finset.sum_add_distrib,← Finset.mul_sum] at H
    nlinarith [Real.sq_sqrt (show 0 ≤ X from tsum_nonneg ha₀),Real.sq_sqrt (show 0 ≤ Y from tsum_nonneg hb₀)]
  have hs := summable_of_sum_le hc₀ hfin
  exact ⟨hs,(Real.sqrt_le_iff).mpr ⟨add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),
    le_of_tendsto_of_tendsto' hs.hasSum tendsto_const_nhds hfin⟩⟩

theorem ball_const (s a : ℝ) : InSobolevBall s |a| (fun _ => a) := by
  have hz (k : Mode) : fourierCoeff (fun _ => 0) k = 0 := by
    simp [fourierCoeff,UnitAddTorus.mFourierCoeff]
  have he (k : Mode) : fourierCoeff (fun _ => a) k = if k=0 then (a:ℂ) else 0 := by
    simpa [hz] using fourierCoeff_add_real (w := (fun _ => 0)) continuous_const a k
  have H (k : Mode) : mass s (fun _ => a) k = if k=0 then |a|^2 else 0 := by
    rw [mass,he]
    by_cases h : k=0
    · subst k
      simp [frequencySq,Complex.norm_real,Real.norm_eq_abs]
    · simp [h]
  have hsum : HasSum (mass s (fun _ => a)) (|a|^2) := by
    rw [funext H]
    exact hasSum_ite_eq (0:Mode) _
  exact ⟨continuous_const,hsum.summable, by change Real.sqrt (∑' k, mass s (fun _ => a) k) ≤ _; rw [hsum.tsum_eq,Real.sqrt_sq (abs_nonneg _)]⟩

theorem ball_mono {s j R : ℝ} {f : Field} (hj : j ≤ s) (hf : InSobolevBall s R f) : InSobolevBall j R f := by
  have H (k : Mode) : mass j f k ≤ mass s f k := mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_le (by linarith [freq_nonneg k]) hj) (sq_nonneg _)
  have hs := Summable.of_nonneg_of_le (mass_nonneg j f) H hf.2.1
  exact ⟨hf.1,hs,(Real.sqrt_le_sqrt (hs.tsum_le_tsum H hf.2.1)).trans hf.2.2⟩

theorem coeff_smul {f : Field} (a : ℝ) (hf : Continuous f) (k : Mode) :
    fourierCoeff (fun x => a*f x) k = (a:ℂ)*fourierCoeff f k := by
  simpa using coeff_lin f f hf hf a 0 k

theorem sobolevSize_smul {s : ℝ} {f : Field} (a : ℝ) (hf : Continuous f) :
    DensityMatching.sobolevSize s (fun x => a*f x) = |a| * DensityMatching.sobolevSize s f := by
  have H (k : Mode) : mass s (fun x => a*f x) k = |a|^2 * mass s f k := by
    simp only [mass,coeff_smul a hf,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    ring
  change Real.sqrt (∑' k, mass s (fun x => a*f x) k) = _
  simp_rw [H]
  rw [tsum_mul_left,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (abs_nonneg _)]
  rfl

theorem ball_smul {s R : ℝ} {f : Field} (a : ℝ) (hf : InSobolevBall s R f) :
    InSobolevBall s (|a| * R) (fun x => a*f x) := by
  have H (k : Mode) : mass s (fun x => a*f x) k = |a|^2*mass s f k := by
    simp only [mass,coeff_smul a hf.1,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    ring
  refine ⟨continuous_const.mul hf.1, ?_, ?_⟩
  · change Summable (mass s (fun x => a*f x))
    exact (hf.2.1.mul_left (|a|^2)).congr (fun k => (H k).symm)
  · change DensityMatching.sobolevSize s (fun x => a*f x) ≤ _
    rw [sobolevSize_smul a hf.1]
    exact mul_le_mul_of_nonneg_left hf.2.2 (abs_nonneg _)

theorem ball_add {s A B : ℝ} {f g : Field} (hf : InSobolevBall s A f) (hg : InSobolevBall s B g) :
    InSobolevBall s (A+B) (fun x => f x+g x) := by
  have H (k : Mode) : fourierCoeff (fun x => f x + g x) k = fourierCoeff f k + fourierCoeff g k := by
    simpa using coeff_lin f g hf.1 hg.1 1 1 k
  obtain ⟨hs,hn⟩ := sqrt_triangle (a := mass s f) (b := mass s g) hf.2.1 hg.2.1 (mass_nonneg s f) (mass_nonneg s g) (mass_nonneg s (fun x => f x+g x))
    (fun k => by rw [sqrt_mass,sqrt_mass,sqrt_mass,H,← mul_add]; exact mul_le_mul_of_nonneg_left (norm_add_le ..) (Real.sqrt_nonneg _))
  exact ⟨hf.1.add hg.1,hs,hn.trans (add_le_add hf.2.2 hg.2.2)⟩

theorem cut_ball {h δ s R : ℝ} {f : Field} (hh : 0 < h) (hf : InSobolevBall s R f) :
    InSobolevBall s R (fourierCut h δ f) := by
  have H (k : Mode) : mass s (fourierCut h δ f) k ≤ mass s f k := by
    unfold mass
    rw [coeff_cut hh]
    split
    · rfl
    · simpa [mass] using mass_nonneg s f k
  have hs := Summable.of_nonneg_of_le (mass_nonneg _ _) H hf.2.1
  exact ⟨continuous_cut hh f,hs,(Real.sqrt_le_sqrt (hs.tsum_le_tsum H hf.2.1)).trans hf.2.2⟩

def gain : ℝ := 1+(2*Real.pi)^2

theorem gain_nonneg : 0 ≤ gain := by unfold gain; positivity

private theorem cut_gain_of_scale {h δ s R L : ℝ} {f : Field} (hh : 0 < h)
    (hbase : h^2 ≤ L) (hband : h^2*(h^(-δ))^2 ≤ L) (hf : InSobolevBall (s-2) R f) :
    InSobolevBall s ((gain*L)*R) (fun x => h^2*fourierCut h δ f x) := by
  have hL : 0 ≤ gain*L := mul_nonneg gain_nonneg ((sq_nonneg h).trans hbase)
  have H (k : Mode) : mass s (fun x => h^2*fourierCut h δ f x) k ≤ (gain*L)^2*mass (s-2) f k := by
    unfold mass
    rw [coeff_smul _ (continuous_cut hh f),coeff_cut hh]
    by_cases hk : retained h δ k
    · rw [ite_eq_left hk,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg h)]
      let X := 1+frequencySq k
      have hX : 0 < X := by dsimp [X]; linarith [freq_nonneg k]
      have hcut : h^2*X ≤ gain*L := by
        have q : h^2*frequencySq k ≤ (2*Real.pi)^2*L := calc
          _ ≤ h^2*(2*Real.pi*h^(-δ))^2 := mul_le_mul_of_nonneg_left hk (sq_nonneg h)
          _ = (2*Real.pi)^2*(h^2*(h^(-δ))^2) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hband (sq_nonneg _)
        dsimp [X,gain]
        linarith
      have hw : X^s = X^(s-2)*X^2 := by rw [← Real.rpow_natCast X 2,← Real.rpow_add hX]; congr 1; push_cast; ring
      change X^s*(h^2*‖fourierCoeff f k‖)^2 ≤ _
      rw [hw]
      calc
        _ = (h^2*X)^2 * (X^(s-2)*‖fourierCoeff f k‖^2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) hX.le) hcut 2)
          (mul_nonneg (Real.rpow_nonneg hX.le _) (sq_nonneg _))
    · simp only [ite_eq_right hk,mul_zero,norm_zero,zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg (sq_nonneg (gain*L)) (mass_nonneg (s-2) f k)
  have major := hf.2.1.mul_left ((gain*L)^2)
  have hs := Summable.of_nonneg_of_le (mass_nonneg _ _) H major
  refine ⟨continuous_const.mul (continuous_cut hh f),hs,?_⟩
  have HB := Real.sqrt_le_sqrt (hs.tsum_le_tsum H major)
  rw [tsum_mul_left,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hL] at HB
  exact HB.trans (mul_le_mul_of_nonneg_left hf.2.2 hL)

private theorem cutoff_scale {h : ℝ} (hh : 0 < h) (δ : ℝ) :
    h^2*(h^(-δ))^2 = h^(2-2*δ) := by
  rw [← Real.rpow_natCast h 2, ← Real.rpow_mul_natCast hh.le, ← Real.rpow_add hh]
  congr 1
  push_cast
  ring

/-- The order-two Bernstein gain in Step 1, with the physical frequency factor 2π. -/
theorem correction_cut_ball_bernstein {h δ s R : ℝ} {f : Field} (hh : 0 < h) (hh₁ : h ≤ 1) (hd : 0 ≤ δ)
    (hf : InSobolevBall (s-2) R f) : InSobolevBall s (gain*h^(2-2*δ)*R) (fun x => h^2*fourierCut h δ f x) := by
  apply cut_gain_of_scale hh _ (cutoff_scale hh δ).le hf
  rw [← Real.rpow_natCast h 2]
  exact Real.rpow_le_rpow_of_exponent_ge hh hh₁ (by push_cast; linarith)

/-- Dropping the small factor gives a uniform radius throughout the cutoff range. -/
theorem correction_cut_ball {h δ s R : ℝ} {f : Field} (hh : 0 < h) (hh₁ : h ≤ 1) (hd : δ ≤ 1)
    (hf : InSobolevBall (s-2) R f) : InSobolevBall s (gain*R) (fun x => h^2*fourierCut h δ f x) := by
  have he : h^(2-2*δ) ≤ 1 := Real.rpow_le_one hh.le hh₁ (by linarith)
  by_cases hδ : 0 ≤ δ
  · obtain ⟨hc,hs,hn⟩ := correction_cut_ball_bernstein hh hh₁ hδ hf
    exact ⟨hc,hs,hn.trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left he gain_nonneg).trans_eq (mul_one gain)) ((Real.sqrt_nonneg _).trans hf.2.2))⟩
  · simpa only [mul_one] using cut_gain_of_scale hh (pow_le_one₀ hh.le hh₁ (n := 2))
      ((cutoff_scale hh δ).le.trans he) hf

end Kin.TrialFourier
