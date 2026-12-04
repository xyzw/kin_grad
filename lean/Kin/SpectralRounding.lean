module

public import Kin.Basic
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Removing the energy smoothing in Theorem 2.6

The measure is the localized positive spectral measure ημ. Bounds on its
convolution need only hold almost everywhere for this measure. Positivity on
the core of the kernel controls the mass of each energy bin. A finite second
moment controls the error of the rounded step on successive pairs of bins. -/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Function

namespace Kin.SpectralRounding

/-- Properties used here of the fixed normalized nonnegative Schwartz kernel.
A fixed dilation allows the interval of strict positivity to contain [-1,1]. -/
structure Kernel where
  κ : ℝ → ℝ
  continuous : Continuous κ
  nonneg : ∀ t, 0 ≤ κ t
  bounded : ∃ U, ∀ t, κ t ≤ U
  integrable : Integrable κ
  normalized : ∫ t, κ t = 1
  finiteMoment : Integrable (fun t => (1 + |t|)^2 * κ t)
  core : ℝ
  core_pos : 0 < core
  core_le : ∀ t, |t| ≤ 1 → core ≤ κ t

def moment (K : Kernel) : ℝ := ∫ t, (1 + |t|)^2 * K.κ t

theorem moment_nonneg (K : Kernel) : 0 ≤ moment K :=
  integral_nonneg fun t => mul_nonneg (sq_nonneg _) (K.nonneg t)

def sharpStep (E : ℝ) : ℝ := if E < 0 then 1 else 0

def roundedStep (K : Kernel) (ε E : ℝ) : ℝ := ∫ t in Iic (-E/ε), K.κ t

def weightedConvolution (K : Kernel) (ε : ℝ) (μ : Measure ℝ) (w : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∫ E, w E * (K.κ ((z-E)/ε)/ε) ∂μ

def convolution (K : Kernel) (ε : ℝ) (μ : Measure ℝ) (z : ℝ) : ℝ :=
  ∫ E, K.κ ((z-E)/ε)/ε ∂μ

@[simp] theorem weightedConvolution_one (K : Kernel) (ε : ℝ) (μ : Measure ℝ) (z : ℝ) :
    weightedConvolution K ε μ (fun _ => 1) z = convolution K ε μ z := by
  simp [weightedConvolution, convolution]

private theorem moment_tail (K : Kernel) {a : ℝ} (s : Set ℝ) (hs : MeasurableSet s)
    (ht : ∀ t ∈ s, |a| ≤ |t|) :
    (1+|a|)^2 * (∫ t in s, K.κ t) ≤ moment K := by
  rw [← integral_const_mul]
  calc
    _ ≤ ∫ t in s, (1+|t|)^2 * K.κ t := by
      apply integral_mono_ae ((K.integrable.const_mul _).restrict) K.finiteMoment.restrict
      filter_upwards [ae_restrict_mem (μ := volume) hs] with t hts
      apply mul_le_mul_of_nonneg_right _ (K.nonneg t)
      exact pow_le_pow_left₀ (by positivity) (add_le_add_right (ht t hts) 1) 2
    _ ≤ _ := setIntegral_le_integral K.finiteMoment
      (ae_of_all _ fun t => mul_nonneg (sq_nonneg _) (K.nonneg t))

theorem step_decay (K : Kernel) {ε : ℝ} (hε : 0 < ε) (E : ℝ) :
    |sharpStep E - roundedStep K ε E| ≤ moment K / (1 + |E|/ε)^2 := by
  have hpos : 0 < (1 + |E| / ε)^2 := by positivity
  apply (le_div_iff₀ hpos).mpr
  rw [mul_comm]
  unfold sharpStep roundedStep
  by_cases hn : E < 0
  · simp only [ite_eq_left hn]
    have hsplit := integral_add_compl (μ := volume) (measurableSet_Iic (a := -E/ε)) K.integrable
    rw [K.normalized] at hsplit
    rw [show 1 - (∫ t in Iic (-E/ε), K.κ t) = ∫ t in (Iic (-E/ε))ᶜ, K.κ t by linarith,
      abs_of_nonneg (integral_nonneg K.nonneg)]
    rw [show |E|/ε = |E/ε| by rw [abs_div, abs_of_pos hε]]
    apply moment_tail K _ measurableSet_Iic.compl
    intro t ht
    have h : -E/ε < t := lt_of_not_ge ht
    rw [abs_of_neg (div_neg_of_neg_of_pos hn hε), abs_of_nonneg (by linarith [div_pos (neg_pos.mpr hn) hε] : 0 ≤ t), ← neg_div]
    exact h.le
  · simp only [ite_eq_right hn, zero_sub, abs_neg]
    rw [abs_of_nonneg (show 0 ≤ ∫ t in Iic (-E/ε), K.κ t from integral_nonneg K.nonneg)]
    rw [show |E|/ε = |E/ε| by rw [abs_div, abs_of_pos hε]]
    apply moment_tail K _ measurableSet_Iic
    intro t ht
    have h : t ≤ -E/ε := ht
    have ha := div_nonneg (le_of_not_gt hn) hε.le
    rw [abs_of_nonneg ha, abs_of_nonpos (by rw [neg_div] at h; linarith : t ≤ 0)]
    rw [neg_div] at h
    linarith

private theorem kernel_integrable (K : Kernel) {ε z : ℝ} (hε : 0 < ε)
    (μ : Measure ℝ) [IsFiniteMeasure μ] : Integrable (fun E => K.κ ((z-E)/ε)/ε) μ := by
  obtain ⟨U, hU⟩ := K.bounded
  apply (integrable_const (μ := μ) (U/ε)).mono'
  · exact (K.continuous.comp (by fun_prop : Continuous (fun E : ℝ => (z-E)/ε))).div_const ε |>.aestronglyMeasurable
  · filter_upwards with E
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (K.nonneg _) hε.le)]
    exact div_le_div_of_nonneg_right (hU _) hε.le

/-- Any measurable set of diameter at most ε has mass at most M ε / core.
Choosing a center inside the set only requires an a.e. convolution bound. -/
theorem mass_of_diameter (K : Kernel) {ε M : ℝ} (hε : 0 < ε) (hM : 0 ≤ M)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hb : ∀ᵐ z ∂μ, convolution K ε μ z ≤ M)
    (s : Set ℝ) (hs : MeasurableSet s) (hd : ∀ x ∈ s, ∀ y ∈ s, |x-y| ≤ ε) :
    μ.real s ≤ M * ε / K.core := by
  by_cases hc : ∃ z ∈ s, convolution K ε μ z ≤ M
  · obtain ⟨z, hz, hzM⟩ := hc
    have hdom : (∫ _ in s, K.core / ε ∂μ) ≤ convolution K ε μ z := by
      calc
        _ ≤ ∫ E in s, K.κ ((z-E)/ε)/ε ∂μ := by
          apply integral_mono_ae (integrable_const _) (kernel_integrable K hε μ).restrict
          filter_upwards [ae_restrict_mem (μ := μ) hs] with E hE
          apply div_le_div_of_nonneg_right _ hε.le
          apply K.core_le
          rw [abs_div, abs_of_pos hε, div_le_one hε]
          exact hd z hz E hE
        _ ≤ _ := setIntegral_le_integral (kernel_integrable K hε μ)
          (ae_of_all _ fun E => div_nonneg (K.nonneg _) hε.le)
    rw [setIntegral_const, smul_eq_mul] at hdom
    apply (le_div_iff₀ K.core_pos).mpr
    calc μ.real s * K.core = μ.real s * (K.core / ε) * ε := by field_simp
         _ ≤ M * ε := mul_le_mul_of_nonneg_right (hdom.trans hzM) hε.le
  · have hμ : μ s = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hb] with z hz hzs using hc ⟨z, hzs, hz⟩
    rw [Measure.real, hμ, ENNReal.toReal_zero]
    exact div_nonneg (mul_nonneg hM hε.le) K.core_pos.le

private def shell (ε : ℝ) (n : ℕ) : Set ℝ :=
  {E | (n : ℝ) ≤ |E|/ε ∧ |E|/ε < (n : ℝ)+1}

private theorem shell_measurable (ε : ℝ) (n : ℕ) : MeasurableSet (shell ε n) :=
  (measurableSet_Ico.preimage (by fun_prop : Measurable (fun E : ℝ => |E|/ε)))

private theorem shell_mass (K : Kernel) {ε M : ℝ} (hε : 0 < ε) (hM : 0 ≤ M)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (hb : ∀ᵐ z ∂μ, convolution K ε μ z ≤ M) (n : ℕ) :
    μ.real (shell ε n) ≤ 2*(M*ε/K.core) := by
  let A := shell ε n ∩ Ici 0
  let B := shell ε n ∩ Iic 0
  have hdiff {x y : ℝ} (hx : x ∈ shell ε n) (hy : y ∈ shell ε n) :
      abs (|x| - |y|) ≤ ε := by
    have h₁ := (le_div_iff₀ hε).mp hx.1
    have h₂ := (div_lt_iff₀ hε).mp hx.2
    have h₃ := (le_div_iff₀ hε).mp hy.1
    have h₄ := (div_lt_iff₀ hε).mp hy.2
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hA := mass_of_diameter K hε hM μ hb A ((shell_measurable _ _).inter measurableSet_Ici)
    (by intro x hx y hy; simpa only [abs_of_nonneg (show 0 ≤ x from hx.2),
      abs_of_nonneg (show 0 ≤ y from hy.2)] using hdiff hx.1 hy.1)
  have hB := mass_of_diameter K hε hM μ hb B ((shell_measurable _ _).inter measurableSet_Iic)
    (by
      intro x hx y hy
      have hh := hdiff hx.1 hy.1
      rw [abs_of_nonpos (show x ≤ 0 from hx.2), abs_of_nonpos (show y ≤ 0 from hy.2),
        neg_sub_neg, abs_sub_comm] at hh
      exact hh)
  have hu : shell ε n ⊆ A ∪ B := fun x hx => (le_total 0 x).elim
    (fun h => Or.inl ⟨hx, h⟩) (fun h => Or.inr ⟨hx, h⟩)
  calc
    _ ≤ μ.real A + μ.real B := (measureReal_mono hu).trans (measureReal_union_le _ _)
    _ ≤ _ := by linarith

def binWeight (n : ℕ) : ℝ := 1/((n : ℝ)+1)^2

private theorem binWeight_summable : Summable binWeight := by
  unfold binWeight
  simpa [Nat.cast_add] using
    (summable_nat_add_iff (f := fun n : ℕ => 1/(n : ℝ)^2) 1).2
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))

def roundingConstant (K : Kernel) (M W : ℝ) : ℝ :=
  W * moment K * (2*M/K.core) * ∑' n, binWeight n

theorem roundingConstant_nonneg (K : Kernel) {M W : ℝ} (hM : 0 ≤ M) (hW : 0 ≤ W) :
    0 ≤ roundingConstant K M W := by
  have hs : 0 ≤ ∑' n, binWeight n := tsum_nonneg fun n => by unfold binWeight; positivity
  exact mul_nonneg (mul_nonneg (mul_nonneg hW (moment_nonneg K))
    (div_nonneg (by linarith) K.core_pos.le)) hs

/-- The uniform O(ε) error applies to w=1 and w(E)=-E on a compactly
localized spectral measure. At E=0 the strict projector convention is retained. -/
theorem sharp_rounding (K : Kernel) {ε M W : ℝ} (hε : 0 < ε) (hM : 0 ≤ M) (hW : 0 ≤ W)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (w : ℝ → ℝ)
    (hb : ∀ᵐ z ∂μ, convolution K ε μ z ≤ M)
    (hw : ∀ᵐ E ∂μ, |w E| ≤ W)
    (hq : Integrable (fun E => w E * sharpStep E) μ)
    (hr : Integrable (fun E => w E * roundedStep K ε E) μ) :
    |(∫ E, w E * sharpStep E ∂μ) - ∫ E, w E * roundedStep K ε E ∂μ| ≤
      roundingConstant K M W * ε := by
  let f := fun E => w E * sharpStep E - w E * roundedStep K ε E
  have hf : Integrable f μ := hq.sub hr
  have huniv : ⋃ n, shell ε n = univ := by
    apply eq_univ_of_forall
    intro E
    exact mem_iUnion.mpr ⟨⌊|E|/ε⌋₊,
      Nat.floor_le (div_nonneg (abs_nonneg _) hε.le), Nat.lt_floor_add_one _⟩
  have hdis : Pairwise (Disjoint on shell ε) := by
    intro n m hne
    refine Set.disjoint_left.mpr fun E hn hm => hne ?_
    have hfn : ⌊|E|/ε⌋₊ = n := Nat.floor_eq_iff (div_nonneg (abs_nonneg _) hε.le) |>.mpr hn
    have hfm : ⌊|E|/ε⌋₊ = m := Nat.floor_eq_iff (div_nonneg (abs_nonneg _) hε.le) |>.mpr hm
    exact hfn.symm.trans hfm
  let c := W * moment K * (2*M/K.core) * ε
  have hsum : HasSum (fun n => ∫ E in shell ε n, |f E| ∂μ) (∫ E, |f E| ∂μ) := by
    simpa only [huniv, setIntegral_univ] using
      hasSum_integral_iUnion (fun n => shell_measurable ε n) hdis hf.abs.integrableOn
  have hbin (n : ℕ) : (∫ E in shell ε n, |f E| ∂μ) ≤ c * binWeight n := by
    let d := W * moment K * binWeight n
    have hd : 0 ≤ d := by
      exact mul_nonneg (mul_nonneg hW (moment_nonneg K)) (by unfold binWeight; positivity)
    have hlocal : ∀ᵐ E ∂μ.restrict (shell ε n), |f E| ≤ d := by
      filter_upwards [ae_restrict_mem (μ := μ) (shell_measurable ε n), ae_restrict_of_ae hw] with E hn hwE
      change |w E * sharpStep E - w E * roundedStep K ε E| ≤ d
      rw [← mul_sub, abs_mul]
      calc
        _ ≤ W * (moment K / (1+|E|/ε)^2) :=
          mul_le_mul hwE (step_decay K hε E) (abs_nonneg _) hW
        _ ≤ W * (moment K / ((n:ℝ)+1)^2) := by
          apply mul_le_mul_of_nonneg_left _ hW
          apply div_le_div_of_nonneg_left (moment_nonneg K) (by positivity)
          exact pow_le_pow_left₀ (by positivity) (by linarith [hn.1]) 2
        _ = d := by dsimp [d, binWeight]; ring
    calc
      _ ≤ ∫ _ in shell ε n, d ∂μ := integral_mono_ae hf.abs.restrict (integrable_const _) hlocal
      _ = d * μ.real (shell ε n) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ d * (2*(M*ε/K.core)) := mul_le_mul_of_nonneg_left (shell_mass K hε hM μ hb n) hd
      _ = c * binWeight n := by dsimp [d, c]; ring
  rw [← integral_sub hq hr]
  calc
    _ ≤ ∫ E, |f E| ∂μ := by simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := μ) f
    _ ≤ c * ∑' n, binWeight n := hasSum_le hbin hsum (binWeight_summable.hasSum.mul_left c)
    _ = _ := by unfold c roundingConstant; ring

theorem roundedStep_mem_unit (K : Kernel) (ε E : ℝ) :
    roundedStep K ε E ∈ Icc (0:ℝ) 1 :=
  ⟨integral_nonneg K.nonneg,
    (setIntegral_le_integral K.integrable (ae_of_all _ K.nonneg)).trans_eq K.normalized⟩

theorem roundedStep_measurable (K : Kernel) {ε : ℝ} (hε : 0 < ε) :
    Measurable (roundedStep K ε) := by
  apply Antitone.measurable
  intro a b hab
  exact setIntegral_mono_set K.integrable.integrableOn (ae_of_all _ K.nonneg)
    (ae_of_all _ (fun t (ht : t ≤ -b/ε) => ht.trans
      (div_le_div_of_nonneg_right (neg_le_neg hab) hε.le)))

theorem sharpStep_measurable : Measurable sharpStep :=
  Measurable.ite (p := fun E : ℝ => E < 0) measurableSet_Iio measurable_const measurable_const

/-- Bounded measurable weights on the finite localized measure provide
both Bochner integrability hypotheses of the comparison. -/
theorem sharp_rounding_of_bounded (K : Kernel) {ε M W : ℝ}
    (hε : 0 < ε) (hM : 0 ≤ M) (hW : 0 ≤ W) (μ : Measure ℝ) [IsFiniteMeasure μ]
    (w : ℝ → ℝ) (hm : Measurable w) (hb : ∀ᵐ z ∂μ, convolution K ε μ z ≤ M)
    (hw : ∀ᵐ E ∂μ, |w E| ≤ W) :
    |(∫ E, w E * sharpStep E ∂μ) - ∫ E, w E * roundedStep K ε E ∂μ| ≤
      roundingConstant K M W * ε := by
  apply sharp_rounding K hε hM hW μ w hb hw
  · apply (integrable_const W).mono' (hm.mul sharpStep_measurable).aestronglyMeasurable
    filter_upwards [hw] with E hE
    by_cases h : E < 0 <;> simp [sharpStep, h, Real.norm_eq_abs, hE, hW]
  · apply (integrable_const W).mono' (hm.mul (roundedStep_measurable K hε)).aestronglyMeasurable
    filter_upwards [hw] with E hE
    change ‖w E * roundedStep K ε E‖ ≤ W
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (roundedStep_mem_unit K ε E).1]
    exact (mul_le_mul hE (roundedStep_mem_unit K ε E).2 (roundedStep_mem_unit K ε E).1 hW).trans_eq
      (mul_one W)

private theorem primitive_scaled_kernel (K : Kernel) {ε : ℝ} (hε : 0 < ε) (E a : ℝ) :
    (∫ z in Iic a, K.κ ((z-E)/ε)/ε) = roundedStep K ε (E-a) := by
  let g := (Iic (-(E-a)/ε)).indicator K.κ
  have hind : (Iic a).indicator (fun z : ℝ => K.κ ((z-E)/ε)/ε) =
      fun z => g ((z-E)/ε)/ε := by
    funext z
    have hh : (z-E)/ε ∈ Iic (-(E-a)/ε) ↔ z ≤ a := by
      change (z-E)/ε ≤ -(E-a)/ε ↔ _
      rw [div_le_div_iff_of_pos_right hε]
      constructor <;> intro H <;> linarith
    by_cases hz : z ≤ a
    · simp only [g, Set.indicator_of_mem (show z ∈ Iic a from hz), Set.indicator_of_mem (hh.mpr hz)]
    · simp only [g, zero_div, Set.indicator_of_notMem (show z ∉ Iic a from hz), Set.indicator_of_notMem (hh.not.mpr hz)]
  rw [← integral_indicator measurableSet_Iic, hind, integral_div,
    integral_sub_right_eq_self (fun z : ℝ => g (z/ε)) E,
    Measure.integral_comp_div, abs_of_pos hε, smul_eq_mul, mul_div_cancel_left₀ _ hε.ne']
  exact integral_indicator measurableSet_Iic

/-- The nonnegative, unit-mass scaled kernel preserves the L¹ bound of a
weight when taking the joint integral over energies and spectral values. -/
private theorem joint_integrable (K : Kernel) {ε : ℝ} (hε : 0 < ε)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (w : ℝ → ℝ)
    (hm : Measurable w) (hw : Integrable w μ) :
    Integrable (fun p : ℝ × ℝ => w p.2 * (K.κ ((p.1-p.2)/ε)/ε)) (volume.prod μ) := by
  have hc : Continuous (fun p : ℝ × ℝ => K.κ ((p.1-p.2)/ε)/ε) :=
    (K.continuous.comp (by fun_prop : Continuous (fun p : ℝ × ℝ => (p.1-p.2)/ε))).div_const _
  apply (integrable_prod_iff' ((hm.comp measurable_snd).mul hc.measurable).aestronglyMeasurable).2
  constructor
  · exact ae_of_all _ fun E => ((((K.integrable.comp_div hε.ne').comp_sub_right E).div_const ε).const_mul (w E))
  · have H (E : ℝ) : ∫ z : ℝ, ‖w E * (K.κ ((z-E)/ε)/ε)‖ = ‖w E‖ := by
      simp only [norm_mul, Real.norm_eq_abs]
      simp_rw [abs_of_nonneg (div_nonneg (K.nonneg _) hε.le)]
      rw [integral_const_mul, integral_div, integral_sub_right_eq_self (fun z : ℝ => K.κ (z/ε)) E,
        Measure.integral_comp_div, abs_of_pos hε, smul_eq_mul, K.normalized, mul_one, div_self hε.ne', mul_one]
    change Integrable (fun E => ∫ z : ℝ, ‖w E * (K.κ ((z-E)/ε)/ε)‖) μ
    simp only [H]
    exact hw.norm

theorem weightedConvolution_integrable (K : Kernel) {ε : ℝ} (hε : 0 < ε)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (w : ℝ → ℝ)
    (hm : Measurable w) (hw : Integrable w μ) :
    Integrable (weightedConvolution K ε μ w) :=
  (joint_integrable K hε μ w hm hw).integral_prod_left

/-- Fubini and t=(z-E)/ε express the primitive of the smoothed spectral
density as the integral of a rounded step centered at a. -/
theorem convolution_primitive_at (K : Kernel) {ε : ℝ} (hε : 0 < ε)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (w : ℝ → ℝ) (a : ℝ)
    (hi : Integrable (fun p : ℝ × ℝ => w p.2 * (K.κ ((p.1-p.2)/ε)/ε))
      ((volume.restrict (Iic a)).prod μ)) :
    (∫ z in Iic a, weightedConvolution K ε μ w z) = ∫ E, w E * roundedStep K ε (E-a) ∂μ := by
  unfold weightedConvolution
  rw [integral_integral_swap (f := fun z E => w E * (K.κ ((z-E)/ε)/ε)) hi]
  apply integral_congr_ae
  filter_upwards with E
  rw [integral_const_mul, primitive_scaled_kernel K hε E a]

theorem convolution_primitive (K : Kernel) {ε : ℝ} (hε : 0 < ε)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (w : ℝ → ℝ) (hm : Measurable w) (hw : Integrable w μ) :
    (∫ z in Iic (0 : ℝ), weightedConvolution K ε μ w z) = ∫ E, w E * roundedStep K ε E ∂μ := by
  simpa only [sub_zero] using convolution_primitive_at K hε μ w 0
    ((joint_integrable K hε μ w hm hw).mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl))

/-- The omitted lower tail of the primitive has order ε² when the
localized spectral measure is separated by b/2 from the lower endpoint. -/
theorem truncated_primitive (K : Kernel) {ε b W : ℝ} (hε : 0 < ε) (hb : 0 < b) (hW : 0 ≤ W)
    (μ : Measure ℝ) [IsFiniteMeasure μ] (w : ℝ → ℝ) (hm : Measurable w)
    (hw : ∀ᵐ E ∂μ, |w E| ≤ W) (hs : ∀ᵐ E ∂μ, -(b/2) ≤ E) :
    |(∫ E, w E * roundedStep K ε E ∂μ) - ∫ z in Icc (-b) 0, weightedConvolution K ε μ w z| ≤
      W * μ.real univ * moment K * (2/b)^2 * ε^2 := by
  have hw' : Integrable w μ := (integrable_const W).mono' hm.aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs] using hw)
  have hj := joint_integrable K hε μ w hm hw'
  have hc : Integrable (weightedConvolution K ε μ w) := hj.integral_prod_left
  have hset : Icc (-b) 0 = Iic 0 \ Iio (-b) := by
    ext z
    simp only [mem_Icc, Set.mem_sdiff, mem_Iic, mem_Iio, not_lt, and_comm]
  have hsub : Iio (-b) ⊆ Iic (0:ℝ) := fun z hz => le_of_lt (lt_trans hz (neg_lt_zero.mpr hb))
  rw [← convolution_primitive K hε μ w hm hw', hset, setIntegral_sdiff measurableSet_Iio hc.integrableOn hsub,
    sub_sub_cancel, ← integral_Iic_eq_integral_Iio,
    convolution_primitive_at K hε μ w (-b) (hj.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl))]
  have herr : ∀ᵐ E ∂μ, ‖w E * roundedStep K ε (E- -b)‖ ≤ W * (moment K * (2/b)^2 * ε^2) := by
    filter_upwards [hw, hs] with E hwE hsE
    have hEb : b/2 ≤ E- -b := by linarith
    have hEb' : 0 < E- -b := by linarith
    have htail := step_decay K hε (E- -b)
    simp only [sharpStep, ite_eq_right hEb'.not_gt, zero_sub, abs_neg, abs_of_pos hEb'] at htail
    rw [Real.norm_eq_abs, abs_mul]
    apply mul_le_mul hwE (htail.trans ?_) (abs_nonneg _) hW
    have hden : 0 < b/(2*ε) := by positivity
    have hden' : b/(2*ε) ≤ 1 + (E- -b)/ε := by
      calc _ = (b/2)/ε := by ring
           _ ≤ (E- -b)/ε := div_le_div_of_nonneg_right hEb hε.le
           _ ≤ _ := by linarith
    calc
      _ ≤ moment K / (b/(2*ε))^2 := div_le_div_of_nonneg_left (moment_nonneg K) (by positivity)
        (pow_le_pow_left₀ hden.le hden' 2)
      _ = _ := by field_simp
  calc
    _ ≤ (W * (moment K * (2/b)^2 * ε^2)) * μ.real univ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_of_norm_le_const herr
    _ = _ := by ring

end Kin.SpectralRounding
