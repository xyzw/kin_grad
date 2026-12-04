module

public import Kin.EvolutionPatch
public import Kin.ConfinementGeometry
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Long-time propagation and Fourier inversion in Theorem 2.6

Write p for the rescaled semiclassical parameter. Removing the even Fourier
window on the fixed short-time interval costs O(p⁻¹T⁻²). At the polynomial
horizon T = p⁻¹² this is O(p²³), and the spectral width is p¹³. -/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace Kin.SpectralPropagation

def timeHorizon (p : ℝ) : ℝ := (p^12)⁻¹
def timeWidth (p : ℝ) : ℝ := p / timeHorizon p

theorem horizon_ge_one {p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) : 1 ≤ timeHorizon p := by
  apply (one_le_inv₀ (pow_pos hp _)).2
  exact pow_le_one₀ hp.le hp1

theorem width_eq (p : ℝ) : timeWidth p = p^13 := by
  simp [timeWidth, timeHorizon, div_eq_mul_inv, pow_succ, mul_comm]

open MomentumConfinement (PatchFamily WaveSpace WaveOperator MomentumBallCover PhaseVector)
open scoped InnerProductSpace

/-- A wave packet from one patch of the energy annulus. `below j` is the
half-space behind the moving front at step j. The fixed-time estimate acts
only on the complementary half-space. The leakage is the common majorant
of the momentum cutoff errors supplied by long-time confinement. -/
structure Packet (F : PatchFamily) (h p A : ℝ) (u : Field) (physicalStep : ℝ) (steps : ℕ)
    {b : ℝ} (cover : MomentumBallCover b) (center : cover.centers) where
  state : ℕ → WaveSpace
  evolve : WaveOperator
  momentum : WaveOperator
  angularCut : Momentum → ℝ
  angular_support : ∀ ξ, angularCut ξ ≠ 0 →
    WithLp.toLp 2 ξ ∈ Metric.ball (center : PhaseVector) (Real.sqrt b / 8)
  below : ℕ → WaveOperator
  evolution : ∀ j < steps, state (j+1) = evolve (state j)
  contract_evolve : ∀ v, ‖evolve v‖ ≤ ‖v‖
  contract_momentum : ∀ v, ‖momentum v‖ ≤ ‖v‖
  contract_below : ∀ j v, ‖below j v‖ ≤ ‖v‖
  initial : ‖below 0 (state 0)‖ ≤ A*p^33
  norm_initial : ‖state 0‖ ≤ 1
  cutoff_realization : ∀ j < steps, ∃ (i : F.Index h) (v : WaveSpace), ‖v‖ ≤ 1 ∧
    (F.patch h i).physicalPotential = u ∧ (F.patch h i).time = (j : ℝ)*physicalStep ∧
    evolve = (F.patch h i).evolve physicalStep ∧
    (F.patch h i).outgoing = ContinuousLinearMap.id ℂ WaveSpace - momentum ∧
    (F.patch h i).incomingMultiplier = angularCut ∧
    (∀ ξ, (F.patch h i).outgoingMultiplier ξ ≠ 1 →
      WithLp.toLp 2 ξ ∈ Metric.ball (center : PhaseVector) (Real.sqrt b / 4)) ∧
    state j = (F.patch h i).evolve (F.patch h i).time ((F.patch h i).incoming v)
  fixed_time : (∀ ξ ∈ Metric.ball (center : PhaseVector) (Real.sqrt b / 4),
      Real.sqrt b / 2 ≤ 2 * ⟪ξ, NormedSpace.normalize (center : PhaseVector)⟫_ℝ) →
    ∀ j < steps, ∀ v : WaveSpace,
    ‖below (j+1) (evolve (momentum (v - below j v)))‖ ≤ A*p^33 * ‖v‖

variable {b : ℝ} {cover : MomentumBallCover b} {center : cover.centers}

theorem Packet.momentum_error {F : PatchFamily} {h p A s : ℝ} {u : Field} {n : ℕ}
    (W : Packet F h p A u s n cover center) (j : ℕ) (hj : j < n) :
    ‖W.state j - W.momentum (W.state j)‖ ≤ F.leakage h := by
  obtain ⟨i, v, hv, _, _, _, hout, _, _, hstate⟩ := W.cutoff_realization j hj
  have heq : W.state j - W.momentum (W.state j) = (F.patch h i).cutoffEvolution v := by
    rw [hstate]
    simp [MomentumConfinement.EvolutionPatch.cutoffEvolution,hout]
  rw [heq]
  calc
    _ ≤ ‖(F.patch h i).cutoffEvolution‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖(F.patch h i).cutoffEvolution‖ * 1 := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
    _ = _ := mul_one _
    _ ≤ _ := MomentumConfinement.patch_le_family _ _ _

theorem Packet.norm_state {F : PatchFamily} {h p A s : ℝ} {u : Field} {n : ℕ}
    (W : Packet F h p A u s n cover center) :
    ∀ j ≤ n, ‖W.state j‖ ≤ 1 := by
  intro j
  induction j with
  | zero => intro _; exact W.norm_initial
  | succ j ih =>
    intro h
    rw [W.evolution j (by omega)]
    exact (W.contract_evolve _).trans (ih (by omega))

theorem Packet.behind_front {F : PatchFamily} {h p A s : ℝ} {u : Field} {n : ℕ}
    (W : Packet F h p A u s n cover center)
    (hp : 0 ≤ p) (hA : 0 ≤ A) :
    ∀ j ≤ n, ‖W.below j (W.state j)‖ ≤ A*p^33 + j*(F.leakage h + A*p^33) := by
  intro j
  induction j with
  | zero => simpa using fun _ : 0 ≤ n => W.initial
  | succ j ih =>
    intro hj
    have hj' : j < n := by omega
    let v := W.state j
    let K := W.below (j+1)
    let w₀ := v - W.momentum v
    let w₁ := W.momentum (v - W.below j v)
    let w₂ := W.momentum (W.below j v)
    have hsplit : v = w₀ + w₁ + w₂ := by dsimp [w₀,w₁,w₂]; rw [map_sub]; abel
    have h₀ : ‖K (W.evolve w₀)‖ ≤ F.leakage h :=
      ((W.contract_below _ _).trans (W.contract_evolve _)).trans (W.momentum_error j hj')
    have h₁ : ‖K (W.evolve w₁)‖ ≤ A*p^33 := calc
      _ ≤ A*p^33 * ‖v‖ := W.fixed_time (fun _ hξ => cover.velocity center hξ) j hj' _
      _ ≤ A*p^33 * 1 := mul_le_mul_of_nonneg_left (W.norm_state j hj'.le) (by positivity)
      _ = _ := mul_one _
    have h₂ : ‖K (W.evolve w₂)‖ ≤ ‖W.below j v‖ :=
      ((W.contract_below _ _).trans (W.contract_evolve _)).trans (W.contract_momentum _)
    rw [W.evolution j hj']
    change ‖K (W.evolve v)‖ ≤ _
    calc
      _ = ‖(K (W.evolve w₀) + K (W.evolve w₁)) + K (W.evolve w₂)‖ := by
        conv_lhs => rw [hsplit]
        simp only [map_add]
      _ ≤ (‖K (W.evolve w₀)‖ + ‖K (W.evolve w₁)‖) + ‖K (W.evolve w₂)‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (F.leakage h + A*p^33) + (A*p^33 + j*(F.leakage h + A*p^33)) :=
        add_le_add (add_le_add h₀ h₁) (h₂.trans (ih hj'.le))
      _ = _ := by push_cast; ring

/-- One packet for each center of the annulus cover. The localization
hypothesis compares the physical signal with the sum of their column pairings. -/
structure FixedStepPartition (F : PatchFamily) (h p A : ℝ) (u : Field)
    (physicalStep : ℝ) (steps : ℕ) (signal : ℂ) {b : ℝ} (cover : MomentumBallCover b) where
  patch_count : (cover.centers.card : ℝ) ≤ A
  packet : (i : cover.centers) → Packet F h p A u physicalStep steps cover i
  partition_unity : ∀ ξ : PhaseVector, ξ ∈ MomentumConfinement.energyAnnulus b →
    ∑ i, (packet i).angularCut (WithLp.ofLp ξ) = 1
  column : cover.centers → (WaveSpace →L[ℂ] ℂ)
  column_bound : ∀ i v, ‖column i v‖ ≤ A*‖v‖
  column_support : ∀ i v, ‖column i (v - (packet i).below steps v)‖ ≤ A*p^33*‖v‖
  localization : (∀ (v : ℝ) (ξ : PhaseVector), b/2 ≤ v → v ≤ 3*b/2 →
    |‖ξ‖^2 - v| < b/4 → ∑ i, (packet i).angularCut (WithLp.ofLp ξ) = 1) →
    ‖signal - ∑ i, column i ((packet i).state steps)‖ ≤ A*p^33

/-- Fixed-time localizations, uniformly for step lengths between τ₀/2 and τ₀.
The physical step from the dilation of space and time is `timeScale*s`. -/
structure FixedTimePartitions (F : PatchFamily) (h p A timeScale : ℝ) (u : Field)
    (inner : ℝ) (signal : ℝ → ℂ) {b : ℝ} (cover : MomentumBallCover b) : Prop where
  uniform_time : 2 ≤ A*inner
  partition : ∀ (n : ℕ) (s : ℝ), 0 < n → inner/2 ≤ |s| → |s| ≤ inner →
    inner ≤ |(n : ℝ)*s| → |(n : ℝ)*s| ≤ timeHorizon p →
    Nonempty (FixedStepPartition F h p A u (timeScale*s) n (signal ((n : ℝ)*s)) cover)

structure TimeSlice (F : PatchFamily) (h p A : ℝ) (signal : ℂ) where
  steps : ℕ
  physicalStep : ℝ
  potential : Field
  step_count : (steps : ℝ) ≤ A*timeHorizon p
  background : ℝ
  cover : MomentumBallCover background
  data : FixedStepPartition F h p A potential physicalStep steps signal cover

/-- Subdivide a signed time t into ceil(|t|/τ₀) equal steps. No long-time
localized packet estimate or iteration count is needed in the fixed-time
microlocal data. -/
theorem FixedTimePartitions.slice {F : PatchFamily} {h p A timeScale inner : ℝ} {u : Field}
    {signal : ℝ → ℂ} (P : FixedTimePartitions F h p A timeScale u inner signal cover)
    (hi : 0 < inner) (ha : 0 ≤ A) (t : ℝ) (ht : inner ≤ |t|) (hT : |t| ≤ timeHorizon p) :
    Nonempty (TimeSlice F h p A (signal t)) := by
  let r := |t|/inner
  let n := ⌈r⌉₊
  have hr : 1 ≤ r := (one_le_div hi).2 ht
  have hnr : r ≤ (n : ℝ) := Nat.le_ceil _
  have hn : 0 < (n : ℝ) := lt_of_lt_of_le zero_lt_one (hr.trans hnr)
  have hn' : 0 < n := by exact_mod_cast hn
  have hns : (n : ℝ) ≤ 2*r := by
    have := Nat.ceil_lt_add_one (zero_le_one.trans hr)
    change (n : ℝ) < r+1 at this
    linarith
  have hlow : (n : ℝ)*inner ≤ 2*|t| := by
    calc
      _ ≤ (2*r)*inner := mul_le_mul_of_nonneg_right hns hi.le
      _ = _ := by dsimp [r]; field_simp
  have hhigh : |t| ≤ (n : ℝ)*inner := (div_le_iff₀ hi).mp hnr
  have habs : |t/(n : ℝ)| = |t|/(n : ℝ) := by rw [abs_div,abs_of_pos hn]
  have hs : (n : ℝ)*(t/(n : ℝ)) = t := by field_simp
  obtain ⟨D⟩ := P.partition n (t/(n : ℝ)) hn'
    (by rw [habs,le_div_iff₀ hn]; linarith)
    (by rw [habs,div_le_iff₀ hn]; linarith)
    (by rwa [hs]) (by rwa [hs])
  have hx : (n : ℝ) ≤ A*|t| := by
    apply (le_of_mul_le_mul_right _ hi)
    have h := mul_le_mul_of_nonneg_right P.uniform_time (abs_nonneg t)
    nlinarith only [hlow,h]
  rw [hs] at D
  exact ⟨⟨n,timeScale*(t/(n : ℝ)),u,hx.trans (mul_le_mul_of_nonneg_left hT ha),b,cover,D⟩⟩

def diagonalConstant (A B : ℝ) : ℝ := A + A^2*(1 + A + A*(B+A))

theorem TimeSlice.diagonal_bound {F : PatchFamily} {h p A B : ℝ} {signal : ℂ} (S : TimeSlice F h p A signal)
    (hp : 0 < p) (hp1 : p ≤ 1) (hA : 1 ≤ A) (hB : 0 ≤ B) (hLeak : F.leakage h ≤ B*p^33) :
    ‖signal‖ ≤ diagonalConstant A B * timeHorizon p * p^33 := by
  have ha := zero_le_one.trans hA
  have ht := horizon_ge_one hp hp1
  have hpa : 0 ≤ p^33 := by positivity
  have hT : 0 ≤ timeHorizon p := zero_le_one.trans ht
  let f := fun i : S.cover.centers => S.data.column i ((S.data.packet i).state S.steps)
  let C := (A+A*(B+A))*timeHorizon p*p^33
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hbase : A*p^33 ≤ A*timeHorizon p*p^33 := by
    gcongr; exact le_mul_of_one_le_right ha ht
  have hfront (i : S.cover.centers) :
      ‖S.data.column i ((S.data.packet i).below S.steps ((S.data.packet i).state S.steps))‖ ≤ A*C := by
    apply (S.data.column_bound _ _).trans
    apply mul_le_mul_of_nonneg_left _ ha
    apply ((S.data.packet i).behind_front hp.le ha S.steps le_rfl).trans
    calc
      _ ≤ A*timeHorizon p*p^33 + (A*timeHorizon p)*(B*p^33 + A*p^33) := by
        apply add_le_add hbase
        exact (mul_le_mul_of_nonneg_left (add_le_add hLeak (le_rfl : A*p^33 ≤ A*p^33)) (Nat.cast_nonneg _)).trans
          (mul_le_mul_of_nonneg_right S.step_count (by positivity))
      _ = _ := by dsimp [C]; ring
  have hnorm (i : S.cover.centers) : ‖f i‖ ≤ A*(timeHorizon p*p^33 + C) := by
    let W := S.data.packet i
    let v := W.state S.steps
    let P := W.below S.steps
    have hc : ‖S.data.column i (v-P v)‖ ≤ A*p^33 := calc
      _ ≤ A*p^33*‖v‖ := S.data.column_support i _
      _ ≤ A*p^33*1 := mul_le_mul_of_nonneg_left (W.norm_state S.steps le_rfl) (by positivity)
      _ = _ := mul_one _
    calc
      ‖f i‖ = ‖S.data.column i (v-P v) + S.data.column i (P v)‖ := by rw [← map_add, sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
      _ ≤ A*timeHorizon p*p^33 + A*C := add_le_add (hc.trans hbase) (hfront i)
      _ = _ := by ring
  have hsum : ‖∑ i, f i‖ ≤ (S.cover.centers.card : ℝ)*(A*(timeHorizon p*p^33 + C)) := calc
    _ ≤ ∑ i, ‖f i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : S.cover.centers, A*(timeHorizon p*p^33 + C) := Finset.sum_le_sum fun i _ => hnorm i
    _ = _ := by simp
  have hs : ‖signal‖ ≤ ‖signal - ∑ i, f i‖ + ‖∑ i, f i‖ := by
    simpa using norm_add_le (signal-∑ i, f i) (∑ i, f i)
  have localize := S.data.localization fun _ ξ hv₁ hv₂ hE =>
    S.data.partition_unity ξ
      (MomentumConfinement.mem_energyAnnulus_of_window S.cover.background_pos hv₁ hv₂ hE)
  calc
    _ ≤ A*p^33 + S.cover.centers.card*(A*(timeHorizon p*p^33 + C)) :=
      hs.trans (add_le_add localize hsum)
    _ ≤ A*timeHorizon p*p^33 + A*(A*(timeHorizon p*p^33 + C)) := add_le_add hbase
      (mul_le_mul_of_nonneg_right S.data.patch_count (by positivity))
    _ = _ := by dsimp [C, diagonalConstant]; ring

/-- Real part of the normalized inverse semiclassical Fourier integral
restricted to |t|≤R. -/
def fourierPiece (p z R : ℝ) (F : ℝ → ℂ) : ℝ :=
  (∫ t in Icc (-R) R, (Complex.exp ((z*t/p : ℝ) * Complex.I) * F t).re) / (2*Real.pi*p)

private theorem fourierPiece_bound {p z R C : ℝ} (hp : 0 < p) (hR : 0 ≤ R)
    {F : ℝ → ℂ} (hC : 0 ≤ C) (hF : ∀ t, |t| ≤ R → ‖F t‖ ≤ C) :
    |fourierPiece p z R F| ≤ C*(2*R)/p := by
  let f := fun t : ℝ => (Complex.exp ((z*t/p : ℝ) * Complex.I) * F t).re
  have hb : ∀ t ∈ Icc (-R) R, ‖f t‖ ≤ C := by
    intro t ht
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    exact hF t (abs_le.mpr ht)
  have he := norm_setIntegral_le_of_norm_le_const
    (μ := (volume : Measure ℝ)) isCompact_Icc.measure_lt_top hb
  rw [Real.volume_real_Icc_of_le (by linarith), sub_neg_eq_add, ← two_mul] at he
  unfold fourierPiece
  rw [abs_div, abs_of_pos (by positivity : 0 < 2*Real.pi*p)]
  exact (div_le_div_of_nonneg_right he (by positivity)).trans
    (div_le_div_of_nonneg_left (by positivity) hp
      (by nlinarith [mul_le_mul_of_nonneg_right (Real.pi_gt_three).le hp.le]))

private theorem fourierPiece_add (p z R : ℝ) {f g : ℝ → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    fourierPiece p z R (f + g) = fourierPiece p z R f + fourierPiece p z R g := by
  let K := fun t : ℝ => Complex.exp ((z*t/p : ℝ) * Complex.I)
  have hk : Continuous K := by dsimp [K]; fun_prop
  have h₁ := (Complex.continuous_re.comp (hk.mul hf)).integrableOn_Icc (μ := (volume : Measure ℝ)) (a := -R) (b := R)
  have h₂ := (Complex.continuous_re.comp (hk.mul hg)).integrableOn_Icc (μ := (volume : Measure ℝ)) (a := -R) (b := R)
  unfold fourierPiece
  simp only [Pi.add_apply, mul_add, Complex.add_re]
  rw [← add_div]
  congr 1
  exact integral_add h₁ h₂

private theorem fourierPiece_restrict {p z R r : ℝ} (hr : r ≤ R)
    {f : ℝ → ℂ} (hf : ∀ t, r < |t| → f t = 0) :
    fourierPiece p z R f = fourierPiece p z r f := by
  unfold fourierPiece
  congr 1
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
    (Icc_subset_Icc (neg_le_neg hr) hr)
  rintro t ⟨_,h⟩
  have hn := lt_of_not_ge (fun (hc : |t| ≤ r) => h (abs_le.mp hc))
  simp [hf _ hn]

/-- The short-time parametrix on the regular shell, before applying a
Fourier multiplier. All radii are measured in the rescaled time variable. -/
structure ShortParametrix (p A : ℝ) (signal : ℝ → ℂ) (coeff : ℝ → ℝ)
    (energies : Set ℝ) where
  inner : ℝ
  outer : ℝ
  inner_pos : 0 < inner
  inner_le : inner ≤ outer
  outer_le : outer ≤ 1
  cutoff : ℝ → ℝ
  continuous_cutoff : Continuous cutoff
  continuous_signal : Continuous signal
  cutoff_range : ∀ t, cutoff t ∈ Icc (0:ℝ) 1
  cutoff_one : ∀ t, |t| < inner → cutoff t = 1
  cutoff_zero : ∀ t, outer < |t| → cutoff t = 0
  short_calculus : ∀ z ∈ energies,
    |fourierPiece p z outer (fun t => (cutoff t : ℂ)*signal t) - coeff z| ≤ A*p^8

/-- The generic Fourier estimate combines a short-time parametrix with a
windowed inversion identity. For the physical spectral measure the identity
is a theorem about the fixed rounding kernel in `Kin.FourierWindow`. -/
structure ShortTimeData (p A : ℝ) (signal : ℝ → ℂ) (conv coeff : ℝ → ℝ)
    (energies : Set ℝ) extends ShortParametrix p A signal coeff energies where
  window : ℝ → ℂ
  continuous_window : Continuous window
  window_norm : ∀ t, ‖window t‖ ≤ 1
  window_second_moment : ∀ t, ‖window t - 1‖ ≤ A*t^2
  signal_bound : ∀ t, ‖signal t‖ ≤ A
  fourier_inversion : ∀ z ∈ energies, conv z =
    fourierPiece p z (timeHorizon p) (fun t => window (t/timeHorizon p) * signal t)

/-- The window replacement in Step 3(iii), uniformly in energy, on any
positive time horizon. The time cutoff has support in the unit interval. -/
theorem ShortTimeData.short_window_error {p A T : ℝ} {signal : ℝ → ℂ}
    {conv coeff : ℝ → ℝ} {energies : Set ℝ} (D : ShortTimeData p A signal conv coeff energies)
    (hp : 0 < p) (hA : 0 ≤ A) (hT : 0 < T) (z : ℝ) :
    |fourierPiece p z D.outer
      (fun t => (D.cutoff t : ℂ) * (D.window (t/T) - 1) * signal t)| ≤ 2*A^2/(p*T^2) := by
  calc
    _ ≤ (A/T^2*A)*(2*D.outer)/p := by
      apply fourierPiece_bound hp (D.inner_pos.le.trans D.inner_le) (by positivity)
      intro t ht
      have hsq : t^2 ≤ 1 := by
        simpa using pow_le_one₀ (abs_nonneg t) (ht.trans D.outer_le) (n := 2)
      have hwin : ‖D.window (t/T) - 1‖ ≤ A/T^2 := calc
        _ ≤ A*(t/T)^2 := D.window_second_moment _
        _ ≤ A/T^2 := by
          rw [div_pow, ← mul_div_assoc]
          exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hsq hA).trans_eq (mul_one A))
            (sq_nonneg T)
      have hcut : ‖(D.cutoff t : ℂ)‖ ≤ 1 := by
        simpa [abs_of_nonneg (D.cutoff_range t).1] using (D.cutoff_range t).2
      rw [norm_mul, norm_mul]
      simpa only [one_mul] using mul_le_mul
        (mul_le_mul hcut hwin (norm_nonneg _) zero_le_one)
        (D.signal_bound t) (norm_nonneg _) (by positivity)
    _ ≤ (A/T^2*A)*2/p := by gcongr; linarith [D.outer_le]
    _ = _ := by ring

def roundingConstant (A B : ℝ) : ℝ := A + 2*A^2 + 2*diagonalConstant A B

theorem rounded_pointwise {F : PatchFamily} {h p A B : ℝ} {signal : ℝ → ℂ} {conv coeff : ℝ → ℝ}
    {energies : Set ℝ} (D : ShortTimeData p A signal conv coeff energies) (hp : 0 < p)
    (hp1 : p ≤ 1) (hA : 1 ≤ A)
    (slices : ∀ t, D.inner ≤ |t| → |t| ≤ timeHorizon p → Nonempty (TimeSlice F h p A (signal t)))
    (hLeak : F.leakage h ≤ B*p^33) (hB : 0 ≤ B) {z : ℝ} (hz : z ∈ energies) :
    |conv z - coeff z| ≤ roundingConstant A B * p^8 := by
  let T := timeHorizon p
  let χ := fun t : ℝ => (D.cutoff t : ℂ)
  let w := fun t => D.window (t/T)
  let s := fun t => χ t * signal t
  let e := fun t => χ t * (w t - 1) * signal t
  let l := fun t => (1 - χ t) * w t * signal t
  have ha := zero_le_one.trans hA
  have ht : 1 ≤ T := horizon_ge_one hp hp1
  have ht' : 0 < T := zero_lt_one.trans_le ht
  have hrT := D.outer_le.trans ht
  have hχ : Continuous χ := Complex.continuous_ofReal.comp D.continuous_cutoff
  have hw : Continuous w := D.continuous_window.comp (continuous_id.div_const T)
  have hs : Continuous s := hχ.mul D.continuous_signal
  have he : Continuous e := (hχ.mul (hw.sub continuous_const)).mul D.continuous_signal
  have hl : Continuous l := ((continuous_const.sub hχ).mul hw).mul D.continuous_signal
  have hfun : (fun t => D.window (t/timeHorizon p) * signal t) = s+e+l := by
    funext t
    change w t * signal t = χ t * signal t + χ t*(w t-1)*signal t + (1-χ t)*w t*signal t
    ring
  have hzero (t : ℝ) (ht : D.outer < |t|) : χ t = 0 := by simp [χ,D.cutoff_zero t ht]
  have hFs := fourierPiece_restrict (p := p) (z := z) hrT (f := s)
    (fun t ht => by simp [s,hzero t ht])
  have hFe := fourierPiece_restrict (p := p) (z := z) hrT (f := e)
    (fun t ht => by simp [e,hzero t ht])
  have hid : conv z = fourierPiece p z D.outer s + fourierPiece p z D.outer e +
      fourierPiece p z T l := by
    rw [D.fourier_inversion z hz, hfun, fourierPiece_add _ _ _ (hs.add he) hl,
      fourierPiece_add _ _ _ hs he, hFs, hFe]
  have hχ₂ (t : ℝ) : ‖1-χ t‖ ≤ 1 := by
    change ‖1 - (D.cutoff t : ℂ)‖ ≤ 1
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith [(D.cutoff_range t).2], by linarith [(D.cutoff_range t).1]⟩
  have dc : 0 ≤ diagonalConstant A B := by dsimp [diagonalConstant]; positivity
  have hlP : |fourierPiece p z T l| ≤ (diagonalConstant A B*T*p^33)*(2*T)/p := by
    apply fourierPiece_bound hp ht'.le (by positivity)
    intro t ht
    by_cases hlt : |t| < D.inner
    · have hzeroχ : χ t = 1 := by simp [χ,D.cutoff_one t hlt]
      simpa [l,hzeroχ] using (show 0 ≤ diagonalConstant A B*T*p^33 by positivity)
    · obtain ⟨S⟩ := slices t (le_of_not_gt hlt) ht
      dsimp only [l]
      calc
        _ = ‖1-χ t‖*‖w t‖*‖signal t‖ := by rw [norm_mul,norm_mul]
        _ ≤ 1*1*(diagonalConstant A B*T*p^33) := by
          gcongr
          · exact hχ₂ _
          · exact D.window_norm _
          · exact S.diagonal_bound hp hp1 hA hB hLeak
        _ = _ := by ring
  have es : |fourierPiece p z D.outer e| ≤ 2*A^2*p^8 := calc
    _ ≤ 2*A^2/(p*T^2) := D.short_window_error hp ha ht' z
    _ = 2*A^2*p^23 := by dsimp [T,timeHorizon]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp.le hp1 (by norm_num : 8 ≤ 23)) (by positivity)
  have ls : |fourierPiece p z T l| ≤ 2*diagonalConstant A B*p^8 := calc
    _ ≤ _ := hlP
    _ = _ := by dsimp [T,timeHorizon]; field_simp
  have re := D.short_calculus z hz
  change |fourierPiece p z D.outer s - coeff z| ≤ _ at re
  rw [hid]
  calc
    _ = |(fourierPiece p z D.outer s - coeff z) + fourierPiece p z D.outer e +
         fourierPiece p z T l| := by congr 1; ring
    _ ≤ (|fourierPiece p z D.outer s - coeff z| + |fourierPiece p z D.outer e|) +
         |fourierPiece p z T l| :=
      (abs_add_le ..).trans (add_le_add (abs_add_le ..) le_rfl)
    _ ≤ (A*p^8 + 2*A^2*p^8) + 2*diagonalConstant A B*p^8 :=
      add_le_add (add_le_add re es) ls
    _ = _ := by unfold roundingConstant; ring

theorem rounded_pointwise_of_fixed {F : PatchFamily} {h p A B timeScale : ℝ} {u : Field}
    {signal : ℝ → ℂ} {conv coeff : ℝ → ℝ} {energies : Set ℝ}
    (D : ShortTimeData p A signal conv coeff energies) (hp : 0 < p) (hp1 : p ≤ 1) (hA : 1 ≤ A)
    (P : FixedTimePartitions F h p A timeScale u D.inner signal cover)
    (hLeak : F.leakage h ≤ B*p^33) (hB : 0 ≤ B) {z : ℝ} (hz : z ∈ energies) :
    |conv z - coeff z| ≤ roundingConstant A B * p^8 :=
  rounded_pointwise D hp hp1 hA (P.slice D.inner_pos (zero_le_one.trans hA)) hLeak hB hz

end Kin.SpectralPropagation
