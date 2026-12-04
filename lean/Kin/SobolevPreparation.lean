module

public import Kin.CoordinateRegularity
public import Kin.TrialRegularity
public import Kin.TrialSobolev
public import Kin.SobolevSup
public import Kin.DualExpansion
public import Kin.Regime

/-! # Sobolev composition for the Fermi potential and its second-order correction -/

@[expose] public section
noncomputable section

open scoped ContDiff

open Filter Set
open scoped Topology
namespace Kin

/-- Standard scalar and vector-valued Sobolev calculus on the unit three-torus.
The substitution estimate applies to an arbitrary smooth germ at a constant field. -/
structure SobolevCalculus : Prop where
  coordinate : ∀ {s R f}, 4 ≤ s → InSobolevBall s R f → ∀ i,
    InSobolevBall (s-1) R (partialD i f)
  laplace : ∀ {s R f}, 4 ≤ s → InSobolevBall s R f →
    InSobolevBall (s-2) R (laplacian f)
  substitute : ∀ {n : ℕ} (s : ℝ), 3/2 < s → ∀ (F : (Fin n → ℝ) → ℝ) (b : Fin n → ℝ),
    ContDiffAt ℝ ∞ F b → ∃ ε > (0:ℝ), ∃ K > (0:ℝ), ∀ {r : ℝ} {J : Torus → Fin n → ℝ},
      0 ≤ r → r ≤ ε → (∀ i, InSobolevBall s r (fun x => J x i - b i)) →
      InSobolevBall s (K*r) (fun x => F (J x) - F b)
  embed : ∀ (s : ℝ), 12 ≤ s → ∃ K > (0:ℝ), ∀ {f R}, InSobolevBall s R f →
    DensityMatching.Regular 8 f ∧ DensityMatching.JetBound 8 f (K*R)

open MeasureTheory in
theorem l2Size_eq_fourier {f : Field} (hf : Continuous f) :
    l2Size f = DensityMatching.sobolevSize 0 f := by
  let : IsProbabilityMeasure cellMeasure := cellMeasure_probability
  let g : C(Torus,ℂ) := ⟨fun x => (f x:ℂ),Complex.continuous_ofReal.comp hf⟩
  let G := g.toLp 2 cellMeasure ℂ
  have ae : (G : Torus → ℂ) =ᵐ[cellMeasure] g := g.coeFn_toLp (p := 2) (𝕜 := ℂ) cellMeasure
  have coeff (k : Mode) : UnitAddTorus.mFourierCoeff G k = fourierCoeff f k := by
    apply integral_congr_ae
    filter_upwards [ae] with x hx
    rw [hx]
    rfl
  unfold l2Size DensityMatching.sobolevSize
  simp only [Real.rpow_zero,one_mul]
  congr 1
  calc
    cellIntegral (fun x => f x ^ 2) = ∫ x, ‖G x‖^2 ∂cellMeasure := by
      apply integral_congr_ae
      filter_upwards [ae] with x hx
      rw [hx]
      simp [g,Real.norm_eq_abs]
    _ = ∑' k : Mode, ‖UnitAddTorus.mFourierCoeff G k‖^2 :=
      (UnitAddTorus.hasSum_sq_mFourierCoeff G).tsum_eq.symm
    _ = _ := tsum_congr fun k => congrArg (fun z : ℂ => ‖z‖^2) (coeff k)

namespace InSobolevBall

theorem enlarge {s R T : ℝ} {f : Field} (H : InSobolevBall s R f) (h : R ≤ T) :
    InSobolevBall s T f := ⟨H.1,H.2.1,H.2.2.trans h⟩

theorem lower {s t R : ℝ} {f : Field} (H : InSobolevBall s R f) (ht : t ≤ s) :
    InSobolevBall t R f := TrialFourier.ball_mono ht H

end InSobolevBall

theorem Regime.order (p : Regime) : 24 < p.s := by
  have H := (div_le_iff₀ p.theta_pos).mp p.regularity
  by_contra! h
  nlinarith [mul_le_mul_of_nonneg_right h p.theta_pos.le, p.theta_lt]

/-- The probability-cell Fourier series bounds all continuous representatives
in the density ball with one constant. -/
theorem Regime.uniform_embedding (p : Regime) :
    ∃ M > (0:ℝ), ∀ σ, InSobolevBall p.s p.R σ → ∀ x, |σ x| ≤ M := by
  obtain ⟨K,hK,embed⟩ := sobolev_sup_bound
  refine ⟨K*p.R,mul_pos hK p.radius_pos,?_⟩
  intro σ H x
  have B := (isCompact_range H.1.abs).bddAbove
  exact (le_csSup B ⟨x,rfl⟩).trans (embed (H.lower (by linarith [p.order])))

namespace SobolevPreparation

private def jet (f : Field) (x : Torus) : Fin 5 → ℝ :=
  ![f x, partialD 0 f x, partialD 1 f x, partialD 2 f x, laplacian f x]

private def center (r : ℝ) : Fin 5 → ℝ := ![r,0,0,0,0]

private def correctionMap (z : Fin 5 → ℝ) : ℝ :=
  (((z 1)^2+(z 2)^2+(z 3)^2)/(z 0)^2-2*(z 4/z 0))/36

/-- At positive density, the correction is a rational function of the density two-jet. -/
theorem correction_eq {ρ : Field} {x : Torus} (hr : 0 < ρ x) :
    DensityMatching.correction ρ x = (normalizedGradSq ρ x - 2*normalizedLaplacian ρ x)/36 := by
  have hu : fermiField ρ x ≠ 0 := (Coeff.fermiPotential_pos hr).ne'
  unfold DensityMatching.correction d₂ fermiLaplacian fermiGradSq compressibility
  rw [Coeff.densitySecond_eq _ _ _ _ hu]
  unfold Coeff.p2
  field_simp [hu,hr.ne']
  ring

private theorem partial_shift (ρ : Field) (b : ℝ) (i : Fin 3) :
    partialD i (fun x => ρ x-b) = partialD i ρ := by
  funext x
  exact deriv_sub_const b

private theorem jet_ball (S : SobolevCalculus) {s r b : ℝ} {ρ : Field} (hs : 4 ≤ s)
    (H : InSobolevBall s r (fun x => ρ x-b)) (i : Fin 5) :
    InSobolevBall (s-2) r (fun x => jet ρ x i - center b i) := by
  have hd (j : Fin 3) : InSobolevBall (s-2) r (partialD j ρ) := by
    rw [← partial_shift ρ b j]
    exact (S.coordinate hs H j).lower (by linarith)
  have hl := S.laplace hs H
  have he : laplacian (fun x => ρ x-b) = laplacian ρ := by
    funext x
    simp only [laplacian,partial_shift]
  rw [he] at hl
  fin_cases i
  · exact H.lower (by linarith)
  · simpa [jet,center] using hd 0
  · simpa [jet,center] using hd 1
  · simpa [jet,center] using hd 2
  · simpa [jet,center] using hl

/-- Both perturbations gain a factor h^θ. The Laplacian in the correction
accounts for exactly two derivatives of Sobolev regularity. -/
theorem composition (S : SobolevCalculus) (p : Regime) :
    ∃ A > (0:ℝ), OnBall p (fun h ρ =>
      InSobolevBall p.s (A*h^p.θ) (fun x => fermiField ρ x-Coeff.fermiPotential p.ρ₀) ∧
      InSobolevBall (p.s-2) (A*h^p.θ) (DensityMatching.correction ρ)) := by
  let F := fun z : Fin 1 → ℝ => Coeff.fermiPotential (z 0)
  let b := fun _ : Fin 1 => p.ρ₀
  have smooth : ContDiffAt ℝ ∞ F b := by
    dsimp [F,Coeff.fermiPotential]
    apply ContDiffAt.rpow_const_of_ne
    · fun_prop
    · dsimp [b]; positivity [p.density_pos]
  have smooth' : ContDiffAt ℝ ∞ correctionMap (center p.ρ₀) := by
    have hz : center p.ρ₀ 0 ≠ 0 := p.density_pos.ne'
    unfold correctionMap
    fun_prop (disch := simp [hz])
  obtain ⟨e,he,K,hK,first⟩ := S.substitute p.s (by linarith [p.order]) F b smooth
  obtain ⟨d,hd,L,hL,second⟩ := S.substitute (p.s-2) (by linarith [p.order]) _ _ smooth'
  obtain ⟨_,_,emb⟩ := p.uniform_embedding
  have hlim : Tendsto (fun h : ℝ => h^p.θ) (𝓝[>]0) (𝓝 0) :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).rpow_const_nhds_zero p.theta_pos
  have hsmall := hlim.mul_const p.R
  rw [zero_mul] at hsmall
  refine ⟨max K L*p.R,mul_pos (hK.trans_le (le_max_left ..)) p.radius_pos,onBall_iff_eventually.mpr ?_⟩
  filter_upwards [hsmall.eventually_lt_const (lt_min he hd), onBall_iff_eventually.mp (p.uniform_floor emb),
    (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>]0)] with h hsize hfloor hh
  intro σ H
  let ρ := profile p.ρ₀ p.θ h σ
  have ht := Real.rpow_nonneg (le_of_lt hh) p.θ
  have hr := mul_nonneg ht p.radius_pos.le
  have hb : InSobolevBall p.s (h^p.θ*p.R) (fun x => ρ x-p.ρ₀) := by
    simpa [ρ,profile,abs_of_nonneg ht] using TrialFourier.ball_smul (h^p.θ) H
  have H₀ := first (J := fun x _ => ρ x) hr (hsize.le.trans (min_le_left ..)) (fun _ => hb)
  have H₂ := second (J := jet ρ) hr (hsize.le.trans (min_le_right ..)) (jet_ball S (by linarith [p.order]) hb)
  have heq : (fun x => correctionMap (jet ρ x)-correctionMap (center p.ρ₀)) = DensityMatching.correction ρ := by
    funext x
    have hp : 0 < ρ x := (half_pos p.density_pos).trans_le (hfloor σ H x)
    rw [correction_eq hp]
    simp [correctionMap,center,jet,normalizedGradSq,normalizedLaplacian,gradSq,Fin.sum_univ_three]
  rw [heq] at H₂
  have grow (q : ℝ) (hq : q ≤ max K L) : q*(h^p.θ*p.R) ≤ max K L*p.R*h^p.θ :=
    (mul_le_mul_of_nonneg_right hq hr).trans_eq (by ring)
  exact ⟨H₀.enlarge (grow _ (le_max_left ..)),H₂.enlarge (grow _ (le_max_right ..))⟩

/-- The order-two loss is harmless for the classical estimates since s exceeds 24. -/
abbrev BoundedField := DensityMatching.PositiveJet 8

structure ClassicalData (p : Regime) (δ h c M : ℝ) (ρ : Field) : Prop where
  target : BoundedField c M ρ
  base : BoundedField c M (fermiField ρ)
  uncut : BoundedField c M (uncutPotential h ρ)
  trial : BoundedField c M (trialPotential h δ ρ)
  correction_regular : DensityMatching.Regular 8 (DensityMatching.correction ρ)
  correction_jets : DensityMatching.JetBound 8 (DensityMatching.correction ρ) M
  base_sobolev : InSobolevBall p.s (M*h^p.θ) (fun x => fermiField ρ x-Coeff.fermiPotential p.ρ₀)
  correction_sobolev : InSobolevBall (p.s-2) (M*h^p.θ) (DensityMatching.correction ρ)
  trial_sobolev : InSobolevBall p.s (M*h^p.θ) (fun x => trialPotential h δ ρ x-Coeff.fermiPotential p.ρ₀)
  uncut_sobolev : InSobolevBall (p.s-2) (M*h^p.θ) (fun x => uncutPotential h ρ x-Coeff.fermiPotential p.ρ₀)

theorem uncut_eq (h : ℝ) (ρ : Field) (x : Torus) :
    uncutPotential h ρ x = fermiField ρ x + h^2*DensityMatching.correction ρ x := by
  unfold uncutPotential DensityMatching.correction
  ring

/-- Uniform classical bounds and a positive floor follow from centered Sobolev
convergence for the density and potentials. All four fields use the same threshold. -/
theorem classical (S : SobolevCalculus) (p : Regime) (δ : ℝ) {A : ℝ} (hA : 0 < A)
    (H : OnBall p (fun h ρ =>
      InSobolevBall p.s (A*h^p.θ) (fun x => fermiField ρ x-Coeff.fermiPotential p.ρ₀) ∧
      InSobolevBall (p.s-2) (A*h^p.θ) (DensityMatching.correction ρ) ∧
      InSobolevBall p.s (A*h^p.θ) (fun x => trialPotential h δ ρ x-Coeff.fermiPotential p.ρ₀))) :
    ∃ c > (0:ℝ), ∃ M > (0:ℝ), OnBall p (fun h ρ => ClassicalData p δ h c M ρ) := by
  let b := Coeff.fermiPotential p.ρ₀
  let c := min p.ρ₀ b / 2
  have hb : 0 < b := Coeff.fermiPotential_pos p.density_pos
  have hc : 0 < c := half_pos (lt_min p.density_pos hb)
  obtain ⟨K,hK,embed⟩ := S.embed (p.s-2) (by linarith [p.order])
  let D := max p.R (2*A)
  have hrD : p.R ≤ D := le_max_left ..
  have h2D : 2*A ≤ D := le_max_right ..
  have haD : A ≤ D := by linarith
  let T := max p.ρ₀ b
  let M := max D (K*(T+D))
  have hDM : D ≤ M := le_max_left ..
  have hKM : K*(T+D) ≤ M := le_max_right ..
  have hM : 0 < M := p.radius_pos.trans_le (hrD.trans hDM)
  have htend : Tendsto (fun h : ℝ => h^p.θ) (𝓝[>]0) (𝓝 0) :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).rpow_const_nhds_zero p.theta_pos
  have hlim := htend.const_mul (K*D)
  rw [mul_zero] at hlim
  refine ⟨c,hc,M,hM,onBall_iff_eventually.mpr ?_⟩
  filter_upwards [onBall_iff_eventually.mp H, hlim.eventually_lt_const hc,
    (Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num))] with h inputs hsmall hunit
  intro σ hσ
  let ρ := profile p.ρ₀ p.θ h σ
  have hh : 0 < h := hunit.1
  have hh₁ : h ≤ 1 := hunit.2
  have ht := Real.rpow_nonneg hh.le p.θ
  have ht₁ := Real.rpow_le_one hh.le hh₁ p.theta_pos.le
  have hdpos : 0 ≤ D := p.radius_pos.le.trans hrD
  have htD : D*h^p.θ ≤ D := mul_le_of_le_one_right hdpos ht₁
  have grow {a : ℝ} (ha : a ≤ D) := mul_le_mul_of_nonneg_right ha ht
  have bound (f : Field) (d : ℝ) (hd : 0 < d) (hdT : d ≤ T) (hcd : 2*c ≤ d)
      (hf : InSobolevBall (p.s-2) (D*h^p.θ) (fun x => f x-d)) : BoundedField c M f := by
    have whole := TrialFourier.ball_add (TrialFourier.ball_const (p.s-2) d) hf
    have hf' : InSobolevBall (p.s-2) (T+D) f := by
      simpa [abs_of_pos hd] using whole.enlarge (show |d|+D*h^p.θ ≤ T+D by rw [abs_of_pos hd]; gcongr)
    obtain ⟨reg,jets⟩ := embed hf'
    refine ⟨reg,jets.mono le_rfl hKM,fun x => ?_⟩
    have hx : |f x-d| ≤ K*(D*h^p.θ) := (embed hf).2 [] (by decide) x
    linarith [abs_le.mp hx,show K*(D*h^p.θ) = K*D*h^p.θ by ring]
  obtain ⟨Hf,Hg,Hu⟩ := inputs σ hσ
  have Hρ : InSobolevBall (p.s-2) (D*h^p.θ) (fun x => ρ x-p.ρ₀) := by
    have Hscale := (TrialFourier.ball_smul (h^p.θ) hσ).lower (show p.s-2 ≤ p.s by linarith)
    simpa [ρ,profile,abs_of_nonneg ht,mul_comm] using Hscale.enlarge
      (show |h^p.θ| *p.R ≤ D*h^p.θ by rw [abs_of_nonneg ht,mul_comm]; exact grow hrD)
  have hsg := TrialFourier.ball_smul (h^2) Hg
  have sum := TrialFourier.ball_add (Hf.lower (show p.s-2 ≤ p.s by linarith)) hsg
  have hw : InSobolevBall (p.s-2) (D*h^p.θ) (fun x => uncutPotential h ρ x-b) := by
    have small : |h^2| *(A*h^p.θ) ≤ A*h^p.θ :=
      mul_le_of_le_one_left (mul_nonneg hA.le ht) (by rw [abs_of_nonneg (sq_nonneg h)]; nlinarith [mul_nonneg hh.le (sub_nonneg.mpr hh₁)])
    have eqw : (fun x => fermiField ρ x-b+h^2*DensityMatching.correction ρ x) =
        (fun x => uncutPotential h ρ x-b) := funext fun x => by rw [uncut_eq]; ring
    rw [← eqw]
    apply sum.enlarge
    linarith [grow h2D, show 2*A*h^p.θ=2*(A*h^p.θ) by ring]
  have hcp : 2*c ≤ p.ρ₀ := by dsimp [c]; linarith [min_le_left p.ρ₀ b]
  have hcb : 2*c ≤ b := by dsimp [c]; linarith [min_le_right p.ρ₀ b]
  have hbnd := bound ρ p.ρ₀ p.density_pos (le_max_left ..) hcp Hρ
  have bnd (f : Field) := bound f b hb (le_max_right ..) hcb
  have aD := grow haD
  have aM := (grow haD).trans (mul_le_mul_of_nonneg_right hDM ht)
  have hcorr := embed (Hg.enlarge (aD.trans htD))
  exact ⟨hbnd,bnd _ ((Hf.enlarge aD).lower (by linarith)),bnd _ hw,
    bnd _ ((Hu.enlarge aD).lower (by linarith)),hcorr.1,
    hcorr.2.mono le_rfl (le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
      (p.density_pos.le.trans (le_max_left ..))) hK.le) hKM),Hf.enlarge aM,Hg.enlarge aM,
    Hu.enlarge aM,hw.enlarge (mul_le_mul_of_nonneg_right hDM ht)⟩

/-- The order-zero and order-two Fourier tails give all four norm estimates
used in the dual expansion. The constant works for every h in (0,1]. -/
theorem cutoff_of_tail {p : Regime} {δ M c : ℝ} (hd : CutoffRange p δ)
    (hM : 0 ≤ M) : ∃ A ≥ (0:ℝ), ∀ {h ρ}, 0 < h → h ≤ 1 → ClassicalData p δ h c M ρ →
      (∀ j : ℕ, j ≤ 3 → DensityMatching.sobolevSize j (discardedTail h ρ (trialPotential h δ ρ)) ≤
        2*M*h^(3-(j:ℝ)*δ)) → CutoffBounds A h ρ (trialPotential h δ ρ) := by
  obtain ⟨K,hK,embed⟩ := sobolev_sup_bound
  let A := (K+1)*(3*M)
  have h3 : 3*M ≤ A := by dsimp [A]; nlinarith [mul_nonneg hK.le hM]
  have hK3 : K*(3*M) ≤ A := by dsimp [A]; nlinarith
  refine ⟨A,(by linarith : 0 ≤ 3*M).trans h3,?_⟩
  intro h ρ hh hh₁ D tail
  let u := trialPotential h δ ρ
  let t := discardedTail h ρ u
  let v := potentialChange ρ u
  let b := Coeff.fermiPotential p.ρ₀
  have H := TrialFourier.ball_add (D.trial_sobolev.lower (show 2 ≤ p.s by linarith [p.order]))
    (TrialFourier.ball_smul (-1) (D.uncut_sobolev.lower (show 2 ≤ p.s-2 by linarith [p.order])))
  have teq : (fun x => (u x-b)+ -1*(uncutPotential h ρ x-b)) = t := funext fun _ => by
    dsimp [t,discardedTail]; ring
  change InSobolevBall 2 _ (fun x => (u x-b)+ -1*(uncutPotential h ρ x-b)) at H
  rw [teq] at H
  have hδ : 2 ≤ 3-2*δ := by linarith [hd.2.1,p.theta_lt]
  have hdecay : h^(3-2*δ) ≤ h^2 := by
    rw [← Real.rpow_two h]
    exact Real.rpow_le_rpow_of_exponent_ge hh hh₁ hδ
  have tail₂ : DensityMatching.sobolevSize 2 t ≤ 2*M*h^2 :=
    (tail 2 (by decide)).trans (mul_le_mul_of_nonneg_left hdecay (by linarith))
  have ht : InSobolevBall 2 (2*M*h^2) t := ⟨H.1,H.2.1,tail₂⟩
  have hg := D.correction_sobolev.lower (show 2 ≤ p.s-2 by linarith [p.order])
  have hg' := hg.enlarge (mul_le_of_le_one_right hM (Real.rpow_le_one hh.le hh₁ p.theta_pos.le))
  have hv := TrialFourier.ball_add (TrialFourier.ball_smul (h^2) hg') ht
  have eqv : (fun x => h^2*DensityMatching.correction ρ x + t x) = v := funext fun x => by
    dsimp [t,v,discardedTail,potentialChange]
    rw [uncut_eq]
    ring
  rw [eqv] at hv
  have V := hv.enlarge (show |h^2| *M+2*M*h^2 ≤ 3*M*h^2 by rw [abs_of_nonneg (sq_nonneg h)]; ring_nf; rfl)
  have hx := mul_le_mul_of_nonneg_right h3 (sq_nonneg h)
  refine ⟨DensityMatching.regular_hasSecondPartials (D.target.regular.of_le (by norm_num)),?_,?_,?_,?_⟩
  · exact (embed V).trans ((by rw [← mul_assoc]; gcongr : K*(3*M*h^2) ≤ A*h^2))
  · simpa only [h2Size,Real.rpow_two] using (V.2.2.trans hx)
  · rw [l2Size_eq_fourier V.1]
    exact (V.lower (show (0:ℝ) ≤ 2 by norm_num)).2.2.trans hx
  · rw [l2Size_eq_fourier ht.1]
    have h₀ : DensityMatching.sobolevSize 0 t ≤ 2*M*h^3 := by
      have ht₀ := tail 0 (by decide)
      norm_num at ht₀
      exact ht₀
    exact h₀.trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hh.le 3))

end SobolevPreparation
end Kin
