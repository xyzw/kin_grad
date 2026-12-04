module

public import Kin.TrialSobolev
public import Kin.Regime

/-! # Fourier cutoff of the corrected trial Fermi potential -/

@[expose] public section
noncomputable section

open MeasureTheory
namespace Kin.TrialFourier
open DensityMatching (correction sobolevSize)

private theorem uncut_split (h c : ℝ) (ρ : Field) : uncutPotential h ρ = fun x =>
    (1*(fermiField ρ x-c) + h^2*correction ρ x)+c := by
  funext x
  unfold uncutPotential correction
  ring

private theorem continuous_uncut {ρ : Field} {c : ℝ} (h : ℝ)
    (hf : Continuous (fun x => fermiField ρ x-c)) (hg : Continuous (correction ρ)) :
    Continuous (uncutPotential h ρ) := by
  rw [uncut_split h c]
  exact ((continuous_const.mul hf).add (continuous_const.mul hg)).add continuous_const

private theorem coeff_uncut {ρ : Field} {c : ℝ} (h : ℝ)
    (hf : Continuous (fun x => fermiField ρ x-c)) (hg : Continuous (correction ρ)) (k : Mode) :
    fourierCoeff (uncutPotential h ρ) k =
      (fourierCoeff (fun x => fermiField ρ x-c) k + (h^2 : ℝ)*fourierCoeff (correction ρ) k) + if k=0 then (c:ℂ) else 0 := by
  rw [uncut_split h c, fourierCoeff_add_real (w := fun x => 1*(fermiField ρ x-c)+h^2*correction ρ x)
      ((continuous_const.mul hf).add (continuous_const.mul hg)),
    coeff_lin _ _ hf hg]
  simp

private theorem coeff_centered {ρ : Field} {c h δ : ℝ} (hh : 0 < h)
    (hf : Continuous (fun x => fermiField ρ x-c)) (hg : Continuous (correction ρ)) (k : Mode) :
    fourierCoeff (fun x => trialPotential h δ ρ x-c) k = if retained h δ k then
      fourierCoeff (fun x => fermiField ρ x-c) k + (h^2 : ℝ)*fourierCoeff (correction ρ) k else 0 := by
  have eq : (fun x => trialPotential h δ ρ x - c) = fun x => fourierCut h δ (uncutPotential h ρ) x + (-c) := by
    funext x; unfold trialPotential; ring
  rw [eq, fourierCoeff_add_real (continuous_cut hh _), coeff_cut hh, coeff_uncut h hf hg]
  by_cases hk : k=0
  · subst k
    simp [zero_retained]
  · simp [hk]

private theorem coeff_tail {ρ : Field} {c h δ : ℝ} (hh : 0 < h)
    (hf : Continuous (fun x => fermiField ρ x-c)) (hg : Continuous (correction ρ)) (k : Mode) :
    fourierCoeff (discardedTail h ρ (trialPotential h δ ρ)) k = if retained h δ k then 0 else
      -(fourierCoeff (fun x => fermiField ρ x-c) k + (h^2 : ℝ)*fourierCoeff (correction ρ) k) := by
  have he : discardedTail h ρ (trialPotential h δ ρ) = fun x =>
      1*fourierCut h δ (uncutPotential h ρ) x + (-1)*uncutPotential h ρ x := by
    funext x
    change fourierCut h δ _ x - _ = _
    ring
  rw [he,coeff_lin _ _ (continuous_cut hh _) (continuous_uncut h hf hg),coeff_cut hh]
  by_cases hk : retained h δ k
  · simp [hk]
  · have hne : k ≠ 0 := fun eq => hk (eq ▸ zero_retained h δ)
    simp [hk,coeff_uncut h hf hg,hne]

private theorem tail_mass_nonneg (h δ j : ℝ) (f : Field) (k : Mode) : 0 ≤ FourierTail.modeMass h δ j f k := by
  unfold FourierTail.modeMass
  split
  · rfl
  · exact mass_nonneg j f k

private theorem tail_summable {h δ j s R : ℝ} {f : Field} (hj : j ≤ s) (hf : InSobolevBall s R f) :
    Summable (FourierTail.modeMass h δ j f) := by
  apply Summable.of_nonneg_of_le (tail_mass_nonneg _ _ _ _) _ (ball_mono hj hf).2.1
  intro k
  unfold FourierTail.modeMass
  split
  · exact mass_nonneg j f k
  · rfl

/-- The two separately estimated Fourier tails add in the Sobolev norm. The
zero mode cancels for every background c. -/
theorem tail_le {h δ j s c R₁ R₂ : ℝ} {ρ : Field} (hh : 0 < h) (hj₀ : j ≤ s) (hj₂ : j ≤ s-2)
    (hf : InSobolevBall s R₁ (fun x => fermiField ρ x-c)) (hg : InSobolevBall (s-2) R₂ (correction ρ)) :
    sobolevSize j (discardedTail h ρ (trialPotential h δ ρ)) ≤
      FourierTail.size h δ j (fun x => fermiField ρ x-c) + h^2*FourierTail.size h δ j (correction ρ) := by
  let f : Field := fun x => fermiField ρ x-c
  let g := correction ρ
  let d := discardedTail h ρ (trialPotential h δ ρ)
  let A := FourierTail.modeMass h δ j f
  let B := FourierTail.modeMass h δ j g
  have H (k : Mode) : Real.sqrt (mass j d k) ≤ Real.sqrt (A k) + Real.sqrt ((h^2)^2*B k) := by
    rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (sq_nonneg _),sqrt_mass,coeff_tail hh hf.1 hg.1]
    unfold A B FourierTail.modeMass
    by_cases hk : retained h δ k
    · simp [retained] at hk
      simp [retained,hk]
    · have hne : ¬ frequencySq k ≤ (2*Real.pi*h^(-δ))^2 := hk
      simp only [ite_eq_right hk,ite_eq_right hne,norm_neg]
      change _ ≤ Real.sqrt (mass j f k) + h^2*Real.sqrt (mass j g k)
      rw [sqrt_mass,sqrt_mass]
      have hn := norm_add_le (fourierCoeff f k) ((h^2 : ℝ)*fourierCoeff g k)
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)] at hn
      exact (mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg _)).trans_eq (by ring)
  obtain ⟨_,hn⟩ := sqrt_triangle (tail_summable hj₀ hf) ((tail_summable hj₂ hg).mul_left ((h^2)^2))
    (tail_mass_nonneg _ _ _ _) (fun k => mul_nonneg (sq_nonneg _) (tail_mass_nonneg _ _ _ _ k)) (mass_nonneg j d) H
  rw [tsum_mul_left,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (sq_nonneg _)] at hn
  exact hn

/-- One norm bound works for the family of normalized perturbations. -/
def radius (A : ℝ) : ℝ := (1+gain)*A+1

theorem radius_pos {A : ℝ} (hA : 0 ≤ A) : 0 < radius A := by
  unfold radius
  positivity [gain_nonneg]

theorem trial_centered_ball (p : Regime) (δ : ℝ) (hd : CutoffRange p δ) {A h : ℝ} {ρ : Field}
    (_hA : 0 ≤ A) (hh : 0 < h) (hh₁ : h ≤ 1)
    (hf : InSobolevBall p.s (A*h^p.θ) (fun x => fermiField ρ x-Coeff.fermiPotential p.ρ₀))
    (hg : InSobolevBall (p.s-2) (A*h^p.θ) (correction ρ)) :
    InSobolevBall p.s (radius A*h^p.θ) (fun x => trialPotential h δ ρ x-Coeff.fermiPotential p.ρ₀) := by
  let c := Coeff.fermiPotential p.ρ₀
  let f : Field := fun x => fermiField ρ x-c
  let g := correction ρ
  have hfc := cut_ball (δ := δ) hh hf
  have hgc := correction_cut_ball (δ := δ) hh hh₁ (by linarith [hd.2.1,p.theta_lt]) hg
  let v : Field := fun x => fourierCut h δ f x + h^2*fourierCut h δ g x
  have hv := ball_add hfc hgc
  have H (k : Mode) : fourierCoeff (fun x => trialPotential h δ ρ x - c) k = fourierCoeff v k := by
    rw [coeff_centered hh hf.1 hg.1]
    have he := coeff_lin (fourierCut h δ f) (fourierCut h δ g) hfc.1 (continuous_cut hh g) 1 (h^2) k
    simp only [one_mul,Complex.ofReal_one] at he
    rw [show fourierCoeff v k = _ from he,coeff_cut hh,coeff_cut hh]
    split <;> simp [f,g,c]
  have he : mass p.s (fun x => trialPotential h δ ρ x-c) = mass p.s v := by funext k; rw [mass,H,mass]
  have hb : (A*h^p.θ + gain*(A*h^p.θ)) ≤ radius A*h^p.θ := by
    unfold radius
    nlinarith [Real.rpow_nonneg hh.le p.θ]
  refine ⟨(continuous_cut hh _).sub continuous_const,?_,?_⟩
  · change Summable (mass p.s (fun x => trialPotential h δ ρ x-c))
    rw [he]
    exact hv.2.1
  · change Real.sqrt (∑' k, mass p.s (fun x => trialPotential h δ ρ x-c) k) ≤ _
    rw [he]
    exact hv.2.2.trans hb

theorem trial_contains (p : Regime) (δ : ℝ) (hd : CutoffRange p δ) {A h : ℝ} {ρ : Field}
    (hA : 0 ≤ A) (hh : 0 < h) (hh₁ : h ≤ 1)
    (hf : InSobolevBall p.s (A*h^p.θ) (fun x => fermiField ρ x-Coeff.fermiPotential p.ρ₀))
    (hg : InSobolevBall (p.s-2) (A*h^p.θ) (correction ρ)) :
    (p.polynomial δ (radius A) hd (radius_pos hA)).contains h (trialPotential h δ ρ) := by
  let c := Coeff.fermiPotential p.ρ₀
  let v : Field := fun x => trialPotential h δ ρ x-c
  let a := (h^p.θ)⁻¹
  have ha : 0 < h^p.θ := Real.rpow_pos_of_pos hh _
  have hb := trial_centered_ball p δ hd hA hh hh₁ hf hg
  have norm := ball_mono p.regularity (ball_smul a hb)
  have hc : |a| * (radius A*h^p.θ) = radius A := by dsimp [a]; rw [abs_of_pos (inv_pos.mpr ha)]; field_simp
  rw [hc] at norm
  refine ⟨fun x => a*v x,?_,?_,norm,?_⟩
  · funext x
    change trialPotential h δ ρ x = c + h^p.θ * ((h^p.θ)⁻¹*(trialPotential h δ ρ x-c))
    field_simp
    ring
  · exact contDiff_const.mul ((smooth_cut hh _).sub contDiff_const)
  · intro k hk
    have hhigh : ¬ retained h δ k := not_le.mpr hk
    rw [coeff_smul a hb.1,coeff_centered hh hf.1 hg.1,ite_eq_right hhigh,mul_zero]

end Kin.TrialFourier
