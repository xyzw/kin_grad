module

public import Kin.SobolevPreparation
public import Kin.TrialFourier

/-! # Uniform estimates for the Fourier-truncated trial potential -/

@[expose] public section
noncomputable section

open Set Filter
open scoped Topology
namespace Kin

/-- Apply an estimate valid for 0 < h ≤ 1 after shrinking the uniform threshold. -/
theorem OnBall.of_small {p : Regime} {P Q : ℝ → Field → Prop} (H : OnBall p P)
    (F : ∀ {h ρ}, 0 < h → h ≤ 1 → P h ρ → Q h ρ) : OnBall p Q := by
  apply onBall_iff_eventually.mpr
  filter_upwards [onBall_iff_eventually.mp H, Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)]
    with h hp hh
  exact fun σ hs => F hh.1 hh.2 (hp σ hs)

namespace SobolevPreparation

theorem polynomial_class (S : SobolevCalculus) (p : Regime) (δ : ℝ) (hd : CutoffRange p δ) :
    ∃ M : ℝ, ∃ hM : 0 < M, OnBall p
      (fun h ρ => (p.polynomial δ M hd hM).contains h (trialPotential h δ ρ)) := by
  obtain ⟨A,hA,H⟩ := composition S p
  exact ⟨_,TrialFourier.radius_pos hA.le,H.of_small fun hh hh₁ D =>
    TrialFourier.trial_contains p δ hd hA.le hh hh₁ D.1 D.2⟩

theorem uniform_fields (S : SobolevCalculus) (p : Regime) (δ : ℝ) (hd : CutoffRange p δ) :
    ∃ c > (0:ℝ), ∃ M > (0:ℝ), OnBall p (fun h ρ => ClassicalData p δ h c M ρ) := by
  obtain ⟨A,hA,H⟩ := composition S p
  let L := max A (TrialFourier.radius A)
  apply classical S p δ (A := L) (hA.trans_le (le_max_left ..))
  apply H.of_small
  intro h ρ hh hh₁ D
  have ht := Real.rpow_nonneg hh.le p.θ
  have H₁ := mul_le_mul_of_nonneg_right (show A ≤ L from le_max_left ..) ht
  have H₂ := mul_le_mul_of_nonneg_right (show TrialFourier.radius A ≤ L from le_max_right ..) ht
  exact ⟨D.1.enlarge H₁,D.2.enlarge H₁,
    (TrialFourier.trial_centered_ball p δ hd hA.le hh hh₁ D.1 D.2).enlarge H₂⟩

/-- The actual discarded Fourier series has Hʲ norm O(h^(3-jδ))
for every real order up to three. -/
theorem ClassicalData.tail {p : Regime} {δ h c M : ℝ} {ρ : Field}
    (D : ClassicalData p δ h c M ρ) (hd : CutoffRange p δ) (hM : 0 ≤ M) (hh : 0 < h) (hh₁ : h ≤ 1)
    (j : ℝ) (hj : j ≤ 3) : DensityMatching.sobolevSize j (discardedTail h ρ (trialPotential h δ ρ)) ≤
      2*M*h^(3-j*δ) := by
  have hjs : j ≤ p.s-2 := by linarith [p.order]
  exact DensityMatching.tail_of_mode_estimate D.base_sobolev D.correction_sobolev hM hh hh₁
    (by linarith [hd.2.1,p.theta_lt]) hd.2.2.2 hjs
    (TrialFourier.tail_le hh (by linarith) hjs D.base_sobolev D.correction_sobolev)

/-- One constant and one threshold serve every field in the ball and every order j ≤ 3. -/
theorem fourier_tail (S : SobolevCalculus) (p : Regime) (δ : ℝ) (hd : CutoffRange p δ) :
    ∃ C ≥ (0:ℝ), OnBall p (fun h ρ => ∀ j : ℝ, j ≤ 3 →
      DensityMatching.sobolevSize j (discardedTail h ρ (trialPotential h δ ρ)) ≤ C*h^(3-j*δ)) := by
  obtain ⟨_,_,M,hM,H⟩ := uniform_fields S p δ hd
  exact ⟨2*M,by positivity,H.of_small fun hh hh₁ D => D.tail hd hM.le hh hh₁⟩

theorem cutoff (S : SobolevCalculus) (p : Regime) (δ : ℝ) (hd : CutoffRange p δ) :
    ∃ A ≥ (0:ℝ), OnBall p (fun h ρ => CutoffBounds A h ρ (trialPotential h δ ρ)) := by
  obtain ⟨c,_,M,hM,H⟩ := uniform_fields S p δ hd
  obtain ⟨A,hA,bound⟩ := cutoff_of_tail (c := c) hd hM.le
  exact ⟨A,hA,H.of_small fun hh hh₁ D => bound hh hh₁ D (fun j hj => D.tail hd hM.le hh hh₁ j (by exact_mod_cast hj))⟩

end SobolevPreparation
end Kin
