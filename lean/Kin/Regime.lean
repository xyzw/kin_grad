module

public import Kin.LocalSpectralMeasure

/-! # The uniform Sobolev ball and its polynomial cutoff regime -/

@[expose] public section
noncomputable section

open Filter Set
open scoped Topology
namespace Kin

/-- All four parameters on which the uniform constants may depend. -/
structure Regime where
  ρ₀ : ℝ
  θ : ℝ
  s : ℝ
  R : ℝ
  density_pos : 0 < ρ₀
  theta_pos : 0 < θ
  theta_lt : θ < 1 / 2
  regularity : 12 / θ ≤ s
  radius_pos : 0 < R

/-- The order of the quantifiers makes the range of h independent of σ. -/
def OnBall (p : Regime) (P : ℝ → Field → Prop) : Prop :=
  ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ σ, InSobolevBall p.s p.R σ →
    ∀ h : ℝ, 0 < h → h ≤ h₀ → P h (profile p.ρ₀ p.θ h σ)

theorem OnBall.and {p : Regime} {P Q : ℝ → Field → Prop}
    (hP : OnBall p P) (hQ : OnBall p Q) :
    OnBall p (fun h ρ => P h ρ ∧ Q h ρ) := by
  obtain ⟨a, ha, h₁⟩ := hP
  obtain ⟨b, hb, h₂⟩ := hQ
  exact ⟨min a b, lt_min ha hb, fun σ hs h hh hh' =>
    ⟨h₁ σ hs h hh (hh'.trans (min_le_left ..)), h₂ σ hs h hh (hh'.trans (min_le_right ..))⟩⟩

/-- The range of the Fourier cutoff exponent δ and the Sobolev tail condition. -/
def CutoffRange (p : Regime) (δ : ℝ) : Prop :=
  (3 - p.θ) * p.θ / 12 < δ ∧ δ < p.θ / 4 ∧ 0 < δ ∧ 3 ≤ p.θ + δ * p.s

/-- The uniform class needed for the cutoff potential in Step 1, with
background Fermi energy (6π²ρ₀)^(2/3). -/
def Regime.polynomial (p : Regime) (δ M : ℝ) (hd : CutoffRange p δ) (hM : 0 < M) :
    PolynomialRegime where
  background := Coeff.fermiPotential p.ρ₀
  θ := p.θ
  δ := δ
  M := M
  background_pos := Coeff.fermiPotential_pos p.density_pos
  theta_pos := p.theta_pos
  theta_lt := p.theta_lt
  delta_lower := hd.1
  delta_upper := hd.2.1
  radius_pos := hM

/-- The same threshold works for every member of the ball. -/
theorem onBall_iff_eventually {p : Regime} {P : ℝ → Field → Prop} :
    OnBall p P ↔ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ σ, InSobolevBall p.s p.R σ →
      P h (profile p.ρ₀ p.θ h σ) := by
  constructor
  · rintro ⟨a, ha, H⟩
    exact mem_nhdsGT_iff_exists_Ioc_subset.mpr ⟨a, ha, fun h hh σ hs => H σ hs h hh.1 hh.2⟩
  · intro H
    obtain ⟨a,ha,ha'⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp H
    exact ⟨a,ha,fun σ hs h hh hh' => ha' ⟨hh,hh'⟩ σ hs⟩

theorem Regime.uniform_floor (p : Regime) {M : ℝ}
    (embed : ∀ σ, InSobolevBall p.s p.R σ → ∀ x, |σ x| ≤ M) :
    OnBall p (fun _ ρ => ∀ x, p.ρ₀/2 ≤ ρ x) := by
  apply onBall_iff_eventually.mpr
  have H : Tendsto (fun h : ℝ => h^p.θ) (𝓝[>]0) (𝓝 0) :=
    (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).rpow_const_nhds_zero p.theta_pos
  have hs := H.mul_const M
  rw [zero_mul] at hs
  filter_upwards [hs.eventually_lt_const (show 0 < p.ρ₀/2 by linarith [p.density_pos]),
    (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>]0)] with h hm hh
  intro σ hb x
  have H := mul_le_mul_of_nonneg_left (abs_le.mp (embed σ hb x)).1 (Real.rpow_nonneg (le_of_lt hh) p.θ)
  dsimp [profile]
  linarith

end Kin
