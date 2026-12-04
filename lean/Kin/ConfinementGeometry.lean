module

public import Kin.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Geometry of the momentum annulus and the resonant corridor

A Minkowski rectangle supplies an integer direction and bounds its initial
transverse component. Kinetic-energy control propagates this bound to the
entire affine-plane shell. Integrality then excludes a transverse resonant
Fourier shift. Constants and the small-h threshold are uniform in the edge. -/

@[expose] public section
noncomputable section

open Filter
open scoped Topology InnerProductSpace

namespace Kin.MomentumConfinement

abbrev PhaseVector := EuclideanSpace ℝ (Fin 3)

/-- The annulus in Step 2 of Theorem 2.6. Its squared radii are
`background / 4` and `2 * background`. -/
def energyAnnulus (background : ℝ) : Set PhaseVector :=
  {ξ | Real.sqrt background / 2 ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ Real.sqrt (2 * background)}

/-- On the regular energy window, the classical kinetic momentum belongs
to the common annulus whenever the potential lies between b/2 and 3b/2. -/
theorem mem_energyAnnulus_of_window {b v : ℝ} (hb : 0 < b)
    (hv₁ : b / 2 ≤ v) (hv₂ : v ≤ 3*b / 2) {ξ : PhaseVector}
    (hE : |‖ξ‖^2 - v| < b / 4) : ξ ∈ energyAnnulus b := by
  obtain ⟨hl, hu⟩ := abs_lt.mp hE
  constructor
  · apply le_of_sq_le_sq _ (norm_nonneg ξ)
    nlinarith [Real.sq_sqrt hb.le]
  · apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by linarith : 0 ≤ 2*b)]
    linarith

/-- The smaller balls cover the energy annulus and have their centers in it. -/
structure MomentumBallCover (background : ℝ) where
  background_pos : 0 < background
  centers : Finset PhaseVector
  center_mem : ∀ c ∈ centers, c ∈ energyAnnulus background
  covers : ∀ ξ ∈ energyAnnulus background, ∃ c ∈ centers,
    ξ ∈ Metric.ball c (Real.sqrt background / 8)

/-- Compactness supplies one fixed cover for the entire potential class. -/
def momentumBallCover {b : ℝ} (hb : 0 < b) : MomentumBallCover b := by
  classical
  have compact : IsCompact (energyAnnulus b) := by
    apply (isCompact_closedBall (0 : PhaseVector) (Real.sqrt (2*b))).of_isClosed_subset
    · exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    · exact fun ξ hξ => by simpa [Metric.mem_closedBall] using hξ.2
  have exists_cover : Nonempty (MomentumBallCover b) := by
    obtain ⟨t, hsub, hfin, hcov⟩ :=
      compact.finite_cover_balls (show 0 < Real.sqrt b / 8 by positivity)
    refine ⟨⟨hb, hfin.toFinset, fun c hc => hsub (hfin.mem_toFinset.mp hc), ?_⟩⟩
    intro ξ hξ
    simpa only [Set.mem_iUnion, exists_prop, hfin.mem_toFinset] using hcov hξ
  exact exists_cover.some

theorem MomentumBallCover.nonempty {b : ℝ} (C : MomentumBallCover b) :
    C.centers.Nonempty := by
  let ξ : PhaseVector := EuclideanSpace.single (0 : Fin 3) (Real.sqrt b)
  have hnorm : ‖ξ‖ = Real.sqrt b := by
    simp [ξ, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs]
  have hξ : ξ ∈ energyAnnulus b := by
    change _ ≤ ‖ξ‖ ∧ ‖ξ‖ ≤ _
    rw [hnorm]
    exact ⟨by linarith [Real.sqrt_nonneg b], Real.sqrt_le_sqrt (by linarith [C.background_pos])⟩
  obtain ⟨c, hc, _⟩ := C.covers ξ hξ
  exact ⟨c, hc⟩

/-- The velocity on the ball of twice the covering radius has component
at least `2 * (√b / 4)` along the normalized center. -/
theorem MomentumBallCover.velocity {b : ℝ} (C : MomentumBallCover b)
    (c : C.centers) {ξ : PhaseVector} (hξ : ξ ∈ Metric.ball (c : PhaseVector) (Real.sqrt b / 4)) :
    Real.sqrt b / 2 ≤ 2 * ⟪ξ, NormedSpace.normalize (c : PhaseVector)⟫_ℝ := by
  have hlo := (C.center_mem _ c.property).1
  have hpos : 0 < ‖(c : PhaseVector)‖ := lt_of_lt_of_le (by have := C.background_pos; positivity) hlo
  have hunit := NormedSpace.norm_normalize (norm_pos_iff.mp hpos)
  have hcenter : ⟪(c : PhaseVector), NormedSpace.normalize (c : PhaseVector)⟫_ℝ =
      ‖(c : PhaseVector)‖ := by
    rw [NormedSpace.normalize, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
  have hproj := real_inner_le_norm ((c : PhaseVector) - ξ) (NormedSpace.normalize (c : PhaseVector))
  rw [inner_sub_left, hcenter, hunit, mul_one, norm_sub_rev] at hproj
  rw [Metric.mem_ball, dist_eq_norm] at hξ
  linarith

def modeVector (k : Mode) : PhaseVector := WithLp.toLp 2 (fun i => (k i : ℝ))

def latticeIndex (k v : Mode) : ℤ := ∑ i, k i * v i

theorem inner_modeVector (v k : Mode) : ⟪modeVector v, modeVector k⟫_ℝ = (latticeIndex k v : ℝ) := by
  simp [PiLp.inner_apply, modeVector, latticeIndex, mul_comm]

def tangentPart (n p : PhaseVector) : PhaseVector := p - ⟪p,n⟫_ℝ • n

private theorem tangent_sq {n : PhaseVector} (hn : ‖n‖ = 1) (p : PhaseVector) :
    ‖tangentPart n p‖^2 = ‖p‖^2 - ⟪p,n⟫_ℝ^2 := by
  unfold tangentPart
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,hn, mul_one,Real.norm_eq_abs,sq_abs]
  ring

/-- Data before deciding whether an individual matrix entry keeps its plane.
The bound on the initial tangent comes from choosing the rectangle's aspect
ratio after the cutoff bandwidth D and longitudinal speed c are fixed. -/
structure GeometricEdge (θ δ α h c C D : ℝ) where
  p₀ : PhaseVector
  p : PhaseVector
  normal : Mode
  normal_ne_zero : normal ≠ 0
  k : Mode
  n : PhaseVector
  unit : ‖n‖ = 1
  normal_direction : modeVector normal = ‖modeVector normal‖ • n
  normal_bound : ‖modeVector normal‖ ≤ C*h^(-δ)
  initial_speed : c ≤ ⟪p₀,n⟫_ℝ
  initial_tangent : ‖tangentPart n p₀‖ * ‖modeVector normal‖ ≤
    C*h^(1-δ)*‖modeVector normal‖ + (c/(2*D))*h^δ
  same_plane : ⟪p-p₀,n⟫_ℝ = 0
  shell : ‖p‖^2 - ‖p₀‖^2 ≤ (C*h^(α/2))^2
  bandwidth : ‖modeVector k‖ ≤ D*h^(-δ)
  resonant : |⟪p + (Real.pi*h) • modeVector k, modeVector k⟫_ℝ| ≤ 2*h^(θ/4)

private theorem tangent_control {θ δ α h c C D : ℝ} (hh : 0 < h) (hC : 0 < C)
    (e : GeometricEdge θ δ α h c C D) :
    ‖tangentPart e.n e.p‖ ≤ ‖tangentPart e.n e.p₀‖ + C*h^(α/2) := by
  have H := e.same_plane
  rw [inner_sub_left, sub_eq_zero] at H
  apply le_of_sq_le_sq _ (add_nonneg (norm_nonneg _) (by positivity))
  rw [tangent_sq e.unit]
  have H₀ := tangent_sq e.unit e.p₀
  nlinarith only [H₀, e.shell, congrArg (·^2) H,
    mul_nonneg (norm_nonneg (tangentPart e.n e.p₀)) (show 0 ≤ C*h^(α/2) by positivity)]

private theorem positive_power_at_zero {s : ℝ} (hs : 0 < s) :
    Tendsto (fun h : ℝ => h^s) (𝓝[>]0) (𝓝 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.rpow_const_nhds_zero hs

/-- Every resonant edge in the corridor preserves the integer plane label. -/
theorem corridor_invariance {θ δ α c C D : ℝ} (hθ : θ < 1/2) (hd : δ < θ/4)
    (ha : 4*δ < α) (hc : 0 < c) (hC : 0 < C) (hD : 0 < D) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ e : GeometricEdge θ δ α h c C D, latticeIndex e.k e.normal = 0 := by
  have T₁ := (positive_power_at_zero (show 0 < 1-3*δ by linarith)).const_mul
    (C^2*D + Real.pi*D^2*C)
  have T₂ := (positive_power_at_zero (show 0 < α/2-2*δ by linarith)).const_mul (C^2*D)
  have T₃ := (positive_power_at_zero (show 0 < θ/4-δ by linarith)).const_mul (2*C)
  have T := (T₁.add T₂).add T₃
  simp only [mul_zero,add_zero] at T
  filter_upwards [T.eventually_lt_const (show 0 < c/2 by linarith),
    (self_mem_nhdsWithin : Set.Ioi (0:ℝ) ∈ 𝓝[>]0)] with h hsmall hh
  change 0 < h at hh
  intro e
  let k := modeVector e.k
  let V := ‖modeVector e.normal‖
  let a := ⟪e.p,e.n⟫_ℝ
  let t := tangentPart e.n e.p
  let mid := ⟪e.p + (Real.pi*h) • k, k⟫_ℝ
  let b := h^(-δ)
  have hV : 0 ≤ V := norm_nonneg _
  have hb : 0 < b := Real.rpow_pos_of_pos hh _
  have hVmax : V ≤ C*b := e.normal_bound
  have hkmax : ‖k‖ ≤ D*b := e.bandwidth
  have hvel : c ≤ a := by
    have H := e.same_plane
    rw [inner_sub_left,sub_eq_zero] at H
    exact e.initial_speed.trans_eq H.symm
  have hidx : (latticeIndex e.k e.normal : ℝ) = V * ⟪e.n,k⟫_ℝ := by
    calc _ = ⟪modeVector e.normal,k⟫_ℝ := (inner_modeVector ..).symm
         _ = _ := by conv_lhs => rw [e.normal_direction,real_inner_smul_left]
  have hsplit : a*(latticeIndex e.k e.normal : ℝ) =
      mid*V - ⟪t,k⟫_ℝ*V - Real.pi*h*‖k‖^2*V := by
    rw [hidx]
    dsimp [mid,t,tangentPart,a]
    rw [inner_add_left,inner_sub_left,real_inner_smul_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    ring
  have hcouple : ‖t‖ * V ≤ (C*h^(1-δ))*(C*b) + c/(2*D)*h^δ + (C*h^(α/2))*(C*b) := by
    calc
      _ ≤ (‖tangentPart e.n e.p₀‖ + C*h^(α/2))*V :=
        mul_le_mul_of_nonneg_right (tangent_control hh hC e) hV
      _ ≤ (C*h^(1-δ))*V + c/(2*D)*h^δ + (C*h^(α/2))*V := by
        rw [add_mul]
        exact add_le_add_left e.initial_tangent _
      _ ≤ _ := by
        apply add_le_add
        · exact add_le_add_left (mul_le_mul_of_nonneg_left hVmax (by positivity)) _
        · exact mul_le_mul_of_nonneg_left hVmax (by positivity)
  have htbound : |⟪t,k⟫_ℝ*V| ≤
      ((C*h^(1-δ))*(C*b) + c/(2*D)*h^δ + (C*h^(α/2))*(C*b))*(D*b) := by
    rw [abs_mul,abs_of_nonneg hV]
    calc
      _ ≤ (‖t‖*‖k‖)*V := mul_le_mul_of_nonneg_right (abs_real_inner_le_norm t k) hV
      _ = (‖t‖*V)*‖k‖ := by ring
      _ ≤ _ := mul_le_mul hcouple hkmax (norm_nonneg _) ((mul_nonneg (norm_nonneg _) hV).trans hcouple)
  have hmbound : |mid*V| ≤ 2*h^(θ/4)*(C*b) := by
    rw [abs_mul,abs_of_nonneg hV]
    exact mul_le_mul e.resonant hVmax hV (by positivity)
  have hxbound : |Real.pi*h*‖k‖^2*V| ≤ Real.pi*h*(D*b)^2*(C*b) := by
    rw [abs_of_nonneg (by positivity : 0 ≤ Real.pi*h*‖k‖^2*V)]
    apply mul_le_mul _ hVmax hV (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hkmax 2) (by positivity)
  by_contra hne
  have hi : 1 ≤ |(latticeIndex e.k e.normal : ℝ)| := by exact_mod_cast Int.one_le_abs hne
  have hbig : c ≤ |a*(latticeIndex e.k e.normal : ℝ)| := by
    rw [abs_mul,abs_of_pos (hc.trans_le hvel)]
    exact hvel.trans (le_mul_of_one_le_right (hc.trans_le hvel).le hi)
  have tri := abs_sub (mid*V - ⟪t,k⟫_ℝ*V) (Real.pi*h*‖k‖^2*V)
  have tri' := abs_sub (mid*V) (⟪t,k⟫_ℝ*V)
  rw [hsplit] at hbig
  have hp1 : h^(1-3*δ) = h*b^3 := by
    rw [show 1-3*δ = 1+(-δ)*(3:ℕ) by push_cast; ring, Real.rpow_add hh,Real.rpow_one,Real.rpow_mul_natCast hh.le]
  have hp2 : h^(α/2-2*δ) = h^(α/2)*b^2 := by
    rw [show α/2-2*δ = α/2+(-δ)*(2:ℕ) by push_cast; ring, Real.rpow_add hh,Real.rpow_mul_natCast hh.le]
  have hp3 : h^(θ/4-δ) = h^(θ/4)*b := Real.rpow_add hh _ _
  have hp4 : h^(1-δ) = h*b := by simpa only [sub_eq_add_neg, Real.rpow_one, b] using Real.rpow_add hh 1 (-δ)
  have hp5 : (c/(2*D)*h^δ)*(D*b) = c/2 := by
    dsimp [b]
    rw [Real.rpow_neg hh.le]
    field_simp [Real.rpow_pos_of_pos hh δ |>.ne',hD.ne']
  change (C^2*D+Real.pi*D^2*C)*h^(1-3*δ) + C^2*D*h^(α/2-2*δ) +
    (2*C)*h^(θ/4-δ) < c/2 at hsmall
  rw [hp1,hp2,hp3] at hsmall
  rw [hp4] at htbound
  linarith only [hbig,tri,tri',htbound,hmbound,hxbound,hsmall,hp5]

end Kin.MomentumConfinement
