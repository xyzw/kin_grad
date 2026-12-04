module

public import Kin.ConfinementGeometry
public import Kin.WeylEvolution
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Confinement of Bloch momenta on polynomial time intervals

We use a kinetic shell of width h^α with 4δ < α < θ. It contains the
paper's shell of width O(h^θ). This choice gives a positive power θ−α
at each gapped Sylvester step. A fixed number of steps suffices at each
required accuracy. The corridor argument still works since α/2 > 2δ.
-/

@[expose] public section
noncomputable section

open scoped ContDiff

open Filter Asymptotics
open scoped Topology

namespace Kin.MomentumConfinement

abbrev Profile := ℝ → ℝ

def weight (s : ℝ) (h : ℝ) : ℝ := h^s

abbrev Dom (f g : Profile) := f =O[𝓝[>] (0:ℝ)] g

abbrev Order (s : ℝ) (f : Profile) := Dom f (weight s)

/-- Uniform arbitrary-order decay as h decreases to zero. -/
def Rapid (f : Profile) : Prop :=
  ∀ n : ℕ, ∃ C > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ), |f h| ≤ C * h^n

private theorem h_pos : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h := self_mem_nhdsWithin

private theorem h_lt_one : ∀ᶠ h in 𝓝[>] (0:ℝ), h < 1 :=
  mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)

private theorem weight_mono {a b : ℝ} (hab : a ≤ b) : Order a (weight b) := by
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [h_pos,h_lt_one] with h hh h1
  simpa [weight,Real.norm_eq_abs,abs_of_pos (Real.rpow_pos_of_pos hh _)] using
    Real.rpow_le_rpow_of_exponent_ge hh h1.le hab

private theorem order_mul {s t : ℝ} {f g : Profile} (hf : Order s f) (hg : Order t g) :
    Order (s+t) (fun h => f h * g h) := by
  apply (hf.mul hg).congr' EventuallyEq.rfl
  filter_upwards [h_pos] with h hh
  exact (Real.rpow_add hh ..).symm

private theorem order_weight (s : ℝ) : Order s (weight s) := isBigO_refl _ _

private theorem order_scaled {s : ℝ} {f : Profile} (a : ℝ) (hf : Order s f) :
    Order (a+s) (fun h => h^a * f h) := order_mul (order_weight a) hf

private theorem order_of_square {s : ℝ} {f : Profile}
    (H : Order (s+s) (fun h => (f h)^2)) : Order s f := by
  obtain ⟨C,hC,hb⟩ := H.exists_pos
  apply IsBigO.of_bound (Real.sqrt C)
  filter_upwards [h_pos,hb.bound] with h hh hi
  change |(f h)^2| ≤ C * |h^(s+s)| at hi
  rw [abs_of_nonneg (sq_nonneg (f h)), abs_of_pos (Real.rpow_pos_of_pos hh _),
    Real.rpow_add hh] at hi
  change |f h| ≤ Real.sqrt C * |h^s|
  rw [abs_of_pos (Real.rpow_pos_of_pos hh s)]
  have hc := Real.sq_sqrt hC.le
  have he : |f h|^2 ≤ (Real.sqrt C * h^s)^2 := by
    rw [sq_abs, mul_pow, hc]
    nlinarith only [hi]
  exact le_of_sq_le_sq he (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hh.le _))

/-- The subscript is the number of homological equations already solved. -/
def gain (θ δ : ℝ) := θ - 2*(θ/4) - 2*δ

def shellExponent (θ δ : ℝ) := (θ+4*δ)/2

private theorem steps_exist {g : ℝ} (hg : 0 < g) (a : ℝ) :
    ∃ n : ℕ, a ≤ (n:ℝ)*g := by
  obtain ⟨n, hn⟩ := exists_nat_gt (a / g)
  exact ⟨n, ((div_lt_iff₀ hg).mp hn).le⟩

/-- The nonnegative envelope of a family of norm observables. Including zero
also covers an empty family of momentum packets at some h. -/
def envelope (F : PatchFamily) (f : ∀ h, F.Index h → ℝ) (h : ℝ) : ℝ :=
  sSup (insert 0 (Set.range (f h)))

private theorem le_envelope {F : PatchFamily} {f : ∀ h, F.Index h → ℝ} {M : ℝ}
    (hM : 0 ≤ M) (H : ∀ h i, f h i ≤ M) (h : ℝ) (i : F.Index h) :
    f h i ≤ envelope F f h := by
  apply le_csSup
  · exact ⟨M, fun x hx => hx.elim (fun h => h ▸ hM) (fun ⟨k,hk⟩ => hk ▸ H _ k)⟩
  · exact Set.mem_insert_of_mem _ (Set.mem_range_self i)

def symbolEnvelope {F : PatchFamily} (G : SymbolFamily F) (θ δ : ℝ) (k : ℕ) : Profile :=
  envelope F (fun h i => (G h i).seminorm θ δ h k)

/-- A chain of successively enlarged projections at a fixed depth N.
The gap widths and implicit constants may depend on N. The first term
bounds the norms of contractions. The final term controls the leakage. -/
structure NestedSteps (g : ℝ) (err : Profile) where
  term : ℕ → ℕ → Profile
  contraction : ∀ N, Order 0 (term N 0)
  next : ∀ N j, j < N → Dom (term N (j+1)) (fun h => h^g * term N j h)
  terminal : ∀ N, Dom err (term N N)

private theorem NestedSteps.arbitrary {g : ℝ} {err : Profile} (D : NestedSteps g err)
    (hg : 0 < g) (s : ℝ) : Order s err := by
  obtain ⟨N,hN⟩ := steps_exist hg s
  have H (j : ℕ) (hj : j ≤ N) : Order ((j:ℝ)*g) (D.term N j) := by
    induction j with
    | zero => simpa using D.contraction N
    | succ j ih =>
      have A := (D.next N j (by omega)).trans (order_scaled g (ih (by omega)))
      convert A using 1
      push_cast
      ring
  exact ((D.terminal N).trans (H N le_rfl)).trans (weight_mono hN)

/-- Nested kinetic and spectral projection products in a Bloch fiber.
The elementary separated-spectrum Sylvester estimate is applied *once*
per step, costing the inverse shell width. It is not a statement of
arbitrary-order shell persistence. -/
structure GappedProjections {F : PatchFamily} (Z : SymbolFamily F) (θ δ α c : ℝ)
    (escape : Profile) where
  indices : ℕ → ℕ → ℝ → Type
  patch : ∀ N j h, indices N j h → F.Index h
  probe : ∀ N j h i, SpectralWindowProbe (Z h (patch N j h i)) h c
  sizes : ℕ → ℕ → Profile
  physical : ∀ N j h, sizes N j h =
    sSup (insert 0 (Set.range (fun i => (probe N j h i).overlap)))
  separated : ∀ N, ∃ b > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ j ≤ N, ∀ i,
    (probe N j h i).separatedBy (b*h^α)
  contraction : ∀ N, Order 0 (sizes N 0)
  sylvester : ∀ N j, j < N →
    (∃ b > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i, (probe N (j+1) h i).separatedBy (b*h^α)) →
    Dom (sizes N (j+1)) (fun h =>
    (h^(-α) * symbolEnvelope Z θ δ 0 h) * sizes N j h)
  spectral_split : ∀ N, Dom escape (sizes N N)

private def GappedProjections.iteration {F : PatchFamily} {Z : SymbolFamily F} {θ δ α c : ℝ}
    {escape : Profile} (D : GappedProjections Z θ δ α c escape)
    (hZ : Order θ (symbolEnvelope Z θ δ 0)) : NestedSteps (θ-α) escape where
  term := D.sizes
  contraction := D.contraction
  terminal := D.spectral_split
  next N j hj := by
    have H := (order_scaled (-α) hZ).mul (isBigO_refl (D.sizes N j) (𝓝[>] (0:ℝ)))
    have he : -α+θ = θ-α := by ring
    rw [he] at H
    obtain ⟨b,hb,hsep⟩ := D.separated N
    exact (D.sylvester N j hj ⟨b,hb,hsep.mono (fun _ hs => hs (j+1) hj)⟩).trans H

/-- For each packet and final time, follow its outgoing probability along
the segment from 0 to that time. The index ranges over all the packets
used in the norm supremum. The flux includes the length of the time segment. -/
structure ProbabilityCurrent {F : PatchFamily} (Z : SymbolFamily F) (m c : ℝ) (out flux : Profile) where
  Packet : ℝ → Type
  index : ∀ h, Packet h → F.Index h
  orbit : ∀ h i, FiberOrbit (Z h (index h i)) h c
  outgoing : ∀ h, Packet h → Set Mode
  observation : ∀ h, Packet h → ℝ
  window : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i, |observation h i| ≤ h^(-m)
  starts_inside : ∀ h i, (orbit h i).mass (outgoing h i) (observation h i) 0 = 0
  differentiable : ∀ h i t, t ∈ Set.Icc (0:ℝ) 1 →
    DifferentiableAt ℝ ((orbit h i).mass (outgoing h i) (observation h i)) t
  current_bound : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i t, t ∈ Set.Icc (0:ℝ) 1 →
    |deriv ((orbit h i).mass (outgoing h i) (observation h i)) t| ≤ |flux h|
  supremum : ∀ h b, 0 ≤ b →
    (∀ i, |(orbit h i).mass (outgoing h i) (observation h i) 1| ≤ b) → (out h)^2 ≤ b

theorem ProbabilityCurrent.square_bound {F : PatchFamily} {Z : SymbolFamily F} {m c : ℝ}
    {out flux : Profile} (D : ProbabilityCurrent Z m c out flux) : Dom (fun h => (out h)^2) flux := by
  apply IsBigO.of_bound 1
  filter_upwards [D.current_bound] with h hh
  change |(out h)^2| ≤ 1 * |flux h|
  rw [abs_of_nonneg (sq_nonneg (out h)),one_mul]
  apply D.supremum h _ (abs_nonneg _)
  intro i
  have H := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_deriv_le
    (D.differentiable h i) (fun t ht => by simpa [Real.norm_eq_abs] using hh i t ht)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simpa [D.starts_inside,Real.norm_eq_abs] using H

/-- Inputs for the resonant part of the conjugated Hamiltonian.
`energyGaps` contains the two directions of its gapped spectral-projection
estimates. Each Sylvester inverse costs h^-α and each Z costs h^θ.
`edge_geometry` is the lattice geometry in the corridor. The two
flux bounds are instantaneous commutator estimates for projections.
The factor h^-3 counts corridor sites; h^-α counts kinetic shells. -/
structure ResonantEvolution {F : PatchFamily} (Z : SymbolFamily F) (θ δ m background : ℝ) (out : Profile) where
  kineticEscape : Profile
  reduced_size : Order θ (symbolEnvelope Z θ δ 0)
  energyGaps : GappedProjections Z θ δ (shellExponent θ δ) background kineticEscape
  atomEscape : Profile
  atomFlux : Profile
  atomCurrent : ProbabilityCurrent Z m background atomEscape atomFlux
  chart : ∀ h, atomCurrent.Packet h → CorridorChart
  atom_region : ∀ h i, atomCurrent.outgoing h i =
    ((chart h i).sites h (atomCurrent.orbit h i).quasiMomentum)ᶜ
  edge_geometry : ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∃ D > (0:ℝ),
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i n k,
      let q := (atomCurrent.orbit h i).quasiMomentum
      let S := Z h (atomCurrent.index h i)
      n-k ∈ (chart h i).sites h q → k ∈ S.modes → S.coeff k (fiberMidpoint h q n k) ≠ 0 →
      ∃ e : GeometricEdge θ δ (shellExponent θ δ) h c C D,
        e.k = k ∧ e.normal = (chart h i).normal ∧
        e.p₀ = WithLp.toLp 2 (fiberMomentum h q (chart h i).origin) ∧
        e.p = WithLp.toLp 2 (fiberMomentum h q (n-k))
  atom_flux : (∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i (ψ : Mode → ℂ),
    let q := (atomCurrent.orbit h i).quasiMomentum
    let C := chart h i
    (∀ n ∉ C.sites h q, ψ n = 0) → ∀ n ∉ C.plane,
      (Z h (atomCurrent.index h i)).fiberHamiltonian h background q ψ n = 0) →
    Dom atomFlux (fun h => h^(-m-1) * kineticEscape h)
  crossedPlane : Profile
  planeFlux : Profile
  planeCurrent : ProbabilityCurrent Z m background crossedPlane planeFlux
  plane_flux : Dom planeFlux (fun h => h^(-m-1) *
    (h^(-(3:ℝ)) * (atomEscape h)^2 + h^(-shellExponent θ δ)*kineticEscape h))
  finite_cover : Dom out (fun h => h^(-shellExponent θ δ)*kineticEscape h + crossedPlane h)

private theorem ResonantEvolution.arbitrary {F : PatchFamily} {Z : SymbolFamily F} {θ δ m c : ℝ}
    {out : Profile} (D : ResonantEvolution Z θ δ m c out) (hθ : θ < 1/2) (hδ : δ < θ/4)
    (s : ℝ) : Order s out := by
  have hgain : 0 < θ - shellExponent θ δ := by dsimp [shellExponent]; linarith
  have shell := (D.energyGaps.iteration D.reduced_size).arbitrary hgain
  obtain ⟨c,hc,C,hC,W,hW,geo⟩ := D.edge_geometry
  have hα : 4*δ < shellExponent θ δ := by dsimp [shellExponent]; linarith
  have flux := D.atom_flux (by
    filter_upwards [geo,corridor_invariance hθ hδ hα hc hC hW] with h geometry aligned
    intro i ψ
    apply (D.chart h i).matrix_support
    intro n k hk hmode hn
    obtain ⟨e, he, hv, _, _⟩ := geometry i n k hk hmode hn
    rw [← he, ← hv]
    exact aligned e)
  have shifted {f : Profile} (H : ∀ t : ℝ, Order t f) (a t : ℝ) :
      Order t (fun h => h^a * f h) := by
    convert order_scaled a (H (t-a)) using 1
    ring
  have atom (t : ℝ) : Order t (fun h => (D.atomEscape h)^2) :=
    D.atomCurrent.square_bound.trans (flux.trans (shifted shell _ _))
  have planeSum (t : ℝ) : Order t (fun h => h^(-(3:ℝ))*(D.atomEscape h)^2 +
      h^(-shellExponent θ δ)*D.kineticEscape h) :=
    (shifted atom _ t).add (shifted shell _ t)
  have plane : Order s D.crossedPlane := order_of_square <|
    D.planeCurrent.square_bound.trans (D.plane_flux.trans (shifted planeSum _ _))
  exact D.finite_cover.trans ((shifted shell _ s).add plane)

/-- The dot product in momentum coordinates, before rescaling by 2πh. -/
def momentumDot (p k : Momentum) : ℝ := ∑ i, p i * k i

def midpoint (h : ℝ) (p k : Momentum) : Momentum := fun i => p i + Real.pi*h*k i

/-- Exact kinetic energy change of a Fourier shift, including its midpoint. -/
theorem midpoint_shift (h : ℝ) (p k : Momentum) :
    kineticSymbol (fun i => p i + 2*Real.pi*h*k i) - kineticSymbol p =
      4*Real.pi*h * momentumDot (midpoint h p k) k := by
  unfold kineticSymbol momentumDot midpoint
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The kinetic commutator is exact for a quadratic symbol. On a
nonresonant mode the homological divisor produces −G, with no Taylor
error in this cancellation. -/
def KineticCancellation : Prop := ∀ (h : ℝ) (p k : Momentum) (G : ℂ),
  0 < h → momentumDot (midpoint h p k) k ≠ 0 →
  let d := momentumDot (midpoint h p k) k
  let Δ := kineticSymbol (fun i => p i + 2*Real.pi*h*k i) - kineticSymbol p
  (Complex.I / (h:ℂ)) * (-(Δ:ℂ)) * (G / (4 * Real.pi * Complex.I * d)) = -G

theorem kineticCancellation : KineticCancellation := by
  intro h p k G hh hd
  dsimp only
  rw [midpoint_shift]
  push_cast
  have hc : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hπ : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hdot : (momentumDot (midpoint h p k) k : ℂ) ≠ 0 := by exact_mod_cast hd
  field_simp [hc, hπ, hdot, Complex.I_ne_zero]

abbrev PreparedFamily (F : PatchFamily) := ∀ h i, PreparedPatch (F.patch h i)

def reducedNorm {F : PatchFamily} (P : PreparedFamily F) :=
  envelope F (fun h i => ‖(P h i).resonantBlock‖)

def cutoffNorm {F : PatchFamily} (P : PreparedFamily F) :=
  envelope F (fun h i => ‖(P h i).leftTail‖ + ‖(P h i).rightTail‖)

def comparisonNorm {F : PatchFamily} (P : PreparedFamily F) :=
  envelope F (fun h i => ‖(P h i).evolutionError‖)

/-- Uniform operator comparison. Each of the three terms is computed from
the same prepared and original propagators, with the original cutoffs. -/
theorem patch_comparison {F : PatchFamily} (P : PreparedFamily F) :
    Dom F.leakage (fun h => reducedNorm P h + cutoffNorm P h + comparisonNorm P h) := by
  apply IsBigO.of_norm_le
  intro h
  have hc : ∀ h i, ‖(P h i).evolutionError‖ ≤ 2 := fun _ _ => PreparedPatch.evolutionError_bound _
  have ht : ∀ h i, ‖(P h i).leftTail‖ + ‖(P h i).rightTail‖ ≤ 4 := fun _ _ => PreparedPatch.tails_bound _
  have hr : ∀ h i, ‖(P h i).resonantBlock‖ ≤ 1 := fun _ _ => PreparedPatch.resonantBlock_bound _
  by_cases H : Nonempty (F.Index h)
  · obtain ⟨k⟩ := H
    have H₀ : 0 ≤ F.leakage h := (norm_nonneg _).trans (patch_le_family F h k)
    rw [Real.norm_eq_abs, abs_of_nonneg H₀]
    refine csSup_le ⟨_,Set.mem_range_self k⟩ ?_
    rintro _ ⟨i,rfl⟩
    have A := le_envelope (by norm_num) hc h i
    have B := le_envelope (by norm_num) ht h i
    have C := le_envelope (by norm_num) hr h i
    dsimp only [reducedNorm,cutoffNorm,comparisonNorm]
    linarith only [A,B,C,(P h i).leakage_comparison]
  · have : IsEmpty (F.Index h) := not_nonempty_iff.mp H
    simp [PatchFamily.leakage, reducedNorm,cutoffNorm,comparisonNorm,envelope,Set.range_eq_empty]

/-- Standard finite Weyl calculus at a chosen truncation depth. The j-th
symbol seminorm bounds the nonresonant error after j homological equations.
Dividing by the nonresonant divisor costs h^-a. Commuting the generator
with a symbol of order θ costs an additional h^(-a-2δ): one momentum
derivative and one Fourier shift. The first commutator with the quadratic
kinetic energy cancels the nonresonant term. Finite derivative losses are
allowed in both estimates. The bounded integral Lie remainder enters
`duhamel` at the chosen truncation order.
-/
structure WeylPreparation (θ δ m background : ℝ) (N : ℕ) (F : PatchFamily) where
  operators : PreparedFamily F
  residual : ℕ → SymbolFamily F
  generator : ℕ → SymbolFamily F
  reduced : SymbolFamily F
  spectral_model : ∀ h i, 0 < h → h ≤ 1 →
    Nonempty (ComparedHamiltonians θ δ h background (operators h i) (residual 0 h i) (reduced h i))
  separated_cutoffs : ∃ r > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i p q,
    (F.patch h i).incomingMultiplier p ≠ 0 → (F.patch h i).outgoingMultiplier q ≠ 0 →
    r ≤ dist p q
  time_window : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i, |(F.patch h i).time| ≤ h^(-m)
  cutoff : ℝ → ℝ
  cutoff_smooth : ContDiff ℝ ∞ cutoff
  cutoff_inner : ∀ x : ℝ, |x| ≤ 1 → cutoff x = 1
  cutoff_outer : ∀ x : ℝ, 2 ≤ |x| → cutoff x = 0
  finite_band : ∃ D > (0:ℝ), ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ i j, j ≤ N →
    ∀ k ∈ (residual j h i).modes, ‖modeVector k‖ ≤ D*h^(-δ)
  split_nonresonant : ∀ h i j, 0 < h → j < N → ∀ k ξ,
    let d := momentumDot ξ (fun n => (k n : ℝ))
    (4 * Real.pi * Complex.I * d) * (generator j h i).coeff k ξ =
      (1 - cutoff (h^(-θ/4) * d) : ℝ) • (residual j h i).coeff k ξ
  retained_modes : ∀ h i, 0 < h → ∀ k ξ, (reduced h i).coeff k ξ =
    ∑ j ∈ Finset.range N, cutoff (h^(-θ/4)*momentumDot ξ (fun n => (k n:ℝ))) •
      (residual j h i).coeff k ξ
  residual_bounded : ∀ j k, ∀ᶠ h in 𝓝[>] (0:ℝ),
    BddAbove (Set.range (fun i => (residual j h i).seminorm θ δ h k))
  generator_bounded : ∀ j k, ∀ᶠ h in 𝓝[>] (0:ℝ),
    BddAbove (Set.range (fun i => (generator j h i).seminorm θ δ h k))
  initial : ∀ k, Order θ (symbolEnvelope (residual 0) θ δ k)
  division : ∀ j k, j < N → ∃ l, Dom (symbolEnvelope (generator j) θ δ k)
    (fun h => h^(-θ/4) * symbolEnvelope (residual j) θ δ l h)
  lie_remainder : KineticCancellation → ∀ j k, j < N → ∃ l,
    Dom (symbolEnvelope (residual (j+1)) θ δ k)
      (fun h => h^(θ-θ/4-2*δ) * symbolEnvelope (generator j) θ δ l h)
  cutoff_commutators : NestedSteps (gain θ δ) (cutoffNorm operators)
  resonant : ResonantEvolution reduced θ δ m background (reducedNorm operators)
  duhamel : Dom (comparisonNorm operators) (fun h =>
    h^(-m-1) * (|symbolEnvelope (residual N) θ δ 0 h| + h^(θ+(N:ℝ)*gain θ δ)))

/-- The available Weyl calculus, gapped spectral estimates, and matrix
element and projection-current estimates are uniform over the polynomial
potential class and the common time window defining the norms of the packets in F. -/
def FamilyCalculus (θ δ m background : ℝ) (F : PatchFamily) : Prop :=
  ∀ N : ℕ, Nonempty (WeylPreparation θ δ m background N F)

private theorem WeylPreparation.symbol_order {θ δ m c : ℝ} {N : ℕ} {F : PatchFamily}
    (D : WeylPreparation θ δ m c N F) (j : ℕ) (hj : j ≤ N) (k : ℕ) :
    Order (θ + (j:ℝ)*gain θ δ) (symbolEnvelope (D.residual j) θ δ k) := by
  induction j generalizing k with
  | zero => simpa using D.initial k
  | succ j ih =>
    obtain ⟨l,hL⟩ := D.lie_remainder kineticCancellation j k (by omega)
    obtain ⟨l',hd⟩ := D.division j l (by omega)
    have H := hL.trans (order_scaled _ (hd.trans (order_scaled _ (ih (by omega) l'))))
    convert H using 1
    dsimp [gain]
    push_cast
    ring

/-- Theorem D.1. Arbitrary-order smallness survives any fixed polynomial
time window. The order of the normal-form calculation is selected *after*
the desired propagation accuracy and the length of that window. -/
theorem bound_family {θ δ m c : ℝ} {F : PatchFamily} (_hθ : 0 < θ) (hθ' : θ < 1/2)
    (_hδ : 0 < δ) (hδ' : δ < θ/4) (D : FamilyCalculus θ δ m c F) : Rapid F.leakage := by
  have hg : 0 < gain θ δ := by dsimp [gain]; linarith
  intro n
  obtain ⟨N,hN⟩ := steps_exist hg ((n:ℝ)+m+1-θ)
  obtain ⟨W⟩ := D N
  let s := θ + (N:ℝ)*gain θ δ
  have hs : Order s (fun h => |symbolEnvelope (W.residual N) θ δ 0 h|) := (W.symbol_order N le_rfl 0).norm_left
  have normSum := hs.add (order_weight s)
  have rem : Order n (fun h => h^(-m-1)*(|symbolEnvelope (W.residual N) θ δ 0 h|+h^s)) :=
    (order_scaled _ normSum).trans (weight_mono (by dsimp [s]; linarith))
  have out := (patch_comparison W.operators).trans (((W.resonant.arbitrary hθ' hδ' n).add
    (W.cutoff_commutators.arbitrary hg n)).add (W.duhamel.trans rem))
  obtain ⟨C,hC,hb⟩ := out.exists_pos
  refine ⟨C,hC,?_⟩
  filter_upwards [h_pos,hb.bound] with h hh hbound
  simpa [weight,Real.norm_eq_abs,Real.rpow_natCast,abs_of_pos hh] using hbound

end Kin.MomentumConfinement
