module

public import Kin.EvolutionPatch
public import Kin.ConfinementGeometry
public import Mathlib.Analysis.Calculus.ContDiff.Defs

/-! # Finite Fourier Weyl symbols and their Schrödinger evolutions

A shift k acts between p−2πhk and p with coefficient evaluated at
p−πhk. The generator acts on the Fourier multiplier domain of the free
Laplacian. The finite bounded Weyl perturbation preserves this domain. -/

@[expose] public section
noncomputable section

open scoped ContDiff

open MeasureTheory
namespace Kin.MomentumConfinement

structure FiniteWeylSymbol where
  modes : Finset Mode
  coeff : Mode → Momentum → ℂ
  supported : ∀ k ∉ modes, ∀ ξ, coeff k ξ = 0
  smooth : ∀ k, ContDiff ℝ ∞ (coeff k)
  bounded_jet : ∀ (k : Mode) (d : ℕ),
    BddAbove (Set.range (fun ξ => ‖iteratedFDeriv ℝ d (coeff k) ξ‖))

/-- The order seminorm through k derivatives. Each momentum derivative
costs h^(-a-δ), with a = θ/4. -/
def FiniteWeylSymbol.seminorm (s : FiniteWeylSymbol) (θ δ h : ℝ) (k : ℕ) : ℝ :=
  ∑ d ∈ Finset.range (k+1), h^((θ/4+δ)*(d:ℝ)) *
    ∑ l ∈ s.modes, sSup (Set.range (fun ξ => ‖iteratedFDeriv ℝ d (s.coeff l) ξ‖))

def kineticSymbol (p : Momentum) : ℝ := ∑ i, (p i)^2

def FiniteWeylSymbol.hamiltonian (s : FiniteWeylSymbol) (h c : ℝ)
    (φ : Momentum → ℂ) (p : Momentum) : ℂ :=
  (kineticSymbol p - c) • φ p +
    ∑ k ∈ s.modes, s.coeff k (fun i => p i - Real.pi*h*(k i:ℝ)) *
      φ (fun i => p i - 2*Real.pi*h*(k i:ℝ))

/-- The full momentum-space domain of the Laplacian consists of the
vectors for which multiplication by |p|² still gives an L² vector. -/
def kineticDomain (fourier : WaveSpace ≃ₗᵢ[ℂ] WaveSpace) : Set WaveSpace :=
  {f | MemLp (fun p : Momentum => kineticSymbol p • (fourier f) p) 2 volume}

/-- In the semiclassical momentum representation the dynamics solve
ih∂ₜψ = (|p|²−c + Opᵂ(s))ψ. Strong differentiability characterizes the
full generator domain, and the equation specifies its action there. -/
structure GeneratesWeylFlow (h c : ℝ) (s : FiniteWeylSymbol)
    (fourier : WaveSpace ≃ₗᵢ[ℂ] WaveSpace) (U : ℝ → WaveOperator) : Prop where
  identity : ∀ f, U 0 f = f
  group : ∀ t w f, U (t+w) f = U t (U w f)
  isometric : ∀ t f, ‖U t f‖ = ‖f‖
  stronglyContinuous : ∀ f, Continuous (fun t => U t f)
  generator_domain : ∀ f, DifferentiableAt ℝ (fun t => U t f) 0 ↔ f ∈ kineticDomain fourier
  equation : ∀ f ∈ kineticDomain fourier, ∃ Hf : WaveSpace,
    ((fun p => (fourier Hf) p) =ᵐ[(volume : Measure Momentum)]
      s.hamiltonian h c (fourier f)) ∧
    ∀ t, HasDerivAt (fun τ => U τ f) ((-Complex.I / (h:ℂ)) • U t Hf) t

/-- At fixed h, patch and normal-form order, both propagators are
identified in the same Fourier coordinates. The zero-mode subtraction
leaves the common constant −c in the two Hamiltonians. -/
structure ComparedHamiltonians (θ δ h background : ℝ) {W : EvolutionPatch} (P : PreparedPatch W)
    (original reduced : FiniteWeylSymbol) where
  fourier : WaveSpace ≃ₗᵢ[ℂ] WaveSpace
  fourier_kernel : ∀ f : WaveSpace, Integrable (fun x => f x) volume →
    ∀ᵐ p ∂(volume : Measure Momentum), (fourier f) p =
      ((2*Real.pi*h)^(-(3/2:ℝ))) •
        ∫ x : Momentum, Complex.exp (-Complex.I * ((∑ j, p j*x j)/h : ℝ)) * f x
  outgoing_multiplier : ∀ f : WaveSpace, ∀ᵐ p ∂(volume : Measure Momentum),
    fourier (W.outgoing f) p = (W.outgoingMultiplier p) • fourier f p
  incoming_multiplier : ∃ energyCut : WaveOperator, ‖energyCut‖ ≤ 1 ∧
    ∀ f : WaveSpace, ∀ᵐ p ∂(volume : Measure Momentum),
      fourier (W.incoming f) p = (W.incomingMultiplier p) • fourier (energyCut f) p
  initial_potential : ∀ k ξ, original.coeff k ξ =
    -fourierCoeff (fun x => W.physicalPotential x - background) k
  original_flow : GeneratesWeylFlow h background original fourier W.evolve
  resonantGroup : ℝ → WaveOperator
  reduced_flow : GeneratesWeylFlow h background reduced fourier resonantGroup
  observation : resonantGroup W.time = P.resonantEvolution
  resonances : ∀ k ξ, reduced.coeff k ξ ≠ 0 →
    |∑ i, ξ i * (k i:ℝ)| ≤ 2*h^(θ/4)

def fiberMomentum (h : ℝ) (q : Momentum) (n : Mode) : Momentum :=
  fun i => 2 * Real.pi * h * ((n i : ℝ) + q i)

theorem kineticSymbol_fiberMomentum (h : ℝ) (q : Momentum) (n : Mode) :
    kineticSymbol (fiberMomentum h q n) = h^2 * blochMomentumSq q n := by
  unfold kineticSymbol fiberMomentum blochMomentumSq
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

def fiberMidpoint (h : ℝ) (q : Momentum) (n k : Mode) : Momentum :=
  fun i => fiberMomentum h q n i - Real.pi*h*(k i:ℝ)

/-- The same finite Fourier matrix restricted to the Bloch lattice
p = 2πh(n+q). A vector entering a corridor commutator is an actual
normalized solution on this lattice. -/
def FiniteWeylSymbol.fiberHamiltonian (s : FiniteWeylSymbol) (h c : ℝ) (q : Momentum)
    (ψ : Mode → ℂ) (n : Mode) : ℂ :=
  let p := fiberMomentum h q n
  (kineticSymbol p - c) • ψ n +
    ∑ k ∈ s.modes, s.coeff k (fiberMidpoint h q n k) * ψ (n-k)

structure FiberOrbit (s : FiniteWeylSymbol) (h background : ℝ) where
  quasiMomentum : Momentum
  evolution : ℝ → Mode → ℂ
  summable : ∀ t, Summable (fun n => ‖evolution t n‖^2)
  normalized : ∀ t, (∑' n, ‖evolution t n‖^2) = 1
  equation : ∀ t n, HasDerivAt (fun τ => evolution τ n)
    ((-Complex.I / (h:ℂ)) * s.fiberHamiltonian h background quasiMomentum (evolution t) n) t

/-- Probability of the outgoing set at the interpolated observation time. -/
def FiberOrbit.mass {s : FiniteWeylSymbol} {h c : ℝ} (ψ : FiberOrbit s h c)
    (S : Set Mode) (time t : ℝ) : ℝ :=
  ∑' n, S.indicator (fun k => ‖ψ.evolution (time*t) k‖^2) n

/-- Test vectors in spectral windows of the reduced fiber. Finite linear
combinations suffice by density in the spectral subspace. This represents
both projection products, with the second evaluated after taking adjoints.
Eigenenergies and the spectral window use the physical energy of |p|²−c+Z.
The kinetic window uses the bare kinetic energy |p|². -/
structure SpectralWindowProbe (s : FiniteWeylSymbol) (h background : ℝ) where
  quasiMomentum : Momentum
  occupied : Finset ℕ
  energy : ℕ → ℝ
  orbital : ℕ → Mode → ℂ
  inL2 : ∀ j ∈ occupied, Summable (fun k => ‖orbital j k‖^2)
  eigen : ∀ j ∈ occupied, ∀ k, s.fiberHamiltonian h background quasiMomentum (orbital j) k =
    energy j • orbital j k
  coefficient : ℕ → ℂ
  normalized : (∑' k, ‖∑ j ∈ occupied, coefficient j * orbital j k‖^2) ≤ 1
  kineticWindow : Set ℝ
  spectralWindow : Set ℝ
  spectralSupport : ∀ j ∈ occupied, energy j ∈ spectralWindow

/-- The gap in the Sylvester estimate compares |p|² with E+c for a
physical eigenenergy E of the reduced Hamiltonian. -/
def SpectralWindowProbe.separatedBy {s : FiniteWeylSymbol} {h c : ℝ}
    (P : SpectralWindowProbe s h c) (d : ℝ) : Prop :=
  ∀ x ∈ P.kineticWindow, ∀ E ∈ P.spectralWindow, d ≤ |x-(E+c)|

/-- The fiber eigenvalue equation with the free kinetic multiplier isolated. -/
theorem SpectralWindowProbe.kinetic_gap_equation {s : FiniteWeylSymbol} {h c : ℝ}
    (P : SpectralWindowProbe s h c) {j : ℕ} (hj : j ∈ P.occupied) (n : Mode) :
    (h^2 * blochMomentumSq P.quasiMomentum n - (P.energy j+c)) • P.orbital j n =
      -∑ k ∈ s.modes, s.coeff k (fiberMidpoint h P.quasiMomentum n k) * P.orbital j (n-k) := by
  have H := P.eigen j hj n
  simp only [FiniteWeylSymbol.fiberHamiltonian, kineticSymbol_fiberMomentum] at H
  rw [show h^2 * blochMomentumSq P.quasiMomentum n - (P.energy j+c) =
    (h^2 * blochMomentumSq P.quasiMomentum n - c) - P.energy j by ring, sub_smul]
  rw [← H]
  abel

def SpectralWindowProbe.overlap {s : FiniteWeylSymbol} {h c : ℝ}
    (P : SpectralWindowProbe s h c) : ℝ := Real.sqrt <|
  ∑' k : Mode, P.kineticWindow.indicator
    (fun _ => ‖∑ j ∈ P.occupied, P.coefficient j * P.orbital j k‖^2)
    (h^2 * blochMomentumSq P.quasiMomentum k)

structure CorridorChart where
  origin : Mode
  normal : Mode
  width : ℝ
  width_nonneg : 0 ≤ width

def CorridorChart.plane (C : CorridorChart) : Set Mode :=
  {n | latticeIndex n C.normal = latticeIndex C.origin C.normal}

def CorridorChart.sites (C : CorridorChart) (h : ℝ) (q : Momentum) : Set Mode :=
  C.plane ∩ {n | |h^2 * (blochMomentumSq q n - blochMomentumSq q C.origin)| ≤ C.width}

private theorem latticeIndex_add (n k v : Mode) :
    latticeIndex (n+k) v = latticeIndex n v + latticeIndex k v := by
  simp [latticeIndex, add_mul,Finset.sum_add_distrib]

/-- Every nonzero term of the finite Weyl matrix applied to a vector
supported in the corridor shell remains in its affine lattice plane. -/
theorem CorridorChart.matrix_support (C : CorridorChart) {s : FiniteWeylSymbol} {h : ℝ}
    {q : Momentum} (aligned : ∀ n k, n-k ∈ C.sites h q → k ∈ s.modes →
      s.coeff k (fiberMidpoint h q n k) ≠ 0 → latticeIndex k C.normal = 0)
    (b : ℝ) (ψ : Mode → ℂ) (hs : ∀ n ∉ C.sites h q, ψ n = 0) :
    ∀ n ∉ C.plane, s.fiberHamiltonian h b q ψ n = 0 := by
  intro n hn
  have hn' : n ∉ C.sites h q := fun H => hn H.1
  unfold FiniteWeylSymbol.fiberHamiltonian
  simp only [hs n hn',smul_zero,zero_add]
  apply Finset.sum_eq_zero
  intro k hk
  by_cases hsite : n-k ∈ C.sites h q
  · by_cases hd : s.coeff k (fiberMidpoint h q n k) = 0
    · simp [hd]
    · exfalso
      apply hn
      have hbase := hsite.1
      change latticeIndex (n-k) C.normal = latticeIndex C.origin C.normal at hbase
      change latticeIndex n C.normal = latticeIndex C.origin C.normal
      simpa only [sub_add_cancel,latticeIndex_add,aligned n k hsite hk hd,add_zero] using
        (show latticeIndex ((n-k)+k) C.normal = latticeIndex C.origin C.normal by
          rw [latticeIndex_add,aligned n k hsite hk hd,add_zero,hbase])
  · simp [hs _ hsite]

abbrev SymbolFamily (F : PatchFamily) := ∀ h, F.Index h → FiniteWeylSymbol

end Kin.MomentumConfinement
