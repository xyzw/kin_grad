# Audit of the Lean formalization

Theorem 1.1 in [kin.tex](../kin.tex) and
[`Kin.gradient_expansion`](Kin/Main.lean) agree on the positive background,
the radius, the range `0 < θ < 1/2`, the sufficient exponent `s ≥ 12/θ`,
and the three kinetic-energy coefficients. Lean chooses a single positive
error constant and a single positive upper bound on `h` before quantifying
over the density perturbation. The theorem takes `GradientInputs` as a
hypothesis. A construction of these inputs for the physical Hamiltonian
remains open in Lean.

## What changed during the audit

1. In the pinned Mathlib version the top differentiability index `⊤` denotes
   real analyticity. A real analytic cutoff on the line that is one on an
   interval cannot vanish outside a bounded set. The former energy-window
   hypothesis was therefore impossible. The project now uses the
   `ContDiff`-scoped index `∞` for smooth functions, including the test class
   in Proposition 1.2. A concrete Mathlib bump now witnesses the energy window
   for every polynomial regime. A second bump gives the resonance cutoff and
   the smooth extension of `(1 − χ(x)) / x` at zero.
   [Smooth fields](Kin/Basic.lean) · [Cutoff constructions](Kin/EnergyCutoff.lean)
2. The evolution assumptions now specify the action of the generator on
   the full Fourier domain `|p|² f̂ ∈ L²`. Ordinary density of an unspecified
   test set in `L²` did not identify the unbounded operator. The original and
   reduced evolutions and their Bloch probes now share the background `c` of
   the polynomial regime. For a reduced eigenvalue `E`, the bare kinetic
   energy is compared with `E + c`. Lean derives this shift from the fiber
   eigenvalue equation. The Sylvester estimate takes separation in these
   coordinates as an explicit hypothesis. [Generator and fiber equation](Kin/WeylEvolution.lean) ·
   [Projection estimate](Kin/MomentumConfinement.lean)

## Correspondence with the paper

| Paper result | What Lean establishes and what it assumes |
|---|---|
| Theorem 1.1 | Lean combines the mass-matched upper bound and weak duality with the expansion of the dual energy to prove one sixth-order bound for the whole Sobolev ball. The constrained search uses Bloch orbital data. Their correspondence with periodic density matrices and the physical spectral inputs below enter as hypotheses. [Trial states](Kin/SpectralTransport.lean) · [Main theorem](Kin/Main.lean) |
| Section 2.1, constant density | The undeformed Fermi sea and the free grand-canonical variational bound at its Fermi energy give the exact identity `T(r) = T_TF(r)` for r > 0. [Free gas](Kin/TransportedSea.lean) |
| Proposition 2.1 | Given a feasible state and finite pressure, Lean proves weak duality. The strict Fermi projector gives the pressure subgradient inequality. Applying the standalone lower bound to every density with square root in `H¹` also requires representability and pressure finiteness. [Variational principle](Kin/Variational.lean) · [Fermi projector](Kin/FermiMixture.lean) |
| Theorem 2.2 and Appendix B | Parseval and Tonelli give the integral of the orbital kinetic density and its finiteness almost everywhere. Given the Moser-flow estimates, unitary pullback and Taylor bounds, the symmetric transport proof yields one upper-bound constant and one smallness threshold under the stated norm bounds. [Kinetic density](Kin/OrbitalKinetic.lean) · [Transport](Kin/SymmetricTransport.lean) |
| Proposition 2.3 and Theorem 2.4, Appendix C | Lean computes the covariance integrals and Wick contractions through fourth order and derives the regular-energy primitive identities for density and pressure. The general heat-semigroup remainder and the all-orders distributional expansion for arbitrary Schwartz tests remain outside the formalization. [Heat coefficients](Kin/HeatCoefficients.lean) · [Spectral primitives](Kin/SpectralPrimitives.lean) |
| Lemma 2.5 | Given periodic calculus, Lean derives the integrated coefficients through fourth order. The pressure Taylor proof derives the first-variation integrand, its integration-by-parts identity and a quadratic remainder. [Integration](Kin/PressureIntegration.lean) · [Taylor estimate](Kin/PressureTaylor.lean) |
| Theorem 2.6 | For the polynomial potential class, Lean expands the strict projector density and negative-part pressure of the same Bloch Hamiltonian through fourth order, with a uniform pointwise `O(h⁶)` remainder. The spectral hypotheses below specify the physical input. [Polynomial theorem](Kin/SharpExpansion.lean) |
| Proposition 1.2 | One family of smooth positive trial densities gives the necessary bound `s ≥ 3 − θ` and the failure of uniform little-o at equality. The proof checks the free-gas normalization and deformation using the Fourier representation, momentum integrals and unitary pullback formula in `TransportedSea.Calculus`. [Counterexamples](Kin/Necessity.lean) · [Free-gas input](Kin/TransportedSea.lean) |
| Remark 1.3 and Figure 1 | Lean proves the endpoint bound, the obstruction below the endpoint and the sixth-order coefficient `104/945` with an explicit eighth-order remainder. The identification of the quadratic forms with the physical second variations remains outside the formalization. [Linear response](Kin/LinearResponse.lean) · [Multiplier expansion](Kin/LindhardBounds.lean) |
| Lemma A.1 | The inputs provide the rescaled elliptic bounds and identify the physical orbital kinetic density with the mixed diagonal of the dilated two-point kernel. Lean differentiates the kernel change of variables, obtaining the factor `h^(−5δ)`, and proves the physical `C⁴` and scaled kinetic-density bounds used for the trial projectors. [Dilation](Kin/ProjectorDilation.lean) · [Trial kernel data](Kin/SpectralTransport.lean) |
| Theorem D.1 | For a family of prepared patches and a fixed polynomial time window, Lean iterates the assumed Weyl, projection and flux estimates to obtain arbitrarily high powers of `h` in the leakage bound. Constructing such a preparation for the paper’s separated momentum multipliers remains an analytic input. [Momentum confinement](Kin/MomentumConfinement.lean) |

### Physical spectral inputs

For Theorem 2.6, Step 2, Lean constructs a finite nonempty cover of the
energy annulus, proves the velocity bound on its enlarged balls and iterates
the one-step estimate on the corresponding packets. The smooth partition of
unity, packet and kernel-column representations, their localization errors,
and the fixed-time operator estimates are analytic inputs. [Annulus and velocity](Kin/ConfinementGeometry.lean) · [Packet propagation](Kin/SpectralPropagation.lean)

In Step 3, evenness of the smoothing kernel and its second moment give the
quadratic Fourier error. At each frozen potential Lean compares two expansions
of the same short-time integral against compactly supported smooth tests.
Uniqueness identifies their continuous coefficients pointwise on the regular
energy window. The hypotheses supply this auxiliary family and identify its
value at the physical parameter with the propagator signal. Constructing it
from the frozen Hamiltonian, proving the stationary-phase and smooth functional
calculus remainders for its tests, and proving the spectral-mass and sixth-order
bounds are analytic inputs. [Fourier inversion](Kin/FourierWindow.lean) · [Coefficient uniqueness](Kin/SpectralIdentification.lean) · [Spectral hypotheses](Kin/PolynomialSpectrum.lean)

## Reproduce the checks

The manuscript used for this run on December 4, 2026 has SHA-256
`3f3f78ab306422c724da60fcfadca0f2c1327bc172f26f26c3ffd8f483c96d65`.
The source archive includes that manuscript, the Lean sources and the dependency pins.

The project built from an empty local build directory with cached dependencies
at their pinned revisions. All 63 library modules rebuilt. The axiom check
examined 3,266 imported declarations, including 1,879 theorems, and reported
only the three axioms listed below. A library source scan also found no
`sorry`, `admit`, project axiom declarations or native proof shortcuts.
In earlier isolated negative tests the audit rejected both a theorem containing
`sorry` and a source file missing from the umbrella import.

An earlier run of the standalone `leanchecker Kin` crashed in the parallel
module importer on this machine. The [serial replay](Replay.lean) uses Lean's kernel
with only external dependencies loaded initially. It read the compiled
private declarations from all 63 modules and replayed 3,240 distinct new
declarations. As in Lean's own replay tool, compiler-generated unsafe
helpers are skipped. The command printed the eleven skipped names.

From `lean/`, with the pinned dependencies available, run

```sh
lake build
lake env lean Audit.lean
lake env lean --run Replay.lean
```

The [axiom check](Audit.lean) first verifies that every Lean source under
`Kin/` is reachable from the umbrella import. It checks the imported
declarations, rejecting project axioms and any transitive
axiom dependency outside `propext`, `Classical.choice` and `Quot.sound`,
including `sorryAx`. Mathematical hypotheses appear in theorem types and
require the separate statement review above.
