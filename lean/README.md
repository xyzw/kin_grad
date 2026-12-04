# Gradient expansion on the three-torus

This Lean 4 project accompanies [kin.tex](../kin.tex). From this directory run

```sh
lake exe cache get
lake build
```

The toolchain and Lake manifest pin Lean and Mathlib to v4.36.0. The first
command downloads Mathlib's precompiled library on a fresh checkout.

## Results

The first four rows use explicit analytic or mathematical-physics hypotheses.
The last row concerns the explicit Lindhard and gradient quadratic forms.
The [audit](AUDIT.md) records the correspondence with the paper and the
remaining hypotheses.

| Paper | Lean declaration | Statement |
|---|---|---|
| Theorem 1.1 | [`Kin.gradient_expansion`](Kin/Main.lean) | For positive background density, positive radius, `0 < θ < 1/2` and `12/θ ≤ s`, one pair of constants works on the whole Sobolev ball. The perturbed density is positive and the scaled kinetic energy differs from the three gradient terms by at most `C h^6`. |
| Theorem 2.2 and Appendix B | [`Kin.SymmetricTransport.uniform_upper_bound`](Kin/SymmetricTransport.lean) | For a state with the correct total mass and sufficiently small density error, symmetric transport gives the constrained-search upper bound. The constant and smallness threshold are uniform in h under the stated positivity, C² and scaled kinetic-density bounds. |
| Theorem 2.6 | [`Kin.polynomial_sharp_expansion`](Kin/SharpExpansion.lean) | The strict negative-energy projector density and negative-part pressure of the same Bloch Hamiltonian have explicit coefficients through order four. A common error bound `C h^6` holds at every point for every potential satisfying the paper's Fourier cutoff and Sobolev bound. |
| Proposition 1.2 | [`Kin.necessary_sobolev_exponent` and `Kin.endpoint_not_little_o`](Kin/Necessity.lean) | A uniform sixth-order estimate on smooth perturbations requires `3 − θ ≤ s`. At equality, a uniform little-o estimate fails. |
| Remark 1.3 | [`Kin.LinearResponse.endpoint_bound` and `Kin.LinearResponse.necessary_exponent`](Kin/LinearResponse.lean) | The endpoint suffices for the quadratic forms. A single cosine rules out every lower exponent. |

## Definitions and proofs

[Basic.lean](Kin/Basic.lean) uses the product of three unit circles, probability
Haar measure and a Fourier definition of the Sobolev ball. Functions are
continuous representatives. At the sufficient exponent Sobolev embedding gives
classical representatives of the weak derivatives used in the paper. In the
necessary-exponent results the test functions are smooth.

The constrained search is an infimum over Bloch states with the prescribed
density almost everywhere. Each fiber has square-integrable orthonormal
orbitals and occupations in `[0,1]`, with finite mass and kinetic trace per
cell. Quasi-momentum is measured in units of `2π`, so the physical momentum
in mode `k` is `2π(k+q)`. This uses the spectral representation of periodic
density matrices.

[Functionals.lean](Kin/Functionals.lean) defines the Thomas–Fermi functional,
one ninth of the von Weizsäcker functional and the Hodges functional as cell
integrals. [Coefficients.lean](Kin/Coefficients.lean) computes the free-pressure
derivatives and proves the coefficient identities and fourth-order coercivity.
At constant positive density, `TransportedSea.constant_density` proves
`T(r) = T_TF(r)` using the free sea and the free grand-canonical variational bound.
[Free gas](Kin/TransportedSea.lean)

[Variational.lean](Kin/Variational.lean) proves weak duality and selects a mixture
with exactly the target mass. [Potential.lean](Kin/Potential.lean) defines the Fourier cutoff
potential. [FermiField.lean](Kin/FermiField.lean) proves the chain rules that
convert its unperturbed pressure coefficients to density variables.
[SharpPressure.lean](Kin/SharpPressure.lean) integrates the local pressure
error on the probability torus. [DualExpansion.lean](Kin/DualExpansion.lean)
completes the square under the integral and bounds the remaining pressure,
Taylor and Fourier-tail errors. [Main.lean](Kin/Main.lean)
chooses the cutoff exponent and combines the uniform bounds.

## Pointwise spectral expansion

The polynomial theorem fixes the background, exponents and norm bound before
choosing `C` and `h₀`. The perturbation can vary with `h`.
[LocalSpectralMeasure.lean](Kin/LocalSpectralMeasure.lean) constructs the local
measure by summing the Bloch bands. It proves the strict occupation formula
and uses fiber orthonormality and Tonelli's theorem to identify the cell
integral of the pressure diagonal with the band trace.
[FourierEmbedding.lean](Kin/FourierEmbedding.lean) and
[FourierDilation.lean](Kin/FourierDilation.lean) derive the uniform derivative
bounds and positivity from the Fourier-class assumptions.

[MomentumConfinement.lean](Kin/MomentumConfinement.lean) iterates finite
normal-form, gapped-projection and probability-current estimates to obtain
arbitrary-order smallness of the cutoff evolution. The proof uses a kinetic
shell of width `h^α` with `α = (θ + 4δ)/2`. Since `4δ < α < θ`, each gapped
projection step gains a power `h^(θ−α)`, and a fixed number of steps suffices
at each requested order. In Appendix D the shell width is `A h^θ`.
Each step gains a factor of `1/2`, so the paper takes a number of steps
proportional to `|log h|`.
[ConfinementGeometry.lean](Kin/ConfinementGeometry.lean)
proves that a resonant edge in the corridor preserves the integer plane index.
It also constructs the finite cover of the classical energy annulus used
in Theorem 2.6 and establishes a forward velocity bound on each enlarged ball.

[SpectralPropagation.lean](Kin/SpectralPropagation.lean) subdivides positive
and negative times, bounds the spatial diagonal, and integrates it up to
`T = (h′)⁻¹²`, where `h′ = h^(1−δ)`. The resulting rounding width is `(h′)¹³`.
[FourierWindow.lean](Kin/FourierWindow.lean) proves Fourier inversion for
the common smoothing kernel against each of the two spectral weights.
On the fixed short-time interval, evenness cancels the linear Fourier term.
The second moment gives an inversion error of order `(h′)⁻¹/T²`, or
`(h′)²³` at this time horizon. In the paper's notation `T = h⁻ᵐ` the
same bound is `O(h^(2m−1+δ))`.
[SpectralRounding.lean](Kin/SpectralRounding.lean) bounds the mass of short
energy intervals and controls the error at the strict threshold, including
an atom at zero. [HeatCoefficients.lean](Kin/HeatCoefficients.lean) evaluates
the Brownian-bridge covariance integrals and reduces their Wick pairings to
the second- and fourth-order coefficient polynomials.
[SpectralPrimitives.lean](Kin/SpectralPrimitives.lean) recovers
the density and pressure coefficients from their energy primitives.
[SpectralIdentification.lean](Kin/SpectralIdentification.lean) identifies
the short-time coefficients by comparing two expansions against smooth
tests at a fixed potential while the semiclassical parameter tends to zero.
[PolynomialSpectrum.lean](Kin/PolynomialSpectrum.lean) combines the near- and
away-from-threshold estimates. The pressure estimate used in Theorem 1.1 is
the derived theorem `GradientInputs.sharp_pressure`. Its integrated coefficients
follow by periodic integration by parts in [PressureIntegration.lean](Kin/PressureIntegration.lean).

## Sobolev cutoff and pressure Taylor estimates

For Step 1 of Theorem 1.1, the second-order potential correction is
`u₂ = (|∇ρ|²/ρ² − 2Δρ/ρ)/36`. It vanishes on a constant density.
Smooth Sobolev composition gives `‖u₀−u*‖_{Hˢ}` and `‖u₂‖_{Hˢ⁻²}`
of order `h^θ` uniformly on the density ball.
[SobolevPreparation.lean](Kin/SobolevPreparation.lean) proves this identity
and both bounds.

The real Fourier projection preserves the coefficients on the closed cutoff
ball, including the zero mode. The Bernstein estimate for the projected
correction gains the factor `h^(2−2δ)` after multiplication by `h²`. The normalized
trial potential is therefore in the polynomial class. The discarded part has `Hʲ` norm at most
`C h^(3−jδ)` for every real `0 ≤ j ≤ 3`. In particular the discarded part is
`O(h³)` in L², and the change from the Fermi potential is `O(h²)` in H²
and in the supremum norm. The H² to supremum estimate follows from Fourier
inversion and Cauchy–Schwarz on the three-torus. [SobolevSup.lean](Kin/SobolevSup.lean),
[TrialCutoff.lean](Kin/TrialCutoff.lean),
[TrialSobolev.lean](Kin/TrialSobolev.lean), [TrialFourier.lean](Kin/TrialFourier.lean)
and [TrialPreparation.lean](Kin/TrialPreparation.lean) prove these steps.

For Step 3, Taylor expansion of the free pressure leaves a cubic error
controlled by `‖v‖∞ ‖v‖₂²` for `v = uʰ−u₀`. Periodic integration by parts
identifies the first variation of the integrated second-order pressure
with `∫ D₂ v`. The remaining second-order pressure error is quadratic in
`‖v‖_{H²}`, and the fourth-order pressure change is linear in that norm.
[PressureTaylor.lean](Kin/PressureTaylor.lean) proves the estimates for
positive potentials on a bounded C² set. [Main.lean](Kin/Main.lean) applies
them to the same trial potential and density as the Fourier estimates.

## Fermi states and the transport correction

[`GradientInputs.fermi_trials`](Kin/Main.lean) gives one set of trial constants
for the entire Sobolev ball. Its witness records the common eigenbasis and
the projectors at zero and at the two shifted energies.
[`FermiTrialWitness.matched`](Kin/SpectralTransport.lean) gives a mixture of
these projectors with exactly the target mass, an `O(h³)` density mismatch and
an `O(h⁶)` excess. The proof first bounds the error in the
unshifted polynomial density and obtains a positive lower bound on its
energy derivative. These two bounds determine the window width `Λ`.
Adding `±Λh³` changes only the zero Fourier coefficient, so Theorem 2.6
applies on the whole window with a single enlarged Sobolev radius.
The `O(h⁶)` endpoint errors are then small enough to preserve the lower
and upper shell counts. [DensityMismatch.lean](Kin/DensityMismatch.lean),
[Compressibility.lean](Kin/Compressibility.lean), [ShiftedPolynomial.lean](Kin/ShiftedPolynomial.lean)
and [ShellCounts.lean](Kin/ShellCounts.lean) give these estimates.

[FermiMixture.lean](Kin/FermiMixture.lean) constructs the two strict
projectors in one Bloch eigenbasis and mixes their occupations. The
spectral variational principle bounds each endpoint's excess by
`Λh³` times its shell count. Interpolation gives the required gradient
mismatch and a uniform C² bound on the density. [ProjectorDilation.lean](Kin/ProjectorDilation.lean)
proves that an order-j derivative costs `h⁻ʲ` in the physical coordinates,
and converts the mixed kernel bound at `h′` to a bound on `h⁵τ`.
The upper projector's
local kinetic bound passes to the mixture by positivity of the band sum.
[FermiKinetics.lean](Kin/FermiKinetics.lean) and
[TrialRegularity.lean](Kin/TrialRegularity.lean) prove the transfer.

[OrbitalKinetic.lean](Kin/OrbitalKinetic.lean) proves by Parseval and
Tonelli that the scaled orbital kinetic density is integrable and its cell
integral equals the scaled kinetic trace. [SymmetricTransport.lean](Kin/SymmetricTransport.lean) uses the periodic
Moser flow to transport the mixture to the prescribed density. Reflecting
the displacement cancels the terms linear in its derivatives in the sum of
the two energies. This gives a cost bounded by the squared L² density error
plus `h²` times the squared L² gradient error, in addition to twice the
initial excess. Both contributions are `O(h⁶)` for the mass-matching mixture.

## Sobolev sharpness and linear response

Proposition 1.2 uses the density `ρ = ρ₀ J` with
`J = ∏ᵢ (1+a cos(Kxᵢ))` and `K = 2π(n+1)`. Its Fourier expansion has support
on at most 27 modes. The constant coefficient of `J` is one, and the six
axial density coefficients are exactly `ρ₀a/2`. Their contribution to
`‖Δρ‖₂²` is `3(ρ₀a)²K⁴/2`. The finite expansion also bounds
the rescaled perturbations in a common Sobolev ball.
[OscillationFourier.lean](Kin/OscillationFourier.lean) and
[OscillationLaplacian.lean](Kin/OscillationLaplacian.lean) prove these estimates.

The coordinatewise sinusoidal deformation carries the free Fermi sea to a
trial state of normalized density `ρ₀ J`. Each diagonal term of its bulk
kinetic energy has cell mean `1+3a²/2`. Jensen's inequality controls the
Thomas–Fermi energy from below, and the Jacobian derivative bounds the
remaining kinetic cost by a constant times `h²a²K²`. With `hK` fixed
sufficiently large, the fourth-order gradient term forces a gap of at least
`a²`. This yields the necessary exponent `s ≥ 3−θ` and rules out a uniform
little-o remainder at equality. [TransportedSea.lean](Kin/TransportedSea.lean),
[OscillationMoments.lean](Kin/OscillationMoments.lean) and
[Necessity.lean](Kin/Necessity.lean) give the proof.

For Remark 1.3 and Figure 1, the logarithmic series yields the bound
`|D(z)⁻¹ − G(z) − (104/945) z⁶| ≤ 10 z⁸` for `0 ≤ z ≤ 1/2`.
Above the Fermi threshold,
`D(z) ≥ 1/(3z²)` implies a fourth-power bound on the error. Using the
prescribed values at zero and one gives the global estimate
`|D(z)⁻¹−G(z)| ≤ 256 min(z⁶,z⁴)`. It yields the uniform quadratic-form
bound at `s = 3−θ`. A cosine probing `z = 1` gives necessity since
`D(1)⁻¹−G(1) = 22/45`. [LindhardBounds.lean](Kin/LindhardBounds.lean) and
[LinearResponse.lean](Kin/LinearResponse.lean) contain the two results.

## Analytic hypotheses

The main declarations take explicit proof arguments. To see the precise
quantifiers and constants, inspect the following declarations.

- [`PolynomialSpectralInputs`](Kin/SharpExpansion.lean) assumes uniform
  microlocal data for the physical Hamiltonians. [`WeylPreparation`](Kin/MomentumConfinement.lean)
  specifies the finite-order Weyl construction, symbol and cutoff commutator
  estimates, gapped-projection estimates, lattice-cover data and bounds on
  projected probability currents. [`FixedTimeCalculus`](Kin/PolynomialSpectrum.lean)
  supplies spectral finiteness and the variational trace identity, smooth functional calculus
  away from zero, the fixed-short-time parametrix on the regular shell,
  sixth-order coefficient bounds, and the localized packet representation with
  its one-step half-space estimate. Constructing these data for the Schrödinger
  operator remains an analytic hypothesis.
- [`TrialAnalyticInputs`](Kin/SpectralTransport.lean) states interpolation and norm estimates,
  the spectral variational principle and basis independence, elliptic kernel derivative bounds, and
  transport calculus used in Step 2. [`SymmetricTransport.Calculus`](Kin/SymmetricTransport.lean)
  specifies the periodic Poisson and flow estimates, Bloch pullback and trace
  identities, and one-sign Taylor bounds. The endpoint mass and excess,
  the mixture mismatch, and the symmetric transport cost are derived theorems.
- [`SobolevCalculus`](Kin/SobolevPreparation.lean) supplies the higher-order
  embedding into C⁸, derivative bounds and local smooth composition at a
  constant field. [`TrialCoefficients.Rules`](Kin/TrialCoefficientEstimates.lean)
  supplies smooth substitution estimates for finite families of derivatives
  on a bounded positive set. These yield the local density coefficient
  estimates used for mass matching.
- [`PressureTaylor.Calculus`](Kin/PressureTaylor.lean) supplies the vanishing
  integral of a periodic divergence and Fourier bounds
  for the derivatives of a C² field. The scalar and finite-dimensional Taylor
  estimates follow from Mathlib.
  [`GradientInputs`](Kin/Main.lean) combines these with the spectral, transport
  and periodic integration hypotheses. Its `trial_class`, `sobolev_cutoff`,
  `trial_coefficients` and `taylor` declarations are proved theorems.
  `GradientInputs.dual_expansion` combines them with the sharp pressure
  estimate to give the uniform sixth-order error for the dual energy.
- [`TransportedSea.Calculus`](Kin/TransportedSea.lean), also named
  `OscillationInputs`, supplies the Fourier-basis free Fermi projector,
  the momentum-ball mass and stress integrals, and the general unitary
  Bloch pullback and its kinetic trace formula. Proposition 1.2 derives
  the estimates for its particular deformation from these physical facts.
  Both statements about the Lindhard quadratic forms use the explicit
  multiplier and require no additional analytic input.

After `lake build`, run `lake env lean Audit.lean` to check the axiom
dependencies of the imported project declarations and
`lake env lean --run Replay.lean` to replay the compiled proofs in Lean's kernel. Inspect
`#print Kin.GradientInputs` for the mathematical assumptions of Theorem 1.1.
