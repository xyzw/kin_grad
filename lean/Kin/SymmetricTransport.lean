module

public import Kin.Variational
public import Kin.OrbitalKinetic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Symmetric transport on the periodic cell

The Moser map is `x ↦ x + ζ(x)`. Reflecting the displacement supplies the
second state used in the proof of Theorem 2.2 in Appendix B. The trace formula
uses the occupied Bloch orbitals and their weak covariant derivatives.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set Matrix
open scoped ENNReal BigOperators

namespace Kin.SymmetricTransport

abbrev Mat := Matrix Axis Axis ℝ
abbrev Displacement := Torus → Momentum

structure BoundedC2 (f : Field) (M : ℝ) : Prop where
  regular : ContDiff ℝ 2 (liftField f)
  value : ∀ x, |f x| ≤ M
  first : ∀ i x, |partialD i f x| ≤ M
  second : ∀ i j x, |partialD i (partialD j f) x| ≤ M

structure Regular (h : ℝ) (ρ u : Field) (γ : BlochState) (c M : ℝ) : Prop where
  density_c2 : BoundedC2 (normalizedDensity h γ) M
  target_c2 : BoundedC2 ρ M
  potential_c2 : BoundedC2 u M
  density_lower : ∀ x, c ≤ normalizedDensity h γ x
  target_lower : ∀ x, c ≤ ρ x
  kinetic_bound : ∃ G : OrbitalGradient γ, ∀ᵐ x ∂cellMeasure, G.scaledTau h x ≤ M

inductive Direction | forward | reflected
  deriving DecidableEq

def Direction.sign : Direction → ℝ | .forward => 1 | .reflected => -1

def shifted (z : Displacement) (s : Direction) (x : Torus) : Torus :=
  x + liftPoint (fun i => s.sign * z x i)

def derivative (z : Displacement) (x : Torus) : Mat :=
  fun i j => partialD j (fun y => z y i) x

def secondDerivative (z : Displacement) (x : Torus) (i j k : Axis) : ℝ :=
  partialD k (fun y => derivative z y i j) x

def size₀ (z : Displacement) (x : Torus) := ‖z x‖
def size₁ (z : Displacement) (x : Torus) := ‖(fun i j => derivative z x i j : Axis → Axis → ℝ)‖
def size₂ (z : Displacement) (x : Torus) := ‖secondDerivative z x‖

def jacobian (z : Displacement) (s : Direction) (x : Torus) : Mat :=
  1 + s.sign • derivative z x

def metric (z : Displacement) (s : Direction) (x : Torus) : Mat :=
  (jacobian z s x)⁻¹ * (jacobian z s x)⁻¹.transpose

def logGradient (z : Displacement) (s : Direction) (x : Torus) (i : Axis) : ℝ :=
  (1/2 : ℝ) * partialD i (fun y => Real.log (jacobian z s y).det) x

def drift (z : Displacement) (s : Direction) (x : Torus) : Momentum :=
  (metric z s x).mulVec (logGradient z s x)

def scalarTerm (z : Displacement) (s : Direction) (x : Torus) : ℝ :=
  ∑ i, logGradient z s x i * drift z s x i

def interpolated (m ρ : Field) (t : ℝ) (x : Torus) := (1-t)*m x + t*ρ x

def velocity (m ρ f : Field) (t : ℝ) (x : Torus) (i : Axis) :=
  partialD i f x / interpolated m ρ t x

def divergence (X : Torus → Momentum) (x : Torus) := ∑ i, partialD i (fun y => X y i) x

/-- The periodic Poisson solution and Moser flow. The material derivative is
the chain and product rules in divergence form, using mₜXₜ = ∇f. Jacobi's
formula supplies the determinant derivative independently. -/
structure MoserPath (m ρ : Field) (z : Displacement) where
  poisson : Field
  solves : ∀ x, laplacian poisson x = m x - ρ x
  displacement : ℝ → Displacement
  initial : ∀ x, shifted (displacement 0) .forward x = x
  initial_jacobian : ∀ x, (jacobian (displacement 0) .forward x).det = 1
  terminal : displacement 1 = z
  flow_rule : ∀ t ∈ Icc (0:ℝ) 1, ∀ x, HasDerivWithinAt (fun r => displacement r x)
    (velocity m ρ poisson t (shifted (displacement t) .forward x)) (Icc 0 1) t
  material_rule : ∀ t ∈ Icc (0:ℝ) 1, ∀ x,
    let y := shifted (displacement t) .forward x
    HasDerivWithinAt (fun r => interpolated m ρ r (shifted (displacement r) .forward x))
      (ρ y - m y + laplacian poisson y -
        interpolated m ρ t y * divergence (velocity m ρ poisson t) y) (Icc 0 1) t
  jacobi : ∀ t ∈ Icc (0:ℝ) 1, ∀ x,
    let y := shifted (displacement t) .forward x
    HasDerivWithinAt (fun r => (jacobian (displacement r) .forward x).det)
      (divergence (velocity m ρ poisson t) y * (jacobian (displacement t) .forward x).det)
      (Icc 0 1) t

theorem MoserPath.prescribed {m ρ z} (P : MoserPath m ρ z) (x : Torus) :
    ρ (shifted z .forward x) * (jacobian z .forward x).det = m x := by
  let conserved := fun t => interpolated m ρ t (shifted (P.displacement t) .forward x) *
    (jacobian (P.displacement t) .forward x).det
  have derivative_zero (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      HasDerivWithinAt conserved 0 (Icc 0 1) t := by
    convert (P.material_rule t ht x).mul (P.jacobi t ht x) using 1
    rw [P.solves]
    ring
  have mv := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun _ => (0:ℝ)) derivative_zero (C := 0) (by simp)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have he : conserved 1 = conserved 0 := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (by simpa using mv) (norm_nonneg _)))
  simpa [conserved,interpolated,P.initial,P.initial_jacobian,P.terminal] using he

/-- Endpoint of the periodic Moser flow. The estimates are the two Sobolev
bounds for the displacement obtained from Poisson regularity and Grönwall. -/
structure Flow (h : ℝ) (ρ : Field) (γ : BlochState) (L : ℝ) where
  z : Displacement
  c2 : ∀ i, ContDiff ℝ 2 (liftField (fun x => z x i))
  derivative_small : ∀ x, ‖(derivative z x).toEuclideanLin.toContinuousLinearMap‖ < 1/2
  onto : ∀ s, Function.Surjective (shifted z s)
  positive_det : ∀ s x, 0 < (jacobian z s x).det
  path : MoserPath (normalizedDensity h γ) ρ z
  substitution : ∀ s (f : Field), cellIntegral f = cellIntegral
    (fun x => f (shifted z s x) * (jacobian z s x).det)
  integrable_sizes : ∀ n : Field, (n = size₀ z ∨ n = size₁ z ∨ n = size₂ z) →
    Integrable (fun x => n x ^ 2) cellMeasure
  first_bound : cellIntegral (fun x => size₀ z x ^ 2) + cellIntegral (fun x => size₁ z x ^ 2) ≤
    L * densityError h ρ γ ^ 2
  second_bound : cellIntegral (fun x => size₂ z x ^ 2) ≤
    L * (densityError h ρ γ ^ 2 + gradientError h ρ γ ^ 2)

/-- The square-root Jacobian and Bloch phase are evaluated at the image
of the point, so no choice of a lift of the inverse map is needed. -/
def phase (z : Displacement) (s : Direction) (q : Momentum) (x : Torus) : ℂ :=
  Complex.exp (((-2 * Real.pi * s.sign * ∑ i, q i * z x i : ℝ) : ℂ) * Complex.I)

structure Pullback (z : Displacement) (s : Direction) (γ : BlochState) where
  state : BlochState
  occupation : state.occupation = γ.occupation
  orbital : ∀ q j x, state.orbital q j (shifted z s x) =
    phase z s q x * γ.orbital q j x / Real.sqrt (jacobian z s x).det

def kineticIntegrand {γ : BlochState} (G : OrbitalGradient γ) (h : ℝ)
    (z : Displacement) (s : Direction) (x : Torus) : ℝ :=
  (∑ i, ∑ j, G.stress h x i j * metric z s x i j) -
    2*h*(∑ i, G.current h x i * drift z s x i) +
    h^2 * normalizedDensity h γ x * scalarTerm z s x

def initialIntegrand {γ : BlochState} (G : OrbitalGradient γ) (h : ℝ) (x : Torus) : ℝ :=
  ∑ i, ∑ j, G.stress h x i j * (1 : Mat) i j

/-- Contraction of the orbital stress with the identity gives the kinetic density. -/
theorem OrbitalGradient.initialIntegrand_eq_scaledTau {γ : BlochState} (G : OrbitalGradient γ)
    (h : ℝ) : initialIntegrand G h =ᵐ[cellMeasure] G.scaledTau h := by
  filter_upwards [G.sum_stress_diag h] with x hx
  simpa [initialIntegrand, Matrix.one_apply, mul_ite] using hx

theorem OrbitalGradient.integrable_initial {γ : BlochState} (G : OrbitalGradient γ) (h : ℝ) :
    Integrable (initialIntegrand G h) cellMeasure :=
  (G.integrable_scaledTau h).congr (G.initialIntegrand_eq_scaledTau h).symm

theorem OrbitalGradient.initial_trace {γ : BlochState} (G : OrbitalGradient γ) (h : ℝ) :
    h^5 * stateKinetic γ = cellIntegral (initialIntegrand G h) :=
  (G.scaledTau_cell h).symm.trans (integral_congr_ae (G.initialIntegrand_eq_scaledTau h).symm)

/-- The individual Taylor estimates at the identity, before symmetrizing.
The same first derivative enters at the two signs. -/
structure Taylor (z : Displacement) (u : Field) (K : ℝ) : Prop where
  metric : ∀ s x i j, |SymmetricTransport.metric z s x i j -
    ((1 : Mat) i j - s.sign * (derivative z x i j + derivative z x j i))| ≤ K * size₁ z x ^ 2
  drift : ∀ s x i, |SymmetricTransport.drift z s x i -
    s.sign * ((∑ j, secondDerivative z x j j i) / 2)| ≤ K * size₁ z x * size₂ z x
  scalar : ∀ s x, scalarTerm z s x ≤ K * size₂ z x ^ 2
  potential : ∀ s x, |u (shifted z s x) -
    (u x + s.sign * ∑ i, partialD i u x * z x i)| ≤ K * size₀ z x ^ 2

/-- Primitive analytic facts used below. They concern a mass-prescribing flow,
unitary transformation of individual orbitals, the orbital chain rule,
Cauchy–Schwarz and ordinary Taylor estimates. -/
structure Calculus (c M : ℝ) where
  threshold : ℝ
  threshold_pos : 0 < threshold
  lower_pos : 0 < c
  upper_nonneg : 0 ≤ M
  L : ℝ
  L_nonneg : 0 ≤ L
  K : ℝ
  K_nonneg : 0 ≤ K
  moser : ∀ {h ρ γ}, BoundedC2 (normalizedDensity h γ) M → BoundedC2 ρ M →
    (∀ x, c ≤ normalizedDensity h γ x) → (∀ x, c ≤ ρ x) →
    densityError h ρ γ < threshold → normalizedMass h γ = cellIntegral ρ →
    Nonempty (Flow h ρ γ L)
  unitary : ∀ {h ρ γ} (F : Flow h ρ γ L) (s : Direction), Nonempty (Pullback F.z s γ)
  taylor : ∀ {h ρ γ u} (F : Flow h ρ γ L), BoundedC2 u M → Taylor F.z u K
  trace_identity : ∀ {h ρ γ} (G : OrbitalGradient γ) (F : Flow h ρ γ L) (s : Direction)
    (U : Pullback F.z s γ), h^5 * stateKinetic U.state = cellIntegral (kineticIntegrand G h F.z s)
  integrable_kinetic : ∀ {h ρ γ} (G : OrbitalGradient γ) (F : Flow h ρ γ L) s,
    Integrable (kineticIntegrand G h F.z s) cellMeasure
  integrable_potential : ∀ {h ρ γ u} (F : Flow h ρ γ L), BoundedC2 u M →
    BoundedC2 (normalizedDensity h γ) M →
    Integrable (fun x => u x * normalizedDensity h γ x) cellMeasure ∧
    ∀ s, Integrable (fun x => u (shifted F.z s x) * normalizedDensity h γ x) cellMeasure
  orbital_cs : ∀ {h γ} (G : OrbitalGradient γ), 0 < h →
    ∀ᵐ x ∂cellMeasure, (∀ i j, |G.stress h x i j| ≤ G.scaledTau h x) ∧
      (∀ i, (G.current h x i)^2 ≤ normalizedDensity h γ x * G.scaledTau h x)

theorem Calculus.moment_bounds {c M h γ} (A : Calculus c M) (G : OrbitalGradient γ)
    (hh : 0 < h) (hm : ∀ x, |normalizedDensity h γ x| ≤ M)
    (ht : ∀ᵐ x ∂cellMeasure, G.scaledTau h x ≤ M) :
    ∀ᵐ x ∂cellMeasure, (∀ i j, |G.stress h x i j| ≤ M) ∧ (∀ i, |G.current h x i| ≤ M) := by
  filter_upwards [A.orbital_cs G hh,ht] with x hx hτ
  refine ⟨fun i j => (hx.1 i j).trans hτ, fun i => ?_⟩
  have tau_nonneg := (abs_nonneg _).trans (hx.1 0 0)
  have hc := (hx.2 i).trans (mul_le_mul ((le_abs_self _).trans (hm x)) hτ tau_nonneg A.upper_nonneg)
  exact (sq_le_sq₀ (abs_nonneg _) A.upper_nonneg).mp (by rwa [sq_abs,pow_two M])

def Calculus.cost {c M : ℝ} (A : Calculus c M) : ℝ := 48 * A.K * M * A.L

theorem Calculus.cost_nonneg {c M : ℝ} (A : Calculus c M) : 0 ≤ A.cost :=
  mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) A.K_nonneg) A.upper_nonneg) A.L_nonneg

theorem Pullback.density {h ρ γ L} {F : Flow h ρ γ L} {s : Direction} (U : Pullback F.z s γ)
    (x : Torus) : normalizedDensity h U.state (shifted F.z s x) * (jacobian F.z s x).det =
      normalizedDensity h γ x := by
  let J := (jacobian F.z s x).det
  have hJ : 0 < J := F.positive_det s x
  have hw (q : Momentum) (j : ℕ) :
      ENNReal.ofReal (γ.occupation q j * ‖γ.orbital q j x‖^2) =
      ENNReal.ofReal (U.state.occupation q j * ‖U.state.orbital q j (shifted F.z s x)‖^2) *
        ENNReal.ofReal J := by
    rw [← ENNReal.ofReal_mul' hJ.le,U.occupation,U.orbital, norm_div, norm_mul,
      phase, Complex.norm_exp_ofReal_mul_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),div_pow]
    change _ = ENNReal.ofReal (_ * (_ / (Real.sqrt J)^2) * J)
    rw [Real.sq_sqrt hJ.le]
    congr 1
    field_simp
  have hz : stateDensity γ x = stateDensity U.state (shifted F.z s x) * J := by
    unfold stateDensity
    simp_rw [hw, ENNReal.tsum_mul_right]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hJ.le]
  change (h^3 * stateDensity U.state (shifted F.z s x)) * J = h^3 * stateDensity γ x
  rw [hz,mul_assoc]

theorem Pullback.potential {h ρ γ L} {F : Flow h ρ γ L} {s : Direction}
    (U : Pullback F.z s γ) (u : Field) :
    cellIntegral (fun x => u x * normalizedDensity h U.state x) =
    cellIntegral (fun x => u (shifted F.z s x) * normalizedDensity h γ x) := by
  rw [F.substitution s (fun x => u x * normalizedDensity h U.state x)]
  congr 1
  funext x
  rw [mul_assoc, U.density]

private theorem cancel_linear {p n base slope R : ℝ}
    (hp : |p - (base + slope)| ≤ R) (hn : |n - (base - slope)| ≤ R) :
    |p + n - 2*base| ≤ 2*R := by
  rw [abs_le] at *
  constructor <;> linarith

private theorem product_bound {x y A B : ℝ} (hx : |x| ≤ A) (hy : |y| ≤ B) :
    x*y ≤ A*B :=
  (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx))

private theorem sum_bound {f : Axis → ℝ} {a : ℝ} (hf : ∀ i, f i ≤ a) : ∑ i, f i ≤ 3*a := by
  calc ∑ i, f i ≤ ∑ _ : Axis, a := Finset.sum_le_sum (fun i _ => hf i)
       _ = 3*a := by simp

private theorem tensor_bound {f : Axis → Axis → ℝ} {a : ℝ} (hf : ∀ i j, f i j ≤ a) :
    ∑ i, ∑ j, f i j ≤ 9*a := by
  have he := sum_bound (fun i => sum_bound (hf i))
  linarith

def energyDensity {γ : BlochState} (G : OrbitalGradient γ) (h : ℝ) (u : Field)
    (z : Displacement) (s : Direction) (x : Torus) :=
  kineticIntegrand G h z s x - u (shifted z s x) * normalizedDensity h γ x

def initialDensity {γ : BlochState} (G : OrbitalGradient γ) (h : ℝ) (u : Field) (x : Torus) :=
  initialIntegrand G h x - u x * normalizedDensity h γ x

private theorem pointwise {h c M ρ u γ L K} (hh : 0 < h) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (R : Regular h ρ u γ c M) (hc : 0 < c) (G : OrbitalGradient γ) (F : Flow h ρ γ L)
    (T : Taylor F.z u K) (x : Torus) (hS : ∀ i j, |G.stress h x i j| ≤ M)
    (hJ : ∀ i, |G.current h x i| ≤ M) :
    energyDensity G h u F.z .forward x + energyDensity G h u F.z .reflected x -
      2 * initialDensity G h u x ≤
      (24*K*M) * ((size₀ F.z x)^2 + (size₁ F.z x)^2 + h^2*(size₂ F.z x)^2) := by
  let z := F.z
  let a := size₀ z x
  let b := size₁ z x
  let d := size₂ z x
  let m := normalizedDensity h γ x
  have hm : |m| ≤ M := R.density_c2.value x
  have hm₀ : 0 ≤ m := hc.le.trans (R.density_lower x)
  have metric_rem i j : |metric z .forward x i j + metric z .reflected x i j -
      2*(1 : Mat) i j| ≤ 2*(K*b^2) := by
    apply cancel_linear (slope := -(derivative z x i j + derivative z x j i))
    · simpa [Direction.sign, sub_eq_add_neg] using T.metric .forward x i j
    · simpa [Direction.sign] using T.metric .reflected x i j
  have drift_rem i : |drift z .forward x i + drift z .reflected x i| ≤ 2*(K*b*d) := by
    simpa using cancel_linear (base := 0) (slope := (∑ j, secondDerivative z x j j i)/2)
      (by simpa [Direction.sign] using T.drift .forward x i)
      (by simpa [Direction.sign] using T.drift .reflected x i)
  have potential_rem : |u (shifted z .forward x) + u (shifted z .reflected x) - 2*u x| ≤
      2*(K*a^2) := by
    apply cancel_linear (slope := ∑ i, partialD i u x * z x i)
    · simpa [Direction.sign] using T.potential .forward x
    · simpa [Direction.sign,sub_eq_add_neg] using T.potential .reflected x
  have sm := tensor_bound (fun i j => product_bound (hS i j) (metric_rem i j))
  have sj := sum_bound (fun i => product_bound (show |-(G.current h x i)| ≤ M by simpa using hJ i)
    (drift_rem i))
  have sc := add_le_add (T.scalar .forward x) (T.scalar .reflected x)
  have su := product_bound (show |-(u (shifted z .forward x) + u (shifted z .reflected x) - 2*u x)| ≤
    2*(K*a^2) by rw [abs_neg]; exact potential_rem) hm
  let S := ∑ i, ∑ j, G.stress h x i j * (metric z .forward x i j + metric z .reflected x i j -
    2*(1 : Mat) i j)
  let J := ∑ i, -G.current h x i * (drift z .forward x i + drift z .reflected x i)
  let C := scalarTerm z .forward x + scalarTerm z .reflected x
  let V := -(u (shifted z .forward x) + u (shifted z .reflected x) - 2*u x)*m
  have split : energyDensity G h u z .forward x + energyDensity G h u z .reflected x -
      2 * initialDensity G h u x = S + (2*h)*J + h^2*m*C + V := by
    simp only [energyDensity,initialDensity,kineticIntegrand,initialIntegrand,S,J,C,V,m,Fin.sum_univ_three]
    ring
  change S ≤ 9*(M*(2*(K*b^2))) at sm
  change J ≤ 3*(M*(2*(K*b*d))) at sj
  change C ≤ K*d^2+K*d^2 at sc
  change V ≤ 2*(K*a^2)*M at su
  have hj' := mul_le_mul_of_nonneg_left sj (by positivity : 0 ≤ 2*h)
  have hc' : h^2*m*C ≤ h^2*M*(K*d^2+K*d^2) :=
    (mul_le_mul_of_nonneg_left sc (by positivity)).trans (by
      gcongr; exact (le_abs_self _).trans hm)
  have young := mul_nonneg (show 0 ≤ 6*K*M by positivity) (sq_nonneg (b - h*d))
  have a2 := mul_nonneg (show 0 ≤ K*M by positivity) (sq_nonneg a)
  have hd2 := mul_nonneg (show 0 ≤ K*M by positivity) (sq_nonneg (h*d))
  change _ ≤ (24*K*M)*(a^2+b^2+h^2*d^2)
  rw [split]
  linarith only [sm,hj',hc',su,young,a2,hd2]

/-- Theorem 2.2's forward and reflected trial pair. The two Taylor
linearizations cancel pointwise, before the integration over the cell. -/
theorem transport_difference {h ρ u γ c M} (A : Calculus c M) (hh : 0 < h) (hh₁ : h ≤ 1)
    (R : Regular h ρ u γ c M) (he : densityError h ρ γ < A.threshold)
    (hmass : normalizedMass h γ = cellIntegral ρ) :
    ∃ corrected reflected : BlochState, normalizedDensity h corrected =ᵐ[cellMeasure] ρ ∧
      excess h u corrected + excess h u reflected - 2*excess h u γ ≤
        A.cost * transportError h ρ γ := by
  obtain ⟨F⟩ := A.moser R.density_c2 R.target_c2 R.density_lower R.target_lower he hmass
  obtain ⟨P⟩ := A.unitary F .forward
  obtain ⟨N⟩ := A.unitary F .reflected
  obtain ⟨G, hτ⟩ := R.kinetic_bound
  refine ⟨P.state, N.state, Filter.Eventually.of_forall (fun y => ?_), ?_⟩
  · obtain ⟨x, rfl⟩ := F.onto .forward y
    exact mul_right_cancel₀ (F.positive_det .forward x).ne' ((P.density x).trans (F.path.prescribed x).symm)
  obtain ⟨pot₀, pot⟩ := A.integrable_potential F R.potential_c2 R.density_c2
  have intE s : Integrable (energyDensity G h u F.z s) cellMeasure :=
    (A.integrable_kinetic G F s).sub (pot s)
  have intE₀ : Integrable (initialDensity G h u) cellMeasure := (G.integrable_initial h).sub pot₀
  have E s (U : Pullback F.z s γ) :
      excess h u U.state = pressure h u + cellIntegral (energyDensity G h u F.z s) := by
    unfold excess pressureTrial energyDensity cellIntegral
    rw [integral_sub (A.integrable_kinetic G F s) (pot s)]
    change _ - (cellIntegral _ - _) = _ + (cellIntegral _ - cellIntegral _)
    rw [U.potential u,A.trace_identity G F s U]
    ring
  have E₀ : excess h u γ = pressure h u + cellIntegral (initialDensity G h u) := by
    unfold excess pressureTrial initialDensity cellIntegral
    rw [integral_sub (G.integrable_initial h) pot₀]
    change _ - (_ - h^5 * stateKinetic γ) = _ + (cellIntegral _ - _)
    rw [G.initial_trace h]
    ring
  let kernel := fun x => energyDensity G h u F.z .forward x + energyDensity G h u F.z .reflected x -
      2 * initialDensity G h u x
  have integrate : excess h u P.state + excess h u N.state - 2*excess h u γ = cellIntegral kernel := by
    rw [E _ P,E _ N,E₀]
    unfold cellIntegral kernel
    have sum_int : Integrable (fun x => energyDensity G h u F.z .forward x +
        energyDensity G h u F.z .reflected x) cellMeasure := (intE .forward).add (intE .reflected)
    rw [integral_sub sum_int (intE₀.const_mul 2), integral_add (intE .forward) (intE .reflected),integral_const_mul]
    ring
  let Q := fun x => size₀ F.z x ^ 2 + size₁ F.z x ^ 2 + h^2 * size₂ F.z x ^ 2
  have i₀ := F.integrable_sizes (size₀ F.z) (Or.inl rfl)
  have i₁ := F.integrable_sizes (size₁ F.z) (Or.inr (Or.inl rfl))
  have i₂ := F.integrable_sizes (size₂ F.z) (Or.inr (Or.inr rfl))
  have iQ : Integrable Q cellMeasure := (i₀.add i₁).add (i₂.const_mul _)
  have kernel_bound : cellIntegral kernel ≤ (24*A.K*M) * cellIntegral Q := by
    unfold cellIntegral
    rw [← integral_const_mul]
    apply integral_mono_ae (((intE .forward).add (intE .reflected)).sub (intE₀.const_mul 2))
      (iQ.const_mul _)
    filter_upwards [A.moment_bounds G hh R.density_c2.value hτ] with x hx
    exact pointwise hh A.upper_nonneg A.K_nonneg R A.lower_pos G F (A.taylor F R.potential_c2)
      x hx.1 hx.2
  have hQ : cellIntegral Q ≤ 2*A.L * transportError h ρ γ := by
    unfold Q cellIntegral
    have size_int : Integrable (fun x => size₀ F.z x ^ 2 + size₁ F.z x ^ 2) cellMeasure := i₀.add i₁
    rw [integral_add size_int (i₂.const_mul (h^2)), integral_add i₀ i₁, integral_const_mul]
    change cellIntegral _ + cellIntegral _ + h^2 * cellIntegral _ ≤ _
    have hb := add_le_add F.first_bound (mul_le_mul_of_nonneg_left F.second_bound (sq_nonneg h))
    have h₁ : h^2 ≤ 1 := by nlinarith [mul_nonneg hh.le (sub_nonneg.mpr hh₁)]
    have absorb := mul_nonneg (sub_nonneg.mpr h₁)
      (mul_nonneg A.L_nonneg (sq_nonneg (densityError h ρ γ)))
    have tail := mul_nonneg (sq_nonneg h)
      (mul_nonneg A.L_nonneg (sq_nonneg (gradientError h ρ γ)))
    unfold transportError
    linarith only [hb,absorb,tail]
  rw [integrate]
  exact kernel_bound.trans ((mul_le_mul_of_nonneg_left hQ
    (mul_nonneg (mul_nonneg (by norm_num) A.K_nonneg) A.upper_nonneg)).trans_eq (by
      unfold Calculus.cost
      ring))

/-- The upper bound of Theorem 2.2, with a threshold and constant uniform
over the class whose lower density and upper regularity bounds are c and M. -/
theorem upper_bound {h ρ u γ c M} (A : Calculus c M) (hh : 0 < h) (hh₁ : h ≤ 1)
    (R : Regular h ρ u γ c M) (he : densityError h ρ γ < A.threshold)
    (hmass : normalizedMass h γ = cellIntegral ρ)
    (finite : BddAbove (range (pressureTrial h u))) :
    scaledKinetic h ρ ≤ dualEnergy h ρ u + 2 * excess h u γ + A.cost * transportError h ρ γ := by
  obtain ⟨P,N,hP,hE⟩ := transport_difference A hh hh₁ R he hmass
  exact (Kin.transportBounds hh finite hP hE).2

theorem uniform_upper_bound {c M} (A : Calculus c M) :
    ∃ ε > 0, ∃ C ≥ 0, ∀ {h : ℝ} {ρ u : Field} {γ : BlochState},
      0 < h → h ≤ 1 → Regular h ρ u γ c M → densityError h ρ γ < ε →
      normalizedMass h γ = cellIntegral ρ → BddAbove (range (pressureTrial h u)) →
      scaledKinetic h ρ ≤ dualEnergy h ρ u + 2 * excess h u γ + C * transportError h ρ γ :=
  ⟨A.threshold, A.threshold_pos, A.cost, A.cost_nonneg,
    fun hh hh₁ R he => upper_bound A hh hh₁ R he⟩

end Kin.SymmetricTransport
