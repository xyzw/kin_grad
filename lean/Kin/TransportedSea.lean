module

public import Kin.OscillationProfile
public import Kin.SymmetricTransport
public import Kin.CoordinateRegularity
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # The deformed free Fermi sea

A periodic deformation acts on an orbital by composition, multiplication by
the square root of the Jacobian, and the change of Bloch phase. The trace
formula uses the stress, current and density of the input state. -/

@[expose] public section
noncomputable section

open scoped ContDiff

open MeasureTheory Set Matrix
open scoped ENNReal
namespace Kin.TransportedSea

open SymmetricTransport (OrbitalGradient)
open Oscillation (frequency jacobian density)

/-- The periodic displacement and the derivative of its lifted map. The
derivative is recorded in coordinates to match the orbital trace formula. -/
structure Deformation where
  shift : Torus → Momentum
  matrix : Torus → Matrix (Fin 3) (Fin 3) ℝ
  smooth : ∀ i, Smooth (fun x => shift x i)
  coordinate : ∀ y i j, HasDerivAt
    (fun t : ℝ => let w := y + Pi.single i t; w j + shift (liftPoint w) j)
    (matrix (liftPoint y) j i) 0
  bijective : Function.Bijective (fun y : Momentum => y + shift (liftPoint y))
  positive : ∀ x, 0 < (matrix x).det

def Deformation.map (F : Deformation) (x : Torus) := x + liftPoint (F.shift x)
def Deformation.J (F : Deformation) (x : Torus) := (F.matrix x).det

def Deformation.phase (F : Deformation) (q : Momentum) (x : Torus) : ℂ :=
  Complex.exp (((2 * Real.pi * ∑ i, q i * F.shift x i : ℝ) : ℂ) * Complex.I)

/-- The output carries the same occupation of every Bloch orbital. -/
structure Pullback (F : Deformation) (γ : BlochState) where
  state : BlochState
  occupation : state.occupation = γ.occupation
  orbital : ∀ q j x, state.orbital q j x =
    (Real.sqrt (F.J x) : ℂ) * F.phase q x * γ.orbital q j (F.map x)

def waveNumber (q : Momentum) (k : Mode) (i : Fin 3) := 2 * Real.pi * ((k i : ℝ)+q i)

def filling (h r : ℝ) (q : Momentum) (k : Mode) : ℝ :=
  if h^2 * blochMomentumSq q k < Coeff.fermiPotential r then 1 else 0

/-- The diagonalization of the free projector in the usual Fourier basis. -/
structure Sea (h r : ℝ) where
  state : BlochState
  G : OrbitalGradient state
  index : ℕ ≃ Mode
  filled : ∀ q j, state.occupation q j = filling h r q (index j)
  plane : ∀ q j x, state.orbital q j x = UnitAddTorus.mFourier (index j) x
  grad : ∀ q j i x, G.component q j i x =
    (waveNumber q (index j) i : ℂ) * Complex.I * state.orbital q j x

/-- Background results for the free gas and arbitrary smooth orientation
preserving periodic maps. The mass and moment formulas are Fermi ball
integrals on the undistorted momentum lattice. -/
structure Calculus : Prop where
  sea : ∀ {h r : ℝ}, 0 < h → 0 < r → Nonempty (Sea h r)
  mass : ∀ {h r : ℝ}, 0 < h → 0 < r → ∀ e : ℕ ≃ Mode,
    h^3 * (∫⁻ q, ∑' j, ENNReal.ofReal (filling h r q (e j)) ∂zoneMeasure).toReal = r
  moment : ∀ {h r : ℝ}, 0 < h → 0 < r → ∀ (e : ℕ ≃ Mode) (i j : Fin 3),
    h^5 * (∫ q, ∑' n, filling h r q (e n) * (waveNumber q (e n) i * waveNumber q (e n) j)
      ∂zoneMeasure) = if i=j then Coeff.tf r / 3 else 0
  unitary : ∀ (F : Deformation) (γ : BlochState), Nonempty (Pullback F γ)
  trace_rule : ∀ {h : ℝ} (F : Deformation) {γ : BlochState} (G : OrbitalGradient γ)
    (U : Pullback F γ), h^5 * stateKinetic U.state =
    cellIntegral (fun x => F.J x * ∑ i, ∑ j, ∑ k,
      F.matrix x j i * F.matrix x k i * G.stress h (F.map x) j k) +
    2*h * cellIntegral (fun x => Real.sqrt (F.J x) * ∑ i, ∑ j,
      partialD i (fun y => Real.sqrt (F.J y)) x * F.matrix x j i * G.current h (F.map x) j) +
    h^2 * cellIntegral (fun x => gradSq (fun y => Real.sqrt (F.J y)) x * normalizedDensity h γ (F.map x))

private theorem norm_plane (k : Mode) (x : Torus) : ‖UnitAddTorus.mFourier k x‖ = 1 := by
  simp [UnitAddTorus.mFourier,fourier_apply,Circle.norm_coe]

theorem Sea.density {h r} (A : Calculus) (hh : 0 < h) (hr : 0 < r) (S : Sea h r) (x : Torus) :
    normalizedDensity h S.state x = r := by
  unfold normalizedDensity stateDensity
  simp only [S.plane,norm_plane,one_pow,mul_one,S.filled]
  exact A.mass hh hr S.index

private theorem norm_id {v : ℂ} (hv : ‖v‖ = 1) : star v * v = 1 := by
  change (starRingEnd ℂ) v * v = 1
  simpa [hv] using Complex.conj_mul' v

private theorem current_plane {v : ℂ} (hv : ‖v‖ = 1) (b : ℝ) :
    (star v * ((b : ℂ)*Complex.I*v)).re = 0 := by
  rw [show star v * ((b : ℂ)*Complex.I*v) = ((b : ℂ)*Complex.I)*(star v*v) by ring,
    norm_id hv,mul_one]
  simp

private theorem stress_plane {v : ℂ} (hv : ‖v‖ = 1) (b d : ℝ) :
    (star ((b : ℂ)*Complex.I*v) * ((d : ℂ)*Complex.I*v)).re = b*d := by
  change ((starRingEnd ℂ) ((b : ℂ)*Complex.I*v) * ((d : ℂ)*Complex.I*v)).re = b*d
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
  rw [show (b : ℂ) * (-Complex.I) * (starRingEnd ℂ) v * ((d : ℂ)*Complex.I*v) =
      ((b : ℂ)*(d : ℂ)) * (-(Complex.I*Complex.I)) * ((starRingEnd ℂ) v*v) by ring,
    show (starRingEnd ℂ) v * v = 1 from norm_id hv,Complex.I_mul_I]
  simp

theorem Sea.current {h r} (S : Sea h r) (x : Torus) (i : Fin 3) : S.G.current h x i = 0 := by
  unfold OrbitalGradient.current
  simp only [S.grad,S.plane,current_plane (norm_plane _ _),mul_zero,tsum_zero,integral_zero,mul_zero]

theorem Sea.stress {h r} (A : Calculus) (hh : 0 < h) (hr : 0 < r) (S : Sea h r)
    (x : Torus) (i j : Fin 3) : S.G.stress h x i j = if i=j then Coeff.tf r/3 else 0 := by
  unfold OrbitalGradient.stress
  simp only [S.grad,S.plane,stress_plane (norm_plane _ _),S.filled]
  exact A.moment hh hr S.index i j

theorem Pullback.density {F : Deformation} {γ : BlochState} (U : Pullback F γ) (h : ℝ)
    (x : Torus) : normalizedDensity h U.state x = F.J x * normalizedDensity h γ (F.map x) := by
  have hJ : 0 ≤ F.J x := (F.positive x).le
  have hw (q : Momentum) (j : ℕ) :
      ENNReal.ofReal (U.state.occupation q j * ‖U.state.orbital q j x‖^2) =
      ENNReal.ofReal (γ.occupation q j * ‖γ.orbital q j (F.map x)‖^2) * ENNReal.ofReal (F.J x) := by
    rw [← ENNReal.ofReal_mul' hJ,U.occupation,U.orbital,norm_mul,norm_mul,
      Deformation.phase,Complex.norm_exp_ofReal_mul_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _),mul_pow,Real.sq_sqrt hJ]
    congr 1; ring
  unfold normalizedDensity stateDensity
  simp_rw [hw,ENNReal.tsum_mul_right]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, ENNReal.toReal_mul,ENNReal.toReal_ofReal hJ]
  ring

def coordinate (n : ℕ) (a t : ℝ) := t + a / frequency n * Real.sin (frequency n*t)

def displacement (n : ℕ) (a : ℝ) (x : Torus) (i : Fin 3) :=
  a / frequency n * (fourier (n+1 : ℤ) (x i)).im

def factor (n : ℕ) (a : ℝ) (x : Torus) (i : Fin 3) :=
  1 + a * (fourier (n+1 : ℤ) (x i)).re

private theorem character (n : ℕ) (t : ℝ) : fourier (n+1 : ℤ) (t : UnitAddCircle) =
    Complex.exp (((frequency n*t : ℝ) : ℂ)*Complex.I) := by
  rw [fourier_coe_apply]
  congr 1
  simp [frequency]
  ring

private theorem coordinate_lift (n : ℕ) (a : ℝ) (y : Momentum) (i : Fin 3) :
    y i + displacement n a (liftPoint y) i = coordinate n a (y i) := by
  simp only [displacement,liftPoint,coordinate, character,Complex.exp_ofReal_mul_I_im]

private theorem coordinate_derivative (n : ℕ) (a t : ℝ) :
    HasDerivAt (coordinate n a) (1+a*Real.cos (frequency n*t)) t := by
  have H := (hasDerivAt_id t).add
    ((((hasDerivAt_id t).const_mul (frequency n)).sin).const_mul (a/frequency n))
  have e : 1 + a / frequency n * (Real.cos (frequency n*t) * (frequency n*1)) =
      1+a*Real.cos (frequency n*t) := by
    field_simp [(Oscillation.frequency_pos n).ne']
  rw [← e]
  exact H

private theorem coordinate_bijective (n : ℕ) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2) :
    Function.Bijective (coordinate n a) := by
  have hm : StrictMono (coordinate n a) := strictMono_of_deriv_pos fun t => by
    rw [(coordinate_derivative n a t).deriv]
    have hc := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (frequency n*t)) ha
    linarith
  refine ⟨hm.injective,?_⟩
  have pos : 0 ≤ a/frequency n := div_nonneg ha (Oscillation.frequency_pos n).le
  have bounded (t : ℝ) : -(a/frequency n) ≤ a/frequency n * Real.sin (frequency n*t) ∧
      a/frequency n * Real.sin (frequency n*t) ≤ a/frequency n := by
    constructor
    · simpa using mul_le_mul_of_nonneg_left (Real.neg_one_le_sin (frequency n*t)) pos
    · simpa using mul_le_mul_of_nonneg_left (Real.sin_le_one (frequency n*t)) pos
  intro b
  apply intermediate_value_univ (b-a/frequency n) (b+a/frequency n)
    (show Continuous (coordinate n a) from continuous_iff_continuousAt.mpr fun t =>
      (coordinate_derivative n a t).continuousAt)
  constructor <;> unfold coordinate
  · linarith [(bounded (b-a/frequency n)).2]
  · linarith [(bounded (b+a/frequency n)).1]

/-- The diagonal lift has positive derivative in all three coordinate
directions. Strict monotonicity and the bounded displacement prove bijectivity. -/
def deformation (n : ℕ) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2) : Deformation where
  shift := displacement n a
  matrix x := Matrix.diagonal (factor n a x)
  smooth i := by
    change ContDiff ℝ ∞ (fun y : Momentum => a/frequency n*(fourier (n+1 : ℤ) ((y i : ℝ) : UnitAddCircle)).im)
    simp_rw [character,Complex.exp_ofReal_mul_I_im]
    fun_prop
  coordinate y i j := by
    simp only [coordinate_lift]
    by_cases h : j=i
    · subst j
      simp only [Pi.add_apply,Pi.single_eq_same,Matrix.diagonal_apply_eq,factor,liftPoint,
        character,Complex.exp_ofReal_mul_I_re]
      simpa [Function.comp_def] using (coordinate_derivative n a (y i)).comp_of_eq 0
        ((hasDerivAt_id (0:ℝ)).const_add (y i)) (by simp)
    · simp [Pi.add_apply,Pi.single_eq_of_ne h,Matrix.diagonal_apply_ne _ h,hasDerivAt_const]
  bijective := by
    have H : (fun y : Momentum => y + displacement n a (liftPoint y)) =
        (fun y i => coordinate n a (y i)) := funext fun y => funext (coordinate_lift n a y)
    rw [H]
    constructor
    · intro y z h
      exact funext fun i => (coordinate_bijective n ha ha').1 (congrFun h i)
    · intro z
      choose y hy using fun i => (coordinate_bijective n ha ha').2 (z i)
      exact ⟨y,funext hy⟩
  positive x := by
    rw [Matrix.det_diagonal]
    apply Finset.prod_pos
    intro i _
    have c := Complex.abs_re_le_norm (fourier (n+1 : ℤ) (x i))
    have hn : ‖fourier (n+1 : ℤ) (x i)‖ = 1 := by rw [fourier_apply,Circle.norm_coe]
    rw [hn] at c
    have h := mul_le_mul_of_nonneg_left (abs_le.mp c).1 ha
    change 0 < 1+a*_
    linarith

theorem deformation_J (n : ℕ) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1/2) :
    (deformation n ha ha').J = jacobian n a := funext fun _ => Matrix.det_diagonal

/-- The shift is a function on the torus, so the lifted deformation commutes
with translations by every lattice vector. -/
theorem Deformation.translation (F : Deformation) (y : Momentum) (k : Mode) :
    let lattice : Momentum := fun i => k i
    (y+lattice) + F.shift (liftPoint (y+lattice)) = (y + F.shift (liftPoint y)) + lattice := by
  dsimp only
  have hpoint : liftPoint (y + fun i => (k i : ℝ)) = liftPoint y := by
    funext i
    change (((y i + (k i : ℝ)) : ℝ) : UnitAddCircle) = _
    rw [AddCircle.coe_add,show ((k i : ℝ) : UnitAddCircle) = 0 by
      rw [show (k i : ℝ) = k i • (1:ℝ) by simp, AddCircle.coe_zsmul,AddCircle.coe_period,zsmul_zero],add_zero]
    rfl
  rw [hpoint]
  abel

private theorem diagonal_stress (v : Fin 3 → ℝ) (t : ℝ) :
    (∑ i, ∑ j, ∑ k, Matrix.diagonal v j i * Matrix.diagonal v k i *
      (if j=k then t/3 else 0)) = (∑ i, v i^2)*t/3 := by
  simp [Fin.sum_univ_three,Matrix.diagonal_apply]
  ring

/-- The state obtained by composing the free plane waves with the
sinusoidal lift and multiplying each orbital by the square-root Jacobian. -/
theorem trial_state (A : Calculus) {ρ₀ a h : ℝ} (hρ₀ : 0 < ρ₀) (n : ℕ)
    (ha : 0 ≤ a) (ha' : a ≤ 1/2) (hh : 0 < h) :
    ∃ γ : BlochState, normalizedDensity h γ = density ρ₀ n a ∧
      h^5 * stateKinetic γ =
        Coeff.tf ρ₀ * cellIntegral (fun x => jacobian n a x/3 *
          ∑ i, (1+a*(fourier (n+1 : ℤ) (x i)).re)^2) +
        (h^2 * ρ₀/4) * cellIntegral (fun x => gradSq (jacobian n a) x/jacobian n a x) := by
  obtain ⟨S⟩ := A.sea hh hρ₀
  let F := deformation n ha ha'
  obtain ⟨U⟩ := A.unitary F S.state
  have det : F.J = jacobian n a := deformation_J n ha ha'
  refine ⟨U.state,funext (fun x => ?_),?_⟩
  · rw [U.density,S.density A hh hρ₀,det]
    exact mul_comm ..
  have hj : ∀ x, 0 < jacobian n a x := fun x => det ▸ F.positive x
  have hpart : HasPartials (jacobian n a) :=
    DensityMatching.regular_hasPartials ((Oscillation.jacobian_smooth n a).of_le (by simp))
  have bulk : (fun x => F.J x * ∑ i, ∑ j, ∑ k,
      F.matrix x j i * F.matrix x k i * S.G.stress h (F.map x) j k) =
      fun x => Coeff.tf ρ₀ * (jacobian n a x/3 * ∑ i, (factor n a x i)^2) := by
    funext x
    simp only [Sea.stress A hh hρ₀, det]
    change jacobian n a x * (∑ i, ∑ j, ∑ k, Matrix.diagonal (factor n a x) j i *
      Matrix.diagonal (factor n a x) k i * (if j=k then Coeff.tf ρ₀ / 3 else 0)) = _
    rw [diagonal_stress]
    ring
  have edge : (fun x => gradSq (fun y => Real.sqrt (F.J y)) x * normalizedDensity h S.state (F.map x)) =
      (fun x => (ρ₀/4) * (gradSq (jacobian n a) x / jacobian n a x)) := by
    funext x
    rw [det,gradSq_sqrt hj hpart,S.density A hh hρ₀]
    ring
  rw [A.trace_rule F S.G U,bulk,edge]
  simp only [Sea.current,mul_zero,Finset.sum_const_zero]
  unfold cellIntegral
  rw [integral_const_mul,integral_const_mul]
  simp only [integral_zero,mul_zero,add_zero]
  unfold factor
  ring

theorem raw_bound (A : Calculus) {ρ₀ a h : ℝ} (hρ₀ : 0 < ρ₀) (n : ℕ)
    (ha : 0 ≤ a) (ha' : a ≤ 1/2) (hh : 0 < h) :
    scaledKinetic h (density ρ₀ n a) ≤
      Coeff.tf ρ₀ * cellIntegral (fun x => jacobian n a x/3 *
        ∑ i, (1+a*(fourier (n+1 : ℤ) (x i)).re)^2) +
      (h^2 * ρ₀/4) * cellIntegral (fun x => gradSq (jacobian n a) x/jacobian n a x) := by
  obtain ⟨γ,hγ,he⟩ := trial_state A hρ₀ n ha ha' hh
  exact (scaledKinetic_le_state hh γ (Filter.EventuallyEq.of_eq hγ)).trans_eq he

/-- At constant density the Thomas–Fermi energy is exact. The physical
input for the lower bound is the free grand-canonical variational bound
at the single constant Fermi energy. Integrating the three diagonal
stress components gives the kinetic energy of the free sea itself. -/
theorem constant_density (A : Calculus) {r : ℝ} (hr : 0 < r)
    (free_bound : ∀ γ : BlochState, pressureTrial 1 (fun _ => Coeff.fermiPotential r) γ ≤
      Coeff.freePressure (Coeff.fermiPotential r)) :
    kineticEnergy (fun _ => r) = thomasFermi (fun _ => r) := by
  have cell_const (c : ℝ) : cellIntegral (fun _ => c) = c := by
    simp [cellIntegral, cellMeasure]
  have tf : thomasFermi (fun _ => r) = Coeff.tf r := cell_const _
  rw [tf]
  obtain ⟨S⟩ := A.sea (h := 1) zero_lt_one hr
  have feasible : stateDensity S.state = fun _ => r := by
    funext x
    simpa [normalizedDensity] using S.density A zero_lt_one hr x
  apply le_antisymm
  · have trace : stateKinetic S.state = Coeff.tf r := calc
      _ = cellIntegral (S.G.scaledTau 1) := by simpa using (S.G.scaledTau_cell 1).symm
      _ = cellIntegral (fun _ => Coeff.tf r) := by
        apply integral_congr_ae
        filter_upwards [S.G.sum_stress_diag 1] with x hx
        rw [← hx]
        simp [S.stress A zero_lt_one hr]
        ring
      _ = _ := cell_const _
    have upper := scaledKinetic_le_state (h := 1) zero_lt_one S.state
      (ρ := fun _ => r) (Filter.EventuallyEq.of_eq (funext (S.density A zero_lt_one hr)))
    simpa [scaledKinetic, trace] using upper
  · apply le_csInf
    · exact ⟨_, S.state, Filter.EventuallyEq.of_eq feasible, rfl⟩
    rintro e ⟨γ, density_eq, rfl⟩
    have pair : cellIntegral (fun x => Coeff.fermiPotential r * normalizedDensity 1 γ x) =
        Coeff.fermiPotential r * r := by
      rw [← cell_const (Coeff.fermiPotential r * r)]
      apply integral_congr_ae
      filter_upwards [density_eq] with x hx
      simp [normalizedDensity, hx]
    have bound := free_bound γ
    change cellIntegral _ - 1^5 * stateKinetic γ ≤ _ at bound
    rw [pair] at bound
    rw [← Coeff.legendreZero_eq hr]
    unfold Coeff.legendreZero
    linarith

end Kin.TransportedSea
