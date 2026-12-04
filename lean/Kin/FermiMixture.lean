module

public import Kin.LocalSpectralMeasure
public import Mathlib.MeasureTheory.Integral.Prod

/-! # Spectral projectors and their mass-matching mixture

The two Fermi edges and the central sea use one Bloch eigenbasis. The
variational principle at each shifted potential bounds the energy cost by
the distance to the Fermi level times the number of states in the shell. -/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal
namespace Kin.FermiMixture

abbrev Occupation := Momentum → ℕ → ℝ
abbrev BandKernel := ℕ → Momentum → ℝ≥0∞

def occupied {h : ℝ} {u : Field} (S : PressureEigenfamily h u) (a : ℝ) : Occupation :=
  fun q j => if S.eigenvalue q j < a then 1 else 0

def mix (t : ℝ) (l r : Occupation) : Occupation := fun q j => (1-t)*l q j + t*r q j

def bandSum (w : Occupation) (A : BandKernel) : ℝ≥0∞ :=
  ∫⁻ q, ∑' j, ENNReal.ofReal (w q j)*A j q ∂zoneMeasure

def densityKernel {h : ℝ} {u : Field} (S : PressureEigenfamily h u) (x : Torus) : BandKernel :=
  fun j q => ENNReal.ofReal (‖S.orbital q j x‖^2)

def kineticKernel {h : ℝ} {u : Field} (S : PressureEigenfamily h u) : BandKernel :=
  fun j q => ∑' k : Mode, ENNReal.ofReal (blochMomentumSq q k *
    ‖UnitAddTorus.mFourierCoeff (S.orbital q j) k‖^2)

theorem measurable_occupied {h : ℝ} {u : Field} (S : PressureEigenfamily h u)
    (a : ℝ) (j : ℕ) : Measurable (fun q => occupied S a q j) := by
  exact measurable_const.ite (measurableSet_lt (S.measurableEigenvalue j) measurable_const) measurable_const

theorem occupied_range {h : ℝ} {u : Field} (S : PressureEigenfamily h u) (a : ℝ)
    (q : Momentum) (j : ℕ) : occupied S a q j ∈ Icc (0:ℝ) 1 := by
  unfold occupied
  split <;> simp

private theorem measurable_densityKernel {h : ℝ} {u : Field} (S : PressureEigenfamily h u)
    (x : Torus) (j : ℕ) : Measurable (densityKernel S x j) :=
  (((S.measurableOrbital j).comp (measurable_id.prodMk measurable_const)).norm.pow_const 2).ennreal_ofReal

theorem measurable_kineticKernel {h : ℝ} {u : Field} (S : PressureEigenfamily h u)
    (j : ℕ) : Measurable (kineticKernel S j) := by
  apply Measurable.tsum
  intro k
  have hfreq : Measurable (fun q => blochMomentumSq q k) := by
    unfold blochMomentumSq
    fun_prop
  have hψ : Measurable (fun q => UnitAddTorus.mFourierCoeff (S.orbital q j) k) := by
    have H : Measurable (fun z : Momentum × Torus =>
        UnitAddTorus.mFourier (-k) z.2 • S.orbital z.1 j z.2) :=
      (((UnitAddTorus.mFourier (-k)).continuous.measurable).comp measurable_snd).smul (S.measurableOrbital j)
    let : IsProbabilityMeasure cellMeasure := cellMeasure_probability
    exact (H.stronglyMeasurable.integral_prod_right' (ν := cellMeasure)).measurable
  exact (hfreq.mul (hψ.norm.pow_const 2)).ennreal_ofReal

/-- Linearity of the count, kinetic trace, or pointwise diagonal in its occupation numbers. -/
theorem bandSum_affine (l r : Occupation) (A : BandKernel) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    (hmL : ∀ j, Measurable (fun q => l q j)) (hmR : ∀ j, Measurable (fun q => r q j))
    (hl : ∀ q j, 0 ≤ l q j) (hr : ∀ q j, 0 ≤ r q j) (hA : ∀ j, Measurable (A j)) :
    bandSum (mix t l r) A = ENNReal.ofReal (1-t)*bandSum l A + ENNReal.ofReal t*bandSum r A := by
  have H (q : Momentum) (j : ℕ) : ENNReal.ofReal (mix t l r q j) * A j q =
      ENNReal.ofReal (1-t) * (ENNReal.ofReal (l q j)*A j q) +
      ENNReal.ofReal t * (ENNReal.ofReal (r q j)*A j q) := by
    simp only [mix, ENNReal.ofReal_add (mul_nonneg (sub_nonneg.mpr ht.2) (hl q j))
      (mul_nonneg ht.1 (hr q j)), ENNReal.ofReal_mul (sub_nonneg.mpr ht.2),
      ENNReal.ofReal_mul ht.1,add_mul,mul_assoc]
  have hm (w : Occupation) (hw : ∀ j, Measurable (fun q => w q j)) :
      Measurable (fun q => ∑' j, ENNReal.ofReal (w q j)*A j q) :=
    Measurable.tsum fun j => (hw j).ennreal_ofReal.mul (hA j)
  unfold bandSum
  simp_rw [H, tsum_add, ENNReal.tsum_mul_left]
  rw [lintegral_add_left (f := fun q => ENNReal.ofReal (1-t) * ∑' j, ENNReal.ofReal (l q j)*A j q)
      (measurable_const.mul (hm l hmL)) _,
    lintegral_const_mul _ (hm l hmL), lintegral_const_mul _ (hm r hmR)]

structure Domains {h : ℝ} {u : Field} (S : PressureEigenfamily h u) : Prop where
  finite_rank : ∀ a, bandSum (occupied S a) (fun _ _ => 1) ≠ ⊤
  finite_kinetic : ∀ a, bandSum (occupied S a) (kineticKernel S) ≠ ⊤
  finite_density : ∀ a x, bandSum (occupied S a) (densityKernel S x) ≠ ⊤
  continuous_density : ∀ a, Continuous (fun x => (bandSum (occupied S a) (densityKernel S x)).toReal)

def state {h : ℝ} {u : Field} (S : PressureEigenfamily h u) (w : Occupation)
    (hm : ∀ j, Measurable (fun q => w q j)) (hw : ∀ q j, w q j ∈ Icc (0:ℝ) 1)
    (hf : bandSum w (fun _ _ => 1) ≠ ⊤) (hk : bandSum w (kineticKernel S) ≠ ⊤) : BlochState where
  orbital := S.orbital
  occupation := w
  measurableOccupation := fun j => (hm j).aemeasurable
  measurableOrbital := fun j => (S.measurableOrbital j).aestronglyMeasurable
  pauli := ae_of_all _ hw
  squareIntegrable := S.squareIntegrable
  orthonormal := S.orthonormal
  finiteMass := by simpa [BlochOrbitals.particleNumber,bandSum] using hf
  finiteKinetic := hk

def Domains.projector {h : ℝ} {u : Field} {S : PressureEigenfamily h u} (D : Domains S)
    (a : ℝ) : BlochState := state S (occupied S a) (measurable_occupied S a)
      (occupied_range S a) (D.finite_rank a) (D.finite_kinetic a)

theorem shiftedMultiplier {u : Field} {ψ : Torus → ℂ} (hu : Continuous u) (hψ : Continuous ψ)
    (a : ℝ) (k : Mode) :
    UnitAddTorus.mFourierCoeff (fun x => ((u x + a : ℝ) : ℂ)*ψ x) k =
      UnitAddTorus.mFourierCoeff (fun x => (u x : ℂ)*ψ x) k +
        a • UnitAddTorus.mFourierCoeff ψ k := by
  let : IsProbabilityMeasure cellMeasure := cellMeasure_probability
  let e := UnitAddTorus.mFourier (-k)
  change (∫ x, e x * (((u x + a : ℝ):ℂ)*ψ x) ∂cellMeasure) =
    (∫ x, e x * ((u x : ℂ)*ψ x) ∂cellMeasure) + a • (∫ x, e x*ψ x ∂cellMeasure)
  have he (x : Torus) : e x * (((u x + a : ℝ):ℂ)*ψ x) =
      e x*((u x:ℂ)*ψ x) + (a:ℂ)*(e x*ψ x) := by push_cast; ring
  simp_rw [he]
  rw [integral_add,integral_const_mul,Complex.real_smul]
  · exact (e.continuous.mul ((Complex.continuous_ofReal.comp hu).mul hψ)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact (continuous_const.mul (e.continuous.mul hψ)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

/-- A constant potential shift translates every eigenvalue and preserves all orbitals. -/
def shiftedFamily {h : ℝ} {u : Field} (S : PressureEigenfamily h u) (hu : Continuous u)
    (a : ℝ) : PressureEigenfamily h (fun x => u x+a) where
  eigenvalue := fun q j => S.eigenvalue q j - a
  orbital := S.orbital
  measurableEigenvalue := fun j => (S.measurableEigenvalue j).sub measurable_const
  measurableOrbital := S.measurableOrbital
  continuousFiber := S.continuousFiber
  squareIntegrable := S.squareIntegrable
  orthonormal := S.orthonormal
  complete := S.complete
  eigenEquation := by
    filter_upwards [S.eigenEquation,S.continuousFiber] with q H hc
    intro j k
    rw [shiftedMultiplier hu (hc j) a k,sub_add_eq_sub_sub, H,sub_smul]

/-- Compact-resolvent bounds and the spectral variational principle. Uniqueness
of the spectral projector identifies its diagonal across Bloch eigenbases. -/
structure BandFacts {h : ℝ} {u : Field} (S : PressureEigenfamily h u) : Prop extends Domains S where
  maximizes : ∀ a γ, pressureTrial h (fun x => u x + a) γ ≤
    pressureTrial h (fun x => u x + a) (toDomains.projector a)
  potential : Continuous u
  unique_density : ∀ a (T R : PressureEigenfamily h (fun x => u x+a)) x,
    spectralDensityDiagonal T x = spectralDensityDiagonal R x

namespace BandFacts

variable {h : ℝ} {u : Field} {S : PressureEigenfamily h u} (D : BandFacts S)

abbrev projector (a : ℝ) : BlochState := D.toDomains.projector a

private theorem threshold_affine (a t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (A : BandKernel)
    (hA : ∀ j, Measurable (A j)) :
    bandSum (mix t (occupied S (-a)) (occupied S a)) A =
      ENNReal.ofReal (1-t)*bandSum (occupied S (-a)) A + ENNReal.ofReal t*bandSum (occupied S a) A :=
  bandSum_affine _ _ _ _ ht (measurable_occupied S (-a)) (measurable_occupied S a)
    (fun q j => (occupied_range S (-a) q j).1) (fun q j => (occupied_range S a q j).1) hA

theorem mixed_finite (a t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (A : BandKernel)
    (hA : ∀ j, Measurable (A j)) (hf : ∀ b, bandSum (occupied S b) A ≠ ⊤) :
    bandSum (mix t (occupied S (-a)) (occupied S a)) A ≠ ⊤ := by
  rw [threshold_affine a t ht A hA]
  exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf _),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf _)⟩

include D in
def mixtureIn (a t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : BlochState := by
  apply state S (mix t (occupied S (-a)) (occupied S a))
  · intro j
    exact (measurable_const.mul (measurable_occupied S (-a) j)).add
      (measurable_const.mul (measurable_occupied S a j))
  · intro q j
    have hl := occupied_range S (-a) q j
    have hr := occupied_range S a q j
    refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hl.1) (mul_nonneg ht.1 hr.1), ?_⟩
    change (1-t)*occupied S (-a) q j + t*occupied S a q j ≤ 1
    linarith [mul_le_mul_of_nonneg_left hl.2 (sub_nonneg.mpr ht.2),mul_le_mul_of_nonneg_left hr.2 ht.1]
  · exact mixed_finite a t ht _ (fun _ => measurable_const) D.finite_rank
  · exact mixed_finite a t ht _ (measurable_kineticKernel S) D.finite_kinetic

def mixture (a t : ℝ) : BlochState := if ht : t ∈ Icc (0:ℝ) 1 then D.mixtureIn a t ht else D.projector (-a)

theorem projector_occupation (a : ℝ) (q : Momentum) (j : ℕ) :
    (D.projector a).occupation q j = occupied S a q j := rfl

theorem mixture_occupation (a t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (q : Momentum) (j : ℕ) :
    (D.mixture a t).occupation q j = mix t (occupied S (-a)) (occupied S a) q j := by
  simp [mixture,ht,mixtureIn,state]

theorem mixture_orbital (a t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    (D.mixture a t).orbital = (D.projector a).orbital := by
  rw [mixture,dite_eq_left ht]
  rfl

theorem mixture_le_upper {a : ℝ} (ha : 0 ≤ a) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (q : Momentum) (j : ℕ) :
    (D.mixture a t).occupation q j ≤ (D.projector a).occupation q j := by
  rw [D.mixture_occupation a t ht,D.projector_occupation]
  have he : occupied S (-a) q j ≤ occupied S a q j := by
    unfold occupied
    by_cases hL : S.eigenvalue q j < -a
    · have hU : S.eigenvalue q j < a := by linarith
      simp [hL,hU]
    · simp [hL,ite_nonneg]
  unfold mix
  linarith [mul_le_mul_of_nonneg_left he (sub_nonneg.mpr ht.2)]

private theorem rawDensity (γ : BlochState) (orb : γ.orbital = S.orbital)
    (hw : ∀ q j, 0 ≤ γ.occupation q j) (x : Torus) :
    stateDensity γ x = (bandSum γ.occupation (densityKernel S x)).toReal := by
  simp only [stateDensity, bandSum, densityKernel, orb, ENNReal.ofReal_mul (hw _ _)]

theorem projector_density (a : ℝ) (hh : 0 ≤ h) (x : Torus) :
    normalizedDensity h (D.projector a) x = (localSpectralMeasure S x).real (Iio a) := by
  rw [Measure.real, ← lintegral_indicator_one measurableSet_Iio,
    localSpectral_lintegral S x ((Iio a).indicator (1 : ℝ → ℝ≥0∞)) (measurable_const.indicator measurableSet_Iio),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hh _)]
  unfold normalizedDensity
  rw [rawDensity (D.projector a) rfl (fun q j => (occupied_range S a q j).1)]
  congr 2
  apply lintegral_congr
  intro q
  apply tsum_congr
  intro j
  change ENNReal.ofReal (occupied S a q j)*_ = _
  by_cases hE : S.eigenvalue q j < a <;> simp [occupied,hE,densityKernel,Set.indicator]

theorem projector_density_shift (a : ℝ) (T : PressureEigenfamily h (fun x => u x + a))
    (hh : 0 ≤ h) (x : Torus) : normalizedDensity h (D.projector a) x = spectralDensityDiagonal T x := by
  let R := shiftedFamily S D.potential a
  apply Eq.trans _ (D.unique_density a R T x)
  rw [D.projector_density a hh,Measure.real, ← lintegral_indicator_one measurableSet_Iio,
    localSpectral_lintegral S x ((Iio a).indicator (1 : ℝ → ℝ≥0∞)) (measurable_const.indicator measurableSet_Iio),
    spectralDensityDiagonal_bands]
  congr 2
  apply lintegral_congr
  intro q
  apply tsum_congr
  intro j
  change _ = if S.eigenvalue q j-a < 0 then ENNReal.ofReal (‖S.orbital q j x‖^2) else 0
  by_cases hE : S.eigenvalue q j < a <;> simp [Set.indicator,sub_neg,hE]

private theorem affine_real (a t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (A : BandKernel)
    (hA : ∀ j, Measurable (A j)) (hf : ∀ b, bandSum (occupied S b) A ≠ ⊤) :
    (bandSum (mix t (occupied S (-a)) (occupied S a)) A).toReal =
    (1-t)*(bandSum (occupied S (-a)) A).toReal + t*(bandSum (occupied S a) A).toReal := by
  rw [threshold_affine a t ht A hA, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf _))
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hf _))]
  simp [ENNReal.toReal_mul, ENNReal.toReal_ofReal ht.1, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2)]

theorem density_affine (a t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (x : Torus) :
    normalizedDensity h (D.mixture a t) x = (1-t)*normalizedDensity h (D.projector (-a)) x +
      t*normalizedDensity h (D.projector a) x := by
  have hm : (D.mixture a t).orbital = S.orbital := by simp [mixture,ht,mixtureIn,state]
  have hp q j : 0 ≤ (D.mixture a t).occupation q j := by
    rw [D.mixture_occupation a t ht]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (occupied_range S (-a) q j).1)
      (mul_nonneg ht.1 (occupied_range S a q j).1)
  have hoc : (D.mixture a t).occupation = mix t (occupied S (-a)) (occupied S a) :=
    funext fun q => funext fun j => D.mixture_occupation a t ht q j
  unfold normalizedDensity
  rw [rawDensity _ hm hp, hoc, affine_real a t ht _ (measurable_densityKernel S x) (fun b => D.finite_density b x),
    rawDensity (D.projector (-a)) rfl (fun q j => (occupied_range S (-a) q j).1),
    rawDensity (D.projector a) rfl (fun q j => (occupied_range S a q j).1)]
  change _ = (1-t)*(h^3*(bandSum (occupied S (-a)) _).toReal) + t*(h^3*(bandSum (occupied S a) _).toReal)
  ring

theorem error_affine (a t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (ρ : Field) :
    (fun x => normalizedDensity h (D.mixture a t) x - ρ x) = fun x =>
      (1-t)*(normalizedDensity h (D.projector (-a)) x - ρ x) + t*(normalizedDensity h (D.projector a) x - ρ x) := by
  funext x
  rw [D.density_affine a t ht]
  ring

theorem continuous_projector (a : ℝ) : Continuous (normalizedDensity h (D.projector a)) := by
  have he : normalizedDensity h (D.projector a) = fun x => h^3 * (bandSum (occupied S a) (densityKernel S x)).toReal := by
    funext x
    exact congrArg (h^3 * ·) (rawDensity (D.projector a) rfl (fun q j => (occupied_range S a q j).1) x)
  rw [he]
  exact continuous_const.mul (D.continuous_density a)

private theorem cell_affine (f g : Field) (hf : Continuous f) (hg : Continuous g) (a b : ℝ) :
    cellIntegral (fun x => a*f x + b*g x) = a*cellIntegral f + b*cellIntegral g := by
  let : IsProbabilityMeasure cellMeasure := cellMeasure_probability
  unfold cellIntegral
  rw [integral_add (((hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul a))
    (((hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).const_mul b)),
    integral_const_mul, integral_const_mul]

theorem mass_affine (a t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    normalizedMass h (D.mixture a t) = (1-t)*normalizedMass h (D.projector (-a)) + t*normalizedMass h (D.projector a) := by
  unfold normalizedMass
  rw [show normalizedDensity h (D.mixture a t) = _ from funext (D.density_affine a t ht)]
  exact cell_affine _ _ (D.continuous_projector (-a)) (D.continuous_projector a) _ _

private theorem kinetic_affine (a t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    stateKinetic (D.mixture a t) = (1-t)*stateKinetic (D.projector (-a)) + t*stateKinetic (D.projector a) := by
  rw [mixture,dite_eq_left ht]
  exact affine_real a t ht _ (measurable_kineticKernel S) D.finite_kinetic

theorem excess_affine (hu : Continuous u) (a t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
    excess h u (D.mixture a t) = (1-t)*excess h u (D.projector (-a)) + t*excess h u (D.projector a) := by
  have he : (fun x => u x*normalizedDensity h (D.mixture a t) x) = fun x =>
      (1-t)*(u x*normalizedDensity h (D.projector (-a)) x) + t*(u x*normalizedDensity h (D.projector a) x) := by
    funext x
    rw [D.density_affine a t ht]
    ring
  unfold excess pressureTrial
  rw [he,cell_affine (fun x => u x*normalizedDensity h (D.projector (-a)) x)
    (fun x => u x*normalizedDensity h (D.projector a) x) (hu.mul (D.continuous_projector (-a)))
    (hu.mul (D.continuous_projector a)) (1-t) t,
    D.kinetic_affine a t ht]
  ring

include D in
theorem pressure_finite : BddAbove (range (pressureTrial h u)) := by
  refine ⟨pressureTrial h u (D.projector 0), ?_⟩
  rintro _ ⟨γ,rfl⟩
  simpa using D.maximizes 0 γ

theorem pressure_eq : pressure h u = pressureTrial h u (D.projector 0) := by
  apply le_antisymm
  · apply csSup_le (Set.range_nonempty_iff_nonempty.mpr ⟨D.projector 0⟩)
    rintro _ ⟨γ,rfl⟩
    simpa using D.maximizes 0 γ
  · exact le_csSup D.pressure_finite ⟨_,rfl⟩

/-- The density of the strict negative-energy Fermi projector supports
the pressure at its potential, including when a band meets zero. -/
theorem pressure_subgradient (hu : Continuous u) {v : Field} (hv : Continuous v)
    (hfinite : BddAbove (range (pressureTrial h v))) :
    pressure h u + cellIntegral (fun x => (v x - u x) * normalizedDensity h (D.projector 0) x) ≤
      pressure h v := by
  let : IsProbabilityMeasure cellMeasure := cellMeasure_probability
  have hρ := D.continuous_projector 0
  exact pressure_subgradient_of_maximizer D.pressure_eq hfinite
    ((hu.mul hρ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    ((hv.mul hρ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

private theorem trial_shift (hu : Continuous u) (a b : ℝ) :
    pressureTrial h (fun x => u x+a) (D.projector b) = pressureTrial h u (D.projector b) + a*normalizedMass h (D.projector b) := by
  have he : (fun x => (u x + a) * normalizedDensity h (D.projector b) x) = fun x =>
      1*(u x*normalizedDensity h (D.projector b) x) + a*normalizedDensity h (D.projector b) x := by
    funext x
    ring
  unfold pressureTrial normalizedMass
  rw [he,cell_affine (fun x => u x*normalizedDensity h (D.projector b) x) _
    (hu.mul (D.continuous_projector b)) (D.continuous_projector b) 1 a]
  ring

/-- The extra energy of each occupied or vacated shell is bounded by the
threshold separation times its normalized number of states. -/
theorem excess_upper (hu : Continuous u) (a : ℝ) : excess h u (D.projector a) ≤
    a*(normalizedMass h (D.projector a) - normalizedMass h (D.projector 0)) := by
  have H := D.maximizes a (D.projector 0)
  change pressureTrial h (fun x => u x+a) (D.projector 0) ≤ pressureTrial h (fun x => u x+a) (D.projector a) at H
  rw [D.trial_shift hu, D.trial_shift hu] at H
  rw [excess, D.pressure_eq]
  linarith

theorem excess_lower (hu : Continuous u) (a : ℝ) : excess h u (D.projector (-a)) ≤
    a*(normalizedMass h (D.projector 0) - normalizedMass h (D.projector (-a))) := by
  exact (D.excess_upper hu (-a)).trans_eq (by ring)

end BandFacts
end Kin.FermiMixture
