module

public import Kin.SpectralPrimitives
public import Mathlib.RingTheory.Derivation.Basic

/-! # Integrating the heat coefficients on the flat torus

The analytic interface is the algebra of smooth periodic functions, its
coordinate derivations, and its boundaryless integral. Five explicit
divergences yield the two coefficient identities in Lemma 2.5. -/

@[expose] public section
noncomputable section

open scoped ContDiff

open MeasureTheory
namespace Kin

/-- Smooth real periodic functions form a real subalgebra of all fields. -/
def smoothFields : Subalgebra ℝ Field where
  carrier := {u | Smooth u}
  algebraMap_mem' := fun r => (contDiff_const : ContDiff ℝ ∞ (fun _ : Momentum => r))
  add_mem' := by
    intro f g hf hg
    exact (show ContDiff ℝ ∞ (liftField f) from hf).add (show ContDiff ℝ ∞ (liftField g) from hg)
  mul_mem' := by
    intro f g hf hg
    exact (show ContDiff ℝ ∞ (liftField f) from hf).mul (show ContDiff ℝ ∞ (liftField g) from hg)

abbrev SmoothField := ↥smoothFields

/-- Standard differential and integral calculus on the compact flat torus.
All conditions apply to arbitrary smooth test fields and scalar compositions. -/
structure PeriodicCalculus where
  D : Fin 3 → Derivation ℝ SmoothField SmoothField
  coordinate : ∀ i (v : SmoothField) x, (D i v).val x = partialD i v.val x
  commute : ∀ i j (v : SmoothField), D i (D j v) = D j (D i v)
  integrable : ∀ v : SmoothField, Integrable v.val cellMeasure
  divergence : ∀ i (v : SmoothField), cellIntegral (D i v).val = 0
  composition : ∀ (v : SmoothField) (φ : ℝ → ℝ),
    (∀ x, ContDiffAt ℝ ∞ φ (v.val x)) → Smooth (fun x => φ (v.val x))
  chain : ∀ i (f v : SmoothField) (φ : ℝ → ℝ), (∀ x, f.val x = φ (v.val x)) →
    (∀ x, DifferentiableAt ℝ φ (v.val x)) → ∀ x, (D i f).val x = deriv φ (v.val x) * (D i v).val x

def PeriodicCalculus.mean (C : PeriodicCalculus) : SmoothField →ₗ[ℝ] ℝ where
  toFun f := cellIntegral f.val
  map_add' f g := integral_add (C.integrable f) (C.integrable g)
  map_smul' c f := integral_const_mul c f.val

private def pressureDerivative (C : PeriodicCalculus) (v : SmoothField) (hv : ∀ x, 0 < v.val x)
    (j : ℕ) : SmoothField :=
  ⟨fun x => iteratedDeriv j Coeff.freePressure (v.val x),
   C.composition v _ (fun x => freePressure_smooth (hv x) _)⟩

private theorem pressure_chain (C : PeriodicCalculus) (v : SmoothField)
    (hv : ∀ x, 0 < v.val x) (j : ℕ) (i : Fin 3) :
    C.D i (pressureDerivative C v hv j) = pressureDerivative C v hv (j+1) * C.D i v := by
  apply Subtype.ext
  funext x
  rw [C.chain i (pressureDerivative C v hv j) v (iteratedDeriv j Coeff.freePressure) (fun _ => rfl)
    (fun y => (freePressure_smooth (hv y) j).differentiableAt (by simp))]
  change _ = iteratedDeriv (j+1) Coeff.freePressure (v.val x) * _
  rw [iteratedDeriv_succ]

/-- The five terms of LocalPressureInput supplied by compact-torus integration. -/
structure IntegratedPressureCoefficients (u : Field) : Prop where
  zeroth_integrable : Integrable (fun x => Coeff.freePressure (u x)) cellMeasure
  second_integrable : Integrable (localPressure₂ u) cellMeasure
  fourth_integrable : Integrable (localPressure₄ u) cellMeasure
  second_integral : cellIntegral (localPressure₂ u) = pressure₂ u
  fourth_integral : cellIntegral (localPressure₄ u) = pressure₄ u

namespace PressureMoments

variable (C : PeriodicCalculus) (v : SmoothField)
abbrev grad (i : Fin 3) := C.D i v
abbrev Hess (i j : Fin 3) := C.D i (grad C v j)
def lap := ∑ i, Hess C v i i
def grad2 := ∑ i, (grad C v i)^2
def hess2 := ∑ i, ∑ j, (Hess C v i j)^2
def gradLap := ∑ i, grad C v i * C.D i (lap C v)
def mixed := ∑ i, ∑ j, grad C v i * Hess C v i j * grad C v j

private theorem mean_divergence (H : Fin 3 → SmoothField) :
    C.mean (∑ i, C.D i (H i)) = 0 := by
  simp only [map_sum]
  exact Finset.sum_eq_zero fun i _ => C.divergence i (H i)

private theorem div_grad (p q : SmoothField) (hd : ∀ i, C.D i p = q * grad C v i) :
    C.mean (p * lap C v) = - C.mean (q * grad2 C v) := by
  have E := mean_divergence C (fun i => p * grad C v i)
  have he : (∑ i, C.D i (p * grad C v i)) = p * lap C v + q * grad2 C v := by
    simp [lap,grad2,grad,Hess,Derivation.leibniz,hd,Fin.sum_univ_succ]
    ring
  rw [he,map_add] at E
  linarith

private theorem div_weighted_lap (p q : SmoothField) (hd : ∀ i, C.D i p = q * grad C v i) :
    C.mean (p * gradLap C v) = -(C.mean (p * (lap C v)^2) + C.mean (q * grad2 C v * lap C v)) := by
  have E := mean_divergence C (fun i => p * grad C v i * lap C v)
  have he : (∑ i, C.D i (p * grad C v i * lap C v)) =
      p * gradLap C v + (p * (lap C v)^2 + q * grad2 C v * lap C v) := by
    simp [lap,grad2,gradLap,grad,Hess,Derivation.leibniz,hd,Fin.sum_univ_succ]
    ring
  rw [he,map_add,map_add] at E
  linarith

private theorem div_bilap (p q : SmoothField) (hd : ∀ i, C.D i p = q * grad C v i) :
    C.mean (p * lap C (lap C v)) = -C.mean (q * gradLap C v) := by
  have E := mean_divergence C (fun i => p * C.D i (lap C v))
  have he : (∑ i, C.D i (p * C.D i (lap C v))) =
      p * lap C (lap C v) + q * gradLap C v := by
    simp [lap,gradLap,grad,Hess,Derivation.leibniz,hd,Fin.sum_univ_succ]
    ring
  rw [he,map_add] at E
  linarith

private theorem div_gradient_square (p q : SmoothField) (hd : ∀ i, C.D i p = q * grad C v i) :
    C.mean (p * mixed C v) =
      -(C.mean (p * grad2 C v * lap C v) + C.mean (q * (grad2 C v)^2))/2 := by
  have E := mean_divergence C (fun i => p * grad2 C v * grad C v i)
  have he : (∑ i, C.D i (p * grad2 C v * grad C v i)) =
      (p * mixed C v + p * mixed C v) + (p * grad2 C v * lap C v + q * (grad2 C v)^2) := by
    simp [lap,grad2,mixed,grad,Hess,Derivation.leibniz,hd,Fin.sum_univ_succ,
      pow_two]
    ring
  rw [he,map_add,map_add,map_add] at E
  linarith

private theorem div_hessian (p q : SmoothField) (hd : ∀ i, C.D i p = q * grad C v i) :
    C.mean (p * hess2 C v) = -C.mean (p * gradLap C v) - C.mean (q * mixed C v) := by
  have E := mean_divergence C (fun i => ∑ j, p * grad C v j * Hess C v i j)
  have hcomm (i j : Fin 3) :
      C.D i (C.D i (C.D j v)) = C.D j (C.D i (C.D i v)) := by
    rw [C.commute i j v, C.commute i j (C.D i v)]
  have hterm (i j : Fin 3) : C.D i (p * grad C v j * Hess C v i j) =
      p * (Hess C v i j)^2 + p * grad C v j * C.D j (Hess C v i i) +
        q * grad C v i * Hess C v i j * grad C v j := by
    simp only [Derivation.leibniz,smul_eq_mul,hd,grad,Hess,hcomm i j]
    ring
  have he : (∑ i, C.D i (∑ j, p * grad C v j * Hess C v i j)) =
      p * hess2 C v + (p * gradLap C v + q * mixed C v) := by
    simp only [hterm,lap,hess2,gradLap,mixed,Fin.sum_univ_succ,Finset.univ_unique,
      Finset.sum_singleton,map_add]
    simp
    ring
  rw [he,map_add,map_add] at E
  linarith

@[simp] private theorem coordinateField (i : Fin 3) : (C.D i v).val = partialD i v.val := by
  funext x
  exact C.coordinate _ _ _

@[simp] private theorem evalLap : (lap C v).val = laplacian v.val := by
  funext x
  simp [lap,laplacian,Hess,grad,Fin.sum_univ_succ,coordinateField]

@[simp] private theorem evalGrad : (grad2 C v).val = gradSq v.val := by
  funext x
  simp [grad2,gradSq,grad,Fin.sum_univ_succ,coordinateField]

private def rawTwo (p : ℕ → SmoothField) :=
  (1/6:ℝ) • (p 2 * lap C v) + (1/12:ℝ) • (p 3 * grad2 C v)

private def intTwo (p : ℕ → SmoothField) :=
  (-1/12:ℝ) • (p 3 * grad2 C v)

private def rawFour (p : ℕ → SmoothField) :=
  (1/60:ℝ) • (p 3 * lap C (lap C v)) + (1/72:ℝ) • (p 4 * (lap C v)^2) +
  (1/90:ℝ) • (p 4 * hess2 C v) + (1/30:ℝ) • (p 4 * gradLap C v) +
  (1/72:ℝ) • (p 5 * grad2 C v * lap C v) + (1/60:ℝ) • (p 5 * mixed C v) +
  (1/288:ℝ) • (p 6 * (grad2 C v)^2)

private def intFour (p : ℕ → SmoothField) :=
  (1/120:ℝ) • (p 4 * (lap C v)^2) + (1/180:ℝ) • (p 5 * grad2 C v * lap C v) +
  (1/1440:ℝ) • (p 6 * (grad2 C v)^2)

private theorem reduction (p : ℕ → SmoothField)
    (dp : ∀ j i, C.D i (p j) = p (j+1) * grad C v i) :
    C.mean (rawTwo C v p) = C.mean (intTwo C v p) ∧
    C.mean (rawFour C v p) = C.mean (intFour C v p) := by
  have two := Coeff.integrated_second (div_grad C v _ _ (dp 2))
  have g := div_weighted_lap C v _ _ (dp 4)
  have b := div_bilap C v _ _ (dp 3)
  have m := div_gradient_square C v _ _ (dp 5)
  have hh := div_hessian C v _ _ (dp 4)
  have four := Coeff.integrated_fourth (B := C.mean (p 3 * lap C (lap C v)))
    (H := C.mean (p 4 * hess2 C v)) (by linarith only [b,g]) g
    (by linarith only [hh,g]) m
  simp only [rawTwo,intTwo,rawFour,intFour,map_add,map_smul,smul_eq_mul]
  constructor
  · linarith only [two]
  · linarith only [four]

end PressureMoments

open PressureMoments

theorem integratedPressureCoefficients (C : PeriodicCalculus) {u : Field}
    (hu : Smooth u) (hp : ∀ x, 0 < u x) : IntegratedPressureCoefficients u := by
  let v : SmoothField := ⟨u,hu⟩
  let p := pressureDerivative C v hp
  have hj (x : Torus) := energyJet_endpoints (hp x)
  have hp0 (x : Torus) : (p 0).val x = Coeff.freePressure (u x) := by
    simp [p,pressureDerivative,v]
  have hp2 (x : Torus) : (p 2).val x = Coeff.p2 (freeDensity (u x)) (u x) := (hj x).2.1
  have hp3 (x : Torus) : (p 3).val x = Coeff.p3 (freeDensity (u x)) (u x) := (hj x).2.2.1
  have hp4 (x : Torus) : (p 4).val x = Coeff.p4 (freeDensity (u x)) (u x) := (hj x).2.2.2.1
  have hp5 (x : Torus) : (p 5).val x = Coeff.p5 (freeDensity (u x)) (u x) := (hj x).2.2.2.2.1
  have hp6 (x : Torus) : (p 6).val x = Coeff.p6 (freeDensity (u x)) (u x) := (hj x).2.2.2.2.2.1
  have e₂ : (rawTwo C v p).val = localPressure₂ u := by
    funext x
    simp [rawTwo,localPressure₂,evalLap,evalGrad,smul_eq_mul,hp2,hp3,v]
    ring
  have e₂' : (intTwo C v p).val = fun x =>
      Coeff.pressureSecond (freeDensity (u x)) (u x) (gradSq u x) := by
    funext x
    simp [intTwo,Coeff.pressureSecond,evalGrad,smul_eq_mul,hp3,v]
    ring
  have e₄ : (rawFour C v p).val = localPressure₄ u := by
    funext x
    simp [rawFour,localPressure₄,evalLap,evalGrad,hess2,gradLap,mixed,Hess,grad,
      smul_eq_mul,hp3,hp4,hp5,hp6,Fin.sum_univ_succ,coordinateField,v]
    ring
  have e₄' : (intFour C v p).val = fun x =>
      Coeff.pressureFourth (freeDensity (u x)) (u x) (laplacian u x) (gradSq u x) := by
    funext x
    simp [intFour,Coeff.pressureFourth,evalLap,evalGrad,smul_eq_mul,hp4,hp5,hp6,v]
    ring
  obtain ⟨two,four⟩ := reduction C v p (pressure_chain C v hp)
  change cellIntegral (rawTwo C v p).val = cellIntegral (intTwo C v p).val at two
  change cellIntegral (rawFour C v p).val = cellIntegral (intFour C v p).val at four
  rw [e₂,e₂'] at two
  rw [e₄,e₄'] at four
  exact ⟨(funext hp0) ▸ C.integrable (p 0), e₂ ▸ C.integrable _, e₄ ▸ C.integrable _, two, four⟩

end Kin
