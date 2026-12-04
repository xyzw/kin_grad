module

public import Kin.LocalSpectralMeasure
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Brownian-bridge moment coefficients through degree four

The covariance of a coordinate of the unit-time standard bridge is
G(s,t) = min(s,t) − st. Wick's rule supplies one pairing at degree two
and three at degree four. Each contracted tensor carries its own time
integral. The powers 2β and 4β² below come from the diffusion √(2β)h.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
namespace Kin.HeatCoefficients

def covariance (s t : ℝ) : ℝ := min s t - s*t

def loopWeight : ℝ := ∫ t : ℝ in 0..1, covariance t t
def edgeWeight : ℝ := ∫ t : ℝ in 0..1, ∫ s : ℝ in 0..1, covariance s t
def doubleLoop : ℝ := ∫ t : ℝ in 0..1, (covariance t t)^2
def doubleEdge : ℝ := ∫ t : ℝ in 0..1, ∫ s : ℝ in 0..1, (covariance s t)^2
def edgeWithLoop : ℝ := ∫ t : ℝ in 0..1, (∫ s : ℝ in 0..1, covariance s t) * covariance t t
def twoJoinedEdges : ℝ := ∫ t : ℝ in 0..1, (∫ s : ℝ in 0..1, covariance s t)^2

/-- The diagonal moments reduce to integrals of ordinary polynomials. -/
theorem loopWeight_eq : loopWeight = 1/6 := by
  have H (t : ℝ) : covariance t t = t-t^2 := by simp [covariance, pow_two]
  simp only [loopWeight,H]
  have hc : Continuous (fun t : ℝ => t) := continuous_id
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable ..)
    ((continuous_pow 2).intervalIntegrable ..),integral_id,integral_pow]
  norm_num

theorem doubleLoop_eq : doubleLoop = 1/30 := by
  have H (t : ℝ) : (covariance t t)^2 = t^2+t^4-2*t^3 := by simp [covariance]; ring
  have h24 : Continuous (fun t : ℝ => t^2+t^4) := by fun_prop
  have h3 : Continuous (fun t : ℝ => 2*t^3) := by fun_prop
  simp only [doubleLoop,H]
  rw [intervalIntegral.integral_sub (h24.intervalIntegrable ..) (h3.intervalIntegrable ..),
    intervalIntegral.integral_add ((continuous_pow 2).intervalIntegrable ..)
      ((continuous_pow 4).intervalIntegrable ..),intervalIntegral.integral_const_mul]
  norm_num [integral_pow]

/-- Integrate a whole row by splitting the square along its diagonal.
All powers give the same diagonal expression divided by n+1. -/
theorem row_power (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ s : ℝ in 0..1, (covariance s t)^n) = (covariance t t)^n/(n+1) := by
  have cont : Continuous (fun s => (covariance s t)^n) := by unfold covariance; fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (cont.intervalIntegrable (0:ℝ) t) (cont.intervalIntegrable t 1)]
  have left : (∫ s : ℝ in 0..t, (covariance s t)^n) =
      (∫ s : ℝ in 0..t, s^n*(1-t)^n) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    dsimp only
    rw [covariance,min_eq_left hs.2, ← mul_pow]
    ring
  have right : (∫ s : ℝ in t..1, (covariance s t)^n) =
      (∫ s : ℝ in t..1, t^n*(1-s)^n) := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.2] at hs
    dsimp only
    rw [covariance,min_eq_right hs.1, ← mul_pow]
    ring
  rw [left,right,intervalIntegral.integral_mul_const,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_left (fun s : ℝ => s^n) 1,
    integral_pow,integral_pow]
  simp only [sub_self,zero_pow (Nat.succ_ne_zero n),sub_zero,covariance,min_self]
  rw [show t-t*t = t*(1-t) by ring,mul_pow]
  simp only [pow_succ]
  ring

theorem row {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (∫ s : ℝ in 0..1, covariance s t) = covariance t t/2 := by
  convert row_power 1 ht using 1 <;> norm_num

theorem edgeWeight_eq : edgeWeight = 1/12 := by
  unfold edgeWeight
  calc _ = ∫ t : ℝ in 0..1, covariance t t/2 := intervalIntegral.integral_congr
             (by rw [uIcc_of_le zero_le_one]; exact fun t ht => row ht)
       _ = _ := by rw [intervalIntegral.integral_div,← loopWeight,loopWeight_eq]; norm_num

theorem doubleEdge_eq : doubleEdge = 1/90 := by
  unfold doubleEdge
  calc _ = ∫ t : ℝ in 0..1, (covariance t t)^2/3 := intervalIntegral.integral_congr
             (by rw [uIcc_of_le zero_le_one]; intro t ht; convert row_power 2 ht using 1; norm_num)
       _ = _ := by rw [intervalIntegral.integral_div,← doubleLoop,doubleLoop_eq]; norm_num

theorem edgeWithLoop_eq : edgeWithLoop = 1/60 := by
  unfold edgeWithLoop
  calc _ = ∫ t : ℝ in 0..1, (covariance t t)^2/2 := intervalIntegral.integral_congr
             (by rw [uIcc_of_le zero_le_one]; intro t ht; dsimp only; rw [row ht]; ring)
       _ = _ := by rw [intervalIntegral.integral_div,← doubleLoop,doubleLoop_eq]; norm_num

theorem twoJoinedEdges_eq : twoJoinedEdges = 1/120 := by
  unfold twoJoinedEdges
  calc _ = ∫ t : ℝ in 0..1, (covariance t t)^2/4 := intervalIntegral.integral_congr
             (by rw [uIcc_of_le zero_le_one]; intro t ht; dsimp only; rw [row ht]; ring)
       _ = _ := by rw [intervalIntegral.integral_div,← doubleLoop,doubleLoop_eq]; norm_num

/-- The three Wick pairings of four labeled Gaussian factors. -/
def pairings (a b c : ℝ) := a+b+c

/-- The Cauchy-product coefficients of the powers of the Taylor expansion
of the Feynman–Kac exponent in κ = √(2β) h. -/
def powerCoefficient (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, k => if k = 0 then 1 else 0
  | r+1, k => ∑ j ∈ Finset.range (k+1), f j * powerCoefficient f r (k-j)

def exponentialCoefficient (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (k+1), powerCoefficient f r k / r.factorial

def exponentJet (β X₁ X₂ X₃ X₄ : ℝ) : ℕ → ℝ
  | 1 => β*X₁
  | 2 => β*X₂/2
  | 3 => β*X₃/6
  | 4 => β*X₄/24
  | _ => 0

/-- The seven moment terms and their multiplicities before applying Wick's
rule. Partial sums through degree k suffice because the exponent has zero
constant coefficient. -/
theorem exponential_moments (β X₁ X₂ X₃ X₄ : ℝ) :
    let f := exponentJet β X₁ X₂ X₃ X₄
    exponentialCoefficient f 2 = β*X₂/2 + β^2*X₁^2/2 ∧
    exponentialCoefficient f 4 = β*X₄/24 + β^2*(X₂^2/8 + X₁*X₃/6) +
      β^3*X₁^2*X₂/4 + β^4*X₁^4/24 := by
  dsimp only
  constructor <;> norm_num [exponentialCoefficient,powerCoefficient,exponentJet,
    Finset.sum_range_succ,Nat.factorial] <;> ring

/-- Wick's delta contractions for a general fourth-order coordinate tensor.
The coefficients are the time weights for the pair partitions 12|34,
13|24, and 14|23. -/
def wickTensor (T : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (a b c : ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, T i j k l *
    ((if i=j ∧ k=l then a else 0) + (if i=k ∧ j=l then b else 0) +
     (if i=l ∧ j=k then c else 0))

theorem wickTensor_eq (T : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ) (a b c : ℝ) :
    wickTensor T a b c =
      a * (∑ i, ∑ j, T i i j j) + b * (∑ i, ∑ j, T i j i j) +
      c * (∑ i, ∑ j, T i j j i) := by
  simp [wickTensor,Fin.sum_univ_three]
  ring

/-- The two crossed pairings in X₂² give the squared Hilbert–Schmidt
norm when the Hessian is symmetric. -/
theorem hessian_pair (H : Fin 3 → Fin 3 → ℝ) (sym : ∀ i j, H i j = H j i) (a b : ℝ) :
    wickTensor (fun i j k l => H i j * H k l) a b b =
      a * (∑ i, H i i)^2 + (b+b) * ∑ i, ∑ j, (H i j)^2 := by
  rw [wickTensor_eq]
  simp only [Fin.sum_univ_three]
  rw [sym 1 0, sym 2 0, sym 2 1]
  ring

/-- Pairings of two gradients and a Hessian contribute the trace times
the squared gradient and two copies of the Hessian quadratic form. -/
theorem gradient_hessian_pair (g : Fin 3 → ℝ) (H : Fin 3 → Fin 3 → ℝ)
    (sym : ∀ i j, H i j = H j i) (a b : ℝ) :
    wickTensor (fun i j k l => g i * g j * H k l) a b b =
      a*(∑ i, (g i)^2)*(∑ j, H j j) + (b+b)* ∑ i, ∑ j, g i * H i j * g j := by
  rw [wickTensor_eq]
  simp only [Fin.sum_univ_three]
  rw [sym 1 0, sym 2 0, sym 2 1]
  ring

theorem four_gradients (g : Fin 3 → ℝ) (a : ℝ) :
    wickTensor (fun i j k l => g i*g j*g k*g l) a a a = 3*a*(∑ i, (g i)^2)^2 := by
  rw [wickTensor_eq]
  simp only [Fin.sum_univ_three]
  ring

theorem gradient_third (g : Fin 3 → ℝ) (T : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (s₁ : ∀ i j, T j i j = T i j j) (s₂ : ∀ i j, T j j i = T i j j) (a : ℝ) :
    wickTensor (fun i j k l => g i*T j k l) a a a = 3*a*∑ i, g i * ∑ j, T i j j := by
  rw [wickTensor_eq]
  simp_rw [s₁, s₂, ← Finset.mul_sum]
  ring

theorem four_derivatives (T : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ)
    (s₁ : ∀ i j, T i j i j = T i i j j) (s₂ : ∀ i j, T i j j i = T i i j j) (a : ℝ) :
    wickTensor T a a a = 3*a*∑ i, ∑ j, T i i j j := by
  rw [wickTensor_eq]
  simp_rw [s₁, s₂]
  ring

/-- The Feynman–Kac Taylor coefficient in the second derivative jet, with
β² and β³ replaced by the two indicated shell derivative weights. -/
def wickSecond (u : Field) (x : Torus) (a b : ℝ) : ℝ :=
  2 * (a / 2 * (loopWeight * laplacian u x) + b / 2 * (edgeWeight * gradSq u x))

/-- The moments occur in the order X₄, X₂², X₁X₃, X₁²X₂, X₁⁴.
The two distinct contractions for X₂² and X₁²X₂ retain their own weights. -/
def wickFourth (u : Field) (x : Torus) (a b c d : ℝ) : ℝ :=
  let l := laplacian u x
  let g := gradSq u x
  let ll := laplacian (laplacian u) x
  let hess := fun i j : Fin 3 => partialD i (partialD j u) x
  let H := ∑ i, ∑ j, (hess i j)^2
  let B := ∑ i, partialD i u x * partialD i (laplacian u) x
  let G := ∑ i, ∑ j, partialD i u x * hess i j * partialD j u x
  let x4 := pairings (doubleLoop*ll) (doubleLoop*ll) (doubleLoop*ll)
  let x22 := pairings (loopWeight^2*l^2) (doubleEdge*H) (doubleEdge*H)
  let x13 := pairings (edgeWithLoop*B) (edgeWithLoop*B) (edgeWithLoop*B)
  let x112 := pairings (edgeWeight*loopWeight*g*l) (twoJoinedEdges*G) (twoJoinedEdges*G)
  let x1111 := pairings (edgeWeight^2*g^2) (edgeWeight^2*g^2) (edgeWeight^2*g^2)
  4 * (a*x4/24 + b*(x22/8 + x13/6) + c*x112/4 + d*x1111/24)

theorem wickSecond_eq (u : Field) (x : Torus) (a b : ℝ) :
    wickSecond u x a b = heatSecond u x a b := by
  unfold wickSecond heatSecond
  rw [loopWeight_eq,edgeWeight_eq]
  ring

theorem wickFourth_eq (u : Field) (x : Torus) (a b c d : ℝ) :
    wickFourth u x a b c d = heatFourth u x a b c d := by
  unfold wickFourth heatFourth pairings
  rw [loopWeight_eq,edgeWeight_eq,doubleLoop_eq,doubleEdge_eq,edgeWithLoop_eq,twoJoinedEdges_eq]
  ring

/-- The heat-semigroup normalization corresponds to weights β^j. -/
theorem heat_polynomials (u : Field) (x : Torus) (β : ℝ) :
    wickSecond u x (β^2) (β^3) = heatSecond u x (β^2) (β^3) ∧
    wickFourth u x (β^3) (β^4) (β^5) (β^6) = heatFourth u x (β^3) (β^4) (β^5) (β^6) :=
  ⟨wickSecond_eq ..,wickFourth_eq ..⟩

def wickShell (h : ℝ) (u : Field) (x : Torus) (E : ℝ) : ℝ :=
  let d := fun n : ℕ => iteratedDeriv n Coeff.freePressure (E + u x)
  d 2 + h^2 * wickSecond u x (d 4) (d 5) + h^4 * wickFourth u x (d 5) (d 6) (d 7) (d 8)

theorem wickShell_eq (h : ℝ) (u : Field) (x : Torus) (E : ℝ) :
    wickShell h u x E = shellPolynomial h u x E := by
  simp only [wickShell,shellPolynomial,wickSecond_eq,wickFourth_eq]

end Kin.HeatCoefficients
