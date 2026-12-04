module

public import Kin.CoordinateRegularity
public import Kin.DualExpansion
public import Kin.SymmetricTransport
public import Kin.SpectralPrimitives
public import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Order.Pi
import Mathlib.Tactic.FunProp

/-! # Taylor expansion of the integrated pressure on bounded positive sets

The variables of a local integrand are the value, the three first derivatives
and the Laplacian. This suffices for both integrated pressure coefficients.
-/

@[expose] public section
noncomputable section

open scoped ContDiff

open MeasureTheory Set
namespace Kin.PressureTaylor
open SymmetricTransport (BoundedC2)

abbrev Jet := ℝ × (Momentum × ℝ)
def jet (u : Field) (x : Torus) : Jet := (u x, (fun i => partialD i u x, laplacian u x))
def box (c M : ℝ) : Set Jet := {z | c ≤ z.1 ∧ |z.1| ≤ M ∧ (∀ i, |z.2.1 i| ≤ M) ∧ |z.2.2| ≤ 3*M}
def p (j : ℕ) := iteratedDeriv j Coeff.freePressure
def grad2 (z : Jet) := ∑ i, (z.2.1 i)^2
def second (z : Jet) := -(p 3 z.1 * grad2 z / 12)
def fourth (z : Jet) := p 4 z.1 * z.2.2^2 / 120 + p 5 z.1 * grad2 z * z.2.2 / 180 +
  p 6 z.1 * (grad2 z)^2 / 1440

def line (a b : Jet) (t : ℝ) : Jet :=
  (a.1 + t*(b.1-a.1), (fun i => a.2.1 i + t*(b.2.1 i - a.2.1 i), a.2.2 + t*(b.2.2-a.2.2)))

/-- The periodic divergence identity and Fourier H² control of the local jet. -/
structure Calculus where
  divergence : ∀ (i : Fin 3) (f : Field), Continuous f → Continuous (partialD i f) →
    (∀ x : Torus, DifferentiableAt ℝ (fun t : ℝ => f (x + Pi.single i (t : UnitAddCircle))) 0) →
    cellIntegral (partialD i f) = 0
  fourier : ∃ S ≥ 0, ∀ {v : Field}, ContDiff ℝ 2 (liftField v) →
    cellIntegral (fun x => ‖jet v x‖) ≤ S*h2Size v ∧
    cellIntegral (fun x => ‖jet v x‖^2) ≤ S*h2Size v^2

/-- A periodic lift is continuous precisely when its field on the torus is. -/
theorem continuous_lift_iff {f : Field} : Continuous (liftField f) ↔ Continuous f := by
  have quotient : IsOpenQuotientMap liftPoint :=
    IsOpenQuotientMap.piMap (f := fun (_ : Fin 3) (t : ℝ) => (t : UnitAddCircle))
      (fun _ => QuotientAddGroup.isOpenQuotientMap_mk)
  exact quotient.isQuotientMap.continuous_iff.symm

theorem Calculus.regular (_ : Calculus) {f : Field} (hf : ContDiff ℝ 2 (liftField f)) :
    Continuous f ∧ (∀ i, Continuous (partialD i f)) ∧
    (∀ i, Continuous (partialD i (partialD i f))) ∧ HasSecondPartials f := by
  have first (i : Fin 3) := DensityMatching.regular_partialD (n := 1) hf i
  exact ⟨continuous_lift_iff.mp hf.continuous,
    fun i => continuous_lift_iff.mp (first i).continuous,
    fun i => continuous_lift_iff.mp (DensityMatching.regular_partialD (n := 0) (first i) i).continuous,
    DensityMatching.regular_hasSecondPartials hf⟩

private def rectangle (c M : ℝ) : Set Jet :=
  Icc (c, (fun _ => -M, -(3*M))) (M, (fun _ => M, 3*M))
private theorem in_rectangle {c M} {z : Jet} (h : z ∈ box c M) : z ∈ rectangle c M :=
  ⟨⟨h.1,fun i => (abs_le.mp (h.2.2.1 i)).1,(abs_le.mp h.2.2.2).1⟩,
   ⟨(le_abs_self _).trans h.2.1,fun i => (abs_le.mp (h.2.2.1 i)).2,(abs_le.mp h.2.2.2).2⟩⟩

private theorem rectangle_lip {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : Jet → Y) {c M : ℝ} (hc : 0 < c) (hf : ∀ z : Jet, 0 < z.1 → ContDiffAt ℝ ∞ F z) :
    ∃ B ≥ 0, ∀ a ∈ rectangle c M, ∀ b ∈ rectangle c M, ‖F b-F a‖ ≤ B*‖b-a‖ := by
  have sm (z : Jet) (hz : z ∈ rectangle c M) := hf z (hc.trans_le hz.1.1)
  have cont : ContinuousOn (fderiv ℝ F) (rectangle c M) := fun z hz =>
    ((sm z hz).continuousAt_fderiv (by simp)).continuousWithinAt
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn cont
  refine ⟨|B|,abs_nonneg _,fun a ha b hb => ?_⟩
  exact (convex_Icc _ _).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (fun z hz => (sm z hz).differentiableAt (by simp)) (fun z hz => (hB z hz).trans (le_abs_self _)) ha hb

private theorem segment_deriv (F : Jet → ℝ) (a b : Jet) (hf : DifferentiableAt ℝ F a) :
    deriv (fun t => F (line a b t)) 0 = (fderiv ℝ F a) (b-a) := by
  have hl : HasDerivAt (fun t : ℝ => a+t • (b-a)) (b-a) 0 := by
    simpa using (((hasDerivAt_id (0:ℝ)).smul_const (b-a)).const_add a)
  have H := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  exact H.deriv

theorem finiteJetTaylor (F : Jet → ℝ) {c M : ℝ} (hc : 0 < c)
    (hf : ∀ z : Jet, 0 < z.1 → ContDiffAt ℝ ∞ F z) :
    ∃ B ≥ 0, ∀ a ∈ box c M, ∀ b ∈ box c M,
      |F b-F a-deriv (fun t => F (line a b t)) 0| ≤ B*‖b-a‖^2 := by
  obtain ⟨B,hB,hL⟩ := rectangle_lip (fderiv ℝ F) (M := M) hc
    (fun z hz => (hf z hz).fderiv_right (by simp))
  refine ⟨B,hB,?_⟩
  intro a ha b hb
  have hs : segment ℝ a b ⊆ rectangle c M := (convex_Icc _ _).segment_subset (in_rectangle ha) (in_rectangle hb)
  have bound (z : Jet) (hz : z ∈ segment ℝ a b) :
      ‖fderiv ℝ F z - fderiv ℝ F a‖ ≤ B*‖b-a‖ :=
    (hL a (in_rectangle ha) z (hs hz)).trans
      (mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_segment hz) hB)
  have diff (z : Jet) (hz : z ∈ segment ℝ a b) := (hf z (hc.trans_le (hs hz).1.1)).differentiableAt (by simp)
  rw [segment_deriv _ _ _ ((hf a (hc.trans_le ha.1)).differentiableAt (by simp)),pow_two,← mul_assoc]
  exact (convex_segment a b).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ) diff bound
    (left_mem_segment ..) (right_mem_segment ..)

theorem finiteJetLipschitz (F : Jet → ℝ) {c M : ℝ} (hc : 0 < c)
    (hf : ∀ z : Jet, 0 < z.1 → ContDiffAt ℝ ∞ F z) :
    ∃ B ≥ 0, ∀ a ∈ box c M, ∀ b ∈ box c M, |F b-F a| ≤ B*‖b-a‖ := by
  obtain ⟨B,hB,H⟩ := rectangle_lip F (M := M) hc hf
  exact ⟨B,hB,fun a ha b hb => H a (in_rectangle ha) b (in_rectangle hb)⟩

private theorem p_smooth {z : ℝ} (hz : 0 < z) (j : ℕ) : ContDiffAt ℝ ∞ (p j) z :=
  freePressure_smooth hz j

private theorem p_deriv {z : ℝ} (hz : 0 < z) (j : ℕ) : HasDerivAt (p j) (p (j+1) z) z := by
  change HasDerivAt (p j) (iteratedDeriv (j+1) Coeff.freePressure z) z
  rw [iteratedDeriv_succ]
  exact ((p_smooth hz j).differentiableAt (by simp)).hasDerivAt

private theorem grad_smooth (z : Jet) : ContDiffAt ℝ ∞ grad2 z := by
  have P (i : Fin 3) : ContDiffAt ℝ ∞ (fun w : Jet => (w.2.1 i)^2) z := by fun_prop
  unfold grad2
  simp only [Fin.sum_univ_three]
  exact ((P 0).add (P 1)).add (P 2)

private theorem second_smooth (z : Jet) (hz : 0 < z.1) : ContDiffAt ℝ ∞ second z := by
  have H : ContDiffAt ℝ ∞ (fun w : Jet => p 3 w.1) z := (p_smooth hz 3).comp z contDiffAt_fst
  exact ((H.mul (grad_smooth z)).div_const _).neg

private theorem fourth_smooth (z : Jet) (hz : 0 < z.1) : ContDiffAt ℝ ∞ fourth z := by
  have H (j : ℕ) : ContDiffAt ℝ ∞ (fun w : Jet => p j w.1) z := (p_smooth hz j).comp z contDiffAt_fst
  have lap : ContDiffAt ℝ ∞ (fun w : Jet => w.2.2) z := by fun_prop
  have G := grad_smooth z
  exact ((((H 4).mul (lap.pow 2)).div_const _).add ((((H 5).mul G).mul lap).div_const _)).add
    (((H 6).mul (G.pow 2)).div_const _)

private theorem jet_cont (A : Calculus) {f : Field} (hf : ContDiff ℝ 2 (liftField f)) :
    Continuous (jet f) := by
  obtain ⟨cf,cg,ch,_⟩ := A.regular hf
  exact cf.prodMk ((continuous_pi cg).prodMk (continuous_finsetSum _ (fun i _ => ch i)))

private theorem jet_mem {f : Field} {c M : ℝ} (R : BoundedC2 f M) (hc : ∀ x, c ≤ f x)
    (x : Torus) : jet f x ∈ box c M := by
  refine ⟨hc x,R.value x,fun i => R.first i x,?_⟩
  change |∑ i, partialD i (partialD i f) x| ≤ 3*M
  calc _ ≤ ∑ i, |partialD i (partialD i f) x| := Finset.abs_sum_le_sum_abs ..
       _ ≤ ∑ _ : Fin 3, M := Finset.sum_le_sum (fun i _ => R.second i i x)
       _ = _ := by simp

private theorem p_comp {f : Field} (h : Continuous f) (hp : ∀ x, 0 < f x) (j : ℕ) :
    Continuous (fun x => p j (f x)) :=
  continuous_iff_continuousAt.mpr (fun x => (p_smooth (hp x) j).continuousAt.comp h.continuousAt)

private theorem ci {f : Field} (hf : Continuous f) : Integrable f cellMeasure := by
  let : IsProbabilityMeasure cellMeasure := cellMeasure_probability
  exact hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

private theorem integ_bound {f g : Field} (hf : Continuous f) (hg : Continuous g)
    (ht : ∀ x, |f x| ≤ g x) : |cellIntegral f| ≤ cellIntegral g := by
  exact (norm_integral_le_integral_norm f).trans (integral_mono (ci hf.abs) (ci hg) ht)

private theorem sub_integral {f g : Field} (hf : Continuous f) (hg : Continuous g) :
    cellIntegral (fun x => f x-g x) = cellIntegral f - cellIntegral g := integral_sub (ci hf) (ci hg)

private theorem add_integral {f g : Field} (hf : Continuous f) (hg : Continuous g) :
    cellIntegral (fun x => f x+g x) = cellIntegral f + cellIntegral g := integral_add (ci hf) (ci hg)

private theorem const_integral (a : ℝ) (f : Field) :
    cellIntegral (fun x => a*f x) = a*cellIntegral f := integral_const_mul ..

private theorem pressure_two {f : Field} (hp : ∀ x, 0 < f x) :
    pressure₂ f = cellIntegral (fun x => second (jet f x)) := by
  apply congrArg cellIntegral
  funext x
  simp only [second,p,jet,grad2,Coeff.pressureSecond,gradSq,(energyJet_endpoints (hp x)).2.2.1]

private theorem pressure_four {f : Field} (hp : ∀ x, 0 < f x) :
    pressure₄ f = cellIntegral (fun x => fourth (jet f x)) := by
  apply congrArg cellIntegral
  funext x
  obtain ⟨_,_,_,p4,p5,p6,_⟩ := energyJet_endpoints (hp x)
  simp only [fourth,p,jet,grad2,Coeff.pressureFourth,gradSq,p4,p5,p6]

private theorem coord {f : Field} (D : HasPartials f) (x : Torus) (i : Fin 3) :
    HasDerivAt (fun t : ℝ => f (x + Pi.single i (t : UnitAddCircle))) (partialD i f x) 0 :=
  (D x i).hasDerivAt

private theorem jet_sub (A : Calculus) {f g : Field} (hf : ContDiff ℝ 2 (liftField f))
    (hg : ContDiff ℝ 2 (liftField g)) (x : Torus) :
    jet f x - jet g x = jet (fun y => f y-g y) x := by
  obtain ⟨_,_,_,Df⟩ := A.regular hf
  obtain ⟨_,_,_,Dg⟩ := A.regular hg
  have D (i : Fin 3) : partialD i (fun y => f y-g y) = fun y => partialD i f y-partialD i g y := by
    funext y
    exact ((coord Df.first y i).sub (coord Dg.first y i)).deriv
  have DD (i : Fin 3) : partialD i (partialD i (fun y => f y-g y)) x =
      partialD i (partialD i f) x-partialD i (partialD i g) x := by
    rw [D]
    exact ((Df.second x i).hasDerivAt.sub (Dg.second x i).hasDerivAt).deriv
  apply Prod.ext
  · rfl
  apply Prod.ext
  · funext i; exact (congrFun (D i) x).symm
  · change (∑ i, partialD i (partialD i f) x) - ∑ i, partialD i (partialD i g) x = _
    change _ = ∑ i, partialD i (partialD i (fun y => f y-g y)) x
    simp only [DD,Finset.sum_sub_distrib]

/-- The directional derivative before the periodic integration by parts. -/
def linearTerm (a b : Jet) :=
  -(p 4 a.1 * (b.1-a.1) * grad2 a + p 3 a.1 *
    (2 * ∑ i, a.2.1 i * (b.2.1 i - a.2.1 i))) / 12

theorem second_derivative (a b : Jet) (ha : 0 < a.1) :
    deriv (fun t => second (line a b t)) 0 = linearTerm a b := by
  have lin (r s : ℝ) : HasDerivAt (fun t : ℝ => r+t*s) s 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).mul_const s).const_add r
  have hp := (p_deriv ha 3).comp_of_eq 0 (lin a.1 (b.1-a.1)) (by simp)
  have hg (i : Fin 3) := (lin (a.2.1 i) (b.2.1 i-a.2.1 i)).pow 2
  have hg' := ((hg 0).add (hg 1)).add (hg 2)
  have E := ((hp.mul hg').div_const 12).neg.deriv
  simp only [second,line,grad2,linearTerm, Fin.sum_univ_three]
  convert E using 1 <;> simp [Function.comp_def]
  ring

def euler (f : Field) (x : Torus) :=
  (2*p 3 (f x)*laplacian f x + p 4 (f x)*gradSq f x)/12

private theorem euler_cont (A : Calculus) {f : Field} (hf : ContDiff ℝ 2 (liftField f))
    (hp : ∀ x, 0 < f x) : Continuous (euler f) := by
  obtain ⟨cf,cg,ch,_⟩ := A.regular hf
  have P₃ := p_comp cf hp 3
  have P₄ := p_comp cf hp 4
  have lap : Continuous (laplacian f) := continuous_finsetSum _ (fun i _ => ch i)
  have g2 : Continuous (gradSq f) := continuous_finsetSum _ (fun i _ => (cg i).pow 2)
  exact ((((continuous_const.mul P₃).mul lap).add (P₄.mul g2)).div_const _)

theorem euler_fermi {ρ : Field} (hp : ∀ x, 0 < ρ x) (D : HasSecondPartials ρ) :
    euler (fermiField ρ) = d₂ ρ := by
  funext x
  have hx := energyJet_endpoints (Coeff.fermiPotential_pos (hp x))
  rw [freeDensity_fermi (hp x)] at hx
  simp only [euler,d₂,Coeff.densitySecond,laplacian_fermi hp D,gradSq_fermi hp D.first]
  change (2 * iteratedDeriv 3 _ _ * _ + iteratedDeriv 4 _ _ * _)/12 = _
  simp only [fermiField]
  exact congrArg₂ (fun a b => (2*a*fermiLaplacian ρ x+b*fermiGradSq ρ x)/12) hx.2.2.1 hx.2.2.2.1

private theorem linear_cont (A : Calculus) {f g : Field} (hf : ContDiff ℝ 2 (liftField f))
    (hg : ContDiff ℝ 2 (liftField g)) (hp : ∀ x, 0 < f x) :
    Continuous (fun x => linearTerm (jet f x) (jet g x)) := by
  obtain ⟨cf,cg,_,_⟩ := A.regular hf
  obtain ⟨cf',cg',_,_⟩ := A.regular hg
  have P₃ := p_comp cf hp 3
  have P₄ := p_comp cf hp 4
  have g2 : Continuous (gradSq f) := continuous_finsetSum _ (fun i _ => (cg i).pow 2)
  have cross : Continuous (fun x => ∑ i, partialD i f x * (partialD i g x-partialD i f x)) :=
    continuous_finsetSum _ (fun i _ => (cg i).mul ((cg' i).sub (cg i)))
  exact ((((P₄.mul (cf'.sub cf)).mul g2).add (P₃.mul (continuous_const.mul cross))).neg.div_const _)

/-- The divergence of p'''(f) ∂ᵢf (g-f) gives the finite-regularity
integration by parts needed to differentiate P₂. -/
theorem first_variation (A : Calculus) {f g : Field} (hf : ContDiff ℝ 2 (liftField f))
    (hg : ContDiff ℝ 2 (liftField g)) (hp : ∀ x, 0 < f x) :
    cellIntegral (fun x => linearTerm (jet f x) (jet g x)) =
    cellIntegral (fun x => euler f x * (g x-f x)) := by
  obtain ⟨cf,cg,ch,Df⟩ := A.regular hf
  obtain ⟨cf',cg',_,Dg⟩ := A.regular hg
  have P₃ := p_comp cf hp 3
  have P₄ := p_comp cf hp 4
  let flux (i : Fin 3) : Field := fun x => p 3 (f x)*partialD i f x*(g x-f x)
  let differentiated (i : Fin 3) : Field := fun x =>
    ((p 4 (f x)*partialD i f x)*partialD i f x + p 3 (f x)*partialD i (partialD i f) x)*
      (g x-f x) + (p 3 (f x)*partialD i f x)*(partialD i g x-partialD i f x)
  have flux_deriv i x : HasDerivAt (fun t : ℝ => flux i (x+Pi.single i (t : UnitAddCircle)))
      (differentiated i x) 0 := by
    have d := (p_deriv (hp x) 3).comp_of_eq 0 (coord Df.first x i) (by simp)
    have hh : HasDerivAt (fun t : ℝ => partialD i f (x+Pi.single i (t : UnitAddCircle)))
        (partialD i (partialD i f) x) 0 := (Df.second x i).hasDerivAt
    have E := ((d.mul hh).mul ((coord Dg.first x i).sub (coord Df.first x i)))
    convert E using 1 <;> simp [flux,differentiated,Function.comp_def,Pi.mul_def,Pi.sub_def]
  have dflux (i : Fin 3) : partialD i (flux i) = differentiated i := funext (fun x => (flux_deriv i x).deriv)
  have cd (i : Fin 3) : Continuous (differentiated i) :=
    (((((P₄.mul (cg i)).mul (cg i)).add (P₃.mul (ch i))).mul (cf'.sub cf)).add
      ((P₃.mul (cg i)).mul ((cg' i).sub (cg i))))
  have flux_zero (i : Fin 3) : cellIntegral (differentiated i) = 0 := by
    rw [← dflux]
    exact A.divergence i _ ((P₃.mul (cg i)).mul (cf'.sub cf)) (dflux i ▸ cd i)
      (fun x => (flux_deriv i x).differentiableAt)
  let total := fun x => differentiated 0 x + differentiated 1 x + differentiated 2 x
  have total_zero : cellIntegral total = 0 := by
    unfold total
    rw [add_integral (show Continuous (fun x => differentiated 0 x + differentiated 1 x) from
      (cd 0).add (cd 1)) (cd 2), add_integral (cd 0) (cd 1), flux_zero,flux_zero,flux_zero]
    norm_num
  have alg : (fun x => linearTerm (jet f x) (jet g x) - euler f x*(g x-f x)) =
      (fun x => (-1/6 : ℝ)*total x) := by
    funext x
    simp only [linearTerm,jet,euler,laplacian,grad2,gradSq,total,differentiated,Fin.sum_univ_three]
    ring
  have E := congrArg cellIntegral alg
  have ce : Continuous (fun x => euler f x * (g x-f x)) := (euler_cont A hf hp).mul (cf'.sub cf)
  rw [sub_integral (linear_cont A hf hg hp) ce,const_integral,
    total_zero] at E
  linarith

private theorem composed_cont (A : Calculus) {F : Jet → ℝ}
    (Hs : ∀ z : Jet, 0 < z.1 → ContDiffAt ℝ ∞ F z)
    {f : Field} (hf : ContDiff ℝ 2 (liftField f)) (hp : ∀ x, 0 < f x) :
    Continuous (fun x => F (jet f x)) :=
  continuous_iff_continuousAt.mpr fun x =>
    (Hs (jet f x) (hp x)).continuousAt.comp (jet_cont A hf).continuousAt

private theorem l2_sq (f : Field) : l2Size f ^ 2 = cellIntegral (fun x => f x ^ 2) :=
  Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))

private theorem sup_bound {v : Field} (hv : Continuous v) (x : Torus) : |v x| ≤ supSize v :=
  le_csSup ((isCompact_range hv.abs).bddAbove) ⟨x,rfl⟩

private theorem second_estimate (A : Calculus) {c M} (hc : 0 < c) (S : ℝ)
    (Hs : ∀ {v : Field}, ContDiff ℝ 2 (liftField v) →
       cellIntegral (fun x => ‖jet v x‖^2) ≤ S*h2Size v^2) :
    ∃ B ≥ 0, ∀ {f g : Field}, BoundedC2 f M → BoundedC2 g M →
      (∀ x, c ≤ f x) → (∀ x, c ≤ g x) →
      |pressure₂ g - pressure₂ f - cellIntegral (fun x => euler f x * (g x-f x))| ≤
        B * h2Size (fun x => g x-f x)^2 := by
  obtain ⟨K,hK,hl⟩ := finiteJetTaylor second (M := M) hc second_smooth
  refine ⟨K*max S 0,mul_nonneg hK (le_max_right ..),?_⟩
  intro f g R T hf hg
  have pf x := hc.trans_le (hf x)
  have pg x := hc.trans_le (hg x)
  have hd : ContDiff ℝ 2 (liftField (fun x => g x-f x)) := T.regular.sub R.regular
  have jc := jet_cont A hd
  have cf := composed_cont A second_smooth R.regular pf
  have cg := composed_cont A second_smooth T.regular pg
  have cl := linear_cont A R.regular T.regular pf
  have bd := integ_bound ((cg.sub cf).sub cl) (continuous_const.mul (jc.norm.pow 2)) (fun x => by
    have H := hl (jet f x) (jet_mem R hf x) (jet g x) (jet_mem T hg x)
    rw [second_derivative _ _ (pf x),jet_sub A T.regular R.regular] at H
    exact H)
  have cDiff : Continuous (fun x => second (jet g x) - second (jet f x)) := cg.sub cf
  rw [pressure_two pf,pressure_two pg, ← first_variation A R.regular T.regular pf,
    ← sub_integral cg cf, ← sub_integral cDiff cl]
  apply bd.trans
  change cellIntegral (fun x => K*‖jet (fun x => g x-f x) x‖^2) ≤ _
  rw [const_integral]
  calc _ ≤ K*(S*h2Size (fun x => g x-f x)^2) := mul_le_mul_of_nonneg_left (Hs hd) hK
       _ ≤ _ := by rw [← mul_assoc]; gcongr; exact le_max_left ..

private theorem fourth_estimate (A : Calculus) {c M} (hc : 0 < c) (S : ℝ)
    (Hs : ∀ {v : Field}, ContDiff ℝ 2 (liftField v) →
       cellIntegral (fun x => ‖jet v x‖) ≤ S*h2Size v) :
    ∃ B ≥ 0, ∀ {f g : Field}, BoundedC2 f M → BoundedC2 g M →
      (∀ x, c ≤ f x) → (∀ x, c ≤ g x) →
      |pressure₄ g - pressure₄ f| ≤ B * h2Size (fun x => g x-f x) := by
  obtain ⟨K,hK,hl⟩ := finiteJetLipschitz fourth (M := M) hc fourth_smooth
  refine ⟨K*max S 0,mul_nonneg hK (le_max_right ..),?_⟩
  intro f g R T hf hg
  have pf x := hc.trans_le (hf x)
  have pg x := hc.trans_le (hg x)
  have hd : ContDiff ℝ 2 (liftField (fun x => g x-f x)) := T.regular.sub R.regular
  have jc := jet_cont A hd
  have cf := composed_cont A fourth_smooth R.regular pf
  have cg := composed_cont A fourth_smooth T.regular pg
  have bd := integ_bound (cg.sub cf) (continuous_const.mul jc.norm) (fun x => by
    have H := hl (jet f x) (jet_mem R hf x) (jet g x) (jet_mem T hg x)
    rw [jet_sub A T.regular R.regular] at H
    exact H)
  rw [pressure_four pf,pressure_four pg, ← sub_integral cg cf]
  apply bd.trans
  change cellIntegral (fun x => K*‖jet (fun x => g x-f x) x‖) ≤ _
  rw [const_integral]
  calc _ ≤ K*(S*h2Size (fun x => g x-f x)) := mul_le_mul_of_nonneg_left (Hs hd) hK
       _ ≤ _ := by
         rw [← mul_assoc]
         exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_left ..) hK)
           (Real.sqrt_nonneg _)

private theorem at_fermi {ρ : Field} (hp : ∀ x, 0 < ρ x) (x : Torus) :
    p 1 (fermiField ρ x) = ρ x ∧ p 2 (fermiField ρ x) = compressibility ρ x := by
  have H := energyJet_endpoints (Coeff.fermiPotential_pos (hp x))
  rw [freeDensity_fermi (hp x)] at H
  exact ⟨H.1,H.2.1⟩

theorem scalarPressureTaylor {c M : ℝ} (hc : 0 < c) :
    ∃ B ≥ 0, ∀ a ∈ Icc c M, ∀ b ∈ Icc c M,
      |Coeff.freePressure b - Coeff.freePressure a - deriv Coeff.freePressure a * (b-a) -
        iteratedDeriv 2 Coeff.freePressure a * (b-a)^2/2| ≤ B * |b-a|^3 := by
  let f := Coeff.freePressure
  have C : ContinuousOn (iteratedDeriv 3 f) (Icc c M) := fun x hx =>
    (freePressure_smooth (hc.trans_le hx.1) 3).continuousAt.continuousWithinAt
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn C
  refine ⟨|K|/6,by positivity,?_⟩
  intro a ha b hb
  by_cases eq : a = b
  · subst b; simp
  have smooth (x : ℝ) (hx : x ∈ uIcc a b) : ContDiffAt ℝ ∞ f x := by
    simpa [f] using freePressure_smooth (hc.trans_le (uIcc_subset_Icc ha hb hx).1) 0
  have C3 : ContDiffOn ℝ (3 : ℕ) f (uIcc a b) := fun x hx =>
    ((smooth x hx).of_le (by simp)).contDiffWithinAt
  obtain ⟨y,hy,H⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) eq C3
  have D (n : ℕ) : iteratedDerivWithin n f (uIcc a b) a = iteratedDeriv n f a :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc eq)
      ((smooth a left_mem_uIcc).of_le (by simp)) left_mem_uIcc
  have poly : taylorWithinEval f 2 (uIcc a b) a b = f a + deriv f a * (b-a) +
      iteratedDeriv 2 f a * (b-a)^2/2 := by
    rw [taylorWithinEval_succ,taylorWithinEval_succ,taylor_within_zero_eval,D,D]
    norm_num
    ring
  rw [poly] at H
  have E : f b - f a - deriv f a*(b-a) - iteratedDeriv 2 f a*(b-a)^2/2 =
      iteratedDeriv 3 f y * (b-a)^3/6 := by norm_num at H; linarith only [H]
  change |f b - f a - deriv f a*(b-a) - iteratedDeriv 2 f a*(b-a)^2/2| ≤ _
  rw [E,abs_div,abs_mul,abs_pow,abs_of_pos (by norm_num : (0:ℝ)<6)]
  have bound : |iteratedDeriv 3 f y| ≤ |K| := (hK y (uIcc_subset_Icc ha hb
    (uIoo_subset_uIcc_self hy))).trans (le_abs_self K)
  nlinarith only [mul_le_mul_of_nonneg_right bound (pow_nonneg (abs_nonneg (b-a)) 3)]

private theorem local_estimate (A : Calculus) {c M} (hc : 0 < c) :
    ∃ B ≥ 0, ∀ {ρ u : Field}, (∀ x, 0 < ρ x) →
      BoundedC2 (fermiField ρ) M → BoundedC2 u M →
      (∀ x, c ≤ fermiField ρ x) → (∀ x, c ≤ u x) →
      |localDual ρ u - cellIntegral (fun x => Coeff.legendreZero (ρ x)) +
        cellIntegral (quadraticCost ρ (potentialChange ρ u))| ≤
        B * supSize (potentialChange ρ u) * l2Size (potentialChange ρ u)^2 := by
  obtain ⟨K,hK,H⟩ := scalarPressureTaylor (M := M) hc
  refine ⟨K,hK,?_⟩
  intro ρ u hp R T hc₀ hc₁
  let f := fermiField ρ
  let v := potentialChange ρ u
  have pf x : 0 < f x := hc.trans_le (hc₀ x)
  have pu x := hc.trans_le (hc₁ x)
  have cf : Continuous f := (A.regular R.regular).1
  have cu := (A.regular T.regular).1
  have cv : Continuous v := cu.sub cf
  have cr : Continuous ρ := by
    convert p_comp cf pf 1 using 1
    funext x; exact (at_fermi hp x).1.symm
  have cb : Continuous (compressibility ρ) := by
    convert p_comp cf pf 2 using 1
    funext x; exact (at_fermi hp x).2.symm
  have cp₀ : Continuous (fun x => Coeff.freePressure (f x)) := by simpa [p] using p_comp cf pf 0
  have cp₁ : Continuous (fun x => Coeff.freePressure (u x)) := by simpa [p] using p_comp cu pu 0
  have cq : Continuous (quadraticCost ρ v) := (cb.mul (cv.pow 2)).div_const _
  let atTrial := fun x => u x*ρ x-Coeff.freePressure (u x)
  let zero := fun x => f x*ρ x-Coeff.freePressure (f x)
  have cl : Continuous atTrial := (cu.mul cr).sub cp₁
  have cz : Continuous zero := (cf.mul cr).sub cp₀
  let err := fun x => atTrial x-zero x+quadraticCost ρ v x
  have ce : Continuous err := (cl.sub cz).add cq
  have bound (x : Torus) : |err x| ≤ (K*supSize v)*v x^2 := by
    have Hx := H (f x) ⟨hc₀ x,(le_abs_self _).trans (R.value x)⟩
      (u x) ⟨hc₁ x,(le_abs_self _).trans (T.value x)⟩
    have d1 : deriv Coeff.freePressure (f x) = ρ x := by
      simpa only [p,iteratedDeriv_one] using (at_fermi hp x).1
    have d2 : iteratedDeriv 2 Coeff.freePressure (f x) = compressibility ρ x := (at_fermi hp x).2
    rw [d1,d2] at Hx
    have he : err x = -(Coeff.freePressure (u x) - Coeff.freePressure (f x) -
        ρ x*(u x-f x) - compressibility ρ x*(u x-f x)^2/2) := by
      dsimp [err,atTrial,zero,quadraticCost,v,potentialChange,f]
      ring
    rw [he,abs_neg]
    apply Hx.trans
    change K*|v x|^3 ≤ _
    rw [pow_succ, sq_abs]
    have Hmul := mul_le_mul_of_nonneg_left (sup_bound cv x) (mul_nonneg hK (sq_nonneg (v x)))
    linarith only [Hmul]
  have bd := integ_bound ce (continuous_const.mul (cv.pow 2)) bound
  change |cellIntegral err| ≤ cellIntegral (fun x => (K*supSize v)*v x^2) at bd
  rw [const_integral, ← l2_sq] at bd
  have ee : cellIntegral err = localDual ρ u -
      cellIntegral (fun x => Coeff.legendreZero (ρ x)) + cellIntegral (quadraticCost ρ v) := by
    unfold err
    rw [add_integral (show Continuous (fun x => atTrial x-zero x) from cl.sub cz) cq,
      sub_integral cl cz]
    unfold atTrial localDual
    rw [sub_integral (show Continuous (fun x => u x*ρ x) from cu.mul cr) cp₁]
    rfl
  rw [ee] at bd
  exact bd

/-- A single Taylor constant works on the prescribed positive C² set, for
all densities, trial potentials and scales h. -/
theorem uniform_bounds (A : Calculus) {c M : ℝ} (hc : 0 < c) :
    ∃ B ≥ 0, ∀ {h : ℝ} {ρ u : Field}, (∀ x, 0 < ρ x) → HasSecondPartials ρ →
      BoundedC2 (fermiField ρ) M → BoundedC2 u M →
      (∀ x, c ≤ fermiField ρ x) → (∀ x, c ≤ u x) → TaylorBounds B h ρ u := by
  obtain ⟨S,_,H⟩ := A.fourier
  obtain ⟨B₀,b₀,E₀⟩ := local_estimate (M := M) A hc
  obtain ⟨B₂,b₂,E₂⟩ := second_estimate (M := M) A hc S (fun hv => (H hv).2)
  obtain ⟨B₄,b₄,E₄⟩ := fourth_estimate (M := M) A hc S (fun hv => (H hv).1)
  have cp : ContinuousOn (p 2) (Icc c M) := fun x hx =>
    (p_smooth (hc.trans_le hx.1) 2).continuousAt.continuousWithinAt
  obtain ⟨K,hK⟩ := isCompact_Icc.exists_bound_of_continuousOn cp
  let B := B₀+B₂+B₄+|K|
  have hB : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨B,hB,?_⟩
  intro h ρ u hp D R T hf hu
  let f := fermiField ρ
  let v := potentialChange ρ u
  have pf (x : Torus) : 0 < f x := hc.trans_le (hf x)
  have cf : Continuous f := (A.regular R.regular).1
  have cu := (A.regular T.regular).1
  have cv : Continuous v := cu.sub cf
  have cb : Continuous (compressibility ρ) := by
    convert p_comp cf pf 2 using 1
    funext x; exact (at_fermi hp x).2.symm
  have cd : Continuous (d₂ ρ) := euler_fermi hp D ▸ euler_cont A R.regular pf
  have bp (x : Torus) : 0 < compressibility ρ x :=
    div_pos (mul_pos (by norm_num) (hp x)) (mul_pos (by norm_num) (pf x))
  have ct : Continuous (discardedTail h ρ u) :=
    cu.sub (cf.sub ((continuous_const.mul cd).div cb (fun x => (bp x).ne')))
  have cq (w : Field) (cw : Continuous w) : Continuous (quadraticCost ρ w) :=
    (cb.mul (cw.pow 2)).div_const _
  have f4 : (fun x => fourth (jet f x)) = frozenFourthDensity ρ := by
    funext x
    obtain ⟨_,_,_,p4,p5,p6,_⟩ := energyJet_endpoints (pf x)
    simp only [fourth,jet,grad2,frozenFourthDensity,Coeff.pressureFourth,p]
    dsimp only at p4 p5 p6
    rw [p4,p5,p6,show freeDensity (f x) = ρ x from freeDensity_fermi (hp x),
      laplacian_fermi hp D,show (∑ i, (partialD i f x)^2) = fermiGradSq ρ x from
        gradSq_fermi hp D.first x]
  refine ⟨?_,?_,?_,?_,ci (cq v cv),ci (cd.mul cv),ci ((cd.pow 2).div (continuous_const.mul cb)
    (fun x => mul_ne_zero (by norm_num) (bp x).ne')),ci (cq _ ct),
    ci (f4 ▸ composed_cont A fourth_smooth R.regular pf)⟩
  · apply (E₀ hp R T hf hu).trans
    have hs : 0 ≤ supSize v := (abs_nonneg _).trans (sup_bound cv 0)
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    apply mul_le_mul_of_nonneg_right _ hs
    dsimp [B]; linarith [abs_nonneg K]
  · have H₂ := E₂ R T hf hu
    rw [euler_fermi hp D] at H₂
    exact H₂.trans (mul_le_mul_of_nonneg_right (by dsimp [B]; linarith [abs_nonneg K]) (sq_nonneg _))
  · exact (E₄ R T hf hu).trans (mul_le_mul_of_nonneg_right
      (by dsimp [B]; linarith [abs_nonneg K]) (Real.sqrt_nonneg _))
  · let w := discardedTail h ρ u
    have he (x : Torus) : |quadraticCost ρ w x| ≤ B*w x^2 := by
      have hk : |compressibility ρ x| ≤ K := by
        rw [← (at_fermi hp x).2]
        exact hK (f x) ⟨hf x,(le_abs_self _).trans (R.value x)⟩
      have hk' : |compressibility ρ x|/2 ≤ B := by
        dsimp [B]; linarith [le_abs_self K,abs_nonneg K]
      unfold quadraticCost
      rw [abs_div,abs_mul,abs_of_nonneg (sq_nonneg (w x)),abs_of_pos (by norm_num : (0:ℝ)<2)]
      calc _ = |compressibility ρ x|/2 * (w x)^2 := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_right hk' (sq_nonneg _)
    have bd := integ_bound (cq w ct) (continuous_const.mul (ct.pow 2)) he
    change |cellIntegral (quadraticCost ρ w)| ≤ cellIntegral (fun x => B * w x ^ 2) at bd
    rwa [const_integral,← l2_sq] at bd

end Kin.PressureTaylor
