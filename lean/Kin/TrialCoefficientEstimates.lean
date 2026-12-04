module

public import Kin.SpectralTransport
public import Kin.TrialFourier
public import Kin.CoordinateRegularity
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Tactic.DeriveFintype

/-! # Classical density coefficients at the truncated trial potential

The substitution estimate applies to a smooth function of any finite family
of coordinate differential operators. Here the operators have order zero,
two, or four. Their symbols are written explicitly below. -/

@[expose] public section
noncomputable section

open scoped ContDiff

open Set
namespace Kin.TrialCoefficients
open DensityMatching

abbrev FieldBounds := DensityMatching.PositiveJet

inductive Op | coord (i : Fin 3) | lap
  deriving DecidableEq

def order : List Op → ℕ
  | [] => 0
  | .coord _ :: w => 1+order w
  | .lap :: w => 2+order w

def evaluate : List Op → Field → Field
  | [], f => f
  | .coord i :: w, f => partialD i (evaluate w f)
  | .lap :: w, f => laplacian (evaluate w f)

/-- The slots in the second- and fourth-order density formula. -/
inductive Slot | value | gradient (i : Fin 3) | lap | hessian (i j : Fin 3) |
  gradLap (i : Fin 3) | biLap
  deriving DecidableEq, Fintype

abbrev Jet := Slot → ℝ

def jet (ops : Slot → List Op) (f : Field) (x : Torus) : Jet :=
  fun k => evaluate (ops k) f x

def substitute (ops : Slot → List Op) (F : Jet → ℝ) (f : Field) : Field :=
  fun x => F (jet ops f x)

def SmoothSymbol (F : Jet → ℝ) : Prop := ∀ z, 0 < z .value → ContDiffAt ℝ ∞ F z

/-- Uniform local Sobolev substitution for smooth functions of finite jets
on a fixed positive set of potentials. -/
structure Rules : Prop where
  substitution : ∀ {d : ℕ} (ops : Slot → List Op), ops .value = [] →
    (∀ i, order (ops i) ≤ d) → d+1 ≤ 8 → ∀ {F : Jet → ℝ}, SmoothSymbol F →
    ∀ c M : ℝ, 0 < c → ∃ L ≥ (0:ℝ), ∀ f g : Field, FieldBounds 8 c M f → FieldBounds 8 c M g →
      (Regular 1 (substitute ops F f) ∧ JetBound 1 (substitute ops F f) L) ∧
      ∀ j : Fin 2, Estimate j (substitute ops F f - substitute ops F g)
        (L*sobolevSize (j.val+d : ℕ) (f-g))
def ops₀ (_ : Slot) : List Op := []
def ops₂ : Slot → List Op
  | .gradient i => [.coord i]
  | .lap => [.lap]
  | _ => []
def ops₄ : Slot → List Op
  | .value => []
  | .gradient i => [.coord i]
  | .lap => [.lap]
  | .hessian i j => [.coord i,.coord j]
  | .gradLap i => [.coord i,.lap]
  | .biLap => [.lap,.lap]

def groups (z : Jet) : Fin 6 → ℝ :=
  let ℓ := z .lap
  let G := ∑ i, (z (.gradient i))^2
  ![ℓ/6, G/12, z .biLap/60,
    ℓ^2/72 + (∑ i, ∑ j, (z (.hessian i j))^2)/90 + (∑ i, z (.gradient i)*z (.gradLap i))/30,
    G*ℓ/72 + (∑ i, ∑ j, z (.gradient i)*z (.hessian i j)*z (.gradient j))/60, G^2/288]

def zeroth (z : Jet) : ℝ := freeDensity (z .value)
def second (z : Jet) : ℝ :=
  let v := z .value
  let r := freeDensity v
  Coeff.p3 r v * groups z 0 + Coeff.p4 r v * groups z 1

def fourth (z : Jet) : ℝ :=
  let v := z .value
  let r := freeDensity v
  Coeff.p4 r v * groups z 2 + Coeff.p5 r v * groups z 3 + Coeff.p6 r v * groups z 4 +
    (315*r/(64*v^6)) * groups z 5

private theorem smooth_freeDensity (t : ℝ) (ht : 0 < t) : ContDiffAt ℝ ∞ freeDensity t := by
  have he : freeDensity =ᶠ[nhds t] (fun v : ℝ => v^(3/2 : ℝ)/(6*Real.pi^2)) :=
    (lt_mem_nhds ht).mono (fun v hv => by simp [freeDensity, max_eq_left hv.le])
  exact ((Real.contDiffAt_rpow_const_of_ne ht.ne').div_const _).congr_of_eventuallyEq he

private theorem groups_smooth (i : Fin 6) : SmoothSymbol (fun z => groups z i) := by
  intro z _
  fin_cases i <;> dsimp [groups] <;> fun_prop

private theorem smooth_zeroth : SmoothSymbol zeroth := fun z hz =>
  (smooth_freeDensity _ hz).comp z (by fun_prop)

private theorem smooth_second : SmoothSymbol second := by
  intro z hz
  have h := smooth_zeroth z hz
  change ContDiffAt ℝ ∞ (fun w : Jet => freeDensity (w Slot.value)) z at h
  have g (i) := groups_smooth i z hz
  unfold second Coeff.p3 Coeff.p4
  dsimp only
  apply ContDiffAt.add <;> apply ContDiffAt.mul
  · apply ContDiffAt.div <;> first | fun_prop | positivity
  · exact g 0
  · apply ContDiffAt.neg
    apply ContDiffAt.div <;> first | fun_prop | positivity
  · exact g 1

private theorem smooth_fourth : SmoothSymbol fourth := by
  intro z hz
  have h := smooth_zeroth z hz
  change ContDiffAt ℝ ∞ (fun w : Jet => freeDensity (w Slot.value)) z at h
  have g (i) := groups_smooth i z hz
  unfold fourth Coeff.p4 Coeff.p5 Coeff.p6
  dsimp only
  repeat' apply ContDiffAt.add
  all_goals apply ContDiffAt.mul
  all_goals first
    | exact g _
    | apply ContDiffAt.neg; apply ContDiffAt.div <;> first | fun_prop | positivity
    | apply ContDiffAt.div <;> first | fun_prop | positivity

private theorem subst₀ (f : Field) : substitute ops₀ zeroth f = leading f := rfl
private theorem subst₂ (f : Field) : substitute ops₂ second f = localDensity₂ f := by
  funext x
  dsimp [substitute, jet, ops₂, evaluate, second, groups, localDensity₂, heatSecond, gradSq]
  ring
private theorem subst₄ (f : Field) : substitute ops₄ fourth f = localDensity₄ f := by
  funext x
  dsimp [substitute, jet, ops₄, evaluate, fourth, groups, localDensity₄, heatFourth, gradSq]
  ring

private theorem heat₂ (u : Field) (x : Torus) (a b : ℝ) :
    heatSecond u x a b = a*groups (jet ops₄ u x) 0 + b*groups (jet ops₄ u x) 1 := by
  dsimp [heatSecond,groups,jet,ops₄,evaluate,gradSq]; ring
private theorem heat₄ (u : Field) (x : Torus) (a b c d : ℝ) :
    heatFourth u x a b c d = a*groups (jet ops₄ u x) 2 + b*groups (jet ops₄ u x) 3 +
      c*groups (jet ops₄ u x) 4 + d*groups (jet ops₄ u x) 5 := by
  dsimp [heatFourth,groups,jet,ops₄,evaluate,gradSq]; ring

private theorem orders₂ (i : Slot) : order (ops₂ i) ≤ 2 := by cases i <;> decide +revert
private theorem orders₄ (i : Slot) : order (ops₄ i) ≤ 4 := by cases i <;> decide +revert

private theorem free_slope {r : ℝ} (hr : 0 < r) :
    deriv freeDensity (Coeff.fermiPotential r) = Coeff.p2 r (Coeff.fermiPotential r) := by
  let t := Coeff.fermiPotential r
  have ht : 0 < t := Coeff.fermiPotential_pos hr
  have eq : freeDensity =ᶠ[nhds t] (fun v : ℝ => v^(3/2:ℝ)/(6*Real.pi^2)) :=
    (lt_mem_nhds ht).mono fun v hv => by simp [freeDensity,max_eq_left hv.le]
  have hd := ((Real.hasDerivAt_rpow_const (x:=t) (p:=(3/2:ℝ)) (Or.inl ht.ne')).div_const (6*Real.pi^2)).deriv
  have val := freeDensity_fermi hr
  change freeDensity t = r at val
  rw [eq.self_of_nhds] at val
  change deriv freeDensity t = Coeff.p2 r t
  rw [eq.deriv_eq, hd, Real.rpow_sub_one ht.ne']
  unfold Coeff.p2
  field_simp [Real.pi_ne_zero,ht.ne'] at val ⊢
  linarith

/-- Common classical controls. The Sobolev fields are the Fermi potential
minus its constant background and the unscaled second-order correction. -/
structure Data (p : Regime) (δ h c M : ℝ) (ρ : Field) : Prop where
  base_bounds : FieldBounds 8 c M (fermiField ρ)
  uncut_bounds : FieldBounds 8 c M (uncutPotential h ρ)
  cut_bounds : FieldBounds 8 c M (trialPotential h δ ρ)
  correction_regular : Regular 1 (correction ρ)
  correction_jets : JetBound 1 (correction ρ) M
  target_regular : Regular 2 ρ
  target_jets : JetBound 2 ρ M
  positive : ∀ x, 0 < ρ x
  base_sobolev : InSobolevBall p.s (M*h^p.θ) (fun x => fermiField ρ x - Coeff.fermiPotential p.ρ₀)
  correction_sobolev : InSobolevBall (p.s-2) (M*h^p.θ) (correction ρ)

private theorem uncut_eq (h : ℝ) (ρ : Field) :
    uncutPotential h ρ = fermiField ρ + h^2 • correction ρ := by
  funext x
  simp [uncutPotential,correction,sub_eq_add_neg,div_eq_mul_inv,mul_assoc]

private theorem comp_regular {φ : ℝ → ℝ} (hφ : ∀ x, 0 < x → ContDiffAt ℝ ∞ φ x)
    {f : Field} (hf : Regular 1 f) (pos : ∀x, 0 < f x) : Regular 1 (fun x => φ (f x)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  exact ((hφ _ (pos (liftPoint x))).of_le (by simp)).comp x (hf.contDiffAt (x:=x))

private theorem scalar_remainder {c M L : ℝ} {φ : ℝ → ℝ}
    (hφ : ∀ t ∈ Icc c M, DifferentiableAt ℝ φ t)
    (lip : ∀ x ∈ Icc c M, ∀ y ∈ Icc c M, |deriv φ y-deriv φ x| ≤ L*|y-x|)
    (hL : 0 ≤ L) {x y : ℝ} (hx : x ∈ Icc c M) (hy : y ∈ Icc c M) :
    |φ y-φ x-deriv φ x*(y-x)| ≤ L*(y-x)^2 := by
  let G := fun t => φ t-deriv φ x*t
  have sub := uIcc_subset_Icc hx hy
  have d (t : ℝ) (ht : t ∈ uIcc x y) : HasDerivAt G (deriv φ t-deriv φ x) t := by
    simpa [G,Pi.sub_def] using ((hφ t (sub ht)).hasDerivAt.sub ((hasDerivAt_id t).const_mul (deriv φ x)))
  have diff (t : ℝ) (ht : t ∈ uIcc x y) : |t-x| ≤ |y-x| := by
    rcases le_total x y with h|h
    · rw [uIcc_of_le h] at ht
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1),abs_of_nonneg (sub_nonneg.mpr h)]
      linarith [ht.2]
    · rw [uIcc_of_ge h] at ht
      rw [abs_of_nonpos (sub_nonpos.mpr ht.2),abs_of_nonpos (sub_nonpos.mpr h)]
      linarith [ht.1]
  have b (t : ℝ) (ht : t ∈ uIcc x y) : ‖deriv G t‖ ≤ L*|y-x| := by
    rw [(d t ht).deriv,Real.norm_eq_abs]
    exact (lip x hx t (sub ht)).trans (mul_le_mul_of_nonneg_left (diff t ht) hL)
  have hm := (convex_Icc (min x y) (max x y)).norm_image_sub_le_of_norm_deriv_le
    (fun t ht => (d t ht).differentiableAt) b (left_mem_uIcc : x ∈ uIcc x y) right_mem_uIcc
  simp only [G,Real.norm_eq_abs] at hm
  rw [show (φ y-deriv φ x*y)-(φ x-deriv φ x*x) = φ y-φ x-deriv φ x*(y-x) by ring] at hm
  simpa only [mul_assoc, ←sq, sq_abs] using hm

private theorem scalar_taylor {φ : ℝ → ℝ} (hφ : ∀ t, 0 < t → ContDiffAt ℝ ∞ φ t)
    (c M : ℝ) (hc : 0 < c) : ∃ L ≥ (0:ℝ), ∀ x ∈ Icc c M, ∀ y ∈ Icc c M,
      |φ y-φ x-deriv φ x*(y-x)| ≤ L*(y-x)^2 ∧
      |deriv φ y-deriv φ x-deriv (deriv φ) x*(y-x)| ≤ L*(y-x)^2 ∧
      |deriv φ y-deriv φ x| ≤ L*|y-x| := by
  let d := deriv φ
  let d₂ := deriv d
  let d₃ := deriv d₂
  have hd (t) (ht : 0 < t) : ContDiffAt ℝ ∞ d t := (hφ t ht).derivWithin (by simp)
  have hd₂ (t) (ht : 0 < t) : ContDiffAt ℝ ∞ d₂ t := (hd t ht).derivWithin (by simp)
  have hd₃ (t) (ht : 0 < t) : ContDiffAt ℝ ∞ d₃ t := (hd₂ t ht).derivWithin (by simp)
  have cont : ContinuousOn (fun t => |d₂ t|+|d₃ t|) (Icc c M) := fun t ht =>
    ((hd₂ t (hc.trans_le ht.1)).continuousAt.abs.add (hd₃ t (hc.trans_le ht.1)).continuousAt.abs).continuousWithinAt
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image cont
  have bound (t) (ht : t ∈ Icc c M) : |d₂ t|+|d₃ t| ≤ |B| := (hB ⟨t,ht,rfl⟩).trans (le_abs_self _)
  have lip {f : ℝ → ℝ} (hf : ∀ t ∈ Icc c M, DifferentiableAt ℝ f t)
      (b : ∀t ∈ Icc c M, |deriv f t| ≤ |B|) (x) (hx : x ∈ Icc c M) (y) (hy : y ∈ Icc c M) :
      |f y-f x| ≤ |B| * |y-x| := (convex_Icc c M).norm_image_sub_le_of_norm_deriv_le hf b hx hy
  have ld := lip (f:=d) (fun t ht => (hd t (hc.trans_le ht.1)).differentiableAt (by simp))
    (fun t ht => by change |d₂ t| ≤ _; linarith [bound t ht, abs_nonneg (d₃ t)])
  have ld₂ := lip (f:=d₂) (fun t ht => (hd₂ t (hc.trans_le ht.1)).differentiableAt (by simp))
    (fun t ht => by change |d₃ t| ≤ _; linarith [bound t ht, abs_nonneg (d₂ t)])
  refine ⟨|B|,abs_nonneg _,?_⟩
  intro x hx y hy
  exact ⟨scalar_remainder (fun t ht => (hφ t (hc.trans_le ht.1)).differentiableAt (by simp)) ld (abs_nonneg _) hx hy,
    scalar_remainder (fun t ht => (hd t (hc.trans_le ht.1)).differentiableAt (by simp)) ld₂ (abs_nonneg _) hx hy,ld x hx y hy⟩

private theorem leading_remainder (N : NormRules) {c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M) :
    ∃ B ≥ 0, ∀ {p δ h ρ}, Data p δ h c M ρ → ∀ j, Estimate j (taylorError h ρ) (B*h^4) := by
  obtain ⟨L,hL,H⟩ := scalar_taylor smooth_freeDensity c M hc
  let C := L*(M^2+M^3+M^2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨3*C,by positivity,?_⟩
  intro p δ h ρ D j
  let f := fermiField ρ
  let w := uncutPotential h ρ
  let g := correction ρ
  let t := h^2
  let v : Field := t • g
  let φ := freeDensity
  let ψ := deriv φ
  let e : Field := fun x => φ (w x) - φ (f x) - ψ (f x) * v x
  have ht : 0 ≤ t := sq_nonneg _
  have hf1 : Regular 1 f := D.base_bounds.regular.of_le (by norm_num)
  have hw1 : Regular 1 w := D.uncut_bounds.regular.of_le (by norm_num)
  have hv1 : Regular 1 v := contDiff_const.mul D.correction_regular
  have hf (x) : f x ∈ Icc c M := ⟨D.base_bounds.floor _,(abs_le.mp (D.base_bounds.jets [] (by decide) x)).2⟩
  have hw (x) : w x ∈ Icc c M := ⟨D.uncut_bounds.floor _,(abs_le.mp (D.uncut_bounds.jets [] (by decide) x)).2⟩
  have hψ (x : ℝ) (hx : 0 < x) : ContDiffAt ℝ ∞ ψ x := (smooth_freeDensity x hx).derivWithin (by simp)
  have he : Regular 1 e := ((comp_regular smooth_freeDensity hw1 (fun x => hc.trans_le (hw x).1)).sub
    (comp_regular smooth_freeDensity hf1 (fun x => hc.trans_le (hf x).1))).sub
    ((comp_regular hψ hf1 (fun x => hc.trans_le (hf x).1)).mul hv1)
  have addv : w = f+v := uncut_eq h ρ
  have dw (x) : w x - f x = v x := by rw [addv]; simp
  have hv (x) : |v x| ≤ t*M := by
    change |t*g x| ≤ _
    rw [abs_mul,abs_of_nonneg ht]
    exact mul_le_mul_of_nonneg_left (D.correction_jets [] (by decide) x) ht
  have eq : taylorError h ρ = e := by
    funext x
    change φ (w x) - φ (f x) - compressibility ρ x*(w x-f x) = _
    dsimp only [e]
    rw [dw]
    congr 2
    exact (free_slope (D.positive x)).symm
  have dx (i x) : partialD i e x = (ψ (w x)-ψ (f x)-deriv ψ (f x)*v x)*partialD i f x +
      (ψ (w x)-ψ (f x))*(t*partialD i g x) := by
    let line := fun s : ℝ => x+Pi.single i (s : UnitAddCircle)
    have z : line 0 = x := by simp [line]
    have df : HasDerivAt (fun s => f (line s)) (partialD i f x) 0 := (regular_hasPartials hf1 x i).hasDerivAt
    have dg : HasDerivAt (fun s => g (line s)) (partialD i g x) 0 := (regular_hasPartials D.correction_regular x i).hasDerivAt
    have dv : HasDerivAt (fun s => v (line s)) (t*partialD i g x) 0 := dg.const_mul t
    have dW : HasDerivAt (fun s => w (line s)) (partialD i f x+t*partialD i g x) 0 := by
      rw [addv]; exact df.add dv
    have dpw := ((smooth_freeDensity _ (hc.trans_le (hw (line 0)).1)).differentiableAt (by simp)).hasDerivAt.comp 0 dW
    have dpf := ((smooth_freeDensity _ (hc.trans_le (hf (line 0)).1)).differentiableAt (by simp)).hasDerivAt.comp 0 df
    have dps := ((hψ _ (hc.trans_le (hf (line 0)).1)).differentiableAt (by simp)).hasDerivAt.comp 0 df
    have de := ((dpw.sub dpf).sub (dps.mul dv)).deriv
    change deriv (fun s => e (line s)) 0 = _
    change deriv (fun s => e (line s)) 0 = _ at de
    rw [de]
    simp only [Function.comp_apply,z]
    dsimp only [ψ,φ]
    ring
  have jets : JetBound 1 e (C*h^4) := by
    intro I hI x
    have K := H (f x) (hf x) (w x) (hw x)
    rw [dw] at K
    have hsq : (v x)^2 ≤ (t*M)^2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) (hv x) 2
    have b₀ := K.1.trans (mul_le_mul_of_nonneg_left hsq hL)
    have b₁ := K.2.1.trans (mul_le_mul_of_nonneg_left hsq hL)
    have b₂ := K.2.2.trans (mul_le_mul_of_nonneg_left (hv x) hL)
    match I with
    | [] =>
      change |φ (w x)-φ (f x)-ψ (f x)*v x| ≤ _
      dsimp only [C,t,ψ,φ] at *
      linarith only [b₀,mul_nonneg (mul_nonneg hL (pow_nonneg hM 3)) (by positivity : 0 ≤ h^4),
        mul_nonneg (mul_nonneg hL (sq_nonneg M)) (by positivity : 0 ≤ h^4)]
    | [i] =>
      change |partialD i e x| ≤ _
      rw [dx]
      apply (abs_add_le ..).trans
      rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg ht]
      have a := mul_le_mul b₁ (D.base_bounds.jets [i] (by simp) x) (abs_nonneg _) (by positivity)
      have b := mul_le_mul b₂ (mul_le_mul_of_nonneg_left (D.correction_jets [i] (by simp) x) ht)
        (mul_nonneg ht (abs_nonneg _)) (by positivity)
      change _ * |partialD i f x| ≤ _ at a
      change _ * (t * |partialD i g x|) ≤ _ at b
      dsimp only [C,t,ψ,φ] at *
      linarith only [a,b,mul_nonneg (mul_nonneg hL (sq_nonneg M)) (by positivity : 0 ≤ h^4)]
    | i :: k :: J => simp at hI
  rw [eq]
  exact ⟨he,(N.jet_to_component he j (jets.mono (by omega) le_rfl)).trans_eq (by ring)⟩

private theorem heat_bound (R : Rules) {c M : ℝ} (hc : 0 < c) :
    ∃ B ≥ 0, ∀ {u}, FieldBounds 8 c M u → DensityJetBound B u := by
  choose L hL h using fun i : Fin 6 => R.substitution ops₄ rfl orders₄ (by decide) (groups_smooth i) c M hc
  let B := ∑ i, L i
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => hL i
  refine ⟨B,hB,?_⟩
  intro u U
  have term (x : Torus) (k : ℝ) (i : Fin 6) : |k*groups (jet ops₄ u x) i| ≤ |k| * B := by
    rw [abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    exact ((h i u u U U).1.2 [] (by decide) x).trans
      (Finset.single_le_sum (f:=L) (fun i _ => hL i) (Finset.mem_univ _))
  constructor
  · intro x a b
    rw [heat₂]
    apply (abs_add_le ..).trans
    linarith only [term x a 0,term x b 1]
  · intro x a b c d
    rw [heat₄]
    calc
      _ ≤ |a*groups (jet ops₄ u x) 2+b*groups (jet ops₄ u x) 3+c*groups (jet ops₄ u x) 4| +
          |d*groups (jet ops₄ u x) 5| := abs_add_le ..
      _ ≤ _ := by
        let z := jet ops₄ u x
        have ab := abs_add_le (a*groups z 2) (b*groups z 3)
        have abc := abs_add_le (a*groups z 2+b*groups z 3) (c*groups z 4)
        dsimp only [z] at ab abc
        linarith only [ab,abc,term x a 2,term x b 3,term x c 4,term x d 5]

private theorem ball_relax {s A B : ℝ} {f : Field} (hf : InSobolevBall s A f) (h : A ≤ B) :
    InSobolevBall s B f := ⟨hf.1,hf.2.1,hf.2.2.trans h⟩

private theorem uniform_aux (R : Rules) (N : NormRules) {c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M) :
    ∃ A ≥ 0, ∀ {p δ h ρ}, (D : Data p δ h c M ρ) →
      (∀ j : ℕ, j ≤ 3 → sobolevSize j (discardedTail h ρ (trialPotential h δ ρ)) ≤
        FourierTail.size h δ j (fun x => fermiField ρ x-Coeff.fermiPotential p.ρ₀) +
          h^2*FourierTail.size h δ j (correction ρ)) →
      (∀ j : Fin 2, sobolevSize (j.val+2 : ℕ) (uncutPotential h ρ-fermiField ρ) ≤ M*h^2) →
      0 < h → TrialCoefficientData A p δ h ρ (trialPotential h δ ρ) := by
  obtain ⟨T,hT,taylor⟩ := leading_remainder N hc hM
  obtain ⟨Z,hZ,z⟩ := R.substitution (d:=0) ops₀ rfl (fun _ => le_rfl) (by decide) smooth_zeroth c M hc
  obtain ⟨S,hS,s⟩ := R.substitution ops₂ rfl orders₂ (by decide) smooth_second c M hc
  obtain ⟨F,hF,f⟩ := R.substitution ops₄ rfl orders₄ (by decide) smooth_fourth c M hc
  obtain ⟨J,hJ,hjet⟩ := heat_bound R (M:=M) hc
  let A := M + T + Z + S + S*M + 3*F + J
  have hSM : 0 ≤ S*M := mul_nonneg hS hM
  have H (X : ℝ) (hx : X = M ∨ X = T ∨ X = Z ∨ X = S ∨ X = S*M ∨ X = 3*F ∨ X = J) : X ≤ A := by
    dsimp [A]; rcases hx with h|h|h|h|h|h|h <;> linarith
  have mA := H M (by simp)
  refine ⟨A,hM.trans mA,?_⟩
  intro p δ h ρ D tail change₂ hh
  let u := trialPotential h δ ρ
  let w := uncutPotential h ρ
  let v := fermiField ρ
  have pos := Real.rpow_nonneg hh.le p.θ
  have hz (j : Fin 2) := (z u w D.cut_bounds D.uncut_bounds).2 j
  simp only [subst₀, Nat.add_zero] at hz
  have hs₁ (j : Fin 2) := (s u w D.cut_bounds D.uncut_bounds).2 j
  have hs₂ (j : Fin 2) := (s w v D.uncut_bounds D.base_bounds).2 j
  simp only [subst₂] at hs₁ hs₂
  have hfour := (f u u D.cut_bounds D.cut_bounds).1
  rw [subst₄] at hfour
  have reg : 5 ≤ p.s := (show (5:ℝ) ≤ 12/p.θ from (le_div_iff₀ p.theta_pos).2 (by linarith [p.theta_lt])).trans p.regularity
  refine ⟨⟨reg,D.positive,regular_hasSecondPartials D.target_regular,⟨Coeff.fermiPotential p.ρ₀, ball_relax D.base_sobolev
      (mul_le_mul_of_nonneg_right mA pos), ball_relax D.correction_sobolev (mul_le_mul_of_nonneg_right mA pos),tail⟩,
      fun j => (taylor D j).mono (mul_le_mul_of_nonneg_right (H _ (by simp)) (by positivity)), ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro j
    exact (hz j).mono (mul_le_mul_of_nonneg_right (H _ (by simp)) (Real.sqrt_nonneg _))
  · intro j
    exact (hs₁ j).mono (mul_le_mul_of_nonneg_right (H _ (by simp)) (Real.sqrt_nonneg _))
  · intro j
    exact (hs₂ j).mono ((mul_le_mul_of_nonneg_left (change₂ j) hS).trans (by
      rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right (H _ (by simp)) (sq_nonneg h)))
  · intro j
    exact ⟨hfour.1,(N.jet_to_component hfour.1 j (hfour.2.mono (by omega) le_rfl)).trans (H _ (by simp))⟩
  · have hJ' := hjet D.cut_bounds
    exact ⟨fun x a b => (hJ'.second x a b).trans (mul_le_mul_of_nonneg_right (H _ (by simp)) (by positivity)),
           fun x a b c d => (hJ'.fourth x a b c d).trans (mul_le_mul_of_nonneg_right (H _ (by simp)) (by positivity))⟩
  · exact boundedC2_of_jet D.target_regular (D.target_jets.mono le_rfl mA)
  · exact boundedC2_of_jet (D.cut_bounds.regular.of_le (by norm_num)) (D.cut_bounds.jets.mono (by decide) mA)

/-- A single constant controls the classical coefficients for the whole
positive C⁸ set. The Hʲ cost of the uncut correction includes its h² factor.
The Fourier terms use the exact coefficients of the truncation. -/
theorem uniform (R : Rules) (N : NormRules) {c M : ℝ} (hc : 0 < c) (hM : 0 ≤ M) :
    ∃ A ≥ 0, ∀ {p δ h ρ}, 0 < h → h ≤ 1 → Data p δ h c M ρ →
      TrialCoefficientData A p δ h ρ (trialPotential h δ ρ) := by
  obtain ⟨A,hA,bound⟩ := uniform_aux R N hc hM
  refine ⟨A,hA,?_⟩
  intro p δ h ρ hh hh₁ D
  have hs : 5 ≤ p.s := (show (5:ℝ) ≤ 12/p.θ from (le_div_iff₀ p.theta_pos).2 (by linarith [p.theta_lt])).trans p.regularity
  apply bound D _ _ hh
  · intro j hj
    have hj' : (j:ℝ) ≤ 3 := by exact_mod_cast hj
    exact TrialFourier.tail_le hh (by linarith) (by linarith) D.base_sobolev D.correction_sobolev
  · intro j
    have hj : (j.val:ℝ) ≤ 1 := by exact_mod_cast (show j.val ≤ 1 by omega)
    have hb := TrialFourier.ball_mono (by push_cast; linarith : ((j.val+2:ℕ):ℝ) ≤ p.s-2) D.correction_sobolev
    have hd : uncutPotential h ρ - fermiField ρ = fun x => h^2*correction ρ x := by rw [uncut_eq]; ext x; simp
    rw [hd,TrialFourier.sobolevSize_smul _ hb.1,abs_of_nonneg (sq_nonneg _),mul_comm M]
    exact mul_le_mul_of_nonneg_left (hb.2.2.trans ((mul_le_mul_of_nonneg_left
      (Real.rpow_le_one hh.le hh₁ p.theta_pos.le) hM).trans_eq (mul_one M))) (sq_nonneg h)

end Kin.TrialCoefficients
