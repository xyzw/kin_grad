module

public import Kin.DensityMismatch
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Sensitivity of the classical density polynomial to a constant energy shift

Spatial derivatives commute with differentiation in the scalar energy on the
positive regular set. The mean value theorem is applied to each spatial jet
on the common energy interval. -/

@[expose] public section
noncomputable section

open Set
namespace Kin.DensityMatching

inductive DensityOrder | leading | second | fourth

def shiftedCoefficient (o : DensityOrder) (u : Field) (E : ℝ) : Field :=
  match o with
  | .leading => leading (fun x => u x+E)
  | .second => localDensity₂ (fun x => u x+E)
  | .fourth => localDensity₄ (fun x => u x+E)

def energyDerivative (o : DensityOrder) (u : Field) (E : ℝ) : Field :=
  fun x => deriv (fun e => shiftedCoefficient o u e x) E

/-- Bounds only on smooth coefficient jets and their energy derivatives.
They hold on a compact interval for the positive potentials in Step 2. -/
structure EnergyDerivativeBounds (K r h : ℝ) (u : Field) : Prop where
  regular : ∀ o E, |E| ≤ r → Regular 1 (shiftedCoefficient o u E)
  commutes : ∀ o E, |E| ≤ r → ∀ I : List (Fin 3), I.length ≤ 1 → ∀ x,
    HasDerivAt (fun e => word I (shiftedCoefficient o u e) x)
      (word I (energyDerivative o u E) x) E
  bounds : ∀ E, |E| ≤ r → ∀ I : List (Fin 3), I.length ≤ 1 → ∀ x,
    |word I (energyDerivative .leading u E) x| + h^2 * |word I (energyDerivative .second u E) x| +
      h^4 * |word I (energyDerivative .fourth u E) x| ≤ K

private theorem polynomial_sum (h : ℝ) (u : Field) (E : ℝ) :
    spectralPolynomial .density h (fun x => u x+E) = shiftedCoefficient .leading u E +
      h^2 • shiftedCoefficient .second u E + h^4 • shiftedCoefficient .fourth u E := rfl

private theorem regular_polynomial {K r h : ℝ} {u : Field} (D : EnergyDerivativeBounds K r h u)
    {E : ℝ} (hE : |E| ≤ r) : Regular 1 (spectralPolynomial .density h (fun x => u x+E)) := by
  rw [polynomial_sum]
  exact ((D.regular .leading E hE).add (contDiff_const.mul (D.regular .second E hE))).add
    (contDiff_const.mul (D.regular .fourth E hE))

private theorem polynomial_word (N : NormRules) {K r h : ℝ} {u : Field}
    (D : EnergyDerivativeBounds K r h u) {E : ℝ} (hE : |E| ≤ r) (I : List (Fin 3))
    (hI : I.length ≤ 1) (x : Torus) : word I (spectralPolynomial .density h (fun y => u y+E)) x =
      word I (shiftedCoefficient .leading u E) x + h^2 * word I (shiftedCoefficient .second u E) x +
        h^4 * word I (shiftedCoefficient .fourth u E) x := by
  let f := shiftedCoefficient .leading u E
  let g := shiftedCoefficient .second u E
  let w := shiftedCoefficient .fourth u E
  have fg : Regular 1 (f + h^2 • g) := (D.regular .leading E hE).add (contDiff_const.mul (D.regular .second E hE))
  have sg := N.word_affine (D.regular .leading E hE) (D.regular .second E hE) 1 (h^2) I hI x
  have sw := N.word_affine fg (D.regular .fourth E hE) 1 (h^4) I hI x
  simp only [one_smul,one_mul] at sg sw
  rw [polynomial_sum]
  exact sw.trans (congrArg (· + h^4*word I w x) sg)

/-- In both L² and the L²-gradient seminorm the change is controlled by |E|. -/
theorem EnergyDerivativeBounds.variation (N : NormRules) {K r h E : ℝ} {u : Field}
    (D : EnergyDerivativeBounds K r h u) (hE : |E| ≤ r) (j : Fin 2) :
    Estimate j (spectralPolynomial .density h (fun x => u x+E) - spectralPolynomial .density h u)
      ((3*K)*|E|) := by
  have h₀ : |(0:ℝ)| ≤ r := by simpa using (abs_nonneg E).trans hE
  let q := fun e => spectralPolynomial .density h (fun x => u x+e)
  have hr : Regular 1 (q E - q 0) := (regular_polynomial D hE).sub (regular_polynomial D h₀)
  suffices H : Estimate j (q E-q 0) ((3*K)*|E|) by simpa [q] using H
  refine ⟨hr, (N.jet_to_component hr j ?_).trans_eq (by ring : 3*(K*|E|)=(3*K)*|E|)⟩
  intro I hI x
  have hi : I.length ≤ 1 := by omega
  let f := fun (e : ℝ) => word I (shiftedCoefficient .leading u e) x + h^2*word I (shiftedCoefficient .second u e) x +
    h^4*word I (shiftedCoefficient .fourth u e) x
  let df := fun (e : ℝ) => word I (energyDerivative .leading u e) x + h^2*word I (energyDerivative .second u e) x +
    h^4*word I (energyDerivative .fourth u e) x
  have diff (e : ℝ) (he : e ∈ Icc (-r) r) : HasDerivAt f (df e) e :=
    ((D.commutes .leading e (abs_le.mpr he) I hi x).add
      ((D.commutes .second e (abs_le.mpr he) I hi x).const_mul (h^2))).add
      ((D.commutes .fourth e (abs_le.mpr he) I hi x).const_mul (h^4))
  have bound (e : ℝ) (he : e ∈ Icc (-r) r) : ‖deriv f e‖ ≤ K := by
    rw [(diff e he).deriv,Real.norm_eq_abs]
    dsimp [df]
    apply (abs_add_le ..).trans
    apply ((add_le_add_left (abs_add_le ..) _)).trans
    simpa [abs_mul, abs_of_nonneg (sq_nonneg h), abs_of_nonneg (by positivity : 0 ≤ h^4)] using
      D.bounds e (abs_le.mpr he) I hi x
  have mv := (convex_Icc (-r) r).norm_image_sub_le_of_norm_deriv_le
    (fun e he => (diff e he).differentiableAt) bound (abs_le.mp h₀) (abs_le.mp hE)
  have se := N.word_affine (regular_polynomial D hE) (regular_polynomial D h₀) 1 (-1) I hi x
  simp only [one_smul, neg_one_smul, ← sub_eq_add_neg,one_mul,neg_one_mul] at se
  change |word I (spectralPolynomial .density h (fun y => u y+E) -
    spectralPolynomial .density h (fun y => u y+0)) x| ≤ K*|E|
  rw [se, polynomial_word N D hE I hi x,polynomial_word N D h₀ I hi x]
  simpa only [Real.norm_eq_abs, sub_zero, f] using mv

end Kin.DensityMatching
