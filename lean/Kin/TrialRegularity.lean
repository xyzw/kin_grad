module

public import Kin.DensityMismatch
public import Kin.SymmetricTransport

/-! # Transport regularity for a mixture of two Fermi projections -/

@[expose] public section
noncomputable section

open MeasureTheory Set
namespace Kin.DensityMatching

/-- A common positive floor and Cⁿ coordinate bounds for a periodic field. -/
structure PositiveJet (n : ℕ) (c M : ℝ) (f : Field) : Prop where
  regular : Regular n f
  jets : JetBound n f M
  floor : ∀ x, c ≤ f x

/-- The torus derivative words of orders zero, one and two are precisely
the coordinate quantities entering Theorem 2.2. -/
theorem boundedC2_of_jet {f : Field} {M : ℝ} (reg : Regular 2 f) (jets : JetBound 2 f M) :
    SymmetricTransport.BoundedC2 f M where
  regular := reg
  value := jets [] (by decide)
  first := fun i => jets [i] (by simp)
  second := fun i j => jets [i,j] (by simp)

theorem jet_of_boundedC2 {f : Field} {M : ℝ} (D : SymmetricTransport.BoundedC2 f M) :
    JetBound 2 f M := by
  intro I hI
  match I with
  | [] => exact D.value
  | [i] => exact D.first i
  | [i,j] => exact D.second i j
  | i :: j :: k :: J => simp at hI

/-- Both endpoint projectors use the same uniform C² bound. -/
theorem ProjectionData.boundedC2 (N : NormRules) {C K M h : ℝ} {m q : Field}
    (D : ProjectionData K h m q) (hC : 0 ≤ C) (hK : 0 ≤ K) (hh : 0 < h) (hh₁ : h ≤ 1)
    (sharp : ∀ x, |m x-q x| ≤ C*h^6) (bound : interpolationConstant C K+K ≤ M) :
    SymmetricTransport.BoundedC2 m M :=
  boundedC2_of_jet (D.state_regular.of_le (by norm_num)) ((D.c2 N hC hK hh hh₁ sharp).mono le_rfl bound)

/-- Apply the endpoint C², positivity and local kinetic estimates to the
actual normalized density of a convex combination. -/
theorem regular_mixture (N : NormRules) {h t c M : ℝ} {ρ u lo hi : Field} {γ : BlochState}
    (ht : t ∈ Icc (0:ℝ) 1) (affine : ∀ x, normalizedDensity h γ x = (1-t)*lo x+t*hi x)
    (lreg : SymmetricTransport.BoundedC2 lo M) (hreg : SymmetricTransport.BoundedC2 hi M)
    (ll : ∀ x, c ≤ lo x) (hl : ∀ x, c ≤ hi x)
    (treg : SymmetricTransport.BoundedC2 ρ M) (ureg : SymmetricTransport.BoundedC2 u M)
    (tl : ∀ x, c ≤ ρ x)
    (kinetic : ∃ G : SymmetricTransport.OrbitalGradient γ, ∀ᵐ x ∂cellMeasure, G.scaledTau h x ≤ M) :
    SymmetricTransport.Regular h ρ u γ c M := by
  have ha := sub_nonneg.mpr ht.2
  have H : normalizedDensity h γ = (1-t) • lo + t • hi := funext affine
  refine ⟨?_,treg,ureg,?_,tl,kinetic⟩
  · rw [H]
    apply boundedC2_of_jet
    · exact (contDiff_const.mul lreg.regular).add (contDiff_const.mul hreg.regular)
    · exact N.jet_convex lreg.regular hreg.regular (jet_of_boundedC2 lreg) (jet_of_boundedC2 hreg) ha ht.1 (by ring)
  · intro x
    rw [affine]
    linarith only [mul_le_mul_of_nonneg_left (ll x) ha, mul_le_mul_of_nonneg_left (hl x) ht.1]

end Kin.DensityMatching
