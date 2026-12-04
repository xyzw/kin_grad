module

public import Kin.Basic
import Mathlib.Tactic.Linarith

/-! # Momentum-cutoff evolution observable on the full-space Hilbert space -/

@[expose] public section
noncomputable section

open MeasureTheory
namespace Kin.MomentumConfinement

abbrev WaveSpace := Lp ℂ 2 (volume : Measure Momentum)
abbrev WaveOperator := WaveSpace →L[ℂ] WaveSpace

/-- Evolution between the incoming and outgoing momentum cutoffs. The
incoming operator can include the smooth energy cutoff. -/
structure EvolutionPatch where
  physicalPotential : Field
  incomingMultiplier : Momentum → ℝ
  outgoingMultiplier : Momentum → ℝ
  evolve : ℝ → WaveOperator
  time : ℝ
  incoming : WaveOperator
  outgoing : WaveOperator
  contraction : ‖outgoing ∘L (evolve time ∘L incoming)‖ ≤ 1

def EvolutionPatch.cutoffEvolution (W : EvolutionPatch) : WaveOperator :=
  W.outgoing ∘L (W.evolve W.time ∘L W.incoming)

def EvolutionPatch.leakage (W : EvolutionPatch) : ℝ := ‖W.cutoffEvolution‖

/-- Indexing by h allows the potential, patch and observation time to vary. -/
structure PatchFamily where
  Index : ℝ → Type
  patch : ∀ h, Index h → EvolutionPatch

def PatchFamily.leakage (F : PatchFamily) (h : ℝ) : ℝ :=
  sSup (Set.range (fun i => (F.patch h i).leakage))

theorem patch_le_family (F : PatchFamily) (h : ℝ) (i : F.Index h) :
    (F.patch h i).leakage ≤ F.leakage h := by
  apply le_csSup
  · exact ⟨1, Set.forall_mem_range.mpr (fun k => (F.patch h k).contraction)⟩
  · exact Set.mem_range_self i

/-- Unitary change of variables, evolution of the resonant normal form,
and the two enlarged momentum cutoffs. The four contractions used to
compare these operators can be read directly from the packet. -/
structure PreparedPatch (W : EvolutionPatch) where
  conjugator : WaveOperator
  inverseConjugator : WaveOperator
  resonantEvolution : WaveOperator
  enlargedIn : WaveOperator
  enlargedOut : WaveOperator
  evolve_contract : ‖W.evolve W.time‖ ≤ 1
  enlargedIn_contract : ‖enlargedIn‖ ≤ 1
  incoming_contract : ‖W.incoming‖ ≤ 1
  outgoing_contract : ‖W.outgoing‖ ≤ 1
  conjugator_contract : ‖conjugator‖ ≤ 1
  inverse_contract : ‖inverseConjugator‖ ≤ 1
  resonant_contract : ‖resonantEvolution‖ ≤ 1
  enlargedOut_contract : ‖enlargedOut‖ ≤ 1

namespace PreparedPatch

variable {W : EvolutionPatch} (P : PreparedPatch W)

def leftCut : WaveOperator := W.outgoing ∘L P.conjugator
def rightCut : WaveOperator := P.inverseConjugator ∘L W.incoming

def evolutionError : WaveOperator :=
  W.evolve W.time - P.conjugator ∘L (P.resonantEvolution ∘L P.inverseConjugator)

def leftTail : WaveOperator := P.leftCut - P.leftCut ∘L P.enlargedOut
def rightTail : WaveOperator := P.rightCut - P.enlargedIn ∘L P.rightCut

def resonantBlock : WaveOperator := P.enlargedOut ∘L (P.resonantEvolution ∘L P.enlargedIn)

theorem left_contract {A : WaveOperator} (hA : ‖A‖ ≤ 1) (X : WaveOperator) :
    ‖A ∘L X‖ ≤ ‖X‖ := (A.opNorm_comp_le X).trans <| mul_le_of_le_one_left (norm_nonneg _) hA

theorem right_contract {A : WaveOperator} (hA : ‖A‖ ≤ 1) (X : WaveOperator) :
    ‖X ∘L A‖ ≤ ‖X‖ := (X.opNorm_comp_le A).trans <| mul_le_of_le_one_right (norm_nonneg _) hA

/-- Duhamel error, two cutoff tails, and the separated block of the
resonant propagator suffice to control the original propagator. -/
theorem leakage_comparison : W.leakage ≤
    ‖P.evolutionError‖ + ‖P.leftTail‖ + ‖P.rightTail‖ + ‖P.resonantBlock‖ := by
  let L := P.leftCut
  let R := P.rightCut
  let B := P.resonantEvolution
  let X := W.outgoing ∘L (P.evolutionError ∘L W.incoming)
  let Y := P.leftTail ∘L (B ∘L R)
  let Z := (L ∘L P.enlargedOut) ∘L (B ∘L P.rightTail)
  let V := L ∘L (P.resonantBlock ∘L R)
  have he : W.cutoffEvolution = X+Y+Z+V := by
    ext x
    simp [EvolutionPatch.cutoffEvolution,X,Y,Z,V,L,R,B,evolutionError,leftTail,rightTail,
      leftCut,rightCut,resonantBlock]
  have hl : ‖L‖ ≤ 1 := (left_contract P.outgoing_contract _).trans P.conjugator_contract
  have hr : ‖R‖ ≤ 1 := (left_contract P.inverse_contract _).trans P.incoming_contract
  have hx : ‖X‖ ≤ ‖P.evolutionError‖ := (left_contract P.outgoing_contract _).trans
    (right_contract P.incoming_contract _)
  have hy : ‖Y‖ ≤ ‖P.leftTail‖ := right_contract ((left_contract P.resonant_contract R).trans hr) _
  have hz : ‖Z‖ ≤ ‖P.rightTail‖ :=
    (left_contract ((left_contract hl _).trans P.enlargedOut_contract) _).trans
      (left_contract P.resonant_contract _)
  have hv : ‖V‖ ≤ ‖P.resonantBlock‖ := (left_contract hl _).trans (right_contract hr _)
  unfold EvolutionPatch.leakage
  rw [he]
  linarith only [norm_add_le X Y,norm_add_le (X+Y) Z,norm_add_le (X+Y+Z) V,hx,hy,hz,hv]

theorem resonantBlock_bound : ‖P.resonantBlock‖ ≤ 1 :=
  (left_contract P.enlargedOut_contract _).trans
    ((left_contract P.resonant_contract _).trans P.enlargedIn_contract)

theorem evolutionError_bound : ‖P.evolutionError‖ ≤ 2 := by
  have H := (left_contract P.conjugator_contract _).trans
    ((left_contract P.resonant_contract _).trans P.inverse_contract)
  exact (norm_sub_le _ _).trans (by linarith [P.evolve_contract])

theorem tails_bound : ‖P.leftTail‖ + ‖P.rightTail‖ ≤ 4 := by
  have hl : ‖P.leftCut‖ ≤ 1 := (left_contract P.outgoing_contract _).trans P.conjugator_contract
  have hr : ‖P.rightCut‖ ≤ 1 := (left_contract P.inverse_contract _).trans P.incoming_contract
  have h₁ := (right_contract P.enlargedOut_contract P.leftCut).trans hl
  have h₂ := (left_contract P.enlargedIn_contract P.rightCut).trans hr
  unfold leftTail rightTail
  linarith [norm_sub_le P.leftCut (P.leftCut ∘L P.enlargedOut),
    norm_sub_le P.rightCut (P.enlargedIn ∘L P.rightCut)]

end PreparedPatch

end Kin.MomentumConfinement
