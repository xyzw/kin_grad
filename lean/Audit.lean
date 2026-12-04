import Kin
import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! Run with `lake env lean Audit.lean` after building the project. -/

open scoped ContDiff

example (u : Kin.Field) : Kin.Smooth u ↔ ContDiff ℝ ∞ (Kin.liftField u) := Iff.rfl

example (g : Kin.PolynomialRegime) : Nonempty (Kin.EnergyWindow g) :=
  Kin.EnergyWindow.nonempty g

example {b : ℝ} (hb : 0 < b) : (Kin.MomentumConfinement.momentumBallCover hb).centers.Nonempty :=
  (Kin.MomentumConfinement.momentumBallCover hb).nonempty

example {γ : Kin.BlochState} (G : Kin.SymmetricTransport.OrbitalGradient γ) :
    Kin.cellIntegral (G.scaledTau 1) = Kin.stateKinetic γ := by
  simpa using G.scaledTau_cell 1

open Kin.LinearResponse in
example {z : ℝ} (hz : 0 ≤ z) (hs : z ≤ 1/2) :
    |(lindhard z)⁻¹ - gradientMultiplier z - (104/945)*z^6| ≤ 10*z^8 :=
  lindhard_sixth_coefficient hz hs

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for path in ← (⟨"Kin"⟩ : System.FilePath).walkDir do
    if path.extension == some "lean" then
      let modName := (path.withExtension "").components.foldl Name.str Name.anonymous
      unless env.header.moduleNames.contains modName do
        throwError "Source module {modName} is missing from the Kin import tree"
  let mut modules : Nat := 0
  let mut declarations : Nat := 0
  let mut theorems : Nat := 0
  let mut used : NameSet := {}
  for i in [:env.header.moduleNames.size] do
    unless (`Kin).isPrefixOf env.header.moduleNames[i]! do continue
    modules := modules + 1
    for ci in env.header.moduleData[i]!.constants do
      declarations := declarations + 1
      if ci.isTheorem then theorems := theorems + 1
      if let .axiomInfo _ := ci then
        throwError "Project axiom {ci.name}"
      for ax in ← collectAxioms ci.name do
        unless allowed.contains ax do
          throwError "{ci.name} depends on unexpected axiom {ax}"
        used := used.insert ax
  if theorems == 0 then throwError "No project theorems found"
  logInfo m!"Checked {declarations} imported declarations ({theorems} theorems) in {modules} Kin modules. Axioms used: {used.toList}."
