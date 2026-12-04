module

public import Kin.Functionals

/-! # The truncated Fermi potential and its pressure coefficients -/

@[expose] public section

noncomputable section

open MeasureTheory
namespace Kin

def fermiField (ρ : Field) : Field := fun x => Coeff.fermiPotential (ρ x)

def compressibility (ρ : Field) : Field := fun x => Coeff.p2 (ρ x) (fermiField ρ x)

def fermiGradSq (ρ : Field) : Field := fun x =>
  Coeff.potentialGradSq (fermiField ρ x) (normalizedGradSq ρ x)

def fermiLaplacian (ρ : Field) : Field := fun x =>
  Coeff.potentialLaplacian (fermiField ρ x) (normalizedLaplacian ρ x) (normalizedGradSq ρ x)

def d₂ (ρ : Field) : Field := fun x =>
  Coeff.densitySecond (ρ x) (fermiField ρ x) (fermiLaplacian ρ x) (fermiGradSq ρ x)

def uncutPotential (h : ℝ) (ρ : Field) : Field := fun x =>
  fermiField ρ x - h^2 * d₂ ρ x / compressibility ρ x

/-- S keeps exactly the frequencies |k| ≤ h^(-δ), including the zero mode. -/
def fourierCut (h δ : ℝ) (v : Field) : Field := fun x =>
  (∑' k : Mode, if frequencySq k ≤ (2 * Real.pi * h^(-δ))^2 then
    fourierCoeff v k * UnitAddTorus.mFourier k x else 0).re

def trialPotential (h δ : ℝ) (ρ : Field) : Field := fourierCut h δ (uncutPotential h ρ)

def freeDensity (u : ℝ) : ℝ := (max u 0)^(3/2 : ℝ) / (6 * Real.pi^2)

def pressure₂ (u : Field) : ℝ :=
  cellIntegral (fun x => Coeff.pressureSecond (freeDensity (u x)) (u x) (gradSq u x))

def pressure₄ (u : Field) : ℝ :=
  cellIntegral (fun x =>
    Coeff.pressureFourth (freeDensity (u x)) (u x) (laplacian u x) (gradSq u x))

def frozen₂ (ρ : Field) : ℝ :=
  -cellIntegral (fun x => Coeff.legendreSecond (ρ x) (normalizedGradSq ρ x))

def frozenFourthDensity (ρ : Field) : Field := fun x =>
  Coeff.pressureFourth (ρ x) (fermiField ρ x) (fermiLaplacian ρ x) (fermiGradSq ρ x)

def localDual (ρ u : Field) : ℝ :=
  cellIntegral (fun x => u x * ρ x) - cellIntegral (fun x => Coeff.freePressure (u x))

def potentialChange (ρ u : Field) : Field := fun x => u x - fermiField ρ x

def discardedTail (h : ℝ) (ρ u : Field) : Field := fun x => u x - uncutPotential h ρ x

def quadraticCost (ρ v : Field) : Field := fun x => compressibility ρ x * (v x)^2 / 2

def firstVariation (ρ u : Field) : Field := fun x => d₂ ρ x * potentialChange ρ u x

def relaxation (ρ : Field) : Field := fun x => (d₂ ρ x)^2 / (2 * compressibility ρ x)

def l2Size (f : Field) : ℝ := Real.sqrt (cellIntegral (fun x => (f x)^2))

def h2Size (f : Field) : ℝ :=
  Real.sqrt (∑' k, (1 + frequencySq k)^2 * ‖fourierCoeff f k‖^2)

def supSize (f : Field) : ℝ := sSup (Set.range (fun x => |f x|))

end Kin
