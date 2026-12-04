module

public import Kin.Potential
public import Mathlib.Analysis.Real.Pi.Bounds

/-! # The discarded Sobolev tail of the physical Fourier cutoff -/

@[expose] public section
noncomputable section

namespace Kin.FourierTail

/-- The nonnegative part of the Hʲ mode sum outside the threshold used by
`fourierCut`. Frequencies in the unit torus contain the physical factor 2π. -/
def modeMass (h δ j : ℝ) (f : Field) (k : Mode) : ℝ :=
  if frequencySq k ≤ (2*Real.pi*h^(-δ))^2 then 0 else (1+frequencySq k)^j * ‖fourierCoeff f k‖^2

def size (h δ j : ℝ) (f : Field) : ℝ := Real.sqrt (∑' k : Mode, modeMass h δ j f k)

/-- Each discarded Hʲ weight is at most h^{2δ(s−j)} times its Hˢ weight. -/
theorem mode_le {h δ j s : ℝ} (hh : 0 < h) (hj : j ≤ s) (f : Field) (k : Mode) :
    modeMass h δ j f k ≤ (h^(δ*(s-j)))^2 * ((1+frequencySq k)^s * ‖fourierCoeff f k‖^2) := by
  let X := 1+frequencySq k
  have hk : 0 ≤ frequencySq k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hX : 0 < X := by dsimp [X]; linarith
  let a := h^(δ*(s-j))
  let b := h^(-δ)
  have hb : 0 < b := Real.rpow_pos_of_pos hh _
  have hg : 0 ≤ s-j := sub_nonneg.mpr hj
  unfold modeMass
  split
  · exact mul_nonneg (sq_nonneg _) (mul_nonneg (Real.rpow_nonneg hX.le _) (sq_nonneg _))
  rename_i hhigh
  have hxb : b^2 ≤ X := by
    have hb' : b ≤ 2*Real.pi*b := le_mul_of_one_le_left hb.le (by linarith [Real.pi_gt_three])
    have hb₂ := pow_le_pow_left₀ hb.le hb' 2
    change ¬ frequencySq k ≤ (2*Real.pi*b)^2 at hhigh
    dsimp [X]
    linarith [lt_of_not_ge hhigh]
  have pw := Real.rpow_le_rpow (sq_nonneg b) hxb hg
  have inv : a^2*(b^2)^(s-j)=1 := by
    dsimp [a,b]
    simp only [← Real.rpow_two, ← Real.rpow_mul hh.le, ← Real.rpow_add hh]
    rw [show δ*(s-j)*2+(-δ*2)*(s-j) = 0 by ring, Real.rpow_zero]
  have one : 1 ≤ a^2*X^(s-j) := inv ▸ mul_le_mul_of_nonneg_left pw (sq_nonneg a)
  have w : X^j ≤ a^2*X^s := calc
    _ = X^j*1 := (mul_one _).symm
    _ ≤ X^j*(a^2*X^(s-j)) := mul_le_mul_of_nonneg_left one (Real.rpow_nonneg hX.le j)
    _ = a^2*(X^j*X^(s-j)) := by ring
    _ = _ := by rw [← Real.rpow_add hX]; congr 2; ring
  exact (mul_le_mul_of_nonneg_right w (sq_nonneg ‖fourierCoeff f k‖)).trans_eq (by ring)

/-- Parseval tail recovery from the actual high-frequency sum. -/
theorem size_le {h δ j s R : ℝ} {f : Field} (hh : 0 < h) (hj : j ≤ s)
    (hf : InSobolevBall s R f) : size h δ j f ≤ h^(δ*(s-j)) *
      Real.sqrt (∑' k : Mode, (1+frequencySq k)^s * ‖fourierCoeff f k‖^2) := by
  let W := fun k : Mode => (1+frequencySq k)^s * ‖fourierCoeff f k‖^2
  let a := h^(δ*(s-j))
  have ha : 0 ≤ a := Real.rpow_nonneg hh.le _
  have hW : Summable W := hf.2.1
  have hsum : Summable (fun k => a^2*W k) := hW.mul_left _
  have hpos (k : Mode) : 0 ≤ modeMass h δ j f k := by
    unfold modeMass; split
    · rfl
    · exact mul_nonneg (Real.rpow_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => sq_nonneg _)) _) (sq_nonneg _)
  have hb (k : Mode) : modeMass h δ j f k ≤ a^2*W k := mode_le hh hj _ _
  have ht := (hsum.of_nonneg_of_le hpos hb).tsum_le_tsum hb hsum
  rw [tsum_mul_left] at ht
  exact (Real.sqrt_le_sqrt ht).trans_eq (by rw [Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha])

end Kin.FourierTail
