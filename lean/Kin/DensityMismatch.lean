module

public import Kin.FourierTail
public import Kin.LocalSpectralMeasure
public import Kin.FermiField
public import Kin.Variational

/-! # Matching the trial density in Steps 1 and 2 of Theorem 1.1

The norms use the probability Haar measure of the physical unit torus.
Fourier truncation applies separately to the local Fermi potential and its
second-order correction. The sharp spectral estimate and a fourth-derivative
elliptic kernel bound are combined at interpolation length `h² √h`. -/

@[expose] public section
noncomputable section

open MeasureTheory
namespace Kin.DensityMatching

abbrev Regular (n : ℕ) (f : Field) := ContDiff ℝ (n : ℕ) (liftField f)

def gradientSize (f : Field) : ℝ := Real.sqrt (cellIntegral (gradSq f))
def component (j : Fin 2) (f : Field) : ℝ := if j = 0 then l2Size f else gradientSize f
def weightedSize (h : ℝ) (f : Field) : ℝ := l2Size f + h * gradientSize f

theorem weightedSize_densityMismatch (h : ℝ) (ρ : Field) (γ : BlochState) :
    weightedSize h (normalizedDensity h γ - ρ) = densityMismatch h ρ γ := rfl

def word : List (Fin 3) → Field → Field
  | [], f => f
  | i :: I, f => partialD i (word I f)

def JetBound (n : ℕ) (f : Field) (b : ℝ) : Prop :=
  ∀ I : List (Fin 3), I.length ≤ n → ∀ x, |word I f x| ≤ b

structure Estimate (j : Fin 2) (f : Field) (b : ℝ) : Prop where
  regular : Regular 1 f
  le : component j f ≤ b

/-- General torus Minkowski, the coordinate derivative rules, and the
scaled fourth-order interpolation inequality. The radius is arbitrary. -/
structure NormRules : Prop where
  minkowski : ∀ {f g : Field}, Regular 1 f → Regular 1 g → ∀ j,
    component j (f+g) ≤ component j f + component j g
  scale : ∀ {f : Field}, Regular 1 f → ∀ (j : Fin 2) (a : ℝ),
    component j (a • f) = |a| * component j f
  jet_to_component : ∀ {f : Field} {b : ℝ}, Regular 1 f → ∀ j : Fin 2,
    JetBound j.val f b → component j f ≤ 3*b
  mean_difference : ∀ {f g : Field}, Regular 1 f → Regular 1 g →
    |cellIntegral f - cellIntegral g| ≤ l2Size (f-g)
  word_affine : ∀ {n : ℕ} {f g : Field}, Regular n f → Regular n g →
    ∀ a b : ℝ, ∀ I : List (Fin 3), I.length ≤ n → ∀ x,
    word I (a • f + b • g) x = a*word I f x + b*word I g x
  interpolate : ∀ {f : Field}, Regular 4 f → ∀ {b d r : ℝ},
    JetBound 0 f b → JetBound 4 f d → 0 < r → r ≤ 1 →
    ∀ I : List (Fin 3), 1 ≤ I.length → I.length ≤ 2 → ∀ x,
      r^I.length * |word I f x| ≤ 32*(b+r^4*d)

private theorem regular_add {n : ℕ} {f g : Field} (hf : Regular n f) (hg : Regular n g) :
    Regular n (f+g) := hf.add hg

private theorem regular_scale {n : ℕ} {f : Field} (hf : Regular n f) (a : ℝ) :
    Regular n (a • f) := contDiff_const.mul hf

theorem Estimate.add (N : NormRules) {j : Fin 2} {f g : Field} {a b : ℝ}
    (hf : Estimate j f a) (hg : Estimate j g b) : Estimate j (f+g) (a+b) :=
  ⟨regular_add hf.regular hg.regular,
    (N.minkowski hf.regular hg.regular j).trans (add_le_add hf.le hg.le)⟩

theorem Estimate.smul (N : NormRules) {j : Fin 2} {f : Field} {b : ℝ}
    (hf : Estimate j f b) (a : ℝ) : Estimate j (a • f) (|a| * b) := by
  refine ⟨regular_scale hf.regular a, ?_⟩
  rw [N.scale hf.regular]
  exact mul_le_mul_of_nonneg_left hf.le (abs_nonneg _)

theorem Estimate.mono {j : Fin 2} {f : Field} {a b : ℝ} (hf : Estimate j f a)
    (hab : a ≤ b) : Estimate j f b := ⟨hf.regular, hf.le.trans hab⟩

theorem NormRules.weighted_convex (N : NormRules) {h a b : ℝ} {f g : Field}
    (hh : 0 ≤ h) (ha : 0 ≤ a) (hb : 0 ≤ b) (hf : Regular 1 f) (hg : Regular 1 g) :
    weightedSize h (a • f + b • g) ≤ a*weightedSize h f + b*weightedSize h g := by
  have st (j : Fin 2) := N.minkowski (regular_scale hf a) (regular_scale hg b) j
  simp only [N.scale hf, N.scale hg, abs_of_nonneg ha, abs_of_nonneg hb] at st
  have h₀ := st 0
  have h₁ := st 1
  change l2Size _ ≤ a*l2Size _ + b*l2Size _ at h₀
  change gradientSize _ ≤ a*gradientSize _ + b*gradientSize _ at h₁
  unfold weightedSize
  linarith only [h₀, mul_le_mul_of_nonneg_left h₁ hh]

def sobolevSize (s : ℝ) (f : Field) : ℝ :=
  Real.sqrt (∑' k : Mode, (1+frequencySq k)^s * ‖fourierCoeff f k‖^2)

def correction (ρ : Field) : Field := fun x => -d₂ ρ x / compressibility ρ x

def taylorError (h : ℝ) (ρ : Field) : Field := fun x =>
  freeDensity (uncutPotential h ρ x) - freeDensity (fermiField ρ x) -
    compressibility ρ x * (uncutPotential h ρ x - fermiField ρ x)

def leading (u : Field) : Field := fun x => freeDensity (u x)

/-- Sobolev composition, the Fourier tail estimate for each of the two
summands, and the separate smooth multiplier estimates on a positive set.
The Taylor remainder in `leading_taylor` has its linear term removed. -/
structure CutoffData (A θ δ s h : ℝ) (ρ u : Field) : Prop where
  sobolev_order : 5 ≤ s
  positive : ∀ x, 0 < ρ x
  partials : HasSecondPartials ρ
  composition : ∃ c : ℝ,
    InSobolevBall s (A*h^θ) (fun x => fermiField ρ x - c) ∧
    InSobolevBall (s-2) (A*h^θ) (correction ρ) ∧
    ∀ j : ℕ, j ≤ 3 → sobolevSize j (discardedTail h ρ u) ≤
      FourierTail.size h δ j (fun x => fermiField ρ x-c) +
      h^2 * FourierTail.size h δ j (correction ρ)
  leading_taylor : ∀ j, Estimate j (taylorError h ρ) (A*h^4)
  leading_lipschitz : ∀ j : Fin 2, Estimate j (leading u - leading (uncutPotential h ρ))
    (A*sobolevSize j.val (discardedTail h ρ u))
  second_lipschitz : ∀ j : Fin 2, Estimate j (localDensity₂ u - localDensity₂ (uncutPotential h ρ))
    (A*sobolevSize (j.val+2 : ℕ) (discardedTail h ρ u))
  second_correction : ∀ j, Estimate j (localDensity₂ (uncutPotential h ρ) - localDensity₂ (fermiField ρ))
    (A*h^2)
  fourth : ∀ j, Estimate j (localDensity₄ u) A

private theorem correction_cancels {ρ : Field} (hp : ∀x, 0 < ρ x) (hd : HasSecondPartials ρ)
    (h : ℝ) (x : Torus) : compressibility ρ x * (uncutPotential h ρ x - fermiField ρ x) +
      h^2 * localDensity₂ (fermiField ρ) x = 0 := by
  have hc : 0 < compressibility ρ x := div_pos (by linarith [hp x] : 0 < 3*ρ x)
    (mul_pos (by norm_num) (Coeff.fermiPotential_pos (hp x)))
  have he : localDensity₂ (fermiField ρ) x = d₂ ρ x := by
    simp only [localDensity₂, d₂, heatSecond, Coeff.densitySecond]
    rw [laplacian_fermi hp hd, gradSq_fermi hp hd.first,
      show freeDensity (fermiField ρ x) = ρ x from freeDensity_fermi (hp x)]
    ring
  rw [he]
  unfold uncutPotential
  field_simp [hc.ne']
  ring

/-- The two summands in the discarded tail carry different input regularities.
The factor h² in the correction recovers the difference of two derivatives. -/
theorem two_term_tail_bound {A θ δ s h c j : ℝ} {ρ u : Field}
    (hbase : InSobolevBall s (A*h^θ) (fun x => fermiField ρ x-c))
    (hcorr : InSobolevBall (s-2) (A*h^θ) (correction ρ)) (hh : 0 < h) (hj : j ≤ s-2)
    (hmodes : sobolevSize j (discardedTail h ρ u) ≤
      FourierTail.size h δ j (fun x => fermiField ρ x-c) + h^2 * FourierTail.size h δ j (correction ρ)) :
    sobolevSize j (discardedTail h ρ u) ≤ A*h^(θ+δ*(s-j))*(1+h^(2-2*δ)) := by
  have hf := (FourierTail.size_le (δ := δ) (j := j) hh (by linarith : j ≤ s) hbase).trans
    (mul_le_mul_of_nonneg_left hbase.2.2 (Real.rpow_nonneg hh.le _))
  have hg := (FourierTail.size_le (δ := δ) (j := j) hh hj hcorr).trans
    (mul_le_mul_of_nonneg_left hcorr.2.2 (Real.rpow_nonneg hh.le _))
  refine (hmodes.trans (add_le_add hf (mul_le_mul_of_nonneg_left hg (sq_nonneg h)))).trans_eq ?_
  have h₁ : h^(δ*(s-j))*h^θ = h^(θ+δ*(s-j)) := by rw [← Real.rpow_add hh,add_comm]
  have h₂ : h^2*h^(δ*(s-2-j))*h^θ = h^(θ+δ*(s-j))*h^(2-2*δ) := by
    rw [← Real.rpow_two h,← Real.rpow_add hh,← Real.rpow_add hh,← Real.rpow_add hh]
    congr 1
    ring
  linear_combination A*h₁ + A*h₂

/-- Under the cutoff restriction the discarded Hʲ norm is O(h^(3-jδ)). -/
theorem tail_of_mode_estimate {A θ δ s h c j : ℝ} {ρ u : Field}
    (hbase : InSobolevBall s (A*h^θ) (fun x => fermiField ρ x-c))
    (hcorr : InSobolevBall (s-2) (A*h^θ) (correction ρ))
    (hA : 0 ≤ A) (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : δ ≤ 1) (hs : 3 ≤ θ+δ*s) (hj : j ≤ s-2)
    (hmodes : sobolevSize j (discardedTail h ρ u) ≤
      FourierTail.size h δ j (fun x => fermiField ρ x-c) + h^2 * FourierTail.size h δ j (correction ρ)) :
    sobolevSize j (discardedTail h ρ u) ≤ 2*A*h^(3-j*δ) := by
  apply (two_term_tail_bound hbase hcorr hh hj hmodes).trans
  have he : h^(θ+δ*(s-j)) ≤ h^(3-j*δ) :=
    Real.rpow_le_rpow_of_exponent_ge hh hh₁ (by linarith)
  have hc : h^(2-2*δ) ≤ 1 := Real.rpow_le_one hh.le hh₁ (by linarith)
  calc
    _ ≤ (A*h^(3-j*δ))*2 := mul_le_mul (mul_le_mul_of_nonneg_left he hA)
      (by linarith) (by positivity) (by positivity)
    _ = _ := by ring

theorem CutoffData.tail {A θ δ s h : ℝ} {ρ u : Field} (D : CutoffData A θ δ s h ρ u)
    (hA : 0 ≤ A) (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : δ ≤ 1) (hs : 3 ≤ θ+δ*s)
    (j : ℕ) (hj : j ≤ 3) : sobolevSize j (discardedTail h ρ u) ≤ 2*A*h^(3-(j:ℝ)*δ) := by
  obtain ⟨_,hb,hc,hm⟩ := D.composition
  have hj' : (j:ℝ) ≤ 3 := by exact_mod_cast hj
  exact tail_of_mode_estimate hb hc hA hh hh₁ hδ hs (by linarith [D.sobolev_order]) (hm j hj)

def centralConstant (A : ℝ) : ℝ := 4*A^2 + 3*A

private theorem CutoffData.central_estimate (N : NormRules) {A θ δ s h : ℝ} {ρ u : Field}
    (D : CutoffData A θ δ s h ρ u) (j : Fin 2) :
    Estimate j (spectralPolynomial .density h u - ρ)
      (A*h^4 + A*sobolevSize j.val (discardedTail h ρ u) +
       |h^2| * (A*sobolevSize (j.val+2 : ℕ) (discardedTail h ρ u)) +
       |h^2| * (A*h^2) + |h^4| * A) := by
  let w := uncutPotential h ρ
  have he := (((((D.leading_taylor j).add N (D.leading_lipschitz j)).add N
    ((D.second_lipschitz j).smul N (h^2))).add N
    ((D.second_correction j).smul N (h^2))).add N ((D.fourth j).smul N (h^4)))
  have eqf : taylorError h ρ + (leading u-leading w) + h^2 • (localDensity₂ u-localDensity₂ w) +
      h^2 • (localDensity₂ w-localDensity₂ (fermiField ρ)) + h^4 • localDensity₄ u =
      spectralPolynomial .density h u - ρ := by
    funext x
    have hc := correction_cancels D.positive D.partials h x
    have hf := freeDensity_fermi (D.positive x)
    dsimp [taylorError,leading,spectralPolynomial,w,fermiField] at hc hf ⊢
    linarith only [hc,hf]
  change Estimate j (taylorError h ρ + (leading u-leading w) + h^2 • (localDensity₂ u-localDensity₂ w) +
    h^2 • (localDensity₂ w-localDensity₂ (fermiField ρ)) + h^4 • localDensity₄ u) _ at he
  rw [eqf] at he
  exact he

/-- After multiplying derivative order `j` by hʲ both Fourier tails cost
O(h³). The first-order Taylor term cancels the Fermi-field density correction. -/
theorem central_component (N : NormRules) {A θ δ s h : ℝ} {ρ u : Field}
    (D : CutoffData A θ δ s h ρ u) (hA : 0 ≤ A) (hh : 0 < h) (hh₁ : h ≤ 1)
    (hδ : δ ≤ 1) (hs : 3 ≤ θ+δ*s) (j : Fin 2) :
    h^j.val * component j (spectralPolynomial .density h u - ρ) ≤ centralConstant A*h^3 := by
  let d := discardedTail h ρ u
  have he := D.central_estimate N j
  have e := mul_le_mul_of_nonneg_left he.le (pow_nonneg hh.le j.val)
  rw [abs_of_nonneg (sq_nonneg h), abs_of_nonneg (by positivity : 0 ≤ h^4)] at e
  have tail (k : ℕ) (hk : k ≤ 3) : h^k * sobolevSize k d ≤ 2*A*h^3 := by
    have H := mul_le_mul_of_nonneg_left (D.tail hA hh hh₁ hδ hs k hk) (pow_nonneg hh.le k)
    have ex : (3:ℝ) ≤ k + (3-(k:ℝ)*δ) := by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (sub_nonneg.mpr hδ)]
    have r := Real.rpow_le_rpow_of_exponent_ge hh hh₁ ex
    rw [Real.rpow_add hh, Real.rpow_natCast] at r
    dsimp [d]
    calc
      _ ≤ _ := H
      _ = 2*A*(h^k*h^(3-(k:ℝ)*δ)) := by ring
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left r (by positivity : 0 ≤ 2*A)
  have t₀ := mul_le_mul_of_nonneg_left (tail j.val (by omega)) hA
  have t₂ := mul_le_mul_of_nonneg_left (tail (j.val+2) (by omega)) hA
  rw [pow_add] at t₂
  have small : h^j.val*h^4 ≤ h^3 := calc
    _ = h^(j.val+4) := (pow_add ..).symm
    _ ≤ _ := pow_le_pow_of_le_one hh.le hh₁ (by omega)
  have ts := mul_le_mul_of_nonneg_left small hA
  change h^j.val * component j (spectralPolynomial .density h u - ρ) ≤ _
  unfold centralConstant
  dsimp only [d] at t₀ t₂
  linarith only [e,t₀,t₂,ts]


/-- Upper bounds on spatial derivatives of the actual normalized projector
and its smooth density polynomial. The spectral accuracy in C⁰ is supplied
separately by Theorem 2.6. -/
structure ProjectionData (K h : ℝ) (m q : Field) : Prop where
  state_regular : Regular 4 m
  symbol_regular : Regular 4 q
  state_kernel : JetBound 4 m (K/h^4)
  symbol_jet : JetBound 4 q K

private theorem word_sub (N : NormRules) {f g : Field} {n : ℕ} (hf : Regular n f)
    (hg : Regular n g) {I : List (Fin 3)} (hI : I.length ≤ n) (x : Torus) :
    word I (f-g) x = word I f x - word I g x := by
  have H := N.word_affine hf hg 1 (-1) I hI x
  simpa [sub_eq_add_neg] using H

theorem NormRules.jet_convex (N : NormRules) {f g : Field} {n : ℕ} {a b C : ℝ}
    (hf : Regular n f) (hg : Regular n g) (fC : JetBound n f C) (gC : JetBound n g C)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) : JetBound n (a • f+b • g) C := by
  intro I hI x
  rw [N.word_affine hf hg _ _ I hI x]
  calc
    _ ≤ |a*word I f x| + |b*word I g x| := abs_add_le ..
    _ ≤ a*C + b*C := by
      rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]
      exact add_le_add (mul_le_mul_of_nonneg_left (fC I hI x) ha) (mul_le_mul_of_nonneg_left (gC I hI x) hb)
    _ = _ := by rw [←add_mul,hab,one_mul]

theorem JetBound.mono {f : Field} {j k : ℕ} {a b : ℝ} (H : JetBound k f a)
    (hj : j ≤ k) (hab : a ≤ b) : JetBound j f b := fun I hI x => (H I (hI.trans hj) x).trans hab

def interpolationConstant (C K : ℝ) : ℝ := 32*(C+2*K)+C

/-- The order-h⁶ scalar estimate and order-h⁻⁴ kernel derivative bound give
order h^(7/2) for the first derivatives and order h for the second. -/
theorem ProjectionData.interpolation (N : NormRules) {C K h : ℝ} {m q : Field}
    (D : ProjectionData K h m q) (hC : 0 ≤ C) (hK : 0 ≤ K) (hh : 0 < h) (hh₁ : h ≤ 1)
    (sharp : ∀ x, |m x-q x| ≤ C*h^6) :
    JetBound 1 (m-q) (interpolationConstant C K*(h^3*Real.sqrt h)) ∧
    JetBound 2 (m-q) (interpolationConstant C K*h) := by
  let r := h^2*Real.sqrt h
  let B := interpolationConstant C K
  have hB : 0 ≤ B := by dsimp [B,interpolationConstant]; positivity
  have hCB : C ≤ B := by dsimp [B,interpolationConstant]; linarith
  have hs : 0 ≤ Real.sqrt h := Real.sqrt_nonneg _
  have hs₂ := Real.sq_sqrt hh.le
  have hs₁ : Real.sqrt h ≤ 1 := Real.sqrt_le_one.mpr hh₁
  have hr : 0 < r := mul_pos (sq_pos_of_pos hh) (Real.sqrt_pos.mpr hh)
  have hr₁ : r ≤ 1 := (mul_le_mul_of_nonneg_right (pow_le_one₀ hh.le hh₁) hs).trans (by simpa using hs₁)
  have hr₂ : r^2 = h^5 := by dsimp [r]; rw [mul_pow,hs₂]; ring
  have hr₄ : r^4 = h^10 := by calc r^4 = (r^2)^2 := by ring
                                  _ = h^10 := by rw [hr₂]; ring
  have zr : JetBound 0 (m-q) (C*h^6) := by
    intro I hI x
    have he : I = [] := List.length_eq_zero_iff.mp (by omega)
    simpa [he,word] using sharp x
  have fr : JetBound 4 (m-q) (K/h^4 + K) := by
    intro I hI x
    rw [word_sub N D.state_regular D.symbol_regular hI]
    exact (abs_sub _ _).trans (add_le_add (D.state_kernel I hI x) (D.symbol_jet I hI x))
  have central : 32*(C*h^6+r^4*(K/h^4+K)) ≤ B*h^6 := by
    rw [hr₄]
    have he : h^10*(K/h^4+K) = K*h^6+K*h^10 := by field_simp
    have h₁₀ := pow_le_pow_of_le_one hh.le hh₁ (by decide : 6 ≤ 10)
    dsimp [B, interpolationConstant]
    rw [he]
    linarith [mul_le_mul_of_nonneg_left h₁₀ hK, mul_nonneg hC (pow_nonneg hh.le 6)]
  have di {I : List (Fin 3)} (h₁ : 1 ≤ I.length) (h₂ : I.length ≤ 2) (x : Torus) :=
    (N.interpolate (f := m-q) (D.state_regular.sub D.symbol_regular) zr fr hr hr₁ I h₁ h₂ x).trans central
  have a : ∀ I : List (Fin 3), I.length ≤ 1 → ∀x, |word I (m-q) x| ≤ B*(h^3*Real.sqrt h) := by
    intro I hi x
    by_cases hz : I.length = 0
    · have hsmall : h^6 ≤ h^3*Real.sqrt h := calc
        _ ≤ h^4 := pow_le_pow_of_le_one hh.le hh₁ (by decide)
        _ = h^3*h := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (by nlinarith [mul_nonneg hh.le (sub_nonneg.mpr hh₁)])) (by positivity)
      exact (zr I (by omega) x).trans ((mul_le_mul_of_nonneg_right hCB (pow_nonneg hh.le _)).trans
        (mul_le_mul_of_nonneg_left hsmall hB))
    · have H := di (I:=I) (by omega) (by omega) x
      rw [show I.length=1 by omega, pow_one] at H
      apply le_of_mul_le_mul_left (a := r) _ hr
      calc
        _ ≤ _ := H
        _ = r*(B*(h^3*Real.sqrt h)) := by dsimp [r]; nlinarith only [congrArg (fun y => B*h^5*y) hs₂]
  refine ⟨a,?_⟩
  intro I hi x
  by_cases hI : I.length ≤ 1
  · have hs' : h^3*Real.sqrt h ≤ h := (mul_le_mul_of_nonneg_left hs₁ (pow_nonneg hh.le _)).trans (by
      simpa using pow_le_pow_of_le_one hh.le hh₁ (by decide : 1 ≤ 3))
    exact (a I hI x).trans (mul_le_mul_of_nonneg_left hs' hB)
  · have H := di (I:=I) (by omega) hi x
    rw [show I.length=2 by omega,hr₂] at H
    apply le_of_mul_le_mul_left (a := h^5) _ (pow_pos hh _)
    calc _ ≤ _ := H
         _ = h^5*(B*h) := by ring

/-- A common physical C² bound on an endpoint density. -/
theorem ProjectionData.c2 (N : NormRules) {C K h : ℝ} {m q : Field}
    (D : ProjectionData K h m q) (hC : 0 ≤ C) (hK : 0 ≤ K) (hh : 0 < h) (hh₁ : h ≤ 1)
    (sharp : ∀ x, |m x-q x| ≤ C*h^6) : JetBound 2 m (interpolationConstant C K+K) := by
  have H := (D.interpolation N hC hK hh hh₁ sharp).2
  intro I hi x
  have e := word_sub N D.state_regular D.symbol_regular (show I.length ≤ 4 by omega) x
  have a := H I hi x
  rw [e] at a
  apply (abs_le.mpr ⟨?_,?_⟩)
  all_goals
    have b := D.symbol_jet I (by omega) x
    have hb : 0 ≤ interpolationConstant C K := by unfold interpolationConstant; positivity
    have t := mul_le_mul_of_nonneg_left hh₁ hb
    linarith [(abs_le.mp a).1,(abs_le.mp a).2,(abs_le.mp b).1,(abs_le.mp b).2]

def shiftedConstant (A C K L Λ : ℝ) : ℝ := 2*(centralConstant A + L*Λ + 3*interpolationConstant C K)

/-- Step 2 for an arbitrary shifted density m. In applications m is the
normalized diagonal of the Fermi projection at energy E. The slope bound
here concerns only the smooth polynomial. -/
theorem shifted (N : NormRules) {A C K L Λ θ δ s h E : ℝ} {m ρ u : Field}
    (D : CutoffData A θ δ s h ρ u)
    (P : ProjectionData K h m (spectralPolynomial .density h (fun x => u x+E)))
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hK : 0 ≤ K) (hL : 0 ≤ L)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : δ ≤ 1) (hs : 3 ≤ θ+δ*s) (hE : |E| ≤ Λ*h^3)
    (variation : ∀ j, Estimate j (spectralPolynomial .density h (fun x => u x+E) -
      spectralPolynomial .density h u) (L*|E|))
    (sharp : ∀x, |m x - spectralPolynomial .density h (fun y => u y+E) x| ≤ C*h^6) :
    weightedSize h (m-ρ) ≤ shiftedConstant A C K L Λ*h^3 := by
  let B := interpolationConstant C K
  let q := spectralPolynomial .density h (fun x => u x+E)
  let q₀ := spectralPolynomial .density h u
  have hB : 0 ≤ B := by dsimp [B, interpolationConstant]; positivity
  have H := (P.interpolation N hC hK hh hh₁ sharp).1
  have cr : Regular 1 (m-q) := (P.state_regular.sub P.symbol_regular).of_le (by norm_num)
  have bound (j : Fin 2) : h^j.val * component j (m-ρ) ≤
      (centralConstant A+L*Λ+3*B)*h^3 := by
    have b : B*(h^3*Real.sqrt h) ≤ B*h^3 := by
      simpa using mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_one.mpr hh₁) (pow_nonneg hh.le 3)) hB
    have mr : Estimate j (m-q) (3*(B*h^3)) := ⟨cr,N.jet_to_component cr j
      (JetBound.mono H (by omega) b)⟩
    have st := (N.minkowski (regular_add mr.regular (variation j).regular) (D.central_estimate N j).regular j).trans
      (add_le_add_left ((N.minkowski mr.regular (variation j).regular j).trans (add_le_add mr.le (variation j).le)) _)
    change component j ((m-q)+(q-q₀)+(q₀-ρ)) ≤ _ at st
    rw [show (m-q)+(q-q₀)+(q₀-ρ) = m-ρ by abel] at st
    have a₀ := central_component N D hA hh hh₁ hδ hs j
    have a₁ := mul_le_mul_of_nonneg_left st (pow_nonneg hh.le j.val)
    have hj : h^j.val ≤ 1 := pow_le_one₀ hh.le hh₁
    have b₁ := mul_le_mul_of_nonneg_right hj (by positivity : 0 ≤ 3*(B*h^3)+L*|E|)
    have b₂ := mul_le_mul_of_nonneg_left hE hL
    linarith only [a₀,a₁,b₁,b₂]
  have h₀ := bound 0
  have h₁ := bound 1
  simp only [Fin.val_zero,pow_zero,one_mul] at h₀
  simp only [Fin.val_one,pow_one] at h₁
  unfold weightedSize shiftedConstant
  change l2Size (m-ρ) ≤ _ at h₀
  change h*gradientSize (m-ρ) ≤ _ at h₁
  dsimp only [B] at h₀ h₁
  linarith only [h₀,h₁]

/-- The uniform positive lower bound for each actual Fermi density follows
from positivity of its smooth coefficient sum and the sharp C⁰ estimate. -/
theorem lower_of_sharp {m q : Field} {c C h : ℝ} (symbol : ∀ x, 2*c ≤ q x)
    (sharp : ∀ x, |m x-q x| ≤ C*h^6) (small : C*h^6 ≤ c) : ∀ x, c ≤ m x := by
  intro x
  linarith [(abs_le.mp (sharp x)).1, symbol x]

end Kin.DensityMatching
