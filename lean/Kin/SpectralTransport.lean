module

public import Kin.Regime
public import Kin.ShellCounts
public import Kin.FermiKinetics
public import Kin.ProjectorDilation
public import Kin.TrialRegularity
public import Kin.ShiftSensitivity

/-! # Constructing the trial states in Step 2 of Theorem 1.1 -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology
namespace Kin

/-- Smooth Sobolev and coefficient estimates at the Fourier cutoff, before
any spectral window is chosen. -/
structure TrialCoefficientData (A : ℝ) (p : Regime) (δ h : ℝ) (ρ u : Field) : Prop where
  cutoff : DensityMatching.CutoffData A p.θ δ p.s h ρ u
  jet : DensityJetBound A u
  target : SymmetricTransport.BoundedC2 ρ A
  potential : SymmetricTransport.BoundedC2 u A

/-- The diagonal and mixed-derivative kernel bounds of Appendix A and
ordinary derivatives of the explicit smooth coefficient polynomial. Only
the upper projector needs a local kinetic bound. -/
structure TrialKernelData (K Λ h : ℝ) (u : Field) {S : PressureEigenfamily h u}
    (D : FermiMixture.BandFacts S) : Prop where
  diagonal : ∀ E, |E| ≤ Λ*h^3 → DensityMatching.ProjectionData K h
    (normalizedDensity h (D.projector E)) (spectralPolynomial .density h (fun x => u x+E))
  energy : DensityMatching.EnergyDerivativeBounds K (Λ*h^3) h u
  kinetic : ∃ G : SymmetricTransport.OrbitalGradient (D.projector (Λ*h^3)),
    ∀ᵐ x ∂cellMeasure, FermiMixture.kineticMass G h x ≤ ENNReal.ofReal K

/-- Appendix A at parameter h^(1-δ), together with the kernel dilation
identity for the real part of the upper projector's two-point kernel. -/
structure RescaledTrialKernelData (K Λ δ h : ℝ) (u : Field) {S : PressureEigenfamily h u}
    (D : FermiMixture.BandFacts S) : Prop where
  state_regular : ∀ E, |E| ≤ Λ*h^3 → DensityMatching.Regular 4 (normalizedDensity h (D.projector E))
  elliptic : ∀ E, |E| ≤ Λ*h^3 → ∀ I : List (Fin 3), I.length ≤ 4 → ∀ y : Momentum,
    |ProjectorDilation.coordWord I
      (fun z => liftField (normalizedDensity h (D.projector E)) (h^δ • z)) y| ≤ K/(h^(1-δ))^I.length
  symbol : ∀ E, |E| ≤ Λ*h^3 →
    let q := spectralPolynomial .density h (fun x => u x+E)
    DensityMatching.Regular 4 q ∧ DensityMatching.JetBound 4 q K
  energy : DensityMatching.EnergyDerivativeBounds K (Λ*h^3) h u
  kinetic : ∃ (G : SymmetricTransport.OrbitalGradient (D.projector (Λ*h^3)))
      (k : Momentum → Momentum → ℝ),
    (∀ᵐ x ∂cellMeasure, FermiMixture.kineticMass G 1 x =
      ENNReal.ofReal (ProjectorDilation.mixedDiagonal (ProjectorDilation.physicalKernel (h^δ) k)
        (ProjectorDilation.cellPoint x))) ∧
    ∀ y, ProjectorDilation.mixedDiagonal k y ≤ K/(h^(1-δ))^5

theorem RescaledTrialKernelData.physical {K Λ δ h : ℝ} {u : Field} {S : PressureEigenfamily h u}
    {D : FermiMixture.BandFacts S} (R : RescaledTrialKernelData K Λ δ h u D)
    (hh : 0 < h) (hh₁ : h ≤ 1) : TrialKernelData K Λ h u D := by
  obtain ⟨G, kernel, identity, bound⟩ := R.kinetic
  refine ⟨?_, R.energy, ⟨G, ProjectorDilation.physical_kinetic G hh kernel identity bound⟩⟩
  intro E hE
  exact ⟨R.state_regular E hE, (R.symbol E hE).1,
    ProjectorDilation.physical_jet hh hh₁ (R.elliptic E hE), (R.symbol E hE).2⟩

/-- Background analytic results used to construct the Fermi trial states.
Their mass, excess, mismatch and transport second difference are derived below. -/
structure TrialAnalyticInputs : Prop where
  norms : DensityMatching.NormRules
  band : ∀ {h u}, 0 < h → Smooth u → ∀ S : PressureEigenfamily h u,
    SpectralTraceFacts S → FermiMixture.BandFacts S
  rescaled_kernels : ∀ (p : Regime) (δ : ℝ), CutoffRange p δ → ∀ Λ > (0:ℝ), ∃ K ≥ (0:ℝ),
    OnBall p (fun h ρ => ∀ {S : PressureEigenfamily h (trialPotential h δ ρ)}
      (D : FermiMixture.BandFacts S), RescaledTrialKernelData K Λ δ h (trialPotential h δ ρ) D)
  transport : ∀ c M : ℝ, 0 < c → 0 ≤ M → Nonempty (SymmetricTransport.Calculus c M)

theorem TrialAnalyticInputs.kernels (A : TrialAnalyticInputs) (p : Regime) (δ : ℝ)
    (hd : CutoffRange p δ) (Λ : ℝ) (hΛ : 0 < Λ) : ∃ K ≥ (0:ℝ),
    OnBall p (fun h ρ => ∀ {S : PressureEigenfamily h (trialPotential h δ ρ)}
      (D : FermiMixture.BandFacts S), TrialKernelData K Λ h (trialPotential h δ ρ) D) := by
  obtain ⟨K, hK, a, ha, H⟩ := A.rescaled_kernels p δ hd Λ hΛ
  refine ⟨K, hK, min a 1, lt_min ha zero_lt_one, ?_⟩
  intro σ hσ h hh hb S D
  exact (H σ hσ h hh (hb.trans (min_le_left ..)) D).physical hh (hb.trans (min_le_right ..))

private theorem c2_mono {f : Field} {A B : ℝ} (D : SymmetricTransport.BoundedC2 f A) (H : A ≤ B) :
    SymmetricTransport.BoundedC2 f B :=
  ⟨D.regular,fun x => (D.value x).trans H,fun i x => (D.first i x).trans H,
    fun i j x => (D.second i j x).trans H⟩

private theorem eventually_small (C : ℝ) {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 0 < n) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), C*h^n < a := by
  have hc : Continuous (fun h : ℝ => C*h^n) := by fun_prop
  have ht := hc.continuousAt.continuousWithinAt (x := (0:ℝ)) (s := Ioi 0)
  have he : Tendsto (fun h : ℝ => C*h^n) (𝓝[>]0) (𝓝 0) := by
    simpa [ContinuousWithinAt,zero_pow hn.ne'] using ht
  exact he.eventually_lt_const ha

open DensityMatching in
private theorem central_mass_error (N : NormRules) {p : Regime} {δ h A C : ℝ} {ρ u m : Field}
    (D : TrialCoefficientData A p δ h ρ u)
    (P : ProjectionData C h m (spectralPolynomial .density h u)) {R : ℝ}
    (sharp : ∀ x, |m x-spectralPolynomial .density h u x| ≤ R*h^6)
    (hsmall : 3*R*h^3 ≤ 1) (hA : 0 ≤ A) (hh : 0 < h) (hh₁ : h ≤ 1) (hd : CutoffRange p δ) :
    |cellIntegral m - cellIntegral ρ| ≤ (centralConstant A+1)*h^3 := by
  let q := spectralPolynomial .density h u
  have qm : Regular 1 q := P.symbol_regular.of_le (by norm_num)
  have mm : Regular 1 m := P.state_regular.of_le (by norm_num)
  have rr : Regular 1 ρ := D.target.regular.of_le (by norm_num)
  have hrem : Regular 1 (m-q) := mm.sub qm
  have hjet : JetBound 0 (m-q) (R*h^6) := by
    intro I hI
    obtain rfl : I = [] := List.length_eq_zero_iff.mp (by omega)
    exact sharp
  have h₀ : l2Size (m-q) ≤ 3*(R*h^6) := N.jet_to_component hrem 0 hjet
  have hcentral := central_component N D.cutoff hA hh hh₁
    (by linarith [hd.2.1,p.theta_lt]) hd.2.2.2 (0 : Fin 2)
  change 1*l2Size (q-ρ) ≤ centralConstant A*h^3 at hcentral
  have hsum := abs_sub_le (cellIntegral m) (cellIntegral q) (cellIntegral ρ)
  have hs := mul_le_mul_of_nonneg_right hsmall (pow_nonneg hh.le 3)
  linarith only [hsum,N.mean_difference mm qm,N.mean_difference qm rr,h₀,hcentral,hs]

/-- The spectral witnesses keep the common eigenbasis and the three strict
energy thresholds accessible to callers of the uniform theorem. -/
structure FermiTrialWitness (b : TrialConstants) (h : ℝ) (ρ u : Field) extends BracketedTrials b h ρ u where
  spectrum : PressureEigenfamily h u
  bands : FermiMixture.BandFacts spectrum
  central_eq : central = bands.projector 0
  lower_eq : lower = bands.projector (-(b.width*h^3))
  upper_eq : upper = bands.projector (b.width*h^3)
  mixture_eq : mixture = bands.mixture (b.width*h^3)

theorem FermiTrialWitness.matched {b : TrialConstants} {h : ℝ} {ρ u : Field}
    (B : FermiTrialWitness b h ρ u) (hh : 0 < h) :
    ∃ t ∈ Icc (0:ℝ) 1, let γ := B.bands.mixture (b.width*h^3) t
      normalizedMass h γ = cellIntegral ρ ∧ excess h u γ ≤ b.width*b.shell*h^6 ∧
      densityMismatch h ρ γ ≤ b.mismatch*h^3 := by
  simpa only [← B.mixture_eq] using B.toBracketedTrials.matched hh

/-- Theorem 1.1, Step 2. First choose Λ from the unshifted density error
and the positive compressibility. Only then obtain the uniform sharp-error
and elliptic constants for the enlarged polynomial class. -/
theorem spectral_transport_on_ball (I : TrialAnalyticInputs) (spectral : PolynomialSpectralInputs)
    (p : Regime) (δ : ℝ) (hd : CutoffRange p δ)
    (coefficients : ∃ A ≥ (0:ℝ), OnBall p (fun h ρ => TrialCoefficientData A p δ h ρ (trialPotential h δ ρ)))
    (floor : OnBall p (fun _ ρ => ∀ x, p.ρ₀/2 ≤ ρ x))
    (class_bound : ∃ M : ℝ, ∃ hM : 0 < M, OnBall p
      (fun h ρ => (p.polynomial δ M hd hM).contains h (trialPotential h δ ρ))) :
    ∃ b : TrialConstants, OnBall p (fun h ρ => Nonempty (FermiTrialWitness b h ρ (trialPotential h δ ρ))) := by
  obtain ⟨M,hM,hclass⟩ := class_bound
  let g := p.polynomial δ M hd hM
  obtain ⟨A,hA,hco⟩ := coefficients
  have ha : 0 < g.background/4 := by positivity [g.background_pos]
  have hab : g.background/4 ≤ 2*g.background := by linarith [g.background_pos]
  obtain ⟨k,K,hk,hK,hslope⟩ := uniform_symbol_slope ha hab hA
  obtain ⟨c,hc,hlower⟩ := uniform_symbol_lower ha hab hA
  let J := DensityMatching.centralConstant A+1
  have hJ : 0 ≤ J := by dsimp [J,DensityMatching.centralConstant]; positivity
  let Λ := (J+1)/(k/2)
  have hΛ : 0 < Λ := div_pos (by linarith) (half_pos hk)
  obtain ⟨C,hC,hsharp⟩ := shifted_density_expansion spectral g Λ hΛ.le
  obtain ⟨B,hB,hkern⟩ := I.kernels p δ hd Λ hΛ
  let c₀ := min c (p.ρ₀/2)
  have hc₀ : 0 < c₀ := lt_min hc (half_pos p.density_pos)
  let Z := max A (max B (DensityMatching.interpolationConstant C B + B))
  have hZA : A ≤ Z := le_max_left .. 
  have hZB : B ≤ Z := (le_max_left ..).trans (le_max_right ..)
  have hZI : DensityMatching.interpolationConstant C B+B ≤ Z := (le_max_right ..).trans (le_max_right ..)
  obtain ⟨T⟩ := I.transport c₀ Z hc₀ (hA.trans hZA)
  let U := DensityMatching.shiftedConstant A C B (3*B) Λ
  have hU : 0 ≤ U := by
    dsimp [U,DensityMatching.shiftedConstant,DensityMatching.centralConstant,DensityMatching.interpolationConstant]
    positivity
  let b : TrialConstants := ⟨J,k/2,(K+k/2)*Λ,U,T.cost,hJ,half_pos hk,by positivity,hU,T.cost_nonneg⟩
  refine ⟨b,onBall_iff_eventually.mpr ?_⟩
  filter_upwards [onBall_iff_eventually.mp hclass,onBall_iff_eventually.mp hco,
    onBall_iff_eventually.mp hkern,onBall_iff_eventually.mp floor,g.uniform_range,
    hslope,hlower,hsharp,eventually_small Λ ha (n:=3) (by decide),
    eventually_small (2*C) (mul_pos (half_pos hk) hΛ) (n:=3) (by decide),
    eventually_small (3*C) zero_lt_one (n:=3) (by decide), eventually_small C hc₀ (n:=6) (by decide),
    eventually_small U T.threshold_pos (n:=3) (by decide),
    (self_mem_nhdsWithin : Ioi (0:ℝ) ∈ 𝓝[>]0),mem_nhdsWithin_of_mem_nhds (ge_mem_nhds zero_lt_one)]
    with h Hclass Hco Hkernel Hfloor Hrange Hslope Hlower Hsharp hwindow hslack hcentral hpositive htransport hh hh₁
  intro σ hσ
  let ρ := profile p.ρ₀ p.θ h σ
  let u := trialPotential h δ ρ
  let a := Λ*h^3
  have hh' : 0 < h := hh
  have h₃ : 0 ≤ h^3 := pow_nonneg hh'.le _
  have hapos : 0 < a := mul_pos hΛ (pow_pos hh' _)
  have hu : g.contains h u := Hclass σ hσ
  have F : TrialCoefficientData A p δ h ρ u := Hco σ hσ
  have floorρ : ∀ x, c₀ ≤ ρ x := fun x => (min_le_right ..).trans (Hfloor σ hσ x)
  have range := Hrange u hu
  have zero_mem : |(0:ℝ)| ≤ a := by simpa using hapos.le
  have left_mem : |-a| ≤ a := by simp [abs_of_pos hapos]
  have right_mem : |a| ≤ a := (abs_of_pos hapos).le
  obtain ⟨S,hS,_⟩ := (show ∃ S : PressureEigenfamily h u, SpectralTraceFacts S ∧ ∀ x,
      |spectralDensityDiagonal S x - spectralPolynomial .density h u x| ≤ C*h^6 by
        have H := Hsharp u hu 0 zero_mem
        rw [show (fun x => u x+(0:ℝ)) = u by funext x; exact add_zero _] at H
        exact H)
  obtain ⟨w,uw,ws,wb,_⟩ := hu
  have ucont : Continuous u := uw ▸ continuous_const.add (continuous_const.mul wb.1)
  have usmooth : Smooth u := uw ▸ contDiff_const.add (contDiff_const.mul ws)
  let D := I.band hh' usmooth S hS
  have ker : TrialKernelData B Λ h u D := Hkernel σ hσ D
  let m := fun E => normalizedDensity h (D.projector E)
  let q := fun E => spectralPolynomial .density h (fun x => u x+E)
  have hdiag (E : ℝ) (he : |E| ≤ a) : ∀ x, |m E x-q E x| ≤ C*h^6 := by
    obtain ⟨S',_,sb⟩ := Hsharp u (Hclass σ hσ) E he
    intro x
    change |normalizedDensity h (D.projector E) x - q E x| ≤ _
    rw [D.projector_density_shift E S' hh'.le x]
    exact sb x
  have central : |normalizedMass h (D.projector 0)-cellIntegral ρ| ≤ J*h^3 := by
    apply central_mass_error I.norms F (R := C) (C := B) _ _ hcentral.le hA hh' hh₁ hd
    · simpa only [add_zero] using ker.diagonal 0 zero_mem
    · simpa only [q,add_zero] using hdiag 0 zero_mem
  have windowRange (E : ℝ) (he : |E| ≤ a) (x : Torus) : E + u x ∈ Icc (g.background/4) (2*g.background) := by
    have hu := range x
    have hlim : a < g.background/4 := hwindow
    exact ⟨by linarith [(abs_le.mp he).1,hu.1],by linarith [(abs_le.mp he).2,hu.2,g.background_pos]⟩
  have slack : 2*(C*h^6) ≤ (k/2)*a := by
    dsimp [a]
    linarith only [mul_le_mul_of_nonneg_right hslack.le h₃]
  have counts (e f : ℝ) (he : |e| ≤ a) (hf : |f| ≤ a) (gap : f-e = a) :
      (k/2)*a ≤ normalizedMass h (D.projector f) - normalizedMass h (D.projector e) ∧
      normalizedMass h (D.projector f) - normalizedMass h (D.projector e) ≤ (K+k/2)*a := by
    have slopes (x : Torus) := Hslope u F.jet x e f (by linarith : e ≤ f)
      (by linarith [(windowRange e he x).1]) (by linarith [(windowRange f hf x).2])
    apply shell_mass_bounds (D.continuous_projector e) (D.continuous_projector f) _ _
      (hdiag e he) (hdiag f hf) slack
    · intro x
      exact gap ▸ (slopes x).1
    · intro x
      exact gap ▸ (slopes x).2
  have lower := counts (-a) 0 left_mem zero_mem (by ring)
  have upper := counts 0 a zero_mem right_mem (by ring)
  have mis (E : ℝ) (he : |E| ≤ a) : densityMismatch h ρ (D.projector E) ≤ U*h^3 := by
    exact DensityMatching.shifted I.norms F.cutoff (ker.diagonal E he) hA hC.le hB (by positivity)
      hh' hh₁ (by linarith [hd.2.1,p.theta_lt]) hd.2.2.2 he (ker.energy.variation I.norms he) (hdiag E he)
  have misconv (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      densityMismatch h ρ (D.mixture a t) ≤
        (1-t)*densityMismatch h ρ (D.projector (-a)) + t*densityMismatch h ρ (D.projector a) := by
    let l := m (-a) - ρ
    let r := m a - ρ
    have hρ' : DensityMatching.Regular 1 ρ := F.target.regular.of_le (by norm_num)
    have reg (E : ℝ) (hE : |E| ≤ a) : DensityMatching.Regular 1 (m E - ρ) :=
      (((ker.diagonal E hE).state_regular.of_le (by norm_num)) : DensityMatching.Regular 1 (m E)).sub hρ'
    have hlin : normalizedDensity h (D.mixture a t) - ρ = (1-t) • l + t • r := D.error_affine a t ht ρ
    change DensityMatching.weightedSize h (normalizedDensity h (D.mixture a t)-ρ) ≤ _
    rw [hlin]
    exact I.norms.weighted_convex hh'.le (sub_nonneg.mpr ht.2) ht.1 (reg _ left_mem) (reg _ right_mem)
  refine ⟨{
    toBracketedTrials := ⟨D.projector 0, D.projector (-a), D.projector a,
      D.mixture a, D.pressure_finite, central, ?_, ?_, ?_, ?_,
      D.excess_lower ucont a, D.excess_upper ucont a, mis _ left_mem, mis _ right_mem,
      D.mass_affine a, D.excess_affine ucont a, misconv, ?_⟩
    spectrum := S
    bands := D
    central_eq := rfl
    lower_eq := rfl
    upper_eq := rfl
    mixture_eq := rfl }⟩
  · change (k/2)*Λ*h^3 ≤ _
    simpa only [a,mul_assoc] using lower.1
  · change (k/2)*Λ*h^3 ≤ _
    simpa only [a,mul_assoc] using upper.1
  · exact lower.2.trans_eq (by change (K+k/2)*(Λ*h^3)=(K+k/2)*Λ*h^3; ring)
  · exact upper.2.trans_eq (by change (K+k/2)*(Λ*h^3)=(K+k/2)*Λ*h^3; ring)
  · intro t ht mass
    have pos (E : ℝ) (he : |E| ≤ a) : ∀ x, c₀ ≤ m E x := by
      apply DensityMatching.lower_of_sharp _ (hdiag E he) hpositive.le
      intro x
      exact (mul_le_mul_of_nonneg_left (min_le_left c (p.ρ₀/2)) (by norm_num : (0:ℝ) ≤ 2)).trans
        (Hlower u F.jet x E (windowRange E he x))
    have c2 (E : ℝ) (he : |E| ≤ a) := (ker.diagonal E he).boundedC2 I.norms hC.le hB hh' hh₁ (hdiag E he) hZI
    obtain ⟨G,HG⟩ := ker.kinetic
    have kin := D.kinetic_bound hapos.le hh'.le hB t ht G HG
    obtain ⟨Gm,hm⟩ := kin
    have R := DensityMatching.regular_mixture I.norms ht (D.density_affine a t ht)
      (c2 _ left_mem) (c2 _ right_mem) (pos _ left_mem) (pos _ right_mem)
      (c2_mono F.target hZA) (c2_mono F.potential hZA) floorρ ⟨Gm,hm.mono (fun _ hx => hx.trans hZB)⟩
    have tiny : densityError h ρ (D.mixture a t) < T.threshold := by
      have hmixed := misconv t ht
      have hg := mul_nonneg hh'.le (Real.sqrt_nonneg (cellIntegral (gradSq (fun x => normalizedDensity h (D.mixture a t) x-ρ x))))
      change 0 ≤ h*gradientError h ρ (D.mixture a t) at hg
      calc
        _ ≤ densityMismatch h ρ (D.mixture a t) := le_add_of_nonneg_right hg
        _ ≤ _ := hmixed
        _ ≤ (1-t)*(U*h^3)+t*(U*h^3) := add_le_add
          (mul_le_mul_of_nonneg_left (mis _ left_mem) (sub_nonneg.mpr ht.2))
          (mul_le_mul_of_nonneg_left (mis _ right_mem) ht.1)
        _ = U*h^3 := by ring
        _ < _ := htransport
    exact SymmetricTransport.transport_difference T hh' hh₁ R tiny mass

end Kin
