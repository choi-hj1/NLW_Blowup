module

public import NLW.Acoustic.GraphTrialSeedInverseActual

import all NLW.Acoustic.GraphTrialSeedInverseActual
import all NLW.Radial.JoinedBaseAssembly
import all NLW.Radial.JoinedCompatibleSpace
import all NLW.Radial.JoinedFullDomainForm
import all NLW.Radial.JoinedFullDomainLoads
import all NLW.Radial.JoinedPhysicalNormComparison
import all NLW.Radial.SolidHarmonicDensity

/-! # Shell-zero tests for the compatible seed inverse

Section 5.6. Two phases of a degree-zero mode detect the sign of the native ball diagonal. A
separate estimate transfers bounded injective base solvability to fixed scaled compact kernels.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace

namespace NLW

private abbrev SeedStrip := ℝ × (OuterTorus × UnitSphere)

private noncomputable abbrev seedStripMeasure (R S : ℝ) : Measure SeedStrip :=
  (volume.restrict (Ioc (0 : ℝ) R)).prod
    (joinedAngularArea S • outerTransverseMeasure)

local notation "μ[" R "," S "]" => seedStripMeasure R S

private noncomputable def seedShellZeroMode (R a b : ℝ)
    (m : ℤ × ℤ) (w : ℂ) : JoinedSmoothJetMode R a b where
  frequency := m
  degree := 0
  harmonic := fun _ => 1
  solid := by
    unfold IsSolidHarmonic
    refine ⟨contDiff_const, ?_, ?_⟩
    · intro t x
      simp
    · intro x
      simp [InnerProductSpace.laplacian_const]
  ballQuotient := fun x => ((R : ℂ) ^ 2 - (x : ℂ) ^ 2) * w
  shellValue := 0
  ball_smooth :=
    ((contDiff_const.sub (Complex.ofRealCLM.contDiff.pow 2)).mul
      contDiff_const).contDiffOn
  ball_even := by
    intro x _
    simp
  shell_smooth := contDiffOn_const
  seam := by simp
  outer := rfl

private noncomputable def seedBallRadialAmplitude (S x : ℝ) : ℝ :=
  2 * (S⁻¹ * Real.sinh x) * (-2 * x)

private noncomputable def seedBallValueAmplitude (R S x : ℝ) : ℝ :=
  2 * (S⁻¹ * Real.sinh x) * (R ^ 2 - x ^ 2)

private theorem seedShellZeroProfiles {R a b : ℝ}
    (hR : 0 < R) (m : ℤ × ℤ) (w : ℂ) (ε S : ℝ) (Ω : ℝ × ℝ)
    (z : SeedStrip) (hz : z.1 ∈ Icc 0 R) :
    let q := seedShellZeroMode R a b m w
    let C := ballTimeCharacter m z.2.1 * w
    let freq := matchedBallFrequency m Ω ε
    q.ballScalarProfile ε Ω S 0 z = seedBallRadialAmplitude S z.1 * C.re ∧
    q.ballScalarProfile ε Ω S 1 z = -freq * seedBallValueAmplitude R S z.1 * C.im ∧
    q.ballScalarProfile ε Ω S 2 z = seedBallValueAmplitude R S z.1 * C.re := by
  intro q C freq
  have hvalue : q.ballValue = fun x : ℝ => ((R : ℂ) ^ 2 - (x : ℂ) ^ 2) * w := by
    funext x
    simp [q, seedShellZeroMode, JoinedSmoothJetMode.ballValue]
  have hradial : q.ballRadial z.1 = ((-2 * z.1 : ℝ) : ℂ) * w := by
    rw [JoinedSmoothJetMode.ballRadial, hvalue]
    have hd : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 z.1 :=
      Complex.ofRealCLM.hasFDerivAt.hasDerivAt
    have h := (((hasDerivAt_const z.1 ((R : ℂ) ^ 2)).sub (hd.pow 2)).mul_const w)
    apply (h.congr_deriv ?_).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hR _ hz)
    push_cast
    ring
  have hvalueAt : q.ballValue z.1 = ((R ^ 2 - z.1 ^ 2 : ℝ) : ℂ) * w := by
    rw [hvalue]
    push_cast
    rfl
  have hvalueRe : (q.ballValue z.1).re = (R ^ 2 - z.1 ^ 2) * w.re := by
    rw [hvalueAt, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hvalueIm : (q.ballValue z.1).im = (R ^ 2 - z.1 ^ 2) * w.im := by
    rw [hvalueAt, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have hfreq : q.frequency = m := rfl
  have hY (y : Space) : q.harmonic y = 1 := rfl
  refine ⟨?_, ?_, ?_⟩ <;>
    simp [JoinedSmoothJetMode.ballScalarProfile, hradial, hvalueRe, hvalueIm, hfreq, hY,
      matchedTorusPair, C, freq, seedBallRadialAmplitude, seedBallValueAmplitude,
      Complex.mul_re, Complex.mul_im] <;>
    ring

private theorem seedShellZeroAngular {R a b : ℝ} (S : ℝ)
    (m : ℤ × ℤ) (w : ℂ) (z : SeedStrip) :
    (seedShellZeroMode R a b m w).ballAngularProfile S z = 0 := by
  unfold JoinedSmoothJetMode.ballAngularProfile
  have hc (r : ℝ) :
      outerRotationGradient 1 (fun _ : Space => r) z.2.2 = 0 := by
    apply PiLp.ext
    intro ij
    simp only [outerRotationGradient, PiLp.toLp_apply, PiLp.zero_apply,
      scaledAngularWord, angularDerivative, fderiv_const_apply, zero_apply, mul_zero]
  change S⁻¹ • outerRotationGradient 1 (fun _ : Space =>
    matchedTorusPair m z.2.1 1 ((seedShellZeroMode R a b m w).ballValue z.1)) z.2.2 = 0
  rw [hc, smul_zero]

private theorem seedShellZeroBulkSum {R a b S ε α : ℝ} {Ω : ℝ × ℝ} {v : ℝ → ℝ}
    (hR : 0 < R) (hv : ContDiff ℝ 1 v)
    (hden : ∀ x ∈ Icc 0 R, 1 - v x ^ 2 ≠ 0) (m : ℤ × ℤ) :
    let q := seedShellZeroMode R a b m 1
    let qI := seedShellZeroMode R a b m Complex.I
    let D := seedBallRadialAmplitude S
    let F := seedBallValueAmplitude R S
    let P := fun z : SeedStrip =>
      radialA α (v z.1) * D z.1 ^ 2 + joinedBallGreenDrift α v z.1 * D z.1 * F z.1
    let Q := fun z : SeedStrip => (1 + 2 * α) * (1 - v z.1 ^ 2) * F z.1 ^ 2
    q.joinedBallBulk q ε Ω S α v + qI.joinedBallBulk qI ε Ω S α v =
      ∫ z, P z - matchedBallFrequency m Ω ε ^ 2 * Q z ∂μ[R,S] := by
  intro q qI D F P Q
  let freq := matchedBallFrequency m Ω ε
  let r (w : ℂ) (z : SeedStrip) := (ballTimeCharacter m z.2.1 * w).re
  let i (w : ℂ) (z : SeedStrip) := (ballTimeCharacter m z.2.1 * w).im
  let A (z : SeedStrip) := radialA α (v z.1)
  let M (z : SeedStrip) := -2 * (1 + 2 * α) * v z.1
  let N (z : SeedStrip) := -(1 + 2 * α) * (1 - v z.1 ^ 2)
  let L (z : SeedStrip) := joinedBallGreenDrift α v z.1
  let X (w : ℂ) (z : SeedStrip) := D z.1 * r w z
  let Y (w : ℂ) (z : SeedStrip) := -freq * F z.1 * i w z
  let Z (w : ℂ) (z : SeedStrip) := F z.1 * r w z
  let f₀ (w : ℂ) (z : SeedStrip) := A z * X w z * X w z
  let f₁ (w : ℂ) (z : SeedStrip) := M z * X w z * Y w z
  let f₂ (w : ℂ) (z : SeedStrip) := N z * Y w z * Y w z
  let f₃ (w : ℂ) (z : SeedStrip) := L z * X w z * Z w z
  let f (w : ℂ) (z : SeedStrip) := f₀ w z + f₁ w z + f₂ w z + f₃ w z
  let J : Set SeedStrip := Icc 0 R ×ˢ univ
  have hx : MapsTo Prod.fst J (Icc 0 R) := fun _ hz => hz.1
  have hDc : Continuous D := by unfold D seedBallRadialAmplitude; fun_prop
  have hFc : Continuous F := by unfold F seedBallValueAmplitude; fun_prop
  have hD : ContinuousOn (fun z : SeedStrip => D z.1) J :=
    (hDc.comp continuous_fst).continuousOn
  have hF : ContinuousOn (fun z : SeedStrip => F z.1) J :=
    (hFc.comp continuous_fst).continuousOn
  have hA : ContinuousOn A J :=
    (continuousOn_radialA_comp (α := α) hv.continuous.continuousOn hden).comp
      continuous_fst.continuousOn hx
  have hL : ContinuousOn L J :=
    (joinedBallGreenDrift_continuousOn α hv hden).comp continuous_fst.continuousOn hx
  have hvc : Continuous (fun z : SeedStrip => v z.1) := hv.continuous.comp continuous_fst
  have hM : ContinuousOn M J := (hvc.const_mul _).continuousOn
  have hN : ContinuousOn N J :=
    ((continuous_const.sub (hvc.pow 2)).const_mul _).continuousOn
  have hr (w : ℂ) : Continuous (r w) :=
    Complex.continuous_re.comp
      (((ballTimeCharacter m).continuous.comp (continuous_fst.comp continuous_snd)).mul_const w)
  have hi (w : ℂ) : Continuous (i w) :=
    Complex.continuous_im.comp
      (((ballTimeCharacter m).continuous.comp (continuous_fst.comp continuous_snd)).mul_const w)
  have hX (w : ℂ) : ContinuousOn (X w) J := hD.mul (hr w).continuousOn
  have hY (w : ℂ) : ContinuousOn (Y w) J := (hF.const_mul _).mul (hi w).continuousOn
  have hZ (w : ℂ) : ContinuousOn (Z w) J := hF.mul (hr w).continuousOn
  have h₀ (w : ℂ) : Integrable (f₀ w) μ[R,S] :=
    joined_compact_strip_integrable _ ((hA.mul (hX w)).mul (hX w))
  have h₁ (w : ℂ) : Integrable (f₁ w) μ[R,S] :=
    joined_compact_strip_integrable _ ((hM.mul (hX w)).mul (hY w))
  have h₂ (w : ℂ) : Integrable (f₂ w) μ[R,S] :=
    joined_compact_strip_integrable _ ((hN.mul (hY w)).mul (hY w))
  have h₃ (w : ℂ) : Integrable (f₃ w) μ[R,S] :=
    joined_compact_strip_integrable _ ((hL.mul (hX w)).mul (hZ w))
  have hf (w : ℂ) : Integrable (f w) μ[R,S] :=
    (((h₀ w).add (h₁ w)).add (h₂ w)).add (h₃ w)
  have hbulk (w : ℂ) :
      let p := seedShellZeroMode R a b m w
      p.joinedBallBulk p ε Ω S α v = ∫ z, f w z ∂μ[R,S] := by
    intro p
    have hp : ∀ᵐ z : SeedStrip ∂μ[R,S], z.1 ∈ Icc 0 R :=
      (joined_strip_ae_mem 0 R (joinedAngularArea S)).mono fun _ hz => Ioc_subset_Icc_self hz
    have hprofiles : ∀ᵐ z : SeedStrip ∂μ[R,S],
        p.ballScalarProfile ε Ω S 0 z = X w z ∧
        p.ballScalarProfile ε Ω S 1 z = Y w z ∧
        p.ballScalarProfile ε Ω S 2 z = Z w z :=
      hp.mono fun z hz => seedShellZeroProfiles (a := a) (b := b) hR m w ε S Ω z hz
    have e₀ : (fun z : SeedStrip =>
        A z * p.ballScalarProfile ε Ω S 0 z * p.ballScalarProfile ε Ω S 0 z)
        =ᵐ[μ[R,S]] f₀ w :=
      hprofiles.mono fun z hz => by
        change A z * _ * _ = A z * X w z * X w z
        rw [hz.1]
    have e₁ : (fun z : SeedStrip =>
        M z * p.ballScalarProfile ε Ω S 0 z * p.ballScalarProfile ε Ω S 1 z)
        =ᵐ[μ[R,S]] f₁ w :=
      hprofiles.mono fun z hz => by
        change M z * _ * _ = M z * X w z * Y w z
        rw [hz.1, hz.2.1]
    have e₂ : (fun z : SeedStrip =>
        N z * p.ballScalarProfile ε Ω S 1 z * p.ballScalarProfile ε Ω S 1 z)
        =ᵐ[μ[R,S]] f₂ w :=
      hprofiles.mono fun z hz => by
        change N z * _ * _ = N z * Y w z * Y w z
        rw [hz.2.1]
    have e₃ : (fun z : SeedStrip =>
        L z * p.ballScalarProfile ε Ω S 0 z * p.ballScalarProfile ε Ω S 2 z)
        =ᵐ[μ[R,S]] f₃ w :=
      hprofiles.mono fun z hz => by
        change L z * _ * _ = L z * X w z * Z w z
        rw [hz.1, hz.2.2]
    unfold JoinedSmoothJetMode.joinedBallBulk
    rw [integral_congr_ae e₀, integral_congr_ae e₁, integral_congr_ae e₂, integral_congr_ae e₃]
    simp only [p, seedShellZeroAngular, inner_zero_left, integral_zero, add_zero]
    change _ = ∫ z, (f₀ w + f₁ w + f₂ w + f₃ w) z ∂μ[R,S]
    rw [integral_add' (((h₀ w).add (h₁ w)).add (h₂ w)) (h₃ w),
      integral_add' ((h₀ w).add (h₁ w)) (h₂ w), integral_add' (h₀ w) (h₁ w)]
  change (seedShellZeroMode R a b m 1).joinedBallBulk (seedShellZeroMode R a b m 1) ε Ω S α v +
    (seedShellZeroMode R a b m Complex.I).joinedBallBulk
      (seedShellZeroMode R a b m Complex.I) ε Ω S α v = _
  rw [hbulk 1, hbulk Complex.I, ← integral_add (hf 1) (hf Complex.I)]
  apply integral_congr_ae
  filter_upwards with z
  let C := ballTimeCharacter m z.2.1
  have hC : ballTimeCharacter m z.2.1 = C := rfl
  have hnorm : ‖C‖ = 1 := by
    dsimp only [C]
    rw [ballTimeCharacter_apply, norm_mul]
    simp [AddCircle.fourier_apply]
  have hs : C.re * C.re + C.im * C.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hnorm, one_pow]
  calc
    f 1 z + f Complex.I z =
        (C.re * C.re + C.im * C.im) * (P z - freq ^ 2 * Q z) := by
      simp only [f, f₀, f₁, f₂, f₃, X, Y, Z, r, i, P, Q, A, M, N, L,
        hC, mul_one, Complex.mul_re, Complex.mul_im, Complex.one_re, Complex.one_im,
        Complex.I_re, Complex.I_im]
      ring
    _ = _ := by rw [hs, one_mul]

private theorem exists_lt_seedFrequency_sq {ε : ℝ} (hε : ε ≠ 0)
    {Ω : ℝ × ℝ} (hΩ : Ω.1 ≠ 0 ∨ Ω.2 ≠ 0) (B : ℝ) :
    ∃ m, B < matchedBallFrequency m Ω ε ^ 2 := by
  have hs (κ : ℝ) (hκ : κ ≠ 0) : ∃ n : ℕ, B < ((n : ℝ) * κ) ^ 2 := by
    obtain ⟨n, hn⟩ := exists_nat_gt (max 1 (B / κ ^ 2))
    have hn₁ := (le_max_left 1 (B / κ ^ 2)).trans_lt hn
    have hn₂ := (le_max_right 1 (B / κ ^ 2)).trans_lt hn
    have hsquare : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      simpa only [one_mul, pow_two] using
        mul_le_mul_of_nonneg_right hn₁.le (Nat.cast_nonneg n : 0 ≤ (n : ℝ))
    refine ⟨n, ((div_lt_iff₀ (sq_pos_of_ne_zero hκ)).mp hn₂).trans_le ?_⟩
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right hsquare (sq_nonneg κ)
  rcases hΩ with h₁ | h₂
  · obtain ⟨n, hn⟩ := hs (Ω.1 / ε) (div_ne_zero h₁ hε)
    refine ⟨((n : ℤ), 0), ?_⟩
    simpa [matchedBallFrequency, mul_div_assoc] using hn
  · obtain ⟨n, hn⟩ := hs (Ω.2 / ε) (div_ne_zero h₂ hε)
    refine ⟨(0, (n : ℤ)), ?_⟩
    simpa [matchedBallFrequency, mul_div_assoc] using hn

/-- Section 5.6. At every positive parameter, a nontrivial time direction and a subunit ball slope
give a smooth compatible shell-zero field with strictly negative native diagonal.
-/
theorem exists_seedCompatibleEnergyForm_self_neg_of_shellZero
    {R a b S ε α : ℝ} {Ω : ℝ × ℝ} {v : ℝ → ℝ} {c : OuterCoefficients}
    (hR : 0 < R) (hab : a < b) (hS : 0 < S) (hε : 0 < ε) (hc : c.eps = ε)
    (hΩ : Ω.1 ≠ 0 ∨ Ω.2 ≠ 0) (hα : 0 < 1 + 2 * α)
    (hv : ContDiff ℝ 1 v) (hden : ∀ x ∈ Icc 0 R, 1 - v x ^ 2 ≠ 0)
    (hsub : ∀ x ∈ Ioo 0 R, v x ^ 2 < 1)
    (hP : ContinuousOn c.P (Icc a b)) (hb : ContinuousOn c.b (Icc a b))
    (hq : ContinuousOn c.q (Icc a b)) :
    ∃ q : JoinedSmoothJetMode R a b, q.shellValue = 0 ∧
      let u : joinedCompatibleSpace ε Ω S hR hab :=
        ⟨q.jet ε Ω S hR hab, q.jet_mem_joinedCompatibleSpace hR hab⟩
      joinedCompatibleEnergyForm (ε := ε) (Ω := Ω) (S := S)
        hR hab α v c hv hden hP hb hq u u < 0 := by
  let F := seedBallValueAmplitude R S
  let P := fun z : SeedStrip =>
    radialA α (v z.1) * seedBallRadialAmplitude S z.1 ^ 2 +
      joinedBallGreenDrift α v z.1 * seedBallRadialAmplitude S z.1 * F z.1
  let Q := fun z : SeedStrip => (1 + 2 * α) * (1 - v z.1 ^ 2) * F z.1 ^ 2
  have hF : Continuous F := by unfold F seedBallValueAmplitude; fun_prop
  have hD : Continuous (seedBallRadialAmplitude S) := by
    unfold seedBallRadialAmplitude
    fun_prop
  have hx : MapsTo Prod.fst (Icc 0 R ×ˢ (univ : Set (OuterTorus × UnitSphere))) (Icc 0 R) :=
    fun _ hz => hz.1
  have hPc : ContinuousOn P (Icc 0 R ×ˢ univ) := by
    have hA := (continuousOn_radialA_comp (α := α) hv.continuous.continuousOn hden).comp
      continuous_fst.continuousOn hx
    have hL := (joinedBallGreenDrift_continuousOn α hv hden).comp
      continuous_fst.continuousOn hx
    exact (hA.mul ((hD.comp continuous_fst).continuousOn.pow 2)).add
      ((hL.mul (hD.comp continuous_fst).continuousOn).mul (hF.comp continuous_fst).continuousOn)
  have hPi : Integrable P μ[R,S] := joined_compact_strip_integrable _ hPc
  have hvc : Continuous (fun z : SeedStrip => v z.1) := hv.continuous.comp continuous_fst
  have hQc : Continuous Q :=
    ((continuous_const.sub (hvc.pow 2)).const_mul _).mul ((hF.comp continuous_fst).pow 2)
  have hQi : Integrable Q μ[R,S] :=
    joined_compact_strip_integrable _ hQc.continuousOn
  have hQpos (z : SeedStrip) (hz : z.1 ∈ Ioo 0 R) : 0 < Q z := by
    have hf : 0 < F z.1 := by
      have hs : 0 < Real.sinh z.1 := Real.sinh_pos_iff.mpr hz.1
      have hd : 0 < R ^ 2 - z.1 ^ 2 := by
        have hh := mul_pos (sub_pos.mpr hz.2) (add_pos hR hz.1)
        nlinarith only [hh]
      unfold F seedBallValueAmplitude
      exact mul_pos (mul_pos (by norm_num) (mul_pos (inv_pos.mpr hS) hs)) hd
    exact mul_pos (mul_pos hα (sub_pos.mpr (hsub _ hz))) (sq_pos_of_pos hf)
  have hQae : 0 ≤ᵐ[μ[R,S]] Q := by
    filter_upwards [joined_strip_ae_mem 0 R (joinedAngularArea S)] with z hz
    rcases hz.2.eq_or_lt with he | hl
    · simp [Q, F, seedBallValueAmplitude, he]
    · exact (hQpos z ⟨hz.1, hl⟩).le
  have hmass : 0 < (joinedAngularArea S • outerTransverseMeasure) univ := by
    let σ : Measure UnitSphere := (volume : Measure Space).toSphere
    have hσ : σ univ ≠ 0 := fun h =>
      Measure.toSphere_ne_zero volume (Measure.measure_univ_eq_zero.mp h)
    have harea : 0 < ENNReal.ofReal (S ^ 2) := ENNReal.ofReal_pos.mpr (sq_pos_of_pos hS)
    rw [joined_transverse_measure_eq, ← univ_prod_univ, Measure.prod_prod,
      Measure.smul_apply, smul_eq_mul]
    exact ENNReal.mul_pos (by simp) (ENNReal.mul_pos harea.ne' hσ).ne'
  have hstrip : 0 < μ[R,S] (Ioo 0 R ×ˢ (univ : Set (OuterTorus × UnitSphere))) := by
    unfold seedStripMeasure
    rw [Measure.prod_prod, Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.mpr Ioo_subset_Ioc_self, Real.volume_Ioo, sub_zero]
    exact ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hR).ne' hmass.ne'
  have hQ : 0 < ∫ z, Q z ∂μ[R,S] := by
    apply (integral_pos_iff_support_of_nonneg_ae hQae hQi).mpr
    exact hstrip.trans_le (measure_mono fun z hz => (hQpos z hz.1).ne')
  obtain ⟨m, hm⟩ :=
    exists_lt_seedFrequency_sq hε.ne' hΩ ((∫ z, P z ∂μ[R,S]) / (∫ z, Q z ∂μ[R,S]))
  let q := seedShellZeroMode R a b m 1
  let qI := seedShellZeroMode R a b m Complex.I
  let freq := matchedBallFrequency m Ω ε
  have hsum := seedShellZeroBulkSum (a := a) (b := b) (S := S) (ε := ε)
    (α := α) (Ω := Ω) hR hv hden m
  change q.joinedBallBulk q ε Ω S α v + qI.joinedBallBulk qI ε Ω S α v =
    (∫ z, P z - freq ^ 2 * Q z ∂μ[R,S]) at hsum
  change (∫ z, P z ∂μ[R,S]) / (∫ z, Q z ∂μ[R,S]) < freq ^ 2 at hm
  rw [integral_sub hPi (hQi.const_mul _), integral_const_mul] at hsum
  have hneg : q.joinedBallBulk q ε Ω S α v + qI.joinedBallBulk qI ε Ω S α v < 0 := by
    rw [hsum]
    exact sub_neg.mpr ((div_lt_iff₀ hQ).mp hm)
  have hscale : 0 < S ^ 2 / Real.sinh R ^ 2 :=
    div_pos (sq_pos_of_pos hS) (sq_pos_of_pos (Real.sinh_pos_iff.mpr hR))
  have finish (w : ℂ) (hw : let t := seedShellZeroMode R a b m w
      t.joinedBallBulk t ε Ω S α v < 0) :
      ∃ t : JoinedSmoothJetMode R a b, t.shellValue = 0 ∧
        let u : joinedCompatibleSpace ε Ω S hR hab :=
          ⟨t.jet ε Ω S hR hab, t.jet_mem_joinedCompatibleSpace hR hab⟩
        joinedCompatibleEnergyForm (ε := ε) (Ω := Ω) (S := S)
          hR hab α v c hv hden hP hb hq u u < 0 := by
    let t := seedShellZeroMode R a b m w
    let u : joinedCompatibleSpace ε Ω S hR hab :=
      ⟨t.jet ε Ω S hR hab, t.jet_mem_joinedCompatibleSpace hR hab⟩
    refine ⟨t, rfl, ?_⟩
    change joinedCompatibleEnergyForm (ε := ε) (Ω := Ω) (S := S)
      hR hab α v c hv hden hP hb hq u u < 0
    have he := joinedCompatibleEnergyForm_self_of_shellValue_zero
      (α := α) (Ω := Ω) (S := S) hR hab hε hc hv hden hP hb hq t rfl
    change joinedCompatibleEnergyForm (ε := ε) (Ω := Ω) (S := S)
      hR hab α v c hv hden hP hb hq u u =
        (S ^ 2 / Real.sinh R ^ 2) * t.joinedBallBulk t ε Ω S α v at he
    rw [he]
    exact mul_neg_of_pos_of_neg hscale hw
  by_cases h : q.joinedBallBulk q ε Ω S α v < 0
  · exact finish 1 h
  · apply finish Complex.I
    change qI.joinedBallBulk qI ε Ω S α v < 0
    linarith only [hneg, le_of_not_gt h]

private theorem seedKernelAbsorb {M k x y : ℝ}
    (hx : 0 ≤ x) (hk : M * k ≤ 1 / 2)
    (h : x ≤ M * (y + k * x)) : x ≤ (2 * M) * y := by
  have he : M * (y + k * x) = M * y + (M * k) * x := by ring
  rw [he] at h
  have hhalf := mul_le_mul_of_nonneg_right hk hx
  linarith only [h, hhalf, show (2 * M) * y = 2 * (M * y) by ring]

private theorem seedKernelSourceBound {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (G : F →L[ℝ] E) (K : E →L[ℝ] F) {M : ℝ}
    (hM : 0 ≤ M) (hG : ‖G‖ ≤ M) (hK : M * ‖K‖ ≤ 1 / 2)
    (f : F) (u : E) (hu : u = G (f - K u)) :
    ‖u‖ ≤ (2 * M) * ‖f‖ := by
  have hsub : ‖f - K u‖ ≤ ‖f‖ + ‖K‖ * ‖u‖ :=
    (norm_sub_le f (K u)).trans (add_le_add le_rfl (K.le_opNorm u))
  apply seedKernelAbsorb (norm_nonneg u) hK
  calc
    ‖u‖ = ‖G (f - K u)‖ := congrArg (fun x : E => ‖x‖) hu
    _ ≤ ‖G‖ * ‖f - K u‖ := G.le_opNorm _
    _ ≤ M * ‖f - K u‖ := mul_le_mul_of_nonneg_right hG (norm_nonneg _)
    _ ≤ M * (‖f‖ + ‖K‖ * ‖u‖) := mul_le_mul_of_nonneg_left hsub hM

section Kernel

variable {R a b S : ℝ} {Ω : ℝ × ℝ}
variable {ρb : C(BallForcingDomain R, ℝ)} {ρx : C(UnitSphere, ℝ)}

local notation "Energy" => JoinedPhysicalModalL2 R a b S
local notation "Src" => JoinedL2Source R a b S ρb ρx

/-- Section 5.6. A uniformly bounded base inverse and base injectivity yield the source estimate
after inserting the scaled native kernel, throughout an explicit positive interval.
-/
theorem exists_seedCompatibleKernelInverse_of_boundedBase
    (hR : 0 < R) (hab : a < b)
    (kb : C(BallForcingDomain R, Energy →L[ℝ] ℝ))
    (kx : C(ShellForcingDomain a b, Energy →L[ℝ] ℝ))
    {ε₁ M : ℝ} (hε₁ : 0 < ε₁) (hM : 0 ≤ M)
    (α : ℝ) (v : ℝ → ℝ) (c : ℝ → OuterCoefficients)
    (hv : ContDiff ℝ 1 v) (hden : ∀ x ∈ Icc 0 R, 1 - v x ^ 2 ≠ 0)
    (hP : ∀ ε, ContinuousOn (c ε).P (Icc a b))
    (hb : ∀ ε, ContinuousOn (c ε).b (Icc a b))
    (hq : ∀ ε, ContinuousOn (c ε).q (Icc a b))
    (rhs : ∀ ε, Src →L[ℝ] joinedCompatibleSpace ε Ω S hR hab →L[ℝ] ℝ) :
    let U := fun ε : ℝ => joinedCompatibleSpace ε Ω S hR hab
    let B (ε : ℝ) : U ε →L[ℝ] U ε →L[ℝ] ℝ :=
      joinedCompatibleEnergyForm (ε := ε) (Ω := Ω) (S := S)
        hR hab α v (c ε) hv hden (hP ε) (hb ε) (hq ε)
    (∀ ε ∈ Ioo 0 ε₁, Function.Injective (fun u : U ε => B ε u)) →
    (∀ ε ∈ Ioo 0 ε₁, ∃ G : Src →L[ℝ] U ε, ‖G‖ ≤ M ∧ ∀ f, B ε (G f) = rhs ε f) →
    ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
      let K : U ε →L[ℝ] Src :=
        joinedSeedKernelCorrection (ρb := ρb) (ρx := ρx) hR hab ε Ω kb kx
      ∃ H : Src →L[ℝ] U ε, ‖H‖ ≤ 2 * M ∧
        (∀ f, (B ε + (rhs ε).comp K) (H f) = rhs ε f) ∧
        (∀ f u, (B ε + (rhs ε).comp K) u = rhs ε f → H f = u) := by
  intro U B hB hbase
  let L : Energy →L[ℝ] Src := (joinedContinuousSourceMap (S := S) ρb ρx).comp
    ((joinedKernelOperator kb).prod (joinedKernelOperator kx))
  have hL : IsCompactOperator L := isCompactOperator_joinedContinuousKernelSource ρb ρx kb kx
  let J := M * ‖L‖
  have hJ : 0 ≤ J := mul_nonneg hM (norm_nonneg _)
  have hJ' : 0 < 2 * (J + 1) := mul_pos (by norm_num) (by linarith)
  refine ⟨min ε₁ (1 / (2 * (J + 1))), lt_min hε₁ (div_pos one_pos hJ'), ?_⟩
  intro ε hε K
  have hε' : ε ∈ Ioo 0 ε₁ := ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  obtain ⟨G, hG, hread⟩ := hbase ε hε'
  have hK : IsCompactOperator K := (hL.comp_clm (U ε).subtypeL).smul ε
  have hnormK : ‖K‖ ≤ ε * ‖L‖ := by
    change ‖ε • L.comp (U ε).subtypeL‖ ≤ _
    calc
      _ ≤ ‖ε‖ * ‖L.comp (U ε).subtypeL‖ :=
        ContinuousLinearMap.opNorm_smul_le ε _
      _ ≤ ε * ‖L‖ := by
        rw [Real.norm_eq_abs, abs_of_pos hε.1]
        exact mul_le_mul_of_nonneg_left
          ((L.opNorm_comp_le _).trans
            (mul_le_of_le_one_right (norm_nonneg _) (Submodule.norm_subtypeL_le (U ε)))) hε.1.le
  have hsmall : M * ‖K‖ ≤ 1 / 2 := by
    have ht := (lt_div_iff₀ hJ').mp (hε.2.trans_le (min_le_right _ _))
    calc
      M * ‖K‖ ≤ M * (ε * ‖L‖) := mul_le_mul_of_nonneg_left hnormK hM
      _ = ε * J := by dsimp only [J]; ring
      _ ≤ 1 / 2 := by nlinarith only [ht, hε.1]
  have hbound (f : Src) (u : U ε) (hu : (B ε + (rhs ε).comp K) u = rhs ε f) :
      ‖u‖ ≤ (2 * M) * ‖f‖ := by
    change B ε u + rhs ε (K u) = rhs ε f at hu
    have huG : u = G (f - K u) := by
      apply hB ε hε'
      change B ε u = B ε (G (f - K u))
      rw [hread, map_sub, ← hu, add_sub_cancel_right]
    exact seedKernelSourceBound G K hM hG hsmall f u huG
  have hdense : DenseRange (LinearMap.id : Src →ₗ[ℝ] Src) :=
    (Function.surjective_id : Function.Surjective (LinearMap.id : Src →ₗ[ℝ] Src)).denseRange
  have hcoreBound (f : Src) : ‖G f‖ ≤ M * ‖f‖ :=
    (G.le_opNorm f).trans (mul_le_mul_of_nonneg_right hG (norm_nonneg f))
  exact exists_joinedCompatibleCompactInverse_of_basicB
    (ε := ε) (Ω := Ω) (S₀ := S) hR hab α v (c ε) hv hden (hP ε) (hb ε) (hq ε)
    (rhs ε) (LinearMap.id : Src →ₗ[ℝ] Src) G.toLinearMap hdense
    (Cbase := M) hcoreBound hread K hK (C := 2 * M)
    (mul_nonneg (by norm_num) hM) hbound

end Kernel

end NLW
