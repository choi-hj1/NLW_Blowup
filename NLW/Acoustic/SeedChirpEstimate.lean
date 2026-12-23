module

public import NLW.Acoustic.AcousticEndpointLinearization
public import NLW.Acoustic.SeedContraction
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Chirp contributions to the acoustic seed iteration

The source uses the base first jet. The added operator averages the derivative
of the chirp term over the trial first-jet segment.
-/

public section

open Set Filter
open scoped ContDiff Interval Topology NNReal

namespace NLW

section Segment

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Pairs of base and trial jets whose whole segment lies in the coefficient domain. -/
@[expose] def seedChirpSegmentDomain (U : Set P) (c : ℝ) : Set (P × P) :=
  {z | ∀ t ∈ Icc (0 : ℝ) 1, z.1 + t • (c • z.2) ∈ U}

/-- The domain of admissible segments is open when the coefficient domain is open. -/
theorem isOpen_seedChirpSegmentDomain {U : Set P} (hU : IsOpen U) (c : ℝ) :
    IsOpen (seedChirpSegmentDomain U c) := by
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  exact isCompact_Icc.eventually_forall_of_forall_eventually
    (P := fun q : P × P => fun t : ℝ => q.1 + t • (c • q.2) ∈ U) fun t ht =>
      (show Continuous (fun q : (P × P) × ℝ => q.1.1 + q.2 • (c • q.1.2)) by
        fun_prop).continuousAt (hU.mem_nhds (hz t ht))

/-- The segment average is a continuous linear functional of the test first jet. -/
@[expose] noncomputable def seedChirpAverage (F : P → ℝ) (c : ℝ) (z : P × P) : P →L[ℝ] ℝ :=
  ∫ t in (0 : ℝ)..1, fderiv ℝ F (z.1 + t • (c • z.2))

/-- The negative base residual with the source cutoff. The multiplier includes
the fixed source normalization. -/
@[expose] noncomputable def seedChirpSource (F : P → ℝ) (δ χ : ℝ) (p : P) : ℝ :=
  δ • (-χ * F p)

/-- The added first-order coefficient with the operator cutoff and fixed normalization. -/
@[expose] noncomputable def seedChirpCoefficient (F : P → ℝ) (c δ χ : ℝ)
    (p v : P) : P →L[ℝ] ℝ :=
  δ • (χ • seedChirpAverage F c (p, v))

private theorem contDiffOn_seedChirpIntegrand {U : Set P} (hU : IsOpen U)
    {F : P → ℝ} (hF : ContDiffOn ℝ ∞ F U) (c : ℝ) :
    ContDiffOn ℝ ∞ (fun q : (P × P) × ℝ => fderiv ℝ F (q.1.1 + q.2 • (c • q.1.2)))
      (seedChirpSegmentDomain U c ×ˢ Icc (0 : ℝ) 1) :=
  (hF.fderiv_of_isOpen hU (by simp)).comp (by fun_prop)
    (fun _ h => h.1 _ h.2)

/-- The averaged derivative is smooth jointly in the base and trial jets. -/
theorem contDiffOn_seedChirpAverage {U : Set P} (hU : IsOpen U)
    {F : P → ℝ} (hF : ContDiffOn ℝ ∞ F U) (c : ℝ) :
    ContDiffOn ℝ ∞ (seedChirpAverage F c) (seedChirpSegmentDomain U c) := by
  unfold seedChirpAverage
  exact (contDiffOn_seedChirpIntegrand hU hF c |>.mono
    (by rw [uIcc_of_le zero_le_one])).parametric_intervalIntegral
    (isOpen_seedChirpSegmentDomain hU c)

private theorem intervalIntegrable_seedChirpIntegrand {U : Set P} (hU : IsOpen U)
    {F : P → ℝ} (hF : ContDiffOn ℝ ∞ F U) {c : ℝ} {z : P × P}
    (hz : z ∈ seedChirpSegmentDomain U c) :
    IntervalIntegrable (fun t : ℝ => fderiv ℝ F (z.1 + t • (c • z.2))) MeasureTheory.volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  exact (contDiffOn_seedChirpIntegrand hU hF c).continuousOn.comp
    (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨hz, ht⟩)

/-- Evaluating the averaged functional gives the interval integral of the first-jet
derivative in the test direction. -/
theorem seedChirpAverage_apply {U : Set P} (hU : IsOpen U)
    {F : P → ℝ} (hF : ContDiffOn ℝ ∞ F U) {c : ℝ} {z : P × P}
    (hz : z ∈ seedChirpSegmentDomain U c) (v : P) :
    seedChirpAverage F c z v = ∫ t in (0 : ℝ)..1, fderiv ℝ F (z.1 + t • (c • z.2)) v :=
  ContinuousLinearMap.intervalIntegral_apply (intervalIntegrable_seedChirpIntegrand hU hF hz) v

/-- The added operator at the trial first jet recovers the exact chirp increment
divided by the trial scale. -/
theorem seedChirpAverage_eq_div {U : Set P} (hU : IsOpen U)
    {F : P → ℝ} (hF : ContDiffOn ℝ ∞ F U) {c : ℝ} (hc : c ≠ 0) {p v : P}
    (hz : (p, v) ∈ seedChirpSegmentDomain U c) :
    seedChirpAverage F c (p, v) v = (F (p + c • v) - F p) / c := by
  rw [seedChirpAverage_apply hU hF hz, eq_div_iff hc, mul_comm,
    ← intervalIntegral.integral_const_mul]
  have hi' : IntervalIntegrable (fun t : ℝ => c * fderiv ℝ F (p + t • (c • v)) v)
      MeasureTheory.volume 0 1 := by
    have hcont : ContinuousOn (fun t : ℝ => fderiv ℝ F (p + t • (c • v))) (Icc 0 1) :=
      (contDiffOn_seedChirpIntegrand hU hF c).continuousOn.comp
        (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨hz, ht⟩)
    exact ((continuousOn_const (c := c)).mul
      ((ContinuousLinearMap.apply ℝ ℝ v).continuous.comp_continuousOn hcont)).intervalIntegrable_of_Icc
        zero_le_one
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => F (p + t • (c • v))) (fun t ht => by
      have hd := (hF.contDiffAt (hU.mem_nhds (hz t (by rwa [uIcc_of_le zero_le_one] at ht)))).differentiableAt
        (by simp)
      have ha : HasDerivAt (fun s : ℝ => p + s • (c • v)) (c • v) t := by
        simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (c • v)).const_add p
      simpa only [Function.comp_def, map_smul, smul_eq_mul] using
        hd.hasFDerivAt.comp_hasDerivAt t ha) hi'
  simpa only [one_smul, zero_smul, add_zero] using he

end Segment

section Interior

variable {n : ℕ}

/-- The physical chirp term per unit damping parameter. -/
@[expose] noncomputable def interiorSeedChirp (α : ℝ) (p : SeedFirstJet n) : ℝ :=
  (1 + 2 * α) * (seedSpacelike p / seedSlope p)

/-- The interior residual changes by the first-jet chirp term alone. -/
theorem acousticInteriorResidual_eq_add_chirp (α δ : ℝ) (p : SeedFirstJet n)
    (H : SeedHessianJet n) :
    acousticInteriorResidual α δ p H = seedResidual α p H + δ * interiorSeedChirp α p := by
  unfold acousticInteriorResidual interiorSeedChirp
  ring

/-- The jet derivative of the physical chirp term, obtained by subtracting
the two derivatives of the interior residual. -/
theorem hasDerivAt_interiorSeedChirp {α t : ℝ} {p : ℝ → SeedFirstJet n}
    {v : SeedFirstJet n} (hp : HasDerivAt p v t)
    (hW : seedSpacelike (p t) ≠ 0) (hw : seedSlope (p t) ≠ 0) :
    HasDerivAt (fun s => interiorSeedChirp α (p s))
      ((1 + 2 * α) * ((seedSpacelikeVariation (p t) v * seedSlope (p t) -
        seedSpacelike (p t) * v.1) / seedSlope (p t) ^ 2)) t := by
  have h (δ : ℝ) := hasDerivAt_acousticInteriorResidual (α := α) (δ := δ) hp
    (hasDerivAt_const t (0 : SeedHessianJet n)) hW hw
  convert (h 1).sub (h 0) using 1
  · funext s
    change interiorSeedChirp α (p s) =
      acousticInteriorResidual α 1 (p s) 0 - acousticInteriorResidual α 0 (p s) 0
    rw [acousticInteriorResidual_eq_add_chirp, acousticInteriorResidual_eq_add_chirp]
    ring
  · unfold acousticInteriorVariation
    ring

/-- The physical chirp term is smooth where the time slope is nonzero. -/
theorem contDiffOn_interiorSeedChirp (α : ℝ) :
    ContDiffOn ℝ ∞ (interiorSeedChirp (n := n) α) {p | seedSlope p ≠ 0} := by
  intro p hp
  apply ContDiffAt.contDiffWithinAt
  change seedSlope p ≠ 0 at hp
  unfold interiorSeedChirp seedSpacelike seedSlope
  fun_prop (disch := exact hp)

/-- The physical chirp denominator defines an open first-jet domain. -/
theorem isOpen_interiorSeedChirpDomain :
    IsOpen {p : SeedFirstJet n | seedSlope p ≠ 0} :=
  (@isOpen_ne ℝ _ _ 0).preimage (by unfold seedSlope; fun_prop)

/-- The interior fixed-trial difference, including the first-order chirp operator,
is exact under the physical segment half-margin budgets. -/
theorem acousticInterior_seed_chirp_normalized_difference
    {α δ c B w₀ W₀ : ℝ} {p v : SeedFirstJet n} (H K : SeedHessianJet n)
    (hc : c ≠ 0) (hw₀ : w₀ ≤ seedSlope p) (hW₀ : W₀ ≤ seedSpacelike p)
    (hwpos : 0 < w₀) (hWpos : 0 < W₀) (hB : 0 ≤ B)
    (htime : |v.1| ≤ B) (hspace : ∑ i, v.2 i ^ 2 ≤ B ^ 2)
    (hwBudget : |c| * B ≤ w₀ / 2)
    (hWBudget : 2 * (|c| * B) + (|c| * B) ^ 2 ≤ W₀ / 2) :
    (acousticInteriorResidual α δ (seedJetSegment p v c 1) (H + c • K) -
      acousticInteriorResidual α δ p H) / c =
      seedTrialOperator α c p v v H K + seedChirpCoefficient (interiorSeedChirp α) c δ 1 p v v := by
  have hb t ht := seed_segment_denominator_lower_bounds hw₀ hW₀ hWpos.le hB
    htime hspace hwBudget hWBudget (t := t) ht
  have hw t ht := ((half_pos hwpos).trans_le (hb t ht).1).ne'
  have hW t ht := ((half_pos hWpos).trans_le (hb t ht).2).ne'
  have hz : (p, v) ∈ seedChirpSegmentDomain {q | seedSlope q ≠ 0} c := hw
  rw [acousticInteriorResidual_eq_add_chirp, acousticInteriorResidual_eq_add_chirp,
    show ∀ a b d e : ℝ, a + b - (d + e) = (a - d) + (b - e) from fun a b d e => by ring,
    add_div, seed_normalized_difference H K hc hW hw]
  unfold seedChirpCoefficient
  rw [one_smul]
  simp only [seedJetSegment, one_smul]
  change (seedTrialOperator α c p v v H K +
    (δ * interiorSeedChirp α (p + c • v) - δ * interiorSeedChirp α p) / c) =
      seedTrialOperator α c p v v H K + δ * seedChirpAverage (interiorSeedChirp α) c (p, v) v
  rw [seedChirpAverage_eq_div isOpen_interiorSeedChirpDomain (contDiffOn_interiorSeedChirp α) hc hz]
  ring

end Interior

section Outer

/-- The scaled outer chirp term per unit damping, retaining the radial chart
coordinate as an input for spatial differentiation. -/
@[expose] noncomputable def outerSeedChirp (α L : ℝ) (z : ℝ × AcousticOuterFirstJet) : ℝ :=
  (1 + 2 * α) / 2 * (acousticOuterNumerator α L z.1 z.2 / acousticOuterSlope α z.2)

/-- The region of nonzero chart denominator, Lorentz numerator and phase slope
for the scaled seed residual. -/
@[expose] def outerSeedChirpDomain (α L : ℝ) : Set (ℝ × AcousticOuterFirstJet) :=
  {z | ScaledAcousticJet.chartDenom α L z.1 ≠ 0 ∧
    acousticOuterNumerator α L z.1 z.2 ≠ 0 ∧ acousticOuterSlope α z.2 ≠ 0}

private theorem contDiffAt_outerSeedNumerator {α L : ℝ} {z : ℝ × AcousticOuterFirstJet}
    (hd : ScaledAcousticJet.chartDenom α L z.1 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q : ℝ × AcousticOuterFirstJet => acousticOuterNumerator α L q.1 q.2) z := by
  unfold acousticOuterNumerator ScaledAcousticJet.numerator ScaledAcousticJet.gradSq
    ScaledAcousticJet.angularCoeff acousticOuterJet ScaledAcousticJet.chartDenom
  dsimp only
  have hd' : ScaledAcousticJet.chartDenom α L z.1 ^ 2 ≠ 0 := pow_ne_zero _ hd
  fun_prop (disch := first | exact hd | exact hd')

private theorem contDiff_outerSeedSlope (α : ℝ) :
    ContDiff ℝ ∞ (fun z : ℝ × AcousticOuterFirstJet => acousticOuterSlope α z.2) := by
  unfold acousticOuterSlope ScaledAcousticJet.slope acousticOuterJet
  fun_prop

/-- The scaled seed denominator conditions define an open set. -/
theorem isOpen_outerSeedChirpDomain (α L : ℝ) : IsOpen (outerSeedChirpDomain α L) := by
  refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
  obtain ⟨hd, hN, hw⟩ := hz
  have hdc : Continuous (fun q : ℝ × AcousticOuterFirstJet =>
      ScaledAcousticJet.chartDenom α L q.1) := by
    unfold ScaledAcousticJet.chartDenom
    fun_prop
  exact (hdc.continuousAt.eventually_ne hd).and
    (((contDiffAt_outerSeedNumerator hd).continuousAt.eventually_ne hN).and
      ((contDiff_outerSeedSlope α).continuous.continuousAt.eventually_ne hw))

/-- The scaled chirp coefficient is smooth on the scaled seed domain. -/
theorem contDiffOn_outerSeedChirp (α L : ℝ) :
    ContDiffOn ℝ ∞ (outerSeedChirp α L) (outerSeedChirpDomain α L) := by
  intro z hz
  exact (contDiffAt_const.mul ((contDiffAt_outerSeedNumerator hz.1).div
    (contDiff_outerSeedSlope α).contDiffAt hz.2.2)).contDiffWithinAt

/-- Varying the damping adds only the outer first-jet contribution. -/
theorem acousticOuterResidual_eq_add_chirp (α L κ δ : ℝ) (p : AcousticOuterFirstJet)
    (H : AcousticOuterSecondJet) :
    acousticOuterResidual α L κ δ p H =
      acousticOuterResidual α L κ 0 p H + δ * outerSeedChirp α L (κ, p) := by
  simp only [acousticOuterResidual, outerSeedChirp, ScaledAcousticJet.scaledRhs,
    acousticOuterNumerator, acousticOuterSlope, ScaledAcousticJet.numerator,
    ScaledAcousticJet.gradSq, ScaledAcousticJet.slope, acousticOuterJet]
  ring

/-- Differentiating the actual scaled graph residual at damping one and zero
isolates the first-jet derivative of the outer chirp term. -/
theorem hasDerivAt_outerSeedChirp_of_graph {α L κ a t : ℝ} {ang : UnitSphere}
    {e : OrthonormalBasis (Fin 3) ℝ Space} {G : ℝ → ℝ × ℝ × Space → ℝ}
    (he : e 0 = (ang : Space))
    (hG : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 2 (G s) (a, κ, (ang : Space)))
    (hslope : ∀ᶠ s in 𝓝 t, phaseGraphSlope α (G s) (a, κ, (ang : Space)) ≠ 0)
    {v : AcousticOuterFirstJet} {K : AcousticOuterSecondJet} :
    let j := fun s => scaledAcousticGraphJet (nullSphereRadius (α * L)) (G s) a κ ang e
    let p := acousticOuterFirst ∘ j
    let H := acousticOuterSecond ∘ j
    HasDerivAt p v t → HasDerivAt H K t → (κ, p t) ∈ outerSeedChirpDomain α L →
    HasDerivAt (fun s => outerSeedChirp α L (κ, p s))
      (fderiv ℝ (fun q => acousticOuterResidual α L κ 1 q (H t)) (p t) v -
        fderiv ℝ (fun q => acousticOuterResidual α L κ 0 q (H t)) (p t) v) t := by
  intro j p H hp hH hz
  have h (δ : ℝ) := hasDerivAt_scaledAcousticGraphRhs (δ := δ) he hG hz.1 hslope hp hH hz.2.1 hz.2.2
  have hsub := (h 1).sub (h 0)
  have hEq : (fun s => scaledAcousticGraphRhs α L 1 (G s) a κ ang -
      scaledAcousticGraphRhs α L 0 (G s) a κ ang) =ᶠ[𝓝 t]
        fun s => outerSeedChirp α L (κ, p s) := by
    filter_upwards [hG, hslope] with s hs hws
    have heq (δ : ℝ) : acousticOuterResidual α L κ δ (p s) (H s) =
        scaledAcousticGraphRhs α L δ (G s) a κ ang := by
      change (acousticOuterJet (acousticOuterFirst (j s)) (acousticOuterSecond (j s))).scaledRhs
        α L κ δ = _
      rw [acousticOuterJet_split]
      exact scaledAcousticGraphJet_scaledRhs_eq he hs hz.1 hws
    rw [← heq 1, ← heq 0, acousticOuterResidual_eq_add_chirp]
    ring
  convert hsub.congr_of_eventuallyEq hEq.symm using 1
  ring

private theorem contDiffOn_outerSeedResidual (α L : ℝ) (H : AcousticOuterSecondJet) :
    ContDiffOn ℝ ∞ (fun q : ℝ × AcousticOuterFirstJet => acousticOuterResidual α L q.1 0 q.2 H)
      (outerSeedChirpDomain α L) := by
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  obtain ⟨hd, hN, hw⟩ := hz
  have hN₂ := mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hN
  have hw₂ := pow_ne_zero 2 hw
  have hd₂ := pow_ne_zero 2 hd
  simp only [acousticOuterResidual, ScaledAcousticJet.scaledRhs,
    ScaledAcousticJet.numeratorκ, ScaledAcousticJet.gradGNumerator, ScaledAcousticJet.numeratorA,
    ScaledAcousticJet.gradGκ, ScaledAcousticJet.gradGa, ScaledAcousticJet.hessGG,
    ScaledAcousticJet.lapG]
  have hn : ContDiffAt ℝ ∞ (fun q : ℝ × AcousticOuterFirstJet =>
      (acousticOuterJet q.2 H).numerator α L q.1) z := contDiffAt_outerSeedNumerator hd
  have hs : ContDiffAt ℝ ∞ (fun q : ℝ × AcousticOuterFirstJet =>
      (acousticOuterJet q.2 H).slope α) z := (contDiff_outerSeedSlope α).contDiffAt
  have hb : ContDiffAt ℝ ∞ (fun q : ℝ × AcousticOuterFirstJet =>
      ScaledAcousticJet.angularCoeff α L q.1) z := by
    unfold ScaledAcousticJet.angularCoeff ScaledAcousticJet.chartDenom
    fun_prop (disch := first | exact hd | exact hd₂)
  have hb' : ContDiffAt ℝ ∞ (fun q : ℝ × AcousticOuterFirstJet =>
      ScaledAcousticJet.angularCoeffκ α L q.1) z := by
    unfold ScaledAcousticJet.angularCoeffκ ScaledAcousticJet.chartDenom
    fun_prop (disch := first | exact hd | exact hd₂ | exact pow_ne_zero _ hd)
  simp only [acousticOuterJet, ScaledAcousticJet.gradSq, ScaledAcousticJet.chartDenom] at *
  fun_prop (disch := first | exact hd | exact hd₂ | exact hN | exact hN₂ | exact hw | exact hw₂)

/-- In the scaled chart the undamped operator uses the endpoint principal
tensor and the first variation with the known second jet held fixed. -/
@[expose] noncomputable def outerSeedTrialOperator (α L κ c : ℝ)
    (p v q : AcousticOuterFirstJet) (H K : AcousticOuterSecondJet) : ℝ :=
  acousticOuterPrincipal α L κ (p + c • v) K +
    seedChirpAverage (fun z : ℝ × AcousticOuterFirstJet => acousticOuterResidual α L z.1 0 z.2 H)
      c ((κ, p), (0, v)) (0, q)

/-- The outer fixed-trial identity uses the scaled correction in the graph
and the same multiplier on both sides of the scaled equation. -/
theorem acousticOuter_seed_chirp_normalized_difference
    {α L κ δ c μ : ℝ} {p v : AcousticOuterFirstJet} (H K : AcousticOuterSecondJet)
    (hc : c ≠ 0)
    (hz : ((κ, p), (0, v)) ∈ seedChirpSegmentDomain (outerSeedChirpDomain α L) c) :
    μ * (acousticOuterResidual α L κ δ (p + c • v) (H + c • K) -
      acousticOuterResidual α L κ δ p H) =
      (μ * c) * (outerSeedTrialOperator α L κ c p v v H K +
        seedChirpCoefficient (outerSeedChirp α L) c δ 1 (κ, p) (0, v) (0, v)) := by
  rw [acousticOuterResidual_add_smul,
    acousticOuterResidual_eq_add_chirp α L κ δ (p + c • v) H,
    acousticOuterResidual_eq_add_chirp α L κ δ p H]
  unfold outerSeedTrialOperator seedChirpCoefficient
  rw [one_smul]
  change _ = (μ * c) * (acousticOuterPrincipal α L κ (p + c • v) K +
    seedChirpAverage (fun z : ℝ × AcousticOuterFirstJet =>
      acousticOuterResidual α L z.1 0 z.2 H) c ((κ, p), (0, v)) (0, v) +
    δ * seedChirpAverage (outerSeedChirp α L) c ((κ, p), (0, v)) (0, v))
  rw [seedChirpAverage_eq_div (isOpen_outerSeedChirpDomain α L) (contDiffOn_outerSeedResidual α L H)
    hc hz, seedChirpAverage_eq_div (isOpen_outerSeedChirpDomain α L) (contDiffOn_outerSeedChirp α L)
    hc hz]
  have hend : ((κ, p) : ℝ × AcousticOuterFirstJet) + c • (0, v) = (κ, p + c • v) := by
    simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
  rw [hend]
  dsimp only
  field_simp [hc]
  ring

end Outer

section Bounds

variable {E P V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem exists_norm_iteratedFDeriv_scaled_comp_le
    (m : ℕ) {U K : Set P} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    {A : P → V} (hA : ContDiffOn ℝ ∞ A U) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : E → P} {x : E} (δ : ℝ),
      ContDiffAt ℝ (m : ℕ) u x → u x ∈ K →
      (∀ j ≤ m, ‖iteratedFDeriv ℝ j u x‖ ≤ B) →
      ∀ j ≤ m, ‖iteratedFDeriv ℝ j (fun y => δ • A (u y)) x‖ ≤ C * |δ| := by
  have hbound (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : E → P} {x : E},
      ContDiffAt ℝ (j : ℕ) u x → u x ∈ K →
      (∀ i ≤ j, ‖iteratedFDeriv ℝ i u x‖ ≤ B) →
      ‖iteratedFDeriv ℝ j (A ∘ u) x‖ ≤ C := by
    have hB : 0 ≤ max B 1 := le_trans zero_le_one (le_max_right _ _)
    let Q : P × (ℝ × ℝ) → V := fun z => z.2.1 • A z.1
    have hQ : ContDiffOn ℝ ∞ Q (U ×ˢ (univ : Set (ℝ × ℝ))) :=
      contDiff_snd.fst.contDiffOn.smul (hA.comp contDiff_fst.contDiffOn fun _ hz => hz.1)
    obtain ⟨C, hC, h⟩ := exists_norm_iteratedFDeriv_parameter_comp_sub_le (E := E) j
      (hU.prod isOpen_univ) hK hB (fun _ hz => ⟨hKU hz.1, trivial⟩) hQ
    refine ⟨C, hC, ?_⟩
    intro u x hu hx hbu
    have hh := h (f := u) (g := u) (D := 0) (δ := 1) (γ := 0) le_rfl
      (by simpa only [abs_one] using le_max_right B (1 : ℝ))
      (by simpa only [abs_zero] using hB) hu hu hx hx
      (fun i hi => (hbu i hi).trans (le_max_left _ _))
      (fun i hi => (hbu i hi).trans (le_max_left _ _))
      (by simp)
    simpa [Q, Function.comp_def] using hh
  choose C hC h using hbound
  refine ⟨∑ j ∈ Finset.range (m + 1), C j, Finset.sum_nonneg (fun j _ => hC j), ?_⟩
  intro u x δ hu hx hbu j hj
  have huj := hu.of_le (show (j : ℕ∞ω) ≤ m by exact_mod_cast hj)
  have hAu := ((hA.contDiffAt (hU.mem_nhds (hKU hx))).of_le
    (show (j : ℕ∞ω) ≤ ∞ by simp)).comp x huj
  change ‖iteratedFDeriv ℝ j (δ • (A ∘ u)) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply hAu, norm_smul, Real.norm_eq_abs, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg δ)
  exact (h j huj hx fun i hi => hbu i (hi.trans hj)).trans
    (Finset.single_le_sum (fun i _ => hC i) (Finset.mem_range_succ_iff.mpr hj))

/-- A uniform bound through order m for the cut source on a compact set
of base jets and cutoff values, including the fixed source normalization. -/
theorem exists_seed_chirp_source_jet_bound (m : ℕ) {U : Set P} (hU : IsOpen U)
    {F : P → ℝ} (hF : ContDiffOn ℝ ∞ F U) {K : Set (P × ℝ)} (hK : IsCompact K)
    (hKU : K ⊆ U ×ˢ univ) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : E → P × ℝ} {x : E} (δ : ℝ),
      ContDiffAt ℝ (m : ℕ) u x → u x ∈ K →
      (∀ j ≤ m, ‖iteratedFDeriv ℝ j u x‖ ≤ B) →
      ∀ j ≤ m, ‖iteratedFDeriv ℝ j (fun y => seedChirpSource F δ (u y).2 (u y).1) x‖ ≤ C * |δ| := by
  have hA : ContDiffOn ℝ ∞ (fun z : P × ℝ => -z.2 * F z.1) (U ×ˢ univ) :=
    contDiff_snd.neg.contDiffOn.mul (hF.comp contDiff_fst.contDiffOn fun _ h => h.1)
  exact exists_norm_iteratedFDeriv_scaled_comp_le (E := E) m
    (hU.prod isOpen_univ) hK hKU hA B

/-- A uniform bound through order m for the cut first-order coefficient
on compact sets of base jets, trial jets and cutoff values with admissible segments. -/
theorem exists_seed_chirp_coefficient_jet_bound (m : ℕ) {U : Set P} (hU : IsOpen U)
    {F : P → ℝ} (hF : ContDiffOn ℝ ∞ F U) (c : ℝ)
    {K : Set ((P × P) × ℝ)} (hK : IsCompact K)
    (hKU : K ⊆ seedChirpSegmentDomain U c ×ˢ univ) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {u : E → (P × P) × ℝ} {x : E} (δ : ℝ),
      ContDiffAt ℝ (m : ℕ) u x → u x ∈ K →
      (∀ j ≤ m, ‖iteratedFDeriv ℝ j u x‖ ≤ B) →
      ∀ j ≤ m, ‖iteratedFDeriv ℝ j
        (fun y => seedChirpCoefficient F c δ (u y).2 (u y).1.1 (u y).1.2) x‖ ≤ C * |δ| := by
  have hA : ContDiffOn ℝ ∞ (fun z : (P × P) × ℝ => z.2 • seedChirpAverage F c z.1)
      (seedChirpSegmentDomain U c ×ˢ univ) :=
    contDiff_snd.contDiffOn.smul ((contDiffOn_seedChirpAverage hU hF c).comp
      contDiff_fst.contDiffOn fun _ hz => hz.1)
  exact exists_norm_iteratedFDeriv_scaled_comp_le (E := E) m
    ((isOpen_seedChirpSegmentDomain hU c).prod isOpen_univ) hK hKU hA B

omit [FiniteDimensional ℝ P] in
/-- With base jet and cutoff fixed, the added coefficient is Lipschitz in the
trial first jet, with Lipschitz constant proportional to the damping magnitude. -/
theorem exists_seed_chirp_coefficient_lipschitz (c : ℝ) {U : Set P} (hU : IsOpen U)
    {F : P → ℝ} (hF : ContDiffOn ℝ ∞ F U)
    {K : Set ((P × P) × ℝ)} (hK : IsCompact K)
    (hKU : K ⊆ seedChirpSegmentDomain U c ×ˢ univ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (δ : ℝ) {p v w : P} {χ : ℝ},
      ((p, v), χ) ∈ K → ((p, w), χ) ∈ K →
      ‖seedChirpCoefficient F c δ χ p v - seedChirpCoefficient F c δ χ p w‖ ≤
        C * |δ| * ‖v - w‖ := by
  let A : (P × P) × ℝ → P →L[ℝ] ℝ := fun z => z.2 • seedChirpAverage F c z.1
  have hOpen := (isOpen_seedChirpSegmentDomain hU c).prod (isOpen_univ (X := ℝ))
  have hA : ContDiffOn ℝ ∞ A (seedChirpSegmentDomain U c ×ˢ univ) :=
    contDiff_snd.contDiffOn.smul ((contDiffOn_seedChirpAverage hU hF c).comp
      contDiff_fst.contDiffOn fun _ hz => hz.1)
  have hloc : LocallyLipschitzOn K A := by
    intro z hz
    have ha : ContDiffAt ℝ 1 A z := (hA.contDiffAt (hOpen.mem_nhds (hKU hz))).of_le (by simp)
    obtain ⟨C, s, hs, hAs⟩ := ha.exists_lipschitzOnWith
    exact ⟨C, s, mem_nhdsWithin_of_mem_nhds hs, hAs⟩
  obtain ⟨C, hC⟩ := hloc.exists_lipschitzOnWith_of_compact hK
  refine ⟨C, C.coe_nonneg, fun δ p v w χ hv hw => ?_⟩
  have h := hC.dist_le_mul _ hv _ hw
  rw [dist_eq_norm, dist_eq_norm] at h
  have hnorm : ‖(((p, v), χ) : (P × P) × ℝ) - ((p, w), χ)‖ = ‖v - w‖ := by
    simp [Prod.norm_def]
  rw [hnorm] at h
  change ‖δ • A ((p, v), χ) - δ • A ((p, w), χ)‖ ≤ _
  calc
    _ = ‖δ • (A ((p, v), χ) - A ((p, w), χ))‖ :=
      congrArg norm (smul_sub δ (A ((p, v), χ)) (A ((p, w), χ))).symm
    _ = |δ| * ‖A ((p, v), χ) - A ((p, w), χ)‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ _ := (mul_le_mul_of_nonneg_left h (abs_nonneg δ)).trans_eq (by ring)

/-- A closed jet constraint yields a compact set of all bounded
segments satisfying the constraint and bounded cutoff multipliers. -/
theorem isCompact_seed_chirp_bounded_segments {D : Set P} (hD : IsClosed D) (c B : ℝ) :
    IsCompact (Metric.closedBall (0 : (P × P) × ℝ) B ∩
      {z | z.1 ∈ seedChirpSegmentDomain D c}) := by
  let : ProperSpace ((P × P) × ℝ) := FiniteDimensional.proper ℝ _
  apply (isCompact_closedBall _ _).inter_right
  have hEq : {z : (P × P) × ℝ | z.1 ∈ seedChirpSegmentDomain D c} =
      ⋂ t : Icc (0 : ℝ) 1, (fun z : (P × P) × ℝ => z.1.1 + (t : ℝ) • (c • z.1.2)) ⁻¹' D := by
    ext z
    simp [seedChirpSegmentDomain]
  rw [hEq]
  exact isClosed_iInter fun _ => hD.preimage (by fun_prop)

end Bounds

section Slack

/-- The source, coefficient-smallness and contraction allowances can be met
simultaneously by a positive bound on the damping magnitude. -/
theorem exists_seed_chirp_slack {r gap high source coeff gain lip : ℝ}
    (hr : 0 < r) (hgap : 0 < gap) :
    ∃ δstar > 0, ∀ δ : ℝ, |δ| ≤ δstar →
      high * source * |δ| ≤ r / 2 ∧ coeff * |δ| ≤ gap ∧ gain * lip * |δ| ≤ 1 / 4 := by
  let d := min (r / (2 * (1 + |high * source|)))
    (min (gap / (1 + |coeff|)) (1 / (4 * (1 + |gain * lip|))))
  have hd : 0 < d := by
    dsimp only [d]
    exact lt_min (div_pos hr (by positivity))
      (lt_min (div_pos hgap (by positivity)) (div_pos zero_lt_one (by positivity)))
  have budget {a b δ : ℝ} (h : |δ| ≤ b / (1 + |a|)) : a * |δ| ≤ b := by
    have hp : 0 < 1 + |a| := by positivity
    have hb := (le_div_iff₀ hp).mp h
    calc
      a * |δ| ≤ (1 + |a|) * |δ| :=
        mul_le_mul_of_nonneg_right (by linarith only [le_abs_self a]) (abs_nonneg δ)
      _ ≤ b := by rwa [mul_comm]
  refine ⟨d, hd, fun δ hδ => ⟨budget ?_, budget ?_, budget ?_⟩⟩
  · rw [div_div]
    exact hδ.trans (min_le_left _ _)
  · exact hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
  · rw [div_div]
    exact hδ.trans ((min_le_right _ _).trans (min_le_right _ _))

variable {H E F G C : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup C] [NormedSpace ℝ C]

/-- The half-radius source bound and quarter contraction bound leave room
for the chirp on the same ball. The unchanged operator A includes the
trial-independent principal perturbation. The inverse is for the perturbed
small coefficients within the original coefficient tolerance. -/
theorem exists_seed_chirp_fixedPoint_and_unique_solution
    (i : H →L[ℝ] E) (hi : Function.Injective i) (j : G →L[ℝ] F)
    (A : H →L[ℝ] F) (B : C →L[ℝ] H →L[ℝ] F)
    (coeff chirp : H → C) (R : H → G →L[ℝ] H) (g s : G)
    (r high low lip extra : ℝ≥0) {δ Cs Ce gap tolerance : ℝ}
    (hsolve : ∀ v ∈ Metric.closedBall (0 : H) r, ∀ f : G,
      (A + B (coeff v + chirp v)) (R v f) = j f)
    (hhigh : ∀ v ∈ Metric.closedBall (0 : H) r, ‖R v‖ ≤ high)
    (hlow : ∀ v ∈ Metric.closedBall (0 : H) r, ∀ w : H,
      ‖i w‖ ≤ low * ‖(A + B (coeff v + chirp v)) w‖)
    (hcoeff : ∀ v ∈ Metric.closedBall (0 : H) r, ∀ w ∈ Metric.closedBall (0 : H) r,
      ‖coeff v - coeff w‖ ≤ lip * ‖i (v - w)‖)
    (hchirp : ∀ v ∈ Metric.closedBall (0 : H) r, ∀ w ∈ Metric.closedBall (0 : H) r,
      ‖chirp v - chirp w‖ ≤ extra * |δ| * ‖i (v - w)‖)
    (hbase : ∀ v ∈ Metric.closedBall (0 : H) r, ‖coeff v‖ ≤ tolerance - gap)
    (hadded : ∀ v ∈ Metric.closedBall (0 : H) r, ‖chirp v‖ ≤ Ce * |δ|)
    (hs : ‖s‖ ≤ Cs * |δ|)
    (hsource : (high : ℝ) * ‖g‖ ≤ r / 2)
    (hsmall : (low : ℝ) * ‖B‖ * lip * r ≤ 1 / 4)
    (hsourceSlack : (high : ℝ) * Cs * |δ| ≤ r / 2)
    (hcoeffSlack : Ce * |δ| ≤ gap)
    (hlipSlack : (low : ℝ) * ‖B‖ * (extra * |δ|) * r ≤ 1 / 4) :
    (∀ v ∈ Metric.closedBall (0 : H) r, ‖coeff v + chirp v‖ ≤ tolerance) ∧
    ∃ u : H, ‖u‖ ≤ r ∧ R u (g + s) = u ∧ (A + B (coeff u + chirp u)) u = j (g + s) ∧
      ∀ v : H, ‖v‖ ≤ r → (A + B (coeff v + chirp v)) v = j (g + s) → v = u := by
  constructor
  · intro v hv
    have h := (norm_add_le (coeff v) (chirp v)).trans (add_le_add (hbase v hv) (hadded v hv))
    linarith only [h, hcoeffSlack]
  let L : ℝ≥0 := lip + extra * ⟨|δ|, abs_nonneg δ⟩
  have hL : (L : ℝ) = (lip : ℝ) + extra * |δ| := rfl
  apply exists_seed_fixedPoint_and_unique_solution i hi j A B (fun v => coeff v + chirp v)
    R (g + s) r high low L hsolve hhigh hlow
  · intro v hv w hw
    rw [hL, add_mul, show coeff v + chirp v - (coeff w + chirp w) =
      (coeff v - coeff w) + (chirp v - chirp w) by abel]
    exact (norm_add_le _ _).trans (add_le_add (hcoeff v hv w hw) (hchirp v hv w hw))
  · have h := mul_le_mul_of_nonneg_left ((norm_add_le g s).trans
      (add_le_add le_rfl hs)) high.coe_nonneg
    linarith only [h, hsource, hsourceSlack]
  · have hhalf : (low : ℝ) * ‖B‖ * L * r ≤ 1 / 2 := by
      rw [hL, mul_add, add_mul]
      linarith only [hsmall, hlipSlack]
    exact hhalf.trans_lt (by norm_num)

end Slack

/-- The physical coefficient applies the averaged quotient-rule formula to
the test first jet. The cutoff multiplies the result after differentiation. -/
theorem interiorSeedChirpCoefficient_apply
    {n : ℕ} {α c δ χ : ℝ} {p v : SeedFirstJet n} (q : SeedFirstJet n)
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, seedSlope (seedJetSegment p v c t) ≠ 0)
    (hW : ∀ t ∈ Icc (0 : ℝ) 1, seedSpacelike (seedJetSegment p v c t) ≠ 0) :
    seedChirpCoefficient (interiorSeedChirp α) c δ χ p v q =
      δ * χ * ∫ t in (0 : ℝ)..1,
        let z := seedJetSegment p v c t
        (1 + 2 * α) * ((seedSpacelikeVariation z q * seedSlope z -
          seedSpacelike z * q.1) / seedSlope z ^ 2) := by
  have hz : (p, v) ∈ seedChirpSegmentDomain {z | seedSlope z ≠ 0} c := hw
  change δ * (χ * seedChirpAverage (interiorSeedChirp α) c (p, v) q) = _
  rw [seedChirpAverage_apply isOpen_interiorSeedChirpDomain (contDiffOn_interiorSeedChirp α) hz,
    mul_assoc]
  congr 2
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  let z := seedJetSegment p v c t
  change fderiv ℝ (interiorSeedChirp α) z q = _
  have ha : HasDerivAt (fun s : ℝ => z + s • q) q 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const q).const_add z
  have h₁ := hasDerivAt_interiorSeedChirp (α := α) ha
    (by simpa only [zero_smul, add_zero] using hW t ht)
    (by simpa only [zero_smul, add_zero] using hw t ht)
  have hcd : ContDiffAt ℝ ∞ (interiorSeedChirp α) z :=
    (contDiffOn_interiorSeedChirp α).contDiffAt
      (isOpen_interiorSeedChirpDomain.mem_nhds (show z ∈ {z | seedSlope z ≠ 0} from hw t ht))
  have hd : HasFDerivAt (interiorSeedChirp α) (fderiv ℝ (interiorSeedChirp α) z)
      (z + (0 : ℝ) • q) := by
    simpa only [zero_smul, add_zero] using (hcd.differentiableAt (by simp)).hasFDerivAt
  have h₂ : HasDerivAt (fun s : ℝ => interiorSeedChirp α (z + s • q))
      (fderiv ℝ (interiorSeedChirp α) z q) 0 := by
    simpa only [Function.comp_def] using hd.comp_hasDerivAt 0 ha
  simpa only [zero_smul, add_zero] using h₂.unique h₁

/-- On the uncut region an exact trial difference and its negative base source
give the damped residual equation at the trial fixed point. -/
theorem seed_chirp_fixedPoint_residual_zero_iff {endpoint base scale operator : ℝ}
    (hscale : scale ≠ 0) (hdiff : (endpoint - base) / scale = operator) :
    operator = -base / scale ↔ endpoint = 0 := by
  rw [← hdiff, div_left_inj₀ hscale]
  constructor <;> intro h <;> linarith only [h]

/-- In the physical normalization the source cutoff multiplies the negative
base residual with the inverse correction scale already included. -/
theorem interior_seed_chirp_source_eq {n : ℕ} (α δ c χ : ℝ)
    (p : SeedFirstJet n) (H : SeedHessianJet n) :
    χ * (-acousticInteriorResidual α δ p H / c) =
      χ * (-seedResidual α p H / c) + seedChirpSource (interiorSeedChirp α) δ (χ / c) p := by
  rw [acousticInteriorResidual_eq_add_chirp]
  simp only [seedChirpSource, smul_eq_mul]
  ring

/-- In the outer normalization the source cutoff includes the original
scaled-equation multiplier, and the base residual uses the same fixed jet. -/
theorem outer_seed_chirp_source_eq (α L κ δ μ χ : ℝ)
    (p : AcousticOuterFirstJet) (H : AcousticOuterSecondJet) :
    χ * (-μ * acousticOuterResidual α L κ δ p H) =
      χ * (-μ * acousticOuterResidual α L κ 0 p H) +
        seedChirpSource (outerSeedChirp α L) δ (χ * μ) (κ, p) := by
  rw [acousticOuterResidual_eq_add_chirp]
  simp only [seedChirpSource, smul_eq_mul]
  ring

/-- The outer chirp integrand is the difference of the actual graph residual
variations at unit and zero damping. It acts only on the test first jet. -/
theorem outerSeedChirp_fderiv_apply_of_graph {α L κ a t : ℝ} {ang : UnitSphere}
    {e : OrthonormalBasis (Fin 3) ℝ Space} {G : ℝ → ℝ × ℝ × Space → ℝ}
    (he : e 0 = (ang : Space))
    (hG : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 2 (G s) (a, κ, (ang : Space)))
    (hslope : ∀ᶠ s in 𝓝 t, phaseGraphSlope α (G s) (a, κ, (ang : Space)) ≠ 0)
    {v : AcousticOuterFirstJet} {K : AcousticOuterSecondJet} :
    let j := fun s => scaledAcousticGraphJet (nullSphereRadius (α * L)) (G s) a κ ang e
    let p := acousticOuterFirst ∘ j
    let H := acousticOuterSecond ∘ j
    HasDerivAt p v t → HasDerivAt H K t → (κ, p t) ∈ outerSeedChirpDomain α L →
    fderiv ℝ (outerSeedChirp α L) (κ, p t) (0, v) =
      fderiv ℝ (fun q => acousticOuterResidual α L κ 1 q (H t)) (p t) v -
        fderiv ℝ (fun q => acousticOuterResidual α L κ 0 q (H t)) (p t) v := by
  intro j p H hp hH hz
  have hD : DifferentiableAt ℝ (outerSeedChirp α L) (κ, p t) :=
    ((contDiffOn_outerSeedChirp α L).contDiffAt
      ((isOpen_outerSeedChirpDomain α L).mem_nhds hz)).differentiableAt (by simp)
  have hpair : HasDerivAt (fun s => (κ, p s)) (0, v) t := (hasDerivAt_const t κ).prodMk hp
  have hd : HasDerivAt (fun s => outerSeedChirp α L (κ, p s))
      (fderiv ℝ (outerSeedChirp α L) (κ, p t) (0, v)) t :=
    by simpa only [Function.comp_def] using hD.hasFDerivAt.comp_hasDerivAt t hpair
  exact hd.unique (hasDerivAt_outerSeedChirp_of_graph he hG hslope hp hH hz)

/-- The cut outer coefficient is the integral of the scaled first-jet
derivative along the trial segment at fixed radial coordinate. -/
theorem outerSeedChirpCoefficient_apply
    {α L κ c δ χ : ℝ} {p v : AcousticOuterFirstJet} (q : AcousticOuterFirstJet)
    (hz : ((κ, p), (0, v)) ∈ seedChirpSegmentDomain (outerSeedChirpDomain α L) c) :
    seedChirpCoefficient (outerSeedChirp α L) c δ χ (κ, p) (0, v) (0, q) =
      δ * χ * ∫ t in (0 : ℝ)..1, fderiv ℝ (outerSeedChirp α L) (κ, p + t • (c • v)) (0, q) := by
  change δ * (χ * seedChirpAverage (outerSeedChirp α L) c ((κ, p), (0, v)) (0, q)) = _
  rw [seedChirpAverage_apply (isOpen_outerSeedChirpDomain α L) (contDiffOn_outerSeedChirp α L) hz,
    mul_assoc]
  simp only [Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]

/-- Pointwise bounds on the cut derivatives give weighted L² bounds, with
a volume factor from the chosen measure. A bound on the masses of a family
of measures therefore gives a uniform estimate. -/
theorem eLpNorm_seed_chirp_jet_le {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {μ : MeasureTheory.Measure E} {f : E → V} {j : ℕ} {C δ : ℝ}
    (hf : MeasureTheory.AEStronglyMeasurable (iteratedFDeriv ℝ j f) μ)
    (hb : ∀ᵐ x ∂μ, ‖iteratedFDeriv ℝ j f x‖ ≤ C * |δ|) :
    MeasureTheory.eLpNorm (iteratedFDeriv ℝ j f) 2 μ ≤
      μ univ ^ (1 / 2 : ℝ) * ENNReal.ofReal (C * |δ|) := by
  simpa only [ENNReal.toReal_ofNat, one_div] using
    (MeasureTheory.eLpNorm_le_of_ae_bound (p := 2) hf hb)

end NLW
