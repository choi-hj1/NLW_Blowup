module

public import NLW.Acoustic.GraphJoinPlateauEndpoint
public import NLW.Scalar.LevelGapRealizedRows2

import NLW.Acoustic.GraphTrialEvaluatedJets
import all NLW.Scalar.LevelPhysicalTests
import all NLW.Scalar.LevelAdjointNormComparison
import all NLW.Scalar.LevelGapIntegratedCommutator
import all NLW.Scalar.LevelGapRealizedAssembly
import NLW.Acoustic.GraphTrialAllMetricJets
import Mathlib.Tactic.Linarith

/-! # The gap clause for Lemma 9.4 at the enlarged plateau

The endpoint asks for one budget at a fixed reference scale, before the
schedule and before the start of the tested tail. -/

public section

noncomputable section

open Function Filter MeasureTheory Metric Set
open scoped ContDiff FourierTransform SchwartzMap Matrix.Norms.Elementwise

namespace NLW

local notation "ST" => ℝ × Space
local notation "μ[" a "]" => (volume.restrict (Ioi a))
local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Wave" => (Angles × ℝ) × Space

/-- Section 9.2, Lemma 9.4: the scheduled gap clause at a fixed `h`. The schedule, tail start, test
and neighboring level are chosen after the four budget parameters. -/
@[expose] def GraphJoinPlateauGapClause
    (B : Fin 3 → ST → ℝ) (g : Fin 3 → Fin 3 → ST → ℝ) (V : ST → ℝ)
    (h δ b t₀ η Rcoeff rKernel Cb cGap εwidth : ℝ) (n K width : ℕ → ℝ) : Prop :=
  ∃ (GapCost gapDelay εgap : ℕ → ℝ) (gapStart : ℝ),
  (∀ i, 0 ≤ GapCost i) ∧ (∀ i, 0 < εgap i) ∧
  ∀ (A t : ℕ → ℝ) (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop),
    (∀ i, 0 < t i) → (∀ i, 4 < A i) →
    (∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) →
    (∀ i, (n i ^ 16 - Real.log h⁻¹) / δ ≤ A i / 2) →
    (∀ i, gapDelay i ≤ A i / 2) →
    (∀ i a, A i - Real.sqrt (A i) ≤ a →
      (width i)⁻¹ ≤ (2 * Real.pi * cGap⁻¹) * sourceScheduleScale h δ a ^ (-εwidth)) →
    ∀ a₀ ≥ max (max (t₀ + 2 * η) 0) gapStart,
    let H := sourceScheduleScale h δ
    let N := delayedLevelCount A hs
    (∀ a ≥ a₀, H a ≤ εgap (N a)) →
    (∀ i a, A i - Real.sqrt (A i) ≤ a → H a ≤ εgap (i + 1)) →
    let kernels := levelPhysicalCutoffKernels rKernel H g (levelTransitionLo K width)
      (levelTransitionHi K width)
    let Popp := physicalLevelOperator B g V b
    let Q := fun i (v : ST → ℝ) ↦ v - physicalLevelKernelTest (kernels i) v
    let Wplus := weightedLevelFrequencyWeight hs t K (100 * δ) h δ Cb⁻¹
    let Wminus := weightedLevelFrequencyWeight hs t K (100 * δ) h δ Cb
    ∀ (w : weightedLevelCompactTests (Ioi a₀ ×ˢ closedBall (0 : Space) Rcoeff)) (j : ℕ),
      let q := physicalLevelTestPairs H A kernels w
      let X := fun z : ST ↦ levelWeightedOutput (levelDelayLog h δ z.1)
        (fun ξ ↦ Real.log (Wplus (z.1, ξ))) (q 0 z.1) z.2
      let Y := fun z : ST ↦ (Wminus z)⁻¹ • weightedLevelTestFourier (Popp w) z
      let gap := fun i (z : ST) ↦ levelRamp (A i) (Real.sqrt (A i)) z.1 *
        (Popp (Q i w) z - Q i (Popp w) z)
      let G := (if j = 0 then 0 else gap (j - 1)) - gap j
      lpNorm (weightedLevelTestFourier
        (physicalLevelWeightedTest (smoothLevel (100 * δ) (δ / 32) A t j) G))
        2 (sourceTailMeasure a₀) ^ 2 ≤
        ∫ a in {a | max j 1 ≤ N a}, GapCost (N a - 1) * H a ^ (1 / 4 : ℝ) *
          (lpNorm (fun ξ ↦ X (a, ξ)) 2 volume ^ 2 +
            lpNorm (fun ξ ↦ Y (a, ξ)) 2 volume ^ 2) ∂μ[a₀]

/-- (9.5), for Lemma 9.4: the schedule separation in the plateau clause supplies the monotone
delayed start required by the integrated commutator theorem. -/
theorem monotone_level_gap_endpoint_start {A t : ℕ → ℝ} (ht : ∀ i, 0 < t i)
    (hsep : ∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) :
    Monotone (fun i ↦ A i - Real.sqrt (A i)) := by
  apply monotone_nat_of_le_succ
  intro i
  have hi := hsep i
  linarith only [hi, ht i, Real.sqrt_nonneg (A i)]

/-- The potential in (9.1), for Lemma 9.4: the fast potential in the symbol-moment theorem is
exactly `graphJoinPhysicalPotential`, including the clock normalization. -/
theorem graphJoinPhysicalPotential_eq_levelGap (h δ : ℝ) (W : ST → ℝ) (V : ℝ → ℝ) :
    graphJoinPhysicalPotential h δ W V = fun z ↦
      (sourceScheduleScale h δ z.1)⁻¹ ^ 2 * V (levelGapFastPhase h δ z.1) + W z := by
  funext z
  exact congrArg (fun θ ↦ (sourceScheduleScale h δ z.1)⁻¹ ^ 2 * V θ + W z)
    (one_div (δ * sourceScheduleScale h δ z.1))

/-- Step 2 of the proof of Proposition 9.1: weighting the neighboring commutators separately, as in
the symbol-moment theorem, gives exactly the weighted difference in the clause. -/
theorem level_gap_endpoint_weighted_difference
    (r h δ b : ℝ) (g : Fin 3 → Fin 3 → ST → ℝ) (B : Fin 3 → ST → ℝ) (V : ST → ℝ)
    (K width A t : ℕ → ℝ) (w : ST → ℝ) (j : ℕ) :
    let H := sourceScheduleScale h δ
    let F := smoothLevel (100 * δ) (δ / 32) A t j
    let f := weightedPhysicalGapLevel r H g B V b K width A F w
    let kernels := levelPhysicalCutoffKernels r H g (levelTransitionLo K width)
      (levelTransitionHi K width)
    let P := physicalLevelOperator B g V b
    let Q := fun i (v : ST → ℝ) ↦ v - physicalLevelKernelTest (kernels i) v
    let gap := fun i (z : ST) ↦ levelRamp (A i) (Real.sqrt (A i)) z.1 *
      (P (Q i w) z - Q i (P w) z)
    (if j = 0 then 0 else f (j - 1)) - f j =
      physicalLevelWeightedTest F ((if j = 0 then 0 else gap (j - 1)) - gap j) := by
  intro H F f kernels P Q gap
  have hf (i : ℕ) : f i = physicalLevelWeightedTest F (gap i) := rfl
  by_cases hj : j = 0
  · simp only [hj, ite_true, hf]
    funext z
    simp only [physicalLevelWeightedTest, Pi.sub_apply, Pi.zero_apply, mul_sub, mul_zero]
  · simp only [hj, ite_false, hf]
    funext z
    simp only [physicalLevelWeightedTest, Pi.sub_apply, mul_sub]

/-- Proof of Lemma 9.4: cutting the time measure down to a later tail does not change an integral of
a source density that vanishes before the new start. The active-count set is left unchanged. -/
theorem level_gap_endpoint_setIntegral_later {a₀ a : ℝ} (ha : a₀ ≤ a)
    {E : Set ℝ} {f : ℝ → ℝ} (hf : ∀ s ≤ a, f s = 0) :
    (∫ s in E, f s ∂μ[a₀]) = ∫ s in E, f s ∂μ[a] := by
  calc
    _ = ∫ s in Ioi a, f s ∂(μ[a₀].restrict E) :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero (fun s hs ↦ hf s (le_of_not_gt hs))).symm
    _ = _ := by
      rw [Measure.restrict_comm (measurableSet_Ioi : MeasurableSet (Ioi a)),
        Measure.restrict_restrict_of_subset (Ioi_subset_Ioi ha)]

/-- Proof of Lemma 9.4: the exact `X` and `Y` weights do not extend the temporal support of the
test. This allows the signed stage density computed at a fixed start (with larger tail) to be used
without any further budget on a later tail. -/
theorem level_gap_endpoint_density_zero_before
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V : ST → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hV : ContDiff ℝ ∞ V)
    {a s R b h δ Cb : ℝ} (hs : s ≤ a) (w : weightedLevelCompactTests (Ioi a ×ˢ closedBall (0 : Space) R))
    {A t K : ℕ → ℝ} (hA : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (kernels : ℕ → ST × Space → ℝ) :
    let H := sourceScheduleScale h δ
    let q := physicalLevelTestPairs H A kernels w
    let X := levelWeightedOutput (levelDelayLog h δ s)
      (fun ξ ↦ Real.log (weightedLevelFrequencyWeight hA t K (100 * δ) h δ Cb⁻¹ (s, ξ))) (q 0 s)
    let Y := fun ξ ↦ (weightedLevelFrequencyWeight hA t K (100 * δ) h δ Cb (s, ξ))⁻¹ •
      weightedLevelTestFourier (physicalLevelOperator B g V b w) (s, ξ)
    (∀ ξ, X ξ = 0) ∧ (∀ ξ, Y ξ = 0) := by
  intro H q X Y
  have hnot : s ∉ Prod.fst '' tsupport (w : ST → ℝ) := by
    rintro ⟨z, hz, rfl⟩
    exact (not_lt_of_ge hs) (w.property.2.2 hz).1
  have hdot : s ∉ Prod.fst '' tsupport (physicalLevelTimeDerivative w) :=
    fun hx ↦ hnot (image_mono (physicalLevelTimeDerivative_test w.property.1).2 hx)
  have hop : s ∉ Prod.fst '' tsupport (physicalLevelOperator B g V b w) :=
    fun hx ↦ hnot (image_mono (physicalLevelOperator_test hB hg hV b w.property.1).2 hx)
  constructor
  · intro ξ
    change levelWeightedOutput _ _ (physicalLevelTestPairs H A kernels w 0 s) ξ = 0
    rw [physicalLevelTestPairs_zero_eq_identity]
    simp only [levelWeightedOutput, levelIdentityPair,
      weightedLevelTestFourier_eq_zero_of_time (z := (s, ξ)) hnot,
      weightedLevelTestFourier_eq_zero_of_time (z := (s, ξ)) hdot, smul_zero]
    rw [show WithLp.toLp 2 ((0 : ℂ), (0 : ℂ)) = 0 from rfl, smul_zero]
  · intro ξ
    simp only [Y, weightedLevelTestFourier_eq_zero_of_time (z := (s, ξ)) hop, smul_zero]

/-- Replacing the cyclic frequency and width by their radian multiples in the
physical Hill blocks produces the endpoint cutoff, with no change of width. -/
theorem level_gap_endpoint_radian_cutoff (n w : ℝ) :
    levelGapRadialCutoff ((2 * Real.pi) * (n / (2 * Real.pi)))
      ((2 * Real.pi) * (w / (2 * Real.pi))) = levelGapRadialCutoff n w := by
  have hn := mul_ne_zero two_ne_zero Real.pi_ne_zero
  rw [mul_div_cancel₀ _ hn, mul_div_cancel₀ _ hn]

/-- The left metric margin for the flat-to-transition insertion follows
from the upper ellipticity scale and the endpoint's margin `100 * Mgeo`. -/
theorem level_gap_endpoint_lower_metric_margin {C Mgeo : ℝ} {K width : ℕ → ℝ}
    (hM : 1 ≤ Mgeo) (hC : 100 * Mgeo ≤ C) {i : ℕ} (hK : 0 < K i) (hw : 0 < width i) :
    Mgeo ^ 2 * (K i / C) ^ 2 < levelTransitionLo K width i ^ 2 := by
  have hMp : 0 < Mgeo := zero_lt_one.trans_le hM
  have hCp : 0 < C := (mul_pos (by norm_num) hMp).trans_le hC
  have hleft := (levelTransition_bounds hK hw).1
  have hlt : Mgeo * (K i / C) < K i / 2 := by
    rw [← mul_div_assoc, div_lt_iff₀ hCp]
    have hm : 2 * Mgeo < C := by linarith only [hC, hMp]
    nlinarith only [mul_lt_mul_of_pos_right hm hK]
  rw [← mul_pow]
  exact pow_lt_pow_left₀ (hlt.trans hleft) (mul_nonneg hMp.le (div_nonneg hK.le hCp.le)) (by decide)

/-- The exact product tail measure restricts monotonically as the starting
time increases; finite squared norms inherit that monotonicity. -/
theorem level_gap_endpoint_lpNorm_sq_later {a₀ a : ℝ} (ha : a₀ ≤ a)
    {F : ST → ℂ} (hF : MemLp F 2 (sourceTailMeasure a₀)) :
    lpNorm F 2 (sourceTailMeasure a) ^ 2 ≤ lpNorm F 2 (sourceTailMeasure a₀) ^ 2 := by
  have hμ : sourceTailMeasure a ≤ sourceTailMeasure a₀ :=
    Measure.prod_mono (Measure.restrict_mono (Ioi_subset_Ioi ha) le_rfl) le_rfl
  apply pow_le_pow_left₀ lpNorm_nonneg _ 2
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hF.eLpNorm_ne_top (eLpNorm_mono_measure F hμ)

/-- Proof of Lemma 9.4: a weighted neighbor estimate obtained on a fixed earlier tail can be used on
the test's own tail, with the same cost. The two measures in the conclusion are exactly the ones in
the plateau clause. -/
theorem level_gap_endpoint_bound_later
    {a₀ a h δ b Cb R : ℝ} (ha : a₀ ≤ a)
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V : ST → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hV : ContDiff ℝ ∞ V)
    {G : ST → ℝ} (hG : ContDiff ℝ ∞ G) (hGc : HasCompactSupport G)
    (w : weightedLevelCompactTests (Ioi a ×ˢ closedBall (0 : Space) R))
    {A t K : ℕ → ℝ} (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (kernels : ℕ → ST × Space → ℝ) (Cost : ℕ → ℝ) (j : ℕ) :
    let H := sourceScheduleScale h δ
    let N := delayedLevelCount A hs
    let q := physicalLevelTestPairs H A kernels w
    let X := fun s ↦ levelWeightedOutput (levelDelayLog h δ s)
      (fun ξ ↦ Real.log (weightedLevelFrequencyWeight hs t K (100 * δ) h δ Cb⁻¹ (s, ξ))) (q 0 s)
    let Y := fun s ξ ↦ (weightedLevelFrequencyWeight hs t K (100 * δ) h δ Cb (s, ξ))⁻¹ •
      weightedLevelTestFourier (physicalLevelOperator B g V b w) (s, ξ)
    let d := fun s ↦ Cost (N s - 1) * H s ^ (1 / 4 : ℝ) *
      (lpNorm (X s) 2 volume ^ 2 + lpNorm (Y s) 2 volume ^ 2)
    let E := {s | max j 1 ≤ N s}
    lpNorm (weightedLevelTestFourier G) 2 (sourceTailMeasure a₀) ^ 2 ≤ (∫ s in E, d s ∂μ[a₀]) →
    lpNorm (weightedLevelTestFourier G) 2 (sourceTailMeasure a) ^ 2 ≤ (∫ s in E, d s ∂μ[a]) := by
  intro H N q X Y d E hb
  have hd (s : ℝ) (hsa : s ≤ a) : d s = 0 := by
    obtain ⟨hx, hy⟩ := level_gap_endpoint_density_zero_before (Cb := Cb) (K := K) (t := t) (b := b)
      (h := h) (δ := δ) hB hg hV hsa w hs kernels
    have hx' : X s = 0 := funext hx
    have hy' : Y s = 0 := funext hy
    rw [show d s = Cost (N s - 1) * H s ^ (1 / 4 : ℝ) *
      (lpNorm (X s) 2 volume ^ 2 + lpNorm (Y s) 2 volume ^ 2) from rfl, hx', hy']
    simp only [show (0 : Space → WithLp 2 (ℂ × ℂ)) = fun _ ↦ 0 from rfl,
      show (0 : Space → ℂ) = fun _ ↦ 0 from rfl, lpNorm_fun_zero, zero_pow (by decide : 2 ≠ 0),
      add_zero, mul_zero]
  exact (level_gap_endpoint_lpNorm_sq_later ha (memLp_weightedLevelTestFourier_sourceTail hG hGc a₀)).trans
    (hb.trans_eq (level_gap_endpoint_setIntegral_later ha hd))

section Realized

variable {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]

/-- The last conjunct of `GraphJoinPlateauPhysicalEstimates` is the predicate for Lemma 9.4, with
the enlarged plateau for the coefficients but the original radius for the tests. This is a
projection, not a proof of the estimate. -/
theorem GraphJoinPlateauPhysicalEstimates.gapClause
    {p : ℕ} {rate : Angles} {eG : G ≃L[ℝ] Slow} {eW : Y ≃L[ℝ] Wave}
    {base : Slow → ℝ} {L₁ L₂ δ r R ε M t₀ hTrial bTrial μ η εwidth : ℝ}
    {P v : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ} (hr : 1 < r)
    (hPhys : GraphJoinPlateauPhysicalEstimates p rate eG eW L₁ L₂ δ hr R ε base η εwidth)
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ 0 r R ε (1 / 2) M P v corr wave
      t₀ hTrial bTrial μ) :
    let q := 1 + 15 * (r - 1) / 16
    let hq : 0 < q := by dsimp only [q]; linarith only [hr]
    let hqr : q < r := by dsimp only [q]; linarith only [hr]
    let ψ := graphJoinRealizedPotentialPhase rate eG R base corr
    let B := fun h i z ↦ graphGlobalDrift t₀ η hq hqr (ψ h δ) z i
    let d := fun h ↦ graphGlobalMatrix t₀ η hq hqr (ψ h δ)
    let W := fun h ↦ graphGlobalPotential t₀ η hq hqr p (ψ h δ)
      (graphJoinRealizedPotentialProfile rate eW R P wave h δ) (sourceScheduleScale h δ)
      (fun s ↦ P (1 / (δ * sourceScheduleScale h δ s)))
    let Vhill := fun θ ↦ (p : ℝ) * P θ ^ (p - 1)
    let strip := stripWidth (pulseExponent p) / Real.sqrt (((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
    ∀ (n wGap : ℕ → ℝ) (S : ℕ → ℝ → Matrix (Fin 2) (Fin 2) ℝ) (cGap Mmetric : ℝ),
      1 ≤ Mmetric →
      (∀ h ∈ Ioo (0 : ℝ) hTrial, ∀ z (ξ : Space),
        ∑ i, ∑ j, d h i j z * ξ i * ξ j ≤ Mmetric ^ 2 * ‖ξ‖ ^ 2) →
      Tendsto n atTop atTop → 0 < cGap → 0 < strip →
      (∀ i, cGap * Real.exp (-2 * strip * n i) ≤ wGap i) →
      (∀ i, ContDiff ℝ ∞ (S i) ∧ Function.Periodic (S i) Real.pi ∧
        (∀ θ, (S i θ).IsSymm) ∧
        ∀ k, |k - n i| ≤ 2 * wGap i → ∀ θ,
          (annularEnergyMatrix (S i ∘ Prod.snd) (levelGapGenerator Vhill) (0, 1) (k, θ)).PosDef) →
      ∀ (Cb : ℝ) (σ : ℕ → ℕ), 100 * Mmetric ≤ Cb → StrictMono σ →
      let K := fun i ↦ n (σ i) / (2 * Real.pi)
      let width := fun i ↦ wGap (σ i) / (2 * Real.pi)
      (∀ i, 1 ≤ K i ∧ 2 < K i / Cb) →
      (∀ i j, i < j → Cb ^ 2 * K i ≤ K j ∧ 4 * ((p : ℝ) + 1) * Cb ^ 2 * K i ≤ K j) →
      (∀ i,
        let χ := levelGapRadialCutoff (n (σ i)) (wGap (σ i))
        (∀ k ∉ Icc (n (σ i) - wGap (σ i)) (n (σ i) + wGap (σ i)), χ k = 0) ∧
        (∀ k ∈ Icc (levelTransitionLo K width i) (levelTransitionHi K width i),
          χ ((2 * Real.pi) * k) = 1) ∧
        (∀ k, χ k ≠ 0 → ∀ θ,
          (annularEnergyMatrix (S (σ i) ∘ Prod.snd)
            (levelGapGenerator Vhill) (0, 1) (k, θ)).PosDef) ∧
        ∀ j, ContDiff ℝ ∞ (levelGapProfiles Vhill (S (σ i)) χ j)) →
      ∀ (h : ℝ), h ∈ Ioo (0 : ℝ) hTrial → h ≤ Real.exp (-1) →
      (∀ a > t₀, ∀ (x ξ : Space) (i : ℕ),
        let H := sourceScheduleScale h δ a
        let k := Real.sqrt (levelMetricSq (levelScheduleMetric (d h) a x) (H • ξ))
        k ∈ Icc (levelTransitionLo K width i) (levelTransitionHi K width i) →
        H * japaneseBracket ξ ∈ Ioo (10 * K i / Cb) (Cb * K i / 10)) →
      GraphJoinPlateauGapClause (B h) (d h) (graphJoinPhysicalPotential h δ (W h) Vhill)
        h δ (graphTrialDensityRate p δ) t₀ η (r - (r - 1) / 8) ((r - 1) / 160)
        Cb cGap εwidth (n ∘ σ) K width := by
  intro q hq hqr ψ B d W Vhill strip n wGap S cGap Mmetric hM hd hn hc hs hw hS
  obtain ⟨_, _, _, _, _, _, _, _, _, _, hgap⟩ :=
    hPhys.2.2 M P v corr wave t₀ hTrial bTrial μ hData n wGap S cGap Mmetric hM hd hn hc hs hw hS
  exact hgap

/-- (6.17), for Lemma 9.4: the three plateau coefficients have one compact exterior, with drift and
remainder zero and with the identity matrix as metric. This uses the coefficient plateau, not the
radius of the tests. -/
theorem exists_graph_join_plateau_gap_exterior
    {t₀ η r₀ r : ℝ} (hr₀ : 0 < r₀) (hr₀r : r₀ < r) (p : ℕ)
    (ψ Φ : ST → ℝ) (H P : ℝ → ℝ) :
    let B := fun i z ↦ graphGlobalDrift t₀ η hr₀ hr₀r ψ z i
    let g := graphGlobalMatrix t₀ η hr₀ hr₀r ψ
    let W := graphGlobalPotential t₀ η hr₀ hr₀r p ψ Φ H P
    ∃ (S : Set Space) (y₀ : Space), IsCompact S ∧ y₀ ∉ S ∧
      (∀ i a x, x ∉ S → B i (a, x) = 0) ∧
      (∀ a x, x ∉ S → ∀ i j, g i j (a, x) = if i = j then 1 else 0) ∧
      (∀ a x, x ∉ S → W (a, x) = 0) := by
  intro B g W
  let S := tsupport (graphSourceCutoff hr₀ hr₀r)
  obtain ⟨_, hc, hsub, _, _⟩ := graph_source_cutoff_spec hr₀ hr₀r
  obtain ⟨y₀, hy₀⟩ := exists_norm_eq Space (hr₀.trans hr₀r).le
  have hy : y₀ ∉ S := by
    intro hy
    have ht := mem_ball_zero_iff.mp (hsub hy)
    exact (lt_irrefl r) (hy₀ ▸ ht)
  refine ⟨S, y₀, hc.isCompact, hy, ?_, ?_, ?_⟩
  · intro i a x hx
    have he := (graph_global_coefficients_eq_exterior (t₀ := t₀) (η := η) hr₀ hr₀r
      p ψ Φ H P (z := (a, x)) hx).1
    exact congrArg (fun z : Space ↦ z i) he
  · intro a x hx
    exact (graph_global_coefficients_eq_exterior (t₀ := t₀) (η := η) hr₀ hr₀r
      p ψ Φ H P (z := (a, x)) hx).2.1
  · intro a x hx
    exact (graph_global_coefficients_eq_exterior (t₀ := t₀) (η := η) hr₀ hr₀r
      p ψ Φ H P (z := (a, x)) hx).2.2

private theorem realized_potential_low_jets
    {p : ℕ} {rate : Angles} {eG : G ≃L[ℝ] Slow} {eW : Y ≃L[ℝ] Wave}
    {base : Slow → ℝ} {L₁ L₂ δ r R ε M t₀ hTrial bTrial μ η w r₀ h : ℝ}
    {P v : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ 0 r R ε w M P v corr wave
      t₀ hTrial bTrial μ) (hδ : 0 < δ) (hη : 0 < η) (hr₀ : 0 < r₀) (hr₀r : r₀ < r)
    (hw : 0 < w) (hε : 0 < ε) (hh : h ∈ Ioo (0 : ℝ) hTrial) :
    GraphAdjointGlobalJets t₀ (fun _ ↦ 1) 100
      (graphJoinRealizedTrialPotential (t₀ := t₀) (η := η) hr₀ hr₀r p rate eG eW
        R base corr P wave h δ) := by
  rcases hData with ⟨hPs, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hG103, hG103bd, hW200, hW200bd, _, hPbd, hangle, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, hrealize⟩
  let L := graphTrialBallGraphChart eG
  let Q := graphTrialBallWaveChart eW
  let H := sourceScheduleScale h δ
  let ψ := graphJoinRealizedPotentialPhase rate eG R base corr h δ
  have hH := (hrealize h hh).2.1
  have hfixed : GraphFixedJets t₀ r (fun _ ↦ 1) 100 3 ψ :=
    (graph_trial_evaluated_graph_jets (R := r) rate hh.1 hH L hG103 hG103bd).2.1.1
  obtain ⟨C, hC⟩ := hPbd 0
  have hP (a : ℝ) : |P a| ≤ max 0 C := by
    have hb := hC (Q ((0, a), (0, 0)))
    rw [norm_iteratedFDeriv_zero, hangle, Real.norm_eq_abs] at hb
    exact hb.trans (le_max_right _ _)
  obtain ⟨hΦ, he, _, _⟩ := graph_trial_evaluated_profile_jets (R := r) rate hh.1 hH Q hangle
    (le_max_left 0 C) hP hW200 hW200bd
  obtain ⟨_, _, graph, hrad, hgap, hmin, _, _, _, _, hψ, _⟩ := hrealize h hh
  change graph.ψ = ψ at hψ
  have hgeom (z : ST) (hz : z ∈ Ioi t₀ ×ˢ ball (0 : Space) r) :
      w / 2 ≤ phaseGraphSlope 1 ψ z ∧ (ε / 2) ^ 2 ≤ physicalGraphRadicand ψ z := by
    rw [← hψ]
    rw [← hrad] at hz
    exact ⟨hmin ▸ (graph.slope_bounds z hz).1,
      hgap ▸ sq_le_physicalGraphRadicand_of_timelike_gap graph.gap_pos.le (graph.spacelike_gap z hz)⟩
  let Φ := graphJoinRealizedPotentialProfile rate eW R P wave h δ
  let P₀ := P ∘ acousticFastPhase h δ
  have hW := graph_trial_potential_spatial_jets p (fun _ _ ↦ le_rfl) (by decide) hfixed
    (half_pos hw) (pow_pos (half_pos hε) 2) (fun z hz ↦ (hgeom z hz).1)
    (fun z hz ↦ (hgeom z hz).2) (le_max_left 0 C) (fun a _ ↦ hP (acousticFastPhase h δ a)) hΦ he
  obtain ⟨hχ, hχc, hχr, _, _⟩ := graph_source_cutoff_spec hr₀ hr₀r
  have hglobal := graph_adjoint_extend_spatial_jets 0 (fun _ _ ↦ le_rfl) hχ hχc hχr hW
  have hfast (a : ℝ) : acousticFastPhase h δ a = 1 / (δ * H a) :=
    acoustic_fast_phase_eq_inv_scale hδ.ne' a
  have heq : graphJoinRealizedTrialPotential (t₀ := t₀) (η := η) hr₀ hr₀r p rate eG eW
      R base corr P wave h δ = graphCoefficientTimeExtend t₀ η
        (graphAdjointExtend t₀ (graphSourceCutoff hr₀ hr₀r) 0 (graphTrialPotential p ψ Φ H P₀)) := by
    unfold graphJoinRealizedTrialPotential graphGlobalPotential graphAdjointExtendedPotential
    rfl
  rw [heq]
  obtain ⟨J, hJ, hb⟩ := hglobal.bounds
  refine ⟨fun a _ ↦ hglobal.smooth _ (lt_graph_coefficient_time hη a),
    J, hJ, fun n hn a _ x ↦ hb n hn _ (lt_graph_coefficient_time hη a) x⟩

/-- Compare (9.3), for Lemma 9.4: the actual realized potential has a bounded fifth coefficient
moment at fixed `h`, on any forward slice. The two-jet reserve alone does not give this estimate;
here the low graph and wave jets supply order seven. -/
theorem exists_graph_join_realized_potential_fifth_moment
    {p : ℕ} {rate : Angles} {eG : G ≃L[ℝ] Slow} {eW : Y ≃L[ℝ] Wave}
    {base : Slow → ℝ} {L₁ L₂ δ r R ε M t₀ hTrial bTrial μ η w r₀ h : ℝ}
    {P v : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ 0 r R ε w M P v corr wave
      t₀ hTrial bTrial μ) (hδ : 0 < δ) (hη : 0 < η) (hr₀ : 0 < r₀) (hr₀r : r₀ < r)
    (hw : 0 < w) (hε : 0 < ε) (hh : h ∈ Ioo (0 : ℝ) hTrial) (c : ℂ) :
    let W := graphJoinRealizedTrialPotential (t₀ := t₀) (η := η) hr₀ hr₀r p rate eG eW
      R base corr P wave h δ
    ∃ L ≥ (0 : ℝ), ∀ a > t₀, ∀ m : 𝓢(Space, ℂ),
      (∀ x, m x = (W (a, x) : ℂ)) →
      (∫ z, ‖if z = 0 then c else (𝓕 m : 𝓢(Space, ℂ)) z‖ * (1 + ‖z‖) ^ 5
        ∂(volume + Measure.dirac (0 : Space))) ≤ L := by
  intro W
  have hlow := realized_potential_low_jets hData hδ hη hr₀ hr₀r hw hε hh
  obtain ⟨J, hJ, hb⟩ := hlow.bounds
  have hS := (graph_source_cutoff_spec hr₀ hr₀r).2.1.isCompact
  obtain ⟨L, _, hL, _, hmom⟩ := exists_uniform_gap_coefficient_shift_moments hS
    (le_trans (hJ 0) (le_max_left (J 0) (J 7))) (fun _ ↦ 0) c
  refine ⟨L, hL, fun a ha m hm ↦ ?_⟩
  have hS' : tsupport (m : Space → ℂ) ⊆ tsupport (graphSourceCutoff hr₀ hr₀r) := by
    rw [show (m : Space → ℂ) = Complex.ofReal ∘ (fun x ↦ W (a, x)) from funext hm]
    exact (tsupport_comp_subset Complex.ofReal_zero _).trans
      (tsupport_graphGlobalPotential_slice_subset hr₀ hr₀r p _ _ _ _ a)
  have he (n : ℕ) (hn : (n : WithTop ℕ) ≤ 100) (x : Space) :
      ‖iteratedFDeriv ℝ n (m : Space → ℂ) x‖ ≤ J n := by
    rw [norm_iteratedFDeriv_ofReal_slice_eq (hlow.smooth a ha) hm n x]
    simpa only [one_pow, mul_one] using hb n hn a ha x
  exact (hmom (H := 1) ⟨zero_lt_one, le_rfl⟩ m hS'
    (fun x ↦ (by simpa only [norm_iteratedFDeriv_zero] using he 0 (by decide) x : ‖m x‖ ≤ J 0).trans
      (le_max_left _ _)) (fun x ↦ (he 7 (by decide) x).trans (le_max_right _ _))).1

private theorem norm_le_one_of_level_gap_physical_direction {z : ST}
    (hz : z ∈ levelGapPhysicalDirections) : ‖z‖ ≤ 1 := by
  rcases hz with rfl | rfl | ⟨i, rfl⟩
  · simp
  · simp [Prod.norm_def]
  · have he : levelGapSpatialDirection i = PiLp.single 2 i (1 : ℝ) := rfl
    simp [Prod.norm_def, he, PiLp.norm_single]

/-- Compare (9.2), for Lemma 9.4: the actual graph has common low drift jets, global ellipticity and
common low and stretched high metric jets for any plateau inside the realization ball. In particular
the plateau need not equal the test radius. -/
theorem exists_graph_join_plateau_gap_metric_jets
    {p : ℕ} {rate : Angles} {eG : G ≃L[ℝ] Slow} {eW : Y ≃L[ℝ] Wave}
    {base : Slow → ℝ} {L₁ L₂ δ r R ε M t₀ hTrial bTrial μ η w r₀ h : ℝ}
    {P v : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ 0 r R ε w M P v corr wave
      t₀ hTrial bTrial μ) (hδ : 0 ≤ δ) (hη : 0 < η) (hr₀ : 0 < r₀) (hr₀r : r₀ < r)
    (hw : 0 < w) (hε : 0 < ε) (hh : h ∈ Ioo (0 : ℝ) hTrial) (loss : ℕ) :
    let ψ := graphJoinRealizedPotentialPhase rate eG R base corr h δ
    let B := fun i z ↦ graphGlobalDrift t₀ η hr₀ hr₀r ψ z i
    let g := graphGlobalMatrix t₀ η hr₀ hr₀r ψ
    ∃ (c Mgeo J₀ M₂ : ℝ) (J : ℕ → ℝ), 0 < c ∧ 1 ≤ Mgeo ∧ 1 ≤ J₀ ∧ 1 ≤ M₂ ∧
      (∀ n, 1 ≤ J n) ∧
      (∀ i, LevelGapDirectionalBounds levelGapPhysicalDirections 2 (B i) (fun _ ↦ M₂)) ∧
      (∀ i j, LevelGapDirectionalBounds levelGapPhysicalDirections 2 (g i j) (fun _ ↦ M₂)) ∧
      (∀ (a : ℝ) (x ξ : Space),
        c * ‖ξ‖ ^ 2 ≤ (∑ i, ∑ j, g i j (a, x) * ξ i * ξ j) ∧
        (∑ i, ∑ j, g i j (a, x) * ξ i * ξ j) ≤ Mgeo ^ 2 * ‖ξ‖ ^ 2) ∧
      (∀ i, ContDiff ℝ ∞ (B i)) ∧ (∀ i j, ContDiff ℝ ∞ (g i j)) ∧
      (∀ i, GraphAdjointGlobalJets t₀ (fun _ ↦ 1) 3 (B i)) ∧
      (∀ i, GraphAdjointGlobalJets t₀ (fun _ ↦ 1) 3 (graphAdjointTimeJet 1 (B i))) ∧
      (∀ i j, GraphAdjointGlobalJets t₀ (fun _ ↦ 1) 3 (g i j)) ∧
      (∀ x, ContDiff ℝ ∞ (fun a ↦ levelScheduleMetric g a x)) ∧
      ∀ a ≥ 0,
        let jet := fun x (j : Fin 3) ↦ iteratedDeriv (j : ℕ) (fun t ↦ levelScheduleMetric g t x) a
        ContDiff ℝ ∞ jet ∧ (∀ k ≤ 13, ∀ x, ‖iteratedFDeriv ℝ k jet x‖ ≤ J₀ ^ k * J₀) ∧
        ∀ n k, k ≤ max (2 * (2 * n + 25 + 5) + 3) (2 * (n + loss + 8) + 2) → ∀ x,
          ‖iteratedFDeriv ℝ k jet x‖ ≤ J n ^ k * J n / Real.sqrt (sourceScheduleScale h δ a) ^ k := by
  intro ψ B g
  rcases hData with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hG103, hG103bd, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrealize⟩
  let L := graphTrialBallGraphChart eG
  have hscale h hh := (hrealize h hh).2.1
  obtain ⟨c, hc, C, hC, hglobal⟩ := exists_graph_trial_uniform_metric_bounds rate L hη hr₀ hr₀r
    (half_pos hw) (half_pos hε) hscale hG103 hG103bd
  obtain ⟨D, hD, hall⟩ := exists_graph_trial_all_metric_jets rate L hδ hη hr₀ hr₀r
    (half_pos hw) (half_pos hε) hscale (fun i hi ↦ (hG103 i hi).of_le (by decide))
    (fun i hi n hn ↦ hG103bd i hi n (hn.trans (by decide)))
  obtain ⟨_, _, graph, hrad, hgap, hmin, _, _, _, _, hψ, _⟩ := hrealize h hh
  obtain ⟨hBglob, hg, _, hquad, _, hJoint, _, hEntry⟩ :=
    hglobal h hh graph hrad hmin.ge hgap.ge hψ
  obtain ⟨htime, hjet⟩ := hall h hh graph hrad hmin.ge hgap.ge hψ
  change graph.ψ = ψ at hψ
  rw [hψ] at hBglob hg hquad hJoint hEntry htime hjet
  let L₀ : (Fin 3 → Fin 3 → ℝ) →ₗ[ℝ] LevelMetric :=
    (Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)).toLinearMap.comp
      (Matrix.ofLinearEquiv ℝ).toLinearMap
  let Lm : (Fin 3 → Fin 3 → ℝ) →L[ℝ] LevelMetric := ⟨L₀, L₀.continuous_of_finiteDimensional⟩
  let J₀ := 1 + ‖Lm‖ * C
  have hJ₀ : 1 ≤ J₀ := le_add_of_nonneg_right
    (mul_nonneg (norm_nonneg Lm) (zero_le_one.trans hC))
  let N (n : ℕ) := max (2 * (2 * n + 25 + 5) + 3) (2 * (n + loss + 8) + 2)
  let Pr (i : Fin 3) : Space →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i
  have hPr (i : Fin 3) : ‖Pr i‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    rw [one_mul]
    exact PiLp.norm_apply_le z i
  have hB (i : Fin 3) : ContDiff ℝ ∞ (B i) := (Pr i).contDiff.comp hBglob
  have hBg (i : Fin 3) (m : ℕ) (hm : m ≤ 1) :
      GraphAdjointGlobalJets t₀ (fun _ ↦ 1) 3 (graphAdjointTimeJet m (B i)) := by
    obtain ⟨hs, hb⟩ := norm_iteratedFDeriv_graphAdjointTimeJet_le (hB i) m
    refine ⟨fun a _ ↦ hs.comp (contDiff_const.prodMk contDiff_id), fun n ↦ C,
      fun _ ↦ zero_le_one.trans hC, fun n hn a _ x ↦ ?_⟩
    have hn' : n ≤ 3 := WithTop.coe_le_coe.mp hn
    rw [one_pow, mul_one]
    refine (norm_iteratedFDeriv_graph_spatial_slice_le hs a x n).trans ((hb n (a, x)).trans ?_)
    let Bv := graphGlobalDrift t₀ η hr₀ hr₀r ψ
    change ‖iteratedFDeriv ℝ (n + m) (Pr i ∘ Bv) (a, x)‖ ≤ C
    have hbv : ContDiff ℝ ∞ Bv := hBglob
    have hle := (Pr i).norm_iteratedFDeriv_comp_left (n := n + m) (x := (a, x))
      hbv.contDiffAt (by simp)
    exact hle.trans ((mul_le_of_le_one_left (norm_nonneg _) (hPr i)).trans
      ((hJoint (n + m) (by omega) (a, x)).1))
  refine ⟨c, 3 * C, J₀, C, fun n ↦ D (N n), hc, by linarith only [hC], hJ₀, hC,
    fun n ↦ hD (N n), ?_, ?_, ?_, hB, hg, fun i ↦ hBg i 0 (by decide), fun i ↦ hBg i 1 le_rfl,
    ?_, htime, ?_⟩
  · intro i
    apply levelGapDirectionalBounds_two_of_frechet (fun _ ↦ norm_le_one_of_level_gap_physical_direction)
      (hB i)
    intro k hk z
    let Bv := graphGlobalDrift t₀ η hr₀ hr₀r ψ
    change ‖iteratedFDeriv ℝ k (Pr i ∘ Bv) z‖ ≤ C
    have hbv : ContDiff ℝ ∞ Bv := hBglob
    have hle := (Pr i).norm_iteratedFDeriv_comp_left (n := k) (x := z) hbv.contDiffAt (by simp)
    exact hle.trans ((mul_le_of_le_one_left (norm_nonneg _) (hPr i)).trans ((hJoint k (by omega) z).1))
  · intro i j
    exact levelGapDirectionalBounds_two_of_frechet (fun _ ↦ norm_le_one_of_level_gap_physical_direction)
      (hg i j) fun k hk z ↦ (hJoint k (by omega) z).2 i j
  · intro a x ξ
    simpa only [← mul_assoc] using And.intro (hquad (a, x) ξ).1
      ((hquad (a, x) ξ).2.trans (mul_le_mul_of_nonneg_right
        (show 9 * C ≤ (3 * C) ^ 2 by nlinarith only [mul_le_mul_of_nonneg_left hC (zero_le_one.trans hC)])
        (sq_nonneg _)))
  · intro i j
    refine ⟨fun a _ ↦ (hg i j).comp (contDiff_const.prodMk contDiff_id), fun _ ↦ C,
      fun _ ↦ zero_le_one.trans hC, fun n hn a _ x ↦ ?_⟩
    have hn' : n ≤ 3 := WithTop.coe_le_coe.mp hn
    rw [one_pow, mul_one]
    exact (norm_iteratedFDeriv_graph_spatial_slice_le (hg i j) a x n).trans
      ((hJoint n (by omega) (a, x)).2 i j)
  · intro a ha jet
    refine ⟨(hjet 0 a ha).1, ?_, fun n k hk x ↦ (hjet (N n) a ha).2 k
      (show k ≤ 2 * (N n + 13) by change k ≤ N n at hk; omega) x⟩
    intro k hk x
    have hb := norm_metric_time_jet_le_of_entries hg a k x (zero_le_one.trans hC)
      (fun j i l ↦ hEntry k j (by have hj := j.isLt; omega) i l a x)
    exact hb.trans ((le_add_of_nonneg_left (a := ‖Lm‖ * C) zero_le_one).trans
      (le_mul_of_one_le_left (zero_le_one.trans hJ₀) (one_le_pow₀ hJ₀)))

/-- Proof of Lemma 9.4: the cutoff time jets at the enlarged plateau have the unscaled low-order and
the stretched high-order principal bounds, uniformly in the time slice on the nonnegative half-line
at fixed `h`. -/
theorem principalJetBound_graph_join_plateau_gap_cutoff
    {p : ℕ} {rate : Angles} {eG : G ≃L[ℝ] Slow} {eW : Y ≃L[ℝ] Wave}
    {base : Slow → ℝ} {L₁ L₂ δ r R ε M t₀ hTrial bTrial μ η w r₀ h : ℝ}
    {P v : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ 0 r R ε w M P v corr wave
      t₀ hTrial bTrial μ) (hδ : 0 ≤ δ) (hη : 0 < η) (hr₀ : 0 < r₀) (hr₀r : r₀ < r)
    (hw : 0 < w) (hε : 0 < ε) (hh : h ∈ Ioo (0 : ℝ) hTrial)
    {lo hi : ℝ} (hlo : 0 ≤ lo) (hhi : lo < hi) (n : ℕ) (j : Fin 3) :
    let ψ := graphJoinRealizedPotentialPhase rate eG R base corr h δ
    let g := graphGlobalMatrix t₀ η hr₀ hr₀r ψ
    let H := sourceScheduleScale h δ
    let ι := Ici (0 : ℝ)
    PrincipalJetBound (fun _ : ι ↦ univ) 12 (fun a z ↦
      (levelPhysicalTimeJet j (physicalLevelMetricComplement H g lo hi)
        ((a, z.1), (H a)⁻¹ • z.2) : ℂ)) ∧
    PrincipalJetBound (fun _ : ι ↦ univ) n (fun a z ↦
      (levelPhysicalTimeJet j (physicalLevelMetricComplement H g lo hi)
        ((a, Real.sqrt (H a) • z.1), (H a)⁻¹ • z.2) : ℂ)) := by
  intro ψ g H ι
  obtain ⟨c, _, J₀, _, J, hc, _, hJ₀, _, hJ, _, _, hell, _, hg, _, _, _, htime, hjet⟩ :=
    exists_graph_join_plateau_gap_metric_jets hData hδ hη hr₀ hr₀r hw hε hh 0
  have hx (a : ι) (x ξ : Space) : c * ‖ξ‖ ^ 2 ≤
      levelMetricSq (levelScheduleMetric g a x) ξ := by
    rw [levelScheduleMetric_sq]
    simpa only [mul_assoc] using (hell a x ξ).1
  have ht (_ : ι) (x : Space) : ContDiff ℝ 2 (fun a ↦ levelScheduleMetric g a x) :=
    (htime x).of_le (by simp)
  constructor
  · simpa only [one_pow, div_one, one_smul] using
      principalJetBound_common_cutoff_time_jet (ι := ι) (a := Subtype.val) (r := fun _ ↦ 1)
        hlo hhi hc hJ₀ (fun _ ↦ hh.1) (fun _ ↦ one_pos) (fun _ ↦ hg) ht hx
        12 (fun a ↦ (hjet a a.property).1) (fun a k hk x ↦ by
          rw [one_pow, div_one]
          exact (hjet a a.property).2.1 k (hk.trans (by decide)) x) j
  · refine principalJetBound_common_cutoff_time_jet (ι := ι) (a := Subtype.val)
      hlo hhi hc (hJ n) (fun _ ↦ hh.1) (fun _ ↦ Real.sqrt_pos.mpr (mul_pos hh.1 (Real.exp_pos _)))
      (fun _ ↦ hg) ht hx n (fun a ↦ (hjet a a.property).1) ?_ j
    intro a k hk x
    exact (hjet a a.property).2.2 n k (hk.trans (le_trans (by omega : n ≤ 2 * (2 * n + 25 + 5) + 3)
      (le_max_left _ _))) x

/-- Compare (9.2), for Lemma 9.4: all spatial drift jets on the actual plateau have the half-scale
envelope, including on the time-extended part of the cylinder. -/
theorem graph_join_plateau_gap_drift_high_jets
    {p : ℕ} {rate : Angles} {eG : G ≃L[ℝ] Slow} {eW : Y ≃L[ℝ] Wave}
    {base : Slow → ℝ} {L₁ L₂ δ r R ε M t₀ hTrial bTrial μ η w r₀ h : ℝ}
    {P v : ℝ → ℝ} {corr : ℕ → Slow → ℝ} {wave : ℕ → Wave → ℝ}
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ 0 r R ε w M P v corr wave
      t₀ hTrial bTrial μ) (hδ : 0 ≤ δ) (hη : 0 < η) (hr₀ : 0 < r₀) (hr₀r : r₀ < r)
    (hw : 0 < w) (hε : 0 < ε) (hh : h ∈ Ioo (0 : ℝ) hTrial) :
    let ψ := graphJoinRealizedPotentialPhase rate eG R base corr h δ
    let B := fun i z ↦ graphGlobalDrift t₀ η hr₀ hr₀r ψ z i
    ∀ i, GraphAdjointGlobalJets t₀ (fun a ↦ sourceScheduleScale h δ a ^ (-(1 / 2) : ℝ)) ⊤ (B i) := by
  intro ψ B
  rcases hData with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hG103, hG103bd, _, _, _, _, _, _, _, ht₀, _, _, _, _, _, _, _, _, _, _, _, hrealize⟩
  let L := graphTrialBallGraphChart eG
  let H := sourceScheduleScale h δ
  have hH := (hrealize h hh).2.1
  obtain ⟨hψs, hb⟩ := exists_graph_trial_uniform_joint_growth rate δ L 3
    (fun i hi ↦ (hG103 i hi).of_le (by decide))
    (fun i hi n hn ↦ hG103bd i hi n (hn.trans (by decide)))
  obtain ⟨_, _, graph, hrad, hgap, hmin, _, _, _, _, hψ, _⟩ := hrealize h hh
  change graph.ψ = ψ at hψ
  have hgeom (z : ST) (hz : z ∈ Ioi t₀ ×ˢ ball (0 : Space) r) :
      w / 2 ≤ phaseGraphSlope 1 ψ z ∧ (ε / 2) ^ 2 ≤ physicalGraphRadicand ψ z := by
    rw [← hψ]
    rw [← hrad] at hz
    exact ⟨hmin ▸ (graph.slope_bounds z hz).1,
      hgap ▸ sq_le_physicalGraphRadicand_of_timelike_gap graph.gap_pos.le (graph.spacelike_gap z hz)⟩
  obtain ⟨hs, hbd⟩ := exists_graph_global_metric_joint_growth (ι := Unit) (h := fun _ ↦ h)
    (ψ := fun _ ↦ ψ) hη hr₀ hr₀r (half_pos hw) (pow_pos (half_pos hε) 2) hδ
    (fun _ ↦ hh.1) (fun _ ↦ hH) (fun _ ↦ hψs h hh.1)
    (fun n ↦ by
      obtain ⟨C, hC, hCb⟩ := hb n
      exact ⟨C, hC, fun _ a x ha ↦ hCb h hh.1 a x (hH a ha)⟩)
    (fun _ z hz ↦ (hgeom z hz).1) (fun _ z hz ↦ (hgeom z hz).2)
  let F (z : ST) := (graphGlobalDrift t₀ η hr₀ hr₀r ψ z,
    levelScheduleMetric (graphGlobalMatrix t₀ η hr₀ hr₀r ψ) z.1 z.2)
  have hFs : ContDiff ℝ ∞ F := hs ()
  have hBs : ContDiff ℝ ∞ (graphGlobalDrift t₀ η hr₀ hr₀r ψ) := hFs.fst
  choose J hJ hJb using hbd
  refine fun i ↦ ⟨fun a _ ↦ ?_, J, hJ, fun n _ a ha x ↦ ?_⟩
  · let Pr : Space →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i
    exact Pr.contDiff.comp (hBs.comp (contDiff_const.prodMk contDiff_id))
  · have hHpos : 0 < H a := mul_pos hh.1 (Real.exp_pos _)
    have hρ : 1 ≤ H a ^ (-(1 / 2) : ℝ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hHpos (hH a ha) (by norm_num)
    have hproj : ‖iteratedFDeriv ℝ n (graphGlobalDrift t₀ η hr₀ hr₀r ψ) (a, x)‖ ≤
        ‖iteratedFDeriv ℝ n F (a, x)‖ := by
      let Pr := ContinuousLinearMap.fst ℝ Space LevelMetric
      change ‖iteratedFDeriv ℝ n (Pr ∘ F) (a, x)‖ ≤ _
      have hPr : ‖Pr‖ ≤ 1 := by
        apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
        intro z
        rw [one_mul]
        exact le_max_left _ _
      exact (Pr.norm_iteratedFDeriv_comp_left hFs.contDiffAt (by simp)).trans
        (mul_le_of_le_one_left (norm_nonneg _) hPr)
    have hpow : (H a ^ (-1 / 2 : ℝ)) ^ (n - 2) ≤ (H a ^ (-(1 / 2) : ℝ)) ^ n := by
      rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring]
      exact pow_le_pow_right₀ hρ (Nat.sub_le _ _)
    exact (norm_iteratedFDeriv_graph_drift_component_le hBs a x i n).trans
      ((norm_iteratedFDeriv_graph_spatial_slice_le hBs a x n).trans
      (hproj.trans ((hJb n () a x (ht₀.trans ha.le)).trans
        (mul_le_mul_of_nonneg_left hpow (hJ n)))))

end Realized

end NLW
