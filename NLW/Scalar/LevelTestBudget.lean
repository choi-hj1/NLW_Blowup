module

public import NLW.Scalar.LevelAdjointNormComparison
public import NLW.Scalar.LevelRampSpacetime
public import NLW.Scalar.WeightedLevelInverse

import NLW.Scalar.LevelGapTruncation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Coercivity and squared budgets for the physical level tests -/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3

/-- The fixed coercivity coefficient after undoing the derivative of the
conjugating weight. At level zero the basic estimate has no low-output term. -/
@[expose] def levelTestCoercivityConstant (basic : ℝ) (large : ℕ → ℝ)
    (γ δ : ℝ) (j : ℕ) : ℝ :=
  (1 + (|γ| + j * (δ / 32))) * (if j = 0 then basic else 6 * large (j - 1))

/-- The basic and large-shift estimates control the actual weighted Fourier pairs.
The positive-level width thresholds are independent of the scale and all centers.
The spatial kernel stays in the coercivity region by strict inclusion of the
enlarged test ball. -/
theorem AdjointProfiles.exists_level_test_pair_coercivity
    {P : ℝ} (F : AdjointProfiles 3 P)
    {δ Ωε J b γ Cbasic : ℝ} {Ω : Fin 2 → ℝ} {U : Set (Fin 3 → ℝ)}
    {η Clarge : ℕ → ℝ}
    (hδ : 0 < δ) (hF : F.EnergyBounds δ Ω Ωε J)
    (hbasic : 0 ≤ Cbasic) (hη : ∀ i, 0 < η i) (hlarge : ∀ i, 0 < Clarge i)
    (frozen : ∀ i, ∀ h > 0, ∀ θ c,
      c ∈ Icc (b + γ) (b + γ + (i + 1 : ℕ) * (δ / 32)) → ∀ u : CT → ℂ,
      IsAdjointTest U u → (∀ x ∈ tsupport u, carrierScale h δ x.1 < η i) →
      adjointLargeNorm (carrierScale h δ) u ≤
        Clarge i * (scalarL2Norm (F.operator δ Ω Ωε h θ c u) +
          adjointLowNorm (carrierScale h δ) u)) :
    ∃ τ : ℕ → ℝ, (∀ i, 0 < τ i) ∧
      ∀ {h r R outer c a₀ : ℝ} {x₀ : Space} {T : Set ℝ} {K width A t : ℕ → ℝ}
        (θ : Fin 2 → AddCircle P),
      0 < h → 0 < r → R + r < outer → 0 ≤ a₀ → IsCompact T → T ⊆ Ioi a₀ →
      (∀ x : CT, (levelPhysicalCoordinates x).2 ∈ Metric.ball x₀ outer → x.2 ∈ U) →
      (∀ u : CT → ℂ, IsAdjointTest U u →
        adjointBracketNorm u + adjointTruncatedTimeNorm (carrierScale h δ) u ≤
          Cbasic * scalarL2Norm (F.operator δ Ω Ωε h θ (b + γ) u)) →
      (∀ i, 0 < K i) → (∀ i, 0 < width i) → (∀ i, 4 < A i) → (∀ i, 0 < t i) →
      (∀ i, A i + t i + 10 < A (i + 1) / 2) →
      (∀ i, Real.log (1 / η i) < levelDelayLog h δ (A i / 2)) →
      (∀ i x, (δ / 32) * |deriv (deriv (levelActivation (t i))) x| < τ i) →
      0 < c →
      (∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤
        ∑ k, ∑ l, F.b δ Ω Ωε h θ k l (levelPhysicalCoordinates.symm z) * ξ k * ξ l) →
      (ContDiff ℝ ∞ (fun z : ST ↦
        (carrierScale h δ (levelPhysicalCoordinates.symm z).1)⁻¹ ^ 2 *
          F.V₀ δ h (levelPhysicalCoordinates.symm z).1 +
          F.W₀ δ Ω Ωε h θ (levelPhysicalCoordinates.symm z))) →
      ∀ (w : weightedLevelCompactTests (T ×ˢ Metric.closedBall x₀ R)) (j : ℕ),
      let H := sourceScheduleScale h δ
      let B := fun k ↦ F.B δ Ω Ωε h θ k ∘ levelPhysicalCoordinates.symm
      let g := fun k l ↦ F.b δ Ω Ωε h θ k l ∘ levelPhysicalCoordinates.symm
      let V := fun z : ST ↦ (carrierScale h δ (levelPhysicalCoordinates.symm z).1)⁻¹ ^ 2 *
        F.V₀ δ h (levelPhysicalCoordinates.symm z).1 +
        F.W₀ δ Ω Ωε h θ (levelPhysicalCoordinates.symm z)
      let f := smoothLevel γ (δ / 32) A t j
      let cutoff := physicalLevelCutoffDifference r H g (levelTransitionLo K width)
        (levelTransitionHi K width) A j
      let u := levelCoordinateTest (physicalLevelWeightedTest f (cutoff w))
      let q := physicalLevelTestPairs H A
        (levelPhysicalCutoffKernels r H g (levelTransitionLo K width)
          (levelTransitionHi K width)) w
      let Q := fun z : ST ↦ Real.exp (-f z.1) • (q j z.1 z.2 - q (j + 1) z.1 z.2)
      let adj := physicalLevelOperator B g V b
      let force := weightedLevelTestFourier (physicalLevelWeightedTest f (cutoff (adj w)))
      let comm := weightedLevelTestFourier
        (physicalLevelWeightedTest f (adj (cutoff w) - cutoff (adj w)))
      let μ := sourceTailMeasure a₀
      lpNorm (fun z ↦ (Q z).fst) 2 μ + lpNorm (fun z ↦ (Q z).snd) 2 μ ≤
        levelTestCoercivityConstant Cbasic Clarge γ δ j *
          (lpNorm force 2 μ + lpNorm comm 2 μ +
            if j = 0 then 0 else adjointLowNorm H u) := by
  choose τ hτ hestimate using fun i ↦ F.level_succ_large_coercivity_of_constant
    U i hδ hF (hη i) (hlarge i) (frozen i)
  refine ⟨τ, hτ, ?_⟩
  intro h r R outer c a₀ x₀ T K width A t θ hh hr hmargin ha₀ hT hTime hball
    basic hK hwid hA ht hgap hlog hcurv hc hEll hV w j H B g V f cutoff u q Q adj force comm μ
  have hV' : ContDiff ℝ ∞ V := hV
  have hball' (x : CT) (hx : (levelPhysicalCoordinates x).2 ∈ Metric.closedBall x₀ (R + r)) :
      x.2 ∈ U := hball x (Metric.closedBall_subset_ball hmargin hx)
  have hTime' : T ⊆ Ioi 0 := fun a ha ↦ ha₀.trans_lt (hTime ha)
  have hH : ContDiff ℝ ∞ H :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hHp (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hB (i : Fin 3) : ContDiff ℝ ∞ (B i) :=
    (hF.smooth_drift h hh θ i).comp levelPhysicalCoordinates.symm.contDiff
  have hg (i k : Fin 3) : ContDiff ℝ ∞ (g i k) :=
    (hF.smooth_metric h hh θ i k).comp levelPhysicalCoordinates.symm.contDiff
  obtain ⟨hpair, hpairLarge⟩ := physicalLevelTransition_testPairs_norm_le
    (γ := γ) (δ := δ) (A := A) (t := t) hr hT hTime hH hHp hg hc hEll hK hwid hδ.le w j
  have hforce : scalarL2Norm (F.variableOperator δ Ω Ωε h θ (fun a ↦ b + deriv f a) u) ≤
      lpNorm force 2 μ + lpNorm comm 2 μ := by
    have hnorm := (physicalLevelTransition_adjoint_forcing_norm
      (γ := γ) (δ := δ) (b := b) hr hT hTime ha₀ hH hHp hB hg hV' hc hEll hK hwid
      hA ht hgap w j).2
    have hBe : (fun i ↦ B i ∘ levelPhysicalCoordinates) = F.B δ Ω Ωε h θ := by
      funext i x
      simp only [B, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
    have hge : (fun i k ↦ g i k ∘ levelPhysicalCoordinates) = F.b δ Ω Ωε h θ := by
      funext i k x
      simp only [g, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
    have hVe : V ∘ levelPhysicalCoordinates = fun x : CT ↦
        (carrierScale h δ x.1)⁻¹ ^ 2 * F.V₀ δ h x.1 + F.W₀ δ Ω Ωε h θ x := by
      funext x
      simp only [V, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
    change scalarL2Norm (scalarTimeShiftedOperator (fun i ↦ B i ∘ levelPhysicalCoordinates)
      (fun i k ↦ g i k ∘ levelPhysicalCoordinates) (V ∘ levelPhysicalCoordinates)
      (fun a ↦ b + deriv f a) u) ≤ _ at hnorm
    rw [hBe, hge, hVe] at hnorm
    exact hnorm
  have hfactor : 0 ≤ 1 + (|γ| + j * (δ / 32)) := by positivity
  cases j with
  | zero =>
    have hest := F.level_zero_basic_coercivity (A := A) (t := t) (δ := δ)
      hF hh basic hr hT hTime' hball' hK hwid hc hEll w.property.1 w.property.2.1 w.property.2.2
    refine hpair.trans (mul_le_mul_of_nonneg_left
      (hest.trans (mul_le_mul_of_nonneg_left hforce hbasic)) hfactor |>.trans_eq ?_)
    simp only [levelTestCoercivityConstant, ite_true, add_zero, mul_assoc]
  | succ i =>
    have hest := hestimate i θ hh hr hT hTime' hball' hK hwid hA ht hgap (hlog i)
      (hcurv i) hc hEll w.property.1 w.property.2.1 w.property.2.2
    refine hpairLarge.trans (mul_le_mul_of_nonneg_left
      (hest.trans (mul_le_mul_of_nonneg_left (add_le_add hforce le_rfl)
        (mul_nonneg (by norm_num) (hlarge i).le))) hfactor |>.trans_eq ?_)
    simp only [levelTestCoercivityConstant, Nat.succ_ne_zero, ite_false,
      Nat.succ_sub_one, mul_assoc]
    rfl

/-- A source coefficient for the squared level estimate can be fixed from the
coercivity and source coefficients alone. The factor six counts the source,
two gap terms, two ramp terms and the possible low-output term. -/
@[expose] def levelTestReconstructionConstant (coercivity source : ℝ) : ℝ :=
  max 1 (3 * coercivity * source)

/-- Squaring the norm sum preserves a reconstruction coefficient that is
independent of the error constants, including when the low-output term is zero. -/
theorem level_test_sq_le_of_component_norms
    {B k L Y f g₁ g₂ r₁ r₂ low : ℝ}
    (hB : 0 ≤ B) (hk : 0 ≤ k) (hL : 0 ≤ L)
    (hpair : B ≤ k * (f + g₁ + g₂ + r₁ + r₂ + low)) (hforce : f ≤ L * Y) :
    B ^ 2 ≤ levelTestReconstructionConstant k L ^ 2 * Y ^ 2 +
      6 * k ^ 2 * (g₁ ^ 2 + g₂ ^ 2 + r₁ ^ 2 + r₂ ^ 2 + low ^ 2) := by
  have hpre := hpair.trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hforce le_rfl)
      le_rfl) le_rfl) le_rfl) le_rfl) hk)
  have hcs : (L * Y + g₁ + g₂ + r₁ + r₂ + low) ^ 2 ≤
      6 * ((L * Y) ^ 2 + g₁ ^ 2 + g₂ ^ 2 + r₁ ^ 2 + r₂ ^ 2 + low ^ 2) := by
    nlinarith only [sq_nonneg (L * Y - g₁), sq_nonneg (L * Y - g₂),
      sq_nonneg (L * Y - r₁), sq_nonneg (L * Y - r₂), sq_nonneg (L * Y - low),
      sq_nonneg (g₁ - g₂), sq_nonneg (g₁ - r₁), sq_nonneg (g₁ - r₂), sq_nonneg (g₁ - low),
      sq_nonneg (g₂ - r₁), sq_nonneg (g₂ - r₂), sq_nonneg (g₂ - low),
      sq_nonneg (r₁ - r₂), sq_nonneg (r₁ - low), sq_nonneg (r₂ - low)]
  have hmain : 6 * k ^ 2 * (L * Y) ^ 2 ≤ levelTestReconstructionConstant k L ^ 2 * Y ^ 2 := by
    have hkL : 0 ≤ 3 * k * L := by positivity
    have hD : (3 * k * L) ^ 2 ≤ levelTestReconstructionConstant k L ^ 2 :=
      pow_le_pow_left₀ hkL (le_max_right _ _) _
    have hsmall : 6 * (k * L) ^ 2 ≤ (3 * k * L) ^ 2 := by nlinarith only [sq_nonneg (k * L)]
    calc
      _ = 6 * (k * L) ^ 2 * Y ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hsmall.trans hD) (sq_nonneg Y)
  calc
    _ ≤ (k * (L * Y + g₁ + g₂ + r₁ + r₂ + low)) ^ 2 :=
      pow_le_pow_left₀ hB hpre _
    _ ≤ k ^ 2 * (6 * ((L * Y) ^ 2 + g₁ ^ 2 + g₂ ^ 2 + r₁ ^ 2 + r₂ ^ 2 + low ^ 2)) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hcs (sq_nonneg k)
    _ = 6 * k ^ 2 * (L * Y) ^ 2 + 6 * k ^ 2 * (g₁ ^ 2 + g₂ ^ 2 + r₁ ^ 2 + r₂ ^ 2 + low ^ 2) := by
      ring
    _ ≤ _ := add_le_add hmain le_rfl

/-- The current stage pays for the ramp of either neighboring level. On
the ramp the indicator in the delayed error is active and its denominator
is exactly the square of the ramp width. -/
theorem delayedLevelError_on_ramp
    {A t S : ℕ → ℝ} {h δ a : ℝ} {i : ℕ}
    (ht : ∀ k, 0 < t k)
    (hgap : ∀ k, A k + t k + 10 ≤ A (k + 1) - Real.sqrt (A (k + 1)))
    (hstart : Tendsto (fun k ↦ A k - Real.sqrt (A k)) atTop atTop)
    (ha : a ∈ Icc (A i - Real.sqrt (A i)) (A i)) :
    delayedLevelError A S h δ (delayedLevelCount A hstart a) a =
      S i * sourceScheduleScale h δ a ^ (1 / 4 : ℝ) +
        S i * Real.sqrt (levelDelayLog h δ a) / (Real.sqrt (A i)) ^ 2 := by
  rw [(level_ramp_stage_weights ht hgap hstart ha.1 ha.2 0 δ).1]
  have hle : a ≤ A i := ha.2
  simp only [delayedLevelError, Nat.add_sub_cancel, hle, ite_true]

section Estimate

variable {A t K D S C hShift : ℕ → ℝ} {h δ γ Cb a₀ : ℝ}
variable {hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop}

local notation "L" => levelDelayLog h δ
local notation "W₊" => weightedLevelFrequencyWeight hB t K γ h δ Cb⁻¹
local notation "W₋" => weightedLevelFrequencyWeight hB t K γ h δ Cb
local notation "F₊" => (fun (a : ℝ) (ξ : Space) ↦ Real.log (W₊ (a, ξ)))
local notation "F₋" => (fun (a : ℝ) (ξ : Space) ↦ Real.log (W₋ (a, ξ)))
local notation "scheduleLevel" => smoothLevel γ (δ / 32) A t
local notation "N" => delayedLevelCount A hB
local notation "timeTail" => Measure.restrict (volume : Measure ℝ) (Ioi a₀)
local notation "spaceVolume" => (volume : Measure Space)
local notation "X[" q "]" => (fun (z : ST) ↦
  levelWeightedOutput (L (Prod.fst z)) (F₊ (Prod.fst z)) (q (Prod.fst z)) (Prod.snd z))
local notation "Y[" U "]" => (fun (z : ST) ↦ (W₋ z)⁻¹ • U z)
local notation "V[" q "," j "]" => (fun (z : ST) ↦ Real.exp (-scheduleLevel j (Prod.fst z)) •
  (q j (Prod.fst z) - q (j + 1) (Prod.fst z)) (Prod.snd z))

/-- The full field and velocity bound on the open tail, using a common compact
time window for the physical pairs and the Fourier transform of the source. -/
theorem weighted_level_pair_bound_on_sourceTail
    (hh : 0 < h) (hh₁ : h < 1) (hδ : 0 < δ)
    (ht : ∀ i, 0 < t i) (hD : ∀ i, 1 ≤ D i) (hK : ∀ i, 0 ≤ K i)
    (hS : ∀ i, 1 ≤ S i) (hShift_pos : ∀ i, 0 < hShift i)
    (hR : ∀ i : ℕ, 4 * (((i + 1 : ℕ) : ℝ) + 1) ^ 2 * C (i + 1) ^ 2 ≤ S i)
    (hA : ∀ i, 4 < A i) (hhalf : ∀ i, A i / 2 ≤ A i - Real.sqrt (A i))
    (hgap : ∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1)))
    (hzero : (levelReconstructionSum D 0) ^ 2 ≤ L 0)
    (hlog : ∀ i, max (max (K i ^ 16) ((levelReconstructionSum D (i + 1)) ^ 2))
      (max (Real.log (1 / hShift i)) (4 * Real.log (10 ^ 6 * S i))) < L (A i / 2))
    (hcost : ∀ i, S i * Real.sqrt (L (A i)) / A i < (10 ^ 6 : ℝ)⁻¹)
    {T : ℝ} (hT : 0 ≤ T)
    (q : ℕ → ℝ → Space → WithLp 2 (ℂ × ℂ)) (U : ST → ℂ)
    (hqzero : ∀ a ∉ Icc 0 T, ∀ i, q i a = 0)
    (hUzero : ∀ z : ST, z.1 ∉ Icc 0 T → U z = 0)
    (hInactive : ∀ a i, a < A i - Real.sqrt (A i) → q (i + 1) a = 0)
    (hq : ∀ a j, MemLp (q j a) 2 spaceVolume)
    (hw : MemLp (X[q 0]) 2 (sourceTailMeasure a₀))
    (hg : MemLp (Y[U]) 2 (sourceTailMeasure a₀))
    (hv : ∀ j ≤ N T, MemLp (V[q, j]) 2 (sourceTailMeasure a₀))
    (hTail : ∀ a j, a ∈ Icc 0 T → j ≤ N a → 0 < N a →
      lpNorm (levelBadOutput (L a) (scheduleLevel j a) (F₊ a) (q j a)) 2 spaceVolume +
        lpNorm (levelBadOutput (L a) (scheduleLevel j a) (F₊ a) (q (j + 1) a)) 2 spaceVolume ≤
        C (N a) * sourceScheduleScale h δ a ^ 3 *
          (lpNorm (fun ξ ↦ X[q 0] (a, ξ)) 2 spaceVolume + lpNorm (fun ξ ↦ Y[U] (a, ξ)) 2 spaceVolume))
    (hlevel : ∀ j ≤ N T,
      (lpNorm (fun z ↦ (V[q, j] z).fst) 2 (sourceTailMeasure a₀) +
        lpNorm (fun z ↦ (V[q, j] z).snd) 2 (sourceTailMeasure a₀)) ^ 2 ≤
        D j ^ 2 * ‖hg.toLp (Y[U])‖ ^ 2 +
          ∫ a in {a | max j 1 ≤ N a}, delayedLevelError A S h δ (N a) a *
            (lpNorm (fun ξ ↦ X[q 0] (a, ξ)) 2 spaceVolume ^ 2 +
              lpNorm (fun ξ ↦ Y[U] (a, ξ)) 2 spaceVolume ^ 2) ∂timeTail) :
    ‖(memLp_level_fst hw).toLp (fun z ↦ (X[q 0] z).fst)‖ +
      ‖(memLp_level_snd hw).toLp (fun z ↦ (X[q 0] z).snd)‖ ≤
      2 * ‖hg.toLp (Y[U])‖ := by
  let time (a : ℝ) := max 0 (min a T)
  have htime : Measurable time := measurable_const.max (measurable_id.min measurable_const)
  have ha (a : ℝ) (hmem : a ∈ Icc 0 T) : time a = a := by
    change max 0 (min a T) = a
    rw [min_eq_left hmem.2, max_eq_right hmem.1]
  have hFplus (a : ℝ) : Measurable (F₊ a) :=
    Real.measurable_log.comp
      ((measurable_weightedLevelFrequencyWeight ht hB K γ h δ Cb⁻¹).comp
        (measurable_const.prodMk measurable_id))
  have hbase (a : ℝ) (ξ : Space) : scheduleLevel 0 a ≤ F₊ a ξ := by
    rw [smoothLevel_zero]
    change γ * a ≤ Real.log (weightedLevelFrequencyWeight hB t K γ h δ Cb⁻¹ (a, ξ))
    unfold weightedLevelFrequencyWeight thresholdWeight
    rw [Real.log_exp]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (by positivity) (levelActivation_nonneg (ht _) _))
  have hminus (a : ℝ) (ξ : Space) : Real.exp (-Real.log (W₋ (a, ξ))) = (W₋ (a, ξ))⁻¹ := by
    rw [Real.exp_neg, Real.exp_log (weightedLevelFrequencyWeight_pos hB t K γ h δ Cb (a, ξ))]
  let X' : ST → WithLp 2 (ℂ × ℂ) := fun z ↦
    levelWeightedOutput (L (time z.1)) (F₊ z.1) (q 0 z.1) z.2
  have hX : X' = X[q 0] := by
    funext z
    by_cases hz : z.1 ∈ Icc 0 T
    · simp only [X', ha _ hz]
    · simp only [X', hqzero _ hz, levelWeightedOutput, Pi.zero_apply, smul_zero]
  have hXslice (a : ℝ) :
      levelWeightedOutput (L (time a)) (F₊ a) (q 0 a) =
        (fun ξ ↦ X[q 0] (a, ξ)) :=
    funext fun ξ ↦ congrFun hX (a, ξ)
  have hXval (a : ℝ) (ξ : Space) :
      levelWeightedOutput (L (time a)) (F₊ a) (q 0 a) ξ =
        levelWeightedOutput (L a) (F₊ a) (q 0 a) ξ :=
    congrFun hX (a, ξ)
  have hw' : MemLp X' 2 (sourceTailMeasure a₀) := hX.symm ▸ hw
  have hInactive' (a : ℝ) (i : ℕ) (hi : time a < A i - Real.sqrt (A i)) :
      q (i + 1) a = 0 := by
    by_cases hz : a ∈ Icc 0 T
    · rw [ha a hz] at hi
      exact hInactive a i hi
    · exact hqzero a hz _
  have hzeroX (a : ℝ) (hz : a ∉ Icc 0 T) : (fun ξ ↦ X[q 0] (a, ξ)) = 0 := by
    funext ξ
    simp only [levelWeightedOutput, hqzero a hz, Pi.zero_apply, smul_zero]
  have hzeroY (a : ℝ) (hz : a ∉ Icc 0 T) : (fun ξ ↦ Y[U] (a, ξ)) = 0 := by
    funext ξ
    simp only [hUzero (a, ξ) hz, smul_zero, Pi.zero_apply]
  have hErr (j : ℕ) :
      (∫ a in {a | max j 1 ≤ N (time a)}, delayedLevelError A S h δ (N (time a)) (time a) *
          (lpNorm (levelWeightedOutput (L (time a)) (F₊ a) (q 0 a)) 2 spaceVolume ^ 2 + lpNorm (fun ξ ↦ Y[U] (a, ξ)) 2 spaceVolume ^ 2) ∂timeTail) =
      ∫ a in {a | max j 1 ≤ N a}, delayedLevelError A S h δ (N a) a *
          (lpNorm (fun ξ ↦ X[q 0] (a, ξ)) 2 spaceVolume ^ 2 + lpNorm (fun ξ ↦ Y[U] (a, ξ)) 2 spaceVolume ^ 2) ∂timeTail := by
    have hs : MeasurableSet {a : ℝ | max j 1 ≤ N (time a)} :=
      measurableSet_le measurable_const ((monotone_delayedLevelCount hB).measurable.comp htime)
    have hs' : MeasurableSet {a : ℝ | max j 1 ≤ N a} :=
      measurableSet_le measurable_const (monotone_delayedLevelCount hB).measurable
    simp_rw [hXslice]
    rw [← integral_indicator hs, ← integral_indicator hs']
    apply congrArg (fun f : ℝ → ℝ ↦ ∫ a, f a ∂timeTail)
    funext a
    by_cases hz : a ∈ Icc 0 T
    · simp only [indicator_apply, mem_ofPred_eq, ha a hz]
    · simp only [indicator_apply]
      have hx := congrArg (fun f ↦ lpNorm f 2 spaceVolume) (hzeroX a hz)
      have hy := congrArg (fun f ↦ lpNorm f 2 spaceVolume) (hzeroY a hz)
      rw [lpNorm_zero] at hx hy
      simp only [hx, hy, zero_pow (by decide : 2 ≠ 0), add_zero, mul_zero, ite_self]
  have hg' : MemLp (fun z : ST ↦ Real.exp (-F₋ z.1 z.2) • U z) 2 (sourceTailMeasure a₀) := by
    simp only [hminus]
    exact hg
  have hbound := weighted_test_bound_of_delayed_levels
    (μ := timeTail) (ν := spaceVolume) (hB := hB) (T := T) (F := scheduleLevel) (Fplus := F₊) (Fminus := F₋)
    (q := q) (U := Function.curry U) (C := C) (S := S)
    htime (fun _ ↦ le_max_left _ _) (fun _ ↦ max_le hT (min_le_right _ _))
    hh hh₁ hδ ht hD hK hS hShift_pos hR hA hhalf hgap hzero hlog hcost
    hFplus hbase hInactive' hq hw' hg' (fun j hj ↦ hv j hj) ?_ ?_
  · simp only [Lp.norm_toLp]
    simpa only [Lp.norm_toLp, hXval, Function.curry_apply, hminus, Prod.mk.eta,
      sourceTailMeasure] using hbound.2.2
  · intro a j hj hN
    by_cases hz : a ∈ Icc 0 T
    · simpa only [ha a hz, Function.curry_apply, hminus] using hTail a j hz
        (by simpa only [ha a hz] using hj) (by simpa only [ha a hz] using hN)
    · have hz₁ : levelWeightedOutput (L (time a)) (F₊ a)
          (0 : Space → WithLp 2 (ℂ × ℂ)) = 0 := by
        funext ξ
        simp only [levelWeightedOutput, Pi.zero_apply, smul_zero]
      have hz₂ : (fun ξ : Space ↦ Real.exp (-F₋ a ξ) • U (a, ξ)) = 0 := by
        funext ξ
        simp only [hUzero (a, ξ) hz, smul_zero, Pi.zero_apply]
      simp only [Function.curry_apply, hqzero a hz, levelBadOutput, hz₁, hz₂,
        indicator_zero', lpNorm_zero, add_zero, mul_zero, le_refl]
  · intro j hj
    simp only [Lp.norm_toLp, Function.curry_apply, hminus, Prod.mk.eta]
    rw [hErr j]
    have hjlevel := hlevel j hj
    rw [Lp.norm_toLp] at hjlevel
    simpa only [sourceTailMeasure] using hjlevel

end Estimate

/-- A fixed reconstruction sequence and fixed stage budgets jointly determine
the initial scale and the delayed schedule. The prescribed upper scale can
enforce stage-zero source smallness, and the logarithmic and curvature
thresholds apply at the strict support margin for every later test. -/
theorem exists_level_test_budget_delays
    (D S K η τ extra : ℕ → ℝ) {δ γ h₀ : ℝ}
    (hδ : 0 < δ) (hMax : 0 < h₀)
    (hS : ∀ i, 1 ≤ S i) (hη : ∀ i, 0 < η i) (hτ : ∀ i, 0 < τ i) :
    ∃ h, 0 < h ∧ h < h₀ ∧ h < 1 ∧
      (levelReconstructionSum D 0) ^ 2 ≤ levelDelayLog h δ 0 ∧
      ∃ t A : ℕ → ℝ,
        (∀ i, 0 < t i) ∧ (∀ i, 4 < A i) ∧ StrictMono A ∧
        Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop ∧
        (∀ i, A i / 2 ≤ A i - Real.sqrt (A i)) ∧
        (∀ i, A i + t i + 10 < A (i + 1) / 2) ∧
        (∀ i, extra i < A i / 2 ∧ levelEstimateStart A i < A i - Real.sqrt (A i)) ∧
        (∀ i, max (max (K i ^ 16) ((levelReconstructionSum D (i + 1)) ^ 2))
          (max (Real.log (1 / η i)) (4 * Real.log (10 ^ 6 * S i))) <
            levelDelayLog h δ (A i / 2)) ∧
        (∀ i, S i * Real.sqrt (levelDelayLog h δ (A i)) / A i < (10 ^ 6 : ℝ)⁻¹) ∧
        (∀ i x, (δ / 32) * |deriv (deriv (levelActivation (t i))) x| < τ i) ∧
        ∀ i a, levelEstimateStart A i ≤ a →
          sourceScheduleScale h δ a < η i ∧
            |deriv (deriv (smoothLevel γ (δ / 32) A t (i + 1))) a| < τ i := by
  obtain ⟨h, hh, hhMax, hh₁, hzero⟩ := exists_level_delay_initial_scale D δ (h₀ := h₀) hMax
  obtain ⟨t, A, ht, hA, hmono, hlim, hgap, hextra, hlog, hcost, hcurv, hdelay⟩ :=
    exists_levelEstimate_delays K D S η τ extra (γ := γ) hh hδ hS hη hτ
  exact ⟨h, hh, hhMax, hh₁, hzero, t, A, ht, hA, hmono, hlim,
    fun i ↦ (levelEstimateStart_mem_Ioo (hA i)).1.le.trans (hextra i).2.le,
    hgap, hextra, hlog, hcost, hcurv, hdelay⟩

/-- A ramp cost with coefficient bounded by the current budget can be
integrated over the active set of either neighboring level. -/
theorem level_test_ramp_integral_le_of_budget
    {μ : Measure ℝ} {A t S : ℕ → ℝ} {h δ C : ℝ} {i j : ℕ} {ρ : ℝ → ℝ}
    (hh : 0 < h) (hC : 0 ≤ C) (hCS : C ≤ S i) (hAi : 0 < A i)
    (ht : ∀ k, 0 < t k)
    (hgap : ∀ k, A k + t k + 10 ≤ A (k + 1) - Real.sqrt (A (k + 1)))
    (hstart : Tendsto (fun k ↦ A k - Real.sqrt (A k)) atTop atTop)
    (hj : j = i ∨ j = i + 1) (hS : ∀ k, 0 ≤ S k)
    (hH : ∀ᵐ a ∂μ, sourceScheduleScale h δ a ≤ 1) (hρ : ∀ᵐ a ∂μ, 0 ≤ ρ a) :
    let E := Icc (A i - Real.sqrt (A i)) (A i)
    let active := {a | max j 1 ≤ delayedLevelCount A hstart a}
    let error := fun a ↦ delayedLevelError A S h δ (delayedLevelCount A hstart a) a * ρ a
    IntegrableOn error active μ →
      (∫ a in E, C * (sourceScheduleScale h δ a ^ 6 +
        (Real.log (sourceScheduleScale h δ a)⁻¹) ^ (1 / 2 : ℝ) / A i) * ρ a ∂μ) ≤
        ∫ a in active, error a ∂μ := by
  intro E active error herror
  have hsub : E ⊆ active := by
    intro a ha
    have hn := (level_ramp_stage_weights ht hgap hstart ha.1 ha.2 0 δ).1
    change max j 1 ≤ delayedLevelCount A hstart a
    rw [hn]
    have hji : j ≤ i + 1 := by
      rcases hj with he | he
      · exact he.le.trans (Nat.le_succ i)
      · exact he.le
    exact max_le hji (Nat.succ_le_succ (Nat.zero_le i))
  have hnonneg : ∀ᵐ a ∂μ, 0 ≤ error a := by
    filter_upwards [hρ] with a ha
    have hs := hS (delayedLevelCount A hstart a - 1)
    have hq := mul_nonneg hs
      (Real.rpow_nonneg (mul_pos hh (Real.exp_pos (-δ * a))).le (1 / 4 : ℝ))
    have hr := div_nonneg (mul_nonneg hs (Real.sqrt_nonneg (levelDelayLog h δ a)))
      (sq_nonneg (Real.sqrt (A (delayedLevelCount A hstart a - 1))))
    unfold error delayedLevelError
    split_ifs
    · exact mul_nonneg (add_nonneg hq hr) ha
    · exact mul_nonneg (add_nonneg hq le_rfl) ha
  refine le_trans (b := ∫ a in E, error a ∂μ) ?_
    (setIntegral_mono_set herror (ae_restrict_of_ae hnonneg) (ae_of_all _ hsub))
  have hmem : ∀ᵐ a ∂μ.restrict E, a ∈ E := ae_restrict_mem isClosed_Icc.measurableSet
  have hpoint (a : ℝ) (ha : a ∈ E) (haH : sourceScheduleScale h δ a ≤ 1) :
      C * (sourceScheduleScale h δ a ^ 6 +
        (Real.log (sourceScheduleScale h δ a)⁻¹) ^ (1 / 2 : ℝ) / A i) ≤
        delayedLevelError A S h δ (delayedLevelCount A hstart a) a := by
    have hHa : 0 < sourceScheduleScale h δ a := mul_pos hh (Real.exp_pos _)
    have hpow : sourceScheduleScale h δ a ^ 6 ≤ sourceScheduleScale h δ a ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hHa haH (by norm_num)
    rw [delayedLevelError_on_ramp ht hgap hstart ha, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt hAi.le]
    change C * (_ + Real.sqrt (levelDelayLog h δ a) / A i) ≤ _
    rw [mul_add, ← mul_div_assoc]
    exact add_le_add (mul_le_mul hCS hpow (pow_nonneg hHa.le _) (hS i))
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCS (Real.sqrt_nonneg _)) hAi.le)
  have hbound := herror.mono_set hsub
  apply integral_mono_of_nonneg ?_ hbound ?_
  · filter_upwards [ae_restrict_of_ae (s := E) hρ] with a ha
    change 0 ≤ C * (sourceScheduleScale h δ a ^ 6 +
      (Real.log (sourceScheduleScale h δ a)⁻¹) ^ (1 / 2 : ℝ) / A i) * ρ a
    rw [← Real.sqrt_eq_rpow]
    exact mul_nonneg (mul_nonneg hC
      (add_nonneg (pow_nonneg (mul_pos hh (Real.exp_pos (-δ * a))).le _)
        (div_nonneg (Real.sqrt_nonneg _) hAi.le))) ha
  · filter_upwards [hmem, ae_restrict_of_ae (s := E) hH, ae_restrict_of_ae (s := E) hρ]
      with a ha haH haρ
    exact mul_le_mul_of_nonneg_right (hpoint a ha haH) haρ

/-- The commutator of one activated cutoff splits into its time ramp
commutator and the activated spatial cutoff commutator. -/
theorem physical_level_activated_commutator_split
    (r A lo hi b : ℝ) (H : ℝ → ℝ) (g : Fin 3 → Fin 3 → ST → ℝ)
    (B : Fin 3 → ST → ℝ) (V w : ST → ℝ) :
    let Q := levelMidpointHighCutoff r H g lo hi
    let L := physicalLevelLocalizedTest A (levelMidpointLowKernel r H g lo hi)
    let P := physicalLevelOperator B g V b
    P (L w) - L (P w) =
      physicalLevelRampCommutator r A (Real.sqrt A) H g lo hi B V b w +
        fun z : ST ↦ levelRamp A (Real.sqrt A) z.1 * (P (Q w) z - Q (P w) z) := by
  intro Q L P
  have hL (v : ST → ℝ) :
      L v = fun z ↦ levelRamp A (Real.sqrt A) z.1 * Q v z := by
    funext z
    exact physicalLevelLocalizedTest_levelMidpointLowKernel r H g lo hi A v z
  rw [hL w, hL (P w)]
  funext z
  simp only [physicalLevelRampCommutator, Pi.add_apply, Pi.sub_apply, P, Q]
  ring

/-- The commutator of the level difference uses its two adjacent activated
commutators. The left contribution vanishes at stage zero. -/
theorem physical_level_cutoffDifference_commutator_split
    {r R c b : ℝ} {x₀ : Space} {T : Set ℝ} {H : ℝ → ℝ}
    {g : Fin 3 → Fin 3 → ST → ℝ} {B : Fin 3 → ST → ℝ} {V w : ST → ℝ}
    (hr : 0 < r) (hT : IsCompact T) (hH : ContDiff ℝ ∞ H) (hHp : ∀ a, 0 < H a)
    (hg : ∀ i k, ContDiff ℝ ∞ (g i k)) (hc : 0 < c)
    (hEll : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, g i k z * ξ i * ξ k)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hV : ContDiff ℝ ∞ V)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hws : tsupport w ⊆ T ×ˢ Metric.closedBall x₀ R)
    {lo hi A : ℕ → ℝ} (hlo : ∀ i, 0 ≤ lo i) (hhi : ∀ i, lo i < hi i) (j : ℕ) :
    let P := physicalLevelOperator B g V b
    let L := physicalLevelCutoffDifference r H g lo hi A j
    let comm := fun i : ℕ ↦
      physicalLevelRampCommutator r (A i) (Real.sqrt (A i)) H g (lo i) (hi i) B V b w +
        fun z : ST ↦ levelRamp (A i) (Real.sqrt (A i)) z.1 *
          (P (levelMidpointHighCutoff r H g (lo i) (hi i) w) z -
            levelMidpointHighCutoff r H g (lo i) (hi i) (P w) z)
    P (L w) - L (P w) = (if j = 0 then 0 else comm (j - 1)) - comm j := by
  intro P L comm
  let activate (v : ST → ℝ) : ℕ → ST → ℝ
    | 0 => v
    | i + 1 => physicalLevelLocalizedTest (A i) (levelMidpointLowKernel r H g (lo i) (hi i)) v
  have hsmooth (i : ℕ) : ContDiff ℝ ∞ (activate w i) := by
    cases i with
    | zero => exact hw
    | succ i =>
      have he : activate w (i + 1) =
          fun z ↦ levelRamp (A i) (Real.sqrt (A i)) z.1 *
            levelMidpointHighCutoff r H g (lo i) (hi i) w z := by
        funext z
        exact physicalLevelLocalizedTest_levelMidpointLowKernel r H g (lo i) (hi i) (A i) w z
      rw [he]
      exact ((contDiff_levelRamp _ _).comp contDiff_fst).mul
        (levelMidpointHighCutoff_test hr hT.isClosed hH hHp hg hc hEll
          (hlo i) (hhi i) hw hwc hws).1
  have hcomm (i : ℕ) : P (activate w i) - activate (P w) i =
      if i = 0 then 0 else comm (i - 1) := by
    cases i with
    | zero => simp only [activate, sub_self, ite_true]
    | succ i =>
      simp only [Nat.succ_ne_zero, ite_false, Nat.succ_sub_one]
      exact physical_level_activated_commutator_split r (A i) (lo i) (hi i) b H g B V w
  change P (activate w j - activate w (j + 1)) -
    (activate (P w) j - activate (P w) (j + 1)) = _
  have hp := physicalLevelOperator_sub hB hg hV b (hsmooth j) (hsmooth (j + 1))
  change P (activate w j - activate w (j + 1)) =
    P (activate w j) - P (activate w (j + 1)) at hp
  have hrhs := hcomm (j + 1)
  simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel] at hrhs
  rw [hp, ← hcomm j, ← hrhs]
  funext z
  simp only [Pi.sub_apply]
  ring

end NLW
