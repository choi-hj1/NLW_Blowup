module

public import NLW.Scalar.LevelRampHighInput

import all NLW.Scalar.AdjointPair
import all NLW.Scalar.LevelPhysicalTests
import NLW.Scalar.LevelCoercivityLowOutput
import NLW.Scalar.BackwardWaveOutput
import NLW.Scalar.FourierField
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Tactic.Positivity

/-! # Spacetime bounds for the midpoint ramp commutator -/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "norm₂" => fun (f : Space → ℂ) ↦ lpNorm f 2 volume

/-- The transport shift plus half the spatial divergence in midpoint coordinates. -/
@[expose] def levelRampZerothCoefficient (B : Fin 3 → ST → ℝ) (b : ℝ) (z : ST) : ℝ :=
  b + ∑ j, fderiv ℝ (B j) z (0, levelRampSpatialDirection j) / 2

private theorem levelPhysicalCoordinates_fst (x : ScalarCoordinates 3) :
    (levelPhysicalCoordinates x).1 = x.1 := by
  unfold levelPhysicalCoordinates
  rfl

/-- The physical commutator of a time ramp with the scalar operator acting on a midpoint test. -/
@[expose] def physicalLevelRampCommutator
    (r A R : ℝ) (H : ℝ → ℝ) (g : Fin 3 → Fin 3 → ST → ℝ)
    (lo hi : ℝ) (B : Fin 3 → ST → ℝ) (V : ST → ℝ) (b : ℝ) (w : ST → ℝ) : ST → ℝ :=
  let q := levelMidpointHighCutoff r H g lo hi w
  physicalLevelOperator B g V b (fun z ↦ levelRamp A R z.1 * q z) -
    fun z ↦ levelRamp A R z.1 * physicalLevelOperator B g V b q z

/-- The ramp commutator is smooth and compactly supported in the enlarged midpoint test window. -/
theorem physicalLevelRampCommutator_test
    {r A R radius lo hi c b : ℝ} {H : ℝ → ℝ} {T : Set ℝ} {x₀ : Space}
    {g : Fin 3 → Fin 3 → ST → ℝ} {B : Fin 3 → ST → ℝ} {V w : ST → ℝ}
    (hr : 0 < r) (hT : IsCompact T) (hH : ContDiff ℝ ∞ H) (hHp : ∀ a, 0 < H a)
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hc : 0 < c)
    (hEll : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j)
    (hlo : 0 ≤ lo) (hhi : lo < hi)
    (hB : ∀ j, ContDiff ℝ ∞ (B j)) (hV : ContDiff ℝ ∞ V)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hws : tsupport w ⊆ T ×ˢ Metric.closedBall x₀ radius) :
    ContDiff ℝ ∞ (physicalLevelRampCommutator r A R H g lo hi B V b w) ∧
      tsupport (physicalLevelRampCommutator r A R H g lo hi B V b w) ⊆
        T ×ˢ Metric.closedBall x₀ (radius + r) := by
  let q := levelMidpointHighCutoff r H g lo hi w
  let θ : ST → ℝ := levelRamp A R ∘ Prod.fst
  obtain ⟨hq, hqs⟩ := levelMidpointHighCutoff_test hr hT.isClosed hH hHp hg hc hEll hlo hhi hw hwc hws
  have hθ : ContDiff ℝ ∞ θ := (contDiff_levelRamp A R).comp contDiff_fst
  obtain ⟨hp, hps⟩ := physicalLevelOperator_test hB hg hV b (hθ.mul hq)
  obtain ⟨hq', hqs'⟩ := physicalLevelOperator_test hB hg hV b hq
  change ContDiff ℝ ∞ (physicalLevelOperator B g V b (θ * q) - θ * physicalLevelOperator B g V b q) ∧ _
  refine ⟨hp.sub (hθ.mul hq'), (tsupport_sub _ _).trans (union_subset ?_ ?_)⟩
  · exact hps.trans (tsupport_mul_subset_right.trans hqs)
  · exact tsupport_mul_subset_right.trans (hqs'.trans hqs)

private theorem rampFourier_slice {w : ST → ℝ} (hw : ContDiff ℝ ∞ w)
    (hwc : HasCompactSupport w) (a : ℝ) :
    let W := fun ξ ↦ weightedLevelTestFourier w (a, ξ)
    Measurable W ∧ Integrable W ∧ Integrable (fun ξ ↦ japaneseBracket ξ • W ξ) ∧
      MemLp W 2 volume ∧ MemLp (fun ξ ↦ japaneseBracket ξ • W ξ) 2 volume ∧
      𝓕⁻ W = fun x ↦ (w (a, x) : ℂ) := by
  intro W
  have hs := smooth_complexification hw
  have hcs := compact_complexification hwc
  have hm : Measurable W := (measurable_weightedLevelTestFourier hw hwc).comp measurable_prodMk_left
  have hLp (j : ℤ) (hj : j ≤ 4) : MemLp (fun ξ ↦ japaneseBracket ξ ^ j • W ξ) 2 volume :=
    memLp_backwardWaveSpatialFourier_slice hs hcs a hj
  have hW₂ : MemLp W 2 volume := by simpa only [zpow_zero, one_smul] using hLp 0 (by decide)
  have hW₂' : MemLp (fun ξ ↦ japaneseBracket ξ • W ξ) 2 volume := by
    simpa only [zpow_one] using hLp 1 (by decide)
  have hW₁ := (integrable_fourier_of_memLp_japaneseBracket_sq_weighted
    (by simpa only [zpow_ofNat] using hLp 2 (by decide) :
      MemLp (fun ξ ↦ japaneseBracket ξ ^ 2 • W ξ) 2 volume)).1
  have hW₁' : Integrable (fun ξ ↦ japaneseBracket ξ • W ξ) := by
    apply (integrable_fourier_of_memLp_japaneseBracket_sq_weighted ?_).1
    simpa only [smul_smul, ← pow_succ, zpow_ofNat, Nat.reduceAdd] using hLp 3 (by decide)
  refine ⟨hm, hW₁, hW₁', hW₂, hW₂', ?_⟩
  exact (hs.continuous.comp (continuous_const.prodMk continuous_id)).fourierInv_fourier_eq
    (physical_level_slice_integrable hw hwc a) hW₁

/-- The physical commutator vanishes up to the start of the ramp and from its end onward. -/
theorem physicalLevelRampCommutator_eq_zero_of_outside
    {r A R lo hi c b : ℝ} {H : ℝ → ℝ}
    {g : Fin 3 → Fin 3 → ST → ℝ} {B : Fin 3 → ST → ℝ} {V w : ST → ℝ}
    (hH : ContDiff ℝ ∞ H) (hHp : ∀ a, 0 < H a) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hc : 0 < c) (hEll : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j)
    (hlo : 0 ≤ lo) (hhi : lo < hi) (hB : ∀ j, ContDiff ℝ ∞ (B j))
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (hR : 0 < R)
    {a : ℝ} (ha : a ≤ A - R ∨ A ≤ a) (x : Space) :
    physicalLevelRampCommutator r A R H g lo hi B V b w (a, x) = 0 := by
  let e := levelPhysicalCoordinates
  let z := e.symm (a, x)
  have hz : e z = (a, x) := e.apply_symm_apply _
  have ht : z.1 = a := congrArg Prod.fst hz
  have h := scalarShiftedOperator_ramp_midpoint_commutator (r := r) (A := A) (R := R)
    (c := b) (V := V ∘ e) hH hHp hg hc hEll hlo hhi hw hwc
    (fun j ↦ (hB j).comp e.contDiff) z
  obtain ⟨h₁, h₂⟩ := level_ramp_derivs_eq_zero hR ha
  simpa only [physicalLevelRampCommutator, physicalLevelOperator, Pi.sub_apply, Function.comp_def,
    levelPhysicalCoordinates_fst, smul_eq_mul, ht, h₁, h₂, mul_zero, zero_mul, add_zero, z, e] using h

/-- The two frozen Fourier input pieces recover the physical ramp commutator on the
original smooth compact test. -/
theorem physicalLevelRampCommutator_eq_rampInputs
    {r A R lo hi c b D a : ℝ} {H : ℝ → ℝ}
    {g : Fin 3 → Fin 3 → ST → ℝ} {B : Fin 3 → ST → ℝ} {V w : ST → ℝ}
    (hH : ContDiff ℝ ∞ H) (hHp : ∀ a, 0 < H a) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hc : 0 < c) (hEll : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j)
    (hlo : 0 ≤ lo) (hhi : lo < hi) (hB : ∀ j, ContDiff ℝ ∞ (B j))
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) (hD : 0 ≤ D)
    (hlog : |deriv H a / H a| ≤ D) (hg₀ : ∀ i j x, |g i j (a, x)| ≤ D)
    (hg₁ : ∀ i j x, |deriv (fun t ↦ g i j (t, x)) a| ≤ D)
    (hgS : ∀ k : Fin 3, ∀ i j x,
      |deriv (fun t : ℝ ↦ g i j (a, x + t • levelRampSpatialDirection k)) 0| ≤ D) :
    let β := fun j x ↦ B j (a, x)
    let β₀ := fun x ↦ levelRampZerothCoefficient B b (a, x)
    let W := fun ξ ↦ weightedLevelTestFourier w (a, ξ)
    let Wt := fun ξ ↦ weightedLevelTestFourier (physicalLevelTimeDerivative w) (a, ξ)
    (fun x ↦ (physicalLevelRampCommutator r A R H g lo hi B V b w (a, x) : ℂ)) =
      levelMidpointRampLowInput r A R a H g lo hi β β₀ W Wt +
        levelMidpointRampHighInput r A R a H g lo hi β β₀ W Wt := by
  intro β β₀ W Wt
  obtain ⟨hWt, hWtS⟩ := physicalLevelTimeDerivative_test hw
  have hWtC := hwc.of_isClosed_subset (isClosed_tsupport _) hWtS
  obtain ⟨hWm, _, hW₁, _, hW₂, hWinv⟩ := rampFourier_slice hw hwc a
  obtain ⟨_, hWt₁, _, _, _, hWtinv⟩ := rampFourier_slice hWt hWtC a
  rw [levelMidpointRampLowInput_add_highInput hlo hhi hc hD hH hHp hg hEll hlog hg₀ hg₁ hgS
    β β₀ hWm hW₁ hW₂ hWt₁]
  rw [hWinv, hWtinv]
  let e := levelPhysicalCoordinates
  let q := levelMidpointHighCutoff r H g lo hi w
  let qt := levelMidpointHighCutoff r H g lo hi (physicalLevelTimeDerivative w)
  let k := levelMidpointLowKernel r H g lo hi
  let kd := levelMidpointTimeDerivative k
  have hq : ContDiff ℝ ∞ q := hw.sub (contDiff_physicalLevelKernelTest
    (contDiff_levelMidpointLowKernel hH hHp hg hc hEll hlo hhi) hw hwc)
  have hQ {u : ST → ℝ} (x : Space) :
      levelMidpointHighCutoffSlice r H g lo hi a (fun y ↦ (u (a, y) : ℂ)) x =
      (levelMidpointHighCutoff r H g lo hi u (a, x) : ℂ) := by
    simp only [levelMidpointHighCutoffSlice, levelMidpointHighCutoff, physicalLevelKernelTest,
      ← Complex.ofReal_mul, integral_complex_ofReal, Complex.ofReal_sub]
  funext x
  let z := e.symm (a, x)
  have hz : e z = (a, x) := e.apply_symm_apply _
  have ht : z.1 = a := congrArg Prod.fst hz
  have hb' (j : Fin 3) : ContDiff ℝ ∞ (B j ∘ e) := (hB j).comp e.contDiff
  have h := scalarShiftedOperator_ramp_midpoint_commutator (r := r) (A := A) (R := R)
    (c := b) (V := V ∘ e) hH hHp hg hc hEll hlo hhi hw hwc hb' z
  have hphysical :
      physicalLevelRampCommutator r A R H g lo hi B V b w (a, x) =
        (2 * deriv (levelRamp A R) a) •
          (qt (a, x) - physicalLevelKernelTest kd w (a, x) +
            (∑ j, scalarSkewDirection (scalarSpatialDirection j) (B j ∘ e) (q ∘ e) z) +
            b • q (a, x)) + deriv (deriv (levelRamp A R)) a • q (a, x) := by
    simpa only [physicalLevelRampCommutator, physicalLevelOperator, Pi.sub_apply, Function.comp_def,
      ← levelMidpointTimeDerivative_levelMidpointLowKernel hH hHp hg hc hEll hlo hhi,
      hz, ht, levelPhysicalCoordinates_fst, smul_eq_mul, qt, q, kd, k, z, e] using h
  have hdrift (j : Fin 3) :
      scalarSkewDirection (scalarSpatialDirection j) (B j ∘ e) (q ∘ e) z =
        β j x • deriv (fun t : ℝ ↦ q (a, x + t • levelRampSpatialDirection j)) 0 +
          (fderiv ℝ (B j) (a, x) (0, levelRampSpatialDirection j) / 2) • q (a, x) := by
    have hf := (hB j).differentiable (by simp) (e z)
    rw [scalarSkewDirection_levelPhysicalCoordinates (hq.differentiable (by simp) (e z))
      ((hb' j).differentiable (by simp) z) j,
      fderiv_comp z hf e.differentiableAt]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.fderiv, Function.comp_apply,
      show levelPhysicalCoordinates z = (a, x) from hz, ht, β]
    have hdir : e (scalarSpatialDirection j) = (0, levelRampSpatialDirection j) := by
      apply Prod.ext
      · rw [show (e (scalarSpatialDirection j)).1 = (scalarSpatialDirection j).1 from
          levelPhysicalCoordinates_fst _]
        unfold scalarSpatialDirection
        rfl
      · rfl
    rw [hz, ContinuousLinearEquiv.coe_coe, hdir]
  have hsp (j : Fin 3) :
      deriv (fun t : ℝ ↦ (q (a, x + t • levelRampSpatialDirection j) : ℂ)) 0 =
        ((deriv (fun t : ℝ ↦ q (a, x + t • levelRampSpatialDirection j)) 0 : ℝ) : ℂ) := by
    have hd : DifferentiableAt ℝ (fun t : ℝ ↦ q (a, x + t • levelRampSpatialDirection j)) 0 :=
      (hq.comp (contDiff_const.prodMk (contDiff_const.add (contDiff_id.smul contDiff_const)))).differentiable
        (by simp) 0
    exact hd.hasDerivAt.ofReal_comp.deriv
  rw [hphysical]
  have hsmul (s t : ℝ) : ((s • t : ℝ) : ℂ) = s • (t : ℂ) := by
    rw [smul_eq_mul, Complex.ofReal_mul, Complex.real_smul]
  simp only [q] at hsp
  simp only [levelRampSliceExpression, hQ, hsp, levelMidpointHighCutoffTimeSlice,
    ← Complex.ofReal_mul, integral_complex_ofReal, Complex.ofReal_neg,
    Complex.ofReal_add, Complex.ofReal_sum, hsmul, hdrift, β₀, levelRampZerothCoefficient,
    physicalLevelKernelTest, q, qt, kd, k, sub_eq_add_neg, Finset.sum_add_distrib,
    ← Finset.sum_smul, add_smul]
  congr 1
  abel_nf

private theorem thresholdWeight_ramp_reindex (n : ℕ) (K Δ : ℕ → ℝ) (F s H freq : ℝ) :
    thresholdWeight (Finset.Icc 1 n) (fun l ↦ K (l - 1)) (fun l ↦ Δ (l - 1)) F s H freq =
      thresholdWeight (Finset.range n) K Δ F s H freq := by
  let e : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
  have he : (Finset.range n).map e = Finset.Icc 1 n := by
    ext l
    simp only [Finset.mem_map, Finset.mem_range, Finset.mem_Icc, e, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨k, hk, rfl⟩
      omega
    · intro hl
      exact ⟨l - 1, by omega, by omega⟩
  rw [thresholdWeight, thresholdWeight, thresholdLevels, thresholdLevels, ← he, Finset.filter_map,
    Finset.sum_map]
  simp only [Function.comp_apply, e, Function.Embedding.coeFn_mk, Nat.succ_sub_one]

private theorem sq_ramp_input_sum_le {f g : Space → ℂ} (hf : MemLp f 2 volume)
    {e M N H L A X Y : ℝ} (he : 0 ≤ e) (hL : 0 ≤ L) (hA : 0 < A)
    (hlo : e * norm₂ f ≤ M * H ^ 3 * (X + Y))
    (hhi : (e * norm₂ g) ^ 2 ≤ N ^ 2 * L ^ (1 / 2 : ℝ) / A * X ^ 2) :
    norm₂ (e • (f + g)) ^ 2 ≤
      (4 * M ^ 2 + 2 * N ^ 2) * (H ^ 6 + L ^ (1 / 2 : ℝ) / A) * (X ^ 2 + Y ^ 2) := by
  dsimp only
  rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg he]
  have htri : e * norm₂ (f + g) ≤ e * norm₂ f + e * norm₂ g := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (lpNorm_add_le hf (by norm_num)) he
  have hs := pow_le_pow_left₀ (mul_nonneg he lpNorm_nonneg) htri 2
  have hf₂ := pow_le_pow_left₀ (mul_nonneg he lpNorm_nonneg) hlo 2
  have hL' : 0 ≤ L ^ (1 / 2 : ℝ) / A :=
    div_nonneg (Real.rpow_nonneg hL _) hA.le
  calc
    _ ≤ (e * norm₂ f + e * norm₂ g) ^ 2 := hs
    _ ≤ 2 * (e * norm₂ f) ^ 2 + 2 * (e * norm₂ g) ^ 2 := by
      nlinarith only [sq_nonneg (e * norm₂ f - e * norm₂ g)]
    _ ≤ 2 * (M * H ^ 3 * (X + Y)) ^ 2 + 2 * (N ^ 2 * (L ^ (1 / 2 : ℝ) / A) * X ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left hf₂ (by norm_num))
        (mul_le_mul_of_nonneg_left (hhi.trans_eq (by ring)) (by norm_num))
    _ = (2 * M ^ 2 * H ^ 6) * (X + Y) ^ 2 + (2 * N ^ 2 * (L ^ (1 / 2 : ℝ) / A)) * X ^ 2 := by ring
    _ ≤ (2 * M ^ 2 * H ^ 6) * (2 * (X ^ 2 + Y ^ 2)) +
          (2 * N ^ 2 * (L ^ (1 / 2 : ℝ) / A)) * (X ^ 2 + Y ^ 2) := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (X - Y)]) (by positivity))
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg Y)) (by positivity))
    _ ≤ _ := by
      rw [show (2 * M ^ 2 * H ^ 6) * (2 * (X ^ 2 + Y ^ 2)) +
        (2 * N ^ 2 * (L ^ (1 / 2 : ℝ) / A)) * (X ^ 2 + Y ^ 2) =
          (4 * M ^ 2 * H ^ 6 + 2 * N ^ 2 * (L ^ (1 / 2 : ℝ) / A)) * (X ^ 2 + Y ^ 2) by ring]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      nlinarith only [mul_nonneg (sq_nonneg M) hL', mul_nonneg (sq_nonneg N) (pow_nonneg
        (sq_nonneg H) 3), show H ^ 6 = (H ^ 2) ^ 3 by ring]

/-- For either neighboring level weight, the squared spacetime norm of the ramp
commutator of the actual midpoint test is controlled by the ramp density in the
level sum. The constant for stage `i + 1` is chosen before the starts. -/
theorem weighted_level_midpoint_ramp_spacetime
    (i : ℕ) {S Sξ : Set Space} (hS : IsCompact S) (hSξ : IsCompact Sξ)
    {K₀ C₀ r lo hi c D Dβ M : ℝ}
    (hK : 0 < K₀) (hC : 1 ≤ C₀) (hsep : 1 ≤ K₀ / (2 * C₀))
    (hr : 0 < r) (hlo : 0 ≤ lo) (hhi : lo < hi) (hc : 0 < c)
    (hD : 0 ≤ D) (hDβ : 0 ≤ Dβ) (hM : 0 ≤ M) :
    ∃ Cstage : ℝ, 0 ≤ Cstage ∧
    ∀ {A t K : ℕ → ℝ}, (∀ l, 1 ≤ A l) → (∀ l, 0 < t l) →
      (∀ l, A l + t l + 10 ≤ A (l + 1) - Real.sqrt (A (l + 1))) →
      ∀ (hstart : Tendsto (fun l ↦ A l - Real.sqrt (A l)) atTop atTop),
      ∀ {j : ℕ}, j = i ∨ j = i + 1 →
      ∀ {h δ γ Cb a₀ b radius : ℝ} {T : Set ℝ} {x₀ : Space},
      0 < h → h ≤ Real.exp (-1) → 0 ≤ δ → 0 ≤ a₀ → IsCompact T →
      ∀ {g : Fin 3 → Fin 3 → ST → ℝ} {B : Fin 3 → ST → ℝ} {V w : ST → ℝ} {U : ST → ℂ},
      (∀ k l, ContDiff ℝ ∞ (g k l)) →
      (∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ k, ∑ l, g k l z * ξ k * ξ l) →
      (∀ k, ContDiff ℝ ∞ (B k)) → ContDiff ℝ ∞ V →
      ContDiff ℝ ∞ w → HasCompactSupport w → tsupport w ⊆ T ×ˢ Metric.closedBall x₀ radius →
      let H := sourceScheduleScale h δ
      let R := Real.sqrt (A i)
      let N := delayedLevelCount A hstart
      let E := Icc (A i - R) (A i)
      let J := fun a ↦ Finset.Icc 1 (N a)
      let K' := fun l ↦ K (l - 1)
      let Δ := fun a l ↦ smoothStageIncrement A t δ (l - 1) a
      let W := fun a ξ ↦ weightedLevelTestFourier w (a, ξ)
      let Wt := fun a ξ ↦ weightedLevelTestFourier (physicalLevelTimeDerivative w) (a, ξ)
      let X := fun a ↦ annularTailX (J a) K' (Δ a) (γ * a) Cb (H a) (W a) (Wt a)
      let Y := fun a ↦ annularTailY (J a) K' (Δ a) (γ * a) Cb (H a) (fun ξ ↦ U (a, ξ))
      let F := smoothLevel γ (δ / 32) A t j
      let G := fun z : ST ↦ Real.exp (-F z.1) •
        (physicalLevelRampCommutator r (A i) R H g lo hi B V b w z : ℂ)
      (∀ a ∈ E, a₀ < a →
        |deriv H a / H a| ≤ D ∧ (∀ k l x, |g k l (a, x)| ≤ D) ∧
        (∀ k l x, |deriv (fun s ↦ g k l (s, x)) a| ≤ D) ∧
        (∀ m : Fin 3, ∀ k l x,
          |deriv (fun s : ℝ ↦ g k l (a, x + s • levelRampSpatialDirection m)) 0| ≤ D) ∧
        (∀ k x, |B k (a, x)| ≤ Dβ) ∧
        (∀ x, |levelRampZerothCoefficient B b (a, x)| ≤ Dβ)) →
      (∀ a ∈ E, a₀ < a → ∃ ext extDot : Space → ℂ,
        let p := physicalLevelMetricComplement H g lo hi
        let pDot := levelMidpointTimeDerivative p
        LevelRampLowInputSymbolData S Sξ (H a) K₀ C₀ M a 1 (i + 1 + 13) p ext ∧
        LevelRampLowInputSymbolData S Sξ (H a) K₀ C₀ M a 0 (i + 1 + 13) pDot extDot ∧
        (∀ k : Fin 3,
          let d := fun x ξ ↦ fderiv ℝ (fun y ↦ (p ((a, y), (H a)⁻¹ • ξ) : ℂ))
            x (levelRampSpatialDirection k)
          (∀ z, ContDiff ℝ (2 * (i + 1 + 13) : ℕ) (d z)) ∧
          (∀ z, tsupport (d z) ⊆ Sξ) ∧
          (∀ m ≤ 2 * (i + 1 + 13), ∀ z ξ, ‖iteratedFDeriv ℝ m (d z) ξ‖ ≤ M))) →
      (∀ᵐ a ∂volume.restrict (Ioi a₀), a ∈ E →
        MemLp (fun ξ ↦ annularTailPlus (J a) K' (Δ a) (γ * a) Cb (H a) ξ •
          (japaneseBracket ξ • W a ξ)) 2 volume ∧
        MemLp (fun ξ ↦ annularTailVelocity (J a) K' (Δ a) (γ * a) Cb (H a) ξ • Wt a ξ) 2 volume ∧
        MemLp (fun ξ ↦ annularTailMinus (J a) K' (Δ a) (γ * a) Cb (H a) ξ • U (a, ξ)) 2 volume) →
      MemLp X 2 (volume.restrict (Ioi a₀)) → MemLp Y 2 (volume.restrict (Ioi a₀)) →
      MemLp G 2 (sourceTailMeasure a₀) ∧
      lpNorm G 2 (sourceTailMeasure a₀) ^ 2 ≤
        ∫ a in E, Cstage * (H a ^ 6 + (Real.log (H a)⁻¹) ^ (1 / 2 : ℝ) / A i) *
          (X a ^ 2 + Y a ^ 2) ∂volume.restrict (Ioi a₀) := by
  obtain ⟨Clo, hClo, hlower⟩ := weighted_level_midpoint_ramp_low_input (n := i + 1)
    hS hSξ hK hC hsep hr hDβ
  obtain ⟨Chi, hChi, hupper⟩ := weighted_level_midpoint_ramp_high_input hlo hhi hc hD hDβ
  let Cstage := 4 * (Clo * M) ^ 2 + 2 * Chi ^ 2
  have hCstage : 0 ≤ Cstage := by dsimp only [Cstage]; positivity
  refine ⟨Cstage, hCstage, ?_⟩
  intro A t K hA ht hgap hstart j hj h δ γ Cb a₀ b radius T x₀ hh hh₁ hδ ha₀ hT
    g B V w U hg hEll hB hV hw hwc hws H R N E J K' Δ W Wt X Y F G hcoeff hsymbol hweights hX hY
  let μ := (volume : Measure ℝ).restrict (Ioi a₀)
  have hHs : ContDiff ℝ ∞ H :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hHp (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hsmall (a : ℝ) (ha : 0 ≤ a) : H a ≤ Real.exp (-1) :=
    (mul_le_of_le_one_right hh.le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) ha))).trans hh₁
  have hR : 1 ≤ R := Real.one_le_sqrt.mpr (hA i)
  have hRp : 0 < R := zero_lt_one.trans_le hR
  obtain ⟨hP, _⟩ := physicalLevelRampCommutator_test (A := A i) (R := R) (b := b) hr hT
    hHs hHp hg hc hEll hlo hhi hB hV hw hwc hws
  have hF := (contDiff_smoothLevel γ (δ / 32) A t j).continuous
  have hG : Measurable G := ((Real.continuous_exp.comp hF.neg).measurable.comp measurable_fst).smul
    (Complex.continuous_ofReal.comp hP.continuous).measurable
  let coeff (a : ℝ) := Cstage * (H a ^ 6 + (Real.log (H a)⁻¹) ^ (1 / 2 : ℝ) / A i)
  let density (a : ℝ) := coeff a * (X a ^ 2 + Y a ^ 2)
  have hEc : IsCompact E := isCompact_Icc
  have hcoeffc : Continuous coeff := by
    have hlog : Continuous (fun a ↦ Real.log (H a)⁻¹) := by
      simp_rw [Real.log_inv]
      exact (hHs.continuous.log fun a ↦ (hHp a).ne').neg
    have hroot := (Real.continuous_rpow_const (q := (1 / 2 : ℝ)) (by norm_num)).comp hlog
    exact ((hHs.continuous.pow 6).add (hroot.div_const _)).const_mul _
  obtain ⟨Cmax, hCmax⟩ := hEc.bddAbove_image hcoeffc.norm.continuousOn
  have hsq : Integrable (fun a ↦ X a ^ 2 + Y a ^ 2) μ :=
    ((memLp_two_iff_integrable_sq hX.aestronglyMeasurable).1 hX).add
      ((memLp_two_iff_integrable_sq hY.aestronglyMeasurable).1 hY)
  have hden : Integrable (E.indicator density) μ := by
    refine (hsq.const_mul (max 0 Cmax)).mono'
      ((hcoeffc.aestronglyMeasurable.mul hsq.aestronglyMeasurable).indicator hEc.measurableSet)
      (.of_forall fun a ↦ ?_)
    have hsum : 0 ≤ X a ^ 2 + Y a ^ 2 := by positivity
    by_cases ha : a ∈ E
    · rw [indicator_of_mem ha]
      change ‖coeff a * (X a ^ 2 + Y a ^ 2)‖ ≤ max 0 Cmax * (X a ^ 2 + Y a ^ 2)
      rw [norm_mul, Real.norm_of_nonneg hsum]
      exact mul_le_mul_of_nonneg_right
        ((hCmax (mem_image_of_mem _ ha)).trans (le_max_right 0 Cmax)) hsum
    · rw [indicator_of_notMem ha, norm_zero]
      exact mul_nonneg (le_max_left _ _) hsum
  have hslice : ∀ᵐ a ∂μ, MemLp (fun x ↦ G (a, x)) 2 volume ∧
      norm₂ (fun x ↦ G (a, x)) ^ 2 ≤ E.indicator density a := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi, hweights]
      with a ha hweight
    by_cases haE : a ∈ E
    · obtain ⟨hlog, hg₀, hg₁, hgS, hβB, hβ₀B⟩ := hcoeff a haE ha
      obtain ⟨ext, extDot, hp, hpDot, hGrad⟩ := hsymbol a haE ha
      obtain ⟨hW, hWt, hU⟩ := hweight haE
      have ha' : 0 ≤ a := ha₀.trans (show a₀ < a from ha).le
      have hHa := hsmall a ha'
      have hHlt := hHa.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))
      have hL : 0 ≤ Real.log (H a)⁻¹ := by
        rw [Real.log_inv]
        exact (neg_pos.mpr (Real.log_neg (hHp a) hHlt)).le
      have hN : N a = i + 1 := (level_ramp_stage_weights ht hgap hstart haE.1 haE.2 γ δ).1
      have hJ : J a = Finset.Icc 1 (i + 1) := congrArg (Finset.Icc 1) hN
      have hactive : sourceActiveLevels (fun l ↦ A l - Real.sqrt (A l)) hstart a =
          Finset.range (i + 1) := by
        rw [sourceActiveLevels_eq_range hstart (monotone_smoothStageStart ht hgap)]
        exact congrArg Finset.range hN
      have hcap (l : ℕ) : Δ a l ≤ Real.log (H a)⁻¹ / 32 :=
        (smoothStageIncrement_bounds (ht (l - 1)) (zero_le_one.trans (hA (l - 1))) hh
          (hh₁.trans (Real.exp_le_one_iff.mpr (by norm_num))) hδ ha').2.2
      have hF₀ : γ * a ≤ F a := by
        unfold F smoothLevel
        exact le_add_of_nonneg_right (mul_nonneg (div_nonneg hδ (by norm_num))
          (Finset.sum_nonneg fun l _ ↦ levelActivation_nonneg (ht l) _))
      let β := fun k x ↦ B k (a, x)
      let β₀ := fun x ↦ levelRampZerothCoefficient B b (a, x)
      have hβ (k : Fin 3) : Measurable (β k) :=
        ((hB k).continuous.comp (continuous_const.prodMk continuous_id)).measurable
      have hβ₀ : Measurable β₀ := by
        unfold β₀ levelRampZerothCoefficient
        exact (continuous_const.add (continuous_finsetSum _ fun k _ ↦
          (((hB k).continuous_fderiv (by simp)).comp
            (continuous_const.prodMk continuous_id) |>.clm_apply continuous_const).div_const _)).measurable
      obtain ⟨hWm, _, hW₁, _, hW₂, _⟩ := rampFourier_slice hw hwc a
      obtain ⟨hdt, hdts⟩ := physicalLevelTimeDerivative_test hw
      obtain ⟨hWtm, hWt₁, _, hWt₂, _, _⟩ :=
        rampFourier_slice hdt (hwc.of_isClosed_subset (isClosed_tsupport _) hdts) a
      have hplus (ξ : Space) : annularTailPlus (J a) K' (Δ a) (γ * a) Cb (H a) ξ =
          annularTailPlus (sourceActiveLevels (fun l ↦ A l - Real.sqrt (A l)) hstart a)
            K (fun l ↦ smoothStageIncrement A t δ l a) (γ * a) Cb (H a) ξ := by
        simp only [hJ, hactive, K', Δ, annularTailPlus, thresholdWeightPlus]
        rw [thresholdWeight_ramp_reindex (i + 1) K (fun l ↦ smoothStageIncrement A t δ l a)]
      have hvel (ξ : Space) : annularTailVelocity (J a) K' (Δ a) (γ * a) Cb (H a) ξ =
          annularTailVelocity (sourceActiveLevels (fun l ↦ A l - Real.sqrt (A l)) hstart a)
            K (fun l ↦ smoothStageIncrement A t δ l a) (γ * a) Cb (H a) ξ := by
        simp only [annularTailVelocity, hplus]
      have hXeq : X a = annularTailX
          (sourceActiveLevels (fun l ↦ A l - Real.sqrt (A l)) hstart a)
            K (fun l ↦ smoothStageIncrement A t δ l a) (γ * a) Cb (H a) (W a) (Wt a) := by
        simp only [X, annularTailX, hplus, hvel]
      have hW' := hW
      have hWt' := hWt
      simp only [hplus] at hW'
      simp only [hvel] at hWt'
      rw [hJ] at hW hWt hU
      obtain ⟨hl, hloN⟩ := hlower (A := A i) (a := a) (c := c) hR hHs hHp hHa hg hc hEll
        hlo hhi hM hF₀ (fun l _ ↦ hcap l) hp hpDot hGrad hβ hβ₀ hβB hβ₀B
        hWm hWtm hW hWt hU
      have hloN' : Real.exp (-F a) * norm₂
          (levelMidpointRampLowInput r (A i) R a H g lo hi β β₀ (W a) (Wt a)) ≤
          (Clo * M) * H a ^ 3 * (X a + Y a) := by
        simpa only [X, Y, hJ] using hloN
      obtain ⟨hhMem, _, hhiN⟩ := hupper ht hgap hstart hj (hA i) haE.1 haE.2 γ hδ
        (r := r) hHs hHp hHlt hg hEll hlog hg₀ hg₁ hgS hβ hβ₀ hβB hβ₀B hWm hW₁ hWt₁
        hW₂ hWt₂ hW' hWt'
      have hhiN' : (Real.exp (-F a) * norm₂
          (levelMidpointRampHighInput r (A i) R a H g lo hi β β₀ (W a) (Wt a))) ^ 2 ≤
          Chi ^ 2 * (Real.log (H a)⁻¹) ^ (1 / 2 : ℝ) / A i * X a ^ 2 :=
        hXeq.symm ▸ hhiN
      have hsplit := physicalLevelRampCommutator_eq_rampInputs (r := r) (A := A i) (R := R)
        (V := V) (b := b) hHs hHp hg hc hEll hlo hhi hB hw hwc hD hlog hg₀ hg₁ hgS
      change MemLp (Real.exp (-F a) • (fun x ↦
        (physicalLevelRampCommutator r (A i) R H g lo hi B V b w (a, x) : ℂ))) 2 volume ∧
        norm₂ (Real.exp (-F a) • (fun x ↦
          (physicalLevelRampCommutator r (A i) R H g lo hi B V b w (a, x) : ℂ))) ^ 2 ≤ _
      rw [hsplit, indicator_of_mem haE]
      exact ⟨(hl.add hhMem).const_smul _, sq_ramp_input_sum_le hl (Real.exp_pos _).le
        hL (zero_lt_one.trans_le (hA i)) hloN' hhiN'⟩
    · have hout : a ≤ A i - R ∨ A i ≤ a := by
        rcases not_and_or.mp haE with hleft | hright
        · exact Or.inl (lt_of_not_ge hleft).le
        · exact Or.inr (lt_of_not_ge hright).le
      have hz : (fun x ↦ G (a, x)) = (0 : Space → ℂ) := by
        funext x
        simp only [G, physicalLevelRampCommutator_eq_zero_of_outside hHs hHp hg hc hEll
          hlo hhi hB hw hwc hRp hout, Complex.ofReal_zero, smul_zero, Pi.zero_apply]
      rw [hz, indicator_of_notMem haE]
      exact ⟨MemLp.zero, by simp⟩
  obtain ⟨hm, hn⟩ := low_output_sq_norm_le_integral hG hden hslice
  exact ⟨hm, hn.trans_eq (integral_indicator hEc.measurableSet)⟩

end NLW
