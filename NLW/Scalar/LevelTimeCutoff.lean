module

public import NLW.Scalar.AdjointPair
public import NLW.Scalar.LevelGlobal
public import NLW.Scalar.WeylBound
public import NLW.Scalar.WeylCompose

import all NLW.Scalar.AdjointPair
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The time ramp in the weighted level estimate

During the transition of the smooth time cutoff the newest stage contributes
zero to the exponent. The high-input estimate uses the Fourier Weyl action
and the saturated velocity multiplier.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

/-- The time cutoff that rises from zero at `A - R` to one at `A`. -/
@[expose] noncomputable def levelRamp (A R a : ℝ) : ℝ :=
  Real.smoothTransition ((a - (A - R)) / R)

/-- The time cutoff is smooth. -/
theorem contDiff_levelRamp (A R : ℝ) : ContDiff ℝ ∞ (levelRamp A R) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const R)

/-- The left plateau of the time cutoff. -/
theorem levelRamp_eq_zero {A R a : ℝ} (hR : 0 < R) (ha : a ≤ A - R) :
    levelRamp A R a = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha) hR.le)

/-- The right plateau of the time cutoff. -/
theorem levelRamp_eq_one {A R a : ℝ} (hR : 0 < R) (ha : A ≤ a) :
    levelRamp A R a = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ hR).2 (by linarith only [ha]))

private theorem deriv_comp_sub_div (f : ℝ → ℝ) (c R a : ℝ)
    (hf : DifferentiableAt ℝ f ((a - c) / R)) :
    deriv (fun x ↦ f ((x - c) / R)) a = deriv f ((a - c) / R) / R := by
  simpa only [Function.comp_def, id_eq, one_div, div_eq_mul_inv, one_mul] using
    (hf.hasDerivAt.comp a (((hasDerivAt_id a).sub_const c).div_const R)).deriv

private theorem contDiff_deriv_smoothTransition : ContDiff ℝ ∞ (deriv Real.smoothTransition) :=
  (contDiff_infty_iff_deriv.mp Real.smoothTransition.contDiff).2

private theorem levelRamp_derivs (A R a : ℝ) :
    deriv (levelRamp A R) a = deriv Real.smoothTransition ((a - (A - R)) / R) / R ∧
    deriv (deriv (levelRamp A R)) a =
      deriv (deriv Real.smoothTransition) ((a - (A - R)) / R) / R ^ 2 := by
  have h₁ (x : ℝ) : deriv (levelRamp A R) x =
      deriv Real.smoothTransition ((x - (A - R)) / R) / R :=
    deriv_comp_sub_div Real.smoothTransition _ _ _
      ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _)
  refine ⟨h₁ a, ?_⟩
  rw [funext h₁, deriv_div_const, deriv_comp_sub_div]
  · rw [div_div, pow_two]
  · exact contDiff_deriv_smoothTransition.differentiable
      (by simp) _

private theorem smoothTransition_derivs_eq_zero {x : ℝ} (hx : x ≤ 0 ∨ 1 ≤ x) :
    deriv Real.smoothTransition x = 0 ∧ deriv (deriv Real.smoothTransition) x = 0 := by
  have hfirst (y : ℝ) (hy : y ≤ 0 ∨ 1 ≤ y) : deriv Real.smoothTransition y = 0 := by
    rcases hy with hy | hy
    · have hmin : IsLocalMin Real.smoothTransition y :=
        Eventually.of_forall fun z ↦
          Real.smoothTransition.zero_of_nonpos hy ▸ Real.smoothTransition.nonneg z
      exact hmin.deriv_eq_zero
    · have hmax : IsLocalMax Real.smoothTransition y :=
        Eventually.of_forall fun z ↦
          Real.smoothTransition.one_of_one_le hy ▸ Real.smoothTransition.le_one z
      exact hmax.deriv_eq_zero
  refine ⟨hfirst x hx, ?_⟩
  have hs :
      HasDerivAt (deriv Real.smoothTransition) (deriv (deriv Real.smoothTransition) x) x :=
    (contDiff_deriv_smoothTransition.differentiable (by simp) x).hasDerivAt
  rcases hx with hx | hx
  · have hu := uniqueDiffOn_Iic (0 : ℝ) x hx
    rw [← hs.hasDerivWithinAt.derivWithin hu]
    exact ((hasDerivAt_const x (0 : ℝ)).hasDerivWithinAt.congr
      (fun y hy ↦ hfirst y (Or.inl hy)) (hfirst x (Or.inl hx))).derivWithin hu
  · have hu := uniqueDiffOn_Ici (1 : ℝ) x hx
    rw [← hs.hasDerivWithinAt.derivWithin hu]
    exact ((hasDerivAt_const x (0 : ℝ)).hasDerivWithinAt.congr
      (fun y hy ↦ hfirst y (Or.inr hy)) (hfirst x (Or.inr hx))).derivWithin hu

/-- Both derivatives vanish outside the open ramp interval, including its endpoints. -/
theorem level_ramp_derivs_eq_zero {A R a : ℝ} (hR : 0 < R)
    (ha : a ≤ A - R ∨ A ≤ a) :
    deriv (levelRamp A R) a = 0 ∧ deriv (deriv (levelRamp A R)) a = 0 := by
  have hx : (a - (A - R)) / R ≤ 0 ∨ 1 ≤ (a - (A - R)) / R := by
    rcases ha with ha | ha
    · exact Or.inl (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha) hR.le)
    · exact Or.inr ((le_div_iff₀ hR).2 (by linarith only [ha]))
  obtain ⟨h₁, h₂⟩ := levelRamp_derivs A R a
  obtain ⟨hz₁, hz₂⟩ := smoothTransition_derivs_eq_zero hx
  rw [h₁, h₂, hz₁, hz₂, zero_div, zero_div]
  exact ⟨rfl, rfl⟩

/-- A nonzero ramp derivative at either order is confined to the transition. -/
theorem level_ramp_mem_Ioo_of_deriv_ne_zero {A R a : ℝ} (hR : 0 < R)
    (ha : deriv (levelRamp A R) a ≠ 0 ∨ deriv (deriv (levelRamp A R)) a ≠ 0) :
    a ∈ Ioo (A - R) A := by
  have hnonzero : ¬ (a ≤ A - R ∨ A ≤ a) := by
    intro hout
    obtain ⟨h₁, h₂⟩ := level_ramp_derivs_eq_zero hR hout
    exact ha.elim (fun h ↦ h h₁) (fun h ↦ h h₂)
  exact ⟨lt_of_not_ge (fun h ↦ hnonzero (Or.inl h)),
    lt_of_not_ge (fun h ↦ hnonzero (Or.inr h))⟩

/-- A universal constant bounds the first and second derivatives by the inverse
width and inverse squared width, respectively. -/
theorem level_ramp_deriv_bounds :
    ∃ M : ℝ, 0 < M ∧ ∀ A R a : ℝ, 0 < R →
      |deriv (levelRamp A R) a| ≤ M / R ∧
      |deriv (deriv (levelRamp A R)) a| ≤ M / R ^ 2 := by
  have hc₁ := contDiff_deriv_smoothTransition
  have hc₂ := (contDiff_infty_iff_deriv.mp hc₁).2
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.bddAbove_image hc₁.continuous.abs.continuousOn
    (K := Icc (0 : ℝ) 1)
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.bddAbove_image hc₂.continuous.abs.continuousOn
    (K := Icc (0 : ℝ) 1)
  let M := max 1 (max M₁ M₂)
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨M, hM, fun A R a hR ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := levelRamp_derivs A R a
  rw [h₁, h₂, abs_div, abs_div, abs_of_pos hR, abs_of_pos (pow_pos hR 2)]
  let x := (a - (A - R)) / R
  change |deriv Real.smoothTransition x| / R ≤ M / R ∧
    |deriv (deriv Real.smoothTransition) x| / R ^ 2 ≤ M / R ^ 2
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact ⟨div_le_div_of_nonneg_right
      ((hM₁ (mem_image_of_mem _ hx)).trans ((le_max_left _ _).trans (le_max_right _ _))) hR.le,
      div_le_div_of_nonneg_right
        ((hM₂ (mem_image_of_mem _ hx)).trans ((le_max_right _ _).trans (le_max_right _ _)))
        (sq_nonneg R)⟩
  · have hx' : x ≤ 0 ∨ 1 ≤ x := by
      by_cases h : 0 ≤ x
      · exact Or.inr (le_of_not_ge fun h' ↦ hx ⟨h, h'⟩)
      · exact Or.inl (le_of_not_ge h)
    obtain ⟨hz₁, hz₂⟩ := smoothTransition_derivs_eq_zero hx'
    rw [hz₁, hz₂, abs_zero, zero_div, zero_div]
    exact ⟨(div_pos hM hR).le, (div_pos hM (pow_pos hR 2)).le⟩

/-- During ramp `i` in zero-based indexing the active count is `i + 1`
and the two neighboring exponents both equal the full exponent. -/
theorem level_ramp_stage_weights {A t : ℕ → ℝ} (ht : ∀ i, 0 < t i)
    (hgap : ∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1)))
    (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    {i : ℕ} {a : ℝ} (ha₁ : A i - Real.sqrt (A i) ≤ a) (ha₂ : a ≤ A i)
    (γ δ : ℝ) :
    delayedLevelCount A hB a = i + 1 ∧
      smoothLevel γ (δ / 32) A t i a = smoothLevelLimit γ (δ / 32) A t a ∧
      smoothLevel γ (δ / 32) A t (i + 1) a = smoothLevelLimit γ (δ / 32) A t a := by
  have hmono := monotone_smoothStageStart ht hgap
  have hset : sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hB a = Finset.range (i + 1) := by
    ext j
    rw [mem_sourceActiveLevels, Finset.mem_range, Nat.lt_succ_iff]
    constructor
    · intro hj
      by_contra! hij
      have hsep := transition_right_add_ten_le_left ht hgap hij
      linarith only [hj, ha₂, hsep, ht i]
    · exact fun hj ↦ (hmono hj).trans ha₁
  have hcount : delayedLevelCount A hB a = i + 1 := by
    rw [delayedLevelCount, hset, Finset.card_range]
  have hfull := smoothLevelLimit_eq_level_of_active_count ht hB hmono γ δ a
  change smoothLevelLimit γ (δ / 32) A t a =
    smoothLevel γ (δ / 32) A t (delayedLevelCount A hB a) a at hfull
  rw [hcount] at hfull
  have heq : smoothLevel γ (δ / 32) A t (i + 1) a = smoothLevel γ (δ / 32) A t i a := by
    rw [smoothLevel_succ, levelActivation_eq_zero (ht i) (sub_nonpos.mpr ha₂), mul_zero, add_zero]
  exact ⟨hcount, heq.symm.trans hfull.symm, hfull.symm⟩

/-- The inverse level weight is at most the actual inverse plus weight at every
frequency during the ramp, for either neighboring level. -/
theorem exp_neg_level_le_inv_thresholdWeightPlus_on_ramp {A t K : ℕ → ℝ}
    (ht : ∀ i, 0 < t i)
    (hgap : ∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1)))
    (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    {i j : ℕ} (hj : j = i ∨ j = i + 1) {a : ℝ}
    (ha₁ : A i - Real.sqrt (A i) ≤ a) (ha₂ : a ≤ A i)
    (γ : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (C H freq : ℝ) :
    Real.exp (-smoothLevel γ (δ / 32) A t j a) ≤
      (thresholdWeightPlus (sourceActiveLevels (fun k ↦ A k - Real.sqrt (A k)) hB a)
        K (fun k ↦ smoothStageIncrement A t δ k a) (γ * a) C H freq)⁻¹ := by
  obtain ⟨_, hprev, hnext⟩ := level_ramp_stage_weights ht hgap hB ha₁ ha₂ γ δ
  have hjfull : smoothLevel γ (δ / 32) A t j a = smoothLevelLimit γ (δ / 32) A t a := by
    rcases hj with rfl | rfl
    · exact hprev
    · exact hnext
  rw [hjfull, ← sourceFullExponent_eq_smoothLevelLimit ht hB, thresholdWeightPlus,
    thresholdWeight, ← Real.exp_neg, Real.exp_le_exp, neg_le_neg_iff, sourceFullExponent]
  exact add_le_add_right (Finset.sum_le_sum_of_subset_of_nonneg
    (fun _ hk ↦ (mem_thresholdLevels.mp hk).1) (fun k _ _ ↦
      show 0 ≤ smoothStageIncrement A t δ k a from
        mul_nonneg (div_nonneg hδ (by norm_num)) (levelActivation_nonneg (ht k) _))) _


local notation "norm₂" => (fun u : Space → ℂ ↦ lpNorm u 2 volume)

private theorem lpNorm_le_of_norm_le {u v : Space → ℂ} (hv : MemLp v 2 volume)
    (h : ∀ ξ, ‖u ξ‖ ≤ ‖v ξ‖) : norm₂ u ≤ norm₂ v := by
  have hn := lpNorm_mono_real hv.norm h
  rwa [lpNorm_norm hv.aestronglyMeasurable] at hn

/-- The high-frequency input projection for the time commutator. It acts on
the field and on the velocity after the time derivative is expanded. -/
@[expose] noncomputable def levelTimeHighInput (H : ℝ) (u : Space → ℂ) : Space → ℂ :=
  {ξ | 1 ≤ H * japaneseBracket ξ}.indicator u

private theorem measurableSet_levelTimeHighInput (H : ℝ) :
    MeasurableSet {ξ : Space | 1 ≤ H * japaneseBracket ξ} :=
  measurableSet_le measurable_const
    (measurable_const.mul (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable)

private theorem lambda_levelTimeHighInput (H : ℝ) (w : Space → ℂ) :
    (fun ξ ↦ japaneseBracket ξ • levelTimeHighInput H w ξ) =
      levelTimeHighInput H (fun ξ ↦ japaneseBracket ξ • w ξ) := by
  funext ξ
  by_cases hξ : ξ ∈ {η : Space | 1 ≤ H * japaneseBracket η}
  · simp only [levelTimeHighInput, indicator_of_mem hξ]
  · simp only [levelTimeHighInput, indicator_of_notMem hξ, smul_zero]

private theorem norm_levelTimeHighInput_le_weighted {H L e : ℝ} {W : Space → ℝ}
    {r : Space → ℝ} {u : Space → ℂ} (hL : 0 < L) (he : 0 ≤ e)
    (hW : ∀ ξ, e ≤ (W ξ)⁻¹) (hr : ∀ ξ, 1 ≤ H * japaneseBracket ξ → r ξ = 1)
    (hu : MemLp (fun ξ ↦ (L ^ (-(1 / 4) : ℝ) * (W ξ)⁻¹ * r ξ) • u ξ) 2 volume) :
    e * norm₂ (levelTimeHighInput H u) ≤
      L ^ (1 / 4 : ℝ) * norm₂ (fun ξ ↦ (L ^ (-(1 / 4) : ℝ) * (W ξ)⁻¹ * r ξ) • u ξ) := by
  have hpow : L ^ (1 / 4 : ℝ) * L ^ (-(1 / 4) : ℝ) = 1 := by
    rw [← Real.rpow_add hL, add_neg_cancel, Real.rpow_zero]
  have hv := hu.const_smul (L ^ (1 / 4 : ℝ))
  have h := lpNorm_le_of_norm_le (u := e • levelTimeHighInput H u) hv (fun ξ ↦ by
    by_cases hξ : ξ ∈ {η : Space | 1 ≤ H * japaneseBracket η}
    · simp only [Pi.smul_apply, levelTimeHighInput, indicator_of_mem hξ,
        hr ξ hξ, mul_one, smul_smul, ← mul_assoc, hpow, one_mul, norm_smul,
        Real.norm_of_nonneg he, Real.norm_of_nonneg (he.trans (hW ξ))]
      exact mul_le_mul_of_nonneg_right (hW ξ) (norm_nonneg _)
    · simp only [Pi.smul_apply, levelTimeHighInput, indicator_of_notMem hξ,
        smul_zero, norm_zero]
      exact norm_nonneg _)
  simpa only [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg he,
    Real.norm_of_nonneg (Real.rpow_nonneg hL.le _)] using h

/-- The Fourier action of the time-cutoff commutator on a field and its velocity.
The amplitude `q` acts as the spatial cutoff. The order-one amplitude `p`
represents the slow derivative of the cutoff plus the drift and shift applied
to the cutoff. The shift measures can include atoms. -/
@[expose] noncomputable def levelTimeCommutator
    (μ ν : Measure Space) (q p : Space → Space → ℂ)
    (A R a : ℝ) (w v : Space → ℂ) : Space → ℂ :=
  (2 * deriv (levelRamp A R) a) • (weylFourierOp μ q v + weylFourierOp ν p w) +
    deriv (deriv (levelRamp A R)) a • weylFourierOp μ q w

/-- The time-cutoff contribution vanishes on either plateau for every input. -/
theorem levelTimeCommutator_eq_zero_of_outside {A R a : ℝ} (hR : 0 < R)
    (ha : a ≤ A - R ∨ A ≤ a) (μ ν : Measure Space) (q p : Space → Space → ℂ)
    (w v : Space → ℂ) : levelTimeCommutator μ ν q p A R a w v = 0 := by
  obtain ⟨h₁, h₂⟩ := level_ramp_derivs_eq_zero hR ha
  simp only [levelTimeCommutator, h₁, h₂, mul_zero, zero_smul, add_zero]

/-- On the ramp, the weighted high-input time commutator costs
`constant * L^(1/4) / sqrt (A i)` times the field-velocity slice norm.
The constant is universal apart from the zeroth shift moment of the cutoff
and the first shift moment of the order-one field operator. The estimate
applies to either neighboring level. -/
theorem weighted_level_time_commutator_bound :
    ∃ M : ℝ, 0 < M ∧
      ∀ {A t K : ℕ → ℝ} (_ht : ∀ i, 0 < t i)
        (_hgap : ∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1)))
        (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
        {i j : ℕ} (_hj : j = i ∨ j = i + 1) (_hA : 1 ≤ A i) {a : ℝ}
        (_ha₁ : A i - Real.sqrt (A i) ≤ a) (_ha₂ : a ≤ A i)
        (γ : ℝ) {δ : ℝ} (_hδ : 0 ≤ δ) (C H : ℝ) {L : ℝ} (_hL : 0 < L)
        {μ ν : Measure Space} {q p : Space → Space → ℂ} {Bq Bp : Space → ℝ}
        (_hq : Measurable (Function.uncurry q)) (_hp : Measurable (Function.uncurry p))
        (_hbq : ∀ᵐ z ∂μ, ∀ ξ, ‖q z ξ‖ ≤ Bq z)
        (_hbp : ∀ᵐ z ∂ν, ∀ ξ, ‖p z ξ‖ ≤ Bp z * japaneseBracket ξ)
        (_hmq : Integrable Bq μ) (_hmp : Integrable (fun z ↦ Bp z * (2 * japaneseBracket z)) ν)
        {D : ℝ} (_hD : 0 ≤ D) (_hdq : (∫ z, Bq z ∂μ) ≤ D)
        (_hdp : (∫ z, Bp z * (2 * japaneseBracket z) ∂ν) ≤ D)
        {w v : Space → ℂ} (_hw : MemLp (fun ξ ↦ japaneseBracket ξ • w ξ) 2 volume)
        (_hv : MemLp v 2 volume),
        let W := fun ξ : Space ↦ thresholdWeightPlus
          (sourceActiveLevels (fun k ↦ A k - Real.sqrt (A k)) hB a)
          K (fun k ↦ smoothStageIncrement A t δ k a) (γ * a) C H (japaneseBracket ξ)
        let u₁ := fun ξ ↦ (L ^ (-(1 / 4) : ℝ) * (W ξ)⁻¹) • (japaneseBracket ξ • w ξ)
        let u₂ := fun ξ ↦ (L ^ (-(1 / 4) : ℝ) * (W ξ)⁻¹ * min 1 (H * japaneseBracket ξ)) • v ξ
        MemLp u₁ 2 volume → MemLp u₂ 2 volume →
        let b := Real.exp (-smoothLevel γ (δ / 32) A t j a) *
          norm₂ (levelTimeCommutator μ ν q p (A i) (Real.sqrt (A i)) a
            (levelTimeHighInput H w) (levelTimeHighInput H v))
        b ≤ (M * D * L ^ (1 / 4 : ℝ) / Real.sqrt (A i)) *
            Real.sqrt (norm₂ u₁ ^ 2 + norm₂ u₂ ^ 2) ∧
          b ^ 2 ≤ (M * D) ^ 2 * L ^ (1 / 2 : ℝ) / A i *
            (norm₂ u₁ ^ 2 + norm₂ u₂ ^ 2) := by
  obtain ⟨M, hM, hderiv⟩ := level_ramp_deriv_bounds
  refine ⟨5 * M, mul_pos (by norm_num) hM, ?_⟩
  intro A t K ht hgap hB i j hj hA a ha₁ ha₂ γ δ hδ C H L hL μ ν q p Bq Bp hq hp hbq hbp
    hmq hmp D hD hdq hdp w v hw hv W u₁ u₂ hu₁ hu₂ b
  let R := Real.sqrt (A i)
  let θ := levelRamp (A i) R
  let e := Real.exp (-smoothLevel γ (δ / 32) A t j a)
  let X := Real.sqrt (norm₂ u₁ ^ 2 + norm₂ u₂ ^ 2)
  let wh := levelTimeHighInput H w
  let vh := levelTimeHighInput H v
  let lambdaWh := fun ξ ↦ japaneseBracket ξ • wh ξ
  have hR : 0 < R := Real.sqrt_pos.mpr (zero_lt_one.trans_le hA)
  have hR₁ : 1 ≤ R := Real.one_le_sqrt.mpr hA
  have he : 0 ≤ e := (Real.exp_pos _).le
  have hW (ξ : Space) : e ≤ (W ξ)⁻¹ :=
    exp_neg_level_le_inv_thresholdWeightPlus_on_ramp ht hgap hB hj ha₁ ha₂ γ hδ C H _
  have hmemLambda : MemLp lambdaWh 2 volume := by
    dsimp only [lambdaWh, wh]
    rw [lambda_levelTimeHighInput]
    exact hw.indicator (measurableSet_levelTimeHighInput H).nullMeasurableSet
  have hmemw : MemLp wh 2 volume := hmemLambda.of_le
    (((lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.inv.aestronglyMeasurable
      (μ := volume)).smul hmemLambda.aestronglyMeasurable |>.congr
      (ae_of_all _ fun ξ ↦ inv_smul_smul₀ (japaneseBracket_pos ξ).ne' (wh ξ)))
    (ae_of_all _ fun ξ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (japaneseBracket_pos ξ).le]
      exact le_mul_of_one_le_left (norm_nonneg _) (one_le_japaneseBracket ξ))
  have hmemv : MemLp vh 2 volume := hv.indicator (measurableSet_levelTimeHighInput H).nullMeasurableSet
  have hsmallw : norm₂ wh ≤ norm₂ lambdaWh := lpNorm_le_of_norm_le hmemLambda fun ξ ↦ by
    rw [norm_smul, Real.norm_of_nonneg (japaneseBracket_pos ξ).le]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_japaneseBracket ξ)
  have hinputw : e * norm₂ lambdaWh ≤ L ^ (1 / 4 : ℝ) * norm₂ u₁ := by
    rw [show lambdaWh = levelTimeHighInput H (fun ξ ↦ japaneseBracket ξ • w ξ) from
      lambda_levelTimeHighInput H w]
    simpa only [mul_one] using norm_levelTimeHighInput_le_weighted (r := fun _ ↦ 1)
      hL he hW (fun _ _ ↦ rfl) (by simpa only [mul_one] using hu₁)
  have hinputv : e * norm₂ vh ≤ L ^ (1 / 4 : ℝ) * norm₂ u₂ :=
    norm_levelTimeHighInput_le_weighted hL he hW
      (fun _ hξ ↦ min_eq_left hξ) hu₂
  have hX₁ : norm₂ u₁ ≤ X := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  have hX₂ : norm₂ u₂ ≤ X := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
  have hzero {u : Space → ℂ} (hu : MemLp u 2 volume) :
      MemLp (weylFourierOp μ q u) 2 volume ∧ norm₂ (weylFourierOp μ q u) ≤ D * norm₂ u := by
    have hz := memLp_weylShiftIntegral (μ := μ) (A := Bq) (v := u) 0 0 hq
    have h := hz (by simpa only [Real.rpow_zero, mul_one] using hbq)
      (by simpa only [sub_self, abs_zero, add_zero, Real.rpow_zero, mul_one] using hmq)
      (by simpa only [Real.rpow_zero, one_smul] using hu)
    obtain ⟨_, hm, hn⟩ := h
    simp only [sub_self, abs_zero, add_zero, Real.rpow_zero, one_smul, mul_one] at hm hn
    exact ⟨hm, hn.trans (mul_le_mul_of_nonneg_right hdq lpNorm_nonneg)⟩
  obtain ⟨hqvm, hqvn⟩ := hzero hmemv
  obtain ⟨_, hqwn⟩ := hzero hmemw
  have hp₁ := memLp_weylShiftIntegral (μ := ν) (A := Bp) (v := wh) 1 1 hp
  obtain ⟨_, hpwm, hpwn⟩ := hp₁ (by simpa only [Real.rpow_one] using hbp)
    (by simpa only [sub_self, abs_zero, abs_one, zero_add, Real.rpow_one] using hmp)
    (by simpa only [Real.rpow_one] using hmemLambda)
  simp only [sub_self, abs_zero, abs_one, zero_add, Real.rpow_zero, Real.rpow_one, one_smul]
    at hpwm hpwn
  have hpwnD : norm₂ (weylFourierOp ν p wh) ≤ D * norm₂ lambdaWh :=
    hpwn.trans (mul_le_mul_of_nonneg_right hdp lpNorm_nonneg)
  have hQv : e * norm₂ (weylFourierOp μ q vh) ≤ D * (L ^ (1 / 4 : ℝ) * X) := by
    calc
      _ ≤ e * (D * norm₂ vh) := mul_le_mul_of_nonneg_left hqvn he
      _ = D * (e * norm₂ vh) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hinputv.trans
        (mul_le_mul_of_nonneg_left hX₂ (Real.rpow_nonneg hL.le _))) hD
  have hfield {z : ℝ} (hz : z ≤ D * norm₂ lambdaWh) :
      e * z ≤ D * (L ^ (1 / 4 : ℝ) * X) := by
    calc
      _ ≤ e * (D * norm₂ lambdaWh) := mul_le_mul_of_nonneg_left hz he
      _ = D * (e * norm₂ lambdaWh) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hinputw.trans
        (mul_le_mul_of_nonneg_left hX₁ (Real.rpow_nonneg hL.le _))) hD
  have hQw := hfield (hqwn.trans (mul_le_mul_of_nonneg_left hsmallw hD))
  have hPw := hfield hpwnD
  have hsum : e * norm₂ (weylFourierOp μ q vh + weylFourierOp ν p wh) ≤
      2 * (D * (L ^ (1 / 4 : ℝ) * X)) := by
    calc
      _ ≤ e * (norm₂ (weylFourierOp μ q vh) + norm₂ (weylFourierOp ν p wh)) :=
        mul_le_mul_of_nonneg_left (lpNorm_add_le hqvm (by norm_num)) he
      _ ≤ _ := by rw [mul_add, two_mul]; exact add_le_add hQv hPw
  obtain ⟨h₁, h₂⟩ := hderiv (A i) R a hR
  have h₂' : |deriv (deriv θ) a| ≤ M / R :=
    h₂.trans (div_le_div_of_nonneg_left hM.le hR
      (by simpa only [pow_two, one_mul] using mul_le_mul_of_nonneg_right hR₁ hR.le))
  have htwice : |2 * deriv θ a| ≤ 2 * (M / R) := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left h₁ (by norm_num)
  have hnorm : b ≤ (5 * M * D * L ^ (1 / 4 : ℝ) / R) * X := by
    change e * norm₂ (levelTimeCommutator μ ν q p (A i) R a wh vh) ≤ _
    unfold levelTimeCommutator
    calc
      _ ≤ e * (norm₂ ((2 * deriv θ a) •
              (weylFourierOp μ q vh + weylFourierOp ν p wh)) +
            norm₂ (deriv (deriv θ) a • weylFourierOp μ q wh)) :=
        mul_le_mul_of_nonneg_left
          (lpNorm_add_le ((hqvm.add hpwm).const_smul _) (by norm_num)) he
      _ = |2 * deriv θ a| * (e * norm₂ (weylFourierOp μ q vh + weylFourierOp ν p wh)) +
            |deriv (deriv θ) a| * (e * norm₂ (weylFourierOp μ q wh)) := by
        simp only [lpNorm_const_smul, coe_nnNorm, Real.norm_eq_abs]
        ring
      _ ≤ (2 * (M / R)) * (2 * (D * (L ^ (1 / 4 : ℝ) * X))) +
            (M / R) * (D * (L ^ (1 / 4 : ℝ) * X)) :=
        add_le_add
          (mul_le_mul htwice hsum (mul_nonneg he lpNorm_nonneg)
            (mul_nonneg (by norm_num) (div_nonneg hM.le hR.le)))
          (mul_le_mul h₂' hQw (mul_nonneg he lpNorm_nonneg) (div_nonneg hM.le hR.le))
      _ = _ := by ring
  refine ⟨hnorm, ?_⟩
  have hb : 0 ≤ b := mul_nonneg he lpNorm_nonneg
  have hs := pow_le_pow_left₀ hb hnorm 2
  have hpow : (L ^ (1 / 4 : ℝ)) ^ 2 = L ^ (1 / 2 : ℝ) := by
    rw [pow_two, ← Real.rpow_add hL]
    norm_num
  calc
    b ^ 2 ≤ ((5 * M * D * L ^ (1 / 4 : ℝ) / R) * X) ^ 2 := hs
    _ = _ := by
      rw [mul_pow, div_pow, mul_pow, hpow,
        show R ^ 2 = A i from Real.sq_sqrt (zero_lt_one.trans_le hA).le,
        show X ^ 2 = _ from Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]


section Physical

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem fderiv_time_smul_apply {s : ℝ → ℝ} {u : ScalarCoordinates n → E}
    {x : ScalarCoordinates n} (hs : DifferentiableAt ℝ s x.1)
    (hu : DifferentiableAt ℝ u x) (d : ScalarCoordinates n) :
    fderiv ℝ (fun y ↦ s y.1 • u y) x d =
      (deriv s x.1 * d.1) • u x + s x.1 • fderiv ℝ u x d := by
  have htime : HasFDerivAt (fun y : ScalarCoordinates n ↦ s y.1)
      (ContinuousLinearMap.toSpanSingleton ℝ (deriv s x.1) ∘L
        ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)) x :=
    hs.hasDerivAt.hasFDerivAt.comp x
      (ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)).hasFDerivAt
  change fderiv ℝ ((fun y : ScalarCoordinates n ↦ s y.1) • u) x d = _
  rw [(htime.smul hu.hasFDerivAt).fderiv]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.toSpanSingleton_apply,
    smul_eq_mul, add_comm, mul_comm]

/-- Multiplication by a function of time produces a single extra term in the
transport product rule. In particular the spatial divergence correction
produces no time derivative of the multiplier. -/
theorem scalarTransport_time_smul {B : Fin n → ScalarCoordinates n → ℝ}
    {s : ℝ → ℝ} {u : ScalarCoordinates n → E} {x : ScalarCoordinates n}
    (hB : ∀ i, DifferentiableAt ℝ (B i) x) (hs : DifferentiableAt ℝ s x.1)
    (hu : DifferentiableAt ℝ u x) :
    scalarTransport B (fun y ↦ s y.1 • u y) x =
      s x.1 • scalarTransport B u x + deriv s x.1 • u x := by
  have hsu : DifferentiableAt ℝ (fun y ↦ s y.1 • u y) x :=
    (hs.comp x differentiableAt_fst).smul hu
  rw [scalarTransport_apply hB hsu, scalarTransport_apply hB hu]
  simp only [fderiv_time_smul_apply hs hu, scalarSpatialDirection, mul_one, mul_zero,
    zero_smul, zero_add, smul_add, ← Finset.smul_sum, smul_comm (B _ x) (s x.1)]
  rw [smul_comm (((∑ i, fderiv ℝ (B i) x (0, Pi.single i 1)) / 2)) (s x.1)]
  abel

private theorem scalarTransport_add_at {B : Fin n → ScalarCoordinates n → ℝ}
    {u v : ScalarCoordinates n → E} {x : ScalarCoordinates n}
    (hB : ∀ i, DifferentiableAt ℝ (B i) x)
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    scalarTransport B (fun y ↦ u y + v y) x = scalarTransport B u x + scalarTransport B v x := by
  change scalarTransport B (u + v) x = _
  rw [scalarTransport_apply hB (hu.add hv), scalarTransport_apply hB hu,
    scalarTransport_apply hB hv, (hu.hasFDerivAt.add hv.hasFDerivAt).fderiv]
  simp only [add_apply, Pi.add_apply, smul_add, Finset.sum_add_distrib]
  abel

private theorem differentiable_scalarTransport {B : Fin n → ScalarCoordinates n → ℝ}
    {u : ScalarCoordinates n → E} (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hu : ContDiff ℝ ∞ u) :
    Differentiable ℝ (scalarTransport B u) := by
  have hdir {f : ScalarCoordinates n → E} (hf : ContDiff ℝ ∞ f)
      (d : ScalarCoordinates n) : Differentiable ℝ (fun x ↦ fderiv ℝ f x d) := by
    have hd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
    exact (hd.clm_apply (contDiff_const (c := d))).differentiable (by simp)
  unfold scalarTransport scalarSkewDirection
  exact (hdir hu _).add (Differentiable.sum fun i _ ↦
    (((hB i).differentiable (by simp)).smul (hdir hu _)
      |>.add (hdir ((hB i).smul hu) _)).const_smul _)

/-- The square of the shifted transport contributes the two time-ramp terms
to the scalar commutator. The argument `u` can be the spatially cutoff field. -/
theorem scalarTransport_shift_sq_time_commutator {B : Fin n → ScalarCoordinates n → ℝ}
    {c : ScalarCoordinates n → ℝ} {u : ScalarCoordinates n → E} {s : ℝ → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hc : ContDiff ℝ ∞ c)
    (hu : ContDiff ℝ ∞ u) (hs : ContDiff ℝ ∞ s) (x : ScalarCoordinates n) :
    let T := fun f : ScalarCoordinates n → E ↦ fun y ↦ scalarTransport B f y + c y • f y
    T (T (fun y ↦ s y.1 • u y)) x - s x.1 • T (T u) x =
      (2 * deriv s x.1) • T u x + deriv (deriv s) x.1 • u x := by
  intro T
  have hBd (y : ScalarCoordinates n) (i : Fin n) :=
    (hB i).differentiable (by simp) y
  have hmul {f : ScalarCoordinates n → E} {r : ℝ → ℝ} {y : ScalarCoordinates n}
      (hr : DifferentiableAt ℝ r y.1) (hf : DifferentiableAt ℝ f y) :
      T (fun z ↦ r z.1 • f z) y = r y.1 • T f y + deriv r y.1 • f y := by
    change scalarTransport B (fun z ↦ r z.1 • f z) y + c y • (r y.1 • f y) = _
    rw [scalarTransport_time_smul (hBd y) hr hf]
    change _ = r y.1 • (scalarTransport B f y + c y • f y) + deriv r y.1 • f y
    rw [smul_add, smul_comm (c y) (r y.1)]
    abel
  have hadd {f g : ScalarCoordinates n → E}
      (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
      T (fun y ↦ f y + g y) x = T f x + T g x := by
    change scalarTransport B (fun y ↦ f y + g y) x + c x • (f x + g x) = _
    rw [scalarTransport_add_at (hBd x) hf hg, smul_add]
    change _ = (scalarTransport B f x + c x • f x) + (scalarTransport B g x + c x • g x)
    abel
  have hud := hu.differentiable (by simp)
  have hsd := hs.differentiable (by simp)
  have hsd' := (contDiff_infty_iff_deriv.mp hs).2.differentiable (by simp)
  have hTu : Differentiable ℝ (T u) :=
    (differentiable_scalarTransport hB hu).add ((hc.differentiable (by simp)).smul hud)
  have hpt : T (fun y ↦ s y.1 • u y) =
      fun y ↦ s y.1 • T u y + deriv s y.1 • u y :=
    funext fun y ↦ hmul (hsd y.1) (hud y)
  have hfirst : DifferentiableAt ℝ (fun y : ScalarCoordinates n ↦ s y.1 • T u y) x :=
    (hsd x.1 |>.comp x differentiableAt_fst).smul (hTu x)
  have hsecond : DifferentiableAt ℝ (fun y : ScalarCoordinates n ↦ deriv s y.1 • u y) x :=
    (hsd' x.1 |>.comp x differentiableAt_fst).smul (hud x)
  rw [hpt, hadd hfirst hsecond,
    hmul (hsd x.1) (hTu x), hmul (hsd' x.1) (hud x), two_mul, add_smul]
  abel

/-- The divergence-form spatial operator commutes with time multiplication. -/
theorem scalarDivergenceOperator_time_smul {g : Fin n → Fin n → ScalarCoordinates n → ℝ}
    {u : ScalarCoordinates n → E} {s : ℝ → ℝ}
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hu : ContDiff ℝ ∞ u) (hs : ContDiff ℝ ∞ s)
    (x : ScalarCoordinates n) :
    scalarDivergenceOperator g (fun y ↦ s y.1 • u y) x =
      s x.1 • scalarDivergenceOperator g u x := by
  have hspatial {f : ScalarCoordinates n → E} {y : ScalarCoordinates n}
      (hf : DifferentiableAt ℝ f y) (j : Fin n) :
      fderiv ℝ (fun z ↦ s z.1 • f z) y (scalarSpatialDirection j) =
        s y.1 • fderiv ℝ f y (scalarSpatialDirection j) := by
    rw [fderiv_time_smul_apply (hs.differentiable (by simp) _) hf]
    simp only [scalarSpatialDirection, mul_zero, zero_smul, zero_add]
  let flux := fun i : Fin n ↦ ∑ j, g i j • fun y ↦ fderiv ℝ u y (scalarSpatialDirection j)
  have hflux (i : Fin n) : DifferentiableAt ℝ (flux i) x := by
    have hd : ContDiff ℝ ∞ (fderiv ℝ u) := hu.fderiv_right (by simp)
    exact DifferentiableAt.sum fun j _ ↦
      ((hg i j).differentiable (by simp) x).smul
        ((hd.clm_apply (contDiff_const (c := scalarSpatialDirection j))).differentiable (by simp) x)
  have hflux_smul (i : Fin n) :
      (∑ j, g i j • fun y ↦ fderiv ℝ (fun z ↦ s z.1 • u z) y (scalarSpatialDirection j)) =
        fun y ↦ s y.1 • flux i y := by
    funext y
    simp only [flux, Finset.sum_apply, Pi.smul_apply', Finset.smul_sum,
      hspatial (hu.differentiable (by simp) y), smul_comm (g i _ y) (s y.1)]
  simp only [scalarDivergenceOperator, Pi.neg_apply, Finset.sum_apply, hflux_smul,
    hspatial (hflux _), Finset.smul_sum, smul_neg]
  rfl

/-- The full scalar operator with constant shift has the same time commutator
as the squared shifted transport. This applies to a spatially cutoff test
before any split of its input frequencies. -/
theorem scalarShiftedOperator_time_commutator {B : Fin n → ScalarCoordinates n → ℝ}
    {g : Fin n → Fin n → ScalarCoordinates n → ℝ} {V : ScalarCoordinates n → ℝ}
    (c : ℝ) {u : ScalarCoordinates n → E} {s : ℝ → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hu : ContDiff ℝ ∞ u) (hs : ContDiff ℝ ∞ s) (x : ScalarCoordinates n) :
    scalarShiftedOperator B g V c (fun y ↦ s y.1 • u y) x -
      s x.1 • scalarShiftedOperator B g V c u x =
        (2 * deriv s x.1) • (scalarTransport B u x + c • u x) +
          deriv (deriv s) x.1 • u x := by
  let T := fun f : ScalarCoordinates n → E ↦ scalarTransport B f + c • f
  have h := scalarTransport_shift_sq_time_commutator (c := fun _ ↦ c)
    hB contDiff_const hu hs x
  change T (T (fun y ↦ s y.1 • u y)) x - s x.1 • T (T u) x =
    (2 * deriv s x.1) • (scalarTransport B u x + c • u x) +
      deriv (deriv s) x.1 • u x at h
  change (T (T (fun y ↦ s y.1 • u y)) x +
      scalarDivergenceOperator g (fun y ↦ s y.1 • u y) x + V x • (s x.1 • u x)) -
    s x.1 • (T (T u) x + scalarDivergenceOperator g u x + V x • u x) = _
  rw [scalarDivergenceOperator_time_smul hg hu hs, smul_comm (V x) (s x.1)]
  simp only [smul_add]
  calc
    _ = T (T (fun y ↦ s y.1 • u y)) x - s x.1 • T (T u) x := by abel
    _ = _ := by simpa only [smul_add] using h

end Physical

end NLW
