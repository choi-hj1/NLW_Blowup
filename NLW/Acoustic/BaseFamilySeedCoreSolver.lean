module

public import NLW.Acoustic.SeedJoinedTrialIteration
public import NLW.Acoustic.SeedContraction
public import NLW.Acoustic.SeedChirpEstimate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The contraction of the seed with one linear solve per trial field

The contraction in the proof of Proposition 6.1. The equation is quasilinear, and the linear inverse
controls one derivative while the trial perturbation has order two. Hence the perturbation composed
with a fixed inverse is not bounded in the high norm. The paper solves the linear problem anew for
every trial field. The high norm is used only for the invariance of the ball. The contraction is
measured in the low norm, with sources in the low source norm `𝒴₀*`, and the damping dependence in
an intermediate norm.

All norms of the trial ball are suprema over the localized weights. One
reference index is assumed to give an isometric control of the slots relative
to the measure `μ` (`ref_norm`). Nothing here says that `μ` is normalized or
that the reference norm is polynomially comparable with the localized ones.
Such a comparison belongs to a theorem about concrete weights.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped Topology

namespace NLW

variable {S I Lo M G Gm Q : Type*} [Fintype S] {X : S → Type*} {E : S → Type*}
  [∀ i, MeasurableSpace (X i)] [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] {μ : (i : S) → Measure (X i)}
  {ν : I → (i : S) → Measure (X i)}
  [NormedAddCommGroup Lo] [NormedSpace ℝ Lo] [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup Gm] [NormedSpace ℝ Gm]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q]

local notation "Slots" => SeedJoinedSlots E μ

/-- The localized norm of one center is continuous in the slots. -/
theorem continuous_seedJoinedCenterNorm
    (weight : (i : I) → (j : S) → Lp (E j) 2 (μ j) →L[ℝ] Lp (E j) 2 (ν i j)) (i : I) :
    Continuous (seedJoinedCenterNorm weight i) :=
  continuous_finsetSum _ fun j _ ↦ ((weight i j).continuous.comp
    (PiLp.proj (𝕜 := ℝ) 2 _ j).continuous).norm

/-- The contraction in the proof of Proposition 6.1: slots of the closed subspace `core` in the
closed high-order ball, for the localized norms of all centers. For the seed, `core` is the closure
of the jets of smooth fields with the inner boundary condition. -/
@[expose] def seedCoreBall {S I : Type*} [Fintype S] {X : S → Type*}
    [∀ i, MeasurableSpace (X i)] (E : S → Type*) [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] (μ : (i : S) → Measure (X i))
    {ν : I → (i : S) → Measure (X i)} (core : Submodule ℝ (SeedJoinedSlots E μ))
    (weight : (i : I) → (j : S) → Lp (E j) 2 (μ j) →L[ℝ] Lp (E j) 2 (ν i j)) (radius : ℝ) :
    Set (SeedJoinedSlots E μ) :=
  {u | u ∈ core ∧ ∀ i, seedJoinedCenterNorm weight i u ≤ radius}

/-- The contraction in the proof of Proposition 6.1: the linear theory of Proposition 5.3(i) applied
at each trial field. The space `G` carries the high source norm, `Q` the low source norm and `Gm` an
intermediate source norm. `frozen + trial v` is the trial operator at `v`, and `damping v` is its
change with the damping. The high and the low bound are those of (5.12), and the pointwise Lipschitz
bound is that of Lemma 6.2. The low and the intermediate estimates are used only for fields in the
closure of the smooth core. The intermediate estimate is the linear bound at a lower order and for
the weight one: the coefficient difference applied to a field of the ball is small in that norm,
because the ball bounds the high derivatives of the field pointwise. -/
structure SeedCoreSolver {S I : Type*} [Fintype S] {X : S → Type*}
    [∀ i, MeasurableSpace (X i)] (E : S → Type*) [∀ i, NormedAddCommGroup (E i)]
    [∀ i, InnerProductSpace ℝ (E i)] (μ : (i : S) → Measure (X i))
    (ν : I → (i : S) → Measure (X i)) (core : Submodule ℝ (SeedJoinedSlots E μ))
    (Lo M G Gm Q : Type*)
    [NormedAddCommGroup Lo] [NormedSpace ℝ Lo] [NormedAddCommGroup M] [NormedSpace ℝ M]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup Gm] [NormedSpace ℝ Gm]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] where
  core_closed : IsClosed (core : Set (SeedJoinedSlots E μ))
  weight : (i : I) → (j : S) → Lp (E j) 2 (μ j) →L[ℝ] Lp (E j) 2 (ν i j)
  ref : I
  ref_norm : ∀ j (v : Lp (E j) 2 (μ j)), ‖weight ref j v‖ = ‖v‖
  radius : ℝ
  radius_pos : 0 < radius
  forget : SeedJoinedSlots E μ →L[ℝ] Lo
  lowNorm : Lo → ℝ
  comparison : ℝ
  norm_le_lowNorm : ∀ z, ‖z‖ ≤ lowNorm z
  lowNorm_le_norm : ∀ z, lowNorm z ≤ comparison * ‖z‖
  forget_injective : ∀ u ∈ core, forget u = 0 → u = 0
  frozen : SeedJoinedSlots E μ →L[ℝ] Q
  trial : SeedJoinedSlots E μ → SeedJoinedSlots E μ →L[ℝ] Q
  damping : SeedJoinedSlots E μ → SeedJoinedSlots E μ →L[ℝ] Q
  inject : G →L[ℝ] Q
  source : G
  chirp : G
  solve : ℝ → SeedJoinedSlots E μ → G → SeedJoinedSlots E μ
  cap : ℝ
  high : ℝ
  low : ℝ
  trialLip : ℝ
  dampingLip : ℝ
  cap_pos : 0 < cap
  high_nonneg : 0 ≤ high
  low_nonneg : 0 ≤ low
  source_small : high * ‖source‖ ≤ radius / 2
  trial_small : low * trialLip ≤ 1 / 4
  solve_eq : ∀ δ ∈ Icc 0 cap, ∀ v ∈ seedCoreBall E μ core weight radius, ∀ y,
    (frozen + trial v + δ • damping v) (solve δ v y) = inject y
  solve_mem : ∀ δ ∈ Icc 0 cap, ∀ v ∈ seedCoreBall E μ core weight radius, ∀ y,
    solve δ v y ∈ core
  solve_high : ∀ δ ∈ Icc 0 cap, ∀ v ∈ seedCoreBall E μ core weight radius, ∀ y i,
    seedJoinedCenterNorm weight i (solve δ v y) ≤ high * ‖y‖
  low_estimate : ∀ δ ∈ Icc 0 cap, ∀ v ∈ seedCoreBall E μ core weight radius,
    ∀ u ∈ core,
      lowNorm (forget u) ≤ low * ‖(frozen + trial v + δ • damping v) u‖
  trial_lipschitz : ∀ v ∈ seedCoreBall E μ core weight radius,
    ∀ w ∈ seedCoreBall E μ core weight radius,
    ∀ u ∈ seedCoreBall E μ core weight radius,
      ‖(trial w - trial v) u‖ ≤ trialLip * lowNorm (forget (v - w))
  damping_lipschitz : ∀ v ∈ seedCoreBall E μ core weight radius,
    ∀ w ∈ seedCoreBall E μ core weight radius,
    ∀ u ∈ seedCoreBall E μ core weight radius,
      ‖(damping w - damping v) u‖ ≤ dampingLip * lowNorm (forget (v - w))
  mid : SeedJoinedSlots E μ →L[ℝ] M
  injectMid : Gm →L[ℝ] Q
  midGain : ℝ
  midLip : ℝ
  midBound : ℝ
  midGain_nonneg : 0 ≤ midGain
  midBound_nonneg : 0 ≤ midBound
  mid_small : midGain * midLip ≤ 1 / 2
  mid_estimate : ∀ δ ∈ Icc 0 cap, ∀ v ∈ seedCoreBall E μ core weight radius,
    ∀ u ∈ core, ∀ y,
      (frozen + trial v + δ • damping v) u = injectMid y → ‖mid u‖ ≤ midGain * ‖y‖
  trial_mid : ∀ v ∈ seedCoreBall E μ core weight radius,
    ∀ w ∈ seedCoreBall E μ core weight radius,
    ∀ u ∈ seedCoreBall E μ core weight radius,
      ∃ y, (trial w - trial v) u = injectMid y ∧ ‖y‖ ≤ midLip * ‖mid (v - w)‖
  chirp_mid : ∀ v ∈ seedCoreBall E μ core weight radius, ∀ u ∈ seedCoreBall E μ core weight radius,
    ∃ y, inject chirp - damping v u = injectMid y ∧ ‖y‖ ≤ midBound

namespace SeedCoreSolver

/-- The trial ball of the solver. -/
@[expose] def ball {core : Submodule ℝ (SeedJoinedSlots E μ)}
    (f : SeedCoreSolver E μ ν core Lo M G Gm Q) : Set Slots :=
  seedCoreBall E μ core f.weight f.radius

/-- The trial operator at the field `v` and damping `δ`. -/
@[expose] def operator {core : Submodule ℝ (SeedJoinedSlots E μ)}
    (f : SeedCoreSolver E μ ν core Lo M G Gm Q) (δ : ℝ) (v : Slots) :
    Slots →L[ℝ] Q :=
  f.frozen + f.trial v + δ • f.damping v

/-- The image of the trial ball in the low space is complete (Section 6.1): high-order bounds pass
to weak limits. -/
theorem isComplete_image_ball [∀ i, CompleteSpace (E i)] [CompleteSpace Lo]
    {core : Submodule ℝ (SeedJoinedSlots E μ)}
    (f : SeedCoreSolver E μ ν core Lo M G Gm Q) :
    IsComplete (f.forget '' f.ball) := by
  have hsets : f.ball = (core : Set Slots) ∩
      ⋂ i, {u | seedJoinedCenterNorm f.weight i u ≤ f.radius} := by
    ext u
    simp only [ball, seedCoreBall, mem_ofPred_eq, mem_inter_iff, SetLike.mem_coe, mem_iInter]
  refine isComplete_image_of_bounded_closed_convex f.forget ?_ ?_ ?_
  · refine (isBounded_closedBall (x := (0 : Slots)) (r := f.radius)).subset fun u hu ↦ ?_
    exact mem_closedBall_zero_iff.mpr
      ((norm_le_seedJoinedCenterNorm_of_ref f.weight f.ref f.ref_norm u).trans (hu.2 f.ref))
  · rw [hsets]
    refine IsClosed.inter ?_ (isClosed_iInter fun i ↦
      isClosed_le (continuous_seedJoinedCenterNorm f.weight i) continuous_const)
    exact f.core_closed
  · rw [hsets]
    exact core.convex.inter
      (convex_iInter fun i ↦ convex_seedJoinedCenterNorm_le f.weight i f.radius)

/-- The contraction in the proof of Proposition 6.1. For all small damping the solver has a fixed
point in the trial ball. It solves the equation with its own coefficients, and its distance to the
undamped fixed point in the intermediate norm is `O(δ)`. -/
theorem exists_fixedPoints [∀ i, CompleteSpace (E i)] [CompleteSpace Lo]
    {core : Submodule ℝ (SeedJoinedSlots E μ)}
    (f : SeedCoreSolver E μ ν core Lo M G Gm Q) :
    ∃ cap > (0 : ℝ), ∃ u : ℝ → Slots, ∃ C ≥ (0 : ℝ),
      (∀ δ ∈ Icc 0 cap, u δ ∈ f.ball ∧
        f.operator δ (u δ) (u δ) = f.inject (f.source + δ • f.chirp)) ∧
      ∀ δ ∈ Icc 0 cap, ‖f.mid (u δ - u 0)‖ ≤ C * δ := by
  obtain ⟨δs, hδs, hslack⟩ := exists_seed_chirp_slack (high := f.high) (source := ‖f.chirp‖)
    (coeff := 0) (gain := f.low) (lip := f.dampingLip) f.radius_pos zero_lt_one
  let cap := min δs f.cap
  have hcap : 0 < cap := lt_min hδs f.cap_pos
  have hzero : (0 : Slots) ∈ f.ball := by
    refine ⟨Submodule.zero_mem _, fun i ↦ ?_⟩
    simp only [seedJoinedCenterNorm, PiLp.zero_apply, map_zero, norm_zero, Finset.sum_const_zero]
    exact f.radius_pos.le
  have hex (δ : ℝ) (hδ : δ ∈ Icc 0 cap) : ∃ u ∈ f.ball,
      f.operator δ u u = f.inject (f.source + δ • f.chirp) := by
    have hδ' : δ ∈ Icc 0 f.cap := ⟨hδ.1, hδ.2.trans (min_le_right _ _)⟩
    obtain ⟨hsrc, -, hdamp⟩ := hslack δ (by
      rw [abs_of_nonneg hδ.1]
      exact hδ.2.trans (min_le_left _ _))
    rw [abs_of_nonneg hδ.1] at hsrc hdamp
    let y := f.source + δ • f.chirp
    let step : Slots → Slots := fun v ↦ f.solve δ v y
    have hy : f.high * ‖y‖ ≤ f.radius := by
      have h := mul_le_mul_of_nonneg_left (norm_add_le f.source (δ • f.chirp)) f.high_nonneg
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ.1] at h
      have h' := f.source_small
      calc
        _ ≤ f.high * (‖f.source‖ + δ * ‖f.chirp‖) := h
        _ = f.high * ‖f.source‖ + f.high * ‖f.chirp‖ * δ := by ring
        _ ≤ f.radius := by linarith only [hsrc, h']
    have hstep : MapsTo step f.ball f.ball := fun v hv ↦
      ⟨f.solve_mem δ hδ' v hv y, fun i ↦ (f.solve_high δ hδ' v hv y i).trans hy⟩
    have hcontract (v : Slots) (hv : v ∈ f.ball) (w : Slots) (hw : w ∈ f.ball) :
        f.lowNorm (f.forget (step v) - f.forget (step w)) ≤
          1 / 2 * f.lowNorm (f.forget v - f.forget w) := by
      have heq : f.operator δ v (step v - step w) =
          (f.trial w - f.trial v) (step w) + δ • (f.damping w - f.damping v) (step w) := by
        have h1 : f.operator δ v (step v) = f.inject y := f.solve_eq δ hδ' v hv y
        have h2 : f.operator δ w (step w) = f.inject y := f.solve_eq δ hδ' w hw y
        rw [map_sub, h1, ← h2]
        simp only [operator, add_apply, sub_apply, smul_apply, smul_sub]
        abel
      let n := f.lowNorm (f.forget (v - w))
      have hn : 0 ≤ n := (norm_nonneg _).trans (f.norm_le_lowNorm _)
      have ht := f.trial_lipschitz v hv w hw (step w) (hstep hw)
      have hd := f.damping_lipschitz v hv w hw (step w) (hstep hw)
      have hl := f.low_estimate δ hδ' v hv (step v - step w)
        (Submodule.sub_mem _ (hstep hv).1 (hstep hw).1)
      change _ ≤ f.low * ‖f.operator δ v (step v - step w)‖ at hl
      have hr : ‖f.operator δ v (step v - step w)‖ ≤ (f.trialLip + δ * f.dampingLip) * n := by
        rw [heq, add_mul]
        refine (norm_add_le _ _).trans (add_le_add ht ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ.1, mul_assoc]
        exact mul_le_mul_of_nonneg_left hd hδ.1
      have hs : f.low * (f.trialLip + δ * f.dampingLip) ≤ 1 / 2 := by
        have h := f.trial_small
        calc
          _ = f.low * f.trialLip + f.low * f.dampingLip * δ := by ring
          _ ≤ 1 / 2 := by linarith only [h, hdamp]
      rw [← map_sub, ← map_sub]
      calc
        _ ≤ f.low * ((f.trialLip + δ * f.dampingLip) * n) :=
          hl.trans (mul_le_mul_of_nonneg_left hr f.low_nonneg)
        _ = f.low * (f.trialLip + δ * f.dampingLip) * n := (mul_assoc _ _ _).symm
        _ ≤ 1 / 2 * n := mul_le_mul_of_nonneg_right hs hn
    obtain ⟨u, hu, -, -, hfix⟩ := exists_fixedPoint_low_of_half_contraction f.forget step 0
      hzero hstep f.isComplete_image_ball f.lowNorm f.comparison f.norm_le_lowNorm
      f.lowNorm_le_norm hcontract
    have he : step u = u := hfix fun a ha b hb hab ↦ sub_eq_zero.mp
      (f.forget_injective _ (Submodule.sub_mem _ ha.1 hb.1) (by rw [map_sub, hab, sub_self]))
    have hs : f.operator δ u (step u) = f.inject y := f.solve_eq δ hδ' u hu y
    rw [he] at hs
    exact ⟨u, hu, hs⟩
  choose! u hu heq using hex
  have h0 : (0 : ℝ) ∈ Icc 0 cap := ⟨le_rfl, hcap.le⟩
  refine ⟨cap, hcap, u, 2 * (f.midGain * f.midBound), by
    have := f.midGain_nonneg
    have := f.midBound_nonneg
    positivity, fun δ hδ ↦ ⟨hu δ hδ, heq δ hδ⟩, fun δ hδ ↦ ?_⟩
  -- The difference equation at the intermediate order.
  have hδ' : δ ∈ Icc 0 f.cap := ⟨hδ.1, hδ.2.trans (min_le_right _ _)⟩
  obtain ⟨y₁, hy₁, hn₁⟩ := f.trial_mid _ (hu δ hδ) _ (hu 0 h0) _ (hu 0 h0)
  obtain ⟨y₂, hy₂, hn₂⟩ := f.chirp_mid _ (hu δ hδ) _ (hu 0 h0)
  have hdiff : f.operator δ (u δ) (u δ - u 0) = f.injectMid (y₁ + δ • y₂) := by
    have h1 := heq δ hδ
    have h2 := heq 0 h0
    simp only [operator, add_apply, zero_smul, add_zero] at h2
    rw [map_sub, h1, map_add, map_smul, map_add, map_smul, ← hy₁, ← hy₂, ← h2]
    simp only [operator, add_apply, sub_apply, smul_apply, smul_sub]
    abel
  have hb := f.mid_estimate δ hδ' _ (hu δ hδ) _ (Submodule.sub_mem _ (hu δ hδ).1 (hu 0 h0).1)
    _ hdiff
  have hy : ‖y₁ + δ • y₂‖ ≤ f.midLip * ‖f.mid (u δ - u 0)‖ + δ * f.midBound := by
    refine (norm_add_le _ _).trans (add_le_add hn₁ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hδ.1]
    exact mul_le_mul_of_nonneg_left hn₂ hδ.1
  have hs := mul_le_mul_of_nonneg_right f.mid_small (norm_nonneg (f.mid (u δ - u 0)))
  have hc := hb.trans (mul_le_mul_of_nonneg_left hy f.midGain_nonneg)
  have hr : f.midGain * (f.midLip * ‖f.mid (u δ - u 0)‖ + δ * f.midBound) =
      f.midGain * f.midLip * ‖f.mid (u δ - u 0)‖ + f.midGain * f.midBound * δ := by ring
  rw [hr] at hc
  linarith only [hc, hs]

end SeedCoreSolver

end NLW
