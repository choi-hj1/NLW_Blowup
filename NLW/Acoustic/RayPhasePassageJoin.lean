module

public import NLW.Acoustic.OuterDampingJoin
public import NLW.Acoustic.RayPhasePassageSlow

import NLW.Acoustic.RayPhasePassageSelect
import NLW.Acoustic.OuterDampingClose
import all NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.OuterDampingJoin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The continued seeds converge to the exact undamped outer solution

Proposition 6.1 and Corollary 6.4. The argument is that of `DampingSeedFamily.exists_continuedSeed`
in `OuterDampingJoin`, for the damped profiles of
`OuterDampingInterior.exists_rayPhasePassage_profiles`. For this family the undamped continued seed
is the given exact undamped solution at unit directions, and the continued seeds converge to it in
`C²` at unit directions on the closed interval `-1/4 ≤ κ ≤ K`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Cover" => Angles × ℝ × Space
local notation "P" => AcousticPhysicalSectionPoint

variable {α L K ε low₀ cap C : ℝ} {k N : ℕ} {Ω : Angles} {Gb : ℝ → ℝ} {Q : Cover → ℝ}
  {R : ℝ → Slow → ℝ} {J a D : ℝ} {v : OuterDampingUndamped k ε α L J a D Ω}
  {c₀ C₀ A ς : ℝ}

/-- **Continued seeds with the exact undamped solution as the undamped member.** Let `v` be an exact
undamped outer solution which continues the undamped seed in the sense of `OuterDampingContinues`.
Then for all small dampings there are continuations `U δ` of the damped seeds up to the light cone,
as recorded in `DampingContinuedSeed`, with two further properties. Near every point with
`-1/4 ≤ κ < 2K` and unit direction, `U 0` is the graph of `v` at unit directions. As `δ → 0`, the
functions `U δ` converge to the graph of `v` in the sense of `RayPhaseNear`: with two derivatives,
at unit directions, uniformly in the angles and for `-1/4 ≤ κ ≤ K`. A `DampingSeedFamily` is
assumed, with `49 ≤ N` and `N + 134 ≤ k`. -/
theorem DampingSeedFamily.exists_rayPhasePassage_continuedSeed
    (h : DampingSeedFamily α L K ε low₀ cap C k N Ω Gb Q R)
    (hv : OuterDampingContinues v K low₀ c₀ C₀ A ς (dampingSeed α L K ε Gb Q (R 0)))
    (hN : 49 ≤ N) (hk : N + 134 ≤ k) :
    ∃ cap' > (0 : ℝ), cap' ≤ cap ∧ ∃ low, low₀ < low ∧ low < K / 2 ∧ ∃ U : ℝ → P → ℝ,
      DampingContinuedSeed v K low₀ low c₀ C₀ A N cap'
        (fun δ ↦ dampingSeed α L K ε Gb Q (R δ)) U ∧
      (∀ (θ : Angles) (y : UnitSphere), ∀ κ ∈ Ico (-(1 / 4 : ℝ)) (2 * K),
        ∀ᶠ q in 𝓝 ((κ, θ, (y : Space)) : P), ‖q.2.2‖ = 1 → U 0 q = v.graph q) ∧
      ∀ τ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Icc 0 (min δ₀ cap'),
        RayPhaseNear K τ (fun q ↦ U δ (q.2.1, q.1, q.2.2))
          (fun q ↦ v.graph (q.2.1, q.1, q.2.2)) := by
  have hK := h.cut_pos
  have hl := h.low_pos
  obtain ⟨cap₁, hcap₁, hle₁, I, hbudget⟩ := h.exists_interior hv
  obtain ⟨κ₁, κ₂, hκ₁, hκ₂, hstart⟩ := I.exists_start_interval
  have hκ₁₂ : κ₁ ≤ κ₂ := by
    have := hstart (0, 0) ⟨EuclideanSpace.single 0 1, by simp⟩
    exact this.1.trans this.2
  let Z := 2 + 2 * |(nullSphereRadius (α * L))⁻¹| + α * ‖ε⁻¹ • Ω‖
  have hZ : 0 < Z := by
    have h₁ : 0 ≤ α * ‖ε⁻¹ • Ω‖ := mul_nonneg h.alpha_pos.le (norm_nonneg _)
    have h₂ := abs_nonneg (nullSphereRadius (α * L))⁻¹
    simp only [Z]
    linarith only [h₁, h₂]
  have hϱ : 0 < ς / Z := div_pos hv.gap_pos hZ
  have hnd : ∀ (θ : Angles) (y : UnitSphere), ∀ κ ∈ Ioo (-(1 / 4)) (v.height (a, θ, (y : Space))),
      ScaledAcousticJet.chartDenom α L κ ≠ 0 ∧ phaseGraphSlope α
        (fun s ↦ v.graph (dampingOrbit ε Ω θ s)) (0, κ, (y : Space)) ≠ 0 := by
    intro θ y κ hκ
    have hκK : κ < K := by linarith only [hκ.2, hv.start_high θ y, hK]
    constructor
    · have h₁ := mul_lt_mul_of_pos_left hκK (mul_pos h.alpha_pos h.scale_pos)
      have h₂ := h.scale_cut
      change 1 - α * L * κ ≠ 0
      linarith only [h₁, h₂]
    · have hd : DifferentiableAt ℝ v.graph (κ, θ, (y : Space)) :=
        v.graph_smooth.contDiffAt.differentiableAt
          (by exact_mod_cast (by omega : k ≠ 0))
      exact (DampingBudget.of_close h.alpha_pos.le (hv.budget θ κ ⟨hκ.1.le, hκK.le⟩ y) hd hd
        (sub_self (fderiv ℝ v.graph (κ, θ, (y : Space))) ▸ norm_zero.le)
        (by rw [mul_zero]; exact hv.gap_pos.le)).slope_ne_zero h.alpha_pos.le
  obtain ⟨cap', hcap', hle, V, hV, hV0, hVlim⟩ := I.exists_rayPhasePassage_profiles hl.le
    (base_zero v.graph) hv.stop hnd (n₀ := 49) (N := N) (h.order) hN (by omega) hϱ
  obtain ⟨M, hM, hclose⟩ := h.exists_base_close v.graph
  have hsub₁ {δ : ℝ} (hδ : δ ∈ Icc 0 cap') : δ ∈ Icc 0 cap₁ := ⟨hδ.1, hδ.2.trans hle⟩
  have hsub {δ : ℝ} (hδ : δ ∈ Icc 0 cap') : δ ∈ Icc 0 cap := ⟨hδ.1, hδ.2.trans (hle.trans hle₁)⟩
  have h0 : (0 : ℝ) ∈ Icc 0 cap' := ⟨le_rfl, hcap'.le⟩
  let l₁ := κ₂ + (K / 2 - κ₂) / 3
  let l₂ := κ₂ + 2 * ((K / 2 - κ₂) / 3)
  have hgap : 0 < (K / 2 - κ₂) / 3 := by linarith only [hκ₂]
  have hl₁ : κ₂ < l₁ := by linarith only [hgap, show l₁ = κ₂ + (K / 2 - κ₂) / 3 from rfl]
  have hl₁₂ : l₁ < l₂ := by
    linarith only [hgap, show l₁ = κ₂ + (K / 2 - κ₂) / 3 from rfl,
      show l₂ = κ₂ + 2 * ((K / 2 - κ₂) / 3) from rfl]
  have hl₂ : l₂ < K / 2 := by
    linarith only [hgap, show l₂ = κ₂ + 2 * ((K / 2 - κ₂) / 3) from rfl]
  have hl₀₁ : low₀ < l₁ := (hκ₁.trans_le hκ₁₂).trans hl₁
  let S (δ : ℝ) : Cover → ℝ := dampingSeed α L K ε Gb Q (R δ)
  let base (δ : ℝ) : P → ℝ := dampingBase α L ε low₀ v.graph R δ
  let U (δ : ℝ) : P → ℝ := dampingJoin l₁ l₂ (V δ) (S δ)
  have hyn (y : UnitSphere) : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  have hy0 (y : UnitSphere) : (y : Space) ≠ 0 := norm_ne_zero_iff.mp (by
    rw [hyn]
    exact one_ne_zero)
  have hk2 : 2 ≤ k := h.order.trans h.order_le
  have hbasek {δ : ℝ} (hδ : δ ∈ Icc 0 cap') : ContDiff ℝ k (base δ) :=
    h.contDiff_base v.graph_smooth (hsub hδ)
  have hreg : ∀ δ ∈ Icc 0 cap', ∀ q : P, q.2.2 ≠ 0 → ContDiffAt ℝ N (U δ) q :=
    fun δ hδ q hq ↦ contDiffAt_dampingJoin hl₁₂ hl₀₁ (hV.regular δ hδ q hq)
      fun hq₁ ↦ h.contDiffAt_seed (hsub hδ) (q := (q.2.1, q.1, q.2.2)) hq₁ hq
  have hreg2 {δ : ℝ} (hδ : δ ∈ Icc 0 cap') (θ : Angles) (κ : ℝ) (y : UnitSphere) :
      ContDiffAt ℝ 2 (U δ) (κ, θ, (y : Space)) :=
    (hreg δ hδ _ (hy0 y)).of_le (by exact_mod_cast h.order)
  -- Below the first graph the profile is the continued solution.
  have hlow {δ : ℝ} (θ : Angles) {κ : ℝ} (y : UnitSphere)
      (hκ : κ < v.height (a, θ, (y : Space))) : U δ =ᶠ[𝓝 (κ, θ, (y : Space))] V δ :=
    dampingJoin_eventuallyEq_low hl₁₂ (hκ.trans ((hstart θ y).2.trans_lt hl₁))
  -- Above the first graph it is the interior phase at unit directions.
  have hhigh {δ : ℝ} (hδ : δ ∈ Icc 0 cap') (θ : Angles) {κ : ℝ} (y : UnitSphere)
      (hκ : v.height (a, θ, (y : Space)) ≤ κ) (hκ' : κ < 2 * K) :
      ∀ᶠ q in 𝓝 ((κ, θ, (y : Space)) : P), ‖q.2.2‖ = 1 →
        U δ q = base δ q ∧ base δ q = S δ (q.2.1, q.1, q.2.2) := by
    have hc : ∀ᶠ z : P in 𝓝 (κ, θ, (y : Space)), z.1 ∈ Ioo low₀ (2 * K) :=
      continuousAt_fst.eventually (isOpen_Ioo.mem_nhds
        ⟨(hv.start_low θ y).trans_le hκ, hκ'⟩)
    filter_upwards [hV.interior δ hδ θ y κ hκ, hc] with z hz hzκ hn
    have e₁ : V δ z = base δ z := by rw [hz, dampingUnitMap_of_norm hn]
    have e₂ : base δ z = S δ (z.2.1, z.1, z.2.2) := h.base_eq_seed hv.agree δ hzκ hn
    exact ⟨(dampingJoin_eq (e₁.trans e₂)).trans e₁, e₂⟩
  have hgraphN : ∀ q : P, q.2.2 ≠ 0 → ContDiffAt ℝ k (fun z ↦ v.graph (dampingUnitMap z)) q :=
    fun q hq ↦ v.graph_smooth.contDiffAt.comp q ((contDiffAt_dampingUnitMap hq).of_le (by simp))
  have hsphereN (θ : Angles) (κ : ℝ) (y : UnitSphere) :
      ∀ᶠ q in 𝓝 ((κ, θ, (y : Space)) : P), ‖q.2.2‖ = 1 →
        v.graph q = v.graph (dampingUnitMap q) :=
    Eventually.of_forall fun q hq ↦ by rw [dampingUnitMap_of_norm hq]
  have hbud : ∀ δ ∈ Icc 0 cap', ∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ y : UnitSphere,
      DampingBudget ε α L c₀ C₀ A 0 Ω (U δ) θ κ y := by
    intro δ hδ θ κ hκ y
    rcases lt_or_ge κ (v.height (a, θ, (y : Space))) with hlt | hge
    · have hVreg : ContDiffAt ℝ 2 (V δ) (κ, θ, (y : Space)) :=
        (hV.regular δ hδ _ (hy0 y)).of_le (by exact_mod_cast h.order)
      have hgN : ContDiffAt ℝ 2 (fun z ↦ v.graph (dampingUnitMap z)) (κ, θ, (y : Space)) :=
        (hgraphN _ (hy0 y)).of_le (by exact_mod_cast hk2)
      have hb₀ := (hv.budget θ κ hκ y).congr_sphere
        (v.graph_smooth.of_le (by exact_mod_cast hk2)).contDiffAt hgN (hsphereN θ κ y)
      have d₁ := hVreg.differentiableAt (by simp)
      have d₂ := hgN.differentiableAt (by simp)
      have hc := hV.close δ hδ θ y κ ⟨hκ.1, hlt⟩ 1 (by norm_num)
      rw [norm_iteratedFDeriv_one, fderiv_fun_sub d₁ d₂] at hc
      have hb₁ := DampingBudget.of_close h.alpha_pos.le hb₀ d₁ d₂ hc
        (mul_div_cancel₀ ς hZ.ne').le
      exact hb₁.congr_sphere hVreg (hreg2 hδ θ κ y)
        ((hlow θ y hlt).mono fun q hq _ ↦ hq.symm)
    · have hκ₀ : low₀ ≤ κ := (hv.start_low θ y).le.trans hge
      exact (hbudget δ (hsub₁ hδ) θ κ ⟨hκ₀, hκ.2⟩ y).congr_sphere
        ((hbasek hδ).of_le (by exact_mod_cast hk2)).contDiffAt (hreg2 hδ θ κ y)
        ((hhigh hδ θ y hge (by linarith only [hκ.2, hK])).mono fun q hq hn ↦ (hq hn).1.symm)
  have htime : ∀ s ∈ Ioo a D, SeedTiltedTime ε α L J (s - (D - 3 / 2)) (v.mass / 2) Ω
      (dampingTiltedHeight v.height D) (fun q ↦ U 0 (q.2.1, q.1, q.2.2)) := by
    intro s hs
    refine hV.seedTiltedTime hv.stop h0 hs fun θ y κ hκ ↦ ?_
    have hsw : Continuous fun q : Cover ↦ ((q.2.1, q.1, q.2.2) : P) :=
      continuous_snd.fst.prodMk (continuous_fst.prodMk continuous_snd.snd)
    exact (hlow (δ := 0) θ y hκ.2).comp_tendsto (hsw.tendsto (θ, κ, (y : Space)))
  have hgraph : ∀ (θ : Angles) (y : UnitSphere), ∀ κ ∈ Ico (-(1 / 4 : ℝ)) (2 * K),
      ∀ᶠ q in 𝓝 ((κ, θ, (y : Space)) : P), ‖q.2.2‖ = 1 → U 0 q = v.graph q := by
    intro θ y κ hκ
    rcases lt_or_ge κ (v.height (a, θ, (y : Space))) with hlt | hge
    · filter_upwards [hlow (δ := 0) θ y hlt] with q hq hn
      rw [hq, hV0, v.unitGraph_eq hn]
    · filter_upwards [hhigh h0 θ y hge hκ.2] with q hq hn
      rw [(hq hn).1, show base 0 = v.graph from base_zero v.graph]
  have hnear : ∀ τ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Icc 0 (min δ₀ cap'),
      RayPhaseNear K τ (fun q ↦ U δ (q.2.1, q.1, q.2.2)) (fun q ↦ v.graph (q.2.1, q.1, q.2.2)) := by
    intro τ hτ
    obtain ⟨δ₀, hδ₀, hlim⟩ := hVlim τ hτ
    refine ⟨min δ₀ (τ / (M + 1)), lt_min hδ₀ (by positivity), fun δ hδ ↦
      rayPhaseNear_of_slow fun θ κ hκ y ↦ ?_⟩
    have hδ₁ : δ ≤ min δ₀ (τ / (M + 1)) := hδ.2.trans (min_le_left _ _)
    have hδ₂ : δ ≤ cap' := hδ.2.trans (min_le_right _ _)
    have hδ' : δ ∈ Icc 0 cap' := ⟨hδ.1, hδ₂⟩
    have hk2' : (2 : ℕ∞ω) ≤ k := by exact_mod_cast hk2
    rcases lt_or_ge κ (v.height (a, θ, (y : Space))) with hlt | hge
    · refine ⟨V δ, v.unitGraph, (hV.regular δ hδ' _ (hy0 y)).of_le (by exact_mod_cast h.order),
        (v.contDiffAt_unitGraph (hy0 y)).of_le hk2', ?_, fun i hi ↦
          hlim δ ⟨hδ.1, le_min (hδ₁.trans (min_le_left _ _)) hδ₂⟩ θ y κ ⟨hκ.1, hlt⟩ i
            (hi.2.trans (by norm_num))⟩
      filter_upwards [hlow (δ := δ) θ y hlt] with q hq hn
      exact ⟨hq, (v.unitGraph_eq hn).symm⟩
    · have hκ2 : κ < 2 * K := by linarith only [hκ.2, hK]
      refine ⟨base δ, v.graph, ((hbasek hδ').of_le hk2').contDiffAt,
        (v.graph_smooth.of_le hk2').contDiffAt, ?_, fun i hi ↦ ?_⟩
      · filter_upwards [hhigh hδ' θ y hge hκ2] with q hq hn
        exact ⟨(hq hn).1, rfl⟩
      · refine (hclose δ (hsub hδ') θ κ ⟨(hv.start_low θ y).le.trans hge, hκ2.le⟩ y i
          (hi.2.trans hk2)).trans ?_
        have h₁ := hδ₁.trans (min_le_right _ _)
        rw [le_div_iff₀ (by positivity)] at h₁
        linarith only [h₁, hδ.1, mul_comm M δ, mul_add δ M 1]
  refine ⟨cap', hcap', hle.trans hle₁, l₂, hl₀₁.trans hl₁₂, hl₂, U, ?_, hgraph, hnear⟩
  refine
    { regular := hreg
      periodic := fun δ hδ i q ↦ ?_
      high := fun δ _ q hq ↦ dampingJoin_eventuallyEq_high hl₁₂ hq
      budget := hbud
      equation := fun δ hδ θ κ hκ y ↦ ?_
      limit := fun τ hτ ↦ ?_
      bounded := ?_
      tilted := ?_
      near := fun δ hδ θ y κ hκ hκ' ↦ (hhigh hδ θ y hκ hκ').mono fun q hq hn ↦
        (hq hn).1.trans (hq hn).2
      time := htime }
  · have h₁ : (q + acousticPhysicalAnglePeriod i).1 = q.1 := add_zero _
    have h₂ : (q + acousticPhysicalAnglePeriod i).2.2 = q.2.2 := add_zero _
    have h₃ : S δ ((q + acousticPhysicalAnglePeriod i).2.1, q.1, q.2.2) =
        S δ (q.2.1, q.1, q.2.2) := h.seed_periodic (hsub hδ) i (q.2.1, q.1, q.2.2)
    simp only [U, dampingJoin]
    rw [h₁, h₂, h₃, hV.periodic δ hδ i q]
  · have hb := hbud δ hδ θ κ ⟨hκ.1.le, hκ.2.le⟩ y
    rcases lt_or_ge κ (v.height (a, θ, (y : Space))) with hlt | hge
    · obtain ⟨e, he0⟩ := exists_acoustic_orthonormalBasis_radial y
      have hden : ScaledAcousticJet.chartDenom α L κ ≠ 0 := by
        have h₁ := mul_lt_mul_of_pos_left hκ.2 (mul_pos h.alpha_pos h.scale_pos)
        have h₂ := h.scale_cut
        change 1 - α * L * κ ≠ 0
        linarith only [h₁, h₂]
      have hVreg : ContDiffAt ℝ 2 (V δ) (κ, θ, (y : Space)) :=
        (hV.regular δ hδ _ (hy0 y)).of_le (by exact_mod_cast h.order)
      rw [scaledAcousticGraphRhs_congr_sphere (α := α) (L := L) (δ := δ)
        (contDiffAt_dampingOrbit_comp (ε := ε) (Ω := Ω) (hreg2 hδ θ κ y) (by simp))
        (contDiffAt_dampingOrbit_comp (ε := ε) (Ω := Ω) hVreg (by simp))
        (eventually_dampingOrbit_sphere ((hlow θ y hlt).mono fun q hq _ ↦ hq)) e he0 hden
        (hb.slope_ne_zero h.alpha_pos.le)]
      exact hV.equation δ hδ θ y κ ⟨hκ.1, hlt⟩
    · refine h.equation_of_sphere (hsub hδ) θ ⟨(hv.start_low θ y).trans_le hge, hκ.2⟩ y
        (hreg2 hδ θ κ y) ?_ hb
      exact (hhigh hδ θ y hge (by linarith only [hκ.2, hK])).mono fun q hq hn ↦
        (hq hn).1.trans (hq hn).2
  · obtain ⟨δ₀, hδ₀, hlim⟩ := hV.limit τ hτ
    refine ⟨min δ₀ (τ / (M + 1)), lt_min hδ₀ (by positivity), fun δ hδ θ κ hκ y ↦ ?_⟩
    have hδ₁ : δ ≤ min δ₀ (τ / (M + 1)) := hδ.2.trans (min_le_left _ _)
    have hδ₂ : δ ≤ cap' := hδ.2.trans (min_le_right _ _)
    have hδ' : δ ∈ Icc 0 cap' := ⟨hδ.1.le, hδ₂⟩
    rcases lt_or_ge κ (v.height (a, θ, (y : Space))) with hlt | hge
    · rw [(hlow (δ := δ) θ y hlt).eq_of_nhds, (hlow (δ := 0) θ y hlt).eq_of_nhds]
      exact hlim δ ⟨hδ.1, le_min (hδ₁.trans (min_le_left _ _)) hδ₂⟩ θ y κ ⟨hκ.1.le, hlt⟩
    · have hκ2 : κ < 2 * K := by linarith only [hκ.2, hK]
      have e₁ := ((hhigh hδ' θ y hge hκ2).self_of_nhds (hyn y)).1
      have e₂ := ((hhigh h0 θ y hge hκ2).self_of_nhds (hyn y)).1
      have hc := hclose δ (hsub hδ') θ κ
        ⟨(hv.start_low θ y).le.trans hge, hκ2.le⟩ y 0 (Nat.zero_le _)
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hc
      rw [e₁, e₂, show base 0 = v.graph from base_zero v.graph]
      refine hc.trans ?_
      have h₁ := hδ₁.trans (min_le_right _ _)
      rw [le_div_iff₀ (by positivity)] at h₁
      linarith only [h₁, hδ.1, mul_comm M δ, mul_add δ M 1]
  · have hk49 : ((49 : ℕ) : ℕ∞ω) ≤ k := by exact_mod_cast (by omega : 49 ≤ k)
    have hgNp : AcousticPhysicalPeriodic (fun z ↦ v.graph (dampingUnitMap z)) := fun i q ↦ by
      change v.graph (dampingUnitMap (q + acousticPhysicalAnglePeriod i)) =
        v.graph (dampingUnitMap q)
      rw [DampingPieces.dampingUnitMap_add_period]
      exact v.graph_periodic i _
    obtain ⟨B₁, hB₁, hb₁⟩ := exists_periodic_bound (n := 49) (κ₁ := -(1 / 4)) (κ₂ := 2 * K) hgNp
      fun q hq ↦ (hgraphN q hq).of_le hk49
    obtain ⟨B₂, hB₂, hb₂⟩ := exists_periodic_bound (n := 49) (κ₁ := -(1 / 4)) (κ₂ := 2 * K)
      v.graph_periodic fun q _ ↦ (v.graph_smooth.of_le hk49).contDiffAt
    refine ⟨(ς / Z + B₁) + (M * cap + B₂), by
      have := h.cap_pos.le
      positivity, fun δ hδ θ κ hκ y ↦ ?_⟩
    have hκI : κ ∈ Icc (-(1 / 4)) (2 * K) := ⟨hκ.1.le, by linarith only [hκ.2, hK]⟩
    have hsplit {F G : P → ℝ} {i : ℕ} (hi : i ≤ 49) {b₁ b₂ : ℝ}
        (hF : ContDiffAt ℝ (49 : ℕ) F (κ, θ, (y : Space)))
        (hG : ContDiffAt ℝ (49 : ℕ) G (κ, θ, (y : Space)))
        (h₁ : ‖iteratedFDeriv ℝ i (fun q ↦ F q - G q) (κ, θ, (y : Space))‖ ≤ b₁)
        (h₂ : ‖iteratedFDeriv ℝ i G (κ, θ, (y : Space))‖ ≤ b₂) :
        ‖iteratedFDeriv ℝ i F (κ, θ, (y : Space))‖ ≤ b₁ + b₂ := by
      have hi' : (i : ℕ∞ω) ≤ (49 : ℕ) := by exact_mod_cast hi
      have he : F = (fun q ↦ F q - G q) + G := by
        funext q
        exact (sub_add_cancel _ _).symm
      rw [he, iteratedFDeriv_add_apply ((hF.sub hG).of_le hi') (hG.of_le hi')]
      exact (norm_add_le _ _).trans (add_le_add h₁ h₂)
    have hMcap : 0 ≤ M * cap := mul_nonneg hM h.cap_pos.le
    rcases lt_or_ge κ (v.height (a, θ, (y : Space))) with hlt | hge
    · have hVr : ContDiffAt ℝ (49 : ℕ) (V δ) (κ, θ, (y : Space)) :=
        (hV.regular δ hδ _ (hy0 y)).of_le (by exact_mod_cast hN)
      refine ⟨V δ, hVr, (hlow θ y hlt).mono fun q hq _ ↦ hq, fun i hi ↦ ?_⟩
      have := hsplit hi hVr ((hgraphN _ (hy0 y)).of_le hk49)
        (hV.close δ hδ θ y κ ⟨hκ.1.le, hlt⟩ i hi) (hb₁ θ κ hκI y i hi)
      linarith only [this, hMcap, hB₂]
    · refine ⟨base δ, ((hbasek hδ).of_le hk49).contDiffAt,
        (hhigh hδ θ y hge (by linarith only [hκ.2, hK])).mono fun q hq hn ↦ (hq hn).1,
        fun i hi ↦ ?_⟩
      have := hsplit hi ((hbasek hδ).of_le hk49).contDiffAt
        ((v.graph_smooth.of_le hk49).contDiffAt)
        ((hclose δ (hsub hδ) θ κ ⟨(hv.start_low θ y).le.trans hge, hκI.2⟩ y i
          (by omega)).trans (mul_le_mul_of_nonneg_left (hsub hδ).2 hM)) (hb₂ θ κ hκI y i hi)
      linarith only [this, hϱ, hB₁]
  · obtain ⟨s₂, hs₂, hlows⟩ := I.exists_later_start
    let s := (a + s₂) / 2
    have hs : s ∈ Ioo a D := ⟨by
      change a < (a + s₂) / 2
      linarith only [hs₂.1], by
      change (a + s₂) / 2 < D
      linarith only [hs₂.1, hs₂.2]⟩
    refine ⟨J, s - (D - 3 / 2), s₂ - (D - 3 / 2), v.mass / 2, dampingTiltedHeight v.height D,
      v.radius_eq, ?_, by linarith only [hs₂.2], half_pos v.mass_pos, fun θ y ↦ ?_,
      htime s hs⟩
    · change (a + s₂) / 2 - (D - 3 / 2) < s₂ - (D - 3 / 2)
      linarith only [hs₂.1]
    · change low₀ < v.height (s₂ - (D - 3 / 2) + (D - 3 / 2), θ, (y : Space))
      rw [sub_add_cancel]
      exact hlows θ y

end NLW
