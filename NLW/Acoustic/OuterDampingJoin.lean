module

public import NLW.Acoustic.OuterDampingSeedInterior
public import NLW.Acoustic.OuterDampingSeedFamily
public import NLW.Acoustic.OuterDampingTilted
import NLW.Acoustic.OuterDampingClose
import all NLW.Acoustic.FinitePhysicalTensorSolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The continued seed

Proposition 6.1 and Corollary 6.4. The profile of the base family beyond the ball is the continued
outer solution below the height `l₁` and the seed above the height `l₂`. Both heights lie above the
first graph and below `K / 2`. There the two agree at unit directions. The seed is not homogeneous
in the direction, and the transition is made by a cutoff in the height.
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

/-- The profile on the lifted section: the continued solution `V` below `l₁` and
the seed `S` above `l₂`. -/
def dampingJoin (l₁ l₂ : ℝ) (V : P → ℝ) (S : Cover → ℝ) (q : P) : ℝ :=
  (1 - acousticRamp l₁ l₂ q.1) * V q + acousticRamp l₁ l₂ q.1 * S (q.2.1, q.1, q.2.2)

section Join

variable {l₁ l₂ : ℝ} {V : P → ℝ} {S : Cover → ℝ}

theorem dampingJoin_eventuallyEq_low (hl : l₁ < l₂) {q : P} (hq : q.1 < l₁) :
    dampingJoin l₁ l₂ V S =ᶠ[𝓝 q] V := by
  filter_upwards [continuousAt_fst.eventually (Iio_mem_nhds hq)] with z hz
  simp only [dampingJoin]
  rw [acousticRamp_eq_zero hl (le_of_lt hz), sub_zero, one_mul, zero_mul, add_zero]

theorem dampingJoin_eventuallyEq_high (hl : l₁ < l₂) {q : P} (hq : l₂ < q.1) :
    dampingJoin l₁ l₂ V S =ᶠ[𝓝 q] fun z ↦ S (z.2.1, z.1, z.2.2) := by
  filter_upwards [continuousAt_fst.eventually (Ioi_mem_nhds hq)] with z hz
  simp only [dampingJoin]
  rw [acousticRamp_eq_one hl (le_of_lt hz), sub_self, zero_mul, one_mul, zero_add]

/-- Where the two profiles agree the joined profile is their common value. -/
theorem dampingJoin_eq {q : P} (h : V q = S (q.2.1, q.1, q.2.2)) :
    dampingJoin l₁ l₂ V S q = V q := by
  simp only [dampingJoin]
  rw [← h, ← add_mul, sub_add_cancel, one_mul]

theorem contDiffAt_dampingJoin {n : ℕ} {low₀ : ℝ} (hl : l₁ < l₂) (h0 : low₀ < l₁) {q : P}
    (hV : ContDiffAt ℝ n V q)
    (hS : low₀ < q.1 → ContDiffAt ℝ n S (q.2.1, q.1, q.2.2)) :
    ContDiffAt ℝ n (dampingJoin l₁ l₂ V S) q := by
  rcases lt_or_ge q.1 l₁ with hq | hq
  · exact hV.congr_of_eventuallyEq (dampingJoin_eventuallyEq_low hl hq)
  · have hr : ContDiffAt ℝ n (fun z : P ↦ acousticRamp l₁ l₂ z.1) q :=
      ContDiffAt.comp (g := acousticRamp l₁ l₂) q
        ((contDiff_acousticRamp _ _).of_le (by simp)).contDiffAt contDiffAt_fst
    have hS' : ContDiffAt ℝ n (fun z : P ↦ S (z.2.1, z.1, z.2.2)) q :=
      ContDiffAt.comp (g := S) q (hS (h0.trans_le hq))
        (contDiffAt_snd.fst.prodMk (contDiffAt_fst.prodMk contDiffAt_snd.snd))
    exact ((contDiffAt_const.sub hr).mul hV).add (hr.mul hS')

end Join

variable {α L K ε low₀ cap C : ℝ} {k N : ℕ} {Ω : Angles} {Gb : ℝ → ℝ} {Q : Cover → ℝ}
  {R : ℝ → Slow → ℝ} {J a D : ℝ} {v : OuterDampingUndamped k ε α L J a D Ω}
  {c₀ C₀ A ς : ℝ}

/-- The continued seeds `U δ` for `0 ≤ δ ≤ cap`, as functions of the height, the
angles and the direction, with the properties used by the glued base. The field
`bounded` reads the profile at a point of the unit sphere from a regular
function `F` with the stated bounds. From the first graph of the slab up to the
height `2K` the continued seeds are the seeds at unit directions (`near`), and the undamped one
has a tilted time function from every later graph (`time`). -/
structure DampingContinuedSeed (v : OuterDampingUndamped k ε α L J a D Ω) (K low₀ low c₀ C₀ A : ℝ)
    (N : ℕ) (cap : ℝ) (S : ℝ → Cover → ℝ) (U : ℝ → P → ℝ) : Prop where
  regular : ∀ δ ∈ Icc 0 cap, ∀ q : P, q.2.2 ≠ 0 → ContDiffAt ℝ N (U δ) q
  periodic : ∀ δ ∈ Icc 0 cap, AcousticPhysicalPeriodic (U δ)
  high : ∀ δ ∈ Icc 0 cap, ∀ q : P, low < q.1 → U δ =ᶠ[𝓝 q] fun z ↦ S δ (z.2.1, z.1, z.2.2)
  budget : ∀ δ ∈ Icc 0 cap, ∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ y : UnitSphere,
    DampingBudget ε α L c₀ C₀ A 0 Ω (U δ) θ κ y
  equation : ∀ δ ∈ Icc 0 cap, ∀ θ : Angles, ∀ κ ∈ Ioo (-(1 / 4 : ℝ)) K, ∀ y : UnitSphere,
    scaledAcousticGraphRhs α L δ (fun s ↦ U δ (dampingOrbit ε Ω θ s)) 0 κ y = 0
  limit : ∀ τ > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 (min δ₀ cap), ∀ θ : Angles,
    ∀ κ ∈ Ioo (-(1 / 4 : ℝ)) (3 / 2 * K), ∀ y : UnitSphere,
      |U δ (κ, θ, (y : Space)) - U 0 (κ, θ, (y : Space))| ≤ τ
  bounded : ∃ B ≥ (0 : ℝ), ∀ δ ∈ Icc 0 cap, ∀ θ : Angles,
    ∀ κ ∈ Ioo (-(1 / 4 : ℝ)) (3 / 2 * K), ∀ y : UnitSphere, ∃ F : P → ℝ,
      ContDiffAt ℝ (49 : ℕ) F (κ, θ, (y : Space)) ∧
      (∀ᶠ q in 𝓝 ((κ, θ, (y : Space)) : P), ‖q.2.2‖ = 1 → U δ q = F q) ∧
      ∀ i ≤ 49, ‖iteratedFDeriv ℝ i F (κ, θ, (y : Space))‖ ≤ B
  tilted : OuterDampingTiltedData ε α L low₀ Ω (fun q ↦ U 0 (q.2.1, q.1, q.2.2))
  near : ∀ δ ∈ Icc 0 cap, ∀ (θ : Angles) (y : UnitSphere) (κ : ℝ),
    v.height (a, θ, (y : Space)) ≤ κ → κ < 2 * K →
      ∀ᶠ q in 𝓝 ((κ, θ, (y : Space)) : P), ‖q.2.2‖ = 1 → U δ q = S δ (q.2.1, q.1, q.2.2)
  time : ∀ s ∈ Ioo a D, SeedTiltedTime ε α L J (s - (D - 3 / 2)) (v.mass / 2) Ω
    (dampingTiltedHeight v.height D) (fun q ↦ U 0 (q.2.1, q.1, q.2.2))

/-- The derivatives of a periodic function are bounded at the unit directions
over a compact interval of heights. -/
theorem exists_periodic_bound {F : P → ℝ} (hF : AcousticPhysicalPeriodic F) {n : ℕ} {κ₁ κ₂ : ℝ}
    (hr : ∀ q : P, q.2.2 ≠ 0 → ContDiffAt ℝ n F q) :
    ∃ B ≥ (0 : ℝ), ∀ θ : Angles, ∀ κ ∈ Icc κ₁ κ₂, ∀ y : UnitSphere, ∀ i ≤ n,
      ‖iteratedFDeriv ℝ i F (κ, θ, (y : Space))‖ ≤ B := by
  let T : Set P := Icc κ₁ κ₂ ×ˢ ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ Metric.sphere (0 : Space) 1)
  have hT : IsCompact T :=
    isCompact_Icc.prod ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_sphere _ _))
  have hb (i : ℕ) (hi : i ≤ n) : ∃ E, ∀ q ∈ T, ‖iteratedFDeriv ℝ i F q‖ ≤ E :=
    hT.exists_bound_of_continuousOn fun q hq ↦ by
      have hq0 : q.2.2 ≠ 0 := norm_ne_zero_iff.mp (by
        rw [mem_sphere_zero_iff_norm.mp hq.2.2]
        exact one_ne_zero)
      exact ((hr q hq0).continuousAt_iteratedFDeriv (by exact_mod_cast hi)).continuousWithinAt
  choose! E hE using hb
  refine ⟨∑ i ∈ Finset.range (n + 1), |E i|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _,
    fun θ κ hκ y i hi ↦ ?_⟩
  obtain ⟨p₁, p₂⟩ := damping_norm_iteratedFDeriv_periodic (height := fun _ ↦ κ)
    (fun _ _ ↦ rfl) hF i 0 (y : Space)
  obtain ⟨θ', hθ', he⟩ := exists_angle_representative
    (g := fun θ : ℝ × ℝ ↦ ‖iteratedFDeriv ℝ i F (κ, θ, (y : Space))‖) p₁ p₂ θ
  refine he.trans_le ((hE i hi (κ, θ', (y : Space)) ⟨hκ, hθ', y.property⟩).trans
    ((le_abs_self _).trans ?_))
  exact Finset.single_le_sum (f := fun i ↦ |E i|) (fun _ _ ↦ abs_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

/-- Proposition 6.1 and Corollary 6.4: the exact undamped outer solution which continues the
undamped seed gives, for all small dampings, exact continuations of the damped seeds up to the light
cone. A `DampingSeedFamily` is assumed, with `49 ≤ N` and `N + 134 ≤ k`. -/
theorem DampingSeedFamily.exists_continuedSeed
    (h : DampingSeedFamily α L K ε low₀ cap C k N Ω Gb Q R)
    (hv : OuterDampingContinues v K low₀ c₀ C₀ A ς (dampingSeed α L K ε Gb Q (R 0)))
    (hN : 49 ≤ N) (hk : N + 134 ≤ k) :
    ∃ cap' > (0 : ℝ), cap' ≤ cap ∧ ∃ low, low₀ < low ∧ low < K / 2 ∧ ∃ U : ℝ → P → ℝ,
      DampingContinuedSeed v K low₀ low c₀ C₀ A N cap'
        (fun δ ↦ dampingSeed α L K ε Gb Q (R δ)) U := by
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
  obtain ⟨cap', hcap', hle, V, hV⟩ := I.exists_profiles hl.le hv.stop (n₀ := 49) (N := N)
    (h.order) hN (by omega) hϱ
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
  refine ⟨cap', hcap', hle.trans hle₁, l₂, hl₀₁.trans hl₁₂, hl₂, U, ?_⟩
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
      change v.graph (dampingUnitMap (q + acousticPhysicalAnglePeriod i)) = v.graph (dampingUnitMap q)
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
