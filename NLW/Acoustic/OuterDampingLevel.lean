module

public import NLW.Acoustic.OuterDampingLater
public import NLW.Acoustic.OuterDampingJoin
import Mathlib.Tactic.Linarith

/-! # The level above which the continued seeds are the seeds

Section 4.1, (4.8), Section 6.1 and Corollary 6.4. If the damped evolution starts at a later graph
`a₁` of the slab, the continued seeds are the seeds at unit directions above this graph, hence above
a constant height `level`. The tilted time function of the undamped profile starts earlier, and one
of its graphs lies above `level`.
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
  {c₀ C₀ A ς a₁ s₂ level : ℝ}

/-- An undamped outer solution which continues the seed also does so from a
later graph above the height `low₀`. -/
theorem OuterDampingContinues.restrict {S : Cover → ℝ}
    (hv : OuterDampingContinues v K low₀ c₀ C₀ A ς S) (hl : OuterDampingLaterStart v low₀ a₁ s₂ level) :
    OuterDampingContinues (v.restrict (hl.later.trans hl.start).le hl.stop) K low₀ c₀ C₀ A ς S :=
  { start_low := hl.start_low
    start_high := fun θ y ↦ (strictAnti_damping_height v.height_smooth v.height_rate (θ, (y : Space))
      (hl.later.trans hl.start)).trans (hv.start_high θ y)
    stop := hv.stop
    agree := hv.agree
    gap_pos := hv.gap_pos
    budget := hv.budget }

/-- Section 4.1, (4.8), Section 6.1 and Corollary 6.4: exact continuations of the damped seeds for
all small dampings which start at a later graph `a₁` of the undamped outer solution `v`. The
solution `v` continues the undamped seed from the first graph of its slab. The continued seeds are
the seeds at unit directions for `level < κ < K`. The undamped one has a tilted time function whose
first graph lies below `K`, and a later graph with parameter `t₂ < 3 / 2` lies above `level`. A
`DampingSeedFamily` and a later start of `v` are assumed, with `49 ≤ N` and `N + 134 ≤ k`. -/
theorem DampingSeedFamily.exists_continuedSeed_of_laterStart
    (h : DampingSeedFamily α L K ε low₀ cap C k N Ω Gb Q R)
    (hv : OuterDampingContinues v K low₀ c₀ C₀ A ς (dampingSeed α L K ε Gb Q (R 0)))
    (hl : OuterDampingLaterStart v low₀ a₁ s₂ level) (hN : 49 ≤ N) (hk : N + 134 ≤ k) :
    ∃ v₁ : OuterDampingUndamped k ε α L J a₁ D Ω, ∃ cap' > (0 : ℝ), cap' ≤ cap ∧
      ∃ low, low₀ < low ∧ low < K / 2 ∧ ∃ U : ℝ → P → ℝ,
        DampingContinuedSeed v₁ K low₀ low c₀ C₀ A N cap' (fun δ ↦ dampingSeed α L K ε Gb Q (R δ)) U ∧
        (∃ (t₁ t₂ μ : ℝ) (height : P → ℝ), t₁ < t₂ ∧ t₂ < 3 / 2 ∧ 0 < μ ∧
          SeedTiltedTime ε α L J t₁ μ Ω height (fun q ↦ U 0 (q.2.1, q.1, q.2.2)) ∧
          (∀ (θ : Angles) (y : UnitSphere), height (t₁, θ, (y : Space)) ≤ K) ∧
          ∀ (θ : Angles) (y : UnitSphere), level < height (t₂, θ, (y : Space))) ∧
        low₀ < level ∧ level < K ∧
        ∀ δ ∈ Icc 0 cap', ∀ θ : Angles, ∀ κ ∈ Ioo level K, ∀ y : UnitSphere,
          U δ (κ, θ, (y : Space)) = dampingSeed α L K ε Gb Q (R δ) (θ, κ, (y : Space)) := by
  have hK := h.cut_pos
  have haa : a < a₁ := hl.later.trans hl.start
  obtain ⟨cap', hcap', hle, low, hlow₁, hlow₂, U, hU⟩ :=
    h.exists_continuedSeed (hv.restrict hl) hN hk
  have h0 : (0 : ℝ) ∈ Icc 0 cap' := ⟨le_rfl, hcap'.le⟩
  have hyn (y : UnitSphere) : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  have hy0 (y : UnitSphere) : (y : Space) ≠ 0 := norm_ne_zero_iff.mp (by
    rw [hyn]
    exact one_ne_zero)
  have hanti (θ : Angles) (y : UnitSphere) :=
    strictAnti_damping_height v.height_smooth v.height_rate (θ, (y : Space))
  have hsh (t : ℝ) (θ : Angles) (y : UnitSphere) :
      dampingTiltedHeight v.height D (t - (D - 3 / 2), θ, (y : Space)) =
        v.height (t, θ, (y : Space)) := by
    change v.height (t - (D - 3 / 2) + (D - 3 / 2), θ, (y : Space)) = _
    rw [sub_add_cancel]
  let y₀ : UnitSphere := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hs₁ : (a + s₂) / 2 ∈ Ioo a D :=
    ⟨by linarith only [hl.later], by linarith only [hl.later, hl.start, hl.stop]⟩
  have hlevK : level < K := by
    have h₁ := hl.level_lt 0 y₀
    have h₂ : v.height (s₂, 0, (y₀ : Space)) < v.height (a, 0, (y₀ : Space)) := hanti 0 y₀ hl.later
    linarith only [h₁, h₂, hv.start_high 0 y₀, hK]
  have htime := v.seedTiltedTime_of_later (h.order.trans h.order_le) ⟨haa, hl.stop⟩
    (G := fun q ↦ U 0 (q.2.1, q.1, q.2.2)) hU.time
    (fun θ y κ ↦ (hU.regular 0 h0 (κ, θ, (y : Space)) (hy0 y)).of_le (by exact_mod_cast h.order))
    (fun θ y κ hκ₁ hκ₂ ↦ by
      have hκ₃ : κ < 2 * K := by linarith only [hκ₂, hv.start_high θ y, hK]
      have hc : ∀ᶠ q : P in 𝓝 (κ, θ, (y : Space)), q.1 ∈ Ioo low₀ (2 * K) :=
        continuousAt_fst.eventually (isOpen_Ioo.mem_nhds
          ⟨(hl.start_low θ y).trans_le hκ₁, hκ₃⟩)
      filter_upwards [hU.near 0 h0 θ y κ hκ₁ hκ₃, hc] with q hq hqκ hn
      exact (hq hn).trans
        (hv.agree q.2.1 q.1 hqκ ⟨q.2.2, mem_sphere_zero_iff_norm.mpr hn⟩).symm) hs₁
  refine ⟨_, cap', hcap', hle, low, hlow₁, hlow₂, U, hU,
    ⟨(a + s₂) / 2 - (D - 3 / 2), s₂ - (D - 3 / 2), v.mass / 2, dampingTiltedHeight v.height D,
      by linarith only [hl.later], by linarith only [hl.start, hl.stop], half_pos v.mass_pos, htime,
      fun θ y ↦ ?_, fun θ y ↦ ?_⟩,
    (hl.start_low 0 y₀).trans_le (hl.start_le 0 y₀), hlevK, fun δ hδ θ κ hκ y ↦ ?_⟩
  · rw [hsh]
    have h₁ : v.height ((a + s₂) / 2, θ, (y : Space)) < v.height (a, θ, (y : Space)) :=
      hanti θ y hs₁.1
    linarith only [h₁, hv.start_high θ y, hK]
  · rw [hsh]
    exact hl.level_lt θ y
  · exact (hU.near δ hδ θ y κ ((hl.start_le θ y).trans hκ.1.le)
      (by linarith only [hκ.2, hK])).self_of_nhds (hyn y)

end NLW
