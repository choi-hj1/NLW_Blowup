module

public import NLW.Acoustic.OuterChartDataPeriodic
public import NLW.Acoustic.OuterChartDataPullback
public import NLW.Acoustic.OuterChartDataSplit

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The displacement of the outgoing graphs

Section 4.1, before (4.7): `Q^out(s)` is the primitive for `∂_Ω`, with zero torus mean, of the
leading velocity `q^out` at radius `1 - s`. Under `OuterChartInputBounds`, `N ≥ 2457600` and `Λ ≥ 4`
it is bounded with its derivatives in `∂` and `ε ∂_s`, uniformly over the charts and the scales. A
clamp of the evolution variable, equal to the identity on the region used, makes the functions
global.
-/

public section

namespace NLW

open Set Filter Function
open scoped BigOperators Topology ContDiff

/-- The evolution interval of an outgoing graph. -/
@[expose] def outerChartGraphRegion (a : ℝ) : Set OuterChartPoint := {z | z.1 ∈ Ioo a (13 / 8)}

theorem isOpen_outerChartGraphRegion (a : ℝ) : IsOpen (outerChartGraphRegion a) :=
  isOpen_Ioo.preimage continuous_fst

theorem isPhaseTube_outerChartGraphRegion (a : ℝ) : IsPhaseTube (outerChartGraphRegion a) :=
  fun _ hz _ ↦ hz

/-- A smooth function of the evolution variable with values between `0` and
`7 / 4`, equal to the identity on the graph region. -/
structure OuterChartClamp (a : ℝ) (σ : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ σ
  eq : ∀ s ∈ Icc a (13 / 8), σ s = s
  mem : ∀ s, σ s ∈ Ioo (0 : ℝ) (7 / 4)

theorem exists_isOuterChartClamp {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) : ∃ σ, OuterChartClamp a σ := by
  obtain ⟨σ, h₁, h₂, h₃⟩ := exists_outerChartClamp (a := 0) (a' := a) (b' := 13 / 8) (b := 7 / 4) ha
    (by linarith) (by norm_num)
  exact ⟨σ, h₁, h₂, h₃⟩

variable {P : Type*} {n N Λ : ℕ} {ε a : P → ℝ} {Ω : P → Set OuterChartPoint}

theorem OuterChartSlope.congr {f g : P → OuterChartPoint → ℝ} (hg : OuterChartSlope n ε Ω g)
    (hΩ : ∀ i, IsOpen (Ω i)) (hf : ∀ i, ContDiff ℝ ∞ (f i)) (he : ∀ i, EqOn (f i) (g i) (Ω i)) :
    OuterChartSlope n ε Ω f := by
  refine ⟨hf, hg.2.imp fun C hC w hw hn i z hz ↦ ?_⟩
  rw [outerChartWord_congr_of_isOpen (hΩ i) (he i) w hz]
  exact hC w hw hn i z hz

/-- The scaled radius `-s / ε` of the undisplaced graph, clamped. -/
@[expose] noncomputable def outerChartRadius (ε : ℝ) (σ : ℝ → ℝ) (z : OuterChartPoint) : ℝ :=
  -σ z.1 / ε

theorem outerChartRadius_one {e : ℝ} (he : e ≠ 0) (σ : ℝ → ℝ) (z : OuterChartPoint) :
    1 + e * outerChartRadius e σ z = 1 - σ z.1 := by
  unfold outerChartRadius
  rw [mul_div_cancel₀ _ he]
  ring

theorem outerChartRadius_periodic (e : ℝ) (σ : ℝ → ℝ) : OuterChartPeriodic (outerChartRadius e σ) :=
  outerChartPeriodic_time fun s ↦ -σ s / e

theorem slope_outerChartRadius {σ : P → ℝ → ℝ} (hε : ∀ i, 0 < ε i) (hσ : ∀ i, OuterChartClamp (a i) (σ i)) :
    OuterChartSlope n ε (fun i ↦ outerChartGraphRegion (a i)) fun i ↦ outerChartRadius (ε i) (σ i) := by
  refine (outerChartSlope_time hε).congr (fun i ↦ isOpen_outerChartGraphRegion _) (fun i ↦ ?_)
    fun i z hz ↦ ?_
  · exact (((hσ i).smooth.comp contDiff_fst).neg).div_const _
  · change -σ i z.1 / ε i = -z.1 / ε i
    rw [(hσ i).eq z.1 (Ioo_subset_Icc_self hz)]

theorem outerChartRadius_mem {e c : ℝ} {σ : ℝ → ℝ} (he : e ≠ 0) (hσ : OuterChartClamp c σ)
    (z : OuterChartPoint) : (outerChartRadius e σ z, z.2) ∈ outerChartJetDomain e := by
  change 1 + e * outerChartRadius e σ z ∈ Ioo (-1 : ℝ) 1
  rw [outerChartRadius_one he]
  constructor <;> linarith [(hσ.mem z.1).1, (hσ.mem z.1).2]

/-- A torus function evaluated on a periodic graph is periodic. -/
theorem OuterChartTorusOn.on_graph {e : ℝ} {G : OutgoingJetPoint → ℝ} (hG : OuterChartTorusOn e G)
    {x : OuterChartPoint → ℝ} (hx : OuterChartPeriodic x)
    (hm : ∀ z, (x z, z.2) ∈ outerChartJetDomain e) : OuterChartPeriodic fun z ↦ G (x z, z.2) := by
  constructor
  · intro t y b α
    have h := hG _ (hm (t, y, α, b)) 0
    have ht : (x (t, y, α, b), (t, y, α, b).2) + outerChartTurn 0 =
        (x (t, y, α, b), (y, (α + 2 * Real.pi, b))) := by simp [outerChartTurn]
    rw [ht] at h
    have hx' : x (t, y, α + 2 * Real.pi, b) = x (t, y, α, b) := hx.first t y b α
    dsimp only
    rw [hx']
    exact h
  · intro t y α b
    have h := hG _ (hm (t, y, α, b)) 1
    have ht : (x (t, y, α, b), (t, y, α, b).2) + outerChartTurn 1 =
        (x (t, y, α, b), (y, (α, b + 2 * Real.pi))) := by simp [outerChartTurn]
    rw [ht] at h
    have hx' : x (t, y, α, b + 2 * Real.pi) = x (t, y, α, b) := hx.second t y α b
    dsimp only
    rw [hx']
    exact h

/-- The leading velocity `q^out(1 - s)` on the undisplaced graph. -/
@[expose] noncomputable def outerChartSource (N Λ : ℕ) (e : ℝ) (I : OuterChartInput) (σ : ℝ → ℝ)
    (z : OuterChartPoint) : ℝ := outerChartLead N Λ e I (outerChartRadius e σ z, z.2)

/-- The displacement `Q^out(s) = ∂_Ω⁻¹ q^out(1 - s)`. -/
@[expose] noncomputable def outerChartShape (N Λ : ℕ) (e : ℝ) (I : OuterChartInput) (σ : ℝ → ℝ) :
    OuterChartPoint → ℝ := outerPrimitive (10 * N) e (outerChartSource N Λ e I σ)

/-- The primitive at one value of the evolution variable depends only on the
function at this value. -/
theorem outerChart_outerPrimitive_congr {J : ℕ} {e : ℝ} (he : e ≠ 0) {M M' : OuterChartPoint → ℝ}
    {z : OuterChartPoint} (h : ∀ θ, M (z.1, (z.2.1, θ)) = M' (z.1, (z.2.1, θ))) :
    outerPrimitive J e M z = outerPrimitive J e M' z := by
  have hs (θ : ℝ × ℝ) : (M ∘ outerRescale e) ((e⁻¹ * z.1, z.2.1), θ) =
      (M' ∘ outerRescale e) ((e⁻¹ * z.1, z.2.1), θ) := by
    change M (e * (e⁻¹ * z.1), (z.2.1, θ)) = M' (e * (e⁻¹ * z.1), (z.2.1, θ))
    rw [mul_inv_cancel_left₀ he]
    exact h θ
  simp only [outerPrimitive, layerMovingDefectPrimitive, inwardTemporalCorrector, layerFastInverse,
    hs]

/-- The primitive has zero torus mean. -/
theorem outerChart_outerMean_outerPrimitive {J : ℕ} {e : ℝ} (hJ : 0 < J)
    {M : OuterChartPoint → ℝ} (hM : ContDiff ℝ ∞ M) (hp : OuterChartPeriodic M)
    (z : OuterChartPoint) : outerMean (outerPrimitive J e M) z = 0 :=
  (layerMovingDefectPrimitive_spec hJ 0 (hM.comp (contDiff_outerRescale e))
    (fun q t ↦ hp.first (e * q.1) q.2 t) (fun q s ↦ hp.second (e * q.1) q.2 s)
    (e⁻¹ * z.1, z.2.1)).1

namespace OuterChartInputBounds

variable {I : P → OuterChartInput} {σ : P → ℝ → ℝ} (h : OuterChartInputBounds ε I)
  (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ) (hσ : ∀ i, OuterChartClamp (a i) (σ i))
include h hN hΛ hσ

/-- A bounded family of profiles evaluated on the undisplaced graphs. -/
theorem source_bounded : OuterBounded n ε (fun i ↦ outerChartGraphRegion (a i))
    fun i ↦ outerChartSource N Λ (ε i) (I i) (σ i) :=
  OuterChartJetBounded.on_graph (x := fun i ↦ outerChartRadius (ε i) (σ i)) (h.lead_bounded (n := n) hN hΛ)
    (fun _ ↦ isOpen_outerChartJetDomain _) (fun _ ↦ Subset.rfl) (slope_outerChartRadius (fun i ↦ (h.small i).1) hσ)
    (fun i z ↦ outerChartRadius_mem (h.small i).1.ne' (hσ i) z)
    fun i z _ ↦ outerChartRadius_mem (h.small i).1.ne' (hσ i) z

theorem source_periodic (i : P) : OuterChartPeriodic (outerChartSource N Λ (ε i) (I i) (σ i)) :=
  (h.lead_torus hN hΛ i).on_graph (outerChartRadius_periodic _ _)
    (outerChartRadius_mem (h.small i).1.ne' (hσ i))

theorem source_mean (i : P) (z : OuterChartPoint) :
    outerMean (outerChartSource N Λ (ε i) (I i) (σ i)) z = 0 :=
  h.lead_mean hN hΛ i (outerChartRadius_mem (h.small i).1.ne' (hσ i) z) z.2.1

/-- The displacement is bounded in all scaled derivatives, uniformly over the
family of charts and scales. -/
theorem shape_bounded : OuterBounded n ε (fun i ↦ outerChartGraphRegion (a i))
    fun i ↦ outerChartShape N Λ (ε i) (I i) (σ i) :=
  (h.source_bounded hN hΛ hσ).primitive (h.source_periodic hN hΛ hσ)
    (fun i ↦ (h.small i).1.ne') (fun _ ↦ isPhaseTube_outerChartGraphRegion _) _

omit h hN hΛ hσ in
theorem shape_periodic (i : P) : OuterChartPeriodic (outerChartShape N Λ (ε i) (I i) (σ i)) :=
  outerPrimitive_periodic

/-- The time derivative of the displacement is the leading velocity. -/
theorem shape_time (i : P) (z : OuterChartPoint) :
    outerDir (0, (1 / ((10 * N : ℕ) : ℝ), √2 / ((10 * N : ℕ) : ℝ)))
      (outerChartShape N Λ (ε i) (I i) (σ i)) z = outerChartSource N Λ (ε i) (I i) (σ i) z := by
  have hJ : 0 < 10 * N := by omega
  exact (outerDir_outerPrimitive hJ (h.small i).1.ne'
    ((h.source_bounded (n := 0) hN hΛ hσ).1 i) (h.source_periodic hN hΛ hσ i) z).trans
      (by rw [h.source_mean hN hΛ hσ, sub_zero])

theorem shape_mean (i : P) (z : OuterChartPoint) :
    outerMean (outerChartShape N Λ (ε i) (I i) (σ i)) z = 0 :=
  outerChart_outerMean_outerPrimitive (by omega)
    ((h.source_bounded (n := 0) hN hΛ hσ).1 i) (h.source_periodic hN hΛ hσ i) z

end OuterChartInputBounds

end NLW
