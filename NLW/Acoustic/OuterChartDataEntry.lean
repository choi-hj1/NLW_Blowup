module

public import NLW.Acoustic.OuterChartDataEdge
public import NLW.Acoustic.OuterChartDataDisk
public import NLW.Acoustic.OuterChartDataPeriodic

import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The inward potential at the reference radius

Section 4.3, the matching of the potentials at `κ = 1`. The inward fields near `κ = 1` are given in
the scaled radius `x = (κ - 1) / ε`. `OuterChartEntryBounds` records the assumed relations: the
value of the inward potential at `κ = 1` is a mean, `ε²` times the sum of the leading outgoing
primitives, and `ε³` times a bounded function. Assuming them, this file bounds the average of the
inward wave and expresses the potential at the reference radius `κ = 1 - ε²` by its value at `κ =
1`. The value of the first free trace is obtained in `OuterChartDataFirst`.
-/

public section

namespace NLW

open Set Filter
open scoped BigOperators Topology ContDiff

variable {P : Type*} {n N Λ : ℕ} {ε : P → ℝ} {lam : P → ℝ × ℝ → ℝ} {Y : P → Set (ℝ × ℝ)}

/-- Outgoing data with a given envelope and no mean, source or trace. -/
@[expose] def outerChartBare (l : ℝ × ℝ → ℝ) : OuterChartInput where
  lam := l
  mean _ := 0
  source := 0
  c _ _ _ := 0
  disk := univ
  bend _ := 0

theorem outerChartBare_bounds (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1) (h : OuterChartEnvelopes lam) :
    OuterChartInputBounds ε fun i ↦ outerChartBare (lam i) where
  small := hε
  envelopes := h
  mean _ := contDiff_const
  isOpen_disk _ := isOpen_univ
  laplacian i y _ := by
    change (ε i ^ 2)⁻¹ * outerChartSlowLaplacian (fun _ ↦ 0) y = 0
    simp [outerChartSlowLaplacian]
  bend _ := contDiff_const
  bend_jets m := ⟨0, fun _ y ↦ by
    change ‖iteratedFDeriv ℝ m (fun _ : ℝ × ℝ ↦ (0 : ℝ)) y‖ ≤ 0
    rw [iteratedFDeriv_fun_zero]
    exact norm_zero.le⟩
  source := ⟨0, fun _ ↦ abs_zero.le⟩
  traces _ := ⟨fun _ _ ↦ contDiff_const, fun _ _ _ ↦ 0, fun _ _ ↦ summable_zero,
    fun _ _ _ ↦ le_rfl, fun _ j d m y ↦ by
      change _ * ‖iteratedFDeriv ℝ j (fun _ : ℝ × ℝ ↦ (0 : ℂ)) y‖ ≤ 0
      rw [iteratedFDeriv_fun_zero]
      simp⟩

/-- The points with `|x| < 2` over a set of slow positions. -/
@[expose] def outerChartNear (Y : Set (ℝ × ℝ)) : Set OutgoingJetPoint :=
  {x | x.1 ∈ Ioo (-2 : ℝ) 2 ∧ x.2.1 ∈ Y}

theorem isOpen_outerChartNear {Y : Set (ℝ × ℝ)} (hY : IsOpen Y) : IsOpen (outerChartNear Y) :=
  (isOpen_Ioo.preimage continuous_fst).inter (hY.preimage continuous_snd.fst)

theorem convex_outerChartNear {Y : Set (ℝ × ℝ)} (hY : Convex ℝ Y) :
    Convex ℝ (outerChartNear Y) := by
  have h₁ := (convex_Ioo (-2 : ℝ) 2).is_linear_preimage
    (ContinuousLinearMap.fst ℝ ℝ ((ℝ × ℝ) × (ℝ × ℝ))).toLinearMap.isLinear
  have h₂ := hY.is_linear_preimage ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).comp
    (ContinuousLinearMap.snd ℝ ℝ ((ℝ × ℝ) × (ℝ × ℝ)))).toLinearMap.isLinear
  exact h₁.inter h₂

/-- The inward fields near `κ = 1` on the charts, as functions of the scaled
radius `x = (κ - 1) / ε`, the slow position and the angles. The inward potential is
`inward`, its velocity is `1 + ε wave`, and `value`, `slope`, `bow` describe the
difference of `wave` to the leading outgoing velocity. -/
structure OuterChartEntry (P : Type*) where
  inward : P → OutgoingJetPoint → ℝ
  wave : P → OutgoingJetPoint → ℝ
  bow : P → OutgoingJetPoint → ℝ
  value : P → InwardTraceParameters → ℝ
  slope : P → InwardTraceParameters → ℝ
  rest : P → InwardTraceParameters → ℝ
  mean : P → ℝ × ℝ → ℝ

/-- The relations between the inward fields and the outgoing profiles near
`κ = 1`, with bounds in every order which are uniform over the family. The slope of
the inward velocity exceeds the outgoing one by `-1` to leading order. The value of
the potential at `κ = 1` agrees with the outgoing primitives up to a mean and
`O(ε³)`. -/
structure OuterChartEntryBounds (N Λ : ℕ) (ε : P → ℝ) (lam : P → ℝ × ℝ → ℝ)
    (Y : P → Set (ℝ × ℝ)) (E : OuterChartEntry P) : Prop where
  small : ∀ i, 0 < ε i ∧ ε i ≤ 1
  envelopes : OuterChartEnvelopes lam
  isOpen : ∀ i, IsOpen (Y i)
  convex : ∀ i, Convex ℝ (Y i)
  wave : ∀ n, OuterChartJetBounded n (fun i ↦ outerChartNear (Y i))
    (fun i ↦ outerChartNear (Y i)) E.wave
  bow : ∀ n, OuterChartJetBounded n (fun i ↦ outerChartNear (Y i))
    (fun i ↦ outerChartNear (Y i)) E.bow
  value : OuterChartSlabBounded Y E.value
  slope : OuterChartSlabBounded Y E.slope
  rest : OuterChartSlabBounded Y E.rest
  inward_smooth : ∀ i, ContDiffOn ℝ ∞ (E.inward i) (outerChartNear (Y i))
  inward_turn : ∀ i, ∀ x ∈ outerChartNear (Y i), ∀ k,
    E.inward i (x + outerChartTurn k) = E.inward i x
  wave_turn : ∀ i, ∀ x ∈ outerChartNear (Y i), ∀ k,
    E.wave i (x + outerChartTurn k) = E.wave i x
  rest_turn : ∀ i, ∀ z ∈ outerChartSlab (Y i), ∀ k,
    E.rest i (z + (outerChartTurn k).2) = E.rest i z
  deriv : ∀ i, ∀ x ∈ outerChartNear (Y i),
    HasDerivAt (fun t ↦ E.inward i (t, x.2)) (ε i / 2 * (1 + ε i * E.wave i x)) x.1
  one : ∀ i, ∀ z ∈ outerChartSlab (Y i), E.inward i (0, z) = E.mean i z.1 +
    ε i ^ 2 * outerChartPrimitiveSum N Λ (lam i) (ε i) 1 z + ε i ^ 3 * E.rest i z
  split : ∀ i, ∀ x ∈ outerChartNear (Y i), x.1 < 0 →
    E.wave i x - outerChartLead N Λ (ε i) (outerChartBare (lam i)) x =
      ε i * E.value i x.2 + x.1 * (-1 + ε i * E.slope i x.2 + x.1 * E.bow i x)

namespace OuterChartEntryBounds

variable {E : OuterChartEntry P} (h : OuterChartEntryBounds N Λ ε lam Y E)
include h

theorem isOpen_slab (i : P) : IsOpen (outerChartSlab (Y i)) := isOpen_outerChartSlab (h.isOpen i)

/-- The pairs of the reference radius and the increment `ε` to `κ = 1`. -/
private theorem edge_mem (i : P) {z : InwardTraceParameters} (hz : z ∈ outerChartSlab (Y i)) :
    (((-ε i, z), ε i) : OutgoingJetPoint × ℝ) ∈
      outerChartSegmentDomain outgoingFlatRadial (outerChartNear (Y i)) := by
  have hε := h.small i
  refine ⟨⟨⟨by linarith, by linarith⟩, hz⟩, ?_⟩
  have h₁ : ((-ε i, z) : OutgoingJetPoint) + ε i • outgoingFlatRadial = (0, z) := by
    simp [outgoingFlatRadial]
  change ((-ε i, z) : OutgoingJetPoint) + ε i • outgoingFlatRadial ∈ _
  rw [h₁]
  exact ⟨⟨by norm_num, by norm_num⟩, hz⟩

omit h in
private theorem ref_slope : OuterChartJetSlope n
    (fun i ↦ outerChartSlab (Y i)) (fun i ↦ outerChartSlab (Y i))
      fun i (z : InwardTraceParameters) ↦ ((-ε i, z) : OutgoingJetPoint) := by
  let L : InwardTraceParameters →L[ℝ] OutgoingJetPoint :=
    (0 : InwardTraceParameters →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _)
  have h₁ : OuterChartJetSlope n (fun _ : P ↦ (univ : Set InwardTraceParameters))
      (fun _ ↦ univ) fun i z ↦ ((-ε i, z) : OutgoingJetPoint) := by
    refine ((OuterChartJetSlope.const fun i ↦ ((-ε i, 0) : OutgoingJetPoint)).add
      (OuterChartJetSlope.linear (fun _ : P ↦ L) fun _ ↦ le_rfl) (fun _ ↦ isOpen_univ)
        fun _ ↦ subset_rfl).congr (fun _ ↦ isOpen_univ) (fun _ ↦ subset_rfl) fun i z _ ↦ ?_
    change (-ε i, z) = ((-ε i, (0 : InwardTraceParameters)) : OutgoingJetPoint) + (0, z)
    simp
  exact h₁.mono_set (fun _ ↦ subset_univ _) fun _ ↦ subset_univ _

/-- The average of the inward wave between the reference radius and `κ = 1`. -/
theorem average_bounded : OuterChartSlabBounded Y fun i z ↦ ∫ t in (0 : ℝ)..1,
    E.wave i (((-ε i, z) : OutgoingJetPoint) + (t * ε i) • outgoingFlatRadial) := fun n ↦
  ((h.wave n).segment (fun i ↦ isOpen_outerChartNear (h.isOpen i))
    (fun i ↦ convex_outerChartNear (h.convex i)) outgoingFlatRadial).comp_slope
      (ref_slope.prodMk (OuterChartJetSlope.const ε) h.isOpen_slab fun _ ↦ subset_rfl)
      (fun i ↦ isOpen_outerChartSegmentDomain _ (isOpen_outerChartNear (h.isOpen i)))
      (fun _ ↦ subset_rfl) h.isOpen_slab (fun _ ↦ subset_rfl) (fun i _ hz ↦ h.edge_mem i hz)
        fun i _ hz ↦ h.edge_mem i hz

/-- The inward potential at the reference radius. -/
theorem inward_ref (i : P) {z : InwardTraceParameters} (hz : z ∈ outerChartSlab (Y i)) :
    E.inward i (-ε i, z) = E.inward i (0, z) - ε i ^ 2 / 2 - ε i ^ 3 / 2 *
      ∫ t in (0 : ℝ)..1, E.wave i (((-ε i, z) : OutgoingJetPoint) +
        (t * ε i) • outgoingFlatRadial) := by
  have hε := h.small i
  have hm (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ((-ε i + t * ε i, z) : OutgoingJetPoint) ∈ outerChartNear (Y i) := by
    refine ⟨⟨?_, ?_⟩, hz⟩ <;> nlinarith [ht.1, ht.2]
  have hp (t : ℝ) : ((-ε i, z) : OutgoingJetPoint) + (t * ε i) • outgoingFlatRadial =
      (-ε i + t * ε i, z) := by simp [outgoingFlatRadial]
  have hc : ContinuousOn (fun t : ℝ ↦ E.wave i (-ε i + t * ε i, z)) (Icc 0 1) :=
    ((h.wave 0).1 i).continuousOn.comp (by fun_prop) fun t ht ↦ hm t ht
  have hd (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun t ↦ E.inward i (-ε i + t * ε i, z))
        (ε i / 2 * (1 + ε i * E.wave i (-ε i + t * ε i, z)) * ε i) t := by
    rw [uIcc_of_le zero_le_one] at ht
    have h₁ := h.deriv i _ (hm t ht)
    have h₂ : HasDerivAt (fun t : ℝ ↦ -ε i + t * ε i) (ε i) t := by
      simpa using ((hasDerivAt_id t).mul_const (ε i)).const_add (-ε i)
    exact h₁.comp t h₂
  have hi : IntervalIntegrable (fun t : ℝ ↦ E.wave i (-ε i + t * ε i, z))
      MeasureTheory.volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [uIcc_of_le zero_le_one]
  have h₃ := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((intervalIntegrable_const.add (hi.const_mul (ε i))).const_mul (ε i / 2)).mul_const (ε i))
  have h₄ : (∫ t in (0 : ℝ)..1, ε i / 2 * (1 + ε i * E.wave i (-ε i + t * ε i, z)) * ε i) =
      ε i ^ 2 / 2 + ε i ^ 3 / 2 * ∫ t in (0 : ℝ)..1, E.wave i (-ε i + t * ε i, z) := by
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add intervalIntegrable_const (hi.const_mul (ε i)),
      intervalIntegral.integral_const_mul]
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    ring
  rw [h₄] at h₃
  simp only [hp]
  have h₅ : (-ε i + 1 * ε i : ℝ) = 0 := by ring
  have h₆ : (-ε i + 0 * ε i : ℝ) = -ε i := by ring
  rw [h₅, h₆] at h₃
  linear_combination h₃

end OuterChartEntryBounds

end NLW
