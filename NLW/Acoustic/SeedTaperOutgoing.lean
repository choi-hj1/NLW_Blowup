module

public import NLW.Acoustic.SeedTaperPackets
public import NLW.Acoustic.SeedTaperGood
import NLW.Angular.OutgoingPrimitive
import all NLW.Angular.OutgoingIncident
import NLW.Angular.FrameSupport
import all NLW.Angular.LayerSphericalOutgoingPrimitive
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The outgoing primitive in the class of the slices

Section 4.1: the primitive of the outgoing waves in the time direction, in the scaled coordinate `x
= (κ - 1)/ε`. For a translated envelope with values in `[0, 1]` and given derivative bounds,
`2457600 ≤ N` and `0 < Λ`, it has bounded derivatives of every order on `|x| ≤ 2`, for a common
range of `ε`. The packet atlas is treated in `SeedTaperOutgoingGood`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

variable {N Λ : ℕ}

/-- The outgoing primitive of a translated envelope. -/
theorem seedTaperOutgoing_translate (lam : ℝ × ℝ → ℝ) (ε : ℝ) (y : ℝ × ℝ) (z : Lift) :
    layerActualOutgoingPrimitive N Λ (fun a ↦ lam (a + y)) ε z =
      layerActualOutgoingPrimitive N Λ lam ε ((z.1.1, z.1.2 + y), z.2) := by
  unfold layerActualOutgoingPrimitive
  refine Finset.sum_congr rfl fun i _ ↦ congrArg
    ((-2 * outgoingAngularRoot N Λ i (1 + ε * z.1.1) / angularTemporal N i) * ·) ?_
  unfold outgoingAngularPrimitive outgoingIncidentPrimitive anglePrimitive
  have h (θ : ℝ) : outgoingIncidentWave (angularTemporal N i) (angularWaveVector N Λ i)
      (incidentAmplitude N Λ fun a ↦ lam (a + y)) (1 + ε * z.1.1, z.1.2, θ) =
        outgoingIncidentWave (angularTemporal N i) (angularWaveVector N Λ i)
          (incidentAmplitude N Λ lam) (1 + ε * z.1.1, z.1.2 + y, θ) := by
    simp only [outgoingIncidentWave, outgoingFlow, incidentAmplitude,
      sub_add_eq_add_sub]
  simp only [h]

/-- The outgoing primitive on the slices `|x| ≤ 2`: for all envelopes with common
bounds of the derivatives there is a common range of `ε` on which it is smooth,
has bounded derivatives of every order at every chart position, and is periodic
in the two angles. -/
theorem exists_seedTaperOutgoing_jets (hN : 2457600 ≤ N) (hΛ : 0 < Λ) (B : ℕ → ℝ)
    (hB : ∀ j, 0 ≤ B j) :
    ∃ η > 0, ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧ ∀ lam : ℝ × ℝ → ℝ, ContDiff ℝ ∞ lam →
      (∀ y, lam y ∈ Icc (0 : ℝ) 1) → (∀ j y, ‖iteratedFDeriv ℝ j lam y‖ ≤ B j) →
        ∀ ε ∈ Ioc (0 : ℝ) η, ∀ z : Lift, z.1.1 ∈ Icc (-2 : ℝ) 2 →
          ContDiffAt ℝ ∞ (layerActualOutgoingPrimitive N Λ lam ε) z ∧
          (∀ j, ‖iteratedFDeriv ℝ j (layerActualOutgoingPrimitive N Λ lam ε) z‖ ≤ C j) ∧
          ∀ m : ℤ × ℤ, layerActualOutgoingPrimitive N Λ lam ε
            (z + (0, ((m.1 : ℝ) * (2 * Real.pi), (m.2 : ℝ) * (2 * Real.pi)))) =
              layerActualOutgoingPrimitive N Λ lam ε z := by
  let Θ := Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi)
  let Z : Set Lift := (Icc (-2 : ℝ) 2 ×ˢ {(0 : ℝ × ℝ)}) ×ˢ Θ
  have hZ : IsCompact Z :=
    (isCompact_Icc.prod isCompact_singleton).prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨η, hη, C, hC, hbound⟩ :=
    exists_layer_actual_outgoing_primitive_uniform_jets hN hΛ hZ B hB
  obtain ⟨δ, hδ, hreg⟩ := exists_layer_actual_outgoing_primitive_region hN hΛ
  refine ⟨min η (δ / 4), lt_min hη (by positivity), C, hC, ?_⟩
  intro lam hlam hrange hjet ε hε z hz
  have hsmall : 1 + ε * z.1.1 < 1 + δ := by
    have h1 : ε ≤ δ / 4 := hε.2.trans (min_le_right _ _)
    have h2 := mul_le_mul_of_nonneg_left hz.2 hε.1.le
    linarith only [h1, h2, hδ]
  have hper (m : ℤ × ℤ) := layer_outgoing_primitive_eventuallyEq_add_periods (by omega) hΛ hlam
    hsmall (hreg lam hlam hrange) m
  have hπ : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  let m := (toIcoDiv hπ 0 z.2.1, toIcoDiv hπ 0 z.2.2)
  let b : Angles := (((-m.1 : ℤ) : ℝ) * (2 * Real.pi), ((-m.2 : ℤ) : ℝ) * (2 * Real.pi))
  let c : Lift := ((0, -z.1.2), b)
  have hzc : z + c ∈ Z := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · change z.1.1 + 0 ∈ Icc (-2 : ℝ) 2
      rwa [add_zero]
    · change z.1.2 + -z.1.2 ∈ ({(0 : ℝ × ℝ)} : Set (ℝ × ℝ))
      rw [add_neg_cancel]
      exact mem_singleton _
    · exact Ico_subset_Icc_self (by
        simpa only [c, b, m, Prod.snd_add, Prod.fst_add, Int.cast_neg, neg_mul,
          ← sub_eq_add_neg, ← zsmul_eq_mul, zero_add] using sub_toIcoDiv_zsmul_mem_Ico hπ 0 z.2.1)
    · exact Ico_subset_Icc_self (by
        simpa only [c, b, m, Prod.snd_add, Int.cast_neg, neg_mul,
          ← sub_eq_add_neg, ← zsmul_eq_mul, zero_add] using sub_toIcoDiv_zsmul_mem_Ico hπ 0 z.2.2)
  let lam' : ℝ × ℝ → ℝ := fun a ↦ lam (a + z.1.2)
  have hshift : ContDiff ℝ ∞ (fun a : ℝ × ℝ ↦ a + z.1.2) := contDiff_id.add contDiff_const
  obtain ⟨hsm, hj⟩ := hbound lam' (hlam.comp hshift) (fun _ ↦ hrange _)
    (fun j a ↦ by rw [iteratedFDeriv_comp_add_right]; exact hjet _ _)
    ε ⟨hε.1, hε.2.trans (min_le_left _ _)⟩ (z + c) hzc
  have heq : (fun u : Lift ↦ layerActualOutgoingPrimitive N Λ lam' ε (u + c)) =ᶠ[𝓝 z]
      layerActualOutgoingPrimitive N Λ lam ε := by
    refine Filter.EventuallyEq.trans (Eventually.of_forall fun u ↦ ?_) (hper (-m.1, -m.2))
    refine (seedTaperOutgoing_translate lam ε z.1.2 (u + c)).trans
      (congrArg (layerActualOutgoingPrimitive N Λ lam ε) ?_)
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · rfl
    · change u.1.2 + -z.1.2 + z.1.2 = u.1.2 + 0
      rw [neg_add_cancel_right, add_zero]
  have hadd : ContDiffAt ℝ ∞ (fun u : Lift ↦ u + c) z := contDiffAt_id.add contDiffAt_const
  have hcomp := hsm.comp z hadd
  refine ⟨hcomp.congr_of_eventuallyEq heq.symm, fun j ↦ ?_, fun m ↦
    (hper m).self_of_nhds⟩
  have heqj := (heq.iteratedFDeriv ℝ j).eq_of_nhds
  rw [iteratedFDeriv_comp_add_right] at heqj
  rw [← heqj]
  exact hj j

end NLW
