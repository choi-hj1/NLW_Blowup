module

public import NLW.Acoustic.OuterChartDataLeadOne
public import NLW.Acoustic.OuterChartDataPacketLink
public import NLW.Acoustic.SeedTaperInwardWave
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The inward potential of a history at `κ = 1`

Section 3.4, (3.31) and Section 4.3. On every chart of the packet atlas, the inward potential of a
history at `κ = 1` is `ε²` times the sum of the slow coefficients, plus `ε²` times the sum of the
leading outgoing primitives, plus `ε³` times a function of the class. The tapers are one on the
supports of the envelopes.
-/

public section

noncomputable section

open Set Filter
open scoped BigOperators Topology ContDiff

namespace NLW

open InwardSequenceStage

local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

private theorem leadOne_eq_zero {lam : ℝ × ℝ → ℝ} {y : ℝ × ℝ} (h : lam y = 0) (θ : ℝ × ℝ) :
    outerChartLeadOne N Λ lam y θ = 0 := by
  unfold outerChartLeadOne incidentAmplitude
  rw [h]
  simp only [mul_zero, zero_div, zero_mul, Finset.sum_const_zero]

private theorem envelope_or_taper {u : H.Index} {c : Fin (H.packet u).count} {q : Lift}
    (hq : q.1.2 ∈ H.family.atlas.disk ⟨u, .inl c⟩) :
    (H.packet u).envelope c q.1.2 = 0 ∨ H.family.taper ⟨u, .inl c⟩ q = 1 := by
  by_cases h : q.1.2 ∈ tsupport ((H.packet u).envelope c)
  · right
    have hJ : 0 < u.radius := (H.scales u).radius_pos
    have h₁ := (H.packet u).envelope_inside_taper c q.1.2 h
    apply radialCutoff_eq_one
    have h₂ : (H.family.atlas.point ⟨u, .inl c⟩ q.1.2 : Space) =
        (u.radius)⁻¹ • frameChart ((H.packet u).centers c) u.radius q.1.2 :=
      H.family.atlas.coe_point hq
    have h₃ : (H.family.atlas.point ⟨u, .inl c⟩ q.1.2 : Space) -
        ((H.packet u).centers c : Space) = (u.radius)⁻¹ • (frameChart ((H.packet u).centers c)
          u.radius q.1.2 - u.radius • ((H.packet u).centers c : Space)) := by
      rw [h₂, smul_sub, smul_smul, inv_mul_cancel₀ hJ.ne', one_smul]
    change ‖(H.family.atlas.point ⟨u, .inl c⟩ q.1.2 : Space) -
      ((H.packet u).centers c : Space)‖ ≤ 3 * u.packetScale / u.radius
    rw [h₃, norm_smul, norm_inv, Real.norm_of_nonneg hJ.le, inv_mul_le_iff₀ hJ,
      mul_div_cancel₀ _ hJ.ne', ← dist_eq_norm]
    exact h₁.le
  · exact Or.inl (image_eq_zero_of_notMem_tsupport h)

/-- The tapered first fast coefficient at `κ = 1` is the sum of the leading outgoing primitives at
`κ = 1` with the envelope of the chart. -/
theorem outerChart_fastFirst_one (k : H.family.ChartIndex) {y : ℝ × ℝ}
    (hy : y ∈ H.family.atlas.disk k) (θ : ℝ × ℝ) : H.fastFirst k ((0, y), θ) =
      outerChartPrimitiveSum N Λ (outerChartPacketEnvelope H.family k)
        (outerChartScale H.family.atlas k) 1 (y, θ) := by
  rw [outerChartPrimitiveSum_one]
  obtain ⟨u, c | e⟩ := k
  · have ha : u.start ≤ 1 := (H.start_mem u).2.le
    let z : profileDomain u.start := ⟨(1, y), ha, mem_univ _⟩
    have h₁ : ((H.stage u r).fast () c 0).representative (1, y) =
        ((H.profile u c).F0 z : WaveLattice → ℂ) := by
      rw [((H.history u).bounds r le_rfl).leading () c]
      exact funext ((H.profile u c).F0.representative_apply z)
    have h₂ : H.axialPoint ⟨u, .inl c⟩ ((0, y), θ) = ((1, 0), (y, θ)) := by
      refine Prod.ext (Prod.ext ?_ rfl) rfl
      change 1 + u.eps * 0 = 1
      rw [mul_zero, add_zero]
    have h₃ : H.axialEval H.axialFirst ⟨u, .inl c⟩ ((0, y), θ) =
        outerChartLeadOne N Λ ((H.packet u).envelope c) y θ := by
      unfold axialEval
      rw [h₂]
      change (latticeReconstruct (incidentLabels hN hΛ).d
        (((H.stage u r).fast () c 0).representative (1, y)) θ 0).re = _
      rw [h₁, (H.profile u c).reconstruct_F0 z]
      exact incidentPrimitive_one_re hN hΛ _ y θ
    change H.family.taper ⟨u, .inl c⟩ ((0, y), θ) * H.axialEval H.axialFirst ⟨u, .inl c⟩
      ((0, y), θ) = outerChartLeadOne N Λ ((H.packet u).envelope c) y θ
    rw [h₃]
    rcases H.envelope_or_taper (q := ((0, y), θ)) hy with h₄ | h₄
    · rw [leadOne_eq_zero h₄, mul_zero]
    · rw [h₄, one_mul]
  · change (0 : ℝ) * _ = outerChartLeadOne N Λ (fun _ ↦ 0) y θ
    rw [zero_mul, leadOne_eq_zero rfl]

/-- The mean of the inward potential at `κ = 1`: `ε²` times the sum of the slow coefficients. -/
@[expose] def outerChartMean (k : H.family.ChartIndex) (y : ℝ × ℝ) : ℝ :=
  k.1.eps ^ 2 * H.slowSum k ((0, y), 0)

/-- The remainder of the inward potential at `κ = 1`, divided by `ε³`. -/
@[expose] def outerChartRest (k : H.family.ChartIndex) (z : InwardTraceParameters) : ℝ :=
  H.fastNext k ((0, z.1), z.2)

/-- Section 4.3: the inward potential at `κ = 1` on the charts. -/
theorem outerChart_potential_one (k : H.family.ChartIndex) {z : InwardTraceParameters}
    (hz : z ∈ outerChartSlab (H.family.atlas.disk k)) : H.potential k ((1, z.1), z.2) =
      H.outerChartMean k z.1 + outerChartScale H.family.atlas k ^ 2 *
        outerChartPrimitiveSum N Λ (outerChartPacketEnvelope H.family k)
          (outerChartScale H.family.atlas k) 1 z +
            outerChartScale H.family.atlas k ^ 3 * H.outerChartRest k z := by
  have h₁ := H.potential_eq (k := k) (q := ((0, z.1), z.2)) hz
  have h₂ : 1 + k.1.eps * (0 : ℝ) = 1 := by rw [mul_zero, add_zero]
  have h₃ : H.radialPotential k.1 1 = 0 := inwardRadialPotential_one _ _ _
  dsimp only at h₁
  rw [h₂, h₃, zero_add, H.correction_eq, H.outerChart_fastFirst_one k hz] at h₁
  have h₄ : H.slowSum k ((0, z.1), z.2) = H.slowSum k ((0, z.1), 0) := rfl
  rw [h₁, h₄]
  unfold outerChartMean outerChartRest
  change _ = k.1.eps ^ 2 * _ + k.1.eps ^ 2 * _ + k.1.eps ^ 3 * _
  ring

/-- The remainder is bounded with all derivatives, uniformly over the charts and the pairs of a
small `ε` and an odd exponent in the window. -/
theorem outerChartRest_bounded : OuterChartSlabBounded H.family.atlas.disk H.outerChartRest :=
  H.fastNext_good.1.outerChart_slice (r := 0) (by change (0 : ℝ) < 2; norm_num) (lo' := -2)
    (fun _ ↦ le_rfl) (by norm_num)

private theorem zero_dom (k : H.family.ChartIndex) {z : InwardTraceParameters}
    (hz : z ∈ outerChartSlab (H.family.atlas.disk k)) :
    outerChartLiftPoint ((0, z) : OutgoingJetPoint) ∈ H.family.atlas.dom k :=
  ⟨⟨⟨by change (-2 : ℝ) < 0; norm_num, by change (0 : ℝ) < 2; norm_num⟩, hz⟩, mem_univ _⟩

theorem outerChartRest_turn (k : H.family.ChartIndex) {z : InwardTraceParameters}
    (hz : z ∈ outerChartSlab (H.family.atlas.disk k)) (j : Fin 2) :
    H.outerChartRest k (z + (outerChartTurn j).2) = H.outerChartRest k z := by
  have h₁ := H.fastNext_good.reg.outerChart_turn k (H.zero_dom k hz) j
  have h₂ : ((0, z) : OutgoingJetPoint) + outerChartTurn j = (0, z + (outerChartTurn j).2) :=
    Prod.ext (add_zero _) rfl
  rwa [h₂] at h₁

/-- The inward potential near `κ = 1` is a function on the angle torus. -/
theorem outerChart_potential_turn (k : H.family.ChartIndex) {q : Lift}
    (hq : q ∈ H.family.atlas.dom k) (j : Fin 2) : H.potential k
      ((1 + outerChartScale H.family.atlas k * q.1.1, q.1.2), q.2 + (outerChartTurn j).2.2) =
        H.potential k ((1 + outerChartScale H.family.atlas k * q.1.1, q.1.2), q.2) := by
  let x : OutgoingJetPoint := (q.1.1, (q.1.2, q.2))
  have hx : outerChartLiftPoint x = q := rfl
  have h₁ := H.potential_eq (k := k) (q := (q.1, q.2 + (outerChartTurn j).2.2)) hq.1.2
  have h₂ := H.potential_eq (k := k) (q := q) hq.1.2
  have ht (F : H.family.ChartIndex → Lift → ℝ)
      (hF : SeedTaperReg H.family.atlas.toSeedTaperWindow F) :
      F k (q.1, q.2 + (outerChartTurn j).2.2) = F k q := by
    have h₃ := hF.outerChart_turn k (x := x) hq j
    have h₄ : outerChartLiftPoint (x + outerChartTurn j) =
        (q.1, q.2 + (outerChartTurn j).2.2) :=
      Prod.ext (Prod.ext (add_zero _) (add_zero _)) rfl
    rwa [h₄] at h₃
  have h₅ : H.correction k (q.1, q.2 + (outerChartTurn j).2.2) = H.correction k q := by
    rw [H.correction_eq, H.correction_eq, ht _ H.fastFirst_good.reg, ht _ H.fastNext_good.reg]
    rfl
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  rw [h₅]

end SeedTaperHistory

end NLW
