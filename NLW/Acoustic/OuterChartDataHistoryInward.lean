module

public import NLW.Acoustic.OuterChartDataHistoryValue
public import NLW.Acoustic.OuterChartDataLayerPotential
public import NLW.Acoustic.OuterChartDataPacketChoice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The value of the inward potential at `κ = 1` on the large charts

(3.31), (3.26) and Lemma 4.5. For the inward histories, on the disks of radius `5 d₁` about the
packet centers and on the empty charts, the inward potential at `κ = 1` is a mean, `ε²` times the
leading outgoing primitives and `ε³` times a bounded function, and the Laplacian of the mean is `ε²`
times a bounded function. All bounds are uniform over the charts and over the pairs of a small `ε`
and an odd exponent.
-/

public section

noncomputable section

open Set Filter
open scoped BigOperators Topology ContDiff

namespace NLW

local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

/-- The Laplacian in the slow position preserves the class and is additive. -/
theorem SeedTaperClass.outerChart_lap {K : Type*} {W : SeedTaperWindow K} {F : K → Lift → ℝ}
    (hF : SeedTaperClass W F) : SeedTaperClass W (outerChartLap F) :=
  ((hF.dir _).dir _).add ((hF.dir _).dir _)

theorem outerChartLap_add {K : Type*} {W : SeedTaperWindow K} {F G : K → Lift → ℝ}
    (hF : SeedTaperReg W F) (hG : SeedTaperReg W G) {k : K} {q : Lift} (hq : q ∈ W.dom k) :
    outerChartLap (fun k q ↦ F k q + G k q) k q = outerChartLap F k q + outerChartLap G k q := by
  have h (e : Lift) : seedTaperDir e (seedTaperDir e fun k q ↦ F k q + G k q) k q =
      seedTaperDir e (seedTaperDir e F) k q + seedTaperDir e (seedTaperDir e G) k q :=
    (seedTaperDir_congr (W := W) (fun k q hq ↦ seedTaperDir_add hF hG e hq) e k hq).trans
      (seedTaperDir_add (hF.dir e) (hG.dir e) e hq)
  unfold outerChartLap
  rw [h, h]
  ring

theorem outerChartLap_const_mul {K : Type*} {W : SeedTaperWindow K} {F : K → Lift → ℝ}
    (hF : SeedTaperReg W F) (c : K → ℝ) {k : K} {q : Lift} (hq : q ∈ W.dom k) :
    outerChartLap (fun k q ↦ c k * F k q) k q = c k * outerChartLap F k q := by
  have h (e : Lift) : seedTaperDir e (seedTaperDir e fun k q ↦ c k * F k q) k q =
      c k * seedTaperDir e (seedTaperDir e F) k q :=
    (seedTaperDir_congr (W := W) (fun k q hq ↦ seedTaperDir_const_mul hF c e hq) e k hq).trans
      (seedTaperDir_const_mul (hF.dir e) c e hq)
  unfold outerChartLap
  rw [h, h]
  ring

/-- The restrictions of the class to `κ = 1` and the angle zero are bounded with all derivatives
in the slow position. -/
theorem SeedTaperClass.outerChart_plane {K : Type*} {W : SeedTaperWindow K} {F : K → Lift → ℝ}
    (hF : SeedTaperClass W F) (hhi : 0 < W.hi) (hlo : ∀ k, W.lo k ≤ -1) (n : ℕ) :
    OuterChartJetBounded n W.disk W.disk fun k y ↦ F k ((0, y), 0) :=
  (hF.outerChart_slice hhi hlo (by norm_num) n).comp_slope (OuterChartJetSlope.linear (fun _ : K ↦
    ContinuousLinearMap.inl ℝ (ℝ × ℝ) (ℝ × ℝ)) fun _ ↦ le_rfl)
      (fun k ↦ isOpen_outerChartSlab (W.disk_open k)) (fun _ ↦ subset_rfl) W.disk_open
        (fun _ ↦ subset_rfl) (fun _ _ hy ↦ hy) fun _ _ hy ↦ hy

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

/-- The slow coefficients of positive order. -/
@[expose] def outerChartSlowNext (k : H.family.ChartIndex) (q : Lift) : ℝ :=
  ∑ m ∈ Finset.range r, k.1.eps ^ (m + 1) * H.slowPart (m + 1) k q

theorem outerChartSlowNext_class :
    SeedTaperClass H.family.atlas.toSeedTaperWindow H.outerChartSlowNext := by
  refine SeedTaperClass.sum _ fun m hm ↦ ?_
  have h₁ : SeedTaperClass H.family.atlas.toSeedTaperWindow
      fun (k : H.family.ChartIndex) (_ : Lift) ↦ k.1.eps ^ (1 / 2 : ℝ) :=
    seedTaperClass_const (C := 1) fun k ↦ by
      rw [abs_of_pos (Real.rpow_pos_of_pos k.1.eps_pos _)]
      exact Real.rpow_le_one k.1.eps_pos.le (H.scales k.1).eps_le_one (by norm_num)
  refine (h₁.mul (H.slowPart_good (m := m + 1) (by omega) (Finset.mem_range.mp hm)).1).congr
    fun k q _ ↦ ?_
  dsimp only
  rw [← mul_assoc, ← Real.rpow_add k.1.eps_pos, add_sub_cancel, Real.rpow_natCast]

theorem outerChart_slowSum_eq (k : H.family.ChartIndex) (q : Lift) :
    H.slowSum k q = H.slowPart 0 k q + H.outerChartSlowNext k q := by
  unfold slowSum outerChartSlowNext
  rw [Finset.sum_range_succ', pow_zero, one_mul, add_comm]

private theorem slowSum_reg' :
    SeedTaperReg H.family.atlas.toSeedTaperWindow H.slowSum :=
  ((H.slowPart_reg (Nat.zero_le r)).add H.outerChartSlowNext_class.reg).congr
    fun k q _ ↦ H.outerChart_slowSum_eq k q

/-- The Laplacian of the mean of the inward potential at `κ = 1`, divided by `ε²`. -/
@[expose] def outerChartHeatTrace (k : H.family.ChartIndex) (y : ℝ × ℝ) : ℝ :=
  outerChartLap H.slowSum k ((0, y), 0)

/-- (3.26) for the mean of the inward potential at `κ = 1`, uniformly over the charts and over the
pairs of a small `ε` and an odd exponent. -/
theorem outerChart_heat : OuterChartHeat (outerChartScale H.family.atlas) H.family.atlas.disk
    H.outerChartMean H.outerChartHeatTrace := by
  have hr := H.slowSum_reg'
  have h₀ := H.outerChart_zero_mem
  have hq (k : H.family.ChartIndex) {y : ℝ × ℝ} (hy : y ∈ H.family.atlas.disk k) :
      (((0, y), 0) : Lift) ∈ H.family.atlas.dom k := ⟨⟨h₀ k, hy⟩, mem_univ _⟩
  have hm : SeedTaperReg H.family.atlas.toSeedTaperWindow fun k q ↦ k.1.eps ^ 2 * H.slowSum k q :=
    ⟨fun k ↦ contDiffOn_const.mul (hr.smooth k), fun k z hz t s ↦
      congrArg (_ * ·) (hr.per₁ k z hz t s), fun k z hz s t ↦ congrArg (_ * ·) (hr.per₂ k z hz s t)⟩
  refine ⟨fun k y hy ↦ (outerChart_slice_contDiffAt hm h₀ hy).contDiffWithinAt, fun n ↦ ?_,
    fun k y hy ↦ ?_⟩
  · obtain ⟨E, hE, hEe⟩ := H.exists_outerChart_laplacian_slowPart
    refine ((hE.add H.outerChartSlowNext_class.outerChart_lap).outerChart_plane two_pos
      (fun _ ↦ by change (-2 : ℝ) ≤ -1; norm_num) n).congr H.family.atlas.disk_open
        (fun _ ↦ subset_rfl) fun k y hy ↦ ?_
    have h₁ : outerChartLap H.slowSum k ((0, y), 0) = outerChartLap
        (fun k q ↦ H.slowPart 0 k q + H.outerChartSlowNext k q) k ((0, y), 0) := by
      rw [show H.slowSum = fun k q ↦ H.slowPart 0 k q + H.outerChartSlowNext k q from
        funext fun k ↦ funext fun q ↦ H.outerChart_slowSum_eq k q]
    unfold outerChartHeatTrace
    rw [h₁, outerChartLap_add (H.slowPart_reg (Nat.zero_le r)) H.outerChartSlowNext_class.reg
      (hq k hy), ← outerChartSlowLaplacian_slice (H.slowPart_reg (Nat.zero_le r)) h₀ hy, hEe k y hy]
  · have h₁ : outerChartSlowLaplacian (H.outerChartMean k) y =
        outerChartLap (fun k q ↦ k.1.eps ^ 2 * H.slowSum k q) k ((0, y), 0) :=
      outerChartSlowLaplacian_slice hm h₀ hy
    rw [h₁, outerChartLap_const_mul hr (fun k ↦ k.1.eps ^ 2) (hq k hy)]
    exact inv_mul_cancel_left₀ (pow_ne_zero 2 k.1.eps_pos.ne') _

/-- The mean of the inward potential at `κ = 1` has derivatives of polynomial growth. -/
theorem outerChart_mean_growth : OuterChartMeanGrowth (outerChartScale H.family.atlas)
    H.family.atlas.disk H.outerChartMean := by
  intro n
  have h₁ : SeedTaperClass H.family.atlas.toSeedTaperWindow
      fun (k : H.family.ChartIndex) (_ : Lift) ↦ k.1.eps ^ (191 / 64 : ℝ) :=
    seedTaperClass_const (C := 1) fun k ↦ by
      rw [abs_of_pos (Real.rpow_pos_of_pos k.1.eps_pos _)]
      exact Real.rpow_le_one k.1.eps_pos.le (H.scales k.1).eps_le_one (by norm_num)
  have h₂ : SeedTaperClass H.family.atlas.toSeedTaperWindow
      fun (k : H.family.ChartIndex) (_ : Lift) ↦ k.1.eps ^ 3 :=
    seedTaperClass_const (C := 1) fun k ↦ by
      rw [abs_of_pos (pow_pos k.1.eps_pos 3)]
      exact pow_le_one₀ k.1.eps_pos.le (H.scales k.1).eps_le_one
  refine ⟨1, (((h₁.mul H.slowPart_zero_good.1).add
    (h₂.mul H.outerChartSlowNext_class)).outerChart_plane two_pos
      (fun _ ↦ by change (-2 : ℝ) ≤ -1; norm_num) n).congr H.family.atlas.disk_open
        (fun _ ↦ subset_rfl) fun k y _ ↦ ?_⟩
  have h₃ : k.1.eps ^ (191 / 64 : ℝ) * k.1.eps ^ (1 / 64 : ℝ) = k.1.eps ^ 3 := by
    rw [← Real.rpow_add k.1.eps_pos, ← Real.rpow_natCast]
    norm_num
  change k.1.eps ^ 1 * (k.1.eps ^ 2 * H.slowSum k ((0, y), 0)) = _
  dsimp only
  rw [H.outerChart_slowSum_eq, ← mul_assoc (k.1.eps ^ (191 / 64 : ℝ)), h₃]
  ring

/-- The envelopes of the charts of a history satisfy the uniform bounds. -/
theorem outerChart_envelopes : OuterChartEnvelopes (outerChartPacketEnvelope H.family) := by
  obtain ⟨B, hB, henv⟩ := H.envelope_bound
  refine ⟨fun k ↦ ?_, fun k y ↦ ?_, fun m ↦ ⟨B m, fun k y ↦ ?_⟩⟩
  · obtain ⟨u, c | e⟩ := k
    · exact (H.packet u).envelope_smooth c
    · exact contDiff_const
  · obtain ⟨u, c | e⟩ := k
    · exact (H.packet u).envelope_range c y
    · exact ⟨le_rfl, zero_le_one⟩
  · obtain ⟨u, c | e⟩ := k
    · exact henv u c m y
    · change ‖iteratedFDeriv ℝ m (fun _ : ℝ × ℝ ↦ (0 : ℝ)) y‖ ≤ B m
      rw [iteratedFDeriv_fun_zero]
      exact norm_zero.le.trans (hB m)

/-- Section 4.3 and Section 4.1, the choice of `c₀`. For a history through any stage, on all charts
of the packet atlas and uniformly over all pairs of a small `ε` and an odd exponent in the rounding
window, the inward potential has the value at `κ = 1`, the periodicity and the heat trace which are
used for the matching with the outgoing profiles. This holds for every constant `c₀` below a number
which does not depend on the charts and the pairs. It is assumed that `N ≥ 2457600`.
-/
theorem exists_outerChartInwardValue (hNl : 2457600 ≤ N) : ∃ C, 0 ≤ C ∧ ∀ c₀ ≤ -2 - C,
    OuterChartInwardValue H.family H.potential c₀ H.outerChartMean H.outerChartHeatTrace
      H.outerChartRest := by
  obtain ⟨C, hC, hshift⟩ := exists_outerChartShiftChoice H.family hNl hΛ H.outerChart_envelopes
  exact ⟨C, hC, fun c₀ hc ↦
    { one := fun k z hz ↦ H.outerChart_potential_one k hz
      rest_bounded := H.outerChartRest_bounded
      rest_turn := fun k z hz j ↦ H.outerChartRest_turn k hz j
      turn := fun k q hq j ↦ H.outerChart_potential_turn k hq j
      heat_trace := H.outerChart_heat
      shift_le := hshift c₀ hc }⟩

end SeedTaperHistory

end NLW
