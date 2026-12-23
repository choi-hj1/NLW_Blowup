module

public import NLW.Acoustic.OuterChartDataSeedTransition
public import NLW.Acoustic.OuterChartDataPlanar
public import NLW.Acoustic.OuterChartDataRise

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The graphs of the outgoing problem and the graphs of the layer

Section 4.1, (4.8), and Lemma 3.10. The constant `c₀` and the correction `B₁` of the layer
construction (Lemma 3.10) are used for the graphs of the outgoing problem. The correction is bounded
with all derivatives over the charts and is a function on the angle torus. Near the initial sections
the two families of graphs agree, assuming `OuterChartSeedLink`.
-/

public section

namespace NLW

open Set Filter
open scoped Topology ContDiff

local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

/-- Functions of the slow position and the angles with bounded derivatives are
bounded in the scaled letters. -/
theorem outerBounded_of_slow {P : Type*} {ε : P → ℝ} {Ω : P → Set OuterChartPoint}
    {G : P → InwardTraceParameters → ℝ} (hε : ∀ i, |ε i| ≤ 1) (hs : ∀ i, ContDiff ℝ ∞ (G i))
    (hb : ∀ k : ℕ, ∃ C, ∀ i z, ‖iteratedFDeriv ℝ k (G i) z‖ ≤ C) (n : ℕ) :
    OuterBounded n ε Ω fun i z ↦ G i z.2 := by
  choose C hC using hb
  refine ⟨fun i ↦ (hs i).comp contDiff_snd, ∑ k ∈ Finset.range (n + 1), |C k| * 8 ^ k,
    fun w hw i z _ ↦ ?_⟩
  have hl (c : Option BootLetter) : ‖outerScaledLetter (ε i) c‖ ≤ 8 := by
    cases c with
    | none =>
      refine max_le ?_ ?_
      · change |ε i| ≤ 8
        linarith [hε i]
      · change ‖(0 : InwardTraceParameters)‖ ≤ 8
        rw [norm_zero]
        norm_num
    | some j =>
      refine max_le ?_ (norm_outerChartDirection_le j)
      change ‖(0 : ℝ)‖ ≤ 8
      rw [norm_zero]
      norm_num
  have h₁ := abs_outerChartWord_le_iteratedFDeriv ((hs i).comp contDiff_snd) w hl z
  have h₂ := outerChart_norm_iteratedFDeriv_affine_le (hs i)
    (ContinuousLinearMap.snd ℝ ℝ InwardTraceParameters) (ContinuousLinearMap.opNorm_le_bound _
      zero_le_one fun q ↦ by
        rw [one_mul]
        exact norm_snd_le q) 0 w.length z
  simp only [add_zero, ContinuousLinearMap.coe_snd'] at h₂
  refine h₁.trans ((mul_le_mul_of_nonneg_right (h₂.trans ((hC _ i _).trans (le_abs_self _)))
    (by positivity)).trans ?_)
  exact Finset.single_le_sum (f := fun k ↦ |C k| * (8 : ℝ) ^ k) (fun _ _ ↦ by positivity)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hw))

variable {ι K P : Type*} {S : SeedTaperAtlas ι K} {T : SeedTaperTraces S} {N Λ : ℕ}
  {lam mean heat : K → ℝ × ℝ → ℝ} {rest : K → InwardTraceParameters → ℝ}

/-- The correction `B₁` as a function of the slow position and the angles. -/
@[expose] noncomputable def outerChartSeedCorrection (T : SeedTaperTraces S) (k : K)
    (z : InwardTraceParameters) : ℝ := T.correction k ((0, z.1), z.2)

theorem outerChartSeedCorrection_bounded (T : SeedTaperTraces S) :
    OuterChartSlabBounded S.disk (outerChartSeedCorrection T) :=
  T.correction_good.1.outerChart_slice (r := 0) (by rw [T.hi_eq]; norm_num) (lo' := -2)
    (fun k ↦ (T.lo_eq k).le) (by norm_num)

theorem outerChartSeedCorrection_turn (T : SeedTaperTraces S) (k : K)
    {z : InwardTraceParameters} (hz : z ∈ outerChartSlab (S.disk k)) (j : Fin 2) :
    outerChartSeedCorrection T k (z + (outerChartTurn j).2) = outerChartSeedCorrection T k z := by
  have h := T.correction_good.reg.outerChart_turn k (outerChartZero_mem_dom T hz) j
  have h₁ : ((0, z) : OutgoingJetPoint) + outerChartTurn j = (0, z + (outerChartTurn j).2) :=
    Prod.ext (add_zero _) rfl
  rw [h₁] at h
  exact h

/-- The constant `c₀`, the correction `B₁` cut off in the slow position, and a clamp, as the data of
a graph of the outgoing problem. -/
@[expose] noncomputable def outerChartSeedShift (T : SeedTaperTraces S) (c : ℝ × ℝ → ℝ)
    (σ : ℝ → ℝ) (k : K) : OuterChartShift where
  c₀ := T.shift
  H z := outerChartCut c (outerChartSeedCorrection T k) z.2
  σ := σ

/-- Section 4.1, the choice of `c₀` and `B₁`: the graphs of the layer construction satisfy the
bounds for the graphs of the outgoing problem. The clamps are the identity for `ε² ≤ s ≤ 13 / 8`.
The bounds are uniform over the family. -/
theorem OuterChartSeedLink.shift_bounds (h : OuterChartSeedLink T N Λ lam mean heat rest)
    (j : P → K) {Y₁ : P → Set (ℝ × ℝ)} {χ : P → ℝ × ℝ → ℝ}
    (hc : OuterChartCutoffs Y₁ (fun p ↦ S.disk (j p)) χ) {I : P → OuterChartInput} (hl : ∀ p, (I p).lam = lam (j p)) {σ : P → ℝ → ℝ}
    (hσ : ∀ p, OuterChartClamp (outerChartScale S (j p) ^ 2) (σ p)) :
    OuterChartShiftBounds N Λ (fun p ↦ outerChartScale S (j p))
      (fun p ↦ outerChartScale S (j p) ^ 2) I fun p ↦ outerChartSeedShift T (χ p) (σ p) (j p) where
  clamp := hσ
  const := ⟨|T.shift|, fun _ ↦ le_rfl⟩
  H n := by
    have hY := fun p ↦ S.disk_open (j p)
    have hb : OuterChartSlabBounded (fun p ↦ S.disk (j p)) fun p ↦
        outerChartSeedCorrection T (j p) := fun k ↦
      (outerChartSeedCorrection_bounded T k).reindex j
    refine outerBounded_of_slow (fun p ↦ ?_) (fun p ↦ hc.contDiff_cut hY p ((hb 0).1 p))
      (hc.cut_bounded hY hb) n
    rw [abs_of_pos (outerChartScale_mem S _).1]
    exact (outerChartScale_mem S _).2
  periodic p := by
    have hp := OuterChartCutoffs.cut_periodic (χ p) (Y := S.disk (j p))
      (f := outerChartSeedCorrection T (j p)) (fun y hy ↦ (hc.eq_zero _ y hy).eq_of_nhds)
      (fun y hy t s ↦ by
        have h₁ := outerChartSeedCorrection_turn T (j p) (z := (y, (s, t))) hy 0
        have e : ((y, (s, t)) : InwardTraceParameters) + (outerChartTurn 0).2 =
            (y, (s + 2 * Real.pi, t)) := by simp [outerChartTurn]
        rwa [e] at h₁) fun y hy s t ↦ by
        have h₁ := outerChartSeedCorrection_turn T (j p) (z := (y, (s, t))) hy 1
        have e : ((y, (s, t)) : InwardTraceParameters) + (outerChartTurn 1).2 =
            (y, (s, t + 2 * Real.pi)) := by simp [outerChartTurn]
        rwa [e] at h₁
    exact ⟨fun _ y b ↦ hp.first y b, fun _ y a ↦ hp.second y a⟩
  top p z hz := by
    have hε := outerChartScale_mem S (j p)
    have hs : outerChartShape N Λ (outerChartScale S (j p)) (I p) (σ p) z =
        outerPrimitive (10 * N) (outerChartScale S (j p))
          (outerChartFlatSource N Λ (lam (j p)) (outerChartScale S (j p))) z := by
      refine outerChart_outerPrimitive_congr hε.1.ne' fun θ ↦ ?_
      unfold outerChartSource outerChartRadius outerChartFlatSource
      rw [(hσ p).eq z.1 (Ioo_subset_Icc_self hz)]
      unfold outerChartLead
      rw [hl]
      rfl
    change outerChartShape N Λ _ (I p) (σ p) z + T.shift ≤ -2
    rw [hs]
    exact h.shift_le (j p) z ⟨(pow_pos hε.1 2).trans hz.1, hz.2⟩

/-- Near an initial section the graph of the layer construction is `-r + Q^out(ε² r) + c₀ + ε B₁`.
-/
theorem OuterChartSeedLink.seed_graph (h : OuterChartSeedLink T N Λ lam mean heat rest)
    {M hi ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi} {hε₀ : ε₀ < 1} (hs : T.Small M hi ε₀ hM hhi hε₀)
    {k : K} (hk : S.eps (S.base k) ≤ ε₀) {R : ℝ} (hR : 2 ≤ R) (hRhi : R + 1 ≤ hi)
    {q : OuterChartPoint} (hq : q ∈ outerChartBand R (S.disk k)) :
    outerChartSeedAt S ε₀ (T.rise ε₀) k q = -q.1 + outerPrimitive (10 * N) (outerChartScale S k)
      (outerChartFlatSource N Λ (lam k) (outerChartScale S k))
        (outerChartScale S k ^ 2 * q.1, q.2) + T.shift +
          outerChartScale S k * outerChartSeedCorrection T k q.2 := by
  have hd := outerChartBand_mem_layer (k := ⟨k, hk⟩) (hM := hM) (hhi := hhi) (hε₀ := hε₀)
    hR hRhi hq
  have hr₀ : 0 < q.1 := by linarith [hq.1.1]
  have h₁ := h.outgoing_eq k (seedTaperGraphMap
    (SeedTaperTraces.outArg S (ε₀ := ε₀) ⟨k, hk⟩) (outerChartLiftPoint q))
      ⟨⟨hs.outArg_mem ⟨k, hk⟩ _ hd, hq.2⟩, mem_univ _⟩ (by
        change -(S.eps (S.base k) * q.1) < 0
        exact neg_neg_of_pos (mul_pos (S.eps_pos _) hr₀))
  have h₂ : -(outerChartScale S k * -(S.eps (S.base k) * q.1)) =
      outerChartScale S k ^ 2 * q.1 := by
    unfold outerChartScale
    ring
  rw [outerChartSeedAt_eq hk]
  change -q.1 + T.outgoing k (seedTaperGraphMap (SeedTaperTraces.outArg S (ε₀ := ε₀) ⟨k, hk⟩)
    (outerChartLiftPoint q)) + T.shift + S.eps (S.base k) * T.correction k ((0, q.2.1), q.2.2) = _
  rw [h₁]
  change -q.1 + outerPrimitive (10 * N) (outerChartScale S k) _
    (-(outerChartScale S k * -(S.eps (S.base k) * q.1)), (q.2.1, q.2.2)) + _ + _ = _
  rw [h₂]
  rfl

end NLW
