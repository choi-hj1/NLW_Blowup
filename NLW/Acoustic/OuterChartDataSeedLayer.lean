module

public import NLW.Acoustic.OuterChartDataSeedFields
public import NLW.Acoustic.OuterChartDataTransition
public import NLW.Acoustic.SeedTaperMoveGraph
public import NLW.Acoustic.SeedTaperExpansion

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The transition layers near the initial radii

Sections 4.2 and 4.3. Tools for restricting the layer construction to a neighbourhood of an initial
radius `R`, with `2 ≤ R` and `R + 1 ≤ hi`: functions of the layer class are bounded with their
derivatives there, and the moving graphs are `-r + Q + c₀ + ε` times a function of the class. The
transition layers are obtained in `OuterChartDataSeedTransition`.
-/

public section

namespace NLW

open Set Filter
open scoped Topology ContDiff

local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

variable {ι K : Type*} {S : SeedTaperAtlas ι K} {T : SeedTaperTraces S} {N Λ : ℕ}
  {lam mean heat : K → ℝ × ℝ → ℝ} {rest : K → InwardTraceParameters → ℝ}

open Classical in
/-- A function on the charts with `ε ≤ ε₀`, extended by zero to all charts, in the
order of the outgoing charts. -/
@[expose] noncomputable def outerChartSeedAt (S : SeedTaperAtlas ι K) (ε₀ : ℝ)
    (F : {k // S.eps (S.base k) ≤ ε₀} → Lift → ℝ) (k : K) (q : OuterChartPoint) : ℝ :=
  if hk : S.eps (S.base k) ≤ ε₀ then F ⟨k, hk⟩ (outerChartLiftPoint q) else 0

theorem outerChartSeedAt_eq {ε₀ : ℝ} {F : {k // S.eps (S.base k) ≤ ε₀} → Lift → ℝ} {k : K}
    (hk : S.eps (S.base k) ≤ ε₀) (q : OuterChartPoint) :
    outerChartSeedAt S ε₀ F k q = F ⟨k, hk⟩ (outerChartLiftPoint q) := dite_eq_left hk

variable {M hi ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi} {hε₀ : ε₀ < 1}

local notation "𝔸" => SeedTaperAtlas.layer S M hi ε₀ hM hhi hε₀

/-- Functions of the layer class are bounded near an initial radius. -/
theorem SeedTaperAtlas.Good.outerChart_band {F : {k // S.eps (S.base k) ≤ ε₀} → Lift → ℝ}
    (hF : (𝔸).Good F) {R t : ℝ} (hR : 2 ≤ R) (hRhi : R + 1 ≤ hi) (ht : t ≤ ε₀) :
    OuterChartBandBounded R (fun k : {k // outerChartScale S k ≤ t} ↦ S.disk k.1)
      fun k ↦ outerChartSeedAt S ε₀ F k.1 := by
  intro n
  let j : {k // outerChartScale S k ≤ t} → {k // S.eps (S.base k) ≤ ε₀} :=
    fun k ↦ ⟨k.1, k.2.trans ht⟩
  have h₁ := (hF.1.outerChart_bounded (lo := R - 1) (hi := R + 1)
    (fun k ↦ by linarith [(𝔸).lo_lt k]) hRhi n).reindex j
  have h₂ : (fun k : {k // outerChartScale S k ≤ t} ↦ outerChartSeedAt S ε₀ F k.1) =
      fun k q ↦ F (j k) (outerChartLiftPoint q) :=
    funext fun k ↦ funext fun q ↦ outerChartSeedAt_eq (k.2.trans ht) q
  rw [h₂]
  exact h₁

/-- The points near an initial radius belong to the domain of the layer. -/
theorem outerChartBand_mem_layer {k : {k // S.eps (S.base k) ≤ ε₀}} {R : ℝ} (hR : 2 ≤ R)
    (hRhi : R + 1 ≤ hi) {q : OuterChartPoint} (hq : q ∈ outerChartBand R (S.disk k.1)) :
    outerChartLiftPoint q ∈ (𝔸).dom k := by
  refine ⟨⟨⟨?_, hq.1.2.trans_le hRhi⟩, hq.2⟩, mem_univ _⟩
  have h₁ : (𝔸).lo k < -1 := (𝔸).lo_lt k
  have h₂ : R - 1 < q.1 := hq.1.1
  change (𝔸).lo k < q.1
  linarith

/-- The part of order `ε` of the moving graphs. -/
@[expose] noncomputable def outerChartSeedLower (T : SeedTaperTraces S) (ε₀ : ℝ)
    (k : {k // S.eps (S.base k) ≤ ε₀}) (q : Lift) : ℝ :=
  -q.1.1 * S.evalAt (seedTaperAvg 0 (seedTaperDir ((1, 0), 0) T.outgoing))
    (SeedTaperTraces.outArg S) k q + S.traceAt ε₀ T.correction k q

theorem outerChartSeedLower_good (h : T.Small M hi ε₀ hM hhi hε₀) :
    (𝔸).Good (outerChartSeedLower T ε₀) :=
  ((𝔸).good_radius.neg.mul (h.out_good (T.outgoing_good.dirR.avg 0))).add
    (T.correction_good.traceAt T.lo_eq)

/-- The moving graphs as `-r + Q + c₀ + ε` times a bounded function. -/
theorem outerChartSeed_rise_eq (h : T.Small M hi ε₀ hM hhi hε₀)
    {k : {k // S.eps (S.base k) ≤ ε₀}} {q : Lift} (hq : q ∈ (𝔸).dom k) :
    T.rise ε₀ k q = -q.1.1 + T.outgoing k.1 ((0, q.1.2), q.2) + T.shift +
      S.eps (S.base k.1) * outerChartSeedLower T ε₀ k q := by
  have h₁ := SeedTaperAtlas.evalAt_eq_add T.outgoing_good h.outArg_mem hq
  have h₂ : S.traceAt ε₀ T.outgoing k q = T.outgoing k.1 ((0, q.1.2), q.2) := rfl
  unfold SeedTaperTraces.rise outerChartSeedLower
  rw [h₁, h₂]
  unfold SeedTaperTraces.outArg
  ring

end NLW
