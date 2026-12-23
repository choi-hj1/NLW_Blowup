module

public import NLW.Acoustic.SeedStageUniform
public import NLW.Acoustic.SeedStageShrink
public import NLW.Acoustic.SeedTaperActual
public import NLW.Acoustic.SeedInnerBounds
public import NLW.Acoustic.OuterExactQuietWave
import all NLW.Acoustic.SeedTaperActual
import NLW.Acoustic.SeedTaperSign
import NLW.Acoustic.SeedTaperOutgoingWave
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounds of the traces which are chosen before the length of the history

Section 3.4 ((3.30), (3.33), (3.26), Lemma 3.10) and Section 4.1. The accuracies of the final
comparison are chosen after the constants of the comparisons, and the length of the inward history
is chosen after the accuracies. So these constants must not depend on the length. Here one sequence
`B` and the explicit number `c = aStar / (4 Λ² N)` bound the traces of the histories of all lengths.
Only the range of `ε` depends on the length.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "MixedLetter" => AcousticMixedLetter

private theorem traceBound_zero {ι K : Type*} (S : SeedTaperAtlas ι K) {B : ℕ → ℝ} (hB : ∀ n, 0 ≤ B n) :
    S.SeedInnerTraceBound B fun _ _ ↦ 0 := by
  have h (w : List MixedLetter) : S.seedInnerWord (fun _ _ ↦ (0 : ℝ)) w = fun _ _ ↦ 0 := by
    have hd (e : Lift) : seedTaperDir e (fun (_ : K) (_ : Lift) ↦ (0 : ℝ)) = fun _ _ ↦ 0 := by
      funext k q
      change fderiv ℝ (fun _ : Lift ↦ (0 : ℝ)) q e = 0
      rw [fderiv_const_apply, zero_apply]
    induction w with
    | nil => rfl
    | cons l w ih =>
      change S.seedInnerLetter l (S.seedInnerWord _ w) = _
      rw [ih]
      match l with
      | none => exact hd _
      | some (.inl i) =>
        funext k q
        change 2 * Real.pi * seedTaperDir (0, if i = 0 then (1, 0) else (0, 1)) (fun _ _ ↦ (0 : ℝ)) k q = 0
        rw [hd, mul_zero]
      | some (.inr i) =>
        funext k q
        change fderiv ℝ (fun _ : Lift ↦ (0 : ℝ)) q _ = 0
        rw [fderiv_const_apply, zero_apply]
  exact fun n ↦ ⟨1, one_pos, fun k _ y _ α w _ ↦ by rw [h w, abs_zero]; exact hB n⟩

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  {H : SeedTaperHistory hN hΛ aStar d r} {Be : ℕ → ℝ}

/-- The traces of a history for the moving graphs with the constant `c₀`. The velocity, the errors
of the velocity and of its slope and the outgoing primitive are those of the history, the charge and
the gap are defined by them. -/
@[expose] def HasTraces.seedStageTraces (h : H.HasTraces Be) (hNl : 56033280 ≤ N) (hB : ∀ j, 0 ≤ Be j)
    (c₀ : ℝ) : SeedTaperTraces H.family.atlas :=
  let I := H.inwardTraces hNl h.ell_pos h.outgoing h.mean_lower c₀
  SeedTaperProfiles.traces
    { wave := H.wave
      outgoing := H.family.outgoing
      inward := H.potential
      value := H.value
      slope := H.slopeError
      curvature := H.family.outgoingCurvature
      shift := c₀
      lo_eq := fun _ ↦ rfl
      hi_eq := rfl
      wave_good := I.wave_good
      outgoing_good := h.outgoing
      value_good := I.value_good
      slope_good := I.slope_good
      curvature_good := (H.family.outgoing_curvature hNl hΛ h.outgoing hB h.envelope).1
      inward_smooth := I.smooth
      inward_eq := I.velocity_eq
      value_zero := I.value_zero
      value_eq := I.value_eq
      slope_eq := I.slope_eq
      curvature_eq := (H.family.outgoing_curvature hNl hΛ h.outgoing hB h.envelope).2
      exists_mean_lower := I.exists_mean_lower }

theorem HasTraces.seedStageTraces_quiet (h : H.HasTraces Be) (hNl : 56033280 ≤ N) (hB : ∀ j, 0 ≤ Be j)
    (c₀ : ℝ) : H.OuterExactQuietTraces (h.seedStageTraces hNl hB c₀) 0 :=
  ⟨rfl, rfl, fun k q ↦ by
    change H.wave k q = _
    rw [mul_zero, sub_zero]⟩

end SeedTaperHistory

namespace SeedStageHistories

open SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} (E : SeedStageHistories hN hΛ aStar d)

/-- The lower bound of the mean tilt. -/
@[expose] def lower (_ : SeedStageHistories hN hΛ aStar d) : ℝ := aStar / ((Λ : ℝ) ^ 2 * N) / 4

variable {E} {Be B : ℕ → ℝ} {c₀ : ℝ} {r : ℕ} {η : ℝ} {hη : 0 < η}

/-- Lemma `sign` on a small range of `ε`, which depends on the length. -/
private theorem exists_range (hd : 0 < d) (hNl : 56033280 ≤ N) (ha : 0 < aStar)
    (he : ∀ u k j x, ‖iteratedFDeriv ℝ j ((E.packet u).envelope k) x‖ ≤ Be j) (c₀ : ℝ) {m : ℕ} (hm : 4 ≤ m)
    (hcore : inwardCoreResidualStage 0 3 ≤ 2 * m - 2) : ∃ η₀ > (0 : ℝ), ∀ (η : ℝ) (hη : 0 < η), η ≤ η₀ →
      ((E.level (2 * m - 2)).shrink η hη).HasTraces Be ∧
        ∀ k, ∀ q ∈ ((E.level (2 * m - 2)).shrink η hη).family.atlas.dom k,
          E.lower ≤ seedTaperMean (E.seedStageTilt (2 * m - 2) c₀)
            ((E.level (2 * m - 2)).seedStageEmbed hη k) q := by
  have hΛ₁ : (0 : ℝ) < Λ := Nat.cast_pos.2 (zero_lt_four.trans_le hΛ)
  have hN₁ : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hℓ : 0 < seedTaperEll N Λ aStar := by
    unfold seedTaperEll
    positivity
  let H := E.level (2 * m - 2)
  have ho : H.family.atlas.Good H.family.outgoing := E.outgoing_good
  obtain ⟨η₀, hη₀, hlow⟩ := H.exists_mean_tiltBase_lower hd hNl ha hm rfl hcore ho
  refine ⟨η₀, hη₀, fun η hη hηη ↦ ⟨⟨hℓ, fun u ↦ he (u.embed (min_le_left _ _)),
    seedStageShrink_good (fun k ↦ seedStageShrink_outgoing k) ho,
    ⟨E.lower, by unfold lower; positivity, H.mean_lower_shrink hη fun k hk ↦ hlow k (hk.trans_le hηη)⟩⟩,
    fun k q hq ↦ ?_⟩⟩
  exact (hlow _ ((seedStageEmbed_lt k).trans_le hηη) q (seedStageEmbed_dom hq)).trans_eq
    (H.mean_tiltBase_shift hNl hℓ ho c₀ (seedStageEmbed_dom hq)).symm

variable (L : E.LevelBounds c₀ B r) (h : ((E.level r).shrink η hη).HasTraces Be)
  (hlow : ∀ k, ∀ q ∈ ((E.level r).shrink η hη).family.atlas.dom k, E.lower ≤
    seedTaperMean (E.seedStageTilt r c₀) ((E.level r).seedStageEmbed hη k) q)
  (hNl : 56033280 ≤ N) (hBe : ∀ j, 0 ≤ Be j)

private theorem gap_eq (k : ((E.level r).shrink η hη).family.ChartIndex) :
    (h.seedStageTraces hNl hBe c₀).gap k =
      seedTaperMean (E.seedStageTilt r c₀) ((E.level r).seedStageEmbed hη k) :=
  seedStageShrink_mean (fun k ↦ seedStageShrink_tilt c₀ k) k

private theorem correction_eq (k : ((E.level r).shrink η hη).family.ChartIndex) :
    (h.seedStageTraces hNl hBe c₀).correction k = fun q ↦
      -seedTaperTimeInv E.seedStageAtlas.time (E.seedStageTilt r c₀) ((E.level r).seedStageEmbed hη k) q :=
  funext fun q ↦ congrArg Neg.neg
    (congrFun (seedStageShrink_timeInv (fun k ↦ seedStageShrink_tilt c₀ k) E.seedStageAtlas.time k) q)

include L hlow in
/-- The word bounds at `κ = 1` for the traces of one history. -/
private theorem innerBounds (hB : ∀ n, 0 ≤ B n) :
    (h.seedStageTraces hNl hBe c₀).SeedInnerBounds B E.lower := by
  have hz (k : ((E.level r).shrink η hη).family.ChartIndex) {y : ℝ × ℝ}
      (hy : y ∈ ((E.level r).shrink η hη).family.atlas.disk k) (α : Angles) :
      (((0, y), α) : Lift) ∈ ((E.level r).shrink η hη).family.atlas.dom k :=
    ⟨⟨⟨by change (-2 : ℝ) < 0; norm_num, by change (0 : ℝ) < 2; norm_num⟩, hy⟩, mem_univ _⟩
  refine
    { outgoing := seedStageShrink_traceBound (fun k ↦ seedStageShrink_outgoing k) L.outgoing.trace
      wave := seedStageShrink_traceBound (fun k ↦ seedStageShrink_wave k) L.wave.trace
      charge := seedStageShrink_traceBound (fun k ↦ seedStageShrink_charge k) L.charge.trace
      chargeInv := seedStageShrink_traceBound
        (fun k ↦ seedStageShrink_timeInv (fun k ↦ seedStageShrink_charge k) _ k) L.chargeInv.trace
      slope := seedStageShrink_traceBound (fun k ↦ seedStageShrink_slopeError k) L.slope.trace
      outgoingSlope := traceBound_zero _ hB
      correction := seedStageShrink_traceBound (correction_eq h hNl hBe) L.correction.trace
      gap := seedStageShrink_traceBound (gap_eq h hNl hBe) L.gap.trace
      gap_slow := ?_
      gap_lower := ⟨1, one_pos, fun k _ y hy α ↦ ?_⟩
      shift := L.shift }
  · obtain ⟨ε₁, hε₁, hb⟩ := L.gap_slow
    refine ⟨ε₁, hε₁, fun k hk y hy α a ↦ ?_⟩
    rw [seedStageShrink_slowRot (gap_eq h hNl hBe) a k]
    exact hb ((E.level r).seedStageEmbed hη k) hk _
      (seedStageEmbed_dom (H := E.level r) (hη := hη) (hz k hy α)) a
  · rw [gap_eq h hNl hBe k]
    exact hlow k _ (hz k hy α)

include L hlow in
/-- The bounds of the outgoing problem for the traces of one history. -/
private theorem outerBounds (ha : 0 < aStar) (hB : ∀ n, 0 ≤ B n) :
    OuterChartStageBounds (h.seedStageTraces hNl hBe c₀)
      (outerChartPacketEnvelope ((E.level r).shrink η hη).family)
        ((E.level r).shrink η hη).outerChartHeatTrace ((E.level r).shrink η hη).outerChartRest B E.lower := by
  have hΛ₁ : (0 : ℝ) < Λ := Nat.cast_pos.2 (zero_lt_four.trans_le hΛ)
  have hN₁ : (0 : ℝ) < N := Nat.cast_pos.2 hN
  refine
    { pos := by unfold lower; positivity
      envelopes := fun m k y ↦ ?_
      outgoing := seedStageShrink_jetBound (fun k ↦ seedStageShrink_outgoing k) L.outgoing.jet
      wave := seedStageShrink_jetBound (fun k ↦ seedStageShrink_wave k) L.wave.jet
      value := seedStageShrink_jetBound (fun k ↦ seedStageShrink_value k) L.value.jet
      correction := seedStageShrink_jetBound (correction_eq h hNl hBe) L.correction.jet
      gap := seedStageShrink_jetBound (gap_eq h hNl hBe) L.gap.jet
      gap_ge := ⟨1, one_pos, fun k _ q hq ↦ by rw [gap_eq h hNl hBe k]; exact hlow k q hq⟩
      rest := SeedTaperAtlas.SeedStageJetBound.outerChart_slice
        (seedStageShrink_jetBound (fun k ↦ seedStageShrink_fastNext k) L.rest.jet)
        ((E.level r).shrink η hη).fastNext_good fun _ ↦ rfl
      heat := fun m ↦ ?_
      shift := L.shift }
  · obtain ⟨u, k | e⟩ := k
    · exact L.envelope (u.embed (min_le_left _ _)) k m y
    · change ‖iteratedFDeriv ℝ m (fun _ : ℝ × ℝ ↦ (0 : ℝ)) y‖ ≤ B m
      rw [iteratedFDeriv_fun_zero]
      exact norm_zero.trans_le (hB m)
  · obtain ⟨ε₁, hε₁, hb⟩ := L.heat m
    refine ⟨ε₁, hε₁, fun k hk y hy l hl ↦ ?_⟩
    rw [seedStageShrink_heatTrace k]
    exact hb ((E.level r).seedStageEmbed hη k) hk y
      (seedStageEmbed_disk (H := E.level r) (hη := hη) hy) l hl

/-- (3.33), (3.34) and Section 4.1: bounds of the traces for the histories of all lengths. The
histories `E` and the constant `c₀` are given. Then one sequence `B` is chosen. For every `m` large
enough there is a range `η₀` such that on all ranges `ε < η` with `η ≤ η₀` the history of length `2
m - 2` has traces `T` with the constant `c₀`, for which

* the potential, the scaled velocity, the outgoing primitive and the charge are those of the
history;
* the bounds `SeedInnerBounds` of the transition and the bounds `OuterChartStageBounds` of the
outgoing problem hold   with `B` and with the lower bound `aStar / (4 Λ² N)` of `Γ`;
* `Γ ≤ B 0` on the slices, for all `ε` of the range. -/
theorem exists_stageBounds (E : SeedStageHistories hN hΛ aStar d) (hd : 0 < d) (hNl : 56033280 ≤ N)
    (ha : 0 < aStar) (hBe : ∀ j, 0 ≤ Be j)
    (he : ∀ u k j x, ‖iteratedFDeriv ℝ j ((E.packet u).envelope k) x‖ ≤ Be j) (c₀ : ℝ) :
    ∃ B : ℕ → ℝ, (∀ n, 0 ≤ B n) ∧ ∀ m, 4 ≤ m → inwardCoreResidualStage 0 3 ≤ 2 * m - 2 →
      ∃ η₀ > (0 : ℝ), ∀ (η : ℝ) (hη : 0 < η), η ≤ η₀ →
        ((E.level (2 * m - 2)).shrink η hη).HasTraces Be ∧
        ∃ T : SeedTaperTraces ((E.level (2 * m - 2)).shrink η hη).family.atlas,
          T.inward = ((E.level (2 * m - 2)).shrink η hη).potential ∧
          T.wave = ((E.level (2 * m - 2)).shrink η hη).wave ∧
          T.outgoing = ((E.level (2 * m - 2)).shrink η hη).family.outgoing ∧ T.shift = c₀ ∧
          ((E.level (2 * m - 2)).shrink η hη).OuterExactQuietTraces T 0 ∧
          T.SeedInnerBounds B E.lower ∧
          OuterChartStageBounds T (outerChartPacketEnvelope ((E.level (2 * m - 2)).shrink η hη).family)
            ((E.level (2 * m - 2)).shrink η hη).outerChartHeatTrace
              ((E.level (2 * m - 2)).shrink η hη).outerChartRest B E.lower ∧
          ∀ k, ∀ q ∈ ((E.level (2 * m - 2)).shrink η hη).family.atlas.dom k,
            E.lower ≤ T.gap k q ∧ T.gap k q ≤ B 0 := by
  have hΛ₁ : (0 : ℝ) < Λ := Nat.cast_pos.2 (zero_lt_four.trans_le hΛ)
  have hN₁ : (0 : ℝ) < N := Nat.cast_pos.2 hN
  have hℓ : 0 < seedTaperEll N Λ aStar := by
    unfold seedTaperEll
    positivity
  obtain ⟨B, hB, hL⟩ := E.exists_levelBounds hNl hℓ c₀
  refine ⟨B, hB, fun m hm hcore ↦ ?_⟩
  obtain ⟨η₁, hη₁, hr⟩ := exists_range hd hNl ha he c₀ hm hcore
  obtain ⟨ε₁, hε₁, hup⟩ := (hL (2 * m - 2)).gap.jet 0
  refine ⟨min η₁ ε₁, lt_min hη₁ hε₁, fun η hη hηη ↦ ?_⟩
  obtain ⟨h, hlow⟩ := hr η hη (hηη.trans (min_le_left _ _))
  refine ⟨h, h.seedStageTraces hNl hBe c₀, rfl, rfl, rfl, rfl, h.seedStageTraces_quiet hNl hBe c₀,
    innerBounds (hL _) h hlow hNl hBe hB, outerBounds (hL _) h hlow hNl hBe ha hB, fun k q hq ↦ ?_⟩
  rw [gap_eq h hNl hBe k]
  refine ⟨hlow k q hq, ?_⟩
  have h₁ := hup ((E.level (2 * m - 2)).seedStageEmbed hη k)
    ((seedStageEmbed_lt (H := E.level (2 * m - 2)) (hη := hη) k).le.trans (hηη.trans (min_le_right _ _))) q
      (seedStageEmbed_dom (H := E.level (2 * m - 2)) (hη := hη) hq) 0 le_rfl
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h₁
  exact (le_abs_self _).trans h₁

end SeedStageHistories

/-- (3.33), (3.34) and Section 4.1 for the actual inward histories (constructed in Section 3.5),
with the order of the choices needed in the final comparison: `aStar`, `Λ₀` and `m₀`; `N` and `Λ ≥
Λ₀`; the packet constant `d`; the histories `E` of all lengths, with common packets and first
coefficients, and the bounds `Be` of the envelopes; the constant `c₀` of the graphs; the sequence
`B`; and only then the length `2 m - 2` with `m ≥ m₀` and the range `ε < η`. The lower bound of `Γ`
is the explicit number `aStar / (4 Λ² N)`. -/
theorem exists_seedStage_traces :
    ∃ (aStar : ℝ) (Λ₀ m₀ : ℕ), 0 < aStar ∧ aStar ≤ 1 ∧ 4 ≤ Λ₀ ∧
      ∀ {N Λ : ℕ} (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ), Λ₀ ≤ Λ → ∀ d : ℝ, 1 ≤ d →
        ∃ (E : SeedStageHistories (N := N) (Λ := Λ)
            ((by decide : 0 < (56033280 : ℕ)).trans_le hN) hΛ aStar d) (Be : ℕ → ℝ), (∀ j, 0 ≤ Be j) ∧
          0 < E.lower ∧ ∀ c₀ : ℝ, ∃ B : ℕ → ℝ, (∀ n, 0 ≤ B n) ∧ ∀ m ≥ m₀,
            ∃ η₀ > (0 : ℝ), ∀ (η : ℝ) (hη : 0 < η), η ≤ η₀ →
              ((E.level (2 * m - 2)).shrink η hη).HasTraces Be ∧
              ∃ T : SeedTaperTraces ((E.level (2 * m - 2)).shrink η hη).family.atlas,
                T.inward = ((E.level (2 * m - 2)).shrink η hη).potential ∧
                T.wave = ((E.level (2 * m - 2)).shrink η hη).wave ∧
                T.outgoing = ((E.level (2 * m - 2)).shrink η hη).family.outgoing ∧ T.shift = c₀ ∧
                ((E.level (2 * m - 2)).shrink η hη).OuterExactQuietTraces T 0 ∧
                T.SeedInnerBounds B E.lower ∧
                OuterChartStageBounds T
                  (outerChartPacketEnvelope ((E.level (2 * m - 2)).shrink η hη).family)
                  ((E.level (2 * m - 2)).shrink η hη).outerChartHeatTrace
                    ((E.level (2 * m - 2)).shrink η hη).outerChartRest B E.lower ∧
                ∀ k, ∀ q ∈ ((E.level (2 * m - 2)).shrink η hη).family.atlas.dom k,
                  E.lower ≤ T.gap k q ∧ T.gap k q ≤ B 0 := by
  obtain ⟨aStar, Λ₀, ha, ha₁, hΛ₀, hexists⟩ := exists_seedStageHistories
  refine ⟨aStar, Λ₀, max 4 (inwardCoreResidualStage 0 3), ha, ha₁, hΛ₀, fun {N Λ} hN hΛ hΛ₀' d hd ↦ ?_⟩
  obtain ⟨E⟩ := hexists hN hΛ hΛ₀' d hd
  obtain ⟨Be, hBe, he⟩ := E.envelope_bound
  have hΛ₁ : (0 : ℝ) < Λ := Nat.cast_pos.2 (zero_lt_four.trans_le hΛ)
  have hN₁ : (0 : ℝ) < N := Nat.cast_pos.2 ((by decide : 0 < (56033280 : ℕ)).trans_le hN)
  refine ⟨E, Be, hBe, by unfold SeedStageHistories.lower; positivity, fun c₀ ↦ ?_⟩
  obtain ⟨B, hB, h⟩ := E.exists_stageBounds (zero_lt_one.trans_le hd) hN ha hBe he c₀
  refine ⟨B, hB, fun m hm ↦ h m ((le_max_left _ _).trans hm) ?_⟩
  have h₁ := (le_max_right 4 (inwardCoreResidualStage 0 3)).trans hm
  have h₂ := (le_max_left 4 (inwardCoreResidualStage 0 3)).trans hm
  omega

end NLW
