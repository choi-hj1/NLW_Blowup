module

public import NLW.Acoustic.GraphJoinFailureSequence
public import NLW.Acoustic.VanishCloseFixedRowsFailure

import all NLW.Acoustic.GraphJoinRealizedLarge
import all NLW.Scalar.AdjointCoercivity
import all NLW.Scalar.AdjointPair
import all NLW.Scalar.LevelPhysicalTests
import all NLW.Scalar.LevelStartBounds
import NLW.Acoustic.GraphJoinSignedMetric
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The failure sequence and its shifted coefficients

Sections 8.5 and 8.11. The members of `GraphJoinFailureSequence` are tests at a shifted time origin.
Their coefficients are frozen profiles at a shifted scale, which are the physical coefficients at
the shifted time. This module provides the facts about one member that the covariance at positive
slots needs.

* `graphJoinFrozenProfiles_eq_fixedRows`: the coefficients at the shifted time.
* `scalarL2Norm_transport_le_of_large`: the velocity bound for normalized tests.
* `GraphJoinFailureSequence.notMem_tsupport_fixedRows`: the support in time.
* `GraphJoinFailureSequence.covariance_of_coefficients`: the covariance, from convergence of the coefficients.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "Ftest" => AdjointProfiles 3 (2 * Real.pi)
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

/-- The frozen profiles at the scale of the time `s` are the physical coefficients at times shifted by `s`. -/
theorem graphJoinFrozenProfiles_eq_fixedRows {h δ s : ℝ} (hh : 0 < h) (hδ : 0 < δ) (B : Fin 3 → ST → ℝ)
    (d : Fin 3 → Fin 3 → ST → ℝ) (W : ST → ℝ) (V : ℝ → ℝ) :
    (graphJoinFrozenProfiles δ h B d W V).B δ 0 1 (carrierScale h δ s) 0 =
        (fun i x ↦ B i (levelPhysicalCoordinates (adjointTimeRebase s x))) ∧
      (graphJoinFrozenProfiles δ h B d W V).b δ 0 1 (carrierScale h δ s) 0 =
        fun i j x ↦ d i j (levelPhysicalCoordinates (adjointTimeRebase s x)) := by
  have hk : 0 < carrierScale h δ s := mul_pos hh (Real.exp_pos _)
  have hs : Real.log (h / carrierScale h δ s) / δ = s := by
    calc
      _ = (Real.log h - (Real.log h + -δ * s)) / δ := by
        rw [carrierScale, Real.log_div hh.ne' (mul_ne_zero hh.ne' (Real.exp_ne_zero _)),
          Real.log_mul hh.ne' (Real.exp_ne_zero _), Real.log_exp]
      _ = s := by field_simp; ring
  have he (x : CT) : levelPhysicalCoordinates x + (s, 0) =
      levelPhysicalCoordinates (adjointTimeRebase s x) := Prod.ext rfl (add_zero _)
  have ht := graph_join_frozen_profiles_translate (B := B) (d := d) (W := W) (V := V) 0 1 0 hh hk hδ.ne'
  rw [hs] at ht
  exact ⟨funext fun i ↦ funext fun x ↦ (ht.1 x i).trans (congrArg (B i) (he x)),
    funext fun i ↦ funext fun j ↦ funext fun x ↦ (ht.2.1 x i j).trans (congrArg (d i j) (he x))⟩

/-- Step 2 of the proof of Theorem 5: a test with large norm one and bounded residual has a bounded
velocity. The bound depends only on the energy bounds, the range of the shift and the bound of the
residual. -/
theorem scalarL2Norm_transport_le_of_large (F : Ftest) {δ K c₀ c₁ c k E : ℝ} (hδ : 0 < δ)
    (hF : F.EnergyBounds δ 0 1 K) (hc₀ : 0 ≤ c₀) (hc : c ∈ Icc c₀ c₁) (hk : 0 < k) {v : CT → ℂ}
    (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) (hn : adjointLargeNorm (carrierScale k δ) v = 1)
    (hE : 0 ≤ E) (hR : scalarL2Norm (F.operator δ 0 1 k 0 c v) ≤ E) :
    scalarL2Norm (scalarTransport (F.B δ 0 1 k 0) v) ≤
      Real.sqrt ((4 * (1 + (3 : ℝ) * K + c₁ ^ 2 + K) + 3 * K ^ 2 * ((3 : ℝ) + 1)) * (2 + E)) := by
  have hK := hF.nonneg
  have hA : 0 ≤ scalarL2Norm (scalarTimeDeriv v) := scalarL2Norm_nonneg _
  have hB₀ : 0 ≤ adjointBracketNorm v := scalarL2Norm_nonneg _
  have hJ₀ : 0 ≤ adjointInverseScaleNorm (carrierScale k δ) v := scalarL2Norm_nonneg _
  unfold adjointLargeNorm at hn
  have hB : adjointBracketNorm v ≤ 1 := by linarith only [hn, hA, hJ₀]
  have hJ : adjointInverseScaleNorm (carrierScale k δ) v ≤ 1 := by linarith only [hn, hA, hB₀]
  have hW : scalarL2Norm v ≤ 1 := (bracket_bounds hv hvc).1.trans hB
  have hp := mul_le_mul hR hW (scalarL2Norm_nonneg _) hE
  have hb := pow_le_pow_left₀ hB₀ hB 2
  have hj := pow_le_pow_left₀ hJ₀ hJ 2
  have htime := graph_join_large_uniform_time_sq_le F hδ hF hc₀ k hk 0 c hc v hv hvc
  apply Real.le_sqrt_of_sq_le
  refine (le_add_of_nonneg_right (sq_nonneg (scalarL2Norm (scalarTimeDeriv v)))).trans
    (htime.trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  linarith only [hb, hj, hp]

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {F : ℝ → Ftest}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)

/-- The tests of the failure sequence vanish near a time outside the late tail. -/
theorem notMem_tsupport_fixedRows (n : ℕ) {t : ℝ} (ht : ¬a < t + S.s n) (y : Fin 3 → ℝ) :
    ((t, y) : CT) ∉ tsupport (S.v n) := fun h ↦ by
  have h₁ : adjointTimeRebase (S.s n) ((t, y) : CT) ∈ tsupport (levelCoordinateTest (S.u n)) := by
    have h₂ := tsupport_comp_eq_preimage (levelCoordinateTest (S.u n))
      (adjointTimeRebase (X := Fin 3 → ℝ) (S.s n))
    exact (Set.ext_iff.mp h₂ (t, y)).mp h
  exact ht ((S.u n).property.2.2 (levelCoordinateTest_support (S.u n) h₁)).1

/-- Lemmas 8.8 and 8.9, for the failure sequence: the covariance at positive slots holds when the
coefficients of the members converge. -/
theorem covariance_of_coefficients {V : C(ℝ, ℝ)} (hV : Periodic V (2 * Real.pi)) {κ β r : ℝ}
    {b : WeylPhaseAmbient × Space → Space →L[ℝ] Space} (hB : FixedRowsFrame outer κ β Bcomp)
    (hb : FixedRowsLimit κ r b) {a₀ : ℝ} (ha₀ : a₀ ∈ Ioo (0 : ℝ) 1) (hδ : 0 < δ) (hc₀ : 0 ≤ c₀) {J : ℝ}
    (hF : ∀ h ∈ Ioo (0 : ℝ) h₀, (F h).EnergyBounds δ 0 1 J)
    (hrapid : ∀ h, (F h).rapidPotential = V)
    (hco : FixedRowsCoefficients r b (fun n ↦ graphJoinLargeRebasedPhase rate L₁ L₂ (S.s (S.σ n)))
      (fun n ↦ {t | 0 ≤ t ∧ a ≤ t + S.s (S.σ n)})
      (fun n ↦ (F (S.h (S.σ n))).B δ 0 1 (S.k (S.σ n)) 0)
      (fun n ↦ (F (S.h (S.σ n))).b δ 0 1 (S.k (S.σ n)) 0))
    {f : (Carrier outer) → ℝ}
    (hf : ∀ x : Carrier outer, f x = 2 * Real.pi *
      (Real.sqrt (vanishCloseQuad (b (x.val.1, x.val.2.1)) x.val.2.2.1) /
        Real.sqrt (vanishCloseQuad (Bcomp (x.val.1, x.val.2.1)) x.val.2.2.1))) :
    VanishClosePositiveSlotCovariance V houter Bcomp
      (fun n ↦ graphJoinLargeRebasedPhase rate L₁ L₂ (S.s (S.σ n)))
      (fun n ↦ carrierScale (S.k (S.σ n)) δ) (fun n ↦ vanishCloseGapAngle δ (S.k (S.σ n)))
      (fun n ↦ (graphJoinMetricSignedPair (g (S.h (S.σ n)) (S.s (S.σ n))) (F (S.h (S.σ n))) δ
        (S.k (S.σ n)) (S.v (S.σ n))).1)
      (fun n ↦ (graphJoinSignedBracketPair (F (S.h (S.σ n))) δ (S.k (S.σ n)) (S.v (S.σ n))).2)
      f (fun _ ↦ 1) a₀ := by
  have hσ := S.strictMono.tendsto_atTop
  have hE (n : ℕ) := hF _ (S.mem n).1
  have hlarge (n : ℕ) : adjointLargeNorm (carrierScale (S.k n) δ) (S.v n) = 1 := (S.mem n).2.2.2
  obtain ⟨E, hE'⟩ := S.tendsto_residual.bddAbove_range
  have hR (n : ℕ) : scalarL2Norm ((F (S.h n)).operator δ 0 1 (S.k n) 0 S.cStar (S.v n)) ≤ max E 0 :=
    (hE' (mem_range_self n)).trans (le_max_left _ _)
  let K₁ := Real.sqrt ((4 * (1 + (3 : ℝ) * J + c₁ ^ 2 + J) + 3 * J ^ 2 * ((3 : ℝ) + 1)) *
    (2 + max E 0))
  have hT (n : ℕ) : scalarL2Norm (scalarTransport ((F (S.h n)).B δ 0 1 (S.k n) 0) (S.v n)) ≤ K₁ :=
    scalarL2Norm_transport_le_of_large (F (S.h n)) hδ (hE n) hc₀ S.cStar_mem (S.k_pos n)
      (S.v_isAdjointTest n).1 (S.v_isAdjointTest n).2.1 (hlarge n) (le_max_right _ _) (hR n)
  have hbr (n : ℕ) : adjointBracketNorm (S.v n) ≤ 1 := by
    have h₁ := hlarge n
    unfold adjointLargeNorm at h₁
    linarith only [h₁, scalarL2Norm_nonneg (scalarTimeDeriv (S.v n)),
      show 0 ≤ adjointInverseScaleNorm (carrierScale (S.k n) δ) (S.v n) from scalarL2Norm_nonneg _]
  let K₀ := max 1 (max K₁ (max E 0))
  have h₁ : K₁ ≤ K₀ := (le_max_left _ _).trans (le_max_right _ _)
  have h₂ : max E 0 ≤ K₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hmain := vanishClosePositiveSlotCovariance_signed_of_bounded hV hB hb ha₀ rate L₁ L₂
    (fun n ↦ S.s (S.σ n)) (c := S.cStar) hδ (hE 0).nonneg (fun n ↦ S.k_pos (S.σ n))
    (S.tendsto_k.comp hσ) hco (v := fun n ↦ S.v (S.σ n)) (fun n ↦ S.v_isAdjointTest (S.σ n))
    (fun n t ht hts y ↦ S.notMem_tsupport_fixedRows (S.σ n) (fun h ↦ hts ⟨ht, h.le⟩) y) (K₀ := K₀)
    (fun n ↦ (hbr _).trans (le_max_left _ _)) (fun n ↦ (hT _).trans h₁)
    (W₀ := fun n ↦ (F (S.h (S.σ n))).W₀ δ 0 1 (S.k (S.σ n)) 0)
    (fun n ↦ (hE _).continuous_slow _ (S.k_pos _) 0) (fun n x _ ↦ (hE _).slow_bound _ (S.k_pos _) 0 x)
    (fun n ↦ by
      refine Eq.trans_le ?_ ((hR (S.σ n)).trans h₂)
      unfold AdjointProfiles.operator AdjointProfiles.V₀
      rw [hrapid]) (S.tendsto_l2.comp hσ) (S.tendsto_low.comp hσ) hf
  have hmet (n : ℕ) (a : ℝ) : (fun i j (y : Space) ↦ (F (S.h n)).b δ 0 1 (S.k n) 0 i j
      (scalarSliceMap a y)) = g (S.h n) (S.s n) a :=
    funext fun i ↦ funext fun j ↦ funext fun y ↦ S.metric_eq n a y i j
  refine Eq.mp ?_ hmain
  congr 1
  funext n z
  simp only [fixedRowsSignedRoot, graphJoinMetricSignedPair, hmet]

end GraphJoinFailureSequence

end NLW
