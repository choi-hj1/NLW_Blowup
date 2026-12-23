module

public import NLW.Acoustic.VanishCloseMeasureTransportLimits

import all NLW.Scalar.WeylPolynomialTests
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # A cutoff near the torus of phases and the ball of positions

(8.13). The tests of the ray coordinates are localized to a neighborhood of the scale zero, the
torus of phases and the closed ball of the sources, on which the limiting metric is elliptic and the
cutoff of the extraction does not vanish.

* `exists_measureTransport_cutoff`: the cutoff.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "WS" => WeylPhaseAmbient × Space

variable {outer : ℝ} (ho : 0 < outer) (L : GraphJoinPlateauLimitSymbols (outer + 1))

private theorem continuous_metric : Continuous fun z : ℝ × WS ↦
    L.b (L.p₀, graphJoinChartPhase z.2.1, z.2.2) :=
  L.smooth_metric.continuous.comp (continuous_const.prodMk
    ((graphJoinChartPhaseCLM.continuous.comp continuous_snd.fst).prodMk continuous_snd.snd))

include ho in
private theorem chartPhase_mem {p : WeylPhaseAmbient} (hp : p ∈ weylPhaseTorus) :
    graphJoinChartPhase p ∈ torusPhaseSet :=
  vanishClose_chartPhase_mem (outer := outer) ⟨(p, 0, 0, 0, 0), hp,
    mem_closedBall_self (by linarith only [ho]), mem_closedBall_self zero_le_one,
    ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩

/-- A cutoff in the scale, the phase and the position which is one, with zero derivative, at scale zero over the
torus and the closed ball of the sources, and whose support lies where the limiting metric is elliptic and
the cutoff of the extraction does not vanish. -/
theorem exists_measureTransport_cutoff : ∃ κ > (0 : ℝ), ∃ M > (0 : ℝ), ∃ χ : ℝ × WS → ℝ,
    ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧
    (∀ z ∈ tsupport χ, graphSourceCutoff ho (lt_add_one outer) z.2.2 ≠ 0 ∧ ∀ ζ : Space,
      κ * ‖ζ‖ ^ 2 ≤ ⟪L.b (L.p₀, graphJoinChartPhase z.2.1, z.2.2) ζ, ζ⟫_ℝ ∧
        ⟪L.b (L.p₀, graphJoinChartPhase z.2.1, z.2.2) ζ, ζ⟫_ℝ ≤ M * ‖ζ‖ ^ 2) ∧
    ∀ p ∈ weylPhaseTorus, ∀ y : Space, ‖y‖ ≤ outer → χ (0, p, y) = 1 ∧ fderiv ℝ χ (0, p, y) = 0 := by
  let T : Set (ℝ × WS) := {0} ×ˢ (weylPhaseTorus ×ˢ closedBall (0 : Space) outer)
  have hT : IsCompact T := isCompact_singleton.prod
    (isCompact_weylPhaseTorus.prod (isCompact_closedBall _ _))
  let S : Set Space := sphere 0 1
  have hS : IsCompact S := isCompact_sphere _ _
  let Q (z : (ℝ × WS) × Space) : ℝ := ⟪L.b (L.p₀, graphJoinChartPhase z.1.2.1, z.1.2.2) z.2, z.2⟫_ℝ
  have hQ : Continuous Q :=
    (((continuous_metric L).comp continuous_fst).clm_apply continuous_snd).inner continuous_snd
  obtain ⟨κ₀, hκ₀, hκ⟩ := (hT.prod hS).exists_forall_le' hQ.continuousOn (a := 0) (by
    rintro ⟨⟨t, p, y⟩, d⟩ ⟨⟨-, hp, hy⟩, hd⟩
    exact L.metric_pos _ (chartPhase_mem ho hp) y
      (closedBall_subset_closedBall (by linarith only) hy) d hd)
  obtain ⟨U, V, hU, -, hTU, hSV, hUV⟩ := generalized_tube_lemma hT hS
    (isOpen_lt continuous_const hQ : IsOpen {z | κ₀ / 2 < Q z}) fun z hz ↦
      (half_lt_self hκ₀).trans_le (hκ z hz)
  let χ₀ := graphSourceCutoff ho (lt_add_one outer)
  obtain ⟨hχ₀, -, -, -, hχ₁⟩ := graph_source_cutoff_spec ho (lt_add_one outer)
  have hO : IsOpen (U ∩ {z : ℝ × WS | χ₀ z.2.2 ≠ 0}) :=
    hU.inter (isOpen_ne_fun (hχ₀.continuous.comp continuous_snd.snd) continuous_const)
  obtain ⟨W, hW, hTW, hWO, hWc⟩ := exists_open_between_and_isCompact_closure hT hO fun z hz ↦
    ⟨hTU hz, by
      change χ₀ z.2.2 ≠ 0
      rw [show χ₀ z.2.2 = 1 from hχ₁ _ hz.2.2]
      exact one_ne_zero⟩
  obtain ⟨χ, hχ, hχr, hχs, hχT⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) hW hT.isClosed hTW
  have hts : tsupport χ = closure W := by rw [tsupport, hχs]
  obtain ⟨M, hM⟩ := hWc.exists_bound_of_continuousOn (continuous_metric L).continuousOn
  refine ⟨κ₀ / 2, half_pos hκ₀, |M| + 1, by positivity, χ, hχ, ?_, fun z hz ↦ ?_, fun p hp y hy ↦ ?_⟩
  · rw [HasCompactSupport, hts]
    exact hWc
  · rw [hts] at hz
    obtain ⟨hzU, hz₀⟩ := hWO hz
    refine ⟨hz₀, fun ζ ↦ ⟨?_, ?_⟩⟩
    · rcases eq_or_ne ζ 0 with rfl | hζ
      · simp
      · have hn : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ
        have hu : ‖ζ‖⁻¹ • ζ ∈ S := by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
        have h : κ₀ / 2 < ⟪L.b (L.p₀, graphJoinChartPhase z.2.1, z.2.2) (‖ζ‖⁻¹ • ζ), ‖ζ‖⁻¹ • ζ⟫_ℝ :=
          hUV (mk_mem_prod hzU (hSV hu))
        rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq, inv_pow,
          inv_mul_eq_div, lt_div_iff₀ (pow_pos hn 2)] at h
        exact h.le
    · refine (real_inner_le_norm _ _).trans ?_
      have h₁ := (L.b (L.p₀, graphJoinChartPhase z.2.1, z.2.2)).le_opNorm ζ
      have h₂ : ‖L.b (L.p₀, graphJoinChartPhase z.2.1, z.2.2)‖ ≤ |M| + 1 :=
        ((hM z hz).trans (le_abs_self M)).trans (le_add_of_nonneg_right zero_le_one)
      rw [sq, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (h₁.trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _)))
        (norm_nonneg _)
  · have h₁ : χ (0, p, y) = 1 := (hχT _).mp ⟨rfl, hp, mem_closedBall_zero_iff.mpr hy⟩
    refine ⟨h₁, IsLocalMax.fderiv_eq_zero (.of_forall fun z ↦ ?_)⟩
    rw [h₁]
    exact (hχr (mem_range_self z)).2

end NLW
