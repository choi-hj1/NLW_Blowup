module

public import NLW.Acoustic.PhaseGraphInverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith

/-! # Inversion of a bounded graph on a late half-line -/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A smooth bounded perturbation of the time coordinate with positive time slope has
a smooth inverse on the entire late product domain. The inverse has the same displacement
bound, recovers every input whose graph value lies in that domain, and has the stated
Fréchet derivative in each time and space direction. -/
theorem exists_graph_tail_inverse {a₀ B R : ℝ} {ψ : ℝ × E → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (Ioi a₀ ×ˢ Metric.ball 0 R))
    (hbound : ∀ z ∈ Ioi a₀ ×ˢ Metric.ball 0 R, |ψ z| ≤ B)
    (hslope : ∀ z ∈ Ioi a₀ ×ˢ Metric.ball 0 R, 0 < 1 + fderiv ℝ ψ z (1, 0)) :
    ∃ b : ℝ × E → ℝ,
      ContDiffOn ℝ ∞ b (Ioi (a₀ + B) ×ˢ Metric.ball 0 R) ∧
      (∀ x ∈ Ioi (a₀ + B) ×ˢ Metric.ball 0 R,
        a₀ < b x ∧ b x + ψ (b x, x.2) = x.1 ∧ |b x - x.1| ≤ B) ∧
      (∀ a y, a₀ < a → y ∈ Metric.ball 0 R → a₀ + B < a + ψ (a, y) →
        b (a + ψ (a, y), y) = a) ∧
      ∀ x ∈ Ioi (a₀ + B) ×ˢ Metric.ball 0 R, ∀ v : ℝ × E,
        fderiv ℝ b x v = (v.1 - fderiv ℝ ψ (b x, x.2) (0, v.2)) /
          (1 + fderiv ℝ ψ (b x, x.2) (1, 0)) := by
  have hopen : IsOpen (Ioi a₀ ×ˢ Metric.ball (0 : E) R) := isOpen_Ioi.prod Metric.isOpen_ball
  have htail : IsOpen (Ioi (a₀ + B) ×ˢ Metric.ball (0 : E) R) :=
    isOpen_Ioi.prod Metric.isOpen_ball
  have hψat (z : ℝ × E) (hz : z ∈ Ioi a₀ ×ˢ Metric.ball 0 R) : ContDiffAt ℝ ∞ ψ z :=
    hopen.contDiffOn_iff.mp hψ hz
  have hslice (y : E) (hy : y ∈ Metric.ball 0 R) (a : ℝ) (ha : a ∈ Ioi a₀) :
      HasDerivAt (fun t : ℝ => t + ψ (t, y)) (1 + fderiv ℝ ψ (a, y) (1, 0)) a := by
    have hdiff := (hψat (a, y) ⟨ha, hy⟩).differentiableAt (by simp)
    have hpair : HasDerivAt (fun t : ℝ => (t, y)) ((1, 0) : ℝ × E) a :=
      (hasDerivAt_id' a).prodMk (hasDerivAt_const a y)
    exact (hasDerivAt_id' a).add (hdiff.hasFDerivAt.comp_hasDerivAt a hpair)
  have hcont (y : E) (hy : y ∈ Metric.ball 0 R) :
      ContinuousOn (fun t : ℝ => t + ψ (t, y)) (Ioi a₀) :=
    fun a ha => (hslice y hy a ha).continuousAt.continuousWithinAt
  have hmono (y : E) (hy : y ∈ Metric.ball 0 R) :
      StrictMonoOn (fun t : ℝ => t + ψ (t, y)) (Ioi a₀) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioi a₀) (hcont y hy)
    intro a ha
    rw [isOpen_Ioi.interior_eq] at ha
    rw [(hslice y hy a ha).deriv]
    exact hslope (a, y) ⟨ha, hy⟩
  have hexists (x : ℝ × E) : ∃ a : ℝ, x ∈ Ioi (a₀ + B) ×ˢ Metric.ball 0 R →
      a₀ < a ∧ a + ψ (a, x.2) = x.1 ∧ |a - x.1| ≤ B := by
    by_cases hx : x ∈ Ioi (a₀ + B) ×ˢ Metric.ball 0 R
    · obtain ⟨hs, hy⟩ := mem_prod.mp hx
      have hlo : x.1 - B ∈ Ioi a₀ := by
        exact lt_sub_iff_add_lt.mpr hs
      have hloBound := hbound (x.1 - B, x.2) ⟨hlo, hy⟩
      have hB := (abs_nonneg _).trans hloBound
      have hends : x.1 - B ≤ x.1 + B := by linarith only [hB]
      have hhi : x.1 + B ∈ Ioi a₀ := lt_of_lt_of_le hlo hends
      have hhiBound := hbound (x.1 + B, x.2) ⟨hhi, hy⟩
      have hsub : Icc (x.1 - B) (x.1 + B) ⊆ Ioi a₀ :=
        fun _ ha => lt_of_lt_of_le hlo ha.1
      have hmem : x.1 ∈ Icc (x.1 - B + ψ (x.1 - B, x.2)) (x.1 + B + ψ (x.1 + B, x.2)) := by
        exact ⟨by linarith only [(abs_le.mp hloBound).2],
          by linarith only [(abs_le.mp hhiBound).1]⟩
      obtain ⟨a, ha, hgraph⟩ := intermediate_value_Icc hends ((hcont x.2 hy).mono hsub) hmem
      exact ⟨a, fun _ => ⟨hsub ha, hgraph, abs_le.mpr
        ⟨by linarith only [ha.1], by linarith only [ha.2]⟩⟩⟩
    · exact ⟨x.1, fun h => (hx h).elim⟩
  choose b hb using hexists
  have hleft (a : ℝ) (y : E) (ha : a₀ < a) (hy : y ∈ Metric.ball 0 R)
      (hs : a₀ + B < a + ψ (a, y)) : b (a + ψ (a, y), y) = a := by
    have h := hb (a + ψ (a, y), y) ⟨hs, hy⟩
    exact (hmono y hy).injOn h.1 ha h.2.1
  have hsource (x : ℝ × E) (hx : x ∈ Ioi (a₀ + B) ×ˢ Metric.ball 0 R) :
      (b x, x.2) ∈ Ioi a₀ ×ˢ Metric.ball 0 R :=
    ⟨(hb x hx).1, (mem_prod.mp hx).2⟩
  have hbDiff : ContDiffOn ℝ ∞ b (Ioi (a₀ + B) ×ˢ Metric.ball 0 R) := by
    apply htail.contDiffOn_iff.mpr
    intro x hx
    have hbase : b x + 1 * ψ (b x, x.2) = x.1 := by
      simpa only [one_mul] using (hb x hx).2.1
    have hw : phaseGraphSlope 1 ψ (b x, x.2) ≠ 0 := by
      simpa only [phaseGraphSlope, one_mul] using (hslope _ (hsource x hx)).ne'
    obtain ⟨localBranch, hlocal, hlocalDiff, hlocalGraph, _⟩ :=
      exists_phase_graph_inverse_at (by simp) (hψat _ (hsource x hx)) hbase hw
    have hlocalAbove : ∀ᶠ z in 𝓝 x, localBranch z ∈ Ioi a₀ :=
      hlocalDiff.continuousAt.eventually (isOpen_Ioi.mem_nhds (hlocal.symm ▸ (hb x hx).1))
    apply hlocalDiff.congr_of_eventuallyEq
    filter_upwards [htail.mem_nhds hx, hlocalAbove, hlocalGraph] with z hz hza hzg
    exact (hmono z.2 (mem_prod.mp hz).2).injOn (hb z hz).1 hza
      ((hb z hz).2.1.trans (by simpa only [one_mul] using hzg.symm))
  refine ⟨b, hbDiff, hb, hleft, ?_⟩
  intro x hx v
  have hw : phaseGraphSlope 1 ψ (b x, x.2) ≠ 0 := by
    simpa only [phaseGraphSlope, one_mul] using (hslope _ (hsource x hx)).ne'
  have hgraph : ∀ᶠ z in 𝓝 x, b z + 1 * ψ (b z, z.2) = z.1 := by
    filter_upwards [htail.mem_nhds hx] with z hz
    simpa only [one_mul] using (hb z hz).2.1
  simpa only [phaseGraphSlope, one_mul] using
    fderiv_phase_graph_inverse_apply
      ((htail.contDiffOn_iff.mp hbDiff hx).differentiableAt (by simp))
      ((hψat _ (hsource x hx)).differentiableAt (by simp)) hw hgraph v

end NLW
