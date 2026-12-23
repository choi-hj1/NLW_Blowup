module

public import NLW.Acoustic.GraphSignedNullArc
public import NLW.Acoustic.GraphWavePullback

import all NLW.Acoustic.GraphWavePullback
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Linarith

/-! # Physical coordinates of a graph with two derivatives

Section 7.2: the null-line computation uses the physical coordinates of the frozen graph. The frozen
graph of the construction has finitely many derivatives, and two are enough. The statements are
those of `GraphTailInverse`, `PhysicalGraphTail` and `GraphSignedNullArc`, with two derivatives
instead of all.

* `exists_graph_tail_inverse_two`, `exists_physical_graph_tail_inverse_two`: the inverse coordinates.
* `exists_signed_chart_two`: the chart from similarity to physical coordinates.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "ST" => ℝ × Space

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Section 7.2: a bounded perturbation of the time with two derivatives and positive slope in time
has an inverse with two derivatives on the late product domain. -/
theorem exists_graph_tail_inverse_two {a₀ B R : ℝ} {ψ : ℝ × E → ℝ}
    (hψ : ContDiffOn ℝ 2 ψ (Ioi a₀ ×ˢ Metric.ball 0 R))
    (hbound : ∀ z ∈ Ioi a₀ ×ˢ Metric.ball 0 R, |ψ z| ≤ B)
    (hslope : ∀ z ∈ Ioi a₀ ×ˢ Metric.ball 0 R, 0 < 1 + fderiv ℝ ψ z (1, 0)) :
    ∃ b : ℝ × E → ℝ,
      ContDiffOn ℝ 2 b (Ioi (a₀ + B) ×ˢ Metric.ball 0 R) ∧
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
  have hψat (z : ℝ × E) (hz : z ∈ Ioi a₀ ×ˢ Metric.ball 0 R) : ContDiffAt ℝ 2 ψ z :=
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
  have hbDiff : ContDiffOn ℝ 2 b (Ioi (a₀ + B) ×ˢ Metric.ball 0 R) := by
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

/-- Section 7.2: the phase as a function of the physical point has two derivatives, for a bounded
graph with two derivatives and positive slope. -/
theorem exists_physical_graph_tail_inverse_two {a₀ B R : ℝ} {ψ : ℝ × E → ℝ}
    (hψ : ContDiffOn ℝ 2 ψ (Ioi a₀ ×ˢ Metric.ball 0 R))
    (hbound : ∀ z ∈ Ioi a₀ ×ˢ Metric.ball 0 R, |ψ z| ≤ B)
    (hslope : ∀ z ∈ Ioi a₀ ×ˢ Metric.ball 0 R, 0 < 1 + fderiv ℝ ψ z (1, 0)) :
    ∃ phase : ℝ × E → ℝ,
      ContDiffOn ℝ 2 phase (physicalGraphTail (a₀ + B) R) ∧
      ContDiffOn ℝ 2 (fun p => (phase p, (physicalToSimilarity p).2))
        (physicalGraphTail (a₀ + B) R) ∧
      (∀ p ∈ physicalGraphTail (a₀ + B) R,
        (phase p, (physicalToSimilarity p).2) ∈ Ioi a₀ ×ˢ Metric.ball 0 R ∧
        phase p + ψ (phase p, (physicalToSimilarity p).2) = -Real.log (-p.1) ∧
        physicalGraphMap ψ (phase p, (physicalToSimilarity p).2) = p) ∧
      (∀ z ∈ Ioi a₀ ×ˢ Metric.ball 0 R, physicalGraphMap ψ z ∈ physicalGraphTail (a₀ + B) R →
        (phase (physicalGraphMap ψ z), (physicalToSimilarity (physicalGraphMap ψ z)).2) = z) := by
  obtain ⟨b, hbDiff, hb, hleft, _⟩ := exists_graph_tail_inverse_two hψ hbound hslope
  let phase := fun p : ℝ × E => b (physicalToSimilarity p)
  have hsim := (contDiffOn_physicalToSimilarity (E := E) (a₀ + B) R).of_le (show (2 : ℕ∞ω) ≤ ∞ by simp)
  have hmaps := mapsTo_physicalToSimilarity (E := E) (a₀ + B) R
  have hphase : ContDiffOn ℝ 2 phase (physicalGraphTail (a₀ + B) R) := hbDiff.comp hsim hmaps
  refine ⟨phase, hphase, hphase.prodMk hsim.snd, ?_, ?_⟩
  · intro p hp
    obtain ⟨ha, hgraph, _⟩ := hb (physicalToSimilarity p) (hmaps hp)
    refine ⟨⟨ha, (hmaps hp).2⟩, hgraph, ?_⟩
    have hpoint : (phase p + ψ (phase p, (physicalToSimilarity p).2),
        (physicalToSimilarity p).2) = physicalToSimilarity p := Prod.ext hgraph rfl
    unfold physicalGraphMap
    rw [hpoint, similarityToPhysical_physicalToSimilarity hp.2.1]
  · intro z hz hp
    have hsimGraph : physicalToSimilarity (physicalGraphMap ψ z) = (z.1 + ψ z, z.2) :=
      physicalToSimilarity_similarityToPhysical _
    have hs := (physicalGraphMap_mem_physicalGraphTail_iff.mp hp).1
    apply Prod.ext
    · change b (physicalToSimilarity (physicalGraphMap ψ z)) = z.1
      rw [hsimGraph]
      exact hleft z.1 z.2 hz.1 hz.2 hs
    · change (physicalToSimilarity (physicalGraphMap ψ z)).2 = z.2
      rw [hsimGraph]

/-- Section 7.2: the change from the phase and the similarity variable to the physical point is a
chart with two derivatives in both directions. -/
theorem exists_signed_chart_two {ψ : ST → ℝ} {a₀ B R : ℝ}
    (hψ : ContDiffOn ℝ 2 ψ (Ioi a₀ ×ˢ Metric.ball 0 R))
    (hB : ∀ z ∈ Ioi a₀ ×ˢ Metric.ball 0 R, |ψ z| ≤ B)
    (hw : ∀ z ∈ Ioi a₀ ×ˢ Metric.ball 0 R, 0 < phaseGraphSlope 1 ψ z) :
    ∃ (Φ : OpenPartialHomeomorph ST ST) (phase : ST → ℝ),
      (Φ : ST → ST) = physicalGraphMap ψ ∧
      (Φ.symm : ST → ST) = physicalGraphCoordinates phase ∧
      Φ.source = (Ioi a₀ ×ˢ Metric.ball 0 R) ∩
        physicalGraphMap ψ ⁻¹' physicalGraphTail (a₀ + B) R ∧
      Φ.target = physicalGraphTail (a₀ + B) R ∧
      ContDiffOn ℝ 2 Φ Φ.source ∧ ContDiffOn ℝ 2 Φ.symm Φ.target := by
  obtain ⟨phase, ha, hcoord, hright, hleft⟩ :=
    exists_physical_graph_tail_inverse_two hψ hB (fun z hz => by
      simpa only [phaseGraphSlope, one_mul] using hw z hz)
  let T : Set ST := physicalGraphTail (a₀ + B) R
  let U : Set ST := Ioi a₀ ×ˢ Metric.ball 0 R
  let V := U ∩ physicalGraphMap ψ ⁻¹' T
  have hT : IsOpen T := isOpen_physicalGraphTail _ _
  have hU : IsOpen U := isOpen_Ioi.prod Metric.isOpen_ball
  have hΦ : ContDiffOn ℝ 2 (physicalGraphMap ψ) U :=
    (contDiff_similarityToPhysical.of_le (by simp)).comp_contDiffOn
      ((contDiff_fst.contDiffOn.add hψ).prodMk contDiff_snd.contDiffOn)
  have hV : IsOpen V := hΦ.continuousOn.isOpen_inter_preimage hU hT
  let Φ : OpenPartialHomeomorph ST ST := {
    toFun := physicalGraphMap ψ
    invFun := physicalGraphCoordinates phase
    source := V
    target := T
    map_source' := fun _ hz ↦ hz.2
    map_target' := fun _ hz ↦ ⟨(hright _ hz).1, by
      change physicalGraphMap ψ (phase _, (physicalToSimilarity _).2) ∈ T
      rwa [(hright _ hz).2.2]⟩
    left_inv' := fun _ hz ↦ hleft _ hz.1 hz.2
    right_inv' := fun _ hz ↦ (hright _ hz).2.2
    continuousOn_toFun := hΦ.continuousOn.mono inter_subset_left
    continuousOn_invFun := hcoord.continuousOn
    open_source := hV
    open_target := hT }
  exact ⟨Φ, phase, rfl, rfl, rfl, rfl, hΦ.mono inter_subset_left, hcoord⟩

/-- The derivative of the inverse coordinates, for a phase with two derivatives. -/
theorem fderiv_physicalGraphCoordinates_apply_two {ψ phase : ℝ × Space → ℝ}
    {s₀ R : ℝ} {p : ℝ × Space} (hp : p ∈ physicalGraphTail s₀ R)
    (hphase : ContDiffOn ℝ 2 phase (physicalGraphTail s₀ R))
    (hinverse : ∀ q ∈ physicalGraphTail s₀ R,
      physicalGraphMap ψ (physicalGraphCoordinates phase q) = q)
    (hψ : DifferentiableAt ℝ ψ (physicalGraphCoordinates phase p))
    (hslope : phaseGraphSlope 1 ψ (physicalGraphCoordinates phase p) ≠ 0)
    (v : ℝ × Space) :
    fderiv ℝ (physicalGraphCoordinates phase) p v =
      graphPhysicalVector ψ v (physicalGraphCoordinates phase p) := by
  have hopen := isOpen_physicalGraphTail (E := Space) s₀ R
  have ha := (hphase.contDiffAt (hopen.mem_nhds hp)).differentiableAt (by simp)
  have hsim : DifferentiableAt ℝ physicalToSimilarity p :=
    ((contDiffOn_physicalToSimilarity s₀ R).contDiffAt (hopen.mem_nhds hp)).differentiableAt
      (by simp)
  have hgraph : ∀ᶠ q in 𝓝 p, phase q + ψ (phase q, (physicalToSimilarity q).2) =
      (physicalToSimilarity q).1 := by
    filter_upwards [hopen.mem_nhds hp] with q hq
    have heq := congrArg physicalToSimilarity (hinverse q hq)
    rw [physicalGraphMap, physicalToSimilarity_similarityToPhysical] at heq
    exact congrArg Prod.fst heq
  have hcoords := ha.hasFDerivAt.prodMk hsim.hasFDerivAt.snd
  change HasFDerivAt (physicalGraphCoordinates phase) _ p at hcoords
  have hT : Real.exp (-((physicalGraphCoordinates phase p).1 +
      ψ (physicalGraphCoordinates phase p))) = -p.1 := by
    simpa only [physicalGraphMap, similarityToPhysical, neg_neg] using
      congrArg (fun q : ℝ × Space => -q.1) (hinverse p hp)
  rw [hcoords.fderiv]
  change (fderiv ℝ phase p v, (fderiv ℝ physicalToSimilarity p v).2) = _
  rw [fderiv_physical_graph_phase_apply hp.2.1 ha hψ hslope hgraph,
    fderiv_physicalToSimilarity_apply hp.2.1, graphPhysicalVector, hT]
  rfl

end NLW
