module

public import NLW.Acoustic.GraphTailInverse
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith

/-! # Physical coordinates on a late graph tail -/

public section

open Set
open scoped ContDiff

namespace NLW

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The physical cone corresponding to similarity times above `s₀`. -/
@[expose] def physicalGraphTail (s₀ R : ℝ) : Set (ℝ × E) :=
  {p | -Real.exp (-s₀) < p.1 ∧ p.1 < 0 ∧ ‖p.2‖ < -p.1 * R}

/-- Negative logarithmic time and spatial rescaling on the half-space `t < 0`. -/
@[expose] noncomputable def physicalToSimilarity (p : ℝ × E) : ℝ × E :=
  (-Real.log (-p.1), (-p.1)⁻¹ • p.2)

/-- The physical time and position associated to a similarity point. -/
@[expose] noncomputable def similarityToPhysical (z : ℝ × E) : ℝ × E :=
  (-Real.exp (-z.1), Real.exp (-z.1) • z.2)

/-- The forward physical map for the phase graph `s = a + ψ(a,y)`. -/
@[expose] noncomputable def physicalGraphMap (ψ : ℝ × E → ℝ) (z : ℝ × E) : ℝ × E :=
  similarityToPhysical (z.1 + ψ z, z.2)

/-- The logarithmic change of variables sends the physical cone into the late cylinder. -/
theorem mapsTo_physicalToSimilarity (s₀ R : ℝ) :
    MapsTo (physicalToSimilarity : ℝ × E → ℝ × E)
      (physicalGraphTail s₀ R) (Ioi s₀ ×ˢ Metric.ball 0 R) := by
  intro p hp
  obtain ⟨ht₀, ht, hx⟩ := hp
  have htpos : 0 < -p.1 := neg_pos.mpr ht
  refine ⟨?_, ?_⟩
  · change s₀ < -Real.log (-p.1)
    have hlog := Real.log_lt_log htpos (neg_lt_neg ht₀)
    rw [neg_neg, Real.log_exp] at hlog
    exact lt_neg_of_lt_neg hlog
  · change (-p.1)⁻¹ • p.2 ∈ Metric.ball 0 R
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr htpos), inv_mul_lt_iff₀ htpos]
    exact hx

/-- The exponential change of variables sends the late cylinder into the physical cone. -/
theorem mapsTo_similarityToPhysical (s₀ R : ℝ) :
    MapsTo (similarityToPhysical : ℝ × E → ℝ × E)
      (Ioi s₀ ×ˢ Metric.ball 0 R) (physicalGraphTail s₀ R) := by
  intro z hz
  obtain ⟨hs, hy⟩ := mem_prod.mp hz
  have hpos := Real.exp_pos (-z.1)
  refine ⟨neg_lt_neg (Real.exp_lt_exp.mpr (neg_lt_neg hs)), neg_lt_zero.mpr hpos, ?_⟩
  change ‖Real.exp (-z.1) • z.2‖ < -(-Real.exp (-z.1)) * R
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, neg_neg]
  rw [Metric.mem_ball, dist_zero_right] at hy
  exact mul_lt_mul_of_pos_left hy hpos

/-- The exponential coordinates recover a physical point with negative time. -/
theorem similarityToPhysical_physicalToSimilarity {p : ℝ × E} (ht : p.1 < 0) :
    similarityToPhysical (physicalToSimilarity p) = p := by
  rcases p with ⟨t, x⟩
  have htpos : 0 < -t := neg_pos.mpr ht
  simp only [similarityToPhysical, physicalToSimilarity, neg_neg, Real.exp_log htpos,
    smul_smul, mul_inv_cancel₀ htpos.ne', one_smul]

/-- The logarithmic coordinates recover every similarity point. -/
theorem physicalToSimilarity_similarityToPhysical (z : ℝ × E) :
    physicalToSimilarity (similarityToPhysical z) = z := by
  rcases z with ⟨s, y⟩
  simp only [physicalToSimilarity, similarityToPhysical, neg_neg, Real.log_exp, smul_smul,
    inv_mul_cancel₀ (Real.exp_pos (-s)).ne', one_smul]

/-- A graph point maps into the physical cone exactly when its graph time and spatial
coordinate lie in the late similarity cylinder. -/
theorem physicalGraphMap_mem_physicalGraphTail_iff {ψ : ℝ × E → ℝ} {z : ℝ × E} {s₀ R : ℝ} :
    physicalGraphMap ψ z ∈ physicalGraphTail s₀ R ↔
      s₀ < z.1 + ψ z ∧ z.2 ∈ Metric.ball 0 R := by
  constructor
  · intro hz
    have h := mapsTo_physicalToSimilarity s₀ R hz
    unfold physicalGraphMap at h
    rw [physicalToSimilarity_similarityToPhysical] at h
    exact h
  · intro hz
    exact mapsTo_similarityToPhysical s₀ R hz

/-- The logarithmic change of variables is smooth throughout the physical cone. -/
theorem contDiffOn_physicalToSimilarity (s₀ R : ℝ) :
    ContDiffOn ℝ ∞ (physicalToSimilarity : ℝ × E → ℝ × E) (physicalGraphTail s₀ R) := by
  have hneg : ContDiff ℝ ∞ (fun p : ℝ × E => -p.1) := contDiff_fst.neg
  have hnonzero : ∀ p ∈ (physicalGraphTail s₀ R : Set (ℝ × E)), -p.1 ≠ 0 :=
    fun _ hp => (neg_pos.mpr hp.2.1).ne'
  have hlog : ContDiffOn ℝ ∞ (fun p : ℝ × E => Real.log (-p.1)) (physicalGraphTail s₀ R) := by
    intro p hp
    exact ((Real.contDiffAt_log.mpr (hnonzero p hp)).comp p hneg.contDiffAt).contDiffWithinAt
  exact hlog.neg.prodMk ((hneg.contDiffOn.inv hnonzero).smul contDiff_snd.contDiffOn)

/-- The exponential change of variables is smooth on the entire similarity space. -/
theorem contDiff_similarityToPhysical :
    ContDiff ℝ ∞ (similarityToPhysical : ℝ × E → ℝ × E) := by
  have hscale : ContDiff ℝ ∞ (fun z : ℝ × E => Real.exp (-z.1)) :=
    Real.contDiff_exp.comp contDiff_fst.neg
  exact hscale.neg.prodMk (hscale.smul contDiff_snd)

/-- A smooth graph gives a smooth forward physical map on its phase domain. -/
theorem contDiffOn_physicalGraphMap {ψ : ℝ × E → ℝ} {a₀ R : ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (Ioi a₀ ×ˢ Metric.ball 0 R)) :
    ContDiffOn ℝ ∞ (physicalGraphMap ψ) (Ioi a₀ ×ˢ Metric.ball 0 R) :=
  contDiff_similarityToPhysical.comp_contDiffOn
    ((contDiff_fst.contDiffOn.add hψ).prodMk contDiff_snd.contDiffOn)

/-- A smooth profile in phase coordinates pulls back smoothly by the phase and the
rescaled physical space coordinate. -/
theorem contDiffOn_physicalGraph_pullback {a₀ s₀ R : ℝ} {phase : ℝ × E → ℝ}
    {profile : ℝ × E → F}
    (hprofile : ContDiffOn ℝ ∞ profile (Ioi a₀ ×ˢ Metric.ball 0 R))
    (hphase : ContDiffOn ℝ ∞ phase (physicalGraphTail s₀ R))
    (habove : ∀ p ∈ physicalGraphTail s₀ R, a₀ < phase p) :
    ContDiffOn ℝ ∞ (fun p => profile (phase p, (physicalToSimilarity p).2))
      (physicalGraphTail s₀ R) :=
  hprofile.comp (hphase.prodMk (contDiffOn_physicalToSimilarity s₀ R).snd)
    (fun p hp => ⟨habove p hp, (mapsTo_physicalToSimilarity s₀ R hp).2⟩)

variable [CompleteSpace E]

/-- A smooth bounded graph with positive time slope determines a smooth physical phase.
The corresponding inverse coordinates land in the phase domain, recover physical points,
and recover every phase point whose forward image lies in the cone. When the radius is
positive, every axis phase time above `a₀ + 2 * B` is recovered at its exact graph time. -/
theorem exists_physical_graph_tail_inverse {a₀ B R : ℝ} {ψ : ℝ × E → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (Ioi a₀ ×ˢ Metric.ball 0 R))
    (hbound : ∀ z ∈ Ioi a₀ ×ˢ Metric.ball 0 R, |ψ z| ≤ B)
    (hslope : ∀ z ∈ Ioi a₀ ×ˢ Metric.ball 0 R, 0 < 1 + fderiv ℝ ψ z (1, 0)) :
    ∃ phase : ℝ × E → ℝ,
      ContDiffOn ℝ ∞ phase (physicalGraphTail (a₀ + B) R) ∧
      ContDiffOn ℝ ∞ (fun p => (phase p, (physicalToSimilarity p).2))
        (physicalGraphTail (a₀ + B) R) ∧
      (∀ p ∈ physicalGraphTail (a₀ + B) R,
        (phase p, (physicalToSimilarity p).2) ∈ Ioi a₀ ×ˢ Metric.ball 0 R ∧
        phase p + ψ (phase p, (physicalToSimilarity p).2) = -Real.log (-p.1) ∧
        physicalGraphMap ψ (phase p, (physicalToSimilarity p).2) = p) ∧
      (∀ z ∈ Ioi a₀ ×ˢ Metric.ball 0 R, physicalGraphMap ψ z ∈ physicalGraphTail (a₀ + B) R →
        (phase (physicalGraphMap ψ z), (physicalToSimilarity (physicalGraphMap ψ z)).2) = z) ∧
      ∀ a : ℝ, 0 < R → a₀ + 2 * B < a →
        (-Real.exp (-(a + ψ (a, 0))), (0 : E)) ∈ physicalGraphTail (a₀ + B) R ∧
        (phase (-Real.exp (-(a + ψ (a, 0))), 0),
          (physicalToSimilarity (-Real.exp (-(a + ψ (a, 0))), (0 : E))).2) = (a, 0) := by
  obtain ⟨b, hbDiff, hb, hleft, _⟩ := exists_graph_tail_inverse hψ hbound hslope
  let phase := fun p : ℝ × E => b (physicalToSimilarity p)
  have hsim := contDiffOn_physicalToSimilarity (E := E) (a₀ + B) R
  have hmaps := mapsTo_physicalToSimilarity (E := E) (a₀ + B) R
  have hphase : ContDiffOn ℝ ∞ phase (physicalGraphTail (a₀ + B) R) := hbDiff.comp hsim hmaps
  refine ⟨phase, hphase, hphase.prodMk hsim.snd, ?_, ?_, ?_⟩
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
  · intro a hR hlate
    have hy : (0 : E) ∈ Metric.ball 0 R := Metric.mem_ball_self hR
    have hB := (abs_nonneg _).trans (hbound (a₀ + 1, 0) ⟨lt_add_one a₀, hy⟩)
    have ha : a₀ < a := by linarith only [hB, hlate]
    have hgraph : a₀ + B < a + ψ (a, 0) := by
      have hlo := (abs_le.mp (hbound (a, 0) ⟨ha, hy⟩)).1
      linarith only [hlo, hlate]
    have hsimAxis : (a + ψ (a, 0), (0 : E)) ∈ Ioi (a₀ + B) ×ˢ Metric.ball 0 R :=
      ⟨hgraph, hy⟩
    have haxis : similarityToPhysical (a + ψ (a, 0), (0 : E)) =
        (-Real.exp (-(a + ψ (a, 0))), (0 : E)) := by
      simp only [similarityToPhysical, smul_zero]
    refine ⟨haxis ▸ mapsTo_similarityToPhysical (a₀ + B) R hsimAxis, ?_⟩
    rw [← haxis, physicalToSimilarity_similarityToPhysical]
    exact Prod.ext (by
      change b (physicalToSimilarity (similarityToPhysical (a + ψ (a, 0), (0 : E)))) = a
      rw [physicalToSimilarity_similarityToPhysical]
      exact hleft a 0 ha hy hgraph) rfl

end NLW
