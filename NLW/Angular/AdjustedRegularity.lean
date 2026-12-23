module

public import NLW.Angular.TraceRegularity

import NLW.Angular.HeatEstimates

/-! # Joint regularity of the adjusted spherical heat inverse on the closed slab -/

public section

open Set
open scoped ContDiff

namespace NLW

/-- Every normalized angular word of the adjusted heat solution is jointly
smooth on the closed forward time domain away from the ambient origin. -/
theorem contDiffOn_normalized_angularHeatAdjusted
    {f : ℝ → Space → ℝ} {F Uₐ : Space → ℝ} {J D₁ a c : ℝ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hF : ContDiff ℝ ∞ F)
    (hUₐ : ContDiff ℝ ∞ Uₐ) (hJ : 0 < J) (ha : 0 ≤ a) (hb : 1 ≤ D₁ ^ 2)
    (hc : 0 < c) (hcb : c ≤ D₁ ^ 2) (hdec : HasScaledSphereSourceDecay J a c f)
    (w : List (Fin 3 × Fin 3)) :
    ContDiffOn ℝ ∞
      (Function.uncurry (normalizedSphereWord J (angularHeatAdjusted J D₁ a f F Uₐ) w))
      (normalizedHeatDomain a) := by
  obtain ⟨G, hG, heq⟩ :=
    exists_contDiffOn_scaledSphereWord_angularHeatAdjusted_joint_extension
      hf hF hUₐ hJ ha hb hc hcb hdec w
  let P (p : ℝ × Space) : ℝ × Space := (p.1, (sphereNormalize p.2 : Space))
  have hP : ContDiffOn ℝ ∞ P (normalizedHeatDomain a) := by
    intro p hp
    have hn := (contDiffAt_sphereNormalize hp.2).comp p contDiff_snd.contDiffAt
    exact (contDiff_fst.contDiffAt.prodMk hn).contDiffWithinAt
  have hmap : MapsTo P (normalizedHeatDomain a) (Ici a ×ˢ (univ : Set Space)) :=
    fun _ hp => ⟨hp.1, mem_univ _⟩
  apply (hG.comp hP hmap).congr
  intro p hp
  exact (heq p.1 hp.1 (sphereNormalize p.2)).symm

/-- The adjusted solution with a smooth initial inverse representative has a
jointly smooth ambient extension on the entire closed slab `[a, 1] × Space`. -/
theorem exists_contDiffOn_angularHeatAdjusted_joint_extension_on_Icc
    {f : ℝ → Space → ℝ} {F Uₐ : Space → ℝ} {J D₁ a : ℝ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (hF : ContDiff ℝ ∞ F)
    (hUₐ : ContDiff ℝ ∞ Uₐ) (hJ : 1 ≤ J) (ha : 0 ≤ a) (_ha₁ : a ≤ 1)
    (hb : 1 ≤ D₁ ^ 2) (hdec : HasScaledSphereSourceDecay J a 1 f)
    (_hext : ∀ z : UnitSphere, Uₐ (z : Space) =
      angularHeatInverse (1 / (2 * J)) (D₁ ^ 2) a f a z) :
    ∃ G : ℝ × Space → ℝ, ContDiffOn ℝ ∞ G (Icc a 1 ×ˢ (univ : Set Space)) ∧
      ∀ t ∈ Icc a 1, ∀ y : UnitSphere, G (t, y) = angularHeatAdjusted J D₁ a f F Uₐ t y := by
  obtain ⟨G, hG, heq⟩ := exists_contDiffOn_angularHeatAdjusted_joint_extension
    hf hF hUₐ (zero_lt_one.trans_le hJ) ha hb zero_lt_one hb hdec
  exact ⟨G, hG.mono (fun _ hp => ⟨hp.1.1, hp.2⟩), fun t ht y => heq t ht.1 y⟩

end NLW
