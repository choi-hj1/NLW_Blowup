module

public import NLW.Acoustic.BaseFamilySeedInputsPointwise
import NLW.Acoustic.BaseFamilyInteriorShell
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The true linearization in the two representations

Lemma 3.1, Lemma 3.2 and Section 6.5. The interior expression of a graph `g = ξ + α U` is `2 α κ`
times the scaled expression of `U`, for every graph with nonzero denominators. Hence the variations
of the two expressions in the directions `h = α V` and `V` have the same ratio. No equation is
assumed for the graph.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Chart" => ℝ × ℝ × Space

/-- The variation of the scaled expression at the graph jets `p, H` on the jets `q, K`. -/
@[expose] noncomputable def seedLinearizedOuter (α L κ δ : ℝ) (p : AcousticOuterFirstJet)
    (H : AcousticOuterSecondJet) (q : AcousticOuterFirstJet) (K : AcousticOuterSecondJet) : ℝ :=
  acousticOuterPrincipal α L κ p K +
    fderiv ℝ (fun x => acousticOuterResidual α L κ δ x H) p q

private theorem continuous_numerator (α L κ : ℝ) : Continuous (acousticOuterNumerator α L κ) := by
  unfold acousticOuterNumerator ScaledAcousticJet.numerator ScaledAcousticJet.gradSq acousticOuterJet
  dsimp only
  fun_prop

private theorem continuous_slope (α : ℝ) : Continuous (acousticOuterSlope α) := by
  unfold acousticOuterSlope ScaledAcousticJet.slope acousticOuterJet
  dsimp only
  fun_prop

/-- Lemma 3.2 and Section 6.5: the variation of the interior expression at the graph `g = ξ + α U`
in the direction `h = α V`, at a point with `0 < κ` and `α L κ < 1`, is `2 α κ` times the variation
of the scaled expression at `U` in the direction `V`. The functions are of class `C²` at the point,
the relations hold on the rays near it, and the two denominators of the scaled expression are
nonzero. -/
theorem acousticInteriorVariation_eq_seedLinearizedOuter {α L δ a κ : ℝ} {y : UnitSphere}
    {U V : Chart → ℝ} {g h : ST → ℝ} (b e : OrthonormalBasis (Fin 3) ℝ Space)
    (he : e 0 = (y : Space)) (hα : 0 < α) (hL : 0 < L) (hαL : α * L < 1) (hκ : 0 < κ)
    (hb : α * L * κ < 1) (hU : ContDiffAt ℝ 2 U (a, κ, (y : Space)))
    (hV : ContDiffAt ℝ 2 V (a, κ, (y : Space)))
    (hg : ContDiffAt ℝ 2 g (a, Real.sinh (radialXi α L κ) • (y : Space)))
    (hh : ContDiffAt ℝ 2 h (a, Real.sinh (radialXi α L κ) • (y : Space)))
    (hgU : ∀ᶠ q : Chart in 𝓝 (a, κ, (y : Space)),
      g (q.1, Real.sinh (radialXi α L q.2.1) • (sphereNormalize q.2.2 : Space)) =
        radialXi α L q.2.1 + α * U (q.1, q.2.1, (sphereNormalize q.2.2 : Space)))
    (hhV : ∀ᶠ q : Chart in 𝓝 (a, κ, (y : Space)),
      h (q.1, Real.sinh (radialXi α L q.2.1) • (sphereNormalize q.2.2 : Space)) =
        α * V (q.1, q.2.1, (sphereNormalize q.2.2 : Space)))
    (hN : acousticOuterNumerator α L κ (acousticOuterFirst
      (scaledAcousticGraphJet (nullSphereRadius (α * L)) U a κ y e)) ≠ 0)
    (hw : acousticOuterSlope α (acousticOuterFirst
      (scaledAcousticGraphJet (nullSphereRadius (α * L)) U a κ y e)) ≠ 0) :
    let z : ST := (a, Real.sinh (radialXi α L κ) • (y : Space))
    let j := fun G : Chart → ℝ => scaledAcousticGraphJet (nullSphereRadius (α * L)) G a κ y e
    acousticInteriorVariation α δ (acousticInteriorCartesianFirst b g z)
        (acousticInteriorCartesianFirst b h z) (acousticInteriorCartesianSecond b g z)
          (acousticInteriorCartesianSecond b h z) =
      2 * α * κ * seedLinearizedOuter α L κ δ (acousticOuterFirst (j U)) (acousticOuterSecond (j U))
        (acousticOuterFirst (j V)) (acousticOuterSecond (j V)) := by
  intro z j
  have hd : ScaledAcousticJet.chartDenom α L κ ≠ 0 := (sub_pos.mpr hb).ne'
  let gs : ℝ → ST → ℝ := fun s q => g q + s * 1 * h q
  let Us : ℝ → Chart → ℝ := fun s q => U q + s * V q
  have hgs₀ : gs 0 = g := funext fun q => by simp [gs]
  have hUs₀ : Us 0 = U := funext fun q => by simp [Us]
  have hUs (s : ℝ) : ContDiffAt ℝ 2 (Us s) (a, κ, (y : Space)) := hU.add (contDiffAt_const.mul hV)
  have hgs (s : ℝ) : ContDiffAt ℝ 2 (gs s) z := hg.add (contDiffAt_const.mul hh)
  -- the jets along the line of graphs
  have hp : HasDerivAt (fun s => acousticInteriorCartesianFirst b (gs s) z)
      (acousticInteriorCartesianFirst b h z) 0 := by
    have h₁ := hasDerivAt_acousticInteriorCartesianFirst_affine b
      (hg.differentiableAt (by simp)) (hh.differentiableAt (by simp)) 1
    rwa [one_smul] at h₁
  have hH : HasDerivAt (fun s => acousticInteriorCartesianSecond b (gs s) z)
      (acousticInteriorCartesianSecond b h z) 0 := by
    have h₁ := hasDerivAt_acousticInteriorCartesianSecond_affine b hg hh 1
    rwa [one_smul] at h₁
  have hj (s : ℝ) := acousticOuter_scaledAcousticGraphJet_add_mul (J := nullSphereRadius (α * L)) e
    hU hV s
  have hpo : HasDerivAt (fun s => acousticOuterFirst (j (Us s))) (acousticOuterFirst (j V)) 0 := by
    have h₁ : (fun s => acousticOuterFirst (j (Us s))) =
        fun s => acousticOuterFirst (j U) + s • acousticOuterFirst (j V) := funext fun s => (hj s).1
    rw [h₁]
    simpa only [one_smul] using
      ((hasDerivAt_id' (0 : ℝ)).smul_const (acousticOuterFirst (j V))).const_add _
  have hHo : HasDerivAt (fun s => acousticOuterSecond (j (Us s))) (acousticOuterSecond (j V)) 0 := by
    have h₁ : (fun s => acousticOuterSecond (j (Us s))) =
        fun s => acousticOuterSecond (j U) + s • acousticOuterSecond (j V) :=
      funext fun s => (hj s).2
    rw [h₁]
    simpa only [one_smul] using
      ((hasDerivAt_id' (0 : ℝ)).smul_const (acousticOuterSecond (j V))).const_add _
  -- the denominators near the graph
  have hN' : ∀ᶠ s in 𝓝 (0 : ℝ), acousticOuterNumerator α L κ (acousticOuterFirst (j (Us s))) ≠ 0 := by
    refine ((continuous_numerator α L κ).continuousAt.comp hpo.continuousAt).eventually_ne ?_
    change acousticOuterNumerator α L κ (acousticOuterFirst (j (Us 0))) ≠ 0
    rwa [hUs₀]
  have hw' : ∀ᶠ s in 𝓝 (0 : ℝ), acousticOuterSlope α (acousticOuterFirst (j (Us s))) ≠ 0 := by
    refine ((continuous_slope α).continuousAt.comp hpo.continuousAt).eventually_ne ?_
    change acousticOuterSlope α (acousticOuterFirst (j (Us 0))) ≠ 0
    rwa [hUs₀]
  have hres (s : ℝ) (h₁ : acousticOuterNumerator α L κ (acousticOuterFirst (j (Us s))) ≠ 0)
      (h₂ : acousticOuterSlope α (acousticOuterFirst (j (Us s))) ≠ 0) :=
    seedInputs_cartesian_residual_eq (δ := δ) b hα hL hαL hκ hb (hUs s) (hgs s) (by
      filter_upwards [hgU, hhV] with q h₃ h₄
      change g _ + s * 1 * h _ = _ + α * (U _ + s * V _)
      rw [h₃, h₄]
      ring) (Or.inr ⟨e, he, h₁, h₂⟩)
  have h₀ := hres 0 hN'.self_of_nhds hw'.self_of_nhds
  have hin := hasDerivAt_acousticInteriorResidual (α := α) (δ := δ) hp hH h₀.2.1 h₀.1
  have hout := hasDerivAt_scaledAcousticGraphRhs (δ := δ) he (Eventually.of_forall hUs) hd hw' hpo
    hHo hN'.self_of_nhds hw'.self_of_nhds
  have h₁ := hin.unique ((hout.const_mul (2 * α * κ)).congr_of_eventuallyEq (by
    filter_upwards [hN', hw'] with s h₁ h₂
    exact (hres s h₁ h₂).2.2))
  dsimp only [Function.comp_apply] at h₁
  rw [hgs₀, hUs₀] at h₁
  exact h₁

end NLW
