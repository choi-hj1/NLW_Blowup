module

public import NLW.Acoustic.OuterExactQuietCubic
import all NLW.Acoustic.FinitePhysicalTensorSolution
import NLW.Angular.FrameChart
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The correction `B₁` as a function on the lifted section

Section 4.1. The correction of the layer construction is defined on the whole sphere, since the
angles are translated in the charts. It extends to a smooth function of the two angles of period one
and of the point of space, constant along the rays near the sphere. This function has the values
required in `OuterExactQuietLink`. The correction `B₁` is the one of Lemma 3.10.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Phys" => AcousticPhysicalSectionPoint

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  {H : SeedTaperHistory hN hΛ aStar d r}

private theorem contDiffAt_normalize {x : Space} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (fun x : Space ↦ (sphereNormalize x : Space)) x := by
  have h : ContDiffAt ℝ ∞ (fun x : Space ↦ ‖x‖⁻¹ • x) x :=
    ((contDiffAt_norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)).smul contDiffAt_id
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hx] with z hz
  exact coe_sphereNormalize_of_ne_zero hz

/-- The correction `B₁` of the layer construction is a smooth function on the lifted section with
unit periods. In every chart of the packet atlas it is the correction of the traces `T`. -/
theorem exists_outerExactQuietLink (T : SeedTaperTraces H.family.atlas) (u : H.Index) :
    ∃ Hs : Angles × Space → ℝ, ContDiff ℝ ∞ Hs ∧ AcousticPhysicalPeriodic (fun z : Phys ↦ Hs z.2) ∧
      OuterExactQuietLink T u Hs := by
  obtain ⟨g, hg⟩ := T.correction_good.2
  let A := H.family.atlas
  let χ : Space → ℝ := fun x ↦ Real.smoothTransition (4 * ‖x‖ ^ 2 - 1)
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const)
  let Hs : Angles × Space → ℝ := fun z ↦ χ z.2 * g u 0 ((2 * Real.pi) • z.1) (sphereNormalize z.2)
  have hdom (k : H.family.ChartIndex) {y : ℝ × ℝ} (hy : y ∈ A.disk k) (α : ℝ × ℝ) :
      ((0, y), α) ∈ A.dom k :=
    ⟨⟨⟨by change (-2 : ℝ) < 0; norm_num, by change (0 : ℝ) < 2; norm_num⟩, hy⟩, mem_univ _⟩
  -- The value in a chart.
  have hval (k : H.family.ChartIndex) (hk : k.1 = u) {y : ℝ × ℝ} (hy : y ∈ A.disk k) (θ : Angles) :
      g u 0 ((2 * Real.pi) • θ) (A.point k y) =
        T.correction k ((0, y), (2 * Real.pi) • θ + (A.shear / u.eps) • y) := by
    subst hk
    have h := hg k (hdom k hy ((2 * Real.pi) • θ + (A.shear / k.1.eps) • y))
    rw [h]
    change _ = g k.1 0 ((2 * Real.pi) • θ + (A.shear / k.1.eps) • y - (A.shear / k.1.eps) • y) (A.point k y)
    rw [add_sub_cancel_right]
  refine ⟨Hs, contDiff_iff_contDiffAt.mpr fun z ↦ ?_, ?_, fun k hk y hy θ ↦ ?_⟩
  · by_cases hz : z.2 = 0
    · have h : Hs =ᶠ[𝓝 z] fun _ ↦ 0 := by
        have hc : ContinuousAt (fun z : Angles × Space ↦ 4 * ‖z.2‖ ^ 2 - 1) z := by fun_prop
        have h₀ : 4 * ‖z.2‖ ^ 2 - 1 < 0 := by
          rw [hz, norm_zero]
          norm_num
        filter_upwards [hc.eventually (gt_mem_nhds h₀)] with x hx
        exact mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos (le_of_lt hx)) _
      exact contDiffAt_const.congr_of_eventuallyEq h
    · refine (hχ.contDiffAt.comp z contDiffAt_snd).mul ?_
      obtain ⟨k, hk, hfront, hv⟩ := A.cover u (sphereNormalize z.2)
      change k.1 = u at hk
      subst hk
      let p := A.center k
      have hn : ContDiffAt ℝ ∞ (fun x : Angles × Space ↦ (sphereNormalize x.2 : Space)) z :=
        (contDiffAt_normalize hz).comp z contDiffAt_snd
      let L := outerGlobalProjection p k.1.radius
      have hL : ContDiffAt ℝ ∞ (fun x : Angles × Space ↦ L (sphereNormalize x.2)) z :=
        L.contDiff.contDiffAt.comp z hn
      have hv' : L (sphereNormalize z.2) ∈ A.disk k := by
        change outerGlobalProjection p k.1.radius (sphereNormalize z.2 : Space) ∈ A.disk k
        rw [outerGlobalProjection_apply]
        exact hv
      have hR : 1 ≤ k.1.radius := (H.packet k.1).radius_ge_one
      have hc : ContinuousAt (fun x : Angles × Space ↦
          sphereFrame p (k.1.radius • (sphereNormalize x.2 : Space)) 2) z := by
        have h : Continuous fun x : Space ↦ sphereFrame p (k.1.radius • x) 2 := by fun_prop
        exact h.continuousAt.comp (f := fun x : Angles × Space ↦ (sphereNormalize x.2 : Space)) hn.continuousAt
      have he : (fun x : Angles × Space ↦ g k.1 0 ((2 * Real.pi) • x.1) (sphereNormalize x.2)) =ᶠ[𝓝 z]
          fun x ↦ T.correction k ((0, L (sphereNormalize x.2)),
            (2 * Real.pi) • x.1 + (A.shear / k.1.eps) • L (sphereNormalize x.2)) := by
        filter_upwards [hL.continuousAt.eventually ((A.disk_open k).mem_nhds hv'),
          hc.eventually (lt_mem_nhds hfront.2)] with x h₁ h₂
        have hx : k.1.radius • (sphereNormalize x.2 : Space) ∈ frameChartHemisphere p k.1.radius := by
          refine ⟨?_, h₂⟩
          rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hR),
            mem_sphere_zero_iff_norm.mp (sphereNormalize x.2).2, mul_one]
        have h₃ := A.point_projection hx
        have h₄ : L (sphereNormalize x.2) = frameProjection p (k.1.radius • (sphereNormalize x.2 : Space)) :=
          outerGlobalProjection_apply _ _ _
        have h₆ : A.point k (L (sphereNormalize x.2)) = sphereNormalize x.2 := by
          rw [h₄]
          exact h₃
        have h₅ := hval k rfl h₁ x.1
        rw [h₆] at h₅
        exact h₅
      refine ContDiffAt.congr_of_eventuallyEq ?_ he
      have hin : ContDiffAt ℝ ∞ (fun x : Angles × Space ↦ (((0 : ℝ), L (sphereNormalize x.2)),
          (2 * Real.pi) • x.1 + (A.shear / k.1.eps) • L (sphereNormalize x.2))) z :=
        (contDiffAt_const.prodMk hL).prodMk ((contDiffAt_fst.const_smul _).add (hL.const_smul _))
      exact ContDiffAt.comp (g := T.correction k) z (T.correction_good.reg.contDiffAt (hdom k hv' _)) hin
  · have hper (θ : Angles) (v : UnitSphere) :
        g u 0 ((2 * Real.pi) • (θ + (1, 0))) v = g u 0 ((2 * Real.pi) • θ) v ∧
          g u 0 ((2 * Real.pi) • (θ + (0, 1))) v = g u 0 ((2 * Real.pi) • θ) v := by
      obtain ⟨k, hk, hfront, hv⟩ := A.cover u v
      change k.1 = u at hk
      subst hk
      have h₃ : A.point k (frameProjection (A.center k) (A.radius k.1 • (v : Space))) = v :=
        A.point_projection hfront
      have h₁ (θ : Angles) := hval k rfl hv θ
      rw [h₃] at h₁
      let y := frameProjection (A.center k) (A.radius k.1 • (v : Space))
      let c := (A.shear / k.1.eps) • y
      let α := (2 * Real.pi) • θ + (A.shear / k.1.eps) • y
      have p₁ := T.correction_good.reg.per₁ k (0, y) (hdom k hv 0).1 α.2 α.1
      have p₂ := T.correction_good.reg.per₂ k (0, y) (hdom k hv 0).1 α.1 α.2
      constructor
      · rw [h₁, h₁]
        refine Eq.trans (congrArg (fun β ↦ T.correction k ((0, y), β)) (Prod.ext ?_ ?_)) p₁
        · change 2 * Real.pi * (θ.1 + 1) + c.1 = 2 * Real.pi * θ.1 + c.1 + 2 * Real.pi
          ring
        · change 2 * Real.pi * (θ.2 + 0) + c.2 = 2 * Real.pi * θ.2 + c.2
          rw [add_zero]
      · rw [h₁, h₁]
        refine Eq.trans (congrArg (fun β ↦ T.correction k ((0, y), β)) (Prod.ext ?_ ?_)) p₂
        · change 2 * Real.pi * (θ.1 + 0) + c.1 = 2 * Real.pi * θ.1 + c.1
          rw [add_zero]
        · change 2 * Real.pi * (θ.2 + 1) + c.2 = 2 * Real.pi * θ.2 + c.2 + 2 * Real.pi
          ring
    intro i z
    have h₂ : (z + acousticPhysicalAnglePeriod i).2.2 = z.2.2 := add_zero _
    change χ (z + acousticPhysicalAnglePeriod i).2.2 * g u 0 ((2 * Real.pi) • (z.2.1 +
      (acousticPhysicalAnglePeriod i).2.1)) (sphereNormalize (z + acousticPhysicalAnglePeriod i).2.2) = _
    rw [h₂]
    refine congrArg (χ z.2.2 * ·) ?_
    fin_cases i
    · exact (hper z.2.1 (sphereNormalize z.2.2)).1
    · exact (hper z.2.1 (sphereNormalize z.2.2)).2
  · have h₁ : ‖(A.point k y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp (A.point k y).2
    have h₂ : (A.point k y : Space) ≠ 0 := norm_ne_zero_iff.mp (h₁.trans_ne one_ne_zero)
    have h₃ : sphereNormalize (A.point k y : Space) = A.point k y := by
      apply Subtype.ext
      rw [coe_sphereNormalize_of_ne_zero h₂, h₁, inv_one, one_smul]
    change χ (A.point k y : Space) * g u 0 ((2 * Real.pi) • θ) (sphereNormalize (A.point k y : Space)) = _
    rw [h₃, hval k hk hy θ]
    have h₄ : χ (A.point k y : Space) = 1 := by
      change Real.smoothTransition (4 * ‖(A.point k y : Space)‖ ^ 2 - 1) = 1
      rw [h₁]
      exact Real.smoothTransition.one_of_one_le (by norm_num)
    rw [h₄, one_mul]

end SeedTaperHistory

end NLW
