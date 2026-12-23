module

public import NLW.Acoustic.SeedTaperScaled
import NLW.Angular.ChartSourceJets
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The layer potential on the sphere

Section 4.2: the layer in the original variables. The potential is a function of the two angles, the
null height and the point of the sphere, defined by the graphs over the whole sphere. Near each
point it is the function of one chart with translated angles, if the graphs and the potential come
from functions on the sphere and the graphs are decreasing.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology RealInnerProductSpace

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Cover" => Angles × ℝ × Space

namespace SeedTaperAtlas

variable {ι K : Type*} (A : SeedTaperAtlas ι K)

/-- The function on the angles, the null height and the sphere whose
restriction to the graphs `κ = b` is `s`. -/
@[expose] def coverLift (b s : ι → ℝ → Angles → UnitSphere → ℝ) (i : ι) (q : Cover) : ℝ :=
  seedTaperLift (A.left i) A.hi (fun r ↦ b i r q.1 (sphereNormalize q.2.2))
    (fun r ↦ s i r q.1 (sphereNormalize q.2.2)) q.2.1

/-- The chart position of a point of space, after radial normalization. -/
@[expose] def coverPosition (k : K) (x : Space) : ℝ × ℝ :=
  frameProjection (A.center k) (A.radius (A.base k) • (sphereNormalize x : Space))

/-- The scaled chart coordinates of a point of the cover. -/
@[expose] def coverChart (k : K) (q : Cover) : Lift :=
  (((q.2.1 - 1) / A.eps (A.base k), A.coverPosition k q.2.2),
    q.1 + (A.shear / A.eps (A.base k)) • A.coverPosition k q.2.2)

/-- The function in the scaled null coordinate of one chart. -/
@[expose] def scaledLift (B S : K → Lift → ℝ) (k : K) (p : Lift) : ℝ :=
  A.chartLift B S k ((1 + A.eps (A.base k) * p.1.1, p.1.2), p.2)

variable {A} {B S : K → Lift → ℝ} {b s : ι → ℝ → Angles → UnitSphere → ℝ}

theorem contDiffAt_coverPosition (k : K) {x : Space} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (A.coverPosition k) x := by
  have h1 : ContDiffAt ℝ ∞ (fun x : Space ↦
      A.radius (A.base k) • (sphereNormalize x : Space)) x :=
    (contDiffAt_sphereNormalize hx).const_smul (A.radius (A.base k))
  exact (contDiff_frameProjection (A.center k)).contDiffAt.comp x h1

theorem contDiffAt_coverChart (k : K) {q : Cover} (hq : q.2.2 ≠ 0) :
    ContDiffAt ℝ ∞ (A.coverChart k) q := by
  have h1 : ContDiffAt ℝ ∞ (fun q : Cover ↦ A.coverPosition k q.2.2) q :=
    (contDiffAt_coverPosition k hq).comp (f := fun q : Cover ↦ q.2.2) q contDiffAt_snd.snd
  exact (((contDiffAt_snd.fst.sub contDiffAt_const).div_const _).prodMk h1).prodMk
    (contDiffAt_fst.add ((contDiffAt_const (c := A.shear / A.eps (A.base k))).smul h1))

/-- Near a point of the sphere in the chart, the function on the cover is the
function of the chart. -/
theorem coverLift_eventuallyEq (hB : ∀ k, EqOn (B k) (A.pull b k) (A.dom k))
    (hS : ∀ k, EqOn (S k) (A.pull s k) (A.dom k)) (hBr : SeedTaperReg A.toSeedTaperWindow B)
    (hneg : ∀ k, ∀ q ∈ A.dom k, seedTaperDir seedTaperNull B k q < 0) {k : K} (θ : Angles) (κ : ℝ)
    {v : UnitSphere} (hv : A.radius (A.base k) • (v : Space) ∈
      frameChartHemisphere (A.center k) (A.radius (A.base k)))
    (hvd : frameProjection (A.center k) (A.radius (A.base k) • (v : Space)) ∈ A.disk k) :
    A.coverLift b s (A.base k) =ᶠ[𝓝 (θ, κ, (v : Space))] A.scaledLift B S k ∘ A.coverChart k := by
  have hv0 : (v : Space) ≠ 0 := norm_ne_zero_iff.mp
    ((mem_sphere_zero_iff_norm.mp v.property).trans_ne one_ne_zero)
  have hc : ContinuousAt (fun q : Cover ↦ (sphereNormalize q.2.2 : Space)) (θ, κ, (v : Space)) :=
    (contDiffAt_sphereNormalize hv0).continuousAt.comp (f := fun q : Cover ↦ q.2.2)
      (x := (θ, κ, (v : Space))) (by fun_prop)
  have h1 : ∀ᶠ q : Cover in 𝓝 (θ, κ, (v : Space)), A.coverPosition k q.2.2 ∈ A.disk k := by
    have h2 : ContinuousAt (fun q : Cover ↦ A.coverPosition k q.2.2) (θ, κ, (v : Space)) :=
      (contDiffAt_coverPosition k hv0).continuousAt.comp (f := fun q : Cover ↦ q.2.2)
        (x := (θ, κ, (v : Space))) (by fun_prop)
    refine h2.eventually ((A.disk_open k).mem_nhds ?_)
    change frameProjection _ (_ • (sphereNormalize (v : Space) : Space)) ∈ _
    rwa [sphereNormalize_coe]
  have hJ := A.radius_pos (A.base k)
  have h2 : ∀ᶠ q : Cover in 𝓝 (θ, κ, (v : Space)),
      A.radius (A.base k) • (sphereNormalize q.2.2 : Space) ∈
        frameChartHemisphere (A.center k) (A.radius (A.base k)) := by
    have h3 : 0 < ⟪A.radius (A.base k) • (sphereNormalize (v : Space) : Space),
        (A.center k : Space)⟫ := by
      rw [sphereNormalize_coe]
      exact (mem_frameChartHemisphere_iff.mp hv).2
    have h4 : ContinuousAt (fun q : Cover ↦ ⟪A.radius (A.base k) •
        (sphereNormalize q.2.2 : Space), (A.center k : Space)⟫) (θ, κ, (v : Space)) := by
      have h5 : ContinuousAt (fun q : Cover ↦ A.radius (A.base k) •
        (sphereNormalize q.2.2 : Space)) (θ, κ, (v : Space)) :=
          hc.const_smul (A.radius (A.base k))
      exact h5.inner continuousAt_const
    filter_upwards [h4.eventually (lt_mem_nhds h3)] with q hq
    refine mem_frameChartHemisphere_iff.mpr ⟨?_, hq⟩
    rw [norm_smul, norm_sphereNormalize, mul_one, Real.norm_eq_abs, abs_of_pos hJ]
  filter_upwards [h1, h2] with q hq hq'
  have hpt : A.point k (A.coverPosition k q.2.2) = sphereNormalize q.2.2 := A.point_projection hq'
  have he := (A.eps_pos (A.base k)).ne'
  have hκ : 1 + A.eps (A.base k) * ((q.2.1 - 1) / A.eps (A.base k)) = q.2.1 := by
    field_simp
    ring
  let p : Lift := ((q.2.1, A.coverPosition k q.2.2),
    q.1 + (A.shear / A.eps (A.base k)) • A.coverPosition k q.2.2)
  have hrhs : (A.scaledLift B S k ∘ A.coverChart k) q = A.chartLift B S k p := by
    simp only [Function.comp_apply, scaledLift, coverChart, hκ, p]
  have hlo : A.left (A.base k) = A.lo k := (A.lo_eq k).symm
  rw [hrhs, coverLift, hlo]
  refine (seedTaperLift_congr (B := fun r ↦ B k ((r, p.1.2), p.2)) (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    (strictAntiOn_line hBr hneg (p := p) hq).injOn _).symm
  · refine (hB k (line_mem (p := p) hq hr)).trans ?_
    change b _ r (q.1 + _ - _) (A.point k (A.coverPosition k q.2.2)) = _
    rw [add_sub_cancel_right, hpt]
  · refine (hS k (line_mem (p := p) hq hr)).trans ?_
    change s _ r (q.1 + _ - _) (A.point k (A.coverPosition k q.2.2)) = _
    rw [add_sub_cancel_right, hpt]

/-- The derivative of the chart coordinates at a point of the sphere, in a
direction which is tangent to the sphere. -/
theorem fderiv_coverChart (k : K) (θ : Angles) (κ : ℝ) (v : UnitSphere) (θ' : Angles) (κ' : ℝ)
    {w : Space} (hw : ⟪(v : Space), w⟫ = 0) :
    fderiv ℝ (A.coverChart k) (θ, κ, (v : Space)) (θ', κ', w) =
      ((κ' / A.eps (A.base k), A.radius (A.base k) • frameProjection (A.center k) w),
        θ' + (A.shear / A.eps (A.base k)) • A.radius (A.base k) •
          frameProjection (A.center k) w) := by
  have hv1 : ‖(v : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp v.property
  have hv0 : (v : Space) ≠ 0 := norm_ne_zero_iff.mp (hv1.trans_ne one_ne_zero)
  let p₀ : Cover := (θ, κ, (v : Space))
  let S₁ := ContinuousLinearMap.snd ℝ Angles (ℝ × Space)
  have hx : HasFDerivAt (fun q : Cover ↦ q.2.2) ((ContinuousLinearMap.snd ℝ ℝ Space).comp S₁) p₀ :=
    (ContinuousLinearMap.hasFDerivAt ((ContinuousLinearMap.snd ℝ ℝ Space).comp S₁))
  have hn := HasFDerivAt.comp (g := fun y : Space ↦ (sphereNormalize y : Space))
    (f := fun q : Cover ↦ q.2.2) p₀ (hasFDerivAt_sphereNormalize hv0) hx
  have hy : HasFDerivAt (fun q : Cover ↦ A.coverPosition k q.2.2) _ p₀ :=
    (frameProjectionCLM (A.center k)).hasFDerivAt.comp p₀ (hn.const_smul (A.radius (A.base k)))
  have hκ₀ : HasFDerivAt (fun q : Cover ↦ q.2.1) ((ContinuousLinearMap.fst ℝ ℝ Space).comp S₁)
      p₀ := (ContinuousLinearMap.hasFDerivAt ((ContinuousLinearMap.fst ℝ ℝ Space).comp S₁))
  have hκ : HasFDerivAt (fun q : Cover ↦ (q.2.1 - 1) / A.eps (A.base k)) _ p₀ :=
    (hκ₀.sub_const 1).mul_const (A.eps (A.base k))⁻¹
  have h := (hκ.prodMk hy).prodMk
    ((hasFDerivAt_fst (𝕜 := ℝ) (p := p₀)).add (hy.const_smul (A.shear / A.eps (A.base k))))
  have hyw : frameProjectionCLM (A.center k) (A.radius (A.base k) • ((‖(v : Space)‖⁻¹ •
      (ContinuousLinearMap.id ℝ Space - (innerSL ℝ (sphereNormalize (v : Space) : Space)).smulRight
        (sphereNormalize (v : Space) : Space))) w)) =
          A.radius (A.base k) • frameProjection (A.center k) w := by
    rw [sphereNormalize_coe, hv1, inv_one, one_smul]
    change frameProjectionCLM (A.center k) (A.radius (A.base k) •
      (w - ⟪(v : Space), w⟫ • (v : Space))) = _
    rw [hw, zero_smul, sub_zero, map_smul]
    rfl
  refine (DFunLike.congr_fun h.fderiv (θ', κ', w)).trans ?_
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · change (A.eps (A.base k))⁻¹ * κ' = κ' / A.eps (A.base k)
    rw [div_eq_mul_inv, mul_comm]
  · exact hyw
  · exact congrArg (fun z ↦ θ' + (A.shear / A.eps (A.base k)) • z) hyw

end SeedTaperAtlas

end NLW
