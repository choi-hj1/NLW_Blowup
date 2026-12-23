module

public import NLW.Acoustic.SeedTaperCover
public import NLW.Acoustic.ScaledModelEstimate
import NLW.Cauchy.Rotation
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The model equation on the sphere and in the charts

Section 4.2: the residual of the model equation for a function of the angles, the null height and
the point of the sphere, on an orbit of the clock, equals the residual in a chart with translated
angles, for a function which is smooth near the point and a chart position in the disk.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Cover" => Angles × ℝ × Space
local notation "Chart" => ℝ × ℝ × Space

/-- The rotation derivatives of functions on the sphere depend on germs. -/
theorem seedTaper_sphereAngularDerivative_eventuallyEq {u u' : UnitSphere → ℝ} {v : UnitSphere}
    (h : u =ᶠ[𝓝 v] u') (i j : Fin 3) :
    sphereAngularDerivative i j u =ᶠ[𝓝 v] sphereAngularDerivative i j u' := by
  filter_upwards [h.eventuallyEq_nhds] with w hw
  unfold sphereAngularDerivative
  split_ifs with hij
  · have hc : ContinuousAt (fun s ↦ sphereMap (rotPlane i j hij s) w) 0 := by
      refine Topology.IsInducing.subtypeVal.continuousAt_iff.mpr ?_
      exact (hasDerivAt_rot_plane i j hij 0 (w : Space)).continuousAt
    have h0 : sphereMap (rotPlane i j hij 0) w = w :=
      Subtype.ext (rot_plane_zero_apply i j hij (w : Space))
    have h1 : ∀ᶠ z in 𝓝 (sphereMap (rotPlane i j hij 0) w), u z = u' z := by
      rw [h0]
      exact hw
    exact Filter.EventuallyEq.deriv_eq (hc.eventually h1)
  · rfl

theorem seedTaper_sphereLaplacian_congr {u u' : UnitSphere → ℝ} {v : UnitSphere}
    (h : u =ᶠ[𝓝 v] u') :
    sphereLaplacian u v = sphereLaplacian u' v :=
  congrArg (1 / 2 * ·) (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    (seedTaper_sphereAngularDerivative_eventuallyEq
      (seedTaper_sphereAngularDerivative_eventuallyEq h i j) i j).self_of_nhds)

/-- The intrinsic Laplacian of the restriction of a function which is smooth
near the point. -/
theorem seedTaper_sphereLaplacian_restrict {F : Space → ℝ} {v : UnitSphere}
    (hF : ∀ᶠ x in 𝓝 (v : Space), ContDiffAt ℝ ∞ F x) :
    sphereLaplacian (fun w ↦ F (w : Space)) v = sphericalLaplaceAt F (v : Space) := by
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hF
  let χ : ContDiffBump (v : Space) := ⟨r / 4, r / 2, by positivity, by linarith only [hr]⟩
  let F' : Space → ℝ := fun x ↦ χ x * F x
  have hs : ContDiff ℝ ∞ F' := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ Metric.ball (v : Space) r
    · exact χ.contDiff.contDiffAt.mul (hball x hx)
    · have hfar : r / 2 < dist x (v : Space) := by
        rw [Metric.mem_ball, not_lt] at hx
        linarith only [hx, hr]
      refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [(continuous_id.dist continuous_const).continuousAt.eventually
        (lt_mem_nhds hfar)] with z hz
      change r / 2 < dist z (v : Space) at hz
      change χ z * F z = 0
      rw [χ.zero_of_le_dist hz.le, zero_mul]
  have hnear : F' =ᶠ[𝓝 (v : Space)] F := by
    filter_upwards [χ.eventuallyEq_one] with x hx
    change χ x * F x = F x
    rw [hx, Pi.one_apply, one_mul]
  have h1 : (fun w : UnitSphere ↦ F (w : Space)) =ᶠ[𝓝 v] fun w : UnitSphere ↦ F' (w : Space) :=
    (continuous_subtypeVal.continuousAt.eventually hnear).mono fun _ hw ↦ hw.symm
  rw [seedTaper_sphereLaplacian_congr h1, sphereLaplacian_restrict hs]
  have h2 : fderiv ℝ F' =ᶠ[𝓝 (v : Space)] fderiv ℝ F := hnear.fderiv
  simp only [sphericalLaplaceAt, h2.fderiv_eq, h2.self_of_nhds,
    InnerProductSpace.laplacian_congr_nhds hnear |>.self_of_nhds]

namespace SeedTaperAtlas

variable {ι K : Type*} {A : SeedTaperAtlas ι K}

/-- A function on the cover in the charts with translated angles. -/
@[expose] def coverPull (A : SeedTaperAtlas ι K) (G : ι → Cover → ℝ) : K → Lift → ℝ :=
  A.pull fun i κ θ v ↦ G i (θ, κ, (v : Space))

/-- The point of the cover with given chart coordinates. -/
@[expose] def coverBack (A : SeedTaperAtlas ι K) (k : K) (p : Lift) : Cover :=
  (p.2 - (A.shear / A.eps (A.base k)) • p.1.2, p.1.1, (A.point k p.1.2 : Space))

private theorem contDiffAt_back {k : K} {p : Lift} (hp : p.1.2 ∈ A.disk k) :
    ContDiffAt ℝ ∞ (coverBack A k) p := by
  have h1 : ContDiffAt ℝ ∞ (fun y ↦ (A.point k y : Space)) p.1.2 := by
    have h2 : ContDiffAt ℝ ∞ (fun y ↦ (A.radius (A.base k))⁻¹ •
        frameChart (A.center k) (A.radius (A.base k)) y) p.1.2 :=
      (contDiffAt_frameChart (A.center k) (A.mem_chartDisk hp)).const_smul
        (A.radius (A.base k))⁻¹
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [(A.disk_open k).mem_nhds hp] with y hy
    exact A.coe_point hy
  have h3 : ContDiffAt ℝ ∞ (fun p : Lift ↦ (A.point k p.1.2 : Space)) p :=
    h1.comp (f := fun p : Lift ↦ p.1.2) p contDiffAt_fst.snd
  have h4 : ContDiffAt ℝ ∞ (fun p : Lift ↦ p.2 - (A.shear / A.eps (A.base k)) • p.1.2) p :=
    contDiffAt_snd.sub (contDiffAt_fst.snd.const_smul (A.shear / A.eps (A.base k)))
  exact h4.prodMk (contDiffAt_fst.fst.prodMk h3)

/-- Along a direction which fixes the chart position the change of coordinates
is linear. -/
private theorem fderiv_back {k : K} {p : Lift} (hp : p.1.2 ∈ A.disk k) (r : ℝ) (w : Angles) :
    fderiv ℝ (coverBack A k) p ((r, 0), w) = (w, r, 0) := by
  have h1 : HasDerivAt (fun s : ℝ ↦ p + s • (((r, 0), w) : Lift)) ((r, 0), w) 0 := by
    have h2 := ((hasDerivAt_id' (0 : ℝ)).smul_const (((r, 0), w) : Lift)).const_add p
    rwa [one_smul] at h2
  have h3 : HasFDerivAt (coverBack A k) (fderiv ℝ (coverBack A k) p)
      (p + (0 : ℝ) • (((r, 0), w) : Lift)) := by
    rw [zero_smul, add_zero]
    exact ((contDiffAt_back hp).differentiableAt (by simp)).hasFDerivAt
  have h4 := h3.comp_hasDerivAt (0 : ℝ) h1
  have h5 : (coverBack A k ∘ fun s : ℝ ↦ p + s • (((r, 0), w) : Lift)) =
      fun s ↦ coverBack A k p + s • ((w, r, 0) : Cover) := by
    funext s
    have h6 : (p + s • (((r, 0), w) : Lift)).1.2 = p.1.2 := by
      change p.1.2 + s • (0 : ℝ × ℝ) = _
      rw [smul_zero, add_zero]
    simp only [Function.comp_apply, coverBack, h6]
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · exact add_sub_right_comm _ _ _
    · change _ = _ + s • (0 : Space)
      rw [smul_zero, add_zero]
  rw [h5] at h4
  have h7 := ((hasDerivAt_id' (0 : ℝ)).smul_const ((w, r, 0) : Cover)).const_add (coverBack A k p)
  rw [one_smul] at h7
  exact h4.unique h7

/-- The spherical Laplacian in a chart (Section 4.2). -/
theorem half_sum_rot_rot_coverPull {G : ι → Cover → ℝ} {k : K} {p : Lift} (hp : p.1.2 ∈ A.disk k)
    (hG : ∀ᶠ z in 𝓝 (coverBack A k p), ContDiffAt ℝ ∞ (G (A.base k)) z) :
    1 / 2 * ∑ a, A.rot a (A.rot a (A.coverPull G)) k p =
      (A.eps (A.base k) / A.radius (A.base k)) ^ 2 * sphericalLaplaceAt
        (fun x ↦ G (A.base k) (p.2 - (A.shear / A.eps (A.base k)) • p.1.2, p.1.1, x))
          (A.point k p.1.2 : Space) := by
  let g : ι → ℝ → Angles → UnitSphere → ℝ := fun i κ θ v ↦ G i (θ, κ, (v : Space))
  let θ := p.2 - (A.shear / A.eps (A.base k)) • p.1.2
  let c := A.eps (A.base k) / A.radius (A.base k)
  have hback := contDiffAt_back hp
  have hdisk : ∀ᶠ z : Lift in 𝓝 p, z.1.2 ∈ A.disk k :=
    (continuous_fst.snd).continuousAt.eventually ((A.disk_open k).mem_nhds hp)
  have hsm : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ∞ (A.coverPull G k) z := by
    filter_upwards [hdisk, hback.continuousAt.eventually hG] with z hz hz'
    exact hz'.comp z (contDiffAt_back hz)
  have h1 (a : Fin 3 × Fin 3) : A.rot a (A.rot a (A.coverPull G)) k p =
      c ^ 2 * sphereAngularDerivative a.1 a.2 (sphereAngularDerivative a.1 a.2
        (g (A.base k) p.1.1 θ)) (A.point k p.1.2) := by
    have h2 : A.rot a (A.coverPull G) k =ᶠ[𝓝 p] A.pull (fun i r θ v ↦ A.eps i / A.radius i *
        sphereAngularDerivative a.1 a.2 (g i r θ) v) k := by
      filter_upwards [hdisk, hsm] with z hz hz'
      exact rot_pull_at hz (hz'.differentiableAt (by simp)) (Filter.EventuallyEq.refl _ _) a
    rw [rot_pull_at hp ((contDiffAt_rot hsm.self_of_nhds hp a).differentiableAt (by simp)) h2 a]
    have h3 (u : UnitSphere → ℝ) (v : UnitSphere) : sphereAngularDerivative a.1 a.2
        (fun v ↦ c * u v) v = c * sphereAngularDerivative a.1 a.2 u v := by
      unfold sphereAngularDerivative
      split_ifs
      · exact deriv_const_mul_field c
      · rw [mul_zero]
    change c * sphereAngularDerivative a.1 a.2 (fun v ↦ c * sphereAngularDerivative a.1 a.2
      (g (A.base k) p.1.1 θ) v) (A.point k p.1.2) = _
    rw [h3]
    ring
  have h4 : ∀ᶠ x in 𝓝 (A.point k p.1.2 : Space),
      ContDiffAt ℝ ∞ (fun x ↦ G (A.base k) (θ, p.1.1, x)) x := by
    have hc : ContinuousAt (fun x : Space ↦ ((θ, p.1.1, x) : Cover)) (A.point k p.1.2 : Space) := by
      fun_prop
    filter_upwards [hc.eventually hG] with x hx
    exact hx.comp (f := fun x : Space ↦ ((θ, p.1.1, x) : Cover)) x (by fun_prop)
  rw [← seedTaper_sphereLaplacian_restrict h4, sphereLaplacian, Finset.sum_congr rfl
    fun a _ ↦ h1 a, ← Finset.mul_sum, Fintype.sum_prod_type]
  ring

/-- The residual of the model equation for a function on the cover, on the
orbit of the clock through `θ`, is the residual in a chart. -/
theorem acousticModelGraphRhs_eq_model {G : ι → Cover → ℝ} (L : ι → ℝ) {k : K} {p : Lift}
    (hp : p.1.2 ∈ A.disk k)
    (hG : ∀ᶠ z in 𝓝 ((p.2 - (A.shear / A.eps (A.base k)) • p.1.2, p.1.1,
      (A.point k p.1.2 : Space)) : Cover), ContDiffAt ℝ ∞ (G (A.base k)) z) :
    acousticModelGraphRhs (A.radius (A.base k)) (L (A.base k)) 0
      (fun q : Chart ↦ G (A.base k) (q.1 • ((A.eps (A.base k))⁻¹ •
        ((1 / (A.time : ℝ), Real.sqrt 2 / (A.time : ℝ)) : Angles)) +
          (p.2 - (A.shear / A.eps (A.base k)) • p.1.2), q.2)) 0 p.1.1 (A.point k p.1.2) =
      A.model L (A.coverPull G) k p := by
  let i := A.base k
  let θ := p.2 - (A.shear / A.eps i) • p.1.2
  let Ω : Angles := (1 / (A.time : ℝ), Real.sqrt 2 / (A.time : ℝ))
  let v := A.point k p.1.2
  let z₀ : Cover := (θ, p.1.1, (v : Space))
  let O : Chart → Cover := fun q ↦ (q.1 • ((A.eps i)⁻¹ • Ω) + θ, q.2)
  let R : Cover → ℝ := fun z ↦ 2 * fderiv ℝ (G i) z (0, 1, 0)
  have he := (A.eps_pos i).ne'
  have hz₀ : O (0, p.1.1, (v : Space)) = z₀ := by
    refine Prod.ext ?_ rfl
    change (0 : ℝ) • _ + θ = θ
    rw [zero_smul, zero_add]
  have hG0 : ContDiffAt ℝ ∞ (G i) z₀ := hG.self_of_nhds
  have hR : DifferentiableAt ℝ R z₀ :=
    (contDiffAt_const.mul ((hG0.fderiv_right (m := ∞) (by simp)).clm_apply
      contDiffAt_const)).differentiableAt (by simp)
  -- The orbit.
  let O' : Chart →L[ℝ] Cover := ((ContinuousLinearMap.fst ℝ ℝ (ℝ × Space)).smulRight
    ((A.eps i)⁻¹ • Ω)).prod (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))
  have hO (q : Chart) : HasFDerivAt O O' q :=
    (((ContinuousLinearMap.fst ℝ ℝ (ℝ × Space)).smulRight ((A.eps i)⁻¹ • Ω)).hasFDerivAt.add_const
      θ).prodMk (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space)).hasFDerivAt
  have hrad : phaseGraphRadial (G i ∘ O) =ᶠ[𝓝 (0, p.1.1, (v : Space))] R ∘ O := by
    have h1 : ∀ᶠ q in 𝓝 ((0, p.1.1, (v : Space)) : Chart), ContDiffAt ℝ ∞ (G i) (O q) := by
      refine (hO _).continuousAt.eventually ?_
      rw [hz₀]
      exact hG
    filter_upwards [h1] with q hq
    have h2 := ((hq.differentiableAt (by simp)).hasFDerivAt.comp q (hO q)).fderiv
    change 2 * fderiv ℝ (G i ∘ O) q (0, 1, 0) = 2 * fderiv ℝ (G i) (O q) (0, 1, 0)
    rw [h2]
    refine congrArg (2 * fderiv ℝ (G i) (O q) ·) ?_
    refine Prod.ext ?_ rfl
    exact zero_smul ℝ _
  have hRO (d : Chart) : fderiv ℝ (phaseGraphRadial (G i ∘ O)) (0, p.1.1, (v : Space)) d =
      fderiv ℝ R z₀ (O' d) := by
    have h1 : HasFDerivAt R (fderiv ℝ R z₀) (O (0, p.1.1, (v : Space))) := by
      rw [hz₀]
      exact hR.hasFDerivAt
    rw [hrad.fderiv_eq, (h1.comp _ (hO _)).fderiv]
    rfl
  -- The chart.
  have hdisk : ∀ᶠ z : Lift in 𝓝 p, z.1.2 ∈ A.disk k :=
    (continuous_fst.snd).continuousAt.eventually ((A.disk_open k).mem_nhds hp)
  have hback := contDiffAt_back hp
  have hRc : (fun z ↦ 2 * fderiv ℝ (A.coverPull G k) z seedTaperNull) =ᶠ[𝓝 p]
      R ∘ coverBack A k := by
    filter_upwards [hdisk, hback.continuousAt.eventually hG] with z hz hz'
    have h2 : fderiv ℝ (A.coverPull G k) z = _ :=
      ((hz'.differentiableAt (by simp)).hasFDerivAt.comp z
        ((contDiffAt_back hz).differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [h2]
    exact congrArg (2 * fderiv ℝ (G i) (coverBack A k z) ·) (fderiv_back hz 1 0)
  have hRd (r : ℝ) (w : Angles) : fderiv ℝ
      (fun z ↦ 2 * fderiv ℝ (A.coverPull G k) z seedTaperNull) p ((r, 0), w) =
        fderiv ℝ R z₀ (w, r, 0) := by
    have h1 : HasFDerivAt R (fderiv ℝ R z₀) (coverBack A k p) := hR.hasFDerivAt
    rw [hRc.fderiv_eq, (h1.comp p (hback.differentiableAt (by simp)).hasFDerivAt).fderiv]
    exact congrArg (fderiv ℝ R z₀) (fderiv_back hp r w)
  have hlap := half_sum_rot_rot_coverPull hp hG
  have hO1 : O' (1, 0, 0) = (A.eps i)⁻¹ • ((Ω, 0, 0) : Cover) := by
    refine Prod.ext ?_ ?_
    · exact one_smul ℝ _
    · exact (smul_zero _).symm
  have hO2 : O' (0, 1, 0) = ((0, 1, 0) : Cover) := Prod.ext (zero_smul ℝ _) rfl
  have hrv : phaseGraphRadial (G i ∘ O) (0, p.1.1, (v : Space)) = R z₀ := by
    rw [hrad.self_of_nhds, Function.comp_apply, hz₀]
  have hrc : 2 * fderiv ℝ (A.coverPull G k) p seedTaperNull = R z₀ := hRc.self_of_nhds
  have hslice : (fun y ↦ (G i ∘ O) (0, p.1.1, y)) = fun x ↦ G i (θ, p.1.1, x) := by
    funext y
    refine congrArg (G i) (Prod.ext ?_ rfl)
    change (0 : ℝ) • _ + θ = θ
    rw [zero_smul, zero_add]
  change acousticModelGraphRhs (A.radius i) (L i) 0 (G i ∘ O) 0 p.1.1 v = _
  simp only [acousticModelGraphRhs, model]
  rw [hslice, hRO, hRO, hO1, hO2, hrv, map_smul, smul_eq_mul, hlap, hrc]
  have ht : fderiv ℝ (fun z ↦ 2 * fderiv ℝ (A.coverPull G k) z seedTaperNull) p
      (seedTaperTimeDir A.time) = fderiv ℝ R z₀ (Ω, 0, 0) := hRd 0 Ω
  have hn : fderiv ℝ (fun z ↦ 2 * fderiv ℝ (A.coverPull G k) z seedTaperNull) p
      seedTaperNull = fderiv ℝ R z₀ (0, 1, 0) := hRd 1 0
  rw [ht, hn, sphericalLaplaceAtRadius]
  have hJ := (A.radius_pos i).ne'
  change _ + (p.1.1 - 1 / R z₀) * _ + _ * sphericalLaplaceAt
    (fun x ↦ G i (θ, p.1.1, x)) (v : Space) / 2 + 0 * R z₀ + 2 * L i =
      fderiv ℝ R z₀ (Ω, 0, 0) / A.eps i + (p.1.1 - 1 / R z₀) * fderiv ℝ R z₀ (0, 1, 0) +
        1 / (2 * A.eps i ^ 2) * ((A.eps i / A.radius i) ^ 2 * sphericalLaplaceAt
          (fun x ↦ G i (θ, p.1.1, x)) (v : Space)) + 2 * L i
  field_simp
  ring

end SeedTaperAtlas

end NLW
