module

public import NLW.Acoustic.SeedTaperPhysical
public import NLW.Acoustic.SeedTaperSource
import NLW.Angular.FrameSupport
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! # The cut source of the layer in the physical coordinates

Section 4.2. On the graphs the source cutoff times the model residual of the approximation, taken on
the orbits of the clock over the sphere, is the same expression for the inward potential minus the
cut source of the layer, under the hypotheses of `SeedTaperGraph.cut_acousticModelGraphRhs_eq`.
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

variable {ι K : Type*} {A : SeedTaperAtlas ι K}

namespace SeedTaperAtlas

/-- The model residual depends on germs. -/
theorem model_congr (L : ι → ℝ) {F G : K → Lift → ℝ} {k : K} {p : Lift} (h : F k =ᶠ[𝓝 p] G k) :
    A.model L F k p = A.model L G k p := by
  have h1 : (fun p ↦ 2 * fderiv ℝ (F k) p seedTaperNull) =ᶠ[𝓝 p]
      fun p ↦ 2 * fderiv ℝ (G k) p seedTaperNull := by
    filter_upwards [h.eventuallyEq_nhds] with z hz
    rw [hz.fderiv_eq]
  have h2 (a : Fin 3 × Fin 3) : A.rot a (A.rot a F) k p = A.rot a (A.rot a G) k p :=
    (rot_eventuallyEq A (rot_eventuallyEq A h a) a).self_of_nhds
  have h3 := h1.self_of_nhds
  beta_reduce at h3
  simp only [model, h1.fderiv_eq, h2, h3]

private theorem coverPosition_point {k : K} {y : ℝ × ℝ} (hy : y ∈ A.disk k) :
    A.coverPosition k (A.point k y : Space) = y := by
  have hJ := (A.radius_pos (A.base k)).ne'
  rw [coverPosition, sphereNormalize_coe, A.coe_point hy, smul_smul, mul_inv_cancel₀ hJ, one_smul,
    frameProjection_frameChart]

private theorem point_mem {k : K} {y : ℝ × ℝ} (hy : y ∈ A.disk k) :
    A.radius (A.base k) • (A.point k y : Space) ∈
      frameChartHemisphere (A.center k) (A.radius (A.base k)) ∧
        frameProjection (A.center k) (A.radius (A.base k) • (A.point k y : Space)) ∈ A.disk k := by
  have hJ := (A.radius_pos (A.base k)).ne'
  rw [A.coe_point hy, smul_smul, mul_inv_cancel₀ hJ, one_smul, frameProjection_frameChart]
  exact ⟨frameChart_mem_hemisphere _ (A.mem_chartDisk hy), hy⟩

variable {B S : K → Lift → ℝ} {b s : ι → ℝ → Angles → UnitSphere → ℝ}

/-- In every chart the function on the cover is the lift from the graphs. -/
theorem coverPull_coverLift (hB : ∀ k, EqOn (B k) (A.pull b k) (A.dom k))
    (hS : ∀ k, EqOn (S k) (A.pull s k) (A.dom k)) (hBr : SeedTaperReg A.toSeedTaperWindow B)
    (hneg : ∀ k, ∀ q ∈ A.dom k, seedTaperDir seedTaperNull B k q < 0) {k : K} {p : Lift}
    (hp : p.1.2 ∈ A.disk k) : A.coverPull (A.coverLift b s) k p = A.chartLift B S k p := by
  have he := (A.eps_pos (A.base k)).ne'
  obtain ⟨h1, h2⟩ := point_mem hp
  have h3 := (coverLift_eventuallyEq hB hS hBr hneg (p.2 - (A.shear / A.eps (A.base k)) • p.1.2)
    p.1.1 h1 h2).self_of_nhds
  refine h3.trans ?_
  change A.chartLift B S k _ = _
  refine congrArg (A.chartLift B S k) (Prod.ext (Prod.ext ?_ ?_) ?_)
  · change 1 + A.eps (A.base k) * ((p.1.1 - 1) / A.eps (A.base k)) = p.1.1
    field_simp
    ring
  · exact coverPosition_point hp
  · change p.2 - _ + (A.shear / A.eps (A.base k)) • A.coverPosition k _ = p.2
    rw [coverPosition_point hp, sub_add_cancel]

end SeedTaperAtlas

variable {C : SeedTaperCoeff A} {g : SeedTaperGraph C}

/-- Section 4.2: on the graphs `κ = B` the source cutoff times the model residual of the
approximation equals the source cutoff times the model residual of the inward potential `G`, minus
the cut source of the layer. The residuals are those of the physical model equation on the orbit of
the clock. The hypotheses are that `1 + ε speed` is at least `1/2`, that `w` is in the algebra, `r₁
+ 3 < hi`, that `b` and `s` describe the height and the tapered potential on the sphere, that `G` is
smooth near the point and is the inward potential of the graph in the chart, and that the two
velocities are not zero. -/
theorem SeedTaperGraph.cut_acousticModelGraphRhs_eq
    (hd : ∀ k, ∀ q ∈ A.dom k, 1 / 2 ≤ 1 + A.eps (A.base k) * C.speed k q) {w : K → Lift → ℝ}
    (hw : A.Good w) {r₁ : ι → ℝ} (hhi : ∀ i, r₁ i + 3 < A.hi) (L : ι → ℝ)
    {b s : ι → ℝ → Angles → UnitSphere → ℝ}
    (hb : ∀ k, EqOn (g.height k) (A.pull b k) (A.dom k))
    (hs : ∀ k, EqOn (trace (C := C) 4 (C.seedPot w r₁) k) (A.pull s k) (A.dom k))
    {G : ι → Cover → ℝ} {k : K} {q : Lift} (hq : q ∈ A.dom k)
    (hG : ∀ᶠ z in 𝓝 (A.coverBack k (g.map k q)), ContDiffAt ℝ ∞ (G (A.base k)) z)
    (hin : g.inward k =ᶠ[𝓝 (g.map k q)] A.coverPull G k)
    (hV : 1 + A.eps (A.base k) * C.velocity k q ≠ 0)
    (hu : 1 + A.eps (A.base k) * C.velocity k q -
      A.eps (A.base k) ^ 2 * (C.root k q * C.vel (C.leftPot w) k q) ≠ 0) :
    let i := A.base k
    let z := A.coverBack k (g.map k q)
    let v := A.point k q.1.2
    let Ω : Angles := (1 / (A.time : ℝ), Real.sqrt 2 / (A.time : ℝ))
    let orbit := fun (F : Cover → ℝ) (x : Chart) ↦ F (x.1 • ((A.eps i)⁻¹ • Ω) + z.1, x.2)
    seedSourceCutoff (r₁ i) q.1.1 * acousticModelGraphRhs (A.radius i) (L i) 0
        (orbit fun x ↦ G i x + A.coverLift b s i x) 0 z.2.1 v =
      seedSourceCutoff (r₁ i) q.1.1 * acousticModelGraphRhs (A.radius i) (L i) 0
        (orbit (G i)) 0 z.2.1 v - C.cutErr w r₁ k q := by
  intro i z v Ω orbit
  have hH := SeedTaperCoeff.seedPot_good (C := C) hw r₁
  have hp : (g.map k q).1.2 ∈ A.disk k := hq.1.2
  have hreg := g.height_good.reg
  have hneg := height_neg (g := g) hd
  -- The layer potential is smooth on the cover near the point.
  have hQ : ∀ᶠ z in 𝓝 (A.coverBack k (g.map k q)),
      ContDiffAt ℝ ∞ (A.coverLift b s (A.base k)) z := by
    obtain ⟨h1, h2⟩ := SeedTaperAtlas.point_mem hp
    have h3 := SeedTaperAtlas.coverLift_eventuallyEq hb hs hreg hneg
      ((g.map k q).2 - (A.shear / A.eps (A.base k)) • (g.map k q).1.2) (g.map k q).1.1 h1 h2
    have hx : (A.point k (g.map k q).1.2 : Space) ≠ 0 :=
      norm_ne_zero_iff.mp ((mem_sphere_zero_iff_norm.mp (A.point k _).property).trans_ne
        one_ne_zero)
    have hc : ContinuousAt (fun z : Cover ↦ z.2.2) (A.coverBack k (g.map k q)) :=
      continuous_snd.snd.continuousAt
    have h4 : ∀ᶠ z in 𝓝 (A.coverBack k (g.map k q)), z.2.2 ≠ 0 :=
      hc.eventually (isOpen_ne.mem_nhds hx)
    have h5 : ∀ᶠ z in 𝓝 (A.coverBack k (g.map k q)), A.coverPosition k z.2.2 ∈ A.disk k := by
      have h6 : ContinuousAt (fun z : Cover ↦ A.coverPosition k z.2.2)
          (A.coverBack k (g.map k q)) :=
        (SeedTaperAtlas.contDiffAt_coverChart (A := A) k
          (q := A.coverBack k (g.map k q)) hx).continuousAt.fst.snd
      refine h6.eventually ((A.disk_open k).mem_nhds ?_)
      change A.coverPosition k (A.point k (g.map k q).1.2 : Space) ∈ A.disk k
      rwa [SeedTaperAtlas.coverPosition_point hp]
    filter_upwards [h3.eventuallyEq_nhds, h4, h5] with z hz hz' hz''
    have h6 := (scaledLift_dichotomy (g := g) hd hH (r₂ := fun i ↦ r₁ i + 3) hhi
      (fun k q _ hq' ↦ SeedTaperCoeff.seedPot_eq_zero hq') 4 (p := A.coverChart k z) hz'').1
    exact (h6.comp z (SeedTaperAtlas.contDiffAt_coverChart k hz')).congr_of_eventuallyEq hz
  have hsum := SeedTaperAtlas.acousticModelGraphRhs_eq_model
    (G := fun i x ↦ G i x + A.coverLift b s i x) L hp (hG.and hQ |>.mono fun z hz ↦ hz.1.add hz.2)
  have hG' := SeedTaperAtlas.acousticModelGraphRhs_eq_model (G := G) L hp hG
  have hpull : A.coverPull (fun i x ↦ G i x + A.coverLift b s i x) k =ᶠ[𝓝 (g.map k q)]
      (fun k p ↦ g.inward k p +
        A.chartLift g.height (trace (C := C) 4 (C.seedPot w r₁)) k p) k := by
    have h1 : ∀ᶠ p : Lift in 𝓝 (g.map k q), p.1.2 ∈ A.disk k :=
      (continuous_fst.snd).continuousAt.eventually ((A.disk_open k).mem_nhds hp)
    filter_upwards [hin, h1] with p hp1 hp2
    change A.coverPull G k p + A.coverPull (A.coverLift b s) k p = _
    rw [← hp1, SeedTaperAtlas.coverPull_coverLift hb hs hreg hneg hp2]
  have hcut := SeedTaperGraph.cut_model_eq (g := g) hd hw hhi L hq hV hu
  rw [← SeedTaperAtlas.model_congr L hpull, SeedTaperAtlas.model_congr L hin, ← hsum, ← hG'] at hcut
  exact hcut

end NLW
