module

public import NLW.Acoustic.SeedTaperMean
public import NLW.Acoustic.SeedTaperPotential
public import NLW.Acoustic.SeedTaperTorus
public import NLW.Angular.FrameChart
public import NLW.Angular.SphereExtension
import NLW.Angular.InwardSelectedCoreMean
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Charts of the sphere with translated angles

Section 4.2: the layer is constructed on the whole sphere of radius `J`. In a projection chart
around a center the two angles are translated by a multiple of the chart position, so that the waves
of the chart become slow functions of the position. A family on the charts is global if it comes
from functions of the radius, the two original angles and the point of the sphere. The operations of
the layer recursion which act at a fixed point of the sphere preserve global families.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

/-- A family of projection charts, for each value of the small parameter and
of the exponent (the index `ι`). The charts of one index cover the sphere, and
each chart disk lies in the disk of radius `J/2`. -/
structure SeedTaperAtlas (ι K : Type*) extends SeedTaperWindow K where
  /-- The parameters of a chart. -/
  base : K → ι
  /-- The center of a chart. -/
  center : K → UnitSphere
  /-- The small parameter. -/
  eps : ι → ℝ
  /-- The radius of the sphere. -/
  radius : ι → ℝ
  /-- The coefficient of the translation of the angles. -/
  shear : ℝ
  /-- The denominator of the time frequencies. -/
  time : ℕ
  /-- The left end depends on the parameters only. -/
  left : ι → ℝ
  time_pos : 0 < time
  eps_pos : ∀ i, 0 < eps i
  eps_le_one : ∀ i, eps i ≤ 1
  one_le_radius : ∀ i, 1 ≤ radius i
  lo_eq : ∀ k, lo k = left (base k)
  disk_small : ∀ k, ∀ y ∈ disk k, y.1 ^ 2 + y.2 ^ 2 ≤ radius (base k) ^ 2 / 4
  cover : ∀ i (v : UnitSphere), ∃ k, base k = i ∧
    radius i • (v : Space) ∈ frameChartHemisphere (center k) (radius i) ∧
      frameProjection (center k) (radius i • (v : Space)) ∈ disk k

namespace SeedTaperAtlas

variable {ι K : Type*} (A : SeedTaperAtlas ι K)

/-- The point of the unit sphere with a given chart position. -/
@[expose] def point (k : K) (y : ℝ × ℝ) : UnitSphere :=
  sphereNormalize (frameChart (A.center k) (A.radius (A.base k)) y)

theorem radius_pos (i : ι) : 0 < A.radius i := zero_lt_one.trans_le (A.one_le_radius i)

theorem mem_chartDisk {k : K} {y : ℝ × ℝ} (hy : y ∈ A.disk k) :
    y ∈ frameChartDisk (A.radius (A.base k)) := by
  have hJ := A.radius_pos (A.base k)
  refine (sq_lt_sq₀ (norm_nonneg _) hJ.le).mp ?_
  rw [frameChart_pair_norm_sq]
  have h1 := A.disk_small k y hy
  have h2 := pow_pos hJ 2
  linarith only [h1, h2]

theorem coe_point {k : K} {y : ℝ × ℝ} (hy : y ∈ A.disk k) :
    (A.point k y : Space) =
      (A.radius (A.base k))⁻¹ • frameChart (A.center k) (A.radius (A.base k)) y := by
  have hJ := A.radius_pos (A.base k)
  have h1 := norm_frameChart (A.center k) (y := y) (le_of_lt (A.mem_chartDisk hy))
  have h2 : frameChart (A.center k) (A.radius (A.base k)) y ≠ 0 :=
    norm_ne_zero_iff.mp (h1.trans_ne hJ.ne')
  rw [point, coe_sphereNormalize_of_ne_zero h2, h1]

theorem point_projection {k : K} {v : UnitSphere}
    (hv : A.radius (A.base k) • (v : Space) ∈
      frameChartHemisphere (A.center k) (A.radius (A.base k))) :
    A.point k (frameProjection (A.center k) (A.radius (A.base k) • (v : Space))) = v := by
  have hJ := A.radius_pos (A.base k)
  apply Subtype.ext
  rw [point, frameChart_frameProjection hv, coe_sphereNormalize_of_ne_zero
    (norm_ne_zero_iff.mp (hv.1.trans_ne hJ.ne')), hv.1, smul_smul, inv_mul_cancel₀ hJ.ne', one_smul]

/-- The family on the charts of functions of the radius, the angles and the
point of the sphere. -/
@[expose] def pull (g : ι → ℝ → Angles → UnitSphere → ℝ) (k : K) (q : Lift) : ℝ :=
  g (A.base k) q.1.1 (q.2 - (A.shear / A.eps (A.base k)) • q.1.2) (A.point k q.1.2)

/-- A family on the charts which comes from functions on the sphere. -/
@[expose] def Global (F : K → Lift → ℝ) : Prop :=
  ∃ g : ι → ℝ → Angles → UnitSphere → ℝ, ∀ k, EqOn (F k) (A.pull g k) (A.dom k)

variable {A} {F G : K → Lift → ℝ}

theorem Global.congr (h : A.Global F) (he : ∀ k, EqOn (G k) (F k) (A.dom k)) : A.Global G := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g, fun k ↦ (he k).trans (hg k)⟩

theorem Global.comp₂ (hF : A.Global F) (hG : A.Global G) (φ : ℝ → ℝ → ℝ) :
    A.Global (fun k q ↦ φ (F k q) (G k q)) := by
  obtain ⟨f, hf⟩ := hF
  obtain ⟨g, hg⟩ := hG
  exact ⟨fun i r θ v ↦ φ (f i r θ v) (g i r θ v), fun k q hq ↦
    congrArg₂ φ (hf k hq) (hg k hq)⟩

theorem Global.comp (hF : A.Global F) (φ : ℝ → ℝ) : A.Global (fun k q ↦ φ (F k q)) :=
  (hF.comp₂ hF fun a _ ↦ φ a)

theorem Global.add (hF : A.Global F) (hG : A.Global G) : A.Global (fun k q ↦ F k q + G k q) :=
  hF.comp₂ hG (· + ·)

theorem Global.sub (hF : A.Global F) (hG : A.Global G) : A.Global (fun k q ↦ F k q - G k q) :=
  hF.comp₂ hG (· - ·)

theorem Global.mul (hF : A.Global F) (hG : A.Global G) : A.Global (fun k q ↦ F k q * G k q) :=
  hF.comp₂ hG (· * ·)

variable (A) in
/-- A constant depending on the parameters. -/
theorem global_const (c : ι → ℝ) : A.Global (fun k _ ↦ c (A.base k)) :=
  ⟨fun i _ _ _ ↦ c i, fun _ _ _ ↦ rfl⟩

variable (A) in
/-- A function of the radius and the parameters. -/
theorem global_radial (c : ι → ℝ → ℝ) : A.Global (fun k q ↦ c (A.base k) q.1.1) :=
  ⟨fun i r _ _ ↦ c i r, fun _ _ _ ↦ rfl⟩

theorem Global.neg (hF : A.Global F) : A.Global (fun k q ↦ -F k q) := hF.comp (- ·)

theorem Global.sum {B : Type*} (s : Finset B) {F : B → K → Lift → ℝ}
    (hF : ∀ b ∈ s, A.Global (F b)) : A.Global (fun k q ↦ ∑ b ∈ s, F b k q) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (A.global_const fun _ ↦ 0).congr fun _ _ _ ↦ Finset.sum_empty
  | insert b s hb ih =>
    exact ((hF b (Finset.mem_insert_self _ _)).add
      (ih fun c hc ↦ hF c (Finset.mem_insert_of_mem hc))).congr
        fun _ _ _ ↦ Finset.sum_insert hb

private theorem line_mem {k : K} {q : Lift} (hq : q ∈ A.dom k) {s : ℝ}
    (hs : s ∈ Ioo (A.lo k) A.hi) : ((s, q.1.2), q.2) ∈ A.dom k := ⟨⟨hs, hq.1.2⟩, mem_univ _⟩

theorem Global.dir_radial (hF : A.Global F) (hr : SeedTaperReg A.toSeedTaperWindow F) :
    A.Global (seedTaperDir ((1, 0), 0) F) := by
  obtain ⟨f, hf⟩ := hF
  refine ⟨fun i r θ v ↦ deriv (fun s ↦ f i s θ v) r, fun k q hq ↦ ?_⟩
  have h1 : HasDerivAt (fun s : ℝ ↦ (((s, q.1.2), q.2) : Lift)) ((1, 0), 0) q.1.1 :=
    ((hasDerivAt_id' q.1.1).prodMk (hasDerivAt_const _ _)).prodMk (hasDerivAt_const _ _)
  have h2 := (hr.differentiableAt hq).hasFDerivAt.comp_hasDerivAt q.1.1 h1
  refine (h2.congr_of_eventuallyEq ?_).deriv.symm
  filter_upwards [isOpen_Ioo.mem_nhds hq.1.1] with s hs
  exact (hf k (line_mem hq hs)).symm

theorem Global.dir_fast (hF : A.Global F) (hr : SeedTaperReg A.toSeedTaperWindow F) (w : Angles) :
    A.Global (seedTaperDir (0, w) F) := by
  obtain ⟨f, hf⟩ := hF
  refine ⟨fun i r θ v ↦ deriv (fun s : ℝ ↦ f i r (θ + s • w) v) 0, fun k q hq ↦ ?_⟩
  have h1 : HasDerivAt (fun s : ℝ ↦ ((q.1, q.2 + s • w) : Lift)) (0, w) 0 := by
    have h2 := ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add q.2
    rw [one_smul] at h2
    exact (hasDerivAt_const _ _).prodMk h2
  have h3 : HasFDerivAt (F k) (fderiv ℝ (F k) q) (q.1, q.2 + (0 : ℝ) • w) := by
    rw [zero_smul, add_zero]
    exact (hr.differentiableAt hq).hasFDerivAt
  have h2 := h3.comp_hasDerivAt (0 : ℝ) h1
  refine (h2.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).deriv.symm
  refine Eq.trans ?_ (hf k (x := (q.1, q.2 + s • w)) ⟨hq.1, mem_univ _⟩).symm
  exact congrArg (f (A.base k) q.1.1 · (A.point k q.1.2)) (sub_add_eq_add_sub _ _ _)

private theorem slice {f : ι → ℝ → Angles → UnitSphere → ℝ}
    (hf : ∀ k, EqOn (F k) (A.pull f k) (A.dom k)) {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    (fun α ↦ f (A.base k) q.1.1 α (A.point k q.1.2)) =
      fun α ↦ F k (q.1, α + (A.shear / A.eps (A.base k)) • q.1.2) := by
  funext α
  refine Eq.trans ?_ (hf k (x := (q.1, α + (A.shear / A.eps (A.base k)) • q.1.2))
    ⟨hq.1, mem_univ _⟩).symm
  exact congrArg (f (A.base k) q.1.1 · (A.point k q.1.2)) (add_sub_cancel_right _ _).symm

theorem Global.mean (hF : A.Global F) (hr : SeedTaperReg A.toSeedTaperWindow F) :
    A.Global (seedTaperMean F) := by
  obtain ⟨f, hf⟩ := hF
  refine ⟨fun i r _ v ↦ angularMean fun α ↦ f i r α v, fun k q hq ↦ ?_⟩
  change _ = angularMean fun α ↦ f (A.base k) q.1.1 α (A.point k q.1.2)
  rw [slice hf hq]
  exact (angularMean_phase_translate (f := fun α ↦ F k (q.1, α)) (hr.per₁ k q.1 hq.1)
    (hr.per₂ k q.1 hq.1) _).symm

theorem Global.timeInv (hF : A.Global F) (hr : SeedTaperReg A.toSeedTaperWindow F) :
    A.Global (seedTaperTimeInv A.time F) := by
  obtain ⟨f, hf⟩ := hF
  refine ⟨fun i r θ v ↦ seedTaperTorusInv A.time (fun α ↦ f i r α v) θ, fun k q hq ↦ ?_⟩
  change _ = seedTaperTorusInv A.time (fun α ↦ f (A.base k) q.1.1 α (A.point k q.1.2))
    (q.2 - (A.shear / A.eps (A.base k)) • q.1.2)
  have hs : ContDiff ℝ ∞ fun α ↦ F k (q.1, α) := by
    rw [contDiff_iff_contDiffAt]
    intro α
    exact (hr.contDiffAt (q := (q.1, α)) ⟨hq.1, mem_univ _⟩).comp α
      (contDiffAt_const.prodMk contDiffAt_id)
  rw [slice hf hq, seedTaperTorusInv_translate A.time_pos (h := fun α ↦ F k (q.1, α)) hs
    (hr.per₁ k q.1 hq.1) (hr.per₂ k q.1 hq.1), sub_add_cancel]
  rfl

theorem Global.prim (hF : A.Global F) : A.Global (seedTaperPrim F) := by
  obtain ⟨f, hf⟩ := hF
  refine ⟨fun i r θ v ↦ ∫ s in (0 : ℝ)..r, f i s θ v, fun k q hq ↦ ?_⟩
  have h0 : (0 : ℝ) ∈ Ioo (A.lo k) A.hi := ⟨by linarith only [A.lo_lt k], A.hi_pos⟩
  exact intervalIntegral.integral_congr fun s hs ↦
    hf k (line_mem hq (ordConnected_Ioo.uIcc_subset h0 hq.1.1 hs))

theorem Global.root (hG : A.Global G) : A.Global (seedTaperRoot G) := by
  obtain ⟨g, hg⟩ := hG
  exact ⟨fun i r θ v ↦ layerRoot (g i r θ v) r, fun k q hq ↦ congrArg (layerRoot · q.1.1) (hg k hq)⟩

theorem Global.log (hG : A.Global G) : A.Global (seedTaperLog G) := hG.root.comp Real.log

theorem Global.rate (hG : A.Global G) : A.Global (seedTaperRate G) :=
  hG.comp₂ hG.root fun a b ↦ (a + b)⁻¹

theorem Global.tail (hF : A.Global F) (hG : A.Global G) :
    A.Global (seedTaperTail A.toSeedTaperWindow G F) := by
  obtain ⟨f, hf⟩ := hG.root.mul hF
  obtain ⟨u, hu⟩ := hG.root
  refine ⟨fun i r θ v ↦ (u i r θ v)⁻¹ * ∫ s in (A.left i + 1)..r, f i s θ v, fun k q hq ↦ ?_⟩
  refine congrArg₂ (fun a b : ℝ ↦ a⁻¹ * b) (hu k hq) ?_
  have h0 := A.start_mem k
  have h1 : A.start k = A.left (A.base k) + 1 := by rw [SeedTaperWindow.start, A.lo_eq]
  change _ = ∫ s in (A.left (A.base k) + 1)..q.1.1, _
  rw [← h1]
  exact intervalIntegral.integral_congr fun s hs ↦
    hf k (line_mem hq (ordConnected_Ioo.uIcc_subset h0 hq.1.1 hs))

end SeedTaperAtlas

end NLW
