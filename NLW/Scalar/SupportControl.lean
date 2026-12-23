module

public import NLW.Scalar.PathInclusion
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Tactic.Linarith

/-! # Support bounds and limits of mollified velocities

Compactness controls each scalar projection of the velocity graph near a fixed state.
Shrinking mollifier radii and vanishing integrated dilution pass these bounds to
the limiting derivative.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace NLW

variable {X V : Type*} [MetricSpace X] [NormedAddCommGroup V]
variable {S : Set X} {F : X → Set V}

/-- A fiber over a point of the state set is compact whenever the graph over that set is
compact. -/
theorem isCompact_velocity_fiber
    (hgraph : IsCompact {p : X × V | p.1 ∈ S ∧ p.2 ∈ F p.1})
    {x : X} (hx : x ∈ S) : IsCompact (F x) := by
  have hc := hgraph.inter_right
    (isClosed_eq (f := fun p : X × V ↦ p.1) continuous_fst (g := fun _ ↦ x) continuous_const)
  convert hc.image continuous_snd using 1
  ext v
  constructor
  · intro hv
    exact ⟨(x, v), ⟨⟨hx, hv⟩, rfl⟩, rfl⟩
  · rintro ⟨⟨y, w⟩, ⟨⟨_, hw⟩, hxy⟩, rfl⟩
    change y = x at hxy
    exact hxy ▸ hw

variable [NormedSpace ℝ V]


private theorem exists_velocity_bound_near
    (hgraph : IsCompact {p : X × V | p.1 ∈ S ∧ p.2 ∈ F p.1})
    (L : V →L[ℝ] ℝ) {x : X} {b : ℝ} (hb : ∀ w ∈ F x, L w < b) :
    ∃ δ > 0, ∀ y ∈ S, dist y x < δ → ∀ v ∈ F y, L v ≤ b := by
  let bad := {p : X × V | p.1 ∈ S ∧ p.2 ∈ F p.1} ∩
    {p : X × V | b ≤ L p.2}
  have hbad : IsCompact bad :=
    hgraph.inter_right (isClosed_le continuous_const (L.continuous.comp continuous_snd))
  have hx : x ∉ Prod.fst '' bad := by
    rintro ⟨⟨y, v⟩, ⟨⟨_, hv⟩, hge⟩, rfl⟩
    exact (hb v hv).not_ge hge
  have hnhds := (hbad.image continuous_fst).isClosed.isOpen_compl.mem_nhds hx
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨δ, hδ, fun y hy hdist v hv ↦ ?_⟩
  by_contra! hlt
  exact hball hdist ⟨(y, v), ⟨⟨hy, hv⟩, hlt.le⟩, rfl⟩

/-- A continuous linear functional has a maximizer in each nonempty compact velocity fiber.
For every positive tolerance, its maximum plus that tolerance bounds the functional on all
fibers over sufficiently close states in the state set. -/
theorem exists_velocity_max_and_local_support_bound
    (hgraph : IsCompact {p : X × V | p.1 ∈ S ∧ p.2 ∈ F p.1})
    {x : X} (hx : x ∈ S) (hne : (F x).Nonempty) (L : V →L[ℝ] ℝ) :
    ∃ w ∈ F x, (∀ v ∈ F x, L v ≤ L w) ∧
      ∀ ε > 0, ∃ δ > 0, ∀ y ∈ S, dist y x < δ → ∀ v ∈ F y, L v ≤ L w + ε := by
  obtain ⟨w, hw, hmax⟩ :=
    (isCompact_velocity_fiber hgraph hx).exists_isMaxOn hne L.continuous.continuousOn
  have hle : ∀ v ∈ F x, L v ≤ L w := fun v hv ↦ hmax hv
  exact ⟨w, hw, hle, fun ε hε ↦ exists_velocity_bound_near hgraph L
    (fun v hv ↦ (hle v hv).trans_lt (lt_add_of_pos_right _ hε))⟩

variable [FiniteDimensional ℝ V]
variable {xj : ℕ → ℝ → X} {x : ℝ → X} {uj : ℕ → ℝ → V} {u : ℝ → V}
variable {radius : ℕ → ℝ} {defect : ℕ → ℝ → ℝ}

/-- At a differentiability time, the limit velocity belongs to the convex fiber over the
limit state. The pointwise mollifier inequality uses any scalar upper bound on the
fibers sampled within the mollifier radius, with a dilution error controlled by the
absolute value of that bound. -/
theorem deriv_mem_velocity_fiber_of_mollifier_bounds
    (hgraph : IsCompact {p : X × V | p.1 ∈ S ∧ p.2 ∈ F p.1})
    (huj : ∀ j a b, AbsolutelyContinuousOnInterval (uj j) a b)
    (huconv : TendstoLocallyUniformly uj u atTop)
    (hxconv : TendstoLocallyUniformly xj x atTop)
    (hradius : Tendsto radius atTop (𝓝 0))
    (hdefect : ∀ j s, 0 ≤ defect j s)
    (hint : ∀ j a b, IntervalIntegrable (defect j) volume a b)
    (hvanish : ∀ a b : ℝ, a < b →
      Tendsto (fun j ↦ ∫ s in a..b, defect j s) atTop (𝓝 0))
    (hmoll : ∀ j s (L : V →L[ℝ] ℝ) (b : ℝ),
      (∀ y ∈ S, dist y (xj j s) ≤ radius j → ∀ w ∈ F y, L w ≤ b) →
      L (deriv (uj j) s) ≤ b + |b| * defect j s)
    {t : ℝ} {v : V} (hxt : ContinuousAt x t) (ht : x t ∈ S)
    (hconvex : Convex ℝ (F (x t))) (hderiv : HasDerivAt u v t) :
    v ∈ F (x t) := by
  by_contra hv
  obtain ⟨L, c, hsep, hvc⟩ :=
    geometric_hahn_banach_closed_point hconvex (isCompact_velocity_fiber hgraph ht).isClosed hv
  apply hvc.not_ge
  let e := fun j s ↦ (|c| + 1) * defect j s
  have he : ∀ j a b, IntervalIntegrable (e j) volume a b :=
    fun j a b ↦ (hint j a b).const_mul _
  have he0 (a b : ℝ) (hab : a < b) :
      Tendsto (fun j ↦ ∫ s in a..b, e j s) atTop (𝓝 0) := by
    simpa only [e, intervalIntegral.integral_const_mul, mul_zero] using
      (hvanish a b hab).const_mul (|c| + 1)
  apply apply_le_of_tendstoLocallyUniformly_deriv_le L huj huconv he he0 hderiv
  intro ε hε
  let γ := min ε 1
  have hγ : 0 < γ := lt_min hε zero_lt_one
  obtain ⟨δ, hδ, hnear⟩ := exists_velocity_bound_near hgraph L
    (fun w hw ↦ (hsep w hw).trans (lt_add_of_pos_right c hγ))
  have hthird : 0 < δ / 3 := by linarith only [hδ]
  obtain ⟨r₁, hr₁, hcont⟩ := Metric.continuousAt_iff.mp hxt (δ / 3) hthird
  obtain ⟨U, hU, hUconv⟩ := Metric.tendstoLocallyUniformly_iff.mp hxconv (δ / 3) hthird t
  obtain ⟨r₂, hr₂, hball⟩ := Metric.mem_nhds_iff.mp hU
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, ?_⟩
  filter_upwards [hUconv, hradius.eventually (gt_mem_nhds hthird)] with j hj hrj
  refine ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ ?_
  have hst : dist s t < min r₁ r₂ := by
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
  have hxs := hcont (hst.trans_le (min_le_left _ _))
  have hxjs := hj s (hball (hst.trans_le (min_le_right _ _)))
  have hlocal : ∀ y ∈ S, dist y (xj j s) ≤ radius j → ∀ w ∈ F y, L w ≤ c + γ := by
    intro y hy hyj
    apply hnear y hy
    have htriangle := dist_triangle y (xj j s) (x s)
    have htriangle' := dist_triangle y (x s) (x t)
    rw [dist_comm (xj j s) (x s)] at htriangle
    linarith only [hyj, hrj, hxs, hxjs, htriangle, htriangle']
  have habs : |c + γ| ≤ |c| + 1 :=
    (abs_add_le _ _).trans (add_le_add le_rfl
      ((abs_of_pos hγ).trans_le (min_le_right ε 1)))
  exact (hmoll j s L (c + γ) hlocal).trans
    (add_le_add (add_le_add le_rfl (min_le_left ε 1))
      (mul_le_mul_of_nonneg_right habs (hdefect j s)))

/-- The pointwise mollifier bounds give velocity inclusion almost everywhere if the
limiting curve is absolutely continuous on every bounded interval. -/
theorem ae_deriv_mem_velocity_fiber_of_mollifier_bounds
    (hgraph : IsCompact {p : X × V | p.1 ∈ S ∧ p.2 ∈ F p.1})
    (huj : ∀ j a b, AbsolutelyContinuousOnInterval (uj j) a b)
    (hu : ∀ a b, AbsolutelyContinuousOnInterval u a b)
    (huconv : TendstoLocallyUniformly uj u atTop)
    (hxconv : TendstoLocallyUniformly xj x atTop)
    (hradius : Tendsto radius atTop (𝓝 0))
    (hdefect : ∀ j s, 0 ≤ defect j s)
    (hint : ∀ j a b, IntervalIntegrable (defect j) volume a b)
    (hvanish : ∀ a b : ℝ, a < b →
      Tendsto (fun j ↦ ∫ s in a..b, defect j s) atTop (𝓝 0))
    (hmoll : ∀ j s (L : V →L[ℝ] ℝ) (b : ℝ),
      (∀ y ∈ S, dist y (xj j s) ≤ radius j → ∀ w ∈ F y, L w ≤ b) →
      L (deriv (uj j) s) ≤ b + |b| * defect j s)
    (hx : Continuous x) (hmem : ∀ t, x t ∈ S) (hconvex : ∀ t, Convex ℝ (F (x t))) :
    ∀ᵐ t ∂volume, deriv u t ∈ F (x t) := by
  filter_upwards [ae_differentiableAt_of_absolutelyContinuousOnIntervals hu] with t ht
  exact deriv_mem_velocity_fiber_of_mollifier_bounds hgraph huj huconv hxconv hradius
    hdefect hint hvanish hmoll hx.continuousAt (hmem t) (hconvex t) ht.hasDerivAt

end NLW
