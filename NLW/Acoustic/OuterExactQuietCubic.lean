module

public import NLW.Acoustic.OuterExactQuietWave
public import NLW.Acoustic.OuterExactQuietWords
import all NLW.Acoustic.OuterDampingAmbient
import NLW.Acoustic.OuterExactModelClose
import NLW.Acoustic.OuterExactOutgoing
import NLW.Acoustic.OuterExactWords
import NLW.Acoustic.SeedTaperParts
import NLW.Angular.FrameChart
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The words of `B₁` away from the packets

Lemma 3.10, Section 4.1, (4.8) and Section 4.5. The correction `B₁` of the layer construction (Lemma
3.10) is given in the charts of the packet atlas. As a function of the angles and of the point of
the sphere, its words through any order in the evolution parameter, the two angles and the rotations
divided by `J` are smaller than any power of `ε` at the points at distance at least `d / 10 + 3`
from all packets.
-/

public section

noncomputable section

open Filter Set Metric
open scoped ContDiff Topology

namespace NLW

open SeedTaperPacketFamily

local notation "Angles" => ℝ × ℝ
local notation "MixedLetter" => AcousticMixedLetter
local notation "Phys" => AcousticPhysicalSectionPoint

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  {H : SeedTaperHistory hN hΛ aStar d r}

/-- The function `Hs` of the two angles of period one and of the point is the correction `B₁` of the
layer construction at the index `u`: in every chart of the packet atlas it is the correction of the
traces `T`, with the angles translated by the chart position. -/
@[expose] def OuterExactQuietLink (T : SeedTaperTraces H.family.atlas) (u : H.Index)
    (Hs : Angles × Space → ℝ) : Prop :=
  ∀ k : H.family.ChartIndex, k.1 = u → ∀ y ∈ H.family.atlas.disk k, ∀ θ : Angles,
    Hs (θ, (H.family.atlas.point k y : Space)) =
      T.correction k ((0, y), (2 * Real.pi) • θ + (H.family.atlas.shear / u.eps) • y)

/-- The correction of a chart as a function of the chart position and the translated angles. -/
private def chartFun (T : SeedTaperTraces H.family.atlas) (k : H.family.ChartIndex)
    (x : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ := T.correction k ((0, x.1), x.2)

private theorem mem_dom {k : H.family.ChartIndex} {y : ℝ × ℝ} (hy : y ∈ H.family.atlas.disk k)
    (α : ℝ × ℝ) : ((0, y), α) ∈ H.family.atlas.dom k :=
  ⟨⟨⟨by change (-2 : ℝ) < 0; norm_num, by change (0 : ℝ) < 2; norm_num⟩, hy⟩, mem_univ _⟩

private theorem contDiffAt_chartFun (T : SeedTaperTraces H.family.atlas) {k : H.family.ChartIndex}
    {x : (ℝ × ℝ) × (ℝ × ℝ)} (hx : x.1 ∈ H.family.atlas.disk k) : ContDiffAt ℝ ∞ (chartFun T k) x :=
  (T.correction_good.reg.contDiffAt (mem_dom hx x.2)).comp x
    ((contDiffAt_const.prodMk contDiffAt_fst).prodMk contDiffAt_snd)

/-- The jets of the correction as a function of the chart position and the angles. -/
private theorem norm_jet_chartFun_le (T : SeedTaperTraces H.family.atlas) {k : H.family.ChartIndex}
    {x : (ℝ × ℝ) × (ℝ × ℝ)} (hx : x.1 ∈ H.family.atlas.disk k) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (chartFun T k) x‖ ≤ ‖iteratedFDeriv ℝ j (T.correction k) ((0, x.1), x.2)‖ := by
  let L : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] (ℝ × (ℝ × ℝ)) × (ℝ × ℝ) :=
    ((0 : (ℝ × ℝ) × (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ))).prod
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))
  have hL : ‖L‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
    rw [one_mul]
    refine max_le (max_le ?_ (norm_fst_le z)) (norm_snd_le z)
    change ‖(0 : ℝ)‖ ≤ _
    rw [norm_zero]
    exact norm_nonneg z
  have he (z : (ℝ × ℝ) × (ℝ × ℝ)) : L z + 0 = ((0, z.1), z.2) := add_zero _
  have h := seedTaper_norm_iteratedFDeriv_comp_affine_le L hL 0 (f := T.correction k) (x := x)
    (by rw [he]; exact T.correction_good.reg.contDiffAt (mem_dom hx x.2)) j
  simp only [he] at h
  exact h

/-- Near a direction the correction, read in a chart, extends to a smooth function of the lifted section
with unit periods. -/
private theorem exists_extension (T : SeedTaperTraces H.family.atlas) (k : H.family.ChartIndex) {J : ℝ}
    (hJ : k.1.eps * J = k.1.radius) {v : UnitSphere}
    (hv : frameProjection (H.family.atlas.center k) (k.1.radius • (v : Space)) ∈ H.family.atlas.disk k) :
    ∃ G : Phys → ℝ, ContDiff ℝ ∞ G ∧ DampingPeriodic G ∧ ∀ᶠ x : Space in 𝓝 (v : Space), ∀ (t : ℝ) (θ : Angles),
      G (t, (θ, x)) = chartFun T k (outerExactQuietPoint (H.family.atlas.center k) (k.1.eps * J) k.1.eps
        H.family.atlas.shear (t, (θ, x))) := by
  let p := H.family.atlas.center k
  let O : Set Space := {x | outerGlobalProjection p k.1.radius x ∈ H.family.atlas.disk k}
  have hO : IsOpen O := (H.family.atlas.disk_open k).preimage (outerGlobalProjection p k.1.radius).continuous
  have hvO : (v : Space) ∈ O := by
    change outerGlobalProjection p k.1.radius v ∈ H.family.atlas.disk k
    rwa [outerGlobalProjection_apply]
  obtain ⟨s, hs, hball⟩ := Metric.isOpen_iff.mp hO _ hvO
  let χ : ContDiffBump (v : Space) := ⟨s / 4, s / 2, by positivity, by linarith only [hs]⟩
  let A := outerExactQuietPoint p (k.1.eps * J) k.1.eps H.family.atlas.shear
  have hA : ContDiff ℝ ∞ A := contDiff_outerExactQuietPoint _ _ _ _
  have hA₁ (z : Phys) (hz : z.2.2 ∈ O) : (A z).1 ∈ H.family.atlas.disk k := by
    change frameProjection p ((k.1.eps * J) • z.2.2) ∈ H.family.atlas.disk k
    rw [hJ, ← outerGlobalProjection_apply]
    exact hz
  let G : Phys → ℝ := fun z ↦ χ z.2.2 * chartFun T k (A z)
  refine ⟨G, contDiff_iff_contDiffAt.mpr fun z ↦ ?_, fun t θ x ↦ ?_, ?_⟩
  · by_cases hz : z.2.2 ∈ O
    · exact (χ.contDiff.contDiffAt.comp z contDiffAt_snd.snd).mul
        ((contDiffAt_chartFun T (hA₁ z hz)).comp z hA.contDiffAt)
    · have h₁ : z.2.2 ∉ tsupport χ := fun h ↦ hz (hball (by
        rw [χ.tsupport_eq] at h
        exact closedBall_subset_ball (by change s / 2 < s; linarith only [hs]) h))
      have h₂ : G =ᶠ[𝓝 z] fun _ ↦ 0 := by
        have hc : ContinuousAt (fun z : Phys ↦ z.2.2) z := by fun_prop
        filter_upwards [hc.eventually ((isClosed_tsupport χ).isOpen_compl.mem_nhds h₁)] with x hx
        exact mul_eq_zero_of_left (image_eq_zero_of_notMem_tsupport hx) _
      exact contDiffAt_const.congr_of_eventuallyEq h₂
  · by_cases hz : x ∈ O
    · have hd := hA₁ (t, (θ, x)) hz
      have hr := T.correction_good.reg
      have h₁ := hr.per₁ k (0, (A (t, (θ, x))).1) (mem_dom hd 0).1 (A (t, (θ, x))).2.2 (A (t, (θ, x))).2.1
      have h₂ := hr.per₂ k (0, (A (t, (θ, x))).1) (mem_dom hd 0).1 (A (t, (θ, x))).2.1 (A (t, (θ, x))).2.2
      constructor
      · refine congrArg (χ x * ·) (Eq.trans (congrArg (fun α ↦ T.correction k ((0, (A (t, (θ, x))).1), α)) ?_) h₁)
        refine Prod.ext ?_ rfl
        change 2 * Real.pi * (θ.1 + 1) + _ = 2 * Real.pi * θ.1 + _ + 2 * Real.pi
        ring
      · refine congrArg (χ x * ·) (Eq.trans (congrArg (fun α ↦ T.correction k ((0, (A (t, (θ, x))).1), α)) ?_) h₂)
        refine Prod.ext rfl ?_
        change 2 * Real.pi * (θ.2 + 1) + _ = 2 * Real.pi * θ.2 + _ + 2 * Real.pi
        ring
    · have h₁ : χ x = 0 := χ.zero_of_le_dist (not_lt.mp fun h ↦ hz (hball (by
        change dist x v < s
        have h' : dist x (v : Space) < s / 2 := h
        linarith only [h', hs])))
      exact ⟨(mul_eq_zero_of_left h₁ _).trans (mul_eq_zero_of_left h₁ _).symm,
        (mul_eq_zero_of_left h₁ _).trans (mul_eq_zero_of_left h₁ _).symm⟩
  · filter_upwards [χ.eventuallyEq_one] with x hx t θ
    change χ x * chartFun T k (A (t, (θ, x))) = _
    rw [hx, Pi.one_apply, one_mul]

/-- A point at distance `d / 10 + 3` from all packets has a disk of the quiet window about its position in
every chart which contains it. -/
private theorem exists_window {δ : ℝ} {k : H.family.ChartIndex} (hδ : k.1.eps ≤ δ) {v : UnitSphere}
    (hfront : k.1.radius • (v : Space) ∈ frameChartHemisphere (H.family.atlas.center k) k.1.radius)
    (hv : frameProjection (H.family.atlas.center k) (k.1.radius • (v : Space)) ∈ H.family.atlas.disk k)
    (hfar : ∀ i q, q ∈ (H.packet k.1).packets i → (d / 10 + 3) / k.1.radius ≤ dist v q) :
    ∃ k' : H.family.OuterExactQuietIndex δ, k'.1.1 = k ∧ ∀ α : ℝ × ℝ,
      ((0, frameProjection (H.family.atlas.center k) (k.1.radius • (v : Space))), α) ∈
        (H.family.outerExactQuietWindow δ).dom k' := by
  let y := frameProjection (H.family.atlas.center k) (k.1.radius • (v : Space))
  have h : ∀ᶠ x in 𝓝 y, x ∈ H.family.atlas.disk k ∧ H.family.OuterExactQuietPos k x := by
    refine Filter.Eventually.and ((H.family.atlas.disk_open k).eventually_mem hv) ?_
    obtain ⟨u, c | e⟩ := k
    · refine (isOpen_outerExactQuietAt ((H.packet u).envelope_compact c)).mem_nhds ?_
      exact outerExactQuietAt_of_far (H.packet u) v hfar c (le_of_lt hv) (frameChart_frameProjection hfront)
    · exact Eventually.of_forall fun _ ↦ trivial
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.mp h
  exact ⟨⟨(k, y, ρ), hδ, hρ, hball⟩, rfl, fun α ↦
    ⟨⟨⟨by change (-2 : ℝ) < 0; norm_num, by change (0 : ℝ) < 2; norm_num⟩, mem_ball_self hρ⟩, mem_univ _⟩⟩

/-- The function on the lifted section and the function in the chart agree on the sphere near the point,
so they have the same words there. -/
private theorem word_eq_chart (T : SeedTaperTraces H.family.atlas) {k : H.family.ChartIndex} {J : ℝ}
    (hJ : k.1.eps * J = k.1.radius) {Hs : Angles × Space → ℝ} (hs : ContDiff ℝ ∞ Hs)
    (hp : DampingPeriodic (fun z : Phys ↦ Hs z.2)) (hlink : OuterExactQuietLink T k.1 Hs) {v : UnitSphere}
    (hfront : k.1.radius • (v : Space) ∈ frameChartHemisphere (H.family.atlas.center k) k.1.radius)
    (hv : frameProjection (H.family.atlas.center k) (k.1.radius • (v : Space)) ∈ H.family.atlas.disk k)
    (w : List MixedLetter) (t : ℝ) (θ : Angles) :
    dampingAmbientWord J (fun z : Phys ↦ Hs z.2) w (t, (θ, (v : Space))) =
      dampingAmbientWord J (fun z ↦ chartFun T k (outerExactQuietPoint (H.family.atlas.center k)
        (k.1.eps * J) k.1.eps H.family.atlas.shear z)) w (t, (θ, (v : Space))) := by
  obtain ⟨G, hG, hGp, hGe⟩ := exists_extension T k hJ hv
  let p := H.family.atlas.center k
  have hR : 1 ≤ k.1.radius := (H.packet k.1).radius_ge_one
  have hsphere : ∀ᶠ q : ℝ × UnitSphere in 𝓝 (t, v), ∀ θ : Angles,
      Hs (θ, (q.2 : Space)) - G (q.1, (θ, (q.2 : Space))) = 0 := by
    have hc : ContinuousAt (fun q : ℝ × UnitSphere ↦ (q.2 : Space)) (t, v) := by fun_prop
    have hc₁ : Continuous fun q : ℝ × UnitSphere ↦ sphereFrame p (k.1.radius • (q.2 : Space)) 2 := by
      fun_prop
    have hc₂ : Continuous fun q : ℝ × UnitSphere ↦ outerGlobalProjection p k.1.radius (q.2 : Space) := by
      fun_prop
    have hv' : outerGlobalProjection p k.1.radius (v : Space) ∈ H.family.atlas.disk k := by
      rwa [outerGlobalProjection_apply]
    filter_upwards [hc.eventually hGe, hc₁.continuousAt.eventually (lt_mem_nhds hfront.2),
      hc₂.continuousAt.eventually ((H.family.atlas.disk_open k).mem_nhds hv')] with q h₁ h₂ h₃ θ
    have hq : k.1.radius • (q.2 : Space) ∈ frameChartHemisphere p k.1.radius := by
      refine ⟨?_, h₂⟩
      rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hR), mem_sphere_zero_iff_norm.mp q.2.2, mul_one]
    rw [outerGlobalProjection_apply] at h₃
    have h₄ := hlink k rfl _ h₃ θ
    have h₅ : H.family.atlas.point k (frameProjection p (k.1.radius • (q.2 : Space))) = q.2 :=
      H.family.atlas.point_projection hq
    rw [h₅] at h₄
    rw [h₁ q.1 θ, h₄, sub_eq_zero]
    change _ = T.correction k ((0, frameProjection p ((k.1.eps * J) • (q.2 : Space))),
      (2 * Real.pi) • θ + (H.family.atlas.shear / k.1.eps) • frameProjection p ((k.1.eps * J) • (q.2 : Space)))
    rw [hJ]
  have hFs : ContDiff ℝ ∞ fun z : Phys ↦ Hs z.2 := hs.comp contDiff_snd
  have hperD : DampingPeriodic fun z : Phys ↦ Hs z.2 - G z := fun t θ x ↦
    ⟨congrArg₂ (· - ·) (hp t θ x).1 (hGp t θ x).1, congrArg₂ (· - ·) (hp t θ x).2 (hGp t θ x).2⟩
  have hzero := (outerExactWord_eq_zero_of_sphere (J := J) (n := w.length)
    ((hFs.sub hG).of_le (by exact_mod_cast le_top)) hperD hsphere w le_rfl).self_of_nhds θ
  have h₁ : (fun z : Phys ↦ Hs z.2) = fun z ↦ (Hs z.2 - G z) + G z :=
    funext fun z ↦ (sub_add_cancel _ _).symm
  rw [h₁, outerSlowWord_add (Eventually.of_forall fun z ↦ ⟨(hFs.sub hG).contDiffAt, hG.contDiffAt⟩)]
  refine (congrArg (· + _) hzero).trans ((zero_add _).trans ?_)
  have hc : ContinuousAt (fun z : Phys ↦ z.2.2) (t, (θ, (v : Space))) := by fun_prop
  refine (outerExactWord_congr ?_ w).self_of_nhds
  filter_upwards [hc.eventually hGe] with z hz
  exact hz z.1 z.2.1

/-- The correction in a chart is smooth near the points over the chart disk. -/
private theorem eventually_contDiffAt_chartFun (T : SeedTaperTraces H.family.atlas) {k : H.family.ChartIndex}
    {x : (ℝ × ℝ) × (ℝ × ℝ)} (hx : x.1 ∈ H.family.atlas.disk k) :
    ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ (chartFun T k) z := by
  have hc : ContinuousAt (fun z : (ℝ × ℝ) × (ℝ × ℝ) ↦ z.1) x := continuousAt_fst
  filter_upwards [hc.eventually ((H.family.atlas.disk_open k).eventually_mem hx)] with z hz
  exact contDiffAt_chartFun T hz

/-- The jets of the correction in a chart at a point away from the packets. -/
private theorem chart_jet_le {n A : ℕ} {δ C₁ : ℝ} (T : SeedTaperTraces H.family.atlas)
    (hjet : ∀ k', ∀ q ∈ (H.family.outerExactQuietWindow δ).dom k', ∀ j ≤ n,
      ‖iteratedFDeriv ℝ j (T.correction k'.1.1) q‖ ≤ C₁ * H.family.outerExactQuietEps δ k' ^ A)
    {k : H.family.ChartIndex} (hu : k.1.eps ≤ δ) {v : UnitSphere}
    (hfront : k.1.radius • (v : Space) ∈ frameChartHemisphere (H.family.atlas.center k) k.1.radius)
    (hv : frameProjection (H.family.atlas.center k) (k.1.radius • (v : Space)) ∈ H.family.atlas.disk k)
    (hfar : ∀ i q, q ∈ (H.packet k.1).packets i → (d / 10 + 3) / k.1.radius ≤ dist v q)
    {x : (ℝ × ℝ) × (ℝ × ℝ)}
    (hx : x.1 = frameProjection (H.family.atlas.center k) (k.1.radius • (v : Space))) (j : ℕ) (hj : j ≤ n) :
    ‖iteratedFDeriv ℝ j (chartFun T k) x‖ ≤ C₁ * k.1.eps ^ A := by
  obtain ⟨k', hk', hdom⟩ := exists_window hu hfront hv hfar
  have h₁ := hdom x.2
  rw [← hx] at h₁ hv
  have h₂ := hjet k' _ h₁ j hj
  have h₃ : H.family.outerExactQuietEps δ k' = k.1.eps := congrArg (fun l : H.family.ChartIndex ↦ l.1.eps) hk'
  rw [h₃, hk'] at h₂
  exact (norm_jet_chartFun_le T hv j).trans h₂

private theorem one_le_of_scale {ε J Q : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hJ : ε * J = Q) (hQ : 1 ≤ Q) :
    1 ≤ J := by
  have hJ₀ : 0 < J := by
    by_contra! h
    have h₁ := mul_nonpos_of_nonneg_of_nonpos hε.le h
    linarith only [h₁, hJ, hQ]
  have h₁ := mul_le_of_le_one_left hJ₀.le hε₁
  linarith only [h₁, hJ, hQ]

/-- Lemma 3.10, in the words of the section. For every order `n` and power `A` there is a constant
such that the words through order `n` of the correction `B₁` are at most `C ε ^ A` at all points of
the sphere at distance at least `d / 10 + 3` from all packet centers, for all angles. The bound for
`ε` depends on the history alone, and the constant does not depend on `ε`, on the exponent and on
`J`. -/
theorem exists_outerExactQuiet_cubic_word_le (H : SeedTaperHistory hN hΛ aStar d r) (hd : 0 < d) :
    ∃ δ > (0 : ℝ), ∀ (κ₀ : ℝ) (T : SeedTaperTraces H.family.atlas), H.OuterExactQuietTraces T κ₀ →
      ∀ n A : ℕ, ∃ C ≥ (0 : ℝ), ∀ (u : H.Index) (J : ℝ), u.eps ≤ δ → u.eps * J = u.radius →
        ∀ Hs : Angles × Space → ℝ, ContDiff ℝ ∞ Hs → DampingPeriodic (fun z : Phys ↦ Hs z.2) →
          OuterExactQuietLink T u Hs → ∀ v : UnitSphere,
            (∀ i q, q ∈ (H.packet u).packets i → (d / 10 + 3) / u.radius ≤ dist v q) →
              ∀ w : List MixedLetter, w.length ≤ n → ∀ (t : ℝ) (θ : Angles),
                |dampingAmbientWord J (fun z : Phys ↦ Hs z.2) w (t, (θ, (v : Space)))| ≤ C * u.eps ^ A := by
  obtain ⟨δ, hδ, hquiet⟩ := exists_outerExactQuiet_correction H hd
  refine ⟨δ, hδ, fun κ₀ T hT n A ↦ ?_⟩
  obtain ⟨C₁, hC₁, hjet⟩ := (hquiet κ₀ T hT).exists_jet_le n A
  obtain ⟨C₂, hC₂, hword⟩ := exists_outerExactQuiet_word_le n H.family.atlas.shear
  refine ⟨C₂ * C₁, mul_nonneg hC₂ hC₁, ?_⟩
  intro u J hu hJ Hs hs hp hlink v hfar w hw t θ
  obtain ⟨k, hk, hfront, hv⟩ := H.family.atlas.cover u v
  change k.1 = u at hk
  subst hk
  rw [word_eq_chart T hJ hs hp hlink hfront hv w t θ, mul_assoc]
  have hx : (outerExactQuietPoint (H.family.atlas.center k) (k.1.eps * J) k.1.eps H.family.atlas.shear
      (t, (θ, (v : Space)))).1 = frameProjection (H.family.atlas.center k) (k.1.radius • (v : Space)) :=
    congrArg (fun Q : ℝ ↦ frameProjection (H.family.atlas.center k) (Q • (v : Space))) hJ
  exact hword (p := H.family.atlas.center k) (f := chartFun T k) (z := (t, (θ, (v : Space)))) k.1.eps_pos
    (H.scales k.1).eps_le_one (one_le_of_scale k.1.eps_pos (H.scales k.1).eps_le_one hJ
      (H.packet k.1).radius_ge_one) (mul_nonneg hC₁ (pow_nonneg k.1.eps_pos.le _))
    (mem_sphere_zero_iff_norm.mp v.2).le (eventually_contDiffAt_chartFun T (hx ▸ hv))
    (chart_jet_le T hjet hu hfront hv hfar hx) w hw

end SeedTaperHistory

end NLW
