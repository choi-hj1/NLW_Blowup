module

public import NLW.Acoustic.SeedInnerExtend
public import NLW.Acoustic.SeedInnerGraph
public import NLW.Acoustic.OuterChartDataLayerField
public import NLW.Acoustic.SeedTaperPhysicalSource
public import NLW.Acoustic.SeedTaperLeft
public import NLW.Angular.LayerLogEndpoint
import NLW.Acoustic.OuterExactOutgoing
import all NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Angular.LayerLogEndpoint
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The layer potential on the section

Section 4.2. The potential `ε⁴ R̂₀ H` of the layer is given on the moving graphs over a logarithmic
interval of radii. With cutoffs near both ends of the interval it is a smooth function on the
section with unit periods, for all null heights. On the graphs over the inner part of the interval
it is the potential of the layer. -/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

open SlowProfile

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Cover" => Angles × ℝ × Space

variable {ι K : Type*} {A : SeedTaperAtlas ι K} {C : SeedTaperCoeff A}

/-- The cutoffs near both ends of the interval: one for `left + 3 / 2 ≤ r ≤ hi - 3 / 2`, zero for
`r ≤ left + 1 / 2` and for `r ≥ hi - 1 / 2`. -/
@[expose] def SeedTaperAtlas.seedInnerWindow (A : SeedTaperAtlas ι K) (k : K) (q : Lift) : ℝ :=
  (1 - layerLeftCutoff (A.left (A.base k) + 1 / 2) q.1.1) * layerLeftCutoff (A.hi - 3 / 2) q.1.1

namespace SeedTaperAtlas

theorem seedInnerWindow_good : A.Good A.seedInnerWindow :=
  ((Good.const A 1).sub (A.leftCutoff_good fun i ↦ A.left i + 1 / 2)).mul (A.leftCutoff_good fun _ ↦ A.hi - 3 / 2)

theorem seedInnerWindow_eq_one {k : K} {q : Lift} (h₁ : A.left (A.base k) + 3 / 2 ≤ q.1.1) (h₂ : q.1.1 ≤ A.hi - 3 / 2) :
    A.seedInnerWindow k q = 1 := by
  rw [seedInnerWindow, layerLeftCutoff_eq_zero (by linarith only [h₁]), layerLeftCutoff_eq_one h₂, sub_zero, one_mul]

theorem seedInnerWindow_eq_zero {k : K} {q : Lift}
    (h : q.1.1 ∉ Icc (A.left (A.base k) + 1 / 2) (A.hi - 1 / 2)) : A.seedInnerWindow k q = 0 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at h
  rcases h with h | h
  · rw [seedInnerWindow, layerLeftCutoff_eq_one h.le, sub_self, zero_mul]
  · rw [seedInnerWindow, layerLeftCutoff_eq_zero (r₀ := A.hi - 3 / 2) (by linarith only [h]), mul_zero]

/-- The lift in the scaled null height at the point of the cover over a point `z` of the section is
the lift at the chart point of `z`. -/
theorem seedInner_scaledLift_eq (B S : K → Lift → ℝ) (k : K) (z : Phys) :
    A.scaledLift B S k (A.coverChart k ((2 * Real.pi) • z.2.1, z.1, (sphereNormalize z.2.2 : Space))) =
      A.chartLift B S k (A.seedInnerChart k z) := by
  refine congrArg (A.chartLift B S k) ?_
  have hp : A.coverPosition k (sphereNormalize z.2.2 : Space) = A.coverPosition k z.2.2 := by
    rw [coverPosition, coverPosition, sphereNormalize_coe]
  have hε := (A.eps_pos (A.base k)).ne'
  refine Prod.ext (Prod.ext ?_ hp) ?_
  · change 1 + A.eps (A.base k) * ((z.1 - 1) / A.eps (A.base k)) = z.1
    field_simp
    ring
  · change (2 * Real.pi) • z.2.1 + _ • A.coverPosition k (sphereNormalize z.2.2 : Space) = _
    rw [hp]
    rfl

end SeedTaperAtlas

namespace SeedTaperGraph

open SeedTaperAtlas

variable (g : SeedTaperGraph C) {w : K → Lift → ℝ}

/-- The layer potential on the graphs with the cutoffs near the ends of the interval. -/
@[expose] def seedInnerTrace (_ : SeedTaperGraph C) (w : K → Lift → ℝ) (k : K) (q : Lift) : ℝ :=
  A.seedInnerWindow k q * (A.eps (A.base k) ^ 4 * (C.root k q * C.pot w k q))

/-- The layer potential with the cutoffs as a function of the null height, the chart position and
the angles. -/
@[expose] def seedInnerExt (w : K → Lift → ℝ) : K → Lift → ℝ := A.chartLift g.height (g.seedInnerTrace w)

variable {g} (hd : ∀ k, ∀ q ∈ A.dom k, 1 / 2 ≤ 1 + A.eps (A.base k) * C.speed k q) (hw : A.Good w)

include hw in
theorem seedInnerTrace_good : A.Good (g.seedInnerTrace w) :=
  seedInnerWindow_good.mul ((Good.eps_pow A 4).mul (C.root_good.mul (SeedTaperCoeff.pot_good hw)))

include hd hw

/-- The function is smooth at all null heights. -/
theorem contDiffAt_seedInnerExt {k : K} {p : Lift} (hp : p.1.2 ∈ A.disk k) : ContDiffAt ℝ ∞ (g.seedInnerExt w k) p := by
  refine (contDiffAt_chartLift g.height_good.reg (height_neg hd) (seedInnerTrace_good hw).reg
    (r₀ := A.left (A.base k) + 1 / 2) (r₂ := A.hi - 1 / 2) ?_ ?_ (fun q _ hq ↦ ?_) hp).1
  · rw [A.lo_eq]
    linarith only
  · linarith only
  · change A.seedInnerWindow k q * _ = 0
    rw [seedInnerWindow_eq_zero hq, zero_mul]

/-- On the graphs over the inner part of the interval the function is the layer potential near the
point. -/
theorem seedInnerExt_eventuallyEq {k : K} {q : Lift} (hq : q ∈ A.dom k) (h₁ : A.left (A.base k) + 3 / 2 < q.1.1)
    (h₂ : q.1.1 < A.hi - 3 / 2) : g.seedInnerExt w k =ᶠ[𝓝 (g.map k q)] g.outerChartLayerExt w k := by
  have hB := g.height_good.reg
  have hneg := height_neg (g := g) hd
  obtain ⟨G, hG, hGq, hinv⟩ := exists_seedTaperGraphMap_inverse (hB.contDiffAt hq) (hneg k q hq).ne
  have hnear : ∀ᶠ p in 𝓝 (seedTaperGraphMap (g.height k) q), G p ∈ A.dom k ∧
      A.left (A.base k) + 3 / 2 < (G p).1.1 ∧ (G p).1.1 < A.hi - 3 / 2 := by
    have hc : ContinuousAt (fun p ↦ (G p).1.1) (seedTaperGraphMap (g.height k) q) :=
      continuous_fst.fst.continuousAt.comp hG.continuousAt
    refine (hG.continuousAt.eventually ((A.isOpen_dom k).mem_nhds (by rw [hGq]; exact hq))).and
      ((hc.eventually (lt_mem_nhds ?_)).and (hc.eventually (gt_mem_nhds ?_)))
    · beta_reduce
      rw [hGq]
      exact h₁
    · beta_reduce
      rw [hGq]
      exact h₂
  filter_upwards [hnear, hinv] with p h₃ h₄
  have h₅ := chartLift_graph (S := g.seedInnerTrace w) hB hneg h₃.1
  have h₆ := chartLift_graph (S := fun k q ↦ A.eps (A.base k) ^ 4 * (C.root k q * C.pot w k q)) hB hneg h₃.1
  rw [h₄] at h₅ h₆
  refine h₅.trans (Eq.trans ?_ h₆.symm)
  change A.seedInnerWindow k (G p) * _ = _
  rw [seedInnerWindow_eq_one h₃.2.1.le h₃.2.2.le, one_mul]

/-- The restriction to the graphs. -/
theorem seedInnerExt_graph {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    g.seedInnerExt w k (seedTaperGraphMap (g.height k) q) = g.seedInnerTrace w k q :=
  chartLift_graph g.height_good.reg (height_neg hd) hq

/-- The layer potential with the cutoffs is a smooth function on the section with unit periods. -/
theorem exists_seedInner_layer (i : ι) : ∃ f : Phys → ℝ, ContDiff ℝ ∞ f ∧ AcousticPhysicalPeriodic f ∧
    ∀ k, A.base k = i → ∀ z ∈ A.seedInnerDom k univ, ‖z.2.2‖ = 1 → f z = g.seedInnerExt w k (A.seedInnerChart k z) := by
  obtain ⟨b, hb⟩ := g.height_good.2
  obtain ⟨s, hs⟩ := (seedInnerTrace_good (g := g) hw).2
  have hBr := g.height_good.reg
  have hneg := height_neg (g := g) hd
  let χ : Space → ℝ := fun x ↦ Real.smoothTransition (4 * ‖x‖ ^ 2 - 1)
  have hχ : ContDiff ℝ ∞ χ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const)
  let f : Phys → ℝ := fun z ↦ χ z.2.2 * A.coverLift b s i ((2 * Real.pi) • z.2.1, z.1, (sphereNormalize z.2.2 : Space))
  -- The value in a chart.
  have hval (k : K) (hk : A.base k = i) (θ : Angles) (κ : ℝ) {v : UnitSphere}
      (h₁ : A.radius i • (v : Space) ∈ frameChartHemisphere (A.center k) (A.radius i))
      (h₂ : frameProjection (A.center k) (A.radius i • (v : Space)) ∈ A.disk k) :
      A.coverLift b s i =ᶠ[𝓝 (θ, κ, (v : Space))] A.scaledLift g.height (g.seedInnerTrace w) k ∘ A.coverChart k := by
    subst hk
    exact coverLift_eventuallyEq hb hs hBr hneg θ κ h₁ h₂
  have hchart (k : K) (z : Phys) := seedInner_scaledLift_eq (A := A) g.height (g.seedInnerTrace w) k z
  refine ⟨f, contDiff_iff_contDiffAt.mpr fun z ↦ ?_, fun j z ↦ ?_, fun k hk z hz hz₁ ↦ ?_⟩
  · by_cases hz : z.2.2 = 0
    · have hc : ContinuousAt (fun x : Phys ↦ 4 * ‖x.2.2‖ ^ 2 - 1) z := by fun_prop
      have h₀ : 4 * ‖z.2.2‖ ^ 2 - 1 < 0 := by
        rw [hz, norm_zero]
        norm_num
      exact contDiffAt_const.congr_of_eventuallyEq ((hc.eventually (gt_mem_nhds h₀)).mono fun x hx ↦
        (mul_eq_zero_of_left (Real.smoothTransition.zero_of_nonpos (le_of_lt hx)) _ : f x = 0))
    · obtain ⟨k, hk, h₁, h₂⟩ := A.cover i (sphereNormalize z.2.2)
      have hn : ContDiffAt ℝ ∞ (fun x : Phys ↦ (sphereNormalize x.2.2 : Space)) z := by
        have h : ContDiffAt ℝ ∞ (fun x : Space ↦ ‖x‖⁻¹ • x) z.2.2 :=
          ((contDiffAt_norm ℝ hz).inv (norm_ne_zero_iff.mpr hz)).smul contDiffAt_id
        have h' : ContDiffAt ℝ ∞ (fun x : Space ↦ (sphereNormalize x : Space)) z.2.2 := by
          refine h.congr_of_eventuallyEq ?_
          filter_upwards [isOpen_ne.mem_nhds hz] with y hy
          exact coe_sphereNormalize_of_ne_zero hy
        exact ContDiffAt.comp (g := fun x : Space ↦ (sphereNormalize x : Space)) (f := fun x : Phys ↦ x.2.2) z h'
          contDiffAt_snd.snd
      have hv₁ := mem_sphere_zero_iff_norm.mp (sphereNormalize z.2.2).2
      have h₃ : ContDiffAt ℝ ∞ (A.coverLift b s i) ((2 * Real.pi) • z.2.1, z.1, (sphereNormalize z.2.2 : Space)) := by
        refine ContDiffAt.congr_of_eventuallyEq ?_ (hval k hk _ _ h₁ h₂)
        have h₄ := contDiffAt_coverChart (A := A) k (q := ((2 * Real.pi) • z.2.1, z.1, (sphereNormalize z.2.2 : Space)))
          (norm_ne_zero_iff.mp (hv₁.trans_ne one_ne_zero))
        refine ContDiffAt.comp _ ?_ h₄
        have h₅ : ContDiffAt ℝ ∞ (fun p : Lift ↦ (((1 + A.eps (A.base k) * p.1.1, p.1.2), p.2) : Lift))
            (A.coverChart k ((2 * Real.pi) • z.2.1, z.1, (sphereNormalize z.2.2 : Space))) := by fun_prop
        refine ContDiffAt.comp (g := g.seedInnerExt w k) _ (contDiffAt_seedInnerExt hd hw ?_) h₅
        change A.coverPosition k (sphereNormalize z.2.2 : Space) ∈ _
        rw [coverPosition, sphereNormalize_coe, hk]
        exact h₂
      exact (hχ.contDiffAt.comp z contDiffAt_snd.snd).mul (ContDiffAt.comp (g := A.coverLift b s i)
        (f := fun x : Phys ↦ (((2 * Real.pi) • x.2.1, x.1, (sphereNormalize x.2.2 : Space)) : Cover)) z h₃
          ((contDiffAt_snd.fst.const_smul (2 * Real.pi)).prodMk (contDiffAt_fst.prodMk hn)))
  · have hz₁ : (z + acousticPhysicalAnglePeriod j).1 = z.1 := add_zero _
    have hz₂ : (z + acousticPhysicalAnglePeriod j).2.2 = z.2.2 := add_zero _
    change χ (z + acousticPhysicalAnglePeriod j).2.2 * A.coverLift b s i ((2 * Real.pi) • (z + acousticPhysicalAnglePeriod j).2.1,
      (z + acousticPhysicalAnglePeriod j).1, (sphereNormalize (z + acousticPhysicalAnglePeriod j).2.2 : Space)) = _
    rw [hz₁, hz₂]
    refine congrArg (fun t : ℝ ↦ χ z.2.2 * t) ?_
    obtain ⟨k, hk, h₁, h₂⟩ := A.cover i (sphereNormalize z.2.2)
    have e₁ := (hval k hk ((2 * Real.pi) • (z + acousticPhysicalAnglePeriod j).2.1) z.1 h₁ h₂).self_of_nhds
    have e₂ := (hval k hk ((2 * Real.pi) • z.2.1) z.1 h₁ h₂).self_of_nhds
    rw [e₁, e₂, Function.comp_apply, Function.comp_apply]
    refine (hchart k (z.1, ((z + acousticPhysicalAnglePeriod j).2.1, z.2.2))).trans (Eq.trans ?_ (hchart k z).symm)
    change g.seedInnerExt w k (A.seedInnerChart k (z.1, ((z + acousticPhysicalAnglePeriod j).2.1, z.2.2))) =
      g.seedInnerExt w k (A.seedInnerChart k z)
    -- The lift is periodic in the angles.
    have hy : A.coverPosition k z.2.2 ∈ A.disk k := by
      rw [coverPosition, hk]
      exact h₂
    have hS := (seedInnerTrace_good (g := g) hw).reg
    let x := A.coverPosition k z.2.2
    have hper₁ (a b : ℝ) : g.seedInnerExt w k ((z.1, x), (a + 2 * Real.pi, b)) = g.seedInnerExt w k ((z.1, x), (a, b)) :=
      seedTaperLift_congr (fun r hr ↦ hBr.per₁ k (r, x) ⟨hr, hy⟩ b a) (fun r hr ↦ hS.per₁ k (r, x) ⟨hr, hy⟩ b a)
        (strictAntiOn_line hBr hneg (p := ((z.1, x), (a + 2 * Real.pi, b))) hy).injOn z.1
    have hper₂ (a b : ℝ) : g.seedInnerExt w k ((z.1, x), (a, b + 2 * Real.pi)) = g.seedInnerExt w k ((z.1, x), (a, b)) :=
      seedTaperLift_congr (fun r hr ↦ hBr.per₂ k (r, x) ⟨hr, hy⟩ a b) (fun r hr ↦ hS.per₂ k (r, x) ⟨hr, hy⟩ a b)
        (strictAntiOn_line hBr hneg (p := ((z.1, x), (a, b + 2 * Real.pi))) hy).injOn z.1
    refine Fin.cases ?_ (fun j ↦ ?_) j
    · refine Eq.trans (congrArg (fun β ↦ g.seedInnerExt w k ((z.1, x), β)) (Prod.ext ?_ ?_))
        (hper₁ (A.seedInnerChart k z).2.1 (A.seedInnerChart k z).2.2)
      · change 2 * Real.pi * (z.2.1.1 + 1) + _ = 2 * Real.pi * z.2.1.1 + _ + 2 * Real.pi
        ring
      · change 2 * Real.pi * (z.2.1.2 + 0) + _ = 2 * Real.pi * z.2.1.2 + _
        rw [add_zero]
    · refine Eq.trans (congrArg (fun β ↦ g.seedInnerExt w k ((z.1, x), β)) (Prod.ext ?_ ?_))
        (hper₂ (A.seedInnerChart k z).2.1 (A.seedInnerChart k z).2.2)
      · change 2 * Real.pi * (z.2.1.1 + 0) + _ = 2 * Real.pi * z.2.1.1 + _
        rw [add_zero]
      · change 2 * Real.pi * (z.2.1.2 + 1) + _ = 2 * Real.pi * z.2.1.2 + _ + 2 * Real.pi
        ring
  · have h₁ : χ z.2.2 = 1 := Real.smoothTransition.one_of_one_le (by rw [hz₁]; norm_num)
    have hh : A.radius i • (sphereNormalize z.2.2 : Space) ∈ frameChartHemisphere (A.center k) (A.radius i) := hk ▸ hz.2.2.1
    have hp : frameProjection (A.center k) (A.radius i • (sphereNormalize z.2.2 : Space)) ∈ A.disk k := by
      have := hz.2.2.2
      rwa [coverPosition, hk] at this
    have e₂ := (hval k hk ((2 * Real.pi) • z.2.1) z.1 hh hp).self_of_nhds
    change χ z.2.2 * _ = _
    rw [h₁, one_mul, e₂, Function.comp_apply]
    exact hchart k z

end SeedTaperGraph

end NLW
