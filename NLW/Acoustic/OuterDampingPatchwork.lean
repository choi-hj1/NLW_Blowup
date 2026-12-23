module

public import NLW.Acoustic.OuterDampingTime
public import NLW.Acoustic.FiniteFlowCharts
import all NLW.Acoustic.FiniteFlowCharts
import all NLW.Acoustic.OuterDampingTime
import all NLW.Acoustic.FinitePhysicalTensorSolution
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # A profile from an interior phase and its continuation

Section 6.3: the continued phase is assumed to agree with the interior phase on a common
neighborhood, so the two define one phase. Below the last graph of the slab the difference to the
comparison potential is cut off; the light cone and the region of validity lie above the cut. The
profile is a function of the null height, the angles and the direction, homogeneous of degree zero
in the direction.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "P" => AcousticPhysicalSectionPoint
local notation "E" => (ℝ × ℝ) × Space

/-- The direction replaced by its unit vector. -/
@[expose] def dampingUnitMap (q : P) : P := (q.1, q.2.1, (finiteAcousticDirection q.2.2 : Space))

/-- A cutoff in the height, equal to one above `-1/4 - e` and to zero below
`-1/4 - 2e`. -/
def dampingCutoff (e κ : ℝ) : ℝ := Real.smoothTransition ((κ + 1 / 4 + 2 * e) / e)

theorem contDiff_dampingCutoff (e : ℝ) : ContDiff ℝ ∞ (dampingCutoff e) :=
  Real.smoothTransition.contDiff.comp
    (((contDiff_id.add contDiff_const).add contDiff_const).div_const e)

theorem dampingCutoff_eq_one {e κ : ℝ} (he : 0 < e) (hκ : -(1 / 4) - e ≤ κ) :
    dampingCutoff e κ = 1 :=
  Real.smoothTransition.one_of_one_le ((le_div_iff₀ he).mpr (by linarith only [hκ]))

theorem dampingCutoff_eq_zero {e κ : ℝ} (he : 0 < e) (hκ : κ ≤ -(1 / 4) - 2 * e) :
    dampingCutoff e κ = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith only [hκ]) he.le)

theorem contDiffAt_dampingUnitMap {q : P} (hq : q.2.2 ≠ 0) : ContDiffAt ℝ ∞ dampingUnitMap q := by
  have h : ContDiffAt ℝ ∞ (fun y : Space ↦ ‖y‖⁻¹ • y) q.2.2 :=
    ((contDiffAt_norm ℝ hq).inv (norm_ne_zero_iff.mpr hq)).smul contDiffAt_id
  have he : (fun z : P ↦ (finiteAcousticDirection z.2.2 : Space)) =ᶠ[𝓝 q]
      fun z ↦ ‖z.2.2‖⁻¹ • z.2.2 := by
    filter_upwards [(isOpen_ne_fun continuous_snd.snd continuous_const).mem_nhds hq] with z hz
    unfold finiteAcousticDirection
    rw [dite_eq_right hz]
  exact contDiffAt_fst.prodMk (contDiffAt_snd.fst.prodMk
    ((h.comp q (f := fun z : P ↦ z.2.2) contDiffAt_snd.snd).congr_of_eventuallyEq he))

theorem dampingUnitMap_coe (κ : ℝ) (θ : ℝ × ℝ) (y : UnitSphere) :
    dampingUnitMap (κ, θ, (y : Space)) = (κ, θ, (y : Space)) := by
  unfold dampingUnitMap
  rw [finiteAcousticDirection_eq]

theorem dampingUnitMap_of_norm {q : P} (hq : ‖q.2.2‖ = 1) : dampingUnitMap q = q :=
  dampingUnitMap_coe q.1 q.2.1 ⟨q.2.2, mem_sphere_zero_iff_norm.mpr hq⟩

/-- The profile: the interior phase `b` above the graph with parameter `tm`, the
continued phase `f + σ S` below it, and the cutoff of the difference to `f`
below the light cone. -/
def dampingProfile (height f b S : P → ℝ) (σ tm e : ℝ) (q : P) : ℝ :=
  f (dampingUnitMap q) + dampingCutoff e q.1 *
    if height (tm, (dampingUnitMap q).2) < q.1 then b (dampingUnitMap q) - f (dampingUnitMap q)
    else σ * S (dampingTime height (dampingUnitMap q), (dampingUnitMap q).2)

/-- The data of a profile: the interior phase and the continued phase agree on
the graphs with parameters between `a` and `t₁`. -/
structure DampingPieces (height f b S : P → ℝ) (σ a tm t₁ D e : ℝ) : Prop where
  height_smooth : ContDiff ℝ ∞ height
  height_rate : ∀ x : P, fderiv ℝ height x (1, (0, 0), 0) < 0
  start_lt : a < tm
  lt_overlap : tm < t₁
  overlap_le : t₁ ≤ D
  cut_pos : 0 < e
  stop : ∀ (θ : ℝ × ℝ) (y : UnitSphere), height (D, θ, (y : Space)) ≤ -(1 / 4) - 3 * e
  overlap : ∀ t ∈ Ioo a t₁, ∀ (θ : ℝ × ℝ) (y : UnitSphere),
    f (height (t, θ, (y : Space)), θ, (y : Space)) + σ * S (t, θ, (y : Space)) =
      b (height (t, θ, (y : Space)), θ, (y : Space))

namespace DampingPieces

variable {height f b S : P → ℝ} {σ a tm t₁ D e : ℝ}
  (h : DampingPieces height f b S σ a tm t₁ D e)

include h

/-- Above the graph with parameter `tm` the profile is the interior phase, up
to the cutoff. -/
theorem eventuallyEq_upper {q : P} (hq : q.2.2 ≠ 0)
    (hκ : height (tm, (dampingUnitMap q).2) < q.1) :
    dampingProfile height f b S σ tm e =ᶠ[𝓝 q] fun z ↦ f (dampingUnitMap z) +
      dampingCutoff e z.1 * (b (dampingUnitMap z) - f (dampingUnitMap z)) := by
  have hc : ContinuousAt (fun z : P ↦ height (tm, (dampingUnitMap z).2)) q :=
    h.height_smooth.continuous.continuousAt.comp
      (continuousAt_const.prodMk (contDiffAt_dampingUnitMap hq).continuousAt.snd)
  filter_upwards [hc.eventually_lt continuousAt_fst hκ] with z hz
  unfold dampingProfile
  rw [ite_eq_left hz]

/-- On the slab the profile is the continued phase, up to the cutoff. -/
theorem eventuallyEq_slab {q : P} (hq : q.2.2 ≠ 0) {t : ℝ} (ht : t ∈ Ioo a D)
    (hκ : height (t, (dampingUnitMap q).2) = q.1) :
    dampingProfile height f b S σ tm e =ᶠ[𝓝 q] fun z ↦ f (dampingUnitMap z) +
      dampingCutoff e z.1 *
        (σ * S (dampingTime height (dampingUnitMap z), (dampingUnitMap z).2)) := by
  have hN := (contDiffAt_dampingUnitMap hq).continuousAt
  have hq' : dampingUnitMap q = (height (t, (dampingUnitMap q).2), (dampingUnitMap q).2) :=
    Prod.ext hκ.symm rfl
  obtain ⟨hτ, hinv⟩ := contDiffAt_dampingTime h.height_smooth h.height_rate
    (t, (dampingUnitMap q).2)
  have hτt := dampingTime_height h.height_smooth h.height_rate (t, (dampingUnitMap q).2)
  rw [← hq'] at hτ hinv hτt
  have h₁ : ∀ᶠ z in 𝓝 q, dampingTime height (dampingUnitMap z) ∈ Ioo a D := by
    refine (hτ.continuousAt.comp hN).eventually (isOpen_Ioo.mem_nhds ?_)
    change dampingTime height (dampingUnitMap q) ∈ Ioo a D
    rw [hτt]
    exact ht
  filter_upwards [h₁, hN.eventually hinv] with z hz hz'
  unfold dampingProfile
  split_ifs with hlt
  · let n := dampingUnitMap z
    let s := dampingTime height n
    have hs : height (s, n.2) = z.1 := hz'
    have hst : s < tm := by
      by_contra hn
      have := (strictAnti_damping_height h.height_smooth h.height_rate n.2).antitone (not_lt.mp hn)
      change height (s, n.2) ≤ height (tm, n.2) at this
      rw [hs] at this
      exact (hlt.trans_le this).false
    have ho := h.overlap s ⟨hz.1, hst.trans h.lt_overlap⟩ z.2.1 (finiteAcousticDirection z.2.2)
    have hn : n = (height (s, n.2), n.2) := Prod.ext hs.symm rfl
    have ho' : f n + σ * S (s, n.2) = b n := by
      rw [hn]
      exact ho
    rw [← ho', add_sub_cancel_left]
  · rfl

/-- Below the cut the profile is the comparison potential. -/
theorem eventuallyEq_lower {q : P} (hκ : q.1 < -(1 / 4) - 2 * e) :
    dampingProfile height f b S σ tm e =ᶠ[𝓝 q] fun z ↦ f (dampingUnitMap z) := by
  filter_upwards [continuousAt_fst.eventually (Iio_mem_nhds hκ)] with z hz
  unfold dampingProfile
  rw [dampingCutoff_eq_zero h.cut_pos (le_of_lt hz), zero_mul, add_zero]

/-- A height between those of two graphs is attained between them. -/
theorem exists_time {s₁ s₂ κ : ℝ} (hs : s₁ ≤ s₂) (e' : E) (h₁ : κ ≤ height (s₁, e'))
    (h₂ : height (s₂, e') < κ) : ∃ t ∈ Ico s₁ s₂, height (t, e') = κ := by
  have hc : ContinuousOn (fun t : ℝ ↦ height (t, e')) (Icc s₁ s₂) :=
    (h.height_smooth.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
  obtain ⟨t, ht, hκ⟩ := intermediate_value_Icc' hs hc ⟨h₂.le, h₁⟩
  refine ⟨t, ⟨ht.1, lt_of_le_of_ne ht.2 fun he ↦ ?_⟩, hκ⟩
  rw [he] at hκ
  exact h₂.ne hκ

/-- The profile is as regular as its pieces off the polar axis. -/
theorem contDiffAt_profile {n : ℕ} (hf : ContDiff ℝ ∞ f) (hb : ContDiff ℝ n b)
    (hS : ∀ z : P, z.1 ∈ Ioo a D → z.2.2 ≠ 0 → ContDiffAt ℝ n S z) {q : P} (hq : q.2.2 ≠ 0) :
    ContDiffAt ℝ n (dampingProfile height f b S σ tm e) q := by
  have hN : ContDiffAt ℝ n dampingUnitMap q := (contDiffAt_dampingUnitMap hq).of_le (by simp)
  have hfN : ContDiffAt ℝ n (fun z ↦ f (dampingUnitMap z)) q :=
    ((hf.of_le (by simp)).contDiffAt).comp q hN
  have hbN : ContDiffAt ℝ n (fun z ↦ b (dampingUnitMap z)) q := hb.contDiffAt.comp q hN
  have hχ : ContDiffAt ℝ n (fun z : P ↦ dampingCutoff e z.1) q :=
    (((contDiff_dampingCutoff e).of_le (by simp)).comp contDiff_fst).contDiffAt
  rcases lt_or_ge (height (tm, (dampingUnitMap q).2)) q.1 with hκ | hκ
  · exact (hfN.add (hχ.mul (hbN.sub hfN))).congr_of_eventuallyEq (h.eventuallyEq_upper hq hκ)
  rcases lt_or_ge (height (D, (dampingUnitMap q).2)) q.1 with hκ' | hκ'
  · obtain ⟨t, ht, hte⟩ := h.exists_time (h.lt_overlap.le.trans h.overlap_le) _ hκ hκ'
    have htI : t ∈ Ioo a D := ⟨h.start_lt.trans_le ht.1, ht.2⟩
    have hq' : dampingUnitMap q = (height (t, (dampingUnitMap q).2), (dampingUnitMap q).2) :=
      Prod.ext hte.symm rfl
    have hτ := (contDiffAt_dampingTime h.height_smooth h.height_rate (t, (dampingUnitMap q).2)).1
    have hτt := dampingTime_height h.height_smooth h.height_rate (t, (dampingUnitMap q).2)
    rw [← hq'] at hτ hτt
    have hΦ : ContDiffAt ℝ n (fun z ↦ ((dampingTime height (dampingUnitMap z),
        (dampingUnitMap z).2) : P)) q :=
      ((hτ.of_le (by simp)).comp q hN).prodMk hN.snd
    have hne : (dampingUnitMap q).2.2 ≠ 0 := norm_ne_zero_iff.mp (by
      rw [show ‖(dampingUnitMap q).2.2‖ = 1 from mem_sphere_zero_iff_norm.mp
        (finiteAcousticDirection q.2.2).property]
      exact one_ne_zero)
    have hSq : ContDiffAt ℝ n S (dampingTime height (dampingUnitMap q), (dampingUnitMap q).2) :=
      hS _ (by rw [hτt]; exact htI) hne
    exact (hfN.add (hχ.mul (contDiffAt_const.mul (hSq.comp q hΦ)))).congr_of_eventuallyEq
      (h.eventuallyEq_slab hq htI hte)
  · refine hfN.congr_of_eventuallyEq (h.eventuallyEq_lower ?_)
    have h₁ := hκ'.trans (h.stop q.2.1 (finiteAcousticDirection q.2.2))
    linarith only [h₁, h.cut_pos]

omit h in
/-- The parameter of the graph through a point is periodic in the angles. -/
theorem dampingTime_periodic (hh : ContDiff ℝ ∞ height)
    (hrate : ∀ x : P, fderiv ℝ height x (1, (0, 0), 0) < 0) (hhp : AcousticPhysicalPeriodic height) :
    AcousticPhysicalPeriodic (dampingTime height) := by
  intro i q
  let p := acousticPhysicalAnglePeriod i
  have hp : p.1 = 0 := rfl
  by_cases hq : ∃ z : P, (height z, z.2) = q
  · obtain ⟨z, rfl⟩ := hq
    have hz : ((height z, z.2) : P) + p = (height (z + p), (z + p).2) :=
      Prod.ext ((add_zero _).trans (hhp i z).symm) rfl
    rw [show ((height z, z.2) : P) + acousticPhysicalAnglePeriod i = _ from hz,
      dampingTime_height hh hrate, dampingTime_height hh hrate]
    exact add_zero _
  · have hq' : ¬ ∃ z : P, (height z, z.2) = q + p := by
      rintro ⟨z, hz⟩
      refine hq ⟨z - p, ?_⟩
      have h₁ : height (z - p) = height z := by
        have h := hhp i (z - p)
        rwa [sub_add_cancel, eq_comm] at h
      refine Prod.ext ?_ ?_
      · change height (z - p) = q.1
        rw [h₁]
        exact (congrArg Prod.fst hz).trans (add_zero _)
      · change z.2 - p.2 = q.2
        rw [show z.2 = q.2 + p.2 from congrArg Prod.snd hz, add_sub_cancel_right]
    unfold dampingTime
    have h₁ : Function.invFun (dampingGraphMap height) q = _ := Function.invFun_neg hq
    have h₂ : Function.invFun (dampingGraphMap height) (q + acousticPhysicalAnglePeriod i) = _ :=
      Function.invFun_neg hq'
    rw [h₁, h₂]

omit h in
theorem dampingUnitMap_add_period (i : Fin 2) (q : P) :
    dampingUnitMap (q + acousticPhysicalAnglePeriod i) =
      dampingUnitMap q + acousticPhysicalAnglePeriod i := by
  have hy : (q + acousticPhysicalAnglePeriod i).2.2 = q.2.2 := add_zero _
  unfold dampingUnitMap
  rw [hy]
  exact Prod.ext rfl (Prod.ext rfl (add_zero _).symm)

/-- The profile is periodic in the angles. -/
theorem profile_periodic (hhp : AcousticPhysicalPeriodic height) (hf : AcousticPhysicalPeriodic f)
    (hb : AcousticPhysicalPeriodic b) (hS : AcousticPhysicalPeriodic S) :
    AcousticPhysicalPeriodic (dampingProfile height f b S σ tm e) := by
  intro i q
  have h₀ : (q + acousticPhysicalAnglePeriod i).1 = q.1 := add_zero _
  have h₁ : ((tm, (dampingUnitMap q + acousticPhysicalAnglePeriod i).2) : P) =
      (tm, (dampingUnitMap q).2) + acousticPhysicalAnglePeriod i :=
    Prod.ext (add_zero _).symm rfl
  have h₂ (s : ℝ) : ((s, (dampingUnitMap q + acousticPhysicalAnglePeriod i).2) : P) =
      (s, (dampingUnitMap q).2) + acousticPhysicalAnglePeriod i :=
    Prod.ext (add_zero _).symm rfl
  unfold dampingProfile
  rw [dampingUnitMap_add_period, h₀, h₁, hhp i, hf i, hb i,
    dampingTime_periodic h.height_smooth h.height_rate hhp i, h₂, hS i]

end DampingPieces

end NLW
