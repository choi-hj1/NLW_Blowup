module

public import NLW.Acoustic.OuterDampingPatchwork
public import NLW.Acoustic.AcousticEndpointPatch
import NLW.Acoustic.OuterDampingClose
import all NLW.Acoustic.OuterDampingClose
import all NLW.Acoustic.OuterDampingTime
import all NLW.Acoustic.FinitePhysicalTensorSolution
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith

/-! # A global function which extends an exact phase

Section 6.3. The exact phase is defined on the graphs of a foliation and at unit directions. It
equals the interior phase on the first graphs. The two are extended to one function of finite order
on the whole lifted section. The profile is homogeneous of degree zero in the direction away from
the polar axis. The global extension also includes a radial cutoff, equals the interior phase above
the graphs, and is cut off in the parameter of the graphs beyond the light cone.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "P" => AcousticPhysicalSectionPoint
local notation "E" => (ℝ × ℝ) × Space

/-- The data of the extension. The phase `U` is regular on the graphs with
parameters between `ta` and `D₂`, the interior phase `S` above the graph
`tm`, and they agree on the graphs between `ta` and `tb`. The cutoff lies
between the graphs `D₁` and `D₃`. -/
structure DampingExtension (height U S : P → ℝ) (ta tm tb D₁ D₃ D₂ : ℝ) (k : ℕ) : Prop where
  height_smooth : ContDiff ℝ ∞ height
  height_rate : ∀ x : P, fderiv ℝ height x (1, (0, 0), 0) < 0
  start_lt : ta < tm
  lt_overlap : tm < tb
  overlap_le : tb ≤ D₁
  cut_lt : D₁ < D₃
  lt_stop : D₃ < D₂
  phase_smooth : ∀ t ∈ Ioo ta D₂, ∀ (θ : ℝ × ℝ) (y : UnitSphere),
    ContDiffAt ℝ k U (height (t, θ, (y : Space)), θ, (y : Space))
  interior_smooth : ∀ (θ : ℝ × ℝ) (y : UnitSphere) (κ : ℝ),
    height (tm, θ, (y : Space)) < κ → ContDiffAt ℝ k S (κ, θ, (y : Space))
  overlap : ∀ t ∈ Ioo ta tb, ∀ (θ : ℝ × ℝ) (y : UnitSphere),
    U (height (t, θ, (y : Space)), θ, (y : Space)) =
      S (height (t, θ, (y : Space)), θ, (y : Space))

/-- The extension off the polar axis. -/
def dampingExtendProfile (height U S : P → ℝ) (tm D₁ D₃ D₂ : ℝ) (q : P) : ℝ :=
  if height (tm, (dampingUnitMap q).2) < q.1 then S (dampingUnitMap q)
  else if height (D₂, (dampingUnitMap q).2) < q.1 then
    (1 - acousticRamp D₁ D₃ (dampingTime height (dampingUnitMap q))) * U (dampingUnitMap q)
  else 0

/-- The global extension: the function above, cut off near the polar axis. -/
def dampingExtendGraph (height U S : P → ℝ) (tm D₁ D₃ D₂ : ℝ) (q : P) : ℝ :=
  acousticRamp (1 / 4) (1 / 2) (‖q.2.2‖ ^ 2) * dampingExtendProfile height U S tm D₁ D₃ D₂ q

namespace DampingExtension

variable {height U S : P → ℝ} {ta tm tb D₁ D₃ D₂ : ℝ} {k : ℕ}
  (h : DampingExtension height U S ta tm tb D₁ D₃ D₂ k)

include h

private theorem tm_lt_D₁ : tm < D₁ := h.lt_overlap.trans_le h.overlap_le

/-- Above the graph `tm` the extension is the interior phase. -/
theorem eventuallyEq_upper {q : P} (hq : q.2.2 ≠ 0)
    (hκ : height (tm, (dampingUnitMap q).2) < q.1) :
    dampingExtendProfile height U S tm D₁ D₃ D₂ =ᶠ[𝓝 q] fun z ↦ S (dampingUnitMap z) := by
  have hc : ContinuousAt (fun z : P ↦ height (tm, (dampingUnitMap z).2)) q :=
    h.height_smooth.continuous.continuousAt.comp
      (continuousAt_const.prodMk (contDiffAt_dampingUnitMap hq).continuousAt.snd)
  filter_upwards [hc.eventually_lt continuousAt_fst hκ] with z hz
  unfold dampingExtendProfile
  rw [ite_eq_left hz]

/-- On the graphs between `ta` and `D₂` the extension is the phase times the
cutoff. -/
theorem eventuallyEq_slab {q : P} (hq : q.2.2 ≠ 0) {t : ℝ} (ht : t ∈ Ioo ta D₂)
    (hκ : height (t, (dampingUnitMap q).2) = q.1) :
    dampingExtendProfile height U S tm D₁ D₃ D₂ =ᶠ[𝓝 q] fun z ↦
      (1 - acousticRamp D₁ D₃ (dampingTime height (dampingUnitMap z))) * U (dampingUnitMap z) := by
  have hN := (contDiffAt_dampingUnitMap hq).continuousAt
  have hq' : dampingUnitMap q = (height (t, (dampingUnitMap q).2), (dampingUnitMap q).2) :=
    Prod.ext hκ.symm rfl
  obtain ⟨hτ, hinv⟩ := contDiffAt_dampingTime h.height_smooth h.height_rate
    (t, (dampingUnitMap q).2)
  have hτt := dampingTime_height h.height_smooth h.height_rate (t, (dampingUnitMap q).2)
  rw [← hq'] at hτ hinv hτt
  have h₁ : ∀ᶠ z in 𝓝 q, dampingTime height (dampingUnitMap z) ∈ Ioo ta D₂ := by
    refine (hτ.continuousAt.comp hN).eventually (isOpen_Ioo.mem_nhds ?_)
    change dampingTime height (dampingUnitMap q) ∈ Ioo ta D₂
    rw [hτt]
    exact ht
  filter_upwards [h₁, hN.eventually hinv] with z hz hz'
  let n := dampingUnitMap z
  let s := dampingTime height n
  have hs : height (s, n.2) = z.1 := hz'
  have hanti := strictAnti_damping_height h.height_smooth h.height_rate n.2
  unfold dampingExtendProfile
  split_ifs with hlt hlt'
  · have hst : s < tm := by
      by_contra hn
      have h₂ : height (s, n.2) ≤ height (tm, n.2) := hanti.antitone (not_lt.mp hn)
      rw [hs] at h₂
      exact (hlt.trans_le h₂).false
    have ho := h.overlap s ⟨hz.1, hst.trans h.lt_overlap⟩ z.2.1 (finiteAcousticDirection z.2.2)
    have hn : n = (height (s, n.2), n.2) := Prod.ext hs.symm rfl
    have ho' : U n = S n := by
      rw [hn]
      exact ho
    rw [acousticRamp_eq_zero h.cut_lt (hst.trans h.tm_lt_D₁).le, sub_zero, one_mul]
    exact ho'.symm
  · rfl
  · have h₂ : height (D₂, n.2) < height (s, n.2) := hanti hz.2
    rw [hs] at h₂
    exact absurd h₂ hlt'

/-- On and below the graph `D₂` the extension vanishes. -/
theorem eventuallyEq_lower {q : P} (hq : q.2.2 ≠ 0)
    (hκ : q.1 ≤ height (D₂, (dampingUnitMap q).2)) :
    dampingExtendProfile height U S tm D₁ D₃ D₂ =ᶠ[𝓝 q] fun _ ↦ 0 := by
  have hanti (e : E) := strictAnti_damping_height h.height_smooth h.height_rate e
  have hκ₃ : q.1 < height (D₃, (dampingUnitMap q).2) :=
    hκ.trans_lt (hanti (dampingUnitMap q).2 h.lt_stop)
  have hc : ContinuousAt (fun z : P ↦ height (D₃, (dampingUnitMap z).2)) q :=
    h.height_smooth.continuous.continuousAt.comp
      (continuousAt_const.prodMk (contDiffAt_dampingUnitMap hq).continuousAt.snd)
  filter_upwards [continuousAt_fst.eventually_lt hc hκ₃] with z hz
  let n := dampingUnitMap z
  have h₁ : ¬ height (tm, n.2) < z.1 := by
    refine not_lt.mpr (hz.le.trans ?_)
    exact (hanti n.2 (h.tm_lt_D₁.trans h.cut_lt)).le
  unfold dampingExtendProfile
  rw [ite_eq_right h₁]
  split_ifs with hlt
  · -- The point lies between the graphs `D₂` and `D₃`.
    have hcont : ContinuousOn (fun t : ℝ ↦ height (t, n.2)) (Icc D₃ D₂) :=
      (h.height_smooth.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    obtain ⟨t, ht, hte⟩ := intermediate_value_Icc' h.lt_stop.le hcont ⟨hlt.le, hz.le⟩
    have hτ := dampingTime_height h.height_smooth h.height_rate (t, n.2)
    have hn : ((height (t, n.2), n.2) : P) = n := Prod.ext hte rfl
    rw [hn] at hτ
    rw [show dampingTime height (dampingUnitMap z) = t from hτ,
      acousticRamp_eq_one h.cut_lt ht.1, sub_self, zero_mul]
  · rfl

/-- The extension is as regular as the phase off the polar axis. -/
theorem contDiffAt_profile {q : P} (hq : q.2.2 ≠ 0) :
    ContDiffAt ℝ k (dampingExtendProfile height U S tm D₁ D₃ D₂) q := by
  have hN : ContDiffAt ℝ k dampingUnitMap q := (contDiffAt_dampingUnitMap hq).of_le (by simp)
  rcases lt_or_ge (height (tm, (dampingUnitMap q).2)) q.1 with hκ | hκ
  · refine ContDiffAt.congr_of_eventuallyEq ?_ (h.eventuallyEq_upper hq hκ)
    exact (h.interior_smooth q.2.1 (finiteAcousticDirection q.2.2) q.1 hκ).comp q hN
  rcases lt_or_ge (height (D₂, (dampingUnitMap q).2)) q.1 with hκ' | hκ'
  · have htD : tm ≤ D₂ := (h.tm_lt_D₁.trans (h.cut_lt.trans h.lt_stop)).le
    have hcont : ContinuousOn (fun t : ℝ ↦ height (t, (dampingUnitMap q).2)) (Icc tm D₂) :=
      (h.height_smooth.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    obtain ⟨t, ht, hte⟩ := intermediate_value_Icc' htD hcont ⟨hκ'.le, hκ⟩
    have hte' : height (t, (dampingUnitMap q).2) = q.1 := hte
    have htI : t ∈ Ioo ta D₂ := by
      refine ⟨h.start_lt.trans_le ht.1, lt_of_le_of_ne ht.2 fun he ↦ ?_⟩
      rw [he] at hte'
      exact hκ'.ne hte'
    have hq' : dampingUnitMap q = (height (t, (dampingUnitMap q).2), (dampingUnitMap q).2) :=
      Prod.ext hte'.symm rfl
    have hτ := (contDiffAt_dampingTime h.height_smooth h.height_rate (t, (dampingUnitMap q).2)).1
    rw [← hq'] at hτ
    have hr : ContDiffAt ℝ k
        (fun z ↦ acousticRamp D₁ D₃ (dampingTime height (dampingUnitMap z))) q :=
      ((contDiff_acousticRamp D₁ D₃).of_le (by simp)).contDiffAt.comp q
        ((hτ.of_le (by simp)).comp q hN)
    have hU : ContDiffAt ℝ k U (dampingUnitMap q) := by
      rw [hq']
      exact h.phase_smooth t htI q.2.1 (finiteAcousticDirection q.2.2)
    exact ((contDiffAt_const.sub hr).mul (hU.comp q hN)).congr_of_eventuallyEq
      (h.eventuallyEq_slab hq htI hte')
  · exact contDiffAt_const.congr_of_eventuallyEq (h.eventuallyEq_lower hq hκ')

/-- The global extension has `k` derivatives everywhere. -/
theorem contDiff_graph : ContDiff ℝ k (dampingExtendGraph height U S tm D₁ D₃ D₂) := by
  refine contDiff_iff_contDiffAt.mpr fun q ↦ ?_
  have hn : ContDiff ℝ k (fun z : P ↦ ‖z.2.2‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp contDiff_snd.snd
  by_cases hq : q.2.2 = 0
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    have hlt : ‖q.2.2‖ ^ 2 < 1 / 4 := by
      rw [hq, norm_zero]
      norm_num
    filter_upwards [hn.continuous.continuousAt.eventually (Iio_mem_nhds hlt)] with z hz
    unfold dampingExtendGraph
    rw [acousticRamp_eq_zero (by norm_num) (le_of_lt hz), zero_mul]
  · exact (((contDiff_acousticRamp _ _).of_le (by simp)).comp hn).contDiffAt.mul
      (h.contDiffAt_profile hq)

omit h in
/-- Near unit directions the global extension is the profile. -/
theorem graph_eventuallyEq {q : P} (hq : ‖q.2.2‖ = 1) :
    dampingExtendGraph height U S tm D₁ D₃ D₂ =ᶠ[𝓝 q]
      dampingExtendProfile height U S tm D₁ D₃ D₂ := by
  have hn : Continuous (fun z : P ↦ ‖z.2.2‖ ^ 2) := continuous_snd.snd.norm.pow 2
  have hlt : 1 / 2 < ‖q.2.2‖ ^ 2 := by
    rw [hq]
    norm_num
  filter_upwards [hn.continuousAt.eventually (Ioi_mem_nhds hlt)] with z hz
  unfold dampingExtendGraph
  rw [acousticRamp_eq_one (by norm_num) (le_of_lt hz), one_mul]

/-- On the graphs between `ta` and `D₁` the extension is the phase at unit
directions. -/
theorem eventually_eq_phase {t : ℝ} (ht : t ∈ Ioo ta D₁) (θ : ℝ × ℝ) (y : UnitSphere) :
    ∀ᶠ q in 𝓝 ((height (t, θ, (y : Space)), θ, (y : Space)) : P), ‖q.2.2‖ = 1 →
      dampingExtendGraph height U S tm D₁ D₃ D₂ q = U q := by
  let q₀ : P := (height (t, θ, (y : Space)), θ, (y : Space))
  have hyn : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  have hy0 : (y : Space) ≠ 0 := norm_ne_zero_iff.mp (by rw [hyn]; exact one_ne_zero)
  have hN : dampingUnitMap q₀ = q₀ := dampingUnitMap_coe _ θ y
  have htI : t ∈ Ioo ta D₂ := ⟨ht.1, ht.2.trans (h.cut_lt.trans h.lt_stop)⟩
  have hsl := h.eventuallyEq_slab (q := q₀) hy0 htI (by rw [hN])
  have hτ := (contDiffAt_dampingTime h.height_smooth h.height_rate (t, θ, (y : Space))).1
  have hτt := dampingTime_height h.height_smooth h.height_rate (t, θ, (y : Space))
  have hc : ∀ᶠ q in 𝓝 q₀, dampingTime height q < D₁ :=
    hτ.continuousAt.eventually (Iio_mem_nhds (by rw [hτt]; exact ht.2))
  filter_upwards [graph_eventuallyEq (height := height) (U := U) (S := S) (tm := tm) (D₁ := D₁)
    (D₃ := D₃) (D₂ := D₂) (q := q₀) hyn, hsl, hc] with q e₁ e₂ e₃ hq
  rw [e₁, e₂, dampingUnitMap_of_norm hq, acousticRamp_eq_zero h.cut_lt e₃.le, sub_zero, one_mul]

/-- Above the graph `tb` the extension is the interior phase at unit
directions. -/
theorem eq_interior {κ : ℝ} {θ : ℝ × ℝ} {y : UnitSphere}
    (hκ : height (tb, θ, (y : Space)) < κ) :
    dampingExtendGraph height U S tm D₁ D₃ D₂ (κ, θ, (y : Space)) = S (κ, θ, (y : Space)) := by
  let q₀ : P := (κ, θ, (y : Space))
  have hyn : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  have hy0 : (y : Space) ≠ 0 := norm_ne_zero_iff.mp (by rw [hyn]; exact one_ne_zero)
  have hN : dampingUnitMap q₀ = q₀ := dampingUnitMap_coe _ θ y
  rcases lt_or_ge (height (tm, θ, (y : Space))) κ with hm | hm
  · rw [(graph_eventuallyEq (q := q₀) hyn).eq_of_nhds,
      (h.eventuallyEq_upper (q := q₀) hy0 (by rw [hN]; exact hm)).eq_of_nhds, hN]
  · have hcont : ContinuousOn (fun t : ℝ ↦ height (t, θ, (y : Space))) (Icc tm tb) :=
      (h.height_smooth.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    obtain ⟨t, ht, hte⟩ := intermediate_value_Icc' h.lt_overlap.le hcont ⟨hκ.le, hm⟩
    have hte' : height (t, θ, (y : Space)) = κ := hte
    have htb : t < tb := lt_of_le_of_ne ht.2 fun he ↦ by
      rw [he] at hte'
      exact hκ.ne hte'
    have htI : t ∈ Ioo ta tb := ⟨h.start_lt.trans_le ht.1, htb⟩
    have e₁ := (h.eventually_eq_phase ⟨htI.1, htb.trans_le h.overlap_le⟩ θ y).self_of_nhds hyn
    have e₂ := h.overlap t htI θ y
    rw [hte'] at e₁ e₂
    exact e₁.trans e₂

/-- The extension is periodic in the angles. -/
theorem graph_periodic (hhp : AcousticPhysicalPeriodic height) (hU : AcousticPhysicalPeriodic U)
    (hS : AcousticPhysicalPeriodic S) :
    AcousticPhysicalPeriodic (dampingExtendGraph height U S tm D₁ D₃ D₂) := by
  intro i q
  have h₀ : (q + acousticPhysicalAnglePeriod i).1 = q.1 := add_zero _
  have h₁ : (q + acousticPhysicalAnglePeriod i).2.2 = q.2.2 := add_zero _
  have h₂ (s : ℝ) : ((s, (dampingUnitMap q + acousticPhysicalAnglePeriod i).2) : P) =
      (s, (dampingUnitMap q).2) + acousticPhysicalAnglePeriod i :=
    Prod.ext (add_zero _).symm rfl
  unfold dampingExtendGraph dampingExtendProfile
  rw [DampingPieces.dampingUnitMap_add_period, h₀, h₁, h₂, h₂, hhp i, hhp i, hU i, hS i,
    DampingPieces.dampingTime_periodic h.height_smooth h.height_rate hhp i]

end DampingExtension

end NLW
