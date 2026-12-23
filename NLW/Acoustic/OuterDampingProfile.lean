module

public import NLW.Acoustic.OuterDampingClose
public import NLW.Acoustic.OuterDampingTimeLower
import NLW.Acoustic.OuterDampingLimit
import NLW.Acoustic.OuterDampingStart
import all NLW.Acoustic.OuterDampingRealize
import all NLW.Acoustic.OuterDampingPullback
import all NLW.Acoustic.OuterDampingPatchwork
import all NLW.Acoustic.OuterDampingTime
import all NLW.Acoustic.FinitePhysicalTensorSolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The damped profiles on the continuation interval

Section 6.3, continuation of the exact phase, and the limit `δ → 0` in Corollary 6.4. At one damping
the glued evolution starts as the array of the interior phase and stays on the graphs until the last
one, which lies beyond the light cone. The interior phase and the continued phase form one profile.
This file builds the profile; the scaled equation is not treated here.
-/

public section

noncomputable section

open Filter Metric Set
open scoped ContDiff Matrix Topology

namespace NLW

local notation "P" => AcousticPhysicalSectionPoint
local notation "X" => OuterTorus × UnitSphere
local notation "L" => ShiftedAcousticTangentialLetter
local notation "Vec" => Fin 6 → ℝ

local instance instCompactSpaceUnitSphereOuterDampingProfile : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

variable {k : ℕ} {ε α ℓ J a D : ℝ} {Ω : ℝ × ℝ} {u : OuterDampingUndamped k ε α ℓ J a D Ω}
  {f : P → ℝ} {base : ℝ → P → ℝ} {low high cap cap' η₀ : ℝ} {m r : ℕ}

/-- The last graph lies below the light cone by a fixed amount. -/
theorem OuterDampingUndamped.exists_stop_gap (u : OuterDampingUndamped k ε α ℓ J a D Ω)
    (hstop : ∀ (θ : ℝ × ℝ) (y : UnitSphere), u.height (D, θ, (y : Space)) < -(1 / 4)) :
    ∃ e > (0 : ℝ), ∀ (θ : ℝ × ℝ) (y : UnitSphere),
      u.height (D, θ, (y : Space)) ≤ -(1 / 4) - 3 * e := by
  let Q : Set ((ℝ × ℝ) × UnitSphere) := (Icc 0 1 ×ˢ Icc 0 1) ×ˢ univ
  have hQ : IsCompact Q := (isCompact_Icc.prod isCompact_Icc).prod isCompact_univ
  have hQn : Q.Nonempty := ⟨((0, 0), ⟨EuclideanSpace.single 0 1, by simp⟩),
    ⟨⟨by simp, by simp⟩, mem_univ _⟩⟩
  have hc : Continuous fun q : (ℝ × ℝ) × UnitSphere ↦ u.height (D, q.1, (q.2 : Space)) :=
    u.height_smooth.continuous.comp (continuous_const.prodMk
      (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)))
  obtain ⟨q, -, hq⟩ := hQ.exists_isMaxOn hQn hc.continuousOn
  have hqs := hstop q.1 q.2
  refine ⟨(-(1 / 4) - u.height (D, q.1, (q.2 : Space))) / 3, by linarith only [hqs],
    fun θ y ↦ ?_⟩
  obtain ⟨θ', hθ', he⟩ := exists_angle_representative
    (g := fun θ : ℝ × ℝ ↦ u.height (D, θ, (y : Space)))
    (fun s ↦ acousticPhysicalPeriodic_firstAngle u.height_periodic D s y)
    (fun r ↦ acousticPhysicalPeriodic_secondAngle u.height_periodic D r y) θ
  have hm : u.height (D, θ', (y : Space)) ≤ u.height (D, q.1, (q.2 : Space)) :=
    hq (show (θ', y) ∈ Q from ⟨hθ', mem_univ _⟩)
  rw [show u.height (D, θ, (y : Space)) = u.height (D, θ', (y : Space)) from he]
  linarith only [hm]

/-- The first component of the lift of a path of sections is periodic. -/
theorem dampingLift_periodic (S : ℝ → C(X, Vec)) :
    AcousticPhysicalPeriodic (fun z ↦ dampingLift S z 0) := by
  intro i q
  have h₀ : (q + acousticPhysicalAnglePeriod i).1 = q.1 := add_zero _
  have hy : (q + acousticPhysicalAnglePeriod i).2.2 = q.2.2 := add_zero _
  have hθ : (((q + acousticPhysicalAnglePeriod i).2.1.1 : ℝ) : UnitAddCircle) =
      (q.2.1.1 : UnitAddCircle) ∧ (((q + acousticPhysicalAnglePeriod i).2.1.2 : ℝ) :
        UnitAddCircle) = (q.2.1.2 : UnitAddCircle) := by
    refine Fin.cases ⟨?_, ?_⟩ (fun j ↦ ⟨?_, ?_⟩) i
    · exact AddCircle.coe_add_period 1 q.2.1.1
    · exact congrArg _ (add_zero _)
    · exact congrArg _ (add_zero _)
    · exact AddCircle.coe_add_period 1 q.2.1.2
  change S (q + acousticPhysicalAnglePeriod i).1
    ((((q + acousticPhysicalAnglePeriod i).2.1.1 : UnitAddCircle),
      ((q + acousticPhysicalAnglePeriod i).2.1.2 : UnitAddCircle)),
        finiteAcousticDirection (q + acousticPhysicalAnglePeriod i).2.2) 0 =
    S q.1 (((q.2.1.1 : UnitAddCircle), (q.2.1.2 : UnitAddCircle)),
      finiteAcousticDirection q.2.2) 0
  rw [h₀, hy, hθ.1, hθ.2]

/-- On the unit sphere the lift is the section. -/
theorem dampingLift_unit (S : ℝ → C(X, Vec)) {z : P} (hz : ‖z.2.2‖ = 1) :
    dampingLift S z = S z.1 (((z.2.1.1 : UnitAddCircle), (z.2.1.2 : UnitAddCircle)),
      ⟨z.2.2, mem_sphere_zero_iff_norm.mpr hz⟩) :=
  finiteAcousticAmbientLift_unit (S z.1) z.2.1 ⟨z.2.2, mem_sphere_zero_iff_norm.mpr hz⟩

/-- Section 6.3: the glued evolution is the array of the interior phase on a short part of the slab.
-/
theorem DampingCaps.Glued.exists_start {C : DampingCaps u f base cap' η₀ m r} {δ : ℝ}
    {G : List L → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)} (h : C.Glued δ G V)
    (I : OuterDampingInterior u low high cap base) (hle : cap' ≤ cap) (hk : 4 ≤ k) (hr : 1 ≤ r)
    (hf : ContDiff ℝ ∞ f) (hfp : AcousticPhysicalPeriodic f) (hδ : δ ∈ Icc 0 cap') :
    ∃ t₁ ∈ Ioc a D, ∀ t ∈ Icc a t₁, ∀ (θ : ℝ × ℝ) (y : UnitSphere),
      G [] t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        dampingArray ε J Ω u.height (base δ) f (t, (θ, (y : Space))) := by
  choose t₁ ht₁ hagree using fun i ↦ I.eq_base_near_start hk hf hfp ⟨hδ.1, hδ.2.trans hle⟩
    (C.pole i) (C.clamp_smooth i) (C.clamp_mem i) (C.clamp_eq i) (C.background_eq i) hr
    (C.evolution i δ hδ) (C.initial_eq i δ hδ) (C.flux_bound i δ hδ)
  obtain ⟨i₀, -⟩ := C.cover ⟨EuclideanSpace.single 0 1, by simp⟩
  have hne : Nonempty (Fin C.count) := ⟨i₀⟩
  obtain ⟨j, hj⟩ := Finite.exists_min t₁
  refine ⟨t₁ j, ht₁ j, fun t ht θ y ↦ ?_⟩
  obtain ⟨i, hi⟩ := C.cover y
  have htI : t ∈ Icc a D := ⟨ht.1, ht.2.trans (ht₁ j).2⟩
  have h₁ := h.words_eq [] (Nat.zero_le _) i t htI
    (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) hi
  have h₂ := hagree i t ⟨ht.1, ht.2.trans (hj i)⟩ θ y hi
  exact h₁.trans h₂

/-- The scale of the potential in the outgoing normalization. -/
private theorem damping_scale_ne_zero (hε : ε ≠ 0) :
    FiniteGraphNormalization.outgoing.potentialVariationScale ε ≠ 0 := by
  simp [FiniteGraphNormalization.potentialVariationScale, hε]

/-- The glued evolution and the interior phase form the data of a profile. -/
theorem DampingCaps.Glued.exists_pieces {C : DampingCaps u f base cap' η₀ m r} {δ : ℝ}
    {G : List L → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)} (h : C.Glued δ G V)
    (I : OuterDampingInterior u low high cap base) (hle : cap' ≤ cap) (hk : 4 ≤ k) (hr : 1 ≤ r)
    (hf : ContDiff ℝ ∞ f) (hfp : AcousticPhysicalPeriodic f) (hδ : δ ∈ Icc 0 cap') {e : ℝ}
    (he : 0 < e) (hstop : ∀ (θ : ℝ × ℝ) (y : UnitSphere),
      u.height (D, θ, (y : Space)) ≤ -(1 / 4) - 3 * e) :
    ∃ tm t₁, DampingPieces u.height f (base δ) (fun z ↦ dampingLift (G []) z 0)
      (FiniteGraphNormalization.outgoing.potentialVariationScale ε) a tm t₁ D e := by
  obtain ⟨t₁, ⟨hat₁, ht₁D⟩, hG⟩ := h.exists_start I hle hk hr hf hfp hδ
  refine ⟨(a + t₁) / 2, t₁, u.height_smooth, u.height_rate, by linarith only [hat₁],
    by linarith only [hat₁], ht₁D, he, hstop, fun t ht θ y ↦ ?_⟩
  have h₁ : dampingLift (G []) (t, θ, (y : Space)) 0 =
      (FiniteGraphNormalization.outgoing.potentialVariationScale ε)⁻¹ *
        (base δ (u.height (t, θ, (y : Space)), θ, (y : Space)) -
          f (u.height (t, θ, (y : Space)), θ, (y : Space))) := by
    have h₂ : dampingLift (G []) (t, θ, (y : Space)) =
        dampingArray ε J Ω u.height (base δ) f (t, (θ, (y : Space))) :=
      (finiteAcousticAmbientLift_unit (G [] t) θ y).trans (hG t (Ioo_subset_Icc_self ht) θ y)
    rw [h₂]
    rfl
  rw [h₁, mul_inv_cancel_left₀ (damping_scale_ne_zero u.eps_pos.ne'), add_sub_cancel]

section Pieces

variable {C : DampingCaps u f base cap' η₀ m r} {δ : ℝ}
  {G : List L → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)} {b : P → ℝ} {tm t₁ e : ℝ}

/-- The profile built from the glued evolution `G` and the interior phase `b`. -/
@[expose] def dampingContinued (u : OuterDampingUndamped k ε α ℓ J a D Ω) (f b : P → ℝ)
    (G : List L → ℝ → C(X, Vec)) (tm e : ℝ) : P → ℝ :=
  dampingProfile u.height f b (fun z ↦ dampingLift (G []) z 0)
    (FiniteGraphNormalization.outgoing.potentialVariationScale ε) tm e

/-- Near the points of the slab with heights above `-1/4` the profile is read
from the glued evolution. -/
theorem DampingPieces.eventually_reads
    (hp : DampingPieces u.height f b (fun z ↦ dampingLift (G []) z 0)
      (FiniteGraphNormalization.outgoing.potentialVariationScale ε) a tm t₁ D e)
    (h : C.Glued δ G V) (hr : 2 ≤ r) (hf : ContDiff ℝ ∞ f) (hδ : δ ∈ Icc 0 cap')
    (hb : ContDiff ℝ 2 b) {t : ℝ} (ht : t ∈ Ioo a D) (θ : ℝ × ℝ) (y : UnitSphere)
    (hκ : -(1 / 4) < u.height (t, θ, (y : Space))) :
    ∀ᶠ z in 𝓝 ((t, θ, (y : Space)) : P), DampingReads u f G (dampingContinued u f b G tm e) z := by
  have hyn : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  have hy0 : (y : Space) ≠ 0 := norm_ne_zero_iff.mp (by rw [hyn]; exact one_ne_zero)
  have e₁ : ∀ᶠ z : P in 𝓝 (t, θ, (y : Space)), z.1 ∈ Ioo a D :=
    continuous_fst.continuousAt.eventually (isOpen_Ioo.mem_nhds ht)
  have e₂ : ∀ᶠ z : P in 𝓝 (t, θ, (y : Space)), z.2.2 ≠ 0 :=
    (isOpen_ne_fun continuous_snd.snd continuous_const).mem_nhds hy0
  have e₃ : ∀ᶠ z : P in 𝓝 (t, θ, (y : Space)), -(1 / 4) < u.height z :=
    u.height_smooth.continuous.continuousAt.eventually (Ioi_mem_nhds hκ)
  filter_upwards [e₁, e₂, e₃] with z hz hz0 hzκ
  constructor
  · refine hp.contDiffAt_profile (n := 2) hf hb (fun w hw hw0 ↦ ?_) hz0
    have h' := (h.contDiffAt_lift hf hδ (q := w) hw hw0).of_le
      (show ((2 : ℕ) : ℕ∞ω) ≤ r by exact_mod_cast hr)
    exact contDiffAt_pi.mp h' 0
  · intro hn
    have hN : dampingUnitMap (u.height z, z.2) = (u.height z, z.2) := dampingUnitMap_of_norm hn
    have hsl := (hp.eventuallyEq_slab (q := (u.height z, z.2)) hz0 hz (by rw [hN])).eq_of_nhds
    refine hsl.trans ?_
    have hτ : dampingTime u.height (u.height z, z.2) = z.1 :=
      dampingTime_height u.height_smooth u.height_rate z
    simp only [hN, hτ]
    rw [dampingCutoff_eq_one hp.cut_pos (by linarith only [hzκ, hp.cut_pos]), one_mul]
    exact congrArg (fun v : Vec ↦ f (u.height z, z.2) +
      FiniteGraphNormalization.outgoing.potentialVariationScale ε * v 0)
        (dampingLift_unit (G []) (z := z) hn)

/-- At nonnegative heights not below the first graph the profile is the interior phase. -/
theorem DampingPieces.eventuallyEq_interior
    (hp : DampingPieces u.height f b (fun z ↦ dampingLift (G []) z 0)
      (FiniteGraphNormalization.outgoing.potentialVariationScale ε) a tm t₁ D e)
    {κ : ℝ} (θ : ℝ × ℝ) (y : UnitSphere) (hκ : u.height (a, θ, (y : Space)) ≤ κ)
    (hκ₀ : 0 ≤ κ) :
    dampingContinued u f b G tm e =ᶠ[𝓝 (κ, θ, (y : Space))] fun z ↦ b (dampingUnitMap z) := by
  have hy0 : (y : Space) ≠ 0 := norm_ne_zero_iff.mp (by
    rw [mem_sphere_zero_iff_norm.mp y.property]
    exact one_ne_zero)
  have hlt : u.height (tm, (dampingUnitMap (κ, θ, (y : Space))).2) < κ := by
    rw [dampingUnitMap_coe]
    exact (strictAnti_damping_height u.height_smooth u.height_rate (θ, (y : Space))
      hp.start_lt).trans_le hκ
  have hc : ∀ᶠ z : P in 𝓝 (κ, θ, (y : Space)), -(1 / 4) - e < z.1 :=
    continuous_fst.continuousAt.eventually (Ioi_mem_nhds (by
      change -(1 / 4) - e < κ
      linarith only [hκ₀, hp.cut_pos]))
  filter_upwards [hp.eventuallyEq_upper (q := (κ, θ, (y : Space))) hy0 hlt, hc] with z hz hzc
  refine hz.trans ?_
  rw [dampingCutoff_eq_one hp.cut_pos hzc.le, one_mul, add_sub_cancel]

/-- A height between `-1/4` and the first graph is attained on the slab. -/
theorem DampingPieces.exists_slab_time
    (hp : DampingPieces u.height f b (fun z ↦ dampingLift (G []) z 0)
      (FiniteGraphNormalization.outgoing.potentialVariationScale ε) a tm t₁ D e)
    {κ : ℝ} (θ : ℝ × ℝ) (y : UnitSphere)
    (hκ : κ ∈ Ico (-(1 / 4)) (u.height (a, θ, (y : Space)))) :
    ∃ t ∈ Ioo a D, u.height (t, θ, (y : Space)) = κ := by
  obtain ⟨t, ht, he⟩ := hp.exists_time (s₁ := a) (s₂ := D) (κ := κ)
    (hp.start_lt.le.trans (hp.lt_overlap.le.trans hp.overlap_le)) (θ, (y : Space)) hκ.2.le (by
      have h₁ := hp.stop θ y
      linarith only [h₁, hκ.1, hp.cut_pos])
  refine ⟨t, ⟨lt_of_le_of_ne ht.1 fun ha ↦ ?_, ht.2⟩, he⟩
  rw [← ha] at he
  exact hκ.2.ne he.symm

end Pieces

end NLW
