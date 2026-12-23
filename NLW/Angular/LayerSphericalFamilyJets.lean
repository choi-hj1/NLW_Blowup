module

public import NLW.Angular.LayerSphericalOutgoingPrimitive

import NLW.Angular.ChartSourceJets
import NLW.Angular.FrameSupport
import NLW.Angular.InwardStepPhysical
import all NLW.Angular.LayerSphericalOutgoingPrimitive
import Batteries.Tactic.OpenPrivate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform jets of the selected spherical outgoing primitive -/

public section

open Filter Set
open scoped ContDiff Topology BigOperators

namespace NLW

open private outgoingAngularPrimitive_eq_kernel_slice from NLW.Angular.LayerSphericalOutgoingPrimitive

local notation "ChartPoint" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "SpherePoint" => ℝ × (Space × (ℝ × ℝ))

variable {N Λ : ℕ} {aStar J D d : ℝ}

/-- The independent scaled axial coordinate, ambient unit-sphere coordinate, and
common fast phase of the outgoing primitive. The ambient formula provides a smooth
extension at points of the selected sphere. -/
@[expose] noncomputable def layerSphericalOutgoingField
    (P : InwardPacketData N Λ aStar J D d) (ε : ℝ) (q : SpherePoint) : ℝ :=
  layerSphericalOutgoingPrimitive P ε q.1 q.2.1 q.2.2

/-- The outgoing packet coordinates use the projection of the physical point
and the same fast phase translation as the spherical sum. -/
@[expose] noncomputable def layerOutgoingPacketCoordinates (N Λ : ℕ)
    (J ε : ℝ) (c : UnitSphere) (q : SpherePoint) : ChartPoint :=
  let y := frameProjection c (J • q.2.1)
  ((q.1, y), q.2.2 + ((Λ : ℝ) / (10 * (N : ℝ)) / ε) • y)

private theorem layer_outgoing_cutoff_eventually_zero
    (P : InwardPacketData N Λ aStar J D d) (k : Fin P.count) (q : SpherePoint)
    (hk : 4 * D / J < dist q.2.1 (P.centers k : Space)) :
    ∀ᶠ z : SpherePoint in 𝓝 q,
      radialCutoff P.taper_pos P.taper_lt (z.2.1 - (P.centers k : Space)) = 0 := by
  have hc : Continuous (fun z : SpherePoint ↦ dist z.2.1 (P.centers k : Space)) :=
    continuous_snd.fst.dist continuous_const
  filter_upwards [continuousAt_const.eventually_lt hc.continuousAt hk] with z hz
  exact radialCutoff_eq_zero P.taper_pos P.taper_lt (by
    simpa only [dist_eq_norm] using hz.le)

private theorem layer_outgoing_cutoff_unique (P : InwardPacketData N Λ aStar J D d)
    (v : Space) {k l : Fin P.count} (hkl : l ≠ k)
    (hk : dist v (P.centers k : Space) ≤ 4 * D / J) :
    4 * D / J < dist v (P.centers l : Space) := by
  have hsep := P.geometry.outer_separated hkl
  change 20 * (D / J) ≤ dist (P.centers l : Space) (P.centers k : Space) at hsep
  have htri := dist_triangle (P.centers l : Space) v (P.centers k : Space)
  rw [dist_comm (P.centers l : Space) v] at htri
  have hp := P.taper_pos
  rw [mul_div_assoc] at hk hp ⊢
  linarith only [hsep, htri, hp, hk]

private theorem layer_outgoing_facing_of_chord (P : InwardPacketData N Λ aStar J D d)
    (v : UnitSphere) {k : Fin P.count}
    (hk : dist (v : Space) (P.centers k : Space) ≤ 4 * D / J) :
    J • (v : Space) ∈ frameChartHemisphere (P.centers k) J := by
  have hJ : 0 < J := zero_lt_one.trans_le P.radius_ge_one
  have hD : 0 < D := by linarith only [P.chart_pos]
  apply mem_frameChartHemisphere_of_dist_lt hJ (P.centers k) (sphereDilation hJ v)
  change dist (J • (v : Space)) (J • (P.centers k : Space)) < J
  rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hJ.le, ← dist_eq_norm]
  have hb : J * dist (v : Space) (P.centers k : Space) ≤ 4 * D :=
    by rw [mul_comm J]; exact (le_div_iff₀ hJ).mp hk
  exact hb.trans_lt (by linarith only [hD, P.chart_inside])

/-- On the common time slab, the germ of the spherical sum is either zero or the
untapered primitive of a single packet in its facing hemisphere. The active
packet has a transported footpoint in its actual envelope support. -/
theorem exists_layer_spherical_outgoing_germ (hN : 1 ≤ N) (hΛ : 0 < Λ) :
    ∃ δ > 0, ∀ {aStar J D d : ℝ} (P : InwardPacketData N Λ aStar J D d),
      20 ≤ D → ∀ (ε x : ℝ) (v : UnitSphere) (θ : ℝ × ℝ),
        1 + ε * x ∈ Icc (-1 : ℝ) (1 + δ) →
        let q : SpherePoint := (x, v, θ)
        (layerSphericalOutgoingField P ε =ᶠ[𝓝 q] 0) ∨
        ∃ k : Fin P.count,
          dist (v : Space) (P.centers k : Space) ≤ 4 * D / J ∧
          J • (v : Space) ∈ frameChartHemisphere (P.centers k) J ∧
          (∃ i : AngularIndex N,
            frameProjection (P.centers k) (J • (v : Space)) -
              outgoingIncidentTranslation (angularTemporal N i) (angularWaveVector N Λ i)
                (1 + ε * x) ∈ tsupport (P.envelope k)) ∧
          layerSphericalOutgoingField P ε =ᶠ[𝓝 q]
            layerActualOutgoingPrimitive N Λ (P.envelope k) ε ∘
              layerOutgoingPacketCoordinates N Λ J ε (P.centers k) := by
  obtain ⟨δ, hδ, hplateau⟩ := exists_layer_outgoing_chord_plateau hN hΛ
  refine ⟨δ, hδ, ?_⟩
  intro aStar J D d P hD ε x v θ hx q
  let F := fun k : Fin P.count ↦ layerActualOutgoingPrimitive N Λ (P.envelope k) ε ∘
    layerOutgoingPacketCoordinates N Λ J ε (P.centers k)
  let w := fun k : Fin P.count ↦ fun z : SpherePoint ↦
    radialCutoff P.taper_pos P.taper_lt (z.2.1 - (P.centers k : Space))
  have hsum : layerSphericalOutgoingField P ε = fun z ↦ ∑ k, w k z * F k z := rfl
  by_cases h : ∃ k : Fin P.count, dist (v : Space) (P.centers k : Space) ≤ 4 * D / J
  · obtain ⟨k, hk⟩ := h
    have hfront := layer_outgoing_facing_of_chord P v hk
    have hkill : ∀ᶠ z in 𝓝 q, ∀ l : Fin P.count, l ≠ k → w l z = 0 := by
      apply eventually_all.mpr
      intro l
      by_cases hl : l = k
      · exact Eventually.of_forall fun _ hne ↦ (hne hl).elim
      · exact (layer_outgoing_cutoff_eventually_zero P l q
          (layer_outgoing_cutoff_unique P (v : Space) hl hk)).mono fun _ hz _ ↦ hz
    have hsingle : layerSphericalOutgoingField P ε =ᶠ[𝓝 q] fun z ↦ w k z * F k z := by
      filter_upwards [hkill] with z hz
      rw [hsum]
      change (∑ l, w l z * F l z) = w k z * F k z
      exact Finset.sum_eq_single k (fun l _ hl ↦ by rw [hz l hl, zero_mul])
        (fun hm ↦ (hm (Finset.mem_univ k)).elim)
    let y := frameProjection (P.centers k) (J • (v : Space))
    by_cases hs : ∃ i : AngularIndex N, y -
        outgoingIncidentTranslation (angularTemporal N i) (angularWaveVector N Λ i)
          (1 + ε * x) ∈ tsupport (P.envelope k)
    · obtain ⟨i, hi⟩ := hs
      have hp := hplateau P hD k v i (1 + ε * x) hx hfront hi
      have hw : ∀ᶠ z in 𝓝 q, w k z = 1 := by
        have hpull : Tendsto (fun z : SpherePoint ↦ z.2.1) (𝓝 q) (𝓝 (v : Space)) :=
          continuous_snd.fst.continuousAt
        exact hpull.eventually hp
      right
      refine ⟨k, hk, hfront, ⟨i, hi⟩, hsingle.trans ?_⟩
      filter_upwards [hw] with z hz
      rw [hz, one_mul]
    · have hmiss : layerOutgoingPacketCoordinates N Λ J ε (P.centers k) q ∉
          tsupport (layerActualOutgoingPrimitive N Λ (P.envelope k) ε) := by
        intro hm
        obtain ⟨i, hi⟩ := mem_iUnion.mp
          (tsupport_layerActualOutgoingPrimitive_subset hN hΛ (P.envelope k) ε hm)
        exact hs ⟨i, hi⟩
      have hc : Continuous (layerOutgoingPacketCoordinates N Λ J ε (P.centers k)) := by
        unfold layerOutgoingPacketCoordinates
        simp only [← frameProjectionCLM_apply]
        fun_prop
      have hnear := (isClosed_tsupport (layerActualOutgoingPrimitive N Λ (P.envelope k) ε))
        |>.isOpen_compl.mem_nhds hmiss
      have hz : ∀ᶠ z in 𝓝 q, F k z = 0 :=
        (hc.continuousAt.tendsto.eventually hnear).mono
          fun z hz ↦ show layerActualOutgoingPrimitive N Λ (P.envelope k) ε
            (layerOutgoingPacketCoordinates N Λ J ε (P.centers k) z) = 0 from
              image_eq_zero_of_notMem_tsupport hz
      left
      refine hsingle.trans ?_
      filter_upwards [hz] with z hz
      change w k z * F k z = 0
      rw [hz, mul_zero]
  · have hkill : ∀ᶠ z in 𝓝 q, ∀ k : Fin P.count, w k z = 0 :=
      eventually_all.mpr fun k ↦ layer_outgoing_cutoff_eventually_zero P k q
        (lt_of_not_ge fun hk ↦ h ⟨k, hk⟩)
    left
    filter_upwards [hkill] with z hz
    rw [hsum]
    simp only [hz, zero_mul, Finset.sum_const_zero, Pi.zero_apply]


private noncomputable def layerOutgoingPacketCoordinatesCLM (N Λ : ℕ)
    (J ε : ℝ) (c : UnitSphere) : SpherePoint →L[ℝ] ChartPoint :=
  let tail := ContinuousLinearMap.snd ℝ ℝ (Space × (ℝ × ℝ))
  let y := (J • frameProjectionCLM c).comp
    ((ContinuousLinearMap.fst ℝ Space (ℝ × ℝ)).comp tail)
  let θ := (ContinuousLinearMap.snd ℝ Space (ℝ × ℝ)).comp tail
  ((ContinuousLinearMap.fst ℝ ℝ (Space × (ℝ × ℝ))).prod y).prod
    (θ + ((Λ : ℝ) / (10 * (N : ℝ)) / ε) • y)

private theorem layerOutgoingPacketCoordinatesCLM_apply
    (N Λ : ℕ) (J ε : ℝ) (c : UnitSphere) (q : SpherePoint) :
    layerOutgoingPacketCoordinatesCLM N Λ J ε c q =
      layerOutgoingPacketCoordinates N Λ J ε c q := by
  have hproj : frameProjection c (J • q.2.1) = J • frameProjection c q.2.1 := by
    simpa only [frameProjectionCLM_apply] using (frameProjectionCLM c).map_smul J q.2.1
  simp only [layerOutgoingPacketCoordinatesCLM, layerOutgoingPacketCoordinates,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    frameProjectionCLM_apply, hproj]

private theorem iteratedFDeriv_comp_clm_at
    {f : ChartPoint → ℝ} (A : SpherePoint →L[ℝ] ChartPoint) (q : SpherePoint)
    (hf : ContDiffAt ℝ ∞ f (A q)) (j : ℕ) :
    iteratedFDeriv ℝ j (f ∘ A) q =
      (iteratedFDeriv ℝ j f (A q)).compContinuousLinearMap (fun _ ↦ A) := by
  have hj : (j : ℕ∞ω) ≤ ∞ := by simp
  obtain ⟨U, hU, hq, hs⟩ := hf.contDiffOn' hj (by simp)
  rw [insert_eq_of_mem (mem_univ (A q)), univ_inter] at hs
  have hA : IsOpen (A ⁻¹' U) := hU.preimage A.continuous
  have hcomp : ContDiffAt ℝ (j : ℕ∞ω) (f ∘ A) q :=
    (hf.of_le hj).comp q A.contDiff.contDiffAt
  have he := A.iteratedFDerivWithin_comp_right hs hU.uniqueDiffOn hA.uniqueDiffOn hq
    (i := j) le_rfl
  rwa [iteratedFDerivWithin_eq_iteratedFDeriv hU.uniqueDiffOn (hf.of_le hj) hq,
    iteratedFDerivWithin_eq_iteratedFDeriv hA.uniqueDiffOn hcomp hq] at he

private theorem layer_actual_outgoing_primitive_translate (lam : ℝ × ℝ → ℝ)
    (ε : ℝ) (y : ℝ × ℝ) :
    layerActualOutgoingPrimitive N Λ (fun a ↦ lam (a + y)) ε =
      fun z : ChartPoint ↦ layerActualOutgoingPrimitive N Λ lam ε (z + ((0, y), 0)) := by
  funext z
  rcases z with ⟨⟨x, a⟩, θ⟩
  unfold layerActualOutgoingPrimitive
  simp only [Prod.mk_add_mk, add_zero]
  apply Finset.sum_congr rfl
  intro i _
  rw [outgoingAngularPrimitive_eq_kernel_slice i (fun b ↦ lam (b + y)),
    outgoingAngularPrimitive_eq_kernel_slice i lam, sub_add_eq_add_sub]

private theorem exists_outgoing_segment_jets_all_footpoints
    (hN : 2457600 ≤ N) (hΛ : 0 < Λ) {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R)
    (B : ℕ → ℝ) (hB : ∀ j, 0 ≤ B j) :
    ∃ η > 0, ∀ n : ℕ, ∃ C ≥ 0, ∀ (lam : ℝ × ℝ → ℝ), ContDiff ℝ ∞ lam →
      (∀ y, lam y ∈ Icc (0 : ℝ) 1) → (∀ j y, ‖iteratedFDeriv ℝ j lam y‖ ≤ B j) →
      ∀ ε ∈ Ioc (0 : ℝ) η, ∀ (r : ℝ), r ∈ Icc (-L * Real.log ε⁻¹) R →
        ∀ (y θ : ℝ × ℝ), ∀ t ∈ Icc (0 : ℝ) 1,
          let z := ((t * (-ε * r), y), θ)
          ContDiffAt ℝ ∞ (layerActualOutgoingPrimitive N Λ lam ε) z ∧
            LayerMovingJetLE n z (layerActualOutgoingPrimitive N Λ lam ε) C := by
  obtain ⟨η, hη, hjets⟩ := exists_layer_actual_outgoing_primitive_uniform_segment_jets
    hN hΛ hL hR (isCompact_singleton (x := (0 : ℝ × ℝ))) B hB
  refine ⟨η, hη, fun n ↦ ?_⟩
  obtain ⟨C, hC, hj⟩ := hjets n
  refine ⟨C, hC, ?_⟩
  intro lam hlam hrange hbud ε hε r hr y θ t ht z
  have hshift : ContDiff ℝ ∞ (fun a : ℝ × ℝ ↦ a + y) := contDiff_id.add contDiff_const
  obtain ⟨hs, hb⟩ := hj (fun a ↦ lam (a + y)) (hlam.comp hshift) (fun _ ↦ hrange _)
    (fun j a ↦ by rw [iteratedFDeriv_comp_add_right]; exact hbud _ _)
    ε hε ((r, 0), θ) hr (mem_singleton _) t ht
  rw [layer_actual_outgoing_primitive_translate lam ε y] at hs hb
  let q : ChartPoint := ((t * (-ε * r), 0), θ)
  let b : ChartPoint := ((0, y), 0)
  have heq : z + (-b) = q := by
    simp only [z, q, b, Prod.neg_mk, Prod.mk_add_mk, neg_zero, add_zero, add_neg_cancel]
  have hback : ContDiffAt ℝ ∞ (fun a : ChartPoint ↦ a + (-b)) z :=
    contDiffAt_id.add contDiffAt_const
  refine ⟨?_, ?_⟩
  · have hs' : ContDiffAt ℝ ∞ (fun a : ChartPoint ↦
        layerActualOutgoingPrimitive N Λ lam ε (a + b)) (z + (-b)) := by rw [heq]; exact hs
    simpa only [Function.comp_def, add_assoc, neg_add_cancel, add_zero] using hs'.comp z hback
  · intro j hjn
    have h := hb j hjn
    rw [iteratedFDeriv_comp_add_right] at h
    simpa only [Prod.mk_add_mk, add_zero, zero_add] using h

/-- Uniform differentiated spherical bounds on the logarithmic displacement segments.
The directions are supplied individually, so their axial, projected spatial and
translated phase sizes enter once per derivative. The threshold and constants
are independent of the sphere radius, the number of packets and the choice of
family subject to the envelope budgets. -/
theorem exists_layer_spherical_outgoing_family_segment_jets
    (hN : 2457600 ≤ N) (hΛ : 0 < Λ) {L R : ℝ}
    (hL : 0 ≤ L) (hR : 0 ≤ R) (B : ℕ → ℝ) (hB : ∀ j, 0 ≤ B j) :
    ∃ η > 0, ∀ n : ℕ, ∃ C ≥ 0,
      ∀ {aStar J D d : ℝ} (P : InwardPacketData N Λ aStar J D d), 20 ≤ D →
      (∀ k j y, ‖iteratedFDeriv ℝ j (P.envelope k) y‖ ≤ B j) →
      ∀ ε ∈ Ioc (0 : ℝ) η, ∀ (v : UnitSphere) (θ : ℝ × ℝ)
        (r : ℝ), r ∈ Icc (-L * Real.log ε⁻¹) R → ∀ t ∈ Icc (0 : ℝ) 1,
        let q : SpherePoint := (t * (-ε * r), v, θ)
        ContDiffAt ℝ ∞ (layerSphericalOutgoingField P ε) q ∧
          ∃ c : UnitSphere, ∀ j ≤ n, ∀ u : Fin j → SpherePoint,
            ‖iteratedFDeriv ℝ j (layerSphericalOutgoingField P ε) q u‖ ≤
              C * ∏ i, ‖layerOutgoingPacketCoordinates N Λ J ε c (u i)‖ := by
  obtain ⟨δ, hδ, hgerm⟩ :=
    exists_layer_spherical_outgoing_germ (N := N) (Λ := Λ) (by omega) hΛ
  obtain ⟨η, hη, hjets⟩ := exists_outgoing_segment_jets_all_footpoints hN hΛ hL hR B hB
  let K := (1 + L + R) * Real.exp 1
  have hK : 0 < K := by dsimp [K]; positivity
  let γ := min 1 δ / (1 + K)
  have hγ : 0 < γ := div_pos (lt_min zero_lt_one hδ) (by positivity)
  refine ⟨min (min η 1) γ, lt_min (lt_min hη zero_lt_one) hγ, fun n ↦ ?_⟩
  obtain ⟨C, hC, hjet⟩ := hjets n
  refine ⟨C, hC, ?_⟩
  intro aStar J D d P hD hP ε hε v θ r hr t ht q
  have hεη : ε ≤ min η 1 := hε.2.trans (min_le_left _ _)
  have hε₁ : ε ≤ 1 := hεη.trans (min_le_right _ _)
  have hlog : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg ((one_le_inv₀ hε.1).2 hε₁)
  have hr' : |r| ≤ L * Real.log ε⁻¹ + R :=
    abs_le.mpr ⟨by linarith only [hr.1, hR], by linarith only [hr.2, mul_nonneg hL hlog]⟩
  have hrad : ε * (1 + |r|) ≤ K := by
    simpa only [pow_one, Nat.factorial_one, Nat.cast_one, one_mul, K] using
      layerMoving_epsilon_radial_weight_le hε.1 hε₁ hL hR hr' 1
  have hx : |q.1| ≤ K := by
    change |t * (-ε * r)| ≤ K
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hε.1.le, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (mul_nonneg hε.1.le (abs_nonneg _)) ht.2).trans
      ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hε.1.le).trans hrad)
  have htime : 1 + ε * q.1 ∈ Icc (-1 : ℝ) (1 + δ) := by
    have hγ' : ε ≤ γ := hε.2.trans (min_le_right _ _)
    have hb := (le_div_iff₀ (show 0 < 1 + K by positivity)).mp hγ'
    have hsmall : ε * K ≤ min 1 δ := by nlinarith only [hb, hε.1]
    have hax : |ε * q.1| ≤ min 1 δ := by
      rw [abs_mul, abs_of_nonneg hε.1.le]
      exact (mul_le_mul_of_nonneg_left hx hε.1.le).trans hsmall
    exact ⟨by linarith only [(abs_le.mp (hax.trans (min_le_left _ _))).1],
      by linarith only [(abs_le.mp (hax.trans (min_le_right _ _))).2]⟩
  rcases hgerm P hD ε q.1 v θ htime with hz | ⟨k, _, _, _, he⟩
  · have hc : ContDiffAt ℝ ∞ (0 : SpherePoint → ℝ) q := contDiffAt_const
    refine ⟨hc.congr_of_eventuallyEq hz, v, fun j _ u ↦ ?_⟩
    rw [(hz.iteratedFDeriv ℝ j).eq_of_nhds]
    have hzero : iteratedFDeriv ℝ j (0 : SpherePoint → ℝ) q u = 0 := by
      cases j with
      | zero => simp only [iteratedFDeriv_zero_apply, Pi.zero_apply]
      | succ j =>
        change iteratedFDeriv ℝ (j + 1) (fun _ : SpherePoint ↦ (0 : ℝ)) q u = 0
        rw [iteratedFDeriv_succ_const, Pi.zero_apply, zero_apply]
    rw [hzero, norm_zero]
    positivity
  · let A := layerOutgoingPacketCoordinatesCLM N Λ J ε (P.centers k)
    let f := layerActualOutgoingPrimitive N Λ (P.envelope k) ε
    let y := frameProjection (P.centers k) (J • (v : Space))
    have hA : A q = ((t * (-ε * r), y), θ + ((Λ : ℝ) / (10 * (N : ℝ)) / ε) • y) :=
      layerOutgoingPacketCoordinatesCLM_apply N Λ J ε (P.centers k) q
    have heq : layerSphericalOutgoingField P ε =ᶠ[𝓝 q] f ∘ A :=
      he.trans (Eventually.of_forall fun z ↦ congrArg f
        (layerOutgoingPacketCoordinatesCLM_apply N Λ J ε (P.centers k) z).symm)
    have hs : ContDiffAt ℝ ∞ f (A q) ∧ LayerMovingJetLE n (A q) f C := by
      rw [hA]
      exact hjet (P.envelope k) (P.envelope_smooth k) (P.envelope_range k) (hP k)
        ε ⟨hε.1, hεη.trans (min_le_left _ _)⟩
        r hr y (θ + ((Λ : ℝ) / (10 * (N : ℝ)) / ε) • y) t ht
    refine ⟨(hs.1.comp q A.contDiff.contDiffAt).congr_of_eventuallyEq heq,
      P.centers k, fun j hj u ↦ ?_⟩
    rw [(heq.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_comp_clm_at A q hs.1 j,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
    exact ContinuousMultilinearMap.le_mul_prod_of_opNorm_le_of_le (hs.2 j hj) fun i ↦ by
      rw [layerOutgoingPacketCoordinatesCLM_apply]


/-- In the selected phase gauge, a physical spatial direction may be unscaled or
multiplied by any prescribed power of epsilon. Each directional insertion pays
exactly its axial or spatial weight, with no phase loss on a compensated spatial
direction. In particular the logarithmic segment uses axial weight `-t * ε`. -/
theorem exists_layer_spherical_outgoing_family_scaled_jets
    (hN : 2457600 ≤ N) (hΛ : 0 < Λ) {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R)
    (B : ℕ → ℝ) (hB : ∀ j, 0 ≤ B j) :
    ∃ η > 0, ∀ n : ℕ, ∃ C ≥ 0,
      ∀ {aStar J D d : ℝ} (P : InwardPacketData N Λ aStar J D d), 20 ≤ D →
      (∀ k j y, ‖iteratedFDeriv ℝ j (P.envelope k) y‖ ≤ B j) →
      ∀ ε ∈ Ioc (0 : ℝ) η, ∀ (v : UnitSphere) (θ : ℝ × ℝ)
        (r : ℝ), r ∈ Icc (-L * Real.log ε⁻¹) R → ∀ t ∈ Icc (0 : ℝ) 1,
        let q : SpherePoint := (t * (-ε * r), v, θ)
        ContDiffAt ℝ ∞ (layerSphericalOutgoingField P ε) q ∧
          ∃ c : UnitSphere, ∀ j ≤ n, ∀ (ρ σ : Fin j → ℝ) (u : Fin j → SpherePoint),
            let U := fun i : Fin j ↦
              (ρ i * (u i).1, J⁻¹ • (σ i • (u i).2.1),
                (u i).2.2 - ((Λ : ℝ) / (10 * (N : ℝ)) / ε) •
                  (σ i • frameProjection c (u i).2.1))
            ‖iteratedFDeriv ℝ j (layerSphericalOutgoingField P ε) q U‖ ≤
              C * ∏ i, max (|ρ i| * |(u i).1|)
                (max (|σ i| * ‖(u i).2.1‖) ‖(u i).2.2‖) := by
  obtain ⟨η, hη, hjet⟩ := exists_layer_spherical_outgoing_family_segment_jets hN hΛ hL hR B hB
  refine ⟨η, hη, fun n ↦ ?_⟩
  obtain ⟨C, hC, hbound⟩ := hjet n
  refine ⟨C, hC, ?_⟩
  intro aStar J D d P hD hP ε hε v θ r hr t ht q
  obtain ⟨hs, c, hb⟩ := hbound P hD hP ε hε v θ r hr t ht
  refine ⟨hs, c, ?_⟩
  intro j hj ρ σ u U
  refine (hb j hj U).trans (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) ?_) hC)
  intro i _
  have hJ : J ≠ 0 := (zero_lt_one.trans_le P.radius_ge_one).ne'
  have hproj :
      frameProjection c (J • (U i).2.1) = σ i • frameProjection c (u i).2.1 := by
    change frameProjection c (J • (J⁻¹ • (σ i • (u i).2.1))) = _
    rw [smul_smul, mul_inv_cancel₀ hJ, one_smul, ← frameProjectionCLM_apply, map_smul,
      frameProjectionCLM_apply]
  have hn : ‖frameProjection c (u i).2.1‖ ≤ ‖(u i).2.1‖ := by
    rw [← frameProjectionCLM_apply]
    simpa only [one_mul] using
      (frameProjectionCLM c).le_of_opNorm_le (norm_frameProjectionCLM_le_one c) (u i).2.1
  unfold layerOutgoingPacketCoordinates
  rw [hproj]
  change ‖((ρ i * (u i).1, σ i • frameProjection c (u i).2.1),
    (u i).2.2 - ((Λ : ℝ) / (10 * (N : ℝ)) / ε) • (σ i • frameProjection c (u i).2.1) +
      ((Λ : ℝ) / (10 * (N : ℝ)) / ε) • (σ i • frameProjection c (u i).2.1))‖ ≤ _
  rw [sub_add_cancel, Prod.norm_def, Prod.norm_def, max_assoc, Real.norm_eq_abs,
    abs_mul, norm_smul, Real.norm_eq_abs]
  exact max_le_max le_rfl (max_le_max (mul_le_mul_of_nonneg_left hn (abs_nonneg _)) le_rfl)


/-- The balanced packet selection supplies the envelope jets for the uniform
spherical estimate. One choice of families works for every small epsilon and
every derivative order, even when the scales and packet counts vary with the
family index. -/
theorem exists_selected_layer_spherical_outgoing_family_jets
    (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ) {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) :
    ∃ (aStar η : ℝ), 0 < aStar ∧ aStar ≤ 1 ∧ 0 < η ∧
      ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧
        ∀ {ι : Type*} (J D d : ι → ℝ), (∀ i, 1 ≤ d i) → (∀ i, d i ≤ D i) →
          (∀ i, 20 ≤ D i) → (∀ i, 120 * D i ≤ J i) →
          ∃ P : ∀ i, InwardPacketData N Λ aStar (J i) (D i) (d i),
            ∀ i, ∀ ε ∈ Ioc (0 : ℝ) η, ∀ (v : UnitSphere) (θ : ℝ × ℝ)
              (r : ℝ), r ∈ Icc (-L * Real.log ε⁻¹) R → ∀ t ∈ Icc (0 : ℝ) 1,
              let q : SpherePoint := (t * (-ε * r), v, θ)
              ContDiffAt ℝ ∞ (layerSphericalOutgoingField (P i) ε) q ∧
                ∀ j : ℕ, ∃ c : UnitSphere, ∀ u : Fin j → SpherePoint,
                  ‖iteratedFDeriv ℝ j (layerSphericalOutgoingField (P i) ε) q u‖ ≤
                    C j * ∏ l, ‖layerOutgoingPacketCoordinates N Λ (J i) ε c (u l)‖ := by
  obtain ⟨aStar, _, B, haStar, haStar₁, hB, hselect⟩ :=
    exists_inwardPacketData_with_uniform_jet_bounds (N := N) (Λ := Λ) (by omega) hΛ
  obtain ⟨η, hη, hjets⟩ := exists_layer_spherical_outgoing_family_segment_jets
    hN (by omega : 0 < Λ) hL hR B (fun n ↦ (hB n).2)
  choose C hC hbound using hjets
  refine ⟨aStar, η, haStar, haStar₁, hη, C, hC, ?_⟩
  intro ι J D d hd hdD hD hJ
  choose P henv using fun i ↦ hselect (J i) (D i) (d i) (hd i) (hdD i) (hJ i)
  have hP (i) (k : Fin (P i).count) (j : ℕ) (y : ℝ × ℝ) :
      ‖iteratedFDeriv ℝ j ((P i).envelope k) y‖ ≤ B j :=
    ((henv i).1 k j y).trans (mul_le_of_le_one_right (hB j).2
      (pow_le_one₀ (inv_nonneg.mpr (zero_le_one.trans (hd i))) (inv_le_one_of_one_le₀ (hd i))))
  refine ⟨P, ?_⟩
  intro i ε hε v θ r hr t ht q
  have hall := fun n ↦ hbound n (P i) (hD i) (hP i) ε hε v θ r hr t ht
  refine ⟨(hall 0).1, fun j ↦ ?_⟩
  obtain ⟨c, hc⟩ := (hall j).2
  exact ⟨c, hc j le_rfl⟩

end NLW
