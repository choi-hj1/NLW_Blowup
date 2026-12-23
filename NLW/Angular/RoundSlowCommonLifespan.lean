module

public import NLW.Angular.RoundSlowProjectedLifespan
import NLW.Angular.RoundSlowSliceClosure

import all NLW.Angular.RoundSlowProjectedLifespan
import all NLW.Angular.RoundSlowPolynomialLimit

import all NLW.Angular.RoundSlowCauchy
import NLW.Angular.SeeleyExtension
import NLW.Angular.SeeleyWeights
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Common lifespan for the round slow polynomial trials -/

public section

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal Topology

namespace NLW

local instance : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem smooth_extension_Ici {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a : ℝ} {u : ℝ → E} (hu : ContDiffOn ℝ ∞ u (Ici a)) :
    ∃ v : ℝ → E, ContDiff ℝ ∞ v ∧ EqOn v u (Ici a) := by
  obtain ⟨c, hc⟩ := exists_seeley_weights
  obtain ⟨V, hV, he, _, _⟩ := exists_contDiff_seeley_extension c hc a
    (E := ℝ) (f := fun p => u p.1) (hu.comp contDiff_fst.contDiffOn fun _ h => h.1)
  exact ⟨fun t => V (t, 0), hV.comp (contDiff_id.prodMk contDiff_const),
    fun t ht => he (show (t, (0 : ℝ)) ∈ Ici a ×ˢ univ from ⟨ht, mem_univ _⟩)⟩

private theorem smooth_extension_left_piece {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {a b d : ℝ} (hdb : d < b)
    {u : ℝ → E} (hu : ContDiffOn ℝ ∞ u (Icc a b))
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hz : EqOn χ (fun _ => 0) (Ioi d)) :
    ∃ v : ℝ → E, ContDiff ℝ ∞ v ∧ EqOn v (fun t => χ t • u t) (Icc a b) := by
  have h : ContDiffOn ℝ ∞ (fun t => χ t • u t) (Ici a) := by
    intro t ht
    by_cases h : d < t
    · apply (contDiffWithinAt_const (c := (0 : E))).congr_of_eventuallyEq
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h)] with s hs
        rw [hz hs, zero_smul]
      · rw [hz h, zero_smul]
    · have htb : t < b := (le_of_not_gt h).trans_lt hdb
      have he : Icc a b =ᶠ[𝓝 t] Ici a := by
        filter_upwards [Iio_mem_nhds htb] with s hs
        exact ⟨fun h => h.1, fun h => ⟨h, hs.le⟩⟩
      exact (hχ.contDiffAt.contDiffWithinAt.smul (hu t ⟨ht, htb.le⟩)).congr_set he
  obtain ⟨v, hv, he⟩ := smooth_extension_Ici h
  exact ⟨v, hv, he.mono Icc_subset_Ici_self⟩

/-- Smooth finite-dimensional trajectories on closed intervals have smooth
whole-line extensions that preserve both endpoints. -/
theorem exists_contDiff_eqOn_roundSlow_Icc {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {a b : ℝ} (hab : a < b)
    {u : ℝ → E} (hu : ContDiffOn ℝ ∞ u (Icc a b)) :
    ∃ v : ℝ → E, ContDiff ℝ ∞ v ∧ EqOn v u (Icc a b) := by
  obtain ⟨c, hac, hcb⟩ := exists_between hab
  obtain ⟨d, hcd, hdb⟩ := exists_between hcb
  obtain ⟨χ, hχ, _, hs, hχone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) (s := Iio d) (t := Iic c)
      isOpen_Iio isClosed_Iic (fun _ ht => (show _ ≤ c from ht).trans_lt hcd)
  have hχz : EqOn χ (fun _ => 0) (Ioi d) := by
    intro t ht
    by_contra hn
    have hh : t ∈ Function.support χ := hn
    rw [hs] at hh
    exact (not_lt_of_ge (le_of_lt ht)) hh
  obtain ⟨v, hv, hve⟩ := smooth_extension_left_piece hdb hu hχ hχz
  have hur : ContDiffOn ℝ ∞ (fun t => u (-t)) (Icc (-b) (-a)) :=
    hu.comp contDiff_neg.contDiffOn fun t ht => ⟨by linarith only [ht.2], by linarith only [ht.1]⟩
  have hχr : ContDiff ℝ ∞ (fun t => 1 - χ (-t)) :=
    contDiff_const.sub (hχ.comp contDiff_neg)
  have hχrz : EqOn (fun t => 1 - χ (-t)) (fun _ => 0) (Ioi (-c)) := by
    intro t ht
    change 1 - χ (-t) = 0
    have htc : -t ∈ Iic c := by
      change -t ≤ c
      linarith only [show -c < t from ht]
    rw [(hχone (-t)).mp htc, sub_self]
  obtain ⟨w, hw, hwe⟩ := smooth_extension_left_piece (neg_lt_neg hac) hur hχr hχrz
  refine ⟨fun t => v t + w (-t), hv.add (hw.comp contDiff_neg), fun t ht => ?_⟩
  change v t + w (-t) = u t
  rw [hve ht, hwe (show -t ∈ Icc (-b) (-a) from ⟨neg_le_neg ht.2, neg_le_neg ht.1⟩)]
  change χ t • u t + (1 - χ (- -t)) • u (- -t) = u t
  rw [neg_neg, ← add_smul, add_sub_cancel, one_smul]

private theorem strict_of_prefix_improvement {a b B : ℝ} {e : ℝ → ℝ}
    (he : Continuous e) (ha : e a < B)
    (hstep : ∀ t ∈ Icc a b, (∀ s ∈ Icc a t, e s ≤ B) → e t < B) :
    ∀ t ∈ Icc a b, e t < B := by
  by_contra! hn
  obtain ⟨t, ht, hmin⟩ := (isCompact_Icc.inter_right (isClosed_Ici.preimage he)).exists_isMinOn
    hn continuous_id.continuousOn
  have hat : a < t := lt_of_le_of_ne ht.1.1 (fun h => ha.not_ge (h ▸ ht.2))
  have hbefore (s : ℝ) (hs : s ∈ Ico a t) : e s < B := by
    by_contra! hs'
    exact hs.2.not_ge (hmin ⟨⟨hs.1, hs.2.le.trans ht.1.2⟩, hs'⟩)
  have hleft : e t ≤ B := by
    have hc : ContinuousWithinAt e (Ico a t) t := he.continuousAt.continuousWithinAt
    have : NeBot (𝓝[Ico a t] t) := by
      rw [nhdsWithin_Ico_eq_nhdsLT hat]
      infer_instance
    exact le_of_tendsto hc (mem_of_superset self_mem_nhdsWithin fun s hs => (hbefore s hs).le)
  exact (hstep t ht.1 fun s hs => hs.2.eq_or_lt.elim
    (fun h => h ▸ hleft) (fun h => (hbefore s ⟨hs.1, h⟩).le)).not_ge ht.2

private theorem exists_positive_smooth_identity :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ s, 0 < ρ s) ∧ EqOn ρ id (Ici (1 / 2 : ℝ)) := by
  obtain ⟨ρ, hρ, he, hz, hb⟩ := exists_contDiff_trace_splice
    (K := Ici (1 / 2 : ℝ)) (U := Ioi 0) isClosed_Ici isOpen_Ioi
    (fun s hs => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hs)
    contDiff_id.contDiffOn (1 / 2)
  refine ⟨ρ, hρ, fun s => ?_, he⟩
  by_cases h : 0 < s
  · exact (lt_min (by norm_num) h).trans_le (hb s).1
  · rw [hz (show s ∈ (Ioi (0 : ℝ))ᶜ from h)]
    norm_num

private theorem trial_word_empty_apply (n : ℕ) (J : ℝ) (v : roundPolynomialTrial n)
    (x : UnitSphere) :
    roundPolynomialTrialWord n J [] v x = (roundPolynomialTrialLift n v : Space → ℝ) x := by
  rw [roundPolynomialTrialWord_apply]
  rfl

private theorem trial_toLp_empty (n : ℕ) (v : roundPolynomialTrial n) :
    ContinuousMap.toLp (E := ℝ) 2 sphereProb ℝ (roundPolynomialTrialWord n 1 [] v) =
      (v : Lp ℝ 2 sphereProb) := by
  rw [← roundSphereL2_roundPolynomialTrialLift n v]
  unfold roundSphereL2
  congr 1

private theorem norm_trial_le_empty (n : ℕ) (v : roundPolynomialTrial n) :
    ‖v‖ ≤ ‖roundPolynomialTrialWord n 1 [] v‖ := by
  change ‖(v : Lp ℝ 2 sphereProb)‖ ≤ _
  rw [← trial_toLp_empty]
  let P := ContinuousMap.toLp (E := ℝ) 2 sphereProb ℝ
  have hone : measureUnivNNReal sphereProb = 1 := by
    apply ENNReal.coe_injective
    rw [coe_measureUnivNNReal, measure_univ, ENNReal.coe_one]
  have h : ‖P‖ ≤ 1 := by
    simpa only [hone, NNReal.coe_one, Real.one_rpow] using
      ContinuousMap.toLp_norm_le (E := ℝ) (𝕜 := ℝ) (p := 2) sphereProb
  simpa only [one_mul] using P.le_of_opNorm_le h (roundPolynomialTrialWord n 1 [] v)

private theorem sphere_trace_eq_of_L2_eq {f g : Space → ℝ}
    (hf : Continuous f) (hg : Continuous g) (h : roundSphereL2 hf = roundSphereL2 hg) :
    ∀ x : UnitSphere, f x = g x := by
  let : sphereProb.IsOpenPosMeasure := by
    unfold sphereProb
    apply Measure.isOpenPosMeasure_smul
    exact ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)
  have he : (roundSphereL2 hf : UnitSphere → ℝ) =ᵐ[sphereProb] roundSphereL2 hg := by rw [h]
  exact congrFun (Measure.eq_of_ae_eq ((coe_roundSphereL2 hf).symm.trans
    (he.trans (coe_roundSphereL2 hg))) (hf.comp continuous_subtypeVal)
    (hg.comp continuous_subtypeVal))

private theorem roundSlow_energy_eq_of_mass_trace {J t : ℝ} {m : ℕ}
    {A A' w g : ℝ → Space → ℝ} (h : ∀ x : UnitSphere, A' t x = A t x) :
    roundSlowProjectedEnergy J m A' w g t = roundSlowProjectedEnergy J m A w g t := by
  unfold roundSlowProjectedEnergy
  apply Finset.sum_congr rfl
  intro v _
  apply integral_congr_ae
  exact .of_forall fun x => by
    dsimp only
    rw [h x]

private theorem lifted_trial_energy_initial_le {n m : ℕ} {a J B : ℝ} (ha : 0 < a)
    (hB : 0 ≤ B) {f : Space → ℝ} (hf : ContDiff ℝ ∞ f)
    (hdata : ∀ v : List (Fin 3 × Fin 3), v.length ≤ m → localSquareNorm (physicalSphereArea J) univ
      (scaledSphereWord J v (fun x => f (x : Space))) ≤ B)
    {A : ℝ → Space → ℝ} (hA : Continuous (A a)) (hAa : ∀ x : UnitSphere, A a x ≤ 2 * a)
    {z : ℝ → roundPolynomialTrial n × roundPolynomialTrial n}
    (hz₀ : (z a).1 = (roundPolynomialTrial n).orthogonalProjectionOnto (roundSphereL2 hf.continuous))
    (hg₀ : (z a).2 = 0) :
    √(roundSlowProjectedEnergy J m A (fun s => roundPolynomialTrialLift n (z s).1)
      (fun s => roundPolynomialTrialLift n (z s).2) a / a) ≤
      √(2 * (roundSlowWords m).card) * B := by
  obtain ⟨p, hp, he, hE⟩ := exists_roundPolynomialTrial_initial_energy_le (n := n) ha hB hf hdata
  have hp' := contDiff_of_mem_roundPolynomialSpace hp
  let w (t : ℝ) : Space → ℝ := roundPolynomialTrialLift n (z t).1
  let g (t : ℝ) : Space → ℝ := roundPolynomialTrialLift n (z t).2
  have hw := contDiff_of_mem_roundPolynomialSpace (roundPolynomialTrialLift n (z a).1).property
  have hx : ∀ x : UnitSphere, w a x = p x := sphere_trace_eq_of_L2_eq hw.continuous hp'.continuous (by
    rw [roundSphereL2_roundPolynomialTrialLift, hz₀]
    exact he)
  have hgrad : g a = (fun _ => 0) := by rw [show g a = ((roundPolynomialTrialLift n (z a).2 : roundPolynomialSpace n) : Space → ℝ) from rfl, hg₀, map_zero]; rfl
  have hEnergy : roundSlowProjectedEnergy J m A w g a =
      roundSlowProjectedEnergy J m A (fun _ => p) (fun _ _ => 0) a := by
    unfold roundSlowProjectedEnergy
    apply Finset.sum_congr rfl
    intro v _
    apply integral_congr_ae
    exact .of_forall fun x => by
      have hw' : scaledAngularWord J v (w a) x = scaledAngularWord J v p x := by
        exact congrFun ((scaledSphereWord_restrict J v hw).symm.trans
          ((congrArg (scaledSphereWord J v) (funext hx)).trans
            (scaledSphereWord_restrict J v hp'))) x
      dsimp only
      rw [hgrad, hw']
  change √(roundSlowProjectedEnergy J m A w g a / a) ≤ _
  rw [hEnergy]
  exact hE hA hAa rfl rfl

private theorem smooth_trial_lift (n : ℕ) {z : ℝ → roundPolynomialTrial n}
    (hz : ContDiff ℝ ∞ z) :
    ContDiff ℝ ∞ (Function.uncurry fun t => (roundPolynomialTrialLift n (z t) : Space → ℝ)) := by
  have h := contDiffOn_roundPolynomialTrialLift n (I := univ) hz.contDiffOn
  rwa [univ_prod_univ, contDiffOn_univ] at h

private theorem trial_projected_slice (n : ℕ) {J ε c₀ t : ℝ} (hJ : 0 < J)
    (r : ℝ → ℝ) (S : Space → ℝ)
    (source : ℝ → C(UnitSphere, ℝ)) (hsource : ∀ s x, source s x = S x)
    (z : roundPolynomialTrial n × roundPolynomialTrial n) {d : ℝ} (hd : 0 < d)
    (hr : r t ≠ 0) (hR : ∀ x, 0 < r t + roundPolynomialTrialWord n 1 [] z.1 x)
    (hA : ∀ x, d ≤ roundSlowTrialMass n (ε ^ 2 * c₀) r t z.1 x) :
    let w := roundPolynomialTrialLift n z.1
    let g := roundPolynomialTrialLift n z.2
    let u := roundPolynomialTrialLift n (roundSlowTrialField n J (ε ^ 2 * c₀) r source t z).1
    ∃ l F : C(UnitSphere, ℝ),
      (∀ x, l x = outgoingSlowA ε c₀ t (r t + (w : Space → ℝ) x) * (u : Space → ℝ) x +
        ((J ^ 2)⁻¹ / 2) * sphericalLaplaceAt g x) ∧
      (∀ x, F x = S x + deriv r t / ((r t + (w : Space → ℝ) x) * r t) * (w : Space → ℝ) x) ∧
      (roundPolynomialTrial n).starProjection (ContinuousMap.toLp 2 sphereProb ℝ l) =
        (roundPolynomialTrial n).starProjection (ContinuousMap.toLp 2 sphereProb ℝ F) := by
  intro w g u
  obtain ⟨⟨f, hfx, hproj⟩, _⟩ :=
    roundSlowTrialField_equation n hJ (ε ^ 2 * c₀) r source t z hd hr hR hA
  let U := roundPolynomialTrialWord n 1 []
    (roundSlowTrialField n J (ε ^ 2 * c₀) r source t z).1
  let L := roundPolynomialTrialHalfLaplace n J z.2
  let A := roundSlowTrialMass n (ε ^ 2 * c₀) r t z.1
  let P := ContinuousMap.toLp (E := ℝ) 2 sphereProb ℝ
  have hL : ∀ x : UnitSphere, L x = ((J ^ 2)⁻¹ / 2) * sphericalLaplaceAt g x :=
    roundPolynomialTrialHalfLaplace_apply n hJ z.2
  have hmul : P (A * U) = roundSphereMass A
      ((roundSlowTrialField n J (ε ^ 2 * c₀) r source t z).1 : Lp ℝ 2 sphereProb) := by
    apply Lp.ext
    filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) sphereProb (A * U),
      coe_roundSphereMass A ((roundSlowTrialField n J (ε ^ 2 * c₀) r source t z).1),
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) sphereProb U] with x hx hy hz
    rw [hx, hy, ← trial_toLp_empty n (roundSlowTrialField n J (ε ^ 2 * c₀) r source t z).1, hz]
    rfl
  refine ⟨A * U + L, f + L, fun x => ?_, fun x => ?_, ?_⟩
  · change A x * U x + L x = _
    rw [hL, trial_word_empty_apply, roundSlowTrialMass_apply n _ r t z.1 hR, trial_word_empty_apply]
    unfold outgoingSlowA
    ring
  · change f x + L x = _
    rw [hfx, hL, hsource, trial_word_empty_apply]
    ring
  · rw [map_add, map_add, map_add, map_add, hmul]
    exact congrArg (fun q : roundPolynomialTrial n =>
      (q : Lp ℝ 2 sphereProb) + (roundPolynomialTrial n).starProjection (P L)) hproj

private theorem norm_projected_trace_le (n m : ℕ) {J H : ℝ} (hm : 2 ≤ m)
    (hJ : 4 ≤ J) {f : Space → ℝ} (hf : ContDiff ℝ ∞ f) (hH : 0 ≤ H)
    (hdata : ∀ v : List (Fin 3 × Fin 3), v.length ≤ m → localSquareNorm (physicalSphereArea J) univ
      (scaledSphereWord J v (fun x => f (x : Space))) ≤ H) :
    ‖roundPolynomialTrialWord n 1 []
      ((roundPolynomialTrial n).orthogonalProjectionOnto (roundSphereL2 hf.continuous))‖ ≤ 134 * H := by
  obtain ⟨p, hp, he, hb⟩ := exists_roundPolynomialTrial_projection_physical_bounds J n hf
  let v := (roundPolynomialTrial n).orthogonalProjectionOnto (roundSphereL2 hf.continuous)
  have hL := contDiff_of_mem_roundPolynomialSpace (roundPolynomialTrialLift n v).property
  have hpc := contDiff_of_mem_roundPolynomialSpace hp
  have hx := sphere_trace_eq_of_L2_eq hL.continuous hpc.continuous (by
    rw [roundSphereL2_roundPolynomialTrialLift]
    exact he)
  apply (ContinuousMap.norm_le _ (mul_nonneg (by norm_num) hH)).mpr
  intro x
  rw [trial_word_empty_apply, hx x]
  exact norm_scaledAngularWord_le_roundPhysicalL2 hJ [] hpc (B := H)
    (fun u hu => by
      rw [roundPhysicalWordL2_eq_localSquareNorm]
      exact (hb u).trans (hdata u (hu.trans hm))) x

private theorem eventually_roundSlow_power_lt {p d : ℝ} (hp : 0 < p) (hd : 0 < d) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ^ p < d := by
  have h : Tendsto (fun x : ℝ => x ^ p) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ p)) :=
    (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).continuousWithinAt (s := Ioi 0)
  rw [Real.zero_rpow hp.ne'] at h
  exact h.eventually (gt_mem_nhds hd)

private theorem translate_trial_ode {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → E → E} {u : ℝ → E} {a b : ℝ}
    (hu : IsIntervalODESolution (fun s v => F (a + s) v) u 0 (b - a)) :
    IsIntervalODESolution F (fun t => u (t - a)) a b := by
  intro t ht
  have hm : MapsTo (fun s : ℝ => s - a) (Icc a b) (Icc 0 (b - a)) :=
    fun s hs => ⟨sub_nonneg.mpr hs.1, sub_le_sub_right hs.2 _⟩
  have hd : HasDerivAt (fun s : ℝ => s - a) 1 t := (hasDerivAt_id t).sub_const a
  have hta : a + (t - a) = t := by ring
  simpa only [Function.comp_def, hta, one_smul] using
    (hu (t - a) (hm ht)).scomp t hd.hasDerivWithinAt hm

private theorem trial_field_snd (n : ℕ) (J c : ℝ) (r : ℝ → ℝ)
    (source : ℝ → C(UnitSphere, ℝ)) (t : ℝ)
    (z : roundPolynomialTrial n × roundPolynomialTrial n) :
    (roundSlowTrialField n J c r source t z).2 = -(1 / 2 : ℝ) • z.1 := by
  unfold roundSlowTrialField
  rfl

/-- A large starting radius turns the logarithmic comparison estimate into a
quarter-time mass margin, uniformly over the length of the outgoing interval. -/
theorem outgoingSlow_reference_quarter_of_log_bound {ε c₀ R₀ K t r : ℝ}
    (hε : 0 < ε) (hR₀ : 1 ≤ R₀) (hK : 0 ≤ K)
    (hlarge : 4 * K * (1 + Real.log R₀) ≤ R₀)
    (ht : ε ^ 2 * R₀ ≤ t)
    (href : |outgoingSlowA ε c₀ t r - t| ≤
      K * ε ^ 2 * (1 + Real.log R₀ + Real.log (t / (ε ^ 2 * R₀)))) :
    |outgoingSlowA ε c₀ t r - t| ≤ t / 4 := by
  let a := ε ^ 2 * R₀
  let L := 1 + Real.log R₀
  have ha : 0 < a := mul_pos (sq_pos_of_pos hε) (zero_lt_one.trans_le hR₀)
  have hL : 1 ≤ L := by dsimp only [L]; linarith only [Real.log_nonneg hR₀]
  have hratio : 1 ≤ t / a := (le_div_iff₀ ha).mpr (by simpa only [one_mul] using ht)
  have hm : K * ε ^ 2 * L ≤ a / 4 := by
    calc
      _ = (ε ^ 2 / 4) * (4 * K * L) := by ring
      _ ≤ (ε ^ 2 / 4) * R₀ := mul_le_mul_of_nonneg_left hlarge (by positivity)
      _ = _ := by dsimp only [a]; ring
  have hlog : L + Real.log (t / a) ≤ L * (t / a) := by
    calc
      _ ≤ L + (t / a - 1) := add_le_add le_rfl
        (Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hratio))
      _ ≤ L + L * (t / a - 1) := add_le_add le_rfl
        (le_mul_of_one_le_left (sub_nonneg.mpr hratio) hL)
      _ = _ := by ring
  calc
    _ ≤ K * ε ^ 2 * (L + Real.log (t / a)) := href
    _ ≤ K * ε ^ 2 * (L * (t / a)) :=
      mul_le_mul_of_nonneg_left hlog (mul_nonneg hK (sq_nonneg _))
    _ = (K * ε ^ 2 * L) * (t / a) := by ring
    _ ≤ (a / 4) * (t / a) :=
      mul_le_mul_of_nonneg_right hm (zero_le_one.trans hratio)
    _ = _ := by field_simp

/-- On the outgoing comparison interval, all spherical polynomial trials with
projected cutoff data exist up to the same time. Their normalized energies
strictly improve at every time, including the initial and terminal slices. -/
theorem eventually_exists_roundSlowTrial_common_lifespan
    {m : ℕ} (hm : 8 ≤ m) {R₀ ν K V N : ℝ}
    (hR₀ : 1 ≤ R₀) (hν : 0 < ν) (hK : 0 ≤ K) (hV : 0 ≤ V) (hN : 0 ≤ N) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {J c₀ b : ℝ} (_hJ : 4 ≤ J)
      {f S : Space → ℝ} (hf : ContDiff ℝ ∞ f) (hS : ContDiff ℝ ∞ S)
      (r : ℝ → ℝ), ContDiff ℝ ∞ r →
      let a := ε ^ 2 * R₀
      let source : ℝ → C(UnitSphere, ℝ) :=
        fun _ => ⟨fun x => S x, hS.continuous.comp continuous_subtypeVal⟩
      a < b → b ≤ 3 / 2 →
      (∀ t ∈ Icc a b, 3 / 4 ≤ r t ∧ |deriv r t| ≤ V * ε ^ 2 / t ∧
        |outgoingSlowA ε c₀ t (r t) - t| ≤
          K * ε ^ 2 * (1 + Real.log R₀ + Real.log (t / a))) →
      (∀ t ∈ Icc a b, |outgoingSlowA ε c₀ t (r t) - t| ≤ t / 4) →
      (∀ v : List (Fin 3 × Fin 3), v.length ≤ m → localSquareNorm (physicalSphereArea J) univ
        (scaledSphereWord J v (fun x => f (x : Space))) ≤ N * ε ^ (2 + ν)) →
      (∀ v : List (Fin 3 × Fin 3), v.length ≤ m → localSquareNorm (physicalSphereArea J) univ
        (scaledSphereWord J v (fun x => S (x : Space))) ≤ N * ε ^ (2 + ν)) →
      ∀ n : ℕ, ∃ z : ℝ → roundPolynomialTrial n × roundPolynomialTrial n,
        ContDiff ℝ ∞ z ∧
        (z a).1 = (roundPolynomialTrial n).orthogonalProjectionOnto (roundSphereL2 hf.continuous) ∧
        (z a).2 = 0 ∧
        IsIntervalODESolution (roundSlowTrialField n J (ε ^ 2 * c₀) r source) z a b ∧
        ∀ t ∈ Icc a b,
          let w s : Space → ℝ := roundPolynomialTrialLift n (z s).1
          let g s : Space → ℝ := roundPolynomialTrialLift n (z s).2
          let A s x := outgoingSlowA ε c₀ s (r s + w s x)
          (∀ x : UnitSphere, 1 / 2 ≤ r t + w t x ∧ t / 2 < A t x ∧ A t x < 2 * t) ∧
          √(roundSlowProjectedEnergy J m A w g t / t) < ε ^ (2 + ν / 2) := by
  let Q : ℝ := √(2 * (roundSlowWords m).card) * N
  have hQ : 0 ≤ Q := mul_nonneg (Real.sqrt_nonneg _) hN
  have hlarge : 0 < 1 + 268 + 134 * N + Q := by linarith only [hQ, hN]
  filter_upwards [eventually_mem_nhdsWithin,
    eventually_roundSlow_power_lt (half_pos hν)
      (d := 1 / (64 * (1 + 268 + 134 * N + Q))) (by positivity),
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds,
    eventually_roundSlowProjectedEnergy_lt_of_trap hm hR₀ hν hK hV hN]
    with ε hε hsmall hε₁ himprove
  intro J c₀ b hJ f S hf hS r hr a source hab hb href hquarter hdata hcut n
  have hεp : 0 < ε := hε
  have ha : 0 < a := mul_pos (sq_pos_of_pos hεp) (zero_lt_one.trans_le hR₀)
  let B := ε ^ (2 + ν / 2)
  let H := N * ε ^ (2 + ν)
  have hB : 0 < B := Real.rpow_pos_of_pos hεp _
  have hH : 0 ≤ H := mul_nonneg hN (Real.rpow_nonneg hεp.le _)
  have hq : ε ^ (ν / 2) * (1 + 268 + 134 * N + Q) < 1 / 64 := by
    apply (lt_div_iff₀ hlarge).mp
    rwa [div_div]
  have hνle : ε ^ ν ≤ ε ^ (ν / 2) :=
    Real.rpow_le_rpow_of_exponent_ge hεp hε₁.le (by linarith only [hν])
  have hpow : ε ^ (2 + ν) = B * ε ^ (ν / 2) := by
    rw [← Real.rpow_add hεp]
    congr 1
    ring
  have hBa : B = ε ^ 2 * ε ^ (ν / 2) := by
    dsimp only [B]
    rw [Real.rpow_add hεp, Real.rpow_two]
  have hε₂ : ε ^ 2 ≤ a := le_mul_of_one_le_right (sq_nonneg _) hR₀
  have hpoint : 268 * B < a / 64 := by
    have h : 268 * ε ^ (ν / 2) < 1 / 64 := by
      calc
        _ ≤ ε ^ (ν / 2) * (1 + 268 + 134 * N + Q) := by
          rw [mul_comm (268 : ℝ)]
          exact mul_le_mul_of_nonneg_left (by linarith only [hN, hQ]) (Real.rpow_nonneg hεp.le _)
        _ < _ := hq
    calc
      _ = ε ^ 2 * (268 * ε ^ (ν / 2)) := by rw [hBa]; ring
      _ < ε ^ 2 * (1 / 64) := mul_lt_mul_of_pos_left h (sq_pos_of_pos hεp)
      _ ≤ _ := by linarith only [hε₂]
  have htrace : 134 * H < a / 64 := by
    have h : (134 * N) * ε ^ ν < 1 / 64 := by
      calc
        _ ≤ (134 * N) * ε ^ (ν / 2) := mul_le_mul_of_nonneg_left hνle (by positivity)
        _ ≤ ε ^ (ν / 2) * (1 + 268 + 134 * N + Q) := by
          rw [mul_comm (134 * N)]
          exact mul_le_mul_of_nonneg_left (by linarith only [hQ]) (Real.rpow_nonneg hεp.le _)
        _ < _ := hq
    calc
      _ = ε ^ 2 * ((134 * N) * ε ^ ν) := by dsimp only [H]; rw [Real.rpow_add hεp, Real.rpow_two]; ring
      _ < ε ^ 2 * (1 / 64) := mul_lt_mul_of_pos_left h (sq_pos_of_pos hεp)
      _ ≤ _ := by linarith only [hε₂]
  have hE₀ : √(2 * (roundSlowWords m).card) * H < B := by
    have h : Q * ε ^ (ν / 2) < 1 := by
      calc
        _ ≤ ε ^ (ν / 2) * (1 + 268 + 134 * N + Q) := by
          rw [mul_comm Q]
          exact mul_le_mul_of_nonneg_left (by linarith only [hN]) (Real.rpow_nonneg hεp.le _)
        _ < 1 / 64 := hq
        _ < 1 := by norm_num
    calc
      _ = B * (Q * ε ^ (ν / 2)) := by dsimp only [H, Q]; rw [hpow]; ring
      _ < B := mul_lt_of_lt_one_right hB h
  let Z := roundPolynomialTrial n × roundPolynomialTrial n
  let x₀ : Z := ((roundPolynomialTrial n).orthogonalProjectionOnto (roundSphereL2 hf.continuous), 0)
  let v (z : Z) := ‖roundPolynomialTrialWord n 1 [] z.1‖
  let Ω : Set Z := {z | v z < a / 32} ∩ {z | ‖z.2‖ < 2}
  let C : Set Z := {z | v z ≤ a / 32} ∩ {z | ‖z.2‖ ≤ 2}
  let L : Set Z := {z | v z ≤ a / 64} ∩ {z | ‖z.2‖ ≤ 1}
  have hv : Continuous v := ((roundPolynomialTrialWord n 1 []).continuous.comp continuous_fst).norm
  have hΩ : IsOpen Ω := (isOpen_lt hv continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const)
  have hC : IsClosed C := (isClosed_le hv continuous_const).inter
    (isClosed_le continuous_snd.norm continuous_const)
  have hL : IsClosed L := (isClosed_le hv continuous_const).inter
    (isClosed_le continuous_snd.norm continuous_const)
  have hΩC : closure Ω ⊆ C := closure_minimal
    (fun z (hz : v z < a / 32 ∧ ‖z.2‖ < 2) =>
      show v z ≤ a / 32 ∧ ‖z.2‖ ≤ 2 from ⟨hz.1.le, hz.2.le⟩) hC
  have hLΩ : L ⊆ Ω := by
    intro z (hz : v z ≤ a / 64 ∧ ‖z.2‖ ≤ 1)
    exact ⟨hz.1.trans_lt (by linarith only [ha] : a / 64 < a / 32),
      hz.2.trans_lt (by norm_num : (1 : ℝ) < 2)⟩
  have hΩb : Bornology.IsBounded Ω := by
    apply (isBounded_closedBall (x := (0 : Z)) (r := max (a / 32) 2)).subset
    intro z hz
    rw [mem_closedBall, dist_zero_right, Prod.norm_def]
    exact max_le_max ((norm_trial_le_empty n z.1).trans hz.1.le) hz.2.le
  have hx₀ : x₀ ∈ Ω := hLΩ ⟨(norm_projected_trace_le n m (by omega) hJ hf hH hdata).trans
    htrace.le, by norm_num [x₀]⟩
  have hmargin (t : ℝ) (ht : t ∈ Icc a b) (z : Z) (hz : z ∈ C) (x : UnitSphere) :
      1 / 2 ≤ r t + roundPolynomialTrialWord n 1 [] z.1 x ∧
      t / 2 < outgoingSlowA ε c₀ t (r t + roundPolynomialTrialWord n 1 [] z.1 x) ∧
      outgoingSlowA ε c₀ t (r t + roundPolynomialTrialWord n 1 [] z.1 x) < 2 * t := by
    have hw : |roundPolynomialTrialWord n 1 [] z.1 x| ≤ t / 32 :=
      ((ContinuousMap.norm_coe_le_norm _ x).trans hz.1).trans (by linarith only [ht.1])
    have hR := (href t ht).1
    refine ⟨by linarith only [(abs_le.mp hw).1, hR, ht.2, hb], ?_⟩
    exact outgoingSlowA_strict_margins_of_reference (ha.trans_le ht.1) (ht.2.trans hb)
      hR (hquarter t ht) (by rwa [add_sub_cancel_left])
  have hmarg (t : ℝ) (ht : t ∈ Icc a b) (z : Z) (hz : z ∈ C) :
      r t ≠ 0 ∧ (∀ x, 0 < r t + roundPolynomialTrialWord n 1 [] z.1 x) ∧
      ∀ x, a / 2 ≤ roundSlowTrialMass n (ε ^ 2 * c₀) r t z.1 x := by
    have hp (x : UnitSphere) := (show (0 : ℝ) < 1 / 2 by norm_num).trans_le (hmargin t ht z hz x).1
    refine ⟨by linarith only [(href t ht).1], hp, fun x => ?_⟩
    rw [roundSlowTrialMass_apply n _ r t z.1 hp]
    exact (show a / 2 ≤ t / 2 by linarith only [ht.1]).trans (hmargin t ht z hz x).2.1.le
  have hsource : ContDiff ℝ ∞ source := contDiff_const
  let T := b - a
  have hT : 0 < T := sub_pos.mpr hab
  have hshift (s : ℝ) (hs : s ∈ Icc 0 T) : a + s ∈ Icc a b :=
    ⟨by linarith only [hs.1], by dsimp only [T] at hs; linarith only [hs.2]⟩
  obtain ⟨hFc, M, hMb, hMl⟩ := roundSlowTrialField_bounded_tube n J (ε ^ 2 * c₀) a T
    r source (hr.of_le (by simp)) (hsource.of_le (by simp)) hΩ hΩb (half_pos ha)
    (fun s hs z hz => hmarg _ (hshift s hs) z (hΩC hz))
  let Field := roundSlowTrialField n J (ε ^ 2 * c₀) r source
  obtain ⟨ρ, hρ, hρpos, hρeq⟩ := exists_positive_smooth_identity
  have hprefix (d : ℝ) (had : a < d) (hdb : d ≤ b) (z : ℝ → Z)
      (hz₀ : z a = x₀) (hzC : MapsTo z (Icc a d) C)
      (hz : IsIntervalODESolution Field z a d) :
      ∃ z' : ℝ → Z, ContDiff ℝ ∞ z' ∧ EqOn z' z (Icc a d) ∧
        ∀ t ∈ Icc a d,
          let w s : Space → ℝ := roundPolynomialTrialLift n (z' s).1
          let g s : Space → ℝ := roundPolynomialTrialLift n (z' s).2
          let A s x := outgoingSlowA ε c₀ s (r s + w s x)
          √(roundSlowProjectedEnergy J m A w g t / t) < B := by
    have hsub : Icc a d ⊆ Icc a b := Icc_subset_Icc_right hdb
    obtain ⟨z', hz', he⟩ := exists_contDiff_eqOn_roundSlow_Icc had
      (contDiffOn_roundSlowTrial_solution n J (ε ^ 2 * c₀) had r source hr hsource (half_pos ha)
        z hz (fun t ht => hmarg t (hsub ht) (z t) (hzC ht)))
    let w (s : ℝ) : Space → ℝ := roundPolynomialTrialLift n (z' s).1
    let g (s : ℝ) : Space → ℝ := roundPolynomialTrialLift n (z' s).2
    let A s x := outgoingSlowA ε c₀ s (r s + w s x)
    let A' s x := outgoingSlowA ε c₀ s (ρ (r s + w s x))
    have hw : ContDiff ℝ ∞ (Function.uncurry w) := smooth_trial_lift n (contDiff_fst.comp hz')
    have hg : ContDiff ℝ ∞ (Function.uncurry g) := smooth_trial_lift n (contDiff_snd.comp hz')
    have hA' : ContDiff ℝ ∞ (Function.uncurry A') :=
      (((contDiff_const.div (hρ.comp ((hr.comp contDiff_fst).add hw))
        (fun p => (hρpos (r p.1 + w p.1 p.2)).ne')).sub contDiff_const).add
        contDiff_fst).sub contDiff_const
    have hmargin' (t : ℝ) (ht : t ∈ Icc a d) (x : UnitSphere) :
        1 / 2 ≤ r t + w t x ∧ t / 2 < A t x ∧ A t x < 2 * t := by
      simpa only [w, A, he ht, trial_word_empty_apply] using hmargin t (hsub ht) (z t) (hzC ht) x
    have heq (t : ℝ) (ht : t ∈ Icc a d) (x : UnitSphere) : A' t x = A t x :=
      congrArg (outgoingSlowA ε c₀ t) (hρeq (hmargin' t ht x).1)
    let e t := √(roundSlowProjectedEnergy J m A' w g t / max a t)
    have hec : Continuous e := (continuous_roundSlowProjectedEnergy hA' hw hg).div
      (continuous_const.max continuous_id) (fun t => (ha.trans_le (le_max_left _ t)).ne') |>.sqrt
    have heE (t : ℝ) (ht : t ∈ Icc a d) :
        e t = √(roundSlowProjectedEnergy J m A w g t / t) := by
      have hE := roundSlow_energy_eq_of_mass_trace (J := J) (m := m) (w := w) (g := g) (heq t ht)
      simp only [e, max_eq_right ht.1, hE]
    have hza : z' a = x₀ := (he ⟨le_rfl, had.le⟩).trans hz₀
    have hinit : e a < B := by
      have hai : a ∈ Icc a d := ⟨le_rfl, had.le⟩
      have hh := lifted_trial_energy_initial_le (z := z') (A := A') ha hH hf hdata
        (contDiff_roundSlow_time_slice a hA').continuous
        (fun x => (heq a hai x).trans_le (hmargin' a hai x).2.2.le)
        (congrArg Prod.fst hza) (congrArg Prod.snd hza)
      change √(roundSlowProjectedEnergy J m A' w g a / max a a) < B
      rw [max_self]
      exact hh.trans_lt hE₀
    have hz'd (t : ℝ) (ht : t ∈ Icc a d) : HasDerivAt z' (Field t (z' t)) t := by
      have hwithin := (hz t ht).congr (fun s hs => he hs) (he ht)
      have hderiv := (hz'.differentiable (by simp) t).hasDerivAt
      have hd := (hderiv.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc had t ht)).symm.trans
        (hwithin.derivWithin (uniqueDiffOn_Icc had t ht))
      simpa only [hd, he ht] using hderiv
    have hgtime (t : ℝ) (ht : t ∈ Icc a d) (x : UnitSphere) :
        deriv (fun s => g s x) t = -(1 / 2 : ℝ) * w t x := by
      let E := (ContinuousMap.evalCLM ℝ x).comp ((roundPolynomialTrialWord n 1 []).comp
        (ContinuousLinearMap.snd ℝ (roundPolynomialTrial n) (roundPolynomialTrial n)))
      have hh := (E.hasFDerivAt.comp_hasDerivAt t (hz'd t ht)).deriv
      change deriv (fun s => roundPolynomialTrialWord n 1 [] (z' s).2 x) t =
        roundPolynomialTrialWord n 1 [] (Field t (z' t)).2 x at hh
      simpa only [trial_field_snd, Field, map_smul, smul_apply, smul_eq_mul,
        trial_word_empty_apply] using hh
    have hwt (t : ℝ) (ht : t ∈ Icc a d) (x : UnitSphere) :
        deriv (fun s => w s x) t =
          (roundPolynomialTrialLift n (Field t (z' t)).1 : Space → ℝ) x := by
      let E := (ContinuousMap.evalCLM ℝ x).comp ((roundPolynomialTrialWord n 1 []).comp
        (ContinuousLinearMap.fst ℝ (roundPolynomialTrial n) (roundPolynomialTrial n)))
      have hh := (E.hasFDerivAt.comp_hasDerivAt t (hz'd t ht)).deriv
      change deriv (fun s => roundPolynomialTrialWord n 1 [] (z' s).1 x) t =
        roundPolynomialTrialWord n 1 [] (Field t (z' t)).1 x at hh
      simpa only [trial_word_empty_apply] using hh
    refine ⟨z', hz', he, fun t ht => ?_⟩
    change √(roundSlowProjectedEnergy J m A w g t / t) < B
    rw [← heE t ht]
    refine strict_of_prefix_improvement hec hinit (fun s hs htrap => ?_) t ht
    have hsub' : Icc a s ⊆ Icc a d := Icc_subset_Icc_right hs.2
    rw [heE s hs]
    apply himprove (c₀ := c₀) (n := n) hJ hf hS hdata hcut s ⟨hs.1, hs.2.trans (hdb.trans hb)⟩
      hr hw hg
    · rw [show roundSphereL2 (contDiff_roundSlow_time_slice a hw).continuous =
          ((z' a).1 : Lp ℝ 2 sphereProb) from roundSphereL2_roundPolynomialTrialLift n (z' a).1, hza]
      rfl
    · intro x
      change g a x = 0
      simp [g, hza, x₀]
    · exact fun x => (hmargin' a ⟨le_rfl, had.le⟩ x).2.2.le
    · intro t ht
      have h := href t (hsub (hsub' ht))
      exact ⟨(by norm_num : (1 / 2 : ℝ) ≤ 3 / 4).trans h.1, h.2⟩
    · intro t ht
      exact ⟨fun x => ⟨(hmargin' t (hsub' ht) x).1, (hmargin' t (hsub' ht) x).2.1.le⟩,
        (heE t (hsub' ht)) ▸ htrap t ht⟩
    · exact fun t _ => (roundPolynomialTrialLift n (z' t).1).property
    · exact fun t ht => hgtime t (hsub' (Ioo_subset_Icc_self ht))
    · intro t ht
      have hti := hsub' (Ioo_subset_Icc_self ht)
      have hC' : z' t ∈ C := by rw [he hti]; exact hzC hti
      obtain ⟨hr₀, hR, hmass⟩ := hmarg t (hsub hti) (z' t) hC'
      obtain ⟨l, F, hl, hF, hP⟩ :=
        trial_projected_slice n (zero_lt_four.trans_le hJ) r S source (fun _ _ => rfl)
          (z' t) (half_pos ha) hr₀ hR hmass
      exact ⟨l, F, fun x => by rw [hwt t hti x]; exact hl x, hF, hP⟩
  obtain ⟨u, hu₀, huL, hu⟩ := exists_interval_ode_of_closed_trapping hT hx₀ hL hLΩ
    (hFc.mono (prod_mono Subset.rfl subset_closure)) hMl hMb (fun k hk u hu₀ huΩ hu => by
      let d := a + k
      have had : a < d := by linarith only [hk.1]
      have hdb : d ≤ b := (hshift k (Ioc_subset_Icc_self hk)).2
      let z t := u (t - a)
      have htime (t : ℝ) (ht : t ∈ Icc a d) : t - a ∈ Icc 0 k :=
        ⟨sub_nonneg.mpr ht.1, by dsimp only [d] at ht; linarith only [ht.2]⟩
      have hz₀ : z a = x₀ := by simpa only [z, sub_self] using hu₀
      have hz : IsIntervalODESolution Field z a d := translate_trial_ode (by
        show IsIntervalODESolution (fun s v => Field (a + s) v) u 0 (d - a)
        rw [show d - a = k by dsimp only [d]; ring]
        exact hu)
      have hzC : MapsTo z (Icc a d) C :=
        fun t ht => hΩC (subset_closure (huΩ (htime t ht)))
      obtain ⟨z', _, he, hE⟩ := hprefix d had hdb z hz₀ hzC hz
      have hv' (t : ℝ) (ht : t ∈ Icc a d) : v (z t) ≤ a / 64 := by
        let w (s : ℝ) : Space → ℝ := roundPolynomialTrialLift n (z' s).1
        let g (s : ℝ) : Space → ℝ := roundPolynomialTrialLift n (z' s).2
        let A s (x : Space) := outgoingSlowA ε c₀ s (r s + w s x)
        let A' s (x : Space) := outgoingSlowA ε c₀ s (ρ (r s + w s x))
        have hmt (x : UnitSphere) := hmargin t (Icc_subset_Icc_right hdb ht) (z t) (hzC ht) x
        have hρt (x : UnitSphere) : A' t x = A t x := by
          have hrw : 1 / 2 ≤ r t + w t x := by
            simpa only [w, he ht, trial_word_empty_apply] using (hmt x).1
          exact congrArg (outgoingSlowA ε c₀ t) (hρeq hrw)
        have hp (x : UnitSphere) : t / 2 ≤ A' t x := by
          rw [hρt x]
          simpa only [A, w, he ht, trial_word_empty_apply] using (hmt x).2.1.le
        have hAc : Continuous (A' t) := by
          have hW : Continuous (w t) :=
            (contDiff_of_mem_roundPolynomialSpace (roundPolynomialTrialLift n (z' t).1).property).continuous
          exact (((continuous_const.div (hρ.continuous.comp (continuous_const.add hW))
            (fun x => (hρpos (r t + w t x)).ne')).sub continuous_const).add
            continuous_const).sub continuous_const
        have hEq := roundSlow_energy_eq_of_mass_trace (J := J) (m := m) (w := w) (g := g) hρt
        apply (ContinuousMap.norm_le _ (by positivity)).mpr
        intro x
        rw [← he ht]
        have hh := norm_roundSlowTrialWord_le_normalized_energy n m hJ (ha.trans_le ht.1) A'
          (fun s => (z' s).1) (fun s => (z' s).2) hAc hp [] (by simpa using (show 2 ≤ m by omega)) x
        rw [trial_word_empty_apply n 1, ← trial_word_empty_apply n J]
        change _ ≤ 268 * √(roundSlowProjectedEnergy J m A' w g t / t) at hh
        rw [hEq] at hh
        exact (hh.trans (mul_le_mul_of_nonneg_left (hE t ht).le (by norm_num))).trans hpoint.le
      have hpot : MapsTo (fun t => (z t).2) (Icc a d) (ball 0 1) := by
        have hh : ∀ t ∈ Icc a d, HasDerivWithinAt (fun s => (z s).2)
            (-(1 / 2 : ℝ) • (z t).1) (Icc a d) t := by
          intro t ht
          let E := ContinuousLinearMap.snd ℝ (roundPolynomialTrial n) (roundPolynomialTrial n)
          have hd := E.hasFDerivAt.comp_hasDerivWithinAt t (hz t ht)
          change HasDerivWithinAt (fun s => (z s).2) (Field t (z t)).2 (Icc a d) t at hd
          simpa only [Field, trial_field_snd] using hd
        have h := roundSlowTrial_potential_mem_ball_of_velocity_bound n (M := a / 32)
          (R := 1) (by positivity) (by nlinarith only [ha, had, hdb, hb])
          (HasDerivWithinAt.continuousOn hz).fst
          (fun t ht => (norm_trial_le_empty n _).trans (hzC ht).1) hh
        simpa only [hz₀, x₀] using h
      intro s hs
      have ht : a + s ∈ Icc a d := ⟨by linarith only [hs.1], by
        dsimp only [d]; linarith only [hs.2]⟩
      have hval : z (a + s) = u s := by dsimp only [z]; rw [add_sub_cancel_left]
      have hp := hpot ht
      rw [mem_ball, dist_zero_right] at hp
      rw [← hval]
      exact ⟨hv' _ ht, hp.le⟩)
  let z t := u (t - a)
  have hz₀ : z a = x₀ := by simpa only [z, sub_self] using hu₀
  have hz : IsIntervalODESolution Field z a b := translate_trial_ode hu
  have hzC : MapsTo z (Icc a b) C := fun t ht =>
    hΩC (subset_closure (hLΩ (huL ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 _⟩)))
  obtain ⟨z', hz', he, hE⟩ := hprefix b hab le_rfl z hz₀ hzC hz
  have hinit := (he ⟨le_rfl, hab.le⟩).trans hz₀
  refine ⟨z', hz', congrArg Prod.fst hinit, congrArg Prod.snd hinit, ?_, fun t ht => ⟨?_, hE t ht⟩⟩
  · intro t ht
    simpa only [he ht] using (hz t ht).congr (fun s hs => he hs) (he ht)
  · intro x
    simpa only [he ht, trial_word_empty_apply] using hmargin t ht (z t) (hzC ht) x

private theorem roundSlowTrial_slice_word_bounds
    {m : ℕ} (hm : 8 ≤ m) {V : ℝ} (hV : 0 ≤ V) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
      ∀ {n : ℕ} {J ε c₀ t : ℝ} (_hJ : 4 ≤ J) (_ht : 0 < t) (_htb : t ≤ 3 / 2)
        (r : ℝ → ℝ) (_hr : 1 / 2 ≤ r t) (_hspeed : ‖deriv r t‖ ≤ V)
        {S : Space → ℝ} (hS : ContDiff ℝ ∞ S)
        (z : roundPolynomialTrial n × roundPolynomialTrial n),
        let source : ℝ → C(UnitSphere, ℝ) :=
          fun _ => ⟨fun x => S x, hS.continuous.comp continuous_subtypeVal⟩
        let w : ℝ → Space → ℝ := fun _ => roundPolynomialTrialLift n z.1
        let g : ℝ → Space → ℝ := fun _ => roundPolynomialTrialLift n z.2
        let A s x := outgoingSlowA ε c₀ s (r s + w s x)
        let e := √(roundSlowProjectedEnergy J m A w g t / t)
        (∀ x : UnitSphere, 1 / 2 ≤ r t + w t x ∧ t / 2 ≤ A t x) →
        (2 * ((roundPhysicalWords m).card + 1 : ℝ)) * e ≤ δ * t →
        (2 * ((roundPhysicalWords m).card + 1 : ℝ)) * e ≤ 1 →
        ∀ v : List (Fin 3 × Fin 3), v.length + 2 ≤ m - 1 → ∀ x : UnitSphere,
          ‖roundPolynomialTrialWord n J v
            (roundSlowTrialField n J (ε ^ 2 * c₀) r source t z).1 x‖ ≤
            C * (e + roundPhysicalSobolev J m hS) / t := by
  let k : ℝ := (roundPhysicalWords m).card
  let H := 2 * (k + 1)
  have hk : 0 ≤ k := by positivity
  have hH : 1 ≤ H := by dsimp only [H]; linarith only [hk]
  obtain ⟨δ, C, D, B, hδ, hC, _, _, hslice⟩ := exists_roundSlow_slice_estimates m hm H V hH hV
  obtain ⟨ρ, hρ, hρpos, hρeq⟩ := exists_positive_smooth_identity
  refine ⟨δ, 134 * C, hδ, mul_pos (by norm_num) hC, ?_⟩
  intro n J ε c₀ t hJ ht htb r hr hspeed S hS z source w g A e htrap hsmall hone v hv x
  let W (y : Space) := ρ (r t + w t y) - r t
  let A' s (y : Space) := outgoingSlowA ε c₀ s (r s + W y)
  let u := roundPolynomialTrialLift n (roundSlowTrialField n J (ε ^ 2 * c₀) r source t z).1
  have hw := contDiff_of_mem_roundPolynomialSpace (roundPolynomialTrialLift n z.1).property
  have hg := contDiff_of_mem_roundPolynomialSpace (roundPolynomialTrialLift n z.2).property
  have hu := contDiff_of_mem_roundPolynomialSpace u.property
  have hW : ContDiff ℝ ∞ W := (hρ.comp (contDiff_const.add hw)).sub contDiff_const
  have hR (y : Space) : 0 < r t + W y := by
    rw [show r t + W y = ρ (r t + w t y) by dsimp only [W]; ring]
    exact hρpos _
  have heW (y : UnitSphere) : W y = w t y := by
    change ρ (r t + w t y) - r t = _
    rw [hρeq (htrap y).1, id_eq, add_sub_cancel_left]
  have hAc : ContDiff ℝ ∞ (A' t) :=
    (((contDiff_const.div (contDiff_const.add hW) (fun y => (hR y).ne')).sub
      contDiff_const).add contDiff_const).sub contDiff_const
  have hAe (y : UnitSphere) : A' t y = A t y := congrArg (fun q => outgoingSlowA ε c₀ t (r t + q)) (heW y)
  have hmA (y : UnitSphere) : t / 2 ≤ A' t y := (hAe y).symm ▸ (htrap y).2
  have hE := roundSlow_energy_eq_of_mass_trace (J := J) (m := m) (w := w) (g := g) hAe
  have hwB : roundPhysicalSobolev J m hW ≤ H * e := by
    unfold roundPhysicalSobolev
    calc
      _ ≤ ∑ _ ∈ roundPhysicalWords m, 2 * e := by
        apply Finset.sum_le_sum
        intro v hv
        rw [roundPhysicalWordL2_eq_localSquareNorm]
        have heq : (fun y : UnitSphere => W y) = (fun y : UnitSphere => w t y) := funext heW
        rw [heq, ← roundSlowAreaNorm_scaledAngularWord J v hw]
        have hh := roundSlowAreaNorm_word_le_energy (J := J) (w := w) (g := g) ht hAc.continuous hw hg
          hmA (mem_roundPhysicalWords.mp hv)
        rw [hE] at hh
        exact hh
      _ = k * (2 * e) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ H * e := by dsimp only [H]; nlinarith only [Real.sqrt_nonneg (roundSlowProjectedEnergy J m A w g t / t)]
  have hgB (v : List (Fin 3 × Fin 3)) (hv : 0 < v.length) (hv' : v.length ≤ m + 1) :
      roundPhysicalWordL2 J v hg ≤ H * e := by
    rw [roundPhysicalWordL2_eq_localSquareNorm, ← roundSlowAreaNorm_scaledAngularWord J v hg]
    have hh := roundSlowAreaNorm_potential_word_le_energy (w := w) (g := g) (J := J) ht htb
      hAc.continuous hw hg (fun x => (half_pos ht).le.trans (hmA x)) hv hv'
    rw [hE] at hh
    exact hh.trans (mul_le_mul_of_nonneg_right (by dsimp only [H]; linarith only [hk]) (Real.sqrt_nonneg _))
  have hF : 0 ≤ roundPhysicalSobolev J m hS := by
    unfold roundPhysicalSobolev
    apply Finset.sum_nonneg
    intro v _
    unfold roundPhysicalWordL2 roundPhysicalL2
    positivity
  have hr₀ : r t ≠ 0 := by linarith only [hr]
  have hRt (x : UnitSphere) : 0 < r t + roundPolynomialTrialWord n 1 [] z.1 x := by
    rw [trial_word_empty_apply]
    exact (by norm_num : (0 : ℝ) < 1 / 2).trans_le (htrap x).1
  have hm₀ (x : UnitSphere) : t / 2 ≤ roundSlowTrialMass n (ε ^ 2 * c₀) r t z.1 x := by
    rw [roundSlowTrialMass_apply n _ r t z.1 hRt, trial_word_empty_apply]
    exact (htrap x).2
  obtain ⟨l, F, hl, hF', hproj⟩ := trial_projected_slice n (by linarith only [hJ]) r S source
    (fun _ _ => rfl) z (half_pos ht) hr₀ hRt hm₀
  have htoLp {f : Space → ℝ} (hf : Continuous f) (G : C(UnitSphere, ℝ))
      (h : ∀ x : UnitSphere, f x = G x) :
      roundSphereL2 hf = ContinuousMap.toLp 2 sphereProb ℝ G := by
    unfold roundSphereL2
    congr 1
    ext x
    exact h x
  have hform : ContDiff ℝ ∞ (roundSlowReaction (r t) (deriv r t) W) :=
    (contDiff_const.div ((contDiff_const.add hW).mul contDiff_const)
      (fun y => mul_ne_zero (hR y).ne' hr₀)).mul hW
  have hlap := contDiff_const (c := ((J ^ 2)⁻¹ / 2 : ℝ)) |>.mul (contDiff_sphericalLaplaceAt hg)
  have hproj' := hslice (n := n) (J := J) (ε := ε) (c₀ := c₀) hJ ht htb hW u.property hg hS hr
    (fun y => (hR y).ne') (fun y => (heW y).symm ▸ (htrap y).1) hspeed (Real.sqrt_nonneg _)
    hF hsmall hone hwB hgB le_rfl hmA (by
      rw [htoLp ((hAc.mul hu).add hlap).continuous l (fun y => by
          rw [hl y]
          change A' t y * (u : Space → ℝ) y + ((J ^ 2)⁻¹ / 2) * sphericalLaplaceAt (g t) y =
            A t y * (u : Space → ℝ) y + ((J ^ 2)⁻¹ / 2) * sphericalLaplaceAt (g t) y
          rw [hAe y]),
        htoLp (hS.add hform).continuous F (fun y => by
          rw [hF' y]
          change S y + deriv r t / ((r t + W y) * r t) * W y = _
          rw [heW y])]
      exact hproj)
  rw [roundPolynomialTrialWord_apply, Real.norm_eq_abs]
  exact hproj'.2.1 v hv x

private theorem norm_derivative_le_of_roundSlow_increments {a b t q D : ℝ} {F : ℝ → ℝ}
    (ha : 0 < a) (hab : a < b) (ht : t ∈ Icc a b)
    (hF : HasDerivWithinAt F q (Icc a b) t)
    (hinc : ∀ s ∈ Icc a b, ∀ u ∈ Icc s b, ‖F u - F s‖ ≤ (D / s) * (u - s)) :
    ‖q‖ ≤ D / t := by
  have ht₀ : 0 < t := ha.trans_le ht.1
  have hne : (𝓝[Icc a b \ {t}] t).NeBot := by
    rw [← accPt_principal_iff_nhdsWithin, ← uniqueDiffWithinAt_iff_accPt]
    exact uniqueDiffOn_Icc hab t ht
  have hlim : Tendsto (fun s : ℝ => D / min s t) (𝓝[Icc a b \ {t}] t) (𝓝 (D / t)) := by
    have hc : ContinuousAt (fun s : ℝ => D / min s t) t :=
      continuousAt_const.div (continuous_id.continuousAt.min continuousAt_const)
        (by rw [min_self]; exact ht₀.ne')
    have hh : Tendsto (fun s : ℝ => D / min s t) (𝓝[Icc a b \ {t}] t)
        (𝓝 (D / min t t)) := hc.continuousWithinAt
    rwa [min_self] at hh
  apply le_of_tendsto_of_tendsto (hasDerivWithinAt_iff_tendsto_slope.mp hF).norm hlim
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs' : s ∈ Icc a b := hs.1
  have hst : s ≠ t := hs.2
  rw [slope_def_field, norm_div]
  apply (div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hst))).mpr
  rcases le_total s t with h | h
  · rw [min_eq_left h, Real.norm_eq_abs (s - t), abs_of_nonpos (sub_nonpos.mpr h),
      neg_sub, ← norm_neg (F s - F t), neg_sub]
    exact hinc s hs' t ⟨h, ht.2⟩
  · rw [min_eq_right h, Real.norm_eq_abs (s - t), abs_of_nonneg (sub_nonneg.mpr h)]
    exact hinc t ht s ⟨h, hs'.2⟩

private theorem roundSlow_scaled_word_limit_bounds
    {a b J c d B D : ℝ} {k : ℕ} (hk : 2 ≤ k) (ha : 0 < a) (hab : a < b)
    (hb : b ≤ 3 / 2) (hJ : 0 < J) (hd : 0 < d) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (r : ℝ → ℝ) (hr : ContDiff ℝ 2 r)
    (source : ℝ → C(UnitSphere, ℝ)) (hf : ContDiff ℝ 1 source)
    (z : (n : ℕ) → ℝ → roundPolynomialTrial n × roundPolynomialTrial n)
    (hz : ∀ n, IsIntervalODESolution (roundSlowTrialField n J c r source) (z n) a b)
    (u₀ : C(UnitSphere, ℝ)) (p : UnitSphere) (radius : ℝ → ℝ)
    (hinit : ∀ n, (z n a).1 = (roundPolynomialTrial n).orthogonalProjectionOnto
      (ContinuousMap.toLp 2 sphereProb ℝ u₀))
    (hg₀ : ∀ n, (z n a).2 = 0)
    (hrb : ∀ t ∈ Icc a b, d ≤ r t)
    (hpos : ∀ n t, t ∈ Icc a b → ∀ x,
      d ≤ r t + roundPolynomialTrialWord n 1 [] (z n t).1 x ∧
      d ≤ roundSlowTrialMass n c r t (z n t).1 x)
    (hspace : ∀ n t, t ∈ Icc a b → ∀ v : List (Fin 3 × Fin 3), v.length ≤ k + 1 →
      ∀ x : UnitSphere, ‖roundPolynomialTrialWord n J v (z n t).1 x‖ ≤ B)
    (htime : ∀ n t, t ∈ Icc a b → ∀ v : List (Fin 3 × Fin 3), v.length ≤ k →
      ∀ x : UnitSphere,
        ‖roundPolynomialTrialWord n J v (roundSlowTrialField n J c r source t (z n t)).1 x‖ ≤ D / t) :
    ∃ (φ : ℕ → ℕ) (W G : ℝ → C(UnitSphere, ℝ)), StrictMono φ ∧
      (∀ v : List (Fin 3 × Fin 3), v.length ≤ k →
        TendstoUniformly (fun n (q : Icc a b × UnitSphere) =>
          roundPolynomialTrialWord (φ n) J v (z (φ n) q.1).1 q.2)
          (fun q => scaledSphereWord J v (W q.1) q.2) atTop ∧
        TendstoUniformly (fun n (q : Icc a b × UnitSphere) =>
          roundPolynomialTrialWord (φ n) J v (z (φ n) q.1).2 q.2)
          (fun q => scaledSphereWord J v (G q.1) q.2) atTop) ∧
      EqOn (W a) u₀ (physicalRoundDisk p J (radius a)) ∧ G a = 0 ∧
      (∀ t ∈ Icc a b, ∀ x ∈ physicalRoundDisk p J (radius t),
        d ≤ r t + W t x ∧ d ≤ 1 / (r t + W t x) - 1 + t - c ∧
        HasDerivWithinAt (fun s => G s x) (-(1 / 2 : ℝ) * W t x)
          {s ∈ Icc a b | x ∈ physicalRoundDisk p J (radius s)} t ∧
        let q := (source t x - ((J ^ 2)⁻¹ / 2) * sphereLaplacian (G t) x +
          deriv r t / ((r t + W t x) * r t) * W t x) /
          (1 / (r t + W t x) - 1 + t - c)
        HasDerivWithinAt (fun s => W s x) q
          {s ∈ Icc a b | x ∈ physicalRoundDisk p J (radius s)} t ∧ ‖q‖ ≤ D / t) ∧
      (∀ v : List (Fin 3 × Fin 3), v.length ≤ k → ∀ t ∈ Icc a b, ∀ x : UnitSphere,
        ‖scaledSphereWord J v (W t) x‖ ≤ B ∧ ‖scaledSphereWord J v (G t) x‖ ≤ B) ∧
      ∀ v : List (Fin 3 × Fin 3), v.length ≤ k → ∀ s ∈ Icc a b, ∀ t ∈ Icc s b,
        ∀ x : UnitSphere,
          ‖scaledSphereWord J v (W t) x - scaledSphereWord J v (W s) x‖ ≤ (D / s) * (t - s) := by
  let w n t := (z n t).1
  let g n t := (z n t).2
  let u n t := (roundSlowTrialField n J c r source t (z n t)).1
  let B' : ℝ≥0 := ⟨B, hB⟩
  let D' : ℝ≥0 := ⟨D / a, div_nonneg hD ha.le⟩
  have hzc (n : ℕ) : ContinuousOn (z n) (Icc a b) := HasDerivWithinAt.continuousOn (hz n)
  have hg (n : ℕ) (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (g n) (-(1 / 2 : ℝ) • w n t) (Icc a b) t := by
    let E := ContinuousLinearMap.snd ℝ (roundPolynomialTrial n) (roundPolynomialTrial n)
    have hh := E.hasFDerivAt.comp_hasDerivWithinAt t (hz n t ht)
    change HasDerivWithinAt (g n) (roundSlowTrialField n J c r source t (z n t)).2
      (Icc a b) t at hh
    simpa only [trial_field_snd] using hh
  have hwt (n : ℕ) (v : List (Fin 3 × Fin 3)) (x : UnitSphere) (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt (fun s => roundPolynomialTrialWord n J v (w n s) x)
        (roundPolynomialTrialWord n J v (u n t) x) (Icc a b) t :=
    let E := (ContinuousMap.evalCLM ℝ x).comp ((roundPolynomialTrialWord n J v).comp
      (ContinuousLinearMap.fst ℝ (roundPolynomialTrial n) (roundPolynomialTrial n)))
    E.hasFDerivAt.comp_hasDerivWithinAt t (hz n t ht)
  obtain ⟨φ, hφ, W, hW⟩ := exists_subseq_roundSlowTrial_integrated_words hab.le hJ k w g B' D'
    (fun n => (hzc n).fst) hg₀ hg hspace (fun n x v hv t ht =>
      ⟨_, (htime n t ht v hv x).trans (div_le_div_of_nonneg_left hD ha ht.1), hwt n v x t ht⟩)
  let G (v : List (Fin 3 × Fin 3)) (t : ℝ) := ∫ s in a..t, -(1 / 2 : ℝ) • W v s
  have hGconv (v : List (Fin 3 × Fin 3)) (hv : v.length ≤ k) :
      TendstoUniformlyOn (fun n t => roundPolynomialTrialWord (φ n) J v (g (φ n) t))
        (G v) atTop (Icc a b) := (hW v hv).2.2.2
  have hcw (v : List (Fin 3 × Fin 3)) (hv : v.length ≤ k) :
      ContinuousOn (W v) (Icc a b) := (hW v hv).1
  have hcg (v : List (Fin 3 × Fin 3)) (hv : v.length ≤ k) :
      ContinuousOn (G v) (Icc a b) := (hGconv v hv).continuousOn
        (Eventually.of_forall (fun n => (roundPolynomialTrialWord (φ n) J v).continuous.comp_continuousOn
          (hzc (φ n)).snd)).frequently
  obtain ⟨L, hL, hlconv, hlap⟩ := roundSlowTrial_halfLaplace_limit hJ.ne' (fun n => g (φ n))
    (fun n => (hzc (φ n)).snd) G (fun v hv => hGconv v (hv.trans hk))
  have hwconv : TendstoUniformlyOn
      (fun n t => roundPolynomialTrialWord (φ n) 1 [] (w (φ n) t)) (W []) atTop (Icc a b) :=
    ((hW [] (Nat.zero_le _)).2.2.1).congr (Eventually.of_forall fun n t _ => by
      ext x
      rw [trial_word_empty_apply, trial_word_empty_apply])
  have hwb : ∃ M : ℝ, ∀ n t, t ∈ Icc a b →
      ‖roundPolynomialTrialWord (φ n) 1 [] (w (φ n) t)‖ ≤ M := by
    refine ⟨B, fun n t ht => (ContinuousMap.norm_le _ hB).mpr fun x => ?_⟩
    rw [trial_word_empty_apply, ← trial_word_empty_apply (φ n) J]
    exact hspace (φ n) t ht [] (Nat.zero_le _) x
  have hlim := roundSlowTrial_classical_mass_limit hab hd hφ r hr source hf
    (fun n => z (φ n)) (fun n => hz (φ n)) (W []) L (hcw [] (Nat.zero_le _)) hL
    hwconv hlconv hwb hrb (fun n => hpos (φ n))
  obtain ⟨htrace, hrestrict⟩ := roundSlowTrial_restrict_physicalRoundDisk hφ p radius
    (fun n => w (φ n)) u₀ (W []) u₀ _ (fun n => congrArg Subtype.val (hinit (φ n)))
    hab.le hwconv (fun _ _ => rfl) (fun t ht x => (hlim t ht x).2.2)
  have hWnorm (v : List (Fin 3 × Fin 3)) (hv : v.length ≤ k) (t : ℝ) (ht : t ∈ Icc a b) :
      ‖W v t‖ ≤ B := by
    have htend := ((hW v hv).2.2.1.tendsto_at ht).norm
    exact le_of_tendsto htend (Eventually.of_forall fun n =>
      (ContinuousMap.norm_le _ hB).mpr (hspace (φ n) t ht v (hv.trans (Nat.le_succ _))))
  have hGnorm (v : List (Fin 3 × Fin 3)) (hv : v.length ≤ k) (t : ℝ) (ht : t ∈ Icc a b) :
      ‖G v t‖ ≤ B := by
    calc
      _ ≤ B / 2 * (t - a) := by
        simpa only [G, abs_of_nonneg (sub_nonneg.mpr ht.1), mul_comm] using
          (intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := t)
            (C := B / 2) (f := fun s => -(1 / 2 : ℝ) • W v s) (fun s hs => by
              rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
              rw [uIoc_of_le ht.1] at hs
              have h := hWnorm v hv s ⟨hs.1.le, hs.2.trans ht.2⟩
              linarith only [h]))
      _ ≤ B := by nlinarith only [hB, ht.2, hb, ha, mul_nonneg hB (show 0 ≤ 2 - (t - a) by linarith only [ht.2, hb, ha])]
  have hGword (v : List (Fin 3 × Fin 3)) (hv : v.length ≤ k)
      (t : ℝ) (ht : t ∈ Icc a b) (x : UnitSphere) :
      scaledSphereWord J v (G [] t) x = G v t x := by
    let values' (q : Icc a b × UnitSphere) (v : {v : List (Fin 3 × Fin 3) // v.length ≤ k}) :=
      G v.val q.1 q.2
    have hc (v : {v : List (Fin 3 × Fin 3) // v.length ≤ k}) :
        Continuous (fun q => values' q v) :=
      continuous_eval.comp ((continuousOn_iff_continuous_domRestrict.mp (hcg v.1 v.2)).comp
        continuous_fst |>.prodMk continuous_snd)
    have hl (v : {v : List (Fin 3 × Fin 3) // v.length ≤ k}) :=
      (roundSlow_uniformOn_continuousMap_iff.mp (hGconv v.1 v.2))
    exact roundSlow_scaledSphereWord_eq_limit hJ.ne'
      (fun n t => contDiff_of_mem_roundPolynomialSpace (roundPolynomialTrialLift n (g n t)).property)
      values' hc (fun v => by simpa only [roundPolynomialTrialWord_apply, values'] using hl v)
      ⟨t, ht⟩ v hv x
  have hinc (v : List (Fin 3 × Fin 3)) (hv : v.length ≤ k) (s : ℝ) (hs : s ∈ Icc a b)
      (t : ℝ) (ht : t ∈ Icc s b) (x : UnitSphere) :
      ‖scaledSphereWord J v (W [] t) x - scaledSphereWord J v (W [] s) x‖ ≤
        (D / s) * (t - s) := by
    have htb : t ∈ Icc a b := ⟨hs.1.trans ht.1, ht.2⟩
    have hseq (n : ℕ) :
        ‖roundPolynomialTrialWord n J v (w n t) x - roundPolynomialTrialWord n J v (w n s) x‖ ≤
          (D / s) * (t - s) := by
      have hsub : Icc s t ⊆ Icc a b := Icc_subset_Icc hs.1 ht.2
      exact norm_image_sub_le_of_norm_deriv_le_segment'
        (fun y hy => (hwt n v x y (hsub hy)).mono hsub)
        (fun y hy => (htime n y (hsub (Ico_subset_Icc_self hy)) v hv x).trans
          (div_le_div_of_nonneg_left hD (ha.trans_le hs.1) hy.1)) t ⟨ht.1, le_rfl⟩
    let E : C(UnitSphere, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ x
    have htend := (E.continuous.tendsto (W v t)).comp ((hW v hv).2.2.1.tendsto_at htb)
    have hsend := (E.continuous.tendsto (W v s)).comp ((hW v hv).2.2.1.tendsto_at hs)
    rw [← (hW v hv).2.1 ⟨t, htb⟩ x, ← (hW v hv).2.1 ⟨s, hs⟩ x]
    exact le_of_tendsto (htend.sub hsend).norm (Eventually.of_forall fun n => hseq (φ n))

  refine ⟨φ, W [], G [], hφ, ?_, htrace, intervalIntegral.integral_same, ?_, ?_, hinc⟩
  · intro v hv
    refine ⟨?_, ?_⟩
    · convert (roundSlow_uniformOn_continuousMap_iff.mp (hW v hv).2.2.1) using 1
      exact funext fun q => ((hW v hv).2.1 q.1 q.2).symm
    · convert (roundSlow_uniformOn_continuousMap_iff.mp (hGconv v hv)) using 1
      exact funext fun q => hGword v hv q.1 q.1.property q.2
  · intro t ht x hx
    refine ⟨(hlim t ht x).1, (hlim t ht x).2.1, ?_, ?_⟩
    · let E : C(UnitSphere, ℝ) →L[ℝ] ℝ := ContinuousMap.evalCLM ℝ x
      have hc : ContinuousOn (fun s => -(1 / 2 : ℝ) * W [] s x) (Icc a b) :=
        (E.continuous.comp_continuousOn (hcw [] (Nat.zero_le _))).const_mul _
      have he (s : ℝ) (hs : s ∈ Icc a b) :
          G [] s x = ∫ τ in a..s, -(1 / 2 : ℝ) * W [] τ x := by
        have hsub : uIcc a s ⊆ Icc a b := by
          rw [uIcc_of_le hs.1]
          exact Icc_subset_Icc_right hs.2
        have hi : IntervalIntegrable (fun τ => -(1 / 2 : ℝ) • W [] τ) volume a s :=
          (((hcw [] (Nat.zero_le _)).const_smul (-(1 / 2 : ℝ))).mono hsub).intervalIntegrable
        exact (E.intervalIntegral_comp_comm hi).symm
      exact ((roundSlow_hasDerivWithinAt_integral ht hc).congr_of_mem he ht).mono fun _ h => h.1
    · dsimp only
      rw [← hlap t ht x]
      refine ⟨hrestrict t ht x hx, norm_derivative_le_of_roundSlow_increments ha hab ht
        (hlim t ht x).2.2 (fun s hs u hu => ?_)⟩
      exact hinc [] (Nat.zero_le _) s hs u hu x
  · intro v hv t ht x
    rw [← (hW v hv).2.1 ⟨t, ht⟩ x, hGword v hv t ht x]
    exact ⟨(ContinuousMap.norm_coe_le_norm _ x).trans (hWnorm v hv t ht),
      (ContinuousMap.norm_coe_le_norm _ x).trans (hGnorm v hv t ht)⟩

/-- The outgoing round slow perturbation has a classical solution on the
physical disks through the prescribed final time. One subsequence converges
for both fields and their retained rotation words. The limit has the cutoff
trace and preserves the spatial bounds and time-increment estimates. -/
theorem eventually_exists_roundSlow_classical_on_disks
    {m : ℕ} (hm : 8 ≤ m) {R₀ ν K V N : ℝ}
    (hR₀ : 1 ≤ R₀) (hν : 0 < ν) (hK : 0 ≤ K) (hV : 0 ≤ V) (hN : 0 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {J c₀ b : ℝ}, 4 ≤ J →
      ∀ {f S : Space → ℝ} (hf : ContDiff ℝ ∞ f) (hS : ContDiff ℝ ∞ S)
        (r : ℝ → ℝ), ContDiff ℝ ∞ r →
      let a := ε ^ 2 * R₀
      a < b → b ≤ 3 / 2 →
      (∀ t ∈ Icc a b, 3 / 4 ≤ r t ∧ |deriv r t| ≤ V * ε ^ 2 / t ∧
        |outgoingSlowA ε c₀ t (r t) - t| ≤ K * ε ^ 2 * (1 + Real.log R₀ + Real.log (t / a))) →
      (∀ t ∈ Icc a b, |outgoingSlowA ε c₀ t (r t) - t| ≤ t / 4) →
      (∀ v : List (Fin 3 × Fin 3), v.length ≤ m → localSquareNorm (physicalSphereArea J) univ
        (scaledSphereWord J v (fun x => f (x : Space))) ≤ N * ε ^ (2 + ν)) →
      (∀ v : List (Fin 3 × Fin 3), v.length ≤ m → localSquareNorm (physicalSphereArea J) univ
        (scaledSphereWord J v (fun x => S (x : Space))) ≤ N * ε ^ (2 + ν)) →
      ∀ (p : UnitSphere) (radius : ℝ → ℝ),
        let source : ℝ → C(UnitSphere, ℝ) :=
          fun _ => ⟨fun x => S x, hS.continuous.comp continuous_subtypeVal⟩
        ∃ (z : (n : ℕ) → ℝ → roundPolynomialTrial n × roundPolynomialTrial n)
          (φ : ℕ → ℕ) (W G : ℝ → C(UnitSphere, ℝ)), StrictMono φ ∧
        (∀ n, ContDiff ℝ ∞ (z n) ∧
          (z n a).1 = (roundPolynomialTrial n).orthogonalProjectionOnto (roundSphereL2 hf.continuous) ∧
          (z n a).2 = 0 ∧
          IsIntervalODESolution (roundSlowTrialField n J (ε ^ 2 * c₀) r source) (z n) a b ∧
          ∀ t ∈ Icc a b, ∀ v : List (Fin 3 × Fin 3), v.length ≤ m - 3 → ∀ x : UnitSphere,
            ‖roundPolynomialTrialWord n J v (roundSlowTrialField n J (ε ^ 2 * c₀) r source t (z n t)).1 x‖ ≤
              C * ε ^ (2 + ν / 2) / t) ∧
        (∀ v : List (Fin 3 × Fin 3), v.length ≤ m - 3 →
          TendstoUniformly (fun n (q : Icc a b × UnitSphere) =>
            roundPolynomialTrialWord (φ n) J v (z (φ n) q.1).1 q.2)
            (fun q => scaledSphereWord J v (W q.1) q.2) atTop ∧
          TendstoUniformly (fun n (q : Icc a b × UnitSphere) =>
            roundPolynomialTrialWord (φ n) J v (z (φ n) q.1).2 q.2)
            (fun q => scaledSphereWord J v (G q.1) q.2) atTop) ∧
        EqOn (W a) (fun x => f (x : Space)) (physicalRoundDisk p J (radius a)) ∧ G a = 0 ∧
        (∀ t ∈ Icc a b, ∀ x ∈ physicalRoundDisk p J (radius t),
          1 / 2 ≤ r t + W t x ∧ t / 2 ≤ outgoingSlowA ε c₀ t (r t + W t x) ∧
          outgoingSlowA ε c₀ t (r t + W t x) ≤ 2 * t ∧
          HasDerivWithinAt (fun s => G s x) (-(1 / 2 : ℝ) * W t x)
            {s ∈ Icc a b | x ∈ physicalRoundDisk p J (radius s)} t ∧
          let q := (S x - ((J ^ 2)⁻¹ / 2) * sphereLaplacian (G t) x +
            deriv r t / ((r t + W t x) * r t) * W t x) /
            outgoingSlowA ε c₀ t (r t + W t x)
          HasDerivWithinAt (fun s => W s x) q
            {s ∈ Icc a b | x ∈ physicalRoundDisk p J (radius s)} t ∧
          ‖q‖ ≤ C * ε ^ (2 + ν / 2) / t) ∧
        (∀ v : List (Fin 3 × Fin 3), v.length ≤ m - 3 → ∀ t ∈ Icc a b, ∀ x : UnitSphere,
          ‖scaledSphereWord J v (W t) x‖ ≤ 268 * ε ^ (2 + ν / 2) ∧
          ‖scaledSphereWord J v (G t) x‖ ≤ 268 * ε ^ (2 + ν / 2)) ∧
        ∀ v : List (Fin 3 × Fin 3), v.length ≤ m - 3 →
          ∀ s ∈ Icc a b, ∀ t ∈ Icc s b, ∀ x : UnitSphere,
          ‖scaledSphereWord J v (W t) x - scaledSphereWord J v (W s) x‖ ≤
            (C * ε ^ (2 + ν / 2) / s) * (t - s) := by
  classical
  obtain ⟨δ, C₀, hδ, hC₀, hslice⟩ := roundSlowTrial_slice_word_bounds hm hV
  let k : ℝ := (roundPhysicalWords m).card
  let H := 2 * (k + 1)
  have hk : 0 ≤ k := by positivity
  have hH : 0 < H := by dsimp only [H]; positivity
  let C := C₀ * (1 + k * N)
  have hC : 0 < C := mul_pos hC₀ (by positivity)
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_mem_nhdsWithin,
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds,
    eventually_roundSlow_power_lt (half_pos hν) (div_pos (lt_min hδ zero_lt_one) hH),
    eventually_exists_roundSlowTrial_common_lifespan hm hR₀ hν hK hV hN]
    with ε hε hε₁ hp hcommon
  intro J c₀ b hJ f S hf hS r hr a hab hb href hquarter hdata hcut p radius
  let d := min (1 / 2 : ℝ) (a / 2)
  have hεp : 0 < ε := hε
  have ha : 0 < a := mul_pos (sq_pos_of_pos hεp) (zero_lt_one.trans_le hR₀)
  have hd : 0 < d := lt_min (by norm_num) (half_pos ha)
  let B := ε ^ (2 + ν / 2)
  have hB : 0 < B := Real.rpow_pos_of_pos hεp _
  have hsrc : ε ^ (2 + ν) ≤ B :=
    Real.rpow_le_rpow_of_exponent_ge hεp hε₁.le (by linarith only [hν])
  have hp' : H * ε ^ (ν / 2) ≤ min δ 1 :=
    (mul_comm H _).le.trans ((lt_div_iff₀ hH).mp hp).le
  have hεa : ε ^ 2 ≤ a := le_mul_of_one_le_right (sq_nonneg _) hR₀
  have hBa : H * B ≤ ε ^ 2 * min δ 1 := by
    have hpow : B = ε ^ 2 * ε ^ (ν / 2) := by dsimp only [B]; rw [Real.rpow_add hεp, Real.rpow_two]
    rw [hpow, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hp' (sq_nonneg _)
  have hB₁ : H * B ≤ 1 := hBa.trans (by
    have hmin : 0 ≤ min δ (1 : ℝ) := le_min hδ.le zero_le_one
    calc
      _ ≤ 1 * 1 := mul_le_mul (pow_le_one₀ hεp.le hε₁.le) (min_le_right _ _) hmin zero_le_one
      _ = _ := one_mul _)
  let source : ℝ → C(UnitSphere, ℝ) := fun _ => ⟨fun x => S x, hS.continuous.comp continuous_subtypeVal⟩
  let u₀ : C(UnitSphere, ℝ) := ⟨fun x => f x, hf.continuous.comp continuous_subtypeVal⟩
  choose z hzc hinit hg₀ hz hE using hcommon hJ hf hS r hr hab hb href hquarter hdata hcut
  obtain ⟨ρ, hρ, hρpos, hρeq⟩ := exists_positive_smooth_identity
  have hspace (n : ℕ) (t : ℝ) (ht : t ∈ Icc a b) (v : List (Fin 3 × Fin 3))
      (hv : v.length ≤ m - 3 + 1) (x : UnitSphere) :
      ‖roundPolynomialTrialWord n J v (z n t).1 x‖ ≤ 268 * B := by
    let w (s : ℝ) : Space → ℝ := roundPolynomialTrialLift n (z n s).1
    let g (s : ℝ) : Space → ℝ := roundPolynomialTrialLift n (z n s).2
    let A s (y : Space) := outgoingSlowA ε c₀ s (r s + w s y)
    let A' s (y : Space) := outgoingSlowA ε c₀ s (ρ (r s + w s y))
    have heq (y : UnitSphere) : A' t y = A t y :=
      congrArg (outgoingSlowA ε c₀ t) (hρeq ((hE n t ht).1 y).1)
    have hAc : Continuous (A' t) := by
      have hw := (contDiff_of_mem_roundPolynomialSpace (roundPolynomialTrialLift n (z n t).1).property).continuous
      exact (((continuous_const.div (hρ.continuous.comp (continuous_const.add hw))
        (fun y => (hρpos (r t + w t y)).ne')).sub continuous_const).add
        continuous_const).sub continuous_const
    have hEeq := roundSlow_energy_eq_of_mass_trace (J := J) (m := m) (w := w) (g := g) heq
    have hh := norm_roundSlowTrialWord_le_normalized_energy n m hJ (ha.trans_le ht.1) A'
      (fun s => (z n s).1) (fun s => (z n s).2) hAc
      (fun y => (heq y).symm ▸ ((hE n t ht).1 y).2.1.le) v (by omega) x
    change _ ≤ 268 * √(roundSlowProjectedEnergy J m A' w g t / t) at hh
    rw [hEeq] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (hE n t ht).2.le (by norm_num))
  have hSbound : roundPhysicalSobolev J m hS ≤ k * (N * B) := by
    unfold roundPhysicalSobolev
    calc
      _ ≤ ∑ _ ∈ roundPhysicalWords m, N * B := by
        apply Finset.sum_le_sum
        intro v hv
        rw [roundPhysicalWordL2_eq_localSquareNorm]
        exact (hcut v (mem_roundPhysicalWords.mp hv)).trans (mul_le_mul_of_nonneg_left hsrc hN)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have htime (n : ℕ) (t : ℝ) (ht : t ∈ Icc a b) (v : List (Fin 3 × Fin 3))
      (hv : v.length ≤ m - 3) (x : UnitSphere) :
      ‖roundPolynomialTrialWord n J v (roundSlowTrialField n J (ε ^ 2 * c₀) r source t (z n t)).1 x‖ ≤
        C * B / t := by
    have ht₀ := ha.trans_le ht.1
    have hspeed : ‖deriv r t‖ ≤ V := by
      rw [Real.norm_eq_abs]
      exact (href t ht).2.1.trans ((div_le_iff₀ ht₀).mpr
        (mul_le_mul_of_nonneg_left (hεa.trans ht.1) hV))
    let w (s : ℝ) : Space → ℝ := roundPolynomialTrialLift n (z n s).1
    let g (s : ℝ) : Space → ℝ := roundPolynomialTrialLift n (z n s).2
    let A s (y : Space) := outgoingSlowA ε c₀ s (r s + w s y)
    let e := √(roundSlowProjectedEnergy J m A w g t / t)
    have heB : e ≤ B := (hE n t ht).2.le
    have hsmall : H * e ≤ δ * t :=
      (mul_le_mul_of_nonneg_left heB hH.le).trans (hBa.trans
        ((mul_le_mul (hεa.trans ht.1) (min_le_left _ _) (le_min hδ.le zero_le_one) ht₀.le).trans_eq
          (mul_comm _ _)))
    have hone : H * e ≤ 1 := (mul_le_mul_of_nonneg_left heB hH.le).trans hB₁
    have hh := hslice hJ ht₀ (ht.2.trans hb) r
      ((by norm_num : (1 / 2 : ℝ) ≤ 3 / 4).trans (href t ht).1) hspeed hS (z n t)
      (fun y => ⟨((hE n t ht).1 y).1, ((hE n t ht).1 y).2.1.le⟩)
      hsmall hone v (by omega) x
    refine hh.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add heB hSbound) hC₀.le |>.trans_eq ?_) ht₀.le)
    dsimp only [C]
    ring
  have hpos (n : ℕ) (t : ℝ) (ht : t ∈ Icc a b) (x : UnitSphere) :
      d ≤ r t + roundPolynomialTrialWord n 1 [] (z n t).1 x ∧
      d ≤ roundSlowTrialMass n (ε ^ 2 * c₀) r t (z n t).1 x := by
    have hx (y : UnitSphere) : 1 / 2 ≤ r t + roundPolynomialTrialWord n 1 [] (z n t).1 y := by
      rw [trial_word_empty_apply]
      exact ((hE n t ht).1 y).1
    refine ⟨(min_le_left _ _).trans (hx x), ?_⟩
    rw [roundSlowTrialMass_apply n _ r t _ (fun y => (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hx y)),
      trial_word_empty_apply]
    exact (min_le_right _ _).trans ((by linarith only [ht.1] : a / 2 ≤ t / 2).trans
      ((hE n t ht).1 x).2.1.le)
  obtain ⟨φ, W, G, hφ, hconv, htrace, hG, hsol, hwords, hinc⟩ :=
    roundSlow_scaled_word_limit_bounds (k := m - 3) (by omega) ha hab hb
      (by linarith only [hJ]) hd (by positivity) (by positivity) r (hr.of_le (by simp)) source
      contDiff_const z hz u₀ p radius hinit hg₀
      (fun t ht => (min_le_left _ _).trans ((by norm_num : (1 / 2 : ℝ) ≤ 3 / 4).trans (href t ht).1))
      hpos hspace htime
  refine ⟨z, φ, W, G, hφ, fun n => ⟨hzc n, hinit n, hg₀ n, hz n, htime n⟩,
    hconv, htrace, hG, ?_, hwords, hinc⟩
  intro t ht x hx
  have hwlim : Tendsto
      (fun n => (roundPolynomialTrialLift (φ n) (z (φ n) t).1 : Space → ℝ) x) atTop
      (𝓝 (W t x)) := by
    simpa only [trial_word_empty_apply, scaledSphereWord] using
      (hconv [] (Nat.zero_le _)).1.tendsto_at (⟨t, ht⟩, x)
  have hRlim : Tendsto
      (fun n => r t + (roundPolynomialTrialLift (φ n) (z (φ n) t).1 : Space → ℝ) x) atTop
      (𝓝 (r t + W t x)) := tendsto_const_nhds.add hwlim
  have hR : 1 / 2 ≤ r t + W t x := ge_of_tendsto hRlim
    (Eventually.of_forall fun n => ((hE (φ n) t ht).1 x).1)
  have hAcont : ContinuousAt (outgoingSlowA ε c₀ t) (r t + W t x) :=
    (((continuousAt_const.div continuousAt_id
      ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hR).ne').sub continuousAt_const).add
        continuousAt_const).sub continuousAt_const
  have hAlim := hAcont.tendsto.comp hRlim
  have hAl : t / 2 ≤ outgoingSlowA ε c₀ t (r t + W t x) := ge_of_tendsto hAlim
    (Eventually.of_forall fun n => ((hE (φ n) t ht).1 x).2.1.le)
  have hAu : outgoingSlowA ε c₀ t (r t + W t x) ≤ 2 * t := le_of_tendsto hAlim
    (Eventually.of_forall fun n => ((hE (φ n) t ht).1 x).2.2.le)
  exact ⟨hR, hAl, hAu, (hsol t ht x hx).2.2⟩

end NLW
