module

public import NLW.Angular.LayerMovingDefect
public import NLW.Angular.MovingTilt
public import NLW.Angular.OutgoingPrimitive
public import NLW.Angular.InwardVaryTrace

import NLW.Angular.WithinIntegration
import NLW.Angular.LayerFrozenCoefficients
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Scaled outgoing motion and its incident interface charge -/

public section

open Set
open scoped ContDiff Interval BigOperators

namespace NLW

/-- The outgoing profile in independent scaled radius, slow position and angles. -/
@[expose] noncomputable def layerActualOutgoing (N Λ : ℕ) (lam : ℝ × ℝ → ℝ)
    (ε : ℝ) (p : ℝ × (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  qOut N Λ lam ε (1 + ε * p.1) p.2.1 p.2.2

private noncomputable def meanOutgoingRoot (N Λ : ℕ) (i : AngularIndex N) (κ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, outgoingAngularRoot N Λ i (1 + t * (κ - 1))

private theorem contDiffAt_meanOutgoingRoot {N Λ : ℕ} (i : AngularIndex N)
    {δ κ : ℝ} (hδ : 0 < δ) (hκ : κ < 1 + δ)
    (hn : angularTemporal N i ≠ 0)
    (hd : ∀ t < 1 + δ, 0 < outgoingDiscriminant (angularTemporal N i)
      (planarNormSq (angularWaveVector N Λ i)) t) :
    ContDiffAt ℝ ∞ (meanOutgoingRoot N Λ i) κ := by
  refine (contDiffOn_unit_intervalIntegral (U := Iio (1 + δ))
    (F := fun u t ↦ outgoingAngularRoot N Λ i (1 + t * (u - 1)))
    (convex_Iio _) isOpen_Iio.uniqueDiffOn ?_ κ hκ).contDiffAt
      (isOpen_Iio.mem_nhds hκ)
  intro z hz
  have hu : z.1 < 1 + δ := hz.1
  have hz' : 1 + z.2 * (z.1 - 1) < 1 + δ := by
    have h := mul_le_mul_of_nonneg_left
      (show z.1 - 1 ≤ δ by linarith only [hu]) hz.2.1
    rcases eq_or_lt_of_le hz.2.2 with he | ht
    · rw [he, one_mul]
      linarith only [hu]
    · have h' := mul_lt_mul_of_pos_right ht hδ
      linarith only [h, h']
  have hh := contDiffAt_outgoing_root (j := ∞) hn (hd _ hz')
  exact (hh.comp z (by fun_prop)).contDiffWithinAt

private theorem outgoingAngularPhase_eq_meanOutgoingRoot (N Λ : ℕ)
    (i : AngularIndex N) {ε : ℝ} (hε : ε ≠ 0) (x : ℝ) (θ : ℝ × ℝ) :
    outgoingAngularPhase N Λ ε i (1 + ε * x) θ =
      angularPhase (angularLabel N i) (angularOffset N i) θ -
        x * meanOutgoingRoot N Λ i (1 + ε * x) := by
  have hsub : 1 + ε * x - 1 = ε * x := by ring
  have h := intervalIntegral.smul_integral_comp_mul_right
    (fun t ↦ outgoingAngularRoot N Λ i (t + 1)) (a := 0) (b := 1) (ε * x)
  rw [zero_mul, one_mul, intervalIntegral.integral_comp_add_right, zero_add,
    add_comm (ε * x) 1, smul_eq_mul] at h
  unfold outgoingAngularPhase meanOutgoingRoot
  rw [hsub]
  have h' : ε * x * (∫ t in (0 : ℝ)..1, outgoingAngularRoot N Λ i (1 + t * (ε * x))) =
      ∫ t in (1 : ℝ)..1 + ε * x, outgoingAngularRoot N Λ i t := by
    simpa only [add_comm (_ * _) (1 : ℝ)] using h
  rw [← h']
  field_simp [hε]

private noncomputable def layerActualOutgoingJoint (N Λ : ℕ) (lam : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  ∑ i : AngularIndex N,
    outgoingIncidentWave (angularTemporal N i) (angularWaveVector N Λ i)
      (incidentAmplitude N Λ lam)
      (1 + p.1 * p.2.1, p.2.2.1,
        angularPhase (angularLabel N i) (angularOffset N i) p.2.2.2 -
          p.2.1 * meanOutgoingRoot N Λ i (1 + p.1 * p.2.1))

private theorem layerActualOutgoing_eq_joint (N Λ : ℕ) (lam : ℝ × ℝ → ℝ)
    {ε : ℝ} (hε : ε ≠ 0) :
    layerActualOutgoing N Λ lam ε = fun p ↦ layerActualOutgoingJoint N Λ lam (ε, p) := by
  funext p
  unfold layerActualOutgoing layerActualOutgoingJoint qOut
  simp only [outgoingAngularPhase_eq_meanOutgoingRoot N Λ _ hε]

/-- The actual incident amplitudes keep the outgoing angular inversion
uniformly away from characteristic crossing on the backward half-line. -/
theorem layer_actual_outgoing_angle_jacobian_ge_half {N Λ : ℕ} {lam : ℝ × ℝ → ℝ}
    (hN : 2457600 ≤ N) (hΛ : 0 < Λ) (hrange : ∀ y, lam y ∈ Icc (0 : ℝ) 1)
    (i : AngularIndex N) {κ : ℝ} (hκ : κ ≤ 1) (y : ℝ × ℝ) (θ : ℝ) :
    1 / 2 ≤ 1 - outgoingIncidentShift (angularTemporal N i)
      (planarNormSq (angularWaveVector N Λ i)) κ * incidentAmplitude N Λ lam y * Real.sin θ := by
  let m := outgoingIncidentShift (angularTemporal N i)
    (planarNormSq (angularWaveVector N Λ i)) κ * incidentAmplitude N Λ lam y
  have hN₁ : 1 ≤ N := by omega
  have hb : |m| ≤ (1 / 2 : ℝ) := by
    refine (abs_outgoingAngular_shift_mul_le hN₁ (Nat.cast_pos.mpr hΛ) hrange i hκ y).trans ?_
    have hN' : (2457600 : ℝ) ≤ N := by exact_mod_cast hN
    have hNp : 0 < (N : ℝ) := Nat.cast_pos.mpr hN₁
    exact (div_le_iff₀ hNp).mpr (by linarith only [hN'])
  have hh : m * Real.sin θ ≤ 1 / 2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans hb
  change (1 / 2 : ℝ) ≤ 1 - m * Real.sin θ
  linarith only [hh]

/-- A common smooth branch for every outgoing incident mode and every
admissible envelope. The branch includes a fixed interval to the right of
the matching section. -/
theorem exists_layer_actual_outgoing_primitive_region {N Λ : ℕ}
    (hN : 2457600 ≤ N) (hΛ : 0 < Λ) :
    ∃ δ > (0 : ℝ), ∀ (lam : ℝ × ℝ → ℝ), ContDiff ℝ ∞ lam →
      (∀ y, lam y ∈ Icc (0 : ℝ) 1) →
      ∀ i : AngularIndex N, ∀ t < 1 + δ, ∀ y θ,
        (t, y, θ) ∈ outgoingPrimitiveRegion (angularTemporal N i) (angularWaveVector N Λ i)
          (incidentAmplitude N Λ lam) := by
  obtain ⟨δ, hδ, hext⟩ := exists_qOut_right_extension hN hΛ
  let U := ⋂ i : AngularIndex N, {t : ℝ | 0 < outgoingDiscriminant (angularTemporal N i)
    (planarNormSq (angularWaveVector N Λ i)) t}
  have hU : IsOpen U := by
    apply isOpen_iInter_of_finite
    intro i
    apply isOpen_lt continuous_const
    unfold outgoingDiscriminant
    fun_prop
  have h1 : (1 : ℝ) ∈ U := by
    apply mem_iInter.mpr
    intro i
    simp [outgoingDiscriminant]
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp hU 1 h1
  let σ := min δ (ρ / 2)
  refine ⟨σ, lt_min hδ (by positivity), fun lam hlam hrange i t ht y θ ↦ ?_⟩
  have hdisc (u : ℝ) (hu : u < 1 + σ) :
      0 < outgoingDiscriminant (angularTemporal N i)
        (planarNormSq (angularWaveVector N Λ i)) u := by
    rcases le_total u 1 with hu₀ | hu₀
    · exact zero_lt_one.trans_le (one_le_outgoing_discriminant (by unfold planarNormSq; positivity) hu₀)
    · apply mem_iInter.mp (hball _) i
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu₀)]
      have hh : σ ≤ ρ / 2 := min_le_right _ _
      linarith only [hh, hu, hρ]
  have hmem := (hext lam hlam hrange).1
  let V : Set (ℝ × (ℝ × ℝ) × ℝ) := Iio (1 + σ) ×ˢ univ
  have ho : IsOpen V := isOpen_Iio.prod isOpen_univ
  have hsub : V ⊆ {p | 0 < outgoingDiscriminant (angularTemporal N i)
      (planarNormSq (angularWaveVector N Λ i)) p.1 ∧
      ∀ z, (p.1, p.2.1, z) ∈ outgoingIncidentRegion (angularTemporal N i)
        (angularWaveVector N Λ i) (incidentAmplitude N Λ lam)} := by
    intro p hp
    have hr : p.1 < 1 + σ := hp.1
    exact ⟨hdisc _ hr, fun z ↦ hmem i _ (hr.le.trans (add_le_add_right (min_le_left _ _) _)) _ z⟩
  exact interior_maximal hsub ho (show (t, y, θ) ∈ V from ⟨ht, mem_univ _⟩)

private theorem exists_contDiffAt_layerActualOutgoingJoint {N Λ : ℕ} {lam : ℝ × ℝ → ℝ}
    (hN : 2457600 ≤ N) (hΛ : 0 < Λ) (hlam : ContDiff ℝ ∞ lam)
    (hrange : ∀ y, lam y ∈ Icc (0 : ℝ) 1) :
    ∃ δ > 0, ∀ p : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ), 1 + p.1 * p.2.1 < 1 + δ →
      ContDiffAt ℝ ∞ (layerActualOutgoingJoint N Λ lam) p := by
  obtain ⟨δ, hδ, hext⟩ := exists_layer_actual_outgoing_primitive_region hN hΛ
  have hmem := hext lam hlam hrange
  refine ⟨δ, hδ, fun p hp ↦ ?_⟩
  unfold layerActualOutgoingJoint
  apply ContDiffAt.sum
  intro i _
  have hn := (zero_lt_one.trans_le (angular_temporal_bounds (show 1 ≤ N by omega) i).1).ne'
  have hdisc (t : ℝ) (ht : t < 1 + δ) :
      0 < outgoingDiscriminant (angularTemporal N i) (planarNormSq (angularWaveVector N Λ i)) t :=
    (interior_subset (hmem i t ht 0 0)).1
  let k := fun q : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ) ↦ 1 + q.1 * q.2.1
  have hk : ContDiffAt ℝ ∞ k p := by dsimp [k]; fun_prop
  have hangle : ContDiffAt ℝ ∞
      (fun q : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ) ↦
        angularPhase (angularLabel N i) (angularOffset N i) q.2.2.2) p := by
    unfold angularPhase
    fun_prop
  have hphase := hangle.sub (contDiffAt_snd.fst.mul
    ((contDiffAt_meanOutgoingRoot i hδ hp hn hdisc).comp p hk))
  have hA : ContDiff ℝ ∞ (incidentAmplitude N Λ lam) :=
    (contDiff_const.mul hlam).div_const _
  have hregion := (interior_subset (hmem i _ hp p.2.2.1 0)).2
  exact (contDiffAt_outgoingIncidentWave hn hA (hregion _)).comp p
    (hk.prodMk (contDiffAt_snd.snd.fst.prodMk hphase))

private theorem exists_bound_iteratedFDeriv_of_smooth_scaledOutgoing
    {f : ℝ → (ℝ × (ℝ × ℝ) × (ℝ × ℝ)) → ℝ}
    {F : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    (heq : ∀ ε ≠ 0, f ε = fun p ↦ F (ε, p))
    {δ : ℝ} (hδ : 0 < δ)
    (hs : ∀ p, 1 + p.1 * p.2.1 < 1 + δ → ContDiffAt ℝ ∞ F p)
    {K : Set (ℝ × (ℝ × ℝ) × (ℝ × ℝ))} (hK : IsCompact K) :
    ∃ η > 0, ∀ n : ℕ, ∃ C ≥ 0, ∀ ε ∈ Ioc (0 : ℝ) η, ∀ p ∈ K,
      ContDiffAt ℝ ∞ (f ε) p ∧ ‖iteratedFDeriv ℝ n (f ε) p‖ ≤ C := by
  obtain ⟨R, hR⟩ := hK.exists_bound_of_continuousOn continuous_fst.continuousOn
  let η := δ / (2 * (1 + max 0 R))
  have hpos : 0 < η := div_pos hδ (by positivity)
  let U := Icc (0 : ℝ) η ×ˢ K
  have hU : IsCompact U := isCompact_Icc.prod hK
  have hregion (z : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) (hz : z ∈ U) :
      1 + z.1 * z.2.1 < 1 + δ := by
    have ha : z.2.1 ≤ 1 + max 0 R := by
      have hb : |z.2.1| ≤ R := by simpa only [Real.norm_eq_abs] using hR _ hz.2
      exact (le_abs_self _).trans (hb.trans ((le_max_right 0 R).trans (le_add_of_nonneg_left (show (0 : ℝ) ≤ 1 from zero_le_one))))
    have hc : z.1 * z.2.1 ≤ η * (1 + max 0 R) :=
      (mul_le_mul_of_nonneg_left ha hz.1.1).trans
        (mul_le_mul_of_nonneg_right hz.1.2 (by positivity))
    have hd : η * (1 + max 0 R) = δ / 2 := by
      dsimp [η]
      field_simp
    linarith only [hc, hd, hδ]
  let V := {z : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ) | 1 + z.1 * z.2.1 < 1 + δ}
  have ho : IsOpen V := isOpen_lt (by fun_prop) continuous_const
  have hf : ContDiffOn ℝ ∞ F V := fun z hz ↦ (hs z hz).contDiffWithinAt
  refine ⟨η, hpos, fun n ↦ ?_⟩
  have hn : (n : ℕ∞ω) ≤ ∞ := by simp
  have hu : U ⊆ V := fun z hz ↦ hregion z hz
  have hcont : ContinuousOn (iteratedFDeriv ℝ n F) U :=
    (ContinuousOn.continuousOn_iteratedFDeriv hf ho hn).mono hu
  obtain ⟨C, hC⟩ := hU.exists_bound_of_continuousOn hcont
  refine ⟨max 0 C, le_max_left _ _, fun ε hε p hp ↦ ?_⟩
  let H := fun z ↦ F (z + (ε, 0))
  let L := ContinuousLinearMap.inr ℝ ℝ (ℝ × (ℝ × ℝ) × (ℝ × ℝ))
  have hL (q : ℝ × (ℝ × ℝ) × (ℝ × ℝ)) : L q + (ε, 0) = (ε, q) := by simp [L]
  have he : f ε = H ∘ L := by
    rw [heq ε hε.1.ne']
    exact funext fun q ↦ congrArg F (hL q).symm
  have hpoint : (ε, p) ∈ U := ⟨⟨hε.1.le, hε.2⟩, hp⟩
  have hs' : ContDiffAt ℝ ∞ F (ε, p) := hs (ε, p) (hregion _ hpoint)
  have hH : ContDiffAt ℝ ∞ H (L p) := by
    have hh := hs'
    rw [← hL p] at hh
    exact hh.comp (f := fun z ↦ z + (ε, 0)) (L p) (contDiffAt_id.add contDiffAt_const)
  rw [he]
  refine ⟨hH.comp p L.contDiff.contDiffAt, ?_⟩
  let S := (fun z ↦ z + (ε, 0)) ⁻¹' V
  have hS : IsOpen S := ho.preimage (continuous_id.add continuous_const)
  have hSL : IsOpen (L ⁻¹' S) := hS.preimage L.continuous
  have hpS : L p ∈ S := by
    change L p + (ε, 0) ∈ V
    rw [hL]
    exact hu hpoint
  have hHS : ContDiffOn ℝ ∞ H S :=
    hf.comp (contDiff_id.add contDiff_const).contDiffOn (fun _ hz ↦ hz)
  rw [← iteratedFDerivWithin_of_isOpen _ hSL hpS,
    L.iteratedFDerivWithin_comp_right hHS hS.uniqueDiffOn hSL.uniqueDiffOn hpS hn,
    iteratedFDerivWithin_of_isOpen _ hS hpS]
  refine ((iteratedFDeriv ℝ n H (L p)).norm_compContinuousLinearMap_le (fun _ ↦ L)).trans ?_
  rw [iteratedFDeriv_comp_add_right, hL, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hLnorm : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro q
    simp [L, Prod.norm_def]
  exact (mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) hLnorm)).trans ((hC _ hpoint).trans (le_max_right _ _))

/-- Every outgoing mixed jet is uniformly bounded for small positive epsilon
on fixed compact sets of the scaled radius, position and angles. -/
theorem exists_bound_iteratedFDeriv_layerActualOutgoing {N Λ : ℕ}
    {lam : ℝ × ℝ → ℝ} (hN : 2457600 ≤ N) (hΛ : 0 < Λ) (hlam : ContDiff ℝ ∞ lam)
    (hrange : ∀ y, lam y ∈ Icc (0 : ℝ) 1)
    {K : Set (ℝ × (ℝ × ℝ) × (ℝ × ℝ))} (hK : IsCompact K) :
    ∃ η > 0, ∀ n : ℕ, ∃ C ≥ 0, ∀ ε ∈ Ioc (0 : ℝ) η, ∀ p ∈ K,
      ContDiffAt ℝ ∞ (layerActualOutgoing N Λ lam ε) p ∧
        ‖iteratedFDeriv ℝ n (layerActualOutgoing N Λ lam ε) p‖ ≤ C := by
  obtain ⟨δ, hδ, hs⟩ := exists_contDiffAt_layerActualOutgoingJoint hN hΛ hlam hrange
  exact exists_bound_iteratedFDeriv_of_smooth_scaledOutgoing
    (fun _ hε ↦ layerActualOutgoing_eq_joint N Λ lam hε) hδ hs hK

/-- The whole scaled radial integration segment stays in a fixed compact
radius range on the logarithmic slab. The outgoing ambient mixed jet
bound therefore holds uniformly along that segment. -/
theorem exists_bound_iteratedFDeriv_layerActualOutgoing_log {N Λ : ℕ}
    {lam : ℝ × ℝ → ℝ} (hN : 2457600 ≤ N) (hΛ : 0 < Λ) (hlam : ContDiff ℝ ∞ lam)
    (hrange : ∀ y, lam y ∈ Icc (0 : ℝ) 1) {K : Set ((ℝ × ℝ) × (ℝ × ℝ))}
    (hK : IsCompact K) {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) :
    ∃ η > 0, ∀ n : ℕ, ∃ C ≥ 0, ∀ ε ∈ Ioc (0 : ℝ) η, ∀ r : ℝ,
      |r| ≤ L * Real.log ε⁻¹ + R → ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ K,
      ContDiffAt ℝ ∞ (layerActualOutgoing N Λ lam ε) (-t * (ε * r), z) ∧
        ‖iteratedFDeriv ℝ n (layerActualOutgoing N Λ lam ε) (-t * (ε * r), z)‖ ≤ C := by
  let S := (1 + L + R) * Real.exp 1
  have hcompact : IsCompact (Icc (-S) S ×ˢ K) := isCompact_Icc.prod hK
  obtain ⟨η, hη, h⟩ := exists_bound_iteratedFDeriv_layerActualOutgoing hN hΛ hlam hrange hcompact
  refine ⟨min 1 η, lt_min zero_lt_one hη, fun n ↦ ?_⟩
  obtain ⟨C, hC, hb⟩ := h n
  refine ⟨C, hC, fun ε hε r hr t ht z hz ↦ ?_⟩
  have hε₁ := hε.2.trans (min_le_left _ _)
  have hrad := layerMoving_epsilon_radial_weight_le hε.1 hε₁ hL hR hr 1
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, one_mul] at hrad
  have hs : |-t * (ε * r)| ≤ S := by
    rw [abs_mul, abs_neg, abs_of_nonneg ht.1, abs_mul, abs_of_pos hε.1]
    refine (mul_le_of_le_one_left (mul_nonneg hε.1.le (abs_nonneg r)) ht.2).trans ?_
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hε.1.le).trans hrad
  exact hb ε ⟨hε.1, hε.2.trans (min_le_right _ _)⟩ _ ⟨abs_le.mp hs, hz⟩

/-- The outgoing phase derivative in the scaled radial coordinate is the
incoming axial charge plus the explicit slow trace term. -/
theorem hasDerivAt_layerActualOutgoing_zero {N Λ : ℕ} {lam : ℝ × ℝ → ℝ}
    (hN : 1 ≤ N) (hΛ : 0 < Λ) (hlam : ContDiff ℝ ∞ lam)
    (hrange : ∀ y, lam y ∈ Icc (0 : ℝ) 1) {ε : ℝ} (hε : ε ≠ 0)
    (y θ : ℝ × ℝ) :
    HasDerivAt (fun x ↦ layerActualOutgoing N Λ lam ε (x, y, θ))
      (deriv (qIn N Λ lam 1 y θ) 0 + ε * qOutSlowTrace N Λ lam y θ) 0 := by
  have hlin : HasDerivAt (fun x : ℝ ↦ (-ε⁻¹) * x) (-ε⁻¹) 0 := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id (0 : ℝ)).const_mul (-ε⁻¹))
  have hout := hasDerivAt_qOut_scaled_zero hN hΛ hlam hrange hε y θ
  have hzero : (-ε⁻¹) * (0 : ℝ) = 0 := mul_zero _
  rw [← hzero] at hout
  convert hout.comp 0 hlin using 1
  · funext x
    change qOut N Λ lam ε (1 + ε * x) y θ = qOut N Λ lam ε (1 - ε ^ 2 * ((-ε⁻¹) * x)) y θ
    congr 1
    field_simp [hε]
    ring
  · field_simp [hε]
    ring

namespace InwardSequenceStage

variable {ι : Type*} {a J D d D₁ : ι → ℝ} {aStar : ℝ} {N Λ M : ℕ}
variable {hN : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ} {ℓ : ℝ}
variable (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))
variable {p : ∀ u k, InitialProfile (a u) (incidentLabels hN hΛ) ((P u).envelope k)}
variable {S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count)}

/-- The outgoing radial charge is the actual leading fast axial derivative
of the completed inward history at the matching section. -/
theorem History.hasDerivAt_layerActualOutgoing_zero_of_varying_starts
    (hist : ∀ u, History (fun _ : Unit ↦ P u) (fun _ ↦ D₁ u) hN hΛ
      (fun _ ↦ p u) c ℓ M (S u))
    (hNlarge : 56033280 ≤ N) (u : ι) (ha₀ : 0 ≤ a u) (ha : a u < 1)
    (j : ℕ) (hj : j ≤ M) (k : Fin (P u).count) (y θ : ℝ × ℝ)
    {ε : ℝ} (hε : ε ≠ 0) :
    let lam := (P u).envelope k
    let f := fun b : ℝ × ℝ ↦ fastTrace P (incidentLabels hN hΛ).d (S u j) k 0 (b, y, θ)
    HasDerivAt (fun x ↦ layerActualOutgoing N Λ lam ε (x, y, θ))
      (fderiv ℝ (inwardTraceFast f) (1, 0) (0, 1) +
        ε * qOutSlowTrace N Λ lam y θ) 0 := by
  intro lam f
  have h := History.fastTrace_incident_value_and_phase_of_varying_starts
    P hist hNlarge u ha₀ ha j hj k y θ
  have hcharge := deriv_qIn_one_zero_eq_angular_charge hNlarge hΛ
    ((P u).envelope_smooth k) ((P u).envelope_range k) y θ
  have heq : deriv (qIn N Λ lam 1 y θ) 0 = fderiv ℝ (inwardTraceFast f) (1, 0) (0, 1) :=
    hcharge.trans h.2.2.symm
  rw [← heq]
  exact hasDerivAt_layerActualOutgoing_zero (by omega) (by omega)
    ((P u).envelope_smooth k) ((P u).envelope_range k) hε y θ

end InwardSequenceStage

section ScaledRadialIntegral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial increment at fixed independent variables is the integral of
the scaled radial derivative along the moving segment. -/
theorem layer_actual_radial_increment_eq_integral {F : ℝ × E → ℝ}
    {a b : ℝ} {p : E}
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ F (a + t * (b - a), p)) :
    F (b, p) - F (a, p) = (b - a) * ∫ t in (0 : ℝ)..1,
      inwardTraceDirectional (1, 0) F (a + t * (b - a), p) := by
  let path := fun t : ℝ ↦ (a + t * (b - a), p)
  have hpath (t : ℝ) : HasDerivAt path (b - a, 0) t := by
    simpa only [path, id_eq, one_mul] using
      (((hasDerivAt_id t).mul_const (b - a)).const_add a).prodMk (hasDerivAt_const t p)
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (F ∘ path) ((b - a) * inwardTraceDirectional (1, 0) F (path t)) t := by
    have h := ((hF t ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hpath t)
    change HasDerivAt (F ∘ path) (fderiv ℝ F (path t) (b - a, 0)) t at h
    rw [show ((b - a, 0) : ℝ × E) = (b - a) • ((1, 0) : ℝ × E) by simp,
      map_smul, smul_eq_mul] at h
    exact h
  have hc : ContinuousOn (fun t ↦ (b - a) * inwardTraceDirectional (1, 0) F (path t))
      (Icc (0 : ℝ) 1) := by
    intro t ht
    have hf := ((hF t ht).fderiv_right (m := (0 : ℕ∞ω)) (by simp)).clm_apply
      (contDiffAt_const (c := ((1, 0) : ℝ × E)))
    have hf' : ContinuousAt (inwardTraceDirectional (1, 0) F) (path t) := hf.continuousAt
    exact ((hf'.comp' (f := path) (hpath t).continuousAt).const_mul (b - a)).continuousWithinAt
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht ↦ hd t (by simpa only [uIcc_of_le zero_le_one] using ht))
    (hc.intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_const_mul] at hi
  have hb : a + 1 * (b - a) = b := by ring
  simpa only [Function.comp_apply, path, hb, zero_mul, add_zero] using hi.symm

/-- The exact two-segment Taylor remainder for the change between moving
radii. Both factors of the scaled radial displacement remain explicit. -/
theorem layer_actual_radial_increment_sub_slope_eq_integral {F : ℝ × E → ℝ}
    {a b : ℝ} {p : E}
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
      ContDiffAt ℝ ∞ F (u * (a + t * (b - a)), p)) :
    F (b, p) - F (a, p) - (b - a) * inwardTraceDirectional (1, 0) F (0, p) =
      (b - a) * ∫ t in (0 : ℝ)..1, (a + t * (b - a)) *
        ∫ u in (0 : ℝ)..1, inwardTraceDirectional (1, 0)
          (inwardTraceDirectional (1, 0) F) (u * (a + t * (b - a)), p) := by
  let G := inwardTraceDirectional (1, 0) F
  let c := fun t ↦ a + t * (b - a)
  have hF₁ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ ∞ F (c t, p) := by
    simpa only [one_mul] using hF t ht 1 ⟨zero_le_one, le_rfl⟩
  have hi := layer_actual_radial_increment_eq_integral hF₁
  change F (b, p) - F (a, p) = (b - a) * ∫ t in (0 : ℝ)..1, G (c t, p) at hi
  have hg (t u : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
      ContDiffAt ℝ ∞ G (u * c t, p) :=
    ((hF t ht u hu).fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const
  have hG (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ContDiffAt ℝ ∞ G (c t, p) := by
    simpa only [one_mul] using hg t 1 ht ⟨zero_le_one, le_rfl⟩
  have hc : ContinuousOn (fun t ↦ G (c t, p)) (Icc (0 : ℝ) 1) := by
    intro t ht
    exact ((hG t ht).continuousAt.comp' (f := fun u ↦ (c u, p)) (by dsimp [c]; fun_prop)).continuousWithinAt
  have hs (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      G (c t, p) - G (0, p) =
        c t * ∫ u in (0 : ℝ)..1, inwardTraceDirectional (1, 0) G (u * c t, p) := by
    have hh : ∀ u ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ G (0 + u * (c t - 0), p) := by
      intro u hu
      simpa only [zero_add, sub_zero] using hg t u ht hu
    simpa only [zero_add, sub_zero] using layer_actual_radial_increment_eq_integral hh
  change F (b, p) - F (a, p) - (b - a) * G (0, p) =
    (b - a) * ∫ t in (0 : ℝ)..1, c t * ∫ u in (0 : ℝ)..1,
      inwardTraceDirectional (1, 0) G (u * c t, p)
  rw [hi, ← mul_sub]
  congr 1
  rw [← show (∫ _ in (0 : ℝ)..1, G (0, p)) = G (0, p) by
    rw [intervalIntegral.integral_const, sub_zero, one_smul] ]
  rw [← intervalIntegral.integral_sub
    (hc.intervalIntegrable_of_Icc zero_le_one) intervalIntegrable_const]
  exact intervalIntegral.integral_congr (fun t ht ↦ hs t (by simpa only [uIcc_of_le zero_le_one] using ht))

/-- The normalized change of the outgoing primitive is the scaled radius
times its averaged radial derivative. -/
theorem layer_actual_outgoing_change_eq_integral {ε : ℝ} (hε : ε ≠ 0)
    (r : E →L[ℝ] ℝ) {Q : ℝ × E → ℝ} (p : E)
    (hQ : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ Q (t * (ε * r p), p)) :
    layerMovingOutgoingChange ε r Q p = r p * ∫ t in (0 : ℝ)..1,
      inwardTraceDirectional (1, 0) Q (t * (ε * r p), p) := by
  have h : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ Q (0 + t * (ε * r p - 0), p) := by
    simpa only [zero_add, sub_zero] using hQ
  have hi := layer_actual_radial_increment_eq_integral h
  simp only [zero_add, sub_zero] at hi
  unfold layerMovingOutgoingChange
  rw [hi]
  field_simp [hε]

/-- The physical reciprocal velocity increment along a scaled radial
segment integrates the true radial velocity derivative divided by its
square. -/
theorem layer_actual_reciprocal_increment_eq_integral {ε : ℝ} (hε : ε ≠ 0)
    {R : ℝ × E → ℝ} {a b : ℝ} {p : E}
    (hR : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ R (1 + ε * (a + t * (b - a)), p))
    (hpos : ∀ t ∈ Icc (0 : ℝ) 1, R (1 + ε * (a + t * (b - a)), p) ≠ 0) :
    ((1 - 1 / R (1 + ε * b, p)) / ε) - ((1 - 1 / R (1 + ε * a, p)) / ε) =
      (b - a) * ∫ t in (0 : ℝ)..1,
        inwardTraceDirectional (1, 0) R (1 + ε * (a + t * (b - a)), p) /
          R (1 + ε * (a + t * (b - a)), p) ^ 2 := by
  let F := fun z : ℝ × E ↦ (1 - 1 / R (1 + ε * z.1, z.2)) / ε
  have hF (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ContDiffAt ℝ ∞ F (a + t * (b - a), p) := by
    have hs := (hR t ht).comp (f := fun z : ℝ × E ↦ (1 + ε * z.1, z.2))
      (a + t * (b - a), p) (by fun_prop)
    exact (contDiffAt_const.sub (contDiffAt_const.div hs (hpos t ht))).div_const _
  change F (b, p) - F (a, p) = _
  rw [layer_actual_radial_increment_eq_integral hF]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  exact layerMoving_scaled_reciprocal_slope hε
    ((hR t ht).differentiableAt (by simp)) (hpos t ht)

end ScaledRadialIntegral

/-- The actual cutoff primitive of the normalized moving tilt defect. -/
@[expose] noncomputable def layerActualMotionCorrection (P d : ℕ) (χ : ℝ → ℝ)
    (e : ProfilePoint × (ℝ × ℝ) → ℝ) (p : ProfilePoint × (ℝ × ℝ)) : ℝ :=
  χ p.1.1 * layerMovingDefectPrimitive P d e p

/-- The actual joint Fourier primitive of any smooth periodic defect is
smooth in the scaled radius, slow position and both torus angles. Local
rapidity suffices even when the defect grows along the radial interval. -/
theorem contDiff_layerMovingDefectPrimitive_of_periodic {P d : ℕ}
    {e : ProfilePoint × (ℝ × ℝ) → ℝ} (he : ContDiff ℝ ∞ e)
    (hp₁ : ∀ z t, Function.Periodic (fun s ↦ e (z, (s, t))) (2 * Real.pi))
    (hp₂ : ∀ z s, Function.Periodic (fun t ↦ e (z, (s, t))) (2 * Real.pi)) :
    ContDiff ℝ ∞ (layerMovingDefectPrimitive P d e) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  let a := p.1.1 - 1
  let F := fun z ↦ (e z : ℂ)
  have hF : ContDiff ℝ ∞ F := Complex.ofRealCLM.contDiff.comp he
  have hF₁ (z t) : Function.Periodic (fun s ↦ F (z, (s, t))) (2 * Real.pi) :=
    fun s ↦ congrArg Complex.ofReal (hp₁ z t s)
  have hF₂ (z s) : Function.Periodic (fun t ↦ F (z, (s, t))) (2 * Real.pi) :=
    fun t ↦ congrArg Complex.ofReal (hp₂ z s t)
  let f := layerTorusProfile a hF hF₁ hF₂
  let c := fun z ↦ torusTiltLatticeCoeff (fun θ ↦ F (z, θ))
  have hloc : LocallyRapidProfile a c := by
    apply f.locallyRapid_representative.congr
    intro z hz
    funext q
    exact ((f.representative_apply ⟨z, hz⟩ q).trans
      (layerTorusProfile_apply a hF hF₁ hF₂ ⟨z, hz⟩ q)).symm
  have hp : a < p.1.1 := sub_lt_self _ zero_lt_one
  have hp' : p.1 ∈ profileDomain a := ⟨hp.le, mem_univ _⟩
  obtain ⟨f₀, hf₀, heq⟩ := hloc p.1 hp'
  have hn : profileDomain a ∈ nhds p.1 :=
    Filter.mem_of_superset ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩)
      (fun z hz ↦ ⟨(show a < z.1 from hz.1).le, hz.2⟩)
  rw [nhdsWithin_eq_nhds.mpr hn] at heq
  let U : Set (ProfilePoint × (ℝ × ℝ)) := (Ioi a ×ˢ univ) ×ˢ univ
  have hU : IsOpen U := (isOpen_Ioi.prod isOpen_univ).prod isOpen_univ
  have hpU : p ∈ U := ⟨⟨hp, mem_univ _⟩, mem_univ _⟩
  have ht : ContDiffOn ℝ ∞
      (fun z : ProfilePoint × (ℝ × ℝ) ↦ (latticeReconstruct d
        (latticeTemporalPrimitive P (f₀ z.1)) z.2 0).re) U :=
    ((hf₀.temporal_primitive P).contDiffOn_and_norm_iteratedFDerivWithin_inward_reconstruct d).1.comp
      (f := fun z : ProfilePoint × (ℝ × ℝ) ↦ ((z.1.1, (0 : ℝ)), z.1.2, z.2))
      (by fun_prop) (fun z hz ↦ ⟨⟨(show a < z.1.1 from hz.1.1).le, mem_univ _⟩, mem_univ _⟩)
  refine (ht.contDiffAt (hU.mem_nhds hpU)).congr_of_eventuallyEq ?_
  exact ((continuous_fst.tendsto p).eventually heq).mono fun z hz ↦ by
    change (latticeReconstruct d (latticeTemporalPrimitive P (c z.1)) z.2 0).re =
      (latticeReconstruct d (latticeTemporalPrimitive P (f₀ z.1)) z.2 0).re
    rw [show c z.1 = f₀ z.1 from hz]

/-- Joint Fréchet jets of the actual temporal primitive are controlled by
the weighted absolute sums of its differentiated Fourier coefficients.
The local rapid representative justifies the series differentiation. -/
theorem norm_iteratedFDeriv_layerMovingDefectPrimitive_le {P d n : ℕ}
    {e : ProfilePoint × (ℝ × ℝ) → ℝ} (he : ContDiff ℝ ∞ e)
    (hp₁ : ∀ z t, Function.Periodic (fun s ↦ e (z, (s, t))) (2 * Real.pi))
    (hp₂ : ∀ z s, Function.Periodic (fun t ↦ e (z, (s, t))) (2 * Real.pi))
    (p : ProfilePoint × (ℝ × ℝ)) :
    let c := fun z ↦ latticeTemporalPrimitive P
      (torusTiltLatticeCoeff (fun θ ↦ (e (z, θ) : ℂ)))
    ‖iteratedFDeriv ℝ n (layerMovingDefectPrimitive P d e) p‖ ≤
      ∑ i ∈ Finset.range (n + 1), ((n.choose i : ℝ) * 2 ^ (n - i)) *
        ∑' q, latticeWeight q ^ (n - i) * ‖iteratedFDeriv ℝ i (fun z ↦ c z q) p.1‖ := by
  intro c
  let a := p.1.1 - 1
  let E := ProfilePoint × (ℝ × ℝ)
  let F (z : E) := (e z : ℂ)
  have hF : ContDiff ℝ ∞ F := Complex.ofRealCLM.contDiff.comp he
  have hF₁ (z t) : Function.Periodic (fun s ↦ F (z, (s, t))) (2 * Real.pi) :=
    fun s ↦ congrArg Complex.ofReal (hp₁ z t s)
  have hF₂ (z s) : Function.Periodic (fun t ↦ F (z, (s, t))) (2 * Real.pi) :=
    fun t ↦ congrArg Complex.ofReal (hp₂ z s t)
  let f := layerTorusProfile a hF hF₁ hF₂
  let b := fun z ↦ torusTiltLatticeCoeff (fun θ ↦ F (z, θ))
  have hb : LocallyRapidProfile a b := by
    apply f.locallyRapid_representative.congr
    intro z hz
    funext q
    exact ((f.representative_apply ⟨z, hz⟩ q).trans
      (layerTorusProfile_apply a hF hF₁ hF₂ ⟨z, hz⟩ q)).symm
  have hp : a < p.1.1 := sub_lt_self _ zero_lt_one
  obtain ⟨f₀, hf₀, heq⟩ := hb p.1 (show p.1 ∈ profileDomain a from ⟨hp.le, mem_univ _⟩)
  let G := fun z ↦ latticeTemporalPrimitive P (f₀ z)
  have hf₀' : RapidProfile a ∅ G := hf₀.temporal_primitive P
  have hn : profileDomain a ∈ nhds p.1 :=
    Filter.mem_of_superset ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨hp, mem_univ _⟩)
      (fun z hz ↦ ⟨(show a < z.1 from hz.1).le, hz.2⟩)
  rw [nhdsWithin_eq_nhds.mpr hn] at heq
  have hcoeff : c =ᶠ[nhds p.1] G :=
    heq.mono fun _ hz ↦ congrArg (latticeTemporalPrimitive P) hz
  let L := ContinuousLinearMap.fst ℝ ProfilePoint (ℝ × ℝ)
  let A := ContinuousLinearMap.snd ℝ ProfilePoint (ℝ × ℝ)
  let phase (q : WaveLattice) := (q.1.1 : ℝ) • ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp A) +
    (q.1.2 : ℝ) • ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp A)
  have hphase (q : WaveLattice) : ‖phase q‖ ≤ 2 * latticeWeight q := by
    have hq := zero_le_one.trans (one_le_lattice_weight q)
    apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) hq)
    intro z
    have hz := norm_lattice_char_derivative_multiplier_le d z.2 0 q
    simp only [latticeCharDerivativeMultiplier, zero_div, mul_zero, sub_zero, Complex.norm_mul,
      Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul, abs_zero, add_zero] at hz
    change |(q.1.1 : ℝ) * z.2.1 + (q.1.2 : ℝ) * z.2.2| ≤ _
    calc
      _ ≤ (|z.2.1| + |z.2.2|) * latticeWeight q := hz
      _ ≤ (‖z‖ + ‖z‖) * latticeWeight q := mul_le_mul_of_nonneg_right
        (add_le_add ((norm_fst_le z.2).trans (norm_snd_le z))
          ((norm_snd_le z.2).trans (norm_snd_le z))) hq
      _ = _ := by ring
  have hL : ‖L‖ ≤ 1 := by
    apply L.opNorm_le_bound zero_le_one
    intro z
    change ‖z.1‖ ≤ 1 * ‖z‖
    rw [one_mul]
    exact norm_fst_le z
  let U := profileDomain a ×ˢ (univ : Set (ℝ × ℝ))
  have hpre : L ⁻¹' profileDomain a = U := by
    ext z
    change z.1 ∈ profileDomain a ↔ z.1 ∈ profileDomain a ∧ z.2 ∈ univ
    simp
  have hU : UniqueDiffOn ℝ U := UniqueDiffOn.prod (uniqueDiffOn_profile_domain a) uniqueDiffOn_univ
  have hpU : p ∈ U := ⟨⟨hp.le, mem_univ _⟩, mem_univ _⟩
  have hUn : U ∈ nhds p := by
    exact Filter.mem_of_superset (((isOpen_Ioi.prod isOpen_univ).prod isOpen_univ).mem_nhds
      ⟨⟨hp, mem_univ _⟩, mem_univ _⟩)
      (fun z hz ↦ ⟨⟨(show a < z.1.1 from hz.1.1).le, hz.1.2⟩, hz.2⟩)
  obtain ⟨hs, hj⟩ := hf₀'.contDiffOn_and_norm_iteratedFDerivWithin_reconstruct_phase
    L phase (by norm_num) hL hphase (hpre.symm ▸ hU)
  rw [hpre] at hs hj
  let g := fun z : E ↦ ∑' q, G z.1 q * Complex.exp (((phase q z : ℝ) : ℂ) * Complex.I)
  have hg : ContDiffAt ℝ ∞ g p := hs.contDiffAt hUn
  have hh : layerMovingDefectPrimitive P d e =ᶠ[nhds p] Complex.reCLM ∘ g :=
    ((continuous_fst.tendsto p).eventually hcoeff).mono fun z hz ↦ by
      unfold layerMovingDefectPrimitive inwardTemporalCorrector layerFastInverse latticeReconstruct latticeSeries
      change (∑' q, c z.1 q * latticeChar d z.2 0 q).re = _
      rw [show c z.1 = G z.1 from hz]
      change (∑' q, G z.1 q * latticeChar d z.2 0 q).re =
        (∑' q, G z.1 q * Complex.exp (((phase q z : ℝ) : ℂ) * Complex.I)).re
      congr 1
      apply tsum_congr
      intro q
      simp only [latticeChar, mul_zero, sub_zero]
      rfl
  have hre : ‖Complex.reCLM‖ ≤ 1 :=
    Complex.reCLM.opNorm_le_bound zero_le_one (fun z ↦ by
      simpa only [one_mul, Real.norm_eq_abs, Complex.reCLM_apply] using Complex.abs_re_le_norm z)
  rw [(hh.iteratedFDeriv ℝ n).eq_of_nhds]
  refine (Complex.reCLM.norm_iteratedFDeriv_comp_left hg (by simp)).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hre).trans ?_)
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv hU (hg.of_le (by simp)) hpU]
  refine (hj n p hpU).trans_eq ?_
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  apply tsum_congr
  intro q
  have hq : (fun z ↦ c z q) =ᶠ[nhds p.1] (fun z ↦ G z q) :=
    hcoeff.mono fun _ hz ↦ congrFun hz q
  change latticeWeight q ^ (n - i) *
      ‖iteratedFDerivWithin ℝ i (fun y ↦ G y q) (profileDomain a) p.1‖ =
    latticeWeight q ^ (n - i) * ‖iteratedFDeriv ℝ i (fun z ↦ c z q) p.1‖
  have hq' : ContDiffAt ℝ (i : ℕ) (fun z ↦ c z q) p.1 :=
    (((contDiff_torusTiltLatticeCoeff hF q).div_const _).of_le (by simp)).contDiffAt
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_profile_domain a)
    (hq'.congr_of_eventuallyEq hq.symm) (show p.1 ∈ profileDomain a from hpU.1)]
  rw [(hq.iteratedFDeriv ℝ i).eq_of_nhds]

/-- A fixed finite jet budget of the actual defect controls every mixed jet
of its cutoff temporal primitive through the prescribed order. This estimate
preserves a pointwise polynomial radial weight in the defect budget. -/
theorem layer_actual_motion_correction_jets {P d n : ℕ}
    {e : ProfilePoint × (ℝ × ℝ) → ℝ} (he : ContDiff ℝ ∞ e)
    (hp₁ : ∀ z t, Function.Periodic (fun s ↦ e (z, (s, t))) (2 * Real.pi))
    (hp₂ : ∀ z s, Function.Periodic (fun t ↦ e (z, (s, t))) (2 * Real.pi))
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (p : ProfilePoint × (ℝ × ℝ)) {B K : ℝ} (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hb : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi),
      LayerMovingJetLE (n + 2 * (n + 9)) (p.1, θ) e B)
    (hk : LayerMovingJetLE n p (fun z ↦ χ z.1.1) K) :
    LayerMovingJetLE n p (layerActualMotionCorrection P d χ e)
      (2 ^ n * (K * (3 ^ n * (((P : ℝ) * (2 ^ (n + 9) * (2 ^ (n + 9) * (2 ^ (n + 9) * B)))) *
        ∑' q : WaveLattice, (latticeWeight q)⁻¹ ^ 8)))) := by
  let F := fun z ↦ (e z : ℂ)
  have hF : ContDiff ℝ ∞ F := Complex.ofRealCLM.contDiff.comp he
  have hF₁ (z t) : Function.Periodic (fun s ↦ F (z, (s, t))) (2 * Real.pi) :=
    fun s ↦ congrArg Complex.ofReal (hp₁ z t s)
  have hF₂ (z s) : Function.Periodic (fun t ↦ F (z, (s, t))) (2 * Real.pi) :=
    fun t ↦ congrArg Complex.ofReal (hp₂ z s t)
  have hnorm : ‖Complex.ofRealCLM‖ ≤ 1 :=
    Complex.ofRealCLM.opNorm_le_bound zero_le_one (fun x ↦ by
      rw [Complex.ofRealCLM_apply, Complex.norm_real, one_mul])
  let c := fun z ↦ latticeTemporalPrimitive P (torusTiltLatticeCoeff (fun θ ↦ F (z, θ)))
  let M := (P : ℝ) * (2 ^ (n + 9) * (2 ^ (n + 9) * (2 ^ (n + 9) * B)))
  let V := fun q : WaveLattice ↦ M * (latticeWeight q)⁻¹ ^ 8
  let S := ∑' q, V q
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hV : Summable V := summable_inv_lattice_weight_pow_eight.mul_left M
  have hS : 0 ≤ S := tsum_nonneg fun q ↦ mul_nonneg hM
    (pow_nonneg (inv_nonneg.mpr (zero_le_one.trans (one_le_lattice_weight q))) _)
  have hcoeff (i j : ℕ) (hij : i + j ≤ n) (q : WaveLattice) :
      latticeWeight q ^ j * ‖iteratedFDeriv ℝ i (fun z ↦ c z q) p.1‖ ≤ V q := by
    have hi : i ≤ n := by omega
    have hj : j ≤ n := by omega
    have hb' := weighted_iteratedFDeriv_torusTiltLatticeCoeff_le hF hF₁ hF₂
      i (n + 9) p.1 hB (fun r hr s hs θ hθ v ↦ ?_) q
    · have hbound := (weighted_iteratedFDeriv_torusTiltTemporalPrimitive_le hF P i (n + 8) p.1 q).trans
        (mul_le_mul_of_nonneg_left hb' (Nat.cast_nonneg P))
      have hw := zero_lt_one.trans_le (one_le_lattice_weight q)
      have hw' (k : ℕ) : 0 < latticeWeight q ^ k := pow_pos hw k
      have hweight : latticeWeight q ^ j * latticeWeight q ^ 8 ≤ latticeWeight q ^ (n + 8) := by
        rw [← pow_add]
        exact pow_le_pow_right₀ (one_le_lattice_weight q) (by omega)
      change _ ≤ M * (latticeWeight q)⁻¹ ^ 8
      rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (hw' 8), mul_right_comm]
      exact (mul_le_mul_of_nonneg_right hweight (norm_nonneg _)).trans hbound
    · have hr' : r ≤ n + 9 := by rcases hr with rfl | rfl <;> omega
      have hs' : s ≤ n + 9 := by rcases hs with rfl | rfl <;> omega
      have hd := Complex.ofRealCLM.norm_iteratedFDeriv_comp_left (he.contDiffAt (x := (p.1, θ)))
        (show ((i + r + s : ℕ) : ℕ∞ω) ≤ ∞ by simp)
      have hjet := (mul_le_of_le_one_left (norm_nonneg _) hnorm).trans
        (hb θ hθ (i + r + s) (by omega))
      exact (norm_torusTiltAngularJet_iteratedFDeriv_le hF p.1 θ i r s v).trans
        (mul_le_mul_of_nonneg_right (hd.trans hjet) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
  let g := layerMovingDefectPrimitive P d e
  have hg := contDiff_layerMovingDefectPrimitive_of_periodic (P := P) (d := d) he hp₁ hp₂
  have hjg : LayerMovingJetLE n p g (3 ^ n * S) := by
    intro j hj
    refine (norm_iteratedFDeriv_layerMovingDefectPrimitive_le he hp₁ hp₂ p).trans ?_
    have hsum (i : ℕ) (hi : i ≤ j) :
        (∑' q, latticeWeight q ^ (j - i) * ‖iteratedFDeriv ℝ i (fun z ↦ c z q) p.1‖) ≤ S := by
      have hh := hcoeff i (j - i) (by omega)
      have hnonneg (q : WaveLattice) :
          0 ≤ latticeWeight q ^ (j - i) * ‖iteratedFDeriv ℝ i (fun z ↦ c z q) p.1‖ :=
        mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_lattice_weight q)) _) (norm_nonneg _)
      exact (hV.of_nonneg_of_le hnonneg hh).tsum_le_tsum hh hV
    calc
      _ ≤ ∑ i ∈ Finset.range (j + 1), ((j.choose i : ℝ) * 2 ^ (j - i)) * S := by
        apply Finset.sum_le_sum
        intro i hi
        exact mul_le_mul_of_nonneg_left (hsum i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) (by positivity)
      _ = 3 ^ j * S := by
        rw [← Finset.sum_mul]
        congr 1
        simpa only [one_pow, one_mul, mul_comm, show (1 : ℝ) + 2 = 3 by norm_num] using
          (add_pow (1 : ℝ) 2 j).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hS
  let χ₀ := fun z : ProfilePoint × (ℝ × ℝ) ↦ χ z.1.1
  have hχ₀ : ContDiff ℝ ∞ χ₀ := hχ.comp (contDiff_fst.comp contDiff_fst)
  intro j hj
  change ‖iteratedFDeriv ℝ j (χ₀ * g) p‖ ≤ _
  have hSS : S = M * ∑' q : WaveLattice, (latticeWeight q)⁻¹ ^ 8 := by
    dsimp only [S, V]
    rw [tsum_mul_left]
  have hsum : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) = 2 ^ j := by
    exact_mod_cast Nat.sum_range_choose j
  refine (norm_iteratedFDeriv_mul_le hχ₀ hg p (by simp)).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (K * (3 ^ n * S)) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hk i (Nat.le_of_lt_succ (Finset.mem_range.mp hi) |>.trans hj))
          (hjg _ ((Nat.sub_le j i).trans hj)) (norm_nonneg _) hK) (by positivity)
    _ = 2 ^ j * (K * (3 ^ n * S)) := by rw [← Finset.sum_mul, hsum]
    _ ≤ 2 ^ n * (K * (3 ^ n * S)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (by positivity)
    _ = _ := by rw [hSS]

/-- In the normalized speed the actual fourth-order cutoff correction
contributes two powers of epsilon, with one extra jet of the same primitive.
On a logarithmic slab this is uniformly of order epsilon for every fixed
polynomial jet budget of the primitive. -/
theorem layer_actual_corrected_speed_jets {P d n b : ℕ} {ε C L R : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hL : 0 ≤ L) (hR : 0 ≤ R)
    {χ : ℝ → ℝ} {B e : ProfilePoint × (ℝ × ℝ) → ℝ}
    {p v : ProfilePoint × (ℝ × ℝ)}
    (hr : |p.1.1| ≤ L * Real.log ε⁻¹ + R)
    (hB : ContDiff ℝ ∞ B) (hg : ContDiff ℝ ∞ (layerActualMotionCorrection P d χ e))
    (hgjet : LayerMovingJetLE (n + 1) p (layerActualMotionCorrection P d χ e)
      (C * (1 + |p.1.1|) ^ b)) :
    LayerMovingJetLE n p (fun q ↦
      -inwardTraceDirectional v (fun z ↦ B z - ε ^ 4 * layerActualMotionCorrection P d χ e z) q / ε ^ 2 -
        (-inwardTraceDirectional v B q / ε ^ 2))
      (ε * (C * ((1 + L + R) ^ b * ((b.factorial : ℝ) * Real.exp 1)) * ‖v‖)) := by
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_left
    ((norm_nonneg _).trans (hgjet 0 (Nat.zero_le _))) (by positivity)
  have hs := layerMoving_corrected_speed_jets hε.ne' (v := v) hB hg hgjet
  have hb := layerMoving_epsilon_radial_weight_le hε hε₁ hL hR hr b
  intro j hj
  refine (hs j hj).trans ?_
  calc
    _ = (ε * (1 + |p.1.1|) ^ b) * (ε * C * ‖v‖) := by ring
    _ ≤ _ * (ε * C * ‖v‖) := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = _ := by ring

private theorem contDiff_integral_period {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun x ↦ ∫ t in (0 : ℝ)..2 * Real.pi, F (x, t)) := by
  let T := 2 * Real.pi
  have hF' : ContDiff ℝ ∞ (fun z : E × ℝ ↦ F (z.1, z.2 * T)) :=
    hF.comp (by fun_prop)
  have hi : ContDiff ℝ ∞ (fun x ↦ ∫ t in (0 : ℝ)..1, F (x, t * T)) := by
    rw [← contDiffOn_univ]
    exact contDiffOn_unit_intervalIntegral (F := fun x t ↦ F (x, t * T))
      convex_univ uniqueDiffOn_univ hF'.contDiffOn
  have he (x : E) := intervalIntegral.smul_integral_comp_mul_right
    (fun t ↦ F (x, t)) (a := (0 : ℝ)) (b := 1) T
  simp only [smul_eq_mul, zero_mul, one_mul] at he
  rw [← funext he]
  exact contDiff_const.mul hi

private theorem contDiff_layer_actual_angularMean
    {F : ProfilePoint × (ℝ × ℝ) → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun x ↦ angularMean (fun θ ↦ F (x, θ))) := by
  have h := contDiff_integral_period
    (F := fun z : (ProfilePoint × ℝ) × ℝ ↦ F (z.1.1, (z.1.2, z.2)))
    (hF.comp (by fun_prop))
  exact (contDiff_integral_period h).div_const _

/-- Applying the actual cutoff primitive to the normalized tilt defect
removes its fast oscillation to first order. The only first-order fast
term is the defect multiplied by the complementary cutoff. -/
theorem layer_actual_corrected_tilt_fast_jets
    {P d n : ℕ} (hP : 0 < P) {ε J K M C D : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (v₁ v₂ vᵣ : ProfilePoint × (ℝ × ℝ))
    {F : ℝ × (ProfilePoint × (ℝ × ℝ)) → ℝ} (hF : ContDiff ℝ ∞ F)
    {B : ProfilePoint × (ℝ × ℝ) → ℝ} (hB : ContDiff ℝ ∞ B)
    {Γ : ProfilePoint → ℝ} (hΓ : ContDiff ℝ ∞ Γ)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (p : ProfilePoint × (ℝ × ℝ)) (v : ℝ × ℝ) :
    let v₀ : ProfilePoint × (ℝ × ℝ) := (0, (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ)))
    let N := layerMovingNegativeTilt ε J v₀ v₁ v₂ vᵣ F
    let e := layerMovingDefect ε (N B) (Γ ∘ Prod.fst)
    let g := layerActualMotionCorrection P d χ e
    let A := fun q ↦ B q - ε ^ 2 * g q
    (∀ z t, Function.Periodic (fun s ↦ e (z, (s, t))) (2 * Real.pi)) →
    (∀ z s, Function.Periodic (fun t ↦ e (z, (s, t))) (2 * Real.pi)) →
    LayerMovingJetLE (n + 2) p B K →
    LayerMovingJetLE (n + 2) p A K →
    LayerMovingJetLE (n + 2) p g C →
    0 ≤ M →
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ j ≤ n + 1,
      ‖iteratedFDeriv ℝ j (inwardTraceDirectional (1, 0) F)
        ((1 - t) * (ε * B p) + t * (ε * A p), p)‖ ≤ M) →
    LayerMovingJetLE (n + 1) p (fun q ↦ (1 - χ q.1.1) * e q) D →
    LayerMovingJetLE n p (inwardTraceDirectional (0, v) (N A))
      (ε * (D + ε * (C + 2 ^ (n + 1) * (C * ((n + 1).factorial * M * max 1 K ^ (n + 1))) +
        4⁻¹ * (2 ^ (n + 1) * (C * (K + K))) *
          (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 + (J ^ 2)⁻¹ * ‖vᵣ‖ ^ 2))) * ‖v‖) := by
  intro v₀ N e g A hp₁ hp₂ hBj hAj hgj hM hFj hej
  have hN (b : ProfilePoint × (ℝ × ℝ) → ℝ) (hb : ContDiff ℝ ∞ b) :
      ContDiff ℝ ∞ (N b) := by
    have hd (w) := contDiff_inwardTraceDirectional hb w
    have hfb : ContDiff ℝ ∞ (fun q ↦ F (ε * b q, q)) :=
      hF.comp ((contDiff_const.mul hb).prodMk contDiff_id)
    have hs : ContDiff ℝ ∞ (layerMovingSlope J v₁ v₂ vᵣ b) :=
      ((((hd v₁).pow 2).add ((hd v₂).pow 2)).sub
        (contDiff_const.mul ((hd vᵣ).pow 2))).div_const _
    exact ((((hd v₀).div_const _).sub hb).sub (hfb.div_const _)).sub hs
  have he : ContDiff ℝ ∞ e := ((hN B hB).sub (hΓ.comp contDiff_fst)).div_const _
  have hg : ContDiff ℝ ∞ g := (hχ.comp (contDiff_fst.comp contDiff_fst)).mul
    (contDiff_layerMovingDefectPrimitive_of_periodic he hp₁ hp₂)
  have hA : ContDiff ℝ ∞ A := hB.sub (contDiff_const.mul hg)
  let m (z : ProfilePoint) := angularMean (fun θ ↦ e (z, θ))
  have hm : ContDiff ℝ ∞ m := contDiff_layer_actual_angularMean he
  let cutoff := fun q : ProfilePoint × (ℝ × ℝ) ↦ χ q.1.1
  have hcutoff : ContDiff ℝ ∞ cutoff := hχ.comp (contDiff_fst.comp contDiff_fst)
  have htransport (q : ProfilePoint × (ℝ × ℝ)) :
      inwardTraceDirectional v₀ g q = cutoff q * (e q - (m ∘ Prod.fst) q) :=
    layerMovingDefectPrimitive_cutoff_direction hP d he hp₁ hp₂ χ
      (hg.differentiable (by simp) q)
  have ht := layerMovingNegativeTilt_corrected_jets (n := n + 1) (p := p)
    hε hε₁ J v₀ v₁ v₂ vᵣ hF hB hg htransport rfl hBj hAj hgj hM hFj
  let f := fun q ↦ (1 - cutoff q) * e q
  let g₀ := fun z : ProfilePoint ↦ Γ z + ε * (χ z.1 * m z)
  let T := fun q ↦ N A q - (Γ q.1 + ε * ((1 - cutoff q) * e q + cutoff q * m q.1))
  have hf : ContDiff ℝ ∞ f := (contDiff_const.sub hcutoff).mul he
  have hg₀ : ContDiff ℝ ∞ g₀ :=
    hΓ.add (contDiff_const.mul ((hχ.comp contDiff_fst).mul hm))
  have hT : ContDiff ℝ ∞ T := (hN A hA).sub
    ((hΓ.comp contDiff_fst).add (contDiff_const.mul (hf.add (hcutoff.mul (hm.comp contDiff_fst)))))
  have hexp (q : ProfilePoint × (ℝ × ℝ)) : N A q = g₀ q.1 + ε * f q + T q := by
    dsimp only [g₀, f, T, cutoff]
    ring
  exact layerMoving_fast_jet_of_expansion hf hT hg₀ hε.le hexp v hej ht

/-- The complementary cutoff confines the first-order fast term to a
bounded radial interval, even when the defect grows polynomially. -/
theorem layer_actual_cutoff_defect_jets {n b : ℕ} {R C K : ℝ}
    {e : ProfilePoint × (ℝ × ℝ) → ℝ} (he : ContDiff ℝ ∞ e)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hle : ∀ r < -1, χ r = 1)
    (hC : 0 ≤ C) (hK : 0 ≤ K) {p : ProfilePoint × (ℝ × ℝ)} (hp : p.1.1 ≤ R)
    (hej : LayerMovingJetLE n p e (C * (1 + |p.1.1|) ^ b))
    (hcj : LayerMovingJetLE n p (fun z ↦ 1 - χ z.1.1) K) :
    LayerMovingJetLE n p (fun z ↦ (1 - χ z.1.1) * e z)
      (2 ^ n * (K * (C * (1 + max 1 R) ^ b))) := by
  intro j hj
  by_cases h : p.1.1 < -1
  · have hn : ∀ᶠ z : ProfilePoint × (ℝ × ℝ) in nhds p, z.1.1 < -1 :=
      ((continuous_fst.comp continuous_fst).continuousAt : ContinuousAt
        (fun z : ProfilePoint × (ℝ × ℝ) ↦ z.1.1) p).eventually (gt_mem_nhds h)
    have hzero : (fun z : ProfilePoint × (ℝ × ℝ) ↦ (1 - χ z.1.1) * e z) =ᶠ[nhds p] 0 :=
      hn.mono fun z hz ↦ by simp only [hle _ hz, sub_self, zero_mul, Pi.zero_apply]
    rw [(hzero.iteratedFDeriv ℝ j).eq_of_nhds]
    change ‖iteratedFDeriv ℝ j (fun _ : ProfilePoint × (ℝ × ℝ) ↦ (0 : ℝ)) p‖ ≤ _
    cases j with
    | zero => simpa only [norm_iteratedFDeriv_zero, norm_zero] using
        (show 0 ≤ (2 : ℝ) ^ n * (K * (C * (1 + max 1 R) ^ b)) by positivity)
    | succ j => simpa only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero] using
        (show 0 ≤ (2 : ℝ) ^ n * (K * (C * (1 + max 1 R) ^ b)) by positivity)
  have hrad : |p.1.1| ≤ max 1 R := abs_le.mpr
    ⟨(neg_le_neg (le_max_left 1 R)).trans (le_of_not_gt h), hp.trans (le_max_right 1 R)⟩
  have hbase : 0 ≤ C * (1 + max 1 R) ^ b := by positivity
  have hb (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDeriv ℝ i e p‖ ≤ C * (1 + max 1 R) ^ b :=
    (hej i hi).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (add_le_add_right hrad 1) b) hC)
  let f := fun z : ProfilePoint × (ℝ × ℝ) ↦ 1 - χ z.1.1
  have hf : ContDiff ℝ ∞ f := contDiff_const.sub (hχ.comp (contDiff_fst.comp contDiff_fst))
  change ‖iteratedFDeriv ℝ j (f * e) p‖ ≤ _
  have hsum : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) = 2 ^ j := by
    exact_mod_cast Nat.sum_range_choose j
  refine (norm_iteratedFDeriv_mul_le hf he p (by simp)).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (K * (C * (1 + max 1 R) ^ b)) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hcj i (Nat.le_of_lt_succ (Finset.mem_range.mp hi) |>.trans hj))
          (hb _ ((Nat.sub_le j i).trans hj)) (norm_nonneg _) hK) (by positivity)
    _ = 2 ^ j * (K * (C * (1 + max 1 R) ^ b)) := by rw [← Finset.sum_mul, hsum]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj)
      (mul_nonneg hK hbase)

/-- Polynomial mixed jets of the actual defect and cutoff primitive yield
a uniform fast tilt bound on the logarithmic slab. The first-order term
uses the bounded transition interval, while the remaining polynomial
weight is absorbed by the extra power of epsilon. -/
theorem layer_actual_corrected_tilt_fast_jets_log
    {P d n b : ℕ} (hP : 0 < P) {ε J L R C Kχ : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hL : 0 ≤ L) (hR : 0 ≤ R) (hC : 1 ≤ C) (hKχ : 0 ≤ Kχ)
    (v₁ v₂ vᵣ : ProfilePoint × (ℝ × ℝ))
    {F : ℝ × (ProfilePoint × (ℝ × ℝ)) → ℝ} (hF : ContDiff ℝ ∞ F)
    {B : ProfilePoint × (ℝ × ℝ) → ℝ} (hB : ContDiff ℝ ∞ B)
    {Γ : ProfilePoint → ℝ} (hΓ : ContDiff ℝ ∞ Γ)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ₁ : ∀ r < -1, χ r = 1)
    (p : ProfilePoint × (ℝ × ℝ)) (v : ℝ × ℝ)
    (hpr : p.1.1 ≤ R) (hr : |p.1.1| ≤ L * Real.log ε⁻¹ + R) :
    let v₀ : ProfilePoint × (ℝ × ℝ) := (0, (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ)))
    let N := layerMovingNegativeTilt ε J v₀ v₁ v₂ vᵣ F
    let e := layerMovingDefect ε (N B) (Γ ∘ Prod.fst)
    let g := layerActualMotionCorrection P d χ e
    let A := fun q ↦ B q - ε ^ 2 * g q
    let W := C * (1 + |p.1.1|) ^ b
    let S := ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 + (J ^ 2)⁻¹ * ‖vᵣ‖ ^ 2
    let k := b * (n + 3)
    (∀ z t, Function.Periodic (fun s ↦ e (z, (s, t))) (2 * Real.pi)) →
    (∀ z s, Function.Periodic (fun t ↦ e (z, (s, t))) (2 * Real.pi)) →
    ContDiff ℝ ∞ e →
    LayerMovingJetLE (n + 1) p e W →
    LayerMovingJetLE (n + 1) p (fun z ↦ 1 - χ z.1.1) Kχ →
    LayerMovingJetLE (n + 2) p B W →
    LayerMovingJetLE (n + 2) p A W →
    LayerMovingJetLE (n + 2) p g W →
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ j ≤ n + 1,
      ‖iteratedFDeriv ℝ j (inwardTraceDirectional (1, 0) F)
        ((1 - t) * (ε * B p) + t * (ε * A p), p)‖ ≤ W) →
    LayerMovingJetLE n p (inwardTraceDirectional (0, v) (N A))
      (ε * (2 ^ (n + 1) * (Kχ * (C * (1 + max 1 R) ^ b)) +
        (1 + 2 ^ (n + 1) * (↑(n + 1).factorial : ℝ) + 4⁻¹ * (2 ^ (n + 1) * 2) * S) *
          (C ^ (n + 3) * ((1 + L + R) ^ k * ((k.factorial : ℝ) * Real.exp 1)))) * ‖v‖) := by
  intro v₀ N e g A W S k hp₁ hp₂ he hej hχj hBj hAj hgj hFj
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hW : 1 ≤ W := one_le_mul_of_one_le_of_one_le hC
    (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _)))
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hj := layer_actual_corrected_tilt_fast_jets (d := d) hP hε hε₁
    v₁ v₂ vᵣ hF hB hΓ hχ p v hp₁ hp₂ hBj hAj hgj (zero_le_one.trans hW) hFj
    (layer_actual_cutoff_defect_jets he hχ hχ₁ hC₀ hKχ hpr hej hχj)
  have hpow : ε * W ^ (n + 3) ≤
      C ^ (n + 3) * ((1 + L + R) ^ k * ((k.factorial : ℝ) * Real.exp 1)) := by
    have hb := layerMoving_epsilon_radial_weight_le hε hε₁ hL hR hr k
    dsimp only [W]
    rw [mul_pow, ← pow_mul, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  let T : ℝ := 1 + 2 ^ (n + 1) * (↑(n + 1).factorial : ℝ) + 4⁻¹ * (2 ^ (n + 1) * 2) * S
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hbudget :
      W + 2 ^ (n + 1) * (W * ((n + 1).factorial * W * max 1 W ^ (n + 1))) +
        4⁻¹ * (2 ^ (n + 1) * (W * (W + W))) * S ≤ T * W ^ (n + 3) := by
    rw [max_eq_right hW]
    have hW₁ : W ≤ W ^ (n + 3) := by
      simpa only [pow_one] using pow_le_pow_right₀ hW (show 1 ≤ n + 3 by omega)
    have hW₂ : W ^ 2 ≤ W ^ (n + 3) := pow_le_pow_right₀ hW (by omega)
    have hm : 2 ^ (n + 1) * (W * ((n + 1).factorial * W * W ^ (n + 1))) =
        (2 ^ (n + 1) * (↑(n + 1).factorial : ℝ)) * W ^ (n + 3) := by
      rw [show n + 3 = (n + 1) + 2 by omega, pow_add]
      ring
    have hh : 4⁻¹ * (2 ^ (n + 1) * (W * (W + W))) * S =
        (4⁻¹ * (2 ^ (n + 1) * 2) * S) * W ^ 2 := by ring
    rw [hm, hh]
    calc
      _ ≤ W ^ (n + 3) + (2 ^ (n + 1) * (↑(n + 1).factorial : ℝ)) * W ^ (n + 3) +
          (4⁻¹ * (2 ^ (n + 1) * 2) * S) * W ^ (n + 3) :=
        add_le_add (add_le_add_left hW₁ _) (mul_le_mul_of_nonneg_left hW₂ (by positivity))
      _ = _ := by dsimp only [T]; ring
  intro j hj'
  refine (hj j hj').trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply mul_le_mul_of_nonneg_left _ hε.le
  refine add_le_add_right ((mul_le_mul_of_nonneg_left hbudget hε.le).trans ?_) _
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hpow hT

/-- The corrected height at physical outgoing distance equal to epsilon
squared times the scaled layer radius. The first argument of the outgoing
primitive is the scaled coordinate (kappa minus one) over epsilon. -/
@[expose] noncomputable def layerActualCorrectedHeight (ε c₀ : ℝ)
    (Q : ProfilePoint × (ℝ × ℝ) → ℝ) (H : (ℝ × ℝ) × (ℝ × ℝ) → ℝ)
    (P d : ℕ) (χ : ℝ → ℝ) (e : ProfilePoint × (ℝ × ℝ) → ℝ)
    (p : ProfilePoint × (ℝ × ℝ)) : ℝ :=
  1 + ε ^ 2 * (-p.1.1 + Q ((-ε * p.1.1, p.1.2), p.2) + c₀) +
    ε ^ 3 * H (p.1.2, p.2) - ε ^ 4 * layerActualMotionCorrection P d χ e p

/-- Differentiation of the corrected height gives the normalized speed.
The endpoint term is constant in scaled layer radius, and the correction
uses the radial derivative of the very same cutoff temporal primitive. -/
theorem layer_actual_corrected_height_speed {ε : ℝ} (hε : ε ≠ 0)
    (c₀ : ℝ) {Q : ProfilePoint × (ℝ × ℝ) → ℝ} (H : (ℝ × ℝ) × (ℝ × ℝ) → ℝ)
    (P d : ℕ) (χ : ℝ → ℝ) (e : ProfilePoint × (ℝ × ℝ) → ℝ)
    (p : ProfilePoint × (ℝ × ℝ))
    (hQ : DifferentiableAt ℝ Q ((-ε * p.1.1, p.1.2), p.2))
    (hg : DifferentiableAt ℝ (layerActualMotionCorrection P d χ e) p) :
    -deriv (fun r ↦ layerActualCorrectedHeight ε c₀ Q H P d χ e ((r, p.1.2), p.2)) p.1.1 /
      ε ^ 2 =
        1 + ε * inwardTraceDirectional ((1, 0), 0) Q ((-ε * p.1.1, p.1.2), p.2) +
          ε ^ 2 * inwardTraceDirectional ((1, 0), 0) (layerActualMotionCorrection P d χ e) p := by
  let r := p.1.1
  have hline : HasDerivAt (fun t : ℝ ↦ ((t, p.1.2), p.2))
      (((1, 0), 0) : ProfilePoint × (ℝ × ℝ)) r :=
    ((hasDerivAt_id' r).prodMk (hasDerivAt_const r p.1.2)).prodMk (hasDerivAt_const r p.2)
  have hlineQ : HasDerivAt (fun t : ℝ ↦ ((-ε * t, p.1.2), p.2))
      (((-ε, 0), 0) : ProfilePoint × (ℝ × ℝ)) r := by
    simpa only [id_eq, mul_one] using
      ((((hasDerivAt_id r).const_mul (-ε)).prodMk (hasDerivAt_const r p.1.2)).prodMk
        (hasDerivAt_const r p.2))
  have hq := hQ.hasFDerivAt.comp_hasDerivAt r hlineQ
  have hd := hg.hasFDerivAt.comp_hasDerivAt_of_eq r hline (by rcases p with ⟨⟨_, _⟩, _⟩; rfl)
  have hv : (((-ε, 0), 0) : ProfilePoint × (ℝ × ℝ)) =
      (-ε) • (((1, 0), 0) : ProfilePoint × (ℝ × ℝ)) := by simp
  rw [hv, map_smul, smul_eq_mul] at hq
  have hs := ((((hasDerivAt_id' r).neg.add hq).add_const c₀).const_mul (ε ^ 2)).const_add 1
  have ht := (hs.add_const (ε ^ 3 * H (p.1.2, p.2))).sub (hd.const_mul (ε ^ 4))
  have hd' := ht.deriv
  change deriv (fun t ↦ layerActualCorrectedHeight ε c₀ Q H P d χ e ((t, p.1.2), p.2)) _ = _ at hd'
  unfold inwardTraceDirectional
  rw [hd']
  field_simp [hε]
  ring

/-- The time primitive of the actual outgoing waves, obtained by
multiplying each normalized angular primitive by its radial-to-temporal
frequency ratio. -/
@[expose] noncomputable def layerActualOutgoingPrimitive (N Λ : ℕ)
    (lam : ℝ × ℝ → ℝ) (ε : ℝ) (p : ProfilePoint × (ℝ × ℝ)) : ℝ :=
  ∑ i : AngularIndex N,
    (-2 * outgoingAngularRoot N Λ i (1 + ε * p.1.1) / angularTemporal N i) *
      outgoingAngularPrimitive N Λ lam i
        (1 + ε * p.1.1, p.1.2, outgoingAngularPhase N Λ ε i (1 + ε * p.1.1) p.2)

private theorem layer_actual_outgoing_frequencies_pos {N Λ : ℕ} (hN : 1 ≤ N) (hΛ : 0 < Λ)
    (i : AngularIndex N) :
    0 < angularTemporal N i ∧ 0 < planarNormSq (angularWaveVector N Λ i) := by
  have hn := zero_lt_one.trans_le (angular_temporal_bounds hN i).1
  have hs := (div_pos (pow_pos (Nat.cast_pos.mpr hΛ : (0 : ℝ) < Λ) 2)
    (by norm_num : (0 : ℝ) < 32)).trans_le (angular_radial_bounds hN (Λ : ℝ) i).1
  exact ⟨hn, (div_pos_iff_of_pos_right (mul_pos (by norm_num) hn)).mp hs⟩

private noncomputable def layerActualOutgoingPrimitiveJoint (N Λ : ℕ) (lam : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  let κ := 1 + p.1 * p.2.1
  ∑ i : AngularIndex N, (-2 * outgoingAngularRoot N Λ i κ / angularTemporal N i) *
    outgoingAngularPrimitive N Λ lam i (κ, p.2.2.1,
      angularPhase (angularLabel N i) (angularOffset N i) p.2.2.2 -
        p.2.1 * meanOutgoingRoot N Λ i κ)

/-- Every fixed mixed jet of the actual outgoing time primitive is uniformly
bounded on compact sets of the scaled variables, including the two sides
of the matching section. -/
theorem exists_bound_iteratedFDeriv_layerActualOutgoingPrimitive {N Λ : ℕ} {lam : ℝ × ℝ → ℝ}
    (hN : 2457600 ≤ N) (hΛ : 0 < Λ) (hlam : ContDiff ℝ ∞ lam)
    (hrange : ∀ y, lam y ∈ Icc (0 : ℝ) 1)
    {K : Set (ProfilePoint × (ℝ × ℝ))} (hK : IsCompact K) :
    ∃ η > 0, ∀ n : ℕ, ∃ C ≥ 0, ∀ ε ∈ Ioc (0 : ℝ) η, ∀ p ∈ K,
      ContDiffAt ℝ ∞ (layerActualOutgoingPrimitive N Λ lam ε) p ∧
        ‖iteratedFDeriv ℝ n (layerActualOutgoingPrimitive N Λ lam ε) p‖ ≤ C := by
  obtain ⟨δ, hδ, hext⟩ := exists_layer_actual_outgoing_primitive_region hN hΛ
  have hmem := hext lam hlam hrange
  let F := layerActualOutgoingPrimitiveJoint N Λ lam
  have hs (p : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ)) (hp : 1 + p.1 * p.2.1 < 1 + δ) :
      ContDiffAt ℝ ∞ F p := by
    unfold F layerActualOutgoingPrimitiveJoint
    apply ContDiffAt.sum
    intro i _
    obtain ⟨hn, hK'⟩ := layer_actual_outgoing_frequencies_pos (show 1 ≤ N by omega) hΛ i
    have hdisc (t : ℝ) (ht : t < 1 + δ) :
        0 < outgoingDiscriminant (angularTemporal N i) (planarNormSq (angularWaveVector N Λ i)) t :=
      (interior_subset (hmem i t ht 0 0)).1
    let k := fun q : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ) ↦ 1 + q.1 * q.2.1
    have hk : ContDiffAt ℝ ∞ k p := by dsimp [k]; fun_prop
    have hroot : ContDiffAt ℝ ∞ (outgoingAngularRoot N Λ i) (k p) :=
      contDiffAt_outgoing_root hn.ne' (hdisc _ hp)
    have hangle : ContDiffAt ℝ ∞
        (fun q : ℝ × ℝ × (ℝ × ℝ) × (ℝ × ℝ) ↦
          angularPhase (angularLabel N i) (angularOffset N i) q.2.2.2) p := by
      unfold angularPhase
      fun_prop
    have hphase := hangle.sub (contDiffAt_snd.fst.mul
      ((contDiffAt_meanOutgoingRoot i hδ hp hn.ne' hdisc).comp p hk))
    have hA : ContDiff ℝ ∞ (incidentAmplitude N Λ lam) :=
      (contDiff_const.mul hlam).div_const _
    exact ((contDiffAt_const.mul (hroot.comp p hk)).div_const _).mul
      ((contDiffAt_outgoingIncidentPrimitive hn hK' hA (hmem i _ hp _ _)).comp p
        (hk.prodMk (contDiffAt_snd.snd.fst.prodMk hphase)))
  let A := LinearIsometryEquiv.prodAssoc ℝ ℝ (ℝ × ℝ) (ℝ × ℝ)
  let f := fun ε ↦ layerActualOutgoingPrimitive N Λ lam ε ∘ A.symm
  have he (ε : ℝ) (hε : ε ≠ 0) : f ε = fun p ↦ F (ε, p) := by
    funext p
    change layerActualOutgoingPrimitive N Λ lam ε ((p.1, p.2.1), p.2.2) = _
    unfold layerActualOutgoingPrimitive F layerActualOutgoingPrimitiveJoint
    simp only [outgoingAngularPhase_eq_meanOutgoingRoot N Λ _ hε]
  obtain ⟨η, hη, h⟩ := exists_bound_iteratedFDeriv_of_smooth_scaledOutgoing he hδ hs
    (hK.image A.continuous)
  refine ⟨η, hη, fun n ↦ ?_⟩
  obtain ⟨C, hC, hc⟩ := h n
  refine ⟨C, hC, fun ε hε p hp ↦ ?_⟩
  have hp' := hc ε hε (A p) (mem_image_of_mem A hp)
  have he' : layerActualOutgoingPrimitive N Λ lam ε = f ε ∘ A := by
    funext z
    simp only [f, Function.comp_apply, A.symm_apply_apply]
  rw [he', A.norm_iteratedFDeriv_comp_right]
  exact ⟨hp'.1.comp p A.contDiff.contDiffAt, hp'.2⟩

/-- Differentiating the actual outgoing primitive in the independent fast
time direction recovers the scaled outgoing velocity. -/
theorem hasDerivAt_layerActualOutgoingPrimitive_time_of_region
    {N Λ : ℕ} {lam : ℝ × ℝ → ℝ} (hN : 1 ≤ N) (hΛ : 0 < Λ)
    (hlam : ContDiff ℝ ∞ lam) (ε x : ℝ) (y θ : ℝ × ℝ)
    (hreg : ∀ i : AngularIndex N, (1 + ε * x, y, outgoingAngularPhase N Λ ε i (1 + ε * x) θ) ∈
      outgoingPrimitiveRegion (angularTemporal N i) (angularWaveVector N Λ i)
        (incidentAmplitude N Λ lam)) :
    HasDerivAt (fun t : ℝ ↦ layerActualOutgoingPrimitive N Λ lam ε ((x, y), θ + t • angularTime N))
      (layerActualOutgoing N Λ lam ε (x, y, θ)) 0 := by
  unfold layerActualOutgoingPrimitive layerActualOutgoing qOut
  let κ := 1 + ε * x
  change HasDerivAt (fun t : ℝ ↦ ∑ i : AngularIndex N,
    (-2 * outgoingAngularRoot N Λ i κ / angularTemporal N i) *
      outgoingAngularPrimitive N Λ lam i (κ, y, outgoingAngularPhase N Λ ε i κ
        (θ + t • angularTime N))) (∑ i : AngularIndex N,
    outgoingIncidentWave (angularTemporal N i) (angularWaveVector N Λ i)
      (incidentAmplitude N Λ lam) (κ, y, outgoingAngularPhase N Λ ε i κ θ)) 0
  apply HasDerivAt.fun_sum
  intro i _
  let φ := outgoingAngularPhase N Λ ε i κ θ
  obtain ⟨hn, hk⟩ := layer_actual_outgoing_frequencies_pos hN hΛ i
  have hA : ContDiff ℝ ∞ (incidentAmplitude N Λ lam) :=
    (contDiff_const.mul hlam).div_const _
  have hphase (t : ℝ) :
      outgoingAngularPhase N Λ ε i κ (θ + t • angularTime N) = φ + t * angularTemporal N i := by
    rw [← angular_label_pair_time N i]
    simp only [φ, outgoingAngularPhase, angularPhase, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  have hdphase : HasDerivAt (fun t : ℝ ↦ outgoingAngularPhase N Λ ε i κ
      (θ + t • angularTime N)) (angularTemporal N i) 0 := by
    simp_rw [hphase]
    simpa only [id_eq, one_mul] using (((hasDerivAt_id (0 : ℝ)).mul_const
      (angularTemporal N i)).const_add φ)
  let Q := fun z ↦ outgoingAngularPrimitive N Λ lam i (κ, y, z)
  have hQ : DifferentiableAt ℝ Q φ :=
    ((contDiffAt_outgoingIncidentPrimitive hn hk hA (hreg i)).comp (f := fun z ↦ (κ, y, z)) φ
      (by fun_prop)).differentiableAt (by simp)
  have h := hQ.hasDerivAt.comp_of_eq 0 hdphase (by rw [hphase, zero_mul, add_zero])
  have hcalc := h.const_mul (-2 * outgoingAngularRoot N Λ i κ / angularTemporal N i)
  have hm := mul_deriv_outgoingIncidentPrimitive hn hk hA (hreg i)
  have heq : -2 * outgoingAngularRoot N Λ i κ / angularTemporal N i *
      (deriv Q φ * angularTemporal N i) = -2 * outgoingAngularRoot N Λ i κ * deriv Q φ := by
    field_simp [hn.ne']
  change (-2 * outgoingAngularRoot N Λ i κ) * deriv Q φ = _ at hm
  rw [heq, hm] at hcalc
  exact hcalc

/-- The primitive recovers the actual outgoing velocity on the backward
half-line. -/
theorem hasDerivAt_layerActualOutgoingPrimitive_time
    {N Λ : ℕ} {lam : ℝ × ℝ → ℝ} (hN : 2457600 ≤ N) (hΛ : 0 < Λ)
    (hlam : ContDiff ℝ ∞ lam) (hrange : ∀ y, lam y ∈ Icc (0 : ℝ) 1)
    (ε x : ℝ) (hx : 1 + ε * x ≤ 1) (y θ : ℝ × ℝ) :
    HasDerivAt (fun t : ℝ ↦ layerActualOutgoingPrimitive N Λ lam ε ((x, y), θ + t • angularTime N))
      (layerActualOutgoing N Λ lam ε (x, y, θ)) 0 :=
  hasDerivAt_layerActualOutgoingPrimitive_time_of_region (by omega) hΛ hlam ε x y θ
    (fun i ↦ mem_outgoingPrimitiveRegion_of_angular hN (Nat.cast_pos.mpr hΛ) hrange i hx)

/-- The zero-section mixed time and radial slope is the common incident
charge plus the slow trace term. The derivative holds on a two-sided
neighborhood because the actual primitive uses the right extension. -/
theorem hasDerivAt_layerActualOutgoingPrimitive_time_zero
    {N Λ : ℕ} {lam : ℝ × ℝ → ℝ} (hN : 2457600 ≤ N) (hΛ : 0 < Λ)
    (hlam : ContDiff ℝ ∞ lam) (hrange : ∀ y, lam y ∈ Icc (0 : ℝ) 1)
    {ε : ℝ} (hε : ε ≠ 0) (y θ : ℝ × ℝ) :
    HasDerivAt (fun x ↦ deriv (fun t : ℝ ↦
      layerActualOutgoingPrimitive N Λ lam ε ((x, y), θ + t • angularTime N)) 0)
      (deriv (qIn N Λ lam 1 y θ) 0 + ε * qOutSlowTrace N Λ lam y θ) 0 := by
  obtain ⟨δ, hδ, hext⟩ := exists_layer_actual_outgoing_primitive_region hN hΛ
  have hc : ContinuousAt (fun x : ℝ ↦ 1 + ε * x) 0 := by fun_prop
  have hh : ∀ᶠ x : ℝ in nhds 0, 1 + ε * x < 1 + δ :=
    hc.eventually (gt_mem_nhds (by simpa only [mul_zero, add_zero] using lt_add_of_pos_right (1 : ℝ) hδ))
  refine (hasDerivAt_layerActualOutgoing_zero (by omega) hΛ hlam hrange hε y θ).congr_of_eventuallyEq ?_
  exact hh.mono fun x hx ↦
    (hasDerivAt_layerActualOutgoingPrimitive_time_of_region (by omega) hΛ hlam ε x y θ
      (fun i ↦ hext lam hlam hrange i _ hx _ _)).deriv

namespace InwardSequenceStage

variable {ι : Type*} {a J D d D₁ : ι → ℝ} {aStar : ℝ} {N Λ M : ℕ}
variable {hN : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ} {ℓ : ℝ}
variable (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))
variable {p : ∀ u k, InitialProfile (a u) (incidentLabels hN hΛ) ((P u).envelope k)}
variable {S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count)}

/-- In the outgoing distance coordinate, the first radial slope of the
time derivative of the actual primitive is minus the charge of the
matching inward history, with the explicit slow trace correction. -/
theorem History.hasDerivAt_layerActualOutgoingPrimitive_distance_time_zero
    (hist : ∀ u, History (fun _ : Unit ↦ P u) (fun _ ↦ D₁ u) hN hΛ
      (fun _ ↦ p u) c ℓ M (S u))
    (hNlarge : 56033280 ≤ N) (u : ι) (ha₀ : 0 ≤ a u) (ha : a u < 1)
    (j : ℕ) (hj : j ≤ M) (k : Fin (P u).count) (y θ : ℝ × ℝ)
    {ε : ℝ} (hε : ε ≠ 0) :
    let lam := (P u).envelope k
    let f := fun b : ℝ × ℝ ↦ fastTrace P (incidentLabels hN hΛ).d (S u j) k 0 (b, y, θ)
    HasDerivAt (fun x ↦ deriv (fun t : ℝ ↦
      layerActualOutgoingPrimitive N Λ lam ε ((-x, y), θ + t • angularTime N)) 0)
      (-fderiv ℝ (inwardTraceFast f) (1, 0) (0, 1) - ε * qOutSlowTrace N Λ lam y θ) 0 := by
  intro lam f
  have htrace := History.fastTrace_incident_value_and_phase_of_varying_starts
    P hist hNlarge u ha₀ ha j hj k y θ
  have hcharge := deriv_qIn_one_zero_eq_angular_charge hNlarge hΛ
    ((P u).envelope_smooth k) ((P u).envelope_range k) y θ
  have heq : deriv (qIn N Λ lam 1 y θ) 0 = fderiv ℝ (inwardTraceFast f) (1, 0) (0, 1) :=
    hcharge.trans htrace.2.2.symm
  have hp := hasDerivAt_layerActualOutgoingPrimitive_time_zero (by omega : 2457600 ≤ N)
    (by omega : 0 < Λ) ((P u).envelope_smooth k) ((P u).envelope_range k) hε y θ
  rw [show deriv (qIn N Λ ((P u).envelope k) 1 y θ) 0 =
    fderiv ℝ (inwardTraceFast f) (1, 0) (0, 1) from heq] at hp
  have hn : HasDerivAt (fun x : ℝ ↦ -x) (-1) 0 := (hasDerivAt_id' (0 : ℝ)).neg
  have hh := hp.comp_of_eq 0 hn neg_zero.symm
  change HasDerivAt (fun x ↦ deriv (fun t : ℝ ↦
    layerActualOutgoingPrimitive N Λ lam ε ((-x, y), θ + t • angularTime N)) 0) _ 0 at hh
  simpa only [mul_neg, mul_one, neg_add_rev, sub_eq_add_neg, add_comm] using hh

end InwardSequenceStage

section MovingEndpoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem norm_layer_actual_directional_jet_le {f : E → ℝ} {p : E} {n : ℕ}
    (hf : ContDiff ℝ ∞ f) (v : E) :
    ‖iteratedFDeriv ℝ n (inwardTraceDirectional v f) p‖ ≤
      ‖iteratedFDeriv ℝ (n + 1) f p‖ * ‖v‖ := by
  have hd := (hf.contDiffAt (x := p)).fderiv_right (m := ∞) (by simp)
  have h := norm_iteratedFDeriv_clm_apply_const (c := v) hd (n := n) (by simp)
  rwa [norm_iteratedFDeriv_fderiv, mul_comm] at h

/-- The normalized derivative of the actual corrected height is one plus a
uniform order-epsilon error in mixed jets on the logarithmic slab. The two
inputs are jets of the outgoing primitive and of the actual cutoff primitive. -/
theorem layer_actual_normalized_speed_sub_one_jets {n b P d : ℕ}
    {ε c₀ L R C K : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hL : 0 ≤ L) (hR : 0 ≤ R)
    {Q : ProfilePoint × (ℝ × ℝ) → ℝ} (hQ : ContDiff ℝ ∞ Q)
    (H : (ℝ × ℝ) × (ℝ × ℝ) → ℝ)
    (χ : ℝ → ℝ) (e : ProfilePoint × (ℝ × ℝ) → ℝ)
    (hg : ContDiff ℝ ∞ (layerActualMotionCorrection P d χ e))
    (p : ProfilePoint × (ℝ × ℝ)) (hr : |p.1.1| ≤ L * Real.log ε⁻¹ + R)
    (hQj : LayerMovingJetLE (n + 1) ((-ε * p.1.1, p.1.2), p.2) Q K)
    (hgj : LayerMovingJetLE (n + 1) p (layerActualMotionCorrection P d χ e)
      (C * (1 + |p.1.1|) ^ b)) :
    LayerMovingJetLE n p (fun z ↦
      -deriv (fun t ↦ layerActualCorrectedHeight ε c₀ Q H P d χ e ((t, z.1.2), z.2)) z.1.1 /
        ε ^ 2 - 1)
      (ε * (K + C * ((1 + L + R) ^ b * ((b.factorial : ℝ) * Real.exp 1)))) := by
  let g := layerActualMotionCorrection P d χ e
  let w : ProfilePoint × (ℝ × ℝ) := ((1, 0), 0)
  have hw : ‖w‖ = 1 := by norm_num [w, Prod.norm_def]
  let F := ContinuousLinearMap.fst ℝ ProfilePoint (ℝ × ℝ)
  let A := (((-ε) • (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp F).prod
    ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp F)).prod
      (ContinuousLinearMap.snd ℝ ProfilePoint (ℝ × ℝ))
  have hA (z : ProfilePoint × (ℝ × ℝ)) : A z = ((-ε * z.1.1, z.1.2), z.2) := rfl
  have hAn : ‖A‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    rw [hA, one_mul, Prod.norm_def, Prod.norm_def, Real.norm_eq_abs, abs_mul,
      abs_neg, abs_of_pos hε]
    exact max_le (max_le
      ((mul_le_of_le_one_left (abs_nonneg _) hε₁).trans ((norm_fst_le z.1).trans (norm_fst_le z)))
      ((norm_snd_le z.1).trans (norm_fst_le z))) (norm_snd_le z)
  let T := inwardTraceDirectional w Q ∘ A
  let G := inwardTraceDirectional w g
  have hT : ContDiff ℝ ∞ T := (contDiff_inwardTraceDirectional hQ w).comp A.contDiff
  have hG : ContDiff ℝ ∞ G := contDiff_inwardTraceDirectional hg w
  have hidentity (z : ProfilePoint × (ℝ × ℝ)) :
      -deriv (fun t ↦ layerActualCorrectedHeight ε c₀ Q H P d χ e ((t, z.1.2), z.2)) z.1.1 /
        ε ^ 2 - 1 = ε * T z + ε ^ 2 * G z := by
    rw [layer_actual_corrected_height_speed hε.ne' c₀ H P d χ e z
      (hQ.differentiable (by simp) _) (hg.differentiable (by simp) _)]
    change 1 + ε * T z + ε ^ 2 * G z - 1 = _
    ring
  simp_rw [hidentity]
  intro j hj
  have hjT : ‖iteratedFDeriv ℝ j T p‖ ≤ K := by
    rw [A.iteratedFDeriv_comp_right (contDiff_inwardTraceDirectional hQ w) p (by simp)]
    refine ((iteratedFDeriv ℝ j (inwardTraceDirectional w Q) (A p)).norm_compContinuousLinearMap_le
      (fun _ ↦ A)).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hAn)).trans ?_
    exact (norm_layer_actual_directional_jet_le hQ w).trans
      (by simpa only [hw, mul_one, hA] using hQj _ (Nat.succ_le_succ hj))
  have hjG : ‖iteratedFDeriv ℝ j G p‖ ≤ C * (1 + |p.1.1|) ^ b :=
    (norm_layer_actual_directional_jet_le hg w).trans
      (by simpa only [hw, mul_one] using hgj _ (Nat.succ_le_succ hj))
  have hC : 0 ≤ C :=
    nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hgj 0 (Nat.zero_le _))) (by positivity)
  have hfin := layerMoving_epsilon_radial_weight_le hε hε₁ hL hR hr b
  change ‖iteratedFDeriv ℝ j ((fun z ↦ ε • T z) + (fun z ↦ ε ^ 2 • G z)) p‖ ≤ _
  have hj' : (j : ℕ∞ω) ≤ ∞ := by simp
  rw [iteratedFDeriv_add_apply
    ((hT.const_smul ε).of_le hj').contDiffAt ((hG.const_smul (ε ^ 2)).of_le hj').contDiffAt]
  change ‖iteratedFDeriv ℝ j (ε • T) p + iteratedFDeriv ℝ j (ε ^ 2 • G) p‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply (hT.of_le hj').contDiffAt,
    iteratedFDeriv_const_smul_apply (hG.of_le hj').contDiffAt]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hε, abs_of_nonneg (sq_nonneg ε)]
  calc
    _ ≤ ε * K + ε ^ 2 * (C * (1 + |p.1.1|) ^ b) :=
      add_le_add (mul_le_mul_of_nonneg_left hjT hε.le)
        (mul_le_mul_of_nonneg_left hjG (sq_nonneg ε))
    _ = ε * K + (ε * C) * (ε * (1 + |p.1.1|) ^ b) := by ring
    _ ≤ ε * K + (ε * C) * ((1 + L + R) ^ b * ((b.factorial : ℝ) * Real.exp 1)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hfin (mul_nonneg hε.le hC))
    _ = _ := by ring

/-- The outgoing displacement inherits its mixed jets from the first and
second scaled radial jets of the primitive. The Taylor remainder retains
one power of epsilon after normalization by the graph scale. -/
theorem layer_actual_outgoing_change_jets {ε K C M : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (r : E →L[ℝ] ℝ) {Q : ℝ × E → ℝ} (hQ : ContDiff ℝ ∞ Q)
    {n : ℕ} {p : E} (hr : LayerMovingJetLE n p r K)
    (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hQ₁ : LayerMovingJetLE n p (fun z ↦ inwardTraceDirectional (1, 0) Q (0, z)) C)
    (hQ₂ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, ∀ j ≤ n,
      ‖iteratedFDeriv ℝ j (inwardTraceDirectional (1, 0) (inwardTraceDirectional (1, 0) Q))
        (u * (t * (ε * r p)), p)‖ ≤ M) :
    LayerMovingJetLE n p (layerMovingOutgoingChange ε r Q)
      (2 ^ n * (K * C) + ε * (2 ^ n * (K * (2 ^ n * (K * (n.factorial * M * max 1 K ^ n)))))) := by
  let L := fun z ↦ inwardTraceDirectional (1, 0) Q (0, z)
  let T := fun z ↦ layerMovingOutgoingChange ε r Q z - r z * L z
  have hL : ContDiff ℝ ∞ L :=
    (contDiff_inwardTraceDirectional hQ (1, 0)).comp (contDiff_const.prodMk contDiff_id)
  have hT : ContDiff ℝ ∞ T :=
    (((hQ.comp ((contDiff_const.mul r.contDiff).prodMk contDiff_id)).sub
      (hQ.comp (contDiff_const.prodMk contDiff_id))).div_const _).sub (r.contDiff.mul hL)
  have hTj := layerMovingOutgoingChange_sub_slope_jets hε hε₁ r hQ hr hM hQ₂
  have hK : 0 ≤ K := (norm_nonneg _).trans (hr 0 (Nat.zero_le _))
  have he : layerMovingOutgoingChange ε r Q = (fun z ↦ r z * L z) + T := by
    funext z
    change _ = r z * L z + (layerMovingOutgoingChange ε r Q z - r z * L z)
    ring
  intro j hj
  rw [he, iteratedFDeriv_add_apply ((r.contDiff.mul hL).of_le (by simp)).contDiffAt
    (hT.of_le (by simp)).contDiffAt]
  refine (norm_add_le _ _).trans (add_le_add ?_ (hTj j hj))
  have hsum : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) = 2 ^ j := by
    exact_mod_cast Nat.sum_range_choose j
  exact (norm_iteratedFDeriv_mul_le r.contDiff hL p (by simp)).trans (calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (K * C) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hr i (Nat.le_of_lt_succ (Finset.mem_range.mp hi) |>.trans hj))
          (hQ₁ _ ((Nat.sub_le j i).trans hj)) (norm_nonneg _) hK) (by positivity)
    _ = 2 ^ j * (K * C) := by rw [← Finset.sum_mul, hsum]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (mul_nonneg hK hC))

/-- The actual moving displacement and reciprocal endpoint slope give the
tilt increment. The outgoing transport remainder is obtained by subtracting
the zero-section slope before estimating the mixed jets, and the inward
endpoint remainder is the explicit reciprocal algebra of the velocity trace. -/
theorem layer_actual_moved_tilt_sub_endpoint_jets
    {ε J K D M KV KZ KL KQ KS : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (r : E →L[ℝ] ℝ) (v₀ v₁ v₂ vᵣ : E)
    (hv₀ : r v₀ = 0) (hv₁ : r v₁ = 0) (hv₂ : r v₂ = 0) (hvᵣ : r vᵣ = 0)
    {A q Z l s : E → ℝ} {Q R : ℝ × E → ℝ}
    (hA : ContDiff ℝ ∞ A) (hQ : ContDiff ℝ ∞ Q) (hR : ContDiff ℝ ∞ R)
    (hq : ContDiff ℝ ∞ q) (hZ : ContDiff ℝ ∞ Z) (hl : ContDiff ℝ ∞ l) (hs : ContDiff ℝ ∞ s)
    (hRpos : ∀ z, R z ≠ 0)
    (hR₀ : ∀ z, R (1, z) = 1 + ε * q z)
    (hR₁ : ∀ z, inwardTraceDirectional (1, 0) R (1, z) = -1 + Z z + ε * l z)
    (hQ₁ : ∀ z, inwardTraceDirectional (1, 0) (inwardTraceDirectional (0, v₀) Q) (0, z) =
      -Z z + ε * s z)
    (n : ℕ) (p : E) :
    let V := layerMovingOutgoingChange ε r Q
    let B := fun z ↦ A z - r z + ε * V z
    let F := fun z : ℝ × E ↦ (1 - 1 / R (1 + ε * z.1, z.2)) / ε
    let L := fun z ↦ (l z + (1 - Z z) * (2 * q z + ε * q z ^ 2)) / R (1, z) ^ 2
    LayerMovingJetLE (n + 1) p A K →
    LayerMovingJetLE (n + 1) p B K →
    LayerMovingJetLE (n + 1) p (fun z ↦ B z - A z) D →
    LayerMovingJetLE (n + 1) p V KV →
    LayerMovingJetLE n p Z KZ →
    LayerMovingJetLE n p L KL →
    LayerMovingJetLE n p r K →
    LayerMovingJetLE n p s KS →
    0 ≤ M → 0 ≤ KQ →
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, ∀ j ≤ n,
      ‖iteratedFDeriv ℝ j (inwardTraceDirectional (1, 0) (inwardTraceDirectional (1, 0) F))
        (u * ((1 - t) * (ε * A p) + t * (ε * B p)), p)‖ ≤ M) →
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, ∀ j ≤ n,
      ‖iteratedFDeriv ℝ j (inwardTraceDirectional (1, 0) (inwardTraceDirectional (1, 0)
        (inwardTraceDirectional (0, v₀) Q))) (u * (t * (ε * r p)), p)‖ ≤ KQ) →
    LayerMovingJetLE n p (fun z ↦ layerMovingNegativeTilt ε J v₀ v₁ v₂ vᵣ F B z -
      layerMovingNegativeTilt ε J v₀ v₁ v₂ vᵣ F A z)
      (ε * (2 ^ n * (K * (2 ^ n * (K * (n.factorial * KQ * max 1 K ^ n)))) +
        2 ^ n * (K * KS) + 2 ^ n * (KV * KZ) + 2 ^ n * (max D KV * KL) +
        2 ^ n * (max D KV * (2 ^ n * (K * (n.factorial * M * max 1 K ^ n)))) +
        4⁻¹ * (2 ^ n * (max D KV * (K + K))) *
          (‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 + (J ^ 2)⁻¹ * ‖vᵣ‖ ^ 2))) := by
  intro V B F L hAj hBj hDj hVj hZj hLj hrj hsj hM hKQ hF₂ hQ₂
  have hV : ContDiff ℝ ∞ V :=
    ((hQ.comp ((contDiff_const.mul r.contDiff).prodMk contDiff_id)).sub
      (hQ.comp (contDiff_const.prodMk contDiff_id))).div_const _
  have hB : ContDiff ℝ ∞ B := (hA.sub r.contDiff).add (contDiff_const.mul hV)
  have hF : ContDiff ℝ ∞ F := by
    have hb : ContDiff ℝ ∞ (fun z : ℝ × E ↦ (1 + ε * z.1, z.2)) := by fun_prop
    exact (contDiff_const.sub (contDiff_const.div (hR.comp hb) (fun z ↦ hRpos _))).div_const _
  have hL : ContDiff ℝ ∞ L :=
    (hl.add ((contDiff_const.sub hZ).mul
      ((contDiff_const.mul hq).add (contDiff_const.mul (hq.pow 2))))).div
      ((hR.comp (contDiff_const.prodMk contDiff_id)).pow 2) (fun z ↦ pow_ne_zero _ (hRpos _))
  have hmove (z : E) : B z - A z = -r z + ε * V z := by dsimp [B]; ring
  have hin (z : E) : inwardTraceDirectional (1, 0) F (0, z) = -1 + Z z + ε * L z :=
    layerMoving_scaled_reciprocal_endpoint hε.ne' (hR.differentiable (by simp) _) (hRpos _)
      (q z) (Z z) (l z) (hR₀ z) (hR₁ z)
  let W := fun z ↦ (inwardTraceDirectional v₀ V z + r z * Z z) / ε
  have hW : ContDiff ℝ ∞ W :=
    ((contDiff_inwardTraceDirectional hV v₀).add (r.contDiff.mul hZ)).div_const _
  have hout (z : E) : inwardTraceDirectional v₀ (fun w ↦ B w - A w) z / ε =
      -r z * Z z + ε * W z := by
    rw [layerMoving_displacement_direction r hv₀ hV hmove]
    dsimp only [W]
    field_simp [hε.ne']
    ring
  have hwj := layerMovingOutgoingChange_direction_add_jets hε hε₁ r hv₀ hQ hs hQ₁ hrj hsj hKQ hQ₂
  have hWj : LayerMovingJetLE n p W
      (2 ^ n * (K * (2 ^ n * (K * (n.factorial * KQ * max 1 K ^ n)))) + 2 ^ n * (K * KS)) := by
    intro j hj
    have hh : W = ε⁻¹ • (fun z ↦ inwardTraceDirectional v₀ V z + r z * Z z) := by
      funext z
      simp only [W, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
    rw [hh, iteratedFDeriv_const_smul_apply
      (((contDiff_inwardTraceDirectional hV v₀).add (r.contDiff.mul hZ)).of_le
        (show (j : ℕ∞ω) ≤ ∞ by simp)).contDiffAt, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε)]
    exact (mul_le_mul_of_nonneg_left (hwj j hj) (inv_nonneg.mpr hε.le)).trans_eq
      (by rw [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul])
  have ht (v : E) (hv : r v = 0) (j : ℕ) (hj : j ≤ n) :
      ‖iteratedFDeriv ℝ j (inwardTraceDirectional v (fun z ↦ B z - A z)) p‖ ≤
        ε * KV * ‖v‖ := by
    rw [funext (layerMoving_displacement_direction r hv hV hmove)]
    change ‖iteratedFDeriv ℝ j (ε • inwardTraceDirectional v V) p‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply
      (((contDiff_inwardTraceDirectional hV v).of_le (show (j : ℕ∞ω) ≤ ∞ by simp)).contDiffAt),
      norm_smul, Real.norm_eq_abs, abs_of_pos hε, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hε.le
    exact (norm_layer_actual_directional_jet_le hV v).trans
      (mul_le_mul_of_nonneg_right (hVj _ (Nat.succ_le_succ hj)) (norm_nonneg _))
  have hD : LayerMovingJetLE (n + 1) p (fun z ↦ B z - A z) (max D KV) :=
    fun j hj ↦ (hDj j hj).trans (le_max_left _ _)
  have hv (v : E) (hv : r v = 0) (j : ℕ) (hj : j ≤ n) :
      ‖iteratedFDeriv ℝ j (inwardTraceDirectional v (fun z ↦ B z - A z)) p‖ ≤
        ε * max D KV * ‖v‖ :=
    (ht v hv j hj).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hε.le) (norm_nonneg _))
  exact layerMovingNegativeTilt_sub_endpoint_jets hε hε₁ J v₀ v₁ v₂ vᵣ hF hA hB
    hV hZ hL hW hmove hin hout hAj hBj hD (fun j hj ↦ hVj j (hj.trans (Nat.le_succ _)))
    hZj hLj hWj hM hF₂ (hv v₁ hv₁) (hv v₂ hv₂) (hv vᵣ hvᵣ)

end MovingEndpoint

end NLW
