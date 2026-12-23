module

public import NLW.Angular.LayerMovingDefect
public import NLW.Angular.OutgoingDifference
public import NLW.Angular.OutgoingFlatIdentification

import NLW.Angular.MeanDerivative
import NLW.Angular.LayerActualMotionJets
import NLW.Angular.SlowSecond
import Mathlib.Analysis.Calculus.Deriv.Prod
import NLW.Angular.WithinIntegration
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.InnerProductSpace.PiL2
import NLW.Angular.OutgoingReach
import NLW.Angular.SlowDerivative

/-! # Outgoing graph coefficients

The independent radial coordinate is (x=-s/ε), so its derivative is the
negative of the scaled graph-time derivative. The outgoing field on the
undisplaced graph supplies the temporal primitive defining the displacement.
-/

public section

open Set Filter
open scoped ContDiff Topology BigOperators

namespace NLW

noncomputable section

private theorem angularMean_phase_comp_eq_zero {f : ℝ → ℝ} (hf : Continuous f)
    (hp : Function.Periodic f (2 * Real.pi))
    (hm : (∫ u in (0 : ℝ)..2 * Real.pi, f u) = 0) (a : ℝ) {b : ℤ} (hb : b ≠ 0)
    (c : ℝ) :
    angularMean (fun θ => f (a * θ.1 + c + (b : ℝ) * θ.2)) = 0 := by
  have hi (z : ℝ) : (∫ t in (0 : ℝ)..2 * Real.pi, f (z + (b : ℝ) * t)) = 0 := by
    rw [intervalIntegral.integral_comp_add_mul f (Int.cast_ne_zero.mpr hb)]
    simp only [mul_zero, add_zero, ← zsmul_eq_mul]
    rw [hp.intervalIntegral_add_zsmul_eq b z (fun _ _ => hf.intervalIntegrable _ _)]
    have hh := hp.intervalIntegral_add_eq z 0
    rw [zero_add, hm] at hh
    rw [hh, zsmul_zero, smul_zero]
  simp only [angularMean, hi, intervalIntegral.integral_zero, zero_div]

private theorem outgoing_phase_affine (N Λ : ℕ) (ε r : ℝ) (i : AngularIndex N)
    (θ : ℝ × ℝ) :
    outgoingAngularPhase N Λ ε i r θ =
      ((angularLabel N i).1 : ℝ) * θ.1 +
      (angularOffset N i - (∫ t in (1 : ℝ)..r, outgoingAngularRoot N Λ i t) / ε) +
      ((angularLabel N i).2 : ℝ) * θ.2 := by
  unfold outgoingAngularPhase angularPhase
  ring

private theorem outgoing_q_torus {N Λ : ℕ} {lam : ℝ × ℝ → ℝ} {r : ℝ}
    (hN : 1 ≤ N) (hlam : ContDiff ℝ ∞ lam)
    (hr : ∀ i : AngularIndex N, ∀ y a,
      (r, y, a) ∈ outgoingIncidentRegion (angularTemporal N i) (angularWaveVector N Λ i)
        (incidentAmplitude N Λ lam)) (ε : ℝ) (y : ℝ × ℝ) :
    (∀ t, Function.Periodic (fun s => qOut N Λ lam ε r y (s, t)) (2 * Real.pi)) ∧
    (∀ s, Function.Periodic (fun t => qOut N Λ lam ε r y (s, t)) (2 * Real.pi)) ∧
    angularMean (qOut N Λ lam ε r y) = 0 := by
  let F (i : AngularIndex N) (a : ℝ) := outgoingIncidentWave (angularTemporal N i)
    (angularWaveVector N Λ i) (incidentAmplitude N Λ lam) (r, y, a)
  have hp (i : AngularIndex N) := outgoingIncidentWave_periodic_mean (hr i y 0)
  have hA : ContDiff ℝ ∞ (incidentAmplitude N (Λ : ℝ) lam) :=
    (contDiff_const.mul hlam).div_const _
  have hc (i : AngularIndex N) : Continuous (F i) := by
    apply continuous_iff_continuousAt.mpr
    intro a
    exact ((contDiffAt_outgoingIncidentWave (zero_lt_one.trans_le (angular_temporal_bounds hN i).1).ne'
      hA (hr i y a)).comp (f := fun z : ℝ => (r, y, z))
        a (by fun_prop)).continuousAt
  constructor
  · intro t s
    unfold qOut
    apply Finset.sum_congr rfl
    intro i _
    rw [outgoing_phase_affine, outgoing_phase_affine]
    refine Eq.trans ?_ (((hp i).1.zsmul (angularLabel N i).1) _)
    change F i _ = F i (_ + _)
    congr 1
    simp only [zsmul_eq_mul]
    ring
  constructor
  · intro s t
    unfold qOut
    apply Finset.sum_congr rfl
    intro i _
    rw [outgoing_phase_affine, outgoing_phase_affine]
    refine Eq.trans ?_ (((hp i).1.zsmul (angularLabel N i).2) _)
    change F i _ = F i (_ + _)
    congr 1
    simp only [zsmul_eq_mul]
    ring
  · change angularMean (fun θ => ∑ i, F i (outgoingAngularPhase N Λ ε i r θ)) = 0
    have hc' (i : AngularIndex N) : Continuous (fun θ => F i (outgoingAngularPhase N Λ ε i r θ)) :=
      (hc i).comp (show Continuous (outgoingAngularPhase N Λ ε i r) from by
        unfold outgoingAngularPhase
        exact (continuous_angularPhase _ _).sub continuous_const)
    rw [angularMean_sum _ (fun i _ => hc' i)]
    apply Finset.sum_eq_zero
    intro i _
    simp_rw [outgoing_phase_affine]
    exact angularMean_phase_comp_eq_zero (hc i) (hp i).1 (hp i).2 _
      (angular_label_snd_pos hN i).ne' _

/-- A smooth extension map equal to the identity on the backward half-line. -/
@[expose] def capOutgoingRadius (δ r : ℝ) : ℝ :=
  r - Real.smoothTransition ((r - 1) / δ) * (r - 1)

private theorem capOutgoingRadius_eq {δ r : ℝ} (hδ : 0 < δ) (hr : r ≤ 1) :
    capOutgoingRadius δ r = r := by
  simp [capOutgoingRadius, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) hδ.le)]

private theorem capOutgoingRadius_le {δ : ℝ} (hδ : 0 < δ) (r : ℝ) :
    capOutgoingRadius δ r ≤ 1 + δ := by
  rcases le_or_gt r 1 with hr | hr
  · rw [capOutgoingRadius_eq hδ hr]
    linarith only [hr, hδ]
  rcases le_or_gt r (1 + δ) with h | h
  · exact (sub_le_self _ (mul_nonneg (Real.smoothTransition.nonneg _) (sub_nonneg.mpr hr.le))).trans h
  · unfold capOutgoingRadius
    rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ hδ).2 (by linarith only [h]))]
    linarith only [hδ]

/-- The outgoing velocity profile on the undisplaced graph, smoothly extended
at the right endpoint for the Fourier primitive. On (s≥0) its physical
radius is (1-s), with (s=-εx). -/
@[expose] def outgoingGraphSource (N Λ : ℕ) (lam : ℝ × ℝ → ℝ) (δ ε : ℝ)
    (p : ProfilePoint × (ℝ × ℝ)) : ℝ :=
  qOut N Λ lam ε (capOutgoingRadius δ (1 + ε * p.1.1)) p.1.2 p.2

/-- The Fourier primitive of the actual outgoing profile, in the angular lattice
of the incident family. -/
@[expose] def outgoingGraphPrimitive (N Λ : ℕ) (lam : ℝ × ℝ → ℝ) (δ ε : ℝ) :
    ProfilePoint × (ℝ × ℝ) → ℝ :=
  layerMovingDefectPrimitive (10 * N) 1 (outgoingGraphSource N Λ lam δ ε)

/-- The uncorrected outgoing graph, including the stationary cubic height term. -/
@[expose] def outgoingGraphHeight (N Λ : ℕ) (lam : ℝ × ℝ → ℝ) (δ ε c₀ : ℝ)
    (H : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (p : ProfilePoint × (ℝ × ℝ)) : ℝ :=
  1 + ε * p.1.1 + ε ^ 2 *
    (outgoingGraphPrimitive N Λ lam δ ε p + c₀ + ε * H (p.1.2, p.2))

/-- The Fourier primitive has zero angular mean and its temporal derivative
is the actual outgoing velocity at the undisplaced radius. One right
extension works for every scale and admissible envelope. -/
theorem exists_outgoing_graph_primitive_spec {N Λ : ℕ} (hN : 2457600 ≤ N) (hΛ : 0 < Λ) :
    ∃ δ > (0 : ℝ), ∀ (lam : ℝ × ℝ → ℝ), ContDiff ℝ ∞ lam →
      (∀ y, lam y ∈ Icc (0 : ℝ) 1) → ∀ ε : ℝ,
      ContDiff ℝ ∞ (outgoingGraphPrimitive N Λ lam δ ε) ∧
      (∀ (x : ℝ) (y : ℝ × ℝ),
        angularMean (fun θ => outgoingGraphPrimitive N Λ lam δ ε ((x, y), θ)) = 0) ∧
      ∀ (x : ℝ) (y : ℝ × ℝ), 1 + ε * x ≤ 1 →
        ∀ θ, HasDerivAt (fun t : ℝ => outgoingGraphPrimitive N Λ lam δ ε
          ((x, y), θ + t • angularTime N)) (qOut N Λ lam ε (1 + ε * x) y θ) 0 := by
  obtain ⟨δ, hδ, hext⟩ := exists_qOut_right_extension hN hΛ
  have hN₁ : 1 ≤ N := by omega
  have hP : 0 < 10 * N := by omega
  refine ⟨δ, hδ, fun lam hlam hrange ε => ?_⟩
  obtain ⟨hm, hs⟩ := hext lam hlam hrange
  let e := outgoingGraphSource N Λ lam δ ε
  have he : ContDiff ℝ ∞ e := by
    rw [contDiff_iff_contDiffAt]
    intro p
    have hcap : ContDiff ℝ ∞ (capOutgoingRadius δ) := by
      unfold capOutgoingRadius
      exact (contDiff_id.sub (Real.smoothTransition.contDiff.comp
        ((contDiff_id.sub contDiff_const).div_const δ) |>.mul
          (contDiff_id.sub contDiff_const)))
    have hg : ContDiff ℝ ∞ (fun p : ProfilePoint × (ℝ × ℝ) =>
        (capOutgoingRadius δ (1 + ε * p.1.1), p.1.2, p.2)) :=
      (hcap.comp (by fun_prop)).prodMk (contDiff_fst.snd.prodMk contDiff_snd)
    change ContDiffAt ℝ ∞ ((fun z : OutgoingJetPoint => qOut N Λ lam ε z.1 z.2.1 z.2.2) ∘
      fun p : ProfilePoint × (ℝ × ℝ) => (capOutgoingRadius δ (1 + ε * p.1.1), p.1.2, p.2)) p
    exact (hs ε _ (capOutgoingRadius_le hδ _) _ _).comp p hg.contDiffAt
  have ht (z : ProfilePoint) := outgoing_q_torus
    (r := capOutgoingRadius δ (1 + ε * z.1)) hN₁ hlam
    (fun i => hm i _ (capOutgoingRadius_le hδ _)) ε z.2
  refine ⟨contDiff_layerMovingDefectPrimitive_of_periodic he (fun z => (ht z).1) (fun z => (ht z).2.1),
    fun x y => (layerMovingDefectPrimitive_spec hP 1 he
      (fun z => (ht z).1) (fun z => (ht z).2.1) (x, y)).1, fun x y hx θ => ?_⟩
  have h := layerMovingDefectPrimitive_spec hP 1 he
    (fun z => (ht z).1) (fun z => (ht z).2.1) (x, y)
  have htime : (1 / ((10 * N : ℕ) : ℝ), Real.sqrt 2 / ((10 * N : ℕ) : ℝ)) =
      angularTime N := by simp only [angularTime, Nat.cast_mul, Nat.cast_ofNat]
  have hm₀ : angularMean (qOut N Λ lam ε (1 + ε * x) y) = 0 := by
    simpa only [capOutgoingRadius_eq hδ hx] using (ht (x, y)).2.2
  simpa only [outgoingGraphPrimitive, htime, e, outgoingGraphSource, capOutgoingRadius_eq hδ hx,
    hm₀, sub_zero] using h.2 θ

/-- A shift of the scaled radius by `ε * H` is a shift of physical radius
by `ε² * H`. The formula integrates the physical radial derivative once,
with the other independent coordinates fixed. -/
theorem outgoing_radial_segment_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × E → ℝ} {ε a H : ℝ} (hε : ε ≠ 0) (p : E)
    (hF : ∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ F (a + t * (ε * H), p)) :
    F (a + ε * H, p) - F (a, p) = ε ^ 2 * (H * ∫ t in (0 : ℝ)..1,
      fderiv ℝ F (a + t * (ε * H), p) (1, 0) / ε) := by
  let path := fun t : ℝ => (a + t * (ε * H), p)
  have hpath (t : ℝ) : HasDerivAt path (ε * H, 0) t := by
    have h : HasDerivAt (fun u : ℝ => a + u * (ε * H)) (ε * H) t := by
      simpa only [one_mul] using (((hasDerivAt_id' t).mul_const (ε * H)).const_add a)
    exact h.prodMk (hasDerivAt_const t p)
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (F ∘ path) (ε ^ 2 * H * (fderiv ℝ F (path t) (1, 0) / ε)) t := by
    have h := ((hF t ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hpath t)
    rw [show ((ε * H, 0) : ℝ × E) = (ε * H) • ((1, 0) : ℝ × E) by simp,
      map_smul, smul_eq_mul] at h
    change HasDerivAt (F ∘ path) (ε * H * fderiv ℝ F (path t) (1, 0)) t at h
    have he (v : ℝ) : ε ^ 2 * H * (v / ε) = ε * H * v := by field_simp
    rwa [he]
  have hc : ContinuousOn (fun t => ε ^ 2 * H * (fderiv ℝ F (path t) (1, 0) / ε))
      (Icc (0 : ℝ) 1) := by
    intro t ht
    have hf := ((hF t ht).fderiv_right (m := (0 : ℕ∞ω)) (by simp)).clm_apply
      (contDiffAt_const (c := ((1, 0) : ℝ × E)))
    exact ((hf.continuousAt.comp' (f := path) (hpath t).continuousAt).div_const ε
      |>.const_mul (ε ^ 2 * H)).continuousWithinAt
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hd t (by simpa only [uIcc_of_le zero_le_one] using ht))
    (hc.intervalIntegrable_of_Icc zero_le_one)
  rw [intervalIntegral.integral_const_mul] at hi
  simpa only [Function.comp_apply, path, zero_mul, add_zero, one_mul, mul_assoc] using hi.symm

/-- The scaled jets of a unit-interval radial average are bounded by the
supremum of the corresponding jets of the integrand. The graph may vary
with all independent variables. -/
theorem norm_iteratedFDeriv_outgoing_segment_average_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E}
    (hU : IsOpen U) (hUc : Convex ℝ U) {F : E × ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ Icc (0 : ℝ) 1))
    {p : E} (hp : p ∈ U) (n : ℕ) {C : ℝ}
    (hC : ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ n (fun q => F (q, t)) p‖ ≤ C) :
    ‖iteratedFDeriv ℝ n (fun q => ∫ t in (0 : ℝ)..1, F (q, t)) p‖ ≤ C := by
  have he := iteratedFDerivWithin_unit_intervalIntegral (F := fun q t => F (q, t))
    hUc hU.uniqueDiffOn hF n hp
  simp only [iteratedFDerivWithin_of_isOpen n hU hp] at he
  rw [he]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1)
    (f := fun t => iteratedFDeriv ℝ n (fun q => F (q, t)) p) (fun t ht =>
      hC t (by simpa only [uIcc_of_le zero_le_one] using uIoc_subset_uIcc ht))
  simpa only [sub_zero, abs_one, mul_one] using hb

/-- The time coefficient on a displaced graph. The physical radial integral
supplies the velocity correction, while the graph's temporal derivative
supplies the same first-order profile as the undisplaced velocity. -/
theorem outgoing_time_coeff_of_radial_segment
    {ε s H U₀ U w q u b J : ℝ} {Y : ℝ × ℝ} (hε : ε ≠ 0)
    (h₀ : U₀ = 1 + ε * q + ε ^ 2 * u) (hshift : U - U₀ = ε ^ 2 * (H * J))
    (hU : U ≠ 0) (hw : U + w ≠ 0) :
    let r := u + H * J
    let a₁ := (q ^ 2 + ε * q * r - r) / U + b - H - planarNormSq Y / 4
    outgoingTimeCoeff ε (1 - s + ε ^ 2 * H) (U + w)
        (ε ^ 2 * q + ε ^ 3 * b) (ε ^ 2 * Y.1, ε ^ 2 * Y.2) =
      s + ε ^ 2 * a₁ - w / (U * (U + w)) := by
  intro r a₁
  have hR : U = 1 + ε * q + ε ^ 2 * r := by
    unfold r
    linear_combination hshift + h₀
  exact outgoing_time_coeff_decomposition hε hU hw rfl
    (outgoing_inverse_velocity_decomposition hU hR) rfl

/-- The principal physical radial derivative at a fixed outgoing section.
Each term differentiates a Burgers wave in its phase direction. -/
@[expose] def outgoingGraphRadialLead (N Λ : ℕ) (lam : ℝ × ℝ → ℝ) (ε r : ℝ)
    (y θ : ℝ × ℝ) : ℝ :=
  ∑ i : AngularIndex N, -(outgoingAngularRoot N Λ i r *
    deriv (fun t => outgoingIncidentWave (angularTemporal N i) (angularWaveVector N Λ i)
      (incidentAmplitude N Λ lam) (r, y, t)) (outgoingAngularPhase N Λ ε i r θ))

/-- The normal correction to the physical radial derivative. It contains
the fixed-phase radial derivative and the scaled derivative of the velocity
correction of the full two-adjustment potential. -/
@[expose] def outgoingGraphRadialCorrection (N P Λ : ℕ) (lam : ℝ × ℝ → ℝ)
    (c₁ c₂ : (ℝ × ℝ) → OutgoingLabel → ℂ) (ε : ℝ) (p : OutgoingJetPoint) : ℝ :=
  (∑ i : AngularIndex N, deriv (fun r => outgoingIncidentWave (angularTemporal N i)
    (angularWaveVector N Λ i) (incidentAmplitude N Λ lam)
      (r, p.2.1, outgoingAngularPhase N Λ ε i (1 + ε * p.1) p.2.2)) (1 + ε * p.1)) +
    outgoingFlatD outgoingFlatRadial (outgoingFlatVelocityCorrection N P Λ lam c₁ c₂ ε 1) p

/-- On any segment inside the outgoing branch the actual velocity shifts by
`ε²` times the normalized graph height and the integral of its physical
radial derivative. The integral uses the principal Burgers derivative and
its exact correction from the full potential. -/
theorem outgoing_scaled_velocity_at_displaced_radius
    {N P Λ : ℕ} {lam mean : ℝ × ℝ → ℝ}
    (hN : 2457600 ≤ N) (hP : 0 < P) (hΛ : 4 ≤ Λ)
    (hlam : ContDiff ℝ ∞ lam) (hrange : ∀ x, lam x ∈ Icc (0 : ℝ) 1)
    (hmean : ContDiff ℝ ∞ mean)
    {c : Bool → (ℝ × ℝ) → OutgoingLabel → ℂ}
    (hc : ∀ a m, ContDiff ℝ ∞ (fun y => c a y m))
    {M : ℕ → ℕ → OutgoingLabel → ℝ} (hM : ∀ j d, Summable (M j d))
    (hM₀ : ∀ j d m, 0 ≤ M j d m)
    (hb : ∀ a j d m y, (1 + quadHeight m.val) ^ d *
      ‖iteratedFDeriv ℝ j (fun z => c a z m) y‖ ≤ M j d m)
    {ε x H : ℝ} (hε : ε ≠ 0) (hε₁ : |ε| ≤ 1)
    (hx : 1 + ε * x < 1) (hB : 1 + ε * (x + ε * H) < 1) (y θ : ℝ × ℝ) :
    let G := outgoingScaledPotential N P Λ lam mean (c false) (c true) ε 1
    let R := fun p => (2 / ε) * outgoingFlatD outgoingFlatRadial G p
    let path := fun t : ℝ => (x + t * (ε * H), y, θ)
    let J := ∫ t in (0 : ℝ)..1,
      outgoingGraphRadialLead N Λ lam ε (1 + ε * (path t).1) y θ +
        ε * outgoingGraphRadialCorrection N P Λ lam (c false) (c true) ε (path t)
    R (path 1) = 1 + ε * qOut N Λ lam ε (1 + ε * x) y θ + ε ^ 2 *
      (outgoingFlatVelocityCorrection N P Λ lam (c false) (c true) ε 1 (x, y, θ) + H * J) := by
  intro G R path J
  have hup (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : path t ∈ outgoingJetDomain ε 1 := by
    change 1 + ε * (x + t * (ε * H)) < 1
    have hle : (1 - t) * (1 + ε * x) + t * (1 + ε * (x + ε * H)) < 1 := by
      rcases ht.1.eq_or_lt with he | he
      · rw [← he, sub_zero, one_mul, zero_mul, add_zero]
        exact hx
      · have h₁ := mul_le_mul_of_nonneg_left hx.le (sub_nonneg.mpr ht.2)
        have h₂ := mul_lt_mul_of_pos_left hB he
        linarith only [h₁, h₂]
    linarith only [hle]
  have hG := contDiffOn_outgoing_scaled_potential hN hP hΛ hlam hrange hmean
    hc hM hM₀ hb hε hε₁ 1
  have hD := hG.fderiv_of_isOpen (m := ∞) (isOpen_outgoingJetDomain ε 1) (by simp)
  have hR : ContDiffOn ℝ ∞ R (outgoingJetDomain ε 1) :=
    contDiffOn_const.mul (hD.clm_apply contDiffOn_const)
  have hzero : (x, y, θ) ∈ outgoingJetDomain ε 1 := hx
  have hbase := outgoing_scaled_potential_velocity hN hP hΛ hlam hrange hmean hc hM hM₀
    hb hε hε₁ hzero
  have hshift := outgoing_radial_segment_eq hε (a := x) (H := H) (y, θ)
    (F := R) (fun t ht => hR.contDiffAt ((isOpen_outgoingJetDomain ε 1).mem_nhds (hup t ht)))
  have hJ : (∫ t in (0 : ℝ)..1, fderiv ℝ R (path t) (1, 0) / ε) = J := by
    apply intervalIntegral.integral_congr
    intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
    exact outgoing_scaled_potential_velocity_radial hN hP hΛ hlam hrange hmean hc hM hM₀
      hb hε hε₁ (hup t ht')
  change R (x + ε * H, y, θ) - R (x, y, θ) =
    ε ^ 2 * (H * ∫ t in (0 : ℝ)..1, fderiv ℝ R (path t) (1, 0) / ε) at hshift
  rw [hJ] at hshift
  change R (x, y, θ) = _ at hbase
  simp only [path, one_mul]
  linear_combination hshift + hbase


/-- The graph's temporal derivative has the same first-order profile that
appears in the velocity expansion. Only the stationary cubic height
contributes to the cubic remainder in this derivative. -/
theorem hasDerivAt_outgoing_graph_height_time
    {N Λ : ℕ} {lam : ℝ × ℝ → ℝ} {δ ε c₀ x : ℝ} (y θ : ℝ × ℝ)
    {H : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    (hH : DifferentiableAt ℝ H (y, θ))
    (hQ : HasDerivAt (fun t : ℝ => outgoingGraphPrimitive N Λ lam δ ε
      ((x, y), θ + t • angularTime N)) (qOut N Λ lam ε (1 + ε * x) y θ) 0) :
    HasDerivAt (fun t : ℝ => outgoingGraphHeight N Λ lam δ ε c₀ H
      ((x, y), θ + t • angularTime N))
      (ε ^ 2 * qOut N Λ lam ε (1 + ε * x) y θ +
        ε ^ 3 * fderiv ℝ H (y, θ) (0, angularTime N)) 0 := by
  have hpath : HasDerivAt (fun t : ℝ => (y, θ + t • angularTime N))
      (0, angularTime N) 0 := by
    have h : HasDerivAt (fun t : ℝ => θ + t • angularTime N) (angularTime N) 0 := by
      simpa only [one_smul] using (((hasDerivAt_id' (0 : ℝ)).smul_const
        (angularTime N)).const_add θ)
    exact HasDerivAt.prodMk (hasDerivAt_const 0 y) h
  have hh := hH.hasFDerivAt.comp_hasDerivAt_of_eq 0 hpath (by simp)
  have h := (((hQ.add_const c₀).add (hh.const_mul ε)).const_mul (ε ^ 2)).const_add (1 + ε * x)
  convert h using 1
  · rfl
  · ring

/-- The leading reaction is the radial Burgers derivative minus one quarter
of the torus Laplacian of the graph primitive. The exact remainder has one
explicit power of the scale. -/
theorem outgoing_reaction_background_expansion
    {ε d₁ L R z k q u v : ℝ} (hε : ε ≠ 0)
    (hR : R = 1 + ε * q + ε ^ 2 * u) (hR₀ : R ≠ 0) :
    outgoingReaction ε (1 + ε * d₁) (ε ^ 2 * (L + ε * k)) R R (z + ε * v) =
      z - L / 4 + ε *
        (d₁ * (z - L / 4) + (1 + ε * d₁) *
          (v / R ^ 2 - z * ((q + ε * u) * (R + 1)) / R ^ 2 - k / 4)) := by
  have hi : R ^ 2 - 1 = ε * ((q + ε * u) * (R + 1)) := by rw [hR]; ring
  unfold outgoingReaction
  field_simp
  linear_combination -4 * (ε * d₁ + 1) * z * hi

/-- The leading transport retains the fast graph speed and the angular
gradient. The slow part is supplied by the same normalized lifted gradient. -/
theorem outgoing_transport_background_expansion
    {ε d₁ D : ℝ} (hε : ε ≠ 0) (K S w : ℝ × ℝ) :
    let Y := K + ε • S
    (1 + ε * d₁) * (D / ε - planarDot (ε ^ 2 * Y.1, ε ^ 2 * Y.2) w / (2 * ε ^ 2)) =
      D / ε + (d₁ * D - planarDot K w / 2) -
        ε * (d₁ * planarDot K w + (1 + ε * d₁) * planarDot S w) / 2 := by
  intro Y
  rw [outgoing_transport_decomposition _ w hε]
  simp only [Y, planarDot, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  ring

/-- Both fixed-angle derivatives in a torus Laplacian have zero mean. -/
theorem angularMean_outgoing_torus_laplacian {Q : ℝ × ℝ → ℝ}
    (hQ : ContDiff ℝ 2 Q) (hp₁ : Function.Periodic Q (2 * Real.pi, 0))
    (hp₂ : Function.Periodic Q (0, 2 * Real.pi)) (v w : ℝ × ℝ) :
    angularMean (fun θ => graphSecond Q θ v + graphSecond Q θ w) = 0 := by
  have hs (u : ℝ × ℝ) : ContDiff ℝ 1 (fun θ => fderiv ℝ Q θ u) :=
    (hQ.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
  have hz (u : ℝ × ℝ) : angularMean (fun θ => graphSecond Q θ u) = 0 :=
    angularMean_fderiv_eq_zero (hs u)
      (fun x y => by simpa only [Prod.mk_add_mk, add_zero] using
        periodic_fderiv_apply hp₁ u (x, y))
      (fun x y => by simpa only [Prod.mk_add_mk, add_zero] using
        periodic_fderiv_apply hp₂ u (x, y)) u
  rw [angularMean_add (f := fun θ => graphSecond Q θ v) (g := fun θ => graphSecond Q θ w)
    (((hs v).continuous_fderiv one_ne_zero).clm_apply continuous_const)
    (((hs w).continuous_fderiv one_ne_zero).clm_apply continuous_const), hz, hz, add_zero]

/-- The leading radial term is an angular derivative sum and integrates to
zero on every undisplaced outgoing section. -/
theorem angularMean_outgoing_graph_radial_lead
    {N Λ : ℕ} {lam : ℝ × ℝ → ℝ} (hN : 2457600 ≤ N) (hΛ : 0 < Λ)
    (hlam : ContDiff ℝ ∞ lam) (hrange : ∀ y, lam y ∈ Icc (0 : ℝ) 1)
    {r : ℝ} (hr : r ≤ 1) (ε : ℝ) (y : ℝ × ℝ) :
    angularMean (outgoingGraphRadialLead N Λ lam ε r y) = 0 := by
  let g (i : AngularIndex N) (t : ℝ) := outgoingIncidentWave (angularTemporal N i)
    (angularWaveVector N Λ i) (incidentAmplitude N Λ lam) (r, y, t)
  let f (i : AngularIndex N) := fun θ => g i (outgoingAngularPhase N Λ ε i r θ)
  have hN₁ : 1 ≤ N := by omega
  have hA : ContDiff ℝ ∞ (incidentAmplitude N (Λ : ℝ) lam) :=
    (contDiff_const.mul hlam).div_const _
  have hn (i : AngularIndex N) : 0 < angularTemporal N i :=
    zero_lt_one.trans_le (angular_temporal_bounds hN₁ i).1
  have hm (i : AngularIndex N) (t : ℝ) :=
    (outgoingAngularWave_backward hN (Nat.cast_pos.mpr hΛ) hrange i hr y t).1
  have hg (i : AngularIndex N) : ContDiff ℝ ∞ (g i) := by
    rw [contDiff_iff_contDiffAt]
    intro t
    exact (contDiffAt_outgoingIncidentWave (hn i).ne' hA (hm i t)).comp
      (f := fun z : ℝ => (r, y, z)) t (by fun_prop)
  have hphase (i : AngularIndex N) :
      outgoingAngularPhase N Λ ε i r = angularPhase (angularLabel N i)
        (angularOffset N i - (∫ t in (1 : ℝ)..r, outgoingAngularRoot N Λ i t) / ε) := by
    funext θ
    simp only [outgoingAngularPhase, angularPhase]
    ring
  have hf (i : AngularIndex N) : ContDiff ℝ ∞ (f i) :=
    (hg i).comp (by rw [hphase]; exact contDiff_angularPhase _ _)
  have hper (i : AngularIndex N) := (outgoingIncidentWave_periodic_mean (hm i 0)).1
  have hp₁ (i : AngularIndex N) (a b : ℝ) : f i (a + 2 * Real.pi, b) = f i (a, b) := by
    dsimp only [f]
    rw [hphase]
    refine Eq.trans ?_ (((hper i).zsmul (angularLabel N i).1) _)
    change g i _ = g i (_ + _)
    congr 1
    simp only [angularPhase, zsmul_eq_mul]
    ring
  have hp₂ (i : AngularIndex N) (a b : ℝ) : f i (a, b + 2 * Real.pi) = f i (a, b) := by
    dsimp only [f]
    rw [hphase]
    refine Eq.trans ?_ (((hper i).zsmul (angularLabel N i).2) _)
    change g i _ = g i (_ + _)
    congr 1
    simp only [angularPhase, zsmul_eq_mul]
    ring
  have hd (i : AngularIndex N) (θ : ℝ × ℝ) :
      fderiv ℝ (f i) θ (angularTime N) =
        deriv (g i) (outgoingAngularPhase N Λ ε i r θ) * angularTemporal N i := by
    let φ := outgoingAngularPhase N Λ ε i r
    have hφ : DifferentiableAt ℝ φ θ := by
      unfold φ
      rw [hphase]
      exact (contDiff_angularPhase _ _).differentiable (by simp) θ
    have h := ((hg i).differentiable (by simp) (φ θ)).hasDerivAt.comp_hasFDerivAt θ hφ.hasFDerivAt
    have hφ' : fderiv ℝ φ θ (angularTime N) = angularTemporal N i := by
      unfold φ
      rw [hphase, fderiv_angularPhase_apply, angular_label_pair_time]
    change fderiv ℝ (g i ∘ φ) θ (angularTime N) = _
    rw [h.fderiv]
    change deriv (g i) (φ θ) * fderiv ℝ φ θ (angularTime N) = _
    rw [hφ']
  let L := fun (i : AngularIndex N) θ =>
    (-(outgoingAngularRoot N Λ i r) / angularTemporal N i) *
      fderiv ℝ (f i) θ (angularTime N)
  have hL (i : AngularIndex N) : Continuous (L i) :=
    continuous_const.mul (((hf i).continuous_fderiv (by simp)).clm_apply continuous_const)
  have he : outgoingGraphRadialLead N Λ lam ε r y = fun θ => ∑ i, L i θ := by
    funext θ
    unfold outgoingGraphRadialLead
    apply Finset.sum_congr rfl
    intro i _
    simp only [L, hd]
    change -(outgoingAngularRoot N Λ i r * deriv (g i) (outgoingAngularPhase N Λ ε i r θ)) = _
    field_simp [(hn i).ne']
  rw [he, angularMean_sum _ (fun i _ => hL i)]
  apply Finset.sum_eq_zero
  intro i _
  unfold L
  rw [angularMean_const_mul,
    angularMean_fderiv_eq_zero ((hf i).of_le (by simp)) (hp₁ i) (hp₂ i), mul_zero]

/-- The reconstructed graph primitive has both lifted torus periods. -/
theorem periodic_outgoing_graph_primitive (N Λ : ℕ) (lam : ℝ × ℝ → ℝ)
    (δ ε : ℝ) (z : ProfilePoint) :
    Function.Periodic (fun θ => outgoingGraphPrimitive N Λ lam δ ε (z, θ)) (2 * Real.pi, 0) ∧
    Function.Periodic (fun θ => outgoingGraphPrimitive N Λ lam δ ε (z, θ)) (0, 2 * Real.pi) := by
  constructor
  · rintro ⟨a, b⟩
    simp only [outgoingGraphPrimitive, layerMovingDefectPrimitive, inwardTemporalCorrector,
      layerFastInverse, latticeReconstruct, latticeSeries, Prod.mk_add_mk, add_zero]
    congr 1
    apply tsum_congr
    intro m
    rw [show latticeChar 1 (a + 2 * Real.pi, b) 0 m = latticeChar 1 (a, b) 0 m from
      lattice_char_periodic_fst 1 b 0 m a]
  · rintro ⟨a, b⟩
    simp only [outgoingGraphPrimitive, layerMovingDefectPrimitive, inwardTemporalCorrector,
      layerFastInverse, latticeReconstruct, latticeSeries, Prod.mk_add_mk, add_zero]
    congr 1
    apply tsum_congr
    intro m
    rw [show latticeChar 1 (a, b + 2 * Real.pi) 0 m = latticeChar 1 (a, b) 0 m from
      lattice_char_periodic_snd 1 a 0 m b]

private theorem const_of_irrational_periods {f : ℝ → ℝ} (hf : Continuous f) {T : ℝ}
    (hT : 0 < T) (hp : Function.Periodic f T)
    (hq : Function.Periodic f (Real.sqrt 2 * T)) (t : ℝ) : f t = f 0 := by
  let S : AddSubgroup ℝ :=
    { carrier := {z | Function.Periodic f z}
      zero_mem' := fun t => by rw [add_zero]
      add_mem' := fun ha hb t => by rw [← add_assoc, hb, ha]
      neg_mem' := fun ha => Function.Periodic.neg ha }
  have hclosed : IsClosed (S : Set ℝ) := by
    have he : (S : Set ℝ) = ⋂ t : ℝ, {p | f (t + p) = f t} := by
      ext p
      change (∀ t : ℝ, f (t + p) = f t) ↔ p ∈ ⋂ t : ℝ, {p | f (t + p) = f t}
      simp only [mem_iInter, mem_ofPred_eq]
    rw [he]
    exact isClosed_iInter fun t => isClosed_eq (hf.comp (continuous_const.add continuous_id))
      continuous_const
  have hbot : S ≠ ⊥ := fun h => hT.ne' (by
    have hp' : T ∈ S := hp
    rwa [h, AddSubgroup.mem_bot] at hp')
  have hd : Dense (S : Set ℝ) := by
    apply S.dense_of_no_min hbot
    rintro ⟨a, ha⟩
    have haS : a ∈ S := ha.1.1
    have ha₀ : 0 < a := ha.1.2
    have hm (x : ℝ) (hx : x ∈ S) : ∃ n : ℤ, (n : ℝ) * a = x := by
      let n := ⌊x / a⌋
      refine ⟨n, ?_⟩
      have hlow := (le_div_iff₀ ha₀).mp (Int.floor_le (x / a))
      have hhigh := (div_lt_iff₀ ha₀).mp (Int.lt_floor_add_one (x / a))
      change (n : ℝ) * a ≤ x at hlow
      change x < ((n : ℝ) + 1) * a at hhigh
      have hs : x - (n : ℝ) * a ∈ S := S.sub_mem hx (by
        simpa only [zsmul_eq_mul] using S.zsmul_mem haS n)
      by_contra hn
      have hpos : 0 < x - (n : ℝ) * a := sub_pos.mpr (lt_of_le_of_ne hlow hn)
      have hh : a ≤ x - (n : ℝ) * a := ha.2 ⟨hs, hpos⟩
      linarith only [hhigh, hh]
    obtain ⟨n, hn⟩ := hm T hp
    obtain ⟨m, hm⟩ := hm (Real.sqrt 2 * T) hq
    have hn₀ : (n : ℝ) ≠ 0 := fun hz => hT.ne' (by simpa only [hz, zero_mul] using hn.symm)
    apply irrational_sqrt_two.ne_rational m n
    apply (eq_div_iff hn₀).2
    apply mul_right_cancel₀ ha₀.ne'
    rw [mul_assoc, hn, hm]
  have ht : t ∈ (S : Set ℝ) := by
    simpa only [hclosed.closure_eq] using hd t
  simpa only [zero_add] using (show Function.Periodic f t from ht) 0

/-- A continuous torus function with zero derivative along the incoming
lattice time direction is constant. The irrational slope rules out any
nonconstant function with both periods. -/
theorem outgoing_eq_const_of_time_deriv_eq_zero {N : ℕ} (hN : 0 < N)
    {f : ℝ × ℝ → ℝ} (hf : Continuous f)
    (hp : Function.Periodic f (2 * Real.pi, 0))
    (hq : Function.Periodic f (0, 2 * Real.pi))
    (hd : ∀ θ, HasDerivAt (fun t : ℝ => f (θ + t • angularTime N)) 0 0) (θ : ℝ × ℝ) :
    f θ = f 0 := by
  have hscale : (10 * (N : ℝ)) ≠ 0 := mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hN.ne')
  have hline (θ : ℝ × ℝ) (t : ℝ) : f (θ + t • angularTime N) = f θ := by
    have he (u : ℝ) : HasDerivAt (fun v : ℝ => f (θ + v • angularTime N)) 0 u := by
      have h := (hd (θ + u • angularTime N)).comp_of_eq u
        ((hasDerivAt_id' u).sub_const u) (sub_self u).symm
      have heq : (fun v : ℝ => f ((θ + u • angularTime N) + (v - u) • angularTime N)) =
          fun v => f (θ + v • angularTime N) := by
        funext v
        rw [add_assoc, ← add_smul, add_sub_cancel]
      simpa only [Function.comp_def, heq, zero_mul] using h
    simpa only [zero_smul, add_zero] using
      is_const_of_deriv_eq_zero (fun u => (he u).differentiableAt) (fun u => (he u).deriv) t 0
  have hslide (a b : ℝ) : f (a, b) = f (0, b - Real.sqrt 2 * a) := by
    have h := hline (0, b - Real.sqrt 2 * a) (a * (10 * (N : ℝ)))
    have he : (0, b - Real.sqrt 2 * a) +
        (a * (10 * (N : ℝ))) • angularTime N = (a, b) := by
      apply Prod.ext
      · simp only [angularTime, Prod.fst_add, Prod.smul_fst, smul_eq_mul, zero_add]
        field_simp
      · simp only [angularTime, Prod.snd_add, Prod.smul_snd, smul_eq_mul]
        field_simp
        ring
    rwa [he] at h
  have hq' : Function.Periodic (fun t => f (0, t)) (2 * Real.pi) := fun t => by
    simpa only [Prod.mk_add_mk, zero_add] using hq (0, t)
  have hp' : Function.Periodic (fun t => f (0, t)) (Real.sqrt 2 * (2 * Real.pi)) := by
    intro t
    have h := hp (0, t + Real.sqrt 2 * (2 * Real.pi))
    simp only [Prod.mk_add_mk, zero_add, add_zero] at h
    rw [hslide (2 * Real.pi), add_sub_cancel_right] at h
    exact h.symm
  exact (hslide θ.1 θ.2).trans (const_of_irrational_periods
    (hf.comp (continuous_const.prodMk continuous_id)) Real.two_pi_pos hq' hp' _)

/-- The angular derivative of the graph primitive is the sum of the actual
outgoing waves with each spatial frequency divided by its temporal frequency. -/
theorem outgoing_graph_primitive_spatial_derivative
    {N Λ : ℕ} {lam : ℝ × ℝ → ℝ} (hN : 2457600 ≤ N) (hΛ : 0 < Λ)
    (hlam : ContDiff ℝ ∞ lam) (hrange : ∀ y, lam y ∈ Icc (0 : ℝ) 1)
    {δ ε x : ℝ} (hx : 1 + ε * x ≤ 1) (y : ℝ × ℝ)
    (hQ : ∀ θ, HasDerivAt (fun t : ℝ => outgoingGraphPrimitive N Λ lam δ ε
      ((x, y), θ + t • angularTime N)) (qOut N Λ lam ε (1 + ε * x) y θ) 0)
    (hQc : Continuous (fun θ => outgoingGraphPrimitive N Λ lam δ ε ((x, y), θ)))
    (θ w : ℝ × ℝ) :
    fderiv ℝ (fun α => outgoingGraphPrimitive N Λ lam δ ε ((x, y), α)) θ w =
      ∑ i : AngularIndex N,
        ((((angularLabel N i).1 : ℝ) * w.1 + ((angularLabel N i).2 : ℝ) * w.2) /
          angularTemporal N i) *
        outgoingIncidentWave (angularTemporal N i) (angularWaveVector N Λ i)
          (incidentAmplitude N Λ lam) (1 + ε * x, y, outgoingAngularPhase N Λ ε i (1 + ε * x) θ) := by
  let r := 1 + ε * x
  let Q := fun θ => outgoingGraphPrimitive N Λ lam δ ε ((x, y), θ)
  let φ (i : AngularIndex N) := outgoingAngularPhase N Λ ε i r
  let g (i : AngularIndex N) (t : ℝ) := outgoingAngularPrimitive N Λ lam i (r, y, t)
  let F := fun θ => layerActualOutgoingPrimitive N Λ lam ε ((x, y), θ)
  let k (i : AngularIndex N) := -2 * outgoingAngularRoot N Λ i r / angularTemporal N i
  have hN₁ : 1 ≤ N := by omega
  have hΛR : (0 : ℝ) < Λ := Nat.cast_pos.mpr hΛ
  have hA : ContDiff ℝ ∞ (incidentAmplitude N (Λ : ℝ) lam) :=
    (contDiff_const.mul hlam).div_const _
  have hn (i : AngularIndex N) : 0 < angularTemporal N i :=
    zero_lt_one.trans_le (angular_temporal_bounds hN₁ i).1
  have hφ (i : AngularIndex N) : φ i =
      angularPhase (angularLabel N i)
        (angularOffset N i - (∫ t in (1 : ℝ)..r, outgoingAngularRoot N Λ i t) / ε) := by
    funext θ
    simp only [φ, outgoingAngularPhase, angularPhase]
    ring
  have hg (i : AngularIndex N) (t : ℝ) : DifferentiableAt ℝ (g i) t :=
    ((contDiffAt_outgoingAngularPrimitive hN hΛR hlam hrange i hx).comp
      (f := fun u : ℝ => (r, y, u)) t (by fun_prop)).differentiableAt (by simp)
  have hgper (i : AngularIndex N) : Function.Periodic (g i) (2 * Real.pi) :=
    periodic_outgoingIncidentPrimitive (hn i).ne' hA
      (mem_outgoingPrimitiveRegion_of_angular hN hΛR hrange i (y := y) (θ := 0) hx)
  have hf (i : AngularIndex N) (θ : ℝ × ℝ) : DifferentiableAt ℝ (g i ∘ φ i) θ := by
    refine (hg i (φ i θ)).comp θ ?_
    rw [hφ]
    exact (contDiff_angularPhase _ _).differentiable (by simp) θ
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun θ => by
    change ContinuousAt (fun θ => ∑ i, k i * (g i ∘ φ i) θ) θ
    exact (DifferentiableAt.fun_sum (fun i _ => (hf i θ).const_mul (k i))).continuousAt
  have hp₁ : Function.Periodic F (2 * Real.pi, 0) := by
    rintro ⟨a, b⟩
    change (∑ i, k i * g i (φ i (a + 2 * Real.pi, b + 0))) = ∑ i, k i * g i (φ i (a, b))
    apply Finset.sum_congr rfl
    intro i _
    rw [add_zero, hφ]
    congr 1
    refine Eq.trans ?_ (((hgper i).zsmul (angularLabel N i).1) _)
    congr 1
    simp only [angularPhase, zsmul_eq_mul]
    ring
  have hp₂ : Function.Periodic F (0, 2 * Real.pi) := by
    rintro ⟨a, b⟩
    change (∑ i, k i * g i (φ i (a + 0, b + 2 * Real.pi))) = ∑ i, k i * g i (φ i (a, b))
    apply Finset.sum_congr rfl
    intro i _
    rw [add_zero, hφ]
    congr 1
    refine Eq.trans ?_ (((hgper i).zsmul (angularLabel N i).2) _)
    congr 1
    simp only [angularPhase, zsmul_eq_mul]
    ring
  have hQp := periodic_outgoing_graph_primitive N Λ lam δ ε (x, y)
  have hconst : (fun θ => Q θ - F θ) = fun _ => Q 0 - F 0 := by
    funext α
    apply outgoing_eq_const_of_time_deriv_eq_zero (N := N) (by omega)
      (hQc.sub hF) (hQp.1.sub hp₁) (hQp.2.sub hp₂) _ α
    intro θ
    have h := (hQ θ).fun_sub (hasDerivAt_layerActualOutgoingPrimitive_time hN hΛ hlam hrange
      ε x hx y θ)
    change HasDerivAt (fun t : ℝ => Q (θ + t • angularTime N) - F (θ + t • angularTime N)) 0 0
    simpa only [layerActualOutgoing, sub_self, Pi.sub_apply, Q, F] using h
  have he : Q = fun α => (Q 0 - F 0) + F α := by
    funext α
    linarith only [congrFun hconst α]
  change fderiv ℝ Q θ w = _
  rw [he, fderiv_const_add]
  change (fderiv ℝ (fun α => ∑ i, k i * (g i ∘ φ i) α) θ) w = _
  rw [fderiv_fun_sum (fun i _ => (hf i θ).const_mul (k i))]
  rw [show (∑ i, fderiv ℝ (fun α => k i * (g i ∘ φ i) α) θ) w =
      ∑ i, fderiv ℝ (fun α => k i * (g i ∘ φ i) α) θ w from
    map_sum (ContinuousLinearMap.apply ℝ ℝ w) _ _]
  apply Finset.sum_congr rfl
  intro i _
  have hf' : DifferentiableAt ℝ (φ i) θ := by
    rw [hφ]
    exact (contDiff_angularPhase _ _).differentiable (by simp) θ
  have hd := (hg i (φ i θ)).hasDerivAt.comp_hasFDerivAt θ hf'.hasFDerivAt
  have hd' := (hd.const_mul (k i)).fderiv
  have hder := congrArg (fun A : (ℝ × ℝ) →L[ℝ] ℝ => A w) hd'
  change fderiv ℝ (fun α => k i * (g i ∘ φ i) α) θ w = _ at hder
  rw [hder]
  change k i * (deriv (g i) (φ i θ) * fderiv ℝ (φ i) θ w) = _
  have hp : fderiv ℝ (φ i) θ w =
      ((angularLabel N i).1 : ℝ) * w.1 + ((angularLabel N i).2 : ℝ) * w.2 := by
    rw [hφ, fderiv_angularPhase_apply]
  rw [hp]
  have hw := mul_deriv_outgoingAngularPrimitive hN hΛR hlam hrange i
    (y := y) (θ := φ i θ) hx
  change (-2 * outgoingAngularRoot N Λ i r) * deriv (g i) (φ i θ) =
    outgoingIncidentWave (angularTemporal N i) (angularWaveVector N Λ i)
      (incidentAmplitude N Λ lam) (r, y, φ i θ) at hw
  rw [← hw]
  unfold k
  ring

/-- Each angular gradient component has a numerical bound proportional to
`1 / Λ`. The bound is uniform in the number of incident directions and in
the envelope. -/
theorem abs_outgoing_graph_primitive_spatial_derivative_le
    {N Λ : ℕ} {lam : ℝ × ℝ → ℝ} (hN : 2457600 ≤ N) (hΛ : 0 < Λ)
    (hlam : ContDiff ℝ ∞ lam) (hrange : ∀ y, lam y ∈ Icc (0 : ℝ) 1)
    {δ ε x : ℝ} (hx : 1 + ε * x ≤ 1) (y : ℝ × ℝ)
    (hQ : ∀ θ, HasDerivAt (fun t : ℝ => outgoingGraphPrimitive N Λ lam δ ε
      ((x, y), θ + t • angularTime N)) (qOut N Λ lam ε (1 + ε * x) y θ) 0)
    (hQc : Continuous (fun θ => outgoingGraphPrimitive N Λ lam δ ε ((x, y), θ)))
    (θ w : ℝ × ℝ)
    (hw : w = angularX N Λ ∨ w = angularY N Λ) :
    |fderiv ℝ (fun α => outgoingGraphPrimitive N Λ lam δ ε ((x, y), α)) θ w| ≤
      14745600 / (Λ : ℝ) := by
  rw [outgoing_graph_primitive_spatial_derivative hN hΛ hlam hrange hx y hQ hQc θ w]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hN₁ : 1 ≤ N := by omega
  have hN₀ : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hΛ₀ : (0 : ℝ) < Λ := Nat.cast_pos.mpr hΛ
  let K := 737280 / ((Λ : ℝ) ^ 2 * (N : ℝ))
  have hk : 0 ≤ K := by unfold K; positivity
  have hv (i : AngularIndex N) :
      |((angularLabel N i).1 : ℝ) * w.1 + ((angularLabel N i).2 : ℝ) * w.2| ≤ 5 * Λ := by
    have hz := (angular_vector_bounds hN₁ i).2.2
    have h₁ : |(angularVector N i).1| ≤ 5 := by
      rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num), sq_abs]
      unfold planarNormSq at hz
      nlinarith only [hz, sq_nonneg (angularVector N i).2]
    have h₂ : |(angularVector N i).2| ≤ 5 := by
      rw [← sq_le_sq₀ (abs_nonneg _) (by norm_num), sq_abs]
      unfold planarNormSq at hz
      nlinarith only [hz, sq_nonneg (angularVector N i).1]
    rcases hw with rfl | rfl
    · rw [angular_label_pair_x]
      change |(Λ : ℝ) * (angularVector N i).1| ≤ _
      rw [abs_mul, abs_of_pos hΛ₀, mul_comm (5 : ℝ)]
      exact mul_le_mul_of_nonneg_left h₁ hΛ₀.le
    · rw [angular_label_pair_y]
      change |(Λ : ℝ) * (angularVector N i).2| ≤ _
      rw [abs_mul, abs_of_pos hΛ₀, mul_comm (5 : ℝ)]
      exact mul_le_mul_of_nonneg_left h₂ hΛ₀.le
  calc
    _ ≤ ∑ _ : AngularIndex N, (5 * (Λ : ℝ)) * K := by
      apply Finset.sum_le_sum
      intro i _
      have hn := (angular_temporal_bounds hN₁ i).1
      rw [abs_mul, abs_div, abs_of_pos (zero_lt_one.trans_le hn)]
      refine mul_le_mul ((div_le_self (abs_nonneg _) hn).trans (hv i)) ?_ (abs_nonneg _) (by positivity)
      have hK : 0 < planarNormSq (angularWaveVector N Λ i) := by
        have hp := (div_pos (pow_pos hΛ₀ 2) (by norm_num : (0 : ℝ) < 32)).trans_le
          (angular_radial_bounds hN₁ (Λ : ℝ) i).1
        exact (div_pos_iff_of_pos_right (mul_pos (by norm_num) (zero_lt_one.trans_le hn))).mp hp
      have hA (z : ℝ × ℝ) : |incidentAmplitude N Λ lam z| ≤ 245760 / ((Λ : ℝ) ^ 2 * N) := by
        rw [incidentAmplitude, abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 245760),
          abs_of_nonneg (hrange z).1, abs_of_pos (mul_pos (pow_pos hΛ₀ 2) hN₀)]
        exact div_le_div_of_nonneg_right
          (mul_le_of_le_one_right (by norm_num) (hrange z).2) (by positivity)
      have hsmall := angular_outgoing_smallness hN₁ hΛ₀ i
      have hhalf : 1228800 / (N : ℝ) ≤ 1 / 2 := by
        apply (div_le_iff₀ hN₀).2
        have hNR : (2457600 : ℝ) ≤ N := by exact_mod_cast hN
        linarith only [hNR]
      have hh := (outgoingIncidentWave_backward_bounds (y := y)
        (θ := outgoingAngularPhase N Λ ε i (1 + ε * x) θ)
        (zero_lt_one.trans_le hn) hK hx hA (hsmall.trans hhalf)).1
      exact hh.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity))
    _ ≤ (4 * (N : ℝ)) * (5 * (Λ : ℝ) * K) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, card_angular_index hN₁]
      have hcard : ((4 * N - 1 : ℕ) : ℝ) ≤ 4 * (N : ℝ) := by
        exact_mod_cast (Nat.sub_le (4 * N) 1)
      exact mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = _ := by
      unfold K
      field_simp
      ring

/-- In the scaled graph coordinate the speed correction is the first
radial derivative of the primitive. The cubic height is stationary. -/
theorem outgoing_graph_speed {N Λ : ℕ} {lam : ℝ × ℝ → ℝ} {δ ε c₀ x : ℝ}
    (hε : ε ≠ 0) (H : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (y θ : ℝ × ℝ)
    (hQ : DifferentiableAt ℝ (fun u : ℝ => outgoingGraphPrimitive N Λ lam δ ε ((u, y), θ)) x) :
    deriv (fun u : ℝ => outgoingGraphHeight N Λ lam δ ε c₀ H ((u, y), θ)) x / ε =
      1 + ε * deriv (fun u : ℝ => outgoingGraphPrimitive N Λ lam δ ε ((u, y), θ)) x := by
  have h := (((hasDerivAt_id' x).const_mul ε).const_add 1).add
    (((hQ.hasDerivAt.add_const c₀).add_const (ε * H (y, θ))).const_mul (ε ^ 2))
  change deriv (fun u : ℝ => outgoingGraphHeight N Λ lam δ ε c₀ H ((u, y), θ)) x / ε = _
  rw [show deriv (fun u : ℝ => outgoingGraphHeight N Λ lam δ ε c₀ H ((u, y), θ)) x = _ from h.deriv]
  field_simp

/-- The scaled radial derivative of the zero-mean graph primitive has zero
torus mean. The angular average commutes with the scaled derivative. -/
theorem angularMean_outgoing_graph_speed_correction {Q : ProfilePoint × (ℝ × ℝ) → ℝ}
    (hQ : ContDiff ℝ ∞ Q) (hmean : ∀ x y, angularMean (fun θ => Q ((x, y), θ)) = 0)
    (x : ℝ) (y : ℝ × ℝ) :
    angularMean (fun θ => deriv (fun u : ℝ => Q ((u, y), θ)) x) = 0 := by
  let F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p => Q ((p.2.1, y), p.1)
  have hF : ContDiff ℝ 1 F := (hQ.of_le (by simp)).comp (by fun_prop)
  have he (θ : ℝ × ℝ) :
      deriv (fun u : ℝ => Q ((u, y), θ)) x = fderiv ℝ F (θ, x, 0) (0, 1, 0) := by
    have hpath : HasDerivAt (fun u : ℝ => (θ, u, (0 : ℝ))) (0, 1, 0) x :=
      HasDerivAt.prodMk (hasDerivAt_const x θ) ((hasDerivAt_id' x).prodMk (hasDerivAt_const x 0))
    exact ((hF.differentiable one_ne_zero (θ, x, 0)).hasFDerivAt.comp_hasDerivAt x hpath).deriv
  simp_rw [he]
  rw [angularMean_fderiv_snd hF (x, 0) (1, 0)]
  have hz : (fun z : ℝ × ℝ => angularMean (fun θ => F (θ, z))) = fun _ => 0 :=
    funext fun z => hmean z.1 y
  rw [hz, fderiv_const_apply]
  rfl

/-- The normalized gradient in the slow normal flux has a numerical bound.
The remainder consists of the slow gradient of the primitive and the
lifted gradient of the cubic height. Shrinking the scale to make that
remainder at most one gives a constant independent of the angular family. -/
theorem norm_outgoing_graph_primitive_lifted_gradient_le
    {N Λ : ℕ} {lam : ℝ × ℝ → ℝ} (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ)
    (hlam : ContDiff ℝ ∞ lam) (hrange : ∀ y, lam y ∈ Icc (0 : ℝ) 1)
    {δ ε x : ℝ} (hε : 0 ≤ ε) (hx : 1 + ε * x ≤ 1) (y : ℝ × ℝ)
    (hQ : ∀ θ, HasDerivAt (fun t : ℝ => outgoingGraphPrimitive N Λ lam δ ε
      ((x, y), θ + t • angularTime N)) (qOut N Λ lam ε (1 + ε * x) y θ) 0)
    (hQc : Continuous (fun θ => outgoingGraphPrimitive N Λ lam δ ε ((x, y), θ)))
    (θ : ℝ × ℝ) {rest : EuclideanSpace ℝ (Fin 2)} {K : ℝ}
    (hrest : ‖rest‖ ≤ K) (hsmall : ε * K ≤ 1) :
    let fast : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 fun i : Fin 2 =>
      fderiv ℝ (fun α => outgoingGraphPrimitive N Λ lam δ ε ((x, y), α)) θ
        (if i = 0 then angularX N Λ else angularY N Λ)
    ‖fast + ε • rest‖ ≤ 7372801 := by
  intro fast
  have hΛ₀ : 0 < Λ := by omega
  have hΛR : (4 : ℝ) ≤ Λ := by exact_mod_cast hΛ
  have hfast (i : Fin 2) : |fast i| ≤ 3686400 := by
    have h := abs_outgoing_graph_primitive_spatial_derivative_le hN hΛ₀ hlam hrange hx y
      hQ hQc θ (if i = 0 then angularX N Λ else angularY N Λ) (by split <;> simp)
    exact h.trans ((div_le_iff₀ (Nat.cast_pos.mpr hΛ₀)).2 (by linarith only [hΛR]))
  have hn : ‖fast‖ ≤ 7372800 := by
    rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have h (i : Fin 2) : (fast i) ^ 2 ≤ (3686400 : ℝ) ^ 2 := by
      rw [← sq_abs (fast i)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hfast i) 2
    linarith only [h 0, h 1]
  simpa only [show (7372800 : ℝ) + 1 = 7372801 by norm_num] using
    norm_outgoing_graph_gradient_le hε hn hrest hsmall

/-- The expansion of the graph's time coefficient uses both the integrated
radial shift and the temporal derivative of the outgoing Fourier primitive.
It holds for any velocity perturbation on the nonzero branch. -/
theorem outgoing_time_coeff_on_height
    {N Λ : ℕ} {lam : ℝ × ℝ → ℝ} {δ ε c₀ x U₀ U u J w : ℝ}
    (hε : ε ≠ 0) (y θ Y : ℝ × ℝ) {H : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    (hH : DifferentiableAt ℝ H (y, θ))
    (hQ : HasDerivAt (fun t : ℝ => outgoingGraphPrimitive N Λ lam δ ε
      ((x, y), θ + t • angularTime N)) (qOut N Λ lam ε (1 + ε * x) y θ) 0)
    (hvel : U₀ = 1 + ε * qOut N Λ lam ε (1 + ε * x) y θ + ε ^ 2 * u)
    (hshift : U - U₀ = ε ^ 2 *
      ((outgoingGraphPrimitive N Λ lam δ ε ((x, y), θ) + c₀ + ε * H (y, θ)) * J))
    (hU : U ≠ 0) (hw : U + w ≠ 0) :
    let g := outgoingGraphPrimitive N Λ lam δ ε ((x, y), θ) + c₀ + ε * H (y, θ)
    let r := u + g * J
    let q := qOut N Λ lam ε (1 + ε * x) y θ
    let a₁ := (q ^ 2 + ε * q * r - r) / U + fderiv ℝ H (y, θ) (0, angularTime N) -
      g - planarNormSq Y / 4
    outgoingTimeCoeff ε (outgoingGraphHeight N Λ lam δ ε c₀ H ((x, y), θ)) (U + w)
      (deriv (fun t : ℝ => outgoingGraphHeight N Λ lam δ ε c₀ H
        ((x, y), θ + t • angularTime N)) 0) (ε ^ 2 * Y.1, ε ^ 2 * Y.2) =
      -(ε * x) + ε ^ 2 * a₁ - w / (U * (U + w)) := by
  intro g r q a₁
  rw [(hasDerivAt_outgoing_graph_height_time y θ hH hQ).deriv]
  have hB : outgoingGraphHeight N Λ lam δ ε c₀ H ((x, y), θ) = 1 - (-(ε * x)) + ε ^ 2 * g := by
    unfold outgoingGraphHeight g
    ring
  rw [hB]
  exact outgoing_time_coeff_of_radial_segment (s := -(ε * x)) (Y := Y)
    (b := fderiv ℝ H (y, θ) (0, angularTime N)) hε hvel hshift hU hw

/-- A continuous leading coefficient with zero angular mean contributes
nothing to the mean of the full coefficient. The quantitative remainder
bound is preserved by angular averaging. -/
theorem abs_angularMean_outgoing_coefficient_le {lead rest : ℝ × ℝ → ℝ} {ε C : ℝ}
    (hlead : Continuous lead) (hrest : Continuous rest) (hz : angularMean lead = 0)
    (hb : ∀ θ, |rest θ| ≤ C) :
    |angularMean (fun θ => lead θ + ε * rest θ)| ≤ |ε| * C := by
  rw [angularMean_add (f := lead) (g := fun θ => ε * rest θ)
    hlead (continuous_const.mul hrest), angularMean_const_mul, hz, zero_add, abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_angularMean_le_of_uniform_bound_outgoing hb) (abs_nonneg ε)

/-- Taking the scaled radial coefficient of the graph speed costs one
additional jet of the graph primitive. -/
theorem norm_iteratedFDeriv_outgoing_graph_speed_correction_le
    {Q : ProfilePoint × (ℝ × ℝ) → ℝ} {p : ProfilePoint × (ℝ × ℝ)} (hQ : ContDiff ℝ ∞ Q)
    (n : ℕ) :
    ‖iteratedFDeriv ℝ n (fun q => deriv (fun u : ℝ => Q ((u, q.1.2), q.2)) q.1.1) p‖ ≤
      ‖iteratedFDeriv ℝ (n + 1) Q p‖ := by
  let v : ProfilePoint × (ℝ × ℝ) := ((1, 0), 0)
  have hv : ‖v‖ = 1 := by
    simp only [v, Prod.norm_def, norm_zero, norm_one, max_eq_left zero_le_one]
  have he : (fun q => deriv (fun u : ℝ => Q ((u, q.1.2), q.2)) q.1.1) =
      fun q => fderiv ℝ Q q v := by
    funext q
    have hpath : HasDerivAt (fun u : ℝ => ((u, q.1.2), q.2)) v q.1.1 :=
      ((hasDerivAt_id' q.1.1).prodMk (hasDerivAt_const q.1.1 q.1.2)).prodMk
        (hasDerivAt_const q.1.1 q.2)
    exact ((hQ.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt_of_eq
      q.1.1 hpath (by rcases q with ⟨⟨_, _⟩, _⟩; rfl)).deriv
  rw [he]
  have h := norm_iteratedFDeriv_clm_apply_const (c := v) (x := p)
    (hQ.contDiffAt.fderiv_right (m := ∞) (by simp)) (by simp : (n : ℕ∞ω) ≤ ∞)
  rwa [hv, one_mul, norm_iteratedFDeriv_fderiv] at h

/-- The pointwise product estimates for a smooth coefficient can be applied
uniformly on a compact set of its input values. The lower bound on the
outgoing velocity can be encoded by taking the open input domain to exclude
zero denominators. -/
theorem exists_bound_outgoing_coefficient_composition_jet
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {V K : Set F}
    (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V)
    {A : F → ℝ} (hA : ContDiffOn ℝ ∞ A V) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {U : Set E}, IsOpen U → ∀ {f : E → F},
      ContDiffOn ℝ ∞ f U → MapsTo f U V → ∀ {p : E}, p ∈ U → f p ∈ K →
      ∀ {D : ℝ}, (∀ j, 1 ≤ j → j ≤ n → ‖iteratedFDeriv ℝ j f p‖ ≤ D ^ j) →
      ‖iteratedFDeriv ℝ n (A ∘ f) p‖ ≤ C * D ^ n := by
  have hb (j : ℕ) : ∃ B ≥ (0 : ℝ), ∀ z ∈ K, ‖iteratedFDeriv ℝ j A z‖ ≤ B := by
    have hc : ContinuousOn (fun z => iteratedFDeriv ℝ j A z) K := by
      intro z hz
      exact ((hA.contDiffAt (hV.mem_nhds (hKV hz))).continuousAt_iteratedFDeriv
        (k := j) (by simp)).continuousWithinAt
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hc
    exact ⟨max B 0, le_max_right _ _, fun z hz => (hB z hz).trans (le_max_left _ _)⟩
  choose B hB h using hb
  let S := ∑ j ∈ Finset.range (n + 1), B j
  have hS : 0 ≤ S := Finset.sum_nonneg fun j _ => hB j
  refine ⟨(n.factorial : ℝ) * S, by positivity, ?_⟩
  intro U hU f hf hmap p hp hpK D hD
  have hb' (j : ℕ) (hj : j ≤ n) : ‖iteratedFDerivWithin ℝ j A V (f p)‖ ≤ S := by
    rw [iteratedFDerivWithin_of_isOpen j hV (hmap hp)]
    exact (h j _ hpK).trans (Finset.single_le_sum (fun i _ => hB i)
      (Finset.mem_range_succ_iff.mpr hj))
  have hg := norm_iteratedFDerivWithin_comp_le hA hf (n := n) (by simp)
    hV.uniqueDiffOn hU.uniqueDiffOn hmap hp hb' (fun j hj hjn => by
      rw [iteratedFDerivWithin_of_isOpen j hU hp]
      exact hD j hj hjn)
  rwa [iteratedFDerivWithin_of_isOpen n hU hp] at hg

/-- On a fixed scaled-radius slice the lifted graph derivative is the fast
gradient of the primitive plus ε times the slow gradient and the derivative
of the stationary cubic height. -/
theorem outgoing_graph_height_spatial_derivative
    {N Λ : ℕ} {lam : ℝ × ℝ → ℝ} (δ ε c₀ x : ℝ)
    {H : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} {p : (ℝ × ℝ) × (ℝ × ℝ)}
    (hH : DifferentiableAt ℝ H p) (v w : ℝ × ℝ)
    (hQ : DifferentiableAt ℝ (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
      outgoingGraphPrimitive N Λ lam δ ε ((x, z.1), z.2)) p) :
    let Q := fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
      outgoingGraphPrimitive N Λ lam δ ε ((x, z.1), z.2)
    fderiv ℝ (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
      outgoingGraphHeight N Λ lam δ ε c₀ H ((x, z.1), z.2)) p (ε • w, v) =
      ε ^ 2 * (fderiv ℝ Q p (0, v) +
        ε * (fderiv ℝ Q p (w, 0) + fderiv ℝ H p (ε • w, v))) := by
  intro Q
  have h := (hQ.hasFDerivAt.add_const c₀).fun_add (hH.hasFDerivAt.const_mul ε)
  have hd := ((h.const_mul (ε ^ 2)).const_add (1 + ε * x)).fderiv
  change fderiv ℝ (fun z => outgoingGraphHeight N Λ lam δ ε c₀ H ((x, z.1), z.2)) p = _ at hd
  rw [hd]
  change ε ^ 2 * (fderiv ℝ Q p (ε • w, v) + ε * fderiv ℝ H p (ε • w, v)) = _
  have hv : ((ε • w, v) : (ℝ × ℝ) × (ℝ × ℝ)) = (0, v) + ε • (w, 0) := by simp
  conv_lhs => rw [show fderiv ℝ Q p (ε • w, v) =
      fderiv ℝ Q p (0, v) + ε * fderiv ℝ Q p (w, 0) by
    rw [hv, map_add, map_smul, smul_eq_mul]]
  ring

/-- The order-zero reaction term on the undisplaced radius has zero angular
mean. Its two contributions are the torus Laplacian of the graph primitive
and the leading radial derivative of the outgoing waves. -/
theorem angularMean_outgoing_graph_reaction_lead
    {N Λ : ℕ} {lam : ℝ × ℝ → ℝ} (hN : 2457600 ≤ N) (hΛ : 0 < Λ)
    (hlam : ContDiff ℝ ∞ lam) (hrange : ∀ y, lam y ∈ Icc (0 : ℝ) 1)
    {δ ε x : ℝ} (hx : 1 + ε * x ≤ 1) (y : ℝ × ℝ)
    (hQ : ContDiff ℝ ∞ (outgoingGraphPrimitive N Λ lam δ ε)) :
    let Q := fun θ => outgoingGraphPrimitive N Λ lam δ ε ((x, y), θ)
    angularMean (fun θ => outgoingGraphRadialLead N Λ lam ε (1 + ε * x) y θ -
      (graphSecond Q θ (angularX N Λ) + graphSecond Q θ (angularY N Λ)) / 4) = 0 := by
  intro Q
  have hs : ContDiff ℝ 2 Q := (hQ.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
  have hp := periodic_outgoing_graph_primitive N Λ lam δ ε (x, y)
  have hm := angularMean_outgoing_torus_laplacian hs hp.1 hp.2 (angularX N Λ) (angularY N Λ)
  have hcont (v : ℝ × ℝ) : Continuous (fun θ => graphSecond Q θ v) := by
    have h : ContDiff ℝ 1 (fun θ => fderiv ℝ Q θ v) :=
      (hs.fderiv_right (m := 1) le_rfl).clm_apply contDiff_const
    exact (h.continuous_fderiv one_ne_zero).clm_apply continuous_const
  let Z := outgoingGraphRadialLead N Λ lam ε (1 + ε * x) y
  have hz := angularMean_outgoing_graph_radial_lead hN hΛ hlam hrange hx ε y
  have hZ : Continuous Z := by
    unfold Z outgoingGraphRadialLead
    refine continuous_finsetSum _ fun i _ => ?_
    have hN₁ : 1 ≤ N := by omega
    have hA : ContDiff ℝ ∞ (incidentAmplitude N (Λ : ℝ) lam) :=
      (contDiff_const.mul hlam).div_const _
    have hn := (zero_lt_one.trans_le (angular_temporal_bounds hN₁ i).1).ne'
    let g := fun t => outgoingIncidentWave (angularTemporal N i) (angularWaveVector N Λ i)
      (incidentAmplitude N Λ lam) (1 + ε * x, y, t)
    have hg : ContDiff ℝ ∞ g := by
      rw [contDiff_iff_contDiffAt]
      intro t
      have hm' := (outgoingAngularWave_backward hN (Nat.cast_pos.mpr hΛ) hrange i hx y t).1
      exact (contDiffAt_outgoingIncidentWave hn hA hm').comp
        (f := fun u : ℝ => (1 + ε * x, y, u)) t (by fun_prop)
    have hphase : Continuous (outgoingAngularPhase N Λ ε i (1 + ε * x)) := by
      unfold outgoingAngularPhase
      exact (continuous_angularPhase _ _).sub continuous_const
    exact (continuous_const.mul ((hg.continuous_deriv (by simp)).comp hphase)).neg
  let L := fun θ => graphSecond Q θ (angularX N Λ) + graphSecond Q θ (angularY N Λ)
  have hL : Continuous L := (hcont _).add (hcont _)
  change angularMean (fun θ => Z θ - L θ / 4) = 0
  rw [angularMean_sub hZ (hL.div_const 4), hz]
  have hh : angularMean (fun θ => L θ / 4) = 0 := by
    simp only [div_eq_mul_inv, mul_comm _ ((4 : ℝ)⁻¹), angularMean_const_mul]
    rw [hm, mul_zero]
  rw [hh, sub_zero]

/-- The time matrix coefficient on the actual outgoing graph. The only
velocity remainder is the unshifted second-order correction plus the integral
of the physical radial derivative across the displaced segment. -/
theorem outgoing_time_coeff_actual_graph
    {N Λ : ℕ} {lam mean : ℝ × ℝ → ℝ}
    (hN : 2457600 ≤ N) (hΛ : 4 ≤ Λ)
    (hlam : ContDiff ℝ ∞ lam) (hrange : ∀ x, lam x ∈ Icc (0 : ℝ) 1)
    (hmean : ContDiff ℝ ∞ mean)
    {c : Bool → (ℝ × ℝ) → OutgoingLabel → ℂ}
    (hc : ∀ a m, ContDiff ℝ ∞ (fun y => c a y m))
    {M : ℕ → ℕ → OutgoingLabel → ℝ} (hM : ∀ j d, Summable (M j d))
    (hM₀ : ∀ j d m, 0 ≤ M j d m)
    (hb : ∀ a j d m y, (1 + quadHeight m.val) ^ d *
      ‖iteratedFDeriv ℝ j (fun z => c a z m) y‖ ≤ M j d m)
    {δ ε c₀ x : ℝ} (hε : ε ≠ 0) (hε₁ : |ε| ≤ 1) (hx : 1 + ε * x < 1)
    (y θ Y : ℝ × ℝ) {H : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    (hH : DifferentiableAt ℝ H (y, θ))
    (hQ : HasDerivAt (fun t : ℝ => outgoingGraphPrimitive N Λ lam δ ε
      ((x, y), θ + t • angularTime N)) (qOut N Λ lam ε (1 + ε * x) y θ) 0)
    (hB : outgoingGraphHeight N Λ lam δ ε c₀ H ((x, y), θ) < 1) :
    let P := 10 * N
    let G := outgoingScaledPotential N P Λ lam mean (c false) (c true) ε 1
    let R := fun p => (2 / ε) * outgoingFlatD outgoingFlatRadial G p
    let g := outgoingGraphPrimitive N Λ lam δ ε ((x, y), θ) + c₀ + ε * H (y, θ)
    let path := fun t : ℝ => (x + t * (ε * g), y, θ)
    let U := R (path 1)
    let J := ∫ t in (0 : ℝ)..1,
      outgoingGraphRadialLead N Λ lam ε (1 + ε * (path t).1) y θ +
        ε * outgoingGraphRadialCorrection N P Λ lam (c false) (c true) ε (path t)
    let r := outgoingFlatVelocityCorrection N P Λ lam (c false) (c true) ε 1 (x, y, θ) + g * J
    let q := qOut N Λ lam ε (1 + ε * x) y θ
    let a₁ := (q ^ 2 + ε * q * r - r) / U + fderiv ℝ H (y, θ) (0, angularTime N) -
      g - planarNormSq Y / 4
    ∀ w, U ≠ 0 → U + w ≠ 0 →
      outgoingTimeCoeff ε (outgoingGraphHeight N Λ lam δ ε c₀ H ((x, y), θ)) (U + w)
        (deriv (fun t : ℝ => outgoingGraphHeight N Λ lam δ ε c₀ H
          ((x, y), θ + t • angularTime N)) 0) (ε ^ 2 * Y.1, ε ^ 2 * Y.2) =
        -(ε * x) + ε ^ 2 * a₁ - w / (U * (U + w)) := by
  intro P G R g path U J r q a₁ w hU hw
  have hP : 0 < P := by dsimp only [P]; omega
  have hBg : 1 + ε * (x + ε * g) < 1 := by
    convert hB using 1
    unfold outgoingGraphHeight g
    ring
  have hvel : U = 1 + ε * q + ε ^ 2 * r :=
    outgoing_scaled_velocity_at_displaced_radius hN hP hΛ hlam hrange hmean hc hM hM₀ hb
      hε hε₁ hx hBg y θ
  let u := outgoingFlatVelocityCorrection N P Λ lam (c false) (c true) ε 1 (x, y, θ)
  have hshift : U - (1 + ε * q + ε ^ 2 * u) = ε ^ 2 * (g * J) := by
    rw [hvel]
    unfold r u
    ring
  exact outgoing_time_coeff_on_height hε y θ Y hH hQ rfl hshift hU hw

/-- The leading torus transport pairs the zero-mean graph speed correction
with the fast time direction and the periodic angular derivative with the
fast spatial direction. -/
theorem angularMean_outgoing_graph_transport_lead
    {Q : ProfilePoint × (ℝ × ℝ) → ℝ} (hQ : ContDiff ℝ ∞ Q)
    (hmean : ∀ x y, angularMean (fun θ => Q ((x, y), θ)) = 0)
    (x : ℝ) (y : ℝ × ℝ)
    (hp₁ : Function.Periodic (fun θ => Q ((x, y), θ)) (2 * Real.pi, 0))
    (hp₂ : Function.Periodic (fun θ => Q ((x, y), θ)) (0, 2 * Real.pi))
    (D : ℝ) (v : ℝ × ℝ) :
    angularMean (fun θ => D * deriv (fun u : ℝ => Q ((u, y), θ)) x -
      (1 / 2) * fderiv ℝ (fun α => Q ((x, y), α)) θ v) = 0 := by
  let S := fun θ => deriv (fun u : ℝ => Q ((u, y), θ)) x
  let F := fun θ => Q ((x, y), θ)
  have hF : ContDiff ℝ 1 F := (hQ.of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
  have hS : Continuous S := by
    have hg : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × ℝ => Q ((z.2, y), z.1)) :=
      hQ.comp (by fun_prop)
    have hh := (hg.fderiv_right (m := ∞) (by simp)).comp
      (f := fun θ : ℝ × ℝ => (θ, x)) (contDiff_id.prodMk contDiff_const)
    have he (θ : ℝ × ℝ) : S θ = fderiv ℝ (fun z : (ℝ × ℝ) × ℝ =>
        Q ((z.2, y), z.1)) (θ, x) (0, 1) := by
      exact (((hg.differentiable (by simp) (θ, x)).hasFDerivAt).comp_hasDerivAt x
        ((hasDerivAt_const x θ).prodMk (hasDerivAt_id' x))).deriv
    rw [show S = _ from funext he]
    exact (hh.clm_apply contDiff_const).continuous
  have hmeanS := angularMean_outgoing_graph_speed_correction hQ hmean x y
  have hz := angularMean_fderiv_eq_zero hF
    (fun a b => by simpa only [Prod.mk_add_mk, add_zero] using hp₁ (a, b))
    (fun a b => by simpa only [Prod.mk_add_mk, add_zero] using hp₂ (a, b)) v
  change angularMean (fun θ => D * S θ - (1 / 2) * fderiv ℝ F θ v) = 0
  rw [angularMean_sub (f := fun θ => D * S θ) (g := fun θ => (1 / 2) * fderiv ℝ F θ v)
    (continuous_const.mul hS) (continuous_const.mul
      ((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const)),
    angularMean_const_mul, angularMean_const_mul, hmeanS, hz, mul_zero, mul_zero, sub_zero]

/-- The displacement formula retains its factor of ε² through every fixed
mixed jet. The required inputs are jets of the graph height times the
physical radial derivative, sampled along the radial segment. -/
theorem norm_iteratedFDeriv_outgoing_radial_displacement_le
    {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X]
    [NormedSpace ℝ X] {U : Set E} (hU : IsOpen U) (hUc : Convex ℝ U)
    {V : Set (ℝ × X)} (hV : IsOpen V) {F : ℝ × X → ℝ} (hF : ContDiffOn ℝ ∞ F V)
    {ε : ℝ} (hε : ε ≠ 0) {a H : E → ℝ} {p : E → X}
    (ha : ContDiffOn ℝ ∞ a U) (hH : ContDiffOn ℝ ∞ H U) (hp : ContDiffOn ℝ ∞ p U)
    (hpath : ∀ z ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, (a z + t * (ε * H z), p z) ∈ V)
    {z : E} (hz : z ∈ U) (n : ℕ) {C : ℝ}
    (hC : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ n (fun z => H z *
        (fderiv ℝ F (a z + t * (ε * H z), p z) (1, 0) / ε)) z‖ ≤ C) :
    ‖iteratedFDeriv ℝ n (fun z => F (a z + ε * H z, p z) - F (a z, p z)) z‖ ≤
      ε ^ 2 * C := by
  let L := fun q : E × ℝ => (a q.1 + q.2 * (ε * H q.1), p q.1)
  let G := fun q : E × ℝ => H q.1 * (fderiv ℝ F (L q) (1, 0) / ε)
  let A := fun z => ∫ t in (0 : ℝ)..1, G (z, t)
  have hfst : MapsTo (Prod.fst : E × ℝ → E) (U ×ˢ Icc (0 : ℝ) 1) U := fun _ h => h.1
  have hL : ContDiffOn ℝ ∞ L (U ×ˢ Icc (0 : ℝ) 1) :=
    ((ha.comp contDiff_fst.contDiffOn hfst).add
      (contDiff_snd.contDiffOn.mul (contDiffOn_const.mul
        (hH.comp contDiff_fst.contDiffOn hfst)))).prodMk
      (hp.comp contDiff_fst.contDiffOn hfst)
  have hG : ContDiffOn ℝ ∞ G (U ×ˢ Icc (0 : ℝ) 1) := by
    have hD := (hF.fderiv_of_isOpen (m := ∞) hV (by simp)).clm_apply
      (contDiffOn_const (c := ((1, 0) : ℝ × X)))
    exact (hH.comp contDiff_fst.contDiffOn hfst).mul
      ((hD.comp hL (fun q h => hpath q.1 h.1 q.2 h.2)).div_const ε)
  have ha' : ContDiffAt ℝ ∞ A z :=
    (contDiffOn_unit_intervalIntegral (F := fun q t => G (q, t))
      hUc hU.uniqueDiffOn hG).contDiffAt (hU.mem_nhds hz)
  have he : (fun z => F (a z + ε * H z, p z) - F (a z, p z)) =ᶠ[nhds z]
      fun z => ε ^ 2 • A z := by
    filter_upwards [hU.mem_nhds hz] with q hq
    rw [outgoing_radial_segment_eq hε (p q)
      (fun t ht => hF.contDiffAt (hV.mem_nhds (hpath q hq t ht)))]
    dsimp only [A, G, L, smul_eq_mul]
    rw [intervalIntegral.integral_const_mul]
  rw [(he.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_const_smul_apply'
    (ha'.of_le (by simp)), norm_smul, Real.norm_of_nonneg (sq_nonneg ε)]
  exact mul_le_mul_of_nonneg_left
    (norm_iteratedFDeriv_outgoing_segment_average_le hU hUc hG hz n hC) (sq_nonneg ε)

/-- A vanishing leading mean and bounded remainder jets give an order-ε
bound for every fixed derivative of the angular mean in the independent
nonangular variables. -/
theorem norm_iteratedFDeriv_angularMean_outgoing_coefficient_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L F : E × (ℝ × ℝ) → ℝ} (hL : ContDiff ℝ ∞ L) (hF : ContDiff ℝ ∞ F)
    (hzero : ∀ z, angularMean (fun θ => L (z, θ)) = 0)
    (ε : ℝ) (n : ℕ) (z : E) {C : ℝ}
    (hC : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi),
      ‖iteratedFDeriv ℝ n (fun z => F (z, θ)) z‖ ≤ C) :
    ‖iteratedFDeriv ℝ n (fun p => angularMean (fun θ => L (p, θ) + ε * F (p, θ))) z‖ ≤
      |ε| * C := by
  let T := 2 * Real.pi
  have hT : 0 < T := Real.two_pi_pos
  let g := fun q : (E × ℝ) × ℝ => F (q.1.1, (q.1.2 * T, q.2 * T))
  have hg : ContDiff ℝ ∞ g := hF.comp (by fun_prop)
  let G := fun p : E × ℝ => ∫ t in (0 : ℝ)..1, g (p, t)
  have hG : ContDiff ℝ ∞ G := by
    rw [← contDiffOn_univ]
    exact contDiffOn_unit_intervalIntegral (F := fun p t => g (p, t))
      convex_univ uniqueDiffOn_univ hg.contDiffOn
  have hGc (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      ‖iteratedFDeriv ℝ n (fun p => G (p, s)) z‖ ≤ C := by
    apply norm_iteratedFDeriv_outgoing_segment_average_le
      (U := univ) isOpen_univ convex_univ
      (F := fun q : E × ℝ => g ((q.1, s), q.2)) (hg.comp (by fun_prop)).contDiffOn
      (mem_univ z) n
    intro t ht
    exact hC (s * T, t * T)
      ⟨⟨mul_nonneg hs.1 hT.le, by simpa only [one_mul] using mul_le_mul_of_nonneg_right hs.2 hT.le⟩,
       ⟨mul_nonneg ht.1 hT.le, by simpa only [one_mul] using mul_le_mul_of_nonneg_right ht.2 hT.le⟩⟩
  let A := fun p : E => ∫ s in (0 : ℝ)..1, G (p, s)
  have hA : ContDiff ℝ ∞ A := by
    rw [← contDiffOn_univ]
    exact contDiffOn_unit_intervalIntegral (F := fun p t => G (p, t))
      convex_univ uniqueDiffOn_univ hG.contDiffOn
  have hAjet : ‖iteratedFDeriv ℝ n A z‖ ≤ C :=
    norm_iteratedFDeriv_outgoing_segment_average_le isOpen_univ convex_univ hG.contDiffOn
      (mem_univ z) n hGc
  have hmean (p : E) : angularMean (fun θ => F (p, θ)) = A p := by
    have hinner (s : ℝ) : G (p, s) = (∫ t in (0 : ℝ)..T, F (p, (s * T, t))) / T := by
      simpa only [G, g, zero_mul, one_mul, div_eq_mul_inv, smul_eq_mul, mul_comm] using
        (intervalIntegral.integral_comp_mul_right
          (fun t => F (p, (s * T, t))) (a := 0) (b := 1) hT.ne')
    unfold A
    simp_rw [hinner, div_eq_mul_inv]
    rw [intervalIntegral.integral_mul_const]
    have houter := intervalIntegral.integral_comp_mul_right
      (fun s => ∫ t in (0 : ℝ)..T, F (p, (s, t))) (a := 0) (b := 1) hT.ne'
    simp only [zero_mul, one_mul, smul_eq_mul] at houter
    rw [houter]
    change (∫ s in (0 : ℝ)..T, ∫ t in (0 : ℝ)..T, F (p, (s, t))) / T ^ 2 = _
    ring
  have he : (fun p => angularMean (fun θ => L (p, θ) + ε * F (p, θ))) =
      fun p => ε • A p := by
    funext p
    have hl : Continuous (fun θ => L (p, θ)) :=
      hL.continuous.comp (continuous_const.prodMk continuous_id)
    have hf : Continuous (fun θ => ε * F (p, θ)) :=
      continuous_const.mul (hF.continuous.comp (continuous_const.prodMk continuous_id))
    rw [angularMean_add hl hf, hzero, angularMean_const_mul, hmean, zero_add]
    rfl
  rw [he, iteratedFDeriv_const_smul_apply' (hA.of_le (by simp)).contDiffAt, norm_smul,
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hAjet (abs_nonneg _)

/-- The joint jets of the outgoing graph primitive follow from the
corresponding higher jets of the incident velocity on one torus square.
The estimate is uniform in the angular evaluation point. -/
theorem outgoing_graph_primitive_jets_of_source
    {N Λ : ℕ} {lam : ℝ × ℝ → ℝ} {δ ε : ℝ}
    (hs : ContDiff ℝ ∞ (outgoingGraphSource N Λ lam δ ε))
    (hp₁ : ∀ z t, Function.Periodic (fun s => outgoingGraphSource N Λ lam δ ε (z, (s, t)))
      (2 * Real.pi))
    (hp₂ : ∀ z s, Function.Periodic (fun t => outgoingGraphSource N Λ lam δ ε (z, (s, t)))
      (2 * Real.pi))
    (n : ℕ) (p : ProfilePoint × (ℝ × ℝ)) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi),
      LayerMovingJetLE (n + 2 * (n + 9)) (p.1, θ) (outgoingGraphSource N Λ lam δ ε) B) :
    LayerMovingJetLE n p (outgoingGraphPrimitive N Λ lam δ ε)
      (2 ^ n * (3 ^ n * ((((10 * N : ℕ) : ℝ) *
        (2 ^ (n + 9) * (2 ^ (n + 9) * (2 ^ (n + 9) * B)))) *
          ∑' q : WaveLattice, (latticeWeight q)⁻¹ ^ 8))) := by
  have hconst : LayerMovingJetLE n p (fun _ => 1) 1 := by
    intro j _
    cases j with
    | zero => simp only [norm_iteratedFDeriv_zero, norm_one, le_refl]
    | succ j => simp only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero, zero_le_one]
  have h := layer_actual_motion_correction_jets (P := 10 * N) (d := 1) hs hp₁ hp₂
    (χ := fun _ => 1) contDiff_const p hB zero_le_one hb hconst
  change LayerMovingJetLE n p (fun z => (1 : ℝ) * outgoingGraphPrimitive N Λ lam δ ε z) _ at h
  simpa only [one_mul] using h

end

end NLW
