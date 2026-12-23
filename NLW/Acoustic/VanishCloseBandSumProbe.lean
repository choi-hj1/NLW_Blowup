module

public import NLW.Acoustic.VanishCloseBandSumFamily
public import NLW.Acoustic.VanishCloseLowPreMidpoint
public import NLW.Acoustic.VanishCloseLowPreHarmonic

import all NLW.Acoustic.GraphJoinRealizedLarge
import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.VanishCloseLowPreHarmonic
import all NLW.Acoustic.VanishCloseSlotCovTime
import all NLW.Scalar.WeylCompactCovector
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The probes of the limit measures as symbols

Section 8.9, (8.34): the measures of the failure sequence are tested by smooth functions of the slow
phase, the position, the direction, and the two compactified magnitudes `k / (1 + k)` and `(k / N) /
(1 + k / N)`, where `N` is the logarithmic scale. At a member of the sequence such a function is a
symbol of order zero, uniformly in the member and the time, and so is its time derivative at a fixed
covector as soon as the scale is less than `e⁻¹`. The comparison metric is assumed smooth and
elliptic.

* `GraphJoinFailureSequence.bandSumProbe`: the symbol, in unscaled radian covectors.
* `GraphJoinFailureSequence.exists_bandSumProbe_jets`: it has order zero.
* `GraphJoinFailureSequence.exists_bandSumProbe_time_jets`: so has its time derivative.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "PT" => ℝ × Space × Space
local notation "J" => japaneseBracket
local notation "Param" => (WeylPhaseAmbient × ℝ) × ℝ × (ℝ × ℝ)

/-- The compact set of parameters of the dilated probes: the phase, the inverse logarithm, the inverse
bracket, the two compactified magnitudes, the position and the dilated covector. -/
private def probeSet (outer : ℝ) : Set (Param × Space × Space) :=
  (fun w : ((WeylPhaseAmbient × ℝ) × (ℝ × ℝ) × Space) × (ℝ × Space) ↦
    ((w.1.1, w.2.1, w.1.2.1), w.1.2.2, w.2.2)) ''
      (((weylPhaseTorus ×ˢ Icc (0 : ℝ) 1) ×ˢ ((Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ
        Metric.closedBall (0 : Space) (outer + 1))) ×ˢ sphereParameters)

private theorem isCompact_probeSet (outer : ℝ) : IsCompact (probeSet outer) :=
  (((isCompact_weylPhaseTorus.prod isCompact_Icc).prod ((isCompact_Icc.prod isCompact_Icc).prod
    (isCompact_closedBall _ _))).prod isCompact_sphereParameters).image (by fun_prop)

/-- The slow vector field of the parameters. -/
private def probeField (c : ℝ × ℝ) (δ : ℝ) (e : Param) : Param :=
  ((slotCovPhaseField c e.1.1, -(δ * e.1.2 ^ 2)), 0, (-(δ * (e.2.2.1 * (1 - e.2.2.1))),
    -(δ * (1 + e.1.2) * (e.2.2.2 * (1 - e.2.2.2)))))

private theorem contDiff_probeField (c : ℝ × ℝ) (δ : ℝ) : ContDiff ℝ ∞ (probeField c δ) := by
  have h₁ : ContDiff ℝ ∞ fun e : Param ↦ slotCovPhaseField c e.1.1 :=
    (contDiff_slotCovPhaseField c).comp (by fun_prop)
  exact (h₁.prodMk (by fun_prop)).prodMk (contDiff_const.prodMk ((by fun_prop :
    ContDiff ℝ ∞ fun e : Param ↦ -(δ * (e.2.2.1 * (1 - e.2.2.1)))).prodMk (by fun_prop)))

/-- The probe as a function of the parameters. -/
private def probeLift (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space) {outer : ℝ}
    (ho : 0 < outer) (q : WeylTestAmbient → ℝ) (w : Param × Space × Space) : ℝ :=
  (compactWeylTestLift (fun z : (WeylPhaseAmbient × ℝ) × Space ↦ lowPreRadianMetric B (z.1.1, z.2))
    (lowPreSpaceCutoff ho) lowPreRadianCutoff
      (fun z : (WeylPhaseAmbient × ℝ) × Space × Space × (ℝ × ℝ) ↦ (q (z.1.1, z.2) : ℂ))
        (w.1, w.2.2, w.2.1)).re

private theorem family_probeLift {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {outer c : ℝ}
    (ho : 0 < outer) (hc : 0 < c) (hB : ContDiff ℝ ∞ B)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    {q : WeylTestAmbient → ℝ} (hq : ContDiff ℝ ∞ q) :
    VanishCloseBandSumFamily (probeSet outer) (Metric.closedBall (0 : Space) (outer + 1))
      (probeLift B ho q) := by
  obtain ⟨hχ, hχK⟩ := lowPreSpaceCutoff_spec ho
  obtain ⟨hρ, hlo, hhi⟩ := lowPreRadianCutoff_spec
  refine ⟨?_, fun e y hy v ↦ ?_⟩
  · rintro _ ⟨⟨⟨⟨p, ν⟩, ⟨u, l⟩, y⟩, s, v⟩, ⟨⟨⟨hp, -⟩, ⟨hu, hl⟩, -⟩, hsv⟩, rfl⟩
    have h := contDiffAt_compactWeylTestLift
      (B := fun z : (WeylPhaseAmbient × ℝ) × Space ↦ lowPreRadianMetric B (z.1.1, z.2))
      (Q := fun z : (WeylPhaseAmbient × ℝ) × Space × Space × (ℝ × ℝ) ↦ (q (z.1.1, z.2) : ℂ))
      (A := weylPhaseTorus ×ˢ (univ : Set ℝ)) (p := (p, ν)) (y := y)
      (mul_pos (pow_pos (inv_pos.mpr Real.two_pi_pos) 2) hc)
      (fun z hz ↦ lowPreRadianMetric_lower hEll z.1 hz.1)
      ((contDiff_lowPreRadianMetric hB).comp (contDiff_fst.fst.prodMk contDiff_snd)) hχ
      (Complex.ofRealCLM.contDiff.comp (hq.comp (contDiff_fst.fst.prodMk contDiff_snd))) hρ
      Real.two_pi_pos hlo hhi ⟨hp, mem_univ ν⟩ hsv hu hl
    have hr : ContDiff ℝ ∞ fun w : Param × Space × Space ↦ (w.1, w.2.2, w.2.1) := by fun_prop
    have h' := ContDiffAt.comp (((p, ν), s, (u, l)), y, v) (f := fun w : Param × Space × Space ↦
      (w.1, w.2.2, w.2.1)) h hr.contDiffAt
    exact ContDiffAt.comp (((p, ν), s, (u, l)), y, v) (g := Complex.reCLM)
      Complex.reCLM.contDiff.contDiffAt h'
  · have h₀ : lowPreSpaceCutoff ho y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hy (hχK h)
    simp only [probeLift, compactWeylTestLift, h₀, zero_mul, mul_zero, Complex.zero_re]

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)

/-- The logarithm `max 1 (log (1 / H))` in the second magnitude slot. -/
@[expose] def bandSumLog (m : ℕ) (t : ℝ) : ℝ := max 1 (Real.log (1 / S.bandScale m t))

/-- A probe of the limit measures at the physical variables of a member, in radian covectors. The
spatial cutoff and the low-frequency cutoff are those of the extraction. -/
@[expose] def bandSumProbe (q : WeylTestAmbient → ℝ) (m : ℕ) (p : PT) : ℝ :=
  (compactWeylTestWithDirection (lowPreRadianMetric Bcomp) (lowPreSpaceCutoff houter)
    lowPreRadianCutoff (fun x ↦ (q x : ℂ)) (S.bandPhase m p.1).1 (S.bandScale m p.1)
      (S.bandSumLog m p.1) p.2.2 p.2.1).re

theorem bandScale_pos (m : ℕ) (t : ℝ) : 0 < S.bandScale m t :=
  mul_pos (S.k_pos _) (Real.exp_pos _)

theorem one_le_bandSumLog (m : ℕ) (t : ℝ) : 1 ≤ S.bandSumLog m t := le_max_left _ _

/-- The parameters of the dilated probe, at the inverse bracket `s`. -/
private def probeCurve (m : ℕ) (s t : ℝ) : Param :=
  (((S.bandPhase m t).1, (S.bandSumLog m t)⁻¹), s,
    twoScaleCoordinates (S.bandScale m t / s) (S.bandSumLog m t))

private theorem probeCurve_mem (m : ℕ) (t : ℝ) (y ξ : Space)
    (hy : y ∈ Metric.closedBall (0 : Space) (outer + 1)) :
    (S.probeCurve m (J ξ)⁻¹ t, y, (J ξ)⁻¹ • ξ) ∈ probeSet outer := by
  have hs : 0 < (J ξ)⁻¹ := inv_pos.mpr (japaneseBracket_pos ξ)
  have hH := S.bandScale_pos m t
  have hN := S.one_le_bandSumLog m t
  have hN₀ := zero_lt_one.trans_le hN
  exact ⟨((((S.bandPhase m t).1, (S.bandSumLog m t)⁻¹),
    twoScaleCoordinates (S.bandScale m t / (J ξ)⁻¹) (S.bandSumLog m t), y), (J ξ)⁻¹, (J ξ)⁻¹ • ξ),
    ⟨⟨⟨(graphJoinLargeRebasedPhase_flow rate L₁ L₂ (S.s (S.σ m)) t).1,
      inv_nonneg.mpr hN₀.le, inv_le_one_of_one_le₀ hN⟩,
      ⟨div_one_add_mem (div_nonneg hH.le hs.le),
        div_one_add_mem (div_nonneg (div_nonneg hH.le hs.le) hN₀.le)⟩, hy⟩,
      normalized_mem_sphereParameters ξ⟩, rfl⟩

variable {c : ℝ} (hc : 0 < c) (hB : ContDiff ℝ ∞ Bcomp)
  (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, Bcomp (p, y) v⟫_ℝ)

include hc hEll

/-- The probe at an unscaled covector is the lift at the dilated covector. -/
private theorem probe_eq_lift (q : WeylTestAmbient → ℝ) (m : ℕ) {s : ℝ} (hs : 0 < s) (t : ℝ)
    (y ξ : Space) : S.bandSumProbe q m (t, y, ξ) =
      probeLift Bcomp houter q (S.probeCurve m s t, y, s • ξ) := by
  have hp := (graphJoinLargeRebasedPhase_flow rate L₁ L₂ (S.s (S.σ m)) t).1
  exact congrArg Complex.re (compactWeylTestLift_eq_compactWeylTestWithDirection
    (B := fun z : (WeylPhaseAmbient × ℝ) × Space ↦ lowPreRadianMetric Bcomp (z.1.1, z.2))
    (Q := fun z : (WeylPhaseAmbient × ℝ) × Space × Space × (ℝ × ℝ) ↦ (q (z.1.1, z.2) : ℂ))
    (p := ((S.bandPhase m t).1, (S.bandSumLog m t)⁻¹)) (S.bandScale_pos m t).le
    (zero_lt_one.trans_le (S.one_le_bandSumLog m t)) hs
    ((by positivity : (0 : ℝ) ≤ (2 * Real.pi)⁻¹ ^ 2 * c * ‖ξ‖ ^ 2).trans
      (lowPreRadianMetric_lower hEll _ hp y ξ))).symm

include hB

/-- (8.34): a probe is a symbol of order zero, uniformly in the member and the time. -/
theorem exists_bandSumProbe_jets {q : WeylTestAmbient → ℝ} (hq : ContDiff ℝ ∞ q) :
    ∃ C ≥ (0 : ℝ), ∀ m t, VanishCloseBandSumJets 0 C (fun w ↦ S.bandSumProbe q m (t, w)) := by
  have hΦ := family_probeLift houter hc hB hEll hq
  obtain ⟨C, hC, hj⟩ := hΦ.exists_jet_bound (isCompact_probeSet outer)
  refine ⟨C, hC, fun m t ↦ ⟨contDiff_iff_contDiffAt.mpr fun w ↦ ?_, hC, fun r hr y ξ ↦ ?_⟩⟩
  · obtain ⟨y, ξ⟩ := w
    have hs : 0 < (J ξ)⁻¹ := inv_pos.mpr (japaneseBracket_pos ξ)
    have he : (fun w ↦ S.bandSumProbe q m (t, w)) =
        fun w : Space × Space ↦ probeLift Bcomp houter q
          (S.probeCurve m (J ξ)⁻¹ t, w.1, (J ξ)⁻¹ • w.2) :=
      funext fun w ↦ S.probe_eq_lift hc hEll q m hs t w.1 w.2
    rw [he]
    have hlin : ContDiff ℝ ∞ fun w : Space × Space ↦
        ((S.probeCurve m (J ξ)⁻¹ t, w.1, (J ξ)⁻¹ • w.2) : Param × Space × Space) :=
      contDiff_const.prodMk (contDiff_fst.prodMk (contDiff_const.fun_smul contDiff_snd))
    by_cases hy : y ∈ Metric.closedBall (0 : Space) (outer + 1)
    · exact ContDiffAt.comp (y, ξ) (g := probeLift Bcomp houter q)
        (hΦ.contDiffAt _ (S.probeCurve_mem m t y ξ hy)) hlin.contDiffAt
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(continuous_fst.continuousAt (x := (y, ξ))).eventually
        (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hy)] with w hw
      exact hΦ.eq_zero _ w.1 hw _
  · rw [Real.rpow_zero, mul_one]
    have hξ := japaneseBracket_pos ξ
    have he : (fun x : Space × Space ↦ S.bandSumProbe q m (t, x.1, J ξ • x.2)) =
        fun x ↦ probeLift Bcomp houter q (S.probeCurve m (J ξ)⁻¹ t, x) := by
      funext x
      rw [S.probe_eq_lift hc hEll q m (inv_pos.mpr hξ) t x.1, inv_smul_smul₀ hξ.ne']
    change ‖iteratedFDeriv ℝ r (fun x : Space × Space ↦ S.bandSumProbe q m (t, x.1, J ξ • x.2))
      (y, (J ξ)⁻¹ • ξ)‖ ≤ C
    rw [he]
    by_cases hy : y ∈ Metric.closedBall (0 : Space) (outer + 1)
    · exact hj r hr _ _ (S.probeCurve_mem m t y ξ hy)
    · rw [hΦ.iteratedFDeriv_eq_zero Metric.isClosed_closedBall _ (x := (y, (J ξ)⁻¹ • ξ)) hy, norm_zero]
      exact hC

omit hc hB hEll in
/-- For scales less than `e⁻¹` the logarithm has no maximum, and it is smooth in time. -/
private theorem bandSumLog_smooth (m : ℕ) {t : ℝ} (ht : S.bandScale m t < Real.exp (-1)) :
    S.bandSumLog m =ᶠ[𝓝 t] (fun r ↦ -Real.log (S.bandScale m r)) ∧
      HasDerivAt (S.bandSumLog m) δ t ∧ ContDiffAt ℝ ∞ (S.bandSumLog m) t := by
  have hH := S.bandScale_pos m
  have hHs : ContDiff ℝ ∞ (S.bandScale m) :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have he : S.bandSumLog m =ᶠ[𝓝 t] (fun r ↦ -Real.log (S.bandScale m r)) := by
    filter_upwards [hHs.continuous.continuousAt.eventually_lt continuousAt_const ht] with r hr
    have h : 1 < Real.log (1 / S.bandScale m r) := by
      rw [one_div, Real.log_inv, lt_neg]
      exact (Real.log_lt_iff_lt_exp (hH r)).mpr hr
    rw [bandSumLog, max_eq_right h.le, one_div, Real.log_inv]
  have hHd : HasDerivAt (S.bandScale m) (-δ * S.bandScale m t) t :=
    hasDerivAt_carrierScale (S.k (S.σ m)) δ t
  refine ⟨he, ?_, ?_⟩
  · refine ((hHd.log (hH t).ne').neg.congr_deriv ?_).congr_of_eventuallyEq he
    rw [mul_div_assoc, div_self (hH t).ne', mul_one, neg_neg]
  · exact (hHs.contDiffAt.log (hH t).ne').neg.congr_of_eventuallyEq he

omit hc hB hEll in
/-- The parameters move along the slow vector field when the scale is less than `e⁻¹`. -/
private theorem hasDerivAt_probeCurve (m : ℕ) {s : ℝ} (hs : 0 < s) {t : ℝ}
    (ht : S.bandScale m t < Real.exp (-1)) :
    HasDerivAt (S.probeCurve m s) (probeField (2 * Real.pi * rate.1 / L₁, 2 * Real.pi * rate.2 / L₂) δ
      (S.probeCurve m s t)) t := by
  have hH := S.bandScale_pos m t
  have hN₀ : 0 < S.bandSumLog m t := zero_lt_one.trans_le (S.one_le_bandSumLog m t)
  have hHd : HasDerivAt (S.bandScale m) (-δ * S.bandScale m t) t :=
    hasDerivAt_carrierScale (S.k (S.σ m)) δ t
  have hNd := (S.bandSumLog_smooth m ht).2.1
  have hp := (graphJoinLargeRebasedPhase_flow rate L₁ L₂ (S.s (S.σ m)) t).2
  have h₁ : HasDerivAt (fun r ↦ (S.bandSumLog m r)⁻¹) (-(δ * (S.bandSumLog m t)⁻¹ ^ 2)) t := by
    refine (hNd.inv hN₀.ne').congr_deriv ?_
    rw [inv_pow, neg_div, div_eq_mul_inv]
  have h₂ : HasDerivAt (fun r ↦ S.bandScale m r / s) (-δ * (S.bandScale m t / s)) t :=
    (hHd.div_const s).congr_deriv (mul_div_assoc _ _ _)
  have h₃ : HasDerivAt (fun r ↦ S.bandScale m r / s / S.bandSumLog m r)
      (-δ * (1 + (S.bandSumLog m t)⁻¹) * (S.bandScale m t / s / S.bandSumLog m t)) t := by
    refine (h₂.div hNd hN₀.ne').congr_deriv ?_
    have hn := hN₀.ne'
    field_simp
    ring
  have h₄ := hasDerivAt_div_one_add h₂ (div_nonneg hH.le hs.le)
  have h₅ := hasDerivAt_div_one_add h₃ (div_nonneg (div_nonneg hH.le hs.le) hN₀.le)
  refine ((hp.prodMk h₁).prodMk ((hasDerivAt_const t s).prodMk (h₄.prodMk h₅))).congr_deriv ?_
  simp only [probeField, probeCurve, twoScaleCoordinates, neg_mul]
  rfl

omit hc hB hEll in
private theorem contDiffAt_probeCurve (m : ℕ) {s : ℝ} (hs : 0 < s) {t : ℝ}
    (ht : S.bandScale m t < Real.exp (-1)) : ContDiffAt ℝ ∞ (S.probeCurve m s) t := by
  have hH := S.bandScale_pos m t
  have hN₀ : 0 < S.bandSumLog m t := zero_lt_one.trans_le (S.one_le_bandSumLog m t)
  have hHs : ContDiff ℝ ∞ (S.bandScale m) :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hN := (S.bandSumLog_smooth m ht).2.2
  have h₁ : ContDiffAt ℝ ∞ (fun r ↦ S.bandScale m r / s) t := (hHs.div_const s).contDiffAt
  have h₂ : ContDiffAt ℝ ∞ (fun r ↦ S.bandScale m r / s / S.bandSumLog m r) t := h₁.div hN hN₀.ne'
  have hk : 0 ≤ S.bandScale m t / s := div_nonneg hH.le hs.le
  exact ((contDiff_fst.comp (S.contDiff_bandPhase m)).contDiffAt.prodMk (hN.inv hN₀.ne')).prodMk
    (contDiffAt_const.prodMk ((h₁.div (contDiffAt_const.add h₁)
      (add_pos_of_pos_of_nonneg one_pos hk).ne').prodMk (h₂.div (contDiffAt_const.add h₂)
        (add_pos_of_pos_of_nonneg one_pos (div_nonneg hk hN₀.le)).ne')))

/-- A probe is smooth in the time, the position and the covector where the scale is less than
`e⁻¹`. -/
theorem contDiffAt_bandSumProbe {q : WeylTestAmbient → ℝ} (hq : ContDiff ℝ ∞ q) (m : ℕ) {t : ℝ}
    (ht : S.bandScale m t < Real.exp (-1)) (w : Space × Space) :
    ContDiffAt ℝ ∞ (S.bandSumProbe q m) (t, w) := by
  have hΦ := family_probeLift houter hc hB hEll hq
  obtain ⟨y, ξ⟩ := w
  have hs : 0 < (J ξ)⁻¹ := inv_pos.mpr (japaneseBracket_pos ξ)
  have he : S.bandSumProbe q m = fun p : PT ↦ probeLift Bcomp houter q
      (S.probeCurve m (J ξ)⁻¹ p.1, p.2.1, (J ξ)⁻¹ • p.2.2) :=
    funext fun p ↦ S.probe_eq_lift hc hEll q m hs p.1 p.2.1 p.2.2
  rw [he]
  have hlin : ContDiffAt ℝ ∞ (fun p : PT ↦
      ((S.probeCurve m (J ξ)⁻¹ p.1, p.2.1, (J ξ)⁻¹ • p.2.2) : Param × Space × Space)) (t, y, ξ) :=
    (ContDiffAt.comp (t, y, ξ) (S.contDiffAt_probeCurve m hs ht) contDiffAt_fst).prodMk
      ((contDiff_fst.comp contDiff_snd).contDiffAt.prodMk
        (contDiff_const.fun_smul (contDiff_snd.comp contDiff_snd)).contDiffAt)
  by_cases hy : y ∈ Metric.closedBall (0 : Space) (outer + 1)
  · exact ContDiffAt.comp (t, y, ξ) (g := probeLift Bcomp houter q)
      (hΦ.contDiffAt _ (S.probeCurve_mem m t y ξ hy)) hlin
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [((continuous_fst.comp continuous_snd).continuousAt (x := (t, y, ξ))).eventually
      (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hy)] with p hp
    exact hΦ.eq_zero _ p.2.1 hp _

/-- (8.34) and (8.14): the time derivative of a probe at a fixed unscaled covector has order zero,
uniformly in the member and in the times at which the scale is less than `e⁻¹`. -/
theorem exists_bandSumProbe_time_jets {q : WeylTestAmbient → ℝ} (hq : ContDiff ℝ ∞ q) :
    ∃ C ≥ (0 : ℝ), ∀ m t, S.bandScale m t < Real.exp (-1) →
      VanishCloseBandSumJets 0 C (fun w ↦ deriv (fun r ↦ S.bandSumProbe q m (r, w)) t) := by
  have hΦ := family_probeLift houter hc hB hEll hq
  let X := probeField (2 * Real.pi * rate.1 / L₁, 2 * Real.pi * rate.2 / L₂) δ
  have hΨ := hΦ.flowDeriv Metric.isClosed_closedBall (X := X) (contDiff_probeField _ δ)
  obtain ⟨C, hC, hj⟩ := hΨ.exists_jet_bound (isCompact_probeSet outer)
  refine ⟨C, hC, fun m t ht ↦ ?_⟩
  have hjoint := S.contDiffAt_bandSumProbe hc hB hEll hq m ht
  have hder (w : Space × Space) : deriv (fun r ↦ S.bandSumProbe q m (r, w)) t =
      fderiv ℝ (S.bandSumProbe q m) (t, w) (1, 0) := by
    have h₁ : HasFDerivAt (S.bandSumProbe q m) (fderiv ℝ (S.bandSumProbe q m) (t, w)) (t, w) :=
      ((hjoint w).differentiableAt (by simp)).hasFDerivAt
    have h₂ : HasDerivAt (fun r : ℝ ↦ ((r, w) : PT)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t w)
    exact (HasFDerivAt.comp_hasDerivAt t h₁ h₂).deriv
  refine ⟨contDiff_iff_contDiffAt.mpr fun w ↦ ?_, hC, fun r hr y ξ ↦ ?_⟩
  · simp only [hder]
    have h : ContDiffAt ℝ ∞ (fun p : PT ↦ fderiv ℝ (S.bandSumProbe q m) p (1, 0)) (t, w) :=
      ((hjoint w).fderiv_right (by simp)).clm_apply contDiffAt_const
    exact ContDiffAt.comp w (f := fun w : Space × Space ↦ ((t, w) : PT)) h
      (contDiff_const.prodMk contDiff_id).contDiffAt
  · rw [Real.rpow_zero, mul_one]
    have hξ := japaneseBracket_pos ξ
    have hs : 0 < (J ξ)⁻¹ := inv_pos.mpr hξ
    have he (r : ℝ) (x : Space × Space) : S.bandSumProbe q m (r, x.1, J ξ • x.2) =
        probeLift Bcomp houter q (S.probeCurve m (J ξ)⁻¹ r, x) := by
      rw [S.probe_eq_lift hc hEll q m hs r x.1, inv_smul_smul₀ hξ.ne']
    let e := S.probeCurve m (J ξ)⁻¹ t
    by_cases hy : y ∈ Metric.closedBall (0 : Space) (outer + 1)
    · have hmem := S.probeCurve_mem m t y ξ hy
      have hnear : (fun x : Space × Space ↦
          deriv (fun r ↦ S.bandSumProbe q m (r, x.1, J ξ • x.2)) t) =ᶠ[𝓝 (y, (J ξ)⁻¹ • ξ)]
            fun x ↦ fderiv ℝ (probeLift Bcomp houter q) (e, x) (X e, 0) := by
        have h₁ := ((hΦ.contDiffAt _ hmem).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).eventually (by simp)
        have h₂ : ContinuousAt (fun x : Space × Space ↦ ((e, x) : Param × Space × Space))
          (y, (J ξ)⁻¹ • ξ) := (continuous_const.prodMk continuous_id).continuousAt
        filter_upwards [h₂.eventually h₁] with x hx
        simp only [he]
        exact ((hx.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t
          ((S.hasDerivAt_probeCurve m hs ht).prodMk (hasDerivAt_const t x))).deriv
      rw [(hnear.iteratedFDeriv ℝ r).eq_of_nhds]
      exact hj r hr _ _ hmem
    · have hnear : (fun x : Space × Space ↦
          deriv (fun r ↦ S.bandSumProbe q m (r, x.1, J ξ • x.2)) t) =ᶠ[𝓝 (y, (J ξ)⁻¹ • ξ)]
            fun _ ↦ 0 := by
        filter_upwards [(continuous_fst.continuousAt (x := (y, (J ξ)⁻¹ • ξ))).eventually
          (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hy)] with x hx
        simp only [he, hΦ.eq_zero _ x.1 hx x.2, deriv_const]
      rw [(hnear.iteratedFDeriv ℝ r).eq_of_nhds]
      simpa using hC

end GraphJoinFailureSequence
end NLW
