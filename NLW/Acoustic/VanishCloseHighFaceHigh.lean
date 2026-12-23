module

public import NLW.Acoustic.VanishCloseHighFaceHighField

import all NLW.Acoustic.GraphJoinCurrentReadout
import all NLW.Acoustic.GraphJoinLocalizedBalance
import all NLW.Scalar.WeylPolynomialTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The field `high` of the finite-scale statements

Section 8.7, (8.13) on the face `k = ∞`: the statement on the finite-scale pairings which is used
for the identities on `k = ∞` holds for the failure sequence, under the hypotheses of
`vanishCloseInfiniteApprox_high`. The readout matrices of the transport are uniform limits of smooth
symbols which are zero for small `l`, and the pairings of those symbols converge to their integrals,
which are small by the identity for the sign measures.

* `approx_of_law`: the approximation property from an identity for the sign measures.
* `vanishCloseInfiniteApprox_high`: the field `high` of `VanishCloseInfiniteBalances`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology NNReal

namespace NLW

local notation "RayR" => ResolvedRayPhase Space
local notation "Rad" => highCompactRadius (E := Space)
local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

private theorem readout_entry (r s : ℝ) (i j : Fin 2) : graphJoinCurrentReadoutMatrix r s i j =
    ((r / 2 : ℝ) : ℂ) * (1 : Mat₂) i j + (s : ℂ) * hillCurrentMatrix i j := by
  unfold graphJoinCurrentReadoutMatrix
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]

/-- Entries of two readout matrices are as close as their arguments. -/
private theorem readout_close {r r' s s' ε : ℝ} (hr : |r - r'| ≤ ε) (hs : |s - s'| ≤ ε)
    (i j : Fin 2) : ‖graphJoinCurrentReadoutMatrix r s i j -
      graphJoinCurrentReadoutMatrix r' s' i j‖ ≤ 2 * ε := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans hr
  have he : graphJoinCurrentReadoutMatrix r s i j - graphJoinCurrentReadoutMatrix r' s' i j =
      (((r - r') / 2 : ℝ) : ℂ) * (1 : Mat₂) i j + ((s - s' : ℝ) : ℂ) * hillCurrentMatrix i j := by
    rw [readout_entry, readout_entry]
    push_cast
    ring
  have h₁ : ‖(1 : Mat₂) i j‖ ≤ 1 := by
    rw [Matrix.one_apply]
    split_ifs <;> simp
  have h₂ : |(r - r') / 2| ≤ ε := by
    rw [abs_div, abs_two]
    linarith only [hr, abs_nonneg (r - r')]
  rw [he, two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) h₁).trans h₂
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact (mul_le_of_le_one_right (abs_nonneg _) (norm_hillCurrentMatrix_entry_le_one i j)).trans hs

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a₀ outer : ℝ} {ho : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a₀ outer ho rate L₁ L₂ Bcomp F g)

/-- The limit of the pairings with a readout matrix of smooth functions. -/
private theorem tendsto_readout_pairing {q p : WeylTestAmbient → ℝ} (hq : ContDiff ℝ ∞ q)
    (hp : ContDiff ℝ ∞ p) :
    Tendsto (fun m ↦ (S.vanishClosePairing (fun x ↦ graphJoinCurrentReadoutMatrix (q x) (p x)) m).re)
      atTop (𝓝 ((∫ x : Carrier outer, q x ∂(S.μPlus + S.μMinus)) +
        ((∫ x : Carrier outer, p x ∂S.μPlus) - ∫ x : Carrier outer, p x ∂S.μMinus))) := by
  have := S.isFiniteMeasure_plus
  have := S.isFiniteMeasure_minus
  have hQ (i j : Fin 2) : ContDiff ℝ ∞ fun x ↦ graphJoinCurrentReadoutMatrix (q x) (p x) i j := by
    simp only [readout_entry]
    exact ((Complex.ofRealCLM.contDiff.comp (hq.div_const 2)).mul contDiff_const).add
      ((Complex.ofRealCLM.contDiff.comp hp).mul contDiff_const)
  have h := (Complex.continuous_re.tendsto _).comp (S.tendsto_vanishClosePairing hQ)
  have hR (μ : Measure (Carrier outer)) : logFaceRescaledMeasure μ univ id (fun _ ↦ 1) = μ := by
    unfold logFaceRescaledMeasure
    rw [Measure.restrict_univ, Measure.map_id]
    simp only [ENNReal.coe_one]
    exact withDensity_one
  have hi {v : WeylTestAmbient → ℝ} (hv : ContDiff ℝ ∞ v) :
      Integrable (fun x : Carrier outer ↦ v x) (S.μPlus + S.μMinus) :=
    (hv.continuous.comp continuous_subtypeVal).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h₁ : Integrable (fun x : Carrier outer ↦ q x)
      (logFaceRescaledMeasure (S.μPlus + S.μMinus) univ id fun _ ↦ 1) := by
    rw [hR]
    exact hi hq
  have h₂ : Integrable (fun x : Carrier outer ↦ p x)
      (logFaceRescaledMeasure (S.μPlus + S.μMinus) univ id fun _ ↦ 1) := by
    rw [hR]
    exact hi hp
  have key := S.rescaled_trace_eq_signed_readouts univ (e := id) measurable_id (fun _ ↦ 1) h₁ h₂
  simp only [hR] at key
  rw [← key]
  exact h

/-- Functions on the carrier which are continuous on the unit directions, zero for `l ≤ l₀` and
independent of the slot of `k`, and satisfy the signed identity, have readout matrices with the
approximation property on `k = ∞`. -/
theorem approx_of_law {r s : WeylTestAmbient → ℝ}
    (hr : ContinuousOn r (highUnitCarrier (outer + 1)))
    (hs : ContinuousOn s (highUnitCarrier (outer + 1)))
    (hr₁ : ∀ p y d u l, r (p, y, d, (u, l)) = r (p, y, d, (1, l)))
    (hs₁ : ∀ p y d u l, s (p, y, d, (u, l)) = s (p, y, d, (1, l))) {l₀ : ℝ} (hl₀ : 0 < l₀)
    (hr₀ : ∀ x ∈ highUnitCarrier (outer + 1), x.2.2.2.2 ≤ l₀ → r x = 0)
    (hs₀ : ∀ x ∈ highUnitCarrier (outer + 1), x.2.2.2.2 ≤ l₀ → s x = 0)
    (hlaw : ((∫ x : Carrier outer, r x ∂S.μPlus) + ∫ x : Carrier outer, r x ∂S.μMinus) +
      ((∫ x : Carrier outer, s x ∂S.μPlus) - ∫ x : Carrier outer, s x ∂S.μMinus) = 0) :
    S.VanishCloseInfiniteApprox fun x ↦ graphJoinCurrentReadoutMatrix (r x) (s x) := by
  have := S.isFiniteMeasure_plus
  have := S.isFiniteMeasure_minus
  refine ⟨0, fun η hη K ↦ ?_⟩
  let m₀ := S.μPlus.real univ + S.μMinus.real univ
  have hm₀ : 0 ≤ m₀ := add_nonneg measureReal_nonneg measureReal_nonneg
  let ε := η / (8 * (m₀ + 1))
  have hε : 0 < ε := by positivity
  have hεη : 4 * ε ≤ η := by
    have h : ε * (8 * (m₀ + 1)) = η := div_mul_cancel₀ _ (by positivity)
    nlinarith only [h, hε, mul_nonneg hε.le hm₀]
  obtain ⟨q, hq, -, hq₀, hqr⟩ := exists_high_test_approx hr hr₁ hl₀ hr₀ (χ := fun _ ↦ 1)
    continuous_const (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
    (fun _ _ h ↦ absurd h one_ne_zero) hε
  obtain ⟨p, hp, -, hp₀, hps⟩ := exists_high_test_approx hs hs₁ hl₀ hs₀ (χ := fun _ ↦ 1)
    continuous_const (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
    (fun _ _ h ↦ absurd h one_ne_zero) hε
  have hmem (x : Carrier outer) (hx : ‖x.val.2.2.1‖ = 1) : x.val ∈ highUnitCarrier (outer + 1) :=
    ⟨x.property.1, x.property.2.1, mem_sphere_zero_iff_norm.mpr hx, x.property.2.2.2⟩
  refine ⟨fun x ↦ graphJoinCurrentReadoutMatrix (q x) (p x), fun i j ↦ ?_, fun x hx _ i j ↦ ?_,
    fun x _ hf i j ↦ ?_, ?_⟩
  · simp only [readout_entry]
    exact ((Complex.ofRealCLM.contDiff.comp (hq.div_const 2)).mul contDiff_const).add
      ((Complex.ofRealCLM.contDiff.comp hp).mul contDiff_const)
  · exact (readout_close ((hqr _ (hmem x hx)).2 rfl) ((hps _ (hmem x hx)).2 rfl) i j).trans (by
      linarith only [hεη])
  · have hl : x.val.2.2.2.2 ≤ l₀ / 2 := by
      rw [show x.val.2.2.2.2 = 0 from hf.1]
      exact (half_pos hl₀).le
    have hz : graphJoinCurrentReadoutMatrix (q x) (p x) i j = 0 := by
      rw [readout_entry, hq₀ _ hl, hp₀ _ hl]
      simp
    exact ⟨le_of_eq ((congrArg norm hz).trans norm_zero), fun _ ↦ hz⟩
  · -- the limit of the pairings is small
    have hclose {v w : WeylTestAmbient → ℝ} (hv : ContDiff ℝ ∞ v)
        (hw : ContinuousOn w (highUnitCarrier (outer + 1)))
        (h : ∀ x ∈ highUnitCarrier (outer + 1), |v x - w x| ≤ 2 * ε) {μ : Measure (Carrier outer)}
        [IsFiniteMeasure μ] (hd : ∀ᵐ x ∂μ, ‖x.val.2.2.1‖ = 1) :
        |(∫ x : Carrier outer, v x ∂μ) - ∫ x : Carrier outer, w x ∂μ| ≤ 2 * ε * μ.real univ := by
      have hvi : Integrable (fun x : Carrier outer ↦ v x) μ :=
        (hv.continuous.comp continuous_subtypeVal).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hS : MeasurableSet {x : Carrier outer | x.val ∈ highUnitCarrier (outer + 1)} :=
        ((isCompact_highUnitCarrier _).isClosed.preimage continuous_subtypeVal).measurableSet
      have hwm : AEStronglyMeasurable (fun x : Carrier outer ↦ w x) μ := by
        have h' : ContinuousOn (fun x : Carrier outer ↦ w x)
            {x : Carrier outer | x.val ∈ highUnitCarrier (outer + 1)} :=
          hw.comp continuous_subtypeVal.continuousOn fun x hx ↦ hx
        have h₂ := h'.aestronglyMeasurable (μ := μ) hS
        rwa [Measure.restrict_eq_self_of_ae_mem (hd.mono fun x hx ↦ hmem x hx)] at h₂
      have hae : ∀ᵐ x ∂μ, ‖v x.val - w x.val‖ ≤ 2 * ε := hd.mono fun x hx ↦ h _ (hmem x hx)
      have hdi : Integrable (fun x : Carrier outer ↦ v x - w x) μ :=
        Integrable.of_bound (hvi.aestronglyMeasurable.sub hwm) _ hae
      have hwi : Integrable (fun x : Carrier outer ↦ w x) μ :=
        (hvi.sub hdi).congr (.of_forall fun x ↦ sub_sub_cancel (v x) (w x))
      rw [← integral_sub hvi hwi]
      exact norm_integral_le_of_norm_le_const hae
    obtain ⟨hdP, hdM⟩ := ae_add_measure_iff.mp S.vanishClose_ae_unit_direction
    have hq' : ∀ x ∈ highUnitCarrier (outer + 1), |q x - r x| ≤ 2 * ε := fun x hx ↦ (hqr x hx).2 rfl
    have hp' : ∀ x ∈ highUnitCarrier (outer + 1), |p x - s x| ≤ 2 * ε := fun x hx ↦ (hps x hx).2 rfl
    have e₁ := abs_le.mp (hclose hq hr hq' hdP)
    have e₂ := abs_le.mp (hclose hq hr hq' hdM)
    have e₃ := abs_le.mp (hclose hp hs hp' hdP)
    have e₄ := abs_le.mp (hclose hp hs hp' hdM)
    have hqi (μ : Measure (Carrier outer)) [IsFiniteMeasure μ] :
        Integrable (fun x : Carrier outer ↦ q x) μ :=
      (hq.continuous.comp continuous_subtypeVal).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hlim := S.tendsto_readout_pairing hq hp
    rw [integral_add_measure (hqi S.μPlus) (hqi S.μMinus)] at hlim
    have hbound : |((∫ x : Carrier outer, q x ∂S.μPlus) + ∫ x : Carrier outer, q x ∂S.μMinus) +
        ((∫ x : Carrier outer, p x ∂S.μPlus) - ∫ x : Carrier outer, p x ∂S.μMinus)| < η := by
      have hsum : 4 * ε * m₀ ≤ η / 2 := by
        have h : ε * (8 * (m₀ + 1)) = η := div_mul_cancel₀ _ (by positivity)
        nlinarith only [h, hε]
      have hm : m₀ = S.μPlus.real univ + S.μMinus.real univ := rfl
      rw [hm] at hsum
      rw [abs_lt]
      constructor <;> linarith only [e₁.1, e₁.2, e₂.1, e₂.2, e₃.1, e₃.2, e₄.1, e₄.2, hlaw, hsum, hη]
    exact (hlim.abs.eventually (gt_mem_nhds hbound)).mono fun _ h ↦ h.le

variable {S} {L : GraphJoinPlateauLimitSymbols (outer + 1)} {M κ κc : ℝ}

/-- Section 8.7, (8.13) on the face `k = ∞`: the field `high` of `VanishCloseInfiniteBalances` holds
for the failure sequence, with the damping `δ`, the shift `cStar` and any factor `τ` between the
slot and the relative magnitude. The tests are smooth, compactly supported in `l > 0`, and may be
nonzero at `l = ∞`. The hypotheses are those on the coefficients (values of the symbols of finite
regularity, uniform jets, energy bounds), on the background, the facts on the signed modes, and
signs of the constants. -/
theorem vanishCloseInfiniteApprox_high (hL : S.VanishCloseHighCoefficients L M κ)
    (hS : S.VanishCloseHighModes κc) {K : Set Space} (hG : S.VanishCloseHighBackground K)
    (hδ : 0 < δ) (hc₀ : 0 ≤ c₀) (hκ : 0 < κ) (hM : 0 ≤ M) {τ : ℝ} (hτ : 0 < τ) {f : RayR → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ {x | 0 < Rad x}) :
    S.VanishCloseInfiniteApprox fun x ↦ graphJoinCurrentReadoutMatrix
      (vanishCloseHighTransport L δ S.cStar f (S.vanishCloseInfiniteState L τ x) 0)
      (vanishCloseHighTransport L δ S.cStar f (S.vanishCloseInfiniteState L τ x) 1 -
        vanishCloseHighTransport L δ S.cStar f (S.vanishCloseInfiniteState L τ x) 0) := by
  have hc : 0 < τ / (2 * Real.pi) := div_pos hτ Real.two_pi_pos
  obtain ⟨r₀, hr₀, hfr, -⟩ := exists_highCutoff_test ho hf hfc hfs
  obtain ⟨D⟩ := nonempty_highLimitData L hL.symbols.frozen δ hS.smooth.continuous hS.κ_pos
    hS.elliptic hκ (M := M) hc hr₀
  let Ψr := highChartRoot (τ / (2 * Real.pi)) f
  let Ψs := highChartSlow (τ / (2 * Real.pi)) L.Ω δ S.cStar f
  let r := highCarrierLimit L δ Bcomp Ψr D.l₀
  let s₀ := highCarrierLimit L δ Bcomp Ψs D.l₀
  let s (w : WeylTestAmbient) : ℝ := -s₀ w
  have hz (g : HighChart) (hg : g.radius (τ / (2 * Real.pi)) < r₀) : Ψr g = 0 ∧ Ψs g = 0 := by
    refine VanishCloseHighTest.chart_zero L.Ω δ S.cStar (hfr _ hg) ?_
    have h : f =ᶠ[𝓝 (g.point (τ / (2 * Real.pi)))] fun _ ↦ 0 := by
      filter_upwards [(continuous_snd.snd.fst : Continuous fun q : RayR ↦
        q.2.2.1).continuousAt.eventually (gt_mem_nhds hg)] with q' hq'
      exact hfr q' hq'
    rw [h.fderiv_eq]
    exact fderiv_const_apply 0
  have hrc : ContinuousOn r (highUnitCarrier (outer + 1)) := continuousOn_highCarrierLimit D
    (fun g hg ↦ (contDiffAt_highChartRoot hg hf).continuousAt) (fun g hg ↦ (hz g hg).1) hc
  have hsc : ContinuousOn s₀ (highUnitCarrier (outer + 1)) := continuousOn_highCarrierLimit D
    (fun g hg ↦ (contDiffAt_highChartSlow hg hf L.Ω δ S.cStar).continuousAt)
    (fun g hg ↦ (hz g hg).2) hc
  have hpt (x : Carrier outer) (hx : ‖x.val.2.2.1‖ = 1) :=
    highCarrierLimit_eq_transport (S := S) hL.symbols.frozen hS.κ_pos hS.elliptic hτ D hfr S.cStar x hx
  have hrp (x : Carrier outer) (hx : ‖x.val.2.2.1‖ = 1) : r x =
      vanishCloseHighTransport L δ S.cStar f (S.vanishCloseInfiniteState L τ x) 0 := (hpt x hx).1
  have hsp (x : Carrier outer) (hx : ‖x.val.2.2.1‖ = 1) : s x =
      vanishCloseHighTransport L δ S.cStar f (S.vanishCloseInfiniteState L τ x) 1 -
        vanishCloseHighTransport L δ S.cStar f (S.vanishCloseInfiniteState L τ x) 0 :=
    (congrArg Neg.neg (hpt x hx).2).trans (neg_neg _)
  obtain ⟨hdP, hdM⟩ := ae_add_measure_iff.mp S.vanishClose_ae_unit_direction
  have hlaw := highCarrier_law hL hS hG hδ hc₀ hκ hM hτ hf hfc hfs
  dsimp only at hlaw
  rw [← integral_congr_ae (hdP.mono hrp), ← integral_congr_ae (hdM.mono hrp),
    ← integral_congr_ae (hdP.mono hsp), ← integral_congr_ae (hdM.mono hsp)] at hlaw
  obtain ⟨C, h⟩ := S.approx_of_law hrc hsc.neg (fun p y d u l ↦ rfl) (fun p y d u l ↦ rfl) D.l₀_pos
    (fun x _ hx ↦ highCarrierLimit_zero D Ψr hx) (fun x _ hx ↦ by
      change -s₀ x = 0
      rw [show s₀ x = 0 from highCarrierLimit_zero D Ψs hx, neg_zero]) hlaw
  refine ⟨C, fun η hη K ↦ ?_⟩
  obtain ⟨Q, h₁, h₂, h₃, h₄⟩ := h η hη K
  refine ⟨Q, h₁, fun x hx hface i j ↦ ?_, h₃, h₄⟩
  have he := congrArg₂ graphJoinCurrentReadoutMatrix (hrp x hx) (hsp x hx)
  exact (congrArg (fun A : Mat₂ ↦ ‖Q x.val i j - A i j‖) he).symm.le.trans (h₂ x hx hface i j)

end GraphJoinFailureSequence

end NLW
