module

public import NLW.Scalar.AdjointWindowError
public import NLW.Scalar.AdjointWindowNorms
import all NLW.Scalar.AdjointPair
import all NLW.Scalar.LevelTimeCutoff
import all NLW.Scalar.AdjointWindowNorms
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! # Variable-shift coercivity for the scalar adjoint

Average the frozen estimates over the window centers and absorb the freezing error.
-/

public section

noncomputable section

namespace NLW

open MeasureTheory Filter Set
open scoped ContDiff Topology

variable {n : ℕ}

local notation "CT" => ScalarCoordinates n
local notation "FT" => ℝ × EuclideanSpace ℝ (Fin n)
local notation "N₂" => scalarL2Norm

/-- The variable-shift residual of a smooth compact test is square integrable. -/
theorem memLp_scalarTimeShiftedOperator
    {B : Fin n → CT → ℝ} {g : Fin n → Fin n → CT → ℝ} {V : CT → ℝ}
    {c : ℝ → ℝ} {w : CT → ℂ} (hB : ∀ i, ContDiff ℝ ∞ (B i))
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hV : Continuous V)
    (hc : ContDiff ℝ 1 c) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) :
    MemLp (scalarTimeShiftedOperator B g V c w) 2 := by
  let D := scalarTransport B w
  let b : CT → ℝ := c ∘ Prod.fst
  let q : CT → ℝ := fun x ↦ c x.1 ^ 2 + deriv c x.1
  have ht : IsTest w := ⟨hw, hwc⟩
  have hd : IsTest D := isTest_transport hB ht
  have hd₂ := isTest_transport hB hd
  have hg₂ := isTest_divergence hg ht
  have hq : Continuous q :=
    ((hc.continuous.comp continuous_fst).pow 2).add
      ((hc.continuous_deriv le_rfl).comp continuous_fst)
  have hb : Continuous ((2 : ℝ) • b) := continuous_const.smul (hc.continuous.comp continuous_fst)
  have he : scalarTimeShiftedOperator B g V c w =
      scalarTransport B D + ((2 : ℝ) • b) • D + q • w + scalarDivergenceOperator g w + V • w := by
    funext x
    have hcd := hc.differentiable one_ne_zero
    have hwd := hw.differentiable (by simp) x
    have hcw : DifferentiableAt ℝ (fun y : CT ↦ c y.1 • w y) x :=
      ((hcd x.1).comp x differentiableAt_fst).smul hwd
    have hBd := fun i ↦ (hB i).differentiable (by simp) x
    change scalarTransport B (fun y ↦ D y + c y.1 • w y) x +
      c x.1 • (D x + c x.1 • w x) + scalarDivergenceOperator g w x + V x • w x = _
    rw [scalarTransport_add_at hBd (hd.1.differentiable (by simp) x) hcw,
      scalarTransport_time_smul hBd (hcd x.1) hwd]
    simp only [D, b, q, Pi.add_apply, Pi.smul_apply', Pi.smul_apply,
      Function.comp_apply, smul_add, smul_smul, add_smul, pow_two]
    module
  rw [he]
  exact ((((hd₂.1.continuous.memLp_of_hasCompactSupport hd₂.2).add
    ((hb.smul hd.1.continuous).memLp_of_hasCompactSupport hd.2.smul_left)).add
    ((hq.smul hw.continuous).memLp_of_hasCompactSupport hwc.smul_left)).add
    (hg₂.1.continuous.memLp_of_hasCompactSupport hg₂.2)).add
    ((hV.smul hw.continuous).memLp_of_hasCompactSupport hwc.smul_left)

/-- The inverse-scale multiplier with the closed sharp frequency cutoff is in L². -/
theorem memLp_adjointLowMultiplier {H : ℝ → ℝ} (hH : ContDiff ℝ ∞ H)
    (hpos : ∀ a, 0 < H a) {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w) :
    MemLp (fun z : FT ↦ (if H z.1 * scalarBracketFrequency z.2 ≤ 2 then (H z.1)⁻¹ else 0) •
      scalarSpatialFourier w z) 2 := by
  let f : CT → ℂ := fun x ↦ (H x.1)⁻¹ • w x
  let A : Set FT := {z | H z.1 * scalarBracketFrequency z.2 ≤ 2}
  have hfs : ContDiff ℝ ∞ f := ((hH.inv (fun a ↦ (hpos a).ne')).comp contDiff_fst).smul hw
  have hfc : HasCompactSupport f := hwc.smul_left (f := fun x : CT ↦ (H x.1)⁻¹)
  have hf : MemLp (scalarSpatialFourier f) 2 :=
    (memLp_two_iff_integrable_sq_norm
      (measurable_scalarSpatialFourier hfs.continuous).aestronglyMeasurable).2
      (integral_spatialFourier_sq hfs hfc).1
  have hA : MeasurableSet A := measurableSet_le
    ((hH.continuous.comp continuous_fst).mul (by unfold scalarBracketFrequency; fun_prop)).measurable
    measurable_const
  convert hf.indicator hA.nullMeasurableSet using 1
  funext z
  by_cases hz : H z.1 * scalarBracketFrequency z.2 ≤ 2
  · rw [ite_eq_left hz, indicator_of_mem (show z ∈ A from hz)]
    exact (scalarSpatialFourier_time_smul (fun a ↦ (H a)⁻¹) w z).symm
  · rw [ite_eq_right hz, zero_smul, indicator_of_notMem (show z ∉ A from hz)]

private theorem center_sq_integrable {X : Type*} [MeasureSpace X] [SFinite (volume : Measure X)]
    {r : ℝ × X → ℂ} (hr : MemLp r 2 (volume.prod volume)) :
    Integrable (fun s ↦ N₂ (fun x ↦ r (s, x)) ^ 2) := by
  simp_rw [l2_sq]
  exact (hr.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).integral_prod_left

private theorem window_memLp {X : Type*} [MeasureSpace X] [SFinite (volume : Measure X)]
    {f : ℝ × X → ℂ} (hf : MemLp f 2) (j : ℕ) {L : ℝ} (hL : 0 < L) :
    MemLp (fun p : ℝ × (ℝ × X) ↦
      iteratedDeriv j (normalizedShiftWindow L p.1) p.2.1 • f p.2) 2 (volume.prod volume) :=
  (memLp_two_iff_integrable_sq_norm
    (measurable_windowDeriv_smul hf.aestronglyMeasurable j L)).2
      (integrable_windowDeriv_sq hf j hL)

private theorem window_center_norm_sq_integrable {X : Type*} [MeasureSpace X]
    [SFinite (volume : Measure X)] {f : ℝ × X → ℂ} (hf : MemLp f 2) {L : ℝ} (hL : 0 < L) :
    Integrable (fun s ↦ N₂ (fun x ↦ normalizedShiftWindow L s x.1 • f x) ^ 2) := by
  simpa only [iteratedDeriv_zero] using center_sq_integrable (window_memLp hf 0 hL)

private theorem lpNorm_two_eq_sqrt {X E : Type*} [MeasureSpace X] [NormedAddCommGroup E]
    {f : X → E} (hf : AEStronglyMeasurable f volume) :
    lpNorm f 2 volume = Real.sqrt (∫ x, ‖f x‖ ^ 2) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) hf,
    show ENNReal.toReal 2 = 2 by norm_num, Real.sqrt_eq_rpow, one_div]
  simp only [Real.rpow_two]

private theorem averaged_le {u v q : ℝ → ℝ}
    (hu : Integrable (fun s ↦ u s ^ 2)) (hv : Integrable (fun s ↦ v s ^ 2))
    (hq : Integrable (fun s ↦ q s ^ 2))
    (hu₀ : ∀ s, 0 ≤ u s) (hv₀ : ∀ s, 0 ≤ v s) (hq₀ : ∀ s, 0 ≤ q s)
    {C L : ℝ} (hC : 0 ≤ C) (hle : ∀ s, u s ≤ C * (v s + q s)) :
    Real.sqrt ((∫ s, u s ^ 2) / L) ≤
      C * (Real.sqrt ((∫ s, v s ^ 2) / L) + Real.sqrt ((∫ s, q s ^ 2) / L)) := by
  have hmem {f : ℝ → ℝ} (hf : Integrable (fun s ↦ f s ^ 2)) (hf₀ : ∀ s, 0 ≤ f s) :
      MemLp f 2 := by
    have hm : AEStronglyMeasurable f volume := by
      simpa only [Real.sqrt_sq (hf₀ _)] using
        Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable
    exact (memLp_two_iff_integrable_sq_norm hm).2
      (by simpa only [Real.norm_of_nonneg (hf₀ _)] using hf)
  have hu₂ := hmem hu hu₀
  have hv₂ := hmem hv hv₀
  have hq₂ := hmem hq hq₀
  have h := (lpNorm_mono_real ((hv₂.add hq₂).const_mul C) (f := u) fun s ↦ by
    simpa only [Real.norm_of_nonneg (hu₀ s), Pi.mul_apply, Pi.add_apply] using hle s)
  have hadd := lpNorm_add_le hv₂ (g := q) (by norm_num)
  change lpNorm u 2 volume ≤ lpNorm (C • (v + q)) 2 volume at h
  rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hC] at h
  have hn := h.trans (mul_le_mul_of_nonneg_left hadd hC)
  rw [lpNorm_two_eq_sqrt hu₂.aestronglyMeasurable, lpNorm_two_eq_sqrt hv₂.aestronglyMeasurable,
    lpNorm_two_eq_sqrt hq₂.aestronglyMeasurable] at hn
  simp_rw [Real.norm_of_nonneg (hu₀ _), Real.norm_of_nonneg (hv₀ _),
    Real.norm_of_nonneg (hq₀ _)] at hn
  rw [Real.sqrt_div (integral_nonneg fun _ ↦ sq_nonneg _),
    Real.sqrt_div (integral_nonneg fun _ ↦ sq_nonneg _),
    Real.sqrt_div (integral_nonneg fun _ ↦ sq_nonneg _), ← add_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hn (Real.sqrt_nonneg _)

/-- A center-wise bound on the three localized norms gives an averaged bound
with the original sharp low-frequency term. -/
theorem adjointLargeNorm_le_of_window_estimates
    {H : ℝ → ℝ} (hH : ContDiff ℝ ∞ H) (hpos : ∀ a, 0 < H a)
    {w : CT → ℂ} (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    {L C : ℝ} (hL : 0 < L) (hC : 0 ≤ C) {r : ℝ × CT → ℂ} (hr : MemLp r 2)
    (hfreeze : ∀ s, adjointLargeNorm H (adjointWindowTest L s w) ≤
      C * (N₂ (fun x ↦ r (s, x)) + adjointLowNorm H (adjointWindowTest L s w))) :
    adjointLargeNorm H w ≤ 3 * C * (adjointWindowNorm L r + adjointLowNorm H w) := by
  let v (s : ℝ) := adjointWindowTest L s w
  let R (s : ℝ) := N₂ (fun x ↦ r (s, x))
  let Q (s : ℝ) := adjointLowNorm H (v s)
  have hR : Integrable (fun s ↦ R s ^ 2) :=
    center_sq_integrable (by simpa only [Measure.volume_eq_prod ℝ CT] using hr)
  have hQ : Integrable (fun s ↦ Q s ^ 2) := by
    simp only [Q, v, adjointLowNorm, adjointLowMultiplier_window]
    exact window_center_norm_sq_integrable (memLp_adjointLowMultiplier hH hpos hw hwc) hL
  have hB : Integrable (fun s ↦ adjointBracketNorm (v s) ^ 2) := by
    simp only [v, adjointBracketNorm, scalarSpatialFourier_adjointWindowTest]
    simp_rw [smul_comm (scalarBracketFrequency _) (normalizedShiftWindow _ _ _)]
    exact window_center_norm_sq_integrable (scalarBracketFrequency_plancherel hw hwc).1 hL
  have hI : Integrable (fun s ↦ adjointInverseScaleNorm H (v s) ^ 2) := by
    let f (x : CT) := (H x.1)⁻¹ • w x
    have hf : MemLp f 2 :=
      (((hH.continuous.inv₀ fun a ↦ (hpos a).ne').comp continuous_fst).smul
        hw.continuous).memLp_of_hasCompactSupport hwc.smul_left
    simp only [v, adjointInverseScaleNorm, adjointWindowTest]
    simp_rw [smul_comm ((H _)⁻¹) (normalizedShiftWindow _ _ _)]
    exact window_center_norm_sq_integrable hf hL
  have hD : Integrable (fun s ↦ N₂ (scalarTimeDeriv (v s)) ^ 2) := by
    have htest : IsTest w := ⟨hw, hwc⟩
    have hd : IsTest (scalarTimeDeriv w) := htest.direction _
    have hd₂ := hd.1.continuous.memLp_of_hasCompactSupport (μ := volume) (p := (2 : ENNReal)) hd.2
    have hw₂ := hw.continuous.memLp_of_hasCompactSupport (μ := volume) (p := (2 : ENNReal)) hwc
    have hsum := (window_memLp hd₂ 0 hL).add (window_memLp hw₂ 1 hL)
    simp only [iteratedDeriv_zero, iteratedDeriv_one] at hsum
    have he (s : ℝ) : scalarTimeDeriv (v s) =
        (fun x ↦ normalizedShiftWindow L s x.1 • scalarTimeDeriv w x +
          deriv (normalizedShiftWindow L s) x.1 • w x) := by
      funext x
      exact scalarTimeDeriv_adjointWindowTest (hw.differentiable (by simp)) L s x
    simp_rw [he]
    exact center_sq_integrable hsum
  have avg {u : ℝ → ℝ} (hui : Integrable (fun s ↦ u s ^ 2)) (hu₀ : ∀ s, 0 ≤ u s)
      (hle : ∀ s, u s ≤ adjointLargeNorm H (v s)) :
      Real.sqrt ((∫ s, u s ^ 2) / L) ≤ C * (adjointWindowNorm L r + adjointLowNorm H w) := by
    have ha := averaged_le (L := L) hui hR hQ hu₀ (fun _ ↦ Real.sqrt_nonneg _) (fun _ ↦ Real.sqrt_nonneg _) hC
      (fun s ↦ (hle s).trans (hfreeze s))
    rwa [← adjointWindowNorm_eq_integral hr, show (∫ s, Q s ^ 2) / L = adjointLowNorm H w ^ 2
      from adjointLowNorm_window_average hH hpos hw hwc hL,
      Real.sqrt_sq (show 0 ≤ adjointLowNorm H w from Real.sqrt_nonneg _)] at ha
  have hb := avg hB (fun _ ↦ Real.sqrt_nonneg _) fun s ↦ by
    unfold adjointLargeNorm
    exact le_add_of_nonneg_right (by
      exact add_nonneg (show 0 ≤ N₂ (scalarTimeDeriv (v s)) from Real.sqrt_nonneg _)
        (show 0 ≤ adjointInverseScaleNorm H (v s) from Real.sqrt_nonneg _)) |>.trans_eq (by abel)
  have hi := avg hI (fun _ ↦ Real.sqrt_nonneg _) fun s ↦
    le_add_of_nonneg_left (add_nonneg
      (show 0 ≤ adjointBracketNorm (v s) from Real.sqrt_nonneg _)
      (show 0 ≤ N₂ (scalarTimeDeriv (v s)) from Real.sqrt_nonneg _))
  have hd := avg hD (fun _ ↦ Real.sqrt_nonneg _) fun s ↦ by
    unfold adjointLargeNorm
    linarith only [show 0 ≤ adjointBracketNorm (v s) from Real.sqrt_nonneg _,
      show 0 ≤ adjointInverseScaleNorm H (v s) from Real.sqrt_nonneg _]
  change Real.sqrt ((∫ s, adjointBracketNorm (adjointWindowTest L s w) ^ 2) / L) ≤ _ at hb
  change Real.sqrt ((∫ s, adjointInverseScaleNorm H (adjointWindowTest L s w) ^ 2) / L) ≤ _ at hi
  change Real.sqrt ((∫ s, N₂ (scalarTimeDeriv (adjointWindowTest L s w)) ^ 2) / L) ≤ _ at hd
  rw [adjointBracketNorm_window_average hw hwc hL,
    Real.sqrt_sq (show 0 ≤ adjointBracketNorm w from Real.sqrt_nonneg _)] at hb
  rw [adjointInverseScaleNorm_window_average hH.continuous hpos hw.continuous hwc hL,
    Real.sqrt_sq (show 0 ≤ adjointInverseScaleNorm H w from Real.sqrt_nonneg _)] at hi
  rw [scalarTimeDeriv_window_average hw hwc hL] at hd
  have htime : N₂ (scalarTimeDeriv w) ≤ C * (adjointWindowNorm L r + adjointLowNorm H w) := by
    rw [← Real.sqrt_sq (show 0 ≤ N₂ (scalarTimeDeriv w) from Real.sqrt_nonneg _)]
    refine (Real.sqrt_le_sqrt (le_add_of_nonneg_right ?_)).trans hd
    exact mul_nonneg (div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  unfold adjointLargeNorm
  linarith only [hb, hi, htime]

private theorem adjointWindowNorm_add_le {L : ℝ} {f g : ℝ × CT → ℂ}
    (hf : MemLp f 2) (hg : MemLp g 2) :
    adjointWindowNorm L (f + g) ≤ adjointWindowNorm L f + adjointWindowNorm L g := by
  unfold adjointWindowNorm
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  rw [scalarL2Norm, ← lpNorm_two_eq_sqrt (hf.add hg).aestronglyMeasurable,
    scalarL2Norm, ← lpNorm_two_eq_sqrt hf.aestronglyMeasurable,
    scalarL2Norm, ← lpNorm_two_eq_sqrt hg.aestronglyMeasurable]
  exact lpNorm_add_le hf (by norm_num)

variable {T : ℝ}

/-- The adjoint on evaluated profiles with a time-dependent shift. -/
@[expose] def AdjointProfiles.variableOperator (F : AdjointProfiles n T) (δ : ℝ)
    (Ω : Fin 2 → ℝ) (ε h : ℝ) (θ : Fin 2 → AddCircle T) (c : ℝ → ℝ) (w : CT → ℂ) :
    CT → ℂ :=
  scalarTimeShiftedOperator (F.B δ Ω ε h θ) (F.b δ Ω ε h θ)
    (fun x ↦ (carrierScale h δ x.1)⁻¹ ^ 2 * F.V₀ δ h x.1 + F.W₀ δ Ω ε h θ x) c w

/-- The normalized average of the localized variable residual equals its physical norm. -/
private theorem window_residual_norm {L : ℝ} (hL : 0 < L) {f : CT → ℂ}
    (hf : MemLp f 2) :
    MemLp (fun p : ℝ × CT ↦ normalizedShiftWindow L p.1 p.2.1 • f p.2) 2 ∧
    adjointWindowNorm L (fun p : ℝ × CT ↦ normalizedShiftWindow L p.1 p.2.1 • f p.2) =
      N₂ f := by
  have hm : MemLp (fun p : ℝ × CT ↦ normalizedShiftWindow L p.1 p.2.1 • f p.2) 2 := by
    rw [Measure.volume_eq_prod ℝ CT]
    simpa only [iteratedDeriv_zero] using window_memLp hf 0 hL
  refine ⟨hm, ?_⟩
  rw [adjointWindowNorm_eq_integral hm]
  change Real.sqrt ((∫ s, N₂ (adjointWindowTest L s f) ^ 2) / L) = _
  rw [scalarL2Norm_window_average hf hL, Real.sqrt_sq (show 0 ≤ N₂ f from Real.sqrt_nonneg _)]

/-- A uniform frozen estimate transfers to variable shifts at the same scale threshold.
The window width is `max 1 (12 * C₀ * C_E)`, and the derivative threshold is
`(12 * C₀ * C_E * (L + 1))⁻¹` for that width `L`. -/
theorem AdjointProfiles.large_variable_coercivity_of_constant
    (F : AdjointProfiles n T) {δ : ℝ} {Ω : Fin 2 → ℝ} {ε K c₀ c₁ η C₀ : ℝ}
    (U : Set (Fin n → ℝ)) (hF : F.EnergyBounds δ Ω ε K) (hC₀ : 0 < C₀)
    (frozen : ∀ h > 0, ∀ θ c, c ∈ Icc c₀ c₁ → ∀ w : CT → ℂ,
      IsAdjointTest U w → (∀ x ∈ tsupport w, carrierScale h δ x.1 < η) →
      adjointLargeNorm (carrierScale h δ) w ≤
        C₀ * (N₂ (F.operator δ Ω ε h θ c w) + adjointLowNorm (carrierScale h δ) w)) :
    ∃ C_E > (0 : ℝ),
      let L := max 1 (12 * C₀ * C_E)
      let τ := (12 * C₀ * C_E * (L + 1))⁻¹
      0 < τ ∧
      ∀ h > 0, ∀ θ a₀ (c : ℝ → ℝ),
        ContDiff ℝ 1 c → (∀ a ≥ a₀, c a ∈ Icc c₀ c₁) →
        (∀ a ≥ a₀, |deriv c a| ≤ τ) → ∀ w : CT → ℂ,
        IsAdjointTest U w → (∀ x ∈ tsupport w, a₀ ≤ x.1) →
        (∀ x ∈ tsupport w, carrierScale h δ x.1 < η) →
        adjointLargeNorm (carrierScale h δ) w ≤
          6 * C₀ * (N₂ (F.variableOperator δ Ω ε h θ c w) +
            adjointLowNorm (carrierScale h δ) w) := by
  let M := max |c₀| |c₁|
  have hM : 0 ≤ M := (abs_nonneg c₀).trans (le_max_left _ _)
  obtain ⟨C_E, hCE, herr⟩ := adjointWindowError_bound (n := n) hM hF.nonneg
  let A := 12 * C₀ * C_E
  let L := max 1 A
  let τ := (A * (L + 1))⁻¹
  have hA : 0 < A := by dsimp [A]; positivity
  have hL : 1 ≤ L := le_max_left _ _
  have hLp : 0 < L := zero_lt_one.trans_le hL
  have hτ : 0 < τ := inv_pos.mpr (mul_pos hA (by positivity))
  refine ⟨C_E, hCE, hτ, ?_⟩
  intro h hh θ a₀ c hc hcr hcd w hw htail hscale
  let H := carrierScale h δ
  let B := F.B δ Ω ε h θ
  let g := F.b δ Ω ε h θ
  let V (x : CT) := (H x.1)⁻¹ ^ 2 * F.V₀ δ h x.1 + F.W₀ δ Ω ε h θ x
  let P := F.variableOperator δ Ω ε h θ c w
  let E := adjointWindowError B g V c a₀ L w
  let r (p : ℝ × CT) := F.operator δ Ω ε h θ (c (max a₀ p.1))
    (adjointWindowTest L p.1 w) p.2
  let q (p : ℝ × CT) := normalizedShiftWindow L p.1 p.2.1 • P p.2
  have hH : ContDiff ℝ ∞ H :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hHp (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hV₀ : Continuous (F.V₀ δ h) := by
    change Continuous (fun a : ℝ ↦ F.rapidPotential (1 / (δ * H a)))
    by_cases hδ : δ = 0
    · simp only [hδ, zero_mul, div_zero]
      exact continuous_const
    · exact hF.continuous_rapid.comp (continuous_const.div (continuous_const.mul hH.continuous)
        fun a ↦ mul_ne_zero hδ (hHp a).ne')
  have hV : Continuous V :=
    (((hH.continuous.inv₀ fun a ↦ (hHp a).ne').comp continuous_fst).pow 2 |>.mul
      (hV₀.comp continuous_fst)).add (hF.continuous_slow h hh θ)
  have hB := hF.smooth_drift h hh θ
  have hg := hF.smooth_metric h hh θ
  have hP : MemLp P 2 := memLp_scalarTimeShiftedOperator hB hg hV hc hw.1 hw.2.1
  have hcM (a : ℝ) (ha : a₀ ≤ a) : |c a| ≤ M := by
    exact abs_le.mpr ⟨(neg_le_neg (le_max_left |c₀| |c₁|)).trans
      ((neg_abs_le c₀).trans (hcr a ha).1),
      (hcr a ha).2.trans ((le_abs_self c₁).trans (le_max_right |c₀| |c₁|))⟩
  obtain ⟨hE, hEb⟩ := herr (V := V) hB hg (hF.drift_bound h hh θ) (hF.divergence_bound h hh θ)
    hc hcM hcd hw.1 hw.2.1 htail hL hτ.le
  obtain ⟨hq, hqn⟩ := window_residual_norm hLp hP
  have hrq : r = q + E := by
    funext p
    change r p = q p + (r p - q p)
    abel
  have hr : MemLp r 2 := hrq.symm ▸ (hq.add hE)
  have hrn : adjointWindowNorm L r ≤ N₂ P + adjointWindowNorm L E := by
    rw [hrq, ← hqn]
    exact adjointWindowNorm_add_le hq hE
  have havg := adjointLargeNorm_le_of_window_estimates hH hHp hw.1 hw.2.1 hLp hC₀.le hr
    (fun s ↦ frozen h hh θ (c (max a₀ s)) (hcr _ (le_max_left _ _))
      (adjointWindowTest L s w) (hw.window L s) (adjointWindowTest_scale_lt hscale L s))
  let X := adjointLargeNorm H w
  have hX : 0 ≤ X := by
    exact add_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hAinv : A * L⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hLp, one_mul]
    exact le_max_right _ _
  have hAτ : A * (L + 1) * τ = 1 :=
    mul_inv_cancel₀ (mul_pos hA (by positivity)).ne'
  have hrate : 0 ≤ C_E * (L⁻¹ + (L + 1) * τ) := by positivity
  have hcoef : 3 * C₀ * (C_E * (L⁻¹ + (L + 1) * τ)) ≤ 1 / 2 := by
    dsimp only [A] at hAinv hAτ
    calc
      _ = ((12 * C₀ * C_E) * L⁻¹ + (12 * C₀ * C_E) * (L + 1) * τ) / 4 := by ring
      _ ≤ _ := by linarith only [hAinv, hAτ]
  have hEX : adjointWindowNorm L E ≤ C_E * (L⁻¹ + (L + 1) * τ) * X := by
    refine hEb.trans (mul_le_mul_of_nonneg_left ?_ hrate)
    unfold X adjointLargeNorm
    linarith only [show 0 ≤ adjointInverseScaleNorm H w from Real.sqrt_nonneg _]
  have hbound : X ≤ 3 * C₀ * (N₂ P + adjointLowNorm H w) + X / 2 := by
    calc
      X ≤ 3 * C₀ * (adjointWindowNorm L r + adjointLowNorm H w) := havg
      _ ≤ 3 * C₀ * ((N₂ P + adjointWindowNorm L E) + adjointLowNorm H w) :=
        mul_le_mul_of_nonneg_left (add_le_add_left hrn _) (by positivity)
      _ = 3 * C₀ * (N₂ P + adjointLowNorm H w) + 3 * C₀ * adjointWindowNorm L E := by ring
      _ ≤ 3 * C₀ * (N₂ P + adjointLowNorm H w) + X / 2 := by
        apply add_le_add_right
        calc
          _ ≤ 3 * C₀ * (C_E * (L⁻¹ + (L + 1) * τ) * X) :=
            mul_le_mul_of_nonneg_left hEX (by positivity)
          _ = (3 * C₀ * (C_E * (L⁻¹ + (L + 1) * τ))) * X := by ring
          _ ≤ X / 2 := (mul_le_mul_of_nonneg_right hcoef hX).trans_eq (by ring)
  change X ≤ 6 * C₀ * (N₂ P + adjointLowNorm H w)
  linarith only [hbound]

/-- The sequential high-frequency hypothesis yields variable-shift coercivity
uniformly in the starting angles, lower endpoint, and time support. -/
theorem AdjointProfiles.large_variable_coercivity_of_sequential
    (F : AdjointProfiles n T) {δ : ℝ} {Ω : Fin 2 → ℝ} {ε K c₀ c₁ : ℝ}
    (U : Set (Fin n → ℝ)) (hδ : 0 < δ) (hF : F.EnergyBounds δ Ω ε K) (hc₀ : 3 / 4 ≤ c₀)
    (high : ∀ c ∈ Icc c₀ c₁, ∀ (h : ℕ → ℝ) (θ : ℕ → Fin 2 → AddCircle T) (w : ℕ → CT → ℂ),
      (∀ j, 0 < h j) → Tendsto h atTop (𝓝 0) → (∀ j, IsAdjointTest U (w j)) →
      (∃ M : ℝ, ∀ j, N₂ (w j) + adjointGradientNorm (w j) ≤ M) →
      Tendsto (fun j ↦ N₂ (F.operator δ Ω ε (h j) (θ j) c (w j))) atTop (𝓝 0) →
      Tendsto (fun j ↦ N₂ (w j)) atTop (𝓝 0) →
      Tendsto (fun j ↦ adjointGradientNorm (w j)) atTop (𝓝 0)) :
    ∃ η > (0 : ℝ), ∃ C > (0 : ℝ), ∃ τ > (0 : ℝ),
      ∀ h > 0, ∀ θ a₀ (c : ℝ → ℝ), ContDiff ℝ 1 c → (∀ a ≥ a₀, c a ∈ Icc c₀ c₁) →
        (∀ a ≥ a₀, |deriv c a| ≤ τ) → ∀ w : CT → ℂ,
        IsAdjointTest U w → (∀ x ∈ tsupport w, a₀ ≤ x.1) →
        (∀ x ∈ tsupport w, carrierScale h δ x.1 < η) →
        adjointLargeNorm (carrierScale h δ) w ≤
          C * (N₂ (F.variableOperator δ Ω ε h θ c w) + adjointLowNorm (carrierScale h δ) w) := by
  obtain ⟨η, hη, C₀, hC₀, hfrozen⟩ := F.large_coercivity_of_sequential U hδ hF hc₀ high
  obtain ⟨C_E, hCE, hvar⟩ := F.large_variable_coercivity_of_constant U hF hC₀ hfrozen
  exact ⟨η, hη, 6 * C₀, by positivity, _, hvar⟩

end NLW
