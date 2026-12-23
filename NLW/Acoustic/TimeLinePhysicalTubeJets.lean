module

public import NLW.Acoustic.TimeLineTubeSetupActual

import all NLW.Acoustic.TimeLineFromBasicB
import all NLW.Acoustic.TorusPerturbationInsertion

/-! # Base-zero coefficient insertion, regularized tests, and `TubeBasicB` realization

Section 5.4, (5.40) and Section 6.5, Theorem 3(ii). Continuing
`NLW.Acoustic.TimeLineTubeSetupActual`, this module:

1. constructs the base-zero coefficient extension `timeLineBaseZeroExt`,
   proves its measurability, closed-cylinder continuity, core-insertion
   identification, and `L^∞` core membership, and notes the exact continuity
   obstruction at the lateral boundary of the open cylinder;
2. constructs a `TubeBasicB` witness on `E × S` from the dense a priori
   estimate on `g + P i (G g)`;
3. constructs the regularized weak tube test family `timeLineRegularizedTest`
   from the core-masked `acousticWeakTubeOperator` and a vanishing error
   family `Eop`, proving operator-norm convergence and exact pairing on
   `read (G g)`;
4. restates `graphCarrierTimeLineRightInverse_of_tubeBasicB_lift_budget` with
   the extension, `TubeBasicB`, test-convergence, and regularized-pairing
   clauses discharged (plus a zero-perturbation specialization discharging
   `IsCompactOperator`).
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace NLW

section BaseZeroExtension

local notation "ST" => ℝ × Space
local notation "Tube" => ST × ℝ
local notation "Q" => TubeJetIndex (Fin 4)

/-- The base-zero coefficient extension on the time-line tube. -/
@[expose] def timeLineBaseZeroExt : Q → Tube → ℝ := fun _ _ ↦ 0

/-- `timeLineBaseZeroExt` is measurable in every jet slot. -/
theorem measurable_timeLineBaseZeroExt (q : Q) : Measurable (timeLineBaseZeroExt q) :=
  measurable_const

/-- `timeLineBaseZeroExt` is continuous on every closed cylinder times `univ`. -/
theorem continuousOn_timeLineBaseZeroExt (n : ℕ) (R : ℝ) (q : Q) :
    ContinuousOn (timeLineBaseZeroExt q)
      ((Metric.closedBall (0 : ℝ) ((n : ℝ) + 1) ×ˢ Metric.closedBall 0 R) ×ˢ univ) :=
  continuousOn_const

/-- Subtracting `timeLineBaseZeroExt` leaves the raw coefficient unchanged. -/
theorem continuous_sub_timeLineBaseZeroExt_iff (a : Q → ST → ℝ) (q : Q) :
    Continuous (fun z ↦ a q z - timeLineBaseZeroExt q (z, 0)) ↔ Continuous (a q) := by
  simp [timeLineBaseZeroExt]

/-- With `timeLineBaseZeroExt`, `acousticTubeCoefficientWithInsertion` reduces
directly to the irrational torus chart insertion of `a`. -/
theorem acousticTubeCoefficientWithInsertion_timeLineBaseZeroExt
    (v e : ℝ × ℝ) (T r : ℝ) (a : Q → ST → ℝ) (q : Q) (z : Tube) :
    acousticTubeCoefficientWithInsertion v e T r timeLineBaseZeroExt
        (fun q' p ↦ a q' p - timeLineBaseZeroExt q' (p, 0)) q z =
      torusCoefficientInsertion v e T r (a q) (torusTube v e (z.1.1, z.2)) z.1.2 := by
  simp [acousticTubeCoefficientWithInsertion, timeLineBaseZeroExt]

/-- On the core of an injective chart, the inserted coefficient formed from
`timeLineBaseZeroExt` and a continuous coefficient `a q` belongs to `L^∞`. -/
theorem memLp_core_indicator_timeLineBaseZeroExt
    {v e : ℝ × ℝ} {n : ℕ} {r R : ℝ} (hr : 0 < r)
    (hi : InjOn (torusTube v e) {z | |z.1| < 2 * ((n : ℝ) + 1) ∧ |z.2| < r})
    {a : Q → ST → ℝ} (q : Q) (ha : Continuous (a q)) :
    MemLp ({z : Tube | |z.2| < r / 2}.indicator
      (acousticTubeCoefficientWithInsertion v e ((n : ℝ) + 1) r timeLineBaseZeroExt
        (fun q' p ↦ a q' p - timeLineBaseZeroExt q' (p, 0)) q)) ∞
      ((volume.restrict (Metric.ball (0 : ℝ) ((n : ℝ) + 1) ×ˢ Metric.ball (0 : Space) R)).prod
        (timeLineChartMeasure v e r)) := by
  let : SFinite (timeLineChartMeasure v e r) := sFinite_timeLineChartMeasure v e r
  exact memLp_core_indicator_acousticTubeCoefficientWithInsertion hr hi q
    (measurable_timeLineBaseZeroExt q) (continuousOn_timeLineBaseZeroExt n R q)
    ((continuous_sub_timeLineBaseZeroExt_iff a q).mpr ha) (timeLineChartMeasure v e r)

/-- Almost-everywhere representative of `timeLineCoreCoefficientLp` for the
base-zero inserted coefficient. -/
theorem coeFn_timeLineCoreCoefficientLp_timeLineBaseZeroExt
    {v e : ℝ × ℝ} {n : ℕ} {r R : ℝ} (hr : 0 < r)
    (hi : InjOn (torusTube v e) {z | |z.1| < 2 * ((n : ℝ) + 1) ∧ |z.2| < r})
    {a : Q → ST → ℝ} (q : Q) (ha : Continuous (a q)) :
    (timeLineCoreCoefficientLp
      ((volume.restrict (Metric.ball (0 : ℝ) ((n : ℝ) + 1) ×ˢ Metric.ball (0 : Space) R)).prod
        (timeLineChartMeasure v e r))
      {z : Tube | |z.2| < r / 2}
      (acousticTubeCoefficientWithInsertion v e ((n : ℝ) + 1) r timeLineBaseZeroExt
        (fun q' p ↦ a q' p - timeLineBaseZeroExt q' (p, 0)) q) : Tube → ℝ) =ᵐ[
      (volume.restrict (Metric.ball (0 : ℝ) ((n : ℝ) + 1) ×ˢ Metric.ball (0 : Space) R)).prod
        (timeLineChartMeasure v e r)]
      {z : Tube | |z.2| < r / 2}.indicator
        (fun z ↦ torusCoefficientInsertion v e ((n : ℝ) + 1) r (a q)
          (torusTube v e (z.1.1, z.2)) z.1.2) := by
  refine (coeFn_timeLineCoreCoefficientLp
    (memLp_core_indicator_timeLineBaseZeroExt hr hi q ha)).trans (.of_forall fun z ↦ ?_)
  by_cases hz : |z.2| < r / 2
  · simp [hz, acousticTubeCoefficientWithInsertion_timeLineBaseZeroExt]
  · simp [hz]

/-- Any coefficient extension `a₀` continuous on `K ×ˢ univ` whose difference
`z ↦ a q z - a₀ q (z, 0)` is continuous forces `a q` to be continuous on `K`. -/
theorem continuousOn_of_timeLineCoefficientExt
    {K : Set ST} {a : Q → ST → ℝ} {a₀ : Q → Tube → ℝ} {q : Q}
    (hcont : ContinuousOn (a₀ q) (K ×ˢ univ))
    (hdiff : Continuous (fun z ↦ a q z - a₀ q (z, 0))) :
    ContinuousOn (a q) K := by
  have hbase : ContinuousOn (fun z : ST ↦ a₀ q (z, 0)) K :=
    hcont.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun z hz ↦ ⟨hz, mem_univ _⟩)
  have heq : a q = fun z ↦ a₀ q (z, 0) + (a q z - a₀ q (z, 0)) := by
    funext z
    ring
  rw [heq]
  exact hbase.add hdiff.continuousOn

end BaseZeroExtension

section BasicBRealization

/-- Section 5.4, (5.40): on the product carrier `E × S`, the dense a priori bound on `G g` in terms
of the regularized source `g + P i (G g)` constructs an explicit `TubeBasicB` witness whenever `0 <
εB`, `0 < ρ`, `0 < σ`, and `Cb ≠ 0`. -/
theorem tubeBasicB_of_norm_le
    {ι E S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    {G : S →L[ℝ] E} {P : ι → E →L[ℝ] S} {D : Set S}
    {εB k Cb s ρ σ : ℝ}
    (hεB : 0 < εB) (hρ : 0 < ρ) (hσ : 0 < σ) (hCb : Cb ≠ 0)
    (hbd : ∀ i g, g ∈ D → ‖G g‖ ≤ ρ * (32 * (k + s) / εB) * σ * ‖g + P i (G g)‖) :
    TubeBasicB (E × S) G P D εB k Cb s ρ σ := by
  intro i g hg
  let U : E × S := (ρ⁻¹ • G g, 0)
  let hx : E × S := (0, σ • (g + P i (G g)))
  let E₀ : ℝ := εB * ‖U‖ ^ 2
  let Sb : ℝ := s * ‖hx‖ / Cb
  have hU : ‖U‖ = ρ⁻¹ * ‖G g‖ := by
    simp only [U, Prod.norm_def, norm_zero, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hρ)]
    exact max_eq_left (mul_nonneg (inv_nonneg.mpr hρ.le) (norm_nonneg _))
  have hhx : ‖hx‖ = σ * ‖g + P i (G g)‖ := by
    simp only [hx, Prod.norm_def, norm_zero, norm_smul, Real.norm_eq_abs, abs_of_pos hσ]
    exact max_eq_right (mul_nonneg hσ.le (norm_nonneg _))
  refine ⟨U, hx, E₀, Sb, ?_, le_rfl, ?_, ?_, ?_⟩
  · rw [hU, ← mul_assoc, mul_inv_cancel₀ hρ.ne', one_mul]
  · rw [hhx]
  · dsimp only [Sb]
    rw [mul_div_cancel₀ _ hCb]
  · have hsqrt : Real.sqrt E₀ = Real.sqrt εB * ‖U‖ := by
      dsimp only [E₀]
      rw [Real.sqrt_mul hεB.le, Real.sqrt_sq (norm_nonneg U)]
    have hsqrt_ne : Real.sqrt εB ≠ 0 := (Real.sqrt_pos.mpr hεB).ne'
    rw [hsqrt, ← mul_assoc (Real.sqrt εB)⁻¹, inv_mul_cancel₀ hsqrt_ne, one_mul,
      hU, show Cb * Sb = s * ‖hx‖ from mul_div_cancel₀ _ hCb, hhx]
    have h := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (hbd i g hg) (inv_nonneg.mpr hρ.le)) hεB.le
    calc εB * (ρ⁻¹ * ‖G g‖)
        ≤ εB * (ρ⁻¹ * (ρ * (32 * (k + s) / εB) * σ * ‖g + P i (G g)‖)) := h
      _ = (k * (σ * ‖g + P i (G g)‖) + s * (σ * ‖g + P i (G g)‖)) / (1 / 32) := by
          field_simp [hεB.ne', hρ.ne']

end BasicBRealization

section RegularizedTest

/-- The weak tube test functional formed by adding a regularization error
operator `Eop i` to the core-masked `acousticWeakTubeOperator`. -/
noncomputable def timeLineRegularizedTest
    {ι : Type*} {I : Set ℝ} {B : Set Space} {r : ℝ} {v e : ℝ × ℝ}
    (b : TubeJetIndex (Fin 4) →
      Lp ℝ ∞ ((volume.restrict (I ×ˢ B)).prod (timeLineChartMeasure v e r)))
    (Eop : ι → AcousticWeakTubeJet 41 I B (timeLineChartMeasure v e r) →L[ℝ]
      Lp ℝ 2 ((volume.restrict (I ×ˢ B)).prod (timeLineChartMeasure v e r)))
    (i : ι)
    (y : Lp ℝ 2 ((volume.restrict (I ×ˢ B)).prod (timeLineChartMeasure v e r))) :
    AcousticWeakTubeJet 41 I B (timeLineChartMeasure v e r) →L[ℝ] ℝ :=
  letI : SFinite (timeLineChartMeasure v e r) := sFinite_timeLineChartMeasure v e r
  (innerSL ℝ y).comp (acousticWeakTubeOperator (by decide : 2 ≤ 41) b + Eop i)

/-- If the error operators satisfy `‖Eop i‖ → 0` along `l`, then
`timeLineRegularizedTest b Eop i y` converges in operator norm to the exact
core-masked acoustic weak tube pairing. -/
theorem tendsto_timeLineRegularizedTest
    {ι : Type*} {l : Filter ι} {I : Set ℝ} {B : Set Space} {r : ℝ} {v e : ℝ × ℝ}
    (b : TubeJetIndex (Fin 4) →
      Lp ℝ ∞ ((volume.restrict (I ×ˢ B)).prod (timeLineChartMeasure v e r)))
    (Eop : ι → AcousticWeakTubeJet 41 I B (timeLineChartMeasure v e r) →L[ℝ]
      Lp ℝ 2 ((volume.restrict (I ×ˢ B)).prod (timeLineChartMeasure v e r)))
    (hEop : Tendsto (fun i ↦ ‖Eop i‖) l (𝓝 0))
    (y : Lp ℝ 2 ((volume.restrict (I ×ˢ B)).prod (timeLineChartMeasure v e r))) :
    letI : SFinite (timeLineChartMeasure v e r) := sFinite_timeLineChartMeasure v e r
    Tendsto (fun i ↦ timeLineRegularizedTest b Eop i y) l
      (𝓝 ((innerSL ℝ y).comp (acousticWeakTubeOperator (by decide : 2 ≤ 41) b))) := by
  let : SFinite (timeLineChartMeasure v e r) := sFinite_timeLineChartMeasure v e r
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hinner : ‖innerSL ℝ y‖ ≤ ‖y‖ :=
    ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg y) fun u ↦ norm_inner_le_norm y u
  refine squeeze_zero (g := fun i ↦ ‖y‖ * ‖Eop i‖) (fun i ↦ norm_nonneg _) (fun i ↦ ?_) ?_
  · have hsub : timeLineRegularizedTest b Eop i y -
        (innerSL ℝ y).comp (acousticWeakTubeOperator (by decide : 2 ≤ 41) b) =
        (innerSL ℝ y).comp (Eop i) := by
      ext u
      change (innerSL ℝ y) (acousticWeakTubeOperator (by decide : 2 ≤ 41) b u + Eop i u) -
        (innerSL ℝ y) (acousticWeakTubeOperator (by decide : 2 ≤ 41) b u) =
        (innerSL ℝ y) (Eop i u)
      rw [map_add, add_sub_cancel_left]
    rw [hsub]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right hinner (norm_nonneg _))
  · simpa only [mul_zero] using hEop.const_mul ‖y‖

/-- Evaluation of `timeLineRegularizedTest` on `read (G g)` matches the
regularized source pairing whenever the perturbed operator identity holds. -/
theorem timeLineRegularizedTest_apply_read
    {ι E S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup S] [NormedSpace ℝ S]
    {I : Set ℝ} {B : Set Space} {r : ℝ} {v e : ℝ × ℝ}
    (b : TubeJetIndex (Fin 4) →
      Lp ℝ ∞ ((volume.restrict (I ×ˢ B)).prod (timeLineChartMeasure v e r)))
    (Eop : ι → AcousticWeakTubeJet 41 I B (timeLineChartMeasure v e r) →L[ℝ]
      Lp ℝ 2 ((volume.restrict (I ×ˢ B)).prod (timeLineChartMeasure v e r)))
    (G : S →L[ℝ] E) (P : ι → E →L[ℝ] S)
    (read : E →L[ℝ] AcousticWeakTubeJet 41 I B (timeLineChartMeasure v e r))
    (rhs : S →L[ℝ] Lp ℝ 2 ((volume.restrict (I ×ˢ B)).prod (timeLineChartMeasure v e r)))
    (hOp : ∀ i g,
      letI : SFinite (timeLineChartMeasure v e r) := sFinite_timeLineChartMeasure v e r
      (acousticWeakTubeOperator (by decide : 2 ≤ 41) b + Eop i) (read (G g)) =
        rhs (g + P i (G g)))
    (i : ι)
    (y : Lp ℝ 2 ((volume.restrict (I ×ˢ B)).prod (timeLineChartMeasure v e r)))
    (g : S) :
    timeLineRegularizedTest b Eop i y (read (G g)) = ⟪y, rhs (g + P i (G g))⟫_ℝ := by
  let : SFinite (timeLineChartMeasure v e r) := sFinite_timeLineChartMeasure v e r
  change ⟪y, (acousticWeakTubeOperator (by decide : 2 ≤ 41) b + Eop i) (read (G g))⟫_ℝ = _
  rw [hOp i g]

end RegularizedTest

section TimeLine

local notation "ST" => ℝ × Space
local notation "Tube" => ST × ℝ
local notation "Q" => TubeJetIndex (Fin 4)
local notation "I[" n "]" => Metric.ball (0 : ℝ) ((n : ℝ) + 1)
local notation "chart[" r "]" => Set.ofPred (fun η : ℝ ↦ |η| < r)

/-- Section 6.5, Theorem 3(ii), at order 40. Restates
`graphCarrierTimeLineRightInverse_of_tubeBasicB_lift_budget` using:

- the explicit base-zero coefficient extension `timeLineBaseZeroExt`,
  discharging its measurability and closed-cylinder continuity;
- the explicit `TubeBasicB` realization `tubeBasicB_of_norm_le` on `E × S`
  from the dense a priori estimate on `g + P i (G g)`;
- the explicit regularized weak tube test `timeLineRegularizedTest`,
  discharging both operator-norm convergence and the regularized pairing
  identity from `‖Eop i‖ → 0` and the perturbed operator equation. -/
theorem graphCarrierTimeLineRightInverse_of_physicalTubeJets
    {ι E S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S]
    {v e : ℝ × ℝ} (hv : v.1 ≠ 0) (hirr : Irrational (v.2 / v.1)) (he : planarDet v e ≠ 0)
    {α R : ℝ} {profile : ℝ → ST → ℝ}
    {δmax γmax ε C M εB k s ρ σ : ℝ}
    (hδ : 0 < δmax) (hγ : 0 < γmax) (hε : 0 < ε) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hεB : 0 < εB) (hk : 0 ≤ k) (hsB : 0 ≤ s) (hρ : 0 < ρ) (hσ : 0 < σ)
    (hks : 0 < k + s)
    (hSetup : let B := Metric.ball (0 : Space) R
      let Ω := (univ : Set ℝ) ×ˢ B
      ∀ δ ∈ Icc 0 δmax, ∀ γ : ℝ, |γ| ≤ γmax → ∀ ψ : ST → ℝ,
      ContDiffOn ℝ (48 : ℕ) ψ Ω →
      (∀ j ≤ (48 : ℕ), ∀ z ∈ Ω, ‖iteratedFDerivWithin ℝ j (ψ - profile δ) Ω z‖ ≤ ε) →
      let a := graphTrialTimeLineCoefficient α δ γ ψ
      (∀ q, Continuous (a q)) ∧
      (∀ q, MemLp (a q) ∞ (volume.restrict Ω)) ∧
      ∀ F : AcousticSegmentJet 40 univ B,
        (∀ (p q : AcousticMultiIndex 40) i, p.IsSuccessor q i → AcousticSegmentIBP Ω i (F p) (F q)) →
        ∀ (n : ℕ) (r : ℝ) (χ : ℝ → ℝ), 0 < r →
        InjOn (torusTube v e) {z | |z.1| < 2 * ((n : ℝ) + 1) ∧ |z.2| < r} →
        ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ chart[r / 2] →
        eLpNorm χ 2 (ENNReal.ofReal |planarDet v e| • volume) = 1 →
        let μ₀ := volume.restrict (I[n] ×ˢ B)
        let ν := timeLineChartMeasure v e r
        let μ := μ₀.prod ν
        let core : Set Tube := {z | |z.2| < r / 2}
        let a₁ := acousticTubeCoefficientWithInsertion v e ((n : ℝ) + 1) r timeLineBaseZeroExt
          (fun q z ↦ a q z - timeLineBaseZeroExt q (z, 0))
        let b : Q → Lp ℝ ∞ μ := fun q ↦ timeLineCoreCoefficientLp μ core (a₁ q)
        let Fs := acousticRestrictJet (I := I[n]) Metric.isOpen_ball.measurableSet F
        ∃ (G : S →L[ℝ] E) (P : ι → E →L[ℝ] S) (D : Set S)
          (read : E →L[ℝ] AcousticWeakTubeJet 41 I[n] B ν)
          (Eop : ι → AcousticWeakTubeJet 41 I[n] B ν →L[ℝ] Lp ℝ 2 μ)
          (rhs : S →L[ℝ] Lp ℝ 2 μ) (f : S) (l : Filter ι),
          l.NeBot ∧ Dense D ∧
          (∀ i, IsCompactOperator (P i)) ∧
          (∀ i g, g ∈ D → ‖G g‖ ≤ ρ * (32 * (k + s) / εB) * σ * ‖g + P i (G g)‖) ∧
          (∀ g, IsAcousticDirichletTubeJet chart[r] (read (G g))) ∧
          Tendsto (fun i ↦ ‖Eop i‖) l (𝓝 0) ∧
          (∀ i g,
            letI : SFinite ν := sFinite_timeLineChartMeasure v e r
            (acousticWeakTubeOperator (by decide : 2 ≤ 41) b + Eop i) (read (G g)) =
              rhs (g + P i (G g))) ∧
          ∃ (hFsLp : MemLp (Fs (AcousticMultiIndex.zero 40)) 2 μ₀),
            rhs f = timeLineLiftLp μ₀ ν χ (Fs (AcousticMultiIndex.zero 40)) ∧
            ‖f‖ ≤ M * ‖rhs f‖ ∧
            ‖hFsLp.toLp (Fs (AcousticMultiIndex.zero 40))‖ ≤ ‖Fs‖ ∧
            ‖read‖ * (ρ * (32 * (k + s) / εB) * σ) * M ≤ C) :
    GraphCarrierTimeLineRightInverse α R profile := by
  refine graphCarrierTimeLineRightInverse_of_tubeBasicB_lift_budget
    (ι := ι) (E := E) (S := S) (H := E × S) (Cb := 1)
    hv hirr he hδ hγ hε hC hM hεB hk hsB hρ hσ hks ?_
  intro B Ω δ hδ' γ hγ' ψ hψ hclose
  obtain ⟨hcont, hbound, hchart⟩ := hSetup δ hδ' γ hγ' ψ hψ hclose
  refine ⟨timeLineBaseZeroExt, measurable_timeLineBaseZeroExt,
    fun n q ↦ continuousOn_timeLineBaseZeroExt n R q,
    fun q ↦ (continuous_sub_timeLineBaseZeroExt_iff _ q).mpr (hcont q),
    hbound, ?_⟩
  intro F hF n r χ hr hi hχ hc hs hn
  obtain ⟨G, P, D, read, Eop, rhs, f, l, hl, hD, hP, hbd, hd, hEop, hOp,
    hFsLp, hfEq, hfLe, huLe, hbudget⟩ := hchart F hF n r χ hr hi hχ hc hs hn
  let μ₀ := volume.restrict (I[n] ×ˢ B)
  let ν := timeLineChartMeasure v e r
  let μ := μ₀.prod ν
  let core : Set Tube := {z | |z.2| < r / 2}
  let a := graphTrialTimeLineCoefficient α δ γ ψ
  let a₁ := acousticTubeCoefficientWithInsertion v e ((n : ℝ) + 1) r timeLineBaseZeroExt
    (fun q z ↦ a q z - timeLineBaseZeroExt q (z, 0))
  let b : Q → Lp ℝ ∞ μ := fun q ↦ timeLineCoreCoefficientLp μ core (a₁ q)
  refine ⟨G, P, D, read, timeLineRegularizedTest b Eop, rhs, f, l,
    hl, hD, hP, tubeBasicB_of_norm_le hεB hρ hσ one_ne_zero hbd, hd,
    fun y ↦ tendsto_timeLineRegularizedTest b Eop hEop y,
    fun i y g ↦ timeLineRegularizedTest_apply_read b Eop G P read rhs hOp i y g,
    hFsLp, hfEq, hfLe, huLe, hbudget⟩

/-- Zero-perturbation specialization of
`graphCarrierTimeLineRightInverse_of_physicalTubeJets`, discharging
`∀ i, IsCompactOperator (P i)` via `isCompactOperator_zero`. -/
theorem graphCarrierTimeLineRightInverse_of_zeroPerturbation_physicalTubeJets
    {ι E S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup S] [NormedSpace ℝ S] [CompleteSpace S]
    {v e : ℝ × ℝ} (hv : v.1 ≠ 0) (hirr : Irrational (v.2 / v.1)) (he : planarDet v e ≠ 0)
    {α R : ℝ} {profile : ℝ → ST → ℝ}
    {δmax γmax ε C M εB k s ρ σ : ℝ}
    (hδ : 0 < δmax) (hγ : 0 < γmax) (hε : 0 < ε) (hC : 0 ≤ C) (hM : 0 ≤ M)
    (hεB : 0 < εB) (hk : 0 ≤ k) (hsB : 0 ≤ s) (hρ : 0 < ρ) (hσ : 0 < σ)
    (hks : 0 < k + s)
    (hSetup : let B := Metric.ball (0 : Space) R
      let Ω := (univ : Set ℝ) ×ˢ B
      ∀ δ ∈ Icc 0 δmax, ∀ γ : ℝ, |γ| ≤ γmax → ∀ ψ : ST → ℝ,
      ContDiffOn ℝ (48 : ℕ) ψ Ω →
      (∀ j ≤ (48 : ℕ), ∀ z ∈ Ω, ‖iteratedFDerivWithin ℝ j (ψ - profile δ) Ω z‖ ≤ ε) →
      let a := graphTrialTimeLineCoefficient α δ γ ψ
      (∀ q, Continuous (a q)) ∧
      (∀ q, MemLp (a q) ∞ (volume.restrict Ω)) ∧
      ∀ F : AcousticSegmentJet 40 univ B,
        (∀ (p q : AcousticMultiIndex 40) i, p.IsSuccessor q i → AcousticSegmentIBP Ω i (F p) (F q)) →
        ∀ (n : ℕ) (r : ℝ) (χ : ℝ → ℝ), 0 < r →
        InjOn (torusTube v e) {z | |z.1| < 2 * ((n : ℝ) + 1) ∧ |z.2| < r} →
        ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ chart[r / 2] →
        eLpNorm χ 2 (ENNReal.ofReal |planarDet v e| • volume) = 1 →
        let μ₀ := volume.restrict (I[n] ×ˢ B)
        let ν := timeLineChartMeasure v e r
        let μ := μ₀.prod ν
        let core : Set Tube := {z | |z.2| < r / 2}
        let a₁ := acousticTubeCoefficientWithInsertion v e ((n : ℝ) + 1) r timeLineBaseZeroExt
          (fun q z ↦ a q z - timeLineBaseZeroExt q (z, 0))
        let b : Q → Lp ℝ ∞ μ := fun q ↦ timeLineCoreCoefficientLp μ core (a₁ q)
        let Fs := acousticRestrictJet (I := I[n]) Metric.isOpen_ball.measurableSet F
        ∃ (G : S →L[ℝ] E) (D : Set S)
          (read : E →L[ℝ] AcousticWeakTubeJet 41 I[n] B ν)
          (Eop : ι → AcousticWeakTubeJet 41 I[n] B ν →L[ℝ] Lp ℝ 2 μ)
          (rhs : S →L[ℝ] Lp ℝ 2 μ) (f : S) (l : Filter ι),
          l.NeBot ∧ Dense D ∧
          (∀ g, g ∈ D → ‖G g‖ ≤ ρ * (32 * (k + s) / εB) * σ * ‖g‖) ∧
          (∀ g, IsAcousticDirichletTubeJet chart[r] (read (G g))) ∧
          Tendsto (fun i ↦ ‖Eop i‖) l (𝓝 0) ∧
          (∀ i g,
            letI : SFinite ν := sFinite_timeLineChartMeasure v e r
            (acousticWeakTubeOperator (by decide : 2 ≤ 41) b + Eop i) (read (G g)) = rhs g) ∧
          ∃ (hFsLp : MemLp (Fs (AcousticMultiIndex.zero 40)) 2 μ₀),
            rhs f = timeLineLiftLp μ₀ ν χ (Fs (AcousticMultiIndex.zero 40)) ∧
            ‖f‖ ≤ M * ‖rhs f‖ ∧
            ‖hFsLp.toLp (Fs (AcousticMultiIndex.zero 40))‖ ≤ ‖Fs‖ ∧
            ‖read‖ * (ρ * (32 * (k + s) / εB) * σ) * M ≤ C) :
    GraphCarrierTimeLineRightInverse α R profile := by
  refine graphCarrierTimeLineRightInverse_of_physicalTubeJets
    (ι := ι) (E := E) (S := S)
    hv hirr he hδ hγ hε hC hM hεB hk hsB hρ hσ hks ?_
  intro B Ω δ hδ' γ hγ' ψ hψ hclose
  obtain ⟨hcont, hbound, hchart⟩ := hSetup δ hδ' γ hγ' ψ hψ hclose
  refine ⟨hcont, hbound, ?_⟩
  intro F hF n r χ hr hi hχ hc hs hn
  obtain ⟨G, D, read, Eop, rhs, f, l, hl, hD, hbd, hd, hEop, hOp,
    hFsLp, hfEq, hfLe, huLe, hbudget⟩ := hchart F hF n r χ hr hi hχ hc hs hn
  refine ⟨G, fun _ ↦ 0, D, read, Eop, rhs, f, l, hl, hD,
    fun _ ↦ isCompactOperator_zero, ?_, hd, hEop, ?_, hFsLp, hfEq, hfLe, huLe, hbudget⟩
  · intro _ g hg
    change ‖G g‖ ≤ ρ * (32 * (k + s) / εB) * σ * ‖g + 0‖
    rw [add_zero]
    exact hbd g hg
  · intro i g
    rw [show (0 : E →L[ℝ] S) (G g) = 0 from rfl, add_zero]
    exact hOp i g

end TimeLine

end NLW
