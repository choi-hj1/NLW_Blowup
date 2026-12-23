module

public import NLW.Acoustic.GraphJoinScaleStationarity

/-! # Operator-bound row limits on the finite-scale face

Sections 8.9 and 8.11. `GraphJoinScaleStationarity` reduces the localized weak stationarity `hstat`
required by `graphJoinScaleFaceTube_of_path_geometry` to the row-limit package of
`graphJoinScaleFace_weak_stationarity_of_logBand_comparison`,
`GraphJoinFailureSequence.scaleFace_weak_stationarity_of_row_limits`, and
`graphJoinScaleFaceTube_of_row_limits`.

This module discharges the first analytic row inputs from operator-norm bounds
on the slab pairings:

* `graphJoin_tendsto_slab_pairing_of_operator_bound`: a slab pairing
  `∫ t in a n..b n, ⟪Z n t, T n t (Z n t)⟫_ℂ` tends to `0` whenever the `L²`
  energy of `Z n` on `Ioc (a n) (b n)` is uniformly bounded and `‖T n t‖ ≤ ε n`
  with `ε n → 0`.
* `graphJoin_logBand_top_row_limit`: discharges the moving-top row limit
  `Tendsto (topRow J) atTop (𝓝 0)` from the logarithmic inverse-window operator
  bound via `tendsto_graph_join_logBand_top_pairing_of_operator_bound`.
* `graphJoin_logBand_edge_row_limit` and `graphJoin_logBand_defect_row_limit`:
  discharge the edge and defect row limits from vanishing operator-norm bounds.
* `graphJoin_logBand_rapid_row_bound`: discharges the rapid row eventual bound
  `|rapidRow J n| ≤ ε J + s J n` from a leading radial-bracket bound plus
  vanishing semiclassical operator error.
* `graphJoinScaleFace_weak_stationarity_of_operator_bounds`,
  `GraphJoinFailureSequence.scaleFace_weak_stationarity_of_operator_bounds`, and
  `graphJoinScaleFaceTube_of_operator_bounds`: restatements of the three main
  theorems of `GraphJoinScaleStationarity` with the top, edge, defect, and rapid
  row-limit obligations discharged from these operator bounds.

The remaining hypotheses are the exact finite-scale row balance, the uniform
`L²` energy and operator-norm bounds on the slabs (from
`GraphJoinLocalizedBalance`), the comparison between the radian pairings and
the principal/drift/root rows, and the approximating test family `qP, qM`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Metric
open scoped ContDiff Topology NNReal InnerProductSpace ComplexConjugate

namespace NLW

local notation "FT" => ℝ × Space
local notation "Carrier" r => weylPolynomialTestSet (r + 1) (closedBall (0 : Space) 1)

section RowLimits

/-- Slab pairing estimate: if the `L²` energy of `Z n` on `Ioc (a n) (b n)` is
uniformly bounded by `M` and the operator norm `‖T n t‖` is uniformly bounded
on `Ioc (a n) (b n)` by `ε n → 0`, then the complex slab pairing tends to `0`. -/
theorem graphJoin_tendsto_slab_pairing_of_operator_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {a b ε : ℕ → ℝ} {M : ℝ}
    {Z : ℕ → ℝ → E} {T : ℕ → ℝ → E →L[ℂ] E}
    (hab : ∀ n, a n ≤ b n)
    (hZ : ∀ n, MemLp (Z n) 2 (volume.restrict (Ioc (a n) (b n))))
    (hT : ∀ n, AEStronglyMeasurable (fun t ↦ T n t (Z n t)) (volume.restrict (Ioc (a n) (b n))))
    (hM : ∀ n, (∫ t in Ioc (a n) (b n), ‖Z n t‖ ^ 2) ≤ M)
    (hε : Tendsto ε atTop (𝓝 0))
    (hε₀ : ∀ n, 0 ≤ ε n)
    (hbound : ∀ n t, t ∈ Ioc (a n) (b n) → ‖T n t‖ ≤ ε n) :
    Tendsto (fun n ↦ ∫ t in a n..b n, ⟪Z n t, T n t (Z n t)⟫_ℂ) atTop (𝓝 0) := by
  have hnorm_le (n : ℕ) :
      ‖∫ t in a n..b n, ⟪Z n t, T n t (Z n t)⟫_ℂ‖ ≤ ε n * M := by
    rw [intervalIntegral.integral_of_le (hab n)]
    have hpw : ∀ᵐ t ∂volume.restrict (Ioc (a n) (b n)),
        ‖⟪Z n t, T n t (Z n t)⟫_ℂ‖ ≤ ε n * ‖Z n t‖ ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      calc
        ‖⟪Z n t, T n t (Z n t)⟫_ℂ‖ ≤ ‖Z n t‖ * ‖T n t (Z n t)‖ := norm_inner_le_norm _ _
        _ ≤ ‖Z n t‖ * (‖T n t‖ * ‖Z n t‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ ‖Z n t‖ * (ε n * ‖Z n t‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (hbound n t ht) (norm_nonneg _)) (norm_nonneg _)
        _ = ε n * ‖Z n t‖ ^ 2 := by ring
    have hsq_int : Integrable (fun t ↦ ‖Z n t‖ ^ 2) (volume.restrict (Ioc (a n) (b n))) :=
      (hZ n).norm.integrable_sq
    have hrhs_int : Integrable (fun t ↦ ε n * ‖Z n t‖ ^ 2) (volume.restrict (Ioc (a n) (b n))) :=
      hsq_int.const_mul (ε n)
    have hinner_int :
        Integrable (fun t ↦ ‖⟪Z n t, T n t (Z n t)⟫_ℂ‖) (volume.restrict (Ioc (a n) (b n))) :=
      hrhs_int.mono' ((hZ n).aestronglyMeasurable.inner (hT n)).norm
        (hpw.mono fun t ht ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact ht)
    calc
      ‖∫ t in Ioc (a n) (b n), ⟪Z n t, T n t (Z n t)⟫_ℂ‖
          ≤ ∫ t in Ioc (a n) (b n), ‖⟪Z n t, T n t (Z n t)⟫_ℂ‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioc (a n) (b n), ε n * ‖Z n t‖ ^ 2 :=
        integral_mono_ae hinner_int hrhs_int hpw
      _ = ε n * ∫ t in Ioc (a n) (b n), ‖Z n t‖ ^ 2 := integral_const_mul _ _
      _ ≤ ε n * M := mul_le_mul_of_nonneg_left (hM n) (hε₀ n)
  exact squeeze_zero_norm hnorm_le (by simpa only [zero_mul] using hε.mul_const M)

/-- Real-part version of `graphJoin_tendsto_slab_pairing_of_operator_bound`. -/
theorem graphJoin_tendsto_slab_pairing_re_of_operator_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {a b ε : ℕ → ℝ} {M : ℝ}
    {Z : ℕ → ℝ → E} {T : ℕ → ℝ → E →L[ℂ] E}
    (hab : ∀ n, a n ≤ b n)
    (hZ : ∀ n, MemLp (Z n) 2 (volume.restrict (Ioc (a n) (b n))))
    (hT : ∀ n, AEStronglyMeasurable (fun t ↦ T n t (Z n t)) (volume.restrict (Ioc (a n) (b n))))
    (hM : ∀ n, (∫ t in Ioc (a n) (b n), ‖Z n t‖ ^ 2) ≤ M)
    (hε : Tendsto ε atTop (𝓝 0))
    (hε₀ : ∀ n, 0 ≤ ε n)
    (hbound : ∀ n t, t ∈ Ioc (a n) (b n) → ‖T n t‖ ≤ ε n) :
    Tendsto (fun n ↦ (∫ t in a n..b n, ⟪Z n t, T n t (Z n t)⟫_ℂ).re) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Complex.zero_re] using
    (Complex.continuous_re.tendsto (0 : ℂ)).comp
      (graphJoin_tendsto_slab_pairing_of_operator_bound hab hZ hT hM hε hε₀ hbound)

/-- Moving-top row limit on the logarithmic band (Section 8.9): discharges `Tendsto topRow atTop (𝓝
0)` from the quantized inverse-logarithmic operator bound via
`tendsto_graph_join_logBand_top_pairing_of_operator_bound`. -/
theorem graphJoin_logBand_top_row_limit
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {a b h : ℕ → ℝ} {H : ℕ → ℝ → ℝ} {α A C M : ℝ}
    {Z : ℕ → ℝ → E} {T : ℕ → ℝ → E →L[ℂ] E}
    (hab : ∀ n, a n ≤ b n) (hh : Tendsto h atTop (𝓝 0))
    (hh₀ : ∀ n, 0 < h n) (hh₁ : ∀ n, h n < 1) (hα : 0 < α)
    (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hH : ∀ n t, t ∈ Ioc (a n) (b n) → 0 < H n t ∧ H n t ≤ h n)
    (hZ : ∀ n, MemLp (Z n) 2 (volume.restrict (Ioc (a n) (b n))))
    (hT : ∀ n, AEStronglyMeasurable (fun t ↦ T n t (Z n t)) (volume.restrict (Ioc (a n) (b n))))
    (hM : ∀ n, (∫ t in Ioc (a n) (b n), ‖Z n t‖ ^ 2) ≤ M)
    (hbound : ∀ n t, t ∈ Ioc (a n) (b n) →
      ‖T n t‖ ≤ A * (Real.log (1 / H n t) / α)⁻¹ + C * H n t ^ (1 - 1 / 100 : ℝ)) :
    Tendsto (fun n ↦ (∫ t in a n..b n, ⟪Z n t, T n t (Z n t)⟫_ℂ).re) atTop (𝓝 0) := by
  simpa only [Function.comp_def, Complex.zero_re] using
    (Complex.continuous_re.tendsto (0 : ℂ)).comp
      (tendsto_graph_join_logBand_top_pairing_of_operator_bound
        hab hh hh₀ hh₁ hα hA hC hH hZ hT hM hbound)

/-- Rapid row bound on the logarithmic band (Section 8.9): if the rapid operator norm is bounded by
a leading radial-bracket term `B` plus vanishing semiclassical errors `C * h n ^ (1 - 1 / 100) + D *
h n ^ (1 - 2 / 100)` and the `L²` energy is bounded by `M`, then the real slab pairing satisfies
`|row n| ≤ B * M + s n` with `s n → 0`. -/
theorem graphJoin_logBand_rapid_row_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {a b h : ℕ → ℝ} {B C D M : ℝ}
    {Z : ℕ → ℝ → E} {T : ℕ → ℝ → E →L[ℂ] E}
    (hab : ∀ n, a n ≤ b n) (hh : Tendsto h atTop (𝓝 0))
    (hh₀ : ∀ n, 0 < h n) (hB : 0 ≤ B) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hZ : ∀ n, MemLp (Z n) 2 (volume.restrict (Ioc (a n) (b n))))
    (hT : ∀ n, AEStronglyMeasurable (fun t ↦ T n t (Z n t)) (volume.restrict (Ioc (a n) (b n))))
    (hM : ∀ n, (∫ t in Ioc (a n) (b n), ‖Z n t‖ ^ 2) ≤ M)
    (hbound : ∀ n t, t ∈ Ioc (a n) (b n) →
      ‖T n t‖ ≤ B + C * h n ^ (1 - 1 / 100 : ℝ) + D * h n ^ (1 - 2 / 100 : ℝ)) :
    ∃ s : ℕ → ℝ, Tendsto s atTop (𝓝 0) ∧
      ∀ n, |(∫ t in a n..b n, ⟪Z n t, T n t (Z n t)⟫_ℂ).re| ≤ B * M + s n := by
  let err (n : ℕ) := C * h n ^ (1 - 1 / 100 : ℝ) + D * h n ^ (1 - 2 / 100 : ℝ)
  let s (n : ℕ) := err n * M
  have hpow₁ : Tendsto (fun n ↦ h n ^ (1 - 1 / 100 : ℝ)) atTop (𝓝 0) := by
    have hp := (Real.continuousAt_rpow_const 0 (1 - 1 / 100) (Or.inr (by norm_num))).tendsto.comp hh
    simpa only [Function.comp_def, Real.zero_rpow (show (1 - 1 / 100 : ℝ) ≠ 0 by norm_num)] using hp
  have hpow₂ : Tendsto (fun n ↦ h n ^ (1 - 2 / 100 : ℝ)) atTop (𝓝 0) := by
    have hp := (Real.continuousAt_rpow_const 0 (1 - 2 / 100) (Or.inr (by norm_num))).tendsto.comp hh
    simpa only [Function.comp_def, Real.zero_rpow (show (1 - 2 / 100 : ℝ) ≠ 0 by norm_num)] using hp
  have herr : Tendsto err atTop (𝓝 0) := by
    simpa only [err, mul_zero, add_zero] using (hpow₁.const_mul C).add (hpow₂.const_mul D)
  have hs : Tendsto s atTop (𝓝 0) := by
    simpa only [s, zero_mul] using herr.mul_const M
  refine ⟨s, hs, fun n ↦ ?_⟩
  have hε₀ : 0 ≤ B + err n :=
    add_nonneg hB (add_nonneg
      (mul_nonneg hC (Real.rpow_nonneg (hh₀ n).le _))
      (mul_nonneg hD (Real.rpow_nonneg (hh₀ n).le _)))
  have hnorm_le : ‖∫ t in a n..b n, ⟪Z n t, T n t (Z n t)⟫_ℂ‖ ≤ (B + err n) * M := by
    rw [intervalIntegral.integral_of_le (hab n)]
    have hpw : ∀ᵐ t ∂volume.restrict (Ioc (a n) (b n)),
        ‖⟪Z n t, T n t (Z n t)⟫_ℂ‖ ≤ (B + err n) * ‖Z n t‖ ^ 2 := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have ht' : ‖T n t‖ ≤ B + err n := by
        simpa only [err, add_assoc] using hbound n t ht
      calc
        ‖⟪Z n t, T n t (Z n t)⟫_ℂ‖ ≤ ‖Z n t‖ * ‖T n t (Z n t)‖ := norm_inner_le_norm _ _
        _ ≤ ‖Z n t‖ * (‖T n t‖ * ‖Z n t‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
        _ ≤ ‖Z n t‖ * ((B + err n) * ‖Z n t‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right ht' (norm_nonneg _)) (norm_nonneg _)
        _ = (B + err n) * ‖Z n t‖ ^ 2 := by ring
    have hrhs_int :
        Integrable (fun t ↦ (B + err n) * ‖Z n t‖ ^ 2) (volume.restrict (Ioc (a n) (b n))) :=
      (hZ n).norm.integrable_sq.const_mul (B + err n)
    have hinner_int :
        Integrable (fun t ↦ ‖⟪Z n t, T n t (Z n t)⟫_ℂ‖) (volume.restrict (Ioc (a n) (b n))) :=
      hrhs_int.mono' ((hZ n).aestronglyMeasurable.inner (hT n)).norm
        (hpw.mono fun t ht ↦ by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact ht)
    calc
      ‖∫ t in Ioc (a n) (b n), ⟪Z n t, T n t (Z n t)⟫_ℂ‖
          ≤ ∫ t in Ioc (a n) (b n), ‖⟪Z n t, T n t (Z n t)⟫_ℂ‖ :=
        norm_integral_le_integral_norm _
      _ ≤ ∫ t in Ioc (a n) (b n), (B + err n) * ‖Z n t‖ ^ 2 :=
        integral_mono_ae hinner_int hrhs_int hpw
      _ = (B + err n) * ∫ t in Ioc (a n) (b n), ‖Z n t‖ ^ 2 := integral_const_mul _ _
      _ ≤ (B + err n) * M := mul_le_mul_of_nonneg_left (hM n) hε₀
  calc
    |(∫ t in a n..b n, ⟪Z n t, T n t (Z n t)⟫_ℂ).re|
        ≤ ‖∫ t in a n..b n, ⟪Z n t, T n t (Z n t)⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ (B + err n) * M := hnorm_le
    _ = B * M + s n := by dsimp only [s]; ring

end RowLimits

section DischargedStationarity

/-- Localized weak stationarity on the finite-scale face (Proposition 8.6), restating
`graphJoinScaleFace_weak_stationarity_of_logBand_comparison` with the moving-top, edge, defect, and
rapid row limits discharged from slab operator bounds. -/
theorem graphJoinScaleFace_weak_stationarity_of_operator_bounds
    {outer : ℝ} {p m : Measure ↥(Carrier outer)}
    {D : Set ↥(Carrier outer)} (hD : MeasurableSet D)
    {k mom : TorusRayPhase Space → ℝ} {Ω : ℝ × ℝ} {δ c : ℝ}
    {ψ : ResolvedRayPhase Space → ℝ}
    {eP eM : ↥(Carrier outer) → Fin 12 → ℝ}
    (heP : Measurable eP) (heM : Measurable eM)
    {uP uM : (Fin 12 → ℝ) → ℝ}
    (hA : Continuous (fun z : (Fin 12 → ℝ) × ℝ ↦
      graphJoinScaleFaceField k mom Ω δ c ψ z.1 z.2))
    (huP : AEMeasurable uP ((p.restrict D).map eP))
    (huM : AEMeasurable uM ((m.restrict D).map eM))
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ}
    {phase : ℕ → ℝ → WeylPhaseAmbient} {H N : ℕ → ℝ → ℝ}
    {zP zM : ℕ → FT → ℂ}
    (hpairP : ∀ {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
      Tendsto (fun n ↦ graphJoinEvaluatedRadianPairing B χ ρ q (phase n) (H n) (N n) (zP n))
        atTop (𝓝 (∫ x : Carrier outer, q x ∂p)))
    (hpairM : ∀ {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
      Tendsto (fun n ↦ graphJoinEvaluatedRadianPairing B χ ρ q (phase n) (H n) (N n) (zM n))
        atTop (𝓝 (∫ x : Carrier outer, q x ∂m)))
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (hrows : ∀ f : (Fin 12 → ℝ) → ℝ, ContDiff ℝ ∞ f →
      let A := graphJoinScaleFaceField k mom Ω δ c ψ
      let FP := fun x ↦ fderiv ℝ f x (A x (uP x)).1 + (A x (uP x)).2 * f x
      let FM := fun x ↦ fderiv ℝ f x (A x (uM x)).1 + (A x (uM x)).2 * f x
      ∃ (qP qM : ℕ → WeylTestAmbient → ℝ) (MP MM : ↥(Carrier outer) → ℝ)
        (Vrow driftRow rootRow : ℕ → ℕ → ℝ)
        (aJ bJ hJ : ℕ → ℕ → ℝ) (Hloc : ℕ → ℕ → ℝ → ℝ)
        (Z : ℕ → ℕ → ℝ → E)
        (Tedge Ttop Tdef Trapid : ℕ → ℕ → ℝ → E →L[ℂ] E)
        (α Atop Ctop Crap Drap M : ℕ → ℝ)
        (εEdge εDef Brad η : ℕ → ℝ) (r : ℕ → ℕ → ℝ),
        let edgeRow J n := (∫ t in aJ J n..bJ J n, ⟪Z J n t, Tedge J n t (Z J n t)⟫_ℂ).re
        let topRow J n := (∫ t in aJ J n..bJ J n, ⟪Z J n t, Ttop J n t (Z J n t)⟫_ℂ).re
        let defectRow J n := (∫ t in aJ J n..bJ J n, ⟪Z J n t, Tdef J n t (Z J n t)⟫_ℂ).re
        let rapidRow J n := (∫ t in aJ J n..bJ J n, ⟪Z J n t, Trapid J n t (Z J n t)⟫_ℂ).re
        (∀ J, ContDiff ℝ ∞ (qP J) ∧ ContDiff ℝ ∞ (qM J)) ∧
        Integrable MP p ∧ Integrable MM m ∧
        (∀ J, ∀ᵐ x : Carrier outer ∂p, ‖qP J x‖ ≤ MP x) ∧
        (∀ J, ∀ᵐ x : Carrier outer ∂m, ‖qM J x‖ ≤ MM x) ∧
        (∀ᵐ x : Carrier outer ∂p,
          Tendsto (fun J ↦ qP J x) atTop (𝓝 (D.indicator (FP ∘ eP) x))) ∧
        (∀ᵐ x : Carrier outer ∂m,
          Tendsto (fun J ↦ qM J x) atTop (𝓝 (D.indicator (FM ∘ eM) x))) ∧
        (∀ J, ∀ᶠ n in atTop,
          Vrow J n + driftRow J n + rootRow J n + rapidRow J n +
            (edgeRow J n + topRow J n + defectRow J n) = 0) ∧
        (∀ J n, aJ J n ≤ bJ J n) ∧
        (∀ J, Tendsto (hJ J) atTop (𝓝 0)) ∧
        (∀ J n, 0 < hJ J n) ∧ (∀ J n, hJ J n < 1) ∧
        (∀ J, 0 < α J) ∧ (∀ J, 0 ≤ Atop J) ∧ (∀ J, 0 ≤ Ctop J) ∧
        (∀ J, 0 ≤ Brad J) ∧ (∀ J, 0 ≤ Crap J) ∧ (∀ J, 0 ≤ Drap J) ∧
        (∀ J n t, t ∈ Ioc (aJ J n) (bJ J n) → 0 < Hloc J n t ∧ Hloc J n t ≤ hJ J n) ∧
        (∀ J n, MemLp (Z J n) 2 (volume.restrict (Ioc (aJ J n) (bJ J n)))) ∧
        (∀ J n, AEStronglyMeasurable (fun t ↦ Tedge J n t (Z J n t))
          (volume.restrict (Ioc (aJ J n) (bJ J n)))) ∧
        (∀ J n, AEStronglyMeasurable (fun t ↦ Ttop J n t (Z J n t))
          (volume.restrict (Ioc (aJ J n) (bJ J n)))) ∧
        (∀ J n, AEStronglyMeasurable (fun t ↦ Tdef J n t (Z J n t))
          (volume.restrict (Ioc (aJ J n) (bJ J n)))) ∧
        (∀ J n, AEStronglyMeasurable (fun t ↦ Trapid J n t (Z J n t))
          (volume.restrict (Ioc (aJ J n) (bJ J n)))) ∧
        (∀ J n, (∫ t in Ioc (aJ J n) (bJ J n), ‖Z J n t‖ ^ 2) ≤ M J) ∧
        Tendsto εEdge atTop (𝓝 0) ∧ Tendsto εDef atTop (𝓝 0) ∧
        (∀ J, 0 ≤ εEdge J) ∧ (∀ J, 0 ≤ εDef J) ∧
        (∀ J n t, t ∈ Ioc (aJ J n) (bJ J n) → ‖Tedge J n t‖ ≤ εEdge n) ∧
        (∀ J n t, t ∈ Ioc (aJ J n) (bJ J n) → ‖Tdef J n t‖ ≤ εDef n) ∧
        (∀ J n t, t ∈ Ioc (aJ J n) (bJ J n) →
          ‖Ttop J n t‖ ≤ Atop J * (Real.log (1 / Hloc J n t) / α J)⁻¹ +
            Ctop J * Hloc J n t ^ (1 - 1 / 100 : ℝ)) ∧
        (∀ J n t, t ∈ Ioc (aJ J n) (bJ J n) →
          ‖Trapid J n t‖ ≤ Brad J + Crap J * hJ J n ^ (1 - 1 / 100 : ℝ) +
            Drap J * hJ J n ^ (1 - 2 / 100 : ℝ)) ∧
        Tendsto (fun J ↦ Brad J * M J) atTop (𝓝 0) ∧ Tendsto η atTop (𝓝 0) ∧
        (∀ J, Tendsto (r J) atTop (𝓝 0)) ∧
        (∀ J, ∀ᶠ n in atTop,
          |graphJoinEvaluatedRadianPairing B χ ρ (qP J) (phase n) (H n) (N n) (zP n) +
            graphJoinEvaluatedRadianPairing B χ ρ (qM J) (phase n) (H n) (N n) (zM n) -
            (Vrow J n + driftRow J n + rootRow J n)| ≤ η J + r J n)) :
    ∀ f : (Fin 12 → ℝ) → ℝ, ContDiff ℝ ∞ f →
      (∫ x, fderiv ℝ f x (graphJoinScaleFaceField k mom Ω δ c ψ x (uP x)).1 +
        (graphJoinScaleFaceField k mom Ω δ c ψ x (uP x)).2 * f x ∂(p.restrict D).map eP) +
      (∫ x, fderiv ℝ f x (graphJoinScaleFaceField k mom Ω δ c ψ x (uM x)).1 +
        (graphJoinScaleFaceField k mom Ω δ c ψ x (uM x)).2 * f x ∂(m.restrict D).map eM) = 0 := by
  refine graphJoinScaleFace_weak_stationarity_of_logBand_comparison hD heP heM hA huP huM
    hpairP hpairM fun f hf ↦ ?_
  obtain ⟨qP, qM, MP, MM, Vrow, driftRow, rootRow, aJ, bJ, hJ, Hloc, Z,
    Tedge, Ttop, Tdef, Trapid, α, Atop, Ctop, Crap, Drap, M, εEdge, εDef, Brad, η, r,
    hq, hMP, hMM, hbP, hbM, hdP, hdM, hbal, hab, hh, hh₀, hh₁, hα, hAtop, hCtop,
    hBrad, hCrap, hDrap, hHloc, hZ, hTedge, hTtop, hTdef, hTrapid, hM,
    hεEdge, hεDef, hεEdge₀, hεDef₀, hBedge, hBdef, hBtop, hBrap, hBM, hη, hr, hcompare⟩ :=
    hrows f hf
  have hrapid_all (J : ℕ) :=
    graphJoin_logBand_rapid_row_bound (hab J) (hh J) (hh₀ J) (hBrad J) (hCrap J) (hDrap J)
      (hZ J) (hTrapid J) (hM J) (hBrap J)
  choose s hs hsbound using hrapid_all
  refine ⟨qP, qM, MP, MM, Vrow, driftRow, rootRow,
    fun J n ↦ (∫ t in aJ J n..bJ J n, ⟪Z J n t, Trapid J n t (Z J n t)⟫_ℂ).re,
    fun J n ↦ (∫ t in aJ J n..bJ J n, ⟪Z J n t, Tedge J n t (Z J n t)⟫_ℂ).re,
    fun J n ↦ (∫ t in aJ J n..bJ J n, ⟪Z J n t, Ttop J n t (Z J n t)⟫_ℂ).re,
    fun J n ↦ (∫ t in aJ J n..bJ J n, ⟪Z J n t, Tdef J n t (Z J n t)⟫_ℂ).re,
    fun J ↦ Brad J * M J, η, r, s,
    hq, hMP, hMM, hbP, hbM, hdP, hdM, hbal, ?_, ?_, ?_, hBM, hη, hr, hs, ?_, hcompare⟩
  · intro J
    exact graphJoin_tendsto_slab_pairing_re_of_operator_bound
      (hab J) (hZ J) (hTedge J) (hM J) hεEdge hεEdge₀ (hBedge J)
  · intro J
    exact graphJoin_logBand_top_row_limit
      (hab J) (hh J) (hh₀ J) (hh₁ J) (hα J) (hAtop J) (hCtop J)
      (hHloc J) (hZ J) (hTtop J) (hM J) (hBtop J)
  · intro J
    exact graphJoin_tendsto_slab_pairing_re_of_operator_bound
      (hab J) (hZ J) (hTdef J) (hM J) hεDef hεDef₀ (hBdef J)
  · intro J
    exact .of_forall (hsbound J)

/-- Specialization of `graphJoinScaleFace_weak_stationarity_of_operator_bounds` to the physical rows
of an actual `GraphJoinFailureSequence` (Proposition 8.6), discharging the edge, top, defect, and
rapid row limits in `GraphJoinFailureSequence.scaleFace_weak_stationarity_of_row_limits`. -/
theorem GraphJoinFailureSequence.scaleFace_weak_stationarity_of_operator_bounds
    {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
    {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
    {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
    {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
    (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)
    {D : Set ↥(Carrier outer)} (hD : MeasurableSet D)
    {k mom : TorusRayPhase Space → ℝ} {Ω : ℝ × ℝ} {c : ℝ}
    {ψ : ResolvedRayPhase Space → ℝ}
    {eP eM : ↥(Carrier outer) → Fin 12 → ℝ}
    (heP : Measurable eP) (heM : Measurable eM)
    {uP uM : (Fin 12 → ℝ) → ℝ}
    (hA : Continuous (fun z : (Fin 12 → ℝ) × ℝ ↦
      graphJoinScaleFaceField k mom Ω δ c ψ z.1 z.2))
    (huP : AEMeasurable uP ((S.μPlus.restrict D).map eP))
    (huM : AEMeasurable uM ((S.μMinus.restrict D).map eM))
    {χ ρ : Space → ℝ} {phase : ℕ → ℝ → WeylPhaseAmbient} {H N : ℕ → ℝ → ℝ}
    {zP zM : ℕ → FT → ℂ}
    (hpairP : ∀ {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
      Tendsto (fun n ↦ graphJoinEvaluatedRadianPairing Bcomp χ ρ q (phase n) (H n) (N n) (zP n))
        atTop (𝓝 (∫ x : Carrier outer, q x ∂S.μPlus)))
    (hpairM : ∀ {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
      Tendsto (fun n ↦ graphJoinEvaluatedRadianPairing Bcomp χ ρ q (phase n) (H n) (N n) (zM n))
        atTop (𝓝 (∫ x : Carrier outer, q x ∂S.μMinus)))
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (hrows : ∀ f : (Fin 12 → ℝ) → ℝ, ContDiff ℝ ∞ f →
      let A := graphJoinScaleFaceField k mom Ω δ c ψ
      let FP := fun x ↦ fderiv ℝ f x (A x (uP x)).1 + (A x (uP x)).2 * f x
      let FM := fun x ↦ fderiv ℝ f x (A x (uM x)).1 + (A x (uM x)).2 * f x
      ∃ (qP qM : ℕ → WeylTestAmbient → ℝ) (MP MM : ↥(Carrier outer) → ℝ)
        (sym symt : ℕ → ℕ → ℝ → Space → Space → ℂ)
        (b₁ : ℕ → ℝ → Fin 3 → Fin 3 → SchwartzMap Space ℂ)
        (aJ bJ hJ : ℕ → ℕ → ℝ) (Hloc : ℕ → ℕ → ℝ → ℝ)
        (Z : ℕ → ℕ → ℝ → E)
        (Tedge Ttop Tdef Trapid : ℕ → ℕ → ℝ → E →L[ℂ] E)
        (α Atop Ctop Crap Drap M : ℕ → ℝ)
        (εEdge εDef Brad η : ℕ → ℝ) (r : ℕ → ℕ → ℝ),
        let Vrow J n := graphJoinPhysicalPrincipalRow (S.metric (S.σ n)) (S.drift (S.σ n))
          (S.v (S.σ n)) (S.k (S.σ n)) δ (symt J n)
        let driftRow J n := graphJoinPhysicalDriftRow (S.metric (S.σ n)) (S.drift (S.σ n))
          (S.v (S.σ n)) (S.k (S.σ n)) δ (sym J n)
        let rootRow J n := graphJoinPhysicalRootRow (S.metric (S.σ n)) (S.drift (S.σ n))
          (S.v (S.σ n)) (S.k (S.σ n)) δ (sym J n)
        let rapidRow J n := graphJoinPhysicalRapidRow (S.metric (S.σ n)) (S.drift (S.σ n))
          (S.v (S.σ n)) (S.rapidPotential (S.σ n)) (S.k (S.σ n)) δ (sym J n)
        let lowerRow J n := graphJoinPhysicalLowerRow (S.metric (S.σ n)) (S.drift (S.σ n))
          (S.v (S.σ n)) (S.rapidPotential (S.σ n)) (S.slowPotential (S.σ n))
          (S.k (S.σ n)) δ S.cStar (b₁ n) (sym J n)
        let edgeRow J n := (∫ t in aJ J n..bJ J n, ⟪Z J n t, Tedge J n t (Z J n t)⟫_ℂ).re
        let topRow J n := (∫ t in aJ J n..bJ J n, ⟪Z J n t, Ttop J n t (Z J n t)⟫_ℂ).re
        let defectRow J n := (∫ t in aJ J n..bJ J n, ⟪Z J n t, Tdef J n t (Z J n t)⟫_ℂ).re
        let rapidOp J n := (∫ t in aJ J n..bJ J n, ⟪Z J n t, Trapid J n t (Z J n t)⟫_ℂ).re
        (∀ J, ContDiff ℝ ∞ (qP J) ∧ ContDiff ℝ ∞ (qM J)) ∧
        Integrable MP S.μPlus ∧ Integrable MM S.μMinus ∧
        (∀ J, ∀ᵐ x : Carrier outer ∂S.μPlus, ‖qP J x‖ ≤ MP x) ∧
        (∀ J, ∀ᵐ x : Carrier outer ∂S.μMinus, ‖qM J x‖ ≤ MM x) ∧
        (∀ᵐ x : Carrier outer ∂S.μPlus,
          Tendsto (fun J ↦ qP J x) atTop (𝓝 (D.indicator (FP ∘ eP) x))) ∧
        (∀ᵐ x : Carrier outer ∂S.μMinus,
          Tendsto (fun J ↦ qM J x) atTop (𝓝 (D.indicator (FM ∘ eM) x))) ∧
        (∀ J, ∀ᶠ n in atTop,
          Vrow J n + driftRow J n + rootRow J n + rapidRow J n + lowerRow J n = 0) ∧
        (∀ J, ∀ᶠ n in atTop,
          edgeRow J n + topRow J n + defectRow J n = lowerRow J n) ∧
        (∀ J, ∀ᶠ n in atTop, rapidRow J n = rapidOp J n) ∧
        (∀ J n, aJ J n ≤ bJ J n) ∧
        (∀ J, Tendsto (hJ J) atTop (𝓝 0)) ∧
        (∀ J n, 0 < hJ J n) ∧ (∀ J n, hJ J n < 1) ∧
        (∀ J, 0 < α J) ∧ (∀ J, 0 ≤ Atop J) ∧ (∀ J, 0 ≤ Ctop J) ∧
        (∀ J, 0 ≤ Brad J) ∧ (∀ J, 0 ≤ Crap J) ∧ (∀ J, 0 ≤ Drap J) ∧
        (∀ J n t, t ∈ Ioc (aJ J n) (bJ J n) → 0 < Hloc J n t ∧ Hloc J n t ≤ hJ J n) ∧
        (∀ J n, MemLp (Z J n) 2 (volume.restrict (Ioc (aJ J n) (bJ J n)))) ∧
        (∀ J n, AEStronglyMeasurable (fun t ↦ Tedge J n t (Z J n t))
          (volume.restrict (Ioc (aJ J n) (bJ J n)))) ∧
        (∀ J n, AEStronglyMeasurable (fun t ↦ Ttop J n t (Z J n t))
          (volume.restrict (Ioc (aJ J n) (bJ J n)))) ∧
        (∀ J n, AEStronglyMeasurable (fun t ↦ Tdef J n t (Z J n t))
          (volume.restrict (Ioc (aJ J n) (bJ J n)))) ∧
        (∀ J n, AEStronglyMeasurable (fun t ↦ Trapid J n t (Z J n t))
          (volume.restrict (Ioc (aJ J n) (bJ J n)))) ∧
        (∀ J n, (∫ t in Ioc (aJ J n) (bJ J n), ‖Z J n t‖ ^ 2) ≤ M J) ∧
        Tendsto εEdge atTop (𝓝 0) ∧ Tendsto εDef atTop (𝓝 0) ∧
        (∀ J, 0 ≤ εEdge J) ∧ (∀ J, 0 ≤ εDef J) ∧
        (∀ J n t, t ∈ Ioc (aJ J n) (bJ J n) → ‖Tedge J n t‖ ≤ εEdge n) ∧
        (∀ J n t, t ∈ Ioc (aJ J n) (bJ J n) → ‖Tdef J n t‖ ≤ εDef n) ∧
        (∀ J n t, t ∈ Ioc (aJ J n) (bJ J n) →
          ‖Ttop J n t‖ ≤ Atop J * (Real.log (1 / Hloc J n t) / α J)⁻¹ +
            Ctop J * Hloc J n t ^ (1 - 1 / 100 : ℝ)) ∧
        (∀ J n t, t ∈ Ioc (aJ J n) (bJ J n) →
          ‖Trapid J n t‖ ≤ Brad J + Crap J * hJ J n ^ (1 - 1 / 100 : ℝ) +
            Drap J * hJ J n ^ (1 - 2 / 100 : ℝ)) ∧
        Tendsto (fun J ↦ Brad J * M J) atTop (𝓝 0) ∧ Tendsto η atTop (𝓝 0) ∧
        (∀ J, Tendsto (r J) atTop (𝓝 0)) ∧
        (∀ J, ∀ᶠ n in atTop,
          |graphJoinEvaluatedRadianPairing Bcomp χ ρ (qP J) (phase n) (H n) (N n) (zP n) +
            graphJoinEvaluatedRadianPairing Bcomp χ ρ (qM J) (phase n) (H n) (N n) (zM n) -
            (Vrow J n + driftRow J n + rootRow J n)| ≤ η J + r J n)) :
    ∀ f : (Fin 12 → ℝ) → ℝ, ContDiff ℝ ∞ f →
      (∫ x, fderiv ℝ f x (graphJoinScaleFaceField k mom Ω δ c ψ x (uP x)).1 +
        (graphJoinScaleFaceField k mom Ω δ c ψ x (uP x)).2 * f x ∂(S.μPlus.restrict D).map eP) +
      (∫ x, fderiv ℝ f x (graphJoinScaleFaceField k mom Ω δ c ψ x (uM x)).1 +
        (graphJoinScaleFaceField k mom Ω δ c ψ x (uM x)).2 * f x ∂(S.μMinus.restrict D).map eM) = 0 := by
  refine S.scaleFace_weak_stationarity_of_row_limits hD heP heM hA huP huM hpairP hpairM
    fun f hf ↦ ?_
  obtain ⟨qP, qM, MP, MM, sym, symt, b₁, aJ, bJ, hJ, Hloc, Z,
    Tedge, Ttop, Tdef, Trapid, α, Atop, Ctop, Crap, Drap, M, εEdge, εDef, Brad, η, r,
    hq, hMP, hMM, hbP, hbM, hdP, hdM, hbal, hsplit, hrapEq, hab, hh, hh₀, hh₁,
    hα, hAtop, hCtop, hBrad, hCrap, hDrap, hHloc, hZ, hTedge, hTtop, hTdef, hTrapid, hM,
    hεEdge, hεDef, hεEdge₀, hεDef₀, hBedge, hBdef, hBtop, hBrap, hBM, hη, hr, hcompare⟩ :=
    hrows f hf
  have hrapid_all (J : ℕ) :=
    graphJoin_logBand_rapid_row_bound (hab J) (hh J) (hh₀ J) (hBrad J) (hCrap J) (hDrap J)
      (hZ J) (hTrapid J) (hM J) (hBrap J)
  choose s hs hsbound using hrapid_all
  refine ⟨qP, qM, MP, MM, sym, symt, b₁,
    fun J n ↦ (∫ t in aJ J n..bJ J n, ⟪Z J n t, Tedge J n t (Z J n t)⟫_ℂ).re,
    fun J n ↦ (∫ t in aJ J n..bJ J n, ⟪Z J n t, Ttop J n t (Z J n t)⟫_ℂ).re,
    fun J n ↦ (∫ t in aJ J n..bJ J n, ⟪Z J n t, Tdef J n t (Z J n t)⟫_ℂ).re,
    fun J ↦ Brad J * M J, η, r, s,
    hq, hMP, hMM, hbP, hbM, hdP, hdM, hbal, hsplit, ?_, ?_, ?_, hBM, hη, hr, hs, ?_, hcompare⟩
  · intro J
    exact graphJoin_tendsto_slab_pairing_re_of_operator_bound
      (hab J) (hZ J) (hTedge J) (hM J) hεEdge hεEdge₀ (hBedge J)
  · intro J
    exact graphJoin_logBand_top_row_limit
      (hab J) (hh J) (hh₀ J) (hh₁ J) (hα J) (hAtop J) (hCtop J)
      (hHloc J) (hZ J) (hTtop J) (hM J) (hBtop J)
  · intro J
    exact graphJoin_tendsto_slab_pairing_re_of_operator_bound
      (hab J) (hZ J) (hTdef J) (hM J) hεDef hεDef₀ (hBdef J)
  · intro J
    filter_upwards [hrapEq J] with n hn
    rw [hn]
    exact hsbound J n

/-- Assemble a `GraphJoinRayTube` on the finite-scale face neighbourhood `D` (Section 8.9),
restating `graphJoinScaleFaceTube_of_row_limits` with the edge, top, defect, and rapid row limits
discharged from slab operator bounds. -/
theorem graphJoinScaleFaceTube_of_operator_bounds
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {outer : ℝ} {p m : Measure ↥(Carrier outer)}
    {b : P × (TorusPhase × Space) → Space →L[ℝ] Space}
    {B : P × (TorusPhase × Space) → Space} (p₀ : P)
    {Ω : ℝ × ℝ} {δ c c₀ C₀ : ℝ}
    {x₀ : ↥(Carrier outer)} (hx₀ : 0 < x₀.val.2.2.2.2)
    (hphase : ∀ x : ↥(Carrier outer), graphJoinChartPhase x.val.1 ∈ torusPhaseSet)
    (hb : ContDiff ℝ 2 b) (hB : ContDiff ℝ 2 B)
    (hΩ : Ω.1 ≠ 0) (hδ : 0 ≤ 1 + δ) (hc : 0 < 2 * c + 1) (hcoeff : 0 < 2 * c - δ)
    (hpos_b : ∀ q ∈ torusPhaseSet ×ˢ
        (closedBall (0 : Space) (outer + 1) ×ˢ
          (Icc ((x₀.val.2.2.2.2 / 2) / (1 + x₀.val.2.2.2.2 / 2)) 1 ×ˢ
            Metric.sphere (0 : Space) 1)),
      0 < ⟪b (p₀, q.1, q.2.1) q.2.2.2, q.2.2.2⟫_ℝ)
    {S : Set (TorusRayPhase Space)}
    (hS : ∀ q ∈ torusPhaseSet ×ˢ
        (closedBall (0 : Space) (outer + 1) ×ˢ
          (Icc ((x₀.val.2.2.2.2 / 2) / (1 + x₀.val.2.2.2.2 / 2)) 1 ×ˢ
            Metric.sphere (0 : Space) 1)),
      ∀ l > 0, resolvedRayBlowDown
        (highRayWithMagnitude (graphJoinLimitMagnitude b p₀) q l) ∈ S)
    (geo : torusBandPathGeometry S (graphJoinLimitMagnitude b p₀)
      (torusRayVelocity (graphJoinLimitMagnitude b p₀) (graphJoinLimitMomentum B p₀) Ω δ)
      (10 / (x₀.val.2.2.2.2 / 2)))
    (hc₀ : 0 < c₀) (hcC : c₀ ≤ C₀)
    (hlight : ∀ (y : ℝ → TorusRayPhase Space) (s t σ : ℝ), s ≠ t →
      (σ = 1 ∨ σ = -1) → MapsTo y (uIcc s t) S →
      AbsolutelyContinuousOnInterval y s t →
      (∀ᵐ u ∂volume.restrict (uIcc s t),
        HasDerivAt y (torusRayVelocity (graphJoinLimitMagnitude b p₀)
          (graphJoinLimitMomentum B p₀) Ω δ (y u) σ) u) →
      Nonempty (HighPhysicalNullArc (fun u ↦ graphJoinLimitMagnitude b p₀ (y u))
        s t σ δ c₀ C₀))
    {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ}
    {phase : ℕ → ℝ → WeylPhaseAmbient} {H N : ℕ → ℝ → ℝ}
    {zP zM : ℕ → FT → ℂ}
    (hpairP : ∀ {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
      Tendsto (fun n ↦ graphJoinEvaluatedRadianPairing Bcomp χ ρ q (phase n) (H n) (N n) (zP n))
        atTop (𝓝 (∫ x : Carrier outer, q x ∂p)))
    (hpairM : ∀ {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
      Tendsto (fun n ↦ graphJoinEvaluatedRadianPairing Bcomp χ ρ q (phase n) (H n) (N n) (zM n))
        atTop (𝓝 (∫ x : Carrier outer, q x ∂m)))
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] :
    let l₀ := x₀.val.2.2.2.2 / 2
    let D : Set ↥(Carrier outer) := {x | l₀ / (1 + l₀) < x.val.2.2.2.2}
    let k := graphJoinLimitMagnitude b p₀
    let mom := graphJoinLimitMomentum B p₀
    let d : ResolvedRayPhase Space → ℝ := fun q ↦ highCompactRadius q - 10 / 11
    let K₀ : Set (ResolvedRayPhase Space) :=
      torusPhaseSet ×ˢ (closedBall (0 : Space) (outer + 1) ×ˢ
        (Icc (l₀ / (1 + l₀)) 1 ×ˢ Metric.sphere (0 : Space) 1))
    let K : Set (Fin 12 → ℝ) := graphJoinScaleFaceEquiv '' signLiftStateSet d K₀
    let eP : ↥(Carrier outer) → Fin 12 → ℝ :=
      fun x ↦ graphJoinScaleFaceEquiv (signLiftGraph d true (graphJoinCarrierChart x.val))
    let eM : ↥(Carrier outer) → Fin 12 → ℝ :=
      fun x ↦ graphJoinScaleFaceEquiv (signLiftGraph d false (graphJoinCarrierChart x.val))
    (∀ᵐ x ∂(p.restrict D + m.restrict D), ‖x.val.2.2.1‖ = 1) →
    ∃ ψ : ResolvedRayPhase Space → ℝ, Continuous ψ ∧ (∀ q ∈ K₀, ψ q = 1) ∧
      ∀ (Craw : Set ((Fin 12 → ℝ) × ℝ)) (uP uM : (Fin 12 → ℝ) → ℝ),
        Craw ⊆ K ×ˢ Icc (-1 : ℝ) 1 →
        (∀ x v, (x, v) ∈ Craw → (10 : ℝ) / 11 < x 7 →
          (0 < x 11 → v = 1) ∧ (x 11 < 0 → v = -1)) →
        AEMeasurable uP ((p.restrict D).map eP) →
        AEMeasurable uM ((m.restrict D).map eM) →
        (∀ᵐ x ∂(p.restrict D).map eP,
          x ∈ K ∧ uP x ∈ controlInterval (closure Craw) x) →
        (∀ᵐ x ∂(m.restrict D).map eM,
          x ∈ K ∧ uM x ∈ controlInterval (closure Craw) x) →
        Continuous (fun z : (Fin 12 → ℝ) × ℝ ↦
          graphJoinScaleFaceField k mom Ω δ c ψ z.1 z.2) →
        (∀ f : (Fin 12 → ℝ) → ℝ, ContDiff ℝ ∞ f →
          let A := graphJoinScaleFaceField k mom Ω δ c ψ
          let FP := fun x ↦ fderiv ℝ f x (A x (uP x)).1 + (A x (uP x)).2 * f x
          let FM := fun x ↦ fderiv ℝ f x (A x (uM x)).1 + (A x (uM x)).2 * f x
          ∃ (qP qM : ℕ → WeylTestAmbient → ℝ) (MP MM : ↥(Carrier outer) → ℝ)
            (Vrow driftRow rootRow : ℕ → ℕ → ℝ)
            (aJ bJ hJ : ℕ → ℕ → ℝ) (Hloc : ℕ → ℕ → ℝ → ℝ)
            (Z : ℕ → ℕ → ℝ → E)
            (Tedge Ttop Tdef Trapid : ℕ → ℕ → ℝ → E →L[ℂ] E)
            (α Atop Ctop Crap Drap M : ℕ → ℝ)
            (εEdge εDef Brad η : ℕ → ℝ) (r : ℕ → ℕ → ℝ),
            let edgeRow J n := (∫ t in aJ J n..bJ J n, ⟪Z J n t, Tedge J n t (Z J n t)⟫_ℂ).re
            let topRow J n := (∫ t in aJ J n..bJ J n, ⟪Z J n t, Ttop J n t (Z J n t)⟫_ℂ).re
            let defectRow J n := (∫ t in aJ J n..bJ J n, ⟪Z J n t, Tdef J n t (Z J n t)⟫_ℂ).re
            let rapidRow J n := (∫ t in aJ J n..bJ J n, ⟪Z J n t, Trapid J n t (Z J n t)⟫_ℂ).re
            (∀ J, ContDiff ℝ ∞ (qP J) ∧ ContDiff ℝ ∞ (qM J)) ∧
            Integrable MP p ∧ Integrable MM m ∧
            (∀ J, ∀ᵐ x : Carrier outer ∂p, ‖qP J x‖ ≤ MP x) ∧
            (∀ J, ∀ᵐ x : Carrier outer ∂m, ‖qM J x‖ ≤ MM x) ∧
            (∀ᵐ x : Carrier outer ∂p,
              Tendsto (fun J ↦ qP J x) atTop (𝓝 (D.indicator (FP ∘ eP) x))) ∧
            (∀ᵐ x : Carrier outer ∂m,
              Tendsto (fun J ↦ qM J x) atTop (𝓝 (D.indicator (FM ∘ eM) x))) ∧
            (∀ J, ∀ᶠ n in atTop,
              Vrow J n + driftRow J n + rootRow J n + rapidRow J n +
                (edgeRow J n + topRow J n + defectRow J n) = 0) ∧
            (∀ J n, aJ J n ≤ bJ J n) ∧
            (∀ J, Tendsto (hJ J) atTop (𝓝 0)) ∧
            (∀ J n, 0 < hJ J n) ∧ (∀ J n, hJ J n < 1) ∧
            (∀ J, 0 < α J) ∧ (∀ J, 0 ≤ Atop J) ∧ (∀ J, 0 ≤ Ctop J) ∧
            (∀ J, 0 ≤ Brad J) ∧ (∀ J, 0 ≤ Crap J) ∧ (∀ J, 0 ≤ Drap J) ∧
            (∀ J n t, t ∈ Ioc (aJ J n) (bJ J n) → 0 < Hloc J n t ∧ Hloc J n t ≤ hJ J n) ∧
            (∀ J n, MemLp (Z J n) 2 (volume.restrict (Ioc (aJ J n) (bJ J n)))) ∧
            (∀ J n, AEStronglyMeasurable (fun t ↦ Tedge J n t (Z J n t))
              (volume.restrict (Ioc (aJ J n) (bJ J n)))) ∧
            (∀ J n, AEStronglyMeasurable (fun t ↦ Ttop J n t (Z J n t))
              (volume.restrict (Ioc (aJ J n) (bJ J n)))) ∧
            (∀ J n, AEStronglyMeasurable (fun t ↦ Tdef J n t (Z J n t))
              (volume.restrict (Ioc (aJ J n) (bJ J n)))) ∧
            (∀ J n, AEStronglyMeasurable (fun t ↦ Trapid J n t (Z J n t))
              (volume.restrict (Ioc (aJ J n) (bJ J n)))) ∧
            (∀ J n, (∫ t in Ioc (aJ J n) (bJ J n), ‖Z J n t‖ ^ 2) ≤ M J) ∧
            Tendsto εEdge atTop (𝓝 0) ∧ Tendsto εDef atTop (𝓝 0) ∧
            (∀ J, 0 ≤ εEdge J) ∧ (∀ J, 0 ≤ εDef J) ∧
            (∀ J n t, t ∈ Ioc (aJ J n) (bJ J n) → ‖Tedge J n t‖ ≤ εEdge n) ∧
            (∀ J n t, t ∈ Ioc (aJ J n) (bJ J n) → ‖Tdef J n t‖ ≤ εDef n) ∧
            (∀ J n t, t ∈ Ioc (aJ J n) (bJ J n) →
              ‖Ttop J n t‖ ≤ Atop J * (Real.log (1 / Hloc J n t) / α J)⁻¹ +
                Ctop J * Hloc J n t ^ (1 - 1 / 100 : ℝ)) ∧
            (∀ J n t, t ∈ Ioc (aJ J n) (bJ J n) →
              ‖Trapid J n t‖ ≤ Brad J + Crap J * hJ J n ^ (1 - 1 / 100 : ℝ) +
                Drap J * hJ J n ^ (1 - 2 / 100 : ℝ)) ∧
            Tendsto (fun J ↦ Brad J * M J) atTop (𝓝 0) ∧ Tendsto η atTop (𝓝 0) ∧
            (∀ J, Tendsto (r J) atTop (𝓝 0)) ∧
            (∀ J, ∀ᶠ n in atTop,
              |graphJoinEvaluatedRadianPairing Bcomp χ ρ (qP J) (phase n) (H n) (N n) (zP n) +
                graphJoinEvaluatedRadianPairing Bcomp χ ρ (qM J) (phase n) (H n) (N n) (zM n) -
                (Vrow J n + driftRow J n + rootRow J n)| ≤ η J + r J n)) →
        D ∈ 𝓝[graphJoinFaceSet outer] x₀ ∧ Nonempty (GraphJoinRayTube outer p m D) := by
  intro l₀ D k mom d K₀ K eP eM hunit
  have hD : MeasurableSet D :=
    (isOpen_lt continuous_const
      (continuous_snd.snd.snd.snd.comp continuous_subtypeVal)).measurableSet
  have hd_smooth : ContDiff ℝ ∞ d :=
    (highCompactRadius (E := Space)).contDiff.sub contDiff_const
  have heP : Measurable eP :=
    (graphJoinScaleFaceEquiv.continuous.comp
      ((contDiff_signLiftGraph le_rfl hd_smooth true).continuous.comp
        (graphJoinCarrierChart.continuous.comp continuous_subtypeVal))).measurable
  have heM : Measurable eM :=
    (graphJoinScaleFaceEquiv.continuous.comp
      ((contDiff_signLiftGraph le_rfl hd_smooth false).continuous.comp
        (graphJoinCarrierChart.continuous.comp continuous_subtypeVal))).measurable
  obtain ⟨ψ, hψ_cont, hψ_K₀, hbuild⟩ :=
    graphJoinScaleFaceTube_of_path_geometry p₀ hx₀ hphase hb hB hΩ hδ hc hcoeff
      hpos_b hS geo hc₀ hcC hlight hunit
  refine ⟨ψ, hψ_cont, hψ_K₀, fun Craw uP uM hsub hsign huP huM hP hM hA hrows ↦ ?_⟩
  exact hbuild Craw uP uM hsub hsign huP huM hP hM
    (graphJoinScaleFace_weak_stationarity_of_operator_bounds hD heP heM hA huP huM
      hpairP hpairM hrows)

end DischargedStationarity

end NLW
