module

public import NLW.Acoustic.GraphProfileBounds
public import NLW.Acoustic.GraphEquationClosure
public import NLW.Acoustic.GraphAxisSeries

/-! # Physical Cauchy closure with canonical graph profiles

A smooth solution of the correction equation on the graph cylinder yields
compactly supported Cauchy data and finite-time blowup at the same power.
The geometric bounds supply the mass and trial density, and the fast-angle
expansion and weighted correction control the solution along the axis.
-/

public section

open Function Metric Set
open scoped BigOperators ContDiff RealInnerProductSpace

namespace NLW

/-- A uniform quadratic trial bound on the axis suffices for physical Cauchy
closure with the canonical mass and density. The correction equation is
imposed in graph coordinates and the correction estimate uses its original
weighted scale. Any positive period of the leading oscillator is sufficient. -/
theorem exists_forward_blowup_of_canonical_graph_quadratic
    {p : ℕ} (hp : 1 < p) {a₀ B R ε wMin wMax : ℝ} (hR : 1 < R)
    {ψ V q : ℝ × Space → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (Ioi a₀ ×ˢ ball 0 R))
    (hV : ContDiffOn ℝ ∞ V (Ioi a₀ ×ˢ ball 0 R))
    (hq : ContDiffOn ℝ ∞ q (Ioi a₀ ×ˢ ball 0 R))
    (hB : ∀ z ∈ Ioi a₀ ×ˢ ball 0 R, |ψ z| ≤ B)
    (hε : 0 < ε) (hwMin : 0 < wMin) (hwMax : 0 < wMax)
    (hgap : ∀ z ∈ Ioi a₀ ×ˢ ball 0 R,
      let g := gradient (fun y => ψ (z.1, y)) z.2
      ‖g‖ + ε ≤ 1 - ⟪g, z.2⟫)
    (hw : ∀ z ∈ Ioi a₀ ×ˢ ball 0 R,
      wMin ≤ phaseGraphSlope 1 ψ z ∧ phaseGraphSlope 1 ψ z ≤ wMax)
    {h δ τ CV Cq : ℝ} {P : ℝ → ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hτ : 0 < τ)
    (hperiod : Periodic P τ) (hP : 0 < P 0)
    (hVQuadratic : ∀ a > a₀, |V (a, 0) - P (1 / (δ * acousticScale h δ a))| ≤
      CV * acousticScale h δ a ^ 2)
    (hqWeighted : ∀ z ∈ Ioi a₀ ×ˢ ball 0 R,
      |q z| ≤ Cq * acousticScale h δ z.1 ^ (-20 : ℝ) * Real.exp (-100 * δ * z.1))
    (heq :
      let m := physicalGraphMass ψ
      let σ := physicalGraphSigma p ψ
      let H := fun z : ℝ × Space => acousticScale h δ z.1
      let A := fun z => (m z / H z) ^ (2 / ((p : ℝ) - 1))
      let D := fun z => A z * σ z ^ (-(1 / 2) : ℝ)
      ∀ z ∈ Ioi a₀ ×ˢ ball 0 R,
        (graphWaveOperator ψ (fun r => D r * q r) z +
            (p : ℝ) * (A z * V z) ^ (p - 1) * (D z * q z)) / (m z ^ 2 * D z) =
          -(σ z ^ (1 / 2 : ℝ) * (H z ^ 2)⁻¹ *
            (H z ^ 2 / (m z ^ 2 * A z) *
              (graphWaveOperator ψ (fun r => A r * V r) z + (A z * V z) ^ p))) -
            physicalNonlinearRemainder p (H z) (σ z) (V z) (q z)) :
    ∃ (u₀ u₁ : Space → ℝ) (T : ℝ) (u : ℝ → Space → ℝ),
      ContDiff ℝ ∞ u₀ ∧ HasCompactSupport u₀ ∧
      ContDiff ℝ ∞ u₁ ∧ HasCompactSupport u₁ ∧
      0 < T ∧ IsForwardSolution p u₀ u₁ T u ∧
      (¬ ∃ (S : ℝ) (v : ℝ → Space → ℝ),
        T < S ∧ IsForwardSolution p u₀ u₁ S v ∧
        ∀ t ∈ Ico 0 T, ∀ x, v t x = u t x) ∧
      (∀ M η : ℝ, 0 < η →
        ∃ t ∈ Ico 0 T, T - η < t ∧ ∃ x, M < |u t x|) := by
  obtain ⟨hm, hσ, c, hc, hmLower, hσLower⟩ :=
    physicalGraph_profiles_for_closure hp hψ hε hwMin hwMax hB hgap hw
  have hslope (z) (hz : z ∈ Ioi a₀ ×ˢ ball (0 : Space) R) :
      0 < 1 + fderiv ℝ ψ z (1, 0) := by
    simpa only [phaseGraphSlope, one_mul] using hwMin.trans_le (hw z hz).1
  let C := max 0 (max CV Cq)
  have hC : 0 ≤ C := le_max_left _ _
  have hCV : CV ≤ C := (le_max_left CV Cq).trans (le_max_right _ _)
  have hCq : Cq ≤ C := (le_max_right CV Cq).trans (le_max_right _ _)
  refine exists_forward_blowup_of_graph_correction_eq hp hR hψ hm hσ hV hq hB hslope
    hδ hh hc hτ hperiod hP hC hmLower hσLower ?_ ?_ heq
  · intro a ha
    exact (hVQuadratic a ha).trans (mul_le_mul_of_nonneg_right hCV (sq_nonneg _))
  · intro a ha
    have haxis : (a, 0) ∈ Ioi a₀ ×ˢ ball (0 : Space) R :=
      ⟨ha, mem_ball_self (zero_lt_one.trans hR)⟩
    calc
      |q (a, 0)| ≤ Cq * h ^ (-20 : ℝ) * Real.exp (-80 * δ * a) :=
        graph_closure_q_bound_of_weighted hh (hqWeighted (a, 0) haxis)
      _ ≤ C * h ^ (-20 : ℝ) * Real.exp (-80 * δ * a) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCq (Real.rpow_nonneg hh.le _)) (Real.exp_nonneg _)

/-- For an exact truncated evaluation with zero first-order coefficient,
uniform bounds on one fast period yield the quadratic trial estimate. The
starting time can be moved forward until the acoustic scale is at most one. -/
theorem exists_forward_blowup_of_canonical_graph_truncated
    {p : ℕ} (hp : 1 < p) {a₀ B R ε wMin wMax : ℝ} (hR : 1 < R)
    {ψ V q : ℝ × Space → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (Ioi a₀ ×ˢ ball 0 R))
    (hV : ContDiffOn ℝ ∞ V (Ioi a₀ ×ˢ ball 0 R))
    (hq : ContDiffOn ℝ ∞ q (Ioi a₀ ×ˢ ball 0 R))
    (hB : ∀ z ∈ Ioi a₀ ×ˢ ball 0 R, |ψ z| ≤ B)
    (hε : 0 < ε) (hwMin : 0 < wMin) (hwMax : 0 < wMax)
    (hgap : ∀ z ∈ Ioi a₀ ×ˢ ball 0 R,
      let g := gradient (fun y => ψ (z.1, y)) z.2
      ‖g‖ + ε ≤ 1 - ⟪g, z.2⟫)
    (hw : ∀ z ∈ Ioi a₀ ×ˢ ball 0 R,
      wMin ≤ phaseGraphSlope 1 ψ z ∧ phaseGraphSlope 1 ψ z ≤ wMax)
    {h δ τ Cq : ℝ} {P : ℝ → ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hτ : 0 < τ)
    (hperiod : Periodic P τ) (hP : 0 < P 0)
    {N : ℕ} {W : ℕ → (ℝ × Space) → ℝ → ℝ} {M : ℕ → ℝ}
    (hseries : EqOn V (truncatedGraphSeries h δ N P (acousticFastPhase h δ) 0 W)
      (Ioi a₀ ×ˢ ball 0 R))
    (hWperiod : ∀ i ∈ Finset.Icc 2 N, ∀ a > a₀, Periodic (W i (a, 0)) τ)
    (hW : ∀ i ∈ Finset.Icc 2 N, ∀ a > a₀, ∀ s ∈ Icc 0 τ, |W i (a, 0) s| ≤ M i)
    (hqWeighted : ∀ z ∈ Ioi a₀ ×ˢ ball 0 R,
      |q z| ≤ Cq * acousticScale h δ z.1 ^ (-20 : ℝ) * Real.exp (-100 * δ * z.1))
    (heq :
      let m := physicalGraphMass ψ
      let σ := physicalGraphSigma p ψ
      let H := fun z : ℝ × Space => acousticScale h δ z.1
      let A := fun z => (m z / H z) ^ (2 / ((p : ℝ) - 1))
      let D := fun z => A z * σ z ^ (-(1 / 2) : ℝ)
      ∀ z ∈ Ioi a₀ ×ˢ ball 0 R,
        (graphWaveOperator ψ (fun r => D r * q r) z +
            (p : ℝ) * (A z * V z) ^ (p - 1) * (D z * q z)) / (m z ^ 2 * D z) =
          -(σ z ^ (1 / 2 : ℝ) * (H z ^ 2)⁻¹ *
            (H z ^ 2 / (m z ^ 2 * A z) *
              (graphWaveOperator ψ (fun r => A r * V r) z + (A z * V z) ^ p))) -
            physicalNonlinearRemainder p (H z) (σ z) (V z) (q z)) :
    ∃ (u₀ u₁ : Space → ℝ) (T : ℝ) (u : ℝ → Space → ℝ),
      ContDiff ℝ ∞ u₀ ∧ HasCompactSupport u₀ ∧
      ContDiff ℝ ∞ u₁ ∧ HasCompactSupport u₁ ∧
      0 < T ∧ IsForwardSolution p u₀ u₁ T u ∧
      (¬ ∃ (S : ℝ) (v : ℝ → Space → ℝ),
        T < S ∧ IsForwardSolution p u₀ u₁ S v ∧
        ∀ t ∈ Ico 0 T, ∀ x, v t x = u t x) ∧
      (∀ M η : ℝ, 0 < η →
        ∃ t ∈ Ico 0 T, T - η < t ∧ ∃ x, M < |u t x|) := by
  let a₁ := max a₀ (Real.log h / δ)
  have htail : Ioi a₁ ×ˢ ball (0 : Space) R ⊆ Ioi a₀ ×ˢ ball 0 R :=
    fun _ hz => ⟨(le_max_left _ _).trans_lt hz.1, hz.2⟩
  have hscale : acousticScale h δ a₁ ≤ 1 := by
    have hlog : Real.log h ≤ δ * a₁ := by
      rw [mul_comm]
      exact (div_le_iff₀ hδ).mp (le_max_right _ _)
    calc
      acousticScale h δ a₁ ≤ h * Real.exp (-Real.log h) := by
        apply mul_le_mul_of_nonneg_left _ hh.le
        apply Real.exp_le_exp.mpr
        rw [neg_mul]
        exact neg_le_neg hlog
      _ = 1 := by rw [Real.exp_neg, Real.exp_log hh, mul_inv_cancel₀ hh.ne']
  have hbound (i) (hi : i ∈ Finset.Icc 2 N) (a : ℝ) (ha : a₁ < a) (s : ℝ) :
      |W i (a, 0) s| ≤ M i := by
    have ha₀ : a₀ < a := (le_max_left _ _).trans_lt ha
    have hmem : W i (a, 0) s ∈ W i (a, 0) '' Icc 0 τ := by
      rw [show W i (a, 0) '' Icc 0 τ = range (W i (a, 0)) by
        simpa only [zero_add] using (hWperiod i hi a ha₀).image_Icc hτ 0]
      exact mem_range_self s
    obtain ⟨r, hr, hre⟩ := hmem
    rw [← hre]
    exact hW i hi a ha₀ r hr
  have htrial := abs_truncated_graph_series_axis_le (P := P)
    hh.le hδ hscale (V₁ := (0 : (ℝ × Space) → ℝ → ℝ)) (fun _ _ _ => rfl) hbound
  refine exists_forward_blowup_of_canonical_graph_quadratic (a₀ := a₁)
    (CV := ∑ i ∈ Finset.Icc 2 N, M i) hp hR
    (hψ.mono htail) (hV.mono htail) (hq.mono htail) (fun z hz => hB z (htail hz))
    hε hwMin hwMax (fun z hz => hgap z (htail hz)) (fun z hz => hw z (htail hz))
    hh hδ hτ hperiod hP ?_ (fun z hz => hqWeighted z (htail hz))
    (fun z hz => heq z (htail hz))
  intro a ha
  have haxis : (a, 0) ∈ Ioi a₁ ×ˢ ball (0 : Space) R :=
    ⟨ha, mem_ball_self (zero_lt_one.trans hR)⟩
  rw [hseries (htail haxis)]
  exact htrial a ha

end NLW

end
