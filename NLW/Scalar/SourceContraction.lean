module

public import NLW.Scalar.LateSpace
public import NLW.Scalar.EncodedResidual
public import NLW.Scalar.NonproductOperator

/-! # The decoded fixed point on late source tails

The source equation in Section 9.4 is solved in weighted complex L² coordinates. Decoding transports
its finite polynomial identity to the product measure.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal Topology

namespace NLW

/-- An affine finite sum identity in source coordinates is equivalent to the
corresponding almost-everywhere identity for the decoded representative. -/
theorem sourceDecode_eq_sub_sum_iff
    {μ : Measure (ℝ × Space)} {H f : ℝ → ℝ} {W : ℝ × Space → ℝ}
    {ι : Type*} (s : Finset ι) (F U : Lp ℂ 2 μ) (V : ι → Lp ℂ 2 μ)
    (R : ℝ × Space → ℂ) (Q : ι → ℝ × Space → ℂ)
    (hpos : ∀ᵐ z ∂μ, 0 < H z.1 ∧ H z.1 < 1 ∧ 0 < W z)
    (hR : sourceDecode H f W U =ᵐ[μ] R)
    (hQ : ∀ i ∈ s, sourceDecode H f W (V i) =ᵐ[μ] Q i) :
    F = U - ∑ i ∈ s, V i ↔
      ∀ᵐ z ∂μ, sourceDecode H f W F z = R z - ∑ i ∈ s, Q i z := by
  have hsum : ∀ᵐ z ∂μ, (∑ i ∈ s, V i : Lp ℂ 2 μ) z = ∑ i ∈ s, V i z :=
    Lp.coeFn_fun_finsetSum s V
  have hsumDecode : ∀ᵐ z ∂μ,
      (∑ i ∈ s, sourceDecode H f W (V i) z) = ∑ i ∈ s, Q i z :=
    by
      filter_upwards [eventuallyEq_sum hQ] with z hz
      simpa only [Finset.sum_apply] using hz
  have hdecode : sourceDecode H f W (U - ∑ i ∈ s, V i : Lp ℂ 2 μ) =ᵐ[μ]
      (fun z ↦ R z - ∑ i ∈ s, Q i z) := by
    filter_upwards [Lp.coeFn_sub U (∑ i ∈ s, V i), hsum, hR, hsumDecode]
      with z hz hsumz hRz hQz
    rw [sourceDecode, hz, Pi.sub_apply, hsumz, smul_sub, Finset.smul_sum]
    exact congrArg₂ (· - ·) hRz hQz
  constructor
  · intro h
    rw [h]
    exact hdecode
  · intro h
    have hEq : sourceDecode H f W F =ᵐ[μ]
        sourceDecode H f W (U - ∑ i ∈ s, V i : Lp ℂ 2 μ) :=
      (show sourceDecode H f W F =ᵐ[μ] (fun z ↦ R z - ∑ i ∈ s, Q i z) from h).trans
        hdecode.symm
    apply Lp.ext
    filter_upwards [hEq, hpos] with z hz hposz
    exact (smul_right_injective ℂ
      (inv_ne_zero (sourceTotalWeight_pos (f := f) hposz.1 hposz.2.1 hposz.2.2).ne')) hz

/-- Promote late fixed points of continuous multilinear coordinate maps to
unique solutions of the decoded equation in the coordinate unit ball. -/
theorem eventually_existsUnique_sourceDecode_fixedPoint_of_nonproduct_bound
    {p : ℕ} {h δ : ℝ} {H f : ℝ → ℝ} {W : ℝ × Space → ℝ}
    (hh : 0 < h) (hδ : 0 < δ)
    (U : ∀ t, Lp ℂ 2 (sourceTailMeasure t))
    (B : ∀ t, ∀ l : ℕ, ContinuousMultilinearMap ℝ
      (fun _ : Fin l ↦ Lp ℂ 2 (sourceTailMeasure t)) (Lp ℂ 2 (sourceTailMeasure t)))
    (R : ℝ × Space → ℂ)
    (Q : ∀ t, ℕ → Lp ℂ 2 (sourceTailMeasure t) → ℝ × Space → ℂ)
    (hpos : ∀ᶠ t in atTop, ∀ᵐ z ∂sourceTailMeasure t, 0 < H z.1 ∧ H z.1 < 1 ∧ 0 < W z)
    (hRdecode : ∀ᶠ t in atTop, sourceDecode H f W (U t) =ᵐ[sourceTailMeasure t] R)
    (hBdecode : ∀ᶠ t in atTop, ∀ l ∈ Finset.Icc 2 p, ∀ F,
      sourceDecode H f W (B t l (fun _ ↦ F)) =ᵐ[sourceTailMeasure t] Q t l F)
    (hR : Tendsto (fun t ↦ ‖U t‖) atTop (𝓝 0))
    (hBbound : ∀ l ∈ Finset.Icc 2 p, ∃ C : ℝ, ∀ᶠ t in atTop,
      ‖B t l‖ ≤ C * (⨆ a : Ioi t, nonproductWeight h δ l a)) :
    ∀ᶠ t in atTop, ∃! F : Lp ℂ 2 (sourceTailMeasure t),
      ‖F‖ ≤ 1 ∧ ∀ᵐ z ∂sourceTailMeasure t,
        sourceDecode H f W F z = R z - ∑ l ∈ Finset.Icc 2 p, Q t l F z := by
  filter_upwards [eventually_existsUnique_multilinear_fixedPoint_family_of_nonproduct_bound
    hh hδ U B hR hBbound, hpos, hRdecode, hBdecode] with t hfixed hpost hRt hBt
  have hequiv (F : Lp ℂ 2 (sourceTailMeasure t)) :=
    sourceDecode_eq_sub_sum_iff (Finset.Icc 2 p) F (U t) (fun l ↦ B t l (fun _ ↦ F))
      R (fun l ↦ Q t l F) hpost hRt (fun l hl ↦ hBt l hl F)
  obtain ⟨F, ⟨hF, heq⟩, huniq⟩ := hfixed
  exact ⟨F, ⟨hF, (hequiv F).1 heq⟩, fun G hG ↦ huniq G ⟨hG.1, (hequiv G).2 hG.2⟩⟩

section

variable {p : ℕ} {h δ C D D_R Cq t₀ : ℝ}
  {levels : ℝ → Finset ℕ} {K : ℕ → ℝ} {Δ : ℕ → ℝ → ℝ}

local notation "E[" t "]" => Lp ℂ 2 (sourceTailMeasure t)
local notation "μ[" t "]" => (volume.restrict (Ioi t) : Measure ℝ)
local notation "H" => (fun a : ℝ ↦ h * Real.exp (-δ * a))
local notation "F₀" => (fun a : ℝ ↦ 100 * δ * a)
local notation "W" => sourcePlusWeight levels K Δ F₀ H C
local notation "f" => sourceFullExponent levels Δ F₀
local notation "U" => (fun a (x : Space) ↦ W (a, x) * d4 (H a) (japaneseBracket x))
/-- The residual slice bound and schedule yield the decoded residual and its
vanishing coordinate norm for the late fixed-point argument. The input maps
are continuous real multilinear and satisfy their own tail estimates. -/
theorem eventually_existsUnique_sourceDecode_fixedPoint_of_residual_slice
    (R : ℝ × Space → ℂ)
    (B : ∀ t, ∀ l : ℕ, ContinuousMultilinearMap ℝ (fun _ : Fin l ↦ E[t]) (E[t]))
    (Q : ∀ t, ℕ → E[t] → ℝ × Space → ℂ)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (ht₀ : 0 ≤ t₀) (hC : 1 ≤ C) (hDR : 0 ≤ D_R)
    (hactive : ∀ i, Measurable (fun a ↦ if i ∈ levels a then Δ i a else 0))
    (hcap : ∀ᵐ a ∂μ[t₀], ∀ i ∈ levels a, K i ≤ Real.log (H a)⁻¹ ^ (1 / 16 : ℝ))
    (hR : Measurable R)
    (hRslice : ∀ᵐ a ∂μ[t₀],
      let r := fun x : Space ↦ U a x • R (a, x)
      MemLp r 2 volume ∧ lpNorm r 2 volume ≤ D_R * Real.exp (F₀ a) * H a ^ 180)
    (hBdecode : ∀ᶠ t in atTop, ∀ l ∈ Finset.Icc 2 p, ∀ F,
      sourceDecode H f W (B t l (fun _ ↦ F)) =ᵐ[sourceTailMeasure t] Q t l F)
    (hBbound : ∀ l ∈ Finset.Icc 2 p, ∃ A : ℝ, ∀ᶠ t in atTop,
      ‖B t l‖ ≤ A * (⨆ a : Ioi t, nonproductWeight h δ l a)) :
    ∀ᶠ t in atTop, ∃! F : E[t], ‖F‖ ≤ 1 ∧ ∀ᵐ z ∂sourceTailMeasure t,
      sourceDecode H f W F z = R z - ∑ l ∈ Finset.Icc 2 p, Q t l F z := by
  let encoded := encodedResidual hh hh₁ hδ ht₀ hC hDR hactive hR hRslice hcap
  refine eventually_existsUnique_sourceDecode_fixedPoint_of_nonproduct_bound
    hh hδ encoded B R Q ?_ ?_ hBdecode ?_ hBbound
  · exact (eventually_ge_atTop t₀).mono fun _ ht ↦
      ae_residual_source_weights_pos hh hh₁ hδ (ht₀.trans ht)
  · exact eventually_sourceDecode_encodedResidual_ae hh hh₁ hδ ht₀ hC hDR hactive hR hRslice hcap
  · exact tendsto_norm_encodedResidual hh hh₁ hδ ht₀ hC hDR hactive hR hRslice hcap

local notation "V" => (fun a (x : Space) ↦
  thresholdWeightOut (levels a) K (fun i ↦ Δ i a) (F₀ a) C (H a)
    (japaneseBracket x) * thresholdD4 (H a) (japaneseBracket x))
local notation "fieldMass" => (fun (a : ℝ) (v : Space → ℂ) ↦
  Real.exp (F₀ a) * H a ^ (20 : ℕ) * lpNorm v 1 volume)
local notation "weightedField" => (fun (a : ℝ) (v : Space → ℂ) ↦
  lpNorm (fun x ↦ V a x • v x) 2 volume)

/-- The coefficient and residual slice estimates, threshold schedule, and
uniform bounds on the measurable real-linear field map give a unique late
solution in the coordinate unit ball. The decoded equation holds almost
everywhere in time and frequency. Each nonlinear term is the coefficient
convolved with the repeated field and scaled by the inverse square of `H`. -/
theorem eventually_existsUnique_sourceDecode_nonproduct_fixedPoint
    (c : ℕ → ℝ → Space → ℂ) (R : ℝ × Space → ℂ) (q : ∀ t, E[t] → ℝ → Space → ℂ)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (ht₀ : 0 ≤ t₀)
    (hC : 1 ≤ C) (hD : 0 ≤ D) (hDR : 0 ≤ D_R) (hCq : 0 ≤ Cq)
    (hK : ∀ i, 0 ≤ K i) (hgap : ∀ i, 10 ^ 5 * (p : ℝ) * C ^ 4 * K i < K (i + 1))
    (hactive : ∀ i, Measurable (fun a ↦ if i ∈ levels a then Δ i a else 0))
    (hΔ : ∀ᵐ a ∂μ[t₀], ∀ i ∈ levels a, 0 ≤ Δ i a ∧ Δ i a ≤ (δ / 32) * a)
    (hcap : ∀ᵐ a ∂μ[t₀], ∀ i ∈ levels a, K i ≤ Real.log (H a)⁻¹ ^ (1 / 16 : ℝ))
    (hR : Measurable R)
    (hRslice : ∀ᵐ a ∂μ[t₀],
      let r := fun x : Space ↦ U a x • R (a, x)
      MemLp r 2 volume ∧ lpNorm r 2 volume ≤ D_R * Real.exp (F₀ a) * H a ^ 180)
    (hc : ∀ l ∈ Finset.Icc 2 p, Measurable (Function.uncurry (c l)))
    (hcoeff : ∀ l ∈ Finset.Icc 2 p, ∀ᵐ a ∂μ[t₀],
      Integrable (c l a) ∧ MemLp (fun x ↦ U a x • c l a x) 2 volume ∧
        lpNorm (c l a) 1 volume ≤ D ∧
        lpNorm (fun x ↦ U a x • c l a x) 2 volume ≤ D * Real.exp (F₀ a))
    (hq : ∀ t ≥ t₀, ∀ u, Measurable (Function.uncurry (q t u)))
    (hqAdd : ∀ t ≥ t₀, ∀ x y,
      Function.uncurry (q t (x + y)) =ᵐ[sourceTailMeasure t]
        Function.uncurry (q t x) + Function.uncurry (q t y))
    (hqSmul : ∀ t ≥ t₀, ∀ (r : ℝ) u,
      Function.uncurry (q t (r • u)) =ᵐ[sourceTailMeasure t] r • Function.uncurry (q t u))
    (hfieldSlice : ∀ t ≥ t₀, ∀ u, ∀ᵐ a ∂μ[t],
      Integrable (q t u a) ∧ MemLp (fun x ↦ V a x • q t u a x) 2 volume ∧
        fieldMass a (q t u a) ≤ Cq * ‖u‖)
    (hfieldTime : ∀ t ≥ t₀, ∀ u,
      MemLp (fun a ↦ fieldMass a (q t u a)) 2 (μ[t]) ∧
        MemLp (fun a ↦ weightedField a (q t u a)) 2 (μ[t]) ∧
        lpNorm (fun a ↦ fieldMass a (q t u a)) 2 (μ[t]) ≤ Cq * ‖u‖ ∧
        lpNorm (fun a ↦ weightedField a (q t u a)) 2 (μ[t]) ≤ Cq * ‖u‖) :
    ∀ᶠ t in atTop, ∃! F : E[t], ‖F‖ ≤ 1 ∧ ∀ᵐ z ∂sourceTailMeasure t,
      sourceDecode H f W F z =
        R z - ∑ l ∈ Finset.Icc 2 p, nonproductProfile H (c l) (q t) (fun _ : Fin l ↦ F) z := by
  classical
  let BType (t : ℝ) (l : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin l ↦ E[t]) (E[t])
  let A (l : ℕ) : ℝ := 2 * ((((p : ℝ) + 1) ^ 4 * D) * ((l : ℝ) + 1)) * Cq ^ l
  let Q (t : ℝ) (l : ℕ) (F : E[t]) := nonproductProfile H (c l) (q t) (fun _ : Fin l ↦ F)
  have hoperators (t : ℝ) (ht : t₀ ≤ t) (l : ℕ) (hl : l ∈ Finset.Icc 2 p) :
      ∃ B : BType t l, ‖B‖ ≤ A l * (⨆ a : Ioi t, nonproductWeight h δ l a) ∧
        ∀ F, sourceDecode H f W (B (fun _ ↦ F)) =ᵐ[sourceTailMeasure t] Q t l F := by
    have hle : μ[t] ≤ μ[t₀] := Measure.restrict_mono_set volume (Ioi_subset_Ioi ht)
    obtain ⟨hl₂, hlp⟩ := Finset.mem_Icc.mp hl
    have hslice (u : E[t]) := hfieldSlice t ht u
    have htime (u : E[t]) := hfieldTime t ht u
    have hcoefft := ae_mono hle (hcoeff l hl)
    have hΔt := ae_mono hle hΔ
    have hcapt := ae_mono hle hcap
    let B : BType t l := nonproductOperator (c l) (q t) hh hh₁ hδ (ht₀.trans ht)
      hC hD hl₂ hlp hK hgap hactive (hc l hl) (hq t ht) (hqAdd t ht) (hqSmul t ht)
      hΔt hcoefft (fun u ↦ (hslice u).mono fun _ ha ↦ ⟨ha.1, ha.2.1⟩)
      (fun u ↦ (htime u).1) (fun u ↦ (htime u).2.1)
      (fun u ↦ (htime u).2.2.1) (fun u ↦ (htime u).2.2.2)
      (fun u ↦ (hslice u).mono fun _ ha ↦ ha.2.2) hcapt
    refine ⟨B, ?_, fun F ↦ ?_⟩
    · exact norm_nonproductOperator_le (c l) (q t) hh hh₁ hδ _ _ _ _ _ _ _ _ _ _ _ _
        _ _ _ _ _ _ _ _ _ hCq
    · exact sourceDecode_nonproductOperator_ae (c l) (q t) hh hh₁ hδ
        _ _ _ _ _ _ _ _ _ _ _ _
        _ _ _ _ _ _ _ _ _ (fun _ ↦ F)
  -- Extend the family to every time and degree for the eventual fixed-point theorem.
  let B (t : ℝ) (l : ℕ) : BType t l :=
    if ht : t₀ ≤ t then
      if hl : l ∈ Finset.Icc 2 p then (hoperators t ht l hl).choose else 0
    else 0
  have hB (t : ℝ) (ht : t₀ ≤ t) (l : ℕ) (hl : l ∈ Finset.Icc 2 p) :
      ‖B t l‖ ≤ A l * (⨆ a : Ioi t, nonproductWeight h δ l a) ∧
        ∀ F, sourceDecode H f W (B t l (fun _ ↦ F)) =ᵐ[sourceTailMeasure t] Q t l F := by
    simpa only [B, dite_eq_left ht, dite_eq_left hl] using (hoperators t ht l hl).choose_spec
  refine eventually_existsUnique_sourceDecode_fixedPoint_of_residual_slice
    R B Q hh hh₁ hδ ht₀ hC hDR hactive hcap hR hRslice ?_ ?_
  · exact (eventually_ge_atTop t₀).mono fun t ht l hl ↦ (hB t ht l hl).2
  · exact fun l hl ↦ ⟨A l, (eventually_ge_atTop t₀).mono fun t ht ↦ (hB t ht l hl).1⟩

end

end NLW
