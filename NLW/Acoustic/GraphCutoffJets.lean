module

public import NLW.Acoustic.GraphSourceCutoffs

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Physical derivative bounds for the graph source cutoff

A fixed spatial cutoff transfers the residual and coefficient bounds from the
larger ball to the whole space. Its topological support is common to the
localized slices and all their spatial derivatives.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology RealInnerProductSpace

namespace NLW

local notation "ST" => ℝ × Space
local notation "μ[" t "]" => (volume.restrict (Ioi t) : Measure ℝ)

private theorem extend_eq_mul {t₀ a : ℝ} {χ : Space → ℝ} {u : ST → ℝ}
    (ha : t₀ < a) : graphSourceExtend t₀ χ u a = fun x ↦ χ x * u (a, x) :=
  funext fun _ ↦ ite_eq_left ha

private theorem extend_eq_zero {t₀ a : ℝ} {χ : Space → ℝ} {u : ST → ℝ}
    (ha : ¬ t₀ < a) : graphSourceExtend t₀ χ u a = 0 :=
  funext fun _ ↦ ite_eq_right ha

/-- The topological support of every localized slice lies in that of the cutoff. -/
theorem tsupport_graphSourceExtend_subset (t₀ : ℝ) (χ : Space → ℝ) (u : ST → ℝ)
    (a : ℝ) : tsupport (graphSourceExtend t₀ χ u a) ⊆ tsupport χ := by
  by_cases ha : t₀ < a
  · rw [extend_eq_mul ha]
    exact tsupport_mul_subset_left
  · simp only [extend_eq_zero ha, tsupport_zero, empty_subset]

/-- Every spatial derivative of a localized slice has the same common
topological support bound as the slice. -/
theorem tsupport_iteratedFDeriv_graphSourceExtend_subset (t₀ : ℝ) (χ : Space → ℝ)
    (u : ST → ℝ) (a : ℝ) (j : ℕ) :
    tsupport (iteratedFDeriv ℝ j (graphSourceExtend t₀ χ u a)) ⊆ tsupport χ :=
  (tsupport_iteratedFDeriv_subset j).trans (tsupport_graphSourceExtend_subset t₀ χ u a)

/-- Every real localized slice is smooth and compactly supported in the same
fixed compact set, including the zero slices before the open time tail. -/
theorem graph_source_extend_real_slice {t₀ R : ℝ} {χ : Space → ℝ} {u : ST → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (hsub : tsupport χ ⊆ ball 0 R)
    (hu : ContDiffOn ℝ ∞ u (Ioi t₀ ×ˢ ball 0 R)) (a : ℝ) :
    ContDiff ℝ ∞ (graphSourceExtend t₀ χ u a) ∧
      HasCompactSupport (graphSourceExtend t₀ χ u a) ∧
      tsupport (graphSourceExtend t₀ χ u a) ⊆ tsupport χ := by
  have hs := tsupport_graphSourceExtend_subset t₀ χ u a
  refine ⟨?_, hχc.of_isClosed_subset isClosed_closure hs, hs⟩
  by_cases ha : t₀ < a
  · rw [← contDiffOn_univ]
    exact (contDiffOn_graphSourceExtend hχ hsub hu).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hx ↦ ⟨ha, hx⟩)
  · rw [extend_eq_zero ha]
    exact contDiff_const

/-- Each spatial derivative of the cutoff has a global norm bound depending
only on the cutoff and derivative order. -/
theorem exists_graph_source_cutoff_derivative_bounds {χ : Space → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    ∃ D : ℕ → ℝ, (∀ j, 0 ≤ D j) ∧
      ∀ j x, ‖iteratedFDeriv ℝ j χ x‖ ≤ D j := by
  have hb (j : ℕ) := hχc.exists_bound_of_continuousOn
    (hχ.continuous_iteratedFDeriv (m := j) (by simp)).continuousOn
  choose M hM using hb
  refine ⟨fun j ↦ max 0 (M j), fun j ↦ le_max_left _ _, ?_⟩
  intro j x
  by_cases hx : x ∈ tsupport χ
  · exact (hM j x hx).trans (le_max_right _ _)
  · rw [image_eq_zero_of_notMem_tsupport
      (fun hm ↦ hx (tsupport_iteratedFDeriv_subset j hm)), norm_zero]
    exact le_max_left _ _

/-- A spatial Leibniz estimate for the extension. The source derivatives are
needed on the larger ball and the cutoff derivatives are bounded by `D`. -/
theorem norm_iteratedFDeriv_graphSourceExtend_le {t₀ R a : ℝ} {χ : Space → ℝ}
    {u : ST → ℝ} {D B : ℕ → ℝ} (j : ℕ)
    (hχ : ContDiff ℝ ∞ χ) (hsub : tsupport χ ⊆ ball 0 R)
    (hu : ContDiffOn ℝ ∞ u (Ioi t₀ ×ˢ ball 0 R)) (ha : t₀ < a)
    (hD : ∀ i x, ‖iteratedFDeriv ℝ i χ x‖ ≤ D i)
    (hB : ∀ i ≤ j, 0 ≤ B i)
    (hb : ∀ i ≤ j, ∀ x ∈ ball (0 : Space) R,
      ‖iteratedFDeriv ℝ i (fun y ↦ u (a, y)) x‖ ≤ B i)
    (x : Space) :
    ‖iteratedFDeriv ℝ j (graphSourceExtend t₀ χ u a) x‖ ≤
      ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * D i * B (j - i) := by
  have hDn (i : ℕ) : 0 ≤ D i := (norm_nonneg _).trans (hD i 0)
  by_cases hx : x ∈ tsupport χ
  · have hxR := hsub hx
    have hslice : ContDiffOn ℝ ∞ (fun y ↦ u (a, y)) (ball (0 : Space) R) :=
      hu.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hy ↦ ⟨ha, hy⟩)
    have hprod := norm_iteratedFDerivWithin_mul_le hχ.contDiffOn hslice
      (isOpen_ball.uniqueDiffOn : UniqueDiffOn ℝ (ball (0 : Space) R)) hxR
      (n := j) (by simp)
    simp_rw [iteratedFDerivWithin_of_isOpen _ isOpen_ball hxR] at hprod
    rw [extend_eq_mul ha]
    refine hprod.trans (Finset.sum_le_sum fun i _ ↦ ?_)
    have hi : j - i ≤ j := Nat.sub_le _ _
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (hD i x) (Nat.cast_nonneg _))
      (hb (j - i) hi x hxR) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hDn i))
  · have hzero : iteratedFDeriv ℝ j (graphSourceExtend t₀ χ u a) x = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦
        hx (tsupport_iteratedFDeriv_graphSourceExtend_subset t₀ χ u a j hm)
    rw [hzero, norm_zero]
    exact Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hDn i)) (hB _ (Nat.sub_le _ _))

/-- The spatial cutoff preserves the full scale of derivative bounds on the
time tail. At order `j`, all Leibniz terms involving lower source derivatives
are bounded at the order-`j` scale because `0 < H ≤ 1`. -/
theorem ae_graph_source_extend_scaled_jets {t₀ R : ℝ} {χ : Space → ℝ} {u : ST → ℝ}
    {H : ℝ → ℝ} {A : ℕ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hsub : tsupport χ ⊆ ball 0 R) (hu : ContDiffOn ℝ ∞ u (Ioi t₀ ×ˢ ball 0 R))
    (hH : ∀ᵐ a ∂μ[t₀], 0 < H a ∧ H a ≤ 1) (hA : ∀ j, 0 ≤ A j)
    (hjet : ∀ j : ℕ, ∀ᵐ a ∂μ[t₀], ∀ x ∈ ball (0 : Space) R,
      ‖iteratedFDeriv ℝ j (fun y ↦ u (a, y)) x‖ ≤ A j * H a ^ (-2 - (j : ℝ) / 2)) :
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧
      ∀ j : ℕ, ∀ᵐ a ∂μ[t₀], ∀ x,
        ‖iteratedFDeriv ℝ j (graphSourceExtend t₀ χ u a) x‖ ≤
          C j * H a ^ (-2 - (j : ℝ) / 2) := by
  obtain ⟨D, hD₀, hD⟩ := exists_graph_source_cutoff_derivative_bounds hχ hχc
  let C (j : ℕ) := ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * D i * A (j - i)
  refine ⟨C, fun j ↦ Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hD₀ i)) (hA _), ?_⟩
  intro j
  filter_upwards [ae_restrict_mem measurableSet_Ioi, hH, ae_all_iff.mpr hjet]
    with a ha hHa hja
  let scale := H a ^ (-2 - (j : ℝ) / 2)
  have hscale : 0 ≤ scale := Real.rpow_nonneg hHa.1.le _
  have hb (i : ℕ) (hi : i ≤ j) (x : Space) (hx : x ∈ ball (0 : Space) R) :
      ‖iteratedFDeriv ℝ i (fun y ↦ u (a, y)) x‖ ≤ A i * scale := by
    have hij : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hi
    exact (hja i x hx).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hHa.1 hHa.2 (by linarith only [hij])) (hA i))
  intro x
  have h := norm_iteratedFDeriv_graphSourceExtend_le j hχ hsub hu ha hD
    (B := fun i ↦ A i * scale) (fun i _ ↦ mul_nonneg (hA i) hscale) hb x
  simpa only [C, Finset.sum_mul, mul_assoc] using h

/-- The small zeroth-order estimate survives multiplication by a cutoff taking
values in `[0,1]`, with the original constant. -/
theorem ae_graph_source_extend_norm_le {t₀ R : ℝ} {χ : Space → ℝ} {u : ST → ℝ}
    {b : ℝ → ℝ} (hsub : tsupport χ ⊆ ball 0 R) (hχ : ∀ x, χ x ∈ Icc 0 1)
    (hb₀ : ∀ᵐ a ∂μ[t₀], 0 ≤ b a)
    (hb : ∀ᵐ a ∂μ[t₀], ∀ x ∈ ball (0 : Space) R, ‖u (a, x)‖ ≤ b a) :
    ∀ᵐ a ∂μ[t₀], ∀ x, ‖graphSourceExtend t₀ χ u a x‖ ≤ b a := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi, hb₀, hb] with a ha hb₀a hba
  intro x
  by_cases hx : x ∈ tsupport χ
  · have hχx : ‖χ x‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (hχ x).1]
      exact (hχ x).2
    simp only [graphSourceExtend, ite_eq_left (show t₀ < a from ha), norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hχx).trans (hba x (hsub hx))
  · rw [image_eq_zero_of_notMem_tsupport
      (fun hm ↦ hx (tsupport_graphSourceExtend_subset t₀ χ u a hm)), norm_zero]
    exact hb₀a


/-- The Section 9.4 residual and binomial coefficient extensions supply the physical slice
hypotheses of `exists_regular_source_fourier_bounds`. Their common compact set is the topological
support of the fixed graph cutoff. The low coefficient bounds on the larger ball are used through
order two, and the residual retains its original zeroth-order constant at scale `H ^ 199`. -/
theorem graph_source_cutoff_physical_jets {p : ℕ} (hp : 1 < p) {t₀ r R : ℝ}
    (hr : 0 < r) (hrR : r < R) {ψ V : ST → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (Ioi t₀ ×ˢ ball 0 R))
    (hV : ContDiffOn ℝ ∞ V (Ioi t₀ ×ˢ ball 0 R))
    {h δ ε : ℝ} (hh : 0 < h) (hε : 0 < ε)
    (hgap : ∀ z ∈ Ioi t₀ ×ˢ ball 0 R, let g := gradient (fun y ↦ ψ (z.1, y)) z.2
      ‖g‖ + ε ≤ 1 - ⟪g, z.2⟫)
    (hw : ∀ z ∈ Ioi t₀ ×ˢ ball 0 R, 0 < phaseGraphSlope 1 ψ z)
    {H : ℝ → ℝ} {B : ℝ} {L A : ℕ → ℝ} {U : ℕ → ℕ → ℝ}
    (hH : ∀ᵐ a ∂μ[t₀], 0 < H a ∧ H a ≤ 1)
    (hB : 0 ≤ B) (hL : ∀ j ≤ 2, 0 ≤ L j)
    (hA : ∀ j, 0 ≤ A j) (hU : ∀ l ∈ Finset.Icc 2 p, ∀ j, 0 ≤ U l j) :
    let χ := graphSourceCutoff hr hrR
    let K := tsupport χ
    let R₀ := graphCorrectionTrialSource p ψ h δ V
    let C₀ := graphPhysicalBinomial p ψ V
    let residual := graphSourceExtend t₀ χ R₀
    let coeff := fun l ↦ graphSourceExtend t₀ χ (C₀ l)
    (∀ᵐ a ∂μ[t₀], ∀ x ∈ ball (0 : Space) R, ‖R₀ (a, x)‖ ≤ B * H a ^ (199 : ℕ)) →
    (∀ l ∈ Finset.Icc 2 p, ∀ᵐ a ∂μ[t₀], ∀ j ≤ 2, ∀ x ∈ ball (0 : Space) R,
      ‖iteratedFDeriv ℝ j (fun y ↦ C₀ l (a, y)) x‖ ≤ L j) →
    (∀ j : ℕ, ∀ᵐ a ∂μ[t₀], ∀ x ∈ ball (0 : Space) R,
      ‖iteratedFDeriv ℝ j (fun y ↦ R₀ (a, y)) x‖ ≤ A j * H a ^ (-2 - (j : ℝ) / 2)) →
    (∀ l ∈ Finset.Icc 2 p, ∀ j : ℕ, ∀ᵐ a ∂μ[t₀], ∀ x ∈ ball (0 : Space) R,
      ‖iteratedFDeriv ℝ j (fun y ↦ C₀ l (a, y)) x‖ ≤ U l j * H a ^ (-2 - (j : ℝ) / 2)) →
    IsCompact K ∧ K ⊆ ball (0 : Space) R ∧
      ContDiffOn ℝ ∞ (uncurry residual) (Ioi t₀ ×ˢ univ) ∧
      (∀ l, ContDiffOn ℝ ∞ (uncurry (coeff l)) (Ioi t₀ ×ˢ univ)) ∧
      (∀ a, ContDiff ℝ ∞ (residual a) ∧ tsupport (residual a) ⊆ K) ∧
      (∀ l a, ContDiff ℝ ∞ (coeff l a) ∧ tsupport (coeff l a) ⊆ K) ∧
      (∀ᵐ a ∂μ[t₀], ∀ x, ‖residual a x‖ ≤ B * H a ^ (199 : ℕ)) ∧
      ∃ (B₂ : ℝ) (AR : ℕ → ℝ) (AC : ℕ → ℕ → ℝ),
        0 ≤ B₂ ∧ (∀ j, 0 ≤ AR j) ∧ (∀ l ∈ Finset.Icc 2 p, ∀ j, 0 ≤ AC l j) ∧
        (∀ l ∈ Finset.Icc 2 p, ∀ᵐ a ∂μ[t₀], ∀ x, ‖coeff l a x‖ ≤ L 0) ∧
        (∀ l ∈ Finset.Icc 2 p, ∀ᵐ a ∂μ[t₀], ∀ x, ‖iteratedFDeriv ℝ 2 (coeff l a) x‖ ≤ B₂) ∧
        (∀ j : ℕ, ∀ᵐ a ∂μ[t₀], ∀ x,
          ‖iteratedFDeriv ℝ j (residual a) x‖ ≤ AR j * H a ^ (-2 - (j : ℝ) / 2)) ∧
        (∀ l ∈ Finset.Icc 2 p, ∀ j : ℕ, ∀ᵐ a ∂μ[t₀], ∀ x,
          ‖iteratedFDeriv ℝ j (coeff l a) x‖ ≤ AC l j * H a ^ (-2 - (j : ℝ) / 2)) := by
  intro χ K R₀ C₀ residual coeff hsmall hlow hresJet hcoeffJet
  obtain ⟨hχ, hχc, hsub, hχrange, _⟩ := graph_source_cutoff_spec hr hrR
  obtain ⟨hres, hcoeff⟩ :=
    contDiffOn_graph_source_fields (isOpen_Ioi.prod isOpen_ball) hp hψ hV hh hε hgap hw
  have hslice {u : ST → ℝ} (hu : ContDiffOn ℝ ∞ u (Ioi t₀ ×ˢ ball 0 R)) (a : ℝ) :
      ContDiff ℝ ∞ (graphSourceExtend t₀ χ u a) ∧
        tsupport (graphSourceExtend t₀ χ u a) ⊆ K :=
    let hs := graph_source_extend_real_slice hχ hχc hsub hu a
    ⟨hs.1, hs.2.2⟩
  have hsmall₀ : ∀ᵐ a ∂μ[t₀], 0 ≤ B * H a ^ (199 : ℕ) :=
    hH.mono fun a ha ↦ mul_nonneg hB (pow_nonneg ha.1.le _)
  refine ⟨hχc, hsub, contDiffOn_graphSourceExtend hχ hsub hres,
    fun l ↦ contDiffOn_graphSourceExtend hχ hsub (hcoeff l),
    hslice hres, fun l ↦ hslice (hcoeff l),
    ae_graph_source_extend_norm_le hsub hχrange hsmall₀ hsmall, ?_⟩
  obtain ⟨D, hD₀, hD⟩ := exists_graph_source_cutoff_derivative_bounds hχ hχc
  let B₂ := ∑ i ∈ Finset.range (2 + 1), ((2 : ℕ).choose i : ℝ) * D i * L (2 - i)
  have hB₂ : 0 ≤ B₂ := Finset.sum_nonneg fun i _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hD₀ i)) (hL _ (Nat.sub_le _ _))
  have hzero (l : ℕ) (hl : l ∈ Finset.Icc 2 p) :
      ∀ᵐ a ∂μ[t₀], ∀ x, ‖coeff l a x‖ ≤ L 0 := by
    apply ae_graph_source_extend_norm_le hsub hχrange
      (Eventually.of_forall fun _ ↦ hL 0 (Nat.zero_le _))
    filter_upwards [hlow l hl] with a ha
    intro x hx
    simpa only [norm_iteratedFDeriv_zero] using ha 0 (Nat.zero_le _) x hx
  have hsecond (l : ℕ) (hl : l ∈ Finset.Icc 2 p) :
      ∀ᵐ a ∂μ[t₀], ∀ x, ‖iteratedFDeriv ℝ 2 (coeff l a) x‖ ≤ B₂ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi, hlow l hl] with a ha hbound
    exact norm_iteratedFDeriv_graphSourceExtend_le 2 hχ hsub (hcoeff l) ha hD hL hbound
  obtain ⟨AR, hAR, hRjets⟩ :=
    ae_graph_source_extend_scaled_jets hχ hχc hsub hres hH hA hresJet
  have hCjets (l : ℕ) (hl : l ∈ Finset.Icc 2 p) :=
    ae_graph_source_extend_scaled_jets hχ hχc hsub (hcoeff l) hH (hU l hl) (hcoeffJet l hl)
  choose coeffBound hcoeffBound hC using hCjets
  let AC (l : ℕ) : ℕ → ℝ := if hl : l ∈ Finset.Icc 2 p then coeffBound l hl else fun _ ↦ 0
  refine ⟨B₂, AR, AC, hB₂, hAR, ?_, hzero, hsecond, hRjets, ?_⟩
  · intro l hl j
    simpa only [AC, dite_eq_left hl] using hcoeffBound l hl j
  · intro l hl j
    simpa only [AC, dite_eq_left hl] using hC l hl j

end NLW
