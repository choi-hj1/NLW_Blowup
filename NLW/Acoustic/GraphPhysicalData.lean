module

public import NLW.Acoustic.GraphSourceData

import NLW.Scalar.RegularSourcePhysical

/-! # Regular graph source data from physical bounds

The common spatial cutoff converts derivative bounds for the trial residual and binomial
coefficients into the Fourier estimates used to select the starting times in Section 9.1.
-/

public section

namespace NLW

open Filter Function MeasureTheory Metric Set
open scoped ContDiff

local notation "μ[" t "]" => (volume.restrict (Ioi t) : Measure ℝ)

private theorem ae_graph_source_extend_spatial {t₀ R : ℝ} {χ : Space → ℝ}
    {u : ℝ × Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hsub : tsupport χ ⊆ ball 0 R)
    (hu : ContDiffOn ℝ ∞ u (Ioi t₀ ×ˢ ball 0 R)) :
    ∀ᵐ a ∂μ[t₀], ContDiff ℝ ∞ (graphSourceExtend t₀ χ u a) ∧
      tsupport (graphSourceExtend t₀ χ u a) ⊆ tsupport χ := by
  have htail : ∀ᵐ a ∂μ[t₀], a ∈ Ioi t₀ := ae_restrict_mem measurableSet_Ioi
  filter_upwards [htail] with a ha
  constructor
  · rw [← contDiffOn_univ]
    exact (contDiffOn_graphSourceExtend hχ hsub hu).comp
      (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hx ↦ ⟨ha, hx⟩)
  · have hext : graphSourceExtend t₀ χ u a = fun x ↦ χ x * u (a, x) :=
      funext fun _ ↦ ite_eq_left (show t₀ < a from ha)
    rw [hext]
    exact tsupport_mul_subset_left

/-- The physical spatial estimates for the fixed cutoff residual and binomial coefficients in
Section 9.4 give regular graph source data for every schedule meeting the resulting delays. The
moment constants are common to all such schedules. The sources and their Fourier representatives are
fixed by the graph and cutoff. -/
theorem exists_regular_graph_source_data_of_physical_bounds
    {p : ℕ} {h δ C t₀ R K₁ B B₀ B₂ : ℝ}
    (hp : 1 < p) (hh : 0 < h) (hC : 1 ≤ C) (hK₁ : 0 < K₁)
    (graph : RegularGraphTrial h δ t₀) (hrR : graph.r < R)
    (hψ : ContDiffOn ℝ ∞ graph.ψ (Ioi t₀ ×ˢ ball 0 R))
    (hV : ContDiffOn ℝ ∞ graph.V (Ioi t₀ ×ˢ ball 0 R))
    (hgap : ∀ z ∈ Ioi t₀ ×ˢ ball 0 R, let g := gradient (fun y ↦ graph.ψ (z.1, y)) z.2
      ‖g‖ + graph.ε ≤ 1 - inner ℝ g z.2)
    (hw : ∀ z ∈ Ioi t₀ ×ˢ ball 0 R, 0 < phaseGraphSlope 1 graph.ψ z)
    {A : ℕ → ℝ} {U : ℕ → ℕ → ℝ}
    (hB : 0 ≤ B) (hB₀ : 0 ≤ B₀) (hB₂ : 0 ≤ B₂)
    (hA : ∀ j, 0 ≤ A j) (hU : ∀ l ∈ Finset.Icc 2 p, ∀ j, 0 ≤ U l j) :
    let H := sourceScheduleScale h δ
    let χ := graphSourceCutoff (zero_lt_one.trans graph.radius_gt_one) hrR
    let residual := graphSourceExtend t₀ χ (graphCorrectionTrialSource p graph.ψ h δ graph.V)
    let coeff := fun l ↦ graphSourceExtend t₀ χ (graphPhysicalBinomial p graph.ψ graph.V l)
    (∀ᵐ a ∂μ[t₀], ∀ x, ‖residual a x‖ ≤ B * H a ^ (199 : ℕ)) →
    (∀ l ∈ Finset.Icc 2 p, ∀ᵐ a ∂μ[t₀], ∀ x, ‖coeff l a x‖ ≤ B₀) →
    (∀ l ∈ Finset.Icc 2 p, ∀ᵐ a ∂μ[t₀], ∀ x,
      ‖iteratedFDeriv ℝ 2 (coeff l a) x‖ ≤ B₂) →
    (∀ j : ℕ, ∀ᵐ a ∂μ[t₀], ∀ x,
      ‖iteratedFDeriv ℝ j (residual a) x‖ ≤ A j * H a ^ (-2 - (j : ℝ) / 2)) →
    (∀ l ∈ Finset.Icc 2 p, ∀ j : ℕ, ∀ᵐ a ∂μ[t₀], ∀ x,
      ‖iteratedFDeriv ℝ j (coeff l a) x‖ ≤ U l j * H a ^ (-2 - (j : ℝ) / 2)) →
    ∃ (ε : ℕ → ℝ) (CR : ℕ → ℝ) (Cc : ℕ → ℕ → ℝ),
      (∀ i, ε i ∈ Ioc (0 : ℝ) 1) ∧
      ∀ (levels : ℝ → Finset ℕ) (K : ℕ → ℝ) (Δ : ℕ → ℝ → ℝ),
        (∀ᵐ a ∂μ[t₀], H a ≤ ε (levels a).card) →
        (∀ᵐ a ∂μ[t₀], ∀ j ∈ levels a, K₁ ≤ K j ∧ Δ j a ≤ Real.log (H a)⁻¹ / 32) →
        ∃ src : RegularGraphSourceData p h δ C t₀ levels K Δ graph,
          src.residual = residual ∧ src.coeff = coeff ∧
          src.R = graphSourceFourier residual ∧
          src.c = (fun l a ξ ↦ graphSourceFourier (coeff l) (a, ξ)) ∧
          src.CR = CR ∧ src.Cc = Cc := by
  intro H χ residual coeff hrsmall huzero husecond hrderiv huderiv
  -- A schedule satisfying the delay bound forces this scale bound on the same tail.
  by_cases hHle : ∀ᵐ a ∂μ[t₀], H a ≤ 1
  · have hH : ∀ᵐ a ∂μ[t₀], 0 < H a ∧ H a ≤ 1 :=
      hHle.mono fun a ha ↦ ⟨mul_pos hh (Real.exp_pos (-δ * a)), ha⟩
    obtain ⟨hχ, hχc, hsub, _, _⟩ :=
      graph_source_cutoff_spec (zero_lt_one.trans graph.radius_gt_one) hrR
    obtain ⟨hres, hcoef⟩ := contDiffOn_graph_source_fields
      (isOpen_Ioi.prod isOpen_ball) hp hψ hV hh graph.gap_pos hgap hw
    have hr := ae_graph_source_extend_spatial hχ hsub hres
    have hu (l : ℕ) := ae_graph_source_extend_spatial hχ hsub (hcoef l)
    obtain ⟨B_R, B_C, B_second, CR, Cc, hBR, hBC, _, hCR, hCc, hR₂, hc₂,
        hcSecond, hRM, hcM⟩ :=
      exists_regular_source_fourier_bounds (s := Finset.Icc 2 p)
        (R := graphSourceFourier residual)
        (c := fun l a ξ ↦ graphSourceFourier (coeff l) (a, ξ))
        hχc hB hB₀ hB₂ hA hU hH hr (fun l _ ↦ hu l)
        hrsmall huzero husecond hrderiv huderiv
        EventuallyEq.rfl (fun _ _ ↦ EventuallyEq.rfl)
    obtain ⟨ε, hε, hdata⟩ := exists_regular_graph_source_data
      (B₂ := B_second) hp hh hC hK₁ graph hrR hψ hV hgap hw hBR hBC hCR hCc
      hR₂ hc₂ hcSecond hRM hcM
    exact ⟨ε, CR, Cc, hε, hdata⟩
  · refine ⟨fun _ ↦ 1, fun _ ↦ 0, fun _ _ ↦ 0, fun _ ↦ ⟨zero_lt_one, le_rfl⟩, ?_⟩
    intro levels K Δ hdelay _
    exact (hHle hdelay).elim

end NLW
