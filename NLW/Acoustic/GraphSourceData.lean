module

public import NLW.Acoustic.GraphRegularSelection
public import NLW.Acoustic.GraphSourceCutoffs

import NLW.Scalar.RegularSourceSlices

/-! # Regular graph source data from the common physical cutoff

The unweighted estimates on the localized trial residual and binomial coefficients
determine a delay for each active count. Once the schedule meets these delays, the
same Fourier extensions give the weighted slices used by the regular selection.
-/

public section

namespace NLW

open Filter Function MeasureTheory Metric Set
open scoped ContDiff ENNReal

local notation "ST" => ℝ × Space
local notation "μ[" t "]" => (volume.restrict (Ioi t) : Measure ℝ)

/-- Construct the Section 9.4 source data on the open time tail from one cutoff of the trial
residual and physical binomial coefficients. The larger ball provides the smoothness and positive
slope needed on the support of the cutoff. The unweighted slice estimates are for its actual spatial
Fourier transforms. They determine the common active-count delays before `levels`, `K`, and `Δ` are
chosen. -/
theorem exists_regular_graph_source_data {p : ℕ} {h δ C t₀ R K₁ B_R B_C B₂ : ℝ}
    (hp : 1 < p) (hh : 0 < h) (hC : 1 ≤ C) (hK₁ : 0 < K₁)
    (graph : RegularGraphTrial h δ t₀) (hrR : graph.r < R)
    (hψ : ContDiffOn ℝ ∞ graph.ψ (Ioi t₀ ×ˢ ball 0 R))
    (hV : ContDiffOn ℝ ∞ graph.V (Ioi t₀ ×ˢ ball 0 R))
    (hgap : ∀ z ∈ Ioi t₀ ×ˢ ball 0 R, let g := gradient (fun y ↦ graph.ψ (z.1, y)) z.2
      ‖g‖ + graph.ε ≤ 1 - inner ℝ g z.2)
    (hw : ∀ z ∈ Ioi t₀ ×ˢ ball 0 R, 0 < phaseGraphSlope 1 graph.ψ z)
    {CR : ℕ → ℝ} {Cc : ℕ → ℕ → ℝ}
    (hBR : 0 ≤ B_R) (hBC : 0 ≤ B_C)
    (hCR : ∀ j, 0 ≤ CR j) (hCc : ∀ l ∈ Finset.Icc 2 p, ∀ j, 0 ≤ Cc l j) :
    let H := sourceScheduleScale h δ
    let χ := graphSourceCutoff (zero_lt_one.trans graph.radius_gt_one) hrR
    let residual := graphSourceExtend t₀ χ (graphCorrectionTrialSource p graph.ψ h δ graph.V)
    let coeff := fun l ↦ graphSourceExtend t₀ χ (graphPhysicalBinomial p graph.ψ graph.V l)
    let Rhat := graphSourceFourier residual
    let chat := fun l a ξ ↦ graphSourceFourier (coeff l) (a, ξ)
    (∀ᵐ a ∂μ[t₀], MemLp (fun ξ ↦ Rhat (a, ξ)) 2 volume ∧
      lpNorm (fun ξ ↦ Rhat (a, ξ)) 2 volume ≤ B_R * H a ^ (199 : ℝ)) →
    (∀ l ∈ Finset.Icc 2 p, ∀ᵐ a ∂μ[t₀], MemLp (chat l a) 2 volume ∧
      lpNorm (chat l a) 2 volume ≤ B_C) →
    (∀ l ∈ Finset.Icc 2 p, ∀ᵐ a ∂μ[t₀],
      MemLp (fun ξ : Space ↦ (1 + ‖ξ‖ ^ 2) • chat l a ξ) 2 volume ∧
      lpNorm (fun ξ : Space ↦ (1 + ‖ξ‖ ^ 2) • chat l a ξ) 2 volume ≤ B₂) →
    (∀ j : ℕ, ∀ᵐ a ∂μ[t₀], MemLp (fun ξ ↦ japaneseBracket ξ ^ j • Rhat (a, ξ)) 2 volume ∧
      lpNorm (fun ξ ↦ japaneseBracket ξ ^ j • Rhat (a, ξ)) 2 volume ≤
        CR j * H a ^ (-2 - (j : ℝ) / 2)) →
    (∀ l ∈ Finset.Icc 2 p, ∀ j : ℕ, ∀ᵐ a ∂μ[t₀],
      MemLp (fun ξ ↦ japaneseBracket ξ ^ j • chat l a ξ) 2 volume ∧
      lpNorm (fun ξ ↦ japaneseBracket ξ ^ j • chat l a ξ) 2 volume ≤
        Cc l j * H a ^ (-2 - (j : ℝ) / 2)) →
    ∃ ε : ℕ → ℝ, (∀ i, ε i ∈ Ioc (0 : ℝ) 1) ∧
      ∀ (levels : ℝ → Finset ℕ) (K : ℕ → ℝ) (Δ : ℕ → ℝ → ℝ),
        (∀ᵐ a ∂μ[t₀], H a ≤ ε (levels a).card) →
        (∀ᵐ a ∂μ[t₀], ∀ j ∈ levels a, K₁ ≤ K j ∧ Δ j a ≤ Real.log (H a)⁻¹ / 32) →
        ∃ src : RegularGraphSourceData p h δ C t₀ levels K Δ graph,
          src.residual = residual ∧ src.coeff = coeff ∧ src.R = Rhat ∧ src.c = chat ∧
            src.CR = CR ∧ src.Cc = Cc := by
  intro H χ residual coeff Rhat chat hR₂ hc₂ hcSecond hRM hcM
  obtain ⟨_, hR, hRreal, _, hRball, hc⟩ := graph_source_cutoff_fourier hp
    (zero_lt_one.trans graph.radius_gt_one) hrR hψ hV hh graph.gap_pos hgap hw
  have hcMeas (l : ℕ) : Measurable (uncurry (chat l)) := (hc l).2.1
  have hH : ∀ᵐ a ∂μ[t₀], 0 < H a :=
    Eventually.of_forall fun a ↦ mul_pos hh (Real.exp_pos (-δ * a))
  obtain ⟨ε, DR, D, hε, hDR, hD, hslices⟩ := exists_regular_source_slices
    (μ := μ[t₀]) (C := C) (K₁ := K₁) (F₀ := fun a ↦ 100 * δ * a)
    (Nat.succ_le_of_lt hp) hC hK₁ hBR hBC hH hR (fun l _ ↦ hcMeas l)
    hR₂ hc₂ hcSecond hRM hcM
  refine ⟨ε, hε, ?_⟩
  intro levels K Δ hdelay hlevels
  obtain ⟨hRslice, hcslice⟩ := hslices levels K Δ hdelay hlevels
  have htail : ∀ᵐ a ∂μ[t₀], a ∈ Ioi t₀ := ae_restrict_mem measurableSet_Ioi
  let src : RegularGraphSourceData p h δ C t₀ levels K Δ graph :=
    { c := chat
      R := Rhat
      residual := residual
      coeff := coeff
      D := D
      DR := DR
      CR := CR
      Cc := Cc
      coeff_bound_nonneg := hD
      residual_bound_nonneg := hDR
      residual_moment_constants := hCR
      coeff_moment_constants := hCc
      measurable_residual := hR
      measurable_coeff := fun l _ ↦ hcMeas l
      residual_slice := hRslice
      coeff_slice := hcslice
      real_residual := (EventuallyEq.of_eq hRreal : _ =ᵐ[sourceTailMeasure t₀] _)
      real_coeff := fun l _ ↦
        (EventuallyEq.of_eq (hc l).2.2.1 : _ =ᵐ[sourceTailMeasure t₀] _)
      residual_on_ball := htail.mono fun a ha ↦ hRball a ha
      coeff_on_ball := fun l _ ↦ htail.mono fun a ha ↦ (hc l).2.2.2.2 a ha
      residual_moment := hRM
      coeff_moment := hcM }
  exact ⟨src, rfl, rfl, rfl, rfl, rfl, rfl⟩

end NLW
