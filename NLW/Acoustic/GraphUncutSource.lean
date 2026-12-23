module

public import NLW.Acoustic.GraphScheduledSource

import NLW.Acoustic.GraphCutoffJets

/-! # Scheduled graph sources from spatial bounds on the larger ball

Spatial Leibniz estimates localize the residual and binomial coefficients of
the fixed trial. The resulting Fourier moments determine the source delays.
-/

public section

namespace NLW

open Filter Function MeasureTheory Metric Set
open scoped ContDiff RealInnerProductSpace

local notation "μ[" t "]" => (volume.restrict (Ioi t) : Measure ℝ)

/-- Pointwise spatial bounds for the uncut trial residual and binomial coefficients
on the larger graph ball yield a frequency subsequence and Fourier moment
constants before the remaining numerical schedule inputs are chosen. For any
such inputs satisfying the stated inequalities, the constructed schedule gives
regular source data on every sufficiently late tail of the same graph, using
the original cutoff extensions and their Fourier transforms. -/
theorem exists_scheduled_regular_graph_source_data_of_uncut_jets
    {p : ℕ} {h δ C t₀ R K₁ B : ℝ} {centers : ℕ → ℝ}
    (hcenters : Tendsto centers atTop atTop)
    (hp : 1 < p) (hh : 0 < h) (hδ : 0 < δ) (hC : 1 ≤ C) (hK₁ : 0 < K₁)
    (graph : RegularGraphTrial h δ t₀) (hrR : graph.r < R)
    (hψ : ContDiffOn ℝ ∞ graph.ψ (Ioi t₀ ×ˢ ball 0 R))
    (hV : ContDiffOn ℝ ∞ graph.V (Ioi t₀ ×ˢ ball 0 R))
    (hgap : ∀ z ∈ Ioi t₀ ×ˢ ball 0 R, let g := gradient (fun y ↦ graph.ψ (z.1, y)) z.2
      ‖g‖ + graph.ε ≤ 1 - ⟪g, z.2⟫)
    (hw : ∀ z ∈ Ioi t₀ ×ˢ ball 0 R, 0 < phaseGraphSlope 1 graph.ψ z)
    {L J : ℕ → ℝ} {U : ℕ → ℕ → ℝ}
    (hB : 0 ≤ B) (hL : ∀ j ≤ 2, 0 ≤ L j)
    (hJ : ∀ j, 0 ≤ J j) (hU : ∀ l ∈ Finset.Icc 2 p, ∀ j, 0 ≤ U l j) :
    let H := sourceScheduleScale h δ
    let χ := graphSourceCutoff (zero_lt_one.trans graph.radius_gt_one) hrR
    let R₀ := graphCorrectionTrialSource p graph.ψ h δ graph.V
    let C₀ := graphPhysicalBinomial p graph.ψ graph.V
    let residual := graphSourceExtend t₀ χ R₀
    let coeff := fun l ↦ graphSourceExtend t₀ χ (C₀ l)
    (∀ a > t₀, ∀ x ∈ ball (0 : Space) R, ‖R₀ (a, x)‖ ≤ B * H a ^ (199 : ℕ)) →
    (∀ l ∈ Finset.Icc 2 p, ∀ a > t₀, ∀ j ≤ 2, ∀ x ∈ ball (0 : Space) R,
      ‖iteratedFDeriv ℝ j (fun y ↦ C₀ l (a, y)) x‖ ≤ L j) →
    (∀ j : ℕ, ∀ a > t₀, ∀ x ∈ ball (0 : Space) R,
      ‖iteratedFDeriv ℝ j (fun y ↦ R₀ (a, y)) x‖ ≤ J j * H a ^ (-2 - (j : ℝ) / 2)) →
    (∀ l ∈ Finset.Icc 2 p, ∀ j : ℕ, ∀ a > t₀, ∀ x ∈ ball (0 : Space) R,
      ‖iteratedFDeriv ℝ j (fun y ↦ C₀ l (a, y)) x‖ ≤ U l j * H a ^ (-2 - (j : ℝ) / 2)) →
    ∃ (σ : ℕ → ℕ) (CR : ℕ → ℝ) (Cc : ℕ → ℕ → ℝ) (ε : ℕ → ℝ),
      StrictMono σ ∧ (∀ i, ε i ∈ Ioc (0 : ℝ) 1) ∧
      let K := centers ∘ σ
      StrictMono K ∧ Tendsto K atTop atTop ∧ 100 * C < K 0 ∧ (∀ i, K₁ ≤ K i) ∧
      (∀ i, 10 ^ 5 * (p : ℝ) * C ^ 4 * K i < K (i + 1)) ∧
      ∀ (D E hShift b τ M εExtra : ℕ → ℝ) (γ c a₀ : ℝ),
        (∀ i, 1 ≤ E i) → 1 ≤ D 0 → (∀ i, 0 < hShift i) →
        (∀ i, 0 < τ i) → (∀ i, 0 < εExtra i) →
        (levelReconstructionSum D 0) ^ 2 ≤ levelDelayLog h δ 0 →
        ∃ (aₛ : ℝ) (t A : ℕ → ℝ),
          ∃ hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop,
          ∃ hstart : t₀ ≤ aₛ,
          max a₀ 0 ≤ aₛ ∧
          (∀ i, 0 < t i) ∧ (∀ i, 4 < A i) ∧ StrictMono A ∧ Tendsto A atTop atTop ∧
          (∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) ∧
          (∀ i, b i < A i / 2) ∧
          (∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ A i - Real.sqrt (A i)) ∧
          (∀ i a, A i - Real.sqrt (A i) ≤ a →
            K i ≤ levelDelayLog h δ a ^ (1 / 16 : ℝ) ∧
            H a < hShift i ∧ E i * H a ^ (1 / 4 : ℝ) < (10 ^ 6 : ℝ)⁻¹ ∧
            E i * H a ^ (2 : ℕ) < (10 ^ 6 : ℝ)⁻¹ ∧
            |deriv (deriv (smoothLevel γ (δ / 32) A t (i + 1))) a| < τ i ∧
            (a ≤ A i → E i * Real.sqrt (levelDelayLog h δ a) / (Real.sqrt (A i)) ^ 2 <
              (10 ^ 6 : ℝ)⁻¹)) ∧
          let levels := sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hB
          let Δ := smoothStageIncrement A t δ
          (∀ a, 0 ≤ a →
            levelDelayLog h δ a ^ (-(1 / 2) : ℝ) * levelReconstructionSum D (levels a).card ≤ 1) ∧
          (∀ a, aₛ ≤ a →
            let i := (levels a).card
            let n := 365 + i
            (c ^ (-(n : ℝ)) + c ^ (4 - (n : ℝ))) * M i *
              H a ^ ((n : ℝ) / 2 - 2 - (i : ℝ) / 32 - 180) ≤ 1) ∧
          (∀ i, Measurable (fun a ↦ if i ∈ levels a then Δ i a else 0)) ∧
          (∀ (μ : Measure ℝ) s, aₛ ≤ s →
            (∀ᵐ a ∂μ.restrict (Ioi s), H a ≤ min (ε (levels a).card) (εExtra (levels a).card)) ∧
            ∀ᵐ a ∂μ.restrict (Ioi s), ∀ i ∈ levels a,
              K₁ ≤ K i ∧ 0 ≤ Δ i a ∧ Δ i a ≤ (δ / 32) * a ∧
              Δ i a ≤ Real.log (H a)⁻¹ / 32 ∧ K i ≤ levelDelayLog h δ a ^ (1 / 16 : ℝ)) ∧
          ∀ s (hs : aₛ ≤ s),
            ∃ src : RegularGraphSourceData p h δ C s levels K Δ
                (graph.restrictTail (hstart.trans hs)),
              src.residual = residual ∧ src.coeff = coeff ∧
              src.R = graphSourceFourier residual ∧
              src.c = (fun l a ξ ↦ graphSourceFourier (coeff l) (a, ξ)) ∧
              src.CR = CR ∧ src.Cc = Cc := by
  intro H χ R₀ C₀ residual coeff hsmall hlow hresJet hcoeffJet
  have hpos (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  -- Normalize the scale for the cutoff estimate on the original cylinder.
  let N := H t₀
  have hN : 0 < N := hpos t₀
  have htail : ∀ᵐ a ∂μ[t₀], a ∈ Ioi t₀ := ae_restrict_mem measurableSet_Ioi
  have hscale : ∀ᵐ a ∂μ[t₀], 0 < H a / N ∧ H a / N ≤ 1 := by
    refine htail.mono fun a ha ↦ ⟨div_pos (hpos a) hN, (div_le_one hN).mpr ?_⟩
    change h * Real.exp (-δ * a) ≤ h * Real.exp (-δ * t₀)
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left ha.le (neg_nonpos.mpr hδ.le))) hh.le
  have hpower (a : ℝ) :
      (B * N ^ (199 : ℕ)) * (H a / N) ^ (199 : ℕ) = B * H a ^ (199 : ℕ) := by
    rw [mul_assoc, div_pow, mul_comm (N ^ (199 : ℕ)), div_mul_cancel₀ _ (pow_ne_zero _ hN.ne')]
  have hrpow (b a e : ℝ) : b * (H a / N) ^ e = (b / N ^ e) * H a ^ e := by
    rw [Real.div_rpow (hpos a).le hN.le, div_mul_eq_mul_div₀, mul_div_assoc]
  have hrpow_cancel (b a e : ℝ) : (b * N ^ e) * (H a / N) ^ e = b * H a ^ e := by
    rw [hrpow, mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hN e).ne']
  let e (j : ℕ) : ℝ := -2 - (j : ℝ) / 2
  have hsmall' : ∀ᵐ a ∂μ[t₀], ∀ x ∈ ball (0 : Space) R,
      ‖R₀ (a, x)‖ ≤ (B * N ^ (199 : ℕ)) * (H a / N) ^ (199 : ℕ) :=
    htail.mono fun a ha x hx ↦ (hpower a).symm ▸ hsmall a ha x hx
  have hresJet' (j : ℕ) : ∀ᵐ a ∂μ[t₀], ∀ x ∈ ball (0 : Space) R,
      ‖iteratedFDeriv ℝ j (fun y ↦ R₀ (a, y)) x‖ ≤ (J j * N ^ e j) * (H a / N) ^ e j :=
    htail.mono fun a ha x hx ↦ (hrpow_cancel (J j) a (e j)).symm ▸ hresJet j a ha x hx
  have hcoeffJet' (l : ℕ) (hl : l ∈ Finset.Icc 2 p) (j : ℕ) :
      ∀ᵐ a ∂μ[t₀], ∀ x ∈ ball (0 : Space) R,
        ‖iteratedFDeriv ℝ j (fun y ↦ C₀ l (a, y)) x‖ ≤ (U l j * N ^ e j) * (H a / N) ^ e j :=
    htail.mono fun a ha x hx ↦
      (hrpow_cancel (U l j) a (e j)).symm ▸ hcoeffJet l hl j a ha x hx
  obtain ⟨_, _, _, _, _, _, hr, B₂, AR, AC, hB₂, hAR, hAC, hc, hc₂, hrJ, hcJ⟩ :=
    graph_source_cutoff_physical_jets hp (zero_lt_one.trans graph.radius_gt_one) hrR
      hψ hV hh graph.gap_pos hgap hw hscale (mul_nonneg hB (pow_nonneg hN.le _)) hL
      (fun j ↦ mul_nonneg (hJ j) (Real.rpow_nonneg hN.le _))
      (fun l hl j ↦ mul_nonneg (hU l hl j) (Real.rpow_nonneg hN.le _))
      hsmall' (fun l hl ↦ htail.mono fun a ha ↦ hlow l hl a ha) hresJet' hcoeffJet'
  exact exists_scheduled_regular_graph_source_data_of_physical_bounds
    hcenters hp hh hδ hC hK₁ graph hrR hψ hV hgap hw hB (hL 0 (Nat.zero_le _)) hB₂
    (J := fun j ↦ AR j / N ^ e j) (U := fun l j ↦ AC l j / N ^ e j)
    (fun j ↦ div_nonneg (hAR j) (Real.rpow_nonneg hN.le _))
    (fun l hl j ↦ div_nonneg (hAC l hl j) (Real.rpow_nonneg hN.le _))
    (hr.mono fun a ha x ↦ hpower a ▸ ha x) hc hc₂
    (fun j ↦ (hrJ j).mono fun a ha x ↦ hrpow (AR j) a (e j) ▸ ha x)
    (fun l hl j ↦ (hcJ l hl j).mono fun a ha x ↦ hrpow (AC l j) a (e j) ▸ ha x)

end NLW
