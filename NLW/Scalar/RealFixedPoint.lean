module

public import NLW.Scalar.Decay
public import NLW.Scalar.EncodedResidual
public import NLW.Scalar.HermitianSubspace
public import NLW.Scalar.NonproductOperator
import NLW.Scalar.InvariantFixedPoint
import NLW.Scalar.SourceContraction

/-! # Hermitian fixed points of the decoded source equation

For late starting times in Section 9.4, invariance of the Hermitian subspace gives reality after
decoding and Fourier inversion. Uniqueness holds throughout the ambient coordinate unit ball.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators FourierTransform Topology

namespace NLW

local notation "μ[" t "]" => (volume.restrict (Ioi t) : Measure ℝ)
local notation "E[" t "]" => Lp ℂ 2 (sourceTailMeasure t)

/-- The late decoded equation has a Hermitian solution with real inverse
Fourier transform at every spatial point for almost every time. Any solution
of the decoded equation in the ambient coordinate unit ball equals it. -/
theorem eventually_exists_hermitian_sourceDecode_fixedPoint_of_nonproduct_bound
    {p : ℕ} {h δ : ℝ} {H f : ℝ → ℝ} {W : ℝ × Space → ℝ}
    (hh : 0 < h) (hδ : 0 < δ)
    (U : ∀ t, E[t])
    (B : ∀ t, ∀ l : ℕ, ContinuousMultilinearMap ℝ (fun _ : Fin l ↦ E[t]) E[t])
    (R : ℝ × Space → ℂ)
    (Q : ∀ t, ℕ → E[t] → ℝ × Space → ℂ)
    (hUherm : ∀ t, U t ∈ jointHermitianSubspace (μ[t]))
    (hBherm : ∀ t, ∀ l ∈ Finset.Icc 2 p, ∀ x : Fin l → E[t],
      (∀ i, x i ∈ jointHermitianSubspace (μ[t])) → B t l x ∈ jointHermitianSubspace (μ[t]))
    (hW : ∀ᶠ t in atTop, ∀ᵐ z ∂sourceTailMeasure t, W (z.1, -z.2) = W z)
    (hpos : ∀ᶠ t in atTop, ∀ᵐ z ∂sourceTailMeasure t, 0 < H z.1 ∧ H z.1 < 1 ∧ 0 < W z)
    (hRdecode : ∀ᶠ t in atTop, sourceDecode H f W (U t) =ᵐ[sourceTailMeasure t] R)
    (hBdecode : ∀ᶠ t in atTop, ∀ l ∈ Finset.Icc 2 p, ∀ F,
      sourceDecode H f W (B t l (fun _ ↦ F)) =ᵐ[sourceTailMeasure t] Q t l F)
    (hR : Tendsto (fun t ↦ ‖U t‖) atTop (𝓝 0))
    (hBbound : ∀ l ∈ Finset.Icc 2 p, ∃ C : ℝ, ∀ᶠ t in atTop,
      ‖B t l‖ ≤ C * (⨆ a : Ioi t, nonproductWeight h δ l a)) :
    ∀ᶠ t in atTop, ∃ F : E[t], ‖F‖ ≤ 1 ∧
      (∀ᵐ z ∂sourceTailMeasure t, sourceDecode H f W F z = R z - ∑ l ∈ Finset.Icc 2 p, Q t l F z) ∧
      F ∈ jointHermitianSubspace (μ[t]) ∧
      joint_hermitian_ae (sourceTailMeasure t) (sourceDecode H f W F) ∧
      (∀ᵐ a ∂μ[t], ∀ x : Space, (𝓕⁻ (fun ξ ↦ sourceDecode H f W F (a, ξ)) x).im = 0) ∧
      ∀ G : E[t], ‖G‖ ≤ 1 →
        (∀ᵐ z ∂sourceTailMeasure t, sourceDecode H f W G z = R z - ∑ l ∈ Finset.Icc 2 p, Q t l G z) →
        G = F := by
  have hfixed := eventually_exists_multilinear_fixedPoint_mem_submodule_family_of_nonproduct_bound
    (E := fun t ↦ E[t]) hh hδ (fun t ↦ jointHermitianSubspace (μ[t]))
    (fun t ↦ isClosed_jointHermitianSubspace (μ[t])) U B hUherm hBherm hR hBbound
  filter_upwards [hfixed, hW, hpos, hRdecode, hBdecode] with t ht hWt hpost hRt hBt
  obtain ⟨F, hFnorm, hFeq, hFherm, hunique⟩ := ht
  have hequiv (G : E[t]) :=
    sourceDecode_eq_sub_sum_iff (Finset.Icc 2 p) G (U t) (fun l ↦ B t l (fun _ ↦ G))
      R (fun l ↦ Q t l G) hpost hRt (fun l hl ↦ hBt l hl G)
  have hdecoded : joint_hermitian_ae (sourceTailMeasure t) (sourceDecode H f W F) :=
    ((mem_jointHermitianSubspace_iff F).mp hFherm).sourceDecode hWt
  have hreal := joint_hermitian_ae.ae_fourierInv_im_eq_zero
    (μ := μ[t]) (f := fun a ξ ↦ sourceDecode H f W F (a, ξ)) hdecoded
  exact ⟨F, hFnorm, (hequiv F).mp hFeq, hFherm, hdecoded, hreal,
    fun G hGnorm hGeq ↦ hunique G hGnorm ((hequiv G).mpr hGeq)⟩

section

variable {p : ℕ} {h δ C D_R t₀ : ℝ} {levels : ℝ → Finset ℕ} {K : ℕ → ℝ} {Δ : ℕ → ℝ → ℝ}

local notation "H" => (fun a : ℝ ↦ h * Real.exp (-δ * a))
local notation "F₀" => (fun a : ℝ ↦ 100 * δ * a)
local notation "W" => sourcePlusWeight levels K Δ F₀ H C
local notation "fFull" => sourceFullExponent levels Δ F₀

/-- For the scheduled weights of Section 9.4, a Hermitian residual satisfying the slice bound and
invariant nonproduct operators give a Hermitian solution of the decoded convolution equation. Its
inverse Fourier transform is real at every spatial point for almost every time, and it is the unique
solution in the ambient coordinate unit ball. -/
theorem eventually_exists_hermitian_sourceDecode_nonproduct_fixedPoint
    (c : ℕ → ℝ → Space → ℂ) (R : ℝ × Space → ℂ) (q : ∀ t, E[t] → ℝ → Space → ℂ)
    (B : ∀ t, ∀ l : ℕ, ContinuousMultilinearMap ℝ (fun _ : Fin l ↦ E[t]) E[t])
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (ht₀ : 0 ≤ t₀) (hC : 1 ≤ C) (hDR : 0 ≤ D_R)
    (hactive : ∀ i, Measurable (fun a ↦ if i ∈ levels a then Δ i a else 0))
    (hcap : ∀ᵐ a ∂μ[t₀], ∀ i ∈ levels a, K i ≤ Real.log (H a)⁻¹ ^ (1 / 16 : ℝ))
    (hR : Measurable R)
    (hRslice : ∀ᵐ a ∂μ[t₀],
      let r := fun x : Space ↦ (W (a, x) * d4 (H a) (japaneseBracket x)) • R (a, x)
      MemLp r 2 volume ∧ lpNorm r 2 volume ≤ D_R * Real.exp (F₀ a) * H a ^ 180)
    (hRherm : joint_hermitian_ae (sourceTailMeasure t₀) R)
    (hBherm : ∀ t, ∀ l ∈ Finset.Icc 2 p, ∀ x : Fin l → E[t],
      (∀ i, x i ∈ jointHermitianSubspace (μ[t])) → B t l x ∈ jointHermitianSubspace (μ[t]))
    (hBdecode : ∀ᶠ t in atTop, ∀ l ∈ Finset.Icc 2 p, ∀ F,
      sourceDecode H fFull W (B t l (fun _ ↦ F)) =ᵐ[sourceTailMeasure t]
        nonproductProfile H (c l) (q t) (fun _ : Fin l ↦ F))
    (hBbound : ∀ l ∈ Finset.Icc 2 p, ∃ A : ℝ, ∀ᶠ t in atTop,
      ‖B t l‖ ≤ A * (⨆ a : Ioi t, nonproductWeight h δ l a)) :
    ∀ᶠ t in atTop, ∃ F : E[t], ‖F‖ ≤ 1 ∧
      (∀ᵐ z ∂sourceTailMeasure t, sourceDecode H fFull W F z =
        R z - ∑ l ∈ Finset.Icc 2 p, nonproductProfile H (c l) (q t) (fun _ : Fin l ↦ F) z) ∧
      F ∈ jointHermitianSubspace (μ[t]) ∧
      joint_hermitian_ae (sourceTailMeasure t) (sourceDecode H fFull W F) ∧
      (∀ᵐ a ∂μ[t], ∀ x : Space, (𝓕⁻ (fun ξ ↦ sourceDecode H fFull W F (a, ξ)) x).im = 0) ∧
      ∀ G : E[t], ‖G‖ ≤ 1 →
        (∀ᵐ z ∂sourceTailMeasure t, sourceDecode H fFull W G z =
          R z - ∑ l ∈ Finset.Icc 2 p, nonproductProfile H (c l) (q t) (fun _ : Fin l ↦ G) z) →
        G = F := by
  let U := encodedResidual hh hh₁ hδ ht₀ hC hDR hactive hR hRslice hcap
  have hpos {t : ℝ} (ht : t₀ ≤ t) :
      ∀ᵐ z ∂sourceTailMeasure t, 0 < H z.1 ∧ H z.1 < 1 ∧ 0 < W z :=
    ae_residual_source_weights_pos hh hh₁ hδ (ht₀.trans ht)
  have hUherm (t : ℝ) : U t ∈ jointHermitianSubspace (μ[t]) := by
    by_cases ht : t₀ ≤ t
    · have hle : sourceTailMeasure t ≤ sourceTailMeasure t₀ :=
        Measure.prod_mono (Measure.restrict_mono_set volume (Ioi_subset_Ioi ht)) le_rfl
      have hRt : joint_hermitian_ae (sourceTailMeasure t) R := ae_mono hle hRherm
      have hdecode : sourceDecode H fFull W (U t) =ᵐ[sourceTailMeasure t] R :=
        sourceDecode_encodedResidual_ae hh hh₁ hδ ht₀ hC hDR hactive hR hRslice hcap ht
      have hinverse : sourceEncode H fFull W (sourceDecode H fFull W (U t))
          =ᵐ[sourceTailMeasure t] U t := sourceEncode_decode_ae (hpos ht)
      have hencode : sourceEncode H fFull W R =ᵐ[sourceTailMeasure t] U t := by
        filter_upwards [hdecode, hinverse] with z hz hi
        simpa only [sourceEncode, hz] using hi
      exact (mem_jointHermitianSubspace_iff (U t)).mpr
        ((hRt.sourceEncode_plusWeight (f := fFull)).congr hencode)
    · have hzero : U t = 0 :=
        encodedResidual_eq_zero_of_lt hh hh₁ hδ ht₀ hC hDR hactive hR hRslice hcap (lt_of_not_ge ht)
      rw [hzero]
      exact (jointHermitianSubspace (μ[t])).zero_mem
  exact eventually_exists_hermitian_sourceDecode_fixedPoint_of_nonproduct_bound hh hδ U B R
    (fun t l F ↦ nonproductProfile H (c l) (q t) (fun _ : Fin l ↦ F)) hUherm hBherm
    (Eventually.of_forall fun _ ↦ Eventually.of_forall (sourcePlusWeight_frequency_neg levels K Δ F₀ H C))
    ((eventually_ge_atTop t₀).mono fun _ ht ↦ hpos ht)
    (eventually_sourceDecode_encodedResidual_ae hh hh₁ hδ ht₀ hC hDR hactive hR hRslice hcap)
    hBdecode (tendsto_norm_encodedResidual hh hh₁ hδ ht₀ hC hDR hactive hR hRslice hcap) hBbound

end

end NLW
