module

public import NLW.Scalar.SourceContraction
public import NLW.Scalar.HermitianField
public import NLW.Scalar.AbsoluteConvolution

/-! # Physical source on the late time tail

The decoded fixed-point equality determines the integrable frequency slices
and their inverse Fourier transforms at every spatial point.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform RealInnerProductSpace Topology

namespace NLW

private theorem fourierInv_real_smul_slice (r : ℝ) (v : Space → ℂ) (x : Space) :
    𝓕⁻ (fun ξ ↦ r • v ξ) x = r • 𝓕⁻ v x := by
  rw [Real.fourierInv_eq, Real.fourierInv_eq, ← integral_smul]
  congr 1
  funext ξ
  rw [Circle.smul_def, Circle.smul_def, smul_comm]

/-- The coefficient-initialized convolution with a repeated integrable field
has inverse transform equal to the coefficient times the field power. -/
theorem fourierInv_foldl_repeated_complexConvolution {c q : Space → ℂ}
    (hc : Integrable c) (hq : Integrable q) (l : ℕ) (x : Space) :
    𝓕⁻ ((List.ofFn (fun _ : Fin l ↦ q)).foldl complexConvolution c) x =
      𝓕⁻ c x * (𝓕⁻ q x) ^ l := by
  have hfields : ∀ g ∈ List.ofFn (fun _ : Fin l ↦ q), Integrable g := by
    intro g hg
    obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hg
    exact hq
  rw [fourierInv_foldl_complexConvolution hc hfields, List.ofFn_const,
    List.map_replicate, List.prod_replicate]

/-- An almost-everywhere affine convolution identity between frequency slices
with integrable inputs gives an integrable output slice and an identity at
every physical point. -/
theorem integrable_and_fourierInv_eq_sub_sum_foldl_complexConvolution
    {s : Finset ℕ} {r : ℝ} {F R q : Space → ℂ} {c : ℕ → Space → ℂ}
    (hR : Integrable R) (hc : ∀ l ∈ s, Integrable (c l)) (hq : Integrable q)
    (hEq : ∀ᵐ ξ : Space, F ξ = R ξ - ∑ l ∈ s,
      r • ((List.ofFn (fun _ : Fin l ↦ q)).foldl complexConvolution (c l)) ξ) :
    Integrable F ∧ ∀ x : Space,
      𝓕⁻ F x = 𝓕⁻ R x - ∑ l ∈ s, r • (𝓕⁻ (c l) x * (𝓕⁻ q x) ^ l) := by
  let v (l : ℕ) (ξ : Space) :=
    r • ((List.ofFn (fun _ : Fin l ↦ q)).foldl complexConvolution (c l)) ξ
  have hv (l : ℕ) (hl : l ∈ s) : Integrable (v l) := by
    apply Integrable.smul r
    apply integrable_foldl_complexConvolution (hc l hl)
    intro g hg
    obtain ⟨_, rfl⟩ := List.mem_ofFn.mp hg
    exact hq
  have hEq' : F =ᵐ[volume] (R - fun ξ ↦ ∑ l ∈ s, v l ξ) := hEq
  refine ⟨(hR.sub (integrable_finsetSum s hv)).congr hEq'.symm, fun x ↦ ?_⟩
  rw [Real.fourierInv_eq_fourier_neg, Real.fourierInv_eq_fourier_neg]
  have hkernel {g : Space → ℂ} (hg : Integrable g) :
      Integrable (fun ξ : Space ↦ Real.fourierChar (-⟪ξ, -x⟫) • g ξ) :=
    (Real.fourierIntegral_convergent_iff (-x)).2 hg
  calc
    𝓕 F (-x) = 𝓕 (fun ξ ↦ R ξ - ∑ l ∈ s, v l ξ) (-x) :=
      Real.fourier_congr_ae hEq _
    _ = 𝓕 R (-x) - ∑ l ∈ s, 𝓕 (v l) (-x) := by
      simp only [Real.fourier_eq, smul_sub, Finset.smul_sum]
      rw [integral_sub (hkernel hR) (integrable_finsetSum s (fun l hl ↦ hkernel (hv l hl))),
        integral_finsetSum s (fun l hl ↦ hkernel (hv l hl))]
    _ = 𝓕 R (-x) - ∑ l ∈ s, r • (𝓕⁻ (c l) x * (𝓕⁻ q x) ^ l) := by
      congr 1
      apply Finset.sum_congr rfl
      intro l hl
      rw [← Real.fourierInv_eq_fourier_neg]
      exact (fourierInv_real_smul_slice r _ x).trans
        (congrArg (r • ·) (fourierInv_foldl_repeated_complexConvolution (hc l hl) hq l x))

/-- The decoded nonproduct source has integrable slices almost everywhere on
the time tail. One full-measure set of times works for every spatial point
in the physical polynomial identity. -/
theorem ae_integrable_and_fourierInv_sourceDecode_of_nonproduct_fixedPoint
    {p : ℕ} {t : ℝ} {H f : ℝ → ℝ} {W : ℝ × Space → ℝ}
    {F : Lp ℂ 2 (sourceTailMeasure t)} {c : ℕ → ℝ → Space → ℂ} {R : ℝ × Space → ℂ}
    {q : Lp ℂ 2 (sourceTailMeasure t) → ℝ → Space → ℂ}
    (hEq : ∀ᵐ z ∂sourceTailMeasure t, sourceDecode H f W F z =
      R z - ∑ l ∈ Finset.Icc 2 p, nonproductProfile H (c l) q (fun _ : Fin l ↦ F) z)
    (hR : ∀ᵐ a ∂volume.restrict (Ioi t), Integrable (fun ξ ↦ R (a, ξ)))
    (hc : ∀ l ∈ Finset.Icc 2 p, ∀ᵐ a ∂volume.restrict (Ioi t), Integrable (c l a))
    (hq : ∀ᵐ a ∂volume.restrict (Ioi t), Integrable (q F a)) :
    ∀ᵐ a ∂volume.restrict (Ioi t),
      Integrable (fun ξ ↦ sourceDecode H f W F (a, ξ)) ∧ ∀ x : Space,
        𝓕⁻ (fun ξ ↦ sourceDecode H f W F (a, ξ)) x =
          𝓕⁻ (fun ξ ↦ R (a, ξ)) x -
            ∑ l ∈ Finset.Icc 2 p, H a ^ (-2 : ℝ) • (𝓕⁻ (c l a) x * (𝓕⁻ (q F a) x) ^ l) := by
  have hSlices := Measure.ae_ae_of_ae_prod (by simpa only [sourceTailMeasure] using hEq)
  have hcSlices := (eventually_all_finset (Finset.Icc 2 p)).2 hc
  filter_upwards [hSlices, hR, hcSlices, hq] with a ha hRa hca hqa
  exact integrable_and_fourierInv_eq_sub_sum_foldl_complexConvolution hRa hca hqa ha

/-- Hermitian residual, coefficient, and field slices give the real physical
identity and force the imaginary part of the physical source to vanish at
every spatial point at almost every tail time. -/
theorem ae_integrable_and_fourierInv_sourceDecode_real_of_nonproduct_fixedPoint
    {p : ℕ} {t : ℝ} {H f : ℝ → ℝ} {W : ℝ × Space → ℝ}
    {F : Lp ℂ 2 (sourceTailMeasure t)} {c : ℕ → ℝ → Space → ℂ} {R : ℝ × Space → ℂ}
    {q : Lp ℂ 2 (sourceTailMeasure t) → ℝ → Space → ℂ}
    (hEq : ∀ᵐ z ∂sourceTailMeasure t, sourceDecode H f W F z =
      R z - ∑ l ∈ Finset.Icc 2 p, nonproductProfile H (c l) q (fun _ : Fin l ↦ F) z)
    (hR : ∀ᵐ a ∂volume.restrict (Ioi t), Integrable (fun ξ ↦ R (a, ξ)))
    (hc : ∀ l ∈ Finset.Icc 2 p, ∀ᵐ a ∂volume.restrict (Ioi t), Integrable (c l a))
    (hq : ∀ᵐ a ∂volume.restrict (Ioi t), Integrable (q F a))
    (hRh : ∀ᵐ a ∂volume.restrict (Ioi t), hermitian_ae (fun ξ ↦ R (a, ξ)))
    (hch : ∀ l ∈ Finset.Icc 2 p, ∀ᵐ a ∂volume.restrict (Ioi t), hermitian_ae (c l a))
    (hqh : ∀ᵐ a ∂volume.restrict (Ioi t), hermitian_ae (q F a)) :
    ∀ᵐ a ∂volume.restrict (Ioi t),
      Integrable (fun ξ ↦ sourceDecode H f W F (a, ξ)) ∧ ∀ x : Space,
        (𝓕⁻ (fun ξ ↦ sourceDecode H f W F (a, ξ)) x).im = 0 ∧
        (𝓕⁻ (fun ξ ↦ sourceDecode H f W F (a, ξ)) x).re =
          (𝓕⁻ (fun ξ ↦ R (a, ξ)) x).re -
            ∑ l ∈ Finset.Icc 2 p, H a ^ (-2 : ℝ) * ((𝓕⁻ (c l a) x).re * (𝓕⁻ (q F a) x).re ^ l) := by
  filter_upwards [ae_integrable_and_fourierInv_sourceDecode_of_nonproduct_fixedPoint hEq hR hc hq,
    hRh, (eventually_all_finset (Finset.Icc 2 p)).2 hch, hqh] with a ha hRa hca hqa
  refine ⟨ha.1, fun x ↦ ?_⟩
  have hCast :
      (((𝓕⁻ (fun ξ ↦ R (a, ξ)) x).re -
          ∑ l ∈ Finset.Icc 2 p, H a ^ (-2 : ℝ) *
            ((𝓕⁻ (c l a) x).re * (𝓕⁻ (q F a) x).re ^ l) : ℝ) : ℂ) =
        𝓕⁻ (fun ξ ↦ sourceDecode H f W F (a, ξ)) x := by
    rw [ha.2 x, Complex.ofReal_sub, Complex.ofReal_sum, hRa.ofReal_re_fourierInv x]
    congr 1
    apply Finset.sum_congr rfl
    intro l hl
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow,
      (hca l hl).ofReal_re_fourierInv x, hqa.ofReal_re_fourierInv x, Complex.real_smul]
  exact ⟨by rw [← hCast, Complex.ofReal_im], by rw [← hCast, Complex.ofReal_re]⟩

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
local notation "V" => (fun a (x : Space) ↦
  thresholdWeightOut (levels a) K (fun i ↦ Δ i a) (F₀ a) C (H a)
    (japaneseBracket x) * thresholdD4 (H a) (japaneseBracket x))
local notation "fieldMass" => (fun (a : ℝ) (v : Space → ℂ) ↦
  Real.exp (F₀ a) * H a ^ (20 : ℕ) * lpNorm v 1 volume)
local notation "weightedField" => (fun (a : ℝ) (v : Space → ℂ) ↦
  lpNorm (fun x ↦ V a x • v x) 2 volume)

/-- The unique late fixed point in the source coordinate unit ball also
satisfies the physical source equation on integrable slices. In addition to
the fixed-point estimates, only Fourier slice integrability of the residual
is needed, since the coefficient and field estimates already include it. -/
theorem eventually_existsUnique_sourceDecode_nonproduct_fixedPoint_with_physical_identity
    (c : ℕ → ℝ → Space → ℂ) (R : ℝ × Space → ℂ) (q : ∀ t, E[t] → ℝ → Space → ℂ)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (ht₀ : 0 ≤ t₀)
    (hC : 1 ≤ C) (hD : 0 ≤ D) (hDR : 0 ≤ D_R) (hCq : 0 ≤ Cq)
    (hK : ∀ i, 0 ≤ K i) (hgap : ∀ i, 10 ^ 5 * (p : ℝ) * C ^ 4 * K i < K (i + 1))
    (hactive : ∀ i, Measurable (fun a ↦ if i ∈ levels a then Δ i a else 0))
    (hΔ : ∀ᵐ a ∂μ[t₀], ∀ i ∈ levels a, 0 ≤ Δ i a ∧ Δ i a ≤ (δ / 32) * a)
    (hcap : ∀ᵐ a ∂μ[t₀], ∀ i ∈ levels a, K i ≤ Real.log (H a)⁻¹ ^ (1 / 16 : ℝ))
    (hR : Measurable R)
    (hRintegrable : ∀ᵐ a ∂μ[t₀], Integrable (fun ξ ↦ R (a, ξ)))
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
    ∀ᶠ t in atTop, ∃! F : E[t], ‖F‖ ≤ 1 ∧
      (∀ᵐ z ∂sourceTailMeasure t,
        sourceDecode H f W F z =
          R z - ∑ l ∈ Finset.Icc 2 p, nonproductProfile H (c l) (q t) (fun _ : Fin l ↦ F) z) ∧
      ∀ᵐ a ∂μ[t], Integrable (fun ξ ↦ sourceDecode H f W F (a, ξ)) ∧ ∀ x : Space,
        𝓕⁻ (fun ξ ↦ sourceDecode H f W F (a, ξ)) x =
          𝓕⁻ (fun ξ ↦ R (a, ξ)) x - ∑ l ∈ Finset.Icc 2 p,
            H a ^ (-2 : ℝ) • (𝓕⁻ (c l a) x * (𝓕⁻ (q t F a) x) ^ l) := by
  have hFixed := eventually_existsUnique_sourceDecode_nonproduct_fixedPoint c R q
    hh hh₁ hδ ht₀ hC hD hDR hCq hK hgap hactive hΔ hcap hR hRslice hc hcoeff
    hq hqAdd hqSmul hfieldSlice hfieldTime
  filter_upwards [eventually_ge_atTop t₀, hFixed] with t ht hFixedt
  obtain ⟨F, ⟨hF, hEq⟩, hUnique⟩ := hFixedt
  have hle : μ[t] ≤ μ[t₀] := Measure.restrict_mono_set volume (Ioi_subset_Ioi ht)
  refine ⟨F, ⟨hF, hEq, ?_⟩, fun G hG ↦ hUnique G ⟨hG.1, hG.2.1⟩⟩
  exact ae_integrable_and_fourierInv_sourceDecode_of_nonproduct_fixedPoint hEq
    (ae_mono hle hRintegrable)
    (fun l hl ↦ ae_mono hle ((hcoeff l hl).mono fun _ ha ↦ ha.1))
    ((hfieldSlice t ht F).mono fun _ ha ↦ ha.1)

end

end NLW
