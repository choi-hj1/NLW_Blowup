module

public import NLW.Scalar.HermitianSubspace
public import NLW.Scalar.NonproductOperator
public import NLW.Scalar.EncodedResidual

/-! # Hermitian source products and residuals

The decoded convolution and residual in Section 9.4 have Hermitian symmetry. Even source weights
transfer this symmetry to the weighted L² classes.
-/

public section

namespace NLW

open Function MeasureTheory Set
open scoped FourierTransform

/-- If a weighted source class decodes to a Hermitian profile, the class is
Hermitian. Evenness preserves symmetry under encoding, and positivity lets
encoding recover the class from its decoded representative. -/
theorem mem_jointHermitianSubspace_of_sourceDecode_ae
    {μ : Measure ℝ} {scale exponent : ℝ → ℝ} {weight : ℝ × Space → ℝ}
    {U : Lp ℂ 2 (μ.prod (volume : Measure Space))} {F : ℝ × Space → ℂ}
    (hW : ∀ᵐ z ∂μ.prod volume, weight (z.1, -z.2) = weight z)
    (hpos : ∀ᵐ z ∂μ.prod volume, 0 < scale z.1 ∧ scale z.1 < 1 ∧ 0 < weight z)
    (hdecode : sourceDecode scale exponent weight U =ᵐ[μ.prod volume] F)
    (hF : joint_hermitian_ae (μ.prod volume) F) :
    U ∈ jointHermitianSubspace μ := by
  apply (mem_jointHermitianSubspace_iff U).2
  have hs : joint_hermitian_ae (μ.prod volume) (sourceDecode scale exponent weight U) :=
    hF.congr hdecode.symm
  exact (hs.sourceEncode hW).congr (sourceEncode_decode_ae hpos)

/-- The scaled coefficient-initialized convolution is jointly Hermitian when
the coefficient and every input field are jointly Hermitian. -/
theorem joint_hermitian_ae_nonproductProfile
    {E : Type*} {l : ℕ} {μ : Measure ℝ} {H : ℝ → ℝ}
    {c : ℝ → Space → ℂ} {q : E → ℝ → Space → ℂ} (u : Fin l → E)
    (hc : Measurable (Function.uncurry c))
    (hq : ∀ i, Measurable (Function.uncurry (q (u i))))
    (hcs : joint_hermitian_ae (μ.prod volume) (Function.uncurry c))
    (hqs : ∀ i, joint_hermitian_ae (μ.prod volume) (Function.uncurry (q (u i)))) :
    joint_hermitian_ae (μ.prod volume) (nonproductProfile H c q u) := by
  have hs := joint_hermitian_ae.fieldConvolution (q := fun i => q (u i)) hc hq hcs hqs
  exact hs.smul_even (w := fun z => H z.1 ^ (-2 : ℝ))
    (Filter.Eventually.of_forall fun _ => rfl)

/-- Jointly measurable profiles that agree almost everywhere with the spatial
Fourier transform of real-valued slices are jointly Hermitian. -/
theorem joint_hermitian_ae_of_ae_fourier_ofReal
    {μ : Measure ℝ} {R : ℝ × Space → ℂ} {r : ℝ → Space → ℝ}
    (hR : Measurable R)
    (hr : R =ᵐ[μ.prod volume] fun z => 𝓕 (fun x => (r z.1 x : ℂ)) z.2) :
    joint_hermitian_ae (μ.prod volume) R := by
  apply joint_hermitian_ae.of_ae_slice (f := fun a ξ => R (a, ξ)) hR
  have hs : ∀ᵐ a ∂μ, (fun ξ => R (a, ξ)) =ᵐ[volume] 𝓕 (fun x => (r a x : ℂ)) :=
    Measure.ae_ae_of_ae_prod hr
  exact hs.mono fun a ha =>
    (hermitian_ae_fourier_ofReal (r a)).congr ha.symm

section Nonproduct

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {l p : ℕ} {h δ C t D Cq : ℝ} {K : ℕ → ℝ}
  {levels : ℝ → Finset ℕ} {Δ : ℕ → ℝ → ℝ}
variable (c : ℝ → Space → ℂ) (q : E → ℝ → Space → ℂ)

local notation "𝓜" => (volume.restrict (Ioi t) : Measure ℝ)
local notation "ρ" => Measure.prod 𝓜 (volume : Measure Space)
local notation "H" => (fun a : ℝ => h * Real.exp (-δ * a))
local notation "F₀" => (fun a : ℝ => 100 * δ * a)
local notation "W" => sourcePlusWeight levels K Δ F₀ H C
local notation "f" => sourceFullExponent levels Δ F₀

variable (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (ht : 0 ≤ t)
  (hC : 1 ≤ C) (hD : 0 ≤ D) (hl : 2 ≤ l) (hlp : l ≤ p)
  (hK : ∀ i, 0 ≤ K i) (hgap : ∀ i, 10 ^ 5 * (p : ℝ) * C ^ 4 * K i < K (i + 1))
  (hactive : ∀ i, Measurable (fun a => if i ∈ levels a then Δ i a else 0))
  (hc : Measurable (uncurry c)) (hq : ∀ u, Measurable (uncurry (q u)))
  (hqAdd : ∀ (x y : E), uncurry (q (x + y)) =ᵐ[(volume.restrict (Ioi t)).prod volume]
    uncurry (q x) + uncurry (q y))
  (hqSmul : ∀ (r : ℝ) (x : E), uncurry (q (r • x)) =ᵐ[(volume.restrict (Ioi t)).prod volume]
    r • uncurry (q x))
  (hΔ : ∀ᵐ a ∂volume.restrict (Ioi t), ∀ i ∈ levels a, 0 ≤ Δ i a ∧ Δ i a ≤ (δ / 32) * a)
  (hcoeff : ∀ᵐ a ∂volume.restrict (Ioi t),
    let scale := h * Real.exp (-δ * a)
    let v := fun x : Space =>
      (thresholdWeightPlus (levels a) K (fun i => Δ i a) (100 * δ * a) C scale
        (japaneseBracket x) * thresholdD4 scale (japaneseBracket x)) • c a x
    Integrable (c a) ∧ MemLp v 2 volume ∧ lpNorm (c a) 1 volume ≤ D ∧
      lpNorm v 2 volume ≤ D * Real.exp (100 * δ * a))
  (hfields : ∀ (u : E), ∀ᵐ a ∂volume.restrict (Ioi t),
    let scale := h * Real.exp (-δ * a)
    Integrable (q u a) ∧ MemLp (fun x =>
      (thresholdWeightOut (levels a) K (fun i => Δ i a) (100 * δ * a) C scale
        (japaneseBracket x) * thresholdD4 scale (japaneseBracket x)) • q u a x) 2 volume)
  (hmass : ∀ (u : E), MemLp (fun a =>
    Real.exp (100 * δ * a) * (h * Real.exp (-δ * a)) ^ (20 : ℕ) *
      lpNorm (q u a) 1 volume) 2 (volume.restrict (Ioi t)))
  (hweighted : ∀ (u : E), MemLp (fun a =>
    let scale := h * Real.exp (-δ * a)
    lpNorm (fun x => (thresholdWeightOut (levels a) K (fun i => Δ i a) (100 * δ * a)
      C scale (japaneseBracket x) * thresholdD4 scale (japaneseBracket x)) • q u a x)
      2 volume) 2 (volume.restrict (Ioi t)))
  (hmass₂ : ∀ (u : E), lpNorm (fun a =>
    Real.exp (100 * δ * a) * (h * Real.exp (-δ * a)) ^ (20 : ℕ) *
      lpNorm (q u a) 1 volume) 2 (volume.restrict (Ioi t)) ≤ Cq * ‖u‖)
  (hweighted₂ : ∀ (u : E), lpNorm (fun a =>
    let scale := h * Real.exp (-δ * a)
    lpNorm (fun x => (thresholdWeightOut (levels a) K (fun i => Δ i a) (100 * δ * a)
      C scale (japaneseBracket x) * thresholdD4 scale (japaneseBracket x)) • q u a x)
      2 volume) 2 (volume.restrict (Ioi t)) ≤ Cq * ‖u‖)
  (hmassBound : ∀ (u : E), ∀ᵐ a ∂volume.restrict (Ioi t),
    Real.exp (100 * δ * a) * (h * Real.exp (-δ * a)) ^ (20 : ℕ) *
      lpNorm (q u a) 1 volume ≤ Cq * ‖u‖)
  (hcap : ∀ᵐ a ∂volume.restrict (Ioi t), ∀ i ∈ levels a,
    K i ≤ Real.log (h * Real.exp (-δ * a))⁻¹ ^ (1 / 16 : ℝ))

/-- The nonproduct operator takes Hermitian coefficient and field profiles to the
joint Hermitian source subspace. Only the fields at the chosen inputs need
to have Hermitian symmetry. -/
theorem nonproductOperator_mem_jointHermitianSubspace (u : Fin l → E)
    (hcs : joint_hermitian_ae ρ (Function.uncurry c))
    (hqs : ∀ i, joint_hermitian_ae ρ (Function.uncurry (q (u i)))) :
    nonproductOperator c q hh hh₁ hδ ht hC hD hl hlp hK hgap hactive hc hq hqAdd hqSmul
      hΔ hcoeff hfields hmass hweighted hmass₂ hweighted₂ hmassBound hcap u ∈
        jointHermitianSubspace 𝓜 := by
  apply mem_jointHermitianSubspace_of_sourceDecode_ae (scale := H) (exponent := f) (weight := W)
  · exact Filter.Eventually.of_forall (sourcePlusWeight_frequency_neg levels K Δ F₀ H C)
  · exact ae_residual_source_weights_pos hh hh₁ hδ ht
  · exact sourceDecode_nonproductOperator_ae c q hh hh₁ hδ ht hC hD hl hlp hK hgap hactive
      hc hq hqAdd hqSmul hΔ hcoeff hfields hmass hweighted hmass₂ hweighted₂ hmassBound hcap u
  · exact joint_hermitian_ae_nonproductProfile u hc (fun i => hq (u i)) hcs hqs

end Nonproduct

section Residual

variable {h δ C D t₀ : ℝ} {levels : ℝ → Finset ℕ} {K : ℕ → ℝ}
  {Δ : ℕ → ℝ → ℝ} {R : ℝ × Space → ℂ}

local notation "H" => (fun a : ℝ => h * Real.exp (-δ * a))
local notation "F₀" => (fun a : ℝ => 100 * δ * a)
local notation "W" => sourcePlusWeight levels K Δ F₀ H C
local notation "f" => sourceFullExponent levels Δ F₀

variable (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (ht₀ : 0 ≤ t₀)
  (hC : 1 ≤ C) (hD : 0 ≤ D)
  (hactive : ∀ i, Measurable (fun a => if i ∈ levels a then Δ i a else 0))
  (hR : Measurable R)
  (hslice : ∀ᵐ a ∂volume.restrict (Ioi t₀),
    let scale := fun b : ℝ => h * Real.exp (-δ * b)
    let weight := sourcePlusWeight levels K Δ (fun b => 100 * δ * b) scale C
    let u := fun x : Space => (weight (a, x) * d4 (scale a) (japaneseBracket x)) • R (a, x)
    MemLp u 2 volume ∧ lpNorm u 2 volume ≤ D * Real.exp (100 * δ * a) * scale a ^ 180)
  (hcap : ∀ᵐ a ∂volume.restrict (Ioi t₀),
    ∀ i ∈ levels a, K i ≤ Real.log (h * Real.exp (-δ * a))⁻¹ ^ (1 / 16 : ℝ))

local notation "encoded" => encodedResidual hh hh₁ hδ ht₀ hC hD hactive hR hslice hcap

/-- A residual that is Hermitian on the initial tail has Hermitian encoded
coordinates on every tail. The extension before the initial tail is zero. -/
theorem encodedResidual_mem_jointHermitianSubspace (t : ℝ)
    (hRs : joint_hermitian_ae (sourceTailMeasure t₀) R) :
    encoded t ∈ jointHermitianSubspace (volume.restrict (Ioi t)) := by
  by_cases ht : t₀ ≤ t
  · apply mem_jointHermitianSubspace_of_sourceDecode_ae (scale := H) (exponent := f) (weight := W)
    · exact Filter.Eventually.of_forall (sourcePlusWeight_frequency_neg levels K Δ F₀ H C)
    · exact ae_residual_source_weights_pos hh hh₁ hδ (ht₀.trans ht)
    · exact sourceDecode_encodedResidual_ae hh hh₁ hδ ht₀ hC hD hactive hR hslice hcap ht
    · exact ae_mono
        (Measure.prod_mono (Measure.restrict_mono_set volume (Ioi_subset_Ioi ht)) le_rfl) hRs
  · rw [encodedResidual_eq_zero_of_lt hh hh₁ hδ ht₀ hC hD hactive hR hslice hcap (lt_of_not_ge ht)]
    exact (jointHermitianSubspace _).zero_mem

/-- A residual represented by the spatial Fourier transform of real-valued
slices gives Hermitian encoded coordinates on every tail. -/
theorem encodedResidual_mem_jointHermitianSubspace_of_ae_fourier_ofReal
    (t : ℝ) {r : ℝ → Space → ℝ}
    (hr : R =ᵐ[sourceTailMeasure t₀] fun z => 𝓕 (fun x => (r z.1 x : ℂ)) z.2) :
    encoded t ∈ jointHermitianSubspace (volume.restrict (Ioi t)) :=
  encodedResidual_mem_jointHermitianSubspace hh hh₁ hδ ht₀ hC hD hactive hR hslice hcap t
    (joint_hermitian_ae_of_ae_fourier_ofReal hR hr)

end Residual

end NLW
