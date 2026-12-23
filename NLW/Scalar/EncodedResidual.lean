module

public import NLW.Scalar.SourceCoordinates
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import NLW.Scalar.ResidualSource

/-! # Encoded residuals on time tails

The measured spatial residual bound and the active threshold cap give a family of weighted Fourier
coordinates on the late half-lines in Section 9.4.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace NLW

/-- Time restricted to the open tail, with unrestricted spatial volume. -/
@[expose] noncomputable def sourceTailMeasure (t : ℝ) : Measure (ℝ × Space) :=
  (volume.restrict (Ioi t)).prod volume

/-- Decoding the L² class of an encoding recovers the raw source almost
everywhere when the coordinate weight is positive. -/
theorem sourceDecode_toLp_sourceEncode_ae
    {μ : Measure (ℝ × Space)} {H f : ℝ → ℝ} {W : ℝ × Space → ℝ}
    {F : ℝ × Space → ℂ}
    (h : MemLp (sourceEncode H f W F) 2 μ)
    (hpos : ∀ᵐ z ∂μ, 0 < H z.1 ∧ H z.1 < 1 ∧ 0 < W z) :
    sourceDecode H f W (h.toLp (sourceEncode H f W F)) =ᵐ[μ] F := by
  refine EventuallyEq.trans ?_ (sourceDecode_encode_ae (f := f) hpos)
  filter_upwards [h.coeFn_toLp] with z hz
  simp only [sourceDecode, hz]

section

variable {h δ C D t₀ : ℝ} {levels : ℝ → Finset ℕ} {K : ℕ → ℝ}
  {Δ : ℕ → ℝ → ℝ} {R : ℝ × Space → ℂ}

local notation "H" => (fun a : ℝ => h * Real.exp (-δ * a))
local notation "F₀" => (fun a : ℝ => 100 * δ * a)
local notation "W" => sourcePlusWeight levels K Δ F₀ H C
local notation "f" => sourceFullExponent levels Δ F₀

/-- The exponential scale is strictly between zero and one almost everywhere
on every nonnegative open tail, and the scheduled plus weight is positive. -/
theorem ae_residual_source_weights_pos {t : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1)
    (hδ : 0 < δ) (ht : 0 ≤ t) :
    ∀ᵐ z ∂sourceTailMeasure t, 0 < H z.1 ∧ H z.1 < 1 ∧ 0 < W z := by
  have htime : ∀ᵐ a ∂volume.restrict (Ioi t), a ∈ Ioi t :=
    ae_restrict_mem measurableSet_Ioi
  have hfst : QuasiMeasurePreserving Prod.fst (sourceTailMeasure t)
      (volume.restrict (Ioi t)) := Measure.quasiMeasurePreserving_fst
  filter_upwards [hfst.ae htime] with z hz
  have ha : 0 < z.1 := ht.trans_lt hz
  have he : Real.exp (-δ * z.1) < 1 :=
    Real.exp_lt_one_iff.mpr (by rw [neg_mul]; exact neg_lt_zero.mpr (mul_pos hδ ha))
  exact ⟨mul_pos hh (Real.exp_pos _),
    (mul_lt_mul_of_pos_left he hh).trans_le (by simpa only [mul_one] using hh₁),
    Real.exp_pos _⟩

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

include hh hh₁ hδ ht₀ hC hD hactive hR hslice hcap in
private theorem residual_encode_tail :
    (∀ t ≥ t₀, MemLp (sourceEncode H f W R) 2 (sourceTailMeasure t) ∧
      lpNorm (sourceEncode H f W R) 2 (sourceTailMeasure t) ≤
        sourceX (sourceTailMeasure t) H f W R) ∧
    Tendsto (fun t => sourceX (sourceTailMeasure t) H f W R) atTop (𝓝 0) := by
  have hresult := residual_source_memLp_and_tendsto
    (levels := levels) (K := K) (Δ := Δ) (R := R) hh hh₁ hδ ht₀ hC hD hactive hR
  dsimp only at hresult
  obtain ⟨htail, hlim⟩ := hresult hslice hcap
  refine ⟨fun t ht => ?_, hlim⟩
  obtain ⟨_, _, h0, _, hhigh, _⟩ := htail t ht
  have hpos := ae_residual_source_weights_pos (levels := levels) (K := K) (Δ := Δ)
    (C := C) hh hh₁ hδ (ht₀.trans ht)
  refine ⟨?_, (sourceEncode_norm_bounds hpos h0 hhigh).1⟩
  rw [sourceEncode_eq_add]
  exact h0.add hhigh

/-- The residual in complex L² coordinates on the time tail starting at `t`.
For `t < t₀`, the family is extended by zero. -/
noncomputable def encodedResidual (t : ℝ) : Lp ℂ 2 (sourceTailMeasure t) :=
  if ht : t₀ ≤ t then
    ((residual_encode_tail hh hh₁ hδ ht₀ hC hD hactive hR hslice hcap).1 t ht).1.toLp
      (sourceEncode H f W R)
  else 0

local notation "encoded" => encodedResidual hh hh₁ hδ ht₀ hC hD hactive hR hslice hcap

/-- Before the start of the slice and schedule estimates the encoded family is zero. -/
theorem encodedResidual_eq_zero_of_lt {t : ℝ} (ht : t < t₀) : encoded t = 0 := by
  rw [encodedResidual, dite_eq_right (not_le_of_gt ht)]

/-- On every tail where the estimates apply, the encoded residual is bounded by
the residual's source norm. -/
theorem norm_encodedResidual_le {t : ℝ} (ht : t₀ ≤ t) :
    ‖encoded t‖ ≤ sourceX (sourceTailMeasure t) H f W R := by
  rw [encodedResidual, dite_eq_left ht, norm_toLp_sourceEncode]
  exact ((residual_encode_tail hh hh₁ hδ ht₀ hC hD hactive hR hslice hcap).1 t ht).2

/-- The norm of the encoded residual tends to zero as the tail starts later. -/
theorem tendsto_norm_encodedResidual :
    Tendsto (fun t => ‖encoded t‖) atTop (𝓝 0) := by
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ((eventually_ge_atTop t₀).mono fun _ ht =>
      norm_encodedResidual_le hh hh₁ hδ ht₀ hC hD hactive hR hslice hcap ht)
  exact (residual_encode_tail hh hh₁ hδ ht₀ hC hD hactive hR hslice hcap).2

/-- The encoded L² residual decodes to the original residual almost everywhere
on each tail starting at or after `t₀`. -/
theorem sourceDecode_encodedResidual_ae {t : ℝ} (ht : t₀ ≤ t) :
    sourceDecode H f W (encoded t) =ᵐ[sourceTailMeasure t] R := by
  rw [encodedResidual, dite_eq_left ht]
  exact sourceDecode_toLp_sourceEncode_ae _
    (ae_residual_source_weights_pos hh hh₁ hδ (ht₀.trans ht))

/-- Eventually in the tail start, decoding the encoded residual recovers the
original residual almost everywhere for the corresponding tail measure. -/
theorem eventually_sourceDecode_encodedResidual_ae :
    ∀ᶠ t in atTop, sourceDecode H f W (encoded t) =ᵐ[sourceTailMeasure t] R :=
  (eventually_ge_atTop t₀).mono fun _ ht =>
    sourceDecode_encodedResidual_ae hh hh₁ hδ ht₀ hC hD hactive hR hslice hcap ht

end

end NLW
