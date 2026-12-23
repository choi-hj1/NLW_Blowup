module

public import NLW.Scalar.EncodedResidual
public import NLW.Scalar.WeakRegular

import NLW.Scalar.ThresholdMonotone

/-! # Field data for the nonproduct source contraction

The joint regular inverse estimate and the scaled weak time derivative give the slice and mixed time
bounds in Section 9.4 with a constant common to every tail.
-/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

/-- Representatives of a real-linear weighted `L²` selection
inherit its additivity and real homogeneity almost everywhere when the weight
is positive almost everywhere. -/
theorem ae_add_and_smul_of_weighted_Lp_selection
    {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure α} {v : α → ℝ} {q : E → α → ℂ}
    (Q : E →L[ℝ] Lp ℂ 2 μ) (hv : ∀ᵐ z ∂μ, 0 < v z)
    (hrep : ∀ u, Q u =ᵐ[μ] fun z ↦ v z • q u z) :
    (∀ u w, q (u + w) =ᵐ[μ] q u + q w) ∧
    (∀ (r : ℝ) u, q (r • u) =ᵐ[μ] r • q u) := by
  constructor
  · intro u w
    have hadd := hrep (u + w)
    rw [map_add] at hadd
    filter_upwards [hv, hadd, hrep u, hrep w, Lp.coeFn_add (Q u) (Q w)]
      with z hz huw hu hw hsum
    apply smul_right_injective ℂ hz.ne'
    calc
      v z • q (u + w) z = (Q u + Q w) z := huw.symm
      _ = Q u z + Q w z := hsum
      _ = v z • (q u + q w) z := by rw [hu, hw, Pi.add_apply, smul_add]
  · intro r u
    have hsmul := hrep (r • u)
    rw [map_smul] at hsmul
    filter_upwards [hv, hsmul, hrep u, Lp.coeFn_smul r (Q u)]
      with z hz hru hu hscale
    apply smul_right_injective ℂ hz.ne'
    calc
      v z • q (r • u) z = (r • Q u) z := hru.symm
      _ = r • Q u z := hscale
      _ = v z • (r • q u) z := by rw [hu, Pi.smul_apply, smul_comm r (v z)]

section

variable {h δ C D t₀ : ℝ} {levels : ℝ → Finset ℕ} {K : ℕ → ℝ} {Δ : ℕ → ℝ → ℝ}

local notation "E[" t "]" => Lp ℂ 2 (sourceTailMeasure t)
local notation "μ[" t "]" => (volume.restrict (Ioi t) : Measure ℝ)
local notation "H" => (fun a : ℝ ↦ h * Real.exp (-δ * a))
local notation "A" => fieldTimeWeight h δ
local notation "V" => (fun a (x : Space) ↦
  thresholdWeightOut (levels a) K (fun i ↦ Δ i a) (100 * δ * a) C (H a)
    (japaneseBracket x) * thresholdD4 (H a) (japaneseBracket x))
local notation "mass" => (fun (a : ℝ) (v : Space → ℂ) ↦ A a * lpNorm v 1 volume)
local notation "weighted" => (fun (a : ℝ) (v : Space → ℂ) ↦
  lpNorm (fun x ↦ V a x • v x) 2 volume)

/-- The regular inverse supplies the almost everywhere linearity, spatial slice
bounds and mixed time bounds used by the nonproduct source contraction.
The map `Q` selects the outgoing-weighted Fourier field in joint `L²`.
The derivative is measured jointly with the additional inverse frequency
factor, and its scaled weak identity includes the `80 * δ` product-rule term.
The same explicit `Cq` works for every `t ≥ t₀`. -/
theorem source_field_data_of_regular_of_weak_deriv
    (q q' : ∀ t, E[t] → ℝ → Space → ℂ)
    (Q : ∀ t, E[t] →L[ℝ] E[t])
    (F G : ∀ t, E[t] → ℝ → Lp ℂ 2 (volume : Measure Space))
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) (ht₀ : 0 ≤ t₀)
    (hactive : ∀ i, Measurable (fun a ↦ if i ∈ levels a then Δ i a else 0))
    (hΔ : ∀ᵐ a ∂μ[t₀], ∀ i ∈ levels a, 0 ≤ Δ i a)
    (hq : ∀ t ≥ t₀, ∀ u, Measurable (Function.uncurry (q t u)))
    (hq' : ∀ t ≥ t₀, ∀ u, Measurable (Function.uncurry (q' t u)))
    (hQ : ∀ t ≥ t₀, ∀ u, Q t u =ᵐ[sourceTailMeasure t]
      fun z ↦ V z.1 z.2 • q t u z.1 z.2)
    (hregular : ∀ t ≥ t₀, ∀ u,
      let w' := fun z : ℝ × Space ↦
        (V z.1 z.2 * (japaneseBracket z.2 + (H z.1)⁻¹)⁻¹) • q' t u z.1 z.2
      MemLp w' 2 (sourceTailMeasure t) ∧
        ‖Q t u‖ + lpNorm w' 2 (sourceTailMeasure t) ≤ D * ‖u‖)
    (hF : ∀ t ≥ t₀, ∀ u, ∀ᵐ a ∂μ[t], F t u a =ᵐ[volume]
      fun x ↦ (A a * fourierSobolevWeight x) • q t u a x)
    (hG : ∀ t ≥ t₀, ∀ u, ∀ᵐ a ∂μ[t], G t u a =ᵐ[volume]
      fun x ↦ (A a * fourierSobolevWeight x) • (q' t u a x + (80 * δ) • q t u a x))
    (hweak : ∀ t ≥ t₀, ∀ u, ∀ φ : ℝ → ℝ,
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi t →
      (∫ a, deriv φ a • F t u a) = -(∫ a, φ a • G t u a)) :
    let Cq := max 0 ((1 + fourierSobolevConstant * (2 + 80 * δ)) * D)
    0 ≤ Cq ∧
    (∀ t ≥ t₀, ∀ u w, Function.uncurry (q t (u + w)) =ᵐ[sourceTailMeasure t]
      Function.uncurry (q t u) + Function.uncurry (q t w)) ∧
    (∀ t ≥ t₀, ∀ (r : ℝ) u, Function.uncurry (q t (r • u)) =ᵐ[sourceTailMeasure t]
      r • Function.uncurry (q t u)) ∧
    (∀ t ≥ t₀, ∀ u, ∀ᵐ a ∂μ[t],
      Integrable (q t u a) ∧ MemLp (fun x ↦ V a x • q t u a x) 2 volume ∧
        mass a (q t u a) ≤ Cq * ‖u‖) ∧
    (∀ t ≥ t₀, ∀ u,
      MemLp (fun a ↦ mass a (q t u a)) 2 (μ[t]) ∧
      MemLp (fun a ↦ weighted a (q t u a)) 2 (μ[t]) ∧
      lpNorm (fun a ↦ mass a (q t u a)) 2 (μ[t]) ≤ Cq * ‖u‖ ∧
      lpNorm (fun a ↦ weighted a (q t u a)) 2 (μ[t]) ≤ Cq * ‖u‖) := by
  intro Cq
  have hlinear (t : ℝ) (ht : t₀ ≤ t) :=
    ae_add_and_smul_of_weighted_Lp_selection
      (q := fun u ↦ Function.uncurry (q t u)) (Q t)
      (Eventually.of_forall fun z ↦ thresholdWeightOut_mul_thresholdD4_pos
        (levels z.1) K (fun i ↦ Δ i z.1) (100 * δ * z.1) C (H z.1) (japaneseBracket z.2))
      (hQ t ht)
  have hbounds (t : ℝ) (ht : t₀ ≤ t) (u : E[t]) := by
    have hle : μ[t] ≤ μ[t₀] := Measure.restrict_mono_set volume (Ioi_subset_Ioi ht)
    have hw := (Lp.memLp (Q t u)).ae_eq (hQ t ht u)
    have hnorm : lpNorm (fun z : ℝ × Space ↦ V z.1 z.2 • q t u z.1 z.2) 2
        (sourceTailMeasure t) = ‖Q t u‖ := by
      rw [Lp.norm_def, eLpNorm_congr_ae (hQ t ht u)]
      rfl
    obtain ⟨hw', hsum⟩ := hregular t ht u
    rw [← hnorm] at hsum
    exact field_spatial_and_mixed_norms_of_regular_of_weak_deriv
      (C := C) (K := K) (levels := levels) (Δ := Δ)
      hh hh₁ hδ (ht₀.trans ht) hactive (hq t ht u) (hq' t ht u)
      (ae_mono hle hΔ) hw hw' hsum (hF t ht u) (hG t ht u) (hweak t ht u)
  have hbound (t : ℝ) (u : E[t]) :
      (1 + fourierSobolevConstant * (2 + 80 * δ)) * (D * ‖u‖) ≤ Cq * ‖u‖ := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  refine ⟨le_max_left _ _, fun t ht ↦ (hlinear t ht).1,
    fun t ht ↦ (hlinear t ht).2, ?_, ?_⟩
  · intro t ht u
    obtain ⟨hs, _, _, _, _, hp, _, _⟩ := hbounds t ht u
    filter_upwards [hs, hp] with a ha hmass
    exact ⟨ha.1, ha.2, hmass.trans (hbound t u)⟩
  · intro t ht u
    obtain ⟨_, hf, hg, hf₂, hg₂, _, _, _⟩ := hbounds t ht u
    exact ⟨hf, hg, hf₂.trans (hbound t u), hg₂.trans (hbound t u)⟩

end

end NLW
