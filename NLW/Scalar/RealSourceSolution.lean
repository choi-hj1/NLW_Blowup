module

public import NLW.Scalar.RealFixedPoint
import NLW.Scalar.RealProducts

/-! # Real solutions for the late source equation

The slice estimates of Section 9.4 give continuous multilinear convolution operators. The real input
profiles ensure that the contraction preserves the Hermitian source subspace.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators FourierTransform

namespace NLW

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

/-- The coefficient and residual slices and the field estimates give a solution
of the decoded convolution equation on every sufficiently late tail. Fourier
transforms of the real residual and coefficients, together with a
Hermitian-preserving field, give Hermitian source coordinates and a real
inverse Fourier transform for almost every time and all spatial points.
Uniqueness holds throughout the ambient coordinate unit ball. -/
theorem eventually_exists_hermitian_sourceDecode_nonproduct_fixedPoint_of_real_inputs
    (c : ℕ → ℝ → Space → ℂ) (R : ℝ × Space → ℂ) (q : ∀ t, E[t] → ℝ → Space → ℂ)
    {r : ℝ → Space → ℝ} {coeff : ℕ → ℝ → Space → ℝ}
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
        lpNorm (fun a ↦ weightedField a (q t u a)) 2 (μ[t]) ≤ Cq * ‖u‖)
    (hRreal : R =ᵐ[sourceTailMeasure t₀] fun z ↦ 𝓕 (fun x ↦ (r z.1 x : ℂ)) z.2)
    (hcreal : ∀ l ∈ Finset.Icc 2 p, Function.uncurry (c l) =ᵐ[sourceTailMeasure t₀]
      fun z ↦ 𝓕 (fun x ↦ (coeff l z.1 x : ℂ)) z.2)
    (hqherm : ∀ t ≥ t₀, ∀ u : E[t], u ∈ jointHermitianSubspace (μ[t]) →
      joint_hermitian_ae (sourceTailMeasure t) (Function.uncurry (q t u))) :
    ∀ᶠ t in atTop, ∃ F : E[t], ‖F‖ ≤ 1 ∧
      (∀ᵐ z ∂sourceTailMeasure t, sourceDecode H f W F z =
        R z - ∑ l ∈ Finset.Icc 2 p, nonproductProfile H (c l) (q t) (fun _ : Fin l ↦ F) z) ∧
      F ∈ jointHermitianSubspace (μ[t]) ∧
      joint_hermitian_ae (sourceTailMeasure t) (sourceDecode H f W F) ∧
      (∀ᵐ a ∂μ[t], ∀ x : Space, (𝓕⁻ (fun ξ ↦ sourceDecode H f W F (a, ξ)) x).im = 0) ∧
      ∀ G : E[t], ‖G‖ ≤ 1 →
        (∀ᵐ z ∂sourceTailMeasure t, sourceDecode H f W G z =
          R z - ∑ l ∈ Finset.Icc 2 p, nonproductProfile H (c l) (q t) (fun _ : Fin l ↦ G) z) →
        G = F := by
  classical
  let BType (t : ℝ) (l : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin l ↦ E[t]) E[t]
  let A (l : ℕ) : ℝ := 2 * ((((p : ℝ) + 1) ^ 4 * D) * ((l : ℝ) + 1)) * Cq ^ l
  have hRherm : joint_hermitian_ae (sourceTailMeasure t₀) R :=
    joint_hermitian_ae_of_ae_fourier_ofReal hR hRreal
  have hoperators (t : ℝ) (ht : t₀ ≤ t) (l : ℕ) (hl : l ∈ Finset.Icc 2 p) :
      ∃ B : BType t l, ‖B‖ ≤ A l * (⨆ a : Ioi t, nonproductWeight h δ l a) ∧
        (∀ F, sourceDecode H f W (B (fun _ ↦ F)) =ᵐ[sourceTailMeasure t]
          nonproductProfile H (c l) (q t) (fun _ : Fin l ↦ F)) ∧
        ∀ u : Fin l → E[t], (∀ i, u i ∈ jointHermitianSubspace (μ[t])) →
          B u ∈ jointHermitianSubspace (μ[t]) := by
    have hle : μ[t] ≤ μ[t₀] := Measure.restrict_mono_set volume (Ioi_subset_Ioi ht)
    have hcle : sourceTailMeasure t ≤ sourceTailMeasure t₀ := Measure.prod_mono hle le_rfl
    have hcherm := joint_hermitian_ae_of_ae_fourier_ofReal (hc l hl) (hcreal l hl)
    obtain ⟨hl₂, hlp⟩ := Finset.mem_Icc.mp hl
    have hslice (u : E[t]) := hfieldSlice t ht u
    have htime (u : E[t]) := hfieldTime t ht u
    let B : BType t l := nonproductOperator (c l) (q t) hh hh₁ hδ (ht₀.trans ht)
      hC hD hl₂ hlp hK hgap hactive (hc l hl) (hq t ht) (hqAdd t ht) (hqSmul t ht)
      (ae_mono hle hΔ) (ae_mono hle (hcoeff l hl))
      (fun u ↦ (hslice u).mono fun _ ha ↦ ⟨ha.1, ha.2.1⟩)
      (fun u ↦ (htime u).1) (fun u ↦ (htime u).2.1)
      (fun u ↦ (htime u).2.2.1) (fun u ↦ (htime u).2.2.2)
      (fun u ↦ (hslice u).mono fun _ ha ↦ ha.2.2) (ae_mono hle hcap)
    refine ⟨B, ?_, ?_, ?_⟩
    · exact norm_nonproductOperator_le (c l) (q t) hh hh₁ hδ _ _ _ _ _ _ _ _ _ _ _ _
        _ _ _ _ _ _ _ _ _ hCq
    · intro F
      exact sourceDecode_nonproductOperator_ae (c l) (q t) hh hh₁ hδ
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (fun _ ↦ F)
    · intro u hu
      exact nonproductOperator_mem_jointHermitianSubspace (c l) (q t) hh hh₁ hδ
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ u (ae_mono hcle hcherm)
        (fun i ↦ hqherm t ht (u i) (hu i))
  let B (t : ℝ) (l : ℕ) : BType t l :=
    if ht : t₀ ≤ t then
      if hl : l ∈ Finset.Icc 2 p then (hoperators t ht l hl).choose else 0
    else 0
  have hBlate (t : ℝ) (ht : t₀ ≤ t) (l : ℕ) (hl : l ∈ Finset.Icc 2 p) :
      B t l = (hoperators t ht l hl).choose := by
    simp only [B, dite_eq_left ht, dite_eq_left hl]
  refine eventually_exists_hermitian_sourceDecode_nonproduct_fixedPoint
    c R q B hh hh₁ hδ ht₀ hC hDR hactive hcap hR hRslice hRherm ?_ ?_ ?_
  · intro t l hl u hu
    by_cases ht : t₀ ≤ t
    · rw [hBlate t ht l hl]
      exact (hoperators t ht l hl).choose_spec.2.2 u hu
    · rw [show B t l = 0 by simp only [B, dite_eq_right ht], zero_apply]
      exact (jointHermitianSubspace (μ[t])).zero_mem
  · refine (eventually_ge_atTop t₀).mono fun t ht l hl F ↦ ?_
    rw [hBlate t ht l hl]
    exact (hoperators t ht l hl).choose_spec.2.1 F
  · refine fun l hl ↦ ⟨A l, (eventually_ge_atTop t₀).mono fun t ht ↦ ?_⟩
    rw [hBlate t ht l hl]
    exact (hoperators t ht l hl).choose_spec.1

end

end NLW
