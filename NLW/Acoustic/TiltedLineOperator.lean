module

public import NLW.Acoustic.TiltedLineStraight
public import NLW.Acoustic.OutwardFoliationSmoothed
public import NLW.Acoustic.TimeLineOutwardContForward
import all NLW.Acoustic.TimeLineOutwardContForward
import all NLW.Acoustic.TimeLineOutwardContJetMul
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Second order operators under a change of variables on the time line

The continuation in the proof of Theorem 3(ii), and Section 6.2, (6.6). In straightened coordinates
the operator has the principal matrix `DΦ a DΦᵀ`, and its first order coefficients contain the
second derivatives of the change of variables. This module contains the chain rule. Bounds of the
derivatives of the new coefficients are not proved here; see `TiltedLineCoefficient`, which assumes
bounds on the old coefficients and on the coordinate maps.
-/

public section

noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "∂" => spacetimeBasisPartial
local notation "D" => timeLineOutwardContWordDeriv
local notation "Q" => TubeJetIndex (Fin 4)
local notation "Ω[" R "]" => SProd.sprod (Set.univ : Set ℝ) (Metric.ball (0 : Space) R)

/-- A Cartesian component of a map of the time line and the space. -/
@[expose] def tiltedLineCoord (Φ : ST → ST) (k : Fin 4) (z : ST) : ℝ := boxCoordinates (Φ z) k

/-- The coefficients of the operator in the new variables, read at the old
point. -/
@[expose] def tiltedLineCoefficientAt (Φ : ST → ST) (c : Q → ST → ℝ) : Q → ST → ℝ
  | none => c none
  | some (.inl k) => fun z ↦ (∑ i, c (some (.inl i)) z * ∂ i (tiltedLineCoord Φ k) z) +
      ∑ i, ∑ j, c (some (.inr (i, j))) z * ∂ i (∂ j (tiltedLineCoord Φ k)) z
  | some (.inr (k, l)) => fun z ↦ ∑ i, ∑ j, c (some (.inr (i, j))) z *
      (∂ i (tiltedLineCoord Φ k) z * ∂ j (tiltedLineCoord Φ l) z)

/-- The coefficients of the operator in the new variables. -/
@[expose] def tiltedLineCoefficient (Φ Ψ : ST → ST) (c : Q → ST → ℝ) (q : Q) (w : ST) : ℝ :=
  tiltedLineCoefficientAt Φ c q (Ψ w)

section Chain

private theorem tiltedLine_expand (v : ST) :
    v = ∑ k, boxCoordinates v k • spacetimeBasisDirection k := by
  apply boxCoordinates.injective
  simp only [map_sum, map_smul, boxCoordinates_spacetimeBasisDirection]
  ext i
  simp [Pi.single_apply]

theorem contDiff_tiltedLineCoord {Φ : ST → ST} (hΦ : ContDiff ℝ ∞ Φ) (k : Fin 4) :
    ContDiff ℝ ∞ (tiltedLineCoord Φ k) :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k).comp
    (boxCoordinates : ST →L[ℝ] (Fin 4 → ℝ))).contDiff.comp hΦ

theorem tiltedLine_partial_coord {Φ : ST → ST} {z : ST} (hΦ : DifferentiableAt ℝ Φ z)
    (i k : Fin 4) : ∂ i (tiltedLineCoord Φ k) z =
      boxCoordinates (fderiv ℝ Φ z (spacetimeBasisDirection i)) k := by
  let L : ST →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k).comp
    (boxCoordinates : ST →L[ℝ] (Fin 4 → ℝ))
  have h : HasFDerivAt (tiltedLineCoord Φ k) (L.comp (fderiv ℝ Φ z)) z :=
    L.hasFDerivAt.comp z hΦ.hasFDerivAt
  rw [spacetimeBasisPartial, h.fderiv]
  rfl

/-- The chain rule for one derivative. -/
theorem tiltedLine_partial_comp {Φ : ST → ST} {f : ST → ℝ} {z : ST}
    (hf : DifferentiableAt ℝ f (Φ z)) (hΦ : DifferentiableAt ℝ Φ z) (i : Fin 4) :
    ∂ i (f ∘ Φ) z = ∑ k, ∂ i (tiltedLineCoord Φ k) z * ∂ k f (Φ z) := by
  rw [spacetimeBasisPartial, fderiv_comp z hf hΦ, ContinuousLinearMap.comp_apply,
    tiltedLine_expand (fderiv ℝ Φ z (spacetimeBasisDirection i)), map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, smul_eq_mul, tiltedLine_partial_coord hΦ]
  rfl

private theorem tiltedLine_contDiff_partial {f : ST → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 4) :
    ContDiff ℝ ∞ (∂ i f) := (hf.fderiv_right (by simp)).clm_apply contDiff_const

/-- The chain rule for two derivatives. -/
theorem tiltedLine_partial_partial_comp {Φ : ST → ST} {f : ST → ℝ} (hf : ContDiff ℝ ∞ f)
    (hΦ : ContDiff ℝ ∞ Φ) (i j : Fin 4) (z : ST) :
    ∂ i (∂ j (f ∘ Φ)) z = ∑ k, (∂ i (∂ j (tiltedLineCoord Φ k)) z * ∂ k f (Φ z) +
      ∂ j (tiltedLineCoord Φ k) z * ∑ l, ∂ i (tiltedLineCoord Φ l) z * ∂ l (∂ k f) (Φ z)) := by
  have hne : (∞ : ℕ∞ω) ≠ 0 := by simp
  have h₁ : ∂ j (f ∘ Φ) = fun z ↦ ∑ k, ∂ j (tiltedLineCoord Φ k) z * (∂ k f ∘ Φ) z :=
    funext fun z ↦ tiltedLine_partial_comp (hf.differentiable hne _) (hΦ.differentiable hne _) j
  have hc (k : Fin 4) := tiltedLine_contDiff_partial (contDiff_tiltedLineCoord hΦ k) j
  have hd (k : Fin 4) := tiltedLine_contDiff_partial hf k
  rw [h₁, outwardFoliation_partial_sum
    (f := fun k z ↦ ∂ j (tiltedLineCoord Φ k) z * (∂ k f ∘ Φ) z) _
      fun k _ ↦ ((hc k).differentiable hne z).mul
    (((hd k).comp hΦ).differentiable hne z)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [outwardFoliation_partial_mul ((hc k).differentiable hne z)
    (((hd k).comp hΦ).differentiable hne z),
    tiltedLine_partial_comp ((hd k).differentiable hne _) (hΦ.differentiable hne z)]
  rfl

private theorem tiltedLine_sum_exchange (c A : Fin 4 → Fin 4 → ℝ) (B : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (F₁ : Fin 4 → ℝ) (F₂ : Fin 4 → Fin 4 → ℝ) :
    ∑ i, ∑ j, c i j * ∑ k, (B i j k * F₁ k + A j k * ∑ l, A i l * F₂ l k) =
      (∑ k, (∑ i, ∑ j, c i j * B i j k) * F₁ k) +
        ∑ l, ∑ k, (∑ i, ∑ j, c i j * (A i l * A j k)) * F₂ l k := by
  have h₁ : ∑ k, (∑ i, ∑ j, c i j * B i j k) * F₁ k =
      ∑ i, ∑ j, c i j * ∑ k, B i j k * F₁ k := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have h₂ : ∑ l, ∑ k, (∑ i, ∑ j, c i j * (A i l * A j k)) * F₂ l k =
      ∑ i, ∑ j, c i j * ∑ k, A j k * ∑ l, A i l * F₂ l k := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    calc ∑ l, ∑ k, ∑ i, ∑ j, c i j * (A i l * A j k) * F₂ l k =
          ∑ l, ∑ i, ∑ k, ∑ j, c i j * (A i l * A j k) * F₂ l k :=
          Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm
      _ = ∑ i, ∑ l, ∑ j, ∑ k, c i j * (A i l * A j k) * F₂ l k := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ k, ∑ l, c i j * (A i l * A j k) * F₂ l k := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [h₁, h₂, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_add, ← Finset.sum_add_distrib]

/-- Theorem 3(ii): a second order operator applied to a composition is the operator with the new
coefficients at the image point. -/
theorem tiltedLine_operator_comp {Φ : ST → ST} (hΦ : ContDiff ℝ ∞ Φ) (c : Q → ST → ℝ) {f : ST → ℝ}
    (hf : ContDiff ℝ ∞ f) (z : ST) :
    ∑ q, c q z * D (acousticTubeWord q) (f ∘ Φ) z =
      ∑ q, tiltedLineCoefficientAt Φ c q z * D (acousticTubeWord q) f (Φ z) := by
  have hne : (∞ : ℕ∞ω) ≠ 0 := by simp
  have h₁ (i : Fin 4) := tiltedLine_partial_comp (z := z) (hf.differentiable hne _)
    (hΦ.differentiable hne _) i
  have h₂ (i j : Fin 4) := tiltedLine_partial_partial_comp hf hΦ i j z
  have hD₀ (g : ST → ℝ) : D (acousticTubeWord none) g = g := rfl
  have hD₁ (i : Fin 4) (g : ST → ℝ) : D (acousticTubeWord (some (.inl i))) g = ∂ i g := rfl
  have hD₂ (i j : Fin 4) (g : ST → ℝ) :
      D (acousticTubeWord (some (.inr (i, j)))) g = ∂ i (∂ j g) := rfl
  simp only [Fintype.sum_option, Fintype.sum_sum_type, Fintype.sum_prod_type, hD₀, hD₁, hD₂]
  simp only [h₁, h₂, tiltedLineCoefficientAt, comp_apply]
  have h₃ := tiltedLine_sum_exchange (fun i j ↦ c (some (.inr (i, j))) z)
    (fun i k ↦ ∂ i (tiltedLineCoord Φ k) z) (fun i j k ↦ ∂ i (∂ j (tiltedLineCoord Φ k)) z)
    (fun k ↦ ∂ k f (Φ z)) (fun l k ↦ ∂ l (∂ k f) (Φ z))
  rw [h₃]
  have h₄ : ∑ i, c (some (.inl i)) z * ∑ k, ∂ i (tiltedLineCoord Φ k) z * ∂ k f (Φ z) =
      ∑ k, (∑ i, c (some (.inl i)) z * ∂ i (tiltedLineCoord Φ k) z) * ∂ k f (Φ z) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h₄]
  simp only [add_mul, Finset.sum_add_distrib]
  ring

end Chain

end NLW
