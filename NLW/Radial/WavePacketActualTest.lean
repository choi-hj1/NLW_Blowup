module

public import NLW.Radial.JoinedLinearBasicForm
public import NLW.Radial.WavePacketActualBasic

import NLW.Radial.JoinedLinearBridgeOuter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The wave test in the form of the basic estimate

Lemma 5.5, for the additional test (5.41). The operator of the wave test is multiplied by the number
`r σ`. Here `σ = j₀ + 1/2` is the coefficient of the form of `∂ₓ P₁` in step 2 of the proof of
Proposition 5.7, and `r P₁` with `0 ≤ r ≤ 1` is the coefficient in the continuation in step 2 of the
proof of Proposition 5.3.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Outer" => ℝ × (ℝ × ℝ) × Space
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Line[" J "]" => Lp ℝ 2 (smallLineMeasure J)

namespace JoinedParams

variable {q : JoinedParams} {s σ σ₀ : ℝ} {S₀ : Line[q.S] →L[ℝ] Line[q.S]}

private theorem smallLip_smul {T : AcousticTranslationFlow Line[q.S]} {c : ℝ}
    (h : SmallLip T S₀ c) (hσ : |σ| ≤ σ₀) : SmallLip T (σ • S₀) (σ₀ * c) := fun t u => by
  rw [smul_apply, smul_apply, map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc,
    mul_assoc, ← mul_assoc c]
  exact mul_le_mul hσ (h t u) (norm_nonneg _) ((abs_nonneg σ).trans hσ)

/-- A bounded multiple of the operator of the wave test. -/
theorem BasicWaveOperator.smul (h : q.BasicWaveOperator s S₀) (hσ : |σ| ≤ σ₀) :
    q.BasicWaveOperator (σ₀ * s) (σ • S₀) where
  test :=
    { norm_le := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul hσ h.test.norm_le (norm_nonneg _) ((abs_nonneg σ).trans hσ)
      symm := fun x y => by
        rw [smul_apply, smul_apply, real_inner_smul_left, real_inner_smul_right, h.test.symm]
      lip := fun i => smallLip_smul (h.test.lip i) hσ
      lip_aux := fun j => smallLip_smul (h.test.lip_aux j) hσ }
  gain _ _ _ hc hcb u u' hu := by
    rw [smul_apply, smul_apply, map_smul, ← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc σ₀,
      mul_assoc σ₀]
    exact mul_le_mul hσ (h.gain hc hcb hu) (norm_nonneg _) ((abs_nonneg σ).trans hσ)
  off _ hg hz := by rw [smul_apply, h.off hg hz, smul_zero]

/-- The leading terms as one vector. -/
private noncomputable def testLoad (q : JoinedParams) {g : Smooth} (hg : SmallInside g) : Line[q.S] :=
  q.lineVec none (q.small_outerField_inside (q.small_outerField_inside hg none) (some none)) +
    (1 / 4 : ℝ) • ∑ k, q.lineVec none (smallInside_angular q hg k)

private theorem lineVec_none_ae {g : Smooth} (hg : SmallInside g) :
    q.lineVec none hg =ᵐ[smallLineMeasure q.S] smallLineFun g := by
  filter_upwards [lineVec_ae (q := q) (i := none) hg] with z hz
  rw [hz]
  change Real.sqrt 1 * _ = _
  rw [Real.sqrt_one, one_mul]

private theorem testLoad_ae {g : Smooth} (hg : SmallInside g) :
    testLoad q hg =ᵐ[smallLineMeasure q.S] smallLineFun (wavePacketOuterLoad q.Ω q.S g) := by
  have h₁ : ∀ᵐ z ∂smallLineMeasure q.S, ∀ k, q.lineVec none (smallInside_angular q hg k) z =
      smallLineFun (q.outerField (some (some k)) (q.outerField (some (some k)) g)) z :=
    ae_all_iff.2 fun k => lineVec_none_ae _
  filter_upwards [Lp.coeFn_add (q.lineVec none (q.small_outerField_inside
      (q.small_outerField_inside hg none) (some none)))
      ((1 / 4 : ℝ) • ∑ k, q.lineVec none (smallInside_angular q hg k)),
    Lp.coeFn_smul (1 / 4 : ℝ) (∑ k, q.lineVec none (smallInside_angular q hg k)),
    Lp.coeFn_finsetSum Finset.univ fun k => q.lineVec none (smallInside_angular q hg k),
    lineVec_none_ae (q.small_outerField_inside (q.small_outerField_inside hg none) (some none)),
    h₁] with z h₂ h₃ h₄ h₅ h₆
  rw [testLoad, h₂, Pi.add_apply, h₃, Pi.smul_apply, h₄, h₅, Finset.sum_apply,
    Finset.sum_congr rfl fun k _ => h₆ k, wavePacketOuterLoad, outerField_phase, joinedLinearSphere_eq]
  simp only [smallLineFun_apply, Fin.sum_univ_three]
  rfl

end JoinedParams

open JoinedParams in
/-- Lemma 5.5, with the numbers of the basic estimate. For `|σ| ≤ σ₀` and `|r| ≤ 1` there is a test
operator for the coefficient `r P₁` whose bounds `s` depend only on `m`, `N`, on the class `w`, on
`cW` and on `σ₀`. The form of `σ r ∂ₓ P₁` is cancelled up to `ε σ₀ (5 cW / √N + R₁ √ε)`. The
hypotheses are the range of the parameters, which holds for small `ε`, and the properties `IsWave`
of `P₁`, which are not proved here for a given `P₁`. -/
theorem exists_basicWaveTest {N : ℕ} (hN : 1 ≤ N) (m : ℕ) {cW : ℝ} (hcW : 0 ≤ cW)
    (w : JoinedWaveClass N) {σ₀ : ℝ} (hσ₀ : 0 ≤ σ₀) :
    ∃ s ≥ (0 : ℝ), ∃ R₁ ≥ (0 : ℝ), ∀ (q : JoinedParams) {P₁ : Smooth},
      JoinedLinearOrderRange q → q.ε ≤ 1 / 73728 → q.IsWave m cW w P₁ →
      ∀ {σ r : ℝ}, |σ| ≤ σ₀ → |r| ≤ 1 → ∃ S₀ : Line[q.S] →L[ℝ] Line[q.S],
        q.BasicWaveOperator s S₀ ∧
        ∀ {p : ℝ} (hb : SmallBounded (smallLineFun (joinedSmoothRadial (r • P₁))) p),
          q.BasicWaveForm hb σ (σ₀ * (5 * cW / Real.sqrt N + R₁ * q.ε ^ (1 / 2 : ℝ))) S₀ := by
  obtain ⟨s, hs, R₁, hR₁, h⟩ := exists_basicWaveOperator hN m hcW w
  refine ⟨σ₀ * s, mul_nonneg hσ₀ hs, R₁, hR₁, fun q P₁ hq hε hw σ r hσ hr => ?_⟩
  obtain ⟨S₀, hS, hform⟩ := h q hq hε hw
  have hσr : |σ * r| ≤ σ₀ := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg σ) hr).trans hσ
  refine ⟨(σ * r) • S₀, hS.smul hσr, fun {p} hb g hg => ?_⟩
  intro U
  have h₁ := hform hg.1 U (testLoad q hg)
    ((lineVec_none_ae _).mono fun z hz _ => hz) ((testLoad_ae hg).mono fun z hz _ => hz)
  have h₂ : ⟪smallMul (smallLineMeasure q.S) hb U, U⟫_ℝ =
      r * ∫ z, smallLineFun (joinedSmoothRadial P₁) z * U z ^ 2 ∂smallLineMeasure q.S := by
    rw [L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [smallMul_ae hb U] with z hz
    rw [hz, Derivation.map_smul]
    change U z * (r * smallLineFun (joinedSmoothRadial P₁) z * U z) = _
    ring
  have h₃ : ⟪testLoad q hg, S₀ U⟫_ℝ = ⟪q.lineVec none (q.small_outerField_inside
      (q.small_outerField_inside hg none) (some none)), S₀ U⟫_ℝ +
        1 / 4 * ∑ k, ⟪q.lineVec none (smallInside_angular q hg k), S₀ U⟫_ℝ := by
    rw [testLoad, inner_add_left, real_inner_smul_left, sum_inner]
  rw [h₃] at h₁
  rw [h₂]
  simp only [smul_apply, real_inner_smul_right, ← Finset.mul_sum]
  set A := ⟪q.lineVec none (q.small_outerField_inside
    (q.small_outerField_inside hg none) (some none)), S₀ U⟫_ℝ
  set B := ∑ k, ⟪q.lineVec none (smallInside_angular q hg k), S₀ U⟫_ℝ
  set I := ∫ z, smallLineFun (joinedSmoothRadial P₁) z * U z ^ 2 ∂smallLineMeasure q.S
  have h₄ : q.ε * (σ * r * A + 1 / 4 * (σ * r * B)) + σ * (r * I) =
      σ * r * (q.ε * (A + 1 / 4 * B) + I) := by ring
  rw [h₄, abs_mul]
  refine (mul_le_mul hσr h₁ (abs_nonneg _) hσ₀).trans_eq ?_
  ring

end NLW
