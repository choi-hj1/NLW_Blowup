module

public import NLW.Acoustic.VanishCloseBasicNullExpand
public import NLW.Acoustic.VanishCloseBasicNullTransport
public import NLW.Scalar.LevelPhysicalTests

import all NLW.Scalar.LevelPhysicalTests
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Uniform data of the expanded operator

Appendix B.4: for a family with uniform derivatives of the drift and of the metric, the hypotheses
on the drift and on the coefficients of the expanded operator hold with common constants. A family
of functions of the physical coordinates gives such a family.

* `basicNullUniform_physical`: from the physical coordinates.
* `exists_basicNull_uniform_data`: the common constants.
-/

public section

noncomputable section

open Function MeasureTheory Metric Set
open scoped ContDiff FourierTransform

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3

variable {ι : Type*} {K : Set Space}

/-- A family of functions of the physical coordinates with uniform derivatives. -/
theorem basicNullUniform_physical {N : ℕ} {f : ι → ST → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hK : ∀ i, ∀ z : ST, z.2 ∉ K → f i z = 0) {M : ℝ} (hM : ∀ i, ∀ r ≤ N, ∀ z, ‖iteratedFDeriv ℝ r (f i) z‖ ≤ M) :
    basicNullUniform K N fun i ↦ f i ∘ levelPhysicalCoordinates := by
  let e : CT →L[ℝ] ST := levelPhysicalCoordinates.toContinuousLinearMap
  refine ⟨fun i ↦ (hf i).comp levelPhysicalCoordinates.contDiff, fun i t y hy ↦ hK i (t, y) hy,
    |M| * (1 + ‖e‖) ^ N, fun i r hr x ↦ ?_⟩
  change ‖iteratedFDeriv ℝ r (f i ∘ e) x‖ ≤ _
  rw [e.iteratedFDeriv_comp_right (hf i) x (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h₁ : (1 : ℝ) ≤ 1 + ‖e‖ := le_add_of_nonneg_right (norm_nonneg _)
  refine mul_le_mul ((hM i r hr _).trans (le_abs_self M)) ?_ (by positivity) (abs_nonneg M)
  exact (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) r).trans (pow_le_pow_right₀ h₁ hr)

private theorem uniform_bound {N : ℕ} {f : ι → CT → ℝ} (hf : basicNullUniform K N f) :
    ∃ M, 0 ≤ M ∧ ∀ i x, |f i x| ≤ M := by
  obtain ⟨-, -, M, hM⟩ := hf
  refine ⟨|M|, abs_nonneg M, fun i x ↦ ?_⟩
  have h := hM i 0 (Nat.zero_le _) x
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  exact h.trans (le_abs_self M)

/-- The hypotheses on the drift and on the coefficients of the expanded operator, with constants common to the
family. -/
theorem exists_basicNull_uniform_data (hK : IsCompact K) {B : ι → Fin 3 → CT → ℝ}
    {γ : ι → Fin 3 → Fin 3 → CT → ℝ} (hB : ∀ j, basicNullUniform K 14 fun i ↦ B i j)
    (hγ : ∀ j k, basicNullUniform K 13 fun i ↦ γ i j k) (c : ℝ) :
    ∃ A L : ℝ, ∀ i, BasicNullDrift (B i) K A L ∧
      (∀ α, ContDiff ℝ ∞ (basicNullCoefficient (B i) (γ i) c α)) ∧
      (∀ α t, ∀ y ∉ K, basicNullCoefficient (B i) (γ i) c α (scalarSliceMap t y) = 0) ∧
      ∀ α t ξ, ‖𝓕 (fun y : Space ↦ ((basicNullCoefficient (B i) (γ i) c α (scalarSliceMap t y) : ℝ) : ℂ)) ξ‖ ≤
        A * japaneseBracket ξ ^ (-12 : ℤ) := by
  have hβ : basicNullUniform K 13 fun i ↦ basicNullDivergence (B i) :=
    (basicNullUniform.sum Finset.univ fun j ↦
      (hB j).fderiv_apply hK.isClosed (scalarSpatialDirection j)).const_mul _
  have ha (α : BasicNullIndex) := basicNullUniform_coefficient hK.isClosed hB hγ c α
  have h₁ (j : Fin 3) := ((hB j).mono (by norm_num : 12 ≤ 14)).exists_fourier_decay hK
  have h₂ := (hβ.mono (by norm_num : 12 ≤ 13)).exists_fourier_decay hK
  have h₃ (α : BasicNullIndex) := (ha α).exists_fourier_decay hK
  have h₄ (j : Fin 3) := uniform_bound (hB j)
  have h₅ := uniform_bound hβ
  choose C₁ hC₁ hb₁ using h₁
  obtain ⟨C₂, hC₂, hb₂⟩ := h₂
  choose C₃ hC₃ hb₃ using h₃
  choose L₁ hL₁ hl₁ using h₄
  obtain ⟨L₂, hL₂, hl₂⟩ := h₅
  have hs₁ : 0 ≤ ∑ j, C₁ j := Finset.sum_nonneg fun j _ ↦ hC₁ j
  have hs₃ : 0 ≤ ∑ α, C₃ α := Finset.sum_nonneg fun α _ ↦ hC₃ α
  have hsL : 0 ≤ ∑ j, L₁ j := Finset.sum_nonneg fun j _ ↦ hL₁ j
  have hle₁ (j : Fin 3) : C₁ j ≤ ∑ j, C₁ j := Finset.single_le_sum (fun j _ ↦ hC₁ j) (Finset.mem_univ j)
  have hle₃ (α : BasicNullIndex) : C₃ α ≤ ∑ α, C₃ α := Finset.single_le_sum (fun α _ ↦ hC₃ α) (Finset.mem_univ α)
  have hleL (j : Fin 3) : L₁ j ≤ ∑ j, L₁ j := Finset.single_le_sum (fun j _ ↦ hL₁ j) (Finset.mem_univ j)
  have hz (ξ : Space) : 0 ≤ japaneseBracket ξ ^ (-12 : ℤ) := zpow_nonneg (japaneseBracket_pos ξ).le _
  refine ⟨(∑ j, C₁ j) + C₂ + ∑ α, C₃ α, (∑ j, L₁ j) + L₂, fun i ↦ ⟨?_, fun α ↦ (ha α).1 i, fun α ↦ (ha α).2.1 i,
    fun α t ξ ↦ (hb₃ α i t ξ).trans (mul_le_mul_of_nonneg_right (by linarith only [hle₃ α, hs₁, hC₂]) (hz ξ))⟩⟩
  exact
    { smooth := fun j ↦ (hB j).1 i
      isCompact := hK
      exterior := fun j ↦ (hB j).2.1 i
      exterior_divergence := hβ.2.1 i
      nonneg := by positivity
      decay := fun j t ξ ↦ (hb₁ j i t ξ).trans
        (mul_le_mul_of_nonneg_right (by linarith only [hle₁ j, hs₃, hC₂]) (hz ξ))
      decay_divergence := fun t ξ ↦ (hb₂ i t ξ).trans
        (mul_le_mul_of_nonneg_right (by linarith only [hs₁, hs₃]) (hz ξ))
      bound := fun j x ↦ (hl₁ j i x).trans (by linarith only [hleL j, hL₂])
      bound_divergence := fun x ↦ (hl₂ i x).trans (by linarith only [hsL]) }

end NLW
