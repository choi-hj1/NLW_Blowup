module

public import NLW.Acoustic.VanishCloseBandSumGapSymbol
public import NLW.Acoustic.VanishCloseHighFaceEnergySmall
public import NLW.Scalar.HighRiccatiWeylEnvelope

import all NLW.Acoustic.VanishCloseBandSumGapSymbol
import all NLW.Acoustic.VanishCloseBandSumJets
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Tests multiplied by functions of the magnitude

Section 8.8, Lemma 8.13: the derivatives in position and covector of a function of `θ, k` are
logarithmic derivatives in `k`, and each covector derivative gains a factor `⟨ξ⟩⁻¹`. A test of order
zero, supported where the magnitude `k` is large, times a function of `k` with bounded logarithmic
derivatives through order fourteen there, is a test of order zero, with the bound of the function as
a factor.

* `VanishCloseBandSumCoefficients.exists_log_root_jets`: the jets of the logarithm of the root.
* `VanishCloseBandSumCoefficients.exists_profile_jets`: the orders of the products.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "PT" => ℝ × Space × Space
local notation "J" => japaneseBracket

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  {S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g}

namespace VanishCloseBandSumCoefficients

variable {K : Set Space} {D κ K₀ : ℝ} (hS : S.VanishCloseBandSumCoefficients K D κ K₀)

private theorem dilated_smooth {f : Space × Space → ℝ} (hf : ContDiff ℝ ∞ f) (ξ : Space) :
    ContDiff ℝ ∞ (fun x : Space × Space ↦ f (x.1, J ξ • x.2)) :=
  hf.comp (contDiff_fst.prodMk (contDiff_const.fun_smul contDiff_snd))

include hS

/-- The logarithm of the root of the metric has uniform jets in the position and the dilated
covector. -/
theorem exists_log_root_jets : ∃ E ≥ (1 : ℝ), ∀ m t (y ξ : Space) i, 1 ≤ i → i ≤ 14 →
    ‖iteratedFDeriv ℝ i (fun x : Space × Space ↦ Real.log (S.bandSumRoot m (t, x.1, J ξ • x.2)))
      (y, (J ξ)⁻¹ • ξ)‖ ≤ E ^ i := by
  obtain ⟨A, hA, hj⟩ := hS.exists_symbol_jets
  let E := 1 + 2 ^ 14 * (A * A)
  have hE : 1 ≤ E := le_add_of_nonneg_right (by positivity)
  refine ⟨E, hE, fun m t y ξ i hi hi' ↦ ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hi
  obtain ⟨h₁, h₂, -⟩ := hj m t
  have hξ := japaneseBracket_pos ξ
  let Λ (x : Space × Space) : ℝ := S.bandSumRoot m (t, x.1, J ξ • x.2)
  have hΛ : ContDiff ℝ ∞ Λ := dilated_smooth h₁.smooth ξ
  have hΛ' : ContDiff ℝ ∞ fun x ↦ (Λ x)⁻¹ := dilated_smooth h₂.smooth ξ
  have hpos (x : Space × Space) : 0 < Λ x := hS.root_pos m _
  have he : fderiv ℝ (fun x ↦ Real.log (Λ x)) = fun x ↦ (Λ x)⁻¹ • fderiv ℝ Λ x := by
    funext x
    exact ((hΛ.differentiable (by simp) x).hasFDerivAt.log (hpos x).ne').fderiv
  change ‖iteratedFDeriv ℝ (n + 1) (fun x ↦ Real.log (Λ x)) _‖ ≤ _
  rw [← norm_iteratedFDeriv_fderiv, he]
  have hdΛ : ContDiff ℝ ∞ (fderiv ℝ Λ) := hΛ.fderiv_right (by simp)
  refine (norm_iteratedFDeriv_smul_le hΛ' hdΛ _ (by exact_mod_cast le_top : (n : ℕ∞ω) ≤ ∞)).trans ?_
  have hterm (j : ℕ) (hj' : j ∈ Finset.range (n + 1)) :
      (n.choose j : ℝ) * ‖iteratedFDeriv ℝ j (fun x ↦ (Λ x)⁻¹) (y, (J ξ)⁻¹ • ξ)‖ *
        ‖iteratedFDeriv ℝ (n - j) (fderiv ℝ Λ) (y, (J ξ)⁻¹ • ξ)‖ ≤ (n.choose j : ℝ) * (A * A) := by
    have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.1 hj')
    have e₁ := h₂.bound j (by omega) y ξ
    have e₂ := h₁.bound (n - j + 1) (by omega) y ξ
    rw [Real.rpow_neg_one] at e₁
    rw [Real.rpow_one] at e₂
    rw [norm_iteratedFDeriv_fderiv, mul_assoc]
    refine mul_le_mul_of_nonneg_left ((mul_le_mul e₁ e₂ (norm_nonneg _) (by positivity)).trans_eq ?_)
      (Nat.cast_nonneg _)
    field_simp
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
  refine le_trans ?_ (le_self_pow₀ hE (Nat.succ_ne_zero n))
  have h₃ : (2 : ℝ) ^ n ≤ 2 ^ 14 := pow_le_pow_right₀ (by norm_num) (by omega)
  linarith only [mul_le_mul_of_nonneg_right h₃ (mul_nonneg hA hA)]

/-- Section 8.8, Lemma 8.13: tests of order zero times functions of the time and the magnitude. If
the test is supported where the magnitude is at least `μ m t ≥ k₁ > k₀`, the function is smooth
above `k₀`, and on that range the logarithmic derivatives of the function through order fourteen are
at most `B m t`, then the product has order zero with a multiple of `B m t`. -/
theorem exists_profile_jets {q : ℕ → PT → ℝ} (hq : VanishCloseBandSumSymbol K 0 q) {k₀ k₁ : ℝ}
    (hk₁ : k₀ < k₁) {μ : ℕ → ℝ → ℝ} (hμ : ∀ m t, k₁ ≤ μ m t)
    (hsup : ∀ m t w, q m (t, w) ≠ 0 → μ m t ≤ S.bandSumMagnitude m (t, w)) :
    ∃ C ≥ (0 : ℝ), ∀ (φ : ℕ → ℝ → ℝ → ℝ) (B : ℕ → ℝ → ℝ), (∀ m t, 0 ≤ B m t) →
      (∀ m t, ContDiffOn ℝ ∞ (φ m t) (Ioi k₀)) →
      (∀ m t, ∀ n ≤ 14, ∀ k ≥ μ m t, ‖iteratedLogDeriv n (φ m t) k‖ ≤ B m t) → ∀ m t,
        VanishCloseBandSumJets 0 (C * B m t)
          (fun w ↦ q m (t, w) * φ m t (S.bandSumMagnitude m (t, w))) := by
  obtain ⟨E, hE, hlog⟩ := hS.exists_log_root_jets
  obtain ⟨Q, hQ, hjets⟩ := hq.jets
  let C (n : ℕ) : ℝ := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * Q *
    ((n - i).factorial * E ^ (n - i))
  have hC (n : ℕ) : 0 ≤ C n := Finset.sum_nonneg fun i _ ↦ by positivity
  refine ⟨∑ n ∈ Finset.range 15, C n, Finset.sum_nonneg fun n _ ↦ hC n,
    fun φ B hB hφ hφB m t ↦ ?_⟩
  have hqs : ContDiff ℝ ∞ fun w ↦ q m (t, w) := (hq.smooth m).comp (contDiff_const.prodMk contDiff_id)
  have hks : ContDiff ℝ ∞ fun w ↦ S.bandSumMagnitude m (t, w) :=
    (hS.contDiff_magnitude m).comp (contDiff_const.prodMk contDiff_id)
  -- the support of a slice
  have hts {w : Space × Space} (hw : w ∈ tsupport fun w ↦ q m (t, w)) :
      μ m t ≤ S.bandSumMagnitude m (t, w) :=
    closure_minimal (fun w hw ↦ hsup m t w hw) (isClosed_le continuous_const hks.continuous) hw
  have hoff {w : Space × Space} (hw : w ∉ tsupport fun w ↦ q m (t, w)) :
      (fun w ↦ q m (t, w) * φ m t (S.bandSumMagnitude m (t, w))) =ᶠ[𝓝 w] fun _ ↦ 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp hw).mono fun v hv ↦ by
      change q m (t, v) * _ = 0
      rw [show q m (t, v) = 0 from hv, zero_mul]
  refine ⟨contDiff_iff_contDiffAt.mpr fun w ↦ ?_, mul_nonneg (Finset.sum_nonneg fun n _ ↦ hC n) (hB m t),
    fun n hn y ξ ↦ ?_⟩
  · by_cases hw : w ∈ tsupport fun w ↦ q m (t, w)
    · have hk : k₀ < S.bandSumMagnitude m (t, w) := hk₁.trans_le ((hμ m t).trans (hts hw))
      exact hqs.contDiffAt.mul (((hφ m t).contDiffAt (isOpen_Ioi.mem_nhds hk)).comp w hks.contDiffAt)
    · exact contDiffAt_const.congr_of_eventuallyEq (hoff hw)
  · rw [Real.rpow_zero, mul_one]
    have hξ := japaneseBracket_pos ξ
    let x₀ : Space × Space := (y, (J ξ)⁻¹ • ξ)
    let d (x : Space × Space) : Space × Space := (x.1, J ξ • x.2)
    have hd : ContDiff ℝ ∞ d := contDiff_fst.prodMk (contDiff_const.fun_smul contDiff_snd)
    by_cases hw : d x₀ ∈ tsupport fun w ↦ q m (t, w)
    · have hH := S.bandScale_pos m t
      let u (x : Space × Space) : ℝ :=
        Real.log (S.bandScale m t) + Real.log (S.bandSumRoot m (t, x.1, J ξ • x.2))
      have hrs : ContDiff ℝ ∞ fun x : Space × Space ↦ S.bandSumRoot m (t, x.1, J ξ • x.2) :=
        (hS.contDiff_root m).comp (contDiff_const.prodMk hd)
      have hls : ContDiff ℝ ∞ fun x : Space × Space ↦
          Real.log (S.bandSumRoot m (t, x.1, J ξ • x.2)) :=
        contDiff_iff_contDiffAt.mpr fun x ↦ hrs.contDiffAt.log (hS.root_pos m _).ne'
      have hu (x : Space × Space) : Real.exp (u x) = S.bandSumMagnitude m (t, d x) := by
        rw [Real.exp_add, Real.exp_log hH, Real.exp_log (hS.root_pos m _), bandSumMagnitude_eq]
      have hk : k₀ < Real.exp (u x₀) := by
        rw [hu]
        exact hk₁.trans_le ((hμ m t).trans (hts hw))
      have h := norm_iteratedFDeriv_cutoff_log_profile_le (n := n) (q := fun x ↦ q m (t, d x))
        isOpen_Ioi (hφ m t) (contDiff_const.add hls).contDiffAt (hqs.comp hd).contDiffAt
        (show Real.exp (u x₀) ∈ Ioi k₀ from hk) (C := B m t) (D := E) (B := Q)
        (fun i hi ↦ hφB m t i (hi.trans hn) _ (by rw [hu]; exact hts hw))
        (fun i hi hi' ↦ by
          have he : iteratedFDeriv ℝ i u x₀ = iteratedFDeriv ℝ i (fun x : Space × Space ↦
              Real.log (S.bandSumRoot m (t, x.1, J ξ • x.2))) x₀ := by
            obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
            rw [iteratedFDeriv_succ_eq_comp_right, iteratedFDeriv_succ_eq_comp_right]
            have hf : fderiv ℝ u = fderiv ℝ (fun x : Space × Space ↦
                Real.log (S.bandSumRoot m (t, x.1, J ξ • x.2))) :=
              funext fun x ↦ fderiv_const_add _
            simp only [Function.comp_apply, hf]
          rw [he]
          exact hlog m t y ξ i hi (hi'.trans hn))
        (fun i hi ↦ by
          have h := hjets m t i (hi.trans hn) y ξ
          rwa [Real.rpow_zero, mul_one] at h)
      have he : (fun x ↦ q m (t, d x) • φ m t (Real.exp (u x))) = fun x : Space × Space ↦
          q m (t, x.1, J ξ • x.2) * φ m t (S.bandSumMagnitude m (t, x.1, J ξ • x.2)) :=
        funext fun x ↦ congrArg (fun k ↦ q m (t, d x) * φ m t k) (hu x)
      rw [he] at h
      refine h.trans (mul_le_mul_of_nonneg_right ?_ (hB m t))
      exact Finset.single_le_sum (f := C) (fun n _ ↦ hC n) (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
    · have hz : (fun x : Space × Space ↦ q m (t, x.1, J ξ • x.2) *
          φ m t (S.bandSumMagnitude m (t, x.1, J ξ • x.2))) =ᶠ[𝓝 x₀] fun _ ↦ 0 :=
        hd.continuous.continuousAt.eventually (hoff hw)
      rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hz n).eq_of_nhds]
      have h₀ : iteratedFDeriv ℝ n (fun _ : Space × Space ↦ (0 : ℝ)) x₀ = 0 := by
        simp only [iteratedFDeriv_fun_zero]
      rw [h₀, norm_zero]
      exact mul_nonneg (Finset.sum_nonneg fun n _ ↦ hC n) (hB m t)

end VanishCloseBandSumCoefficients
end GraphJoinFailureSequence
end NLW
