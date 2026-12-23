module

public import NLW.Acoustic.VanishCloseBandSumChart
public import NLW.Acoustic.VanishCloseBandSumWeights

import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.VanishCloseBandSumBalance
import all NLW.Acoustic.VanishCloseBandSumGapSymbol
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Sums over the bands

Section 8.9, (8.33): a sum over the bands of weights with derivatives bounded by `H^(-1/100)` and of
symbols of order zero, uniformly in the band, has order `1 / 50`, and its derivatives in the
rescaled covector through order fourteen are bounded by `H^(-1/100)`. The number of bands is a
multiple of `N`, and the weights have a factor `1 / (1 + N)` to spare.

* `VanishCloseBandSumJets.sum`, `VanishCloseBandSumJets.raw_jets`: finite sums and the rescaled covector.
* `GraphJoinFailureSequence.VanishCloseBandSumWeights`: admissible weights.
* `GraphJoinFailureSequence.bandSumSeries`: the sums.
* `VanishCloseBandSumCoefficients.regular_series`, `VanishCloseBandSumCoefficients.raw_series`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "PT" => ℝ × Space × Space
local notation "J" => japaneseBracket
local notation "Raw" => Space × (Fin 3 → ℝ)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

namespace VanishCloseBandSumJets

/-- Finite sums of symbols of the same order. -/
theorem sum {ι : Type*} {s : Finset ι} {σ C : ℝ} {f : ι → Space × Space → ℝ}
    (h : ∀ j ∈ s, VanishCloseBandSumJets σ C (f j)) :
    VanishCloseBandSumJets σ (s.card * C) (fun w ↦ ∑ j ∈ s, f j w) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simpa using contDiff_const, by simp, fun r _ y ξ ↦ ?_⟩
    simp
  | insert a s ha ih =>
    have h₁ := (h a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))
    simp only [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    refine h₁.mono (le_of_eq ?_)
    push_cast
    ring

/-- The derivatives of a symbol of order zero in the rescaled covector, where the scaled bracket is
bounded below. -/
theorem raw_jets {g : Space × Space → ℝ} {C : ℝ} (hg : VanishCloseBandSumJets 0 C g) {H b : ℝ}
    (hH : 0 < H) (hb : 0 < b) {y ξ : Space} (hξ : b ≤ H * J ξ) :
    ContDiff ℝ ∞ (fun x : Raw ↦ g (x.1, H⁻¹ • WithLp.toLp 2 x.2)) ∧ ∀ i ≤ 14,
      ‖iteratedFDeriv ℝ i (fun x : Raw ↦ g (x.1, H⁻¹ • WithLp.toLp 2 x.2))
        (vanishCloseBandSumScale H (y, ξ))‖ ≤ C * (1 + 2 / b) ^ 14 := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap
  have hJ := japaneseBracket_pos ξ
  let a := (H * J ξ)⁻¹
  have ha : 0 < a := inv_pos.mpr (mul_pos hH hJ)
  have hab : a ≤ 1 / b := by
    rw [one_div]
    exact inv_anti₀ hb hξ
  let T : Raw →L[ℝ] Space × Space := (ContinuousLinearMap.fst ℝ Space (Fin 3 → ℝ)).prod
    (a • (e.comp (ContinuousLinearMap.snd ℝ Space (Fin 3 → ℝ))))
  have he (z : Fin 3 → ℝ) : ‖(WithLp.toLp 2 z : Space)‖ ≤ 2 * ‖z‖ := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [EuclideanSpace.real_norm_sq_eq]
    calc _ ≤ ∑ _ : Fin 3, ‖z‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm z i) _
      _ = 3 * ‖z‖ ^ 2 := by simp
      _ ≤ _ := by nlinarith only [sq_nonneg ‖z‖]
  have hT : ‖T‖ ≤ 1 + 2 / b := by
    refine T.opNorm_le_bound (by positivity) fun x ↦ ?_
    have h₁ := norm_fst_le x
    have h₂ := norm_snd_le x
    have h₃ := norm_nonneg x
    change max ‖x.1‖ ‖a • (WithLp.toLp 2 x.2 : Space)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg ha.le]
    refine max_le (h₁.trans (le_mul_of_one_le_left h₃ (le_add_of_nonneg_right (by positivity)))) ?_
    refine (mul_le_mul hab ((he x.2).trans (mul_le_mul_of_nonneg_left h₂ two_pos.le))
      (norm_nonneg _) (by positivity)).trans ?_
    have h₄ : 1 / b * (2 * ‖x‖) = 2 / b * ‖x‖ := by ring
    rw [h₄, add_mul, one_mul]
    exact le_add_of_nonneg_left h₃
  have hsm : ContDiff ℝ ∞ (fun x : Raw ↦ g (x.1, H⁻¹ • WithLp.toLp 2 x.2)) :=
    hg.smooth.comp (contDiff_fst.prodMk ((e.contDiff.comp contDiff_snd).const_smul H⁻¹))
  refine ⟨hsm, fun i hi ↦ ?_⟩
  let f (x : Space × Space) := g (x.1, J ξ • x.2)
  have hf : ContDiff ℝ ∞ f := hg.smooth.comp (contDiff_fst.prodMk (contDiff_const.fun_smul contDiff_snd))
  have hfun : (fun x : Raw ↦ g (x.1, H⁻¹ • WithLp.toLp 2 x.2)) = f ∘ T := by
    funext x
    change _ = g (x.1, J ξ • (a • (WithLp.toLp 2 x.2 : Space)))
    rw [smul_smul]
    congr 3
    simp only [a]
    field_simp
  have hpt : T (vanishCloseBandSumScale H (y, ξ)) = (y, (J ξ)⁻¹ • ξ) := by
    change (y, a • (H • ξ)) = _
    rw [smul_smul]
    congr 2
    simp only [a]
    field_simp
  rw [hfun, T.iteratedFDeriv_comp_right (n := ∞) hf _ (by simp), hpt]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have h₁ := hg.bound i hi y ξ
  rw [Real.rpow_zero, mul_one] at h₁
  have hbase : 1 ≤ 1 + 2 / b := le_add_of_nonneg_right (by positivity)
  exact mul_le_mul h₁ ((pow_le_pow_left₀ (norm_nonneg _) hT i).trans (pow_le_pow_right₀ hbase hi))
    (by positivity) hg.nonneg

end VanishCloseBandSumJets

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)

/-- Admissible weights for sums over the bands `j ≥ J₁`: after multiplication by `1 + N` they have the
bounds of the rescaled covector, they are smooth, they live at logarithmic magnitudes, and they are
zero for the bands with `n_j > b_* N`. -/
structure VanishCloseBandSumWeights (n : ℕ → ℝ) (α : ℝ) (J₁ : ℕ) (W : ℕ → ℕ → PT → ℝ) : Prop where
  raw : ∃ L > (0 : ℝ), ∀ j ≥ J₁, S.VanishCloseBandSumRaw 30 L
    (fun m p ↦ (1 + S.bandSumLength α m p.1) * W j m p)
  smooth : ∀ j ≥ J₁, ∀ m t, S.bandScale m t < Real.exp (-1) → ∀ x, ContDiffAt ℝ ∞ (W j m) (t, x)
  region : ∀ j ≥ J₁, ∀ m t, S.bandScale m t < Real.exp (-1) → ∀ x, W j m (t, x) ≠ 0 →
    1 ≤ S.bandSumMagnitude m (t, x) ∧
      S.bandSumMagnitude m (t, x) ≤ 3 * (2 * narrowWindowB * S.bandSumLength α m t + 1)
  top : ∀ j ≥ J₁, ∀ m t, S.bandScale m t < Real.exp (-1) → ∀ x,
    narrowWindowB * S.bandSumLength α m t < n j → W j m (t, x) = 0

/-- Symbols of order zero, uniformly in the band. -/
structure VanishCloseBandSumUniform (n : ℕ → ℝ) (J₁ : ℕ) (A : ℝ → ℕ → PT → ℝ) : Prop where
  smooth : ∀ j ≥ J₁, ∀ m t, S.bandScale m t < Real.exp (-1) → ∀ x, ContDiffAt ℝ ∞ (A (n j) m) (t, x)
  jets : ∃ C : ℝ, ∀ j ≥ J₁, ∀ m t, S.bandScale m t < Real.exp (-1) →
    VanishCloseBandSumJets 0 C (fun x ↦ A (n j) m (t, x))

/-- The sum over the bands `j ≥ J₁` with `n_j ≤ b_* N` of weights `W j` and symbols `A (n j)`. -/
@[expose] def bandSumSeries {n : ℕ → ℝ} (hn : Tendsto n atTop atTop) {α : ℝ} (hα : 0 < α) (J₁ : ℕ)
    (W : ℕ → ℕ → PT → ℝ) (A : ℝ → ℕ → PT → ℝ) (m : ℕ) (p : PT) : ℝ :=
  ∑ j ∈ scaledNarrowWindowActive n hn hα J₁ (S.bandScale m p.1), W j m p * A (n j) m p

variable {S}

/-- The magnitudes in the support of a sum over bands. -/
theorem VanishCloseBandSumWeights.series_region {n : ℕ → ℝ} {hn : Tendsto n atTop atTop} {α : ℝ}
    {hα : 0 < α} {J₁ : ℕ} {W : ℕ → ℕ → PT → ℝ} (hW : S.VanishCloseBandSumWeights n α J₁ W)
    (A : ℝ → ℕ → PT → ℝ) {m : ℕ} {t : ℝ} (ht : S.bandScale m t < Real.exp (-1)) {x : Space × Space}
    (hx : S.bandSumSeries hn hα J₁ W A m (t, x) ≠ 0) : 1 ≤ S.bandSumMagnitude m (t, x) ∧
      S.bandSumMagnitude m (t, x) ≤ 3 * (2 * narrowWindowB * S.bandSumLength α m t + 1) := by
  obtain ⟨j, hj, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
  exact hW.region j (mem_scaledNarrowWindowActive.mp hj).1 m t ht x (left_ne_zero_of_mul hne)

/-- Near a time of small scale the active bands may be replaced by a fixed finite set. -/
theorem VanishCloseBandSumWeights.series_eventuallyEq {n : ℕ → ℝ} {hn : Tendsto n atTop atTop}
    {α : ℝ} {hα : 0 < α} {J₁ : ℕ} {W : ℕ → ℕ → PT → ℝ} (hW : S.VanishCloseBandSumWeights n α J₁ W)
    (A : ℝ → ℕ → PT → ℝ) {m : ℕ} {t : ℝ} (ht : S.bandScale m t < Real.exp (-1)) (x : Space × Space) :
    S.bandSumSeries hn hα J₁ W A m =ᶠ[𝓝 (t, x)] fun p ↦
      ∑ j ∈ scaledNarrowWindowActive n hn hα J₁ (S.bandScale m t / 2), W j m p * A (n j) m p := by
  have hH := S.bandScale_pos m t
  have hc : Continuous fun p : PT ↦ S.bandScale m p.1 :=
    (contDiff_bandScale m).continuous.comp continuous_fst
  filter_upwards [eventually_bandScale_lt ht x,
    continuousAt_const.eventually_lt hc.continuousAt (half_lt_self hH)] with p hp hp'
  refine Finset.sum_subset (scaledNarrowWindowActive_subset_of_le (half_pos hH) hp'.le)
    fun j hj hj' ↦ ?_
  have hJ := (mem_scaledNarrowWindowActive.mp hj).1
  have hlt : narrowWindowB * S.bandSumLength α m p.1 < n j := lt_of_not_ge fun h ↦
    hj' (mem_scaledNarrowWindowActive.mpr ⟨hJ, h⟩)
  rw [show W j m p = 0 from hW.top j hJ m p.1 hp p.2 hlt, zero_mul]

namespace VanishCloseBandSumCoefficients

variable {K : Set Space} {D κ K₀ : ℝ} (hS : S.VanishCloseBandSumCoefficients K D κ K₀)
  {V : ℝ → ℝ} {n w : ℕ → ℝ} {F₀ : ℕ → ℝ → ℝ → Mat} {α c : ℝ} {J₀ : ℕ} {c' C' : ℝ}
  (hA : VanishCloseBandSumForms V n w F₀ α c J₀ c' C') {J₁ : ℕ} {W : ℕ → ℕ → PT → ℝ}
  (hW : S.VanishCloseBandSumWeights n α J₁ W) {A : ℝ → ℕ → PT → ℝ}
  (hU : S.VanishCloseBandSumUniform n J₁ A)

include hS hA hW hU

/-- (8.33): the sums over the bands have order `1 / 50`. -/
theorem regular_series : S.VanishCloseBandSumRegular (1 / 50)
    (S.bandSumSeries hA.tendsto hA.strip_pos J₁ W A) := by
  have hα := hA.strip_pos
  obtain ⟨L, hL, hraw⟩ := hW.raw
  obtain ⟨C₂, hC₂⟩ := hU.jets
  obtain ⟨C₁, hC₁, hdil⟩ := exists_logarithmic_symbol_jets
    (b := fun p : ℕ × ℝ ↦ S.bandMetric p.1 p.2) hS.const_pos hS.elliptic_pos hα
    (fun p i j ↦ hS.contDiff_bandMetric p.1 p.2 i j)
    (fun p i j r hr y ↦ hS.metric_slice_jets p.1 p.2 i j r hr y)
    (fun p y ξ ↦ hS.metric_elliptic p.1 (p.2, y) ξ) hL.le
  have hexp : Real.exp (-1) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (by norm_num)
  refine ⟨fun m t ht x ↦ ?_, 2 * (2 ^ 14 * (C₁ * max C₂ 0)), fun m t ht ↦ ?_⟩
  · refine ContDiffAt.congr_of_eventuallyEq ?_ (hW.series_eventuallyEq A ht x)
    refine ContDiffAt.sum fun j hj ↦ ?_
    have hj' := (mem_scaledNarrowWindowActive.mp hj).1
    exact (hW.smooth j hj' m t ht x).mul (hU.smooth j hj' m t ht x)
  have hH := S.bandScale_pos m t
  have hN := (bandSumLength_inv_lt hα ht).1
  let W₁ := 1 + S.bandSumLength α m t
  have hW₁ : 0 < W₁ := by positivity
  let s := scaledNarrowWindowActive n hA.tendsto hα J₁ (S.bandScale m t)
  have hterm (j : ℕ) (hj : j ∈ s) : VanishCloseBandSumJets (1 / 50)
      (W₁⁻¹ * (2 ^ 14 * (C₁ * max C₂ 0))) (fun x ↦ W j m (t, x) * A (n j) m (t, x)) := by
    have hj' := (mem_scaledNarrowWindowActive.mp hj).1
    obtain ⟨Q, hQ, hQW, hQj⟩ := hraw j hj' m t ht
    have h := (hdil (m, t) (S.bandScale m t) hH (ht.trans hexp) Q hQ
      (fun i hi x ↦ hQj i (hi.trans (by norm_num)) x) (fun x hx ↦ by
        obtain ⟨z, rfl⟩ := exists_scale_eq hH x
        rw [hQW] at hx
        exact hW.region j hj' m t ht z (right_ne_zero_of_mul hx))).1
    simp only [hQW] at h
    have h₁ := (h.mul ((hC₂ j hj' m t ht).mono (le_max_left C₂ 0))).const_mul W₁⁻¹
    rw [add_zero, abs_of_pos (inv_pos.mpr hW₁)] at h₁
    have he : (fun x ↦ W j m (t, x) * A (n j) m (t, x)) = fun x ↦
        W₁⁻¹ * ((1 + S.bandSumLength α m t) * W j m (t, x) * A (n j) m (t, x)) := by
      funext x
      change _ = W₁⁻¹ * (W₁ * _ * _)
      field_simp
    rw [he]
    exact h₁
  have hsum := VanishCloseBandSumJets.sum hterm
  refine hsum.mono ?_
  have hcard := hA.card_active_le hH (ht.le.trans hexp.le) J₁
  have hc : (s.card : ℝ) * W₁⁻¹ ≤ 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hW₁]
    exact hcard
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

/-- (8.33): the derivatives of the sums over the bands in the position and the rescaled covector are
bounded by `L H^(-1/100)`, up to order fourteen. -/
theorem raw_series : ∃ L > (0 : ℝ), S.VanishCloseBandSumRaw 14 L
    (S.bandSumSeries hA.tendsto hA.strip_pos J₁ W A) := by
  have hα := hA.strip_pos
  have hD := hS.const_pos.le
  obtain ⟨L, hL, hraw⟩ := hW.raw
  obtain ⟨C₂, hC₂⟩ := hU.jets
  have hs := Real.sqrt_pos.mpr (by positivity : 0 < 1 + 3 * D)
  let b := (√(1 + 3 * D))⁻¹
  have hb : 0 < b := inv_pos.mpr hs
  let C₃ := max C₂ 0 * (1 + 2 / b) ^ 14
  have hC₃ : 0 ≤ C₃ := by positivity
  refine ⟨2 * (2 ^ 14 * (L * (C₃ + 1))), by positivity, fun m t ht ↦ ?_⟩
  have hH := S.bandScale_pos m t
  have hexp : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hN := (bandSumLength_inv_lt hα ht).1
  let W₁ := 1 + S.bandSumLength α m t
  have hW₁ : 0 < W₁ := by positivity
  let s := scaledNarrowWindowActive n hA.tendsto hα J₁ (S.bandScale m t)
  have hJ {j : ℕ} (hj : j ∈ s) := (mem_scaledNarrowWindowActive.mp hj).1
  have hex (j : ℕ) : ∃ Q : Raw → ℝ, ContDiff ℝ ∞ Q ∧ (j ∈ s →
      (∀ x, Q (vanishCloseBandSumScale (S.bandScale m t) x) = W₁ * W j m (t, x)) ∧
      ∀ i ≤ 30, ∀ x, ‖iteratedFDeriv ℝ i Q x‖ ≤ L * S.bandScale m t ^ (-(1 / 100 : ℝ))) := by
    by_cases hj : j ∈ s
    · obtain ⟨Q, h₁, h₂, h₃⟩ := hraw j (hJ hj) m t ht
      exact ⟨Q, h₁, fun _ ↦ ⟨h₂, h₃⟩⟩
    · exact ⟨fun _ ↦ 0, contDiff_const, fun h ↦ absurd h hj⟩
  choose Q hQ hQs using hex
  let B (j : ℕ) (x : Raw) : ℝ := A (n j) m (t, x.1, (S.bandScale m t)⁻¹ • WithLp.toLp 2 x.2)
  have hBscale (j : ℕ) (x : Space × Space) :
      B j (vanishCloseBandSumScale (S.bandScale m t) x) = A (n j) m (t, x) := by
    change A (n j) m (t, x.1, (S.bandScale m t)⁻¹ • (S.bandScale m t • x.2)) = _
    rw [inv_smul_smul₀ hH.ne']
  have hBs (j : ℕ) (hj : j ∈ s) : ContDiff ℝ ∞ (B j) :=
    (((hC₂ j (hJ hj) m t ht).raw_jets (y := 0) (ξ := 0) hH hH (by
      have := one_le_japaneseBracket (0 : Space)
      exact le_mul_of_one_le_right hH.le this))).1
  let P (j : ℕ) (x : Raw) : ℝ := W₁⁻¹ * (Q j x * B j x)
  have hPs (j : ℕ) (hj : j ∈ s) : ContDiff ℝ ∞ (P j) := contDiff_const.mul ((hQ j).mul (hBs j hj))
  refine ⟨fun x ↦ ∑ j ∈ s, P j x, ContDiff.sum fun j hj ↦ hPs j hj, fun x ↦ ?_, fun i hi x ↦ ?_⟩
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [P, hBscale, (hQs j hj).1 x]
    field_simp
  have hpow := Real.rpow_nonneg hH.le (-(1 / 100 : ℝ))
  have hterm (j : ℕ) (hj : j ∈ s) : ‖iteratedFDeriv ℝ i (P j) x‖ ≤
      W₁⁻¹ * (2 ^ 14 * (L * S.bandScale m t ^ (-(1 / 100 : ℝ)) * C₃)) := by
    obtain ⟨z, rfl⟩ := exists_scale_eq hH x
    have hd : ContDiff ℝ ∞ (fun x ↦ Q j x * B j x) := (hQ j).mul (hBs j hj)
    have he : iteratedFDeriv ℝ i (P j) (vanishCloseBandSumScale (S.bandScale m t) z) =
        W₁⁻¹ • iteratedFDeriv ℝ i (fun x ↦ Q j x * B j x)
          (vanishCloseBandSumScale (S.bandScale m t) z) :=
      iteratedFDeriv_const_smul_apply' (a := W₁⁻¹) (hd.contDiffAt.of_le (by simp))
    rw [he, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hW₁.le)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hW₁.le)
    by_cases hk : 1 ≤ S.bandSumMagnitude m (t, z)
    · have hbJ : b ≤ S.bandScale m t * J z.2 := by
        rw [bandSumMagnitude_eq_highRoot] at hk
        have h₁ := mul_le_mul_of_nonneg_left (hS.highRoot_le m t z) hH.le
        have h₂ : 1 ≤ √(1 + 3 * D) * (S.bandScale m t * J z.2) := hk.trans (h₁.trans_eq (by ring))
        simp only [b]
        rwa [inv_eq_one_div, div_le_iff₀' hs]
      have h₁ := ((hC₂ j (hJ hj) m t ht).mono (le_max_left C₂ 0)).raw_jets (y := z.1) (ξ := z.2)
        hH hb hbJ
      exact norm_iteratedFDeriv_mul_le_of_bounds (hQ j) (hBs j hj)
        (fun r hr ↦ (hQs j hj).2 r (hr.trans (by norm_num)) _) h₁.2 hi
    · -- the weight vanishes near the point
      have hc : Continuous fun x : Raw ↦
          narrowGapFrequency (S.bandMetric m t) (S.bandScale m t) x.1 x.2 :=
        (contDiff_narrowGapFrequency (N := ∞) hH (fun i j ↦ hS.contDiff_bandMetric m t i j)
          (fun y z ↦ (mul_nonneg hS.elliptic_pos.le (sq_nonneg _)).trans
            (hS.bandMetric_elliptic m t y z))).continuous
      have hlt : narrowGapFrequency (S.bandMetric m t) (S.bandScale m t)
          (vanishCloseBandSumScale (S.bandScale m t) z).1
            (vanishCloseBandSumScale (S.bandScale m t) z).2 < 1 := not_le.mp hk
      have h₀ : (fun x ↦ Q j x * B j x) =ᶠ[𝓝 (vanishCloseBandSumScale (S.bandScale m t) z)]
          fun _ ↦ 0 := by
        filter_upwards [hc.continuousAt.eventually (gt_mem_nhds hlt)] with x' hx'
        obtain ⟨z', rfl⟩ := exists_scale_eq hH x'
        have hz : W j m (t, z') = 0 := by
          by_contra hne
          exact hx'.not_ge (hW.region j (hJ hj) m t ht z' hne).1
        rw [(hQs j hj).1, hz, mul_zero, zero_mul]
      have hz : iteratedFDeriv ℝ i (fun _ : Raw ↦ (0 : ℝ))
          (vanishCloseBandSumScale (S.bandScale m t) z) = 0 := by simp
      rw [(h₀.iteratedFDeriv ℝ i).eq_of_nhds, hz, norm_zero]
      positivity
  rw [iteratedFDeriv_fun_sum_apply fun j hj ↦ (hPs j hj).contDiffAt.of_le (by simp)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  have hcard := hA.card_active_le hH (ht.le.trans hexp) J₁
  have hc : (s.card : ℝ) * W₁⁻¹ ≤ 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hW₁]
    exact hcard
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans ?_
  have h₁ : L * S.bandScale m t ^ (-(1 / 100 : ℝ)) * C₃ ≤
      L * (C₃ + 1) * S.bandScale m t ^ (-(1 / 100 : ℝ)) := by
    have := mul_nonneg hL.le hpow
    linarith only [this]
  calc
    _ ≤ 2 * (2 ^ 14 * (L * (C₃ + 1) * S.bandScale m t ^ (-(1 / 100 : ℝ)))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₁ (by norm_num)) two_pos.le
    _ = _ := by ring

end VanishCloseBandSumCoefficients
end GraphJoinFailureSequence
end NLW
