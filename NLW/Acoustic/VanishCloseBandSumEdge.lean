module

public import NLW.Acoustic.VanishCloseBandSumCurrent
public import NLW.Acoustic.VanishCloseBandSumLocal

import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.VanishCloseBandSumGapSymbol
import all NLW.Acoustic.VanishCloseBandSumRows
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The transition terms are killed by the simultaneous test

Section 8.9, (8.32): the derivatives of the steps `χ_j⁺` live on the gaps, and are at most `C_p
w_j⁻² ≤ C_p w_j⁻⁴` after multiplication by the magnitude, because `n_j w_j ≤ C_p`. Hence the
transition terms are at most a multiple of the simultaneous test, and their pairing with the current
of the state tends to zero.

* `exists_vanishCloseBandSumProfile`: the cutoffs of the simultaneous test.
* `VanishCloseBandSumForms.edge_le`: the size of the transition weights.
* `VanishCloseBandSumCoefficients.tendsto_edge`: the limit.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "PT" => ℝ × Space × Space
local notation "RayR" => ResolvedRayPhase Space
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "Pair" => vanishCloseBandSumPairing
local notation "F₀" => graphJoinBandStep

/-- Cutoffs for the simultaneous test which are one on the gaps `|k - n_j| ≤ 2 w_j` with
`n_j ≤ b_* N / 2`, and one for positions in a ball. -/
theorem exists_vanishCloseBandSumProfile {R : ℝ} (hR : 0 < R) {K : Set Space}
    (hK : closedBall (0 : Space) (R + 1) ⊆ K) :
    ∃ (Φ cut : ℝ → ℝ) (η : Space → ℝ), VanishCloseBandSumProfile K Φ cut η ∧
      (∀ u ≤ narrowWindowB / 2, Φ u = 1) ∧ (∀ u, |u| ≤ 2 → cut u = 1) ∧
        ∀ y ∈ closedBall (0 : Space) R, η y = 1 := by
  obtain ⟨-, hn, -, hm, -, -, h₁, h₀⟩ := graph_join_log_band_cutoff_spec
  obtain ⟨hη, hηc, hηs, hηb, hη₁⟩ := graph_source_cutoff_spec hR (lt_add_one R)
  let cut (u : ℝ) : ℝ := 1 - Real.smoothTransition ((u ^ 2 - 4) / 5)
  refine ⟨graphJoinNarrowTopCutoff, cut, graphSourceCutoff hR (lt_add_one R),
    ⟨hn, h₀, hm, contDiff_const.sub (Real.smoothTransition.contDiff.comp
      (((contDiff_id.pow 2).sub contDiff_const).div_const _)), fun u hu ↦ ?_, fun u ↦
        sub_nonneg.mpr (Real.smoothTransition.le_one _), hη, hηc, fun y hy ↦ ?_,
          fun y ↦ (hηb y).1⟩, h₁, fun u hu ↦ ?_, hη₁⟩
  · have h : (9 : ℝ) ≤ u ^ 2 := by
      rw [← sq_abs]
      nlinarith only [hu, abs_nonneg u]
    simp only [cut]
    rw [Real.smoothTransition.one_of_one_le (by linarith only [h]), sub_self]
  · exact image_eq_zero_of_notMem_tsupport fun h ↦ hy (hK (ball_subset_closedBall (hηs h)))
  · have h : u ^ 2 ≤ 4 := by
      rw [← sq_abs]
      nlinarith only [hu, abs_nonneg u]
    simp only [cut]
    rw [Real.smoothTransition.zero_of_nonpos (by linarith only [h]), sub_zero]

namespace VanishCloseBandSumForms

variable {V : ℝ → ℝ} {n w : ℕ → ℝ} {A : ℕ → ℝ → ℝ → Mat} {a c : ℝ} {J₀ : ℕ} {c' C' : ℝ}
  (hA : VanishCloseBandSumForms V n w A a c J₀ c' C')

include hA

/-- (8.32): the transition weight of the band `j` is at most a multiple of `w⁻⁴` at the two gaps of
the band, where the magnitude is within one width of the center. -/
theorem edge_le : ∃ M ≥ (0 : ℝ), ∀ j ≥ J₀, ∀ k, |vanishCloseBandSumEdge n w j k| ≤
    M * ((if |k - n j| < w j then (w j)⁻¹ ^ 4 else 0) +
      if |k - n (j + 1)| < w (j + 1) then (w (j + 1))⁻¹ ^ 4 else 0) := by
  classical
  have hs : ContDiff ℝ ∞ (deriv F₀) := (contDiff_infty_iff_deriv.mp graph_join_band_step_spec.1).2
  obtain ⟨E, hE, hj⟩ := exists_iteratedDeriv_bound hs
    (fun u hu ↦ step_deriv_zero ((by norm_num : (1 : ℝ) ≤ 3).trans hu)) 0
  have hEb (u : ℝ) : |deriv F₀ u| ≤ E := by
    have h := hj 0 le_rfl u
    rwa [iteratedDeriv_zero, Real.norm_eq_abs] at h
  have hC := hA.bound_pos
  -- one gap
  have one (i : ℕ) (hi : i ≥ J₀) (k : ℝ) :
      |n i / w i * deriv F₀ ((k - n i) / w i) + (k - n i) / w i * deriv F₀ ((k - n i) / w i)| ≤
        (C' + 1) * E * if |k - n i| < w i then (w i)⁻¹ ^ 4 else 0 := by
    have hw := hA.width_pos i
    have hw₁ := hA.width_le i hi
    by_cases h : |k - n i| < w i
    · rw [ite_eq_left h, ← add_mul, abs_mul]
      have hinv : 1 ≤ (w i)⁻¹ := (one_le_inv₀ hw).mpr hw₁
      have h₁ : |n i / w i + (k - n i) / w i| ≤ (C' + 1) * (w i)⁻¹ ^ 4 := by
        have h₂ : |(k - n i) / w i| ≤ 1 := by
          rw [abs_div, abs_of_pos hw, div_le_one hw]
          exact h.le
        have h₃ : |n i / w i| ≤ C' * (w i)⁻¹ ^ 2 := by
          rw [abs_of_nonneg (div_nonneg (hA.center_nonneg i) hw.le), inv_pow, ← div_eq_mul_inv,
            div_le_div_iff₀ hw (pow_pos hw 2)]
          have h₄ := mul_le_mul_of_nonneg_right (hA.width_center i) hw.le
          linarith only [h₄]
        have h₅ : (w i)⁻¹ ^ 2 ≤ (w i)⁻¹ ^ 4 := pow_le_pow_right₀ hinv (by norm_num)
        have h₆ : 1 ≤ (w i)⁻¹ ^ 4 := one_le_pow₀ hinv
        have h₇ := mul_le_mul_of_nonneg_left h₅ hC.le
        refine (abs_add_le _ _).trans ((add_le_add h₃ h₂).trans ?_)
        linarith only [h₇, h₆]
      refine (mul_le_mul h₁ (hEb _) (abs_nonneg _) (by positivity)).trans_eq (by ring)
    · have hz : deriv F₀ ((k - n i) / w i) = 0 := step_deriv_zero (by
        rw [abs_div, abs_of_pos hw, le_div_iff₀ hw, one_mul]
        exact not_lt.mp h)
      rw [ite_eq_right h, hz]
      simp
  refine ⟨(C' + 1) * E, by positivity, fun j hj k ↦ ?_⟩
  have he : vanishCloseBandSumEdge n w j k =
      (n j / w j * deriv F₀ ((k - n j) / w j) + (k - n j) / w j * deriv F₀ ((k - n j) / w j)) -
        (n (j + 1) / w (j + 1) * deriv F₀ ((k - n (j + 1)) / w (j + 1)) +
          (k - n (j + 1)) / w (j + 1) * deriv F₀ ((k - n (j + 1)) / w (j + 1))) := by
    simp only [vanishCloseBandSumEdge, vanishCloseStepPair]
    ring
  rw [he, mul_add]
  exact (abs_sub _ _).trans (add_le_add (one j hj k) (one (j + 1) (hj.trans (Nat.le_succ j)) k))

end VanishCloseBandSumForms

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  {S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g}

/-- The cutoff `φ` of the band sums. -/
theorem vanishCloseBandSumTop_band : VanishCloseBandSumTop graphJoinBandTopCutoff 1 := by
  obtain ⟨hs, -, hm, -, -, h₀, -, -⟩ := graph_join_log_band_cutoff_spec
  exact ⟨hs, h₀, fun u _ ↦ by
    rw [abs_of_nonneg (hm u).1]
    exact (hm u).2⟩

/-- The tests on the bands vanish for positions outside the ball of `f`. -/
theorem bandSumLocal_eq_zero {f : RayR → ℝ} {R₁ : ℝ}
    (hfy : ∀ q : RayR, q.2.1 ∉ closedBall (0 : Space) R₁ → f q = 0) (N : ℕ → ℝ) (ν : ℝ) (m : ℕ)
    (t : ℝ) {y : Space} (ξ : Space) (hy : y ∉ closedBall (0 : Space) R₁) :
    S.bandSumLocal f N ν m (t, y, ξ) = 0 := by
  unfold bandSumLocal vanishCloseHighProduct
  exact mul_eq_zero_of_right _ (hfy _ hy)

theorem bandSumRateSymbol_eq_zero {f : RayR → ℝ} {R₁ : ℝ}
    (hfy : ∀ q : RayR, q.2.1 ∉ closedBall (0 : Space) R₁ → f q = 0) (N : ℕ → ℝ) (ν : ℝ) (m : ℕ)
    (t : ℝ) {y : Space} (ξ : Space) (hy : y ∉ closedBall (0 : Space) R₁) :
    S.bandSumRateSymbol f N ν m (t, y, ξ) = 0 := by
  rw [bandSumRateSymbol, bandSumLocal_eq_zero hfy N ν m t ξ hy, mul_zero]

namespace VanishCloseBandSumCoefficients

variable {K : Set Space} {D κ K₀ : ℝ} (hS : S.VanishCloseBandSumCoefficients K D κ K₀)
  {V : ℝ → ℝ} {n w : ℕ → ℝ} {A₀ : ℕ → ℝ → ℝ → Mat} {α c : ℝ} {J₀ : ℕ} {c' C' : ℝ}
  (hA : VanishCloseBandSumForms V n w A₀ α c J₀ c' C') {J : ℕ} (hJ : J₀ ≤ J)
  (hratio : ∀ j ≥ J, n (j + 1) ≤ 2 * n j)

include hS hA hJ hratio

/-- The weights on the gaps are admissible, as a sum of two pairs. -/
theorem weights_edge {Φ : ℝ → ℝ} {CΦ : ℝ} (hΦ : VanishCloseBandSumTop Φ CΦ) :
    S.VanishCloseBandSumWeights n α J (S.bandSumWeight n α Φ 0 (vanishCloseBandSumEdge n w)) := by
  obtain ⟨E₁, h₁⟩ := hA.pair_edge
  obtain ⟨E₂, h₂⟩ := hA.pair_edge'
  let W₁ := S.bandSumWeight n α Φ 0 (vanishCloseStepPair n w (fun j ↦ n j / w j)
    (fun j ↦ n (j + 1) / w (j + 1)) (deriv F₀))
  let W₂ := S.bandSumWeight n α Φ 0 (vanishCloseStepPair n w (fun _ ↦ 1) (fun _ ↦ 1)
    (fun u ↦ u * deriv F₀ u))
  have w₁ : S.VanishCloseBandSumWeights n α J W₁ :=
    hS.weights_of_pair hA hJ hratio hΦ 0 (h₁.mono hJ)
  have w₂ : S.VanishCloseBandSumWeights n α J W₂ :=
    hS.weights_of_pair hA hJ hratio hΦ 0 (h₂.mono hJ)
  have he (j m : ℕ) (p : PT) : S.bandSumWeight n α Φ 0 (vanishCloseBandSumEdge n w) j m p =
      W₁ j m p + W₂ j m p := by
    simp only [W₁, W₂, bandSumWeight, vanishCloseBandSumEdge]
    ring
  obtain ⟨R₁, hR₁, r₁⟩ := w₁.raw
  obtain ⟨R₂, hR₂, r₂⟩ := w₂.raw
  refine ⟨⟨R₁ + R₂, by positivity, fun j hj m t ht ↦ ?_⟩, fun j hj m t ht x ↦ ?_,
    fun j hj m t ht x hx ↦ ?_, fun j hj m t ht x hx ↦ ?_⟩
  · obtain ⟨Q₁, q₁, v₁, b₁⟩ := r₁ j hj m t ht
    obtain ⟨Q₂, q₂, v₂, b₂⟩ := r₂ j hj m t ht
    refine ⟨fun x ↦ Q₁ x + Q₂ x, q₁.add q₂, fun x ↦ ?_, fun i hi x ↦ ?_⟩
    · change Q₁ _ + Q₂ _ = (1 + S.bandSumLength α m t) *
        S.bandSumWeight n α Φ 0 (vanishCloseBandSumEdge n w) j m (t, x)
      rw [v₁, v₂, he]
      ring
    · rw [fun_iteratedFDeriv_add_apply (q₁.contDiffAt.of_le (by simp))
        (q₂.contDiffAt.of_le (by simp)), add_mul]
      exact (norm_add_le _ _).trans (add_le_add (b₁ i hi x) (b₂ i hi x))
  · exact ((w₁.smooth j hj m t ht x).add (w₂.smooth j hj m t ht x)).congr_of_eventuallyEq
      (.of_forall fun p ↦ he j m p)
  · rw [he] at hx
    by_cases h : W₁ j m (t, x) = 0
    · exact w₂.region j hj m t ht x fun h' ↦ hx (by rw [h, h', add_zero])
    · exact w₁.region j hj m t ht x h
  · rw [he, w₁.top j hj m t ht x hx, w₂.top j hj m t ht x hx, add_zero]

variable {f : RayR → ℝ} {R₁ : ℝ} (hR₁ : 0 < R₁)
  (hfy : ∀ q : RayR, q.2.1 ∉ closedBall (0 : Space) R₁ → f q = 0) {N : ℕ → ℝ}
  (hU : S.VanishCloseBandSumUniform n J (S.bandSumRateSymbol f N))
  {θ₀ : ℕ → ℝ} (hθ : ∀ m t, S.rapidPotential (S.σ m) t = V (S.bandSumAngle θ₀ m t))

include hfy hU

omit hS in
/-- The transition terms are at most a multiple of the sum over the gaps with the weights `w_j⁻⁴`. -/
theorem edge_dominated {K' : Set Space} {Φ cut : ℝ → ℝ} {η : Space → ℝ}
    (hP : VanishCloseBandSumProfile K' Φ cut η) (hΦ₁ : ∀ u ≤ narrowWindowB / 2, Φ u = 1)
    (hcut₁ : ∀ u, |u| ≤ 2 → cut u = 1) (hη₁ : ∀ y ∈ closedBall (0 : Space) R₁, η y = 1)
    (θ₀ : ℕ → ℝ) : ∃ M ≥ (0 : ℝ), ∀ m t, S.bandScale m t < Real.exp (-1) → ∀ x,
      |S.bandSumSeries hA.tendsto hA.strip_pos J (S.bandSumWeight n α graphJoinBandTopCutoff 0
        (vanishCloseBandSumEdge n w)) (S.bandSumRateSymbol f N) m (t, x)| ≤
      M * S.bandSumGap hA.tendsto hA.strip_pos J₀ w Φ 0 4 cut (fun _ _ _ ↦ 1) θ₀
        (fun _ _ p ↦ η p.2.1) m (t, x) := by
  classical
  let W := S.bandSumWeight n α graphJoinBandTopCutoff 0 (vanishCloseBandSumEdge n w)
  have hloc {ν : ℝ} {m : ℕ} {t : ℝ} {y ξ : Space} (hy : y ∉ closedBall (0 : Space) R₁) :
      S.bandSumRateSymbol f N ν m (t, y, ξ) = 0 := bandSumRateSymbol_eq_zero hfy N ν m t ξ hy
  obtain ⟨M₀, hM₀, hedge⟩ := hA.edge_le
  obtain ⟨C, hC⟩ := hU.jets
  have hC₀ : 0 ≤ max C 0 := le_max_right _ _
  refine ⟨2 * (max C 0 * M₀), by positivity, fun m t ht x ↦ ?_⟩
  have hα := hA.strip_pos
  have hH := S.bandScale_pos m t
  have hNt := (bandSumLength_inv_lt hα ht).1
  let N₁ := S.bandSumLength α m t
  let k := S.bandSumMagnitude m (t, x)
  let s := scaledNarrowWindowActive n hA.tendsto hα J (S.bandScale m t)
  let s₀ := scaledNarrowWindowActive n hA.tendsto hα J₀ (S.bandScale m t)
  let G (i : ℕ) : ℝ := Φ (n i / N₁) * N₁⁻¹ ^ 0 / w i ^ 4 * (cut ((k - n i) / w i) * (η x.1 * 1))
  have hG₀ (i : ℕ) : 0 ≤ G i := by
    have hw := hA.width_pos i
    refine mul_nonneg (div_nonneg ?_ (pow_pos hw 4).le)
      (mul_nonneg (hP.cut_nonneg _) (mul_nonneg (hP.position_nonneg _) zero_le_one))
    rw [pow_zero, mul_one]
    exact (hP.weight_mem _).1
  -- one band
  have hterm (j : ℕ) (hj : j ∈ s) : |W j m (t, x) * S.bandSumRateSymbol f N (n j) m (t, x)| ≤
      max C 0 * M₀ * (G j + if j + 1 ∈ s₀ then G (j + 1) else 0) := by
    have hj' := (mem_scaledNarrowWindowActive.mp hj).1
    have hrhs : 0 ≤ G j + if j + 1 ∈ s₀ then G (j + 1) else 0 := by
      split_ifs
      · exact add_nonneg (hG₀ j) (hG₀ (j + 1))
      · exact add_nonneg (hG₀ j) le_rfl
    by_cases hy : x.1 ∈ closedBall (0 : Space) R₁
    swap
    · rw [show S.bandSumRateSymbol f N (n j) m (t, x) = 0 from hloc hy, mul_zero, abs_zero]
      positivity
    by_cases hφ : graphJoinBandTopCutoff (n j / N₁) = 0
    · have hz : W j m (t, x) = 0 := by
        change graphJoinBandTopCutoff (n j / N₁) * _ * _ = 0
        rw [hφ, zero_mul, zero_mul]
      rw [hz, zero_mul, abs_zero]
      positivity
    have hlt : n j < narrowWindowB / 5 * N₁ := by
      rw [← div_lt_iff₀ hNt]
      exact lt_of_not_ge fun h ↦ hφ (vanishCloseBandSumTop_band.zero _ h)
    have hb : 0 ≤ narrowWindowB * N₁ := mul_nonneg (by norm_num [narrowWindowB]) hNt.le
    have hlt' := hratio j hj'
    have hmem : j + 1 ∈ s₀ := mem_scaledNarrowWindowActive.mpr
      ⟨(hJ.trans hj').trans (Nat.le_succ j), by
        change n (j + 1) ≤ narrowWindowB * N₁
        linarith only [hlt, hlt', hb]⟩
    rw [ite_eq_left hmem]
    have hgap (i : ℕ) (hi : n i ≤ narrowWindowB / 2 * N₁) :
        (if |k - n i| < w i then (w i)⁻¹ ^ 4 else 0) ≤ G i := by
      split_ifs with h
      · have hw := hA.width_pos i
        have h₁ : Φ (n i / N₁) = 1 := hΦ₁ _ ((div_le_iff₀ hNt).mpr hi)
        have h₂ : cut ((k - n i) / w i) = 1 := hcut₁ _ (by
          rw [abs_div, abs_of_pos hw, div_le_iff₀ hw]
          linarith only [h, hw])
        simp only [G]
        rw [h₁, h₂, hη₁ x.1 hy, pow_zero, inv_pow]
        simp
      · exact hG₀ i
    have hA₁ : |S.bandSumRateSymbol f N (n j) m (t, x)| ≤ max C 0 := by
      have h := (hC j hj' m t ht).abs_le x.1 x.2
      rw [Real.rpow_zero, mul_one] at h
      exact h.trans (le_max_left _ _)
    have hW₁ : |W j m (t, x)| ≤ M₀ * (G j + G (j + 1)) := by
      have h₁ : W j m (t, x) = graphJoinBandTopCutoff (n j / N₁) * vanishCloseBandSumEdge n w j k := by
        change graphJoinBandTopCutoff (n j / N₁) * N₁⁻¹ ^ 0 * _ = _
        rw [pow_zero, mul_one]
      rw [h₁, abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (vanishCloseBandSumTop_band.bound _
        (div_nonneg (hA.center_nonneg j) hNt.le))).trans ((hedge j (hJ.trans hj') k).trans ?_)
      exact mul_le_mul_of_nonneg_left (add_le_add (hgap j (by linarith only [hlt, hb]))
        (hgap (j + 1) (by linarith only [hlt, hlt', hb]))) hM₀
    rw [abs_mul, mul_comm]
    refine (mul_le_mul hA₁ hW₁ (abs_nonneg _) hC₀).trans_eq (by ring)
  have hs₀ : s ⊆ s₀ := fun j hj ↦ by
    obtain ⟨h₁, h₂⟩ := mem_scaledNarrowWindowActive.mp hj
    exact mem_scaledNarrowWindowActive.mpr ⟨hJ.trans h₁, h₂⟩
  have hsum₁ : ∑ j ∈ s, G j ≤ ∑ i ∈ s₀, G i :=
    Finset.sum_le_sum_of_subset_of_nonneg hs₀ fun i _ _ ↦ hG₀ i
  have hsum₂ : (∑ j ∈ s, if j + 1 ∈ s₀ then G (j + 1) else 0) ≤ ∑ i ∈ s₀, G i := by
    rw [← Finset.sum_filter]
    have h := Finset.sum_image (s := s.filter fun j ↦ j + 1 ∈ s₀) (f := G) (g := fun j ↦ j + 1)
      (fun a _ b _ hab ↦ Nat.succ_injective hab)
    rw [← h]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi ↦ ?_) fun i _ _ ↦ hG₀ i
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact (Finset.mem_filter.mp hj).2
  have hgapsum : S.bandSumGap hA.tendsto hA.strip_pos J₀ w Φ 0 4 cut (fun _ _ _ ↦ 1) θ₀
      (fun _ _ p ↦ η p.2.1) m (t, x) = ∑ i ∈ s₀, G i := rfl
  rw [hgapsum]
  calc
    _ ≤ ∑ j ∈ s, |W j m (t, x) * S.bandSumRateSymbol f N (n j) m (t, x)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ s, max C 0 * M₀ * (G j + if j + 1 ∈ s₀ then G (j + 1) else 0) :=
      Finset.sum_le_sum hterm
    _ = max C 0 * M₀ * (∑ j ∈ s, G j + ∑ j ∈ s, if j + 1 ∈ s₀ then G (j + 1) else 0) := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ max C 0 * M₀ * (∑ i ∈ s₀, G i + ∑ i ∈ s₀, G i) :=
      mul_le_mul_of_nonneg_left (add_le_add hsum₁ hsum₂) (by positivity)
    _ = _ := by ring

include hR₁ hθ

/-- Section 8.9, (8.32): the transition terms of the derivative of the band sum have a pairing with
the current of the state which tends to zero. -/
theorem tendsto_edge {χ : ℕ → ℝ → ℝ} {ζ : Space → ℝ} {ρ : ℕ → ℝ}
    (hχ : S.VanishCloseBandSumCutoffs χ ζ ρ) (hfull : S.VanishCloseBandSumFull α χ ζ ρ) :
    Tendsto (fun m ↦ (Pair (S.bandSumCut χ ζ ρ (S.bandSumSeries hA.tendsto hA.strip_pos J
      (S.bandSumWeight n α graphJoinBandTopCutoff 0 (vanishCloseBandSumEdge n w))
        (S.bandSumRateSymbol f N)) m) (S.bandSumState m 0) (S.bandSumState m 1)).im) atTop (𝓝 0) := by
  let K' := K ∪ closedBall (0 : Space) (R₁ + 1)
  have hS' := hS.mono (hS.isCompact.union (isCompact_closedBall (0 : Space) (R₁ + 1)))
    subset_union_left
  obtain ⟨Φ, cut, η, hP, hΦ₁, hcut₁, hη₁⟩ := exists_vanishCloseBandSumProfile hR₁
    (K := K') subset_union_right
  have hW := hS.weights_edge hA hJ hratio vanishCloseBandSumTop_band
  let e := S.bandSumSeries hA.tendsto hA.strip_pos J
    (S.bandSumWeight n α graphJoinBandTopCutoff 0 (vanishCloseBandSumEdge n w))
      (S.bandSumRateSymbol f N)
  have heK (m : ℕ) (t : ℝ) (y ξ : Space) (hy : y ∉ K') : e m (t, y, ξ) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      exact mul_eq_zero_of_right _ (bandSumRateSymbol_eq_zero hfy N (n j) m t ξ fun h ↦
        hy (Or.inr (closedBall_subset_closedBall (by linarith only) h)))
  obtain ⟨L, hL, hraw⟩ := hS.raw_series hA hW hU
  have hreg : S.VanishCloseBandSumRegular (1 / 50) e := hS.regular_series hA hW hU
  have hraw' : S.VanishCloseBandSumRaw 10 L e := fun m t ht ↦ by
    obtain ⟨Q, h₁, h₂, h₃⟩ := hraw m t ht
    exact ⟨Q, h₁, h₂, fun i hi x ↦ h₃ i (hi.trans (by norm_num)) x⟩
  obtain ⟨M, hM, hdom⟩ := edge_dominated (S := S) hA hJ hratio hfy hU hP hΦ₁ hcut₁ hη₁ θ₀
  exact hS'.tendsto_dominated hA hθ hP hχ hfull (e := e) hreg heK hL.le hraw' hM hdom

end VanishCloseBandSumCoefficients
end GraphJoinFailureSequence
end NLW
