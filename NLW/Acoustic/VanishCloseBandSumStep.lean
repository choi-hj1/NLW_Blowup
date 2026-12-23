module

public import NLW.Acoustic.VanishCloseBandSumDerivative

import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.VanishCloseBandSumGapSymbol
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The sum of the weights of the bands

Section 8.9, (8.34): for large `N` the sum over the bands `j ≥ J` of the weights `χ₀ (n_j / N) ω_j
(k)` is close to `χ_J⁺ (k) χ₀ (k / N)`, because consecutive centers have ratios tending to one and
the steps telescope. The error is small with `J`.

* `VanishCloseBandSumForms.exists_weight_close`: the sum of the weights.
* `GraphJoinFailureSequence.exists_series_close`: sums over the bands of symbols close to one value.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "PT" => ℝ × Space × Space
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "F₀" => graphJoinBandStep
local notation "φb" => graphJoinBandTopCutoff
local notation "ω" => logBandWeight graphJoinBandStep

/-- The cutoff in `n_j / N` is Lipschitz. -/
theorem exists_bandTopCutoff_lipschitz : ∃ E > (0 : ℝ), ∀ u v, |φb u - φb v| ≤ E * |u - v| := by
  obtain ⟨hs, -, -, -, h₁, h₀, -, -⟩ := graph_join_log_band_cutoff_spec
  have hB : narrowWindowB / 5 ≤ 3 := by norm_num [narrowWindowB]
  have hz (u : ℝ) (hu : 3 ≤ |u|) : deriv φb u = 0 := by
    rcases le_abs.mp hu with h | h
    · exact deriv_eq_zero_of_eq_zero_Ici hs h₀ (hB.trans h)
    · have he : φb =ᶠ[𝓝 u] fun _ ↦ 1 := by
        filter_upwards [gt_mem_nhds (by linarith only [h] : u < 0)] with v hv
        exact h₁ v (hv.le.trans (by norm_num [narrowWindowB]))
      rw [he.deriv_eq, deriv_const]
  obtain ⟨E, hE, hj⟩ := exists_iteratedDeriv_bound (contDiff_infty_iff_deriv.mp hs).2 hz 0
  refine ⟨E, hE, fun u v ↦ ?_⟩
  have h := convex_univ.norm_image_sub_le_of_norm_deriv_le (f := φb) (C := E) (x := v) (y := u)
    (fun x _ ↦ hs.differentiable (by simp) x) (fun x _ ↦ by
      have h := hj 0 le_rfl x
      rwa [iteratedDeriv_zero] at h) (mem_univ v) (mem_univ u)
  exact h

namespace VanishCloseBandSumForms

variable {V : ℝ → ℝ} {n w : ℕ → ℝ} {A : ℕ → ℝ → ℝ → Mat} {a c : ℝ} {J₀ : ℕ} {c' C' : ℝ}
  (hA : VanishCloseBandSumForms V n w A a c J₀ c' C')

include hA

/-- From some band on, consecutive centers have ratios close to one, and the centers are large. -/
theorem exists_ratio_le {η : ℝ} (hη : 0 < η) (R : ℝ) :
    ∃ J₁ ≥ J₀, ∀ j ≥ J₁, n (j + 1) ≤ (1 + η) * n j ∧ R ≤ n j := by
  have h₁ : ∀ᶠ j in atTop, n (j + 1) / n j < 1 + η :=
    hA.center_ratio.eventually (gt_mem_nhds (by linarith only [hη]))
  obtain ⟨J₁, hJ₁⟩ := eventually_atTop.mp ((h₁.and (hA.tendsto.eventually_ge_atTop (max R 1))).and
    (eventually_ge_atTop J₀))
  refine ⟨J₁, (hJ₁ J₁ le_rfl).2, fun j hj ↦ ?_⟩
  obtain ⟨⟨h₂, h₃⟩, -⟩ := hJ₁ j hj
  have hn : 0 < n j := zero_lt_one.trans_le ((le_max_right _ _).trans h₃)
  exact ⟨((div_lt_iff₀ hn).mp h₂).le, (le_max_left _ _).trans h₃⟩

/-- On the band `j` the magnitude is close to the center. -/
theorem abs_sub_center_le {η : ℝ} {j : ℕ} (hj : J₀ ≤ j) (hη : n (j + 1) ≤ (1 + η) * n j) {k : ℝ}
    (hk : ω n w j k ≠ 0) : |k - n j| ≤ η * n j + 1 := by
  obtain ⟨h₁, h₂⟩ := (hA.weight_mem j k).2 hk
  have h₃ := hA.width_le j hj
  have h₄ := hA.width_le (j + 1) (hj.trans (Nat.le_succ j))
  have h₅ : 0 ≤ η * n j := by
    have h := hA.center_strictMono (Nat.lt_succ_self j)
    change n j < n (j + 1) at h
    linarith only [h, hη]
  rw [abs_le]
  constructor <;> linarith only [h₁, h₂, h₃, h₄, h₅, hη]

/-- (8.34): the sum of the weights is close to `χ_J⁺ (k) χ₀ (k / N)` for `J` large and then `N`
large, uniformly in the magnitude. -/
theorem exists_weight_close {ε : ℝ} (hε : 0 < ε) : ∃ J₁ ≥ J₀, ∀ J ≥ J₁, ∃ Λ > (0 : ℝ), ∀ N ≥ Λ,
    ∀ s : Finset ℕ, (∀ j, j ∈ s ↔ J ≤ j ∧ n j ≤ narrowWindowB * N) → ∀ k : ℝ,
      |∑ j ∈ s, φb (n j / N) * ω n w j k - F₀ ((k - n J) / w J) * φb (k / N)| ≤ ε := by
  classical
  obtain ⟨E, hE, hlip⟩ := exists_bandTopCutoff_lipschitz
  obtain ⟨-, -, hφm, -, -, hφ₀, -, -⟩ := graph_join_log_band_cutoff_spec
  obtain ⟨-, hFm, hFl, -, -⟩ := graph_join_band_step_spec
  let η := ε / (2 * E)
  have hη : 0 < η := by positivity
  obtain ⟨J₁, hJ₁, hr⟩ := hA.exists_ratio_le hη 1
  have hB : 0 < narrowWindowB := by norm_num [narrowWindowB]
  refine ⟨J₁, hJ₁, fun J hJ ↦ ⟨max 2 (max (2 * E / ε) (5 / narrowWindowB)),
    zero_lt_two.trans_le (le_max_left _ _), fun N hN s hs k ↦ ?_⟩⟩
  have hN₂ : 2 ≤ N := (le_max_left _ _).trans hN
  have hN₃ : 2 * E / ε ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have hN₄ : 5 / narrowWindowB ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hN₀ : 0 < N := zero_lt_two.trans_le hN₂
  rw [div_le_iff₀ hB] at hN₄
  rw [div_le_iff₀ hε] at hN₃
  have hEN : E * (1 / N) ≤ ε / 2 := by
    rw [mul_one_div, div_le_iff₀ hN₀]
    linarith only [hN₃]
  have hEη : E * η = ε / 2 := by
    simp only [η]
    field_simp
  have hJ₀ {j : ℕ} (hj : J ≤ j) : J₀ ≤ j := (hJ₁.trans hJ).trans hj
  -- one band
  have hterm (j : ℕ) (hj : J ≤ j) (hk : ω n w j k ≠ 0) : |φb (n j / N) - φb (k / N)| ≤ ε := by
    obtain ⟨h₁, h₂⟩ := hr j (hJ.trans hj)
    have h₃ := hA.abs_sub_center_le (hJ₀ hj) h₁ hk
    rcases le_or_gt (n j / N) 1 with h | h
    · refine (hlip _ _).trans ?_
      have h₄ : |n j / N - k / N| ≤ η + 1 / N := by
        rw [← sub_div, abs_div, abs_of_pos hN₀, abs_sub_comm, div_le_iff₀ hN₀]
        rw [div_le_one hN₀] at h
        have h₅ := mul_le_mul_of_nonneg_left h hη.le
        have h₆ : (η + 1 / N) * N = η * N + 1 := by field_simp
        linarith only [h₃, h₅, h₆]
      refine (mul_le_mul_of_nonneg_left h₄ hE.le).trans ?_
      rw [mul_add]
      linarith only [hEN, hEη]
    · rw [one_lt_div hN₀] at h
      have h₄ := ((hA.weight_mem j k).2 hk).1
      have h₅ := hA.width_le j (hJ₀ hj)
      have h₆ : narrowWindowB / 5 ≤ 1 / 2 := by norm_num [narrowWindowB]
      have h₇ : narrowWindowB / 5 ≤ k / N := h₆.trans (by
        rw [div_le_div_iff₀ two_pos hN₀]
        linarith only [h₄, h₅, h, hN₂])
      have h₈ : narrowWindowB / 5 ≤ n j / N := h₆.trans (by
        rw [div_le_div_iff₀ two_pos hN₀]
        linarith only [h, hN₂])
      rw [hφ₀ _ h₇, hφ₀ _ h₈, sub_self, abs_zero]
      exact hε.le
  have hω (j : ℕ) : 0 ≤ ω n w j k := (hA.weight_mem j k).1.1
  have hsum₁ : |∑ j ∈ s, φb (n j / N) * ω n w j k - φb (k / N) * ∑ j ∈ s, ω n w j k| ≤ ε := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ j ∈ s, |φb (n j / N) * ω n w j k - φb (k / N) * ω n w j k| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ s, ε * ω n w j k := Finset.sum_le_sum fun j hj ↦ by
          by_cases hk : ω n w j k = 0
          · rw [hk]
            simp
          · rw [← sub_mul, abs_mul, abs_of_nonneg (hω j)]
            exact mul_le_mul_of_nonneg_right (hterm j ((hs j).mp hj).1 hk) (hω j)
      _ = ε * ∑ j ∈ s, ω n w j k := (Finset.mul_sum _ _ _).symm
      _ ≤ ε := mul_le_of_le_one_right hε.le (hA.sum_weight_le s k)
  -- the steps telescope
  have hsum₂ : φb (k / N) * ∑ j ∈ s, ω n w j k = F₀ ((k - n J) / w J) * φb (k / N) := by
    by_cases hφ : φb (k / N) = 0
    · rw [hφ, zero_mul, mul_zero]
    have hkN : k < narrowWindowB / 5 * N := by
      rw [← div_lt_iff₀ hN₀]
      exact lt_of_not_ge fun h ↦ hφ (hφ₀ _ h)
    obtain ⟨M, hM, hJM⟩ := ((hA.tendsto.eventually_gt_atTop (k + 1)).and (eventually_ge_atTop J)).exists
    have hFM : F₀ ((k - n M) / w M) = 0 := hFl _ ((div_le_iff₀ (hA.width_pos M)).mpr (by
      have := hA.width_le M (hJ₀ hJM)
      linarith only [hM, this]))
    have htel : ∑ j ∈ Finset.Ico J M, ω n w j k = F₀ ((k - n J) / w J) := by
      have h := Finset.sum_Ico_sub (fun j ↦ -F₀ ((k - n j) / w j)) hJM
      have h' : ∑ j ∈ Finset.Ico J M, ω n w j k =
          ∑ j ∈ Finset.Ico J M, (-F₀ ((k - n (j + 1)) / w (j + 1)) - -F₀ ((k - n j) / w j)) :=
        Finset.sum_congr rfl fun j _ ↦ by
          rw [logBandWeight]
          ring
      rw [h', h, hFM]
      ring
    have heq : ∑ j ∈ s, ω n w j k = ∑ j ∈ Finset.Ico J M, ω n w j k := by
      rw [← Finset.sum_filter_ne_zero s, ← Finset.sum_filter_ne_zero (Finset.Ico J M)]
      refine Finset.sum_congr (Finset.ext fun j ↦ ?_) fun _ _ ↦ rfl
      rw [Finset.mem_filter, Finset.mem_filter, hs, Finset.mem_Ico]
      refine ⟨fun h ↦ ⟨⟨h.1.1, ?_⟩, h.2⟩, fun h ↦ ⟨⟨h.1.1, ?_⟩, h.2⟩⟩
      · by_contra! hj
        have h₁ := ((hA.weight_mem j k).2 h.2).1
        have h₂ := hA.width_le j (hJ₀ h.1.1)
        have h₃ := hA.center_strictMono.monotone hj
        linarith only [h₁, h₂, h₃, hM]
      · have h₁ := ((hA.weight_mem j k).2 h.2).1
        have h₂ := hA.width_le j (hJ₀ h.1.1)
        linarith only [h₁, h₂, hkN, hN₄]
    rw [heq, htel, mul_comm]
  rwa [hsum₂] at hsum₁

end VanishCloseBandSumForms

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  {S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g}
  {V : ℝ → ℝ} {n w : ℕ → ℝ} {A₀ : ℕ → ℝ → ℝ → Mat} {α c : ℝ} {J₀ : ℕ} {c' C' : ℝ}
  (hA : VanishCloseBandSumForms V n w A₀ α c J₀ c' C')

include hA

/-- (8.34): if the symbols on the bands are close to one value `r` where the weights do not vanish,
their sum over the bands is close to `χ_J⁺ (k) χ₀ (k / N) r`. -/
theorem exists_series_close {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C) : ∃ J₁ ≥ J₀, ∀ J ≥ J₁, ∃ Λ > (0 : ℝ),
    ∀ (A : ℝ → ℕ → PT → ℝ) (m : ℕ) (t : ℝ) (x : Space × Space) (r : ℝ),
      S.bandScale m t < Real.exp (-1) → Λ ≤ S.bandSumLength α m t → |r| ≤ C →
      (∀ j ≥ J, S.bandSumWeight n α φb 0 (ω n w) j m (t, x) ≠ 0 → |A (n j) m (t, x) - r| ≤ ε) →
        |S.bandSumSeries hA.tendsto hA.strip_pos J (S.bandSumWeight n α φb 0 (ω n w)) A m (t, x) -
          F₀ ((S.bandSumMagnitude m (t, x) - n J) / w J) *
            φb (S.bandSumMagnitude m (t, x) / S.bandSumLength α m t) * r| ≤ 2 * ε := by
  obtain ⟨J₁, hJ₁, h⟩ := hA.exists_weight_close (div_pos hε hC)
  refine ⟨J₁, hJ₁, fun J hJ ↦ ?_⟩
  obtain ⟨Λ, hΛ, hs⟩ := h J hJ
  refine ⟨Λ, hΛ, fun A m t x r ht hN hr hAr ↦ ?_⟩
  let k := S.bandSumMagnitude m (t, x)
  let N := S.bandSumLength α m t
  let s := scaledNarrowWindowActive n hA.tendsto hA.strip_pos J (S.bandScale m t)
  have hN₀ : 0 < N := (bandSumLength_inv_lt hA.strip_pos ht).1
  have h₁ := hs N hN s (fun j ↦ mem_scaledNarrowWindowActive) k
  have hφ (j : ℕ) : |φb (n j / N)| ≤ 1 :=
    vanishCloseBandSumTop_band.bound _ (div_nonneg (hA.center_nonneg j) hN₀.le)
  have hω (j : ℕ) : 0 ≤ ω n w j k := (hA.weight_mem j k).1.1
  have he : S.bandSumSeries hA.tendsto hA.strip_pos J (S.bandSumWeight n α φb 0 (ω n w)) A m (t, x) =
      ∑ j ∈ s, φb (n j / N) * ω n w j k * A (n j) m (t, x) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change φb (n j / N) * N⁻¹ ^ 0 * ω n w j k * _ = _
    rw [pow_zero, mul_one]
  have h₂ : |∑ j ∈ s, φb (n j / N) * ω n w j k * A (n j) m (t, x) -
      (∑ j ∈ s, φb (n j / N) * ω n w j k) * r| ≤ ε := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    calc _ ≤ ∑ j ∈ s, |φb (n j / N) * ω n w j k * A (n j) m (t, x) - φb (n j / N) * ω n w j k * r| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ s, ε * ω n w j k := Finset.sum_le_sum fun j hj ↦ by
          by_cases hk : φb (n j / N) * ω n w j k = 0
          · rw [hk]
            simpa using mul_nonneg hε.le (hω j)
          · have h₃ := hAr j (mem_scaledNarrowWindowActive.mp hj).1 (by
              change φb (n j / N) * N⁻¹ ^ 0 * ω n w j k ≠ 0
              rwa [pow_zero, mul_one])
            rw [← mul_sub, abs_mul, abs_mul, abs_of_nonneg (hω j)]
            have h₄ : |φb (n j / N)| * ω n w j k ≤ ω n w j k :=
              mul_le_of_le_one_left (hω j) (hφ j)
            exact (mul_le_mul h₄ h₃ (abs_nonneg _) (hω j)).trans_eq (mul_comm _ _)
      _ = ε * ∑ j ∈ s, ω n w j k := (Finset.mul_sum _ _ _).symm
      _ ≤ ε := mul_le_of_le_one_right hε.le (hA.sum_weight_le s k)
  have h₃ : |(∑ j ∈ s, φb (n j / N) * ω n w j k) * r - F₀ ((k - n J) / w J) * φb (k / N) * r| ≤ ε := by
    rw [← sub_mul, abs_mul]
    refine (mul_le_mul h₁ hr (abs_nonneg _) (div_pos hε hC).le).trans_eq ?_
    field_simp
  rw [he]
  have h₄ := abs_sub_le (∑ j ∈ s, φb (n j / N) * ω n w j k * A (n j) m (t, x))
    ((∑ j ∈ s, φb (n j / N) * ω n w j k) * r) (F₀ ((k - n J) / w J) * φb (k / N) * r)
  linarith only [h₂, h₃, h₄]

end GraphJoinFailureSequence
end NLW
