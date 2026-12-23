module

public import NLW.Acoustic.OuterPhaseSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The difference of two profiles with nearly equal waves

Theorem 2. On the transition the inward waves are replaced by the outgoing ones. If two profiles are
described by the same number of waves, whose radial frequencies and amplitudes differ by at most `τ`
and whose other frequencies agree, then the difference of the profiles has a description without
waves.
-/

public section

noncomputable section

open Filter Set
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

local notation "Profile" => ℝ × ℝ × Space

variable {ι α : Type*} {J ε η η' g₁ g₂ g₁' g₂' κ K τ : ℝ} {s : Finset ι} {w w' : ι → OuterPhaseWave}
  {G E : Profile → ℝ} {n : UnitSphere}

private theorem sum_sub_le {f f' : ι → ℝ} {b : ℝ} (h : ∀ i ∈ s, |f i - f' i| ≤ b) :
    |∑ i ∈ s, f i - ∑ i ∈ s, f' i| ≤ s.card * b := by
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h).trans_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul]

/-- The closeness of two waves: the frequencies of the first and of the second wave are bounded by
`K`, the phases differ by `μ r` with `|μ| ≤ τ`, the second amplitude of the second wave is at most
`K`, and the amplitudes differ by at most `τ`. -/
structure OuterPhaseWaveClose (K τ : ℝ) (w w' : OuterPhaseWave) : Prop where
  phase : ∀ (t r : ℝ) (v : Space), |w.phase t r v| ≤ K * (|t| + |r| + ‖v‖)
  phase' : ∀ (t r : ℝ) (v : Space), |w'.phase t r v| ≤ K * (|t| + |r| + ‖v‖)
  shift : ∃ μ : ℝ, |μ| ≤ τ ∧ ∀ (t r : ℝ) (v : Space), w.phase t r v = w'.phase t r v + μ * r
  second : |w'.second| ≤ K
  first_sub : |w.first - w'.first| ≤ τ
  second_sub : |w.second - w'.second| ≤ τ

private theorem close_first {w w' : OuterPhaseWave} (h : OuterPhaseWaveClose K τ w w') (hK : 1 ≤ K)
    (hτ : 0 ≤ τ) (t : ℝ) (v : Space) :
    |w.first * w.phase t 0 v - w'.first * w'.phase t 0 v| ≤ 3 * K ^ 2 * τ * (|t| + ‖v‖) := by
  obtain ⟨μ, -, hμ⟩ := h.shift
  have h₁ : w.phase t 0 v = w'.phase t 0 v := by rw [hμ, mul_zero, add_zero]
  have hN : 0 ≤ |t| + ‖v‖ := by positivity
  have h₂ := h.phase' t 0 v
  rw [abs_zero, add_zero] at h₂
  rw [h₁, ← sub_mul, abs_mul]
  refine (mul_le_mul h.first_sub h₂ (abs_nonneg _) hτ).trans ?_
  have h₃ : K ≤ 3 * K ^ 2 := by nlinarith only [hK]
  have h₄ := mul_le_mul_of_nonneg_right h₃ (mul_nonneg hτ hN)
  linarith only [h₄]

private theorem close_second {w w' : OuterPhaseWave} (h : OuterPhaseWaveClose K τ w w') (hK : 1 ≤ K)
    (hτ : 0 ≤ τ) (t r t' r' : ℝ) (v v' : Space) :
    |w.second * (w.phase t r v * w.phase t' r' v') - w'.second * (w'.phase t r v * w'.phase t' r' v')| ≤
      3 * K ^ 2 * τ * ((|t| + |r| + ‖v‖) * (|t'| + |r'| + ‖v'‖)) := by
  obtain ⟨μ, hμ₀, hμ⟩ := h.shift
  set N := |t| + |r| + ‖v‖ with hN
  set N' := |t'| + |r'| + ‖v'‖ with hN'
  have hN₀ : 0 ≤ N := by positivity
  have hN₀' : 0 ≤ N' := by positivity
  have hK₀ : 0 ≤ K := zero_le_one.trans hK
  have hr : |r| ≤ N := by linarith only [hN, abs_nonneg t, norm_nonneg v]
  have hr' : |r'| ≤ N' := by linarith only [hN', abs_nonneg t', norm_nonneg v']
  have h₁ := h.phase t r v
  have h₂ := h.phase t' r' v'
  have h₃ := h.phase' t r v
  have h₄ : w.second * (w.phase t r v * w.phase t' r' v') -
      w'.second * (w'.phase t r v * w'.phase t' r' v') =
        (w.second - w'.second) * (w.phase t r v * w.phase t' r' v') +
          w'.second * (μ * r * w.phase t' r' v') + w'.second * (w'.phase t r v * (μ * r')) := by
    rw [hμ t r v, hμ t' r' v']
    ring
  rw [h₄]
  refine (abs_add_three _ _ _).trans ?_
  simp only [abs_mul]
  have k₁ : |w.second - w'.second| * (|w.phase t r v| * |w.phase t' r' v'|) ≤
      τ * (K * N * (K * N')) := by
    refine mul_le_mul h.second_sub ?_ (by positivity) hτ
    exact mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)
  have k₂ : |w'.second| * (|μ| * |r| * |w.phase t' r' v'|) ≤ K * (τ * N * (K * N')) := by
    refine mul_le_mul h.second ?_ (by positivity) hK₀
    exact mul_le_mul (mul_le_mul hμ₀ hr (abs_nonneg _) hτ) h₂ (abs_nonneg _) (by positivity)
  have k₃ : |w'.second| * (|w'.phase t r v| * (|μ| * |r'|)) ≤ K * (K * N * (τ * N')) := by
    refine mul_le_mul h.second ?_ (by positivity) hK₀
    exact mul_le_mul h₃ (mul_le_mul hμ₀ hr' (abs_nonneg _) hτ) (by positivity) (by positivity)
  calc _ ≤ τ * (K * N * (K * N')) + K * (τ * N * (K * N')) + K * (K * N * (τ * N')) :=
        add_le_add (add_le_add k₁ k₂) k₃
    _ = _ := by ring

/-- The difference of two profiles which are described by close waves has a description without
waves. The errors add up, and every wave contributes `3 K² τ`, for `K ≥ 1`, `τ ≥ 0` and `ε ≥ 0`. -/
theorem OuterPhaseLeading.sub_close (h : OuterPhaseLeading J ε η g₁ g₂ s w G κ n)
    (h' : OuterPhaseLeading J ε η' g₁' g₂' s w' E κ n) (hε : 0 ≤ ε) (hK : 1 ≤ K) (hτ : 0 ≤ τ)
    (hw : ∀ i ∈ s, OuterPhaseWaveClose K τ (w i) (w' i)) (w'' : α → OuterPhaseWave) :
    OuterPhaseLeading J ε (η + η' + s.card * (3 * K ^ 2 * τ)) (g₁ - g₁') (g₂ - g₂') ∅ w''
      (fun q ↦ G q - E q) κ n := by
  have hG := h.regular
  have hE := h'.regular
  have hreg : ContDiffAt ℝ 2 (fun q ↦ G q - E q) (0, κ, (n : Space)) := hG.sub hE
  have hb : 0 ≤ s.card * (3 * K ^ 2 * τ) := by positivity
  have hd (v : Profile) : fderiv ℝ (fun q ↦ G q - E q) (0, κ, (n : Space)) v =
      fderiv ℝ G (0, κ, (n : Space)) v - fderiv ℝ E (0, κ, (n : Space)) v := by
    rw [fderiv_fun_sub (hG.differentiableAt (by norm_num)) (hE.differentiableAt (by norm_num)), sub_apply]
  have hs (v v' : Profile) : outerPhaseSecond (fun q ↦ G q - E q) (0, κ, (n : Space)) v v' =
      outerPhaseSecond G (0, κ, (n : Space)) v v' - outerPhaseSecond E (0, κ, (n : Space)) v v' := by
    have h₁ := outerPhaseSecond_add hreg hE v v'
    simp only [sub_add_cancel] at h₁
    linarith only [h₁]
  refine ⟨hreg, ?_, fun t v hv ↦ ?_, fun t r t' r' v hv ↦ ?_, fun Y e hY he ↦ ?_⟩
  · rw [hd, sub_sub_sub_comm]
    refine (abs_sub _ _).trans ((add_le_add h.radial_first h'.radial_first).trans ?_)
    linarith only [hb]
  · have h₁ := h.slow_first t v hv
    have h₂ := h'.slow_first t v hv
    have h₃ := mul_le_mul_of_nonneg_left (sum_sub_le (s := s) fun i hi ↦ close_first (hw i hi) hK hτ t v) hε
    rw [← abs_of_nonneg hε, ← abs_mul, abs_of_nonneg hε, mul_sub] at h₃
    rw [Finset.sum_empty, mul_zero, sub_zero, hd]
    set S := ε * ∑ i ∈ s, (w i).first * (w i).phase t 0 v
    set S' := ε * ∑ i ∈ s, (w' i).first * (w' i).phase t 0 v
    have h₄ (x y : ℝ) : x - y = (x - S) - (y - S') + (S - S') := by ring
    rw [h₄]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add h₁ h₂)) h₃).trans_eq ?_)
    ring
  · have h₁ := h.second t r t' r' v hv
    have h₂ := h'.second t r t' r' v hv
    have h₃ := sum_sub_le (s := s) fun i hi ↦ close_second (hw i hi) hK hτ t r t' r' v 0
    rw [norm_zero, add_zero] at h₃
    rw [Finset.sum_empty, add_zero, hs]
    set S := ∑ i ∈ s, (w i).second * ((w i).phase t r v * (w i).phase t' r' 0)
    set S' := ∑ i ∈ s, (w' i).second * ((w' i).phase t r v * (w' i).phase t' r' 0)
    have h₄ (x y : ℝ) : x - y - (g₂ - g₂') * r * r' =
        (x - (g₂ * r * r' + S)) - (y - (g₂' * r * r' + S')) + (S - S') := by ring
    rw [h₄]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add h₁ h₂)) h₃).trans_eq ?_)
    ring
  · have h₁ := h.hessian Y e hY he
    have h₂ := h'.hessian Y e hY he
    have h₃ := sum_sub_le (s := s) fun i hi ↦ close_second (hw i hi) hK hτ 0 0 0 0 Y e
    simp only [abs_zero, zero_add] at h₃
    have h₅ : ⟪rayGeomHess J (fun q ↦ G q - E q) 0 κ n Y, e⟫_ℝ =
        ⟪rayGeomHess J G 0 κ n Y, e⟫_ℝ - ⟪rayGeomHess J E 0 κ n Y, e⟫_ℝ := by
      rw [inner_outerPhase_hessian hreg hY he, inner_outerPhase_hessian hG hY he,
        inner_outerPhase_hessian hE hY he, hs, hd]
      ring
    rw [Finset.sum_empty, sub_zero, h₅]
    set S := ∑ i ∈ s, (w i).second * ((w i).phase 0 0 Y * (w i).phase 0 0 e)
    set S' := ∑ i ∈ s, (w' i).second * ((w' i).phase 0 0 Y * (w' i).phase 0 0 e)
    have h₄ (x y : ℝ) : x - y = (x - S) - (y - S') + (S - S') := by ring
    rw [h₄]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add h₁ h₂)) h₃).trans_eq ?_)
    ring

end NLW
