module

public import NLW.Acoustic.SeedTaperInward
import NLW.Acoustic.SeedTaperRadialJets
import NLW.Acoustic.SeedWaveCoefficient
import NLW.Angular.InwardRadialReplacement
import NLW.Radial.CutScale
import NLW.Radial.LogDerivative
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The radial background in the phase expansion

Section 3.2, (3.10) and the proof of Theorem 2 (Section 6.4). On `1/2 ≤ κ ≤ 2 K`, with `K = κ_+ =
ε^(-1/32)`, the first two derivatives of the radial potential `G_b` are those of `(log κ) / 2` up to
small relative errors.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

/-- For small `ε` and `1/2 ≤ κ ≤ 2 K` the radial potential is smooth at `κ`, and the quantities
`2 κ G_b'` and `-2 κ² G_b''` are within `τ` of one. The bound on `ε` depends on the history and on
`τ > 0`. -/
theorem exists_outerPhaseExpand_radial (hℓ : 0 < seedTaperEll N Λ aStar) {τ : ℝ} (hτ : 0 < τ) :
    ∃ δ > (0 : ℝ), ∀ u : H.Index, u.eps < δ → ∀ κ ∈ Icc (1 / 2 : ℝ) (2 * radialCut u.eps),
      ContDiffAt ℝ ∞ (H.radialPotential u) κ ∧ |2 * κ * deriv (H.radialPotential u) κ - 1| ≤ τ ∧
        |2 * κ ^ 2 * deriv (deriv (H.radialPotential u)) κ + 1| ≤ τ := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_eventually_seed_wave_radial_log_jet 0 hℓ
    (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨C₁, hC₁, h₁⟩ := exists_eventually_seed_wave_radial_log_jet 1 hℓ
    (by norm_num : (0 : ℝ) < 1 / 2)
  have hzero : Tendsto (fun ε : ℝ ↦ (C₀ + C₁) * (2 * (ε ^ 2 * seedTaperEll N Λ aStar * radialCut ε)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using
      ((tendsto_sq_mul_radialCut_zero (seedTaperEll N Λ aStar)).const_mul 2).const_mul (C₀ + C₁)
  obtain ⟨δ, hδ, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((h₀.and h₁).and (hzero.eventually (gt_mem_nhds hτ)))
  refine ⟨δ, hδ, fun u hu κ hκ ↦ ?_⟩
  have he := u.eps_pos
  obtain ⟨⟨k₀, k₁⟩, k₂⟩ := hs ⟨he, hu⟩
  have hK := radialCut_pos he
  have hκ₀ : 0 < κ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hκ.1
  have hα := (H.scales u).alpha_pos
  have hL : 0 < u.eps ^ 2 * seedTaperEll N Λ aStar := mul_pos (pow_pos he 2) hℓ
  have hmem : κ ∈ Icc (1 / 2 : ℝ) (8 * radialCut u.eps) := ⟨hκ.1, hκ.2.trans (by linarith only [hK])⟩
  have hcd := contDiffOn_inwardRadialPotential hα hL (H.slope_smooth u).1
  let f : ℝ → ℝ := fun k ↦ k * H.radialVelocity u k - 1
  have b₀ : |f κ| ≤ C₀ * (u.eps ^ 2 * seedTaperEll N Λ aStar * κ) :=
    k₀ u.alpha hα (H.scales u).alpha_lt (H.scales u).round (H.scales u).log_round (H.slope u)
      (H.slope_smooth u).1 (H.slope_ode u) (H.slope_compare u) κ hmem
  have b₁ : |κ * deriv f κ| ≤ C₁ * (u.eps ^ 2 * seedTaperEll N Λ aStar * κ) :=
    k₁ u.alpha hα (H.scales u).alpha_lt (H.scales u).round (H.scales u).log_round (H.slope u)
      (H.slope_smooth u).1 (H.slope_ode u) (H.slope_compare u) κ hmem
  have b₂ : |f κ| + |κ * deriv f κ| ≤ τ := by
    refine (add_le_add b₀ b₁).trans (le_trans ?_ k₂.le)
    rw [← add_mul]
    refine mul_le_mul_of_nonneg_left ?_ (add_nonneg hC₀ hC₁)
    have h₂ := mul_le_mul_of_nonneg_left hκ.2 hL.le
    linarith only [h₂]
  -- The derivatives of the potential in terms of `f = κ R_b - 1`.
  have hd (k : ℝ) (hk : 0 < k) : deriv (H.radialPotential u) k = (1 + f k) / (2 * k) := by
    have h₂ : deriv (H.radialPotential u) k = H.radialVelocity u k / 2 :=
      (hasDerivAt_inwardRadialPotential hα hL (H.slope_smooth u).1 hk).deriv
    rw [h₂]
    simp only [f]
    field_simp
    ring
  have hfd : DifferentiableAt ℝ f κ := by
    have h₂ := ((contDiffOn_id.mul (H.contDiffOn_radialVelocity hℓ u)).sub
      (contDiffOn_const (c := (1 : ℝ)))).contDiffAt (Ioi_mem_nhds hκ₀)
    exact h₂.differentiableAt (by simp)
  have hd₂ : deriv (deriv (H.radialPotential u)) κ =
      (deriv f κ * (2 * κ) - (1 + f κ) * 2) / (2 * κ) ^ 2 := by
    have h₂ : deriv (H.radialPotential u) =ᶠ[𝓝 κ] fun k ↦ (1 + f k) / (2 * k) := by
      filter_upwards [Ioi_mem_nhds hκ₀] with k hk
      exact hd k hk
    rw [h₂.deriv_eq]
    have h₃ : HasDerivAt (fun k : ℝ ↦ 2 * k) 2 κ := by
      simpa only [mul_one] using (hasDerivAt_id' κ).const_mul 2
    exact ((hfd.hasDerivAt.const_add 1).fun_div h₃ (by positivity)).deriv
  refine ⟨hcd.contDiffAt (Ioi_mem_nhds hκ₀), ?_, ?_⟩
  · have h₂ : 2 * κ * deriv (H.radialPotential u) κ - 1 = f κ := by
      rw [hd κ hκ₀]
      field_simp
      ring
    rw [h₂]
    linarith only [b₂, abs_nonneg (κ * deriv f κ)]
  · have h₂ : 2 * κ ^ 2 * deriv (deriv (H.radialPotential u)) κ + 1 = κ * deriv f κ - f κ := by
      rw [hd₂]
      field_simp
      ring
    rw [h₂]
    refine (abs_sub _ _).trans ?_
    linarith only [b₂]

/-- On `1/2 ≤ κ ≤ 2` the first derivative of the radial potential is between `1/8` and `8`, and the
second one is at most `8` in absolute value, if the relative errors are at most `1/8`. -/
theorem outerPhaseExpand_radial_near {g₁ g₂ κ : ℝ} (hκ : κ ∈ Icc (1 / 2 : ℝ) 2)
    (h₁ : |2 * κ * g₁ - 1| ≤ 1 / 8) (h₂ : |2 * κ ^ 2 * g₂ + 1| ≤ 1 / 8) :
    1 / 8 ≤ g₁ ∧ g₁ ≤ 8 ∧ |g₂| ≤ 8 := by
  obtain ⟨a₁, a₂⟩ := abs_le.mp h₁
  obtain ⟨a₃, a₄⟩ := abs_le.mp h₂
  have hκ₀ : 0 < κ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hκ.1
  have hsq : 1 / 4 ≤ κ ^ 2 := by
    calc (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) hκ.1 2
  have hg₁ : 0 < g₁ := by
    by_contra hcon
    have := mul_nonpos_of_nonneg_of_nonpos (by linarith only [hκ₀] : 0 ≤ 2 * κ) (not_lt.mp hcon)
    linarith only [this, a₁]
  have hg₂ : g₂ < 0 := by
    by_contra hcon
    have := mul_nonneg (by linarith only [hsq] : 0 ≤ 2 * κ ^ 2) (not_lt.mp hcon)
    linarith only [this, a₄]
  refine ⟨?_, ?_, ?_⟩
  · have := mul_le_mul_of_nonneg_right hκ.2 hg₁.le
    linarith only [this, a₁]
  · have := mul_le_mul_of_nonneg_right hκ.1 hg₁.le
    linarith only [this, a₂]
  · rw [abs_of_neg hg₂]
    have := mul_le_mul_of_nonneg_right hsq (neg_nonneg.mpr hg₂.le)
    linarith only [this, a₃]

end SeedTaperHistory

end NLW
