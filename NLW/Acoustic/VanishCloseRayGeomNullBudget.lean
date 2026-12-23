module

public import NLW.Acoustic.VanishCloseRayGeomNullGeometry
public import NLW.Radial.CutScale

import NLW.Acoustic.VanishCloseRayGeomPathBudget
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The constants of Lemma 7.3 and the states over a box

Lemma 7.3: the conditions `RayGeomNullBudget` hold for small `ε` and `0 < α ≤ ε ^ 22`, with `L = ε²
ℓ`, `K = radialCut ε` and `B = (1 + ϖ) ε`. A state over the closed ball with magnitude in `[lo, hi]`
belongs to the box `vanishCloseTorusBox`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "RayT" => TorusRayPhase Space

/-- The hyperbolic radius at `κ = 1` costs less than one power of `α`. -/
theorem mul_radialXi_one_le {α L : ℝ} (hα : 0 < α) (hL : 0 < L) (h : α ≤ L) :
    α * radialXi α L 1 ≤ 1 := by
  set ξ := radialXi α L 1 with hξ
  have h₁ := mul_radial_kappa_eq_exp (ξ := ξ) hα.ne' hL.ne'
  rw [hξ, radialKappa_radialXi hα hL one_pos, mul_one, ← hξ] at h₁
  have h₂ : ξ ≤ Real.exp ξ := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp ξ)
  have h₃ : (α * Real.exp ξ) ^ 2 ≤ 1 := by
    have h₄ : Real.exp ξ ^ 2 * (α * L) = 1 := by
      rw [h₁, ← Real.exp_natCast_mul, ← Real.exp_add]
      norm_num
    have h₅ : 0 ≤ Real.exp ξ ^ 2 * α := by positivity
    calc (α * Real.exp ξ) ^ 2 = Real.exp ξ ^ 2 * α * α := by ring
      _ ≤ Real.exp ξ ^ 2 * α * L := mul_le_mul_of_nonneg_left h h₅
      _ = 1 := by rw [mul_assoc, h₄]
  have h₆ : α * Real.exp ξ ≤ 1 := by
    refine (sq_le_sq₀ (by positivity) zero_le_one).mp ?_
    rw [one_pow]
    exact h₃
  exact (mul_le_mul_of_nonneg_left h₂ hα.le).trans h₆

/-- The conditions for (7.8) hold for small `ε`, uniformly for `α ≤ ε ^ 22`. -/
theorem eventually_rayGeomNullBudget {ℓ ϖ C : ℝ} (hℓ : 0 < ℓ) (hϖ : 0 ≤ ϖ) (hC : 1 ≤ C) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ α : ℝ, 0 < α → α ≤ ε ^ 22 →
      RayGeomNullBudget α (ε ^ 2 * ℓ) (radialCut ε) ε ((1 + ϖ) * ε) C := by
  have hC₀ : 0 < C := one_pos.trans_le hC
  filter_upwards [eventually_rayGeomPathBudget (C₀ := 0) (n₀ := 1) (c₄ := 1) (Cχ := 0) hℓ hϖ hC
      le_rfl one_pos one_pos le_rfl, eventually_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one), nhdsWithin_le_nhds (gt_mem_nhds hℓ),
    (tendsto_sq_mul_radialCut_zero (2 * C * ℓ)).eventually
      (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
    (tendsto_sq_mul_radialCut_zero (2304 * C ^ 3)).eventually
      (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))]
    with ε hb hε hε₁ hεℓ h₁ h₂ α hα hαε
  have hε₀ : (0 : ℝ) < ε := hε
  have hb := hb α hα hαε
  have hK₂ := hb.two_le_K
  have pw (k : ℕ) (hk : k ≤ 22) : α ≤ ε ^ k := hαε.trans (pow_le_pow_of_le_one hε₀.le hε₁.le hk)
  have h₁' : ε ^ 2 * (2 * C * ℓ) * radialCut ε < 1 / 2 := h₁
  have h₂' : ε ^ 2 * (2304 * C ^ 3) * radialCut ε < 1 / 2 := h₂
  exact
    { α_pos := hα
      α_le := hb.α_le
      L_pos := hb.L_pos
      one_le_K := by linarith only [hK₂]
      scale := hb.scale
      one_le_C := hC
      ε_nonneg := hε₀.le
      ε_le := hε₁.le
      correction := hb.correction.trans (by norm_num)
      slow := hb.slow
      height := mul_radialXi_one_le hα hb.L_pos (by
        have h₃ : ε ^ 3 ≤ ε ^ 2 * ℓ := by
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_left hεℓ.le (sq_nonneg ε)
        exact (pw 3 (by norm_num)).trans h₃)
      width := by
        have h₃ : 0 ≤ ε ^ 2 * (2 * C * ℓ) := by positivity
        have h₄ := mul_le_mul_of_nonneg_left (show 1 ≤ radialCut ε by linarith only [hK₂]) h₃
        linarith only [h₁', h₄]
      small := by
        have h₃ : 0 ≤ 2304 * C ^ 3 * (1 + radialCut ε) := by
          have : 0 ≤ 1 + radialCut ε := by linarith only [hK₂]
          positivity
        have h₄ := mul_le_mul_of_nonneg_left (pw 2 (by norm_num)) h₃
        have h₅ : 0 ≤ ε ^ 2 * (2304 * C ^ 3) := by positivity
        have h₆ := mul_le_mul_of_nonneg_left (show 1 ≤ radialCut ε by linarith only [hK₂]) h₅
        linarith only [h₂', h₄, h₆] }

/-- A state over the closed ball with positive magnitude in `[lo, hi]` belongs to the box. -/
theorem mem_vanishCloseTorusBox_of_magnitude {R : ℝ} (S : GraphJoinPlateauLimitSymbols R)
    {lo hi : ℝ} {x : RayT} (hp : x.1 ∈ torusPhaseSet) (hx : x.2.1 ∈ closedBall (0 : Space) R)
    (hk₀ : 0 < S.k x) (hk : S.k x ∈ Icc lo hi) : x ∈ vanishCloseTorusBox S lo hi := by
  have hζ : x.2.2 ≠ 0 := by
    intro hz
    have h₁ : (0 : ℝ) < ⟪S.b (S.p₀, x.1, x.2.1) x.2.2, x.2.2⟫_ℝ := Real.sqrt_pos.mp hk₀
    rw [hz, inner_zero_right] at h₁
    exact h₁.false
  have hn : 0 < ‖x.2.2‖ := norm_pos_iff.mpr hζ
  let r : ResolvedRayPhase Space := (x.1, x.2.1, S.k x, ‖x.2.2‖⁻¹ • x.2.2)
  have hr : logFaceRayToResolved (logFaceResolvedToRay r) = r :=
    logFaceRayToResolved_resolvedToRay r
  refine ⟨logFaceResolvedToRay r, ?_, ?_⟩
  · rw [mem_vanishCloseRayBox, hr]
    exact ⟨hp, hx, hk, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']⟩
  · have h₁₀ : logFaceResolvedToRay r 10 = S.k x :=
      congrArg (fun q : ResolvedRayPhase Space ↦ q.2.2.1) hr
    have hunit : S.k (resolvedRayUnit r) = ‖x.2.2‖⁻¹ * S.k x :=
      graph_hamiltonianK_pos_homogeneous (fun u ↦ S.b (S.p₀, u)) _ (inv_pos.mpr hn) x
    rw [logFaceRayToTorus_apply, hr, h₁₀]
    dsimp only
    rw [hunit]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    change (S.k x / (‖x.2.2‖⁻¹ * S.k x)) • ‖x.2.2‖⁻¹ • x.2.2 = x.2.2
    rw [smul_smul, div_mul_eq_mul_div, mul_comm (S.k x), div_self (by positivity), one_smul]

end NLW
