module

public import NLW.Scalar.Contraction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Decay of the nonlinear coefficient bound on a late half-line -/

public section

open Filter Set
open scoped BigOperators Topology

namespace NLW

private theorem log_scale_eq {h δ : ℝ} (hh : 0 < h) (a : ℝ) :
    Real.log (h * Real.exp (-δ * a)) = Real.log h - δ * a := by
  rw [Real.log_mul hh.ne' (Real.exp_pos _).ne', Real.log_exp]
  ring

private theorem log_inv_scale_eq {h δ : ℝ} (hh : 0 < h) (a : ℝ) :
    Real.log (1 / (h * Real.exp (-δ * a))) = δ * a - Real.log h := by
  rw [Real.log_div one_ne_zero (mul_pos hh (Real.exp_pos _)).ne', Real.log_one, log_scale_eq hh]
  ring

private theorem tendsto_log_inv_scale_atTop {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) :
    Tendsto (fun a ↦ Real.log (1 / (h * Real.exp (-δ * a)))) atTop atTop := by
  simp_rw [log_inv_scale_eq hh, sub_eq_add_neg]
  exact tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop hδ)

private theorem tendsto_log_scale_rpow_mul_exp {h δ s k r : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hkr : k < r) :
    Tendsto (fun a ↦ Real.log (1 / (h * Real.exp (-δ * a))) ^ s *
      (h * Real.exp (-δ * a)) ^ (-k) * Real.exp (-r * δ * a)) atTop (𝓝 0) := by
  let L : ℝ → ℝ := fun a ↦ Real.log (1 / (h * Real.exp (-δ * a)))
  have hbase := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero s (r - k)
    (sub_pos.mpr hkr)).comp (tendsto_log_inv_scale_atTop hh hδ)
  have hscaled : Tendsto (fun a ↦ Real.exp (-r * Real.log h) *
      (L a ^ s * Real.exp (-(r - k) * L a))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using hbase.const_mul (Real.exp (-r * Real.log h))
  refine hscaled.congr fun a ↦ ?_
  change Real.exp (-r * Real.log h) * (L a ^ s * Real.exp (-(r - k) * L a)) =
    L a ^ s * (h * Real.exp (-δ * a)) ^ (-k) * Real.exp (-r * δ * a)
  have hexponent : -r * Real.log h + -(r - k) * L a =
      Real.log (h * Real.exp (-δ * a)) * (-k) + -r * δ * a := by
    dsimp only [L]
    rw [log_inv_scale_eq hh, log_scale_eq hh]
    ring
  calc
    _ = L a ^ s * Real.exp (-r * Real.log h + -(r - k) * L a) := by
      rw [Real.exp_add]
      ac_rfl
    _ = _ := by
      rw [hexponent, Real.exp_add, Real.rpow_def_of_pos (mul_pos hh (Real.exp_pos _)), mul_assoc]
      ac_rfl

/-- The time-dependent factor in the nonlinear product bound, with
`H = h * exp (-δ * a)` and `L = log (1 / H)`. -/
@[expose] noncomputable def nonproductWeight (h δ : ℝ) (l : ℕ) (a : ℝ) : ℝ :=
  Real.log (1 / (h * Real.exp (-δ * a))) ^ (1 / 4 : ℝ) *
    (h * Real.exp (-δ * a)) ^ (-2 - 1 / 32 - 20 * (l : ℝ)) *
      Real.exp (-((l : ℝ) - 1) * (100 * δ) * a)

/-- Each multilinear coefficient bound decays at late times for degree at least two. -/
theorem tendsto_nonproductWeight {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ)
    {l : ℕ} (hl : 2 ≤ l) : Tendsto (nonproductWeight h δ l) atTop (𝓝 0) := by
  have hl' : (2 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
  have hkr : 2 + 1 / 32 + 20 * (l : ℝ) < 100 * ((l : ℝ) - 1) := by
    linarith only [hl']
  have h := tendsto_log_scale_rpow_mul_exp (s := 1 / 4) hh hδ hkr
  refine h.congr fun a ↦ ?_
  dsimp only [nonproductWeight]
  rw [show -(2 + 1 / 32 + 20 * (l : ℝ)) = -2 - 1 / 32 - 20 * (l : ℝ) by ring,
    show -(100 * ((l : ℝ) - 1)) * δ * a = -((l : ℝ) - 1) * (100 * δ) * a by ring]

private theorem tendsto_iSup_Ioi_of_eventually_nonneg {f : ℝ → ℝ}
    (hf : Tendsto f atTop (𝓝 0)) (hnonneg : ∀ᶠ a in atTop, 0 ≤ f a) :
    Tendsto (fun t : ℝ ↦ ⨆ a : Ioi t, f a) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  obtain ⟨t₀, ht₀⟩ :=
    eventually_atTop.mp (hnonneg.and (hf.eventually_lt_const (half_pos hε)))
  refine eventually_atTop.mpr ⟨t₀, fun t ht ↦ ?_⟩
  let a₀ : Ioi t := ⟨t + 1, lt_add_of_pos_right t zero_lt_one⟩
  let _ : Nonempty (Ioi t) := ⟨a₀⟩
  have hbound (a : Ioi t) : f a ≤ ε / 2 := (ht₀ a (ht.trans a.property.le)).2.le
  have hub : BddAbove (range (fun a : Ioi t ↦ f a)) := by
    refine ⟨ε / 2, ?_⟩
    rintro y ⟨a, ha⟩
    exact ha ▸ hbound a
  have hsup_nonneg : 0 ≤ ⨆ a : Ioi t, f a :=
    (ht₀ a₀ (ht.trans a₀.property.le)).1.trans (le_ciSup hub a₀)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nonneg]
  exact (ciSup_le hbound).trans_lt (half_lt_self hε)

/-- The supremum of the nonlinear product factor above the starting time tends to zero. -/
theorem tendsto_nonproduct_tail {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ)
    {l : ℕ} (hl : 2 ≤ l) :
    Tendsto (fun t : ℝ ↦ ⨆ a : Ioi t, nonproductWeight h δ l a) atTop (𝓝 0) := by
  apply tendsto_iSup_Ioi_of_eventually_nonneg (tendsto_nonproductWeight hh hδ hl)
  filter_upwards [(tendsto_atTop.1 (tendsto_log_inv_scale_atTop hh hδ)) 0] with a hL
  unfold nonproductWeight
  exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hL _)
    (Real.rpow_nonneg (mul_pos hh (Real.exp_pos _)).le _)) (Real.exp_pos _).le

/-- The axis correction bound `H ^ (-20) * exp (-100δa)` tends to zero. -/
theorem tendsto_axis_correction {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ) :
    Tendsto (fun a ↦ (h * Real.exp (-δ * a)) ^ (-20 : ℝ) * Real.exp (-100 * δ * a))
      atTop (𝓝 0) := by
  simpa only [Real.rpow_zero, one_mul] using
    (tendsto_log_scale_rpow_mul_exp (s := 0) (k := 20) (r := 100) hh hδ (by norm_num))

/-- Operator norm estimates by the nonlinear product tails imply existence and
uniqueness of a late fixed point in the closed unit ball. Each coefficient has
its own constant and the bound need only hold eventually. -/
theorem eventually_existsUnique_multilinear_fixedPoint_of_nonproduct_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {p : ℕ} {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ)
    (R : ℝ → E) (B : ℝ → ∀ l : ℕ, ContinuousMultilinearMap ℝ (fun _ : Fin l ↦ E) E)
    (hR : Tendsto (fun t ↦ ‖R t‖) atTop (𝓝 0))
    (hB : ∀ l ∈ Finset.Icc 2 p, ∃ C : ℝ, ∀ᶠ t in atTop,
      ‖B t l‖ ≤ C * (⨆ a : Ioi t, nonproductWeight h δ l a)) :
    ∀ᶠ t in atTop, ∃! F : E,
      ‖F‖ ≤ 1 ∧ F = R t - ∑ l ∈ Finset.Icc 2 p, B t l (fun _ ↦ F) := by
  refine eventually_existsUnique_multilinear_fixedPoint R B hR fun l hl ↦ ?_
  obtain ⟨C, hC⟩ := hB l hl
  have htail := tendsto_nonproduct_tail hh hδ (Finset.mem_Icc.mp hl).1
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hC
    (by simpa only [mul_zero] using htail.const_mul C)

end NLW
