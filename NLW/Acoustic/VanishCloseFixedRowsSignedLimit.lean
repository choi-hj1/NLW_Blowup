module

public import NLW.Acoustic.VanishCloseFixedRowsLimit
public import NLW.Acoustic.VanishCloseFixedRowsSignedSlice

import all NLW.Scalar.AdjointEnergy
import NLW.Acoustic.VanishCloseFixedRowsMetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The error of the comparison along a sequence

Lemma 8.8. The error between the pair of the failure sequence and the basic pair is bounded by the
norms of the five scalar fields, and the slices of a sequence with converging coefficients are close
to a smooth metric.

* `memLp_fixedRowsSignedError`: the norm of the error.
* `FixedRowsCoefficients.eventually_good_slice`: the slices of the sequence.
* `abs_fixedRows_div_ratio_sub_one_le`: the normalization after division by the ratio.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))

/-- The norm of the error in time. -/
theorem memLp_fixedRowsSignedError {h δ : ℝ} (hh : 0 < h) {D : Fin 3 → CT → ℝ}
    (hD : ∀ i, ContDiff ℝ ∞ (D i)) {v : CT → ℂ} (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v)
    {C C' ε : ℝ} (hC : 0 ≤ C) (hC' : 0 ≤ C') (hε : 0 ≤ ε) (α : ℝ) :
    let H := carrierScale h δ
    MemLp (fixedRowsSignedError C C' ε h α H D v) 2 volume ∧
      lpNorm (fixedRowsSignedError C C' ε h α H D v) 2 volume ≤
        C * (scalarL2Norm v + 2 * adjointLowNorm H v + lpNorm (fixedRowsGateVelocity α H D v) 2 MST) +
          (C * ε + C' * h) * adjointBracketNorm v + C * h * scalarL2Norm (scalarTransport D v) := by
  intro H
  obtain ⟨⟨m₁, l₁, n₁⟩, ⟨m₂, l₂, n₂⟩, ⟨m₃, l₃, n₃⟩, ⟨m₄, l₄, n₄⟩, ⟨m₅, l₅⟩, -⟩ :=
    memLp_fixedRows_signed_fields (δ := δ) hh hD hv hc α
  have hsl {f : ST → ℂ} (hf : Measurable f) (hf₂ : MemLp f 2 MST) :
      MemLp (fun t ↦ ‖rowsSlice f t‖) 2 volume ∧
        lpNorm (fun t ↦ ‖rowsSlice f t‖) 2 volume = lpNorm f 2 MST := by
    obtain ⟨h₁, h₂⟩ := memLp_rowsSlice hf hf₂
    exact ⟨h₁.norm, (lpNorm_norm h₁.aestronglyMeasurable 2).trans h₂⟩
  have hadd {f g : ℝ → ℝ} {a b : ℝ} (hf : MemLp f 2 volume ∧ lpNorm f 2 volume ≤ a)
      (hg : MemLp g 2 volume ∧ lpNorm g 2 volume ≤ b) :
      MemLp (fun t ↦ f t + g t) 2 volume ∧ lpNorm (fun t ↦ f t + g t) 2 volume ≤ a + b :=
    ⟨hf.1.add hg.1, (lpNorm_add_le hf.1 (by norm_num)).trans (add_le_add hf.2 hg.2)⟩
  have hmul {f : ℝ → ℝ} {a c : ℝ} (hc : 0 ≤ c) (hf : MemLp f 2 volume ∧ lpNorm f 2 volume ≤ a) :
      MemLp (fun t ↦ c * f t) 2 volume ∧ lpNorm (fun t ↦ c * f t) 2 volume ≤ c * a := by
    refine ⟨hf.1.const_mul c, ?_⟩
    change lpNorm (c • f) 2 volume ≤ _
    rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left hf.2 hc
  have s₁ := hsl m₁ l₁
  have s₂ := hsl m₂ l₂
  have s₃ := hsl (f := fixedRowsLowBracket H v) m₃ l₃
  have s₄ := hsl m₄ l₄
  have s₅ := hsl (f := fixedRowsGateVelocity α H D v) m₅ l₅
  exact hadd (hadd (hmul hC (hadd (hadd ⟨s₁.1, (s₁.2.trans n₁).le⟩ ⟨s₃.1, s₃.2.trans_le n₃⟩)
    ⟨s₅.1, s₅.2.le⟩)) (hmul (add_nonneg (mul_nonneg hC hε) (mul_nonneg hC' hh.le))
      ⟨s₂.1, (s₂.2.trans n₂).le⟩)) (hmul (mul_nonneg hC hh.le) ⟨s₄.1, (s₄.2.trans n₄).le⟩)

/-- A field of linear maps with smooth entries is smooth. -/
theorem contDiff_fixedRows_of_entries {G : Space → Space →L[ℝ] Space} {g : Fin 3 → Fin 3 → Space → ℝ}
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (h : ∀ i j y, g i j y = G y (EuclideanSpace.single j 1) i) :
    ContDiff ℝ ∞ G := by
  have e : G = fun y ↦ ∑ i, ∑ j, g i j y • ((EuclideanSpace.proj j : Space →L[ℝ] ℝ).smulRight
      (EuclideanSpace.single i (1 : ℝ))) := by
    funext y
    ext w k
    have hw : w = ∑ j, w j • EuclideanSpace.single j (1 : ℝ) := by
      ext k
      simp [Pi.single_apply]
    conv_lhs => rw [hw]
    simp only [map_sum, map_smul, h]
    simp only [PiLp.smul_apply, WithLp.ofLp_sum, Finset.sum_apply, smul_eq_mul, sum_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, PiLp.single_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single k (fun i _ hi ↦ by rw [ite_eq_right hi.symm, mul_zero, mul_zero])
      fun hk ↦ (hk (Finset.mem_univ k)).elim, ite_eq_left rfl, mul_one, mul_comm]
    rfl
  rw [e]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ (hg i j).smul contDiff_const

variable {κ r : ℝ} {b b' : WeylPhaseAmbient × Space → Space →L[ℝ] Space}

/-- Appendix B.4: the slices of a sequence whose metric converges to `b` are eventually close to a
smooth metric which is close to `b`. -/
theorem FixedRowsCoefficients.eventually_good_slice {phase : ℕ → ℝ → WeylPhaseAmbient}
    {S : ℕ → Set ℝ} {D : ℕ → Fin 3 → CT → ℝ} {g : ℕ → Fin 3 → Fin 3 → CT → ℝ}
    (hco : FixedRowsCoefficients r b phase S D g) (hp : ∀ n t, phase n t ∈ weylPhaseTorus)
    (hκ₁ : κ ≤ 1) (hb : FixedRowsLimit κ r b) {x₀ L : ℝ} (hx₀ : 0 < x₀)
    (hxκ : x₀ ≤ κ / 2)
    (hbb : ∀ p ∈ weylPhaseTorus, ∀ y, ∀ n ≤ 8,
      ‖iteratedFDeriv ℝ n (fun x ↦ b' (p, x) - b (p, x)) y‖ ≤ x₀)
    (hb'L : ∀ p ∈ weylPhaseTorus, FixedRowsJets L fun y ↦ b' (p, y)) :
    ∀ᶠ n in atTop, ∀ t ∈ S n,
      FixedRowsGoodSlice κ (r + 1) (L + 1) (2 * x₀) b' (phase n t) (g n) t := by
  filter_upwards [hco.metric_tendsto x₀ hx₀] with n hn t ht
  obtain ⟨G, hG₁, hG₂, hG₃, hG₄⟩ := hn t ht
  have hP := hp n t
  have hsb : ContDiff ℝ 8 fun y ↦ b (phase n t, y) :=
    hb.smooth.comp (contDiff_const.prodMk contDiff_id)
  have hsb' : ContDiff ℝ 8 fun y ↦ b' (phase n t, y) := (hb'L _ hP).smooth
  have hjet : FixedRowsJets (2 * x₀) fun y ↦ G y - b' (phase n t, y) := by
    refine ⟨hG₂.sub hsb', fun m hm y ↦ ?_⟩
    have := fixedRows_jet_sub (hG₂.sub hsb) (hsb'.sub hsb) hm (hG₄ m hm y) (hbb _ hP y m hm)
    simpa only [sub_sub_sub_cancel_right, ← two_mul] using this
  refine ⟨G, hG₁, ?_, ?_, fun y hy ↦ hG₃ y (by linarith), fun y v ↦ ?_, hjet⟩
  · exact contDiff_fixedRows_of_entries (g := fun i j y ↦ g n i j (scalarSliceMap t y))
      (fun i j ↦ (hco.metric_smooth n i j).comp (contDiff_scalarSliceMap t)) hG₁
  · have h := (hjet.add (hb'L _ hP)).mono (M := L + 1) (by linarith)
    simpa only [sub_add_cancel] using h
  · have h₁ := hG₄ 0 (Nat.zero_le _) y
    rw [norm_iteratedFDeriv_zero] at h₁
    have h₂ := hb.lower _ hP y v
    have h₃ : |⟪(G y - b (phase n t, y)) v, v⟫_ℝ| ≤ x₀ * ‖v‖ ^ 2 := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [pow_two, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (((G y - b (phase n t, y)).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))) (norm_nonneg _)
    rw [sub_apply, inner_sub_left] at h₃
    have h₄ := (abs_le.mp h₃).1
    have h₅ := mul_le_mul_of_nonneg_right hxκ (sq_nonneg ‖v‖)
    linarith

/-- The normalization after the division by the ratio of the smooth metric is close to one. -/
theorem abs_fixedRows_div_ratio_sub_one_le (hκ : 0 < κ) (hκ₁ : κ ≤ 1) {x : WeylTestAmbient}
    (hd : ‖x.2.2.1‖ ≤ 1) (hb : κ * ‖x.2.2.1‖ ^ 2 ≤ ⟪b (x.1, x.2.1) x.2.2.1, x.2.2.1⟫_ℝ)
    (hb' : κ / 2 * ‖x.2.2.1‖ ^ 2 ≤ ⟪b' (x.1, x.2.1) x.2.2.1, x.2.2.1⟫_ℝ) {x₀ : ℝ}
    (hbb : ‖b' (x.1, x.2.1) - b (x.1, x.2.1)‖ ≤ x₀) {s e : ℝ}
    (hs : |s - Real.sqrt (vanishCloseQuad (b (x.1, x.2.1)) x.2.2.1)| ≤ e) :
    |s / fixedRowsRatio κ b' x - 1| ≤ (e + x₀ / κ) * (4 / κ) := by
  have h₁ := abs_fixedRowsRatio_sub_le hκ hκ₁ hd hb hb' hbb
  have hρ := fixedRowsRatio_pos hκ b' x
  have h₂ : κ / 4 ≤ fixedRowsRatio κ b' x := by
    refine Real.le_sqrt_of_sq_le ((?_ : (κ / 4) ^ 2 ≤ κ / 4).trans (le_fixedRowsFloor hκ _))
    nlinarith
  have h₃ : |s - fixedRowsRatio κ b' x| ≤ e + x₀ / κ := by
    rw [abs_sub_comm] at h₁
    exact (abs_sub_le _ (Real.sqrt (vanishCloseQuad (b (x.1, x.2.1)) x.2.2.1)) _).trans
      (add_le_add hs h₁)
  have h₄ : s / fixedRowsRatio κ b' x - 1 =
      (s - fixedRowsRatio κ b' x) * (fixedRowsRatio κ b' x)⁻¹ := by
    rw [sub_mul, mul_inv_cancel₀ hρ.ne', div_eq_mul_inv]
  rw [h₄, abs_mul, abs_of_pos (inv_pos.mpr hρ)]
  refine mul_le_mul h₃ ?_ (inv_pos.mpr hρ).le ((abs_nonneg _).trans h₃)
  calc
    _ ≤ (κ / 4)⁻¹ := inv_anti₀ (by positivity) h₂
    _ = 4 / κ := inv_div _ _

end NLW
