module

public import NLW.Acoustic.VanishCloseBandSumBalance

import all NLW.Acoustic.GraphJoinSignedExtraction
import all NLW.Acoustic.GraphJoinSignedMaterialRate
import all NLW.Acoustic.GraphJoinSignedMixedRows
import all NLW.Acoustic.VanishCloseBandSumBalance
import all NLW.Acoustic.VanishCloseTransportFixed
import all NLW.Acoustic.VanishCloseTransportRapid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Dilated jets of the symbols

Section 8.9 and Appendix B.4: products of symbols of given orders, and the orders of the
coefficients of the system. A symbol of order `s` has fourteen jets of size `⟨ξ⟩ ^ s` in the
position and the dilated covector `ξ / ⟨ξ⟩`.

* `VanishCloseBandSumJets`: the jet bounds of one symbol at one time.
* `VanishCloseBandSumJets.mul`, `VanishCloseBandSumJets.add`: sums and products.
* `VanishCloseBandSumJets.time_factor`: a factor of size `H⁻²` on frequencies above `b₀ / H`.
* `GraphJoinFailureSequence.VanishCloseBandSumCoefficients.exists_symbol_jets`: the metric root, its
  reciprocal, its time derivative, and the material rate.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "PT" => ℝ × Space × Space
local notation "J" => japaneseBracket

/-- A smooth symbol of the position and the covector with fourteen jets of order `s` in the
position and the dilated covector. -/
structure VanishCloseBandSumJets (s C : ℝ) (g : Space × Space → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ g
  nonneg : 0 ≤ C
  bound : ∀ r ≤ 14, ∀ y ξ, ‖iteratedFDeriv ℝ r
    (fun x : Space × Space ↦ g (x.1, J ξ • x.2)) (y, (J ξ)⁻¹ • ξ)‖ ≤ C * J ξ ^ s

namespace VanishCloseBandSumJets

variable {s s' C C' : ℝ} {g g' : Space × Space → ℝ}

private theorem dilated (hg : ContDiff ℝ ∞ g) (ξ : Space) :
    ContDiff ℝ ∞ (fun x : Space × Space ↦ g (x.1, J ξ • x.2)) :=
  hg.comp (contDiff_fst.prodMk (contDiff_const.fun_smul contDiff_snd))

theorem mul (hg : VanishCloseBandSumJets s C g) (hg' : VanishCloseBandSumJets s' C' g') :
    VanishCloseBandSumJets (s + s') (2 ^ 14 * (C * C')) (fun w ↦ g w * g' w) := by
  refine ⟨hg.smooth.mul hg'.smooth, by have := hg.nonneg; have := hg'.nonneg; positivity,
    fun r hr y ξ ↦ ?_⟩
  have hξ := japaneseBracket_pos ξ
  have hc := mul_nonneg hg.nonneg (Real.rpow_nonneg hξ.le s)
  have hc' := mul_nonneg hg'.nonneg (Real.rpow_nonneg hξ.le s')
  refine (graph_join_material_jets_mul (dilated hg.smooth ξ) (dilated hg'.smooth ξ) hc hc'
    (fun i hi ↦ hg.bound i (hi.trans hr) y ξ) (fun i hi ↦ hg'.bound i (hi.trans hr) y ξ)).trans ?_
  refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hr)
    (mul_nonneg hc hc')).trans_eq ?_
  rw [Real.rpow_add hξ]
  ring

theorem add (hg : VanishCloseBandSumJets s C g) (hg' : VanishCloseBandSumJets s C' g') :
    VanishCloseBandSumJets s (C + C') (fun w ↦ g w + g' w) := by
  refine ⟨hg.smooth.add hg'.smooth, add_nonneg hg.nonneg hg'.nonneg, fun r hr y ξ ↦ ?_⟩
  have h₁ := (dilated hg.smooth ξ).contDiffAt (x := (y, (J ξ)⁻¹ • ξ)) |>.of_le
    (by simp : (r : ℕ∞ω) ≤ ∞)
  have h₂ := (dilated hg'.smooth ξ).contDiffAt (x := (y, (J ξ)⁻¹ • ξ)) |>.of_le
    (by simp : (r : ℕ∞ω) ≤ ∞)
  have he : iteratedFDeriv ℝ r (fun x : Space × Space ↦
      g (x.1, J ξ • x.2) + g' (x.1, J ξ • x.2)) (y, (J ξ)⁻¹ • ξ) = _ :=
    iteratedFDeriv_add_apply h₁ h₂
  rw [he, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hg.bound r hr y ξ) (hg'.bound r hr y ξ))

theorem const_mul (hg : VanishCloseBandSumJets s C g) (c : ℝ) :
    VanishCloseBandSumJets s (|c| * C) (fun w ↦ c * g w) := by
  refine ⟨contDiff_const.mul hg.smooth, mul_nonneg (abs_nonneg _) hg.nonneg, fun r hr y ξ ↦ ?_⟩
  have h₁ := (dilated hg.smooth ξ).contDiffAt (x := (y, (J ξ)⁻¹ • ξ)) |>.of_le
    (by simp : (r : ℕ∞ω) ≤ ∞)
  have he : iteratedFDeriv ℝ r (fun x : Space × Space ↦ c * g (x.1, J ξ • x.2))
      (y, (J ξ)⁻¹ • ξ) = c • iteratedFDeriv ℝ r (fun x : Space × Space ↦ g (x.1, J ξ • x.2))
        (y, (J ξ)⁻¹ • ξ) := iteratedFDeriv_const_smul_apply (a := c) h₁
  rw [he, norm_smul, Real.norm_eq_abs, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hg.bound r hr y ξ) (abs_nonneg _)

theorem mono (hg : VanishCloseBandSumJets s C g) (h : C ≤ C') : VanishCloseBandSumJets s C' g :=
  ⟨hg.smooth, hg.nonneg.trans h, fun r hr y ξ ↦ (hg.bound r hr y ξ).trans
    (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (japaneseBracket_pos ξ).le _))⟩

theorem mono_order (hg : VanishCloseBandSumJets s C g) (h : s ≤ s') :
    VanishCloseBandSumJets s' C g :=
  ⟨hg.smooth, hg.nonneg, fun r hr y ξ ↦ (hg.bound r hr y ξ).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket ξ) h) hg.nonneg)⟩

theorem const (c : ℝ) : VanishCloseBandSumJets 0 |c| (fun _ ↦ c) := by
  refine ⟨contDiff_const, abs_nonneg _, fun r _ y ξ ↦ ?_⟩
  rw [Real.rpow_zero, mul_one]
  by_cases hr : r = 0
  · rw [hr, norm_iteratedFDeriv_zero, Real.norm_eq_abs]
  · rw [iteratedFDeriv_const_of_ne hr, Pi.zero_apply, norm_zero]
    exact abs_nonneg _

/-- The value of a symbol of order `s`. -/
theorem abs_le (hg : VanishCloseBandSumJets s C g) (y ξ : Space) : |g (y, ξ)| ≤ C * J ξ ^ s := by
  have h := hg.bound 0 (Nat.zero_le _) y ξ
  rwa [norm_iteratedFDeriv_zero, smul_inv_smul₀ (japaneseBracket_pos ξ).ne',
    Real.norm_eq_abs] at h

/-- A factor at most `P / (2 H²)` costs two orders on symbols which vanish for `H ⟨ξ⟩ < b₀`. -/
theorem time_factor (hg : VanishCloseBandSumJets s C g) {b₀ H c P : ℝ} (hb₀ : 0 < b₀) (hH : 0 < H)
    (hP : 0 ≤ P) (hc : |c| ≤ P / (2 * H ^ 2)) (hgH : ∀ y ξ, H * J ξ < b₀ → g (y, ξ) = 0) :
    VanishCloseBandSumJets (s + 2) (P / (2 * b₀ ^ 2) * C) (fun w ↦ c * g w) := by
  refine ⟨contDiff_const.mul hg.smooth, by have := hg.nonneg; positivity, fun r hr y ξ ↦ ?_⟩
  exact rapid_test_jets (f := fun p : PT ↦ g p.2) (H := fun _ ↦ H) (c := fun _ ↦ c) hb₀ (fun _ ↦ hH)
    hP (fun _ ↦ hc) hg.nonneg (fun _ ↦ hgH) (hg.smooth.comp contDiff_snd) (fun _ ↦ hg.bound) 0 r hr
    y ξ

/-- Cutoffs at a large frequency are of order zero, uniformly in the frequency. -/
theorem exists_cutoff {ζ : Space → ℝ} (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ) :
    ∃ C ≥ (0 : ℝ), ∀ ρ ∈ Ioc (0 : ℝ) 1, VanishCloseBandSumJets 0 C (fun w ↦ ζ (ρ • w.2)) := by
  let Φ (p : WeylPhaseAmbient × Space × Space) : ℝ := ζ p.2.2
  have hΦ : ContDiff ℝ ∞ Φ := hζ.comp (contDiff_snd.comp contDiff_snd)
  have hb (r : ℕ) : ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ r ζ x‖ ≤ C :=
    (hζ.continuous_iteratedFDeriv (by simp)).bounded_above_of_compact_support (hζc.iteratedFDeriv r)
  choose B hB using hb
  let L : WeylPhaseAmbient × Space × Space →L[ℝ] Space :=
    (ContinuousLinearMap.snd ℝ Space Space).comp
      (ContinuousLinearMap.snd ℝ WeylPhaseAmbient (Space × Space))
  have hL : ‖L‖ ≤ 1 := by
    refine L.opNorm_le_bound zero_le_one fun x ↦ ?_
    rw [one_mul]
    exact (norm_snd_le x.2).trans (norm_snd_le x)
  let C := ∑ r ∈ Finset.range 15, |B r|
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hΦC (r : ℕ) (hr : r ≤ 14) (x : WeylPhaseAmbient × Space × Space) :
      ‖iteratedFDeriv ℝ r Φ x‖ ≤ C := by
    have he : Φ = ζ ∘ L := rfl
    rw [he, L.iteratedFDeriv_comp_right hζ x (by simp)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)).trans ?_
    exact ((hB r _).trans (le_abs_self _)).trans (Finset.single_le_sum (f := fun r ↦ |B r|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)))
  obtain ⟨R₀, hR₀⟩ := hζc.isCompact.isBounded.subset_closedBall (0 : Space)
  let R := max R₀ 0
  have hR : 0 ≤ R := le_max_right _ _
  refine ⟨C * (R + 1) ^ 14, by positivity, fun ρ hρ ↦ ⟨hζ.comp (contDiff_const.fun_smul
    contDiff_snd), by positivity, fun r hr y ξ ↦ ?_⟩⟩
  rw [Real.rpow_zero, mul_one]
  exact fixed_dilated_jet_le hΦ hC hR hΦC (fun _ _ z hz ↦ image_eq_zero_of_notMem_tsupport (f := ζ)
      fun h ↦ by
    have h' := hR₀ h
    rw [Metric.mem_closedBall, dist_zero_right] at h'
    exact absurd (h'.trans (le_max_left _ _)) (not_le.mpr hz)) 0 hρ.1 hρ.2 hr y ξ

end VanishCloseBandSumJets

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  {S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g}

namespace VanishCloseBandSumCoefficients

variable {K : Set Space} {D κ K₀ : ℝ} (hS : S.VanishCloseBandSumCoefficients K D κ K₀)

include hS

/-- The metric root has order one, its reciprocal order minus one, its time derivative at a fixed
covector order one, and the material rate order zero, uniformly in the member and the time. -/
theorem exists_symbol_jets : ∃ A ≥ (0 : ℝ), ∀ m t,
    VanishCloseBandSumJets 1 A (fun w ↦ S.bandSumRoot m (t, w)) ∧
    VanishCloseBandSumJets (-1) A (fun w ↦ (S.bandSumRoot m (t, w))⁻¹) ∧
    VanishCloseBandSumJets 1 A (fun w ↦ deriv (fun r ↦ S.bandSumRoot m (r, w)) t) ∧
    VanishCloseBandSumJets 0 A (fun w ↦ graphJoinMaterialRate
      (fun i j x ↦ S.metric (S.σ m) i j (t, x))
      (fun i j x ↦ graphJoinMaterialMatrix (S.metric (S.σ m)) (S.drift (S.σ m)) i j (t, x))
        w.1 w.2) := by
  let β (a : ℕ × ℝ) (i j : Fin 3) (y : Space) := S.metric (S.σ a.1) i j (a.2, y)
  let μ (B : ℕ → FT → Space) (a : ℕ × ℝ) (i j : Fin 3) (y : Space) :=
    graphJoinMaterialMatrix (S.metric (S.σ a.1)) (B a.1) i j (a.2, y)
  have hβ (a : ℕ × ℝ) (i j : Fin 3) : ContDiff ℝ ∞ (β a i j) :=
    (hS.metric_smooth a.1 i j).comp (contDiff_const.prodMk contDiff_id)
  have hβj (a : ℕ × ℝ) := hS.metric_slice_jets a.1 a.2
  have hell (a : ℕ × ℝ) (y ξ : Space) := hS.metric_elliptic a.1 (a.2, y) ξ
  obtain ⟨hl, hl₀, L, hL, M, hM, hLj, hMj⟩ := exists_graph_join_metric_angular_normalized_jets β
    hS.const_pos hS.elliptic_pos hβ hβj hell
  have hrate (B : ℕ → FT → Space) (hB : ∀ m, ContDiff ℝ ∞ (B m))
      (hBj : ∀ m r, r ≤ 15 → ∀ z, ‖iteratedFDeriv ℝ r (B m) z‖ ≤ D) :
      ∃ R ≥ (0 : ℝ), ∀ a : ℕ × ℝ, VanishCloseBandSumJets 0 R
        (fun w ↦ graphJoinMaterialRate (β a) (μ B a) w.1 w.2) := by
    obtain ⟨C, hC, hm⟩ := exists_graph_join_material_matrix_jet_bound (fun m ↦ S.metric (S.σ m)) B
      hS.metric_smooth hB hS.const_pos.le (fun m i j r hr ↦ hS.metric_jets m i j r (by omega)) hBj
    obtain ⟨hr, R, hR, hRj⟩ := exists_graph_join_material_rate_normalized_jets β (μ B) hS.const_pos
      hS.elliptic_pos hC hβ (fun a i j ↦ (hm a.1 i j a.2).1) hβj (fun a i j ↦ (hm a.1 i j a.2).2) hell
    exact ⟨R, hR, fun a ↦ ⟨hr a, hR, fun r hr y ξ ↦ by
      rw [Real.rpow_zero, mul_one]
      exact hRj a r hr y ξ⟩⟩
  obtain ⟨R₁, hR₁, h₁⟩ := hrate (fun m ↦ S.drift (S.σ m)) hS.drift_smooth
    (fun m r hr ↦ hS.drift_jets m r (hr.trans (by norm_num)))
  obtain ⟨R₂, hR₂, h₂⟩ := hrate (fun _ _ ↦ 0) (fun _ ↦ contDiff_const) (fun _ r _ z ↦ by
    by_cases hn : r = 0
    · rw [hn, norm_iteratedFDeriv_zero, norm_zero]
      exact hS.const_pos.le
    · rw [iteratedFDeriv_const_of_ne hn, Pi.zero_apply, norm_zero]
      exact hS.const_pos.le)
  have hroot (a : ℕ × ℝ) : VanishCloseBandSumJets 1 L (fun w ↦ S.bandSumRoot a.1 (a.2, w)) :=
    ⟨hl a, hL, fun r hr y ξ ↦ by rw [Real.rpow_one]; exact hLj a r hr y ξ⟩
  have hinv (a : ℕ × ℝ) : VanishCloseBandSumJets (-1) M
      (fun w ↦ (S.bandSumRoot a.1 (a.2, w))⁻¹) :=
    ⟨(hl a).inv fun w ↦ (hl₀ a w.1 w.2).ne', hM, fun r hr y ξ ↦ by
      rw [Real.rpow_neg_one]
      exact hMj a r hr y ξ⟩
  let T := 2 ^ 14 * (R₂ * L)
  have htime (a : ℕ × ℝ) : VanishCloseBandSumJets 1 T
      (fun w ↦ deriv (fun r ↦ S.bandSumRoot a.1 (r, w)) a.2) := by
    have h := (h₂ a).mul (hroot a)
    rw [zero_add] at h
    have he : (fun w : Space × Space ↦ deriv (fun r ↦ S.bandSumRoot a.1 (r, w)) a.2) =
        fun w ↦ graphJoinMaterialRate (β a) (μ (fun _ _ ↦ 0) a) w.1 w.2 *
          S.bandSumRoot a.1 (a.2, w) := by
      funext w
      exact graph_join_metric_time_eq_rate_mul_root (S.metric (S.σ a.1)) (hS.metric_smooth a.1)
        (hS.metric_symm a.1) (hS.metric_nonneg a.1) a.2 w.1 w.2
    exact he ▸ h
  have hT : 0 ≤ T := by positivity
  let A := L + M + T + R₁
  refine ⟨A, by positivity, fun m t ↦ ⟨(hroot (m, t)).mono ?_, (hinv (m, t)).mono ?_,
    (htime (m, t)).mono ?_, (h₁ (m, t)).mono ?_⟩⟩
  all_goals dsimp only [A]; linarith only [hL, hM, hT, hR₁]

end VanishCloseBandSumCoefficients
end GraphJoinFailureSequence
end NLW
