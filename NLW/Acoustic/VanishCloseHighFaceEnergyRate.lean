module

public import NLW.Acoustic.VanishCloseHighFaceEnergyCorrection

import all NLW.Acoustic.GraphJoinSignedMaterialRate
import all NLW.Acoustic.LogFacePlateauRows
import all NLW.Acoustic.VanishCloseBandSumBalance
import all NLW.Acoustic.VanishCloseBandSumJets
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The time derivative of the material rate

Section 8.8, Lemma 8.13: in the lower matrix the material rate acts on the displacement and the
shift on the velocity. To replace the two by the average one pairs the state with the off-diagonal
test `Q r / λ_b`, whose time derivative contains that of the rate. The material matrix is affine in
the metric and in the drift, so its time derivative is a combination of material matrices.

* `materialMatrix_time`: the time derivative of the material matrix.
* `VanishCloseBandSumCoefficients.exists_rate_time_jets`: the time derivative of the rate has order zero.
* `VanishCloseHighGain.mul_rate`: a test times the rate is again a test.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "PT" => ℝ × Space × Space
local notation "J" => japaneseBracket

section Matrix

variable {b : Fin 3 → Fin 3 → FT → ℝ} {B : FT → Space}

/-- The time derivative of a function on space-time. -/
private def timeD {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : FT → E) (z : FT) : E :=
  fderiv ℝ f z (1, 0)

private theorem hasDerivAt_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : FT → E}
    (hf : ContDiff ℝ ∞ f) (t : ℝ) (y : Space) : HasDerivAt (fun s ↦ f (s, y)) (timeD f (t, y)) t :=
  ((hf.differentiable (by simp) (t, y)).hasFDerivAt).comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t y))

private theorem contDiff_timeD {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : FT → E}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (timeD f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

/-- The derivative in time of a directional derivative. -/
private theorem hasDerivAt_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : FT → E}
    (hf : ContDiff ℝ ∞ f) {v : ℝ → FT} {v' : FT} {t : ℝ} (hv : HasDerivAt v v' t) (y : Space) :
    HasDerivAt (fun s ↦ fderiv ℝ f (s, y) (v s))
      (fderiv ℝ (timeD f) (t, y) (v t) + fderiv ℝ f (t, y) v') t := by
  have hD : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have h₁ := hasDerivAt_time hD t y
  refine (h₁.clm_apply hv).congr_deriv ?_
  congr 1
  have hs : IsSymmSndFDerivAt ℝ f (t, y) := hf.contDiffAt.isSymmSndFDerivAt (by simp)
  have h₂ : fderiv ℝ (timeD f) (t, y) = (ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : Space))).comp
      (fderiv ℝ (fderiv ℝ f) (t, y)) :=
    ((ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : Space))).hasFDerivAt.comp (t, y)
      (hD.differentiable (by simp) (t, y)).hasFDerivAt).fderiv
  rw [h₂]
  exact hs _ _

/-- The material matrix is affine in the metric and in the drift: its time derivative is a combination of
material matrices. -/
theorem materialMatrix_time (hb : ∀ i j, ContDiff ℝ ∞ (b i j)) (hB : ContDiff ℝ ∞ B) (i j : Fin 3)
    (t : ℝ) (y : Space) :
    HasDerivAt (fun s ↦ graphJoinMaterialMatrix b B i j (s, y))
      (graphJoinMaterialMatrix (fun i j z ↦ fderiv ℝ (b i j) z (1, 0)) B i j (t, y) +
        graphJoinMaterialMatrix b (fun z ↦ fderiv ℝ B z (1, 0)) i j (t, y) -
          graphJoinMaterialMatrix b (fun _ ↦ 0) i j (t, y)) t := by
  have h₁ := (hasDerivAt_fderiv (hb i j) ((hasDerivAt_const t (1 : ℝ)).prodMk
    (hasDerivAt_time hB t y)) y).const_mul (1 / 2 : ℝ)
  have h₂ (k : Fin 3) := (hasDerivAt_time (hb k i) t y).fun_mul
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) j).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_fderiv hB (hasDerivAt_const t ((0 : ℝ), EuclideanSpace.basisFun (Fin 3) ℝ k)) y))
  refine (h₁.sub (HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦ h₂ k)).congr_deriv ?_
  have hz : ((1 : ℝ), fderiv ℝ B (t, y) (1, 0)) = (1, 0) + (0, fderiv ℝ B (t, y) (1, 0)) := by
    rw [Prod.mk_add_mk, add_zero, zero_add]
  have hc (k : Fin 3) : (fderiv ℝ (fun _ : FT ↦ (0 : Space)) (t, y)
      (0, EuclideanSpace.basisFun (Fin 3) ℝ k)) j = 0 := by
    rw [fderiv_const_apply]
    rfl
  simp only [graphJoinMaterialMatrix, hc, mul_zero, Finset.sum_const_zero, sub_zero, hz, map_add,
    map_zero, add_zero, Finset.sum_add_distrib]
  change 1 / 2 * (fderiv ℝ (timeD (b i j)) (t, y) (1, B (t, y)) + fderiv ℝ (b i j) (t, y) (0, timeD B (t, y))) -
    ((∑ k, timeD (b k i) (t, y) * (fderiv ℝ B (t, y) (0, EuclideanSpace.basisFun (Fin 3) ℝ k)) j) +
      ∑ k, b k i (t, y) * (fderiv ℝ (timeD B) (t, y) (0, EuclideanSpace.basisFun (Fin 3) ℝ k)) j) =
    1 / 2 * fderiv ℝ (timeD (b i j)) (t, y) (1, B (t, y)) -
      (∑ k, timeD (b k i) (t, y) * (fderiv ℝ B (t, y) (0, EuclideanSpace.basisFun (Fin 3) ℝ k)) j) +
    (1 / 2 * (fderiv ℝ (b i j) (t, y) (1, 0) + fderiv ℝ (b i j) (t, y) (0, timeD B (t, y))) -
      ∑ k, b k i (t, y) * (fderiv ℝ (timeD B) (t, y) (0, EuclideanSpace.basisFun (Fin 3) ℝ k)) j) -
    1 / 2 * fderiv ℝ (b i j) (t, y) (1, 0)
  ring

end Matrix

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a₀ outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  {S : GraphJoinFailureSequence δ h₀ c₀ c₁ a₀ outer houter rate L₁ L₂ Bcomp F g}

namespace VanishCloseBandSumCoefficients

variable {K : Set Space} {Db κ K₀ : ℝ} (hS : S.VanishCloseBandSumCoefficients K Db κ K₀)

include hS

/-- The material rate and its time derivative at a fixed radian covector have order zero. -/
theorem exists_rate_time_jets : ∃ C ≥ (0 : ℝ), ∀ m t,
    VanishCloseBandSumJets 0 C (fun w ↦ S.highMaterialRate m (t, w)) ∧
      VanishCloseBandSumJets 0 C (fun w ↦ deriv (fun r ↦ S.highMaterialRate m (r, w)) t) := by
  let β (a : ℕ × ℝ) (i j : Fin 3) (y : Space) := S.metric (S.σ a.1) i j (a.2, y)
  let μ (b : ℕ → Fin 3 → Fin 3 → FT → ℝ) (B : ℕ → FT → Space) (a : ℕ × ℝ) (i j : Fin 3) (y : Space) :=
    graphJoinMaterialMatrix (b a.1) (B a.1) i j (a.2, y)
  have hβ (a : ℕ × ℝ) (i j : Fin 3) : ContDiff ℝ ∞ (β a i j) :=
    (hS.metric_smooth a.1 i j).comp (contDiff_const.prodMk contDiff_id)
  have hrate (b : ℕ → Fin 3 → Fin 3 → FT → ℝ) (B : ℕ → FT → Space)
      (hb : ∀ m i j, ContDiff ℝ ∞ (b m i j)) (hB : ∀ m, ContDiff ℝ ∞ (B m))
      (hbj : ∀ m i j r, r ≤ 15 → ∀ z, ‖iteratedFDeriv ℝ r (b m i j) z‖ ≤ Db)
      (hBj : ∀ m r, r ≤ 15 → ∀ z, ‖iteratedFDeriv ℝ r (B m) z‖ ≤ Db) :
      ∃ R ≥ (0 : ℝ), ∀ a : ℕ × ℝ, VanishCloseBandSumJets 0 R
        (fun w ↦ graphJoinMaterialRate (β a) (μ b B a) w.1 w.2) := by
    obtain ⟨C, hC, hm⟩ := exists_graph_join_material_matrix_jet_bound b B hb hB hS.const_pos.le hbj hBj
    obtain ⟨hr, R, hR, hRj⟩ := exists_graph_join_material_rate_normalized_jets β (μ b B) hS.const_pos
      hS.elliptic_pos hC hβ (fun a i j ↦ (hm a.1 i j a.2).1)
      (fun a i j r hr y ↦ hS.metric_slice_jets a.1 a.2 i j r hr y) (fun a i j ↦ (hm a.1 i j a.2).2)
      (fun a y ξ ↦ hS.metric_elliptic a.1 (a.2, y) ξ)
    exact ⟨R, hR, fun a ↦ ⟨hr a, hR, fun r hr y ξ ↦ by
      rw [Real.rpow_zero, mul_one]
      exact hRj a r hr y ξ⟩⟩
  have hb := hS.metric_smooth
  have hB := hS.drift_smooth
  have ht : ‖((1, 0) : FT)‖ ≤ 1 := by simp
  have hbt (m : ℕ) (i j : Fin 3) := graph_join_material_directional_jets (N := 29) (hb m i j) ht
    hS.const_pos.le fun r hr z ↦ hS.metric_jets m i j r hr z
  have hBt (m : ℕ) := graph_join_material_directional_jets (N := 29) (hB m) ht hS.const_pos.le
    fun r hr z ↦ hS.drift_jets m r hr z
  have hbj (m : ℕ) (i j : Fin 3) (r : ℕ) (hr : r ≤ 15) (z : FT) :=
    hS.metric_jets m i j r (hr.trans (by norm_num)) z
  have hBj (m r : ℕ) (hr : r ≤ 15) (z : FT) := hS.drift_jets m r (hr.trans (by norm_num)) z
  obtain ⟨R₀, hR₀, h₀⟩ := hrate (fun m ↦ S.metric (S.σ m)) (fun m ↦ S.drift (S.σ m)) hb hB hbj hBj
  obtain ⟨R₁, hR₁, h₁⟩ := hrate (fun m i j z ↦ fderiv ℝ (S.metric (S.σ m) i j) z (1, 0))
    (fun m ↦ S.drift (S.σ m)) (fun m i j ↦ (hbt m i j).1) hB
    (fun m i j r hr z ↦ (hbt m i j).2 r (hr.trans (by norm_num)) z) hBj
  obtain ⟨R₂, hR₂, h₂⟩ := hrate (fun m ↦ S.metric (S.σ m))
    (fun m z ↦ fderiv ℝ (S.drift (S.σ m)) z (1, 0)) hb (fun m ↦ (hBt m).1) hbj
    (fun m r hr z ↦ (hBt m).2 r (hr.trans (by norm_num)) z)
  obtain ⟨R₃, hR₃, h₃⟩ := hrate (fun m ↦ S.metric (S.σ m)) (fun _ _ ↦ 0) hb (fun _ ↦ contDiff_const) hbj
    (fun _ r _ z ↦ by
      by_cases hn : r = 0
      · rw [hn, norm_iteratedFDeriv_zero, norm_zero]
        exact hS.const_pos.le
      · rw [iteratedFDeriv_const_of_ne hn, Pi.zero_apply, norm_zero]
        exact hS.const_pos.le)
  obtain ⟨A, hA, hj⟩ := hS.exists_symbol_jets
  let C := (R₁ + R₂) + (|-1| * R₃ + |-2| * (2 ^ 14 * (R₀ * (2 ^ 14 * (A * A)))))
  have hC : 0 ≤ C := by positivity
  refine ⟨R₀ + C, by positivity, fun m t ↦ ⟨(h₀ (m, t)).mono (le_add_of_nonneg_right hC), ?_⟩⟩
  obtain ⟨-, i₂, i₃, -⟩ := hj m t
  have i₄ := i₃.mul i₂
  rw [add_neg_cancel] at i₄
  have i₅ := (h₀ (m, t)).mul i₄
  rw [add_zero] at i₅
  have h := ((h₁ (m, t)).add (h₂ (m, t))).add (((h₃ (m, t)).const_mul (-1)).add (i₅.const_mul (-2)))
  have he : (fun w : Space × Space ↦ deriv (fun r ↦ S.highMaterialRate m (r, w)) t) = fun w ↦
      (graphJoinMaterialRate (β (m, t)) (μ (fun m i j z ↦ fderiv ℝ (S.metric (S.σ m) i j) z (1, 0))
          (fun m ↦ S.drift (S.σ m)) (m, t)) w.1 w.2 +
        graphJoinMaterialRate (β (m, t)) (μ (fun m ↦ S.metric (S.σ m))
          (fun m z ↦ fderiv ℝ (S.drift (S.σ m)) z (1, 0)) (m, t)) w.1 w.2) +
      (-1 * graphJoinMaterialRate (β (m, t)) (μ (fun m ↦ S.metric (S.σ m)) (fun _ _ ↦ 0) (m, t)) w.1 w.2 +
        -2 * (graphJoinMaterialRate (β (m, t)) (μ (fun m ↦ S.metric (S.σ m)) (fun m ↦ S.drift (S.σ m))
          (m, t)) w.1 w.2 * (deriv (fun r ↦ S.bandSumRoot m (r, w)) t * (S.bandSumRoot m (t, w))⁻¹))) := by
    funext w
    have hr := hS.root_pos m (t, w)
    have hd : HasDerivAt (fun r ↦ S.bandSumRoot m (r, w)) (deriv (fun r ↦ S.bandSumRoot m (r, w)) t) t :=
      ((((hS.contDiff_root m).comp (contDiff_id.prodMk contDiff_const)).differentiable
        (by simp)) t).hasDerivAt
    have hn := HasDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ HasDerivAt.fun_sum
      fun j (_ : j ∈ Finset.univ) ↦ (materialMatrix_time (b := S.metric (S.σ m)) (B := S.drift (S.σ m))
        (hb m) (hB m) i j t w.1).mul_const (w.2 i * w.2 j)
    have hq := hn.fun_div (hd.fun_pow 2) (pow_ne_zero 2 hr.ne')
    refine (hq.congr_deriv ?_).deriv
    let N (b : Fin 3 → Fin 3 → FT → ℝ) (B : FT → Space) : ℝ :=
      ∑ i, ∑ j, graphJoinMaterialMatrix b B i j (t, w.1) * (w.2 i * w.2 j)
    have hs : (∑ i, ∑ j, (graphJoinMaterialMatrix (fun i j z ↦ fderiv ℝ (S.metric (S.σ m) i j) z (1, 0))
        (S.drift (S.σ m)) i j (t, w.1) + graphJoinMaterialMatrix (S.metric (S.σ m))
          (fun z ↦ fderiv ℝ (S.drift (S.σ m)) z (1, 0)) i j (t, w.1) -
            graphJoinMaterialMatrix (S.metric (S.σ m)) (fun _ ↦ 0) i j (t, w.1)) * (w.2 i * w.2 j)) =
        N (fun i j z ↦ fderiv ℝ (S.metric (S.σ m) i j) z (1, 0)) (S.drift (S.σ m)) +
          N (S.metric (S.σ m)) (fun z ↦ fderiv ℝ (S.drift (S.σ m)) z (1, 0)) -
            N (S.metric (S.σ m)) (fun _ ↦ 0) := by
      simp only [N, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [hs]
    change (_ * S.bandSumRoot m (t, w) ^ 2 - N (S.metric (S.σ m)) (S.drift (S.σ m)) * _) / _ =
      (N _ _ / S.bandSumRoot m (t, w) ^ 2 + N _ _ / S.bandSumRoot m (t, w) ^ 2) +
        (-1 * (N _ _ / S.bandSumRoot m (t, w) ^ 2) + -2 * (N _ _ / S.bandSumRoot m (t, w) ^ 2 * _))
    field_simp
    ring
  rw [he]
  exact h.mono (le_add_of_nonneg_left hR₀)

end VanishCloseBandSumCoefficients

/-- A test times the material rate is again a test, with the time derivative from the product rule. -/
theorem VanishCloseHighGain.mul_rate {K : Set Space} {Db κ K₀ : ℝ} {a k₀ : ℝ} {μ : ℕ → ℝ}
    {q q' : ℕ → PT → ℝ} (hq : S.VanishCloseHighGain K a k₀ μ q q')
    (hS : S.VanishCloseBandSumCoefficients K Db κ K₀) :
    S.VanishCloseHighGain K a k₀ μ (fun m p ↦ S.highMaterialRate m p * q m p) (fun m p ↦
      vanishCloseBandSumTime (S.highMaterialRate m) p * q m p + S.highMaterialRate m p * q' m p) := by
  obtain ⟨C, hC, hr⟩ := hS.exists_rate_time_jets
  have hrs (m : ℕ) : ContDiff ℝ ∞ (S.highMaterialRate m) := hS.contDiff_materialRate m
  have hts (m : ℕ) := contDiff_vanishCloseBandSumTime (hrs m)
  have hslice {f : ℕ → PT → ℝ} (hf : VanishCloseBandSumSymbol K 0 f) : ∃ A ≥ (0 : ℝ), ∀ m t,
      VanishCloseBandSumJets 0 A (fun w ↦ f m (t, w)) := by
    obtain ⟨A, hA, hj⟩ := hf.jets
    exact ⟨A, hA, fun m t ↦ ⟨(hf.smooth m).comp (contDiff_const.prodMk contDiff_id), hA,
      fun r hr y ξ ↦ hj m t r hr y ξ⟩⟩
  obtain ⟨A, hA, hj⟩ := hslice hq.symbol
  obtain ⟨A', hA', hj'⟩ := hslice hq.symbol'
  have htime (m : ℕ) (t : ℝ) : (fun w ↦ vanishCloseBandSumTime (S.highMaterialRate m) (t, w)) =
      fun w ↦ deriv (fun r ↦ S.highMaterialRate m (r, w)) t :=
    funext fun w ↦ vanishCloseBandSumTime_eq_deriv (hrs m).contDiffAt
  refine ⟨⟨fun m ↦ (hrs m).mul (hq.symbol.smooth m), fun m ↦ (hq.symbol.compact m).mul_left,
      fun m t y ξ hy ↦ ?_, 2 ^ 14 * (C * A), by positivity, fun m t r hr' y ξ ↦ ?_⟩,
    ⟨fun m ↦ ((hts m).mul (hq.symbol.smooth m)).add ((hrs m).mul (hq.symbol'.smooth m)),
      fun m ↦ ((hq.symbol.compact m).mul_left).add ((hq.symbol'.compact m).mul_left),
      fun m t y ξ hy ↦ ?_, 2 ^ 14 * (C * A) + 2 ^ 14 * (C * A'), by positivity, fun m t r hr' y ξ ↦ ?_⟩,
    fun m t y ξ h ↦ ?_, hq.floor, hq.tendsto, ?_, fun m t w h ↦ hq.support m t w ?_⟩
  · rw [hq.symbol.exterior m t y ξ hy, mul_zero]
  · have h := ((hr m t).1.mul (hj m t)).bound r hr' y ξ
    rwa [add_zero] at h
  · rw [hq.symbol.exterior m t y ξ hy, hq.symbol'.exterior m t y ξ hy, mul_zero, mul_zero, add_zero]
  · have h₁ := (hr m t).2
    rw [← htime] at h₁
    have h := ((h₁.mul (hj m t)).add ((hr m t).1.mul (hj' m t))).bound r hr' y ξ
    rwa [add_zero] at h
  · rw [hq.low m t y ξ h, mul_zero]
  · filter_upwards [hq.time] with m hm t ht w
    have h₁ : HasDerivAt (fun s ↦ S.highMaterialRate m (s, w))
        (vanishCloseBandSumTime (S.highMaterialRate m) (t, w)) t := by
      rw [vanishCloseBandSumTime_eq_deriv (hrs m).contDiffAt]
      exact ((((hrs m).comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)) t).hasDerivAt
    exact h₁.fun_mul (hm t ht w)
  · by_contra hn
    push Not at hn
    simp only [hn.1, hn.2, mul_zero, add_zero, ne_eq, not_true_eq_false, or_self] at h

end GraphJoinFailureSequence
end NLW
