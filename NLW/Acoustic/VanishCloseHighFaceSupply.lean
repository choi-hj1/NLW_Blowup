module

public import NLW.Acoustic.VanishCloseBandSumCoefficients
public import NLW.Acoustic.VanishCloseBandSumGenerators
public import NLW.Acoustic.VanishCloseHighFaceHigh
public import NLW.Acoustic.VanishCloseSymbolsSupport

import all NLW.Acoustic.GraphJoinSignedMaterialRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The hypotheses of the signed equation from the coefficients

Section 8.7, (8.13) on the face `k = ∞`: all hypotheses used for the field `high` follow from the
uniform bounds on the coefficients of the members, `VanishCloseBandSumCoefficients`, and from the
description of the coefficients by the symbols of the graph, `VanishCloseHighSymbols`, together with
the comparison metric and the support of the sign measures.

* `VanishCloseBandSumCoefficients.exists_highCoefficients`: the uniform jets of the one-jets.
* `VanishCloseBandSumCoefficients.highBackground`: the hypotheses of the finite-scale balance.
* `VanishCloseBandSumCoefficients.highModes`: the facts on the signed modes.
* `VanishCloseBandSumCoefficients.infiniteApprox_high`: the field `high`.
-/

public section

noncomputable section

open Asymptotics Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "RayR" => ResolvedRayPhase Space
local notation "Rad" => highCompactRadius (E := Space)
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

/-- The jets in the position of a directional derivative of a function on space-time. -/
private theorem slice_deriv_jet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {G : FT → V}
    (hG : ContDiff ℝ ∞ G) {D : ℝ} {n : ℕ} (hD : ∀ z, ‖iteratedFDeriv ℝ (n + 1) G z‖ ≤ D) {v : FT}
    (hv : ‖v‖ ≤ 1) (t : ℝ) (y : Space) :
    ‖iteratedFDeriv ℝ n (fun x : Space ↦ fderiv ℝ G (t, x) v) y‖ ≤ D := by
  have hD₀ : 0 ≤ D := (norm_nonneg _).trans (hD 0)
  have hd : ContDiff ℝ ∞ (fderiv ℝ G) := hG.fderiv_right (by simp)
  let E : (FT →L[ℝ] V) →L[ℝ] V := ContinuousLinearMap.apply ℝ V v
  have h₁ : ContDiff ℝ ∞ fun z ↦ fderiv ℝ G z v := hd.clm_apply contDiff_const
  have hz (z : FT) : ‖iteratedFDeriv ℝ n (fun z ↦ fderiv ℝ G z v) z‖ ≤ D := by
    have h := norm_iteratedFDeriv_clm_apply_const (c := v) (n := n) hd.contDiffAt (x := z)
      (by exact_mod_cast le_top)
    refine h.trans ?_
    rw [norm_iteratedFDeriv_fderiv]
    exact (mul_le_of_le_one_left (norm_nonneg _) hv).trans (hD z)
  have hs := (ContinuousLinearMap.inr ℝ ℝ Space).iteratedFDeriv_comp_right
    (f := fun z ↦ fderiv ℝ G ((t, 0) + z) v) (h₁.comp (contDiff_const.add contDiff_id)) y
      (i := n) (by exact_mod_cast le_top)
  have he : (fun z ↦ fderiv ℝ G ((t, 0) + z) v) ∘ ContinuousLinearMap.inr ℝ ℝ Space =
      fun x : Space ↦ fderiv ℝ G (t, x) v := by
    funext x
    change fderiv ℝ G ((t, 0) + (0, x)) v = _
    rw [Prod.mk_add_mk, add_zero, zero_add]
  rw [he] at hs
  rw [hs]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := fun z ↦ fderiv ℝ G z v) n (t, 0),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
    (ContinuousLinearMap.norm_inr_le_one ℝ ℝ Space))).trans (hz _)

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a₀ outer : ℝ} {ho : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  {S : GraphJoinFailureSequence δ h₀ c₀ c₁ a₀ outer ho rate L₁ L₂ Bcomp F g}

namespace VanishCloseBandSumCoefficients

variable {K : Set Space} {D κ K₀ : ℝ} (hS : S.VanishCloseBandSumCoefficients K D κ K₀)

include hS

/-- The one-jets of the coefficients have fourteen uniform jets in the position. -/
theorem exists_highCoefficients {R : ℝ} {L : GraphJoinPlateauLimitSymbols R}
    (hL : S.VanishCloseHighSymbols L) :
    ∃ M ≥ (0 : ℝ), S.VanishCloseHighCoefficients L M κ := by
  let A := ℕ × ℝ × Space
  let e (a : A) : Space := a.2.2
  have hone (v : Space) (hv : ‖v‖ ≤ 1) : ‖((0 : ℝ), v)‖ ≤ 1 :=
    norm_prod_le_iff.mpr ⟨by rw [norm_zero]; exact zero_le_one, hv⟩
  have heb (k : Fin 3) : ‖EuclideanSpace.basisFun (Fin 3) ℝ k‖ ≤ 1 :=
    ((EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one k).le
  have htime : ‖((1 : ℝ), (0 : Space))‖ ≤ 1 :=
    norm_prod_le_iff.mpr ⟨norm_one.le, by rw [norm_zero]; exact zero_le_one⟩
  have hclose {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : A → Space → V}
      (hf : ∀ a, ContDiff ℝ ∞ (f a)) (hb : ∀ a, ∀ n ≤ 14, ‖iteratedFDeriv ℝ n (f a) (e a)‖ ≤ D) :
      LowPreJetClose (⊤ : Filter A) 14 e f f :=
    .refl (fun a ↦ ((hf a).of_le (by simp)).contDiffAt) fun k hk ↦
      IsBigO.of_bound D (.of_forall fun a ↦ by
        rw [norm_one, mul_one]
        exact hb a k hk)
  have hpos (t : ℝ) : ContDiff ℝ ∞ fun x : Space ↦ (t, x) := contDiff_const.prodMk contDiff_id
  have hsm (m : ℕ) (i j : Fin 3) := hS.metric_smooth m i j
  have hj₁ : LowPreJetClose (⊤ : Filter A) 14 e (fun a x i j ↦ S.metric (S.σ a.1) i j (a.2.1, x))
      fun a x i j ↦ S.metric (S.σ a.1) i j (a.2.1, x) := .pi fun i ↦ .pi fun j ↦ hclose
    (fun a ↦ (hsm a.1 i j).comp (hpos a.2.1))
    fun a n hn ↦ hS.metric_slice_jets a.1 a.2.1 i j n (hn.trans (by norm_num)) a.2.2
  have hd {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {G : ℕ → FT → V}
      (hG : ∀ m, ContDiff ℝ ∞ (G m))
      (hD : ∀ m r, r ≤ 30 → ∀ z, ‖iteratedFDeriv ℝ r (G m) z‖ ≤ D) {v : FT} (hv : ‖v‖ ≤ 1) :
      LowPreJetClose (⊤ : Filter A) 14 e (fun a x ↦ fderiv ℝ (G a.1) (a.2.1, x) v)
        fun a x ↦ fderiv ℝ (G a.1) (a.2.1, x) v := hclose
    (fun a ↦ (((hG a.1).fderiv_right (m := ∞) (by simp)).comp (hpos a.2.1)).clm_apply
      contDiff_const)
    fun a n hn ↦ slice_deriv_jet (hG a.1) (hD a.1 (n + 1) (by omega)) hv a.2.1 a.2.2
  have hj₂ : LowPreJetClose (⊤ : Filter A) 14 e (fun a x k i j ↦ fderiv ℝ (S.metric (S.σ a.1) i j)
      (a.2.1, x) (0, EuclideanSpace.basisFun (Fin 3) ℝ k)) fun a x k i j ↦
        fderiv ℝ (S.metric (S.σ a.1) i j) (a.2.1, x) (0, EuclideanSpace.basisFun (Fin 3) ℝ k) :=
    .pi fun k ↦ .pi fun i ↦ .pi fun j ↦ hd (fun m ↦ hsm m i j)
      (fun m r hr z ↦ hS.metric_jets m i j r hr z) (hone _ (heb k))
  have hj₃ : LowPreJetClose (⊤ : Filter A) 14 e (fun a x i j ↦ fderiv ℝ (S.metric (S.σ a.1) i j)
      (a.2.1, x) (1, 0)) fun a x i j ↦ fderiv ℝ (S.metric (S.σ a.1) i j) (a.2.1, x) (1, 0) :=
    .pi fun i ↦ .pi fun j ↦ hd (fun m ↦ hsm m i j) (fun m r hr z ↦ hS.metric_jets m i j r hr z)
      htime
  have hj₄ : LowPreJetClose (⊤ : Filter A) 14 e (fun a x ↦ S.drift (S.σ a.1) (a.2.1, x))
      fun a x ↦ S.drift (S.σ a.1) (a.2.1, x) := hclose
    (fun a ↦ (hS.drift_smooth a.1).comp (hpos a.2.1)) fun a n hn ↦
      (norm_graph_join_material_slice_jet (hS.drift_smooth a.1) (hS.drift_jets a.1) a.2.1).2 n
        (hn.trans (by norm_num)) a.2.2
  have hj₅ : LowPreJetClose (⊤ : Filter A) 14 e (fun a x k ↦ fderiv ℝ (S.drift (S.σ a.1)) (a.2.1, x)
      (0, EuclideanSpace.basisFun (Fin 3) ℝ k)) fun a x k ↦ fderiv ℝ (S.drift (S.σ a.1)) (a.2.1, x)
        (0, EuclideanSpace.basisFun (Fin 3) ℝ k) :=
    .pi fun k ↦ hd hS.drift_smooth hS.drift_jets (hone _ (heb k))
  have h := (hj₁.prodMk (hj₂.prodMk (hj₃.prodMk (hj₄.prodMk hj₅)))).bounded
  choose C hC using fun n : Fin 15 ↦ isBigO_top.1 (h n (Nat.le_of_lt_succ n.2))
  refine ⟨∑ n, max (C n) 0, Finset.sum_nonneg fun n _ ↦ le_max_right _ _, hL, hS.metric_smooth,
    hS.drift_smooth, hS.metric_symm, hS.metric_elliptic, fun m t _ n hn y ↦ ?_⟩
  have h₁ := hC ⟨n, Nat.lt_succ_of_le hn⟩ (m, t, y)
  rw [norm_one, mul_one] at h₁
  exact h₁.trans ((le_max_left _ _).trans (Finset.single_le_sum (f := fun n ↦ max (C n) 0)
    (fun n _ ↦ le_max_right _ _) (Finset.mem_univ _)))

/-- The hypotheses of the finite-scale balance, when `K` contains the ball of the extraction. -/
theorem highBackground (hK : closedBall (0 : Space) (outer + 1) ⊆ K) :
    S.VanishCloseHighBackground K := by
  obtain ⟨A, -, hA⟩ := hS.exists_generator_bounds
  refine ⟨hS.isCompact, hS.exists_exterior, hK, ⟨K₀, hS.energy⟩, hS.metric_exterior,
    ⟨D, hS.const_pos, hS.metric_slice_jets⟩, hS.drift_exterior, ⟨D, hS.const_pos.le,
      fun m i t r hr y ↦ hS.drift_slice_jets m i t r (hr.trans (by norm_num)) y⟩, ⟨A, fun m t ↦ ?_⟩,
    hS.rapid_smooth, hS.slow_smooth, hS.exists_perturbation, fun m ↦ ⟨D, hS.const_pos,
      hS.metric_jets m⟩⟩
  obtain ⟨-, -, -, ⟨W, h₀, h₁, h₂⟩, -⟩ := hA m t
  have hp (x : Space) (s : ℝ) : 0 ≤ japaneseBracket x ^ s :=
    Real.rpow_nonneg (japaneseBracket_pos x).le _
  exact ⟨⟨W.measurable, W.contDiff, A, A, A,
    fun z x ↦ (W.norm_le z x).trans (mul_le_mul_of_nonneg_right h₀ (hp x _)),
    fun z x ↦ (W.norm_fderiv_le z x).trans (mul_le_mul_of_nonneg_right h₁ (hp x _)),
    fun z x ↦ (W.norm_second_fderiv_le z x).trans (mul_le_mul_of_nonneg_right h₂ (hp x _))⟩,
    rfl, rfl, rfl⟩

/-- The facts on the signed modes. The comparison metric is smooth and elliptic, and the sign measures
are carried by the ball of the tests, as in `ae_norm_le_of_metric_bounds`. -/
theorem highModes {κc : ℝ} (hκc : 0 < κc) (hB : ContDiff ℝ ∞ Bcomp)
    (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, κc * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (p, y) x))
    (hball : ∀ᵐ x ∂(S.μPlus + S.μMinus), ‖x.val.2.1‖ ≤ outer) : S.VanishCloseHighModes κc := by
  obtain ⟨A, hA₀, hA⟩ := hS.exists_generator_bounds
  refine ⟨hκc, hB, hell, fun m ↦ ?_, fun plus m ↦ (hS.mode_free plus).1 m,
    fun plus ↦ (hS.mode_free plus).2, S.vanishClose_ae_unit_direction, hball⟩
  refine S.measurable_memLp_signedReadoutFields m (hS.metric_smooth m) (hS.drift_smooth m) hA₀
    fun t z ξ ↦ ?_
  obtain ⟨-, ⟨W, h₀, -, -⟩, -⟩ := hA m t
  have h := W.norm_le z ξ
  rw [Real.rpow_one] at h
  exact h.trans (mul_le_mul_of_nonneg_right h₀ (japaneseBracket_pos ξ).le)

/-- Section 8.7, (8.13) on the face `k = ∞`: the field `high` of `VanishCloseInfiniteBalances` for
the failure sequence, for every factor `τ > 0` between the slot and the relative magnitude, the
damping `δ` and the shift `cStar`. The hypotheses are the uniform bounds on the coefficients of the
members, their description by the symbols of the graph, which have only two derivatives, the
comparison metric of the extraction, and the support of the sign measures in the ball of the tests.
-/
theorem infiniteApprox_high {L : GraphJoinPlateauLimitSymbols (outer + 1)}
    (hL : S.VanishCloseHighSymbols L) {κc : ℝ} (hκc : 0 < κc) (hB : ContDiff ℝ ∞ Bcomp)
    (hell : ∀ p ∈ weylPhaseTorus, ∀ y x, κc * ‖x‖ ^ 2 ≤ inner ℝ x (Bcomp (p, y) x))
    (hball : ∀ᵐ x ∂(S.μPlus + S.μMinus), ‖x.val.2.1‖ ≤ outer) {τ : ℝ} (hτ : 0 < τ) {f : RayR → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (hfs : tsupport f ⊆ {x | 0 < Rad x}) :
    S.VanishCloseInfiniteApprox fun x ↦ graphJoinCurrentReadoutMatrix
      (vanishCloseHighTransport L δ S.cStar f (S.vanishCloseInfiniteState L τ x) 0)
      (vanishCloseHighTransport L δ S.cStar f (S.vanishCloseInfiniteState L τ x) 1 -
        vanishCloseHighTransport L δ S.cStar f (S.vanishCloseInfiniteState L τ x) 0) := by
  have hS' := hS.mono (hS.isCompact.union (isCompact_closedBall (0 : Space) (outer + 1)))
    subset_union_left
  obtain ⟨M, hM, hco⟩ := hS'.exists_highCoefficients hL
  exact S.vanishCloseInfiniteApprox_high hco (hS'.highModes hκc hB hell hball)
    (hS'.highBackground subset_union_right) hS.damping_pos hS.shift_nonneg hS.elliptic_pos hM hτ
      hf hfc hfs

end VanishCloseBandSumCoefficients

end GraphJoinFailureSequence

end NLW
