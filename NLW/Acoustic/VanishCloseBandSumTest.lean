module

public import NLW.Acoustic.VanishCloseBandSumProbe
public import NLW.Acoustic.VanishCloseBandSumTruncate

import all NLW.Acoustic.LogFaceActualBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Tests for the balances of the failure sequence

Section 8.9: the tests in the proofs of Lemma 8.14 and (8.14) are products of functions which are
smooth in time at small scales and have a fixed order in the covector. With the cutoffs in time and
at a large frequency they become admissible symbols, and the time derivative of a test pairs with
the state as the test of the time derivative.

* `GraphJoinFailureSequence.VanishCloseBandSumRegular`: functions of a given order at the scales
  less than `e⁻¹`, with sums, products and time derivatives.
* `GraphJoinFailureSequence.bandSumCut`: the truncated test.
* `GraphJoinFailureSequence.VanishCloseBandSumRegular.symbol_cut`: it is an admissible symbol.
* `GraphJoinFailureSequence.VanishCloseBandSumRegular.pairing_time_cut`: its time derivative.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "PT" => ℝ × Space × Space
local notation "J" => japaneseBracket
local notation "Pair" => vanishCloseBandSumPairing

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)

/-- Sequences of functions which, at the times where the scale is less than `e⁻¹`, are smooth in all
variables and have order `s` in the covector, uniformly. -/
structure VanishCloseBandSumRegular (s : ℝ) (G : ℕ → PT → ℝ) : Prop where
  smooth : ∀ m t, S.bandScale m t < Real.exp (-1) → ∀ w, ContDiffAt ℝ ∞ (G m) (t, w)
  jets : ∃ C : ℝ, ∀ m t, S.bandScale m t < Real.exp (-1) →
    VanishCloseBandSumJets s C (fun w ↦ G m (t, w))

variable {S}

theorem contDiff_bandScale (m : ℕ) : ContDiff ℝ ∞ (S.bandScale m) :=
  contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))

/-- The condition on the scale is open in time. -/
theorem eventually_bandScale_lt {m : ℕ} {t : ℝ} (ht : S.bandScale m t < Real.exp (-1))
    (w : Space × Space) : ∀ᶠ p : PT in 𝓝 (t, w), S.bandScale m p.1 < Real.exp (-1) :=
  ((S.contDiff_bandScale m).continuous.comp continuous_fst).continuousAt.eventually_lt
    continuousAt_const ht

namespace VanishCloseBandSumRegular

variable {s s' : ℝ} {G G' : ℕ → PT → ℝ}

theorem congr (hG : S.VanishCloseBandSumRegular s G)
    (h : ∀ m t, S.bandScale m t < Real.exp (-1) → ∀ w, G' m (t, w) = G m (t, w)) :
    S.VanishCloseBandSumRegular s G' := by
  obtain ⟨C, hC⟩ := hG.jets
  refine ⟨fun m t ht w ↦ (hG.smooth m t ht w).congr_of_eventuallyEq ?_, C, fun m t ht ↦ ?_⟩
  · filter_upwards [eventually_bandScale_lt ht w] with p hp
    exact h m p.1 hp p.2
  · have he : (fun w ↦ G' m (t, w)) = fun w ↦ G m (t, w) := funext fun w ↦ h m t ht w
    rw [he]
    exact hC m t ht

theorem mul (hG : S.VanishCloseBandSumRegular s G) (hG' : S.VanishCloseBandSumRegular s' G') :
    S.VanishCloseBandSumRegular (s + s') (fun m p ↦ G m p * G' m p) := by
  obtain ⟨C, hC⟩ := hG.jets
  obtain ⟨C', hC'⟩ := hG'.jets
  exact ⟨fun m t ht w ↦ (hG.smooth m t ht w).mul (hG'.smooth m t ht w), _,
    fun m t ht ↦ (hC m t ht).mul (hC' m t ht)⟩

theorem add (hG : S.VanishCloseBandSumRegular s G) (hG' : S.VanishCloseBandSumRegular s G') :
    S.VanishCloseBandSumRegular s (fun m p ↦ G m p + G' m p) := by
  obtain ⟨C, hC⟩ := hG.jets
  obtain ⟨C', hC'⟩ := hG'.jets
  exact ⟨fun m t ht w ↦ (hG.smooth m t ht w).add (hG'.smooth m t ht w), _,
    fun m t ht ↦ (hC m t ht).add (hC' m t ht)⟩

theorem const_mul (hG : S.VanishCloseBandSumRegular s G) (c : ℝ) :
    S.VanishCloseBandSumRegular s (fun m p ↦ c * G m p) := by
  obtain ⟨C, hC⟩ := hG.jets
  exact ⟨fun m t ht w ↦ contDiffAt_const.mul (hG.smooth m t ht w), _,
    fun m t ht ↦ (hC m t ht).const_mul c⟩

theorem mono_order (hG : S.VanishCloseBandSumRegular s G) (h : s ≤ s') :
    S.VanishCloseBandSumRegular s' G := by
  obtain ⟨C, hC⟩ := hG.jets
  exact ⟨hG.smooth, C, fun m t ht ↦ (hC m t ht).mono_order h⟩

/-- The rapid factor `𝒱 / (2 H²)` costs two orders on functions which vanish for `H ⟨ξ⟩ < b₀`. -/
theorem rapid (hG : S.VanishCloseBandSumRegular s G) {K : Set Space} {D κ K₀ : ℝ}
    (hS : S.VanishCloseBandSumCoefficients K D κ K₀) {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hGH : ∀ m t y ξ, S.bandScale m t * J ξ < b₀ → G m (t, y, ξ) = 0) :
    S.VanishCloseBandSumRegular (s + 2)
      (fun m p ↦ S.rapidPotential (S.σ m) p.1 / (2 * S.bandScale m p.1 ^ 2) * G m p) := by
  obtain ⟨C, hC⟩ := hG.jets
  refine ⟨fun m t ht w ↦ ContDiffAt.mul ?_ (hG.smooth m t ht w), _, fun m t ht ↦
    (hC m t ht).time_factor hb₀ (S.bandScale_pos m t) (hS.energy _ (S.mem 0).1).nonneg
      (hS.abs_rapid_factor_le m t) (hGH m t)⟩
  exact (((hS.rapid_smooth m).comp contDiff_fst).div (contDiff_const.mul
    (((S.contDiff_bandScale m).comp contDiff_fst).pow 2))
      fun p ↦ (mul_pos two_pos (pow_pos (S.bandScale_pos m p.1) 2)).ne').contDiffAt

/-- The time derivative of a product. -/
theorem time_mul (hG : S.VanishCloseBandSumRegular s G) (hG' : S.VanishCloseBandSumRegular s' G')
    {m : ℕ} {t : ℝ} (ht : S.bandScale m t < Real.exp (-1)) (w : Space × Space) :
    vanishCloseBandSumTime (fun p ↦ G m p * G' m p) (t, w) =
      vanishCloseBandSumTime (G m) (t, w) * G' m (t, w) +
        G m (t, w) * vanishCloseBandSumTime (G' m) (t, w) := by
  have h := ((hG.smooth m t ht w).differentiableAt (by simp)).hasFDerivAt.mul
    ((hG'.smooth m t ht w).differentiableAt (by simp)).hasFDerivAt
  unfold vanishCloseBandSumTime
  have he : (fun p ↦ G m p * G' m p) = G m * G' m := rfl
  rw [he, h.fderiv]
  change G m (t, w) * fderiv ℝ (G' m) (t, w) (1, 0, 0) +
    G' m (t, w) * fderiv ℝ (G m) (t, w) (1, 0, 0) = _
  ring

end VanishCloseBandSumRegular

/-- The time derivative is the one-variable derivative. -/
theorem vanishCloseBandSumTime_eq_deriv {G : PT → ℝ} {t : ℝ} {w : Space × Space}
    (hG : ContDiffAt ℝ ∞ G (t, w)) :
    vanishCloseBandSumTime G (t, w) = deriv (fun r ↦ G (r, w)) t := by
  have h₁ : HasFDerivAt G (fderiv ℝ G (t, w)) (t, w) := (hG.differentiableAt (by simp)).hasFDerivAt
  have h₂ : HasDerivAt (fun r : ℝ ↦ ((r, w) : PT)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t w)
  exact (HasFDerivAt.comp_hasDerivAt t h₁ h₂).deriv.symm

section Cut

/-- The test truncated in time and in frequency; it is set to zero at the finitely many members with
a large scale. -/
@[expose] def bandSumCut (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)
    (χ : ℕ → ℝ → ℝ) (ζ : Space → ℝ) (ρ : ℕ → ℝ) (G : ℕ → PT → ℝ) (m : ℕ) (p : PT) : ℝ :=
  open Classical in
  if S.k (S.σ m) < Real.exp (-1) then χ m p.1 * ζ (ρ m • p.2.2) * G m p else 0

/-- The conditions on the cutoffs, those provided by `exists_truncation`. -/
structure VanishCloseBandSumCutoffs
    (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)
    (χ : ℕ → ℝ → ℝ) (ζ : Space → ℝ) (ρ : ℕ → ℝ) : Prop where
  time : ∀ m, ContDiff ℝ ∞ (χ m) ∧ HasCompactSupport (χ m) ∧ tsupport (χ m) ⊆ Ioi (0 : ℝ) ∧
    range (χ m) ⊆ Icc (0 : ℝ) 1 ∧ ∀ t ∈ S.bandTimeSupport m, χ m =ᶠ[𝓝 t] 1
  smooth : ContDiff ℝ ∞ ζ
  compact : HasCompactSupport ζ
  bound : ∀ ξ, ζ ξ ∈ Icc (0 : ℝ) 1
  scale : ∀ m, ρ m ∈ Ioc (0 : ℝ) 1

variable {χ : ℕ → ℝ → ℝ} {ζ : Space → ℝ} {ρ : ℕ → ℝ}

theorem eventually_scale_lt : ∀ᶠ m in atTop, S.k (S.σ m) < Real.exp (-1) :=
  (S.tendsto_k.comp S.strictMono.tendsto_atTop).eventually (gt_mem_nhds (Real.exp_pos _))

/-- At positive times the scale of a late member is less than `e⁻¹`. -/
theorem bandScale_lt_of_pos (hδ : 0 < δ) {m : ℕ} (hm : S.k (S.σ m) < Real.exp (-1)) {t : ℝ}
    (ht : 0 < t) : S.bandScale m t < Real.exp (-1) :=
  (carrierScale_mem_Icc (S.k_pos _).le hδ.le ht.le).2.trans_lt hm

namespace VanishCloseBandSumRegular

variable {s : ℝ} {G : ℕ → PT → ℝ} {K : Set Space}

/-- The truncated tests are admissible symbols of the same order. -/
theorem symbol_cut (hG : S.VanishCloseBandSumRegular s G) (hδ : 0 < δ) (hK : IsCompact K)
    (hGK : ∀ m t y ξ, y ∉ K → G m (t, y, ξ) = 0) (hχ : S.VanishCloseBandSumCutoffs χ ζ ρ) :
    VanishCloseBandSumSymbol K s (S.bandSumCut χ ζ ρ G) := by
  classical
  obtain ⟨C, hC⟩ := hG.jets
  obtain ⟨B, hB, hζ⟩ := VanishCloseBandSumJets.exists_cutoff hχ.smooth hχ.compact
  have hpos {m : ℕ} (hm : S.k (S.σ m) < Real.exp (-1)) {t : ℝ} (ht : t ∈ tsupport (χ m)) :
      S.bandScale m t < Real.exp (-1) := S.bandScale_lt_of_pos hδ hm ((hχ.time m).2.2.1 ht)
  refine ⟨fun m ↦ ?_, fun m ↦ ?_, fun m t y ξ hy ↦ ?_, 2 ^ 14 * (B * max C 0), by positivity,
    fun m t r hr y ξ ↦ ?_⟩
  · by_cases hm : S.k (S.σ m) < Real.exp (-1)
    · have he : S.bandSumCut χ ζ ρ G m = fun p ↦ χ m p.1 * ζ (ρ m • p.2.2) * G m p := by
        funext p
        simp only [bandSumCut, hm, ite_true]
      rw [he, contDiff_iff_contDiffAt]
      intro p
      by_cases hp : p.1 ∈ tsupport (χ m)
      · exact ((((hχ.time m).1.comp contDiff_fst).mul (hχ.smooth.comp (contDiff_const.fun_smul
          (contDiff_snd.comp contDiff_snd)))).contDiffAt).mul (hG.smooth m p.1 (hpos hm hp) p.2)
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [(continuous_fst.continuousAt (x := p)).eventually
          ((isClosed_tsupport (χ m)).isOpen_compl.mem_nhds hp)] with z hz
        rw [image_eq_zero_of_notMem_tsupport hz, zero_mul, zero_mul]
    · have he : S.bandSumCut χ ζ ρ G m = fun _ ↦ 0 := by
        funext p
        simp only [bandSumCut, hm, ite_false]
      rw [he]
      exact contDiff_const
  · obtain ⟨R, hR⟩ := hχ.compact.isCompact.isBounded.subset_closedBall (0 : Space)
    have hρ := (hχ.scale m).1
    refine HasCompactSupport.intro ((hχ.time m).2.1.isCompact.prod
      (hK.prod (isCompact_closedBall (0 : Space) ((ρ m)⁻¹ * R)))) fun p hp ↦ ?_
    by_contra hne
    have hm : S.k (S.σ m) < Real.exp (-1) := by
      by_contra hm
      exact hne (by simp only [bandSumCut, hm, ite_false])
    simp only [bandSumCut, hm, ite_true] at hne
    have h₁ := left_ne_zero_of_mul hne
    refine hp ⟨subset_tsupport _ (left_ne_zero_of_mul h₁), ?_, ?_⟩
    · by_contra hy
      exact right_ne_zero_of_mul hne (hGK m p.1 p.2.1 p.2.2 hy)
    · have h₂ := hR (subset_tsupport _ (right_ne_zero_of_mul h₁))
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hρ.le] at h₂
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (le_inv_mul_iff₀ hρ).mpr h₂
  · simp only [bandSumCut, hGK m t y ξ hy, mul_zero, ite_self]
  · by_cases hm : S.k (S.σ m) < Real.exp (-1) ∧ t ∈ tsupport (χ m)
    · have hχt : |χ m t| ≤ 1 := by
        have h := (hχ.time m).2.2.2.1 ⟨t, rfl⟩
        rw [abs_of_nonneg h.1]
        exact h.2
      have h := ((hζ (ρ m) (hχ.scale m)).mul ((hC m t (hpos hm.1 hm.2)).mono
        (le_max_left C 0))).const_mul (χ m t)
      rw [zero_add] at h
      have he : (fun x : Space × Space ↦ S.bandSumCut χ ζ ρ G m (t, x.1, J ξ • x.2)) =
          fun x ↦ (fun w : Space × Space ↦ χ m t * (ζ (ρ m • w.2) * G m (t, w))) (x.1, J ξ • x.2) := by
        funext x
        simp only [bandSumCut, hm.1, ite_true]
        exact mul_assoc _ _ _
      rw [he]
      refine (h.bound r hr y ξ).trans (mul_le_mul_of_nonneg_right ?_
        (Real.rpow_nonneg (japaneseBracket_pos ξ).le _))
      exact mul_le_of_le_one_left (by positivity) hχt
    · have he : (fun x : Space × Space ↦ S.bandSumCut χ ζ ρ G m (t, x.1, J ξ • x.2)) =
          fun _ ↦ 0 := by
        funext x
        by_cases hm' : S.k (S.σ m) < Real.exp (-1)
        · have hz : χ m t = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hm ⟨hm', h⟩
          simp only [bandSumCut, hz, zero_mul, ite_self]
        · simp only [bandSumCut, hm', ite_false]
      have hz : iteratedFDeriv ℝ r (fun _ : Space × Space ↦ (0 : ℝ)) (y, (J ξ)⁻¹ • ξ) = 0 := by simp
      rw [he, hz, norm_zero]
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (japaneseBracket_pos ξ).le _)

/-- The time derivative of a truncated test pairs with the state of a late member as the truncated
time derivative. -/
theorem pairing_time_cut (hG : S.VanishCloseBandSumRegular s G) (hδ : 0 < δ)
    (hχ : S.VanishCloseBandSumCutoffs χ ζ ρ) (m : ℕ) (i j : Fin 2) :
    Pair (vanishCloseBandSumTime (S.bandSumCut χ ζ ρ G m)) (S.bandSumState m i)
        (S.bandSumState m j) =
      Pair (S.bandSumCut χ ζ ρ (fun m ↦ vanishCloseBandSumTime (G m)) m) (S.bandSumState m i)
        (S.bandSumState m j) := by
  classical
  refine S.bandSumPairing_congr_time (fun t ht w ↦ ?_) i j
  by_cases hm : S.k (S.σ m) < Real.exp (-1)
  · have h₁ := (hχ.time m).2.2.2.2 t ht
    have ht₀ : 0 < t := by
      refine (hχ.time m).2.2.1 (subset_tsupport _ ?_)
      rw [mem_support, h₁.eq_of_nhds]
      exact one_ne_zero
    have hsc := S.bandScale_lt_of_pos hδ hm ht₀
    have he : S.bandSumCut χ ζ ρ G m =ᶠ[𝓝 (t, w)] fun p ↦ ζ (ρ m • p.2.2) * G m p := by
      filter_upwards [(continuous_fst.continuousAt (x := ((t, w) : PT))).eventually h₁] with p hp
      have hp' : χ m p.1 = 1 := hp
      simp only [bandSumCut, hm, ite_true, hp', one_mul]
    have hw : (fun r ↦ ζ (ρ m • ((r, w) : PT).2.2) * G m (r, w)) =
        fun r ↦ ζ (ρ m • w.2) * G m (r, w) := rfl
    have hsm := hG.smooth m t hsc w
    have hζ : ContDiffAt ℝ ∞ (fun p : PT ↦ ζ (ρ m • p.2.2) * G m p) (t, w) :=
      (hχ.smooth.comp (contDiff_const.fun_smul (contDiff_snd.comp contDiff_snd))).contDiffAt.mul hsm
    have h₂ : χ m t = 1 := h₁.eq_of_nhds
    have h₃ : vanishCloseBandSumTime (S.bandSumCut χ ζ ρ G m) (t, w) =
        vanishCloseBandSumTime (fun p ↦ ζ (ρ m • p.2.2) * G m p) (t, w) := by
      unfold vanishCloseBandSumTime
      rw [he.fderiv_eq]
    rw [h₃, vanishCloseBandSumTime_eq_deriv hζ, hw]
    have h₄ : deriv (fun r ↦ ζ (ρ m • w.2) * G m (r, w)) t =
        ζ (ρ m • w.2) * deriv (fun r ↦ G m (r, w)) t := deriv_const_mul_field _
    rw [h₄, ← vanishCloseBandSumTime_eq_deriv hsm]
    simp only [bandSumCut, hm, ite_true, h₂, one_mul]
  · have h₁ : S.bandSumCut χ ζ ρ G m = fun _ ↦ 0 := by
      funext p
      simp only [bandSumCut, hm, ite_false]
    rw [h₁]
    simp [vanishCloseBandSumTime, bandSumCut, hm]

end VanishCloseBandSumRegular
end Cut
end GraphJoinFailureSequence
end NLW
