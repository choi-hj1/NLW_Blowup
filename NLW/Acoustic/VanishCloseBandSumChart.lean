module

public import NLW.Acoustic.VanishCloseBandSumGapSymbol
public import NLW.Acoustic.VanishCloseHighFaceFamily
public import NLW.Acoustic.VanishCloseHighFaceSlow

import all NLW.Acoustic.GraphJoinSignedMaterialRate
import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.VanishCloseBandSumBalance
import all NLW.Acoustic.VanishCloseHighFaceFamily
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The tests of the ray on one band

Section 8.9, the test functions (8.33): on the band between two gaps the test is a fixed smooth
function of the slow phases, the position and the covector `z / n_j` (`ζ / k_j` in the paper). Here
it is a function of the state `(θ, y, ρ, d)` with `ρ = l / (1 + l)`, `l = k / n_j`, and `d` the
direction. In the compact chart of `VanishCloseHighFaceFormula` these tests, and all fixed smooth
functions of the chart point which vanish where the test does, have order zero, uniformly in the
member, in the time (at small scales) and in the band (for large centers).

* `GraphJoinFailureSequence.bandSumLocal`: the test on the band `j` of a member.
* `GraphJoinFailureSequence.bandSumChartPoint`: its chart point.
* `VanishCloseBandSumCoefficients.exists_chart_family`: the uniform order.
-/

public section

noncomputable section

open Asymptotics Filter Function Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "PT" => ℝ × Space × Space
local notation "RayR" => ResolvedRayPhase Space
local notation "J" => japaneseBracket

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)

/-- The test `f` on the band with center `ν` at a member, cut off at the frequency `N m`. -/
@[expose] def bandSumLocal (f : RayR → ℝ) (N : ℕ → ℝ) (ν : ℝ) (m : ℕ) (p : PT) : ℝ :=
  vanishCloseHighProduct (vanishCloseFrequencyCutoff (N m)) f (S.highPhase m p.1)
    (1 * (S.bandScale m p.1 / ν)) (highRootAt (S.metric (S.σ m)) p.1) p.2

/-- The chart point of the band with center `ν` at the reference frequency `r`. -/
@[expose] def bandSumChartPoint (N : ℕ → ℝ) (ν : ℝ) (m : ℕ) (t r : ℝ) (w : Space × Space) :
    HighChart :=
  highChartAt (S.metric (S.σ m)) (S.drift (S.σ m)) (S.highPhase m t) (S.bandScale m t / ν) (N m) 0
    r t w

variable {S}

theorem bandSumMagnitude_eq_highRoot (m : ℕ) (p : PT) :
    S.bandSumMagnitude m p = S.bandScale m p.1 * highRootAt (S.metric (S.σ m)) p.1 p.2 := by
  rw [bandSumMagnitude_eq, bandSumRoot, vanishCloseRootSymbol_eq]

namespace VanishCloseBandSumCoefficients

variable {K : Set Space} {D κ K₀ : ℝ} (hS : S.VanishCloseBandSumCoefficients K D κ K₀)

include hS

theorem contDiff_highCoeff (m : ℕ) :
    ContDiff ℝ ∞ (highCoeffAt (S.metric (S.σ m)) (S.drift (S.σ m))) := by
  have hb := hS.metric_smooth m
  have hB := hS.drift_smooth m
  have hDb (i j : Fin 3) := (hb i j).fderiv_right (m := ∞) (by simp)
  exact (contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ hb i j).prodMk
    ((contDiff_pi.mpr fun k ↦ contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦
      (hDb i j).clm_apply contDiff_const).prodMk ((contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦
        (hDb i j).clm_apply contDiff_const).prodMk (hB.prodMk (contDiff_pi.mpr fun k ↦
          (hB.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const))))

omit hS in
/-- The jets of a slice of a directional derivative. -/
private theorem slice_directional {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : FT → V}
    (hf : ContDiff ℝ ∞ f) (hD : ∀ r ≤ 30, ∀ z, ‖iteratedFDeriv ℝ r f z‖ ≤ D) {e : FT} (he : ‖e‖ ≤ 1)
    (t : ℝ) : ContDiff ℝ ∞ (fun y : Space ↦ fderiv ℝ f (t, y) e) ∧ ∀ r ≤ 14, ∀ y,
      ‖iteratedFDeriv ℝ r (fun y : Space ↦ fderiv ℝ f (t, y) e) y‖ ≤ D := by
  let L : (FT →L[ℝ] V) →L[ℝ] V := ContinuousLinearMap.apply ℝ V e
  have hL : ‖L‖ ≤ 1 := L.opNorm_le_bound zero_le_one fun A ↦ by
    rw [one_mul]
    exact (A.le_opNorm e).trans (mul_le_of_le_one_right (norm_nonneg _) he)
  have hdf : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hj : ∀ r ≤ 14, ∀ z, ‖iteratedFDeriv ℝ r (fun z ↦ L (fderiv ℝ f z)) z‖ ≤ D := by
    intro r hr z
    have h := L.norm_iteratedFDeriv_comp_left (f := fderiv ℝ f) (x := z) (n := r)
      hdf.contDiffAt (by simp)
    rw [norm_iteratedFDeriv_fderiv] at h
    exact h.trans ((mul_le_of_le_one_left (norm_nonneg _) hL).trans (hD (r + 1) (by omega) z))
  exact norm_graph_join_material_slice_jet (f := fun z ↦ L (fderiv ℝ f z)) (L.contDiff.comp hdf) hj t

/-- The one-jet of the coefficients has bounded jets in the position, at all members and times. -/
private theorem coeff_jets {A : Type*} {y ξ : A → Space} (m : A → ℕ) (t : A → ℝ) :
    LowPreJetClose (⊤ : Filter A) 14 (highDilatedPoint y ξ)
      (fun a x ↦ highCoeffAt (S.metric (S.σ (m a))) (S.drift (S.σ (m a))) (t a, x.1))
      fun a x ↦ highCoeffAt (S.metric (S.σ (m a))) (S.drift (S.σ (m a))) (t a, x.1) := by
  have h₁ : ‖((1, 0) : FT)‖ ≤ 1 := by simp [Prod.norm_def]
  have h₂ (k : Fin 3) : ‖((0, EuclideanSpace.basisFun (Fin 3) ℝ k) : FT)‖ ≤ 1 := by
    simp [Prod.norm_def]
  have hb (i j : Fin 3) (m : ℕ) (t : ℝ) := norm_graph_join_material_slice_jet
    (hS.metric_smooth m i j) (hS.metric_jets m i j) t
  have hB (m : ℕ) (t : ℝ) := norm_graph_join_material_slice_jet (hS.drift_smooth m)
    (hS.drift_jets m) t
  refine (LowPreJetClose.pi fun i ↦ LowPreJetClose.pi fun j ↦ highJet_field (D := D)
    (fun a ↦ (hb i j (m a) (t a)).1) fun a n hn x ↦
      (hb i j (m a) (t a)).2 n (hn.trans (by norm_num)) x).prodMk ?_
  refine (LowPreJetClose.pi fun k ↦ LowPreJetClose.pi fun i ↦ LowPreJetClose.pi fun j ↦
    highJet_field (D := D) (fun a ↦ (slice_directional (hS.metric_smooth (m a) i j)
      (hS.metric_jets (m a) i j) (h₂ k) (t a)).1) fun a ↦ (slice_directional
        (hS.metric_smooth (m a) i j) (hS.metric_jets (m a) i j) (h₂ k) (t a)).2).prodMk ?_
  refine (LowPreJetClose.pi fun i ↦ LowPreJetClose.pi fun j ↦
    highJet_field (D := D) (fun a ↦ (slice_directional (hS.metric_smooth (m a) i j)
      (hS.metric_jets (m a) i j) h₁ (t a)).1) fun a ↦ (slice_directional
        (hS.metric_smooth (m a) i j) (hS.metric_jets (m a) i j) h₁ (t a)).2).prodMk ?_
  refine (highJet_field (D := D) (fun a ↦ (hB (m a) (t a)).1) fun a n hn x ↦
    (hB (m a) (t a)).2 n (hn.trans (by norm_num)) x).prodMk ?_
  exact LowPreJetClose.pi fun k ↦ highJet_field (D := D) (fun a ↦ (slice_directional
    (hS.drift_smooth (m a)) (hS.drift_jets (m a)) (h₂ k) (t a)).1) fun a ↦ (slice_directional
      (hS.drift_smooth (m a)) (hS.drift_jets (m a)) (h₂ k) (t a)).2

/-- The one-jet of the coefficients is bounded by the bound of the jets. -/
theorem norm_highCoeff_le (m : ℕ) (z : FT) :
    ‖highCoeffAt (S.metric (S.σ m)) (S.drift (S.σ m)) z‖ ≤ D := by
  have hD := hS.const_pos.le
  have h₁ : ‖((1, 0) : FT)‖ ≤ 1 := by simp [Prod.norm_def]
  have h₂ (k : Fin 3) : ‖((0, EuclideanSpace.basisFun (Fin 3) ℝ k) : FT)‖ ≤ 1 := by
    simp [Prod.norm_def]
  have hf {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : FT → V}
      (hf : ∀ r ≤ 30, ∀ z, ‖iteratedFDeriv ℝ r f z‖ ≤ D) :
      ‖f z‖ ≤ D ∧ ∀ e : FT, ‖e‖ ≤ 1 → ‖fderiv ℝ f z e‖ ≤ D := by
    have h₀ := hf 0 (by norm_num) z
    have h₃ := hf 1 (by norm_num) z
    rw [norm_iteratedFDeriv_zero] at h₀
    rw [norm_iteratedFDeriv_one] at h₃
    exact ⟨h₀, fun e he ↦ ((fderiv ℝ f z).le_opNorm e).trans
      ((mul_le_of_le_one_right (norm_nonneg _) he).trans h₃)⟩
  have hb (i j : Fin 3) := hf (hS.metric_jets m i j)
  have hB := hf (hS.drift_jets m)
  refine max_le ((pi_norm_le_iff_of_nonneg hD).mpr fun i ↦ (pi_norm_le_iff_of_nonneg hD).mpr
    fun j ↦ (hb i j).1) (max_le ((pi_norm_le_iff_of_nonneg hD).mpr fun k ↦
      (pi_norm_le_iff_of_nonneg hD).mpr fun i ↦ (pi_norm_le_iff_of_nonneg hD).mpr fun j ↦
        (hb i j).2 _ (h₂ k)) (max_le ((pi_norm_le_iff_of_nonneg hD).mpr fun i ↦
          (pi_norm_le_iff_of_nonneg hD).mpr fun j ↦ (hb i j).2 _ h₁) (max_le hB.1
            ((pi_norm_le_iff_of_nonneg hD).mpr fun k ↦ hB.2 _ (h₂ k)))))

/-- The root of the metric is at most `√(1 + 3 D) ⟨ξ⟩`. -/
theorem highRoot_le (m : ℕ) (t : ℝ) (w : Space × Space) :
    highRootAt (S.metric (S.σ m)) t w ≤ √(1 + 3 * D) * J w.2 := by
  have hD := hS.const_pos.le
  have hb (i j : Fin 3) : |S.metric (S.σ m) i j (t, w.1)| ≤ D := by
    have h := hS.metric_jets m i j 0 (by norm_num) (t, w.1)
    rwa [norm_iteratedFDeriv_zero] at h
  unfold highRootAt japaneseBracket
  rw [← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt ?_
  have h : HighChart.quad (fun i j ↦ S.metric (S.σ m) i j (t, w.1)) w.2 ≤ 3 * D * ‖w.2‖ ^ 2 :=
    quad_le hb w.2
  nlinarith only [h, hD, sq_nonneg ‖w.2‖]

theorem radicand_pos (m : ℕ) (t : ℝ) (w : Space × Space) :
    0 < 1 + HighChart.quad (fun i j ↦ S.metric (S.σ m) i j (t, w.1)) w.2 :=
  add_pos_of_pos_of_nonneg one_pos ((mul_nonneg hS.elliptic_pos.le (sq_nonneg _)).trans
    (hS.metric_elliptic m (t, w.1) w.2))

/-- Chart points of covectors with `1 ≤ |ξ|` lie in a fixed compact set of parameters. -/
theorem bandSumChartPoint_mem {N : ℕ → ℝ} (hN : ∀ m, 1 ≤ N m) {ν : ℝ} (hν : 0 < ν) (m : ℕ) (t : ℝ)
    {R₁ : ℝ} {y ξ : Space} (hy : y ∈ closedBall (0 : Space) R₁) (hξ : 1 ≤ ‖ξ‖) :
    S.bandSumChartPoint N ν m t (J ξ) (y, (J ξ)⁻¹ • ξ) ∈ highParameters R₁ D κ :=
  highChartAt_mem (div_pos (S.bandScale_pos m t) hν) (hN m) ⟨le_rfl, zero_le_one⟩ (S.highPhase_mem m t)
    hy hξ (hS.norm_highCoeff_le m (t, y)) (hS.metric_elliptic m (t, y))

/-- The chart points are smooth in the time, the position and the covector. -/
theorem contDiffAt_bandSumChartPoint {N : ℕ → ℝ} {ν : ℝ} (hν : 0 < ν) (m : ℕ) {r : ℝ} (hr : 0 < r)
    (p : PT) :
    ContDiffAt ℝ ∞ (fun p : PT ↦ S.bandSumChartPoint N ν m p.1 r (p.2.1, r⁻¹ • p.2.2)) p := by
  have hz : ContDiff ℝ ∞ fun p : PT ↦ (p.1, p.2.1) := contDiff_fst.prodMk contDiff_snd.fst
  have hθ : ContDiff ℝ ∞ (S.highPhase m) :=
    graphJoinChartPhaseCLM.contDiff.comp (contDiff_fst.comp (S.contDiff_bandPhase m))
  have hh : ContDiff ℝ ∞ (fun p : PT ↦ S.bandScale m p.1 / ν) :=
    ((contDiff_bandScale m).comp contDiff_fst).div_const _
  have hd : 1 + S.bandScale m p.1 / ν * r ≠ 0 := by
    have := S.bandScale_pos m p.1
    positivity
  exact ((hS.contDiff_highCoeff m).comp hz).contDiffAt.prodMk
    (((hθ.comp contDiff_fst).contDiffAt.prodMk (contDiffAt_snd.fst.prodMk
      (((hh.contDiffAt.mul contDiffAt_const).div (contDiffAt_const.add
        (hh.contDiffAt.mul contDiffAt_const)) hd).prodMk (contDiffAt_const.prodMk
          contDiffAt_const)))).prodMk ((contDiffAt_snd.snd.const_smul _).prodMk contDiffAt_const))

/-- Near each point the test on a band is zero, or the covector is large. -/
theorem local_cases {r₀ R₁ : ℝ} (hr₀ : 0 < r₀) {f : RayR → ℝ}
    (hfr : ∀ q : RayR, q.2.2.1 < r₀ → f q = 0)
    (hfy : ∀ q : RayR, q.2.1 ∉ closedBall (0 : Space) R₁ → f q = 0) (N : ℕ → ℝ) {ν : ℝ}
    (hν : 4 * √(1 + 3 * D) / r₀ ≤ ν) {m : ℕ} {t : ℝ} (ht : S.bandScale m t < Real.exp (-1))
    (w : Space × Space) :
    (∀ᶠ p : PT in 𝓝 (t, w), S.bandSumLocal f N ν m p = 0) ∨
      (w.1 ∈ closedBall (0 : Space) R₁ ∧ 1 ≤ ‖w.2‖) := by
  have hD := hS.const_pos.le
  have hs := Real.sqrt_pos.mpr (by positivity : 0 < 1 + 3 * D)
  have hν₀ : 0 < ν := lt_of_lt_of_le (by positivity) hν
  let l (p : PT) : ℝ := 1 * (S.bandScale m p.1 / ν) * highRootAt (S.metric (S.σ m)) p.1 p.2
  have hz {p : PT} (h : f (S.highPhase m p.1, p.2.1, l p / (1 + l p), ‖p.2.2‖⁻¹ • p.2.2) = 0) :
      S.bandSumLocal f N ν m p = 0 := by
    change _ * f _ = 0
    rw [h, mul_zero]
  by_cases hy : w.1 ∈ closedBall (0 : Space) R₁
  swap
  · left
    filter_upwards [(continuous_snd.fst.continuousAt (x := ((t, w) : PT))).eventually
      (isClosed_closedBall.isOpen_compl.mem_nhds hy)] with p hp
    exact hz (hfy _ hp)
  have hΛ : Continuous fun p : PT ↦ highRootAt (S.metric (S.σ m)) p.1 p.2 := by
    unfold highRootAt HighChart.quad
    have hb (i j : Fin 3) : Continuous fun p : PT ↦ S.metric (S.σ m) i j (p.1, p.2.1) :=
      (hS.metric_smooth m i j).continuous.comp (continuous_fst.prodMk continuous_snd.fst)
    fun_prop
  have hH : Continuous fun p : PT ↦ S.bandScale m p.1 :=
    (contDiff_bandScale m).continuous.comp continuous_fst
  have hl : Continuous l := (continuous_const.mul (hH.div_const ν)).mul hΛ
  have hl₀ (p : PT) : 0 ≤ l p := by
    have h₁ := (S.bandScale_pos m p.1).le
    have h₂ : 0 ≤ highRootAt (S.metric (S.σ m)) p.1 p.2 := Real.sqrt_nonneg _
    positivity
  rcases lt_or_ge (l (t, w) / (1 + l (t, w))) r₀ with hr | hr
  · left
    have hq := hl.div (continuous_const.add hl) fun p ↦
      (by linarith only [hl₀ p] : 0 < 1 + l p).ne'
    filter_upwards [hq.continuousAt.eventually (gt_mem_nhds hr)] with p hp
    exact hz (hfr _ hp)
  · right
    refine ⟨hy, ?_⟩
    have h₁ := hr.trans (div_le_self (hl₀ _) (le_add_of_nonneg_right (hl₀ (t, w))))
    have hJ := japaneseBracket_pos w.2
    have hexp : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    have hH₀ := S.bandScale_pos m t
    have h₂ : l (t, w) ≤ 1 / ν * (√(1 + 3 * D) * J w.2) := by
      change 1 * (S.bandScale m t / ν) * highRootAt (S.metric (S.σ m)) t w ≤ _
      refine mul_le_mul ?_ (hS.highRoot_le m t w) (Real.sqrt_nonneg _) (by positivity)
      rw [one_mul]
      exact div_le_div_of_nonneg_right (ht.le.trans hexp) hν₀.le
    have h₃ : r₀ * ν ≤ √(1 + 3 * D) * J w.2 := by
      have h := h₁.trans h₂
      rwa [one_div, ← div_eq_inv_mul, le_div_iff₀ hν₀] at h
    have h₄ : 4 * √(1 + 3 * D) ≤ r₀ * ν := by
      rwa [div_le_iff₀ hr₀, mul_comm ν] at hν
    have h₅ : 4 ≤ J w.2 := by
      have h := h₄.trans h₃
      rw [mul_comm 4] at h
      exact le_of_mul_le_mul_left h hs
    have h₆ := japaneseBracket_le_one_add_norm w.2
    linarith only [h₅, h₆]

/-- Section 8.9: a family of symbols which are a fixed smooth function of the chart point of the
band `ν` of a member, and vanish near the points where the test on the band vanishes nearby, have
order zero, uniformly in the member, the time with scale below `exp (-1)`, the band `ν ≥ 4 √(1 + 3
D) / r₀` and the cutoff frequencies. -/
theorem exists_chart_family {r₀ R₁ : ℝ} (hr₀ : 0 < r₀) {f : RayR → ℝ}
    (hfr : ∀ q : RayR, q.2.2.1 < r₀ → f q = 0)
    (hfy : ∀ q : RayR, q.2.1 ∉ closedBall (0 : Space) R₁ → f q = 0)
    {Ψ : HighChart → ℝ} (hΨ : ∀ x ∈ highChartRegular 1, ContDiffAt ℝ ∞ Ψ x)
    {Q : (ℕ → ℝ) → ℝ → ℕ → PT → ℝ}
    (hQ : ∀ N : ℕ → ℝ, (∀ m, 1 ≤ N m) → ∀ ν, 0 < ν → ∀ m t r, 0 < r → ∀ w : Space × Space, w.2 ≠ 0 →
      Q N ν m (t, w.1, r • w.2) = Ψ (S.bandSumChartPoint N ν m t r w))
    (hQ₀ : ∀ N ν m p, (∀ᶠ p' : PT in 𝓝 p, S.bandSumLocal f N ν m p' = 0) →
      ∀ᶠ p' : PT in 𝓝 p, Q N ν m p' = 0) :
    ∃ C : ℝ, ∀ N : ℕ → ℝ, (∀ m, 1 ≤ N m) → ∀ ν ≥ 4 * √(1 + 3 * D) / r₀, ∀ m t,
      S.bandScale m t < Real.exp (-1) → (∀ w, ContDiffAt ℝ ∞ (Q N ν m) (t, w)) ∧
        VanishCloseBandSumJets 0 C (fun w ↦ Q N ν m (t, w)) := by
  have hD := hS.const_pos.le
  have hs := Real.sqrt_pos.mpr (by positivity : 0 < 1 + 3 * D)
  have hreg : highParameters R₁ D κ ⊆ highChartRegular 1 :=
    highParameters_subset hS.elliptic_pos one_pos
  have hcases (N : ℕ → ℝ) (ν : ℝ) (hν : 4 * √(1 + 3 * D) / r₀ ≤ ν) (m : ℕ) (t : ℝ)
      (ht : S.bandScale m t < Real.exp (-1)) (w : Space × Space) :
      (∀ᶠ p : PT in 𝓝 (t, w), Q N ν m p = 0) ∨ (w.1 ∈ closedBall (0 : Space) R₁ ∧ 1 ≤ ‖w.2‖) :=
    (hS.local_cases hr₀ hfr hfy N hν ht w).imp_left (hQ₀ N ν m _)
  have hpos {ν : ℝ} (hν : 4 * √(1 + 3 * D) / r₀ ≤ ν) : 0 < ν := lt_of_lt_of_le (by positivity) hν
  have hlocal (N : ℕ → ℝ) (hN : ∀ m, 1 ≤ N m) (ν : ℝ) (hν : 0 < ν) (m : ℕ) {p : PT} (hξ : 1 ≤ ‖p.2.2‖) {r : ℝ} (hr : 0 < r) :
      ∀ᶠ p' : PT in 𝓝 p, Q N ν m p' = Ψ (S.bandSumChartPoint N ν m p'.1 r (p'.2.1, r⁻¹ • p'.2.2)) := by
    have hne : p.2.2 ≠ 0 := norm_pos_iff.mp (one_pos.trans_le hξ)
    filter_upwards [continuous_snd.snd.continuousAt.eventually (isOpen_ne.mem_nhds hne)] with p' hξ'
    have h := hQ N hN ν hν m p'.1 r hr (p'.2.1, r⁻¹ • p'.2.2) (smul_ne_zero (inv_ne_zero hr.ne') hξ')
    simp only [smul_inv_smul₀ hr.ne'] at h
    exact h
  let A := {q : (ℝ × ℕ × ℝ) × PT // 4 * √(1 + 3 * D) / r₀ ≤ q.1.1 ∧
    q.2.2.1 ∈ closedBall (0 : Space) R₁ ∧ 1 ≤ ‖q.2.2.2‖ ∧ 1 ≤ q.1.2.2}
  let y (a : A) : Space := a.1.2.2.1
  let ξ (a : A) : Space := a.1.2.2.2
  let G (a : A) (x : Space × Space) : HighChart :=
    S.bandSumChartPoint (fun _ ↦ a.1.1.2.2) a.1.1.1 a.1.1.2.1 a.1.2.1 (J (ξ a)) x
  have hy (a : A) : y a ∈ closedBall (0 : Space) R₁ := a.2.2.1
  have hGm (a : A) : G a (highDilatedPoint y ξ a) ∈ highParameters R₁ D κ :=
    hS.bandSumChartPoint_mem (fun _ ↦ a.2.2.2.2) (hpos a.2.1) a.1.1.2.1 a.1.2.1 a.2.2.1 a.2.2.2.1
  have hI : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  have hG : LowPreJetClose (⊤ : Filter A) 14 (highDilatedPoint y ξ) G G :=
    (hS.coeff_jets (y := y) (ξ := ξ) (fun a ↦ a.1.1.2.1) fun a ↦ a.1.2.1).prodMk
      (((highJet_const isCompact_torusPhaseSet fun a ↦ (hGm a).2.2.1.1).prodMk
        ((highJet_position hy).prodMk ((highJet_const hI fun a ↦ (hGm a).2.2.1.2.2.1).prodMk
          ((highJet_const hI fun a ↦ (hGm a).2.2.1.2.2.2.1).prodMk
            (highJet_const hI fun a ↦ (hGm a).2.2.1.2.2.2.2))))).prodMk
        ((highJet_covector hy).prodMk (highJet_const hI fun a ↦
          ⟨inv_nonneg.mpr (japaneseBracket_pos (ξ a)).le,
            inv_le_one_of_one_le₀ (one_le_japaneseBracket _)⟩)))
  obtain ⟨C, hC, hj⟩ := exists_region_jet_bound (isOpen_highChartRegular 1)
    (isCompact_highParameters R₁ D κ) hreg hΨ hG hGm
  refine ⟨C, fun N hN ν hν m t ht ↦ ?_⟩
  have hsmooth (w : Space × Space) : ContDiffAt ℝ ∞ (Q N ν m) (t, w) := by
    rcases hcases N ν hν m t ht w with h | ⟨hy, hξ⟩
    · exact contDiffAt_const.congr_of_eventuallyEq h
    · have hJ := japaneseBracket_pos w.2
      have hP := hS.contDiffAt_bandSumChartPoint (N := N) (hpos hν) m hJ (t, w)
      exact ((hΨ _ (hreg (hS.bandSumChartPoint_mem hN (hpos hν) m t hy hξ))).comp (t, w)
        hP).congr_of_eventuallyEq (hlocal N hN ν (hpos hν) m (p := (t, w)) hξ hJ)
  refine ⟨hsmooth, contDiff_iff_contDiffAt.mpr fun w ↦
    (hsmooth w).comp w (contDiffAt_const.prodMk contDiffAt_id), hC, fun n hn y' ξ' ↦ ?_⟩
  rw [Real.rpow_zero, mul_one]
  have hJ := japaneseBracket_pos ξ'
  have hDc : ContinuousAt (fun x : Space × Space ↦ ((t, x.1, J ξ' • x.2) : PT))
      (y', (J ξ')⁻¹ • ξ') :=
    (continuous_const.prodMk (continuous_fst.prodMk (continuous_snd.fun_const_smul _))).continuousAt
  have hD₀ : ((t, y', J ξ' • (J ξ')⁻¹ • ξ') : PT) = (t, y', ξ') := by rw [smul_inv_smul₀ hJ.ne']
  rcases hcases N ν hν m t ht (y', ξ') with h | ⟨hy', hξ'⟩
  · rw [← hD₀] at h
    have he : (fun x : Space × Space ↦ Q N ν m (t, x.1, J ξ' • x.2)) =ᶠ[𝓝 (y', (J ξ')⁻¹ • ξ')]
        fun _ ↦ 0 := hDc.eventually h
    have hz : iteratedFDeriv ℝ n (fun _ : Space × Space ↦ (0 : ℝ)) (y', (J ξ')⁻¹ • ξ') = 0 := by simp
    rw [(he.iteratedFDeriv ℝ n).eq_of_nhds, hz, norm_zero]
    exact hC
  · have h := hlocal N hN ν (hpos hν) m (p := (t, y', ξ')) hξ' hJ
    rw [← hD₀] at h
    have he : (fun x : Space × Space ↦ Q N ν m (t, x.1, J ξ' • x.2)) =ᶠ[𝓝 (y', (J ξ')⁻¹ • ξ')]
        fun x ↦ Ψ (S.bandSumChartPoint N ν m t (J ξ') x) := by
      filter_upwards [hDc.eventually h] with x hx
      rw [hx]
      simp only [inv_smul_smul₀ hJ.ne']
    rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
    exact hj ⟨((ν, m, N m), (t, y', ξ')), hν, hy', hξ', hN m⟩ n hn

end VanishCloseBandSumCoefficients
end GraphJoinFailureSequence
end NLW
