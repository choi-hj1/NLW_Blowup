module

public import NLW.Acoustic.GraphJoinPlateauVanishing
public import NLW.Acoustic.VanishCloseTransportWindow

import all NLW.Acoustic.GraphJoinFailureSequence
import all NLW.Acoustic.GraphJoinPlateauVanishing
import all NLW.Acoustic.GraphJoinSignedDiagonalBalance
import all NLW.Acoustic.GraphJoinSignedMixedSynthesis
import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.LogFaceLowFrequency
import all NLW.Acoustic.VanishCloseTransportBand
import all NLW.Acoustic.VanishCloseTransportCommutator
import all NLW.Acoustic.VanishCloseTransportWindow
import all NLW.Scalar.HighSignedReconstruction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The finite-scale transport identity for fixed tests

Lemmas 8.9 and 8.10: the test is a fixed smooth function of the slow phase, the position and the
scaled covector, supported in a window of scaled covectors above the cutoff. Such tests are of order
zero uniformly in the scale, so the finite-scale transport identity applies. The auxiliary time
cutoffs equal one on the time support of the states and do not enter the final identity.

* `GraphJoinFailureSequence.windowTest`: the test at the physical variables of a member.
* `GraphJoinFailureSequence.tendsto_fixedWindowBalance`: the identity for the failure sequence.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ComplexConjugate SchwartzMap Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "PT" => ℝ × Space × Space
local notation "WT" => WeylPhaseAmbient × Space × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "Jb" => japaneseBracket
local notation "νs" => highSignedShiftMeasure
local notation "Slice" => ℝ → Space → Space → ℂ

/-- The jets of a fixed compactly supported test are bounded. -/
private theorem exists_fixed_jet_bound {Φ : WT → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hΦc : HasCompactSupport Φ) :
    ∃ C ≥ (0 : ℝ), ∀ r ≤ 14, ∀ x, ‖iteratedFDeriv ℝ r Φ x‖ ≤ C := by
  have h (r : ℕ) : ∃ C : ℝ, ∀ x, ‖iteratedFDeriv ℝ r Φ x‖ ≤ C :=
    (hΦ.continuous_iteratedFDeriv (by simp)).bounded_above_of_compact_support (hΦc.iteratedFDeriv r)
  choose C hC using h
  refine ⟨∑ r ∈ Finset.range 15, |C r|, Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun r hr x ↦ ?_⟩
  exact ((hC r x).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun r ↦ |C r|) (fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hr)))

/-- A fixed test at scale `H ≤ 1` is of order zero in the radian covector. -/
private theorem fixed_dilated_jet_le {Φ : WT → ℝ} (hΦ : ContDiff ℝ ∞ Φ) {C R : ℝ} (hC : 0 ≤ C)
    (hR : 0 ≤ R) (hΦC : ∀ r ≤ 14, ∀ x, ‖iteratedFDeriv ℝ r Φ x‖ ≤ C)
    (hΦR : ∀ θ y ζ, R < ‖ζ‖ → Φ (θ, y, ζ) = 0) (θ : WeylPhaseAmbient) {H : ℝ} (hH : 0 < H)
    (hH₁ : H ≤ 1) {r : ℕ} (hr : r ≤ 14) (y ξ : Space) :
    ‖iteratedFDeriv ℝ r (fun x : Space × Space ↦ Φ (θ, x.1, H • (Jb ξ • x.2)))
      (y, (Jb ξ)⁻¹ • ξ)‖ ≤ C * (R + 1) ^ 14 := by
  have hξ := japaneseBracket_pos ξ
  have hR₁ : 1 ≤ R + 1 := le_add_of_nonneg_left hR
  by_cases h : H * Jb ξ ≤ R + 1
  · let T : Space × Space →L[ℝ] WT := (0 : Space × Space →L[ℝ] WeylPhaseAmbient).prod
      ((ContinuousLinearMap.fst ℝ Space Space).prod
        ((H * Jb ξ) • ContinuousLinearMap.snd ℝ Space Space))
    let G (z : WT) : ℝ := Φ ((θ, 0, 0) + z)
    have hG : ContDiff ℝ ∞ G := hΦ.comp (contDiff_const.add contDiff_id)
    have he : (fun x : Space × Space ↦ Φ (θ, x.1, H • (Jb ξ • x.2))) = G ∘ T := by
      funext x
      change _ = Φ (θ + 0, 0 + x.1, 0 + (H * Jb ξ) • x.2)
      rw [add_zero, zero_add, zero_add, mul_smul]
    have hT : ‖T‖ ≤ R + 1 := by
      refine T.opNorm_le_bound (zero_le_one.trans hR₁) fun x ↦ ?_
      change ‖((0 : WeylPhaseAmbient), x.1, (H * Jb ξ) • x.2)‖ ≤ _
      have hx : ‖(H * Jb ξ) • x.2‖ ≤ (R + 1) * ‖x‖ := by
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg hH.le hξ.le)]
        exact mul_le_mul h (norm_snd_le x) (norm_nonneg _) (zero_le_one.trans hR₁)
      refine norm_prod_le_iff.mpr ⟨?_, norm_prod_le_iff.mpr
        ⟨(norm_fst_le x).trans (le_mul_of_one_le_left (norm_nonneg _) hR₁), hx⟩⟩
      change ‖(0 : WeylPhaseAmbient)‖ ≤ _
      rw [norm_zero]
      positivity
    rw [he, T.iteratedFDeriv_comp_right hG _ (by simp)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine mul_le_mul ?_ ((pow_le_pow_left₀ (norm_nonneg _) hT r).trans (pow_le_pow_right₀ hR₁ hr))
      (by positivity) hC
    have hs : iteratedFDeriv ℝ r G (T (y, (Jb ξ)⁻¹ • ξ)) =
        iteratedFDeriv ℝ r Φ ((θ, 0, 0) + T (y, (Jb ξ)⁻¹ • ξ)) :=
      iteratedFDeriv_comp_add_left (𝕜 := ℝ) (f := Φ) r (θ, 0, 0) _
    rw [hs]
    exact hΦC r hr _
  · have hin : Continuous (fun x : Space × Space ↦ ‖H • (Jb ξ • x.2)‖) := by fun_prop
    have hlt : R < ‖H • (Jb ξ • (Jb ξ)⁻¹ • ξ)‖ := by
      rw [smul_inv_smul₀ hξ.ne', norm_smul, Real.norm_of_nonneg hH.le]
      have h₁ := mul_le_mul_of_nonneg_left (japaneseBracket_le_one_add_norm ξ) hH.le
      rw [mul_add, mul_one] at h₁
      linarith only [h₁, not_le.mp h, hH₁]
    have he : (fun x : Space × Space ↦ Φ (θ, x.1, H • (Jb ξ • x.2))) =ᶠ[𝓝 (y, (Jb ξ)⁻¹ • ξ)]
        fun _ ↦ 0 := by
      filter_upwards [continuousAt_const.eventually_lt hin.continuousAt hlt] with x hx
      exact hΦR _ _ _ hx
    have hz : iteratedFDeriv ℝ r (fun _ : Space × Space ↦ (0 : ℝ)) (y, (Jb ξ)⁻¹ • ξ) = 0 := by simp
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ he r).eq_of_nhds, hz, norm_zero]
    positivity

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)

/-- A fixed test of the slow phase, the position and the scaled covector, at the physical variables
of the extracted member. -/
@[expose] def windowTest (Φ : WT → ℝ) (m : ℕ) (p : PT) : ℝ :=
  Φ ((S.bandPhase m p.1).1, p.2.1, S.bandScale m p.1 • p.2.2)

private theorem contDiff_windowTest {Φ : WT → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (m : ℕ) :
    ContDiff ℝ ∞ (S.windowTest Φ m) := by
  have hH : ContDiff ℝ ∞ (S.bandScale m) :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  exact hΦ.comp (((contDiff_fst.comp (S.contDiff_bandPhase m)).comp contDiff_fst).prodMk
    ((contDiff_fst.comp contDiff_snd).prodMk
      ((hH.comp contDiff_fst).smul (contDiff_snd.comp contDiff_snd))))

/-- Pairings with the modes only see the amplitude at the time support of the states. -/
private theorem bandPair_congr {m : ℕ} {q r : Slice} (h : ∀ t ∈ S.bandTimeSupport m, q t = r t) :
    S.bandPair m q = S.bandPair m r ∧ S.bandSumPair m q = S.bandSumPair m r ∧
      graphJoinMidpointPairing νs q (S.bandDisplacement m) (S.bandDisplacement m) =
        graphJoinMidpointPairing νs r (S.bandDisplacement m) (S.bandDisplacement m) := by
  have hk {u v : FT → ℂ} (hv : ∀ t ∉ S.bandTimeSupport m, ∀ x, v (t, x) = 0) :
      graphJoinMidpointPairing νs q u v = graphJoinMidpointPairing νs r u v := by
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    by_cases ht : p.2.1 ∈ S.bandTimeSupport m
    · simp only [highPhysicalMidpointKernel, h _ ht]
    · have hz : v p.2 = 0 := hv p.2.1 ht p.2.2
      simp only [highPhysicalMidpointKernel, hz, map_zero, mul_zero]
  have hm (plus : Bool) : ∀ t ∉ S.bandTimeSupport m, ∀ x, S.bandMode m plus (t, x) = 0 :=
    fun t ht x ↦ S.bandMode_eq_zero_off_time m t ht x plus
  have hd : ∀ t ∉ S.bandTimeSupport m, ∀ x, S.bandDisplacement m (t, x) = 0 := fun t ht x ↦ by
    change S.bandMode m true (t, x) + S.bandMode m false (t, x) = 0
    rw [hm true t ht x, hm false t ht x, add_zero]
  refine ⟨?_, ?_, hk hd⟩
  · change (graphJoinMidpointPairing νs q (S.bandMode m true) (S.bandMode m true)).re -
      (graphJoinMidpointPairing νs q (S.bandMode m false) (S.bandMode m false)).re =
      (graphJoinMidpointPairing νs r (S.bandMode m true) (S.bandMode m true)).re -
      (graphJoinMidpointPairing νs r (S.bandMode m false) (S.bandMode m false)).re
    rw [hk (hm true), hk (hm false)]
  · unfold bandSumPair
    rw [hk (hm true), hk (hm false)]

/-- Lemmas 8.9 and 8.10: the finite-scale transport identity of the failure sequence for a fixed
smooth test of the slow phase, the position and the scaled covector, supported in a window of scaled
covectors above the cutoff. All remaining hypotheses concern the coefficients.
-/
theorem tendsto_fixedWindowBalance
    {K : Set Space} (hK : IsCompact K) {y₀ : Space} (hy₀ : y₀ ∉ K)
    (hδ : 0 < δ) (hc₀ : 0 ≤ c₀) {K₀ : ℝ}
    (hF : ∀ h ∈ Ioo (0 : ℝ) h₀, (F h).EnergyBounds δ 0 1 K₀)
    (hb : ∀ m i j, ContDiff ℝ ∞ (S.metric (S.σ m) i j))
    (hbE : ∀ m i j p, p.2 ∉ K → S.metric (S.σ m) i j p = if i = j then 1 else 0)
    {M κ : ℝ} (hM : 0 < M) (hκ : 0 < κ)
    (hbj : ∀ m t i j r, r ≤ 30 → ∀ y,
      ‖iteratedFDeriv ℝ r (fun x ↦ S.metric (S.σ m) i j (t, x)) y‖ ≤ M)
    (hell : ∀ m p (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, S.metric (S.σ m) i j p * (ξ i * ξ j))
    (hB : ∀ m, ContDiff ℝ ∞ (S.drift (S.σ m))) (hBE : ∀ m p, p.2 ∉ K → S.drift (S.σ m) p = 0)
    {M₁ : ℝ} (hM₁ : 0 ≤ M₁) (hBj : ∀ m i t r, r ≤ 12 → ∀ y : Space,
      ‖iteratedFDeriv ℝ r (fun x : Space ↦ S.drift (S.σ m) (t, x) i) y‖ ≤ M₁)
    {D : ℝ} (hrate : ∀ m t, ∃ P : WeylAmplitudeBounds
      (graphJoinMaterialRateAmplitude (S.metric (S.σ m)) (S.drift (S.σ m)) t) 0,
        P.C₀ = D ∧ P.C₁ = D ∧ P.C₂ = D)
    (hV : ∀ m, ContDiff ℝ ∞ (S.rapidPotential (S.σ m)))
    (hW : ∀ m, ContDiff ℝ ∞ (S.slowPotential (S.σ m)))
    (b₁ : ℕ → ℝ → Fin 3 → Fin 3 → 𝓢(Space, ℂ))
    (hb₁ : ∀ m t i j y,
      ↑(if i = j then (1 : ℝ) else 0) + b₁ m t i j y = (S.metric (S.σ m) i j (t, y) : ℂ))
    (hsym : ∀ m p i j, S.metric (S.σ m) i j p = S.metric (S.σ m) j i p)
    (hbJ : ∀ m, ∃ D > (0 : ℝ), ∀ i j r, r ≤ 30 → ∀ z,
      ‖iteratedFDeriv ℝ r (S.metric (S.σ m) i j) z‖ ≤ D)
    {Φ : WT → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hΦc : HasCompactSupport Φ)
    (hΦK : ∀ θ y ζ, y ∉ K → Φ (θ, y, ζ) = 0) (hΦ₀ : ∀ θ y ζ, ‖ζ‖ < 3 → Φ (θ, y, ζ) = 0) :
    let f := S.windowTest Φ
    Tendsto (fun m ↦
      S.bandPair m (fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦
        graphJoinFixedCovectorTimeDerivative (fun p ↦ (f m p : ℂ)) (t, y, ξ))) +
      S.bandPair m (fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦
        vanishCloseTransportBracket (vanishCloseDriftSymbol (S.drift (S.σ m))) (f m) (t, y, ξ))) -
      S.bandSumPair m (fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦
        vanishCloseTransportBracket (vanishCloseRootSymbol (S.metric (S.σ m))) (f m) (t, y, ξ))) -
      (graphJoinMidpointPairing νs (fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦
        vanishCloseTransportBracket (vanishCloseRapidSymbol (S.metric (S.σ m)) (S.bandScale m)
          (S.rapidPotential (S.σ m))) (f m) (t, y, ξ)))
        (S.bandDisplacement m) (S.bandDisplacement m)).re +
      S.bandPair m (fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦
        ((vanishCloseDampingSymbol (S.metric (S.σ m)) (S.drift (S.σ m)) S.cStar (t, y, ξ) *
          f m (t, y, ξ) : ℝ) : ℂ)))) atTop (𝓝 0) := by
  intro f
  obtain ⟨χ, hχ, -⟩ := S.exists_common_band_slab_cutoffs (n := fun j ↦ (j : ℝ))
    tendsto_natCast_atTop_atTop zero_lt_one (fun _ ↦ 0)
  obtain ⟨C, hC, hΦC⟩ := exists_fixed_jet_bound hΦ hΦc
  obtain ⟨R₀, hR₀⟩ := (hΦc.isCompact.image (continuous_snd.comp continuous_snd)).isBounded.subset_closedBall
    (0 : Space)
  let R := max R₀ 0
  have hR : 0 ≤ R := le_max_right _ _
  have hΦR (θ : WeylPhaseAmbient) (y ζ : Space) (h : R < ‖ζ‖) : Φ (θ, y, ζ) = 0 :=
    image_eq_zero_of_notMem_tsupport fun hs ↦ by
      have h' : ζ ∈ Metric.closedBall (0 : Space) R₀ := hR₀ ⟨(θ, y, ζ), hs, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at h'
      exact absurd (h'.trans (le_max_left _ _)) (not_le.mpr h)
  have hH (m : ℕ) (t : ℝ) : 0 < S.bandScale m t := mul_pos (S.k_pos _) (Real.exp_pos _)
  have hHs (m : ℕ) : ContDiff ℝ ∞ (S.bandScale m) :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  -- the test with the time cutoff, set to zero at the finitely many large scales
  let G (m : ℕ) (p : PT) : ℝ := if S.k (S.σ m) < 1 then χ m p.1 * f m p else 0
  have hG (m : ℕ) : ContDiff ℝ ∞ (G m) := by
    by_cases hk : S.k (S.σ m) < 1
    · simp only [G, hk, ite_true]
      exact ((hχ m).1.comp contDiff_fst).mul (S.contDiff_windowTest hΦ m)
    · simp only [G, hk, ite_false]
      exact contDiff_const
  have hGc (m : ℕ) : HasCompactSupport (G m) := by
    let E (z : ℝ × Space × Space) : PT := (z.1, z.2.1, (S.bandScale m z.1)⁻¹ • z.2.2)
    have hE : Continuous E := continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
      ((((hHs m).continuous.comp continuous_fst).inv₀ fun z ↦ (hH m z.1).ne').smul
        (continuous_snd.comp continuous_snd)))
    refine HasCompactSupport.intro (((hχ m).2.1.isCompact.prod
      (hΦc.isCompact.image continuous_snd)).image hE) fun p hp ↦ ?_
    have hz : χ m p.1 * f m p = 0 := by
      by_contra hne
      refine hp ⟨(p.1, p.2.1, S.bandScale m p.1 • p.2.2),
        ⟨subset_tsupport _ (left_ne_zero_of_mul hne),
          ⟨_, subset_tsupport _ (right_ne_zero_of_mul hne), rfl⟩⟩, ?_⟩
      change (p.1, p.2.1, (S.bandScale m p.1)⁻¹ • S.bandScale m p.1 • p.2.2) = p
      rw [inv_smul_smul₀ (hH m p.1).ne']
    simp only [G, hz, ite_self]
  have hzero {m : ℕ} {p : PT} (h : f m p = 0) : G m p = 0 := by
    simp only [G, h, mul_zero, ite_self]
  have hχ₁ (m : ℕ) (t : ℝ) : |χ m t| ≤ 1 := by
    have h := (hχ m).2.2.2.1 ⟨t, rfl⟩
    rw [abs_of_nonneg h.1]
    exact h.2
  have hGA (m : ℕ) (p : PT) : |G m p| ≤ C := by
    have h₁ : |f m p| ≤ C := by
      have h := hΦC 0 (Nat.zero_le _) ((S.bandPhase m p.1).1, p.2.1, S.bandScale m p.1 • p.2.2)
      rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    by_cases hk : S.k (S.σ m) < 1
    · simp only [G, hk, ite_true]
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hχ₁ m p.1)).trans h₁
    · simp only [G, hk, ite_false, abs_zero]
      exact hC
  have hGj (m : ℕ) (t : ℝ) (r : ℕ) (hr : r ≤ 14) (y ξ : Space) : ‖iteratedFDeriv ℝ r
      (fun x : Space × Space ↦ G m (t, x.1, Jb ξ • x.2)) (y, (Jb ξ)⁻¹ • ξ)‖ ≤
        (C * (R + 1) ^ 14) * Jb ξ ^ (0 : ℝ) := by
    rw [Real.rpow_zero, mul_one]
    have hC' : 0 ≤ C * (R + 1) ^ 14 := by positivity
    by_cases hk : S.k (S.σ m) < 1 ∧ t ∈ tsupport (χ m)
    · have ht : 0 ≤ t := ((hχ m).2.2.1 hk.2).le
      let P (x : Space × Space) : ℝ :=
        Φ ((S.bandPhase m t).1, x.1, S.bandScale m t • (Jb ξ • x.2))
      have hP : ContDiff ℝ ∞ P := hΦ.comp (contDiff_const.prodMk (contDiff_fst.prodMk
        (contDiff_const.fun_smul (contDiff_const.fun_smul contDiff_snd))))
      have he : (fun x : Space × Space ↦ G m (t, x.1, Jb ξ • x.2)) = fun x ↦ χ m t * P x := by
        funext x
        simp only [G, hk.1, ite_true]
        rfl
      have hP' : ContDiffAt ℝ r P (y, (Jb ξ)⁻¹ • ξ) := hP.contDiffAt.of_le (by simp)
      have hd : iteratedFDeriv ℝ r (fun x ↦ χ m t * P x) (y, (Jb ξ)⁻¹ • ξ) =
          χ m t • iteratedFDeriv ℝ r P (y, (Jb ξ)⁻¹ • ξ) :=
        iteratedFDeriv_const_smul_apply (a := χ m t) hP'
      rw [he, hd, norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hχ₁ m t)).trans
        (fixed_dilated_jet_le hΦ hC hR hΦC hΦR _ (hH m t)
          ((carrierScale_mem_Icc (S.k_pos _).le hδ.le ht).2.trans hk.1.le) hr y ξ)
    · have he : (fun x : Space × Space ↦ G m (t, x.1, Jb ξ • x.2)) = fun _ ↦ 0 := by
        funext x
        by_cases hk' : S.k (S.σ m) < 1
        · have hz : χ m t = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hk ⟨hk', h⟩
          simp only [G, hz, zero_mul, ite_self]
        · simp only [G, hk', ite_false]
      have hz : iteratedFDeriv ℝ r (fun _ : Space × Space ↦ (0 : ℝ)) (y, (Jb ξ)⁻¹ • ξ) = 0 := by simp
      rw [he, hz, norm_zero]
      exact hC'
  have hlim := S.tendsto_windowBalance hK hy₀ hδ hc₀ hF hb hbE hM hκ hbj hell hB hBE hM₁ hBj hrate
    hV hW b₁ hb₁ hG hGc (fun m t y ξ hy ↦ hzero (hΦK _ _ _ hy)) le_rfl (by norm_num)
    (by positivity) hGj hGA (fun m t y ξ h ↦ hzero (hΦ₀ _ _ _ (by
      rw [norm_smul, Real.norm_of_nonneg (hH m t).le]
      have hle : ‖ξ‖ ≤ Jb ξ := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
      exact (mul_le_mul_of_nonneg_left hle (hH m t).le).trans_lt h))) hsym hbJ
  refine hlim.congr' ?_
  filter_upwards [S.eventually_small] with m hk
  have hslice (t : ℝ) (ht : t ∈ S.bandTimeSupport m) (w : Space × Space) :
      G m (t, w) = f m (t, w) := by
    have h₁ : χ m t = 1 := ((hχ m).2.2.2.2 t ht).eq_of_nhds
    simp only [G, hk, ite_true, h₁, one_mul]
  have hbr (P : PT → ℝ) (t : ℝ) (ht : t ∈ S.bandTimeSupport m) :
      highSignedShiftAmplitude 0 (fun y ξ ↦ vanishCloseTransportBracket P (G m) (t, y, ξ)) =
        highSignedShiftAmplitude 0 (fun y ξ ↦ vanishCloseTransportBracket P (f m) (t, y, ξ)) := by
    unfold vanishCloseTransportBracket
    simp only [hslice t ht]
  have htime (t : ℝ) (ht : t ∈ S.bandTimeSupport m) :
      highSignedShiftAmplitude 0 (fun y ξ ↦ graphJoinFixedCovectorTimeDerivative
        (fun p ↦ (G m p : ℂ)) (t, y, ξ)) =
      highSignedShiftAmplitude 0 (fun y ξ ↦ graphJoinFixedCovectorTimeDerivative
        (fun p ↦ (f m p : ℂ)) (t, y, ξ)) := by
    refine congrArg (highSignedShiftAmplitude 0) (funext fun y ↦ funext fun ξ ↦ ?_)
    have he : (fun p ↦ (G m p : ℂ)) =ᶠ[𝓝 (t, y, ξ)] fun p ↦ (f m p : ℂ) := by
      filter_upwards [(continuous_fst.continuousAt (x := (t, y, ξ))).eventually
        ((hχ m).2.2.2.2 t ht)] with p hp
      have hp' : χ m p.1 = 1 := hp
      simp only [G, hk, ite_true, hp', one_mul]
    unfold graphJoinFixedCovectorTimeDerivative
    rw [he.fderiv_eq]
  have hdamp (t : ℝ) (ht : t ∈ S.bandTimeSupport m) :
      highSignedShiftAmplitude 0 (fun y ξ ↦ ((vanishCloseDampingSymbol (S.metric (S.σ m))
        (S.drift (S.σ m)) S.cStar (t, y, ξ) * G m (t, y, ξ) : ℝ) : ℂ)) =
      highSignedShiftAmplitude 0 (fun y ξ ↦ ((vanishCloseDampingSymbol (S.metric (S.σ m))
        (S.drift (S.σ m)) S.cStar (t, y, ξ) * f m (t, y, ξ) : ℝ) : ℂ)) := by
    simp only [hslice t ht]
  rw [(S.bandPair_congr htime).1, (S.bandPair_congr (hbr _)).1, (S.bandPair_congr (hbr _)).2.1,
    (S.bandPair_congr (hbr _)).2.2, (S.bandPair_congr hdamp).1]

end GraphJoinFailureSequence
end NLW
