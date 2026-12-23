module

public import NLW.Acoustic.VanishCloseTransportFixed

import all NLW.Acoustic.GraphJoinFailureSequence
import all NLW.Acoustic.GraphJoinPlateauVanishing
import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.VanishCloseTransportBand
import all NLW.Acoustic.VanishCloseTransportFixed
import all NLW.Acoustic.VanishCloseTransportWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The finite-scale transport identity with the relative magnitude as a variable

Section 8.7, for (8.13) on the face `k = ∞`: the test is a fixed smooth function of the slow phase,
the position and the covector `H ξ / N`, with `H` the scale `h` of the paper and `N = max 1 (log (1
/ H))` the scale of the logarithmic slot of the carrier. It is supported away from the zero
covector, so the scaled frequency `H |ξ|` tends to infinity on its support, and here also in a
bounded set of covectors. The paper allows test functions which are smooth up to `k̂ = ∞`; that
extension is not made here.

The identity is an instance of `GraphJoinFailureSequence.tendsto_windowBalance`: such tests are of
order zero uniformly in the scale. The time derivative of `N` is contained in the first pairing, and
the rapid bracket, of size `𝒱 / k²`, is kept as in that theorem.

* `GraphJoinFailureSequence.highTest`: the test at the physical variables of a member.
* `GraphJoinFailureSequence.tendsto_highBalance`: the identity for the failure sequence.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ComplexConjugate SchwartzMap Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "PT" => ℝ × Space × Space
local notation "WT" => WeylPhaseAmbient × Space × Space
local notation "Jb" => japaneseBracket
local notation "νs" => highSignedShiftMeasure
local notation "Slice" => ℝ → Space → Space → ℂ

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)

/-- The scale `H / N` of the covector in the logarithmic slot, `N = max 1 (log (1 / H))`. -/
@[expose] def highScale (m : ℕ) (t : ℝ) : ℝ :=
  S.bandScale m t / max 1 (Real.log (1 / S.bandScale m t))

/-- A fixed test of the slow phase, the position and the covector `H ξ / N`, at the physical
variables of the extracted member. -/
@[expose] def highTest (Φ : WT → ℝ) (m : ℕ) (p : PT) : ℝ :=
  Φ ((S.bandPhase m p.1).1, p.2.1, S.highScale m p.1 • p.2.2)

private theorem highScale_eq (hδ : 0 < δ) {m : ℕ} (hk : 1 ≤ Real.log (1 / S.k (S.σ m))) {t : ℝ}
    (ht : 0 ≤ t) : S.highScale m t =
      S.bandScale m t / (Real.log (1 / S.k (S.σ m)) + δ * t) ∧
        Real.log (1 / S.k (S.σ m)) ≤ Real.log (1 / S.k (S.σ m)) + δ * t := by
  have h₀ := S.k_pos (S.σ m)
  have hl : Real.log (1 / S.bandScale m t) = Real.log (1 / S.k (S.σ m)) + δ * t := by
    change Real.log (1 / (S.k (S.σ m) * Real.exp (-δ * t))) = _
    rw [one_div, one_div, Real.log_inv, Real.log_inv, Real.log_mul h₀.ne' (Real.exp_pos _).ne',
      Real.log_exp]
    ring
  have h₁ : Real.log (1 / S.k (S.σ m)) ≤ Real.log (1 / S.k (S.σ m)) + δ * t :=
    le_add_of_nonneg_right (mul_nonneg hδ.le ht)
  exact ⟨by rw [highScale, hl, max_eq_right (hk.trans h₁)], h₁⟩

/-- Section 8.7, for (8.13) on the face `k = ∞`: the finite-scale transport identity of the failure
sequence for a fixed smooth compactly supported test of the slow phase, the position and the
covector `H ξ / N`, supported away from the zero covector. All remaining hypotheses concern the
coefficients. -/
theorem tendsto_highBalance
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
    (hΦK : ∀ θ y ζ, y ∉ K → Φ (θ, y, ζ) = 0) {η : ℝ} (hη : 0 < η)
    (hΦ₀ : ∀ θ y ζ, ‖ζ‖ < η → Φ (θ, y, ζ) = 0) :
    let f := S.highTest Φ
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
  obtain ⟨R₀, hR₀⟩ :=
    (hΦc.isCompact.image
      (continuous_snd.comp continuous_snd)).isBounded.subset_closedBall (0 : Space)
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
  let ℓ (m : ℕ) : ℝ := Real.log (1 / S.k (S.σ m))
  let Good (m : ℕ) : Prop := S.k (S.σ m) < 1 ∧ max 1 (3 / η) ≤ ℓ m
  have hgood : ∀ᶠ m in atTop, Good m := by
    have h : Tendsto ℓ atTop atTop :=
      (S.tendsto_bandLog zero_lt_one).congr fun m ↦ div_one _
    exact S.eventually_small.and (h.eventually_ge_atTop _)
  have hσ₀ {m : ℕ} (hm : Good m) {t : ℝ} (ht : 0 ≤ t) := S.highScale_eq hδ
    ((le_max_left _ _).trans hm.2) ht
  have hlpos {m : ℕ} (hm : Good m) {t : ℝ} (ht : 0 ≤ t) : max 1 (3 / η) ≤ ℓ m + δ * t :=
    hm.2.trans (hσ₀ hm ht).2
  have hρpos (m : ℕ) (t : ℝ) : 0 < S.highScale m t :=
    div_pos (hH m t) (zero_lt_one.trans_le (le_max_left _ _))
  have hρle (m : ℕ) (hm : Good m) (t : ℝ) (ht : 0 ≤ t) : S.highScale m t ≤ 1 :=
    (div_le_self (hH m t).le (le_max_left _ _)).trans
      ((carrierScale_mem_Icc (S.k_pos _).le hδ.le ht).2.trans hm.1.le)
  -- the test with the time cutoff, set to zero at the finitely many large scales
  classical
  let G (m : ℕ) (p : PT) : ℝ := if Good m then χ m p.1 * f m p else 0
  have hρs {m : ℕ} (hm : Good m) {t : ℝ} (ht : t ∈ tsupport (χ m)) :
      ContDiffAt ℝ ∞ (S.highScale m) t := by
    have ht₀ : 0 < t := (hχ m).2.2.1 ht
    have hne : ℓ m + δ * t ≠ 0 :=
      (zero_lt_one.trans_le ((le_max_left _ _).trans (hlpos hm ht₀.le))).ne'
    refine ((hHs m).contDiffAt.div (contDiffAt_const.add
      (contDiffAt_const.mul contDiffAt_id)) hne).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds ht₀] with r hr
    exact (hσ₀ hm hr.le).1
  have hG (m : ℕ) : ContDiff ℝ ∞ (G m) := by
    by_cases hm : Good m
    · simp only [G, hm, ite_true]
      refine contDiff_iff_contDiffAt.mpr fun p ↦ ?_
      by_cases hp : p.1 ∈ tsupport (χ m)
      · refine ((hχ m).1.comp contDiff_fst).contDiffAt.mul (hΦ.contDiffAt.comp p ?_)
        exact ((contDiff_fst.comp (S.contDiff_bandPhase m)).comp contDiff_fst).contDiffAt.prodMk
          ((contDiff_fst.comp contDiff_snd).contDiffAt.prodMk
            (((hρs hm hp).comp p contDiffAt_fst).smul (contDiff_snd.comp contDiff_snd).contDiffAt))
      · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [(continuous_fst.continuousAt (x := p)).eventually
          ((isClosed_tsupport (χ m)).isOpen_compl.mem_nhds hp)] with r hr
        rw [image_eq_zero_of_notMem_tsupport hr, zero_mul]
    · simp only [G, hm, ite_false]
      exact contDiff_const
  have hGc (m : ℕ) : HasCompactSupport (G m) := by
    by_cases hm : Good m
    · let E (z : ℝ × Space × Space) : PT := (z.1, z.2.1, (S.highScale m z.1)⁻¹ • z.2.2)
      let Q : Set (ℝ × Space × Space) := tsupport (χ m) ×ˢ (Prod.snd '' tsupport Φ)
      have hQ : IsCompact Q := (hχ m).2.1.isCompact.prod (hΦc.isCompact.image continuous_snd)
      have hE : ContinuousOn E Q := fun z hz ↦ by
        have h : ContinuousAt (fun z : ℝ × Space × Space ↦ S.highScale m z.1) z :=
          (hρs hm hz.1).continuousAt.comp continuousAt_fst
        exact (continuousAt_fst.prodMk (continuousAt_snd.fst.prodMk
          ((h.inv₀ (hρpos m z.1).ne').smul continuousAt_snd.snd))).continuousWithinAt
      refine HasCompactSupport.intro (hQ.image_of_continuousOn hE) fun p hp ↦ ?_
      have hz : χ m p.1 * f m p = 0 := by
        by_contra hne
        refine hp ⟨(p.1, p.2.1, S.highScale m p.1 • p.2.2),
          ⟨subset_tsupport _ (left_ne_zero_of_mul hne),
            ⟨_, subset_tsupport _ (right_ne_zero_of_mul hne), rfl⟩⟩, ?_⟩
        change (p.1, p.2.1, (S.highScale m p.1)⁻¹ • S.highScale m p.1 • p.2.2) = p
        rw [inv_smul_smul₀ (hρpos m p.1).ne']
      simp only [G, hz, ite_self]
    · refine HasCompactSupport.intro isCompact_empty fun p _ ↦ ?_
      simp only [G, hm, ite_false]
  have hzero {m : ℕ} {p : PT} (h : f m p = 0) : G m p = 0 := by
    simp only [G, h, mul_zero, ite_self]
  have hχ₁ (m : ℕ) (t : ℝ) : |χ m t| ≤ 1 := by
    have h := (hχ m).2.2.2.1 ⟨t, rfl⟩
    rw [abs_of_nonneg h.1]
    exact h.2
  have hGA (m : ℕ) (p : PT) : |G m p| ≤ C := by
    have h₁ : |f m p| ≤ C := by
      have h := hΦC 0 (Nat.zero_le _) ((S.bandPhase m p.1).1, p.2.1, S.highScale m p.1 • p.2.2)
      rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    by_cases hm : Good m
    · simp only [G, hm, ite_true]
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hχ₁ m p.1)).trans h₁
    · simp only [G, hm, ite_false, abs_zero]
      exact hC
  have hGj (m : ℕ) (t : ℝ) (r : ℕ) (hr : r ≤ 14) (y ξ : Space) : ‖iteratedFDeriv ℝ r
      (fun x : Space × Space ↦ G m (t, x.1, Jb ξ • x.2)) (y, (Jb ξ)⁻¹ • ξ)‖ ≤
        (C * (R + 1) ^ 14) * Jb ξ ^ (0 : ℝ) := by
    rw [Real.rpow_zero, mul_one]
    have hC' : 0 ≤ C * (R + 1) ^ 14 := by positivity
    by_cases hk : Good m ∧ t ∈ tsupport (χ m)
    · have ht : 0 ≤ t := ((hχ m).2.2.1 hk.2).le
      let P (x : Space × Space) : ℝ :=
        Φ ((S.bandPhase m t).1, x.1, S.highScale m t • (Jb ξ • x.2))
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
        (fixed_dilated_jet_le hΦ hC hR hΦC hΦR _ (hρpos m t) (hρle m hk.1 t ht) hr y ξ)
    · have he : (fun x : Space × Space ↦ G m (t, x.1, Jb ξ • x.2)) = fun _ ↦ 0 := by
        funext x
        by_cases hm : Good m
        · have hz : χ m t = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hk ⟨hm, h⟩
          simp only [G, hz, zero_mul, ite_self]
        · simp only [G, hm, ite_false]
      have hz : iteratedFDeriv ℝ r (fun _ : Space × Space ↦ (0 : ℝ)) (y, (Jb ξ)⁻¹ • ξ) = 0 := by
        simp
      rw [he, hz, norm_zero]
      exact hC'
  have hGH (m : ℕ) (t : ℝ) (y ξ : Space) (h : S.bandScale m t * Jb ξ < 3) : G m (t, y, ξ) = 0 := by
    by_cases hk : Good m ∧ t ∈ tsupport (χ m)
    · have ht : 0 ≤ t := ((hχ m).2.2.1 hk.2).le
      refine hzero (hΦ₀ _ _ _ ?_)
      have hl := (le_max_right _ _).trans (hlpos hk.1 ht)
      have hl₀ : 0 < ℓ m + δ * t := (div_pos three_pos hη).trans_le hl
      have hle : ‖ξ‖ ≤ Jb ξ := Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)
      rw [norm_smul, Real.norm_of_nonneg (hρpos m t).le, (hσ₀ hk.1 ht).1, div_mul_eq_mul_div,
        div_lt_iff₀ hl₀]
      calc S.bandScale m t * ‖ξ‖ ≤ S.bandScale m t * Jb ξ :=
            mul_le_mul_of_nonneg_left hle (hH m t).le
        _ < 3 := h
        _ ≤ η * (ℓ m + δ * t) := by
          rw [mul_comm]
          exact (div_le_iff₀ hη).mp hl
    · by_cases hm : Good m
      · have hz : χ m t = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hk ⟨hm, h⟩
        simp only [G, hz, zero_mul, ite_self]
      · simp only [G, hm, ite_false]
  have hlim := S.tendsto_windowBalance hK hy₀ hδ hc₀ hF hb hbE hM hκ hbj hell hB hBE hM₁ hBj hrate
    hV hW b₁ hb₁ hG hGc (fun m t y ξ hy ↦ hzero (hΦK _ _ _ hy)) le_rfl (by norm_num)
    (by positivity) hGj hGA hGH hsym hbJ
  refine hlim.congr' ?_
  filter_upwards [hgood] with m hm
  have hslice (t : ℝ) (ht : t ∈ S.bandTimeSupport m) (w : Space × Space) :
      G m (t, w) = f m (t, w) := by
    have h₁ : χ m t = 1 := ((hχ m).2.2.2.2 t ht).eq_of_nhds
    simp only [G, hm, ite_true, h₁, one_mul]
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
      simp only [G, hm, ite_true, hp', one_mul]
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
