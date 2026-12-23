module

public import NLW.Acoustic.VanishCloseHighFaceActual
public import NLW.Acoustic.VanishCloseTransportRapid

import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.VanishCloseHighFaceActual
import all NLW.Acoustic.VanishCloseHighFaceBalance
import all NLW.Acoustic.VanishCloseHighFaceFamily
import all NLW.Acoustic.VanishCloseHighFaceFormula
import all NLW.Acoustic.VanishCloseTransportRapid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The rapid term of the signed equation

Section 8.7, for (8.13) on the face `k = ∞`: the part of the root with the rapid potential has the
size `𝒱 / k²`. On the support of the test `k = l N` with `l ≥ η`, so its bracket with the test is
`N⁻²` times a symbol of order zero, and its pairings with the displacement tend to zero, under the
hypotheses of `tendsto_highRapid`.

* `highRapidWeight`: a smooth function equal to `(1 / l)²` on the support of the test.
* `rapidBracket_eq`: the rapid bracket.
* `tendsto_highRapid`: the pairings tend to zero.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "PT" => ℝ × Space × Space
local notation "RayR" => ResolvedRayPhase Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "νs" => highSignedShiftMeasure

/-- A smooth function of the compact radius `R = l / (1 + l)`, equal to `(1 / l)²` for `R ≥ r₀ / 2` and
to zero for `R ≤ r₀ / 4`. -/
@[expose] def highRapidWeight (r₀ R : ℝ) : ℝ :=
  Real.smoothTransition (4 * R / r₀ - 1) * ((1 - R) / R) ^ 2

theorem contDiff_highRapidWeight {r₀ : ℝ} (hr₀ : 0 < r₀) : ContDiff ℝ ∞ (highRapidWeight r₀) := by
  refine contDiff_iff_contDiffAt.mpr fun R ↦ ?_
  rcases lt_or_ge R (r₀ / 4) with h | h
  · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds h] with x hx
    have hz : Real.smoothTransition (4 * x / r₀ - 1) = 0 := Real.smoothTransition.zero_of_nonpos (by
      rw [sub_nonpos, div_le_one hr₀]
      linarith only [hx])
    rw [highRapidWeight, hz, zero_mul]
  · have hR : R ≠ 0 := ((by positivity : 0 < r₀ / 4).trans_le h).ne'
    exact (Real.smoothTransition.contDiff.contDiffAt.comp R (((contDiffAt_const.mul contDiffAt_id
      ).div_const _).sub contDiffAt_const)).mul
        (((contDiffAt_const.sub contDiffAt_id).div contDiffAt_id hR).pow 2)

theorem highRapidWeight_eq {r₀ a : ℝ} (hr₀ : 0 < r₀) (ha : 0 < a) (h : r₀ ≤ a / (1 + a)) :
    highRapidWeight r₀ (a / (1 + a)) = 1 / a ^ 2 := by
  have h₁ : Real.smoothTransition (4 * (a / (1 + a)) / r₀ - 1) = 1 :=
    Real.smoothTransition.one_of_one_le (by
      rw [le_sub_iff_add_le, le_div_iff₀ hr₀]
      linarith only [h, hr₀])
  have h₂ : 1 - a / (1 + a) = 1 / (1 + a) := by
    field_simp
    ring
  rw [highRapidWeight, h₁, h₂, one_mul, div_div_div_cancel_right₀ (by positivity), one_div_pow]

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a₀ outer : ℝ} {ho : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a₀ outer ho rate L₁ L₂ Bcomp F g)

/-- The argument `c h λ` of the relative magnitude at a member. -/
@[expose] def highMagnitude (c : ℝ) (m : ℕ) (p : PT) : ℝ :=
  c * S.highScale m p.1 * highRootAt (S.metric (S.σ m)) p.1 p.2

/-- The rapid bracket without the factor `N⁻²`. -/
@[expose] def highRapidSym (c r₀ : ℝ) (f : RayR → ℝ) (N : ℕ → ℝ) (m : ℕ) (p : PT) : ℝ :=
  highRapidWeight r₀ (S.highMagnitude c m p / (1 + S.highMagnitude c m p)) * S.highRootSym c f N m p

variable {S} {R : ℝ} {L : GraphJoinPlateauLimitSymbols R} {M κ : ℝ}

section Slices

variable (hL : S.VanishCloseHighCoefficients L M κ) (hδ : 0 < δ) (hκ : 0 < κ) {c r₀ R₁ : ℝ}
  (hc : 0 < c) (hr₀ : 0 < r₀) {f : RayR → ℝ} (hf : ContDiff ℝ ∞ f)
  (hfr : ∀ q : RayR, q.2.2.1 < r₀ → f q = 0)
  (hfy : ∀ q : RayR, q.2.1 ∉ closedBall (0 : Space) R₁ → f q = 0) {N : ℕ → ℝ}
  (hN : ∀ m, 1 ≤ N m) {χ : ℕ → ℝ → ℝ} (hχs : ∀ m, ContDiff ℝ ∞ (χ m))
  (hχ : ∀ m, tsupport (χ m) ⊆ Ioi (0 : ℝ)) (hχ₁ : ∀ m t, |χ m t| ≤ 1)
  (hχk : ∀ m, highSmall δ c r₀ M < S.k (S.σ m) → χ m = 0)

include hL hδ hκ hc hr₀ hf hfr hfy hN hχs hχ hχ₁ hχk

/-- The rapid symbols, times the cutoffs `χ m`, have order zero, uniformly in the member. -/
theorem exists_highRapid_slices :
    VanishCloseHighSlices (closedBall (0 : Space) R₁)
      (fun m p ↦ χ m p.1 * S.highRapidSym c r₀ f N m p) ∧
        ∀ m, ContDiff ℝ ∞ fun p : PT ↦ χ m p.1 * S.highRapidSym c r₀ f N m p := by
  refine hL.exists_highFamily hδ hκ hc hr₀ hfr hfy hN
    (Ψ := fun x ↦ highRapidWeight r₀ (x.radius c) * highChartRoot c f x)
    (fun x hx ↦ ((contDiff_highRapidWeight hr₀).contDiffAt.comp x (contDiffAt_radius hx)).mul
      (contDiffAt_highChartRoot hx hf))
    (fun m _ t _ r hr w hw ↦ ?_) (fun _ _ _ _ h ↦ (germ_zero h).mono fun _ hp ↦ by
      simp only [highRapidSym, highRootSym, hp.2.1, mul_zero]) hχs hχ hχ₁ hχk
  unfold highRapidSym highMagnitude
  rw [highRootSym_chart hL hκ hc hf hN hr hw]
  congr 2
  exact (highChartAt_radius (S.highScale_pos m t) hr c w).symm

omit hχs hχ₁ in
/-- The rapid bracket with the test is `N⁻²` times the rapid symbol. -/
private theorem rapidBracket_eq (m : ℕ) (p : PT) :
    vanishCloseTransportBracket (vanishCloseRapidSymbol (S.metric (S.σ m)) (S.bandScale m)
      (S.rapidPotential (S.σ m))) (fun p ↦ χ m p.1 * S.highTestAt c f N m p.1 p.2) p =
    ((-(S.rapidPotential (S.σ m) p.1 * c ^ 2 /
      (2 * max 1 (Real.log (1 / S.bandScale m p.1)) ^ 2)) *
        (χ m p.1 * S.highRapidSym c r₀ f N m p) : ℝ) : ℂ) := by
  by_cases hχ₀ : χ m p.1 = 0
  · unfold vanishCloseTransportBracket highSignedHamilton
    simp only [hχ₀, zero_mul, mul_zero, Complex.ofReal_zero]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h0 : fderiv ℝ (fun _ : Space × Space ↦ (0 : ℂ)) p.2 = 0 := fderiv_const_apply 0
    rw [h0]
    change _ * (0 : ℂ) - _ * (0 : ℂ) = 0
    rw [mul_zero, mul_zero, sub_zero]
  have hm : S.k (S.σ m) ≤ highSmall δ c r₀ M := by
    by_contra! h
    exact hχ₀ (by rw [hχk m h, Pi.zero_apply])
  have ht : 0 < p.1 := hχ m (subset_tsupport _ hχ₀)
  let Λ := highRootAt (S.metric (S.σ m)) p.1
  have hΛ₀ : 0 < Λ p.2 := Real.sqrt_pos.mpr (hL.radicand_pos hκ m p.1 p.2)
  obtain ⟨DΛ, hDΛ, -⟩ := hasFDerivAt_highRootAt (t := p.1) (w := p.2)
    (fun i j ↦ (hL.smooth_metric m i j).differentiable (by simp)) (hL.radicand_pos hκ m p.1 p.2)
  let K := S.rapidPotential (S.σ m) p.1 / (2 * S.bandScale m p.1 ^ 2)
  have hrap : (fun w ↦ vanishCloseRapidSymbol (S.metric (S.σ m)) (S.bandScale m)
      (S.rapidPotential (S.σ m)) (p.1, w)) = fun w ↦ K * (Λ w)⁻¹ := by
    funext w
    unfold vanishCloseRapidSymbol vanishCloseReciprocalSymbol
    rw [vanishCloseRootSymbol_eq]
  have hDr : HasFDerivAt (fun w ↦ K * (Λ w)⁻¹) (K • (-(Λ p.2 ^ 2)⁻¹) • DΛ) p.2 :=
    ((hasDerivAt_inv hΛ₀.ne').comp_hasFDerivAt p.2 hDΛ).const_mul K
  have htest : DifferentiableAt ℝ (S.highTestAt c f N m p.1) p.2 := by
    rcases hL.test_cases hδ hc hr₀ hfr hfy N m hm ht with h | h
    · have h₁ : S.highTestAt c f N m p.1 =ᶠ[𝓝 p.2] fun _ ↦ 0 :=
        (continuous_const.prodMk continuous_id : Continuous fun w : Space × Space ↦
          (p.1, w)).continuousAt.eventually h
      exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq h₁
    · have hne : p.2.2 ≠ 0 := norm_pos_iff.mp (one_pos.trans_le h.2.1)
      exact (highPoisson_highProduct (H := Λ) (θ := S.highPhase m p.1) (a := c * S.highScale m p.1)
        ((contDiff_vanishCloseFrequencyCutoff (one_pos.trans_le (hN m))).differentiable (by simp) _)
        (hf.differentiable (by simp)) hDΛ.differentiableAt hne
        (mul_pos hc (S.highScale_pos m p.1)).le hΛ₀).1
  have hDt := htest.hasFDerivAt.const_mul (χ m p.1)
  have hbr := vanishCloseTransportBracket_eq
    (H := vanishCloseRapidSymbol (S.metric (S.σ m)) (S.bandScale m) (S.rapidPotential (S.σ m)))
    (f := fun p : PT ↦ χ m p.1 * S.highTestAt c f N m p.1 p.2) (p := p)
    (by rw [hrap]; exact hDr.differentiableAt) hDt.differentiableAt
  rw [hbr]
  congr 1
  rw [hrap]
  have hpois : vanishCloseHighPoisson (fun w ↦ K * (Λ w)⁻¹)
      (fun w ↦ χ m p.1 * S.highTestAt c f N m p.1 w) p.2 =
        K * -(Λ p.2 ^ 2)⁻¹ * χ m p.1 * S.highRootSym c f N m p := by
    unfold highRootSym vanishCloseHighPoisson
    rw [hDr.fderiv, hDt.fderiv, show fderiv ℝ (highRootAt (S.metric (S.σ m)) p.1) p.2 = DΛ from
      hDΛ.fderiv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    let DT := fderiv ℝ (S.highTestAt c f N m p.1) p.2
    let v := EuclideanSpace.basisFun (Fin 3) ℝ i
    change K * (-(Λ p.2 ^ 2)⁻¹ * DΛ (0, v)) * (χ m p.1 * DT (v, 0)) -
      K * (-(Λ p.2 ^ 2)⁻¹ * DΛ (v, 0)) * (χ m p.1 * DT (0, v)) =
        K * -(Λ p.2 ^ 2)⁻¹ * χ m p.1 * (DΛ (0, v) * DT (v, 0) - DΛ (v, 0) * DT (0, v))
    ring
  rw [hpois]
  have hh := S.highScale_pos m p.1
  have ha : 0 < S.highMagnitude c m p := mul_pos (mul_pos hc hh) hΛ₀
  -- where the magnitude is small the bracket is zero
  rcases lt_or_ge (S.highMagnitude c m p / (1 + S.highMagnitude c m p)) r₀ with hr | hr
  · have hz : S.highRootSym c f N m p = 0 := by
      rcases hL.test_cases hδ hc hr₀ hfr hfy N m hm ht with h | h
      · exact (germ_zero h).self_of_nhds.2.1 _
      · have hne : p.2.2 ≠ 0 := norm_pos_iff.mp (one_pos.trans_le h.2.1)
        have h₁ := highRootSym_chart (m := m) (t := p.1) hL hκ hc hf hN one_pos (w := p.2) hne
        rw [one_smul] at h₁
        have hrad := highChartAt_radius (b := S.metric (S.σ m)) (B := S.drift (S.σ m)) (t := p.1)
          (θ := S.highPhase m p.1) (R := N m) (ν := S.highRate m p.1) hh one_pos c p.2
        rw [one_smul] at hrad
        have hpt : ((S.highChartPoint N m p.1 1 p.2).point c).2.2.1 < r₀ := by
          change (S.highChartPoint N m p.1 1 p.2).radius c < r₀
          rw [show (S.highChartPoint N m p.1 1 p.2).radius c = _ from hrad]
          exact hr
        have hD0 : fderiv ℝ f ((S.highChartPoint N m p.1 1 p.2).point c) = 0 := by
          have he : f =ᶠ[𝓝 ((S.highChartPoint N m p.1 1 p.2).point c)] fun _ ↦ 0 := by
            filter_upwards [continuous_snd.snd.fst.continuousAt.eventually (gt_mem_nhds hpt)]
              with q' hq'
            exact hfr q' hq'
          rw [he.fderiv_eq]
          exact fderiv_const_apply 0
        rw [show S.highRootSym c f N m p = _ from h₁, highChartRoot, hfr _ hpt, hD0]
        change _ * (0 : ℝ) - 0 * _ = 0
        rw [mul_zero, zero_mul, sub_zero]
    simp only [highRapidSym, hz, mul_zero]
  · unfold highRapidSym
    rw [highRapidWeight_eq hr₀ ha hr]
    have hn : 0 < max 1 (Real.log (1 / S.bandScale m p.1)) := one_pos.trans_le (le_max_left _ _)
    have hH : 0 < S.bandScale m p.1 := mul_pos (S.k_pos _) (Real.exp_pos _)
    have hs : S.highScale m p.1 = S.bandScale m p.1 / max 1 (Real.log (1 / S.bandScale m p.1)) := rfl
    change S.rapidPotential (S.σ m) p.1 / (2 * S.bandScale m p.1 ^ 2) * -(Λ p.2 ^ 2)⁻¹ * χ m p.1 * _ =
      -(S.rapidPotential (S.σ m) p.1 * c ^ 2 /
        (2 * max 1 (Real.log (1 / S.bandScale m p.1)) ^ 2)) *
          (χ m p.1 * (1 / (c * S.highScale m p.1 * Λ p.2) ^ 2 * S.highRootSym c f N m p))
    rw [hs]
    generalize max 1 (Real.log (1 / S.bandScale m p.1)) = n at hn
    field_simp

/-- Section 8.7, for (8.13) on the face `k = ∞`: the pairings of the rapid bracket with states which
are bounded in `L²` tend to zero. The rapid potential is bounded by `K₀`. -/
theorem tendsto_highRapid {K₀ : ℝ} (hV : ∀ m t, |S.rapidPotential (S.σ m) t| ≤ K₀)
    (hVs : ∀ m, Continuous (S.rapidPotential (S.σ m))) {X : ℕ → FT → ℂ}
    (hXm : ∀ m, Measurable (X m)) (hX : ∀ m, MemLp (X m) 2 MFT) {B : ℝ}
    (hXB : ∀ m, lpNorm (X m) 2 MFT ≤ B) :
    Tendsto (fun m ↦ (graphJoinMidpointPairing νs (fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦
      vanishCloseTransportBracket (vanishCloseRapidSymbol (S.metric (S.σ m)) (S.bandScale m)
        (S.rapidPotential (S.σ m))) (fun p ↦ χ m p.1 * S.highTestAt c f N m p.1 p.2) (t, y, ξ)))
          (X m) (X m)).re) atTop (𝓝 0) := by
  have hs := (exists_highRapid_slices hL hδ hκ hc hr₀ hf hfr hfy hN hχs hχ hχ₁ hχk).1
  obtain ⟨A, hA⟩ := hs.exists_amp_bound (isCompact_closedBall _ _)
  have hA₀ : 0 ≤ A := (norm_nonneg _).trans (hA 0 0 0 0)
  have hB₀ : 0 ≤ B := lpNorm_nonneg.trans (hXB 0)
  have hK₀ : 0 ≤ K₀ := (abs_nonneg _).trans (hV 0 0)
  let ℓ (m : ℕ) := Real.log (1 / S.k (S.σ m))
  have hℓ : Tendsto ℓ atTop atTop := (S.tendsto_bandLog one_pos).congr fun m ↦ div_one _
  let v (m : ℕ) (t : ℝ) : ℝ := -(S.rapidPotential (S.σ m) t * c ^ 2 /
    (2 * max 1 (Real.log (1 / S.bandScale m t)) ^ 2))
  -- the amplitude is `v` times the amplitude of the rapid symbol
  let q (m : ℕ) (t : ℝ) (z ξ : Space) : ℂ := (v m t : ℂ) *
    vanishCloseHighAmp (fun p ↦ χ m p.1 * S.highRapidSym c r₀ f N m p) t z ξ
  have hq (m : ℕ) : (fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦
      vanishCloseTransportBracket (vanishCloseRapidSymbol (S.metric (S.σ m)) (S.bandScale m)
        (S.rapidPotential (S.σ m))) (fun p ↦ χ m p.1 * S.highTestAt c f N m p.1 p.2) (t, y, ξ))) =
      q m := by
    funext t z ξ
    have he : (fun y ξ : Space ↦ vanishCloseTransportBracket (vanishCloseRapidSymbol
        (S.metric (S.σ m)) (S.bandScale m) (S.rapidPotential (S.σ m)))
          (fun p ↦ χ m p.1 * S.highTestAt c f N m p.1 p.2) (t, y, ξ)) = fun y ξ ↦
        (v m t : ℂ) * ((χ m t * S.highRapidSym c r₀ f N m (t, y, ξ) : ℝ) : ℂ) := by
      funext y ξ
      rw [rapidBracket_eq hL hδ hκ hc hr₀ hf hfr hfy hN hχ hχk m (t, y, ξ), Complex.ofReal_mul]
    rw [he, rapid_amplitude_const_mul]
    rfl
  have hvm (m : ℕ) : Measurable (v m) := by
    have hH : Continuous (S.bandScale m) := by
      unfold bandScale carrierScale
      fun_prop
    exact (((hVs m).measurable.mul_const _).div (((measurable_const.max
      ((measurable_const.div hH.measurable).log)).pow_const 2).const_mul 2)).neg
  have hbound (m : ℕ) (t : ℝ) (z ξ : Space) (hm : 1 ≤ ℓ m) :
      ‖q m t z ξ‖ ≤ K₀ * c ^ 2 / (2 * ℓ m ^ 2) * A := by
    by_cases hχ₀ : χ m t = 0
    · have h0 : vanishCloseHighAmp (fun p ↦ χ m p.1 * S.highRapidSym c r₀ f N m p) t z ξ = 0 :=
        vanishCloseHighAmp_eq_zero (fun y ↦ by rw [hχ₀, zero_mul]) z
      simp only [q, h0, mul_zero, norm_zero]
      positivity
    have ht : 0 < t := hχ m (subset_tsupport _ hχ₀)
    have hl : ℓ m ≤ max 1 (Real.log (1 / S.bandScale m t)) := by
      refine le_trans ?_ (le_max_right _ _)
      have hH : S.bandScale m t ≤ S.k (S.σ m) := (carrierScale_mem_Icc (S.k_pos _).le hδ.le ht.le).2
      have hH₀ : 0 < S.bandScale m t := mul_pos (S.k_pos _) (Real.exp_pos _)
      exact Real.log_le_log (one_div_pos.mpr (S.k_pos _)) (one_div_le_one_div_of_le hH₀ hH)
    have hl₀ : 0 < ℓ m := one_pos.trans_le hm
    simp only [q]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_div, abs_mul,
      abs_of_nonneg (sq_nonneg c), abs_of_nonneg (by positivity :
        0 ≤ 2 * max 1 (Real.log (1 / S.bandScale m t)) ^ 2)]
    refine mul_le_mul ?_ (hA m t z ξ) (norm_nonneg _) (by positivity)
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_right (hV m t) (sq_nonneg c))
      (by positivity) (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl₀.le hl 2) zero_le_two)
  have hlim : Tendsto (fun m ↦ (∫ _ : Space, K₀ * c ^ 2 / (2 * ℓ m ^ 2) * A ∂νs) * B * B) atTop
      (𝓝 0) := by
    have h₁ : Tendsto (fun m ↦ K₀ * c ^ 2 / (2 * ℓ m ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (((tendsto_pow_atTop two_ne_zero).comp hℓ).const_mul_atTop two_pos)
    have h₂ := (((h₁.mul_const A).const_mul (highSignedShiftMeasure.real univ)).mul_const B).mul_const B
    simp only [zero_mul, mul_zero] at h₂
    refine h₂.congr fun m ↦ ?_
    rw [integral_const, smul_eq_mul]
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hℓ.eventually_ge_atTop 1] with m hm
  rw [hq m, Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ((norm_integral_high_physical_midpoint_le measurable_id
    (((Complex.measurable_ofReal.comp (hvm m)).comp measurable_fst).mul (hs.measurable_amp m))
    (integrable_const _) (fun t z ξ ↦ hbound m t z ξ hm) (hXm m) (hXm m) (hX m) (hX m)).trans ?_)
  have hi : 0 ≤ ∫ _ : Space, K₀ * c ^ 2 / (2 * ℓ m ^ 2) * A ∂νs :=
    integral_nonneg fun _ ↦ by positivity
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hXB m) hi) (hXB m) lpNorm_nonneg
    (mul_nonneg hi hB₀)

end Slices

end GraphJoinFailureSequence

end NLW
