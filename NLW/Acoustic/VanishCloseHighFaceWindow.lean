module

public import NLW.Acoustic.VanishCloseHighFacePairings
public import NLW.Acoustic.VanishCloseHighFaceRapid

import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.LogFacePlateauRows
import all NLW.Acoustic.VanishCloseHighFaceActual
import all NLW.Acoustic.VanishCloseHighFaceBalance
import all NLW.Acoustic.VanishCloseHighFaceFamily
import all NLW.Acoustic.VanishCloseTransportBand
import all NLW.Acoustic.VanishCloseTransportCommutator
import all NLW.Acoustic.VanishCloseTransportFixed
import all NLW.Acoustic.VanishCloseTransportWindow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The transport equation (8.13) at finite scale with tests up to `k̂ = ∞`

Section 8.7, for (8.13) on the face `k = ∞`: the finite-scale transport balance for the tests of the
relative magnitude, cut off at a frequency which depends on the member. The rapid term tends to
zero, and the other terms are the pairings with the two symbols of (8.13). Their difference tends to
zero along the members.

* `VanishCloseHighBackground`: the hypotheses of the finite-scale balance on the coefficients.
* `tendsto_highTest_balance`: the difference of the pairings with the two symbols tends to zero.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace SchwartzMap Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "PT" => ℝ × Space × Space
local notation "RayR" => ResolvedRayPhase Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "νs" => highSignedShiftMeasure

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a₀ outer : ℝ} {ho : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a₀ outer ho rate L₁ L₂ Bcomp F g)

/-- The hypotheses of `tendsto_windowBalance` on the coefficients of the members, beyond smoothness,
symmetry and ellipticity of the metric: energy bounds, exterior values outside a compact set `K` which
contains the ball of the extraction, uniform spatial jets, the amplitude of the material rate, smooth
potentials, and joint jets for each member. -/
structure VanishCloseHighBackground (K : Set Space) : Prop where
  compact : IsCompact K
  proper : ∃ y₀ : Space, y₀ ∉ K
  contains : closedBall (0 : Space) (outer + 1) ⊆ K
  energy : ∃ K₀, ∀ h ∈ Ioo (0 : ℝ) h₀, (F h).EnergyBounds δ 0 1 K₀
  metric_exterior : ∀ m i j p, p.2 ∉ K → S.metric (S.σ m) i j p = if i = j then 1 else 0
  metric_jets : ∃ M > (0 : ℝ), ∀ m t i j r, r ≤ 30 → ∀ y,
    ‖iteratedFDeriv ℝ r (fun x ↦ S.metric (S.σ m) i j (t, x)) y‖ ≤ M
  drift_exterior : ∀ m p, p.2 ∉ K → S.drift (S.σ m) p = 0
  drift_jets : ∃ M ≥ (0 : ℝ), ∀ m i t r, r ≤ 12 → ∀ y : Space,
    ‖iteratedFDeriv ℝ r (fun x : Space ↦ S.drift (S.σ m) (t, x) i) y‖ ≤ M
  rate : ∃ D : ℝ, ∀ m t, ∃ P : WeylAmplitudeBounds
    (graphJoinMaterialRateAmplitude (S.metric (S.σ m)) (S.drift (S.σ m)) t) 0,
      P.C₀ = D ∧ P.C₁ = D ∧ P.C₂ = D
  rapid : ∀ m, ContDiff ℝ ∞ (S.rapidPotential (S.σ m))
  slow : ∀ m, ContDiff ℝ ∞ (S.slowPotential (S.σ m))
  perturbation : ∃ b₁ : ℕ → ℝ → Fin 3 → Fin 3 → 𝓢(Space, ℂ), ∀ m t i j y,
    ↑(if i = j then (1 : ℝ) else 0) + b₁ m t i j y = (S.metric (S.σ m) i j (t, y) : ℂ)
  joint_jets : ∀ m, ∃ D > (0 : ℝ), ∀ i j r, r ≤ 30 → ∀ z,
    ‖iteratedFDeriv ℝ r (S.metric (S.σ m) i j) z‖ ≤ D

variable {S} {L : GraphJoinPlateauLimitSymbols (outer + 1)} {M κ κc : ℝ}

section Balance

variable (hL : S.VanishCloseHighCoefficients L M κ) (hS : S.VanishCloseHighModes κc)
  {K : Set Space} (hG : S.VanishCloseHighBackground K) (hδ : 0 < δ) (hc₀ : 0 ≤ c₀) (hκ : 0 < κ)
  {c r₀ : ℝ} (hc : 0 < c) (hr₀ : 0 < r₀) {f : RayR → ℝ} (hf : VanishCloseHighTest ho r₀ f)
  {χ : ℕ → ℝ → ℝ} {T : ℕ → ℝ} (hT : S.VanishCloseHighCutoffs (highSmall δ c r₀ M) χ T)

/-- The test of a member with both cutoffs. -/
@[expose] def highCutTest (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a₀ outer ho rate L₁ L₂ Bcomp F g)
    (c : ℝ) (f : RayR → ℝ) (χ : ℕ → ℝ → ℝ) (T : ℕ → ℝ) (m : ℕ) (p : PT) : ℝ :=
  χ m p.1 * S.highTestAt c f (fun m ↦ 2 * T m) m p.1 p.2

include hL hδ hκ hc hr₀ hf hT

private theorem cutTest_slices :
    VanishCloseHighSlices (closedBall (0 : Space) (outer + 1)) (S.highCutTest c f χ T) ∧
      ∀ m, ContDiff ℝ ∞ (S.highCutTest c f χ T m) :=
  exists_highTest_slices hL hδ hκ hc hr₀ hf.smooth hf.radius hf.ball
    (fun m ↦ by linarith only [hT.one_le m]) hT.smooth hT.positive hT.bounded hT.small

omit hL hδ hκ hc hr₀ in
private theorem cutTest_compact (m : ℕ) : HasCompactSupport (S.highCutTest c f χ T m) := by
  have hT₀ : 0 < 2 * T m := by linarith only [hT.one_le m]
  refine HasCompactSupport.intro ((hT.compact m).isCompact.prod
    ((isCompact_closedBall (0 : Space) (outer + 1)).prod
      (isCompact_closedBall (0 : Space) (2 * (2 * T m))))) fun p hp ↦ ?_
  let q : RayR := (S.highPhase m p.1, p.2.1, c * S.highScale m p.1 *
    highRootAt (S.metric (S.σ m)) p.1 p.2 / (1 + c * S.highScale m p.1 *
      highRootAt (S.metric (S.σ m)) p.1 p.2), ‖p.2.2‖⁻¹ • p.2.2)
  have he : S.highCutTest c f χ T m p =
      χ m p.1 * (vanishCloseFrequencyCutoff (2 * T m) p.2.2 * f q) := rfl
  rw [he]
  by_cases ht : p.1 ∈ tsupport (χ m)
  swap
  · rw [image_eq_zero_of_notMem_tsupport ht, zero_mul]
  by_cases hy : p.2.1 ∈ closedBall (0 : Space) (outer + 1)
  swap
  · rw [hf.ball q hy, mul_zero, mul_zero]
  have hξ : p.2.2 ∉ closedBall (0 : Space) (2 * (2 * T m)) := fun h ↦ hp ⟨ht, hy, h⟩
  have h := not_le.mp (mt mem_closedBall_zero_iff.mpr hξ)
  have h' : 3 * (2 * T m) ^ 2 ≤ ‖p.2.2‖ ^ 2 := by
    have h₁ := pow_le_pow_left₀ (by positivity) h.le 2
    have h₂ : (2 * (2 * T m)) ^ 2 = 4 * (2 * T m) ^ 2 := by ring
    linarith only [h₁, h₂, sq_nonneg (2 * T m)]
  rw [vanishCloseFrequencyCutoff_zero hT₀ h', zero_mul, mul_zero]

omit hκ in
/-- The test is zero at scaled frequencies below three, when the logarithm is large. -/
private theorem cutTest_low (hlog : ∀ m, Real.log (1 / S.k (S.σ m)) < 3 * c * √(1 + 3 * M) / r₀ →
    χ m = 0) (m : ℕ) (t : ℝ) (y ξ : Space) (h : S.bandScale m t * J ξ < 3) :
    S.highCutTest c f χ T m (t, y, ξ) = 0 := by
  by_contra hne
  have hχ₀ : χ m t ≠ 0 := left_ne_zero_of_mul hne
  have ht : 0 < t := hT.positive m (subset_tsupport _ hχ₀)
  have hm : S.k (S.σ m) ≤ highSmall δ c r₀ M := by
    by_contra! hlt
    exact hχ₀ (by rw [hT.small m hlt, Pi.zero_apply])
  have hl : 3 * c * √(1 + 3 * M) / r₀ ≤ Real.log (1 / S.k (S.σ m)) := by
    by_contra! hlt
    exact hχ₀ (by rw [hlog m hlt, Pi.zero_apply])
  rcases hL.test_cases hδ hc hr₀ hf.radius hf.ball (fun m ↦ 2 * T m) m hm (p := (t, y, ξ)) ht with
    h₁ | h₁
  · exact right_ne_zero_of_mul hne h₁.self_of_nhds
  · have h₂ := h₁.2.2
    have hM : 0 ≤ M := (norm_nonneg _).trans (hL.norm_coeff_le m ht 0)
    have hs := Real.sqrt_pos.mpr (by positivity : 0 < 1 + 3 * M)
    have hl₁ : 1 ≤ Real.log (1 / S.k (S.σ m)) := (le_max_left 1 δ).trans (S.log_ge m hm)
    have hsc := S.highScale_eq hδ hl₁ ht.le
    have hd : 0 < Real.log (1 / S.k (S.σ m)) + δ * t := by positivity
    have hl₂ : 3 * c * √(1 + 3 * M) / r₀ ≤ Real.log (1 / S.k (S.σ m)) + δ * t := hl.trans hsc.2
    rw [div_le_iff₀ hr₀] at hl₂
    change r₀ ≤ c * S.highScale m t * √(1 + 3 * M) * J ξ at h₂
    rw [hsc.1] at h₂
    have h₃ : r₀ * (Real.log (1 / S.k (S.σ m)) + δ * t) ≤
        c * √(1 + 3 * M) * (S.bandScale m t * J ξ) := by
      calc _ ≤ c * (S.bandScale m t / (Real.log (1 / S.k (S.σ m)) + δ * t)) * √(1 + 3 * M) * J ξ *
            (Real.log (1 / S.k (S.σ m)) + δ * t) := mul_le_mul_of_nonneg_right h₂ hd.le
        _ = _ := by field_simp
    have h₄ := mul_lt_mul_of_pos_left h (mul_pos hc hs)
    linarith only [h₃, h₄, hl₂]

omit hL hδ hκ hc hr₀ hf hT in
/-- At the times of a member the four terms of the balance are those of the test without the cutoff in
time. -/
private theorem terms_eq (hL : S.VanishCloseHighCoefficients L M κ) (hκ : 0 < κ) {m : ℕ} {t : ℝ}
    (hG : ContDiff ℝ ∞ (S.highCutTest c f χ T m)) (hχ : χ m =ᶠ[𝓝 t] fun _ ↦ 1) (w : Space × Space) :
    graphJoinFixedCovectorTimeDerivative (fun p ↦ (S.highCutTest c f χ T m p : ℂ)) (t, w) +
        vanishCloseTransportBracket (vanishCloseDriftSymbol (S.drift (S.σ m)))
          (S.highCutTest c f χ T m) (t, w) +
      ((vanishCloseDampingSymbol (S.metric (S.σ m)) (S.drift (S.σ m)) S.cStar (t, w) *
        S.highCutTest c f χ T m (t, w) : ℝ) : ℂ) =
      ((χ m t * S.highSlowSym c f (fun m ↦ 2 * T m) S.cStar m (t, w) : ℝ) : ℂ) ∧
    vanishCloseTransportBracket (vanishCloseRootSymbol (S.metric (S.σ m)))
        (S.highCutTest c f χ T m) (t, w) =
      ((χ m t * S.highRootSym c f (fun m ↦ 2 * T m) m (t, w) : ℝ) : ℂ) := by
  let N (m : ℕ) := 2 * T m
  have h₁ : χ m t = 1 := hχ.eq_of_nhds
  have hsl : (fun v ↦ S.highCutTest c f χ T m (t, v)) = S.highTestAt c f N m t := by
    funext v
    change χ m t * S.highTestAt c f N m t v = _
    rw [h₁, one_mul]
  have hdf : DifferentiableAt ℝ (fun v ↦ S.highCutTest c f χ T m (t, v)) w :=
    ((hG.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)) w
  have hp : HasDerivAt (fun s : ℝ ↦ (s, w)) ((1 : ℝ), ((0 : Space), (0 : Space))) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t w)
  have hFD : HasFDerivAt (S.highCutTest c f χ T m) (fderiv ℝ (S.highCutTest c f χ T m) (t, w))
      (t, w) := ((hG.differentiable (by simp)) (t, w)).hasFDerivAt
  have hD : HasDerivAt (fun s ↦ S.highCutTest c f χ T m (s, w))
      (fderiv ℝ (S.highCutTest c f χ T m) (t, w) (1, 0, 0)) t :=
    HasFDerivAt.comp_hasDerivAt (f := fun s : ℝ ↦ (s, w)) t hFD hp
  have ht : fderiv ℝ (S.highCutTest c f χ T m) (t, w) (1, 0, 0) =
      deriv (fun s ↦ S.highTestAt c f N m s w) t := by
    have he : (fun s ↦ S.highCutTest c f χ T m (s, w)) =ᶠ[𝓝 t]
        fun s ↦ S.highTestAt c f N m s w := by
      filter_upwards [hχ] with s hs
      change χ m s * S.highTestAt c f N m s w = _
      rw [hs, one_mul]
    rw [← hD.deriv, he.deriv_eq]
  have hc₁ : graphJoinFixedCovectorTimeDerivative (fun p ↦ (S.highCutTest c f χ T m p : ℂ)) (t, w) =
      ((deriv (fun s ↦ S.highTestAt c f N m s w) t : ℝ) : ℂ) := by
    have h := (Complex.ofRealCLM.hasFDerivAt.comp (t, w) hFD).fderiv
    unfold graphJoinFixedCovectorTimeDerivative
    rw [← ht]
    exact congrArg (fun T : PT →L[ℝ] ℂ ↦ T (1, 0, 0)) h
  have hm : DifferentiableAt ℝ (fun v ↦ vanishCloseDriftSymbol (S.drift (S.σ m)) (t, v)) w := by
    have h := (highMomentumAt_gradients (b := S.metric (S.σ m)) (θ := S.highPhase m t) (h := 1)
      (R := 1) (ν := 0) (r := 1) (t := t) ((hL.smooth_drift m).differentiable (by simp)) w).1
    rwa [one_smul] at h
  have hr : DifferentiableAt ℝ (fun v ↦ vanishCloseRootSymbol (S.metric (S.σ m)) (t, v)) w := by
    obtain ⟨D, hD, -⟩ := hasFDerivAt_highRootAt (t := t) (w := w)
      (fun i j ↦ (hL.smooth_metric m i j).differentiable (by simp)) (hL.radicand_pos hκ m t w)
    have he : (fun v ↦ vanishCloseRootSymbol (S.metric (S.σ m)) (t, v)) =
        highRootAt (S.metric (S.σ m)) t := funext fun v ↦ vanishCloseRootSymbol_eq (t, v)
    rw [he]
    exact hD.differentiableAt
  have hc₂ := vanishCloseTransportBracket_eq (p := (t, w)) hm hdf
  have hc₃ := vanishCloseTransportBracket_eq (p := (t, w)) hr hdf
  change _ = ((vanishCloseHighPoisson (highMomentumAt (S.drift (S.σ m)) t)
    (fun v ↦ S.highCutTest c f χ T m (t, v)) w : ℝ) : ℂ) at hc₂
  have he : (fun v ↦ vanishCloseRootSymbol (S.metric (S.σ m)) (t, v)) =
      highRootAt (S.metric (S.σ m)) t := funext fun v ↦ vanishCloseRootSymbol_eq (t, v)
  change _ = ((vanishCloseHighPoisson (fun v ↦ vanishCloseRootSymbol (S.metric (S.σ m)) (t, v))
    (fun v ↦ S.highCutTest c f χ T m (t, v)) w : ℝ) : ℂ) at hc₃
  rw [hsl] at hc₂ hc₃
  rw [he] at hc₃
  refine ⟨?_, ?_⟩
  · rw [hc₁, hc₂, show S.highCutTest c f χ T m (t, w) = S.highTestAt c f N m t w from
      congrFun hsl w, h₁, one_mul, ← Complex.ofReal_add, ← Complex.ofReal_add]
    rfl
  · rw [hc₃, h₁, one_mul]
    rfl

include hS hG hc₀ in
/-- Section 8.7, for (8.13) on the face `k = ∞`: the finite-scale form of this equation for tests of
the relative magnitude which do not vanish at `l = ∞` (`l` is the relative frequency `k̂` of the
paper). The difference of the pairings with the two symbols tends to zero; the rapid term has been
removed. The hypothesis `hlog` says that the cutoff in time is zero at the members with a small
logarithm. -/
theorem tendsto_highTest_balance
    (hlog : ∀ m, Real.log (1 / S.k (S.σ m)) < 3 * c * √(1 + 3 * M) / r₀ → χ m = 0) :
    Tendsto (fun m ↦
      S.bandPair m (vanishCloseHighAmp fun p ↦
        χ m p.1 * S.highSlowSym c f (fun m ↦ 2 * T m) S.cStar m p) -
      S.bandSumPair m (vanishCloseHighAmp fun p ↦
        χ m p.1 * S.highRootSym c f (fun m ↦ 2 * T m) m p)) atTop (𝓝 0) := by
  obtain ⟨y₀, hy₀⟩ := hG.proper
  obtain ⟨K₀, hF⟩ := hG.energy
  obtain ⟨Mb, hMb, hbj⟩ := hG.metric_jets
  obtain ⟨M₁, hM₁, hBj⟩ := hG.drift_jets
  obtain ⟨Dr, hrate⟩ := hG.rate
  obtain ⟨b₁, hb₁⟩ := hG.perturbation
  obtain ⟨hs, hsm⟩ := cutTest_slices hL hδ hκ hc hr₀ hf hT
  have hcp := fun m ↦ cutTest_compact (S := S) (c := c) hf hT m
  obtain ⟨C, hC, hj⟩ := hs.jets
  have hA (m : ℕ) (p : PT) : |S.highCutTest c f χ T m p| ≤ C := by
    have h := hj m p.1 0 (Nat.zero_le _) p.2.1 p.2.2
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
    simpa only [smul_inv_smul₀ (japaneseBracket_pos p.2.2).ne', Prod.mk.eta] using h
  have hwin := S.tendsto_windowBalance hG.compact hy₀ hδ hc₀ hF hL.smooth_metric hG.metric_exterior
    hMb hκ hbj hL.elliptic hL.smooth_drift hG.drift_exterior hM₁ hBj hrate hG.rapid hG.slow b₁ hb₁
    hsm hcp (fun m t y ξ hy ↦ hs.exterior m t y ξ fun h ↦ hy (hG.contains h)) (s := 0) le_rfl
    (by norm_num) hC (fun m t r hr y ξ ↦ (hj m t r hr y ξ).trans_eq (by
      rw [Real.rpow_zero, mul_one])) hA (cutTest_low hL hδ hc hr₀ hf hT hlog) hL.symmetric
    hG.joint_jets
  -- the rapid term
  obtain ⟨B₁, hB₁⟩ := (hS.free true).2.1
  obtain ⟨B₂, hB₂⟩ := (hS.free false).2.1
  have hXm (m : ℕ) : Measurable (S.bandDisplacement m) :=
    (hS.measurable true m).add (hS.measurable false m)
  have hX (m : ℕ) : MemLp (S.bandDisplacement m) 2 MFT :=
    ((hS.free true).1 m).add ((hS.free false).1 m)
  have hXB (m : ℕ) : lpNorm (S.bandDisplacement m) 2 MFT ≤ B₁ + B₂ :=
    (lpNorm_add_le ((hS.free true).1 m) one_le_two).trans (add_le_add (hB₁ m) (hB₂ m))
  have hrap := tendsto_highRapid hL hδ hκ hc hr₀ hf.smooth hf.radius hf.ball
    (N := fun m ↦ 2 * T m) (fun m ↦ by linarith only [hT.one_le m]) hT.smooth hT.positive hT.bounded
    hT.small (fun m t ↦ (hF _ (S.mem _).1).rapid_bound _) (fun m ↦ (hG.rapid m).continuous) hXm hX hXB
  have hlim := hwin.add hrap
  rw [add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hT.one] with m hone
  -- the sum of the three signed terms
  have hZ (plus : Bool) : Measurable (S.bandMode m plus) ∧ MemLp (S.bandMode m plus) 2 MFT :=
    ⟨hS.measurable plus m, (hS.free plus).1 m⟩
  have hGC : ContDiff ℝ ∞ fun p ↦ (S.highCutTest c f χ T m p : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (hsm m)
  have hcC : HasCompactSupport fun p ↦ (S.highCutTest c f χ T m p : ℂ) :=
    (hcp m).comp_left Complex.ofReal_zero
  let f₁ : PT → ℂ := graphJoinFixedCovectorTimeDerivative
    fun p ↦ (S.highCutTest c f χ T m p : ℂ)
  let f₂ : PT → ℂ := vanishCloseTransportBracket (vanishCloseDriftSymbol (S.drift (S.σ m)))
    (S.highCutTest c f χ T m)
  let f₃ (p : PT) : ℂ := ((vanishCloseDampingSymbol (S.metric (S.σ m)) (S.drift (S.σ m)) S.cStar p *
    S.highCutTest c f χ T m p : ℝ) : ℂ)
  have h₁s : ContDiff ℝ ∞ f₁ := (hGC.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have h₁c : HasCompactSupport f₁ := by
    refine (hcC.fderiv (𝕜 := ℝ)).mono' fun p hp ↦ subset_tsupport _ fun h ↦ hp ?_
    change fderiv ℝ (fun p ↦ (S.highCutTest c f χ T m p : ℂ)) p (1, 0, 0) = 0
    rw [h]
    rfl
  have hdr : ContDiff ℝ ∞ (vanishCloseDriftSymbol (S.drift (S.σ m))) := by
    unfold vanishCloseDriftSymbol
    refine ContDiff.sum fun i _ ↦ ?_
    have hpr (i : Fin 3) : ContDiff ℝ ∞ fun v : Space ↦ v i :=
      (EuclideanSpace.proj (𝕜 := ℝ) i : Space →L[ℝ] ℝ).contDiff
    exact ((hpr i).comp ((hL.smooth_drift m).comp (contDiff_fst.prodMk contDiff_snd.fst))).mul
      ((hpr i).comp contDiff_snd.snd)
  have h₂s : ContDiff ℝ ∞ f₂ := contDiff_transportBracket hdr (hsm m)
  have h₂c : HasCompactSupport f₂ := hasCompactSupport_transportBracket (hsm m) (hcp m)
  have hda : ContDiff ℝ ∞ (vanishCloseDampingSymbol (S.metric (S.σ m)) (S.drift (S.σ m)) S.cStar) :=
    (contDiff_materialRate_joint (hL.smooth_metric m) (hL.smooth_drift m)
      fun p ξ ↦ (by positivity : 0 ≤ κ * ‖ξ‖ ^ 2).trans (hL.elliptic m p ξ)).sub contDiff_const
  have h₃s : ContDiff ℝ ∞ f₃ := Complex.ofRealCLM.contDiff.comp (hda.mul (hsm m))
  have h₃c : HasCompactSupport f₃ := (hcp m).mul_left.comp_left Complex.ofReal_zero
  have hadd₁ := S.bandPair_symbol_add (m := m) hZ h₁s h₁c h₂s h₂c
  have h₁₂s : ContDiff ℝ ∞ (f₁ + f₂) := h₁s.add h₂s
  have h₁₂c : HasCompactSupport (f₁ + f₂) := h₁c.add h₂c
  have hadd₂ := S.bandPair_symbol_add (m := m) hZ h₁₂s h₁₂c h₃s h₃c
  have hslow : S.bandPair m (symbolAmplitude (f₁ + f₂ + f₃)) =
      S.bandPair m (vanishCloseHighAmp fun p ↦
        χ m p.1 * S.highSlowSym c f (fun m ↦ 2 * T m) S.cStar m p) := by
    refine (S.bandPair_congr fun t ht ↦ ?_).1
    refine congrArg (highSignedShiftAmplitude 0) (funext fun y ↦ funext fun ξ ↦ ?_)
    exact (terms_eq hL hκ (hsm m) (hone t ht) (y, ξ)).1
  have hroot : S.bandSumPair m (fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦
      vanishCloseTransportBracket (vanishCloseRootSymbol (S.metric (S.σ m)))
        (S.highCutTest c f χ T m) (t, y, ξ))) =
      S.bandSumPair m (vanishCloseHighAmp fun p ↦
        χ m p.1 * S.highRootSym c f (fun m ↦ 2 * T m) m p) := by
    refine (S.bandPair_congr fun t ht ↦ ?_).2.1
    refine congrArg (highSignedShiftAmplitude 0) (funext fun y ↦ funext fun ξ ↦ ?_)
    exact (terms_eq hL hκ (hsm m) (hone t ht) (y, ξ)).2
  rw [← hslow, hadd₂, hadd₁, ← hroot]
  change S.bandPair m (symbolAmplitude f₁) + S.bandPair m (symbolAmplitude f₂) - _ - _ +
    S.bandPair m (symbolAmplitude f₃) + _ = _
  have hreal (a b c d e : ℝ) : a + b - c - d + e + d = a + b + e - c := by ring
  exact hreal _ _ _ _ _

end Balance

end GraphJoinFailureSequence

end NLW
