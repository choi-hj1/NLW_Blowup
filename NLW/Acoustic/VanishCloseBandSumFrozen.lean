module

public import NLW.Acoustic.VanishCloseBandSumChart
public import NLW.Acoustic.VanishCloseHighFaceCarrier
public import NLW.Acoustic.VanishCloseHighFaceTransport
public import NLW.Acoustic.VanishCloseHighFaceUniform
public import NLW.Acoustic.VanishCloseLowPreMetricSymbol

import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.VanishCloseBandSumChart
import all NLW.Acoustic.VanishCloseHighFaceUniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The frozen symbols at relative magnitude one

Section 8.9, (8.34): on the band `j` the relative magnitude `k / k_j` is close to one, because
consecutive centers have ratios tending to one, and the coefficients of a member are close to those
of the graph at the parameter zero. Hence the symbols on the bands are uniformly close to fixed
functions of the phases, the position and the direction.

* `vanishCloseBandSumRadial`: the chart points through their compact radius.
* `GraphJoinFailureSequence.bandSumRadialPoint_flat`: the chart points of a member.
* `VanishCloseBandSumCoefficients.exists_frozen_close`: the uniform closeness.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "PT" => ℝ × Space × Space
local notation "J" => japaneseBracket

/-- A chart point with its third parameter read as the compact radius `l / (1 + l)`, without the cutoff
in the frequency. -/
@[expose] def vanishCloseBandSumRadial (x : HighChart) : HighChart :=
  (x.1, (x.2.1.1, x.2.1.2.1, compactScaleMul x.2.1.2.2.1 x.length⁻¹, 0, 0), x.2.2)

theorem vanishCloseBandSumRadial_length (x : HighChart) :
    (vanishCloseBandSumRadial x).length = x.length := rfl

/-- The compact radius of the chart point. -/
theorem vanishCloseBandSumRadial_radius {x : HighChart} (hs : x.2.1.2.2.1 ∈ Icc (0 : ℝ) 1)
    (hl : 0 < x.length) : (vanishCloseBandSumRadial x).radius 1 = x.2.1.2.2.1 := by
  change compactScaleMul (compactScaleMul x.2.1.2.2.1 x.length⁻¹) (1 * x.length) = _
  rw [one_mul, compactScaleMul_compactScaleMul hs (inv_pos.mpr hl) hl, inv_mul_cancel₀ hl.ne']
  unfold compactScaleMul
  rw [mul_one, sub_add_cancel, div_one]

theorem highParameters_length_pos {R M κ : ℝ} (hκ : 0 < κ) {x : HighChart}
    (hx : x ∈ highParameters R M κ) : 0 < x.length :=
  Real.sqrt_pos.mpr (highParameters_subset hκ one_pos hx).2.1

/-- The chart points through their radius stay in the compact sets of parameters. -/
theorem vanishCloseBandSumRadial_mem {R M κ : ℝ} (hκ : 0 < κ) {x : HighChart}
    (hx : x ∈ highParameters R M κ) : vanishCloseBandSumRadial x ∈ highParameters R M κ := by
  have hl := highParameters_length_pos hκ hx
  refine ⟨hx.1, hx.2.1, ⟨hx.2.2.1.1, hx.2.2.1.2.1, vanishCloseHigh_scale_mem (inv_pos.mpr hl)
    hx.2.2.1.2.2.1, ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, hx.2.2.2.1, hx.2.2.2.2.1, ?_⟩
  change 1 / 9 ≤ (1 - (0 : ℝ)) ^ 2 + (0 : ℝ) ^ 2 * ‖x.2.2.1‖ ^ 2
  norm_num

theorem continuous_highChart_length : Continuous HighChart.length := by
  unfold HighChart.length HighChart.lengthSq HighChart.quad
  fun_prop

theorem continuousOn_vanishCloseBandSumRadial {R M κ : ℝ} (hκ : 0 < κ) :
    ContinuousOn vanishCloseBandSumRadial (highParameters R M κ) := by
  have hs : Continuous fun x : HighChart ↦ x.2.1.2.2.1 := continuous_snd.fst.snd.snd.fst
  have hi : ContinuousOn (fun x : HighChart ↦ x.length⁻¹) (highParameters R M κ) :=
    continuous_highChart_length.continuousOn.inv₀ fun x hx ↦ (highParameters_length_pos hκ hx).ne'
  have hm := hs.continuousOn.mul hi
  have hr : ContinuousOn (fun x : HighChart ↦ compactScaleMul x.2.1.2.2.1 x.length⁻¹)
      (highParameters R M κ) :=
    hm.div ((continuous_const.sub hs).continuousOn.add hm) fun x hx ↦
      (compactScaleMul_pos_denominator hx.2.2.1.2.2.1
        (inv_pos.mpr (highParameters_length_pos hκ hx))).ne'
  exact continuous_fst.continuousOn.prodMk ((continuous_snd.fst.fst.continuousOn.prodMk
    (continuous_snd.fst.snd.fst.continuousOn.prodMk (hr.prodMk continuousOn_const))).prodMk
      continuous_snd.snd.continuousOn)

/-- The parameters of the frozen coefficients at the phases `θ`, the position `y`, the direction `d` and
relative magnitude one. -/
@[expose] def vanishCloseBandSumFrozen {R : ℝ} (L : GraphJoinPlateauLimitSymbols R) (δ : ℝ)
    (θ : TorusPhase) (y d : Space) : HighChart :=
  (highSymbolJet L δ (0, (θ, y)), (θ, y, 1 / 2, 0, 0), (d, 0))

/-- The frozen parameters lie in one compact set. -/
theorem exists_vanishCloseBandSumFrozen_mem {R : ℝ} (L : GraphJoinPlateauLimitSymbols R)
    (hp₀ : L.p₀ = 0) (δ : ℝ) : ∃ M ≥ (0 : ℝ), ∃ κ > (0 : ℝ), ∀ θ ∈ torusPhaseSet,
      ∀ y ∈ closedBall (0 : Space) R, ∀ d : Space, ‖d‖ = 1 →
        vanishCloseBandSumFrozen L δ θ y d ∈ highParameters R M κ := by
  have hj : Continuous fun q : TorusPhase × Space ↦ highSymbolJet L δ (0, q) :=
    (continuous_highSymbolJet L δ).comp (continuous_const.prodMk continuous_id)
  obtain ⟨M, hM⟩ := ((isCompact_torusPhaseSet.prod (isCompact_closedBall (0 : Space) R)).image
    hj).isBounded.exists_norm_le
  obtain ⟨κ, hκ, hfr⟩ := exists_frozen_elliptic L
  refine ⟨max M 0, le_max_right _ _, κ, hκ, fun θ hθ y hy d hd ↦ ⟨mem_closedBall_zero_iff.mpr
    ((hM _ ⟨(θ, y), mk_mem_prod hθ hy, rfl⟩).trans (le_max_left _ _)), fun x ↦ ?_,
      ⟨hθ, hy, ⟨one_half_pos.le, one_half_lt_one.le⟩, ⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩, ?_, ?_, ?_⟩⟩
  · change κ * ‖x‖ ^ 2 ≤ HighChart.quad (fun i j ↦ highEntry i j (L.b (0, (θ, y)))) x
    rw [quad_highEntry, ← hp₀]
    exact hfr θ hθ y hy x
  · change ‖d‖ ^ 2 + (0 : ℝ) ^ 2 = 1
    rw [hd]
    norm_num
  · change 1 / 2 ≤ ‖d‖
    rw [hd]
    norm_num
  · change 1 / 9 ≤ (1 - (0 : ℝ)) ^ 2 + (0 : ℝ) ^ 2 * ‖d‖ ^ 2
    norm_num

/-- The frozen chart point in the notation of the limit symbols. -/
theorem vanishCloseBandSumRadial_frozen {R : ℝ} (L : GraphJoinPlateauLimitSymbols R) (δ : ℝ)
    (θ : TorusPhase) (y d : Space) : vanishCloseBandSumRadial (vanishCloseBandSumFrozen L δ θ y d) =
      highFrozenChart L δ θ y (compactScaleMul (1 / 2) (vanishCloseBandSumFrozen L δ θ y d).length⁻¹) d :=
  rfl

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)

/-- The parameters of a member at the compact radius `u`. -/
@[expose] def bandSumRadialPoint (u : ℝ) (m : ℕ) (p : PT) : HighChart :=
  (highCoeffAt (S.metric (S.σ m)) (S.drift (S.σ m)) (p.1, p.2.1), (S.highPhase m p.1, p.2.1, u, 0, 0),
    ((J p.2.2)⁻¹ • p.2.2, (J p.2.2)⁻¹))

variable {S}

/-- The magnitude of a member through the length of the parameters. -/
theorem bandSumMagnitude_eq_length (u : ℝ) (m : ℕ) (p : PT) :
    S.bandSumMagnitude m p = S.bandScale m p.1 * J p.2.2 * (S.bandSumRadialPoint u m p).length := by
  have hJ := japaneseBracket_pos p.2.2
  have h := highRootAt_eq (b := S.metric (S.σ m)) (B := S.drift (S.σ m)) (t := p.1)
    (θ := S.highPhase m p.1) (h := 1) (R := 1) (ν := 0) hJ (p.2.1, (J p.2.2)⁻¹ • p.2.2)
  simp only [smul_inv_smul₀ hJ.ne'] at h
  rw [bandSumMagnitude_eq_highRoot, mul_assoc]
  exact congrArg (S.bandScale m p.1 * ·) h

/-- The chart point of a band, without the cutoff in the frequency, through the compact radius of
`k / ν`. -/
theorem bandSumRadialPoint_flat (N : ℕ → ℝ) {ν : ℝ} (hν : 0 < ν) (m : ℕ) (p : PT)
    (hl : 0 < (S.bandSumRadialPoint 0 m p).length) :
    (S.bandSumChartPoint N ν m p.1 (J p.2.2) (p.2.1, (J p.2.2)⁻¹ • p.2.2)).flat =
      vanishCloseBandSumRadial (S.bandSumRadialPoint
        (S.bandSumMagnitude m p / ν / (1 + S.bandSumMagnitude m p / ν)) m p) := by
  have hJ := japaneseBracket_pos p.2.2
  have hH := S.bandScale_pos m p.1
  let u := S.bandSumMagnitude m p / ν / (1 + S.bandSumMagnitude m p / ν)
  let l := (S.bandSumRadialPoint u m p).length
  have hl' : 0 < l := hl
  have hk : S.bandSumMagnitude m p / ν = S.bandScale m p.1 / ν * J p.2.2 * l := by
    rw [bandSumMagnitude_eq_length u]
    ring
  have hs : compactScaleMul u l⁻¹ =
      S.bandScale m p.1 / ν * J p.2.2 / (1 + S.bandScale m p.1 / ν * J p.2.2) := by
    have h := compactScaleMul_div_one_add (k := S.bandSumMagnitude m p / ν) (r := l⁻¹)
      (by rw [hk]; positivity) (inv_pos.mpr hl')
    refine h.trans ?_
    rw [hk, mul_assoc _ l, mul_inv_cancel₀ hl'.ne', mul_one]
  change (_, (_, _, S.bandScale m p.1 / ν * J p.2.2 / (1 + S.bandScale m p.1 / ν * J p.2.2), _, _), _) =
    (_, (_, _, compactScaleMul u l⁻¹, _, _), _)
  rw [hs]
  rfl

namespace VanishCloseBandSumCoefficients

variable {K : Set Space} {D κ K₀ : ℝ} (hS : S.VanishCloseBandSumCoefficients K D κ K₀)

include hS

/-- The parameters of a member lie in one compact set. -/
theorem bandSumRadialPoint_mem {R : ℝ} {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (m : ℕ) (p : PT)
    (hy : p.2.1 ∈ closedBall (0 : Space) R) (hξ : 1 ≤ ‖p.2.2‖) :
    S.bandSumRadialPoint u m p ∈ highParameters R D κ := by
  have h := highParameters_flat (hS.bandSumChartPoint_mem (N := fun _ ↦ 1) (fun _ ↦ le_rfl) one_pos m p.1
    hy hξ)
  exact ⟨h.1, h.2.1, ⟨h.2.2.1.1, h.2.2.1.2.1, hu, h.2.2.1.2.2.2⟩, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- Section 8.9, (8.34): at large covectors and radii close to `1 / 2` a continuous function of the
chart point is uniformly close to its value in the frozen coefficients at relative magnitude one,
for the late members. -/
theorem exists_frozen_close {L : GraphJoinPlateauLimitSymbols (outer + 1)}
    (hL : S.VanishCloseHighSymbols L) {Ψ : HighChart → ℝ}
    (hΨ : ∀ x ∈ highChartRegular 1, ContinuousAt Ψ x) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > (0 : ℝ), ∀ᶠ m in atTop, ∀ p : PT, p.1 ∈ S.highTimes m →
      p.2.1 ∈ closedBall (0 : Space) (outer + 1) → ρ⁻¹ ≤ ‖p.2.2‖ → ∀ u ∈ Icc (0 : ℝ) 1, |u - 1 / 2| < ρ →
        |Ψ (vanishCloseBandSumRadial (S.bandSumRadialPoint u m p)) - Ψ (vanishCloseBandSumRadial
          (vanishCloseBandSumFrozen L δ (S.highPhase m p.1) p.2.1 (‖p.2.2‖⁻¹ • p.2.2)))| < ε := by
  obtain ⟨M₁, hM₁, κ₁, hκ₁, hfr⟩ := exists_vanishCloseBandSumFrozen_mem L hL.frozen δ
  let P := highParameters (outer + 1) (max D M₁) (min κ κ₁)
  have hκ' : 0 < min κ κ₁ := lt_min hS.elliptic_pos hκ₁
  have hcont : ContinuousOn (Ψ ∘ vanishCloseBandSumRadial) P := by
    refine ContinuousOn.comp (t := P) (fun x hx ↦ (hΨ x (highParameters_subset hκ' one_pos
      hx)).continuousWithinAt) (continuousOn_vanishCloseBandSumRadial hκ') fun x hx ↦
        vanishCloseBandSumRadial_mem hκ' hx
  obtain ⟨ρ, hρ, hu⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_highParameters _ _ _).uniformContinuousOn_of_continuous hcont) ε hε
  obtain ⟨k₁, hk₁, hjet⟩ := coeff_dist hL hS.damping_pos.le hρ
  refine ⟨min 1 (ρ / 2), lt_min one_pos (half_pos hρ), ?_⟩
  have hk : ∀ᶠ m in atTop, S.k (S.σ m) < k₁ :=
    (S.tendsto_k.comp S.strictMono.tendsto_atTop).eventually (gt_mem_nhds hk₁)
  filter_upwards [hk] with m hm p ht hy hξ u hu₀ hu₁
  have hρ₁ : 0 < min 1 (ρ / 2) := lt_min one_pos (half_pos hρ)
  have hξ₁ : 1 ≤ ‖p.2.2‖ := ((one_le_inv₀ hρ₁).mpr (min_le_left _ _)).trans hξ
  have hξ₀ : p.2.2 ≠ 0 := norm_pos_iff.mp (one_pos.trans_le hξ₁)
  have hJ := japaneseBracket_pos p.2.2
  have hJi : (J p.2.2)⁻¹ < ρ := by
    have h₁ : (J p.2.2)⁻¹ ≤ min 1 (ρ / 2) := by
      rw [inv_le_comm₀ hJ hρ₁]
      exact hξ.trans (norm_le_japaneseBracket _)
    exact (h₁.trans (min_le_right _ _)).trans_lt (half_lt_self hρ)
  have hd : ‖‖p.2.2‖⁻¹ • p.2.2‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hξ₀
  have m₁ : S.bandSumRadialPoint u m p ∈ P :=
    highParameters_mono (le_max_left _ _) (min_le_left _ _) (hS.bandSumRadialPoint_mem hu₀ m p hy hξ₁)
  have m₂ : vanishCloseBandSumFrozen L δ (S.highPhase m p.1) p.2.1 (‖p.2.2‖⁻¹ • p.2.2) ∈ P :=
    highParameters_mono (le_max_right _ _) (min_le_right _ _) (hfr _ (S.highPhase_mem m p.1) _ hy _ hd)
  have dθ : dist (S.highPhase m p.1) (S.highPhase m p.1) < ρ := by rwa [dist_self]
  have dy : dist p.2.1 p.2.1 < ρ := by rwa [dist_self]
  have dz : dist (0 : ℝ) 0 < ρ := by rwa [dist_self]
  have du : dist u (1 / 2) < ρ := by
    rw [Real.dist_eq]
    exact hu₁.trans ((min_le_right _ _).trans_lt (half_lt_self hρ))
  have d₅ : dist (J p.2.2)⁻¹ 0 < ρ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (inv_pos.mpr hJ)]
    exact hJi
  have hdist : dist (S.bandSumRadialPoint u m p)
      (vanishCloseBandSumFrozen L δ (S.highPhase m p.1) p.2.1 (‖p.2.2‖⁻¹ • p.2.2)) < ρ :=
    max_lt (hjet m hm p.1 ht p.2.1 hy) (max_lt (max_lt dθ (max_lt dy (max_lt du (max_lt dz dz))))
      (max_lt ((highDirection_close hξ₀).trans_lt hJi) d₅))
  have h := hu _ m₁ _ m₂ hdist
  rwa [Real.dist_eq] at h

end VanishCloseBandSumCoefficients
end GraphJoinFailureSequence
end NLW
