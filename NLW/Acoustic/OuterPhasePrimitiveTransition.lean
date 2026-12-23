module

public import NLW.Acoustic.OuterPhasePrimitiveSeedMain
public import NLW.Acoustic.OuterPhaseExpandLayer
import all NLW.Acoustic.OuterPhasePrimitiveInward
import NLW.Acoustic.OuterPhasePrimitiveExchange
import NLW.Acoustic.OuterPhasePrimitiveExchangeRadial
import NLW.Acoustic.OuterPhaseExpandRadial
import NLW.Radial.CutScale
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two descriptions of the profile on the transition

Theorem 2 for `1 - ε ≤ κ ≤ 1 + ε`. There the profile is assumed to be the tapered inward potential
of a history plus a layer potential `ε⁴ h` plus an error. The layer begins at `κ > 1`, since the
graph has `κ < 1` already at `s = 0`. For `κ ≥ 1 - ε²` the profile has the description
`OuterPhaseInwardCloseAt` by the inward waves. For `κ ≤ 1` it has the description
`OuterPhaseOutgoingCloseAt` by the outgoing waves, since the inward and the outgoing waves agree at
`κ = 1`. These descriptions are assumed in `exists_rayPhasePrimitive_of_histories`. In both the
second derivative `b` of `h` in the layer variable is not assumed small, but only `-τ / 8 ≤ b` and
`2 b ≤ 1 + τ / 8`. -/

public section

noncomputable section

open Filter Function Set
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space
local notation "Seed" => Angles × ℝ × Space

/-- The parabola `b (s - κ)² / 2` at `κ`. -/
private theorem parabola_deriv (b κ : ℝ) :
    ContDiff ℝ ∞ (fun s : ℝ ↦ b / 2 * (s - κ) ^ 2) ∧ deriv (fun s : ℝ ↦ b / 2 * (s - κ) ^ 2) κ = 0 ∧
      deriv (fun s : ℝ ↦ b / 2 * (s - κ) ^ 2) = fun s ↦ b * (s - κ) := by
  have h (s : ℝ) : HasDerivAt (fun s : ℝ ↦ b / 2 * (s - κ) ^ 2) (b * (s - κ)) s := by
    refine ((((hasDerivAt_id' s).sub_const κ).fun_pow 2).const_mul (b / 2)).congr_deriv ?_
    push_cast
    ring
  have h₁ : deriv (fun s : ℝ ↦ b / 2 * (s - κ) ^ 2) = fun s ↦ b * (s - κ) := funext fun s ↦ (h s).deriv
  refine ⟨contDiff_const.mul ((contDiff_id.sub contDiff_const).pow 2), ?_, h₁⟩
  rw [h₁]
  beta_reduce
  rw [sub_self, mul_zero]

/-- The radial conditions of `OuterPhaseOutgoingCloseAt` near `κ = 1`. -/
private theorem radial_near_one {g₁ g₂ b κ ε τ : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1) (hε : 0 < ε)
    (hετ : 256 * ε ≤ τ) (hκ : κ ∈ Icc (1 - ε) 1) (h₁ : |2 * κ * g₁ - 1| ≤ τ / 8)
    (h₂ : |2 * κ ^ 2 * g₂ + 1| ≤ τ / 8) (hb : -(τ / 8) ≤ b) (hb' : 2 * b ≤ 1 + τ / 8) :
    |2 * g₁ - 1| ≤ τ ∧ |g₂ + b| ≤ 1 ∧ -τ ≤ 1 + 2 * κ * (g₂ + b) := by
  have hκ₂ : κ ∈ Icc (1 / 2 : ℝ) 2 := ⟨by linarith only [hκ.1, hετ, hτ₁], by linarith only [hκ.2]⟩
  have hκ₀ : 0 ≤ κ := by linarith only [hκ₂.1]
  obtain ⟨a₁, a₂, a₃⟩ := SeedTaperHistory.outerPhaseExpand_radial_near hκ₂ (h₁.trans (by linarith only [hτ₁]))
    (h₂.trans (by linarith only [hτ₁]))
  have hd : 0 ≤ 1 - κ := sub_nonneg.mpr hκ.2
  have hd' : 1 - κ ≤ ε := by linarith only [hκ.1]
  have k₁ : (1 - κ) * g₁ ≤ ε * 8 := mul_le_mul hd' a₂ (by linarith only [a₁]) hε.le
  have k₁' : 0 ≤ (1 - κ) * g₁ := mul_nonneg hd (by linarith only [a₁])
  have k₂ : |(1 - κ) * g₂| ≤ ε * 8 := by
    rw [abs_mul, abs_of_nonneg hd]
    exact mul_le_mul hd' a₃ (abs_nonneg _) hε.le
  have k₃ : |κ * ((1 - κ) * g₂)| ≤ ε * 8 := by
    rw [abs_mul, abs_of_nonneg hκ₀]
    exact (mul_le_of_le_one_left (abs_nonneg _) hκ.2).trans k₂
  have h₃ := abs_le.mp h₁
  have h₄ := abs_le.mp h₂
  have h₅ := abs_le.mp k₂
  have h₆ := abs_le.mp k₃
  have e₁ : 2 * κ * g₂ + 1 = (2 * κ ^ 2 * g₂ + 1) + 2 * (κ * ((1 - κ) * g₂)) := by ring
  have e₂ : 2 * g₂ + 1 = (2 * κ * g₂ + 1) + 2 * ((1 - κ) * g₂) := by ring
  have e₃ : 2 * g₁ - 1 = (2 * κ * g₁ - 1) + 2 * ((1 - κ) * g₁) := by ring
  have hκb : -(τ / 8) ≤ κ * b := by
    have := mul_le_mul_of_nonneg_left hb hκ₀
    have h₇ : κ * (τ / 8) ≤ τ / 8 := mul_le_of_le_one_left (by linarith only [hτ]) hκ.2
    linarith only [this, h₇]
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_le]
    constructor <;> linarith only [h₃.1, h₃.2, k₁, k₁', e₃, hετ, hτ]
  · rw [abs_le]
    constructor <;> linarith only [h₄.1, h₄.2, h₅.1, h₅.2, h₆.1, h₆.2, e₁, e₂, hετ, hτ₁, hτ, hb, hb']
  · have e₄ : 1 + 2 * κ * (g₂ + b) = (2 * κ * g₂ + 1) + 2 * (κ * b) := by ring
    rw [e₄]
    linarith only [h₄.1, h₆.1, e₁, hκb, hετ, hτ]

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ} (H : SeedTaperHistory hN hΛ aStar d r)

/-- **The transition by the inward waves.** For a history, numbers `A, a₀ ≥ 0`, `c₁ ≥ 1` and
`0 < τ ≤ 1`, all small `ε` depending on these, and `1 - ε² ≤ κ ≤ 1 + ε`: let `Gc` be near the point
and on the orbit of the clock the tapered inward potential plus a layer potential
`ε⁴ h(ε⁻² κ + b₀, M q + e)` plus `E`. The hypotheses on `h`, `M` and `E` are those of
`exists_outerPhaseOutgoingCloseAt_transition`. Then `Gc` has the description by the inward waves at
the point with `τ` and with `a = 8 c + 12 A c₁² + 2 a₀ + 20`, `c = 491520³`. -/
theorem exists_outerPhaseInwardCloseAt_transition {A c₁ a₀ : ℝ} (hA : 0 ≤ A) (hc₁ : 1 ≤ c₁) (ha₀ : 0 ≤ a₀)
    {τ : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1) : ∃ δ₀ > (0 : ℝ),
    ∀ u : H.Index, u.eps < δ₀ → ∀ (Gc : Seed → ℝ) (θ : Angles), ∀ κ ∈ Icc (1 - u.eps ^ 2) (1 + u.eps),
      ∀ (n : UnitSphere) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (h : ℝ × W → ℝ)
      (M : Profile →L[ℝ] W) (b₀ : ℝ) (e : W) (E : Profile → ℝ) (η : ℝ) (w : ℕ → OuterPhaseWave),
        let z : ℝ × W := ((u.eps ^ 2)⁻¹ * κ + b₀, M (0, κ, (n : Space)) + e)
        let b := fderiv ℝ (fderiv ℝ h) z (1, 0) (1, 0)
        OuterPhaseExpandTwo A h z →
        (∀ (t s : ℝ) (v : Space), ‖M (t, s, u.radius⁻¹ • v)‖ ≤ c₁ * u.eps⁻¹ * (|t| + |s| + ‖v‖)) →
        -(τ / 8) ≤ b → 2 * b ≤ 1 + τ / 8 →
        0 ≤ η → η ≤ τ / 2 → OuterPhaseLeading u.radius u.eps η 0 0 ∅ w E κ n →
        |fderiv ℝ E (0, κ, (n : Space)) (0, 1, 0)| ≤ a₀ * u.eps →
        (rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ Gc =ᶠ[𝓝 (0, κ, (n : Space))] fun q ↦
          rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (H.tapered u) q +
            (outerPhaseExpandLayer u.eps h M b₀ e q + E q)) →
        H.OuterPhaseInwardCloseAt u (8 * outerPhaseExpandConst + 12 * A * c₁ ^ 2 + 2 * a₀ + 20) τ Gc θ κ n := by
  let B : ℝ := 6 * A * c₁ ^ 2
  have hB : 0 ≤ B := by positivity
  refine ⟨min (1 / 256) (τ / (8 * (B + 1))), by positivity, ?_⟩
  intro u hu Gc θ κ hκ n W _ _ h M b₀ e E η w z b hh hM hb hb' hη hητ hE hE₁ hG
  have he := u.eps_pos
  have he₂ : u.eps ≤ 1 / 256 := (hu.trans_le (min_le_left _ _)).le
  have he₁ : u.eps ≤ 1 := he₂.trans (by norm_num)
  have hBε : B * u.eps ≤ τ / 8 := by
    have h₁ := (hu.trans_le (min_le_right _ _)).le
    rw [le_div_iff₀ (by positivity)] at h₁
    linarith only [h₁, he]
  have hκ₀ : 0 ≤ κ := by
    have : u.eps ^ 2 ≤ 1 := pow_le_one₀ he.le he₁
    linarith only [hκ.1, this]
  have hsq : κ ^ 2 ≤ 9 / 8 := by
    have h₁ : κ ≤ 257 / 256 := by linarith only [hκ.2, he₂]
    refine (pow_le_pow_left₀ hκ₀ h₁ 2).trans ?_
    norm_num
  have hsq₀ : 0 ≤ κ ^ 2 := sq_nonneg κ
  have hL := outerPhaseLeading_layer w (H.packet u).radius_ge_one he he₁ hc₁ hh hM
  have hT := hL.add hE
  rw [add_zero, add_zero] at hT
  refine ⟨_, b, _, w, ⟨by positivity, ?_⟩, ⟨?_, ?_⟩, hT, ?_, hG⟩
  · have h₁ : B * u.eps + η ≤ 5 * τ / 8 := by linarith only [hBε, hητ]
    have h₂ : κ ^ 2 * (B * u.eps + η) ≤ 9 / 8 * (5 * τ / 8) :=
      mul_le_mul hsq h₁ (by positivity) (by norm_num)
    change κ ^ 2 * (B * u.eps + η) ≤ τ
    linarith only [h₂, hτ]
  · have h₁ := mul_le_mul_of_nonneg_left hb hsq₀
    have h₂ := mul_le_mul_of_nonneg_right hsq (show 0 ≤ τ / 8 by positivity)
    linarith only [h₁, h₂, hτ]
  · have h₁ := mul_le_mul_of_nonneg_left hb' hsq₀
    have h₂ := mul_le_mul_of_nonneg_right hsq (show 0 ≤ 1 + τ / 8 by positivity)
    linarith only [h₁, h₂, hτ₁]
  · have h₁ := hL.radial_first
    rw [sub_zero] at h₁
    rw [fderiv_fun_add (hL.regular.differentiableAt (by simp)) (hE.regular.differentiableAt (by simp)),
      add_apply]
    have h₂ := (abs_add_le _ _).trans (add_le_add h₁ hE₁)
    refine (mul_le_mul hsq h₂ (abs_nonneg _) (by norm_num)).trans ?_
    have hc := zero_le_one.trans one_le_outerPhaseExpandConst
    have h₃ : 0 ≤ (8 * outerPhaseExpandConst + 7 / 8 * (B + a₀) + 20) * u.eps := by positivity
    have h₄ : (8 * outerPhaseExpandConst + 12 * A * c₁ ^ 2 + 2 * a₀ + 20) * u.eps =
        9 / 8 * (B * u.eps + a₀ * u.eps) +
          (8 * outerPhaseExpandConst + 7 / 8 * (B + a₀) + 20) * u.eps := by
      simp only [B]
      ring
    change 9 / 8 * (B * u.eps + a₀ * u.eps) ≤ _
    linarith only [h₃, h₄]

/-- **The transition by the outgoing waves.** For a history with `N ≥ 56033280` and `ℓ > 0`, numbers
`A, a₀ ≥ 0`, `c₁ ≥ 1` and `0 < τ ≤ 1`, all small `ε` depending on these, and `1 - ε ≤ κ ≤ 1`: let
`Gc` be near the point and on the orbit of the clock the tapered inward potential plus a layer
potential `ε⁴ h(ε⁻² κ + b₀, M q + e)` plus `E`. The hypotheses are that the first two derivatives of
`h` at the image of the point are at most `A`, that `‖M (t, s, J⁻¹ v)‖ ≤ c₁ ε⁻¹ (|t| + |s| + ‖v‖)`,
that the second derivative `b` of `h` in the layer variable satisfies `-τ / 8 ≤ b` and `2 b ≤ 1 + τ
/ 8`, and that `E` has the description without waves with an error at most `τ / 2` and `|∂_κ E| ≤ a₀
ε`. Then `Gc` has the description by the outgoing waves at the point with `τ` and with `a = 8 c + 12
A c₁² + 2 a₀ + 20`, `c = 491520³`, which does not depend on the history, on `τ` or on `ε`. In the
paper `2 b = ∂_ŝ R̂₀ + o(1)` with `0 < ∂_ŝ R̂₀ < 1`, see (6.13), which is not proved here.
-/
theorem exists_outerPhaseOutgoingCloseAt_transition (hN' : 56033280 ≤ N) (hℓ : 0 < seedTaperEll N Λ aStar)
    {A c₁ a₀ : ℝ} (hA : 0 ≤ A) (hc₁ : 1 ≤ c₁) (ha₀ : 0 ≤ a₀) {τ : ℝ} (hτ : 0 < τ) (hτ₁ : τ ≤ 1) :
    ∃ δ₀ > (0 : ℝ),
    ∀ u : H.Index, u.eps < δ₀ → ∀ (Gc : Seed → ℝ) (θ : Angles), ∀ κ ∈ Icc (1 - u.eps) 1, ∀ (n : UnitSphere)
      {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (h : ℝ × W → ℝ) (M : Profile →L[ℝ] W) (b₀ : ℝ)
      (e : W) (E : Profile → ℝ) (η : ℝ) (w : ℕ → OuterPhaseWave),
        let z : ℝ × W := ((u.eps ^ 2)⁻¹ * κ + b₀, M (0, κ, (n : Space)) + e)
        let b := fderiv ℝ (fderiv ℝ h) z (1, 0) (1, 0)
        OuterPhaseExpandTwo A h z →
        (∀ (t s : ℝ) (v : Space), ‖M (t, s, u.radius⁻¹ • v)‖ ≤ c₁ * u.eps⁻¹ * (|t| + |s| + ‖v‖)) →
        -(τ / 8) ≤ b → 2 * b ≤ 1 + τ / 8 →
        0 ≤ η → η ≤ τ / 2 → OuterPhaseLeading u.radius u.eps η 0 0 ∅ w E κ n →
        |fderiv ℝ E (0, κ, (n : Space)) (0, 1, 0)| ≤ a₀ * u.eps →
        (rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ Gc =ᶠ[𝓝 (0, κ, (n : Space))] fun q ↦
          rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (H.tapered u) q +
            (outerPhaseExpandLayer u.eps h M b₀ e q + E q)) →
        H.OuterPhaseOutgoingCloseAt u (8 * outerPhaseExpandConst + 12 * A * c₁ ^ 2 + 2 * a₀ + 20) τ Gc θ κ n := by
  obtain ⟨C, hC, hexch⟩ := H.exists_outerPhase_exchange ((by norm_num : 2457600 ≤ 56033280).trans hN')
  obtain ⟨C', hC', hexp⟩ := H.exists_outerPhaseInward_expansion hN'
  obtain ⟨C₀, hC₀, δ₃, hδ₃, hlin⟩ := H.exists_outerPhase_radial_linear hℓ
  let B : ℝ := C + C' + 6 * A * c₁ ^ 2
  have hB : 0 ≤ B := by positivity
  obtain ⟨δ₄, hδ₄, hrd⟩ := H.exists_outerPhase_exchange_radial
    ((by norm_num : 2457600 ≤ 56033280).trans hN')
  obtain ⟨δ₁, hδ₁, hrad⟩ := H.exists_outerPhaseExpand_radial hℓ (show 0 < τ / 8 by positivity)
  -- The bounds of `ε`.
  have hpow (a D : ℝ) (ha : 0 < a) {t : ℝ} (ht : 0 < t) : ∀ᶠ e : ℝ in 𝓝[>] 0, D * e ^ a < t := by
    have h₁ : ContinuousAt (fun e : ℝ ↦ D * e ^ a) 0 :=
      (continuous_const.mul (Real.continuous_rpow_const ha.le)).continuousAt
    have h₂ : (fun e : ℝ ↦ D * e ^ a) 0 < t := by
      beta_reduce
      rwa [Real.zero_rpow ha.ne', mul_zero]
    exact nhdsWithin_le_nhds (h₁.eventually_lt continuousAt_const h₂)
  obtain ⟨δ₂, hδ₂, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (((hpow (1 / 2) B (by norm_num) (show 0 < τ / 2 by positivity)).and
      (hpow (7 / 8) 1 (by norm_num) one_pos)).and
        (((hpow (1 / 32) 4 (by norm_num) one_pos).and (hpow 1 256 one_pos hτ)).and
          ((hpow 1 C₀ one_pos one_pos).and (hpow (1 / 2) C' (by norm_num) one_pos))))
  refine ⟨min (min δ₃ δ₄) (min δ₁ δ₂), lt_min (lt_min hδ₃ hδ₄) (lt_min hδ₁ hδ₂), ?_⟩
  intro u hu Gc θ κ hκ n W _ _ h M b₀ e E η w z b hh hM hb hb' hη hητ hE hE₁ hG
  have hu₃ : u.eps < δ₃ := hu.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hu₄ : u.eps < δ₄ := hu.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  replace hu := hu.trans_le (min_le_right _ _)
  have he := u.eps_pos
  have he₁ := (H.scales u).eps_le_one
  obtain ⟨⟨e₁, e₂⟩, ⟨e₃, e₄⟩, e₅, e₆⟩ := hs ⟨he, hu.trans_le (min_le_right _ _)⟩
  have e₄' : 256 * u.eps ≤ τ := by
    rw [Real.rpow_one] at e₄
    exact e₄.le
  have hK₄ : 4 ≤ radialCut u.eps := by
    have h₂ : 0 < u.eps ^ (1 / 32 : ℝ) := Real.rpow_pos_of_pos he _
    have h₃ : radialCut u.eps = (u.eps ^ (1 / 32 : ℝ))⁻¹ := by
      rw [radialCut, neg_div, Real.rpow_neg he.le]
    rw [h₃, ← one_div, le_div_iff₀ h₂]
    exact e₃.le
  have hstart : u.start < κ := by
    have h₁ : u.eps < u.eps ^ (1 / 8 : ℝ) := by
      have h₂ : u.eps = u.eps ^ (7 / 8 : ℝ) * u.eps ^ (1 / 8 : ℝ) := by
        rw [← Real.rpow_add he]
        norm_num
      rw [one_mul] at e₂
      calc u.eps = u.eps ^ (7 / 8 : ℝ) * u.eps ^ (1 / 8 : ℝ) := h₂
        _ < _ := mul_lt_of_lt_one_left (Real.rpow_pos_of_pos he _) e₂
    have h₃ : u.start = 1 - u.eps ^ (1 / 8 : ℝ) := rfl
    linarith only [h₁, h₃, hκ.1]
  obtain ⟨hg, r₁, r₂⟩ := hrad u (hu.trans_le (min_le_left _ _)) κ
    ⟨by linarith only [hκ.1, e₄', hτ₁], by linarith only [hκ.2, hK₄]⟩
  obtain ⟨E₀, hE₀, hE₀', hF⟩ := hexp u θ κ hstart n
  have hX := hexch u hK₄ θ κ hκ hstart n w
  set s := H.outerPhaseActiveSet u n
  set S : Profile → ℝ := fun q ↦ ∑ x ∈ s, u.eps ^ 2 * outerPhaseProfile
    (outerPhaseExpandTerm u.radius (H.outerPhaseInwardProfile u x))
      (rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (H.outerPhaseInwardPhase u x)) q with hS
  set S' : Profile → ℝ := fun q ↦ ∑ x ∈ s, u.eps ^ 2 * outerPhaseProfile
    (outerPhaseExpandTerm u.radius (H.outerPhaseOutgoingProfile u x))
      (rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (H.outerPhaseOutgoingPhase u x)) q with hS'
  -- The layer without its radial part.
  obtain ⟨q₁, q₂, q₃⟩ := parabola_deriv (-b) κ
  have hq₄ : deriv (deriv fun s : ℝ ↦ -b / 2 * (s - κ) ^ 2) κ = -b := by
    rw [q₃]
    have h₁ : HasDerivAt (fun s : ℝ ↦ -b * (s - κ)) (-b * 1) κ :=
      ((hasDerivAt_id' κ).sub_const κ).const_mul (-b)
    rw [h₁.deriv, mul_one]
  have hP := outerPhaseLeading_radial u.radius u.eps w n (κ := κ) (q₁.contDiffAt.of_le (by simp))
  rw [q₂, hq₄] at hP
  have hL := (outerPhaseLeading_layer w (H.packet u).radius_ge_one he he₁ hc₁ hh hM).add hP
  rw [add_zero, add_zero, add_neg_cancel] at hL
  -- The error.
  have hT := ((hX.add (leading_empty hE₀ w)).add hL).add hE
  simp only [add_zero] at hT
  have hTd := fderiv_fun_add (((hX.add (leading_empty hE₀ w)).add hL).regular.differentiableAt (by simp))
    (hE.regular.differentiableAt (by simp))
  have hTd₁ := fderiv_fun_add ((hX.add (leading_empty hE₀ w)).regular.differentiableAt (by simp))
    (hL.regular.differentiableAt (by simp))
  have hTd₂ := fderiv_fun_add (hX.regular.differentiableAt (by simp)) (hE₀.regular.differentiableAt (by simp))
  obtain ⟨p₁, p₂, p₃⟩ := parabola_deriv b κ
  have hp₄ : deriv (fun s : ℝ ↦ b * (s - κ)) κ = b := by
    have h₁ : HasDerivAt (fun s : ℝ ↦ b * (s - κ)) (b * 1) κ :=
      ((hasDerivAt_id' κ).sub_const κ).const_mul b
    rw [h₁.deriv, mul_one]
  -- The radial function.
  have hg₂ : ContDiffAt ℝ 2 (H.radialPotential u) κ := hg.of_le (by simp)
  have hgd : ∀ᶠ s in 𝓝 κ, DifferentiableAt ℝ (H.radialPotential u) s :=
    (hg₂.eventually (by simp)).mono fun s hs ↦ hs.differentiableAt (by simp)
  have hf₁ : deriv (fun s ↦ H.radialPotential u s + b / 2 * (s - κ) ^ 2) =ᶠ[𝓝 κ]
      fun s ↦ deriv (H.radialPotential u) s + b * (s - κ) := by
    filter_upwards [hgd] with s hs
    rw [deriv_fun_add hs (p₁.differentiable (by simp) s), p₃]
  have hgd₂ : DifferentiableAt ℝ (deriv (H.radialPotential u)) κ := by
    have h₁ : DifferentiableAt ℝ (fun x ↦ fderiv ℝ (H.radialPotential u) x 1) κ :=
      ((hg₂.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).clm_apply
        (differentiableAt_const _)
    have h₂ : deriv (H.radialPotential u) = fun x ↦ fderiv ℝ (H.radialPotential u) x 1 :=
      funext fun x ↦ fderiv_apply_one_eq_deriv.symm
    rwa [h₂]
  have hf₂ : deriv (deriv fun s ↦ H.radialPotential u s + b / 2 * (s - κ) ^ 2) κ =
      deriv (deriv (H.radialPotential u)) κ + b := by
    rw [hf₁.deriv_eq, deriv_fun_add hgd₂ (by fun_prop), hp₄]
  have hf₃ : deriv (fun s ↦ H.radialPotential u s + b / 2 * (s - κ) ^ 2) κ =
      deriv (H.radialPotential u) κ := by
    rw [hf₁.eq_of_nhds, sub_self, mul_zero, add_zero]
  obtain ⟨m₁, m₂, m₃⟩ := radial_near_one hτ hτ₁ he e₄' hκ r₁ r₂ hb hb'
  have hhalf : u.eps ≤ u.eps ^ (1 / 2 : ℝ) := by
    calc u.eps = u.eps ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge he he₁ (by norm_num)
  refine ⟨fun s ↦ H.radialPotential u s + b / 2 * (s - κ) ^ 2, _, _, w,
    hg₂.add (p₁.contDiffAt.of_le (by simp)), ⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_⟩, hT, ?_, ?_⟩
  · rw [hf₃]
    exact m₁
  · -- The upper bound of the radial derivative.
    rw [hf₃]
    have hκ₀ : 0 ≤ κ := by linarith only [hκ.1, he₁]
    have h₁ := (abs_le.mp (hlin u hu₃ κ ⟨by linarith only [hκ.1, e₄', hτ₁],
      hκ.2.trans (by linarith only [hK₄])⟩)).2
    have h₂ : C₀ * (u.eps ^ 2 * κ) ≤ 1 * u.eps := by
      rw [Real.rpow_one] at e₅
      have h₅ : C₀ * (u.eps ^ 2 * κ) ≤ C₀ * u.eps ^ 2 :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg _) hκ.2) hC₀
      have h₆ := mul_le_mul_of_nonneg_right e₅.le he.le
      linarith only [h₅, h₆]
    obtain ⟨a₁, a₂, -⟩ := SeedTaperHistory.outerPhaseExpand_radial_near
      (⟨by linarith only [hκ.1, e₄', hτ₁], by linarith only [hκ.2]⟩ : κ ∈ Icc (1 / 2 : ℝ) 2)
        (r₁.trans (by linarith only [hτ₁])) (r₂.trans (by linarith only [hτ₁]))
    have h₃ : (1 - κ) * deriv (H.radialPotential u) κ ≤ u.eps * 8 :=
      mul_le_mul (by linarith only [hκ.1]) a₂ (by linarith only [a₁]) he.le
    have hc := zero_le_one.trans one_le_outerPhaseExpandConst
    have h₄ : 0 ≤ (8 * outerPhaseExpandConst + 12 * A * c₁ ^ 2 + 2 * a₀ + 3) * u.eps := by positivity
    linarith only [h₁, h₂, h₃, h₄]
  · rw [hf₂]
    exact m₂
  · rw [hf₂]
    exact m₃
  · positivity
  · have h₁ := mul_le_mul_of_nonneg_left hhalf (add_nonneg hC (show 0 ≤ 6 * A * c₁ ^ 2 by positivity))
    have h₂ : B * u.eps ^ (1 / 2 : ℝ) = (C + 6 * A * c₁ ^ 2) * u.eps ^ (1 / 2 : ℝ) +
        C' * u.eps ^ (1 / 2 : ℝ) := by
      simp only [B]
      ring
    linarith only [h₁, h₂, e₁, hητ]
  · -- The radial derivative of the error.
    have k₁ := hrd u hu₄ θ κ hκ hstart n
    have k₂ := hL.radial_first
    rw [sub_zero] at k₂
    have k₃ : C' * u.eps ^ (3 / 2 : ℝ) ≤ 1 * u.eps := by
      have h₁ : u.eps ^ (3 / 2 : ℝ) = u.eps ^ (1 / 2 : ℝ) * u.eps := by
        rw [← Real.rpow_add_one he.ne']
        norm_num
      rw [h₁, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right e₆.le he.le
    rw [hTd, hTd₁, hTd₂, add_apply, add_apply, add_apply]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add k₁ hE₀')) k₂)) hE₁).trans ?_)
    have h₃ : 0 ≤ (6 * A * c₁ ^ 2 + a₀ + 18) * u.eps := by positivity
    linarith only [k₃, h₃]
  · filter_upwards [hG, hF] with q k₁ k₂
    rw [k₁, k₂]
    ring

end SeedTaperHistory

end NLW
