module

public import NLW.Acoustic.SeedInnerFinalBudget
public import NLW.Acoustic.SeedInnerHeight
public import NLW.Acoustic.SeedInnerReference
public import NLW.Acoustic.OuterPhaseLayerAt
import NLW.Acoustic.OuterPhaseLayerFast
import NLW.Acoustic.SeedInnerExtend
import NLW.Acoustic.SeedInnerJet
import all NLW.Acoustic.OuterDampingAmbient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The budget of the comparison potential in the transition

Theorem 2 and Sections 6.3 and 6.4. On the graphs of (4.8) with `-M₁' log (1/ε) < r ≤ R₀`, `r = s /
ε²`, the comparison potential `seedInnerReference` of the transition has the signs and sizes
`DampingBudget`, under the hypotheses of `exists_seedInnerFinal_transition`. The null height of
these graphs lies in the range of the layer theorem `exists_outerPhaseExpandLayerAt` if the right
end `hi` of the logarithmic interval is at least `R₀ + 2 X + 3`, `X = 2 |B 0| + 1`. -/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "MixedLetter" => AcousticMixedLetter

/-- A function is close to itself. -/
private theorem close_self {J ε : ℝ} (hε : 0 ≤ ε) {U : Phys → ℝ} {p : Phys} (hU : ContDiffAt ℝ 2 U p) :
    OuterPhaseExpandClose J ε U U p := by
  refine ⟨hU, fun q _ _ ↦ ?_⟩
  have h₁ (q : List MixedLetter) : dampingAmbientWord J (fun _ : Phys ↦ (0 : ℝ)) q = fun _ ↦ 0 := by
    induction q with
    | nil => rfl
    | cons l q ih =>
      funext z
      change fderiv ℝ (dampingAmbientWord J (fun _ : Phys ↦ (0 : ℝ)) q) z _ = 0
      rw [ih]
      simp
  have h₂ : (fun z ↦ U z - U z) = fun _ : Phys ↦ (0 : ℝ) := funext fun z ↦ sub_self _
  rw [h₂, h₁, norm_zero]
  positivity

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ} (H : SeedTaperHistory hN hΛ aStar d r)
  {T : SeedTaperTraces H.family.atlas} {M hi ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi} {hε₀ : ε₀ < 1}

local notation "𝔸" => H.family.atlas.layer M hi ε₀ hM hhi hε₀

/-- The null height `κ` of the graphs with corrections `e` which are at most `ε⁻¹`: over the sphere,
for `left + 1 < r < hi - 1` and small `ε`, the number `(κ - 1) / ε²` is within `X + 1` of `-r`,
where `X = 2 |B 0| + 1`. The traces have the outgoing primitive of the history and the bounds `B`,
and `Hs` is linked to their correction. -/
theorem exists_seedInnerFinal_height_range (hs : T.Small M hi ε₀ hM hhi hε₀) (hTo : T.outgoing = H.family.outgoing)
    (hN₁ : 1 ≤ N) (hΛ₁ : 0 < Λ) {B : ℕ → ℝ} {c : ℝ} (hB : T.SeedInnerBounds B c) {η : ℝ} (hη : 0 < η)
    {e : {u : H.Index // H.family.atlas.eps u ≤ ε₀} → Phys → ℝ}
    (he : ∃ ε₁ > (0 : ℝ), ∀ i, i.1.eps ≤ ε₁ → ∀ r ∈ Ioo ((𝔸).left i + 1) (hi - 1), ∀ (θ : Angles) (y : UnitSphere),
      |e i (i.1.eps ^ 2 * r, θ, (y : Space))| ≤ (i.1.eps)⁻¹ ∧
        |i.1.eps ^ 2 * fderiv ℝ (e i) (i.1.eps ^ 2 * r, θ, (y : Space)) (1, (0, 0), 0)| ≤ (i.1.eps)⁻¹) :
    ∃ ε₁ > (0 : ℝ), ∀ i, i.1.eps ≤ ε₁ → ∀ {Hs : Angles × Space → ℝ}, SeedTaperHistory.OuterExactQuietLink T i.1 Hs →
      ∀ r ∈ Ioo ((𝔸).left i + 1) (hi - 1), ∀ (θ : Angles) (y : UnitSphere),
        |(i.1.eps ^ 2)⁻¹ * (outerExactGraphHeight i.1.eps T.shift (outerGlobalPrimitive (H.packet i.1) i.1.eps η hη) Hs (e i)
          (i.1.eps ^ 2 * r, θ, (y : Space)) - 1) + r| ≤ 2 * |B 0| + 2 := by
  obtain ⟨e₁, he₁, h₁⟩ := H.exists_seedInner_graphHeight_eq hN₁ hΛ₁ hTo hs hη
  obtain ⟨e₂, he₂, h₂⟩ := he
  obtain ⟨e₃, he₃, h₃⟩ := hs.exists_outerPhaseLayer_rise hB
  refine ⟨min e₁ (min e₂ e₃), lt_min he₁ (lt_min he₂ he₃), fun i hi' Hs hlink r hr θ y ↦ ?_⟩
  have k₁ := hi'.trans (min_le_left _ _)
  have k₂ := hi'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have k₃ := hi'.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε : 0 < i.1.eps := i.1.eps_pos
  have hy₁ := mem_sphere_zero_iff_norm.mp y.2
  obtain ⟨k, hk, hz⟩ := SeedTaperAtlas.exists_mem_seedInnerDom (A := 𝔸) i hr θ (norm_ne_zero_iff.mp (hy₁.trans_ne one_ne_zero))
  have h₄ := h₁ i k₁ hlink (e i) k hk (r, (θ, (y : Space))) hz hy₁
  have hq : (𝔸).seedInnerChart k (r, (θ, (y : Space))) ∈ (𝔸).dom k := SeedTaperAtlas.seedInnerChart_mem (fun s hs' ↦ by
    rw [(𝔸).lo_eq, hk]
    exact ⟨by linarith only [hs'.1], by
      change s < hi
      linarith only [hs'.2]⟩) hz
  have hk' : k.1.1 = i.1 := congrArg Subtype.val hk
  have h₅ := (h₃ k (by change k.1.1.eps ≤ e₃; rw [hk']; exact k₃) _ hq).2.2
  have h₆ := (h₂ i k₂ r hr θ y).1
  have hχ := outerExactGraphCutoff_mem (ε := i.1.eps) (s := i.1.eps ^ 2 * r)
  -- The correction is at most `ε`.
  have h₇ : |i.1.eps ^ 2 * (outerExactGraphCutoff i.1.eps (i.1.eps ^ 2 * r) * e i (i.1.eps ^ 2 * r, θ, (y : Space)))| ≤ 1 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hχ.1, abs_of_pos (pow_pos hε 2)]
    calc _ ≤ i.1.eps ^ 2 * (1 * (i.1.eps)⁻¹) := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_pos hε 2).le
          exact mul_le_mul hχ.2 h₆ (abs_nonneg _) zero_le_one
      _ = i.1.eps := by field_simp
      _ ≤ 1 := (𝔸).eps_le_one i
  change |T.rise ε₀ k ((𝔸).seedInnerChart k (r, (θ, (y : Space)))) + r| ≤ _ at h₅
  have h₈ : (i.1.eps ^ 2)⁻¹ * (outerExactGraphHeight i.1.eps T.shift (outerGlobalPrimitive (H.packet i.1) i.1.eps η hη) Hs (e i)
      (i.1.eps ^ 2 * r, θ, (y : Space)) - 1) + r = (T.rise ε₀ k ((𝔸).seedInnerChart k (r, (θ, (y : Space)))) + r) -
        i.1.eps ^ 2 * (outerExactGraphCutoff i.1.eps (i.1.eps ^ 2 * r) * e i (i.1.eps ^ 2 * r, θ, (y : Space))) := by
    refine (congrArg (fun t : ℝ ↦ (i.1.eps ^ 2)⁻¹ * (t - 1) + r) h₄).trans ?_
    have := hε.ne'
    beta_reduce
    field_simp
    ring
  rw [h₈]
  refine (abs_sub _ _).trans ?_
  linarith only [h₅, h₇]

/-- Theorem 2 and Sections 6.3 and 6.4: the budget of the comparison potential in the transition.
Let `N ≥ 56033280`, `d ≥ 60`, `ℓ > 0`, let the traces have the outgoing primitive of the history and
the bounds `B`, `c > 0`, and let the right end satisfy `hi ≥ R₀ + 2 X + 3`, `X = 2 |B 0| + 1`, with
`R₀ ≥ 0`. Let `0 < M₁' < M`, where `M` is the length of the logarithmic interval. For all small `ε`,
depending on these data, on `w`, on the extension `η` of the outgoing profile and on the corrections
`e`, which are at most `ε⁻¹`: if a height is, over the sphere and for `left + 5 / 2 < r < hi - 5 /
2`, the graph height with the correction `e`, then on its graphs with `-M₁' ε² log (1/ε) < t ≤ ε²
R₀` the comparison potential has the budget with the constants `1 / (2 C)`, `4 C`, `C =
seedInnerFinalConst`, with every bound `Ab ≥ 1` and every gap `0 ≤ ς ≤ ε²`.
-/
theorem exists_seedInnerFinal_transition (hN' : 56033280 ≤ N) (hd : 60 ≤ d) (hℓ : 0 < seedTaperEll N Λ aStar)
    (hTo : T.outgoing = H.family.outgoing) {B : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hB : T.SeedInnerBounds B c)
    (hs : T.Small M hi ε₀ hM hhi hε₀) {w : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ ε₀} → Lift → ℝ}
    (hw : (𝔸).Good w) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (hhi' : R₀ + 2 * (2 * |B 0| + 1) + 3 ≤ hi) {M₁' : ℝ} (hM₁ : 0 < M₁')
    (hMM : M₁' < M) {η : ℝ} (hη : 0 < η) {e : {u : H.Index // H.family.atlas.eps u ≤ ε₀} → Phys → ℝ}
    (he : ∃ ε₁ > (0 : ℝ), ∀ i, i.1.eps ≤ ε₁ → ∀ r ∈ Ioo ((𝔸).left i + 1) (hi - 1), ∀ (θ : Angles) (y : UnitSphere),
      |e i (i.1.eps ^ 2 * r, θ, (y : Space))| ≤ (i.1.eps)⁻¹ ∧
        |i.1.eps ^ 2 * fderiv ℝ (e i) (i.1.eps ^ 2 * r, θ, (y : Space)) (1, (0, 0), 0)| ≤ (i.1.eps)⁻¹) :
    ∃ ε₁ > (0 : ℝ), ∀ i, i.1.eps ≤ ε₁ → ∀ {Hs : Angles × Space → ℝ}, SeedTaperHistory.OuterExactQuietLink T i.1 Hs →
      ∀ {height : Phys → ℝ}, (∀ r ∈ Ioo ((𝔸).left i + 5 / 2) (hi - 5 / 2), ∀ (θ : Angles) (y : UnitSphere),
        height (i.1.eps ^ 2 * r, θ, (y : Space)) = outerExactGraphHeight i.1.eps T.shift
          (outerGlobalPrimitive (H.packet i.1) i.1.eps η hη) Hs (e i) (i.1.eps ^ 2 * r, θ, (y : Space))) →
      ∀ t ∈ Ioc (i.1.eps ^ 2 * -(M₁' * Real.log (1 / i.1.eps))) (i.1.eps ^ 2 * R₀), ∀ (θ : Angles) (y : UnitSphere),
        ∀ {ς Ab : ℝ}, 0 ≤ ς → ς ≤ i.1.eps ^ 2 → 1 ≤ Ab →
          DampingBudget i.1.eps i.1.alpha (i.1.eps ^ 2 * seedTaperEll N Λ aStar) (1 / (2 * seedInnerFinalConst))
            (4 * seedInnerFinalConst) Ab ς (outerGlobalClock N) (H.seedInnerReference hs hw i) θ
              (height (t, θ, (y : Space))) y := by
  have hN₁ : 1 ≤ N := le_trans (by norm_num) hN'
  obtain ⟨e₁, he₁, h₁⟩ := H.exists_seedInnerFinal_height_range hs hTo hN₁ (by omega) hB hη he
  obtain ⟨e₂, he₂, h₂⟩ := H.exists_outerPhaseExpandLayerAt hs hw hc hB
  obtain ⟨e₃, he₃, h₃⟩ := H.exists_outerPhaseLayer_reference hs hw hc hB one_pos le_rfl
  obtain ⟨e₄, he₄, h₄⟩ := H.exists_seedInnerFinal_budget_layer hN' hd hℓ (outerPhaseLayerConst_nonneg B c hi)
    (one_le_outerPhaseLayerMapConst N Λ) hc (Real.exp_pos (|hi| / c)).le
  -- The logarithm exceeds a given number.
  set l := (4 * |B 0| + 8) / (M - M₁') with hl
  have hMd : 0 < M - M₁' := sub_pos.mpr hMM
  refine ⟨min (min e₁ e₂) (min e₃ (min (e₄ / 2) (Real.exp (-l)))), by positivity, ?_⟩
  intro i hi' Hs hlink height heq t ht θ y ς Ab hς hς₁ hAb
  have k₁ := hi'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have k₂ := hi'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have k₀ := hi'.trans (min_le_right _ _)
  have k₃ := k₀.trans (min_le_left _ _)
  have k₄ := k₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have k₅ := k₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hε : 0 < i.1.eps := i.1.eps_pos
  have hε₁ : i.1.eps < 1 := i.2.trans_lt hε₀
  have hlog : l ≤ Real.log (i.1.eps)⁻¹ := by
    have := Real.log_le_log hε k₅
    rw [Real.log_exp] at this
    rw [Real.log_inv]
    linarith only [this]
  have hlog₁ : 4 * |B 0| + 8 ≤ (M - M₁') * Real.log (i.1.eps)⁻¹ := by
    rwa [hl, div_le_iff₀' hMd] at hlog
  have hlog₀ : 0 < Real.log (i.1.eps)⁻¹ := Real.log_pos ((one_lt_inv₀ hε).mpr hε₁)
  have hB₀ := abs_nonneg (B 0)
  -- The parameter `r = t / ε²`.
  have hε₂ : 0 < i.1.eps ^ 2 := pow_pos hε 2
  obtain ⟨r, rfl⟩ : ∃ r, t = i.1.eps ^ 2 * r := ⟨t / i.1.eps ^ 2, by field_simp⟩
  have hr₁ : -(M₁' * Real.log (i.1.eps)⁻¹) < r := by
    have := lt_of_mul_lt_mul_left ht.1 hε₂.le
    rwa [one_div] at this
  have hr₂ : r ≤ R₀ := le_of_mul_le_mul_left ht.2 hε₂
  have hleft : (𝔸).left i = -M * Real.log (i.1.eps)⁻¹ - 1 := rfl
  have hr₃ : (𝔸).left i + 5 / 2 < r := by
    rw [hleft]
    linarith only [hr₁, hlog₁, hB₀]
  have hr₄ : r < hi - 5 / 2 := by linarith only [hr₂, hhi', hB₀]
  have h₅ := h₁ i k₁ hlink r ⟨by linarith only [hr₃], by linarith only [hr₄]⟩ θ y
  rw [← heq r ⟨hr₃, hr₄⟩ θ y] at h₅
  set κ := height (i.1.eps ^ 2 * r, θ, (y : Space))
  obtain ⟨h₅, h₅'⟩ := abs_le.mp h₅
  -- The range of the layer theorem.
  have hlow : -(hi - 2 - (2 * |B 0| + 1)) ≤ (i.1.eps ^ 2)⁻¹ * (κ - 1) := by linarith only [h₅, hr₂, hhi']
  have hup : (i.1.eps ^ 2)⁻¹ * (κ - 1) ≤ M * Real.log i.1.eps⁻¹ - 1 - (2 * |B 0| + 1) := by
    linarith only [h₅', hr₁, hlog₁, hB₀]
  have h₆ := h₂ i.1 i.2 k₂ ((2 * Real.pi) • θ) κ y hlow hup
  have h₇ := (abs_le.mp (h₃ i.1 i.2 k₃ ((2 * Real.pi) • θ) κ y hlow hup).1.2).2
  have h₈ : i.1.eps < i.1.eps ^ (1 / 8 : ℝ) := by
    have := Real.rpow_lt_rpow_of_exponent_gt hε hε₁ (by norm_num : (1 / 8 : ℝ) < 1)
    rwa [Real.rpow_one] at this
  have hU : ContDiffAt ℝ 2 (H.seedInnerReference hs hw i) (κ, (θ, (y : Space))) :=
    (H.contDiff_seedInnerReference hs hw hℓ i).contDiffAt.of_le (by simp)
  exact h₄ i.1 (k₄.trans_lt (half_lt_self he₄)) (by linarith only [h₇, h₈]) hU (close_self hε.le hU) h₆ hς hς₁ hAb

end SeedTaperHistory

end NLW
