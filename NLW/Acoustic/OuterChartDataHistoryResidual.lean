module

public import NLW.Acoustic.OuterChartDataResidualClass
public import NLW.Acoustic.SeedTaperShrink
import NLW.Acoustic.SeedTaperNear
import NLW.Acoustic.SeedTaperSlowModel
import NLW.Angular.InwardModelResidual
import NLW.Radial.CutScale
import all NLW.Acoustic.OuterChartDataSlowWide
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The residual bounds of a history on a small range of `ε`

Proposition 3.9. A history whose stage is large enough for the accuracy `a` satisfies the pointwise
bounds of the model residual and of the velocities on every sufficiently small range of `ε`,
uniformly over the charts and the odd exponents.
-/

public section

noncomputable section

open Filter Set
open scoped BigOperators ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Cover" => Angles × ℝ × Space
local notation "Chart" => ℝ × ℝ × Space

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

/-- For small `ε` the radii with `|κ - 1| < 2 ε` are below a quarter of the radial cutoff. -/
private theorem exists_cut_large : ∃ η > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε < η → 12 < radialCut ε := by
  refine ⟨(12 : ℝ) ^ (-32 : ℝ), Real.rpow_pos_of_pos (by norm_num) _, fun ε hε h ↦ ?_⟩
  have h₁ := Real.rpow_lt_rpow_of_neg hε h (by norm_num : (-(1 : ℝ) / 32) < 0)
  rw [← Real.rpow_mul (by norm_num)] at h₁
  have h₂ : (-32 : ℝ) * (-(1 : ℝ) / 32) = 1 := by norm_num
  rw [h₂, Real.rpow_one] at h₁
  exact h₁

/-- The model residual of the slow part on the charts about all points, at distance at least `3 D`
from the packet centers. -/
private theorem exists_wide_model_le (hd : 0 < d) (hℓ : 0 < seedTaperEll N Λ aStar) {m : ℕ}
    (hm : 1 ≤ m) (hr : r = 2 * m - 2) {a : ℝ} (ha : a + 1 ≤ m) :
    ∃ C ≥ (0 : ℝ), ∃ η > (0 : ℝ), ∀ k, k.1.eps < η → ∀ q ∈ H.family.outerChartWide.dom k,
      (∀ c, 3 * k.1.packetScale ≤
        dist (k.1.radius • (H.family.outerChartWide.point k q.1.2 : Space))
          (k.1.radius • ((H.packet k.1).centers c : Space))) →
      |H.family.outerChartWide.model H.outerChartLevel H.outerChartSlowPotential k
        (outerChartNearPoint k.1.eps q)| ≤ C * k.1.eps ^ a := by
  obtain ⟨C, hC, η, hη, h⟩ := H.exists_slow_model_le hd hℓ hm hr a ha
  obtain ⟨η₁, hη₁, hcut⟩ := exists_cut_large
  refine ⟨C, hC, min η η₁, lt_min hη hη₁, fun k hk q hq hfar ↦ ?_⟩
  let B := H.family.outerChartWide
  let u := k.1
  have he : 0 < u.eps := u.eps_pos
  have hK := hcut u.eps he (hk.trans_le (min_le_right _ _))
  have hK₀ : 0 < radialCut u.eps := by linarith only [hK]
  have hκ := (H.wide_slab_mem hq).1
  have hκK : 1 + u.eps * q.1.1 < radialCut u.eps / 4 := by
    have h₁ : q.1.1 < 2 := hq.1.1.2
    have h₂ := mul_lt_mul_of_pos_left h₁ he
    have h₃ : u.eps ≤ 1 := (H.scales u).eps_le_one
    linarith only [h₂, h₃, hK]
  let p := outerChartNearPoint u.eps q
  let Ω : Angles := (1 / (B.time : ℝ), Real.sqrt 2 / (B.time : ℝ))
  have hsm : ∀ᶠ z in 𝓝 ((p.2 - (B.shear / B.eps (B.base k)) • p.1.2, p.1.1,
      (B.point k p.1.2 : Space)) : Cover), ContDiffAt ℝ ∞ (H.outerChartSlowInward (B.base k)) z := by
    have h₁ : ContinuousAt (fun z : Cover ↦ z.2.1) (p.2 - (B.shear / B.eps (B.base k)) • p.1.2,
      p.1.1, (B.point k p.1.2 : Space)) := continuousAt_snd.fst
    filter_upwards [h₁.eventually (Ioi_mem_nhds hκ)] with z hz
    exact H.slow_inward_contDiffAt hℓ u hz
  have h₁ := SeedTaperAtlas.acousticModelGraphRhs_eq_model (A := B)
    (G := H.outerChartSlowInward) H.outerChartLevel (k := k) (p := p) hq.1.2 hsm
  have h₂ := h u (hk.trans_le (min_le_left _ _)) (1 + u.eps * q.1.1) hκ hκK
    (B.point k q.1.2) hfar Ω 0
  refine (le_of_eq (congrArg abs (h₁.symm.trans ?_))).trans h₂
  refine acousticModelGraphRhs_eq_of_eventuallyEq ?_
  have h₃ : ContinuousAt (fun z : Chart ↦ z.2.1) (0, 1 + u.eps * q.1.1,
    (B.point k q.1.2 : Space)) := continuousAt_snd.fst
  filter_upwards [h₃.eventually (Iio_mem_nhds hκK)] with z hz
  have h₄ : inwardRadialCutoff (z.2.1 / radialCut u.eps) = 1 := by
    refine inwardRadialCutoff_eq_one ?_
    rw [div_le_iff₀ hK₀]
    have h₅ : z.2.1 < radialCut u.eps / 4 := hz
    linarith only [h₅]
  change H.radialPotential u z.2.1 + u.eps ^ 2 * (∑ j ∈ Finset.range (r + 1), u.eps ^ j *
    ((H.stage u r).slow () j).value z.2) = H.radialPotential u z.2.1 +
      inwardRadialCutoff (z.2.1 / radialCut u.eps) * ∑ j ∈ Finset.range (r + 1),
        u.eps ^ (j + 2) * ((H.stage u r).slow () j).value (z.2.1, z.2.2)
  rw [h₄, one_mul, Finset.mul_sum]
  refine congrArg (H.radialPotential u z.2.1 + ·) (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [pow_add]
  ring

/-- The charts of a restricted history as charts of the history. -/
@[expose] def outerChartEmbed {η : ℝ} (hη : 0 < η) (k : (H.shrink η hη).family.ChartIndex) :
    H.family.ChartIndex := ⟨k.1.embed (min_le_left _ _), k.2⟩

private theorem model_shrink {η : ℝ} (hη : 0 < η) (k : (H.shrink η hη).family.ChartIndex)
    (p : Lift) : (H.shrink η hη).family.atlas.model (H.shrink η hη).outerChartLevel
      (H.shrink η hη).potential k p =
        H.family.atlas.model H.outerChartLevel H.potential (H.outerChartEmbed hη k) p := by
  obtain ⟨u, c | e⟩ := k <;> rfl

private theorem wave_shrink {η : ℝ} (hη : 0 < η) (k : (H.shrink η hη).family.ChartIndex)
    (q : Lift) : (H.shrink η hη).wave k q = H.wave (H.outerChartEmbed hη k) q := by
  obtain ⟨u, c | e⟩ := k <;> rfl

private theorem dom_shrink {η : ℝ} (hη : 0 < η) {k : (H.shrink η hη).family.ChartIndex} {q : Lift}
    (hq : q ∈ (H.shrink η hη).family.atlas.dom k) :
    q ∈ H.family.atlas.dom (H.outerChartEmbed hη k) := by
  obtain ⟨u, c | e⟩ := k <;> exact hq

/-- Proposition 3.9: on every small range of `ε` a history of the stage `2 m - 2` with `m ≥ a + 1`,
which is also large enough for the residual in the packets, satisfies the pointwise bounds `O(ε^a)`.
The range depends on the accuracy `a`. The packet constant `d` and the constant `L₀` of (2.5) are
positive. -/
theorem exists_outerChartResidualBounds (hd : 0 < d) (hℓ : 0 < seedTaperEll N Λ aStar) {m : ℕ}
    (hm : 1 ≤ m) (hr : r = 2 * m - 2) {a : ℝ} (ha : a + 1 ≤ m)
    (hcore : inwardCoreResidualStage 0 a ≤ r) :
    ∃ η₁ > (0 : ℝ), ∀ (η : ℝ) (hη : 0 < η), η ≤ η₁ →
      (H.shrink η hη).OuterChartResidualBounds a := by
  obtain ⟨C₁, hC₁, η₁, hη₁, h₁⟩ := H.exists_potential_model_le hd hℓ hm hr a ha hcore
  obtain ⟨C₂, -, η₂, hη₂, h₂⟩ := H.exists_wide_model_le hd hℓ hm hr ha
  obtain ⟨η₃, hη₃, hcut⟩ := exists_cut_large
  obtain ⟨B, hB, b, hwave⟩ := ((H.wave_good hℓ).1 0).exists_abs_le
  obtain ⟨C₄, hC₄, hslow⟩ := H.exists_outerChartSlowWave_le hℓ
  let B' := B * 5 ^ b
  have hB' : 0 ≤ B' := by positivity
  let η₄ := 1 / (2 * (B' + 1))
  let η₅ := (1 / (2 * (C₄ + 1))) ^ 2
  have hη₄ : 0 < η₄ := by positivity
  have hη₅ : 0 < η₅ := by positivity
  refine ⟨min (min η₁ η₂) (min η₃ (min η₄ η₅)), by positivity, fun η hη hle ↦ ?_⟩
  have hlt (u : (H.shrink η hη).Index) :
      u.eps < η₁ ∧ u.eps < η₂ ∧ u.eps < η₃ ∧ u.eps < η₄ ∧ u.eps < η₅ := by
    have h₃ := (H.shrink_eps_lt hη u).trans_le hle
    simpa only [lt_min_iff, and_assoc] using h₃
  refine ⟨fun k q hq ↦ ?_, fun k q hq ↦ ?_, ⟨C₁, fun k q hq ↦ ?_⟩, ⟨C₂, fun k q hq hfar ↦ ?_⟩⟩
  · rw [H.wave_shrink hη]
    have hq' := H.dom_shrink hη hq
    have h₃ := hwave _ q hq'
    have h₄ : H.family.atlas.wt q ≤ 5 := by
      have h₅ : -2 < q.1.1 := hq.1.1.1
      change 1 + (2 : ℝ) - q.1.1 ≤ 5
      linarith only [h₅]
    have h₅ : |H.wave (H.outerChartEmbed hη k) q| ≤ B' := h₃.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans (H.family.atlas.one_le_wt hq')) h₄ b) hB)
    have h₆ := (hlt k.1).2.2.2.1
    have h₇ : k.1.eps * (B' + 1) ≤ 1 / 2 := by
      have h₈ := mul_le_mul_of_nonneg_right h₆.le (by positivity : 0 ≤ B' + 1)
      have h₉ : η₄ * (B' + 1) = 1 / 2 := by
        change 1 / (2 * (B' + 1)) * (B' + 1) = 1 / 2
        field_simp
      linarith only [h₈, h₉]
    have h₈ := mul_le_mul_of_nonneg_left (abs_le.mp h₅).1 k.1.eps_pos.le
    linarith only [h₇, h₈, k.1.eps_pos]
  · have h₃ := hslow (k.1.embed (min_le_left _ _), k.2) q hq
    change |k.1.eps * (H.shrink η hη).outerChartSlowWave k q| ≤ C₄ * k.1.eps ^ (1 / 2 : ℝ) at h₃
    have h₄ : k.1.eps ^ (1 / 2 : ℝ) ≤ 1 / (2 * (C₄ + 1)) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.sqrt_le_iff.mpr ⟨by positivity, (hlt k.1).2.2.2.2.le⟩
    have h₅ : C₄ * k.1.eps ^ (1 / 2 : ℝ) ≤ 1 / 2 := by
      have h₆ := mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ C₄ + 1)
      have h₇ : (C₄ + 1) * (1 / (2 * (C₄ + 1))) = 1 / 2 := by field_simp
      have h₈ := Real.rpow_nonneg k.1.eps_pos.le (1 / 2 : ℝ)
      linarith only [h₆, h₇, h₈]
    linarith only [(abs_le.mp h₃).1, h₅]
  · rw [H.model_shrink hη]
    have hq' := H.dom_shrink hη hq
    have h₃ := (H.slab_mem hq').1
    refine h₁ (H.outerChartEmbed hη k) (hlt k.1).1 (outerChartNearPoint k.1.eps q) hq'.1.2 h₃ ?_
    have h₄ := hcut k.1.eps k.1.eps_pos (hlt k.1).2.2.1
    have h₅ : q.1.1 < 2 := hq.1.1.2
    have h₆ := mul_lt_mul_of_pos_left h₅ k.1.eps_pos
    have h₇ : k.1.eps ≤ 1 := ((H.shrink η hη).scales k.1).eps_le_one
    change 1 + k.1.eps * q.1.1 < radialCut k.1.eps / 4
    linarith only [h₄, h₆, h₇]
  · exact h₂ (k.1.embed (min_le_left _ _), k.2) (hlt k.1).2.1 q hq hfar

end SeedTaperHistory

end NLW
