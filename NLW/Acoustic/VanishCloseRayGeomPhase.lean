module

public import NLW.Acoustic.VanishCloseRayGeomPacket

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The phase bounds used along the rays

Theorem 2 is the source of all bounds on the ray coefficients in Section 7. The structure
`RayPhaseBounds` lists its inequalities (2.7), (2.8), (2.9), (2.10) for one outer profile `Gc` in
the time angles, `κ` and the direction, with the constants in the order of the paper: `C` is
numerical, `c` may depend on the angular construction, and `ε` is small after both. The derivative
in the slow time `τ` is taken along the orbit of the time angles with velocity `rate`, and the
derivatives on the sphere are those of the round sphere `S_J`.

* `RayPhaseBounds`: the inequalities.
* `RayPhasePrimitive`: the function `Z_*` of (2.11).
* `RayPhaseBounds.profileBounds`: on `-1/4 ≤ κ ≤ A` the jets have the common bound `5 C A`.
* `RayPhaseBounds.chartAt`: the resulting hypotheses `RayGeomChartAt` for the frozen phase.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Base" => TorusPhase × Space
local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space
local notation "Seed" => Angles × ℝ × Space

/-- The restriction of a profile to the orbit of the time angles through `θ`. -/
@[expose] def rayGeomSlice (rate θ : Angles) (Gc : Seed → ℝ) (q : Profile) : ℝ :=
  Gc (q.1 • rate + θ, q.2)

/-- The inequalities (2.7), (2.8), (2.9), (2.10) of Theorem 2 for the profile `Gc`. Here `J` is the
radius of the round sphere, `d` the separation scale of the packets, `Λ` their width scale, and the
set `𝒪` of Theorem 2 is the complement of the balls of radius `d / 4` about the centers. -/
structure RayPhaseBounds {ι : Type*} (J K ε Λ d C c : ℝ) (rate : Angles)
    (center : ι → Metric.sphere (0 : Space) J) (Gc : Seed → ℝ) : Prop where
  regular : ∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ n : UnitSphere,
    ContDiffAt ℝ 2 Gc (θ, κ, (n : Space))
  /-- (2.7), the sizes. -/
  near : ∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) 2, ∀ n : UnitSphere,
    let R := phaseGraphRadial (rayGeomSlice rate θ Gc)
    let q : Profile := (0, κ, (n : Space))
    1 / C ≤ R q ∧ R q ≤ C ∧ |fderiv ℝ R q (0, 1, 0)| ≤ C ∧ |fderiv ℝ R q (1, 0, 0)| ≤ C / Λ ^ 2 ∧
      ‖phaseGraphAngularGradient J R 0 κ n‖ ≤ C / Λ
  /-- (2.10), the sign of `R_κ` on `𝒪`. -/
  near_sign : ∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) 2, ∀ n : UnitSphere,
    ∀ y : Metric.sphere (0 : Space) J, (y : Space) = J • (n : Space) →
      (∀ i, d / 4 ≤ J * packetRoundAngle y (center i)) →
        fderiv ℝ (phaseGraphRadial (rayGeomSlice rate θ Gc)) (0, κ, (n : Space)) (0, 1, 0) ≤
          -(c * ε ^ 2)
  /-- (2.8). -/
  far : ∀ θ : Angles, ∀ κ ∈ Icc (2 : ℝ) K, ∀ n : UnitSphere,
    let R := phaseGraphRadial (rayGeomSlice rate θ Gc)
    let q : Profile := (0, κ, (n : Space))
    1 / (C * κ) ≤ R q ∧ R q ≤ C / κ ∧ -(2 / κ ^ 2) ≤ fderiv ℝ R q (0, 1, 0) ∧
      fderiv ℝ R q (0, 1, 0) ≤ -(1 / (2 * κ ^ 2)) ∧
      |fderiv ℝ R q (1, 0, 0)| + ‖phaseGraphAngularGradient J R 0 κ n‖ ≤ C / (Λ * κ ^ 2)
  /-- (2.9). -/
  slow : ∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ n : UnitSphere,
    let G := rayGeomSlice rate θ Gc
    let q : Profile := (0, κ, (n : Space))
    let Ga := fun q ↦ fderiv ℝ G q (1, 0, 0)
    |Ga q| ≤ C * ε / Λ ^ (7 / 2 : ℝ) ∧
      ‖phaseGraphAngularGradient J G 0 κ n‖ ≤ C * ε / Λ ^ (5 / 2 : ℝ) ∧
      |fderiv ℝ Ga q (1, 0, 0)| ≤ C / Λ ^ (7 / 2 : ℝ) ∧
      ‖phaseGraphAngularGradient J Ga 0 κ n‖ ≤ C / Λ ^ (5 / 2 : ℝ) ∧
      (∀ Y e : Space, ⟪(n : Space), Y⟫_ℝ = 0 → ⟪(n : Space), e⟫_ℝ = 0 →
        |⟪rayGeomHess J G 0 κ n Y, e⟫_ℝ| ≤ C / Λ ^ (3 / 2 : ℝ) * ‖Y‖ * ‖e‖) ∧
      |fderiv ℝ (phaseGraphRadial G) q (1, 0, 0)| / phaseGraphRadial G q ≤ C / Λ ^ 2

/-- The function `Z_*` of (2.11) in Theorem 2 for the profile `Gc`, as a function `Zs` of the time
angles, `κ` and the direction. The angles have the periods `L₁` and `L₂`. The constant `C` is
numerical; `C₁` may depend on the angular construction and on the comparison constants. The order of
choice of `C₁` and `η` (`η_*` in the paper) is not part of this structure; the final assembly fixes
`η₀` first (`exists_eventually_finalAssembly_geometry`). Derivatives in the slow time `τ` are taken
along the orbit of the time angles, those on the sphere at radius `J`. -/
structure RayPhasePrimitive (J K ε η C C₁ L₁ L₂ : ℝ) (rate : Angles) (Gc Zs : Seed → ℝ) :
    Prop where
  regular : ∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ n : UnitSphere,
    ContDiffAt ℝ 1 Zs (θ, κ, (n : Space))
  periodic_fst : ∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ n : UnitSphere,
    Zs (θ + (L₁, 0), κ, (n : Space)) = Zs (θ, κ, (n : Space))
  periodic_snd : ∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ n : UnitSphere,
    Zs (θ + (0, L₂), κ, (n : Space)) = Zs (θ, κ, (n : Space))
  /-- `Z_*` vanishes near `K`. -/
  vanish : ∃ K' < K, ∀ θ : Angles, ∀ κ ∈ Icc K' K, ∀ n : UnitSphere, Zs (θ, κ, (n : Space)) = 0
  /-- (2.11), the first inequality. -/
  defect : ∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ n : UnitSphere,
    max (κ - 1 / phaseGraphRadial (rayGeomSlice rate θ Gc) (0, κ, (n : Space))) 0 ≤ C₁ * ε
  /-- (2.11), the second inequality. -/
  expansion : ∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ n : UnitSphere,
    let R := phaseGraphRadial (rayGeomSlice rate θ Gc)
    let q : Profile := (0, κ, (n : Space))
    fderiv ℝ (rayGeomSlice rate θ Zs) q (1, 0, 0) - η ≤ 1 + κ * fderiv ℝ R q (0, 1, 0) / R q
  /-- (2.11), the third inequality. -/
  size : ∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ n : UnitSphere,
    |Zs (θ, κ, (n : Space))| ≤ C * ε
  /-- (2.11), the fourth inequality. -/
  gradient : ∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K, ∀ n : UnitSphere,
    let Z := rayGeomSlice rate θ Zs
    |fderiv ℝ Z (0, κ, (n : Space)) (0, 1, 0)| + ‖phaseGraphAngularGradient J Z 0 κ n‖ ≤ C₁

namespace RayPhaseBounds

variable {ι : Type*} {J K ε Λ d C c : ℝ} {rate : Angles} {center : ι → Metric.sphere (0 : Space) J}
  {Gc : Seed → ℝ} (hb : RayPhaseBounds J K ε Λ d C c rate center Gc)
include hb

theorem slice_regular (θ : Angles) {κ : ℝ} (hκ : κ ∈ Icc (-(1 / 4 : ℝ)) K) (n : UnitSphere) :
    ContDiffAt ℝ 2 (rayGeomSlice rate θ Gc) (0, κ, (n : Space)) := by
  have h : ContDiffAt ℝ 2 Gc (((0, κ, (n : Space)) : Profile).1 • rate + θ,
      ((0, κ, (n : Space)) : Profile).2) := by
    rw [zero_smul, zero_add]
    exact hb.regular θ κ hκ n
  exact ContDiffAt.comp (0, κ, (n : Space)) h
    (((contDiffAt_fst.smul contDiffAt_const).add contDiffAt_const).prodMk contDiffAt_snd)

/-- The bounds of (2.7) and (2.8) on the radial coefficient, in one form. -/
theorem radial (hC : 1 ≤ C) (hΛ : 1 ≤ Λ) (θ : Angles) {κ : ℝ}
    (hκ : κ ∈ Icc (-(1 / 4 : ℝ)) K) (n : UnitSphere) :
    let R := phaseGraphRadial (rayGeomSlice rate θ Gc)
    let q : Profile := (0, κ, (n : Space))
    1 / (C * max 2 κ) ≤ R q ∧ R q ≤ C ∧ R q * (1 + max κ 0) ≤ 3 * C ∧
      |fderiv ℝ R q (0, 1, 0)| ≤ C ∧ |fderiv ℝ R q (1, 0, 0)| ≤ C ∧
      ‖phaseGraphAngularGradient J R 0 κ n‖ ≤ C / Λ := by
  intro R q
  have hC₀ : 0 < C := one_pos.trans_le hC
  have hΛ₀ : 0 < Λ := one_pos.trans_le hΛ
  rcases le_total κ 2 with h | h
  · obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hb.near θ κ ⟨hκ.1, h⟩ n
    have h₀ : 0 < R q := (div_pos one_pos hC₀).trans_le h₁
    refine ⟨?_, h₂, ?_, h₃, h₄.trans (div_le_self hC₀.le (one_le_pow₀ hΛ)), h₅⟩
    · refine le_trans ?_ h₁
      rw [max_eq_left h]
      gcongr
      linarith only [hC₀]
    · have : 1 + max κ 0 ≤ 3 := by linarith only [max_le h zero_le_two]
      calc R q * (1 + max κ 0) ≤ C * 3 := by gcongr
        _ = 3 * C := by ring
  · obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hb.far θ κ ⟨h, hκ.2⟩ n
    have hκ₀ : 0 < κ := two_pos.trans_le h
    have h₀ : 0 < R q := (by positivity : 0 < 1 / (C * κ)).trans_le h₁
    have hκ₁ : 1 ≤ κ := by linarith only [h]
    have hκ₂ : 4 ≤ κ ^ 2 := by
      have := pow_le_pow_left₀ zero_le_two h 2
      linarith only [this]
    have h₆ : C / (Λ * κ ^ 2) ≤ C / Λ := by
      gcongr
      exact le_mul_of_one_le_right hΛ₀.le (by linarith only [hκ₂])
    refine ⟨?_, h₂.trans (div_le_self hC₀.le hκ₁), ?_, ?_, ?_, ?_⟩
    · rw [max_eq_right h]
      exact h₁
    · rw [max_eq_left hκ₀.le]
      calc R q * (1 + κ) ≤ C / κ * (1 + κ) := by gcongr
        _ = C * (1 / κ + 1) := by field_simp
        _ ≤ C * (1 + 1) := by
          gcongr
          exact (div_le_one hκ₀).2 hκ₁
        _ ≤ 3 * C := by linarith only [hC₀]
    · have h₇ : 2 / κ ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith only [hκ₂]
      have h₈ : 0 ≤ 1 / (2 * κ ^ 2) := by positivity
      exact abs_le.mpr ⟨by linarith only [h₃, h₇, hC], by linarith only [h₄, h₈, hC₀]⟩
    · have := norm_nonneg (phaseGraphAngularGradient J R 0 κ n)
      have h₉ : C / Λ ≤ C := div_le_self hC₀.le hΛ
      linarith only [this, h₅, h₆, h₉]
    · have := abs_nonneg (fderiv ℝ R q (1, 0, 0))
      linarith only [this, h₅, h₆]

/-- On `-1/4 ≤ κ ≤ A` all the profile jets are bounded by `5 C A`. -/
theorem profileBounds (hC : 1 ≤ C) (hΛ : 1 ≤ Λ) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1) {A : ℝ} (hA : 2 ≤ A)
    (hAK : A ≤ K) (θ : Angles) {κ : ℝ} (hκ : κ ∈ Icc (-(1 / 4 : ℝ)) A) (n : UnitSphere) :
    RayProfileBounds J (5 * C * A) (rayGeomSlice rate θ Gc) κ n := by
  have hκ' : κ ∈ Icc (-(1 / 4 : ℝ)) K := ⟨hκ.1, hκ.2.trans hAK⟩
  have hC₀ : 0 < C := one_pos.trans_le hC
  have hΛ₀ : 0 < Λ := one_pos.trans_le hΛ
  have hCA : C ≤ 5 * C * A := by
    have := mul_le_mul_of_nonneg_left hA hC₀.le
    linarith only [this, hC₀]
  have hAA : A ≤ 5 * C * A := by
    have := mul_le_mul_of_nonneg_right hC (by linarith only [hA] : 0 ≤ A)
    have h₂ : 0 ≤ C * A := by positivity
    linarith only [this, h₂]
  have hpow (s : ℝ) (hs : 0 ≤ s) : C / Λ ^ s ≤ 5 * C * A :=
    (div_le_self hC₀.le (Real.one_le_rpow hΛ hs)).trans hCA
  have hpowε (s : ℝ) (hs : 0 ≤ s) : C * ε / Λ ^ s ≤ 5 * C * A :=
    (div_le_self (by positivity) (Real.one_le_rpow hΛ hs)).trans
      ((mul_le_of_le_one_right hC₀.le hε₁).trans hCA)
  obtain ⟨r₁, r₂, -, r₄, r₅, r₆⟩ := hb.radial hC hΛ θ hκ' n
  obtain ⟨s₁, s₂, s₃, s₄, s₅, -⟩ := hb.slow θ κ hκ' n
  have hmax : max 2 κ ≤ A := max_le hA hκ.2
  refine ⟨hb.slice_regular θ hκ' n, ?_, ?_, r₂.trans hCA, s₁.trans (hpowε _ (by norm_num)),
    s₂.trans (hpowε _ (by norm_num)), s₃.trans (hpow _ (by norm_num)),
    s₄.trans (hpow _ (by norm_num)), fun Y e hY he ↦ (s₅ Y e hY he).trans ?_, r₅.trans hCA,
    r₄.trans hCA, r₆.trans ((div_le_self hC₀.le hΛ).trans hCA)⟩
  · exact abs_le.mpr ⟨by linarith only [hκ.1, hA, hAA], hκ.2.trans hAA⟩
  · refine le_trans ?_ r₁
    have h₂ : 0 < max 2 κ := two_pos.trans_le (le_max_left _ _)
    have h₃ : C * max 2 κ ≤ C * A := by gcongr
    have h₄ : 0 ≤ C * A := by positivity
    refine one_div_le_one_div_of_le (by positivity) ?_
    linarith only [h₃, h₄]
  · gcongr
    exact hpow _ (by norm_num)

end RayPhaseBounds

/-- The null coordinate and the interface radius. -/
theorem interiorSimilarityRadius_le_iff {α L K : ℝ} (hα : 0 < α) (hL : 0 < L)
    (hK : 0 ≤ K) (y : Space) :
    interiorSimilarityRadius α L K ≤ ‖y‖ ↔ rayGeomKappa α L y ≤ K := by
  have hαL := mul_pos hα hL
  rw [interiorSimilarityRadius, rayGeomKappa_eq, div_le_iff₀ (by positivity),
    div_le_iff₀ (by positivity)]
  constructor <;> intro h <;> linarith only [h]

/-- Points with `κ ≤ K` are not at the center. -/
theorem ne_zero_of_rayGeomKappa_le {α L K : ℝ} (hα : 0 < α) (hL : 0 < L) (hK : 0 ≤ K)
    (hαLK : α * L * K < 1) {y : Space} (hy : rayGeomKappa α L y ≤ K) : y ≠ 0 := by
  have h₁ := (interiorSimilarityRadius_le_iff hα hL hK y).2 hy
  have h₂ : 0 < interiorSimilarityRadius α L K :=
    div_pos (sub_pos.2 hαLK) (by positivity)
  exact norm_pos_iff.mp (h₂.trans_le h₁)

/-- The hypotheses `RayGeomChartAt` at the points with `-1/4 ≤ κ ≤ A`, from the phase bounds. -/
theorem RayPhaseBounds.chartAt {ι : Type*} {α L K ε Λ d C c : ℝ} {Ω rate : Angles}
    {f : Base → ℝ} {center : ι → Metric.sphere (0 : Space) (nullSphereRadius (α * L))}
    {Gc : Seed → ℝ}
    (hb : RayPhaseBounds (nullSphereRadius (α * L)) K ε Λ d C c rate center Gc)
    (hf : ContDiff ℝ 3 f) (hchart : RayGeomOuterChart Ω rate f α L K Gc)
    (hα : 0 < α) (hα₁ : α < 1) (hL : 0 < L) (hL₁ : L ≤ 1) (hαLK : α * L * K < 1)
    (hJ : 1 ≤ nullSphereRadius (α * L)) (hC : 1 ≤ C) (hΛ : 1 ≤ Λ) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    {A : ℝ} (hA : 2 ≤ A) (hAK : A ≤ K) (hs : 100 * (α * (5 * C * A) ^ 6) ≤ 1)
    {p : TorusPhase} (hp : p ∈ torusPhaseSet) :
    ∃ θ : Angles, ∀ y : Space, rayGeomKappa α L y ∈ Icc (-(1 / 4 : ℝ)) A →
      RayGeomChartAt Ω f α L (5 * C * A) (rayGeomSlice rate θ Gc) p y := by
  have hK : 0 ≤ K := by linarith only [hA, hAK]
  obtain ⟨θ, hθ⟩ := hchart p hp
  refine ⟨θ, fun y hy ↦ ?_⟩
  have hyK := hy.2.trans hAK
  have h1 : 1 ≤ 5 * C * A := by
    have := mul_le_mul hC hA zero_le_two (zero_le_one.trans hC)
    linarith only [this]
  exact
    { smooth := hf
      α_pos := hα
      L_pos := hL
      L_le := hL₁
      α_lt := hα₁
      one_le_radius := hJ
      one_le := h1
      small := hs
      ne_zero := ne_zero_of_rayGeomKappa_le hα hL hK hαLK hyK
      germ := hθ y ((interiorSimilarityRadius_le_iff hα hL hK y).2 hyK)
      bounds := hb.profileBounds hC hΛ hε hε₁ hA hAK θ hy _ }

end NLW
