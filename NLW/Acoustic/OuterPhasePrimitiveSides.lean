module

public import NLW.Acoustic.OuterPhasePrimitiveFamily
public import NLW.Acoustic.OuterPhaseRegion
public import NLW.Acoustic.OuterPhaseJoin
import NLW.Acoustic.OuterPhasePrimitiveOneSided
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The function `Z_*` from the leading waves of the two sides

Theorem 2, (2.11). On the inward side the primitive has the factor `σ = κ²` and on the outgoing side
`σ = κ`. If at every point of a side the phase has the description `OuterPhaseInwardAt` or
`OuterPhaseOutgoingAt` by the active waves of the family, the primitive satisfies the last three
inequalities of (2.11) there. The two factors are equal at `κ = 1`. The agreement of the two
primitives there and their joining on `1 - ε² ≤ κ ≤ 1` are treated in `OuterPhasePrimitiveMain`.
-/

public section

noncomputable section

open Filter Set
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

local notation "Profile" => ℝ × ℝ × Space
local notation "Angles" => ℝ × ℝ
local notation "Seed" => Angles × ℝ × Space

/-- The description of the profile `Gc` at a point of the inward side by the active waves of a
family. The function of `κ` in `OuterPhaseLeading` has a second derivative `g₂` with the one-sided
bound `1 + 2 κ² g₂ ≥ -η₂` and `|2 κ² g₂| ≤ g₀`, `κ R` is within `η₁` of one, and `κ² δ ≤ 2`, where
`δ` is the decay of the waves. The bound is one-sided because of the layer near `κ = 1`. The numbers
are small as displayed in `budget`. -/
structure OuterPhaseInwardAt {ι : Type*} (J ε K c Λ M ηs : ℝ) (rate : Angles) (n : ι → ℝ)
    (m : ι → ℝ → ℝ) (F : ι → ℝ × Space × ℝ → ℝ) (φ : ι → Seed → ℝ) (Gc : Seed → ℝ) (θ : Angles) (κ : ℝ)
    (y : UnitSphere) (s : Finset ι) (δ g₁ g₂ g₀ η η₁ η₂ : ℝ) : Prop where
  active : OuterPhaseActiveWaves J ε K c Λ M δ rate n m F φ θ κ y s
  leading : OuterPhaseLeading J ε η g₁ g₂ s (fun i ↦ outerPhaseWaveAt J ε (outerPhaseExpandTerm J (F i))
    (rayGeomSlice rate θ (φ i)) (0, κ, (y : Space))) (rayGeomSlice rate θ Gc) κ y
  decay_nonneg : 0 ≤ δ
  decay : κ ^ 2 * δ ≤ 2
  velocity : |κ * phaseGraphRadial (rayGeomSlice rate θ Gc) (0, κ, (y : Space)) - 1| ≤ η₁
  curvature : -η₂ ≤ 1 + 2 * κ ^ 2 * g₂
  curvature_le : |2 * κ ^ 2 * g₂| ≤ g₀
  half : η₁ ≤ 1 / 2
  budget : η₂ + 8 * ε * M * (c ^ 3 * Λ ^ 4 * (κ ^ 2 + 2 * κ) * ((1 + 2 * K) * K)) + 2 * κ ^ 2 * η +
    2 * η₁ * (g₀ + 16 * c ^ 2 + 2 * κ ^ 2 * η) ≤ ηs

/-- The description of the profile `Gc` at a point of the transition and of the outgoing side,
`|κ| ≤ 1`, by the active waves of a family. The velocity `R` is within `η₁` of one, and the function
of `κ` in `OuterPhaseLeading` has a second derivative `g₂` with `|g₂| ≤ g₀` and the one-sided bound
`1 + 2 κ g₂ ≥ -η₂`. The decay of the waves is at most two, and the numbers are small as displayed in
`budget`. -/
structure OuterPhaseOutgoingAt {ι : Type*} (J ε K c Λ M ηs : ℝ) (rate : Angles) (n : ι → ℝ)
    (m : ι → ℝ → ℝ) (F : ι → ℝ × Space × ℝ → ℝ) (φ : ι → Seed → ℝ) (Gc : Seed → ℝ) (θ : Angles) (κ : ℝ)
    (y : UnitSphere) (s : Finset ι) (δ g₁ g₂ g₀ η η₁ η₂ : ℝ) : Prop where
  active : OuterPhaseActiveWaves J ε K c Λ M δ rate n m F φ θ κ y s
  leading : OuterPhaseLeading J ε η g₁ g₂ s (fun i ↦ outerPhaseWaveAt J ε (outerPhaseExpandTerm J (F i))
    (rayGeomSlice rate θ (φ i)) (0, κ, (y : Space))) (rayGeomSlice rate θ Gc) κ y
  decay_nonneg : 0 ≤ δ
  decay : δ ≤ 2
  velocity : |phaseGraphRadial (rayGeomSlice rate θ Gc) (0, κ, (y : Space)) - 1| ≤ η₁
  curvature : -η₂ ≤ 1 + 2 * κ * g₂
  curvature_le : |g₂| ≤ g₀
  half : η₁ ≤ 1 / 2
  budget : η₂ + 8 * ε * M * (c ^ 3 * Λ ^ 4 * 2 * ((1 + 2 * K) * K)) + 4 * η + 8 * η₁ * (g₀ + 8 * c ^ 2 + η) ≤ ηs

variable {ι : Type*} [Fintype ι] {J ε K c Λ M ηs L₁ L₂ : ℝ} {rate : Angles} {n : ι → ℝ} {m : ι → ℝ → ℝ}
  {F : ι → ℝ × Space × ℝ → ℝ} {φ : ι → Seed → ℝ} {Gc : Seed → ℝ} {I : Set ℝ} {σ : ℝ → ℝ}

/-- The periods of the function of a family. The profiles have the period `2 π` in the phase, and
the phases change by multiples of `2 π`. -/
theorem outerPhasePrimitiveSum_periodic {x x' : Seed} (hx : x'.2 = x.2)
    (hF : ∀ i, Function.Periodic (fun z ↦ F i (x.2.1, J • x.2.2, z)) (2 * Real.pi))
    (hφ : ∀ i, ∃ k : ℤ, φ i x' = φ i x + k * (2 * Real.pi)) :
    outerPhasePrimitiveSum J ε σ n m F φ x' = outerPhasePrimitiveSum J ε σ n m F φ x := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨k, hk⟩ := hφ i
  have h₁ : (fun z ↦ F i (x.2.1, J • x.2.2, z + k * (2 * Real.pi))) = fun z ↦ F i (x.2.1, J • x.2.2, z) :=
    funext ((hF i).int_mul k)
  have h₂ := deriv_comp_add_const (f := fun z ↦ F i (x.2.1, J • x.2.2, z)) (k * (2 * Real.pi)) (φ i x)
  rw [h₁] at h₂
  rw [hx, hk, h₂]

/-- The last three inequalities of (2.11) on the inward side, for `κ` in a set `I` of positive
numbers, `J ≠ 0`, `0 < ε`, `c, Λ ≥ 1`, `M > 0`, `K ≥ 0` and `η_* ≤ 1 / 2`. At every point the
profile has the description `OuterPhaseInwardAt`. The function is at most `16 c³ ε`, and its
derivatives in `κ` and on the sphere are at most `32 c⁴ Λ² + 1`. -/
theorem outerPhasePrimitiveOn_inward (hε : 0 < ε) (hc : 1 ≤ c) (hΛ : 1 ≤ Λ) (hM : 0 < M) (hK : 0 ≤ K)
    (hI : I ⊆ Ioi 0) (hηs : ηs ≤ 1 / 2)
    (hF : ∀ i, ∀ κ ∈ I, ∀ Y, Function.Periodic (fun z ↦ F i (κ, Y, z)) (2 * Real.pi))
    (hφ₁ : ∀ i θ κ (y : Space), ∃ k : ℤ, φ i (θ + (L₁, 0), κ, y) = φ i (θ, κ, y) + k * (2 * Real.pi))
    (hφ₂ : ∀ i θ κ (y : Space), ∃ k : ℤ, φ i (θ + (0, L₂), κ, y) = φ i (θ, κ, y) + k * (2 * Real.pi))
    (hG : ∀ θ : Angles, ∀ κ ∈ I, ∀ y : UnitSphere, ∃ (s : Finset ι) (δ g₁ g₂ g₀ η η₁ η₂ : ℝ),
      0 ≤ η ∧ 0 ≤ η₂ ∧
        OuterPhaseInwardAt J ε K c Λ M ηs rate n m F φ Gc θ κ y s δ g₁ g₂ g₀ η η₁ η₂) :
    OuterPhasePrimitiveOn I J ε ηs (16 * c ^ 3) (32 * c ^ 4 * Λ ^ 2 + 1) L₁ L₂ rate Gc
      (outerPhasePrimitiveSum J ε (fun κ ↦ κ ^ 2) n m F φ) := by
  have hσ : ContDiff ℝ ∞ (fun κ : ℝ ↦ κ ^ 2) := contDiff_id.pow 2
  have hc₀ : 0 < c := one_pos.trans_le hc
  have hΛ₀ : 0 < Λ := one_pos.trans_le hΛ
  -- The bounds at one point.
  have hpoint (θ : Angles) {κ : ℝ} (hκ : κ ∈ I) (y : UnitSphere) :
      ContDiffAt ℝ 1 (outerPhasePrimitiveSum J ε (fun κ ↦ κ ^ 2) n m F φ) (θ, κ, (y : Space)) ∧
      (let R := phaseGraphRadial (rayGeomSlice rate θ Gc)
        let q : Profile := (0, κ, (y : Space))
        fderiv ℝ (rayGeomSlice rate θ (outerPhasePrimitiveSum J ε (fun κ ↦ κ ^ 2) n m F φ)) q
          (1, 0, 0) - ηs ≤ 1 + κ * fderiv ℝ R q (0, 1, 0) / R q) ∧
      |outerPhasePrimitiveSum J ε (fun κ ↦ κ ^ 2) n m F φ (θ, κ, (y : Space))| ≤ 16 * c ^ 3 * ε ∧
      (let Z := rayGeomSlice rate θ (outerPhasePrimitiveSum J ε (fun κ ↦ κ ^ 2) n m F φ);
        |fderiv ℝ Z (0, κ, (y : Space)) (0, 1, 0)| + ‖phaseGraphAngularGradient J Z 0 κ y‖ ≤
          32 * c ^ 4 * Λ ^ 2 + 1) := by
    obtain ⟨s, δ, g₁, g₂, g₀, η, η₁, η₂, hη, hη₂, h⟩ := hG θ κ hκ y
    have hκ₀ : 0 < κ := hI hκ
    have hσ₀ : |(fun κ : ℝ ↦ κ ^ 2) κ| ≤ κ ^ 2 := (abs_of_nonneg (sq_nonneg κ)).le
    have hσ₁ : |deriv (fun κ : ℝ ↦ κ ^ 2) κ| ≤ 2 * κ := by
      have h₁ : deriv (fun κ : ℝ ↦ κ ^ 2) κ = 2 * κ := by simp
      rw [h₁, abs_of_pos (by positivity)]
    obtain ⟨b₁, b₂, b₃⟩ := h.active.primitive_bounds hε hc hΛ hM h.decay_nonneg hK hσ hσ₀ hσ₁
    set L := c ^ 3 * Λ ^ 4 * (κ ^ 2 + 2 * κ) * ((1 + 2 * K) * K) with hL
    have hL₀ : 0 ≤ L := by positivity
    have hL₂ : 2 * c ^ 3 * Λ ^ 4 * (κ ^ 2 + 2 * κ) * ((1 + 2 * K) * K) = 2 * L := by rw [hL]; ring
    rw [hL₂] at b₂ b₃
    have hη₁ : 0 ≤ η₁ := (abs_nonneg _).trans h.velocity
    have hg₀ : 0 ≤ g₀ := (abs_nonneg _).trans h.curvature_le
    have hbud := h.budget
    rw [← hL] at hbud
    have hrest : 0 ≤ 2 * κ ^ 2 * η + 2 * η₁ * (g₀ + 16 * c ^ 2 + 2 * κ ^ 2 * η) := by positivity
    have hsmall : 8 * ε * M * L ≤ 1 / 2 := by linarith only [hbud, hrest, hη₂, hηs]
    refine ⟨h.active.contDiffAt hσ, ?_, ?_, ?_⟩
    · have hS := h.active.waves.abs_oscillation_le hc hΛ hM h.decay_nonneg
      have h₁ := h.leading.expansion_inward_oneSided hκ₀ h.half h.velocity h.curvature h.curvature_le hS b₃
      refine le_trans (sub_le_sub_left ?_ _) h₁
      have h₂ : 2 * κ ^ 2 * (4 * c ^ 2 * δ) ≤ 16 * c ^ 2 := by
        have := mul_le_mul_of_nonneg_left h.decay (show 0 ≤ 8 * c ^ 2 by positivity)
        linarith only [this]
      have h₃ : 2 * η₁ * (g₀ + 2 * κ ^ 2 * (4 * c ^ 2 * δ) + 2 * κ ^ 2 * η) ≤
          2 * η₁ * (g₀ + 16 * c ^ 2 + 2 * κ ^ 2 * η) :=
        mul_le_mul_of_nonneg_left (by linarith only [h₂]) (by positivity)
      linarith only [hbud, h₃]
    · have h₁ : (θ, κ, (y : Space)) = ((0 : ℝ) • rate + θ, (κ, (y : Space))) := by
        rw [zero_smul, zero_add]
      rw [h₁]
      refine b₁.trans ?_
      have h₂ := mul_le_mul_of_nonneg_left h.decay (show 0 ≤ 8 * c ^ 3 * ε by positivity)
      linarith only [h₂]
    · refine b₂.trans ?_
      have h₂ := mul_le_mul_of_nonneg_left h.decay (show 0 ≤ 16 * c ^ 4 * Λ ^ 2 by positivity)
      linarith only [h₂, hsmall]
  refine ⟨fun θ κ hκ y ↦ (hpoint θ hκ y).1, fun θ κ hκ y ↦ ?_, fun θ κ hκ y ↦ ?_,
    fun θ κ hκ y ↦ (hpoint θ hκ y).2.1, fun θ κ hκ y ↦ (hpoint θ hκ y).2.2.1,
    fun θ κ hκ y ↦ (hpoint θ hκ y).2.2.2⟩
  · exact outerPhasePrimitiveSum_periodic rfl (fun i ↦ hF i κ hκ _) fun i ↦ hφ₁ i θ κ y
  · exact outerPhasePrimitiveSum_periodic rfl (fun i ↦ hF i κ hκ _) fun i ↦ hφ₂ i θ κ y

/-- The last three inequalities of (2.11) on the transition and the outgoing side, for `κ` in a set
`I ⊆ [-1, 1]`, `0 < ε`, `c, Λ ≥ 1`, `M > 0`, `K ≥ 0` and `η_* ≤ 1 / 2`. At every point the profile
has the description `OuterPhaseOutgoingAt`. The constants are those of the inward side. -/
theorem outerPhasePrimitiveOn_outgoing (hε : 0 < ε) (hc : 1 ≤ c) (hΛ : 1 ≤ Λ) (hM : 0 < M) (hK : 0 ≤ K)
    (hI : I ⊆ Icc (-1) 1) (hηs : ηs ≤ 1 / 2)
    (hF : ∀ i, ∀ κ ∈ I, ∀ Y, Function.Periodic (fun z ↦ F i (κ, Y, z)) (2 * Real.pi))
    (hφ₁ : ∀ i θ κ (y : Space), ∃ k : ℤ, φ i (θ + (L₁, 0), κ, y) = φ i (θ, κ, y) + k * (2 * Real.pi))
    (hφ₂ : ∀ i θ κ (y : Space), ∃ k : ℤ, φ i (θ + (0, L₂), κ, y) = φ i (θ, κ, y) + k * (2 * Real.pi))
    (hG : ∀ θ : Angles, ∀ κ ∈ I, ∀ y : UnitSphere, ∃ (s : Finset ι) (δ g₁ g₂ g₀ η η₁ η₂ : ℝ),
      0 ≤ η ∧ 0 ≤ η₂ ∧
        OuterPhaseOutgoingAt J ε K c Λ M ηs rate n m F φ Gc θ κ y s δ g₁ g₂ g₀ η η₁ η₂) :
    OuterPhasePrimitiveOn I J ε ηs (16 * c ^ 3) (32 * c ^ 4 * Λ ^ 2 + 1) L₁ L₂ rate Gc
      (outerPhasePrimitiveSum J ε (fun κ ↦ κ) n m F φ) := by
  have hσ : ContDiff ℝ ∞ (fun κ : ℝ ↦ κ) := contDiff_id
  have hc₀ : 0 < c := one_pos.trans_le hc
  have hΛ₀ : 0 < Λ := one_pos.trans_le hΛ
  have hpoint (θ : Angles) {κ : ℝ} (hκ : κ ∈ I) (y : UnitSphere) :
      ContDiffAt ℝ 1 (outerPhasePrimitiveSum J ε (fun κ ↦ κ) n m F φ) (θ, κ, (y : Space)) ∧
      (let R := phaseGraphRadial (rayGeomSlice rate θ Gc)
        let q : Profile := (0, κ, (y : Space))
        fderiv ℝ (rayGeomSlice rate θ (outerPhasePrimitiveSum J ε (fun κ ↦ κ) n m F φ)) q
          (1, 0, 0) - ηs ≤ 1 + κ * fderiv ℝ R q (0, 1, 0) / R q) ∧
      |outerPhasePrimitiveSum J ε (fun κ ↦ κ) n m F φ (θ, κ, (y : Space))| ≤ 16 * c ^ 3 * ε ∧
      (let Z := rayGeomSlice rate θ (outerPhasePrimitiveSum J ε (fun κ ↦ κ) n m F φ);
        |fderiv ℝ Z (0, κ, (y : Space)) (0, 1, 0)| + ‖phaseGraphAngularGradient J Z 0 κ y‖ ≤
          32 * c ^ 4 * Λ ^ 2 + 1) := by
    obtain ⟨s, δ, g₁, g₂, g₀, η, η₁, η₂, hη, hη₂, h⟩ := hG θ κ hκ y
    have hκ₁ : |κ| ≤ 1 := abs_le.mpr (hI hκ)
    have hσ₁ : |deriv (fun κ : ℝ ↦ κ) κ| ≤ 1 := by
      have h₁ : deriv (fun κ : ℝ ↦ κ) κ = 1 := by simp
      rw [h₁, abs_one]
    obtain ⟨b₁, b₂, b₃⟩ := h.active.primitive_bounds hε hc hΛ hM h.decay_nonneg hK hσ
      (σ₀ := 1) hκ₁ hσ₁
    set L := c ^ 3 * Λ ^ 4 * 2 * ((1 + 2 * K) * K) with hL
    have hL₀ : 0 ≤ L := by positivity
    have hL₂ : 2 * c ^ 3 * Λ ^ 4 * (1 + 1) * ((1 + 2 * K) * K) = 2 * L := by rw [hL]; ring
    rw [hL₂] at b₂ b₃
    have hδ := h.decay
    have hη₁ : 0 ≤ η₁ := (abs_nonneg _).trans h.velocity
    have hg₀ : 0 ≤ g₀ := (abs_nonneg _).trans h.curvature_le
    have hbud := h.budget
    rw [← hL] at hbud
    have hrest : 0 ≤ 4 * η + 8 * η₁ * (g₀ + 8 * c ^ 2 + η) := by positivity
    have hsmall : 8 * ε * M * L ≤ 1 / 2 := by linarith only [hbud, hrest, hη₂, hηs]
    refine ⟨h.active.contDiffAt hσ, ?_, ?_, ?_⟩
    · have hS := h.active.waves.abs_oscillation_le hc hΛ hM h.decay_nonneg
      have h₁ := h.leading.expansion_outgoing (hκ₁.trans one_le_two) h.half h.velocity h.curvature
        h.curvature_le hS b₃
      refine le_trans (sub_le_sub_left ?_ _) h₁
      have h₂ : 4 * c ^ 2 * δ ≤ 8 * c ^ 2 := by
        have := mul_le_mul_of_nonneg_left hδ (show 0 ≤ 4 * c ^ 2 by positivity)
        linarith only [this]
      have h₃ : 8 * η₁ * (g₀ + 4 * c ^ 2 * δ + η) ≤ 8 * η₁ * (g₀ + 8 * c ^ 2 + η) :=
        mul_le_mul_of_nonneg_left (by linarith only [h₂]) (by positivity)
      linarith only [hbud, h₃]
    · have h₁ : (θ, κ, (y : Space)) = ((0 : ℝ) • rate + θ, (κ, (y : Space))) := by
        rw [zero_smul, zero_add]
      rw [h₁]
      refine b₁.trans ?_
      have h₂ := mul_le_mul_of_nonneg_left hδ (show 0 ≤ 8 * c ^ 3 * ε by positivity)
      linarith only [h₂]
    · refine b₂.trans ?_
      have h₂ := mul_le_mul_of_nonneg_left hδ (show 0 ≤ 16 * c ^ 4 * Λ ^ 2 by positivity)
      linarith only [h₂, hsmall]
  refine ⟨fun θ κ hκ y ↦ (hpoint θ hκ y).1, fun θ κ hκ y ↦ ?_, fun θ κ hκ y ↦ ?_,
    fun θ κ hκ y ↦ (hpoint θ hκ y).2.1, fun θ κ hκ y ↦ (hpoint θ hκ y).2.2.1,
    fun θ κ hκ y ↦ (hpoint θ hκ y).2.2.2⟩
  · exact outerPhasePrimitiveSum_periodic rfl (fun i ↦ hF i κ hκ _) fun i ↦ hφ₁ i θ κ y
  · exact outerPhasePrimitiveSum_periodic rfl (fun i ↦ hF i κ hκ _) fun i ↦ hφ₂ i θ κ y

end NLW
