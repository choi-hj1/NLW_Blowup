module

public import NLW.Acoustic.OuterPhasePrimitiveSides
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # (2.11) from the waves of the two sides

Theorem 2. The inward and the outgoing primitives agree at `κ = 1` if the squares of the frequencies
in `κ`, the phases and the derivatives of the profiles in the phase agree there. The function joined
on `1 - ε² ≤ κ ≤ 1` has all properties of `RayPhasePrimitive`. The description of the phase by its
leading waves at all points of the two sides is assumed, as well as the bound of the positive part
of `κ - 1 / R`.
-/

public section

noncomputable section

open Filter Set
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

local notation "Profile" => ℝ × ℝ × Space
local notation "Angles" => ℝ × ℝ
local notation "Seed" => Angles × ℝ × Space

/-- The constants of the last three inequalities of (2.11) may be increased. -/
theorem OuterPhasePrimitiveOn.mono {I : Set ℝ} {J ε η C C₁ C' C₁' L₁ L₂ : ℝ} {rate : Angles}
    {Gc Zc : Seed → ℝ} (h : OuterPhasePrimitiveOn I J ε η C C₁ L₁ L₂ rate Gc Zc) (hε : 0 ≤ ε)
    (hC : C ≤ C') (hC₁ : C₁ ≤ C₁') : OuterPhasePrimitiveOn I J ε η C' C₁' L₁ L₂ rate Gc Zc :=
  { h with
    size := fun θ κ hκ n ↦ (h.size θ κ hκ n).trans (mul_le_mul_of_nonneg_right hC hε)
    gradient := fun θ κ hκ n ↦ (h.gradient θ κ hκ n).trans hC₁ }

/-- Two families of waves with the same frequencies along the clock, opposite or equal frequencies
in `κ`, the same phases and the same derivatives of the profiles in the phase at `κ = 1` have the
same primitive there. -/
theorem outerPhasePrimitiveSum_eq_at_one {ι : Type*} [Fintype ι] {J ε : ℝ} {n : ι → ℝ} {m m' : ι → ℝ → ℝ}
    {F F' : ι → ℝ × Space × ℝ → ℝ} {φ φ' : ι → Seed → ℝ} {θ : Angles} {y : Space}
    (hm : ∀ i, m' i 1 ^ 2 = m i 1 ^ 2) (hφ : ∀ i, φ' i (θ, 1, y) = φ i (θ, 1, y))
    (hF : ∀ i, deriv (fun z ↦ F' i (1, J • y, z)) (φ i (θ, 1, y)) =
      deriv (fun z ↦ F i (1, J • y, z)) (φ i (θ, 1, y))) :
    outerPhasePrimitiveSum J ε (fun κ ↦ κ ^ 2) n m F φ (θ, 1, y) =
      outerPhasePrimitiveSum J ε (fun κ ↦ κ) n m' F' φ' (θ, 1, y) := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ε * (2 * (1 : ℝ) ^ 2 * (m i 1 ^ 2 / n i) * deriv (fun z ↦ F i (1, J • y, z)) (φ i (θ, 1, y))) =
    ε * (2 * (1 : ℝ) * (m' i 1 ^ 2 / n i) * deriv (fun z ↦ F' i (1, J • y, z)) (φ' i (θ, 1, y)))
  rw [hm, hφ, hF, one_pow]

/-- (2.11) for the profile `Gc`, as `RayPhasePrimitive` on `-1/4 ≤ κ ≤ K₀`, with a numerical factor
`A` in the constant `C₁`. Assumed are, for a finite family of waves on each side with the same index
set and frequencies along the clock:
* the profiles have the period `2 π`, and the phases change by multiples of `2 π` over the periods
of the time angles;
* at every point with `1 - ε² ≤ κ ≤ K₀` the phase has the description `OuterPhaseInwardAt` by the
waves `F`, `φ`, and at every   point with `-1/4 ≤ κ ≤ 1` the description `OuterPhaseOutgoingAt` by
the waves `F'`, `φ'`;
* the two families agree at `κ = 1` in the sense of `outerPhasePrimitiveSum_eq_at_one`;
* the inward profiles vanish near `κ = K₀` (the taper);
* `(κ - 1 / R)₊ ≤ C₁ ε`, with `C₁ ≥ 32 c⁴ Λ² + 1`.
Here `J > 0`, `0 < ε`, `ε < 1`, `K₀ > 1`, `c, Λ ≥ 1`, `M > 0`, `K ≥ 0` and `η_* ≤ 1 / 2`. -/
theorem exists_rayPhasePrimitive_of_waves : ∃ A ≥ (1 : ℝ), ∀ {ι : Type*} [Fintype ι]
    {J ε K K₀ c Λ M ηs C₁ L₁ L₂ : ℝ} {rate : Angles} {n : ι → ℝ} {m m' : ι → ℝ → ℝ} {F F' : ι → ℝ × Space × ℝ → ℝ}
    {φ φ' : ι → Seed → ℝ} {Gc : Seed → ℝ}, 0 < J → 0 < ε → ε < 1 → 1 < K₀ → 1 ≤ c → 1 ≤ Λ → 0 < M → 0 ≤ K →
    ηs ≤ 1 / 2 → 32 * c ^ 4 * Λ ^ 2 + 1 ≤ C₁ →
    (∀ i, ∀ κ ∈ Icc (1 - ε ^ 2) K₀, ∀ Y, Function.Periodic (fun z ↦ F i (κ, Y, z)) (2 * Real.pi)) →
    (∀ i, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) 1, ∀ Y, Function.Periodic (fun z ↦ F' i (κ, Y, z)) (2 * Real.pi)) →
    (∀ i θ κ (y : Space), ∃ k : ℤ, φ i (θ + (L₁, 0), κ, y) = φ i (θ, κ, y) + k * (2 * Real.pi)) →
    (∀ i θ κ (y : Space), ∃ k : ℤ, φ i (θ + (0, L₂), κ, y) = φ i (θ, κ, y) + k * (2 * Real.pi)) →
    (∀ i θ κ (y : Space), ∃ k : ℤ, φ' i (θ + (L₁, 0), κ, y) = φ' i (θ, κ, y) + k * (2 * Real.pi)) →
    (∀ i θ κ (y : Space), ∃ k : ℤ, φ' i (θ + (0, L₂), κ, y) = φ' i (θ, κ, y) + k * (2 * Real.pi)) →
    (∀ θ : Angles, ∀ κ ∈ Icc (1 - ε ^ 2) K₀, ∀ y : UnitSphere,
      ∃ (s : Finset ι) (δ g₁ g₂ g₀ η η₁ η₂ : ℝ), 0 ≤ η ∧ 0 ≤ η₂ ∧
        OuterPhaseInwardAt J ε K c Λ M ηs rate n m F φ Gc θ κ y s δ g₁ g₂ g₀ η η₁ η₂) →
    (∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) 1, ∀ y : UnitSphere,
      ∃ (s : Finset ι) (δ g₁ g₂ g₀ η η₁ η₂ : ℝ), 0 ≤ η ∧ 0 ≤ η₂ ∧
        OuterPhaseOutgoingAt J ε K c Λ M ηs rate n m' F' φ' Gc θ κ y s δ g₁ g₂ g₀ η η₁ η₂) →
    (∀ i, m' i 1 ^ 2 = m i 1 ^ 2) →
    (∀ i θ (y : UnitSphere), φ' i (θ, 1, (y : Space)) = φ i (θ, 1, (y : Space))) →
    (∀ i θ (y : UnitSphere), deriv (fun z ↦ F' i (1, J • (y : Space), z)) (φ i (θ, 1, (y : Space))) =
      deriv (fun z ↦ F i (1, J • (y : Space), z)) (φ i (θ, 1, (y : Space)))) →
    (∃ K' < K₀, ∀ i, ∀ κ ∈ Icc K' K₀, ∀ Y z, F i (κ, Y, z) = 0) →
    (∀ θ : Angles, ∀ κ ∈ Icc (-(1 / 4 : ℝ)) K₀, ∀ y : UnitSphere,
      max (κ - 1 / phaseGraphRadial (rayGeomSlice rate θ Gc) (0, κ, (y : Space))) 0 ≤ C₁ * ε) →
    RayPhasePrimitive J K₀ ε ηs (16 * c ^ 3) (A * C₁) L₁ L₂ rate Gc
      (outerPhaseJoin ε (outerPhasePrimitiveSum J ε (fun κ ↦ κ ^ 2) n m F φ)
        (outerPhasePrimitiveSum J ε (fun κ ↦ κ) n m' F' φ')) := by
  obtain ⟨A, hA, hjoin⟩ := exists_rayPhasePrimitive_join
  refine ⟨A, hA, ?_⟩
  intro ι _ J ε K K₀ c Λ M ηs C₁ L₁ L₂ rate n m m' F F' φ φ' Gc hJ hε hε₁ hK₀ hc hΛ hM hK hηs hC₁
    hF hF' hφ₁ hφ₂ hφ₁' hφ₂' hin hout hm hφ hz hvan hdef
  have hε₂ : ε ^ 2 < 1 := pow_lt_one₀ hε.le hε₁ two_ne_zero
  have h₁ := (outerPhasePrimitiveOn_inward (I := Icc (1 - ε ^ 2) K₀) hε hc hΛ hM hK
    (fun κ hκ ↦ (sub_pos.mpr hε₂).trans_le hκ.1) hηs hF hφ₁ hφ₂ hin).mono hε.le le_rfl hC₁
  have h₂ := (outerPhasePrimitiveOn_outgoing (I := Icc (-(1 / 4 : ℝ)) 1) hε hc hΛ hM hK
    (fun κ hκ ↦ ⟨(by norm_num : (-1 : ℝ) ≤ -(1 / 4)).trans hκ.1, hκ.2⟩) hηs hF' hφ₁' hφ₂' hout).mono
      hε.le le_rfl hC₁
  refine hjoin hJ hε hε₁.le hK₀ h₁ h₂ (fun θ y ↦ ?_) ?_ hdef
  · exact outerPhasePrimitiveSum_eq_at_one hm (fun i ↦ hφ i θ y) fun i ↦ hz i θ y
  · obtain ⟨K', hK', hv⟩ := hvan
    refine ⟨K', hK', fun θ κ hκ y ↦ ?_⟩
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have h₃ : (fun z ↦ F i (κ, J • (y : Space), z)) = fun _ ↦ 0 := funext fun z ↦ hv i κ hκ _ z
    change ε * (2 * κ ^ 2 * (m i κ ^ 2 / n i) * deriv (fun z ↦ F i (κ, J • (y : Space), z)) _) = 0
    rw [h₃, deriv_const, mul_zero, mul_zero]

end NLW
