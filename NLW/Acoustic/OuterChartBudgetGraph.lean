module

public import NLW.Acoustic.OuterChartBudgetPoint
public import NLW.Acoustic.OuterChartDataLayerUniform
public import NLW.Acoustic.OuterExactPartition
public import NLW.Acoustic.BaseFamilyOuterGlobalProfile
import all NLW.Acoustic.OuterExactPartition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The budget over the disks about the packets

Lemma 4.2(i) and Section 6.4. The graphs of the outgoing region have heights below one if the
initial radius `R₀` is at least the bound of the profile. Over the support of the cutoff of a disk,
the description `OuterPhaseNear` of the phase of a chart solution gives the bounds `DampingBudget`
at the points of these graphs with `κ ≥ -1 / 4`, in the form of the field `budget` of
`OuterExactPieceSigns`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Phys" => ℝ × Angles × Space

/-- Lemma 4.2(i), (4.8): over the outgoing region the height of a graph of a profile with the bound
`B` is below one, if `R₀ ≥ B` and `R₀ ≥ 1`. -/
theorem OuterChartProfileLE.outerChartBudget_height_lt {n : ℕ} {B ε R₀ : ℝ} {O : OuterProfile} {F : OuterFrame}
    (h : OuterChartProfileLE n B ε (ε ^ 2) O F) (hε : 0 < ε) (hR₀ : 1 ≤ R₀) (hB : B ≤ R₀)
    {z : OuterChartPoint} (hz : z.1 ∈ Ioo (ε ^ 2 * R₀) (3 / 2)) : O.height ε z < 1 := by
  have hε₂ : 0 < ε ^ 2 := pow_pos hε 2
  have hreg : z ∈ outerChartGraphRegion (ε ^ 2) :=
    ⟨(le_mul_of_one_le_right hε₂.le hR₀).trans_lt hz.1, hz.2.trans (by norm_num)⟩
  have hQ : |O.Q z| ≤ B := h.Q [] (Nat.zero_le _) z hreg
  have h₁ : ε ^ 2 * O.Q z ≤ ε ^ 2 * R₀ :=
    mul_le_mul_of_nonneg_left (((le_abs_self _).trans hQ).trans hB) hε₂.le
  have h₂ : O.height ε z = 1 - z.1 + ε ^ 2 * O.Q z := rfl
  rw [h₂]
  linarith only [h₁, hz.1]

/-- The support of the cutoff of the disk of radius `R` about `c k` lies in the disk of radius `X` about `p`,
if the distance of the centers plus `2 R` is at most `X`. The distances are scaled by `Q`. -/
theorem outerChartBudget_dist_le {κ : Type} [Fintype κ] {Q R X : ℝ} {c : κ → UnitSphere} {k : κ} {p y : UnitSphere}
    (hQ : 0 ≤ Q) (hR : 0 < R) (hX : Q * ‖(c k : Space) - p‖ + 2 * R ≤ X)
    (hy : (y : Space) ∈ tsupport (outerExactPartition Q R c (some k))) : Q * ‖(y : Space) - p‖ ≤ X := by
  have h₁ : Q * ‖(y : Space) - c k‖ ≤ 2 * R := outerExactDisk_support hR hy
  have h₂ : Q * ‖(y : Space) - p‖ ≤ Q * (‖(y : Space) - c k‖ + ‖(c k : Space) - p‖) :=
    mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ _ _) hQ
  rw [mul_add] at h₂
  linarith only [h₁, h₂, hX]

/-- Theorem 2 for a chart solution, in the form of the field `budget` of `OuterExactPieceSigns`. For
all small `ε`, let `G` be a function of the height, the angles of period one and the direction, and
let `height` be the function of the graphs. Assume that at the points of the graphs `ε² R₀ < t < 3 /
2` with `-1 / 4 ≤ κ`, over the disk of radius `X` about `p`, the height is at most two and the phase
of `G` has the description `OuterPhaseNear` with the constant `outerPhaseExpandConst`. Then over the
support of the cutoff of every disk whose double lies in this disk, `G` has the budget
`DampingBudget` with the constants `1 / (2 C)`, `4 C`, `C = outerChartBudgetConst`, with every gap
`0 ≤ ς ≤ 1 / (8 C)` and every `A ≥ 1`. The bound of `ε` is a number. -/
theorem eventually_outerChartBudget_pieces : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ι : Type*} {N : ℕ}
    {α L Q X R₀ Λ M ς A : ℝ} {G height : Phys → ℝ} {p : UnitSphere},
    1 ≤ Λ → 0 < M → 0 ≤ α → α ≤ 1 → 0 ≤ Q → 0 ≤ ς → 8 * outerChartBudgetConst * ς ≤ 1 → 1 ≤ A →
    (∀ t ∈ Ioo (ε ^ 2 * R₀) (3 / 2), ∀ (θ : Angles) (y : UnitSphere), Q * ‖(y : Space) - p‖ ≤ X →
      -(1 / 4 : ℝ) ≤ height (t, (θ, (y : Space))) → height (t, (θ, (y : Space))) ≤ 2 ∧
        OuterPhaseNear ι (nullSphereRadius (α * L)) ε outerPhaseExpandConst Λ M
          (rayGeomSlice (ε⁻¹ • seedTaperRates N) ((2 * Real.pi) • θ) (outerPhaseExpandSeed G))
            (height (t, (θ, (y : Space)))) y) →
    ∀ {κ : Type} [Fintype κ] {R : ℝ} {c : κ → UnitSphere} {k : κ}, 0 < R →
      Q * ‖(c k : Space) - p‖ + 2 * R ≤ X →
      ∀ y ∈ {y : UnitSphere | (y : Space) ∈ tsupport (outerExactPartition Q R c (some k))},
        ∀ t ∈ Ioo (ε ^ 2 * R₀) (3 / 2), ∀ θ : Angles, -(1 / 4) ≤ height (t, θ, (y : Space)) →
          DampingBudget ε α L (1 / (2 * outerChartBudgetConst)) (4 * outerChartBudgetConst) A ς
            (outerGlobalClock N) G θ (height (t, θ, (y : Space))) y := by
  filter_upwards [eventually_outerChartBudget_of_near] with ε h
  intro ι N α L Q X R₀ Λ M ς A G height p hΛ hM hα hα₁ hQ hς hgap hA hnear κ _ R c k hR hX y hy t ht θ hκ
  obtain ⟨h₂, hn⟩ := hnear t ht θ y (outerChartBudget_dist_le hQ hR hX hy) hκ
  have hrates : outerGlobalClock N = (2 * Real.pi)⁻¹ • seedTaperRates N := by
    rw [outerGlobalClock, angularTime, seedTaperRates]
    push_cast
    rfl
  rw [hrates]
  exact h hn hΛ hM hα hα₁ hς hgap h₂ hA

end NLW
