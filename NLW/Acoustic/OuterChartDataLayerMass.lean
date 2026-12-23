module

public import NLW.Acoustic.OuterChartDataMetric
public import NLW.Acoustic.SeedTaperLeft
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The time coefficient of the transition approximation in the flat charts

Section 4.1, (4.9), and Proposition 4.3(iii). With the flat angular derivatives of a chart in the
place of the scaled rotations, the time coefficient of the transition approximation on the moving
graphs is `ε² (Γ + R̂₀) + O(ε³)` up to the metric term of the chart, with `R̂₀` of (4.11).
-/

public section

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace NLW

local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

variable {ι K : Type*} {A : SeedTaperAtlas ι K}

private theorem flatDir_eq (e s : ℝ) (v : Fin 2) : outerChartFlatDir e s v =
    e • (((0, if v = 0 then (1, 0) else (0, 1)), 0) : Lift) +
      s • ((0, if v = 0 then (1, 0) else (0, 1)) : Lift) := by
  fin_cases v <;> ext <;> simp [outerChartFlatDir]

/-- The flat derivatives preserve the class of the layer. -/
theorem SeedTaperAtlas.outerChartFlat_class {F : K → Lift → ℝ}
    (hF : SeedTaperClass A.toSeedTaperWindow F) (v : Fin 2) :
    SeedTaperClass A.toSeedTaperWindow (A.outerChartFlat v F) := by
  let y : Lift := ((0, if v = 0 then (1, 0) else (0, 1)), 0)
  let θ : Lift := (0, if v = 0 then (1, 0) else (0, 1))
  refine (((hF.dir y).const_mul A.abs_eps_le).add ((hF.dir θ).const_mul
    (c := fun _ ↦ A.shear) (C := |A.shear|) fun _ ↦ le_rfl)).congr fun k q _ ↦ ?_
  change fderiv ℝ (F k) q (outerChartFlatDir (A.eps (A.base k)) A.shear v) = _
  rw [flatDir_eq, map_add, map_smul, map_smul]
  rfl

namespace SeedTaperGraph

variable {C : SeedTaperCoeff A} (g : SeedTaperGraph C)

/-- The velocity `1 + ε velocity - ε² R̂₀ (1 + ε w)` of the transition approximation on the graphs.
-/
@[expose] def outerChartVel (_ : SeedTaperGraph C) (w : K → Lift → ℝ) (k : K) (q : Lift) : ℝ :=
  1 + A.eps (A.base k) * C.velocity k q - A.eps (A.base k) ^ 2 * (C.root k q * A.one w k q)

/-- The part of the tilt of the graphs without the velocity, with flat derivatives. -/
@[expose] def outerChartTilt (k : K) (q : Lift) : ℝ :=
  1 + A.eps (A.base k) ^ 2 * g.rise k q -
    A.eps (A.base k) * seedTaperDir (seedTaperTimeDir A.time) g.rise k q +
      A.eps (A.base k) ^ 2 / 4 * (A.outerChartFlat 0 g.rise k q ^ 2 +
        A.outerChartFlat 1 g.rise k q ^ 2)

/-- The metric term in the tilt of the graphs. -/
@[expose] def outerChartTiltRest (k : K) (q : Lift) : ℝ :=
  (A.radius (A.base k) ^ 2)⁻¹ *
    (q.1.2.1 * A.outerChartFlat 0 g.rise k q + q.1.2.2 * A.outerChartFlat 1 g.rise k q) ^ 2

theorem outerChartVel_good {w : K → Lift → ℝ} (hw : A.Good w) : A.Good (g.outerChartVel w) :=
  ((SeedTaperAtlas.Good.const A 1).add ((SeedTaperAtlas.Good.eps A).mul C.velocity_good)).sub
    ((SeedTaperAtlas.Good.eps_pow A 2).mul (C.root_good.mul hw.one))

private theorem tiltRest_eq {k : K} {q : Lift} (hq : q ∈ A.dom k) : g.outerChartTiltRest k q =
    A.outerChartFlat 0 g.rise k q ^ 2 + A.outerChartFlat 1 g.rise k q ^ 2 -
      1 / 2 * ∑ a, C.transport a k q ^ 2 := by
  have h₁ := A.half_sum_rot_sq_eq_flat g.rise (k := k) (p := q) hq.1.2
  have h₂ : ∑ a, C.transport a k q ^ 2 = ∑ a, A.rot a g.rise k q ^ 2 :=
    Finset.sum_congr rfl fun a _ ↦ by rw [g.transport_eq a k q hq]
  rw [h₂, h₁]
  unfold outerChartTiltRest
  ring

theorem outerChartTiltRest_class :
    SeedTaperClass A.toSeedTaperWindow g.outerChartTiltRest := by
  have h (v : Fin 2) := SeedTaperAtlas.outerChartFlat_class g.rise_good.1 v
  have hc (c : ℝ) : SeedTaperClass A.toSeedTaperWindow fun (_ : K) (_ : Lift) ↦ c :=
    (SeedTaperAtlas.Good.const A c).1
  refine ((((h 0).mul (h 0)).add ((h 1).mul (h 1))).sub ((hc (1 / 2)).mul
    (SeedTaperClass.sum Finset.univ (F := fun a k q ↦ C.transport a k q * C.transport a k q)
      fun a _ ↦ (C.transport_good a).1.mul (C.transport_good a).1))).congr fun k q hq ↦ ?_
  dsimp only
  rw [g.tiltRest_eq hq]
  simp only [sq]

/-- (4.9) with the flat derivatives. -/
private theorem tilt_flat_eq {k : K} {q : Lift} (hq : q ∈ A.dom k) :
    g.outerChartTilt k q = (1 + A.eps (A.base k) * C.velocity k q)⁻¹ - A.eps (A.base k) ^ 2 *
      (C.gap k q + A.eps (A.base k) * C.tilt k q - 1 / 4 * g.outerChartTiltRest k q) := by
  have h₁ := g.tilt_eq k q hq
  rw [one_div] at h₁
  rw [g.tiltRest_eq hq]
  unfold outerChartTilt
  linear_combination h₁

variable (hv : ∀ k, ∀ q ∈ A.dom k, 1 / 2 ≤ 1 + A.eps (A.base k) * C.velocity k q)
  {w : K → Lift → ℝ} (hw : A.Good w)
include hv hw

/-- The velocity of the transition approximation is at least `1 / 4` for small `ε`. -/
theorem exists_outerChartVel_ge : ∃ t > (0 : ℝ), ∀ k, A.eps (A.base k) ≤ t → ∀ q ∈ A.dom k,
    1 / 4 ≤ g.outerChartVel w k q := by
  obtain ⟨C₀, hC₀, hbound⟩ := hw.one.1.exists_root_mul_le C.gap_prop
  refine ⟨1 / (4 * C₀ + 4), by positivity, fun k hk q hq ↦ ?_⟩
  have he := A.eps_pos (A.base k)
  have h₁ : A.eps (A.base k) ^ 2 ≤ 1 / (4 * C₀ + 4) := by
    rw [sq]
    exact (mul_le_of_le_one_right he.le (A.eps_le_one _)).trans hk
  have h₂ : A.eps (A.base k) ^ 2 * (C.root k q * A.one w k q) ≤ 1 / (4 * C₀ + 4) * C₀ :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)).trans
      (mul_le_mul h₁ (hbound k q hq) (abs_nonneg _) (by positivity))
  have h₃ : 1 / (4 * C₀ + 4) * C₀ ≤ 1 / 4 := by
    rw [one_div_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hC₀]
  unfold outerChartVel
  linarith only [h₂, h₃, hv k q hq]

omit hv in
/-- The reciprocal of the velocity of the transition approximation for small `ε`. -/
theorem exists_outerChartVel_inv {t : ℝ}
    (ht : ∀ k, A.eps (A.base k) ≤ t → ∀ q ∈ A.dom k, 1 / 4 ≤ g.outerChartVel w k q) :
    ∃ U, A.Good U ∧ ∀ k, A.eps (A.base k) ≤ t → ∀ q, U k q = (g.outerChartVel w k q)⁻¹ := by
  classical
  have h₁ := (g.outerChartVel_good hw).ite (SeedTaperAtlas.Good.const A 1) fun i ↦ A.eps i ≤ t
  refine ⟨_, h₁.inv (c := 1 / 4) (by norm_num) fun k q hq ↦ ?_, fun k hk q ↦ ?_⟩
  · split_ifs with hk
    · exact ht k hk q hq
    · norm_num
  · rw [ite_eq_left hk]

/-- The combination `1 - R E` of the velocity `R` and the tilt `E` of the graphs is `ε²` times
a function of the class. -/
theorem exists_outerChartMass : ∃ M, SeedTaperClass A.toSeedTaperWindow M ∧
    ∀ k, ∀ q ∈ A.dom k, 1 - g.outerChartVel w k q * g.outerChartTilt k q =
      A.eps (A.base k) ^ 2 * M k q := by
  have hV : A.Good fun k q ↦ 1 + A.eps (A.base k) * C.velocity k q :=
    (SeedTaperAtlas.Good.const A 1).add ((SeedTaperAtlas.Good.eps A).mul C.velocity_good)
  have hVi := hV.inv (by norm_num) hv
  have hc := (SeedTaperAtlas.Good.const A (1 / 4)).1
  refine ⟨_, ((C.root_good.mul hw.one).mul hVi).1.add ((g.outerChartVel_good hw).1.mul
    ((C.gap_good.add ((SeedTaperAtlas.Good.eps A).mul C.tilt_good)).1.sub
      (hc.mul g.outerChartTiltRest_class))), fun k q hq ↦ ?_⟩
  have h₁ : 1 + A.eps (A.base k) * C.velocity k q ≠ 0 :=
    ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hv k q hq)).ne'
  rw [g.tilt_flat_eq hq]
  unfold outerChartVel
  field_simp
  ring

/-- The normalized time coefficient of the transition approximation is `Γ + R̂₀ + O(ε)`, up to the
metric term. -/
theorem exists_outerChartDensity_eq {t : ℝ}
    (ht : ∀ k, A.eps (A.base k) ≤ t → ∀ q ∈ A.dom k, 1 / 4 ≤ g.outerChartVel w k q) :
    ∃ D, SeedTaperClass A.toSeedTaperWindow D ∧ ∀ k, A.eps (A.base k) ≤ t → ∀ q ∈ A.dom k,
      ((g.outerChartVel w k q)⁻¹ - g.outerChartTilt k q) / A.eps (A.base k) ^ 2 -
        (C.gap k q + C.root k q) =
          A.eps (A.base k) * D k q - 1 / 4 * g.outerChartTiltRest k q := by
  obtain ⟨U, hU, hUe⟩ := g.exists_outerChartVel_inv hw ht
  have hc := SeedTaperAtlas.Good.const A
  have he := SeedTaperAtlas.Good.eps A
  have hV : A.Good fun k q ↦ 1 + A.eps (A.base k) * C.velocity k q :=
    (hc 1).add (he.mul C.velocity_good)
  have hVi := hV.inv (by norm_num) hv
  have hρ := hU.mul hVi
  refine ⟨_, (((C.root_good.mul hw).mul hρ).add ((((C.root_good.mul
    (((hc (-2)).mul C.velocity_good).sub (he.mul (C.velocity_good.mul C.velocity_good)))).add
      (C.root_good.mul (he.mul ((C.root_good.mul hw.one).mul hV)))).mul hρ).add
        C.tilt_good)).1, fun k hk q hq ↦ ?_⟩
  have h₁ : 1 + A.eps (A.base k) * C.velocity k q ≠ 0 :=
    ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hv k q hq)).ne'
  have h₂ : g.outerChartVel w k q ≠ 0 :=
    ((by norm_num : (0 : ℝ) < 1 / 4).trans_le (ht k hk q hq)).ne'
  have h₃ := (A.eps_pos (A.base k)).ne'
  rw [g.tilt_flat_eq hq, hUe k hk q]
  have h₄ : (g.outerChartVel w k q)⁻¹ - (1 + A.eps (A.base k) * C.velocity k q)⁻¹ =
      A.eps (A.base k) ^ 2 * (C.root k q * A.one w k q) *
        ((g.outerChartVel w k q)⁻¹ * (1 + A.eps (A.base k) * C.velocity k q)⁻¹) := by
    have h₅ : A.eps (A.base k) ^ 2 * (C.root k q * A.one w k q) =
        1 + A.eps (A.base k) * C.velocity k q - g.outerChartVel w k q := by
      unfold outerChartVel
      ring
    rw [h₅]
    field_simp
  have h₅ : (1 : ℝ) = (g.outerChartVel w k q * (1 + A.eps (A.base k) * C.velocity k q)) *
      ((g.outerChartVel w k q)⁻¹ * (1 + A.eps (A.base k) * C.velocity k q)⁻¹) := by
    field_simp
  have h₆ (x : ℝ) : ((g.outerChartVel w k q)⁻¹ - ((1 + A.eps (A.base k) * C.velocity k q)⁻¹ -
      A.eps (A.base k) ^ 2 * x)) / A.eps (A.base k) ^ 2 = C.root k q * A.one w k q *
        ((g.outerChartVel w k q)⁻¹ * (1 + A.eps (A.base k) * C.velocity k q)⁻¹) + x := by
    rw [div_eq_iff (pow_ne_zero 2 h₃)]
    linear_combination h₄
  rw [h₆]
  generalize (g.outerChartVel w k q)⁻¹ * (1 + A.eps (A.base k) * C.velocity k q)⁻¹ = ρ at h₅ ⊢
  unfold outerChartVel at h₅
  unfold SeedTaperAtlas.one at h₅ ⊢
  linear_combination -C.root k q * h₅

end SeedTaperGraph

end NLW
