module

public import NLW.Angular.CellKernel
public import NLW.Angular.PhysicalEnvelope
public import NLW.Angular.ZonalOperator

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Low-mode cancellation for balanced angular cells -/

public section

open MeasureTheory
open scoped ContDiff

namespace NLW

/-- For a normalized spectral scale at most one half, an integer cutoff can be
chosen between twice and three times the inverse scale. -/
theorem exists_zonal_low_mode_cutoff {h : ℝ} (hh : 0 < h) (hh₂ : h ≤ 1 / 2) :
    ∃ L : ℕ, 1 ≤ L ∧ 2 ≤ (L : ℝ) * h ∧ (L : ℝ) * h ≤ 3 := by
  let L := ⌈2 / h⌉₊
  have hLlo : 2 ≤ (L : ℝ) * h := (div_le_iff₀ hh).mp (Nat.le_ceil _)
  have hLhi : (L : ℝ) * h ≤ 3 := by
    have hceil : (L : ℝ) < 2 / h + 1 := Nat.ceil_lt_add_one (div_nonneg zero_le_two hh.le)
    calc
      _ ≤ (2 / h + 1) * h := mul_le_mul_of_nonneg_right hceil.le hh.le
      _ = 2 + h := by rw [add_mul, div_mul_cancel₀ _ hh.ne', one_mul]
      _ ≤ _ := by linarith only [hh₂]
  have hL : 1 ≤ L := by
    by_contra! hn
    have hL₀ : L = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp hn)
    norm_num [hL₀] at hLlo
  exact ⟨L, hL, hLlo, hLhi⟩

/-- The cutoff exists at the physical choice of spectral scale. -/
theorem exists_physical_zonal_low_mode_cutoff {D₁ J : ℝ} (hD₁ : 0 < D₁) (hJ : D₁ ≤ J) :
    ∃ L : ℕ, 1 ≤ L ∧ 2 ≤ (L : ℝ) * (D₁ / (2 * J)) ∧
      (L : ℝ) * (D₁ / (2 * J)) ≤ 3 := by
  have hden : 0 < 2 * J := mul_pos zero_lt_two (hD₁.trans_le hJ)
  apply exists_zonal_low_mode_cutoff (div_pos hD₁ hden)
  apply (div_le_iff₀ hden).mpr
  linarith only [hJ]

/-- Sampling a compact spectral symbol at scale `D₁ / (2 * J)` gives the
gain `D / D₁` on data balanced on each cell of the packet geometry. -/
theorem abs_zonalApply_low_mode_le {D D₁ J r : ℝ} (hD : 0 < D)
    (hD₁ : 120 * D ≤ D₁) (hJ : D₁ ≤ J)
    {n : ℕ} (hn : 0 < n) {p : Fin n → UnitSphere} {S : Fin n → Finset UnitSphere}
    (hgeom : AngularPacketGeometry (D / J) r p S)
    {m : ℝ → ℝ} (hm : ContDiff ℝ 4 m) (hzero : ∀ x ≥ 2, m x = 0) {B : ℝ}
    (hB : ∀ x ≥ 0, |m x| ≤ B ∧ |deriv (deriv m) x| ≤ B ∧
      |deriv (deriv (deriv m)) x| ≤ B ∧ |deriv (deriv (deriv (deriv m))) x| ≤ B)
    {L : ℕ} (hLlo : 2 ≤ (L : ℝ) * (D₁ / (2 * J))) (hLhi : (L : ℝ) * (D₁ / (2 * J)) ≤ 3)
    {g : UnitSphere → ℝ} (hg : Continuous g) {M : ℝ} (hM : ∀ z, |g z| ≤ M)
    (hmean : ∀ i, (∫ z in angularCell p i, g z ∂sphereProb) = 0) (y : UnitSphere) :
    |zonalApply L (fun j => m (zonalEigen (D₁ / (2 * J)) j)) g y| ≤
      29393280000000 * B * M * (D / D₁) := by
  let h := D₁ / (2 * J)
  let R := 20 * (D / J)
  let C := 252 * (243000000 * B)
  let a := fun j => m (zonalEigen h j)
  have hD₁pos : 0 < D₁ := (mul_pos (by norm_num : (0 : ℝ) < 120) hD).trans_le hD₁
  have hJpos : 0 < J := hD₁pos.trans_le hJ
  have hh : 0 < h := div_pos hD₁pos (mul_pos zero_lt_two hJpos)
  have hh₂ : h ≤ 1 / 2 := by
    apply (div_le_iff₀ (mul_pos zero_lt_two hJpos)).mpr
    simpa only [← mul_assoc, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_mul] using hJ
  have hL : 1 ≤ L := by
    by_contra! hNot
    have hL₀ : L = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp hNot)
    norm_num [hL₀] at hLlo
  have hR : 0 ≤ R := mul_nonneg (by norm_num) (div_nonneg hD.le hJpos.le)
  have hLR : (L : ℝ) * R ≤ 120 * D / D₁ := by
    calc
      _ = ((L : ℝ) * h) * (40 * D / D₁) := by
        dsimp only [R, h]
        field_simp [hJpos.ne', hD₁pos.ne']
        ring
      _ ≤ 3 * (40 * D / D₁) := mul_le_mul_of_nonneg_right hLhi
        (div_nonneg (mul_nonneg (by norm_num) hD.le) hD₁pos.le)
      _ = _ := by ring
  have hLR₁ : (L : ℝ) * R ≤ 1 := hLR.trans (div_le_one_of_le₀ hD₁ hD₁pos.le)
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0 le_rfl).1
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM y)
  have hpoly : ContDiff ℝ 1 (zonalSum L a) :=
    ContDiff.sum fun j _ => contDiff_const.mul ((contDiff_legendre j).of_le (by simp))
  have hd (x : ℝ) (hx : |x| ≤ 1) :
      Real.sqrt (1 - x ^ 2) * |deriv (zonalSum L a) x| ≤
        C * (L : ℝ) ^ 3 / (1 + (L : ℝ) ^ 2 * (1 - x)) ^ 2 :=
    (compact_zonal_symbol_kernel_bounds hm hzero hB hh hh₂ hLlo hLhi hx).2.trans_eq (by
      dsimp only [C]
      ring)
  have hcell (i : Fin n) (z : UnitSphere) (hz : z ∈ angularCell p i) : dist z (p i) ≤ R :=
    (Metric.mem_ball.mp (hgeom.cell_subset_ball i hz)).le
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hLreal : 1 ≤ (L : ℝ) := by exact_mod_cast hL
  have h := abs_integral_zonal_mul_le_of_cell_mean_zero hLreal hR hLR₁ hpoly hd
    hg hM hcell hmean y
  change |zonalApply L a g y| ≤ _
  calc
    _ ≤ 4 * (L : ℝ) * R * C * M := h
    _ = (4 * C * M) * ((L : ℝ) * R) := by ring
    _ ≤ (4 * C * M) * (120 * D / D₁) := mul_le_mul_of_nonneg_left hLR
      (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by norm_num)
        (mul_nonneg (by norm_num) hB₀))) hM₀)
    _ = _ := by dsimp only [C]; ring

/-- The bound applies to a physical envelope correction by pulling its
cell integrals back along the dilation. -/
theorem abs_zonalApply_low_mode_physical_le {D D₁ J r : ℝ} (hD : 0 < D)
    (hD₁ : 120 * D ≤ D₁) (hJ : D₁ ≤ J) (hJpos : 0 < J)
    {n : ℕ} (hn : 0 < n) {p : Fin n → UnitSphere} {S : Fin n → Finset UnitSphere}
    (hgeom : AngularPacketGeometry (D / J) r p S)
    {m : ℝ → ℝ} (hm : ContDiff ℝ 4 m) (hzero : ∀ x ≥ 2, m x = 0) {B : ℝ}
    (hB : ∀ x ≥ 0, |m x| ≤ B ∧ |deriv (deriv m) x| ≤ B ∧
      |deriv (deriv (deriv m)) x| ≤ B ∧ |deriv (deriv (deriv (deriv m))) x| ≤ B)
    {L : ℕ} (hLlo : 2 ≤ (L : ℝ) * (D₁ / (2 * J))) (hLhi : (L : ℝ) * (D₁ / (2 * J)) ≤ 3)
    {F : Space → ℝ} (hF : Continuous F) {M : ℝ} (hM : ∀ z : PhysicalSphere J, |F (z : Space)| ≤ M)
    (hmean : ∀ i, (∫ z : PhysicalSphere J in angularCell (fun j => sphereDilation hJpos (p j)) i,
      F (z : Space) ∂physicalSphereProb hJpos) = 0) (y : UnitSphere) :
    |zonalApply L (fun j => m (zonalEigen (D₁ / (2 * J)) j))
      (fun z => F (sphereDilation hJpos z : Space)) y| ≤ 29393280000000 * B * M * (D / D₁) := by
  let g := fun z : UnitSphere => F (J • (z : Space))
  have hg : Continuous g := hF.comp ((continuous_const_smul J).comp continuous_subtypeVal)
  have hintegral i : (∫ z in angularCell p i, g z ∂sphereProb) = 0 :=
    (setIntegral_physicalSphereProb_angularCell hJpos p i hF).symm.trans (hmean i)
  exact abs_zonalApply_low_mode_le hD hD₁ hJ hn hgeom hm hzero hB hLlo hLhi hg
    (fun z => hM (sphereDilation hJpos z)) hintegral y

end NLW
