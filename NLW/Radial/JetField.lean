module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Topology.Order.Compact

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A smooth field for radial derivative estimates -/

public section

open Set
open scoped ContDiff

namespace NLW

/-- The radial speed in the variables used to control higher derivatives. -/
@[expose] noncomputable def radialJetSpeed (t b z : ℝ) : ℝ :=
  let y := 1 + t * z
  let u := b * t * y
  let f := (3 - 2 * u) / (2 - u)
  (-2 : ℝ) * y + 2 * (2 * (1 - u) / (1 - b * t ^ 2) + b * y * f) / (z / y + b * f)

/-- The autonomous differential field for the three rescaled variables. -/
@[expose] noncomputable def radialJetField (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let t := p.1
  let b := p.2.1
  let z := p.2.2
  (-2 * t ^ 2, 2 * t * b, radialJetSpeed t b z + 2 * t * z)

/-- The domain where every denominator is nonzero. The last condition clears
the factors `y` and `2 - u` from the outermost denominator. -/
@[expose] def radialJetDomain : Set (ℝ × ℝ × ℝ) :=
  {p | let t := p.1
       let b := p.2.1
       let z := p.2.2
       let y := 1 + t * z
       let u := b * t * y
       (y ≠ 0 ∧ 2 - u ≠ 0) ∧ (1 - b * t ^ 2 ≠ 0 ∧ z * (2 - u) + b * y * (3 - 2 * u) ≠ 0)}

/-- The closed box containing the radial variables in the large-radius estimates. -/
@[expose] noncomputable def radialJetBox : Set (ℝ × ℝ × ℝ) :=
  Icc (0, 0, 1) (1 / 16, 1, 3)

theorem isOpen_radialJetDomain : IsOpen radialJetDomain := by
  unfold radialJetDomain
  exact (isOpen_ne_fun (by fun_prop) continuous_const).inter
    (isOpen_ne_fun (by fun_prop) continuous_const) |>.inter
    ((isOpen_ne_fun (by fun_prop) continuous_const).inter
      (isOpen_ne_fun (by fun_prop) continuous_const))

theorem isCompact_radialJetBox : IsCompact radialJetBox := by
  unfold radialJetBox
  rw [Icc_prod_eq, Icc_prod_eq]
  exact isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

theorem radialJetBox_subset_domain : radialJetBox ⊆ radialJetDomain := by
  rintro ⟨t, b, z⟩ ⟨⟨ht, hb, hz⟩, ⟨ht', hb', hz'⟩⟩
  change t ≤ 1 / 16 at ht'
  let y := 1 + t * z
  let u := b * t * y
  have hy : 0 < y := by
    dsimp [y]
    linarith [mul_nonneg ht (show 0 ≤ z by linarith)]
  have hy' : y ≤ 2 := by
    dsimp [y]
    have h := mul_le_mul ht' hz' (show 0 ≤ z by linarith) (show (0 : ℝ) ≤ 1 / 16 by norm_num)
    linarith
  have hbt : b * t ≤ 1 / 16 := by
    simpa only [one_mul] using mul_le_mul hb' ht' ht zero_le_one
  have ht2 : t ^ 2 ≤ 1 / 16 := by
    have h := mul_le_mul ht' ht' ht (show (0 : ℝ) ≤ 1 / 16 by norm_num)
    nlinarith
  have hbtt : b * t ^ 2 ≤ 1 / 16 := by
    simpa only [one_mul] using mul_le_mul hb' ht2 (sq_nonneg t) zero_le_one
  have hu : u ≤ 1 / 8 := by
    have h := mul_le_mul hbt hy' hy.le (show (0 : ℝ) ≤ 1 / 16 by norm_num)
    linarith
  have hu2 : 0 < 2 - u := by linarith
  have hu3 : 0 ≤ 3 - 2 * u := by linarith
  have hden : 0 < z * (2 - u) + b * y * (3 - 2 * u) :=
    add_pos_of_pos_of_nonneg (mul_pos (show 0 < z by linarith) hu2)
      (mul_nonneg (mul_nonneg hb hy.le) hu3)
  exact ⟨⟨hy.ne', hu2.ne'⟩, ⟨(show 0 < 1 - b * t ^ 2 by linarith).ne', hden.ne'⟩⟩

theorem contDiffOn_radialJetField : ContDiffOn ℝ ∞ radialJetField radialJetDomain := by
  let t := fun p : ℝ × ℝ × ℝ => p.1
  let b := fun p : ℝ × ℝ × ℝ => p.2.1
  let z := fun p : ℝ × ℝ × ℝ => p.2.2
  let y := fun p => 1 + t p * z p
  let u := fun p => b p * t p * y p
  let f := fun p => (3 - 2 * u p) / (2 - u p)
  let D := fun p => z p / y p + b p * f p
  have hnz {p : ℝ × ℝ × ℝ} (hp : p ∈ radialJetDomain) :
      (y p ≠ 0 ∧ 2 - u p ≠ 0) ∧ (1 - b p * t p ^ 2 ≠ 0 ∧
        z p * (2 - u p) + b p * y p * (3 - 2 * u p) ≠ 0) := hp
  have hD {p : ℝ × ℝ × ℝ} (hp : p ∈ radialJetDomain) : D p ≠ 0 := by
    have hn := hnz hp
    intro h
    have heq : (z p / y p + b p * ((3 - 2 * u p) / (2 - u p))) *
        (y p * (2 - u p)) = z p * (2 - u p) + b p * y p * (3 - 2 * u p) := by
      field_simp [hn.1.1, hn.1.2]
    change z p / y p + b p * ((3 - 2 * u p) / (2 - u p)) = 0 at h
    exact hn.2.2 (by simpa only [h, zero_mul] using heq.symm)
  have hf : ContDiffOn ℝ ∞ f radialJetDomain :=
    ContDiffOn.div (by fun_prop) (by fun_prop) (fun _ hp => (hnz hp).1.2)
  have hDs : ContDiffOn ℝ ∞ D radialJetDomain :=
    (ContDiffOn.div (by fun_prop) (by fun_prop) (fun _ hp => (hnz hp).1.1)).add
      ((show ContDiffOn ℝ ∞ b radialJetDomain by fun_prop).mul hf)
  have hq : ContDiffOn ℝ ∞ (fun p => 2 * (1 - u p) / (1 - b p * t p ^ 2)) radialJetDomain :=
    ContDiffOn.div (by fun_prop) (by fun_prop) (fun _ hp => (hnz hp).2.1)
  have hN : ContDiffOn ℝ ∞ (fun p => 2 * (2 * (1 - u p) / (1 - b p * t p ^ 2) + b p * y p * f p))
      radialJetDomain :=
    contDiffOn_const.mul (hq.add ((show ContDiffOn ℝ ∞ (fun p => b p * y p) radialJetDomain
      by fun_prop).mul hf))
  have hs : ContDiffOn ℝ ∞ (fun p => radialJetSpeed (t p) (b p) (z p)) radialJetDomain :=
    (show ContDiffOn ℝ ∞ (fun p => -2 * y p) radialJetDomain by fun_prop).add
      (hN.div hDs (fun _ hp => hD hp))
  exact (show ContDiffOn ℝ ∞ (fun p => -2 * (t p) ^ 2) radialJetDomain by fun_prop).prodMk
    ((show ContDiffOn ℝ ∞ (fun p => 2 * t p * b p) radialJetDomain by fun_prop).prodMk
      (hs.add (by fun_prop)))

end NLW
