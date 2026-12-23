module

public import NLW.Acoustic.SeedTaperAxial
public import NLW.Acoustic.SeedTaperCompose
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The inward velocity in the class of the slices

Section 3.4, (3.31), Proposition 3.9. The scaled inward velocity `(R^in - 1)/ε`, as a function of `x
= (κ - 1)/ε`, belongs to the class of the slices `|x| < 2`, on the whole sphere, for every pair of a
small `ε` and an odd exponent in the window. This assumes `L₀ > 0`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

/-- The derivative in the first variable of a function which does not depend on it. -/
theorem seedTaperDir_radial_eq_zero {K : Type*} {W : SeedTaperWindow K} {F : K → Lift → ℝ}
    (hr : SeedTaperReg W F) (h : ∀ k s (q : Lift), F k ((s, q.1.2), q.2) = F k q) {k : K}
    {q : Lift} (hq : q ∈ W.dom k) : seedTaperDir ((1, 0), 0) F k q = 0 := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (((s, q.1.2), q.2) : Lift)) ((1, 0), 0) q.1.1 :=
    ((hasDerivAt_id' q.1.1).prodMk (hasDerivAt_const _ _)).prodMk (hasDerivAt_const _ _)
  have h2 := (hr.differentiableAt hq).hasFDerivAt.comp_hasDerivAt q.1.1 h1
  have h3 : (F k ∘ fun s : ℝ ↦ (((s, q.1.2), q.2) : Lift)) = fun _ ↦ F k q :=
    funext fun s ↦ h k s q
  rw [h3] at h2
  exact h2.unique (hasDerivAt_const _ _)

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

/-- The deviation of the radial velocity from `1/κ`: `(κ R_b - 1)/ε²`. -/
@[expose] def radialDefect (k : H.family.ChartIndex) (q : Lift) : ℝ :=
  (k.1.eps ^ 2)⁻¹ * ((1 + k.1.eps * q.1.1) * H.radialVelocity k.1 (1 + k.1.eps * q.1.1) - 1)

/-- The function `1/κ`. -/
@[expose] def recip (k : H.family.ChartIndex) (q : Lift) : ℝ := (1 + k.1.eps * q.1.1)⁻¹

theorem recip_good : H.family.atlas.Good H.recip :=
  ((SeedTaperAtlas.Good.const _ 1).add ((SeedTaperAtlas.Good.eps H.family.atlas).mul
    H.family.atlas.good_radius)).inv (by norm_num : (0 : ℝ) < 1 / 2)
      fun _ _ hq ↦ (H.slab_mem hq).2.2

theorem radialDefect_good (hℓ : 0 < seedTaperEll N Λ aStar) :
    H.family.atlas.Good H.radialDefect := by
  choose C hC hb using H.exists_radialVelocity_jet_le hℓ
  let X : Lift →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
    (ContinuousLinearMap.fst ℝ (ℝ × (ℝ × ℝ)) (ℝ × ℝ))
  let g (u : H.Index) : ℝ → ℝ := fun κ ↦ κ * H.radialVelocity u κ - 1
  have hg (k : H.family.ChartIndex) (q : Lift) (hq : q ∈ H.family.atlas.dom k) :
      ContDiffAt ℝ ∞ (g k.1) ((k.1.eps • X) q + 1) := by
    have h1 : 0 < (k.1.eps • X) q + 1 := by
      have h2 := (H.slab_mem hq).2.2
      change 0 < k.1.eps * q.1.1 + 1
      linarith only [h2]
    exact (contDiffAt_id.mul ((H.contDiffOn_radialVelocity hℓ k.1).contDiffAt
      (Ioi_mem_nhds h1))).sub contDiffAt_const
  have hX : ‖X‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun q ↦ by
    rw [one_mul]
    exact (norm_fst_le q.1).trans (norm_fst_le q)
  have h := seedTaperClass_of_affine (W := H.family.atlas.toSeedTaperWindow)
    (fun k : H.family.ChartIndex ↦ k.1.eps • X) (fun k ↦ by
      rw [norm_smul, Real.norm_of_nonneg k.1.eps_pos.le]
      exact (mul_le_mul (H.scales k.1).eps_le_one hX (norm_nonneg _) zero_le_one).trans_eq
        (one_mul 1))
    (fun _ ↦ (1 : ℝ)) (f := fun k ↦ (k.1.eps ^ 2)⁻¹ • g k.1)
    (fun k q hq ↦ show ContDiffAt ℝ ∞ (fun y ↦ (k.1.eps ^ 2)⁻¹ • g k.1 y) _ from
      (hg k q hq).const_smul _) (B := C) hC (fun k q hq n ↦ by
      have he := k.1.eps_pos
      rw [iteratedFDeriv_const_smul_apply ((hg k q hq).of_le (by simp)), norm_smul,
        norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_of_nonneg (by positivity),
        inv_mul_le_iff₀ (by positivity), mul_comm]
      refine hb n k.1 _ ?_
      have h2 := H.slab_mem hq
      change k.1.eps * q.1.1 + 1 ∈ Icc (1 / 2 : ℝ) 2
      exact ⟨by linarith only [h2.2.2], by linarith only [h2.2.1]⟩)
    (fun _ _ _ _ _ ↦ rfl) fun _ _ _ _ _ ↦ rfl
  refine ⟨h.congr fun k q _ ↦ ?_, H.family.atlas.global_radial fun u x ↦
    (u.eps ^ 2)⁻¹ * ((1 + u.eps * x) * H.radialVelocity u (1 + u.eps * x) - 1)⟩
  change (k.1.eps ^ 2)⁻¹ * ((1 + k.1.eps * q.1.1) * H.radialVelocity k.1 (1 + k.1.eps * q.1.1) - 1) =
    (k.1.eps ^ 2)⁻¹ * ((k.1.eps * q.1.1 + 1) * H.radialVelocity k.1 (k.1.eps * q.1.1 + 1) - 1)
  rw [add_comm 1 (k.1.eps * q.1.1)]

/-- The scaled radial velocity. -/
theorem radialVelocity_eq {k : H.family.ChartIndex} {q : Lift} (hq : q ∈ H.family.atlas.dom k) :
    k.1.eps⁻¹ * (H.radialVelocity k.1 (1 + k.1.eps * q.1.1) - 1) =
      -(q.1.1 * H.recip k q) + k.1.eps * (H.radialDefect k q * H.recip k q) := by
  have he := k.1.eps_pos.ne'
  have hκ : 1 + k.1.eps * q.1.1 ≠ 0 := (lt_of_lt_of_le (by norm_num) (H.slab_mem hq).2.2).ne'
  unfold radialDefect recip
  field_simp
  ring

/-- The fast coefficients of positive order, divided by `ε`. -/
@[expose] def fastRest (u : H.Index) (k : Fin (H.packet u).count) (q : Lift) : ℝ :=
  ∑ m ∈ Finset.range (r + 2), u.eps ^ m * H.fastPart (m + 1) u k q

/-- The tapered first fast coefficient. -/
@[expose] def fastFirst (k : H.family.ChartIndex) (q : Lift) : ℝ :=
  H.family.taper k q * H.axialEval H.axialFirst k q

/-- The tapered fast coefficients of positive order, divided by `ε`. -/
@[expose] def fastNext (k : H.family.ChartIndex) (q : Lift) : ℝ :=
  H.family.taper k q * H.family.onPackets H.fastRest k q

/-- The sum of the radial derivatives of the slow coefficients. -/
@[expose] def slowRateSum (k : H.family.ChartIndex) (q : Lift) : ℝ :=
  H.slowRate 0 k q + ∑ m ∈ Finset.range r, k.1.eps ^ (m + 1) * H.slowRate (m + 1) k q

theorem fastFirst_good : H.family.atlas.Good H.fastFirst := by
  have h1 : SeedTaperClass H.family.atlas.toSeedTaperWindow (H.family.onPackets (H.fastPart 0)) :=
    H.axialFirst_class.eval.congr fun k q _ ↦ (H.axialEval_first k q).symm
  exact (H.family.patch_good H.family_wide h1).congr fun k q _ ↦
    congrArg (H.family.taper k q * ·) (H.axialEval_first k q)

theorem fastNext_good : H.family.atlas.Good H.fastNext := by
  have h1 : SeedTaperClass H.family.atlas.toSeedTaperWindow (H.family.onPackets H.fastRest) := by
    refine (SeedTaperClass.sum (Finset.range (r + 2)) (F := fun m ↦ H.family.onPackets
      fun u k q ↦ u.eps ^ (m + 1 - 1) * H.fastPart (m + 1) u k q) fun m hm ↦
        H.fastPart_class (by have := Finset.mem_range.mp hm; omega)).congr fun k q _ ↦ ?_
    obtain ⟨u, k | e⟩ := k
    · rfl
    · exact Finset.sum_const_zero.symm
  exact H.family.patch_good H.family_wide h1

private theorem rpow_split {u : H.Index} (m : ℕ) (X : ℝ) : u.eps ^ (m + 1) * X =
    u.eps ^ (1 / 2 : ℝ) * (u.eps ^ (((m + 1 : ℕ) : ℝ) - 1 / 2) * X) := by
  rw [← mul_assoc, ← Real.rpow_add u.eps_pos, add_sub_cancel, Real.rpow_natCast]

private theorem half_good : H.family.atlas.Good fun k _ ↦ k.1.eps ^ (1 / 2 : ℝ) :=
  ⟨seedTaperClass_const (C := 1) fun k ↦ by
    rw [abs_of_pos (Real.rpow_pos_of_pos k.1.eps_pos _)]
    exact Real.rpow_le_one k.1.eps_pos.le (H.scales k.1).eps_le_one (by norm_num),
      H.family.atlas.global_const fun u ↦ u.eps ^ (1 / 2 : ℝ)⟩

theorem slowRateSum_good : H.family.atlas.Good H.slowRateSum := by
  refine H.slowRate_zero_good.add (SeedTaperAtlas.Good.sum _ fun m hm ↦ ?_)
  refine (H.half_good.mul (H.slowRate_good (m := m + 1) (by omega)
    (Finset.mem_range.mp hm))).congr fun k q _ ↦ ?_
  exact H.rpow_split m _

theorem slowPart_reg {m : ℕ} (hm : m ≤ r) :
    SeedTaperReg H.family.atlas.toSeedTaperWindow (H.slowPart m) := by
  have key {c : H.family.ChartIndex → ℝ} (hc : ∀ k, c k ≠ 0)
      (h : SeedTaperReg H.family.atlas.toSeedTaperWindow fun k q ↦ c k * H.slowPart m k q) :
      SeedTaperReg H.family.atlas.toSeedTaperWindow (H.slowPart m) := by
    have h1 : SeedTaperReg H.family.atlas.toSeedTaperWindow
        fun (k : H.family.ChartIndex) (_ : Lift) ↦ (c k)⁻¹ :=
      ⟨fun _ ↦ contDiffOn_const, fun _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ rfl⟩
    exact (h1.mul h).congr fun k q _ ↦ (inv_mul_cancel_left₀ (hc k) _).symm
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · exact key (fun k ↦ (Real.rpow_pos_of_pos k.1.eps_pos _).ne') H.slowPart_zero_good.1.reg
  · exact key (fun k ↦ (Real.rpow_pos_of_pos k.1.eps_pos _).ne') (H.slowPart_good hm0 hm).1.reg

private theorem slowSum_hasFDerivAt {k : H.family.ChartIndex} {q : Lift}
    (hq : q ∈ H.family.atlas.dom k) : HasFDerivAt (H.slowSum k)
      (∑ m ∈ Finset.range (r + 1), k.1.eps ^ m • fderiv ℝ (H.slowPart m k) q) q :=
  HasFDerivAt.fun_sum fun _ hm ↦ (((H.slowPart_reg (Nat.lt_succ_iff.mp
    (Finset.mem_range.mp hm))).differentiableAt hq).hasFDerivAt.const_mul _)

/-- The derivative of the slow part in the scaled variable. -/
theorem dir_radial_slowSum {k : H.family.ChartIndex} {q : Lift} (hq : q ∈ H.family.atlas.dom k) :
    seedTaperDir ((1, 0), 0) H.slowSum k q = k.1.eps * H.slowRateSum k q := by
  change fderiv ℝ (H.slowSum k) q ((1, 0), 0) = _
  rw [(H.slowSum_hasFDerivAt hq).fderiv, _root_.sum_apply]
  have h1 (m : ℕ) : (k.1.eps ^ m • fderiv ℝ (H.slowPart m k) q) ((1, 0), 0) =
      k.1.eps * (k.1.eps ^ m * H.slowRate m k q) := by
    change k.1.eps ^ m * seedTaperDir ((1, 0), 0) (H.slowPart m) k q = _
    rw [H.dir_radial_slowPart m hq]
    ring
  simp only [h1]
  rw [← Finset.mul_sum, Finset.sum_range_succ', slowRateSum, pow_zero, one_mul, add_comm]

/-- The splitting of the correction by orders. -/
theorem correction_eq (k : H.family.ChartIndex) (q : Lift) :
    H.correction k q = H.slowSum k q + (H.fastFirst k q + k.1.eps * H.fastNext k q) := by
  unfold correction fastFirst fastNext
  refine congrArg (H.slowSum k q + ·) ?_
  rw [H.axialEval_first]
  have h1 : H.family.onPackets H.fastSum k q = H.family.onPackets (H.fastPart 0) k q +
      k.1.eps * H.family.onPackets H.fastRest k q := by
    obtain ⟨u, k | e⟩ := k
    · change H.fastSum u k q = H.fastPart 0 u k q + u.eps * H.fastRest u k q
      unfold fastSum fastRest
      rw [Finset.sum_range_succ', pow_zero, one_mul, add_comm, Finset.mul_sum]
      refine congrArg (H.fastPart 0 u k q + ·) (Finset.sum_congr rfl fun m _ ↦ ?_)
      rw [pow_succ]
      ring
    · change (0 : ℝ) = 0 + _ * 0
      ring
  rw [h1]
  ring

theorem correction_differentiableAt {k : H.family.ChartIndex} {q : Lift}
    (hq : q ∈ H.family.atlas.dom k) : DifferentiableAt ℝ (H.correction k) q := by
  have h1 : H.correction k = fun q ↦ H.slowSum k q +
      (H.fastFirst k q + k.1.eps * H.fastNext k q) := funext (H.correction_eq k)
  rw [h1]
  exact (H.slowSum_hasFDerivAt hq).differentiableAt.add
    ((H.fastFirst_good.1.reg.differentiableAt hq).add
      ((H.fastNext_good.1.reg.differentiableAt hq).const_mul _))

theorem dir_radial_correction {k : H.family.ChartIndex} {q : Lift}
    (hq : q ∈ H.family.atlas.dom k) : seedTaperDir ((1, 0), 0) H.correction k q =
      k.1.eps * H.slowRateSum k q + (seedTaperDir ((1, 0), 0) H.fastFirst k q +
        k.1.eps * seedTaperDir ((1, 0), 0) H.fastNext k q) := by
  have h1 : H.correction k = fun q ↦ H.slowSum k q +
      (H.fastFirst k q + k.1.eps * H.fastNext k q) := funext (H.correction_eq k)
  have h2 := (H.fastFirst_good.1.reg.differentiableAt hq).hasFDerivAt
  have h3 := (H.fastNext_good.1.reg.differentiableAt hq).hasFDerivAt.const_mul k.1.eps
  have h4 := (H.slowSum_hasFDerivAt hq).differentiableAt.hasFDerivAt.add (h2.add h3)
  have h5 : fderiv ℝ (H.correction k) q = fderiv ℝ (H.slowSum k) q +
      (fderiv ℝ (H.fastFirst k) q + k.1.eps • fderiv ℝ (H.fastNext k) q) := by
    rw [h1]
    exact h4.fderiv
  rw [← H.dir_radial_slowSum hq]
  exact DFunLike.congr_fun h5 ((1, 0), 0)

/-- The scaled inward velocity `(R^in - 1)/ε`. -/
@[expose] def wave (k : H.family.ChartIndex) (q : Lift) : ℝ :=
  k.1.eps⁻¹ * (H.radialVelocity k.1 (1 + k.1.eps * q.1.1) - 1) +
    2 * seedTaperDir ((1, 0), 0) H.correction k q

/-- The scaled inward velocity by orders of `ε`. -/
theorem wave_eq {k : H.family.ChartIndex} {q : Lift} (hq : q ∈ H.family.atlas.dom k) :
    H.wave k q = -(q.1.1 * H.recip k q) + 2 * seedTaperDir ((1, 0), 0) H.fastFirst k q +
      k.1.eps * (H.radialDefect k q * H.recip k q +
        2 * (H.slowRateSum k q + seedTaperDir ((1, 0), 0) H.fastNext k q)) := by
  rw [wave, H.radialVelocity_eq hq, H.dir_radial_correction hq]
  ring

/-- Proposition `incident`: the scaled inward velocity belongs to the class of the
slices `|x| < 2`, on the whole sphere. -/
theorem wave_good (hℓ : 0 < seedTaperEll N Λ aStar) : H.family.atlas.Good H.wave := by
  have hc := SeedTaperAtlas.Good.const H.family.atlas
  have h1 := (H.family.atlas.good_radius.mul H.recip_good).neg.add
    ((hc 2).mul H.fastFirst_good.dirR)
  have h2 := ((H.radialDefect_good hℓ).mul H.recip_good).add
    ((hc 2).mul (H.slowRateSum_good.add H.fastNext_good.dirR))
  exact (h1.add ((SeedTaperAtlas.Good.eps H.family.atlas).mul h2)).congr fun _ _ hq ↦ H.wave_eq hq

/-- The null velocity of the inward potential is `1 + ε wave`. -/
theorem velocity_wave (hℓ : 0 < seedTaperEll N Λ aStar) {k : H.family.ChartIndex} {q : Lift}
    (hq : q ∈ H.family.atlas.dom k) :
    2 * fderiv ℝ (H.potential k) ((1 + k.1.eps * q.1.1, q.1.2), q.2) ((1, 0), 0) =
      1 + k.1.eps * H.wave k q := by
  have he := k.1.eps_pos.ne'
  rw [H.velocity_eq hℓ hq (H.correction_differentiableAt hq), wave, mul_add,
    mul_inv_cancel_left₀ he]
  ring

end SeedTaperHistory

end NLW
