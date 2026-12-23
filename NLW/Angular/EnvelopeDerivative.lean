module

public import NLW.Angular.Envelope
public import NLW.Angular.PacketDerivative
public import NLW.Angular.PacketFamily
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Uniform ambient derivative bounds for the angular envelope and correction -/

public section

open Set
open scoped BigOperators ContDiff

namespace NLW

variable {D r : ℝ} {n M : ℕ} {p : Fin n → UnitSphere} {S : Fin n → Finset UnitSphere}
  {lam χ η : UnitSphere → Space → ℝ} {B : ℕ → ℝ}

/-- The full envelope inherits the derivative bounds of the individual packet envelopes. -/
theorem norm_iteratedFDeriv_angularEnvelope_le (hgeom : AngularPacketGeometry D r p S)
    (hr : 0 < r) (hcut : ∀ q, PacketCutoffs M r q (lam q) (χ q) (η q))
    (hB : ∀ m, 0 ≤ B m) (hderiv : PacketDerivativeBounds B r lam χ η)
    (m : ℕ) (x : Space) :
    ‖iteratedFDeriv ℝ m (angularEnvelope S lam) x‖ ≤ B m * (r⁻¹) ^ m := by
  have h := hgeom.norm_iteratedFDeriv_weighted_packetSum_le hr (fun _ => 1)
    (fun _ => by simp) (fun q => (hcut q).smooth_lam)
    (fun q y hy => ((hcut q).vanish_outer y hy).1) m
    (mul_nonneg (hB m) (pow_nonneg (inv_nonneg.mpr hr.le) _))
    (fun q y => (hderiv m q y).1) x
  change ‖iteratedFDeriv ℝ m (fun y => ∑ i, packetSum (S i) lam y) x‖ ≤ _
  simpa only [one_mul] using h

/-- The correction satisfies the same scale of derivative estimates with a
constant accounting for the transition amplitude, core weights and background. -/
theorem norm_iteratedFDeriv_angularCorrection_le (hgeom : AngularPacketGeometry D r p S)
    (hr : 0 < r) (hcut : ∀ q, PacketCutoffs M r q (lam q) (χ q) (η q))
    (hB : ∀ m, 0 ≤ B m) (hderiv : PacketDerivativeBounds B r lam χ η)
    (a C : ℝ) (b : Fin n → ℝ) (hb : ∀ i, b i ∈ Icc (0 : ℝ) (1 / 2))
    (m : ℕ) (x : Space) :
    ‖iteratedFDeriv ℝ m (angularCorrection S χ η a C b) x‖ ≤
      (2 * |a| + (2 * |C + 1| + 1) * B m) * (r⁻¹) ^ m := by
  let fχ := angularEnvelope S χ
  let fη := fun y : Space => ∑ i, b i * packetSum (S i) η y
  let K := B m * (r⁻¹) ^ m
  have hK : 0 ≤ K := mul_nonneg (hB m) (pow_nonneg (inv_nonneg.mpr hr.le) _)
  have hχ : ‖iteratedFDeriv ℝ m fχ x‖ ≤ K := by
    have h := hgeom.norm_iteratedFDeriv_weighted_packetSum_le hr (fun _ => 1)
      (fun _ => by simp) (fun q => (hcut q).smooth_chi)
      (fun q y hy => ((hcut q).vanish_outer y hy).2.1) m hK (fun q y => (hderiv m q y).2.1) x
    change ‖iteratedFDeriv ℝ m (fun y => ∑ i, packetSum (S i) χ y) x‖ ≤ K
    simpa only [one_mul] using h
  have hab (i : Fin n) : |b i| ≤ 1 := by
    rw [abs_of_nonneg (hb i).1]
    exact (hb i).2.trans (by norm_num)
  have hη : ‖iteratedFDeriv ℝ m fη x‖ ≤ K :=
    hgeom.norm_iteratedFDeriv_weighted_packetSum_le hr b hab (fun q => (hcut q).smooth_eta)
      (fun q y hy => ((hcut q).vanish_outer y hy).2.2) m hK (fun q y => (hderiv m q y).2.2) x
  have hχsmooth : ContDiff ℝ ∞ fχ :=
    ContDiff.sum fun i _ => contDiff_packetSum (S i) (fun q _ => (hcut q).smooth_chi)
  have hηsmooth : ContDiff ℝ ∞ fη :=
    ContDiff.sum fun i _ =>
      contDiff_const.mul (contDiff_packetSum (S i) (fun q _ => (hcut q).smooth_eta))
  have hχat : ContDiffAt ℝ m fχ x := (hχsmooth.of_le (by simp)).contDiffAt
  have hηat : ContDiffAt ℝ m fη x := (hηsmooth.of_le (by simp)).contDiffAt
  have hconst : ContDiffAt ℝ m (fun _ : Space => -2 * a) x := contDiffAt_const
  have hbase : ‖iteratedFDeriv ℝ m (fun _ : Space => -2 * a) x‖ ≤ 2 * |a| * (r⁻¹) ^ m := by
    cases m with
    | zero => simp [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
    | succ m =>
      rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
      exact mul_nonneg (mul_nonneg zero_le_two (abs_nonneg _))
        (pow_nonneg (inv_nonneg.mpr hr.le) _)
  have hsplit : angularCorrection S χ η a C b =
      fun y => (-2 * a + (-2 * (C + 1)) • fχ y) + fη y := by
    funext y
    simp only [angularCorrection, angularEnvelope, fχ, fη, Finset.sum_add_distrib,
      ← Finset.mul_sum, smul_eq_mul, add_assoc]
  rw [hsplit, fun_iteratedFDeriv_add_apply (hconst.add (hχat.const_smul _)) hηat,
    fun_iteratedFDeriv_add_apply hconst (hχat.const_smul _), iteratedFDeriv_const_smul_apply']
  · calc
      _ ≤ ‖iteratedFDeriv ℝ m (fun _ : Space => -2 * a) x‖ +
          ‖(-2 * (C + 1)) • iteratedFDeriv ℝ m fχ x‖ +
            ‖iteratedFDeriv ℝ m fη x‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ 2 * |a| * (r⁻¹) ^ m + (2 * |C + 1|) * K + K := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg zero_le_two]
        exact add_le_add (add_le_add hbase (mul_le_mul_of_nonneg_left hχ
          (mul_nonneg zero_le_two (abs_nonneg _)))) hη
      _ = _ := by dsimp only [K]; ring
  · exact hχat

end NLW
