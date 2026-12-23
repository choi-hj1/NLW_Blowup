module

public import NLW.Acoustic.SeedStageCore
public import NLW.Acoustic.SeedStageClose
public import NLW.Acoustic.SeedTaperInwardWave
import all NLW.Acoustic.SeedTaperFamily
import NLW.Acoustic.SeedTaperParts
import NLW.Acoustic.SeedTaperPatch
import NLW.Acoustic.SeedTaperSlowParts
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The higher coefficients carry half a power of `ε`

Section 3.4, (3.30). The fast sum `Σ_{j ≥ 2} ε^(j-1) G̃_j` and the slow sum `Σ_{j ≥ 1} ε^j ∂_κ Ḡ_j`,
with the tapers of the history, are `ε^(1/2)` times families of the algebra of the slices
(`seedStage_fastNext_close`, `seedStage_slowRateSum_close`). The families depend on the length of
the history. -/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

open SlowProfile InwardSequenceStage

local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

/-- The loss of a coefficient of order `m ≥ 2` leaves half a power of `ε`. -/
private theorem half_mul_loss_le (u : H.Index) {m : ℕ} (hm : 2 ≤ m) :
    u.eps ^ ((m : ℝ) - 3 / 2) * u.lossScale ^ (8 * m) ≤ 1 := by
  have he := u.eps_pos
  rw [SeedTaperIndex.lossScale, ← Real.rpow_natCast, ← Real.rpow_mul he.le, ← Real.rpow_add he]
  refine Real.rpow_le_one he.le (H.scales u).eps_le_one ?_
  have h1 : (2 : ℝ) ≤ m := Nat.ofNat_le_cast.mpr hm
  push_cast
  linarith only [h1]

/-- The independent fast functions of order `m ≥ 2` with the factor `ε^(m - 3/2)`. -/
private def halfFun (m : ℕ) : H.family.ChartIndex → InwardTracePoint → ℝ
  | ⟨u, .inl k⟩ => fun z ↦ u.eps ^ ((m : ℝ) - 3 / 2) *
      fastTrace H.packet (incidentLabels hN hΛ).d (u := u) (H.stage u r) k m z
  | ⟨_, .inr _⟩ => fun _ ↦ 0

private theorem exists_halfFun_bound {m : ℕ} (hm : m ≤ r + 2) (hm₂ : 2 ≤ m) :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧ ∀ k, ∀ q ∈ H.family.atlas.dom k,
      ContDiffAt ℝ ∞ (H.halfFun m k) (fastCLM k.1.eps q + ((1, 0), 0)) ∧ ∀ n,
        ‖iteratedFDeriv ℝ n (H.halfFun m k) (fastCLM k.1.eps q + ((1, 0), 0))‖ ≤ C n := by
  obtain ⟨hsm, hjet⟩ := exists_uniform_fastTrace_sharp_jet_bound (P := H.packet) (S := H.stage)
    (ε := fun u : H.Index ↦ u.eps) (M := r)
    (fun n j b s ↦ (H.weighted n j b s).imp fun _ h ↦ ⟨h.1, h.2.1⟩) H.sharp_fast
    (fun u ↦ u.eps_pos) (incidentLabels hN hΛ)
  choose C hC hb using hjet
  refine ⟨C, hC, fun k q hq ↦ ?_⟩
  have hmem := H.fast_mem hq
  obtain ⟨u, k | e⟩ := k
  · have h2 := (hsm r le_rfl u k m hm).contDiffAt hmem
    refine ⟨contDiffAt_const.mul h2, fun n ↦ ?_⟩
    have h1 := hb n r le_rfl u k m hm _ (mem_of_mem_nhds hmem) (by
      rw [fastCLM_add]
      exact (H.slab_mem hq).2.1)
    rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_axial _) (h2.of_le (by simp))
      (mem_of_mem_nhds hmem), ite_eq_right (by omega : ¬ m ≤ 1)] at h1
    have he : 0 ≤ u.eps ^ ((m : ℝ) - 3 / 2) := Real.rpow_nonneg u.eps_pos.le _
    let F := fastTrace H.packet (incidentLabels hN hΛ).d (u := u) (H.stage u r) k m
    have h3 : iteratedFDeriv ℝ n (u.eps ^ ((m : ℝ) - 3 / 2) • F) (fastCLM u.eps q + ((1, 0), 0)) =
        u.eps ^ ((m : ℝ) - 3 / 2) • iteratedFDeriv ℝ n F (fastCLM u.eps q + ((1, 0), 0)) :=
      iteratedFDeriv_const_smul_apply (h2.of_le (by simp))
    change ‖iteratedFDeriv ℝ n (u.eps ^ ((m : ℝ) - 3 / 2) • F) (fastCLM u.eps q + ((1, 0), 0))‖ ≤ C n
    rw [h3, norm_smul, Real.norm_of_nonneg he]
    refine (mul_le_mul_of_nonneg_left h1 he).trans ?_
    rw [mul_left_comm]
    exact mul_le_of_le_one_right (hC n) (H.half_mul_loss_le u hm₂)
  · refine ⟨contDiffAt_const, fun n ↦ ?_⟩
    change ‖iteratedFDeriv ℝ n (fun _ : InwardTracePoint ↦ (0 : ℝ)) _‖ ≤ C n
    rw [iteratedFDeriv_fun_zero]
    exact norm_zero.trans_le (hC n)

private theorem halfFun_eq (m : ℕ) (k : H.family.ChartIndex) (z : InwardTracePoint) : H.halfFun m k z =
    k.1.eps ^ ((m : ℝ) - 3 / 2) * (k.1.eps ^ (m - 1))⁻¹ * H.fastFun m k z := by
  obtain ⟨u, k | e⟩ := k
  · change _ * _ = _ * (u.eps ^ (m - 1) * _)
    rw [mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ u.eps_pos.ne')]
  · change (0 : ℝ) = _ * 0
    rw [mul_zero]

/-- The fast coefficient of order `m ≥ 2` times `ε^(m - 3/2)` belongs to the class of the slices. -/
private theorem half_class {m : ℕ} (hm : m ≤ r + 2) (hm₂ : 2 ≤ m) :
    SeedTaperClass H.family.atlas.toSeedTaperWindow
      (H.family.onPackets fun u k q ↦ u.eps ^ ((m : ℝ) - 3 / 2) * H.fastPart m u k q) := by
  obtain ⟨C, hC, hb⟩ := H.exists_halfFun_bound hm hm₂
  have h := seedTaperClass_of_affine (W := H.family.atlas.toSeedTaperWindow)
    (fun k : H.family.ChartIndex ↦ fastCLM k.1.eps)
    (fun k ↦ norm_fastCLM_le k.1.eps_pos.le (H.scales k.1).eps_le_one)
    (fun _ ↦ ((1, 0), 0)) (f := H.halfFun m) (fun k q hq ↦ (hb k q hq).1) hC
    (fun k q hq ↦ (hb k q hq).2)
    (fun k z _ t s ↦ by
      have h1 := H.fastFun_period m k z s t (1, 0)
      simp only [Int.cast_one, one_mul, Int.cast_zero, zero_mul, add_zero] at h1
      simp only [halfFun_eq, h1])
    (fun k z _ s t ↦ by
      have h1 := H.fastFun_period m k z s t (0, 1)
      simp only [Int.cast_one, one_mul, Int.cast_zero, zero_mul, add_zero] at h1
      simp only [halfFun_eq, h1])
  refine h.congr fun k q _ ↦ ?_
  beta_reduce
  rw [fastCLM_add]
  obtain ⟨u, k | e⟩ := k
  · rfl
  · rfl

/-- The tapered first correction, without the coefficients of higher order. -/
@[expose] def seedStageFastOne (k : H.family.ChartIndex) (q : Lift) : ℝ :=
  H.family.taper k q * H.family.onPackets (H.fastPart 1) k q

/-- The fast terms of order at least two are smaller by half a power of `ε`. -/
theorem seedStage_fastNext_close : H.family.atlas.SeedStageClose H.fastNext H.seedStageFastOne := by
  have h1 : SeedTaperClass H.family.atlas.toSeedTaperWindow (H.family.onPackets fun u k q ↦
      ∑ m ∈ Finset.range (r + 1), u.eps ^ (((m + 2 : ℕ) : ℝ) - 3 / 2) * H.fastPart (m + 2) u k q) := by
    refine (SeedTaperClass.sum (Finset.range (r + 1)) (F := fun m ↦ H.family.onPackets
      fun u k q ↦ u.eps ^ (((m + 2 : ℕ) : ℝ) - 3 / 2) * H.fastPart (m + 2) u k q) fun m hm ↦
        H.half_class (by have := Finset.mem_range.mp hm; omega) (by omega)).congr fun k q _ ↦ ?_
    obtain ⟨u, k | e⟩ := k
    · rfl
    · exact Finset.sum_const_zero.symm
  refine ⟨_, H.family.patch_good H.family_wide h1, fun k q _ ↦ ?_⟩
  obtain ⟨u, k | e⟩ := k
  · have he := u.eps_pos
    change H.family.taper ⟨u, .inl k⟩ q * H.fastRest u k q = H.family.taper ⟨u, .inl k⟩ q * H.fastPart 1 u k q +
      u.eps ^ (1 / 2 : ℝ) * (H.family.taper ⟨u, .inl k⟩ q * ∑ m ∈ Finset.range (r + 1),
        u.eps ^ (((m + 2 : ℕ) : ℝ) - 3 / 2) * H.fastPart (m + 2) u k q)
    have h2 : H.fastRest u k q = H.fastPart 1 u k q + u.eps ^ (1 / 2 : ℝ) * ∑ m ∈ Finset.range (r + 1),
        u.eps ^ (((m + 2 : ℕ) : ℝ) - 3 / 2) * H.fastPart (m + 2) u k q := by
      unfold fastRest
      rw [Finset.sum_range_succ', pow_zero, one_mul, zero_add, add_comm, Finset.mul_sum]
      refine congrArg (H.fastPart 1 u k q + ·) (Finset.sum_congr rfl fun m _ ↦ ?_)
      rw [← mul_assoc, ← Real.rpow_add he, ← Real.rpow_natCast]
      refine congrArg (fun x : ℝ ↦ u.eps ^ x * _) ?_
      push_cast
      ring
    rw [h2]
    ring
  · change (0 : ℝ) * _ = 0 * _ + _ * (0 * _)
    ring

/-- The slow terms of order at least one are smaller by half a power of `ε`. -/
theorem seedStage_slowRateSum_close : H.family.atlas.SeedStageClose H.slowRateSum (H.slowRate 0) := by
  refine ⟨_, SeedTaperAtlas.Good.sum (Finset.range r) (F := fun m k q ↦
    k.1.eps ^ (((m + 1 : ℕ) : ℝ) - 1 / 2) * H.slowRate (m + 1) k q) fun m hm ↦
      H.slowRate_good (m := m + 1) (by omega) (Finset.mem_range.mp hm), fun k q _ ↦ ?_⟩
  have he := k.1.eps_pos
  change H.slowRateSum k q = H.slowRate 0 k q + k.1.eps ^ (1 / 2 : ℝ) * _
  unfold slowRateSum
  rw [Finset.mul_sum]
  refine congrArg (H.slowRate 0 k q + ·) (Finset.sum_congr rfl fun m _ ↦ ?_)
  rw [← mul_assoc, ← Real.rpow_add he, add_sub_cancel, Real.rpow_natCast]

end SeedTaperHistory

end NLW
