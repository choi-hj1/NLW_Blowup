module

public import NLW.Acoustic.SeedTrialOpFarPart
import NLW.Acoustic.SeedTrialOpStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounds of the small coefficients in the fields of the scaled equation

Proof of Lemma 6.2 on the outer interval. On `0.85 ≤ κ ≤ K` the coefficients of the operator of a
trial field, without the leading part and without the radial base, are bounded by `α` plus the trial
field at the same order `m`, where only the derivatives of order at most `h`, `m ≤ 2 h + 1`, of the
trial field have to be small. The coefficients for two trial fields differ by the difference of the
trial fields. All bounds have a polynomial loss. The large coefficient `P₁` is polynomially bounded.
-/

public section

set_option linter.concreteInstances false

open Filter Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Frame" => Option (Option (Fin 3))

open SeedTrialOpWeight (weight)

/-- The region `0.85 ≤ κ ≤ K` of the unit sphere. -/
structure SeedTrialOpFarRegion (q : JoinedParams) (z : Outer) : Prop where
  norm : ‖z.2.2‖ = 1
  lower : 17 / 20 ≤ 1 + q.ε * z.1
  upper : 1 + q.ε * z.1 ≤ q.K

/-- The size of a trial field: the derivatives through order `m` of its first derivatives along the
fields of the equation. -/
@[expose] noncomputable def seedTrialOpFarJet (m : ℕ) (q : JoinedParams) (V : Smooth) (z : Outer) : ℝ :=
  ∑ n, q.orderJet z m (seedTrialOpShellTrial q V n)

theorem seedTrialOpFarJet_nonneg (m : ℕ) (q : JoinedParams) (V : Smooth) (z : Outer) :
    0 ≤ seedTrialOpFarJet m q V z := sum_nonneg fun _ _ => smallJet_nonneg _ _ _ _

theorem orderJet_shellTrial_le (m : ℕ) (q : JoinedParams) (V : Smooth) (z : Outer) (n : Frame) :
    q.orderJet z m (seedTrialOpShellTrial q V n) ≤ seedTrialOpFarJet m q V z :=
  single_le_sum (f := fun n => q.orderJet z m (seedTrialOpShellTrial q V n))
    (fun _ _ => smallJet_nonneg _ _ _ _) (Finset.mem_univ n)

theorem seedTrialOpFarJet_mono (q : JoinedParams) (V : Smooth) (z : Outer) :
    Monotone fun m => seedTrialOpFarJet m q V z :=
  fun _ _ h => sum_le_sum fun _ _ => smallJet_mono _ _ h _

theorem seedTrialOpFarJet_zero (m : ℕ) (q : JoinedParams) (z : Outer) : seedTrialOpFarJet m q 0 z = 0 := by
  refine sum_eq_zero fun n _ => ?_
  rw [seedTrialOpShellTrial_zero, JoinedParams.orderJet, smallJet_zero]

/-- The conditions on the correction `A` and the trial field `V` on the outer interval: `A` satisfies
the bounds of the base of order `m`, and `α` and the derivatives of order at most `h` of `V` are at most
`ε ^ M`. -/
structure SeedTrialOpFarGood (m h a M : ℕ) (q : JoinedParams) (A V : Smooth) : Prop where
  edge : q.ε ^ (1 / 8 : ℝ) < 3 / 20
  place : ∀ z, SeedTrialOpFarRegion q z → SeedTrialOpFarPlace m a q A z
  alpha_le : q.α * q.ε⁻¹ ^ M ≤ 1
  trial_le : ∀ z, SeedTrialOpFarRegion q z → seedTrialOpFarJet h q V z * q.ε⁻¹ ^ M ≤ 1

namespace SeedTrialOpFarGood

variable {m h a M : ℕ} {q : JoinedParams} {A V V' : Smooth}

theorem zero (H : SeedTrialOpFarGood m h a M q A V) : SeedTrialOpFarGood m h a M q A 0 :=
  ⟨H.edge, H.place, H.alpha_le, fun z _ => by
    rw [seedTrialOpFarJet_zero, zero_mul]
    exact zero_le_one⟩

theorem radial (H : SeedTrialOpFarGood m h a M q A V) (ha : 2 ≤ a) : SeedTrialOpFarGood m h a M q 0 0 :=
  ⟨H.edge, fun z hz => (H.place z hz).zero ha, H.alpha_le, H.zero.trial_le⟩

/-- A large weight. -/
private theorem exists_weight (B : ℝ) : ∃ W : SeedTrialOpWeight, ∀ i, 1 ≤ i → B ≤ W.weight i := by
  have h₁ : 1 ≤ 1 + |B| := le_add_of_nonneg_right (abs_nonneg B)
  refine ⟨⟨fun i => (1 + |B|) ^ i, pow_zero _, fun i => one_le_pow₀ h₁, fun i j => (pow_add _ i j).ge⟩,
    fun i hi => ?_⟩
  exact (le_abs_self B).trans ((le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ h₁ (by omega)))

/-- The conditions for a comparison at a point hold for a weight which is large for the positive orders. -/
theorem exists_two (H : SeedTrialOpFarGood m h a M q A V) {z : Outer} (hz : SeedTrialOpFarRegion q z)
    {α : ℝ} (hα : 0 ≤ α ∧ α ≤ q.α) :
    ∃ W : SeedTrialOpWeight, @SeedTrialOpFarTwo W m a M q A V V α α 1 z := by
  obtain ⟨W, hW⟩ := exists_weight (seedTrialOpFarJet m q V z * q.ε⁻¹ ^ M)
  have h1 := (H.place z hz).spot.one_le
  have h0 : 0 ≤ q.ε⁻¹ ^ M := pow_nonneg (H.place z hz).spot.inv_nonneg _
  have key (n : Frame) (i : ℕ) (hi : i ≤ m) :
      q.orderJet z i (seedTrialOpShellTrial q V n) * q.ε⁻¹ ^ M ≤ W.weight i := by
    rcases Nat.eq_zero_or_pos i with rfl | hi₀
    · rw [W.zero]
      refine (mul_le_mul_of_nonneg_right ?_ h0).trans (H.trial_le z hz)
      exact (orderJet_shellTrial_le 0 q V z n).trans (seedTrialOpFarJet_mono q V z (Nat.zero_le h))
    · refine (mul_le_mul_of_nonneg_right ?_ h0).trans (hW i hi₀)
      exact (orderJet_shellTrial_le i q V z n).trans (seedTrialOpFarJet_mono q V z hi)
  refine ⟨W, H.place z hz, hα, hα, H.alpha_le, by simp, key, key, fun n i _ => ?_⟩
  rw [sub_self, seedTrialOpShellTrial_zero, JoinedParams.orderJet, smallJet_zero, one_mul]
  exact zero_le_one.trans (W.one_le i)

/-- The conditions for a comparison of two trial fields at a point, for the weight one. -/
theorem two (H : SeedTrialOpFarGood m m a M q A V) (H' : SeedTrialOpFarGood m m a M q A V') {z : Outer}
    (hz : SeedTrialOpFarRegion q z) {α α' η : ℝ} (hα : 0 ≤ α ∧ α ≤ q.α) (hα' : 0 ≤ α' ∧ α' ≤ q.α)
    (hη : |α - α'| ≤ η) (hV : seedTrialOpFarJet m q (V - V') z ≤ η) :
    SeedTrialOpFarTwo m a M q A V V' α α' η z := by
  have h0 : 0 ≤ q.ε⁻¹ ^ M := pow_nonneg (H.place z hz).spot.inv_nonneg _
  have key {U : Smooth} (n : Frame) {i : ℕ} (hi : i ≤ m) :
      q.orderJet z i (seedTrialOpShellTrial q U n) ≤ seedTrialOpFarJet m q U z :=
    (orderJet_shellTrial_le i q U z n).trans (seedTrialOpFarJet_mono q U z hi)
  exact ⟨H.place z hz, hα, hα', H.alpha_le, hη,
    fun n i hi => (mul_le_mul_of_nonneg_right (key n hi) h0).trans (H.trial_le z hz),
    fun n i hi => (mul_le_mul_of_nonneg_right (key n hi) h0).trans (H'.trial_le z hz),
    fun n i hi => ((key n hi).trans hV).trans_eq (mul_one η).symm⟩

/-- The conditions for a comparison with the trial field zero and `α = 0`, for every weight for which
`α` plus the trial field is small. -/
theorem two_zero [SeedTrialOpWeight] (H : SeedTrialOpFarGood m h a (M + 1) q A V) {z : Outer}
    (hz : SeedTrialOpFarRegion q z) {η : ℝ} (hη : 0 ≤ η)
    (hη' : η ≤ q.α + seedTrialOpFarJet h q V z + q.ε ^ (M + 1))
    (hi : ∀ i ≤ m, q.α + seedTrialOpFarJet i q V z ≤ η * weight i) :
    SeedTrialOpFarTwo m a M q A V 0 q.α 0 η z := by
  have hs := (H.place z hz).spot
  have hε := q.eps_pos
  have h0 : 0 ≤ q.ε⁻¹ ^ M := pow_nonneg hs.inv_nonneg _
  have hα := q.alpha_pos
  have hη₁ : η * q.ε⁻¹ ^ M ≤ 1 := by
    have h₁ : η * q.ε⁻¹ ^ (M + 1) ≤ 3 := by
      refine (mul_le_mul_of_nonneg_right hη' (pow_nonneg hs.inv_nonneg _)).trans ?_
      have h₂ : q.ε ^ (M + 1) * q.ε⁻¹ ^ (M + 1) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hε.ne', one_pow]
      rw [add_mul, add_mul, h₂]
      linarith only [H.alpha_le, H.trial_le z hz]
    rw [pow_succ, ← mul_assoc] at h₁
    have h₂ : 0 ≤ η * q.ε⁻¹ ^ M := mul_nonneg hη h0
    nlinarith only [h₁, h₂, hs.four_le]
  have key (n : Frame) (i : ℕ) (him : i ≤ m) :
      q.orderJet z i (seedTrialOpShellTrial q V n) ≤ η * weight i :=
    (orderJet_shellTrial_le i q V z n).trans ((le_add_of_nonneg_left hα.le).trans (hi i him))
  refine ⟨H.place z hz, ⟨hα.le, le_rfl⟩, ⟨le_rfl, hα.le⟩, ?_, ?_, fun n i him => ?_, fun n i _ => ?_,
    fun n i him => ?_⟩
  · refine (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs.one_le (Nat.le_succ M)) hα.le).trans H.alpha_le
  · rw [sub_zero, abs_of_pos hα]
    refine (le_add_of_nonneg_right (seedTrialOpFarJet_nonneg 0 q V z)).trans ((hi 0 (Nat.zero_le _)).trans_eq ?_)
    rw [SeedTrialOpWeight.zero, mul_one]
  · refine (mul_le_mul_of_nonneg_right (key n i him) h0).trans ?_
    rw [mul_right_comm]
    exact mul_le_of_le_one_left (SeedTrialOpWeight.nonneg i) hη₁
  · rw [seedTrialOpShellTrial_zero, JoinedParams.orderJet, smallJet_zero, zero_mul]
    exact SeedTrialOpWeight.nonneg i
  · rw [sub_zero]
    exact key n i him

end SeedTrialOpFarGood

theorem SeedTrialOpFarRegion.of_mem {q : JoinedParams} {z : Outer} (h : z.1 ∈ seedTrialOpFarSet q)
    (hz : ‖z.2.2‖ = 1) : SeedTrialOpFarRegion q z :=
  ⟨hz, (mem_seedTrialOpFarSet.1 h).1.le, (mem_seedTrialOpFarSet.1 h).2.le⟩

/-- A coefficient with the cutoff has the bound of the coefficient. -/
theorem SeedTrialOpMild.spread {X : Type*} {P : JoinedParams → X → Outer → Prop} {N k : ℕ}
    {s : JoinedParams → X → Outer → ℝ} {c : JoinedParams → X → Outer → ℝ}
    (hP : ∀ q x z, P q x z → SeedTrialOpSpot q z) (hF : ∀ q x z, P q x z → SeedTrialOpFar k q z.1)
    (hc : ∀ q x z, P q x z →
      SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q) (c q x))
    (hjet : ∃ N' : ℕ, ∀ q x z, P q x z → SeedTrialOpJet N
      (fun w => c q x (seedTrialOpProj (seedTrialOpZoom q.S z.2.2 w))) (seedTrialOpZoomPoint z)
        (q.ε⁻¹ ^ N' * s q x z)) :
    SeedTrialOpMild P N s fun q x => seedTrialOpSpread (seedTrialOpFarWeight q) (c q x) := by
  obtain ⟨N', hN'⟩ := hjet
  obtain ⟨d, hd⟩ := SeedTrialOpMild.jet hP (SeedTrialOpMild.radial (N := N) hP
    (g := seedTrialOpFarWeight) (fun q _ _ _ => contDiff_seedTrialOpFarWeight q) hF
      (seedTrialOpFarPoly_weight N k))
  obtain ⟨n, hn⟩ := exists_nat_ge ((8 * 2 ^ N : ℝ) ^ N * 2 ^ N)
  refine ⟨n + (d + N'), fun q x z hz => ?_⟩
  have hs := hP q x z hz
  have h₁ := (hd q x z hz).mul (hN' q x z hz)
  have h₂ : SeedTrialOpJet N (fun w : Outer => seedTrialOpFarWeight q w.1 *
      c q x (seedTrialOpProj (seedTrialOpZoom q.S z.2.2 w))) (seedTrialOpZoomPoint z)
        (2 ^ N * (q.ε⁻¹ ^ d * 1 * (q.ε⁻¹ ^ N' * s q x z))) := by
    refine h₁.congr (Eventually.of_forall fun w => ?_)
    beta_reduce
    rw [coe_seedTrialOpRadialOf (contDiff_seedTrialOpFarWeight q)]
    rfl
  refine ((hc q x z hz).jet_le hs.one_le_S N hs.norm h₂).trans ?_
  have h₃ : 0 ≤ q.ε⁻¹ ^ N' * s q x z := (hN' q x z hz).nonneg
  have h₄ : 0 ≤ q.ε⁻¹ ^ d * (q.ε⁻¹ ^ N' * s q x z) := mul_nonneg (pow_nonneg hs.inv_nonneg _) h₃
  calc _ = (8 * 2 ^ N : ℝ) ^ N * 2 ^ N * (q.ε⁻¹ ^ d * (q.ε⁻¹ ^ N' * s q x z)) := by ring
    _ ≤ q.ε⁻¹ ^ n * (q.ε⁻¹ ^ d * (q.ε⁻¹ ^ N' * s q x z)) :=
      mul_le_mul_of_nonneg_right (hn.trans (hs.natCast_le n)) h₄
    _ = _ := by rw [pow_add, pow_add]; ring

theorem SeedTrialOpMild.congr_of {X : Type*} {P : JoinedParams → X → Outer → Prop} {N : ℕ}
    {s : JoinedParams → X → Outer → ℝ} {F G : JoinedParams → X → Smooth}
    (hF : SeedTrialOpMild P N s F) (h : ∀ q x z, P q x z → G q x = F q x) :
    SeedTrialOpMild P N s G := by
  obtain ⟨c, hc⟩ := hF
  refine ⟨c, fun q x z hz => ?_⟩
  rw [h q x z hz]
  exact hc q x z hz

/-- The difference of two coefficients with the cutoff. -/
theorem SeedTrialOpSpreadable.sub_eq {χ : ℝ → ℝ} {I : Set ℝ} {c c' d : Outer → ℝ}
    (h : SeedTrialOpSpreadable χ I c) (h' : SeedTrialOpSpreadable χ I c')
    (hd : SeedTrialOpSpreadable χ I d) (he : ∀ z, d z = c z - c' z) :
    seedTrialOpSpread χ c - seedTrialOpSpread χ c' = seedTrialOpSpread χ d := by
  refine Subtype.ext (funext fun z => ?_)
  change (seedTrialOpSpread χ c : Outer → ℝ) z - (seedTrialOpSpread χ c' : Outer → ℝ) z = _
  rw [h.coe_eq, h'.coe_eq, hd.coe_eq, he]
  ring

/-- The data of two trial fields over the same base, at a point of the region. -/
structure SeedTrialOpFarPoint (m h a M : ℕ) (q : JoinedParams) (x : Smooth × Smooth × Smooth)
    (z : Outer) : Prop where
  left : SeedTrialOpFarGood m h a M q x.1 x.2.1
  right : SeedTrialOpFarGood m h a M q x.1 x.2.2
  region : SeedTrialOpFarRegion q z

theorem SeedTrialOpFarPoint.spot {m h a M : ℕ} {q : JoinedParams} {x : Smooth × Smooth × Smooth}
    {z : Outer} (H : SeedTrialOpFarPoint m h a M q x z) : SeedTrialOpSpot q z :=
  (H.left.place z H.region).spot

theorem SeedTrialOpFarPoint.far {m h a M : ℕ} {q : JoinedParams} {x : Smooth × Smooth × Smooth}
    {z : Outer} (H : SeedTrialOpFarPoint m h a M q x z) : SeedTrialOpFar (m + 2) q z.1 :=
  (H.left.place z H.region).far.far

/-- The size of the coefficients: `α` plus the trial field. -/
@[expose] noncomputable def seedTrialOpFarSize (m : ℕ) (q : JoinedParams) (x : Smooth × Smooth × Smooth)
    (z : Outer) : ℝ := q.α + seedTrialOpFarJet m q x.2.1 z

/-- The size of the change of the coefficients: the difference of the trial fields. -/
@[expose] noncomputable def seedTrialOpFarStep (m : ℕ) (q : JoinedParams) (x : Smooth × Smooth × Smooth)
    (z : Outer) : ℝ := seedTrialOpFarJet m q (x.2.1 - x.2.2) z

private theorem half_jet {m : ℕ} {f g : Outer → ℝ} {y : Outer} {B c : ℝ}
    (hc : |c| ≤ 1 / 2) (hf : SeedTrialOpJet m f y B) (hg : SeedTrialOpJet m g y B) :
    SeedTrialOpJet m (fun y => c * (f y - g y)) y B := by
  refine ((hf.sub hg).const_mul c).mono ?_
  have h₁ := hf.nonneg
  nlinarith only [h₁, hc, abs_nonneg c]

private theorem abs_half : |(1 / 2 : ℝ)| ≤ 1 / 2 := (abs_of_pos (by norm_num)).le

private theorem abs_half_eps (q : JoinedParams) : |q.ε / 2| ≤ 1 / 2 := by
  rw [abs_of_pos (half_pos q.eps_pos)]
  linarith only [q.eps_lt_one]

private theorem alpha_mem (q : JoinedParams) : 0 ≤ q.α ∧ q.α ≤ q.α := ⟨q.alpha_pos.le, le_rfl⟩

private theorem zero_mem_alpha (q : JoinedParams) : (0 : ℝ) ≤ 0 ∧ 0 ≤ q.α := ⟨le_rfl, q.alpha_pos.le⟩

/-- The coefficients of the operator are smooth over the interval where the cutoff is not zero. -/
theorem exists_seedTrialOpFar_contDiffAt (m h a : ℕ) : ∃ M : ℕ, ∀ q A V {α : ℝ}, 0 ≤ α ∧ α ≤ q.α →
    SeedTrialOpFarGood m h a M q A V → ∀ z : Outer, z.1 ∈ seedTrialOpFarSet q → ‖z.2.2‖ = 1 →
      (∀ k n, ContDiffAt ℝ ∞ (fun z => seedTrialOpFarC₂ q α A V k n (seedTrialOpProj z)) z) ∧
        ∀ k, ContDiffAt ℝ ∞ (fun z => seedTrialOpFarC₁ q α A V k (seedTrialOpProj z)) z := by
  obtain ⟨N, M, hN⟩ := exists_seedTrialOpFar_pair m a
  refine ⟨M, fun q A V α hα H z hz hy => ?_⟩
  obtain ⟨W, hW⟩ := H.exists_two (.of_mem hz hy) hα
  exact (@hN W q A V V α α 1 z hW).2.2

theorem SeedTrialOpFarGood.of_le {m h a M M' : ℕ} {q : JoinedParams} {A V : Smooth}
    (H : SeedTrialOpFarGood m h a M q A V) (hM : M' ≤ M) : SeedTrialOpFarGood m h a M' q A V := by
  have h1 : 1 ≤ q.ε⁻¹ := (one_le_inv₀ q.eps_pos).2 q.eps_lt_one.le
  have hp := pow_le_pow_right₀ h1 hM
  exact ⟨H.edge, H.place, (mul_le_mul_of_nonneg_left hp q.alpha_pos.le).trans H.alpha_le, fun z hz =>
    (mul_le_mul_of_nonneg_left hp (seedTrialOpFarJet_nonneg _ _ _ _)).trans (H.trial_le z hz)⟩

/-- Proof of Lemma 6.2 on the outer interval: the small coefficients of the outer operator, `P₁` and
its rate define, with the cutoff, smooth functions on the outer interval. -/
theorem exists_seedTrialOpFar_spreadable (m h a : ℕ) (ha : 2 ≤ a) : ∃ M : ℕ, ∀ q A V,
    SeedTrialOpFarGood m h a M q A V →
      (∀ k n, SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q)
        (seedTrialOpFarD₂ q A V k n)) ∧
      (∀ k, SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q)
        (seedTrialOpFarD₁ q A V k)) ∧
      SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q) (seedTrialOpFarGap q A) ∧
      SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q)
        (seedTrialOpFarGapRate q A) := by
  obtain ⟨M, hM⟩ := exists_seedTrialOpFar_contDiffAt m h a
  refine ⟨M, fun q A V H => ?_⟩
  have hw := contDiff_seedTrialOpFarWeight q
  have hs := seedTrialOpFarWeight_support H.edge
  have h₁ := hM q A V (alpha_mem q) H
  have h₂ := hM q A 0 (zero_mem_alpha q) H.zero
  have h₃ := hM q 0 0 (alpha_mem q) (H.radial ha)
  have h₄ := hM q 0 0 (zero_mem_alpha q) (H.radial ha)
  exact ⟨fun k n => ⟨hw, hs, fun z hz hy => contDiffAt_const.mul
      ((((h₁ z hz hy).1 k n).sub ((h₂ z hz hy).1 k n)).sub
        (((h₃ z hz hy).1 k n).sub ((h₄ z hz hy).1 k n)))⟩,
    fun k => ⟨hw, hs, fun z hz hy => contDiffAt_const.mul
      ((((h₁ z hz hy).2 k).sub ((h₂ z hz hy).2 k)).sub
        (((h₃ z hz hy).2 k).sub ((h₄ z hz hy).2 k)))⟩,
    ⟨hw, hs, fun z hz hy => contDiffAt_const.mul
      (((h₂ z hz hy).1 none none).sub ((h₄ z hz hy).1 none none))⟩,
    ⟨hw, hs, fun z hz hy => contDiffAt_const.mul
      (((h₂ z hz hy).2 none).sub ((h₄ z hz hy).2 none))⟩⟩

/-- Proof of Lemma 6.2 on the outer interval: at a point of the region the coefficients of a trial
field and those of the trial field zero for `α = 0` differ by at most `α` plus the trial field, with
derivatives of order at most `m`. Only the derivatives of order at most `h`, `m ≤ 2 h + 1`, of the
trial field are small. -/
private theorem exists_diff_jet {m h a : ℕ} (hhm : h ≤ m) (hm : m ≤ 2 * h + 1) : ∃ N M : ℕ, ∀ q A V z,
    SeedTrialOpFarGood m h a M q A V → SeedTrialOpFarRegion q z →
    (∀ k n, SeedTrialOpJet m (fun w =>
      seedTrialOpFarC₂ q q.α A V k n (seedTrialOpProj (seedTrialOpZoom q.S z.2.2 w)) -
        seedTrialOpFarC₂ q 0 A 0 k n (seedTrialOpProj (seedTrialOpZoom q.S z.2.2 w)))
          (seedTrialOpZoomPoint z) (q.ε⁻¹ ^ N * (q.α + seedTrialOpFarJet m q V z))) ∧
    ∀ k, SeedTrialOpJet m (fun w =>
      seedTrialOpFarC₁ q q.α A V k (seedTrialOpProj (seedTrialOpZoom q.S z.2.2 w)) -
        seedTrialOpFarC₁ q 0 A 0 k (seedTrialOpProj (seedTrialOpZoom q.S z.2.2 w)))
          (seedTrialOpZoomPoint z) (q.ε⁻¹ ^ N * (q.α + seedTrialOpFarJet m q V z)) := by
  obtain ⟨N, M, hN⟩ := exists_seedTrialOpFar_pair m a
  refine ⟨N + 1, M + 1, fun q A V z H hz => ?_⟩
  have hs := (H.place z hz).spot
  let B (i : ℕ) : ℝ := q.α + seedTrialOpFarJet i q V z
  have hB : Monotone B := fun i j hij => add_le_add le_rfl (seedTrialOpFarJet_mono q V z hij)
  have hB₀ (i : ℕ) : 0 ≤ B i := add_nonneg q.alpha_pos.le (seedTrialOpFarJet_nonneg i q V z)
  have hs₀ : 0 < q.ε ^ (M + 1) := pow_pos q.eps_pos _
  have hK : 0 ≤ q.ε⁻¹ ^ N := pow_nonneg hs.inv_nonneg N
  have hle : q.ε⁻¹ ^ N * (2 * B m) ≤ q.ε⁻¹ ^ (N + 1) * B m := by
    rw [pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith only [hs.four_le]) (hB₀ m)) hK
  have pair [SeedTrialOpWeight] (η : ℝ) (hη : 0 ≤ η) (hη' : η ≤ B h + q.ε ^ (M + 1))
      (hi : ∀ i ≤ m, B i ≤ η * weight i) := hN q A V 0 q.α 0 η z (H.two_zero hz hη hη' hi)
  exact ⟨fun k n => (SeedTrialOpJet.of_step hB (hB₀ 0) hhm hm hK hs₀ fun η hη hη' hi =>
      ((pair η hη hη' hi).1 k n).diff).mono hle,
    fun k => (SeedTrialOpJet.of_step hB (hB₀ 0) hhm hm hK hs₀ fun η hη hη' hi =>
      ((pair η hη hη' hi).2.1 k).diff).mono hle⟩

/-- Proof of Lemma 6.2 on the outer interval: the small coefficients of the outer operator in the
fields of the scaled equation are bounded, with a polynomial loss, by `α` plus the trial field, at
the same order `m`, and `P₁` with its radial derivative is polynomially bounded. Only the
derivatives of order at most `h`, `m ≤ 2 h + 1`, of the trial field have to be small. -/
theorem exists_seedTrialOpHat_mild {m h a : ℕ} (hhm : h ≤ m) (hm : m ≤ 2 * h + 1) (ha : 2 ≤ a) : ∃ M : ℕ,
    (∀ k n, SeedTrialOpMild (SeedTrialOpFarPoint m h a M) m (seedTrialOpFarSize m)
        fun q x => seedTrialOpHat₂ q x.1 x.2.1 k n) ∧
      (∀ k, SeedTrialOpMild (SeedTrialOpFarPoint m h a M) m (seedTrialOpFarSize m)
        fun q x => seedTrialOpHat₁ q x.1 x.2.1 k) ∧
      SeedTrialOpMild (SeedTrialOpFarPoint m h a M) m (fun _ _ _ => 1)
        (fun q x => seedTrialOpWave q x.1) ∧
      SeedTrialOpMild (SeedTrialOpFarPoint m h a M) m (fun _ _ _ => 1)
        (fun q x => seedTrialOpWaveRate q x.1) := by
  obtain ⟨N, M₁, hN⟩ := exists_diff_jet (a := a) hhm hm
  obtain ⟨M₂, hM₂⟩ := exists_seedTrialOpFar_spreadable m h a ha
  obtain ⟨N₃, M₃, hN₃⟩ := exists_seedTrialOpFar_pair m a
  let P := SeedTrialOpFarPoint m h a (M₁ + M₂ + M₃)
  have hP (q : JoinedParams) (x : Smooth × Smooth × Smooth) (z : Outer) (H : P q x z) :
      SeedTrialOpSpot q z := H.spot
  have hF (q : JoinedParams) (x : Smooth × Smooth × Smooth) (z : Outer) (H : P q x z) :
      SeedTrialOpFar (m + 2) q z.1 := H.far
  have hsp (q : JoinedParams) (x : Smooth × Smooth × Smooth) (z : Outer) (H : P q x z) :=
    hM₂ q x.1 x.2.1 (H.left.of_le (by omega))
  have hsize (q : JoinedParams) (x : Smooth × Smooth × Smooth) (z : Outer) :
      q.α ≤ seedTrialOpFarSize m q x z := le_add_of_nonneg_right (seedTrialOpFarJet_nonneg _ _ _ _)
  have e₁ (q : JoinedParams) (x : Smooth × Smooth × Smooth) (z : Outer) (H : P q x z) :=
    hN q x.1 x.2.1 z (H.left.of_le (by omega)) H.region
  have e₂ (q : JoinedParams) (x : Smooth × Smooth × Smooth) (z : Outer) (H : P q x z) :
      (∀ k n, SeedTrialOpJet m (fun w =>
        seedTrialOpFarC₂ q q.α 0 0 k n (seedTrialOpProj (seedTrialOpZoom q.S z.2.2 w)) -
          seedTrialOpFarC₂ q 0 0 0 k n (seedTrialOpProj (seedTrialOpZoom q.S z.2.2 w)))
            (seedTrialOpZoomPoint z) (q.ε⁻¹ ^ N * seedTrialOpFarSize m q x z)) ∧
      ∀ k, SeedTrialOpJet m (fun w =>
        seedTrialOpFarC₁ q q.α 0 0 k (seedTrialOpProj (seedTrialOpZoom q.S z.2.2 w)) -
          seedTrialOpFarC₁ q 0 0 0 k (seedTrialOpProj (seedTrialOpZoom q.S z.2.2 w)))
            (seedTrialOpZoomPoint z) (q.ε⁻¹ ^ N * seedTrialOpFarSize m q x z) := by
    have h₁ := hN q 0 0 z ((H.left.radial ha).of_le (by omega)) H.region
    rw [seedTrialOpFarJet_zero, add_zero] at h₁
    have h₂ := mul_le_mul_of_nonneg_left (hsize q x z) (pow_nonneg H.spot.inv_nonneg N)
    exact ⟨fun k n => (h₁.1 k n).mono h₂, fun k => (h₁.2 k).mono h₂⟩
  -- the coefficients at the trial field zero and `α = 0`
  have e₃ (q : JoinedParams) (x : Smooth × Smooth × Smooth) (z : Outer) (H : P q x z) (A : Smooth)
      (HA : SeedTrialOpFarGood m h a (M₁ + M₂ + M₃) q A 0) :=
    hN₃ q A 0 0 0 0 1 z ⟨HA.place z H.region, zero_mem_alpha q, zero_mem_alpha q,
      (HA.of_le (M' := M₃) (by omega)).alpha_le, by simp, fun n i _ => by
        rw [seedTrialOpShellTrial_zero, JoinedParams.orderJet, smallJet_zero, zero_mul]
        exact zero_le_one, fun n i _ => by
        rw [seedTrialOpShellTrial_zero, JoinedParams.orderJet, smallJet_zero, zero_mul]
        exact zero_le_one, fun n i _ => by
        rw [sub_zero, seedTrialOpShellTrial_zero, JoinedParams.orderJet, smallJet_zero, one_mul]
        exact zero_le_one⟩
  refine ⟨M₁ + M₂ + M₃, fun k n => ?_, fun k => ?_, ?_, ?_⟩
  · exact .spread hP hF (fun q x z H => (hsp q x z H).1 k n) ⟨N, fun q x z H =>
      half_jet abs_half ((e₁ q x z H).1 k n) ((e₂ q x z H).1 k n)⟩
  · exact .spread hP hF (fun q x z H => (hsp q x z H).2.1 k) ⟨N, fun q x z H =>
      half_jet (abs_half_eps q) ((e₁ q x z H).2 k) ((e₂ q x z H).2 k)⟩
  · exact .spread hP hF (fun q x z H => (hsp q x z H).2.2.1) ⟨N₃, fun q x z H => by
      rw [mul_one]
      exact half_jet abs_half ((e₃ q x z H x.1 H.left.zero).1 none none).left
        ((e₃ q x z H 0 (H.left.radial ha)).1 none none).left⟩
  · exact .spread hP hF (fun q x z H => (hsp q x z H).2.2.2) ⟨N₃, fun q x z H => by
      rw [mul_one]
      exact half_jet (abs_half_eps q) ((e₃ q x z H x.1 H.left.zero).2.1 none).left
        ((e₃ q x z H 0 (H.left.radial ha)).2.1 none).left⟩

/-- Proof of Lemma 6.2 on the outer interval: the change of the small coefficients of the outer
operator with the trial field is bounded, with a polynomial loss, by the difference of the trial
fields. Here all derivatives of order at most `m` of the trial fields are small. -/
theorem exists_seedTrialOpHat_step (m a : ℕ) (ha : 2 ≤ a) : ∃ M : ℕ,
    (∀ k n, SeedTrialOpMild (SeedTrialOpFarPoint m m a M) m (seedTrialOpFarStep m)
        fun q x => seedTrialOpHat₂ q x.1 x.2.1 k n - seedTrialOpHat₂ q x.1 x.2.2 k n) ∧
      ∀ k, SeedTrialOpMild (SeedTrialOpFarPoint m m a M) m (seedTrialOpFarStep m)
        fun q x => seedTrialOpHat₁ q x.1 x.2.1 k - seedTrialOpHat₁ q x.1 x.2.2 k := by
  obtain ⟨N, M₁, hN⟩ := exists_seedTrialOpFar_pair m a
  obtain ⟨M₂, hM₂⟩ := exists_seedTrialOpFar_spreadable m m a ha
  obtain ⟨M₃, hM₃⟩ := exists_seedTrialOpFar_contDiffAt m m a
  let P := SeedTrialOpFarPoint m m a (M₁ + M₂ + M₃)
  have hP (q : JoinedParams) (x : Smooth × Smooth × Smooth) (z : Outer) (H : P q x z) :
      SeedTrialOpSpot q z := H.spot
  have hF (q : JoinedParams) (x : Smooth × Smooth × Smooth) (z : Outer) (H : P q x z) :
      SeedTrialOpFar (m + 2) q z.1 := H.far
  have hsl (q : JoinedParams) (x : Smooth × Smooth × Smooth) (z : Outer) (H : P q x z) :=
    hM₂ q x.1 x.2.1 (H.left.of_le (by omega))
  have hsr (q : JoinedParams) (x : Smooth × Smooth × Smooth) (z : Outer) (H : P q x z) :=
    hM₂ q x.1 x.2.2 (H.right.of_le (by omega))
  have hcl (q : JoinedParams) (x : Smooth × Smooth × Smooth) (z : Outer) (H : P q x z) :=
    hM₃ q x.1 x.2.1 (alpha_mem q) (H.left.of_le (by omega))
  have hcr (q : JoinedParams) (x : Smooth × Smooth × Smooth) (z : Outer) (H : P q x z) :=
    hM₃ q x.1 x.2.2 (alpha_mem q) (H.right.of_le (by omega))
  have hstep (q : JoinedParams) (x : Smooth × Smooth × Smooth) (z : Outer) :
      0 ≤ seedTrialOpFarStep m q x z := seedTrialOpFarJet_nonneg _ _ _ _
  have e (q : JoinedParams) (x : Smooth × Smooth × Smooth) (z : Outer) (H : P q x z) :=
    hN q x.1 x.2.1 x.2.2 q.α q.α (seedTrialOpFarStep m q x z) z
      ((H.left.of_le (M' := M₁) (by omega)).two (H.right.of_le (by omega)) H.region (alpha_mem q)
        (alpha_mem q) (by
          rw [sub_self, abs_zero]
          exact hstep q x z) le_rfl)
  refine ⟨M₁ + M₂ + M₃, fun k n => ?_, fun k => ?_⟩
  · have hs (q : JoinedParams) (x : Smooth × Smooth × Smooth) (z : Outer) (H : P q x z) :
        SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q) fun z =>
          1 / 2 * (seedTrialOpFarC₂ q q.α x.1 x.2.1 k n z - seedTrialOpFarC₂ q q.α x.1 x.2.2 k n z) :=
      ⟨contDiff_seedTrialOpFarWeight q, seedTrialOpFarWeight_support H.left.edge, fun y hy hy' =>
        contDiffAt_const.mul (((hcl q x z H y hy hy').1 k n).sub ((hcr q x z H y hy hy').1 k n))⟩
    refine (SeedTrialOpMild.spread hP hF hs ⟨N, fun q x z H => ?_⟩).congr_of fun q x z H =>
      ((hsl q x z H).1 k n).sub_eq ((hsr q x z H).1 k n) (hs q x z H) fun z => by
        unfold seedTrialOpFarD₂
        ring
    refine (((e q x z H).1 k n).diff.const_mul (1 / 2)).mono ?_
    exact mul_le_of_le_one_left (mul_nonneg (pow_nonneg H.spot.inv_nonneg _) (hstep q x z))
      (abs_half.trans (by norm_num))
  · have hs (q : JoinedParams) (x : Smooth × Smooth × Smooth) (z : Outer) (H : P q x z) :
        SeedTrialOpSpreadable (seedTrialOpFarWeight q) (seedTrialOpFarSet q) fun z =>
          q.ε / 2 * (seedTrialOpFarC₁ q q.α x.1 x.2.1 k z - seedTrialOpFarC₁ q q.α x.1 x.2.2 k z) :=
      ⟨contDiff_seedTrialOpFarWeight q, seedTrialOpFarWeight_support H.left.edge, fun y hy hy' =>
        contDiffAt_const.mul (((hcl q x z H y hy hy').2 k).sub ((hcr q x z H y hy hy').2 k))⟩
    refine (SeedTrialOpMild.spread hP hF hs ⟨N, fun q x z H => ?_⟩).congr_of fun q x z H =>
      ((hsl q x z H).2.1 k).sub_eq ((hsr q x z H).2.1 k) (hs q x z H) fun z => by
        unfold seedTrialOpFarD₁
        ring
    refine (((e q x z H).2.1 k).diff.const_mul (q.ε / 2)).mono ?_
    exact mul_le_of_le_one_left (mul_nonneg (pow_nonneg H.spot.inv_nonneg _) (hstep q x z))
      ((abs_half_eps q).trans (by norm_num))

end NLW
