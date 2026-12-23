module

public import NLW.Acoustic.SeedStageFast
public import NLW.Acoustic.SeedTaperInwardSlope
public import NLW.Acoustic.SeedTaperReduce
import all NLW.Acoustic.SeedStageClose
import NLW.Acoustic.SeedTaperSlowParts
import NLW.Acoustic.SeedTaperRotate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The traces at `κ = 1` agree to leading order for all lengths

Section 3.4 ((3.33), Lemma 3.10). For the histories of `SeedStageHistories` the coefficients `G̃₀`,
`G̃₁` and `Ḡ₀` are the same for all lengths. Hence the scaled inward velocity, the errors of the
velocity and of its slope at `κ = 1`, the normalized tilt and the rest of the potential of the
history of length `r` differ from those of the history of length zero by `ε^(1/2)` times a family of
the algebra. The families depend on `r`. The mean of the tilt and the correction `B₁` are treated in
`SeedStageUniform`. -/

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

/-- The part of the scaled velocity of order `ε` which depends on the stage. -/
@[expose] def seedStageSecond (k : H.family.ChartIndex) (q : Lift) : ℝ :=
  H.slowRateSum k q + seedTaperDir ((1, 0), 0) H.fastNext k q

theorem seedStageFastOne_good : H.family.atlas.Good H.seedStageFastOne := by
  have h1 : SeedTaperClass H.family.atlas.toSeedTaperWindow (H.family.onPackets (H.fastPart 1)) :=
    (H.fastPart_class (m := 1) (by omega)).congr fun k q _ ↦ by
      obtain ⟨u, k | e⟩ := k
      · change H.fastPart 1 u k q = u.eps ^ (1 - 1) * H.fastPart 1 u k q
        rw [Nat.sub_self, pow_zero, one_mul]
      · rfl
  exact H.family.patch_good H.family_wide h1

private theorem second_close : H.family.atlas.SeedStageClose H.seedStageSecond fun k q ↦
    H.slowRate 0 k q + seedTaperDir ((1, 0), 0) H.seedStageFastOne k q :=
  H.seedStage_slowRateSum_close.add (H.seedStage_fastNext_close.dirR H.seedStageFastOne_good)

end SeedTaperHistory

theorem SeedTaperAtlas.SeedStageClose.symm {ι K : Type*} {A : SeedTaperAtlas ι K} {F G : K → Lift → ℝ}
    (h : A.SeedStageClose F G) : A.SeedStageClose G F := by
  obtain ⟨R, hR, he⟩ := h
  exact ⟨_, hR.neg, fun k q hq ↦ by rw [he k q hq]; ring⟩

namespace SeedStageHistories

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} (E : SeedStageHistories hN hΛ aStar d) (r : ℕ)

private theorem fast_eq (u : E.Index) (k : Fin (E.packet u).count) {m : ℕ} (hm : m ≤ 1) :
    (E.stage u r).fast () k m = (E.stage u 0).fast () k m :=
  ((E.history_all r u).agree_completed _ (Nat.zero_le r) le_rfl).1 () k m (by omega)

private theorem fastPart_eq (u : E.Index) (k : Fin (E.packet u).count) {m : ℕ} (hm : m ≤ 1) (q : Lift) :
    (E.level r).fastPart m u k q = E.toSeedTaperHistory.fastPart m u k q :=
  congrArg (fun F : SlowProfile u.start ↦ (latticeReconstruct (incidentLabels hN hΛ).d
    (F.representative (1 + u.eps * q.1.1, q.1.2)) q.2 q.1.1).re) (E.fast_eq r u k hm)

/-- The first fast correction does not depend on the length. -/
theorem level_fastOne : (E.level r).seedStageFastOne = E.toSeedTaperHistory.seedStageFastOne := by
  funext k q
  obtain ⟨u, k | e⟩ := k
  · exact congrArg (E.toSeedTaperHistory.family.taper ⟨u, .inl k⟩ q * ·) (E.fastPart_eq r u k le_rfl q)
  · rfl

/-- The incident potential does not depend on the length. -/
theorem level_fastFirst : (E.level r).fastFirst = E.toSeedTaperHistory.fastFirst := by
  funext k q
  obtain ⟨u, k | e⟩ := k
  · exact congrArg (E.toSeedTaperHistory.family.taper ⟨u, .inl k⟩ q * ·)
      (E.fastPart_eq r u k (Nat.zero_le _) q)
  · rfl

/-- The derivative of the first slow coefficient does not depend on the length. -/
theorem level_slowRate_zero : (E.level r).slowRate 0 = E.toSeedTaperHistory.slowRate 0 := by
  funext k q
  exact congrArg (fun G : InwardSmoothBackground k.1.start ↦ derivWithin (fun s ↦ G.value
    (s, (E.toSeedTaperHistory.family.atlas.point k q.1.2 : Space))) (Ici k.1.start) (1 + k.1.eps * q.1.1))
      ((E.slow_zero_all k.1 r).trans (E.slow_zero_all k.1 0).symm)

/-- The packet atlas of the histories. -/
abbrev seedStageAtlas := E.toSeedTaperHistory.family.atlas

private theorem level_second :
    E.seedStageAtlas.SeedStageClose (E.level r).seedStageSecond E.toSeedTaperHistory.seedStageSecond := by
  have h₁ := (E.level r).second_close
  rw [E.level_fastOne r, E.level_slowRate_zero r] at h₁
  exact h₁.trans E.toSeedTaperHistory.second_close.symm

variable {E} in
/-- The scaled velocity up to `ε^(3/2)`. -/
private theorem exists_wave_split (hℓ : 0 < seedTaperEll N Λ aStar) (r : ℕ) : ∃ R, E.seedStageAtlas.Good R ∧
    ∀ k, ∀ q ∈ E.seedStageAtlas.dom k, (E.level r).wave k q = E.toSeedTaperHistory.wave k q +
      (k.1.eps * k.1.eps ^ (1 / 2 : ℝ)) * R k q := by
  obtain ⟨R, hR, he⟩ := E.level_second r
  refine ⟨_, (SeedTaperAtlas.Good.const E.seedStageAtlas 2).mul hR, fun k q hq ↦ ?_⟩
  have h₁ : (E.level r).wave k q = -(q.1.1 * E.toSeedTaperHistory.recip k q) +
      2 * seedTaperDir ((1, 0), 0) E.toSeedTaperHistory.fastFirst k q +
        k.1.eps * (E.toSeedTaperHistory.radialDefect k q * E.toSeedTaperHistory.recip k q +
          2 * ((E.level r).slowRateSum k q + seedTaperDir ((1, 0), 0) (E.level r).fastNext k q)) := by
    rw [← E.level_fastFirst r]
    exact (E.level r).wave_eq (k := k) (q := q) hq
  have h₂ := E.toSeedTaperHistory.wave_eq (k := k) (q := q) hq
  have h₃ : (E.level r).slowRateSum k q + seedTaperDir ((1, 0), 0) (E.level r).fastNext k q =
      E.toSeedTaperHistory.slowRateSum k q + seedTaperDir ((1, 0), 0) E.toSeedTaperHistory.fastNext k q +
        k.1.eps ^ (1 / 2 : ℝ) * R k q := he k q hq
  rw [h₁, h₂, h₃]
  ring

/-- The scaled inward velocity on the slices `|x| < 2`. -/
theorem level_wave_close (hℓ : 0 < seedTaperEll N Λ aStar) :
    E.seedStageAtlas.SeedStageClose (E.level r).wave E.toSeedTaperHistory.wave := by
  obtain ⟨R, hR, he⟩ := E.exists_wave_split hℓ r
  exact ⟨_, (SeedTaperAtlas.Good.eps E.seedStageAtlas).mul hR, fun k q hq ↦ by
    rw [he k q hq]
    change _ = _ + k.1.eps ^ (1 / 2 : ℝ) * (k.1.eps * R k q)
    ring⟩

private theorem zero_mem {k : E.toSeedTaperHistory.family.ChartIndex} {q : Lift}
    (hq : q ∈ E.seedStageAtlas.dom k) : ((0, q.1.2), q.2) ∈ E.seedStageAtlas.dom k :=
  ⟨⟨⟨by change (-2 : ℝ) < 0; norm_num, by change (0 : ℝ) < 2; norm_num⟩, hq.1.2⟩, mem_univ _⟩

/-- The error of the velocity at `κ = 1` divided by `ε`. -/
theorem level_value_close (hℓ : 0 < seedTaperEll N Λ aStar) :
    E.seedStageAtlas.SeedStageClose (E.level r).value E.toSeedTaperHistory.value := by
  obtain ⟨R, hR, he⟩ := E.exists_wave_split hℓ r
  refine ⟨seedTaperZero R, hR.zero_slice, fun k q hq ↦ ?_⟩
  have h₁ := he k _ (E.zero_mem hq)
  have h₀ := k.1.eps_pos.ne'
  let S := seedTaperZero (seedTaperDir (seedTaperTimeDir E.seedStageAtlas.time)
    E.toSeedTaperHistory.family.outgoing) k q
  change k.1.eps⁻¹ * ((E.level r).wave k ((0, q.1.2), q.2) - S) = k.1.eps⁻¹ * (E.toSeedTaperHistory.wave k
    ((0, q.1.2), q.2) - S) + k.1.eps ^ (1 / 2 : ℝ) * R k ((0, q.1.2), q.2)
  rw [h₁]
  field_simp
  ring

/-- The error of the slope of the velocity at `κ = 1` divided by `ε`. -/
theorem level_slope_close (hℓ : 0 < seedTaperEll N Λ aStar) :
    E.seedStageAtlas.SeedStageClose (E.level r).slopeError E.toSeedTaperHistory.slopeError := by
  obtain ⟨R, hR, he⟩ := E.exists_wave_split hℓ r
  have hw := E.toSeedTaperHistory.wave_good hℓ
  refine ⟨seedTaperZero (seedTaperDir ((1, 0), 0) R), hR.dirR.zero_slice, fun k q hq ↦ ?_⟩
  have h₁ : seedTaperDir ((1, 0), 0) (E.level r).wave k ((0, q.1.2), q.2) =
      seedTaperDir ((1, 0), 0) E.toSeedTaperHistory.wave k ((0, q.1.2), q.2) +
        (k.1.eps * k.1.eps ^ (1 / 2 : ℝ)) * seedTaperDir ((1, 0), 0) R k ((0, q.1.2), q.2) :=
    (seedTaperDir_congr (W := E.seedStageAtlas.toSeedTaperWindow) he _ k (E.zero_mem hq)).trans
      (SeedTaperAtlas.SeedStageClose.dir_linear hw hR (fun k ↦ k.1.eps * k.1.eps ^ (1 / 2 : ℝ)) _ k _
        (E.zero_mem hq))
  have h₀ := k.1.eps_pos.ne'
  let S := seedTaperCharge E.seedStageAtlas E.toSeedTaperHistory.family.outgoing k q
  change k.1.eps⁻¹ * (seedTaperDir ((1, 0), 0) (E.level r).wave k ((0, q.1.2), q.2) + 1 - S) =
    k.1.eps⁻¹ * (seedTaperDir ((1, 0), 0) E.toSeedTaperHistory.wave k ((0, q.1.2), q.2) + 1 - S) +
      k.1.eps ^ (1 / 2 : ℝ) * seedTaperDir ((1, 0), 0) R k ((0, q.1.2), q.2)
  rw [h₁]
  field_simp
  ring

/-- The normalized tilt at `κ = 1` for the constant `c₀` of the graphs. -/
@[expose] def seedStageTilt (c₀ : ℝ) : (E.level r).family.ChartIndex → Lift → ℝ :=
  seedTaperTiltBase (E.level r).family.atlas (E.level r).wave (E.level r).family.outgoing (E.level r).value c₀

theorem seedStageTilt_good (hNl : 56033280 ≤ N) (hℓ : 0 < seedTaperEll N Λ aStar) (c₀ : ℝ) :
    E.seedStageAtlas.Good (E.seedStageTilt 0 c₀) := by
  have hc := SeedTaperAtlas.Good.const E.seedStageAtlas
  have hsq {F : E.toSeedTaperHistory.family.ChartIndex → Lift → ℝ} (hF : E.seedStageAtlas.Good F) :
      E.seedStageAtlas.Good fun k q ↦ F k q ^ 2 := (hF.mul hF).congr fun _ _ _ ↦ sq _
  have ho := E.outgoing_good
  have hw := (E.level 0).wave_good hℓ
  have hv := (E.level 0).value_good hNl hℓ ho
  exact ((hv.neg.sub ((ho.zero_slice.add (hc c₀)).mul (seedTaperCharge_good ho))).add
    (hsq hw.zero_slice)).sub ((hc (1 / 4)).mul ((hc (1 / 2)).mul
      (SeedTaperAtlas.Good.sum _ fun a _ ↦ hsq (ho.rot a).zero_slice)))

private theorem tilt_rearrange (a b c d : ℝ) : -a - b + c - d = -a + c + (-b - d) := by ring

/-- The normalized tilt at `κ = 1`. -/
theorem level_tilt_close (hℓ : 0 < seedTaperEll N Λ aStar) (c₀ : ℝ) :
    E.seedStageAtlas.SeedStageClose (E.seedStageTilt r c₀) (E.seedStageTilt 0 c₀) := by
  have hz (k : E.toSeedTaperHistory.family.ChartIndex) :
      (0 : ℝ) ∈ Ioo (E.seedStageAtlas.lo k) E.seedStageAtlas.hi :=
    ⟨by change (-2 : ℝ) < 0; norm_num, by change (0 : ℝ) < 2; norm_num⟩
  have h₁ : E.seedStageAtlas.SeedStageClose (E.level r).value (E.level 0).value :=
    (E.level_value_close r hℓ).trans (E.level_value_close 0 hℓ).symm
  have h₂ : E.seedStageAtlas.SeedStageClose (E.level r).wave (E.level 0).wave :=
    (E.level_wave_close r hℓ).trans (E.level_wave_close 0 hℓ).symm
  have h₃ := (h₂.zero hz).sq ((E.level 0).wave_good hℓ).zero_slice
  let R : E.toSeedTaperHistory.family.ChartIndex → Lift → ℝ := fun k q ↦
    -((seedTaperZero E.toSeedTaperHistory.family.outgoing k q + c₀) *
      seedTaperCharge E.seedStageAtlas E.toSeedTaperHistory.family.outgoing k q) -
        1 / 4 * (1 / 2 * ∑ a, seedTaperZero (E.seedStageAtlas.rot a E.toSeedTaperHistory.family.outgoing) k q ^ 2)
  refine ((h₁.neg.add h₃).add (SeedTaperAtlas.SeedStageClose.of_eq (F := R) (G := R) fun _ _ _ ↦ rfl)).congr
    (fun k q _ ↦ ?_) fun k q _ ↦ ?_
  · exact tilt_rearrange _ _ _ _
  · exact tilt_rearrange _ _ _ _

/-- The rest of order `ε³` of the potential. -/
theorem level_fastNext_close :
    E.seedStageAtlas.SeedStageClose (E.level r).fastNext E.toSeedTaperHistory.fastNext := by
  have h₁ := (E.level r).seedStage_fastNext_close
  rw [E.level_fastOne r] at h₁
  exact h₁.trans E.toSeedTaperHistory.seedStage_fastNext_close.symm

end SeedStageHistories

end NLW
