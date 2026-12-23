module

public import NLW.Acoustic.SeedStageHeat
public import NLW.Acoustic.SeedStageLevel
import all NLW.Acoustic.SeedStageClose
import NLW.Acoustic.SeedTaperRotate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # One sequence of bounds for the histories of all lengths

Section 3.4 ((3.30), (3.33), Lemma 3.10). For the histories of `SeedStageHistories` and for a
constant `c₀` of the graphs there is one sequence `B` which bounds, for every length, the outgoing
primitive, the charge, the scaled inward velocity, the errors of the velocity and of its slope, the
mean of the normalized tilt, the correction `B₁` and the rest of the potential, with all
derivatives. The bounds hold for `ε` below a threshold which depends on the length and on the order
of the derivatives. -/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Plane" => Fin 3 × Fin 3

namespace SeedTaperAtlas

variable {ι K : Type*} {A : SeedTaperAtlas ι K} {F G : K → Lift → ℝ}

/-- Both kinds of bounds for one family. -/
structure SeedStageBound (A : SeedTaperAtlas ι K) (B : ℕ → ℝ) (F : K → Lift → ℝ) : Prop where
  jet : A.SeedStageJetBound B F
  trace : A.SeedInnerTraceBound B F

theorem SeedStageBound.mono {B B' : ℕ → ℝ} (h : A.SeedStageBound B F) (hB : ∀ n, B n ≤ B' n) :
    A.SeedStageBound B' F := ⟨h.jet.mono hB, h.trace.mono hB⟩

/-- Families which are close to one family `G` of the algebra have common bounds. -/
theorem Good.exists_seedStageBound {L : Type*} {F : L → K → Lift → ℝ} (hG : A.Good G) (hlo : ∀ k, A.lo k = -2)
    (h : ∀ r, A.SeedStageClose (F r) G) : ∃ B : ℕ → ℝ, (∀ n, 0 ≤ B n) ∧ ∀ r, A.SeedStageBound B (F r) := by
  obtain ⟨B₁, p₁, h₁⟩ := hG.exists_seedStageJetBound hlo
  obtain ⟨B₂, p₂, h₂⟩ := hG.exists_seedInnerTraceBound hlo
  refine ⟨fun n ↦ B₁ n + B₂ n + 1, fun n ↦ by linarith only [p₁ n, p₂ n], fun r ↦
    ⟨((h r).jetBound hG hlo h₁).mono fun n ↦ ?_, ((h r).traceBound hG hlo h₂).mono fun n ↦ ?_⟩⟩
  · linarith only [p₂ n]
  · linarith only [p₁ n]

/-- The slow rotations of families which are close to `G` have common bounds. -/
theorem Good.exists_seedStage_slowRot {L : Type*} {F : L → K → Lift → ℝ} (hG : A.Good G)
    (hlo : ∀ k, A.lo k = -2) (h : ∀ r, A.SeedStageClose (F r) G) : ∃ C ≥ (0 : ℝ), ∀ r, ∃ ε₁ > (0 : ℝ), ∀ k,
      A.eps (A.base k) ≤ ε₁ → ∀ q ∈ A.dom k, ∀ a : Plane, |A.slowRot a (F r) k q| ≤ C := by
  have hbd {X : K → Lift → ℝ} (hX : SeedTaperClass A.toSeedTaperWindow X) : ∃ C ≥ (0 : ℝ), ∀ k,
      ∀ q ∈ A.dom k, |X k q| ≤ C := by
    obtain ⟨C, hC, b, hb⟩ := (hX 0).exists_abs_le
    have hS : 0 ≤ 3 + A.hi := by linarith only [A.hi_pos]
    refine ⟨C * (3 + A.hi) ^ b, mul_nonneg hC (pow_nonneg hS _), fun k q hq ↦ (hb k q hq).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (A.one_le_wt hq)) ?_ b) hC)⟩
    have h : A.lo k < q.1.1 := hq.1.1.1
    rw [hlo] at h
    change 1 + A.hi - q.1.1 ≤ 3 + A.hi
    linarith only [h]
  choose C hC hCb using fun a : Plane ↦ hbd (slowRot_class hG.1 a)
  refine ⟨∑ a, C a + 1, by have := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) ↦ hC a; positivity,
    fun r ↦ ?_⟩
  obtain ⟨R, hR, he⟩ := h r
  choose D hD hDb using fun a : Plane ↦ hbd (slowRot_class hR.1 a)
  choose e hepos hs using fun a ↦ exists_small (hD a)
  refine ⟨Finset.univ.inf' Finset.univ_nonempty e, (Finset.lt_inf'_iff _).mpr fun a _ ↦ hepos a,
    fun k hk q hq a ↦ ?_⟩
  have h₀ : 0 ≤ A.eps (A.base k) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (A.eps_pos _).le _
  have hd (v : Lift) : seedTaperDir v (F r) k q = seedTaperDir v G k q +
      A.eps (A.base k) ^ (1 / 2 : ℝ) * seedTaperDir v R k q :=
    (seedTaperDir_congr he v k hq).trans
      (SeedStageClose.dir_linear hG hR (fun k ↦ A.eps (A.base k) ^ (1 / 2 : ℝ)) v k q hq)
  have h₁ : A.slowRot a (F r) k q = A.slowRot a G k q +
      A.eps (A.base k) ^ (1 / 2 : ℝ) * A.slowRot a R k q := by
    unfold _root_.NLW.SeedTaperAtlas.slowRot
    rw [hd, hd]
    ring
  rw [h₁]
  refine (abs_add_le _ _).trans (add_le_add ((hCb a k q hq).trans
    (Finset.single_le_sum (fun a _ ↦ hC a) (Finset.mem_univ a))) ?_)
  rw [abs_mul, abs_of_nonneg h₀]
  exact (mul_le_mul_of_nonneg_left (hDb a k q hq) h₀).trans
    (hs a _ (A.eps_pos _) (hk.trans (Finset.inf'_le _ (Finset.mem_univ a))))

end SeedTaperAtlas

namespace SeedStageHistories

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} (E : SeedStageHistories hN hΛ aStar d)

/-- The bounds at `κ = 1` for the history of length `r` and the constant `c₀` of the graphs. The
upper bounds hold for small `ε`, with a threshold which depends on `r` and on the order. -/
structure LevelBounds (c₀ : ℝ) (B : ℕ → ℝ) (r : ℕ) : Prop where
  outgoing : E.seedStageAtlas.SeedStageBound B E.toSeedTaperHistory.family.outgoing
  charge : E.seedStageAtlas.SeedStageBound B
    (seedTaperCharge E.seedStageAtlas E.toSeedTaperHistory.family.outgoing)
  chargeInv : E.seedStageAtlas.SeedStageBound B (seedTaperTimeInv E.seedStageAtlas.time
    (seedTaperCharge E.seedStageAtlas E.toSeedTaperHistory.family.outgoing))
  wave : E.seedStageAtlas.SeedStageBound B (E.level r).wave
  value : E.seedStageAtlas.SeedStageBound B (E.level r).value
  slope : E.seedStageAtlas.SeedStageBound B (E.level r).slopeError
  rest : E.seedStageAtlas.SeedStageBound B (E.level r).fastNext
  gap : E.seedStageAtlas.SeedStageBound B (seedTaperMean (E.seedStageTilt r c₀))
  correction : E.seedStageAtlas.SeedStageBound B fun k q ↦
    -seedTaperTimeInv E.seedStageAtlas.time (E.seedStageTilt r c₀) k q
  gap_slow : ∃ ε₁ > (0 : ℝ), ∀ k, E.seedStageAtlas.eps (E.seedStageAtlas.base k) ≤ ε₁ →
    ∀ q ∈ E.seedStageAtlas.dom k, ∀ a : Plane,
      |E.seedStageAtlas.slowRot a (seedTaperMean (E.seedStageTilt r c₀)) k q| ≤ B 1
  heat : OuterChartStageJetLE E.seedStageAtlas E.seedStageAtlas.disk B (E.level r).outerChartHeatTrace
  envelope : ∀ u k j x, ‖iteratedFDeriv ℝ j ((E.packet u).envelope k) x‖ ≤ B j
  shift : |c₀| ≤ B 0

/-- Section 3.5: one sequence of bounds for all lengths. The order of the choices is: the histories,
the constant `c₀`, the bounds `B`, and then the length `r`. -/
theorem exists_levelBounds (hNl : 56033280 ≤ N) (hℓ : 0 < seedTaperEll N Λ aStar) (c₀ : ℝ) :
    ∃ B : ℕ → ℝ, (∀ n, 0 ≤ B n) ∧ ∀ r, E.LevelBounds c₀ B r := by
  have hlo (k : E.toSeedTaperHistory.family.ChartIndex) : E.seedStageAtlas.lo k = -2 := rfl
  have ho := E.outgoing_good
  have hZ := seedTaperCharge_good ho
  have hself {F : E.toSeedTaperHistory.family.ChartIndex → Lift → ℝ} (_ : ℕ) :
      E.seedStageAtlas.SeedStageClose F F := .of_eq fun _ _ _ ↦ rfl
  have hT := E.seedStageTilt_good hNl hℓ c₀
  obtain ⟨B₁, p₁, h₁⟩ := ho.exists_seedStageBound (L := ℕ) hlo hself
  obtain ⟨B₂, p₂, h₂⟩ := hZ.exists_seedStageBound (L := ℕ) hlo hself
  obtain ⟨B₃, p₃, h₃⟩ := hZ.timeInv.exists_seedStageBound (L := ℕ) hlo hself
  obtain ⟨B₄, p₄, h₄⟩ := (E.toSeedTaperHistory.wave_good hℓ).exists_seedStageBound hlo
    fun r ↦ E.level_wave_close r hℓ
  obtain ⟨B₅, p₅, h₅⟩ := (E.toSeedTaperHistory.value_good hNl hℓ ho).exists_seedStageBound hlo
    fun r ↦ E.level_value_close r hℓ
  obtain ⟨B₆, p₆, h₆⟩ := (E.toSeedTaperHistory.slopeError_good hNl hℓ ho).exists_seedStageBound hlo
    fun r ↦ E.level_slope_close r hℓ
  obtain ⟨B₇, p₇, h₇⟩ := E.toSeedTaperHistory.fastNext_good.exists_seedStageBound hlo
    fun r ↦ E.level_fastNext_close r
  obtain ⟨B₈, p₈, h₈⟩ := hT.mean.exists_seedStageBound hlo fun r ↦ (E.level_tilt_close r hℓ c₀).mean hT
  obtain ⟨B₉, p₉, h₉⟩ := hT.timeInv.neg.exists_seedStageBound hlo
    fun r ↦ ((E.level_tilt_close r hℓ c₀).timeInv hT).neg
  obtain ⟨C, hC, hrot⟩ := hT.mean.exists_seedStage_slowRot hlo fun r ↦ (E.level_tilt_close r hℓ c₀).mean hT
  obtain ⟨B₁₀, p₁₀, h₁₀⟩ := E.exists_level_heat_bound
  obtain ⟨Be, pe, he⟩ := E.envelope_bound
  have hs := abs_nonneg c₀
  let B : ℕ → ℝ := fun n ↦ B₁ n + B₂ n + B₃ n + B₄ n + B₅ n + B₆ n + B₇ n + B₈ n + B₉ n + B₁₀ n + Be n + C + |c₀|
  have key (n : ℕ) : B₁ n ≤ B n ∧ B₂ n ≤ B n ∧ B₃ n ≤ B n ∧ B₄ n ≤ B n ∧ B₅ n ≤ B n ∧ B₆ n ≤ B n ∧ B₇ n ≤ B n ∧
      B₈ n ≤ B n ∧ B₉ n ≤ B n ∧ B₁₀ n ≤ B n ∧ Be n ≤ B n ∧ C ≤ B n ∧ |c₀| ≤ B n := by
    have := p₁ n
    have := p₂ n
    have := p₃ n
    have := p₄ n
    have := p₅ n
    have := p₆ n
    have := p₇ n
    have := p₈ n
    have := p₉ n
    have := p₁₀ n
    have := pe n
    simp only [B]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  refine ⟨B, fun n ↦ hs.trans (key n).2.2.2.2.2.2.2.2.2.2.2.2, fun r ↦
    { outgoing := (h₁ r).mono fun n ↦ (key n).1
      charge := (h₂ r).mono fun n ↦ (key n).2.1
      chargeInv := (h₃ r).mono fun n ↦ (key n).2.2.1
      wave := (h₄ r).mono fun n ↦ (key n).2.2.2.1
      value := (h₅ r).mono fun n ↦ (key n).2.2.2.2.1
      slope := (h₆ r).mono fun n ↦ (key n).2.2.2.2.2.1
      rest := (h₇ r).mono fun n ↦ (key n).2.2.2.2.2.2.1
      gap := (h₈ r).mono fun n ↦ (key n).2.2.2.2.2.2.2.1
      correction := (h₉ r).mono fun n ↦ (key n).2.2.2.2.2.2.2.2.1
      gap_slow := ?_
      heat := (h₁₀ r).mono fun n ↦ (key n).2.2.2.2.2.2.2.2.2.1
      envelope := fun u k j x ↦ (he u k j x).trans (key j).2.2.2.2.2.2.2.2.2.2.1
      shift := (key 0).2.2.2.2.2.2.2.2.2.2.2.2 }⟩
  obtain ⟨ε₁, hε₁, hb⟩ := hrot r
  exact ⟨ε₁, hε₁, fun k hk q hq a ↦ (hb k hk q hq a).trans (key 1).2.2.2.2.2.2.2.2.2.2.2.1⟩

end SeedStageHistories

end NLW
