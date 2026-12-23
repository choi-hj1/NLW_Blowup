module

public import NLW.Acoustic.SeedInnerBounds
public import NLW.Acoustic.SeedTaperCompose
import NLW.Acoustic.SeedStageInverse
import NLW.Acoustic.SeedTaperMeanRot
import NLW.Acoustic.SeedTaperGraphMean
import NLW.Acoustic.SeedTaperExpansion
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Families which agree up to half a power of `ε`

Section 3.4, (3.30). This prepares the proof that the higher terms of the inward potential carry
half a power of `ε` (`seedStage_fastNext_close` in `SeedStageFast`). Two families are called close
if their difference is `ε^(1/2)` times a family of the algebra of the slices. The relation is
preserved by the operations of Section 4.2. If `F` is close to `G`, then `F` has the bounds of `G`
plus one for small `ε`, where the threshold absorbs the constants of the difference.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "MixedLetter" => AcousticMixedLetter
local notation "Plane" => Fin 3 × Fin 3

namespace SeedTaperAtlas

variable {ι K : Type*} {A : SeedTaperAtlas ι K} {F G H F' G' : K → Lift → ℝ}

/-- The difference of `F` and `G` is `ε^(1/2)` times a family of the algebra. -/
@[expose] def SeedStageClose (A : SeedTaperAtlas ι K) (F G : K → Lift → ℝ) : Prop :=
  ∃ R, A.Good R ∧ ∀ k, ∀ q ∈ A.dom k, F k q = G k q + A.eps (A.base k) ^ (1 / 2 : ℝ) * R k q

/-- The factor `ε^(1/2)` belongs to the algebra. -/
theorem seedStage_half_good (A : SeedTaperAtlas ι K) :
    A.Good fun k _ ↦ A.eps (A.base k) ^ (1 / 2 : ℝ) :=
  ⟨seedTaperClass_const (C := 1) fun k ↦ by
    rw [abs_of_pos (Real.rpow_pos_of_pos (A.eps_pos _) _)]
    exact Real.rpow_le_one (A.eps_pos _).le (A.eps_le_one _) (by norm_num),
      A.global_const fun i ↦ A.eps i ^ (1 / 2 : ℝ)⟩

namespace SeedStageClose

theorem of_eq (h : ∀ k, EqOn (F k) (G k) (A.dom k)) : A.SeedStageClose F G :=
  ⟨fun _ _ ↦ 0, Good.const A 0, fun k q hq ↦ by rw [h k hq, mul_zero, add_zero]⟩

theorem good (h : A.SeedStageClose F G) (hG : A.Good G) : A.Good F := by
  obtain ⟨R, hR, he⟩ := h
  exact (hG.add (A.seedStage_half_good.mul hR)).congr fun k q hq ↦ he k q hq

theorem trans (h : A.SeedStageClose F G) (h' : A.SeedStageClose G H) : A.SeedStageClose F H := by
  obtain ⟨R, hR, he⟩ := h
  obtain ⟨R', hR', he'⟩ := h'
  exact ⟨_, hR.add hR', fun k q hq ↦ by rw [he k q hq, he' k q hq]; ring⟩

theorem congr (h : A.SeedStageClose F G) (hF : ∀ k, EqOn (F' k) (F k) (A.dom k))
    (hG : ∀ k, EqOn (G' k) (G k) (A.dom k)) : A.SeedStageClose F' G' := by
  obtain ⟨R, hR, he⟩ := h
  exact ⟨R, hR, fun k q hq ↦ by rw [hF k hq, hG k hq, he k q hq]⟩

theorem add (h : A.SeedStageClose F G) (h' : A.SeedStageClose F' G') :
    A.SeedStageClose (fun k q ↦ F k q + F' k q) fun k q ↦ G k q + G' k q := by
  obtain ⟨R, hR, he⟩ := h
  obtain ⟨R', hR', he'⟩ := h'
  exact ⟨_, hR.add hR', fun k q hq ↦ by beta_reduce; rw [he k q hq, he' k q hq]; ring⟩

/-- Multiplication by a family of the algebra. -/
theorem mul_left (h : A.SeedStageClose F G) (hH : A.Good H) :
    A.SeedStageClose (fun k q ↦ H k q * F k q) fun k q ↦ H k q * G k q := by
  obtain ⟨R, hR, he⟩ := h
  exact ⟨_, hH.mul hR, fun k q hq ↦ by beta_reduce; rw [he k q hq]; ring⟩

theorem neg (h : A.SeedStageClose F G) : A.SeedStageClose (fun k q ↦ -F k q) fun k q ↦ -G k q := by
  obtain ⟨R, hR, he⟩ := h
  exact ⟨_, hR.neg, fun k q hq ↦ by beta_reduce; rw [he k q hq]; ring⟩

theorem sub (h : A.SeedStageClose F G) (h' : A.SeedStageClose F' G') :
    A.SeedStageClose (fun k q ↦ F k q - F' k q) fun k q ↦ G k q - G' k q := by
  obtain ⟨R, hR, he⟩ := h
  obtain ⟨R', hR', he'⟩ := h'
  exact ⟨_, hR.sub hR', fun k q hq ↦ by beta_reduce; rw [he k q hq, he' k q hq]; ring⟩

/-- The square of families of the algebra which are close. -/
theorem sq (h : A.SeedStageClose F G) (hG : A.Good G) :
    A.SeedStageClose (fun k q ↦ F k q ^ 2) fun k q ↦ G k q ^ 2 := by
  have hF := h.good hG
  obtain ⟨R, hR, he⟩ := h
  refine ⟨_, (hF.add hG).mul hR, fun k q hq ↦ ?_⟩
  have h₁ := he k q hq
  beta_reduce
  linear_combination (F k q + G k q) * h₁

private theorem linear (h : A.SeedStageClose F G) (hG : A.Good G) {T : (K → Lift → ℝ) → K → Lift → ℝ}
    (hT : ∀ {X}, A.Good X → A.Good (T X))
    (hc : ∀ {X Y}, (∀ k, EqOn (X k) (Y k) (A.dom k)) → ∀ k, EqOn (T X k) (T Y k) (A.dom k))
    (hl : ∀ {X Y}, A.Good X → A.Good Y → ∀ c : K → ℝ, ∀ k, ∀ q ∈ A.dom k,
      T (fun k q ↦ X k q + c k * Y k q) k q = T X k q + c k * T Y k q) :
    A.SeedStageClose (T F) (T G) := by
  obtain ⟨R, hR, he⟩ := h
  exact ⟨T R, hT hR, fun k q hq ↦ (hc he k hq).trans
    (hl hG hR (fun k ↦ A.eps (A.base k) ^ (1 / 2 : ℝ)) k q hq)⟩

private theorem dir_linear {X Y : K → Lift → ℝ} (hX : A.Good X) (hY : A.Good Y) (c : K → ℝ) (e : Lift) (k : K)
    (q : Lift) (hq : q ∈ A.dom k) : seedTaperDir e (fun k q ↦ X k q + c k * Y k q) k q =
      seedTaperDir e X k q + c k * seedTaperDir e Y k q := by
  have hcY : SeedTaperReg A.toSeedTaperWindow fun k q ↦ c k * Y k q :=
    ⟨fun k ↦ contDiffOn_const.mul (hY.reg.smooth k), fun k z hz t s ↦ congrArg (c k * ·) (hY.reg.per₁ k z hz t s),
      fun k z hz s t ↦ congrArg (c k * ·) (hY.reg.per₂ k z hz s t)⟩
  rw [seedTaperDir_add hX.reg hcY e hq, seedTaperDir_const_mul hY.reg c e hq]

theorem dirR (h : A.SeedStageClose F G) (hG : A.Good G) :
    A.SeedStageClose (seedTaperDir ((1, 0), 0) F) (seedTaperDir ((1, 0), 0) G) :=
  h.linear hG (T := seedTaperDir ((1, 0), 0)) (fun hX ↦ hX.dirR) (fun he k ↦ seedTaperDir_congr he _ k)
    fun hX hY c k q hq ↦ dir_linear hX hY c _ k q hq

theorem dirF (h : A.SeedStageClose F G) (hG : A.Good G) (w : Angles) :
    A.SeedStageClose (seedTaperDir (0, w) F) (seedTaperDir (0, w) G) :=
  h.linear hG (T := seedTaperDir (0, w)) (fun hX ↦ hX.dirF w) (fun he k ↦ seedTaperDir_congr he _ k)
    fun hX hY c k q hq ↦ dir_linear hX hY c _ k q hq

theorem rot (h : A.SeedStageClose F G) (hG : A.Good G) (a : Plane) :
    A.SeedStageClose (A.rot a F) (A.rot a G) :=
  h.linear hG (T := A.rot a) (fun hX ↦ hX.rot a) (fun he k ↦ rot_congr he a k)
    fun {X Y} hX hY c k q hq ↦ by
      have hcY : SeedTaperReg A.toSeedTaperWindow fun k q ↦ c k * Y k q :=
        ⟨fun k ↦ contDiffOn_const.mul (hY.reg.smooth k),
          fun k z hz t s ↦ congrArg (c k * ·) (hY.reg.per₁ k z hz t s),
          fun k z hz s t ↦ congrArg (c k * ·) (hY.reg.per₂ k z hz s t)⟩
      rw [rot_add hX.reg hcY a hq, rot_const_mul hY.reg c a hq]

theorem mean (h : A.SeedStageClose F G) (hG : A.Good G) : A.SeedStageClose (seedTaperMean F) (seedTaperMean G) :=
  h.linear hG (T := seedTaperMean) (fun hX ↦ hX.mean) (fun he k q hq ↦ seedTaperMean_congr he hq)
    fun {X Y} hX hY c k q hq ↦ by
      have hcY : SeedTaperReg A.toSeedTaperWindow fun k q ↦ c k * Y k q :=
        ⟨fun k ↦ contDiffOn_const.mul (hY.reg.smooth k),
          fun k z hz t s ↦ congrArg (c k * ·) (hY.reg.per₁ k z hz t s),
          fun k z hz s t ↦ congrArg (c k * ·) (hY.reg.per₂ k z hz s t)⟩
      rw [seedTaperMean_add hX.reg hcY hq, seedTaperMean_const_mul]

theorem timeInv (h : A.SeedStageClose F G) (hG : A.Good G) :
    A.SeedStageClose (seedTaperTimeInv A.time F) (seedTaperTimeInv A.time G) :=
  h.linear hG (T := seedTaperTimeInv A.time) (fun hX ↦ hX.timeInv)
    (fun {X Y} he k q hq ↦ by
      have h₁ : (fun θ : Angles ↦ (X k (q.1, θ) : ℂ)) = fun θ ↦ (Y k (q.1, θ) : ℂ) :=
        funext fun θ ↦ congrArg Complex.ofReal (he k (x := (q.1, θ)) ⟨hq.1, mem_univ _⟩)
      simp only [seedTaperTimeInv, layerMovingDefectPrimitive, inwardTemporalCorrector, layerFastInverse, h₁])
    fun hX hY c k q hq ↦ seedStage_timeInv_linear hX.reg hY.reg c _ hq

/-- The traces at `x = 0`. -/
theorem zero (h : A.SeedStageClose F G) (hz : ∀ k, (0 : ℝ) ∈ Ioo (A.lo k) A.hi) :
    A.SeedStageClose (seedTaperZero F) (seedTaperZero G) := by
  obtain ⟨R, hR, he⟩ := h
  exact ⟨seedTaperZero R, hR.zero_slice, fun k q hq ↦
    he k ((0, q.1.2), q.2) ⟨⟨hz k, hq.1.2⟩, mem_univ _⟩⟩

theorem word (h : A.SeedStageClose F G) (hG : A.Good G) (w : List MixedLetter) :
    A.SeedStageClose (A.seedInnerWord F w) (A.seedInnerWord G w) := by
  induction w with
  | nil => exact h
  | cons l w ih =>
    have hw := hG.seedInner_word w
    match l with
    | none => exact ih.dirR hw
    | some (.inl _) => exact (ih.dirF hw _).mul_left (Good.const A (2 * Real.pi))
    | some (.inr i) => exact ih.rot hw (i, i + 1)

end SeedStageClose

/-- The derivatives of `F` through order `n` on the slices are at most `B n`, for all `ε` below a
threshold which may depend on `F` and on `n`. The derivatives in the chart position have no factor
of `ε`. -/
@[expose] def SeedStageJetBound (A : SeedTaperAtlas ι K) (B : ℕ → ℝ) (F : K → Lift → ℝ) : Prop :=
  ∀ n, ∃ ε₁ > (0 : ℝ), ∀ k, A.eps (A.base k) ≤ ε₁ → ∀ q ∈ A.dom k, LayerMovingJetLE n q (F k) (B n)

theorem SeedStageJetBound.mono {B B' : ℕ → ℝ} (h : A.SeedStageJetBound B F) (hB : ∀ n, B n ≤ B' n) :
    A.SeedStageJetBound B' F := fun n ↦ by
  obtain ⟨ε₁, hε₁, h⟩ := h n
  exact ⟨ε₁, hε₁, fun k hk q hq j hj ↦ (h k hk q hq j hj).trans (hB n)⟩

private theorem exists_uniform (hF : A.Good F) (hlo : ∀ k, A.lo k = -2) (n : ℕ) : ∃ C ≥ (0 : ℝ), ∀ k,
    ∀ q ∈ A.dom k, LayerMovingJetLE n q (F k) C := by
  obtain ⟨-, C, hC, b, hb⟩ := hF.1 n
  have hS : 0 ≤ 3 + A.hi := by linarith only [A.hi_pos]
  refine ⟨C * (3 + A.hi) ^ b, mul_nonneg hC (pow_nonneg hS _), fun k q hq j hj ↦ (hb k q hq j hj).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (A.one_le_wt hq)) ?_ b) hC)⟩
  have h : A.lo k < q.1.1 := hq.1.1.1
  rw [hlo] at h
  change 1 + A.hi - q.1.1 ≤ 3 + A.hi
  linarith only [h]

/-- A family of the algebra has such bounds. -/
theorem Good.exists_seedStageJetBound (hF : A.Good F) (hlo : ∀ k, A.lo k = -2) :
    ∃ B : ℕ → ℝ, (∀ n, 0 ≤ B n) ∧ A.SeedStageJetBound B F := by
  choose C hC h using fun n ↦ exists_uniform hF hlo n
  exact ⟨C, hC, fun n ↦ ⟨1, one_pos, fun k _ q hq ↦ h n k q hq⟩⟩

/-- For a constant `C` the number `ε^(1/2) C` is at most one for small `ε`. -/
private theorem exists_small {C : ℝ} (hC : 0 ≤ C) : ∃ ε₁ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₁ →
    ε ^ (1 / 2 : ℝ) * C ≤ 1 := by
  refine ⟨(1 / (C + 1)) ^ 2, by positivity, fun ε hε hε₁ ↦ ?_⟩
  have h₁ : ε ^ (1 / 2 : ℝ) ≤ 1 / (C + 1) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.mpr ⟨by positivity, hε₁⟩
  refine (mul_le_mul_of_nonneg_right h₁ hC).trans ?_
  rw [one_div, inv_mul_le_iff₀ (by positivity), mul_one]
  linarith only

/-- A family which is close to `G` has the bounds of `G` plus one. The bounds do not see the
difference. -/
theorem SeedStageClose.jetBound (h : A.SeedStageClose F G) (hG : A.Good G) (hlo : ∀ k, A.lo k = -2)
    {B : ℕ → ℝ} (hB : A.SeedStageJetBound B G) : A.SeedStageJetBound (fun n ↦ B n + 1) F := fun n ↦ by
  obtain ⟨R, hR, he⟩ := h
  obtain ⟨C, hC, hCb⟩ := exists_uniform hR hlo n
  obtain ⟨ε₁, hε₁, hb⟩ := hB n
  obtain ⟨ε₂, hε₂, hs⟩ := exists_small hC
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun k hk q hq j hj ↦ ?_⟩
  have h₀ : 0 ≤ A.eps (A.base k) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (A.eps_pos _).le _
  have h₁ : F k =ᶠ[𝓝 q] G k + A.eps (A.base k) ^ (1 / 2 : ℝ) • R k := by
    filter_upwards [(A.isOpen_dom k).mem_nhds hq] with p hp
    exact he k p hp
  have hcR : ContDiffAt ℝ j (R k) q := (hR.reg.contDiffAt hq).of_le (by simp)
  have hcG : ContDiffAt ℝ j (G k) q := (hG.reg.contDiffAt hq).of_le (by simp)
  have hcS : ContDiffAt ℝ j (A.eps (A.base k) ^ (1 / 2 : ℝ) • R k) q :=
    show ContDiffAt ℝ j (fun y ↦ A.eps (A.base k) ^ (1 / 2 : ℝ) • R k y) q from hcR.const_smul _
  have h₂ : iteratedFDeriv ℝ j (G k + A.eps (A.base k) ^ (1 / 2 : ℝ) • R k) q = iteratedFDeriv ℝ j (G k) q +
      iteratedFDeriv ℝ j (A.eps (A.base k) ^ (1 / 2 : ℝ) • R k) q := iteratedFDeriv_add_apply hcG hcS
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ h₁ j).eq_of_nhds, h₂, iteratedFDeriv_const_smul_apply hcR]
  refine (norm_add_le _ _).trans (add_le_add (hb k (hk.trans (min_le_left _ _)) q hq j hj) ?_)
  rw [norm_smul, Real.norm_of_nonneg h₀]
  exact (mul_le_mul_of_nonneg_left (hCb k q hq j hj) h₀).trans
    (hs _ (A.eps_pos _) (hk.trans (min_le_right _ _)))

private theorem zero_mem_dom (hlo : ∀ k, A.lo k = -2) {k : K} {y : ℝ × ℝ} (hy : y ∈ A.disk k) (α : Angles) :
    (((0, y), α) : Lift) ∈ A.dom k := by
  refine ⟨⟨?_, hy⟩, mem_univ _⟩
  rw [hlo]
  exact ⟨by norm_num, A.hi_pos⟩

/-- The same for the words of Section 6.2 at `κ = 1`. -/
theorem SeedStageClose.traceBound (h : A.SeedStageClose F G) (hG : A.Good G) (hlo : ∀ k, A.lo k = -2)
    {B : ℕ → ℝ} (hB : A.SeedInnerTraceBound B G) : A.SeedInnerTraceBound (fun n ↦ B n + 1) F := fun n ↦ by
  choose R hR he using fun w ↦ h.word hG w
  choose C hC hCb using fun w ↦ exists_uniform (hR w) hlo 0
  choose e hepos hs using fun w ↦ exists_small (hC w)
  obtain ⟨ε₁, hε₁, hb⟩ := hB n
  let W : Finset (List MixedLetter) := (List.finite_length_le MixedLetter n).toFinset
  have hW : W.Nonempty := ⟨[], (List.finite_length_le MixedLetter n).mem_toFinset.mpr (Nat.zero_le _)⟩
  refine ⟨min ε₁ (W.inf' hW e), lt_min hε₁ ((Finset.lt_inf'_iff hW).mpr fun w _ ↦ hepos w),
    fun k hk y hy α w hw ↦ ?_⟩
  have hwW : w ∈ W := (List.finite_length_le MixedLetter n).mem_toFinset.mpr hw
  have hq := zero_mem_dom hlo hy α
  have h₀ : 0 ≤ A.eps (A.base k) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (A.eps_pos _).le _
  rw [he w k _ hq]
  refine (abs_add_le _ _).trans (add_le_add (hb k (hk.trans (min_le_left _ _)) y hy α w hw) ?_)
  rw [abs_mul, abs_of_nonneg h₀]
  have h₁ := hCb w k _ hq 0 le_rfl
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h₁
  exact (mul_le_mul_of_nonneg_left h₁ h₀).trans (hs w _ (A.eps_pos _)
    ((hk.trans (min_le_right _ _)).trans (Finset.inf'_le _ hwW)))

/-- A lower bound passes to a close family with half of its size. -/
theorem SeedStageClose.exists_lower (h : A.SeedStageClose F G) (hlo : ∀ k, A.lo k = -2) {c : ℝ} (hc : 0 < c)
    (hG : ∀ k, ∀ q ∈ A.dom k, c ≤ G k q) : ∃ ε₁ > (0 : ℝ), ∀ k, A.eps (A.base k) ≤ ε₁ → ∀ q ∈ A.dom k,
      c / 2 ≤ F k q := by
  obtain ⟨R, hR, he⟩ := h
  obtain ⟨C, hC, hCb⟩ := exists_uniform hR hlo 0
  obtain ⟨ε₁, hε₁, hs⟩ := exists_small (C := 2 / c * C) (by positivity)
  refine ⟨ε₁, hε₁, fun k hk q hq ↦ ?_⟩
  have h₀ : 0 ≤ A.eps (A.base k) ^ (1 / 2 : ℝ) := Real.rpow_nonneg (A.eps_pos _).le _
  have h₁ := hCb k q hq 0 le_rfl
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h₁
  have h₂ := hs _ (A.eps_pos _) hk
  have h₃ : A.eps (A.base k) ^ (1 / 2 : ℝ) * C ≤ c / 2 := by
    have h₄ := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ c / 2)
    have h₅ : c / 2 * (A.eps (A.base k) ^ (1 / 2 : ℝ) * (2 / c * C)) =
        A.eps (A.base k) ^ (1 / 2 : ℝ) * C := by
      field_simp
    rwa [h₅, mul_one] at h₄
  have h₆ := mul_le_mul_of_nonneg_left (neg_le_of_abs_le h₁) h₀
  rw [he k q hq]
  linarith only [hG k q hq, h₃, h₆]

end SeedTaperAtlas

end NLW
