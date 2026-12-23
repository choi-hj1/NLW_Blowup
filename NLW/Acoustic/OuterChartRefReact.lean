module

public import NLW.Acoustic.OuterChartRefEntries
public import NLW.Acoustic.OuterChartRefMass
public import NLW.Acoustic.BaseFamilyOuterPrefixScaling
import all NLW.Acoustic.BaseFamilyOuterPrefixScaling
import all NLW.Acoustic.OuterDampingAmbient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The entries of the time matrix and of the reaction

Section 6.3, (6.9), on the angular charts. The entries of the time matrix over a general graph have
small weighted words of positive order, and those of the reaction matrix, with the weight `ε` for
the potential, have bounded weighted words.
-/

public section

open Filter Set Matrix
open scoped ContDiff Topology

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "MixedLetter" => AcousticMixedLetter
local notation "ω" => mixedWordWeight

variable {J lam tau η C D : ℝ} {M : ℕ} {f : ℝ × E → ℝ} {q : ℝ × E}

theorem OuterChartRefTame.weaken (h : OuterChartRefTame J lam tau η M C f q) {η' : ℝ} (hη : η ≤ η') :
    OuterChartRefTame J lam tau η' M C f q :=
  ⟨h.smooth, h.value, fun w hw₀ hw ↦ (h.word w hw₀ hw).trans (mul_le_mul_of_nonneg_left hη h.nonneg)⟩

/-- A multiple with a small coefficient has smaller words. -/
theorem OuterChartRefTame.small_mul (h : OuterChartRefTame J lam tau η M C f q) {c η' : ℝ}
    (hc : |c| ≤ 1) (hcη : |c| * η ≤ η') : OuterChartRefTame J lam tau η' M C (fun z ↦ c * f z) q := by
  have h₁ := h.const_mul c
  refine ⟨h₁.smooth, h₁.value.trans (mul_le_of_le_one_left h.nonneg hc), fun w hw₀ hw ↦
    (h₁.word w hw₀ hw).trans ?_⟩
  have := mul_le_mul_of_nonneg_left hcη h.nonneg
  linarith only [this]

variable {ε : ℝ} {A d : ℝ × E → ℝ} {b : ℝ × E → Fin 3 → ℝ} {Yb : ℝ × E → Fin 4 → ℝ} {d₁ : ℝ × E → ℝ}
  {g₁ : Fin 3 → ℝ × E → ℝ} {e : ℝ × E}

/-- Section 6.3, (6.9): the entries of the time matrix over a general graph. The weighted words of
positive order of `A` are at most `C tau`, and `ε³ ≤ tau`. -/
theorem OuterChartRefScalars.mass (h : OuterChartRefScalars J lam tau η M ε C A d b Yb d₁ g₁ e)
    (hA : OuterChartRefTame J lam tau tau M C A e) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hη : 0 ≤ η) (hη₁ : η ≤ 1)
    (ht : 0 < tau) (hετ : ε ^ 3 ≤ tau) (i j : Fin 6) :
    OuterChartRefNear J lam tau tau M C 2 (fun z ↦ outerChartRefMass ε (A z) (b z) i j) e := by
  have hC := h.time.nonneg
  have h0 : OuterChartRefNear J lam tau tau M C 2 (fun _ ↦ (0 : ℝ)) e :=
    .const ht.le hC (by rw [abs_zero]; norm_num)
  have h1 : OuterChartRefNear J lam tau tau M C 2 (fun _ ↦ (1 : ℝ)) e :=
    .const ht.le hC (by rw [abs_one]; norm_num)
  have h2 : OuterChartRefNear J lam tau tau M C 2 (fun z ↦ 2 - A z * ε ^ 4) e := by
    have hε4 : |-ε ^ 4| ≤ 1 := by
      rw [abs_neg, abs_of_nonneg (by positivity)]
      exact pow_le_one₀ hε.le hε₁
    refine ⟨2, by norm_num, (hA.small_mul hε4 (mul_le_of_le_one_left ht.le hε4)).congr
      (Eventually.of_forall fun z ↦ by ring)⟩
  have hg (j : Fin 3) : OuterChartRefNear J lam tau tau M C 2 (fun z ↦ -(ε * b z j) / 2) e := by
    have hε3 : |-(ε ^ 3 / 2)| ≤ ε ^ 3 := by
      rw [abs_neg, abs_of_nonneg (by positivity)]
      linarith only [pow_pos hε 3]
    refine (((h.slope j).small_mul (hε3.trans (pow_le_one₀ hε.le hε₁)) (η' := tau) ?_).near
      zero_le_two).congr ?_
    · exact (mul_le_mul hε3 hη₁ hη (by positivity)).trans (by rwa [mul_one])
    · filter_upwards [h.slope_eq j] with z hz
      rw [hz]
      ring
  fin_cases i <;> fin_cases j
  all_goals first
    | exact h0
    | exact h1
    | exact hA.near zero_le_two
    | exact h2
    | exact hg 0
    | exact hg 1
    | exact hg 2

private theorem mul_le_one_of {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) (hb₁ : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_of_le_one_left hb ha).trans hb₁

/-- Section 6.3, (6.9): the entries of the reaction matrix over a general graph, with the weight `ε`
for the potential, have bounded weighted words if those of the reaction coefficient `c` are bounded.
-/
theorem OuterChartRefScalars.reaction (h : OuterChartRefScalars J lam tau η M ε C A d b Yb d₁ g₁ e)
    {c : ℝ × E → ℝ} (hc : OuterChartRefTame J lam tau 1 M C c e) (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hη : 0 ≤ η) (hη₁ : η ≤ 1) (hl : 0 < lam) (ht : 0 < tau) (i j : Fin 6) :
    OuterChartRefTame J lam tau 1 M (1 + C + (C + 2 ^ M * (C * C)) + 4 * (2 * C + 2 ^ M * (C * C)))
      (fun z ↦ outgoingPotentialWeight ε i * (outgoingPotentialWeight ε j)⁻¹ *
        finiteGraphLowerMatrix ε (ε ^ 4) (A z) (d z / (2 * ε)) (c z) 0 0 (Yb z)
          (outerChartRefModified ε (A z) (b z)) i j) e := by
  have hC := h.time.nonneg
  set K := 2 ^ M * (C * C) with hK
  have hK₀ : 0 ≤ K := by positivity
  set B := 1 + C + (C + K) + 4 * (2 * C + K) with hB
  have hB₀ : 0 ≤ B := by positivity
  have hone : (0 : ℝ) ≤ 1 := zero_le_one
  have h0 : OuterChartRefTame J lam tau 1 M B (fun _ ↦ (0 : ℝ)) e :=
    (OuterChartRefTame.const hone 0).mono hone (by rwa [abs_zero])
  have tA := h.time.weaken hη₁
  have tY (i : Fin 4) := (h.weight i).weaken hη₁
  have td := (h.speed_tame hε hε₁ hη hl ht).weaken hη₁
  have small {f : ℝ × E → ℝ} {D : ℝ} (hf : OuterChartRefTame J lam tau 1 M D f e) (hD : D ≤ B) {c : ℝ}
      (hc : |c| ≤ 1) : OuterChartRefTame J lam tau 1 M B (fun z ↦ c * f z) e :=
    (hf.const_mul c).mono hone ((mul_le_of_le_one_left hf.nonneg hc).trans hD)
  have hε2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε₁
  have hε4 : ε ^ 4 ≤ 1 := pow_le_one₀ hε.le hε₁
  -- The shifted reaction coefficient.
  have tc : OuterChartRefTame J lam tau 1 M (C + K) (fun z ↦ c z - A z * ε ^ 4 * Yb z 0) e := by
    have h₁ := ((tA.mul (tY 0) hl ht hone le_rfl).const_mul (-ε ^ 4)).mono hone (show _ ≤ K by
      rw [abs_neg, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left hK₀ hε4)
    exact (hc.add h₁ hl ht).congr (Eventually.of_forall fun z ↦ by ring)
  -- The vector of the derivatives of the multiplier.
  have tn (i : Fin 4) : OuterChartRefTame J lam tau 1 M (4 * (2 * C + K)) (fun z ↦
      (outerChartRefModified ε (A z) (b z) *ᵥ (finiteGraphJ ε *ᵥ Yb z)) i) e := by
    have hterm (j : Fin 4) : OuterChartRefTame J lam tau 1 M (2 * C + K) (fun z ↦
        outerChartRefModified ε (A z) (b z) i j * (finiteGraphWeight ε j * Yb z j)) e := by
      obtain ⟨c, U, hc, hU, he⟩ := h.modified hε hε₁ hη i j
      have hc₂ : |c| ≤ 2 := by
        rcases hc with rfl | ⟨-, rfl⟩
        · norm_num
        · split_ifs <;> norm_num
      have hw₀ : 0 ≤ finiteGraphWeight ε j := by unfold finiteGraphWeight; split_ifs <;> positivity
      have hw₁ : finiteGraphWeight ε j ≤ 1 := by
        unfold finiteGraphWeight
        split_ifs
        exacts [hε2, le_rfl]
      have h₁ : OuterChartRefTame J lam tau 1 M (2 * C) (fun z ↦ c * finiteGraphWeight ε j * Yb z j) e :=
        ((tY j).const_mul _).mono hone (mul_le_mul_of_nonneg_right (by
          rw [abs_mul, abs_of_nonneg hw₀]
          exact (mul_le_mul hc₂ hw₁ hw₀ zero_le_two).trans_eq (mul_one 2)) hC)
      have h₂ : OuterChartRefTame J lam tau 1 M K (fun z ↦
          ε ^ 2 * finiteGraphWeight ε j * (U z * Yb z j)) e :=
        (((hU.weaken hη₁).mul (tY j) hl ht hone le_rfl).const_mul _).mono hone
          (mul_le_of_le_one_left hK₀ (by
            rw [abs_of_nonneg (by positivity)]
            exact mul_le_one_of hε2 hw₀ hw₁))
      refine (h₁.add h₂ hl ht).congr ?_
      filter_upwards [he] with z hz
      rw [hz]
      ring
    have h₁ := OuterChartRefTame.sum Finset.univ hone hl ht fun j _ ↦ hterm j
    rw [Finset.card_univ, Fintype.card_fin] at h₁
    refine (h₁.mono hone (le_of_eq (by push_cast; ring))).congr (Eventually.of_forall fun z ↦ ?_)
    simp only [Matrix.mulVec, dotProduct, finiteGraphJ, Matrix.diagonal_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have hw : ε ^ 4 * (finiteGraphWeight ε 0)⁻¹ = ε ^ 2 := by
    simp only [finiteGraphWeight, ite_true]
    field_simp
  have hsucc (i : Fin 5) : outgoingPotentialWeight ε i.succ = 1 := by
    unfold outgoingPotentialWeight
    exact ite_eq_right (Fin.succ_ne_zero i)
  have hzero : outgoingPotentialWeight ε 0 = ε := ite_eq_left rfl
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · -- The equation of the potential.
    refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun j ↦ ?_) j) j
    · exact h0.congr (Eventually.of_forall fun z ↦ mul_zero _)
    · refine (small td (by linarith only [hB, hC, hK₀]) (c := 1 / 2) (by norm_num)).congr
        (Eventually.of_forall fun z ↦ ?_)
      change outgoingPotentialWeight ε 0 * (outgoingPotentialWeight ε (Fin.succ 0))⁻¹ * (d z / (2 * ε)) = _
      rw [hzero, hsucc]
      field_simp
    · refine (small td (by linarith only [hB, hC, hK₀]) (c := -(ε ^ 2 / 2) * finiteGraphE0 j) ?_).congr
        (Eventually.of_forall fun z ↦ ?_)
      · have h₁ : |finiteGraphE0 j| ≤ 1 := by unfold finiteGraphE0; split_ifs <;> simp
        rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
        exact mul_le_one_of (by linarith only [hε2]) (abs_nonneg _) h₁
      · change outgoingPotentialWeight ε 0 * (outgoingPotentialWeight ε (Fin.succ (Fin.succ j)))⁻¹ *
          (-(d z / (2 * ε)) * (ε ^ 4 * (finiteGraphWeight ε 0)⁻¹) * finiteGraphE0 j) = _
        rw [hzero, hsucc, hw]
        field_simp
  refine Fin.cases ?_ (fun i ↦ ?_) i
  · -- The equation of the velocity.
    refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun j ↦ ?_) j) j
    · exact h0.congr (Eventually.of_forall fun z ↦ by
        change _ * (-(0 : ℝ)) = 0
        rw [neg_zero, mul_zero])
    · refine (small tc (by linarith only [hB, hC, hK₀]) (c := -1) (by norm_num)).congr
        (Eventually.of_forall fun z ↦ ?_)
      change outgoingPotentialWeight ε (Fin.succ 0) * (outgoingPotentialWeight ε (Fin.succ 0))⁻¹ *
        (-(c z - A z * ε ^ 4 * Yb z 0)) = _
      rw [hsucc]
      ring
    · refine (small tc (by linarith only [hB, hC, hK₀]) (c := ε ^ 2 * finiteGraphE0 j) ?_).congr
        (Eventually.of_forall fun z ↦ ?_)
      · have h₁ : |finiteGraphE0 j| ≤ 1 := by unfold finiteGraphE0; split_ifs <;> simp
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_one_of hε2 (abs_nonneg _) h₁
      · change outgoingPotentialWeight ε (Fin.succ 0) * (outgoingPotentialWeight ε (Fin.succ (Fin.succ j)))⁻¹ *
          finiteGraphSourceVector ε (ε ^ 4) (c z - A z * ε ^ 4 * Yb z 0) 0 j = _
        rw [hsucc, hsucc, finiteGraphSourceVector, finiteGraphJInv, Matrix.mulVec_diagonal]
        refine Fin.cases ?_ (fun j ↦ ?_) j
        · simp [finiteGraphWeight, finiteGraphE0]
          field_simp
        · simp [finiteGraphE0]
  · -- The equations of the gradient.
    refine Fin.cases ?_ (fun j ↦ Fin.cases ?_ (fun j ↦ ?_) j) j
    · exact h0.congr (Eventually.of_forall fun z ↦ mul_zero _)
    · refine (small (tn i) (by linarith only [hB, hC, hK₀]) (c := 1) (by norm_num)).congr
        (Eventually.of_forall fun z ↦ ?_)
      change outgoingPotentialWeight ε (Fin.succ (Fin.succ i)) * (outgoingPotentialWeight ε (Fin.succ 0))⁻¹ *
        (outerChartRefModified ε (A z) (b z) *ᵥ (finiteGraphJ ε *ᵥ Yb z)) i = _
      rw [hsucc, hsucc]
      ring
    · refine (small (tn i) (by linarith only [hB, hC, hK₀]) (c := -(ε ^ 2) * finiteGraphE0 j) ?_).congr
        (Eventually.of_forall fun z ↦ ?_)
      · have h₁ : |finiteGraphE0 j| ≤ 1 := by unfold finiteGraphE0; split_ifs <;> simp
        rw [abs_mul, abs_neg, abs_of_nonneg (by positivity)]
        exact mul_le_one_of hε2 (abs_nonneg _) h₁
      · change outgoingPotentialWeight ε (Fin.succ (Fin.succ i)) *
          (outgoingPotentialWeight ε (Fin.succ (Fin.succ j)))⁻¹ *
            (-(outerChartRefModified ε (A z) (b z) *ᵥ (finiteGraphJ ε *ᵥ Yb z)) i *
              (ε ^ 4 * (finiteGraphWeight ε 0)⁻¹) * finiteGraphE0 j) = _
        rw [hsucc, hsucc, hw]
        ring

end NLW
