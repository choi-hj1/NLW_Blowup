module

public import NLW.Acoustic.VanishCloseFixedRowsSigned
public import NLW.Acoustic.VanishCloseFixedRowsTransfer
public import NLW.Acoustic.VanishClosePositiveBasic

import all NLW.Acoustic.VanishCloseRowsEvolution
import all NLW.Scalar.AdjointCoercivity
import all NLW.Scalar.AdjointEnergy
import all NLW.Scalar.AdjointPair
import NLW.Acoustic.VanishCloseFixedRowsFields
import NLW.Acoustic.VanishCloseFixedRowsLinear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two pairs of a test on its slices

Lemma 8.8. For one test `v` the estimate between the pair `(root (χ v̂), χ (D v)^)` and the basic
pair `(Λ v̂, Π₁ (D v)^)` holds on each slice, given a transfer bound and good slices, with an error
given by the slices of five scalar fields. The metric root is square integrable in space and time.

* `FixedRowsGoodSlice`: a slice on which the metric is close to a smooth one.
* `fixedRowsSignedError`: the error.
* `memLp_fixedRowsSignedRoot`: the metric root.
* `fixedRows_signed_slice_le`: the estimate.
-/

public section

noncomputable section

open Function MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "Λ" => (scalarBracketFrequency : Space → ℝ)
local notation "σ₁" => (fun t : ℝ ↦ Real.smoothTransition (t - 1))

/-- The metric on the slice at time `t` is smooth and elliptic, equal to the identity for `‖y‖ ≥ r`, with
eight derivatives bounded by `L`, and at distance `ε` of `b (p, ·)` with eight derivatives. -/
@[expose] def FixedRowsGoodSlice (κ r L ε : ℝ) (b : WeylPhaseAmbient × Space → Space →L[ℝ] Space)
    (p : WeylPhaseAmbient) (g : Fin 3 → Fin 3 → CT → ℝ) (t : ℝ) : Prop :=
  ∃ G : Space → Space →L[ℝ] Space,
    (∀ i j y, g i j (scalarSliceMap t y) = G y (EuclideanSpace.single j 1) i) ∧ ContDiff ℝ ∞ G ∧
      FixedRowsJets L G ∧ (∀ y, r ≤ ‖y‖ → G y = ContinuousLinearMap.id ℝ Space) ∧
      (∀ y v, κ / 2 * ‖v‖ ^ 2 ≤ ⟪G y v, v⟫_ℝ) ∧ FixedRowsJets ε fun y ↦ G y - b (p, y)

/-- The displacement at low frequencies. -/
@[expose] def fixedRowsLowBracket (H : ℝ → ℝ) (v : CT → ℂ) (z : ST) : ℂ :=
  (1 - graphJoinSignedCutoff (H z.1) z.2) • rowsBracketField v z

/-- The velocity at intermediate frequencies. -/
@[expose] def fixedRowsGateVelocity (α : ℝ) (H : ℝ → ℝ) (D : Fin 3 → CT → ℝ) (v : CT → ℂ) (z : ST) : ℂ :=
  fixedRowsGate α (H z.1 * Λ z.2) • scalarSpatialFourier (scalarTransport D v) z

/-- The error of the comparison of the two pairs on a slice. -/
@[expose] def fixedRowsSignedError (C C' ε h α : ℝ) (H : ℝ → ℝ) (D : Fin 3 → CT → ℝ) (v : CT → ℂ)
    (t : ℝ) : ℝ :=
  C * (‖rowsSlice (scalarSpatialFourier v) t‖ + ‖rowsSlice (fixedRowsLowBracket H v) t‖ +
      ‖rowsSlice (fixedRowsGateVelocity α H D v) t‖) +
    (C * ε + C' * h) * ‖rowsSlice (rowsBracketField v) t‖ +
    C * h * ‖rowsSlice (scalarSpatialFourier (scalarTransport D v)) t‖

section Slices

variable {D : Fin 3 → CT → ℝ} {v : CT → ℂ}

/-- Every slice of the scalar fields is measurable and square integrable. -/
theorem memLp_fixedRows_signed_slices (hD : ∀ i, ContDiff ℝ ∞ (D i)) (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport v) (t : ℝ) :
    (Measurable (fun x ↦ scalarSpatialFourier v (t, x)) ∧
        MemLp (fun x ↦ scalarSpatialFourier v (t, x)) 2 volume) ∧
      MemLp (fun x ↦ Λ x • scalarSpatialFourier v (t, x)) 2 volume ∧
      Measurable (fun x ↦ scalarSpatialFourier (scalarTransport D v) (t, x)) ∧
        MemLp (fun x ↦ scalarSpatialFourier (scalarTransport D v) (t, x)) 2 volume := by
  have hT : IsTest (scalarTransport D v) := isTest_transport hD ⟨hv, hc⟩
  have h₁ {u : CT → ℂ} (hu : IsTest u) : Measurable (fun x ↦ scalarSpatialFourier u (t, x)) ∧
      MemLp (fun x ↦ scalarSpatialFourier u (t, x)) 2 volume := by
    refine ⟨(exists_fixedRows_slice_decay hu.1 hu.2).1 t, ?_⟩
    have h := memLp_rowsWeighted_slice (m := fun _ _ ↦ (1 : ℝ)) measurable_const (t := t) (C := 1)
      (fun x ↦ by
        rw [abs_one, one_mul]
        exact one_le_japaneseBracket x) hu.1 hu.2
    refine h.ae_eq (.of_forall fun x ↦ ?_)
    rw [rowsWeighted, one_smul]
  refine ⟨h₁ ⟨hv, hc⟩, ?_, h₁ hT⟩
  exact memLp_rowsWeighted_slice (m := fun _ x ↦ Λ x) rowsMultiplier_bracket.measurable (t := t)
    (C := 2 * Real.pi) (fun x ↦ by
      rw [abs_of_pos (fixedRows_bracket_pos x)]
      exact fixedRows_bracket_le_two_pi x) hv hc

/-- A slice with a bounded measurable factor. -/
theorem memLp_fixedRows_smul_slice {f : Space → ℂ} (hf : MemLp f 2 volume) {m : Space → ℝ}
    (hm : Measurable m) (hm₁ : ∀ x, m x ∈ Icc (0 : ℝ) 1) : MemLp (fun x ↦ m x • f x) 2 volume := by
  refine hf.of_le_mul (c := 1) (hm.aestronglyMeasurable.smul hf.aestronglyMeasurable)
    (.of_forall fun x ↦ ?_)
  rw [norm_smul, Real.norm_of_nonneg (hm₁ x).1]
  exact mul_le_mul_of_nonneg_right (hm₁ x).2 (norm_nonneg _)

theorem fixedRowsLe_rowsSlice {f : ST → ℂ} {t : ℝ} (hf : MemLp (fun x ↦ f (t, x)) 2 volume) :
    FixedRowsLe (fun x ↦ f (t, x)) ‖rowsSlice f t‖ := ⟨hf, (norm_rowsSlice_eq f t).ge⟩

end Slices

variable {κ r L : ℝ} {b : WeylPhaseAmbient × Space → Space →L[ℝ] Space}

/-- The metric root of the displacement is square integrable, on every slice and in space and time,
with the bound of `w` and of `Λ w`. -/
theorem memLp_fixedRowsSignedRoot (hκ : 0 < κ) (hκ₁ : κ ≤ 1) (r L : ℝ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {H : ℝ → ℝ}, Measurable H → ∀ {g : Fin 3 → Fin 3 → CT → ℝ}, (∀ i j, ContDiff ℝ ∞ (g i j)) →
      ∀ {v : CT → ℂ}, ContDiff ℝ ∞ v → HasCompactSupport v →
      (∀ t, (∀ y : Fin 3 → ℝ, (t, y) ∉ tsupport v) ∨
        ∃ (ε : ℝ) (b : WeylPhaseAmbient × Space → Space →L[ℝ] Space) (p : WeylPhaseAmbient),
          FixedRowsGoodSlice κ r L ε b p g t) →
      Measurable (fixedRowsSignedRoot H g v) ∧
        (∀ t, MemLp (fun x ↦ fixedRowsSignedRoot H g v (t, x)) 2 volume) ∧
        MemLp (fixedRowsSignedRoot H g v) 2 MST ∧
          lpNorm (fixedRowsSignedRoot H g v) 2 MST ≤ C * (scalarL2Norm v + adjointBracketNorm v) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_fixedRowsRootShift_bounds hκ hκ₁ r L
  have hm := fixedRowsMass_nonneg
  have hπ := Real.pi_pos
  let C := fixedRowsMass * (Real.pi * C₁) + (1 + fixedRowsMass * C₁)
  have hC : 0 ≤ C := by positivity
  refine ⟨C, hC, fun {H} hH {g} hg {v} hv hc hgood ↦ ?_⟩
  have hF := measurable_fixedRowsSignedRoot hH (fun i j ↦ (hg i j).continuous) hv.continuous
  obtain ⟨⟨fm, f₂, fn⟩, ⟨Xm, X₂, Xn⟩, -⟩ := memLp_fixedRows_signed_fields (δ := 0) (h := 1)
    (D := fun _ _ ↦ 0) one_pos (fun _ ↦ contDiff_const) hv hc 1
  obtain ⟨s₁, n₁⟩ := memLp_rowsSlice fm f₂
  obtain ⟨s₂, n₂⟩ := memLp_rowsSlice Xm X₂
  let k (t : ℝ) : ℝ := C * (‖rowsSlice (scalarSpatialFourier v) t‖ + ‖rowsSlice (rowsBracketField v) t‖)
  have hk₀ (t : ℝ) : 0 ≤ k t := mul_nonneg hC (add_nonneg (norm_nonneg _) (norm_nonneg _))
  have hsl (t : ℝ) : FixedRowsLe (fun x ↦ fixedRowsSignedRoot H g v (t, x)) (k t) := by
    rcases hgood t with ht | ⟨ε, b, p, G, hG₁, -, hG₃, hG₄, hG₅, -⟩
    · have h₀ (x : Space) := (fixedRowsSigned_eq_zero (H := H) (g := g) (D := fun _ _ ↦ 0) ht x).2.2.1
      simp only [h₀]
      exact ⟨MemLp.zero, (lpNorm_zero (E := ℂ) 2 (volume : Measure Space)).le.trans (hk₀ t)⟩
    · obtain ⟨⟨wm, w₂⟩, w₃, -⟩ := memLp_fixedRows_signed_slices (D := fun _ _ ↦ 0)
        (fun _ ↦ contDiff_const) hv hc t
      obtain ⟨-, A, hA⟩ := exists_fixedRows_slice_decay hv hc
      have hdec (x : Space) : J x * ‖scalarSpatialFourier v (t, x)‖ ≤ A :=
        (mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_japaneseBracket x) (by norm_num))
          (norm_nonneg _)).trans (hA t x).1
      refine (fixedRowsLe_signedRoot hκ hκ₁ hG₁ hG₅ (h₁ G hG₃ hG₄ hG₅).1 (H := H t) wm hdec
        (fixedRowsLe_rowsSlice w₂) (fixedRowsLe_rowsSlice (f := rowsBracketField v) w₃)).mono ?_
      have e₁ := norm_nonneg (rowsSlice (scalarSpatialFourier v) t)
      have e₂ := norm_nonneg (rowsSlice (rowsBracketField v) t)
      have e₃ : 0 ≤ fixedRowsMass * (Real.pi * C₁) := by positivity
      have e₄ : 0 ≤ 1 + fixedRowsMass * C₁ := by positivity
      have e₅ := mul_nonneg e₄ e₁
      have e₆ := mul_nonneg e₃ e₂
      simp only [k, C]
      linarith
  have hk : MemLp k 2 volume := (s₁.norm.add s₂.norm).const_mul C
  obtain ⟨h₂, h₃⟩ := memLp_of_fixedRows_slices hF hk hsl
  refine ⟨hF, fun t ↦ (hsl t).1, h₂, h₃.trans ?_⟩
  change lpNorm (C • ((fun t ↦ ‖rowsSlice (scalarSpatialFourier v) t‖) +
    fun t ↦ ‖rowsSlice (rowsBracketField v) t‖)) 2 volume ≤ _
  rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hC]
  refine mul_le_mul_of_nonneg_left ((lpNorm_add_le s₁.norm (by norm_num)).trans ?_) hC
  rw [lpNorm_norm s₁.aestronglyMeasurable, lpNorm_norm s₂.aestronglyMeasurable, n₁, n₂, fn, Xn]

/-- Lemma 8.8: the comparison of the operators on the slices of the two pairs. -/
theorem fixedRows_signed_slice_le {outer c₁ η C C' ε : ℝ} {ho : 0 < outer}
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {F : Fin 3 → ℕ → ℕ → WeylTestAmbient → ℝ}
    (hT : FixedRowsTransferBound ho B κ r L c₁ η C C' b F) (hC : 0 ≤ C) (hC' : 0 ≤ C') (hε : 0 ≤ ε)
    {h δ : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 ≤ δ) {p : WeylPhaseAmbient} (hp : p ∈ weylPhaseTorus)
    {D : Fin 3 → CT → ℝ} (hD : ∀ i, ContDiff ℝ ∞ (D i)) {g : Fin 3 → Fin 3 → CT → ℝ}
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) {v : CT → ℂ} (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v)
    {t : ℝ} (ht : 0 ≤ t)
    (hroot : MemLp (fun x ↦ fixedRowsSignedRoot (carrierScale h δ) g v (t, x)) 2 volume)
    (hgood : (∀ y : Fin 3 → ℝ, (t, y) ∉ tsupport v) ∨ FixedRowsGoodSlice κ r L ε b p g t) :
    let H := carrierScale h δ
    ∀ l, ∀ n ≤ 2, ∀ m ≤ 1, ∀ j : Fin 2,
      ‖fixedRowsOperator (fixedRowsAmplitude ho B (F l n (m + fixedRowsPower j)) p (H t))
          (rowsSlice (![fixedRowsSignedRoot H g v, fixedRowsSignedVelocity H D v] j) t) -
        fixedRowsOperator (fixedRowsAmplitude ho B (F l n m) p (H t))
          (rowsSlice (![rowsBracketField v, vanishClosePositiveTransport η H D v] j) t)‖ ≤
        fixedRowsSignedError C C' ε h (c₁ / 4) H D v t := by
  intro H l n hn m hm j
  have hH := carrierScale_mem_Icc hh.le hδ ht
  have hHp : 0 < H t := scale_pos hh δ t
  have hE₀ : 0 ≤ fixedRowsSignedError C C' ε h (c₁ / 4) H D v t := by
    unfold fixedRowsSignedError
    positivity
  rcases hgood with hout | ⟨G, hG₁, hG₂, hG₃, hG₄, hG₅, hG₆⟩
  · have h₀ (x : Space) := fixedRowsSigned_eq_zero (H := H) (g := g) (D := D) hout x
    have h₁ : rowsSlice (![fixedRowsSignedRoot H g v, fixedRowsSignedVelocity H D v] j) t = 0 := by
      fin_cases j
      · exact rowsSlice_eq_zero fun x ↦ (h₀ x).2.2.1
      · exact rowsSlice_eq_zero fun x ↦ (h₀ x).2.2.2
    have h₂ : rowsSlice (![rowsBracketField v, vanishClosePositiveTransport η H D v] j) t = 0 := by
      fin_cases j
      · exact rowsSlice_eq_zero fun x ↦ by
          change Λ x • scalarSpatialFourier v (t, x) = 0
          rw [(h₀ x).1, smul_zero]
      · exact rowsSlice_eq_zero fun x ↦ by
          change _ • scalarSpatialFourier (scalarTransport D v) (t, x) = 0
          rw [(h₀ x).2.1, smul_zero]
    rw [h₁, h₂, map_zero, map_zero, sub_zero, norm_zero]
    exact hE₀
  · obtain ⟨⟨wm, w₂⟩, w₃, Tm, T₂⟩ := memLp_fixedRows_signed_slices hD hv hc t
    obtain ⟨-, A, hA⟩ := exists_fixedRows_slice_decay hv hc
    have hdec (x : Space) : J x * ‖scalarSpatialFourier v (t, x)‖ ≤ A :=
      (mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_japaneseBracket x) (by norm_num))
        (norm_nonneg _)).trans (hA t x).1
    have hχm := measurable_graphJoinSignedCutoff (H t)
    have hχ := graphJoinSignedCutoff_mem_Icc (H t)
    have l₃ : MemLp (fun x ↦ (1 - graphJoinSignedCutoff (H t) x) •
        (Λ x • scalarSpatialFourier v (t, x))) 2 volume :=
      memLp_fixedRows_smul_slice w₃ (measurable_const.sub hχm) fun x ↦
        ⟨sub_nonneg.mpr (hχ x).2, sub_le_self 1 (hχ x).1⟩
    have l₅ : MemLp (fun x ↦ fixedRowsGate (c₁ / 4) (H t * Λ x) •
        scalarSpatialFourier (scalarTransport D v) (t, x)) 2 volume :=
      memLp_fixedRows_smul_slice T₂ ((contDiff_fixedRowsGate _).continuous.measurable.comp
        (measurable_fixedRows_bracket.const_mul _)) fun x ↦ fixedRowsGate_mem _ _
    have hZm : Measurable fun x ↦ fixedRowsSignedRoot H g v (t, x) :=
      (measurable_fixedRowsSignedRoot (scale_continuous h δ).measurable
        (fun i j ↦ (hg i j).continuous) hv.continuous).comp measurable_prodMk_left
    have u₀ : rowsSlice (rowsBracketField v) t =ᵐ[volume]
        fun x ↦ Λ x • scalarSpatialFourier v (t, x) := rowsSlice_ae w₃
    have hP : MemLp (fun x ↦ carrierP σ₁ (H t / η) x • scalarSpatialFourier (scalarTransport D v) (t, x))
        2 volume := memLp_fixedRows_smul_slice T₂ (measurable_fixedRows_cutoff (H t) η)
      fun x ↦ fixedRows_cutoff_mem (H t) η x
    have u₁ : rowsSlice (vanishClosePositiveTransport η H D v) t =ᵐ[volume]
        fun x ↦ carrierP σ₁ (H t / η) x • scalarSpatialFourier (scalarTransport D v) (t, x) :=
      rowsSlice_ae hP
    have u'₁ : rowsSlice (fixedRowsSignedVelocity H D v) t =ᵐ[volume]
        fun x ↦ graphJoinSignedCutoff (H t) x • scalarSpatialFourier (scalarTransport D v) (t, x) :=
      rowsSlice_ae (memLp_fixedRows_smul_slice T₂ hχm hχ)
    have u'₀ : rowsSlice (fixedRowsSignedRoot H g v) t =ᵐ[volume]
        fun x ↦ fixedRowsSignedRoot H g v (t, x) := rowsSlice_ae hroot
    have a₁ := fixedRowsLe_rowsSlice (f := scalarSpatialFourier v) w₂
    have a₂ := fixedRowsLe_rowsSlice (f := rowsBracketField v) w₃
    have a₃ := fixedRowsLe_rowsSlice (f := fixedRowsLowBracket H v) l₃
    have a₄ := fixedRowsLe_rowsSlice (f := scalarSpatialFourier (scalarTransport D v)) T₂
    have a₅ := fixedRowsLe_rowsSlice (f := fixedRowsGateVelocity (c₁ / 4) H D v) l₅
    have hmain := hT (H t) ⟨hHp, hH.2.trans hh₁⟩ p hp G ε hG₂ hG₃ hG₄ hG₅ hG₆
      (fun i j y ↦ g i j (scalarSliceMap t y)) hG₁ (fun x ↦ scalarSpatialFourier v (t, x))
      (fun x ↦ scalarSpatialFourier (scalarTransport D v) (t, x)) A _ _ _ _ _ wm hdec a₁ a₂ a₃ hZm Tm a₄
      a₅ (fun j ↦ rowsSlice (![rowsBracketField v, vanishClosePositiveTransport η H D v] j) t)
      (fun j ↦ rowsSlice (![fixedRowsSignedRoot H g v, fixedRowsSignedVelocity H D v] j) t)
      u₀ u₁ u'₀ u'₁ l n hn m hm j
    refine hmain.trans ?_
    unfold fixedRowsSignedError
    have e₂ := norm_nonneg (rowsSlice (rowsBracketField v) t)
    have e₄ := norm_nonneg (rowsSlice (scalarSpatialFourier (scalarTransport D v)) t)
    have hHh : H t ≤ h := hH.2
    gcongr

end NLW
