module

public import NLW.Acoustic.VanishCloseFixedRowsLowLimit
public import NLW.Acoustic.VanishCloseFixedRowsLowSlice
public import NLW.Acoustic.VanishCloseFixedRowsRoot
public import NLW.Acoustic.GraphJoinRealizedSigned
public import NLW.Scalar.GraphMetricGradientSaturation

import all NLW.Acoustic.GraphJoinRealizedSigned
import all NLW.Acoustic.VanishCloseRowsEvolution
import all NLW.Scalar.AdjointCoercivity
import all NLW.Scalar.AdjointEnergy
import all NLW.Scalar.AdjointPair
import all NLW.Scalar.TerminalProduct
import NLW.Acoustic.VanishCloseFixedRowsCutoffs
import NLW.Acoustic.VanishCloseFixedRowsLinear
import NLW.Acoustic.VanishCloseFixedRowsRootSlice
import NLW.Scalar.AdjointCarrierCycles
import NLW.Scalar.PositiveVelocityTightness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The pair of the failure sequence

Lemma 8.8, and Section 8.11: the pair of fields of the failure sequence consists of the metric root
of the displacement at `H Λ ≳ 1` and of the velocity at the same frequencies.

* `fixedRowsSignedRoot`, `fixedRowsSignedVelocity`: the two fields.
* `memLp_of_fixedRows_slices`: square integrability from the slices.
* `fixedRowsLe_signedRoot`: the bound of the metric root on a slice.
* `memLp_fixedRows_signed_fields`: the scalar fields which control the comparison with the basic pair.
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

/-- The metric root of the displacement at frequencies `H Λ ≳ 1`. -/
@[expose] def fixedRowsSignedRoot (H : ℝ → ℝ) (g : Fin 3 → Fin 3 → CT → ℝ) (v : CT → ℂ) (z : ST) : ℂ :=
  weylFourierOp (volume + Measure.dirac 0)
    (graphMetricRootShift fun i j y ↦ g i j (scalarSliceMap z.1 y))
    (fun ξ ↦ graphJoinSignedCutoff (H z.1) ξ • scalarSpatialFourier v (z.1, ξ)) z.2

/-- The velocity at frequencies `H Λ ≳ 1`. -/
@[expose] def fixedRowsSignedVelocity (H : ℝ → ℝ) (D : Fin 3 → CT → ℝ) (v : CT → ℂ) (z : ST) : ℂ :=
  graphJoinSignedCutoff (H z.1) z.2 • scalarSpatialFourier (scalarTransport D v) z

/-- A measurable field whose slices have a square integrable bound is square integrable. -/
theorem memLp_of_fixedRows_slices {F : ST → ℂ} (hF : Measurable F) {k : ℝ → ℝ} (hk : MemLp k 2 volume)
    (h : ∀ t, FixedRowsLe (fun x ↦ F (t, x)) (k t)) :
    MemLp F 2 MST ∧ lpNorm F 2 MST ≤ lpNorm k 2 volume := by
  have hsq (t : ℝ) : ∫ x, ‖F (t, x)‖ ^ 2 = lpNorm (fun x ↦ F (t, x)) 2 volume ^ 2 :=
    (lpNorm_two_sq_eq_integral (h t).1.aestronglyMeasurable).symm
  have hm : Measurable fun z ↦ ‖F z‖ ^ 2 := hF.norm.pow_const 2
  have hF₂ : MemLp F 2 MST := by
    rw [← memLp_norm_iff hF.aestronglyMeasurable, memLp_two_iff_integrable_sq hF.norm.aestronglyMeasurable,
      integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨.of_forall fun t ↦ (h t).1.norm.integrable_sq, ?_⟩
    refine hk.integrable_sq.mono' (hm.norm.stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure Space))).aestronglyMeasurable (.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (integral_nonneg fun x ↦ norm_nonneg _)]
    simp only [Real.norm_of_nonneg (sq_nonneg _)]
    rw [hsq]
    exact pow_le_pow_left₀ lpNorm_nonneg (h t).2 2
  refine ⟨hF₂, ?_⟩
  rw [← (memLp_rowsSlice hF hF₂).2]
  refine (lpNorm_mono_real hk fun t ↦ ?_)
  rw [norm_rowsSlice_eq]
  exact (h t).2

variable {H : ℝ → ℝ} {D : Fin 3 → CT → ℝ} {g : Fin 3 → Fin 3 → CT → ℝ} {v : CT → ℂ}

theorem measurable_fixedRows_signedCutoff (hH : Measurable H) :
    Measurable fun z : ST ↦ graphJoinSignedCutoff (H z.1) z.2 :=
  continuous_graph_join_signed_cutoff.measurable.comp ((hH.comp measurable_fst).prodMk measurable_snd)

/-- The metric root is a measurable field. -/
theorem measurable_fixedRowsSignedRoot (hH : Measurable H) (hg : ∀ i j, Continuous (g i j))
    (hv : Continuous v) : Measurable (fixedRowsSignedRoot H g v) := by
  have hs : Continuous fun z : ST ↦ scalarSliceMap z.1 z.2 :=
    continuous_fst.prodMk ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).continuous.comp
      continuous_snd)
  exact measurable_timeWeylShiftIntegral (ν := volume + Measure.dirac 0)
    (q := fun p : ℝ × Space × Space ↦
      graphMetricRootShift (fun i j y ↦ g i j (scalarSliceMap p.1 y)) p.2.1 p.2.2)
    (u := fun z : ST ↦ graphJoinSignedCutoff (H z.1) z.2 • scalarSpatialFourier v z)
    (measurable_graphMetricRootShift_family (fun t i j y ↦ g i j (scalarSliceMap t y))
      fun i j ↦ ((hg i j).comp hs).measurable)
    ((measurable_fixedRows_signedCutoff hH).smul (measurable_scalarSpatialFourier hv))

/-- The slices outside of the support vanish. -/
theorem fixedRowsSigned_eq_zero {t : ℝ} (hout : ∀ y : Fin 3 → ℝ, (t, y) ∉ tsupport v) (x : Space) :
    scalarSpatialFourier v (t, x) = 0 ∧ scalarSpatialFourier (scalarTransport D v) (t, x) = 0 ∧
      fixedRowsSignedRoot H g v (t, x) = 0 ∧ fixedRowsSignedVelocity H D v (t, x) = 0 := by
  have h₁ (x : Space) := scalarSpatialFourier_eq_zero_of_slice (u := v) (t := t)
    (fun y ↦ image_eq_zero_of_notMem_tsupport (hout y)) x
  have h₂ (x : Space) := scalarSpatialFourier_eq_zero_of_slice (u := scalarTransport D v) (t := t)
    (fun y ↦ image_eq_zero_of_notMem_tsupport fun hy ↦ hout y (tsupport_scalarTransport_subset D v hy)) x
  refine ⟨h₁ x, h₂ x, ?_, ?_⟩
  · simp only [fixedRowsSignedRoot, h₁, smul_zero, weylFourierOp, mul_zero, integral_zero]
  · rw [fixedRowsSignedVelocity, h₂, smul_zero]

/-- The slice of the metric root. -/
theorem fixedRowsLe_signedRoot {κ C : ℝ} (hκ : 0 < κ) (hκ₁ : κ ≤ 1) {A : Space → Space →L[ℝ] Space}
    {G : Fin 3 → Fin 3 → Space → ℝ} (hG : ∀ i j y, G i j y = A y (EuclideanSpace.single j 1) i)
    (hA : ∀ y v, κ / 2 * ‖v‖ ^ 2 ≤ ⟪A y v, v⟫_ℝ) (hq : FixedRowsAmp C (fixedRowsRootShift κ A))
    {H : ℝ} {w : Space → ℂ} (hw : Measurable w) {B a₁ a₂ : ℝ} (hB : ∀ x, J x * ‖w x‖ ≤ B)
    (h₁ : FixedRowsLe w a₁) (h₂ : FixedRowsLe (fun x ↦ Λ x • w x) a₂) :
    FixedRowsLe (weylFourierOp (volume + Measure.dirac 0) (graphMetricRootShift G)
      fun x ↦ graphJoinSignedCutoff H x • w x)
      (fixedRowsMass * (Real.pi * C) * a₁ + (a₂ + fixedRowsMass * C * a₂)) := by
  have hχm := measurable_graphJoinSignedCutoff H
  have hn (u : Space → ℂ) (x : Space) : ‖graphJoinSignedCutoff H x • u x‖ ≤ 1 * ‖u x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (graphJoinSignedCutoff_mem_Icc H x).1]
    exact mul_le_mul_of_nonneg_right (graphJoinSignedCutoff_mem_Icc H x).2 (norm_nonneg _)
  have hf : Measurable fun x ↦ graphJoinSignedCutoff H x • w x := hχm.smul hw
  have hf₁ := h₁.of_norm_le hf.aestronglyMeasurable zero_le_one (hn w)
  have e₁ : (fun x ↦ (Λ x : ℂ) * (graphJoinSignedCutoff H x • w x)) =
      fun x ↦ graphJoinSignedCutoff H x • (Λ x • w x) := by
    funext x
    simp only [Complex.real_smul]
    ring
  have hm₂ : Measurable fun x ↦ graphJoinSignedCutoff H x • (Λ x • w x) :=
    hχm.smul (measurable_fixedRows_bracket.smul hw)
  have hf₂ := h₂.of_norm_le hm₂.aestronglyMeasurable zero_le_one (hn fun x ↦ Λ x • w x)
  rw [one_mul] at hf₁ hf₂
  have h₃ := fixedRows_metricRoot_sub_le hκ hκ₁ hG hA hq hf (B := B) (fun x ↦
    (mul_le_mul_of_nonneg_left ((hn w x).trans_eq (one_mul _)) (japaneseBracket_pos x).le).trans (hB x)) hf₁
  rw [e₁] at h₃
  refine (h₃.add (hf₂.add (hq.op_le hm₂ hf₂).2)).congr (.of_forall fun x ↦ ?_)
  dsimp only
  rw [show (Λ x : ℂ) * (graphJoinSignedCutoff H x • w x) = graphJoinSignedCutoff H x • (Λ x • w x) from
    congrFun e₁ x]
  exact sub_add_cancel _ _

/-- The scalar fields of the comparison are measurable and square integrable. The constant `α` is the
lower end of the intermediate frequencies. -/
theorem memLp_fixedRows_signed_fields {h δ : ℝ} (hh : 0 < h) (hD : ∀ i, ContDiff ℝ ∞ (D i))
    (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) (α : ℝ) :
    let H := carrierScale h δ
    (Measurable (scalarSpatialFourier v) ∧ MemLp (scalarSpatialFourier v) 2 MST ∧
        lpNorm (scalarSpatialFourier v) 2 MST = scalarL2Norm v) ∧
      (Measurable (rowsBracketField v) ∧ MemLp (rowsBracketField v) 2 MST ∧
        lpNorm (rowsBracketField v) 2 MST = adjointBracketNorm v) ∧
      (Measurable (fun z : ST ↦ (1 - graphJoinSignedCutoff (H z.1) z.2) • rowsBracketField v z) ∧
        MemLp (fun z : ST ↦ (1 - graphJoinSignedCutoff (H z.1) z.2) • rowsBracketField v z) 2 MST ∧
        lpNorm (fun z : ST ↦ (1 - graphJoinSignedCutoff (H z.1) z.2) • rowsBracketField v z) 2 MST ≤
          2 * adjointLowNorm H v) ∧
      (Measurable (scalarSpatialFourier (scalarTransport D v)) ∧
        MemLp (scalarSpatialFourier (scalarTransport D v)) 2 MST ∧
        lpNorm (scalarSpatialFourier (scalarTransport D v)) 2 MST = scalarL2Norm (scalarTransport D v)) ∧
      (Measurable (fun z : ST ↦ fixedRowsGate α (H z.1 * Λ z.2) •
          scalarSpatialFourier (scalarTransport D v) z) ∧
        MemLp (fun z : ST ↦ fixedRowsGate α (H z.1 * Λ z.2) •
          scalarSpatialFourier (scalarTransport D v) z) 2 MST) ∧
      Measurable (fixedRowsSignedVelocity H D v) ∧ MemLp (fixedRowsSignedVelocity H D v) 2 MST ∧
        lpNorm (fixedRowsSignedVelocity H D v) 2 MST ≤ scalarL2Norm (scalarTransport D v) := by
  intro H
  have hTv : IsTest (scalarTransport D v) := isTest_transport hD ⟨hv, hc⟩
  have hHm : Measurable H := (scale_continuous h δ).measurable
  have hF {u : CT → ℂ} (hu : IsTest u) : Measurable (scalarSpatialFourier u) ∧
      MemLp (scalarSpatialFourier u) 2 MST ∧ lpNorm (scalarSpatialFourier u) 2 MST = scalarL2Norm u := by
    have h₁ := memLp_scalarSpatialFourier_of_continuous hu.1.continuous hu.2
    exact ⟨h₁.1, h₁.2.2⟩
  have hb := scalarBracketFrequency_plancherel hv hc
  have hXm : Measurable (rowsBracketField v) :=
    rowsMultiplier_bracket.measurable.smul (hF ⟨hv, hc⟩).1
  have hχ := measurable_fixedRows_signedCutoff hHm
  obtain ⟨hG₁, -, hG₂⟩ := graph_join_signed_high_error (δ := δ) hh hv hc
  have eL : (fun z : ST ↦ (1 - graphJoinSignedCutoff (H z.1) z.2) • rowsBracketField v z) =
      rowsBracketField v - fun z : ST ↦ graphJoinSignedCutoff (H z.1) z.2 • rowsBracketField v z := by
    funext z
    rw [sub_smul, one_smul]
    rfl
  obtain ⟨hTm, hT₂, hTn⟩ := hF hTv
  have hg (s : ℝ) := fixedRowsGate_mem α s
  have hgm : Measurable fun z : ST ↦ fixedRowsGate α (H z.1 * Λ z.2) :=
    (contDiff_fixedRowsGate α).continuous.measurable.comp
      ((hHm.comp measurable_fst).mul rowsMultiplier_bracket.measurable)
  have hmul {m : ST → ℝ} (hm : Measurable m) (hm₁ : ∀ z, m z ∈ Icc (0 : ℝ) 1) :
      Measurable (fun z ↦ m z • scalarSpatialFourier (scalarTransport D v) z) ∧
        MemLp (fun z ↦ m z • scalarSpatialFourier (scalarTransport D v) z) 2 MST ∧
          lpNorm (fun z ↦ m z • scalarSpatialFourier (scalarTransport D v) z) 2 MST ≤
            scalarL2Norm (scalarTransport D v) := by
    have h₁ : Measurable (fun z ↦ m z • scalarSpatialFourier (scalarTransport D v) z) := hm.smul hTm
    have h₂ (z : ST) : ‖m z • scalarSpatialFourier (scalarTransport D v) z‖ ≤
        ‖scalarSpatialFourier (scalarTransport D v) z‖ := by
      rw [norm_smul, Real.norm_of_nonneg (hm₁ z).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hm₁ z).2
    refine ⟨h₁, hT₂.mono h₁.aestronglyMeasurable (.of_forall h₂), ?_⟩
    rw [← hTn, ← lpNorm_norm hT₂.aestronglyMeasurable]
    exact lpNorm_mono_real hT₂.norm h₂
  refine ⟨hF ⟨hv, hc⟩, ⟨hXm, hb.1, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨hTm, hT₂, hTn⟩, ⟨(hmul hgm fun z ↦ hg _).1,
    (hmul hgm fun z ↦ hg _).2.1⟩, hmul hχ fun z ↦ graphJoinSignedCutoff_mem_Icc _ _⟩
  · exact (scalarL2Norm_eq_lpNorm hb.1.aestronglyMeasurable).symm
  · exact (measurable_const.sub hχ).smul hXm
  · rw [eL]
    exact hb.1.sub hG₁
  · rw [eL]
    exact hG₂

end NLW
