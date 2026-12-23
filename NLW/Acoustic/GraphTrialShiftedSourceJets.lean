module

public import NLW.Acoustic.GraphTrialInverseNormalization
public import NLW.Oscillator.TrialProjectionRecursion
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Source jets for the shifted acoustic inverse

The interior source uses the hyperboloid cometric. The outer source uses
the conjugated null-coordinate normalization of the same physical forcing.
-/

public section

open Set Filter Function MeasureTheory ContinuousLinearMap InnerProductSpace
open scoped Topology ContDiff RealInnerProductSpace BigOperators

namespace NLW

local notation "Angles" => (ℝ × ℝ)
local notation "Slow" => (Angles × Space)
local notation "ST" => (ℝ × Space)

/-- Spatial similarity coordinates in the regular Cartesian hyperboloid chart. -/
@[expose] noncomputable def acousticHyperboloidToSimilarity (x : Space) : Space :=
  (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ • x

/-- The conversion to similarity coordinates is smooth through the axis. -/
theorem contDiff_acousticHyperboloidToSimilarity {m : ℕ∞ω} :
    ContDiff ℝ m acousticHyperboloidToSimilarity :=
  (((contDiff_const.add (contDiff_norm_sq ℝ)).sqrt (fun _ ↦ by positivity)).inv
    (fun _ ↦ by positivity)).smul contDiff_id

/-- The width in Cartesian hyperboloid coordinates, using the spatial
differential with both slow angles held fixed. -/
@[expose] noncomputable def acousticTrialInteriorWidth (g : Slow → ℝ) (z : Slow) : ℝ :=
  1 - ‖hyperboloidDualVector z.2 (gradient (fun x ↦ g (z.1, x)) z.2)‖ ^ 2

/-- The frozen graph slope in the hyperboloid chart, with clock direction
`Ω / ε`. -/
@[expose] noncomputable def acousticTrialInteriorSlope (Ω : Angles) (ε : ℝ)
    (g : Slow → ℝ) (z : Slow) : ℝ :=
  1 + fderiv ℝ g z (ε⁻¹ • Ω, 0)

/-- The uncut interior source for a physical forcing in similarity coordinates. -/
@[expose] noncomputable def acousticTrialInteriorSource (Ω : Angles) (ε : ℝ)
    (g F : Slow → ℝ) (z : Slow) : ℝ :=
  (acousticTrialInteriorWidth g z / acousticTrialInteriorSlope Ω ε g z) *
    F (z.1, acousticHyperboloidToSimilarity z.2)

/-- The actual source passed to the interior inverse. -/
@[expose] noncomputable def acousticTrialInteriorCutoffSource (Ω : Angles) (ε r₁ : ℝ)
    (r : Space → ℝ) (g F : Slow → ℝ) (z : Slow) : ℝ :=
  acousticDepartureCutoff r₁ (r z.2) * acousticTrialInteriorSource Ω ε g F z

/-- The cutoff source equals the uncut normalized forcing on an open
neighborhood extending past the initial section. -/
theorem acousticTrialInteriorCutoffSource_eventuallyEq
    {Ω : Angles} {ε r₁ : ℝ} {r : Space → ℝ} {g F : Slow → ℝ} {z : Slow}
    (hr : ContinuousAt r z.2) (hz : r z.2 < r₁ + 1 / 8) :
    acousticTrialInteriorCutoffSource Ω ε r₁ r g F =ᶠ[𝓝 z]
      acousticTrialInteriorSource Ω ε g F := by
  have h := (hr.comp continuous_snd.continuousAt).eventually (gt_mem_nhds hz)
  filter_upwards [h] with q hq
  change r q.2 < r₁ + 1 / 8 at hq
  rw [acousticTrialInteriorCutoffSource, acousticDepartureCutoff_eq_one hq.le, one_mul]

/-- The departure taper is smooth even for a radial coordinate that is
only smooth off its inner plateau. -/
theorem contDiffOn_acousticTrialDepartureCutoff {m : ℕ} {r₁ : ℝ} {r : Space → ℝ}
    {U : Set Space} (hr : ContinuousOn r U)
    (hs : ∀ x ∈ U, r₁ + 1 / 8 ≤ r x → ContDiffWithinAt ℝ (m : ℕ) r U x) :
    ContDiffOn ℝ (m : ℕ) (acousticDepartureCutoff r₁ ∘ r) U := by
  intro x hx
  by_cases h : r x < r₁ + 1 / 8
  · exact contDiffWithinAt_const.congr_of_eventuallyEq
      ((hr x hx).eventually (gt_mem_nhds h) |>.mono fun _ hy ↦
        acousticDepartureCutoff_eq_one hy.le)
      (acousticDepartureCutoff_eq_one h.le)
  · exact ((contDiff_acousticDepartureCutoff r₁).of_le (by simp)).contDiffAt.comp_contDiffWithinAt
      x (hs x hx (le_of_not_gt h))

private theorem acoustic_spatial_gradient_eq {g : Slow → ℝ} {z : Slow}
    (hg : DifferentiableAt ℝ g z) :
    gradient (fun x ↦ g (z.1, x)) z.2 =
      (InnerProductSpace.toDual ℝ Space).symm
        (fderiv ℝ g z ∘L (ContinuousLinearMap.inr ℝ Angles Space)) := by
  have h := hg.hasFDerivAt.comp z.2
    ((hasFDerivAt_const z.1 z.2).prodMk (hasFDerivAt_id z.2))
  have hd : HasFDerivAt (fun x ↦ g (z.1, x)) _ z.2 := h
  rw [gradient, hd.fderiv]
  rfl

/-- One derivative of the frozen graph supplies the entire requested
regularity of the Cartesian width and slope. -/
theorem contDiffOn_acousticTrialInterior_normalization {m : ℕ} {Ω : Angles} {ε : ℝ}
    {g : Slow → ℝ} {U : Set Slow} (hU : IsOpen U)
    (hg : ContDiffOn ℝ (m + 1 : ℕ) g U)
    (hw : ∀ z ∈ U, acousticTrialInteriorSlope Ω ε g z ≠ 0) :
    ContDiffOn ℝ (m : ℕ)
      (fun z ↦ acousticTrialInteriorWidth g z / acousticTrialInteriorSlope Ω ε g z) U := by
  have hD := hg.fderiv_of_isOpen (m := (m : ℕ∞ω)) hU (by exact_mod_cast le_rfl)
  have hG : ContDiffOn ℝ (m : ℕ) (fun z : Slow ↦
      gradient (fun x ↦ g (z.1, x)) z.2) U := by
    let R := (InnerProductSpace.toDual ℝ Space).symm
    let M := ContinuousLinearMap.compL ℝ Space Slow ℝ
    have hM : ContDiffOn ℝ (m : ℕ) (fun z : Slow ↦
        fderiv ℝ g z ∘L (ContinuousLinearMap.inr ℝ Angles Space)) U :=
      (M.contDiff.comp_contDiffOn hD).clm_apply contDiffOn_const
    refine (R.toContinuousLinearEquiv.contDiff.comp_contDiffOn hM).congr ?_
    intro z hz
    exact acoustic_spatial_gradient_eq
      ((hg.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp))
  have hW : ContDiffOn ℝ (m : ℕ) (acousticTrialInteriorWidth g) U := by
    have hQ := (hG.norm_sq (𝕜 := ℝ)).add ((hG.inner (𝕜 := ℝ) contDiffOn_snd).pow 2)
    refine ((contDiffOn_const (c := (1 : ℝ))).sub hQ).congr ?_
    intro z _
    simp only [acousticTrialInteriorWidth, norm_hyperboloidDualVector_sq]
  have hS : ContDiffOn ℝ (m : ℕ) (acousticTrialInteriorSlope Ω ε g) U :=
    contDiffOn_const.add (hD.clm_apply contDiffOn_const)
  exact hW.div hS hw

/-- The uncut outer continuation source in the translated outer chart.
The map `T` evaluates the physical forcing in similarity coordinates. -/
@[expose] noncomputable def acousticTrialOuterSource {A : Type*}
    (α L ε : ℝ) (d κ : ℝ → ℝ)
    (j : (Angles × ℝ × A) → ScaledAcousticJet)
    (T : (Angles × ℝ × A) → Slow) (F : Slow → ℝ) (z : Angles × ℝ × A) : ℝ :=
  (d z.2.1 * ε ^ 2 / 4) * (α * (j z).numerator α L (κ z.2.1) / (j z).slope α) * F (T z)

/-- The continuation source agrees exactly with the transfer of the
normalized interior source wherever the two overlap charts agree. -/
theorem acousticTrialOuterSource_eq_ballToOuterSource
    {α L ε : ℝ} (Ω : Angles) (x ξ H d κ σ : ℝ → ℝ)
    (j : (Angles × ℝ × Space) → ScaledAcousticJet)
    (T : (Angles × ℝ × Space) → Slow) (F : Slow → ℝ)
    (z : Angles × ℝ × Space)
    (hx : x (ξ z.2.1) = z.2.1) (hκ : κ z.2.1 ≠ 0)
    (hσ : σ z.2.1 ^ 2 = κ z.2.1 * ScaledAcousticJet.angularCoeff α L (κ z.2.1)) :
    let b := acousticOuterToBallChart Ω ε ξ H
    acousticTrialOuterSource α L ε d κ (j ∘ b) (T ∘ b) F z =
      acousticBallToOuterSource Ω ε ξ H d κ
        (fun u ↦ (seedSpacelike (acousticOverlapBallFirst α (κ (x u.2.1)) (σ (x u.2.1)) (j u)) /
          seedSlope (acousticOverlapBallFirst α (κ (x u.2.1)) (σ (x u.2.1)) (j u))) *
          F (T u)) z := by
  exact (acoustic_inverse_physicalSource_overlap Ω x ξ H d κ σ j (F ∘ T) z hx hκ hσ).symm


section ChartBounds

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem periodic_iteratedFDeriv {f : Angles × E → ℝ} {p : Angles × E}
    (hp : Periodic f p) (j : ℕ) : Periodic (iteratedFDeriv ℝ j f) p := by
  intro x
  rw [← iteratedFDeriv_comp_add_right]
  exact congrFun (congrArg (iteratedFDeriv ℝ j) (funext hp)) x

private theorem bound_periodic_jets_on_cell {L₁ L₂ B : ℝ} {S : Set E} {k : ℕ}
    (h₁ : 0 < L₁) (h₂ : 0 < L₂) {f : Angles × E → ℝ}
    (hp₁ : Periodic f ((L₁, 0), 0)) (hp₂ : Periodic f ((0, L₂), 0))
    (hb : ∀ z ∈ (Icc 0 L₁ ×ˢ Icc 0 L₂) ×ˢ S, ∀ j ≤ k,
      ‖iteratedFDeriv ℝ j f z‖ ≤ B) :
    ∀ z ∈ univ ×ˢ S, ∀ j ≤ k, ‖iteratedFDeriv ℝ j f z‖ ≤ B := by
  have reduce (L t : ℝ) (hL : 0 < L) : t - ⌊t / L⌋ * L ∈ Icc 0 L := by
    have ha := (le_div_iff₀ hL).mp (Int.floor_le (t / L))
    have hb := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (t / L))
    constructor <;> linarith only [ha, hb]
  intro z hz j hj
  let a := ⌊z.1.1 / L₁⌋
  let b := ⌊z.1.2 / L₂⌋
  let y : Angles × E := ((z.1.1 - a * L₁, z.1.2 - b * L₂), z.2)
  have hy : y ∈ (Icc 0 L₁ ×ˢ Icc 0 L₂) ×ˢ S :=
    ⟨⟨reduce L₁ z.1.1 h₁, reduce L₂ z.1.2 h₂⟩, hz.2⟩
  have he : y = z - a • ((L₁, 0), 0) - b • ((0, L₂), 0) := by
    rcases z with ⟨⟨u, v⟩, x⟩
    simp [y, Prod.sub_def, zsmul_eq_mul]
  rw [← (periodic_iteratedFDeriv hp₁ j).sub_zsmul_eq (x := z) a,
    ← (periodic_iteratedFDeriv hp₂ j).sub_zsmul_eq (x := z - a • ((L₁, 0), 0)) b, ← he]
  exact hb y hy j hj

/-- A fixed finite-regularity normalization and smooth chart map preserve
the forcing order. The constant is obtained on one compact cell and the
same bound holds on the whole two-angle cover. -/
theorem exists_acousticTrial_periodic_chart_source_bound (k : ℕ)
    {L₁ L₂ : ℝ} (h₁ : 0 < L₁) (h₂ : 0 < L₂)
    {V S : Set E} (hV : IsOpen V) (hS : IsCompact S) (hSV : S ⊆ V)
    {T : Angles × E → Slow} {w : Angles × E → ℝ}
    (hT : ContDiffOn ℝ ∞ T (univ ×ˢ V))
    (hw : ContDiffOn ℝ (k : ℕ) w (univ ×ˢ V))
    (hw₁ : Periodic w ((L₁, 0), 0)) (hw₂ : Periodic w ((0, L₂), 0))
    (hT₁ : ∀ z, T (z + ((L₁, 0), 0)) = T z + ((L₁, 0), 0))
    (hT₂ : ∀ z, T (z + ((0, L₂), 0)) = T z + ((0, L₂), 0)) :
    ∃ C ≥ 0, ∀ {F : Slow → ℝ} {B : ℝ}, 0 ≤ B →
      TrialSlowJets {((L₁, 0), 0), ((0, L₂), 0)} k F B →
      ∀ z ∈ univ ×ˢ S, ∀ j ≤ k,
        ‖iteratedFDeriv ℝ j (fun q ↦ w q * F (T q)) z‖ ≤ C * B := by
  let U : Set (Angles × E) := univ ×ˢ V
  let K : Set (Angles × E) := (Icc 0 L₁ ×ˢ Icc 0 L₂) ×ˢ S
  have hU : IsOpen U := isOpen_univ.prod hV
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod hS
  have hKU : K ⊆ U := fun _ hz ↦ ⟨mem_univ _, hSV hz.2⟩
  obtain ⟨D, hD, hd⟩ := exists_acoustic_transition_bound (V := univ) k
    hU isOpen_univ hK hKU hT (mapsTo_univ _ _) (contDiffOn_const (c := (1 : ℝ)))
  have hwj (j : Fin (k + 1)) :
      ∃ W ≥ 0, ∀ z ∈ K, ‖iteratedFDeriv ℝ j.val w z‖ ≤ W := by
    have hc : ContinuousOn (fun z ↦ ‖iteratedFDeriv ℝ j.val w z‖) K := by
      intro z hz
      exact ((hw.contDiffAt (hU.mem_nhds (hKU hz))).continuousAt_iteratedFDeriv
        (Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt))).norm.continuousWithinAt
    obtain ⟨W, hW⟩ := (hK.image_of_continuousOn hc).bddAbove
    exact ⟨max W 0, le_max_right _ _, fun z hz ↦ (hW ⟨z, hz, rfl⟩).trans (le_max_left _ _)⟩
  choose W hW hb using hwj
  let M : ℝ := ∑ j, W j
  have hM : 0 ≤ M := Finset.sum_nonneg fun j _ ↦ hW j
  have hm : ∀ z ∈ K, ∀ j ≤ k, ‖iteratedFDeriv ℝ j w z‖ ≤ M := by
    intro z hz j hj
    exact (hb ⟨j, by omega⟩ z hz).trans
      (Finset.single_le_sum (fun i _ ↦ hW i) (Finset.mem_univ _))
  refine ⟨(2 : ℝ) ^ k * M * D, by positivity, ?_⟩
  intro F B hB hF
  have hp₁ : Periodic (fun q ↦ w q * F (T q)) ((L₁, 0), 0) := by
    intro z
    change w (z + ((L₁, 0), 0)) * F (T (z + ((L₁, 0), 0))) = w z * F (T z)
    rw [hw₁ z, hT₁ z, hF.periodic _ (by simp) (T z)]
  have hp₂ : Periodic (fun q ↦ w q * F (T q)) ((0, L₂), 0) := by
    intro z
    change w (z + ((0, L₂), 0)) * F (T (z + ((0, L₂), 0))) = w z * F (T z)
    rw [hw₂ z, hT₂ z, hF.periodic _ (by simp) (T z)]
  apply bound_periodic_jets_on_cell h₁ h₂ hp₁ hp₂
  intro z hz j hj
  have hcomp (i : ℕ) (hi : i ≤ k) :
      ‖iteratedFDeriv ℝ i (F ∘ T) z‖ ≤ D * B := by
    simpa only [one_mul, Function.comp_def] using
      hd hF.contDiff.contDiffOn hB z hz (fun l hl ↦ hF.bound (T z) l hl) i hi
  have he := norm_iteratedFDerivWithin_mul_le hw
    (hF.contDiff.contDiffOn.comp (hT.of_le (by simp)) (mapsTo_univ _ _))
    hU.uniqueDiffOn (hKU hz) (Nat.cast_le.mpr hj)
  have hzU : z ∈ univ ×ˢ V := hKU hz
  simp only [iteratedFDerivWithin_of_isOpen _ (isOpen_univ.prod hV) hzU, Function.comp_apply] at he
  refine he.trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * M * (D * B) := by
      apply Finset.sum_le_sum
      intro i hi
      have hii := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (hm z hz i (hii.trans hj)) (Nat.cast_nonneg _))
        (hcomp (j - i) ((Nat.sub_le _ _).trans hj)) (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) hM)
    _ = (2 : ℝ) ^ j * M * D * B := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow]
      push_cast
      ring
    _ ≤ (2 : ℝ) ^ k * M * D * B :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hM) hD) hB

end ChartBounds


private theorem periodic_acousticTrialInteriorNormalization {Ω p : Angles} {ε : ℝ}
    {g : Slow → ℝ} (hg : Periodic g (p, 0)) :
    Periodic (fun z ↦ acousticTrialInteriorWidth g z / acousticTrialInteriorSlope Ω ε g z)
      (p, 0) := by
  intro z
  have hs : (fun x : Space ↦ g ((z + (p, 0)).1, x)) = fun x ↦ g (z.1, x) :=
    funext fun x ↦ by simpa only [Prod.fst_add, Prod.mk_add_mk, add_zero] using hg (z.1, x)
  have hd : fderiv ℝ g (z + (p, 0)) = fderiv ℝ g z := by
    rw [← fderiv_comp_add_right]
    exact congrFun (congrArg (fderiv ℝ) (funext hg)) z
  simp only [acousticTrialInteriorWidth, acousticTrialInteriorSlope, hs, hd, Prod.snd_add, add_zero]

/-- Uniform interior source jets through `n+60`, including the departure
taper and all derivatives of the regular Cartesian normalization. -/
theorem exists_acousticTrial_interior_source_bound (n : ℕ)
    {L₁ L₂ : ℝ} (h₁ : 0 < L₁) (h₂ : 0 < L₂)
    (Ω : Angles) (ε r₁ : ℝ)
    {V S : Set Space} (hV : IsOpen V) (hS : IsCompact S) (hSV : S ⊆ V)
    {r : Space → ℝ} (hr : ContinuousOn r V)
    (hr' : ∀ x ∈ V, r₁ + 1 / 8 ≤ r x → ContDiffWithinAt ℝ (n + 60 : ℕ) r V x)
    {g : Slow → ℝ} (hg : ContDiffOn ℝ (n + 60 + 1 : ℕ) g (univ ×ˢ V))
    (hg₁ : Periodic g ((L₁, 0), 0)) (hg₂ : Periodic g ((0, L₂), 0))
    (hw : ∀ z ∈ univ ×ˢ V, acousticTrialInteriorSlope Ω ε g z ≠ 0) :
    ∃ C ≥ 0, ∀ {F : Slow → ℝ} {B : ℝ}, 0 ≤ B →
      TrialSlowJets {((L₁, 0), 0), ((0, L₂), 0)} (n + 60) F B →
      ContDiffOn ℝ (n + 60 : ℕ) (acousticTrialInteriorCutoffSource Ω ε r₁ r g F) (univ ×ˢ V) ∧
      ∀ z ∈ univ ×ˢ S, ∀ j ≤ n + 60,
        ‖iteratedFDeriv ℝ j (acousticTrialInteriorCutoffSource Ω ε r₁ r g F) z‖ ≤ C * B := by
  let U : Set Slow := univ ×ˢ V
  let T : Slow → Slow := fun z ↦ (z.1, acousticHyperboloidToSimilarity z.2)
  let c : Slow → ℝ := fun z ↦ acousticDepartureCutoff r₁ (r z.2)
  let w : Slow → ℝ := fun z ↦ c z *
    (acousticTrialInteriorWidth g z / acousticTrialInteriorSlope Ω ε g z)
  have hT : ContDiff ℝ ∞ T :=
    contDiff_fst.prodMk (contDiff_acousticHyperboloidToSimilarity.comp contDiff_snd)
  have hc : ContDiffOn ℝ (n + 60 : ℕ) c U :=
    (contDiffOn_acousticTrialDepartureCutoff hr hr').comp contDiffOn_snd (fun _ hz ↦ hz.2)
  have hw' : ContDiffOn ℝ (n + 60 : ℕ) w U :=
    hc.mul (contDiffOn_acousticTrialInterior_normalization (isOpen_univ.prod hV) hg hw)
  have hp {p : Angles} (hp : Periodic g (p, 0)) : Periodic w (p, 0) := by
    intro z
    simp only [w, c, Prod.snd_add, add_zero, periodic_acousticTrialInteriorNormalization hp z]
  have ht (p : Angles) (z : Slow) : T (z + (p, 0)) = T z + (p, 0) := by
    simp only [T, Prod.fst_add, Prod.snd_add, add_zero, Prod.mk_add_mk]
  obtain ⟨C, hC, hbound⟩ :=
    exists_acousticTrial_periodic_chart_source_bound (n + 60) h₁ h₂ hV hS hSV
      hT.contDiffOn hw' (hp hg₁) (hp hg₂) (ht _) (ht _)
  refine ⟨C, hC, fun {F B} hB hF ↦ ?_⟩
  have he : acousticTrialInteriorCutoffSource Ω ε r₁ r g F = fun z ↦ w z * F (T z) := by
    funext z
    simp only [acousticTrialInteriorCutoffSource, acousticTrialInteriorSource, T, w, c, mul_assoc]
  rw [he]
  exact ⟨hw'.mul (hF.contDiff.comp_contDiffOn ((hT.of_le (by simp)).contDiffOn)),
    hbound hB hF⟩

/-- Finite-order smoothness of the outer normalization follows from the
four first-jet components and the two chart denominators. -/
theorem contDiffOn_acousticTrialOuter_normalization {A : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    {k : ℕ} {α L ε : ℝ} {d κ : ℝ → ℝ} {j : (Angles × ℝ × A) → ScaledAcousticJet}
    {U : Set (Angles × ℝ × A)}
    (hd : ContDiff ℝ k d) (hκ : ContDiff ℝ k κ)
    (hR : ContDiffOn ℝ k (fun z ↦ (j z).R) U)
    (hG : ContDiffOn ℝ k (fun z ↦ (j z).Ga) U)
    (hG₁ : ContDiffOn ℝ k (fun z ↦ (j z).G₁) U)
    (hG₂ : ContDiffOn ℝ k (fun z ↦ (j z).G₂) U)
    (hden : ∀ z ∈ U, ScaledAcousticJet.chartDenom α L (κ z.2.1) ≠ 0)
    (hs : ∀ z ∈ U, (j z).slope α ≠ 0) :
    ContDiffOn ℝ k (fun z ↦ (d z.2.1 * ε ^ 2 / 4) *
      (α * (j z).numerator α L (κ z.2.1) / (j z).slope α)) U := by
  have ht : ContDiffOn ℝ k (fun z : Angles × ℝ × A ↦ z.2.1) U :=
    contDiff_fst.comp_contDiffOn contDiffOn_snd
  have hκ' := hκ.comp_contDiffOn ht
  have hD : ContDiffOn ℝ k (fun z : Angles × ℝ × A ↦
      ScaledAcousticJet.chartDenom α L (κ z.2.1)) U :=
    contDiffOn_const.sub (contDiffOn_const.mul hκ')
  have hA : ContDiffOn ℝ k (fun z : Angles × ℝ × A ↦
      ScaledAcousticJet.angularCoeff α L (κ z.2.1)) U :=
    (contDiffOn_const.div hD hden).pow 2
  have hN : ContDiffOn ℝ k (fun z ↦ (j z).numerator α L (κ z.2.1)) U := by
    exact ((contDiffOn_const.mul hR).sub
      ((contDiffOn_const.mul hκ').mul (hR.pow 2))).sub
      ((contDiffOn_const.mul hA).mul ((hG₁.mul hG₁).add (hG₂.mul hG₂)))
  have hS : ContDiffOn ℝ k (fun z ↦ (j z).slope α) U :=
    contDiffOn_const.add (contDiffOn_const.mul hG)
  exact (((hd.comp_contDiffOn ht).mul contDiffOn_const).div_const _).mul
    ((contDiffOn_const.mul hN).div hS hs)

/-- Uniform jets through `n+60` of the uncut source on a compact outer
chart. The physical forcing is evaluated by the chosen chart map. -/
theorem exists_acousticTrial_outer_source_bound {A : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] (n : ℕ)
    {L₁ L₂ : ℝ} (h₁ : 0 < L₁) (h₂ : 0 < L₂)
    {α L ε : ℝ} {d κ : ℝ → ℝ} {j : (Angles × ℝ × A) → ScaledAcousticJet}
    {V S : Set (ℝ × A)} (hV : IsOpen V) (hS : IsCompact S) (hSV : S ⊆ V)
    {T : (Angles × ℝ × A) → Slow}
    (hT : ContDiffOn ℝ ∞ T (univ ×ˢ V))
    (hT₁ : ∀ z, T (z + ((L₁, 0), 0)) = T z + ((L₁, 0), 0))
    (hT₂ : ∀ z, T (z + ((0, L₂), 0)) = T z + ((0, L₂), 0))
    (hd : ContDiff ℝ (n + 60 : ℕ) d) (hκ : ContDiff ℝ (n + 60 : ℕ) κ)
    (hR : ContDiffOn ℝ (n + 60 : ℕ) (fun z ↦ (j z).R) (univ ×ˢ V))
    (hG : ContDiffOn ℝ (n + 60 : ℕ) (fun z ↦ (j z).Ga) (univ ×ˢ V))
    (hG₁ : ContDiffOn ℝ (n + 60 : ℕ) (fun z ↦ (j z).G₁) (univ ×ˢ V))
    (hG₂ : ContDiffOn ℝ (n + 60 : ℕ) (fun z ↦ (j z).G₂) (univ ×ˢ V))
    (hden : ∀ z : Angles × ℝ × A, z ∈ univ ×ˢ V → ScaledAcousticJet.chartDenom α L (κ z.2.1) ≠ 0)
    (hs : ∀ z ∈ univ ×ˢ V, (j z).slope α ≠ 0)
    (hj₁ : Periodic j ((L₁, 0), 0)) (hj₂ : Periodic j ((0, L₂), 0)) :
    ∃ C ≥ 0, ∀ {F : Slow → ℝ} {B : ℝ}, 0 ≤ B →
      TrialSlowJets {((L₁, 0), 0), ((0, L₂), 0)} (n + 60) F B →
      ContDiffOn ℝ (n + 60 : ℕ) (acousticTrialOuterSource α L ε d κ j T F) (univ ×ˢ V) ∧
      ∀ z ∈ univ ×ˢ S, ∀ i ≤ n + 60,
        ‖iteratedFDeriv ℝ i (acousticTrialOuterSource α L ε d κ j T F) z‖ ≤ C * B := by
  let w : (Angles × ℝ × A) → ℝ := fun z ↦
    (d z.2.1 * ε ^ 2 / 4) * (α * (j z).numerator α L (κ z.2.1) / (j z).slope α)
  have hw : ContDiffOn ℝ (n + 60 : ℕ) w (univ ×ˢ V) :=
    contDiffOn_acousticTrialOuter_normalization hd hκ hR hG hG₁ hG₂ hden hs
  have hp {p : Angles} (hp : Periodic j (p, 0)) : Periodic w (p, 0) := by
    intro z
    simp only [w, hp z, Prod.snd_add, add_zero]
  obtain ⟨C, hC, hb⟩ :=
    exists_acousticTrial_periodic_chart_source_bound (n + 60) h₁ h₂ hV hS hSV hT hw
      (hp hj₁) (hp hj₂) hT₁ hT₂
  exact ⟨C, hC, fun hB hF ↦
    ⟨hw.mul (hF.contDiff.contDiffOn.comp (hT.of_le (by simp)) (mapsTo_univ _ _)), hb hB hF⟩⟩

/-- The overlap estimate transfers exactly the same source, with the
radial multiplier and torus translation already included. -/
theorem exists_acousticTrial_outer_overlap_bound (n : ℕ) {α L ε : ℝ}
    (Ω : Angles) (x : ℝ → ℝ) {ξ H d κ : ℝ → ℝ} (σ : ℝ → ℝ)
    (hξ : ContDiff ℝ ∞ ξ) (hH : ContDiff ℝ ∞ H) (hd : ContDiff ℝ ∞ d)
    (hκ : ContDiff ℝ ∞ κ)
    {U V S : Set (Angles × ℝ × Space)} (hU : IsOpen U) (hV : IsOpen V)
    (hS : IsCompact S) (hSU : S ⊆ U)
    (hx : ∀ z ∈ U, x (ξ z.2.1) = z.2.1)
    (hκ₀ : ∀ z ∈ U, κ z.2.1 ≠ 0)
    (hσ : ∀ z ∈ U, σ z.2.1 ^ 2 = κ z.2.1 * ScaledAcousticJet.angularCoeff α L (κ z.2.1))
    (hTV : MapsTo (acousticOuterToBallChart Ω ε ξ H) U V)
    (j : (Angles × ℝ × Space) → ScaledAcousticJet) (T : (Angles × ℝ × Space) → Slow) :
    ∃ C ≥ 0, ∀ (F : Slow → ℝ) {B : ℝ}, 0 ≤ B →
      let f := fun u ↦
        (seedSpacelike (acousticOverlapBallFirst α (κ (x u.2.1)) (σ (x u.2.1)) (j u)) /
          seedSlope (acousticOverlapBallFirst α (κ (x u.2.1)) (σ (x u.2.1)) (j u))) *
          F (T u)
      let b := acousticOuterToBallChart Ω ε ξ H
      ContDiffOn ℝ (n + 60 : ℕ) f V →
      (∀ z ∈ S, ∀ i ≤ n + 60, ‖iteratedFDeriv ℝ i f (b z)‖ ≤ B) →
      ∀ z ∈ S, ∀ i ≤ n + 60,
        ‖iteratedFDeriv ℝ i (acousticTrialOuterSource α L ε d κ (j ∘ b) (T ∘ b) F) z‖ ≤ C * B := by
  obtain ⟨C, hC, hbound⟩ := exists_acoustic_ball_to_outer_source_bound (n + 60)
    Ω ε hξ hH hd hκ hU hV hS hSU hκ₀ hTV
  refine ⟨C, hC, ?_⟩
  intro F B hB f b hf hfj z hz i hi
  have he : acousticTrialOuterSource α L ε d κ (j ∘ b) (T ∘ b) F =ᶠ[𝓝 z]
      acousticBallToOuterSource Ω ε ξ H d κ f := by
    filter_upwards [hU.mem_nhds (hSU hz)] with q hq
    exact acousticTrialOuterSource_eq_ballToOuterSource Ω x ξ H d κ σ j T F q
      (hx q hq) (hκ₀ q hq) (hσ q hq)
  rw [(he.iteratedFDeriv (𝕜 := ℝ) i).eq_of_nhds]
  exact hbound hf hB z hz (hfj z hz) i hi

/-- The interior Sobolev norm on a finite chart measure. The operator
norm of each full derivative also bounds its coordinate evaluations on
unit directions. -/
@[expose] noncomputable def acousticTrialSourceSobolev (m : ℕ) (μ : Measure Slow)
    (f : Slow → ℝ) : ℝ :=
  Real.sqrt (∑ j ∈ Finset.range (m + 1), lpNorm (iteratedFDeriv ℝ j f) 2 μ ^ 2)

/-- On one compact fundamental cell, the interior `C^(n+60)` bound gives
square-integrable derivatives and an `H^(n+40)` bound. The volume factor
allows the chart measure to include the spatial density. -/
theorem acousticTrial_source_sobolev_le (n : ℕ) {L₁ L₂ D : ℝ}
    {S : Set Space} (hS : IsCompact S) {U : Set Slow} (hU : IsOpen U)
    {f : Slow → ℝ} (hf : ContDiffOn ℝ (n + 60 : ℕ) f U) (hD : 0 ≤ D)
    (μ : Measure Slow) [IsLocallyFiniteMeasure μ] :
    let K : Set Slow := (Icc 0 L₁ ×ˢ Icc 0 L₂) ×ˢ S
    K ⊆ U →
    (∀ z ∈ K, ∀ j ≤ n + 60, ‖iteratedFDeriv ℝ j f z‖ ≤ D) →
    (∀ j ≤ n + 40, MemLp (iteratedFDeriv ℝ j f) 2 (μ.restrict K)) ∧
      acousticTrialSourceSobolev (n + 40) (μ.restrict K) f ≤
        ((n + 40 + 1 : ℕ) : ℝ) * ((μ K ^ (1 / 2 : ℝ)).toReal * D) := by
  intro K hKU hb
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod hS
  let ν := μ.restrict K
  have : IsFiniteMeasure ν := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hK.measure_lt_top⟩
  have hconstant : MemLp (fun _ : Slow ↦ D) 2 ν := memLp_const D
  have hj (j : ℕ) (hj : j ≤ n + 40) :
      MemLp (iteratedFDeriv ℝ j f) 2 ν ∧
        lpNorm (iteratedFDeriv ℝ j f) 2 ν ≤ (μ K ^ (1 / 2 : ℝ)).toReal * D := by
    have hle : j ≤ n + 60 := by omega
    have hc : ContinuousOn (iteratedFDeriv ℝ j f) K := by
      intro z hz
      exact ((hf.contDiffAt (hU.mem_nhds (hKU hz))).continuousAt_iteratedFDeriv
        (Nat.cast_le.mpr hle)).continuousWithinAt
    have hm := hc.aestronglyMeasurable (μ := μ) hK.measurableSet
    have hae : ∀ᵐ z ∂ν, ‖iteratedFDeriv ℝ j f z‖ ≤ ‖(fun _ : Slow ↦ D) z‖ :=
      (ae_restrict_mem (μ := μ) hK.measurableSet).mono fun z hz ↦ by
        exact (hb z hz j hle).trans_eq (Real.norm_of_nonneg hD).symm
    refine ⟨hconstant.mono hm hae, ?_⟩
    calc
      _ ≤ lpNorm (fun _ : Slow ↦ D) 2 ν := by
        rw [← toReal_eLpNorm, ← toReal_eLpNorm]
        exact ENNReal.toReal_mono hconstant.eLpNorm_ne_top (eLpNorm_mono_ae hm hae)
      _ = _ := by
        rw [lpNorm_const' (by norm_num) (by simp), Real.norm_of_nonneg hD]
        simp only [Measure.real, ENNReal.toReal_rpow, ENNReal.toReal_ofNat, one_div,
          ν, Measure.restrict_apply_univ]
        rw [mul_comm]
  refine ⟨fun j h ↦ (hj j h).1, ?_⟩
  let I := Finset.range (n + 40 + 1)
  let a := fun j ↦ lpNorm (iteratedFDeriv ℝ j f) 2 ν
  have hsum : 0 ≤ ∑ j ∈ I, a j := Finset.sum_nonneg fun _ _ ↦ lpNorm_nonneg
  change Real.sqrt (∑ j ∈ I, a j ^ 2) ≤ _
  calc
    _ ≤ ∑ j ∈ I, a j :=
      Real.sqrt_le_iff.mpr ⟨hsum, Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ lpNorm_nonneg⟩
    _ ≤ ∑ _ ∈ I, (μ K ^ (1 / 2 : ℝ)).toReal * D := by
      exact Finset.sum_le_sum fun j hj' ↦ (hj j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj'))).2
    _ = _ := by simp [I]

/-- Undo the extended hyperboloid chart on the open similarity ball. -/
theorem acousticHyperboloidToSimilarity_similarityToHyperboloid {y : Space}
    (hy : ‖y‖ < 1) :
    acousticHyperboloidToSimilarity (similarityToHyperboloid y) = y := by
  let s : ℝ := 1 - ‖y‖ ^ 2
  have hs : 0 < s := by
    apply sub_pos.mpr
    simpa only [one_pow] using (sq_lt_sq₀ (norm_nonneg y) zero_le_one).mpr hy
  let t := Real.sqrt s
  have ht : 0 < t := Real.sqrt_pos.mpr hs
  have ht₂ : t ^ 2 = s := Real.sq_sqrt hs.le
  have hsq : 1 + ‖similarityToHyperboloid y‖ ^ 2 = (t⁻¹) ^ 2 := by
    change 1 + ‖t⁻¹ • y‖ ^ 2 = _
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
    field_simp [ht.ne']
    linarith only [ht₂]
  rw [acousticHyperboloidToSimilarity, hsq, Real.sqrt_sq (inv_nonneg.mpr ht.le)]
  change ((t⁻¹)⁻¹ : ℝ) • (t⁻¹ • y) = y
  rw [inv_inv, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]

private theorem phaseGraphSlope_acousticCenteredTorusLift {Ω Θ : Angles} {ε a : ℝ}
    {x : Space} {g : Slow → ℝ} (hg : DifferentiableAt ℝ g (Θ, x)) :
    phaseGraphSlope 1 (acousticCenteredTorusLift Ω Θ ε a g) (a, x) =
      acousticTrialInteriorSlope Ω ε g (Θ, x) := by
  let T : ST → Slow := fun q ↦ (Θ + (ε⁻¹ * (q.1 - a)) • Ω, q.2)
  have hT : T (a, x) = (Θ, x) := by simp [T]
  have h := ((((hasFDerivAt_fst (𝕜 := ℝ) (p := (a, x))).fun_sub
    (hasFDerivAt_const a (a, x))).const_smul ε⁻¹).smul_const Ω).const_add Θ
  have h' := h.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := (a, x)))
  have hcomp : HasFDerivAt (g ∘ T) _ (a, x) :=
    (hT.symm ▸ hg.hasFDerivAt).comp (a, x) h'
  have he : acousticCenteredTorusLift Ω Θ ε a g = g ∘ T := by
    funext q
    simp only [acousticCenteredTorusLift, Function.comp_apply, T, div_eq_mul_inv, mul_comm]
  rw [he]
  change 1 + 1 * fderiv ℝ (g ∘ T) (a, x) (1, 0) = _
  simp only [acousticTrialInteriorSlope, hcomp.fderiv, hT, one_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, smulRight_apply,
    sub_zero, coe_fst', coe_snd', smul_apply, smul_eq_mul, mul_one]

/-- The actual regular interior normalization agrees with the polar ball
normalization at a common physical graph germ. -/
theorem acousticTrialInteriorSource_eq_overlap_ball
    {α L a ε σ : ℝ} {Ω Θ : Angles} {y : Space} {g F : Slow → ℝ}
    {G : ℝ × ℝ × Space → ℝ}
    {e : OrthonormalBasis (Fin 3) ℝ Space}
    (he : e 0 = (sphereNormalize y : Space)) (hy : y ≠ 0) (hy₁ : ‖y‖ < 1)
    (hα : 0 < α) (hL : 0 < L) (hLam : α * L < 1)
    (hg : DifferentiableAt ℝ g (Θ, similarityToHyperboloid y))
    (hg' : DifferentiableAt ℝ (acousticCenteredTorusLift Ω Θ ε a g)
      (a, similarityToHyperboloid y))
    (hm : interiorSimilarityGraph (acousticCenteredTorusLift Ω Θ ε a g) =ᶠ[𝓝 (a, y)]
      outerSimilarityGraph α L G)
    (hG : DifferentiableAt ℝ G
      (a, (nullPlaneCoords (α * L) 1 ‖y‖).2, (sphereNormalize y : Space)))
    (hσ : σ ^ 2 = (nullPlaneCoords (α * L) 1 ‖y‖).2 *
      ScaledAcousticJet.angularCoeff α L (nullPlaneCoords (α * L) 1 ‖y‖).2) :
    let κ := (nullPlaneCoords (α * L) 1 ‖y‖).2
    let j := scaledAcousticGraphJet (nullSphereRadius (α * L)) G a κ (sphereNormalize y) e
    let p := acousticOverlapBallFirst α κ σ j
    acousticTrialInteriorSource Ω ε g F (Θ, similarityToHyperboloid y) =
      (seedSpacelike p / seedSlope p) * F (Θ, y) := by
  intro κ j p
  obtain ⟨hW, hw⟩ := acoustic_overlap_spacelike_slope hy hy₁ hα hL hLam hg' hm hG
  rw [phaseGraphSlope_acousticCenteredTorusLift hg] at hw
  have hwidth : acousticTrialInteriorWidth g (Θ, similarityToHyperboloid y) =
      α * κ * j.numerator α L κ := by
    rw [scaledAcousticGraphJet_numerator_eq he hG]
    simpa only [acousticTrialInteriorWidth, acousticCenteredTorusLift, sub_self, zero_div,
      zero_smul, add_zero] using hW
  rw [acousticTrialInteriorSource, acousticHyperboloidToSimilarity_similarityToHyperboloid hy₁,
    hwidth, hw]
  change _ = (seedSpacelike (acousticOverlapBallFirst α κ σ j) / _) * _
  rw [acoustic_overlap_ball_spacelike _ hσ]
  rfl

/-- The point at which the uncut continuation source samples the physical
forcing, including the inverse radial clock translation. -/
@[expose] noncomputable def acousticTrialOuterPhysicalPoint {A : Type*}
    (α L ε : ℝ) (Ω : Angles) (H κ : ℝ → ℝ) (ang : A → Space)
    (z : Angles × ℝ × A) : Slow :=
  (z.1 - (H z.2.1 / ε) • Ω,
    ((1 - α * L * κ z.2.1) / (1 + α * L * κ z.2.1)) • ang z.2.2)

/-- Translations in either slow angle commute with the outer chart map. -/
theorem acousticTrialOuterPhysicalPoint_add {A : Type*} [AddZeroClass A]
    (α L ε : ℝ) (Ω : Angles) (H κ : ℝ → ℝ) (ang : A → Space)
    (p : Angles) (z : Angles × ℝ × A) :
    acousticTrialOuterPhysicalPoint α L ε Ω H κ ang (z + (p, 0)) =
      acousticTrialOuterPhysicalPoint α L ε Ω H κ ang z + (p, 0) := by
  simp only [acousticTrialOuterPhysicalPoint, Prod.fst_add, Prod.snd_add, add_zero,
    Prod.mk_add_mk, add_sub_right_comm]

/-- Smoothness of the actual outer chart map holds across the light cone
where the radial denominator is nonzero. -/
theorem contDiffOn_acousticTrialOuterPhysicalPoint {A : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] {α L ε : ℝ}
    (Ω : Angles) {H κ : ℝ → ℝ} {ang : A → Space} {U : Set (Angles × ℝ × A)}
    (hH : ContDiff ℝ ∞ H) (hκ : ContDiff ℝ ∞ κ) (ha : ContDiff ℝ ∞ ang)
    (hd : ∀ z ∈ U, 1 + α * L * κ z.2.1 ≠ 0) :
    ContDiffOn ℝ ∞ (acousticTrialOuterPhysicalPoint α L ε Ω H κ ang) U := by
  have hq : ContDiffOn ℝ ∞ (fun z : Angles × ℝ × A ↦ α * L * κ z.2.1) U :=
    contDiffOn_const.mul (hκ.comp_contDiffOn (contDiff_fst.comp_contDiffOn contDiffOn_snd))
  exact (contDiffOn_fst.sub
    (((hH.comp_contDiffOn (contDiff_fst.comp_contDiffOn contDiffOn_snd)).div_const ε).smul
      contDiffOn_const)).prodMk
    (((contDiffOn_const.sub hq).div (contDiffOn_const.add hq) hd).smul
      (ha.comp_contDiffOn (contDiff_snd.comp_contDiffOn contDiffOn_snd)))

/-- The continuation source obtained by sampling the same physical
forcing in the actual outer coordinates. -/
@[expose] noncomputable def acousticTrialOuterContinuationSource {A : Type*}
    (α L ε : ℝ) (Ω : Angles) (H d κ : ℝ → ℝ) (ang : A → Space)
    (j : (Angles × ℝ × A) → ScaledAcousticJet) (F : Slow → ℝ) : (Angles × ℝ × A) → ℝ :=
  acousticTrialOuterSource α L ε d κ j (acousticTrialOuterPhysicalPoint α L ε Ω H κ ang) F

/-- The interior source vanishes beyond the end of the departure taper. -/
theorem acousticTrialInteriorCutoffSource_eq_zero
    {Ω : Angles} {ε r₁ : ℝ} {r : Space → ℝ} {g F : Slow → ℝ} {z : Slow}
    (hz : r₁ + 1 / 4 ≤ r z.2) :
    acousticTrialInteriorCutoffSource Ω ε r₁ r g F z = 0 := by
  rw [acousticTrialInteriorCutoffSource, acousticDepartureCutoff_eq_zero hz, zero_mul]

end NLW
