module

public import NLW.Acoustic.GraphSelectionTail
public import NLW.Scalar.JoinWaveSelection

import NLW.Acoustic.GraphSelectionSlices
import NLW.Acoustic.GraphSelectionWeak
import NLW.Scalar.RealInverse
import NLW.Scalar.ThresholdSchedule
import NLW.Scalar.ThresholdMonotone

/-! # Regular graph selection from the encoded joined field and velocity

The outgoing weights decode the displacement and velocity of the corrected
join. The order-three slices and their Bochner weak derivative are obtained
from these same Fourier profiles on every sufficiently late tail.
-/

public section

namespace NLW

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

local notation "ST" => ℝ × Space
local notation "μ[" t "]" => (volume.restrict (Ioi t) : Measure ℝ)
local notation "E[" t "]" => Lp ℂ 2 (sourceTailMeasure t)
local notation "FourierL2" => Lp ℂ 2 (volume : Measure Space)

variable {h δ C : ℝ} {levels : ℝ → Finset ℕ} {K : ℕ → ℝ} {Δ : ℕ → ℝ → ℝ}

local notation "H" => sourceScheduleScale h δ
local notation "f₀" => (fun a : ℝ ↦ 100 * δ * a)
local notation "f" => sourceFullExponent levels Δ f₀
local notation "Wsrc" => sourcePlusWeight levels K Δ f₀ H C
local notation "W" => (fun z : ST ↦
  thresholdWeightOut (levels (Prod.fst z)) K (fun i ↦ Δ i (Prod.fst z)) (f₀ (Prod.fst z)) C (H (Prod.fst z))
    (japaneseBracket (Prod.snd z)) * thresholdD4 (H (Prod.fst z)) (japaneseBracket (Prod.snd z)))
local notation "Wd" => (fun z : ST ↦ W z * (japaneseBracket (Prod.snd z) + (H (Prod.fst z))⁻¹)⁻¹)

private theorem measurable_graphJoin_scale (h δ : ℝ) : Measurable (sourceScheduleScale h δ) := by
  unfold sourceScheduleScale
  fun_prop

private theorem measurable_graphJoin_base (δ : ℝ) : Measurable (fun a : ℝ ↦ 100 * δ * a) := by
  fun_prop

private theorem measurable_graphJoin_bracket : Measurable (fun z : ST ↦ japaneseBracket z.2) :=
  (contDiff_japaneseBracket (E := Space)).continuous.measurable.comp measurable_snd

private theorem measurable_graphJoin_out
    (hactive : ∀ i, Measurable (fun a ↦ if i ∈ levels a then Δ i a else 0)) :
    Measurable W := by
  apply (measurable_thresholdWeightOut_schedule_of_finite_levels levels K C hactive
    (measurable_graphJoin_base δ) (measurable_graphJoin_scale h δ)).mul
  unfold thresholdD4
  exact measurable_const.add ((((measurable_graphJoin_scale h δ).comp measurable_fst).pow_const
    5).mul measurable_graphJoin_bracket |>.pow_const 4)

private theorem graphJoin_out_pos (z : ST) : 0 < W z :=
  thresholdWeightOut_mul_thresholdD4_pos (levels z.1) K (fun i ↦ Δ i z.1)
    (f₀ z.1) C (H z.1) (japaneseBracket z.2)

/-- The Fourier displacement obtained by removing the outgoing regular weight
from the selected encoded displacement. -/
@[expose] noncomputable def graphJoinDisplacement {t : ℝ} (u : E[t]) (a : ℝ) (ξ : Space) : ℂ :=
  (W (a, ξ))⁻¹ • u (a, ξ)

/-- The Fourier velocity obtained by removing the outgoing regular weight
and the reciprocal temporal factor from the selected encoded velocity. -/
@[expose] noncomputable def graphJoinVelocity {t : ℝ} (v : E[t]) (a : ℝ) (ξ : Space) : ℂ :=
  (Wd (a, ξ))⁻¹ • v (a, ξ)

local notation "displacement" => graphJoinDisplacement (h := h) (δ := δ) (C := C)
  (levels := levels) (K := K) (Δ := Δ)
local notation "velocity" => graphJoinVelocity (h := h) (δ := δ) (C := C)
  (levels := levels) (K := K) (Δ := Δ)

/-- Encoding the decoded displacement recovers the original weighted coordinates. -/
theorem graphJoinDisplacement_reencode {t : ℝ} (u : E[t]) (z : ST) :
    W z • displacement u z.1 z.2 = u z := by
  change W z • ((W z)⁻¹ • u z) = u z
  rw [smul_smul, mul_inv_cancel₀ (graphJoin_out_pos z).ne', one_smul]

/-- Encoding the decoded velocity recovers the original weighted coordinates
when the exponential scale has a positive prefactor. -/
theorem graphJoinVelocity_reencode {t : ℝ} (hh : 0 < h) (v : E[t]) (z : ST) :
    Wd z • velocity v z.1 z.2 = v z := by
  have hpos : 0 < Wd z := mul_pos (graphJoin_out_pos z)
    (inv_pos.mpr (add_pos (japaneseBracket_pos z.2)
      (inv_pos.mpr (mul_pos hh (Real.exp_pos _)))))
  change Wd z • ((Wd z)⁻¹ • v z) = v z
  rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

/-- A real-linear map preserving both eigenspaces of conjugate reflection
intertwines the reflection. The two components come from the sum and
difference with the reflected input. -/
theorem jointConjReflection_commutes_of_preserves_eigenspaces
    {t : ℝ} (Q : E[t] →L[ℝ] E[t])
    (hpos : ∀ F : E[t], joint_hermitian_ae (sourceTailMeasure t) F →
      joint_hermitian_ae (sourceTailMeasure t) (Q F))
    (hneg : ∀ F : E[t], jointConjReflection (μ[t]) F = -F →
      jointConjReflection (μ[t]) (Q F) = -Q F) (F : E[t]) :
    jointConjReflection (μ[t]) (Q F) = Q (jointConjReflection (μ[t]) F) := by
  let J : E[t] →ₗᵢ[ℝ] E[t] := jointConjReflection (μ[t])
  have hJ : Involutive J := jointConjReflection_involutive (μ[t])
  have hp : J (F + J F) = F + J F := by
    rw [map_add, hJ F, add_comm]
  have hm : J (F - J F) = -(F - J F) := by
    rw [map_sub, hJ F, neg_sub]
  have hp' : J (Q (F + J F)) = Q (F + J F) :=
    (jointConjReflection_eq_self_iff _).2 (hpos _ ((jointConjReflection_eq_self_iff _).1 hp))
  have hm' : J (Q (F - J F)) = -Q (F - J F) := hneg _ hm
  simp only [map_add] at hp'
  simp only [map_sub, neg_sub] at hm'
  have he : J (Q F) + J (Q F) = Q (J F) + Q (J F) := by
    calc
      _ = (J (Q F) + J (Q (J F))) + (J (Q F) - J (Q (J F))) := by abel
      _ = _ := by rw [hp', hm']; abel
  rw [← two_smul ℝ, ← two_smul ℝ] at he
  exact smul_right_injective E[t] (by norm_num : (2 : ℝ) ≠ 0) he

private noncomputable def graphJoinFourierSlice (u : Space → ℂ) : FourierL2 := by
  classical
  exact if hu : MemLp u 2 volume then hu.toLp u else 0

private theorem graphJoinFourierSlice_rep {u : Space → ℂ} {A : FourierL2}
    (hA : A =ᵐ[volume] u) : graphJoinFourierSlice u =ᵐ[volume] u := by
  classical
  have hu := (Lp.memLp A).ae_eq hA
  simpa only [graphJoinFourierSlice, dite_eq_left hu] using hu.coeFn_toLp

/-- An outgoing encoded join and its encoded product-rule velocity give a
regular graph selection. The input norm is the joined source norm for the
given schedule. The weak time identity is tested on scalar time–frequency
products of the decoded profiles. The selection keeps the encoded
displacement map and both decoded profiles at every indexed tail. -/
theorem exists_graphRegularSelection_of_encoded_join (t₀ : ℝ)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ)
    (hactive : ∀ i, Measurable (fun a ↦ if i ∈ levels a then Δ i a else 0))
    {tΔ : ℝ} (hΔ : ∀ᵐ a ∂μ[tΔ], ∀ i ∈ levels a, 0 ≤ Δ i a)
    (Q V : ∀ t, E[t] →L[ℝ] E[t]) (D : ℝ) (hD : 0 ≤ D)
    (hbound : ∀ᶠ t in atTop, ∀ F,
      ‖Q t F‖ + ‖V t F‖ ≤ D * sourceXNorm (sourceTailMeasure t) H f Wsrc F)
    (hreal : ∀ᶠ t in atTop, ∀ F : E[t], joint_hermitian_ae (sourceTailMeasure t) F →
      joint_hermitian_ae (sourceTailMeasure t) (Q t F))
    (himag : ∀ᶠ t in atTop, ∀ F : E[t], jointConjReflection (μ[t]) F = -F →
      jointConjReflection (μ[t]) (Q t F) = -Q t F)
    (hweak : ∀ᶠ t in atTop, ∀ F (φ : ℝ → ℝ),
      ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi t →
      ∀ (ψ : Space → ℂ), ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
        (∫ z : ST, deriv φ z.1 • inner ℂ (ψ z.2)
          (displacement (Q t F) z.1 z.2) ∂sourceTailMeasure t) =
          -(∫ z : ST, φ z.1 • inner ℂ (ψ z.2)
            (velocity (V t F) z.1 z.2) ∂sourceTailMeasure t)) :
    ∃ b ≥ t₀, ∃ sel : GraphRegularSelection h δ C b levels K Δ,
      sel.Q = Q ∧ sel.q = (fun t F ↦ displacement (Q t F)) ∧
      sel.q' = (fun t F ↦ velocity (V t F)) ∧ sel.Dq = 2 * D := by
  let q := fun t (F : E[t]) ↦ displacement (Q t F)
  let q' := fun t (F : E[t]) ↦ velocity (V t F)
  have hmW : Measurable W := measurable_graphJoin_out hactive
  have hmWd : Measurable Wd := hmW.mul
    (measurable_graphJoin_bracket.add
      (((measurable_graphJoin_scale h δ).comp measurable_fst).inv)).inv
  have hq (t : ℝ) (F : E[t]) : Measurable (uncurry (q t F)) :=
    hmW.inv.smul (Lp.stronglyMeasurable (Q t F)).measurable
  have hq' (t : ℝ) (F : E[t]) : Measurable (uncurry (q' t F)) :=
    hmWd.inv.smul (Lp.stronglyMeasurable (V t F)).measurable
  have hrep (t : ℝ) (F : E[t]) :
      Q t F =ᵐ[sourceTailMeasure t] fun z ↦ W z • q t F z.1 z.2 :=
    Eventually.of_forall fun z ↦ (graphJoinDisplacement_reencode (Q t F) z).symm
  have hdrep (t : ℝ) (F : E[t]) :
      V t F =ᵐ[sourceTailMeasure t] fun z ↦ Wd z • q' t F z.1 z.2 :=
    Eventually.of_forall fun z ↦ (graphJoinVelocity_reencode hh (V t F) z).symm
  have hm (t : ℝ) (F : E[t]) :=
    (Lp.memLp (Q t F)).ae_eq (hrep t F)
  have hm' (t : ℝ) (F : E[t]) :=
    (Lp.memLp (V t F)).ae_eq (hdrep t F)
  have hnorm (t : ℝ) (F : E[t]) :
      lpNorm (fun z ↦ Wd z • q' t F z.1 z.2) 2 (sourceTailMeasure t) = ‖V t F‖ :=
    (congrArg ENNReal.toReal (eLpNorm_congr_ae (hdrep t F).symm)).trans (Lp.norm_def _).symm
  have hsource := measurable_thresholdWeightPlus_schedule_of_finite_levels levels K C hactive
    (measurable_graphJoin_base δ) (measurable_graphJoin_scale h δ)
  have hnorm' : ∀ᶠ t in atTop, ∀ F,
      MemLp (fun z ↦ Wd z • q' t F z.1 z.2) 2 (sourceTailMeasure t) ∧
      ‖Q t F‖ + lpNorm (fun z ↦ Wd z • q' t F z.1 z.2) 2 (sourceTailMeasure t) ≤
        (2 * D) * ‖F‖ := by
    filter_upwards [eventually_ge_atTop (0 : ℝ), hbound] with t ht hQt
    intro F
    have hcoords := (sourceXNorm_bounds (measurable_graphJoin_scale h δ)
      (measurable_sourceFullExponent levels hactive (measurable_graphJoin_base δ)) hsource
      (ae_residual_source_weights_pos (levels := levels) (K := K) (Δ := Δ) (C := C)
        hh hh₁ hδ ht) F).2
    refine ⟨hm' t F, ?_⟩
    rw [hnorm, mul_comm 2 D, mul_assoc]
    exact (hQt F).trans (mul_le_mul_of_nonneg_left hcoords hD)
  let P (t : ℝ) (F : E[t]) (a : ℝ) : FourierL2 :=
    graphJoinFourierSlice (fun ξ ↦ fourierSobolevWeight ξ • q t F a ξ)
  let P' (t : ℝ) (F : E[t]) (a : ℝ) : FourierL2 :=
    graphJoinFourierSlice (fun ξ ↦ fourierSobolevWeight ξ • q' t F a ξ)
  have hp : ∀ᶠ t in atTop, ∀ F,
      LocallyIntegrableOn (P t F) (Ioi t) ∧ LocallyIntegrableOn (P' t F) (Ioi t) ∧
      (∀ᵐ a ∂μ[t], P t F a =ᵐ[volume] fun ξ ↦ fourierSobolevWeight ξ • q t F a ξ) ∧
      (∀ᵐ a ∂μ[t], P' t F a =ᵐ[volume] fun ξ ↦ fourierSobolevWeight ξ • q' t F a ξ) ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi t →
        (∫ a, deriv φ a • P t F a) = -(∫ a, φ a • P' t F a) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_ae_timeTailMeasure_of_ae hΔ, hweak]
      with t ht htΔ hw
    intro F
    obtain ⟨A, A', _, _, hA, hA', ha, ha'⟩ := exists_graph_selection_slices
      (C := C) (K := K) hh hh₁ hδ.le ht htΔ (hq t F) (hq' t F) (hm t F) (hm' t F)
    have hP := ha.mono fun _ h ↦ graphJoinFourierSlice_rep h
    have hP' := ha'.mono fun _ h ↦ graphJoinFourierSlice_rep h
    have hPloc : LocallyIntegrableOn (P t F) (Ioi t) :=
      hA.congr (ha.mp (hP.mono fun _ h h₀ ↦ Lp.ext (h₀.trans h.symm)))
    have hP'loc : LocallyIntegrableOn (P' t F) (Ioi t) :=
      hA'.congr (ha'.mp (hP'.mono fun _ h h₀ ↦ Lp.ext (h₀.trans h.symm)))
    exact ⟨hPloc, hP'loc, hP, hP', graph_selection_weak_derivative_of_frequency_tests
      (hq t F) (hq' t F) hPloc hP'loc hP hP' (hw F)⟩
  have hrefl := (hreal.and himag).mono fun _ ht ↦
    jointConjReflection_commutes_of_preserves_eigenspaces _ ht.1 ht.2
  obtain ⟨b, hb, sel, hsel, hsel', hQ, _, _, hDq⟩ :=
    GraphRegularSelection.exists_of_eventually t₀ q q' Q P P' (2 * D)
      (Eventually.of_forall hq) (Eventually.of_forall hq') (Eventually.of_forall hrep)
      hrefl hnorm' (hp.mono fun _ ht F ↦ (ht F).1) (hp.mono fun _ ht F ↦ (ht F).2.1)
      (hp.mono fun _ ht F ↦ (ht F).2.2.1) (hp.mono fun _ ht F ↦ (ht F).2.2.2.1)
      (hp.mono fun _ ht F ↦ (ht F).2.2.2.2)
  exact ⟨b, hb, sel, hQ, hsel, hsel', hDq⟩

/-- A displacement profile represented by the encoded coordinates agrees
almost everywhere with the decoded displacement. -/
theorem graphJoinDisplacement_ae_eq_of_weighted_rep {t : ℝ} {u : E[t]} {w : ST → ℂ}
    (hw : u =ᵐ[sourceTailMeasure t] fun z ↦ W z • w z) :
    uncurry (displacement u) =ᵐ[sourceTailMeasure t] w := by
  filter_upwards [hw] with z hz
  change (W z)⁻¹ • u z = w z
  rw [hz, smul_smul, inv_mul_cancel₀ (graphJoin_out_pos z).ne', one_smul]

/-- A velocity profile represented by the encoded coordinates agrees almost
everywhere with the decoded velocity. -/
theorem graphJoinVelocity_ae_eq_of_weighted_rep {t : ℝ} (hh : 0 < h)
    {v : E[t]} {w : ST → ℂ} (hw : v =ᵐ[sourceTailMeasure t] fun z ↦ Wd z • w z) :
    uncurry (velocity v) =ᵐ[sourceTailMeasure t] w := by
  filter_upwards [hw] with z hz
  have hpos : 0 < Wd z := mul_pos (graphJoin_out_pos z)
    (inv_pos.mpr (add_pos (japaneseBracket_pos z.2)
      (inv_pos.mpr (mul_pos hh (Real.exp_pos _)))))
  change (Wd z)⁻¹ • v z = w z
  rw [hz, smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]

/-- Construct both encoded coordinates of the corrected join on a fixed
tail. Using the sum norm on the pair gives the joint regular estimate with
the sum of the two branch constants. The construction keeps the actual
branch sums and carries Hermitian sources to Hermitian pairs. -/
theorem exists_encoded_graph_join_of_branches {t : ℝ} (ht : 0 ≤ t)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ)
    (hactive : ∀ i, Measurable (fun a ↦ if i ∈ levels a then Δ i a else 0))
    (B R : E[t] →L[ℝ] E[t]) (Low High : E[t] →ₗ[ℝ] WithLp 1 (E[t] × E[t]))
    {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hR : ∀ F, sourceXNorm (sourceTailMeasure t) H f Wsrc (R F) ≤
      2 * sourceXNorm (sourceTailMeasure t) H f Wsrc F)
    (hLow : ∀ F, ‖Low F‖ ≤ C₁ * sourceXNorm (sourceTailMeasure t) H f Wsrc F)
    (hHigh : ∀ F, ‖High (B F)‖ ≤ C₂ * sourceXNorm (sourceTailMeasure t) H f Wsrc F)
    (hRreal : ∀ F : E[t], joint_hermitian_ae (sourceTailMeasure t) F →
      joint_hermitian_ae (sourceTailMeasure t) (R F))
    (hLowReal : ∀ F : E[t], joint_hermitian_ae (sourceTailMeasure t) F →
      (Low F).fst ∈ jointHermitianSubspace (μ[t]) ∧
      (Low F).snd ∈ jointHermitianSubspace (μ[t]))
    (hHighReal : ∀ F : E[t], joint_hermitian_ae (sourceTailMeasure t) F →
      (High (B F)).fst ∈ jointHermitianSubspace (μ[t]) ∧
      (High (B F)).snd ∈ jointHermitianSubspace (μ[t])) :
    ∃ Q V : E[t] →L[ℝ] E[t],
      (∀ F, WithLp.toLp 1 (Q F, V F) = Low (R F) + High (B (R F))) ∧
      (∀ F, ‖Q F‖ + ‖V F‖ ≤ 2 * (C₁ + C₂) * sourceXNorm (sourceTailMeasure t) H f Wsrc F) ∧
      (∀ F : E[t], joint_hermitian_ae (sourceTailMeasure t) F →
        joint_hermitian_ae (sourceTailMeasure t) (Q F) ∧
        joint_hermitian_ae (sourceTailMeasure t) (V F)) := by
  let S := jointHermitianSubspace (μ[t])
  let Y := WithLp 1 (E[t] × E[t])
  let Yreal : Submodule ℝ Y :=
    S.comap (WithLp.fstₗ 1 ℝ (E[t]) (E[t])) ⊓ S.comap (WithLp.sndₗ 1 ℝ (E[t]) (E[t]))
  have hY (x : Y) : x ∈ Yreal ↔ x.fst ∈ S ∧ x.snd ∈ S := Iff.rfl
  have hμ : backwardSourceMeasure t = sourceTailMeasure t :=
    backwardSourceMeasure_eq_sourceTailMeasure t
  -- The backward source measure is the same open-tail Fourier measure.
  have hjoin := @exists_joinWaveSelection_regularOperator t
  rw [hμ] at hjoin
  obtain ⟨J, hJ, hJnorm, _, hJreal⟩ := hjoin
    (measurable_graphJoin_scale h δ)
    (measurable_sourceFullExponent levels hactive (measurable_graphJoin_base δ))
    (measurable_thresholdWeightPlus_schedule_of_finite_levels levels K C hactive
      (measurable_graphJoin_base δ) (measurable_graphJoin_scale h δ))
    (ae_residual_source_weights_pos hh hh₁ hδ ht) (Y := Y)
    B R Low High hR (C₁ := C₁) (C₂ := C₂) hC₁ hC₂ hLow hHigh Yreal hRreal
    (fun F hF ↦ (hY _).2 (hLowReal F hF)) (fun F hF ↦ (hY _).2 (hHighReal F hF))
  exact ⟨(WithLp.fstL 1 ℝ (E[t]) (E[t])).comp J, (WithLp.sndL 1 ℝ (E[t]) (E[t])).comp J,
    hJ, fun F ↦ (WithLp.prod_norm_eq_of_L1 (J F)).ge.trans (hJnorm F),
    fun F hF ↦ (hY (J F)).1 (hJreal F hF)⟩

end NLW
