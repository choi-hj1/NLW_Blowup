module

public import NLW.Acoustic.BaseFamilyOuterPrefixEnergy
import all NLW.Acoustic.BaseFamilyOuterPrefixEnergy
import all NLW.Acoustic.FinitePhysicalMixedTame
import all NLW.Acoustic.FinitePhysicalMixedWords
import all NLW.Acoustic.FiniteNonlinearCauchy
import all NLW.Acoustic.FiniteNonlinearTrace
import NLW.Acoustic.FiniteNonlinearTopOrder
import NLW.Acoustic.FiniteTrialEmbedding
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Sup norms of mixed words from their square integrals

Section 6.2, the Sobolev embedding for (6.11) on the torus times the sphere, applied to sections
that carry time derivatives. Four tangential letters bound the supremum, with a constant linear in
the radius `J`.
-/

public section

namespace NLW

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

local notation "X" => OuterTorus × UnitSphere
local notation "μ" => outerTransverseMeasure
local notation "L" => ShiftedAcousticTangentialLetter
local notation "Vec" => Fin 6 → ℝ
local notation "flow" => finiteAcousticTangentialFlow
local notation "MixedLetter" => AcousticMixedLetter
local notation "mixedJet" => finiteAcousticMixedJet
local notation "ω" => mixedWordWeight
local notation "toL2" => shiftedAcousticArrayToL2

local instance instCompactSpaceUnitSphereBaseFamilyOuterPrefixEmbedding :
    CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

theorem integrable_of_continuous_outerTransverse {f : X → ℝ} (hf : Continuous f) :
    Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The norm of the square-integrable class of a continuous section is the
integral of its Euclidean square. -/
theorem norm_sq_shiftedAcousticArrayToL2 (g : C(X, Vec)) :
    ‖toL2 g‖ ^ 2 = ∫ x, ∑ i, g x i ^ 2 ∂μ := by
  rw [PiLp.norm_sq_eq_of_L2, integral_finsetSum _ fun i _ ↦
    integrable_of_continuous_outerTransverse (by fun_prop)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [shiftedAcousticArrayToL2_component, ← real_inner_self_eq_norm_sq,
    ContinuousMap.inner_toLp]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  change g x i * g x i = g x i ^ 2
  ring

/-- A continuous derivative along a tangential flow at every point is a
derivative of the square-integrable translates. -/
theorem hasShiftedAcousticTangentialDeriv_of_flow {J : ℝ} {j : L} {u w : C(X, Vec)}
    (h : ∀ r x, HasDerivAt (fun s ↦ u (flow J j s x)) (w (flow J j r x)) r) :
    HasShiftedAcousticTangentialDeriv J j (toL2 u) (toL2 w) := by
  let W : C(ℝ, C(X, Vec)) := ContinuousMap.curry
    ⟨fun p : ℝ × X ↦ w (flow J j p.1 p.2),
      w.continuous.comp (continuous_finiteAcousticTangentialFlow J j)⟩
  have hW : HasDerivAt (fun r : ℝ ↦ u + ∫ s in (0 : ℝ)..r, W s) (W 0) 0 :=
    (intervalIntegral.integral_hasDerivAt_right (W.continuous.intervalIntegrable _ _)
      W.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
      W.continuous.continuousAt).const_add u
  have he : (fun r : ℝ ↦ u + ∫ s in (0 : ℝ)..r, W s) = fun r ↦ u.comp (flow J j r) := by
    funext r
    ext x : 1
    let ev : C(X, Vec) →L[ℝ] Vec := ContinuousMap.evalCLM ℝ x
    have hi : (∫ s in (0 : ℝ)..r, W s) x = ∫ s in (0 : ℝ)..r, w (flow J j s x) :=
      (ev.intervalIntegral_comp_comm (W.continuous.intervalIntegrable 0 r)).symm
    have hf := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := r)
      (fun s _ ↦ h s x)
      ((w.continuous.comp ((continuous_finiteAcousticTangentialFlow J j).comp
        (continuous_id.prodMk continuous_const))).intervalIntegrable _ _)
    change u x + (∫ s in (0 : ℝ)..r, W s) x = u (flow J j r x)
    rw [hi, hf, finiteAcousticTangentialFlow_zero, ContinuousMap.id_apply]
    abel
  have hW₀ : W 0 = w := by
    ext x : 1
    change w (flow J j 0 x) = w x
    rw [finiteAcousticTangentialFlow_zero, ContinuousMap.id_apply]
  rw [he, hW₀] at hW
  have hd := (toL2).hasFDerivAt.comp_hasDerivAt 0 hW
  simpa only [HasShiftedAcousticTangentialDeriv, Function.comp_def,
    shiftedAcousticArrayToL2_comp_tangentialFlow] using hd

/-- Section 6.2, the Sobolev embedding for (6.11): the supremum of a continuous section with four
square-integrable tangential orders. -/
theorem norm_le_of_shiftedAcousticTangentialWords {J : ℝ} (hJ : 4 ≤ J) (g : C(X, Vec))
    (d : List L → L2Array (Fin 6) outerTransverseMeasure)
    (hd : ∀ p, p.length ≤ 4 → HasShiftedAcousticTangentialWord J p (toL2 g) (d p)) :
    ‖g‖ ≤ (536 * √(4 * Real.pi * J ^ 2)) * √(∑ p ∈ graphWordsThrough L 4, ‖d p‖ ^ 2) := by
  have htrace := tendsto_shiftedAcousticArrayLift_trace (J := J) (m := 4)
    (C := 536 * √(4 * Real.pi * J ^ 2))
    (fun _ z ↦ norm_shiftedAcousticTrialArrayLift_le hJ z) g d hd
  have hproj := (finiteAcousticWordBound_iff_projected J 4 (toL2 g) _).mp ⟨d, hd, le_rfl⟩
  refine le_of_tendsto htrace.norm (Eventually.of_forall fun N ↦ ?_)
  exact (norm_shiftedAcousticTrialArrayLift_le hJ _).trans
    (mul_le_mul_of_nonneg_left (hproj N) (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))

/-- The numerical constant of the embedding for mixed words. -/
noncomputable def mixedEmbeddingConstant : ℝ :=
  536 * √(4 * Real.pi) * √((graphWordsThrough L 4).card : ℝ)

theorem mixedEmbeddingConstant_nonneg : 0 ≤ mixedEmbeddingConstant := by
  unfold mixedEmbeddingConstant
  positivity

/-- The square integral of all weighted mixed words through order `l`, with
the weight `θ` on the potential. -/
noncomputable def weightedWordSquare (θ lam tau a b : ℝ) (l : ℕ) (G : List L → ℝ → C(X, Vec))
    (s : ℝ) : ℝ :=
  ∑ v ∈ graphWordsThrough MixedLetter l, ‖toL2 (weightedMixedWord θ lam tau a b G v s)‖ ^ 2

theorem weightedWordSquare_nonneg (θ lam tau a b : ℝ) (l : ℕ) (G : List L → ℝ → C(X, Vec))
    (s : ℝ) : 0 ≤ weightedWordSquare θ lam tau a b l G s :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The weight of the potential costs at most `θ⁻¹` in the square integral. -/
theorem mul_norm_toL2_le_norm_scale {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (g : C(X, Vec)) :
    θ * ‖toL2 g‖ ≤
      ‖toL2 (ContinuousLinearMap.compLeftContinuous ℝ X (outgoingScaleVec θ) g)‖ := by
  refine (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp ?_
  rw [mul_pow, norm_sq_shiftedAcousticArrayToL2, norm_sq_shiftedAcousticArrayToL2,
    ← integral_const_mul]
  refine integral_mono (integrable_of_continuous_outerTransverse (by fun_prop))
    (integrable_of_continuous_outerTransverse (by fun_prop)) fun x ↦ ?_
  change θ ^ 2 * (∑ i, g x i ^ 2) ≤ ∑ i, outgoingScaleVec θ (g x) i ^ 2
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [outgoingScaleVec_apply, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hθ.le (le_outgoingPotentialWeight hθ₁ i) 2) (sq_nonneg _)

section Evolution

variable {mode : FiniteGraphNormalization} {ε : ℝ} {hε : ε ≠ 0} {α ℓ δ γ J : ℝ} {Ω : ℝ × ℝ}
  {B : ℝ → C(X, FiniteAcousticBackground)} {a b c : ℝ} {k : ℕ} {g : C(X, Vec)}
  {G : List L → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}

/-- Section 6.2, the Sobolev embedding for (6.11), for a mixed word: four more tangential letters
bound the supremum by the weighted square integrals. The loss is `J` and the inverse of the smallest
weight. -/
theorem FiniteAcousticLocalEvolution.norm_mixedJet_le_weightedWordSquare
    (hL : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k g G V)
    (hc : 0 < c) (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground)
    (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (x : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), x) = F (t, (θ, x)))
    (hJ : 4 ≤ J) {θ lam tau w₀ : ℝ} {l : ℕ} (hθ : 0 < θ) (hθ₁ : θ ≤ 1) (hw₀ : 0 < w₀)
    (hω : ∀ p : List MixedLetter, p.length ≤ l → w₀ ≤ θ * ω lam tau p)
    (v : List MixedLetter) (hvl : v.length + 4 ≤ l) (hvk : v.length + 4 ≤ k)
    {t : ℝ} (ht : t ∈ Ioo a b) (x : X) :
    ‖mixedJet 1 G v t x‖ ≤
      mixedEmbeddingConstant * J * w₀⁻¹ * √(weightedWordSquare θ lam tau a b l G t) := by
  let n := mixedTime v
  let z (p : List L) : C(X, Vec) := iteratedDeriv n (G (p ++ mixedSpace v)) t
  have ho := mixed_order v
  have hd (p : List L) (hp : p.length ≤ 4) :
      HasShiftedAcousticTangentialWord J p (toL2 (z [])) (toL2 (z p)) := by
    induction p with
    | nil => rfl
    | cons j p ih =>
      have hp' : p.length < 4 := Nat.lt_of_succ_le hp
      refine ⟨toL2 (z p), ih hp'.le, hasShiftedAcousticTangentialDeriv_of_flow fun r y ↦ ?_⟩
      exact hasDerivAt_mixedJet_flow (hL.contDiffOn_words hc F hF hB)
        (fun s hs q hq i r y ↦
          (ContinuousMap.evalCLM ℝ y : C(X, Vec) →L[ℝ] Vec).hasFDerivAt.comp_hasDerivAt r
            (hL.2.2.2.1 s (Ioo_subset_Icc_self hs) q hq i r))
        n (p ++ mixedSpace v) (by rw [List.length_append]; omega) ht j r y
  have hz := norm_le_of_shiftedAcousticTangentialWords hJ (z []) (fun p ↦ toL2 (z p)) hd
  set E := weightedWordSquare θ lam tau a b l G t with hE
  have hE₀ : 0 ≤ E := weightedWordSquare_nonneg ..
  have hterm (p : List L) (hp : p ∈ graphWordsThrough L 4) :
      ‖toL2 (z p)‖ ^ 2 ≤ w₀⁻¹ ^ 2 * E := by
    let q : List MixedLetter := p.map some ++ v
    have hs : mixedSpace (p.map some) = p ∧ mixedTime (p.map some) = 0 := by
      have h := mixed_normal_form 0 p
      simpa only [List.replicate_zero, List.nil_append] using And.intro h.2 h.1
    have hqs : mixedSpace q = p ++ mixedSpace v := by rw [mixedSpace_append, hs.1]
    have hqt : mixedTime q = n := by rw [mixedTime_append, hs.2, zero_add]
    have hql : q.length ≤ l := by
      have := mem_graphWordsThrough.mp hp
      simp only [q, List.length_append, List.length_map]
      omega
    have hω' := hω q hql
    have hωp : 0 < ω lam tau q := pos_of_mul_pos_right (hw₀.trans_le hω') hθ.le
    let Pz := ContinuousLinearMap.compLeftContinuous ℝ X (outgoingScaleVec θ) (z p)
    have hU : weightedMixedWord θ lam tau a b G q t = ω lam tau q • Pz := by
      ext y : 1
      rw [weightedMixedWord_apply θ lam tau G q ht y]
      simp only [finiteAcousticMixedJet, hqs, hqt, one_pow, one_smul, smul_apply]
      rfl
    have hle : ‖toL2 (weightedMixedWord θ lam tau a b G q t)‖ ^ 2 ≤ E :=
      Finset.single_le_sum
        (f := fun q ↦ ‖toL2 (weightedMixedWord θ lam tau a b G q t)‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (mem_graphWordsThrough.mpr hql)
    rw [hU, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hωp] at hle
    have hlow : w₀ * ‖toL2 (z p)‖ ≤ ω lam tau q * ‖toL2 Pz‖ := by
      calc
        _ ≤ θ * ω lam tau q * ‖toL2 (z p)‖ := mul_le_mul_of_nonneg_right hω' (norm_nonneg _)
        _ = ω lam tau q * (θ * ‖toL2 (z p)‖) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (mul_norm_toL2_le_norm_scale hθ hθ₁ (z p)) hωp.le
    have hsq : w₀ ^ 2 * ‖toL2 (z p)‖ ^ 2 ≤ E := by
      rw [← mul_pow]
      exact (pow_le_pow_left₀ (by positivity) hlow 2).trans hle
    rw [inv_pow, inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
    exact hsq
  have hsum : √(∑ p ∈ graphWordsThrough L 4, ‖toL2 (z p)‖ ^ 2) ≤
      √((graphWordsThrough L 4).card : ℝ) * (w₀⁻¹ * √E) := by
    calc
      _ ≤ √(((graphWordsThrough L 4).card : ℝ) * (w₀⁻¹ ^ 2 * E)) := by
        apply Real.sqrt_le_sqrt
        refine (Finset.sum_le_sum hterm).trans_eq ?_
        rw [Finset.sum_const, nsmul_eq_mul]
      _ = _ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul (sq_nonneg _),
          Real.sqrt_sq (inv_nonneg.mpr hw₀.le)]
  have hsqJ : √(4 * Real.pi * J ^ 2) = √(4 * Real.pi) * J := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith only [hJ])]
  have hx : mixedJet 1 G v t x = z [] x := by
    simp only [finiteAcousticMixedJet, one_pow, one_smul, z, List.nil_append, n]
  rw [hx]
  refine ((z []).norm_coe_le_norm x).trans (hz.trans ?_)
  rw [hsqJ]
  have hJ₀ : 0 ≤ J := by linarith only [hJ]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq ?_
  unfold mixedEmbeddingConstant
  ring

end Evolution

end NLW
