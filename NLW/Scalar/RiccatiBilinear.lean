module

public import NLW.Scalar.WienerConvolutionCLM
public import NLW.Scalar.RiccatiSlab
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Bilinear Wiener operators for the Riccati equation (Section 8.8, Lemma 8.12)

Convolution by the fixed potential acts on the Wiener product of the two
inputs. A continuous linear lift composes this bilinear operation with a
scale-dependent multiplier, so logarithmic differentiation acts on the
multiplier alone.
-/

public section

open scoped ContDiff lp Topology

namespace NLW

section Postcomposition

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Postcompose a fixed continuous bilinear map with a varying continuous linear map. -/
noncomputable def postcompBilinearCLM (B : E →L[ℝ] E →L[ℝ] E) :
    (E →L[ℝ] F) →L[ℝ] (E →L[ℝ] E →L[ℝ] F) :=
  ((ContinuousLinearMap.compL ℝ E (E →L[ℝ] E) (E →L[ℝ] F)).flip B).comp
    (ContinuousLinearMap.compL ℝ E E F)

/-- The lift applies the linear operator to the value of the bilinear map. -/
@[simp] theorem postcompBilinearCLM_apply (B : E →L[ℝ] E →L[ℝ] E)
    (L : E →L[ℝ] F) (x y : E) :
    postcompBilinearCLM B L x y = L (B x y) := by
  rw [postcompBilinearCLM, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply]

/-- The norm of a postcomposed bilinear map is bounded by the product of the norms. -/
theorem norm_postcompBilinearCLM_apply_le (B : E →L[ℝ] E →L[ℝ] E) (L : E →L[ℝ] F) :
    ‖postcompBilinearCLM B L‖ ≤ ‖B‖ * ‖L‖ := by
  refine ContinuousLinearMap.opNorm_le_bound₂ (postcompBilinearCLM B L)
    (mul_nonneg (norm_nonneg B) (norm_nonneg L)) fun x y => ?_
  rw [postcompBilinearCLM_apply]
  calc
    ‖L (B x y)‖ ≤ ‖L‖ * ‖B x y‖ := L.le_opNorm _
    _ ≤ ‖L‖ * (‖B‖ * ‖x‖ * ‖y‖) :=
      mul_le_mul_of_nonneg_left (B.le_opNorm₂ x y) (norm_nonneg L)
    _ = (‖B‖ * ‖L‖) * ‖x‖ * ‖y‖ := by
      rw [← mul_assoc ‖L‖ (‖B‖ * ‖x‖), ← mul_assoc ‖L‖ ‖B‖, mul_comm ‖L‖ ‖B‖]

/-- The operator norm of the lift is bounded by the norm of the fixed bilinear map. -/
theorem norm_postcompBilinearCLM_le (B : E →L[ℝ] E →L[ℝ] E) :
    ContinuousLinearMap.opNorm (𝕜 := ℝ) (𝕜₂ := ℝ)
      (E := E →L[ℝ] F) (F := E →L[ℝ] E →L[ℝ] F) (postcompBilinearCLM B) ≤ ‖B‖ := by
  unfold ContinuousLinearMap.opNorm
  exact csInf_le ⟨0, fun _ hc => hc.1⟩
    ⟨norm_nonneg B, norm_postcompBilinearCLM_apply_le B⟩

/-- Logarithmic derivatives commute with continuous linear maps on an open smoothness domain. -/
theorem iteratedLogDeriv_clm_comp (L : E →L[ℝ] F) {s : Set ℝ} (hs : IsOpen s)
    {f : ℝ → E} (hf : ContDiffOn ℝ ∞ f s) (n : ℕ) {k : ℝ} (hk : k ∈ s) :
    iteratedLogDeriv n (L ∘ f) k = L (iteratedLogDeriv n f k) := by
  induction n generalizing k with
  | zero => rw [iteratedLogDeriv_zero, iteratedLogDeriv_zero, Function.comp_apply]
  | succ n ih =>
    have hnear : ∀ᶠ q in 𝓝 k, q ∈ s := hs.mem_nhds hk
    have he : iteratedLogDeriv n (L ∘ f) =ᶠ[𝓝 k] L ∘ iteratedLogDeriv n f :=
      hnear.mono fun q hq => ih hq
    have hdiff : DifferentiableAt ℝ (iteratedLogDeriv n f) k :=
      ((contDiffOn_iteratedLogDeriv hs hf n k hk).contDiffAt
        (hs.mem_nhds hk)).differentiableAt (by simp)
    have hd := L.hasFDerivAt.comp_hasDerivAt k hdiff.hasDerivAt
    rw [iteratedLogDeriv_succ, iteratedLogDeriv_succ,
      (hd.congr_of_eventuallyEq he).deriv, map_smul]

end Postcomposition

local notation "X" => ℓ¹(ℤ, ℂ)

variable {a : ℝ} {V : ℤ → ℂ}

/-- Convolution of the two inputs followed by convolution with the encoded potential. -/
noncomputable def riccatiPotentialProduct (ha : 0 ≤ a) (hV : WienerSummable a V) :
    X →L[ℝ] X →L[ℝ] X :=
  postcompBilinearCLM (wienerProduct a ha) (wienerProduct a ha (wienerEncode a V hV))

/-- The fixed bilinear operation is two applications of the Wiener product. -/
theorem riccatiPotentialProduct_apply (ha : 0 ≤ a) (hV : WienerSummable a V) (x y : X) :
    riccatiPotentialProduct ha hV x y =
      wienerProduct a ha (wienerEncode a V hV) (wienerProduct a ha x y) := by
  rw [riccatiPotentialProduct, postcompBilinearCLM_apply]

/-- Decoding recovers the potential convolved with the convolution of the two inputs. -/
@[simp] theorem wienerDecode_riccatiPotentialProduct (ha : 0 ≤ a) (hV : WienerSummable a V)
    (x y : X) :
    wienerDecode a (riccatiPotentialProduct ha hV x y) =
      wienerConv V (wienerConv (wienerDecode a x) (wienerDecode a y)) := by
  rw [riccatiPotentialProduct_apply, wienerDecode_product, wienerDecode_encode,
    wienerDecode_product]

/-- The norm of the fixed bilinear map is bounded by the Wiener norm of the potential. -/
theorem norm_riccatiPotentialProduct_le (ha : 0 ≤ a) (hV : WienerSummable a V) :
    ‖riccatiPotentialProduct ha hV‖ ≤ wienerNorm a V := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (wienerNorm_nonneg a V) fun x y => ?_
  rw [riccatiPotentialProduct_apply]
  calc
    _ ≤ ‖wienerEncode a V hV‖ * ‖wienerProduct a ha x y‖ :=
      norm_wienerProduct_apply_le a ha _ _
    _ ≤ _ := by
      rw [norm_wienerEncode, mul_assoc]
      exact mul_le_mul_of_nonneg_left (norm_wienerProduct_apply_le a ha x y)
        (wienerNorm_nonneg a V)

/-- Lift a continuous linear operator to its composition with the fixed Wiener operation. -/
noncomputable def riccatiBilinearLift (ha : 0 ≤ a) (hV : WienerSummable a V) :
    (X →L[ℝ] X) →L[ℝ] (X →L[ℝ] X →L[ℝ] X) :=
  postcompBilinearCLM (riccatiPotentialProduct ha hV)

/-- The lifted operator applies the original operator to the fixed Wiener product. -/
@[simp] theorem riccatiBilinearLift_apply (ha : 0 ≤ a) (hV : WienerSummable a V)
    (L : X →L[ℝ] X) (x y : X) :
    riccatiBilinearLift ha hV L x y = L (riccatiPotentialProduct ha hV x y) := by
  rw [riccatiBilinearLift, postcompBilinearCLM_apply]

/-- The lift has operator norm at most the Wiener norm of the potential. -/
theorem norm_riccatiBilinearLift_le (ha : 0 ≤ a) (hV : WienerSummable a V) :
    ContinuousLinearMap.opNorm (𝕜 := ℝ) (𝕜₂ := ℝ)
      (E := X →L[ℝ] X) (F := X →L[ℝ] X →L[ℝ] X) (riccatiBilinearLift ha hV) ≤
      wienerNorm a V :=
  (norm_postcompBilinearCLM_le (riccatiPotentialProduct ha hV)).trans
    (norm_riccatiPotentialProduct_le ha hV)

/-- The bilinear operator norm is bounded by the potential norm times the multiplier norm. -/
theorem norm_riccatiBilinearLift_apply_le (ha : 0 ≤ a) (hV : WienerSummable a V)
    (L : X →L[ℝ] X) :
    ‖riccatiBilinearLift ha hV L‖ ≤ wienerNorm a V * ‖L‖ :=
  (norm_postcompBilinearCLM_apply_le (riccatiPotentialProduct ha hV) L).trans
    (mul_le_mul_of_nonneg_right (norm_riccatiPotentialProduct_le ha hV) (norm_nonneg L))

/-- Lifting preserves smoothness of a scale-dependent operator family. -/
theorem contDiffOn_riccatiBilinearLift_comp (ha : 0 ≤ a) (hV : WienerSummable a V)
    {s : Set ℝ} {L : ℝ → X →L[ℝ] X} (hL : ContDiffOn ℝ ∞ L s) :
    ContDiffOn ℝ ∞ (riccatiBilinearLift ha hV ∘ L) s := by
  exact (ContinuousLinearMap.contDiff (n := ∞) (E := X →L[ℝ] X)
    (F := X →L[ℝ] X →L[ℝ] X) (riccatiBilinearLift ha hV)).comp_contDiffOn hL

/-- The iterated scale derivative of the lifted family is the lift of the derivative. -/
theorem iteratedLogDeriv_riccatiBilinearLift (ha : 0 ≤ a) (hV : WienerSummable a V)
    {s : Set ℝ} (hs : IsOpen s) {L : ℝ → X →L[ℝ] X} (hL : ContDiffOn ℝ ∞ L s)
    (n : ℕ) {k : ℝ} (hk : k ∈ s) :
    iteratedLogDeriv n (riccatiBilinearLift ha hV ∘ L) k =
      riccatiBilinearLift ha hV (iteratedLogDeriv n L k) :=
  iteratedLogDeriv_clm_comp (E := X →L[ℝ] X) (F := X →L[ℝ] X →L[ℝ] X)
    (riccatiBilinearLift ha hV) hs hL n hk

/-- At fixed inputs the iterated scale derivative acts on their fixed Wiener product. -/
theorem iteratedLogDeriv_riccatiBilinearLift_apply (ha : 0 ≤ a) (hV : WienerSummable a V)
    {s : Set ℝ} (hs : IsOpen s) {L : ℝ → X →L[ℝ] X} (hL : ContDiffOn ℝ ∞ L s)
    (n : ℕ) {k : ℝ} (hk : k ∈ s) (x y : X) :
    iteratedLogDeriv n (riccatiBilinearLift ha hV ∘ L) k x y =
      iteratedLogDeriv n L k (riccatiPotentialProduct ha hV x y) := by
  rw [iteratedLogDeriv_riccatiBilinearLift ha hV hs hL n hk, riccatiBilinearLift_apply]

/-- The iterated scale derivative retains the operator norm bound of the lift. -/
theorem norm_iteratedLogDeriv_riccatiBilinearLift_le (ha : 0 ≤ a) (hV : WienerSummable a V)
    {s : Set ℝ} (hs : IsOpen s) {L : ℝ → X →L[ℝ] X} (hL : ContDiffOn ℝ ∞ L s)
    (n : ℕ) {k : ℝ} (hk : k ∈ s) :
    ‖iteratedLogDeriv n (riccatiBilinearLift ha hV ∘ L) k‖ ≤
      wienerNorm a V * ‖iteratedLogDeriv n L k‖ := by
  rw [iteratedLogDeriv_riccatiBilinearLift ha hV hs hL n hk]
  exact norm_riccatiBilinearLift_apply_le ha hV _

end NLW
