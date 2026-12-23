module

public import NLW.Acoustic.ShiftedCompletedGalerkin
public import NLW.Acoustic.ShiftedRotationBracket
import all NLW.Acoustic.ShiftedTorusContinuation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Commuted energy estimate with finitely differentiable coefficients

Lemma 6.5 and Theorem 3(i): the linear symmetric system on the graphs `κ = B(s)` is commuted with
tangential words of a fixed length. The background graph has only finitely many derivatives, so its
coefficients do not lie in a space stable under all the tangential derivations, as
`exists_uniform_shifted_projected_word_bound` requires. On each trial space the commutator with a
tangential generator is a derivation of the whole algebra of compressed operators, and through the
available order its words are the compressions of the coefficient jets. This gives the energy bound
with constants which do not depend on the cutoff.
-/

public section

namespace NLW

open Set Filter MeasureTheory
open scoped InnerProductSpace Topology BigOperators

local notation "H" => L2Array (Fin 6) outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "D" => shiftedAcousticTrialTangentialDeriv

/-- The commutator with a tangential generator on the operators of a trial
space. -/
private noncomputable def shiftedCloseGraphDerivation (N : ℕ) (J : ℝ) (i : Letter) :
    (shiftedAcousticTrial N →L[ℝ] shiftedAcousticTrial N) →ₗ[ℝ]
      (shiftedAcousticTrial N →L[ℝ] shiftedAcousticTrial N) where
  toFun d := (D N J i).comp d - d.comp (D N J i)
  map_add' d e := by
    ext1 x
    simp only [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp, sub_apply, add_apply]
    abel
  map_smul' r d := by
    simp only [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, smul_sub,
      RingHom.id_apply]

/-- Extension of an operator of the trial space by zero on the orthogonal
complement. -/
private noncomputable def shiftedCloseGraphExtend (N : ℕ) :
    (shiftedAcousticTrial N →L[ℝ] shiftedAcousticTrial N) →ₗ[ℝ] H →L[ℝ] H where
  toFun d := (shiftedAcousticTrial N).subtypeL.comp
    (d.comp (shiftedAcousticTrial N).orthogonalProjectionOnto)
  map_add' d e := by
    simp only [ContinuousLinearMap.comp_add, ContinuousLinearMap.add_comp]
  map_smul' r d := by
    simp only [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, RingHom.id_apply]

private theorem shiftedCloseGraphExtend_apply (N : ℕ)
    (d : shiftedAcousticTrial N →L[ℝ] shiftedAcousticTrial N) (x : H) :
    shiftedCloseGraphExtend N d x =
      (d ((shiftedAcousticTrial N).orthogonalProjectionOnto x) : H) := rfl

private theorem shiftedCloseGraph_compression_extend (N : ℕ)
    (d : shiftedAcousticTrial N →L[ℝ] shiftedAcousticTrial N) :
    graphGalerkinCompression (shiftedAcousticTrial N) (shiftedCloseGraphExtend N d) = d := by
  ext1 x
  change (shiftedAcousticTrial N).orthogonalProjectionOnto
    (d ((shiftedAcousticTrial N).orthogonalProjectionOnto (x : H)) : H) = d x
  rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self,
    Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]

private theorem norm_shiftedCloseGraphExtend_le (N : ℕ)
    (d : shiftedAcousticTrial N →L[ℝ] shiftedAcousticTrial N) :
    ‖shiftedCloseGraphExtend N d‖ ≤ ‖d‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ d.opNorm_nonneg fun x => ?_
  rw [shiftedCloseGraphExtend_apply]
  change ‖d ((shiftedAcousticTrial N).orthogonalProjectionOnto x)‖ ≤ _
  exact (d.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((shiftedAcousticTrial N).norm_orthogonalProjectionOnto_apply_le x) d.opNorm_nonneg)

private theorem norm_shiftedCloseGraphExtend_compression_le (N : ℕ) (A : H →L[ℝ] H) :
    ‖shiftedCloseGraphExtend N (graphGalerkinCompression (shiftedAcousticTrial N) A)‖ ≤ ‖A‖ :=
  (norm_shiftedCloseGraphExtend_le N _).trans (norm_graphGalerkinCompression_le _ A)

private theorem isSymmetric_shiftedCloseGraphExtend (N : ℕ) {A : H →L[ℝ] H}
    (hA : (A : H →ₗ[ℝ] H).IsSymmetric) :
    (shiftedCloseGraphExtend N (graphGalerkinCompression (shiftedAcousticTrial N) A) :
      H →ₗ[ℝ] H).IsSymmetric := by
  intro x y
  let V := shiftedAcousticTrial N
  change inner ℝ (V.starProjection (A (V.starProjection x))) y =
    inner ℝ x (V.starProjection (A (V.starProjection y)))
  rw [V.inner_starProjection_left_eq_right, ← V.inner_starProjection_left_eq_right x]
  exact hA _ _

private theorem hasDerivAt_shiftedCloseGraphExtend (N : ℕ) {A : ℝ → H →L[ℝ] H} {A' : H →L[ℝ] H}
    {t : ℝ} (hA : HasDerivAt A A' t) :
    HasDerivAt (fun s => shiftedCloseGraphExtend N
      (graphGalerkinCompression (shiftedAcousticTrial N) (A s)))
      (shiftedCloseGraphExtend N (graphGalerkinCompression (shiftedAcousticTrial N) A')) t := by
  let P : H →L[ℝ] H := (shiftedAcousticTrial N).starProjection
  have h := (hasDerivAt_const t P).clm_comp (hA.clm_comp (hasDerivAt_const t P))
  simp only [ContinuousLinearMap.comp_zero, ContinuousLinearMap.zero_comp, add_zero,
    zero_add] at h
  exact h

/-- Through the available order the commutator words of a compressed
coefficient are the compressions of its jet. -/
private theorem shiftedCloseGraph_word_compression (N : ℕ) {J : ℝ} {m : ℕ}
    (X : List Letter → H →L[ℝ] H)
    (hX : ∀ p, p.length < m → ∀ i, HasShiftedCoefficientDeriv J i (X p) (X (i :: p)))
    (w : List Letter) (hw : w.length ≤ m) :
    graphCoefficientWord (shiftedCloseGraphDerivation N J) w
        (graphGalerkinCompression (shiftedAcousticTrial N) (X [])) =
      graphGalerkinCompression (shiftedAcousticTrial N) (X w) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    have hw' : w.length < m := by simpa only [List.length_cons, Nat.succ_le_iff] using hw
    change shiftedCloseGraphDerivation N J i (graphCoefficientWord _ w _) = _
    rw [ih hw'.le]
    ext1 x
    change D N J i (graphGalerkinCompression (shiftedAcousticTrial N) (X w) x) -
      graphGalerkinCompression (shiftedAcousticTrial N) (X w) (D N J i x) = _
    rw [shifted_trial_deriv_compression (hX w hw' i) N x, add_sub_cancel_right]

/-- Lemma 6.5 and Lemma B.4(i): the energy of the tangential words of length at most `m` of a
Galerkin solution is bounded uniformly in the cutoff. The mass `A`, the fluxes `S` and the lower
order term `Q` only have coefficient jets through order `m`, as is the case on the actual background
graph. -/
theorem exists_shifted_projected_word_bound_of_coefficient_jets
    (A Q : ℝ → List Letter → H →L[ℝ] H) (S : ℝ → Letter → List Letter → H →L[ℝ] H)
    (A' : ℝ → H →L[ℝ] H) (f : ℝ → H) {m : ℕ} (hm : 1 ≤ m) {a b c B₀ T F J : ℝ}
    (hab : a ≤ b) (hc : 0 < c) (hB : 0 ≤ B₀) (hT : 0 ≤ T)
    (hA : ∀ t ∈ Icc a b, HasDerivAt (fun s => A s []) (A' t) t)
    (hAt : ∀ t ∈ Icc a b, ‖A' t‖ ≤ T)
    (hf : ContinuousOn f (Icc a b))
    (hsym : ∀ t ∈ Icc a b, (A t [] : H →ₗ[ℝ] H).IsSymmetric ∧
      ∀ j, (S t j [] : H →ₗ[ℝ] H).IsSymmetric)
    (hcoer : ∀ t ∈ Icc a b, ∀ z : H, c * ‖z‖ ^ 2 ≤ inner ℝ z (A t [] z))
    (hcoeff : ∀ t ∈ Icc a b, ∀ w : List Letter, w.length ≤ m →
      ‖A t w‖ ≤ B₀ ∧ ‖Q t w‖ ≤ B₀ ∧ ∀ j, ‖S t j w‖ ≤ B₀)
    (hder : ∀ t ∈ Icc a b, ∀ p : List Letter, p.length < m → ∀ i,
      HasShiftedCoefficientDeriv J i (A t p) (A t (i :: p)) ∧
      HasShiftedCoefficientDeriv J i (Q t p) (Q t (i :: p)) ∧
      ∀ j, HasShiftedCoefficientDeriv J i (S t j p) (S t j (i :: p))) :
    ∃ U : ℝ, 0 ≤ U ∧ ∀ (N : ℕ) (u v : ℝ → shiftedAcousticTrial N),
      (∀ t ∈ Icc a b, HasDerivAt u (v t) t) →
      (∀ t ∈ Icc a b,
        graphGalerkinCompression (shiftedAcousticTrial N) (A t []) (v t) +
          (∑ j, graphGalerkinCompression (shiftedAcousticTrial N) (S t j []) (D N J j (u t))) =
        graphGalerkinCompression (shiftedAcousticTrial N) (Q t []) (u t) +
          (shiftedAcousticTrial N).orthogonalProjectionOnto (f t)) →
      (∀ w : List Letter, w.length ≤ m → ‖graphTangentialWord (D N J) w (u a)‖ ≤ F) →
      (∀ t ∈ Icc a b, ∀ w : List Letter, w.length ≤ m →
        ‖graphTangentialWord (D N J) w
          ((shiftedAcousticTrial N).orthogonalProjectionOnto (f t))‖ ≤ F) →
      ∀ t ∈ Icc a b, shiftedProjectedWordNorm J m (u t) ≤ U := by
  let β := shiftedAcousticTangentialBracket (shiftedAcousticRotationBracket J)
  let Kβ := ∑ i : Letter, ∑ j : Letter, ∑ l : Letter, |β i l j|
  have hKβ : 0 ≤ Kβ := Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hβsum (i j : Letter) : (∑ l, |β i l j|) ≤ Kβ := by
    apply (Finset.single_le_sum (f := fun j => ∑ l, |β i l j|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ j)).trans
    exact Finset.single_le_sum (f := fun r => ∑ j : Letter, ∑ l : Letter, |β r l j|)
      (fun r _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ => abs_nonneg (β r l j))
      (Finset.mem_univ i)
  let B₁ := (1 + Kβ) ^ m * B₀
  have hB₀₁ : B₀ ≤ B₁ := le_mul_of_one_le_left hB (one_le_pow₀ (by linarith only [hKβ]))
  have hB₁ : 0 ≤ B₁ := hB.trans hB₀₁
  let W := graphWordsThrough Letter m
  let I : ℝ := Fintype.card Letter
  let L := (2 : ℝ) ^ m * B₁
  let C := graphNormalWordConstant c L (I * B₁) I m
  let G := 2 * (W.card : ℝ) * (1 + L * (1 + C + I)) ^ 2
  let K := (T + I * B₁ + 1 + G) / c
  let E := (W.card : ℝ) * F ^ 2
  have hG : 0 ≤ G := by dsimp only [G]; positivity
  have hK : 0 ≤ K := by dsimp only [K, I]; positivity
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  refine ⟨Real.sqrt (Real.exp (K * (b - a)) * (B₁ * E + (b - a) * (G * E)) / c),
    Real.sqrt_nonneg _, ?_⟩
  intro N u v hu he hi hforcing t ht
  let V := shiftedAcousticTrial N
  let M := shiftedCloseGraphExtend N
  let δ := shiftedCloseGraphDerivation N J
  let cp (X : H →L[ℝ] H) : V →L[ℝ] V := graphGalerkinCompression V X
  have hMcp (X : H →L[ℝ] H) : ‖M (cp X)‖ ≤ ‖X‖ := norm_shiftedCloseGraphExtend_compression_le N X
  have hprod (i : Letter) (d : V →L[ℝ] V) (x : V) :
      D N J i (graphGalerkinCompression V (M d) x) =
        graphGalerkinCompression V (M (δ i d)) x + graphGalerkinCompression V (M d) (D N J i x) := by
    simp only [M, V, shiftedCloseGraph_compression_extend]
    change _ = (D N J i (d x) - d (D N J i x)) + d (D N J i x)
    rw [sub_add_cancel]
  have hword (s : ℝ) (hs : s ∈ Icc a b) (w : List Letter) (hw : w.length ≤ m) :
      ‖M (graphCoefficientWord δ w (cp (A s [])))‖ ≤ B₀ ∧
      ‖M (graphCoefficientWord δ w (cp (Q s [])))‖ ≤ B₀ ∧
        ∀ j, ‖M (graphCoefficientWord δ w (cp (S s j [])))‖ ≤ B₀ := by
    refine ⟨?_, ?_, fun j => ?_⟩
    · rw [shiftedCloseGraph_word_compression N (A s) (fun p hp i => (hder s hs p hp i).1) w hw]
      exact (hMcp _).trans (hcoeff s hs w hw).1
    · rw [shiftedCloseGraph_word_compression N (Q s) (fun p hp i => (hder s hs p hp i).2.1) w hw]
      exact (hMcp _).trans (hcoeff s hs w hw).2.1
    · rw [shiftedCloseGraph_word_compression N (S s j)
        (fun p hp i => (hder s hs p hp i).2.2 j) w hw]
      exact (hMcp _).trans ((hcoeff s hs w hw).2.2 j)
  let fp (s : ℝ) := V.orthogonalProjectionOnto (f s)
  have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hfp : ContinuousOn fp (Icc a t) :=
    V.orthogonalProjectionOnto.continuous.comp_continuousOn (hf.mono hsub)
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have he₀ : (∑ w ∈ W, inner ℝ (graphTangentialWord (D N J) w (u a) : H)
      (M (cp (A a [])) (graphTangentialWord (D N J) w (u a)))) ≤ B₁ * E := by
    rw [show E = ∑ _ ∈ W, F ^ 2 by simp [E], Finset.mul_sum]
    refine Finset.sum_le_sum fun w hw => ?_
    let x := graphTangentialWord (D N J) w (u a)
    have hAa : ‖M (cp (A a []))‖ ≤ B₁ :=
      (hMcp _).trans (((hcoeff a ha [] (Nat.zero_le m)).1).trans hB₀₁)
    calc
      inner ℝ (x : H) (M (cp (A a [])) x) ≤ ‖x‖ * ‖M (cp (A a [])) x‖ := real_inner_le_norm _ _
      _ ≤ ‖x‖ * (B₁ * ‖x‖) := mul_le_mul_of_nonneg_left
        ((M (cp (A a []))).le_of_opNorm_le hAa _) (norm_nonneg x)
      _ = B₁ * ‖x‖ ^ 2 := by ring
      _ ≤ B₁ * F ^ 2 := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg x) (hi w (mem_graphWordsThrough.mp hw)) 2) hB₁
  have hsrc (s : ℝ) (hs : s ∈ Icc a t) :
      G * (∑ w ∈ W, ‖graphTangentialWord (D N J) w (fp s)‖ ^ 2) ≤ G * E := by
    apply mul_le_mul_of_nonneg_left _ hG
    rw [show E = ∑ _ ∈ W, F ^ 2 by simp [E]]
    exact Finset.sum_le_sum fun w hw =>
      pow_le_pow_left₀ (norm_nonneg _) (hforcing s (hsub hs) w (mem_graphWordsThrough.mp hw)) 2
  have hsc : ContinuousOn (fun s => G * ∑ w ∈ W, ‖graphTangentialWord (D N J) w (fp s)‖ ^ 2)
      (Icc a t) :=
    continuousOn_const.mul (continuousOn_finsetSum _ fun w _ =>
      ((graphTangentialWord (D N J) w).continuous.comp_continuousOn hfp).norm.pow 2)
  have hInt := intervalIntegral.integral_mono_on (μ := volume) ht.1
    (hsc.intervalIntegrable_of_Icc ht.1) intervalIntegrable_const hsrc
  rw [intervalIntegral.integral_const, smul_eq_mul] at hInt
  have hcz (s : ℝ) (hs : s ∈ Icc a b) (z : V) :
      c * ‖z‖ ^ 2 ≤ inner ℝ (z : H) (M (cp (A s [])) z) := by
    have h₁ : inner ℝ (z : H) (M (cp (A s [])) z) = inner ℝ (z : H) (A s [] z) := by
      rw [← inner_graphGalerkinCompression V (M (cp (A s []))) z,
        ← inner_graphGalerkinCompression V (A s []) z]
      simp only [M, V, shiftedCloseGraph_compression_extend, cp]
    rw [h₁]
    exact hcoer s hs z
  have henergy := graph_projected_word_energy_le V (D N J) δ M β hprod
    (shiftedAcousticTrialTangentialDeriv_bracket N J)
    (inner_shiftedAcousticTrialTangentialDeriv_eq_neg N J)
    (fun s => cp (A s [])) (fun s => cp (Q s [])) (fun s j => cp (S s j []))
    (fun s => M (cp (A' s))) u v fp m ht.1 hc hB₁ hT
    (fun s hs => hasDerivAt_shiftedCloseGraphExtend N (hA s (hsub hs)))
    (fun s hs => (hMcp _).trans (hAt s (hsub hs)))
    (fun s hs => hu s (hsub hs)) hfp
    (fun s hs => ⟨isSymmetric_shiftedCloseGraphExtend N (hsym s (hsub hs)).1,
      fun j => isSymmetric_shiftedCloseGraphExtend N ((hsym s (hsub hs)).2 j)⟩)
    (fun s hs z => hcz s (hsub hs) z)
    (fun s hs => by
      simp only [M, V, shiftedCloseGraph_compression_extend, cp]
      exact he s (hsub hs))
    (fun s hs w hw => ⟨((hword s (hsub hs) w hw).1).trans hB₀₁,
      ((hword s (hsub hs) w hw).2.1).trans hB₀₁, fun j =>
      (norm_shifted_flux_coefficient_word_le M δ β hKβ hβsum w (fun j => cp (S s j [])) B₀ hB
        (fun q hq j => (hword s (hsub hs) q (hq.trans hw)).2.2 j) j).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith only [hKβ]) hw) hB)⟩)
    (fun s hs j => ((hword s (hsub hs) [j] (by simpa using hm)).2.2 j).trans hB₀₁)
  change c * (∑ w ∈ W, ‖graphTangentialWord (D N J) w (u t)‖ ^ 2) ≤
    Real.exp (K * (t - a)) *
      ((∑ w ∈ W, inner ℝ (graphTangentialWord (D N J) w (u a) : H)
        (M (cp (A a [])) (graphTangentialWord (D N J) w (u a)))) +
        ∫ s in a..t, G * ∑ w ∈ W, ‖graphTangentialWord (D N J) w (fp s)‖ ^ 2) at henergy
  apply Real.sqrt_le_sqrt
  apply (le_div_iff₀ hc).mpr
  rw [mul_comm _ c]
  apply henergy.trans
  have hlen : t - a ≤ b - a := sub_le_sub_right ht.2 a
  have htotal : 0 ≤ B₁ * E + (b - a) * (G * E) :=
    add_nonneg (mul_nonneg hB₁ hE) (mul_nonneg (sub_nonneg.mpr hab) (mul_nonneg hG hE))
  exact (mul_le_mul_of_nonneg_left
    (add_le_add he₀ (hInt.trans (mul_le_mul_of_nonneg_right hlen (mul_nonneg hG hE))))
    (Real.exp_pos _).le).trans
    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlen hK)) htotal)

end NLW
