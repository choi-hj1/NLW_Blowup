module

public import NLW.Acoustic.ShiftedCloseGraphClock
public import NLW.Acoustic.FiniteNonlinearCauchy
import all NLW.Acoustic.FiniteNonlinearCauchy
import all NLW.Acoustic.FiniteNonlinearEvolution
import all NLW.Acoustic.FiniteNonlinearGalerkin
import all NLW.Acoustic.ShiftedOuterSystemRealization
import all NLW.Acoustic.ShiftedTorusContinuation
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Classical solutions of the forward problem

Lemma 6.5, (6.6) and Theorem 3(i). The mass, the five fluxes, the lower order term and the source
are continuous fields on the torus and the sphere, with finitely many derivatives along the two
translations and the three rotations. The symmetric system with zero data has a solution which is
continuous together with its tangential words, five orders below the coefficients, and the equation
holds at every point.
-/

public section

namespace NLW

open Set Filter MeasureTheory
open scoped InnerProductSpace Topology BigOperators NNReal Matrix

local notation "X" => OuterTorus × UnitSphere
local notation "H" => L2Array (Fin 6) outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "D" => shiftedAcousticTrialTangentialDeriv
local notation "Trial" => shiftedAcousticTrial
local notation "Mat₆" => Fin 6 → Fin 6 → ℝ
local notation "Mul" => continuousMatrixMultiplier (ν := outerTransverseMeasure)

local instance shiftedCloseGraphClassicalCompactSphere : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

section Multipliers

/-- A uniform derivative of a continuous matrix along a tangential flow is a
derivative of its multiplier. -/
theorem hasShiftedCoefficientDeriv_of_continuous_flow {J : ℝ} {i : Letter} {P P' : C(X, Mat₆)}
    (h : HasDerivAt (fun r => P.comp (finiteAcousticTangentialFlow J i r)) P' 0) :
    HasShiftedCoefficientDeriv J i (Mul P) (Mul P') := by
  obtain ⟨a, ha, hd, hc⟩ := shifted_acoustic_matrix_multiplier_flow J i P P' h
  exact ⟨a, ha, hd, fun x => Eventually.of_forall fun r => hc r x⟩

/-- A uniform derivative of a continuous section along a tangential flow is a
strong tangential derivative. -/
theorem hasShiftedAcousticTangentialDeriv_of_continuous_flow {J : ℝ} {i : Letter}
    {g g' : C(X, Fin 6 → ℝ)}
    (h : HasDerivAt (fun r => g.comp (finiteAcousticTangentialFlow J i r)) g' 0) :
    HasShiftedAcousticTangentialDeriv J i (shiftedAcousticArrayToL2 g)
      (shiftedAcousticArrayToL2 g') := by
  have hd := shiftedAcousticArrayToL2.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h
  refine HasDerivAt.congr_of_eventuallyEq hd (Eventually.of_forall fun r => ?_)
  exact (shiftedAcousticArrayToL2_comp_tangentialFlow J i r g).symm

private theorem shiftedCloseGraph_multiplier_isSymmetric {P : C(X, Mat₆)}
    (hP : ∀ x, (Matrix.of (P x)).IsSymm) : (Mul P : H →ₗ[ℝ] H).IsSymmetric := by
  change ((continuousMatrixAction (ν := outerTransverseMeasure) P : H →L[ℝ] H) :
    H →ₗ[ℝ] H).IsSymmetric
  unfold continuousMatrixAction
  exact isSymmetric_l2MatrixMultiplier _ _ hP

private theorem shiftedCloseGraph_multiplier_coercive {P : C(X, Mat₆)} {c : ℝ}
    (hP : ∀ x (z : Fin 6 → ℝ), c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of (P x) *ᵥ z)) (z : H) :
    c * ‖z‖ ^ 2 ≤ inner ℝ z (Mul P z) := by
  change _ ≤ inner ℝ z (continuousMatrixAction P z)
  unfold continuousMatrixAction
  exact mul_norm_sq_le_inner_l2MatrixMultiplier _ _ hP z

end Multipliers

/-- Section words with five spare orders have continuous representatives, continuous in the
evolution variable (this passage from section norms to pointwise bounds is used for Theorem 3(i)).
-/
theorem exists_continuous_words_of_section_words {a b J : ℝ} {m : ℕ} (hJ : 4 ≤ J)
    (W : List Letter → ℝ → H)
    (hWc : ∀ w, w.length < m → ContinuousOn (W w) (Icc a b))
    (hW : ∀ (i : Letter) w, (i :: w).length < m → ∀ t ∈ Icc a b,
      HasShiftedAcousticTangentialDeriv J i (W w t) (W (i :: w) t)) :
    ∃ G : List Letter → ℝ → C(X, Fin 6 → ℝ), ∀ w, w.length + 4 < m →
      ContinuousOn (G w) (Icc a b) ∧
        ∀ t ∈ Icc a b, shiftedAcousticArrayToL2 (G w t) = W w t := by
  classical
  let u (n : ℕ) (t : ℝ) : Trial n := (Trial n).orthogonalProjectionOnto (W [] t)
  have hword (t : ℝ) (ht : t ∈ Icc a b) (w : List Letter) (hw : w.length < m) :
      HasShiftedAcousticTangentialWord J w (W [] t) (W w t) := by
    induction w with
    | nil => rfl
    | cons i w ih =>
      exact ⟨W w t, ih (by simp only [List.length_cons] at hw; omega), hW i w hw t ht⟩
  have hF (w : List Letter) (hw : w.length < m) :
      TendstoUniformlyOn (fun n t => (graphTangentialWord (D n J) w (u n t) : H)) (W w) atTop
        (Icc a b) := by
    have h := tendstoUniformlyOn_shiftedAcousticProjection_of_continuousOn isCompact_Icc
      (hWc w hw) (degree := fun n => n) tendsto_id
    rw [Metric.tendstoUniformlyOn_iff] at h ⊢
    intro ε hε
    filter_upwards [h ε hε] with n hn t ht
    have he : (graphTangentialWord (D n J) w (u n t) : H) = (Trial n).starProjection (W w t) :=
      graphTangentialWord_shiftedAcoustic_initialTrace n (hword t ht w hw)
    rw [he, dist_eq_norm]
    simpa only [dist_eq_norm, zero_sub, norm_neg] using hn t ht
  have hex (w : List Letter) (hw : w.length + 4 < m) :=
    exists_uniform_finiteAcoustic_lifted_word_limit (degree := fun n => n)
      (C := 536 * Real.sqrt (4 * Real.pi * J ^ 2)) (k := 4) (by positivity)
      (fun _ z => norm_shiftedAcousticTrialArrayLift_le hJ z) u
      (fun n => (Trial n).orthogonalProjectionOnto.continuous.comp_continuousOn
        (hWc [] (by simp; omega))) W hF w hw
  choose G hG using hex
  refine ⟨fun w => if hw : w.length + 4 < m then G w hw else 0, fun w hw => ?_⟩
  simp only [dite_eq_left hw]
  exact (hG w hw).2

private theorem shiftedCloseGraph_mulVec_injective {c : ℝ} (hc : 0 < c)
    {M : Matrix (Fin 6) (Fin 6) ℝ} (hM : ∀ z : Fin 6 → ℝ, c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (M *ᵥ z)) :
    IsUnit M.det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  have h := hM (x - y)
  rw [Matrix.mulVec_sub, show M *ᵥ x = M *ᵥ y from hxy, sub_self, dotProduct_zero] at h
  have hs : ∑ i, (x - y) i ^ 2 = 0 :=
    le_antisymm (nonpos_of_mul_nonpos_right h hc) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  funext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hs i (Finset.mem_univ i)
  exact sub_eq_zero.mp (pow_eq_zero_iff (two_ne_zero)|>.mp hi)

/-- A continuous path of coercive matrix fields is inverted on a continuous
path of sections. -/
private theorem exists_shiftedCloseGraph_solve {a b c : ℝ} (hab : a ≤ b) (hc : 0 < c)
    {M : ℝ → C(X, Mat₆)} {F : ℝ → C(X, Fin 6 → ℝ)}
    (hMc : ContinuousOn M (Icc a b)) (hFc : ContinuousOn F (Icc a b))
    (hM : ∀ t ∈ Icc a b, ∀ x (z : Fin 6 → ℝ),
      c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of (M t x) *ᵥ z)) :
    ∃ V : ℝ → C(X, Fin 6 → ℝ), ContinuousOn V (Icc a b) ∧
      ∀ t ∈ Icc a b, ∀ x, Matrix.of (M t x) *ᵥ V t x = F t x := by
  let p : ℝ → Icc a b := projIcc a b hab
  have hpc : Continuous p := continuous_projIcc
  have hM' : Continuous fun q : ℝ × X => Matrix.of (M (p q.1) q.2) := by
    have h : Continuous fun t : ℝ => M (p t) :=
      hMc.comp_continuous (continuous_subtypeVal.comp hpc) fun t => (p t).property
    exact ContinuousEval.continuous_eval.comp
      ((h.comp continuous_fst).prodMk continuous_snd)
  have hF' : Continuous fun q : ℝ × X => F (p q.1) q.2 := by
    have h : Continuous fun t : ℝ => F (p t) :=
      hFc.comp_continuous (continuous_subtypeVal.comp hpc) fun t => (p t).property
    exact ContinuousEval.continuous_eval.comp
      ((h.comp continuous_fst).prodMk continuous_snd)
  have hu (q : ℝ × X) : IsUnit (Matrix.of (M (p q.1) q.2)).det :=
    shiftedCloseGraph_mulVec_injective hc (hM _ (p q.1).property q.2)
  have hinv : Continuous fun q : ℝ × X => (Matrix.of (M (p q.1) q.2))⁻¹ := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (hM'.matrix_det.inv₀ fun q => (hu q).ne_zero).smul hM'.matrix_adjugate
  let K : C(ℝ × X, Fin 6 → ℝ) :=
    ⟨fun q => (Matrix.of (M (p q.1) q.2))⁻¹ *ᵥ F (p q.1) q.2, hinv.matrix_mulVec hF'⟩
  refine ⟨K.curry, K.curry.continuous.continuousOn, fun t ht x => ?_⟩
  have hp : (p t : ℝ) = t := congrArg Subtype.val (projIcc_of_mem hab ht)
  change Matrix.of (M t x) *ᵥ ((Matrix.of (M (p t) x))⁻¹ *ᵥ F (p t) x) = F t x
  have h := hu (t, x)
  simp only [hp] at h ⊢
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ h, Matrix.one_mulVec]

/-- Lemma 6.5 and Theorem 3(i): the forward problem with zero data for the symmetric system `M ∂ₜ u
+ ∑ⱼ Sⱼ Zⱼ u = Q u + f` on the torus and the sphere, with positive time matrix `M` and one flux for
each of the two angles and the three rotations. Coefficients and source are continuous with flow
derivatives through order `m`. The solution has continuous words through order `m - 5`, and the
equation holds pointwise on the closed interval. -/
theorem exists_shiftedCloseGraph_classical_forward
    (M Q : List Letter → ℝ → C(X, Mat₆)) (S : Letter → List Letter → ℝ → C(X, Mat₆))
    (M' : ℝ → C(X, Mat₆)) (f : List Letter → ℝ → C(X, Fin 6 → ℝ))
    {a b c J : ℝ} {m : ℕ} (hm : 6 ≤ m) (hab : a ≤ b) (hc : 0 < c) (hJ : 4 ≤ J)
    (hMc : ∀ w, w.length ≤ m → ContinuousOn (M w) (Icc a b))
    (hQc : ∀ w, w.length ≤ m → ContinuousOn (Q w) (Icc a b))
    (hSc : ∀ j w, w.length ≤ m → ContinuousOn (S j w) (Icc a b))
    (hfc : ∀ w, w.length ≤ m → ContinuousOn (f w) (Icc a b))
    (hM'c : ContinuousOn M' (Icc a b))
    (hM' : ∀ t ∈ Icc a b, HasDerivAt (M []) (M' t) t)
    (hMd : ∀ t ∈ Icc a b, ∀ w : List Letter, w.length < m → ∀ i,
      HasDerivAt (fun r => (M w t).comp (finiteAcousticTangentialFlow J i r)) (M (i :: w) t) 0)
    (hQd : ∀ t ∈ Icc a b, ∀ w : List Letter, w.length < m → ∀ i,
      HasDerivAt (fun r => (Q w t).comp (finiteAcousticTangentialFlow J i r)) (Q (i :: w) t) 0)
    (hSd : ∀ t ∈ Icc a b, ∀ j, ∀ w : List Letter, w.length < m → ∀ i,
      HasDerivAt (fun r => (S j w t).comp (finiteAcousticTangentialFlow J i r))
        (S j (i :: w) t) 0)
    (hfd : ∀ t ∈ Icc a b, ∀ w : List Letter, w.length < m → ∀ i,
      HasDerivAt (fun r => (f w t).comp (finiteAcousticTangentialFlow J i r)) (f (i :: w) t) 0)
    (hMs : ∀ t ∈ Icc a b, ∀ x, (Matrix.of (M [] t x)).IsSymm)
    (hSs : ∀ t ∈ Icc a b, ∀ j x, (Matrix.of (S j [] t x)).IsSymm)
    (hcoer : ∀ t ∈ Icc a b, ∀ x (z : Fin 6 → ℝ),
      c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of (M [] t x) *ᵥ z)) :
    ∃ (G : List Letter → ℝ → C(X, Fin 6 → ℝ)) (V : ℝ → C(X, Fin 6 → ℝ)), G [] a = 0 ∧
      (∀ w, w.length + 5 ≤ m → ContinuousOn (G w) (Icc a b)) ∧
      (∀ (i : Letter) w, (i :: w).length + 5 ≤ m → ∀ t ∈ Icc a b, ∀ s,
        HasDerivAt (fun r => (G w t).comp (finiteAcousticTangentialFlow J i r))
          ((G (i :: w) t).comp (finiteAcousticTangentialFlow J i s)) s) ∧
      ContinuousOn V (Icc a b) ∧
      ∀ t ∈ Icc a b, HasDerivWithinAt (G []) (V t) (Icc a b) t ∧
        ∀ x, Matrix.of (M [] t x) *ᵥ V t x + (∑ j, Matrix.of (S j [] t x) *ᵥ G [j] t x) =
          Matrix.of (Q [] t x) *ᵥ G [] t x + f [] t x := by
  have hnil : ([] : List Letter).length ≤ m := Nat.zero_le _
  -- uniform bounds of the finitely many words
  have hbound {E : Type} [NormedAddCommGroup E] (Y : List Letter → ℝ → E)
      (hY : ∀ w, w.length ≤ m → ContinuousOn (Y w) (Icc a b)) :
      ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc a b, ∀ w : List Letter, w.length ≤ m → ‖Y w t‖ ≤ B := by
    have h (w : List Letter) : ∃ B : ℝ, w.length ≤ m → ∀ t ∈ Icc a b, ‖Y w t‖ ≤ B := by
      by_cases hw : w.length ≤ m
      · obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hY w hw)
        exact ⟨B, fun _ => hB⟩
      · exact ⟨0, fun h => absurd h hw⟩
    choose B hB using h
    refine ⟨∑ w ∈ graphWordsThrough Letter m, max (B w) 0,
      Finset.sum_nonneg fun _ _ => le_max_right _ _, fun t ht w hw => ?_⟩
    exact ((hB w hw t ht).trans (le_max_left _ _)).trans
      (Finset.single_le_sum (f := fun w => max (B w) 0) (fun _ _ => le_max_right _ _)
        (mem_graphWordsThrough.mpr hw))
  have hmul (P : List Letter → ℝ → C(X, Mat₆))
      (hP : ∀ w, w.length ≤ m → ContinuousOn (P w) (Icc a b)) (w : List Letter)
      (hw : w.length ≤ m) : ContinuousOn (fun t => Mul (P w t)) (Icc a b) :=
    (Mul).continuous.comp_continuousOn (hP w hw)
  obtain ⟨B₁, hB₁, hb₁⟩ := hbound (fun w t => Mul (M w t)) (hmul M hMc)
  obtain ⟨B₂, hB₂, hb₂⟩ := hbound (fun w t => Mul (Q w t)) (hmul Q hQc)
  have hb₃ (j : Letter) := hbound (fun w t => Mul (S j w t)) (hmul (S j) (hSc j))
  choose B₃ hB₃ hb₃ using hb₃
  obtain ⟨F, hF, hbF⟩ := hbound (fun w t => shiftedAcousticArrayToL2 (f w t))
    (fun w hw => shiftedAcousticArrayToL2.continuous.comp_continuousOn (hfc w hw))
  obtain ⟨T, hT⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((Mul).continuous.comp_continuousOn hM'c)
  let C := B₁ + B₂ + ∑ j, B₃ j
  have hsum : 0 ≤ ∑ j, B₃ j := Finset.sum_nonneg fun j _ => hB₃ j
  have hBj (j : Letter) : B₃ j ≤ ∑ j, B₃ j :=
    Finset.single_le_sum (fun j _ => hB₃ j) (Finset.mem_univ j)
  have hcoerH (t : ℝ) (ht : t ∈ Icc a b) (z : H) :
      c * ‖z‖ ^ 2 ≤ inner ℝ z (Mul (M [] t) z) :=
    shiftedCloseGraph_multiplier_coercive (hcoer t ht) z
  obtain ⟨R, V₀, W, _, hW₀, hWc, _, hWd, hWe⟩ := exists_shiftedCloseGraph_forward_evolution
    (fun t w => Mul (M w t)) (fun t w => Mul (Q w t)) (fun t j w => Mul (S j w t))
    (fun t => Mul (M' t)) (fun t w => shiftedAcousticArrayToL2 (f w t))
    (T := max T 0) (C := C) (F := F) (J := J) (m := m) (by omega) hab hc (by linarith)
    (le_max_right _ _) (by dsimp only [C]; linarith) hF
    (fun t ht => ⟨shiftedCloseGraph_multiplier_isSymmetric (hMs t ht),
      fun j => shiftedCloseGraph_multiplier_isSymmetric (hSs t ht j)⟩)
    hcoerH (fun t ht => hasDerivAt_continuous_matrix_multiplier (hM' t ht))
    (fun t ht => (hT t ht).trans (le_max_left _ _))
    (fun j => hmul (S j) (hSc j) [] hnil) (hmul Q hQc [] hnil)
    (shiftedAcousticArrayToL2.continuous.comp_continuousOn (hfc [] hnil))
    (fun t ht w hw => ⟨(hb₁ t ht w hw).trans (by dsimp only [C]; linarith),
      (hb₂ t ht w hw).trans (by dsimp only [C]; linarith),
      fun j => (hb₃ j t ht w hw).trans ((hBj j).trans (by dsimp only [C]; linarith))⟩)
    (fun t ht w hw i => ⟨hasShiftedCoefficientDeriv_of_continuous_flow (hMd t ht w hw i),
      hasShiftedCoefficientDeriv_of_continuous_flow (hQd t ht w hw i),
      fun j => hasShiftedCoefficientDeriv_of_continuous_flow (hSd t ht j w hw i)⟩)
    (fun t ht w hw => hbF t ht w hw)
    (fun t ht w hw i => hasShiftedAcousticTangentialDeriv_of_continuous_flow (hfd t ht w hw i))
  obtain ⟨G, hG⟩ := exists_continuous_words_of_section_words hJ W hWc hWd
  have hG' (w : List Letter) (hw : w.length + 5 ≤ m) := hG w (by omega)
  have hG0 := hG' [] (by simpa using (show 5 ≤ m by omega))
  have hG1 (j : Letter) := hG' [j] (by simpa using hm)
  -- the normal derivative is the pointwise solution of the mass equation
  let rhs (t : ℝ) : C(X, Fin 6 → ℝ) := acousticContinuousMatrixAction (Q [] t) (G [] t) + f [] t -
    ∑ j, acousticContinuousMatrixAction (S j [] t) (G [j] t)
  have haction {P : ℝ → C(X, Mat₆)} {g : ℝ → C(X, Fin 6 → ℝ)} (hP : ContinuousOn P (Icc a b))
      (hg : ContinuousOn g (Icc a b)) :
      ContinuousOn (fun t => acousticContinuousMatrixAction (P t) (g t)) (Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict] at hP hg ⊢
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have h₁ : Continuous fun q : Icc a b × X => Matrix.of (P q.1 q.2) :=
      ContinuousEval.continuous_eval.comp ((hP.comp continuous_fst).prodMk continuous_snd)
    have h₂ : Continuous fun q : Icc a b × X => g q.1 q.2 :=
      ContinuousEval.continuous_eval.comp ((hg.comp continuous_fst).prodMk continuous_snd)
    exact h₁.matrix_mulVec h₂
  have hrhs : ContinuousOn rhs (Icc a b) :=
    ((haction (hQc [] hnil) hG0.1).add (hfc [] hnil)).sub
      (continuousOn_finsetSum _ fun j _ => haction (hSc j [] hnil) (hG1 j).1)
  obtain ⟨V, hVc, hV⟩ := exists_shiftedCloseGraph_solve hab hc (hMc [] hnil) hrhs hcoer
  have hVL (t : ℝ) (ht : t ∈ Icc a b) : shiftedAcousticArrayToL2 (V t) = V₀ t := by
    have hact : acousticContinuousMatrixAction (M [] t) (V t) = rhs t :=
      ContinuousMap.ext fun x => hV t ht x
    have h₁ : Mul (M [] t) (shiftedAcousticArrayToL2 (V t)) =
        Mul (Q [] t) (W [] t) + shiftedAcousticArrayToL2 (f [] t) -
          ∑ j, Mul (S j [] t) (W [j] t) := by
      have hact' (P : C(X, Mat₆)) (g : C(X, Fin 6 → ℝ)) :
          shiftedAcousticArrayToL2 (acousticContinuousMatrixAction P g) =
            Mul P (shiftedAcousticArrayToL2 g) :=
        shiftedAcousticArrayToL2_continuousMatrixAction P g
      rw [← hact', hact]
      simp only [rhs, map_sub, map_add, map_sum, hact', hG0.2 t ht, fun j => (hG1 j).2 t ht]
    have h₂ := eq_sub_of_add_eq (hWe t ht).2
    have h₃ := mul_norm_le_of_mass_coercive (Mul (M [] t)) (hcoerH t ht)
      (shiftedAcousticArrayToL2 (V t) - V₀ t)
    rw [map_sub, h₁, h₂, sub_self, norm_zero] at h₃
    exact sub_eq_zero.mp (norm_eq_zero.mp
      (le_antisymm (nonpos_of_mul_nonpos_right h₃ hc) (norm_nonneg _)))
  have hI (s : ℝ) (hs : s ∈ Icc a b) (t : ℝ) (ht : t ∈ Icc a b) :
      G [] t = G [] s + ∫ x in s..t, V x := by
    have hsub : uIcc s t ⊆ Icc a b := uIcc_subset_Icc hs ht
    apply shiftedAcousticArrayToL2_injective
    rw [map_add, hG0.2 t ht, hG0.2 s hs, ← shiftedAcousticArrayToL2.intervalIntegral_comp_comm
      ((hVc.mono hsub).intervalIntegrable)]
    have h := intervalIntegral.integral_eq_sub_of_hasDeriv_right
      ((hWc [] (by simp; omega)).mono hsub)
      (fun z hz => ((hWe z (hsub (Ioo_subset_Icc_self hz))).1.hasDerivAt
        (Icc_mem_nhds ((le_min hs.1 ht.1).trans_lt hz.1)
          (hz.2.trans_le (max_le hs.2 ht.2)))).hasDerivWithinAt)
      (((shiftedAcousticArrayToL2.continuous.comp_continuousOn hVc).mono hsub).congr
        fun z hz => (hVL z (hsub hz)).symm).intervalIntegrable
    rw [intervalIntegral.integral_congr fun z hz => hVL z (hsub hz), h]
    abel
  refine ⟨G, V, ?_, fun w hw => (hG' w hw).1, fun i w hw t ht s => ?_, hVc, fun t ht => ⟨?_, ?_⟩⟩
  · apply shiftedAcousticArrayToL2_injective
    rw [hG0.2 a ⟨le_rfl, hab⟩, hW₀, map_zero]
  · refine HasShiftedAcousticTangentialDeriv.hasDerivAt_continuous_flow ?_ s
    rw [(hG' w (by simp only [List.length_cons] at hw; omega)).2 t ht, (hG' _ hw).2 t ht]
    exact hWd i w (by omega) t ht
  · exact hasDerivWithinAt_of_shifted_normal_integral hVc hI ht
  · intro x
    rw [hV t ht x]
    simp only [rhs, sub_apply, add_apply, sum_apply, acousticContinuousMatrixAction,
      ContinuousMap.coe_mk]
    abel

end NLW
