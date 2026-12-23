module

public import NLW.Acoustic.FiniteTrialTameSplit

/-! # Bracket correction for finite acoustic trial flux words -/

public section

namespace NLW

open Filter MeasureTheory

local notation "X" => OuterTorus × UnitSphere
local notation "H" => L2Array (Fin 6) outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "MatrixField" => C(X, Fin 6 → Fin 6 → ℝ)
local notation "P" => continuousMatrixMultiplier (ν := outerTransverseMeasure)
local notation "β" => (fun J => shiftedAcousticTangentialBracket (shiftedAcousticRotationBracket J))

private def fluxTailShift (i : Letter) :
    (List Letter → MatrixField) →ₗ[ℝ] (List Letter → MatrixField) :=
  LinearMap.pi fun q => LinearMap.proj (q ++ [i])

private noncomputable def trialFluxWordAt (J : ℝ)
    (S : List Letter → Letter → MatrixField) (w q : List Letter) (k : Letter) : MatrixField :=
  graphCoefficientWord (graphFluxDerivation fluxTailShift (β J)) w (fun j p => S p j) k q

private theorem trialFluxWordAt_cons (J : ℝ)
    (S : List Letter → Letter → MatrixField) (i : Letter) (w q : List Letter) (k : Letter) :
    trialFluxWordAt J S (i :: w) q k = trialFluxWordAt J S w (q ++ [i]) k +
      ∑ j, β J i j k • trialFluxWordAt J S w q j := by
  simp only [trialFluxWordAt, graphCoefficientWord, graphFluxDerivation, fluxTailShift,
    LinearMap.comp_apply, LinearMap.pi_apply, LinearMap.proj_apply, LinearMap.add_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]

/-- Flux words for commutation with the shifted acoustic generators.
The extra terms in a word come from the brackets of the generators. -/
noncomputable def shiftedTrialFluxWord (J : ℝ)
    (S : List Letter → Letter → MatrixField) (w : List Letter) (k : Letter) : MatrixField :=
  trialFluxWordAt J S w [] k

/-- The zeroth flux word is the original coefficient. -/
@[simp] theorem shiftedTrialFluxWord_nil (J : ℝ)
    (S : List Letter → Letter → MatrixField) (k : Letter) :
    shiftedTrialFluxWord J S [] k = S [] k := by
  unfold shiftedTrialFluxWord trialFluxWordAt
  rfl

/-- At one letter the correction adds the bracket sum to the ordinary derivative. -/
theorem shiftedTrialFluxWord_singleton (J : ℝ)
    (S : List Letter → Letter → MatrixField) (i k : Letter) :
    shiftedTrialFluxWord J S [i] k = S [i] k + ∑ j, β J i j k • S [] j := by
  unfold shiftedTrialFluxWord
  rw [trialFluxWordAt_cons]
  rfl

private noncomputable def trialFluxPullback (J : ℝ) (i : Letter) (r : ℝ) : H →ₗ[ℝ] H where
  toFun := shiftedAcousticPullback (shiftedAcousticTangentialPhase i r)
    (shiftedAcousticTangentialRotation J i r)
  map_add' x y := by
    apply PiLp.ext
    intro j
    exact map_add (torusSpherePullback _ _) (x j) (y j)
  map_smul' c x := by
    apply PiLp.ext
    intro j
    exact map_smul (torusSpherePullback _ _) c (x j)

private theorem has_shifted_coefficient_deriv_add_sum_smul
    {J : ℝ} {i : Letter} {A A' : H →L[ℝ] H} {B B' : Letter → H →L[ℝ] H}
    (hA : HasShiftedCoefficientDeriv J i A A')
    (hB : ∀ j, HasShiftedCoefficientDeriv J i (B j) (B' j)) (c : Letter → ℝ) :
    HasShiftedCoefficientDeriv J i (A + ∑ j, c j • B j) (A' + ∑ j, c j • B' j) := by
  obtain ⟨a, ha₀, ha, haEq⟩ := hA
  choose b hb₀ hb hbEq using hB
  use fun r => a r + ∑ j, c j • b j r
  constructor
  · simp only [ha₀, hb₀]
  · constructor
    · exact ha.add (HasDerivAt.fun_sum fun j _ => (hb j).const_smul (c j))
    · intro x
      have hbAll := eventually_all.mpr (fun j => hbEq j x)
      filter_upwards [haEq x, hbAll] with r har hbr
      let pull := trialFluxPullback J i r
      change pull ((A + ∑ j, c j • B j) x) = (a r + ∑ j, c j • b j r) (pull x)
      change pull (A x) = a r (pull x) at har
      change ∀ j, pull (B j x) = b j r (pull x) at hbr
      simp only [FunLike.coe_add, FunLike.coe_sum, FunLike.coe_smul, Pi.add_apply,
        Finset.sum_apply, Pi.smul_apply, map_add, map_sum, map_smul, har, hbr]

private theorem has_shifted_coefficient_deriv_trialFluxWordAt
    {J : ℝ} {m : ℕ} (S : List Letter → Letter → MatrixField)
    (hS : ∀ p : List Letter, p.length < m → ∀ i k,
      HasShiftedCoefficientDeriv J i (P (S p k)) (P (S (i :: p) k)))
    (i : Letter) (w q : List Letter) (hwq : w.length + q.length < m) (k : Letter) :
    HasShiftedCoefficientDeriv J i (P (trialFluxWordAt J S w q k))
      (P (trialFluxWordAt J S w (i :: q) k)) := by
  induction w generalizing q k with
  | nil =>
    exact hS q (by simpa only [List.length_nil, zero_add] using hwq) i k
  | cons l w ih =>
    have hlong : w.length + (q ++ [l]).length < m := by
      simp only [List.length_append, List.length_cons, List.length_nil] at hwq ⊢
      omega
    have hshort : w.length + q.length < m := by
      simp only [List.length_cons] at hwq
      omega
    rw [trialFluxWordAt_cons, trialFluxWordAt_cons, map_add, map_add, map_sum, map_sum]
    simp only [map_smul, List.cons_append]
    exact has_shifted_coefficient_deriv_add_sum_smul (ih _ hlong k) (ih q hshort) (β J l · k)

/-- The multiplier derivative is the next adjusted flux word with the
bracket contribution subtracted, as required by the tame split. -/
theorem has_shifted_coefficient_deriv_shiftedTrialFluxWord
    {J : ℝ} {m : ℕ} (S : List Letter → Letter → MatrixField)
    (hS : ∀ p : List Letter, p.length < m → ∀ i k,
      HasShiftedCoefficientDeriv J i (P (S p k)) (P (S (i :: p) k)))
    (w : List Letter) (hw : w.length < m) (i k : Letter) :
    HasShiftedCoefficientDeriv J i (P (shiftedTrialFluxWord J S w k))
      (P (shiftedTrialFluxWord J S (i :: w) k) -
        ∑ j, β J i j k • P (shiftedTrialFluxWord J S w j)) := by
  unfold shiftedTrialFluxWord
  rw [trialFluxWordAt_cons, map_add, map_sum]
  simp only [map_smul, add_sub_cancel_right, List.nil_append]
  exact has_shifted_coefficient_deriv_trialFluxWordAt S hS i w []
    (by simpa only [List.length_nil, add_zero] using hw) k

/-- A bound for each column sum of the absolute shifted bracket coefficients. -/
noncomputable def shiftedTrialFluxBracketBound (J : ℝ) : ℝ :=
  ∑ i : Letter, ∑ k : Letter, ∑ j : Letter, |β J i j k|

/-- The absolute bracket bound is nonnegative. -/
theorem shiftedTrialFluxBracketBound_nonneg (J : ℝ) : 0 ≤ shiftedTrialFluxBracketBound J :=
  Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

private theorem shiftedTrialFlux_bracket_sum_le (J : ℝ) (i k : Letter) :
    (∑ j, |β J i j k|) ≤ shiftedTrialFluxBracketBound J := by
  apply (Finset.single_le_sum (f := fun k => ∑ j, |β J i j k|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k)).trans
  exact Finset.single_le_sum (f := fun i => ∑ k : Letter, ∑ j : Letter, |β J i j k|)
    (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
    (Finset.mem_univ i)

private theorem graphCoefficientWord_fluxTailShift
    (S : List Letter → MatrixField) (w q : List Letter) :
    graphCoefficientWord fluxTailShift w S q = S (q ++ w) := by
  induction w generalizing q with
  | nil => simp only [graphCoefficientWord, LinearMap.id_apply, List.append_nil]
  | cons i w ih =>
    change graphCoefficientWord fluxTailShift w S (q ++ [i]) = _
    rw [ih, List.append_assoc]
    rfl

/-- Any linear observation of a corrected flux word inherits the ordinary
word bound with a factor of one plus the bracket bound per letter. -/
theorem norm_shiftedTrialFluxWord_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (M : MatrixField →ₗ[ℝ] E) (J : ℝ) (S : List Letter → Letter → MatrixField)
    {n : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hS : ∀ p : List Letter, p.length ≤ n → ∀ k, ‖M (S p k)‖ ≤ C)
    (w : List Letter) (hw : w.length ≤ n) (k : Letter) :
    ‖M (shiftedTrialFluxWord J S w k)‖ ≤ (1 + shiftedTrialFluxBracketBound J) ^ n * C := by
  let eval : (List Letter → MatrixField) →ₗ[ℝ] E := M.comp (LinearMap.proj [])
  have h := norm_shifted_flux_coefficient_word_le eval fluxTailShift (β J)
    (shiftedTrialFluxBracketBound_nonneg J) (shiftedTrialFlux_bracket_sum_le J) w
    (fun j p => S p j) C hC (fun p hp j => by
      change ‖M (graphCoefficientWord fluxTailShift p (fun q => S q j) [])‖ ≤ C
      rw [graphCoefficientWord_fluxTailShift, List.nil_append]
      exact hS p (hp.trans hw) j) k
  exact h.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (le_add_of_nonneg_right (shiftedTrialFluxBracketBound_nonneg J)) hw) hC)

private noncomputable def trialFluxEntryL2 (a b : Fin 6) :
    MatrixField →ₗ[ℝ] Lp ℝ 2 outerTransverseMeasure :=
  let entry : MatrixField →ₗ[ℝ] C(X, ℝ) :=
    { toFun := fun A => ⟨fun x => A x a b,
        (continuous_apply b).comp ((continuous_apply a).comp A.continuous)⟩
      map_add' := fun _ _ => ContinuousMap.ext fun _ => rfl
      map_smul' := fun _ _ => ContinuousMap.ext fun _ => rfl }
  (ContinuousMap.toLp 2 outerTransverseMeasure ℝ).toLinearMap.comp entry

/-- Low adjusted words satisfy the uniform matrix bound and all adjusted
words through order `m` satisfy the entrywise section L² bound. -/
theorem shiftedTrialFluxWord_tame_bounds
    (J : ℝ) (S : List Letter → Letter → MatrixField) {m : ℕ} {L B : ℝ}
    (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hlo : ∀ p : List Letter, p.length ≤ m / 2 → ∀ k, ‖S p k‖ ≤ L)
    (hhi : ∀ p : List Letter, p.length ≤ m → ∀ a b k, ‖shiftedCoefficientEntryL2 (S p k) a b‖ ≤ B) :
    (∀ p : List Letter, p.length ≤ m / 2 → ∀ k,
      ‖shiftedTrialFluxWord J S p k‖ ≤ (1 + shiftedTrialFluxBracketBound J) ^ (m / 2) * L) ∧
    (∀ p : List Letter, p.length ≤ m → ∀ a b k,
      ‖shiftedCoefficientEntryL2 (shiftedTrialFluxWord J S p k) a b‖ ≤
        (1 + shiftedTrialFluxBracketBound J) ^ m * B) := by
  constructor
  · exact norm_shiftedTrialFluxWord_le LinearMap.id J S hL hlo
  · intro p hp a b k
    exact norm_shiftedTrialFluxWord_le (trialFluxEntryL2 a b) J S hB
      (fun q hq j => hhi q hq a b j) p hp k

end NLW
