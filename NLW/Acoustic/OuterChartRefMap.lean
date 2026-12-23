module

public import NLW.Acoustic.OuterChartRefBounds
public import NLW.Acoustic.OuterChartRefClass
public import NLW.Acoustic.OuterExactGerm
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.FiniteNonlinearTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Reading a chart function on the sphere

Section 6.3, for the proof of (6.9), and (3.17). A chart of the sphere of radius `Q = ε J` has the
slow coordinates `Q ⟨e_v, x⟩` of the direction `x` in a frame `e_0`, `e_1`, and the angles
translated by `ε⁻¹` times the slow coordinates in the fast directions. The three rotations divided
by `J` act on a chart function through the two fields `ε ∇_ω = 𝒦 + ε ∂_ω` with coefficients which
are linear in the direction. Hence weighted bounds on the chart pass to the words on the section,
with a constant independent of `J ≥ 1` (`exists_outerChartRefTame_map` in `OuterChartRefTransfer`).
-/

public section

open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "Phys" => ℝ × ((ℝ × ℝ) × Space)
local notation "MixedLetter" => AcousticMixedLetter
local notation "ω" => mixedWordWeight

/-- The coordinates of a chart as a linear map of the section. The first component, the evolution
parameter or the height, is unchanged. -/
@[expose] noncomputable def outerChartRefMap (ε Q : ℝ) (e : Fin 2 → Space) (F : OuterFrame) :
    Phys →L[ℝ] OuterChartPoint :=
  let a := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) Space).comp (ContinuousLinearMap.snd ℝ ℝ E)
  let c := fun v : Fin 2 ↦ (innerSL ℝ (e v)).comp
    ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) Space).comp (ContinuousLinearMap.snd ℝ ℝ E))
  (ContinuousLinearMap.fst ℝ ℝ E).prod (((Q • c 0).prod (Q • c 1)).prod ((2 * Real.pi) • a +
    (((Q / ε) • c 0).smulRight (F.fast 0) + ((Q / ε) • c 1).smulRight (F.fast 1))))

theorem outerChartRefMap_apply (ε Q : ℝ) (e : Fin 2 → Space) (F : OuterFrame) (z : Phys) :
    outerChartRefMap ε Q e F z = (z.1, ((Q * ⟪e 0, z.2.2⟫_ℝ, Q * ⟪e 1, z.2.2⟫_ℝ),
      (2 * Real.pi) • z.2.1 + ((Q / ε * ⟪e 0, z.2.2⟫_ℝ) • F.fast 0 +
        (Q / ε * ⟪e 1, z.2.2⟫_ℝ) • F.fast 1))) := rfl

/-- The coefficient of the field `v` in the rotation `j`. -/
@[expose] noncomputable def outerChartRefCoef (e : Fin 2 → Space) (j : Fin 3) (v : Fin 2) (x : Space) : ℝ :=
  ⟪e v, acousticOuterRotationVector x j⟫_ℝ

/-- A rotation as a linear map. -/
private noncomputable def rotCLM (j : Fin 3) : Space →L[ℝ] Space :=
  ((EuclideanSpace.proj (𝕜 := ℝ) j).smulRight (EuclideanSpace.basisFun (Fin 3) ℝ (j + 1))) -
    ((EuclideanSpace.proj (𝕜 := ℝ) (j + 1)).smulRight (EuclideanSpace.basisFun (Fin 3) ℝ j))

private theorem rotCLM_apply (j : Fin 3) (x : Space) : rotCLM j x = acousticOuterRotationVector x j := rfl

private theorem norm_rotation_le (j : Fin 3) (x : Space) : ‖acousticOuterRotationVector x j‖ ≤ ‖x‖ := by
  have hs : ‖acousticOuterRotationVector x j‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    fin_cases j <;> simp [acousticOuterRotationVector] <;>
      linarith only [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  exact le_of_sq_le_sq hs (norm_nonneg _)

variable {ε J lam tau B : ℝ} {M : ℕ} {e : Fin 2 → Space} {F : OuterFrame} {f : OuterChartPoint → ℝ}
  {z : Phys}

/-- The letters of the section in the chart. -/
theorem outerChartRef_letter (hε : ε ≠ 0) (hJ : J ≠ 0) (hf : ContDiff ℝ ∞ f) (z : Phys) :
    let Ψ := outerChartRefMap ε (ε * J) e F
    dampingAmbientWord J (fun z ↦ f (Ψ z)) [none] z = outerChartTime f (Ψ z) ∧
      (∀ i, dampingAmbientWord J (fun z ↦ f (Ψ z)) [some (.inl i)] z = outerChartSpace (.inl i) f (Ψ z)) ∧
      ∀ j, dampingAmbientWord J (fun z ↦ f (Ψ z)) [some (.inr j)] z =
        ∑ v, outerChartRefCoef e j v z.2.2 * outerDir (F.Y ε v) f (Ψ z) := by
  intro Ψ
  have h (l : MixedLetter) : dampingAmbientWord J (fun z ↦ f (Ψ z)) [l] z =
      fderiv ℝ f (Ψ z) (Ψ (dampingVelocity J l z)) := by
    have h₁ := ((hf.differentiable (by simp) (Ψ z)).hasFDerivAt.comp z Ψ.hasFDerivAt).fderiv
    exact congrArg (fun T : Phys →L[ℝ] ℝ ↦ T (dampingVelocity J l z)) h₁
  refine ⟨?_, fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [h]
    refine congrArg _ ?_
    change Ψ ((1 : ℝ), ((0 : ℝ × ℝ), (0 : Space))) = ((1 : ℝ), (0 : InwardTraceParameters))
    simp [Ψ, outerChartRefMap_apply]
  · rw [h]
    refine congrArg _ ?_
    change Ψ ((0 : ℝ), (tracePhaseVelocity i, (0 : Space))) = ((0 : ℝ), outerChartDirection (.inl i))
    simp only [Ψ, outerChartRefMap_apply, inner_zero_right, mul_zero, zero_smul, add_zero]
    fin_cases i
    · simp [tracePhaseVelocity, outerChartDirection]
    · simp [tracePhaseVelocity, outerChartDirection]
  · rw [h]
    have h₁ : Ψ (dampingVelocity J (some (.inr j)) z) =
        ∑ v, outerChartRefCoef e j v z.2.2 • ((0 : ℝ), F.Y ε v) := by
      change Ψ ((0 : ℝ), ((0 : ℝ × ℝ), J⁻¹ • acousticOuterRotationVector z.2.2 j)) = _
      have h₂ (v : Fin 2) : ε * J * ⟪e v, J⁻¹ • acousticOuterRotationVector z.2.2 j⟫_ℝ =
          outerChartRefCoef e j v z.2.2 * ε := by
        rw [real_inner_smul_right, outerChartRefCoef]
        field_simp
      have h₃ (v : Fin 2) : ε * J / ε * ⟪e v, J⁻¹ • acousticOuterRotationVector z.2.2 j⟫_ℝ =
          outerChartRefCoef e j v z.2.2 := by
        rw [real_inner_smul_right, outerChartRefCoef]
        field_simp
      simp only [Ψ, outerChartRefMap_apply, h₂, h₃, smul_zero, zero_add, Fin.sum_univ_two]
      ext <;> simp [OuterFrame.Y]
    rw [h₁, map_sum]
    exact Finset.sum_congr rfl fun v _ ↦ by
      rw [map_smul, smul_eq_mul]
      rfl

/-- The words of a linear function of the direction. -/
theorem outerChartRef_linear_word (hJ : 1 ≤ J) (T : Space →L[ℝ] ℝ) (w : List MixedLetter) (z : Phys) :
    |dampingAmbientWord J (fun z : Phys ↦ T z.2.2) w z| ≤
      if w = [] then |T z.2.2| else J⁻¹ * (‖T‖ * ‖z.2.2‖) := by
  have hJ₀ : 0 < J := zero_lt_one.trans_le hJ
  have hJi : J⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hJ
  have hzero (w : List MixedLetter) : dampingAmbientWord J (fun _ : Phys ↦ (0 : ℝ)) w = fun _ ↦ 0 := by
    induction w with
    | nil => rfl
    | cons j w ih =>
      funext z
      simp [dampingAmbientWord, ih]
  -- One letter.
  have hletter (T : Space →L[ℝ] ℝ) (l : MixedLetter) : dampingAmbientWord J (fun z : Phys ↦ T z.2.2) [l] =
      match l with
      | some (.inr j) => fun z : Phys ↦ (J⁻¹ • (T.comp (rotCLM j))) z.2.2
      | _ => fun _ ↦ 0 := by
    let S : Phys →L[ℝ] ℝ := T.comp ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) Space).comp (ContinuousLinearMap.snd ℝ ℝ E))
    funext z
    have h₁ : dampingAmbientWord J (fun z : Phys ↦ T z.2.2) [l] z = S (dampingVelocity J l z) := by
      change fderiv ℝ S z _ = _
      rw [S.fderiv]
    rw [h₁]
    rcases l with _ | (i | j)
    · exact map_zero T
    · exact map_zero T
    · change T (J⁻¹ • acousticOuterRotationVector z.2.2 j) = _
      rw [map_smul]
      rfl
  induction w using List.reverseRecOn generalizing T with
  | nil => simp [dampingAmbientWord]
  | append_singleton w l ih =>
    rw [ite_eq_right (by simp), outerExactWord_append, hletter]
    have hp : 0 ≤ J⁻¹ * (‖T‖ * ‖z.2.2‖) := by positivity
    rcases l with _ | (i | j)
    · simpa [hzero] using hp
    · simpa [hzero] using hp
    · have hn : ‖T.comp (rotCLM j)‖ ≤ ‖T‖ := by
        refine (T.opNorm_comp_le _).trans (mul_le_of_le_one_right (norm_nonneg _) ?_)
        exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
          rw [one_mul, rotCLM_apply]
          exact norm_rotation_le j x
      have hs : ‖J⁻¹ • (T.comp (rotCLM j))‖ ≤ J⁻¹ * ‖T‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hJ₀).le]
        exact mul_le_mul_of_nonneg_left hn (inv_pos.mpr hJ₀).le
      refine (ih (J⁻¹ • (T.comp (rotCLM j)))).trans ?_
      have h₂ : ‖J⁻¹ • (T.comp (rotCLM j))‖ * ‖z.2.2‖ ≤ J⁻¹ * (‖T‖ * ‖z.2.2‖) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)
      split_ifs
      · exact ((J⁻¹ • (T.comp (rotCLM j))).le_opNorm z.2.2).trans h₂
      · exact (mul_le_of_le_one_left (by positivity) hJi).trans h₂

end NLW
