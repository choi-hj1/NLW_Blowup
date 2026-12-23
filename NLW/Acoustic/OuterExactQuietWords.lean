module

public import NLW.Acoustic.OuterSlowChain
public import NLW.Acoustic.BaseFamilyOuterGlobalModes
public import NLW.Acoustic.BaseFamilyOuterPrefixComposition
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.OuterDampingComposition
import all NLW.Acoustic.BaseFamilyOuterPrefixComposition
import all NLW.Acoustic.FinitePhysicalMixedTame
import all NLW.Acoustic.FiniteTrialCoefficientJets
import all NLW.Acoustic.FiniteNonlinearGalerkin
import NLW.Acoustic.OuterChartRefWords
import NLW.Acoustic.OuterExactWords
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Words of functions of the chart position with translated angles

Section 3.3, (3.17). A function of the chart position `y` and of the angles translated by `(μ / ε)
y` is read at a point of the sphere. The chart position is linear in the point and it has size `ε
J`, and a rotation divided by `J` acts on it with size `ε`. Therefore the words of the inner
function are bounded by a constant which does not depend on `ε` and `J`, and the words of the
composition are bounded by the jets of the outer function without any power of `J`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "MixedLetter" => AcousticMixedLetter
local notation "Phys" => AcousticPhysicalSectionPoint

section Chain

variable {F F' : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F']

/-- The composition words with a bound of the nonempty words of the inner function. -/
theorem outerExactQuiet_chain_le {f : F → F'} {u : List MixedLetter → F} {m : ℕ} {D P : ℝ} (hD : 0 ≤ D)
    (hP : 1 ≤ P) {w : List MixedLetter} (hw : w.length ≤ m)
    (hd : ∀ i ≤ m, ‖iteratedFDeriv ℝ i f (u [])‖ ≤ D)
    (hu : ∀ p : List MixedLetter, 0 < p.length → p.length ≤ m → ‖u p‖ ≤ P) :
    ‖dampingChain f u w‖ ≤ mixedCompositionCount m * (D * P ^ m) := by
  refine (norm_listSum_le (mixedChainTerms w) (fun p => iteratedFDeriv ℝ p.arity f (u []) fun i ↦ u (p.word i))
    (A := D * P ^ m) ?_).trans
      (mul_le_mul_of_nonneg_right (mixedChainTerms_length_le hw) (by positivity))
  intro p hp
  obtain ⟨ho, hpos⟩ := mixedChainTerm_order w hp
  have hlen (i : Fin p.arity) : (p.word i).length ≤ m := by
    apply le_trans _ (ho ▸ hw)
    exact Finset.single_le_sum (fun q _ ↦ Nat.zero_le (p.word q).length) (Finset.mem_univ i)
  have har : p.arity ≤ m := by
    apply le_trans _ (ho ▸ hw)
    simpa [MixedChainTerm.order] using (Finset.sum_le_sum (s := Finset.univ)
      (f := fun _ : Fin p.arity ↦ (1 : ℕ)) fun i _ ↦ hpos i)
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans (mul_le_mul (hd _ har) ?_
    (Finset.prod_nonneg fun i _ ↦ norm_nonneg _) hD)
  refine (Finset.prod_le_prod₀ (fun i _ ↦ norm_nonneg _) fun i _ ↦ hu _ (hpos i) (hlen i)).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact pow_le_pow_right₀ hP har

end Chain

/-- A rotation as a continuous linear map. -/
private noncomputable def rotCLM (i : Fin 3) : Space →L[ℝ] Space :=
  (EuclideanSpace.proj i : Space →L[ℝ] ℝ).smulRight (EuclideanSpace.basisFun (Fin 3) ℝ (i + 1)) -
    (EuclideanSpace.proj (i + 1) : Space →L[ℝ] ℝ).smulRight (EuclideanSpace.basisFun (Fin 3) ℝ i)

private theorem norm_rotCLM_le (i : Fin 3) : ‖rotCLM i‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ two_pos.le fun x ↦ ?_
  have h (l : Fin 3) : ‖EuclideanSpace.basisFun (Fin 3) ℝ l‖ = 1 :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one l
  change ‖x i • EuclideanSpace.basisFun (Fin 3) ℝ (i + 1) -
    x (i + 1) • EuclideanSpace.basisFun (Fin 3) ℝ i‖ ≤ _
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, h, h, mul_one, mul_one]
  linarith only [PiLp.norm_apply_le x i, PiLp.norm_apply_le x (i + 1)]

/-- The words of the position: linear maps with one factor `J⁻¹` for each letter. -/
private theorem word_position {J : ℝ} (hJ : 0 < J) (w : List MixedLetter) : ∃ M : Space →L[ℝ] Space,
    ‖M‖ ≤ (2 * J⁻¹) ^ w.length ∧ dampingAmbientWord J (fun z : ℝ × E ↦ z.2.2) w = fun z ↦ M z.2.2 := by
  induction w with
  | nil => exact ⟨.id ℝ Space, ContinuousLinearMap.norm_id_le, rfl⟩
  | cons j w ih =>
    obtain ⟨M, hM, h⟩ := ih
    let T : ℝ × E →L[ℝ] Space := M.comp ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) Space).comp
      (ContinuousLinearMap.snd ℝ ℝ E))
    have hd (z v : ℝ × E) : fderiv ℝ (fun z : ℝ × E ↦ M z.2.2) z v = M v.2.2 :=
      DFunLike.congr_fun (T.hasFDerivAt (x := z)).fderiv v
    have h0 : ‖(0 : Space →L[ℝ] Space)‖ ≤ (2 * J⁻¹) ^ (j :: w).length := by
      rw [norm_zero]
      positivity
    rcases j with _ | j | i
    · refine ⟨0, h0, funext fun z ↦ ?_⟩
      simp only [dampingAmbientWord, h, hd]
      exact map_zero M
    · refine ⟨0, h0, funext fun z ↦ ?_⟩
      simp only [dampingAmbientWord, h, hd]
      exact map_zero M
    · refine ⟨J⁻¹ • M.comp (rotCLM i), ?_, funext fun z ↦ ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hJ.le), List.length_cons, pow_succ]
        have h₁ := (ContinuousLinearMap.opNorm_comp_le M (rotCLM i)).trans
          (mul_le_mul hM (norm_rotCLM_le i) (norm_nonneg _) (by positivity))
        exact (mul_le_mul_of_nonneg_left h₁ (inv_nonneg.mpr hJ.le)).trans_eq (by ring)
      · simp only [dampingAmbientWord, h, hd]
        change M (J⁻¹ • rotCLM i z.2.2) = J⁻¹ • M (rotCLM i z.2.2)
        exact map_smul M _ _

/-- The nonempty words of the angles are constant and at most one. -/
private theorem word_angles {J : ℝ} (w : List MixedLetter) (hw : w ≠ []) : ∃ c : ℝ × ℝ, ‖c‖ ≤ 1 ∧
    dampingAmbientWord J (fun z : ℝ × E ↦ z.2.1) w = fun _ ↦ c := by
  induction w with
  | nil => exact absurd rfl hw
  | cons j w ih =>
    by_cases hn : w = []
    · subst hn
      let T : ℝ × E →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) Space).comp
        (ContinuousLinearMap.snd ℝ ℝ E)
      have hd (z v : ℝ × E) : fderiv ℝ (fun z : ℝ × E ↦ z.2.1) z v = v.2.1 :=
        DFunLike.congr_fun (T.hasFDerivAt (x := z)).fderiv v
      rcases j with _ | j | i
      · refine ⟨0, norm_zero.trans_le zero_le_one, funext fun z ↦ ?_⟩
        simp only [dampingAmbientWord, hd]
        rfl
      · refine ⟨tracePhaseVelocity j, ?_, funext fun z ↦ ?_⟩
        · fin_cases j <;> simp [tracePhaseVelocity, Prod.norm_def]
        · simp only [dampingAmbientWord, hd]
          rfl
      · refine ⟨0, norm_zero.trans_le zero_le_one, funext fun z ↦ ?_⟩
        simp only [dampingAmbientWord, hd]
        rfl
    · obtain ⟨c, -, h⟩ := ih hn
      refine ⟨0, norm_zero.trans_le zero_le_one, funext fun z ↦ ?_⟩
      simp only [dampingAmbientWord, h]
      rw [fderiv_const_apply, zero_apply]

/-- The chart position in the chart with center `p` on the sphere of radius `Q` and the angles of
period `2 π` translated by a multiple `μ / ε` of the chart position. -/
@[expose] noncomputable def outerExactQuietPoint (p : UnitSphere) (Q ε μ : ℝ) (z : Phys) :
    (ℝ × ℝ) × (ℝ × ℝ) :=
  (frameProjection p (Q • z.2.2),
    (2 * Real.pi) • z.2.1 + (μ / ε) • frameProjection p (Q • z.2.2))

private theorem norm_projection_le (p : UnitSphere) {Q : ℝ} (hQ : 0 ≤ Q) :
    ‖outerGlobalProjection p Q‖ ≤ Q := by
  refine ContinuousLinearMap.opNorm_le_bound _ hQ fun x ↦ ?_
  rw [outerGlobalProjection_apply]
  have h : ‖sphereFrame p (Q • x)‖ = Q * ‖x‖ := by
    rw [LinearIsometryEquiv.norm_map, norm_smul, Real.norm_of_nonneg hQ]
  rw [← h]
  exact max_le (PiLp.norm_apply_le _ 0) (PiLp.norm_apply_le _ 1)

theorem contDiff_outerExactQuietPoint (p : UnitSphere) (Q ε μ : ℝ) :
    ContDiff ℝ ∞ (outerExactQuietPoint p Q ε μ) := by
  have h : outerExactQuietPoint p Q ε μ = fun z ↦ (outerGlobalProjection p Q z.2.2,
      (2 * Real.pi) • z.2.1 + (μ / ε) • outerGlobalProjection p Q z.2.2) := by
    funext z
    rw [outerGlobalProjection_apply]
    rfl
  rw [h]
  have h₁ : ContDiff ℝ ∞ fun z : Phys ↦ outerGlobalProjection p Q z.2.2 :=
    (outerGlobalProjection p Q).contDiff.comp contDiff_snd.snd
  exact h₁.prodMk ((contDiff_snd.fst.const_smul _).add (h₁.const_smul _))

/-- The nonempty words of the chart point are bounded, uniformly in `ε` and in the radius. -/
private theorem exists_point_word_le (n : ℕ) (μ : ℝ) : ∃ K ≥ (1 : ℝ), ∀ {p : UnitSphere} {ε J : ℝ},
    0 < ε → ε ≤ 1 → 1 ≤ J → ∀ (z : Phys), ‖z.2.2‖ ≤ 1 → ∀ w : List MixedLetter, 0 < w.length → w.length ≤ n →
      ‖dampingAmbientWord J (outerExactQuietPoint p (ε * J) ε μ) w z‖ ≤ K := by
  have hπ := Real.pi_pos
  have hμ : 0 ≤ (1 + |μ|) * 2 ^ n := by positivity
  refine ⟨1 + (1 + |μ|) * 2 ^ n + 2 * Real.pi, by linarith only [hπ, hμ], ?_⟩
  intro p ε J hε hε₁ hJ z hz w hw hwn
  have hJ₀ : 0 < J := zero_lt_one.trans_le hJ
  let T := outerGlobalProjection p (ε * J)
  let L₁ : Space →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ) := T.prod ((μ / ε) • T)
  let L₂ : ℝ × ℝ →L[ℝ] (ℝ × ℝ) × (ℝ × ℝ) :=
    (0 : ℝ × ℝ →L[ℝ] ℝ × ℝ).prod ((2 * Real.pi) • ContinuousLinearMap.id ℝ (ℝ × ℝ))
  have hT : ‖T‖ ≤ ε * J := norm_projection_le p (by positivity)
  have hL₁ : ‖L₁‖ ≤ (1 + |μ|) * J := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    have h₁ : ‖T x‖ ≤ ε * J * ‖x‖ := T.le_of_opNorm_le hT x
    have hx : 0 ≤ J * ‖x‖ := by positivity
    refine max_le (h₁.trans ?_) ?_
    · have h₂ := mul_nonneg (abs_nonneg μ) hx
      have h₃ := mul_le_mul_of_nonneg_right hε₁ hx
      nlinarith only [h₂, h₃]
    · change ‖(μ / ε) • T x‖ ≤ _
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hε]
      have h₂ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ |μ| / ε)
      have h₃ : |μ| / ε * (ε * J * ‖x‖) = |μ| * (J * ‖x‖) := by
        field_simp
      rw [h₃] at h₂
      refine h₂.trans ?_
      nlinarith only [hx]
  have hA : outerExactQuietPoint p (ε * J) ε μ = fun z : ℝ × E ↦ L₁ z.2.2 + L₂ z.2.1 := by
    funext z
    refine Prod.ext ?_ ?_
    · change frameProjection p ((ε * J) • z.2.2) = T z.2.2 + 0
      rw [add_zero, outerGlobalProjection_apply]
    · change (2 * Real.pi) • z.2.1 + (μ / ε) • frameProjection p ((ε * J) • z.2.2) =
        (μ / ε) • T z.2.2 + (2 * Real.pi) • z.2.1
      rw [outerGlobalProjection_apply, add_comm]
  have hs₁ : ContDiff ℝ ∞ fun z : ℝ × E ↦ z.2.2 := contDiff_snd.snd
  have hs₂ : ContDiff ℝ ∞ fun z : ℝ × E ↦ z.2.1 := contDiff_snd.fst
  obtain ⟨M, hM, h₁⟩ := word_position hJ₀ w
  obtain ⟨c, hc, h₂⟩ := word_angles (J := J) w (List.length_pos_iff.mp hw)
  rw [hA, outerSlowWord_add (F := fun z : ℝ × E ↦ L₁ z.2.2) (G := fun z : ℝ × E ↦ L₂ z.2.1) (Eventually.of_forall fun z ↦ ⟨(L₁.contDiff.comp hs₁).contDiffAt,
    (L₂.contDiff.comp hs₂).contDiffAt⟩), outerChartRefWord_clm L₁ (Eventually.of_forall fun z ↦ hs₁.contDiffAt),
    outerChartRefWord_clm L₂ (Eventually.of_forall fun z ↦ hs₂.contDiffAt), h₁, h₂]
  have h₃ : ‖L₂ c‖ ≤ 2 * Real.pi := by
    change max ‖(0 : ℝ × ℝ)‖ ‖(2 * Real.pi) • c‖ ≤ _
    rw [norm_zero, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact max_le (by positivity) (mul_le_of_le_one_right (by positivity) hc)
  have h₄ : ‖L₁ (M z.2.2)‖ ≤ (1 + |μ|) * 2 ^ n := by
    have h₅ : ‖M z.2.2‖ ≤ 2 ^ n * J⁻¹ := by
      refine (M.le_opNorm _).trans ((mul_le_of_le_one_right (norm_nonneg _) hz).trans (hM.trans ?_))
      rw [mul_pow]
      refine mul_le_mul (pow_le_pow_right₀ one_le_two hwn) ?_ (by positivity) (by positivity)
      exact pow_le_of_le_one (by positivity) (inv_le_one_of_one_le₀ hJ) hw.ne'
    refine (L₁.le_opNorm _).trans ((mul_le_mul hL₁ h₅ (norm_nonneg _) (by positivity)).trans_eq ?_)
    field_simp
  exact (norm_add_le _ _).trans (by linarith only [h₃, h₄])

/-- Words of a function of the chart position and the translated angles at a point of the sphere. For a
function with jets at most `b` through order `n` at the chart point, the words through order `n` in the
evolution parameter, the angles of period one and the rotations divided by `J` are at most `C b`. The
constant depends on `n` and on the coefficient `μ` of the translation alone. -/
theorem exists_outerExactQuiet_word_le (n : ℕ) (μ : ℝ) : ∃ C ≥ (0 : ℝ), ∀ {p : UnitSphere} {ε J b : ℝ}
    {f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} {z : Phys}, 0 < ε → ε ≤ 1 → 1 ≤ J → 0 ≤ b → ‖z.2.2‖ ≤ 1 →
      (∀ᶠ x in 𝓝 (outerExactQuietPoint p (ε * J) ε μ z), ContDiffAt ℝ ∞ f x) →
      (∀ j ≤ n, ‖iteratedFDeriv ℝ j f (outerExactQuietPoint p (ε * J) ε μ z)‖ ≤ b) →
        ∀ w : List MixedLetter, w.length ≤ n →
          |dampingAmbientWord J (fun z ↦ f (outerExactQuietPoint p (ε * J) ε μ z)) w z| ≤ C * b := by
  obtain ⟨K, hK, hword⟩ := exists_point_word_le n μ
  refine ⟨mixedCompositionCount n * K ^ n, mul_nonneg (mixedCompositionCount_nonneg n) (by positivity), ?_⟩
  intro p ε J b f z hε hε₁ hJ hb hz hf hjet w hw
  have hA := contDiff_outerExactQuietPoint p (ε * J) ε μ
  have h₀ : ∀ᶠ x in 𝓝 z, ContDiffAt ℝ ∞ (outerExactQuietPoint p (ε * J) ε μ) x ∧
      ContDiffAt ℝ ∞ f (outerExactQuietPoint p (ε * J) ε μ x) := by
    filter_upwards [hA.continuous.continuousAt.eventually hf] with x hx
    exact ⟨hA.contDiffAt, hx⟩
  rw [outerSlowWord_comp h₀ w, ← Real.norm_eq_abs]
  refine (outerExactQuiet_chain_le hb hK hw hjet fun v hv hvn ↦ hword hε hε₁ hJ z hz v hv hvn).trans_eq ?_
  ring

end NLW
