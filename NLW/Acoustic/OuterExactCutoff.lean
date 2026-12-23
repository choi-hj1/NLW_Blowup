module

public import NLW.Acoustic.OuterExactWeight
public import NLW.Acoustic.FinitePhysicalMixedTame
import all NLW.Acoustic.FinitePhysicalMixedTame
import all NLW.Acoustic.FinitePhysicalMixedWords
import all NLW.Acoustic.BaseFamilyOuterPrefixComposition
import NLW.Acoustic.BaseFamilyOuterLeadingResidual
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # A smooth cutoff on unit disks of the sphere of radius `J`

Section 6.2, local embedding in the scaled metric. The cutoff is a smooth function of half the
squared chord distance to a center on the sphere of radius `J`. Its words in the scaled rotations
are bounded by numerical constants, independently of `J`, and it is supported where the localizing
weight is comparable to `J ^ 2`.
-/

public section

open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "X" => OuterTorus × UnitSphere
local notation "L" => ShiftedAcousticTangentialLetter
local notation "flow" => finiteAcousticTangentialFlow
local notation "MixedLetter" => AcousticMixedLetter
local notation "Jet" => AcousticJet

local instance instCompactSpaceUnitSphereOuterExactCutoff : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

/-- The vector of the linear function obtained from `⟪y, v⟫` by a word. -/
@[expose] noncomputable def outerExactHeightVector (J : ℝ) (v : Space) : List MixedLetter → Space
  | [] => v
  | none :: _ => 0
  | some j :: w => outerExactStep J j (outerExactHeightVector J v w)

/-- The mixed jet of the height, constant in time. -/
@[expose] noncomputable def outerExactHeightJet (J : ℝ) (p : UnitSphere) : Jet ℝ := fun w _ x ↦
  (if w = [] then J ^ 2 else 0) - J ^ 2 * ⟪(x.2 : Space), outerExactHeightVector J p w⟫_ℝ

theorem outerExactHeightJet_nil (J : ℝ) (p : UnitSphere) (t : ℝ) (x : X) :
    outerExactHeightJet J p [] t x = outerExactHeight J p x := by
  simp only [outerExactHeightJet, outerExactHeight, outerExactHeightVector, ite_true]
  ring

theorem hasMixedJets_outerExactHeightJet (σ J a b : ℝ) (k : ℕ) (p : UnitSphere) :
    HasMixedJets σ J a b k (outerExactHeightJet J p) := by
  intro w _ j t _ x
  have hn : (j :: w = []) = False := by simp
  cases j with
  | none =>
    change HasDerivAt (fun _ : ℝ ↦ outerExactHeightJet J p w 0 x) _ 0
    refine (hasDerivAt_const _ _).congr_deriv ?_
    simp only [outerExactHeightJet, hn, ite_false, outerExactHeightVector, inner_zero_right,
      mul_zero, sub_zero]
  | some j =>
    have h := ((hasDerivAt_inner_outerExactStep J j (outerExactHeightVector J p w) 0 x).const_mul
      (J ^ 2)).const_sub (if w = [] then J ^ 2 else 0)
    simp only [finiteAcousticTangentialFlow_zero, ContinuousMap.id_apply] at h
    refine h.congr_deriv ?_
    simp only [outerExactHeightJet, hn, ite_false, outerExactHeightVector, zero_sub]

theorem norm_outerExactHeightVector_le {J : ℝ} (hJ : 1 ≤ J) (p : UnitSphere)
    (w : List MixedLetter) : ‖outerExactHeightVector J p w‖ ≤ J⁻¹ ^ w.length := by
  have hJ₀ : 0 ≤ J := zero_le_one.trans hJ
  have hJi : 0 ≤ J⁻¹ := inv_nonneg.mpr hJ₀
  induction w with
  | nil =>
    simp only [outerExactHeightVector, List.length_nil, pow_zero]
    exact (mem_sphere_zero_iff_norm.mp p.property).le
  | cons j w ih =>
    cases j with
    | none =>
      simp only [outerExactHeightVector, norm_zero]
      positivity
    | some j =>
      rw [outerExactHeightVector, List.length_cons, pow_succ']
      exact (norm_outerExactStep_le hJ₀ j _).trans (mul_le_mul_of_nonneg_left ih hJi)

/-- On the disk where the height is at most `2` all words of the height are at
most `2`, for every radius `J ≥ 1`. -/
theorem norm_outerExactHeightJet_le {J : ℝ} (hJ : 1 ≤ J) (p : UnitSphere) (w : List MixedLetter)
    (t : ℝ) (x : X) (hx : outerExactHeight J p x ≤ 2) : ‖outerExactHeightJet J p w t x‖ ≤ 2 := by
  have hJ₀ : 0 < J := zero_lt_one.trans_le hJ
  match w with
  | [] =>
    rw [outerExactHeightJet_nil, Real.norm_eq_abs, abs_of_nonneg (outerExactHeight_nonneg J p x)]
    exact hx
  | [none] => simp [outerExactHeightJet, outerExactHeightVector]
  | [some j] =>
    have h := abs_inner_outerExactStep_le hJ₀.le j p x.2
    simp only [outerExactHeightJet, outerExactHeightVector, List.cons_ne_nil, ite_false, zero_sub,
      norm_neg, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg J)]
    rw [outerExactHeight_eq] at hx
    set d := ‖(x.2 : Space) - p‖
    calc
      _ ≤ J ^ 2 * (J⁻¹ * d) := mul_le_mul_of_nonneg_left h (sq_nonneg J)
      _ = J * d := by field_simp
      _ ≤ 2 := by nlinarith only [hx, sq_nonneg (J * d - 2)]
  | i :: j :: w =>
    have h := norm_outerExactHeightVector_le hJ p (i :: j :: w)
    have hv : ‖(x.2 : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp x.2.property
    simp only [outerExactHeightJet, List.cons_ne_nil, ite_false, zero_sub, norm_neg,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg J)]
    have h₁ := abs_real_inner_le_norm (x.2 : Space) (outerExactHeightVector J p (i :: j :: w))
    rw [hv, one_mul] at h₁
    have h₂ : J⁻¹ ^ (i :: j :: w).length ≤ J⁻¹ ^ 2 :=
      pow_le_pow_of_le_one (inv_nonneg.mpr hJ₀.le) (inv_le_one_of_one_le₀ hJ) (by simp)
    calc
      _ ≤ J ^ 2 * J⁻¹ ^ 2 := mul_le_mul_of_nonneg_left (h₁.trans (h.trans h₂)) (sq_nonneg J)
      _ = 1 := by field_simp
      _ ≤ 2 := by norm_num

/-- The profile of the cutoff: `1` near zero and `0` beyond `2`. -/
noncomputable def outerExactProfile (s : ℝ) : ℝ := Real.smoothTransition (2 - s)

theorem contDiff_outerExactProfile : ContDiff ℝ ∞ outerExactProfile :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

private theorem iteratedFDeriv_outerExactProfile_zero (i : ℕ) {s : ℝ} (hs : 2 < s) :
    iteratedFDeriv ℝ i outerExactProfile s = 0 := by
  have h : outerExactProfile =ᶠ[𝓝 s] fun _ ↦ 0 := by
    filter_upwards [lt_mem_nhds hs] with r hr
    exact Real.smoothTransition.zero_of_nonpos (by linarith only [hr])
  rw [(h.iteratedFDeriv ℝ i).eq_of_nhds]
  exact congrFun (iteratedFDeriv_fun_zero (𝕜 := ℝ) (E := ℝ) (F := ℝ)) s

/-- The mixed jet of the cutoff centered at `p`. -/
noncomputable def outerExactCutoffJet (J : ℝ) (p : UnitSphere) : Jet ℝ :=
  finiteAcousticCompositionJet outerExactProfile (outerExactHeightJet J p)

theorem hasMixedJets_outerExactCutoffJet (σ J a b : ℝ) (k : ℕ) (p : UnitSphere) :
    HasMixedJets σ J a b k (outerExactCutoffJet J p) :=
  (hasMixedJets_outerExactHeightJet σ J a b k p).comp fun _ _ _ ↦
    contDiff_outerExactProfile.contDiffAt

theorem outerExactCutoffJet_center (J : ℝ) (p : UnitSphere) (t : ℝ) (θ : OuterTorus) :
    outerExactCutoffJet J p [] t (θ, p) = 1 := by
  rw [outerExactCutoffJet, finiteAcousticCompositionJet_nil, outerExactHeightJet_nil,
    outerExactHeight_eq]
  simp only [sub_self, norm_zero, mul_zero]
  exact Real.smoothTransition.one_of_one_le (by norm_num)

theorem continuous_outerExactCutoffJet (J : ℝ) (p : UnitSphere) (w : List MixedLetter) (t : ℝ) :
    Continuous (outerExactCutoffJet J p w t) := by
  have hh (v : List MixedLetter) : Continuous (outerExactHeightJet J p v t) := by
    unfold outerExactHeightJet
    fun_prop
  unfold outerExactCutoffJet finiteAcousticCompositionJet
  have h (l : List MixedChainTerm) : Continuous fun x ↦
      (l.map fun q ↦ q.eval outerExactProfile (outerExactHeightJet J p) t x).sum := by
    induction l with
    | nil => simpa using continuous_const
    | cons q l ih =>
      simp only [List.map_cons, List.sum_cons]
      refine Continuous.add ?_ ih
      have hd : Continuous fun x ↦
          iteratedFDeriv ℝ q.arity outerExactProfile (outerExactHeightJet J p [] t x) :=
        (contDiff_outerExactProfile.continuous_iteratedFDeriv (by simp)).comp (hh [])
      exact hd.eval (continuous_pi fun i ↦ hh (q.word i))
  exact h _

/-- Section 6.2: through order four all words of the cutoff are controlled by the square root of the
localizing weight, with a constant that is independent of `J`, of `ε` and of the center.
-/
theorem exists_outerExactCutoffJet_sq_le :
    ∃ K ≥ (0 : ℝ), ∀ {ε J : ℝ}, |ε| ≤ 1 → 1 ≤ J → ∀ (p : UnitSphere) (w : List MixedLetter),
      w.length ≤ 4 → ∀ (t : ℝ) (x : X),
      J ^ 2 * ‖outerExactCutoffJet J p w t x‖ ^ 2 ≤ K * outerExactWeight ε J p x := by
  have hb (i : Fin 5) := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    (contDiff_outerExactProfile.continuous_iteratedFDeriv (m := i) (by simp)).continuousOn
  choose D hD using hb
  let A := ∑ i : Fin 5, max (D i) 0
  have hA : 0 ≤ A := Finset.sum_nonneg fun i _ ↦ le_max_right _ _
  have hDA (i : ℕ) (hi : i ≤ 4) (s : ℝ) (hs : 0 ≤ s) :
      ‖iteratedFDeriv ℝ i outerExactProfile s‖ ≤ A := by
    by_cases h : s ≤ 2
    · exact (hD ⟨i, by omega⟩ s ⟨hs, h⟩).trans ((le_max_left _ _).trans
        (Finset.single_le_sum (f := fun i : Fin 5 ↦ max (D i) 0) (fun i _ ↦ le_max_right _ _)
          (Finset.mem_univ (⟨i, by omega⟩ : Fin 5))))
    · rw [iteratedFDeriv_outerExactProfile_zero i (not_le.mp h), norm_zero]
      exact hA
  let Q := mixedCompositionCount 4 * (A * 2 ^ 4 * 2)
  refine ⟨9 * Q ^ 2, by positivity, ?_⟩
  intro ε J hε hJ p w hw t x
  by_cases hx : outerExactHeight J p x ≤ 2
  · have h : ‖outerExactCutoffJet J p w t x‖ ≤ Q :=
      norm_finiteAcousticCompositionJet_le_pow hA one_le_two hw
        (fun i hi ↦ by
          rw [outerExactHeightJet_nil]
          exact hDA i hi _ (outerExactHeight_nonneg J p x))
        (fun v _ ↦ norm_outerExactHeightJet_le hJ p v t x hx)
    have h₁ := le_outerExactWeight hε p x hx
    have h₂ := pow_le_pow_left₀ (norm_nonneg _) h 2
    calc
      _ ≤ J ^ 2 * Q ^ 2 := mul_le_mul_of_nonneg_left h₂ (sq_nonneg J)
      _ = 9 * Q ^ 2 * (J ^ 2 / 9) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (by positivity)
  · have h : ‖outerExactCutoffJet J p w t x‖ ≤ mixedCompositionCount 4 *
        (0 * (1 + ∑ v ∈ graphWordsThrough MixedLetter 4, ‖outerExactHeightJet J p v t x‖) ^ 4 *
          (1 + ∑ v ∈ graphWordsThrough MixedLetter 4, ‖outerExactHeightJet J p v t x‖)) := by
      refine norm_finiteAcousticCompositionJet_le_pow le_rfl ?_ hw (fun i _ ↦ ?_) (fun v hv ↦ ?_)
      · exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      · rw [outerExactHeightJet_nil, iteratedFDeriv_outerExactProfile_zero i (not_le.mp hx),
          norm_zero]
      · have := Finset.single_le_sum (f := fun v ↦ ‖outerExactHeightJet J p v t x‖)
          (fun _ _ ↦ norm_nonneg _) (mem_graphWordsThrough.mpr hv)
        linarith only [this]
    rw [zero_mul, zero_mul, mul_zero] at h
    have h₀ : ‖outerExactCutoffJet J p w t x‖ = 0 := le_antisymm h (norm_nonneg _)
    rw [h₀]
    have h₁ := mul_nonneg (by positivity : 0 ≤ 9 * Q ^ 2) (outerExactWeight_nonneg ε J p x)
    simpa only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero] using h₁

end NLW
