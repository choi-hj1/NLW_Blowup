module

public import NLW.Acoustic.OuterFlatCauchyTaylor

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Extension of data from a small disk

Lemma B.4(iii), shrinking domains: data known on a disk of radius `r ≤ 1 / 32` in the slow
variables, with center within `1 / 32` of the middle of the cell, extend from the disk of radius `7
r / 8` to the flat torus, with bounds of the derivatives through order nine which do not depend on
`r`. The Taylor polynomial is cut off at unit scale and the remainder at scale `r`; derivatives
through order eighteen are used.
-/

public section

namespace NLW

open Set Filter
open scoped Topology ContDiff

/-- The profile of the cutoff at unit scale. -/
@[expose] noncomputable def discProfile (x : FlatPoint) : ℝ :=
  Real.smoothTransition ((87 / 100 - planarNormSq x.1) * 10)

/-- The affine map which moves the disk to the unit disk. -/
@[expose] noncomputable def discScale (s₀ : ℝ × ℝ) (r : ℝ) (x : FlatPoint) : FlatPoint :=
  (r⁻¹ • (x.1 - s₀), x.2)

theorem contDiff_discProfile : ContDiff ℝ ∞ discProfile := by
  unfold discProfile planarNormSq
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

/-- The profile has bounded derivatives. -/
private theorem exists_profile_bound (w : List BootLetter) :
    ∃ C, 0 ≤ C ∧ ∀ x, |outerChartWord flatDir w discProfile x| ≤ C := by
  have hsm := contDiff_outerChartWord (δ := flatDir) contDiff_discProfile w
  -- The derivatives do not depend on the angles.
  have hinv : ∀ (w : List BootLetter) (x : FlatPoint) (a : ℝ × ℝ),
      outerChartWord flatDir w discProfile (x + (0, a)) = outerChartWord flatDir w discProfile x := by
    intro w
    induction w with
    | nil => intro x a; simp [discProfile]
    | cons l w ih =>
      intro x a
      have h := fderiv_comp_add_right (𝕜 := ℝ) (f := outerChartWord flatDir w discProfile)
        (x := x) ((0, a) : FlatPoint)
      rw [funext fun x ↦ ih x a] at h
      exact congrArg (fun L : FlatPoint →L[ℝ] ℝ ↦ L (flatDir l)) h.symm
  obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : ℝ × ℝ) 1).prod
    (isCompact_singleton (x := (0 : ℝ × ℝ)))).exists_bound_of_continuousOn
      hsm.continuous.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : planarNormSq x.1 ≤ 9 / 10
  · have e : x = (x.1, 0) + (0, x.2) := by simp
    rw [e, hinv]
    refine (hC (x.1, 0) ⟨?_, rfl⟩).trans (le_max_left _ _)
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    have h₁ : x.1.1 ^ 2 ≤ 1 := by
      have : x.1.1 ^ 2 ≤ planarNormSq x.1 := le_add_of_nonneg_right (sq_nonneg _)
      linarith only [this, hx]
    have h₂ : x.1.2 ^ 2 ≤ 1 := by
      have : x.1.2 ^ 2 ≤ planarNormSq x.1 := le_add_of_nonneg_left (sq_nonneg _)
      linarith only [this, hx]
    exact max_le ((sq_le_one_iff_abs_le_one _).mp h₁) ((sq_le_one_iff_abs_le_one _).mp h₂)
  · have hopen : IsOpen {x : FlatPoint | 87 / 100 < planarNormSq x.1} :=
      isOpen_lt continuous_const (by unfold planarNormSq; fun_prop)
    have hz : EqOn discProfile (fun _ ↦ 0) {x : FlatPoint | 87 / 100 < planarNormSq x.1} := by
      intro y hy
      refine Real.smoothTransition.zero_of_nonpos ?_
      have : (87 : ℝ) / 100 < planarNormSq y.1 := hy
      linarith only [this]
    have h := outerChartWord_congr_of_isOpen (δ := flatDir) hopen hz w
      (show x ∈ {x : FlatPoint | 87 / 100 < planarNormSq x.1} from by
        change 87 / 100 < planarNormSq x.1
        linarith only [not_le.mp hx])
    have h₀ : outerChartWord flatDir w (fun _ : FlatPoint ↦ (0 : ℝ)) x = 0 := by
      rcases eq_or_ne w [] with rfl | hw
      · rfl
      · rw [outerChartWord_const 0 hw]
    rw [h, h₀, abs_zero]
    exact le_max_right _ _

/-- The derivatives of the scaled profile. -/
private theorem abs_scaled_profile_le {s₀ : ℝ × ℝ} {r : ℝ} (hr : 0 < r) (w : List BootLetter)
    {C : ℝ} (hC : ∀ x, |outerChartWord flatDir w discProfile x| ≤ C) (x : FlatPoint) :
    |outerChartWord flatDir w (fun x ↦ discProfile (discScale s₀ r x)) x| ≤ (r⁻¹) ^ slowCount w * C := by
  have hr' : 0 ≤ r⁻¹ := (inv_pos.mpr hr).le
  have main (w : List BootLetter) : outerChartWord flatDir w (fun x ↦ discProfile (discScale s₀ r x)) =
      fun x ↦ (r⁻¹) ^ slowCount w * outerChartWord flatDir w discProfile (discScale s₀ r x) := by
    induction w with
    | nil => funext x; simp [slowCount]
    | cons l w ih =>
      funext x
      rw [outerChartWord_cons, ih]
      have hsm := contDiff_outerChartWord (δ := flatDir) contDiff_discProfile w
      have h₁ := (hsm.differentiable (by simp) (discScale s₀ r x)).hasFDerivAt
      let M : FlatPoint →L[ℝ] FlatPoint :=
        (r⁻¹ • ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)).prod
          (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ))
      have h₂ : HasFDerivAt (discScale s₀ r) M x := by
        have k : HasFDerivAt (fun x : FlatPoint ↦ M x + (r⁻¹ • (-s₀), 0)) M x :=
          M.hasFDerivAt.add_const _
        refine k.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
        refine Prod.ext ?_ ?_
        · change r⁻¹ • (y.1 - s₀) = r⁻¹ • y.1 + r⁻¹ • (-s₀)
          rw [← smul_add, sub_eq_add_neg]
        · change y.2 = y.2 + 0
          rw [add_zero]
      have h₃ := ((h₁.comp x h₂).const_mul ((r⁻¹) ^ slowCount w)).fderiv
      have h₄ := congrArg (fun L : FlatPoint →L[ℝ] ℝ ↦ L (flatDir l)) h₃
      refine h₄.trans ?_
      change (r⁻¹) ^ slowCount w * fderiv ℝ (outerChartWord flatDir w discProfile)
        (discScale s₀ r x) (M (flatDir l)) = _
      rcases l with i | i
      · have e : M (flatDir (Sum.inl i)) = flatDir (Sum.inl i) := by
          refine Prod.ext ?_ rfl
          change r⁻¹ • (0 : ℝ × ℝ) = 0
          rw [smul_zero]
        rw [e]
        rfl
      · have e : M (flatDir (Sum.inr i)) = r⁻¹ • flatDir (Sum.inr i) := by
          refine Prod.ext rfl ?_
          change (0 : ℝ × ℝ) = r⁻¹ • (0 : ℝ × ℝ)
          rw [smul_zero]
        rw [e, map_smul, smul_eq_mul, slowCount, pow_succ, mul_assoc]
        rfl
  rw [main, abs_mul, abs_of_nonneg (pow_nonneg hr' _)]
  exact mul_le_mul_of_nonneg_left (hC _) (pow_nonneg hr' _)

/-- The product rule for bounds at one point. -/
private theorem abs_word_mul_le_at {f g : FlatPoint → ℝ} (hf : IsFlat f) (hg : IsFlat g)
    {w : List BootLetter} {x : FlatPoint} {B : ℝ}
    (h : ∀ u v : List BootLetter, u.length + v.length ≤ w.length →
      |flatWord u f x| * |flatWord v g x| ≤ B) :
    |flatWord w (fun x ↦ f x * g x) x| ≤ 2 ^ w.length * B := by
  rw [flatWord_mul hf hg]
  have h₁ : |f x * flatWord w g x| ≤ B := by
    rw [abs_mul]
    exact h [] w (by simp)
  have h₂ := abs_list_sum_le (outerChartSplits w) (C := B)
    (g := fun q ↦ flatWord q.1 f x * flatWord q.2 g x) fun q hq ↦ by
      have hl := (outerChartSplits_perm hq).1.length_eq
      rw [List.length_append] at hl
      rw [abs_mul]
      exact h _ _ hl.le
  have h₃ : ((outerChartSplits w).length : ℝ) + 1 = 2 ^ w.length := by
    rw [← Nat.cast_one, ← Nat.cast_add, outerChartSplits_length, Nat.cast_pow, Nat.cast_two]
  refine (abs_add_le _ _).trans ?_
  rw [← h₃]
  linarith only [h₁, h₂]

/-- The Taylor terms are bounded by the derivatives over the center. -/
private theorem exists_taylor_bound (k m : ℕ) : ∃ C, 0 ≤ C ∧ ∀ s₀ : ℝ × ℝ,
    (|s₀.1 - 1 / 2| < 1 / 8 ∧ |s₀.2 - 1 / 2| < 1 / 8) → ∀ {f : FlatPoint → ℝ}, IsFlat f → ∀ M,
      (∀ w : List BootLetter, w.length ≤ m + k → ∀ a, |flatWord w f (s₀, a)| ≤ M) →
        FlatSup m (slowTaylor s₀ k f) (C * M) := by
  induction k with
  | zero =>
    refine ⟨1, zero_le_one, fun s₀ _ f hf M hM ↦ ?_⟩
    rw [one_mul]
    -- A slow letter gives zero, and an angle letter acts on the coefficient.
    have main : ∀ (w : List BootLetter) {f : FlatPoint → ℝ}, IsFlat f →
        flatWord w (slowTaylor s₀ 0 f) = (fun _ ↦ 0) ∨
          flatWord w (slowTaylor s₀ 0 f) = slowTaylor s₀ 0 (flatWord w f) := by
      intro w
      induction w with
      | nil => exact fun _ ↦ Or.inr rfl
      | cons l w ih =>
        intro f hf
        rcases ih hf with h | h
        · refine Or.inl ?_
          rw [flatWord_cons, h]
          exact outerChartWord_const 0 (by simp)
        · rw [flatWord_cons, h]
          rcases l with i | i
          · refine Or.inr (funext fun x ↦ ?_)
            rw [slowTaylor_angle 0 (hf.word w)]
            rfl
          · refine Or.inl (funext fun x ↦ ?_)
            refine flatWord_single_eq (isFlat_slowTaylor s₀ 0 (hf.word w)) _ x ?_
            have e : (fun s : ℝ ↦ slowTaylor s₀ 0 (flatWord w f) (x + s • flatDir (Sum.inr i))) =
                fun _ ↦ flatWord w f (s₀, x.2) := by
              funext s
              simp [slowTaylor, flatDir]
            exact e ▸ hasDerivAt_const _ _
    intro w hw x
    have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM [] (Nat.zero_le _) 0)
    rcases main w hf with h | h
    · rw [h, abs_zero]
      exact hM₀
    · rw [h]
      exact hM w (by omega) x.2
  | succ k ih =>
    obtain ⟨C, hC, h⟩ := ih
    -- The offsets are bounded uniformly in the center.
    obtain ⟨Z, hZ, hoff⟩ : ∃ Z, 0 ≤ Z ∧ ∀ s₀ : ℝ × ℝ,
        (|s₀.1 - 1 / 2| < 1 / 8 ∧ |s₀.2 - 1 / 2| < 1 / 8) → ∀ i, FlatSup m (slowOffset s₀ i) Z := by
      obtain ⟨Z, hZ, hz⟩ := exists_common_constant (ι := Fin 2)
        (P := fun i C ↦ FlatSup m (slowOffset (1 / 2, 1 / 2) i) C) (fun i _ _ hC h ↦ h.mono hC)
        fun i ↦ (isFlat_slowOffset _ i).exists_sup m
      refine ⟨Z + 1, by positivity, fun s₀ hs i w hw x ↦ ?_⟩
      have e : slowOffset s₀ i = fun x ↦ slowOffset (1 / 2, 1 / 2) i x +
          (if i = 0 then 1 / 2 - s₀.1 else 1 / 2 - s₀.2) := by
        funext x
        unfold slowOffset
        split_ifs <;> ring
      have hc : |(if i = 0 then 1 / 2 - s₀.1 else 1 / 2 - s₀.2)| ≤ 1 := by
        split_ifs
        · rw [abs_sub_comm]
          exact hs.1.le.trans (by norm_num)
        · rw [abs_sub_comm]
          exact hs.2.le.trans (by norm_num)
      rw [e, flatWord_add (isFlat_slowOffset _ i) (IsFlat.const _)]
      refine (abs_add_le _ _).trans (add_le_add (hz i w hw x) ?_)
      rcases eq_or_ne w [] with rfl | hne
      · exact hc
      · have : flatWord w (fun _ : FlatPoint ↦ (if i = 0 then 1 / 2 - s₀.1 else 1 / 2 - s₀.2)) x = 0 :=
          congrFun (outerChartWord_const _ hne) x
        rw [this, abs_zero]
        exact zero_le_one
    refine ⟨2 * (2 ^ m * (Z * C)), by positivity, fun s₀ hs f hf M hM ↦ ?_⟩
    have hF (i : Fin 2) := (isFlat_slowOffset s₀ i).mul
      (isFlat_slowTaylor s₀ k (hf.word [Sum.inr i]))
    have hsum := FlatSup.sum Finset.univ hF fun i ↦
      FlatSup.mul (isFlat_slowOffset s₀ i) (isFlat_slowTaylor s₀ k (hf.word [Sum.inr i]))
        (hoff s₀ hs i) (h s₀ hs (hf.word [Sum.inr i]) M fun w hw a ↦ by
          rw [← flatWord_append]
          exact hM _ (by simp only [List.length_append, List.length_singleton]; omega) a)
    refine FlatSup.mono hsum (le_of_eq ?_)
    rw [Finset.card_univ, Fintype.card_fin]
    push_cast
    ring

/-- Away from `1 / 2` the cutoff of one variable vanishes on a neighborhood. -/
private theorem near_eventually_zero {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (h : 1 / 8 ≤ |s - 1 / 2|) :
    ∀ᶠ s' in 𝓝 s, flatNear s' = 0 := by
  have hpi := Real.pi_pos
  have habs : |s - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
  have e : Real.cos (2 * Real.pi * (s - 1 / 2)) = Real.cos (2 * Real.pi * |s - 1 / 2|) := by
    have e₁ : 2 * Real.pi * |s - 1 / 2| = |2 * Real.pi * (s - 1 / 2)| := by
      rw [abs_mul, abs_of_pos Real.two_pi_pos]
    rw [e₁, Real.cos_abs]
  have h₁ : Real.cos (2 * Real.pi * |s - 1 / 2|) ≤ Real.cos (Real.pi / 4) := by
    refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
    · nlinarith only [habs, hpi]
    · nlinarith only [h, hpi]
  rw [Real.cos_pi_div_four, ← e] at h₁
  have h₂ : √2 / 2 < 3 / 4 := by
    have : √2 < 3 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    linarith only [this]
  have hc : Continuous fun s : ℝ ↦ Real.cos (2 * Real.pi * (s - 1 / 2)) :=
    Real.continuous_cos.comp (by fun_prop)
  filter_upwards [hc.continuousAt.eventually_lt_const (h₁.trans_lt h₂)] with s' hs'
  exact Real.smoothTransition.zero_of_nonpos (by linarith only [hs'])

/-- The cutoff at unit scale vanishes near the points outside the inner box. -/
private theorem nearSlow_eventually_zero {x : FlatPoint} (hx : x ∈ flatCube) (hin : x ∉ flatInner) :
    ∀ᶠ y in 𝓝 x, flatNearSlow y = 0 := by
  have c₁ : Tendsto (fun y : FlatPoint ↦ y.1.1) (𝓝 x) (𝓝 x.1.1) :=
    (by fun_prop : Continuous fun y : FlatPoint ↦ y.1.1).continuousAt
  have c₂ : Tendsto (fun y : FlatPoint ↦ y.1.2) (𝓝 x) (𝓝 x.1.2) :=
    (by fun_prop : Continuous fun y : FlatPoint ↦ y.1.2).continuousAt
  by_cases h : |x.1.1 - 1 / 2| < 1 / 8
  · have h' : 1 / 8 ≤ |x.1.2 - 1 / 2| := not_lt.mp fun h' ↦ hin ⟨h, h'⟩
    filter_upwards [c₂.eventually (near_eventually_zero hx.1.2 h')] with y hy
    unfold flatNearSlow
    rw [hy, mul_zero]
  · filter_upwards [c₁.eventually (near_eventually_zero hx.1.1 (not_lt.mp h))] with y hy
    unfold flatNearSlow
    rw [hy, zero_mul]

theorem isFlat_nearSlow : IsFlat flatNearSlow := by
  refine ⟨(contDiff_flatNear.comp (by fun_prop : ContDiff ℝ ∞ fun x : FlatPoint ↦ x.1.1)).mul
    (contDiff_flatNear.comp (by fun_prop : ContDiff ℝ ∞ fun x : FlatPoint ↦ x.1.2)), fun l x ↦ ?_⟩
  have h₁ := periodic_flatNear x.1.1
  have h₂ := periodic_flatNear x.1.2
  unfold flatNearSlow
  rcases l with i | i <;> fin_cases i <;> simp [flatDir, h₁, h₂]

/-- The cutoff at scale `r`, periodic. -/
private noncomputable def discCut (s₀ : ℝ × ℝ) (r : ℝ) (x : FlatPoint) : ℝ :=
  Real.smoothTransition ((87 / 100 - r⁻¹ ^ 2 * ∑ i, slowOffset s₀ i x ^ 2) * 10)

private theorem isFlat_discCut (s₀ : ℝ × ℝ) (r : ℝ) : IsFlat (discCut s₀ r) := by
  have h := isFlat_slowOffset s₀
  refine ⟨Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_const.mul
    (ContDiff.sum fun i _ ↦ (h i).smooth.pow 2))).mul contDiff_const), fun l x ↦ ?_⟩
  unfold discCut
  simp only [(h _).periodic]

private theorem discCut_eq {s₀ : ℝ × ℝ} (r : ℝ) :
    EqOn (discCut s₀ r) (fun x ↦ discProfile (discScale s₀ r x)) flatInner := by
  intro x hx
  unfold discCut discProfile discScale planarNormSq
  rw [Fin.sum_univ_two, slowOffset_eq hx, slowOffset_eq hx]
  simp only [ite_true, one_ne_zero, ite_false, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Prod.fst_sub, Prod.snd_sub]
  congr 2
  ring

/-- Appendix B.2, extension from a disk in the slow variables, with bounds uniform in the radius and
in the center. -/
theorem exists_flat_extension : ∃ C, 0 ≤ C ∧ ∀ s₀ : ℝ × ℝ,
    (|s₀.1 - 1 / 2| ≤ 1 / 32 ∧ |s₀.2 - 1 / 2| ≤ 1 / 32) → ∀ r, 0 < r → r ≤ 1 / 32 →
    ∀ f : FlatPoint → ℝ, IsFlat f → ∀ M, (∀ w : List BootLetter, w.length ≤ 18 → ∀ x ∈ flatInner,
      planarNormSq (x.1 - s₀) < r ^ 2 → |flatWord w f x| ≤ M) →
    ∃ g : FlatPoint → ℝ, IsFlat g ∧ FlatSup 9 g (C * M) ∧ ∀ x ∈ flatInner,
      planarNormSq (x.1 - s₀) ≤ (7 / 8 * r) ^ 2 → g x = f x := by
  -- The constants.
  obtain ⟨N, hN⟩ := isFlat_nearSlow.exists_sup 9
  have hN₀ := hN.nonneg
  obtain ⟨CT, hCT, hT⟩ := exists_common_constant (ι := Fin 9)
    (P := fun k C ↦ ∀ s₀ : ℝ × ℝ, (|s₀.1 - 1 / 2| < 1 / 8 ∧ |s₀.2 - 1 / 2| < 1 / 8) →
      ∀ {f : FlatPoint → ℝ}, IsFlat f → ∀ M, (∀ w : List BootLetter, w.length ≤ 9 + k.val →
        ∀ a, |flatWord w f (s₀, a)| ≤ M) → FlatSup 9 (slowTaylor s₀ k.val f) (C * M))
    (fun k _ _ hC h s₀ hs f hf M hM ↦ (h s₀ hs hf M hM).mono (mul_le_mul_of_nonneg_right hC
      ((abs_nonneg _).trans (hM [] (Nat.zero_le _) 0))))
    fun k ↦ (exists_taylor_bound k.val 9).imp fun _ h ↦ h.2
  obtain ⟨CP, hCP⟩ : ∃ C, ∀ w ∈ flatWords 9, ∀ x, |outerChartWord flatDir w discProfile x| ≤ C := by
    choose P hP₀ hP using exists_profile_bound
    obtain ⟨C, hC⟩ := ((flatWords 9).image P).bddAbove
    exact ⟨C, fun w hw x ↦ (hP w x).trans (hC (Finset.mem_image_of_mem P hw))⟩
  have hCP₀ : 0 ≤ CP := (abs_nonneg _).trans (hCP [] (mem_flatWords.mpr (Nat.zero_le _)) 0)
  refine ⟨2 ^ 9 * (N * (9 * CT)) + 2 ^ 9 * (N * (2 ^ 9 * (2 ^ 9 * CP))), by positivity, ?_⟩
  intro s₀ hs₀ r hr hr₁ f hf M hM
  have hs : |s₀.1 - 1 / 2| < 1 / 8 ∧ |s₀.2 - 1 / 2| < 1 / 8 :=
    ⟨hs₀.1.trans_lt (by norm_num), hs₀.2.trans_lt (by norm_num)⟩
  have hbase (w : List BootLetter) (hw : w.length ≤ 18) (a : ℝ × ℝ) : |flatWord w f (s₀, a)| ≤ M := by
    refine hM w hw (s₀, a) hs ?_
    change planarNormSq (s₀ - s₀) < r ^ 2
    rw [sub_self]
    simpa [planarNormSq] using pow_pos hr 2
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hbase [] (Nat.zero_le _) 0)
  let T : FlatPoint → ℝ := fun x ↦ ∑ k ∈ Finset.range 9, ((k.factorial : ℝ))⁻¹ * slowTaylor s₀ k f x
  let R : FlatPoint → ℝ := slowRemainder s₀ 9 f
  have hTf : IsFlat T := IsFlat.sum _ fun k ↦ (isFlat_slowTaylor s₀ k hf).const_mul _
  have hRf : IsFlat R := isFlat_slowRemainder s₀ 9 hf
  have hcut := isFlat_discCut s₀ r
  have hnear := isFlat_nearSlow
  have hhf : IsFlat fun x ↦ flatNearSlow x * (discCut s₀ r x * R x) := hnear.mul (hcut.mul hRf)
  -- The Taylor polynomial.
  have hTs : FlatSup 9 T (9 * CT * M) := by
    have e : T = fun x ↦ ∑ k : Fin 9, ((k.val.factorial : ℝ))⁻¹ * slowTaylor s₀ k.val f x :=
      funext fun x ↦ Finset.sum_range _
    rw [e]
    refine (FlatSup.sum Finset.univ (M := CT * M)
      (fun k : Fin 9 ↦ (isFlat_slowTaylor s₀ k.val hf).const_mul _) fun k ↦ ?_).mono (le_of_eq ?_)
    · refine ((hT k s₀ hs hf M fun w hw a ↦ hbase w (by omega) a).const_mul
        (isFlat_slowTaylor s₀ k.val hf) _).mono ?_
      have hk : (1 : ℝ) ≤ (k.val.factorial : ℝ) := Nat.one_le_cast.mpr (Nat.factorial_pos _)
      rw [abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hk))]
      exact mul_le_of_le_one_left (mul_nonneg hCT hM₀) (inv_le_one_of_one_le₀ hk)
    · rw [Finset.card_univ, Fintype.card_fin]
      push_cast
      ring
  -- The remainder.
  have hsmall : FlatSup 9 (fun x ↦ flatNearSlow x * (discCut s₀ r x * R x))
      (2 ^ 9 * (N * (2 ^ 9 * (2 ^ 9 * CP * M)))) := by
    intro w hw x₀
    obtain ⟨x, hx, hxx⟩ := exists_flat_cell x₀
    rw [hxx _ (hhf.word w).periodic]
    have hB : 0 ≤ 2 ^ 9 * (N * (2 ^ 9 * (2 ^ 9 * CP * M))) := by positivity
    by_cases hG : x ∈ flatInner ∧ planarNormSq (x.1 - s₀) < r ^ 2
    · -- A point of the disk.
      obtain ⟨hin, hxr⟩ := hG
      have b₁ (v : List BootLetter) (hv : v.length ≤ 9) :
          |flatWord v (discCut s₀ r) x| ≤ (r⁻¹) ^ slowCount v * CP := by
        have h₁ : flatWord v (discCut s₀ r) x =
            outerChartWord flatDir v (fun x ↦ discProfile (discScale s₀ r x)) x :=
          outerChartWord_congr_of_isOpen (δ := flatDir) isOpen_flatInner (discCut_eq r) v hin
        rw [h₁]
        exact abs_scaled_profile_le hr v (hCP v (mem_flatWords.mpr hv)) x
      have b₂ (v : List BootLetter) (hv : v.length ≤ 9) :
          |flatWord v R x| ≤ (2 * r) ^ (9 - slowCount v) * M := by
        rw [slowRemainder_word 9 hf v hin]
        refine abs_slowRemainder_le hs hr _ (hf.word v) (fun v' _ hv' y hy hyr ↦ ?_) x hin hxr
        rw [← flatWord_append]
        exact hM _ (by rw [List.length_append]; omega) y hy hyr
      have b₃ (v : List BootLetter) (hv : v.length ≤ 9) :
          |flatWord v (fun x ↦ discCut s₀ r x * R x) x| ≤ 2 ^ 9 * (2 ^ 9 * CP * M) := by
        refine (abs_word_mul_le_at hcut hRf (B := 2 ^ 9 * CP * M) fun u u' huu ↦ ?_).trans
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hv) (by positivity))
        have k₁ := b₁ u (by omega)
        have k₂ := b₂ u' (by omega)
        refine (mul_le_mul k₁ k₂ (abs_nonneg _) (by positivity)).trans ?_
        have n₁ := slowCount_le u
        have n₂ := slowCount_le u'
        have k₃ : (r⁻¹) ^ slowCount u * r ^ (9 - slowCount u') ≤ 1 := by
          have k₄ : r ^ (9 - slowCount u') ≤ r ^ slowCount u :=
            pow_le_pow_of_le_one hr.le (hr₁.trans (by norm_num)) (by omega)
          refine (mul_le_mul_of_nonneg_left k₄ (by positivity)).trans_eq ?_
          rw [← mul_pow, inv_mul_cancel₀ hr.ne', one_pow]
        have k₅ : (2 : ℝ) ^ (9 - slowCount u') ≤ 2 ^ 9 :=
          pow_le_pow_right₀ one_le_two (Nat.sub_le _ _)
        have e : (r⁻¹) ^ slowCount u * CP * ((2 * r) ^ (9 - slowCount u') * M) =
            ((r⁻¹) ^ slowCount u * r ^ (9 - slowCount u')) * (2 ^ (9 - slowCount u') * (CP * M)) := by
          rw [mul_pow]
          ring
        rw [e]
        have k₆ : 0 ≤ CP * M := mul_nonneg hCP₀ hM₀
        refine (mul_le_mul k₃ (mul_le_mul_of_nonneg_right k₅ k₆) (by positivity)
          zero_le_one).trans_eq ?_
        ring
      refine (abs_word_mul_le_at hnear (hcut.mul hRf) (B := N * (2 ^ 9 * (2 ^ 9 * CP * M)))
        fun u u' huu ↦ ?_).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hw)
          (by positivity))
      exact mul_le_mul (hN u (by omega) x) (b₃ u' (by omega)) (abs_nonneg _) hN₀
    · -- Elsewhere the function vanishes on a neighborhood.
      have hev : ∀ᶠ y in 𝓝 x, flatNearSlow y * (discCut s₀ r y * R y) = 0 := by
        by_cases hin : x ∈ flatInner
        · have hxr : r ^ 2 ≤ planarNormSq (x.1 - s₀) := not_lt.mp fun h ↦ hG ⟨hin, h⟩
          have hc : Continuous fun y : FlatPoint ↦ planarNormSq (y.1 - s₀) := by
            unfold planarNormSq
            fun_prop
          have hlt : 87 / 100 * r ^ 2 < planarNormSq (x.1 - s₀) := by
            have := pow_pos hr 2
            linarith only [hxr, this]
          filter_upwards [isOpen_flatInner.mem_nhds hin, hc.continuousAt.eventually_const_lt hlt]
            with y hy hyr
          have h₁ : discCut s₀ r y = 0 := by
            rw [discCut_eq r hy]
            refine Real.smoothTransition.zero_of_nonpos ?_
            have h₂ : planarNormSq (discScale s₀ r y).1 = (r⁻¹) ^ 2 * planarNormSq (y.1 - s₀) := by
              unfold discScale planarNormSq
              simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
              ring
            rw [h₂]
            have h₃ := mul_le_mul_of_nonneg_left hyr.le (sq_nonneg r⁻¹)
            have h₄ : (r⁻¹) ^ 2 * (87 / 100 * r ^ 2) = 87 / 100 := by field_simp
            linarith only [h₃, h₄]
          rw [h₁, zero_mul, mul_zero]
        · filter_upwards [nearSlow_eventually_zero hx hin] with y hy
          rw [hy, zero_mul]
      obtain ⟨U, hU, hUo, hxU⟩ := _root_.eventually_nhds_iff.mp hev
      have h₁ := outerChartWord_congr_of_isOpen (δ := flatDir) hUo
        (f := fun x ↦ flatNearSlow x * (discCut s₀ r x * R x)) (g := fun _ ↦ 0) hU w hxU
      have h₀ : outerChartWord flatDir w (fun _ : FlatPoint ↦ (0 : ℝ)) x = 0 := by
        rcases eq_or_ne w [] with rfl | hw
        · rfl
        · rw [outerChartWord_const 0 hw]
      change |outerChartWord flatDir w _ x| ≤ _
      rw [h₁, h₀, abs_zero]
      exact hB
  refine ⟨fun x ↦ flatNearSlow x * T x + flatNearSlow x * (discCut s₀ r x * R x),
    (hnear.mul hTf).add hhf, ?_, fun x hx hxr ↦ ?_⟩
  · refine ((hN.mul hnear hTf hTs).add (hnear.mul hTf) hhf hsmall).mono (le_of_eq ?_)
    ring
  · -- Both cutoffs are one near the center.
    have hsq : planarNormSq (x.1 - s₀) ≤ (7 / 8 * (1 / 32)) ^ 2 :=
      hxr.trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hr₁ (by norm_num)) 2)
    have h₁ : |x.1.1 - s₀.1| ≤ 7 / 8 * (1 / 32) := abs_le_of_sq_le_sq
      ((le_add_of_nonneg_right (sq_nonneg _) : (x.1 - s₀).1 ^ 2 ≤ planarNormSq (x.1 - s₀)).trans
        hsq) (by norm_num)
    have h₂ : |x.1.2 - s₀.2| ≤ 7 / 8 * (1 / 32) := abs_le_of_sq_le_sq
      ((le_add_of_nonneg_left (sq_nonneg _) : (x.1 - s₀).2 ^ 2 ≤ planarNormSq (x.1 - s₀)).trans
        hsq) (by norm_num)
    have hone : flatNearSlow x = 1 := by
      unfold flatNearSlow
      have k₁ : |x.1.1 - 1 / 2| ≤ 1 / 16 := by
        have := abs_sub_le x.1.1 s₀.1 (1 / 2)
        linarith only [this, h₁, hs₀.1]
      have k₂ : |x.1.2 - 1 / 2| ≤ 1 / 16 := by
        have := abs_sub_le x.1.2 s₀.2 (1 / 2)
        linarith only [this, h₂, hs₀.2]
      rw [flatNear_eq_one k₁, flatNear_eq_one k₂, mul_one]
    have hcone : discCut s₀ r x = 1 := by
      rw [discCut_eq r hx]
      refine Real.smoothTransition.one_of_one_le ?_
      have h₃ : planarNormSq (discScale s₀ r x).1 = (r⁻¹) ^ 2 * planarNormSq (x.1 - s₀) := by
        unfold discScale planarNormSq
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
        ring
      rw [h₃]
      have h₄ := mul_le_mul_of_nonneg_left hxr (sq_nonneg r⁻¹)
      have h₅ : (r⁻¹) ^ 2 * (7 / 8 * r) ^ 2 = 49 / 64 := by
        field_simp
        norm_num
      linarith only [h₄, h₅]
    change flatNearSlow x * T x + flatNearSlow x * (discCut s₀ r x * R x) = f x
    rw [hone, hcone, one_mul, one_mul, one_mul]
    exact add_sub_cancel (T x) (f x)

end NLW
