module

public import NLW.Acoustic.OuterChartRefFlat
public import NLW.Acoustic.OuterChartRefFlatHeight
public import NLW.Acoustic.OuterExactSlowReference
import all NLW.Acoustic.OuterChartRefGraphWords
import all NLW.Acoustic.OuterChartRefFlat
import all NLW.Acoustic.OuterChartRefCap
import all NLW.Acoustic.OuterSlowRetract
import all NLW.Acoustic.OuterSlowFlatJet
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.FinitePhysicalTensorSolution
import NLW.Acoustic.OuterDampingPrefix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The flat part of the background of a height

Section 4.5 and Section 6.3. The flat part of the background of a height in a cap contains the
height itself, the frame and the direction. Its weighted words are bounded by those of the height.
This is used for `OuterExactFlatGraph` in `exists_outerExactFlatGraph_of_flatHeight`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Angles" => ℝ × ℝ
local notation "Bg" => FiniteAcousticBackground
local notation "MixedLetter" => AcousticMixedLetter
local notation "ω" => mixedWordWeight

/-- The words of the flat part of the background of a height, with weights: the height itself, the
frame and the direction. -/
theorem exists_outerChartRef_flatWord_le {pole : UnitSphere} {ρ : Space → UnitSphere}
    (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space))) {r : ℝ}
    (hcap : ∀ y, (ρ y : Space) ∈ acousticSphericalCap pole r) (Ω : Angles) (M : ℕ) :
    ∃ K ≥ (1 : ℝ), ∀ {ε J lam B : ℝ} {h : Phys → ℝ}, ε ≠ 0 → 1 ≤ J → 0 < lam → lam ≤ 1 → 1 ≤ B →
      ContDiff ℝ ∞ h → (∀ x, fderiv ℝ h x (1, (0, 0), 0) ≠ 0) → ∀ (t : ℝ) (θ : Angles) (y : UnitSphere),
      OuterChartRefTame J lam lam 1 M B h (t, (θ, (ρ (y : Space) : Space))) →
      ∀ w, w.length ≤ M → ω lam lam w * ‖outerSlowFlatWord
        (outerExactCapWord .outgoing ε J Ω h (fun _ ↦ 0) pole ρ (t, (θ, (y : Space)))) w‖ ≤ K * B := by
  obtain ⟨C, hC₁, hC⟩ := exists_outerSlowWord_retract hρ M
  have ha (p : Fin 2 × Fin 3) : ContDiff ℝ ∞ (fun y ↦ outerChartRefAngle pole p.1.succ.succ p.2 (ρ y : Space)) :=
    ((contDiff_rotation p.2).comp hρ).inner ℝ (contDiff_direction hρ hcap p.1.succ.succ)
  have hy (i : Fin 3) : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space) i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hρ
  choose Ka hKa hKa' using fun p ↦ exists_coeff_bound (ha p) M
  choose Ky hKy hKy' using fun i ↦ exists_coeff_bound (hy i) M
  have hS₁ : 0 ≤ ∑ p, Ka p := Finset.sum_nonneg fun p _ ↦ hKa p
  have hS₂ : 0 ≤ ∑ p, Ky p := Finset.sum_nonneg fun p _ ↦ hKy p
  have hC₀ := zero_le_one.trans hC₁
  refine ⟨1 + C + ∑ p, Ka p + ∑ p, Ky p, by linarith only [hC₀, hS₁, hS₂], ?_⟩
  set K := 1 + C + ∑ p, Ka p + ∑ p, Ky p with hK
  intro ε J lam B h hε hJ hl hl₁ hB hh hrate t θ y H w hw
  set q : ℝ × E := (t, (θ, (y : Space))) with hq
  let F := outerExactCapBackground .outgoing ε J Ω h (fun _ ↦ 0) pole ρ
  let b := outerExactCapWord .outgoing ε J Ω h (fun _ ↦ 0) pole ρ q
  have hF : ContDiff ℝ ∞ F := contDiff_outerExactCapBackground hε hh contDiff_const hrate hρ hcap
  have hω : 0 < ω lam lam w := mixedWordWeight_pos hl hl w
  have hω₁ : ω lam lam w ≤ 1 := mixedWordWeight_le_one hl hl hl₁ hl₁ w
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hK₁ : 1 ≤ K := by linarith only [hK, hC₀, hS₁, hS₂]
  have hKB : K ≤ K * B := le_mul_of_one_le_right (zero_le_one.trans hK₁) hB
  set U := K * B / ω lam lam w with hU
  have hU₀ : 0 ≤ U := div_nonneg (mul_nonneg (zero_le_one.trans hK₁) hB₀) hω.le
  have hbase {x : ℝ} (hx : |x| ≤ K) : ‖x‖ ≤ U := by
    rw [hU, le_div_iff₀' hω, Real.norm_eq_abs]
    exact ((mul_le_of_le_one_left (abs_nonneg x) hω₁).trans hx).trans hKB
  have key (T : Bg →L[ℝ] ℝ) {f : ℝ × E → ℝ} (hT : ∀ z, T (F z) = f z) : T (b w) = dampingAmbientWord J f w q := by
    have h₂ := congrFun (outerExactWord_clm (J := J) T hF w) q
    rw [show (fun z ↦ T (F z)) = f from funext hT] at h₂
    exact h₂.symm
  let π₁ := ContinuousLinearMap.fst ℝ (((ℝ × ℝ) × ((Fin 4 → ℝ) × (Fin 2 → Fin 3 → ℝ))) ×
    (((Fin 4 → ℝ) × ℝ) × ((Fin 4 → Fin 4 → Fin 5 → ℝ) × Space))) ((AcousticOuterFirstJet × AcousticOuterSecondJet) × ℝ)
  let π₂ := (ContinuousLinearMap.fst ℝ ((ℝ × ℝ) × ((Fin 4 → ℝ) × (Fin 2 → Fin 3 → ℝ)))
    (((Fin 4 → ℝ) × ℝ) × ((Fin 4 → Fin 4 → Fin 5 → ℝ) × Space))).comp π₁
  let π₃ := (ContinuousLinearMap.snd ℝ ((ℝ × ℝ) × ((Fin 4 → ℝ) × (Fin 2 → Fin 3 → ℝ)))
    (((Fin 4 → ℝ) × ℝ) × ((Fin 4 → Fin 4 → Fin 5 → ℝ) × Space))).comp π₁
  let Th : Bg →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp ((ContinuousLinearMap.fst ℝ _ _).comp π₂)
  let TX (i : Fin 2) (j : Fin 3) : Bg →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).comp
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Fin 3 → ℝ) i).comp
        ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp π₂)))
  let Ty (i : Fin 3) : Bg →L[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) i).comp
    ((ContinuousLinearMap.snd ℝ _ _).comp ((ContinuousLinearMap.snd ℝ _ _).comp π₃))
  let TP : Bg →L[ℝ] ((AcousticOuterFirstJet × AcousticOuterSecondJet) × ℝ) := ContinuousLinearMap.snd ℝ _ _
  have h₁ : ‖Th (b w)‖ ≤ U := by
    rw [key Th (f := fun z ↦ h (outerSlowRetract ρ z)) fun z ↦ rfl, hU, le_div_iff₀' hω, Real.norm_eq_abs]
    refine (hC hJ hl hl₁ hl hl₁ hh t θ y (fun w hw ↦ H.all le_rfl w hw) w hw).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith only [hK, hS₁, hS₂]) hB₀
  have h₂ (i : Fin 2) (j : Fin 3) : ‖TX i j (b w)‖ ≤ U := by
    rw [key (TX i j) (f := fun z ↦ outerChartRefAngle pole i.succ.succ j (ρ z.2.2 : Space)) fun z ↦ rfl]
    refine hbase ((hKa' (i, j) hJ t θ y w hw).trans ?_)
    have := Finset.single_le_sum (fun p _ ↦ hKa p) (Finset.mem_univ (i, j))
    linarith only [this, hK, hS₂, hC₀]
  have h₃ : ‖((ContinuousLinearMap.snd ℝ (Fin 4 → Fin 4 → Fin 5 → ℝ) Space).comp
      ((ContinuousLinearMap.snd ℝ ((Fin 4 → ℝ) × ℝ) _).comp π₃)) (b w)‖ ≤ U := by
    set v := ((ContinuousLinearMap.snd ℝ (Fin 4 → Fin 4 → Fin 5 → ℝ) Space).comp
      ((ContinuousLinearMap.snd ℝ ((Fin 4 → ℝ) × ℝ) _).comp π₃)) (b w) with hv
    have hi (i : Fin 3) : |v i| ≤ Ky i := by
      have h₄ : v i = _ := key (Ty i) (f := fun z ↦ (ρ z.2.2 : Space) i) fun z ↦ rfl
      rw [h₄]
      exact hKy' i hJ t θ y w hw
    have h₄ : ‖v‖ ≤ ∑ i, |v i| := by
      have h₅ : v = ∑ i, v i • EuclideanSpace.basisFun (Fin 3) ℝ i := by
        have h₆ := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v
        exact h₆.symm
      calc ‖v‖ = ‖∑ i, v i • EuclideanSpace.basisFun (Fin 3) ℝ i‖ := congrArg _ h₅
        _ ≤ ∑ i, ‖v i • EuclideanSpace.basisFun (Fin 3) ℝ i‖ := norm_sum_le _ _
        _ = ∑ i, |v i| := Finset.sum_congr rfl fun i _ ↦ by
          rw [norm_smul, OrthonormalBasis.norm_eq_one, mul_one, Real.norm_eq_abs]
    have h₅ : ‖v‖ ≤ K := (h₄.trans (Finset.sum_le_sum fun i _ ↦ hi i)).trans (by linarith only [hK, hS₁, hC₀])
    rw [hU, le_div_iff₀' hω]
    exact ((mul_le_of_le_one_left (norm_nonneg v) hω₁).trans h₅).trans hKB
  have h₄ : ‖TP (b w)‖ ≤ U := by
    have h₅ : TP (b w) = if w = [] then (0, 1) else 0 := by
      have h₆ := congrFun (outerExactWord_clm (J := J) TP hF w) q
      have h₇ : (fun z ↦ TP (F z)) = fun _ ↦ ((0, 1) : (AcousticOuterFirstJet × AcousticOuterSecondJet) × ℝ) := by
        funext z
        have e₁ : ∀ x : Phys, acousticPhysicalProfileDifferential ε J Ω (fun _ : Phys ↦ (0 : ℝ)) x = 0 := fun x ↦ by
          simp [acousticPhysicalProfileDifferential]
        have e₂ : ∀ x : Phys, acousticPhysicalProfileHessian ε J Ω (fun _ : Phys ↦ (0 : ℝ)) x = 0 := fun x ↦ by
          simp only [acousticPhysicalProfileHessian, fderiv_fun_const]
          refine ContinuousLinearMap.ext fun u ↦ ContinuousLinearMap.ext fun v ↦ ?_
          change (0 : ℝ) - (_ * (0 : ℝ)) * _ = 0
          ring
        change ((acousticCapComparisonFirst pole (ρ z.2.2) (acousticPhysicalProfileDifferential ε J Ω _ _),
          acousticCapComparisonSecond pole (ρ z.2.2) (acousticPhysicalProfileHessian ε J Ω _ _)), (1 : ℝ)) = _
        rw [e₁, e₂]
        refine Prod.ext (Prod.ext ?_ ?_) rfl
        · simp [acousticCapComparisonFirst]
        · ext k
          fin_cases k <;> simp [acousticCapComparisonSecond, acousticComparisonSecondEntries]
      rw [h₇] at h₆
      exact h₆.symm.trans (word_const J _ w q)
    rw [h₅, hU, le_div_iff₀' hω]
    refine le_trans ?_ hKB
    refine (mul_le_of_le_one_left (norm_nonneg _) hω₁).trans (le_trans ?_ hK₁)
    split_ifs
    · simp [Prod.norm_def]
    · simp
  have hzero {V : Type} [NormedAddCommGroup V] : ‖(0 : V)‖ ≤ U := by
    rw [norm_zero]
    exact hU₀
  have hone : ‖(if w = [] then outerSlowFlatConst else 0 : Bg).1.1.1.1‖ ≤ U := by
    refine hbase (le_trans ?_ hK₁)
    split_ifs <;> simp [outerSlowFlatConst]
  rw [← le_div_iff₀' hω]
  have hD : outerSlowFlatWord b w = ((((if w = [] then 1 else 0, Th (b w)), (0, (b w).1.1.2.2)),
      ((0, 0), (0, (b w).1.2.2.2))), TP (b w)) := by
    by_cases h₀ : w = []
    · simp only [outerSlowFlatWord, outerSlowFlatPart, outerSlowFlatConst, ite_eq_left h₀]
      ext <;> simp <;> rfl
    · simp only [outerSlowFlatWord, outerSlowFlatPart, ite_eq_right h₀]
      ext <;> simp <;> rfl
  change ‖outerSlowFlatWord b w‖ ≤ U
  rw [hD]
  refine norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨norm_prod_le_iff.mpr ⟨?_, h₁⟩,
    norm_prod_le_iff.mpr ⟨hzero, ?_⟩⟩, norm_prod_le_iff.mpr ⟨hzero, norm_prod_le_iff.mpr ⟨hzero, h₃⟩⟩⟩, h₄⟩
  · refine hbase (le_trans ?_ hK₁)
    split_ifs <;> simp
  · exact (pi_norm_le_iff_of_nonneg hU₀).mpr fun i ↦ (pi_norm_le_iff_of_nonneg hU₀).mpr fun j ↦ h₂ i j

end NLW
