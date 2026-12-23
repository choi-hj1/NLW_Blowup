module

public import NLW.Scalar.LevelGapIntegratedSquares
import all NLW.Scalar.LevelGapIntegratedSquares
import NLW.Scalar.WeylBound

public section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform SchwartzMap Matrix Matrix.Norms.Elementwise InnerProductSpace ComplexConjugate

namespace NLW

local notation "Sc" => 𝓢(Space, ℂ)
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "PairL²" => WithLp 2 (L² × L²)
local notation "T" => Lp.fourierTransformₗᵢ Space ℂ

/-- Proof of Lemma 9.4. The adjoint cutoff commutator applied to Weyl output is square integrable
and has explicit Fourier rows for the reflected shift measure, with two powers of Fourier weight and
no upper bound on the frequency scale. -/
theorem exists_physical_gap_adjoint_after_weyl_rows
    (a : GapMatrixShiftKernel) {H : ℝ} (hH : 0 ≤ H)
    (E : Fin 2 → Fin 2 → Space → ℝ)
    (hEm : ∀ i j, Measurable (E i j)) (hE : ∀ i j z, 0 ≤ E i j z)
    (hEi : ∀ i j, Integrable (fun z ↦ E i j z * (1 + ‖z‖) ^ 2) a.measure)
    (haM : ∀ i j, Measurable (Function.uncurry fun z ξ ↦ a.amplitude z ξ i j))
    (hEa : ∀ i j z ξ, ‖a.amplitude z ξ i j‖ ≤ E i j z * (1 + H * ‖ξ‖) ^ 2)
    (q : GapMatrixShiftKernel) (Eq : Fin 2 → Fin 2 → Space → ℝ)
    (hqm : ∀ i j, Measurable (Function.uncurry fun z ξ ↦ q.amplitude z ξ i j))
    (hEqi : ∀ i j, Integrable (fun z ↦ Eq i j z * japaneseBracket z ^ (2 : ℝ)) q.measure)
    (hq : ∀ i j z ξ, ‖q.amplitude z ξ i j‖ ≤ Eq i j z)
    (f : Fin 2 → Sc) :
    (∃ v : PairL², ∀ i, (T (physicalGapRow v i) : L²) =ᵐ[volume]
      a.adjoint.action (q.action (fun j ↦ f j)) i) ∧
    ∀ i, MemLp (a.adjoint.action (q.action (fun j ↦ f j)) i) 2 volume := by
  let b := a.adjoint
  let E' (i j : Fin 2) (z : Space) := E j i (-z)
  have hE'm (i j : Fin 2) : Measurable (E' i j) := (hEm j i).comp measurable_neg
  have hE'i (i j : Fin 2) :
      Integrable (fun z ↦ E' i j z * (1 + ‖z‖) ^ 2) b.measure := by
    let G (z : Space) := E' i j z * (1 + ‖z‖) ^ (2 : ℕ)
    have hG : Measurable G :=
      (hE'm i j).mul ((measurable_const.add continuous_norm.measurable).pow_const 2)
    have hn := (integrable_map_measure (μ := a.measure) hG.aestronglyMeasurable
      (measurable_neg : Measurable (fun z : Space ↦ -z)).aemeasurable).2
    apply hn
    have he : G ∘ (fun z : Space ↦ -z) = fun z ↦ E j i z * (1 + ‖z‖) ^ 2 := by
      funext z
      simp only [Function.comp_apply, G, E', neg_neg, norm_neg]
    simpa only [he] using hEi j i
  have hbM (i j : Fin 2) : Measurable (Function.uncurry fun z ξ ↦ b.amplitude z ξ i j) :=
    Complex.continuous_conj.measurable.comp
      ((haM j i).comp (measurable_fst.neg.prodMk measurable_snd))
  have hEb (i j : Fin 2) (z ξ : Space) :
      ‖b.amplitude z ξ i j‖ ≤ E' i j z * (1 + H * ‖ξ‖) ^ 2 := by
    change ‖conj (a.amplitude (-z) ξ j i)‖ ≤ E j i (-z) * (1 + H * ‖ξ‖) ^ 2
    simpa only [Complex.norm_conj] using hEa j i (-z) ξ
  have hpow (z : Space) : (2 * japaneseBracket z) ^ (2 : ℝ) =
      4 * japaneseBracket z ^ (2 : ℝ) := by
    simp only [Real.rpow_two]
    ring
  have hbrsq (z : Space) : japaneseBracket z ^ 2 ≤ (1 + ‖z‖) ^ 2 := by
    change (√(1 + ‖z‖ ^ 2)) ^ 2 ≤ _
    rw [Real.sq_sqrt (by positivity)]
    nlinarith only [norm_nonneg z]
  have hf (j : Fin 2) : MemLp (fun x ↦ japaneseBracket x ^ (2 : ℝ) • f j x) 2 volume := by
    apply (memLp_polynomial_schwartz (f j)).mono
    · exact ((continuous_japaneseBracket_rpow 2).measurable.smul
        (f j).continuous.measurable).aestronglyMeasurable
    · refine .of_forall fun x ↦ ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (japaneseBracket_pos x).le _),
        Real.norm_of_nonneg (sq_nonneg _), Real.rpow_two]
      exact mul_le_mul_of_nonneg_right (hbrsq x) (norm_nonneg _)
  have hqw (i : Fin 2) :
      MemLp (fun x ↦ japaneseBracket x ^ (2 : ℝ) • q.action (fun j ↦ f j) i x) 2 volume := by
    have hentry (j : Fin 2) :
        MemLp (fun x ↦ japaneseBracket x ^ (2 : ℝ) •
          weylFourierOp q.measure (fun z ξ ↦ q.amplitude z ξ i j) (f j) x) 2 volume := by
      obtain ⟨_, hh, _⟩ := memLp_weylShiftIntegral 2 0 (hqm i j)
        (.of_forall fun z ξ ↦ by simpa only [Real.rpow_zero, mul_one] using hq i j z ξ)
        (by
          simp only [sub_zero, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num), abs_zero, add_zero, hpow]
          convert (hEqi i j).const_mul (4 : ℝ) using 1
          ext z
          ring) (hf j)
      simpa only [sub_zero, weylShiftIntegral, weylFourierOp] using hh
    convert (hentry 0).add (hentry 1) using 1
    funext x
    simp only [GapMatrixShiftKernel.action, Fin.sum_univ_two, Pi.add_apply, smul_add]
  let D (i j : Fin 2) (z : Space) := (2 * (1 + H)) ^ 2 * E' i j z
  have hlin (ξ : Space) : 1 + H * ‖ξ‖ ≤ 2 * (1 + H) * japaneseBracket ξ := by
    have h₁ : 1 ≤ japaneseBracket ξ := by
      change 1 ≤ √(1 + ‖ξ‖ ^ 2)
      calc
        (1 : ℝ) = √1 := Real.sqrt_one.symm
        _ ≤ _ := Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ‖ξ‖))
    have hnorm : ‖ξ‖ ≤ japaneseBracket ξ := by
      change ‖ξ‖ ≤ √(1 + ‖ξ‖ ^ 2)
      calc
        ‖ξ‖ = √(‖ξ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg ξ)).symm
        _ ≤ _ := Real.sqrt_le_sqrt (by linarith)
    calc
      1 + H * ‖ξ‖ ≤ japaneseBracket ξ + H * japaneseBracket ξ :=
        add_le_add h₁ (mul_le_mul_of_nonneg_left hnorm hH)
      _ = (1 + H) * japaneseBracket ξ := by ring
      _ ≤ 2 * (1 + H) * japaneseBracket ξ :=
        mul_le_mul_of_nonneg_right (by linarith) (japaneseBracket_pos ξ).le
  have hb (i j : Fin 2) (z ξ : Space) :
      ‖b.amplitude z ξ i j‖ ≤ D i j z * japaneseBracket ξ ^ (2 : ℝ) := by
    have hleft : 0 ≤ 1 + H * ‖ξ‖ := by positivity
    have hsquare : (1 + H * ‖ξ‖) ^ 2 ≤ (2 * (1 + H) * japaneseBracket ξ) ^ 2 := by
      simpa only [pow_two] using mul_le_mul (hlin ξ) (hlin ξ) hleft (hleft.trans (hlin ξ))
    calc
      ‖b.amplitude z ξ i j‖ ≤ E' i j z * (1 + H * ‖ξ‖) ^ 2 := hEb i j z ξ
      _ ≤ E' i j z * (2 * (1 + H) * japaneseBracket ξ) ^ 2 :=
        mul_le_mul_of_nonneg_left hsquare (hE j i (-z))
      _ = D i j z * japaneseBracket ξ ^ (2 : ℝ) := by
        rw [Real.rpow_two]
        dsimp only [D]
        ring
  have hbI (i j : Fin 2) :
      Integrable (fun z ↦ D i j z * (2 * japaneseBracket z) ^ (2 : ℝ)) b.measure := by
    simp only [hpow]
    apply ((hE'i i j).const_mul (4 * (2 * (1 + H)) ^ 2)).mono
    · exact ((measurable_const.mul (hE'm i j)).mul
        (measurable_const.mul (continuous_japaneseBracket_rpow 2).measurable)).aestronglyMeasurable
    · refine .of_forall fun z ↦ ?_
      change ‖D i j z * (4 * japaneseBracket z ^ (2 : ℝ))‖ ≤
        ‖(4 * (2 * (1 + H)) ^ 2) * (E' i j z * (1 + ‖z‖) ^ 2)‖
      have hEz : 0 ≤ E' i j z := hE j i (-z)
      rw [Real.rpow_two]
      dsimp only [D]
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      calc
        (2 * (1 + H)) ^ 2 * E' i j z * (4 * japaneseBracket z ^ 2) =
            (4 * (2 * (1 + H)) ^ 2 * E' i j z) * japaneseBracket z ^ 2 := by ring
        _ ≤ (4 * (2 * (1 + H)) ^ 2 * E' i j z) * (1 + ‖z‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (hbrsq z) (by positivity)
        _ = (4 * (2 * (1 + H)) ^ 2) * (E' i j z * (1 + ‖z‖) ^ 2) := by ring
  have hbv (i : Fin 2) : MemLp (b.action (q.action (fun j ↦ f j)) i) 2 volume := by
    have hentry (j : Fin 2) :
        MemLp (weylFourierOp b.measure (fun z ξ ↦ b.amplitude z ξ i j)
          (q.action (fun j ↦ f j) j)) 2 volume := by
      obtain ⟨_, hh, _⟩ := memLp_weylShiftIntegral 2 2 (hbM i j) (.of_forall (hb i j))
        (by
          simpa only [sub_self, abs_zero, zero_add, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
            using hbI i j) (hqw j)
      change MemLp (fun x ↦ japaneseBracket x ^ ((2 : ℝ) - 2) •
        weylFourierOp b.measure (fun z ξ ↦ b.amplitude z ξ i j)
          (q.action (fun j ↦ f j) j) x) 2 volume at hh
      simpa only [sub_self, Real.rpow_zero, one_smul] using hh
    convert (hentry 0).add (hentry 1) using 1
    funext x
    change (∑ j, weylFourierOp b.measure (fun z ξ ↦ b.amplitude z ξ i j)
      (q.action (fun j ↦ f j) j) x) = _
    rw [Fin.sum_univ_two, Pi.add_apply]
  let v : PairL² := WithLp.toLp 2 ((T).symm ((hbv 0).toLp _), (T).symm ((hbv 1).toLp _))
  refine ⟨⟨v, fun i ↦ ?_⟩, hbv⟩
  have hrow : physicalGapRow v i = (T).symm ((hbv i).toLp _) := by fin_cases i <;> rfl
  rw [hrow, LinearIsometryEquiv.apply_symm_apply]
  exact (hbv i).coeFn_toLp

end NLW
