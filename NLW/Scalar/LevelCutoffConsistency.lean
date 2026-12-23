module

public import NLW.Scalar.LevelCutoffOperatorBounds
public import NLW.Scalar.LevelPhysicalCutoff
public import NLW.Scalar.LevelShiftConjugation

/-! # Compatibility of the midpoint cutoff slices, physical tests, and Fourier pairs -/

public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff FourierTransform

namespace NLW

local notation "ST" => ℝ × Space

/-- On a real spatial test slice, the difference of the activated slice operators
is the complexification of the physical cutoff difference. Cutoff zero is the
identity, and cutoff `i + 1` uses `A i`, `lo i`, and `hi i`. -/
theorem physicalLevelCutoffDifference_ofReal_eq_activatedSlice_sub
    (d : ℝ) (H : ℝ → ℝ) (g : Fin 3 → Fin 3 → ST → ℝ) (lo hi A : ℕ → ℝ)
    (j : ℕ) (w : ST → ℝ) (a : ℝ) :
    (fun x ↦ (physicalLevelCutoffDifference d H g lo hi A j w (a, x) : ℂ)) =
      levelMidpointActivatedSlice d H g A lo hi a (fun x ↦ (w (a, x) : ℂ)) j -
      levelMidpointActivatedSlice d H g A lo hi a (fun x ↦ (w (a, x) : ℂ)) (j + 1) := by
  funext x
  cases j with
  | zero =>
    rw [Pi.sub_apply, levelMidpointActivatedSlice_succ_ofReal]
    exact Complex.ofReal_sub _ _
  | succ i =>
    rw [Pi.sub_apply, levelMidpointActivatedSlice_succ_ofReal,
      levelMidpointActivatedSlice_succ_ofReal]
    exact Complex.ofReal_sub _ _

private theorem weightedLevelTestFourier_sub_smooth {f v : ST → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) (z : ST) :
    weightedLevelTestFourier (f - v) z =
      weightedLevelTestFourier f z - weightedLevelTestFourier v z := by
  simp only [weightedLevelTestFourier, Real.fourier_eq, Pi.sub_apply, Complex.ofReal_sub, smul_sub]
  exact integral_sub
    ((Real.fourierIntegral_convergent_iff z.2).2 (physical_level_slice_integrable hf hfc z.1))
    ((Real.fourierIntegral_convergent_iff z.2).2 (physical_level_slice_integrable hv hvc z.1))

/-- Both Fourier coordinates of a difference of smooth compact tests are
the differences of the corresponding coordinates. -/
theorem physicalLevelCutoffPair_sub (H : ℝ → ℝ) {f v : ST → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) (z : ST) :
    physicalLevelCutoffPair H (f - v) z =
      physicalLevelCutoffPair H f z - physicalLevelCutoffPair H v z := by
  obtain ⟨hdf, hdfs⟩ := physicalLevelTimeDerivative_test hf
  obtain ⟨hdv, hdvs⟩ := physicalLevelTimeDerivative_test hv
  have hdfc := hfc.of_isClosed_subset (isClosed_tsupport _) hdfs
  have hdvc := hvc.of_isClosed_subset (isClosed_tsupport _) hdvs
  have hsub : physicalLevelTimeDerivative (f - v) =
      physicalLevelTimeDerivative f - physicalLevelTimeDerivative v := by
    funext y
    exact congrArg (fun L : ST →L[ℝ] ℝ ↦ L (1, 0))
      (fderiv_sub (hf.differentiable (by simp) y) (hv.differentiable (by simp) y))
  simp only [physicalLevelCutoffPair, hsub, weightedLevelTestFourier_sub_smooth hf hfc hv hvc,
    weightedLevelTestFourier_sub_smooth hdf hdfc hdv hdvc, smul_sub, ← WithLp.toLp_sub,
    Prod.mk_sub_mk]

/-- The physical cutoff difference encodes exactly the difference of the
scheduled Fourier pairs, including the velocity of both activated cutoffs. -/
theorem physicalLevelCutoffPair_cutoffDifference
    {d R c : ℝ} {x₀ : Space} {T : Set ℝ} {H : ℝ → ℝ}
    {g : Fin 3 → Fin 3 → ST → ℝ} {lo hi A : ℕ → ℝ} {w : ST → ℝ}
    (hd : 0 < d) (hT : IsCompact T) (hH : ContDiff ℝ ∞ H) (hHp : ∀ a, 0 < H a)
    (hg : ∀ i k, ContDiff ℝ ∞ (g i k)) (hc : 0 < c)
    (hEll : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, g i k z * ξ i * ξ k)
    (hlo : ∀ i, 0 ≤ lo i) (hhi : ∀ i, lo i < hi i)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hws : tsupport w ⊆ T ×ˢ Metric.closedBall x₀ R) (j : ℕ) (z : ST) :
    let q := physicalLevelTestPairs H A (levelPhysicalCutoffKernels d H g lo hi) w
    physicalLevelCutoffPair H (physicalLevelCutoffDifference d H g lo hi A j w) z =
      q j z.1 z.2 - q (j + 1) z.1 z.2 := by
  let v : ℕ → ST → ℝ
    | 0 => w
    | i + 1 => physicalLevelLocalizedTest (A i)
        (levelPhysicalCutoffKernels d H g lo hi i) w
  have hv (i : ℕ) : ContDiff ℝ ∞ (v i) ∧ HasCompactSupport (v i) := by
    cases i with
    | zero => exact ⟨hw, hwc⟩
    | succ i =>
      obtain ⟨hs, hsub⟩ := physicalLevelLocalizedTest_test (A := A i) hd.le hT.isClosed
        (contDiff_levelMidpointLowKernel (r := d) hH hHp hg hc hEll (hlo i) (hhi i))
        (levelMidpointLowKernel_eq_zero_of_lt_dist hd H g (lo i) (hi i)) hw hwc hws
      exact ⟨hs, IsCompact.of_isClosed_subset
        ((hT.inter_right isClosed_Ici).prod (isCompact_closedBall x₀ (R + d)))
        (isClosed_tsupport _) hsub⟩
  have hq (i : ℕ) :
      physicalLevelTestPairs H A (levelPhysicalCutoffKernels d H g lo hi) w i z.1 z.2 =
        physicalLevelCutoffPair H (v i) z := by
    cases i <;> rfl
  dsimp only
  rw [hq, hq]
  exact physicalLevelCutoffPair_sub H (hv j).1 (hv j).2 (hv (j + 1)).1 (hv (j + 1)).2 z

private theorem weightedLevelTestFourier_weightedTest_apply (F : ℝ → ℝ)
    (v : ST → ℝ) (z : ST) :
    weightedLevelTestFourier (physicalLevelWeightedTest F v) z =
      Real.exp (-F z.1) • weightedLevelTestFourier v z := by
  simp only [weightedLevelTestFourier, physicalLevelWeightedTest, Real.fourier_eq,
    Complex.ofReal_mul, ← Complex.real_smul, smul_comm _ (Real.exp (-F z.1)), integral_smul]

/-- Weighting the encoded pair weights the original velocity. Its second
coordinate is the Fourier transform of the weighted time derivative of the test. -/
theorem smul_physicalLevelCutoffPair (H F : ℝ → ℝ) (v : ST → ℝ) (z : ST) :
    Real.exp (-F z.1) • physicalLevelCutoffPair H v z =
      WithLp.toLp 2
        (japaneseBracket z.2 • weightedLevelTestFourier (physicalLevelWeightedTest F v) z,
          min 1 (H z.1 * japaneseBracket z.2) • weightedLevelTestFourier
            (physicalLevelWeightedTest F (physicalLevelTimeDerivative v)) z) := by
  rw [physicalLevelCutoffPair, ← WithLp.toLp_smul]
  simp only [weightedLevelTestFourier_weightedTest_apply, Prod.smul_mk,
    smul_comm (Real.exp (-F z.1))]

/-- The conjugation identity and estimate on the very same cutoff difference
whose weighted Fourier coordinates are used in the scheduled test encoding. -/
theorem physicalLevelCutoffDifference_conjugation_testPairs
    {d R c γ ν : ℝ} {x₀ : Space} {T : Set ℝ} {H : ℝ → ℝ}
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {V : ST → ℝ}
    {lo hi A t : ℕ → ℝ} {w : ST → ℝ}
    (hd : 0 < d) (hT : IsCompact T) (hH : ContDiff ℝ ∞ H) (hHp : ∀ a, 0 < H a)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i k, ContDiff ℝ ∞ (g i k)) (hc : 0 < c)
    (hEll : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ k, g i k z * ξ i * ξ k)
    (hlo : ∀ i, 0 ≤ lo i) (hhi : ∀ i, lo i < hi i) (hν : 0 ≤ ν)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hws : tsupport w ⊆ T ×ˢ Metric.closedBall x₀ R) (b a₀ : ℝ) (j : ℕ) :
    let F := smoothLevel γ ν A t j
    let v := physicalLevelCutoffDifference d H g lo hi A j w
    let u := physicalLevelWeightedTest F v
    let q := physicalLevelTestPairs H A (levelPhysicalCutoffKernels d H g lo hi) w
    let Q := fun z : ST ↦ Real.exp (-F z.1) • (q j z.1 z.2 - q (j + 1) z.1 z.2)
    let μ := sourceTailMeasure a₀
    physicalLevelVariableShiftOperator B g V b (deriv F) u =
      physicalLevelWeightedTest F (physicalLevelOperator B g V b v) ∧
      (∀ z : ST, Q z = WithLp.toLp 2
        (japaneseBracket z.2 • weightedLevelTestFourier u z,
          min 1 (H z.1 * japaneseBracket z.2) • weightedLevelTestFourier
            (physicalLevelWeightedTest F (physicalLevelTimeDerivative v)) z)) ∧
      lpNorm (fun z ↦ (Q z).fst) 2 μ + lpNorm (fun z ↦ (Q z).snd) 2 μ ≤
        (1 + (|γ| + j * ν)) *
          (lpNorm (fun z : ST ↦ (physicalLevelCutoffPair H u z).fst) 2 μ +
            lpNorm (fun z : ST ↦ (physicalLevelCutoffPair H u z).snd) 2 μ) := by
  intro F v u q Q μ
  have hQ (z : ST) : Q z = WithLp.toLp 2
      (japaneseBracket z.2 • weightedLevelTestFourier u z,
        min 1 (H z.1 * japaneseBracket z.2) • weightedLevelTestFourier
          (physicalLevelWeightedTest F (physicalLevelTimeDerivative v)) z) := by
    change Real.exp (-F z.1) • (q j z.1 z.2 - q (j + 1) z.1 z.2) = _
    rw [← physicalLevelCutoffPair_cutoffDifference hd hT hH hHp hg hc hEll hlo hhi hw hwc hws j z]
    exact smul_physicalLevelCutoffPair H F v z
  obtain ⟨hop, hnorm⟩ := physicalLevelCutoffDifference_conjugation (γ := γ) (ν := ν)
    (A := A) (t := t) (V := V) hd hT hH hHp hB hg hc hEll hlo hhi hν hw hwc hws b a₀ j
  refine ⟨hop, hQ, ?_⟩
  simp_rw [hQ]
  exact hnorm

end NLW
