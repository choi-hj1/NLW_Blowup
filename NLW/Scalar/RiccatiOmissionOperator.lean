module

public import NLW.Scalar.RiccatiCutoff
public import NLW.Scalar.RiccatiSlab
public import NLW.Scalar.WienerConvolutionCLM
import NLW.Scalar.WienerTail
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # The Riccati omission operator (Section 8.8, Lemma 8.12)

In weighted Wiener coordinates, the omission operator takes values in unweighted
ℓ¹. Locally in scale it is the difference of a fixed decoder and a smooth finite
sum of coordinate operators. The Wiener tail bound then gives exponential decay
of every logarithmic scale derivative in operator norm.
-/

public section

open Filter Function Set
open scoped ContDiff ENNReal Topology

namespace NLW

private abbrev Coefficients := lp (fun _ : ℤ => ℂ) 1

private theorem lp_one_pos : 0 < (1 : ℝ≥0∞).toReal := by
  simp only [ENNReal.toReal_one, zero_lt_one]

private theorem norm_coefficients_eq_tsum (x : Coefficients) :
    ‖x‖ = ∑' j, ‖x j‖ := by
  simpa only [ENNReal.toReal_one, div_one, Real.rpow_one] using lp.norm_eq_tsum_rpow lp_one_pos x

private noncomputable def decodeLinear (a : ℝ) (ha : 0 ≤ a) :
    Coefficients →ₗ[ℝ] Coefficients where
  toFun x := ⟨wienerDecode a x, Memℓp.of_summable lp_one_pos (by
    simpa only [ENNReal.toReal_one, Real.rpow_one] using
      (wienerSummable_decode a x).summable_norm ha)⟩
  map_add' x y := lp.ext (wienerDecode_add a x y)
  map_smul' c x := lp.ext (wienerDecode_smul a c x)

/-- Decoding at a nonnegative rate is a continuous real linear map into unweighted ℓ¹. -/
noncomputable def wienerDecodeCLM (a : ℝ) (ha : 0 ≤ a) :
    lp (fun _ : ℤ => ℂ) 1 →L[ℝ] lp (fun _ : ℤ => ℂ) 1 :=
  (decodeLinear a ha).mkContinuous 1 fun x => by
    rw [one_mul, norm_coefficients_eq_tsum, ← wienerNorm_decode a x]
    change (∑' j, ‖wienerDecode a x j‖) ≤ wienerNorm a (wienerDecode a x)
    exact ((wienerSummable_decode a x).summable_norm ha).tsum_le_tsum
      (fun j => le_mul_of_one_le_left (norm_nonneg _) (one_le_wienerWeight ha j))
      (wienerSummable_decode a x)

/-- The continuous decoder returns the ordinary unweighted coefficient at each index. -/
@[simp] theorem wienerDecodeCLM_apply (a : ℝ) (ha : 0 ≤ a)
    (x : lp (fun _ : ℤ => ℂ) 1) (j : ℤ) :
    wienerDecodeCLM a ha x j = wienerDecode a x j := by
  unfold wienerDecodeCLM decodeLinear
  rfl

private noncomputable def retainedOn (a : ℝ) (ha : 0 ≤ a) (s : Finset ℤ) (k : ℝ) :
    Coefficients →L[ℝ] Coefficients :=
  ∑ j ∈ s, riccatiCutoff ((2 * (j : ℝ)) / k) •
    (lp.singleContinuousLinearMap ℝ (fun _ : ℤ => ℂ) 1 j).comp
      ((lp.evalCLM ℝ (fun _ : ℤ => ℂ) 1 j).comp (wienerDecodeCLM a ha))

private theorem retainedOn_apply (a : ℝ) (ha : 0 ≤ a) (s : Finset ℤ) (k : ℝ)
    (x : Coefficients) (j : ℤ) :
    retainedOn a ha s k x j =
      if j ∈ s then riccatiCutoff ((2 * (j : ℝ)) / k) • wienerDecode a x j else 0 := by
  classical
  simp only [retainedOn, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply, lp.evalCLM,
    LinearMap.mkContinuous_apply, lp.evalₗ_apply, wienerDecodeCLM_apply]
  by_cases hj : j ∈ s
  · rw [ite_eq_left hj, Finset.sum_eq_single_of_mem j hj]
    · rw [lp.single_apply_self]
    · intro i _ hi
      rw [lp.single_apply_ne _ _ _ hi.symm, smul_zero]
  · rw [ite_eq_right hj]
    apply Finset.sum_eq_zero
    intro i hi
    rw [lp.single_apply_ne _ _ _ (show j ≠ i from fun h => hj (h.symm ▸ hi)), smul_zero]

private theorem cutoff_eq_zero_of_notMem {b j : ℤ} {k : ℝ} (hk : k ≠ 0)
    (hb : |k| ≤ (b : ℝ)) (hj : j ∉ Finset.Icc (-b) b) :
    riccatiCutoff ((2 * (j : ℝ)) / k) = 0 := by
  have hj' : (b : ℝ) < |(j : ℝ)| := by
    by_contra! h
    obtain ⟨hl, hu⟩ := abs_le.mp h
    exact hj (Finset.mem_Icc.mpr ⟨by exact_mod_cast hl, by exact_mod_cast hu⟩)
  apply riccatiCutoff_eq_zero
  rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    le_div_iff₀ (abs_pos.mpr hk)]
  linarith only [hb, hj', abs_nonneg k]

/-- The Riccati cutoff omission at frequencies `2j`, from weighted Wiener
coordinates to unweighted ℓ¹ coordinates. At zero scale the totalized omission
symbol vanishes on every mode. -/
noncomputable def riccatiOmissionOperator (a : ℝ) (ha : 0 ≤ a) (k : ℝ) :
    lp (fun _ : ℤ => ℂ) 1 →L[ℝ] lp (fun _ : ℤ => ℂ) 1 :=
  if k = 0 then 0 else
    wienerDecodeCLM a ha - retainedOn a ha (Finset.Icc (-⌈|k|⌉) ⌈|k|⌉) k

private theorem decode_sub_retainedOn_apply (a : ℝ) (ha : 0 ≤ a) {b : ℤ} {k : ℝ}
    (hk : k ≠ 0) (hb : |k| ≤ (b : ℝ)) (x : Coefficients) (j : ℤ) :
    (wienerDecodeCLM a ha - retainedOn a ha (Finset.Icc (-b) b) k) x j =
      riccatiOmission (2 * (j : ℝ)) k • wienerDecode a x j := by
  rw [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_sub, Pi.sub_apply, wienerDecodeCLM_apply,
    retainedOn_apply, riccatiOmission, sub_smul, one_smul]
  split_ifs with hj
  · rfl
  · rw [cutoff_eq_zero_of_notMem hk hb hj, zero_smul]

/-- Each output coordinate is the omission symbol times the unweighted input coefficient. -/
@[simp] theorem riccatiOmissionOperator_apply (a : ℝ) (ha : 0 ≤ a) (k : ℝ)
    (x : lp (fun _ : ℤ => ℂ) 1) (j : ℤ) :
    riccatiOmissionOperator a ha k x j =
      riccatiOmission (2 * (j : ℝ)) k • wienerDecode a x j := by
  unfold riccatiOmissionOperator
  split_ifs with hk
  · simp only [hk, riccatiOmission, div_zero, riccatiCutoff_eq_one (by norm_num : |(0 : ℝ)| ≤ 1),
      sub_self, zero_smul, FunLike.coe_zero, Pi.zero_apply]
  · exact decode_sub_retainedOn_apply a ha hk (Int.le_ceil _) x j

/-- For an encoded input, the output consists of the unweighted omitted Fourier coefficients. -/
theorem riccatiOmissionOperator_encode (a : ℝ) (ha : 0 ≤ a) (k : ℝ)
    (f : ℤ → ℂ) (hf : WienerSummable a f) (j : ℤ) :
    riccatiOmissionOperator a ha k (wienerEncode a f hf) j =
      riccatiOmission (2 * (j : ℝ)) k • f j := by
  rw [riccatiOmissionOperator_apply, wienerDecode_encode]

/-- The omission operator is smooth in operator norm at positive scales. -/
theorem contDiffOn_riccatiOmissionOperator (a : ℝ) (ha : 0 ≤ a) :
    ContDiffOn ℝ ∞ (riccatiOmissionOperator a ha) (Ioi 0) := by
  intro k hk
  let b : ℤ := ⌈k + 1⌉
  let s : Finset ℤ := Finset.Icc (-b) b
  have hsum : ContDiffOn ℝ ∞ (retainedOn a ha s) (Ioi 0) := by
    unfold retainedOn
    apply ContDiffOn.sum
    intro j _
    have harg : ContDiffOn ℝ ∞ (fun q : ℝ => (2 * (j : ℝ)) / q) (Ioi 0) :=
      contDiffOn_const.div contDiffOn_id (fun _ hq => ne_of_gt hq)
    exact (contDiff_riccatiCutoff.comp_contDiffOn harg).smul contDiffOn_const
  have heq : riccatiOmissionOperator a ha =ᶠ[𝓝 k]
      fun q => wienerDecodeCLM a ha - retainedOn a ha s q := by
    have hnear : Ioo (0 : ℝ) (k + 1) ∈ 𝓝 k := Ioo_mem_nhds hk (by linarith)
    filter_upwards [hnear] with q hq
    have hb : |q| ≤ (b : ℝ) := by
      rw [abs_of_pos hq.1]
      exact hq.2.le.trans (Int.le_ceil _)
    ext x j
    rw [riccatiOmissionOperator_apply, decode_sub_retainedOn_apply a ha hq.1.ne' hb]
  have hlocal := (contDiffOn_const (c := wienerDecodeCLM a ha)).sub hsum
  exact ((hlocal.contDiffAt (Ioi_mem_nhds hk)).congr_of_eventuallyEq heq).contDiffWithinAt

private theorem iteratedLogDeriv_comp_clm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : ℝ → E} (hf : ContDiffOn ℝ ∞ f (Ioi 0))
    (m : ℕ) {k : ℝ} (hk : 0 < k) :
    iteratedLogDeriv m (L ∘ f) k = L (iteratedLogDeriv m f k) := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    have he : iteratedLogDeriv m (L ∘ f) =ᶠ[𝓝 k] L ∘ iteratedLogDeriv m f :=
      (eventually_gt_nhds hk).mono fun _ hq => ih hq
    have hd : DifferentiableAt ℝ (iteratedLogDeriv m f) k :=
      ((contDiffOn_iteratedLogDeriv isOpen_Ioi hf m).contDiffAt (Ioi_mem_nhds hk)).differentiableAt
        (by simp)
    rw [iteratedLogDeriv_succ, iteratedLogDeriv_succ,
      (L.hasFDerivAt.comp_hasDerivAt k hd.hasDerivAt |>.congr_of_eventuallyEq he).deriv, map_smul]

/-- Logarithmic differentiation of the operator differentiates the omission symbol
and retains the same unweighted input coefficient. -/
theorem iteratedLogDeriv_riccatiOmissionOperator_apply (a : ℝ) (ha : 0 ≤ a)
    (m : ℕ) {k : ℝ} (hk : 0 < k) (x : lp (fun _ : ℤ => ℂ) 1) (j : ℤ) :
    iteratedLogDeriv m (riccatiOmissionOperator a ha) k x j =
      iteratedLogDeriv m (riccatiOmission (2 * (j : ℝ))) k • wienerDecode a x j := by
  let L := (lp.evalCLM ℝ (fun _ : ℤ => ℂ) 1 j).comp
    (ContinuousLinearMap.apply ℝ Coefficients x)
  let M := (ContinuousLinearMap.lsmul ℝ ℝ).flip (wienerDecode a x j)
  change L (iteratedLogDeriv m (riccatiOmissionOperator a ha) k) = M (iteratedLogDeriv m _ k)
  rw [← iteratedLogDeriv_comp_clm L (contDiffOn_riccatiOmissionOperator a ha) m hk,
    ← iteratedLogDeriv_comp_clm M (contDiffOn_riccatiOmission _) m hk]
  have he : L ∘ riccatiOmissionOperator a ha = M ∘ riccatiOmission (2 * (j : ℝ)) :=
    funext fun q => riccatiOmissionOperator_apply a ha q x j
  rw [he]

private theorem iteratedLogDeriv_eq_iterate_scaleDeriv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (m : ℕ) (f : ℝ → E) :
    iteratedLogDeriv m f = scaleDeriv^[m] f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    funext k
    rw [iteratedLogDeriv_succ, iterate_succ_apply', ih, scaleDeriv]

/-- Every logarithmic scale derivative is exponentially small in operator norm.
The constant depends only on the derivative order and is uniform in the weight
rate and positive scale. -/
theorem exists_norm_iteratedLogDeriv_riccatiOmissionOperator_le (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a k : ℝ} (ha : 0 < a), 0 < k →
      ‖iteratedLogDeriv m (riccatiOmissionOperator a ha.le) k‖ ≤
        C * Real.exp (-a * k / 2) := by
  obtain ⟨C, hC, htail⟩ := exists_wiener_tail_bound_riccatiOmission m
  refine ⟨C, hC, fun {a k} ha hk => ?_⟩
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC (Real.exp_pos _).le)
  intro x
  rw [norm_coefficients_eq_tsum]
  simp_rw [iteratedLogDeriv_riccatiOmissionOperator_apply a ha.le m hk,
    iteratedLogDeriv_eq_iterate_scaleDeriv, Complex.real_smul]
  simpa only [wienerNorm_decode] using (htail ha hk (wienerSummable_decode a x)).2

end NLW
