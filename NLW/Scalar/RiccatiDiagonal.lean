module

public import NLW.Scalar.RiccatiCutoff
public import NLW.Scalar.RiccatiSlab
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.Mul
import NLW.Scalar.RiccatiMap
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The diagonal Riccati multiplier (Section 8.8, Lemma 8.12)

A fixed finite set of coordinates suffices on each bounded interval of positive scales.
The operator norm and its logarithmic derivative bounds follow from the coordinate
symbols and the sum defining the ℓ¹ norm.
-/

public section

open Filter Set Function
open scoped ContDiff Topology

namespace NLW

/-- The scalar by which the diagonal Riccati operator multiplies mode `j`. -/
@[expose] noncomputable def riccatiDiagonalSymbol (j : ℤ) (k : ℝ) : ℂ :=
  riccatiMultiplier (2 * (j : ℝ)) k * (Complex.I / (2 * (k : ℂ)))

private abbrev Coefficients := lp (fun _ : ℤ => ℂ) 1

private noncomputable def coordinateMultiplier (j : ℤ) (c : ℂ) :
    Coefficients →L[ℝ] Coefficients :=
  (lp.singleContinuousLinearMap ℝ (fun _ : ℤ => ℂ) 1 j).comp
    ((ContinuousLinearMap.mul ℝ ℂ c).comp (lp.evalCLM ℝ (fun _ : ℤ => ℂ) 1 j))

private noncomputable def diagonalOn (s : Finset ℤ) (k : ℝ) :
    Coefficients →L[ℝ] Coefficients :=
  ∑ j ∈ s, coordinateMultiplier j (riccatiDiagonalSymbol j k)

private theorem diagonalOn_apply (s : Finset ℤ) (k : ℝ) (u : Coefficients) (j : ℤ) :
    diagonalOn s k u j = if j ∈ s then riccatiDiagonalSymbol j k * u j else 0 := by
  classical
  simp only [diagonalOn, FunLike.coe_sum, Finset.sum_apply,
    coordinateMultiplier, ContinuousLinearMap.comp_apply, ContinuousLinearMap.mul_apply',
    lp.singleContinuousLinearMap_apply, lp.evalCLM, LinearMap.mkContinuous_apply, lp.evalₗ_apply]
  by_cases hj : j ∈ s
  · rw [ite_eq_left hj, Finset.sum_eq_single_of_mem j hj]
    · exact lp.single_apply_self _ _ _
    · exact fun i _ hi => lp.single_apply_ne _ _ _ hi.symm
  · rw [ite_eq_right hj]
    exact Finset.sum_eq_zero fun i hi => lp.single_apply_ne _ _ _ (fun h => hj (h.symm ▸ hi))

private theorem symbol_eq_zero_of_notMem {b : ℤ} {j : ℤ} {k : ℝ}
    (hk : |k| ≤ (b : ℝ)) (hj : j ∉ Finset.Icc (-b) b) :
    riccatiDiagonalSymbol j k = 0 := by
  by_cases hzero : k = 0
  · simp [hzero, riccatiDiagonalSymbol]
  have hj' : (b : ℝ) < |(j : ℝ)| := by
    by_contra! h
    have h' := abs_le.mp h
    exact hj (Finset.mem_Icc.mpr ⟨by exact_mod_cast h'.1, by exact_mod_cast h'.2⟩)
  have hcut : (3 / 2 : ℝ) ≤ |(2 * (j : ℝ)) / k| := by
    rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      le_div_iff₀ (abs_pos.mpr hzero)]
    linarith only [hk, hj', abs_nonneg k]
  simp only [riccatiDiagonalSymbol, riccatiMultiplier, riccatiCutoff_eq_zero hcut,
    Complex.ofReal_zero, zero_div, zero_mul]

/-- The real-linear diagonal Riccati operator on absolutely summable Fourier coefficients. -/
noncomputable def riccatiDiagonal (k : ℝ) :
    lp (fun _ : ℤ => ℂ) 1 →L[ℝ] lp (fun _ : ℤ => ℂ) 1 :=
  diagonalOn (Finset.Icc (-⌈|k|⌉) ⌈|k|⌉) k

/-- The diagonal operator acts on each coordinate by the corresponding symbol. -/
@[simp] theorem riccatiDiagonal_apply (k : ℝ) (u : lp (fun _ : ℤ => ℂ) 1) (j : ℤ) :
    riccatiDiagonal k u j = riccatiDiagonalSymbol j k * u j := by
  rw [riccatiDiagonal, diagonalOn_apply]
  split_ifs with hj
  · rfl
  · rw [symbol_eq_zero_of_notMem (Int.le_ceil _) hj, zero_mul]

/-- Any integer radius bounding the absolute scale gives a finite coordinate sum
for the diagonal operator. The same radius works throughout a bounded scale interval. -/
theorem riccatiDiagonal_eq_sum {k : ℝ} {b : ℤ} (hb : |k| ≤ (b : ℝ)) :
    riccatiDiagonal k = ∑ j ∈ Finset.Icc (-b) b,
      (lp.singleContinuousLinearMap ℝ (fun _ : ℤ => ℂ) 1 j).comp
        ((ContinuousLinearMap.mul ℝ ℂ (riccatiDiagonalSymbol j k)).comp
          (lp.evalCLM ℝ (fun _ : ℤ => ℂ) 1 j)) := by
  change riccatiDiagonal k = diagonalOn (Finset.Icc (-b) b) k
  ext u j
  rw [riccatiDiagonal_apply, diagonalOn_apply]
  split_ifs with hj
  · rfl
  · rw [symbol_eq_zero_of_notMem hb hj, zero_mul]

private theorem contDiffOn_diagonalSymbol (j : ℤ) :
    ContDiffOn ℝ ∞ (riccatiDiagonalSymbol j) (Ioi 0) := by
  apply (contDiffOn_riccatiMultiplier _).mul
  have hden : ContDiffOn ℝ ∞ (fun k : ℝ => 2 * (k : ℂ)) (Ioi 0) :=
    contDiffOn_const.mul Complex.ofRealCLM.contDiff.contDiffOn
  have hinv : ContDiffOn ℝ ∞ (fun k : ℝ => (2 * (k : ℂ))⁻¹) (Ioi 0) := by
    intro k hk
    have hne : (2 : ℂ) * (k : ℂ) ≠ 0 :=
      mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (ne_of_gt hk))
    exact (hden.contDiffAt (Ioi_mem_nhds hk) |>.fun_inv hne).contDiffWithinAt
  simpa only [div_eq_mul_inv] using
    (contDiffOn_const (c := Complex.I)).mul hinv

/-- On positive scales the diagonal Riccati operator is smooth in operator norm. -/
theorem contDiffOn_riccatiDiagonal : ContDiffOn ℝ ∞ riccatiDiagonal (Ioi 0) := by
  intro k hk
  let b : ℤ := ⌈k + 1⌉
  let s := Finset.Icc (-b) b
  have hsum : ContDiffOn ℝ ∞ (diagonalOn s) (Ioi 0) := by
    apply ContDiffOn.sum
    intro j _
    exact contDiffOn_const.clm_comp
      (((ContinuousLinearMap.mul ℝ ℂ).contDiff.comp_contDiffOn
        (contDiffOn_diagonalSymbol j)).clm_comp contDiffOn_const)
  have heq : riccatiDiagonal =ᶠ[𝓝 k] diagonalOn s := by
    have hnear : Ioo (0 : ℝ) (k + 1) ∈ 𝓝 k := Ioo_mem_nhds hk (by linarith)
    filter_upwards [hnear] with q hq
    have hqb : |q| ≤ (b : ℝ) := by
      rw [abs_of_pos hq.1]
      exact hq.2.le.trans (Int.le_ceil _)
    exact riccatiDiagonal_eq_sum hqb
  exact ((hsum.contDiffAt (Ioi_mem_nhds hk)).congr_of_eventuallyEq heq).contDiffWithinAt

private theorem norm_le_of_coordinate_bound (T : Coefficients →L[ℝ] Coefficients)
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ u j, ‖T u j‖ ≤ C * ‖u j‖) : ‖T‖ ≤ C := by
  apply ContinuousLinearMap.opNorm_le_bound T hC
  intro u
  have norm_eq (v : Coefficients) : ‖v‖ = ∑' j, ‖v j‖ := by
    simp [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ENNReal).toReal)]
  have hs (v : Coefficients) : Summable (fun j => ‖v j‖) := by
    simpa using v.memℓp.summable
  rw [norm_eq (T u), norm_eq u, ← (hs u).tsum_mul_left C]
  exact (hs (T u)).tsum_le_tsum (h u) ((hs u).mul_left C)

/-- The diagonal Riccati operator has norm at most `1 / k ^ 2` for positive `k`. -/
theorem norm_riccatiDiagonal_le {k : ℝ} (hk : 0 < k) :
    ‖riccatiDiagonal k‖ ≤ 1 / k ^ 2 := by
  apply norm_le_of_coordinate_bound _ (by positivity)
  intro u j
  rw [riccatiDiagonal_apply, norm_mul]
  gcongr
  have hfactor : ‖Complex.I / (2 * (k : ℂ))‖ = 1 / (2 * k) := by
    rw [norm_div, Complex.norm_I, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hk]
  rw [riccatiDiagonalSymbol, norm_mul, hfactor]
  calc
    _ ≤ (2 / k) * (1 / (2 * k)) :=
      mul_le_mul_of_nonneg_right (norm_riccatiMultiplier_le hk _) (by positivity)
    _ = 1 / k ^ 2 := by field_simp

private theorem iterated_log_eq_scale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (f : ℝ → E) : iteratedLogDeriv n f = scaleDeriv^[n] f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext k
    rw [iteratedLogDeriv_succ, iterate_succ_apply', ih, scaleDeriv]

private theorem iterated_log_eventuallyEq {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ → E} {k : ℝ}
    (n : ℕ) (h : f =ᶠ[𝓝 k] g) :
    iteratedLogDeriv n f =ᶠ[𝓝 k] iteratedLogDeriv n g := by
  induction n with
  | zero => exact h
  | succ n ih =>
    filter_upwards [ih.deriv] with q hq
    rw [iteratedLogDeriv_succ, iteratedLogDeriv_succ, hq]

private theorem differentiableAt_log {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (n : ℕ) {k : ℝ} (hk : 0 < k) :
    DifferentiableAt ℝ (iteratedLogDeriv n f) k :=
  ((contDiffOn_iteratedLogDeriv isOpen_Ioi hf n).contDiffAt (Ioi_mem_nhds hk)).differentiableAt
    (by simp)

private theorem iterated_log_clm {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E →L[ℝ] F) {f : ℝ → E} (hf : ContDiffOn ℝ ∞ f (Ioi 0))
    (n : ℕ) {k : ℝ} (hk : 0 < k) :
    iteratedLogDeriv n (L ∘ f) k = L (iteratedLogDeriv n f k) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    have he : iteratedLogDeriv n (L ∘ f) =ᶠ[𝓝 k] L ∘ iteratedLogDeriv n f :=
      (eventually_gt_nhds hk).mono fun _ hq => ih hq
    have hd := L.hasFDerivAt.comp_hasDerivAt k (differentiableAt_log hf n hk).hasDerivAt
    rw [iteratedLogDeriv_succ, iteratedLogDeriv_succ,
      (hd.congr_of_eventuallyEq he).deriv, map_smul]

/-- Every logarithmic derivative of the operator acts diagonally, with symbol given by
the same logarithmic derivative of the scalar multiplier. -/
theorem iteratedLogDeriv_riccatiDiagonal_apply (n : ℕ) {k : ℝ} (hk : 0 < k)
    (u : lp (fun _ : ℤ => ℂ) 1) (j : ℤ) :
    iteratedLogDeriv n riccatiDiagonal k u j =
      iteratedLogDeriv n (riccatiDiagonalSymbol j) k * u j := by
  let L := (lp.evalCLM ℝ (fun _ : ℤ => ℂ) 1 j).comp
    (ContinuousLinearMap.apply ℝ Coefficients u)
  let M := (ContinuousLinearMap.mul ℝ ℂ).flip (u j)
  change L (iteratedLogDeriv n riccatiDiagonal k) = M (iteratedLogDeriv n _ k)
  rw [← iterated_log_clm L contDiffOn_riccatiDiagonal n hk,
    ← iterated_log_clm M (contDiffOn_diagonalSymbol j) n hk]
  have h : L ∘ riccatiDiagonal = M ∘ riccatiDiagonalSymbol j :=
    funext fun q => riccatiDiagonal_apply q u j
  rw [h]

private theorem iterated_log_sub {f g : ℝ → ℂ}
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (hg : ContDiffOn ℝ ∞ g (Ioi 0))
    (n : ℕ) {k : ℝ} (hk : 0 < k) :
    iteratedLogDeriv n (fun q => f q - g q) k =
      iteratedLogDeriv n f k - iteratedLogDeriv n g k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    have he : iteratedLogDeriv n (fun q => f q - g q) =ᶠ[𝓝 k]
        fun q => iteratedLogDeriv n f q - iteratedLogDeriv n g q :=
      (eventually_gt_nhds hk).mono fun _ hq => ih hq
    have hd := (differentiableAt_log hf n hk).hasDerivAt.sub
      (differentiableAt_log hg n hk).hasDerivAt
    rw [iteratedLogDeriv_succ, iteratedLogDeriv_succ, iteratedLogDeriv_succ,
      (hd.congr_of_eventuallyEq he).deriv, smul_sub]

private noncomputable def weightedRiccatiJet (m : ℕ) (x k : ℝ) : ℂ :=
  k⁻¹ • iteratedLogDeriv m (riccatiMultiplier x) k

private theorem contDiffOn_weightedRiccatiJet (m : ℕ) (x : ℝ) :
    ContDiffOn ℝ ∞ (weightedRiccatiJet m x) (Ioi 0) :=
  (contDiffOn_id.inv fun _ h => ne_of_gt h).smul
    (contDiffOn_iteratedLogDeriv isOpen_Ioi (contDiffOn_riccatiMultiplier x) m)

private theorem scaleDeriv_weightedRiccatiJet (m : ℕ) (x : ℝ) {k : ℝ} (hk : 0 < k) :
    scaleDeriv (weightedRiccatiJet m x) k =
      weightedRiccatiJet (m + 1) x k - weightedRiccatiJet m x k := by
  have hd := (hasDerivAt_inv hk.ne').smul
    (differentiableAt_log (contDiffOn_riccatiMultiplier x) m hk).hasDerivAt
  change HasDerivAt (weightedRiccatiJet m x) _ k at hd
  rw [scaleDeriv, hd.deriv]
  simp only [weightedRiccatiJet, iteratedLogDeriv_succ, smul_add, smul_smul]
  have h : k * -(k ^ 2)⁻¹ = -k⁻¹ := by field_simp
  rw [h, mul_comm k k⁻¹, neg_smul, sub_eq_add_neg]

private theorem iterated_log_weightedRiccatiJet_succ (n m : ℕ) (x : ℝ) {k : ℝ}
    (hk : 0 < k) :
    iteratedLogDeriv (n + 1) (weightedRiccatiJet m x) k =
      iteratedLogDeriv n (weightedRiccatiJet (m + 1) x) k -
        iteratedLogDeriv n (weightedRiccatiJet m x) k := by
  have he : scaleDeriv (weightedRiccatiJet m x) =ᶠ[𝓝 k]
      fun q => weightedRiccatiJet (m + 1) x q - weightedRiccatiJet m x q :=
    (eventually_gt_nhds hk).mono fun _ hq => scaleDeriv_weightedRiccatiJet m x hq
  rw [iterated_log_eq_scale, iterate_succ_apply, ← iterated_log_eq_scale,
    (iterated_log_eventuallyEq n he).eq_of_nhds]
  exact iterated_log_sub (contDiffOn_weightedRiccatiJet _ _)
    (contDiffOn_weightedRiccatiJet _ _) n hk

private theorem exists_norm_weightedRiccatiJet_le (n m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x k : ℝ, 0 < k →
      ‖iteratedLogDeriv n (weightedRiccatiJet m x) k‖ ≤ C / k ^ 2 := by
  induction n generalizing m with
  | zero =>
    obtain ⟨C, hC, hb⟩ := exists_norm_iterate_scaleDeriv_riccatiMultiplier_le m
    refine ⟨C, hC, fun x k hk => ?_⟩
    rw [iteratedLogDeriv_zero, weightedRiccatiJet, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hk), iterated_log_eq_scale]
    calc
      _ ≤ k⁻¹ * (C / k) := mul_le_mul_of_nonneg_left (hb x k hk) (inv_nonneg.mpr hk.le)
      _ = C / k ^ 2 := by field_simp
  | succ n ih =>
    obtain ⟨C₁, hC₁, hb₁⟩ := ih (m + 1)
    obtain ⟨C₀, hC₀, hb₀⟩ := ih m
    refine ⟨C₁ + C₀, add_nonneg hC₁ hC₀, fun x k hk => ?_⟩
    rw [iterated_log_weightedRiccatiJet_succ n m x hk, add_div]
    exact (norm_sub_le _ _).trans (add_le_add (hb₁ x k hk) (hb₀ x k hk))

/-- Each logarithmic derivative of the scalar diagonal symbol is bounded by
`C / k ^ 2` with a constant independent of the Fourier mode and positive scale. -/
theorem exists_norm_iteratedLogDeriv_riccatiDiagonalSymbol_le (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (j : ℤ) (k : ℝ), 0 < k →
      ‖iteratedLogDeriv n (riccatiDiagonalSymbol j) k‖ ≤ C / k ^ 2 := by
  obtain ⟨C, hC, hb⟩ := exists_norm_weightedRiccatiJet_le n 0
  let L := ContinuousLinearMap.mul ℝ ℂ (Complex.I / 2)
  refine ⟨‖L‖ * C, mul_nonneg (norm_nonneg _) hC, fun j k hk => ?_⟩
  have he : riccatiDiagonalSymbol j = L ∘ weightedRiccatiJet 0 (2 * (j : ℝ)) := by
    funext q
    simp only [riccatiDiagonalSymbol, comp_apply, L, ContinuousLinearMap.mul_apply',
      weightedRiccatiJet, iteratedLogDeriv_zero, Complex.real_smul, Complex.ofReal_inv,
      div_eq_mul_inv]
    ring
  rw [he, iterated_log_clm L (contDiffOn_weightedRiccatiJet _ _) n hk, mul_div_assoc]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb _ k hk) (norm_nonneg _))

/-- For each order of logarithmic differentiation, the operator norm is bounded by
`C / k ^ 2` uniformly at positive scales. -/
theorem exists_norm_iteratedLogDeriv_riccatiDiagonal_le (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℝ, 0 < k →
      ‖iteratedLogDeriv n riccatiDiagonal k‖ ≤ C / k ^ 2 := by
  obtain ⟨C, hC, hb⟩ := exists_norm_iteratedLogDeriv_riccatiDiagonalSymbol_le n
  refine ⟨C, hC, fun k hk => norm_le_of_coordinate_bound _ (by positivity) ?_⟩
  intro u j
  rw [iteratedLogDeriv_riccatiDiagonal_apply n hk, norm_mul]
  exact mul_le_mul_of_nonneg_right (hb j k hk) (norm_nonneg _)

end NLW
