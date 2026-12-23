module

public import NLW.Scalar.HighQuadraticTransport
public import NLW.Scalar.HighRiccatiWeylEnvelope

import all NLW.Scalar.HighRiccatiWeylEnvelope
import all NLW.Scalar.RiccatiEncoded
import all NLW.Scalar.RiccatiFrozenMetric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The energy form of the frozen equation at high frequencies

Section 8.8, Lemma 8.12: twice the sum `M_+ + M_-` of the two forms is, in the coordinates `𝐱₁`,
`𝐱₂` of the displacement and the velocity, a real symmetric matrix `I + e(k, θ)` with entries `e =
O(k⁻²)`, and its derivative along the frozen equation `𝐱₁' = k 𝐱₂`, `𝐱₂' = -(k + V / k) 𝐱₁` is
exponentially small.

* `VanishCloseHighForm`: the properties of the three entries which are used for the test.
* `contDiffOn_riccati_joint`: smoothness, in both variables, of the periodic fixed point of the
  truncated Riccati map.
* `exists_vanishCloseHighForm`: the form exists for every potential of period `π` which is analytic
  in a strip and real on the real axis. -/

public section

noncomputable section

open Filter Function Set
open scoped ComplexConjugate ContDiff Matrix.Norms.Elementwise Topology

namespace NLW

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ

/-- Section 8.8, Lemma 8.12: the entries `e 0`, `e 1`, `e 2` of a real symmetric matrix `I + e` in
the coordinates of the displacement and the velocity, and the entries `D` of its derivative along
the frozen equation with potential `V`. It records that for `k > k₀` the entries `e` are smooth in
both variables and `D` in `k`, that the logarithmic derivatives in `k` of `e` (orders up to 15) are
`O(k⁻²)`, and those of `D` (orders up to 14) are `O(exp (-a k / 2))`, uniformly in the angle. -/
structure VanishCloseHighForm (V : ℝ → ℝ) (a k₀ : ℝ) (e D : Fin 3 → ℝ → ℝ → ℝ) : Prop where
  strip_pos : 0 < a
  one_le : 1 ≤ k₀
  smooth : ∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ e i p.1 p.2) (Ioi k₀ ×ˢ univ)
  smooth_defect : ∀ i θ, ContDiffOn ℝ ∞ (fun k ↦ D i k θ) (Ioi k₀)
  jets : ∃ C ≥ (0 : ℝ), ∀ i, ∀ n ≤ 15, ∀ θ, ∀ k > k₀, ‖iteratedLogDeriv n (fun q ↦ e i q θ) k‖ ≤ C / k ^ 2
  defect_jets : ∃ C ≥ (0 : ℝ), ∀ i, ∀ n ≤ 14, ∀ θ, ∀ k > k₀,
    ‖iteratedLogDeriv n (fun q ↦ D i q θ) k‖ ≤ C * Real.exp (-a * k / 2)
  displacement : ∀ θ, ∀ k > k₀, deriv (e 0 k) θ - 2 * e 1 k θ * (k + V θ / k) = D 0 k θ
  mixed : ∀ θ, ∀ k > k₀,
    deriv (e 1 k) θ + (1 + e 0 k θ) * k - (1 + e 2 k θ) * (k + V θ / k) = D 1 k θ
  velocity : ∀ θ, ∀ k > k₀, deriv (e 2 k) θ + 2 * e 1 k θ * k = D 2 k θ

section Riccati

/-- The coefficients of the periodic fixed point of the truncated Riccati map are smooth in the
frequency. -/
private theorem contDiffOn_riccati_coeff {a : ℝ} {f : ℤ → ℂ} (ha : 0 ≤ a) (hf : WienerSummable a f)
    (j : ℤ) : ContDiffOn ℝ ∞ (fun k ↦ riccatiSolution a f k j)
      (Ioi (max 1 (4 * Real.sqrt (wienerNorm a f)))) := by
  have h := (contDiffOn_and_iteratedLogDeriv_bound_riccatiEncodedSolution ha hf).1
  have h₁ := (contDiff_const (c := (wienerWeight a j)⁻¹)).contDiffOn.smul
    ((lp.evalCLM ℝ (fun _ : ℤ ↦ ℂ) 1 j).contDiff.comp_contDiffOn h)
  refine h₁.congr fun k _ ↦ ?_
  rw [← wienerDecode_riccatiEncodedSolution a f k]
  rfl

/-- Section 8.8, proof of Lemma 8.12: the periodic fixed point of the truncated Riccati map is
smooth in the frequency and the angle together. It solves the Riccati equation up to the omitted
harmonics, which are its residual. On a bounded range of frequencies it is a trigonometric
polynomial. -/
theorem contDiffOn_riccati_joint {a : ℝ} {f : ℤ → ℂ} (ha : 0 ≤ a) (hf : WienerSummable a f) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ wienerEval (riccatiSolution a f p.1) p.2)
      (Ioi (max 1 (4 * Real.sqrt (wienerNorm a f))) ×ˢ univ) := by
  intro p hp
  obtain ⟨J, hJ⟩ := exists_nat_ge (3 * (p.1 + 1) / 4)
  let s := Finset.Icc (-(J : ℤ)) J
  have hmode (j : ℤ) : ContDiff ℝ ∞ (wienerMode j) := by
    unfold wienerMode
    exact Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul contDiff_id)))
  have hsum : ContDiffWithinAt ℝ ∞ (fun q : ℝ × ℝ ↦ ∑ j ∈ s, riccatiSolution a f q.1 j *
      wienerMode j q.2) (Ioi (max 1 (4 * Real.sqrt (wienerNorm a f))) ×ˢ univ) p :=
    ContDiffWithinAt.sum fun j _ ↦ (((contDiffOn_riccati_coeff ha hf j).comp contDiffOn_fst
      (fun q (hq : q ∈ Ioi _ ×ˢ (univ : Set ℝ)) ↦ hq.1)) p hp).mul ((hmode j).comp contDiff_snd).contDiffWithinAt
  have he {q : ℝ × ℝ} (hq : q.1 < p.1 + 1) : wienerEval (riccatiSolution a f q.1) q.2 =
      ∑ j ∈ s, riccatiSolution a f q.1 j * wienerMode j q.2 := by
    refine tsum_eq_sum fun j hj ↦ ?_
    rw [riccatiSolution_eq_zero_of_le_abs, zero_mul]
    by_contra! h
    refine hj (Finset.mem_Icc.mpr ?_)
    have h₁ : |(j : ℝ)| < J := h.trans_le ((by linarith only [hq] : 3 * q.1 / 4 ≤ 3 * (p.1 + 1) / 4).trans hJ)
    have h₂ := abs_lt.mp h₁
    exact ⟨by exact_mod_cast h₂.1.le, by exact_mod_cast h₂.2.le⟩
  refine hsum.congr_of_eventuallyEq ?_ (he (lt_add_one _))
  exact mem_nhdsWithin_of_mem_nhds ((continuous_fst.continuousAt.eventually
    (gt_mem_nhds (lt_add_one p.1))).mono fun q hq ↦ he hq)

end Riccati

/-- The three entries of twice a Hermitian matrix in the coordinates of the displacement and the
velocity, when the difference of its diagonal entries is fixed. -/
private def energyEntry (i : Fin 3) : Mat →ₗ[ℝ] ℝ where
  toFun M := ![2 * (M 0 0).re + 2 * (M 1 0).re, -2 * (M 1 0).im, 2 * (M 0 0).re - 2 * (M 1 0).re] i
  map_add' M N := by
    fin_cases i <;> simp <;> ring
  map_smul' c M := by
    fin_cases i <;> simp <;> ring

private theorem abs_energyEntry_le (i : Fin 3) (M : Mat) : ‖energyEntry i M‖ ≤ 4 * ‖M‖ := by
  have h₀ := (Complex.abs_re_le_norm (M 0 0)).trans ((Matrix.norm_apply_le_norm M))
  have h₁ := (Complex.abs_re_le_norm (M 1 0)).trans ((Matrix.norm_apply_le_norm M))
  have h₂ := (Complex.abs_im_le_norm (M 1 0)).trans ((Matrix.norm_apply_le_norm M))
  have h₃ := norm_nonneg M
  rw [abs_le] at h₀ h₁ h₂
  rw [Real.norm_eq_abs, abs_le]
  fin_cases i
  · change -(4 * ‖M‖) ≤ 2 * (M 0 0).re + 2 * (M 1 0).re ∧ 2 * (M 0 0).re + 2 * (M 1 0).re ≤ 4 * ‖M‖
    constructor <;> linarith only [h₀.1, h₀.2, h₁.1, h₁.2]
  · change -(4 * ‖M‖) ≤ -2 * (M 1 0).im ∧ -2 * (M 1 0).im ≤ 4 * ‖M‖
    constructor <;> linarith only [h₂.1, h₂.2, h₃]
  · change -(4 * ‖M‖) ≤ 2 * (M 0 0).re - 2 * (M 1 0).re ∧ 2 * (M 0 0).re - 2 * (M 1 0).re ≤ 4 * ‖M‖
    constructor <;> linarith only [h₀.1, h₀.2, h₁.1, h₁.2]

private def energyCLM (i : Fin 3) : Mat →L[ℝ] ℝ :=
  (energyEntry i).mkContinuous 4 (abs_energyEntry_le i)

/-- Logarithmic derivatives commute with a continuous linear map. -/
private theorem iteratedLogDeriv_clm {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (L : E →L[ℝ] G) {s : Set ℝ} (hs : IsOpen s) {f : ℝ → E}
    (hf : ContDiffOn ℝ ∞ f s) (n : ℕ) : EqOn (iteratedLogDeriv n fun k ↦ L (f k))
      (fun k ↦ L (iteratedLogDeriv n f k)) s := by
  induction n with
  | zero => exact fun k _ ↦ by simp only [iteratedLogDeriv_zero]
  | succ n ih =>
    intro k hk
    have hd := ((contDiffOn_iteratedLogDeriv hs hf n).contDiffAt (hs.mem_nhds hk)).differentiableAt
      (by simp)
    have h := L.hasFDerivAt.comp_hasDerivAt k hd.hasDerivAt
    rw [iteratedLogDeriv_succ, ih.deriv hs hk]
    change k • deriv (L ∘ iteratedLogDeriv n f) k = L (iteratedLogDeriv (n + 1) f k)
    rw [h.deriv, iteratedLogDeriv_succ, map_smul]

/-- The entries of the derivative of a sign metric along the frozen equation. -/
private theorem energy_rate {k d : ℝ} {z : ℂ} {M' : Mat} :
    let M := riccatiMetric z
    let A := riccatiAngleMatrix k d
    let X := M' + A.conjTranspose * M + M * A
    energyEntry 0 X = energyEntry 0 M' - 2 * energyEntry 1 M * (k + 2 * d) ∧
    energyEntry 2 X = energyEntry 2 M' + 2 * energyEntry 1 M * k ∧
    energyEntry 1 X = energyEntry 1 M' + ((M 0 0).re + (M 1 1).re + 2 * (M 1 0).re) * k -
      ((M 0 0).re + (M 1 1).re - 2 * (M 1 0).re) * (k + 2 * d) := by
  intro M A X
  have h₀ : (M 0 1).re = (M 1 0).re ∧ (M 0 1).im = -(M 1 0).im := by
    let c := (1 - ‖z‖ ^ 2)⁻¹
    have e₀ : M 0 1 = c • (-conj z) := rfl
    have e₁ : M 1 0 = c • (-z) := rfl
    rw [e₀, e₁]
    simp only [Complex.smul_re, Complex.smul_im, Complex.neg_re, Complex.neg_im, Complex.conj_re,
      Complex.conj_im, smul_eq_mul, true_and]
    ring
  have h₁ : (M 0 0).im = 0 ∧ (M 1 1).im = 0 := by
    let c := (1 - ‖z‖ ^ 2)⁻¹
    have e₀ : M 0 0 = c • 1 := rfl
    have e₁ : M 1 1 = c • (z * conj z) := rfl
    rw [e₀, e₁, Complex.mul_conj]
    simp only [Complex.smul_im, Complex.one_im, Complex.ofReal_im, smul_zero, and_self]
  have e₀₀ : X 0 0 = M' 0 0 + (conj (A 0 0) * M 0 0 + conj (A 1 0) * M 1 0) +
      (M 0 0 * A 0 0 + M 0 1 * A 1 0) := by
    simp [X, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  have e₁₀ : X 1 0 = M' 1 0 + (conj (A 0 1) * M 0 0 + conj (A 1 1) * M 1 0) +
      (M 1 0 * A 0 0 + M 1 1 * A 1 0) := by
    simp [X, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  have a₀₀ : (A 0 0).re = 0 ∧ (A 0 0).im = -(k + d) := by simp [A, riccatiAngleMatrix]
  have a₀₁ : (A 0 1).re = 0 ∧ (A 0 1).im = -d := by simp [A, riccatiAngleMatrix]
  have a₁₀ : (A 1 0).re = 0 ∧ (A 1 0).im = d := by simp [A, riccatiAngleMatrix]
  have a₁₁ : (A 1 1).re = 0 ∧ (A 1 1).im = k + d := by simp [A, riccatiAngleMatrix]
  have r₀ : (X 0 0).re = (M' 0 0).re + 2 * d * (M 1 0).im := by
    rw [e₀₀]
    simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, a₀₀, a₁₀, h₀, h₁]
    ring
  have r₁ : (X 1 0).re = (M' 1 0).re + 2 * (k + d) * (M 1 0).im := by
    rw [e₁₀]
    simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im, a₀₀, a₁₀, a₀₁, a₁₁,
      h₁]
    ring
  have r₂ : (X 1 0).im = (M' 1 0).im - 2 * (k + d) * (M 1 0).re + d * ((M 0 0).re + (M 1 1).re) := by
    rw [e₁₀]
    simp only [Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im, a₀₀, a₁₀, a₀₁, a₁₁,
      h₁]
    ring
  refine ⟨?_, ?_, ?_⟩
  · change 2 * (X 0 0).re + 2 * (X 1 0).re = 2 * (M' 0 0).re + 2 * (M' 1 0).re -
      2 * (-2 * (M 1 0).im) * (k + 2 * d)
    rw [r₀, r₁]
    ring
  · change 2 * (X 0 0).re - 2 * (X 1 0).re = 2 * (M' 0 0).re - 2 * (M' 1 0).re +
      2 * (-2 * (M 1 0).im) * k
    rw [r₀, r₁]
    ring
  · change -2 * (X 1 0).im = -2 * (M' 1 0).im + _ - _
    rw [r₂]
    ring

/-- The derivatives of a matrix-valued function pass to the entries. -/
private theorem deriv_energyEntry {f : ℝ → Mat} {f' : Mat} {θ : ℝ} (h : HasDerivAt f f' θ) (i : Fin 3) :
    deriv (fun t ↦ energyEntry i (f t)) θ = energyEntry i f' :=
  ((energyCLM i).hasFDerivAt.comp_hasDerivAt θ h).deriv

/-- The sum of the two sign metrics minus its value at `0`, up to a factor two. -/
private def energyMetric (a : ℝ) (f : ℤ → ℂ) (k θ : ℝ) : Mat :=
  riccatiMetric (wienerEval (riccatiSolution a f k) θ) - riccatiMetric 0

section Metric

variable {a : ℝ} {f : ℤ → ℂ} (ha : 0 < a) (hf : WienerSummable a f)

include ha hf

private theorem energyGap_ne {k : ℝ} (hk : max 1 (4 * Real.sqrt (wienerNorm a f)) < k) (θ : ℝ) :
    1 - ‖wienerEval (riccatiSolution a f k) θ‖ ^ 2 ≠ 0 :=
  (sub_pos.mpr ((sq_lt_one_iff₀ (norm_nonneg _)).2
    (by linarith only [norm_riccati_branch_le_half ha hf hk θ]))).ne'

private theorem contDiffOn_energyMetric : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ energyMetric a f p.1 p.2)
    (Ioi (max 1 (4 * Real.sqrt (wienerNorm a f))) ×ˢ univ) := by
  have hgs := contDiffOn_riccati_joint ha.le hf
  have hconj := Complex.conjCLE.toContinuousLinearMap.contDiff.comp_contDiffOn hgs
  have hi := (contDiffOn_riccati_gap hgs).inv fun p hp ↦ energyGap_ne ha hf hp.1 p.2
  refine ContDiffOn.sub ?_ contDiffOn_const
  unfold riccatiMetric
  refine hi.smul (contDiffOn_pi.2 fun i ↦ contDiffOn_pi.2 fun j ↦ ?_)
  fin_cases i <;> fin_cases j
  · exact contDiffOn_const
  · exact hconj.neg
  · exact hgs.neg
  · exact hgs.mul hconj

private theorem hasDerivAt_energyMetric {k : ℝ} (hk : max 1 (4 * Real.sqrt (wienerNorm a f)) < k)
    (θ : ℝ) : HasDerivAt (energyMetric a f k) (deriv (energyMetric a f k) θ) θ := by
  have h := (contDiffOn_energyMetric ha hf).contDiffAt
    ((isOpen_Ioi.prod isOpen_univ).mem_nhds (show (k, θ) ∈ _ from ⟨hk, mem_univ θ⟩))
  have h' : ContDiffAt ℝ ∞ (energyMetric a f k) θ :=
    h.comp θ (contDiff_const.prodMk contDiff_id).contDiffAt
  exact (h'.differentiableAt (by simp)).hasDerivAt

/-- The entries of the matrix are those of the sign metric. -/
private theorem energyMetric_entries {k : ℝ} (hk : max 1 (4 * Real.sqrt (wienerNorm a f)) < k) (θ : ℝ) :
    let M := riccatiMetric (wienerEval (riccatiSolution a f k) θ)
    1 + energyEntry 0 (energyMetric a f k θ) = (M 0 0).re + (M 1 1).re + 2 * (M 1 0).re ∧
    1 + energyEntry 2 (energyMetric a f k θ) = (M 0 0).re + (M 1 1).re - 2 * (M 1 0).re ∧
    energyEntry 1 (energyMetric a f k θ) = energyEntry 1 M := by
  intro M
  let z := wienerEval (riccatiSolution a f k) θ
  have hz₀₀ : riccatiMetric 0 0 0 = 1 := by simp [riccatiMetric]
  have hz₁₀ : riccatiMetric 0 1 0 = 0 := by simp [riccatiMetric]
  have hdiff : (M 0 0).re - (M 1 1).re = 1 := by
    let c := (1 - ‖z‖ ^ 2)⁻¹
    have e₀ : M 0 0 = c • 1 := rfl
    have e₁ : M 1 1 = c • (z * conj z) := rfl
    rw [e₀, e₁, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [Complex.smul_re, Complex.one_re, Complex.ofReal_re, smul_eq_mul]
    rw [← mul_sub]
    exact inv_mul_cancel₀ (energyGap_ne ha hf hk θ)
  refine ⟨?_, ?_, ?_⟩
  · change 1 + (2 * (M 0 0 - riccatiMetric 0 0 0).re + 2 * (M 1 0 - riccatiMetric 0 1 0).re) = _
    rw [hz₀₀, hz₁₀, Complex.sub_re, Complex.sub_re, Complex.one_re, Complex.zero_re]
    linarith only [hdiff]
  · change 1 + (2 * (M 0 0 - riccatiMetric 0 0 0).re - 2 * (M 1 0 - riccatiMetric 0 1 0).re) = _
    rw [hz₀₀, hz₁₀, Complex.sub_re, Complex.sub_re, Complex.one_re, Complex.zero_re]
    linarith only [hdiff]
  · change -2 * (M 1 0 - riccatiMetric 0 1 0).im = _
    rw [hz₁₀, sub_zero]
    rfl

/-- The three rates of the entries along the frozen equation. -/
private theorem energyMetric_rates (V : ℂ → ℂ) (hfV : f = stripFourierCoeff V) {k : ℝ}
    (hk : max 1 (4 * Real.sqrt (wienerNorm a f)) < k) (θ : ℝ) :
    let e (i : Fin 3) (θ : ℝ) := energyEntry i (energyMetric a f k θ)
    let D (i : Fin 3) := energyEntry i (riccatiFrozenMetricError false a V k θ)
    deriv (e 0) θ - 2 * e 1 θ * (k + (V θ).re / k) = D 0 ∧
    deriv (e 1) θ + (1 + e 0 θ) * k - (1 + e 2 θ) * (k + (V θ).re / k) = D 1 ∧
    deriv (e 2) θ + 2 * e 1 θ * k = D 2 := by
  subst hfV
  intro e D
  have hd := hasDerivAt_energyMetric ha hf hk θ
  obtain ⟨h₀, h₂, h₁⟩ := energyMetric_entries ha hf hk θ
  have hX : riccatiFrozenMetricError false a V k θ = deriv (energyMetric a (stripFourierCoeff V) k) θ +
      (riccatiAngleMatrix k ((V θ).re / (2 * k))).conjTranspose *
        riccatiMetric (wienerEval (riccatiSolution a (stripFourierCoeff V) k) θ) +
        riccatiMetric (wienerEval (riccatiSolution a (stripFourierCoeff V) k) θ) *
          riccatiAngleMatrix k ((V θ).re / (2 * k)) := by
    have he : deriv (energyMetric a (stripFourierCoeff V) k) θ =
        deriv (fun t ↦ riccatiMetric (wienerEval (riccatiSolution a (stripFourierCoeff V) k) t)) θ :=
      deriv_sub_const _
    rw [he]
    rfl
  have hpot : k + 2 * ((V θ).re / (2 * k)) = k + (V θ).re / k := by
    have := (zero_lt_one.trans ((le_max_left _ _).trans_lt hk)).ne'
    field_simp
  obtain ⟨r₀, r₂, r₁⟩ := energy_rate (k := k) (d := (V θ).re / (2 * k))
    (z := wienerEval (riccatiSolution a (stripFourierCoeff V) k) θ)
    (M' := deriv (energyMetric a (stripFourierCoeff V) k) θ)
  rw [← hX, hpot] at r₀ r₁
  rw [← hX] at r₂
  refine ⟨?_, ?_, ?_⟩
  · rw [show deriv (e 0) θ = _ from deriv_energyEntry hd 0, show e 1 θ = _ from h₁]
    exact r₀.symm
  · rw [show deriv (e 1) θ = _ from deriv_energyEntry hd 1, show 1 + e 0 θ = _ from h₀,
      show 1 + e 2 θ = _ from h₂]
    exact r₁.symm
  · rw [show deriv (e 2) θ = _ from deriv_energyEntry hd 2, show e 1 θ = _ from h₁]
    exact r₂.symm

end Metric

/-- The bounds of the logarithmic derivatives of the two matrices. -/
private theorem exists_energyMetric_bounds {a : ℝ} {V : ℂ → ℂ} (ha : 0 < a)
    (hV : DifferentiableOn ℂ V (horizontalStrip a))
    (hper : EqOn (fun z : ℂ ↦ V (z + (Real.pi : ℂ))) V (horizontalStrip a))
    (hreal : ∀ θ : ℝ, (V θ).im = 0) :
    (∃ C ≥ (0 : ℝ), ∀ n ≤ 15, ∀ θ, ∀ k > max 1 (4 * Real.sqrt (wienerNorm a (stripFourierCoeff V))),
      ‖iteratedLogDeriv n (fun q ↦ energyMetric a (stripFourierCoeff V) q θ) k‖ ≤ C / k ^ 2) ∧
    ∃ C ≥ (0 : ℝ), ∀ n ≤ 14, ∀ θ, ∀ k > max 1 (4 * Real.sqrt (wienerNorm a (stripFourierCoeff V))),
      ‖iteratedLogDeriv n (fun q ↦ riccatiFrozenMetricError false a V q θ) k‖ ≤
        C * Real.exp (-a * k / 2) := by
  have hf := summable_weighted_stripFourierCoeff ha hV hper
  constructor
  · choose c hc h using exists_norm_iteratedLogDeriv_riccati_solution_metric_sub_zero_le ha hf
    refine ⟨∑ n ∈ Finset.range 16, c n, Finset.sum_nonneg fun n _ ↦ hc n, fun n hn θ k hk ↦ ?_⟩
    exact (h n θ k hk).1.trans (div_le_div_of_nonneg_right (Finset.single_le_sum (f := c)
      (fun n _ ↦ hc n) (Finset.mem_range.2 (Nat.lt_succ_of_le hn))) (sq_nonneg k))
  · choose c hc h using exists_norm_iteratedLogDeriv_riccati_frozen_metric_error_le ha hV hper hreal
    refine ⟨∑ n ∈ Finset.range 15, c n, Finset.sum_nonneg fun n _ ↦ hc n, fun n hn θ k hk ↦ ?_⟩
    refine (h n k hk θ false).trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    exact (div_le_self (hc n) ((le_max_left _ _).trans_lt hk).le).trans (Finset.single_le_sum (f := c)
      (fun n _ ↦ hc n) (Finset.mem_range.2 (Nat.lt_succ_of_le hn)))

/-- A form from a matrix whose entries have the required properties. -/
private theorem highForm_of_matrix {a k₀ : ℝ} {V : ℝ → ℝ} {N X : ℝ → ℝ → Mat} (ha : 0 < a) (hk₀ : 1 ≤ k₀)
    (hN : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ N p.1 p.2) (Ioi k₀ ×ˢ univ))
    (hX : ∀ θ, ContDiffOn ℝ ∞ (fun k ↦ X k θ) (Ioi k₀))
    (hNb : ∃ C ≥ (0 : ℝ), ∀ n ≤ 15, ∀ θ, ∀ k > k₀, ‖iteratedLogDeriv n (fun q ↦ N q θ) k‖ ≤ C / k ^ 2)
    (hXb : ∃ C ≥ (0 : ℝ), ∀ n ≤ 14, ∀ θ, ∀ k > k₀,
      ‖iteratedLogDeriv n (fun q ↦ X q θ) k‖ ≤ C * Real.exp (-a * k / 2))
    (h₀ : ∀ θ, ∀ k > k₀, deriv (fun t ↦ energyEntry 0 (N k t)) θ -
      2 * energyEntry 1 (N k θ) * (k + V θ / k) = energyEntry 0 (X k θ))
    (h₁ : ∀ θ, ∀ k > k₀, deriv (fun t ↦ energyEntry 1 (N k t)) θ + (1 + energyEntry 0 (N k θ)) * k -
      (1 + energyEntry 2 (N k θ)) * (k + V θ / k) = energyEntry 1 (X k θ))
    (h₂ : ∀ θ, ∀ k > k₀, deriv (fun t ↦ energyEntry 2 (N k t)) θ +
      2 * energyEntry 1 (N k θ) * k = energyEntry 2 (X k θ)) :
    VanishCloseHighForm V a k₀ (fun i k θ ↦ energyEntry i (N k θ)) fun i k θ ↦ energyEntry i (X k θ) := by
  have hNk (θ : ℝ) : ContDiffOn ℝ ∞ (fun k ↦ N k θ) (Ioi k₀) :=
    hN.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun k hk ↦ ⟨hk, mem_univ _⟩
  obtain ⟨C₁, hC₁, hNb⟩ := hNb
  obtain ⟨C₂, hC₂, hXb⟩ := hXb
  refine ⟨ha, hk₀, fun i ↦ (energyCLM i).contDiff.comp_contDiffOn hN,
    fun i θ ↦ (energyCLM i).contDiff.comp_contDiffOn (hX θ),
    ⟨4 * C₁, by positivity, fun i n hn θ k hk ↦ ?_⟩, ⟨4 * C₂, by positivity, fun i n hn θ k hk ↦ ?_⟩,
    h₀, h₁, h₂⟩
  · have h := iteratedLogDeriv_clm (energyCLM i) isOpen_Ioi (hNk θ) n hk
    refine (congrArg norm h).le.trans ((abs_energyEntry_le i _).trans ?_)
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hNb n hn θ k hk) (by norm_num)
  · have h := iteratedLogDeriv_clm (energyCLM i) isOpen_Ioi (hX θ) n hk
    refine (congrArg norm h).le.trans ((abs_energyEntry_le i _).trans ?_)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hXb n hn θ k hk) (by norm_num)

/-- Section 8.8, Lemma 8.12: for a potential of period `π` which is analytic in the strip of height
`a` and real on the real axis, the sum of the two forms gives an energy form with an exponentially
small derivative along the frozen equation. -/
theorem exists_vanishCloseHighForm {a : ℝ} {V : ℂ → ℂ} (ha : 0 < a)
    (hV : DifferentiableOn ℂ V (horizontalStrip a))
    (hper : EqOn (fun z : ℂ ↦ V (z + (Real.pi : ℂ))) V (horizontalStrip a))
    (hreal : ∀ θ : ℝ, (V θ).im = 0) :
    ∃ (k₀ : ℝ) (e D : Fin 3 → ℝ → ℝ → ℝ), VanishCloseHighForm (fun θ ↦ (V θ).re) a k₀ e D := by
  have hf := summable_weighted_stripFourierCoeff ha hV hper
  have hX (θ : ℝ) : ContDiffOn ℝ ∞ (fun k ↦ riccatiFrozenMetricError false a V k θ)
      (Ioi (max 1 (4 * Real.sqrt (wienerNorm a (stripFourierCoeff V))))) := by
    refine (contDiffOn_high_riccati_fast_profile ha hV hper hreal false 1 θ).congr fun k _ ↦ ?_
    rw [inv_one, one_smul]
  have hb := exists_energyMetric_bounds ha hV hper hreal
  have h := highForm_of_matrix (V := fun θ ↦ (V θ).re) ha (le_max_left _ _)
    (contDiffOn_energyMetric ha hf) hX hb.1 hb.2
    (fun θ k hk ↦ (energyMetric_rates ha hf V rfl hk θ).1)
    (fun θ k hk ↦ (energyMetric_rates ha hf V rfl hk θ).2.1)
    (fun θ k hk ↦ (energyMetric_rates ha hf V rfl hk θ).2.2)
  exact ⟨_, _, _, h⟩

end NLW
