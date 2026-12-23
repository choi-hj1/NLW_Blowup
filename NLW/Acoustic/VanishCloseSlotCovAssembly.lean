module

public import NLW.Acoustic.VanishCloseSlotCovPairing
public import NLW.Acoustic.VanishCloseSlotCovTime
public import NLW.Acoustic.VanishClosePositiveSlots

import all NLW.Acoustic.VanishCloseGapExtraction
import all NLW.Acoustic.VanishCloseGapExtractionWeak
import all NLW.Scalar.AdjointCoercivity
import all NLW.Scalar.WeylPolynomialTests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The slot covariance from fixed-time operator rows

Lemmas 8.8 and 8.9. The covariance above a positive slot follows from the evolution `U' = H⁻¹ v + F`
of the pair, with `F` bounded, and from a row at each fixed time which compares `Q_θ U + A^* Q U + Q
A U` with the quantization of the slot symbol. The integration by parts in time, the slow
derivatives of the test and the identification of the extraction pairing are all carried out here.
The rows are evaluated at the fast phase. They require neither a time derivative of the quantized
operator nor oscillatory integration.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff FourierTransform InnerProductSpace Matrix Matrix.Norms.Elementwise Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CMat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Pair" => PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (volume : Measure Space))
local notation "Op" => L² →L[ℂ] L²
local notation "PairOp" => Pair →L[ℂ] Pair
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

/-- The weight is the product of the matrix entry and of a scalar slow symbol. -/
theorem slotCovWeightSymbol_apply (φ s : WeylTestAmbient → ℝ) (M : CMat) (x : WeylTestAmbient)
    (i j : Fin 2) : slotCovWeightSymbol φ s M x i j =
      M i j * slotCovWeightSymbol φ s (Matrix.of fun _ _ ↦ 1) x i j := by
  simp only [slotCovWeightSymbol, Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp [vanishCloseGapRoot] <;> ring

private theorem slotCov_deriv_apply {R : ℝ → CMat} (hR : ContDiff ℝ ∞ R) (t : ℝ) (i j : Fin 2) :
    HasDerivAt (fun s ↦ R s i j) (deriv R t i j) t :=
  hasDerivAt_pi.mp (hasDerivAt_pi.mp (hR.differentiable (by simp) t).hasDerivAt i) j

/-- The slot symbol of a Hermitian profile is Hermitian. -/
theorem vanishCloseGapSymbol_isHermitian (V : C(ℝ, ℝ)) (g s φ : WeylTestAmbient → ℝ)
    {R : ℝ → CMat} (hR : ContDiff ℝ ∞ R) (hherm : ∀ t, (R t).IsHermitian)
    (z : FastWeylTestAmbient) : (vanishCloseGapSymbol V g s φ R z).IsHermitian := by
  have hd (t : ℝ) : (deriv R t)ᴴ = deriv R t := by
    ext i j
    have h₁ : HasDerivAt (fun u ↦ star (R u j i)) (star (deriv R t j i)) t :=
      Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
        (slotCov_deriv_apply hR t j i)
    have he : (fun u ↦ star (R u j i)) = fun u ↦ R u i j :=
      funext fun u ↦ (hherm u).apply i j
    rw [he] at h₁
    exact h₁.unique (slotCov_deriv_apply hR t i j)
  have h₀ (t : ℝ) : (R t)ᴴ = R t := hherm t
  unfold Matrix.IsHermitian vanishCloseGapSymbol vanishCloseGapMatrix covarianceOperator
  rw [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    vanishCloseGapRoot_star, Matrix.conjTranspose_add, Matrix.conjTranspose_add,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hd, h₀,
    Matrix.mul_assoc, add_right_comm]

/-- Smooth entries give smooth entries of `P' + G^* P + P G`. -/
private theorem contDiff_slotCov_covariance {P P' G : WeylTestAmbient → CMat}
    (hP : ∀ i j, ContDiff ℝ ∞ fun x ↦ P x i j) (hP' : ∀ i j, ContDiff ℝ ∞ fun x ↦ P' x i j)
    (hG : ∀ i j, ContDiff ℝ ∞ fun x ↦ G x i j) (i j : Fin 2) :
    ContDiff ℝ ∞ fun x ↦ (P' x + ((G x)ᴴ * P x + P x * G x)) i j := by
  have hGs (i j : Fin 2) : ContDiff ℝ ∞ fun x ↦ (G x)ᴴ i j :=
    Complex.conjCLE.contDiff.comp (hG j i)
  have h₁ (k : Fin 2) : ContDiff ℝ ∞ fun x ↦ (G x)ᴴ i k * P x k j := (hGs i k).mul (hP k j)
  have h₂ (k : Fin 2) : ContDiff ℝ ∞ fun x ↦ P x i k * G x k j := (hP i k).mul (hG k j)
  have h := (hP' i j).add (((h₁ 0).add (h₁ 1)).add ((h₂ 0).add (h₂ 1)))
  refine (congrArg (ContDiff ℝ ∞) (funext fun x ↦ ?_)).mpr h
  rw [Matrix.add_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Fin.sum_univ_two]

private theorem contDiff_slotCovWeightSymbol_apply {φ s : WeylTestAmbient → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hs : ContDiff ℝ ∞ s) (M : CMat) (i j : Fin 2) :
    ContDiff ℝ ∞ fun x ↦ slotCovWeightSymbol φ s M x i j := by
  have hq : ContDiff ℝ ∞ fun x ↦ slotCovWeightSymbol φ s (Matrix.of fun _ _ ↦ 1) x i j :=
    (contDiff_slotCovWeightSymbol hφ hs i j).comp
      (contDiff_const (c := (fun _ _ ↦ 1 : Fin 2 → Fin 2 → ℂ)) |>.prodMk contDiff_id)
  rw [funext fun x ↦ slotCovWeightSymbol_apply φ s M x i j]
  exact contDiff_const.mul hq

/-- The entries of the slot symbol are smooth in the slow variables. -/
theorem contDiff_vanishCloseGapSymbol_apply {V : C(ℝ, ℝ)} {g s φ : WeylTestAmbient → ℝ}
    (hg : ContDiff ℝ ∞ g) (hg₀ : ∀ x, 0 < g x) (hs : ContDiff ℝ ∞ s) (hs₀ : ∀ x, s x ≠ 0)
    (hφ : ContDiff ℝ ∞ φ) {a b : ℝ} (ha : 0 < a) (hb : b < 1)
    (hφs : ∀ x, φ x ≠ 0 → x.2.2.2.1 ∈ Icc a b) (R : ℝ → CMat) (z : Circle) (i j : Fin 2) :
    ContDiff ℝ ∞ fun x : WeylTestAmbient ↦ vanishCloseGapSymbol V g s φ R (z, x) i j := by
  have hG (i j : Fin 2) : ContDiff ℝ ∞ fun x ↦
      slotCovGenerator a b g s (V (Complex.arg z)) x i j := by
    generalize V (Complex.arg z) = v
    have hv : ContDiff ℝ ∞ fun x : WeylTestAmbient ↦ (v, x) := contDiff_const.prodMk contDiff_id
    exact ContDiff.comp (g := fun w : ℝ × WeylTestAmbient ↦ slotCovGenerator a b g s w.1 w.2 i j)
      (f := fun x : WeylTestAmbient ↦ (v, x)) (contDiff_slotCovGenerator hg hg₀ hs hs₀ ha hb i j) hv
  have h := contDiff_slotCov_covariance (P := slotCovWeightSymbol φ s (R (Complex.arg z)))
    (P' := slotCovWeightSymbol φ s (deriv R (Complex.arg z)))
    (G := slotCovGenerator a b g s (V (Complex.arg z)))
    (contDiff_slotCovWeightSymbol_apply hφ hs (R (Complex.arg z)))
    (contDiff_slotCovWeightSymbol_apply hφ hs (deriv R (Complex.arg z))) hG i j
  refine (congrArg (ContDiff ℝ ∞) (funext fun x ↦ ?_)).mpr h
  exact congrFun (congrFun (vanishCloseGapSymbol_eq_slotCov hs₀ ha hb hφs R z x) i) j

/-- Lemmas 8.8 and 8.9: the finite-scale covariance above the slot `a₀` follows from the evolution
`U' = H⁻¹ v + F` of the pair of fields with `U` and `F` bounded in `L²`, and from rows at each fixed
time. For the operators `Q`, `T` and `L` quantizing the weight, its fast derivative and the slot
symbol, the rows ask for a field `w` with `Re ⟨Q U, v⟩ = Re ⟨w, U⟩` such that `T U + w + Q v - L U`
is small in `L²`. For `v = A U + r` this is `w = A^* Q U + Q^* r`. The remainder `r` is needed for
the actual pair, whose first component is not cut off to high frequencies. -/
theorem vanishClosePositiveSlotCovariance_of_rows {V : C(ℝ, ℝ)}
    (hV : Periodic V (2 * Real.pi)) {outer : ℝ} (ho : 0 < outer)
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {c : ℝ} (hc : 0 < c)
    (hB : ContDiff ℝ ∞ B) (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    {X : WeylPhaseAmbient → WeylPhaseAmbient} (hX : ContDiff ℝ ∞ X)
    {phase : ℝ → WeylPhaseAmbient} (hpA : ∀ t, phase t ∈ weylPhaseTorus)
    (hpd : ∀ t, HasDerivAt phase (X (phase t)) t)
    {δ : ℝ} (hδ : 0 < δ) {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hh₀ : Tendsto h atTop (𝓝 0))
    {Z Y : ℕ → ST → ℂ} (hZ : ∀ n, Measurable (Z n)) (hY : ∀ n, Measurable (Y n))
    (hZ₂ : ∀ n, MemLp (Z n) 2 ((volume : Measure ℝ).prod volume))
    (hY₂ : ∀ n, MemLp (Y n) 2 ((volume : Measure ℝ).prod volume))
    {U v F : ℕ → ℝ → Pair} {τ : ℕ → ℝ} (hτ : ∀ n, 0 ≤ τ n)
    (hU : ∀ n t, (U n t 0 =ᵐ[volume] fun x ↦ Z n (t, x)) ∧ U n t 1 =ᵐ[volume] fun x ↦ Y n (t, x))
    (hU₀ : ∀ n, ∀ t ∉ Ioo 0 (τ n), U n t = 0)
    (hUd : ∀ n, ∀ t ∈ Icc 0 (τ n),
      HasDerivAt (U n) ((carrierScale (h n) δ t)⁻¹ • v n t + F n t) t)
    (hv₂ : ∀ n, MemLp (v n) 2 (volume.restrict (Ioc 0 (τ n))))
    (hF₂ : ∀ n, MemLp (F n) 2 (volume.restrict (Ioc 0 (τ n)))) {K : ℝ}
    (hK : ∀ n, lpNorm (U n) 2 (volume.restrict (Ioc 0 (τ n))) ≤ K ∧
      lpNorm (F n) 2 (volume.restrict (Ioc 0 (τ n))) ≤ K)
    {f r : (Carrier outer) → ℝ} {a₀ : ℝ}
    (hrow : ∀ (φ : WeylTestAmbient → ℝ) (a b : ℝ) (R : ℝ → CMat), a₀ ≤ a → 0 < a → b < 1 →
      ContDiff ℝ ∞ φ → (∀ x, φ x ≠ 0 → x.2.2.2.1 ∈ Icc a b) → ContDiff ℝ ∞ R →
      Periodic R (2 * Real.pi) → (∀ t, (R t).IsHermitian) → ∀ ε > (0 : ℝ),
      ∃ g s : WeylTestAmbient → ℝ,
        ContDiff ℝ ∞ g ∧ ContDiff ℝ ∞ s ∧ (∀ x, 0 < g x) ∧ (∀ x, s x ≠ 0) ∧
        (∀ x : Carrier outer, |g x - f x| ≤ ε ∧ |s x - r x| ≤ ε) ∧
        ∀ᶠ n in atTop, ∀ Q T L : ℝ → PairOp,
          let H := carrierScale (h n) δ
          let eval (M : WeylTestAmbient → CMat) (t : ℝ) :=
            slotCovEval B (fun y ↦ (graphSourceCutoff ho (lt_add_one outer) y : ℂ))
              (fun ξ ↦ ((1 - graphSourceCutoff zero_lt_one one_lt_two ξ : ℝ) : ℂ) ^ 2) M
              (phase t) (H t) (max 1 (Real.log (1 / H t)))
          (∀ t, SlotCovRepresents
            (eval (slotCovWeightSymbol φ s (R (1 / (δ * H t)))) t) (Q t)) →
          (∀ t, SlotCovRepresents
            (eval (slotCovWeightSymbol φ s (deriv R (1 / (δ * H t)))) t) (T t)) →
          (∀ t, SlotCovRepresents
            (eval (fun x ↦ vanishCloseGapSymbol V g s φ R (vanishCloseGapAngle δ (h n) t, x)) t)
            (L t)) →
          ∃ w : ℝ → Pair, MemLp w 2 (volume.restrict (Ioc 0 (τ n))) ∧
            (∀ t ∈ Icc 0 (τ n),
              (inner ℂ (Q t (U n t)) (v n t)).re = (inner ℂ (w t) (U n t)).re) ∧
            MemLp (fun t ↦ T t (U n t) + w t + Q t (v n t) - L t (U n t)) 2
              (volume.restrict (Ioc 0 (τ n))) ∧
            lpNorm (fun t ↦ T t (U n t) + w t + Q t (v n t) - L t (U n t)) 2
              (volume.restrict (Ioc 0 (τ n))) ≤ ε) :
    VanishClosePositiveSlotCovariance V ho B (fun _ ↦ phase) (fun n ↦ carrierScale (h n) δ)
      (fun n ↦ vanishCloseGapAngle δ (h n)) Z Y f r a₀ := by
  intro φ a b R ha₀ ha hb hφ hφs hR hper hherm ε hε
  have hK₀ : 0 ≤ K := lpNorm_nonneg.trans (hK 0).1
  let ε' := min ε (ε / (2 * (K + 1)))
  have hε' : 0 < ε' := lt_min hε (by positivity)
  obtain ⟨g, s, hg, hs, hg₀, hs₀, happ, hev⟩ := hrow φ a b R ha₀ ha hb hφ hφs hR hper hherm ε' hε'
  refine ⟨g, s, hg, hs, hg₀, fun x ↦ ⟨(happ x).1.trans (min_le_left _ _),
    (happ x).2.trans (min_le_left _ _)⟩, ?_⟩
  -- the cutoffs
  obtain ⟨hχs, hχc, hχK, -, -⟩ := graph_source_cutoff_spec ho (lt_add_one outer)
  obtain ⟨hρs, -, hρK, hρb, hρ₁⟩ :=
    graph_source_cutoff_spec (zero_lt_one : (0 : ℝ) < 1) one_lt_two
  let χ := graphSourceCutoff ho (lt_add_one outer)
  let ρ : Space → ℝ := fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x
  let χ₁ : Space → ℂ := fun y ↦ (χ y : ℂ)
  let ρ₂ : Space → ℂ := fun ξ ↦ (ρ ξ : ℂ) ^ 2
  have hχ₁s : ContDiff ℝ ∞ χ₁ := Complex.ofRealCLM.contDiff.comp hχs
  have hχ₁K : tsupport χ₁ ⊆ closedBall 0 (outer + 1) := by
    have hsub : Function.support χ₁ ⊆ Function.support (graphSourceCutoff ho (lt_add_one outer)) := by
      intro y hy hz
      refine hy ?_
      change (graphSourceCutoff ho (lt_add_one outer) y : ℂ) = 0
      rw [hz, Complex.ofReal_zero]
    exact (closure_mono hsub).trans (hχK.trans ball_subset_closedBall)
  have hχ₁c : HasCompactSupport χ₁ :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hχ₁K
  have hρs' : ContDiff ℝ ∞ ρ := contDiff_const.sub hρs
  have hρ₂s : ContDiff ℝ ∞ ρ₂ := (Complex.ofRealCLM.contDiff.comp hρs').pow 2
  have hρb' (x : Space) : |ρ x| ≤ 1 := by
    have hx := hρb x
    change |1 - graphSourceCutoff zero_lt_one one_lt_two x| ≤ 1
    rw [abs_of_nonneg (sub_nonneg.mpr hx.2)]
    exact sub_le_self 1 hx.1
  have hlo (x : Space) (hx : ‖x‖ < 1) : ρ₂ x = 0 := by
    change ((1 - graphSourceCutoff zero_lt_one one_lt_two x : ℝ) : ℂ) ^ 2 = 0
    rw [hρ₁ x (mem_closedBall_zero_iff.mpr hx.le), sub_self, Complex.ofReal_zero, zero_pow two_ne_zero]
  have hhi (x : Space) (hx : 2 ≤ ‖x‖) : ρ₂ x = 1 := by
    change ((1 - graphSourceCutoff zero_lt_one one_lt_two x : ℝ) : ℂ) ^ 2 = 1
    have hx' : x ∉ tsupport (graphSourceCutoff zero_lt_one one_lt_two) :=
      fun hy ↦ (not_lt_of_ge hx) (mem_ball_zero_iff.mp (hρK hy))
    rw [image_eq_zero_of_notMem_tsupport hx', sub_zero, Complex.ofReal_one, one_pow]
  -- the scalar quantizations and their constants
  let q (i j : Fin 2) (x : WeylTestAmbient) : ℂ :=
    slotCovWeightSymbol φ s (Matrix.of fun _ _ ↦ 1) x i j
  have hq (i j : Fin 2) : ContDiff ℝ ∞ (q i j) :=
    (contDiff_slotCovWeightSymbol hφ hs i j).comp
      (contDiff_const (c := (fun _ _ ↦ 1 : Fin 2 → Fin 2 → ℂ)) |>.prodMk contDiff_id)
  choose C hC hquant using fun i j ↦ exists_slotCov_time_quantization (A := weylPhaseTorus)
    (K := closedBall 0 (outer + 1)) isCompact_weylPhaseTorus (isCompact_closedBall _ _) hc hEll hB
    hχ₁s hχ₁K (hq i j) hρ₂s zero_lt_one hlo hhi hX δ
  let C₀ := ∑ i, ∑ j, C i j
  have hCle (i j : Fin 2) : C i j ≤ C₀ :=
    (Finset.single_le_sum (fun j _ ↦ hC i j) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i ↦ ∑ j, C i j)
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hC i j) (Finset.mem_univ i))
  have hRe (i j : Fin 2) : ContDiff ℝ ∞ fun t ↦ R t i j :=
    contDiff_pi.mp (contDiff_pi.mp hR i) j
  have hRb (i j : Fin 2) : ∃ D : ℝ, ∀ t, ‖R t i j‖ ≤ D := by
    have hp : Periodic (fun t ↦ R t i j) (2 * Real.pi) := fun t ↦
      congrFun (congrFun (hper t) i) j
    obtain ⟨D, hD⟩ := (hp.isBounded_of_continuous Real.two_pi_pos.ne'
      (hRe i j).continuous).exists_norm_le
    exact ⟨D, fun t ↦ hD _ (mem_range_self t)⟩
  choose D hD using hRb
  let D₀ := ∑ i, ∑ j, |D i j|
  have hDle (i j : Fin 2) : D i j ≤ D₀ :=
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun j ↦ |D i j|)
      (fun j _ ↦ abs_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i ↦ ∑ j, |D i j|)
        (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _) (Finset.mem_univ i)))
  obtain ⟨M, hM, hmain⟩ := abs_re_integral_slotCov_pairing_le (r := D₀) (C := C₀)
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ abs_nonneg _)
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hC i j)
  -- the scale is small
  have hsmall : Tendsto (fun n ↦ K * ((1 + δ) * h n * M * (K + K))) atTop (𝓝 0) := by
    have := (((hh₀.const_mul (1 + δ)).mul_const M).mul_const (K + K)).const_mul K
    simpa only [mul_zero, zero_mul] using this
  filter_upwards [hev, hsmall.eventually (eventually_le_nhds (half_pos hε)),
    hh₀.eventually (eventually_lt_nhds (Real.exp_pos (-1)))] with n hn hn₁ hn₂
  let H := carrierScale (h n) δ
  let N (t : ℝ) := max 1 (Real.log (1 / H t))
  let θ (t : ℝ) := 1 / (δ * H t)
  have hH (t : ℝ) : 0 < H t := scale_pos (hh n) δ t
  have hHle (t : ℝ) (ht : 0 ≤ t) : H t ≤ h n := (carrierScale_mem_Icc (hh n).le hδ.le ht).2
  have hHc : Continuous H := scale_continuous (h n) δ
  have hN (t : ℝ) : 0 < N t := zero_lt_one.trans_le (le_max_left 1 _)
  have hHd (t : ℝ) : HasDerivAt H (-δ * H t) t := by
    refine ((((hasDerivAt_id t).const_mul (-δ)).exp).const_mul (h n)).congr_deriv ?_
    change h n * (Real.exp (-δ * t) * (-δ * 1)) = -δ * (h n * Real.exp (-δ * t))
    ring
  have hθd (t : ℝ) : HasDerivAt θ (H t)⁻¹ t := by
    have h₁ := ((hHd t).const_mul δ).inv (mul_pos hδ (hH t)).ne'
    have he : θ = fun t ↦ (δ * H t)⁻¹ := funext fun t ↦ one_div _
    rw [he]
    refine h₁.congr_deriv ?_
    have := (hH t).ne'
    field_simp
  have hθc : Continuous θ := continuous_iff_continuousAt.mpr fun t ↦ (hθd t).continuousAt
  choose A A' hA hAb hAd using fun i j ↦ hquant i j phase hpA hpd (h n) (hh n)
  have hIcc : uIcc 0 (τ n) = Icc 0 (τ n) := uIcc_of_le (hτ n)
  have hAd' (i j : Fin 2) (t : ℝ) (ht : t ∈ Icc 0 (τ n)) :
      HasDerivAt (A i j) (A' i j t) t ∧ ContinuousAt (A' i j) t :=
    hAd i j t ((hHle t ht.1).trans_lt hn₂)
  let W (S : ℝ → CMat) (t : ℝ) : PairOp := slotCovMatrixOp fun i j ↦ S (θ t) i j • A i j t
  have hWrep (S : ℝ → CMat) (t : ℝ) : SlotCovRepresents (slotCovEval B χ₁ ρ₂
      (slotCovWeightSymbol φ s (S (θ t))) (phase t) (H t) (N t)) (W S t) := by
    refine slotCovRepresents_matrixOp fun i j u ↦ ?_
    have he (ξ : Space) : slotCovEval B χ₁ ρ₂ (slotCovWeightSymbol φ s (S (θ t))) (phase t) (H t)
        (N t) i j ξ = fun y ↦ S (θ t) i j *
          compactWeylTestWithDirection B χ₁ ρ₂ (q i j) (phase t) (H t) (N t) ξ y := by
      funext y
      change ρ₂ ξ * (χ₁ y * slotCovWeightSymbol φ s (S (θ t)) _ i j) = S (θ t) i j *
        (ρ₂ ξ * (χ₁ y * slotCovWeightSymbol φ s (Matrix.of fun _ _ ↦ 1) _ i j))
      rw [slotCovWeightSymbol_apply φ s (S (θ t))]
      ring
    simp only [he]
    filter_upwards [Lp.coeFn_smul (S (θ t) i j) (A i j t u), hA i j t u] with x h₁ h₂
    rw [smul_apply, h₁, Pi.smul_apply, h₂, smul_eq_mul]
    exact (weylFourierOp_slotCov_const_mul _ _ _ x).symm
  -- the slot symbol
  have hLex (t : ℝ) : ∃ L : PairOp, SlotCovRepresents (slotCovEval B χ₁ ρ₂
      (fun x ↦ vanishCloseGapSymbol V g s φ R (vanishCloseGapAngle δ (h n) t, x))
      (phase t) (H t) (N t)) L := by
    choose G hG using fun i j ↦ (slotCovTest_compactWeylTestWithDirection (p := phase t) hc
      (hEll _ (hpA t)) hB hχ₁s hχ₁c (contDiff_vanishCloseGapSymbol_apply (V := V) hg hg₀ hs hs₀ hφ
        ha hb hφs R (vanishCloseGapAngle δ (h n) t) i j) hρ₂s zero_lt_one hlo hhi
        (hH t).le (hN t)).exists_op
    exact ⟨slotCovMatrixOp G, slotCovRepresents_matrixOp hG⟩
  choose L hL using hLex
  obtain ⟨w, hw₂, hw, he₂, hen⟩ := hn (W R) (W (deriv R)) L (hWrep R) (hWrep (deriv R)) hL
  let μ : Measure ℝ := volume.restrict (Ioc 0 (τ n))
  have : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ]
    exact measure_Ioc_lt_top⟩
  have hmem {f : ℝ → Pair} (hf : ContinuousOn f (Icc 0 (τ n))) : MemLp f 2 μ := by
    obtain ⟨E, hE⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
    exact MemLp.of_bound ((hf.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) E
      ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦ hE t (Ioc_subset_Icc_self ht))
  have hUc : ContinuousOn (U n) (Icc 0 (τ n)) := fun t ht ↦
    (hUd n t ht).continuousAt.continuousWithinAt
  have hWc {S : ℝ → CMat} (hS : ∀ i j, Continuous fun t ↦ S t i j) :
      ContinuousOn (W S) (Icc 0 (τ n)) := fun t ht ↦
    (slotCovMatrixOp.continuous.continuousAt.comp (f := fun t i j ↦ S (θ t) i j • A i j t)
      (continuousAt_pi.mpr fun i ↦ continuousAt_pi.mpr fun j ↦
        ((hS i j).comp hθc).continuousAt.smul (hAd' i j t ht).1.continuousAt)).continuousWithinAt
  have hRc (i j : Fin 2) : Continuous fun t ↦ R t i j := (hRe i j).continuous
  have hR'e (i j : Fin 2) : (fun t ↦ deriv R t i j) = deriv fun s ↦ R s i j :=
    funext fun t ↦ (slotCov_deriv_apply hR t i j).deriv.symm
  have hR'c (i j : Fin 2) : Continuous fun t ↦ deriv R t i j := by
    rw [hR'e]
    exact (hRe i j).continuous_deriv (by simp)
  have hTU : MemLp (fun t ↦ W (deriv R) t (U n t)) 2 μ := hmem ((hWc hR'c).clm_apply hUc)
  have hQv : MemLp (fun t ↦ W R t (v n t)) 2 μ := by
    obtain ⟨E, hE⟩ := isCompact_Icc.exists_bound_of_continuousOn (hWc hRc)
    refine (hv₂ n).of_le_mul (c := E) ?_ ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
      ((W R t).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hE t (Ioc_subset_Icc_self ht))
        (norm_nonneg _)))
    exact (ContinuousLinearMap.apply ℂ Pair).flip.aestronglyMeasurable_comp₂
      (((hWc hRc).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      (hv₂ n).aestronglyMeasurable
  have hl₂ : MemLp (fun t ↦ L t (U n t)) 2 μ := by
    refine (((hTU.add hw₂).add hQv).sub he₂).ae_eq (.of_forall fun t ↦ ?_)
    exact sub_sub_cancel _ _
  have hTe : W (deriv R) = fun t ↦ slotCovMatrixOp fun i j ↦
      deriv (fun s ↦ R s i j) (θ t) • A i j t := by
    funext t
    refine congrArg slotCovMatrixOp (funext₂ fun i j ↦ ?_)
    rw [show deriv R (θ t) i j = _ from congrFun (hR'e i j) (θ t)]
  have hbound := hmain (a := 0) (b := τ n) (h := h n) (δ := δ) (η := h n) (hτ n) (hh n) hδ.le
    (hh n).le (fun t ht ↦ hHle t ht.1.le) (θ := θ) (R := R) (A := A) (A' := A') (U := U n)
    (F := F n) (v := v n) (w := w) (l := fun t ↦ L t (U n t)) hθd
    (fun i j ↦ (hRe i j).of_le (by simp)) (fun t i j ↦ (hD i j t).trans (hDle i j))
    (fun i j t ht ↦ hAd' i j t (hIcc ▸ ht))
    (fun i j t ↦ ⟨(hAb i j t).1.trans (hCle i j), (hAb i j t).2.trans (hCle i j)⟩)
    (hU₀ n 0 fun h ↦ lt_irrefl _ h.1) (hU₀ n _ fun h ↦ lt_irrefl _ h.2)
    (fun t ht ↦ hUd n t (hIcc ▸ ht)) (hmem hUc) (hF₂ n) hl₂
    (fun t ht ↦ hw t (hIcc ▸ ht)) (by
        rw [hTe] at he₂
        exact he₂)
  -- the extraction pairing
  have hprobe := vanishCloseGapSymbol_probe hV hg hg₀ hs ha hb hφ hφs hR hper
  have hNm : Measurable N := measurable_const.max ((measurable_const.div hHc.measurable).log)
  have hpair := evaluatedFastWeylMatrixPairing_eq_integral_inner hc hEll hB hχs
    (hχK.trans ball_subset_closedBall) hρs'.continuous.measurable hρb'
    (vanishCloseGapSymbol_isHermitian V g s φ hR hherm) (fun k ↦ (hprobe k).1.measurable)
    (fun k ↦ (hprobe k).2.1) (fun k j _ ↦ ((hprobe k).2.2 j).continuousOn)
    (measurable_vanishCloseGapAngle δ (h n))
    (continuous_iff_continuousAt.mpr fun t ↦ (hpd t).continuousAt).measurable hpA hHc.measurable
    (fun t ↦ (hH t).le) hNm hN (hZ n) (hY n) (hZ₂ n) (hY₂ n) (hU n) hL
  change |evaluatedFastWeylMatrixPairing volume B (graphSourceCutoff ho (lt_add_one outer)) ρ
    (vanishCloseGapSymbol V g s φ R) (vanishCloseGapAngle δ (h n)) phase H N (Z n) (Y n)| ≤ ε
  rw [hpair]
  have hint : ∫ t, inner ℂ (U n t) (L t (U n t)) =
      ∫ t in (0 : ℝ)..τ n, inner ℂ (U n t) (L t (U n t)) := by
    rw [intervalIntegral.integral_of_le (hτ n)]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ ?_).symm
    rw [hU₀ n t fun h ↦ ht (Ioo_subset_Ioc_self h), inner_zero_left]
  rw [hint]
  refine hbound.trans ?_
  have hen' : lpNorm (fun t ↦ (slotCovMatrixOp fun i j ↦ deriv (fun s ↦ R s i j) (θ t) • A i j t)
      (U n t) + w t + W R t (v n t) - L t (U n t)) 2 μ ≤ ε' := by
    rw [hTe] at hen
    exact hen
  have hU₁ := (hK n).1
  have hF₁ := (hK n).2
  have hδ₁ : 0 ≤ (1 + δ) * h n * M := mul_nonneg (mul_nonneg (by linarith) (hh n).le) hM
  have hεK : K * ε' ≤ ε / 2 := by
    refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hK₀).trans ?_
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  calc
    _ ≤ K * (ε' + (1 + δ) * h n * M * (K + K)) :=
      mul_le_mul hU₁ (add_le_add hen' (mul_le_mul_of_nonneg_left (add_le_add hU₁ hF₁) hδ₁))
        (add_nonneg lpNorm_nonneg (mul_nonneg hδ₁ (add_nonneg lpNorm_nonneg lpNorm_nonneg))) hK₀
    _ ≤ ε := by
      rw [mul_add]
      linarith

end NLW
