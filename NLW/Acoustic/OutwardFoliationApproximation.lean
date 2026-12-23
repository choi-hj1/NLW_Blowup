module

public import NLW.Acoustic.OutwardFoliationFolding
import all NLW.Acoustic.TimeLineOutwardContJetMul
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Approximate outward solutions with uniform bounds

Lemma 6.5 and Theorem 3(ii), continuation across the light cone. Let `m ≥ 1`. The coefficients are
smooth, with symmetric principal part and with derivatives through order `max m 1` bounded by `M`
for `‖y‖ ≤ R`. On the outer annulus `r < ‖y‖ < R'`, where `r < t₀ < R < R'`, the coefficients and
their first derivatives (orders zero and one) are also bounded by `M`, the spheres are uniformly
spacelike and the energy form is uniformly coercive, both with constant `μ > 0`. The source is
smooth, vanishes for `‖y‖ ≤ t₀`, and its derivatives through order `m` are bounded and square
integrable for `‖y‖ < R`. Then for each time `T`, radius `R₀ < R` and error `η > 0` a folding scale
`N` can be selected, arbitrarily large, such that the problem with folded time has a solution
vanishing for `‖y‖ ≤ t₀`, the folded source is within `η` of the source up to time `T`, and the
squared `L²` norm of each derivative of the solution through order `m + 1` on the box of size `T`
and `R₀` is bounded by `C (S + η)`, where `S` is the sum of the squared `L²` norms of the
derivatives of the source through order `m`. The constant `C` depends only on `m`, `M`, `μ` and `R`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "∂" => spacetimeBasisPartial
local notation "D" => timeLineOutwardContWordDeriv
local notation "Ω[" R "]" => SProd.sprod (Set.univ : Set ℝ) (Metric.ball (0 : Space) R)

/-- The pointwise conditions on the coefficients at a point: bounds of the
derivatives, the spacelike condition and the positivity of the energy form. -/
@[expose] def OutwardFoliationRegular (m : ℕ) (M μ : ℝ) (a : Fin 4 → Fin 4 → ST → ℝ)
    (b : Fin 4 → ST → ℝ) (c : ST → ℝ) (z : ST) : Prop :=
  (∀ v : List (Fin 4), v.length ≤ max m 1 →
    (∀ i j, |D v (a i j) z| ≤ M) ∧ (∀ i, |D v (b i) z| ≤ M) ∧ |D v c z| ≤ M) ∧
  (∑ i, ∑ j, a i j z * outwardFoliationCovector i z * outwardFoliationCovector j z ≤ -μ) ∧
  ∀ p : Fin 4 → ℝ, μ * ∑ i, p i ^ 2 ≤
    2 * (∑ i, ∑ j, a i j z * outwardFoliationCovector i z * p j) ^ 2 -
      (∑ i, ∑ j, a i j z * outwardFoliationCovector i z * outwardFoliationCovector j z) *
        ∑ i, ∑ j, a i j z * p i * p j

/-- A nonincreasing cutoff equal to one up to `r₀` and to zero from `r₁`. -/
private theorem exists_outwardFoliation_cutoff {r₀ r₁ : ℝ} (h : r₀ < r₁) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ 1 χ ∧ (∀ r, 0 ≤ χ r) ∧ (∀ r, χ r ≤ 1) ∧ (∀ r, deriv χ r ≤ 0) ∧
      (∀ r ≤ r₀, χ r = 1) ∧ ∀ r, r₁ ≤ r → χ r = 0 := by
  have hd : 0 < r₁ - r₀ := sub_pos.mpr h
  have hanti : Antitone fun r : ℝ ↦ Real.smoothTransition ((r₁ - r) / (r₁ - r₀)) :=
    fun x y hxy ↦ Real.smoothTransition.monotone
      (div_le_div_of_nonneg_right (by linarith) hd.le)
  refine ⟨fun r ↦ Real.smoothTransition ((r₁ - r) / (r₁ - r₀)),
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _),
    fun r ↦ Real.smoothTransition.nonneg _, fun r ↦ Real.smoothTransition.le_one _,
    fun r ↦ hanti.deriv_nonpos, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · exact Real.smoothTransition.one_of_one_le ((one_le_div hd).mpr (by linarith))
  · exact Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)

private theorem outwardFoliation_sq_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℝ) {x K : ℝ}
    (h : |x| ≤ K * ∑ i ∈ s, |f i|) : x ^ 2 ≤ K ^ 2 * s.card * ∑ i ∈ s, f i ^ 2 := by
  have h₁ : x ^ 2 ≤ (K * ∑ i ∈ s, |f i|) ^ 2 := by
    rw [← sq_abs x]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have h₂ := Finset.sum_mul_sq_le_sq_mul_sq s (fun _ ↦ (1 : ℝ)) fun i ↦ |f i|
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at h₂
  rw [mul_pow] at h₁
  calc x ^ 2 ≤ K ^ 2 * (∑ i ∈ s, |f i|) ^ 2 := h₁
    _ ≤ K ^ 2 * (s.card * ∑ i ∈ s, f i ^ 2) := mul_le_mul_of_nonneg_left h₂ (sq_nonneg _)
    _ = _ := by ring

/-- As the folding scale grows, the weighted square integral of a derivative of
the folded source is bounded by the square integrals of the source. -/
private theorem outwardFoliation_folded_source_le (l : List (Fin 4)) {K : ℝ}
    (hK : ∀ N : ℝ, 1 ≤ N → ∀ g : ST → ℝ, ContDiff ℝ ∞ g → ∀ z : ST,
      |D l (fun z ↦ g (outwardFoliationFold N z)) z| ≤
        K * ∑ w ∈ outwardFoliationWords l.length, |D w g (outwardFoliationFold N z)|)
    {R ε : ℝ} (hε : 0 < ε) {χ : ℝ → ℝ} (hχ : Continuous χ) (hχ0 : ∀ r, 0 ≤ χ r)
    (hχ1 : ∀ r, χ r ≤ 1) (hχR : ∀ r, R ^ 2 ≤ r → χ r = 0) (hR : 0 < R) {g : ST → ℝ}
    (hg : ContDiff ℝ ∞ g)
    (hgb : ∀ w : List (Fin 4), w.length ≤ l.length → ∃ B, ∀ z : ST, ‖z.2‖ < R → |D w g z| ≤ B)
    (hgi : ∀ w : List (Fin 4), w.length ≤ l.length →
      IntegrableOn (fun z ↦ D w g z ^ 2) (Ω[R])) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N in atTop, ∫ z : ST, outwardFoliationTimeWeight ε z.1 * χ (‖z.2‖ ^ 2) *
        D l (fun z ↦ g (outwardFoliationFold N z)) z ^ 2 ≤
      K ^ 2 * (outwardFoliationWords l.length).card *
        ∑ w ∈ outwardFoliationWords l.length, (∫ z in Ω[R], D w g z ^ 2) + η := by
  set W := outwardFoliationWords l.length with hW
  set L : ℝ := K ^ 2 * W.card with hL
  have hL0 : 0 ≤ L := by positivity
  have hinf (n : ℕ) : ((n : ℕ) : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top
  have hwg (w : List (Fin 4)) {f : ST → ℝ} (hf : ContDiff ℝ ∞ f) : Continuous (D w f) :=
    (contDiff_outwardFoliation_word (n := 0) w (hf.of_le (hinf _))).continuous
  let κ : ST → ℝ := fun z ↦ outwardFoliationTimeWeight ε z.1 * χ (‖z.2‖ ^ 2)
  have hκc : Continuous κ :=
    ((contDiff_outwardFoliationTimeWeight ε (n := 0)).continuous.comp continuous_fst).mul
      (hχ.comp (by fun_prop))
  have hκ0 (z) : 0 ≤ κ z := mul_nonneg (outwardFoliationTimeWeight_pos _ _).le (hχ0 _)
  have hκw (z) : κ z ≤ outwardFoliationTimeWeight ε z.1 :=
    mul_le_of_le_one_right (outwardFoliationTimeWeight_pos _ _).le (hχ1 _)
  have hκR (z : ST) (hz : R ≤ ‖z.2‖) : κ z = 0 := by
    change _ * χ (‖z.2‖ ^ 2) = 0
    rw [hχR _ (pow_le_pow_left₀ hR.le hz 2), mul_zero]
  choose B hB using fun w : W ↦ hgb w.1 (mem_outwardFoliationWords.mp w.2)
  let A : ℝ := L * ∑ w : W, B w ^ 2
  have hA0 : 0 ≤ A := mul_nonneg hL0 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsum (z : ST) (hz : ‖z.2‖ < R) : L * ∑ w ∈ W, D w g z ^ 2 ≤ A := by
    refine mul_le_mul_of_nonneg_left ?_ hL0
    rw [← Finset.sum_coe_sort W fun w ↦ D w g z ^ 2]
    exact Finset.sum_le_sum fun w _ ↦ by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hB w z hz) 2
  let F (N : ℝ) : ST → ℝ := fun z ↦ κ z * (L * ∑ w ∈ W, D w g (outwardFoliationFold N z) ^ 2)
  let F₀ : ST → ℝ := fun z ↦ κ z * (L * ∑ w ∈ W, D w g z ^ 2)
  have hsc : Continuous fun z ↦ L * ∑ w ∈ W, D w g z ^ 2 :=
    continuous_const.mul (continuous_finsetSum _ fun w _ ↦ (hwg w hg).pow 2)
  have hFc (N) : Continuous (F N) :=
    hκc.mul (hsc.comp (contDiff_outwardFoliationFold N (n := 0)).continuous)
  let G : ST → ℝ := (Ω[R]).indicator fun z ↦ A * outwardFoliationTimeWeight ε z.1
  have hΩm : MeasurableSet (Ω[R]) := MeasurableSet.univ.prod Metric.isOpen_ball.measurableSet
  have hG : Integrable G := by
    refine integrable_of_outwardFoliationTimeWeight (R := R) (B := A) hε.ne' ?_ (fun z _ ↦ ?_)
      fun z hz ↦ ?_
    · exact ((continuous_const.mul ((contDiff_outwardFoliationTimeWeight ε
        (n := 0)).continuous.comp continuous_fst)).aestronglyMeasurable).indicator hΩm
    · have h0 : 0 ≤ A * outwardFoliationTimeWeight ε z.1 :=
        mul_nonneg hA0 (outwardFoliationTimeWeight_pos _ _).le
      by_cases hz : z ∈ Ω[R]
      · rw [show G z = _ from indicator_of_mem hz _, abs_of_nonneg h0]
      · rw [show G z = _ from indicator_of_notMem hz _, abs_zero]; exact h0
    · have hz' : z ∉ Ω[R] := fun h ↦ absurd (mem_ball_zero_iff.mp h.2) (not_lt.mpr hz.le)
      exact indicator_of_notMem hz' _
  have hdom (f : ST → ℝ) (z : ST) (hf0 : 0 ≤ f z) (hf : ‖z.2‖ < R → f z ≤ A) :
      ‖κ z * f z‖ ≤ G z := by
    rw [Real.norm_of_nonneg (mul_nonneg (hκ0 z) hf0)]
    by_cases hz : ‖z.2‖ < R
    · have hz' : z ∈ Ω[R] := ⟨mem_univ _, mem_ball_zero_iff.mpr hz⟩
      rw [show G z = _ from indicator_of_mem hz' _, mul_comm A]
      exact mul_le_mul (hκw z) (hf hz) hf0 (outwardFoliationTimeWeight_pos _ _).le
    · have hz' : z ∉ Ω[R] := fun h ↦ hz (mem_ball_zero_iff.mp h.2)
      rw [show G z = _ from indicator_of_notMem hz' _, hκR z (not_lt.mp hz), zero_mul]
  have hs0 (z) : 0 ≤ L * ∑ w ∈ W, D w g z ^ 2 :=
    mul_nonneg hL0 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hlim : Tendsto (fun N ↦ ∫ z, F N z) atTop (𝓝 (∫ z, F₀ z)) := by
    refine tendsto_integral_filter_of_dominated_convergence G
      (.of_forall fun N ↦ (hFc N).aestronglyMeasurable)
      (.of_forall fun N ↦ .of_forall fun z ↦ hdom
        (fun z ↦ L * ∑ w ∈ W, D w g (outwardFoliationFold N z) ^ 2) z
        (hs0 (outwardFoliationFold N z)) (hsum (outwardFoliationFold N z))) hG
      (.of_forall fun z ↦ ?_)
    exact tendsto_const_nhds.mul ((hsc.tendsto z).comp (tendsto_outwardFoliationFold z))
  have hF₀ : ∫ z, F₀ z ≤ L * ∑ w ∈ W, ∫ z in Ω[R], D w g z ^ 2 := by
    have i₁ : IntegrableOn (fun z ↦ L * ∑ w ∈ W, D w g z ^ 2) (Ω[R]) :=
      (integrable_finsetSum W fun w hw ↦ hgi w (mem_outwardFoliationWords.mp hw)).const_mul L
    have h₁ : ∫ z, F₀ z ≤ ∫ z, (Ω[R]).indicator (fun z ↦ L * ∑ w ∈ W, D w g z ^ 2) z := by
      refine integral_mono (hG.mono' (hκc.mul hsc).aestronglyMeasurable
        (.of_forall fun z ↦ hdom (fun z ↦ L * ∑ w ∈ W, D w g z ^ 2) z (hs0 z) (hsum z)))
        ((integrable_indicator_iff hΩm).mpr i₁) fun z ↦ ?_
      change κ z * _ ≤ _
      by_cases hz : ‖z.2‖ < R
      · have hz' : z ∈ Ω[R] := ⟨mem_univ _, mem_ball_zero_iff.mpr hz⟩
        rw [indicator_of_mem hz']
        exact mul_le_of_le_one_left (hs0 z)
          ((hκw z).trans (outwardFoliationTimeWeight_le_one _ _))
      · have hz' : z ∉ Ω[R] := fun h ↦ hz (mem_ball_zero_iff.mp h.2)
        rw [indicator_of_notMem hz', hκR z (not_lt.mp hz), zero_mul]
    rw [integral_indicator hΩm, integral_const_mul,
      integral_finsetSum W fun w hw ↦ hgi w (mem_outwardFoliationWords.mp hw)] at h₁
    exact h₁
  filter_upwards [hlim.eventually_lt_const (lt_add_of_pos_right _ hη), eventually_ge_atTop 1]
    with N hN hN1
  refine le_trans ?_ (hN.le.trans (add_le_add_left hF₀ η))
  have hgN : ContDiff ℝ ∞ fun z ↦ g (outwardFoliationFold N z) :=
    hg.comp (contDiff_outwardFoliationFold N)
  have hpt (z : ST) : κ z * D l (fun z ↦ g (outwardFoliationFold N z)) z ^ 2 ≤ F N z :=
    mul_le_mul_of_nonneg_left (outwardFoliation_sq_sum_le W _ (hK N hN1 g hg z)) (hκ0 z)
  have hFi : Integrable (F N) := hG.mono' (hFc N).aestronglyMeasurable (.of_forall fun z ↦ hdom
    (fun z ↦ L * ∑ w ∈ W, D w g (outwardFoliationFold N z) ^ 2) z
    (hs0 (outwardFoliationFold N z)) (hsum (outwardFoliationFold N z)))
  refine integral_mono (hFi.mono' (hκc.mul ((hwg l hgN).pow 2)).aestronglyMeasurable
    (.of_forall fun z ↦ ?_)) hFi hpt
  rw [Real.norm_of_nonneg (mul_nonneg (hκ0 z) (sq_nonneg _))]
  exact hpt z

/-- Lemma 6.5 and Theorem 3(ii), continuation across the light cone: approximate outward solutions
with uniform bounds. The constant `C = C(m, M, μ, R)` depends only on the order, the coefficient
bounds, the spacelike constant and the radius `R`; it is uniform over observation boxes and the
selected folding scale. -/
theorem exists_outwardFoliation_approximate_solution {m : ℕ} (hm : 1 ≤ m) {M R μ : ℝ}
    (hM : 1 ≤ M) (hR : 0 < R) (hμ : 0 < μ) :
    ∃ C ≥ (0 : ℝ), ∀ (a : Fin 4 → Fin 4 → ST → ℝ) (b : Fin 4 → ST → ℝ) (c g : ST → ℝ)
      (r t₀ R' : ℝ), 0 ≤ r → r < t₀ → t₀ < R → R < R' →
      (∀ i j, ContDiff ℝ ∞ (a i j)) → (∀ i, ContDiff ℝ ∞ (b i)) → ContDiff ℝ ∞ c →
      (∀ i j z, a i j z = a j i z) →
      (∀ v : List (Fin 4), v.length ≤ max m 1 → ∀ z : ST, ‖z.2‖ ≤ R →
        (∀ i j, |D v (a i j) z| ≤ M) ∧ (∀ i, |D v (b i) z| ≤ M) ∧ |D v c z| ≤ M) →
      (∀ z : ST, r < ‖z.2‖ → ‖z.2‖ < R' → OutwardFoliationRegular 0 M μ a b c z) →
      ContDiff ℝ ∞ g → (∀ z : ST, ‖z.2‖ ≤ t₀ → g z = 0) →
      (∀ w : List (Fin 4), w.length ≤ m → ∃ B, ∀ z : ST, ‖z.2‖ < R → |D w g z| ≤ B) →
      (∀ w : List (Fin 4), w.length ≤ m → IntegrableOn (fun z ↦ D w g z ^ 2) (Ω[R])) →
      ∀ (T R₀ η N₀ : ℝ), 0 < T → 0 < R₀ → R₀ < R → 0 < η →
      ∃ (N : ℝ) (u : ST → ℝ), N₀ ≤ N ∧ T ≤ N ∧ 1 ≤ N ∧ ContDiff ℝ (m + 2 : ℕ) u ∧
        (∀ z : ST, ‖z.2‖ ≤ t₀ → u z = 0) ∧
        (∀ z : ST, ‖z.2‖ < R →
          outwardFoliationOperator (fun i j z ↦ a i j (outwardFoliationFold N z))
            (fun i z ↦ b i (outwardFoliationFold N z)) (fun z ↦ c (outwardFoliationFold N z)) u z =
            g (outwardFoliationFold N z)) ∧
        (∀ z : ST, |z.1| ≤ T → ‖z.2‖ < R → |g (outwardFoliationFold N z) - g z| ≤ η) ∧
        ∀ v : List (Fin 4), v.length ≤ m + 1 →
          ∫ z in Icc (-T) T ×ˢ Metric.closedBall (0 : Space) R₀, D v u z ^ 2 ≤
            C * (∑ w ∈ outwardFoliationWords m, (∫ z in Ω[R], D w g z ^ 2) + η) := by
  classical
  choose K hK0 hK using exists_outwardFoliation_fold_bound
  let W := outwardFoliationWords m
  let K₁ : ℝ := ∑ v ∈ outwardFoliationWords (max m 1), K v * (outwardFoliationWords v.length).card
  have hK₁ (v : List (Fin 4)) (hv : v.length ≤ max m 1) :
      K v * (outwardFoliationWords v.length).card ≤ K₁ :=
    Finset.single_le_sum (f := fun v ↦ K v * ((outwardFoliationWords v.length).card : ℝ))
      (fun v _ ↦ mul_nonneg (hK0 v) (Nat.cast_nonneg _)) (mem_outwardFoliationWords.mpr hv)
  have hK₁0 : 0 ≤ K₁ := Finset.sum_nonneg fun v _ ↦ mul_nonneg (hK0 v) (Nat.cast_nonneg _)
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  let M' : ℝ := max 1 (K₁ * M)
  obtain ⟨C₀, hC₀, hen⟩ := exists_outwardFoliation_higher_energy m (M := M') (le_max_left _ _) hR hμ
  let K₂ : ℝ := ∑ l ∈ W, K l ^ 2 * (outwardFoliationWords l.length).card
  have hK₂0 : 0 ≤ K₂ := Finset.sum_nonneg fun l _ ↦ by positivity
  refine ⟨2 * C₀ * (K₂ + W.card), by positivity, ?_⟩
  intro a b c g r t₀ R' hr hrt htR hRR' ha hb hc hsymm hbd hreg hg hg0 hgb hgi T R₀ η N₀ hT hR₀ hR₀R hη
  have ht₀ : 0 < t₀ := hr.trans_lt hrt
  have hinf (n : ℕ) : ((n : ℕ) : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top
  -- the weights
  let ε : ℝ := min 1 T⁻¹
  have hε : 0 < ε := lt_min one_pos (inv_pos.mpr hT)
  have hε₁ : ε ≤ 1 := min_le_left _ _
  have hεT : ε * T ≤ 1 := (mul_le_mul_of_nonneg_right (min_le_right _ _) hT.le).trans_eq
    (inv_mul_cancel₀ hT.ne')
  obtain ⟨χ, hχ, hχ0, hχ1, hχd, hχ₁, hχR⟩ := exists_outwardFoliation_cutoff
    (pow_lt_pow_left₀ hR₀R hR₀.le two_ne_zero)
  -- the folding scale
  obtain ⟨B₁, hB₁⟩ := hgb [0] (by simpa using hm)
  have hsmall : ∀ᶠ N in atTop, |B₁| * (T ^ 2 / N) ≤ η := by
    have h : Tendsto (fun N : ℝ ↦ |B₁| * (T ^ 2 / N)) atTop (𝓝 (|B₁| * 0)) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.div_atTop tendsto_id)
    rw [mul_zero] at h
    exact h.eventually_le_const hη
  have hsrc : ∀ᶠ N in atTop, ∀ l ∈ W, ∫ z : ST, outwardFoliationTimeWeight ε z.1 *
      χ (‖z.2‖ ^ 2) * D l (fun z ↦ g (outwardFoliationFold N z)) z ^ 2 ≤
        K l ^ 2 * (outwardFoliationWords l.length).card *
          ∑ w ∈ outwardFoliationWords l.length, (∫ z in Ω[R], D w g z ^ 2) + η := by
    refine (Filter.eventually_all_finset W).mpr fun l hl ↦ ?_
    have hl' : l.length ≤ m := mem_outwardFoliationWords.mp hl
    exact outwardFoliation_folded_source_le l (hK l) hε hχ.continuous hχ0 hχ1 hχR hR hg
      (fun w hw ↦ hgb w (hw.trans hl')) (fun w hw ↦ hgi w (hw.trans hl')) hη
  obtain ⟨N, hNs, hNsrc, hN₀, hNT, hN1⟩ := (hsmall.and (hsrc.and ((eventually_ge_atTop N₀).and
    ((eventually_ge_atTop T).and (eventually_ge_atTop 1))))).exists
  have hN0 : 0 < N := zero_lt_one.trans_le hN1
  obtain ⟨t', ht', ht'R'⟩ := exists_between hRR'
  obtain ⟨u, hu, hu0, hub, hueq⟩ := exists_outwardFoliation_folded_solution (m + 2) hr hrt
    (htR.trans ht') ht'R' hN0 ha hb hc hg hsymm (fun z hz₁ hz₂ ↦ by
      obtain ⟨-, h₁, h₂⟩ := hreg z hz₁ hz₂
      refine ⟨h₁.trans_lt (neg_lt_zero.mpr hμ), fun p hp ↦ lt_of_lt_of_le ?_ (h₂ p)⟩
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hp
      have hi' : p i ≠ 0 := hi
      exact mul_pos hμ (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
        ⟨i, Finset.mem_univ i, by positivity⟩)) hg0
  -- the folded coefficients satisfy the hypotheses of the energy estimate
  have hfold {f : ST → ℝ} (hf : ContDiff ℝ ∞ f) :
      ContDiff ℝ ∞ fun z ↦ f (outwardFoliationFold N z) :=
    hf.comp (contDiff_outwardFoliationFold N)
  have hfb {f : ST → ℝ} (hf : ContDiff ℝ ∞ f)
      (h : ∀ v : List (Fin 4), v.length ≤ max m 1 → ∀ z : ST, ‖z.2‖ ≤ R → |D v f z| ≤ M)
      (v : List (Fin 4)) (hv : v.length ≤ max m 1) (z : ST) (hz : ‖z.2‖ ≤ R) :
      |D v (fun z ↦ f (outwardFoliationFold N z)) z| ≤ M' := by
    refine (hK v N hN1 f hf z).trans (le_trans ?_ (le_max_right _ _))
    have h₁ : ∑ w ∈ outwardFoliationWords v.length, |D w f (outwardFoliationFold N z)| ≤
        (outwardFoliationWords v.length).card * M := by
      refine (Finset.sum_le_card_nsmul _ _ M fun w hw ↦ ?_).trans_eq (nsmul_eq_mul _ _)
      exact h w ((mem_outwardFoliationWords.mp hw).trans hv) (outwardFoliationFold N z) hz
    calc _ ≤ K v * ((outwardFoliationWords v.length).card * M) :=
          mul_le_mul_of_nonneg_left h₁ (hK0 v)
      _ = K v * (outwardFoliationWords v.length).card * M := by ring
      _ ≤ K₁ * M := mul_le_mul_of_nonneg_right (hK₁ v hv) hM0
  have hba := fun i j v hv ↦ hfb (ha i j) (fun v hv z hz ↦ (hbd v hv z hz).1 i j) v hv
  have hbb := fun i v hv ↦ hfb (hb i) (fun v hv z hz ↦ (hbd v hv z hz).2.1 i) v hv
  have hbc := fun v hv ↦ hfb hc (fun v hv z hz ↦ (hbd v hv z hz).2.2) v hv
  -- the energy estimate
  have hgN := hfold hg
  have hgNb (v : List (Fin 4)) (hv : v.length ≤ m) :
      ∃ B, ∀ z : ST, ‖z.2‖ ≤ R → |D v (fun z ↦ g (outwardFoliationFold N z)) z| ≤ B := by
    have hc : Continuous fun z ↦ K v * ∑ w ∈ outwardFoliationWords v.length, |D w g z| :=
      continuous_const.mul (continuous_finsetSum _ fun w _ ↦
        (contDiff_outwardFoliation_word (n := 0) w (hg.of_le (hinf _))).continuous.abs)
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod (isCompact_closedBall (0 : Space) R) :
      IsCompact (Icc (-N) N ×ˢ Metric.closedBall (0 : Space) R)).exists_bound_of_continuousOn
        hc.continuousOn
    refine ⟨B, fun z hz ↦ (hK v N hN1 g hg z).trans ((le_abs_self _).trans
      (hB (outwardFoliationFold N z) ⟨abs_le.mp ?_, mem_closedBall_zero_iff.mpr hz⟩))⟩
    change |N * Real.sin (z.1 / N)| ≤ N
    rw [abs_mul, abs_of_pos hN0]
    exact mul_le_of_le_one_right hN0.le (Real.abs_sin_le_one _)
  have key := hen (fun i j z ↦ a i j (outwardFoliationFold N z))
    (fun i z ↦ b i (outwardFoliationFold N z)) (fun z ↦ c (outwardFoliationFold N z)) t₀
    (fun i j ↦ hfold (ha i j)) (fun i ↦ hfold (hb i)) (hfold hc)
    (fun i j z ↦ hsymm i j _)
    (fun i j ↦ ⟨(hfold (ha i j)).of_le (by exact_mod_cast hinf 1), M', fun z hz ↦
      ⟨hba i j [] (by simp) z hz, fun k ↦ hba i j [k] (by simp) z hz⟩⟩)
    (fun z hz₁ hz₂ ↦ ⟨fun v hv ↦ ⟨fun i j ↦ hba i j v hv z hz₂, fun i ↦ hbb i v hv z hz₂,
      hbc v hv z hz₂⟩, (hreg (outwardFoliationFold N z) (hrt.trans_le hz₁)
        (hz₂.trans_lt hRR')).2⟩)
    ε χ hε hε₁ hχ hχ0 hχd hχR u (fun z ↦ g (outwardFoliationFold N z)) hu (hgN.of_le (hinf m))
    (fun v hv ↦ hub v hv R) hgNb (fun z hz ↦ hu0 z hz.le) (fun z hz ↦ hueq z (hz.trans ht'))
  refine ⟨N, u, hN₀, hNT, hN1, hu, hu0, fun z hz ↦ hueq z (hz.trans ht'), fun z hz₁ hz₂ ↦ ?_,
    fun v hv ↦ ?_⟩
  · have h := abs_comp_outwardFoliationFold_sub_le hN0 (hg.of_le (by exact_mod_cast hinf 1))
      (z := z) (B := |B₁|) (fun t ↦ (hB₁ (t, z.2) hz₂).trans (le_abs_self _)) (hz₁.trans hNT)
    refine h.trans (le_trans ?_ hNs)
    have : z.1 ^ 2 ≤ T ^ 2 := by
      rw [← sq_abs z.1]
      exact pow_le_pow_left₀ (abs_nonneg _) hz₁ 2
    gcongr
  -- from the weighted integral to the box
  set S := ∑ w ∈ W, ∫ z in Ω[R], D w g z ^ 2 with hS
  have hI0 (w : List (Fin 4)) : 0 ≤ ∫ z in Ω[R], D w g z ^ 2 :=
    integral_nonneg fun z ↦ sq_nonneg _
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun w _ ↦ hI0 w
  have hright : ∑ l ∈ W, ∫ z : ST, outwardFoliationTimeWeight ε z.1 * χ (‖z.2‖ ^ 2) *
      D l (fun z ↦ g (outwardFoliationFold N z)) z ^ 2 ≤ (K₂ + W.card) * (S + η) := by
    have h₁ : ∀ l ∈ W, ∫ z : ST, outwardFoliationTimeWeight ε z.1 * χ (‖z.2‖ ^ 2) *
        D l (fun z ↦ g (outwardFoliationFold N z)) z ^ 2 ≤
          K l ^ 2 * (outwardFoliationWords l.length).card * S + η := by
      intro l hl
      refine (hNsrc l hl).trans (add_le_add_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) η)
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun w hw ↦ mem_outwardFoliationWords.mpr
        ((mem_outwardFoliationWords.mp hw).trans (mem_outwardFoliationWords.mp hl)))
          fun w _ _ ↦ hI0 w
    refine (Finset.sum_le_sum h₁).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
    have h₂ : 0 ≤ K₂ * η := by positivity
    have h₃ : 0 ≤ (W.card : ℝ) * S := by positivity
    change K₂ * S + W.card * η ≤ _
    linarith
  have h := (key v hv).trans (mul_le_mul_of_nonneg_left hright hC₀)
  let X : Set ST := Icc (-T) T ×ˢ Metric.closedBall (0 : Space) R₀
  have hXc : IsCompact X := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hcv : Continuous (D v u) := (contDiff_outwardFoliation_word (n := 0) v
    (hu.of_le (by exact_mod_cast (show 0 + v.length ≤ m + 2 by omega)))).continuous
  obtain ⟨Bv, hBv⟩ := hub v (by omega) R
  have hκi : Integrable fun z : ST ↦ outwardFoliationTimeWeight ε z.1 * χ (‖z.2‖ ^ 2) *
      D v u z ^ 2 := by
    refine integrable_of_outwardFoliationTimeWeight (R := R) (B := Bv ^ 2) hε.ne'
      ((((contDiff_outwardFoliationTimeWeight ε (n := 0)).continuous.comp continuous_fst).mul
        (hχ.continuous.comp (by fun_prop))).mul (hcv.pow 2)).aestronglyMeasurable
      (fun z hz ↦ ?_) fun z hz ↦ ?_
    · have hw := outwardFoliationTimeWeight_pos ε z.1
      rw [abs_of_nonneg (mul_nonneg (mul_nonneg hw.le (hχ0 _)) (sq_nonneg _)), mul_comm (Bv ^ 2)]
      refine mul_le_mul (mul_le_of_le_one_right hw.le (hχ1 _)) ?_ (sq_nonneg _) hw.le
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hBv z hz) 2
    · rw [hχR _ (pow_le_pow_left₀ hR.le hz.le 2), mul_zero, zero_mul]
  have hbox : ∫ z in X, D v u z ^ 2 ≤ 2 * ∫ z : ST, outwardFoliationTimeWeight ε z.1 *
      χ (‖z.2‖ ^ 2) * D v u z ^ 2 := by
    rw [← integral_const_mul]
    refine le_trans ?_ (setIntegral_le_integral (s := X) (hκi.const_mul 2) (.of_forall fun z ↦
      mul_nonneg two_pos.le (mul_nonneg (mul_nonneg (outwardFoliationTimeWeight_pos _ _).le
        (hχ0 _)) (sq_nonneg _))))
    refine setIntegral_mono_on ((hcv.pow 2).continuousOn.integrableOn_compact hXc)
      (hκi.const_mul 2).integrableOn hXc.measurableSet fun z hz ↦ ?_
    have hz₂ : ‖z.2‖ ≤ R₀ := by simpa using hz.2
    have hone : χ (‖z.2‖ ^ 2) = 1 := hχ₁ _ (pow_le_pow_left₀ (norm_nonneg _) hz₂ 2)
    have hw : 1 ≤ 2 * outwardFoliationTimeWeight ε z.1 := by
      have h₁ : |ε * z.1| ≤ 1 := by
        rw [abs_mul, abs_of_pos hε]
        exact (mul_le_mul_of_nonneg_left (abs_le.mpr hz.1) hε.le).trans hεT
      have h₂ : (ε * z.1) ^ 2 ≤ 1 := by
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) h₁
      rw [outwardFoliationTimeWeight, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      linarith
    rw [hone, mul_one, ← mul_assoc]
    exact le_mul_of_one_le_left (sq_nonneg _) hw
  calc ∫ z in X, D v u z ^ 2 ≤ 2 * (C₀ * ((K₂ + W.card) * (S + η))) :=
        hbox.trans (mul_le_mul_of_nonneg_left h two_pos.le)
    _ = _ := by ring

end NLW
