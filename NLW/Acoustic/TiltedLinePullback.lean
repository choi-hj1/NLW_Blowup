module

public import NLW.Acoustic.OutwardFoliationSmoothed
public import NLW.Acoustic.TiltedLineSource
public import NLW.Acoustic.TiltedLineStraight
import all NLW.Acoustic.OutwardFoliationWeak
import all NLW.Acoustic.TimeLineOutwardContJetMul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Change of variables in a weak solution on the time line

The continuation in the proof of Theorem 3(ii). A weak jet on the cylinder over a ball, vanishing
inside a sphere, is composed with a change of variables of the cylinder. The smooth approximations
of the jet are composed classically and their weak limit is taken, so no formula for the derivatives
of the composition is needed: the composition is a weak jet of the same order, and every second
order operator is transported by the classical chain rule. The zeroth entry of the new jet is
identified, almost everywhere, with the composition of the zeroth entry of the old one, by the
strong `L²` convergence of the composed approximations.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "D" => timeLineOutwardContWordDeriv
local notation "Q" => TubeJetIndex (Fin 4)
local notation "Ω[" R "]" => SProd.sprod (Set.univ : Set ℝ) (Metric.ball (0 : Space) R)
local notation "μ[" R "]" =>
  volume.restrict (SProd.sprod (Set.univ : Set ℝ) (Metric.ball (0 : Space) R))

private theorem tiltedLine_index_word {k : ℕ} (hk : 2 ≤ k) (q : Q) {u : ST → ℝ}
    (hu : ContDiff ℝ ∞ u) :
    D (outwardFoliationIndexWord (acousticTubeJetMultiIndex hk q)) u = D (acousticTubeWord q) u :=
  outwardFoliation_word_perm
    (List.perm_iff_count.mpr fun j ↦ count_outwardFoliationIndexWord _ j)
    (hu.of_le (by exact_mod_cast le_top))

/-- Every word of length at most `k` is counted by a multiindex of order at
most `k`. -/
private theorem exists_tiltedLine_index {k : ℕ} {w : List (Fin 4)} (hw : w.length ≤ k) :
    ∃ a : AcousticMultiIndex k, ∀ j, (a.val j : ℕ) = w.count j := by
  have hsum : ∑ j, w.count j = w.length := by
    clear hw
    induction w with
    | nil => simp
    | cons i w ih => simp [List.count_cons, Finset.sum_add_distrib, ih]
  exact ⟨⟨fun j ↦ ⟨w.count j, Nat.lt_succ_of_le (List.count_le_length.trans hw)⟩,
    hsum.trans_le hw⟩, fun _ ↦ rfl⟩

/-- The square integrals over the cylinder of the derivatives of a composition. -/
private theorem tiltedLine_comp_energy {R : ℝ} {Φ Ψ : ST → ST}
    (h : TiltedLineStraightening R Φ Ψ) (k : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (g : ST → ℝ) (X : ℝ), ContDiff ℝ ∞ g → 0 ≤ X →
      (∀ w ∈ outwardFoliationWords k, MemLp (D w g) 2 (μ[R]) ∧
        eLpNorm (D w g) 2 (μ[R]) ≤ ENNReal.ofReal X) →
      ∀ v : List (Fin 4), v.length ≤ k → ∀ S : Set ST, MeasurableSet S → S ⊆ Ω[R] →
        ∫ z in S, D v (g ∘ Φ) z ^ 2 ≤ C * X ^ 2 := by
  obtain ⟨K, hK, hb⟩ := h.exists_word_comp_bound k
  obtain ⟨J, hJ, -, hc⟩ := h.exists_eLpNorm_comp_le
  let W := outwardFoliationWords k
  refine ⟨K ^ 2 * W.card * (W.card * J ^ 2), by positivity, fun g X hg hX hw v hv S hS hSR ↦ ?_⟩
  have hΩ : MeasurableSet (Ω[R]) := MeasurableSet.univ.prod Metric.isOpen_ball.measurableSet
  have hm (w) (hwW : w ∈ W) : MemLp (D w g ∘ Φ) 2 (μ[R]) := (hc _ (hw w hwW).1).1
  have hi (w) (hwW : w ∈ W) : Integrable (fun z ↦ D w g (Φ z) ^ 2) (μ[R]) :=
    (hm w hwW).integrable_sq
  have hsq (w) (hwW : w ∈ W) : ∫ z in Ω[R], D w g (Φ z) ^ 2 ≤ (J * X) ^ 2 := by
    refine outwardFoliation_integral_sq_le (hm w hwW) (by positivity)
      ((hc _ (hw w hwW).1).2.trans ?_)
    rw [ENNReal.ofReal_mul hJ]
    exact mul_le_mul_right (hw w hwW).2 _
  have hsum : Integrable (fun z ↦ K ^ 2 * W.card * ∑ w ∈ W, D w g (Φ z) ^ 2) (μ[R]) :=
    (integrable_finsetSum W hi).const_mul _
  have hpt (z) (hz : z ∈ Ω[R]) :
      D v (g ∘ Φ) z ^ 2 ≤ K ^ 2 * W.card * ∑ w ∈ W, D w g (Φ z) ^ 2 := by
    have h₁ : |D v (g ∘ Φ) z| ^ 2 ≤ (K * ∑ w ∈ W, |D w g (Φ z)|) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (hb g hg z hz v hv) 2
    have h₂ := Finset.sum_mul_sq_le_sq_mul_sq W (fun _ ↦ (1 : ℝ)) fun w ↦ |D w g (Φ z)|
    simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at h₂
    rw [sq_abs, mul_pow] at h₁
    refine h₁.trans ((mul_le_mul_of_nonneg_left h₂ (sq_nonneg K)).trans_eq ?_)
    ring
  have hcont : Continuous (D v (g ∘ Φ)) := (contDiff_outwardFoliation_word (n := 0) v
    ((hg.comp h.smooth).of_le (by exact_mod_cast le_top))).continuous
  have hleft : Integrable (fun z ↦ D v (g ∘ Φ) z ^ 2) (μ[R]) := by
    refine hsum.mono' (hcont.pow 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hΩ] with z hz
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt z hz
  calc ∫ z in S, D v (g ∘ Φ) z ^ 2 ≤ ∫ z in Ω[R], D v (g ∘ Φ) z ^ 2 :=
        setIntegral_mono_set hleft (.of_forall fun z ↦ sq_nonneg _) (.of_forall fun z hz ↦ hSR hz)
    _ ≤ ∫ z in Ω[R], K ^ 2 * W.card * ∑ w ∈ W, D w g (Φ z) ^ 2 :=
        setIntegral_mono_on hleft hsum hΩ hpt
    _ = K ^ 2 * W.card * ∑ w ∈ W, ∫ z in Ω[R], D w g (Φ z) ^ 2 := by
        rw [integral_const_mul, integral_finsetSum W hi]
    _ ≤ K ^ 2 * W.card * (W.card * (J * X) ^ 2) :=
        mul_le_mul_of_nonneg_left ((Finset.sum_le_card_nsmul _ _ _ hsq).trans_eq
          (nsmul_eq_mul _ _)) (by positivity)
    _ = _ := by ring

/-- Theorem 3(ii): change of variables in a weak jet. A weak jet `U` of order `k ≥ 2` on the
cylinder, with zeroth entry vanishing for `‖y‖ < t₀`, is composed with a change of variables `Φ` of
the cylinder. The result is a weak jet `V` of order `k`, bounded by a constant depending only on
`Φ`, `k` and `R`, vanishing where `‖(Φ z).2‖ < t₀`. If the second order operators with bounded
continuous coefficients `c` and `c'` are related by the chain rule for smooth functions, then the
first applied to `V` is the composition of the second applied to `U`. Moreover the zeroth entry of
`V` equals that of `U` composed with `Φ` almost everywhere. -/
theorem exists_tiltedLine_pullback_eq {k : ℕ} (hk : 2 ≤ k) {R : ℝ} {Φ Ψ : ST → ST}
    (h : TiltedLineStraightening R Φ Ψ) :
    ∃ C ≥ (0 : ℝ), ∀ t₀ : ℝ, 0 < t₀ → t₀ < R →
      ∀ U : AcousticSegmentJet k univ (Metric.ball (0 : Space) R),
      (∀ (a b : AcousticMultiIndex k) (i : Fin 4), a.IsSuccessor b i →
        AcousticSegmentIBP (Ω[R]) i (U a) (U b)) →
      (∀ᵐ z ∂μ[R], ‖z.2‖ < t₀ → U (AcousticMultiIndex.zero k) z = 0) →
      ∀ (c c' : Q → ST → ℝ) (M : ℝ), (∀ q, ContinuousOn (c q) (Ω[R])) →
      (∀ q, ∀ z ∈ Ω[R], |c q z| ≤ M) → (∀ q, ContinuousOn (c' q) (Ω[R])) →
      (∀ q, ∀ z ∈ Ω[R], |c' q z| ≤ M) →
      (∀ f : ST → ℝ, ContDiff ℝ ∞ f → ∀ z ∈ Ω[R],
        ∑ q, c q z * D (acousticTubeWord q) (f ∘ Φ) z =
          ∑ q, c' q (Φ z) * D (acousticTubeWord q) f (Φ z)) →
      ∃ V : AcousticSegmentJet k univ (Metric.ball (0 : Space) R),
        (∀ (a b : AcousticMultiIndex k) (i : Fin 4), a.IsSuccessor b i →
          AcousticSegmentIBP (Ω[R]) i (V a) (V b)) ∧
        (∀ᵐ z ∂μ[R], ∑ q, c q z * V (acousticTubeJetMultiIndex hk q) z =
          ∑ q, c' q (Φ z) * U (acousticTubeJetMultiIndex hk q) (Φ z)) ∧
        (∀ b, ∀ᵐ z ∂μ[R], ‖(Φ z).2‖ < t₀ → V b z = 0) ∧ ‖V‖ ≤ C * ‖U‖ ∧
        (∀ᵐ z ∂μ[R], V (AcousticMultiIndex.zero k) z =
          U (AcousticMultiIndex.zero k) (Φ z)) := by
  obtain ⟨C₁, hC₁, hen⟩ := tiltedLine_comp_energy h k
  obtain ⟨J, hJ, -, hcomp⟩ := h.exists_eLpNorm_comp_le
  let N : ℝ := Fintype.card (AcousticMultiIndex k)
  refine ⟨√(N * (C₁ * 64)), Real.sqrt_nonneg _, ?_⟩
  intro t₀ ht₀ htR U hU h0 c c' M hc hcM hc' hcM' hchain
  have hR : 0 < R := ht₀.trans htR
  have hO : IsOpen (Ω[R]) := isOpen_univ.prod Metric.isOpen_ball
  have hΩ : MeasurableSet (Ω[R]) := hO.measurableSet
  obtain ⟨g, hg, hlim⟩ := exists_tiltedLine_strong_approximation ht₀ htR U hU h0
  -- the composed approximations on growing boxes
  let u (n : ℕ) : ST → ℝ := g n ∘ Φ
  have hu (n : ℕ) : ContDiff ℝ ∞ (u n) := (hg n).1.comp h.smooth
  let R₀ : ℕ → ℝ := fun n ↦ R * (1 - 1 / ((n : ℝ) + 2))
  have hR₀R (n : ℕ) : R₀ n < R := mul_lt_of_lt_one_right hR (by
    have : 0 < 1 / ((n : ℝ) + 2) := by positivity
    linarith)
  let X : ℕ → Set ST := fun n ↦
    Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) ×ˢ Metric.closedBall (0 : Space) (R₀ n)
  have hX (n : ℕ) : IsCompact (X n) := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hXR (n : ℕ) : X n ⊆ Ω[R] := prod_mono (subset_univ _)
    (Metric.closedBall_subset_ball (hR₀R n))
  choose V hVae hVn hVrow using fun n : ℕ ↦ exists_outwardFoliation_box_jet (k := k)
    (Metric.isOpen_ball : IsOpen (Metric.ball (0 : Space) R)) (hX n)
      ((hu n).of_le (by exact_mod_cast le_top))
  -- the uniform bound
  have hword (n : ℕ) : ∀ w ∈ outwardFoliationWords k, MemLp (D w (g n)) 2 (μ[R]) ∧
      eLpNorm (D w (g n)) 2 (μ[R]) ≤ ENNReal.ofReal (8 * ‖U‖) := by
    intro w hw
    obtain ⟨a, ha⟩ := exists_tiltedLine_index (mem_outwardFoliationWords.mp hw)
    rw [← outwardFoliation_word_perm (l := outwardFoliationIndexWord a) (l' := w)
      (List.perm_iff_count.mpr fun j ↦ (count_outwardFoliationIndexWord a j).trans (ha j))
      ((hg n).1.of_le (by exact_mod_cast le_top))]
    exact (hg n).2.2 a
  have hbound (n : ℕ) : ‖V n‖ ≤ √(N * (C₁ * 64)) * ‖U‖ := by
    have h₂ : ‖V n‖ ^ 2 ≤ N * (C₁ * (8 * ‖U‖) ^ 2) :=
      (hVn n).trans ((Finset.sum_le_card_nsmul _ _ _ fun a _ ↦ hen (g n) _ (hg n).1
        (by positivity) (hword n) _ (outwardFoliationIndexWord_length_le a) _
          (hX n).measurableSet (hXR n)).trans_eq (by rw [Finset.card_univ, nsmul_eq_mul]))
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (h₂.trans_eq ?_)
    rw [mul_pow (√(N * (C₁ * 64))), Real.sq_sqrt (by positivity)]
    ring
  -- the operator on the approximations
  let ix : Q → AcousticMultiIndex k := acousticTubeJetMultiIndex hk
  have hd₀' (n : ℕ) : MemLp (fun w ↦ D (outwardFoliationIndexWord (AcousticMultiIndex.zero k))
      (g n) w - U (AcousticMultiIndex.zero k) w) 2 (μ[R]) :=
    ((hg n).2.2 _).1.sub (Lp.memLp _)
  let P : ST → ℝ := fun w ↦ ∑ q, c' q w * U (ix q) w
  let E (n : ℕ) : ST → ℝ := fun w ↦
    ∑ q, c' q w * (D (outwardFoliationIndexWord (ix q)) (g n) w - U (ix q) w)
  have hcm (q : Q) : AEStronglyMeasurable (c' q) (μ[R]) := (hc' q).aestronglyMeasurable hΩ
  have hmul (q : Q) {f : ST → ℝ} (hf : MemLp f 2 (μ[R])) :
      MemLp (fun z ↦ c' q z * f z) 2 (μ[R]) ∧
        eLpNorm (fun z ↦ c' q z * f z) 2 (μ[R]) ≤ ENNReal.ofReal M * eLpNorm f 2 (μ[R]) := by
    have hb : ∀ᵐ z ∂μ[R], ‖c' q z * f z‖ ≤ M * ‖f z‖ := by
      filter_upwards [ae_restrict_mem hΩ] with z hz
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hcM' q z hz) (norm_nonneg _)
    have hm := (hcm q).mul hf.aestronglyMeasurable
    exact ⟨hf.of_le_mul hm hb, eLpNorm_le_mul_eLpNorm_of_ae_le_mul hm hb 2⟩
  have hP : MemLp P 2 (μ[R]) := memLp_finsetSum _ fun q _ ↦ (hmul q (Lp.memLp (U (ix q)))).1
  have hd₀ (n : ℕ) (q : Q) : MemLp (fun w ↦ D (outwardFoliationIndexWord (ix q)) (g n) w -
      U (ix q) w) 2 (μ[R]) := ((hg n).2.2 (ix q)).1.sub (Lp.memLp _)
  have hE (n : ℕ) : MemLp (E n) 2 (μ[R]) := memLp_finsetSum _ fun q _ ↦ (hmul q (hd₀ n q)).1
  have hElim : Tendsto (fun n ↦ eLpNorm (E n) 2 (μ[R])) atTop (𝓝 0) := by
    have h₁ : Tendsto (fun n ↦ ∑ q : Q, ENNReal.ofReal M * eLpNorm (fun w ↦
        D (outwardFoliationIndexWord (ix q)) (g n) w - U (ix q) w) 2 (μ[R])) atTop (𝓝 0) := by
      have h₂ := tendsto_finsetSum (Finset.univ : Finset Q) fun q _ ↦
        ENNReal.Tendsto.const_mul (hlim (ix q)) (Or.inr (ENNReal.ofReal_ne_top (r := M)))
      simpa only [mul_zero, Finset.sum_const_zero] using h₂
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₁ (fun _ ↦ zero_le)
      fun n ↦ ?_
    have h₃ : E n = ∑ q : Q, fun w ↦ c' q w *
        (D (outwardFoliationIndexWord (ix q)) (g n) w - U (ix q) w) := by
      funext w
      simp only [E, Finset.sum_apply]
    rw [h₃]
    exact (eLpNorm_sum_le one_le_two).trans (Finset.sum_le_sum fun q _ ↦ (hmul q (hd₀ n q)).2)
  let F : Lp ℝ 2 (μ[R]) := (hcomp P hP).1.toLp _
  let d (n : ℕ) : Lp ℝ 2 (μ[R]) := (hcomp (E n) (hE n)).1.toLp _
  have hd : Tendsto (fun n ↦ ‖d n‖) atTop (𝓝 0) := by
    simp only [d, Lp.norm_toLp]
    have h₁ : Tendsto (fun n ↦ eLpNorm (E n ∘ Φ) 2 (μ[R])) atTop (𝓝 0) := by
      have h₂ := ENNReal.Tendsto.const_mul hElim (Or.inr (ENNReal.ofReal_ne_top (r := J)))
      rw [mul_zero] at h₂
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂ (fun _ ↦ zero_le)
        fun n ↦ (hcomp (E n) (hE n)).2
    simpa only [ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h₁
  have hrow (φ : ST → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
      (hsφ : tsupport φ ⊆ Ω[R]) : ∀ᶠ n in atTop, ∀ (a b : AcousticMultiIndex k) (i : Fin 4),
      a.IsSuccessor b i → (∫ z, V n a z * spacetimeBasisPartial i φ z ∂μ[R]) =
        -∫ z, V n b z * φ z ∂μ[R] := by
    filter_upwards [outwardFoliation_box_exhaust hcφ hsφ] with n hn
    exact hVrow n φ hφ hcφ hn hsφ
  obtain ⟨x, hx⟩ := exists_outwardFoliation_weak_limit
    (Metric.isOpen_ball : IsOpen (Metric.ball (0 : Space) R)) ix hc hcM F
    (Z := {z : ST | ‖(Φ z).2‖ < t₀})
    (isOpen_lt (h.smooth.continuous.snd.norm) continuous_const).measurableSet (V := V)
    (.of_forall hbound) (e := fun _ ↦ 0) (fun _ ↦ le_rfl) tendsto_const_nhds hd
    hrow (fun S hS hSR ↦ by
      filter_upwards [outwardFoliation_box_exhaust hS hSR] with n hn
      filter_upwards [ae_all_iff.mpr fun q ↦ hVae n (ix q), (hcomp P hP).1.coeFn_toLp,
        (hcomp (E n) (hE n)).1.coeFn_toLp, ae_restrict_mem hΩ] with z hz hFz hdz hzR hzS
      have hzX : z ∈ X n := hn hzS
      have h₁ : ∑ q, c q z * V n (ix q) z =
          ∑ q, c' q (Φ z) * D (outwardFoliationIndexWord (ix q)) (g n) (Φ z) := by
        simp only [ix, tiltedLine_index_word hk _ (hg n).1]
        rw [← hchain (g n) (hg n).1 z hzR]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        rw [hz q, indicator_of_mem hzX]
        exact congrArg (c q z * ·) (congrFun (tiltedLine_index_word hk q (hu n)) z)
      have h₂ : (∑ q, c q z * V n (ix q) z) - F z = d n z := by
        rw [h₁, show F z = P (Φ z) from hFz, show d n z = E n (Φ z) from hdz]
        simp only [P, E, mul_sub, Finset.sum_sub_distrib]
      rw [h₂, zero_mul, zero_add]) (fun n a ↦ by
      filter_upwards [hVae n a] with z hz hzZ
      rw [hz]
      by_cases hzX : z ∈ X n
      · rw [indicator_of_mem hzX]
        have hev : u n =ᶠ[𝓝 z] fun _ ↦ 0 := by
          have hO : IsOpen {x : ST | ‖(Φ x).2‖ < t₀} :=
            isOpen_lt (h.smooth.continuous.snd.norm) continuous_const
          filter_upwards [hO.mem_nhds hzZ] with x hx
          exact (hg n).2.1 (Φ x) (le_of_lt hx)
        rw [(outwardFoliation_word_congr _ hev).eq_of_nhds, outwardFoliation_word_zero]
      · exact indicator_of_notMem hzX _)
  refine ⟨x, hx.1, ?_, hx.2.2.1, hx.2.2.2.1, ?_⟩
  · filter_upwards [hx.2.1, (hcomp P hP).1.coeFn_toLp] with z hz₁ hz₂
    exact hz₁.trans hz₂
  -- the zeroth entry, by strong convergence of the composed approximations
  let o : AcousticMultiIndex k := AcousticMultiIndex.zero k
  have ho : outwardFoliationIndexWord o = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr fun j hj ↦ ?_
    have h₁ := count_outwardFoliationIndexWord o j
    exact (List.count_pos_iff.mpr hj).ne' h₁
  have hD (f : ST → ℝ) : D (outwardFoliationIndexWord o) f = f := by
    rw [ho]
    rfl
  have hU₀ := hcomp (U o) (Lp.memLp (U o))
  have hsub (n : ℕ) : MemLp (fun z ↦ g n z - U o z) 2 (μ[R]) := by
    have h₁ : MemLp (fun w ↦ D (outwardFoliationIndexWord o) (g n) w - U o w) 2 (μ[R]) :=
      hd₀' n
    rwa [hD] at h₁
  have hun (n : ℕ) : MemLp (u n) 2 (μ[R]) := by
    have h₁ : MemLp (g n) 2 (μ[R]) := by simpa only [hD] using ((hg n).2.2 o).1
    exact (hcomp (g n) h₁).1
  let W : Lp ℝ 2 (μ[R]) := hU₀.1.toLp _
  have hstrong : Tendsto (fun n ↦ (hun n).toLp (u n)) atTop (𝓝 W) := by
    rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm'' _ (fun n ↦ hun n) _ hU₀.1]
    have h₁ : Tendsto (fun n ↦ eLpNorm (fun z ↦ g n z - U o z) 2 (μ[R])) atTop (𝓝 0) := by
      simpa only [hD] using hlim o
    have h₂ := ENNReal.Tendsto.const_mul h₁ (Or.inr (ENNReal.ofReal_ne_top (r := J)))
    rw [mul_zero] at h₂
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂ (fun _ ↦ zero_le)
      fun n ↦ (hcomp _ (hsub n)).2
  have htest (φ : ST → ℝ) (hφ : ContDiff ℝ ∞ φ) (hcφ : HasCompactSupport φ)
      (hsφ : tsupport φ ⊆ Ω[R]) : ∫ z, φ z • (x o z - W z) ∂μ[R] = 0 := by
    have hφ₂ : MemLp φ 2 (μ[R]) := hφ.continuous.memLp_of_hasCompactSupport hcφ
    let T : Lp ℝ 2 (μ[R]) := hφ₂.toLp φ
    have hinner (f : Lp ℝ 2 (μ[R])) : ⟪T, f⟫_ℝ = ∫ z, φ z * f z ∂μ[R] := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hφ₂.coeFn_toLp] with z hz
      rw [show T z = φ z from hz, RCLike.inner_apply, conj_trivial, mul_comm]
    obtain ⟨l, hl, hle, hweak⟩ := hx.2.2.2.2
    have h₁ : Tendsto (fun n ↦ ⟪T, V n o⟫_ℝ) l (𝓝 ⟪T, x o⟫_ℝ) :=
      tendsto_weakSpace_iff_inner.mp (tendsto_weakSpace_apply (PiLp.proj (𝕜 := ℝ) 2 _ o) hweak) T
    have h₂ : Tendsto (fun n ↦ ⟪T, V n o⟫_ℝ) atTop (𝓝 ⟪T, W⟫_ℝ) := by
      refine ((innerSL ℝ T).continuous.tendsto W |>.comp hstrong).congr' ?_
      filter_upwards [outwardFoliation_box_exhaust hcφ hsφ] with n hn
      change ⟪T, (hun n).toLp (u n)⟫_ℝ = ⟪T, V n o⟫_ℝ
      rw [hinner, hinner]
      refine integral_congr_ae ?_
      filter_upwards [(hun n).coeFn_toLp, hVae n o] with z hz₁ hz₂
      rw [hz₁, hz₂, hD]
      by_cases hzX : z ∈ X n
      · rw [indicator_of_mem hzX]
      · have h₀ : φ z = 0 := image_eq_zero_of_notMem_tsupport fun hz ↦ hzX (hn hz)
        rw [h₀, zero_mul, zero_mul]
    have h₃ := tendsto_nhds_unique h₁ (h₂.mono_left hle)
    have i₁ : Integrable (fun z ↦ φ z * x o z) (μ[R]) := hφ₂.integrable_mul (Lp.memLp (x o))
    have i₂ : Integrable (fun z ↦ φ z * W z) (μ[R]) := hφ₂.integrable_mul (Lp.memLp W)
    simp only [smul_eq_mul, mul_sub]
    rw [integral_sub i₁ i₂, ← hinner, ← hinner, h₃, sub_self]
  have hae := hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := μ[R])
    (((Lp.memLp (x o)).sub (Lp.memLp W)).locallyIntegrable one_le_two |>.locallyIntegrableOn _)
    htest
  filter_upwards [hae, hU₀.1.coeFn_toLp, ae_restrict_mem hΩ] with z hz₁ hz₂ hzR
  exact (sub_eq_zero.mp (hz₁ hzR)).trans hz₂

/-- Theorem 3(ii): the form of `exists_tiltedLine_pullback_eq` without the identification of the
zeroth entry, for applications which only use the weak jet and the equation. -/
theorem exists_tiltedLine_pullback {k : ℕ} (hk : 2 ≤ k) {R : ℝ} {Φ Ψ : ST → ST}
    (h : TiltedLineStraightening R Φ Ψ) :
    ∃ C ≥ (0 : ℝ), ∀ t₀ : ℝ, 0 < t₀ → t₀ < R →
      ∀ U : AcousticSegmentJet k univ (Metric.ball (0 : Space) R),
      (∀ (a b : AcousticMultiIndex k) (i : Fin 4), a.IsSuccessor b i →
        AcousticSegmentIBP (Ω[R]) i (U a) (U b)) →
      (∀ᵐ z ∂μ[R], ‖z.2‖ < t₀ → U (AcousticMultiIndex.zero k) z = 0) →
      ∀ (c c' : Q → ST → ℝ) (M : ℝ), (∀ q, ContinuousOn (c q) (Ω[R])) →
      (∀ q, ∀ z ∈ Ω[R], |c q z| ≤ M) → (∀ q, ContinuousOn (c' q) (Ω[R])) →
      (∀ q, ∀ z ∈ Ω[R], |c' q z| ≤ M) →
      (∀ f : ST → ℝ, ContDiff ℝ ∞ f → ∀ z ∈ Ω[R],
        ∑ q, c q z * D (acousticTubeWord q) (f ∘ Φ) z =
          ∑ q, c' q (Φ z) * D (acousticTubeWord q) f (Φ z)) →
      ∃ V : AcousticSegmentJet k univ (Metric.ball (0 : Space) R),
        (∀ (a b : AcousticMultiIndex k) (i : Fin 4), a.IsSuccessor b i →
          AcousticSegmentIBP (Ω[R]) i (V a) (V b)) ∧
        (∀ᵐ z ∂μ[R], ∑ q, c q z * V (acousticTubeJetMultiIndex hk q) z =
          ∑ q, c' q (Φ z) * U (acousticTubeJetMultiIndex hk q) (Φ z)) ∧
        (∀ b, ∀ᵐ z ∂μ[R], ‖(Φ z).2‖ < t₀ → V b z = 0) ∧ ‖V‖ ≤ C * ‖U‖ := by
  obtain ⟨C, hC, hp⟩ := exists_tiltedLine_pullback_eq hk h
  refine ⟨C, hC, fun t₀ ht₀ htR U hU h0 c c' M hc hcM hc' hcM' hchain ↦ ?_⟩
  obtain ⟨V, hV, hVe, hV₀, hVn, -⟩ := hp t₀ ht₀ htR U hU h0 c c' M hc hcM hc' hcM' hchain
  exact ⟨V, hV, hVe, hV₀, hVn⟩

end NLW
