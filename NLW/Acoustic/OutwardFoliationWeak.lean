module

public import NLW.Acoustic.OutwardFoliationLimit
public import NLW.Acoustic.OutwardFoliationSmoothed
public import NLW.Acoustic.OutwardFoliationSource
import all NLW.Acoustic.TimeLineOutwardContJetMul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The outward Cauchy problem in Sobolev spaces on the line

Lemma 6.5 and Theorem 3(ii), continuation across the light cone; Section 6.2, (6.6). For a second
order operator on the cylinder over the ball of radius `R`, with coefficients of class `C^m` on the
cylinder, all derivatives of order at most `m` and the first derivative bounded by `M`, and, for
`‖y‖ ≥ t₀`, both principal-symbol inequalities of `hpos` (negativity `≤ -μ` on the radial covector
and the quadratic lower bound with constant `μ` for every test covector `p`), every source of order
`m` vanishing for `‖y‖ < t₀` has a solution of order `m + 1` vanishing for `‖y‖ < t₀`. The solution
is constructed as a weak limit. The constant `C = C(m, M, R, μ)` is uniform in coefficients and
sources. Nothing is imposed on the outer sphere. The energy estimate holds for each `0 < ε ≤ 1`; the
approximation picks `ε` per box. There is no existential exponent; `p` is a test covector.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "D" => timeLineOutwardContWordDeriv
local notation "Q" => TubeJetIndex (Fin 4)
local notation "Ω[" R "]" => SProd.sprod (Set.univ : Set ℝ) (Metric.ball (0 : Space) R)

private theorem outwardFoliation_tendsto_inv_add (r : ℝ) :
    Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + r)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

/-- Compact subsets of the cylinder lie in the boxes of the approximation. -/
private theorem outwardFoliation_box_exhaust {R : ℝ} {S : Set ST} (hS : IsCompact S)
    (hSR : S ⊆ Ω[R]) : ∀ᶠ n : ℕ in atTop, S ⊆ Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) ×ˢ
      Metric.closedBall (0 : Space) (R * (1 - 1 / ((n : ℝ) + 2))) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact .of_forall fun n ↦ empty_subset _
  obtain ⟨z₁, hz₁, h₁⟩ := hS.exists_isMaxOn hne
    (show Continuous fun z : ST ↦ ‖z.2‖ by fun_prop).continuousOn
  obtain ⟨T, hT⟩ := hS.exists_bound_of_continuousOn (continuous_fst (X := ℝ) (Y := Space)).continuousOn
  have hR₁ : ‖z₁.2‖ < R := mem_ball_zero_iff.mp (hSR hz₁).2
  have hlim : Tendsto (fun n : ℕ ↦ R * (1 - 1 / ((n : ℝ) + 2))) atTop (𝓝 R) := by
    simpa using ((outwardFoliation_tendsto_inv_add 2).const_sub 1).const_mul R
  filter_upwards [hlim.eventually_const_lt hR₁,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop T] with n hn hnT z hz
  refine ⟨abs_le.mp ((hT z hz).trans (by linarith)), ?_⟩
  exact mem_closedBall_zero_iff.mpr ((h₁ hz).trans hn.le)

/-- Section 6.5, Theorem 3(ii), and Section 6.2, (6.6): the outward Cauchy problem with vanishing
data on a sphere, with a gain of one derivative and a uniform constant. -/
theorem exists_outwardFoliation_weak_solution {m : ℕ} (hm : 1 ≤ m) (hm₂ : 2 ≤ m + 1)
    {M R μ : ℝ} (hM : 1 ≤ M) (hR : 0 < R) (hμ : 0 < μ) :
    ∃ C ≥ (0 : ℝ), ∀ t₀ : ℝ, 0 < t₀ → t₀ < R → ∀ c : Q → ST → ℝ, (∀ q, ContDiffOn ℝ (m : ℕ) (c q) (Ω[R])) →
      (∀ q (v : List (Fin 4)), v.length ≤ m → ∀ z ∈ Ω[R], |D v (c q) z| ≤ M) →
      (∀ q, ∀ z ∈ Ω[R], ‖fderiv ℝ (c q) z‖ ≤ M) →
      (∀ z ∈ Ω[R], t₀ ≤ ‖z.2‖ →
        (∑ i, ∑ j, outwardFoliationSymmetrized c i j z * outwardFoliationCovector i z *
          outwardFoliationCovector j z ≤ -μ) ∧
        ∀ p : Fin 4 → ℝ, μ * ∑ i, p i ^ 2 ≤
          2 * (∑ i, ∑ j, outwardFoliationSymmetrized c i j z * outwardFoliationCovector i z *
            p j) ^ 2 -
          (∑ i, ∑ j, outwardFoliationSymmetrized c i j z * outwardFoliationCovector i z *
            outwardFoliationCovector j z) *
              ∑ i, ∑ j, outwardFoliationSymmetrized c i j z * p i * p j) →
      ∀ G : AcousticSegmentJet m univ (Metric.ball (0 : Space) R),
        (∀ (a b : AcousticMultiIndex m) (i : Fin 4), a.IsSuccessor b i →
          AcousticSegmentIBP (Ω[R]) i (G a) (G b)) →
        (∀ᵐ z ∂volume.restrict (Ω[R]), ‖z.2‖ < t₀ → G (AcousticMultiIndex.zero m) z = 0) →
        ∃ V : AcousticSegmentJet (m + 1) univ (Metric.ball (0 : Space) R),
          (∀ (a b : AcousticMultiIndex (m + 1)) (i : Fin 4), a.IsSuccessor b i →
            AcousticSegmentIBP (Ω[R]) i (V a) (V b)) ∧
          (∀ᵐ z ∂volume.restrict (Ω[R]),
            ∑ q, c q z * V (acousticTubeJetMultiIndex hm₂ q) z =
              G (AcousticMultiIndex.zero m) z) ∧
          (∀ a, ∀ᵐ z ∂volume.restrict (Ω[R]), ‖z.2‖ < t₀ → V a z = 0) ∧ ‖V‖ ≤ C * ‖G‖ := by
  classical
  obtain ⟨C₁, hC₁, happ⟩ := exists_outwardFoliation_approximate_solution hm hM hR (half_pos hμ)
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  let W : ℝ := (outwardFoliationWords m).card
  let J : ℝ := Fintype.card (AcousticMultiIndex (m + 1))
  have hin : 0 ≤ J * (C₁ * (64 * W + 1)) := by positivity
  refine ⟨Real.sqrt (J * (C₁ * (64 * W + 1))), Real.sqrt_nonneg _, ?_⟩
  intro t₀ ht₀ htR c hc hcb hcd hpos G hG h0
  by_cases hG0 : ‖G‖ = 0
  · have hG' : G = 0 := norm_eq_zero.mp hG0
    subst hG'
    refine ⟨0, fun a b i _ φ _ _ _ ↦ ?_, ?_, fun a ↦ ?_, by simp⟩
    · have h (a : AcousticMultiIndex (m + 1)) (f : ST → ℝ) : ∫ z,
          (0 : AcousticSegmentJet (m + 1) univ (Metric.ball (0 : Space) R)) a z * f z
            ∂volume.restrict (Ω[R]) = 0 := by
        refine integral_eq_zero_of_ae ?_
        filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ω[R]))] with z hz
        exact mul_eq_zero_of_left hz _
      rw [h, h, neg_zero]
    · filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ω[R]))] with z hz
      refine (Finset.sum_eq_zero fun q _ ↦ mul_eq_zero_of_right _ ?_).trans hz.symm
      exact hz
    · filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict (Ω[R]))] with z hz _
      exact hz
  have hGpos : 0 < ‖G‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hG0)
  -- the dilation scales
  let κ : ℝ := min 1 (min ((R - t₀) / (2 * t₀)) (min (1 / (M * R))
    (μ / (3072 * (M * R) * (M + 1) * R ^ 2))))
  have hRt : 0 < R - t₀ := sub_pos.mpr htR
  have hκ : 0 < κ := by
    refine lt_min one_pos (lt_min ?_ (lt_min ?_ ?_)) <;> positivity
  have hκ₁ : κ ≤ 1 := min_le_left _ _
  have hκ₂ : κ * t₀ ≤ (R - t₀) / 2 := by
    refine (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_left _ _)) ht₀.le).trans_eq ?_
    field_simp
  have hκ₃ : M * R * κ ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (((min_le_right _ _).trans (min_le_right _ _)).trans
      (min_le_left _ _)) (by positivity)).trans_eq ?_
    field_simp
  have hκ₄ : 3072 * (M * R) * (M + 1) * R ^ 2 * κ ≤ μ := by
    refine (mul_le_mul_of_nonneg_left (((min_le_right _ _).trans (min_le_right _ _)).trans
      (min_le_right _ _)) (by positivity)).trans_eq ?_
    field_simp
  let s : ℕ → ℝ := fun n ↦ κ * (1 / ((n : ℝ) + 1))
  have hn1 (n : ℕ) : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hinv (n : ℕ) : 1 / ((n : ℝ) + 1) ≤ 1 := (div_le_one (hn1 n)).mpr (by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith)
  have hs (n : ℕ) : 0 < s n := mul_pos hκ (one_div_pos.mpr (hn1 n))
  have hsκ (n : ℕ) : s n ≤ κ := mul_le_of_le_one_right hκ.le (hinv n)
  have hs₁ (n : ℕ) : s n ≤ 1 := (hsκ n).trans hκ₁
  have hs₀ : Tendsto s atTop (𝓝 0) := by
    simpa only [mul_zero] using (outwardFoliation_tendsto_inv_add 1).const_mul κ
  have hst (n : ℕ) : s n * t₀ ≤ (R - t₀) / 2 :=
    (mul_le_mul_of_nonneg_right (hsκ n) ht₀.le).trans hκ₂
  have hst0 (n : ℕ) : 0 < s n * t₀ := mul_pos (hs n) ht₀
  -- the smooth data
  have hsm (n : ℕ) := exists_outwardFoliation_smooth_coefficients hm (σ := s n / 2) hM hR hμ
    (half_pos (hs n)) (by linarith [hs₁ n])
    (by
      have := mul_le_mul_of_nonneg_left (hsκ n) (by positivity : 0 ≤ M * R)
      linarith)
    (by
      have := mul_le_mul_of_nonneg_left (hsκ n)
        (by positivity : 0 ≤ 3072 * (M * R) * (M + 1) * R ^ 2)
      calc 3072 * (M * R * (s n / 2)) * (M + 1) * R ^ 2 =
            3072 * (M * R) * (M + 1) * R ^ 2 * s n / 2 := by ring
        _ ≤ μ / 2 := by linarith) hc hcb hcd hpos
  choose a b c₀ ha hb hc₀ hsymm hbd hreg hdiff using hsm
  obtain ⟨g, hg, hglim⟩ := exists_outwardFoliation_source_approximation ht₀ htR hs hs₁ hs₀ G hG h0
  let η : ℕ → ℝ := fun n ↦ min (‖G‖ ^ 2) (1 / ((n : ℝ) + 1))
  have hη (n : ℕ) : 0 < η n := lt_min (by positivity) (one_div_pos.mpr (hn1 n))
  let R₀ : ℕ → ℝ := fun n ↦ R * (1 - 1 / ((n : ℝ) + 2))
  have hn2 (n : ℕ) : 0 < 1 / ((n : ℝ) + 2) ∧ 1 / ((n : ℝ) + 2) < 1 := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
  have hR₀ (n : ℕ) : 0 < R₀ n := mul_pos hR (by linarith [(hn2 n).2])
  have hR₀R (n : ℕ) : R₀ n < R := mul_lt_of_lt_one_right hR (by linarith [(hn2 n).1])
  have hsol (n : ℕ) := happ (a n) (b n) (c₀ n) (g n) ((1 + s n / 2) * t₀)
    ((1 + 3 / 4 * s n) * t₀) (R * (1 + s n / 2 / 2)) (by have := hs n; positivity)
    (by linarith [hst0 n]) (by linarith [hst n])
    (lt_mul_of_one_lt_right hR (by linarith [hs n])) (ha n) (hb n) (hc₀ n) (hsymm n) (hbd n)
    (hreg n) (hg n).1 (hg n).2.1 (fun w hw ↦ ((hg n).2.2 w hw).1)
    (fun w hw ↦ ((hg n).2.2 w hw).2.1) ((n : ℝ) + 1) (R₀ n) (η n) (((n : ℝ) + 1) ^ 3)
    (hn1 n) (hR₀ n) (hR₀R n) (hη n)
  choose N u hN₀ hNT hN1 hu hu0 hueq hgcl hest using hsol
  let X : ℕ → Set ST := fun n ↦
    Icc (-((n : ℝ) + 1)) ((n : ℝ) + 1) ×ˢ Metric.closedBall (0 : Space) (R₀ n)
  have hX (n : ℕ) : IsCompact (X n) := isCompact_Icc.prod (isCompact_closedBall _ _)
  have huk (n k : ℕ) (hk : k ≤ m + 2) : ContDiff ℝ (k : ℕ) (u n) :=
    (hu n).of_le (by exact_mod_cast hk)
  choose V hVae hVn hVrow using fun n : ℕ ↦ exists_outwardFoliation_box_jet (k := m + 1)
    (Metric.isOpen_ball : IsOpen (Metric.ball (0 : Space) R)) (hX n) (huk n (m + 1) (by omega))
  -- the uniform bound
  have hbound (n : ℕ) : ‖V n‖ ≤ Real.sqrt (J * (C₁ * (64 * W + 1))) * ‖G‖ := by
    have h₁ (α : AcousticMultiIndex (m + 1)) :
        ∫ z in X n, D (outwardFoliationIndexWord α) (u n) z ^ 2 ≤
          C₁ * ((64 * W + 1) * ‖G‖ ^ 2) := by
      refine (hest n _ (outwardFoliationIndexWord_length_le α)).trans
        (mul_le_mul_of_nonneg_left ?_ hC₁)
      have h₂ : ∑ w ∈ outwardFoliationWords m, (∫ z in Ω[R], D w (g n) z ^ 2) ≤
          W * (8 * ‖G‖) ^ 2 :=
        (Finset.sum_le_card_nsmul _ _ _ fun w hw ↦
          ((hg n).2.2 w (mem_outwardFoliationWords.mp hw)).2.2).trans_eq (nsmul_eq_mul _ _)
      have h₃ : η n ≤ ‖G‖ ^ 2 := min_le_left _ _
      calc _ ≤ W * (8 * ‖G‖) ^ 2 + ‖G‖ ^ 2 := add_le_add h₂ h₃
        _ = _ := by ring
    have h₂ : ‖V n‖ ^ 2 ≤ J * (C₁ * ((64 * W + 1) * ‖G‖ ^ 2)) :=
      (hVn n).trans ((Finset.sum_le_card_nsmul _ _ _ fun α _ ↦ h₁ α).trans_eq
        (by rw [Finset.card_univ, nsmul_eq_mul]))
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (h₂.trans_eq ?_)
    rw [mul_pow, Real.sq_sqrt hin]
    ring
  -- the source error
  have hgm (n : ℕ) : MemLp (g n) 2 (volume.restrict (Ω[R])) := by
    have h := ((hg n).2.2 [] (Nat.zero_le _)).2.1
    rw [outwardFoliation_word_nil] at h
    exact (memLp_two_iff_integrable_sq (hg n).1.continuous.aestronglyMeasurable).mpr h
  have hdm (n : ℕ) : MemLp (fun z ↦ g n z - G (AcousticMultiIndex.zero m) z) 2
      (volume.restrict (Ω[R])) := (hgm n).sub (Lp.memLp _)
  let d : ℕ → Lp ℝ 2 (volume.restrict (Ω[R])) := fun n ↦ (hdm n).toLp _
  have hd : Tendsto (fun n ↦ ‖d n‖) atTop (𝓝 0) := by
    simp only [d, Lp.norm_toLp]
    simpa only [ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hglim
  let e : ℕ → ℝ := fun n ↦ M * (s n * R + 1 / ((n : ℝ) + 1)) + 1 / ((n : ℝ) + 1)
  have he₀ (n : ℕ) : 0 ≤ e n := by
    have := hs n
    positivity
  have he : Tendsto e atTop (𝓝 0) := by
    have h := outwardFoliation_tendsto_inv_add 1
    simpa only [zero_mul, add_zero, mul_zero] using (((hs₀.mul_const R).add h).const_mul M).add h
  have hword (q : Q) : (outwardFoliationIndexWord (acousticTubeJetMultiIndex hm₂ q)).Perm
      (acousticTubeWord q) :=
    List.perm_iff_count.mpr fun j ↦ count_outwardFoliationIndexWord _ j
  refine (exists_outwardFoliation_weak_limit
    (Metric.isOpen_ball : IsOpen (Metric.ball (0 : Space) R))
    (acousticTubeJetMultiIndex hm₂) (fun q ↦ (hc q).continuousOn) (M := M)
    (fun q z hz ↦ by simpa only [outwardFoliation_word_nil] using hcb q [] (Nat.zero_le _) z hz)
    (G (AcousticMultiIndex.zero m)) (Z := {z : ST | ‖z.2‖ < t₀})
    (isOpen_lt (by fun_prop) continuous_const).measurableSet (V := V) (.of_forall hbound) he₀ he
    hd (fun φ hφ hcφ hsφ ↦ ?_) (fun S hS hSR ↦ ?_) (fun n α ↦ ?_)).imp
    fun x h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
  · filter_upwards [outwardFoliation_box_exhaust hcφ hsφ] with n hn
    exact hVrow n φ hφ hcφ hn hsφ
  · filter_upwards [outwardFoliation_box_exhaust hS hSR] with n hn
    filter_upwards [ae_all_iff.mpr fun q ↦ hVae n (acousticTubeJetMultiIndex hm₂ q),
      (hdm n).coeFn_toLp] with z hz hdz hzS
    have hzX : z ∈ X n := hn hzS
    have hz₁ : |z.1| ≤ (n : ℝ) + 1 := abs_le.mpr hzX.1
    have hz₂ : ‖z.2‖ < R := (mem_closedBall_zero_iff.mp hzX.2).trans_lt (hR₀R n)
    have hVq (q : Q) : V n (acousticTubeJetMultiIndex hm₂ q) z =
        D (acousticTubeWord q) (u n) z := by
      rw [hz q, indicator_of_mem hzX, outwardFoliation_word_perm (hword q)
        (huk n _ ((outwardFoliationIndexWord_length_le _).trans (by omega)))]
    simp only [hVq]
    have h₁ := hdiff n (u n) (huk n 2 (by omega)) (N n) z (hN1 n) (hz₁.trans (hNT n)) hz₂
    rw [hueq n z hz₂] at h₁
    have h₂ := (hgcl n z hz₁ hz₂).trans (min_le_right (‖G‖ ^ 2) _)
    have h₃ : z.1 ^ 2 / N n ≤ 1 / ((n : ℝ) + 1) := by
      have h : z.1 ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by
        rw [← sq_abs z.1]
        exact pow_le_pow_left₀ (abs_nonneg _) hz₁ 2
      calc z.1 ^ 2 / N n ≤ ((n : ℝ) + 1) ^ 2 / ((n : ℝ) + 1) ^ 3 :=
            div_le_div₀ (by positivity) h (pow_pos (hn1 n) 3) (hN₀ n)
        _ = _ := by
            have := (hn1 n).ne'
            field_simp
    set S₁ := ∑ q, |D (acousticTubeWord q) (u n) z| with hS₁
    have hS0 : 0 ≤ S₁ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have h₄ : M * (2 * (s n / 2) * R + z.1 ^ 2 / N n) * S₁ ≤
        M * (s n * R + 1 / ((n : ℝ) + 1)) * S₁ := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hM0.le) hS0
      linarith
    have h₅ : 0 ≤ M * (s n * R + 1 / ((n : ℝ) + 1)) := by
      have := hs n
      positivity
    have h₆ : 0 ≤ 1 / ((n : ℝ) + 1) * S₁ := mul_nonneg (one_div_pos.mpr (hn1 n)).le hS0
    have hd' : d n z = g n z - G (AcousticMultiIndex.zero m) z := hdz
    have e₁ : (∑ q, c q z * D (acousticTubeWord q) (u n) z) - G (AcousticMultiIndex.zero m) z =
        ((∑ q, c q z * D (acousticTubeWord q) (u n) z) - g n (outwardFoliationFold (N n) z)) +
          (g n (outwardFoliationFold (N n) z) - g n z) + d n z := by
      rw [hd']
      ring
    rw [e₁]
    refine (abs_add_three _ _ _).trans (add_le_add_left ?_ _)
    calc _ ≤ M * (s n * R + 1 / ((n : ℝ) + 1)) * S₁ + 1 / ((n : ℝ) + 1) :=
          add_le_add (h₁.trans h₄) h₂
      _ ≤ e n * (1 + S₁) := by
          change _ ≤ (M * (s n * R + 1 / ((n : ℝ) + 1)) + 1 / ((n : ℝ) + 1)) * (1 + S₁)
          linarith
  · filter_upwards [hVae n α] with z hz hzZ
    rw [hz]
    by_cases hzX : z ∈ X n
    · rw [indicator_of_mem hzX]
      have hev : u n =ᶠ[𝓝 z] fun _ ↦ 0 := by
        have hO : IsOpen {x : ST | ‖x.2‖ < t₀} := isOpen_lt (by fun_prop) continuous_const
        filter_upwards [hO.mem_nhds hzZ] with x hx
        have hx' : ‖x.2‖ < t₀ := hx
        exact hu0 n x (by linarith [hst0 n])
      rw [(outwardFoliation_word_congr _ hev).eq_of_nhds, outwardFoliation_word_zero]
    · exact indicator_of_notMem hzX _

end NLW
