module

public import NLW.Acoustic.OutwardFoliationHigher
public import NLW.Acoustic.AcousticTubeLimit
import all NLW.Acoustic.AcousticTubeLimit
import all NLW.Acoustic.TimeLineOutwardContJetMul
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weak limits of approximate outward solutions

Lemma 6.5 and Theorem 3(ii), continuation across the light cone. Approximate solutions of the
outward problem are smooth functions on growing boxes with uniform Sobolev bounds. We read a smooth
function on a box as a weak jet, and pass to a weak cluster point in the equation. Fixed
coefficients and a vanishing compact-local residual are assumed, not coefficient convergence alone.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "∇ₛ" => spacetimeBasisPartial
local notation "D" => timeLineOutwardContWordDeriv
local notation "Ω[" B "]" => SProd.sprod (Set.univ : Set ℝ) B
local notation "μ[" B "]" => volume.restrict (SProd.sprod (Set.univ : Set ℝ) B)

local instance outwardFoliationLimit_isAddHaar : (volume : Measure ST).IsAddHaarMeasure :=
  inferInstanceAs (((volume : Measure ℝ).prod (volume : Measure Space)).IsAddHaarMeasure)

private theorem outwardFoliation_abs_pairing {μ : Measure ST} (U W : Lp ℝ 2 μ) :
    Integrable (fun z ↦ |U z| * |W z|) μ ∧ ∫ z, |U z| * |W z| ∂μ ≤ ‖U‖ * ‖W‖ := by
  constructor
  · have h : Integrable (fun z ↦ U z * W z) μ := (Lp.memLp U).integrable_mul (Lp.memLp W)
    exact h.abs.congr (.of_forall fun z ↦ abs_mul _ _)
  · have h : ⟪|W|, |U|⟫_ℝ = ∫ z, |U z| * |W z| ∂μ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_abs U, Lp.coeFn_abs W] with z hU hW
      rw [hU, hW]
      rfl
    rw [← h]
    refine (real_inner_le_norm _ _).trans_eq ?_
    rw [norm_abs_eq_norm, norm_abs_eq_norm, mul_comm]

/-- Section 6.5, Theorem 3(ii): a bounded sequence of approximate solutions has a weak cluster point
solving the equation: along a proper filter `g ≤ atTop` the jets `V n` converge weakly to the
solution. The residual is measured on compact sets. -/
theorem exists_outwardFoliation_weak_limit {k : ℕ} {B : Set Space} (hB : IsOpen B)
    {Q : Type*} [Fintype Q] (ix : Q → AcousticMultiIndex k) {c : Q → ST → ℝ}
    (hc : ∀ q, ContinuousOn (c q) (Ω[B])) {M : ℝ} (hcM : ∀ q, ∀ z ∈ Ω[B], |c q z| ≤ M)
    (F : Lp ℝ 2 (μ[B])) {Z : Set ST} (hZ : MeasurableSet Z)
    {V : ℕ → AcousticSegmentJet k univ B} {K : ℝ} (hK : ∀ᶠ n in atTop, ‖V n‖ ≤ K)
    {e : ℕ → ℝ} (he₀ : ∀ n, 0 ≤ e n) (he : Tendsto e atTop (𝓝 0))
    {d : ℕ → Lp ℝ 2 (μ[B])} (hd : Tendsto (fun n ↦ ‖d n‖) atTop (𝓝 0))
    (hrow : ∀ φ : ST → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω[B] →
      ∀ᶠ n in atTop, ∀ (a b : AcousticMultiIndex k) (i : Fin 4), a.IsSuccessor b i →
        (∫ z, V n a z * ∇ₛ i φ z ∂μ[B]) = -∫ z, V n b z * φ z ∂μ[B])
    (heq : ∀ S : Set ST, IsCompact S → S ⊆ Ω[B] → ∀ᶠ n in atTop, ∀ᵐ z ∂μ[B], z ∈ S →
      |(∑ q, c q z * V n (ix q) z) - F z| ≤ e n * (1 + ∑ q, |V n (ix q) z|) + |d n z|)
    (hvan : ∀ n a, ∀ᵐ z ∂μ[B], z ∈ Z → V n a z = 0) :
    ∃ x : AcousticSegmentJet k univ B,
      (∀ (a b : AcousticMultiIndex k) (i : Fin 4), a.IsSuccessor b i →
        AcousticSegmentIBP (Ω[B]) i (x a) (x b)) ∧
      (∀ᵐ z ∂μ[B], ∑ q, c q z * x (ix q) z = F z) ∧
      (∀ a, ∀ᵐ z ∂μ[B], z ∈ Z → x a z = 0) ∧ ‖x‖ ≤ K ∧
      ∃ g : Filter ℕ, g.NeBot ∧ g ≤ atTop ∧
        Tendsto (fun n ↦ toWeakSpace ℝ (AcousticSegmentJet k univ B) (V n)) g
          (𝓝 (toWeakSpace ℝ (AcousticSegmentJet k univ B) x)) := by
  have hΩ : IsOpen (Ω[B]) := isOpen_univ.prod hB
  obtain ⟨g, x, hg, hgl, hx, hu⟩ := exists_weak_limit_of_eventually_norm_le hK
  have : g.NeBot := hg
  have hlim (a : AcousticMultiIndex k) {f : ST → ℝ} (hf : MemLp f 2 (μ[B])) :
      Tendsto (fun n ↦ ∫ z, V n a z * f z ∂μ[B]) g (𝓝 (∫ z, x a z * f z ∂μ[B])) := by
    have h := tendsto_weakSpace_iff_inner.mp
      (tendsto_weakSpace_apply (PiLp.proj (𝕜 := ℝ) 2 _ a) hu) (hf.toLp f)
    change Tendsto (fun n ↦ ⟪hf.toLp f, V n a⟫_ℝ) g (𝓝 (⟪hf.toLp f, x a⟫_ℝ)) at h
    simpa only [inner_memLp_test] using h
  refine ⟨x, fun a b i hab φ hφ hcφ hs ↦ ?_, ?_, fun a ↦ ?_, hx, g, hg, hgl, hu⟩
  · have hφ₂ : MemLp φ 2 (μ[B]) := hφ.continuous.memLp_of_hasCompactSupport hcφ
    have hd₂ : MemLp (∇ₛ i φ) 2 (μ[B]) := memLp_spacetimeBasisPartial_test i hφ hcφ
    exact tendsto_nhds_unique ((hlim a hd₂).congr'
      (((hrow φ hφ hcφ hs).filter_mono hgl).mono fun n hn ↦ hn a b i hab)) (hlim b hφ₂).neg
  · -- the equation, tested
    have hcm (q : Q) : AEStronglyMeasurable (c q) (μ[B]) :=
      (hc q).aestronglyMeasurable hΩ.measurableSet
    have hcL (q : Q) {f : ST → ℝ} (hf : MemLp f 2 (μ[B])) :
        MemLp (fun z ↦ c q z * f z) 2 (μ[B]) := by
      refine hf.of_le_mul (c := M) ((hcm q).mul hf.aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hcM q z hz) (norm_nonneg _)
    let r : ST → ℝ := fun z ↦ (∑ q, c q z * x (ix q) z) - F z
    have hr : MemLp r 2 (μ[B]) :=
      (memLp_finsetSum _ fun q _ ↦ hcL q (Lp.memLp (x (ix q)))).sub (Lp.memLp F)
    have hzero := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := (volume : Measure ST))
      (locallyIntegrableOn_of_locallyIntegrable_restrict (hr.locallyIntegrable one_le_two))
      fun φ hφ hcφ hs ↦ ?_
    · refine (ae_restrict_iff' hΩ.measurableSet).mpr ?_
      filter_upwards [hzero] with z hz hzΩ
      exact sub_eq_zero.mp (hz hzΩ)
    have hφ₂ : MemLp φ 2 (μ[B]) := hφ.continuous.memLp_of_hasCompactSupport hcφ
    have hφ₁ : Integrable φ (μ[B]) := hφ.continuous.integrable_of_hasCompactSupport hcφ
    let P : Lp ℝ 2 (μ[B]) := hφ₂.toLp φ
    have hP : (P : ST → ℝ) =ᵐ[μ[B]] φ := hφ₂.coeFn_toLp
    have hout (z : ST) (hz : z ∉ Ω[B]) : φ z = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hz (hs h)
    have h₀ : ∫ z, φ z • r z = ∫ z, r z * φ z ∂μ[B] := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (f := fun z ↦ r z * φ z)
        fun z hz ↦ by rw [hout z hz, mul_zero]]
      exact integral_congr_ae (.of_forall fun z ↦ mul_comm _ _)
    have hexp (y : AcousticSegmentJet k univ B) :
        Integrable (fun z ↦ ((∑ q, c q z * y (ix q) z) - F z) * φ z) (μ[B]) ∧
        ∫ z, ((∑ q, c q z * y (ix q) z) - F z) * φ z ∂μ[B] =
          (∑ q, ∫ z, y (ix q) z * (c q z * φ z) ∂μ[B]) - ∫ z, F z * φ z ∂μ[B] := by
      have i₁ (q : Q) : Integrable (fun z ↦ y (ix q) z * (c q z * φ z)) (μ[B]) :=
        (Lp.memLp (y (ix q))).integrable_mul (hcL q hφ₂)
      have i₂ : Integrable (fun z ↦ F z * φ z) (μ[B]) := (Lp.memLp F).integrable_mul hφ₂
      have hpt (z : ST) : ((∑ q, c q z * y (ix q) z) - F z) * φ z =
          (∑ q, y (ix q) z * (c q z * φ z)) - F z * φ z := by
        rw [sub_mul, Finset.sum_mul]
        exact congrArg (· - F z * φ z) (Finset.sum_congr rfl fun q _ ↦ by ring)
      have i₃ := integrable_finsetSum Finset.univ fun q _ ↦ i₁ q
      constructor
      · exact (i₃.sub i₂).congr (.of_forall fun z ↦ (hpt z).symm)
      · rw [integral_congr_ae (.of_forall hpt), integral_sub i₃ i₂,
          integral_finsetSum _ fun q _ ↦ i₁ q]
    have h₁ : Tendsto (fun n ↦ ∫ z, ((∑ q, c q z * V n (ix q) z) - F z) * φ z ∂μ[B]) g
        (𝓝 (∫ z, r z * φ z ∂μ[B])) := by
      rw [show ∫ z, r z * φ z ∂μ[B] = _ from (hexp x).2]
      simp only [fun n ↦ (hexp (V n)).2]
      exact (tendsto_finsetSum _ fun q _ ↦ hlim (ix q) (hcL q hφ₂)).sub_const _
    let A : ℝ := (∫ z, |φ z| ∂μ[B]) + Fintype.card Q * (K * ‖P‖)
    have hbound : ∀ᶠ n in atTop,
        |∫ z, ((∑ q, c q z * V n (ix q) z) - F z) * φ z ∂μ[B]| ≤ e n * A + ‖d n‖ * ‖P‖ := by
      filter_upwards [heq _ hcφ hs, hK] with n hn hKn
      have j₁ (q : Q) := outwardFoliation_abs_pairing (V n (ix q)) P
      have j₂ := outwardFoliation_abs_pairing (d n) P
      have j₃ := integrable_finsetSum Finset.univ fun q _ ↦ (j₁ q).1
      have j₄ : Integrable (fun z ↦ e n * (|φ z| + ∑ q, |V n (ix q) z| * |P z|)) (μ[B]) :=
        (hφ₁.abs.add j₃).const_mul _
      have i₁ : Integrable (fun z ↦ e n * (|φ z| + ∑ q, |V n (ix q) z| * |P z|) +
          |d n z| * |P z|) (μ[B]) := j₄.add j₂.1
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le i₁ ?_).trans ?_
      · filter_upwards [hn, hP] with z hz hPz
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, hPz]
        by_cases hzS : z ∈ tsupport φ
        · refine (mul_le_mul_of_nonneg_right (hz hzS) (abs_nonneg _)).trans_eq ?_
          rw [← Finset.sum_mul]
          ring
        · rw [image_eq_zero_of_notMem_tsupport hzS]
          simp
      · rw [integral_add j₄ j₂.1, integral_const_mul,
          integral_add hφ₁.abs j₃, integral_finsetSum _ fun q _ ↦ (j₁ q).1]
        refine add_le_add (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _) (he₀ n)) j₂.2
        refine (Finset.sum_le_card_nsmul _ _ (K * ‖P‖) fun q _ ↦ (j₁ q).2.trans
          (mul_le_mul_of_nonneg_right ((PiLp.norm_apply_le _ _).trans hKn)
            (norm_nonneg _))).trans_eq ?_
        rw [Finset.card_univ, nsmul_eq_mul]
    have h₂ : Tendsto (fun n ↦ e n * A + ‖d n‖ * ‖P‖) atTop (𝓝 0) := by
      simpa using (he.mul_const A).add (hd.mul_const ‖P‖)
    have h₃ : Tendsto (fun n ↦ ∫ z, ((∑ q, c q z * V n (ix q) z) - F z) * φ z ∂μ[B]) atTop
        (𝓝 0) := squeeze_zero_norm' hbound h₂
    rw [h₀]
    exact tendsto_nhds_unique h₁ (h₃.mono_left hgl)
  · have hf : MemLp (Z.indicator (x a)) 2 (μ[B]) := (Lp.memLp (x a)).indicator hZ.nullMeasurableSet
    have h₁ (n : ℕ) : ∫ z, V n a z * Z.indicator (x a) z ∂μ[B] = 0 := by
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hvan n a] with z hz
      by_cases hzZ : z ∈ Z
      · rw [hz hzZ, zero_mul, Pi.zero_apply]
      · rw [indicator_of_notMem hzZ, mul_zero, Pi.zero_apply]
    have h₂ : ∫ z, x a z * Z.indicator (x a) z ∂μ[B] = 0 :=
      tendsto_nhds_unique (hlim a hf) (by simp only [h₁]; exact tendsto_const_nhds)
    have h₃ (z : ST) : 0 ≤ x a z * Z.indicator (x a) z := by
      by_cases hzZ : z ∈ Z
      · rw [indicator_of_mem hzZ]; exact mul_self_nonneg _
      · rw [indicator_of_notMem hzZ, mul_zero]
    have h₄ := (integral_eq_zero_iff_of_nonneg h₃ ((Lp.memLp (x a)).integrable_mul hf)).mp h₂
    filter_upwards [h₄] with z hz hzZ
    rw [Pi.zero_apply, indicator_of_mem hzZ] at hz
    exact mul_self_eq_zero.mp hz

/-- The canonical list of directions of a multiindex. -/
def outwardFoliationIndexWord {k : ℕ} (a : AcousticMultiIndex k) : List (Fin 4) :=
  timeLineOutwardContWord fun j ↦ (a.val j : ℕ)

theorem outwardFoliationIndexWord_length_le {k : ℕ} (a : AcousticMultiIndex k) :
    (outwardFoliationIndexWord a).length ≤ k :=
  (length_timeLineOutwardContWord _).trans_le a.property

theorem count_outwardFoliationIndexWord {k : ℕ} (a : AcousticMultiIndex k) (j : Fin 4) :
    (outwardFoliationIndexWord a).count j = a.val j :=
  count_timeLineOutwardContWord _ j

/-- Section 6.5, Theorem 3(ii): the derivatives of a smooth function on a compact box as a weak jet.
The rows hold against tests supported in the box. -/
theorem exists_outwardFoliation_box_jet {k : ℕ} {B : Set Space} (hB : IsOpen B) {S : Set ST}
    (hS : IsCompact S) {u : ST → ℝ} (hu : ContDiff ℝ (k : ℕ) u) :
    ∃ V : AcousticSegmentJet k univ B,
      (∀ a, (V a : ST → ℝ) =ᵐ[μ[B]] S.indicator (D (outwardFoliationIndexWord a) u)) ∧
      ‖V‖ ^ 2 ≤ ∑ a : AcousticMultiIndex k, ∫ z in S, D (outwardFoliationIndexWord a) u z ^ 2 ∧
      ∀ φ : ST → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ S →
        tsupport φ ⊆ Ω[B] → ∀ (a b : AcousticMultiIndex k) (i : Fin 4), a.IsSuccessor b i →
          (∫ z, V a z * ∇ₛ i φ z ∂μ[B]) = -∫ z, V b z * φ z ∂μ[B] := by
  have hΩ : MeasurableSet (Ω[B]) := MeasurableSet.univ.prod hB.measurableSet
  have hcont (a : AcousticMultiIndex k) : Continuous (D (outwardFoliationIndexWord a) u) :=
    (contDiff_outwardFoliation_word (n := 0) _ (hu.of_le (by
      exact_mod_cast (Nat.zero_add _).trans_le (outwardFoliationIndexWord_length_le a)))).continuous
  have hsq (a : AcousticMultiIndex k) :
      IntegrableOn (fun z ↦ D (outwardFoliationIndexWord a) u z ^ 2) S :=
    ((hcont a).pow 2).continuousOn.integrableOn_compact hS
  have hmem (a : AcousticMultiIndex k) :
      MemLp (S.indicator (D (outwardFoliationIndexWord a) u)) 2 volume :=
    (memLp_indicator_iff_restrict hS.measurableSet.nullMeasurableSet).mpr
      ((memLp_two_iff_integrable_sq (hcont a).aestronglyMeasurable).mpr (hsq a))
  have hmem' (a : AcousticMultiIndex k) := (hmem a).mono_measure
    (Measure.restrict_le_self (s := Ω[B]))
  let V : AcousticSegmentJet k univ B := WithLp.toLp 2 fun a ↦ (hmem' a).toLp _
  have hV (a : AcousticMultiIndex k) :
      (V a : ST → ℝ) =ᵐ[μ[B]] S.indicator (D (outwardFoliationIndexWord a) u) :=
    (hmem' a).coeFn_toLp
  refine ⟨V, hV, ?_, fun φ hφ hcφ hsS hsΩ a b i hab ↦ ?_⟩
  · rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    have h₁ : ‖V a‖ ^ 2 = ∫ z, S.indicator (D (outwardFoliationIndexWord a) u) z ^ 2 ∂μ[B] := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hV a] with z hz
      rw [hz]
      exact (sq _).symm
    have h₂ : (fun z ↦ S.indicator (D (outwardFoliationIndexWord a) u) z ^ 2) =
        S.indicator fun z ↦ D (outwardFoliationIndexWord a) u z ^ 2 := by
      funext z
      by_cases hz : z ∈ S
      · rw [indicator_of_mem hz, indicator_of_mem hz]
      · rw [indicator_of_notMem hz, indicator_of_notMem hz]; norm_num
    rw [h₁, h₂, ← integral_indicator hS.measurableSet]
    exact setIntegral_le_integral ((integrable_indicator_iff hS.measurableSet).mpr (hsq a))
      (.of_forall fun z ↦ indicator_nonneg (fun z _ ↦ sq_nonneg _) z)
  · -- the integrals reduce to the whole space
    have hred (a : AcousticMultiIndex k) (f : ST → ℝ) (hf : ∀ z, z ∉ tsupport φ → f z = 0) :
        ∫ z, V a z * f z ∂μ[B] = ∫ z, D (outwardFoliationIndexWord a) u z * f z := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω[B])
        (f := fun z ↦ D (outwardFoliationIndexWord a) u z * f z)
          fun z hz ↦ by rw [hf z fun h ↦ hz (hsΩ h), mul_zero]]
      refine integral_congr_ae ?_
      filter_upwards [hV a] with z hz
      rw [hz]
      by_cases hzS : z ∈ S
      · rw [indicator_of_mem hzS]
      · rw [hf z fun h ↦ hzS (hsS h), mul_zero, mul_zero]
    have hdφ (z : ST) (hz : z ∉ tsupport φ) : ∇ₛ i φ z = 0 := by
      rw [spacetimeBasisPartial, fderiv_of_notMem_tsupport ℝ hz]
      rfl
    rw [hred a _ hdφ, hred b φ fun z hz ↦ image_eq_zero_of_notMem_tsupport hz]
    -- the derivative of the entry `a` is the entry `b`
    have hlen : (outwardFoliationIndexWord a).length + 1 ≤ k := by
      have h := outwardFoliationIndexWord_length_le b
      rw [outwardFoliationIndexWord, length_timeLineOutwardContWord] at h ⊢
      have hs : ∑ j, (b.val j : ℕ) = (∑ j, (a.val j : ℕ)) + 1 := by
        simp only [hab _, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      omega
    have hperm : (i :: outwardFoliationIndexWord a).Perm (outwardFoliationIndexWord b) := by
      refine List.perm_iff_count.mpr fun j ↦ ?_
      rw [List.count_cons, count_outwardFoliationIndexWord, count_outwardFoliationIndexWord, hab j]
      simp only [beq_iff_eq, eq_comm (a := i)]
    have hb : D (outwardFoliationIndexWord b) u = ∇ₛ i (D (outwardFoliationIndexWord a) u) := by
      rw [← outwardFoliation_word_perm hperm (hu.of_le (by exact_mod_cast hlen))]
      exact outwardFoliation_word_cons i _ u
    have ha₁ : ContDiff ℝ (1 : ℕ) (D (outwardFoliationIndexWord a) u) :=
      contDiff_outwardFoliation_word _ (hu.of_le (by
        exact_mod_cast (show 1 + (outwardFoliationIndexWord a).length ≤ k by omega)))
    have hdc : Continuous (∇ₛ i φ) := (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hac : Continuous (∇ₛ i (D (outwardFoliationIndexWord a) u)) := hb ▸ hcont b
    rw [hb]
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
      ((hac.mul hφ.continuous).integrable_of_hasCompactSupport hcφ.mul_left)
      (((hcont a).mul hdc).integrable_of_hasCompactSupport
        (hcφ.fderiv_apply ℝ (spacetimeBasisDirection i)).mul_left)
      (((hcont a).mul hφ.continuous).integrable_of_hasCompactSupport hcφ.mul_left)
      (fun z _ ↦ ha₁.differentiable (by simp) z) (fun z _ ↦ hφ.differentiable (by simp) z)

end NLW
