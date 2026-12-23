module

public import NLW.Acoustic.GraphCoefficientTimeExtension
public import NLW.Scalar.AdjointMetricCommutator

import NLW.Scalar.AnnularSeparation
import NLW.Scalar.FourierField
import NLW.Scalar.MeanTail
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Fourth Fourier moments for the graph metric

The spatial cutoff gives the perturbation of the identity matrix a common compact
support. Uniform spatial jets control its absolute fourth Fourier moments and
the weighted divergence commutator, including after a bounded time cutoff.
-/

public section

noncomputable section

open MeasureTheory Metric Set FourierTransform
open scoped ContDiff FourierTransform SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "S" => 𝓢(Space, ℂ)
local notation "ang" => adjointAngularFrequency (n := 3)

private theorem graph_metric_fourth_density_le {K : Set Space} (hK : IsCompact K)
    {b : S} (hs : tsupport (b : Space → ℂ) ⊆ K) {L : ℝ} (hL : 0 ≤ L)
    (hj : ∀ j ≤ 8, ∀ y, ‖iteratedFDeriv ℝ j (b : Space → ℂ) y‖ ≤ L)
    (z : Space) :
    adjointMetricFourthMoment b z ≤
      (compactFourierDecayConstant 4 K * L * (2 * Real.pi) ^ 8) *
        japaneseBracket z ^ (-4 : ℤ) := by
  let ξ := (ang).symm z
  let D := compactFourierDecayConstant 4 K * L
  have hD : 0 ≤ D := by unfold D compactFourierDecayConstant; positivity
  have hs₁ : 1 ≤ 2 * Real.pi := by linarith only [Real.two_le_pi]
  have hz : japaneseBracket z ≤ (2 * Real.pi) * japaneseBracket ξ :=
    japaneseBracket_le_mul_japaneseBracket_inv_smul hs₁ z
  have hdec := norm_fourier_le_compact_derivative_bound (n := 4) hK
    (b.smooth'.of_le (by simp)) hs hj ξ
  change ‖𝓕 (b : Space → ℂ) ξ‖ ≤ D * japaneseBracket ξ ^ (-8 : ℤ) at hdec
  rw [adjointMetricFourthMoment, SchwartzMap.fourier_coe]
  refine (mul_le_mul_of_nonneg_right hdec (by positivity)).trans ?_
  have hp := pow_le_pow_left₀ (japaneseBracket_pos z).le hz 8
  rw [mul_pow] at hp
  rw [zpow_neg, zpow_neg]
  change (D * (japaneseBracket ξ ^ (8 : ℕ))⁻¹) * japaneseBracket z ^ (4 : ℕ) ≤
    (D * (2 * Real.pi) ^ (8 : ℕ)) * (japaneseBracket z ^ (4 : ℕ))⁻¹
  have hx₈ := pow_pos (japaneseBracket_pos ξ) 8
  have hz₄ := pow_pos (japaneseBracket_pos z) 4
  rw [← div_eq_mul_inv, div_mul_eq_mul_div₀, ← div_eq_mul_inv, div_le_div_iff₀ hx₈ hz₄]
  calc
    D * japaneseBracket z ^ (4 : ℕ) * japaneseBracket z ^ (4 : ℕ) =
        D * japaneseBracket z ^ (8 : ℕ) := by ring
    _ ≤ D * ((2 * Real.pi) ^ (8 : ℕ) * japaneseBracket ξ ^ (8 : ℕ)) :=
      mul_le_mul_of_nonneg_left hp hD
    _ = _ := by ring

private theorem integrable_graph_metric_fourth_moment {b : S} {D : ℝ}
    (hD : ∀ z, adjointMetricFourthMoment b z ≤ D * japaneseBracket z ^ (-4 : ℤ)) :
    Integrable (adjointMetricFourthMoment b) ∧
      (∫ z, adjointMetricFourthMoment b z) ≤ ∫ z : Space, D * japaneseBracket z ^ (-4 : ℤ) := by
  have hnonneg (z : Space) : 0 ≤ adjointMetricFourthMoment b z :=
    mul_nonneg (norm_nonneg _) (pow_nonneg (japaneseBracket_pos z).le _)
  have ha : Continuous ((ang).symm : Space → Space) :=
    continuous_id.const_smul ((2 * Real.pi)⁻¹ : ℝ)
  have hc : Continuous (adjointMetricFourthMoment b) :=
    ((𝓕 b : S).continuous.comp ha).norm.mul
      (lipschitzWith_japaneseBracket.continuous.pow _)
  have hI := integrable_japaneseBracket_neg_four.const_mul D
  have hb := hI.mono' hc.aestronglyMeasurable (Filter.Eventually.of_forall fun z ↦ by
    rw [Real.norm_of_nonneg (hnonneg z)]
    exact hD z)
  exact ⟨hb, integral_mono hb hI hD⟩

/-- The actual extended metric entries minus the identity have jointly measurable
Schwartz slices and a common bound on their angular fourth Fourier moments.
The bound uses eight spatial jets and is uniform on the whole time axis. -/
theorem exists_graph_adjoint_metric_fourth_moments
    {t₀ r R : ℝ} (hr : 0 < r) (hrR : r < R) {ψ : ST → ℝ} {n : WithTop ℕ}
    (hn : 8 ≤ n) (hψ : GraphFixedJets t₀ R (fun _ ↦ 1) n 4 ψ)
    {w d : ℝ} (hw : 0 < w) (hd : 0 < d)
    (hwlo : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, w ≤ phaseGraphSlope 1 ψ z)
    (hdlo : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, d ≤ physicalGraphRadicand ψ z) :
    ∃ C ≥ (0 : ℝ), ∃ b : Fin 3 × Fin 3 → ℝ → S,
      (∀ k a y, b k a y =
        ((graphAdjointExtendedMatrix t₀ hr hrR ψ k.1 k.2 (a, y) - (if k.1 = k.2 then (1 : ℝ) else 0) : ℝ) : ℂ)) ∧
      (∀ k, Measurable (fun z : ST ↦ b k z.1 z.2)) ∧
      ∀ k a, Integrable (adjointMetricFourthMoment (b k a)) ∧
        (∫ z, adjointMetricFourthMoment (b k a) z) ≤ C := by
  classical
  let K := tsupport (graphSourceCutoff hr hrR)
  have hK : IsCompact K := (graph_source_cutoff_spec hr hrR).2.1
  let g (k : Fin 3 × Fin 3) := graphAdjointExtendedMatrix t₀ hr hrR ψ k.1 k.2
  let f (k : Fin 3 × Fin 3) (z : ST) := g k z - (if k.1 = k.2 then (1 : ℝ) else 0)
  have hg (k : Fin 3 × Fin 3) : GraphAdjointGlobalJets t₀ (fun _ ↦ 1) n (g k) :=
    (graph_adjoint_extended_metric_jets hr hrR (fun _ _ ↦ le_rfl)
      ((by decide : (0 : WithTop ℕ) ≤ 8).trans hn) hψ hw hd hwlo hdlo (m := 0) (by decide)).2
      k.1 k.2
  have hgs (k : Fin 3 × Fin 3) : ContDiffOn ℝ ∞ (g k) (Ioi t₀ ×ˢ univ) :=
    (contDiffOn_graph_adjoint_extended_metric hr hrR hψ.1.1.1.1.1
      (fun q hq ↦ hw.trans_le (hwlo q hq)) (fun q hq ↦ hd.trans_le (hdlo q hq))).2 k.1 k.2
  have hzero (k : Fin 3 × Fin 3) (a : ℝ) (ha : a ≤ t₀) (y : Space) : f k (a, y) = 0 := by
    simp only [f, g, graphAdjointExtendedMatrix, graphAdjointExtend, graphSourceExtend,
      ite_eq_right (not_lt.mpr ha), add_zero, sub_self]
  have hf (k : Fin 3 × Fin 3) (a : ℝ) : ContDiff ℝ ∞ (fun y ↦ f k (a, y)) := by
    by_cases ha : t₀ < a
    · exact ((hg k).smooth a ha).sub contDiff_const
    · have he : (fun y ↦ f k (a, y)) = fun _ ↦ 0 := funext (hzero k a (not_lt.mp ha))
      rw [he]
      exact contDiff_const
  let F (k : Fin 3 × Fin 3) (a : ℝ) := Complex.ofRealCLM ∘ fun y ↦ f k (a, y)
  have hs (k : Fin 3 × Fin 3) (a : ℝ) : tsupport (F k a) ⊆ K := by
    refine (closure_mono (show Function.support (F k a) ⊆
      Function.support (fun y ↦ f k (a, y)) from fun _ hy hz ↦
        hy (Complex.ofReal_eq_zero.mpr hz))).trans ?_
    exact tsupport_graph_adjoint_extend_sub_const t₀ (graphSourceCutoff hr hrR)
      ((if k.1 = k.2 then (1 : ℝ) else 0)) (graphTrialSpatialMatrix ψ k.1 k.2) a
  have hc (k : Fin 3 × Fin 3) (a : ℝ) : HasCompactSupport (F k a) :=
    hK.of_isClosed_subset isClosed_closure (hs k a)
  let b (k : Fin 3 × Fin 3) (a : ℝ) : S :=
    (hc k a).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp (hf k a))
  choose J hJ₀ hJ using fun k ↦ (hg k).bounds
  let L := ∑ k : Fin 3 × Fin 3, ∑ j ∈ Finset.range 9, (J k j + 1)
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ add_nonneg (hJ₀ _ _) zero_le_one
  have hj (k : Fin 3 × Fin 3) (a : ℝ) (j : ℕ) (hjn : j ≤ 8) (y : Space) :
      ‖iteratedFDeriv ℝ j (b k a : Space → ℂ) y‖ ≤ L := by
    change ‖iteratedFDeriv ℝ j (Complex.ofRealLI ∘ fun x ↦ f k (a, x)) y‖ ≤ L
    rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left (hf k a).contDiffAt (by simp)]
    by_cases ha : t₀ < a
    · have hjn' : (j : WithTop ℕ) ≤ 8 := by exact_mod_cast hjn
      have hjg : ‖iteratedFDeriv ℝ j (fun x ↦ g k (a, x)) y‖ ≤ J k j := by
        simpa only [one_pow, mul_one] using hJ k j (hjn'.trans hn) a ha y
      have hjf : ‖iteratedFDeriv ℝ j (fun x ↦ f k (a, x)) y‖ ≤ J k j + 1 := by
        cases j with
        | zero =>
          simp only [norm_iteratedFDeriv_zero] at hjg ⊢
          change ‖g k (a, y) - (if k.1 = k.2 then (1 : ℝ) else 0)‖ ≤ J k 0 + 1
          exact (norm_sub_le _ _).trans (add_le_add hjg (by split <;> simp))
        | succ j =>
          change ‖iteratedFDeriv ℝ (j + 1) (fun x ↦ g k (a, x) - (if k.1 = k.2 then (1 : ℝ) else 0)) y‖ ≤ _
          rw [iteratedFDeriv_sub_const_apply (Nat.succ_le_succ (Nat.zero_le j))]
          exact hjg.trans (le_add_of_nonneg_right zero_le_one)
      exact hjf.trans ((Finset.single_le_sum
        (fun i _ ↦ add_nonneg (hJ₀ k i) zero_le_one)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hjn))).trans
        (Finset.single_le_sum (fun l _ ↦ Finset.sum_nonneg fun i _ ↦
          add_nonneg (hJ₀ l i) zero_le_one) (Finset.mem_univ k)))
    · have he : (fun x ↦ f k (a, x)) = fun _ ↦ 0 := funext (hzero k a (not_lt.mp ha))
      rw [he]
      cases j with
      | zero => simpa only [norm_iteratedFDeriv_zero, norm_zero] using hL
      | succ j => simpa only [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j),
          Pi.zero_apply, norm_zero] using hL
  let D := compactFourierDecayConstant 4 K * L * (2 * Real.pi) ^ 8
  have hD : 0 ≤ D := by unfold D compactFourierDecayConstant; positivity
  refine ⟨∫ z : Space, D * japaneseBracket z ^ (-4 : ℤ),
    integral_nonneg (fun z ↦ mul_nonneg hD (zpow_nonneg (japaneseBracket_pos z).le _)),
    b, fun _ _ _ ↦ rfl, ?_, ?_⟩
  · intro k
    have he : (Ioi t₀ ×ˢ (univ : Set Space)).piecewise (f k) (fun _ ↦ 0) = f k := by
      funext z
      by_cases ha : t₀ < z.1
      · exact piecewise_eq_of_mem _ _ _ ⟨ha, mem_univ _⟩
      · have hz : z ∉ Ioi t₀ ×ˢ (univ : Set Space) := fun hz ↦ ha hz.1
        rw [piecewise_eq_of_notMem _ _ _ hz]
        exact (hzero k z.1 (not_lt.mp ha) z.2).symm
    have hm : Measurable (f k) := by
      rw [← he]
      exact ((hgs k).continuousOn.sub continuousOn_const).measurable_piecewise continuousOn_const
        (isOpen_Ioi.prod isOpen_univ).measurableSet
    exact Complex.continuous_ofReal.measurable.comp hm
  · intro k a
    exact integrable_graph_metric_fourth_moment
      (graph_metric_fourth_density_le hK (hs k a) hL (hj k a))

private theorem graph_metric_fourth_moment_smul (s : ℝ) (b : S) :
    adjointMetricFourthMoment (s • b) =
      fun z ↦ |s| * adjointMetricFourthMoment b z := by
  funext z
  simp only [adjointMetricFourthMoment, FourierTransform.fourier_smul, smul_apply,
    norm_smul, Real.norm_eq_abs, mul_assoc]

/-- The physical commutator of the graph divergence operator with the carrier
cutoff, multiplied by the carrier scale. The coefficient slices `b` represent
the perturbation of the identity. -/
@[expose] def graphAdjointMetricCommutator (H : ℝ → ℝ)
    (b : Fin 3 × Fin 3 → ℝ → S) (u : ℝ → S) (p : ST) : ℂ :=
  (H p.1 •
    (adjointMetricDivergenceSlice (fun k ↦ ((if k.1 = k.2 then (1 : ℝ) else 0) : ℂ)) (fun k ↦ b k p.1)
        (adjointCarrierQSchwartz (H p.1) (u p.1)) -
      adjointCarrierQSchwartz (H p.1)
        (adjointMetricDivergenceSlice (fun k ↦ ((if k.1 = k.2 then (1 : ℝ) else 0) : ℂ)) (fun k ↦ b k p.1) (u p.1)))) p.2

/-- The actual graph metric yields a uniform physical commutator estimate.
The same constant applies after a measurable change of the time argument and
multiplication of the perturbation by any time cutoff with absolute value at
most one. -/
theorem exists_lpNorm_graph_adjoint_metric_commutator_le
    {t₀ r R : ℝ} (hr : 0 < r) (hrR : r < R) {ψ : ST → ℝ} {n : WithTop ℕ}
    (hn : 8 ≤ n) (hψ : GraphFixedJets t₀ R (fun _ ↦ 1) n 4 ψ)
    {w d : ℝ} (hw : 0 < w) (hd : 0 < d)
    (hwlo : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, w ≤ phaseGraphSlope 1 ψ z)
    (hdlo : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, d ≤ physicalGraphRadicand ψ z) :
    ∃ C ≥ (0 : ℝ), ∃ b : Fin 3 × Fin 3 → ℝ → S,
      (∀ k a y, b k a y =
        ((graphAdjointExtendedMatrix t₀ hr hrR ψ k.1 k.2 (a, y) - (if k.1 = k.2 then (1 : ℝ) else 0) : ℝ) : ℂ)) ∧
      ∀ (τ χ : ℝ → ℝ), Measurable τ → Measurable χ → (∀ a, |χ a| ≤ 1) →
        ∀ (H : ℝ → ℝ), Measurable H → (∀ a, 0 ≤ H a) →
          ∀ (u : ℝ → S), Measurable (fun p : ST ↦ u p.1 p.2) →
            MemLp (adjointMetricOrderOneProfile u) 2 volume →
            lpNorm (graphAdjointMetricCommutator H (fun k a ↦ χ a • b k (τ a)) u) 2 volume ≤
              C * lpNorm (fun p : ST ↦ adjointMetricOrderOneSlice (u p.1) p.2) 2 volume := by
  obtain ⟨M, hM, b, hrealize, hb, hm⟩ :=
    exists_graph_adjoint_metric_fourth_moments hr hrR hn hψ hw hd hwlo hdlo
  refine ⟨(4 * ((2 * Real.pi) ^ (3 : ℕ))⁻¹) * ∑ _ : Fin 3 × Fin 3, M,
    by positivity, b, hrealize, ?_⟩
  intro τ χ hτ hχ hχ₁ H hH hH₀ u hu hu₂
  let B (k : Fin 3 × Fin 3) (a : ℝ) : S := χ a • b k (τ a)
  have hB (k : Fin 3 × Fin 3) : Measurable (fun p : ST ↦ B k p.1 p.2) :=
    (hχ.comp measurable_fst).smul
      ((hb k).comp ((hτ.comp measurable_fst).prodMk measurable_snd))
  have hBmom (k : Fin 3 × Fin 3) (a : ℝ) :
      Integrable (adjointMetricFourthMoment (B k a)) ∧
        (∫ z, adjointMetricFourthMoment (B k a) z) ≤ M := by
    change Integrable (adjointMetricFourthMoment (χ a • b k (τ a))) ∧
      (∫ z, adjointMetricFourthMoment (χ a • b k (τ a)) z) ≤ M
    rw [graph_metric_fourth_moment_smul, integral_const_mul]
    exact ⟨(hm k (τ a)).1.const_mul _, (mul_le_mul_of_nonneg_left (hm k (τ a)).2
      (abs_nonneg _)).trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right (hχ₁ a) hM)⟩
  exact lpNorm_adjointMetricDivergenceCommutator_le_physical H hH hH₀
    (fun k ↦ ((if k.1 = k.2 then (1 : ℝ) else 0) : ℂ)) B u (fun _ ↦ M) (fun _ ↦ hM) hB hu
    (fun k ↦ Filter.Eventually.of_forall (hBmom k)) hu₂

private theorem graphAdjointMetricCommutator_eq_zero_of_slice_eq_zero
    (H : ℝ → ℝ) (b : Fin 3 × Fin 3 → ℝ → S) (u : ℝ → S)
    (p : ST) (hu : u p.1 = 0) :
    graphAdjointMetricCommutator H b u p = 0 := by
  simp only [graphAdjointMetricCommutator, hu, map_zero, adjointMetricDivergenceSlice,
    adjointMetricEntry, LineDeriv.lineDerivOp_zero, smul_zero, add_zero,
    Finset.sum_const_zero, sub_zero, zero_apply]

/-- A compact time cutoff gives the graph metric used on a closed slab.
It preserves the physical commutator on inputs supported there. The
commutator constant is chosen uniformly before the slab endpoints. -/
theorem exists_lpNorm_graph_adjoint_metric_commutator_le_on_slab
    {t₀ r R : ℝ} (hr : 0 < r) (hrR : r < R) {ψ : ST → ℝ} {n : WithTop ℕ}
    (hn : 8 ≤ n) (hψ : GraphFixedJets t₀ R (fun _ ↦ 1) n 4 ψ)
    {w d : ℝ} (hw : 0 < w) (hd : 0 < d)
    (hwlo : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, w ≤ phaseGraphSlope 1 ψ z)
    (hdlo : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, d ≤ physicalGraphRadicand ψ z) :
    ∃ C ≥ (0 : ℝ), ∃ b : Fin 3 × Fin 3 → ℝ → S,
      (∀ k a y, b k a y =
        ((graphAdjointExtendedMatrix t₀ hr hrR ψ k.1 k.2 (a, y) - (if k.1 = k.2 then (1 : ℝ) else 0) : ℝ) : ℂ)) ∧
      ∀ a₁ a₂ : ℝ, t₀ < a₁ → a₁ ≤ a₂ →
        ∃ (U : Set ℝ) (χ : ℝ → ℝ), IsOpen U ∧ Icc a₁ a₂ ⊆ U ∧
          ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ (∀ a, χ a ∈ Icc 0 1) ∧
          let η := (a₁ - t₀) / 4
          let B (k : Fin 3 × Fin 3) (a : ℝ) := χ a • b k (graphCoefficientTime t₀ η a)
          (∀ k a, a ∈ U → B k a = b k a) ∧
          ∀ (H : ℝ → ℝ), Measurable H → (∀ a, 0 ≤ H a) →
            ∀ (u : ℝ → S), Measurable (fun p : ST ↦ u p.1 p.2) →
              MemLp (adjointMetricOrderOneProfile u) 2 volume →
              (∀ a, a ∉ Icc a₁ a₂ → u a = 0) →
              graphAdjointMetricCommutator H B u = graphAdjointMetricCommutator H b u ∧
              lpNorm (graphAdjointMetricCommutator H b u) 2 volume ≤
                C * lpNorm (fun p : ST ↦ adjointMetricOrderOneSlice (u p.1) p.2) 2 volume := by
  obtain ⟨C, hC, b, hrealize, hbound⟩ :=
    exists_lpNorm_graph_adjoint_metric_commutator_le hr hrR hn hψ hw hd hwlo hdlo
  refine ⟨C, hC, b, hrealize, ?_⟩
  intro a₁ a₂ ha₁ ha₂
  let η := (a₁ - t₀) / 4
  have hη : 0 < η := div_pos (sub_pos.mpr ha₁) (by norm_num)
  let l := (t₀ + 2 * η + a₁) / 2
  have hl : t₀ + 2 * η < l := by dsimp [l, η]; linarith only [ha₁]
  have hla : l < a₁ := by dsimp [l, η]; linarith only [ha₁]
  obtain ⟨χ, hχ, hχc, _, hχlo, hχhi, _⟩ :=
    Real.exists_contDiff_indicator_Icc_le_le_indicator_Ioo hl
      (show l ≤ a₂ + 1 by linarith only [hla, ha₂])
      (show a₂ + 1 < a₂ + 2 by linarith)
  let U := Ioo l (a₂ + 1)
  have hU : Icc a₁ a₂ ⊆ U := fun a ha ↦
    ⟨hla.trans_le ha.1, by linarith only [ha.2]⟩
  have hrange (a : ℝ) : χ a ∈ Icc 0 1 :=
    ⟨(indicator_nonneg (fun _ _ ↦ zero_le_one) a).trans (hχlo a),
      (hχhi a).trans (indicator_le_self' (fun _ _ ↦ zero_le_one) a)⟩
  let B (k : Fin 3 × Fin 3) (a : ℝ) := χ a • b k (graphCoefficientTime t₀ η a)
  have hsame (k : Fin 3 × Fin 3) (a : ℝ) (ha : a ∈ U) : B k a = b k a := by
    have hlow := hχlo a
    rw [indicator_of_mem (show a ∈ Icc l (a₂ + 1) from ⟨ha.1.le, ha.2.le⟩),
      Pi.one_apply] at hlow
    have hc : χ a = 1 := le_antisymm (hrange a).2 hlow
    simp only [B, hc, one_smul, graph_coefficient_time_eq hη (hl.trans ha.1).le]
  refine ⟨U, χ, isOpen_Ioo, hU, hχ, hχc, hrange, hsame, ?_⟩
  intro H hH hH₀ u hu hu₂ hus
  have heq : graphAdjointMetricCommutator H B u = graphAdjointMetricCommutator H b u := by
    funext p
    by_cases hp : p.1 ∈ Icc a₁ a₂
    · simp only [graphAdjointMetricCommutator, hsame _ _ (hU hp)]
    · rw [graphAdjointMetricCommutator_eq_zero_of_slice_eq_zero H B u p (hus _ hp),
        graphAdjointMetricCommutator_eq_zero_of_slice_eq_zero H b u p (hus _ hp)]
  refine ⟨heq, ?_⟩
  rw [← heq]
  exact hbound _ χ (contDiff_graph_coefficient_time t₀ η).continuous.measurable
    hχ.continuous.measurable (fun a ↦ (abs_of_nonneg (hrange a).1).symm ▸ (hrange a).2)
    H hH hH₀ u hu hu₂

end NLW
