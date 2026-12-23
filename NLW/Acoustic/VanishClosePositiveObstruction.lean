module

public import NLW.Acoustic.VanishClosePositiveBasic

import all NLW.Acoustic.VanishCloseGapExtraction
import all NLW.Acoustic.VanishCloseGapExtractionWeak
import all NLW.Acoustic.VanishCloseGapExtractionFast
import all NLW.Acoustic.GraphJoinRealizedLarge
import all NLW.Acoustic.GraphJoinRealizedSigned
import all NLW.Scalar.WeylJointExtraction
import all NLW.Scalar.AdjointCoercivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The covariance at every slot is too strong for the basic extraction

Section 8.5: the cutoff `Π₁` acts on both entries of the pair and its transition lies below the
support of the tests. In the basic extraction only the second entry is cut off, at `H ⟨ξ⟩ ≈ 1`. At
smaller slots the matrix measure is `diag (ν₀, 0)`, and the test with constant off-diagonal entries
in (8.24) gives `∫ φ (k + 𝒱 / k) dν₀ = 0`.

* `VanishCloseGapFastExtraction.measure_slots_eq_zero_of_prelimit`: if the second
  diagonal measure has no mass at small slots, then the covariance at every slot
  excludes the first one there too.
* `vanishClosePositive_basic_prelimit_measure_eq_zero`: for the basic extraction
  `VanishCloseGapPrelimitCovariance` therefore implies that the gradient measure vanishes on an
  explicit range of positive slots. This is part of the conclusion of step 1 of the proof of
  Proposition 8.1 and is not available before it, so the predicate has to be replaced by
  `VanishClosePositiveSlotCovariance` with a lower cutoff.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexOrder ContDiff FourierTransform InnerProductSpace Matrix
  Matrix.Norms.Elementwise NNReal Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "CMat" => Matrix (Fin 2) (Fin 2) ℂ
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

private theorem vanishClosePositive_probe_diagonal (x y : ℝ) (j : Fin 4) :
    vanishCloseGapProbe j !![(x : ℂ), 0; 0, (y : ℂ)] = ![x, y, 0, 0] j := by
  change (Matrix.trace (_ * weylPolarizationMatrix (Pi.single j 1))).re = _
  fin_cases j <;>
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, weylPolarizationMatrix]

/-- The four probes of the frozen symbol for the constant off-diagonal test. -/
private theorem vanishClosePositive_probe_offDiag (V : C(ℝ, ℝ)) (r k : ℝ) (t : Circle)
    (j : Fin 4) :
    vanishCloseGapProbe j (vanishCloseGapMatrix V (fun _ ↦ !![0, 1; 1, 0]) r k t) =
      ![-(2 * r ^ 2 * (k + V (Complex.arg t) / k)), 2 * k, 0, 0] j := by
  have hd : deriv (fun _ : ℝ ↦ (!![0, 1; 1, 0] : CMat)) (Complex.arg t) = 0 :=
    deriv_const _ _
  have hm : vanishCloseGapMatrix V (fun _ ↦ !![0, 1; 1, 0]) r k t =
      !![((-(2 * r ^ 2 * (k + V (Complex.arg t) / k)) : ℝ) : ℂ), 0; 0, ((2 * k : ℝ) : ℂ)] := by
    let q : ℝ := -k - V (Complex.arg t) / k
    have hA : complexScaledHillGenerator k (V (Complex.arg t)) = !![0, (k : ℂ); (q : ℂ), 0] := by
      ext i l
      fin_cases i <;> fin_cases l <;> simp [complexScaledHillGenerator, scaledHillGenerator, q]
    have hA' : (!![0, (k : ℂ); (q : ℂ), 0] : CMat)ᴴ = !![0, (q : ℂ); (k : ℂ), 0] := by
      ext i l
      fin_cases i <;> fin_cases l <;> simp [Matrix.conjTranspose_apply]
    have hq : -(2 * r ^ 2 * (k + V (Complex.arg t) / k)) = 2 * r ^ 2 * q := by
      simp only [q]
      ring
    unfold vanishCloseGapMatrix covarianceOperator vanishCloseGapRoot
    rw [hd, hA, hA', hq]
    generalize q = q
    ext i l
    fin_cases i <;> fin_cases l <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  rw [hm, vanishClosePositive_probe_diagonal]

/-- (8.24): where the second diagonal measure vanishes, the covariance at every slot forces the
first one to vanish. -/
theorem VanishCloseGapFastExtraction.measure_slots_eq_zero_of_prelimit {outer : ℝ}
    {ho : 0 < outer} {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
    {phase : ℕ → ℝ → WeylPhaseAmbient} {H : ℕ → ℝ → ℝ} {θ : ℕ → ℝ → Circle} {Z Y : ℕ → ST → ℂ}
    {μ : Fin 4 → Measure (Carrier outer)}
    (E : VanishCloseGapFastExtraction ho B phase H θ Z Y μ)
    {V : C(ℝ, ℝ)} (hV : Periodic V (2 * Real.pi)) (hV₀ : ∀ t, 0 ≤ V t)
    {f r : (Carrier outer) → ℝ} (hf : Continuous f) (hf₀ : ∀ x, 0 < f x) (hr : Continuous r)
    (hr₀ : ∀ x, 0 < r x) (h : VanishCloseGapPrelimitCovariance V ho B phase H θ Z Y f r)
    {a : ℝ} (ha : a < 1) (hμ : μ 1 {x : Carrier outer | x.val.2.2.2.1 < a} = 0) :
    μ 0 {x : Carrier outer | 0 < x.val.2.2.2.1 ∧ x.val.2.2.2.1 < a} = 0 := by
  have := E.isFiniteMeasure
  have hu : Measurable fun x : Carrier outer ↦ x.val.2.2.2.1 := measurable_carrier_u
  have key (s : ℝ) (hs : 0 < s) :
      μ 0 {x : Carrier outer | s < x.val.2.2.2.1 ∧ x.val.2.2.2.1 < a} = 0 := by
    let φ (x : WeylTestAmbient) : ℝ :=
      expNegInvGlue (x.2.2.2.1 - s) * expNegInvGlue (a - x.2.2.2.1)
    have hφ : ContDiff ℝ ∞ φ :=
      (expNegInvGlue.contDiff.comp ((by fun_prop : ContDiff ℝ ∞ fun x : WeylTestAmbient ↦
        x.2.2.2.1).sub contDiff_const)).mul (expNegInvGlue.contDiff.comp
          (contDiff_const.sub (by fun_prop)))
    have hφs (x : WeylTestAmbient) (hx : φ x ≠ 0) : x.2.2.2.1 ∈ Icc s a := by
      constructor
      · by_contra hn
        exact left_ne_zero_of_mul hx (expNegInvGlue.zero_of_nonpos (by linarith))
      · by_contra hn
        exact right_ne_zero_of_mul hx (expNegInvGlue.zero_of_nonpos (by linarith))
    have hφ₀ (x : WeylTestAmbient) : 0 ≤ φ x :=
      mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)
    let R (_ : ℝ) : CMat := !![0, 1; 1, 0]
    have hR : ContDiff ℝ ∞ R := contDiff_const
    have hherm (t : ℝ) : (R t).IsHermitian := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [R, Matrix.conjTranspose_apply]
    have hint := E.integral_symbol_eq_zero hV hf hf₀ hr h hs ha hφ hφs hR (fun _ ↦ rfl) hherm
    let k (z : Circle × Carrier outer) := f z.2 * graphJoinCompactMagnitude z.2.val
    let M (z : Circle × Carrier outer) : CMat := vanishCloseGapMatrix V R (r z.2) (k z) z.1
    have hcont (j : Fin 4) : Continuous fun z : Circle × Carrier outer ↦
        vanishCloseGapProbe j (φ z.2.val • M z) :=
      (vanishCloseGapProbe j).continuous.comp (continuous_vanishCloseGap_weighted hV hR
        (fun _ ↦ rfl) hf hf₀ hr (φ := fun x ↦ φ x.val)
        (hφ.continuous.comp continuous_subtypeVal) hs ha fun x hx ↦ hφs _ hx)
    have hprobe (j : Fin 4) (z : Circle × Carrier outer) :
        vanishCloseGapProbe j (φ z.2.val • M z) = φ z.2.val *
          ![-(2 * r z.2 ^ 2 * (k z + V (Complex.arg z.1) / k z)), 2 * k z, 0, 0] j := by
      rw [map_smul, smul_eq_mul]
      exact congrArg _ (vanishClosePositive_probe_offDiag V _ _ _ j)
    change (∑ j, ∫ z, vanishCloseGapProbe j (φ z.2.val • M z) ∂E.ν j) = 0 at hint
    have h₁ : ∫ z, vanishCloseGapProbe 1 (φ z.2.val • M z) ∂E.ν 1 = 0 := by
      refine integral_eq_zero_of_ae ?_
      have hnull : E.ν 1 (Prod.snd ⁻¹' {x : Carrier outer | x.val.2.2.2.1 < a}) = 0 := by
        rw [← Measure.map_apply measurable_snd (measurableSet_lt hu measurable_const), E.map_snd 1]
        exact hμ
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with z hz
      have hφz : φ z.2.val = 0 := by
        change expNegInvGlue _ * expNegInvGlue _ = 0
        rw [expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr (not_lt.mp hz)), mul_zero]
      rw [hφz, zero_smul, map_zero]
      rfl
    have h₂ (j : Fin 4) (hj : j = 2 ∨ j = 3) :
        ∫ z, vanishCloseGapProbe j (φ z.2.val • M z) ∂E.ν j = 0 := by
      refine integral_eq_zero_of_ae (.of_forall fun z ↦ ?_)
      change vanishCloseGapProbe j (φ z.2.val • M z) = 0
      rw [hprobe]
      rcases hj with rfl | rfl <;> simp
    rw [Fin.sum_univ_four, h₁, h₂ 2 (.inl rfl), h₂ 3 (.inr rfl), add_zero, add_zero, add_zero]
      at hint
    have hneg (z : Circle × Carrier outer) :
        0 ≤ -vanishCloseGapProbe 0 (φ z.2.val • M z) ∧
          (φ z.2.val ≠ 0 → 0 < -vanishCloseGapProbe 0 (φ z.2.val • M z)) := by
      have he : -vanishCloseGapProbe 0 (φ z.2.val • M z) =
          φ z.2.val * (2 * r z.2 ^ 2 * (k z + V (Complex.arg z.1) / k z)) := by
        rw [hprobe]
        simp
      rw [he]
      by_cases hz : φ z.2.val = 0
      · simp [hz]
      · have hs' := hφs _ hz
        have hk : 0 < k z := mul_pos (hf₀ _)
          (div_pos (hs.trans_le hs'.1) (sub_pos.mpr (hs'.2.trans_lt ha)))
        have hp : 0 < φ z.2.val * (2 * r z.2 ^ 2 * (k z + V (Complex.arg z.1) / k z)) :=
          mul_pos ((hφ₀ _).lt_of_ne' hz) (mul_pos (by have := hr₀ z.2; positivity)
            (add_pos_of_pos_of_nonneg hk (div_nonneg (hV₀ _) hk.le)))
        exact ⟨hp.le, fun _ ↦ hp⟩
    have hi : Integrable (fun z ↦ -vanishCloseGapProbe 0 (φ z.2.val • M z)) (E.ν 0) :=
      ((hcont 0).neg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hz : (∫ z, -vanishCloseGapProbe 0 (φ z.2.val • M z) ∂E.ν 0) = 0 := by
      rw [integral_neg, hint, neg_zero]
    have hae := (integral_eq_zero_iff_of_nonneg (fun z ↦ (hneg z).1) hi).mp hz
    have hms : MeasurableSet {x : Carrier outer | s < x.val.2.2.2.1 ∧ x.val.2.2.2.1 < a} :=
      (measurableSet_lt measurable_const hu).inter (measurableSet_lt hu measurable_const)
    rw [← E.map_snd 0, Measure.map_apply measurable_snd hms]
    refine measure_mono_null (fun z hz ↦ ?_) (ae_iff.mp hae)
    refine ((hneg z).2 (mul_pos ?_ ?_).ne').ne'
    · exact expNegInvGlue.pos_of_pos (sub_pos.mpr hz.1)
    · exact expNegInvGlue.pos_of_pos (sub_pos.mpr hz.2)
  refine measure_mono_null (t := ⋃ n : ℕ, {x : Carrier outer |
    1 / ((n : ℝ) + 1) < x.val.2.2.2.1 ∧ x.val.2.2.2.1 < a}) (fun x hx ↦ ?_)
      (measure_iUnion_null fun n ↦ key _ (by positivity))
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx.1
  exact mem_iUnion.mpr ⟨n, hn, hx.2⟩

/-- Section 8.5: for the basic extraction, whose second field vanishes for `H ⟨ξ⟩ ≤ 1`, the
covariance at every slot implies that the gradient measure `μ 0` has no mass at slots in `(0, a)`,
for an explicit `a` depending only on the ellipticity constant. -/
theorem vanishClosePositive_basic_prelimit_measure_eq_zero
    {outer δ : ℝ} (ho : 0 < outer) (hδ : 0 ≤ δ) {h : ℕ → ℝ}
    (hh : ∀ n, h n ∈ Ioc (0 : ℝ) 1) (hh₀ : Tendsto h atTop (𝓝 0))
    {v : ℕ → CT → ℂ} (hv : ∀ n, IsAdjointTest (graphJoinTestBall outer) (v n))
    {D : ℕ → Fin 3 → CT → ℝ} (hD : ∀ n i, ContDiff ℝ ∞ (D n i))
    (rate : ℝ × ℝ) (L₁ L₂ : ℝ)
    {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ : ℝ}
    (hκ : 0 < κ) (hB : ContDiff ℝ ∞ B)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (B (p, y) x))
    (hsat : ∃ M, ∀ n, lpNorm (fun z : ST ↦ carrierR (carrierScale (h n) δ z.1)
      (adjointAngularFrequency z.2) • scalarSpatialFourier (scalarTransport (D n) (v n)) z)
      2 MST ≤ M)
    {σ : ℕ → ℕ} (hσ : StrictMono σ) {μ : Fin 4 → Measure (Carrier outer)}
    (hμ : ∀ j, IsFiniteMeasure (μ j))
    {V : C(ℝ, ℝ)} (hV : Periodic V (2 * Real.pi)) (hV₀ : ∀ t, 0 ≤ V t)
    {f r : (Carrier outer) → ℝ} (hf : Continuous f) (hf₀ : ∀ x, 0 < f x) (hr : Continuous r)
    (hr₀ : ∀ x, 0 < r x) {a : ℝ} (ha : a < 1) (haκ : a / (1 - a) < √(min 1 κ) / 2) :
    let H n := carrierScale (h n) δ
    let phase := graphJoinLargeRebasedPhase rate L₁ L₂ 0
    let Z n (z : ST) := scalarBracketFrequency z.2 • scalarSpatialFourier (v n) z
    let T n := scalarSpatialFourier (scalarTransport (D n) (v n))
    let Y n (z : ST) := carrierP (fun t ↦ Real.smoothTransition (t - 1)) (H n z.1) z.2 • T n z
    (∀ {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
      Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) B
        (graphSourceCutoff ho (lt_add_one outer))
        (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) q phase
        (H (σ n)) (fun a ↦ max 1 (Real.log (1 / H (σ n) a))) (Y (σ n))) atTop
        (𝓝 (∫ x : Carrier outer, q x ∂μ 1))) →
    ∀ _ : VanishCloseGapFastExtraction ho B (fun _ ↦ phase) (H ∘ σ)
      (fun n ↦ vanishCloseGapAngle δ (h (σ n))) (Z ∘ σ) (Y ∘ σ) μ,
    VanishCloseGapPrelimitCovariance V ho B (fun _ ↦ phase) (H ∘ σ)
      (fun n ↦ vanishCloseGapAngle δ (h (σ n))) (Z ∘ σ) (Y ∘ σ) f r →
    μ 0 {x : Carrier outer | 0 < x.val.2.2.2.1 ∧ x.val.2.2.2.1 < a} = 0 := by
  intro H phase Z T Y hpair E hcov
  refine E.measure_slots_eq_zero_of_prelimit hV hV₀ hf hf₀ hr hr₀ hcov ha ?_
  have := hμ 1
  obtain ⟨M, hM⟩ := hsat
  obtain ⟨hχs, hχc, -, -, hχ₁⟩ := graph_source_cutoff_spec ho (lt_add_one outer)
  let χ₁ (x : Space) : ℂ := graphSourceCutoff ho (lt_add_one outer) x
  have hχ₁c : HasCompactSupport χ₁ := hχc.mono (fun x hx hz ↦ hx (by
    change (graphSourceCutoff ho (lt_add_one outer) x : ℂ) = 0
    rw [hz, Complex.ofReal_zero]))
  let κ₀ := hχ₁c.toSchwartzMap (Complex.ofRealCLM.contDiff.comp hχs)
  have hκ₀ (x : Space) (hx : x ∈ ball (0 : Space) outer) : κ₀ x = 1 := by
    change (graphSourceCutoff ho (lt_add_one outer) x : ℂ) = 1
    rw [hχ₁ x (ball_subset_closedBall hx), Complex.ofReal_one]
  have ht := graph_join_basic_high_transport_tightness hδ (fun n ↦ hh (σ n))
    (hh₀.comp hσ.tendsto_atTop) (fun n ↦ hv (σ n)) (fun n ↦ hD (σ n)) κ₀ hκ₀
    ⟨M, fun n ↦ hM (σ n)⟩
  have hphase : Measurable phase := by
    apply Continuous.measurable
    unfold phase graphJoinLargeRebasedPhase
    fun_prop
  have hHm (n : ℕ) : Measurable (H n) := (scale_continuous (h n) δ).measurable
  refine vanishClosePositive_measure_slots_eq_zero ho hκ hB hEll (phase := fun _ ↦ phase)
    (fun _ ↦ hphase) (fun _ a ↦ graph_join_large_rebased_phase_mem rate L₁ L₂ 0 a)
    (H := fun n ↦ H (σ n)) (fun n ↦ hHm _) (fun n a ↦ (scale_pos (hh _).1 δ a).le)
    (N := fun n a ↦ max 1 (Real.log (1 / H (σ n) a)))
    (fun n ↦ measurable_const.max ((measurable_const.div (hHm _)).log))
    (fun n a ↦ zero_lt_one.trans_le (le_max_left 1 _)) (h := fun n ↦ h (σ n))
    (hh₀.comp hσ.tendsto_atTop)
    (fun n a ha ↦ (carrierScale_mem_Icc (hh _).1.le hδ ha.le).2) (Y := fun n ↦ Y (σ n))
    ht.1 ht.2.1 (fun n x hx ↦ ⟨?_, ?_⟩) (fun hq ↦ hpair hq) ha haκ
  · by_contra hn
    exact hx (graph_join_basic_signed_fields_zero_before (hv (σ n)) (hD (σ n)) (H (σ n))
      (not_lt.mp hn) x.2).2
  · by_contra hn
    refine hx ?_
    change Real.smoothTransition (H (σ n) x.1 * japaneseBracket x.2 - 1) • T (σ n) x = 0
    rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_smul]

end NLW
