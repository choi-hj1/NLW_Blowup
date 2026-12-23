module

public import NLW.Acoustic.GraphAdjointExtension
public import NLW.Scalar.WeylMetricGradient

import NLW.Acoustic.GraphMetricEllipticity
import NLW.Scalar.AnnularSeparation
import NLW.Scalar.NarrowGapSymbolJets
import NLW.Scalar.FourierField
import NLW.Scalar.SliceMeasurable
import NLW.Scalar.HighRiccatiWeylEnvelope
public import NLW.Scalar.HighSignedReconstruction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Gradient energy for the extended graph metric

The spatial Weyl action of the metric square root has squared norm equal to
the physical metric gradient form plus mass up to a uniform error bounded
by the squared mass. All Fourier shifts use Mathlib's `2π` convention.
The zero shift retains the constant exterior contribution.
-/

public section

namespace NLW

open MeasureTheory FourierTransform Set Metric Filter
open scoped ContDiff ENNReal ComplexConjugate RealInnerProductSpace Topology LineDeriv

noncomputable section

local notation "ST" => ℝ × Space

/-- The spatial principal symbol in Mathlib's Fourier frequency convention. -/
@[expose] def graphMetricQuadratic (b : Fin 3 → Fin 3 → Space → ℝ)
    (y ξ : Space) : ℝ :=
  (2 * Real.pi) ^ 2 * ∑ i, ∑ j, b i j y * (ξ i * ξ j)

/-- The exterior value of the square-root symbol, with the unit mass term. -/
@[expose] def graphMetricExteriorRoot (ξ : Space) : ℝ :=
  Real.sqrt (1 + (2 * Real.pi) ^ 2 * ∑ i : Fin 3, (ξ i) ^ 2)

/-- The square-root symbol of the graph metric, including its unit mass term. -/
@[expose] def graphMetricRoot (b : Fin 3 → Fin 3 → Space → ℝ) (y ξ : Space) : ℝ :=
  Real.sqrt (1 + graphMetricQuadratic b y ξ)

/-- The shift amplitude of the metric square root, measured against spatial
volume plus a unit point mass at zero. -/
@[expose] def graphMetricRootShift (b : Fin 3 → Fin 3 → Space → ℝ) (z ξ : Space) : ℂ :=
  compactWeylShiftAmplitude (fun p : Unit × Space ↦ ↑(graphMetricExteriorRoot p.2))
    (fun p : Unit × Space × Space ↦
      ↑(graphMetricRoot b p.2.1 p.2.2 - graphMetricExteriorRoot p.2.2)) ((), z, ξ)

/-- The shift amplitude of one plus the spatial principal symbol, with its full
constant exterior value at the zero shift. -/
@[expose] def graphMetricSquareShift (b : Fin 3 → Fin 3 → Space → ℝ) (z ξ : Space) : ℂ :=
  compactWeylShiftAmplitude
    (fun p : Unit × Space ↦ ↑(1 + (2 * Real.pi) ^ 2 * ∑ i : Fin 3, (p.2 i) ^ 2 : ℝ))
    (fun p : Unit × Space × Space ↦
      ↑(graphMetricQuadratic b p.2.1 p.2.2 -
        (2 * Real.pi) ^ 2 * ∑ i : Fin 3, (p.2.2 i) ^ 2 : ℝ)) ((), z, ξ)

/-- The compact spatial part of the square-root symbol has the same support
bound as the perturbation of the metric. -/
theorem tsupport_graphMetricRoot_sub_exterior
    {b : Fin 3 → Fin 3 → Space → ℝ} {K : Set Space} (hK : IsClosed K)
    (hb : ∀ i j y, y ∉ K → b i j y = if i = j then 1 else 0) (ξ : Space) :
    tsupport (fun y ↦ (↑(graphMetricRoot b y ξ - graphMetricExteriorRoot ξ) : ℂ)) ⊆ K := by
  apply closure_minimal _ hK
  intro y hy
  by_contra h
  apply hy
  have hsum : (∑ i, ∑ j, b i j y * (ξ i * ξ j)) = ∑ i : Fin 3, (ξ i) ^ 2 := by
    simp [hb _ _ _ h, ite_mul, pow_two]
  simp [graphMetricRoot, graphMetricQuadratic, graphMetricExteriorRoot, hsum]

/-- Fourier inversion for the square root and its square, with the respective
exterior values carried by the atom at zero. -/
theorem integral_compact_graphMetricRoot_sq
    (b : Fin 3 → Fin 3 → Space → ℝ) {K : Set Space} (hK : IsCompact K)
    (hb : ∀ i j, ContDiff ℝ 8 (b i j))
    (hext : ∀ i j y, y ∉ K → b i j y = if i = j then 1 else 0)
    (hpos : ∀ y ξ, 0 < 1 + graphMetricQuadratic b y ξ) (ξ y : Space) :
    (∫ z, shiftPhase z y * graphMetricRootShift b z ξ ∂(volume + Measure.dirac 0)) ^ 2 =
    ∫ z, shiftPhase z y * graphMetricSquareShift b z ξ ∂(volume + Measure.dirac 0) := by
  let c : Unit × Space → ℂ := fun p ↦ ↑(graphMetricExteriorRoot p.2)
  let q : Unit × Space × Space → ℂ := fun p ↦
    ↑(graphMetricRoot b p.2.1 p.2.2 - graphMetricExteriorRoot p.2.2)
  let d : Unit × Space → ℂ := fun p ↦
    ↑(1 + (2 * Real.pi) ^ 2 * ∑ i : Fin 3, (p.2 i) ^ 2 : ℝ)
  let v : Unit × Space × Space → ℂ := fun p ↦
    ↑(graphMetricQuadratic b p.2.1 p.2.2 -
      (2 * Real.pi) ^ 2 * ∑ i : Fin 3, (p.2.2 i) ^ 2 : ℝ)
  change (∫ z, shiftPhase z y * compactWeylShiftAmplitude c q ((), z, ξ)
    ∂(volume + Measure.dirac 0)) ^ 2 =
    ∫ z, shiftPhase z y * compactWeylShiftAmplitude d v ((), z, ξ)
      ∂(volume + Measure.dirac 0)
  have hQ : ContDiff ℝ 8 (fun x ↦ graphMetricQuadratic b x ξ) :=
    contDiff_const.mul (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
      (hb i j).mul contDiff_const)
  have hq : ContDiff ℝ 8 (fun x ↦ q ((), x, ξ)) := by
    change ContDiff ℝ 8 (Complex.ofRealCLM ∘
      fun x ↦ graphMetricRoot b x ξ - graphMetricExteriorRoot ξ)
    exact Complex.ofRealCLM.contDiff.comp (((contDiff_const.add hQ).sqrt
      (fun x ↦ (hpos x ξ).ne')).sub contDiff_const)
  have hqc : HasCompactSupport (fun x ↦ q ((), x, ξ)) :=
    hK.of_isClosed_subset isClosed_closure
      (tsupport_graphMetricRoot_sub_exterior hK.isClosed hext ξ)
  have hv : ContDiff ℝ 8 (fun x ↦ v ((), x, ξ)) := by
    change ContDiff ℝ 8 (Complex.ofRealCLM ∘ fun x ↦ graphMetricQuadratic b x ξ -
      (2 * Real.pi) ^ 2 * ∑ i : Fin 3, (ξ i) ^ 2)
    exact Complex.ofRealCLM.contDiff.comp (hQ.sub contDiff_const)
  have hvc : HasCompactSupport (fun x ↦ v ((), x, ξ)) := by
    apply hK.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra h
    apply hx
    have hs : (∑ i, ∑ j, b i j x * (ξ i * ξ j)) = ∑ i : Fin 3, (ξ i) ^ 2 := by
      simp [hext _ _ _ h, ite_mul, pow_two]
    change (↑(graphMetricQuadratic b x ξ - (2 * Real.pi) ^ 2 *
      ∑ i : Fin 3, (ξ i) ^ 2 : ℝ) : ℂ) = 0
    rw [graphMetricQuadratic, hs, sub_self, Complex.ofReal_zero]
  have h₁ := integral_compactWeylShiftAmplitude c q () y ξ hq hqc
  have h₂ := integral_compactWeylShiftAmplitude d v () y ξ hv hvc
  simp only [smul_eq_mul] at h₁ h₂
  change (∫ z : Space, Complex.exp (↑(2 * Real.pi * ⟪z, y⟫) * Complex.I) *
    compactWeylShiftAmplitude c q ((), z, ξ) ∂(volume + Measure.dirac 0)) ^ 2 =
    ∫ z : Space, Complex.exp (↑(2 * Real.pi * ⟪z, y⟫) * Complex.I) *
      compactWeylShiftAmplitude d v ((), z, ξ) ∂(volume + Measure.dirac 0)
  rw [h₁, h₂]
  dsimp only [c, q, d, v]
  push_cast
  rw [show (↑(graphMetricExteriorRoot ξ) + (↑(graphMetricRoot b y ξ) -
    ↑(graphMetricExteriorRoot ξ)) : ℂ) = ↑(graphMetricRoot b y ξ) by ring,
    ← Complex.ofReal_pow, graphMetricRoot, Real.sq_sqrt (hpos y ξ).le]
  push_cast
  ring

/-- The extended graph metric has a uniform positive ellipticity constant
on the active time interval when the graph slope and spatial gradient have
uniform bounds. -/
theorem graph_adjoint_extended_matrix_uniform_elliptic
    {t₀ r R : ℝ} (hr : 0 < r) (hrR : r < R) {ψ : ST → ℝ}
    {G w d : ℝ} (hG : 0 ≤ G) (hw : 0 < w) (hd : 0 < d)
    (hψ : ContDiffOn ℝ ∞ ψ (Ioi t₀ ×ˢ Metric.ball (0 : Space) R))
    (hwlo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, w ≤ phaseGraphSlope 1 ψ z)
    (hdlo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, d ≤ physicalGraphRadicand ψ z)
    (hg : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R,
      ‖gradient (fun x ↦ ψ (z.1, x)) z.2‖ ≤ G) :
    ∃ κ > (0 : ℝ), ∀ a > t₀, ∀ y (ξ : Space),
      κ * ‖ξ‖ ^ 2 ≤
        ∑ i, ∑ j, graphAdjointExtendedMatrix t₀ hr hrR ψ i j (a, y) * (ξ i * ξ j) := by
  let ell := w ^ 2 / ((1 + R * G) ^ 2 * (1 + (R + 1) * G) ^ 2)
  have hR : 0 < R := hr.trans hrR
  have hlocal (z : ST) (hz : z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R) (ξ : Fin 3 → ℝ) :
      ell * (∑ i, ξ i ^ 2) ≤ ∑ i, ∑ j, graphTrialSpatialMatrix ψ i j z * (ξ i * ξ j) :=
    graph_trial_spatial_matrix_elliptic
      ((hψ.contDiffAt ((isOpen_Ioi.prod Metric.isOpen_ball).mem_nhds hz)).differentiableAt
        (by simp))
      (hd.trans_le (hdlo z hz)) (mem_ball_zero_iff.mp hz.2).le (hg z hz) hw (hwlo z hz) ξ
  refine ⟨min ell 1, lt_min (by dsimp [ell]; positivity) zero_lt_one, ?_⟩
  intro a ha y ξ
  have hs : (∑ i : Fin 3, (ξ i) ^ 2) = ‖ξ‖ ^ 2 := by
    simpa only [EuclideanSpace.inner_basisFun_real] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_sq_inner_left ξ
  rw [← hs]
  exact graph_adjoint_extended_matrix_elliptic hr hrR hlocal (z := (a, y)) ha (fun i ↦ ξ i)

/-- The actual graph matrix entries have uniform spatial jets and their
perturbations of the identity vanish outside the support of the extension cutoff. -/
theorem exists_graph_adjoint_matrix_slice_jets
    {t₀ r R : ℝ} (hr : 0 < r) (hrR : r < R) {ψ : ST → ℝ} {N : WithTop ℕ}
    (hψ : GraphFixedJets t₀ R (fun _ ↦ 1) N 4 ψ)
    {w d : ℝ} (hw : 0 < w) (hd : 0 < d)
    (hwlo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, w ≤ phaseGraphSlope 1 ψ z)
    (hdlo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, d ≤ physicalGraphRadicand ψ z)
    (k : ℕ) (hk : (k : WithTop ℕ) ≤ N) :
    let b := fun a i j y ↦ graphAdjointExtendedMatrix t₀ hr hrR ψ i j (a, y)
    let K := tsupport (graphSourceCutoff hr hrR)
    ∃ B > (0 : ℝ),
      (∀ a > t₀, ∀ i j, ContDiff ℝ ∞ (b a i j)) ∧
      (∀ a > t₀, ∀ i j l, l ≤ k → ∀ y, ‖iteratedFDeriv ℝ l (b a i j) y‖ ≤ B) ∧
      ∀ a i j y, y ∉ K → b a i j y = if i = j then 1 else 0 := by
  intro b K
  have hjet (i j : Fin 3) : GraphAdjointGlobalJets t₀ (fun _ ↦ 1) N
      (graphAdjointExtendedMatrix t₀ hr hrR ψ i j) :=
    (graph_adjoint_extended_metric_jets hr hrR (fun _ _ ↦ le_rfl)
      ((by simp : (0 : WithTop ℕ) ≤ k).trans hk) hψ hw hd hwlo hdlo
      (m := 0) (by decide)).2 i j
  choose C hC hbounds using fun i j ↦ (hjet i j).bounds
  let B := ∑ i : Fin 3, ∑ j : Fin 3, ∑ l ∈ Finset.range (k + 1), (C i j l + 1)
  have hle (i j : Fin 3) {l : ℕ} (hl : l ≤ k) : C i j l + 1 ≤ B := by
    refine (Finset.single_le_sum (fun m _ ↦ add_nonneg (hC i j m) zero_le_one)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hl))).trans
      ((Finset.single_le_sum (fun j' _ ↦ Finset.sum_nonneg fun m _ ↦
        add_nonneg (hC i j' m) zero_le_one) (Finset.mem_univ j)).trans ?_)
    exact Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦
      Finset.sum_nonneg fun m _ ↦ add_nonneg (hC i' j' m) zero_le_one) (Finset.mem_univ i)
  refine ⟨B, (by linarith only [hle 0 0 (Nat.zero_le k), hC 0 0 0]),
    fun a ha i j ↦ (hjet i j).smooth a ha, ?_, ?_⟩
  · intro a ha i j l hl y
    have hl' : (l : WithTop ℕ) ≤ (k : WithTop ℕ) := by exact_mod_cast hl
    exact (by simpa only [one_pow, mul_one] using hbounds i j l (hl'.trans hk) a ha y :
      ‖iteratedFDeriv ℝ l (b a i j) y‖ ≤ C i j l).trans
      ((le_add_of_nonneg_right zero_le_one).trans (hle i j hl))
  · intro a i j y hy
    have hs := tsupport_graph_adjoint_extend_sub_const t₀ (graphSourceCutoff hr hrR)
      (if i = j then (1 : ℝ) else 0) (graphTrialSpatialMatrix ψ i j) a
    exact sub_eq_zero.mp (image_eq_zero_of_notMem_tsupport
      (f := fun x ↦ b a i j x - (if i = j then 1 else 0)) (fun hz ↦ hy (hs hz)))

/-- A polynomial in the output frequency is integrable against a Schwartz
slice, uniformly over a shift parameter with an integrable absolute envelope. -/
theorem integrable_weyl_pairing_of_schwartz_seminorm
    {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [SFinite μ]
    {K : Z × Space → ℂ} (hK : Measurable K)
    {A : Z → ℝ} (hA : Integrable A μ)
    (f : SchwartzMap Space ℂ) (k : ℕ)
    (h : ∀ z ξ, ‖K (z, ξ)‖ ≤ A z * (1 + ‖ξ‖) ^ k) :
    Integrable (fun p : Z × Space ↦ K p * conj (f p.2)) (μ.prod volume) := by
  have hpoly : Integrable (fun ξ : Space ↦ (1 + ‖ξ‖) ^ k * ‖f ξ‖) := by
    simp_rw [add_pow, Finset.sum_mul]
    apply integrable_finsetSum
    intro i _
    simp only [one_pow, one_mul]
    have he (ξ : Space) : ‖ξ‖ ^ (k - i) * (k.choose i : ℝ) * ‖f ξ‖ =
        (k.choose i : ℝ) * (‖ξ‖ ^ (k - i) * ‖f ξ‖) := by ring
    simp_rw [he]
    exact (f.integrable_pow_mul volume (k - i)).const_mul _
  have hmeas := hK.mul
    (Complex.continuous_conj.measurable.comp (f.continuous.measurable.comp measurable_snd))
  refine (hA.mul_prod hpoly).mono' hmeas.aestronglyMeasurable (.of_forall fun p ↦ ?_)
  rw [norm_mul, Complex.norm_conj, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h _ _) (norm_nonneg _)

private theorem one_add_norm_sub_half_le (x z : Space) :
    1 + ‖x - (1 / 2 : ℝ) • z‖ ≤ (1 + ‖z‖) * (1 + ‖x‖) := by
  have h := norm_sub_le x ((1 / 2 : ℝ) • z)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h
  nlinarith only [h, norm_nonneg z, mul_nonneg (norm_nonneg z) (norm_nonneg x)]

private theorem japaneseBracket_le_one_add_norm (x : Space) :
    japaneseBracket x ≤ 1 + ‖x‖ := by
  change Real.sqrt (1 + ‖x‖ ^ 2) ≤ 1 + ‖x‖
  apply (Real.sqrt_le_left (by positivity)).2
  nlinarith only [norm_nonneg x]

/-- The two square-composition kernels are absolutely integrable on
Schwartz input with a second absolute shift moment. -/
theorem integrable_weyl_square_pairing_kernels
    {μ : Measure Space} [IsFiniteMeasure μ] {q : Space → Space → ℂ}
    (hq : WeylAmplitudeBounds q 1)
    (hm : Integrable (fun z : Space ↦ (1 + ‖z‖) ^ (2 : ℕ)) μ)
    (f : SchwartzMap Space ℂ) :
    Integrable (fun p : Space × Space ↦ q p.1 (p.2 - (1 / 2 : ℝ) • p.1) *
      weylFourierOp μ q f (p.2 - p.1) * conj (f p.2)) (μ.prod volume) ∧
    Integrable (fun p : (Space × Space) × Space ↦
      q p.1.1 (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2)) *
      q p.1.2 (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2)) *
      (f (p.2 - (p.1.1 + p.1.2)) * conj (f p.2))) ((μ.prod μ).prod volume) := by
  let S (z : Space) := 1 + ‖z‖
  let M := SchwartzMap.seminorm ℝ 0 0 f
  have hM : 0 ≤ M := apply_nonneg _ _
  have hf (x : Space) : ‖f x‖ ≤ M := f.norm_le_seminorm ℝ x
  have hC : 0 ≤ hq.C₀ := by
    have h := hq.norm_le 0 0
    rw [Real.rpow_one] at h
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h) (japaneseBracket_pos _)
  have hq₀ (z x : Space) : ‖q z x‖ ≤ hq.C₀ * S x := by
    have hz := hq.norm_le z x
    rw [Real.rpow_one] at hz
    exact hz.trans (mul_le_mul_of_nonneg_left (japaneseBracket_le_one_add_norm x) hC)
  have hS (x : Space) : 1 ≤ S x := le_add_of_nonneg_right (norm_nonneg _)
  have hi : Integrable S μ :=
    hm.mono' (by dsimp [S]; fun_prop) (.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (zero_le_one.trans (hS z))]
      exact le_self_pow₀ (hS z) (by decide))
  let D := hq.C₀ * M * ∫ z, S z ∂μ
  have hD : 0 ≤ D := mul_nonneg (mul_nonneg hC hM)
    (integral_nonneg fun z ↦ zero_le_one.trans (hS z))
  have hhalf (x z : Space) : ‖q z (x - (1 / 2 : ℝ) • z)‖ ≤ hq.C₀ * (S z * S x) :=
    (hq₀ _ _).trans (mul_le_mul_of_nonneg_left (one_add_norm_sub_half_le x z) hC)
  have hmeas : Measurable (weylFourierOp μ q f) := by
    unfold weylFourierOp
    have h := (hq.measurable.comp (measurable_snd.prodMk
      (measurable_fst.sub (measurable_snd.fun_const_smul (1 / 2 : ℝ))))).mul
      (f.continuous.measurable.comp (measurable_fst.sub measurable_snd))
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  have hop (x : Space) : ‖weylFourierOp μ q f x‖ ≤ D * S x := by
    unfold weylFourierOp
    refine (norm_integral_le_integral_norm _).trans ?_
    have hdom (z : Space) : ‖q z (x - (1 / 2 : ℝ) • z) * f (x - z)‖ ≤
        (hq.C₀ * M * S x) * S z := by
      rw [norm_mul]
      calc
        _ ≤ (hq.C₀ * (S z * S x)) * M :=
          mul_le_mul (hhalf x z) (hf _) (norm_nonneg _) (by positivity [hS z, hS x])
        _ = _ := by ring
    have hj := hi.const_mul (hq.C₀ * M * S x)
    have hk := hj.mono' (by
      have hc : Measurable (fun _ : Space ↦ x) := measurable_const
      have h := ((hq.measurable.comp (measurable_id.prodMk
        (hc.sub (measurable_id.fun_const_smul (1 / 2 : ℝ))))).mul
        (f.continuous.measurable.comp (hc.sub measurable_id))).norm
      exact h.aestronglyMeasurable) (.of_forall fun z ↦
        (Real.norm_of_nonneg (norm_nonneg _)).trans_le (hdom z))
    refine (integral_mono hk hj hdom).trans_eq ?_
    rw [integral_const_mul]
    dsimp only [D]
    ring
  have hsub (x z : Space) : S (x - z) ≤ S z * S x := by
    dsimp only [S]
    nlinarith only [norm_sub_le x z, mul_nonneg (norm_nonneg z) (norm_nonneg x)]
  have hadd (x z : Space) : S (x + z) ≤ S x * S z := by
    dsimp only [S]
    nlinarith only [norm_add_le x z, mul_nonneg (norm_nonneg x) (norm_nonneg z)]
  constructor
  · refine integrable_weyl_pairing_of_schwartz_seminorm
      (((hq.measurable.comp (measurable_fst.prodMk
        (measurable_snd.sub (measurable_fst.fun_const_smul (1 / 2 : ℝ))))).mul
        (hmeas.comp (measurable_snd.sub measurable_fst))))
      (hm.const_mul (hq.C₀ * D)) f 2 ?_
    intro z x
    change ‖q z (x - (1 / 2 : ℝ) • z) * weylFourierOp μ q f (x - z)‖ ≤
      (hq.C₀ * D * S z ^ 2) * S x ^ 2
    rw [norm_mul]
    have hx := (hop (x - z)).trans (mul_le_mul_of_nonneg_left (hsub x z) hD)
    exact (mul_le_mul (hhalf x z) hx (norm_nonneg _) (by positivity [hS z, hS x])).trans_eq
      (by ring)
  · let s : (Space × Space) × Space → Space := fun p ↦ p.1.1 + p.1.2
    have hs : Measurable s := measurable_fst.fst.add measurable_fst.snd
    have hmid : Measurable (fun p : (Space × Space) × Space ↦ p.2 - (1 / 2 : ℝ) • s p) :=
      measurable_snd.sub (hs.fun_const_smul (1 / 2 : ℝ))
    simp_rw [← mul_assoc]
    refine integrable_weyl_pairing_of_schwartz_seminorm
      ((((hq.measurable.comp (measurable_fst.fst.prodMk hmid)).mul
        (hq.measurable.comp (measurable_fst.snd.prodMk hmid))).mul
        (f.continuous.measurable.comp (measurable_snd.sub hs))))
      ((hm.mul_prod hm).const_mul (hq.C₀ ^ 2 * M)) f 2 ?_
    rintro ⟨z, u⟩ x
    change ‖q z (x - (1 / 2 : ℝ) • (z + u)) * q u (x - (1 / 2 : ℝ) • (z + u)) *
      f (x - (z + u))‖ ≤ (hq.C₀ ^ 2 * M * (S z ^ 2 * S u ^ 2)) * S x ^ 2
    simp only [norm_mul]
    have ha (v : Space) : ‖q v (x - (1 / 2 : ℝ) • (z + u))‖ ≤
        hq.C₀ * ((S z * S u) * S x) :=
      (hq₀ _ _).trans (mul_le_mul_of_nonneg_left
        ((one_add_norm_sub_half_le x (z + u)).trans
          (mul_le_mul_of_nonneg_right (hadd z u) (zero_le_one.trans (hS x)))) hC)
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul (ha z) (ha u) (norm_nonneg _) (by positivity [hS z, hS u, hS x]))
      (norm_nonneg _)).trans ?_
    refine (mul_le_mul_of_nonneg_left (hf _) (by positivity [hS z, hS u, hS x])).trans_eq ?_
    ring

/-- Normalizing the radicand by its value gives uniform spatial jets for
the square root, with one power of the square root on the right. -/
theorem norm_iteratedFDeriv_graphMetricRoot_le
    (b : Fin 3 → Fin 3 → Space → ℝ) {B κ : ℝ} (hB : 0 ≤ B) (hκ : 0 < κ)
    {k : ℕ} (hb : ∀ i j, ContDiff ℝ k (b i j))
    (hj : ∀ i j l, l ≤ k → ∀ y, ‖iteratedFDeriv ℝ l (b i j) y‖ ≤ B)
    (hell : ∀ y (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, b i j y * (ξ i * ξ j))
    (y ξ : Space) :
    ‖iteratedFDeriv ℝ k (fun x ↦ graphMetricRoot b x ξ) y‖ ≤
      graphMetricRoot b y ξ * ((k.factorial : ℝ) *
        (∑ i ∈ Finset.range (k + 1), ‖iteratedDeriv i Real.sqrt 1‖) *
        (max 1 (9 * B / κ)) ^ k) := by
  let c := (2 * Real.pi) ^ 2
  let Q (x : Space) := ∑ i, ∑ j, (ξ i * ξ j) • b i j x
  let F (x : Space) := 1 + c • Q x
  have hQ : ContDiff ℝ k Q := ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
    (hb i j).const_smul _
  have hF : ContDiff ℝ k F := contDiff_const.add (hQ.const_smul _)
  have hQlower : κ * ‖ξ‖ ^ 2 ≤ Q y := by
    simpa only [Q, smul_eq_mul, mul_comm] using hell y ξ
  have hlow : c * (κ * ‖ξ‖ ^ 2) ≤ F y :=
    (mul_le_mul_of_nonneg_left hQlower (sq_nonneg _)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hpos : 0 < F y := by
    exact add_pos_of_pos_of_nonneg zero_lt_one
      (mul_nonneg (sq_nonneg _) ((mul_nonneg hκ.le (sq_nonneg _)).trans hQlower))
  have hcoef (i j : Fin 3) : ‖ξ i * ξ j‖ ≤ ‖ξ‖ ^ 2 := by
    rw [norm_mul, sq]
    exact mul_le_mul (PiLp.norm_apply_le ξ i) (PiLp.norm_apply_le ξ j)
      (norm_nonneg _) (norm_nonneg _)
  have hFn (l : ℕ) (hl : 1 ≤ l) (hlk : l ≤ k) :
      ‖iteratedFDeriv ℝ l F y‖ ≤ F y * (max 1 (9 * B / κ)) ^ l := by
    have hl' : (l : ℕ∞ω) ≤ k := by exact_mod_cast hlk
    have hs (i j : Fin 3) :
        ContDiffAt ℝ l (fun x ↦ (ξ i * ξ j) • b i j x) y :=
      ((hb i j).const_smul _).contDiffAt.of_le hl'
    have ht : ‖iteratedFDeriv ℝ l Q y‖ ≤ 9 * B * ‖ξ‖ ^ 2 := by
      unfold Q
      rw [iteratedFDeriv_fun_sum_apply (fun i _ ↦ (ContDiffAt.sum fun j _ ↦ hs i j))]
      have hterm (i j : Fin 3) :
          iteratedFDeriv ℝ l (fun x ↦ (ξ i * ξ j) • b i j x) y =
            (ξ i * ξ j) • iteratedFDeriv ℝ l (b i j) y :=
        iteratedFDeriv_const_smul_apply' ((hb i j).contDiffAt.of_le hl')
      simp_rw [iteratedFDeriv_fun_sum_apply (fun j _ ↦ hs _ j), hterm]
      calc
        _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖ξ‖ ^ 2 * B :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
              (by rw [norm_smul]; exact
                mul_le_mul (hcoef i j) (hj i j l hlk y) (norm_nonneg _) (sq_nonneg _))))
        _ = _ := by simp [Finset.sum_const]; ring
    change ‖iteratedFDeriv ℝ l (fun x ↦ 1 + c • Q x) y‖ ≤ _
    rw [show (fun x ↦ 1 + c • Q x) = (fun x ↦ c • Q x + 1) from
      funext fun _ ↦ add_comm _ _, iteratedFDeriv_add_const_apply hl,
      iteratedFDeriv_const_smul_apply' (hQ.contDiffAt.of_le hl'), norm_smul,
      Real.norm_of_nonneg (sq_nonneg _)]
    calc
      _ ≤ c * (9 * B * ‖ξ‖ ^ 2) := mul_le_mul_of_nonneg_left ht (sq_nonneg _)
      _ = (c * (κ * ‖ξ‖ ^ 2)) * (9 * B / κ) := by field_simp [hκ.ne']
      _ ≤ F y * (9 * B / κ) := mul_le_mul_of_nonneg_right hlow (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((le_max_right _ _).trans (le_self_pow₀ (le_max_left _ _) (by omega))) hpos.le
  have he : (fun x ↦ graphMetricRoot b x ξ) = fun x ↦ Real.sqrt (F x) := by
    funext x
    simp only [graphMetricRoot, graphMetricQuadratic, F, c, Q, smul_eq_mul]
    simp only [mul_comm (b _ _ x)]
  rw [he, show graphMetricRoot b y ξ = Real.sqrt (F y) from congrFun he y]
  exact norm_iteratedFDeriv_sqrt_le_of_normalized_jets hF.contDiffAt hpos hFn

/-- The actual extended graph metric has an inverse-symbol square identity.
The compact root perturbation gives the ordinary Fourier density, and the
identity exterior gives the zero-shift contribution. -/
theorem integral_graph_adjoint_metric_root_shift_sq
    {t₀ r R : ℝ} (hr : 0 < r) (hrR : r < R) {ψ : ST → ℝ} {N : WithTop ℕ}
    (hN : 8 ≤ N) (hψ : GraphFixedJets t₀ R (fun _ ↦ 1) N 4 ψ)
    {G w d : ℝ} (hG : 0 ≤ G) (hw : 0 < w) (hd : 0 < d)
    (hwlo : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, w ≤ phaseGraphSlope 1 ψ z)
    (hdlo : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, d ≤ physicalGraphRadicand ψ z)
    (hg : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R,
      ‖gradient (fun x ↦ ψ (z.1, x)) z.2‖ ≤ G)
    {a : ℝ} (ha : t₀ < a) (ξ y : Space) :
    let b := fun i j x ↦ graphAdjointExtendedMatrix t₀ hr hrR ψ i j (a, x)
    (∫ z, shiftPhase z y * graphMetricRootShift b z ξ ∂(volume + Measure.dirac 0)) ^ 2 =
    ∫ z, shiftPhase z y * graphMetricSquareShift b z ξ ∂(volume + Measure.dirac 0) := by
  intro b
  obtain ⟨κ, hκ, hell⟩ := graph_adjoint_extended_matrix_uniform_elliptic hr hrR hG hw hd
    hψ.1.1.1.1.1 hwlo hdlo hg
  obtain ⟨_, _, hs, _, hext⟩ := exists_graph_adjoint_matrix_slice_jets hr hrR hψ
    hw hd hwlo hdlo 8 hN
  refine integral_compact_graphMetricRoot_sq b (graph_source_cutoff_spec hr hrR).2.1
    (fun i j ↦ (hs a ha i j).of_le (by simp)) (hext a) ?_ ξ y
  intro x η
  have h := (mul_nonneg hκ.le (sq_nonneg ‖η‖)).trans (hell a ha x η)
  exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sq_nonneg _) h)

/-- An absolutely integrable slice discrepancy with a uniform bound by the
slice mass gives the corresponding bound after time integration. -/
theorem norm_integral_sub_le_of_slice_mass
    {μ : Measure ℝ} {D E : ℝ → ℂ} {M : ℝ → ℝ} {C : ℝ}
    (hD : Integrable D μ) (hE : Integrable E μ) (hM : Integrable M μ)
    (h : ∀ᵐ a ∂μ, ‖D a - E a‖ ≤ C * M a) :
    ‖(∫ a, D a ∂μ) - (∫ a, E a ∂μ)‖ ≤ C * ∫ a, M a ∂μ := by
  rw [← integral_sub hD hE, ← integral_const_mul]
  exact (norm_integral_le_integral_norm (fun a ↦ D a - E a)).trans
    (integral_mono_ae (hD.sub hE).norm (hM.const_mul C) h)

/-- A positive lower bound on the physical energy persists in the displacement
energy along a sequence whose mass tends to zero. The hypothesis on the
physical energy is the scalar inequality supplied by ellipticity and bracket
normalization. -/
theorem eventually_displacement_energy_ge_half
    {D E M : ℕ → ℝ} {C κ : ℝ} (hκ : 0 < κ)
    (hE : ∀ n, κ ≤ E n) (hM : Tendsto M atTop (𝓝 0))
    (h : ∀ n, |D n - E n| ≤ C * M n) :
    ∀ᶠ n in atTop, κ / 2 ≤ D n := by
  have hsmall : Tendsto (fun n ↦ C * M n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul hM
  filter_upwards [hsmall.eventually_lt_const (show 0 < κ / 2 by positivity)] with n hn
  have hd := (neg_le_abs (D n - E n)).trans (h n)
  linarith only [hE n, hd, hn]

/-- Real ellipticity controls the squared norm of a complex gradient through
the real part of its Hermitian pairing. -/
theorem metric_gradient_pairing_re_ge
    (b : Fin 3 → Fin 3 → ℝ) {κ : ℝ}
    (hb : ∀ v : Fin 3 → ℝ, κ * (∑ i, v i ^ 2) ≤ ∑ i, ∑ j, b i j * (v i * v j))
    (u : Fin 3 → ℂ) :
    κ * (∑ i, ‖u i‖ ^ 2) ≤
      (∑ i, ∑ j, (b i j : ℂ) * u i * conj (u j)).re := by
  have hr := hb (fun i ↦ (u i).re)
  have hi := hb (fun i ↦ (u i).im)
  have hnorm (i : Fin 3) : ‖u i‖ ^ 2 = (u i).re ^ 2 + (u i).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hterm (i j : Fin 3) :
      ((b i j : ℂ) * u i * conj (u j)).re =
        b i j * ((u i).re * (u j).re) + b i j * ((u i).im * (u j).im) := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im]
    ring
  have hre : (∑ i, ∑ j, (b i j : ℂ) * u i * conj (u j)).re =
      ∑ i, ∑ j, ((b i j : ℂ) * u i * conj (u j)).re := by
    change Complex.reCLM (∑ i, ∑ j, (b i j : ℂ) * u i * conj (u j)) = _
    simp only [map_sum, Complex.reCLM_apply]
  simp_rw [hnorm, hre, hterm, Finset.sum_add_distrib, mul_add]
  exact add_le_add hr hi

private theorem graphMetricRoot_upper_of_entries
    (b : Fin 3 → Fin 3 → Space → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (y ξ : Space) (hb : ∀ i j, ‖b i j y‖ ≤ B) :
    graphMetricRoot b y ξ ≤
      Real.sqrt (max 1 ((2 * Real.pi) ^ 2 * (9 * B))) * japaneseBracket ξ := by
  let L := max 1 ((2 * Real.pi) ^ 2 * (9 * B))
  have hL : 0 ≤ L := zero_le_one.trans (le_max_left _ _)
  have hsum : (∑ i, ∑ j, b i j y * (ξ i * ξ j)) ≤ 9 * B * ‖ξ‖ ^ 2 := by
    calc
      _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, B * ‖ξ‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        refine (le_abs_self _).trans ?_
        rw [← Real.norm_eq_abs, norm_mul, norm_mul, sq]
        exact mul_le_mul (hb i j)
          (mul_le_mul (PiLp.norm_apply_le ξ i) (PiLp.norm_apply_le ξ j)
            (norm_nonneg _) (norm_nonneg _)) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hB
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  change graphMetricRoot b y ξ ≤ Real.sqrt L * japaneseBracket ξ
  rw [graphMetricRoot, show japaneseBracket ξ = Real.sqrt (1 + ‖ξ‖ ^ 2) from rfl,
    ← Real.sqrt_mul hL]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ 1 + (2 * Real.pi) ^ 2 * (9 * B * ‖ξ‖ ^ 2) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hsum (sq_nonneg (2 * Real.pi))) 1
    _ = 1 + ((2 * Real.pi) ^ 2 * (9 * B)) * ‖ξ‖ ^ 2 := by ring
    _ ≤ L + L * ‖ξ‖ ^ 2 := add_le_add (le_max_left _ _)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
    _ = _ := by ring

/-- Uniform spatial jets of the graph square root grow at most as the
Japanese bracket in Mathlib's Fourier covector. -/
theorem exists_graph_adjoint_metric_root_spatial_jet_bound
    {t₀ r R : ℝ} (hr : 0 < r) (hrR : r < R) {ψ : ST → ℝ}
    {N : WithTop ℕ} (hψ : GraphFixedJets t₀ R (fun _ ↦ 1) N 4 ψ)
    {G w d : ℝ} (hG : 0 ≤ G) (hw : 0 < w) (hd : 0 < d)
    (hwlo : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, w ≤ phaseGraphSlope 1 ψ z)
    (hdlo : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, d ≤ physicalGraphRadicand ψ z)
    (hg : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R,
      ‖gradient (fun x ↦ ψ (z.1, x)) z.2‖ ≤ G)
    (k : ℕ) (hk : (k : WithTop ℕ) ≤ N) :
    ∃ C ≥ (0 : ℝ), ∀ a > t₀, ∀ y ξ,
      ‖iteratedFDeriv ℝ k
        (fun x ↦ graphMetricRoot (fun i j u ↦
          graphAdjointExtendedMatrix t₀ hr hrR ψ i j (a, u)) x ξ) y‖ ≤
        C * japaneseBracket ξ := by
  obtain ⟨κ, hκ, hell⟩ := graph_adjoint_extended_matrix_uniform_elliptic hr hrR hG hw hd
    hψ.1.1.1.1.1 hwlo hdlo hg
  obtain ⟨B, hB, hs, hj, _⟩ := exists_graph_adjoint_matrix_slice_jets hr hrR hψ
    hw hd hwlo hdlo k hk
  let L := max 1 ((2 * Real.pi) ^ 2 * (9 * B))
  let D := (k.factorial : ℝ) * (∑ i ∈ Finset.range (k + 1), ‖iteratedDeriv i Real.sqrt 1‖) *
    (max 1 (9 * B / κ)) ^ k
  have hL : 0 ≤ L := zero_le_one.trans (le_max_left _ _)
  have hD : 0 ≤ D := by
    unfold D
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
      (pow_nonneg (zero_le_one.trans (le_max_left _ _)) _)
  refine ⟨Real.sqrt L * D, mul_nonneg (Real.sqrt_nonneg _) hD, ?_⟩
  intro a ha y ξ
  let b (i j : Fin 3) (x : Space) := graphAdjointExtendedMatrix t₀ hr hrR ψ i j (a, x)
  have hb (i j : Fin 3) : ‖b i j y‖ ≤ B := by
    simpa only [norm_iteratedFDeriv_zero] using hj a ha i j 0 (Nat.zero_le k) y
  have hroot : graphMetricRoot b y ξ ≤ Real.sqrt L * japaneseBracket ξ :=
    graphMetricRoot_upper_of_entries b hB.le y ξ hb
  refine (norm_iteratedFDeriv_graphMetricRoot_le b hB.le hκ
    (fun i j ↦ (hs a ha i j).of_le (by simp)) (hj a ha) (hell a ha) y ξ).trans ?_
  exact (mul_le_mul_of_nonneg_right hroot hD).trans_eq (by ring)

/-- A covector scaled by its Japanese bracket gives a joint spatial and
covector jet estimate with exactly one power of the scale on the right. -/
theorem exists_graphMetricRoot_normalized_joint_jet_bound
    {I : Type*} (b : I → Fin 3 → Fin 3 → Space → ℝ) {B κ : ℝ}
    (hB : 0 < B) (hκ : 0 < κ)
    (hb : ∀ a i j, ContDiff ℝ 30 (b a i j))
    (hj : ∀ a i j n, n ≤ 30 → ∀ y, ‖iteratedFDeriv ℝ n (b a i j) y‖ ≤ B)
    (hell : ∀ a y (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, b a i j y * (ξ i * ξ j)) :
    ∃ C ≥ (0 : ℝ), ∀ a y ξ, ∀ n ≤ 30,
      ‖iteratedFDeriv ℝ n
        (fun p : Space × Space ↦ graphMetricRoot (b a) p.1 (japaneseBracket ξ • p.2))
        (y, (japaneseBracket ξ)⁻¹ • ξ)‖ ≤ C * japaneseBracket ξ := by
  let c := (2 * Real.pi) ^ 2
  let m := min 1 (c * κ)
  have hc : 0 < c := by dsimp [c]; positivity [Real.pi_pos]
  have hm : 0 < m := lt_min zero_lt_one (mul_pos hc hκ)
  let b' (a : I) (y : Space) : Matrix (Fin 3) (Fin 3) ℝ :=
    fun i j ↦ (c / m) • b a i j y
  have hc' : 0 < c / m := div_pos hc hm
  have hb' (a : I) (i j : Fin 3) : ContDiff ℝ 30 (fun y ↦ b' a y i j) :=
    (hb a i j).const_smul _
  have hj' (a : I) (i j : Fin 3) (n : ℕ) (hn : n ≤ 30) (y : Space) :
      ‖iteratedFDeriv ℝ n (fun z ↦ b' a z i j) y‖ ≤ (c / m) * B := by
    change ‖iteratedFDeriv ℝ n (fun z ↦ (c / m) • b a i j z) y‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' ((hb a i j).contDiffAt.of_le (by exact_mod_cast hn)),
      norm_smul, Real.norm_of_nonneg hc'.le]
    exact mul_le_mul_of_nonneg_left (hj a i j n hn y) hc'.le
  have hell' (a : I) (y : Space) (u : Fin 3 → ℝ) :
      (c / m * κ) * ‖u‖ ^ 2 ≤ ∑ i, ∑ j, b' a y i j * u i * u j := by
    let v : Space := WithLp.toLp 2 u
    have huv : ‖u‖ ≤ ‖v‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2 fun i ↦ PiLp.norm_apply_le v i
    have h := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg u) huv 2) hκ.le).trans
      (hell a y v)
    calc
      _ = (c / m) * (κ * ‖u‖ ^ 2) := by ring
      _ ≤ (c / m) * ∑ i, ∑ j, b a i j y * (v i * v j) :=
        mul_le_mul_of_nonneg_left h hc'.le
      _ = _ := by
        simp only [Finset.mul_sum, b', smul_eq_mul]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        change (c / m) * (b a i j y * (u i * u j)) = (c / m) * b a i j y * u i * u j
        ring
  obtain ⟨D, hD, hjet⟩ := narrowGapFrequency_jet_le (mul_pos hc' hB) (mul_pos hc' hκ)
    hb' hj' hell'
  let J : Space →L[ℝ] (Fin 3 → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap
  let P : Space × Space →L[ℝ] Space × (Fin 3 → ℝ) :=
    (ContinuousLinearMap.fst ℝ Space Space).prod
      (J.comp (ContinuousLinearMap.snd ℝ Space Space))
  have hP : ‖P‖ ≤ 1 := by
    apply P.opNorm_le_bound zero_le_one
    intro p
    rw [one_mul]
    change max ‖p.1‖ ‖J p.2‖ ≤ ‖p‖
    refine max_le (norm_fst_le p) ?_
    exact ((pi_norm_le_iff_of_nonneg (norm_nonneg p.2)).2
      (fun i ↦ PiLp.norm_apply_le p.2 i)).trans (norm_snd_le p)
  let L := Real.sqrt (max 1 (c * (9 * B)))
  refine ⟨D ^ 30 * L, mul_nonneg (pow_nonneg (zero_le_one.trans hD) _) (Real.sqrt_nonneg _), ?_⟩
  intro a y ξ n hn
  let R := japaneseBracket ξ
  let s := Real.sqrt m
  have hR := japaneseBracket_pos ξ
  have hs := Real.sqrt_pos.2 hm
  have hRs : 0 < R * s := mul_pos hR hs
  let H := (R * s)⁻¹
  let F (p : Space × (Fin 3 → ℝ)) := narrowGapFrequency (b' a) H p.1 p.2
  let x := (y, R⁻¹ • ξ)
  have hF : ContDiff ℝ 30 F := by
    have hQ : ContDiff ℝ 30 (fun p : Space × (Fin 3 → ℝ) ↦
        H ^ 2 + ∑ i, ∑ j, b' a p.1 i j * p.2 i * p.2 j) :=
      contDiff_const.add (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
        (((hb' a i j).comp contDiff_fst).mul
          ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i).comp contDiff_snd)).mul
          ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) j).comp contDiff_snd))
    exact hQ.sqrt fun p ↦ (add_pos_of_pos_of_nonneg (sq_pos_of_pos (inv_pos.mpr hRs))
      ((mul_nonneg (mul_pos hc' hκ).le (sq_nonneg _)).trans (hell' a p.1 p.2))).ne'
  have hscale (p : Space × Space) :
      graphMetricRoot (b a) p.1 (R • p.2) = (R * s) • F (P p) := by
    change Real.sqrt (1 + graphMetricQuadratic (b a) p.1 (R • p.2)) =
      (R * s) * Real.sqrt (H ^ 2 + ∑ i, ∑ j, b' a p.1 i j * p.2 i * p.2 j)
    nth_rw 1 [← Real.sqrt_sq hRs.le]
    rw [← Real.sqrt_mul (sq_nonneg (R * s))]
    congr 1
    rw [mul_add, show (R * s) ^ 2 * H ^ 2 = 1 by
      rw [← mul_pow, mul_inv_cancel₀ hRs.ne', one_pow], add_right_inj]
    simp only [graphMetricQuadratic, PiLp.smul_apply, smul_eq_mul, b', Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_pow R s, show s ^ 2 = m from Real.sq_sqrt hm.le]
    change c * (b a i j p.1 * (R * p.2 i * (R * p.2 j))) =
      (R ^ 2 * m) * (c / m * b a i j p.1 * p.2 i * p.2 j)
    field_simp [hm.ne']
  have hx : R • x.2 = ξ := smul_inv_smul₀ hR.ne' ξ
  have hrootlow : R * s ≤ graphMetricRoot (b a) y ξ := by
    change Real.sqrt (1 + ‖ξ‖ ^ 2) * Real.sqrt m ≤
      Real.sqrt (1 + graphMetricQuadratic (b a) y ξ)
    rw [mul_comm, ← Real.sqrt_mul hm.le, mul_add, mul_one]
    apply Real.sqrt_le_sqrt
    exact add_le_add (min_le_left _ _)
      ((mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hell a y ξ) hc.le))
  have hFx : 1 ≤ F (P x) := by
    apply (le_mul_iff_one_le_right hRs).1
    have he : (R * s) * F (P x) = graphMetricRoot (b a) y ξ := by
      rw [← smul_eq_mul, ← hscale]
      exact congrArg (graphMetricRoot (b a) y) hx
    rwa [he]
  have hFn : ‖iteratedFDeriv ℝ n F (P x)‖ ≤ D ^ 30 * F (P x) := by
    cases n with
    | zero =>
      rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (zero_le_one.trans hFx)]
      exact le_mul_of_one_le_left (zero_le_one.trans hFx) (one_le_pow₀ hD)
    | succ n =>
      refine (hjet a H (inv_pos.mpr hRs) (P x) hFx (n + 1) (by omega) hn).trans ?_
      exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD hn) (zero_le_one.trans hFx)
  have hn' : (n : ℕ∞ω) ≤ 30 := by exact_mod_cast hn
  change ‖iteratedFDeriv ℝ n (fun p : Space × Space ↦ graphMetricRoot (b a) p.1 (R • p.2)) x‖ ≤ _
  simp_rw [hscale]
  change ‖iteratedFDeriv ℝ n (fun p ↦ (R * s) • (F ∘ P) p) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' ((hF.comp P.contDiff).contDiffAt.of_le hn'),
    norm_smul, Real.norm_of_nonneg hRs.le, P.iteratedFDeriv_comp_right hF x hn']
  have hnorm : ‖iteratedFDeriv ℝ n F (P x)‖ * (∏ _ : Fin n, ‖P‖) ≤ D ^ 30 * F (P x) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hP)).trans hFn
  refine (mul_le_mul_of_nonneg_left
    ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans hnorm) hRs.le).trans ?_
  · have hb₀ (i j : Fin 3) : ‖b a i j y‖ ≤ B := by
      simpa only [norm_iteratedFDeriv_zero] using hj a i j 0 (by decide) y
    have he : R * s * F (P x) = graphMetricRoot (b a) y ξ := by
      rw [← smul_eq_mul, ← hscale]
      exact congrArg (graphMetricRoot (b a) y) hx
    rw [mul_left_comm, he]
    exact (mul_le_mul_of_nonneg_left
      (graphMetricRoot_upper_of_entries (b a) hB.le y ξ hb₀)
      (pow_nonneg (zero_le_one.trans hD) _)).trans_eq (by dsimp [L, c, R]; ring)

private theorem contDiff_graphMetricRoot
    (b : Fin 3 → Fin 3 → Space → ℝ) (hb : ∀ i j, ContDiff ℝ ∞ (b i j))
    (h : ∀ y ξ, 0 ≤ graphMetricQuadratic b y ξ) :
    ContDiff ℝ ∞ (fun p : Space × Space ↦ graphMetricRoot b p.1 p.2) := by
  have hQ : ContDiff ℝ ∞ (fun p : Space × Space ↦ graphMetricQuadratic b p.1 p.2) := by
    refine contDiff_const.mul (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_)
    have hcoord (k : Fin 3) : ContDiff ℝ ∞ (fun p : Space × Space ↦ p.2 k) :=
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) k).contDiff).comp contDiff_snd
    exact ((hb i j).comp contDiff_fst).mul ((hcoord i).mul (hcoord j))
  exact (contDiff_const.add hQ).sqrt fun p ↦
    (add_pos_of_pos_of_nonneg zero_lt_one (h p.1 p.2)).ne'

/-- Uniform mixed jets for the actual graph square root. The zeroth,
first and second covector derivatives have respective orders one,
zero and minus one. -/
theorem exists_graph_adjoint_metric_root_mixed_jet_bounds
    {t₀ r R : ℝ} (hr : 0 < r) (hrR : r < R) {ψ : ST → ℝ}
    {N : WithTop ℕ} (hN : 30 ≤ N) (hψ : GraphFixedJets t₀ R (fun _ ↦ 1) N 4 ψ)
    {G w d : ℝ} (hG : 0 ≤ G) (hw : 0 < w) (hd : 0 < d)
    (hwlo : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, w ≤ phaseGraphSlope 1 ψ z)
    (hdlo : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, d ≤ physicalGraphRadicand ψ z)
    (hg : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R,
      ‖gradient (fun x ↦ ψ (z.1, x)) z.2‖ ≤ G) :
    let F (a : ℝ) (y ξ : Space) : ℂ := ↑(graphMetricRoot
      (fun i j u ↦ graphAdjointExtendedMatrix t₀ hr hrR ψ i j (a, u)) y ξ)
    ∃ C ≥ (0 : ℝ), ∀ a > t₀, ∀ y ξ, ∀ n ≤ 28,
      ‖iteratedFDeriv ℝ n (fun x ↦ F a x ξ) y‖ ≤ C * japaneseBracket ξ ∧
      ‖iteratedFDeriv ℝ n (fun x ↦ fderiv ℝ (F a x) ξ) y‖ ≤ C ∧
      ‖iteratedFDeriv ℝ n (fun x ↦ fderiv ℝ (fderiv ℝ (F a x)) ξ) y‖ ≤
        C * (japaneseBracket ξ)⁻¹ := by
  intro F
  obtain ⟨κ, hκ, hell⟩ := graph_adjoint_extended_matrix_uniform_elliptic hr hrR hG hw hd
    hψ.1.1.1.1.1 hwlo hdlo hg
  obtain ⟨B, hB, hs, hj, _⟩ := exists_graph_adjoint_matrix_slice_jets hr hrR hψ
    hw hd hwlo hdlo 30 hN
  let b (a : Ioi t₀) (i j : Fin 3) (x : Space) :=
    graphAdjointExtendedMatrix t₀ hr hrR ψ i j (a, x)
  obtain ⟨C, hC, hjet⟩ := exists_graphMetricRoot_normalized_joint_jet_bound b hB hκ
    (fun a i j ↦ (hs a a.property i j).of_le (by simp))
    (fun a ↦ hj a a.property) (fun a ↦ hell a a.property)
  refine ⟨C, hC, ?_⟩
  intro a ha y ξ n hn
  let a' : Ioi t₀ := ⟨a, ha⟩
  have hroot : ContDiff ℝ ∞ (fun p : Space × Space ↦ graphMetricRoot (b a') p.1 p.2) :=
    contDiff_graphMetricRoot (b a') (hs a ha) fun y ξ ↦
      mul_nonneg (sq_nonneg _) ((mul_nonneg hκ.le (sq_nonneg _)).trans (hell a ha y ξ))
  have hF : ContDiff ℝ ∞ (fun p : Space × Space ↦ F a p.1 p.2) :=
    Complex.ofRealCLM.contDiff.comp hroot
  let J := japaneseBracket ξ
  have hJ : 0 < J := japaneseBracket_pos ξ
  have hcancel : J • (J⁻¹ • ξ) = ξ := smul_inv_smul₀ hJ.ne' ξ
  have hComplex (l : ℕ) (_ : n ≤ l) (hl : l ≤ n + 2) :
      ‖iteratedFDeriv ℝ l (fun p : Space × Space ↦ F a p.1 (J • p.2))
        (y, J⁻¹ • ξ)‖ ≤ C * J := by
    let f (p : Space × Space) := graphMetricRoot (b a') p.1 (J • p.2)
    change ‖iteratedFDeriv ℝ l (Complex.ofRealLI ∘ f) (y, J⁻¹ • ξ)‖ ≤ _
    have hf : ContDiff ℝ ∞ f :=
      hroot.comp (contDiff_fst.prodMk ((contDiff_const (c := J)).fun_smul contDiff_snd))
    rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left hf.contDiffAt (by simp)]
    exact hjet a' y ξ l (by omega)
  obtain ⟨h₀, h₁, h₂⟩ := high_riccati_physical_slice_jet_bounds hF hJ n y (J⁻¹ • ξ) hComplex
  simp only [hcancel, Real.rpow_neg_one] at h₀ h₁ h₂
  have he₁ : C * J * J⁻¹ = C := by rw [mul_assoc, mul_inv_cancel₀ hJ.ne', mul_one]
  have he₂ : C * J * J ^ (-2 : ℝ) = C * J⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hJ.le, Real.rpow_natCast]
    field_simp [hJ.ne']
  rw [he₁] at h₁
  rw [he₂] at h₂
  exact ⟨h₀, h₁, h₂⟩

/-- The positive shift weight places the polynomial decay of a compact
Fourier density in the shift measure. Its value at zero is one. -/
@[expose] def graphMetricShiftWeight (z : Space) : ℝ :=
  (japaneseBracket z ^ (12 : ℕ))⁻¹

/-- The weighted spatial shift measure, including the exterior atom. -/
@[expose] def graphMetricShiftMeasure : Measure Space :=
  ((volume : Measure Space) + Measure.dirac (0 : Space)).withDensity
    (fun z ↦ ENNReal.ofReal (graphMetricShiftWeight z))

private theorem graphMetricShiftWeight_pos (z : Space) : 0 < graphMetricShiftWeight z :=
  inv_pos.mpr (pow_pos (japaneseBracket_pos z) _)

private theorem measurable_graphMetricShiftWeight : Measurable graphMetricShiftWeight :=
  (lipschitzWith_japaneseBracket.continuous.measurable.pow_const 12).inv

/-- The weighted shift measure has the moment required by the order-one
Weyl square estimate. -/
theorem integrable_weylPairMoment_graphMetricShiftMeasure :
    Integrable (weylPairMoment 0 0) graphMetricShiftMeasure := by
  unfold graphMetricShiftMeasure
  rw [integrable_withDensity_iff_integrable_smul'
    measurable_graphMetricShiftWeight.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (graphMetricShiftWeight_pos _).le, smul_eq_mul]
  refine Integrable.add_measure ?_ (integrable_dirac eNorm_lt_top)
  have hfun (z : Space) : graphMetricShiftWeight z * weylPairMoment 0 0 z =
      (2 : ℝ) ^ (6 : ℕ) * japaneseBracket z ^ (-6 : ℤ) := by
    rw [weylPairMoment, abs_zero, sub_zero, abs_zero, add_zero, add_zero,
      show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow]
    unfold graphMetricShiftWeight
    rw [mul_left_comm, ← zpow_natCast (japaneseBracket z) 12,
      ← zpow_neg, ← zpow_natCast (japaneseBracket z) 6,
      ← zpow_add₀ (japaneseBracket_pos z).ne']
    rfl
  simp_rw [hfun]
  apply Integrable.const_mul
  refine integrable_japaneseBracket_neg_four.mono'
    ((lipschitzWith_japaneseBracket.continuous.zpow₀ (-6)
      (fun z ↦ Or.inl (japaneseBracket_pos z).ne')).aestronglyMeasurable)
    (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (zpow_nonneg (japaneseBracket_pos z).le _)]
  exact zpow_le_zpow_right₀ (one_le_japaneseBracket z) (by norm_num)

/-- Inserting the shift weight in the measure and dividing it out of the
symbol preserves the Weyl action on every spatial Fourier slice. -/
theorem weylFourierOp_weighted_graphMetricRootShift
    (b : Fin 3 → Fin 3 → Space → ℝ) (f : Space → ℂ) :
    weylFourierOp graphMetricShiftMeasure
      (fun z ξ ↦ graphMetricRootShift b z ξ / (graphMetricShiftWeight z : ℂ)) f =
      weylFourierOp (volume + Measure.dirac 0) (graphMetricRootShift b) f :=
  weylFourierOp_withDensity_div measurable_graphMetricShiftWeight graphMetricShiftWeight_pos _ _

private theorem weighted_graphMetricRootShift_eq_scaled
    (b : Fin 3 → Fin 3 → Space → ℝ) (z : Space) :
    (fun ξ ↦ graphMetricRootShift b z ξ / (graphMetricShiftWeight z : ℂ)) =
      ((japaneseBracket z / japaneseBracket ((2 * Real.pi : ℝ) • z)) ^ (12 : ℕ) : ℝ) •
        highSignedShiftAmplitude (fun ξ ↦ (graphMetricExteriorRoot ξ : ℂ))
          (fun y ξ ↦ (↑(graphMetricRoot b y ξ - graphMetricExteriorRoot ξ) : ℂ))
          ((2 * Real.pi : ℝ) • z) := by
  let c := (2 * Real.pi : ℝ)
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have he : (2 * Real.pi : ℝ)⁻¹ • (c • z) = z := inv_smul_smul₀ hc z
  have hz : c • z = 0 ↔ z = 0 := smul_eq_zero_iff_right hc
  have hpow : (japaneseBracket z / japaneseBracket (c • z)) ^ (12 : ℕ) *
      japaneseBracket (c • z) ^ (12 : ℕ) = japaneseBracket z ^ (12 : ℕ) := by
    rw [← mul_pow, div_mul_cancel₀ _ (japaneseBracket_pos _).ne']
  funext ξ
  change _ = (_ : ℝ) • highSignedShiftAmplitude _ _ (c • z) ξ
  rw [highSignedShiftAmplitude, smul_smul, hpow]
  unfold graphMetricRootShift graphMetricShiftWeight signedAtomShiftAmplitude
  simp only [hz, he, compactWeylShiftAmplitude, windowSpatialFourier,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, div_inv_eq_mul]
  ring

private theorem graphMetric_frequency_ratio_le_one (z : Space) :
    (japaneseBracket z / japaneseBracket ((2 * Real.pi : ℝ) • z)) ^ (12 : ℕ) ≤ 1 := by
  have hc : 1 ≤ 2 * Real.pi := by linarith only [Real.two_le_pi]
  have hn : ‖z‖ ≤ ‖(2 * Real.pi : ℝ) • z‖ := by
    rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hc)]
    exact le_mul_of_one_le_left (norm_nonneg _) hc
  apply pow_le_one₀ (div_nonneg (japaneseBracket_pos _).le (japaneseBracket_pos _).le)
  apply (div_le_one (japaneseBracket_pos _)).2
  apply Real.sqrt_le_sqrt
  exact add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) hn 2) 1

/-- Fourier-weight transfer between the angular shift convention and
Mathlib's spatial Fourier shift convention. -/
theorem weylAmplitudeBounds_weighted_graphMetricRootShift
    (b : Fin 3 → Fin 3 → Space → ℝ)
    (h : WeylAmplitudeBounds
      (highSignedShiftAmplitude (fun ξ ↦ (graphMetricExteriorRoot ξ : ℂ))
        (fun y ξ ↦ (↑(graphMetricRoot b y ξ - graphMetricExteriorRoot ξ) : ℂ))) 1) :
    ∃ H : WeylAmplitudeBounds
      (fun z ξ ↦ graphMetricRootShift b z ξ / (graphMetricShiftWeight z : ℂ)) 1,
      H.C₀ = h.C₀ ∧ H.C₁ = h.C₁ ∧ H.C₂ = h.C₂ := by
  let c := (2 * Real.pi : ℝ)
  let R (z : Space) := (japaneseBracket z / japaneseBracket (c • z)) ^ (12 : ℕ)
  have hR₀ (z : Space) : 0 ≤ R z := by
    exact pow_nonneg (div_nonneg (japaneseBracket_pos _).le (japaneseBracket_pos _).le) _
  have hR : Measurable R := by
    exact (lipschitzWith_japaneseBracket.continuous.measurable.div
      (lipschitzWith_japaneseBracket.continuous.measurable.comp
        (continuous_id.const_smul c).measurable)).pow_const _
  have hmeas : Measurable (Function.uncurry
      fun z ξ ↦ graphMetricRootShift b z ξ / (graphMetricShiftWeight z : ℂ)) := by
    have he := funext fun p : Space × Space ↦
      congrFun (weighted_graphMetricRootShift_eq_scaled b p.1) p.2
    change Measurable (fun p : Space × Space ↦ graphMetricRootShift b p.1 p.2 /
      (graphMetricShiftWeight p.1 : ℂ))
    rw [he]
    have hm : Measurable (fun p : Space × Space ↦ (c • p.1, p.2)) :=
      ((continuous_id.const_smul c).measurable.comp measurable_fst).prodMk measurable_snd
    have hm' := h.measurable.comp hm
    change Measurable (fun p : Space × Space ↦ R p.1 •
      (Function.uncurry (highSignedShiftAmplitude _ _)) (c • p.1, p.2))
    exact (hR.comp measurable_fst).smul hm'
  refine ⟨{
    measurable := hmeas
    contDiff := fun z ↦ by
      rw [weighted_graphMetricRootShift_eq_scaled]
      exact contDiff_const.smul (h.contDiff (c • z))
    C₀ := h.C₀
    C₁ := h.C₁
    C₂ := h.C₂
    norm_le := fun z ξ ↦ by
      rw [congrFun (weighted_graphMetricRootShift_eq_scaled b z) ξ, Pi.smul_apply,
        norm_smul, Real.norm_of_nonneg (hR₀ z)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (graphMetric_frequency_ratio_le_one z)).trans
        (h.norm_le (c • z) ξ)
    norm_fderiv_le := fun z ξ ↦ by
      rw [weighted_graphMetricRootShift_eq_scaled, fderiv_const_smul_field, Pi.smul_apply,
        norm_smul, Real.norm_of_nonneg (hR₀ z)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (graphMetric_frequency_ratio_le_one z)).trans
        (h.norm_fderiv_le (c • z) ξ)
    norm_second_fderiv_le := fun z ξ ↦ by
      rw [weighted_graphMetricRootShift_eq_scaled]
      simp_rw [fderiv_const_smul_field]
      rw [Pi.smul_apply]
      exact ((ContinuousLinearMap.opNorm_smul_le _ _).trans (by
        rw [Real.norm_of_nonneg (hR₀ z)]
        exact mul_le_of_le_one_left (norm_nonneg _) (graphMetric_frequency_ratio_le_one z))).trans
        (h.norm_second_fderiv_le (c • z) ξ) }, rfl, rfl, rfl⟩

private theorem norm_iteratedFDeriv_sub_const_le_double {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : Space → V) (v : V) (n : ℕ) (y : Space) {D : ℝ}
    (hf : ‖iteratedFDeriv ℝ n f y‖ ≤ D) (hv : ‖v‖ ≤ D) :
    ‖iteratedFDeriv ℝ n (fun x ↦ f x - v) y‖ ≤ 2 * D := by
  cases n with
  | zero =>
    simp only [norm_iteratedFDeriv_zero] at hf ⊢
    exact (norm_sub_le _ _).trans ((add_le_add hf hv).trans_eq (by ring))
  | succ n =>
    rw [iteratedFDeriv_sub_const_apply (Nat.succ_le_succ (Nat.zero_le n))]
    exact hf.trans (by linarith only [hv, norm_nonneg v])

private theorem graphMetric_amplitude_bounds_of_slice_jets
    (b : Fin 3 → Fin 3 → Space → ℝ) {K : Set Space}
    (hd : ∀ i j y, y ∉ K → b i j y = if i = j then 1 else 0)
    {A C : ℝ} (hC : 0 ≤ C)
    (hshift : ∀ {a : Space → Space → ℂ} {p : Space → ℂ} {L j : ℝ}, 0 ≤ L →
      ContDiff ℝ ∞ (Function.uncurry a) → (∀ ξ, tsupport (fun y ↦ a y ξ) ⊆ K) →
      (∀ n ≤ 12, ∀ y ξ, ‖iteratedFDeriv ℝ n (fun x ↦ a x ξ) y‖ ≤ L * japaneseBracket ξ ^ j) →
      (∀ n ≤ 12, ∀ y ξ, ‖iteratedFDeriv ℝ n (fun x ↦ fderiv ℝ (a x) ξ) y‖ ≤
        L * japaneseBracket ξ ^ (j - 1)) →
      (∀ n ≤ 12, ∀ y ξ, ‖iteratedFDeriv ℝ n (fun x ↦ fderiv ℝ (fderiv ℝ (a x)) ξ) y‖ ≤
        L * japaneseBracket ξ ^ (j - 2)) →
      ContDiff ℝ 2 p →
      (∀ ξ, ‖p ξ‖ ≤ L * japaneseBracket ξ ^ j) →
      (∀ ξ, ‖fderiv ℝ p ξ‖ ≤ L * japaneseBracket ξ ^ (j - 1)) →
      (∀ ξ, ‖fderiv ℝ (fderiv ℝ p) ξ‖ ≤ L * japaneseBracket ξ ^ (j - 2)) →
      ∃ h : WeylAmplitudeBounds (highSignedShiftAmplitude p a) j,
        h.C₀ = A * L ∧ h.C₁ = A * L ∧ h.C₂ = A * L)
    (hK : IsClosed K) {y₀ : Space} (hy₀ : y₀ ∉ K)
    (hF : ContDiff ℝ ∞ (fun p : Space × Space ↦ (graphMetricRoot b p.1 p.2 : ℂ)))
    (hJ : ∀ n ≤ 12, ∀ y ξ,
      ‖iteratedFDeriv ℝ n (fun x ↦ (graphMetricRoot b x ξ : ℂ)) y‖ ≤ C * japaneseBracket ξ ∧
      ‖iteratedFDeriv ℝ n (fun x ↦ fderiv ℝ (fun u ↦ (graphMetricRoot b x u : ℂ)) ξ) y‖ ≤ C ∧
      ‖iteratedFDeriv ℝ n (fun x ↦ fderiv ℝ
        (fderiv ℝ (fun u ↦ (graphMetricRoot b x u : ℂ))) ξ) y‖ ≤ C * (japaneseBracket ξ)⁻¹) :
    ∃ H : WeylAmplitudeBounds
      (fun z ξ ↦ graphMetricRootShift b z ξ / (graphMetricShiftWeight z : ℂ)) 1,
      H.C₀ = A * (2 * C) ∧ H.C₁ = A * (2 * C) ∧ H.C₂ = A * (2 * C) := by
  let F (y ξ : Space) : ℂ := ↑(graphMetricRoot b y ξ)
  let p (ξ : Space) : ℂ := ↑(graphMetricExteriorRoot ξ)
  let q (y ξ : Space) : ℂ := ↑(graphMetricRoot b y ξ - graphMetricExteriorRoot ξ)
  have hqeq (y ξ : Space) : q y ξ = F y ξ - p ξ := Complex.ofReal_sub _ _
  have hsupp (ξ : Space) : tsupport (fun y ↦ q y ξ) ⊆ K :=
    tsupport_graphMetricRoot_sub_exterior hK hd ξ
  have hsame : F y₀ = p := by
    funext ξ
    have hsum : (∑ i, ∑ j, b i j y₀ * (ξ i * ξ j)) = ∑ i : Fin 3, (ξ i) ^ 2 := by
      simp [hd _ _ _ hy₀, ite_mul, pow_two]
    unfold F p graphMetricRoot graphMetricExteriorRoot graphMetricQuadratic
    rw [hsum]
  have hFsec (y : Space) : ContDiff ℝ ∞ (F y) :=
    hF.comp (contDiff_const.prodMk contDiff_id)
  have hp : ContDiff ℝ ∞ p := hsame ▸ hFsec y₀
  have hq : ContDiff ℝ ∞ (Function.uncurry q) := by
    change ContDiff ℝ ∞ (fun p' : Space × Space ↦ q p'.1 p'.2)
    simp_rw [hqeq]
    exact hF.sub (hp.comp contDiff_snd)
  have hp₀ (ξ : Space) : ‖p ξ‖ ≤ C * japaneseBracket ξ := by
    rw [← hsame]
    simpa only [norm_iteratedFDeriv_zero] using (hJ 0 (by decide) y₀ ξ).1
  have hp₁ (ξ : Space) : ‖fderiv ℝ p ξ‖ ≤ C := by
    rw [← hsame]
    simpa only [norm_iteratedFDeriv_zero] using (hJ 0 (by decide) y₀ ξ).2.1
  have hp₂ (ξ : Space) : ‖fderiv ℝ (fderiv ℝ p) ξ‖ ≤ C * (japaneseBracket ξ)⁻¹ := by
    rw [← hsame]
    simpa only [norm_iteratedFDeriv_zero] using (hJ 0 (by decide) y₀ ξ).2.2
  have hp₁diff : Differentiable ℝ (fderiv ℝ p) :=
    (hp.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have hq₁ (x ξ : Space) : fderiv ℝ (q x) ξ = fderiv ℝ (F x) ξ - fderiv ℝ p ξ :=
    by
      rw [show q x = (fun ξ ↦ F x ξ - p ξ) from funext (hqeq x)]
      exact fderiv_sub ((hFsec x).differentiable (by simp) ξ) (hp.differentiable (by simp) ξ)
  have hq₂ (x ξ : Space) : fderiv ℝ (fderiv ℝ (q x)) ξ =
      fderiv ℝ (fderiv ℝ (F x)) ξ - fderiv ℝ (fderiv ℝ p) ξ := by
    rw [show fderiv ℝ (q x) = (fun ξ ↦ fderiv ℝ (F x) ξ - fderiv ℝ p ξ) from
      funext (hq₁ x)]
    exact fderiv_sub (((hFsec x).fderiv_right (m := ∞) (by simp)).differentiable
      (by simp) ξ) (hp₁diff ξ)
  have neq : (1 : ℝ) - 2 = -1 := by norm_num
  have h₀ (n : ℕ) (hn : n ≤ 12) (y ξ : Space) :
      ‖iteratedFDeriv ℝ n (fun x ↦ q x ξ) y‖ ≤ 2 * C * japaneseBracket ξ ^ (1 : ℝ) := by
    simpa only [hqeq, Real.rpow_one, mul_assoc] using
      (norm_iteratedFDeriv_sub_const_le_double (V := ℂ) (fun x ↦ F x ξ) (p ξ) n y (hJ n hn y ξ).1 (hp₀ ξ))
  have h₁ (n : ℕ) (hn : n ≤ 12) (y ξ : Space) :
      ‖iteratedFDeriv ℝ n (fun x ↦ fderiv ℝ (q x) ξ) y‖ ≤
        2 * C * japaneseBracket ξ ^ ((1 : ℝ) - 1) := by
    simpa only [hq₁, sub_self, Real.rpow_zero, mul_one] using
      (norm_iteratedFDeriv_sub_const_le_double (V := Space →L[ℝ] ℂ)
        (fun x ↦ fderiv ℝ (F x) ξ) (fderiv ℝ p ξ) n y (hJ n hn y ξ).2.1 (hp₁ ξ))
  have h₂ (n : ℕ) (hn : n ≤ 12) (y ξ : Space) :
      ‖iteratedFDeriv ℝ n (fun x ↦ fderiv ℝ (fderiv ℝ (q x)) ξ) y‖ ≤
        2 * C * japaneseBracket ξ ^ ((1 : ℝ) - 2) := by
    simpa only [hq₂, neq, Real.rpow_neg_one, mul_assoc] using
      (norm_iteratedFDeriv_sub_const_le_double (V := Space →L[ℝ] Space →L[ℝ] ℂ)
        (fun x ↦ fderiv ℝ (fderiv ℝ (F x)) ξ) (fderiv ℝ (fderiv ℝ p) ξ)
        n y (hJ n hn y ξ).2.2 (hp₂ ξ))
  have hC₂ : C ≤ 2 * C := by linarith only [hC]
  obtain ⟨HQ, h₀Q, h₁Q, h₂Q⟩ := hshift (p := p) (a := q) (j := 1) (L := 2 * C)
    (by positivity) hq hsupp h₀ h₁ h₂ (hp.of_le (by simp))
    (fun ξ ↦ by
      rw [Real.rpow_one]
      exact (hp₀ ξ).trans (mul_le_mul_of_nonneg_right hC₂ (japaneseBracket_pos _).le))
    (fun ξ ↦ by
      rw [sub_self, Real.rpow_zero, mul_one]
      exact (hp₁ ξ).trans hC₂)
    (fun ξ ↦ by
      rw [neq, Real.rpow_neg_one]
      exact (hp₂ ξ).trans (mul_le_mul_of_nonneg_right hC₂ (inv_nonneg.mpr (japaneseBracket_pos _).le)))
  obtain ⟨H, he₀, he₁, he₂⟩ := weylAmplitudeBounds_weighted_graphMetricRootShift b HQ
  exact ⟨H, he₀.trans h₀Q, he₁.trans h₁Q, he₂.trans h₂Q⟩

/-- The Fourier amplitudes of the actual extended graph square root have
uniform order-one symbol bounds in the weighted shift measure. -/
theorem exists_graph_adjoint_metric_root_shift_amplitude_bounds
    {t₀ r R : ℝ} (hr : 0 < r) (hrR : r < R) {ψ : ST → ℝ}
    {N : WithTop ℕ} (hN : 30 ≤ N) (hψ : GraphFixedJets t₀ R (fun _ ↦ 1) N 4 ψ)
    {G w d : ℝ} (hG : 0 ≤ G) (hw : 0 < w) (hd : 0 < d)
    (hwlo : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, w ≤ phaseGraphSlope 1 ψ z)
    (hdlo : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, d ≤ physicalGraphRadicand ψ z)
    (hg : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R,
      ‖gradient (fun x ↦ ψ (z.1, x)) z.2‖ ≤ G) :
    ∃ C ≥ (0 : ℝ), ∀ a > t₀,
      let b (i j : Fin 3) (y : Space) := graphAdjointExtendedMatrix t₀ hr hrR ψ i j (a, y)
      ∃ H : WeylAmplitudeBounds
        (fun z ξ ↦ graphMetricRootShift b z ξ / (graphMetricShiftWeight z : ℂ)) 1,
        H.C₀ = C ∧ H.C₁ = C ∧ H.C₂ = C := by
  obtain ⟨κ, hκ, hell⟩ := graph_adjoint_extended_matrix_uniform_elliptic hr hrR hG hw hd
    hψ.1.1.1.1.1 hwlo hdlo hg
  obtain ⟨_, _, hs, _, hext⟩ := exists_graph_adjoint_matrix_slice_jets hr hrR hψ
    hw hd hwlo hdlo 30 hN
  obtain ⟨C, hC, hj⟩ := exists_graph_adjoint_metric_root_mixed_jet_bounds hr hrR hN hψ
    hG hw hd hwlo hdlo hg
  let K := tsupport (graphSourceCutoff hr hrR)
  have hK : IsCompact K := (graph_source_cutoff_spec hr hrR).2.1
  obtain ⟨A, hA, hshift⟩ := exists_highSignedShiftAmplitude_bounds hK
  refine ⟨A * (2 * C), mul_nonneg hA (by positivity), ?_⟩
  intro a ha b
  have hF : ContDiff ℝ ∞ (fun p : Space × Space ↦ (graphMetricRoot b p.1 p.2 : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_graphMetricRoot b (hs a ha) fun y ξ ↦
      mul_nonneg (sq_nonneg _) ((mul_nonneg hκ.le (sq_nonneg _)).trans (hell a ha y ξ)))
  let y₀ := (R + 1) • (EuclideanSpace.basisFun (Fin 3) ℝ 0)
  have hy₀ : y₀ ∉ K := by
    intro hy
    have h := mem_ball_zero_iff.mp ((graph_source_cutoff_spec hr hrR).2.2.1 hy)
    have hR : 0 < R := hr.trans hrR
    rw [show ‖y₀‖ = R + 1 by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), OrthonormalBasis.norm_eq_one, mul_one]] at h
    linarith only [h]
  exact graphMetric_amplitude_bounds_of_slice_jets b (hext a) hC hshift hK.isClosed hy₀ hF
    (fun n hn y ξ ↦ hj a ha y ξ n (by omega))

/-- The root shift amplitudes are Hermitian in the shift variable, including
the coefficient at the exterior atom. -/
theorem conj_weighted_graphMetricRootShift_neg
    (b : Fin 3 → Fin 3 → Space → ℝ) (z ξ : Space) :
    conj (graphMetricRootShift b (-z) ξ / (graphMetricShiftWeight (-z) : ℂ)) =
      graphMetricRootShift b z ξ / (graphMetricShiftWeight z : ℂ) := by
  have h := conj_compactWeylShiftAmplitude_neg
    (fun p : Unit × Space ↦ (graphMetricExteriorRoot p.2 : ℂ))
    (fun p : Unit × Space × Space ↦
      (↑(graphMetricRoot b p.2.1 p.2.2 - graphMetricExteriorRoot p.2.2) : ℂ))
    (fun _ _ ↦ Complex.conj_ofReal _) (fun _ _ _ ↦ Complex.conj_ofReal _) () z ξ
  have hw : graphMetricShiftWeight (-z) = graphMetricShiftWeight z := by
    simp only [graphMetricShiftWeight, japaneseBracket, norm_neg]
  rw [map_div₀, hw, Complex.conj_ofReal]
  exact congrArg (fun v : ℂ ↦ v / (graphMetricShiftWeight z : ℂ)) h

/-- Inverse-symbol synthesis agrees in the weighted shift measure and in
the original sum of spatial volume and the exterior atom. -/
theorem integral_weighted_graphMetricRootShift_eq
    (b : Fin 3 → Fin 3 → Space → ℝ) (y ξ : Space) :
    (∫ z, shiftPhase z y * (graphMetricRootShift b z ξ / (graphMetricShiftWeight z : ℂ))
      ∂graphMetricShiftMeasure) =
    ∫ z, shiftPhase z y * graphMetricRootShift b z ξ ∂(volume + Measure.dirac 0) := by
  rw [graphMetricShiftMeasure,
    integral_withDensity_eq_integral_toReal_smul measurable_graphMetricShiftWeight.ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact .of_forall fun z ↦ by
    dsimp only
    rw [ENNReal.toReal_ofReal (graphMetricShiftWeight_pos z).le, Complex.real_smul]
    field_simp [Complex.ofReal_ne_zero.mpr (graphMetricShiftWeight_pos z).ne']

/-- The bilinear Fourier metric symbol associated with shift coefficients.
The two factors of `2π` match the physical directional derivatives. -/
@[expose] def graphMetricBilinearShift (A : Fin 3 → Fin 3 → ℂ) :
    Space →L[ℝ] Space →L[ℝ] ℂ :=
  ∑ i, ∑ j, (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) j).smulRight
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).smulRight
      (((2 * Real.pi) ^ 2 : ℝ) • A i j))

/-- Evaluating the Fourier metric bilinear symbol gives the corresponding
coordinate quadratic expression with separate input and output covectors. -/
theorem graphMetricBilinearShift_apply (A : Fin 3 → Fin 3 → ℂ) (u v : Space) :
    graphMetricBilinearShift A u v =
      ∑ i, ∑ j, (u j * v i : ℝ) • ((((2 * Real.pi) ^ 2 : ℝ)) • A i j) := by
  simp only [graphMetricBilinearShift, sum_apply, ContinuousLinearMap.smulRight_apply,
    smul_apply, PiLp.proj_apply, smul_smul, mul_assoc]

/-- The Fourier metric bilinear symbol is bounded by the sum of the absolute
values of its coefficients in the orthonormal spatial basis. -/
theorem norm_graphMetricBilinearShift_le (A : Fin 3 → Fin 3 → ℂ) :
    ‖graphMetricBilinearShift A‖ ≤ ((2 * Real.pi) ^ 2 : ℝ) * ∑ i, ∑ j, ‖A i j‖ := by
  let c := (2 * Real.pi) ^ 2
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) fun u ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)) (norm_nonneg _)) fun v ↦ ?_
  rw [graphMetricBilinearShift_apply]
  calc
    _ ≤ ∑ i : Fin 3, ∑ j : Fin 3, ‖u‖ * ‖v‖ * (c * ‖A i j‖) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_))
      rw [norm_smul, norm_mul, norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (PiLp.norm_apply_le u j) (PiLp.norm_apply_le v i)
          (norm_nonneg _) (norm_nonneg _)) (mul_nonneg (sq_nonneg _) (norm_nonneg _))
    _ = _ := by simp only [← Finset.mul_sum]; dsimp only [c]; ring

/-- The weighted shift measure is invariant under reflection of the shift. -/
theorem map_neg_graphMetricShiftMeasure :
    Measure.map (fun z : Space ↦ -z) graphMetricShiftMeasure = graphMetricShiftMeasure := by
  let μ : Measure Space := volume + Measure.dirac 0
  let w (z : Space) := ENNReal.ofReal (graphMetricShiftWeight z)
  have hw : Measurable w := measurable_graphMetricShiftWeight.ennreal_ofReal
  have hneg : Measurable (fun z : Space ↦ -z) := measurable_neg
  have hμ : Measure.map (fun z : Space ↦ -z) μ = μ := by
    simp only [μ, Measure.map_add _ _ hneg, Measure.map_neg_eq_self, Measure.map_dirac' hneg, neg_zero]
  ext A hA
  change (Measure.map (fun z : Space ↦ -z) (μ.withDensity w)) A = (μ.withDensity w) A
  rw [Measure.map_apply hneg hA, withDensity_apply _ (hneg hA), withDensity_apply _ hA,
    ← lintegral_indicator (hneg hA), ← lintegral_indicator hA]
  have h := lintegral_map (μ := μ) (hw.indicator hA) hneg
  rw [hμ] at h
  rw [h]
  apply lintegral_congr
  intro z
  by_cases hz : -z ∈ A
  · simp only [Set.indicator_of_mem hz, Set.indicator_of_mem (show z ∈ (fun v : Space ↦ -v) ⁻¹' A from hz)]
    simp only [w, graphMetricShiftWeight, japaneseBracket, norm_neg]
  · simp only [Set.indicator_of_notMem hz,
      Set.indicator_of_notMem (show z ∉ (fun v : Space ↦ -v) ⁻¹' A from hz)]

private theorem graphMetric_moment_domination (z : Space) :
    (1 + ‖z‖) ^ (2 : ℕ) ≤ weylPairMoment 0 0 z := by
  have h₁ : 1 + ‖z‖ ≤ 2 * japaneseBracket z := by
    rw [two_mul]
    exact add_le_add (one_le_japaneseBracket z) (norm_le_japaneseBracket z)
  have h₂ : 1 ≤ 2 * japaneseBracket z :=
    (le_add_of_nonneg_right (norm_nonneg z)).trans h₁
  rw [weylPairMoment, show (6 : ℝ) + |0 - 0| + |0| = ((6 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]
  exact (pow_le_pow_left₀ (by positivity) h₁ 2).trans (pow_le_pow_right₀ h₂ (by decide))

/-- The weighted shift measure is finite and has a second absolute shift
moment. -/
theorem integrable_graphMetricShiftMeasure_shift_square :
    Integrable (fun z : Space ↦ (1 + ‖z‖) ^ (2 : ℕ)) graphMetricShiftMeasure :=
  integrable_weylPairMoment_graphMetricShiftMeasure.mono' (by fun_prop)
    (.of_forall fun z ↦ (Real.norm_of_nonneg (sq_nonneg _)).trans_le (graphMetric_moment_domination z))

instance : IsFiniteMeasure graphMetricShiftMeasure := by
  apply (integrable_const_iff_isFiniteMeasure (one_ne_zero : (1 : ℝ) ≠ 0)).mp
  refine integrable_graphMetricShiftMeasure_shift_square.mono' (by fun_prop)
    (.of_forall fun z ↦ ?_)
  rw [norm_one]
  exact one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg z))

/-- Shift coefficients of the metric entries, including the identity atom. -/
@[expose] noncomputable def graphMetricEntryShift (b : Fin 3 → Fin 3 → Space → ℝ)
    (i j : Fin 3) (z : Space) : ℂ :=
  compactWeylShiftAmplitude
    (fun _ : Unit × Space ↦ ↑(if i = j then (1 : ℝ) else 0))
    (fun p : Unit × Space × Space ↦ ↑(b i j p.2.1 - if i = j then (1 : ℝ) else 0))
    ((), z, 0)

private theorem inverse_graphMetricEntryShift
    (b : Fin 3 → Fin 3 → Space → ℝ) (i j : Fin 3) (y : Space)
    (hs : ContDiff ℝ 8 (fun x ↦ b i j x))
    (hc : HasCompactSupport (fun x ↦ (↑(b i j x - if i = j then (1 : ℝ) else 0) : ℂ))) :
    (∫ z, shiftPhase z y * graphMetricEntryShift b i j z ∂(volume + Measure.dirac 0)) =
      (b i j y : ℂ) := by
  let e : ℝ := if i = j then 1 else 0
  have h := integral_compactWeylShiftAmplitude
    (fun _ : Unit × Space ↦ (e : ℂ))
    (fun p : Unit × Space × Space ↦ (↑(b i j p.2.1 - e) : ℂ))
    () y 0 (Complex.ofRealCLM.contDiff.comp (hs.sub (contDiff_const (c := e)))) hc
  change _ = _ at h
  simp only [smul_eq_mul] at h
  change (∫ z, shiftPhase z y * graphMetricEntryShift b i j z ∂(volume + Measure.dirac 0)) =
    (e : ℂ) + ↑(b i j y - e) at h
  rw [h, Complex.ofReal_sub]
  ring

/-- The inverse Fourier symbol of the diagonal of the metric bilinear shift
is the actual metric quadratic expression. -/
theorem integral_graphMetricBilinearShift_diagonal
    (b : Fin 3 → Fin 3 → Space → ℝ) (ξ y : Space)
    (hs : ∀ i j, ContDiff ℝ 8 (b i j))
    (hc : ∀ i j, HasCompactSupport
      (fun x ↦ (↑(b i j x - if i = j then (1 : ℝ) else 0) : ℂ)))
    (ha : ∀ i j, Integrable (graphMetricEntryShift b i j) (volume + Measure.dirac 0)) :
    (∫ z, shiftPhase z y * graphMetricBilinearShift (fun i j ↦ graphMetricEntryShift b i j z) ξ ξ
      ∂(volume + Measure.dirac 0)) = (graphMetricQuadratic b y ξ : ℂ) := by
  let μ : Measure Space := volume + Measure.dirac 0
  let m (i j : Fin 3) : ℝ := (ξ j * ξ i) * (2 * Real.pi) ^ 2
  let g (i j : Fin 3) (z : Space) := shiftPhase z y * graphMetricEntryShift b i j z
  have hph : Continuous (fun z : Space ↦ shiftPhase z y) := by
    unfold shiftPhase
    fun_prop
  have hi (i j : Fin 3) : Integrable (g i j) μ := by
    refine (ha i j).norm.mono' (hph.aestronglyMeasurable.mul (ha i j).aestronglyMeasurable)
      (.of_forall fun z ↦ ?_)
    simp only [g, norm_mul, shiftPhase, Complex.norm_exp_ofReal_mul_I, one_mul, le_refl]
  have hf (z : Space) : shiftPhase z y *
      graphMetricBilinearShift (fun i j ↦ graphMetricEntryShift b i j z) ξ ξ =
      ∑ i, ∑ j, (m i j : ℂ) * g i j z := by
    simp only [graphMetricBilinearShift_apply, Finset.mul_sum, Complex.real_smul]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [m, g, Complex.ofReal_mul]
    ring
  simp_rw [hf]
  rw [integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ (hi i j).const_mul _))]
  simp_rw [integral_finsetSum _ (fun j _ ↦ (hi _ j).const_mul _), integral_const_mul]
  have hg (i j : Fin 3) : (∫ z, g i j z ∂μ) = (b i j y : ℂ) :=
    inverse_graphMetricEntryShift b i j y (hs i j) (hc i j)
  simp only [hg, graphMetricQuadratic, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  dsimp [m]
  push_cast
  ring

private theorem integral_graphMetricSquareShift_eq
    (b : Fin 3 → Fin 3 → Space → ℝ) {K : Set Space} (hK : IsCompact K)
    (hb : ∀ i j, ContDiff ℝ 8 (b i j))
    (hext : ∀ i j y, y ∉ K → b i j y = if i = j then 1 else 0) (y ξ : Space) :
    (∫ z, shiftPhase z y * graphMetricSquareShift b z ξ ∂(volume + Measure.dirac 0)) =
      (↑(1 + graphMetricQuadratic b y ξ) : ℂ) := by
  let c : Unit × Space → ℂ := fun p ↦
    ↑(1 + (2 * Real.pi) ^ 2 * ∑ i : Fin 3, (p.2 i) ^ 2 : ℝ)
  let q : Unit × Space × Space → ℂ := fun p ↦
    ↑(graphMetricQuadratic b p.2.1 p.2.2 -
      (2 * Real.pi) ^ 2 * ∑ i : Fin 3, (p.2.2 i) ^ 2 : ℝ)
  have hf : ContDiff ℝ 8 (fun x ↦ graphMetricQuadratic b x ξ) :=
    contDiff_const.mul (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
      (hb i j).mul contDiff_const)
  have hd : ContDiff ℝ 8 (fun x ↦ q ((), x, ξ)) := by
    change ContDiff ℝ 8 (Complex.ofRealCLM ∘ fun x ↦ graphMetricQuadratic b x ξ -
      (2 * Real.pi) ^ 2 * ∑ i : Fin 3, (ξ i) ^ 2)
    exact Complex.ofRealCLM.contDiff.comp (hf.sub contDiff_const)
  have hc : HasCompactSupport (fun x ↦ q ((), x, ξ)) := by
    apply hK.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra h
    apply hx
    have hs : (∑ i, ∑ j, b i j x * (ξ i * ξ j)) = ∑ i : Fin 3, (ξ i) ^ 2 := by
      simp [hext _ _ _ h, ite_mul, pow_two]
    change (↑(graphMetricQuadratic b x ξ - (2 * Real.pi) ^ 2 *
      ∑ i : Fin 3, (ξ i) ^ 2 : ℝ) : ℂ) = 0
    rw [graphMetricQuadratic, hs, sub_self, Complex.ofReal_zero]
  have h := integral_compactWeylShiftAmplitude c q () y ξ hd hc
  simp only [smul_eq_mul] at h
  change (∫ z, shiftPhase z y * graphMetricSquareShift b z ξ ∂(volume + Measure.dirac 0)) =
    c ((), ξ) + q ((), y, ξ) at h
  rw [h]
  dsimp [c, q]
  push_cast
  ring

private theorem integrable_graphMetricUnitAtom :
    Integrable (Set.indicator ({(0 : Space)} : Set Space) (fun _ ↦ (1 : ℂ)))
      (volume + Measure.dirac 0) := by
  apply (integrable_indicator_iff (measurableSet_singleton 0)).2
  exact integrableOn_singleton (by simp) (by simp)

private theorem integral_graphMetricUnitAtom (y : Space) :
    (∫ z, shiftPhase z y * Set.indicator ({(0 : Space)} : Set Space) (fun _ ↦ (1 : ℂ)) z
      ∂(volume + Measure.dirac 0)) = 1 := by
  change (∫ z : Space, shiftPhase z y * Set.indicator ({0} : Set Space) (fun _ ↦ (1 : ℂ)) z
    ∂(volume + Measure.dirac 0)) = 1
  simp_rw [← Set.indicator_mul_right (f := fun z ↦ shiftPhase z y)]
  rw [integral_indicator (measurableSet_singleton 0), Measure.restrict_singleton]
  simp [shiftPhase]

/-- The metric square comparison on a Schwartz slice. The order-one
amplitude bounds use the weighted shift measure. The metric entry amplitudes
use the original measure, with the identity and mass contributions at zero. -/
theorem norm_graphMetric_weyl_square_sub_physical_energy_le
    (b : Fin 3 → Fin 3 → Space → ℝ) {K : Set Space} (hK : IsCompact K)
    (hb : ∀ i j, ContDiff ℝ 8 (b i j))
    (hext : ∀ i j y, y ∉ K → b i j y = if i = j then 1 else 0)
    (hs : ∀ i j y, b i j y = b j i y)
    (hpos : ∀ y ξ, 0 < 1 + graphMetricQuadratic b y ξ)
    (hq : WeylAmplitudeBounds
      (fun z ξ ↦ graphMetricRootShift b z ξ / (graphMetricShiftWeight z : ℂ)) 1)
    {A : Space → ℝ} (hA : ∀ z i j, ‖graphMetricEntryShift b i j z‖ ≤ A z)
    (hm : Integrable (fun z ↦ A z * (1 + ‖z‖) ^ (2 : ℕ)) (volume + Measure.dirac 0))
    (f : SchwartzMap Space ℂ) :
    let e := EuclideanSpace.basisFun (Fin 3) ℝ
    let ν : Measure Space := volume + Measure.dirac 0
    let F : SchwartzMap Space ℂ := 𝓕 f
    ‖(lpNorm (weylFourierOp ν (graphMetricRootShift b) F) 2 volume ^ 2 : ℝ) -
      ((lpNorm F 2 volume ^ 2 : ℝ) + ∫ y, ∑ i, ∑ j,
        (b i j y : ℂ) * fderiv ℝ f y (e i) * conj (fderiv ℝ f y (e j)))‖ ≤
      ((((hq.C₂ * hq.C₀ + hq.C₀ * hq.C₂) / 8 + hq.C₁ * hq.C₁ / 4) *
          (∫ z, weylPairMoment 0 0 z ∂graphMetricShiftMeasure) ^ 2) +
        (∫ z, (1 / 4 : ℝ) * (((2 * Real.pi) ^ 2 * 9 * A z) * ‖z‖ ^ 2) ∂ν)) *
        lpNorm F 2 volume ^ 2 := by
  intro e ν F
  let q (z ξ : Space) := graphMetricRootShift b z ξ / (graphMetricShiftWeight z : ℂ)
  let c := (2 * Real.pi) ^ 2
  let B (z : Space) := graphMetricBilinearShift (fun i j ↦ graphMetricEntryShift b i j z)
  let δ (z : Space) := Set.indicator ({(0 : Space)} : Set Space) (fun _ ↦ (1 : ℂ)) z
  let m (z : Space) := c * 9 * A z
  have hA₀ (z : Space) : 0 ≤ A z := (norm_nonneg _).trans (hA z 0 0)
  have hAe : AEStronglyMeasurable A ν := by
    have h := hm.aestronglyMeasurable.mul
      (by fun_prop : AEStronglyMeasurable (fun z : Space ↦ ((1 + ‖z‖) ^ (2 : ℕ))⁻¹) ν)
    apply h.congr
    exact .of_forall fun z ↦ by
      change A z * (1 + ‖z‖) ^ (2 : ℕ) * ((1 + ‖z‖) ^ (2 : ℕ))⁻¹ = A z
      rw [mul_assoc, mul_inv_cancel₀ (by positivity), mul_one]
  have hAi : Integrable A ν := hm.mono' hAe (.of_forall fun z ↦ by
    rw [Real.norm_of_nonneg (hA₀ z)]
    exact le_mul_of_one_le_right (hA₀ z) (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))))
  let b₀ (i j : Fin 3) : ℂ := ↑(if i = j then (1 : ℝ) else 0)
  let b₁ (i j : Fin 3) (x : Space) : ℂ := ↑(b i j x - if i = j then (1 : ℝ) else 0)
  have hb₁ (i j : Fin 3) : ContDiff ℝ 8 (b₁ i j) :=
    Complex.ofRealCLM.contDiff.comp ((hb i j).sub contDiff_const)
  have hbc (i j : Fin 3) : HasCompactSupport (b₁ i j) := by
    apply hK.of_isClosed_subset isClosed_closure
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra h
    exact hx (by simp only [b₁, hext i j x h, sub_self, Complex.ofReal_zero])
  have haM (i j : Fin 3) : Measurable (graphMetricEntryShift b i j) := by
    have hc := (VectorFourier.fourierIntegral_continuous
      Real.continuous_fourierChar (innerSL ℝ).continuous₂
      ((hb₁ i j).continuous.integrable_of_hasCompactSupport (μ := volume) (hbc i j))).measurable
    exact measurable_const.ite (measurableSet_singleton (0 : Space)) hc
  have ha (i j : Fin 3) : Integrable (graphMetricEntryShift b i j) ν :=
    hAi.mono' (haM i j).aestronglyMeasurable (.of_forall fun z ↦ hA z i j)
  let : MeasurableSpace (Space →L[ℝ] ℂ) := borel _
  let : BorelSpace (Space →L[ℝ] ℂ) := ⟨rfl⟩
  let : MeasurableSpace (Space →L[ℝ] Space →L[ℝ] ℂ) := borel _
  let : BorelSpace (Space →L[ℝ] Space →L[ℝ] ℂ) := ⟨rfl⟩
  have hBm : Measurable B := by
    let : NormedAddCommGroup (Space →L[ℝ] Space →L[ℝ] ℂ) :=
      ContinuousLinearMap.toNormedAddCommGroup
    have hcont : Continuous graphMetricBilinearShift := by
      unfold graphMetricBilinearShift
      refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
      have heval : Continuous (fun A : Fin 3 → Fin 3 → ℂ ↦ A i j) :=
        (continuous_apply j).comp (continuous_apply i)
      exact ((StrongDual.smulRightL ℝ Space (Space →L[ℝ] ℂ))
        (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) j)).continuous.comp
        (((StrongDual.smulRightL ℝ Space ℂ) (PiLp.proj (𝕜 := ℝ) 2
          (fun _ : Fin 3 ↦ ℝ) i)).continuous.comp
            (heval.const_smul c))
    exact hcont.measurable.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ haM i j)
  have hB (z : Space) : ‖B z‖ ≤ m z := by
    refine (norm_graphMetricBilinearShift_le _).trans ?_
    have hsum : (∑ i, ∑ j, ‖graphMetricEntryShift b i j z‖) ≤ 9 * A z := by
      refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hA z i j).trans_eq ?_
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    exact (mul_le_mul_of_nonneg_left hsum (sq_nonneg _)).trans_eq (by dsimp [m]; ring)
  have hsymm (z u v : Space) : B z u v = B z v u := by
    simp only [B, graphMetricBilinearShift_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have hij : graphMetricEntryShift b i j z = graphMetricEntryShift b j i z := by
      simp only [graphMetricEntryShift, eq_comm (a := j), hs i j]
    rw [hij, mul_comm (u i)]
  have hCoeff (z : Space) (i j : Fin 3) :
      B z (e j) (e i) = c • graphMetricEntryShift b i j z := by
    simp [B, graphMetricBilinearShift_apply, e, EuclideanSpace.basisFun_apply,
      PiLp.single_apply, mul_ite, c]
  have hm' : Integrable (fun z ↦ m z * (1 + ‖z‖) ^ (2 : ℕ)) ν := by
    simpa only [m, mul_assoc] using hm.const_mul (c * 9)
  have hδ : Integrable (fun z ↦ ‖δ z‖) ν := integrable_graphMetricUnitAtom.norm
  have hdₐ : Measurable δ := measurable_const.indicator (measurableSet_singleton 0)
  have hM : Integrable (fun z ↦ (1 / 4 : ℝ) * (m z * ‖z‖ ^ 2)) ν := by
    refine (hm'.const_mul (1 / 4 : ℝ)).mono' (by fun_prop) (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (by dsimp [m]; positivity [hA₀ z])]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) 2)
      (by dsimp [m]; positivity [hA₀ z])) (by norm_num)
  have hBI (ξ : Space) : Integrable (fun z ↦ δ z + B z ξ ξ) ν := by
    apply integrable_graphMetricUnitAtom.add
    have hcont : Continuous (fun T : Space →L[ℝ] Space →L[ℝ] ℂ ↦ T ξ ξ) :=
      (continuous_id.clm_apply continuous_const).clm_apply continuous_const
    refine ((hAi.const_mul (c * 9)).mul_const (‖ξ‖ * ‖ξ‖)).mono'
      (hcont.measurable.comp hBm).aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    calc
      _ ≤ (m z * ‖ξ‖) * ‖ξ‖ :=
        ((B z ξ).le_opNorm ξ).trans (mul_le_mul_of_nonneg_right
          (((B z).le_opNorm ξ).trans (mul_le_mul_of_nonneg_right (hB z) (norm_nonneg _)))
          (norm_nonneg _))
      _ = _ := by dsimp only [m]; ring
  have hqI (ξ : Space) : Integrable (fun z ↦ q z ξ) graphMetricShiftMeasure :=
    (integrable_const (hq.C₀ * japaneseBracket ξ ^ (1 : ℝ))).mono'
      (hq.measurable.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (.of_forall fun z ↦ hq.norm_le z ξ)
  have hSymbol (ξ y : Space) : (∫ z, shiftPhase z y * q z ξ ∂graphMetricShiftMeasure) ^ 2 =
      ∫ z, shiftPhase z y * (δ z + B z ξ ξ) ∂ν := by
    change (∫ z, shiftPhase z y * (graphMetricRootShift b z ξ / (graphMetricShiftWeight z : ℂ))
      ∂graphMetricShiftMeasure) ^ 2 = _
    rw [integral_weighted_graphMetricRootShift_eq, integral_compact_graphMetricRoot_sq b hK hb hext hpos,
      integral_graphMetricSquareShift_eq b hK hb hext]
    have hph : Continuous (fun z : Space ↦ shiftPhase z y) := by
      unfold shiftPhase
      fun_prop
    have hInt {f : Space → ℂ} (hf : Integrable f ν) :
        Integrable (fun z ↦ shiftPhase z y * f z) ν := by
      refine hf.norm.mono' (hph.aestronglyMeasurable.mul hf.aestronglyMeasurable)
        (.of_forall fun z ↦ ?_)
      simp only [norm_mul, shiftPhase, Complex.norm_exp_ofReal_mul_I, one_mul, le_refl]
    simp_rw [mul_add]
    rw [integral_add (hInt integrable_graphMetricUnitAtom)
      (hInt ((hBI ξ).sub integrable_graphMetricUnitAtom |>.congr
        (.of_forall fun z ↦ add_sub_cancel_left _ _))), integral_graphMetricUnitAtom,
      integral_graphMetricBilinearShift_diagonal b ξ y hb hbc ha, Complex.ofReal_add,
      Complex.ofReal_one]
  obtain ⟨hK₁, hP⟩ := integrable_weyl_square_pairing_kernels hq
    integrable_graphMetricShiftMeasure_shift_square F
  have hL (atom : Bool) :
      Integrable (fun p : Space × Space ↦
        ((if atom = true then δ p.1 else 0) +
          B p.1 (p.2 - (1 / 2 : ℝ) • p.1) (p.2 - (1 / 2 : ℝ) • p.1)) *
        (F (p.2 - p.1) * conj (F p.2))) (ν.prod volume) := by
    let η (p : Space × Space) := p.2 - (1 / 2 : ℝ) • p.1
    have hη : Measurable η := by unfold η; fun_prop
    let g (p : Space × Space) := (if atom = true then δ p.1 else 0) + B p.1 (η p) (η p)
    have hcont : Continuous (fun p : (Space →L[ℝ] Space →L[ℝ] ℂ) × Space ↦ p.1 p.2 p.2) :=
      (continuous_fst.clm_apply continuous_snd).clm_apply continuous_snd
    have hg : Measurable g := (by split <;> fun_prop : Measurable
      (fun p : Space × Space ↦ if atom = true then δ p.1 else 0)).add
      (hcont.measurable.comp ((hBm.comp measurable_fst).prodMk hη))
    simp_rw [← mul_assoc]
    refine integrable_weyl_pairing_of_schwartz_seminorm
      (hg.mul (F.continuous.measurable.comp (measurable_snd.sub measurable_fst)))
      ((hδ.add hm').mul_const (SchwartzMap.seminorm ℝ 0 0 F)) F 2 ?_
    intro z x
    change ‖g (z, x) * F (x - z)‖ ≤ _
    rw [norm_mul]
    have hmid := one_add_norm_sub_half_le x z
    have hη' : ‖η (z, x)‖ ≤ (1 + ‖z‖) * (1 + ‖x‖) :=
      (le_add_of_nonneg_left zero_le_one).trans hmid
    have hnorm : ‖g (z, x)‖ ≤
        (‖δ z‖ + m z * (1 + ‖z‖) ^ (2 : ℕ)) * (1 + ‖x‖) ^ (2 : ℕ) := by
      have hδ' : ‖if atom = true then δ z else 0‖ ≤ ‖δ z‖ := by
        split <;> simp
      have hBB : ‖B z (η (z, x)) (η (z, x))‖ ≤ m z * ‖η (z, x)‖ ^ 2 := by
        rw [sq, ← mul_assoc]
        exact ((B z (η (z, x))).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (((B z).le_opNorm _).trans
            (mul_le_mul_of_nonneg_right (hB z) (norm_nonneg _))) (norm_nonneg _))
      have hδ'' : ‖δ z‖ ≤ ‖δ z‖ * (1 + ‖x‖) ^ (2 : ℕ) :=
        le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))
      have hh := hBB.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) hη' 2) (by dsimp [m]; positivity [hA₀ z]))
      rw [mul_pow, mul_assoc] at hh
      exact (norm_add_le _ _).trans ((add_le_add (hδ'.trans hδ'') hh).trans_eq (by ring))
    exact (mul_le_mul hnorm (F.norm_le_seminorm ℝ _) (norm_nonneg _)
      (by dsimp [m]; positivity [hA₀ z])).trans_eq (by rw [Pi.add_apply]; ring)
  have hh := norm_weyl_metric_square_sub_physical_energy_le hq map_neg_graphMetricShiftMeasure
    (conj_weighted_graphMetricRootShift_neg b) integrable_weylPairMoment_graphMetricShiftMeasure
    b₀ b₁ hb₁ hbc f ha hBm hsymm hCoeff (.of_forall hB) hM hqI hBI hSymbol hK₁ hP
    (by simpa only [ite_true] using hL true)
    (by simpa only [Bool.false_eq_true, ite_false, zero_add] using hL false)
  dsimp only at hh ⊢
  rw [weylFourierOp_weighted_graphMetricRootShift] at hh
  have hbb (i j : Fin 3) (y : Space) : b₀ i j + b₁ i j y = (b i j y : ℂ) := by
    dsimp only [b₀, b₁]
    rw [Complex.ofReal_sub]
    ring
  simpa only [hbb] using hh

/-- A common integrable envelope for the absolute second shift moments
of the graph metric coefficients. The estimate is uniform in time. -/
theorem exists_graph_adjoint_metric_entry_shift_envelope
    {t₀ r R : ℝ} (hr : 0 < r) (hrR : r < R) {ψ : ST → ℝ}
    {N : WithTop ℕ} (hN : 8 ≤ N) (hψ : GraphFixedJets t₀ R (fun _ ↦ 1) N 4 ψ)
    {w d : ℝ} (hw : 0 < w) (hd : 0 < d)
    (hwlo : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, w ≤ phaseGraphSlope 1 ψ z)
    (hdlo : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, d ≤ physicalGraphRadicand ψ z) :
    ∃ A : Space → ℝ,
      Integrable (fun z ↦ A z * (1 + ‖z‖) ^ (2 : ℕ)) (volume + Measure.dirac 0) ∧
      ∀ a > t₀, ∀ z i j, ‖graphMetricEntryShift
        (fun i j x ↦ graphAdjointExtendedMatrix t₀ hr hrR ψ i j (a, x)) i j z‖ ≤ A z := by
  obtain ⟨B, hB, hs, hj, hext⟩ := exists_graph_adjoint_matrix_slice_jets hr hrR hψ
    hw hd hwlo hdlo 8 hN
  let K := tsupport (graphSourceCutoff hr hrR)
  have hK : IsCompact K := (graph_source_cutoff_spec hr hrR).2.1
  let A₀ := max 1 (compactFourierDecayConstant 4 K * (B + 1))
  let A (z : Space) := A₀ * japaneseBracket z ^ (-8 : ℤ)
  have hA₀ : 0 ≤ A₀ := zero_le_one.trans (le_max_left _ _)
  have hA (z : Space) : 0 ≤ A z :=
    mul_nonneg hA₀ (zpow_nonneg (japaneseBracket_pos _).le _)
  have hAm : Continuous A := continuous_const.mul
    (lipschitzWith_japaneseBracket.continuous.zpow₀ (-8)
      (fun z ↦ Or.inl (japaneseBracket_pos z).ne'))
  refine ⟨A, Integrable.add_measure ?_ (integrable_dirac eNorm_lt_top), ?_⟩
  · refine (integrable_japaneseBracket_neg_four.const_mul (4 * A₀)).mono'
      ((hAm.mul ((continuous_const.add continuous_norm).pow 2)).aestronglyMeasurable)
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hA z) (sq_nonneg _))]
    have hbr : 1 + ‖z‖ ≤ 2 * japaneseBracket z := by
      rw [two_mul]
      exact add_le_add (one_le_japaneseBracket z) (norm_le_japaneseBracket z)
    calc
      _ ≤ A z * (2 * japaneseBracket z) ^ (2 : ℕ) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbr _) (hA z)
      _ = (4 * A₀) * japaneseBracket z ^ (-6 : ℤ) := by
        have hp := (japaneseBracket_pos z).ne'
        dsimp only [A]
        rw [mul_pow, ← zpow_natCast (japaneseBracket z) 2]
        calc
          _ = (4 * A₀) * (japaneseBracket z ^ (-8 : ℤ) * japaneseBracket z ^ (2 : ℤ)) := by
            norm_num
            ring
          _ = _ := by rw [← zpow_add₀ hp]; rfl
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (zpow_le_zpow_right₀ (one_le_japaneseBracket z) (by norm_num)) (by positivity)
  · intro a ha z i j
    let b (i j : Fin 3) (x : Space) := graphAdjointExtendedMatrix t₀ hr hrR ψ i j (a, x)
    let δ : ℝ := if i = j then 1 else 0
    have hδ : ‖δ‖ ≤ 1 := by dsimp [δ]; split <;> simp
    let g (x : Space) : ℂ := ↑(b i j x - δ)
    have hg : ContDiff ℝ 8 g := Complex.ofRealCLM.contDiff.comp
      (((hs a ha i j).of_le (by simp : (8 : ℕ∞ω) ≤ (∞ : ℕ∞ω))).sub contDiff_const)
    have hgK : tsupport g ⊆ K := by
      apply closure_minimal _ hK.isClosed
      intro x hx
      by_contra hn
      have he : b i j x = δ := hext a i j x hn
      exact hx (by change (↑(b i j x - δ) : ℂ) = 0; rw [he, sub_self, Complex.ofReal_zero])
    have hjet (l : ℕ) (hl : l ≤ 8) (x : Space) : ‖iteratedFDeriv ℝ l g x‖ ≤ B + 1 := by
      change ‖iteratedFDeriv ℝ l (Complex.ofRealLI ∘ fun x ↦ b i j x - δ) x‖ ≤ _
      rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left
        (((hs a ha i j).sub (contDiff_const (c := δ))).contDiffAt) (by simp)]
      cases l with
      | zero =>
        rw [norm_iteratedFDeriv_zero]
        have hx := hj a ha i j 0 (by decide) x
        rw [norm_iteratedFDeriv_zero] at hx
        exact (norm_sub_le _ _).trans (add_le_add hx hδ)
      | succ l =>
        rw [iteratedFDeriv_sub_const_apply (Nat.succ_le_succ (Nat.zero_le l))]
        exact (hj a ha i j _ hl x).trans (le_add_of_nonneg_right zero_le_one)
    change ‖graphMetricEntryShift b i j z‖ ≤ A z
    by_cases hz : z = 0
    · subst z
      change ‖(if (0 : Space) = 0 then (δ : ℂ) else 𝓕 g 0)‖ ≤ A 0
      simpa only [ite_true, Complex.norm_real, A, japaneseBracket, norm_zero,
        zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, Real.sqrt_one, one_zpow, mul_one]
        using hδ.trans (le_max_left 1 (compactFourierDecayConstant 4 K * (B + 1)))
    · have hd := norm_fourier_le_compact_derivative_bound (n := 4) hK hg hgK hjet z
      change ‖(if z = 0 then (δ : ℂ) else 𝓕 g z)‖ ≤ A z
      rw [ite_eq_right hz]
      exact hd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (zpow_nonneg (japaneseBracket_pos _).le _))

private theorem lpNorm_fourier_schwartz_graphMetric (f : SchwartzMap Space ℂ) :
    lpNorm (𝓕 f : SchwartzMap Space ℂ) 2 volume = lpNorm f 2 volume := by
  have h (u : SchwartzMap Space ℂ) :
      lpNorm u 2 volume ^ 2 = ∫ x, ‖u x‖ ^ 2 := by
    rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) ENNReal.ofNat_ne_top
      u.continuous.aestronglyMeasurable]
    norm_num [← Real.sqrt_eq_rpow]
    exact Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
  apply (sq_eq_sq₀ lpNorm_nonneg lpNorm_nonneg).mp
  rw [h, h, SchwartzMap.integral_norm_sq_fourier]

/-- The square of the Weyl action of the actual extended graph metric root
differs from the physical gradient form plus mass by an order-zero
quadratic error, uniformly over active times and spatial Schwartz tests. -/
theorem exists_norm_graph_adjoint_metric_weyl_square_sub_physical_energy_le
    {t₀ r R : ℝ} (hr : 0 < r) (hrR : r < R) {ψ : ST → ℝ}
    {N : WithTop ℕ} (hN : 30 ≤ N) (hψ : GraphFixedJets t₀ R (fun _ ↦ 1) N 4 ψ)
    {G w d : ℝ} (hG : 0 ≤ G) (hw : 0 < w) (hd : 0 < d)
    (hwlo : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, w ≤ phaseGraphSlope 1 ψ z)
    (hdlo : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, d ≤ physicalGraphRadicand ψ z)
    (hg : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R,
      ‖gradient (fun x ↦ ψ (z.1, x)) z.2‖ ≤ G) :
    ∃ C ≥ (0 : ℝ), ∀ a > t₀, ∀ f : SchwartzMap Space ℂ,
      let e := EuclideanSpace.basisFun (Fin 3) ℝ
      let b (i j : Fin 3) (y : Space) := graphAdjointExtendedMatrix t₀ hr hrR ψ i j (a, y)
      let W := weylFourierOp (volume + Measure.dirac 0) (graphMetricRootShift b)
        (𝓕 f : SchwartzMap Space ℂ)
      ‖(lpNorm W 2 volume ^ 2 : ℝ) -
        ((lpNorm f 2 volume ^ 2 : ℝ) + ∫ y, ∑ i, ∑ j,
          (b i j y : ℂ) * fderiv ℝ f y (e i) * conj (fderiv ℝ f y (e j)))‖ ≤
        C * lpNorm f 2 volume ^ 2 := by
  have hN₈ : (8 : WithTop ℕ) ≤ N := (by decide : (8 : WithTop ℕ) ≤ 30).trans hN
  obtain ⟨κ, hκ, hell⟩ := graph_adjoint_extended_matrix_uniform_elliptic hr hrR hG hw hd
    hψ.1.1.1.1.1 hwlo hdlo hg
  obtain ⟨_, _, hs, _, hext⟩ := exists_graph_adjoint_matrix_slice_jets hr hrR hψ
    hw hd hwlo hdlo 8 hN₈
  obtain ⟨D, _, hD⟩ := exists_graph_adjoint_metric_root_shift_amplitude_bounds
    hr hrR hN hψ hG hw hd hwlo hdlo hg
  obtain ⟨A, hAi, hA⟩ := exists_graph_adjoint_metric_entry_shift_envelope
    hr hrR hN₈ hψ hw hd hwlo hdlo
  let C := (((D * D + D * D) / 8 + D * D / 4) *
    (∫ z, weylPairMoment 0 0 z ∂graphMetricShiftMeasure) ^ 2) +
    (∫ z : Space, (1 / 4 : ℝ) * (((2 * Real.pi) ^ 2 * 9 * A z) * ‖z‖ ^ 2)
      ∂(volume + Measure.dirac 0))
  refine ⟨max 0 C, le_max_left _ _, ?_⟩
  intro a ha f e b W
  obtain ⟨hq, h₀, h₁, h₂⟩ := hD a ha
  have hpos (y ξ : Space) : 0 < 1 + graphMetricQuadratic b y ξ :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sq_nonneg _)
      ((mul_nonneg hκ.le (sq_nonneg _)).trans (hell a ha y ξ)))
  have h := norm_graphMetric_weyl_square_sub_physical_energy_le b
    (graph_source_cutoff_spec hr hrR).2.1 (fun i j ↦ (hs a ha i j).of_le (by simp))
    (hext a) (fun i j y ↦ graph_adjoint_extended_matrix_symm hr hrR ψ i j (a, y))
    hpos hq (hA a ha) hAi f
  dsimp only at h
  rw [h₀, h₁, h₂, lpNorm_fourier_schwartz_graphMetric f] at h
  exact h.trans (mul_le_mul_of_nonneg_right (le_max_right 0 C) (sq_nonneg _))

/-- Joint measurability of the root shift amplitude follows from joint
measurability of the metric entries, including across the zero shift. -/
theorem measurable_graphMetricRootShift_family
    (b : ℝ → Fin 3 → Fin 3 → Space → ℝ)
    (hb : ∀ i j, Measurable (fun p : ST ↦ b p.1 i j p.2)) :
    Measurable (fun p : ℝ × Space × Space ↦ graphMetricRootShift (b p.1) p.2.1 p.2.2) := by
  let g (p : ℝ × Space × Space) : ℂ :=
    ↑(graphMetricRoot (b p.1) p.2.1 p.2.2 - graphMetricExteriorRoot p.2.2)
  have he : Measurable (fun ξ : Space ↦ graphMetricExteriorRoot ξ) := by
    apply Continuous.measurable
    unfold graphMetricExteriorRoot
    have hcoord (i : Fin 3) : Continuous (fun x : Space ↦ x i) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).continuous
    fun_prop
  have hQ : Measurable (fun p : ℝ × Space × Space ↦ graphMetricQuadratic (b p.1) p.2.1 p.2.2) := by
    unfold graphMetricQuadratic
    apply measurable_const.mul
    refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
    have hcoord (i : Fin 3) : Measurable (fun x : Space ↦ x i) :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).continuous.measurable
    exact ((hb i j).comp (measurable_fst.prodMk measurable_snd.fst)).mul
      ((hcoord i |>.comp measurable_snd.snd).mul (hcoord j |>.comp measurable_snd.snd))
  have hg : Measurable g :=
    Complex.continuous_ofReal.measurable.comp
      ((Real.continuous_sqrt.measurable.comp (measurable_const.add hQ)).sub
        (he.comp measurable_snd.snd))
  have hFourier : Measurable (fun p : ℝ × Space × Space ↦
      𝓕 (fun y ↦ g (p.1, y, p.2.2)) p.2.1) := by
    simp_rw [Real.fourier_eq']
    have hphase : Continuous (fun p : Space × Space ↦
        Complex.exp (↑(-2 * Real.pi * ⟪p.1, p.2⟫) * Complex.I)) := by fun_prop
    have hm := (hphase.measurable.comp (measurable_snd.prodMk measurable_fst.snd.fst)).smul
      (hg.comp (measurable_fst.fst.prodMk (measurable_snd.prodMk measurable_fst.snd.snd)))
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  exact (Complex.continuous_ofReal.measurable.comp (he.comp measurable_snd.snd)).ite
    (measurable_snd.fst (measurableSet_singleton 0)) hFourier

/-- Every entry of the extended graph metric is jointly measurable. -/
theorem measurable_graph_adjoint_extended_matrix
    {t₀ r R : ℝ} (hr : 0 < r) (hrR : r < R) {ψ : ST → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (Ioi t₀ ×ˢ ball (0 : Space) R))
    (hw : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, 0 < phaseGraphSlope 1 ψ z)
    (hd : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, 0 < physicalGraphRadicand ψ z)
    (i j : Fin 3) : Measurable (graphAdjointExtendedMatrix t₀ hr hrR ψ i j) := by
  let f := graphAdjointExtendedMatrix t₀ hr hrR ψ i j
  let e : ST → ℝ := fun _ ↦ if i = j then 1 else 0
  let U : Set ST := Ioi t₀ ×ˢ univ
  have hU : IsOpen U := isOpen_Ioi.prod isOpen_univ
  have hf : ContDiffOn ℝ ∞ f U :=
    (contDiffOn_graph_adjoint_extended_metric hr hrR hψ hw hd).2 i j
  have he : U.piecewise f e = f := by
    funext z
    by_cases h : t₀ < z.1
    · exact piecewise_eq_of_mem _ _ _ ⟨h, mem_univ _⟩
    · have hu : z ∉ U := fun hz ↦ h hz.1
      rw [piecewise_eq_of_notMem _ _ _ hu]
      simp only [e, f, graphAdjointExtendedMatrix, graphAdjointExtend,
        graphSourceExtend, ite_eq_right h, add_zero]
  change Measurable f
  rw [← he]
  exact hf.continuousOn.measurable_piecewise continuousOn_const hU.measurableSet


/-- The physical metric and the compact Fourier realization are jointly
measurable in time and the two spatial frequency variables. -/
theorem measurable_graph_adjoint_metric_root_shift
    {t₀ r R : ℝ} (hr : 0 < r) (hrR : r < R) {ψ : ST → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (Ioi t₀ ×ˢ ball (0 : Space) R))
    (hw : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, 0 < phaseGraphSlope 1 ψ z)
    (hd : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, 0 < physicalGraphRadicand ψ z) :
    Measurable (fun p : ℝ × Space × Space ↦ graphMetricRootShift
      (fun i j x ↦ graphAdjointExtendedMatrix t₀ hr hrR ψ i j (p.1, x)) p.2.1 p.2.2) := by
  exact measurable_graphMetricRootShift_family
    (fun a i j y ↦ graphAdjointExtendedMatrix t₀ hr hrR ψ i j (a, y))
    (measurable_graph_adjoint_extended_matrix hr hrR hψ hw hd)

/-- The time-dependent displacement obtained from spatial Weyl quantization
of the graph metric root, expressed in spatial Fourier variables. -/
@[expose] noncomputable def graphMetricDisplacement
    (b : ℝ → Fin 3 → Fin 3 → Space → ℝ) (w : ST → ℂ) (p : ST) : ℂ :=
  weylFourierOp (volume + Measure.dirac 0) (graphMetricRootShift (b p.1))
    (𝓕 (fun y ↦ w (p.1, y))) p.2

/-- The physical metric form on the spatial derivative of a spacetime test. -/
@[expose] noncomputable def graphMetricGradientDensity
    (b : ℝ → Fin 3 → Fin 3 → Space → ℝ) (w : ST → ℂ) (p : ST) : ℂ :=
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  ∑ i, ∑ j, (b p.1 i j p.2 : ℂ) * fderiv ℝ w p (0, e i) *
    conj (fderiv ℝ w p (0, e j))

private theorem measurable_graphMetricDisplacement
    (b : ℝ → Fin 3 → Fin 3 → Space → ℝ)
    (hb : ∀ i j, Measurable (fun p : ST ↦ b p.1 i j p.2))
    {w : ST → ℂ} (hw : Measurable w) :
    Measurable (graphMetricDisplacement b w) := by
  have hF : Measurable (fun p : ST ↦ 𝓕 (fun y ↦ w (p.1, y)) p.2) := by
    simp_rw [Real.fourier_eq']
    have hphase : Continuous (fun p : Space × Space ↦
        Complex.exp (↑(-2 * Real.pi * ⟪p.1, p.2⟫) * Complex.I)) := by fun_prop
    have hm := (hphase.measurable.comp (measurable_snd.prodMk measurable_fst.snd)).smul
      (hw.comp (measurable_fst.fst.prodMk measurable_snd))
    exact hm.stronglyMeasurable.integral_prod_right'.measurable
  have hq := measurable_graphMetricRootShift_family b hb
  unfold graphMetricDisplacement weylFourierOp
  have harg : Measurable (fun p : ST × Space ↦
      (p.1.1, p.2, p.1.2 - (1 / 2 : ℝ) • p.2)) := by fun_prop
  have hv : Measurable (fun p : ST × Space ↦ (p.1.1, p.1.2 - p.2)) := by fun_prop
  exact ((hq.comp harg).mul (hF.comp hv)).stronglyMeasurable.integral_prod_right'.measurable

private theorem hasCompactSupport_graphMetric_test_slice
    {w : ST → ℂ} (hc : HasCompactSupport w) (a : ℝ) :
    HasCompactSupport (fun y ↦ w (a, y)) := by
  have hK := hc.image (f := Prod.snd) continuous_snd
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hK.isClosed
  intro y hy
  exact ⟨(a, y), subset_tsupport w hy, rfl⟩

private theorem lpNorm_two_sq_graphMetric {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {f : X → ℂ} (hf : AEStronglyMeasurable f μ) :
    lpNorm f 2 μ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) ENNReal.ofNat_ne_top hf]
  norm_num [← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)

private theorem isFiniteMeasureOnCompacts_graphMetric_prod
    (μ : Measure ℝ) [SFinite μ] [IsFiniteMeasureOnCompacts μ] :
    IsFiniteMeasureOnCompacts (μ.prod (volume : Measure Space)) := by
  constructor
  intro K hK
  let A := Prod.fst '' K
  let B := Prod.snd '' K
  have hA : IsCompact A := hK.image continuous_fst
  have hB : IsCompact B := hK.image continuous_snd
  have hsub : K ⊆ A ×ˢ B := fun p hp ↦ ⟨⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩
  refine (measure_mono hsub).trans_lt ?_
  rw [Measure.prod_prod]
  exact ENNReal.mul_lt_top hA.measure_lt_top hB.measure_lt_top

private theorem hasCompactSupport_sq_norm_graphMetric
    {X : Type*} [TopologicalSpace X] {u : X → ℂ} (hc : HasCompactSupport u) :
    HasCompactSupport (fun p ↦ ‖u p‖ ^ 2) := by
  simp_rw [pow_two]
  change HasCompactSupport ((fun p ↦ ‖u p‖) * (fun p ↦ ‖u p‖))
  exact hc.norm.mul_right

private theorem integrable_graphMetricGradientDensity
    {μ : Measure ℝ} [SFinite μ] [IsFiniteMeasureOnCompacts μ]
    (b : ℝ → Fin 3 → Fin 3 → Space → ℝ)
    (hb : ∀ i j, Measurable (fun p : ST ↦ b p.1 i j p.2))
    {B : ℝ}
    (hB : ∀ᵐ a ∂μ, ∀ y i j, ‖b a i j y‖ ≤ B)
    {w : ST → ℂ} (hw : ContDiff ℝ ∞ w) (hc : HasCompactSupport w) :
    Integrable (graphMetricGradientDensity b w) (μ.prod volume) := by
  let := isFiniteMeasureOnCompacts_graphMetric_prod μ
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let dw (i : Fin 3) (p : ST) := fderiv ℝ w p (0, e i)
  have hd (i : Fin 3) : Continuous (dw i) :=
    (hw.continuous_fderiv (by simp)).clm_apply continuous_const
  have hdc (i : Fin 3) : HasCompactSupport (dw i) := by
    apply hc.of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_closure
    intro p hp
    exact support_fderiv_subset ℝ (fun h ↦ hp (by simp [dw, h]))
  have hi (i j : Fin 3) :
      Integrable (fun p : ST ↦ (b p.1 i j p.2 : ℂ) * dw i p * conj (dw j p))
        (μ.prod volume) := by
    have hprod : Integrable (fun p ↦ dw i p * conj (dw j p)) (μ.prod (volume : Measure Space)) :=
      ((hd i).mul (Complex.continuous_conj.comp (hd j))).integrable_of_hasCompactSupport
        ((hdc i).mul_right)
    refine (hprod.norm.const_mul B).mono' ?_ ?_
    · exact (((Complex.continuous_ofReal.measurable.comp (hb i j)).mul (hd i).measurable).mul
        (Complex.continuous_conj.measurable.comp (hd j).measurable)).aestronglyMeasurable
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae hB] with p hp
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using hp p.2 i j)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hi i j

/-- Integrating the uniform spatial comparison bounds the full time integral
of the discrepancy by the squared spacetime mass of the compact test. -/
theorem exists_norm_graph_adjoint_displacement_energy_sub_physical_energy_le
    {t₀ r R : ℝ} (hr : 0 < r) (hrR : r < R) {ψ : ST → ℝ}
    {N : WithTop ℕ} (hN : 30 ≤ N) (hψ : GraphFixedJets t₀ R (fun _ ↦ 1) N 4 ψ)
    {G w d : ℝ} (hG : 0 ≤ G) (hw : 0 < w) (hd : 0 < d)
    (hwlo : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, w ≤ phaseGraphSlope 1 ψ z)
    (hdlo : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, d ≤ physicalGraphRadicand ψ z)
    (hg : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R,
      ‖gradient (fun x ↦ ψ (z.1, x)) z.2‖ ≤ G) :
    ∃ C ≥ (0 : ℝ), ∀ {u : ST → ℂ}, ContDiff ℝ ∞ u → HasCompactSupport u →
      let μ := (volume : Measure ℝ).restrict (Ioi t₀)
      let b (a : ℝ) (i j : Fin 3) (y : Space) := graphAdjointExtendedMatrix t₀ hr hrR ψ i j (a, y)
      ‖(↑(∫ a, lpNorm (fun ξ ↦ graphMetricDisplacement b u (a, ξ)) 2 volume ^ 2 ∂μ) : ℂ) -
        ((lpNorm u 2 (μ.prod volume) ^ 2 : ℝ) +
          ∫ p, graphMetricGradientDensity b u p ∂(μ.prod volume))‖ ≤
        C * lpNorm u 2 (μ.prod volume) ^ 2 := by
  obtain ⟨C, hC, hslice⟩ := exists_norm_graph_adjoint_metric_weyl_square_sub_physical_energy_le
    hr hrR hN hψ hG hw hd hwlo hdlo hg
  obtain ⟨B, hB, _, hBjet, _⟩ := exists_graph_adjoint_matrix_slice_jets hr hrR hψ
    hw hd hwlo hdlo 0 (by simp)
  refine ⟨C, hC, ?_⟩
  intro u hu huc μ b
  let := isFiniteMeasureOnCompacts_graphMetric_prod μ
  have ha : ∀ᵐ a ∂μ, t₀ < a := ae_restrict_mem measurableSet_Ioi
  have hb (i j : Fin 3) : Measurable (fun p : ST ↦ b p.1 i j p.2) :=
    measurable_graph_adjoint_extended_matrix hr hrR hψ.1.1.1.1.1
      (fun z hz ↦ hw.trans_le (hwlo z hz)) (fun z hz ↦ hd.trans_le (hdlo z hz)) i j
  have hB₀ : ∀ᵐ a ∂μ, ∀ y i j, ‖b a i j y‖ ≤ B := ha.mono fun a ha y i j ↦ by
    simpa only [norm_iteratedFDeriv_zero] using hBjet a ha i j 0 le_rfl y
  let D (a : ℝ) := lpNorm (fun ξ ↦ graphMetricDisplacement b u (a, ξ)) 2 volume ^ 2
  let M (a : ℝ) := ∫ y, ‖u (a, y)‖ ^ 2
  let E (a : ℝ) := (M a : ℂ) + ∫ y, graphMetricGradientDensity b u (a, y)
  have hDmeas : Measurable D :=
    (measurable_lpNorm_slice (f := fun a ξ ↦ graphMetricDisplacement b u (a, ξ))
      (measurable_graphMetricDisplacement b hb hu.continuous.measurable) 2).pow_const 2
  have hmass : Integrable (fun p : ST ↦ ‖u p‖ ^ 2) (μ.prod volume) :=
    (hu.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (hasCompactSupport_sq_norm_graphMetric huc)
  have hM : Integrable M μ := hmass.integral_prod_left
  have hgrad := integrable_graphMetricGradientDensity b hb hB₀ hu huc
  have hE : Integrable E μ := hM.ofReal.add hgrad.integral_prod_left
  have hbound : ∀ᵐ a ∂μ, ‖(D a : ℂ) - E a‖ ≤ C * M a := by
    filter_upwards [ha] with a ha
    let f := (hasCompactSupport_graphMetric_test_slice huc a).toSchwartzMap
      (hu.comp (contDiff_const.prodMk contDiff_id))
    have hf (y : Space) : f y = u (a, y) := rfl
    have hgrad (y : Space) (v : Space) :
        fderiv ℝ f y v = fderiv ℝ u (a, y) (0, v) := by
      let L := ContinuousLinearMap.inr ℝ ℝ Space
      have hL : HasFDerivAt (fun y : Space ↦ (a, y)) L y :=
        (hasFDerivAt_const a y).prodMk (hasFDerivAt_id y)
      exact congrArg (fun T : Space →L[ℝ] ℂ ↦ T v)
        (((hu.differentiable (by simp) (a, y)).hasFDerivAt.comp y hL).fderiv)
    have h := hslice a ha f
    have hM₀ : lpNorm f 2 volume ^ 2 = M a := by
      rw [lpNorm_two_sq_graphMetric f.continuous.aestronglyMeasurable]
      rfl
    dsimp only at h
    rw [hM₀] at h
    simp only [hgrad] at h
    exact h
  have hDint : Integrable D μ := by
    refine ((hM.const_mul C).add hE.norm).mono' hDmeas.aestronglyMeasurable ?_
    filter_upwards [hbound] with a ha
    change ‖D a‖ ≤ C * M a + ‖E a‖
    rw [← Complex.norm_real, ← sub_add_cancel (↑(D a) : ℂ) (E a)]
    exact (norm_add_le _ _).trans (add_le_add ha le_rfl)
  have h := norm_integral_sub_le_of_slice_mass hDint.ofReal hE hM hbound
  have hm : (∫ a, M a ∂μ) = lpNorm u 2 (μ.prod volume) ^ 2 := by
    rw [lpNorm_two_sq_graphMetric hu.continuous.aestronglyMeasurable, integral_prod _ hmass]
  have hDc : (∫ a, (D a : ℂ) ∂μ) = ↑(∫ a, D a ∂μ) :=
    integral_complex_ofReal (μ := μ) (f := D)
  have hMc : (∫ a, (M a : ℂ) ∂μ) = ↑(∫ a, M a ∂μ) :=
    integral_complex_ofReal (μ := μ) (f := M)
  have hEc : (∫ a, E a ∂μ) =
      (∫ a, (M a : ℂ) ∂μ) + ∫ p, graphMetricGradientDensity b u p ∂(μ.prod volume) := by
    change (∫ a, (M a : ℂ) + (∫ y : Space, graphMetricGradientDensity b u (a, y)) ∂μ) = _
    calc
      _ = (∫ a, (M a : ℂ) ∂μ) +
          ∫ a, (∫ y : Space, graphMetricGradientDensity b u (a, y)) ∂μ :=
        integral_add (hM.ofReal : Integrable (fun a ↦ (M a : ℂ)) μ) hgrad.integral_prod_left
      _ = _ := congrArg (fun z : ℂ ↦ (∫ a, (M a : ℂ) ∂μ) + z) (integral_prod _ hgrad).symm
  change ‖(↑(∫ a, D a ∂μ) : ℂ) - ((lpNorm u 2 (μ.prod volume) ^ 2 : ℝ) +
    ∫ p, graphMetricGradientDensity b u p ∂(μ.prod volume))‖ ≤ C * lpNorm u 2 (μ.prod volume) ^ 2
  rw [← hDc, ← hm, ← hMc, ← hEc]
  exact h

/-- Physical expression for the full spatial bracket energy of a compact
spacetime test, using the orthonormal spatial basis. -/
@[expose] noncomputable def graphMetricBracketEnergy (μ : Measure ℝ) (u : ST → ℂ) : ℝ :=
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  lpNorm u 2 (μ.prod volume) ^ 2 +
    ∫ p : ST, ∑ i, ‖fderiv ℝ u p (0, e i)‖ ^ 2 ∂(μ.prod volume)

/-- In the spatial Fourier coordinates used for the Weyl action, the full
bracket energy is exactly the physical mass plus the squared gradient norm. -/
theorem integral_spatial_bracket_sq_eq_physical (f : SchwartzMap Space ℂ) :
    let e := EuclideanSpace.basisFun (Fin 3) ℝ
    let F : SchwartzMap Space ℂ := 𝓕 f
    (∫ ξ, (1 + (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) * ‖F ξ‖ ^ 2) =
      lpNorm f 2 volume ^ 2 + ∫ y, ∑ i, ‖fderiv ℝ f y (e i)‖ ^ 2 := by
  intro e F
  have hderiv (i : Fin 3) (ξ : Space) :
      ‖(𝓕 (∂_{e i} f) : SchwartzMap Space ℂ) ξ‖ ^ 2 =
        ((2 * Real.pi) ^ 2 * ⟪ξ, e i⟫ ^ 2) * ‖F ξ‖ ^ 2 := by
    have ht : (fun x : Space ↦ inner ℝ x (e i)).HasTemperateGrowth :=
      ((innerSL ℝ).flip (e i)).hasTemperateGrowth
    have hFourier : (𝓕 (∂_{e i} f) : SchwartzMap Space ℂ) ξ =
        ((2 * Real.pi : ℝ) * ⟪ξ, e i⟫ : ℝ) * Complex.I * F ξ := by
      rw [SchwartzMap.fourier_lineDerivOp_eq]
      simp only [smul_apply, SchwartzMap.smulLeftCLM_apply ht, Complex.real_smul, smul_eq_mul]
      dsimp only [F]
      push_cast
      ring
    rw [hFourier]
    simp only [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      mul_pow, sq_abs]
  have hInt (g : SchwartzMap Space ℂ) : Integrable (fun ξ ↦ ‖g ξ‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm g.continuous.aestronglyMeasurable).1
      (g.memLp 2 (by norm_num) volume)
  have he (ξ : Space) : (1 + (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) * ‖F ξ‖ ^ 2 =
      ‖F ξ‖ ^ 2 + ∑ i, ‖(𝓕 (∂_{e i} f) : SchwartzMap Space ℂ) ξ‖ ^ 2 := by
    simp_rw [hderiv]
    have hsum : (∑ i, ((2 * Real.pi) ^ 2 * ⟪ξ, e i⟫ ^ 2) * ‖F ξ‖ ^ 2) =
        (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 * ‖F ξ‖ ^ 2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, e.sum_sq_inner_left]
    rw [hsum]
    ring
  simp_rw [he]
  rw [integral_add (hInt F) (integrable_finsetSum _ (fun i _ ↦ hInt (𝓕 (∂_{e i} f)))),
    integral_finsetSum _ (fun i _ ↦ hInt (𝓕 (∂_{e i} f))), ← lpNorm_two_sq_graphMetric
      F.continuous.aestronglyMeasurable, lpNorm_fourier_schwartz_graphMetric f]
  simp_rw [SchwartzMap.integral_norm_sq_fourier, SchwartzMap.lineDerivOp_apply_eq_fderiv]
  congr 1
  rw [integral_finsetSum _]
  · intro i _
    exact hInt (∂_{e i} f)

private theorem integrable_spatial_grad_sq_graphMetric
    {μ : Measure ℝ} [SFinite μ] [IsFiniteMeasureOnCompacts μ]
    {u : ST → ℂ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    Integrable (fun p : ST ↦ ∑ i, ‖fderiv ℝ u p (0, EuclideanSpace.basisFun (Fin 3) ℝ i)‖ ^ 2)
      (μ.prod volume) := by
  let := isFiniteMeasureOnCompacts_graphMetric_prod μ
  apply integrable_finsetSum
  intro i _
  let d (p : ST) := fderiv ℝ u p (0, EuclideanSpace.basisFun (Fin 3) ℝ i)
  have hdc : HasCompactSupport d := by
    apply hc.of_isClosed_subset isClosed_closure
    apply closure_minimal _ isClosed_closure
    intro p hp
    exact support_fderiv_subset ℝ (fun h ↦ hp (by simp [d, h]))
  have hd : Continuous d := (hu.continuous_fderiv (by simp)).clm_apply continuous_const
  exact (hd.norm.pow 2).integrable_of_hasCompactSupport (hasCompactSupport_sq_norm_graphMetric hdc)

/-- The physical expression for bracket normalization coincides with the
time integral of the full weighted spatial Fourier energy. -/
theorem graphMetricBracketEnergy_eq_integral_fourier
    (μ : Measure ℝ) [SFinite μ] [IsFiniteMeasureOnCompacts μ]
    {u : ST → ℂ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    graphMetricBracketEnergy μ u =
      ∫ a, ∫ ξ : Space, (1 + (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) *
        ‖𝓕 (fun y ↦ u (a, y)) ξ‖ ^ 2 ∂(volume : Measure Space) ∂μ := by
  let := isFiniteMeasureOnCompacts_graphMetric_prod μ
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  let M (a : ℝ) := ∫ y, ‖u (a, y)‖ ^ 2
  let E (p : ST) := ∑ i, ‖fderiv ℝ u p (0, e i)‖ ^ 2
  have hM : Integrable (fun p : ST ↦ ‖u p‖ ^ 2) (μ.prod volume) :=
    (hu.continuous.norm.pow 2).integrable_of_hasCompactSupport (hasCompactSupport_sq_norm_graphMetric hc)
  have hE : Integrable E (μ.prod volume) := integrable_spatial_grad_sq_graphMetric hu hc
  change lpNorm u 2 (μ.prod volume) ^ 2 + (∫ p, E p ∂(μ.prod volume)) = _
  rw [lpNorm_two_sq_graphMetric hu.continuous.aestronglyMeasurable, integral_prod _ hM,
    integral_prod _ hE, ← integral_add hM.integral_prod_left hE.integral_prod_left]
  apply integral_congr_ae
  exact .of_forall fun a ↦ by
    let f := (hasCompactSupport_graphMetric_test_slice hc a).toSchwartzMap
      (hu.comp (contDiff_const.prodMk contDiff_id))
    have hgrad (y : Space) (v : Space) :
        fderiv ℝ f y v = fderiv ℝ u (a, y) (0, v) := by
      let L := ContinuousLinearMap.inr ℝ ℝ Space
      have hL : HasFDerivAt (fun y : Space ↦ (a, y)) L y :=
        (hasFDerivAt_const a y).prodMk (hasFDerivAt_id y)
      exact congrArg (fun T : Space →L[ℝ] ℂ ↦ T v)
        (((hu.differentiable (by simp) (a, y)).hasFDerivAt.comp y hL).fderiv)
    have h := (integral_spatial_bracket_sq_eq_physical f).symm
    rw [lpNorm_two_sq_graphMetric f.continuous.aestronglyMeasurable] at h
    have hf : (f : Space → ℂ) = fun y ↦ u (a, y) := rfl
    simp only [hgrad] at h
    simpa only [SchwartzMap.fourier_coe, hf, E, e] using h

/-- Ellipticity bounds the real physical energy below by a fixed multiple
of the full bracket energy on compact adjoint tests. -/
theorem graphMetric_bracket_energy_le_physical
    {μ : Measure ℝ} [SFinite μ] [IsFiniteMeasureOnCompacts μ]
    (b : ℝ → Fin 3 → Fin 3 → Space → ℝ)
    (hb : ∀ i j, Measurable (fun p : ST ↦ b p.1 i j p.2))
    {κ B : ℝ}
    (hB : ∀ᵐ a ∂μ, ∀ y i j, ‖b a i j y‖ ≤ B)
    (hell : ∀ᵐ a ∂μ, ∀ y (v : Fin 3 → ℝ),
      κ * (∑ i, v i ^ 2) ≤ ∑ i, ∑ j, b a i j y * (v i * v j))
    {u : ST → ℂ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) :
    min 1 κ * graphMetricBracketEnergy μ u ≤
      lpNorm u 2 (μ.prod volume) ^ 2 +
        (∫ p, graphMetricGradientDensity b u p ∂(μ.prod volume)).re := by
  let e := EuclideanSpace.basisFun (Fin 3) ℝ
  have hi := integrable_graphMetricGradientDensity b hb hB hu hc
  have hg := integrable_spatial_grad_sq_graphMetric (μ := μ) hu hc
  have hgi :
      min 1 κ * (∫ p : ST, ∑ i, ‖fderiv ℝ u p (0, e i)‖ ^ 2 ∂(μ.prod volume)) ≤
        (∫ p, graphMetricGradientDensity b u p ∂(μ.prod volume)).re := by
    change _ ≤ Complex.reCLM (∫ p, graphMetricGradientDensity b u p ∂(μ.prod volume))
    rw [← integral_const_mul, ← Complex.reCLM.integral_comp_comm hi]
    refine integral_mono_ae (hg.const_mul _) (Complex.reCLM.integrable_comp hi) ?_
    have hh : ∀ᵐ p : ST ∂(μ.prod volume), ∀ y (v : Fin 3 → ℝ),
        κ * (∑ i, v i ^ 2) ≤ ∑ i, ∑ j, b p.1 i j y * (v i * v j) :=
      Measure.quasiMeasurePreserving_fst.ae hell
    filter_upwards [hh] with p hp
    exact (mul_le_mul_of_nonneg_right (min_le_right 1 κ)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans
      (metric_gradient_pairing_re_ge (fun i j ↦ b p.1 i j p.2) (hp p.2)
        (fun i ↦ fderiv ℝ u p (0, e i)))
  exact (mul_add _ _ _).le.trans (add_le_add
    ((mul_le_mul_of_nonneg_right (min_le_left (1 : ℝ) κ) (sq_nonneg (lpNorm u 2 (μ.prod volume)))).trans_eq
      (one_mul _)) hgi)

/-- Bracket-normalized compact tests with vanishing spacetime mass have
displacement energy bounded away from zero for all sufficiently large indices. -/
theorem eventually_graph_adjoint_displacement_energy_pos
    {t₀ r R : ℝ} (hr : 0 < r) (hrR : r < R) {ψ : ST → ℝ}
    {N : WithTop ℕ} (hN : 30 ≤ N) (hψ : GraphFixedJets t₀ R (fun _ ↦ 1) N 4 ψ)
    {G w d : ℝ} (hG : 0 ≤ G) (hw : 0 < w) (hd : 0 < d)
    (hwlo : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, w ≤ phaseGraphSlope 1 ψ z)
    (hdlo : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, d ≤ physicalGraphRadicand ψ z)
    (hg : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R,
      ‖gradient (fun x ↦ ψ (z.1, x)) z.2‖ ≤ G)
    (u : ℕ → ST → ℂ) (hu : ∀ n, ContDiff ℝ ∞ (u n)) (hc : ∀ n, HasCompactSupport (u n))
    (hbr : ∀ n, graphMetricBracketEnergy ((volume : Measure ℝ).restrict (Ioi t₀)) (u n) = 1)
    (hm : Tendsto (fun n ↦ lpNorm (u n) 2
      (((volume : Measure ℝ).restrict (Ioi t₀)).prod volume)) atTop (𝓝 0)) :
    let μ := (volume : Measure ℝ).restrict (Ioi t₀)
    let b (a : ℝ) (i j : Fin 3) (y : Space) := graphAdjointExtendedMatrix t₀ hr hrR ψ i j (a, y)
    ∃ ε > (0 : ℝ), ∀ᶠ n in atTop,
      ε ≤ ∫ a, lpNorm (fun ξ ↦ graphMetricDisplacement b (u n) (a, ξ)) 2 volume ^ 2 ∂μ := by
  intro μ b
  obtain ⟨C, _, hC⟩ := exists_norm_graph_adjoint_displacement_energy_sub_physical_energy_le
    hr hrR hN hψ hG hw hd hwlo hdlo hg
  obtain ⟨κ, hκ, hell⟩ := graph_adjoint_extended_matrix_uniform_elliptic hr hrR hG hw hd
    hψ.1.1.1.1.1 hwlo hdlo hg
  obtain ⟨B, hB, _, hBjet, _⟩ := exists_graph_adjoint_matrix_slice_jets hr hrR hψ
    hw hd hwlo hdlo 0 (by simp)
  have ha : ∀ᵐ a ∂μ, t₀ < a := ae_restrict_mem measurableSet_Ioi
  have hb (i j : Fin 3) : Measurable (fun p : ST ↦ b p.1 i j p.2) :=
    measurable_graph_adjoint_extended_matrix hr hrR hψ.1.1.1.1.1
      (fun z hz ↦ hw.trans_le (hwlo z hz)) (fun z hz ↦ hd.trans_le (hdlo z hz)) i j
  have hB₀ : ∀ᵐ a ∂μ, ∀ y i j, ‖b a i j y‖ ≤ B := ha.mono fun a ha y i j ↦ by
    simpa only [norm_iteratedFDeriv_zero] using hBjet a ha i j 0 le_rfl y
  have hell' : ∀ᵐ a ∂μ, ∀ y (v : Fin 3 → ℝ),
      κ * (∑ i, v i ^ 2) ≤ ∑ i, ∑ j, b a i j y * (v i * v j) := ha.mono fun a ha y v ↦ by
    let ξ : Space := WithLp.toLp 2 v
    have he : (∑ i, v i ^ 2) = ‖ξ‖ ^ 2 := by
      simpa only [EuclideanSpace.inner_basisFun_real] using
        (EuclideanSpace.basisFun (Fin 3) ℝ).sum_sq_inner_left ξ
    rw [he]
    exact hell a ha y ξ
  let D (n : ℕ) := ∫ a, lpNorm (fun ξ ↦ graphMetricDisplacement b (u n) (a, ξ)) 2 volume ^ 2 ∂μ
  let E (n : ℕ) := lpNorm (u n) 2 (μ.prod volume) ^ 2 +
    (∫ p, graphMetricGradientDensity b (u n) p ∂(μ.prod volume)).re
  let M (n : ℕ) := lpNorm (u n) 2 (μ.prod volume) ^ 2
  have hE (n : ℕ) : min 1 κ ≤ E n := by
    have h := graphMetric_bracket_energy_le_physical b hb hB₀ hell' (hu n) (hc n)
    rw [hbr n, mul_one] at h
    exact h
  have hDE (n : ℕ) : |D n - E n| ≤ C * M n := by
    have h := hC (hu n) (hc n)
    let z : ℂ := ↑(D n) - (↑(M n) + ∫ p, graphMetricGradientDensity b (u n) p ∂(μ.prod volume))
    have hz : z.re = D n - E n := by simp only [z, E, M, Complex.sub_re, Complex.add_re, Complex.ofReal_re]
    rw [← hz]
    exact (Complex.abs_re_le_norm z).trans h
  refine ⟨min 1 κ / 2, by positivity [lt_min zero_lt_one hκ], ?_⟩
  exact eventually_displacement_energy_ge_half (lt_min zero_lt_one hκ) hE
    (by simpa only [M, zero_pow (by decide : (2 : ℕ) ≠ 0)] using hm.pow 2) hDE

/-- The displacement lower bound for compact tests normalized using the
spatial Fourier bracket, with the physical angular frequency `2π ξ`. -/
theorem eventually_graph_adjoint_displacement_energy_pos_of_fourier_normalized
    {t₀ r R : ℝ} (hr : 0 < r) (hrR : r < R) {ψ : ST → ℝ}
    {N : WithTop ℕ} (hN : 30 ≤ N) (hψ : GraphFixedJets t₀ R (fun _ ↦ 1) N 4 ψ)
    {G w d : ℝ} (hG : 0 ≤ G) (hw : 0 < w) (hd : 0 < d)
    (hwlo : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, w ≤ phaseGraphSlope 1 ψ z)
    (hdlo : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R, d ≤ physicalGraphRadicand ψ z)
    (hg : ∀ z ∈ Ioi t₀ ×ˢ ball (0 : Space) R,
      ‖gradient (fun x ↦ ψ (z.1, x)) z.2‖ ≤ G)
    (u : ℕ → ST → ℂ) (hu : ∀ n, ContDiff ℝ ∞ (u n)) (hc : ∀ n, HasCompactSupport (u n))
    (hbr : ∀ n, (∫ a in Ioi t₀, ∫ ξ : Space, (1 + (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2) *
      ‖𝓕 (fun y ↦ u n (a, y)) ξ‖ ^ 2) = 1)
    (hm : Tendsto (fun n ↦ lpNorm (u n) 2
      (((volume : Measure ℝ).restrict (Ioi t₀)).prod volume)) atTop (𝓝 0)) :
    let μ := (volume : Measure ℝ).restrict (Ioi t₀)
    let b (a : ℝ) (i j : Fin 3) (y : Space) := graphAdjointExtendedMatrix t₀ hr hrR ψ i j (a, y)
    ∃ ε > (0 : ℝ), ∀ᶠ n in atTop,
      ε ≤ ∫ a, lpNorm (fun ξ ↦ graphMetricDisplacement b (u n) (a, ξ)) 2 volume ^ 2 ∂μ :=
  eventually_graph_adjoint_displacement_energy_pos hr hrR hN hψ hG hw hd hwlo hdlo hg u hu hc
    (fun n ↦ (graphMetricBracketEnergy_eq_integral_fourier _ (hu n) (hc n)).trans (hbr n)) hm

end

end NLW
