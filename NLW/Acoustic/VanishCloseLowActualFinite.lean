module

public import NLW.Acoustic.VanishCloseLowActualApprox
public import NLW.Acoustic.VanishCloseLowPrePolar

import all NLW.Acoustic.VanishCloseLowPrePolar
import all NLW.Scalar.WeylJointExtraction
import all NLW.Scalar.WeylLpExtraction
import all NLW.Scalar.GraphScalarFaceExtraction
import NLW.Acoustic.VanishCloseLowPreMetricExtraction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Orthogonality in a metric of finite regularity

Step 1 of the proof of Lemma 8.11: in the limit the diagonal pairings do not depend on the fast
angle and all cross pairings vanish. The weighted harmonics of the fast angle are written with the
sesquilinear pairings of the two fields at each member of the sequence, and the smooth metrics are
replaced by the frozen metric with eight derivatives.

* `sum_vanishCloseLowFastPairing_diagonal`, `sum_vanishCloseLowFastPairing_cross`: the identities.
* `exists_vanishCloseLow_smooth_metrics`: smooth metrics near the frozen metric.
* `vanishCloseLowPrelimit_harmonic_of_smooth`: from the smooth metrics to the frozen one.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff FourierTransform InnerProductSpace Topology

namespace NLW

local notation "Ray" => (Fin 11 → ℝ)
local notation "ST" => ℝ × Space
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "Metric₃" => (WeylPhaseAmbient × Space → Space →L[ℝ] Space)

section General

variable {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]
  {B : Metric₃} {χ ρ : Space → ℝ} {q : WeylTestAmbient → ℝ} {θ : T → Circle}
  {p : T → WeylPhaseAmbient} {H N : T → ℝ} {r c : ℝ}

/-- A harmonic of the density of one field in terms of the modes `n` and `-n`. -/
theorem evaluatedFastWeylPairing_harmonic (hc : 0 < c)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ closedBall 0 r)
    (hq : ContDiff ℝ ∞ q) (hρ : Measurable ρ) (hρb : ∀ ξ, |ρ ξ| ≤ 1) (hθ : Measurable θ)
    (hp : Measurable p) (hpA : ∀ s, p s ∈ weylPhaseTorus) (hHm : Measurable H) (hH : ∀ s, 0 ≤ H s)
    (hNm : Measurable N) (hN : ∀ s, 0 < N s) {u : T × Space → ℂ} (hum : Measurable u)
    (hu : MemLp u 2 (τ.prod volume)) (n : ℤ) (z : ℂ) :
    let S (m : ℤ) := ∫ x, ((θ x.1 ^ m : Circle) : ℂ) * (timeWeylShiftIntegral volume
      (evaluatedWeylJointAmplitude B χ ρ q p H N) u x * conj (u x)) ∂(τ.prod volume)
    evaluatedFastWeylPairing τ B χ ρ (fun x ↦ (z * ((x.1 ^ n : Circle) : ℂ)).re * q x.2) θ p H N u =
      (1 / 2 * (z * S n) + 1 / 2 * (conj z * S (-n))).re := by
  intro S
  have hi := (lowPre_action (τ := τ) hc hEll hB hχ hχK hq hρ hρb hp hpA hHm hH hNm hN hum hum hu
    hu).1.integrable_mul (memLp_joint_conj hu)
  have hb (m : ℤ) : Integrable (fun x : T × Space ↦ ((θ x.1 ^ m : Circle) : ℂ) *
      (timeWeylShiftIntegral volume (evaluatedWeylJointAmplitude B χ ρ q p H N) u x * conj (u x)))
      (τ.prod volume) := by
    have hc : Continuous fun y : Circle ↦ ((y ^ m : Circle) : ℂ) :=
      continuous_subtypeVal.comp (continuous_zpow m)
    exact hi.bdd_mul (c := 1) (hc.measurable.comp (hθ.comp measurable_fst)).aestronglyMeasurable
      (.of_forall fun x ↦ (Circle.norm_coe _).le)
  rw [evaluatedFastWeylPairing_mul (fun y ↦ (z * ((y ^ n : Circle) : ℂ)).re)]
  congr 1
  simp only [S]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (((hb n).const_mul z).const_mul _) (((hb (-n)).const_mul (conj z)).const_mul _)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  have hc : ((θ x.1 ^ (-n) : Circle) : ℂ) = conj ((θ x.1 ^ n : Circle) : ℂ) := by
    rw [zpow_neg, Circle.coe_inv_eq_conj]
  have hre (w : ℂ) : (w.re : ℂ) = 1 / 2 * w + 1 / 2 * conj w := by
    rw [Complex.re_eq_add_conj]
    ring
  dsimp only
  rw [hc, hre, map_mul]
  ring

end General

section Fields

variable {outer : ℝ} {ho : 0 < outer} {B : Metric₃} {phase : ℕ → ℝ → WeylPhaseAmbient}
  {H : ℕ → ℝ → ℝ} {θ : ℕ → ℝ → Circle} {X Yp Ym : ℕ → ST → ℂ}

/-- The harmonics of `|Y_s|²` at each member of the sequence. -/
theorem sum_vanishCloseLowFastPairing_diagonal (s : Bool) (n : ℤ) (z : ℂ) {c : ℝ} (hc : 0 < c)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ) (hB : ContDiff ℝ ∞ B)
    (hθ : ∀ k, Measurable (θ k)) (hp : ∀ k, Measurable (phase k))
    (hpA : ∀ k a, phase k a ∈ weylPhaseTorus) (hHm : ∀ k, Measurable (H k))
    (hH : ∀ k a, 0 ≤ H k a) (hYm : ∀ k, Measurable ((if s then Yp else Ym) k))
    (hY₂ : ∀ k, MemLp ((if s then Yp else Ym) k) 2 MST) {f : Ray → ℝ} (hf : ContDiff ℝ ∞ f)
    (k : ℕ) :
    let S (m : ℤ) := vanishCloseLowSesquilinear ho B phase H θ (vanishCloseLowTest f) m
      (if s then Yp else Ym) (if s then Yp else Ym) k
    ∑ j, vanishCloseLowFastPairing ho B phase H θ Yp Ym
      (fun x ↦ ((Pi.single (if s then 0 else 1) z : Fin 4 → ℂ) j * ((x.1 ^ n : Circle) : ℂ)).re *
        vanishCloseLowTest f x.2) j k = (1 / 2 * (z * S n) + 1 / 2 * (conj z * S (-n))).re := by
  intro S
  obtain ⟨hχs, _, hχK, _, _⟩ := graph_source_cutoff_spec ho (lt_add_one outer)
  obtain ⟨hρs, _, _, hρb, _⟩ := graph_source_cutoff_spec (zero_lt_one : (0 : ℝ) < 1) one_lt_two
  have h₀ (j : Fin 4) (hj : j ≠ if s then 0 else 1) : vanishCloseLowFastPairing ho B phase H θ Yp Ym
      (fun x ↦ ((Pi.single (if s then 0 else 1) z : Fin 4 → ℂ) j * ((x.1 ^ n : Circle) : ℂ)).re *
        vanishCloseLowTest f x.2) j k = 0 := by
    rw [vanishCloseLowFastPairing, evaluatedFastWeylPairing_mul
      (fun y ↦ ((Pi.single (if s then 0 else 1) z : Fin 4 → ℂ) j * ((y ^ n : Circle) : ℂ)).re)]
    simp only [Pi.single_eq_of_ne hj, zero_mul, Complex.zero_re, Complex.ofReal_zero, integral_zero]
  have hY : weylLpPolarization (Yp k) (Ym k) (if s then 0 else 1) =
      (if s then Yp else Ym) k := by
    cases s <;> rfl
  rw [Finset.sum_eq_single (if s then 0 else 1) (fun j _ hj ↦ h₀ j hj)
    fun h ↦ absurd (Finset.mem_univ _) h, vanishCloseLowFastPairing, hY, Pi.single_eq_same]
  exact evaluatedFastWeylPairing_harmonic (τ := (volume : Measure ℝ)) (r := outer + 1)
    (ρ := fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) hc hEll hB hχs
    (hχK.trans ball_subset_closedBall) (contDiff_vanishCloseLowTest hf)
    (continuous_const.sub hρs.continuous).measurable
    (fun x ↦ abs_le.mpr ⟨by linarith only [(hρb x).2], by linarith only [(hρb x).1]⟩)
    (hθ k) (hp k) (hpA k) (hHm k) (hH k)
    (measurable_const.max (Real.measurable_log.comp (measurable_const.div (hHm k))))
    (fun _ ↦ zero_lt_one.trans_le (le_max_left _ _)) (hYm k) (hY₂ k) n z

/-- The harmonics of `Y₊ conj Y₋` at each member of the sequence. -/
theorem sum_vanishCloseLowFastPairing_cross (n : ℤ) (z : ℂ) {c : ℝ} (hc : 0 < c)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ) (hB : ContDiff ℝ ∞ B)
    (hθ : ∀ k, Measurable (θ k)) (hp : ∀ k, Measurable (phase k))
    (hpA : ∀ k a, phase k a ∈ weylPhaseTorus) (hHm : ∀ k, Measurable (H k))
    (hH : ∀ k a, 0 ≤ H k a) (hYp : ∀ k, Measurable (Yp k)) (hYm : ∀ k, Measurable (Ym k))
    (hYp₂ : ∀ k, MemLp (Yp k) 2 MST) (hYm₂ : ∀ k, MemLp (Ym k) 2 MST)
    {f : Ray → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ) :
    ∑ j, vanishCloseLowFastPairing ho B phase H θ Yp Ym
      (fun x ↦ ((z • vanishCloseLowCross) j * ((x.1 ^ n : Circle) : ℂ)).re *
        vanishCloseLowTest f x.2) j k =
      1 / 2 * (z * vanishCloseLowSesquilinear ho B phase H θ (vanishCloseLowTest f) n Yp Ym k).re +
        1 / 2 * (conj z * vanishCloseLowSesquilinear ho B phase H θ (vanishCloseLowTest f) (-n)
          Ym Yp k).re := by
  let a : C(Circle, ℂ) := ⟨fun y ↦ z * ((y ^ n : Circle) : ℂ),
    continuous_const.mul (continuous_subtypeVal.comp (continuous_zpow n))⟩
  obtain ⟨hχs, _, hχK, _, _⟩ := graph_source_cutoff_spec ho (lt_add_one outer)
  obtain ⟨hρs, _, _, hρb, _⟩ := graph_source_cutoff_spec (zero_lt_one : (0 : ℝ) < 1) one_lt_two
  have h := sum_evaluatedFastWeylPairing_cross (τ := (volume : Measure ℝ)) (r := outer + 1)
    (χ := graphSourceCutoff ho (lt_add_one outer))
    (ρ := fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) hc hEll hB
    hχs (hχK.trans ball_subset_closedBall) (contDiff_vanishCloseLowTest hf)
    (continuous_const.sub hρs.continuous).measurable
    (fun x ↦ abs_le.mpr ⟨by linarith only [(hρb x).2], by linarith only [(hρb x).1]⟩)
    (hθ k) (hp k) (hpA k) (hHm k) (hH k) (N := fun a ↦ max 1 (Real.log (1 / H k a)))
    (measurable_const.max (Real.measurable_log.comp (measurable_const.div (hHm k))))
    (fun _ ↦ zero_lt_one.trans_le (le_max_left _ _)) (hYp k) (hYm k) (hYp₂ k) (hYm₂ k) a
  refine Eq.trans (Finset.sum_congr rfl fun j _ ↦ ?_) (h.trans ?_)
  · have he : (fun x : FastWeylTestAmbient ↦ ((z • vanishCloseLowCross) j *
        ((x.1 ^ n : Circle) : ℂ)).re * vanishCloseLowTest f x.2) =
        fun x ↦ (vanishCloseLowCross j * a x.1).re * vanishCloseLowTest f x.2 := by
      funext x
      change (z * vanishCloseLowCross j * _).re * _ = (vanishCloseLowCross j * (z * _)).re * _
      rw [← mul_assoc, mul_comm z]
    rw [he]
    rfl
  simp only [vanishCloseLowSesquilinear, ← integral_const_mul]
  congr 3
  · refine integral_congr_ae (.of_forall fun x ↦ ?_)
    exact mul_assoc _ _ _
  · refine integral_congr_ae (.of_forall fun x ↦ ?_)
    change conj (z * ((θ k x.1 ^ n : Circle) : ℂ)) * _ = conj z * _
    rw [zpow_neg, Circle.coe_inv_eq_conj, map_mul, mul_assoc]

/-- Smooth metrics near a metric with eight derivatives, in the form used for the tests. -/
theorem exists_vanishCloseLow_smooth_metrics {B₀ : Space →L[ℝ] Space} {R c : ℝ} (hc : 0 < c)
    (hB : ContDiff ℝ 8 B) (hExt : ∀ p y, R ≤ ‖y‖ → B (p, y) = B₀)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, 2 * c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ) (r : ℝ) :
    ∃ B' : ℕ → Metric₃, (∀ l, ContDiff ℝ ∞ (B' l)) ∧
      (∀ l, ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B' l (p, y) v⟫_ℝ) ∧
      ∀ j ≤ 8, ∀ ε > 0, ∀ᶠ l in atTop, ∀ p ∈ weylPhaseTorus, ∀ y ∈ closedBall (0 : Space) r,
        ‖iteratedFDeriv ℝ j (fun x ↦ B' l (p, x)) y -
          iteratedFDeriv ℝ j (fun x ↦ B (p, x)) y‖ ≤ ε := by
  obtain ⟨B', hB', hEll', _, happ⟩ :=
    exists_smooth_torus_metric_approximation (by positivity : 0 < 2 * c) hB hEll hExt
  refine ⟨B', hB', fun l p hp y v ↦ ?_, fun j hj ε hε ↦ ?_⟩
  · have h := hEll' l p hp y v
    rwa [mul_div_cancel_left₀ c two_ne_zero] at h
  filter_upwards [happ _ (isCompact_weylPhaseTorus.prod
    (isCompact_closedBall (0 : Space) r)) j hj ε hε] with i hi p hp y hy
  have hd : ContDiff ℝ j (B' i - B) :=
    ((hB' i).of_le (by simp)).sub (hB.of_le (by exact_mod_cast hj))
  have hf : ContDiff ℝ j (fun x ↦ B' i (p, x)) :=
    ((hB' i).of_le (by simp)).comp (contDiff_const.prodMk contDiff_id)
  have hg : ContDiff ℝ j (fun x ↦ B (p, x)) :=
    (hB.of_le (by exact_mod_cast hj)).comp (contDiff_const.prodMk contDiff_id)
  rw [← iteratedFDeriv_sub_apply hf.contDiffAt hg.contDiffAt]
  refine (norm_iteratedFDeriv_spatial_restriction_le (p := p) (y := y) hd).trans ?_
  rw [iteratedFDeriv_sub_apply ((hB' i).contDiffAt.of_le (by simp))
    ((hB.of_le (by exact_mod_cast hj)).contDiffAt)]
  exact hi _ ⟨hp, hy⟩

/-- The polarizations of two bounded families are measurable and bounded. -/
private theorem lowActual_polarization {u v : ℕ → ST → ℂ} (hum : ∀ k, Measurable (u k))
    (hvm : ∀ k, Measurable (v k)) (hu₂ : ∀ k, MemLp (u k) 2 MST) (hv₂ : ∀ k, MemLp (v k) 2 MST)
    {M : ℝ} (hu : ∀ k, lpNorm (u k) 2 MST ≤ M) (hv : ∀ k, lpNorm (v k) 2 MST ≤ M) (j : Fin 4) :
    (∀ k, Measurable (weylLpPolarization (u k) (v k) j)) ∧
      (∀ k, MemLp (weylLpPolarization (u k) (v k) j) 2 MST) ∧
      ∀ k, lpNorm (weylLpPolarization (u k) (v k) j) 2 MST ≤ M + M := by
  have hM : 0 ≤ M := lpNorm_nonneg.trans (hu 0)
  fin_cases j
  · exact ⟨hum, hu₂, fun k ↦ (hu k).trans (le_add_of_nonneg_left hM)⟩
  · exact ⟨hvm, hv₂, fun k ↦ (hv k).trans (le_add_of_nonneg_left hM)⟩
  · exact ⟨fun k ↦ (hum k).add (hvm k), fun k ↦ (hu₂ k).add (hv₂ k), fun k ↦
      (lpNorm_add_le (hu₂ k) (by norm_num)).trans (add_le_add (hu k) (hv k))⟩
  · refine ⟨fun k ↦ (hum k).add ((hvm k).const_smul (-Complex.I)), fun k ↦ (hu₂ k).add
      ((hv₂ k).const_smul (-Complex.I)), fun k ↦
        (lpNorm_add_le (hu₂ k) (by norm_num)).trans (add_le_add (hu k) ?_)⟩
    rw [lpNorm_const_smul, nnNorm_neg, Complex.nnNorm_I, NNReal.coe_one, one_mul]
    exact hv k

/-- Step 1 of the proof of Lemma 8.11: the weighted harmonics in the frozen metric with eight
derivatives vanish in the limit if they are small in the smooth metrics near it. -/
theorem vanishCloseLowPrelimit_harmonic_of_smooth {c : ℝ} (hc : 0 < c) (hB : ContDiff ℝ 8 B)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ) {B' : ℕ → Metric₃}
    (hB' : ∀ l, ContDiff ℝ ∞ (B' l))
    (hEll' : ∀ l, ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B' l (p, y) v⟫_ℝ)
    (hclose : ∀ j ≤ 8, ∀ ε > 0, ∀ᶠ l in atTop, ∀ p ∈ weylPhaseTorus,
      ∀ y ∈ closedBall (0 : Space) (outer + 1), ‖iteratedFDeriv ℝ j (fun x ↦ B' l (p, x)) y -
        iteratedFDeriv ℝ j (fun x ↦ B (p, x)) y‖ ≤ ε)
    (hθ : ∀ k, Measurable (θ k)) (hp : ∀ k, Measurable (phase k))
    (hpA : ∀ k a, phase k a ∈ weylPhaseTorus) (hHm : ∀ k, Measurable (H k))
    (hH : ∀ k a, 0 ≤ H k a) (hYp : ∀ k, Measurable (Yp k)) (hYm : ∀ k, Measurable (Ym k))
    (hYp₂ : ∀ k, MemLp (Yp k) 2 MST) (hYm₂ : ∀ k, MemLp (Ym k) 2 MST) {M : ℝ}
    (hYpM : ∀ k, lpNorm (Yp k) 2 MST ≤ M) (hYmM : ∀ k, lpNorm (Ym k) 2 MST ≤ M)
    (w : Fin 4 → ℂ) (n : ℤ) {f : Ray → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfs : tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold})
    (h : ∀ ε > 0, ∀ᶠ l in atTop, ∀ᶠ k in atTop,
      |∑ j, vanishCloseLowFastPairing ho (B' l) phase H θ Yp Ym
        (fun x ↦ (w j * ((x.1 ^ n : Circle) : ℂ)).re * vanishCloseLowTest f x.2) j k| ≤ ε) :
    VanishCloseLowPrelimit ho B phase H θ X Yp Ym (vanishCloseLowHarmonicReadout w n f) 0 := by
  refine vanishCloseLowPrelimit_harmonic_of_tendsto w n hf hfs (Metric.tendsto_atTop'.2 ?_)
  intro ε hε
  obtain ⟨hχs, _, hχK, _, _⟩ := graph_source_cutoff_spec ho (lt_add_one outer)
  obtain ⟨hρs, _, _, hρb, _⟩ := graph_source_cutoff_spec (zero_lt_one : (0 : ℝ) < 1) one_lt_two
  let q (j : Fin 4) (x : FastWeylTestAmbient) : ℝ :=
    (w j * ((x.1 ^ n : Circle) : ℂ)).re * vanishCloseLowTest f x.2
  have hs := contDiff_vanishCloseLowTest hf
  have hz : Continuous fun z : Circle ↦ ((z ^ n : Circle) : ℂ) :=
    continuous_subtypeVal.comp (continuous_zpow n)
  let a (j : Fin 4) (_ : Fin 1) : C(Circle, ℝ) :=
    ⟨fun z ↦ (w j * ((z ^ n : Circle) : ℂ)).re,
      Complex.continuous_re.comp (continuous_const.mul hz)⟩
  have hqc (j : Fin 4) : Continuous (q j) :=
    ((a j 0).continuous.comp continuous_fst).mul (hs.continuous.comp continuous_snd)
  have hqj (j : Fin 4) (k : ℕ) : Continuous fun w : FastWeylTestAmbient ↦
      iteratedFDeriv ℝ k (fun x ↦ q j (w.1, x)) w.2 := by
    have h := continuous_fastWeylCircle_sample_jet (a j) (fun _ ↦ vanishCloseLowTest f)
      (fun _ ↦ hs) k
    simp only [Fin.sum_univ_one] at h
    exact h
  have hev (j : Fin 4) : ∀ᶠ l in atTop, ∀ k,
      |vanishCloseLowFastPairing ho (B' l) phase H θ Yp Ym (q j) j k -
        vanishCloseLowFastPairing ho B phase H θ Yp Ym (q j) j k| ≤ ε / 8 := by
    obtain ⟨h₁, h₂, h₃⟩ := lowActual_polarization hYp hYm hYp₂ hYm₂ hYpM hYmM j
    exact eventually_evaluatedFastWeylPairing_sub_le (τ := (volume : Measure ℝ)) (r := outer + 1)
      (ρ := fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x)
      (N := fun k a ↦ max 1 (Real.log (1 / H k a))) hc hB
      (fun l ↦ (hB' l).of_le (by simp)) hEll hEll' hclose (hqc j)
      (fun z ↦ (contDiff_const (c := a j 0 z)).mul hs) (fun k _ ↦ hqj j k) hχs
      (hχK.trans ball_subset_closedBall) (continuous_const.sub hρs.continuous).measurable
      (fun x ↦ abs_le.mpr ⟨by linarith only [(hρb x).2], by linarith only [(hρb x).1]⟩) hθ hp hpA
      hHm hH (fun k ↦ measurable_const.max (Real.measurable_log.comp (measurable_const.div (hHm k))))
      (fun _ _ ↦ zero_lt_one.trans_le (le_max_left _ _)) h₁ h₂ h₃ (by positivity)
  obtain ⟨l, hl, hl'⟩ := ((eventually_all.2 hev).and (h (ε / 4) (by positivity))).exists
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hl'
  refine ⟨n₀, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, sub_zero]
  have h₁ : |(∑ j, vanishCloseLowFastPairing ho (B' l) phase H θ Yp Ym (q j) j k) -
      ∑ j, vanishCloseLowFastPairing ho B phase H θ Yp Ym (q j) j k| ≤ 4 * (ε / 8) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦ hl j k).trans_eq ?_)
    simp
  have h₂ := abs_le.1 h₁
  have h₃ := abs_le.1 (hn₀ k hk.le)
  exact abs_lt.2 ⟨by linarith only [h₂.2, h₃.1, hε], by linarith only [h₂.1, h₃.2, hε]⟩

end Fields

end NLW
