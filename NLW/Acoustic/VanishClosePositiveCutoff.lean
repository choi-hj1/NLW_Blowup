module

public import NLW.Acoustic.VanishCloseGapExtractionFast

import all NLW.Acoustic.VanishCloseGapExtractionFast
import all NLW.Scalar.GraphScalarFaceExtraction
import all NLW.Scalar.WeylPolynomialTests
import all NLW.Scalar.WeylCompactLimit
import all NLW.Scalar.WeylSmoothJetApproximation
import all NLW.Scalar.WeylLpExtraction
import all NLW.Scalar.WeylJointExtraction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Frequency cutoffs in the extracted measures

Section 8.5: the cutoff `Π₁` acts by a function of `H ⟨ξ⟩`, which varies slowly over the frequency
shifts of a Weyl symbol of order zero. The symbol therefore commutes with the cutoff up to an error
which vanishes with the semiclassical scale, and the part removed by the cutoff has nonnegative
limiting energy.

* `vanishClosePositive_measure_le`: the diagonal limit measure of a field is
  dominated by that of any field from which it is obtained by a cutoff in the
  slow frequency. It allows the transition of `P₁` to be moved below any positive
  frequency without losing control of the original measures.
* `vanishClosePositive_measure_slots_eq_zero`: the diagonal limit measure of a
  field with `H ⟨ξ⟩ ≥ 1` on its support has no mass at small magnitude slots.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff ENNReal FourierTransform InnerProductSpace NNReal SchwartzMap
  Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (closedBall (0 : Space) 1)

section Kernel

variable {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ]

private def vanishClosePositivePair (τ : Measure T) (a : T × Space × Space → ℂ)
    (u : T × Space → ℂ) : ℝ :=
  (∫ x, timeWeylShiftIntegral volume a u x * conj (u x) ∂(τ.prod volume)).re

private theorem vanishClosePositivePair_add {a b : T × Space × Space → ℂ} {W Z : Space → ℝ}
    {u : T × Space → ℂ} (ha : Measurable a) (hb : Measurable b) (hu : Measurable u)
    (hu₂ : MemLp u 2 (τ.prod volume)) (hW : Integrable W) (hZ : Integrable Z)
    (haW : ∀ t z ξ, ‖a (t, z, ξ)‖ ≤ W z) (hbZ : ∀ t z ξ, ‖b (t, z, ξ)‖ ≤ Z z) :
    vanishClosePositivePair τ (a + b) u =
      vanishClosePositivePair τ a u + vanishClosePositivePair τ b u := by
  have hia := ae_integrable_timeWeylShiftKernel (τ := τ) ha hu hu₂ hW haW
  have hib := ae_integrable_timeWeylShiftKernel (τ := τ) hb hu hu₂ hZ hbZ
  have ha₂ := memLp_weyl_joint_order_zero (τ := τ) ha hW haW hu hu₂
  have hb₂ := memLp_weyl_joint_order_zero (τ := τ) hb hZ hbZ hu hu₂
  have he : ∀ᵐ x ∂(τ.prod volume), timeWeylShiftIntegral volume (a + b) u x =
      timeWeylShiftIntegral volume a u x + timeWeylShiftIntegral volume b u x := by
    filter_upwards [hia, hib] with x hia hib
    simpa only [timeWeylShiftIntegral, weylShiftIntegral, Pi.add_apply, add_mul] using
      integral_add hia hib
  have hcu : MemLp (fun x ↦ conj (u x)) 2 (τ.prod volume) :=
    hu₂.mono (Complex.continuous_conj.comp_aestronglyMeasurable hu₂.aestronglyMeasurable)
      (.of_forall fun x ↦ (Complex.norm_conj (u x)).le)
  have hai : Integrable (fun x ↦ timeWeylShiftIntegral volume a u x * conj (u x))
      (τ.prod volume) := ha₂.integrable_mul hcu
  have hbi : Integrable (fun x ↦ timeWeylShiftIntegral volume b u x * conj (u x))
      (τ.prod volume) := hb₂.integrable_mul hcu
  unfold vanishClosePositivePair
  rw [integral_congr_ae (he.mono fun x hx ↦ by rw [hx, add_mul]), integral_add hai hbi,
    Complex.add_re]

omit [SFinite τ] in
/-- A real multiplier of the field moves into the amplitude, evaluated at the two
frequencies of the shift. -/
private theorem vanishClosePositivePair_smul (a : T × Space × Space → ℂ) (m : T × Space → ℝ)
    (u : T × Space → ℂ) :
    vanishClosePositivePair τ a (fun x ↦ m x • u x) =
      vanishClosePositivePair τ (fun w ↦ ((m (w.1, w.2.2 - (1 / 2 : ℝ) • w.2.1) *
        m (w.1, w.2.2 + (1 / 2 : ℝ) • w.2.1) : ℝ) : ℂ) * a w) u := by
  unfold vanishClosePositivePair
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  have h₁ (z : Space) : x.2 - (1 / 2 : ℝ) • z - (1 / 2 : ℝ) • z = x.2 - z := by module
  have h₂ (z : Space) : x.2 - (1 / 2 : ℝ) • z + (1 / 2 : ℝ) • z = x.2 := by module
  have h : timeWeylShiftIntegral volume (fun w : T × Space × Space ↦
      ((m (w.1, w.2.2 - (1 / 2 : ℝ) • w.2.1) *
        m (w.1, w.2.2 + (1 / 2 : ℝ) • w.2.1) : ℝ) : ℂ) * a w) u x =
      timeWeylShiftIntegral volume a (fun x ↦ m x • u x) x * (m x : ℂ) := by
    unfold timeWeylShiftIntegral weylShiftIntegral
    rw [← integral_mul_const]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only
    rw [h₁, h₂, Complex.real_smul]
    push_cast
    ring
  dsimp only
  rw [h, Complex.real_smul, map_mul, Complex.conj_ofReal]
  ring

/-- Two amplitudes with a common integrable envelope whose difference vanishes uniformly on
bounded shifts have the same limiting pairings. -/
private theorem tendsto_vanishClosePositivePair_sub
    {a b : ℕ → T × Space × Space → ℂ} {W : Space → ℝ} {C M : ℝ} {u : ℕ → T × Space → ℂ}
    (ha : ∀ n, Measurable (a n)) (hb : ∀ n, Measurable (b n)) (hW : Integrable W) (hC : 0 ≤ C)
    (haW : ∀ n t z ξ, ‖a n (t, z, ξ)‖ ≤ W z)
    (hab : ∀ n t z ξ, ‖(a n - b n) (t, z, ξ)‖ ≤ C * W z)
    (hsmall : ∀ R : ℝ, ∀ e > (0 : ℝ), ∀ᶠ n in atTop, ∀ t z ξ, ‖z‖ ≤ R →
      ‖(a n - b n) (t, z, ξ)‖ ≤ e * W z)
    (hu : ∀ n, Measurable (u n)) (hu₂ : ∀ n, MemLp (u n) 2 (τ.prod volume))
    (hM : ∀ n, lpNorm (u n) 2 (τ.prod volume) ≤ M) (t₀ : T) :
    Tendsto (fun n ↦ vanishClosePositivePair τ (a n) (u n) - vanishClosePositivePair τ (b n) (u n))
      atTop (𝓝 0) := by
  have hW₀ (z : Space) : 0 ≤ W z := (norm_nonneg _).trans (haW 0 t₀ z 0)
  let S (k : ℕ) : Set Space := {z | (k : ℝ) < ‖z‖}
  have hS (k : ℕ) : MeasurableSet (S k) := measurableSet_lt measurable_const measurable_norm
  have hWi (k : ℕ) : Integrable ((S k).indicator W) := hW.indicator (hS k)
  have htail : Tendsto (fun k ↦ ∫ z, (S k).indicator W z) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (F := fun k ↦ (S k).indicator W)
      (f := fun _ ↦ (0 : ℝ)) (μ := (volume : Measure Space)) W
      (fun k ↦ (hWi k).aestronglyMeasurable) hW
      (fun k ↦ .of_forall fun z ↦ by
        by_cases hz : z ∈ S k
        · rw [indicator_of_mem hz, Real.norm_of_nonneg (hW₀ z)]
        · rw [indicator_of_notMem hz, norm_zero]
          exact hW₀ z)
      (.of_forall fun z ↦ by
        obtain ⟨k₀, hk₀⟩ := exists_nat_ge ‖z‖
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop k₀] with k hk
        have hz : z ∉ S k := not_lt.mpr (hk₀.trans (Nat.cast_le.mpr hk))
        exact (indicator_of_notMem hz W).symm)
    simpa only [integral_zero] using h
  let I := ∫ z, W z
  have hI : 0 ≤ I := integral_nonneg hW₀
  rw [Metric.tendsto_nhds]
  intro ε hε
  let P := M ^ 2 + 1
  have hP : 0 < P := by positivity
  let e := ε / (4 * (I + 1) * P)
  have he : 0 < e := by positivity
  obtain ⟨k, hk⟩ := (htail.eventually_lt_const
    (show (0 : ℝ) < ε / (4 * (C + 1) * P) by positivity)).exists
  filter_upwards [hsmall k e he] with n hn
  let Z (z : Space) := e * W z + C * (S k).indicator W z
  have hZ : Integrable Z := (hW.const_mul e).add ((hWi k).const_mul C)
  have hind (z : Space) : 0 ≤ (S k).indicator W z := indicator_nonneg (fun z _ ↦ hW₀ z) z
  have hZ₀ (z : Space) : 0 ≤ Z z :=
    add_nonneg (mul_nonneg he.le (hW₀ z)) (mul_nonneg hC (hind z))
  have habZ (t : T) (z ξ : Space) : ‖(a n - b n) (t, z, ξ)‖ ≤ Z z := by
    by_cases hz : z ∈ S k
    · refine (hab n t z ξ).trans ?_
      change _ ≤ e * W z + C * (S k).indicator W z
      rw [indicator_of_mem hz]
      exact le_add_of_nonneg_left (mul_nonneg he.le (hW₀ z))
    · exact (hn t z ξ (not_lt.mp hz)).trans (le_add_of_nonneg_right (mul_nonneg hC (hind z)))
  have h := norm_sub_joint_weyl_pairing_le (τ := τ) (ha n) (hb n) (hu n) (hu₂ n) hW hZ hZ₀
    (haW n) habZ
  rw [dist_zero_right]
  change ‖vanishClosePositivePair τ (a n) (u n) - vanishClosePositivePair τ (b n) (u n)‖ ≤ _ at h
  refine h.trans_lt ?_
  have hZI : (∫ z, Z z) = e * I + C * ∫ z, (S k).indicator W z := by
    rw [integral_add (hW.const_mul e) ((hWi k).const_mul C), integral_const_mul, integral_const_mul]
  have htn : 0 ≤ ∫ z, (S k).indicator W z := integral_nonneg hind
  have hn₂ : lpNorm (u n) 2 (τ.prod volume) ^ 2 ≤ P :=
    (pow_le_pow_left₀ lpNorm_nonneg (hM n) 2).trans (le_add_of_nonneg_right zero_le_one)
  have h₁ : e * I * P ≤ ε / 4 := by
    calc
      e * I * P ≤ e * (I + 1) * P := by gcongr; linarith
      _ = ε / 4 := by simp only [e]; field_simp
  have h₂ : C * (∫ z, (S k).indicator W z) * P ≤ ε / 4 := by
    calc
      _ ≤ (C + 1) * (ε / (4 * (C + 1) * P)) * P := by gcongr; linarith
      _ = ε / 4 := by field_simp
  calc
    _ ≤ (∫ z, Z z) * P := mul_le_mul_of_nonneg_left hn₂ (integral_nonneg hZ₀)
    _ = e * I * P + C * (∫ z, (S k).indicator W z) * P := by rw [hZI]; ring
    _ < ε := by linarith

/-- The evaluated amplitudes of a sequence of scales and phases have a common integrable
envelope in the shift. -/
private theorem exists_vanishClosePositive_envelope
    {K : Set Space} {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
    {χ ρ : Space → ℝ} {Q : WeylTestAmbient → ℝ} {c : ℝ} (hK : IsCompact K) (hc : 0 < c)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K)
    (hQ : ContDiff ℝ ∞ Q) (hρ : Measurable ρ) (hρb : ∀ ξ, |ρ ξ| ≤ 1)
    {p : ℕ → T → WeylPhaseAmbient} {H N : ℕ → T → ℝ} (hp : ∀ n, Measurable (p n))
    (hpA : ∀ n s, p n s ∈ weylPhaseTorus) (hHm : ∀ n, Measurable (H n)) (hH : ∀ n s, 0 ≤ H n s)
    (hNm : ∀ n, Measurable (N n)) (hN : ∀ n s, 0 < N n s) :
    ∃ W : Space → ℝ, Integrable W ∧
      ∀ n, Measurable (evaluatedWeylJointAmplitude B χ ρ Q (p n) (H n) (N n)) ∧
        ∀ t z ξ, ‖evaluatedWeylJointAmplitude B χ ρ Q (p n) (H n) (N n) (t, z, ξ)‖ ≤ W z := by
  let p' (s : ℕ × T) := p s.1 s.2
  let H' (s : ℕ × T) := H s.1 s.2
  let N' (s : ℕ × T) := N s.1 s.2
  have hp' : Measurable p' := measurable_from_prod_countable_right hp
  have hH' : Measurable H' := measurable_from_prod_countable_right hHm
  have hN' : Measurable N' := measurable_from_prod_countable_right hNm
  have hex := exists_evaluatedWeylJointAmplitude_envelope (T := ℕ × T)
    isCompact_weylPhaseTorus hK hc hEll hB hχ hχK hQ hρ hρb
    hp' (fun s ↦ hpA s.1 s.2) hH' (fun s ↦ hH s.1 s.2) hN' (fun s ↦ hN s.1 s.2)
  have he (n : ℕ) (t : T) (z ξ : Space) :
      evaluatedWeylJointAmplitude B χ ρ Q (p n) (H n) (N n) (t, z, ξ) =
        evaluatedWeylJointAmplitude B χ ρ Q p' H' N' ((n, t), z, ξ) := by
    simp only [evaluatedWeylJointAmplitude, p', H', N']
  generalize evaluatedWeylJointAmplitude B χ ρ Q p' H' N' = A at hex he
  obtain ⟨ha, W, hW, hb⟩ := hex
  refine ⟨W, hW, fun n ↦ ⟨?_, fun t z ξ ↦ (he n t z ξ) ▸ hb (n, t) z ξ⟩⟩
  have hf : evaluatedWeylJointAmplitude B χ ρ Q (p n) (H n) (N n) =
      fun w : T × Space × Space ↦ A ((n, w.1), w.2) := funext fun w ↦ he n w.1 w.2.1 w.2.2
  rw [hf]
  exact ha.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)

omit [SFinite τ] in
/-- A bounded real multiplier preserves escape from bounded frequencies. -/
private theorem vanishClosePositive_free_smul {u : ℕ → T × Space → ℂ} {m : ℕ → T × Space → ℝ}
    (hu : free_of_bounded_frequencies (τ.prod volume) u) (hm : ∀ n, Measurable (m n))
    (hmb : ∀ n x, m n x ∈ Icc (0 : ℝ) 1) :
    free_of_bounded_frequencies (τ.prod volume) (fun n x ↦ m n x • u n x) := by
  have hle (n : ℕ) (x : T × Space) : ‖m n x • u n x‖ ≤ ‖u n x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (hmb n x).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hmb n x).2
  have hmem (n : ℕ) : MemLp (fun x ↦ m n x • u n x) 2 (τ.prod volume) :=
    (hu.1 n).mono ((hm n).aestronglyMeasurable.smul (hu.1 n).aestronglyMeasurable)
      (.of_forall (hle n))
  have hnorm {f g : T × Space → ℂ} (hg : MemLp g 2 (τ.prod volume))
      (h : ∀ x, ‖f x‖ ≤ ‖g x‖) :
      lpNorm f 2 (τ.prod volume) ≤ lpNorm g 2 (τ.prod volume) :=
    (lpNorm_mono_real hg.norm h).trans_eq (lpNorm_norm hg.aestronglyMeasurable 2)
  refine ⟨hmem, ?_, fun R ↦ ?_⟩
  · obtain ⟨M, hM⟩ := hu.2.1
    exact ⟨M, fun n ↦ (hnorm (hu.1 n) (hle n)).trans (hM n)⟩
  · refine squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ ?_) (hu.2.2 R)
    have hS : MeasurableSet {p : T × Space | japaneseBracket p.2 ≤ R} := measurableSet_le
      (lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd) measurable_const
    refine hnorm ((hu.1 n).indicator hS.nullMeasurableSet) fun x ↦ ?_
    by_cases hx : x ∈ {p : T × Space | japaneseBracket p.2 ≤ R}
    · rw [indicator_of_mem hx, indicator_of_mem hx]
      exact hle n x
    · rw [indicator_of_notMem hx, indicator_of_notMem hx]

/-- A partition `m₁² + m₂² = 1` which varies slowly over bounded shifts splits the pairings. -/
private theorem tendsto_vanishClosePositivePair_partition [Nonempty T]
    {a : ℕ → T × Space × Space → ℂ} {W : Space → ℝ} {M : ℝ} {u : ℕ → T × Space → ℂ}
    {m₁ m₂ : ℕ → T × Space → ℝ} (ha : ∀ n, Measurable (a n)) (hW : Integrable W)
    (haW : ∀ n t z ξ, ‖a n (t, z, ξ)‖ ≤ W z)
    (hm₁ : ∀ n, Measurable (m₁ n)) (hm₂ : ∀ n, Measurable (m₂ n))
    (h₁ : ∀ n x, m₁ n x ∈ Icc (0 : ℝ) 1) (h₂ : ∀ n x, m₂ n x ∈ Icc (0 : ℝ) 1)
    (hsum : ∀ n x, m₁ n x ^ 2 + m₂ n x ^ 2 = 1)
    (hs : ∀ R : ℝ, ∀ e > (0 : ℝ), ∀ᶠ n in atTop, ∀ t x y, ‖x - y‖ ≤ R →
      |m₁ n (t, x) - m₁ n (t, y)| ≤ e ∧ |m₂ n (t, x) - m₂ n (t, y)| ≤ e)
    (hu : ∀ n, Measurable (u n)) (hu₂ : ∀ n, MemLp (u n) 2 (τ.prod volume))
    (hM : ∀ n, lpNorm (u n) 2 (τ.prod volume) ≤ M) :
    Tendsto (fun n ↦ vanishClosePositivePair τ (a n) (u n) -
      (vanishClosePositivePair τ (a n) (fun x ↦ m₁ n x • u n x) +
        vanishClosePositivePair τ (a n) (fun x ↦ m₂ n x • u n x))) atTop (𝓝 0) := by
  obtain ⟨t₀⟩ := (inferInstance : Nonempty T)
  let μ (m : ℕ → T × Space → ℝ) (n : ℕ) (w : T × Space × Space) : ℝ :=
    m n (w.1, w.2.2 - (1 / 2 : ℝ) • w.2.1) * m n (w.1, w.2.2 + (1 / 2 : ℝ) • w.2.1)
  let b (m : ℕ → T × Space → ℝ) (n : ℕ) (w : T × Space × Space) : ℂ := (μ m n w : ℂ) * a n w
  have hμm {m : ℕ → T × Space → ℝ} (hm : ∀ n, Measurable (m n)) (n : ℕ) : Measurable (μ m n) :=
    ((hm n).comp (measurable_fst.prodMk (measurable_snd.snd.sub
      (measurable_snd.fst.const_smul (1 / 2 : ℝ))))).mul
      ((hm n).comp (measurable_fst.prodMk (measurable_snd.snd.add
        (measurable_snd.fst.const_smul (1 / 2 : ℝ)))))
  have hbm {m : ℕ → T × Space → ℝ} (hm : ∀ n, Measurable (m n)) (n : ℕ) : Measurable (b m n) :=
    (Complex.measurable_ofReal.comp (hμm hm n)).mul (ha n)
  have hbW {m : ℕ → T × Space → ℝ} (h : ∀ n x, m n x ∈ Icc (0 : ℝ) 1) (n : ℕ) (t : T)
      (z ξ : Space) : ‖b m n (t, z, ξ)‖ ≤ W z := by
    change ‖(μ m n (t, z, ξ) : ℂ) * a n (t, z, ξ)‖ ≤ W z
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (h n _).1 (h n _).1)]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      ((mul_le_of_le_one_left (h n _).1 (h n _).2).trans (h n _).2)).trans (haW n t z ξ)
  have hdiff (n : ℕ) (t : T) (z ξ : Space) :
      ‖(a n - (b m₁ n + b m₂ n)) (t, z, ξ)‖ ≤
        (((m₁ n (t, ξ - (1 / 2 : ℝ) • z) - m₁ n (t, ξ + (1 / 2 : ℝ) • z)) ^ 2 +
          (m₂ n (t, ξ - (1 / 2 : ℝ) • z) - m₂ n (t, ξ + (1 / 2 : ℝ) • z)) ^ 2) / 2) * W z := by
    have he : (a n - (b m₁ n + b m₂ n)) (t, z, ξ) =
        ((1 - μ m₁ n (t, z, ξ) - μ m₂ n (t, z, ξ) : ℝ) : ℂ) * a n (t, z, ξ) := by
      simp only [Pi.sub_apply, Pi.add_apply, b]
      push_cast
      ring
    have hv : 1 - μ m₁ n (t, z, ξ) - μ m₂ n (t, z, ξ) =
        ((m₁ n (t, ξ - (1 / 2 : ℝ) • z) - m₁ n (t, ξ + (1 / 2 : ℝ) • z)) ^ 2 +
          (m₂ n (t, ξ - (1 / 2 : ℝ) • z) - m₂ n (t, ξ + (1 / 2 : ℝ) • z)) ^ 2) / 2 := by
      have e₁ := hsum n (t, ξ - (1 / 2 : ℝ) • z)
      have e₂ := hsum n (t, ξ + (1 / 2 : ℝ) • z)
      simp only [μ]
      linarith only [e₁, e₂]
    rw [he, hv, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (haW n t z ξ) (by positivity)
  have hW₀ (z : Space) : 0 ≤ W z := (norm_nonneg _).trans (haW 0 t₀ z 0)
  have hsq {x y e : ℝ} (h : |x - y| ≤ e) : (x - y) ^ 2 ≤ e ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hone {x y : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) : |x - y| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  have h := tendsto_vanishClosePositivePair_sub (τ := τ) (a := a) (b := fun n ↦ b m₁ n + b m₂ n)
    (C := 1) ha (fun n ↦ (hbm hm₁ n).add (hbm hm₂ n)) hW zero_le_one haW
    (fun n t z ξ ↦ (hdiff n t z ξ).trans (mul_le_mul_of_nonneg_right (by
      linarith [hsq (hone (h₁ n (t, ξ - (1 / 2 : ℝ) • z)) (h₁ n (t, ξ + (1 / 2 : ℝ) • z))),
        hsq (hone (h₂ n (t, ξ - (1 / 2 : ℝ) • z)) (h₂ n (t, ξ + (1 / 2 : ℝ) • z)))]) (hW₀ z)))
    (fun R e he ↦ by
      filter_upwards [hs R (min e 1) (lt_min he one_pos)] with n hn t z ξ hz
      refine (hdiff n t z ξ).trans (mul_le_mul_of_nonneg_right ?_ (hW₀ z))
      have hzz : ‖(ξ - (1 / 2 : ℝ) • z) - (ξ + (1 / 2 : ℝ) • z)‖ ≤ R := by
        rw [show (ξ - (1 / 2 : ℝ) • z) - (ξ + (1 / 2 : ℝ) • z) = -z by module, norm_neg]
        exact hz
      obtain ⟨e₁, e₂⟩ := hn t _ _ hzz
      have hm₀ : 0 ≤ min e 1 := (lt_min he one_pos).le
      have hme : min e 1 ^ 2 ≤ e := by
        rw [sq]
        exact (mul_le_of_le_one_left hm₀ (min_le_right _ _)).trans (min_le_left _ _)
      linarith [hsq e₁, hsq e₂]) hu hu₂ hM t₀
  refine h.congr fun n ↦ ?_
  rw [vanishClosePositivePair_add (hbm hm₁ n) (hbm hm₂ n) (hu n) (hu₂ n) hW hW (hbW h₁ n)
    (hbW h₂ n), vanishClosePositivePair_smul, vanishClosePositivePair_smul]

end Kernel

section Cutoff

private theorem abs_sqrt_sub_sqrt_le_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |√a - √b| ≤ √|a - b| := by
  apply Real.abs_le_sqrt
  have h₁ := Real.sqrt_nonneg a
  have h₂ := Real.sqrt_nonneg b
  have he : a - b = (√a - √b) * (√a + √b) := by
    linear_combination Real.sq_sqrt hb - Real.sq_sqrt ha
  rw [he, abs_mul, abs_of_nonneg (add_nonneg h₁ h₂), ← sq_abs, sq]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [abs_le]
  constructor <;> linarith

/-- A cutoff in the slow frequency `H ⟨ξ⟩` and its complement vary slowly over bounded shifts. -/
private theorem vanishClosePositive_cutoff_modulus {c : ℝ → ℝ} {L : ℝ≥0} (hL : LipschitzWith L c)
    (hc : ∀ x, c x ∈ Icc (0 : ℝ) 1) {G : ℕ → ℝ → ℝ} {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0))
    (hG : ∀ n t, G n t ∈ Icc 0 (h n)) (R : ℝ) {e : ℝ} (he : 0 < e) :
    ∀ᶠ n in atTop, ∀ t (x y : Space), ‖x - y‖ ≤ R →
      |c (G n t * japaneseBracket x) - c (G n t * japaneseBracket y)| ≤ e ∧
      |√(1 - c (G n t * japaneseBracket x) ^ 2) - √(1 - c (G n t * japaneseBracket y) ^ 2)| ≤ e := by
  let e' := min e (e ^ 2 / 2)
  have he' : 0 < e' := lt_min he (by positivity)
  have hlim : Tendsto (fun n ↦ (L : ℝ) * (h n * |R|)) atTop (𝓝 0) := by
    simpa only [zero_mul, mul_zero] using (hh.mul_const |R|).const_mul (L : ℝ)
  filter_upwards [hlim.eventually (eventually_le_nhds he')] with n hn t x y hxy
  have hcx := hc (G n t * japaneseBracket x)
  have hcy := hc (G n t * japaneseBracket y)
  have h₁ : |c (G n t * japaneseBracket x) - c (G n t * japaneseBracket y)| ≤ e' := by
    refine le_trans ?_ hn
    have h := hL.dist_le_mul (G n t * japaneseBracket x) (G n t * japaneseBracket y)
    rw [Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul, abs_of_nonneg (hG n t).1] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ L.coe_nonneg)
    have hJ := lipschitzWith_japaneseBracket.dist_le_mul x y
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm] at hJ
    exact mul_le_mul (hG n t).2 (hJ.trans (hxy.trans (le_abs_self R))) (abs_nonneg _)
      ((hG n t).1.trans (hG n t).2)
  refine ⟨h₁.trans (min_le_left _ _), ?_⟩
  have hpos {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) : 0 ≤ 1 - a ^ 2 :=
    sub_nonneg.mpr (pow_le_one₀ ha.1 ha.2)
  refine (abs_sqrt_sub_sqrt_le_sqrt (hpos hcx) (hpos hcy)).trans ?_
  rw [Real.sqrt_le_left he.le]
  set a := c (G n t * japaneseBracket x)
  set b := c (G n t * japaneseBracket y)
  have hfac : (1 - a ^ 2) - (1 - b ^ 2) = -((a - b) * (a + b)) := by ring
  rw [hfac, abs_neg, abs_mul, abs_of_nonneg (add_nonneg hcx.1 hcy.1)]
  calc
    |a - b| * (a + b) ≤ e' * 2 :=
      mul_le_mul h₁ (by linarith [hcx.2, hcy.2]) (add_nonneg hcx.1 hcy.1) he'.le
    _ ≤ e ^ 2 := by linarith [min_le_right e (e ^ 2 / 2)]

variable {outer : ℝ}

/-- Domination of finite measures on the carrier is detected by smooth ambient tests which are
nonnegative on the carrier. -/
private theorem vanishClosePositive_measure_le_of_tests {μ ν : Measure (Carrier outer)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ q : WeylTestAmbient → ℝ, ContDiff ℝ ∞ q → (∀ x : Carrier outer, 0 ≤ q x) →
      (∫ x : Carrier outer, q x ∂μ) ≤ ∫ x : Carrier outer, q x ∂ν) : μ ≤ ν := by
  have hcont (f : C(Carrier outer, ℝ)) (hf : ∀ x, 0 ≤ f x) : (∫ x, f x ∂μ) ≤ ∫ x, f x ∂ν := by
    let i := polynomialJetRestriction weylTestCoordinates
      (Subset.rfl : (Carrier outer) ⊆ Carrier outer) 0
    have hi : DenseRange i := denseRange_weylPolynomialRestriction Subset.rfl 0
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let N := ν.real univ + 1
    have hN : 0 < N := add_pos_of_nonneg_of_pos measureReal_nonneg one_pos
    let d := ε / (2 * N)
    have hd : 0 < d := by positivity
    obtain ⟨v, hv⟩ := hi.exists_dist_lt (f + ContinuousMap.const _ d) hd
    have hvx (x : Carrier outer) : |f x + d - i v x| ≤ d := by
      have := (ContinuousMap.dist_apply_le_dist (f := f + ContinuousMap.const _ d) (g := i v) x).trans
        hv.le
      rwa [Real.dist_eq] at this
    let q := ambientPolynomial weylTestCoordinates
      (polynomialJetRepresentative weylTestCoordinates (Carrier outer) 0 v)
    have hq (x : Carrier outer) : q x = i v x :=
      (polynomialJetRestriction_apply weylTestCoordinates Subset.rfl 0 v x).symm
    have hle := h q (contDiff_ambientPolynomial _ _) fun x ↦ by
      rw [hq]
      linarith [(abs_le.mp (hvx x)).2, hf x]
    simp only [hq] at hle
    calc
      (∫ x, f x ∂μ) ≤ ∫ x, i v x ∂μ :=
        integral_mono (integrable_test f) (integrable_test (i v))
          fun x ↦ by linarith [(abs_le.mp (hvx x)).2]
      _ ≤ ∫ x, i v x ∂ν := hle
      _ ≤ ∫ x, (f x + 2 * d) ∂ν := integral_mono (integrable_test (i v))
          ((integrable_test f).add (integrable_const _))
          fun x ↦ by
            change i v x ≤ f x + 2 * d
            linarith [(abs_le.mp (hvx x)).1]
      _ = (∫ x, f x ∂ν) + ν.real univ * (2 * d) := by
        rw [integral_add (integrable_test f) (integrable_const _), integral_const, smul_eq_mul]
      _ ≤ (∫ x, f x ∂ν) + ε := by
        have he : N * (2 * d) = ε := by simp only [d]; field_simp
        have : ν.real univ * (2 * d) ≤ N * (2 * d) :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
        linarith
  have hclosed (F : Set (Carrier outer)) (hF : IsClosed F) : μ F ≤ ν F := by
    let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
    have hδ (n : ℕ) : 0 < δ n := by positivity
    let g (n : ℕ) : C(Carrier outer, ℝ) := ⟨fun x ↦ (thickenedIndicator (hδ n) F x : ℝ),
      NNReal.continuous_coe.comp (thickenedIndicator (hδ n) F).continuous⟩
    have hl (m : Measure (Carrier outer)) [IsFiniteMeasure m] :
        Tendsto (fun n ↦ ∫ x, g n x ∂m) atTop (𝓝 (m.real F)) := by
      rw [← integral_indicator_one hF.measurableSet]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ 1)
        (fun n ↦ (g n).continuous.aestronglyMeasurable) (integrable_const _)
        (fun n ↦ .of_forall fun x ↦ ?_) (.of_forall fun x ↦ ?_)
      · change ‖(thickenedIndicator (hδ n) F x : ℝ)‖ ≤ 1
        rw [Real.norm_of_nonneg NNReal.zero_le_coe]
        exact NNReal.coe_le_one.mpr (thickenedIndicator_le_one (hδ n) F x)
      · have ht := tendsto_pi_nhds.mp (thickenedIndicator_tendsto_indicator_closure hδ
          tendsto_one_div_add_atTop_nhds_zero_nat F) x
        rw [hF.closure_eq] at ht
        have ht' := (NNReal.continuous_coe.tendsto _).comp ht
        refine ht'.trans_eq ?_
        by_cases hx : x ∈ F <;> simp [hx]
    have hr := le_of_tendsto_of_tendsto' (hl μ) (hl ν) fun n ↦
      hcont (g n) fun x ↦ NNReal.zero_le_coe
    exact (ENNReal.toReal_le_toReal (measure_ne_top μ F) (measure_ne_top ν F)).mp hr
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [hs.measure_eq_iSup_isClosed_of_ne_top (measure_ne_top μ s)]
  exact iSup_le fun K ↦ iSup_le fun hK ↦ iSup_le fun hKc ↦ (hclosed K hKc).trans (measure_mono hK)

variable (ho : 0 < outer) {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {κ : ℝ}

/-- Section 8.5: a cutoff in the slow frequency `H ⟨ξ⟩` decreases the diagonal limit measure. The
scale of the cutoff may differ from the scale of the slots, and it need only tend to zero uniformly
in time. -/
theorem vanishClosePositive_measure_le (hκ : 0 < κ) (hB : ContDiff ℝ ∞ B)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (B (p, y) x))
    {phase : ℕ → ℝ → WeylPhaseAmbient} (hp : ∀ n, Measurable (phase n))
    (hpA : ∀ n a, phase n a ∈ weylPhaseTorus)
    {H N : ℕ → ℝ → ℝ} (hHm : ∀ n, Measurable (H n)) (hH : ∀ n a, 0 ≤ H n a)
    (hNm : ∀ n, Measurable (N n)) (hN : ∀ n a, 0 < N n a)
    {c : ℝ → ℝ} {L : ℝ≥0} (hL : LipschitzWith L c) (hc : ∀ x, c x ∈ Icc (0 : ℝ) 1)
    {G : ℕ → ℝ → ℝ} (hGm : ∀ n, Measurable (G n)) {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0))
    (hG : ∀ n t, G n t ∈ Icc 0 (h n)) {Y Y' : ℕ → ST → ℂ} (hY' : ∀ n, Measurable (Y' n))
    (hfree : free_of_bounded_frequencies ((volume : Measure ℝ).prod volume) Y')
    (hY : ∀ n (x : ST), Y n x = c (G n x.1 * japaneseBracket x.2) • Y' n x)
    {μ μ' : Measure (Carrier outer)} [IsFiniteMeasure μ] [IsFiniteMeasure μ']
    (hlim : ∀ {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
      Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) B
        (graphSourceCutoff ho (lt_add_one outer))
        (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) q (phase n) (H n) (N n) (Y n))
        atTop (𝓝 (∫ x : Carrier outer, q x ∂μ)))
    (hlim' : ∀ {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
      Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) B
        (graphSourceCutoff ho (lt_add_one outer))
        (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) q (phase n) (H n) (N n) (Y' n))
        atTop (𝓝 (∫ x : Carrier outer, q x ∂μ'))) : μ ≤ μ' := by
  let χ := graphSourceCutoff ho (lt_add_one outer)
  let ρ := fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x
  obtain ⟨hχs, -, hχK, hχb, -⟩ := graph_source_cutoff_spec ho (lt_add_one outer)
  obtain ⟨hρs, -, hρK, hρb, hρ₁⟩ :=
    graph_source_cutoff_spec (zero_lt_one : (0 : ℝ) < 1) one_lt_two
  have hρs' : ContDiff ℝ ∞ ρ := contDiff_const.sub hρs
  have hρb' (x : Space) : |ρ x| ≤ 1 := by
    have hx := hρb x
    change |1 - graphSourceCutoff zero_lt_one one_lt_two x| ≤ 1
    rw [abs_of_nonneg (sub_nonneg.mpr hx.2)]
    exact sub_le_self 1 hx.1
  have hlo (x : Space) (hx : ‖x‖ < 1) : ρ x = 0 := by
    change 1 - graphSourceCutoff zero_lt_one one_lt_two x = 0
    rw [hρ₁ x (mem_closedBall_zero_iff.mpr hx.le), sub_self]
  have hhi (x : Space) (hx : 2 ≤ ‖x‖) : ρ x = 1 := by
    change 1 - graphSourceCutoff zero_lt_one one_lt_two x = 1
    have hx' : x ∉ tsupport (graphSourceCutoff zero_lt_one one_lt_two) :=
      fun hy ↦ (not_lt_of_ge hx) (mem_ball_zero_iff.mp (hρK hy))
    rw [image_eq_zero_of_notMem_tsupport hx', sub_zero]
  have hχK' : tsupport χ ⊆ closedBall 0 (outer + 1) := hχK.trans ball_subset_closedBall
  have hK := isCompact_closedBall (0 : Space) (outer + 1)
  let m₁ (n : ℕ) (x : ST) : ℝ := c (G n x.1 * japaneseBracket x.2)
  let m₂ (n : ℕ) (x : ST) : ℝ := √(1 - m₁ n x ^ 2)
  have hm₁ (n : ℕ) : Measurable (m₁ n) := hL.continuous.measurable.comp
    (((hGm n).comp measurable_fst).mul
      (lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd))
  have hm₂ (n : ℕ) : Measurable (m₂ n) :=
    Real.continuous_sqrt.measurable.comp (measurable_const.sub ((hm₁ n).pow_const 2))
  have h₁ (n : ℕ) (x : ST) : m₁ n x ∈ Icc (0 : ℝ) 1 := hc _
  have hsub (n : ℕ) (x : ST) : 0 ≤ 1 - m₁ n x ^ 2 :=
    sub_nonneg.mpr (pow_le_one₀ (h₁ n x).1 (h₁ n x).2)
  have h₂ (n : ℕ) (x : ST) : m₂ n x ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.sqrt_nonneg _, Real.sqrt_le_one.mpr (sub_le_self 1 (sq_nonneg _))⟩
  have hsum (n : ℕ) (x : ST) : m₁ n x ^ 2 + m₂ n x ^ 2 = 1 := by
    change m₁ n x ^ 2 + √(1 - m₁ n x ^ 2) ^ 2 = 1
    rw [Real.sq_sqrt (hsub n x)]
    ring
  obtain ⟨M, hM⟩ := hfree.2.1
  refine vanishClosePositive_measure_le_of_tests fun q hq hq₀ ↦ ?_
  obtain ⟨W, hW, hWn⟩ := exists_vanishClosePositive_envelope hK hκ hEll hB hχs hχK' hq
    hρs'.continuous.measurable hρb' hp hpA hHm hH hNm hN
  have hpart := tendsto_vanishClosePositivePair_partition (τ := (volume : Measure ℝ))
    (fun n ↦ (hWn n).1) hW (fun n ↦ (hWn n).2) hm₁ hm₂ h₁ h₂ hsum
    (fun R e he ↦ vanishClosePositive_cutoff_modulus hL hc hh hG R he) hY' hfree.1 hM
  have hYe (n : ℕ) : Y n = fun x ↦ m₁ n x • Y' n x := funext (hY n)
  let P (n : ℕ) (u : ST → ℂ) := evaluatedWeylPairing (volume : Measure ℝ) B χ ρ q
    (phase n) (H n) (N n) u
  have hpart' : Tendsto (fun n ↦ P n (Y' n) - (P n (Y n) + P n (fun x ↦ m₂ n x • Y' n x)))
      atTop (𝓝 0) := by
    refine hpart.congr fun n ↦ ?_
    rw [hYe]
    rfl
  have hneg (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n in atTop, -ε ≤ P n (fun x ↦ m₂ n x • Y' n x) := by
    refine eventually_neg_le_evaluatedWeylPairing_of_memLp isCompact_weylPhaseTorus hK hκ hEll hB
      hχs hχK' hq hρs' hρb' one_pos hlo hhi (fun p hp y d hd k hk l hl ↦ ?_) hp hpA hHm hH hNm hN
      (fun n ↦ (hm₂ n).smul (hY' n)) (vanishClosePositive_free_smul hfree hm₂ h₂) ε hε
    change 0 ≤ χ y * q (p, y, d, k, l)
    by_cases hy : χ y = 0
    · rw [hy, zero_mul]
    · refine mul_nonneg (hχb y).1 (hq₀ ⟨(p, y, d, k, l), ?_⟩)
      exact ⟨hp, hχK' (subset_tsupport _ hy), mem_closedBall_zero_iff.mpr hd, hk, hl⟩
  have hd := (hlim' hq).sub (hlim hq)
  refine sub_nonneg.mp (ge_of_tendsto_of_forall_pos hd fun ε hε ↦ ?_)
  filter_upwards [hneg (ε / 2) (half_pos hε),
    hpart'.eventually (lt_mem_nhds (show -(ε / 2) < 0 by linarith))] with n h₃ h₄
  change -ε ≤ P n (Y' n) - P n (Y n)
  linarith
where
  /-- A limit of a sequence which is eventually above every negative number is nonnegative. -/
  ge_of_tendsto_of_forall_pos {f : ℕ → ℝ} {l : ℝ} (hf : Tendsto f atTop (𝓝 l))
      (h : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, -ε ≤ f n) : 0 ≤ l := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    linarith [ge_of_tendsto hf (h ε hε)]

/-- Lemma B.5 and Section 8.5: if `H ⟨ξ⟩ ≥ 1` on the support of a field at positive times, its
diagonal limit measure gives no mass to small magnitude slots. The slot is at least `√(min 1 κ) H
⟨ξ⟩`, and the frequencies in the support differ from the midpoint of a symbol at a smaller slot by a
shift which tends to infinity. -/
theorem vanishClosePositive_measure_slots_eq_zero (hκ : 0 < κ) (hB : ContDiff ℝ ∞ B)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y x, κ * ‖x‖ ^ 2 ≤ inner ℝ x (B (p, y) x))
    {phase : ℕ → ℝ → WeylPhaseAmbient} (hp : ∀ n, Measurable (phase n))
    (hpA : ∀ n a, phase n a ∈ weylPhaseTorus)
    {H N : ℕ → ℝ → ℝ} (hHm : ∀ n, Measurable (H n)) (hH : ∀ n a, 0 ≤ H n a)
    (hNm : ∀ n, Measurable (N n)) (hN : ∀ n a, 0 < N n a)
    {h : ℕ → ℝ} (hh : Tendsto h atTop (𝓝 0)) (hHh : ∀ n a, 0 < a → H n a ≤ h n)
    {Y : ℕ → ST → ℂ} (hYm : ∀ n, Measurable (Y n))
    (hfree : free_of_bounded_frequencies ((volume : Measure ℝ).prod volume) Y)
    (hY : ∀ n (x : ST), Y n x ≠ 0 → 0 < x.1 ∧ 1 ≤ H n x.1 * japaneseBracket x.2)
    {μ : Measure (Carrier outer)} [IsFiniteMeasure μ]
    (hlim : ∀ {q : WeylTestAmbient → ℝ}, ContDiff ℝ ∞ q →
      Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) B
        (graphSourceCutoff ho (lt_add_one outer))
        (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) q (phase n) (H n) (N n) (Y n))
        atTop (𝓝 (∫ x : Carrier outer, q x ∂μ)))
    {a : ℝ} (ha : a < 1) (haκ : a / (1 - a) < √(min 1 κ) / 2) :
    μ {x : Carrier outer | x.val.2.2.2.1 < a} = 0 := by
  let χ := graphSourceCutoff ho (lt_add_one outer)
  let ρ := fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x
  obtain ⟨hχs, -, hχK, -, -⟩ := graph_source_cutoff_spec ho (lt_add_one outer)
  obtain ⟨hρs, -, -, hρb, -⟩ := graph_source_cutoff_spec (zero_lt_one : (0 : ℝ) < 1) one_lt_two
  have hρm : Measurable ρ := (continuous_const.sub hρs.continuous).measurable
  have hρb' (x : Space) : |ρ x| ≤ 1 := by
    have hx := hρb x
    change |1 - graphSourceCutoff zero_lt_one one_lt_two x| ≤ 1
    rw [abs_of_nonneg (sub_nonneg.mpr hx.2)]
    exact sub_le_self 1 hx.1
  have hχK' : tsupport χ ⊆ closedBall 0 (outer + 1) := hχK.trans ball_subset_closedBall
  have hK := isCompact_closedBall (0 : Space) (outer + 1)
  obtain ⟨M, hM⟩ := hfree.2.1
  let q (x : WeylTestAmbient) : ℝ := expNegInvGlue (a - x.2.2.2.1)
  have hq : ContDiff ℝ ∞ q := expNegInvGlue.contDiff.comp (contDiff_const.sub (by fun_prop))
  obtain ⟨W, hW, hWn⟩ := exists_vanishClosePositive_envelope hK hκ hEll hB hχs hχK' hq
    hρm hρb' hp hpA hHm hH hNm hN
  let A (n : ℕ) := evaluatedWeylJointAmplitude B χ ρ q (phase n) (H n) (N n)
  -- the amplitude vanishes when the midpoint frequency is not small
  have hA (n : ℕ) (t : ℝ) (z ξ : Space) (hξ : 1 / 2 ≤ H n t * japaneseBracket ξ) :
      A n (t, z, ξ) = 0 := by
    have hf : (compactWeylTestWithDirection B (fun y ↦ (χ y : ℂ)) (fun ξ ↦ (ρ ξ : ℂ) ^ 2)
        (fun r ↦ (q r : ℂ)) (phase n t) (H n t) (N n t) ξ) = fun _ ↦ 0 := by
      funext y
      have hell := hEll (phase n t) (hpA n t) y ξ
      let k := H n t * √(1 + ⟪ξ, B (phase n t, y) ξ⟫_ℝ)
      have hmin : 0 ≤ min 1 κ := le_min zero_le_one hκ.le
      have hk : √(min 1 κ) / 2 ≤ k := by
        have hsq : √(min 1 κ) * japaneseBracket ξ ≤ √(1 + ⟪ξ, B (phase n t, y) ξ⟫_ℝ) := by
          rw [japaneseBracket, ← Real.sqrt_mul hmin]
          refine Real.sqrt_le_sqrt ?_
          rw [mul_add, mul_one]
          exact add_le_add (min_le_left _ _)
            ((mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)).trans hell)
        calc
          √(min 1 κ) / 2 = √(min 1 κ) * (1 / 2) := by ring
          _ ≤ √(min 1 κ) * (H n t * japaneseBracket ξ) :=
            mul_le_mul_of_nonneg_left hξ (Real.sqrt_nonneg _)
          _ = H n t * (√(min 1 κ) * japaneseBracket ξ) := by ring
          _ ≤ k := mul_le_mul_of_nonneg_left hsq (hH n t)
      have hk₀ : 0 ≤ k := (by positivity : 0 ≤ √(min 1 κ) / 2).trans hk
      have hslot : a ≤ k / (1 + k) := by
        rw [le_div_iff₀ (by linarith)]
        have h' := (div_lt_iff₀ (sub_pos.mpr ha)).mp (haκ.trans_le hk)
        linarith
      have hq₀ : q (phase n t, y, ‖ξ‖⁻¹ • ξ, twoScaleCoordinates k (N n t)) = 0 :=
        expNegInvGlue.zero_of_nonpos (sub_nonpos.mpr hslot)
      simp only [compactWeylTestWithDirection, compactWeylTest]
      change (ρ ξ : ℂ) ^ 2 * ((χ y : ℂ) *
        ((q (phase n t, y, ‖ξ‖⁻¹ • ξ, twoScaleCoordinates k (N n t)) : ℝ) : ℂ)) = 0
      rw [hq₀, Complex.ofReal_zero, mul_zero, mul_zero]
    change 𝓕 (compactWeylTestWithDirection B (fun y ↦ (χ y : ℂ)) (fun ξ ↦ (ρ ξ : ℂ) ^ 2)
      (fun r ↦ (q r : ℂ)) (phase n t) (H n t) (N n t) ξ) z = 0
    rw [hf, Real.fourier_eq]
    simp
  let Ω (n : ℕ) : Set ST := {x | 0 < x.1 ∧ 1 ≤ H n x.1 * japaneseBracket x.2}
  have hΩ (n : ℕ) : MeasurableSet (Ω n) :=
    (measurableSet_lt measurable_const measurable_fst).inter (measurableSet_le measurable_const
      (((hHm n).comp measurable_fst).mul
        (lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd)))
  let m (n : ℕ) : ST → ℝ := (Ω n).indicator 1
  have hmm (n : ℕ) : Measurable (m n) := measurable_one.indicator (hΩ n)
  have hmb (n : ℕ) (x : ST) : m n x ∈ Icc (0 : ℝ) 1 := by
    by_cases hx : x ∈ Ω n <;> simp [m, hx]
  have hYe (n : ℕ) : Y n = fun x ↦ m n x • Y n x := by
    funext x
    by_cases hx : Y n x = 0
    · rw [hx, smul_zero]
    · have hxΩ : x ∈ Ω n := hY n x hx
      simp [m, hxΩ]
  let b (n : ℕ) (w : ℝ × Space × Space) : ℂ := ((m n (w.1, w.2.2 - (1 / 2 : ℝ) • w.2.1) *
    m n (w.1, w.2.2 + (1 / 2 : ℝ) • w.2.1) : ℝ) : ℂ) * A n w
  have hbm (n : ℕ) : Measurable (b n) :=
    (Complex.measurable_ofReal.comp (((hmm n).comp (measurable_fst.prodMk (measurable_snd.snd.sub
      (measurable_snd.fst.const_smul (1 / 2 : ℝ))))).mul
      ((hmm n).comp (measurable_fst.prodMk (measurable_snd.snd.add
        (measurable_snd.fst.const_smul (1 / 2 : ℝ))))))).mul (hWn n).1
  have hbW (n : ℕ) (t : ℝ) (z ξ : Space) : ‖b n (t, z, ξ)‖ ≤ W z := by
    change ‖((m n (t, ξ - (1 / 2 : ℝ) • z) * m n (t, ξ + (1 / 2 : ℝ) • z) : ℝ) : ℂ) *
      A n (t, z, ξ)‖ ≤ W z
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (hmb n _).1 (hmb n _).1)]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      ((mul_le_of_le_one_left (hmb n _).1 (hmb n _).2).trans (hmb n _).2)).trans
        ((hWn n).2 t z ξ)
  have hW₀ (z : Space) : 0 ≤ W z := (norm_nonneg _).trans (hbW 0 0 z 0)
  -- the localized amplitude is supported at shifts of size at least the inverse scale
  have hb₀ (R : ℝ) : ∀ᶠ n in atTop, ∀ t (z ξ : Space), ‖z‖ ≤ R → b n (t, z, ξ) = 0 := by
    have hlim : Tendsto (fun n ↦ h n * |R|) atTop (𝓝 0) := by
      simpa only [zero_mul] using hh.mul_const |R|
    filter_upwards [hlim.eventually_lt_const one_pos] with n hn t z ξ hz
    change ((m n (t, ξ - (1 / 2 : ℝ) • z) * m n (t, ξ + (1 / 2 : ℝ) • z) : ℝ) : ℂ) *
      A n (t, z, ξ) = 0
    by_cases hx : (t, ξ + (1 / 2 : ℝ) • z) ∈ Ω n
    · rw [hA n t z ξ, mul_zero]
      have hJ := lipschitzWith_japaneseBracket.dist_le_mul (ξ + (1 / 2 : ℝ) • z) ξ
      rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hJ
      have hJ' := (le_abs_self _).trans hJ
      have h₁ : 1 ≤ H n t * japaneseBracket (ξ + (1 / 2 : ℝ) • z) := hx.2
      have h₂ : H n t * japaneseBracket (ξ + (1 / 2 : ℝ) • z) ≤
          H n t * (japaneseBracket ξ + 1 / 2 * ‖z‖) :=
        mul_le_mul_of_nonneg_left (by linarith) (hH n t)
      have h₃ : H n t * ‖z‖ ≤ h n * |R| :=
        mul_le_mul (hHh n t hx.1) (hz.trans (le_abs_self R)) (norm_nonneg _)
          ((hH n t).trans (hHh n t hx.1))
      rw [mul_add] at h₂
      linarith
    · have : m n (t, ξ + (1 / 2 : ℝ) • z) = 0 := indicator_of_notMem hx _
      rw [this, mul_zero, Complex.ofReal_zero, zero_mul]
  have hzero := tendsto_vanishClosePositivePair_sub (τ := (volume : Measure ℝ)) (a := b)
    (b := fun _ _ ↦ 0) (C := 1) hbm (fun _ ↦ measurable_const) hW zero_le_one hbW
    (fun n t z ξ ↦ by simpa only [Pi.sub_apply, sub_zero, one_mul] using hbW n t z ξ)
    (fun R e he ↦ by
      filter_upwards [hb₀ R] with n hn t z ξ hz
      rw [Pi.sub_apply, hn t z ξ hz, sub_zero, norm_zero]
      exact mul_nonneg he.le (hW₀ z)) hYm hfree.1 hM 0
  have hpair : Tendsto (fun n ↦ evaluatedWeylPairing (volume : Measure ℝ) B χ ρ q
      (phase n) (H n) (N n) (Y n)) atTop (𝓝 0) := by
    refine hzero.congr fun n ↦ ?_
    have h₀ : vanishClosePositivePair (volume : Measure ℝ) (fun _ ↦ 0) (Y n) = 0 := by
      simp [vanishClosePositivePair, timeWeylShiftIntegral, weylShiftIntegral]
    rw [h₀, sub_zero, ← vanishClosePositivePair_smul, ← hYe n]
    rfl
  have hint : (∫ x : Carrier outer, q x ∂μ) = 0 := tendsto_nhds_unique (hlim hq) hpair
  have hqc : Integrable (fun x : Carrier outer ↦ q x) μ :=
    (hq.continuous.comp continuous_subtypeVal).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hae := (integral_eq_zero_iff_of_nonneg (f := fun x : Carrier outer ↦ q x)
    (fun x ↦ expNegInvGlue.nonneg _) hqc).mp hint
  refine measure_mono_null (fun x hx ↦ ?_) (ae_iff.mp hae)
  exact (expNegInvGlue.pos_of_pos (sub_pos.mpr hx)).ne'

end Cutoff

end NLW
