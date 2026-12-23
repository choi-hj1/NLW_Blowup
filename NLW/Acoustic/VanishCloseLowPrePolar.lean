module

public import NLW.Acoustic.VanishCloseLowPreSymbol

import all NLW.Scalar.WeylJointExtraction
import all NLW.Scalar.WeylLpExtraction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The orthogonality pairings of the two low fields

Step 1 of the proof of Lemma 8.11: in the limit the diagonal pairings do not depend on the fast
angle and all cross pairings vanish. The polarized pairings of `VanishCloseLowPrelimit` are written
with the sesquilinear pairings `∫ θⁿ ⟨Op(q) U, V⟩` of the two fields, which are the quantities
integrated by parts in time.

* `evaluatedFastWeylPairing_mul`: a function of the fast angle leaves the spatial operator.
* `sum_evaluatedFastWeylPairing_cross`: the polarized cross pairing.
* `vanishCloseLowPrelimit_diagonal`, `vanishCloseLowPrelimit_cross`: the two orthogonality groups
  follow from the decay of the sesquilinear pairings.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff FourierTransform InnerProductSpace Topology

namespace NLW

local notation "Ray" => (Fin 11 → ℝ)
local notation "ST" => ℝ × Space

section General

variable {T : Type*} [MeasurableSpace T] {τ : Measure T}
  {B : WeylPhaseAmbient × Space → Space →L[ℝ] Space} {χ ρ : Space → ℝ}
  {q : WeylTestAmbient → ℝ} {θ : T → Circle} {p : T → WeylPhaseAmbient} {H N : T → ℝ}

/-- A real function of the fast angle, of any sign, multiplies the density of the slow pairing. -/
theorem evaluatedFastWeylPairing_mul (a : Circle → ℝ) (u : T × Space → ℂ) :
    evaluatedFastWeylPairing τ B χ ρ (fun x ↦ a x.1 * q x.2) θ p H N u =
      (∫ x, (a (θ x.1) : ℂ) * (timeWeylShiftIntegral volume
        (evaluatedWeylJointAmplitude B χ ρ q p H N) u x * conj (u x)) ∂(τ.prod volume)).re := by
  unfold evaluatedFastWeylPairing evaluatedWeylPairing
  congr 1
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [← mul_assoc]
  congr 1
  unfold timeWeylShiftIntegral weylShiftIntegral
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  rw [← mul_assoc]
  congr 1
  unfold evaluatedWeylJointAmplitude compactWeylTestWithDirection compactWeylTest
    twoScaleCoordinates
  simp only [Complex.ofReal_mul, Real.fourier_eq]
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [Circle.smul_def, smul_eq_mul]
  ring

variable [SFinite τ] {r c : ℝ}

/-- The order-zero action on square-integrable fields, and its linearity almost everywhere. -/
private theorem lowPre_action (hc : 0 < c)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ closedBall 0 r)
    (hq : ContDiff ℝ ∞ q) (hρ : Measurable ρ) (hρb : ∀ ξ, |ρ ξ| ≤ 1)
    (hp : Measurable p) (hpA : ∀ s, p s ∈ weylPhaseTorus) (hHm : Measurable H) (hH : ∀ s, 0 ≤ H s)
    (hNm : Measurable N) (hN : ∀ s, 0 < N s) {u v : T × Space → ℂ} (hum : Measurable u)
    (hvm : Measurable v) (hu : MemLp u 2 (τ.prod volume)) (hv : MemLp v 2 (τ.prod volume)) :
    let V := timeWeylShiftIntegral volume (evaluatedWeylJointAmplitude B χ ρ q p H N)
    MemLp (V u) 2 (τ.prod volume) ∧ MemLp (V v) 2 (τ.prod volume) ∧
      ∀ s : ℂ, V (u + s • v) =ᵐ[τ.prod volume] fun x ↦ V u x + s * V v x := by
  intro V
  obtain ⟨ha, W, hW, hb⟩ := exists_evaluatedWeylJointAmplitude_envelope isCompact_weylPhaseTorus
    (isCompact_closedBall _ _) hc hEll hB hχ hχK hq hρ hρb hp hpA hHm hH hNm hN
  refine ⟨memLp_weyl_joint_order_zero ha hW hb hum hu, memLp_weyl_joint_order_zero ha hW hb hvm hv,
    fun s ↦ ?_⟩
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
    (measurable_timeWeylShiftIntegral ha (hum.add (hvm.const_smul s)))
    ((measurable_timeWeylShiftIntegral ha hum).add
      ((measurable_timeWeylShiftIntegral ha hvm).const_mul s)))).2
  filter_upwards [memLp_weyl_slices hu, memLp_weyl_slices hv] with t ht ht'
  have hm : Measurable (Function.uncurry
      (fun z ξ ↦ evaluatedWeylJointAmplitude B χ ρ q p H N (t, z, ξ))) :=
    ha.comp (measurable_const.prodMk measurable_id)
  filter_upwards [(slice_weyl_order_zero hm hW (hb t) ht).1,
    (slice_weyl_order_zero hm hW (hb t) ht').1] with ξ hξ hξ'
  simp only [timeWeylShiftIntegral, weylShiftIntegral, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [mul_add, mul_left_comm (_ : ℂ) s]
  rw [integral_add hξ (hξ'.const_mul s), integral_const_mul]

private theorem lowPre_cross_algebra (a A D x y : ℂ) :
    ((vanishCloseLowCross 0 * a).re : ℂ) * (A * conj x) +
      ((vanishCloseLowCross 1 * a).re : ℂ) * (D * conj y) +
      ((vanishCloseLowCross 2 * a).re : ℂ) * ((A + 1 * D) * conj (x + y)) +
      ((vanishCloseLowCross 3 * a).re : ℂ) * ((A + -Complex.I * D) * conj (x + -Complex.I * y)) =
    1 / 2 * (a * (A * conj y)) + 1 / 2 * (conj a * (D * conj x)) := by
  have h₀ : (vanishCloseLowCross 0 * a).re = (-a.re - a.im) / 2 := by
    simp [vanishCloseLowCross, Complex.mul_re]
    ring
  have h₁: (vanishCloseLowCross 1 * a).re = (-a.re - a.im) / 2 := h₀
  have h₂ : (vanishCloseLowCross 2 * a).re = a.re / 2 := by
    simp [vanishCloseLowCross, Complex.mul_re]
    ring
  have h₃ : (vanishCloseLowCross 3 * a).re = a.im / 2 := by
    simp [vanishCloseLowCross, Complex.mul_re]
    ring
  have ha : a = (a.re : ℂ) + a.im * Complex.I := (Complex.re_add_im a).symm
  have ha' : conj a = (a.re : ℂ) - a.im * Complex.I := by
    conv_lhs => rw [ha]
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [h₀, h₁, h₂, h₃, ha']
  simp only [map_add, map_mul, map_neg, Complex.conj_I, neg_neg]
  push_cast
  linear_combination (-(a.im / 2 : ℂ) * D * conj y) * Complex.I_sq -
    1 / 2 * (A * conj y) * ha

/-- The polarized cross pairing of a complex function of the fast angle times a slow symbol, in
terms of the two sesquilinear pairings. -/
theorem sum_evaluatedFastWeylPairing_cross (hc : 0 < c)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ closedBall 0 r)
    (hq : ContDiff ℝ ∞ q) (hρ : Measurable ρ) (hρb : ∀ ξ, |ρ ξ| ≤ 1) (hθ : Measurable θ)
    (hp : Measurable p) (hpA : ∀ s, p s ∈ weylPhaseTorus) (hHm : Measurable H) (hH : ∀ s, 0 ≤ H s)
    (hNm : Measurable N) (hN : ∀ s, 0 < N s) {u v : T × Space → ℂ} (hum : Measurable u)
    (hvm : Measurable v) (hu : MemLp u 2 (τ.prod volume)) (hv : MemLp v 2 (τ.prod volume))
    (a : C(Circle, ℂ)) :
    let V := timeWeylShiftIntegral volume (evaluatedWeylJointAmplitude B χ ρ q p H N)
    ∑ j, evaluatedFastWeylPairing τ B χ ρ (fun x ↦ (vanishCloseLowCross j * a x.1).re * q x.2)
        θ p H N (weylLpPolarization u v j) =
      1 / 2 * (∫ x, a (θ x.1) * (V u x * conj (v x)) ∂(τ.prod volume)).re +
        1 / 2 * (∫ x, conj (a (θ x.1)) * (V v x * conj (u x)) ∂(τ.prod volume)).re := by
  intro V
  obtain ⟨hVu, hVv, hlin⟩ := lowPre_action (τ := τ) hc hEll hB hχ hχK hq hρ hρb hp hpA hHm hH hNm hN
    hum hvm hu hv
  have hbdd (b : C(Circle, ℂ)) {G : T × Space → ℂ} (hG : Integrable G (τ.prod volume)) :
      Integrable (fun x ↦ b (θ x.1) * G x) (τ.prod volume) :=
    hG.bdd_mul (c := ‖b‖) (b.continuous.measurable.comp
      (hθ.comp measurable_fst)).aestronglyMeasurable (.of_forall fun x ↦ b.norm_coe_le_norm _)
  have hpol (j : Fin 4) : MemLp (weylLpPolarization u v j) 2 (τ.prod volume) ∧
      MemLp (V (weylLpPolarization u v j)) 2 (τ.prod volume) := by
    have hm : Measurable (weylLpPolarization u v j) := by
      fin_cases j
      · exact hum
      · exact hvm
      · exact hum.add hvm
      · exact hum.add (hvm.const_smul (-Complex.I))
    have hm₂ : MemLp (weylLpPolarization u v j) 2 (τ.prod volume) := by
      fin_cases j
      · exact hu
      · exact hv
      · exact hu.add hv
      · exact hu.add (hv.const_smul (-Complex.I))
    exact ⟨hm₂, (lowPre_action (τ := τ) hc hEll hB hχ hχK hq hρ hρb hp hpA hHm hH hNm hN
      hm hm hm₂ hm₂).1⟩
  let e (j : Fin 4) : C(Circle, ℂ) := ⟨fun z ↦ ((vanishCloseLowCross j * a z).re : ℂ), by fun_prop⟩
  let G (j : Fin 4) (x : T × Space) : ℂ :=
    V (weylLpPolarization u v j) x * conj (weylLpPolarization u v j x)
  have hG (j : Fin 4) : Integrable (G j) (τ.prod volume) :=
    (hpol j).2.integrable_mul (memLp_joint_conj (hpol j).1)
  have huv : Integrable (fun x ↦ V u x * conj (v x)) (τ.prod volume) :=
    hVu.integrable_mul (memLp_joint_conj hv)
  have hvu : Integrable (fun x ↦ V v x * conj (u x)) (τ.prod volume) :=
    hVv.integrable_mul (memLp_joint_conj hu)
  let a' : C(Circle, ℂ) := ⟨fun z ↦ conj (a z), by fun_prop⟩
  have he : (fun x : T × Space ↦ ∑ j, e j (θ x.1) * G j x) =ᵐ[τ.prod volume] fun x ↦
      1 / 2 * (a (θ x.1) * (V u x * conj (v x))) + 1 / 2 * (a' (θ x.1) * (V v x * conj (u x))) := by
    have h₂ : weylLpPolarization u v 2 = u + (1 : ℂ) • v := by
      rw [one_smul]
      rfl
    filter_upwards [hlin 1, hlin (-Complex.I)] with x h₁ h₃
    rw [Fin.sum_univ_four]
    have e₂ : G 2 x = (V u x + 1 * V v x) * conj (u x + v x) := by
      change V (weylLpPolarization u v 2) x * conj (u x + v x) = _
      rw [h₂]
      exact congrArg (· * conj (u x + v x)) h₁
    have e₃ : G 3 x = (V u x + -Complex.I * V v x) * conj (u x + -Complex.I * v x) := by
      change V (u + (-Complex.I) • v) x * conj (u x + -Complex.I * v x) = _
      exact congrArg (· * conj (u x + -Complex.I * v x)) h₃
    rw [e₂, e₃]
    exact lowPre_cross_algebra (a (θ x.1)) (V u x) (V v x) (u x) (v x)
  have hs : ∑ j, evaluatedFastWeylPairing τ B χ ρ
      (fun x ↦ (vanishCloseLowCross j * a x.1).re * q x.2) θ p H N (weylLpPolarization u v j) =
      (∫ x, ∑ j, e j (θ x.1) * G j x ∂(τ.prod volume)).re := by
    rw [integral_finsetSum _ fun j _ ↦ hbdd (e j) (hG j), Complex.re_sum]
    exact Finset.sum_congr rfl fun j _ ↦
      evaluatedFastWeylPairing_mul (fun z ↦ (vanishCloseLowCross j * a z).re) _
  rw [hs, integral_congr_ae he, integral_add ((hbdd a huv).const_mul _) ((hbdd a' hvu).const_mul _),
    integral_const_mul, integral_const_mul, Complex.add_re]
  have hhalf (Z : ℂ) : (1 / 2 * Z).re = 1 / 2 * Z.re := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  rw [hhalf, hhalf]
  rfl

end General

section Fields

variable {outer : ℝ} (ho : 0 < outer) (B : WeylPhaseAmbient × Space → Space →L[ℝ] Space)
  (phase : ℕ → ℝ → WeylPhaseAmbient) (H : ℕ → ℝ → ℝ) (θ : ℕ → ℝ → Circle)

/-- The pairing `∫ θⁿ ⟨Op(q) U, V⟩` of two fields, with the cutoffs of the extraction. -/
@[expose] def vanishCloseLowSesquilinear (q : WeylTestAmbient → ℝ) (n : ℤ) (U V : ℕ → ST → ℂ)
    (k : ℕ) : ℂ :=
  ∫ x, ((θ k x.1 ^ n : Circle) : ℂ) * (timeWeylShiftIntegral volume
    (evaluatedWeylJointAmplitude B (graphSourceCutoff ho (lt_add_one outer))
      (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) q (phase k) (H k)
      (fun a ↦ max 1 (Real.log (1 / H k a)))) (U k) x * conj (V k x))
    ∂((volume : Measure ℝ).prod volume)

variable {ho B phase H θ}

/-- The harmonics of `|Y_s|²`: the two modes `n` and `-n` of the sesquilinear pairing. -/
theorem vanishCloseLowPrelimit_diagonal {X Yp Ym : ℕ → ST → ℂ} (s : Bool) (n : ℤ) (z : ℂ)
    {c : ℝ} (hc : 0 < c)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ) (hB : ContDiff ℝ ∞ B)
    (hθ : ∀ k, Measurable (θ k)) (hp : ∀ k, Measurable (phase k))
    (hpA : ∀ k a, phase k a ∈ weylPhaseTorus) (hHm : ∀ k, Measurable (H k))
    (hH : ∀ k a, 0 ≤ H k a) (hYm : ∀ k, Measurable ((if s then Yp else Ym) k))
    (hY₂ : ∀ k, MemLp ((if s then Yp else Ym) k) 2 ((volume : Measure ℝ).prod volume))
    {f : Ray → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfs : tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold})
    (h :∀ m ∈ ({n, -n} : Set ℤ), Tendsto (vanishCloseLowSesquilinear ho B phase H θ
      (vanishCloseLowTest f) m (if s then Yp else Ym) (if s then Yp else Ym)) atTop (𝓝 0)) :
    VanishCloseLowPrelimit ho B phase H θ X Yp Ym
      (vanishCloseLowHarmonicReadout (Pi.single (if s then 0 else 1) z) n f) 0 := by
  refine vanishCloseLowPrelimit_harmonic_of_tendsto _ n hf hfs ?_
  let Y := if s then Yp else Ym
  obtain ⟨hχs, _, hχK, _, _⟩ := graph_source_cutoff_spec ho (lt_add_one outer)
  obtain ⟨hρs, _, _, hρb, _⟩ := graph_source_cutoff_spec (zero_lt_one : (0 : ℝ) < 1) one_lt_two
  have hi (k : ℕ) : Integrable (fun x : ST ↦ timeWeylShiftIntegral volume
      (evaluatedWeylJointAmplitude B (graphSourceCutoff ho (lt_add_one outer))
        (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) (vanishCloseLowTest f) (phase k)
        (H k) (fun a ↦ max 1 (Real.log (1 / H k a)))) (Y k) x * conj (Y k x))
      ((volume : Measure ℝ).prod volume) :=
    (lowPre_action (τ := (volume : Measure ℝ)) (r := outer + 1)
      (ρ := fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) hc hEll hB hχs
      (hχK.trans ball_subset_closedBall) (contDiff_vanishCloseLowTest hf)
      (continuous_const.sub hρs.continuous).measurable
      (fun x ↦ abs_le.mpr ⟨by linarith only [(hρb x).2], by linarith only [(hρb x).1]⟩)
      (hp k) (hpA k) (hHm k) (hH k)
      (measurable_const.max (Real.measurable_log.comp (measurable_const.div (hHm k))))
      (fun _ ↦ zero_lt_one.trans_le (le_max_left _ _)) (hYm k) (hYm k) (hY₂ k)
      (hY₂ k)).1.integrable_mul (memLp_joint_conj (hY₂ k))
  let S(m : ℤ) := vanishCloseLowSesquilinear ho B phase H θ (vanishCloseLowTest f) m Y Y
  have hlim : Tendsto (fun k ↦ (1 / 2 * (z * S n k) + 1 / 2 * (conj z * S (-n) k)).re) atTop
      (𝓝 0) := by
    have h₁ := ((h n (by simp)).const_mul z).const_mul (1 / 2 : ℂ)
    have h₂ := ((h (-n) (by simp)).const_mul (conj z)).const_mul (1 / 2 : ℂ)
    have h₀ := (Complex.continuous_re.tendsto _).comp (h₁.add h₂)
    simp only [mul_zero, add_zero, Complex.zero_re] at h₀
    exact h₀
  refine hlim.congr fun k ↦ ?_
  have hb (m : ℤ) : Integrable (fun x : ST ↦ ((θ k x.1 ^ m : Circle) : ℂ) *
      (timeWeylShiftIntegral volume
        (evaluatedWeylJointAmplitude B (graphSourceCutoff ho (lt_add_one outer))
          (fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) (vanishCloseLowTest f) (phase k)
          (H k) (fun a ↦ max 1 (Real.log (1 / H k a)))) (Y k) x * conj (Y k x)))
      ((volume : Measure ℝ).prod volume) := by
    have hc : Continuous fun y : Circle ↦ ((y ^ m : Circle) : ℂ) :=
      continuous_subtypeVal.comp (continuous_zpow m)
    exact (hi k).bdd_mul (c := 1) (hc.measurable.comp
      ((hθ k).comp measurable_fst)).aestronglyMeasurable (.of_forall fun x ↦ (Circle.norm_coe _).le)
  have h₀ (j : Fin 4) (hj : j ≠ if s then 0 else 1) : vanishCloseLowFastPairing ho B phase H θ Yp Ym
      (fun x ↦ ((Pi.single (if s then 0 else 1) z : Fin 4 → ℂ) j * ((x.1 ^ n : Circle) : ℂ)).re *
        vanishCloseLowTest f x.2) j k = 0 := by
    rw [vanishCloseLowFastPairing, evaluatedFastWeylPairing_mul
      (fun y ↦ ((Pi.single (if s then 0 else 1) z : Fin 4 → ℂ) j * ((y ^ n : Circle) : ℂ)).re)]
    simp only [Pi.single_eq_of_ne hj, zero_mul, Complex.zero_re, Complex.ofReal_zero, integral_zero]
  rw [Finset.sum_eq_single (if s then 0 else 1) (fun j _ hj ↦ h₀ j hj)
    fun h ↦ absurd (Finset.mem_univ _) h, vanishCloseLowFastPairing, evaluatedFastWeylPairing_mul
      (fun y ↦ ((Pi.single (if s then 0 else 1) z : Fin 4 → ℂ) (if s then 0 else 1) *
        ((y ^ n : Circle) : ℂ)).re)]
  have hY : weylLpPolarization (Yp k) (Ym k) (if s then 0 else 1) = Y k := by
    cases s <;> rfl
  rw [hY, Pi.single_eq_same]
  congr 1
  simp only [S, vanishCloseLowSesquilinear]
  rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add (((hb n).const_mul z).const_mul _) (((hb (-n)).const_mul (conj z)).const_mul _)]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  have hc : ((θ k x.1 ^ (-n) : Circle) : ℂ) = conj ((θ k x.1 ^ n : Circle) : ℂ) := by
    rw [zpow_neg, Circle.coe_inv_eq_conj]
  have hre (w : ℂ) : (w.re : ℂ) = 1 / 2 * w + 1 / 2 * conj w := by
    rw [Complex.re_eq_add_conj]
    ring
  dsimp only
  rw [hc, hre, map_mul]
  ring

/-- The harmonics of `Y₊ conj Y₋`, including the zero mode. -/
theorem vanishCloseLowPrelimit_cross {X Yp Ym : ℕ → ST → ℂ} (n : ℤ) (z : ℂ) {c : ℝ} (hc : 0 < c)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ) (hB : ContDiff ℝ ∞ B)
    (hθ : ∀ k, Measurable (θ k)) (hp : ∀ k, Measurable (phase k))
    (hpA : ∀ k a, phase k a ∈ weylPhaseTorus) (hHm : ∀ k, Measurable (H k))
    (hH : ∀ k a, 0 ≤ H k a) (hYp : ∀ k, Measurable (Yp k)) (hYm : ∀ k, Measurable (Ym k))
    (hYp₂ : ∀ k, MemLp (Yp k) 2 ((volume : Measure ℝ).prod volume))
    (hYm₂ : ∀ k, MemLp (Ym k) 2 ((volume : Measure ℝ).prod volume))
    {f : Ray → ℝ} (hf : ContDiff ℝ ∞ f)
    (hfs : tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold})
    (hpm : Tendsto (vanishCloseLowSesquilinear ho B phase H θ (vanishCloseLowTest f) n Yp Ym) atTop
      (𝓝 0))
    (hmp : Tendsto (vanishCloseLowSesquilinear ho B phase H θ (vanishCloseLowTest f) (-n) Ym Yp)
      atTop (𝓝 0)) :
    VanishCloseLowPrelimit ho B phase H θ X Yp Ym
      (vanishCloseLowHarmonicReadout (z • vanishCloseLowCross) n f) 0 := by
  refine vanishCloseLowPrelimit_harmonic_of_tendsto _ n hf hfs ?_
  let a : C(Circle, ℂ) := ⟨fun y ↦ z * ((y ^ n : Circle) : ℂ),
    continuous_const.mul (continuous_subtypeVal.comp (continuous_zpow n))⟩
  have hlim : Tendsto (fun k ↦ 1 / 2 * (z * vanishCloseLowSesquilinear ho B phase H θ
      (vanishCloseLowTest f) n Yp Ym k).re + 1 / 2 * (conj z * vanishCloseLowSesquilinear ho B phase
        H θ (vanishCloseLowTest f) (-n) Ym Yp k).re) atTop (𝓝 0) := by
    have h₁ := ((Complex.continuous_re.tendsto _).comp (hpm.const_mul z)).const_mul (1 / 2)
    have h₂ := ((Complex.continuous_re.tendsto _).comp (hmp.const_mul (conj z))).const_mul (1 / 2)
    simpa only [mul_zero, Complex.zero_re, add_zero, Function.comp_apply] using h₁.add h₂
  obtain ⟨hχs, _, hχK, _, _⟩ := graph_source_cutoff_spec ho (lt_add_one outer)
  obtain ⟨hρs, _, _, hρb, _⟩ := graph_source_cutoff_spec (zero_lt_one : (0 : ℝ) < 1) one_lt_two
  refine hlim.congr fun k ↦ ?_
  have h := sum_evaluatedFastWeylPairing_cross (τ := (volume : Measure ℝ)) (r := outer + 1)
    (χ := graphSourceCutoff ho (lt_add_one outer))
    (ρ := fun x ↦ 1 - graphSourceCutoff zero_lt_one one_lt_two x) hc hEll hB
    hχs (hχK.trans ball_subset_closedBall) (contDiff_vanishCloseLowTest hf)
    (continuous_const.sub hρs.continuous).measurable
    (fun x ↦ abs_le.mpr ⟨by linarith only [(hρb x).2], by linarith only [(hρb x).1]⟩)
    (hθ k) (hp k) (hpA k) (hHm k) (hH k) (N := fun a ↦ max 1 (Real.log (1 / H k a)))
    (measurable_const.max (Real.measurable_log.comp (measurable_const.div (hHm k))))
    (fun _ ↦ zero_lt_one.trans_le (le_max_left _ _)) (hYp k) (hYm k) (hYp₂ k) (hYm₂ k) a
  refine Eq.trans ?_ (h.symm.trans (Finset.sum_congr rfl fun j _ ↦ ?_))
  swap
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
    exact (mul_assoc _ _ _).symm
  · refine integral_congr_ae (.of_forall fun x ↦ ?_)
    change conj z * _ = conj (z * ((θ k x.1 ^ n : Circle) : ℂ)) * _
    rw [zpow_neg, Circle.coe_inv_eq_conj, map_mul, mul_assoc]

end Fields

end NLW
