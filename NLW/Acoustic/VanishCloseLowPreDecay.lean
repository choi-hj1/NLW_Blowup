module

public import NLW.Acoustic.GraphJoinSignedMixedDecay
public import NLW.Acoustic.GraphJoinSignedWeakBalance

import all NLW.Acoustic.GraphJoinSignedMixedDecay
import all NLW.Acoustic.GraphJoinSignedMixedRows
import all NLW.Acoustic.GraphJoinSignedComposition
import all NLW.Scalar.HighSeparatedPhysicalTransport
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Time integration for the pairings of the two low fields

Step 1 of the proof of Lemma 8.11: the time derivative of a pairing of the low fields integrates to
zero, and the two leading operators give the difference of their symbols. For a nonzero harmonic the
test is `H e^{inθ} Q / (n + (j - t) ν)`, for the constant mode it is `Q / ((j - t) λ ν / k)`. On the
low window `H λ` is bounded, so both tests have order `-1`, and one statement covers them. The only
fast term is the derivative of `e^{inθ}`, of order zero.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ComplexConjugate ContDiff Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "ν₀" => highSignedShiftMeasure

private theorem lowPre_moment_seven : Integrable (fun z : Space ↦ (2 * J z) ^ (7 : ℕ)) ν₀ := by
  have he : weylPairMoment (-1) (-1) = fun z ↦ (2 * J z) ^ (7 : ℕ) := by
    funext z
    have hh : (6 : ℝ) + |(-1 : ℝ) - -1| + |-1| = (7 : ℕ) := by norm_num
    rw [weylPairMoment, hh, Real.rpow_natCast]
  rw [← he]
  exact integrable_highSignedShiftMeasure_moment

/-- Decay of the pairing of two transported fields. The fields solve `∂ₐ u = -i Op(G) u + L` with
real order-one generators. In the differentiated test `qt = qs + i c` the slow part `qs` has order
`-1` and the fast part `i c` has order zero. Only the localized pairings
of the forcing have to vanish. The forcing of the actual signed rows is of order one where the frame
is cut off, so it has no uniform bound in the square norm. The amplitude `Q` is the symbol left by the two generators and the fast derivative, up to an amplitude `er` which tends
to zero uniformly. The physical metric only converges to the frozen one, and this error covers the
difference. -/
theorem tendsto_lowPre_pairing_of_rows
    {q qt qs c Q Gu Gv : ℕ → ℝ → Space → Space → ℂ} {D E : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hq : ∀ n t, WeylAmplitudeBounds (q n t) (-1))
    (hqb : ∀ n t, (hq n t).C₀ ≤ D ∧ (hq n t).C₁ ≤ D ∧ (hq n t).C₂ ≤ D)
    (hGu : ∀ n t, WeylAmplitudeBounds (Gu n t) 1) (hGv : ∀ n t, WeylAmplitudeBounds (Gv n t) 1)
    (hGub : ∀ n t, (hGu n t).C₀ ≤ E ∧ (hGu n t).C₁ ≤ E ∧ (hGu n t).C₂ ≤ E)
    (hGvb : ∀ n t, (hGv n t).C₀ ≤ E ∧ (hGv n t).C₁ ≤ E ∧ (hGv n t).C₂ ≤ E)
    (hGur : ∀ n t z ξ, conj (Gu n t (-z) ξ) = Gu n t z ξ)
    (hqm : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ q n p.1 p.2.1 p.2.2))
    (hqsm : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ qs n p.1 p.2.1 p.2.2))
    (hcm : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ c n p.1 p.2.1 p.2.2))
    (hQm : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ Q n p.1 p.2.1 p.2.2))
    (hGum : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ Gu n p.1 p.2.1 p.2.2))
    (hGvm : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ Gv n p.1 p.2.1 p.2.2))
    (hqt : ∀ n t z ξ, qt n t z ξ = qs n t z ξ + Complex.I * c n t z ξ)
    (hqsb : ∀ n t z ξ, ‖qs n t z ξ‖ ≤ D * J ξ ^ (-1 : ℝ))
    (hcb : ∀ n t z ξ, ‖c n t z ξ‖ ≤ D) (hQb : ∀ n t z ξ, ‖Q n t z ξ‖ ≤ D)
    {er : ℕ → ℝ → Space → Space → ℂ} {η : ℕ → ℝ} (hη : Tendsto η atTop (𝓝 0))
    (herm : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ er n p.1 p.2.1 p.2.2))
    (herb : ∀ n t z ξ, ‖er n t z ξ‖ ≤ η n)
    (hsymbol : ∀ n t y ξ, weylPairShiftSymbol ν₀ ν₀
      (fun z x ↦ q n t z.1 x * (Gu n t z.2 x - Gv n t z.2 x)) y ξ =
        weylShiftSymbol ν₀ (fun z x ↦ Q n t z x - c n t z x + er n t z x) y ξ)
    {A : ℕ → ℝ → L² →L[ℂ] L²} (hA : ∀ n, ContDiff ℝ 1 (A n))
    (hAq : ∀ n t w, A n t w =ᵐ[volume] weylFourierOp ν₀ (q n t) w)
    (hAqt : ∀ n t w, deriv (A n) t w =ᵐ[volume] weylFourierOp ν₀ (qt n t) w)
    {u v Lu Lv : ℕ → FT → ℂ} {R : ℕ → ℝ} (hR : ∀ n, 0 < R n)
    (hzero : ∀ n, ∀ t ∉ Ioo (-R n) (R n), ∀ x, u n (t, x) = 0 ∧ v n (t, x) = 0)
    (hu : free_of_bounded_frequencies MFT u) (hv : free_of_bounded_frequencies MFT v)
    (hum : ∀ n, Measurable (u n)) (hvm : ∀ n, Measurable (v n))
    (hLum : ∀ n, Measurable (Lu n)) (hLvm : ∀ n, Measurable (Lv n))
    (hLu : ∀ n, MemLp (fun p : FT ↦ (J p.2)⁻¹ • Lu n p) 2 MFT)
    (hLv : ∀ n, MemLp (fun p : FT ↦ (J p.2)⁻¹ • Lv n p) 2 MFT)
    (hLu₀ : Tendsto (fun n ↦ ∫ p, highPhysicalMidpointKernel id (q n) (v n) (Lu n) p
      ∂(Measure.prod ν₀ MFT)) atTop (𝓝 0))
    (hLv₀ : Tendsto (fun n ↦ ∫ p, highPhysicalMidpointKernel id (q n) (Lv n) (u n) p
      ∂(Measure.prod ν₀ MFT)) atTop (𝓝 0))
    (hdu : ∀ n x t, DifferentiableAt ℝ (fun s ↦ u n (s, x)) t)
    (hdv : ∀ n x t, DifferentiableAt ℝ (fun s ↦ v n (s, x)) t)
    (heu : ∀ n t, ∀ᵐ x ∂(volume : Measure Space), deriv (fun s ↦ u n (s, x)) t =
      -Complex.I * weylFourierOp ν₀ (Gu n t) (fun y ↦ u n (t, y)) x + Lu n (t, x))
    (hev : ∀ n t, ∀ᵐ x ∂(volume : Measure Space), deriv (fun s ↦ v n (s, x)) t =
      -Complex.I * weylFourierOp ν₀ (Gv n t) (fun y ↦ v n (t, y)) x + Lv n (t, x)) :
    Tendsto (fun n ↦ ∫ p, highPhysicalMidpointKernel id (Q n) (v n) (u n) p ∂(Measure.prod ν₀ MFT)) atTop
      (𝓝 0) := by
  obtain ⟨Cu, hCu⟩ := hu.2.1
  have hbr : Measurable (J : Space → ℝ) :=
    (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable
  have hν₁ : Integrable (fun z : Space ↦ D * (2 * J z)) ν₀ :=
    graph_join_integrable_const_shift_bracket D hD
  have hE₂ : Integrable (fun z : Space ↦ E * (2 * J z) ^ (2 : ℕ)) ν₀ := by
    refine (graph_join_signedShift_weight_six.const_mul E).mono'
      (((hbr.const_mul 2).pow_const 2).const_mul E).aestronglyMeasurable (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity [japaneseBracket_pos z])]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (one_le_graphSignedShiftSize z) (by decide)) hE
  have hqB (n : ℕ) (t : ℝ) (z ξ : Space) : ‖q n t z ξ‖ ≤ D * (J ξ)⁻¹ := by
    rw [← Real.rpow_neg_one]
    exact ((hq n t).norm_le z ξ).trans
      (mul_le_mul_of_nonneg_right (hqb n t).1 (by positivity [japaneseBracket_pos ξ]))
  have hqsB (n : ℕ) (t : ℝ) (z ξ : Space) : ‖qs n t z ξ‖ ≤ D * (J ξ)⁻¹ := by
    simpa only [Real.rpow_neg_one] using hqsb n t z ξ
  have hGB {G : ℕ → ℝ → Space → Space → ℂ} (hG : ∀ n t, WeylAmplitudeBounds (G n t) 1)
      (hGb : ∀ n t, (hG n t).C₀ ≤ E ∧ (hG n t).C₁ ≤ E ∧ (hG n t).C₂ ≤ E) (n : ℕ) (t : ℝ)
      (z ξ : Space) : ‖G n t z ξ‖ ≤ E * J ξ := by
    refine ((hG n t).norm_le z ξ).trans ?_
    rw [Real.rpow_one]
    exact mul_le_mul_of_nonneg_right (hGb n t).1 (japaneseBracket_pos ξ).le
  have hinv (ξ : Space) : (J ξ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_japaneseBracket ξ)
  let act (G : ℕ → ℝ → Space → Space → ℂ) (n : ℕ) (w : FT → ℂ) (p : FT) :=
    weylFourierOp ν₀ (G n p.1) (fun x ↦ w (p.1, x)) p.2
  let s (z : Space × Space) := z.1 + z.2
  let O (r : Bool) (G : ℕ → ℝ → Space → Space → ℂ) (n : ℕ) := highPhysicalMidpointKernel s
    (fun t z x ↦ if r then weylComposeAmplitude (G n t) (q n t) z.2 z.1 x
      else weylComposeAmplitude (q n t) (G n t) z.1 z.2 x) (v n) (u n)
  let P (G : ℕ → ℝ → Space → Space → ℂ) (n : ℕ) := highPhysicalMidpointKernel s
    (fun t z x ↦ q n t z.1 x * G n t z.2 x) (v n) (u n)
  let Er (r : Bool) (G : ℕ → ℝ → Space → Space → ℂ) (n : ℕ) := highPhysicalMidpointKernel s
    (fun t ↦ highCrossCompositionError r (q n t) (G n t)) (v n) (u n)
  let S (n : ℕ) := highPhysicalMidpointKernel id (qs n) (v n) (u n)
  let L₁ (n : ℕ) := highPhysicalMidpointKernel id (q n) (Lv n) (u n)
  let L₂ (n : ℕ) := highPhysicalMidpointKernel id (q n) (v n) (Lu n)
  let C (n : ℕ) := highPhysicalMidpointKernel id (c n) (v n) (u n)
  have hS₀ : Tendsto (fun n ↦ ∫ p, S n p ∂(Measure.prod ν₀ MFT)) atTop (𝓝 0) :=
    tendsto_integral_high_physical_midpoint_neg_one measurable_id hqsm hν₁ hqsb hvm hum true hv
      hu.1 hCu
  have hL₁₀ : Tendsto (fun n ↦ ∫ p, L₁ n p ∂(Measure.prod ν₀ MFT)) atTop (𝓝 0) := hLv₀
  have hL₂₀ : Tendsto (fun n ↦ ∫ p, L₂ n p ∂(Measure.prod ν₀ MFT)) atTop (𝓝 0) := hLu₀
  have hEf : Tendsto (fun n ↦ ∫ p, Er false Gv n p ∂((Measure.prod ν₀ ν₀).prod MFT)) atTop (𝓝 0) :=
    tendsto_graph_join_signed_ordered_composition_error hq hGv hqm hGvm hD hE hqb hGvb
      lowPre_moment_seven lowPre_moment_seven hvm hum hv hu.1 hCu false
  have hEt : Tendsto (fun n ↦ ∫ p, Er true Gu n p ∂((Measure.prod ν₀ ν₀).prod MFT)) atTop (𝓝 0) :=
    tendsto_graph_join_signed_ordered_composition_error hq hGu hqm hGum hD hE hqb hGub
      lowPre_moment_seven lowPre_moment_seven hvm hum hv hu.1 hCu true
  obtain ⟨Cv, hCv⟩ := hv.2.1
  let ER (n : ℕ) := highPhysicalMidpointKernel id (er n) (v n) (u n)
  have hER : Tendsto (fun n ↦ ∫ p, ER n p ∂(Measure.prod ν₀ MFT)) atTop (𝓝 0) :=
    tendsto_integral_high_physical_midpoint_small measurable_id herm (integrable_const (1 : ℝ))
      (fun _ ↦ zero_le_one) (fun n ↦ (norm_nonneg _).trans (herb n 0 0 0)) hη
      (.of_forall fun n t z x ↦ (herb n t z x).trans_eq (mul_one _).symm) hvm hum hv.1 hu.1 hCv hCu
  have hlim := ((((hS₀.add hL₁₀).add hL₂₀).const_mul Complex.I).add (hEf.sub hEt)).sub hER
  simp only [add_zero, mul_zero, sub_zero] at hlim
  refine hlim.congr fun n ↦ ?_
  have hord {G : ℕ → ℝ → Space → Space → ℂ}
      (hGm : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ G n p.1 p.2.1 p.2.2))
      (hG : ∀ n t z ξ, ‖G n t z ξ‖ ≤ E * J ξ) :=
    integrable_graph_join_signed_ordered_test (hqm n) (hGm n) MeasurableSet.univ
      (fun t ht ↦ (ht (mem_univ t)).elim) hD hE (hqB n) (fun t _ ↦ hG n t) (hvm n) (hum n)
      (hv.1 n) (hu.1 n)
  obtain ⟨hv₁, _, _, hOf, _⟩ := hord hGvm (hGB hGv hGvb)
  obtain ⟨_, hu₂, hu₃, _, hOt⟩ := hord hGum (hGB hGu hGub)
  have hqG {G : ℕ → ℝ → Space → Space → ℂ} (hG : ∀ n t z ξ, ‖G n t z ξ‖ ≤ E * J ξ) (t : ℝ)
      (z : Space × Space) (x : Space) : ‖q n t z.1 x * G n t z.2 x‖ ≤ D * E := by
    rw [norm_mul]
    refine (mul_le_mul (hqB n t z.1 x) (hG n t z.2 x) (norm_nonneg _)
      (mul_nonneg hD (inv_nonneg.mpr (japaneseBracket_pos x).le))).trans_eq ?_
    field_simp [(japaneseBracket_pos x).ne']
  have hPm {G : ℕ → ℝ → Space → Space → ℂ}
      (hGm : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ G n p.1 p.2.1 p.2.2)) :
      Measurable (fun p : ℝ × (Space × Space) × Space ↦
        q n p.1 p.2.1.1 p.2.2 * G n p.1 p.2.1.2 p.2.2) :=
    ((hqm n).comp (show Measurable (fun z : ℝ × (Space × Space) × Space ↦
      (z.1, z.2.1.1, z.2.2)) by fun_prop)).mul
      ((hGm n).comp (show Measurable (fun z : ℝ × (Space × Space) × Space ↦
        (z.1, z.2.1.2, z.2.2)) by fun_prop))
  have hPi {G : ℕ → ℝ → Space → Space → ℂ}
      (hGm : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ G n p.1 p.2.1 p.2.2))
      (hG : ∀ n t z ξ, ‖G n t z ξ‖ ≤ E * J ξ) : Integrable (P G n) ((Measure.prod ν₀ ν₀).prod MFT) :=
    integrable_high_separated_shift_kernel (measurable_fst.add measurable_snd) (hPm hGm)
      (integrable_const _) (hqG hG) (hvm n) (hum n) (hv.1 n) (hu.1 n)
  have hSi : Integrable (S n) (Measure.prod ν₀ MFT) :=
    integrable_high_physical_midpoint_one_rate (hqsm n) (hqsB n) hν₁ (hvm n) (hum n) true
      (memLp_high_physical_weight (hv.1 n)) (by simpa only [ite_true, one_smul] using hu.1 n)
  have hL₁i : Integrable (L₁ n) (Measure.prod ν₀ MFT) :=
    integrable_high_physical_midpoint_one_rate (hqm n) (hqB n) hν₁ (hLvm n) (hum n) true
      (hLv n) (by simpa only [ite_true, one_smul] using hu.1 n)
  have hL₂i : Integrable (L₂ n) (Measure.prod ν₀ MFT) :=
    integrable_high_physical_midpoint_one_rate (hqm n) (hqB n) hν₁ (hvm n) (hLum n) false
      (by simpa only [Bool.false_eq_true, ite_false, one_smul] using hv.1 n) (hLu n)
  have hCi : Integrable (C n) (Measure.prod ν₀ MFT) :=
    integrable_high_separated_shift_kernel measurable_id (hcm n) (integrable_const D) (hcb n)
      (hvm n) (hum n) (hv.1 n) (hu.1 n)
  have hERi : Integrable (ER n) (Measure.prod ν₀ MFT) :=
    integrable_high_separated_shift_kernel measurable_id (herm n) (integrable_const (η n)) (herb n)
      (hvm n) (hum n) (hv.1 n) (hu.1 n)
  have hQi : Integrable (highPhysicalMidpointKernel id (Q n) (v n) (u n)) (Measure.prod ν₀ MFT) :=
    integrable_high_separated_shift_kernel measurable_id (hQm n) (integrable_const D) (hQb n)
      (hvm n) (hum n) (hv.1 n) (hu.1 n)
  -- the rates
  let f (p : FT) := -Complex.I * act Gu n (u n) p + Lu n p
  let g (p : FT) := -Complex.I * act Gv n (v n) p + Lv n p
  have hrate {G : ℕ → ℝ → Space → Space → ℂ}
      (hGm : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ G n p.1 p.2.1 p.2.2))
      (hG : ∀ n t z ξ, ‖G n t z ξ‖ ≤ E * J ξ) {w L : FT → ℂ} (hw : Measurable w)
      (hL : Measurable L) (hw₂ : MemLp w 2 MFT)
      (hL₂ : MemLp (fun p : FT ↦ (J p.2)⁻¹ • L p) 2 MFT) :
      Measurable (fun p ↦ -Complex.I * act G n w p + L p) ∧
        MemLp (fun p : FT ↦ (J p.2)⁻¹ • (-Complex.I * act G n w p + L p)) 2 MFT := by
    refine ⟨((measurable_positive_joint_weyl (hGm n) hw).const_mul _).add hL, ?_⟩
    have h := (memLp_high_physical_order_one (τ := (volume : Measure ℝ)) (hGm n)
      (.of_forall fun t ↦ .of_forall (hG n t)) hE₂ hw hw₂).1
    refine ((h.const_smul (-Complex.I)).add hL₂).ae_eq
      (.of_forall fun p ↦ ?_)
    simp only [act, Pi.add_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
    ring
  obtain ⟨hfm, hf₂⟩ := hrate hGum (hGB hGu hGub) (hum n) (hLum n) (hu.1 n) (hLu n)
  obtain ⟨hgm, hg₂⟩ := hrate hGvm (hGB hGv hGvb) (hvm n) (hLvm n) (hv.1 n) (hLv n)
  -- the kernels split
  have kT : highPhysicalMidpointKernel id (qt n) (v n) (u n) =
      fun p ↦ S n p + Complex.I * C n p := by
    funext p
    simp only [S, C, highPhysicalMidpointKernel, hqt]
    ring
  have kg : highPhysicalMidpointKernel id (q n) g (u n) = fun p ↦
      -Complex.I * highPhysicalMidpointKernel id (q n) (act Gv n (v n)) (u n) p + L₁ n p := by
    funext p
    simp only [L₁, g, highPhysicalMidpointKernel]
    ring
  have kf : highPhysicalMidpointKernel id (q n) (v n) f = fun p ↦
      Complex.I * highPhysicalMidpointKernel id (q n) (v n) (act Gu n (u n)) p + L₂ n p := by
    funext p
    simp only [L₂, f, highPhysicalMidpointKernel, map_add, map_mul, map_neg, Complex.conj_I,
      neg_neg]
    ring
  have hTi : Integrable (highPhysicalMidpointKernel id (qt n) (v n) (u n)) (Measure.prod ν₀ MFT) := by
    rw [kT]
    exact hSi.add (hCi.const_mul _)
  have hgi : Integrable (highPhysicalMidpointKernel id (q n) g (u n)) (Measure.prod ν₀ MFT) := by
    rw [kg]
    exact (hv₁.const_mul _).add hL₁i
  have hfi : Integrable (highPhysicalMidpointKernel id (q n) (v n) f) (Measure.prod ν₀ MFT) := by
    rw [kf]
    exact (hu₂.const_mul _).add hL₂i
  have hslice {a : ℝ → Space → Space → ℂ}
      (ham : Measurable (fun p : ℝ × Space × Space ↦ a p.1 p.2.1 p.2.2)) {K : ℝ}
      (hK : ∀ t z ξ, ‖a t z ξ‖ ≤ K) (t : ℝ) (w : L²) : ∀ᵐ x ∂(volume : Measure Space),
      Integrable (fun z ↦ a t z (x - (1 / 2 : ℝ) • z) * w (x - z)) ν₀ := by
    have hm : Measurable (Function.uncurry (a t)) :=
      ham.comp (measurable_const.prodMk measurable_id)
    exact (memLp_weylShiftIntegral (μ := ν₀) (A := fun _ ↦ K) 0 0 hm
      (.of_forall fun z ξ ↦ by simpa only [Real.rpow_zero, mul_one] using hK t z ξ)
      (by simp only [sub_zero, abs_zero, add_zero, Real.rpow_zero, mul_one, integrable_const])
      (by simpa only [Real.rpow_zero, one_smul] using Lp.memLp w)).1
  have hbal := integral_graph_join_uncut_midpoint_balance (hR n) (hzero n) (hA n) (hAq n) (hAqt n)
    (fun t w ↦ (hslice (hqm n) (fun t z ξ ↦ (hqB n t z ξ).trans
      (mul_le_mul_of_nonneg_left (hinv ξ) hD)) t w).and
      (hslice (a := qt n) (K := D * 1 + D)
        (by simp only [hqt]; exact (hqsm n).add ((hcm n).const_mul _))
        (fun t z ξ ↦ by
          rw [hqt]
          refine (norm_add_le _ _).trans (add_le_add ((hqsB n t z ξ).trans
            (mul_le_mul_of_nonneg_left (hinv ξ) hD)) ?_)
          rw [norm_mul, Complex.norm_I, one_mul]
          exact hcb n t z ξ) t w))
    (hum n) (hvm n) hfm hgm (hu.1 n) (hv.1 n) hf₂ hg₂ (hdu n) (hdv n) (heu n) (hev n) hTi hgi hfi
  have eT : (∫ p, highPhysicalMidpointKernel id (qt n) (v n) (u n) p ∂(Measure.prod ν₀ MFT)) =
      (∫ p, S n p ∂(Measure.prod ν₀ MFT)) + Complex.I * ∫ p, C n p ∂(Measure.prod ν₀ MFT) := by
    rw [kT, integral_add hSi (hCi.const_mul _), integral_const_mul]
  have eg : (∫ p, highPhysicalMidpointKernel id (q n) g (u n) p ∂(Measure.prod ν₀ MFT)) =
      -Complex.I * (∫ p, O false Gv n p ∂((Measure.prod ν₀ ν₀).prod MFT)) +
        ∫ p, L₁ n p ∂(Measure.prod ν₀ MFT) := by
    rw [kg, integral_add (hv₁.const_mul _) hL₁i, integral_const_mul]
    congr 2
    exact integral_high_physical_input_ordered (τ := (volume : Measure ℝ)) hv₁ hOf
  have ef : (∫ p, highPhysicalMidpointKernel id (q n) (v n) f p ∂(Measure.prod ν₀ MFT)) =
      Complex.I * (∫ p, O true Gu n p ∂((Measure.prod ν₀ ν₀).prod MFT)) +
        ∫ p, L₂ n p ∂(Measure.prod ν₀ MFT) := by
    rw [kf, integral_add (hu₂.const_mul _) hL₂i, integral_const_mul]
    congr 2
    exact integral_high_physical_output_ordered (τ := (volume : Measure ℝ))
      high_signed_shift_measure_map_neg (hGur n) hu₂ hu₃ hOt
  have eO {G : ℕ → ℝ → Space → Space → ℂ} (r : Bool)
      (hOi : Integrable (O r G n) ((Measure.prod ν₀ ν₀).prod MFT))
      (hPG : Integrable (P G n) ((Measure.prod ν₀ ν₀).prod MFT)) :
      (∫ p, Er r G n p ∂((Measure.prod ν₀ ν₀).prod MFT)) =
        (∫ p, O r G n p ∂((Measure.prod ν₀ ν₀).prod MFT)) - ∫ p, P G n p ∂((Measure.prod ν₀ ν₀).prod MFT) := by
    rw [← integral_sub hOi hPG]
    refine integral_congr_ae (.of_forall fun p ↦ ?_)
    simp only [Er, O, P, highPhysicalMidpointKernel, highCrossCompositionError]
    ring
  have eQ : (∫ p, P Gu n p ∂((Measure.prod ν₀ ν₀).prod MFT)) - ∫ p, P Gv n p ∂((Measure.prod ν₀ ν₀).prod MFT) =
      (∫ p, highPhysicalMidpointKernel id (Q n) (v n) (u n) p ∂(Measure.prod ν₀ MFT)) -
        (∫ p, C n p ∂(Measure.prod ν₀ MFT)) + ∫ p, ER n p ∂(Measure.prod ν₀ MFT) := by
    have h := integral_high_physical_principal_synthesis (τ := (volume : Measure ℝ))
      (a := fun t z x ↦ q n t z.1 x * (Gu n t z.2 x - Gv n t z.2 x))
      (b := fun t z x ↦ Q n t z x - c n t z x + er n t z x) (W := fun _ ↦ D * E + D * E)
      (by simp only [mul_sub]; exact (hPm hGum).sub (hPm hGvm))
      (((hQm n).sub (hcm n)).add (herm n))
      measurable_const (integrable_const _) (integrable_const (D + D + η n))
      (fun t z x ↦ by
        rw [mul_sub]
        exact (norm_sub_le _ _).trans
          (add_le_add (hqG (hGB hGu hGub) t z x) (hqG (hGB hGv hGvb) t z x)))
      (fun t z x ↦ (norm_add_le _ _).trans (add_le_add
        ((norm_sub_le _ _).trans (add_le_add (hQb n t z x) (hcb n t z x))) (herb n t z x)))
      (hsymbol n) (hvm n) (hum n) (hv.1 n) (hu.1 n)
    have hQC : Integrable (fun p ↦ highPhysicalMidpointKernel id (Q n) (v n) (u n) p - C n p)
        (Measure.prod ν₀ MFT) := hQi.sub hCi
    rw [← integral_sub (hPi hGum (hGB hGu hGub)) (hPi hGvm (hGB hGv hGvb)),
      ← integral_sub hQi hCi, ← integral_add hQC hERi]
    refine Eq.trans (integral_congr_ae (.of_forall fun p ↦ ?_))
      (h.trans (integral_congr_ae (.of_forall fun p ↦ ?_)))
    · simp only [P, s, highPhysicalMidpointKernel]
      ring
    · simp only [C, ER, highPhysicalMidpointKernel]
      ring
  rw [eT, eg, ef] at hbal
  rw [eO false hOf (hPi hGvm (hGB hGv hGvb)), eO true hOt (hPi hGum (hGB hGu hGub))]
  linear_combination Complex.I * hbal + eQ - ((∫ p, C n p ∂(Measure.prod ν₀ MFT)) -
    (∫ p, O false Gv n p ∂((Measure.prod ν₀ ν₀).prod MFT)) +
      ∫ p, O true Gu n p ∂((Measure.prod ν₀ ν₀).prod MFT)) * Complex.I_sq

end NLW
