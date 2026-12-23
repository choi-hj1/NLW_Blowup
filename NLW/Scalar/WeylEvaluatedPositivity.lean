module

public import NLW.Scalar.WeylCompactCovector
public import NLW.Scalar.WeylLimitPositivity
public import NLW.Scalar.ScalarMeasure
public import NLW.Scalar.WeylMetricGradient

import NLW.Scalar.FourierField
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Regularized square roots of evaluated compactified Weyl tests -/

public section

namespace NLW

open Filter Set MeasureTheory FourierTransform TopologicalSpace
open scoped ComplexConjugate ContDiff InnerProductSpace SchwartzMap Topology

private noncomputable def positiveExtension (t x : ℝ) : ℝ :=
  t / 2 + (x + t / 2) * Real.smoothTransition ((x + t / 2) / (t / 2))

private theorem positiveExtension_pos {t : ℝ} (ht : 0 < t) (x : ℝ) :
    0 < positiveExtension t x := by
  unfold positiveExtension
  by_cases hx : 0 ≤ x + t / 2
  · exact add_pos_of_pos_of_nonneg (by positivity)
      (mul_nonneg hx (Real.smoothTransition.nonneg _))
  · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (le_of_not_ge hx) (by positivity)), mul_zero, add_zero]
    positivity

private theorem positiveExtension_eq_add {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) :
    positiveExtension t x = t + x := by
  unfold positiveExtension
  rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ (by positivity)).2 (by linarith)),
    mul_one]
  ring

private theorem contDiff_positiveExtension (t : ℝ) : ContDiff ℝ ∞ (positiveExtension t) := by
  have h : ContDiff ℝ ∞ (fun x : ℝ ↦ x + t / 2) := contDiff_id.add contDiff_const
  exact contDiff_const.add (h.mul (Real.smoothTransition.contDiff.comp
    (h.div_const (t / 2))))

/-- The smooth coefficient of the compact part of the regularized square root.
Multiplying by the spatial cutoff gives the difference from the exterior value. -/
noncomputable def compactWeylSqrtCoefficient {P : Type*}
    (χ : Space → ℝ) (Q : P × Space × Space × (ℝ × ℝ) → ℝ)
    (t : ℝ) (x : P × Space × Space × (ℝ × ℝ)) : ℂ :=
  (Q x / (Real.sqrt (positiveExtension t (χ x.2.1 * Q x)) + Real.sqrt t) : ℝ)

/-- The root coefficient is smooth on the ambient parameter space, including across the
boundary of the compactified scale square. -/
theorem contDiff_compactWeylSqrtCoefficient
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {χ : Space → ℝ} {Q : P × Space × Space × (ℝ × ℝ) → ℝ} {t : ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hQ : ContDiff ℝ ∞ Q) (ht : 0 < t) :
    ContDiff ℝ ∞ (compactWeylSqrtCoefficient χ Q t) := by
  have harg := (contDiff_positiveExtension t).comp
    ((hχ.comp contDiff_snd.fst).mul hQ)
  have hs := harg.sqrt (fun x ↦ (positiveExtension_pos ht (χ x.2.1 * Q x)).ne')
  exact Complex.ofRealCLM.contDiff.comp (hQ.div (hs.add contDiff_const)
    (fun x ↦ (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _)
      (Real.sqrt_pos.2 ht)).ne'))

/-- At a nonnegative value of the cut-off test the coefficient recovers the actual
positive square root after adding the exterior constant. -/
theorem sqrt_add_cutoff_mul_eq_compactWeylSqrtCoefficient
    {P : Type*} {χ : Space → ℝ} {Q : P × Space × Space × (ℝ × ℝ) → ℝ}
    {t : ℝ} (ht : 0 < t) (x : P × Space × Space × (ℝ × ℝ))
    (hx : 0 ≤ χ x.2.1 * Q x) :
    (Real.sqrt (t + χ x.2.1 * Q x) : ℂ) =
      (Real.sqrt t : ℂ) + (χ x.2.1 : ℂ) * compactWeylSqrtCoefficient χ Q t x := by
  unfold compactWeylSqrtCoefficient
  rw [positiveExtension_eq_add ht hx]
  rw [← Complex.ofReal_mul, ← Complex.ofReal_add]
  apply congrArg Complex.ofReal
  have hden : 0 < Real.sqrt (t + χ x.2.1 * Q x) + Real.sqrt t :=
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.2 ht)
  have hsq := Real.sq_sqrt (add_nonneg ht.le hx)
  have hst := Real.sq_sqrt ht.le
  field_simp [hden.ne']
  nlinarith only [hsq, hst]

/-- Every mixed derivative of the compact part of the evaluated, frequency-cut-off square
root gains one inverse Japanese bracket for each covector derivative. -/
theorem exists_uniform_mixed_jet_compactWeylSqrtCoefficient
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {A : Set P} {K : Set Space} {B : P × Space → Space →L[ℝ] Space}
    {χ : Space → ℝ} {ρ : Space → ℂ} {Q : P × Space × Space × (ℝ × ℝ) → ℝ}
    {c ε R t : ℝ}
    (hA : IsCompact A) (hK : IsCompact K) (hc : 0 < c)
    (hEll : ∀ p ∈ A, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K)
    (hQ : ContDiff ℝ ∞ Q) (ht : 0 < t) (hρ : ContDiff ℝ ∞ ρ)
    (hε : 0 < ε) (hlo : ∀ ξ, ‖ξ‖ < ε → ρ ξ = 0) (hhi : ∀ ξ, R ≤ ‖ξ‖ → ρ ξ = 1)
    (i j : ℕ) :
    ∃ D ≥ 0, ∀ p ∈ A, ∀ H ≥ 0, ∀ N > 0, ∀ ξ y,
      ‖iteratedFDeriv ℝ i (fun η ↦ iteratedFDeriv ℝ j
        (compactWeylTestWithDirection B (fun y ↦ (χ y : ℂ)) ρ
          (compactWeylSqrtCoefficient χ Q t) p H N η) y) ξ‖ ≤
        D * (japaneseBracket ξ)⁻¹ ^ i := by
  have hs : tsupport (fun y ↦ (χ y : ℂ)) ⊆ K := by
    apply subset_trans _ hχK
    unfold tsupport
    exact closure_mono fun y hy h ↦ hy (by simp [h])
  exact exists_uniform_mixed_jet_compactWeylTestWithDirection hA hK hc hEll hB
    (Complex.ofRealCLM.contDiff.comp hχ) hs (contDiff_compactWeylSqrtCoefficient hχ hQ ht)
    hρ hε hlo hhi i j

/-- Fourier shift decay for covector differences of the compact square-root symbol. -/
theorem exists_fourier_difference_bound_compactWeylSqrtCoefficient
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {A : Set P} {K : Set Space} {B : P × Space → Space →L[ℝ] Space}
    {χ : Space → ℝ} {ρ : Space → ℂ} {Q : P × Space × Space × (ℝ × ℝ) → ℝ}
    {c ε R t : ℝ}
    (hA : IsCompact A) (hK : IsCompact K) (hc : 0 < c)
    (hEll : ∀ p ∈ A, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K)
    (hQ : ContDiff ℝ ∞ Q) (ht : 0 < t) (hρ : ContDiff ℝ ∞ ρ)
    (hε : 0 < ε) (hlo : ∀ ξ, ‖ξ‖ < ε → ρ ξ = 0) (hhi : ∀ ξ, R ≤ ‖ξ‖ → ρ ξ = 1)
    (n : ℕ) :
    ∃ C ≥ 0, ∀ p ∈ A, ∀ H ≥ 0, ∀ N > 0, ∀ z ξ w,
      let f := compactWeylTestWithDirection B (fun y ↦ (χ y : ℂ)) ρ
        (compactWeylSqrtCoefficient χ Q t) p H N
      ‖𝓕 (f (ξ + w)) z - 𝓕 (f ξ) z‖ ≤
        (C * japaneseBracket z ^ (-(↑(2 * n) : ℤ))) *
          ((2 * japaneseBracket w) * (japaneseBracket ξ)⁻¹ * ‖w‖) := by
  have hs : tsupport (fun y ↦ (χ y : ℂ)) ⊆ K := by
    apply subset_trans _ hχK
    unfold tsupport
    exact closure_mono fun y hy h ↦ hy (by simp [h])
  exact exists_fourier_difference_bound_compactWeylTestWithDirection hA hK hc hEll hB
    (Complex.ofRealCLM.contDiff.comp hχ) hs (contDiff_compactWeylSqrtCoefficient hχ hQ ht)
    hρ hε hlo hhi n


private theorem integrable_weyl_pairing_of_envelope
    {Z : Type*} [MeasurableSpace Z] {μ : Measure Z} [SFinite μ]
    {a : Z → Space → ℂ} {s : Z → Space} {v w : Space → ℂ}
    (ha : Measurable (Function.uncurry a)) (hs : Measurable s) (hv : Measurable v)
    (hw : Integrable w volume) {W : Z → ℝ} (hW : Integrable W μ)
    (hW₀ : ∀ z, 0 ≤ W z) (haW : ∀ z ξ, ‖a z ξ‖ ≤ W z)
    {D : ℝ} (hvD : ∀ ξ, ‖v ξ‖ ≤ D) :
    Integrable (fun p : Z × Space ↦ a p.1 (p.2 - (1 / 2 : ℝ) • s p.1) *
      (v (p.2 - s p.1) * conj (w p.2))) (μ.prod volume) := by
  refine ((hW.mul_prod hw.norm).const_mul D).mono' ?_ (.of_forall fun p ↦ ?_)
  · exact ((ha.comp (measurable_fst.prodMk
      (measurable_snd.sub ((hs.comp measurable_fst).const_smul (1 / 2 : ℝ))))).aestronglyMeasurable.mul
      ((hv.comp (measurable_snd.sub (hs.comp measurable_fst))).aestronglyMeasurable.mul
        (Complex.continuous_conj.comp_aestronglyMeasurable hw.aestronglyMeasurable).comp_snd))
  · simp only [norm_mul, Complex.norm_conj]
    calc
      _ ≤ W p.1 * (D * ‖w p.2‖) := mul_le_mul (haW _ _)
        (mul_le_mul_of_nonneg_right (hvD _) (norm_nonneg _)) (by positivity) (hW₀ _)
      _ = _ := by ring

/-- The principal product can be identified with a one-shift symbol on Schwartz inputs
using integrable shift envelopes. This includes a zero-shift atom in either measure. -/
theorem integral_weyl_principal_square_eq_of_shift_envelopes
    {μ ν : Measure Space} [SFinite μ] [SFinite ν] {a b : Space → Space → ℂ}
    (ha : Measurable (Function.uncurry a)) (hb : Measurable (Function.uncurry b))
    {W V : Space → ℝ} (hW : Integrable W μ) (hV : Integrable V ν)
    (hW₀ : ∀ z, 0 ≤ W z) (hV₀ : ∀ z, 0 ≤ V z)
    (haW : ∀ z ξ, ‖a z ξ‖ ≤ W z) (hbV : ∀ z ξ, ‖b z ξ‖ ≤ V z)
    (hSymbol : ∀ η y, (∫ z, shiftPhase z y * a z η ∂μ) ^ 2 =
      ∫ z, shiftPhase z y * b z η ∂ν) (f g : 𝓢(Space, ℂ)) :
    (∫ ξ, weylPairIntegral μ μ (fun p η ↦ a p.1 η * a p.2 η) f ξ * conj (g ξ)) =
      ∫ ξ, weylFourierOp ν b f ξ * conj (g ξ) := by
  have hA (η : Space) : Integrable (fun z ↦ a z η) μ :=
    hW.mono' (ha.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (.of_forall fun z ↦ haW z η)
  have hB (η : Space) : Integrable (fun z ↦ b z η) ν :=
    hV.mono' (hb.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
      (.of_forall fun z ↦ hbV z η)
  refine integral_weylPairIntegral_square_eq_of_inverse_symbol hA hB hSymbol f g ?_ ?_
  · have hm : Measurable (Function.uncurry (fun (p : Space × Space) η ↦
        a p.1 η * a p.2 η)) :=
      (ha.comp (measurable_fst.fst.prodMk measurable_snd)).mul
        (ha.comp (measurable_fst.snd.prodMk measurable_snd))
    have hprod (p : Space × Space) (η : Space) : ‖a p.1 η * a p.2 η‖ ≤ W p.1 * W p.2 := by
      rw [norm_mul]
      exact mul_le_mul (haW p.1 η) (haW p.2 η) (norm_nonneg _) (hW₀ p.1)
    have hgi : Integrable (g : Space → ℂ) volume := g.integrable
    exact integrable_weyl_pairing_of_envelope (μ := μ.prod μ) (v := f) (w := g)
      (a := fun p η ↦ a p.1 η * a p.2 η) (W := fun p ↦ W p.1 * W p.2)
      hm (s := fun p ↦ p.1 + p.2) (measurable_fst.add measurable_snd)
      f.continuous.measurable hgi (hW.mul_prod hW)
      (fun p ↦ mul_nonneg (hW₀ p.1) (hW₀ p.2)) hprod (f.norm_le_seminorm ℝ)
  · exact integrable_weyl_pairing_of_envelope (μ := ν) (v := f) (w := g) hb (s := id) measurable_id
      f.continuous.measurable g.integrable hV hV₀ hbV (f.norm_le_seminorm ℝ)


private theorem bracket_half_shift_le (z : Space) :
    japaneseBracket ((1 / 2 : ℝ) • z) ≤ japaneseBracket z := by
  unfold japaneseBracket
  apply Real.sqrt_le_sqrt
  gcongr
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
  exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)

private theorem norm_le_bracket (z : Space) : ‖z‖ ≤ japaneseBracket z := by
  unfold japaneseBracket
  calc
    ‖z‖ = Real.sqrt (‖z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg z)).symm
    _ ≤ _ := Real.sqrt_le_sqrt (by linarith)

private theorem norm_weyl_compose_sub_product_le_of_difference
    {q : Space → Space → ℂ} {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hq : ∀ z ξ, ‖q z ξ‖ ≤ C)
    (hd : ∀ z ξ d, ‖q z (ξ + d) - q z ξ‖ ≤
      D * (2 * japaneseBracket d) * (japaneseBracket ξ)⁻¹ * ‖d‖)
    (x z w : Space) :
    let m := x - (1 / 2 : ℝ) • (z + w)
    ‖weylComposeAmplitude q q z w m - q z m * q w m‖ ≤
      (16 * C * D * (japaneseBracket z ^ 3 * japaneseBracket w ^ 3)) *
        (japaneseBracket (x - (z + w)))⁻¹ := by
  intro m
  let J : Space → ℝ := japaneseBracket
  have hstep (k v : Space) :
      ‖q k (m + (1 / 2 : ℝ) • v) - q k m‖ ≤
        D * (2 * J v) * (J m)⁻¹ * J v := by
    have hn : ‖(1 / 2 : ℝ) • v‖ ≤ J v := by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans (norm_le_bracket v)
    have hcoef : D * (2 * J ((1 / 2 : ℝ) • v)) * (J m)⁻¹ ≤
        D * (2 * J v) * (J m)⁻¹ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (bracket_half_shift_le v) (by norm_num)) hD)
        (inv_nonneg.mpr (japaneseBracket_pos m).le)
    exact (hd _ _ _).trans (mul_le_mul hcoef hn (norm_nonneg _) (by
      positivity [japaneseBracket_pos v, japaneseBracket_pos m]))
  have hδ' :
      ‖q w (m - (1 / 2 : ℝ) • z) - q w m‖ ≤
        D * (2 * J z) * (J m)⁻¹ * J z := by
    simpa only [smul_neg, ← sub_eq_add_neg, J, japaneseBracket_neg] using hstep w (-z)
  have hb : J (x - (z + w)) ≤ 4 * J z * J w * J m := by
    have he : x - (z + w) = m + -((1 / 2 : ℝ) • (z + w)) := by
      dsimp only [m]
      rw [← sub_eq_add_neg, sub_sub, ← add_smul]
      norm_num
    rw [he]
    refine (japaneseBracket_add_le_mul _ _).trans ?_
    rw [japaneseBracket_neg]
    have hj := (bracket_half_shift_le (z + w)).trans (japaneseBracket_add_le_mul z w)
    calc
      2 * J ((1 / 2 : ℝ) • (z + w)) * J m ≤ 2 * (2 * J w * J z) * J m :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj (by norm_num))
          (japaneseBracket_pos m).le
      _ = 4 * J z * J w * J m := by ring
  have hinv : (J m)⁻¹ ≤ 4 * J z * J w * (J (x - (z + w)))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (japaneseBracket_pos _)]
    rw [mul_comm, ← div_eq_mul_inv, div_le_iff₀ (japaneseBracket_pos _)]
    exact hb
  have hz : 1 ≤ J z := one_le_japaneseBracket z
  have hw : 1 ≤ J w := one_le_japaneseBracket w
  have hz₀ : 0 ≤ J z := zero_le_one.trans hz
  have hw₀ : 0 ≤ J w := zero_le_one.trans hw
  have hprod : J z ^ 2 + J w ^ 2 ≤ 2 * (J z ^ 2 * J w ^ 2) := by
    have hz₂ : 1 ≤ J z ^ 2 := one_le_pow₀ hz
    have hw₂ : 1 ≤ J w ^ 2 := one_le_pow₀ hw
    linarith only [le_mul_of_one_le_right (sq_nonneg (J z)) hw₂,
      le_mul_of_one_le_left (sq_nonneg (J w)) hz₂]
  unfold weylComposeAmplitude
  rw [show q z (m + (1 / 2 : ℝ) • w) * q w (m - (1 / 2 : ℝ) • z) - q z m * q w m =
    (q z (m + (1 / 2 : ℝ) • w) - q z m) * q w (m - (1 / 2 : ℝ) • z) +
      q z m * (q w (m - (1 / 2 : ℝ) • z) - q w m) by ring]
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul]
  calc
    _ ≤ (D * (2 * J w) * (J m)⁻¹ * J w) * C +
        C * (D * (2 * J z) * (J m)⁻¹ * J z) :=
      add_le_add (mul_le_mul (hstep z w) (hq _ _) (norm_nonneg _) (by
        positivity [japaneseBracket_pos w, japaneseBracket_pos m]))
        (mul_le_mul (hq _ _) hδ' (norm_nonneg _) hC)
    _ = (2 * C * D) * ((J z ^ 2 + J w ^ 2) * (J m)⁻¹) := by ring
    _ ≤ (2 * C * D) * ((2 * (J z ^ 2 * J w ^ 2)) *
        (4 * J z * J w * (J (x - (z + w)))⁻¹)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul hprod hinv
        (inv_nonneg.mpr (japaneseBracket_pos m).le) (by positivity)) (by positivity)
    _ = _ := by ring

/-- A real order-zero Weyl square has a lower bound for its principal pairing
using only covector differences of the amplitude. The error gains one
inverse Japanese bracket of the input frequency. -/
theorem neg_lpNorm_order_one_error_le_re_weyl_principal_square
    {ν : Measure Space} [IsFiniteMeasure ν] {q : Space → Space → ℂ}
    (hq : Measurable (Function.uncurry q))
    (hν : ν.map (fun z : Space ↦ -z) = ν)
    (hqreal : ∀ z ξ, conj (q (-z) ξ) = q z ξ)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hq₀ : ∀ z ξ, ‖q z ξ‖ ≤ C)
    (hq₁ : ∀ z ξ d, ‖q z (ξ + d) - q z ξ‖ ≤
      D * (2 * japaneseBracket d) * (japaneseBracket ξ)⁻¹ * ‖d‖)
    (hm : Integrable (fun z : Space ↦ japaneseBracket z ^ 3) ν)
    (v : 𝓢(Space, ℂ)) :
    -(16 * C * D * (∫ z, japaneseBracket z ^ 3 ∂ν) ^ 2 *
      lpNorm (fun x ↦ (japaneseBracket x)⁻¹ • v x) 2 volume * lpNorm v 2 volume) ≤
      (∫ x, weylPairIntegral ν ν (fun p ξ ↦ q p.1 ξ * q p.2 ξ) v x * conj (v x)).re := by
  let g (x : Space) := (japaneseBracket x)⁻¹ • v x
  have hgm : Measurable g := (lipschitzWith_japaneseBracket.continuous.measurable.inv).smul
    v.continuous.measurable
  have hv := v.memLp 2 (by norm_num) volume
  have hg : MemLp g 2 volume := hv.mono hgm.aestronglyMeasurable (.of_forall fun x ↦ by
    rw [show ‖g x‖ = (japaneseBracket x)⁻¹ * ‖v x‖ by
      dsimp only [g]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (japaneseBracket_pos x).le)]]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (one_le_japaneseBracket x)))
  let s (p : Space × Space) := p.1 + p.2
  let m (x : Space) (p : Space × Space) := x - (1 / 2 : ℝ) • s p
  let E (x : Space) (p : Space × Space) :=
    (weylComposeAmplitude q q p.1 p.2 (m x p) - q p.1 (m x p) * q p.2 (m x p)) *
      v (x - s p)
  let W (p : Space × Space) := 16 * C * D * (japaneseBracket p.1 ^ 3 * japaneseBracket p.2 ^ 3)
  have hW (p : Space × Space) : 0 ≤ W p := by
    dsimp only [W]
    positivity [japaneseBracket_pos p.1, japaneseBracket_pos p.2]
  have hs : Measurable s := measurable_fst.add measurable_snd
  have he : Measurable (Function.uncurry E) := by
    dsimp only [Function.uncurry, E, m, weylComposeAmplitude]
    fun_prop
  have hWm : Measurable W := by
    have hJ : Measurable (japaneseBracket : Space → ℝ) :=
      lipschitzWith_japaneseBracket.continuous.measurable
    exact measurable_const.mul (((hJ.comp measurable_fst).pow_const 3).mul
      ((hJ.comp measurable_snd).pow_const 3))
  have hdom (x : Space) (p : Space × Space) : ‖E x p‖ ≤ W p * ‖g (x - s p)‖ := by
    dsimp only [E, g]
    rw [norm_mul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (japaneseBracket_pos _).le),
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right
      (norm_weyl_compose_sub_product_le_of_difference hC hD hq₀ hq₁ x p.1 p.2) (norm_nonneg _)
  obtain ⟨hEi, hE₂, hEbound⟩ := memLp_integral_of_norm_le_parametric_shift hs he hWm
    ((hm.mul_prod hm).const_mul (16 * C * D)) hW hgm hg hdom
  have hWint : (∫ p, W p ∂(ν.prod ν)) = 16 * C * D * (∫ z, japaneseBracket z ^ 3 ∂ν) ^ 2 := by
    rw [show (∫ p, W p ∂(ν.prod ν)) = 16 * C * D *
      ∫ p : Space × Space, japaneseBracket p.1 ^ 3 * japaneseBracket p.2 ^ 3 ∂(ν.prod ν)
      from integral_const_mul _ _, integral_prod_mul
      (f := fun z : Space ↦ japaneseBracket z ^ 3) (g := fun z : Space ↦ japaneseBracket z ^ 3), pow_two]
  let A := weylFourierOp ν q
  let P := weylPairIntegral ν ν (fun p ξ ↦ q p.1 ξ * q p.2 ξ) v
  have hA₂ : MemLp (A v) 2 volume := by
    have h := memLp_integral_of_norm_le_parametric_shift (σ := ν) (s := id)
      (K := fun x z ↦ q z (x - (1 / 2 : ℝ) • z) * v (x - z)) measurable_id
      (by fun_prop) (measurable_const (a := C))
      (integrable_const _) (fun _ ↦ hC) v.continuous.measurable hv
      (fun x z ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hq₀ _ _) (norm_nonneg _))
    exact h.2.1
  have hAm : Measurable (A v) := by
    have h : Measurable (fun p : Space × Space ↦ q p.2 (p.1 - (1 / 2 : ℝ) • p.2) *
        v (p.1 - p.2)) := by fun_prop
    exact h.stronglyMeasurable.integral_prod_right'.measurable
  have hAv (x : Space) : ‖A v x‖ ≤ (C * SchwartzMap.seminorm ℝ 0 0 v) * ν.real univ := by
    apply norm_integral_le_of_norm_le_const
    exact .of_forall fun z ↦ by
      rw [norm_mul]
      exact mul_le_mul (hq₀ _ _) (v.norm_le_seminorm ℝ _) (norm_nonneg _) hC
  have hK := integrable_weyl_pairing_of_envelope hq measurable_id hAm v.integrable
    (integrable_const (μ := ν) C) (fun _ ↦ hC) (fun z ξ ↦ hq₀ z ξ) hAv
  simp only [id_eq, ← mul_assoc] at hK
  have hadj := integral_weylFourierOp_mul_conj_eq_of_hermitian hν hqreal hK
  have hAi : Integrable (fun x ↦ A (A v) x * conj (v x)) volume := by
    simpa only [A, weylFourierOp, integral_mul_const] using hK.integral_prod_right
  have hvconj : MemLp (fun x ↦ conj (v x)) 2 volume := hv.mono
    (Complex.continuous_conj.comp v.continuous).aestronglyMeasurable
    (.of_forall fun _ ↦ (Complex.norm_conj _).le)
  have hEi' : Integrable (fun x ↦ (∫ p, E x p ∂(ν.prod ν)) * conj (v x)) volume :=
    hE₂.integrable_mul hvconj
  have hrepr : (fun x ↦ P x * conj (v x)) =ᵐ[volume]
      fun x ↦ A (A v) x * conj (v x) - (∫ p, E x p ∂(ν.prod ν)) * conj (v x) := by
    filter_upwards [hEi] with x hx
    have hqg (z ξ : Space) : ‖q z ξ‖ ≤ C * (1 + ‖z‖ + ‖ξ‖) ^ (0 : ℕ) := by
      simpa only [pow_zero, mul_one] using hq₀ z ξ
    have hi : Integrable (fun z : Space ↦ (1 + ‖z‖) ^ (0 : ℕ)) ν := by
      simp only [pow_zero]
      exact integrable_const _
    have hcomp := weyl_fourier_op_comp hq hq v.continuous.measurable hC hC hqg hqg
      (v.norm_le_seminorm ℝ) (by simpa only [zero_add] using hi) hi x
    have hcompI := integrable_weyl_compose_integrand (μ := ν) (ν := ν)
      hq hq v.continuous.measurable hC hC hqg hqg
      (v.norm_le_seminorm ℝ) (by simpa only [zero_add] using hi) hi x
    have hpEq : P x = A (A v) x - ∫ p, E x p ∂(ν.prod ν) := by
      change P x = weylFourierOp ν q (weylFourierOp ν q v) x - _
      rw [hcomp, ← integral_sub hcompI hx]
      apply integral_congr_ae
      exact .of_forall fun _ ↦ by dsimp only [P, weylPairIntegral, E, m, s]; ring
    rw [hpEq, sub_mul]
  rw [integral_congr_ae hrepr, integral_sub hAi hEi', hadj, Complex.sub_re,
    re_integral_mul_conj_self_eq_lpNorm_sq hA₂]
  have hh := (le_abs_self _).trans (abs_re_integral_mul_conj_le hE₂ hv)
  rw [hWint] at hEbound
  have hh' := hh.trans (mul_le_mul_of_nonneg_right hEbound lpNorm_nonneg)
  linarith only [hh', sq_nonneg (lpNorm (A v) 2 volume)]


private theorem cutoffSqrt_square
    {P : Type*} {B : P × Space → Space →L[ℝ] Space}
    {χ : Space → ℝ} {Q : P × Space × Space × (ℝ × ℝ) → ℝ} {ρ : Space → ℂ}
    (p : P) (H N : ℝ) {t : ℝ} (ht : 0 < t) (ξ y : Space)
    (hx : 0 ≤ χ y * Q (p, y, ‖ξ‖⁻¹ • ξ, twoScaleCoordinates
      (H * Real.sqrt (1 + ⟪ξ, B (p, y) ξ⟫_ℝ)) N)) :
    ((Real.sqrt t : ℂ) * ρ ξ + compactWeylTestWithDirection B
      (fun y ↦ (χ y : ℂ)) ρ (compactWeylSqrtCoefficient χ Q t) p H N ξ y) ^ 2 =
      (t : ℂ) * ρ ξ ^ 2 + compactWeylTestWithDirection B
        (fun y ↦ (χ y : ℂ)) (fun ξ ↦ ρ ξ ^ 2) (fun x ↦ (Q x : ℂ)) p H N ξ y := by
  unfold compactWeylTestWithDirection compactWeylTest
  let x : P × Space × Space × (ℝ × ℝ) :=
    (p, y, ‖ξ‖⁻¹ • ξ, twoScaleCoordinates (H * Real.sqrt (1 + ⟪ξ, B (p, y) ξ⟫_ℝ)) N)
  change ((Real.sqrt t : ℂ) * ρ ξ +
    ρ ξ * ((χ y : ℂ) * compactWeylSqrtCoefficient χ Q t x)) ^ 2 =
      (t : ℂ) * ρ ξ ^ 2 + ρ ξ ^ 2 * ((χ y : ℂ) * (Q x : ℂ))
  have hs := sqrt_add_cutoff_mul_eq_compactWeylSqrtCoefficient ht x hx
  change (Real.sqrt (t + χ y * Q x) : ℂ) = _ at hs
  rw [show (Real.sqrt t : ℂ) * ρ ξ +
    ρ ξ * ((χ y : ℂ) * compactWeylSqrtCoefficient χ Q t x) =
      ρ ξ * ((Real.sqrt t : ℂ) + (χ y : ℂ) * compactWeylSqrtCoefficient χ Q t x) by ring,
    ← hs, mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (add_nonneg ht.le hx)]
  push_cast
  ring

private theorem contDiff_uncurry_compactWeylTestWithDirection
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {A : Set P} {B : P × Space → Space →L[ℝ] Space}
    {χ ρ : Space → ℂ} {Q : P × Space × Space × (ℝ × ℝ) → ℂ}
    {c ε R : ℝ} (hc : 0 < c)
    (hEll : ∀ p ∈ A, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hQ : ContDiff ℝ ∞ Q)
    (hρ : ContDiff ℝ ∞ ρ) (hε : 0 < ε) (hlo : ∀ ξ, ‖ξ‖ < ε → ρ ξ = 0)
    (hhi : ∀ ξ, R ≤ ‖ξ‖ → ρ ξ = 1) {p : P} (hp : p ∈ A) {H N : ℝ}
    (hH : 0 ≤ H) (hN : 0 < N) :
    ContDiff ℝ ∞ (Function.uncurry (compactWeylTestWithDirection B χ ρ Q p H N)) := by
  have hcoord (r : ℝ) (hr : 0 ≤ r) : r / (1 + r) ∈ Icc 0 1 :=
    ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
  have hEll' (y ξ : Space) : 0 ≤ ⟪ξ, B (p, y) ξ⟫_ℝ :=
    (mul_nonneg hc.le (sq_nonneg _)).trans (hEll p hp y ξ)
  apply contDiff_iff_contDiffAt.2
  intro w
  have hQ' : ContDiffAt ℝ ∞ (compactWeylTestLift B χ ρ Q)
      ((p, (japaneseBracket w.1)⁻¹, twoScaleCoordinates
        (H / (japaneseBracket w.1)⁻¹) N), (japaneseBracket w.1)⁻¹ • w.1, w.2) := by
    have hs := inv_nonneg.mpr (japaneseBracket_pos w.1).le
    apply contDiffAt_compactWeylTestLift hc hEll hB hχ hQ hρ hε hlo hhi hp
    · have hj : japaneseBracket w.1 ^ 2 = 1 + ‖w.1‖ ^ 2 :=
        Real.sq_sqrt (by positivity)
      rw [norm_smul, Real.norm_of_nonneg hs, mul_pow,
        show (japaneseBracket w.1)⁻¹ ^ 2 + (japaneseBracket w.1)⁻¹ ^ 2 * ‖w.1‖ ^ 2 =
          (japaneseBracket w.1)⁻¹ ^ 2 * (1 + ‖w.1‖ ^ 2) by ring, ← hj, inv_pow,
        inv_mul_cancel₀ (pow_ne_zero _ (japaneseBracket_pos w.1).ne')]
    · exact hcoord _ (div_nonneg hH hs)
    · exact hcoord _ (div_nonneg (div_nonneg hH hs) hN.le)
  let s := (japaneseBracket w.1)⁻¹
  let L (z : Space × Space) : (P × ℝ × (ℝ × ℝ)) × Space × Space :=
    ((p, s, twoScaleCoordinates (H / s) N), s • z.1, z.2)
  have hL : ContDiff ℝ ∞ L := by dsimp only [L]; fun_prop
  have hE : (compactWeylTestLift B χ ρ Q ∘ L) =
      Function.uncurry (compactWeylTestWithDirection B χ ρ Q p H N) := by
    funext z
    exact compactWeylTestLift_eq_compactWeylTestWithDirection hH hN
      (inv_pos.mpr (japaneseBracket_pos w.1)) (hEll' z.2 z.1)
  rw [← hE]
  exact hQ'.comp w hL.contDiffAt


private noncomputable def shiftWeight (z : Space) : ℝ := japaneseBracket z ^ (-8 : ℤ)

private theorem shiftWeight_pos (z : Space) : 0 < shiftWeight z :=
  zpow_pos (japaneseBracket_pos z) _

private theorem measurable_shiftWeight : Measurable shiftWeight :=
  (lipschitzWith_japaneseBracket.continuous.zpow₀ _
    (fun z ↦ Or.inl (japaneseBracket_pos z).ne')).measurable

private noncomputable def shiftMeasure : Measure Space :=
  ((volume : Measure Space) + Measure.dirac 0).withDensity
    (fun z ↦ ENNReal.ofReal (shiftWeight z))

private theorem integrable_shiftWeight_moment :
    Integrable (fun z : Space ↦ shiftWeight z * japaneseBracket z ^ 3)
      ((volume : Measure Space) + Measure.dirac 0) := by
  apply Integrable.add_measure _ (integrable_dirac eNorm_lt_top)
  refine integrable_japaneseBracket_neg_four.mono'
    (measurable_shiftWeight.mul ((lipschitzWith_japaneseBracket.continuous.measurable :
      Measurable (japaneseBracket : Space → ℝ)).pow_const 3)).aestronglyMeasurable
    (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (shiftWeight_pos z).le
    (pow_nonneg (japaneseBracket_pos z).le _))]
  change japaneseBracket z ^ (-8 : ℤ) * japaneseBracket z ^ ((3 : ℕ) : ℤ) ≤ _
  rw [← zpow_add₀ (japaneseBracket_pos z).ne']
  exact zpow_le_zpow_right₀ (one_le_japaneseBracket z) (by decide)

private theorem isFiniteMeasure_shiftMeasure : IsFiniteMeasure shiftMeasure := by
  apply isFiniteMeasure_withDensity_ofReal
  refine (integrable_shiftWeight_moment.mono' measurable_shiftWeight.aestronglyMeasurable
    (.of_forall fun z ↦ ?_)).hasFiniteIntegral
  rw [Real.norm_of_nonneg (shiftWeight_pos z).le]
  exact le_mul_of_one_le_right (shiftWeight_pos z).le (one_le_pow₀ (one_le_japaneseBracket z))

private theorem integrable_shiftMeasure_moment :
    Integrable (fun z : Space ↦ japaneseBracket z ^ 3) shiftMeasure := by
  apply (integrable_withDensity_iff_integrable_smul' measurable_shiftWeight.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)).2
  simpa only [ENNReal.toReal_ofReal (shiftWeight_pos _).le, smul_eq_mul] using
    integrable_shiftWeight_moment

private theorem map_neg_shiftMeasure :
    shiftMeasure.map (fun z : Space ↦ -z) = shiftMeasure := by
  let σ : Measure Space := volume + Measure.dirac 0
  have hσ : σ.map (fun z : Space ↦ -z) = σ := by
    rw [show σ = volume + Measure.dirac 0 from rfl, Measure.map_add _ _ measurable_neg,
      (Measure.measurePreserving_neg (volume : Measure Space)).map_eq,
      Measure.map_dirac (0 : Space), neg_zero]
  have hmp : MeasurePreserving (fun z : Space ↦ -z) σ σ := ⟨measurable_neg, hσ⟩
  ext S hS
  change (σ.withDensity _).map _ S = σ.withDensity _ S
  rw [Measure.map_apply measurable_neg hS, withDensity_apply _ (measurable_neg hS),
    withDensity_apply _ hS]
  let W (z : Space) := ENNReal.ofReal (shiftWeight z)
  change (∫⁻ z in (fun z : Space ↦ -z) ⁻¹' S, W z ∂σ) = ∫⁻ z in S, W z ∂σ
  rw [← lintegral_indicator (measurable_neg hS), ← lintegral_indicator hS,
    ← hmp.lintegral_comp (measurable_shiftWeight.ennreal_ofReal.indicator hS)]
  apply lintegral_congr
  intro z
  by_cases hz : -z ∈ S
  · rw [indicator_of_mem (show z ∈ (fun z : Space ↦ -z) ⁻¹' S from hz)]
    simp only [indicator_of_mem hz, W, shiftWeight, japaneseBracket_neg]
  · rw [indicator_of_notMem (show z ∉ (fun z : Space ↦ -z) ⁻¹' S from hz)]
    simp only [indicator_of_notMem hz]

private theorem integral_shiftMeasure_div (F : Space → ℂ) :
    (∫ z, F z / (shiftWeight z : ℂ) ∂shiftMeasure) =
      ∫ z, F z ∂((volume : Measure Space) + Measure.dirac 0) := by
  unfold shiftMeasure
  rw [integral_withDensity_eq_integral_toReal_smul measurable_shiftWeight.ennreal_ofReal
    (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  apply integral_congr_ae (.of_forall fun z ↦ ?_)
  rw [ENNReal.toReal_ofReal (shiftWeight_pos z).le, Complex.real_smul, mul_comm,
    div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (shiftWeight_pos z).ne')]

private theorem norm_compactWeylShiftAmplitude_div_le
    (c : Unit × Space → ℂ) (f : Unit × Space × Space → ℂ) {M : ℝ}
    (hc : ∀ ξ, ‖c ((), ξ)‖ ≤ M)
    (hf : ∀ z ξ, ‖𝓕 (fun y ↦ f ((), y, ξ)) z‖ ≤ M * shiftWeight z)
    (z ξ : Space) :
    ‖compactWeylShiftAmplitude c f ((), z, ξ) / (shiftWeight z : ℂ)‖ ≤ M := by
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (shiftWeight_pos z).le,
    div_le_iff₀ (shiftWeight_pos z)]
  by_cases hz : z = 0
  · simpa [hz, compactWeylShiftAmplitude, shiftWeight, japaneseBracket] using hc ξ
  · simpa only [compactWeylShiftAmplitude, ite_eq_right hz] using hf z ξ

private theorem measurable_compactWeylShiftAmplitude_div
    (c : Unit × Space → ℂ) (f : Unit × Space × Space → ℂ)
    (hc : Measurable (fun ξ ↦ c ((), ξ)))
    (hf : Measurable (fun p : Space × Space ↦ f ((), p.2, p.1))) :
    Measurable (Function.uncurry fun z ξ ↦
      compactWeylShiftAmplitude c f ((), z, ξ) / (shiftWeight z : ℂ)) := by
  classical
  let w : Space × Space → ℂ := fun p ↦ f ((), p.2, p.1)
  have hw : Measurable w := hf
  have hF := measurable_spatialFourierSlices (T := Space) (w := w) hw
  let swap : Space × Space → Space × Space := fun p ↦ (p.2, p.1)
  have hswap : Measurable swap := measurable_snd.prodMk measurable_fst
  have hF' := hF.comp hswap
  have hzero : MeasurableSet {p : Space × Space | p.1 = 0} :=
    measurableSet_eq_fun measurable_fst measurable_const
  have hC : Measurable (fun p : Space × Space ↦ c ((), p.2)) := hc.comp measurable_snd
  have hA := @Measurable.ite (Space × Space) ℂ _ _ _ _
    (fun p ↦ p.1 = 0) (Classical.decPred _) hzero hC hF'
  have hd : Measurable (fun p : Space × Space ↦ (shiftWeight p.1 : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (measurable_shiftWeight.comp measurable_fst)
  have hh := hA.div hd
  have hh' : Measurable (fun p : Space × Space ↦
      compactWeylShiftAmplitude c f ((), p.1, p.2) / (shiftWeight p.1 : ℂ)) := by
    convert hh using 1
    funext p
    by_cases hp : p.1 = 0
    · simp only [compactWeylShiftAmplitude, Pi.div_def, ite_eq_left hp]
    · simp only [compactWeylShiftAmplitude, Pi.div_def, ite_eq_right hp, Function.comp_def,
        spatialFourierSlices, swap, w]
  convert hh' using 1
  funext p
  obtain ⟨z, ξ⟩ := p
  rfl


/-- The Weyl pairing of the compact part of a real symbol's pointwise square
has a lower bound from the exterior multiplier and the order-minus-one norm. -/
private theorem neg_lpNorm_error_le_re_weyl_square_of_compact_part
    {K : Set Space} (hK : IsCompact K)
    {c b : Space → ℂ} {f g : Space → Space → ℂ}
    (hc : Measurable c) (hb : Measurable b)
    (hfm : Measurable (Function.uncurry f)) (hgm : Measurable (Function.uncurry g))
    (hfs : ∀ ξ, ContDiff ℝ 8 (f ξ)) (hgs : ∀ ξ, ContDiff ℝ 8 (g ξ))
    (hfK : ∀ ξ, tsupport (f ξ) ⊆ K) (hgK : ∀ ξ, tsupport (g ξ) ⊆ K)
    (hcr : ∀ ξ, conj (c ξ) = c ξ) (hfr : ∀ ξ y, conj (f ξ y) = f ξ y)
    (hsq : ∀ ξ y, (c ξ + f ξ y) ^ 2 = b ξ + g ξ y)
    {C D M t : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hM : 0 ≤ M)
    (hcb : ∀ ξ, ‖c ξ‖ ≤ C) (hbb : ∀ ξ, ‖b ξ‖ ≤ M)
    (hbt : ∀ ξ, (b ξ).re ≤ t)
    (hf : ∀ z ξ, ‖𝓕 (f ξ) z‖ ≤ C * japaneseBracket z ^ (-8 : ℤ))
    (hg : ∀ z ξ, ‖𝓕 (g ξ) z‖ ≤ M * japaneseBracket z ^ (-8 : ℤ))
    (hcd : ∀ ξ d, ‖c (ξ + d) - c ξ‖ ≤
      D * (2 * japaneseBracket d) * (japaneseBracket ξ)⁻¹ * ‖d‖)
    (hfd : ∀ z ξ d, ‖𝓕 (f (ξ + d)) z - 𝓕 (f ξ) z‖ ≤
      (D * japaneseBracket z ^ (-8 : ℤ)) *
        ((2 * japaneseBracket d) * (japaneseBracket ξ)⁻¹ * ‖d‖))
    (v : 𝓢(Space, ℂ)) :
    -(16 * C * D * (∫ z, japaneseBracket z ^ 3 ∂shiftMeasure) ^ 2 *
        lpNorm (fun x ↦ (japaneseBracket x)⁻¹ • v x) 2 volume * lpNorm v 2 volume) -
      t * lpNorm v 2 volume ^ 2 ≤
      (∫ x, weylFourierOp volume (fun z ξ ↦ 𝓕 (g ξ) z) v x * conj (v x)).re := by
  let _ := isFiniteMeasure_shiftMeasure
  let a₀ := fun z ξ ↦ compactWeylShiftAmplitude (fun p : Unit × Space ↦ c p.2)
    (fun p : Unit × Space × Space ↦ f p.2.2 p.2.1) ((), z, ξ)
  let b₀ := fun z ξ ↦ compactWeylShiftAmplitude (fun p : Unit × Space ↦ b p.2)
    (fun p : Unit × Space × Space ↦ g p.2.2 p.2.1) ((), z, ξ)
  let a (z ξ : Space) := a₀ z ξ / (shiftWeight z : ℂ)
  let q (z ξ : Space) := b₀ z ξ / (shiftWeight z : ℂ)
  have ha : Measurable (Function.uncurry a) := measurable_compactWeylShiftAmplitude_div _ _ hc hfm
  have hq : Measurable (Function.uncurry q) := measurable_compactWeylShiftAmplitude_div _ _ hb hgm
  have ha₀ (z ξ : Space) : ‖a z ξ‖ ≤ C :=
    norm_compactWeylShiftAmplitude_div_le _ _ hcb hf z ξ
  have hq₀ (z ξ : Space) : ‖q z ξ‖ ≤ M :=
    norm_compactWeylShiftAmplitude_div_le _ _ hbb hg z ξ
  have har (z ξ : Space) : conj (a (-z) ξ) = a z ξ := by
    have he := conj_compactWeylShiftAmplitude_neg (fun p : Unit × Space ↦ c p.2)
      (fun p : Unit × Space × Space ↦ f p.2.2 p.2.1)
      (fun _ ↦ hcr) (fun _ y ξ ↦ hfr ξ y) () z ξ
    dsimp only [a, a₀]
    rw [map_div₀, he, Complex.conj_ofReal]
    simp only [shiftWeight, japaneseBracket_neg]
  have ha₁ (z ξ d : Space) : ‖a z (ξ + d) - a z ξ‖ ≤
      D * (2 * japaneseBracket d) * (japaneseBracket ξ)⁻¹ * ‖d‖ := by
    dsimp only [a, a₀]
    rw [← sub_div, norm_div, Complex.norm_real, Real.norm_of_nonneg (shiftWeight_pos z).le,
      div_le_iff₀ (shiftWeight_pos z)]
    by_cases hz : z = 0
    · simpa [hz, compactWeylShiftAmplitude, shiftWeight, japaneseBracket] using hcd ξ d
    · change ‖compactWeylShiftAmplitude _ _ ((), z, ξ + d) -
          compactWeylShiftAmplitude _ _ ((), z, ξ)‖ ≤ _
      simp only [compactWeylShiftAmplitude, ite_eq_right hz]
      refine (hfd z ξ d).trans_eq ?_
      unfold shiftWeight
      ring
  have hsym {d : Space → ℂ} {k : Space → Space → ℂ}
      (hks : ∀ ξ, ContDiff ℝ 8 (k ξ)) (hkK : ∀ ξ, tsupport (k ξ) ⊆ K) (ξ y : Space) :
      (∫ z, shiftPhase z y *
        (compactWeylShiftAmplitude (fun p : Unit × Space ↦ d p.2)
          (fun p : Unit × Space × Space ↦ k p.2.2 p.2.1) ((), z, ξ) /
            (shiftWeight z : ℂ)) ∂shiftMeasure) = d ξ + k ξ y := by
    simp_rw [← mul_div_assoc]
    rw [integral_shiftMeasure_div]
    exact integral_compactWeylShiftAmplitude _ _ () y ξ (hks ξ)
      (hK.of_isClosed_subset isClosed_closure (hkK ξ))
  have hsym' (ξ y : Space) :
      (∫ z, shiftPhase z y * a z ξ ∂shiftMeasure) ^ 2 =
        ∫ z, shiftPhase z y * q z ξ ∂shiftMeasure := by
    change (∫ z, shiftPhase z y * (a₀ z ξ / (shiftWeight z : ℂ)) ∂shiftMeasure) ^ 2 =
        ∫ z, shiftPhase z y * (b₀ z ξ / (shiftWeight z : ℂ)) ∂shiftMeasure
    rw [show (∫ z, shiftPhase z y * (a₀ z ξ / (shiftWeight z : ℂ)) ∂shiftMeasure) =
      c ξ + f ξ y from hsym hfs hfK ξ y,
      show (∫ z, shiftPhase z y * (b₀ z ξ / (shiftWeight z : ℂ)) ∂shiftMeasure) =
        b ξ + g ξ y from hsym hgs hgK ξ y]
    exact hsq ξ y
  have hEq := integral_weyl_principal_square_eq_of_shift_envelopes ha hq
    (integrable_const (μ := shiftMeasure) C) (integrable_const (μ := shiftMeasure) M)
    (fun _ ↦ hC) (fun _ ↦ hM) ha₀ hq₀ hsym' v v
  have hL := neg_lpNorm_order_one_error_le_re_weyl_principal_square ha map_neg_shiftMeasure
    har hC hD ha₀ ha₁ integrable_shiftMeasure_moment v
  rw [hEq] at hL
  have hqop : weylFourierOp shiftMeasure q v =
      weylFourierOp ((volume : Measure Space) + Measure.dirac 0) b₀ v :=
    weylFourierOp_withDensity_div measurable_shiftWeight shiftWeight_pos b₀ v
  have hv := v.memLp 2 (by norm_num) volume
  have hvconj : MemLp (fun x ↦ conj (v x)) 2 volume := hv.mono
    (Complex.continuous_conj.comp v.continuous).aestronglyMeasurable
    (.of_forall fun _ ↦ (Complex.norm_conj _).le)
  have hi (x : Space) : Integrable
      (fun z : Space ↦ 𝓕 (g (x - (1 / 2 : ℝ) • z)) z * v (x - z)) := by
    have hmeas := measurable_spatialFourierSlices hgm
    have hW : Integrable shiftWeight := integrable_shiftWeight_moment.left_of_add_measure.mono'
      measurable_shiftWeight.aestronglyMeasurable (.of_forall fun z ↦ by
        rw [Real.norm_of_nonneg (shiftWeight_pos z).le]
        exact le_mul_of_one_le_right (shiftWeight_pos z).le (one_le_pow₀ (one_le_japaneseBracket z)))
    refine ((hW.const_mul M).mul_const (SchwartzMap.seminorm ℝ 0 0 v)).mono' ?_
      (.of_forall fun z ↦ ?_)
    · exact ((hmeas.comp ((measurable_const.sub (measurable_id.const_smul
        (1 / 2 : ℝ))).prodMk measurable_id)).mul
        (v.continuous.measurable.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
    · rw [norm_mul]
      exact mul_le_mul (hg _ _) (v.norm_le_seminorm ℝ _) (norm_nonneg _)
        (mul_nonneg hM (shiftWeight_pos z).le)
  have hsplit (x : Space) : weylFourierOp shiftMeasure q v x = b x * v x +
      weylFourierOp volume (fun z ξ ↦ 𝓕 (g ξ) z) v x := by
    rw [hqop]
    exact weylFourierOp_compactWeylShiftAmplitude _ _ () v x (hi x)
  let V := weylFourierOp volume (fun z ξ ↦ 𝓕 (g ξ) z) v
  have hb₂ : MemLp (fun x ↦ b x * v x) 2 volume := by
    refine (hv.const_smul M).mono (hb.mul v.continuous.measurable).aestronglyMeasurable
      (.of_forall fun x ↦ ?_)
    change ‖b x * v x‖ ≤ ‖M • v x‖
    rw [norm_mul, norm_smul, Real.norm_of_nonneg hM]
    exact mul_le_mul_of_nonneg_right (hbb x) (norm_nonneg _)
  have hq₂ : MemLp (weylFourierOp shiftMeasure q v) 2 volume := by
    have h := @memLp_integral_of_norm_le_parametric_shift Space _ shiftMeasure _
      id (fun x z ↦ q z (x - (1 / 2 : ℝ) • z) * v (x - z)) (fun _ ↦ M) v
      measurable_id (by fun_prop) measurable_const (integrable_const _) (fun _ ↦ hM)
      v.continuous.measurable hv
      (fun x z ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hq₀ _ _) (norm_nonneg _))
    exact h.2.1
  have hV : MemLp V 2 volume := by
    refine (hq₂.sub hb₂).ae_eq (.of_forall fun x ↦ ?_)
    change weylFourierOp shiftMeasure q v x - b x * v x = _
    rw [hsplit, add_sub_cancel_left]
  have hbi := hb₂.integrable_mul hvconj
  have hVi := hV.integrable_mul hvconj
  change _ ≤ (∫ x, weylFourierOp shiftMeasure q v x * conj (v x)).re at hL
  simp_rw [hsplit, add_mul] at hL
  change _ ≤ (∫ x, (b x * v x) * conj (v x) + V x * conj (v x)).re at hL
  change Integrable (fun x ↦ b x * v x * conj (v x)) volume at hbi
  change Integrable (fun x ↦ V x * conj (v x)) volume at hVi
  rw [integral_add hbi hVi, Complex.add_re] at hL
  have hbr : (∫ x, (b x * v x) * conj (v x)).re ≤ t * lpNorm v 2 volume ^ 2 := by
    change Complex.reCLM (∫ x, (b x * v x) * conj (v x)) ≤ _
    rw [← Complex.reCLM.integral_comp_comm hbi]
    have hvI := hv.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
    have hn : (∫ x, ‖v x‖ ^ 2) = lpNorm v 2 volume ^ 2 := by
      rw [← re_integral_mul_conj_self_eq_lpNorm_sq hv]
      simp_rw [Complex.mul_conj, ← Complex.sq_norm]
      rw [integral_complex_ofReal]
      simp only [Complex.ofReal_re]
    rw [← hn, ← integral_const_mul]
    apply integral_mono (Complex.reCLM.integrable_comp hbi) (hvI.const_mul t)
    intro x
    simp only [Complex.reCLM_apply, mul_assoc, Complex.mul_conj, ← Complex.sq_norm,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_le_mul_of_nonneg_right (hbt x) (sq_nonneg _)
  linarith only [hL, hbr]


private theorem exists_norm_sub_le_of_eq_const_outside_ball {f : Space → ℂ} {a : ℂ} {R : ℝ}
    (hf : ContDiff ℝ ∞ f) (ha : ∀ ξ, R ≤ ‖ξ‖ → f ξ = a) :
    ∃ D ≥ 0, ∀ ξ d : Space, ‖f (ξ + d) - f ξ‖ ≤
      D * (2 * japaneseBracket d) * (japaneseBracket ξ)⁻¹ * ‖d‖ := by
  let F (ξ : Space) := japaneseBracket ξ * ‖fderiv ℝ f ξ‖
  have hF : Continuous F := lipschitzWith_japaneseBracket.continuous.mul
    (hf.continuous_fderiv (by simp)).norm
  obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : Space) R).exists_bound_of_continuousOn hF.continuousOn
  have hder (ξ : Space) : ‖fderiv ℝ f ξ‖ ≤ max D 0 * (japaneseBracket ξ)⁻¹ := by
    by_cases hξ : ‖ξ‖ ≤ R
    · have hmem : ξ ∈ Metric.closedBall (0 : Space) R := by
        rwa [Metric.mem_closedBall, dist_zero_right]
      have h := (hD ξ hmem).trans (le_max_left D 0)
      change ‖japaneseBracket ξ * ‖fderiv ℝ f ξ‖‖ ≤ _ at h
      rw [Real.norm_of_nonneg (mul_nonneg (japaneseBracket_pos ξ).le (norm_nonneg _)), mul_comm] at h
      rwa [← div_eq_mul_inv, le_div_iff₀ (japaneseBracket_pos ξ)]
    · have he : f =ᶠ[𝓝 ξ] fun _ : Space ↦ a := by
        filter_upwards [continuousAt_const.eventually_lt continuous_norm.continuousAt (lt_of_not_ge hξ)]
          with x hx
        exact ha x hx.le
      rw [he.fderiv_eq, fderiv_const_apply, norm_zero]
      exact mul_nonneg (le_max_right _ _) (inv_nonneg.mpr (japaneseBracket_pos ξ).le)
  refine ⟨max D 0, le_max_right _ _, fun ξ d ↦ ?_⟩
  have hb (z : Space) (hz : z ∈ segment ℝ ξ (ξ + d)) :
      ‖fderiv ℝ f z‖ ≤ max D 0 * (2 * japaneseBracket d) * (japaneseBracket ξ)⁻¹ := by
    rw [segment_eq_image_lineMap] at hz
    obtain ⟨s, hs, rfl⟩ := hz
    rw [AffineMap.lineMap_apply_module', add_sub_cancel_left]
    have h := japaneseBracket_add_smul_rpow_le ξ d
      (s := s) (by rw [abs_of_nonneg hs.1]; exact hs.2) (-1)
    rw [abs_neg, abs_one, Real.rpow_one, Real.rpow_neg_one, Real.rpow_neg_one,
      add_comm ξ] at h
    exact (hder _).trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h (le_max_right D 0))
  simpa only [add_sub_cancel_left] using
    (convex_segment (𝕜 := ℝ) ξ (ξ + d)).norm_image_sub_le_of_norm_fderiv_le
      (fun _ _ ↦ (hf.differentiable (by simp)).differentiableAt) hb
      (left_mem_segment ℝ _ _) (right_mem_segment ℝ _ _)

private theorem tsupport_compactWeyl_eval_subset
    {P : Type*} {B : P × Space → Space →L[ℝ] Space}
    {χ ρ : Space → ℂ} {Q : P × Space × Space × (ℝ × ℝ) → ℂ}
    {K : Set Space} (hχK : tsupport χ ⊆ K) (p : P) (H N : ℝ) (ξ : Space) :
    tsupport (compactWeylTestWithDirection B χ ρ Q p H N ξ) ⊆ K :=
  tsupport_mul_subset_right.trans (tsupport_mul_subset_left.trans hχK)

private theorem exists_uniform_fourier_bound_compactWeyl_eval
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {A : Set P} {K : Set Space} {B : P × Space → Space →L[ℝ] Space}
    {χ ρ : Space → ℂ} {Q : P × Space × Space × (ℝ × ℝ) → ℂ} {c ε R : ℝ}
    (hA : IsCompact A) (hK : IsCompact K) (hc : 0 < c)
    (hEll : ∀ p ∈ A, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K)
    (hQ : ContDiff ℝ ∞ Q) (hρ : ContDiff ℝ ∞ ρ)
    (hε : 0 < ε) (hlo : ∀ ξ, ‖ξ‖ < ε → ρ ξ = 0) (hhi : ∀ ξ, R ≤ ‖ξ‖ → ρ ξ = 1) :
    ∃ C ≥ 0, ∀ p ∈ A, ∀ H ≥ 0, ∀ N > 0, ∀ z ξ,
      ‖𝓕 (compactWeylTestWithDirection B χ ρ Q p H N ξ) z‖ ≤ C * shiftWeight z := by
  have hj (j : Fin 9) := exists_uniform_mixed_jet_compactWeylTestWithDirection
    hA hK hc hEll hB hχ hχK hQ hρ hε hlo hhi 0 (j : ℕ)
  choose D hD hj using hj
  let M := ∑ j, D j
  have hconstant : 0 ≤ compactFourierDecayConstant 4 K := by
    unfold compactFourierDecayConstant
    positivity
  refine ⟨compactFourierDecayConstant 4 K * M,
    mul_nonneg hconstant (Finset.sum_nonneg fun j _ ↦ hD j), ?_⟩
  intro p hp H hH N hN z ξ
  have hs := contDiff_uncurry_compactWeylTestWithDirection hc hEll hB hχ hQ hρ hε hlo hhi hp hH hN
  have hslice : ContDiff ℝ 8 (compactWeylTestWithDirection B χ ρ Q p H N ξ) :=
    (hs.comp (contDiff_const.prodMk (contDiff_id : ContDiff ℝ ∞ id))).of_le (by simp)
  refine norm_fourier_le_compact_derivative_bound (n := 4) hK hslice
    (tsupport_compactWeyl_eval_subset hχK p H N ξ) ?_ z
  intro j hj₀ y
  let i : Fin 9 := ⟨j, Nat.lt_succ_of_le hj₀⟩
  have h := hj i p hp H hH N hN ξ y
  rw [norm_iteratedFDeriv_zero, pow_zero, mul_one] at h
  exact h.trans (Finset.single_le_sum (fun k _ ↦ hD k) (Finset.mem_univ i))

/-- Uniform lower bound for the actual spatial Weyl pairing of a nonnegative
compactified test. The frequency cutoff is squared, as it is in the principal
symbol of the real Weyl square. -/
theorem exists_lower_bound_re_weyl_evaluated
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {A : Set P} {K : Set Space} {B : P × Space → Space →L[ℝ] Space}
    {χ ρ : Space → ℝ} {Q : P × Space × Space × (ℝ × ℝ) → ℝ} {c ε R t : ℝ}
    (hA : IsCompact A) (hK : IsCompact K) (hc : 0 < c)
    (hEll : ∀ p ∈ A, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K)
    (hQ : ContDiff ℝ ∞ Q) (ht : 0 < t) (hρ : ContDiff ℝ ∞ ρ)
    (hρb : ∀ ξ, |ρ ξ| ≤ 1) (hε : 0 < ε)
    (hlo : ∀ ξ, ‖ξ‖ < ε → ρ ξ = 0) (hhi : ∀ ξ, R ≤ ‖ξ‖ → ρ ξ = 1)
    (hpos : ∀ p ∈ A, ∀ y d, ‖d‖ ≤ 1 → ∀ u ∈ Icc (0 : ℝ) 1, ∀ l ∈ Icc (0 : ℝ) 1,
      0 ≤ χ y * Q (p, y, d, u, l)) :
    ∃ C ≥ 0, ∀ p ∈ A, ∀ H ≥ 0, ∀ N > 0, ∀ v : 𝓢(Space, ℂ),
      -(C * lpNorm (fun x ↦ (japaneseBracket x)⁻¹ • v x) 2 volume * lpNorm v 2 volume) -
        t * lpNorm v 2 volume ^ 2 ≤
        (∫ x, weylFourierOp volume (fun z ξ ↦ 𝓕 (compactWeylTestWithDirection B
          (fun y ↦ (χ y : ℂ)) (fun ξ ↦ (ρ ξ : ℂ) ^ 2) (fun x ↦ (Q x : ℂ)) p H N ξ) z)
          v x * conj (v x)).re := by
  let χc (y : Space) := (χ y : ℂ)
  let ρc (ξ : Space) := (ρ ξ : ℂ)
  let ρ₂ (ξ : Space) := ρc ξ ^ 2
  let Qc (x : P × Space × Space × (ℝ × ℝ)) := (Q x : ℂ)
  let E (ξ : Space) := (Real.sqrt t : ℂ) * ρc ξ
  let F (ξ : Space) := (t : ℂ) * ρ₂ ξ
  have hχc : ContDiff ℝ ∞ χc := Complex.ofRealCLM.contDiff.comp hχ
  have hρc : ContDiff ℝ ∞ ρc := Complex.ofRealCLM.contDiff.comp hρ
  have hρ₂ : ContDiff ℝ ∞ ρ₂ := hρc.pow 2
  have hQc : ContDiff ℝ ∞ Qc := Complex.ofRealCLM.contDiff.comp hQ
  have hχK' : tsupport χc ⊆ K :=
    by
    apply subset_trans _ hχK
    apply closure_mono
    intro y hy h
    exact hy (by simp [χc, h])
  have hloc (ξ : Space) (h : ‖ξ‖ < ε) : ρc ξ = 0 := by simp only [ρc, hlo ξ h, Complex.ofReal_zero]
  have hhic (ξ : Space) (h : R ≤ ‖ξ‖) : ρc ξ = 1 := by simp only [ρc, hhi ξ h, Complex.ofReal_one]
  have hlo₂ (ξ : Space) (h : ‖ξ‖ < ε) : ρ₂ ξ = 0 := by simp only [ρ₂, hloc ξ h, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  have hhi₂ (ξ : Space) (h : R ≤ ‖ξ‖) : ρ₂ ξ = 1 := by simp only [ρ₂, hhic ξ h, one_pow]
  have hroot := contDiff_compactWeylSqrtCoefficient hχ hQ ht
  obtain ⟨C₀, hC₀, hCroot⟩ := exists_uniform_fourier_bound_compactWeyl_eval
    hA hK hc hEll hB hχc hχK' hroot hρc hε hloc hhic
  obtain ⟨M₀, hM₀, hMtest⟩ := exists_uniform_fourier_bound_compactWeyl_eval
    hA hK hc hEll hB hχc hχK' hQc hρ₂ hε hlo₂ hhi₂
  obtain ⟨D₀, hD₀, hDroot⟩ := exists_fourier_difference_bound_compactWeylSqrtCoefficient
    hA hK hc hEll hB hχ hχK hQ ht hρc hε hloc hhic 4
  have hE : ContDiff ℝ ∞ E := contDiff_const.mul hρc
  have hF : ContDiff ℝ ∞ F := contDiff_const.mul hρ₂
  obtain ⟨D₁, hD₁, hDE⟩ := exists_norm_sub_le_of_eq_const_outside_ball hE
    (a := (Real.sqrt t : ℂ)) (R := R) (fun ξ h ↦ by simp only [E, hhic ξ h, mul_one])
  let C := max C₀ (Real.sqrt t)
  let D := max D₀ D₁
  let M := max M₀ t
  have hC : 0 ≤ C := hC₀.trans (le_max_left _ _)
  have hD : 0 ≤ D := hD₀.trans (le_max_left _ _)
  have hM : 0 ≤ M := hM₀.trans (le_max_left _ _)
  refine ⟨16 * C * D * (∫ z, japaneseBracket z ^ 3 ∂shiftMeasure) ^ 2,
    by positivity, fun p hp H hH N hN v ↦ ?_⟩
  let f := compactWeylTestWithDirection B χc ρc (compactWeylSqrtCoefficient χ Q t) p H N
  let g := compactWeylTestWithDirection B χc ρ₂ Qc p H N
  have hfs := contDiff_uncurry_compactWeylTestWithDirection hc hEll hB hχc hroot hρc
    hε hloc hhic hp hH hN
  have hgs := contDiff_uncurry_compactWeylTestWithDirection hc hEll hB hχc hQc hρ₂
    hε hlo₂ hhi₂ hp hH hN
  have hfs' (ξ : Space) : ContDiff ℝ 8 (f ξ) :=
    (hfs.comp (contDiff_const.prodMk (contDiff_id : ContDiff ℝ ∞ id))).of_le (by simp)
  have hgs' (ξ : Space) : ContDiff ℝ 8 (g ξ) :=
    (hgs.comp (contDiff_const.prodMk (contDiff_id : ContDiff ℝ ∞ id))).of_le (by simp)
  have hEreal (ξ : Space) : conj (E ξ) = E ξ := by
    simp only [E, ρc, map_mul, Complex.conj_ofReal]
  have hfreal (ξ y : Space) : conj (f ξ y) = f ξ y := by
    simp only [f, compactWeylTestWithDirection, compactWeylTest, χc, ρc,
      compactWeylSqrtCoefficient, map_mul, Complex.conj_ofReal]
  have hsq (ξ y : Space) : (E ξ + f ξ y) ^ 2 = F ξ + g ξ y := by
    apply cutoffSqrt_square p H N ht
    have hd : ‖‖ξ‖⁻¹ • ξ‖ ≤ 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
      rcases eq_or_lt_of_le (norm_nonneg ξ) with hz | hz
      · simp only [← hz, inv_zero, mul_zero, zero_le_one]
      · exact (inv_mul_le_one₀ hz).2 le_rfl
    let k := H * Real.sqrt (1 + ⟪ξ, B (p, y) ξ⟫_ℝ)
    have hk : 0 ≤ k := mul_nonneg hH (Real.sqrt_nonneg _)
    have hcoord (r : ℝ) (hr : 0 ≤ r) : r / (1 + r) ∈ Icc 0 1 :=
      ⟨by positivity, (div_le_one (by positivity)).2 (by linarith)⟩
    exact hpos p hp y _ hd _ (hcoord k hk) _ (hcoord (k / N) (div_nonneg hk hN.le))
  have hEb (ξ : Space) : ‖E ξ‖ ≤ C := by
    simp only [E, ρc, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg t)]
    exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) (hρb ξ)).trans (le_max_right _ _)
  have hFρ (ξ : Space) : |ρ ξ| ^ 2 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hρb ξ) 2
  have hFb (ξ : Space) : ‖F ξ‖ ≤ M := by
    simp only [F, ρ₂, ρc, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ht.le]
    exact (mul_le_of_le_one_right ht.le (hFρ ξ)).trans (le_max_right _ _)
  have hFt (ξ : Space) : (F ξ).re ≤ t := by
    rw [show F ξ = (↑(t * ρ ξ ^ 2) : ℂ) by push_cast; rfl, Complex.ofReal_re]
    exact mul_le_of_le_one_right ht.le (by simpa only [sq_abs] using hFρ ξ)
  have hf₀ (z ξ : Space) : ‖𝓕 (f ξ) z‖ ≤ C * japaneseBracket z ^ (-8 : ℤ) :=
    (hCroot p hp H hH N hN z ξ).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (shiftWeight_pos z).le)
  have hg₀ (z ξ : Space) : ‖𝓕 (g ξ) z‖ ≤ M * japaneseBracket z ^ (-8 : ℤ) :=
    (hMtest p hp H hH N hN z ξ).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (shiftWeight_pos z).le)
  have hEd (ξ d : Space) : ‖E (ξ + d) - E ξ‖ ≤
      D * (2 * japaneseBracket d) * (japaneseBracket ξ)⁻¹ * ‖d‖ := by
    refine (hDE ξ d).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right D₀ D₁)
        (by positivity [japaneseBracket_pos d])) (inv_nonneg.mpr (japaneseBracket_pos ξ).le))
      (norm_nonneg _))
  have hfd (z ξ d : Space) : ‖𝓕 (f (ξ + d)) z - 𝓕 (f ξ) z‖ ≤
      (D * japaneseBracket z ^ (-8 : ℤ)) *
        ((2 * japaneseBracket d) * (japaneseBracket ξ)⁻¹ * ‖d‖) := by
    have h := hDroot p hp H hH N hN z ξ d
    change _ ≤ (D₀ * japaneseBracket z ^ (-8 : ℤ)) *
      ((2 * japaneseBracket d) * (japaneseBracket ξ)⁻¹ * ‖d‖) at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (shiftWeight_pos z).le)
      (by positivity [japaneseBracket_pos d, japaneseBracket_pos ξ]))
  exact neg_lpNorm_error_le_re_weyl_square_of_compact_part hK hE.continuous.measurable
    hF.continuous.measurable hfs.continuous.measurable hgs.continuous.measurable hfs' hgs'
    (tsupport_compactWeyl_eval_subset hχK' p H N) (tsupport_compactWeyl_eval_subset hχK' p H N)
    hEreal hfreal hsq hC hD hM hEb hFb hFt hf₀ hg₀ hEd hfd v


private theorem lpNorm_two_sq_eq_integral {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {u : X → ℂ} (hu : AEStronglyMeasurable u μ) :
    lpNorm u 2 μ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) ENNReal.ofNat_ne_top hu]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, ← one_div, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)]

private theorem neg_quadratic_le_re_integral_of_slice_estimate
    {T : Type*} [MeasurableSpace T] {τ : Measure T} [SFinite τ] {u g : T × Space → ℂ}
    (hu : MemLp u 2 (τ.prod volume)) (hg : MemLp g 2 (τ.prod volume))
    {J : T × Space → ℂ} (hJ : Integrable J (τ.prod volume)) {C t α : ℝ} (hα : 0 < α)
    (h : ∀ s, -(C * lpNorm (fun x ↦ g (s, x)) 2 volume * lpNorm (fun x ↦ u (s, x)) 2 volume) -
      t * lpNorm (fun x ↦ u (s, x)) 2 volume ^ 2 ≤ (∫ x, J (s, x)).re) :
    -((t + α) * lpNorm u 2 (τ.prod volume) ^ 2 +
      C ^ 2 / (4 * α) * lpNorm g 2 (τ.prod volume) ^ 2) ≤
      (∫ x, J x ∂(τ.prod volume)).re := by
  have huI := hu.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hgI := hg.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)
  have hJR := Complex.reCLM.integrable_comp hJ
  have hs (a b : ℝ) : C * a * b ≤ α * b ^ 2 + C ^ 2 / (4 * α) * a ^ 2 := by
    calc
      _ ≤ (α * b ^ 2 * (4 * α) + C ^ 2 * a ^ 2) / (4 * α) := by
        apply (le_div_iff₀ (show 0 < 4 * α by positivity)).2
        nlinarith only [sq_nonneg (2 * α * b - C * a)]
      _ = _ := by field_simp
  have hb : ∀ᵐ s ∂τ,
      -((t + α) * ∫ x, ‖u (s, x)‖ ^ 2) -
        (C ^ 2 / (4 * α)) * (∫ x, ‖g (s, x)‖ ^ 2) ≤ ∫ x, (J (s, x)).re := by
    filter_upwards [hu.aestronglyMeasurable.prodMk_left, hg.aestronglyMeasurable.prodMk_left,
      hJ.prod_right_ae] with s hsu hsg hsJ
    have h' := hs (lpNorm (fun x ↦ g (s, x)) 2 volume) (lpNorm (fun x ↦ u (s, x)) 2 volume)
    have hh := h s
    change _ ≤ Complex.reCLM (∫ x, J (s, x)) at hh
    rw [← Complex.reCLM.integral_comp_comm hsJ] at hh
    rw [lpNorm_two_sq_eq_integral hsu, lpNorm_two_sq_eq_integral hsg] at h'
    rw [lpNorm_two_sq_eq_integral hsu] at hh
    change _ ≤ ∫ x, Complex.reCLM (J (s, x))
    linarith only [h', hh]
  have hInt := integral_mono_ae ((huI.integral_prod_left.const_mul (t + α)).neg.sub
    (hgI.integral_prod_left.const_mul (C ^ 2 / (4 * α)))) hJR.integral_prod_left hb
  change (∫ s, (-((t + α) * (∫ x : Space, ‖u (s, x)‖ ^ 2)) -
    (C ^ 2 / (4 * α)) * (∫ x : Space, ‖g (s, x)‖ ^ 2)) ∂τ) ≤
      (∫ s, (∫ x : Space, Complex.reCLM (J (s, x))) ∂τ) at hInt
  have hUi : Integrable (fun s ↦ -((t + α) * (∫ x : Space, ‖u (s, x)‖ ^ 2))) τ :=
    (huI.integral_prod_left.const_mul (t + α)).neg
  have hGi : Integrable (fun s ↦ (C ^ 2 / (4 * α)) * (∫ x : Space, ‖g (s, x)‖ ^ 2)) τ :=
    hgI.integral_prod_left.const_mul _
  rw [integral_sub hUi hGi, integral_neg, integral_const_mul, integral_const_mul,
    ← integral_prod _ huI, ← integral_prod _ hgI, ← integral_prod _ hJR] at hInt
  change _ ≤ Complex.reCLM (∫ x, J x ∂(τ.prod volume))
  rw [← Complex.reCLM.integral_comp_comm hJ, lpNorm_two_sq_eq_integral hu.aestronglyMeasurable,
    lpNorm_two_sq_eq_integral hg.aestronglyMeasurable]
  linarith only [hInt]

/-- The joint time–frequency Weyl pairing with the actual Fourier density of
the evaluated test and its squared direction cutoff. -/
@[expose] noncomputable def evaluatedWeylPairing
    {P T : Type*} [MeasurableSpace T]
    (τ : Measure T) (B : P × Space → Space →L[ℝ] Space) (χ ρ : Space → ℝ)
    (Q : P × Space × Space × (ℝ × ℝ) → ℝ) (p : T → P) (H N : T → ℝ)
    (u : T × Space → ℂ) : ℝ :=
  (∫ x, timeWeylShiftIntegral volume (fun q : T × Space × Space ↦
    𝓕 (compactWeylTestWithDirection B (fun y ↦ (χ y : ℂ)) (fun ξ ↦ (ρ ξ : ℂ) ^ 2)
      (fun r ↦ (Q r : ℂ)) (p q.1) (H q.1) (N q.1) q.2.2) q.2.1) u x *
        conj (u x) ∂(τ.prod volume)).re

/-- Nonnegative compactified tests have asymptotically nonnegative Weyl pairings
on bounded sequences of Schwartz frequency slices that escape bounded frequencies. -/
theorem eventually_neg_le_evaluatedWeylPairing
    {P T : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [MeasurableSpace P] [BorelSpace P] [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {A : Set P} {K : Set Space} {B : P × Space → Space →L[ℝ] Space}
    {χ ρ : Space → ℝ} {Q : P × Space × Space × (ℝ × ℝ) → ℝ} {c ε R : ℝ}
    (hA : IsCompact A) (hK : IsCompact K) (hc : 0 < c)
    (hEll : ∀ p ∈ A, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K)
    (hQ : ContDiff ℝ ∞ Q) (hρ : ContDiff ℝ ∞ ρ) (hρb : ∀ ξ, |ρ ξ| ≤ 1)
    (hε : 0 < ε) (hlo : ∀ ξ, ‖ξ‖ < ε → ρ ξ = 0) (hhi : ∀ ξ, R ≤ ‖ξ‖ → ρ ξ = 1)
    (hpos : ∀ p ∈ A, ∀ y d, ‖d‖ ≤ 1 → ∀ u ∈ Icc (0 : ℝ) 1, ∀ l ∈ Icc (0 : ℝ) 1,
      0 ≤ χ y * Q (p, y, d, u, l))
    {p : ℕ → T → P} {H N : ℕ → T → ℝ} (hp : ∀ n, Measurable (p n))
    (hpA : ∀ n s, p n s ∈ A) (hHm : ∀ n, Measurable (H n)) (hH : ∀ n s, 0 ≤ H n s)
    (hNm : ∀ n, Measurable (N n)) (hN : ∀ n s, 0 < N n s) (w : ℕ → T → 𝓢(Space, ℂ))
    (hw : ∀ n, Measurable (fun q : T × Space ↦ w n q.1 q.2)) :
    let u (n : ℕ) (q : T × Space) := w n q.1 q.2
    free_of_bounded_frequencies (τ.prod volume) u →
      ∀ δ > 0, ∀ᶠ n in atTop,
        -δ ≤ evaluatedWeylPairing τ B χ ρ Q (p n) (H n) (N n) (u n) := by
  intro u hu δ hδ
  let χc (y : Space) := (χ y : ℂ)
  let ρ₂ (ξ : Space) := (ρ ξ : ℂ) ^ 2
  let Qc (q : P × Space × Space × (ℝ × ℝ)) := (Q q : ℂ)
  let d (ξ : Space) := ‖ξ‖⁻¹ • ξ
  have hd (ξ : Space) : ‖d ξ‖ ≤ 1 := by
    rw [show ‖d ξ‖ = ‖ξ‖⁻¹ * ‖ξ‖ by
      dsimp only [d]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]]
    rcases eq_or_lt_of_le (norm_nonneg ξ) with hz | hz
    · simp only [← hz, inv_zero, mul_zero, zero_le_one]
    · exact (inv_mul_le_one₀ hz).2 le_rfl
  have hχK' : tsupport χc ⊆ K := by
    apply subset_trans _ hχK
    apply closure_mono
    intro y hy h
    exact hy (by simp [χc, h])
  have hρ₂b (ξ : Space) : ‖ρ₂ ξ‖ ≤ 1 := by
    simp only [ρ₂, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    simpa only [one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hρb ξ) 2
  obtain ⟨_, _, hV⟩ := memLp_timeWeylShiftIntegral_compactWeylTest (τ := τ)
    hA hK hc hEll hB (Complex.ofRealCLM.contDiff.comp hχ) hχK' (Complex.ofRealCLM.contDiff.comp hQ)
  obtain ⟨M, hM⟩ := hu.2.1
  have hM₀ := lpNorm_nonneg.trans (hM 0)
  let t := δ / (4 * (1 + M ^ 2))
  have ht : 0 < t := by dsimp only [t]; positivity
  obtain ⟨C, hC, hslice⟩ :=
    exists_lower_bound_re_weyl_evaluated hA hK hc hEll hB hχ hχK hQ ht hρ hρb hε hlo hhi hpos
  let g := fun n ↦ spatialFourierWeight (-1) (u n)
  have hg n : MemLp (g n) 2 (τ.prod volume) :=
    (memLp_spatialFourierWeight_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0) (hu.1 n)).1
  have hglim : Tendsto (fun n ↦ lpNorm (g n) 2 (τ.prod volume)) atTop (𝓝 0) :=
    (free_of_bounded_frequencies_iff_tendsto_spatialFourierWeight
      (s := -1) (by norm_num) hu.1 hu.2.1).1 hu
  have hlow (n : ℕ) :
      -((t + t) * lpNorm (u n) 2 (τ.prod volume) ^ 2 +
          C ^ 2 / (4 * t) * lpNorm (g n) 2 (τ.prod volume) ^ 2) ≤
        evaluatedWeylPairing τ B χ ρ Q (p n) (H n) (N n) (u n) := by
    let V := timeWeylShiftIntegral volume (fun q : T × Space × Space ↦
      𝓕 (compactWeylTestWithDirection B χc ρ₂ Qc (p n q.1) (H n q.1) (N n q.1) q.2.2) q.2.1)
      (u n)
    have hV₂ : MemLp V 2 (τ.prod volume) := (hV (hp n) (hpA n) (hHm n) (hH n) (hNm n) (hN n)
      (measurable_norm.inv.smul measurable_id) hd
      ((Complex.continuous_ofReal.comp hρ.continuous).pow 2).measurable hρ₂b (hw n) (hu.1 n)).1
    have huconj : MemLp (fun x ↦ conj (u n x)) 2 (τ.prod volume) := (hu.1 n).mono
      (Complex.continuous_conj.comp_aestronglyMeasurable (hu.1 n).aestronglyMeasurable)
      (.of_forall fun _ ↦ (Complex.norm_conj _).le)
    refine neg_quadratic_le_re_integral_of_slice_estimate (hu.1 n) (hg n)
      (hV₂.integrable_mul huconj) ht (fun s ↦ ?_)
    have hh := hslice (p n s) (hpA n s) (H n s) (hH n s) (N n s) (hN n s) (w n s)
    simpa only [g, spatialFourierWeight, Real.rpow_neg_one, V, timeWeylShiftIntegral,
      Pi.mul_apply, weylShiftIntegral, weylFourierOp] using hh
  have hsmall : (t + t) * M ^ 2 ≤ δ / 2 := by
    dsimp only [t]
    have hh : (0 : ℝ) < 4 * (1 + M ^ 2) := by positivity
    rw [← add_div, div_mul_eq_mul_div, div_le_iff₀ hh]
    nlinarith only [hδ]
  have hl := (tendsto_const_nhds (x := C ^ 2 / (4 * t))).mul (hglim.pow 2)
  rw [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] at hl
  filter_upwards [hl.eventually_lt_const (show 0 < δ / 2 by positivity)] with n hn
  have hb := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lpNorm_nonneg (hM n) 2)
    (add_nonneg ht.le ht.le)
  exact (show -δ ≤ -((t + t) * lpNorm (u n) 2 (τ.prod volume) ^ 2 +
      C ^ 2 / (4 * t) * lpNorm (g n) 2 (τ.prod volume) ^ 2) by linarith only [hb, hsmall, hn]).trans
    (hlow n)


/-- Every convergent sequence of the real evaluated Weyl pairings of a nonnegative
compactified test has a nonnegative limit. -/
theorem nonneg_of_tendsto_evaluatedWeylPairing
    {P T : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [MeasurableSpace P] [BorelSpace P] [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    {A : Set P} {K : Set Space} {B : P × Space → Space →L[ℝ] Space}
    {χ ρ : Space → ℝ} {Q : P × Space × Space × (ℝ × ℝ) → ℝ} {c ε R : ℝ}
    (hA : IsCompact A) (hK : IsCompact K) (hc : 0 < c)
    (hEll : ∀ p ∈ A, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K)
    (hQ : ContDiff ℝ ∞ Q) (hρ : ContDiff ℝ ∞ ρ) (hρb : ∀ ξ, |ρ ξ| ≤ 1)
    (hε : 0 < ε) (hlo : ∀ ξ, ‖ξ‖ < ε → ρ ξ = 0) (hhi : ∀ ξ, R ≤ ‖ξ‖ → ρ ξ = 1)
    (hpos : ∀ p ∈ A, ∀ y d, ‖d‖ ≤ 1 → ∀ u ∈ Icc (0 : ℝ) 1, ∀ l ∈ Icc (0 : ℝ) 1,
      0 ≤ χ y * Q (p, y, d, u, l))
    {p : ℕ → T → P} {H N : ℕ → T → ℝ} (hp : ∀ n, Measurable (p n))
    (hpA : ∀ n s, p n s ∈ A) (hHm : ∀ n, Measurable (H n)) (hH : ∀ n s, 0 ≤ H n s)
    (hNm : ∀ n, Measurable (N n)) (hN : ∀ n s, 0 < N n s) (w : ℕ → T → 𝓢(Space, ℂ))
    (hw : ∀ n, Measurable (fun q : T × Space ↦ w n q.1 q.2)) :
    let u (n : ℕ) (q : T × Space) := w n q.1 q.2
    free_of_bounded_frequencies (τ.prod volume) u →
    ∀ {L : ℝ}, Tendsto (fun n ↦ evaluatedWeylPairing τ B χ ρ Q (p n) (H n) (N n) (u n))
      atTop (𝓝 L) → 0 ≤ L := by
  intro u hu L hL
  by_contra! hneg
  have hδ : 0 < -L / 2 := by linarith only [hneg]
  have he := eventually_neg_le_evaluatedWeylPairing hA hK hc hEll hB hχ hχK hQ hρ hρb
    hε hlo hhi hpos hp hpA hHm hH hNm hN w hw hu _ hδ
  have hb := ge_of_tendsto hL he
  linarith only [hb, hneg]

/-- Extract a scalar Riesz measure from the real joint Weyl pairings of smooth
compactified tests. Nonnegativity on the compact test space supplies the
asymptotic positivity through the regularized Weyl square. -/
theorem exists_subseq_scalar_riesz_measure_of_evaluatedWeylPairing
    {P T X V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [MeasurableSpace P] [BorelSpace P] [MeasurableSpace T] {τ : Measure T} [SFinite τ]
    [TopologicalSpace X] [T2Space X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [SeparableSpace V]
    {A : Set P} {K : Set Space} {B : P × Space → Space →L[ℝ] Space}
    {χ ρ : Space → ℝ} {Q : V → P × Space × Space × (ℝ × ℝ) → ℝ} {c ε R : ℝ}
    (hA : IsCompact A) (hK : IsCompact K) (hc : 0 < c)
    (hEll : ∀ p ∈ A, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K)
    (hχ₀ : ∀ y, 0 ≤ χ y) (hQ : ∀ v, ContDiff ℝ ∞ (Q v)) (hρ : ContDiff ℝ ∞ ρ)
    (hρb : ∀ ξ, |ρ ξ| ≤ 1) (hε : 0 < ε)
    (hlo : ∀ ξ, ‖ξ‖ < ε → ρ ξ = 0) (hhi : ∀ ξ, R ≤ ‖ξ‖ → ρ ξ = 1)
    {p : ℕ → T → P} {H N : ℕ → T → ℝ} (hp : ∀ n, Measurable (p n))
    (hpA : ∀ n s, p n s ∈ A) (hHm : ∀ n, Measurable (H n)) (hH : ∀ n s, 0 ≤ H n s)
    (hNm : ∀ n, Measurable (N n)) (hN : ∀ n s, 0 < N n s) (w : ℕ → T → 𝓢(Space, ℂ))
    (hw : ∀ n, Measurable (fun q : T × Space ↦ w n q.1 q.2))
    (i : V →L[ℝ] C(X, ℝ)) (hi : DenseRange i) (unit : V) (hunit : i unit = 1)
    (hrestrict : ∀ p ∈ A, ∀ y ∈ K, ∀ d, ‖d‖ ≤ 1 →
      ∀ u ∈ Icc (0 : ℝ) 1, ∀ l ∈ Icc (0 : ℝ) 1,
      ∃ x : X, ∀ v, Q v (p, y, d, u, l) = i v x)
    (L : ℕ → V →ₗ[ℝ] ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ n v, ‖L n v‖ ≤ M * ‖v‖) :
    let u (n : ℕ) (q : T × Space) := w n q.1 q.2
    free_of_bounded_frequencies (τ.prod volume) u →
    (∀ n v, L n v = evaluatedWeylPairing τ B χ ρ (Q v) (p n) (H n) (N n) (u n)) →
    ∃ (σ : ℕ → ℕ) (μ : Measure X), StrictMono σ ∧ IsFiniteMeasure μ ∧ μ.Regular ∧
      (∀ v, Tendsto (fun n ↦ L (σ n) v) atTop (𝓝 (∫ x, i v x ∂μ))) ∧
      Tendsto (fun n ↦ L (σ n) unit) atTop (𝓝 (μ.real univ)) := by
  intro u hu hL
  apply exists_subseq_scalar_riesz_measure i hi unit hunit L hM hbound
  intro v hv δ hδ
  have hpos (p : P) (hp : p ∈ A) (y d : Space) (hd : ‖d‖ ≤ 1)
      (s : ℝ) (hs : s ∈ Icc 0 1) (l : ℝ) (hl : l ∈ Icc 0 1) :
      0 ≤ χ y * Q v (p, y, d, s, l) := by
    by_cases hy : y ∈ K
    · obtain ⟨x, hx⟩ := hrestrict p hp y hy d hd s hs l hl
      exact mul_nonneg (hχ₀ y) ((hx v).symm ▸ hv x)
    · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hy (hχK h)), zero_mul]
  filter_upwards [eventually_neg_le_evaluatedWeylPairing hA hK hc hEll hB hχ hχK
    (hQ v) hρ hρb hε hlo hhi hpos hp hpA hHm hH hNm hN w hw hu δ hδ] with n hn
  exact (hL n v).symm ▸ hn


/-- Inserting a spatial plateau on the output of the evaluated Weyl action
changes its real pairing by a quantity tending to zero for localized inputs
with bounded-frequency escape. -/
theorem tendsto_re_timeWeyl_compactTest_spatial_cutoff_error
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [MeasurableSpace P] [BorelSpace P]
    {τ : Measure ℝ} [SFinite τ]
    {A : Set P} {K : Set Space} {B : P × Space → Space →L[ℝ] Space}
    {χ ρ : Space → ℂ} {Q : P × Space × Space × (ℝ × ℝ) → ℂ} {c ε R : ℝ}
    (hA : IsCompact A) (hK : IsCompact K) (hc : 0 < c)
    (hEll : ∀ p ∈ A, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hB : ContDiff ℝ ∞ B) (hχ : ContDiff ℝ ∞ χ) (hχK : tsupport χ ⊆ K)
    (hQ : ContDiff ℝ ∞ Q) (hρ : ContDiff ℝ ∞ ρ) (hρb : ∀ ξ, ‖ρ ξ‖ ≤ 1)
    (hε : 0 < ε) (hlo : ∀ ξ, ‖ξ‖ < ε → ρ ξ = 0) (hhi : ∀ ξ, R ≤ ‖ξ‖ → ρ ξ = 1)
    (κ : 𝓢(Space, ℂ)) {p : ℕ → ℝ → P} {H N : ℕ → ℝ → ℝ}
    (hp : ∀ n, Measurable (p n)) (hpA : ∀ n s, p n s ∈ A)
    (hHm : ∀ n, Measurable (H n)) (hH : ∀ n s, 0 ≤ H n s)
    (hNm : ∀ n, Measurable (N n)) (hN : ∀ n s, 0 < N n s)
    (w : ℕ → ℝ → 𝓢(Space, ℂ))
    (hw : ∀ n, Measurable (fun x : ℝ × Space ↦ w n x.1 x.2)) :
    let u (n : ℕ) := spatialFourierSlices (fun x : ℝ × Space ↦ w n x.1 x.2)
    let a (n : ℕ) (x : ℝ × Space × Space) :=
      𝓕 (compactWeylTestWithDirection B χ ρ Q (p n x.1) (H n x.1) (N n x.1) x.2.2) x.2.1
    let v (n : ℕ) := timeWeylShiftIntegral volume (a n) (u n)
    let k := timeWeylShiftIntegral volume (fun x : ℝ × Space × Space ↦ 𝓕 (κ : Space → ℂ) x.2.1)
    free_of_bounded_frequencies (τ.prod volume) u →
    Tendsto (fun n ↦ lpNorm (u n - k (u n)) 2 (τ.prod volume)) atTop (𝓝 0) →
    Tendsto (fun n ↦ (∫ x, (v n - k (v n)) x * conj (u n x) ∂(τ.prod volume)).re)
      atTop (𝓝 0) := by
  intro u a v k hu hloc
  obtain ⟨M, hM⟩ := hu.2.1
  obtain ⟨_, _, hbound⟩ := memLp_timeWeyl_compactTest_output_sub_spatial_cutoff
    (τ := τ) hA hK hc hEll hB hχ hχK hQ hρ hρb hε hlo hhi κ
  have hE (n : ℕ) : MemLp (v n - k (v n)) 2 (τ.prod volume) :=
    (hbound (hp n) (hpA n) (hHm n) (hH n) (hNm n) (hN n) (w n) (hw n) (hu.1 n)).1
  have hlim : Tendsto (fun n ↦ lpNorm (v n - k (v n)) 2 (τ.prod volume)) atTop (𝓝 0) :=
    tendsto_timeWeyl_compactTest_output_sub_spatial_cutoff hA hK hc hEll hB hχ hχK hQ hρ hρb
      hε hlo hhi κ hp hpA hHm hH hNm hN w hw hu hloc
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦
    (abs_re_integral_mul_conj_le (hE n) (hu.1 n)).trans
      (mul_le_mul_of_nonneg_left (hM n) lpNorm_nonneg)) ?_
  simpa only [zero_mul] using hlim.mul (tendsto_const_nhds (x := M))

end NLW
