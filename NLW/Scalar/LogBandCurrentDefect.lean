module

public import NLW.Scalar.LogBandPairingLimit
public import NLW.Scalar.NarrowGapPhysicalEnergy
public import NLW.Scalar.NarrowActualWeyl
public import NLW.Scalar.NarrowOrderedBracket
public import NLW.Scalar.WindowShiftBound

import NLW.Scalar.LowCrossTime
import all NLW.Scalar.NarrowActualWeyl
import all NLW.Scalar.NarrowOrderedBracket
import all NLW.Scalar.NarrowWindowComposition
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Error estimates for logarithmic-band current tests -/

public section

namespace NLW

open Filter MeasureTheory Set FourierTransform
open scoped Topology Matrix ContDiff InnerProductSpace FourierTransform

local notation "L²" => Lp ℂ 2 (volume : Measure Space)

/-- The part of an actual midpoint Weyl test acting beyond the plateau of
the input localization gains powers of the separation scale. This estimate
includes the constant spatial Fourier atom. -/
theorem exists_logBand_forcing_separated_operator
    {μ : Measure Space} [SFinite μ] {H c : ℝ} {A : Space → ℝ}
    (hH : 0 < H) (hc : 0 < c)
    {q : Space → Space → ℂ} {χ : Space → ℝ} {U : Set Space}
    (hq : Measurable (Function.uncurry q)) (hχ : Measurable χ)
    (hχ₀ : ∀ z, χ z ∈ Icc (0 : ℝ) 1)
    (hqB : ∀ l y, ‖q l y‖ ≤ A l) (hAi : Integrable A μ)
    (hs : ∀ l y, q l y ≠ 0 → H • y ∈ U)
    (hsep : ∀ z ∈ U, ∀ v, χ v ≠ 1 → c ≤ ‖z - v‖)
    {m : ℕ} (hm : Integrable (fun l : Space ↦ A l * ‖l‖ ^ m) μ) :
    let e := fun l y : Space ↦ q l y * ((1 - χ (H • (y - (1 / 2 : ℝ) • l)) : ℝ) : ℂ)
    ∃ R : L² →L[ℂ] L²,
      (∀ u : L², R u =ᵐ[volume] weylFourierOp μ e u) ∧
      ‖R‖ ≤ (H / c) ^ m * ∫ l, A l * ‖l‖ ^ m ∂μ := by
  intro e
  let far := {l : Space | c / H ≤ ‖l‖}
  have hfar : MeasurableSet far := measurableSet_le measurable_const continuous_norm.measurable
  have hscale : Measurable (fun p : Space × Space ↦ H • (p.2 - (1 / 2 : ℝ) • p.1)) := by
    fun_prop
  have hem : Measurable (Function.uncurry e) :=
    hq.mul (Complex.continuous_ofReal.measurable.comp (measurable_const.sub (hχ.comp hscale)))
  have heB (l y : Space) : ‖e l y‖ ≤ far.indicator A l := by
    by_cases hq₀ : q l y = 0
    · simp only [e, hq₀, zero_mul, norm_zero]
      exact indicator_nonneg (fun z _ ↦ (norm_nonneg _).trans (hqB z 0)) _
    by_cases hχ₁ : χ (H • (y - (1 / 2 : ℝ) • l)) = 1
    · simp only [e, hχ₁, sub_self, Complex.ofReal_zero, mul_zero, norm_zero]
      exact indicator_nonneg (fun z _ ↦ (norm_nonneg _).trans (hqB z 0)) _
    have h := hsep _ (hs l y hq₀) _ hχ₁
    rw [← smul_sub, sub_sub_cancel, norm_smul, norm_smul,
      Real.norm_of_nonneg hH.le, show ‖(1 / 2 : ℝ)‖ = 1 / 2 by norm_num] at h
    have hl : l ∈ far := by
      apply (div_le_iff₀ hH).2
      rw [mul_comm ‖l‖ H]
      exact h.trans (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left (norm_nonneg l) (by norm_num : (1 / 2 : ℝ) ≤ 1)) hH.le)
    rw [indicator_of_mem hl, show ‖e l y‖ = ‖q l y‖ *
        ‖((1 - χ (H • (y - (1 / 2 : ℝ) • l)) : ℝ) : ℂ)‖ from norm_mul _ _]
    simp only [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr (hχ₀ _).2)]
    exact (mul_le_of_le_one_right (norm_nonneg _) (sub_le_self _ (hχ₀ _).1)).trans (hqB l y)
  obtain ⟨R, hR, hn⟩ := exists_weylFourierOp_clm (μ := μ) hem
    (hAi.indicator hfar) (.of_forall heB)
  refine ⟨R, hR, hn.trans ?_⟩
  rw [← integral_const_mul]
  refine integral_mono (hAi.indicator hfar) (hm.const_mul _) (fun l ↦ ?_)
  have hl₀ : 0 ≤ A l := (norm_nonneg _).trans (hqB l 0)
  by_cases hl : l ∈ far
  · rw [indicator_of_mem hl, ← mul_left_comm, ← mul_pow]
    have hle : 1 ≤ H / c * ‖l‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc, one_mul, mul_comm]
      exact (div_le_iff₀ hH).1 hl
    exact le_mul_of_one_le_right hl₀ (one_le_pow₀ hle)
  · rw [indicator_of_notMem hl]
    positivity

/-- Exact factoring of a Weyl forcing test through its input localization.
The amplitude of the remainder contains the complementary multiplier
evaluated at the incoming frequency. -/
theorem logBand_forcing_fourier_factor
    {μ : Measure Space} [SFinite μ] {H : ℝ} {A : Space → ℝ}
    {q : Space → Space → ℂ} {χ : Space → ℝ} {u : Space → ℂ}
    (hq : Measurable (Function.uncurry q)) (hχ : Measurable χ)
    (hχ₀ : ∀ z, χ z ∈ Icc (0 : ℝ) 1) (hqB : ∀ l y, ‖q l y‖ ≤ A l) (hAi : Integrable A μ)
    (hu : MemLp u 2 volume) :
    let e := fun l y : Space ↦ q l y * ((1 - χ (H • (y - (1 / 2 : ℝ) • l)) : ℝ) : ℂ)
    weylFourierOp μ q u =ᵐ[volume] fun x ↦
      weylFourierOp μ q (fun v ↦ (χ (H • v) : ℂ) * u v) x +
      weylFourierOp μ e u x := by
  intro e
  let v (y : Space) := (χ (H • y) : ℂ) * u y
  let w (y : Space) := ((1 - χ (H • y) : ℝ) : ℂ) * u y
  have hsm : Measurable (fun y : Space ↦ H • y) := by fun_prop
  have hχm := Complex.continuous_ofReal.measurable.comp (hχ.comp hsm)
  have hm := (hχm.aestronglyMeasurable.mul hu.aestronglyMeasurable)
  have hv : MemLp v 2 volume := hu.mono hm (.of_forall fun y ↦ by
    rw [show ‖v y‖ = _ from norm_mul _ _, Complex.norm_real, Real.norm_of_nonneg (hχ₀ _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ₀ _).2)
  have hsum (y : Space) : v y + w y = u y := by
    simp only [v, w, Complex.ofReal_sub, Complex.ofReal_one, sub_mul, one_mul]
    abel
  have hwEq : w = u - v := by
    funext y
    exact eq_sub_of_add_eq (by rw [add_comm, hsum])
  have hw : MemLp w 2 volume := hwEq ▸ hu.sub hv
  have hi (f : Space → ℂ) (hf : MemLp f 2 volume) :=
    (memLp_weylFourierOp_of_norm_le (μ := μ) (A := A) hq
      (.of_forall hqB) hAi hf).1
  filter_upwards [hi v hv, hi w hw] with x hvi hwi
  rw [show weylFourierOp μ e u x = weylFourierOp μ q w x by
    unfold weylFourierOp
    apply integral_congr_ae
    refine .of_forall fun l ↦ ?_
    have he : x - (1 / 2 : ℝ) • l - (1 / 2 : ℝ) • l = x - l := by
      rw [sub_sub, ← add_smul]
      norm_num
    simp only [e, w, he, mul_assoc]]
  unfold weylFourierOp
  rw [← integral_add hvi hwi]
  apply integral_congr_ae
  exact .of_forall fun l ↦ by dsimp only; rw [← mul_add, hsum]


/-- A fixed Fourier localization of the forcing can be inserted on the
input of the test. The error is the separated midpoint operator. -/
theorem exists_logBand_forcing_operator_split
    {μ : Measure Space} [SFinite μ] {H c : ℝ} {A : Space → ℝ}
    (hH : 0 < H) (hc : 0 < c)
    {q : Space → Space → ℂ} {χ : Space → ℝ} {U : Set Space}
    (hq : Measurable (Function.uncurry q)) (hχ : Measurable χ)
    (hχ₀ : ∀ z, χ z ∈ Icc (0 : ℝ) 1) (hqB : ∀ l y, ‖q l y‖ ≤ A l) (hAi : Integrable A μ)
    (hs : ∀ l y, q l y ≠ 0 → H • y ∈ U)
    (hsep : ∀ z ∈ U, ∀ v, χ v ≠ 1 → c ≤ ‖z - v‖)
    {m : ℕ} (hm : Integrable (fun l : Space ↦ A l * ‖l‖ ^ m) μ)
    {S L : L² →L[ℂ] L²}
    (hS : ∀ u : L², S u =ᵐ[volume] weylFourierOp μ q u)
    (hL : ∀ u : L², L u =ᵐ[volume] fun x ↦ (χ (H • x) : ℂ) * u x) :
    ∃ R : L² →L[ℂ] L², S = S.comp L + R ∧
      ‖R‖ ≤ (H / c) ^ m * ∫ l, A l * ‖l‖ ^ m ∂μ := by
  obtain ⟨R, hR, hn⟩ :=
    exists_logBand_forcing_separated_operator hH hc hq hχ hχ₀ hqB hAi hs hsep hm
  refine ⟨R, ?_, hn⟩
  ext u : 1
  change S u = S (L u) + R u
  apply Lp.ext
  let v (y : Space) := (χ (H • y) : ℂ) * u y
  have hsm : Measurable (fun y : Space ↦ H • y) := by fun_prop
  have hvm : Measurable v :=
    (Complex.continuous_ofReal.measurable.comp (hχ.comp hsm)).mul
      (Lp.stronglyMeasurable u).measurable
  have hsub : Measurable (fun p : Space × Space ↦ p.1 - p.2) :=
    measurable_fst.sub measurable_snd
  have hmeas := measurableSet_eq_fun ((Lp.stronglyMeasurable (L u)).measurable.comp hsub)
    (hvm.comp hsub)
  have hin : ∀ᵐ x ∂(volume : Measure Space), ∀ᵐ l ∂μ, L u (x - l) = v (x - l) := by
    apply (Measure.ae_ae_comm hmeas).mpr
    exact .of_forall fun l ↦
      (measurePreserving_sub_right volume l).quasiMeasurePreserving.ae (hL u)
  have he : weylFourierOp μ q (L u) =ᵐ[volume] weylFourierOp μ q v := by
    filter_upwards [hin] with x hx
    exact integral_congr_ae (hx.mono fun l hl ↦ congrArg
      (fun w ↦ q l (x - (1 / 2 : ℝ) • l) * w) hl)
  have hf := logBand_forcing_fourier_factor (μ := μ) (H := H) hq hχ hχ₀ hqB hAi (Lp.memLp u)
  filter_upwards [hS u, hS (L u), hR u, hf, he, Lp.coeFn_add (S (L u)) (R u)]
    with x hx hxL hxR hxf hxe hxa
  rw [show (S (L u) + R u : L²) x = S (L u) x + R u x from hxa, hx, hxL, hxR, hxe]
  exact hxf

/-- On a wider annulus, the discarded generator in the product with the
current test on the left has a bounded extension. Its adjoint controls the
opposite product and the sum remains small after division by the scale. -/
theorem exists_logBand_divided_order_one_tail
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {H c R Q A : ℝ} (hH : 0 < H) (hH₁ : H ≤ 1) (hc : 0 < c)
    (hR : 0 ≤ R) (hQ : 0 ≤ Q) (hA : 0 ≤ A)
    {U : Set Space} {q a : Space → Space → ℂ} {χ : Space → ℝ}
    (hqm : Measurable (Function.uncurry q)) (ham : Measurable (Function.uncurry a))
    (hχm : Measurable χ) (hχ : ∀ z, χ z ∈ Icc (0 : ℝ) 1)
    (hq : ∀ l x, ‖q l x‖ ≤ Q)
    (ha : ∀ l x, ‖a l x‖ ≤ A * (1 + ‖H • x‖))
    (hs : ∀ l x, q l x ≠ 0 → H • x ∈ U)
    (hU : ∀ z ∈ U, ‖z‖ ≤ R)
    (hsep : ∀ z ∈ U, ∀ v, χ v ≠ 1 → c ≤ ‖z - v‖)
    (hμ : Integrable (fun l : Space ↦ japaneseBracket l ^ (6 : ℕ)) μ)
    (hν : Integrable (fun l : Space ↦ japaneseBracket l ^ (6 : ℕ)) ν) :
    let e := fun p : Space × Space ↦ fun y : Space ↦
      weylComposeAmplitude q
        (fun l x ↦ ((1 - χ (H • x) : ℝ) : ℂ) * a l x) p.1 p.2 y
    ∃ E₁ : L² →L[ℂ] L²,
      (∀ u : L², E₁ u =ᵐ[volume] weylPairIntegral μ ν e u) ∧
      ‖H⁻¹ • (E₁.adjoint + E₁)‖ ≤
        (2 * Q * A * (1 + R) * 3 ^ (6 : ℕ) / c ^ (5 : ℕ)) * H ^ (4 : ℕ) *
          (∫ l, japaneseBracket l ^ (6 : ℕ) ∂μ) *
          (∫ l, japaneseBracket l ^ (6 : ℕ) ∂ν) := by
  intro e
  obtain ⟨E₁, he, hn⟩ :=
    exists_narrow_gap_order_one_right_tail hH hH₁ hc hR hQ hA
      hqm ham hχm hχ hq ha hs hU hsep hμ hν
  refine ⟨E₁, he, ?_⟩
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hH.le)]
  have hadd : ‖E₁.adjoint + E₁‖ ≤ 2 * ‖E₁‖ := by
    simpa only [ContinuousLinearMap.adjoint.norm_map, two_mul] using norm_add_le E₁.adjoint E₁
  refine (mul_le_mul_of_nonneg_left (hadd.trans (mul_le_mul_of_nonneg_left hn zero_le_two))
    (inv_nonneg.mpr hH.le)).trans_eq ?_
  field_simp [hH.ne', hc.ne']

/-- The cutoff Hill products cancel at order zero before taking the inverse
scale. Adding the first frequency bracket, the slow derivative, and the
lower matrix gives the two retained current coefficients. -/
theorem logBand_cutoff_hill_current_symbol {H k V r c q slow bracket χ : ℝ}
    (hk : k ≠ 0) (hχ : q ≠ 0 → χ = 1) :
    H⁻¹ • ((χ • complexScaledHillGenerator k V)ᴴ * (q • hillCurrentMatrix) +
      (q • hillCurrentMatrix) * (χ • complexScaledHillGenerator k V)) +
      slow • hillCurrentMatrix +
      (positiveHillDriftMatrix r c)ᴴ * (q • hillCurrentMatrix) +
      (q • hillCurrentMatrix) * positiveHillDriftMatrix r c -
      bracket • hillCurrentFrequencySymbol k V =
    (slow + (r - 2 * c) * q) • hillCurrentMatrix +
      bracket • !![(((V / k ^ 2 - 1) / 2 : ℝ) : ℂ), 0; 0, -(1 / 2)] := by
  have hz :
      (χ • complexScaledHillGenerator k V)ᴴ * (q • hillCurrentMatrix) +
        (q • hillCurrentMatrix) * (χ • complexScaledHillGenerator k V) = 0 := by
    by_cases hq : q = 0
    · simp only [hq, zero_smul, Matrix.mul_zero, Matrix.zero_mul, add_zero]
    · rw [hχ hq, one_smul]
      exact logBand_current_zeroth_eq_zero k V q
  rw [hz, smul_zero, zero_add]
  exact logBand_current_symbol_eq hk V r c q slow bracket

/-- The scalar coefficient of the actual current test has the logarithmic
jet bound in metric coordinates. The test in each band is the original
test evaluated at the covector divided by that band's center. -/
theorem exists_logBand_current_coefficient_jet_le
    {ι Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {b : ι → Y → Matrix (Fin 3) (Fin 3) ℝ} {B κ : ℝ} (hB : 0 < B) (hκ : 0 < κ)
    (hb : ∀ τ i j, ContDiff ℝ 30 (fun y => b τ y i j))
    (hbB : ∀ τ i j r, r ≤ 30 → ∀ y, ‖iteratedFDeriv ℝ r (fun z => b τ z i j) y‖ ≤ B)
    (hell : ∀ τ y (z : Fin 3 → ℝ), κ * ‖z‖ ^ 2 ≤ ∑ i, ∑ j, b τ y i j * z i * z j)
    {n w : ℕ → ℝ} (hn : Tendsto n atTop atTop) {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (J : ℕ) (hw : ∀ j, c * Real.exp (-(2 * a * n j)) ≤ w j)
    (hw₁ : ∀ j ≥ J, w j ≤ 1) (hhigh : ∀ j ≥ J, 1 ≤ n j - 3 * w j)
    (hgap : ∀ j ≥ J, n (j + 1) ≤ 2 * n j)
    {F φ : ℝ → ℝ} {A U₀ C₀ u₀ : ℝ} (hA : 0 ≤ A) (hU₀ : 0 ≤ U₀) (hC₀ : 0 ≤ C₀)
    (hF : ContDiff ℝ 30 F) (hFA : ∀ r ≤ 30, ∀ u, ‖iteratedDeriv r F u‖ ≤ A)
    (hl : ∀ u ≤ -1, F u = 0) (hr : ∀ u ≥ 1, F u = 1)
    (hu₀ : 0 ≤ u₀) (hu₀' : 2 * u₀ ≤ narrowWindowB)
    (hφ : ∀ u ≥ u₀, φ u = 0) (hφ₁ : ∀ u, |φ u| ≤ 1)
    (hcard : ∀ H, 0 < H → H < 1 → (scaledNarrowWindowActive n hn ha J H).card ≤
      C₀ * (1 + Real.log (1 / H) / a))
    (Q : ι → Y × Space → ℝ)
    (hQ : ∀ τ j, ContDiff ℝ 30
      (fun p : Y × (Fin 3 → ℝ) ↦ Q τ (p.1, (n j)⁻¹ • WithLp.toLp 2 p.2)))
    (hQB : ∀ τ j r, r ≤ 30 → ∀ x, ‖iteratedFDeriv ℝ r
      (fun p : Y × (Fin 3 → ℝ) ↦ Q τ (p.1, (n j)⁻¹ • WithLp.toLp 2 p.2)) x‖ ≤ U₀) :
    ∃ L ≥ (0 : ℝ), ∀ τ H, 0 < H → H < 1 → ∀ r ≤ 30, ∀ x : Y × (Fin 3 → ℝ),
      ‖iteratedFDeriv ℝ r (fun y : Y × (Fin 3 → ℝ) ↦
        logBandSymbol hn ha J F φ w H (narrowGapFrequency (b τ) H y.1 y.2) y.1
          (WithLp.toLp 2 y.2) (Q τ)) x‖ ≤ L * H ^ (-(1 / 100 : ℝ)) := by
  exact exists_logBand_metric_sum_jet_le hB hκ hb hbB hell hn ha hc J hw hw₁ hhigh hgap
    hA hU₀ hC₀ hF hFA hl hr hu₀ hu₀' hφ hφ₁ hcard
    (fun τ j p ↦ Q τ (p.1, (n j)⁻¹ • WithLp.toLp 2 p.2)) hQ hQB

/-- The divided scalar commutator on the wider annulus has a remainder
bounded on the whole Fourier (L^2) profile. The annular indicator is
contractive, so the two shift moments appear in a single error bound. -/
theorem exists_logBand_annular_commutator_bound
    {μ ν : Measure Space} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {H Q F L ρ : ℝ} {q f : Space → Space → ℂ} {χ : Space → ℂ} {G : Set Space}
    (hq : SemiclassicalWeylBounds H (Q * H ^ (-(1 / 100 : ℝ))) q)
    (hf : SemiclassicalWeylBounds H (F * H ^ (-(1 / 100 : ℝ))) f)
    (hH : 0 < H) (hQ : 0 ≤ Q) (hF : 0 ≤ F) (hL : 0 ≤ L) (hρ : 0 < ρ)
    (hχ : Measurable χ) (hχ₁ : ∀ y, ‖χ y‖ ≤ 1)
    (hLip : ∀ y y', ‖χ y - χ y'‖ ≤ L * H * ‖y - y'‖)
    (hplateau : ∀ p y, weylPairPoissonAmplitude q f p y ≠ 0 → χ y = 1)
    (hG : MeasurableSet G)
    (hflat : ∀ y ∉ G, ∃ c : ℂ, ∀ l x : Space, ‖x - y‖ ≤ ρ / H →
      q l x = if l = 0 then c else 0)
    (hm₁ : Integrable (fun p : Space × Space => ‖p.1‖ + ‖p.2‖) (μ.prod ν))
    (hm₂ : Integrable (fun p : Space × Space => (‖p.1‖ + ‖p.2‖) ^ 2) (μ.prod ν))
    (hm₆ : Integrable (fun p : Space × Space => (‖p.1‖ + ‖p.2‖) ^ 6) (μ.prod ν)) :
    let C := Q * F * (1 / 4 + L / 2)
    ∃ A : L² →L[ℂ] L²,
      ∀ (u z : L²), (∃ U : ℝ, ∀ x, ‖u x‖ ≤ U) →
        z =ᵐ[volume] (fun y => χ y * u y) →
        ∃ e : L², (fun x => (H : ℂ)⁻¹ * (weylFourierOp μ q (weylFourierOp ν f u) x -
          weylFourierOp ν f (weylFourierOp μ q u) x)) =ᵐ[volume] ⇑(A z + e) ∧
          ‖e‖ ≤ C * H ^ (1 - 2 / 100 : ℝ) *
            ((∫ p : Space × Space, (‖p.1‖ + ‖p.2‖) ^ 2 ∂(μ.prod ν)) +
              (H / ρ) ^ 4 * ∫ p : Space × Space, (‖p.1‖ + ‖p.2‖) ^ 6 ∂(μ.prod ν)) * ‖u‖ := by
  classical
  intro C
  obtain ⟨A, R, E, hR, hE, heq⟩ :=
    exists_logBand_fourier_commutator hq hf hH hQ hF hL hρ hχ hχ₁ hLip hplateau hG hflat hm₁ hm₂ hm₆
  refine ⟨A, fun u z hu hz ↦ ?_⟩
  have hg := (Lp.memLp u).indicator hG.nullMeasurableSet
  let g : L² := hg.toLp (G.indicator (⇑u))
  have hge : g =ᵐ[volume] G.indicator (⇑u) := hg.coeFn_toLp
  have hgn : ‖g‖ ≤ ‖u‖ := Lp.norm_le_norm_of_ae_le (hge.mono fun x hx ↦ by
    rw [hx]
    by_cases hxG : x ∈ G
    · rw [indicator_of_mem hxG]
    · rw [indicator_of_notMem hxG, norm_zero]
      exact norm_nonneg _)
  refine ⟨R g + E u, ?_, ?_⟩
  · simpa only [add_assoc] using heq u z g hu hz hge
  · calc
      _ ≤ ‖R‖ * ‖u‖ + ‖E‖ * ‖u‖ := (norm_add_le _ _).trans
        (add_le_add ((R.le_opNorm g).trans (mul_le_mul_of_nonneg_left hgn (norm_nonneg _)))
          (E.le_opNorm u))
      _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_right hR (norm_nonneg u))
        (mul_le_mul_of_nonneg_right hE (norm_nonneg u))).trans_eq (by ring)

section HillProduct

local notation "basis₃" => EuclideanSpace.basisFun (Fin 3) ℝ
local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ
local notation "PairL²" => PiLp 2 (fun _ : Fin 2 ↦ L²)
local notation "Op" => PairL² →L[ℂ] PairL²

private theorem logBand_hillCurrent_hermitian (q : ℝ) :
    (q • hillCurrentMatrix).IsHermitian := by
  apply Matrix.ext
  simp only [Fin.forall_fin_two, Matrix.conjTranspose_apply, Matrix.smul_apply,
    hillCurrentMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Complex.star_def, Complex.real_smul, map_mul, Complex.conj_ofReal, map_zero, mul_zero,
    map_div₀, map_one, Complex.conj_I, map_neg, map_ofNat, mul_neg, div_neg, neg_neg, and_self]

/-- For the current Weyl test and a bounded Hill generator on the wider
annulus, the first ordered Weyl bracket is the entire principal term of the
divided adjoint sum. The zeroth products cancel at the operator level. -/
theorem exists_logBand_hill_current_ordered_defect {K : Set Space} (hK : IsCompact K)
    {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) :
    ∃ C ≥ (0 : ℝ), ∀ {q k χ : Space → Space → ℝ} {V H : ℝ}
      {y₀ : Space} {W A : Op}, y₀ ∉ K → 0 < H →
      (∀ y z, q y z ≠ 0 → χ y z = 1) →
      let s := fun y z ↦ q y z • hillCurrentMatrix
      let g := fun y z ↦ χ y z • complexScaledHillGenerator (k y z) V
      (∀ i j, ContDiff ℝ 12 (fun t : Space × Space ↦ s t.1 t.2 i j)) →
      (∀ i j, ContDiff ℝ 12 (fun t : Space × Space ↦ g t.1 t.2 i j)) →
      (∀ n ≤ 12, ∀ t i j, ‖iteratedFDeriv ℝ n (fun x : Space × Space ↦ s x.1 x.2 i j) t‖ ≤
        L * H ^ (-(1 / 100 : ℝ))) →
      (∀ n ≤ 12, ∀ t i j, ‖iteratedFDeriv ℝ n (fun x : Space × Space ↦ g x.1 x.2 i j) t‖ ≤
        M * H ^ (-(1 / 100 : ℝ))) →
      (∀ y ∉ K, ∀ z, s y z = s y₀ z) → (∀ y ∉ K, ∀ z, g y z = g y₀ z) →
      RepresentsNarrowWindowWeyl y₀ H s W → RepresentsNarrowWindowWeyl y₀ H g A →
      let f := fun y z ↦ (1 / (2 * Complex.I)) • narrowWindowOrderedBracket s g y z
      ∃ P : Op, RepresentsNarrowWindowWeyl y₀ H (fun y z ↦ (f y z)ᴴ + f y z) P ∧
        ‖H⁻¹ • (A.adjoint.comp W + W.comp A) - P‖ ≤ C * H ^ (1 - 2 / 100 : ℝ) := by
  obtain ⟨C, hC, hprod⟩ := exists_narrowWindow_matrix_weyl_ordered_bracket hK hL hM
  refine ⟨2 * C, by positivity, ?_⟩
  intro q k χ V H y₀ W A hy₀ hH hχ s g hs hg hsJ hgJ hse hge hW hA f
  let l := L * H ^ (-(1 / 100 : ℝ))
  let m := M * H ^ (-(1 / 100 : ℝ))
  have hl : 0 ≤ l := mul_nonneg hL (Real.rpow_nonneg hH.le _)
  have hm : 0 ≤ m := mul_nonneg hM (Real.rpow_nonneg hH.le _)
  have hs₁₀ : NarrowWindowSymbolJets K y₀ l s :=
    ⟨fun i j ↦ (hs i j).of_le (by norm_num), fun n hn ↦ hsJ n (by omega), hse⟩
  have hg₁₀ : NarrowWindowSymbolJets K y₀ m g :=
    ⟨fun i j ↦ (hg i j).of_le (by norm_num), fun n hn ↦ hgJ n (by omega), hge⟩
  obtain ⟨W', A', Z, D, hW', hA', hZ, hD, herr⟩ := hprod hy₀ hH hs hg hsJ hgJ hse hge
  change RepresentsNarrowWindowWeyl y₀ H s W' at hW'
  change RepresentsNarrowWindowWeyl y₀ H g A' at hA'
  rw [← hW.unique hW', ← hA.unique hA'] at herr
  have hself : W.adjoint = W := ContinuousLinearMap.isSelfAdjoint_iff'.mp
    (isSelfAdjoint_narrowWindow_weyl hK hH hs₁₀.contDiff hs₁₀.norm_iteratedFDeriv_le
      hse (fun y z ↦ logBand_hillCurrent_hermitian (q y z)) hW)
  have hZjets := hs₁₀.mul hg₁₀ hl hm
  change RepresentsNarrowWindowWeyl y₀ H (s * g) Z at hZ
  have hZa := hZ.adjoint hK hH (by positivity) hZjets
  have hzero : (fun y z ↦ ((s * g) y z)ᴴ + (s * g) y z) = 0 := by
    funext y z
    change (s y z * g y z)ᴴ + s y z * g y z = 0
    rw [Matrix.conjTranspose_mul, logBand_hillCurrent_hermitian (q y z)]
    by_cases hq₀ : q y z = 0
    · simp only [s, hq₀, zero_smul, Matrix.mul_zero, Matrix.zero_mul, add_zero]
    · have hgg : g y z = complexScaledHillGenerator (k y z) V := by
        simp only [g, hχ y z hq₀, one_smul]
      rw [hgg]
      exact logBand_current_zeroth_eq_zero _ _ _
  have hZsum : Z.adjoint + Z = 0 := by
    apply RepresentsNarrowWindowWeyl.unique _ (RepresentsNarrowWindowWeyl.zero hK y₀ hH)
    have hp := hZa.add hK hZjets.conjTranspose hZjets hZ
    exact hzero ▸ hp
  let β : ℂ := 1 / (2 * Complex.I)
  let D₀ := β • D
  let E := W.comp A - Z - H • D₀
  have hHd : H • D₀ = ((H : ℂ) / (2 * Complex.I)) • D := by
    change (H : ℂ) • (β • D) = _
    rw [smul_smul, show (H : ℂ) * β = (H : ℂ) / (2 * Complex.I) by
      simp only [β, div_eq_mul_inv, one_mul]]
  have hEn : ‖E‖ ≤ C * H ^ (2 - 2 / 100 : ℝ) := by
    simpa only [E, hHd] using herr
  let p (i j k : Fin 2) := narrowWindowScalarOrderedBracket
    (fun y z ↦ s y z i j) (fun y z ↦ g y z j k)
  have hp (i j k : Fin 2) := narrowWindowScalarOrderedBracket_data hK
    (q := fun y z ↦ s y z i j) (f := fun y z ↦ g y z j k) hy₀ hl hm
    (hs i j) (hg j k) (fun n hn t ↦ hsJ n hn t i j) (fun n hn t ↦ hgJ n hn t j k)
    (fun y hy z ↦ congrArg (fun X : Mat₂ ↦ X i j) (hse y hy z))
    (fun y hy z ↦ congrArg (fun X : Mat₂ ↦ X j k) (hge y hy z))
  obtain ⟨hdc, hdJ, hde⟩ := matrix_sum_entry_jets (g := p)
    (fun i j k ↦ (hp i j k).1) (fun i j k n hn t ↦ (hp i j k).2.1 n hn t)
    (fun i j k ↦ (hp i j k).2.2)
  let d := narrowWindowOrderedBracket s g
  have hd : NarrowWindowSymbolJets K y₀ _ d := ⟨hdc, hdJ, hde⟩
  have hdz : NarrowWindowSymbolJets K y₀ 0 (0 : Space → Space → Mat₂) :=
    NarrowWindowSymbolJets.zero K y₀
  let B := 0 + ‖-β‖ * (2 * (3 * (2 * ((2 : ℝ) ^ 10 * l * m))))
  have hsym : (fun y z ↦ (0 : Space → Space → Mat₂) y z - (-β) • d y z) = f := by
    funext y z
    change (0 : Mat₂) - (-β) • d y z = β • d y z
    rw [neg_smul, sub_neg_eq_add, zero_add]
  have hD₀j : NarrowWindowSymbolJets K y₀ B f := hsym ▸ hdz.sub_smul hd (-β)
  have hD₀ : RepresentsNarrowWindowWeyl y₀ H f D₀ := by
    have ht := (RepresentsNarrowWindowWeyl.zero hK y₀ hH).sub_smul hK hdz hd hD (-β)
    have hn : (-β : ℂ) • D = -(β • D) := neg_smul β D
    rw [hsym, hn, sub_neg_eq_add, zero_add] at ht
    exact ht
  have hD₀ja := hD₀j.conjTranspose
  have hJ₀ : 0 ≤ B := by dsimp only [B]; positivity
  have hD₀a := hD₀.adjoint hK hH hJ₀ hD₀j
  have hPa := hD₀a.add hK hD₀ja hD₀j hD₀
  refine ⟨D₀.adjoint + D₀, hPa, ?_⟩
  have hreal (T : Op) : (H • T).adjoint = H • T.adjoint := by
    change ((H : ℂ) • T).adjoint = (H : ℂ) • T.adjoint
    rw [map_smulₛₗ]; exact congrArg (fun c : ℂ ↦ c • T.adjoint) (Complex.conj_ofReal H)
  have hE : E.adjoint + E =
      A.adjoint.comp W + W.comp A - H • (D₀.adjoint + D₀) := by
    simp only [E, map_sub, ContinuousLinearMap.adjoint_comp, hself, hreal, smul_add]
    have hZneg := eq_neg_of_add_eq_zero_left hZsum
    rw [hZneg]
    abel
  have heq : H⁻¹ • (A.adjoint.comp W + W.comp A) - (D₀.adjoint + D₀) =
      H⁻¹ • (E.adjoint + E) := by
    rw [hE, smul_sub, smul_smul, inv_mul_cancel₀ hH.ne', one_smul]
  rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hH.le)]
  calc
    _ ≤ H⁻¹ * (2 * ‖E‖) := mul_le_mul_of_nonneg_left (by
      simpa only [ContinuousLinearMap.adjoint.norm_map, two_mul] using norm_add_le E.adjoint E)
      (inv_nonneg.mpr hH.le)
    _ ≤ H⁻¹ * (2 * (C * H ^ (2 - 2 / 100 : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEn zero_le_two) (inv_nonneg.mpr hH.le)
    _ = _ := by
      rw [← Real.rpow_neg_one, show (2 - 2 / 100 : ℝ) = 1 + (1 - 2 / 100) by norm_num,
        Real.rpow_add hH, Real.rpow_one, Real.rpow_neg_one]
      field_simp

/-- The first bounded Hill product bracket for the current test gives the
frequency coefficient with the sign of the Hamiltonian derivative of the
scalar band sum. The same identity holds outside the test support. -/
theorem logBand_current_ordered_bracket_eq
    {q k χ : Space → Space → ℝ} {y z : Space} {V : ℝ}
    (hq : DifferentiableAt ℝ (Function.uncurry q) (y, z))
    (hk : DifferentiableAt ℝ (Function.uncurry k) (y, z)) (hk₀ : k y z ≠ 0)
    (hlocal : (Function.uncurry χ =ᶠ[𝓝 (y, z)] fun _ ↦ 1) ∨
      (Function.uncurry q =ᶠ[𝓝 (y, z)] fun _ ↦ 0)) :
    let s := fun x v ↦ q x v • hillCurrentMatrix
    let g := fun x v ↦ χ x v • complexScaledHillGenerator (k x v) V
    let bracket := ∑ j : Fin 3,
      (fderiv ℝ (Function.uncurry k) (y, z) (0, basis₃ j) *
        fderiv ℝ (Function.uncurry q) (y, z) (basis₃ j, 0) -
        fderiv ℝ (Function.uncurry k) (y, z) (basis₃ j, 0) *
        fderiv ℝ (Function.uncurry q) (y, z) (0, basis₃ j))
    let first := (1 / (2 * Complex.I)) • narrowWindowOrderedBracket s g y z
    firstᴴ + first = -(bracket • hillCurrentFrequencySymbol (k y z) V) := by
  intro s g bracket first
  let Aq := deriv (fun u ↦ complexScaledHillGenerator u V) (k y z)
  have hs (i j : Fin 2) (v : Space × Space) :
      fderiv ℝ (Function.uncurry (fun x w ↦ s x w i j)) (y, z) v =
        (fderiv ℝ (Function.uncurry q) (y, z) v : ℝ) • hillCurrentMatrix i j :=
    congrArg (fun T : Space × Space →L[ℝ] ℂ ↦ T v)
      (hq.hasFDerivAt.smul_const (hillCurrentMatrix i j)).fderiv
  have horder : narrowWindowOrderedBracket s g y z =
      (-bracket) • (hillCurrentMatrix * Aq) := by
    rcases hlocal with hχ | hq₀
    · have hG (i j : Fin 2) (v : Space × Space) :
          fderiv ℝ (Function.uncurry (fun x w ↦ g x w i j)) (y, z) v =
            (fderiv ℝ (Function.uncurry k) (y, z) v : ℝ) • Aq i j := by
        have hA := hasDerivAt_complexScaledHillGenerator hk₀ V
        have hA' : HasDerivAt (fun u ↦ (complexScaledHillGenerator u V) i j) (Aq i j) (k y z) := by
          dsimp only [Aq]
          rw [hA.deriv]
          exact hasDerivAt_pi.mp (hasDerivAt_pi.mp hA i) j
        let k₀ := Function.uncurry k
        let a₀ (u : ℝ) := (complexScaledHillGenerator u V) i j
        have hA'' : HasFDerivAt a₀
            (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Aq i j)) (k₀ (y, z)) :=
          hA'.hasFDerivAt
        have hcompose := HasFDerivAt.comp (y, z) hA'' (hk.hasFDerivAt :
          HasFDerivAt k₀ (fderiv ℝ k₀ (y, z)) (y, z))
        have he : (Function.uncurry (fun x w ↦ g x w i j)) =ᶠ[𝓝 (y, z)] a₀ ∘ k₀ :=
          hχ.mono fun p hp ↦ by
            simp only [Function.uncurry] at hp
            simp only [g, Function.uncurry, Function.comp_apply, a₀, k₀, hp, one_smul]
        rw [he.fderiv_eq, hcompose.fderiv]
        rfl
      ext i j
      simp only [narrowWindowOrderedBracket, narrowWindowScalarOrderedBracket,
        narrowWindowCovectorJet, narrowWindowSpatialJet, hs, hG, Matrix.smul_apply,
        Matrix.mul_apply, Complex.real_smul]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      dsimp only [bracket]
      rw [Complex.ofReal_neg, Complex.ofReal_sum, ← Finset.sum_neg_distrib, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e _
      push_cast
      ring
    · have hf : fderiv ℝ (Function.uncurry q) (y, z) = 0 := by
        rw [hq₀.fderiv_eq]; exact fderiv_const_apply 0
      ext i j
      simp only [narrowWindowOrderedBracket, narrowWindowScalarOrderedBracket,
        narrowWindowCovectorJet, narrowWindowSpatialJet, hs, hf, zero_apply,
        zero_smul, zero_mul, mul_zero, sub_zero, Finset.sum_const_zero, bracket, neg_zero,
        Matrix.zero_apply]
  let T := -(bracket • hillCurrentFrequencySymbol (k y z) V)
  have hfirst : first = (1 / 2 : ℝ) • T := by
    dsimp only [first, T, hillCurrentFrequencySymbol, Aq] at *
    rw [horder]
    ext i j
    simp only [Matrix.smul_apply, Matrix.neg_apply, Complex.real_smul, Complex.ofReal_neg,
      Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat, smul_eq_mul]
    ring
  have hT : Tᴴ = T := by
    change (-(bracket • hillCurrentFrequencySymbol (k y z) V))ᴴ =
      -(bracket • hillCurrentFrequencySymbol (k y z) V)
    rw [← smul_neg, neg_hillCurrentFrequencySymbol_eq hk₀]
    apply Matrix.ext
    simp only [Fin.forall_fin_two, Matrix.conjTranspose_apply, Matrix.smul_apply,
      Complex.star_def, Complex.real_smul, map_mul, Complex.conj_ofReal, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, map_neg, map_div₀, map_one,
      map_ofNat, mul_zero, and_self]
  rw [hfirst]
  have hh : ((1 / 2 : ℝ) • T)ᴴ = (1 / 2 : ℝ) • T := by
    rw [Matrix.conjTranspose_smul, star_trivial, hT]
  rw [hh, ← add_smul, show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num, one_smul]

/-- A positive distance between the band support and the nonplateau of a
wider cutoff makes either the cutoff locally one or the test locally zero. -/
theorem logBand_annular_plateau_or_zero {U : Set Space} {c : ℝ} (hc : 0 < c)
    {q : Space → Space → ℝ} {χ : Space → ℝ}
    (hs : ∀ y z, q y z ≠ 0 → z ∈ U)
    (hsep : ∀ z ∈ U, ∀ v, χ v ≠ 1 → c ≤ ‖z - v‖) (y z : Space) :
    ((fun p : Space × Space ↦ χ p.2) =ᶠ[𝓝 (y, z)] fun _ ↦ 1) ∨
      (Function.uncurry q =ᶠ[𝓝 (y, z)] fun _ ↦ 0) := by
  have hsnd : Tendsto (Prod.snd : Space × Space → Space) (𝓝 (y, z)) (𝓝 z) :=
    continuous_snd.continuousAt
  have hb₀ : ∀ᶠ x in 𝓝 z, dist x z < c / 2 := Metric.ball_mem_nhds z (half_pos hc)
  have hb : ∀ᶠ p : Space × Space in 𝓝 (y, z), dist p.2 z < c / 2 := hsnd.eventually hb₀
  by_cases h : ∃ z' ∈ U, dist z' z < c / 2
  · obtain ⟨z', hz', hd⟩ := h
    left
    filter_upwards [hb] with p hp
    by_contra hχ
    have hle := hsep z' hz' p.2 hχ
    rw [← dist_eq_norm] at hle
    have ht := dist_triangle z' z p.2
    rw [dist_comm z p.2] at ht
    linarith only [hle, ht, hd, hp]
  · right
    filter_upwards [hb] with p hp
    by_contra hq
    exact h ⟨p.2, hs p.1 p.2 hq, hp⟩

/-- The physical current Weyl test factors through the fixed left
localization of the evolution forcing, with a separated tail acting on
the unlocalized forcing. The bound uses the same exterior atom as the
physical Weyl pairing. -/
theorem exists_logBand_physical_forcing_tail {K : Set Space} (hK : IsCompact K) :
    ∃ C ≥ (0 : ℝ), ∀ {q : Space → Space → ℝ} {χ : Space → ℝ} {U : Set Space}
      {y₀ : Space} {H J c : ℝ} {W L : Op},
      0 < H → 0 ≤ J → 0 < c →
      Measurable χ → (∀ z, χ z ∈ Icc (0 : ℝ) 1) →
      (∀ y z, q y z ≠ 0 → z ∈ U) →
      (∀ z ∈ U, ∀ v, χ v ≠ 1 → c ≤ ‖z - v‖) →
      let s := fun y z ↦ q y z • hillCurrentMatrix
      NarrowWindowSymbolJets K y₀ J s →
      RepresentsNarrowWindowWeyl y₀ H s W →
      (∀ u i, (𝓕 ((L u) i) : L²) =ᵐ[volume]
        fun x ↦ (χ ((2 * Real.pi * H) • x) : ℂ) * (𝓕 (u i) : L²) x) →
      ‖W - W.comp L‖ ≤ C * J * (H / c) ^ (4 : ℕ) := by
  let μ : Measure Space := volume + Measure.dirac (0 : Space)
  let M := ∫ l : Space, japaneseBracket l ^ (-4 : ℤ) ∂μ
  let C₀ := narrowWindowEnvelopeConstant K
  have hC₀ : 0 ≤ C₀ := by unfold C₀ narrowWindowEnvelopeConstant; positivity
  have hM : 0 ≤ M := integral_nonneg fun _ ↦ by positivity
  refine ⟨4 * C₀ * M * (2 * Real.pi) ^ (4 : ℕ), by positivity, ?_⟩
  intro q χ U y₀ H J c W L hH hJ hc hχ hχ₀ hqU hsep s hs hW hL
  let σ := 2 * Real.pi * H
  have hσ : 0 < σ := by dsimp only [σ]; positivity [Real.pi_pos]
  let a (i j : Fin 2) := narrowWindowEntryAmplitude (fun y z ↦ s y z i j) y₀ H
  let B (l : Space) := C₀ * J * japaneseBracket l ^ (-8 : ℤ)
  have he (i j : Fin 2) (y : Space) (hy : y ∉ K) (z : Space) :
      s y z i j = s y₀ z i j := congrArg (fun X : Mat₂ ↦ X i j) (hs.eq_exterior y hy z)
  have ham (i j : Fin 2) : Measurable (Function.uncurry (a i j)) :=
    measurable_narrowWindowEntryAmplitude hK H (hs.contDiff i j).continuous (he i j)
  have haB (i j : Fin 2) (l z : Space) : ‖a i j l z‖ ≤ B l :=
    (scale_narrowWindowEntryAmplitude hK (q := fun y z ↦ s y z i j) hH (hs.contDiff i j)
      (fun n hn t ↦ hs.norm_iteratedFDeriv_le n hn t i j) (he i j) l z z).1
  have hBi : Integrable B μ := (integrable_shift_weight (-8) (by norm_num)).const_mul _
  have hmajor (l : Space) : B l * ‖l‖ ^ (4 : ℕ) ≤ C₀ * J * japaneseBracket l ^ (-4 : ℤ) := by
    have hj := japaneseBracket_pos l
    calc
      _ ≤ B l * japaneseBracket l ^ (4 : ℕ) := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_le_japaneseBracket l) _) (by positivity)
      _ = _ := by
        dsimp only [B]
        rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ hj.ne']
        rfl
  have hmoment : Integrable (fun l : Space ↦ B l * ‖l‖ ^ (4 : ℕ)) μ :=
    ((integrable_shift_weight (-4) (by norm_num)).const_mul (C₀ * J)).mono'
      ((hBi.aestronglyMeasurable.mul (continuous_norm.pow 4).aestronglyMeasurable))
      (.of_forall fun l ↦ by rw [Real.norm_of_nonneg (by dsimp only [B]; positivity)]; exact hmajor l)
  have haU (i j : Fin 2) (l z : Space) (hn : a i j l z ≠ 0) : σ • z ∈ U := by
    by_contra hz
    have hq₀ (y : Space) : q y (σ • z) = 0 := by
      by_contra hq₀
      exact hz (hqU y _ hq₀)
    have hs₀ (y : Space) : s y (σ • z) i j = 0 := by simp only [s, hq₀, zero_smul, Matrix.zero_apply]
    apply hn
    simp only [a, narrowWindowEntryAmplitude, ← show σ = 2 * Real.pi * H from rfl, hs₀,
      sub_zero, windowSpatialFourier, Real.fourier_eq, smul_zero, integral_zero, ite_self]
  obtain ⟨Loc, hLoc, _⟩ := exists_weylFourierOp_clm (μ := Measure.dirac (0 : Space))
    (q := fun _ x ↦ (χ (σ • x) : ℂ))
    (A := fun _ ↦ 1)
    (by
      have hm : Measurable (fun t : Space × Space ↦ σ • t.2) := by fun_prop
      exact Complex.continuous_ofReal.measurable.comp (hχ.comp hm))
    (integrable_const 1) (.of_forall fun _ x ↦ by
      rw [Complex.norm_real, Real.norm_of_nonneg (hχ₀ _).1]
      exact (hχ₀ _).2)
  have hLocm (u : L²) : Loc u =ᵐ[volume] fun x ↦ (χ (σ • x) : ℂ) * u x := (hLoc u).mono
    fun x hx ↦ by simpa only [weylFourierOp, integral_dirac, smul_zero, sub_zero] using hx
  have hLF (u : PairL²) (i : Fin 2) : Loc (𝓕 (u i) : L²) = 𝓕 ((L u) i) :=
    Lp.ext ((hLocm _).trans (hL u i).symm)
  have hentry (i j : Fin 2) := exists_weylFourierOp_clm (μ := μ) (ham i j) hBi
    (.of_forall (haB i j))
  choose T hT _ using hentry
  have hsplit (i j : Fin 2) := exists_logBand_forcing_operator_split
    hσ hc (ham i j) hχ hχ₀ (haB i j) hBi (haU i j) hsep hmoment (hT i j) hLocm
  choose R hR hRn using hsplit
  let ε := (σ / c) ^ (4 : ℕ) * (C₀ * J * M)
  have hε : 0 ≤ ε := by dsimp only [ε]; positivity
  have hRn' (i j : Fin 2) : ‖R i j‖ ≤ ε := (hRn i j).trans (mul_le_mul_of_nonneg_left
    (calc
      _ ≤ ∫ l : Space, (C₀ * J) * japaneseBracket l ^ (-4 : ℤ) ∂μ :=
        integral_mono hmoment ((integrable_shift_weight (-4) (by norm_num)).const_mul _) hmajor
      _ = C₀ * J * M := integral_const_mul _ _)
    (by positivity))
  have hbound : ‖W - W.comp L‖ ≤ 4 * ε := by
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro u
    let v := (W - W.comp L) u
    have hrow (u : PairL²) (i : Fin 2) :
        (𝓕 ((W u) i) : L²) = T i 0 (𝓕 (u 0) : L²) + T i 1 (𝓕 (u 1) : L²) := by
      apply Lp.ext
      filter_upwards [narrowWindow_matrix_row_ae hK hH hs.contDiff hs.norm_iteratedFDeriv_le
        hs.eq_exterior hW u i, hT i 0 (𝓕 (u 0) : L²), hT i 1 (𝓕 (u 1) : L²),
        Lp.coeFn_add (T i 0 (𝓕 (u 0) : L²)) (T i 1 (𝓕 (u 1) : L²))] with x hx hx₀ hx₁ hsum
      have hxsum : (𝓕 ((W u) i) : L²) x =
          ∑ j, weylFourierOp μ (a i j) (𝓕 (u j) : L²) x := hx
      rw [Fin.sum_univ_two] at hxsum
      exact hxsum.trans ((congrArg₂ (· + ·) hx₀.symm hx₁.symm).trans hsum.symm)
    have hv (i : Fin 2) :
        (𝓕 (v i) : L²) = R i 0 (𝓕 (u 0) : L²) + R i 1 (𝓕 (u 1) : L²) := by
      change (𝓕 ((W u) i - (W (L u)) i) : L²) = _
      rw [fourier_sub, hrow u, hrow (L u), ← hLF u 0, ← hLF u 1]
      have hdiff (j : Fin 2) : T i j (𝓕 (u j) : L²) - T i j (Loc (𝓕 (u j) : L²)) =
          R i j (𝓕 (u j) : L²) := by
        have hh := congrArg (fun X : L² →L[ℂ] L² ↦ X (𝓕 (u j) : L²)) (hR i j)
        change T i j _ = T i j (Loc _) + R i j _ at hh
        rw [hh, add_sub_cancel_left]
      rw [add_sub_add_comm, hdiff 0, hdiff 1]
    have hn (i : Fin 2) : ‖v i‖ ≤ 2 * (ε * ‖u‖) := by
      rw [← Lp.norm_fourier_eq, hv i, two_mul]
      exact (norm_add_le _ _).trans (add_le_add
        (((R i 0).le_opNorm _).trans (mul_le_mul (hRn' i 0)
          (by rw [Lp.norm_fourier_eq]; exact PiLp.norm_apply_le u 0) (norm_nonneg _) hε))
        (((R i 1).le_opNorm _).trans (mul_le_mul (hRn' i 1)
          (by rw [Lp.norm_fourier_eq]; exact PiLp.norm_apply_le u 1) (norm_nonneg _) hε)))
    change ‖v‖ ≤ 4 * ε * ‖u‖
    apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity)
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (hn 0) 2,
      pow_le_pow_left₀ (norm_nonneg _) (hn 1) 2, sq_nonneg (ε * ‖u‖)]
  refine hbound.trans_eq ?_
  dsimp only [ε, σ]
  rw [mul_div_assoc, mul_pow]
  ring

/-- The order-zero matrix in the positive-frequency evolution contributes
the current multiplied by the drift rate. Its ordered product errors have
the same logarithmic scale order as the divided Hill product error. -/
theorem exists_logBand_lower_current_defect {K : Set Space} (hK : IsCompact K)
    {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) :
    ∃ C ≥ (0 : ℝ), ∀ {q r c χ : Space → Space → ℝ} {H : ℝ} {y₀ : Space} {W A : Op},
      0 < H → (∀ y z, q y z ≠ 0 → χ y z = 1) →
      let s := fun y z ↦ q y z • hillCurrentMatrix
      let g := fun y z ↦ χ y z • positiveHillDriftMatrix (r y z) (c y z)
      NarrowWindowSymbolJets K y₀ (L * H ^ (-(1 / 100 : ℝ))) s →
      NarrowWindowSymbolJets K y₀ (M * H ^ (-(1 / 100 : ℝ))) g →
      RepresentsNarrowWindowWeyl y₀ H s W → RepresentsNarrowWindowWeyl y₀ H g A →
      ∃ P : Op,
        RepresentsNarrowWindowWeyl y₀ H
          (fun y z ↦ ((r y z - 2 * c y z) * q y z) • hillCurrentMatrix) P ∧
        ‖A.adjoint.comp W + W.comp A - P‖ ≤ C * H ^ (1 - 2 / 100 : ℝ) := by
  obtain ⟨C, hC, hprod⟩ := exists_narrowWindow_matrix_weyl_product hK hL hM
  refine ⟨2 * C, by positivity, ?_⟩
  intro q r c χ H y₀ W A hH hχ s g hs hg hW hA
  obtain ⟨W', A', Z, hW', hA', hZ, hE⟩ := hprod hH hs.contDiff hg.contDiff
    hs.norm_iteratedFDeriv_le hg.norm_iteratedFDeriv_le hs.eq_exterior hg.eq_exterior
  change RepresentsNarrowWindowWeyl y₀ H s W' at hW'
  change RepresentsNarrowWindowWeyl y₀ H g A' at hA'
  rw [← hW.unique hW', ← hA.unique hA'] at hE
  have hself : W.adjoint = W := ContinuousLinearMap.isSelfAdjoint_iff'.mp
    (isSelfAdjoint_narrowWindow_weyl hK hH hs.contDiff hs.norm_iteratedFDeriv_le hs.eq_exterior
      (fun y z ↦ logBand_hillCurrent_hermitian (q y z)) hW)
  have hZjet := hs.mul hg (mul_nonneg hL (Real.rpow_nonneg hH.le _))
    (mul_nonneg hM (Real.rpow_nonneg hH.le _))
  change RepresentsNarrowWindowWeyl y₀ H (s * g) Z at hZ
  have hZa := hZ.adjoint hK hH (by positivity) hZjet
  have hP := hZa.add hK hZjet.conjTranspose hZjet hZ
  have hsym : (fun y z ↦ ((s * g) y z)ᴴ + (s * g) y z) =
      fun y z ↦ ((r y z - 2 * c y z) * q y z) • hillCurrentMatrix := by
    funext y z
    change (s y z * g y z)ᴴ + s y z * g y z = _
    rw [Matrix.conjTranspose_mul, logBand_hillCurrent_hermitian (q y z)]
    by_cases hq₀ : q y z = 0
    · simp only [s, hq₀, mul_zero, zero_smul, Matrix.zero_mul, add_zero]
    · have hgg : g y z = positiveHillDriftMatrix (r y z) (c y z) := by
        simp only [g, hχ y z hq₀, one_smul]
      rw [hgg]
      simp only [s, Matrix.mul_smul, Matrix.smul_mul, ← smul_add,
        positiveHillDriftMatrix_current, smul_smul, mul_comm (q y z)]
  refine ⟨Z.adjoint + Z, hsym ▸ hP, ?_⟩
  let R := W.comp A - Z
  have heq : A.adjoint.comp W + W.comp A - (Z.adjoint + Z) = R.adjoint + R := by
    simp only [R, map_sub, ContinuousLinearMap.adjoint_comp, hself]
    abel
  rw [heq]
  calc
    _ ≤ 2 * ‖R‖ := by
      simpa only [ContinuousLinearMap.adjoint.norm_map, two_mul] using norm_add_le R.adjoint R
    _ ≤ _ := (mul_le_mul_of_nonneg_left hE zero_le_two).trans_eq (by ring)

end HillProduct

section Spacetime

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {τ : Measure ℝ}

local notation "Op" => E →L[ℂ] E

/-- A pointwise operator defect bound controls its time-square norm with
a constant independent of the time interval. -/
theorem logBand_defect_spacetime_bound {Z : ℝ → E} {R : ℝ → Op} {ε : ℝ}
    (hZ : MemLp Z 2 τ)
    (hRm : AEStronglyMeasurable (fun t ↦ R t (Z t)) τ)
    (hε : 0 ≤ ε) (hR : ∀ᵐ t ∂τ, ‖R t‖ ≤ ε) :
    MemLp (fun t ↦ R t (Z t)) 2 τ ∧
      (∫ t, ‖R t (Z t)‖ ^ 2 ∂τ) ≤ ε ^ 2 * ∫ t, ‖Z t‖ ^ 2 ∂τ := by
  have hd : ∀ᵐ t ∂τ, ‖R t (Z t)‖ ≤ ε * ‖Z t‖ := hR.mono fun t ht ↦
    ((R t).le_opNorm _).trans (mul_le_mul_of_nonneg_right ht (norm_nonneg _))
  have hf := (hZ.norm.const_mul ε).mono hRm (hd.mono fun t ht ↦ by
    rwa [Real.norm_of_nonneg (mul_nonneg hε (norm_nonneg _))])
  refine ⟨hf, ?_⟩
  rw [← integral_const_mul]
  exact integral_mono_ae hf.norm.integrable_sq (hZ.norm.integrable_sq.const_mul _) (hd.mono
    fun t ht ↦ (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans_eq (mul_pow _ _ _))

/-- A uniform test bound, the localized forcing norm, and the separated
remainder bound control the time-square norm of the tested forcing. -/
theorem logBand_forcing_spacetime_bound {F : ℝ → E} {S L R : ℝ → Op} {B ε : ℝ}
    (hF : MemLp F 2 τ) (hLF : MemLp (fun t ↦ L t (F t)) 2 τ)
    (hSm : AEStronglyMeasurable (fun t ↦ S t (F t)) τ)
    (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hS : ∀ᵐ t ∂τ, ‖S t‖ ≤ B)
    (hR : ∀ᵐ t ∂τ, ‖R t‖ ≤ ε)
    (hsplit : ∀ᵐ t ∂τ, S t = (S t).comp (L t) + R t) :
    MemLp (fun t ↦ S t (F t)) 2 τ ∧
      (∫ t, ‖S t (F t)‖ ^ 2 ∂τ) ≤
        2 * B ^ 2 * (∫ t, ‖L t (F t)‖ ^ 2 ∂τ) +
          2 * ε ^ 2 * ∫ t, ‖F t‖ ^ 2 ∂τ := by
  have hd : ∀ᵐ t ∂τ, ‖S t (F t)‖ ≤ B * ‖L t (F t)‖ + ε * ‖F t‖ := by
    filter_upwards [hS, hR, hsplit] with t hb hr hs
    have he : S t (F t) = S t (L t (F t)) + R t (F t) :=
      congrArg (fun A : Op ↦ A (F t)) hs
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add
      (((S t).le_opNorm _).trans (mul_le_mul_of_nonneg_right hb (norm_nonneg _)))
      (((R t).le_opNorm _).trans (mul_le_mul_of_nonneg_right hr (norm_nonneg _))))
  have hmajor := (hLF.norm.const_mul B).add (hF.norm.const_mul ε)
  have hf := hmajor.mono hSm (hd.mono fun t ht ↦ by
    change ‖S t (F t)‖ ≤ ‖B * ‖L t (F t)‖ + ε * ‖F t‖‖
    rwa [Real.norm_of_nonneg (add_nonneg (mul_nonneg hB (norm_nonneg _))
      (mul_nonneg hε (norm_nonneg _)))])
  refine ⟨hf, ?_⟩
  have hL := hLF.norm.integrable_sq.const_mul (2 * B ^ 2)
  have hR' := hF.norm.integrable_sq.const_mul (2 * ε ^ 2)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add hL hR']
  refine integral_mono_ae hf.norm.integrable_sq (hL.add hR') (hd.mono fun t ht ↦ ?_)
  refine (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans ?_
  have h := sq_nonneg (B * ‖L t (F t)‖ - ε * ‖F t‖)
  change _ ≤ 2 * B ^ 2 * ‖L t (F t)‖ ^ 2 + 2 * ε ^ 2 * ‖F t‖ ^ 2
  linarith only [show 0 ≤ 2 * B ^ 2 * ‖L t (F t)‖ ^ 2 + 2 * ε ^ 2 * ‖F t‖ ^ 2 -
    (B * ‖L t (F t)‖ + ε * ‖F t‖) ^ 2 by convert h using 1; ring]

/-- The uniform defect estimate supplies the time-square decay premise
along a family of intervals with bounded field mass. -/
theorem tendsto_logBand_defect_sq_of_uniform_bound {ι : Type*} {l : Filter ι}
    {τ : ι → Measure ℝ} {Z : ι → ℝ → E} {R : ι → ℝ → Op}
    {ε : ι → ℝ} {M : ℝ}
    (hZ : ∀ i, MemLp (Z i) 2 (τ i))
    (hRm : ∀ i, AEStronglyMeasurable (fun t ↦ R i t (Z i t)) (τ i))
    (hε : ∀ i, 0 ≤ ε i) (hεlim : Tendsto ε l (𝓝 0))
    (hZB : ∀ i, (∫ t, ‖Z i t‖ ^ 2 ∂τ i) ≤ M)
    (hR : ∀ i, ∀ᵐ t ∂τ i, ‖R i t‖ ≤ ε i) :
    (∀ i, MemLp (fun t ↦ R i t (Z i t)) 2 (τ i)) ∧
      Tendsto (fun i ↦ ∫ t, ‖R i t (Z i t)‖ ^ 2 ∂τ i) l (𝓝 0) := by
  have h i := logBand_defect_spacetime_bound (hZ i) (hRm i) (hε i) (hR i)
  refine ⟨fun i ↦ (h i).1, squeeze_zero
    (g := fun i ↦ ε i ^ 2 * M) (fun i ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun i ↦
      (h i).2.trans (mul_le_mul_of_nonneg_left (hZB i) (sq_nonneg _))) ?_⟩
  simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul] using
    (hεlim.pow 2).mul_const M

/-- Decay of the fixed left-localized forcing and decay of the separated
operator bound supply the tested-forcing time-square decay. -/
theorem tendsto_logBand_forcing_sq_of_localized_decay {ι : Type*} {l : Filter ι}
    {τ : ι → Measure ℝ} {F : ι → ℝ → E} {S L R : ι → ℝ → Op}
    {ε : ι → ℝ} {B M : ℝ}
    (hF : ∀ i, MemLp (F i) 2 (τ i))
    (hLF : ∀ i, MemLp (fun t ↦ L i t (F i t)) 2 (τ i))
    (hSm : ∀ i, AEStronglyMeasurable (fun t ↦ S i t (F i t)) (τ i))
    (hB : 0 ≤ B) (hε : ∀ i, 0 ≤ ε i) (hεlim : Tendsto ε l (𝓝 0))
    (hFL : Tendsto (fun i ↦ ∫ t, ‖L i t (F i t)‖ ^ 2 ∂τ i) l (𝓝 0))
    (hFB : ∀ i, (∫ t, ‖F i t‖ ^ 2 ∂τ i) ≤ M)
    (hS : ∀ i, ∀ᵐ t ∂τ i, ‖S i t‖ ≤ B)
    (hR : ∀ i, ∀ᵐ t ∂τ i, ‖R i t‖ ≤ ε i)
    (hsplit : ∀ i, ∀ᵐ t ∂τ i, S i t = (S i t).comp (L i t) + R i t) :
    (∀ i, MemLp (fun t ↦ S i t (F i t)) 2 (τ i)) ∧
      Tendsto (fun i ↦ ∫ t, ‖S i t (F i t)‖ ^ 2 ∂τ i) l (𝓝 0) := by
  have h i := logBand_forcing_spacetime_bound (hF i) (hLF i) (hSm i) hB (hε i)
    (hS i) (hR i) (hsplit i)
  refine ⟨fun i ↦ (h i).1, squeeze_zero
    (g := fun i ↦ 2 * B ^ 2 * (∫ t, ‖L i t (F i t)‖ ^ 2 ∂τ i) + 2 * ε i ^ 2 * M)
    (fun i ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun i ↦
      (h i).2.trans (add_le_add_right
        (mul_le_mul_of_nonneg_left (hFB i) (mul_nonneg zero_le_two (sq_nonneg (ε i)))) _)) ?_⟩
  simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_mul, add_zero] using
    (hFL.const_mul (2 * B ^ 2)).add (((hεlim.pow 2).const_mul 2).mul_const M)

end Spacetime

section PhysicalForcingSpacetime

local notation "PairL²" => PiLp 2 (fun _ : Fin 2 ↦ L²)
local notation "Op" => PairL² →L[ℂ] PairL²

/-- The physical current forcing estimate over any time measure. Its constants
depend on the symbol jets, the fixed localization, and the spatial support.
The separated remainder costs a power of the largest semiclassical scale. -/
theorem exists_logBand_physical_forcing_spacetime_bound {K : Set Space} (hK : IsCompact K)
    {χ : Space → ℝ} {U : Set Space} {c : ℝ} (hc : 0 < c)
    (hχ : Measurable χ) (hχ₀ : ∀ z, χ z ∈ Icc (0 : ℝ) 1)
    (hsep : ∀ z ∈ U, ∀ v, χ v ≠ 1 → c ≤ ‖z - v‖)
    {J : ℝ} (hJ : 0 ≤ J) :
    ∃ C ≥ (0 : ℝ), ∀ {τ : Measure ℝ} {q : ℝ → Space → Space → ℝ}
      {H : ℝ → ℝ} {S L : ℝ → Op} {F : ℝ → PairL²} {y₀ : Space} {h B : ℝ},
      0 ≤ h → 0 ≤ B →
      MemLp F 2 τ → MemLp (fun t ↦ L t (F t)) 2 τ →
      AEStronglyMeasurable (fun t ↦ S t (F t)) τ →
      (∀ᵐ t ∂τ, 0 < H t ∧ H t ≤ h) → (∀ᵐ t ∂τ, ‖S t‖ ≤ B) →
      (∀ᵐ t ∂τ, ∀ y z, q t y z ≠ 0 → z ∈ U) →
      (∀ᵐ t ∂τ, NarrowWindowSymbolJets K y₀ (J * H t ^ (-(1 / 100 : ℝ)))
        (fun y z ↦ q t y z • hillCurrentMatrix)) →
      (∀ᵐ t ∂τ, RepresentsNarrowWindowWeyl y₀ (H t)
        (fun y z ↦ q t y z • hillCurrentMatrix) (S t)) →
      (∀ᵐ t ∂τ, ∀ u i, (𝓕 ((L t u) i) : L²) =ᵐ[volume]
        fun x ↦ (χ ((2 * Real.pi * H t) • x) : ℂ) * (𝓕 (u i) : L²) x) →
      MemLp (fun t ↦ S t (F t)) 2 τ ∧
      (∫ t, ‖S t (F t)‖ ^ 2 ∂τ) ≤
        2 * B ^ 2 * (∫ t, ‖L t (F t)‖ ^ 2 ∂τ) +
          2 * (C * h ^ (4 - 1 / 100 : ℝ)) ^ 2 * ∫ t, ‖F t‖ ^ 2 ∂τ := by
  obtain ⟨C, hC, htail⟩ := exists_logBand_physical_forcing_tail hK
  refine ⟨C * J / c ^ (4 : ℕ), by positivity, ?_⟩
  intro τ q H S L F y₀ h B hh hB hF hLF hSm hH hS hqU hjet hrep hL
  let R (t : ℝ) := S t - (S t).comp (L t)
  have hR : ∀ᵐ t ∂τ, ‖R t‖ ≤ (C * J / c ^ (4 : ℕ)) * h ^ (4 - 1 / 100 : ℝ) := by
    filter_upwards [hH, hqU, hjet, hrep, hL] with t hHt htU htJ htR htL
    have ht := htail (q := q t) (W := S t) (L := L t) hHt.1 (mul_nonneg hJ (Real.rpow_nonneg hHt.1.le _))
      hc hχ hχ₀ htU hsep htJ htR htL
    calc
      ‖R t‖ ≤ C * (J * H t ^ (-(1 / 100 : ℝ))) * (H t / c) ^ (4 : ℕ) := ht
      _ = (C * J / c ^ (4 : ℕ)) * H t ^ (4 - 1 / 100 : ℝ) := by
        rw [sub_eq_add_neg, Real.rpow_add hHt.1,
          show H t ^ (4 : ℝ) = H t ^ (4 : ℕ) from Real.rpow_natCast (H t) 4, div_pow]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow hHt.1.le hHt.2 (by norm_num)) (by positivity)
  have hs : ∀ᵐ t ∂τ, S t = (S t).comp (L t) + R t :=
    .of_forall fun t ↦ by dsimp only [R]; abel
  exact logBand_forcing_spacetime_bound (R := R) hF hLF hSm hB
    (mul_nonneg (div_nonneg (mul_nonneg hC hJ) (by positivity))
      (Real.rpow_nonneg hh _)) hS hR hs

/-- The tested forcing in the physical current identity tends to zero in
time-square norm under the fixed left-localized decay of the evolution
error. This applies to varying time measures, including restricted
Lebesgue measure on the integration intervals. -/
theorem tendsto_logBand_physical_forcing_sq {ι : Type*} {l : Filter ι}
    {K U : Set Space} (hK : IsCompact K) {χ : Space → ℝ} {c : ℝ} (hc : 0 < c)
    (hχ : Measurable χ) (hχ₀ : ∀ z, χ z ∈ Icc (0 : ℝ) 1)
    (hsep : ∀ z ∈ U, ∀ v, χ v ≠ 1 → c ≤ ‖z - v‖)
    {τ : ι → Measure ℝ} {q : ι → ℝ → Space → Space → ℝ}
    {H : ι → ℝ → ℝ} {S L : ι → ℝ → Op} {F : ι → ℝ → PairL²}
    {y₀ : Space} {h : ι → ℝ} {J B M : ℝ}
    (hJ : 0 ≤ J) (hB : 0 ≤ B) (hh : ∀ i, 0 ≤ h i) (hhlim : Tendsto h l (𝓝 0))
    (hF : ∀ i, MemLp (F i) 2 (τ i)) (hFB : ∀ i, (∫ t, ‖F i t‖ ^ 2 ∂τ i) ≤ M)
    (hLF : ∀ i, MemLp (fun t ↦ L i t (F i t)) 2 (τ i))
    (hFL : Tendsto (fun i ↦ ∫ t, ‖L i t (F i t)‖ ^ 2 ∂τ i) l (𝓝 0))
    (hSm : ∀ i, AEStronglyMeasurable (fun t ↦ S i t (F i t)) (τ i))
    (hH : ∀ i, ∀ᵐ t ∂τ i, 0 < H i t ∧ H i t ≤ h i)
    (hS : ∀ i, ∀ᵐ t ∂τ i, ‖S i t‖ ≤ B)
    (hqU : ∀ i, ∀ᵐ t ∂τ i, ∀ y z, q i t y z ≠ 0 → z ∈ U)
    (hjet : ∀ i, ∀ᵐ t ∂τ i, NarrowWindowSymbolJets K y₀ (J * H i t ^ (-(1 / 100 : ℝ)))
      (fun y z ↦ q i t y z • hillCurrentMatrix))
    (hrep : ∀ i, ∀ᵐ t ∂τ i, RepresentsNarrowWindowWeyl y₀ (H i t)
      (fun y z ↦ q i t y z • hillCurrentMatrix) (S i t))
    (hL : ∀ i, ∀ᵐ t ∂τ i, ∀ u j, (𝓕 ((L i t u) j) : L²) =ᵐ[volume]
      fun x ↦ (χ ((2 * Real.pi * H i t) • x) : ℂ) * (𝓕 (u j) : L²) x) :
    (∀ i, MemLp (fun t ↦ S i t (F i t)) 2 (τ i)) ∧
      Tendsto (fun i ↦ ∫ t, ‖S i t (F i t)‖ ^ 2 ∂τ i) l (𝓝 0) := by
  obtain ⟨C, hC, hb⟩ := exists_logBand_physical_forcing_spacetime_bound hK hc hχ hχ₀ hsep hJ
  have hb' i := hb (hh i) hB (hF i) (hLF i) (hSm i) (hH i) (hS i) (hqU i) (hjet i) (hrep i) (hL i)
  refine ⟨fun i ↦ (hb' i).1, squeeze_zero
    (g := fun i ↦ 2 * B ^ 2 * (∫ t, ‖L i t (F i t)‖ ^ 2 ∂τ i) +
      2 * (C * h i ^ (4 - 1 / 100 : ℝ)) ^ 2 * M)
    (fun i ↦ integral_nonneg fun _ ↦ sq_nonneg _) (fun i ↦
      (hb' i).2.trans (add_le_add_right (mul_le_mul_of_nonneg_left (hFB i)
        (mul_nonneg zero_le_two (sq_nonneg (C * h i ^ (4 - 1 / 100 : ℝ))))) _)) ?_⟩
  have hdec := (hhlim.rpow_const_nhds_zero (p := (4 - 1 / 100 : ℝ)) (by norm_num)).const_mul C
  simp only [mul_zero] at hdec
  simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_mul, add_zero] using
    (hFL.const_mul (2 * B ^ 2)).add (((hdec.pow 2).const_mul 2).mul_const M)

end PhysicalForcingSpacetime

end NLW
