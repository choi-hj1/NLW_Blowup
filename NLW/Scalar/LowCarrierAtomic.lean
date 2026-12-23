module

public import NLW.Scalar.LowCarrierTransition
import NLW.Scalar.AtomicTail
import NLW.Scalar.TemporalProducts
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Atomic shift measures in the localized low carrier errors

A spatially constant symbol acts at shift zero. A fixed finite shift measure
can carry that multiplier and a uniform envelope for the compact perturbation.
-/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

local notation "J" => japaneseBracket
local notation "dx" => (volume : Measure Space)

/-- A unit atom at zero and a volume density dominating the perturbation. -/
@[expose] noncomputable def lowCarrierAtomicMeasure (ρ : Space → ℝ≥0) : Measure Space :=
  Measure.dirac 0 + volume.withDensity (fun z ↦ (ρ z : ℝ≥0∞))

/-- The multiplier value occupies the atom. Away from it, divide the
perturbation amplitude by the density of the reference shift measure. -/
@[expose] noncomputable def lowCarrierAtomicAmplitude
    (ρ : Space → ℝ≥0) (a : Space → ℂ) (q : Space → Space → ℂ) (z ξ : Space) : ℂ :=
  if z = 0 then a ξ else ((ρ z : ℝ)⁻¹) • q z ξ

/-- The measured Weyl action equals the constant multiplier plus the
Fourier shift integral of the perturbation. -/
theorem weylShiftIntegral_lowCarrierAtomic_eq {ρ : Space → ℝ≥0}
    (hρ : Measurable ρ) (a : Space → ℂ) (q : Space → Space → ℂ) (v : Space → ℂ)
    (hq : ∀ z ξ, ρ z = 0 → q z ξ = 0) (x : Space)
    (hi : Integrable (fun z ↦ lowCarrierAtomicAmplitude ρ a q z
      (x - (1 / 2 : ℝ) • z) * v (x - z)) (lowCarrierAtomicMeasure ρ)) :
    weylShiftIntegral (lowCarrierAtomicMeasure ρ) (lowCarrierAtomicAmplitude ρ a q) v x =
      a x * v x + weylShiftIntegral volume q v x := by
  rw [lowCarrierAtomicMeasure, integrable_add_measure] at hi
  unfold weylShiftIntegral
  rw [lowCarrierAtomicMeasure, integral_add_measure hi.1 hi.2,
    integral_dirac, integral_withDensity_eq_integral_smul hρ]
  simp only [smul_zero, sub_zero, lowCarrierAtomicAmplitude]
  congr 1
  apply integral_congr_ae
  filter_upwards [Measure.ae_ne dx (0 : Space)] with z hz
  rw [ite_eq_right hz, NNReal.smul_def, ← smul_mul_assoc, smul_smul]
  by_cases hzρ : ρ z = 0
  · simp only [hq _ _ hzρ, zero_mul, smul_zero]
  · rw [mul_inv_cancel₀ (by exact_mod_cast hzρ), one_smul]

/-- A density envelope becomes a pointwise symbol bound after normalization. -/
theorem norm_lowCarrierAtomicAmplitude_le {ρ : Space → ℝ≥0} {a : Space → ℂ}
    {q : Space → Space → ℂ} {w : Space → ℝ} (ha : ∀ ξ, ‖a ξ‖ ≤ w ξ)
    (hq : ∀ z ξ, ‖q z ξ‖ ≤ (ρ z : ℝ) * w ξ) (z ξ : Space) :
    ‖lowCarrierAtomicAmplitude ρ a q z ξ‖ ≤ w ξ := by
  unfold lowCarrierAtomicAmplitude
  split_ifs with hz
  · exact ha ξ
  by_cases hr : ρ z = 0
  · simpa only [hr, NNReal.coe_zero, inv_zero, zero_smul, norm_zero] using
      (norm_nonneg (a ξ)).trans (ha ξ)
  have hr' : 0 < (ρ z : ℝ) := by exact_mod_cast pos_of_ne_zero hr
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr'.le)]
  calc
    _ ≤ (ρ z : ℝ)⁻¹ * ((ρ z : ℝ) * w ξ) :=
      mul_le_mul_of_nonneg_left (hq z ξ) (inv_nonneg.mpr hr'.le)
    _ = w ξ := by rw [← mul_assoc, inv_mul_cancel₀ hr'.ne', one_mul]

/-- The mixed measure has exactly the sum of the atom mass and the weighted
density moment. -/
theorem lowCarrierAtomicMeasure_moment {ρ : Space → ℝ≥0} (hρ : Measurable ρ)
    {d : ℕ} (hi : Integrable (fun z ↦ J z ^ d * (ρ z : ℝ)) dx) :
    Integrable (fun z ↦ J z ^ d) (lowCarrierAtomicMeasure ρ) ∧
      (∫ z, J z ^ d ∂(lowCarrierAtomicMeasure ρ)) =
        1 + ∫ z, J z ^ d * (ρ z : ℝ) := by
  have he : lowCarrierAtomicMeasure ρ = atomicShiftMeasure 1 (fun z ↦ (ρ z : ℝ)) := by
    unfold lowCarrierAtomicMeasure atomicShiftMeasure
    simp only [ENNReal.coe_one, one_smul, Real.norm_of_nonneg (NNReal.coe_nonneg _),
      ENNReal.ofReal_coe_nnreal]
  rw [he]
  simpa only [NNReal.coe_one, Real.norm_of_nonneg (NNReal.coe_nonneg _)] using
    atomic_shift_moment_eq (a := 1) (f := fun z ↦ (ρ z : ℝ))
      hρ.coe_nnreal_real.aestronglyMeasurable
      (by simpa only [Real.norm_of_nonneg (NNReal.coe_nonneg _)] using hi)

/-- A separated shift kernel with finite reference measures has a joint
spacetime bound. Its absolute shift integral exists at almost every
spacetime point. The coefficient of the bound spends one extra moment. -/
theorem lowCarrier_measure_product_spacetime_bound {ι : Type*} [Fintype ι]
    {τ : Measure ℝ} [SFinite τ] {μ : ι → Measure Space} [∀ i, IsFiniteMeasure (μ i)]
    {c C b : ℝ} {H : ℝ → ℝ} {g : ℝ × Space → ℂ}
    {K : (ℝ × Space) × (ι → Space) → ℂ} {d : ℕ}
    (hc : 0 < c) (hC : 0 ≤ C) (hb : 0 ≤ b)
    (hH : ∀ᵐ a ∂τ, 0 < H a ∧ H a ≤ b)
    (hK : Measurable K) (hg : Measurable g) (hg₂ : MemLp g 2 (τ.prod dx))
    (hM : ∀ i, Integrable (fun z ↦ J z ^ (d + 1)) (μ i))
    (hs : ∀ᵐ a ∂τ, ∀ x z, totalShiftSize z < c / H a → K ((a, x), z) = 0)
    (hdom : ∀ᵐ a ∂τ, ∀ x z, ‖K ((a, x), z)‖ ≤
      (C * (1 + totalShiftSize z) ^ d) * ‖g (a, x - ∑ i, z i)‖) :
    let E := fun ax ↦ ∫ z, K (ax, z) ∂(Measure.pi μ)
    (∀ᵐ ax ∂(τ.prod dx), Integrable (fun z ↦ K (ax, z)) (Measure.pi μ)) ∧
      MemLp E 2 (τ.prod dx) ∧ lpNorm E 2 (τ.prod dx) ≤
        (C * ((b / c) * (((Fintype.card ι : ℝ) + 1) ^ (d + 1) *
          ∏ i, ∫ z, J z ^ (d + 1) ∂(μ i)))) * lpNorm g 2 (τ.prod dx) := by
  intro E
  let D := ((Fintype.card ι : ℝ) + 1) ^ (d + 1) * ∏ i, ∫ z, J z ^ (d + 1) ∂(μ i)
  have hD : 0 ≤ D := mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ ↦
    integral_nonneg fun z ↦ pow_nonneg (japaneseBracket_pos z).le _)
  have hslice : ∀ᵐ a ∂τ, MemLp (fun x ↦ g (a, x)) 2 dx := by
    have hi := (memLp_two_iff_integrable_sq_norm hg₂.aestronglyMeasurable).mp hg₂
    filter_upwards [hi.prod_right_ae] with a ha
    exact (memLp_two_iff_integrable_sq_norm
      (hg.comp measurable_prodMk_left).aestronglyMeasurable).mpr ha
  have hest (a : ℝ) (ha : 0 < H a ∧ H a ≤ b)
      (hga : MemLp (fun x ↦ g (a, x)) 2 dx)
      (hsa : ∀ x z, totalShiftSize z < c / H a → K ((a, x), z) = 0)
      (hda : ∀ x z, ‖K ((a, x), z)‖ ≤
        (C * (1 + totalShiftSize z) ^ d) * ‖g (a, x - ∑ i, z i)‖) :=
    memLp_lowCarrier_measure_product_tail (K := fun x z ↦ K ((a, x), z)) (d := d) (m := 1) ha.1 hc hC
      (hK.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
      (hg.comp measurable_prodMk_left) hga hM hsa hda
  have hE : Measurable E := hK.stronglyMeasurable.integral_prod_right'.measurable
  refine ⟨?_, ?_⟩
  · apply (Measure.ae_prod_iff_ae_ae ?_).2
    · filter_upwards [hH, hslice, hs, hdom] with a ha hga hsa hda using (hest a ha hga hsa hda).1
    have hm : Measurable (fun ax ↦ ∫⁻ z, ‖K (ax, z)‖ₑ ∂(Measure.pi μ)) :=
      hK.eNorm.lintegral_prod_right'
    have heq : {ax | Integrable (fun z ↦ K (ax, z)) (Measure.pi μ)} =
        {ax | (∫⁻ z, ‖K (ax, z)‖ₑ ∂(Measure.pi μ)) < ∞} := by
      ext ax
      exact and_iff_right (hK.comp (measurable_prodMk_left (x := ax))).aestronglyMeasurable
    rw [heq]
    exact measurableSet_lt hm measurable_const
  · apply spacetime_memLp_two_of_slice_bound
      (mul_nonneg hC (mul_nonneg (div_nonneg hb hc.le) hD)) hg₂ hE.aestronglyMeasurable
    filter_upwards [hH, hs, hdom] with a ha hsa hda
    intro hga
    obtain ⟨_, hm, hn⟩ := hest a ha hga hsa hda
    refine ⟨hm, hn.trans (mul_le_mul_of_nonneg_right ?_ lpNorm_nonneg)⟩
    simpa only [pow_one] using mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ha.2 hc.le) hD) hC

/-- Uniform input energy and a shrinking carrier scale force the measured
localized kernel to converge to zero in spacetime `L²`. -/
theorem tendsto_lpNorm_lowCarrier_measure_product_tail {ι : Type*} [Fintype ι]
    {τ : Measure ℝ} [SFinite τ] {μ : ι → Measure Space} [∀ i, IsFiniteMeasure (μ i)]
    {c C B : ℝ} {h : ℕ → ℝ} {H : ℕ → ℝ → ℝ} {g : ℕ → ℝ × Space → ℂ}
    {K : ℕ → (ℝ × Space) × (ι → Space) → ℂ} {d : ℕ}
    (hc : 0 < c) (hC : 0 ≤ C) (hh : Tendsto h atTop (𝓝 0)) (hh₀ : ∀ n, 0 ≤ h n)
    (hH : ∀ n, ∀ᵐ a ∂τ, 0 < H n a ∧ H n a ≤ h n)
    (hK : ∀ n, Measurable (K n)) (hg : ∀ n, Measurable (g n))
    (hg₂ : ∀ n, MemLp (g n) 2 (τ.prod dx)) (hgB : ∀ n, lpNorm (g n) 2 (τ.prod dx) ≤ B)
    (hM : ∀ i, Integrable (fun z ↦ J z ^ (d + 1)) (μ i))
    (hs : ∀ n, ∀ᵐ a ∂τ, ∀ x z, totalShiftSize z < c / H n a → K n ((a, x), z) = 0)
    (hdom : ∀ n, ∀ᵐ a ∂τ, ∀ x z, ‖K n ((a, x), z)‖ ≤
      (C * (1 + totalShiftSize z) ^ d) * ‖g n (a, x - ∑ i, z i)‖) :
    let E := fun n ax ↦ ∫ z, K n (ax, z) ∂(Measure.pi μ)
    (∀ n, ∀ᵐ ax ∂(τ.prod dx), Integrable (fun z ↦ K n (ax, z)) (Measure.pi μ)) ∧
      (∀ n, MemLp (E n) 2 (τ.prod dx)) ∧
      Tendsto (fun n ↦ lpNorm (E n) 2 (τ.prod dx)) atTop (𝓝 0) := by
  intro E
  let D := ((Fintype.card ι : ℝ) + 1) ^ (d + 1) * ∏ i, ∫ z, J z ^ (d + 1) ∂(μ i)
  have hD : 0 ≤ D := mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ ↦
    integral_nonneg fun z ↦ pow_nonneg (japaneseBracket_pos z).le _)
  have hbound n := lowCarrier_measure_product_spacetime_bound hc hC (hh₀ n)
    (hH n) (hK n) (hg n) (hg₂ n) hM (hs n) (hdom n)
  refine ⟨fun n ↦ (hbound n).1, fun n ↦ (hbound n).2.1,
    squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ (hbound n).2.2.trans
      (mul_le_mul_of_nonneg_left (hgB n) (mul_nonneg hC
        (mul_nonneg (div_nonneg (hh₀ n) hc.le) hD)))) ?_⟩
  simpa only [zero_div, zero_mul, mul_zero] using
    (tendsto_const_nhds (x := C)).mul ((hh.div_const c).mul
      (tendsto_const_nhds (x := D))) |>.mul (tendsto_const_nhds (x := B))

private theorem integral_measured_fin_two
    {μ : Fin 2 → Measure Space} [∀ i, IsFiniteMeasure (μ i)]
    (F : (Fin 2 → Space) → ℂ) (hF : Integrable F (Measure.pi μ)) :
    (∫ z, F z ∂(Measure.pi μ)) = ∫ z₀, ∫ z₁, F ![z₀, z₁] ∂(μ 1) ∂(μ 0) := by
  let e := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ Space)
  have he : MeasurePreserving e (Measure.pi μ) ((μ 0).prod (μ 1)) :=
    measurePreserving_piFinTwo μ
  have hi := (he.symm.integrable_comp_emb e.symm.measurableEmbedding).2 hF
  rw [← he.symm.integral_comp' F]
  exact integral_prod _ hi

private theorem integral_measured_fin_three
    {μ : Fin 3 → Measure Space} [∀ i, IsFiniteMeasure (μ i)]
    (F : (Fin 3 → Space) → ℂ) (hF : Integrable F (Measure.pi μ)) :
    (∫ z, F z ∂(Measure.pi μ)) = ∫ z₀, ∫ z₁, ∫ z₂, F ![z₀, z₁, z₂] ∂(μ 2) ∂(μ 1) ∂(μ 0) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ Space) 0
  let ν : Fin 2 → Measure Space := fun i ↦ μ ((0 : Fin 3).succAbove i)
  have he : MeasurePreserving e (Measure.pi μ) ((μ 0).prod (Measure.pi ν)) :=
    measurePreserving_piFinSuccAbove μ 0
  have hi := (he.symm.integrable_comp_emb e.symm.measurableEmbedding).2 hF
  rw [← he.symm.integral_comp' F]
  change (∫ z, (F ∘ e.symm) z ∂((μ 0).prod (Measure.pi ν))) = _
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [hi.prod_right_ae] with z hz
  change (∫ y, F (e.symm (z, y)) ∂(Measure.pi ν)) = _
  rw [integral_measured_fin_two (fun s ↦ F (e.symm (z, s))) hz]
  congr 1
  funext s
  congr 1
  funext t
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The two-shift product integral is the exact composed Weyl localization
of the low commutator, including shifts at zero. -/
theorem integral_lowCarrierDirectLocalizedKernel_measure_eq
    {μ : Fin 2 → Measure Space} [∀ i, IsFiniteMeasure (μ i)]
    (H : ℝ) (χ : ℝ → ℝ) (p q : Space → Space → ℂ) (v : Space → ℂ) (x : Space)
    (hi : Integrable (lowCarrierDirectLocalizedKernel H χ p q v x) (Measure.pi μ)) :
    (∫ z, lowCarrierDirectLocalizedKernel H χ p q v x z ∂(Measure.pi μ)) =
      weylShiftIntegral (μ 0) p (lowCarrierCommutator (μ 1) H χ q v) x := by
  rw [integral_measured_fin_two _ hi, weylShiftIntegral]
  congr 1
  funext z
  simp only [lowCarrierDirectLocalizedKernel, Matrix.cons_val_zero, Matrix.cons_val_one,
    integral_const_mul, lowCarrierCommutator]

/-- The three-shift product integral is the exact composition with the
outer dispersion and the localizer in their original order. -/
theorem integral_lowCarrierLocalizedKernel_measure_eq
    {μ : Fin 3 → Measure Space} [∀ i, IsFiniteMeasure (μ i)]
    (H α : ℝ) (χ : ℝ → ℝ) (p l q : Space → Space → ℂ) (v : Space → ℂ) (x : Space)
    (hi : Integrable (lowCarrierLocalizedKernel H α χ p l q v x) (Measure.pi μ)) :
    (∫ z, lowCarrierLocalizedKernel H α χ p l q v x z ∂(Measure.pi μ)) =
      weylShiftIntegral (μ 0) p
        (weylShiftIntegral (μ 1) l (fun y ↦ α • lowCarrierCommutator (μ 2) H χ q v y)) x := by
  rw [integral_measured_fin_three _ hi, weylShiftIntegral]
  simp only [lowCarrierLocalizedKernel, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, weylShiftIntegral, lowCarrierCommutator, integral_const_mul,
    integral_smul, mul_assoc]

/-- Joint spacetime convergence for a localized spatial commutator with an
outer dispersion. The unscaled output uses saturated displacement energy.
The scaled output uses ordinary spatial energy. All three shifts may have atoms. -/
theorem tendsto_lpNorm_lowCarrierLocalized_measure {τ : Measure ℝ} [SFinite τ]
    {μ : Fin 3 → Measure Space} [∀ i, IsFiniteMeasure (μ i)]
    (scaled : Bool) (r : ℕ) {K₀ B : ℝ} {χ : ℝ → ℝ} {L : ℝ≥0}
    {h : ℕ → ℝ} {H : ℕ → ℝ → ℝ}
    {p l q : ℕ → ℝ → Space → Space → ℂ} {v : ℕ → ℝ → Space → ℂ}
    (hK : 0 < K₀) (hχ : LipschitzWith L χ)
    (hone : ∀ t, t ≤ K₀ → χ t = 1) (hzero : ∀ t, 2 * K₀ ≤ t → χ t = 0)
    (hh : Tendsto h atTop (𝓝 0)) (hh₀ : ∀ n, 0 ≤ h n)
    (hH : ∀ n, ∀ᵐ a ∂τ, 0 < H n a ∧ H n a ≤ h n ∧ H n a ≤ 1)
    (hM : ∀ i, Integrable (fun z ↦ J z ^ (r + 1 + 3 + 1 + 1)) (μ i))
    (hsupp : ∀ n a z x, K₀ / 2 < H n a * J x → p n a z x = 0)
    (hp : ∀ n a z x, ‖p n a z x‖ ≤ 1)
    (hl : ∀ n a z x, ‖l n a z x‖ ≤ J x)
    (hq : ∀ n a z x, ‖q n a z x‖ ≤ J x ^ (r + 1)) :
    let α (n : ℕ) (a : ℝ) := if scaled then H n a else 1
    let e (n : ℕ) (a : ℝ) (x : Space) := if scaled then 1 else carrierQ (H n a) x
    let g := fun n (ax : ℝ × Space) ↦ (J ax.2 ^ r * e n ax.1 ax.2) • v n ax.1 ax.2
    let K := fun n (t : (ℝ × Space) × (Fin 3 → Space)) ↦
      lowCarrierLocalizedKernel (H n t.1.1) (α n t.1.1) χ
        (p n t.1.1) (l n t.1.1) (q n t.1.1) (v n t.1.1) t.1.2 t.2
    let E := fun n ax ↦ ∫ z, K n (ax, z) ∂(Measure.pi μ)
    (∀ n, Measurable (K n)) → (∀ n, Measurable (g n)) →
    (∀ n, MemLp (g n) 2 (τ.prod dx)) → (∀ n, lpNorm (g n) 2 (τ.prod dx) ≤ B) →
    (∀ n, Measurable (E n)) ∧
    (∀ n, ∀ᵐ ax ∂(τ.prod dx), Integrable (fun z ↦ K n (ax, z)) (Measure.pi μ)) ∧
    (∀ n, E n =ᵐ[τ.prod dx] fun ax ↦
      weylShiftIntegral (μ 0) (p n ax.1)
        (weylShiftIntegral (μ 1) (l n ax.1)
          (fun y ↦ α n ax.1 • lowCarrierCommutator (μ 2) (H n ax.1) χ
            (q n ax.1) (v n ax.1) y)) ax.2) ∧
    (∀ n, MemLp (E n) 2 (τ.prod dx)) ∧
      Tendsto (fun n ↦ lpNorm (E n) 2 (τ.prod dx)) atTop (𝓝 0) := by
  intro α e g K E hKm hgm hg₂ hgB
  let C : ℝ := (L : ℝ) * (2 + 2 * K₀) * Real.sqrt 2 * (2 * K₀ + 1)
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  obtain ⟨hi, hE, hlim⟩ := tendsto_lpNorm_lowCarrier_measure_product_tail
    (c := K₀ / 4) (d := r + 1 + 3 + 1) (C := 2 ^ (r + 2) * C)
    (K := K) (g := g) (μ := μ) (by positivity) (by positivity) hh hh₀
    (fun n ↦ (hH n).mono fun _ ha ↦ ⟨ha.1, ha.2.1⟩) hKm hgm hg₂ hgB hM
    (by
      intro n
      filter_upwards [hH n] with a ha x z hz
      have hz' := low_carrier_three_shift_kernel_eq_zero
        (q := q n a) (v := v n a) (l := l n a) ha.1 hone (hsupp n a) x z hz
      have he : K n ((a, x), z) = (α n a : ℂ) *
          (p n a (z 0) (x - (1 / 2 : ℝ) • z 0) *
            l n a (z 1) (x - z 0 - (1 / 2 : ℝ) • z 1) *
            highCutoffCommutatorKernel (H n a) χ (fun _ ↦ 1) (q n a) (v n a)
              (x - z 0 - z 1) (z 2)) := by
        simp only [K, lowCarrierLocalizedKernel, Complex.real_smul]
        ring
      rw [he, hz', mul_zero])
    (by
      intro n
      filter_upwards [hH n] with a ha x z
      have hα : 0 ≤ α n a := by
        by_cases hs : scaled = true <;> simp [α, hs, ha.1.le]
      have he : ∀ y, 0 ≤ e n a y := by
        intro y
        by_cases hs : scaled = true <;> simp [e, hs, (carrierQ_pos_le_bracket (H n a) y).1.le]
      simpa only [K, g, lowCarrierLocalizedKernel, norm_one, Finset.prod_const_one, mul_one] using
        norm_lowCarrier_three_shift_kernel_le (H := H n a) (f := fun _ _ ↦ 1) r 3 hα hC he
          (fun z x ↦ by simpa only [norm_one] using hp n a z x)
          (fun z x ↦ by simpa only [norm_one, one_mul] using hl n a z x)
          (fun z x ↦ by simpa only [norm_one, one_mul] using hq n a z x)
          (fun y s ↦ by
            have hb := low_carrier_increment_weighted_le ha.1.le ha.2.2
              (show 0 ≤ 2 * K₀ by positivity) hχ hzero y s
            by_cases hs : scaled = true
            · simpa only [α, e, hs, ite_true, mul_one, C] using hb.2.2
            · simpa only [α, e, hs, Bool.false_eq_true, ite_false, one_mul, C] using hb.2.1)
          x z)
  refine ⟨fun n ↦ (hKm n).stronglyMeasurable.integral_prod_right'.measurable, hi, ?_, hE, hlim⟩
  intro n
  filter_upwards [hi n] with ax hax
  exact integral_lowCarrierLocalizedKernel_measure_eq (μ := μ)
    (H n ax.1) (α n ax.1) χ (p n ax.1) (l n ax.1) (q n ax.1) (v n ax.1) ax.2 hax

private theorem lowCarrier_inc_sat_le {H b : ℝ} {χ : ℝ → ℝ} {L : ℝ≥0}
    (hH : 0 ≤ H) (hH₁ : H ≤ 1) (hb : 0 ≤ b) (hχ : LipschitzWith L χ)
    (hzero : ∀ t, b ≤ t → χ t = 0) (x z : Space) :
    |carrierP χ H (x - z) - carrierP χ H x| * J (x - z) ≤
      ((L : ℝ) * (2 + b) * Real.sqrt 2) * J z ^ 2 * carrierR H (x - z) := by
  have hcomp : LipschitzWith L (fun t ↦ 1 - χ t) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm, ← Real.dist_eq]
    exact hχ.dist_le_mul x y
  have h := abs_high_carrierP_sub_mul_bracket_le hH hH₁ hb hcomp
    (fun t ht ↦ by rw [hzero t ht, sub_zero]) x z
  simp only [carrierP, sub_sub_sub_cancel_left, abs_sub_comm (χ (H * J x))] at h
  have hz := norm_le_japaneseBracket z
  have hsum : 1 + b + ‖z‖ ≤ (2 + b) * J z := calc
    _ ≤ (1 + b) * J z + J z := add_le_add
      (le_mul_of_one_le_right (by positivity) (one_le_japaneseBracket z)) hz
    _ = _ := by ring
  have hr : 0 ≤ carrierR H (x - z) := mul_nonneg hH (carrierQ_pos_le_bracket H _).1.le
  apply h.trans
  calc
    _ = ((L : ℝ) * Real.sqrt 2 * carrierR H (x - z)) * (‖z‖ * (1 + b + ‖z‖)) := by ring
    _ ≤ ((L : ℝ) * Real.sqrt 2 * carrierR H (x - z)) * (J z * ((2 + b) * J z)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hz hsum (by positivity) (japaneseBracket_pos z).le) (by positivity)
    _ = _ := by ring

private theorem bracket_le_total_shift {ι : Type*} [Fintype ι] (z : ι → Space) (i : ι) :
    J (z i) ≤ 1 + totalShiftSize z := by
  classical
  have hJ : J (z i) ≤ 1 + ‖z i‖ := by
    unfold japaneseBracket
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith only [norm_nonneg (z i)]
  exact hJ.trans (add_le_add_right
    (Finset.single_le_sum (fun j _ ↦ norm_nonneg (z j)) (Finset.mem_univ i)) 1)

private theorem norm_direct_measured_kernel_le {H C : ℝ} {χ : ℝ → ℝ}
    {p q : Space → Space → ℂ} {v : Space → ℂ} {e : Space → ℝ} (r : ℕ)
    (hC : 0 ≤ C) (he : ∀ x, 0 ≤ e x)
    (hp : ∀ z x, ‖p z x‖ ≤ 1) (hq : ∀ z x, ‖q z x‖ ≤ J x ^ (r + 1))
    (hd : ∀ x z, |carrierP χ H (x - z) - carrierP χ H x| * J (x - z) ≤
      C * J z ^ 2 * e (x - z)) (x : Space) (z : Fin 2 → Space) :
    ‖lowCarrierDirectLocalizedKernel H χ p q v x z‖ ≤
      (2 ^ (r + 1) * C * (1 + totalShiftSize z) ^ (r + 1 + 2)) *
        ‖(J (x - ∑ i, z i) ^ r * e (x - ∑ i, z i)) • v (x - ∑ i, z i)‖ := by
  let y := x - z 0
  let s := z 1
  let u := y - s
  let Δ := |carrierP χ H u - carrierP χ H y|
  have hu : u = x - ∑ i, z i := by dsimp only [u, y, s]; rw [Fin.sum_univ_two]; abel
  have hq' := (hq s (y - (1 / 2 : ℝ) • s)).trans
    (pow_le_pow_left₀ (japaneseBracket_pos _).le (japaneseBracket_midpoint_le y s) _)
  have hJ : 0 ≤ J u ^ r := pow_nonneg (japaneseBracket_pos u).le _
  rw [← hu]
  simp only [lowCarrierDirectLocalizedKernel, highCutoffCommutatorKernel,
    carrierP, Complex.ofReal_one, one_mul,
    norm_mul, Complex.norm_real, norm_smul, Real.norm_of_nonneg (mul_nonneg hJ (he u))]
  change ‖p (z 0) _‖ * (‖q s _‖ * Δ * ‖v u‖) ≤ _
  calc
    _ ≤ ((2 * J s) * J u) ^ (r + 1) * Δ * ‖v u‖ := by
      simpa only [one_mul] using mul_le_mul (hp (z 0) _) (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hq' (abs_nonneg _)) (norm_nonneg _))
        (by positivity [japaneseBracket_pos s, japaneseBracket_pos u]) zero_le_one
    _ = ((2 * J s) ^ (r + 1) * J u ^ r * ‖v u‖) * (Δ * J u) := by
      rw [mul_pow, pow_succ (J u)]
      ring
    _ ≤ ((2 * J s) ^ (r + 1) * J u ^ r * ‖v u‖) * (C * J s ^ 2 * e u) :=
      mul_le_mul_of_nonneg_left (hd y s) (by positivity [japaneseBracket_pos s])
    _ = (2 ^ (r + 1) * C * J s ^ (r + 1 + 2)) * ((J u ^ r * e u) * ‖v u‖) := by
      rw [mul_pow, pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (japaneseBracket_pos s).le (bracket_le_total_shift z 1) _)
        (by positivity)) (by positivity [he u])

/-- A directly localized drift or metric commutator with atomic shifts
vanishes in spacetime. For drift take `saturated = true` and `r = 0`,
so only the saturated velocity energy is used. For the metric take
`saturated = false` and `r = 1`, using the ordinary spatial energy. -/
theorem tendsto_lpNorm_lowCarrierDirectLocalized_measure {τ : Measure ℝ} [SFinite τ]
    {μ : Fin 2 → Measure Space} [∀ i, IsFiniteMeasure (μ i)]
    (saturated : Bool) (r : ℕ) {K₀ B : ℝ} {χ : ℝ → ℝ} {L : ℝ≥0}
    {h : ℕ → ℝ} {H : ℕ → ℝ → ℝ}
    {p q : ℕ → ℝ → Space → Space → ℂ} {v : ℕ → ℝ → Space → ℂ}
    (hK : 0 < K₀) (hχ : LipschitzWith L χ)
    (hone : ∀ t, t ≤ K₀ → χ t = 1) (hzero : ∀ t, 2 * K₀ ≤ t → χ t = 0)
    (hh : Tendsto h atTop (𝓝 0)) (hh₀ : ∀ n, 0 ≤ h n)
    (hH : ∀ n, ∀ᵐ a ∂τ, 0 < H n a ∧ H n a ≤ h n ∧ H n a ≤ 1)
    (hM : ∀ i, Integrable (fun z ↦ J z ^ (r + 1 + 2 + 1)) (μ i))
    (hsupp : ∀ n a z x, K₀ / 2 < H n a * J x → p n a z x = 0)
    (hp : ∀ n a z x, ‖p n a z x‖ ≤ 1)
    (hq : ∀ n a z x, ‖q n a z x‖ ≤ J x ^ (r + 1)) :
    let e (n : ℕ) (a : ℝ) (x : Space) := if saturated then carrierR (H n a) x else 1
    let g := fun n (ax : ℝ × Space) ↦ (J ax.2 ^ r * e n ax.1 ax.2) • v n ax.1 ax.2
    let K := fun n (t : (ℝ × Space) × (Fin 2 → Space)) ↦
      lowCarrierDirectLocalizedKernel (H n t.1.1) χ
        (p n t.1.1) (q n t.1.1) (v n t.1.1) t.1.2 t.2
    let E := fun n ax ↦ ∫ z, K n (ax, z) ∂(Measure.pi μ)
    (∀ n, Measurable (K n)) → (∀ n, Measurable (g n)) →
    (∀ n, MemLp (g n) 2 (τ.prod dx)) → (∀ n, lpNorm (g n) 2 (τ.prod dx) ≤ B) →
    (∀ n, Measurable (E n)) ∧
    (∀ n, E n =ᵐ[τ.prod dx] fun ax ↦ weylShiftIntegral (μ 0) (p n ax.1)
      (lowCarrierCommutator (μ 1) (H n ax.1) χ (q n ax.1) (v n ax.1)) ax.2) ∧
    (∀ n, MemLp (E n) 2 (τ.prod dx)) ∧
      Tendsto (fun n ↦ lpNorm (E n) 2 (τ.prod dx)) atTop (𝓝 0) := by
  intro e g K E hKm hgm hg₂ hgB
  let C : ℝ := (L : ℝ) * (2 + 2 * K₀) * Real.sqrt 2
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  obtain ⟨hi, hE, hlim⟩ := tendsto_lpNorm_lowCarrier_measure_product_tail
    (c := K₀ / 4) (d := r + 1 + 2) (C := 2 ^ (r + 1) * C)
    (K := K) (g := g) (μ := μ) (by positivity) (by positivity) hh hh₀
    (fun n ↦ (hH n).mono fun _ ha ↦ ⟨ha.1, ha.2.1⟩) hKm hgm hg₂ hgB hM
    (by
      intro n
      filter_upwards [hH n] with a ha x z hz
      by_cases hp' : K₀ / 2 < H n a * J (x - (1 / 2 : ℝ) • z 0)
      · simp only [K, lowCarrierDirectLocalizedKernel, hsupp n a _ _ hp', zero_mul]
      · have hz' := low_carrier_intermediate_cutoff_separation
          (q := q n a) (v := v n a) ha.1 hone x (z 0) (z 1) (le_of_not_gt hp')
          (by simpa only [totalShiftSize, Fin.sum_univ_two] using hz)
        simp only [K, lowCarrierDirectLocalizedKernel, hz', mul_zero])
    (by
      intro n
      filter_upwards [hH n] with a ha x z
      have he : ∀ y, 0 ≤ e n a y := by
        intro y
        by_cases hs : saturated = true
        · simpa only [e, hs, ite_true, carrierR] using
            mul_nonneg ha.1.le (carrierQ_pos_le_bracket (H n a) y).1.le
        · simp only [e, hs, Bool.false_eq_true, ite_false, zero_le_one]
      exact norm_direct_measured_kernel_le r hC he (hp n a) (hq n a)
        (fun y s ↦ by
          by_cases hs : saturated = true
          · simpa only [e, hs, ite_true, C] using
              lowCarrier_inc_sat_le ha.1.le ha.2.2 (show 0 ≤ 2 * K₀ by positivity) hχ hzero y s
          · simpa only [e, hs, Bool.false_eq_true, ite_false, mul_one, C] using
              (low_carrier_increment_weighted_le ha.1.le ha.2.2
                (show 0 ≤ 2 * K₀ by positivity) hχ hzero y s).1)
        x z)
  refine ⟨fun n ↦ (hKm n).stronglyMeasurable.integral_prod_right'.measurable, ?_, hE, hlim⟩
  intro n
  filter_upwards [hi n] with ax hax
  exact integral_lowCarrierDirectLocalizedKernel_measure_eq (μ := μ)
    (H n ax.1) χ (p n ax.1) (q n ax.1) (v n ax.1) ax.2 hax


/-- On the exact transition the time multiplier is controlled by the
saturated velocity weight. The corresponding bound with one bracket
uses the saturated displacement weight. -/
theorem exists_lowCarrier_time_saturated_bounds {χ : ℝ → ℝ} {K₀ : ℝ}
    (hK : 0 < K₀) (hχ : ContDiff ℝ 2 χ)
    (hone : ∀ t, t ≤ K₀ → χ t = 1) (hzero : ∀ t, 2 * K₀ ≤ t → χ t = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (h δ a : ℝ), 0 ≤ h → ∀ x : Space,
      let H := carrierScale h δ a
      let m := deriv (fun t ↦ carrierP χ (carrierScale h δ t) x) a
      |m| ≤ ((C / min 1 K₀) * Real.sqrt 2) * |δ| * carrierR H x ∧
      J x * |m| ≤ (C * Real.sqrt (1 + (2 * K₀) ^ 2)) * |δ| * carrierQ H x ∧
      (H * J x < K₀ → m = 0) := by
  obtain ⟨C, hC, hbound⟩ := exists_low_carrier_time_multiplier_bound hχ hone hzero
  refine ⟨C, hC, fun h δ a hh x ↦ ?_⟩
  intro H m
  obtain ⟨hm, hq, hz⟩ := hbound h δ a hh x
  have hH : 0 ≤ H := mul_nonneg hh (Real.exp_pos _).le
  have hmin : 0 < min 1 K₀ := lt_min zero_lt_one hK
  refine ⟨?_, hq, hz⟩
  by_cases hx : H * J x < K₀
  · rw [show m = 0 from hz hx, abs_zero]
    exact mul_nonneg (by positivity) (show 0 ≤ carrierR H x by
      rw [carrierR]
      exact mul_nonneg hH (carrierQ_pos_le_bracket H x).1.le)
  have hr := (min_le_min_left 1 (le_of_not_gt hx)).trans (carrierR_compare hH x).1
  calc
    _ ≤ C * |δ| := hm
    _ = (C / min 1 K₀ * |δ|) * min 1 K₀ := by
      rw [mul_right_comm, div_mul_cancel₀ C hmin.ne']
    _ ≤ (C / min 1 K₀ * |δ|) * (Real.sqrt 2 * carrierR H x) :=
      mul_le_mul_of_nonneg_left hr (by positivity)
    _ = _ := by ring

/-- Two independent shifts for localization of a time multiplier, with an
optional outer dispersion represented by its shift amplitude. -/
@[expose] noncomputable def lowCarrierTimeLocalizedKernel
    (p l : Space → Space → ℂ) (m v : Space → ℂ) (x : Space) (z : Fin 2 → Space) : ℂ :=
  p (z 0) (x - (1 / 2 : ℝ) • z 0) * l (z 1) (x - z 0 - (1 / 2 : ℝ) • z 1) *
    (m (x - z 0 - z 1) * v (x - z 0 - z 1))

/-- The time-multiplier kernel equals the ordered composition for general
finite shift measures. -/
theorem integral_lowCarrierTimeLocalizedKernel_measure_eq
    {μ : Fin 2 → Measure Space} [∀ i, IsFiniteMeasure (μ i)]
    (p l : Space → Space → ℂ) (m v : Space → ℂ) (x : Space)
    (hi : Integrable (lowCarrierTimeLocalizedKernel p l m v x) (Measure.pi μ)) :
    (∫ z, lowCarrierTimeLocalizedKernel p l m v x z ∂(Measure.pi μ)) =
      weylShiftIntegral (μ 0) p (weylShiftIntegral (μ 1) l (fun y ↦ m y * v y)) x := by
  rw [integral_measured_fin_two _ hi]
  simp only [lowCarrierTimeLocalizedKernel, Matrix.cons_val_zero, Matrix.cons_val_one,
    weylShiftIntegral, mul_assoc, integral_const_mul]

private theorem lowCarrierTimeLocalizedKernel_eq_zero {H K₀ : ℝ}
    {p l : Space → Space → ℂ} {m v : Space → ℂ}
    (hH : 0 < H)
    (hp : ∀ z x, K₀ / 2 < H * J x → p z x = 0)
    (hm : ∀ x, H * J x < K₀ → m x = 0)
    (x : Space) (z : Fin 2 → Space) (hz : totalShiftSize z < (K₀ / 4) / H) :
    lowCarrierTimeLocalizedKernel p l m v x z = 0 := by
  by_cases hx : K₀ / 2 < H * J (x - (1 / 2 : ℝ) • z 0)
  · simp only [lowCarrierTimeLocalizedKernel, hp _ _ hx, zero_mul]
  let y := x - z 0 - z 1
  let s := (1 / 2 : ℝ) • z 0 + z 1
  have he : y + s = x - (1 / 2 : ℝ) • z 0 := by dsimp only [y, s]; module
  have hd := (abs_le.mp (abs_japaneseBracket_add_sub_le y s)).1
  rw [he] at hd
  have hs : ‖s‖ ≤ totalShiftSize z := by
    apply (norm_add_le _ _).trans
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      totalShiftSize, Fin.sum_univ_two]
    exact add_le_add_left (mul_le_of_le_one_left (norm_nonneg (z 0)) (by norm_num : (1 / 2 : ℝ) ≤ 1)) _
  have hgap := mul_le_mul_of_nonneg_left ((neg_le_neg hs).trans hd) hH.le
  have ht := (lt_div_iff₀ hH).mp hz
  have hK : 0 < K₀ := by
    linarith only [ht, mul_nonneg (totalShiftSize_nonneg z) hH.le]
  have hy : H * J y < K₀ := by nlinarith only [hgap, ht, le_of_not_gt hx, hK]
  simp only [lowCarrierTimeLocalizedKernel, show m y = 0 from hm y hy, y, zero_mul, mul_zero]

private theorem norm_lowCarrierTimeLocalizedKernel_le {C : ℝ}
    {p l : Space → Space → ℂ} {m v : Space → ℂ} {w : Space → ℝ} (r : ℕ)
    (hC : 0 ≤ C) (hw : ∀ x, 0 ≤ w x)
    (hp : ∀ z x, ‖p z x‖ ≤ 1) (hl : ∀ z x, ‖l z x‖ ≤ J x ^ r)
    (hm : ∀ x, J x ^ r * ‖m x‖ ≤ C * w x)
    (x : Space) (z : Fin 2 → Space) :
    ‖lowCarrierTimeLocalizedKernel p l m v x z‖ ≤
      (2 ^ r * C * (1 + totalShiftSize z) ^ r) *
        ‖w (x - ∑ i, z i) • v (x - ∑ i, z i)‖ := by
  let y := x - z 0 - z 1
  have hy : y = x - ∑ i, z i := by dsimp only [y]; rw [Fin.sum_univ_two]; abel
  have hl' := (hl (z 1) (x - z 0 - (1 / 2 : ℝ) • z 1)).trans
    (pow_le_pow_left₀ (japaneseBracket_pos _).le (japaneseBracket_midpoint_le (x - z 0) (z 1)) r)
  rw [← hy]
  simp only [lowCarrierTimeLocalizedKernel, norm_mul, norm_smul, Real.norm_of_nonneg (hw y)]
  change ‖p (z 0) _‖ * ‖l (z 1) _‖ * (‖m y‖ * ‖v y‖) ≤ _
  calc
    _ ≤ ((2 * J (z 1)) * J y) ^ r * (‖m y‖ * ‖v y‖) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        (mul_le_mul (hp (z 0) _) hl' (norm_nonneg _) zero_le_one)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = (2 ^ r * J (z 1) ^ r) * (J y ^ r * ‖m y‖) * ‖v y‖ := by rw [mul_pow, mul_pow]; ring
    _ ≤ (2 ^ r * J (z 1) ^ r) * (C * w y) * ‖v y‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hm y)
        (by positivity [japaneseBracket_pos (z 1)])) (norm_nonneg _)
    _ = (2 ^ r * C * J (z 1) ^ r) * (w y * ‖v y‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (japaneseBracket_pos _).le (bracket_le_total_shift z 1) r)
      (by positivity)) (mul_nonneg (hw y) (norm_nonneg _))

/-- The localized transition time multiplier vanishes in spacetime.
Use order zero with an identity atom and saturated velocity, or order
one with the dispersion and saturated displacement. -/
theorem tendsto_lpNorm_lowCarrierTimeLocalized_measure {τ : Measure ℝ} [SFinite τ]
    {μ : Fin 2 → Measure Space} [∀ i, IsFiniteMeasure (μ i)] (r : ℕ)
    {K₀ B C : ℝ} {h : ℕ → ℝ} {H : ℕ → ℝ → ℝ}
    {p l : ℕ → ℝ → Space → Space → ℂ} {m v : ℕ → ℝ → Space → ℂ}
    {w : ℕ → ℝ → Space → ℝ}
    (hK : 0 < K₀) (hC : 0 ≤ C)
    (hh : Tendsto h atTop (𝓝 0)) (hh₀ : ∀ n, 0 ≤ h n)
    (hH : ∀ n, ∀ᵐ a ∂τ, 0 < H n a ∧ H n a ≤ h n)
    (hM : ∀ i, Integrable (fun z ↦ J z ^ (r + 1)) (μ i))
    (hsupp : ∀ n a z x, K₀ / 2 < H n a * J x → p n a z x = 0)
    (hms : ∀ n a x, H n a * J x < K₀ → m n a x = 0)
    (hp : ∀ n a z x, ‖p n a z x‖ ≤ 1)
    (hl : ∀ n a z x, ‖l n a z x‖ ≤ J x ^ r)
    (hw : ∀ n, ∀ᵐ a ∂τ, ∀ x, 0 ≤ w n a x)
    (hm : ∀ n, ∀ᵐ a ∂τ, ∀ x, J x ^ r * ‖m n a x‖ ≤ C * w n a x) :
    let g := fun n (ax : ℝ × Space) ↦ w n ax.1 ax.2 • v n ax.1 ax.2
    let K := fun n (t : (ℝ × Space) × (Fin 2 → Space)) ↦
      lowCarrierTimeLocalizedKernel (p n t.1.1) (l n t.1.1) (m n t.1.1) (v n t.1.1) t.1.2 t.2
    let E := fun n ax ↦ ∫ z, K n (ax, z) ∂(Measure.pi μ)
    (∀ n, Measurable (K n)) → (∀ n, Measurable (g n)) →
    (∀ n, MemLp (g n) 2 (τ.prod dx)) → (∀ n, lpNorm (g n) 2 (τ.prod dx) ≤ B) →
    (∀ n, Measurable (E n)) ∧
    (∀ n, E n =ᵐ[τ.prod dx] fun ax ↦ weylShiftIntegral (μ 0) (p n ax.1)
      (weylShiftIntegral (μ 1) (l n ax.1) (fun y ↦ m n ax.1 y * v n ax.1 y)) ax.2) ∧
    (∀ n, MemLp (E n) 2 (τ.prod dx)) ∧
      Tendsto (fun n ↦ lpNorm (E n) 2 (τ.prod dx)) atTop (𝓝 0) := by
  intro g K E hKm hgm hg₂ hgB
  have hs n : ∀ᵐ a ∂τ, ∀ x z, totalShiftSize z < (K₀ / 4) / H n a → K n ((a, x), z) = 0 := by
    filter_upwards [hH n] with a ha x z hz
    exact lowCarrierTimeLocalizedKernel_eq_zero ha.1 (hsupp n a) (hms n a) x z hz
  have hd n : ∀ᵐ a ∂τ, ∀ x z, ‖K n ((a, x), z)‖ ≤
      (2 ^ r * C * (1 + totalShiftSize z) ^ r) * ‖g n (a, x - ∑ i, z i)‖ := by
    filter_upwards [hw n, hm n] with a hwa hma x z
    exact norm_lowCarrierTimeLocalizedKernel_le r hC hwa (hp n a) (hl n a) hma x z
  obtain ⟨hi, hE, hlim⟩ := tendsto_lpNorm_lowCarrier_measure_product_tail
    (C := 2 ^ r * C) (by positivity) (by positivity) hh hh₀ hH hKm hgm hg₂ hgB hM hs hd
  refine ⟨fun n ↦ (hKm n).stronglyMeasurable.integral_prod_right'.measurable, ?_, hE, hlim⟩
  intro n
  filter_upwards [hi n] with ax hax
  exact integral_lowCarrierTimeLocalizedKernel_measure_eq (μ := μ)
    (p n ax.1) (l n ax.1) (m n ax.1) (v n ax.1) ax.2 hax

/-- An integrable density envelope makes the reference shift measure finite. -/
theorem isFiniteMeasure_lowCarrierAtomicMeasure {ρ : Space → ℝ≥0} (hρ : Measurable ρ)
    (hi : Integrable (fun z ↦ (ρ z : ℝ)) dx) :
    IsFiniteMeasure (lowCarrierAtomicMeasure ρ) := by
  have hm := (lowCarrierAtomicMeasure_moment hρ (d := 0)
    (by simpa only [pow_zero, one_mul] using hi)).1
  exact (integrable_const_iff_isFiniteMeasure one_ne_zero).mp (by simpa only [pow_zero] using hm)

/-- Joint measurability of an amplitude assembled from a multiplier and a
density-normalized spatial perturbation. -/
theorem measurable_lowCarrierAtomicAmplitude {ρ : Space → ℝ≥0}
    {a : ℝ × Space → ℂ} {q : ℝ × (Space × Space) → ℂ}
    (hρ : Measurable ρ) (ha : Measurable a) (hq : Measurable q) :
    Measurable (fun b : ℝ × (Space × Space) ↦
      lowCarrierAtomicAmplitude ρ (fun x ↦ a (b.1, x)) (fun z x ↦ q (b.1, (z, x)))
        b.2.1 b.2.2) := by
  have hz : Measurable (fun b : ℝ × (Space × Space) ↦ b.2.1) :=
    measurable_fst.comp measurable_snd
  have hx : Measurable (fun b : ℝ × (Space × Space) ↦ (b.1, b.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  exact Measurable.ite (measurableSet_eq_fun hz measurable_const) (ha.comp hx)
    ((hρ.coe_nnreal_real.comp hz).inv.smul hq)

/-- The constant Weyl multiplier and the ordinary low cutoff commute
pointwise, so the zero shift contributes exactly zero to the commutator. -/
theorem lowCarrierCommutator_dirac_zero
    (H : ℝ) (χ : ℝ → ℝ) (q : Space → Space → ℂ) (v : Space → ℂ) (x : Space) :
    lowCarrierCommutator (Measure.dirac 0) H χ q v x = 0 := by
  simp only [lowCarrierCommutator, integral_dirac, highCutoffCommutatorKernel, sub_zero, smul_zero,
    sub_self, Complex.ofReal_zero, mul_zero, zero_mul]

/-- The mixed representation of the localized multiplier is exact in
spacetime. The joint integrability criterion is satisfied by the
separated product estimate when the remaining factors are present. -/
theorem ae_weylShiftIntegral_lowCarrierAtomic_eq {τ : Measure ℝ}
    {ρ : Space → ℝ≥0} (hρ : Measurable ρ)
    (a : ℝ → Space → ℂ) (q : ℝ → Space → Space → ℂ) (v : ℝ → Space → ℂ)
    (hq : ∀ t z ξ, ρ z = 0 → q t z ξ = 0)
    (hi : ∀ᵐ ax ∂(τ.prod dx), Integrable (fun z ↦ lowCarrierAtomicAmplitude ρ
      (a ax.1) (q ax.1) z (ax.2 - (1 / 2 : ℝ) • z) * v ax.1 (ax.2 - z))
      (lowCarrierAtomicMeasure ρ)) :
    (fun ax ↦ weylShiftIntegral (lowCarrierAtomicMeasure ρ)
      (lowCarrierAtomicAmplitude ρ (a ax.1) (q ax.1)) (v ax.1) ax.2)
      =ᵐ[τ.prod dx] fun ax ↦ a ax.1 ax.2 * v ax.1 ax.2 +
        weylShiftIntegral dx (q ax.1) (v ax.1) ax.2 := by
  filter_upwards [hi] with ax hx using
    weylShiftIntegral_lowCarrierAtomic_eq hρ (a ax.1) (q ax.1) (v ax.1) (hq ax.1) ax.2 hx


/-- In the localized spatial error, the exterior constant part of the
dispersion acts by multiplication, while its compact perturbation acts
by a volume shift integral. Joint absolute integrability suffices
for the split under the localizer. -/
theorem integral_lowCarrierLocalizedKernel_atomic_dispersion_eq
    {σ ω : Measure Space} [IsFiniteMeasure σ] [IsFiniteMeasure ω]
    {ρ : Space → ℝ≥0} [IsFiniteMeasure (lowCarrierAtomicMeasure ρ)]
    (hρ : Measurable ρ) (H α : ℝ) (χ : ℝ → ℝ)
    (p : Space → Space → ℂ) (a : Space → ℂ) (l q : Space → Space → ℂ)
    (v : Space → ℂ) (x : Space) (hl : ∀ z ξ, ρ z = 0 → l z ξ = 0)
    (hi : Integrable (lowCarrierLocalizedKernel H α χ p (lowCarrierAtomicAmplitude ρ a l) q v x)
      (Measure.pi ![σ, lowCarrierAtomicMeasure ρ, ω])) :
    let u := fun y ↦ α • lowCarrierCommutator ω H χ q v y
    (∫ z, lowCarrierLocalizedKernel H α χ p (lowCarrierAtomicAmplitude ρ a l) q v x z
      ∂(Measure.pi ![σ, lowCarrierAtomicMeasure ρ, ω])) =
      weylShiftIntegral σ p (fun y ↦ a y * u y + weylShiftIntegral dx l u y) x := by
  intro u
  let F := lowCarrierLocalizedKernel H α χ p (lowCarrierAtomicAmplitude ρ a l) q v x
  let μ : Fin 3 → Measure Space := ![σ, lowCarrierAtomicMeasure ρ, ω]
  let ν : Fin 2 → Measure Space := ![lowCarrierAtomicMeasure ρ, ω]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ Space) 0
  let hμ : ∀ i, IsFiniteMeasure (μ i) := by
    intro i
    fin_cases i <;> dsimp [μ] <;> infer_instance
  let hνfin : ∀ i, IsFiniteMeasure (ν i) := by
    intro i
    fin_cases i <;> dsimp [ν] <;> infer_instance
  have he : MeasurePreserving e (Measure.pi μ) (σ.prod (Measure.pi ν)) := by
    have hν : (fun i : Fin 2 ↦ μ ((0 : Fin 3).succAbove i)) = ν := by
      funext i
      fin_cases i <;> rfl
    simpa only [hν, show μ 0 = σ from rfl] using measurePreserving_piFinSuccAbove μ 0
  have hf := (he.symm.integrable_comp_emb e.symm.measurableEmbedding).2 hi
  rw [integral_lowCarrierLocalizedKernel_measure_eq (μ := μ) H α χ p
    (lowCarrierAtomicAmplitude ρ a l) q v x hi]
  change weylShiftIntegral σ p
    (weylShiftIntegral (lowCarrierAtomicMeasure ρ) (lowCarrierAtomicAmplitude ρ a l) u) x = _
  unfold weylShiftIntegral
  apply integral_congr_ae
  filter_upwards [hf.prod_right_ae] with z hz
  let b := p z (x - (1 / 2 : ℝ) • z)
  by_cases hb : b = 0
  · change b * _ = b * _
    rw [hb, zero_mul, zero_mul]
  have hinner : Integrable (fun s : Fin 2 → Space ↦
      lowCarrierAtomicAmplitude ρ a l (s 0) (x - z - (1 / 2 : ℝ) • s 0) *
        (α • highCutoffCommutatorKernel H χ (fun _ ↦ 1) q v (x - z - s 0) (s 1)))
      (Measure.pi ν) := by
    apply (integrable_const_mul_iff (isUnit_iff_ne_zero.mpr hb) _).1
    exact hz.congr (.of_forall fun s ↦ by
      change F (e.symm (z, s)) = _
      have hz₀ : e.symm (z, s) 0 = z := rfl
      have hz₁ : e.symm (z, s) 1 = s 0 := rfl
      have hz₂ : e.symm (z, s) 2 = s 1 := rfl
      simp only [F, lowCarrierLocalizedKernel, hz₀, hz₁, hz₂, b, mul_assoc])
  let d := MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ Space)
  have hd : MeasurePreserving d (Measure.pi ν) ((lowCarrierAtomicMeasure ρ).prod ω) :=
    measurePreserving_piFinTwo ν
  have hcol := ((hd.symm.integrable_comp_emb d.symm.measurableEmbedding).2 hinner).integral_prod_left
  have hint : Integrable (fun s ↦ lowCarrierAtomicAmplitude ρ a l s
      (x - z - (1 / 2 : ℝ) • s) * u (x - z - s)) (lowCarrierAtomicMeasure ρ) := by
    simpa only [Function.comp_apply, show ∀ b : Space × Space, d.symm b 0 = b.1 from fun _ ↦ rfl,
      show ∀ b : Space × Space, d.symm b 1 = b.2 from fun _ ↦ rfl,
      u, lowCarrierCommutator, integral_const_mul, integral_smul] using hcol
  change b * weylShiftIntegral (lowCarrierAtomicMeasure ρ) (lowCarrierAtomicAmplitude ρ a l)
    u (x - z) = b * (a (x - z) * u (x - z) + weylShiftIntegral dx l u (x - z))
  rw [weylShiftIntegral_lowCarrierAtomic_eq hρ a l u hl (x - z) hint]


/-- Spacetime identification of the localized dispersion term with the
sum of the physical multiplier and the perturbation. The integrability
input is the joint shift integrability from the spacetime tail estimate. -/
theorem ae_lowCarrierLocalizedKernel_atomic_dispersion_eq
    {τ : Measure ℝ} {σ ω : Measure Space} [IsFiniteMeasure σ] [IsFiniteMeasure ω]
    {ρ : Space → ℝ≥0} [IsFiniteMeasure (lowCarrierAtomicMeasure ρ)]
    (hρ : Measurable ρ) (H α : ℝ → ℝ) (χ : ℝ → ℝ)
    (p : ℝ → Space → Space → ℂ) (a : ℝ → Space → ℂ)
    (l q : ℝ → Space → Space → ℂ) (v : ℝ → Space → ℂ)
    (hl : ∀ t z ξ, ρ z = 0 → l t z ξ = 0) :
    let μ := ![σ, lowCarrierAtomicMeasure ρ, ω]
    let K := fun ax : ℝ × Space ↦ lowCarrierLocalizedKernel (H ax.1) (α ax.1) χ
      (p ax.1) (lowCarrierAtomicAmplitude ρ (a ax.1) (l ax.1)) (q ax.1) (v ax.1) ax.2
    let u := fun t y ↦ α t • lowCarrierCommutator ω (H t) χ (q t) (v t) y
    (∀ᵐ ax ∂(τ.prod dx), Integrable (K ax) (Measure.pi μ)) →
    (fun ax ↦ ∫ z, K ax z ∂(Measure.pi μ)) =ᵐ[τ.prod dx]
      fun ax ↦ weylShiftIntegral σ (p ax.1)
        (fun y ↦ a ax.1 y * u ax.1 y + weylShiftIntegral dx (l ax.1) (u ax.1) y) ax.2 := by
  intro μ K u hi
  filter_upwards [hi] with ax hx
  exact integral_lowCarrierLocalizedKernel_atomic_dispersion_eq hρ
    (H ax.1) (α ax.1) χ (p ax.1) (a ax.1) (l ax.1) (q ax.1) (v ax.1) ax.2 (hl ax.1) hx

end NLW
