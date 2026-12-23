module

public import NLW.Acoustic.VanishCloseLowActualVelocity

import all NLW.Scalar.AdjointGraphConvergence
import NLW.Oscillator.Existence
import all NLW.Scalar.AdjointEnergy
import all NLW.Scalar.AdjointPair
import all NLW.Scalar.CarrierCutoff
import all NLW.Scalar.PhysicalCarrierClosure
import all NLW.Scalar.AdjointLowSpacetime
import all NLW.Scalar.AdjointLowRealization
import all NLW.Scalar.CarrierResidualClosure
import all NLW.Acoustic.GraphAdjointExtension
import all NLW.Scalar.LowSignedFrequencyEscape
import all NLW.Acoustic.GraphCarrierUniformFamily

/-! # The amplitudes of the failure sequence

Lemma 8.2 and Corollary 8.4. The graph, the metric and the drift change with the scale. The carrier
estimate is uniform in families with bounded jets, so the first amplitude has one bounded derivative
on the band and the second amplitude is bounded, given bounds on the bracket norm, the saturated
transport and the residual. If the displacement also tends to zero, then the first amplitude tends
to zero and the second one leaves bounded frequencies.

* `lowActual_carrier_escape`: the statement for a sequence of drifts, metrics and potentials.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology FourierTransform

namespace NLW

noncomputable section

local notation "CT" => ScalarCoordinates 3
local notation "FT" => ℝ × Space
local notation "N" => fun f : FT → ℂ ↦ lpNorm f 2 volume

/-- The two amplitudes of a sequence of displacements with varying drifts, metrics and potentials.
The hypotheses are the uniform jets of the coefficients, the bounded bracket norm, the bounded
saturated transport, the bounded residual, and the convergence of the displacement to zero. -/
theorem lowActual_carrier_escape
    {p : ℕ} {P g : ℝ → ℝ} (hp : 1 < p) (ho : Odd p)
    (hP : ∀ a, HasDerivAt P (g a) a) (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a)
    (h₀ : P 0 ≠ 0) {T : ℝ} (hT : 0 < T) (hperiod : Periodic g T)
    {b₀ : ℕ → Fin 3 → ℝ → ℝ} {d : ℕ → Fin 3 → CT → ℝ} {S : Set Space} {J : ℝ}
    (hS : IsCompact S) (hJ : 0 ≤ J)
    (hb₀ : ∀ n i, ContDiff ℝ ∞ (b₀ n i)) (hd : ∀ n i, ContDiff ℝ ∞ (d n i))
    (hds : ∀ n i a, tsupport (d n i ∘ scalarSliceMap a) ⊆ S)
    (hbc : ∀ n i a, |b₀ n i a| ≤ J)
    (hdj : ∀ n i a j, j ≤ 8 → ∀ y, ‖iteratedFDeriv ℝ j (d n i ∘ scalarSliceMap a) y‖ ≤ J)
    {χ : ℝ → ℝ} {K δ c L M B : ℝ}
    (hK : 1 ≤ K) (hχ : ContDiff ℝ 2 χ) (hχb : ∀ a, χ a ∈ Icc (0 : ℝ) 1)
    (hone : ∀ a, a ≤ K → χ a = 1) (hzero : ∀ a, 2 * K ≤ a → χ a = 0)
    (hL : 0 ≤ L) (hlog : ∀ a, |deriv χ a * a| ≤ L) (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    {h : ℕ → ℝ} {θ : ℕ → ℝ → ℝ} {m : ℕ → Fin 3 → Fin 3 → CT → ℝ}
    {W₀ : ℕ → CT → ℝ} {w : ℕ → CT → ℂ}
    (hh : ∀ n, 0 < h n) (hh₁ : ∀ n, h n ≤ 1) (hh₀ : Tendsto h atTop (𝓝 0))
    (hθ : ∀ n a, HasDerivAt (θ n) (carrierScale (h n) δ a)⁻¹ a)
    (hm : ∀ n i j, ContDiff ℝ ∞ (m n i j)) (hmM : ∀ n i j x, |m n i j x| ≤ M)
    (hW₀ : ∀ n, ContDiff ℝ ∞ (W₀ n)) (hW₀M : ∀ n x, |W₀ n x| ≤ M)
    (hw : ∀ n, ContDiff ℝ ∞ (w n)) (hwc : ∀ n, HasCompactSupport (w n))
    (hwf : ∀ n (x : CT), x.1 < 0 → w n x = 0)
    (hw₀ : Tendsto (fun n ↦ scalarL2Norm (w n)) atTop (𝓝 0)) :
    let H := fun n ↦ carrierScale (h n) δ
    let b : ℕ → Fin 3 → CT → ℝ := fun n i x ↦ b₀ n i x.1 + d n i x
    let f := fun n ↦ scalarShiftedOperator (b n) (m n)
      (fun x ↦ (H n x.1)⁻¹ ^ 2 * ((p : ℝ) * P (θ n x.1) ^ (p - 1)) + W₀ n x) c (w n)
    let u := fun n x ↦ (physicalCarrierAmplitudes p P g (H n) (θ n) (b n) c δ (w n) x).1
    let v := fun n x ↦ (physicalCarrierAmplitudes p P g (H n) (θ n) (b n) c δ (w n) x).2
    let W := fun n (z : FT) ↦ scalarBracketFrequency z.2 • scalarSpatialFourier (w n) z
    let Z := fun n (z : FT) ↦ carrierQ (H n z.1) (adjointAngularFrequency z.2) •
      scalarSpatialFourier (fun x ↦ H n x.1 • scalarTransport (b n) (w n) x) z
    let Us := fun n (x : FT) ↦ scalarBracketFrequency x.2 • adjointLowFourier χ (H n) (u n) x
    (∀ n, MemLp (Z n) 2 volume) → (∀ n, N (W n) ≤ B) →
    (∀ n, N (Z n) ≤ B) → (∀ n, scalarL2Norm (f n) ≤ B) →
    (∃ C : ℝ, 0 ≤ C ∧ ∀ n, MemLp (Us n) 2 volume ∧ N (Us n) ≤ C ∧ scalarL2Norm (v n) ≤ C) ∧
      Tendsto (fun n ↦ scalarL2Norm (u n)) atTop (𝓝 0) ∧
      free_of_bounded_frequencies volume (fun n ↦ scalarSpatialFourier (v n)) := by
  intro H b f u v W Z Us hZ hWB hZB hfB
  obtain ⟨C, hC, hclose⟩ := uniform_physical_carrier_closure (c := c)
    hp ho hP hg h₀ hS hJ hK hχ hχb hone hzero hL hlog hM hδ
  have hc n := hclose (hb₀ n) (hd n) (hds n) (hbc n) (hdj n) (hh n) (hh₁ n) hB (hθ n) (hm n) (hmM n) (hW₀ n) (hW₀M n)
    (hw n) (hwc n) (hwf n) (hZ n) (hWB n) (hZB n) (hfB n)
  have hH (n : ℕ) : ContDiff ℝ ∞ (H n) := by unfold H carrierScale; fun_prop
  have hHp (n : ℕ) (a : ℝ) : 0 < H n a := mul_pos (hh n) (Real.exp_pos _)
  have hθc (n : ℕ) : ContDiff ℝ ∞ (θ n) := by
    apply contDiff_infty_iff_deriv.mpr
    refine ⟨fun a ↦ (hθ n a).differentiableAt, ?_⟩
    rw [show deriv (θ n) = fun a ↦ (H n a)⁻¹ from funext fun a ↦ (hθ n a).deriv]
    exact (hH n).inv (fun a ↦ (hHp n a).ne')
  obtain ⟨hPc, hgc⟩ := oscillator_contDiff hP hg
  have hb (n : ℕ) (i : Fin 3) : ContDiff ℝ ∞ (b n i) := ((hb₀ n i).comp contDiff_fst).add (hd n i)
  have hs (n : ℕ) := physical_carrier_amplitudes_smooth_support (c := c) (δ := δ)
    hP hg (hH n) (fun a ↦ (hHp n a).ne') (hθc n) (hb n) (hw n)
  have hu : ∀ n, ContDiff ℝ ∞ (u n) := fun n ↦ (hs n).1.1
  have hv : ∀ n, ContDiff ℝ ∞ (v n) := fun n ↦ (hs n).2.1
  have huc : ∀ n, HasCompactSupport (u n) := fun n ↦ (hc n).1
  have hvc : ∀ n, HasCompactSupport (v n) := fun n ↦ (hc n).2.1
  have huf (n : ℕ) (x : CT) (hx : x.1 < 0) : u n x = 0 :=
    image_eq_zero_of_notMem_tsupport fun ht ↦
      (not_le_of_gt hx) (forward_tsupport (hwf n) ((hs n).1.2 ht))
  have hmean : 0 < carrierSquareMean g T :=
    carrierSquareMean_pos hgc.continuous hperiod hT (by
      by_contra! he
      have hz := (hg 0).deriv
      rw [show g = fun _ ↦ 0 from funext he, deriv_const] at hz
      exact (pow_ne_zero _ h₀) (neg_eq_zero.mp hz.symm))
  have hχa (a : ℝ) : |χ a| ≤ 1 := by rw [abs_of_nonneg (hχb a).1]; exact (hχb a).2
  have hbound (n : ℕ) :
      N (fun x : FT ↦ carrierQ (H n x.1) (adjointAngularFrequency x.2) • scalarSpatialFourier (u n) x) +
      scalarL2Norm (v n) +
      N (fun x : FT ↦ scalarBracketFrequency x.2 • adjointLowFourier χ (H n) (u n) x) +
      N (adjointLowFourierTime χ (h n) δ (u n)) ≤ C * B := (hc n).2.2.2.2.2.2.1
  have hsp (n : ℕ) := (hc n).2.2.2.1
  have hQ (n : ℕ) := (hc n).2.2.1
  have hD (n : ℕ) := (hc n).2.2.2.2.1
  have hE (n : ℕ) := (hc n).2.2.2.2.2.1
  have hEn (n : ℕ) := (hc n).2.2.2.2.2.2.2
  have hDpos (n : ℕ) : 0 ≤ N (adjointLowFourierTime χ (h n) δ (u n)) := lpNorm_nonneg
  have hQpos (n : ℕ) : 0 ≤ N (fun x : FT ↦ carrierQ (H n x.1)
      (adjointAngularFrequency x.2) • scalarSpatialFourier (u n) x) := lpNorm_nonneg
  have hSpPos (n : ℕ) : 0 ≤ N (fun x : FT ↦ scalarBracketFrequency x.2 •
      adjointLowFourier χ (H n) (u n) x) := lpNorm_nonneg
  have hSpB (n : ℕ) : N (fun x : FT ↦ scalarBracketFrequency x.2 •
      adjointLowFourier χ (H n) (u n) x) ≤ C * B := by
    linarith only [hbound n, scalarL2Norm_nonneg (v n), hDpos n, hQpos n]
  have hlowB (n : ℕ) : N (adjointLowFourier χ (H n) (u n)) ≤ C * B := by
    have hle := lpNorm_mono_real (f := adjointLowFourier χ (H n) (u n)) (hsp n).norm
      (fun x ↦ by
        rw [norm_smul, Real.norm_of_nonneg (frequency_bracket_pos x).le]
        exact le_mul_of_one_le_left (norm_nonneg _) (one_le_bracket x))
    rw [lpNorm_norm (hsp n).aestronglyMeasurable] at hle
    exact hle.trans (hSpB n)
  have hdisp := tendsto_carrier_displacement_zero_of_compact_bounds hgc.continuous hperiod hT.ne'
    hmean hδ hK hχ hχb hone hh hh₀ hθ hu huc huf hw hwc hw₀
    (fun n ↦ ⟨hQ n, by linarith only [hbound n, scalarL2Norm_nonneg (v n), hDpos n, hSpPos n]⟩)
    (fun n ↦ ⟨hD n, by linarith only [hbound n, scalarL2Norm_nonneg (v n), hQpos n, hSpPos n]⟩)
    hlowB (fun n ↦ ⟨hE n, (hEn n).trans_eq (by ring)⟩)
  let α := fun n a ↦ oscillatorAlpha p * P (θ n a) / smallHillEnergy p P g
  let β := fun n a ↦ g (θ n a) / smallHillEnergy p P g
  let E₀ := smallHillEnergy p P g
  have hE₀ := smallHillEnergy_pos hp ho hP hg h₀
  have hα₀ : 0 ≤ oscillatorAlpha p :=
    (div_pos zero_lt_two (sub_pos.mpr (by exact_mod_cast hp : (1 : ℝ) < p))).le
  let Q := max (oscillatorAlpha p * max 1 (E₀ / oscillatorAlpha p) / E₀) (Real.sqrt E₀ / E₀)
  have hQ₀ : 0 ≤ Q := (div_nonneg (Real.sqrt_nonneg _) hE₀.le).trans (le_max_right _ _)
  have hαb (n a) : |α n a| ≤ Q := by
    simp only [α, abs_div, abs_mul, abs_of_nonneg hα₀, abs_of_pos hE₀]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (carrier_oscillator_bounds hp ho hP hg (θ n a)).2 hα₀)
      hE₀.le).trans (le_max_left _ _)
  have hβb (n a) : |β n a| ≤ Q := by
    simp only [β, abs_div, abs_of_pos hE₀]
    exact (div_le_div_of_nonneg_right (carrier_oscillator_bounds hp ho hP hg (θ n a)).1
      hE₀.le).trans (le_max_right _ _)
  let q := fun n ↦ adjointTransportWeylAmplitude (adjointTransportShiftDensity (b₀ n) (d n))
  let A := 3 * (2 * Real.pi) * max J (compactFourierDecayConstant 4 S * J)
  let σ := adjointTransportShiftMeasure
  have hA₀ : 0 ≤ A := mul_nonneg (by positivity) (hJ.trans (le_max_left _ _))
  have hqm (n : ℕ) : Measurable (fun x : ℝ × Space × Space ↦ q n x.1 x.2.1 x.2.2) := by
    apply Finset.measurable_sum
    intro i _
    exact ((measurable_shiftDensity (fun j ↦ (hb₀ n j).continuous.measurable)
      (fun j ↦ (hd n j).continuous) i).comp
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      ((show Continuous (adjointSpatialDerivativeSymbol i) from by
          unfold adjointSpatialDerivativeSymbol
          fun_prop).measurable.comp (measurable_snd.comp measurable_snd))
  have hqA : ∀ n a z ξ, ‖q n a z ξ‖ ≤ A * japaneseBracket ξ := fun n ↦
    transport_amplitude_bound (hJ.trans (le_max_left _ _)) (norm_shiftDensity_le hS (hd n) (hds n) (hbc n) (hdj n))
  have hqg (n : ℕ) (a : ℝ) (z ξ : Space) : ‖q n a z ξ‖ ≤ A * (1 + ‖z‖ + ‖ξ‖) ^ 1 := by
    rw [pow_one]
    refine (hqA n a z ξ).trans (mul_le_mul_of_nonneg_left ?_ hA₀)
    have hh := japaneseBracket_add_le (0 : Space) ξ
    simp [japaneseBracket] at hh ⊢
    linarith [norm_nonneg z]
  have hbr (z : Space) : japaneseBracket z ≤ japaneseBracket z ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ (one_le_japaneseBracket z) (by decide : 1 ≤ 3)
  have hi₀ : Integrable (fun z : Space ↦ (1 + ‖z‖) ^ 1) σ := by
    refine (shiftMeasure_bracket_cube.const_mul 2).mono' (by fun_prop) (.of_forall fun z ↦ ?_)
    rw [pow_one, Real.norm_of_nonneg (by positivity)]
    linarith [one_le_japaneseBracket z, norm_le_japaneseBracket z, hbr z]
  have hi₁ : Integrable (fun z ↦ A * (2 * japaneseBracket z)) σ := by
    refine (shiftMeasure_bracket_cube.const_mul (2 * A)).mono'
      ((lipschitzWith_japaneseBracket.continuous.measurable.const_mul 2).const_mul A).aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg hA₀ (mul_nonneg zero_le_two (japaneseBracket_pos z).le)),
      ← mul_assoc, mul_comm A 2]
    exact mul_le_mul_of_nonneg_left (hbr z) (mul_nonneg zero_le_two hA₀)
  have hi₃ : Integrable (fun z ↦ A * (2 * japaneseBracket z) ^ 3) σ := by
    simpa only [mul_pow, ← mul_assoc] using shiftMeasure_bracket_cube.const_mul (A * 2 ^ 3)
  let r := fun n ↦ scalarDivergenceOperator (m n) (w n) +
    (fun x ↦ (W₀ n x + δ ^ 2 / 4) • w n x) - f n
  let F := fun n x ↦ (W₀ n x + δ ^ 2 / 4) • w n x - f n x
  let G := fun n (i : Fin 3) (x : CT) ↦ ∑ j, m n i j x • scalarSpatialDeriv j (w n) x
  have hflux n := carrier_residual_flux (δ := δ) hPc (hH n) (fun a ↦ (hHp n a).ne')
    (hθc n) (hb n) hM (hm n) (hmM n) (hW₀ n) (hW₀M n) (hw n) (hwc n) (hWB n) (hfB n)
  have hr (n : ℕ) : r n = F n - ∑ i, scalarSpatialDeriv i (G n i) := (hflux n).2.2.2.2.1
  have hrt (n : ℕ) : IsTest (r n) := by
    rw [hr]
    have hs := IsTest.sum Finset.univ (fun i ↦ scalarSpatialDeriv i (G n i)) fun i _ ↦
      IsTest.direction (⟨(hflux n).1 i, (hflux n).2.1 i⟩ : IsTest (G n i))
        (scalarSpatialDirection i)
    exact ⟨(hflux n).2.2.1.sub hs.1, (hflux n).2.2.2.1.sub hs.2⟩
  have hrf (n : ℕ) (x : CT) (hx : x.1 < 0) : r n x = 0 := by
    have hws : x ∉ tsupport (w n) := fun hz ↦ (not_le_of_gt hx) (forward_tsupport (hwf n) hz)
    have hdiv := tsupport_scalarDivergenceOperator_subset (m n) (w n)
    have hf := tsupport_scalarShiftedOperator_subset (b n) (m n)
      (fun x ↦ (H n x.1)⁻¹ ^ 2 * ((p : ℝ) * P (θ n x.1) ^ (p - 1)) + W₀ n x) c (w n)
    have hf₀ : f n x = 0 := image_eq_zero_of_notMem_tsupport (fun hz ↦ hws (hf hz))
    simp only [r, Pi.add_apply, Pi.sub_apply, hwf n x hx, smul_zero, add_zero,
      image_eq_zero_of_notMem_tsupport (fun hz ↦ hws (hdiv hz)), hf₀, sub_self]
  have hsys n := physical_carrier_system (m := m n) (W := W₀ n) (c := c)
    hp ho hP hg h₀ (hH n) (fun a ↦ (hHp n a).ne') (hasDerivAt_carrierScale (h n) δ)
    (hθc n) (hθ n) (hb n) (hw n)
  have hdc (n i a) : HasCompactSupport (d n i ∘ scalarSliceMap a) :=
    hS.of_isClosed_subset isClosed_closure (hds n i a)
  have he n := adjoint_carrier_equations_fourier_of_physical (h := h n) (α := α n) (β := β n) (hb₀ n) (hd n) (hdc n) (hu n) (huc n)
    (hv n) (hvc n) (hrt n).1.continuous (hrt n).2
    ((hPc.continuous.const_mul _ |>.comp (hθc n).continuous).div_const _)
    (hsys n).1 (hsys n).2
  let D := (M + δ ^ 2 / 4 + 1 + 9 * M + C) * B
  have hDB : 0 ≤ D := by dsimp only [D]; positivity
  have hRn (n : ℕ) :
      MemLp (fun x : FT ↦ (scalarBracketFrequency x.2)⁻¹ • scalarSpatialFourier (r n) x) 2 volume ∧
      N (fun x : FT ↦ (scalarBracketFrequency x.2)⁻¹ • scalarSpatialFourier (r n) x) ≤ D := by
    rw [hr]
    obtain ⟨hi, hn⟩ := memLp_adjoint_carrier_residual_of_flux
      (hflux n).2.2.1 (hflux n).2.2.2.1 (hflux n).1 (hflux n).2.1
    have he : lpNorm (scalarSpatialFourier (F n)) 2 volume +
        (∑ i, lpNorm (scalarSpatialFourier (G n i)) 2 volume) =
        scalarL2Norm (F n) + ∑ i, scalarL2Norm (G n i) :=
      congrArg₂ (· + ·) (carrier_plancherel_lpNorm (hflux n).2.2.1 (hflux n).2.2.2.1)
        (Finset.sum_congr rfl fun i _ ↦
          carrier_plancherel_lpNorm ((hflux n).1 i) ((hflux n).2.1 i))
    exact ⟨hi, (hn.trans_eq he).trans ((hflux n).2.2.2.2.2.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC) hB))⟩
  have hVn (n : ℕ) : N (scalarSpatialFourier (v n)) ≤ D := by
    rw [carrier_plancherel_lpNorm (hv n) (hvc n)]
    have hl : scalarL2Norm (v n) ≤ C * B := by
      linarith only [hbound n, hQpos n, hSpPos n, hDpos n]
    exact hl.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hB)
  have hfree := free_of_bounded_frequencies_lowActual_velocity (c := c) (δ := δ)
    hA₀ adjointTransportShiftMeasure_neg (fun n ↦ transport_amplitude_skew (b₀ n) (d n)) hqm hqg hi₀
    (fun _ ↦ hA₀) hqA hi₁ hi₃ hQ₀ hDB hu huc hv hvc
    (fun n ↦ (hH n).continuous.measurable)
    (fun n ↦ (((hPc.continuous.comp (hθc n).continuous).const_mul (oscillatorAlpha p)).div_const E₀).measurable)
    (fun n ↦ ((hgc.continuous.comp (hθc n).continuous).div_const _).measurable)
    hαb hβb (fun n ↦ (hh n).le) hh₀
    (R := fun n ↦ scalarSpatialFourier (r n))
    (fun n x hx ↦ by
      have hfwd : 0 ≤ x.1 := by
        by_contra! ht
        exact hx (scalarSpatialFourier_eq_zero_of_slice x (fun y hy ↦ hrf n y (hy.symm ▸ ht)))
      obtain ⟨ha, hb⟩ := carrierScale_mem_Icc (hh n).le hδ hfwd
      rwa [abs_of_nonneg ha])
    hdisp.2.1 hRn hVn (fun n ↦ (he n).1) (fun n ↦ (he n).2)
  exact ⟨⟨C * B, mul_nonneg hC hB, fun n ↦ ⟨hsp n, hSpB n, by
    linarith only [hbound n, hQpos n, hSpPos n, hDpos n]⟩⟩, hdisp.2.2, hfree⟩

end

end NLW
