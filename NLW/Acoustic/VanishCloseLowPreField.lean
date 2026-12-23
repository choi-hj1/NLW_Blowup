module

public import NLW.Acoustic.VanishCloseLowPreRadian

import all NLW.Scalar.AdjointEnergy
import all NLW.Scalar.PhysicalCarrierClosure
import all NLW.Scalar.CarrierResidualClosure
import all NLW.Scalar.LowSignedFrequencyEscape
import all NLW.Scalar.FreeFrequency
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Frequency escape and spatial localization of the low signed fields

(8.17) and Lemma 8.11, with the carrier estimates of Lemma 8.2. For tests of the adjoint of a fixed
smooth graph whose displacement tends to zero, under assumed uniform Weyl bounds, both signed fields
in the ordinary Fourier variable are measurable, vanish at negative times, escape bounded
frequencies and are asymptotically reproduced by every cutoff which is one on the ball containing
the tests.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Metric
open scoped ContDiff Topology FourierTransform SchwartzMap

namespace NLW

local notation "J" => japaneseBracket
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "CT" => ScalarCoordinates 3
local notation "FT" => ℝ × Space
local notation "N" => fun f : FT → ℂ ↦ lpNorm f 2 volume

/-- What the passage to the low fields uses about one signed field in the ordinary Fourier
variable. -/
structure VanishCloseLowFieldEscape (outer : ℝ) (Y : ℕ → ℝ × Space → ℂ) : Prop where
  /-- Each field is measurable. -/
  measurable : ∀ n, Measurable (Y n)
  /-- Each field vanishes at negative times. -/
  forward : ∀ n t, t < 0 → ∀ ξ, Y n (t, ξ) = 0
  /-- The mass leaves every bounded set of frequencies. -/
  free : free_of_bounded_frequencies MST Y
  /-- Every cutoff which is one on the ball reproduces the fields in the limit. -/
  localized : ∀ κ : 𝓢(Space, ℂ), (∀ x ∈ ball (0 : Space) outer, κ x = 1) →
    Tendsto (fun n ↦ lpNorm (timeWeylShiftIntegral volume
      (fun w : ℝ × Space × Space ↦ 𝓕 (κ : Space → ℂ) w.2.1) (Y n) - Y n) 2 MST) atTop (𝓝 0)

/-- If the projection to scaled frequencies below a threshold escapes bounded frequencies, then the
unprojected field tends to zero in the norm of order minus one. Above the threshold the bracket is
at least the inverse scale. -/
theorem tendsto_lowPre_negative_of_projected {χ : ℝ → ℝ} {K δ : ℝ} {h : ℕ → ℝ}
    {v : ℕ → ℝ × Space → ℂ} (hK : 1 ≤ K) (hone : ∀ a, a ≤ K → χ a = 1) (hδ : 0 ≤ δ)
    (hh : ∀ n, 0 < h n) (hh₀ : Tendsto h atTop (𝓝 0)) (hv : ∀ n, MemLp (v n) 2 MST)
    (hvB : ∃ B, ∀ n, lpNorm (v n) 2 MST ≤ B) (hvf : ∀ n (x : ℝ × Space), x.1 < 0 → v n x = 0)
    (hV : free_of_bounded_frequencies MST
      fun n x ↦ carrierP χ (carrierScale (h n) δ x.1) x.2 • v n x) :
    Tendsto (fun n ↦ lpNorm (spatialFourierWeight (-1) (v n)) 2 MST) atTop (𝓝 0) := by
  obtain ⟨B, hB⟩ := hvB
  let V := fun n (x : ℝ × Space) ↦ carrierP χ (carrierScale (h n) δ x.1) x.2 • v n x
  have hV₀ := (free_of_bounded_frequencies_iff_tendsto_spatialFourierWeight (s := -1)
    (by norm_num) hV.1 hV.2.1).1 hV
  refine squeeze_zero (fun _ ↦ lpNorm_nonneg)
    (g := fun n ↦ lpNorm (spatialFourierWeight (-1) (V n)) 2 MST + h n * B) (fun n ↦ ?_)
    (by simpa only [zero_mul, add_zero] using hV₀.add (hh₀.mul_const B))
  have h₁ := (memLp_spatialFourierWeight_of_nonpos (s := -1) (by norm_num) (hv n)).1
  have h₂ := (memLp_spatialFourierWeight_of_nonpos (s := -1) (by norm_num) (hV.1 n)).1
  have h₃ : MemLp (h n • v n) 2 MST := (hv n).const_smul (h n)
  have hle := lpNorm_mono_real (f := spatialFourierWeight (-1) (v n)) (h₂.norm.add h₃.norm)
    fun x ↦ by
      change _ ≤ ‖spatialFourierWeight (-1) (V n) x‖ + ‖h n • v n x‖
      have hJ := japaneseBracket_pos x.2
      rcases lt_or_ge x.1 0 with hx | hx
      · rw [spatialFourierWeight, hvf n x hx, smul_zero, norm_zero]
        positivity
      · obtain ⟨hH₀, hH₁⟩ := carrierScale_mem_Icc (hh n).le hδ hx
        by_cases hc : carrierScale (h n) δ x.1 * J x.2 ≤ K
        · have he : V n x = v n x := by
            simp only [V, carrierP, hone _ hc, one_smul]
          rw [spatialFourierWeight, spatialFourierWeight, he]
          exact le_add_of_nonneg_right (norm_nonneg _)
        · refine le_add_of_nonneg_of_le (norm_nonneg _) ?_
          rw [spatialFourierWeight, norm_smul, norm_smul, Real.rpow_neg_one,
            Real.norm_of_nonneg (inv_nonneg.2 hJ.le), Real.norm_of_nonneg (hh n).le]
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          rw [inv_le_iff_one_le_mul₀ hJ]
          exact (hK.trans (not_le.1 hc).le).trans (mul_le_mul_of_nonneg_right hH₁ hJ.le)
  refine hle.trans ((lpNorm_add_le h₂.norm (by norm_num)).trans ?_)
  rw [lpNorm_norm h₂.aestronglyMeasurable, lpNorm_norm h₃.aestronglyMeasurable, lpNorm_const_smul,
    coe_nnNorm, Real.norm_of_nonneg (hh n).le]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (hB n) (hh n).le)

/-- (8.17): escape and localization of the signed fields of compact tests, from the carrier closure
and uniform symbol bounds. -/
theorem vanishCloseLowFieldEscape_lowSignedWeylPhysicalField
    {p : ℕ} {P g : ℝ → ℝ} (hp : 1 < p) (ho : Odd p)
    (hP : ∀ a, HasDerivAt P (g a) a) (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a)
    (h₀ : P 0 ≠ 0) {T : ℝ} (hT : 0 < T) (hperiod : Periodic g T)
    {b₀ : Fin 3 → ℝ → ℝ} {d : Fin 3 → CT → ℝ} {S : Set Space} {Jd : ℝ}
    (hS : IsCompact S) (hJ : 0 ≤ Jd)
    (hb₀ : ∀ i, ContDiff ℝ ∞ (b₀ i)) (hd : ∀ i, ContDiff ℝ ∞ (d i))
    (hds : ∀ i a, tsupport (d i ∘ scalarSliceMap a) ⊆ S)
    (hbc : ∀ i a, |b₀ i a| ≤ Jd)
    (hdj : ∀ i a j, j ≤ 8 → ∀ y, ‖iteratedFDeriv ℝ j (d i ∘ scalarSliceMap a) y‖ ≤ Jd)
    {χ : ℝ → ℝ} {K δ c L M B outer : ℝ}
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
    (hwo : ∀ n, ∀ x ∈ tsupport (w n), (WithLp.toLp 2 x.2 : Space) ∈ ball (0 : Space) outer)
    (hw₀ : Tendsto (fun n ↦ scalarL2Norm (w n)) atTop (𝓝 0))
    {χframe : ℝ → ℝ} {lam : ℕ → ℝ → Space → Space → ℝ} {ext : ℕ → ℝ → Space → ℝ}
    {A : ℝ} (hA : 0 ≤ A) :
    let hPc := continuous_iff_continuousAt.mpr fun a ↦ (hP a).continuousAt
    let hgc := continuous_iff_continuousAt.mpr fun a ↦ (hg a).continuousAt
    let H := fun n ↦ carrierScale (h n) δ
    let b : Fin 3 → CT → ℝ := fun i x ↦ b₀ i x.1 + d i x
    let f := fun n ↦ scalarShiftedOperator b (m n)
      (fun x ↦ (H n x.1)⁻¹ ^ 2 * ((p : ℝ) * P (θ n x.1) ^ (p - 1)) + W₀ n x) c (w n)
    let W := fun n (z : FT) ↦ scalarBracketFrequency z.2 • scalarSpatialFourier (w n) z
    let Z := fun n (z : FT) ↦ carrierQ (H n z.1) (adjointAngularFrequency z.2) •
      scalarSpatialFourier (fun x ↦ H n x.1 • scalarTransport b (w n) x) z
    let q := fun n (x : ℝ × Space × Space) ↦
      highSignedShiftAmplitude (fun ξ ↦ (ext n x.1 ξ : ℂ))
        (fun y ξ ↦ ((lam n x.1 y ξ - ext n x.1 ξ : ℝ) : ℂ)) x.2.1 x.2.2
    let Q := fun n i j (x : ℝ × Space × Space) ↦
      lowSignedWeylFrameAmplitude p hPc hgc χframe (θ n x.1) (H n x.1)
        (lam n x.1) (ext n x.1) i j x.2.1 x.2.2
    (∀ n, MemLp (Z n) 2 volume) → (∀ n, N (W n) ≤ B) →
    (∀ n, N (Z n) ≤ B) → (∀ n, scalarL2Norm (f n) ≤ B) →
    (∀ n, Measurable (q n)) → (∀ n i j, Measurable (Q n i j)) →
    (∀ n t, ∃ h : WeylAmplitudeBounds (fun z x ↦ q n (t, z, x)) 1, h.C₀ ≤ A ∧ h.C₁ ≤ A) →
    (∀ n i j t, ∃ h : WeylAmplitudeBounds (fun z x ↦ Q n i j (t, z, x)) 0,
      h.C₀ ≤ A ∧ h.C₁ ≤ A) →
    ∀ i, VanishCloseLowFieldEscape outer fun n ↦ vanishCloseLowTwoPi fun x ↦
      lowSignedWeylPhysicalField p hPc hgc χframe χ (θ n) (H n) b c δ (w n)
        (lam n) (ext n) i x.1 x.2 := by
  intro hPc hgc H b f W Z q Q hZ hWB hZB hfB hqm hQm hq hQ i
  let u := fun n x ↦ (physicalCarrierAmplitudes p P g (H n) (θ n) b c δ (w n) x).1
  let v := fun n x ↦ (physicalCarrierAmplitudes p P g (H n) (θ n) b c δ (w n) x).2
  have hH (n : ℕ) : ContDiff ℝ ∞ (H n) := by unfold H carrierScale; fun_prop
  have hHp (n : ℕ) (a : ℝ) : 0 < H n a := mul_pos (hh n) (Real.exp_pos _)
  have hθc (n : ℕ) : ContDiff ℝ ∞ (θ n) := by
    apply contDiff_infty_iff_deriv.mpr
    refine ⟨fun a ↦ (hθ n a).differentiableAt, ?_⟩
    rw [show deriv (θ n) = fun a ↦ (H n a)⁻¹ from funext fun a ↦ (hθ n a).deriv]
    exact (hH n).inv (fun a ↦ (hHp n a).ne')
  obtain ⟨_, hgs⟩ := oscillator_contDiff hP hg
  have hb (i : Fin 3) : ContDiff ℝ ∞ (b i) := ((hb₀ i).comp contDiff_fst).add (hd i)
  have hs (n : ℕ) := physical_carrier_amplitudes_smooth_support (c := c) (δ := δ)
    hP hg (hH n) (fun a ↦ (hHp n a).ne') (hθc n) hb (hw n)
  have hu : ∀ n, ContDiff ℝ ∞ (u n) := fun n ↦ (hs n).1.1
  have hv : ∀ n, ContDiff ℝ ∞ (v n) := fun n ↦ (hs n).2.1
  have hχa (a : ℝ) : |χ a| ≤ 1 := by rw [abs_of_nonneg (hχb a).1]; exact (hχb a).2
  obtain ⟨C, hC, hclose⟩ := physical_carrier_closure (c := c)
    hp ho hP hg h₀ hS hJ hb₀ hd hds hbc hdj hK hχ hχb hone hzero hL hlog hM hδ
  have hc n := hclose (hh n) (hh₁ n) hB (hθ n) (hm n) (hmM n) (hW₀ n) (hW₀M n)
    (hw n) (hwc n) (hwf n) (hZ n) (hWB n) (hZB n) (hfB n)
  have huc : ∀ n, HasCompactSupport (u n) := fun n ↦ (hc n).1
  have hvc : ∀ n, HasCompactSupport (v n) := fun n ↦ (hc n).2.1
  have huf (n : ℕ) (x : CT) (hx : x.1 < 0) : u n x = 0 :=
    image_eq_zero_of_notMem_tsupport fun ht ↦
      (not_le_of_gt hx) (forward_tsupport (hwf n) ((hs n).1.2 ht))
  have hvf (n : ℕ) (x : CT) (hx : x.1 < 0) : v n x = 0 :=
    image_eq_zero_of_notMem_tsupport fun ht ↦
      (not_le_of_gt hx) (forward_tsupport (hwf n) ((hs n).2.2 ht))
  have hmean : 0 < carrierSquareMean g T :=
    carrierSquareMean_pos hgs.continuous hperiod hT (by
      by_contra! he
      have hz := (hg 0).deriv
      rw [show g = fun _ ↦ 0 from funext he, deriv_const] at hz
      exact (pow_ne_zero _ h₀) (neg_eq_zero.mp hz.symm))
  have hbound (n : ℕ) :
      N (fun x : FT ↦ carrierQ (H n x.1) (adjointAngularFrequency x.2) • scalarSpatialFourier (u n) x) +
      scalarL2Norm (v n) +
      N (fun x : FT ↦ scalarBracketFrequency x.2 • adjointLowFourier χ (H n) (u n) x) +
      N (adjointLowFourierTime χ (h n) δ (u n)) ≤ C * B := (hc n).2.2.2.2.2.2.1
  have hDpos (n : ℕ) : 0 ≤ N (adjointLowFourierTime χ (h n) δ (u n)) := lpNorm_nonneg
  have hQpos (n : ℕ) : 0 ≤ N (fun x : FT ↦ carrierQ (H n x.1)
      (adjointAngularFrequency x.2) • scalarSpatialFourier (u n) x) := lpNorm_nonneg
  have hSpPos (n : ℕ) : 0 ≤ N (fun x : FT ↦ scalarBracketFrequency x.2 •
      adjointLowFourier χ (H n) (u n) x) := lpNorm_nonneg
  have hvpos (n : ℕ) := scalarL2Norm_nonneg (v n)
  have hlowB (n : ℕ) : N (adjointLowFourier χ (H n) (u n)) ≤ C * B := by
    have hsp := (hc n).2.2.2.1
    have hle := lpNorm_mono_real (f := adjointLowFourier χ (H n) (u n)) hsp.norm
      (fun x ↦ by
        rw [norm_smul, Real.norm_of_nonneg (frequency_bracket_pos x).le]
        exact le_mul_of_one_le_left (norm_nonneg _) (one_le_bracket x))
    rw [lpNorm_norm hsp.aestronglyMeasurable] at hle
    exact hle.trans (by linarith only [hbound n, hvpos n, hDpos n, hQpos n])
  have hdisp := tendsto_carrier_displacement_zero_of_compact_bounds hgs.continuous hperiod hT.ne'
    hmean hδ hK hχ hχb hone hh hh₀ hθ hu huc huf hw hwc hw₀
    (fun n ↦ ⟨(hc n).2.2.1, by linarith only [hbound n, hvpos n, hDpos n, hSpPos n]⟩)
    (fun n ↦ ⟨(hc n).2.2.2.2.1, by linarith only [hbound n, hvpos n, hQpos n, hSpPos n]⟩)
    hlowB (fun n ↦ ⟨(hc n).2.2.2.2.2.1, ((hc n).2.2.2.2.2.2.2).trans_eq (by ring)⟩)
  obtain ⟨-, -, -, -, -, -, hV⟩ :=
    compact_low_carrier_frequency_escape hp ho hP hg h₀ hT hperiod hS hJ hb₀ hd hds hbc hdj
      hK hχ hχb hone hzero hL hlog hM hδ hB hh hh₁ hh₀ hθ hm hmM hW₀ hW₀M hw hwc hwf hw₀
      hZ hWB hZB hfB
  have hprofile (f : CT → ℂ) := physicalCarrierAngularProfile_weight f fun _ _ ↦ 1
  simp only [one_smul] at hprofile
  have hzp {f : CT → ℂ} (hf : ∀ x : CT, x.1 < 0 → f x = 0) (x : FT) (hx : x.1 < 0) :
      physicalCarrierAngularProfile f x = 0 := by
    change Real.sqrt (((2 * Real.pi) ^ (3 : ℕ))⁻¹) •
      scalarSpatialFourier f (x.1, adjointAngularFrequency.symm x.2) = 0
    rw [scalarSpatialFourier_eq_zero_of_slice (x.1, adjointAngularFrequency.symm x.2)
      (fun y hy ↦ hf y (hy.trans_lt hx)), smul_zero]
  have hv₀ : Tendsto (fun n ↦ lpNorm
      (spatialFourierWeight (-1) (physicalCarrierAngularProfile (v n))) 2 MST) atTop (𝓝 0) := by
    refine tendsto_lowPre_negative_of_projected hK hone hδ hh hh₀ (fun n ↦ ?_)
      ⟨C * B, fun n ↦ ?_⟩ (fun n ↦ hzp (hvf n)) hV
    · rw [← Measure.volume_eq_prod]
      exact (hprofile (v n)).1.2 (memLp_scalarSpatialFourier_test (hv n) (hvc n))
    · rw [← Measure.volume_eq_prod, (hprofile (v n)).2]
      refine (carrier_plancherel_lpNorm (hv n) (hvc n)).trans_le ?_
      linarith only [hbound n, hQpos n, hSpPos n, hDpos n]
  have hfree := free_of_bounded_frequencies_lowSignedWeylPhysicalField (c := c) (d := d)
    hp ho hP hg h₀ hT hperiod hS hJ hb₀ hd hds hbc hdj
    hK hχ hχb hone hzero hL hlog hM hδ hB hh hh₁ hh₀ hθ hm hmM hW₀ hW₀M hw hwc hwf hw₀
    (χframe := χframe) (lam := lam) (ext := ext) hA hA hZ hWB hZB hfB hqm
    (fun n t z x ↦ by
      obtain ⟨h, h₁, -⟩ := hq n t
      have := h.norm_le z x
      rw [Real.rpow_one] at this
      exact this.trans (mul_le_mul_of_nonneg_right h₁ (japaneseBracket_pos x).le)) hQm
    (fun n i j t z x ↦ by
      obtain ⟨h, h₁, -⟩ := hQ n i j t
      have := h.norm_le z x
      rw [Real.rpow_zero, mul_one] at this
      exact this.trans h₁) i
  rw [Measure.volume_eq_prod ℝ Space] at hfree
  have hfree' := free_of_bounded_frequencies_vanishCloseLowTwoPi hfree
  have hmp {f : CT → ℂ} (hf : Continuous f) : Measurable (physicalCarrierAngularProfile f) :=
    ((measurable_scalarSpatialFourier hf).comp adjointAngularCoordinates.symm.measurable).const_smul _
  refine ⟨fun n ↦ measurable_vanishCloseLowTwoPi ?_, fun n t ht ξ ↦ ?_, hfree', fun κ hκ ↦ ?_⟩
  · have hPm {f : CT → ℂ} (hf : Continuous f) : Measurable fun x : FT ↦
        carrierP χ (H n x.1) x.2 • physicalCarrierAngularProfile f x :=
      (measurable_carrierP hχ.continuous.measurable (hH n).continuous.measurable).smul (hmp hf)
    have hsum := (measurable_timeWeylShiftIntegral (ν := highSignedShiftMeasure) (hQm n i 0)
      (measurable_timeWeylShiftIntegral (ν := highSignedShiftMeasure) (hqm n)
        (hPm (hu n).continuous))).add
      (measurable_timeWeylShiftIntegral (ν := highSignedShiftMeasure) (hQm n i 1)
        (hPm (hv n).continuous))
    refine (congrArg Measurable (funext fun x ↦ ?_)).mp hsum
    simp only [lowSignedWeylPhysicalField, lowSignedWeylField, lowWeylTransform,
      Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    rfl
  · have hzu (x : Space) : physicalCarrierAngularProfile (fun y ↦
        (physicalCarrierAmplitudes p P g (H n) (θ n) b c δ (w n) y).1) (t, x) = 0 :=
      hzp (huf n) (t, x) ht
    have hzv (x : Space) : physicalCarrierAngularProfile (fun y ↦
        (physicalCarrierAmplitudes p P g (H n) (θ n) b c δ (w n) y).2) (t, x) = 0 :=
      hzp (hvf n) (t, x) ht
    simp only [vanishCloseLowTwoPi, lowSignedWeylPhysicalField, lowSignedWeylField,
      lowWeylTransform, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, weylFourierOp,
      hzu, hzv, smul_zero, mul_zero, integral_zero, add_zero]
  · have hu₀ := hdisp.2.1
    simp only [Measure.volume_eq_prod ℝ Space] at hu₀
    exact tendsto_lowPre_physical_localization (b := fun _ ↦ b) (c := c) (δ := δ) (w := w)
      (lam := lam) (ext := ext) (χ := χframe) hPc hgc (hχ.differentiable (by norm_num)) hχa hL hlog
      hA (fun n ↦ (hH n).continuous.measurable) hu huc hv hvc hqm hQm hq hQ hu₀ hv₀ κ
      (fun n x hx ↦ hκ _ (hwo n x ((hs n).1.2 (subset_tsupport _ hx))))
      (fun n x hx ↦ hκ _ (hwo n x ((hs n).2.2 (subset_tsupport _ hx)))) i hfree'.1

/-- Lemma 8.11, for a fixed smooth graph: with one graph `ψ` and one drift for the whole sequence,
the signed fields of tests of its graph adjoint escape bounded frequencies and are asymptotically
supported in the ball of the tests. The inputs about the tests are the bracket and residual bounds
and the vanishing displacement; the uniform Weyl bounds on the amplitudes are assumed. The actual
trial graph depends on `h`; that family needs graphs `ψₖ` with uniform jet and transfer bounds and
is not covered. Here `K` is a coefficient bound at a fixed power. -/
theorem vanishCloseLowFieldEscape_graph
    {t₀ η r R K δ c B outer : ℝ} (hη : 0 < η) (hstart : t₀ + 2 * η < 0)
    (hr : 0 < r) (hrR : r < R) {ψ : FT → ℝ} {n : WithTop ℕ}
    (hn : 8 ≤ n) (hψ : GraphFixedJets t₀ R (fun _ ↦ 1) n 4 ψ)
    {s d : ℝ} (hs : 0 < s) (hd : 0 < d)
    (hslo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, s ≤ phaseGraphSlope 1 ψ z)
    (hdlo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, d ≤ physicalGraphRadicand ψ z)
    {p : ℕ} {P g : ℝ → ℝ} (hp : 1 < p) (ho : Odd p)
    (hP : ∀ a, HasDerivAt P (g a) a) (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a)
    (h₀ : P 0 ≠ 0) {T : ℝ} (hT : 0 < T) (hperiod : Periodic g T)
    (hK : 1 ≤ K) (hPK : ∀ a, |(p : ℝ) * P a ^ (p - 1)| ≤ K) (hδ : 0 ≤ δ)
    (hmK : ∀ i j (z : FT), t₀ < z.1 → |graphAdjointExtendedMatrix t₀ hr hrR ψ i j z| ≤ K)
    (hB : 0 ≤ B)
    {χ : ℝ → ℝ} {K₀ L : ℝ}
    (hK₀ : 1 ≤ K₀) (hχ : ContDiff ℝ 2 χ) (hχb : ∀ a, χ a ∈ Icc (0 : ℝ) 1)
    (hone : ∀ a, a ≤ K₀ → χ a = 1) (hzero : ∀ a, 2 * K₀ ≤ a → χ a = 0)
    (hL : 0 ≤ L) (hlog : ∀ a, |deriv χ a * a| ≤ L)
    {h : ℕ → ℝ} {θ : ℕ → ℝ → ℝ} {V : ℕ → FT → ℝ} {w : ℕ → CT → ℂ}
    (hh : ∀ k, 0 < h k) (hh₁ : ∀ k, h k ≤ 1) (hh₀ : Tendsto h atTop (𝓝 0))
    (hV : ∀ k, ContDiffOn ℝ ∞ (V k) (Ioi t₀ ×ˢ Metric.ball (0 : Space) R))
    (hθ : ∀ k a, HasDerivAt (θ k) ((carrierScale (h k) δ a)⁻¹) a)
    (hWK : ∀ k (z : FT), t₀ < z.1 →
      |graphAdjointExtendedPotential t₀ hr hrR p ψ (V k) (carrierScale (h k) δ) (P ∘ θ k) z| ≤ K)
    (hw : ∀ k, ContDiff ℝ ∞ (w k)) (hwc : ∀ k, HasCompactSupport (w k))
    (hwforward : ∀ k, ∀ x ∈ tsupport (w k), 0 ≤ x.1)
    (hwo : ∀ k, ∀ x ∈ tsupport (w k), (WithLp.toLp 2 x.2 : Space) ∈ ball (0 : Space) outer)
    (hw₀ : Tendsto (fun k ↦ scalarL2Norm (w k)) atTop (𝓝 0))
    {χframe : ℝ → ℝ} {lam : ℕ → ℝ → Space → Space → ℝ} {ext : ℕ → ℝ → Space → ℝ}
    {A : ℝ} (hA : 0 ≤ A) :
    let hPc := continuous_iff_continuousAt.mpr fun a ↦ (hP a).continuousAt
    let hgc := continuous_iff_continuousAt.mpr fun a ↦ (hg a).continuousAt
    let H := fun k ↦ carrierScale (h k) δ
    let F := graphTrialProductChart.symm
    let b i := graphAdjointExtendedDrift t₀ hr hrR ψ i ∘ F
    let m i j := graphAdjointExtendedMatrix t₀ hr hrR ψ i j ∘ F
    let f := fun k ↦ scalarShiftedOperator b m (fun x ↦ graphTrialOscillatorPotential p (H k)
      (P ∘ θ k) (F x) + graphAdjointExtendedPotential t₀ hr hrR p ψ (V k) (H k)
        (P ∘ θ k) (F x)) c (w k)
    let q := fun k (x : ℝ × Space × Space) ↦
      highSignedShiftAmplitude (fun ξ ↦ (ext k x.1 ξ : ℂ))
        (fun y ξ ↦ ((lam k x.1 y ξ - ext k x.1 ξ : ℝ) : ℂ)) x.2.1 x.2.2
    let Q := fun k i j (x : ℝ × Space × Space) ↦
      lowSignedWeylFrameAmplitude p hPc hgc χframe (θ k x.1) (H k x.1)
        (lam k x.1) (ext k x.1) i j x.2.1 x.2.2
    (∀ k, scalarL2Norm (fun x : FT ↦ scalarBracketFrequency x.2 • scalarSpatialFourier (w k) x) +
      scalarL2Norm (f k) ≤ B) →
    (∀ k, Measurable (q k)) → (∀ k i j, Measurable (Q k i j)) →
    (∀ k t, ∃ h : WeylAmplitudeBounds (fun z x ↦ q k (t, z, x)) 1, h.C₀ ≤ A ∧ h.C₁ ≤ A) →
    (∀ k i j t, ∃ h : WeylAmplitudeBounds (fun z x ↦ Q k i j (t, z, x)) 0,
      h.C₀ ≤ A ∧ h.C₁ ≤ A) →
    ∀ i, VanishCloseLowFieldEscape outer fun k ↦ vanishCloseLowTwoPi fun x ↦
      lowSignedWeylPhysicalField p hPc hgc χframe χ (θ k) (H k) b c δ (w k)
        (lam k) (ext k) i x.1 x.2 := by
  intro hPc hgc H F b m f q Q hnorm hqm hQm hqb hQb i
  let b' (i : Fin 3) (z : CT) := graphGlobalDrift t₀ η hr hrR ψ (F z) i
  let m' (i j : Fin 3) := graphGlobalMatrix t₀ η hr hrR ψ i j ∘ F
  let W' (k : ℕ) := graphGlobalPotential t₀ η hr hrR p ψ (V k) (H k) (P ∘ θ k) ∘ F
  obtain ⟨hθc, hb', hbs, J', hJ, hj, hm', hm'K, hW', hW'K⟩ :=
    graph_carrier_global_coefficients hη hr hrR hn hψ hs hd hslo hdlo
      (oscillator_contDiff hP hg).1 hmK hh hV hθ hWK
  obtain ⟨B', hBB, hDe, hz, hf⟩ := graph_carrier_test_norm_transfer (c := c)
    hη hstart hr hrR hn hψ hs hd hslo hdlo (oscillator_contDiff hP hg).1
    hK hPK hδ hmK hB hh hh₁ hV hθc hWK hw hwc hwforward hnorm
  have hWB (k : ℕ) :
      lpNorm (fun x : FT ↦ scalarBracketFrequency x.2 • scalarSpatialFourier (w k) x) 2 volume ≤ B' := by
    rw [← scalarL2Norm_eq_lpNorm
      ((scalarBracketFrequency_plancherel (hw k) (hwc k)).1).aestronglyMeasurable]
    exact ((le_add_of_nonneg_right (scalarL2Norm_nonneg (f k))).trans (hnorm k)).trans hBB
  have hwf (k : ℕ) (x : CT) (hx : x.1 < 0) : w k x = 0 :=
    image_eq_zero_of_notMem_tsupport fun ht ↦ (not_le_of_gt hx) (hwforward k x ht)
  have h := vanishCloseLowFieldEscape_lowSignedWeylPhysicalField
    (c := c) (b₀ := fun _ _ ↦ 0) (d := b') (m := fun _ ↦ m') (W₀ := W') (B := B')
    hp ho hP hg h₀ hT hperiod (graph_source_cutoff_spec hr hrR).2.1 hJ (fun _ ↦ contDiff_const)
    hb' hbs (fun _ _ ↦ by rw [abs_zero]; exact hJ) hj
    hK₀ hχ hχb hone hzero hL hlog (zero_le_one.trans hK) hδ (hB.trans hBB)
    hh hh₁ hh₀ hθ (fun _ ↦ hm') (fun _ ↦ hm'K) hW' hW'K hw hwc hwf hwo hw₀
    (χframe := χframe) (lam := lam) (ext := ext) hA
  have hbz : (fun (i : Fin 3) (x : CT) ↦ 0 + b' i x) = b' :=
    funext fun i ↦ funext fun x ↦ zero_add _
  simp only [hbz] at h
  have h' := h (fun k ↦ (hz k).1) hWB (fun k ↦ (hz k).2) hf hqm hQm hqb hQb i
  have he : (fun k (x : FT) ↦
      lowSignedWeylPhysicalField p hPc hgc χframe χ (θ k) (H k) b' c δ (w k)
        (lam k) (ext k) i x.1 x.2) =
      fun k (x : FT) ↦ lowSignedWeylPhysicalField p hPc hgc χframe χ (θ k) (H k) b c δ (w k)
        (lam k) (ext k) i x.1 x.2 := by
    funext k x
    exact lowSignedWeylPhysicalField_eq_of_transport_eq hPc hgc (hDe k) i x
  exact (congrArg (fun y : ℕ → FT → ℂ ↦
    VanishCloseLowFieldEscape outer fun k ↦ vanishCloseLowTwoPi (y k)) he).mp h'

end NLW
