module

public import NLW.Scalar.HighPhysicalWeakRows
public import NLW.Scalar.HighSeparatedTimeLimit

import NLW.Scalar.HighCrossEvolution
import all NLW.Scalar.HighCrossEvolution
import Batteries.Tactic.OpenPrivate

import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.FieldSimp

/-! # Uncut currents of the physical high-frequency rows

An inverse-order observable can be paired with either order-one physical
rate. The upper Fourier projection can be removed after integration in time.
-/

public section

open Filter Function MeasureTheory Set
open scoped ComplexConjugate ContDiff InnerProductSpace Matrix Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "J" => japaneseBracket

/-- The midpoint kernel on the shift, time and radian frequency variables. -/
@[expose] noncomputable def highPhysicalMidpointKernel {P : Type*} (s : P → Space)
    (q : ℝ → P → Space → ℂ) (u v : FT → ℂ) (p : P × FT) : ℂ :=
  q p.2.1 p.1 (p.2.2 - (1 / 2 : ℝ) • s p.1) *
    u (p.2.1, p.2.2 - s p.1) * conj (v p.2)

/-- Moving one spatial weight from either rate into the midpoint amplitude
costs at most the first shift moment. -/
theorem integrable_high_physical_midpoint_one_rate
    {μ : Measure Space} [SFinite μ] {τ : Measure ℝ} [SFinite τ]
    {q : ℝ → Space → Space → ℂ} {u v : FT → ℂ} {W : Space → ℝ}
    (hq : Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2))
    (hb : ∀ t z x, ‖q t z x‖ ≤ W z * (J x)⁻¹)
    (hW : Integrable (fun z ↦ W z * (2 * J z)) μ)
    (hu : Measurable u) (hv : Measurable v) (left : Bool)
    (hu₂ : MemLp (fun p : FT ↦ (if left then (J p.2)⁻¹ else 1) • u p) 2 (τ.prod volume))
    (hv₂ : MemLp (fun p : FT ↦ (if left then 1 else (J p.2)⁻¹) • v p) 2 (τ.prod volume)) :
    Integrable (highPhysicalMidpointKernel id q u v) (μ.prod (τ.prod volume)) := by
  let a (z x : Space) := J (if left then x - (1 / 2 : ℝ) • z else x + (1 / 2 : ℝ) • z)
  have hJ := (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable
  have ha : Measurable (fun p : Space × Space ↦ a p.1 p.2) := by
    cases left
    · exact hJ.comp (measurable_snd.add (measurable_fst.fun_const_smul _))
    · exact hJ.comp (measurable_snd.sub (measurable_fst.fun_const_smul _))
  let Q (t : ℝ) (z x : Space) := (a z x : ℂ) * q t z x
  have hQ : Measurable (fun p : ℝ × Space × Space ↦ Q p.1 p.2.1 p.2.2) :=
    (Complex.continuous_ofReal.measurable.comp (ha.comp measurable_snd)).mul hq
  have hhalf (z : Space) : J ((1 / 2 : ℝ) • z) ≤ J z := by
    unfold japaneseBracket
    apply Real.sqrt_le_sqrt
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    nlinarith only [sq_nonneg ‖z‖]
  have hab (z x : Space) : a z x ≤ J x * (2 * J z) := by
    have h (w : Space) (hw : J w ≤ J z) : J (x + w) ≤ J x * (2 * J z) :=
      (japaneseBracket_add_le_mul x w).trans
        (by linarith only [mul_le_mul_of_nonneg_left hw (japaneseBracket_pos x).le])
    cases left
    · exact h _ (hhalf z)
    · have hn : J (-((1 / 2 : ℝ) • z)) ≤ J z := by
        rw [japaneseBracket_neg]
        exact hhalf z
      simpa only [a, ite_true, sub_eq_add_neg] using h _ hn
  have hQb (t : ℝ) (z x : Space) : ‖Q t z x‖ ≤ W z * (2 * J z) := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (japaneseBracket_pos _).le]
    refine (mul_le_mul (hab z x) (hb t z x)
      (norm_nonneg _)
      (mul_nonneg (japaneseBracket_pos x).le
        (mul_nonneg (by norm_num) (japaneseBracket_pos z).le))).trans_eq ?_
    field_simp [(japaneseBracket_pos x).ne']
  let U (p : FT) := (if left then (J p.2)⁻¹ else 1) • u p
  let V (p : FT) := (if left then 1 else (J p.2)⁻¹) • v p
  have hUm : Measurable U := by
    cases left
    · simpa only [U, Bool.false_eq_true, ite_false, one_smul] using hu
    · exact (hJ.comp measurable_snd).inv.smul hu
  have hVm : Measurable V := by
    cases left
    · exact (hJ.comp measurable_snd).inv.smul hv
    · simpa only [V, ite_true, one_smul] using hv
  have hi := integrable_high_separated_shift_kernel (s := id) measurable_id hQ hW hQb
    hUm hVm hu₂ hv₂
  refine hi.congr (.of_forall fun p ↦ ?_)
  have hminus : p.2.2 - (1 / 2 : ℝ) • p.1 - (1 / 2 : ℝ) • p.1 = p.2.2 - p.1 := by module
  have hplus : p.2.2 - (1 / 2 : ℝ) • p.1 + (1 / 2 : ℝ) • p.1 = p.2.2 :=
    sub_add_cancel _ _
  cases left
  · simp only [highPhysicalMidpointKernel, Q, a, U, V, id_eq, Bool.false_eq_true, ite_false,
      hplus, one_smul, Complex.real_smul, map_mul, Complex.conj_ofReal]
    rw [Complex.ofReal_inv]
    field_simp [Complex.ofReal_ne_zero.mpr (japaneseBracket_pos p.2.2).ne']
  · simp only [highPhysicalMidpointKernel, Q, a, U, V, id_eq, ite_true, hminus, one_smul,
      Complex.real_smul]
    rw [Complex.ofReal_inv]
    field_simp [Complex.ofReal_ne_zero.mpr (japaneseBracket_pos (p.2.2 - p.1)).ne']

/-- A compactly time-supported Weyl current in uncut midpoint coordinates.
The derivative and the two row contributions are integrated together. -/
theorem im_integral_high_physical_midpoint_current_eq_zero
    {μ : Measure Space} [SFinite μ] {a₀ a b b₀ B : ℝ} {χ : ℝ → ℝ}
    {q qt : ℝ → Space → Space → ℂ} {A : ℝ → L² →L[ℂ] L²}
    {u v f g : FT → ℂ}
    (hB : 0 ≤ B) (hχc : Continuous χ) (hχ₀ : χ 0 = 1)
    (hχ : ∀ t, χ t ∈ Icc (0 : ℝ) 1) (hχz : ∀ t ≥ B, χ t = 0)
    (hab : a ≤ b) (ha : a₀ < a) (hb : b < b₀)
    (hA : ContDiff ℝ 1 A) (hAs : tsupport A ⊆ Ioo a b)
    (hOp : ∀ t w, A t w =ᵐ[volume] weylFourierOp μ (q t) w)
    (hOpt : ∀ t w, deriv A t w =ᵐ[volume] weylFourierOp μ (qt t) w)
    (hq : ∀ t ∉ Ioo a b, q t = 0) (hqt : ∀ t ∉ Ioo a b, qt t = 0)
    (hum : Measurable u) (hvm : Measurable v) (hfm : Measurable f) (hgm : Measurable g)
    (hu : MemLp u 2 (((volume : Measure ℝ).restrict (Ioo a₀ b₀)).prod volume))
    (hv : MemLp v 2 (((volume : Measure ℝ).restrict (Ioo a₀ b₀)).prod volume))
    (hf : MemLp (fun p : FT ↦ (J p.2)⁻¹ • f p) 2
      (((volume : Measure ℝ).restrict (Ioo a₀ b₀)).prod volume))
    (hg : MemLp (fun p : FT ↦ (J p.2)⁻¹ • g p) 2
      (((volume : Measure ℝ).restrict (Ioo a₀ b₀)).prod volume))
    (hdu : ∀ x t, t ∈ Ioo a₀ b₀ → DifferentiableAt ℝ (fun s ↦ u (s, x)) t)
    (hdv : ∀ x t, t ∈ Ioo a₀ b₀ → DifferentiableAt ℝ (fun s ↦ v (s, x)) t)
    (heu : ∀ t ∈ Ioo a₀ b₀, ∀ᵐ x ∂(volume : Measure Space),
      deriv (fun s ↦ u (s, x)) t = f (t, x))
    (hev : ∀ t ∈ Ioo a₀ b₀, ∀ᵐ x ∂(volume : Measure Space),
      deriv (fun s ↦ v (s, x)) t = g (t, x))
    (hT : Integrable (highPhysicalMidpointKernel id qt v u)
      (μ.prod ((volume : Measure ℝ).prod volume)))
    (hR : Integrable (highPhysicalMidpointKernel id q g u)
      (μ.prod ((volume : Measure ℝ).prod volume)))
    (hL : Integrable (highPhysicalMidpointKernel id q v f)
      (μ.prod ((volume : Measure ℝ).prod volume))) :
    ((∫ p, highPhysicalMidpointKernel id qt v u p ∂(μ.prod ((volume : Measure ℝ).prod volume))) +
    (∫ p, highPhysicalMidpointKernel id q g u p ∂(μ.prod ((volume : Measure ℝ).prod volume))) +
    (∫ p, highPhysicalMidpointKernel id q v f p ∂(μ.prod ((volume : Measure ℝ).prod volume)))).im = 0 := by
  let m (n : ℕ) (x : Space) := carrierP χ (n : ℝ)⁻¹ x
  let d (n : ℕ) (p : Space × FT) : ℂ := ((m n (p.2.2 - p.1) * m n p.2.2 : ℝ) : ℂ)
  let M := μ.prod ((volume : Measure ℝ).prod (volume : Measure Space))
  let T := highPhysicalMidpointKernel id qt v u
  let R := highPhysicalMidpointKernel id q g u
  let L := highPhysicalMidpointKernel id q v f
  have hχB (x : ℝ) : |χ x| ≤ 1 := by rw [abs_of_nonneg (hχ x).1]; exact (hχ x).2
  have hd (n : ℕ) : Measurable (d n) := by
    have hm : Measurable (m n) := hχc.measurable.comp
      (lipschitzWith_japaneseBracket.continuous.measurable.const_mul _)
    exact Complex.continuous_ofReal.measurable.comp
      ((hm.comp (measurable_snd.snd.sub measurable_fst)).mul (hm.comp measurable_snd.snd))
  have hdB (n : ℕ) (p : Space × FT) : ‖d n p‖ ≤ 1 := by
    change ‖((m n (p.2.2 - p.1) * m n p.2.2 : ℝ) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_right (hχB _) (abs_nonneg _)).trans
      (by rw [one_mul]; exact hχB _)
  have hI (n : ℕ) {K : Space × FT → ℂ} (hK : Integrable K M) :
      Integrable (fun p ↦ d n p * K p) M :=
    hK.mono ((hd n).aestronglyMeasurable.mul hK.aestronglyMeasurable)
      (.of_forall fun p ↦ (norm_mul _ _).trans_le
        (mul_le_of_le_one_left (norm_nonneg _) (hdB n p)))
  have hsplit (n : ℕ) {s : ℝ → Space → Space → ℂ} {w z : FT → ℂ}
      {D : ℝ → L² →L[ℂ] L²} {W Z : ℝ → L²}
      (hD : ∀ t y, D t y =ᵐ[volume] weylFourierOp μ (s t) y)
      (hDs : ∀ t ∉ Ioo a b, D t = 0)
      (hs : ∀ t ∉ Ioo a b, s t = 0)
      (hw : Measurable w)
      (hrep : ∀ᵐ t ∂(volume.restrict (Ioo a b) : Measure ℝ),
        W t =ᵐ[volume] (fun x ↦ m n x • w (t, x)) ∧
        Z t =ᵐ[volume] (fun x ↦ m n x • z (t, x)))
      (hK : Integrable (highPhysicalMidpointKernel id s w z) M) :
      (∫ p, d n p * highPhysicalMidpointKernel id s w z p ∂M) =
        (∫ t, ⟪Z t, D t (W t)⟫_ℂ) ∧
      Integrable (fun t ↦ ⟪Z t, D t (W t)⟫_ℂ) := by
    have hi := hI n hK
    let k (p : ℝ × Space × Space) := d n (p.2.1, p.1, p.2.2) *
      highPhysicalMidpointKernel id s w z (p.2.1, p.1, p.2.2)
    let e := ((MeasurableEquiv.prodAssoc (α := ℝ) (β := Space) (γ := Space)).symm.trans
      ((MeasurableEquiv.prodComm (α := ℝ) (β := Space)).prodCongr (MeasurableEquiv.refl Space))).trans
        (MeasurableEquiv.prodAssoc (α := Space) (β := ℝ) (γ := Space))
    have hswap : MeasurePreserving e ((volume : Measure ℝ).prod (μ.prod volume)) M :=
      (((measurePreserving_prodAssoc volume μ volume).symm.trans
        ((Measure.measurePreserving_swap (μ := (volume : Measure ℝ)) (ν := μ)).prod (MeasurePreserving.id volume))).trans
        (measurePreserving_prodAssoc μ volume volume))
    have hk : Integrable k ((volume : Measure ℝ).prod (μ.prod volume)) :=
      hswap.integrable_comp_of_integrable hi
    have he (t : ℝ) :
        (fun p : Space × Space ↦ k (t, p)) =
        highCrossWeylKernel (s t) (fun x ↦ m n x • w (t, x)) (fun x ↦ m n x • z (t, x)) := by
      funext p
      simp only [k, d, highPhysicalMidpointKernel, highCrossWeylKernel, id_eq,
        Complex.real_smul, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
      ring
    have hpoint : ∀ᵐ t ∂(volume.restrict (Ioo a b) : Measure ℝ),
        (∫ p, k (t, p) ∂(μ.prod volume)) = ⟪Z t, D t (W t)⟫_ℂ := by
      filter_upwards [hrep, ae_mono Measure.restrict_le_self hk.prod_right_ae] with t ht hki
      rw [he] at hki ⊢
      have hm : Measurable (m n) := hχc.measurable.comp
        (lipschitzWith_japaneseBracket.continuous.measurable.const_mul _)
      exact (high_separated_weyl_inner_of_ae (hD t (W t)) ht.1 ht.2
        (hm.smul (hw.comp measurable_prodMk_left)) hki).symm
    have hall : ∀ᵐ t ∂(volume : Measure ℝ),
        (∫ p, k (t, p) ∂(μ.prod volume)) = ⟪Z t, D t (W t)⟫_ℂ := by
      have hpoint' := (ae_restrict_iff' measurableSet_Ioo).mp hpoint
      filter_upwards [hpoint'] with t ht
      by_cases ht' : t ∈ Ioo a b
      · exact ht ht'
      · simp [k, highPhysicalMidpointKernel, hs t ht', hDs t ht']
    refine ⟨?_, hk.integral_prod_left.congr hall⟩
    rw [← hswap.integral_comp' (fun p ↦ d n p * highPhysicalMidpointKernel id s w z p)]
    change (∫ p, k p ∂((volume : Measure ℝ).prod (μ.prod volume))) = _
    rw [integral_prod k hk]
    exact integral_congr_ae hall
  have hfixed (n : ℕ) (hn : 0 < n) :
      ((∫ p, d n p * T p ∂M) + (∫ p, d n p * R p ∂M) + (∫ p, d n p * L p ∂M)).im = 0 := by
    have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let P := highSignedUpperCutoff hn' hB hχc.measurable hχ hχz 1
    obtain ⟨U, V, F, G, hrep, hbal⟩ :=
      integral_high_signed_current_of_physical_slices hn' hB hχc.measurable hχ hχz hab ha hb
        hA hAs hum hvm hfm hgm hu hv hf hg hdu hdv heu hev
    have hAz (t : ℝ) (ht : t ∉ Ioo a b) : A t = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h ↦ ht (hAs h))
    have hAtz (t : ℝ) (ht : t ∉ Ioo a b) : deriv A t = 0 :=
      deriv_of_notMem_tsupport (fun h ↦ ht (hAs h))
    let X (t : ℝ) := ⟪P (U t), deriv A t (P (V t))⟫_ℂ
    let Y (t : ℝ) := ⟪P (U t), A t (P (G t))⟫_ℂ
    let Z (t : ℝ) := ⟪P (F t), A t (P (V t))⟫_ℂ
    have hrepT : ∀ᵐ t ∂(volume.restrict (Ioo a b) : Measure ℝ),
        P (V t) =ᵐ[volume] (fun x ↦ m n x • v (t, x)) ∧
        P (U t) =ᵐ[volume] (fun x ↦ m n x • u (t, x)) :=
      hrep.mono fun _ ht ↦ ⟨ht.2.1, ht.1⟩
    have hrepR : ∀ᵐ t ∂(volume.restrict (Ioo a b) : Measure ℝ),
        P (G t) =ᵐ[volume] (fun x ↦ m n x • g (t, x)) ∧
        P (U t) =ᵐ[volume] (fun x ↦ m n x • u (t, x)) :=
      hrep.mono fun _ ht ↦ ⟨ht.2.2.2, ht.1⟩
    have hrepL : ∀ᵐ t ∂(volume.restrict (Ioo a b) : Measure ℝ),
        P (V t) =ᵐ[volume] (fun x ↦ m n x • v (t, x)) ∧
        P (F t) =ᵐ[volume] (fun x ↦ m n x • f (t, x)) :=
      hrep.mono fun _ ht ↦ ⟨ht.2.1, ht.2.2.1⟩
    obtain ⟨hX, hXi⟩ := hsplit n hOpt hAtz hqt hvm hrepT hT
    obtain ⟨hY, hYi⟩ := hsplit n hOp hAz hq hgm hrepR hR
    obtain ⟨hZ, hZi⟩ := hsplit n hOp hAz hq hvm hrepL hL
    change Integrable X at hXi
    change Integrable Y at hYi
    change Integrable Z at hZi
    rw [hX, hY, hZ]
    change ((∫ t, X t) + (∫ t, Y t) + (∫ t, Z t)).im = 0
    have hsum : (∫ t, X t + Y t + Z t) = (∫ t, X t) + (∫ t, Y t) + (∫ t, Z t) := by
      exact (integral_add (hXi.add hYi) hZi).trans
        (congrArg (fun r : ℂ ↦ r + ∫ t, Z t) (integral_add hXi hYi))
    rw [← hsum]
    have him := integral_im ((hXi.add hYi).add hZi)
    change (∫ t, (X t + Y t + Z t).im) = (∫ t, X t + Y t + Z t).im at him
    rw [← him]
    simp only [Complex.add_im]
    exact hbal
  have ht := tendsto_integral_high_separated_shift_cutoff (s := id) measurable_id hχc hχ₀ hχB hT
  have hr := tendsto_integral_high_separated_shift_cutoff (s := id) measurable_id hχc hχ₀ hχB hR
  have hl := tendsto_integral_high_separated_shift_cutoff (s := id) measurable_id hχc hχ₀ hχB hL
  have hlim := (Complex.continuous_im.tendsto _).comp ((ht.add hr).add hl)
  have hIm : ((∫ p, T p ∂M) + (∫ p, R p ∂M) + (∫ p, L p ∂M)).im = 0 :=
    tendsto_nhds_unique hlim (tendsto_const_nhds.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      exact (hfixed n hn).symm))
  exact hIm

/-- Testing also with the observable multiplied by `I` gives the full complex
uncut current, so that both components of a mixed Weyl pairing are detected. -/
theorem integral_high_physical_midpoint_current_eq_zero
    {μ : Measure Space} [SFinite μ] {a₀ a b b₀ B : ℝ} {χ : ℝ → ℝ}
    {q qt : ℝ → Space → Space → ℂ} {A : ℝ → L² →L[ℂ] L²}
    {u v f g : FT → ℂ}
    (hB : 0 ≤ B) (hχc : Continuous χ) (hχ₀ : χ 0 = 1)
    (hχ : ∀ t, χ t ∈ Icc (0 : ℝ) 1) (hχz : ∀ t ≥ B, χ t = 0)
    (hab : a ≤ b) (ha : a₀ < a) (hb : b < b₀)
    (hA : ContDiff ℝ 1 A) (hAs : tsupport A ⊆ Ioo a b)
    (hOp : ∀ t w, A t w =ᵐ[volume] weylFourierOp μ (q t) w)
    (hOpt : ∀ t w, deriv A t w =ᵐ[volume] weylFourierOp μ (qt t) w)
    (hq : ∀ t ∉ Ioo a b, q t = 0) (hqt : ∀ t ∉ Ioo a b, qt t = 0)
    (hum : Measurable u) (hvm : Measurable v) (hfm : Measurable f) (hgm : Measurable g)
    (hu : MemLp u 2 (((volume : Measure ℝ).restrict (Ioo a₀ b₀)).prod volume))
    (hv : MemLp v 2 (((volume : Measure ℝ).restrict (Ioo a₀ b₀)).prod volume))
    (hf : MemLp (fun p : FT ↦ (J p.2)⁻¹ • f p) 2
      (((volume : Measure ℝ).restrict (Ioo a₀ b₀)).prod volume))
    (hg : MemLp (fun p : FT ↦ (J p.2)⁻¹ • g p) 2
      (((volume : Measure ℝ).restrict (Ioo a₀ b₀)).prod volume))
    (hdu : ∀ x t, t ∈ Ioo a₀ b₀ → DifferentiableAt ℝ (fun s ↦ u (s, x)) t)
    (hdv : ∀ x t, t ∈ Ioo a₀ b₀ → DifferentiableAt ℝ (fun s ↦ v (s, x)) t)
    (heu : ∀ t ∈ Ioo a₀ b₀, ∀ᵐ x ∂(volume : Measure Space),
      deriv (fun s ↦ u (s, x)) t = f (t, x))
    (hev : ∀ t ∈ Ioo a₀ b₀, ∀ᵐ x ∂(volume : Measure Space),
      deriv (fun s ↦ v (s, x)) t = g (t, x))
    (hT : Integrable (highPhysicalMidpointKernel id qt v u)
      (μ.prod ((volume : Measure ℝ).prod volume)))
    (hR : Integrable (highPhysicalMidpointKernel id q g u)
      (μ.prod ((volume : Measure ℝ).prod volume)))
    (hL : Integrable (highPhysicalMidpointKernel id q v f)
      (μ.prod ((volume : Measure ℝ).prod volume))) :
    (∫ p, highPhysicalMidpointKernel id qt v u p ∂(μ.prod ((volume : Measure ℝ).prod volume))) +
    (∫ p, highPhysicalMidpointKernel id q g u p ∂(μ.prod ((volume : Measure ℝ).prod volume))) +
    (∫ p, highPhysicalMidpointKernel id q v f p ∂(μ.prod ((volume : Measure ℝ).prod volume))) = 0 := by
  let I := Complex.I
  let Q (t : ℝ) := I • q t
  let Qt (t : ℝ) := I • qt t
  let C (t : ℝ) := I • A t
  have hC : ContDiff ℝ 1 C := ContDiff.const_smul I hA
  have hCs : tsupport C ⊆ Ioo a b := by
    refine (closure_mono ?_).trans hAs
    intro t ht H
    apply ht
    calc
      C t = I • A t := rfl
      _ = I • (0 : L² →L[ℂ] L²) := congrArg (I • ·) H
      _ = 0 := by
        ext1 x
        change I • (0 : L²) = 0
        exact smul_zero _
  have hCd (t : ℝ) : deriv C t = I • deriv A t :=
    deriv_fun_const_smul I (hA.differentiable one_ne_zero t)
  have hscalar (r : Space → Space → ℂ) (w : Space → ℂ) (x : Space) :
      weylFourierOp μ (I • r) w x = I * weylFourierOp μ r w x := by
    simp only [weylFourierOp, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
  have hCop (t : ℝ) (w : L²) : C t w =ᵐ[volume] weylFourierOp μ (Q t) w := by
    filter_upwards [hOp t w, Lp.coeFn_smul I (A t w)] with x hx hs
    change ((I • (A t w) : L²) : Space → ℂ) x = _
    change _ = weylFourierOp μ (I • q t) w x
    rw [hs, Pi.smul_apply, smul_eq_mul, hx, hscalar]
  have hCopt (t : ℝ) (w : L²) : deriv C t w =ᵐ[volume] weylFourierOp μ (Qt t) w := by
    rw [hCd t]
    filter_upwards [hOpt t w, Lp.coeFn_smul I (deriv A t w)] with x hx hs
    change ((I • (deriv A t w) : L²) : Space → ℂ) x = _
    change _ = weylFourierOp μ (I • qt t) w x
    rw [hs, Pi.smul_apply, smul_eq_mul, hx, hscalar]
  have hQz (t : ℝ) (ht : t ∉ Ioo a b) : Q t = 0 := by simp only [Q, hq t ht, smul_zero]
  have hQtz (t : ℝ) (ht : t ∉ Ioo a b) : Qt t = 0 := by simp only [Qt, hqt t ht, smul_zero]
  have hkernel (s : ℝ → Space → Space → ℂ) (w z : FT → ℂ) :
      highPhysicalMidpointKernel id (fun t ↦ I • s t) w z =
        fun p ↦ I * highPhysicalMidpointKernel id s w z p := by
    funext p
    simp only [highPhysicalMidpointKernel, Pi.smul_apply, smul_eq_mul, mul_assoc]
  have hTi : Integrable (highPhysicalMidpointKernel id Qt v u)
      (μ.prod ((volume : Measure ℝ).prod volume)) := by
    rw [show Qt = (fun t ↦ I • qt t) from rfl, hkernel]
    exact hT.const_mul I
  have hRi : Integrable (highPhysicalMidpointKernel id Q g u)
      (μ.prod ((volume : Measure ℝ).prod volume)) := by
    rw [show Q = (fun t ↦ I • q t) from rfl, hkernel]
    exact hR.const_mul I
  have hLi : Integrable (highPhysicalMidpointKernel id Q v f)
      (μ.prod ((volume : Measure ℝ).prod volume)) := by
    rw [show Q = (fun t ↦ I • q t) from rfl, hkernel]
    exact hL.const_mul I
  have him := im_integral_high_physical_midpoint_current_eq_zero hB hχc hχ₀ hχ hχz
    hab ha hb hA hAs hOp hOpt hq hqt hum hvm hfm hgm hu hv hf hg hdu hdv heu hev hT hR hL
  have hre := im_integral_high_physical_midpoint_current_eq_zero hB hχc hχ₀ hχ hχz
    hab ha hb hC hCs hCop hCopt hQz hQtz hum hvm hfm hgm hu hv hf hg hdu hdv heu hev hTi hRi hLi
  dsimp only [Q, Qt] at hre
  simp only [hkernel, integral_const_mul, Complex.add_im, I, Complex.mul_im, Complex.I_re,
    Complex.I_im, zero_mul, one_mul, zero_add] at hre
  exact Complex.ext (by simpa only [Complex.add_re, Complex.zero_re] using hre)
    (by simpa only [Complex.zero_im] using him)

/-- A shift envelope bounds a spacetime midpoint pairing by the product of
the two joint L² norms and the mass of the envelope. -/
theorem norm_integral_high_physical_midpoint_le
    {P : Type*} [MeasurableSpace P] {σ : Measure P} [SFinite σ]
    {τ : Measure ℝ} [SFinite τ] {s : P → Space} {W : P → ℝ}
    {q : ℝ → P → Space → ℂ} {u v : FT → ℂ}
    (hs : Measurable s) (hq : Measurable (fun p : ℝ × P × Space ↦ q p.1 p.2.1 p.2.2))
    (hW : Integrable W σ) (hb : ∀ t z x, ‖q t z x‖ ≤ W z)
    (hu : Measurable u) (hv : Measurable v)
    (hu₂ : MemLp u 2 (τ.prod volume)) (hv₂ : MemLp v 2 (τ.prod volume)) :
    ‖∫ p, highPhysicalMidpointKernel s q u v p ∂(σ.prod (τ.prod volume))‖ ≤
      (∫ z, W z ∂σ) * lpNorm u 2 (τ.prod volume) * lpNorm v 2 (τ.prod volume) := by
  let M := τ.prod (volume : Measure Space)
  let F := highPhysicalMidpointKernel s q u v
  have hi : Integrable F (σ.prod M) :=
    integrable_high_separated_shift_kernel hs hq hW hb hu hv hu₂ hv₂
  have hW₀ (z : P) : 0 ≤ W z := (norm_nonneg _).trans (hb 0 z 0)
  have hbound (z : P) (hz : Integrable (fun p ↦ F (z, p)) M) :
      (∫ p, ‖F (z, p)‖ ∂M) ≤ W z * (lpNorm u 2 M * lpNorm v 2 M) := by
    let e (p : FT) : FT := (p.1, p.2 - s z)
    have he : MeasurePreserving e M M :=
      (MeasurePreserving.id τ).prod (measurePreserving_sub_right volume (s z))
    have hU : MemLp (u ∘ e) 2 M := hu₂.comp_measurePreserving he
    have hnorm : lpNorm (u ∘ e) 2 M = lpNorm u 2 M := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm,
        eLpNorm_comp_measurePreserving hu₂.aestronglyMeasurable he]
    have htwo : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
    have hU' : MemLp (u ∘ e) (ENNReal.ofReal 2) M := by rwa [htwo]
    have hV' : MemLp v (ENNReal.ofReal 2) M := by rwa [htwo]
    have hp := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hU' hV'
    have ho : (∫ p, ‖(u ∘ e) p‖ * ‖v p‖ ∂M) ≤ lpNorm u 2 M * lpNorm v 2 M := by
      rw [← hnorm, lpNorm_eq_integral_norm_rpow_toReal (by norm_num) ENNReal.ofNat_ne_top
        hU.aestronglyMeasurable, lpNorm_eq_integral_norm_rpow_toReal (by norm_num)
          ENNReal.ofNat_ne_top hv₂.aestronglyMeasurable]
      simpa only [ENNReal.toReal_ofNat, one_div] using hp
    have hin : Integrable (fun p ↦ W z * (‖(u ∘ e) p‖ * ‖v p‖)) M :=
      (hU.norm.integrable_mul hv₂.norm).const_mul _
    calc
      _ ≤ ∫ p, W z * (‖(u ∘ e) p‖ * ‖v p‖) ∂M := by
        apply integral_mono hz.norm hin
        intro p
        simp only [F, highPhysicalMidpointKernel, norm_mul, Complex.norm_conj, Function.comp_apply, e]
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right (hb _ _ _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ _ := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left ho (hW₀ z)
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [integral_prod (fun p ↦ ‖F p‖) hi.norm, mul_assoc, ← integral_mul_const]
  exact integral_mono_ae hi.norm.integral_prod_left (hW.mul_const _)
    (hi.prod_right_ae.mono hbound)

/-- The separated gap is twice the physical frequency. Dividing by it gives
one copy of the test from the difference of the two principal evolutions.
The potential has a uniform inverse-square loss at the actual logarithmic
threshold. -/
theorem high_separated_log_gap_principal
    {a δ h t lam k V : ℝ} {Q : ℂ}
    (ha : 0 < a) (hH : 0 < h * Real.exp (-δ * t))
    (hH₁ : h * Real.exp (-δ * t) < 1)
    (hs : Q ≠ 0 → 10 * (Real.log (1 / (h * Real.exp (-δ * t))) / a) < k)
    (hl : Q ≠ 0 → lam ≠ 0) :
    let N := Real.log (1 / (h * Real.exp (-δ * t))) / a
    let b := Q / (2 * (lam : ℂ))
    b * (lam : ℂ) + (lam : ℂ) * b = Q ∧
      ‖b * ((lam : ℂ) * ((V / (2 * k ^ 2) : ℝ) : ℂ))‖ ≤
        (‖Q‖ * (|V| / 4)) * (10 * N)⁻¹ ^ 2 := by
  intro N b
  have hN : 0 < N := div_pos (Real.log_pos ((lt_div_iff₀ hH).mpr (by simpa using hH₁))) ha
  have hN₁ : 0 < 10 * N := mul_pos (by norm_num) hN
  by_cases hQ : Q = 0
  · simp [b, hQ]
  have hl' : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hl hQ)
  have he : b * (lam : ℂ) = Q / 2 := by
    dsimp only [b]
    field_simp
  have hcomm : (lam : ℂ) * b = Q / 2 := by rwa [mul_comm]
  constructor
  · rw [he, hcomm]
    ring
  · rw [← mul_assoc, he, norm_mul, norm_div, Complex.norm_ofNat]
    have hk := norm_high_signed_potential_coefficient_le (V := V) hN₁ (hs hQ).le
    calc
      ‖Q‖ / 2 * ‖((V / (2 * k ^ 2) : ℝ) : ℂ)‖ ≤
          ‖Q‖ / 2 * ((|V| / 2) * (10 * N)⁻¹ ^ 2) :=
        mul_le_mul_of_nonneg_left hk (div_nonneg (norm_nonneg _) (by norm_num))
      _ = _ := by ring

/-- An inverse-order midpoint amplitude gains a negative Fourier weight
on either slot, with the first shift moment as its only additional cost. -/
theorem norm_integral_high_physical_midpoint_neg_one_le
    {P : Type*} [MeasurableSpace P] {σ : Measure P} [SFinite σ]
    {τ : Measure ℝ} [SFinite τ] {s : P → Space} {W : P → ℝ}
    {q : ℝ → P → Space → ℂ} {u v : FT → ℂ}
    (hs : Measurable s) (hq : Measurable (fun p : ℝ × P × Space ↦ q p.1 p.2.1 p.2.2))
    (hW : Integrable (fun z ↦ W z * (2 * J (s z))) σ)
    (hb : ∀ t z x, ‖q t z x‖ ≤ W z * J x ^ (-1 : ℝ))
    (hu : Measurable u) (hv : Measurable v)
    (hu₂ : MemLp u 2 (τ.prod volume)) (hv₂ : MemLp v 2 (τ.prod volume)) (left : Bool) :
    let U := if left then spatialFourierWeight (-1) u else u
    let V := if left then v else spatialFourierWeight (-1) v
    ‖∫ p, highPhysicalMidpointKernel s q u v p ∂(σ.prod (τ.prod volume))‖ ≤
      (∫ z, W z * (2 * J (s z)) ∂σ) * lpNorm U 2 (τ.prod volume) * lpNorm V 2 (τ.prod volume) := by
  intro U V
  let a (z : P) (x : Space) :=
    J (if left then x - (1 / 2 : ℝ) • s z else x + (1 / 2 : ℝ) • s z)
  let Q (t : ℝ) (z : P) (x : Space) := (a z x : ℂ) * q t z x
  have hJ := (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable
  have ha : Measurable (fun p : P × Space ↦ a p.1 p.2) := by
    cases left
    · exact hJ.comp (measurable_snd.add ((hs.comp measurable_fst).fun_const_smul _))
    · exact hJ.comp (measurable_snd.sub ((hs.comp measurable_fst).fun_const_smul _))
  have hQ : Measurable (fun p : ℝ × P × Space ↦ Q p.1 p.2.1 p.2.2) :=
    (Complex.continuous_ofReal.measurable.comp (ha.comp measurable_snd)).mul hq
  have hQb (t : ℝ) (z : P) (x : Space) : ‖Q t z x‖ ≤ W z * (2 * J (s z)) := by
    have hhalf (r : ℝ) (hr : |r| ≤ 1) : J (x + r • s z) ≤ (2 * J (s z)) * J x := by
      simpa only [Real.rpow_one, abs_one] using japaneseBracket_add_smul_rpow_le x (s z) hr 1
    have hA : a z x ≤ (2 * J (s z)) * J x := by
      cases left
      · exact hhalf (1 / 2) (by norm_num)
      · simpa only [a, ite_true, neg_smul, sub_eq_add_neg] using hhalf (-(1 / 2)) (by norm_num)
    change ‖(a z x : ℂ) * q t z x‖ ≤ _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (japaneseBracket_pos _).le]
    have hnonneg : 0 ≤ (2 * J (s z)) * J x := (japaneseBracket_pos _).le.trans hA
    refine (mul_le_mul hA (hb t z x) (norm_nonneg _) hnonneg).trans_eq ?_
    rw [Real.rpow_neg_one]
    field_simp [(japaneseBracket_pos x).ne']
  have hweight {w : FT → ℂ} (hw : Measurable w) : Measurable (spatialFourierWeight (-1) w) :=
    ((continuous_japaneseBracket_rpow (-1)).measurable.comp measurable_snd).smul hw
  have hUm : Measurable U := by cases left; exact hu; exact hweight hu
  have hVm : Measurable V := by cases left; exact hweight hv; exact hv
  have hU₂ : MemLp U 2 (τ.prod volume) := by
    cases left
    · exact hu₂
    · exact (memLp_spatialFourierWeight_of_nonpos (s := -1) (by norm_num) hu₂).1
  have hV₂ : MemLp V 2 (τ.prod volume) := by
    cases left
    · exact (memLp_spatialFourierWeight_of_nonpos (s := -1) (by norm_num) hv₂).1
    · exact hv₂
  have he : highPhysicalMidpointKernel s Q U V = highPhysicalMidpointKernel s q u v := by
    funext p
    have hminus : p.2.2 - (1 / 2 : ℝ) • s p.1 - (1 / 2 : ℝ) • s p.1 = p.2.2 - s p.1 := by
      module
    have hplus : p.2.2 - (1 / 2 : ℝ) • s p.1 + (1 / 2 : ℝ) • s p.1 = p.2.2 :=
      sub_add_cancel _ _
    cases left
    · simp only [highPhysicalMidpointKernel, Q, a, U, V, Bool.false_eq_true, ite_false,
        hplus, spatialFourierWeight, Real.rpow_neg_one, Complex.real_smul, map_mul,
        Complex.ofReal_inv, map_inv₀, Complex.conj_ofReal]
      field_simp [Complex.ofReal_ne_zero.mpr (japaneseBracket_pos p.2.2).ne']
    · simp only [highPhysicalMidpointKernel, Q, a, U, V, ite_true, hminus,
        spatialFourierWeight, Real.rpow_neg_one, Complex.real_smul, Complex.ofReal_inv]
      field_simp [Complex.ofReal_ne_zero.mpr (japaneseBracket_pos (p.2.2 - s p.1)).ne']
  rw [← he]
  exact norm_integral_high_physical_midpoint_le hs hQ hW hQb hUm hVm hU₂ hV₂

/-- Inverse-order shift errors vanish when either tested field escapes bounded
frequencies and the other remains bounded in joint L². -/
theorem tendsto_integral_high_physical_midpoint_neg_one
    {P : Type*} [MeasurableSpace P] {σ : Measure P} [SFinite σ]
    {τ : Measure ℝ} [SFinite τ] {s : P → Space} {W : P → ℝ}
    {q : ℕ → ℝ → P → Space → ℂ} {u v : ℕ → FT → ℂ} {B : ℝ}
    (hs : Measurable s) (hq : ∀ n, Measurable (fun p : ℝ × P × Space ↦ q n p.1 p.2.1 p.2.2))
    (hW : Integrable (fun z ↦ W z * (2 * J (s z))) σ)
    (hb : ∀ n t z x, ‖q n t z x‖ ≤ W z * J x ^ (-1 : ℝ))
    (hu : ∀ n, Measurable (u n)) (hv : ∀ n, Measurable (v n)) (left : Bool)
    (hesc : free_of_bounded_frequencies (τ.prod volume) (if left then u else v))
    (hmem : ∀ n, MemLp ((if left then v else u) n) 2 (τ.prod volume))
    (hB : ∀ n, lpNorm ((if left then v else u) n) 2 (τ.prod volume) ≤ B) :
    Tendsto (fun n ↦ ∫ p, highPhysicalMidpointKernel s (q n) (u n) (v n) p
      ∂(σ.prod (τ.prod volume))) atTop (𝓝 0) := by
  let M := τ.prod (volume : Measure Space)
  let C := ∫ z, W z * (2 * J (s z)) ∂σ
  have hC : 0 ≤ C := integral_nonneg fun z ↦ mul_nonneg
    (nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hb 0 0 z 0))
      (Real.rpow_pos_of_pos (japaneseBracket_pos _) _))
    (mul_nonneg (by norm_num) (japaneseBracket_pos _).le)
  have hlim := (free_of_bounded_frequencies_iff_tendsto_spatialFourierWeight
    (show (-1 : ℝ) < 0 by norm_num) hesc.1 hesc.2.1).mp hesc
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero (fun _ ↦ norm_nonneg _)
    (g := fun n ↦ C * (lpNorm (spatialFourierWeight (-1) ((if left then u else v) n)) 2 M * B))
    (fun n ↦ ?_) (by simpa only [zero_mul, mul_zero] using (hlim.mul_const B).const_mul C)
  have hU : MemLp (u n) 2 M := by cases left; exact hmem n; exact hesc.1 n
  have hV : MemLp (v n) 2 M := by cases left; exact hesc.1 n; exact hmem n
  refine (norm_integral_high_physical_midpoint_neg_one_le hs (hq n) hW (hb n) (hu n) (hv n)
    hU hV left).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  cases left
  · simp only [Bool.false_eq_true, ite_false]
    rw [mul_comm (lpNorm (u n) 2 M)]
    exact mul_le_mul_of_nonneg_left (hB n) lpNorm_nonneg
  · exact mul_le_mul_of_nonneg_left (hB n) lpNorm_nonneg

/-- Fubini for the mixed pairing of an ordered product. Absolute
integrability is tested on the composed midpoint kernel itself, so this
identity also applies to an order-one rate with an inverse-order test. -/
theorem integral_high_physical_ordered_pairing
    {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {q f : Space → Space → ℂ} {u v : Space → ℂ}
    (hi : Integrable (fun p : (Space × Space) × Space ↦
      weylComposeAmplitude q f p.1.1 p.1.2 (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2)) *
        u (p.2 - (p.1.1 + p.1.2)) * conj (v p.2)) ((μ.prod ν).prod volume)) :
    highCrossWeylPairing μ q (weylFourierOp ν f u) v =
      ∫ p : (Space × Space) × Space,
        weylComposeAmplitude q f p.1.1 p.1.2 (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2)) *
          u (p.2 - (p.1.1 + p.1.2)) * conj (v p.2) ∂((μ.prod ν).prod volume) := by
  let K (z w x : Space) := q z (x - (1 / 2 : ℝ) • z) *
    (f w (x - z - (1 / 2 : ℝ) • w) * u (x - z - w)) * conj (v x)
  have he (z w x : Space) : K z w x =
      weylComposeAmplitude q f z w (x - (1 / 2 : ℝ) • (z + w)) *
        u (x - (z + w)) * conj (v x) := by
    have h₁ : x - (1 / 2 : ℝ) • (z + w) + (1 / 2 : ℝ) • w = x - (1 / 2 : ℝ) • z := by
      rw [smul_add]
      module
    have h₂ : x - (1 / 2 : ℝ) • (z + w) - (1 / 2 : ℝ) • z =
        x - z - (1 / 2 : ℝ) • w := by
      rw [smul_add]
      module
    simp only [K, weylComposeAmplitude, h₁, h₂, sub_add_eq_sub_sub, mul_assoc]
  have hKi : Integrable (fun p : (Space × Space) × Space ↦ K p.1.1 p.1.2 p.2)
      ((μ.prod ν).prod volume) := hi.congr (.of_forall fun p ↦ (he p.1.1 p.1.2 p.2).symm)
  let E : Space × Space × Space ≃ᵐ (Space × Space) × Space := MeasurableEquiv.prodAssoc.symm
  have hE : MeasurePreserving E (μ.prod (ν.prod volume)) ((μ.prod ν).prod volume) :=
    (measurePreserving_prodAssoc μ ν volume).symm
  have hKp : Integrable (fun p : Space × Space × Space ↦ K p.1 p.2.1 p.2.2)
      (μ.prod (ν.prod volume)) := hE.integrable_comp_of_integrable hKi
  calc
    _ = ∫ z, ∫ x, ∫ w, K z w x ∂ν ∂volume ∂μ := by
      rw [highCrossWeylPairing]
      have hpair : Integrable (highCrossWeylKernel q (weylFourierOp ν f u) v)
          (μ.prod volume) := by
        have hp (p : Space × Space) :
            (∫ w, K p.1 w p.2 ∂ν) = highCrossWeylKernel q (weylFourierOp ν f u) v p := by
          simp only [K, highCrossWeylKernel, weylFourierOp, integral_const_mul, integral_mul_const]
        have hswap : MeasurePreserving (fun p : (Space × Space) × Space ↦ (p.1.1, p.2, p.1.2))
            ((μ.prod volume).prod ν) (μ.prod (ν.prod volume)) :=
          ((MeasurePreserving.id μ).prod (Measure.measurePreserving_swap (μ := volume) (ν := ν))).comp
            (measurePreserving_prodAssoc μ volume ν)
        have hprod : Integrable (fun p : (Space × Space) × Space ↦ K p.1.1 p.2 p.1.2)
            ((μ.prod volume).prod ν) := hswap.integrable_comp_of_integrable hKp
        exact hprod.integral_prod_left.congr (.of_forall hp)
      rw [integral_prod _ hpair]
      simp only [highCrossWeylKernel, weylFourierOp, K, integral_const_mul, integral_mul_const]
    _ = ∫ p : Space × Space × Space, K p.1 p.2.1 p.2.2 ∂(μ.prod (ν.prod volume)) := by
      rw [integral_prod _ hKp]
      apply integral_congr_ae
      filter_upwards [hKp.prod_right_ae] with z hz
      exact (integral_prod_symm _ hz).symm
    _ = ∫ p : (Space × Space) × Space, K p.1.1 p.1.2 p.2 ∂((μ.prod ν).prod volume) :=
      hE.integral_comp' (fun p : (Space × Space) × Space ↦ K p.1.1 p.1.2 p.2)
    _ = _ := integral_congr_ae (.of_forall fun p ↦ he p.1.1 p.1.2 p.2)

/-- The logarithmic threshold grows uniformly over positive time.
The inverse square on the separated support can use a single time-independent
majorant tending to zero, while the symbol still uses the full time scale. -/
theorem eventually_uniform_high_separated_log_inverse_square
    {a δ : ℝ} {h : ℕ → ℝ} (ha : 0 < a) (hδ : 0 ≤ δ)
    (hhpos : ∀ᶠ n in atTop, 0 < h n) (hh : Tendsto h atTop (𝓝 0)) :
    let N (n : ℕ) (t : ℝ) := Real.log (1 / (h n * Real.exp (-δ * t))) / a
    Tendsto (fun n ↦ (10 * N n 0)⁻¹ ^ (2 : ℕ)) atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, ∀ t ≥ 0, 0 < N n t ∧
      (10 * N n t)⁻¹ ^ (2 : ℕ) ≤ (10 * N n 0)⁻¹ ^ (2 : ℕ) := by
  intro N
  have ht : Tendsto h atTop (𝓝[>] (0 : ℝ)) := tendsto_nhdsWithin_iff.mpr ⟨hh, hhpos⟩
  have hlog : Tendsto (fun n ↦ Real.log (1 / h n) / a) atTop atTop := by
    simpa only [one_div, Function.comp_apply] using
      (Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp ht)).atTop_div_const ha
  have h₀ (n : ℕ) : N n 0 = Real.log (1 / h n) / a := by
    simp only [N, mul_zero, Real.exp_zero, mul_one]
  have hN₀ : Tendsto (fun n ↦ N n 0) atTop atTop := hlog.congr fun n ↦ (h₀ n).symm
  have h10 : Tendsto (fun n ↦ 10 * N n 0) atTop atTop :=
    hN₀.const_mul_atTop (by norm_num : (0 : ℝ) < 10)
  constructor
  · simpa only [Function.comp_apply, zero_pow (by decide : (2 : ℕ) ≠ 0)] using
      (tendsto_inv_atTop_zero.comp h10).pow 2
  · filter_upwards [hhpos, hN₀.eventually_gt_atTop 0] with n hn hn₀
    intro t ht
    have he : N n t = N n 0 + (δ * t) / a := by
      rw [h₀ n]
      simp only [N, one_div, Real.log_inv, Real.log_mul hn.ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
    have hNle : N n 0 ≤ N n t := by
      rw [he]
      exact le_add_of_nonneg_right (div_nonneg (mul_nonneg hδ ht) ha.le)
    refine ⟨hn₀.trans_le hNle, pow_le_pow_left₀ (inv_nonneg.mpr ?_) ?_ 2⟩
    · exact mul_nonneg (by norm_num) (hn₀.trans_le hNle).le
    · exact inv_anti₀ (mul_pos (by norm_num) hn₀)
        (mul_le_mul_of_nonneg_left hNle (by norm_num))

/-- Synthesis of the doubled free midpoint product for the actual gap
quotient. Separation is imposed at the time-dependent logarithmic scale. -/
theorem high_physical_log_gap_symbol
    {μ ν ρ : Measure Space} [SFinite μ] [SFinite ν]
    {q f Q : Space → Space → ℂ} {lam k : Space → Space → ℝ} {a δ h t : ℝ}
    (ha : 0 < a) (hH : 0 < h * Real.exp (-δ * t)) (hH₁ : h * Real.exp (-δ * t) < 1)
    (hs : ∀ y x, weylShiftSymbol ρ Q y x ≠ 0 →
      10 * (Real.log (1 / (h * Real.exp (-δ * t))) / a) < k y x)
    (hl : ∀ y x, weylShiftSymbol ρ Q y x ≠ 0 → lam y x ≠ 0)
    (hqr : ∀ y x, weylShiftSymbol μ q y x = weylShiftSymbol ρ Q y x / (2 * (lam y x : ℂ)))
    (hfr : ∀ y x, weylShiftSymbol ν f y x = (lam y x : ℂ)) (y x : Space) :
    weylPairShiftSymbol μ ν (fun z ξ ↦ 2 * (q z.1 ξ * f z.2 ξ)) y x =
      weylShiftSymbol ρ Q y x := by
  have he := (high_separated_log_gap_principal (V := 0) ha hH hH₁ (hs y x) (hl y x)).1
  have hscale : weylPairShiftSymbol μ ν (fun z x ↦ 2 * (q z.1 x * f z.2 x)) y x =
      2 * weylPairShiftSymbol μ ν (fun z x ↦ q z.1 x * f z.2 x) y x := by
    simp only [weylPairShiftSymbol, mul_left_comm (radianPhase y _), integral_const_mul]
  rw [hscale, low_weyl_pair_zero_order_symbol, hqr, hfr]
  calc
    _ = weylShiftSymbol ρ Q y x / (2 * (lam y x : ℂ)) * (lam y x : ℂ) +
        (lam y x : ℂ) * (weylShiftSymbol ρ Q y x / (2 * (lam y x : ℂ))) := by ring
    _ = _ := he

/-- Synthesis of the actual principal potential uses the same gap quotient.
Its Fourier amplitude is the slow test divided by two and multiplied by
the inverse-square potential coefficient. -/
theorem high_physical_log_potential_symbol
    {μ ν : Measure Space} [SFinite μ] [SFinite ν]
    {q p Q : Space → Space → ℂ} {lam k : Space → Space → ℝ} {N V : ℝ}
    (hs : ∀ y x, Q y x ≠ 0 → 10 * N ≤ k y x)
    (hlam : ∀ y x, 10 * N ≤ k y x → lam y x ≠ 0)
    (hq : ∀ y x, weylShiftSymbol μ q y x = Q y x / (2 * (lam y x : ℂ)))
    (hp : ∀ y x, 10 * N ≤ k y x → weylShiftSymbol ν p y x =
      (lam y x : ℂ) * ((V / (2 * k y x ^ 2) : ℝ) : ℂ))
    (hk : ∀ x, ContDiff ℝ 8 (fun y ↦ k y x)) (hk₀ : ∀ y x, k y x ≠ 0)
    (hQ : ∀ x, ContDiff ℝ 8 (fun y ↦ Q y x))
    (hQs : ∀ x, HasCompactSupport (fun y ↦ Q y x)) (y x : Space) :
    weylPairShiftSymbol μ ν (fun z ξ ↦ q z.1 ξ * p z.2 ξ) y x =
      weylShiftSymbol radianShiftMeasure (highCrossPotentialAmplitude k (fun v ξ ↦ Q v ξ / 2) V) y x := by
  apply high_cross_potential_product_symbol_eq (eta := 10) (N := N)
    (Q := fun v ξ ↦ Q v ξ / 2) _ hlam _ hp hk hk₀ (fun ξ ↦ (hQ ξ).div_const _) _
  · exact fun v ξ hv ↦ hs v ξ fun h ↦ hv (by rw [h, zero_div])
  · intro v ξ
    rw [hq, div_div]
  · intro ξ
    have he : (fun y ↦ Q y ξ / 2) = (fun y ↦ Q y ξ) * (fun _ : Space ↦ (2 : ℂ)⁻¹) := by
      funext y
      exact div_eq_mul_inv _ _
    rw [he]
    exact (hQs ξ).mul_right

/-- The free principal contribution of the two opposite physical
evolutions quantizes the original observable on untruncated spatial L².
The quotient relation is imposed on the synthesized symbols. -/
theorem ae_high_physical_log_gap_principal
    {μ ν ρ : Measure Space} [SFinite μ] [SFinite ν] [SFinite ρ]
    {q f Q : Space → Space → ℂ} {lam k : Space → Space → ℝ} {a δ h t : ℝ}
    {W : Space × Space → ℝ} {A : Space → ℝ}
    (ha : 0 < a) (hH : 0 < h * Real.exp (-δ * t)) (hH₁ : h * Real.exp (-δ * t) < 1)
    (hq : Measurable (Function.uncurry q)) (hf : Measurable (Function.uncurry f))
    (hQ : Measurable (Function.uncurry Q))
    (hWm : Measurable W) (hW : Integrable W (μ.prod ν)) (hA : Integrable A ρ)
    (hb : ∀ z x, ‖2 * (q z.1 x * f z.2 x)‖ ≤ W z)
    (hB : ∀ z x, ‖Q z x‖ ≤ A z)
    (hs : ∀ y x, weylShiftSymbol ρ Q y x ≠ 0 →
      10 * (Real.log (1 / (h * Real.exp (-δ * t))) / a) < k y x)
    (hl : ∀ y x, weylShiftSymbol ρ Q y x ≠ 0 → lam y x ≠ 0)
    (hqr : ∀ y x, weylShiftSymbol μ q y x = weylShiftSymbol ρ Q y x / (2 * (lam y x : ℂ)))
    (hfr : ∀ y x, weylShiftSymbol ν f y x = (lam y x : ℂ))
    {u : Space → ℂ} (hu : Measurable u) (hu₂ : MemLp u 2 volume) :
    weylPairIntegral μ ν (fun z x ↦ 2 * (q z.1 x * f z.2 x)) u =ᵐ[volume]
      weylFourierOp ρ Q u := by
  have hm : Measurable (Function.uncurry (fun (z : Space × Space) x ↦ 2 * (q z.1 x * f z.2 x))) :=
    measurable_const.mul ((hq.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hf.comp (measurable_fst.snd.prodMk measurable_snd)))
  exact ae_high_signed_pair_eq_weyl_of_radian_symbols_eq hm hQ hWm hW hA hb hB
    (high_physical_log_gap_symbol ha hH hH₁ hs hl hqr hfr) hu hu₂

/-- Fubini identifies the joint midpoint current with the time integral
of its spatial pairings. The same statement applies to the net shift of
an ordered product. -/
theorem integral_high_physical_midpoint_eq_iterated
    {P : Type*} [MeasurableSpace P] {σ : Measure P} [SFinite σ]
    {τ : Measure ℝ} [SFinite τ] {s : P → Space}
    {q : ℝ → P → Space → ℂ} {u v : FT → ℂ}
    (hi : Integrable (highPhysicalMidpointKernel s q u v) (σ.prod (τ.prod volume))) :
    let K (t : ℝ) (p : P × Space) := highPhysicalMidpointKernel s q u v (p.1, t, p.2)
    (∀ᵐ t ∂τ, Integrable (K t) (σ.prod volume)) ∧
      Integrable (fun t ↦ ∫ p, K t p ∂(σ.prod volume)) τ ∧
      (∫ p, highPhysicalMidpointKernel s q u v p ∂(σ.prod (τ.prod volume))) =
        ∫ t, ∫ p, K t p ∂(σ.prod volume) ∂τ := by
  intro K
  let e : ℝ × P × Space ≃ᵐ P × ℝ × Space :=
    (MeasurableEquiv.prodAssoc.symm.trans
      (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl Space))).trans MeasurableEquiv.prodAssoc
  have hswap : MeasurePreserving e (τ.prod (σ.prod volume)) (σ.prod (τ.prod volume)) :=
    (((measurePreserving_prodAssoc τ σ volume).symm.trans
      ((Measure.measurePreserving_swap (μ := τ) (ν := σ)).prod (MeasurePreserving.id volume))).trans
      (measurePreserving_prodAssoc σ τ volume))
  have hk : Integrable (Function.uncurry K) (τ.prod (σ.prod volume)) :=
    hswap.integrable_comp_of_integrable hi
  refine ⟨hk.prod_right_ae, hk.integral_prod_left, ?_⟩
  rw [← hswap.integral_comp' (highPhysicalMidpointKernel s q u v)]
  exact integral_prod (Function.uncurry K) hk

/-- The actual displacement and velocity slice rates pass to the two
free-coordinate derivatives, including the common drift, potential,
metric rate, damping and forcing. -/
theorem ae_hasDerivAt_high_physical_signed_slice
    {μ : Measure Space} {z₁ z₂ : ℝ → Space → ℂ}
    {F D P : Space → Space → ℂ} {t c : ℝ} {R F₁ F₂ : Space → ℂ}
    (hd₁ : ∀ x, DifferentiableAt ℝ (fun s ↦ z₁ s x) t)
    (hd₂ : ∀ x, DifferentiableAt ℝ (fun s ↦ z₂ s x) t)
    (he₁ : ∀ᵐ x ∂(volume : Measure Space), deriv (fun s ↦ z₁ s x) t =
      weylFourierOp μ F (z₂ t) x - Complex.I * weylFourierOp μ D (z₁ t) x + R x + F₁ x)
    (he₂ : ∀ᵐ x ∂(volume : Measure Space), deriv (fun s ↦ z₂ s x) t =
      -weylFourierOp μ F (z₁ t) x - 2 * weylFourierOp μ P (z₁ t) x -
        Complex.I * weylFourierOp μ D (z₂ t) x - (2 * (c : ℂ)) * z₂ t x + F₂ x)
    (hF₁ : ∀ᵐ x ∂(volume : Measure Space),
      Integrable (fun z ↦ F z (x - (1 / 2 : ℝ) • z) * z₁ t (x - z)) μ)
    (hF₂ : ∀ᵐ x ∂(volume : Measure Space),
      Integrable (fun z ↦ F z (x - (1 / 2 : ℝ) • z) * z₂ t (x - z)) μ)
    (hD₁ : ∀ᵐ x ∂(volume : Measure Space),
      Integrable (fun z ↦ D z (x - (1 / 2 : ℝ) • z) * z₁ t (x - z)) μ)
    (hD₂ : ∀ᵐ x ∂(volume : Measure Space),
      Integrable (fun z ↦ D z (x - (1 / 2 : ℝ) • z) * z₂ t (x - z)) μ)
    (other : Bool) :
    let sign := if other then highSignPlus else highSignMinus
    let Y (x : Space) := sign (z₁ t x) (z₂ t x)
    let W (x : Space) := (if other then highSignMinus else highSignPlus) (z₁ t x) (z₂ t x)
    let L (x : Space) := (1 / 2 : ℂ) * R x - (c : ℂ) * (Y x - W x) + sign (F₁ x) (F₂ x)
    ∀ᵐ x ∂(volume : Measure Space),
      HasDerivAt (fun s ↦ sign (z₁ s x) (z₂ s x)) (highCrossRadianRate μ F D P other Y W L x) t := by
  intro sign Y W L
  filter_upwards [he₁, he₂, hF₁, hF₂, hD₁, hD₂] with x hx₁ hx₂ hf₁ hf₂ hd₁' hd₂'
  have hr := high_separated_radian_rate_of_physical_rows F D P (z₁ t, z₂ t) R F₁ F₂ c x
    hf₁ hf₂ hd₁' hd₂' other
  change sign (weylFourierOp μ F (z₂ t) x - Complex.I * weylFourierOp μ D (z₁ t) x +
      R x + F₁ x)
    (-weylFourierOp μ F (z₁ t) x - 2 * weylFourierOp μ P (z₁ t) x -
      Complex.I * weylFourierOp μ D (z₂ t) x - (2 * (c : ℂ)) * z₂ t x + F₂ x) = _ at hr
  change _ = highCrossRadianRate μ F D P other Y W L x at hr
  rw [← hr, ← hx₁, ← hx₂]
  cases other
  · exact (((hd₁ x).hasDerivAt.add ((hd₂ x).hasDerivAt.const_mul Complex.I)).const_mul (1 / 2 : ℂ))
  · exact (((hd₁ x).hasDerivAt.sub ((hd₂ x).hasDerivAt.const_mul Complex.I)).const_mul (1 / 2 : ℂ))

/-- The uncut physical mixed current separates the signed dispersion sum,
the common drift difference, the two potential insertions, and the two
lower or forcing outputs. Here `v` is the plus row and `u` the minus row. -/
theorem integral_high_physical_signed_difference_eq_zero
    {μ : Measure Space} [SFinite μ] {a₀ a b b₀ B : ℝ} {χ : ℝ → ℝ}
    {q qt : ℝ → Space → Space → ℂ} {A : ℝ → L² →L[ℂ] L²}
    {u v f g Lu Lv : FT → ℂ} {ν : Measure Space} {F D P : ℝ → Space → Space → ℂ}
    (hB : 0 ≤ B) (hχc : Continuous χ) (hχ₀ : χ 0 = 1)
    (hχ : ∀ t, χ t ∈ Icc (0 : ℝ) 1) (hχz : ∀ t ≥ B, χ t = 0)
    (hab : a ≤ b) (ha : a₀ < a) (hb : b < b₀)
    (hA : ContDiff ℝ 1 A) (hAs : tsupport A ⊆ Ioo a b)
    (hOp : ∀ t w, A t w =ᵐ[volume] weylFourierOp μ (q t) w)
    (hOpt : ∀ t w, deriv A t w =ᵐ[volume] weylFourierOp μ (qt t) w)
    (hq : ∀ t ∉ Ioo a b, q t = 0) (hqt : ∀ t ∉ Ioo a b, qt t = 0)
    (hum : Measurable u) (hvm : Measurable v) (hfm : Measurable f) (hgm : Measurable g)
    (hu : MemLp u 2 (((volume : Measure ℝ).restrict (Ioo a₀ b₀)).prod volume))
    (hv : MemLp v 2 (((volume : Measure ℝ).restrict (Ioo a₀ b₀)).prod volume))
    (hf : MemLp (fun p : FT ↦ (J p.2)⁻¹ • f p) 2
      (((volume : Measure ℝ).restrict (Ioo a₀ b₀)).prod volume))
    (hg : MemLp (fun p : FT ↦ (J p.2)⁻¹ • g p) 2
      (((volume : Measure ℝ).restrict (Ioo a₀ b₀)).prod volume))
    (hdu : ∀ x t, t ∈ Ioo a₀ b₀ → DifferentiableAt ℝ (fun s ↦ u (s, x)) t)
    (hdv : ∀ x t, t ∈ Ioo a₀ b₀ → DifferentiableAt ℝ (fun s ↦ v (s, x)) t)
    (heu : ∀ t ∈ Ioo a₀ b₀, ∀ᵐ x ∂(volume : Measure Space),
      deriv (fun s ↦ u (s, x)) t = f (t, x))
    (hev : ∀ t ∈ Ioo a₀ b₀, ∀ᵐ x ∂(volume : Measure Space),
      deriv (fun s ↦ v (s, x)) t = g (t, x))
    (hfr : ∀ p : FT, f p = highCrossRadianRate ν (F p.1) (D p.1) (P p.1) false
      (fun x ↦ u (p.1, x)) (fun x ↦ v (p.1, x)) (fun x ↦ Lu (p.1, x)) p.2)
    (hgr : ∀ p : FT, g p = highCrossRadianRate ν (F p.1) (D p.1) (P p.1) true
      (fun x ↦ v (p.1, x)) (fun x ↦ u (p.1, x)) (fun x ↦ Lv (p.1, x)) p.2) :
    let σ := μ.prod ((volume : Measure ℝ).prod (volume : Measure Space))
    let Fv := fun p : FT ↦ weylFourierOp ν (F p.1) (fun x ↦ v (p.1, x)) p.2
    let Fu := fun p : FT ↦ weylFourierOp ν (F p.1) (fun x ↦ u (p.1, x)) p.2
    let Dv := fun p : FT ↦ weylFourierOp ν (D p.1) (fun x ↦ v (p.1, x)) p.2
    let Du := fun p : FT ↦ weylFourierOp ν (D p.1) (fun x ↦ u (p.1, x)) p.2
    let Pw := fun p : FT ↦ weylFourierOp ν (P p.1) (fun x ↦ v (p.1, x) + u (p.1, x)) p.2
    let K := highPhysicalMidpointKernel id q
    let T := highPhysicalMidpointKernel id qt v u
    Integrable T σ →
    Integrable (K Fv u) σ → Integrable (K Pw u) σ → Integrable (K Dv u) σ → Integrable (K Lv u) σ →
    Integrable (K v Fu) σ → Integrable (K v Pw) σ → Integrable (K v Du) σ → Integrable (K v Lu) σ →
    (∫ p, T p ∂σ) +
      Complex.I * ((∫ p, K Fv u p ∂σ) + (∫ p, K v Fu p ∂σ) +
        ((∫ p, K v Du p ∂σ) - (∫ p, K Dv u p ∂σ)) +
        ((∫ p, K Pw u p ∂σ) + (∫ p, K v Pw p ∂σ))) +
      (∫ p, K Lv u p ∂σ) + (∫ p, K v Lu p ∂σ) = 0 := by
  intro σ Fv Fu Dv Du Pw K T hT hFv hPv hDv hLv hFu hPu hDu hLu
  let R (p : Space × FT) := Complex.I * (K Fv u p + K Pw u p - K Dv u p) + K Lv u p
  let L (p : Space × FT) := Complex.I * (K v Fu p + K v Pw p + K v Du p) + K v Lu p
  have hright : K g u = R := by
    funext p
    rw [show K g u p = highPhysicalMidpointKernel id q g u p from rfl]
    simp only [R, K, highPhysicalMidpointKernel, id_eq]
    rw [hgr]
    simp only [highCrossRadianRate, ite_true, Fv, Pw, Dv]
    ring
  have hleft : K v f = L := by
    funext p
    rw [show K v f p = highPhysicalMidpointKernel id q v f p from rfl]
    simp only [L, K, highPhysicalMidpointKernel, id_eq]
    rw [hfr]
    have he (t : ℝ) : (fun x ↦ u (t, x) + v (t, x)) = (fun x ↦ v (t, x) + u (t, x)) :=
      funext fun _ ↦ add_comm _ _
    simp only [highCrossRadianRate, Bool.false_eq_true, ite_false, he, Fu, Du, Pw,
      map_add, map_sub, map_neg, map_mul, Complex.conj_I]
    ring
  have hiR : Integrable R σ := (((hFv.add hPv).sub hDv).const_mul _).add hLv
  have hiL : Integrable L σ := (((hFu.add hPu).add hDu).const_mul _).add hLu
  have hcR : Integrable (K g u) σ := hright.symm ▸ hiR
  have hcL : Integrable (K v f) σ := hleft.symm ▸ hiL
  have hzero := integral_high_physical_midpoint_current_eq_zero hB hχc hχ₀ hχ hχz
    hab ha hb hA hAs hOp hOpt hq hqt hum hvm hfm hgm hu hv hf hg hdu hdv heu hev hT hcR hcL
  change (∫ p, T p ∂σ) + (∫ p, K g u p ∂σ) + (∫ p, K v f p ∂σ) = 0 at hzero
  rw [hright, hleft] at hzero
  have hR : (∫ p, R p ∂σ) =
      Complex.I * ((∫ p, K Fv u p ∂σ) + (∫ p, K Pw u p ∂σ) - (∫ p, K Dv u p ∂σ)) +
        (∫ p, K Lv u p ∂σ) := by
    change (∫ p, (fun p ↦ Complex.I * ((K Fv u + K Pw u - K Dv u) p)) p + K Lv u p ∂σ) = _
    rw [integral_add (((hFv.add hPv).sub hDv).const_mul _) hLv, integral_const_mul]
    have he := (integral_sub (hFv.add hPv) hDv).trans
      (congrArg (fun x : ℂ ↦ x - ∫ p, K Dv u p ∂σ) (integral_add hFv hPv))
    exact congrArg (fun x : ℂ ↦ Complex.I * x + ∫ p, K Lv u p ∂σ) he
  have hL : (∫ p, L p ∂σ) =
      Complex.I * ((∫ p, K v Fu p ∂σ) + (∫ p, K v Pw p ∂σ) + (∫ p, K v Du p ∂σ)) +
        (∫ p, K v Lu p ∂σ) := by
    change (∫ p, (fun p ↦ Complex.I * ((K v Fu + K v Pw + K v Du) p)) p + K v Lu p ∂σ) = _
    rw [integral_add (((hFu.add hPu).add hDu).const_mul _) hLu, integral_const_mul]
    have he := (integral_add (hFu.add hPu) hDu).trans
      (congrArg (fun x : ℂ ↦ x + ∫ p, K v Du p ∂σ) (integral_add hFu hPu))
    exact congrArg (fun x : ℂ ↦ Complex.I * x + ∫ p, K v Lu p ∂σ) he
  rw [hR, hL] at hzero
  linear_combination hzero

/-- For the common drift the two midpoint principal products cancel.
For the two opposite free rates they add. This identity retains both
ordered composition errors explicitly. -/
theorem high_physical_mixed_ordered_sum_difference
    (q f : Space → Space → ℂ) (z w x : Space) :
    weylComposeAmplitude q f z w x + weylComposeAmplitude f q w z x =
      2 * (q z x * f w x) + highCrossCompositionError false q f (z, w) x +
        highCrossCompositionError true q f (z, w) x ∧
    weylComposeAmplitude f q w z x - weylComposeAmplitude q f z w x =
      highCrossCompositionError true q f (z, w) x -
        highCrossCompositionError false q f (z, w) x := by
  simp only [highCrossCompositionError, Bool.false_eq_true, ite_false, ite_true]
  constructor <;> ring

/-- The ordered product of the test with an input-side physical generator,
in joint midpoint coordinates. -/
theorem integral_high_physical_input_ordered
    {μ ν : Measure Space} [SFinite μ] [SFinite ν] {τ : Measure ℝ} [SFinite τ]
    {q F : ℝ → Space → Space → ℂ} {u v : FT → ℂ} :
    let G (p : FT) := weylFourierOp ν (F p.1) (fun x ↦ u (p.1, x)) p.2
    let s (z : Space × Space) := z.1 + z.2
    let a (t : ℝ) (z : Space × Space) (x : Space) := weylComposeAmplitude (q t) (F t) z.1 z.2 x
    Integrable (highPhysicalMidpointKernel id q G v) (μ.prod (τ.prod volume)) →
    Integrable (highPhysicalMidpointKernel s a u v) ((μ.prod ν).prod (τ.prod volume)) →
    (∫ p, highPhysicalMidpointKernel id q G v p ∂(μ.prod (τ.prod volume))) =
      ∫ p, highPhysicalMidpointKernel s a u v p ∂((μ.prod ν).prod (τ.prod volume)) := by
  intro G s a hq hF
  obtain ⟨_, _, he⟩ := integral_high_physical_midpoint_eq_iterated hq
  obtain ⟨hi, _, hf⟩ := integral_high_physical_midpoint_eq_iterated hF
  rw [he, hf]
  apply integral_congr_ae
  filter_upwards [hi] with t ht
  exact integral_high_physical_ordered_pairing (q := q t) (f := F t)
    (u := fun x ↦ u (t, x)) (v := fun x ↦ v (t, x)) ht

/-- A real output-side generator moves across the pairing, with its shift
listed after the shift of the test. Thus the product has the same shift
measure as the input-side ordered product. -/
theorem integral_high_physical_output_ordered
    {μ ν : Measure Space} [SFinite μ] [SFinite ν] {τ : Measure ℝ} [SFinite τ]
    {q F : ℝ → Space → Space → ℂ} {u v : FT → ℂ}
    (hν : ν.map (fun z : Space ↦ -z) = ν)
    (hF : ∀ t z x, conj (F t (-z) x) = F t z x) :
    let G (p : FT) := weylFourierOp ν (F p.1) (fun x ↦ v (p.1, x)) p.2
    let S (p : FT) := weylFourierOp μ (q p.1) (fun x ↦ u (p.1, x)) p.2
    let s (z : Space × Space) := z.1 + z.2
    let a (t : ℝ) (z : Space × Space) (x : Space) := weylComposeAmplitude (F t) (q t) z.2 z.1 x
    Integrable (highPhysicalMidpointKernel id q u G) (μ.prod (τ.prod volume)) →
    Integrable (highPhysicalMidpointKernel id F S v) (ν.prod (τ.prod volume)) →
    Integrable (highPhysicalMidpointKernel s a u v) ((μ.prod ν).prod (τ.prod volume)) →
    (∫ p, highPhysicalMidpointKernel id q u G p ∂(μ.prod (τ.prod volume))) =
      ∫ p, highPhysicalMidpointKernel s a u v p ∂((μ.prod ν).prod (τ.prod volume)) := by
  intro G S s a hq hA hi
  obtain ⟨hq', _, he⟩ := integral_high_physical_midpoint_eq_iterated hq
  obtain ⟨hA', _, _⟩ := integral_high_physical_midpoint_eq_iterated hA
  obtain ⟨hi', _, hf⟩ := integral_high_physical_midpoint_eq_iterated hi
  rw [he, hf]
  apply integral_congr_ae
  filter_upwards [hq', hA', hi'] with t ht hAt hit
  let U (x : Space) := u (t, x)
  let V (x : Space) := v (t, x)
  change highCrossWeylPairing μ (q t) U (weylFourierOp ν (F t) V) = _
  have hAq : Integrable (highCrossWeylKernel (F t) (weylFourierOp μ (q t) U) V)
      (ν.prod volume) := hAt
  have hqt : Integrable (highCrossWeylKernel (q t) U (weylFourierOp ν (F t) V))
      (μ.prod volume) := ht
  rw [high_cross_weyl_pairing_eq_integral hqt, integral_high_cross_move_real_generator hν (hF t) hAq,
    ← high_cross_weyl_pairing_eq_integral hAq]
  let K (p : (Space × Space) × Space) := highPhysicalMidpointKernel s a u v (p.1, t, p.2)
  let e : (Space × Space) × Space ≃ᵐ (Space × Space) × Space :=
    (MeasurableEquiv.prodComm (α := Space) (β := Space)).prodCongr (MeasurableEquiv.refl Space)
  have hswap : MeasurePreserving e ((ν.prod μ).prod volume) ((μ.prod ν).prod volume) :=
    (Measure.measurePreserving_swap (μ := ν) (ν := μ)).prod (MeasurePreserving.id volume)
  have hK (p : (Space × Space) × Space) : (K ∘ e) p =
      weylComposeAmplitude (F t) (q t) p.1.1 p.1.2 (p.2 - (1 / 2 : ℝ) • (p.1.1 + p.1.2)) *
        U (p.2 - (p.1.1 + p.1.2)) * conj (V p.2) := by
    change weylComposeAmplitude (F t) (q t) p.1.1 p.1.2
      (p.2 - (1 / 2 : ℝ) • (p.1.2 + p.1.1)) * U (p.2 - (p.1.2 + p.1.1)) * conj (V p.2) = _
    rw [add_comm p.1.2 p.1.1]
  have hKi := (hswap.integrable_comp_of_integrable hit).congr (.of_forall hK)
  rw [integral_high_physical_ordered_pairing hKi]
  exact (integral_congr_ae (.of_forall fun p ↦ (hK p).symm)).trans (hswap.integral_comp' K)

open private norm_cross_compose_sub_product_le from NLW.Scalar.HighCrossEvolution

/-- The ordered composition errors against the uncut fields vanish in
either ordering. The seventh moments control the net shift after the
first inverse spatial weight is moved onto a field. -/
theorem tendsto_integral_high_physical_ordered_error
    {μ ν : Measure Space} [SFinite μ] [SFinite ν] {τ : Measure ℝ} [SFinite τ]
    {q f : ℕ → ℝ → Space → Space → ℂ} {u v : ℕ → FT → ℂ} {C M : ℝ}
    (hq : ∀ n t, WeylAmplitudeBounds (q n t) (-1))
    (hf : ∀ n t, WeylAmplitudeBounds (f n t) 1)
    (hC : 0 ≤ C) (h₁ : ∀ n t, (hq n t).C₁ * (hf n t).C₀ ≤ C)
    (h₀ : ∀ n t, (hq n t).C₀ * (hf n t).C₁ ≤ C)
    (h₂ : ∀ n t, ((hq n t).C₂ * (hf n t).C₀ + (hq n t).C₀ * (hf n t).C₂) / 8 +
      (hq n t).C₁ * (hf n t).C₁ / 4 ≤ C)
    (hμ : Integrable (fun z : Space ↦ (2 * J z) ^ (7 : ℕ)) μ)
    (hν : Integrable (fun z : Space ↦ (2 * J z) ^ (7 : ℕ)) ν)
    (reverse : Bool)
    (hm : ∀ n, Measurable (fun p : ℝ × (Space × Space) × Space ↦
      highCrossCompositionError reverse (q n p.1) (f n p.1) p.2.1 p.2.2))
    (hUm : ∀ n, Measurable (u n)) (hVm : ∀ n, Measurable (v n))
    (left : Bool) (hesc : free_of_bounded_frequencies (τ.prod volume) (if left then u else v))
    (hmem : ∀ n, MemLp ((if left then v else u) n) 2 (τ.prod volume))
    (hM : ∀ n, lpNorm ((if left then v else u) n) 2 (τ.prod volume) ≤ M) :
    Tendsto (fun n ↦ ∫ p, highPhysicalMidpointKernel (fun z : Space × Space ↦ z.1 + z.2)
      (fun t ↦ highCrossCompositionError reverse (q n t) (f n t)) (u n) (v n) p
      ∂((μ.prod ν).prod (τ.prod volume))) atTop (𝓝 0) := by
  let W (z : Space) := 2 * J z
  let A (z : Space × Space) := (2 * C) * (W z.1 ^ (6 : ℕ) * W z.2 ^ (6 : ℕ))
  have hWm : Measurable W := lipschitzWith_japaneseBracket.continuous.measurable.const_mul _
  have hW₀ (z : Space) : 0 ≤ W z := mul_nonneg (by norm_num) (japaneseBracket_pos z).le
  have hAm : Measurable A := measurable_const.mul
    (((hWm.comp measurable_fst).pow_const 6).mul ((hWm.comp measurable_snd).pow_const 6))
  have hA₀ (z : Space × Space) : 0 ≤ A z :=
    mul_nonneg (mul_nonneg (by norm_num) hC)
      (mul_nonneg (pow_nonneg (hW₀ _) _) (pow_nonneg (hW₀ _) _))
  have hsum (z : Space × Space) : W (z.1 + z.2) ≤ W z.1 * W z.2 := by
    have h := japaneseBracket_add_le_mul z.1 z.2
    dsimp only [W]
    linarith only [h]
  have hdom (z : Space × Space) :
      A z * W (z.1 + z.2) ≤ (2 * C) * (W z.1 ^ (7 : ℕ) * W z.2 ^ (7 : ℕ)) :=
    (mul_le_mul_of_nonneg_left (hsum z) (hA₀ z)).trans_eq (by dsimp only [A]; ring)
  have hi : Integrable (fun z : Space × Space ↦ A z * W (z.1 + z.2)) (μ.prod ν) := by
    apply ((hμ.mul_prod hν).const_mul (2 * C)).mono'
      (hAm.mul (hWm.comp (measurable_fst.add measurable_snd))).aestronglyMeasurable
    exact .of_forall fun z ↦ (Real.norm_of_nonneg (mul_nonneg (hA₀ z) (hW₀ _))).trans_le (hdom z)
  have hB (n : ℕ) (t : ℝ) (z : Space × Space) (x : Space) :
      ‖highCrossCompositionError reverse (q n t) (f n t) z x‖ ≤ A z * J x ^ (-1 : ℝ) := by
    have h := norm_cross_compose_sub_product_le (hq n t) (hf n t) C hC
      (h₁ n t) (h₀ n t) (h₂ n t) z.1 z.2 x
    cases reverse
    · exact h.1
    · exact h.2
  exact tendsto_integral_high_physical_midpoint_neg_one (measurable_fst.add measurable_snd)
    hm hi hB hUm hVm left hesc hmem hM

/-- A paired amplitude and a single amplitude with equal synthesized symbols
give equal joint pairings on measurable L² fields. -/
theorem integral_high_physical_principal_synthesis
    {μ ν ρ : Measure Space} [SFinite μ] [SFinite ν] [SFinite ρ]
    {τ : Measure ℝ} [SFinite τ] {a : ℝ → Space × Space → Space → ℂ}
    {b : ℝ → Space → Space → ℂ} {W : Space × Space → ℝ} {B : Space → ℝ}
    {u v : FT → ℂ}
    (ha : Measurable (fun p : ℝ × (Space × Space) × Space ↦ a p.1 p.2.1 p.2.2))
    (hb : Measurable (fun p : ℝ × Space × Space ↦ b p.1 p.2.1 p.2.2))
    (hWm : Measurable W) (hW : Integrable W (μ.prod ν)) (hB : Integrable B ρ)
    (haB : ∀ t z x, ‖a t z x‖ ≤ W z) (hbB : ∀ t z x, ‖b t z x‖ ≤ B z)
    (he : ∀ t y x, weylPairShiftSymbol μ ν (a t) y x = weylShiftSymbol ρ (b t) y x)
    (hu : Measurable u) (hv : Measurable v)
    (hu₂ : MemLp u 2 (τ.prod volume)) (hv₂ : MemLp v 2 (τ.prod volume)) :
    (∫ p, highPhysicalMidpointKernel (fun z : Space × Space ↦ z.1 + z.2) a u v p
      ∂((μ.prod ν).prod (τ.prod volume))) =
      ∫ p, highPhysicalMidpointKernel id b u v p ∂(ρ.prod (τ.prod volume)) := by
  let s (z : Space × Space) := z.1 + z.2
  have H₁ : Integrable (highPhysicalMidpointKernel s a u v) ((μ.prod ν).prod (τ.prod volume)) :=
    integrable_high_separated_shift_kernel (measurable_fst.add measurable_snd) ha hW haB hu hv hu₂ hv₂
  have H₂ : Integrable (highPhysicalMidpointKernel id b u v) (ρ.prod (τ.prod volume)) :=
    integrable_high_separated_shift_kernel measurable_id hb hB hbB hu hv hu₂ hv₂
  obtain ⟨h₁, _, he₁⟩ := integral_high_physical_midpoint_eq_iterated H₁
  obtain ⟨h₂, _, he₂⟩ := integral_high_physical_midpoint_eq_iterated H₂
  rw [he₁, he₂]
  apply integral_congr_ae
  have hs : ∀ᵐ t ∂τ, MemLp (fun x ↦ u (t, x)) 2 (volume : Measure Space) := by
    have hi := hu₂.integrable_norm_pow (show (2 : ℕ) ≠ 0 by decide)
    filter_upwards [hi.prod_right_ae] with t ht
    exact (memLp_two_iff_integrable_sq_norm
      (hu.comp measurable_prodMk_left).aestronglyMeasurable).mpr ht
  filter_upwards [h₁, h₂, hs] with t ht₁ ht₂ ht
  let U (x : Space) := u (t, x)
  let V (x : Space) := v (t, x)
  have hleft : (∫ p : (Space × Space) × Space, highPhysicalMidpointKernel s a u v (p.1, t, p.2)
      ∂((μ.prod ν).prod volume)) =
      ∫ x, weylPairIntegral μ ν (a t) U x * conj (V x) := by
    rw [integral_prod_symm _ ht₁]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [highPhysicalMidpointKernel, weylPairIntegral, s, U, V, integral_mul_const]
  rw [hleft]
  change _ = highCrossWeylPairing ρ (b t) U V
  rw [high_cross_weyl_pairing_eq_integral
    (show Integrable (highCrossWeylKernel (b t) U V) (ρ.prod volume) from ht₂)]
  have hslice := ae_high_signed_pair_eq_weyl_of_radian_symbols_eq (a := a t) (b := b t)
    (ha.comp measurable_prodMk_left) (hb.comp measurable_prodMk_left) hWm hW hB
    (haB t) (hbB t) (he t) (hu.comp measurable_prodMk_left) ht
  exact integral_congr_ae (hslice.mono fun x hx ↦ congrArg (· * conj (V x)) hx)

/-- An order-zero amplitude with a scalar gain tending to zero has vanishing
joint pairings against uniformly bounded fields. -/
theorem tendsto_integral_high_physical_midpoint_small
    {P : Type*} [MeasurableSpace P] {σ : Measure P} [SFinite σ]
    {τ : Measure ℝ} [SFinite τ] {s : P → Space} {W : P → ℝ}
    {q : ℕ → ℝ → P → Space → ℂ} {u v : ℕ → FT → ℂ} {c : ℕ → ℝ} {U V : ℝ}
    (hs : Measurable s) (hq : ∀ n, Measurable (fun p : ℝ × P × Space ↦ q n p.1 p.2.1 p.2.2))
    (hW : Integrable W σ) (hW₀ : ∀ z, 0 ≤ W z)
    (hc₀ : ∀ n, 0 ≤ c n) (hc : Tendsto c atTop (𝓝 0))
    (hb : ∀ᶠ n in atTop, ∀ t z x, ‖q n t z x‖ ≤ c n * W z)
    (hu : ∀ n, Measurable (u n)) (hv : ∀ n, Measurable (v n))
    (hu₂ : ∀ n, MemLp (u n) 2 (τ.prod volume)) (hv₂ : ∀ n, MemLp (v n) 2 (τ.prod volume))
    (hU : ∀ n, lpNorm (u n) 2 (τ.prod volume) ≤ U)
    (hV : ∀ n, lpNorm (v n) 2 (τ.prod volume) ≤ V) :
    Tendsto (fun n ↦ ∫ p, highPhysicalMidpointKernel s (q n) (u n) (v n) p
      ∂(σ.prod (τ.prod volume))) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
    (g := fun n ↦ c n * (∫ z, W z ∂σ) * U * V) ?_
    (by simpa only [zero_mul] using ((hc.mul_const _).mul_const U).mul_const V)
  filter_upwards [hb] with n hn
  have hnW := norm_integral_high_physical_midpoint_le hs (hq n) (hW.const_mul (c n))
    hn (hu n) (hv n) (hu₂ n) (hv₂ n)
  rw [integral_const_mul] at hnW
  have h₀ : 0 ≤ c n * (∫ z, W z ∂σ) := mul_nonneg (hc₀ n) (integral_nonneg hW₀)
  exact hnW.trans (mul_le_mul (mul_le_mul_of_nonneg_left (hU n) h₀) (hV n)
    lpNorm_nonneg (mul_nonneg h₀ (lpNorm_nonneg.trans (hU n))))

/-- The actual inverse-square potential times the slow test has a shift
envelope with the uniform inverse-square logarithmic gain on positive time.
The relative magnitude condition and all symbol jets are evaluated at time
`t`, with the same time-dependent threshold used in the quotient. -/
theorem exists_high_physical_log_potential_envelope
    {K : Set Space} (hK : IsCompact K) {a δ : ℝ} {h : ℕ → ℝ}
    (ha : 0 < a) (hδ : 0 ≤ δ) (hhpos : ∀ᶠ n in atTop, 0 < h n) (hh : Tendsto h atTop (𝓝 0))
    {k : ℕ → ℝ → Space → Space → ℝ} {Q : ℕ → ℝ → Space → Space → ℂ}
    {V : ℕ → ℝ → ℝ} {B D M : ℝ} (hB : 0 ≤ B) (hD : 1 ≤ D) (hM : 0 ≤ M)
    (hV : ∀ n t, |V n t| ≤ M)
    (hk : ∀ n t ξ, ContDiff ℝ ∞ (fun y ↦ k n t y ξ))
    (hk₀ : ∀ n t y ξ, 0 < k n t y ξ)
    (hQ : ∀ n t ξ, ContDiff ℝ ∞ (fun y ↦ Q n t y ξ))
    (hs : ∀ n t ξ, tsupport (fun y ↦ Q n t y ξ) ⊆ K)
    (hQ₀ : ∀ n t, t ≤ 0 → Q n t = 0)
    (hkj : ∀ n t ξ i, 1 ≤ i → i ≤ 8 → ∀ y ∈ tsupport (fun x ↦ Q n t x ξ),
      ‖iteratedFDeriv ℝ i (fun x ↦ k n t x ξ) y‖ ≤ D * k n t y ξ)
    (hQj : ∀ n t ξ i, i ≤ 8 → ∀ y, ‖iteratedFDeriv ℝ i (fun x ↦ Q n t x ξ) y‖ ≤ B) :
    let N (n : ℕ) (t : ℝ) := Real.log (1 / (h n * Real.exp (-δ * t))) / a
    (∀ᶠ n in atTop, ∀ t > 0, ∀ ξ y, y ∈ tsupport (fun x ↦ Q n t x ξ) →
      10 * N n t < k n t y ξ) →
    ∃ W : Space → ℝ, Integrable W radianShiftMeasure ∧ (∀ z, 0 ≤ W z) ∧
      ∀ᶠ n in atTop, ∀ t z x, ‖highCrossPotentialAmplitude (k n t) (Q n t) (V n t) z x‖ ≤
        (10 * N n 0)⁻¹ ^ (2 : ℕ) * W z := by
  intro N hsep
  obtain ⟨W, hW₀, hWi, hW₂, hbound⟩ := exists_high_signed_potential_envelope_of_magnitude hK hD
  refine ⟨fun z ↦ M * B * W ((2 * Real.pi : ℝ)⁻¹ • z),
    (integrable_radian_shift_envelope hWi hW₂).1.const_mul (M * B),
    fun z ↦ mul_nonneg (mul_nonneg hM hB) (hW₀ _), ?_⟩
  filter_upwards [hsep, (eventually_uniform_high_separated_log_inverse_square ha hδ hhpos hh).2]
    with n hn hn'
  intro t z x
  by_cases ht : 0 < t
  · have hN := hn' t ht.le
    have h := hbound (B := B) (eta := 10) (N := N n t) (V := V n t) hB
      (mul_pos (by norm_num) hN.1) (hk n t) (hk₀ n t) (hQ n t) (hs n t)
      (fun ξ y hy ↦ (hn t ht ξ y hy).le) (hkj n t) (hQj n t) ((2 * Real.pi : ℝ)⁻¹ • z) x
    exact h.trans (mul_le_mul hN.2
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hV n t) hB) (hW₀ _))
      (mul_nonneg (mul_nonneg (abs_nonneg _) hB) (hW₀ _)) (sq_nonneg _))
  · have hz : highCrossPotentialAmplitude (k n t) (Q n t) (V n t) z x = 0 := by
      rw [hQ₀ n t (le_of_not_gt ht)]
      simp only [highCrossPotentialAmplitude, windowSpatialFourier, Pi.zero_apply, mul_zero]
      simp only [Real.fourier_eq', smul_zero, integral_zero]
    rw [hz, norm_zero]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg hM hB) (hW₀ _))

/-- The mixed physical current with both orderings expressed using the
net midpoint shift. The three generators are kept separate so that the
common drift and the two opposite dispersive evolutions have their correct
relative signs. -/
theorem integral_high_physical_ordered_signed_difference_eq_zero
    {μ : Measure Space} [SFinite μ] {a₀ a b b₀ B : ℝ} {χ : ℝ → ℝ}
    {q qt : ℝ → Space → Space → ℂ} {A : ℝ → L² →L[ℂ] L²}
    {u v f g Lu Lv : FT → ℂ} {ν : Measure Space} [SFinite ν] {F D P : ℝ → Space → Space → ℂ}
    (hB : 0 ≤ B) (hχc : Continuous χ) (hχ₀ : χ 0 = 1)
    (hχ : ∀ t, χ t ∈ Icc (0 : ℝ) 1) (hχz : ∀ t ≥ B, χ t = 0)
    (hab : a ≤ b) (ha : a₀ < a) (hb : b < b₀)
    (hA : ContDiff ℝ 1 A) (hAs : tsupport A ⊆ Ioo a b)
    (hOp : ∀ t w, A t w =ᵐ[volume] weylFourierOp μ (q t) w)
    (hOpt : ∀ t w, deriv A t w =ᵐ[volume] weylFourierOp μ (qt t) w)
    (hq : ∀ t ∉ Ioo a b, q t = 0) (hqt : ∀ t ∉ Ioo a b, qt t = 0)
    (hum : Measurable u) (hvm : Measurable v) (hfm : Measurable f) (hgm : Measurable g)
    (hu : MemLp u 2 (((volume : Measure ℝ).restrict (Ioo a₀ b₀)).prod volume))
    (hv : MemLp v 2 (((volume : Measure ℝ).restrict (Ioo a₀ b₀)).prod volume))
    (hf : MemLp (fun p : FT ↦ (J p.2)⁻¹ • f p) 2
      (((volume : Measure ℝ).restrict (Ioo a₀ b₀)).prod volume))
    (hg : MemLp (fun p : FT ↦ (J p.2)⁻¹ • g p) 2
      (((volume : Measure ℝ).restrict (Ioo a₀ b₀)).prod volume))
    (hdu : ∀ x t, t ∈ Ioo a₀ b₀ → DifferentiableAt ℝ (fun s ↦ u (s, x)) t)
    (hdv : ∀ x t, t ∈ Ioo a₀ b₀ → DifferentiableAt ℝ (fun s ↦ v (s, x)) t)
    (heu : ∀ t ∈ Ioo a₀ b₀, ∀ᵐ x ∂(volume : Measure Space),
      deriv (fun s ↦ u (s, x)) t = f (t, x))
    (hev : ∀ t ∈ Ioo a₀ b₀, ∀ᵐ x ∂(volume : Measure Space),
      deriv (fun s ↦ v (s, x)) t = g (t, x))
    (hfr : ∀ p : FT, f p = highCrossRadianRate ν (F p.1) (D p.1) (P p.1) false
      (fun x ↦ u (p.1, x)) (fun x ↦ v (p.1, x)) (fun x ↦ Lu (p.1, x)) p.2)
    (hgr : ∀ p : FT, g p = highCrossRadianRate ν (F p.1) (D p.1) (P p.1) true
      (fun x ↦ v (p.1, x)) (fun x ↦ u (p.1, x)) (fun x ↦ Lv (p.1, x)) p.2)
    (hν : ν.map (fun z : Space ↦ -z) = ν)
    (hF : ∀ t z x, conj (F t (-z) x) = F t z x)
    (hD : ∀ t z x, conj (D t (-z) x) = D t z x)
    (hP : ∀ t z x, conj (P t (-z) x) = P t z x) :
    let τ : Measure ℝ := volume
    let σ := μ.prod (τ.prod (volume : Measure Space))
    let σ₂ := (μ.prod ν).prod (τ.prod (volume : Measure Space))
    let w := fun p : FT ↦ v p + u p
    let act (G : ℝ → Space → Space → ℂ) (U : FT → ℂ) :=
      fun p : FT ↦ weylFourierOp ν (G p.1) (fun x ↦ U (p.1, x)) p.2
    let T := highPhysicalMidpointKernel id qt v u
    let L₁ := highPhysicalMidpointKernel id q Lv u
    let L₂ := highPhysicalMidpointKernel id q v Lu
    let K₁ (G : ℝ → Space → Space → ℂ) (U W : FT → ℂ) :=
      highPhysicalMidpointKernel (fun z : Space × Space ↦ z.1 + z.2)
        (fun t z x ↦ weylComposeAmplitude (q t) (G t) z.1 z.2 x) U W
    let K₂ (G : ℝ → Space → Space → ℂ) (U W : FT → ℂ) :=
      highPhysicalMidpointKernel (fun z : Space × Space ↦ z.1 + z.2)
        (fun t z x ↦ weylComposeAmplitude (G t) (q t) z.2 z.1 x) U W
    Integrable T σ → Integrable L₁ σ → Integrable L₂ σ →
    (∀ G ∈ ({F, D, P} : Set (ℝ → Space → Space → ℂ)), ∀ U ∈ ({u, v, w} : Set (FT → ℂ)),
      ∀ W ∈ ({u, v, w} : Set (FT → ℂ)),
        Integrable (highPhysicalMidpointKernel id q (act G U) W) σ ∧
        Integrable (highPhysicalMidpointKernel id q U (act G W)) σ ∧
        Integrable (highPhysicalMidpointKernel id G
          (fun p : FT ↦ weylFourierOp μ (q p.1) (fun x ↦ U (p.1, x)) p.2) W)
          (ν.prod (τ.prod volume)) ∧
        Integrable (K₁ G U W) σ₂ ∧ Integrable (K₂ G U W) σ₂) →
    (∫ p, T p ∂σ) + Complex.I *
      ((∫ p, K₁ F v u p ∂σ₂) + (∫ p, K₂ F v u p ∂σ₂) +
        ((∫ p, K₂ D v u p ∂σ₂) - (∫ p, K₁ D v u p ∂σ₂)) +
        ((∫ p, K₁ P w u p ∂σ₂) + (∫ p, K₂ P v w p ∂σ₂))) +
      (∫ p, L₁ p ∂σ) + (∫ p, L₂ p ∂σ) = 0 := by
  intro τ σ σ₂ w act T L₁ L₂ K₁ K₂ hT hL₁ hL₂ hI
  have hFmem : F ∈ ({F, D, P} : Set _) := by simp
  have hDmem : D ∈ ({F, D, P} : Set _) := by simp
  have hPmem : P ∈ ({F, D, P} : Set _) := by simp
  have humem : u ∈ ({u, v, w} : Set _) := by simp
  have hvmem : v ∈ ({u, v, w} : Set _) := by simp
  have hwmem : w ∈ ({u, v, w} : Set _) := by simp
  obtain ⟨hF₁, hF₂, hF₃, hF₄, hF₅⟩ := hI F hFmem v hvmem u humem
  obtain ⟨hD₁, hD₂, hD₃, hD₄, hD₅⟩ := hI D hDmem v hvmem u humem
  obtain ⟨hP₁, _, _, hP₄, _⟩ := hI P hPmem w hwmem u humem
  obtain ⟨_, hP₂, hP₃, _, hP₅⟩ := hI P hPmem v hvmem w hwmem
  have hz := integral_high_physical_signed_difference_eq_zero hB hχc hχ₀ hχ hχz hab ha hb
    hA hAs hOp hOpt hq hqt hum hvm hfm hgm hu hv hf hg hdu hdv heu hev hfr hgr
    hT hF₁ hP₁ hD₁ hL₁ hF₂ hP₂ hD₂ hL₂
  rw [integral_high_physical_input_ordered hF₁ hF₄,
    integral_high_physical_output_ordered hν hF hF₂ hF₃ hF₅,
    integral_high_physical_input_ordered hD₁ hD₄,
    integral_high_physical_output_ordered hν hD hD₂ hD₃ hD₅,
    integral_high_physical_input_ordered hP₁ hP₄,
    integral_high_physical_output_ordered hν hP hP₂ hP₃ hP₅] at hz
  exact hz

/-- Subtracting the common-midpoint principal product in either ordering
gives exactly the corresponding Taylor error in the joint pairing. -/
theorem integral_high_physical_ordered_split
    {μ ν : Measure Space} [SFinite μ] [SFinite ν] {τ : Measure ℝ} [SFinite τ]
    (reverse : Bool) (q f : ℝ → Space → Space → ℂ) (u v : FT → ℂ) :
    let s (z : Space × Space) := z.1 + z.2
    let σ := (μ.prod ν).prod (τ.prod (volume : Measure Space))
    let P := highPhysicalMidpointKernel s (fun t z x ↦ q t z.1 x * f t z.2 x) u v
    let E := highPhysicalMidpointKernel s (fun t ↦ highCrossCompositionError reverse (q t) (f t)) u v
    Integrable P σ → Integrable E σ →
    (∫ p, highPhysicalMidpointKernel s
      (fun t z x ↦ if reverse then weylComposeAmplitude (f t) (q t) z.2 z.1 x
        else weylComposeAmplitude (q t) (f t) z.1 z.2 x) u v p ∂σ) =
      (∫ p, P p ∂σ) + (∫ p, E p ∂σ) := by
  intro s σ P E hP hE
  rw [← integral_add hP hE]
  apply integral_congr_ae
  refine .of_forall fun p ↦ ?_
  cases reverse <;>
    simp only [P, E, highPhysicalMidpointKernel, highCrossCompositionError,
      Bool.false_eq_true, ite_false, ite_true] <;> ring

/-- Isolation of the mixed observable after the integrated difference of
the two signed equations. The terms on the right are the slow derivative,
the two ordered dispersion errors, the two ordered drift errors, both
principal potential products, both potential composition errors, and both
lower row pairings. -/
theorem norm_high_physical_mixed_le_of_signed_difference
    {S T L₁ L₂ F₁ F₂ D₁ D₂ P₁ P₂ E₁ E₂ : ℂ}
    (h : T + Complex.I * (S + F₁ + F₂ + (D₂ - D₁) + (P₁ + P₂) + (E₁ + E₂)) + L₁ + L₂ = 0) :
    ‖S‖ ≤ ‖T‖ + ‖F₁‖ + ‖F₂‖ + ‖D₁‖ + ‖D₂‖ + ‖P₁‖ + ‖P₂‖ +
      ‖E₁‖ + ‖E₂‖ + ‖L₁‖ + ‖L₂‖ := by
  have he : S = Complex.I * (T + L₁ + L₂) -
      (F₁ + F₂ + (D₂ - D₁) + (P₁ + P₂) + (E₁ + E₂)) := by
    have heq := congrArg (fun z : ℂ ↦ -Complex.I * z) h
    simp only [mul_add, neg_mul, ← mul_assoc, Complex.I_mul_I, neg_neg, one_mul, mul_zero] at heq
    linear_combination heq
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul]
  have hT := (norm_add_le (T + L₁) L₂).trans
    (add_le_add_left (norm_add_le T L₁) _)
  have hF := norm_add_le F₁ F₂
  have hD := norm_sub_le D₂ D₁
  have hP := norm_add_le P₁ P₂
  have hE := norm_add_le E₁ E₂
  have hsum := (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add hF hD)) hP)) hE)
  exact (add_le_add hT hsum).trans_eq (by ring)

/-- The mixed term of the uncut ordered balance tends to zero when the
test derivative, the six composition remainders, and the localized
potential and lower pairings vanish. This uses the exact finite-scale
balance with all terms present. -/
theorem tendsto_high_physical_mixed_of_ordered_balance
    {μ ν ρ : Measure Space} [SFinite μ] [SFinite ν] [SFinite ρ]
    {q qt Q : ℕ → ℝ → Space → Space → ℂ} {G : Fin 3 → ℕ → ℝ → Space → Space → ℂ}
    {u v Lu Lv : ℕ → FT → ℂ} :
    let τ : Measure ℝ := volume
    let s (z : Space × Space) := z.1 + z.2
    let w (n : ℕ) (p : FT) := v n p + u n p
    let X (i : Fin 3) (n : ℕ) := if i = 2 then w n else v n
    let Y (i : Fin 3) (n : ℕ) := if i = 2 then w n else u n
    let P (i : Fin 3) (n : ℕ) (U V : FT → ℂ) :=
      highPhysicalMidpointKernel s (fun t z x ↦ q n t z.1 x * G i n t z.2 x) U V
    let E (r : Bool) (i : Fin 3) (n : ℕ) (U V : FT → ℂ) :=
      highPhysicalMidpointKernel s
        (fun t ↦ highCrossCompositionError r (q n t) (G i n t)) U V
    let O (r : Bool) (i : Fin 3) (n : ℕ) (U V : FT → ℂ) :=
      highPhysicalMidpointKernel s (fun t z x ↦
        if r then weylComposeAmplitude (G i n t) (q n t) z.2 z.1 x
        else weylComposeAmplitude (q n t) (G i n t) z.1 z.2 x) U V
    let σ := μ.prod (τ.prod (volume : Measure Space))
    let σ₂ := (μ.prod ν).prod (τ.prod (volume : Measure Space))
    let S (n : ℕ) := ∫ p, highPhysicalMidpointKernel id (Q n) (v n) (u n) p
      ∂(ρ.prod (τ.prod volume))
    let T (n : ℕ) := ∫ p, highPhysicalMidpointKernel id (qt n) (v n) (u n) p ∂σ
    let L₁ (n : ℕ) := ∫ p, highPhysicalMidpointKernel id (q n) (Lv n) (u n) p ∂σ
    let L₂ (n : ℕ) := ∫ p, highPhysicalMidpointKernel id (q n) (v n) (Lu n) p ∂σ
    (∀ n i, Integrable (P i n (X i n) (u n)) σ₂ ∧
      Integrable (P i n (v n) (Y i n)) σ₂ ∧
      Integrable (E false i n (X i n) (u n)) σ₂ ∧
      Integrable (E true i n (v n) (Y i n)) σ₂) →
    (∀ᶠ n in atTop, 2 * (∫ p, P 0 n (v n) (u n) p ∂σ₂) = S n) →
    (∀ᶠ n in atTop,
        T n + Complex.I * ((∫ p, O false 0 n (v n) (u n) p ∂σ₂) +
        (∫ p, O true 0 n (v n) (u n) p ∂σ₂) +
        ((∫ p, O true 1 n (v n) (u n) p ∂σ₂) - (∫ p, O false 1 n (v n) (u n) p ∂σ₂)) +
        ((∫ p, O false 2 n (w n) (u n) p ∂σ₂) + (∫ p, O true 2 n (v n) (w n) p ∂σ₂))) +
        L₁ n + L₂ n = 0) →
    Tendsto T atTop (𝓝 0) → Tendsto L₁ atTop (𝓝 0) → Tendsto L₂ atTop (𝓝 0) →
    (∀ i, Tendsto (fun n ↦ ∫ p, E false i n (X i n) (u n) p ∂σ₂) atTop (𝓝 0)) →
    (∀ i, Tendsto (fun n ↦ ∫ p, E true i n (v n) (Y i n) p ∂σ₂) atTop (𝓝 0)) →
    Tendsto (fun n ↦ ∫ p, P 2 n (w n) (u n) p ∂σ₂) atTop (𝓝 0) →
    Tendsto (fun n ↦ ∫ p, P 2 n (v n) (w n) p ∂σ₂) atTop (𝓝 0) →
    Tendsto S atTop (𝓝 0) := by
  intro τ s w X Y P E O σ σ₂ S T L₁ L₂ hI hS hbalance hT hL₁ hL₂ hE₁ hE₂ hP₁ hP₂
  let F₁ (n : ℕ) := ∫ p, E false 0 n (v n) (u n) p ∂σ₂
  let F₂ (n : ℕ) := ∫ p, E true 0 n (v n) (u n) p ∂σ₂
  let D₁ (n : ℕ) := ∫ p, E false 1 n (v n) (u n) p ∂σ₂
  let D₂ (n : ℕ) := ∫ p, E true 1 n (v n) (u n) p ∂σ₂
  let P₁ (n : ℕ) := ∫ p, P 2 n (w n) (u n) p ∂σ₂
  let P₂ (n : ℕ) := ∫ p, P 2 n (v n) (w n) p ∂σ₂
  let E₁ (n : ℕ) := ∫ p, E false 2 n (w n) (u n) p ∂σ₂
  let E₂ (n : ℕ) := ∫ p, E true 2 n (v n) (w n) p ∂σ₂
  have hF₁ : Tendsto F₁ atTop (𝓝 0) := hE₁ 0
  have hF₂ : Tendsto F₂ atTop (𝓝 0) := hE₂ 0
  have hD₁ : Tendsto D₁ atTop (𝓝 0) := hE₁ 1
  have hD₂ : Tendsto D₂ atTop (𝓝 0) := hE₂ 1
  have hE₁' : Tendsto E₁ atTop (𝓝 0) := hE₁ 2
  have hE₂' : Tendsto E₂ atTop (𝓝 0) := hE₂ 2
  have hsplit₁ (n : ℕ) (i : Fin 3) :
      (∫ p, O false i n (X i n) (u n) p ∂σ₂) =
        (∫ p, P i n (X i n) (u n) p ∂σ₂) + (∫ p, E false i n (X i n) (u n) p ∂σ₂) :=
    integral_high_physical_ordered_split false (q n) (G i n) (X i n) (u n) (hI n i).1 (hI n i).2.2.1
  have hsplit₂ (n : ℕ) (i : Fin 3) :
      (∫ p, O true i n (v n) (Y i n) p ∂σ₂) =
        (∫ p, P i n (v n) (Y i n) p ∂σ₂) + (∫ p, E true i n (v n) (Y i n) p ∂σ₂) :=
    integral_high_physical_ordered_split true (q n) (G i n) (v n) (Y i n) (hI n i).2.1 (hI n i).2.2.2
  have hbound : ∀ᶠ n in atTop, ‖S n‖ ≤
      ‖T n‖ + ‖F₁ n‖ + ‖F₂ n‖ + ‖D₁ n‖ + ‖D₂ n‖ + ‖P₁ n‖ + ‖P₂ n‖ +
        ‖E₁ n‖ + ‖E₂ n‖ + ‖L₁ n‖ + ‖L₂ n‖ := by
    filter_upwards [hS, hbalance] with n hn hbal
    have hf₁ : (∫ p, O false 0 n (v n) (u n) p ∂σ₂) =
        (∫ p, P 0 n (v n) (u n) p ∂σ₂) + F₁ n := hsplit₁ n 0
    have hf₂ : (∫ p, O true 0 n (v n) (u n) p ∂σ₂) =
        (∫ p, P 0 n (v n) (u n) p ∂σ₂) + F₂ n := hsplit₂ n 0
    have hd₁ : (∫ p, O false 1 n (v n) (u n) p ∂σ₂) =
        (∫ p, P 1 n (v n) (u n) p ∂σ₂) + D₁ n := hsplit₁ n 1
    have hd₂ : (∫ p, O true 1 n (v n) (u n) p ∂σ₂) =
        (∫ p, P 1 n (v n) (u n) p ∂σ₂) + D₂ n := hsplit₂ n 1
    have hp₁ : (∫ p, O false 2 n (w n) (u n) p ∂σ₂) = P₁ n + E₁ n := hsplit₁ n 2
    have hp₂ : (∫ p, O true 2 n (v n) (w n) p ∂σ₂) = P₂ n + E₂ n := hsplit₂ n 2
    rw [hf₁, hf₂, hd₁, hd₂, hp₁, hp₂] at hbal
    apply norm_high_physical_mixed_le_of_signed_difference
    linear_combination hbal - Complex.I * hn
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) hbound ?_
  simpa only [norm_zero, add_zero] using (((((((((hT.norm.add hF₁.norm).add hF₂.norm).add
    hD₁.norm).add hD₂.norm).add hP₁.norm).add hP₂.norm).add hE₁'.norm).add
    hE₂'.norm).add hL₁.norm).add hL₂.norm

/-- Mixed-pairing decay for the uncut physical rows in ordered midpoint
form. The exact balance is obtained from the physical slice rates and the
individual errors are controlled by their amplitude envelopes, including
the logarithmic majorant for the quantized principal potential. -/
theorem tendsto_high_physical_log_mixed
    {μ ν ρ η : Measure Space} [SFinite μ] [SFinite ν] [SFinite ρ] [SFinite η]
    {q qt Q b : ℕ → ℝ → Space → Space → ℂ} {G : Fin 3 → ℕ → ℝ → Space → Space → ℂ}
    {u v f g Lu Lv : ℕ → FT → ℂ} {h : ℕ → ℝ} {a δ M : ℝ}
    {a₀ l r b₀ B : ℝ} {χ : ℝ → ℝ} {A : ℕ → ℝ → L² →L[ℂ] L²}
    {W₁ WQ Wb : Space → ℝ} {WP WE : Space × Space → ℝ}
    (hB : 0 ≤ B) (hχc : Continuous χ) (hχ₀ : χ 0 = 1)
    (hχ : ∀ t, χ t ∈ Icc (0 : ℝ) 1) (hχz : ∀ t ≥ B, χ t = 0)
    (hlr : l ≤ r) (hl : a₀ < l) (hr : r < b₀)
    (hA : ∀ n, ContDiff ℝ 1 (A n)) (hAs : ∀ n, tsupport (A n) ⊆ Ioo l r)
    (hOp : ∀ n t w, A n t w =ᵐ[volume] weylFourierOp μ (q n t) w)
    (hOpt : ∀ n t w, deriv (A n) t w =ᵐ[volume] weylFourierOp μ (qt n t) w)
    (hq : ∀ n t, t ∉ Ioo l r → q n t = 0) (hqt : ∀ n t, t ∉ Ioo l r → qt n t = 0)
    (hfm : ∀ n, Measurable (f n)) (hgm : ∀ n, Measurable (g n))
    (hf₂ : ∀ n, MemLp (fun p : FT ↦ (J p.2)⁻¹ • f n p) 2
      (((volume : Measure ℝ).restrict (Ioo a₀ b₀)).prod volume))
    (hg₂ : ∀ n, MemLp (fun p : FT ↦ (J p.2)⁻¹ • g n p) 2
      (((volume : Measure ℝ).restrict (Ioo a₀ b₀)).prod volume))
    (hdu : ∀ n x t, t ∈ Ioo a₀ b₀ → DifferentiableAt ℝ (fun s ↦ u n (s, x)) t)
    (hdv : ∀ n x t, t ∈ Ioo a₀ b₀ → DifferentiableAt ℝ (fun s ↦ v n (s, x)) t)
    (heu : ∀ n t, t ∈ Ioo a₀ b₀ → ∀ᵐ x ∂(volume : Measure Space),
      deriv (fun s ↦ u n (s, x)) t = f n (t, x))
    (hev : ∀ n t, t ∈ Ioo a₀ b₀ → ∀ᵐ x ∂(volume : Measure Space),
      deriv (fun s ↦ v n (s, x)) t = g n (t, x))
    (hfr : ∀ n (p : FT), f n p =
      highCrossRadianRate ν (G 0 n p.1) (G 1 n p.1) (G 2 n p.1) false
        (fun x ↦ u n (p.1, x)) (fun x ↦ v n (p.1, x)) (fun x ↦ Lu n (p.1, x)) p.2)
    (hgr : ∀ n (p : FT), g n p =
      highCrossRadianRate ν (G 0 n p.1) (G 1 n p.1) (G 2 n p.1) true
        (fun x ↦ v n (p.1, x)) (fun x ↦ u n (p.1, x)) (fun x ↦ Lv n (p.1, x)) p.2)
    (hν : ν.map (fun z : Space ↦ -z) = ν)
    (hGre : ∀ i n t z x, conj (G i n t (-z) x) = G i n t z x)
    (ha : 0 < a) (hδ : 0 ≤ δ) (hh₀ : ∀ᶠ n in atTop, 0 < h n) (hh : Tendsto h atTop (𝓝 0))
    (hu : free_of_bounded_frequencies ((volume : Measure ℝ).prod volume) u)
    (hv : free_of_bounded_frequencies ((volume : Measure ℝ).prod volume) v)
    (hum : ∀ n, Measurable (u n)) (hvm : ∀ n, Measurable (v n))
    (hLum : ∀ n, Measurable (Lu n)) (hLvm : ∀ n, Measurable (Lv n))
    (hLu : ∀ n, MemLp (Lu n) 2 ((volume : Measure ℝ).prod volume))
    (hLv : ∀ n, MemLp (Lv n) 2 ((volume : Measure ℝ).prod volume))
    (hLuB : ∀ n, lpNorm (Lu n) 2 ((volume : Measure ℝ).prod volume) ≤ M)
    (hLvB : ∀ n, lpNorm (Lv n) 2 ((volume : Measure ℝ).prod volume) ≤ M)
    (hqm : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ q n p.1 p.2.1 p.2.2))
    (hqtm : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ qt n p.1 p.2.1 p.2.2))
    (hQm : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ Q n p.1 p.2.1 p.2.2))
    (hbm : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ b n p.1 p.2.1 p.2.2))
    (hPm : ∀ i n, Measurable (fun p : ℝ × (Space × Space) × Space ↦
      q n p.1 p.2.1.1 p.2.2 * G i n p.1 p.2.1.2 p.2.2))
    (hEm : ∀ r i n, Measurable (fun p : ℝ × (Space × Space) × Space ↦
      highCrossCompositionError r (q n p.1) (G i n p.1) p.2.1 p.2.2))
    (hW₁ : Integrable (fun z ↦ W₁ z * (2 * J z)) μ)
    (hWE : Integrable (fun z : Space × Space ↦ WE z * (2 * J (z.1 + z.2))) (μ.prod ν))
    (hWPm : Measurable WP) (hWP : Integrable WP (μ.prod ν))
    (hWQ : Integrable WQ ρ) (hWb : Integrable Wb η) (hWb₀ : ∀ z, 0 ≤ Wb z)
    (hqB : ∀ n t z x, ‖q n t z x‖ ≤ W₁ z * J x ^ (-1 : ℝ))
    (hqtB : ∀ n t z x, ‖qt n t z x‖ ≤ W₁ z * J x ^ (-1 : ℝ))
    (hEB : ∀ r i n t z x, ‖highCrossCompositionError r (q n t) (G i n t) z x‖ ≤
      WE z * J x ^ (-1 : ℝ))
    (hPB : ∀ i n t z x, ‖q n t z.1 x * G i n t z.2 x‖ ≤ WP z)
    (hQB : ∀ n t z x, ‖Q n t z x‖ ≤ WQ z)
    (hrecQ : ∀ᶠ n in atTop, ∀ t y x,
      weylPairShiftSymbol μ ν (fun z ξ ↦ 2 * (q n t z.1 ξ * G 0 n t z.2 ξ)) y x =
        weylShiftSymbol ρ (Q n t) y x)
    (hrecb : ∀ n t y x,
      weylPairShiftSymbol μ ν (fun z ξ ↦ q n t z.1 ξ * G 2 n t z.2 ξ) y x =
        weylShiftSymbol η (b n t) y x)
    (hbB : ∀ n t z x, ‖b n t z x‖ ≤
      (10 * (Real.log (1 / (h n * Real.exp (-δ * t))) / a))⁻¹ ^ (2 : ℕ) * Wb z)
    (hb₀ : ∀ n t, t < 0 → b n t = 0) :
    let τ : Measure ℝ := volume
    let s (z : Space × Space) := z.1 + z.2
    let w (n : ℕ) (p : FT) := v n p + u n p
    let X (i : Fin 3) (n : ℕ) := if i = 2 then w n else v n
    let Y (i : Fin 3) (n : ℕ) := if i = 2 then w n else u n
    let P (i : Fin 3) (n : ℕ) (U V : FT → ℂ) :=
      highPhysicalMidpointKernel s (fun t z x ↦ q n t z.1 x * G i n t z.2 x) U V
    let E (r : Bool) (i : Fin 3) (n : ℕ) (U V : FT → ℂ) :=
      highPhysicalMidpointKernel s
        (fun t ↦ highCrossCompositionError r (q n t) (G i n t)) U V
    let O (r : Bool) (i : Fin 3) (n : ℕ) (U V : FT → ℂ) :=
      highPhysicalMidpointKernel s (fun t z x ↦
        if r then weylComposeAmplitude (G i n t) (q n t) z.2 z.1 x
        else weylComposeAmplitude (q n t) (G i n t) z.1 z.2 x) U V
    let σ := μ.prod (τ.prod (volume : Measure Space))
    let σ₂ := (μ.prod ν).prod (τ.prod (volume : Measure Space))
    let S (n : ℕ) := ∫ p, highPhysicalMidpointKernel id (Q n) (v n) (u n) p
      ∂(ρ.prod (τ.prod volume))
    (∀ n i, Integrable (P i n (X i n) (u n)) σ₂ ∧
      Integrable (P i n (v n) (Y i n)) σ₂ ∧
      Integrable (E false i n (X i n) (u n)) σ₂ ∧
      Integrable (E true i n (v n) (Y i n)) σ₂) →
    (∀ n, Integrable (highPhysicalMidpointKernel id (qt n) (v n) (u n)) σ) →
    (∀ n, Integrable (highPhysicalMidpointKernel id (q n) (Lv n) (u n)) σ) →
    (∀ n, Integrable (highPhysicalMidpointKernel id (q n) (v n) (Lu n)) σ) →
    (∀ n i, ∀ U ∈ ({u n, v n, w n} : Set (FT → ℂ)), ∀ V ∈ ({u n, v n, w n} : Set (FT → ℂ)),
        Integrable (highPhysicalMidpointKernel id (q n)
          (fun p : FT ↦ weylFourierOp ν (G i n p.1) (fun x ↦ U (p.1, x)) p.2) V) σ ∧
        Integrable (highPhysicalMidpointKernel id (q n) U
          (fun p : FT ↦ weylFourierOp ν (G i n p.1) (fun x ↦ V (p.1, x)) p.2)) σ ∧
        Integrable (highPhysicalMidpointKernel id (G i n)
          (fun p : FT ↦ weylFourierOp μ (q n p.1) (fun x ↦ U (p.1, x)) p.2) V)
          (ν.prod (τ.prod volume)) ∧
        Integrable (O false i n U V) σ₂ ∧ Integrable (O true i n U V) σ₂) →
    Tendsto S atTop (𝓝 0) := by
  intro τ s w X Y P E O σ σ₂ S hI hTi hL₁i hL₂i hOi
  let T (n : ℕ) := ∫ p, highPhysicalMidpointKernel id (qt n) (v n) (u n) p ∂σ
  let L₁ (n : ℕ) := ∫ p, highPhysicalMidpointKernel id (q n) (Lv n) (u n) p ∂σ
  let L₂ (n : ℕ) := ∫ p, highPhysicalMidpointKernel id (q n) (v n) (Lu n) p ∂σ
  obtain ⟨U, hU⟩ := hu.2.1
  obtain ⟨V, hV⟩ := hv.2.1
  have hwm (n : ℕ) : Measurable (w n) := (hvm n).add (hum n)
  have hw (n : ℕ) : MemLp (w n) 2 (τ.prod volume) := (hv.1 n).add (hu.1 n)
  have hwB (n : ℕ) : lpNorm (w n) 2 (τ.prod volume) ≤ V + U :=
    (lpNorm_add_le (hv.1 n) (by norm_num)).trans (add_le_add (hV n) (hU n))
  have hX (i : Fin 3) (n : ℕ) : MemLp (X i n) 2 (τ.prod volume) := by
    by_cases hi : i = 2
    · simpa only [X, hi, ite_true] using hw n
    · simpa only [X, hi, ite_false] using hv.1 n
  have hY (i : Fin 3) (n : ℕ) : MemLp (Y i n) 2 (τ.prod volume) := by
    by_cases hi : i = 2
    · simpa only [Y, hi, ite_true] using hw n
    · simpa only [Y, hi, ite_false] using hu.1 n
  have hXm (i : Fin 3) (n : ℕ) : Measurable (X i n) := by
    by_cases hi : i = 2
    · simpa only [X, hi, ite_true] using hwm n
    · simpa only [X, hi, ite_false] using hvm n
  have hYm (i : Fin 3) (n : ℕ) : Measurable (Y i n) := by
    by_cases hi : i = 2
    · simpa only [Y, hi, ite_true] using hwm n
    · simpa only [Y, hi, ite_false] using hum n
  have hXb (i : Fin 3) (n : ℕ) : lpNorm (X i n) 2 (τ.prod volume) ≤ V + U := by
    by_cases hi : i = 2
    · simpa only [X, hi, ite_true] using hwB n
    · simpa only [X, hi, ite_false] using (hV n).trans
        (le_add_of_nonneg_right (lpNorm_nonneg.trans (hU n)))
  have hYb (i : Fin 3) (n : ℕ) : lpNorm (Y i n) 2 (τ.prod volume) ≤ V + U := by
    by_cases hi : i = 2
    · simpa only [Y, hi, ite_true] using hwB n
    · simpa only [Y, hi, ite_false] using (hU n).trans
        (le_add_of_nonneg_left (lpNorm_nonneg.trans (hV n)))
  have hE₁ (i : Fin 3) :
      Tendsto (fun n ↦ ∫ p, E false i n (X i n) (u n) p ∂σ₂) atTop (𝓝 0) :=
    tendsto_integral_high_physical_midpoint_neg_one (measurable_fst.add measurable_snd)
      (hEm false i) hWE (hEB false i) (hXm i) hum false hu (hX i) (hXb i)
  have hE₂ (i : Fin 3) :
      Tendsto (fun n ↦ ∫ p, E true i n (v n) (Y i n) p ∂σ₂) atTop (𝓝 0) :=
    tendsto_integral_high_physical_midpoint_neg_one (measurable_fst.add measurable_snd)
      (hEm true i) hWE (hEB true i) hvm (hYm i) true hv (hY i) (hYb i)
  have hT : Tendsto T atTop (𝓝 0) :=
    tendsto_integral_high_physical_midpoint_neg_one measurable_id hqtm hW₁ hqtB hvm hum true hv hu.1 hU
  have hL₁ : Tendsto L₁ atTop (𝓝 0) :=
    tendsto_integral_high_physical_midpoint_neg_one measurable_id hqm hW₁ hqB hLvm hum false hu hLv hLvB
  have hL₂ : Tendsto L₂ atTop (𝓝 0) :=
    tendsto_integral_high_physical_midpoint_neg_one measurable_id hqm hW₁ hqB hvm hLum true hv hLu hLuB
  have hmain : ∀ᶠ n in atTop, 2 * (∫ p, P 0 n (v n) (u n) p ∂σ₂) = S n := by
    filter_upwards [hrecQ] with n hn
    have hA (t : ℝ) (z : Space × Space) (x : Space) :
        ‖2 * (q n t z.1 x * G 0 n t z.2 x)‖ ≤ 2 * WP z := by
      rw [norm_mul, Complex.norm_ofNat]
      exact mul_le_mul_of_nonneg_left (hPB 0 n t z x) (by norm_num)
    have he := integral_high_physical_principal_synthesis
      (measurable_const.mul (hPm 0 n)) (hQm n) (hWPm.const_mul 2) (hWP.const_mul 2) hWQ
      hA (hQB n) hn (hvm n) (hum n) (hv.1 n) (hu.1 n)
    have hprod : (fun p ↦ 2 * P 0 n (v n) (u n) p) =
        highPhysicalMidpointKernel s (fun t z x ↦ 2 * (q n t z.1 x * G 0 n t z.2 x)) (v n) (u n) := by
      funext p
      simp only [P, highPhysicalMidpointKernel, mul_assoc]
    rw [← integral_const_mul, hprod]
    exact he
  let c (n : ℕ) := (10 * (Real.log (1 / (h n * Real.exp (-δ * 0))) / a))⁻¹ ^ (2 : ℕ)
  have hlog := eventually_uniform_high_separated_log_inverse_square ha hδ hh₀ hh
  have hc : Tendsto c atTop (𝓝 0) := hlog.1
  have hsmall : ∀ᶠ n in atTop, ∀ t z x, ‖b n t z x‖ ≤ c n * Wb z := by
    filter_upwards [hlog.2] with n hn
    intro t z x
    by_cases ht : 0 ≤ t
    · exact (hbB n t z x).trans (mul_le_mul_of_nonneg_right (hn t ht).2 (hWb₀ z))
    · simp only [hb₀ n t (lt_of_not_ge ht), Pi.zero_apply, norm_zero]
      exact mul_nonneg (sq_nonneg _) (hWb₀ z)
  have hpot {A B : ℕ → FT → ℂ} {CA CB : ℝ}
      (hAm : ∀ n, Measurable (A n)) (hBm : ∀ n, Measurable (B n))
      (hA₂ : ∀ n, MemLp (A n) 2 (τ.prod volume)) (hB₂ : ∀ n, MemLp (B n) 2 (τ.prod volume))
      (hAB : ∀ n, lpNorm (A n) 2 (τ.prod volume) ≤ CA)
      (hBB : ∀ n, lpNorm (B n) 2 (τ.prod volume) ≤ CB) :
      Tendsto (fun n ↦ ∫ p, P 2 n (A n) (B n) p ∂σ₂) atTop (𝓝 0) := by
    apply (tendsto_integral_high_physical_midpoint_small (s := id) measurable_id hbm hWb
      hWb₀ (fun _ ↦ sq_nonneg _) hc hsmall hAm hBm hA₂ hB₂ hAB hBB).congr'
    filter_upwards [hsmall] with n hn
    exact (integral_high_physical_principal_synthesis (hPm 2 n) (hbm n)
      hWPm hWP (hWb.const_mul (c n)) (hPB 2 n) hn (hrecb n)
      (hAm n) (hBm n) (hA₂ n) (hB₂ n)).symm

  have hbalance : ∀ᶠ n in atTop,
        T n + Complex.I * ((∫ p, O false 0 n (v n) (u n) p ∂σ₂) +
        (∫ p, O true 0 n (v n) (u n) p ∂σ₂) +
        ((∫ p, O true 1 n (v n) (u n) p ∂σ₂) - (∫ p, O false 1 n (v n) (u n) p ∂σ₂)) +
        ((∫ p, O false 2 n (w n) (u n) p ∂σ₂) + (∫ p, O true 2 n (v n) (w n) p ∂σ₂))) +
        L₁ n + L₂ n = 0 := by
    refine .of_forall fun n ↦ ?_
    have hslab : (((volume : Measure ℝ).restrict (Ioo a₀ b₀)).prod (volume : Measure Space)) ≤
        (volume : Measure ℝ).prod volume := Measure.prod_mono Measure.restrict_le_self le_rfl
    refine integral_high_physical_ordered_signed_difference_eq_zero hB hχc hχ₀ hχ hχz
      hlr hl hr (hA n) (hAs n) (hOp n) (hOpt n) (hq n) (hqt n)
      (hum n) (hvm n) (hfm n) (hgm n) ((hu.1 n).mono_measure hslab)
      ((hv.1 n).mono_measure hslab) (hf₂ n) (hg₂ n) (hdu n) (hdv n) (heu n) (hev n)
      (hfr n) (hgr n) hν (hGre 0 n) (hGre 1 n) (hGre 2 n)
      (hTi n) (hL₁i n) (hL₂i n) ?_
    intro J₀ hJ₀ U₀ hU₀ V₀ hV₀
    rcases (show J₀ = G 0 n ∨ J₀ = G 1 n ∨ J₀ = G 2 n from by simpa using hJ₀) with rfl | rfl | rfl
    · exact hOi n 0 U₀ hU₀ V₀ hV₀
    · exact hOi n 1 U₀ hU₀ V₀ hV₀
    · exact hOi n 2 U₀ hU₀ V₀ hV₀
  exact tendsto_high_physical_mixed_of_ordered_balance hI hmain hbalance
    hT hL₁ hL₂ hE₁ hE₂ (hpot hwm hum hw hu.1 hwB hU) (hpot hvm hwm hv.1 hw hV hwB)

/-- The opposite orientation of a Hermitian mixed test is the complex
conjugate of the uncut pairing. In particular the gap argument controls
both off-diagonal entries of the lower matrix. -/
theorem integral_high_physical_midpoint_conj_swap
    {μ : Measure Space} [SFinite μ] {τ : Measure ℝ} [SFinite τ]
    {q : ℝ → Space → Space → ℂ} {u v : FT → ℂ}
    (hμ : μ.map (fun z : Space ↦ -z) = μ)
    (hq : ∀ t z x, conj (q t (-z) x) = q t z x)
    (h₁ : Integrable (highPhysicalMidpointKernel id q u v) (μ.prod (τ.prod volume)))
    (h₂ : Integrable (highPhysicalMidpointKernel id q v u) (μ.prod (τ.prod volume))) :
    conj (∫ p, highPhysicalMidpointKernel id q u v p ∂(μ.prod (τ.prod volume))) =
      ∫ p, highPhysicalMidpointKernel id q v u p ∂(μ.prod (τ.prod volume)) := by
  obtain ⟨_, _, he₁⟩ := integral_high_physical_midpoint_eq_iterated h₁
  obtain ⟨_, _, he₂⟩ := integral_high_physical_midpoint_eq_iterated h₂
  rw [he₁, he₂, ← integral_conj]
  apply integral_congr_ae
  exact .of_forall fun t ↦ high_separated_cross_pairing_conj hμ (hq t)
    (fun x ↦ u (t, x)) (fun x ↦ v (t, x))

/-- Vanishing of the complex mixed pairing removes the Hermitian
off-diagonal lower contribution in the uncut current. -/
theorem tendsto_integral_high_physical_off_diagonal
    {μ : Measure Space} [SFinite μ] {τ : Measure ℝ} [SFinite τ]
    {q : ℕ → ℝ → Space → Space → ℂ} {u : ℕ → ℝ → Fin 2 → Space → ℂ}
    (hμ : μ.map (fun z : Space ↦ -z) = μ)
    (hq : ∀ n t z x, conj (q n t (-z) x) = q n t z x) :
    let K (n : ℕ) := highPhysicalMidpointKernel id (q n)
      (fun p : FT ↦ u n p.1 1 p.2) (fun p : FT ↦ u n p.1 0 p.2)
    (∀ n, Integrable (K n) (μ.prod (τ.prod volume))) →
    Tendsto (fun n ↦ ∫ p, K n p ∂(μ.prod (τ.prod volume))) atTop (𝓝 0) →
    Tendsto (fun n ↦ ∫ t, (highQuadraticPairing μ
      (fun z ξ ↦ q n t z ξ • (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ))
      (u n t) (u n t)).re ∂τ) atTop (𝓝 0) := by
  intro K hi hlim
  have ht := ((Complex.continuous_re.tendsto (0 : ℂ)).comp hlim).const_mul (2 : ℝ)
  simp only [Function.comp_apply, Complex.zero_re, mul_zero] at ht
  refine ht.congr fun n ↦ ?_
  obtain ⟨hker, hpair, he⟩ := integral_high_physical_midpoint_eq_iterated (hi n)
  let A (t : ℝ) := highCrossWeylPairing μ (q n t) (u n t 1) (u n t 0)
  change Integrable A τ at hpair
  change (∫ p, K n p ∂(μ.prod (τ.prod volume))) = ∫ t, A t ∂τ at he
  rw [he]
  have hre := integral_re hpair
  change (∫ t, (A t).re ∂τ) = (∫ t, A t ∂τ).re at hre
  rw [← hre, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hker] with t ht
  exact (high_separated_off_diagonal_pairing_re hμ (hq n t) (u n t)).symm

/-- The forcing entry of the uncut matrix current vanishes under the
physical high localization of the forcing. On positive time both the test
and the localization use the original scale. The extension of the scale
to negative time is constant, where the test is zero. -/
theorem tendsto_integral_high_physical_forcing_log_time
    {a b δ D M : ℝ} {V : ℂ → ℂ} (other : Bool) (i j : Fin 2)
    {lam Q : ℕ → ℝ → Space → Space → ℝ} {lam₀ Q₀ : ℕ → ℝ → Space → ℝ}
    {h : ℕ → ℝ} {θ : ℕ → ℝ → ℝ} (hD : 0 < D) (hδ : 0 ≤ δ)
    (h₀ : ∀ n, 0 ≤ h n) (hh : Tendsto h atTop (𝓝 0))
    (hlam : ∀ n t y ξ, lam n t y ξ ≤ D * J ξ)
    (hlam₀ : ∀ n t ξ, lam₀ n t ξ ≤ D * J ξ)
    {τ : Measure ℝ} [SFinite τ] {u F : ℕ → FT → ℂ}
    (hum : ∀ n, Measurable (u n)) (hu : ∀ n, MemLp (u n) 2 (τ.prod volume))
    (hF : ∀ n, MemLp (F n) 2 (τ.prod volume))
    (huM : ∀ n, lpNorm (u n) 2 (τ.prod volume) ≤ M)
    (hFM : ∀ n, lpNorm (F n) 2 (τ.prod volume) ≤ M)
    {W : Space → ℝ} (hW₀ : ∀ z, 0 ≤ W z) (hWm : Measurable W)
    (hi₀ : Integrable W highSignedShiftMeasure)
    (hi₁ : Integrable (fun z ↦ W z * ‖z‖) highSignedShiftMeasure) :
    let H (n : ℕ) (t : ℝ) := h n * Real.exp (-δ * max t 0)
    let N (n : ℕ) (t : ℝ) := Real.log (1 / H n t) / a
    let T (n : ℕ) (p : ℝ × Space × Space) := highRiccatiTestAmplitude other a V
      (H n p.1) (N n p.1) (θ n p.1) (lam n p.1) (Q n p.1) (lam₀ n p.1) (Q₀ n p.1)
      i j p.2.1 p.2.2
    (∀ n t, t ≤ 0 → Q n t = 0 ∧ Q₀ n t = 0) →
    (∀ n t, 0 < t → D * (b + 2) ≤ 10 * N n t) →
    (∀ n t, 0 < t → ∀ y ξ, Q n t y ξ ≠ 0 → 10 * N n t < H n t * lam n t y ξ) →
    (∀ n t, 0 < t → ∀ ξ, Q₀ n t ξ ≠ 0 → 10 * N n t < H n t * lam₀ n t ξ) →
    (∀ n, Measurable (T n)) → (∀ n t z ξ, ‖T n (t, z, ξ)‖ ≤ W z) →
    Tendsto (fun n ↦ lpNorm
      (fun p ↦ (highRiccatiForcingCutoff b (H n) p : ℂ) * F n p) 2 (τ.prod volume)) atTop (𝓝 0) →
    Tendsto (fun n ↦ ∫ p, F n p *
      conj (timeWeylShiftIntegral highSignedShiftMeasure (T n) (u n) p)
      ∂(τ.prod volume)) atTop (𝓝 0) := by
  intro H N T hzero hN hs hs₀ hTm hTb hloc
  have hHm (n : ℕ) : Measurable (H n) :=
    (Real.continuous_exp.measurable.comp ((measurable_id.max measurable_const).const_mul _)).const_mul _
  have hH (n : ℕ) (t : ℝ) : 0 ≤ H n t ∧ H n t ≤ h n := by
    refine ⟨mul_nonneg (h₀ n) (Real.exp_pos _).le, mul_le_of_le_one_right (h₀ n) ?_⟩
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ) (le_max_right _ _)
  refine tendsto_integral_high_riccati_forcing h₀ hh hH ?_ hHm hTm hum hu hF huM hFM
    hW₀ hTb hWm hi₀ hi₁ hloc
  intro n t z ξ hz
  by_cases ht : 0 < t
  · exact high_riccati_test_shift_support other (lam n t) (lam₀ n t) (Q n t) (Q₀ n t)
      hD (hH n t).1 (hN n t ht) (hlam n t) (hlam₀ n t) (hs n t ht) (hs₀ n t ht) i j z ξ hz
  · have h := hzero n t (le_of_not_gt ht)
    exfalso
    apply hz
    exact high_riccati_shift_amplitude_eq_zero
      (fun y ↦ by simp only [highRiccatiTest, h.1, Pi.zero_apply, zero_smul, Matrix.zero_apply])
      (by simp only [highRiccatiTest, h.2, Pi.zero_apply, zero_smul, Matrix.zero_apply]) z

section Diagonal

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Chart" => ((P × ℝ × ℝ) × P × ℝ) × TorusRayPhase E

/-- Taking the limit of each uncut diagonal current gives the two
transport identities. The diagonal lower term uses the limiting metric rate,
and the mixed lower contribution is extracted from the mixed Weyl pairing.
The chart keeps the logarithmic dilation coordinate in the slow derivative. -/
theorem integral_high_separated_transport_of_uncut_currents
    {b : P × (TorusPhase × E) → E →L[ℝ] E} {B : P × (TorusPhase × E) → E}
    {Q : ResolvedRayPhase E → ℝ} (Ω : ℝ × ℝ) (δ c : ℝ)
    {rate : Chart → ℝ} [MeasurableSpace Chart] {σ : Bool → Measure Chart}
    {μ : Measure Space} [SFinite μ] {τ : Measure ℝ} [SFinite τ]
    {L : Bool → ℕ → ℝ → Space → Space → ℂ}
    {u : ℕ → ℝ → Fin 2 → Space → ℂ}
    {slow ham lower fast correction forcing : Bool → ℕ → ℝ}
    (hμ : μ.map (fun z : Space ↦ -z) = μ)
    (hL : ∀ other n t z x, conj (L other n t (-z) x) = L other n t z x) :
    let D := highGraphChartTransport b B Q Ω δ
    let Dlower (s : Chart) := (rate s - 2 * c) * highGraphChartTest b Q (s.1.1, s.2)
    let cross (other : Bool) (n : ℕ) := highPhysicalMidpointKernel id (L other n)
      (fun p : FT ↦ u n p.1 1 p.2) (fun p : FT ↦ u n p.1 0 p.2)
    let off (other : Bool) (n : ℕ) := ∫ t, (highQuadraticPairing μ
      (fun z ξ ↦ L other n t z ξ • (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ))
      (u n t) (u n t)).re ∂τ
    (∀ other, Integrable (fun s ↦ (D s).2) (σ other)) →
    (∀ other, Integrable (fun s ↦ (D s).1) (σ other)) →
    (∀ other, Integrable Dlower (σ other)) →
    (∀ other n, Integrable (cross other n) (μ.prod (τ.prod volume))) →
    (∀ other, Tendsto (fun n ↦ ∫ p, cross other n p ∂(μ.prod (τ.prod volume))) atTop (𝓝 0)) →
    (∀ other, Tendsto (slow other) atTop (𝓝 (∫ s, (D s).2 ∂σ other))) →
    (∀ other, Tendsto (ham other) atTop (𝓝 (∫ s, (D s).1 ∂σ other))) →
    (∀ other, Tendsto (lower other) atTop (𝓝 (∫ s, Dlower s ∂σ other))) →
    (∀ other, Tendsto (fast other) atTop (𝓝 0)) →
    (∀ other, Tendsto (correction other) atTop (𝓝 0)) →
    (∀ other, Tendsto (forcing other) atTop (𝓝 0)) →
    (∀ other, ∀ᶠ n in atTop, slow other n - (if other then 1 else -1) * ham other n +
      lower other n + fast other n + correction other n + forcing other n + off other n = 0) →
    ∀ other, (∫ s, highSeparatedTransportTest b B Q Ω δ c rate other s ∂σ other) = 0 := by
  intro D Dlower cross off hDs hDh hDl hcross hmix hslow hham hlower hfast hcorr hforce hbal other
  let sign : ℝ := if other then 1 else -1
  have hoff : Tendsto (off other) atTop (𝓝 0) :=
    tendsto_integral_high_physical_off_diagonal hμ (hL other) (hcross other) (hmix other)
  have ht := ((((((hslow other).sub ((hham other).const_mul sign)).add (hlower other)).add
    (hfast other)).add (hcorr other)).add (hforce other)).add hoff
  simp only [add_zero] at ht
  have hzero := tendsto_nhds_unique ht
    (tendsto_const_nhds.congr' ((hbal other).mono fun _ hn ↦ hn.symm))
  change (∫ s, ((fun s ↦ (D s).2) - sign • (fun s ↦ (D s).1) + Dlower) s ∂σ other) = 0
  have hDsc : Integrable (fun s ↦ sign * (D s).1) (σ other) := (hDh other).const_mul sign
  change (∫ s, ((D s).2 - sign * (D s).1) + Dlower s ∂σ other) = 0
  calc
    _ = (∫ s, (D s).2 - sign * (D s).1 ∂σ other) + ∫ s, Dlower s ∂σ other :=
      integral_add ((hDs other).sub hDsc) (hDl other)
    _ = _ := by rw [integral_sub (hDs other) hDsc, integral_const_mul]; exact hzero

end Diagonal

end NLW
