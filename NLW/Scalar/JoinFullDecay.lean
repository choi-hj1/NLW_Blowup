module

public import NLW.Scalar.JoinOuterCutoff
public import NLW.Scalar.JoinTruncationSum
public import NLW.Scalar.JoinWaveDecay

import NLW.Scalar.JoinErrorReal
import NLW.Scalar.WeylBound
import NLW.Scalar.TerminalProduct
import Mathlib.Tactic.Ring

/-! # Spectral expansion and decay of the full localized join commutator -/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff FourierTransform SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "I₁" => Option (Fin 3)
local notation "I₂" => Option (Fin 3 ⊕ (Fin 3 × Fin 3))
local notation "λ₀" => japaneseBracket

private theorem joinFull_convolution {c v : Space → ℂ} (hc : Measurable c)
    (hm : Integrable (fun z ↦ λ₀ z ^ 3 * ‖c z‖))
    (hv : MemLp (fun ξ ↦ (λ₀ ξ ^ 3)⁻¹ • v ξ) 2 volume) :
    (∀ᵐ ξ : Space, Integrable (fun z ↦ c z * v (ξ - z))) ∧
    MemLp (fun ξ ↦ (λ₀ ξ ^ 3)⁻¹ • complexConvolution c v ξ) 2 volume := by
  have hpow (x : Space) : λ₀ x ^ (-3 : ℝ) = (λ₀ x ^ 3)⁻¹ := by
    rw [Real.rpow_neg (japaneseBracket_pos x).le,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hm' : Integrable (fun z ↦ ‖c z‖ * (2 * λ₀ z) ^ (|-3 - 0| + |0| : ℝ)) := by
    convert hm.const_mul 8 using 1
    funext z
    rw [show (|-3 - 0| + |0| : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, mul_pow]
    ring
  obtain ⟨hi, hL, _⟩ := memLp_weylShiftIntegral (μ := volume) (q := fun z _ ↦ c z)
    (A := fun z ↦ ‖c z‖) (-3) 0 (hc.comp measurable_fst)
    (.of_forall fun z x ↦ by rw [Real.rpow_zero, mul_one]) hm'
    (by simpa only [hpow] using hv)
  exact ⟨hi, by simpa only [sub_zero, hpow, weylShiftIntegral, complexConvolution] using hL⟩

private theorem joinFull_convolution_integrable (c : 𝓢(Space, ℂ)) {v : Space → ℂ}
    (hv : MemLp (fun ξ ↦ (λ₀ ξ ^ 3)⁻¹ • v ξ) 2 volume) (ξ : Space) :
    Integrable (fun z ↦ c z * v (ξ - z)) := by
  let g : Space → ℝ := fun z ↦ λ₀ z ^ 3
  have hg₁ : Function.HasTemperateGrowth (fun z : Space ↦ λ₀ z) := by
    simp only [japaneseBracket, Real.sqrt_eq_rpow]
    fun_prop
  have hg : Function.HasTemperateGrowth g := hg₁.pow 3
  have hgc : Function.HasTemperateGrowth (fun z ↦ (g z : ℂ)) :=
    Complex.hasTemperateGrowth_ofReal.comp hg
  have hc : MemLp (fun z ↦ g z * ‖c z‖) 2 volume := by
    have hm := ((SchwartzMap.smulLeftCLM ℂ (fun z ↦ (g z : ℂ)) c).memLp
      2 (by norm_num) volume).norm
    simpa only [SchwartzMap.smulLeftCLM_apply_apply hgc, smul_eq_mul, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (japaneseBracket_pos _).le _), g]
      using hm
  have hv' := (hv.comp_measurePreserving (volume.measurePreserving_sub_left ξ)).norm
  refine ((hc.integrable_mul hv').const_mul ((2 * λ₀ ξ) ^ 3)).mono' ?_ ?_
  · have hmeas : AEStronglyMeasurable (fun z ↦ v (ξ - z)) volume := by
      have hm : AEStronglyMeasurable (fun z : Space ↦ λ₀ (ξ - z) ^ 3) volume :=
        ((lipschitzWith_japaneseBracket.continuous.measurable.comp
        ((measurable_const : Measurable (fun _ : Space ↦ ξ)).sub measurable_id)).pow_const (3 : ℕ)).aestronglyMeasurable
      refine (hm.smul (hv.comp_measurePreserving (volume.measurePreserving_sub_left ξ)).aestronglyMeasurable).congr ?_
      exact .of_forall fun z ↦ by
        change g (ξ - z) • ((g (ξ - z))⁻¹ • v (ξ - z)) = _
        rw [smul_smul, mul_inv_cancel₀ (pow_pos (japaneseBracket_pos _) _).ne', one_smul]
    exact c.continuous.aestronglyMeasurable.mul hmeas
  · apply Eventually.of_forall
    intro z
    change ‖c z * v (ξ - z)‖ ≤ (2 * λ₀ ξ) ^ 3 *
      (g z * ‖c z‖ * ‖(g (ξ - z))⁻¹ • v (ξ - z)‖)
    have hbr : λ₀ (ξ - z) ≤ (2 * λ₀ ξ) * λ₀ z := by
      have ha := japaneseBracket_add_le ξ (-z)
      rw [← sub_eq_add_neg, norm_neg] at ha
      have h₁ := le_mul_of_one_le_right (japaneseBracket_pos ξ).le (one_le_japaneseBracket z)
      have h₂ := le_mul_of_one_le_left (japaneseBracket_pos z).le (one_le_japaneseBracket ξ)
      linarith only [ha, h₁, h₂, norm_le_japaneseBracket z]
    have hp := pow_le_pow_left₀ (japaneseBracket_pos (ξ - z)).le hbr 3
    rw [mul_pow] at hp
    rw [norm_mul, norm_smul, Real.norm_of_nonneg
      (inv_nonneg.mpr (pow_nonneg (japaneseBracket_pos (ξ - z)).le _))]
    calc
      _ = g (ξ - z) * (‖c z‖ * ((g (ξ - z))⁻¹ * ‖v (ξ - z)‖)) := by
        have hn : g (ξ - z) ≠ 0 := (pow_pos (japaneseBracket_pos _) _).ne'
        field_simp
      _ ≤ _ := by
        convert mul_le_mul_of_nonneg_right hp (show 0 ≤ ‖c z‖ *
          ((g (ξ - z))⁻¹ * ‖v (ξ - z)‖) by exact mul_nonneg (norm_nonneg _) (mul_nonneg (inv_nonneg.mpr
            (pow_nonneg (japaneseBracket_pos _).le _)) (norm_nonneg _))) using 1
        ring

private theorem joinFull_mul {u r : Space → ℂ} (hu : Measurable u) (hr : Measurable r)
    (hv : MemLp (fun ξ ↦ (λ₀ ξ)⁻¹ • u ξ) 2 volume)
    {B : ℝ} (hB : ∀ ξ, ‖r ξ‖ ≤ B * λ₀ ξ ^ 2) :
    MemLp (fun ξ ↦ (λ₀ ξ ^ 3)⁻¹ • (r ξ * u ξ)) 2 volume := by
  refine hv.of_le_mul (c := B)
    (((lipschitzWith_japaneseBracket.continuous.measurable.pow_const (3 : ℕ)).inv).smul
      (hr.mul hu)).aestronglyMeasurable (.of_forall fun ξ ↦ ?_)
  have hx := japaneseBracket_pos ξ
  simp only [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx.le),
    Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hx.le _)), norm_mul]
  calc
    _ ≤ (λ₀ ξ ^ 3)⁻¹ * ((B * λ₀ ξ ^ 2) * ‖u ξ‖) := by gcongr; exact hB ξ
    _ = _ := by field_simp

private theorem joinFull_mul_bounded {u r : Space → ℂ} (hr : Measurable r)
    (hv : MemLp (fun ξ ↦ (λ₀ ξ ^ 3)⁻¹ • u ξ) 2 volume)
    {B : ℝ} (hB : ∀ ξ, ‖r ξ‖ ≤ B) :
    MemLp (fun ξ ↦ (λ₀ ξ ^ 3)⁻¹ • (r ξ * u ξ)) 2 volume := by
  have he (ξ : Space) : (λ₀ ξ ^ 3)⁻¹ • (r ξ * u ξ) =
      r ξ * ((λ₀ ξ ^ 3)⁻¹ • u ξ) := (mul_smul_comm _ _ _).symm
  simp_rw [he]
  refine hv.of_le_mul (c := B) (hr.aestronglyMeasurable.mul hv.aestronglyMeasurable)
    (.of_forall fun ξ ↦ ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hB ξ) (norm_nonneg _)

private theorem joinFull_shift_bracket (m : ST → ℂ) (c r v : Space → ℂ)
    (a : ℝ) (ξ : Space)
    (h₁ : Integrable (fun z ↦ c z * ((m (a, ξ - z)) * (r (ξ - z) * v (ξ - z)))))
    (h₀ : Integrable (fun z ↦ c z * (r (ξ - z) * v (ξ - z)))) :
    backwardFourierShift volume c (joinWaveCommutatorSymbol false r m a) v ξ =
      complexConvolution c (fun η ↦ m (a, η) * (r η * v η)) ξ -
        m (a, ξ) * complexConvolution c (fun η ↦ r η * v η) ξ := by
  rw [backwardFourierShift, complexConvolution, complexConvolution, ← integral_const_mul,
    ← integral_sub h₁ (h₀.const_mul (m (a, ξ)))]
  apply integral_congr_ae
  exact .of_forall fun z ↦ by simp only [joinWaveCommutatorSymbol, Bool.false_eq_true, ite_false]; ring

private theorem joinFull_shift_transport (m : ST → ℂ) (c r v : Space → ℂ)
    (a : ℝ) (ξ : Space) :
    backwardFourierShift volume c (joinWaveCommutatorSymbol true r m a) v ξ =
      complexConvolution c (fun η ↦ m (a, η) * (r η * v η)) ξ := by
  unfold backwardFourierShift complexConvolution
  apply integral_congr_ae
  exact .of_forall fun z ↦ by simp only [joinWaveCommutatorSymbol, ite_true]; ring

private theorem joinFull_mainJet (h δ a : ℝ)
    (ha : 1 < Real.log (sourceScheduleScale h δ a)⁻¹) (ξ : Space) :
    joinWaveDecay_mainJet h δ 0 (a, ξ) = joinSymbol h δ (a, ξ) ∧
      joinWaveDecay_mainJet h δ 1 (a, ξ) = joinSymbolDt h δ (a, ξ) ∧
      joinWaveDecay_mainJet h δ 2 (a, ξ) = joinSymbolDtt h δ (a, ξ) := by
  have h₀ := joinWaveDecay_mainJet_eq_iteratedDeriv (h := h) (δ := δ) (q := (a, ξ)) 0
    (by simpa using zero_lt_one.trans ha)
  have h₁ := joinWaveDecay_mainJet_eq_iteratedDeriv (h := h) (δ := δ) (q := (a, ξ)) 1
    (by simpa using ha)
  have h₂ := joinWaveDecay_mainJet_eq_iteratedDeriv (h := h) (δ := δ) (q := (a, ξ)) 2
    (by simpa using ha)
  exact ⟨by simpa only [iteratedDeriv_zero] using h₀,
    by simpa only [iteratedDeriv_one, joinSymbolDt] using h₁,
    by simpa only [show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero,
      joinSymbolDtt, joinSymbolDt] using h₂⟩

private theorem joinFull_errorJet {ρ : 𝓢(Space, ℂ)} (he : Function.Even ρ)
    (hr : ∀ x, (ρ x).im = 0) {h δ a : ℝ} (hh : 0 < h)
    (ha : 1 < Real.log (sourceScheduleScale h δ a)⁻¹) (i : ℕ) (ξ : Space) :
    (joinWaveDecay_errorJet ρ h δ i (a, ξ) : ℂ) =
      iteratedDeriv i (fun s ↦ joinError ρ h δ s ξ) a := by
  rw [joinWaveDecay_errorJet_eq_iteratedDeriv hh ρ i ha]
  exact (Complex.conj_eq_iff_re.mp (Complex.conj_eq_iff_im.mpr
    (im_iteratedDeriv_joinError_eq_zero he hr i ξ)))

/-- The varying-coefficient slots of the full commutator, ordered as transport,
first-order spatial bracket, and second-order spatial bracket. -/
abbrev JoinFullSlot := I₁ ⊕ (I₁ ⊕ I₂)

/-- Only the transport slots use an input multiplier without an output subtraction. -/
@[expose] def joinFullOneSided : JoinFullSlot → Bool :=
  Sum.elim (fun _ ↦ true) (fun _ ↦ false)

/-- The velocity is used in the first spatial bracket. -/
@[expose] def joinFullInput (w wDt : ST → ℂ) : JoinFullSlot → ST → ℂ :=
  Sum.elim (fun _ ↦ w) (Sum.elim (fun _ ↦ wDt) (fun _ ↦ w))

/-- The pure time derivatives act on twice the velocity and on the field. -/
@[expose] def joinFullTimeInput (w wDt : ST → ℂ) : Fin 2 → ST → ℂ :=
  Fin.cases (fun q ↦ (2 : ℝ) • wDt q) (fun _ ↦ w)

/-- The unscaled differential symbols in the cycles convention. -/
@[expose] def joinFullSymbol : JoinFullSlot → Space → ℂ :=
  Sum.elim joinT1Symbol (Sum.elim joinT1Symbol joinT2Symbol)

/-- The orders used to bound the unscaled differential symbols. -/
@[expose] def joinFullOrder : JoinFullSlot → ℕ :=
  Sum.elim (fun _ ↦ 1) (Sum.elim (fun _ ↦ 1) (fun _ ↦ 2))

/-- The compact physical coefficients shared by the time transport and the
first spatial bracket, together with those of the second spatial bracket. -/
@[expose] def joinFullPhysical (f₁ : I₁ → ℝ → Space → ℂ)
    (f₂ : I₂ → ℝ → Space → ℂ) : JoinFullSlot → ℝ → Space → ℂ :=
  Sum.elim f₁ (Sum.elim f₁ f₂)

/-- The Fourier density of a physical coefficient in the cycles convention. -/
@[expose] def joinFullDensity (f : ℝ → Space → ℂ) (q : ST) : ℂ := 𝓕 (f q.1) q.2

/-- The constant-in-space transport multiplier left by the zero-shift atom. -/
@[expose] def joinFullConstantSymbol (b₁ : I₁ → ℝ → ℝ) (q : ST) : ℂ :=
  ∑ i : I₁, (b₁ i q.1 : ℂ) * joinT1Symbol i q.2

private theorem joinFull_transport_symbol_sum (c : I₁ → ST → ℂ) (q : ST) (η : Space) :
    joinMainTransportSymbol c q η = ∑ i : I₁, c i q * joinT1Symbol i η := by
  rw [Fintype.sum_option]
  simp only [joinMainTransportSymbol, joinT1Symbol, Option.elim_none, mul_one]

private theorem joinFull_symbol_bounds (i : JoinFullSlot) :
    Measurable (joinFullSymbol i) ∧ ∀ η, ‖joinFullSymbol i η‖ ≤ λ₀ η ^ joinFullOrder i := by
  rcases i with i | (i | i)
  · exact joinWaveDecay_differential_symbol_bounds.1 i
  · exact joinWaveDecay_differential_symbol_bounds.1 i
  · exact joinWaveDecay_differential_symbol_bounds.2 i

private theorem joinFull_time_input (w wDt : ST → ℂ) :
    joinFullTimeInput w wDt 0 = (fun q ↦ (2 : ℝ) • wDt q) ∧
      joinFullTimeInput w wDt 1 = w := ⟨rfl, rfl⟩

/-- A pre-cutoff summand in the exact spectral expansion, using the main or
truncation family of time jets. -/
@[expose] def joinFullShift (f₁ : I₁ → ℝ → Space → ℂ) (f₂ : I₂ → ℝ → Space → ℂ)
    (w wDt : ST → ℂ) (m : ℕ → ST → ℝ) (i : JoinFullSlot) (q : ST) : ℂ :=
  backwardFourierShift volume (𝓕 (joinFullPhysical f₁ f₂ i q.1))
    (joinWaveCommutatorSymbol (joinFullOneSided i) (joinFullSymbol i)
      (fun x ↦ (m (if joinFullOneSided i then 1 else 0) x : ℂ)) q.1)
    (fun η ↦ joinFullInput w wDt i (q.1, η)) q.2

private theorem joinFull_shift_slice {c : 𝓢(Space, ℂ)} {u r : Space → ℂ}
    (hu : Measurable u) (hr : Measurable r) (hR : ∀ ξ, ‖r ξ‖ ≤ λ₀ ξ ^ 2)
    (hu₂ : MemLp (fun ξ ↦ (λ₀ ξ)⁻¹ • u ξ) 2 volume)
    {m : ST → ℂ} (a : ℝ) (hm : Measurable (fun ξ ↦ m (a, ξ)))
    {B : ℝ} (hB : ∀ ξ, ‖m (a, ξ)‖ ≤ B) (side : Bool) :
    let g := fun ξ ↦ r ξ * u ξ
    let v := fun ξ ↦ m (a, ξ) * g ξ
    (∀ ξ, Integrable (fun z ↦ c z * v (ξ - z))) ∧
    (∀ ξ, Integrable (fun z ↦ c z * g (ξ - z))) ∧
    MemLp (fun ξ ↦ (λ₀ ξ ^ 3)⁻¹ •
      backwardFourierShift volume c (joinWaveCommutatorSymbol side r m a) u ξ) 2 volume := by
  intro g v
  have hg := joinFull_mul hu hr hu₂ (B := 1) (fun ξ ↦ by rw [one_mul]; exact hR ξ)
  have hv := joinFull_mul_bounded hm hg hB
  have hmoment : Integrable (fun z ↦ λ₀ z ^ 3 * ‖c z‖) := by
    simpa only [FourierTransform.fourier_fourierInv_eq, pow_zero, one_smul]
      using integrable_join_cycles_schwartz_coeff_moment (𝓕⁻ c) 0 3
  refine ⟨joinFull_convolution_integrable c hv, joinFull_convolution_integrable c hg, ?_⟩
  have hpre := (joinFull_convolution c.continuous.measurable hmoment hv).2
  cases side
  · have hpost := joinFull_mul_bounded hm (joinFull_convolution c.continuous.measurable hmoment hg).2 hB
    refine MemLp.ae_eq (.of_forall fun ξ ↦ ?_) (hpre.sub hpost)
    change (λ₀ ξ ^ 3)⁻¹ • complexConvolution c v ξ -
      (λ₀ ξ ^ 3)⁻¹ • (m (a, ξ) * complexConvolution c g ξ) = _
    dsimp only
    rw [← smul_sub, joinFull_shift_bracket m c r u a ξ
      (joinFull_convolution_integrable c hv ξ) (joinFull_convolution_integrable c hg ξ)]
  · simpa only [joinFull_shift_transport] using hpre

private theorem joinFull_pureTime_slice {w m : Space → ℂ} (hw : Measurable w) (hm : Measurable m)
    (hw₂ : MemLp (fun ξ ↦ (λ₀ ξ)⁻¹ • w ξ) 2 volume)
    {B : ℝ} (hB : ∀ ξ, ‖m ξ‖ ≤ B) :
    MemLp (fun ξ ↦ (λ₀ ξ ^ 3)⁻¹ • (m ξ * w ξ)) 2 volume := by
  have hB₀ := (norm_nonneg _).trans (hB 0)
  exact joinFull_mul hw hm hw₂ (fun ξ ↦ (hB ξ).trans
    (le_mul_of_one_le_right hB₀ (one_le_pow₀ (one_le_japaneseBracket ξ))))

private theorem joinFull_const_transport_sum (b₁ : I₁ → ℝ → ℝ)
    (e w : ST → ℂ) (x : ST) :
    (∑ i : I₁, (b₁ i x.1 : ℂ) * (e x * (joinTransportSymbol i x.2 * w x))) =
      joinFullConstantSymbol b₁ x * (e x * w x) := by
  rw [joinFullConstantSymbol, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  change (b₁ i x.1 : ℂ) * (e x * (joinT1Symbol i x.2 * w x)) = _
  ring

/-- The diagonal time terms and the three varying-coefficient families for
one multiplier and its first two time jets. -/
@[expose] def joinFullVarying (f₁ : I₁ → ℝ → Space → ℂ) (f₂ : I₂ → ℝ → Space → ℂ)
    (w wDt : ST → ℂ) (m : ℕ → ST → ℝ) (q : ST) : ℂ :=
  (∑ k : Fin 2, m (k.val + 1) q • joinFullTimeInput w wDt k q) +
    ∑ i : JoinFullSlot, joinFullShift f₁ f₂ w wDt m i q

private theorem joinFull_slice_data
    (f₁ : I₁ → ℝ → Space → ℂ) (f₂ : I₂ → ℝ → Space → ℂ)
    {w wDt : ST → ℂ} (hw : Measurable w) (hwDt : Measurable wDt)
    (m : ℕ → ST → ℝ) (hm : ∀ j, Measurable (m j)) (a : ℝ)
    (hf : ∀ i : JoinFullSlot, ContDiff ℝ ∞ (joinFullPhysical f₁ f₂ i a) ∧
      HasCompactSupport (joinFullPhysical f₁ f₂ i a))
    (hw₂ : MemLp (fun ξ ↦ (λ₀ ξ)⁻¹ • w (a, ξ)) 2 volume)
    (hwDt₂ : MemLp (fun ξ ↦ (λ₀ ξ)⁻¹ • wDt (a, ξ)) 2 volume)
    (hB : ∀ j : ℕ, j ≤ 2 → ∃ B : ℝ, ∀ ξ, ‖(m j (a, ξ) : ℂ)‖ ≤ B) :
    let g := fun (i : JoinFullSlot) (ξ : Space) ↦
      joinFullSymbol i ξ * joinFullInput w wDt i (a, ξ)
    let v := fun (i : JoinFullSlot) (ξ : Space) ↦
      (m (if joinFullOneSided i then 1 else 0) (a, ξ) : ℂ) * g i ξ
    (∀ i ξ, Integrable (fun z ↦ 𝓕 (joinFullPhysical f₁ f₂ i a) z * v i (ξ - z))) ∧
    (∀ i ξ, Integrable (fun z ↦ 𝓕 (joinFullPhysical f₁ f₂ i a) z * g i (ξ - z))) ∧
    MemLp (fun ξ ↦ (λ₀ ξ ^ 3)⁻¹ • joinFullVarying f₁ f₂ w wDt m (a, ξ)) 2 volume := by
  intro g v
  have hdata (i : JoinFullSlot) : Measurable (fun ξ ↦ joinFullInput w wDt i (a, ξ)) ∧
      MemLp (fun ξ ↦ (λ₀ ξ)⁻¹ • joinFullInput w wDt i (a, ξ)) 2 volume := by
    rcases i with i | (i | i)
    · exact ⟨hw.comp (measurable_const.prodMk measurable_id), hw₂⟩
    · exact ⟨hwDt.comp (measurable_const.prodMk measurable_id), hwDt₂⟩
    · exact ⟨hw.comp (measurable_const.prodMk measurable_id), hw₂⟩
  have hshift (i : JoinFullSlot) :
      (∀ ξ, Integrable (fun z ↦ 𝓕 (joinFullPhysical f₁ f₂ i a) z * v i (ξ - z))) ∧
      (∀ ξ, Integrable (fun z ↦ 𝓕 (joinFullPhysical f₁ f₂ i a) z * g i (ξ - z))) ∧
      MemLp (fun ξ ↦ (λ₀ ξ ^ 3)⁻¹ • joinFullShift f₁ f₂ w wDt m i (a, ξ)) 2 volume := by
    let j := if joinFullOneSided i then 1 else 0
    obtain ⟨B, hBound⟩ := hB j (by unfold j; split <;> decide)
    let c := (hf i).2.toSchwartzMap (hf i).1
    have horder (ξ : Space) : ‖joinFullSymbol i ξ‖ ≤ λ₀ ξ ^ 2 :=
      ((joinFull_symbol_bounds i).2 ξ).trans (pow_le_pow_right₀ (one_le_japaneseBracket ξ)
        (by rcases i with i | (i | i) <;> simp [joinFullOrder]))
    have hs := joinFull_shift_slice (c := 𝓕 c) (hdata i).1 (joinFull_symbol_bounds i).1 horder
      (hdata i).2 (m := fun q ↦ (m j q : ℂ)) a
      ((Complex.continuous_ofReal.measurable.comp (hm j)).comp
        (measurable_const.prodMk measurable_id)) hBound (joinFullOneSided i)
    have hc : (c : Space → ℂ) = joinFullPhysical f₁ f₂ i a := rfl
    simpa only [SchwartzMap.fourier_coe, hc, joinFullShift, g, v, j] using hs
  refine ⟨fun i ↦ (hshift i).1, fun i ↦ (hshift i).2.1, ?_⟩
  have htime (k : Fin 2) :
      MemLp (fun ξ ↦ (λ₀ ξ ^ 3)⁻¹ • (m (k.val + 1) (a, ξ) •
        joinFullTimeInput w wDt k (a, ξ))) 2 volume := by
    obtain ⟨B, hb⟩ := hB (k.val + 1) (by omega)
    have hm' : Measurable (fun ξ : Space ↦ (m (k.val + 1) (a, ξ) : ℂ)) :=
      (Complex.continuous_ofReal.measurable.comp (hm (k.val + 1))).comp
      (measurable_const.prodMk (measurable_id : Measurable (id : Space → Space)))
    have hinputs : ∀ k : Fin 2, Measurable (fun ξ ↦ joinFullTimeInput w wDt k (a, ξ)) ∧
        MemLp (fun ξ ↦ (λ₀ ξ)⁻¹ • joinFullTimeInput w wDt k (a, ξ)) 2 volume := by
      refine Fin.cases ?_ (fun j ↦ ?_)
      · rw [(joinFull_time_input w wDt).1]
        have hs : Measurable (fun ξ : Space ↦ wDt (a, ξ)) :=
          hwDt.comp (measurable_const.prodMk measurable_id)
        refine ⟨hs.const_smul (2 : ℝ), ?_⟩
        exact MemLp.ae_eq (.of_forall fun ξ ↦ smul_comm (2 : ℝ) _ _) (hwDt₂.const_smul (2 : ℝ))
      · exact ⟨hw.comp (measurable_const.prodMk measurable_id), hw₂⟩
    simpa only [Complex.real_smul] using joinFull_pureTime_slice (hinputs k).1 hm' (hinputs k).2 hb
  have h := (memLp_finsetSum' Finset.univ (fun k _ ↦ htime k)).add
    (memLp_finsetSum' Finset.univ (fun i _ ↦ (hshift i).2.2))
  refine MemLp.ae_eq (.of_forall fun ξ ↦ ?_) h
  simp only [Pi.add_apply, Finset.sum_apply, joinFullVarying, smul_add, Finset.smul_sum]

private theorem joinFull_const_slice (b₁ : I₁ → ℝ → ℝ) (a : ℝ) {w m : Space → ℂ}
    (hw : Measurable w) (hm : Measurable m)
    (hw₂ : MemLp (fun ξ ↦ (λ₀ ξ)⁻¹ • w ξ) 2 volume)
    {B : ℝ} (hB : ∀ ξ, ‖m ξ‖ ≤ B) :
    MemLp (fun ξ ↦ (λ₀ ξ ^ 3)⁻¹ • (joinFullConstantSymbol b₁ (a, ξ) * (m ξ * w ξ)))
      2 volume := by
  let r (ξ : Space) := joinFullConstantSymbol b₁ (a, ξ)
  have hr : Measurable r :=
    Finset.measurable_sum _ fun i _ ↦
      (joinWaveDecay_differential_symbol_bounds.1 i).1.const_mul (b₁ i a : ℂ)
  have hn (ξ : Space) : ‖r ξ‖ ≤ (∑ i : I₁, ‖(b₁ i a : ℂ)‖) * λ₀ ξ := by
    rw [Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_joinTransportSymbol_le i ξ) (norm_nonneg _))
  have h₀ : 0 ≤ ∑ i : I₁, ‖(b₁ i a : ℂ)‖ := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  have h := joinFull_mul hw (hr.mul hm) hw₂ (B := (∑ i : I₁, ‖(b₁ i a : ℂ)‖) * B)
    (fun ξ ↦ by
      rw [Pi.mul_apply, norm_mul]
      have hn' := mul_le_mul (hn ξ) (hB ξ) (norm_nonneg _) (mul_nonneg h₀ (japaneseBracket_pos ξ).le)
      calc
        _ ≤ ((∑ i : I₁, ‖(b₁ i a : ℂ)‖) * B) * λ₀ ξ := hn'.trans_eq (by ring)
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (by
            simpa only [pow_one] using
              pow_le_pow_right₀ (one_le_japaneseBracket ξ) (show (1 : ℕ) ≤ 2 by decide))
          (mul_nonneg h₀ ((norm_nonneg _).trans (hB 0))))
  simpa only [r, Pi.mul_apply, mul_assoc] using h

private theorem joinFull_main_slice
    (f₁ : I₁ → ℝ → Space → ℂ) (f₂ : I₂ → ℝ → Space → ℂ) (b₁ : I₁ → ℝ → ℝ)
    (w wDt : ST → ℂ) (h δ a : ℝ) (ha : 1 < Real.log (sourceScheduleScale h δ a)⁻¹)
    (ξ : Space)
    (hi : ∀ i : JoinFullSlot,
      Integrable (fun z ↦ 𝓕 (joinFullPhysical f₁ f₂ i a) z *
        ((joinWaveDecay_mainJet h δ (if joinFullOneSided i then 1 else 0) (a, ξ - z) : ℂ) *
          (joinFullSymbol i (ξ - z) * joinFullInput w wDt i (a, ξ - z)))))
    (ho : ∀ i : JoinFullSlot,
      Integrable (fun z ↦ 𝓕 (joinFullPhysical f₁ f₂ i a) z *
        (joinFullSymbol i (ξ - z) * joinFullInput w wDt i (a, ξ - z)))) :
    joinMainCommutator h δ (fun i ↦ joinFullDensity (f₁ i))
      (fun i ↦ joinFullDensity (f₂ i)) (fun i s ↦ (b₁ i s : ℂ)) w wDt (a, ξ) =
    joinFullVarying f₁ f₂ w wDt (joinWaveDecay_mainJet h δ) (a, ξ) +
      joinFullConstantSymbol b₁ (a, ξ) * (joinWaveDecay_mainJet h δ 1 (a, ξ) • w (a, ξ)) := by
  let m := joinWaveDecay_mainJet h δ
  let c := fun i ↦ joinFullDensity (f₁ i)
  have htransport (z : Space) :
      joinMainTransportSymbol c (a, z) (ξ - z) *
        (joinSymbolDt h δ (a, ξ - z) • w (a, ξ - z)) =
      ∑ i : I₁, c i (a, z) * ((m 1 (a, ξ - z) : ℂ) *
        (joinT1Symbol i (ξ - z) * w (a, ξ - z))) := by
    rw [joinFull_transport_symbol_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [show m 1 (a, ξ - z) = _ from (joinFull_mainJet h δ a ha (ξ - z)).2.1,
      Complex.real_smul]
    ring
  have hti (i : I₁) : Integrable (fun z ↦ c i (a, z) *
      ((m 1 (a, ξ - z) : ℂ) * (joinT1Symbol i (ξ - z) * w (a, ξ - z)))) := hi (.inl i)
  have ht : Integrable (fun z ↦ joinMainTransportSymbol c (a, z) (ξ - z) *
      (joinSymbolDt h δ (a, ξ - z) • w (a, ξ - z))) :=
    (integrable_finsetSum Finset.univ fun i _ ↦ hti i).congr (.of_forall fun z ↦ (htransport z).symm)
  have hte :
      (∫ z, joinMainTransportSymbol c (a, z) (ξ - z) *
        (joinSymbolDt h δ (a, ξ - z) • w (a, ξ - z))) =
      ∑ i : I₁, joinFullShift f₁ f₂ w wDt m (.inl i) (a, ξ) := by
    simp_rw [htransport]
    rw [integral_finsetSum _ (fun i _ ↦ hti i)]
    apply Finset.sum_congr rfl
    intro i _
    exact (joinFull_shift_transport (fun q ↦ (m 1 q : ℂ)) (𝓕 (f₁ i a))
      (joinT1Symbol i) (fun η ↦ w (a, η)) a ξ).symm
  have hbr (i : JoinFullSlot) (hs : joinFullOneSided i = false) :
      joinFullShift f₁ f₂ w wDt m i (a, ξ) =
      joinSpatialCommutator h δ a (joinFullDensity (joinFullPhysical f₁ f₂ i))
        (joinFullInput w wDt i) (joinFullSymbol i) ξ := by
    have hi' := hi i
    rw [hs] at hi'
    simp only [Bool.false_eq_true, ite_false] at hi'
    rw [joinFullShift, hs, ite_eq_right Bool.false_ne_true,
      joinFull_shift_bracket _ _ _ _ _ _ hi' (ho i), joinSpatialCommutator]
    simp only [joinFullDensity, m, (joinFull_mainJet h δ a ha _).1, mul_left_comm]
  have htm := joinMainTimeTerms_apply_of_integrable h δ c (fun i s ↦ (b₁ i s : ℂ)) w wDt (a, ξ) ht
  have hb₁ (i : I₁) := hbr (.inr (.inl i)) rfl
  have hb₂ (i : I₂) := hbr (.inr (.inr i)) rfl
  change joinMainTimeTerms h δ c _ w wDt (a, ξ) + joinT1T2Bracket h δ c _ wDt w (a, ξ) =
    joinFullVarying f₁ f₂ w wDt m (a, ξ) +
      joinFullConstantSymbol b₁ (a, ξ) * (m 1 (a, ξ) • w (a, ξ))
  rw [htm, hte, joinFullVarying, Fin.sum_univ_two, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [joinFull_time_input, Fin.val_zero, Fin.val_one, zero_add, m,
    (joinFull_mainJet h δ a ha ξ).2.1, (joinFull_mainJet h δ a ha ξ).2.2, ← mul_smul]
  simp only [m] at hb₁ hb₂
  simp only [hb₁, hb₂, joinFullPhysical, joinFullInput, joinFullSymbol, Sum.elim_inl, Sum.elim_inr,
    joinT1T2Bracket, joinFull_transport_symbol_sum, joinFullConstantSymbol, c]
  rw [mul_comm (joinSymbolDt h δ (a, ξ)) 2]
  abel

private theorem joinFull_error_slice {ρ : 𝓢(Space, ℂ)} (he : Function.Even ρ)
    (hr : ∀ x, (ρ x).im = 0) (f₁ : I₁ → ℝ → Space → ℂ) (f₂ : I₂ → ℝ → Space → ℂ)
    (b₁ : I₁ → ℝ → ℝ) (w wDt : ST → ℂ) {h δ a : ℝ} (hh : 0 < h)
    (ha : 1 < Real.log (sourceScheduleScale h δ a)⁻¹) (ξ : Space)
    (hi : ∀ i : JoinFullSlot,
      Integrable (fun z ↦ 𝓕 (joinFullPhysical f₁ f₂ i a) z *
        ((joinWaveDecay_errorJet ρ h δ (if joinFullOneSided i then 1 else 0) (a, ξ - z) : ℂ) *
          (joinFullSymbol i (ξ - z) * joinFullInput w wDt i (a, ξ - z)))))
    (ho : ∀ i : JoinFullSlot,
      Integrable (fun z ↦ 𝓕 (joinFullPhysical f₁ f₂ i a) z *
        (joinFullSymbol i (ξ - z) * joinFullInput w wDt i (a, ξ - z)))) :
    joinTruncationCommutator ρ h δ (fun i ↦ joinFullDensity (f₁ i))
      (fun i ↦ joinFullDensity (f₂ i)) b₁ w wDt (a, ξ) =
    joinFullVarying f₁ f₂ w wDt (joinWaveDecay_errorJet ρ h δ) (a, ξ) +
      joinFullConstantSymbol b₁ (a, ξ) * (joinWaveDecay_errorJet ρ h δ 1 (a, ξ) • w (a, ξ)) := by
  let m := joinWaveDecay_errorJet ρ h δ
  have hm₀ (η : Space) : (m 0 (a, η) : ℂ) = joinError ρ h δ a η := by
    simpa only [iteratedDeriv_zero] using joinFull_errorJet he hr hh ha 0 η
  have hm₁ (η : Space) : (m 1 (a, η) : ℂ) = deriv (fun s ↦ joinError ρ h δ s η) a := by
    simpa only [iteratedDeriv_one] using joinFull_errorJet he hr hh ha 1 η
  have hm₂ (η : Space) : (m 2 (a, η) : ℂ) = iteratedDeriv 2 (fun s ↦ joinError ρ h δ s η) a :=
    joinFull_errorJet he hr hh ha 2 η
  have ht (i : I₁) :
      joinFullShift f₁ f₂ w wDt m (.inl i) (a, ξ) =
      complexConvolution (𝓕 (f₁ i a)) (fun η ↦
        deriv (fun s ↦ joinError ρ h δ s η) a * (joinTransportSymbol i η * w (a, η))) ξ := by
    change backwardFourierShift volume _ (joinWaveCommutatorSymbol true _ _ _) _ _ = _
    rw [joinFull_shift_transport]
    change complexConvolution (𝓕 (f₁ i a)) (fun η ↦
      (m 1 (a, η) : ℂ) * (joinTransportSymbol i η * w (a, η))) ξ = _
    simp only [hm₁]
  have hbr (i : JoinFullSlot) (hs : joinFullOneSided i = false) :
      joinFullShift f₁ f₂ w wDt m i (a, ξ) =
      joinTruncationBracket (fun q ↦ joinError ρ h δ q.1 q.2)
        (joinFullDensity (joinFullPhysical f₁ f₂ i)) (fun q ↦ joinFullSymbol i q.2)
        (joinFullInput w wDt i) (a, ξ) := by
    have hi' := hi i
    rw [hs] at hi'
    simp only [Bool.false_eq_true, ite_false] at hi'
    rw [joinFullShift, hs, ite_eq_right Bool.false_ne_true,
      joinFull_shift_bracket _ _ _ _ _ _ hi' (ho i)]
    simp only [joinTruncationBracket, joinFullDensity, hm₀]
  change _ = joinFullVarying f₁ f₂ w wDt m (a, ξ) +
    joinFullConstantSymbol b₁ (a, ξ) * (m 1 (a, ξ) • w (a, ξ))
  have hconst := joinFull_const_transport_sum b₁
    (fun q ↦ deriv (fun s ↦ joinError ρ h δ s q.2) q.1) w (a, ξ)
  simp only [joinTruncationCommutator, Pi.add_apply, Finset.sum_apply, joinTruncationTransport,
    Finset.sum_add_distrib, hconst, joinFullDensity,
    joinFullVarying, Fin.sum_univ_two, Fintype.sum_sum_type, joinFull_time_input,
    Fin.val_zero, Fin.val_one, zero_add, Complex.real_smul, ht]
  simp_rw [hbr (.inr (.inl _)) rfl, hbr (.inr (.inr _)) rfl]
  simp only [joinFullPhysical, joinFullInput, joinFullSymbol, Sum.elim_inl, Sum.elim_inr,
    hm₁, hm₂, Complex.ofReal_ofNat]
  ring

local notation "τ" => fun b : ℝ ↦ Measure.restrict (volume : Measure ℝ) (Ioi b)
local notation "μtail" => fun b : ℝ ↦ Measure.prod (τ b) (volume : Measure Space)

/-- The full localized commutator has the exact spectral expansion used by
`joinWaveDecay_of_logarithmic_expansion`. The two terms on the left
separate the varying Fourier densities and the constant coefficient atom. -/
theorem joinOuterCutoff_joinFullCommutator_ae_expansion
    {h δ b : ℝ} (hh : 0 < h) (hδ : 0 < δ)
    (hb : 1 ≤ Real.log (sourceScheduleScale h δ b)⁻¹)
    (ρ χ : 𝓢(Space, ℂ)) (hρ : (ρ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ ↦ 1)
    (hρe : Function.Even ρ) (hρr : ∀ x, (ρ x).im = 0)
    (f₁ : I₁ → ℝ → Space → ℂ) (f₂ : I₂ → ℝ → Space → ℂ) (b₁ : I₁ → ℝ → ℝ)
    (hf : ∀ i : JoinFullSlot, ∀ᵐ a ∂τ b, ContDiff ℝ ∞ (joinFullPhysical f₁ f₂ i a) ∧
      HasCompactSupport (joinFullPhysical f₁ f₂ i a))
    {w wDt : ST → ℂ} (hw : Measurable w) (hwDt : Measurable wDt)
    (hw₂ : MemLp (fun q ↦ (λ₀ q.2)⁻¹ • w q) 2 (μtail b))
    (hwDt₂ : MemLp (fun q ↦ (λ₀ q.2)⁻¹ • wDt q) 2 (μtail b)) :
    let p := joinWaveDecay_mainJet h δ
    let e := joinWaveDecay_errorJet ρ h δ
    ∀ᵐ q ∂μtail b,
      joinOuterCutoff χ (joinFullVarying f₁ f₂ w wDt p + joinFullVarying f₁ f₂ w wDt e) q +
        joinOuterCutoff χ (fun x ↦ joinFullConstantSymbol b₁ x * ((p 1 x + e 1 x) • w x)) q =
      joinOuterCutoff χ (joinMainCommutator h δ (fun i ↦ joinFullDensity (f₁ i))
        (fun i ↦ joinFullDensity (f₂ i)) (fun i a ↦ (b₁ i a : ℂ)) w wDt +
        joinTruncationCommutator ρ h δ (fun i ↦ joinFullDensity (f₁ i))
          (fun i ↦ joinFullDensity (f₂ i)) b₁ w wDt) q := by
  intro p e
  have hlog : ∀ᵐ a ∂τ b, 1 < Real.log (sourceScheduleScale h δ a)⁻¹ := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := b))]
      with a ha
    rw [log_inv_sourceScheduleScale hh] at hb ⊢
    exact hb.trans_lt (add_lt_add_left (mul_lt_mul_of_pos_left ha hδ) _)
  have hd (u : ST → ℂ) (hu : Measurable u)
      (hu₂ : MemLp (fun q ↦ (λ₀ q.2)⁻¹ • u q) 2 (μtail b)) :
      ∀ᵐ a ∂τ b, MemLp (fun ξ ↦ (λ₀ ξ)⁻¹ • u (a, ξ)) 2 volume :=
    ((memLp_two_prod_iff_slice
      ((lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd).inv.smul hu)).mp hu₂).1
  obtain ⟨C, _, hC⟩ := exists_joinWaveDecay_mainJet_time_bounds (δ := δ) hh
  have hpB (a : ℝ) (j : ℕ) (hj : j ≤ 2) : ∃ B : ℝ, ∀ ξ, ‖(p j (a, ξ) : ℂ)‖ ≤ B := by
    by_cases hj₀ : j = 0
    · subst j
      exact ⟨1, fun ξ ↦ by
        simpa only [Complex.norm_real] using (joinWaveDecay_mainJet_zero_bounds (δ := δ) hh).1 (a, ξ)⟩
    · have hj' : j ∈ ({1, 2} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        omega
      exact ⟨C, fun ξ ↦ by simpa only [Complex.norm_real] using (hC j hj').1 (a, ξ)⟩
  have heB (i : ℕ) : ∀ᵐ a ∂τ b, ∃ B : ℝ, ∀ ξ, ‖(e i (a, ξ) : ℂ)‖ ≤ B := by
    obtain ⟨B, _, hB⟩ := exists_joinWaveDecay_errorJet_bounds hh ρ hρ hlog i 0 0
    filter_upwards [hB] with a ha
    exact ⟨B, fun ξ ↦ by
      simpa only [Complex.norm_real, Nat.cast_zero, Real.rpow_zero, pow_zero, inv_one, mul_one]
        using ha ξ⟩
  have hgood := hlog.and ((ae_all_iff.mpr hf).and
    ((hd w hw hw₂).and ((hd wDt hwDt hwDt₂).and (ae_all_iff.mpr heB))))
  filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := τ b)
    (ν := (volume : Measure Space))).ae hgood] with q hq
  obtain ⟨ha, hfa, hwa, hwDa, hea⟩ := hq
  let a := q.1
  obtain ⟨hpi, hpo, hpV⟩ := joinFull_slice_data f₁ f₂ hw hwDt p
    (measurable_joinWaveDecay_mainJet h δ) a hfa hwa hwDa (hpB a)
  obtain ⟨hei, heo, heV⟩ := joinFull_slice_data f₁ f₂ hw hwDt e
    (measurable_joinWaveDecay_errorJet ρ h δ) a hfa hwa hwDa (fun j _ ↦ hea j)
  let cv (ξ : Space) := joinFullConstantSymbol b₁ (a, ξ) * ((p 1 (a, ξ) + e 1 (a, ξ)) • w (a, ξ))
  have hc (m : ℕ → ST → ℝ) (hm : Measurable (m 1))
      (hB : ∃ B : ℝ, ∀ ξ, ‖(m 1 (a, ξ) : ℂ)‖ ≤ B) :
      MemLp (fun ξ ↦ (λ₀ ξ ^ 3)⁻¹ •
        (joinFullConstantSymbol b₁ (a, ξ) * (m 1 (a, ξ) • w (a, ξ)))) 2 volume := by
    obtain ⟨B, hB⟩ := hB
    have hms : Measurable (fun ξ : Space ↦ (m 1 (a, ξ) : ℂ)) :=
      (Complex.continuous_ofReal.measurable.comp hm).comp (measurable_const.prodMk measurable_id)
    have hws : Measurable (fun ξ : Space ↦ w (a, ξ)) :=
      hw.comp (measurable_const.prodMk measurable_id)
    simpa only [Complex.real_smul] using joinFull_const_slice b₁ a hws hms hwa hB
  have hc' : MemLp (fun ξ ↦ (λ₀ ξ ^ 3)⁻¹ • cv ξ) 2 volume := by
    refine MemLp.ae_eq (.of_forall fun ξ ↦ ?_)
      ((hc p (measurable_joinWaveDecay_mainJet h δ 1) (hpB a 1 (by decide))).add
        (hc e (measurable_joinWaveDecay_errorJet ρ h δ 1) (hea 1)))
    simp only [cv, add_smul, mul_add, smul_add, Pi.add_apply]
  let vv := fun ξ ↦ joinFullVarying f₁ f₂ w wDt p (a, ξ) + joinFullVarying f₁ f₂ w wDt e (a, ξ)
  have hv' : MemLp (fun ξ ↦ (λ₀ ξ ^ 3)⁻¹ • vv ξ) 2 volume := by
    exact MemLp.ae_eq (.of_forall fun ξ ↦ (smul_add _ _ _).symm) (hpV.add heV)
  have hintV := joinFull_convolution_integrable (𝓕 χ) hv' q.2
  have hintC := joinFull_convolution_integrable (𝓕 χ) hc' q.2
  simp only [joinOuterCutoff, complexConvolution, ← SchwartzMap.fourier_coe, Pi.add_apply]
  rw [← integral_add hintV hintC]
  apply integral_congr_ae
  exact .of_forall fun z ↦ by
    dsimp only [a, cv, vv]
    rw [joinFull_main_slice f₁ f₂ b₁ w wDt h δ a ha _ (fun i ↦ hpi i _) (fun i ↦ hpo i _),
      joinFull_error_slice hρe hρr f₁ f₂ b₁ w wDt hh ha _ (fun i ↦ hei i _) (fun i ↦ heo i _)]
    simp only [add_smul, mul_add]
    abel

/-- Multiply a physical coefficient by the cycles normalization for its
actual derivative order before taking its spatial Fourier transform. -/
@[expose] def joinFullCyclesPhysical (n : ℕ) (f : ℝ → Space → ℂ) (a : ℝ) (x : Space) : ℂ :=
  joinCyclesCoefficient n (f a x)

/-- The cycles factor can be applied on either side of the spatial Fourier transform. -/
theorem joinFullDensity_cyclesPhysical (n : ℕ) (f : ℝ → Space → ℂ) (q : ST) :
    joinFullDensity (joinFullCyclesPhysical n f) q =
      joinCyclesCoefficient n (joinFullDensity f q) := by
  let k := (2 * Real.pi) ^ n
  change 𝓕 (fun x ↦ k • f q.1 x) q.2 = k • 𝓕 (f q.1) q.2
  rw [Real.fourier_eq', Real.fourier_eq', ← integral_smul]
  exact integral_congr_ae (.of_forall fun x ↦ smul_comm _ _ _)

/-- The time-only zeroth-order coefficient stays unchanged. The time-only
first-order coefficients carry the factor `2π` of the cycles transform. -/
theorem joinFullConstantSymbol_cycles (b₁ : I₁ → ℝ → ℝ) (q : ST) :
    joinFullConstantSymbol (fun i a ↦ joinTransportCoefficientScale i * b₁ i a) q =
      (b₁ none q.1 : ℂ) +
        ∑ i : Fin 3, ((2 * Real.pi : ℝ) : ℂ) * (b₁ (some i) q.1 : ℂ) *
          (Complex.I * (q.2 i : ℂ)) := by
  rw [joinFullConstantSymbol, Fintype.sum_option]
  simp only [joinTransportCoefficientScale, joinT1Symbol, Option.elim_none,
    Option.elim_some, one_mul, mul_one, Complex.ofReal_mul]

/-- The physical spatial-jet bounds persist under the fixed cycles factor. -/
theorem joinFullCyclesPhysical_jet_bound {H : ℝ → ℝ} {b : ℝ} {K : Set Space}
    {f : ℝ → Space → ℂ} (n : ℕ)
    (hf : ∀ᵐ a ∂τ b, ContDiff ℝ ∞ (f a) ∧ tsupport (f a) ⊆ K)
    (hj : ∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ a ∂τ b, ∀ x,
      ‖iteratedFDeriv ℝ j (f a) x‖ ≤ C * H a ^ (-((j : ℝ) / 2))) :
    (∀ᵐ a ∂τ b, ContDiff ℝ ∞ (joinFullCyclesPhysical n f a) ∧
      tsupport (joinFullCyclesPhysical n f a) ⊆ K) ∧
    (∀ j : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ a ∂τ b, ∀ x,
      ‖iteratedFDeriv ℝ j (joinFullCyclesPhysical n f a) x‖ ≤
        C * H a ^ (-((j : ℝ) / 2))) := by
  let k := (2 * Real.pi) ^ n
  refine ⟨hf.mono fun a ha ↦ ⟨ha.1.const_smul k, (tsupport_smul_subset_right (fun _ : Space ↦ k) (f a)).trans ha.2⟩, ?_⟩
  intro j
  obtain ⟨C, hC, hbound⟩ := hj j
  refine ⟨‖k‖ * C, mul_nonneg (norm_nonneg _) hC, ?_⟩
  filter_upwards [hf, hbound] with a ha hab
  intro x
  change ‖iteratedFDeriv ℝ j (fun y ↦ k • f a y) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (ha.1.contDiffAt.of_le (by simp)), norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hab x) (norm_nonneg _)

/-- The localized full joining commutator supplies the terminal decay required
by the `commutator_decay` field of the regular graph join. The physical
coefficients and the constant transport coefficients are in cycles
normalization. The same estimate holds at every spatial order. -/
theorem joinFullCommutator_decay
    {h δ γ b : ℝ} {A t : ℕ → ℝ} (hh : 0 < h) (hδ : 0 < δ)
    (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (hb : 1 ≤ Real.log (sourceScheduleScale h δ b)⁻¹)
    {W : ST → ℝ}
    (hweight : ∀ᵐ q ∂μtail b, (sourceScheduleScale h δ q.1 ^ 4)⁻¹ / 2 ≤ λ₀ q.2 →
      Real.exp (smoothLevelLimit γ (δ / 32) A t q.1) ≤ W q)
    (ρ χ : 𝓢(Space, ℂ)) (hρ : (ρ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ ↦ 1)
    (hρe : Function.Even ρ) (hρr : ∀ x, (ρ x).im = 0)
    (hχ : HasCompactSupport (χ : Space → ℂ))
    (f₁ : I₁ → ℝ → Space → ℂ) (f₂ : I₂ → ℝ → Space → ℂ) (b₁ : I₁ → ℝ → ℝ)
    (hb₁ : ∀ i, Measurable (b₁ i)) {B : ℝ}
    (hb₁B : ∀ᵐ a ∂τ b, ∀ i, ‖b₁ i a‖ ≤ B)
    {K : Set Space} (hK : IsCompact K)
    (hf : ∀ i : JoinFullSlot, Measurable (Function.uncurry (joinFullPhysical f₁ f₂ i)))
    (hfsp : ∀ i : JoinFullSlot, ∀ᵐ a ∂τ b,
      ContDiff ℝ ∞ (joinFullPhysical f₁ f₂ i a) ∧ tsupport (joinFullPhysical f₁ f₂ i a) ⊆ K)
    (hfjet : ∀ (i : JoinFullSlot) (j : ℕ), ∃ B : ℝ, 0 ≤ B ∧ ∀ᵐ a ∂τ b, ∀ x,
      ‖iteratedFDeriv ℝ j (joinFullPhysical f₁ f₂ i a) x‖ ≤
        B * sourceScheduleScale h δ a ^ (-((j : ℝ) / 2)))
    {w wDt : ST → ℂ} (hw : Measurable w) (hwDt : Measurable wDt)
    (hw₂ : MemLp (fun q ↦ (λ₀ q.2)⁻¹ • w q) 2 (μtail b))
    (hwDt₂ : MemLp (fun q ↦ (λ₀ q.2)⁻¹ • wDt q) 2 (μtail b))
    (hwT : MemLp (fun q ↦ (W q * (λ₀ q.2 + (sourceScheduleScale h δ q.1)⁻¹)⁻¹) • w q)
      2 (μtail b))
    (hwDtT : MemLp (fun q ↦ (W q * (λ₀ q.2 + (sourceScheduleScale h δ q.1)⁻¹)⁻¹) • wDt q)
      2 (μtail b)) :
    ∀ n : ℕ, scalarTailDecay (sourceScheduleScale h δ) λ₀ n b volume
      (joinOuterCutoff χ (joinMainCommutator h δ (fun i ↦ joinFullDensity (f₁ i))
        (fun i ↦ joinFullDensity (f₂ i)) (fun i a ↦ (b₁ i a : ℂ)) w wDt +
        joinTruncationCommutator ρ h δ (fun i ↦ joinFullDensity (f₁ i))
          (fun i ↦ joinFullDensity (f₂ i)) b₁ w wDt)) := by
  have huc (i : JoinFullSlot) : Measurable (joinFullInput w wDt i) := by
    rcases i with i | (i | i)
    · exact hw
    · exact hwDt
    · exact hw
  have huv {D : ST → ℝ} (h : MemLp (fun q ↦ D q • w q) 2 (μtail b))
      (hDt : MemLp (fun q ↦ D q • wDt q) 2 (μtail b)) :
      ∀ i : JoinFullSlot, MemLp (fun q ↦ D q • joinFullInput w wDt i q) 2 (μtail b) := by
    rintro (i | (i | i))
    · exact h
    · exact hDt
    · exact h
  have hvt : ∀ k : Fin 2, Measurable (joinFullTimeInput w wDt k) := by
    refine Fin.cases ?_ (fun j ↦ ?_)
    · rw [(joinFull_time_input w wDt).1]
      exact hwDt.const_smul (2 : ℝ)
    · change Measurable w
      exact hw
  have hv {D : ST → ℝ} (h : MemLp (fun q ↦ D q • w q) 2 (μtail b))
      (hDt : MemLp (fun q ↦ D q • wDt q) 2 (μtail b)) :
      ∀ k : Fin 2, MemLp (fun q ↦ D q • joinFullTimeInput w wDt k q) 2 (μtail b) := by
    refine Fin.cases ?_ (fun j ↦ ?_)
    · rw [(joinFull_time_input w wDt).1]
      exact MemLp.ae_eq (.of_forall fun q ↦ smul_comm (2 : ℝ) _ _) (hDt.const_smul (2 : ℝ))
    · exact h
  have hConst : Measurable (joinFullConstantSymbol b₁) := by
    unfold joinFullConstantSymbol
    exact Finset.measurable_sum _ fun i _ ↦
      (Complex.continuous_ofReal.measurable.comp ((hb₁ i).comp measurable_fst)).mul
        ((joinWaveDecay_differential_symbol_bounds.1 i).1.comp measurable_snd)
  have hConstB : ∀ᵐ q ∂μtail b, ‖joinFullConstantSymbol b₁ q‖ ≤ (Fintype.card I₁ * B) * λ₀ q.2 := by
    filter_upwards [(Measure.quasiMeasurePreserving_fst (μ := τ b)
      (ν := (volume : Measure Space))).ae hb₁B] with q hq
    calc
      _ ≤ ∑ i : I₁, B * λ₀ q.2 := (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
        rw [norm_mul, Complex.norm_real]
        exact mul_le_mul (hq i) (norm_joinTransportSymbol_le i q.2) (norm_nonneg _)
          ((norm_nonneg _).trans (hq i)))
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_assoc]
  have hrep := joinOuterCutoff_joinFullCommutator_ae_expansion hh hδ hb ρ χ hρ hρe hρr
    f₁ f₂ b₁ (fun i ↦ (hfsp i).mono fun a ha ↦
      ⟨ha.1, hK.of_isClosed_subset isClosed_closure ha.2⟩) hw hwDt hw₂ hwDt₂
  refine joinWaveDecay_of_logarithmic_expansion Finset.univ hh hδ ht hA hb hweight
    (joinFullInput w wDt) (joinFullTimeInput w wDt)
    (fun i _ ↦ huc i) hvt (fun i _ ↦ huv hw₂ hwDt₂ i) (hv hw₂ hwDt₂)
    (fun i _ ↦ huv hwT hwDtT i) (hv hwT hwDtT)
    hK (joinFullPhysical f₁ f₂) (fun i _ ↦ hf i) (fun i _ ↦ hfsp i) (fun i _ ↦ hfjet i)
    joinFullOneSided joinFullSymbol joinFullOrder (fun i _ ↦ (joinFull_symbol_bounds i).1)
    (fun i _ ↦ (joinFull_symbol_bounds i).2) (joinFullConstantSymbol b₁) hConst hConstB
    ρ hρ (χ.smooth ⊤) hχ ?_
  filter_upwards [hrep] with q hq
  rw [← hq]
  congr 1
  apply congrArg (fun k : Space → ℂ ↦ complexConvolution (𝓕 (χ : Space → ℂ)) k q.2)
  funext ξ
  simp only [joinFullVarying, joinFullShift, Pi.add_apply, Finset.sum_add_distrib]
  abel

end NLW
