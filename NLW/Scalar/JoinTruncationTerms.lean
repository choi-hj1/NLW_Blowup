module

public import NLW.Scalar.JoinErrorDelay
public import NLW.Scalar.JoinedError

import NLW.Scalar.JoinedErrorWeights
import NLW.Scalar.JoinOrderGain
import NLW.Scalar.JoinFar
import NLW.Scalar.SliceMeasurable
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Time terms from the truncation error of the join

The two pure time terms from the localized multiplier's Taylor error are
small in the full fourth-order comparison profile, using the baseline
weighted spatial orders zero and minus one.
-/

public section

open Filter MeasureTheory
open scoped ENNReal FourierTransform SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space

variable {h δ : ℝ}

local notation "H" => sourceScheduleScale h δ
local notation "L" => (fun a : ℝ ↦ Real.log (H a)⁻¹)
local notation "lam" => japaneseBracket

private theorem measurable_truncation_scale : Measurable H :=
  (show Continuous H by unfold sourceScheduleScale; fun_prop).measurable

private theorem measurable_truncation_frequency : Measurable (fun z : ST ↦ lam z.2) :=
  lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd

/-- The time jets of the actual cutoff error are jointly a.e. strongly
measurable on the open logarithmic tail. -/
theorem aestronglyMeasurable_iteratedDeriv_joinError (χ : 𝓢(Space, ℂ))
    {μ : Measure ST} (hh : 0 < h) (ha : ∀ᵐ z ∂μ, 1 < L z.1) (i : ℕ) :
    AEStronglyMeasurable
      (fun z : ST ↦ iteratedDeriv i (fun a ↦ joinError χ h δ a z.2) z.1) μ := by
  cases i with
  | zero =>
    simpa only [iteratedDeriv_zero] using (measurable_joinError χ h δ).aestronglyMeasurable
  | succ i =>
    let P (a : ℝ) (x : Space) : ℂ :=
      ((δ / L a) ^ (i + 1) * joinTimeProfile (i + 1) (Real.log (lam x) / L a - 4) : ℝ)
    have hl : Measurable (fun z : ST ↦ L z.1) :=
      Real.measurable_log.comp (measurable_truncation_scale.comp measurable_fst).inv
    have hp : Measurable (Function.uncurry P) :=
      Complex.continuous_ofReal.measurable.comp
        (((measurable_const.div hl).pow_const (i + 1)).mul
          ((contDiff_joinTimeProfile (i + 1)).continuous.measurable.comp
            (((Real.measurable_log.comp measurable_truncation_frequency).div hl).sub_const 4)))
    have hk : Measurable (Function.uncurry (fun _ : ℝ ↦
        ((𝓕 χ : 𝓢(Space, ℂ)) : Space → ℂ))) :=
      (𝓕 χ : 𝓢(Space, ℂ)).continuous.measurable.comp measurable_snd
    apply ((measurable_complexConvolution hk hp).sub hp).aestronglyMeasurable.congr
    filter_upwards [ha] with z hz
    rw [iteratedDeriv_joinError_eq χ hh (i + 1) hz z.2]
    simp only [Pi.sub_apply, iteratedDeriv_joinSymbol_eq (i + 1) _
      (zero_lt_one.trans hz).ne']
    rfl

/-- Four powers of frequency decay and two extra powers of scale control
the entire comparison profile by the baseline order-minus-one profile
with its scale factor. -/
theorem norm_joinedErrorProfile_mul_le_of_truncation_decay
    {f F₀ : ℝ → ℝ} {v e : ST → ℂ} {z : ST} {D : ℝ} {N R : ℕ}
    (hH₀ : 0 < H z.1) (hH₁ : H z.1 ≤ 1) (hL : 1 ≤ L z.1)
    (hf : Real.exp (f z.1) ≤ Real.exp (F₀ z.1) * H z.1 ^ (-(N : ℝ) / 32))
    (he : H z.1 ^ (-(N : ℝ) / 32) * ‖e z‖ ≤
      D * H z.1 ^ (R + 2) * (lam z.2 ^ (4 : ℕ))⁻¹) :
    ‖joinedErrorProfile H f (fun y ↦ e y * v y) z‖ ≤
      (2 * D * H z.1 ^ R) * ‖(Real.exp (F₀ z.1) * (H z.1 * (lam z.2)⁻¹)) • v z‖ := by
  let x := lam z.2
  have hx : 0 < x := japaneseBracket_pos z.2
  have hlog : 0 ≤ L z.1 := zero_le_one.trans hL
  have ht : 0 ≤ sourceTimeWeight H z.1 := Real.rpow_nonneg hlog _
  have ht' : sourceTimeWeight H z.1 ≤ (H z.1)⁻¹ :=
    (Real.rpow_le_self_of_one_le hL (by norm_num)).trans
      ((Real.log_le_sub_one_of_pos (inv_pos.mpr hH₀)).trans (sub_le_self _ zero_le_one))
  have hd : 0 ≤ d4 (H z.1) x := by unfold d4; positivity
  have hd' : d4 (H z.1) x ≤ 2 * x ^ 4 := by
    have hpow : H z.1 ^ 5 ≤ 1 := pow_le_one₀ hH₀.le hH₁
    have hm : H z.1 ^ 5 * x ≤ x := mul_le_of_le_one_left hx.le hpow
    unfold d4
    rw [two_mul]
    exact add_le_add (one_le_pow₀ (one_le_japaneseBracket z.2))
      (pow_le_pow_left₀ (mul_nonneg (pow_nonneg hH₀.le _) hx.le) hm 4)
  have heb : Real.exp (f z.1) * ‖e z‖ ≤
      Real.exp (F₀ z.1) * (D * H z.1 ^ (R + 2) * (x ^ (4 : ℕ))⁻¹) := calc
    _ ≤ (Real.exp (F₀ z.1) * H z.1 ^ (-(N : ℝ) / 32)) * ‖e z‖ :=
      mul_le_mul_of_nonneg_right hf (norm_nonneg _)
    _ = _ := by rw [mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left he (Real.exp_nonneg _)
  have hInv : 0 ≤ (lam z.2)⁻¹ := inv_nonneg.mpr hx.le
  have hdNonneg : 0 ≤ d4 (H z.1) (lam z.2) := hd
  simp only [joinedErrorProfile, norm_smul, norm_mul, Real.norm_of_nonneg ht,
    Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonneg hdNonneg,
    Real.norm_of_nonneg hH₀.le, Real.norm_of_nonneg hInv]
  calc
    _ = (sourceTimeWeight H z.1 * d4 (H z.1) x * (Real.exp (f z.1) * ‖e z‖)) *
        (x⁻¹ * ‖v z‖) := by ring
    _ ≤ ((H z.1)⁻¹ * (2 * x ^ 4) *
        (Real.exp (F₀ z.1) * (D * H z.1 ^ (R + 2) * (x ^ (4 : ℕ))⁻¹))) *
        (x⁻¹ * ‖v z‖) := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg (inv_nonneg.mpr hx.le) (norm_nonneg _))
      exact mul_le_mul (mul_le_mul ht' hd' hd (inv_nonneg.mpr hH₀.le)) heb
        (mul_nonneg (Real.exp_nonneg _) (norm_nonneg _)) (by positivity)
    _ = _ := by
      rw [pow_add]
      dsimp only [x] at hx ⊢
      field_simp [hH₀.ne', hx.ne']

private theorem memLp_truncation_profile_of_ae_bound
    {μ : Measure ST} {P V : ST → ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hP : AEStronglyMeasurable P μ) (hV : MemLp V 2 μ)
    (hle : ∀ᵐ z ∂μ, ‖P z‖ ≤ c * ‖V z‖) :
    MemLp P 2 μ ∧ lpNorm P 2 μ ≤ c * lpNorm V 2 μ := by
  have hmajor := hV.const_smul c
  have hcmp : ∀ᵐ z ∂μ, ‖P z‖ ≤ ‖(c • V) z‖ := by
    simpa only [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hc] using hle
  refine ⟨hmajor.of_le hP hcmp, ?_⟩
  calc
    _ ≤ lpNorm (c • V) 2 μ := by
      rw [← toReal_eLpNorm, ← toReal_eLpNorm]
      exact ENNReal.toReal_mono hmajor.eLpNorm_ne_top (eLpNorm_mono_ae hP hcmp)
    _ = _ := by rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hc]

private theorem aestronglyMeasurable_joinedErrorProfile
    {f : ℝ → ℝ} {μ : Measure ST} {F : ST → ℂ}
    (hf : Measurable f) (hF : AEStronglyMeasurable F μ) :
    AEStronglyMeasurable (joinedErrorProfile H f F) μ := by
  have hH : Measurable (fun z : ST ↦ H z.1) :=
    measurable_truncation_scale.comp measurable_fst
  have hx := measurable_truncation_frequency
  have ht : Measurable (fun z : ST ↦ sourceTimeWeight H z.1) :=
    (Real.continuous_rpow_const (by norm_num : 0 ≤ (1 / 4 : ℝ))).measurable.comp
      (Real.measurable_log.comp hH.inv)
  have hd : Measurable (fun z : ST ↦ d4 (H z.1) (lam z.2)) :=
    measurable_const.add (((hH.pow_const (5 : ℕ)).mul hx).pow_const (4 : ℕ))
  have he := Real.continuous_exp.measurable.comp (hf.comp (measurable_fst : Measurable (Prod.fst : ST → ℝ)))
  exact ht.aestronglyMeasurable.smul
    ((he.mul (hx.inv.mul hd)).aestronglyMeasurable.smul hF)

private theorem aestronglyMeasurable_of_weighted_memLp
    {μ : Measure ST} {b : ST → ℝ} {v : ST → ℂ}
    (hb : Measurable b) (hb₀ : ∀ z, b z ≠ 0)
    (hv : MemLp (fun z ↦ b z • v z) 2 μ) : AEStronglyMeasurable v μ := by
  have h := hb.inv.aestronglyMeasurable.smul hv.aestronglyMeasurable
  refine h.congr (ae_of_all _ fun z ↦ ?_)
  change (b z)⁻¹ • (b z • v z) = v z
  rw [smul_smul, inv_mul_cancel₀ (hb₀ z), one_smul]

/-- One system of delays controls both pure time terms from the Fourier
cutoff error at every prescribed scale order. The outputs use the full
comparison profile, and the input norms are the baseline weighted L² norm
of the field and the baseline weighted H⁻¹ norm of its time derivative
with an extra factor of scale. -/
theorem exists_join_truncation_time_term_bounds (χ : 𝓢(Space, ℂ))
    (hχ : (χ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ ↦ 1)
    (a₀ : ℝ) (b₀ : ℕ → ℝ) (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) :
    ∃ (aₛ : ℝ) (b : ℕ → ℝ), a₀ ≤ aₛ ∧ (∀ j, b₀ j ≤ b j) ∧
      ∀ R : ℕ, ∃ D : ℝ, 0 ≤ D ∧
        ∀ {A t : ℕ → ℝ} {γ : ℝ}, (∀ j, 0 < t j) → (∀ j, 0 ≤ A j) →
          let B := fun j ↦ A j - Real.sqrt (A j)
          Tendsto B atTop atTop → Monotone B → (∀ j, b j ≤ B j) →
          ∀ {aStar : ℝ} {μ : Measure ST}, aₛ ≤ aStar → (∀ᵐ z ∂μ, aStar ≤ z.1) →
          ∀ {w wDt : ST → ℂ},
            let f := smoothLevelLimit γ (δ / 32) A t
            let V := fun z : ST ↦ Real.exp (γ * z.1) • w z
            let VDt := fun z : ST ↦
              (Real.exp (γ * z.1) * (H z.1 * (lam z.2)⁻¹)) • wDt z
            let G := fun z : ST ↦ 2 * deriv (fun a ↦ joinError χ h δ a z.2) z.1 * wDt z
            let J := fun z : ST ↦ iteratedDeriv 2 (fun a ↦ joinError χ h δ a z.2) z.1 * w z
            MemLp V 2 μ → MemLp VDt 2 μ →
            (MemLp (joinedErrorProfile H f G) 2 μ ∧
              lpNorm (joinedErrorProfile H f G) 2 μ ≤ (D * H aStar ^ R) * lpNorm VDt 2 μ) ∧
            (MemLp (joinedErrorProfile H f J) 2 μ ∧
              lpNorm (joinedErrorProfile H f J) 2 μ ≤ (D * H aStar ^ R) * lpNorm V 2 μ) ∧
            (MemLp (joinedErrorProfile H f (G + J)) 2 μ ∧
              lpNorm (joinedErrorProfile H f (G + J)) 2 μ ≤
                (D * H aStar ^ R) * (lpNorm V 2 μ + lpNorm VDt 2 μ)) := by
  obtain ⟨a₁, ha₁⟩ := eventually_atTop.1
    (eventually_join_order_gain_tail hh hδ (Real.exp_pos (2 : ℝ)))
  obtain ⟨aₛ, b, hstart, hb₀, herror⟩ :=
    exists_join_error_delay_bounds χ hχ (max a₀ a₁) b₀ hh hδ
  refine ⟨aₛ, b, (le_max_left _ _).trans hstart, hb₀, ?_⟩
  intro R
  obtain ⟨C₁, hC₁, hfirst⟩ := herror 1 4 (R + 2)
  obtain ⟨C₂, hC₂, hsecond⟩ := herror 2 4 (R + 2)
  let M := max C₁ C₂
  have hM : 0 ≤ M := zero_le_one.trans (hC₁.trans (le_max_left _ _))
  refine ⟨4 * M, mul_nonneg (by norm_num) hM, ?_⟩
  intro A t γ ht hA B hB hmono hb aStar μ haStar ha w wDt f V VDt G J hV hVDt
  have hlim : Tendsto A atTop atTop :=
    tendsto_atTop_mono (fun j ↦ sub_le_self (A j) (Real.sqrt_nonneg (A j))) hB
  have hpos (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hlate {a : ℝ} (haz : aStar ≤ a) : 0 ≤ a ∧ 1 < L a := by
    obtain ⟨hzero, _, hlog⟩ := ha₁ a (((le_max_right a₀ a₁).trans hstart).trans (haStar.trans haz))
    refine ⟨hzero, one_lt_two.trans_le ?_⟩
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos (2 : ℝ)) hlog
  have hL : ∀ᵐ z ∂μ, 1 < L z.1 := ha.mono fun _ hz ↦ (hlate hz).2
  have hf : Measurable f :=
    (contDiff_smoothLevelLimit γ (δ / 32) ht hlim).continuous.measurable
  have hbase : Measurable (fun z : ST ↦ Real.exp (γ * z.1)) :=
    Real.continuous_exp.measurable.comp (measurable_const.mul measurable_fst)
  have hw := aestronglyMeasurable_of_weighted_memLp hbase
    (fun z ↦ (Real.exp_pos (γ * z.1)).ne') hV
  have hwDt := aestronglyMeasurable_of_weighted_memLp
    (hbase.mul ((measurable_truncation_scale.comp measurable_fst).mul
      measurable_truncation_frequency.inv))
    (fun z ↦ (mul_pos (Real.exp_pos (γ * z.1))
      (mul_pos (hpos z.1) (inv_pos.mpr (japaneseBracket_pos z.2)))).ne') hVDt
  have hme := aestronglyMeasurable_iteratedDeriv_joinError χ hh hL
  have hG : AEStronglyMeasurable G μ := by
    simpa only [G, iteratedDeriv_one, Pi.mul_def] using ((hme 1).const_mul (2 : ℂ)).mul hwDt
  have hJ : AEStronglyMeasurable J μ := (hme 2).mul hw
  let c := 4 * M * H aStar ^ R
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg (by norm_num) hM) (pow_nonneg (hpos _).le _)
  have hcmp : ∀ᵐ z ∂μ,
      ‖joinedErrorProfile H f G z‖ ≤ c * ‖VDt z‖ ∧
      ‖joinedErrorProfile H f J z‖ ≤ c * ‖V z‖ := by
    filter_upwards [ha] with z hz
    let N := (sourceActiveLevels B hB z.1).card
    have hLz := (hlate hz).2.le
    have hscale : H z.1 ≤ 1 := by
      unfold sourceScheduleScale
      exact (mul_le_of_le_one_right hh.le (Real.exp_le_one_iff.mpr (by
        rw [neg_mul]
        exact neg_nonpos.mpr (mul_nonneg hδ.le (hlate hz).1)))).trans hh₁
    have hpow : H z.1 ^ R ≤ H aStar ^ R :=
      pow_le_pow_left₀ (hpos _).le
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left hz (neg_nonpos.mpr hδ.le))) hh.le) R
    have hexp : Real.exp (f z.1) ≤ Real.exp (γ * z.1) * H z.1 ^ (-(N : ℝ) / 32) := by
      dsimp only [f, N, B]
      rw [← sourceFullExponent_eq_smoothLevelLimit ht hB]
      simpa only [neg_div] using
        exp_sourceFullExponent_le_join_active_count (F₀ := fun a ↦ γ * a)
          (levels := sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hB) (hpos z.1)
          (fun i _ ↦ (smoothStageIncrement_bounds (ht i) (hA i) hh hh₁ hδ.le (hlate hz).1).2.2)
    have hc₁ : 2 * (2 * C₁) * H z.1 ^ R ≤ c := by
      calc
        _ = 4 * C₁ * H z.1 ^ R := by ring
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
          hpow (pow_nonneg (hpos _).le _) (mul_nonneg (by norm_num) hM)
    have hc₂ : 2 * C₂ * H z.1 ^ R ≤ c := by
      apply mul_le_mul _ hpow (pow_nonneg (hpos _).le _) (mul_nonneg (by norm_num) hM)
      exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)).trans
        (mul_le_mul_of_nonneg_right (by norm_num) hM)
    have he₁ : H z.1 ^ (-(N : ℝ) / 32) *
        ‖(2 : ℂ) * deriv (fun a ↦ joinError χ h δ a z.2) z.1‖ ≤
        (2 * C₁) * H z.1 ^ (R + 2) * (lam z.2 ^ (4 : ℕ))⁻¹ := by
      have he := mul_le_mul_of_nonneg_left
        (hfirst B hB hmono hb z.1 (haStar.trans hz) z.2) (by norm_num : (0 : ℝ) ≤ 2)
      rw [norm_mul, Complex.norm_two]
      rw [← iteratedDeriv_one]
      convert he using 1 <;> ring
    have he₂ := hsecond B hB hmono hb z.1 (haStar.trans hz) z.2
    have hweight : H z.1 * (lam z.2)⁻¹ ≤ 1 :=
      (mul_le_of_le_one_left (inv_nonneg.mpr (japaneseBracket_pos z.2).le) hscale).trans
        ((inv_le_one₀ (japaneseBracket_pos z.2)).2 (one_le_japaneseBracket z.2))
    have hv : ‖(Real.exp (γ * z.1) * (H z.1 * (lam z.2)⁻¹)) • w z‖ ≤ ‖V z‖ := by
      have hbz := mul_nonneg (Real.exp_nonneg (γ * z.1))
        (mul_nonneg (hpos z.1).le (inv_nonneg.mpr (japaneseBracket_pos z.2).le))
      simp only [V, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_of_nonneg hbz]
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Real.exp_nonneg _) hweight)
        (norm_nonneg _)
    exact ⟨(norm_joinedErrorProfile_mul_le_of_truncation_decay
      (v := wDt) (e := fun y ↦ 2 * deriv (fun a ↦ joinError χ h δ a y.2) y.1)
      (hpos _) hscale hLz hexp he₁).trans
        (mul_le_mul_of_nonneg_right hc₁ (norm_nonneg _)),
      (norm_joinedErrorProfile_mul_le_of_truncation_decay (v := w)
        (e := fun y ↦ iteratedDeriv 2 (fun a ↦ joinError χ h δ a y.2) y.1)
        (hpos _) hscale hLz hexp he₂).trans
        ((mul_le_mul_of_nonneg_right hc₂ (norm_nonneg _)).trans
          (mul_le_mul_of_nonneg_left hv hc))⟩
  obtain ⟨hmG, hnG⟩ := memLp_truncation_profile_of_ae_bound hc
    (aestronglyMeasurable_joinedErrorProfile hf hG) hVDt (hcmp.mono fun _ hz ↦ hz.1)
  obtain ⟨hmJ, hnJ⟩ := memLp_truncation_profile_of_ae_bound hc
    (aestronglyMeasurable_joinedErrorProfile hf hJ) hV (hcmp.mono fun _ hz ↦ hz.2)
  refine ⟨⟨hmG, hnG⟩, ⟨hmJ, hnJ⟩, ?_⟩
  have hadd : joinedErrorProfile H f (G + J) =
      joinedErrorProfile H f G + joinedErrorProfile H f J := by
    ext z
    simp only [joinedErrorProfile, Pi.add_apply, smul_add]
  rw [hadd]
  refine ⟨hmG.add hmJ, (lpNorm_add_le hmG (by norm_num)).trans ?_⟩
  change _ ≤ c * _
  rw [add_comm (lpNorm V 2 μ), mul_add]
  exact add_le_add hnG hnJ

end NLW
