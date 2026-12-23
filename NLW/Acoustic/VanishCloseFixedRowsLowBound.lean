module

public import NLW.Acoustic.VanishCloseFixedRowsLowTime
public import NLW.Acoustic.VanishCloseFixedRowsFields

import all NLW.Acoustic.VanishCloseFixedRowsSlices
import all NLW.Acoustic.VanishCloseRowsEvolution
import all NLW.Scalar.AdjointCoercivity
import all NLW.Scalar.AdjointEnergy
import all NLW.Scalar.AdjointPair
import NLW.Scalar.LevelAdjointNormComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The drift and the time derivative of the velocity at low frequencies

Lemmas 8.2 and 8.8: two bounds on one time slice, behind a cutoff `ψ (H Λ)` supported in `H Λ ≤ 2`.

* `scalarSpatialFourier_rowsPrincipal`: the principal part as Weyl operators.
* `fixedRows_low_drift_le`: the drift of `w`, bounded by `H Λ ŵ` and `H⁻¹ ŵ` at low frequencies.
* `fixedRows_low_velocity_le`: `H ∂_t (D w)`, from the adjoint equation.
-/

public section

noncomputable section

open Function MeasureTheory Set
open scoped ContDiff

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "J" => japaneseBracket
local notation "Λ" => (scalarBracketFrequency : Space → ℝ)

/-- The field `H⁻¹ ŵ` restricted to `H Λ ≤ 2`. -/
@[expose] def fixedRowsLowField (h δ : ℝ) (v : CT → ℂ) (z : ST) : ℂ :=
  (if carrierScale h δ z.1 * Λ z.2 ≤ 2 then (carrierScale h δ z.1)⁻¹ else 0) • scalarSpatialFourier v z

variable {δ h : ℝ} {D : Fin 3 → CT → ℝ} {g : Fin 3 → Fin 3 → CT → ℝ} {v : CT → ℂ}

/-- The principal part of the equation for `D w` on a time slice. -/
theorem scalarSpatialFourier_rowsPrincipal (hD : ∀ i, ContDiff ℝ ∞ (D i))
    (hDc : ∀ i a, HasCompactSupport (D i ∘ scalarSliceMap a)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hgc : ∀ i j a, HasCompactSupport ((fun x ↦ g i j x - if i = j then 1 else 0) ∘ scalarSliceMap a))
    (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) (t : ℝ) (x : Space) :
    scalarSpatialFourier (rowsPrincipal D g v) (t, x) =
      -(∑ i, ((2 * Real.pi * x i : ℝ) : ℂ) * fixedRowsFlux (fixedRowsSlicePotential g t)
        (fun x ↦ scalarSpatialFourier v (t, x)) i x) -
        weylFourierOp volume (fixedRowsSliceDrift D t)
          (fun x ↦ scalarSpatialFourier (scalarTransport D v) (t, x)) x := by
  have hT : IsTest (scalarTransport D v) := isTest_transport hD ⟨hv, hc⟩
  have h₁ : IsTest (scalarDivergenceOperator g v) := isTest_divergence hg ⟨hv, hc⟩
  have h₂ : IsTest (rowsDrift D (scalarTransport D v)) := isTest_rowsDrift hD hT.1 hT.2
  rw [rowsPrincipal, sub_eq_add_neg, congrFun (spatial_fourier_add h₁.neg.1.continuous h₁.neg.2
    h₂.neg.1.continuous h₂.neg.2) (t, x), Pi.add_apply, scalarSpatialFourier_neg',
    scalarSpatialFourier_neg', ← sub_eq_add_neg, scalarSpatialFourier_divergence hg hgc hv hc,
    scalarSpatialFourier_rowsDrift hD hDc hT.1 hT.2]

/-- At low frequencies `Λ ŵ` is controlled by the low field. -/
theorem norm_fixedRows_low_le {ψ : ℝ → ℝ} (hψ₁ : ∀ s, |ψ s| ≤ 1) (hz : ∀ s, 2 < s → ψ s = 0)
    (hh : 0 < h) (t : ℝ) (x : Space) :
    |ψ (carrierScale h δ t * Λ x)| * (Λ x * ‖scalarSpatialFourier v (t, x)‖) ≤
      2 * ‖fixedRowsLowField h δ v (t, x)‖ := by
  have hH : 0 < carrierScale h δ t := scale_positive hh δ t
  have hL := (fixedRows_bracket_pos x).le
  by_cases hle : carrierScale h δ t * Λ x ≤ 2
  · have e : ‖fixedRowsLowField h δ v (t, x)‖ =
        (carrierScale h δ t)⁻¹ * ‖scalarSpatialFourier v (t, x)‖ := by
      rw [fixedRowsLowField, ite_eq_left hle, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hH).le]
    rw [e, ← mul_assoc 2]
    refine (mul_le_of_le_one_left (mul_nonneg hL (norm_nonneg _)) (hψ₁ _)).trans
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    rw [← div_eq_mul_inv, le_div_iff₀ hH, mul_comm]
    exact hle
  · rw [hz _ (not_le.mp hle), abs_zero, zero_mul]
    positivity

theorem memLp_fixedRowsLowField (δ : ℝ) (hh : 0 < h) (hv : Continuous v) (hc : HasCompactSupport v) :
    Measurable (fixedRowsLowField h δ v) ∧ MemLp (fixedRowsLowField h δ v) 2 (volume.prod volume) ∧
      lpNorm (fixedRowsLowField h δ v) 2 (volume.prod volume) =
        adjointLowNorm (carrierScale h δ) v ∧
      ∀ t, MemLp (fun x ↦ fixedRowsLowField h δ v (t, x)) 2 volume := by
  obtain ⟨h₁, h₂, h₃⟩ := memLp_fixedRows_low δ hh hv hc
  refine ⟨h₁, h₂, h₃, fun t ↦ ?_⟩
  have hs := ((memLp_scalarSpatialFourier_of_continuous hv hc).2.1 t).const_smul
    (carrierScale h δ t)⁻¹
  refine hs.mono (h₁.comp measurable_prodMk_left).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [fixedRowsLowField, Pi.smul_apply, norm_smul, norm_smul]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  dsimp only
  split_ifs
  · exact le_rfl
  · rw [norm_zero]
    exact norm_nonneg _

/-- Lemma 8.8: the drift of `w` behind a low-frequency cutoff on a time slice. -/
theorem fixedRows_low_drift_le {ψ : ℝ → ℝ} (hψ : Measurable ψ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hlip : ∀ s t, |ψ s - ψ t| ≤ ℓ * |s - t|) (hψ₁ : ∀ s, |ψ s| ≤ 1) (hz : ∀ s, 2 < s → ψ s = 0)
    (hh : 0 < h) (hD : ∀ i, ContDiff ℝ ∞ (D i))
    (hDc : ∀ i a, HasCompactSupport (D i ∘ scalarSliceMap a)) (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport v) {t K : ℝ} (hk : FixedRowsDrift K (fixedRowsSliceDrift D t))
    (hHh : carrierScale h δ t ≤ h) :
    lpNorm (fun x ↦ ψ (carrierScale h δ t * Λ x) • scalarSpatialFourier (rowsDrift D v) (t, x)) 2
        volume ≤ fixedRowsMass * (4 * Real.pi * K * ℓ * h) *
          lpNorm (fun x ↦ rowsBracketField v (t, x)) 2 volume +
        fixedRowsMass * (2 * K) * 2 * lpNorm (fun x ↦ fixedRowsLowField h δ v (t, x)) 2 volume := by
  have hK := hk.nonneg
  have hM := fixedRowsMass_nonneg
  have hH : 0 < carrierScale h δ t := scale_positive hh δ t
  obtain ⟨hum, A, hA'⟩ := exists_fixedRows_slice_decay hv hc
  have hA (x : Space) : J x * ‖scalarSpatialFourier v (t, x)‖ ≤ A :=
    (mul_le_mul_of_nonneg_right (le_self_pow₀ (one_le_japaneseBracket x) (by norm_num))
      (norm_nonneg _)).trans (hA' t x).1
  have hbm : MemLp (fun x ↦ rowsBracketField v (t, x)) 2 volume := by
    obtain ⟨C, hC⟩ := rowsMultiplier_bracket.bound t
    exact memLp_rowsWeighted_slice (t := t) rowsMultiplier_bracket.measurable
      (fun x ↦ (hC t ⟨by linarith, by linarith⟩ x).1) hv hc
  have ha : FixedRowsLe (fun x ↦ (Λ x : ℂ) * scalarSpatialFourier v (t, x))
      (lpNorm (fun x ↦ rowsBracketField v (t, x)) 2 volume) :=
    FixedRowsLe.congr ⟨hbm, le_rfl⟩ (.of_forall fun x ↦ Complex.real_smul)
  have hψm : Measurable fun x ↦ (ψ (carrierScale h δ t * Λ x) : ℂ) :=
    Complex.measurable_ofReal.comp (hψ.comp (measurable_fixedRows_bracket.const_mul _))
  have hJm : Measurable fun x : Space ↦ (J x : ℂ) := Complex.measurable_ofReal.comp
    (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable
  have hb : FixedRowsLe (fun x ↦ (J x : ℂ) * ((ψ (carrierScale h δ t * Λ x) : ℂ) *
      scalarSpatialFourier v (t, x)))
      (2 * lpNorm (fun x ↦ fixedRowsLowField h δ v (t, x)) 2 volume) := by
    refine FixedRowsLe.of_norm_le (f := fun x ↦ fixedRowsLowField h δ v (t, x))
      ⟨(memLp_fixedRowsLowField δ hh hv.continuous hc).2.2.2 t, le_rfl⟩ (hJm.mul (hψm.mul (hum t))).aestronglyMeasurable zero_le_two
        fun x ↦ (le_trans ?_ (norm_fixedRows_low_le hψ₁ hz hh t x))
    change ‖(J x : ℂ) * ((ψ (carrierScale h δ t * Λ x) : ℂ) * scalarSpatialFourier v (t, x))‖ ≤ _
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (japaneseBracket_pos x).le, Real.norm_eq_abs, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (japaneseBracket_le_scalarBracketFrequency x) (norm_nonneg _)) (abs_nonneg _)
  have h₁ := (hk.profile_op_le hψ hℓ hlip hψ₁ hH.le (hum t) hA ha hb).2
  have e : (fun x ↦ ψ (carrierScale h δ t * Λ x) • scalarSpatialFourier (rowsDrift D v) (t, x)) =
      fun x ↦ (ψ (carrierScale h δ t * Λ x) : ℂ) * weylFourierOp volume (fixedRowsSliceDrift D t)
        (fun x ↦ scalarSpatialFourier v (t, x)) x := funext fun x ↦ by
    rw [scalarSpatialFourier_rowsDrift hD hDc hv hc, Complex.real_smul]
  rw [e]
  refine h₁.trans (add_le_add (mul_le_mul_of_nonneg_right ?_ lpNorm_nonneg) (mul_assoc _ _ _).ge)
  gcongr

/-- Lemma 8.8: the time derivative of `D w` behind a low-frequency cutoff on a time slice,
multiplied by the scale. It is bounded by the adjoint equation. -/
theorem fixedRows_low_velocity_le {ψ : ℝ → ℝ} (hψ : Measurable ψ) (hψ₁ : ∀ s, |ψ s| ≤ 1)
    (hz : ∀ s, 2 < s → ψ s = 0) (hh : 0 < h) (hD : ∀ i, ContDiff ℝ ∞ (D i))
    (hDc : ∀ i a, HasCompactSupport (D i ∘ scalarSliceMap a)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hgc : ∀ i j a, HasCompactSupport ((fun x ↦ g i j x - if i = j then 1 else 0) ∘ scalarSliceMap a))
    (hv : ContDiff ℝ ∞ v) (hc : HasCompactSupport v) {V₀ : ℝ → ℝ} (hV : Continuous V₀) (W₀ : CT → ℝ)
    (c : ℝ) {t K C V₁ : ℝ} (hk : FixedRowsDrift K (fixedRowsSliceDrift D t))
    (hp : ∀ i j, FixedRowsAmp C fun z _ ↦ fixedRowsSlicePotential g t i j z)
    (hV₁ : |V₀ t| ≤ V₁) (hH₁ : carrierScale h δ t ≤ 1) :
    lpNorm (fun x ↦ (carrierScale h δ t * ψ (carrierScale h δ t * Λ x)) •
        scalarSpatialFourier (scalarTimeDeriv (scalarTransport D v)) (t, x)) 2 volume ≤
      6 * (1 + 3 * (fixedRowsMass * C)) * lpNorm (fun x ↦ rowsBracketField v (t, x)) 2 volume +
        (fixedRowsMass * (2 * K * 2) + 2 * |c|) *
          lpNorm (fun x ↦ scalarSpatialFourier (scalarTransport D v) (t, x)) 2 volume +
        V₁ * lpNorm (fun x ↦ fixedRowsLowField h δ v (t, x)) 2 volume +
        lpNorm (fun x ↦ scalarSpatialFourier (rowsForcing D g (carrierScale h δ) V₀ W₀ c v) (t, x))
          2 volume := by
  have hT : IsTest (scalarTransport D v) := isTest_transport hD ⟨hv, hc⟩
  have hHc : Continuous (carrierScale h δ) := continuous_scale h δ
  have hF := continuous_rowsForcing (W₀ := W₀) (c := c) hD hg hv hc hHc
    (fun t ↦ (scale_positive hh δ t).ne') hV
  have hH : 0 < carrierScale h δ t := scale_positive hh δ t
  have hV₁₀ : 0 ≤ V₁ := (abs_nonneg _).trans hV₁
  let H := carrierScale h δ t
  let q (x : Space) : ℝ := ψ (H * Λ x)
  have hq (x : Space) : |q x| ≤ 1 := hψ₁ _
  have hqm : Measurable q := hψ.comp (measurable_fixedRows_bracket.const_mul _)
  -- the slices
  have hum : Measurable fun x ↦ scalarSpatialFourier v (t, x) := (exists_fixedRows_slice_decay hv hc).1 t
  have hTm : Measurable fun x ↦ scalarSpatialFourier (scalarTransport D v) (t, x) :=
    (exists_fixedRows_slice_decay hT.1 hT.2).1 t
  have hbm : MemLp (fun x ↦ rowsBracketField v (t, x)) 2 volume := by
    obtain ⟨C, hC⟩ := rowsMultiplier_bracket.bound t
    exact memLp_rowsWeighted_slice (t := t) rowsMultiplier_bracket.measurable
      (fun x ↦ (hC t ⟨by linarith, by linarith⟩ x).1) hv hc
  have ha : FixedRowsLe (fun x ↦ (Λ x : ℂ) * scalarSpatialFourier v (t, x))
      (lpNorm (fun x ↦ rowsBracketField v (t, x)) 2 volume) :=
    FixedRowsLe.congr ⟨hbm, le_rfl⟩ (.of_forall fun x ↦ Complex.real_smul)
  have hb : FixedRowsLe (fun x ↦ scalarSpatialFourier (scalarTransport D v) (t, x)) _ :=
    ⟨(memLp_scalarSpatialFourier_of_continuous hT.1.continuous hT.2).2.1 t, le_rfl⟩
  have hl : FixedRowsLe (fun x ↦ fixedRowsLowField h δ v (t, x)) _ :=
    ⟨(memLp_fixedRowsLowField δ hh hv.continuous hc).2.2.2 t, le_rfl⟩
  have hf : FixedRowsLe (fun x ↦ scalarSpatialFourier (rowsForcing D g (carrierScale h δ) V₀ W₀ c v)
      (t, x)) _ := ⟨(memLp_scalarSpatialFourier_of_continuous hF.1 hF.2).2.1 t, le_rfl⟩
  have hreal {m : Space → ℝ} (hm : Measurable m) {G : Space → ℂ} {a M : ℝ} (hG : FixedRowsLe G a)
      (hM : 0 ≤ M) (hmM : ∀ x, |m x| ≤ M) : FixedRowsLe (fun x ↦ (m x : ℂ) * G x) (M * a) :=
    hG.of_norm_le ((Complex.measurable_ofReal.comp hm).aestronglyMeasurable.mul
      hG.1.aestronglyMeasurable) hM fun x ↦ by
        change ‖(m x : ℂ) * G x‖ ≤ _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hmM x) (norm_nonneg _)
  have hHq (x : Space) : |H * q x| ≤ 1 := by
    rw [abs_mul, abs_of_pos hH]
    exact (mul_le_of_le_one_left (abs_nonneg _) hH₁).trans (hq x)
  have hlow (x : Space) : |H * q x| * Λ x ≤ 2 := by
    rw [abs_mul, abs_of_pos hH, mul_right_comm]
    by_cases hle : H * Λ x ≤ 2
    · exact (mul_le_of_le_one_right (mul_nonneg hH.le (fixedRows_bracket_pos x).le) (hq x)).trans hle
    · rw [show q x = 0 from hz _ (not_le.mp hle), abs_zero, mul_zero]
      exact zero_le_two
  -- the five terms
  have p₁ (i : Fin 3) := hreal (m := fun x ↦ H * q x * (2 * Real.pi * x i))
    ((hqm.const_mul H).mul ((measurable_fixedRows_coordinate i).const_mul _))
    (fixedRowsFlux_le hp hum ha i) zero_le_two fun x ↦ by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (fixedRows_coordinate_le x i) (abs_nonneg _)).trans (hlow x)
  have p₂ := hk.low_op_le (m := fun x ↦ H * q x) (M := 2) (hqm.const_mul H) (fun x ↦
    (mul_le_mul_of_nonneg_left (japaneseBracket_le_scalarBracketFrequency x) (abs_nonneg _)).trans
      (hlow x)) hTm hb
  have p₃ := hreal (m := fun x ↦ V₀ t * q x) (hqm.const_mul _) hl hV₁₀ fun x ↦ by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hq x)).trans hV₁
  have p₄ := hreal (hqm.const_mul H) hf zero_le_one hHq
  have p₅ := hreal (m := fun x ↦ 2 * c * (H * q x)) ((hqm.const_mul H).const_mul _) hb
    (abs_nonneg (2 * c)) fun x ↦ by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (hHq x)
  have htot := (((p₄.sub (FixedRowsLe.sum Finset.univ fun i _ ↦ p₁ i)).sub p₂).sub p₃).sub p₅
  refine (htot.congr (.of_forall fun x ↦ ?_)).2.trans (le_of_eq ?_)
  · have e₁ : ((V₀ t * q x : ℝ) : ℂ) * fixedRowsLowField h δ v (t, x) =
        ((H * q x : ℝ) : ℂ) * (((H⁻¹ ^ 2 * V₀ t : ℝ) : ℂ) * scalarSpatialFourier v (t, x)) := by
      rw [fixedRowsLowField]
      dsimp only
      by_cases hle : H * Λ x ≤ 2
      · have hne : (H : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hH.ne'
        rw [ite_eq_left (by exact hle), Complex.real_smul]
        change ((V₀ t * q x : ℝ) : ℂ) * (((H⁻¹ : ℝ) : ℂ) * _) = _
        push_cast
        field_simp
      · rw [show q x = 0 from hz _ (not_le.mp hle), mul_zero, mul_zero, Complex.ofReal_zero, zero_mul,
          zero_mul]
    beta_reduce
    rw [scalarSpatialFourier_timeDeriv_transport (W₀ := W₀) (c := c) hD hg hv hc hHc
      (fun t ↦ (scale_positive hh δ t).ne') hV (t, x),
      scalarSpatialFourier_rowsPrincipal hD hDc hg hgc hv hc, e₁]
    simp only [Complex.real_smul]
    change _ = ((H * q x : ℝ) : ℂ) * _
    have e₂ : (∑ i, ((H * q x * (2 * Real.pi * x i) : ℝ) : ℂ) *
        fixedRowsFlux (fixedRowsSlicePotential g t) (fun x ↦ scalarSpatialFourier v (t, x)) i x) =
        ((H * q x : ℝ) : ℂ) * ∑ i, ((2 * Real.pi * x i : ℝ) : ℂ) *
          fixedRowsFlux (fixedRowsSlicePotential g t) (fun x ↦ scalarSpatialFourier v (t, x)) i x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      push_cast
      ring
    rw [e₂]
    push_cast
    ring
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, abs_mul,
      abs_two]
    push_cast
    ring

end NLW
