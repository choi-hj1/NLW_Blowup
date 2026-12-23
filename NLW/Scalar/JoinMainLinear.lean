module

public import NLW.Scalar.JoinMainSum
public import NLW.Scalar.HermitianField

import all NLW.Scalar.JoinMainSum
import NLW.Scalar.FieldIntegrability
import NLW.Scalar.TemporalProducts
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic.Ring

/-! # Absolute shift integrability and real linearity of the main join

The spatial brackets act on the temporal H⁻¹ and spatial L²
slices. The time transport uses the same first-order coefficients and also
contains a Dirac mass at zero shift. The frequency coordinates are Mathlib
cycles, with the derivative factors carried by the coefficients.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ComplexConjugate

namespace NLW

local notation "ST" => ℝ × Space
local notation "I₁" => Option (Fin 3)
local notation "I₂" => Option (Fin 3 ⊕ (Fin 3 × Fin 3))
local notation "lam" => japaneseBracket
local notation "H[" h "," δ "]" => sourceScheduleScale h δ
local notation "L[" h "," δ "," a "]" => Real.log (H[h, δ] a)⁻¹

private theorem measurable_lam : Measurable (lam : Space → ℝ) :=
  lipschitzWith_japaneseBracket.continuous.measurable

private theorem joinMain_t1_symbol_bounds (i : I₁) :
    Measurable (joinT1Symbol i) ∧ ∀ ξ, ‖joinT1Symbol i ξ‖ ≤ lam ξ := by
  cases i with
  | none => exact ⟨measurable_const, fun ξ ↦ by
      simpa only [joinT1Symbol, Option.elim_none, norm_one] using one_le_japaneseBracket ξ⟩
  | some i => exact ⟨(measurable_join_spatial_derivative_symbols i i).1,
      fun ξ ↦ (norm_join_spatial_derivative_symbols_le ξ i i).1⟩

private theorem joinMain_t2_symbol_bounds (i : I₂) :
    Measurable (joinT2Symbol i) ∧ ∀ ξ, ‖joinT2Symbol i ξ‖ ≤ lam ξ ^ (2 : ℕ) := by
  rcases i with _ | (i | ⟨i, j⟩)
  · exact ⟨measurable_const, fun ξ ↦ by
      simpa only [joinT2Symbol, Option.elim_none, norm_one] using
        (one_le_pow₀ (one_le_japaneseBracket ξ) : 1 ≤ lam ξ ^ (2 : ℕ))⟩
  · exact ⟨(joinMain_t1_symbol_bounds (some i)).1, fun ξ ↦
      ((joinMain_t1_symbol_bounds (some i)).2 ξ).trans (by
        rw [pow_two]
        exact le_mul_of_one_le_right (japaneseBracket_pos ξ).le (one_le_japaneseBracket ξ))⟩
  · exact ⟨(measurable_join_spatial_derivative_symbols i j).2,
      fun ξ ↦ (norm_join_spatial_derivative_symbols_le ξ i j).2⟩

private theorem measurable_joinMain_scale (h δ : ℝ) : Measurable (H[h, δ]) := by
  unfold sourceScheduleScale
  fun_prop

private theorem measurable_joinMain_symbol (h δ : ℝ) :
    Measurable (fun x : ST ↦ (joinSymbol h δ x : ℂ)) :=
  Complex.continuous_ofReal.measurable.comp <|
    contDiff_joinCutoff.continuous.measurable.comp
      (((measurable_lam.comp measurable_snd).log.div
        (((measurable_joinMain_scale h δ).comp measurable_fst).inv.log)).sub_const 4)

private theorem norm_joinMain_symbol_le_one (h δ : ℝ) (x : ST) :
    ‖(joinSymbol h δ x : ℂ)‖ ≤ 1 := by
  obtain ⟨h₀, h₁⟩ := joinSymbol_mem_Icc (h := h) (δ := δ) x
  rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h₀]

private theorem ae_integrable_main_convolution {ν : Measure ℝ} [SFinite ν]
    {c u p : ST → ℂ} {d s : ℕ} {D : ℝ} (hD : 0 ≤ D)
    (hc : Measurable c) (hu : Measurable u)
    (hp : AEStronglyMeasurable p (ν.prod volume))
    (hp' : ∀ᵐ a ∂ν, Measurable (fun ξ ↦ p (a, ξ)) ∧ ∀ ξ, ‖p (a, ξ)‖ ≤ D * lam ξ ^ d)
    (hm : ∀ᵐ a ∂ν, Integrable (fun z ↦ lam z ^ (d + s) * ‖c (a, z)‖))
    (hs : ∀ᵐ a ∂ν, MemLp (fun ξ ↦ (lam ξ ^ s)⁻¹ • u (a, ξ)) 2 volume) :
    ∀ᵐ x ∂(ν.prod volume), Integrable (fun z ↦
      c (x.1, z) * (p (x.1, x.2 - z) * u (x.1, x.2 - z))) := by
  apply ae_integrable_temporal_convolution hc.aestronglyMeasurable
    (hp.mul hu.aestronglyMeasurable)
  filter_upwards [hp', hm, hs] with a ha ham has
  have hk := ae_integrable_join_spatial_shift (d := d) (s := s)
    (r := fun _ ξ ↦ p (a, ξ)) hD
    (hc.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (fun _ ↦ ha.1) (fun ξ η ↦ (ha.2 η).trans
      (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (japaneseBracket_pos η).le (le_max_right _ _) d) hD))
    ham has
  exact hk.mono fun ξ hξ ↦ by simpa only [Function.comp_apply, id_eq, Pi.mul_apply, mul_left_comm] using hξ

private theorem ae_joinSpatialIntegrableAt {ν : Measure ℝ} [SFinite ν]
    {h δ : ℝ} {c u : ST → ℂ} {p : Space → ℂ} {d s : ℕ}
    (hc : Measurable c) (hu : Measurable u) (hp : Measurable p)
    (ho : ∀ ξ, ‖p ξ‖ ≤ lam ξ ^ d)
    (hm : ∀ᵐ a ∂ν, Integrable (fun z ↦ lam z ^ (d + s) * ‖c (a, z)‖))
    (hs : ∀ᵐ a ∂ν, MemLp (fun ξ ↦ (lam ξ ^ s)⁻¹ • u (a, ξ)) 2 volume) :
    ∀ᵐ x ∂(ν.prod volume), JoinSpatialIntegrableAt h δ c u p x := by
  have hp₀ : Measurable (fun x : ST ↦ p x.2) := hp.comp measurable_snd
  have hp₁ := hp₀.mul (measurable_joinMain_symbol h δ)
  have hs₀ (a : ℝ) : Measurable (fun ξ ↦ p ξ) ∧
      ∀ ξ, ‖p ξ‖ ≤ (1 : ℝ) * lam ξ ^ d := ⟨hp, fun ξ ↦ by rw [one_mul]; exact ho ξ⟩
  have hs₁ (a : ℝ) : Measurable (fun ξ ↦ p ξ * (joinSymbol h δ (a, ξ) : ℂ)) ∧
      ∀ ξ, ‖p ξ * (joinSymbol h δ (a, ξ) : ℂ)‖ ≤ (1 : ℝ) * lam ξ ^ d := by
    refine ⟨hp₁.comp (measurable_const.prodMk measurable_id), fun ξ ↦ ?_⟩
    rw [one_mul, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (norm_joinMain_symbol_le_one h δ _)).trans (ho ξ)
  have h₀ := ae_integrable_main_convolution zero_le_one hc hu hp₀.aestronglyMeasurable
    (.of_forall hs₀) hm hs
  have h₁ := ae_integrable_main_convolution zero_le_one hc hu hp₁.aestronglyMeasurable
    (.of_forall hs₁) hm hs
  exact (h₁.and h₀).mono fun _ hx ↦ by
    simpa only [JoinSpatialIntegrableAt, Pi.mul_apply, mul_assoc] using hx

/-- The varying part of the time transport has absolutely integrable sections
on L² slices. The available second moments more than cover its order one. -/
theorem ae_integrable_joinMainTransport_volume {ν : Measure ℝ} [SFinite ν]
    {h δ : ℝ} {c : I₁ → ST → ℂ} {w : ST → ℂ} (hh : 0 < h)
    (hL : ∀ᵐ a ∂ν, 1 ≤ L[h, δ, a])
    (hc : ∀ i, Measurable (c i)) (hw : Measurable w)
    (hm : ∀ i, ∀ᵐ a ∂ν, Integrable (fun z ↦ lam z ^ (2 : ℕ) * ‖c i (a, z)‖))
    (hs : ∀ᵐ a ∂ν, MemLp (fun ξ ↦ w (a, ξ)) 2 volume) :
    ∀ᵐ x ∂(ν.prod volume), Integrable (fun z ↦
      joinMainTransportSymbol c (x.1, z) (x.2 - z) *
        (joinSymbolDt h δ (x.1, x.2 - z) • w (x.1, x.2 - z))) := by
  obtain ⟨D, hD, hDb⟩ := exists_joinSymbol_time_derivative_bounds δ
  let l (x : ST) := L[h, δ, x.1]
  let f (x : ST) := Real.log (lam x.2)
  let q (x : ST) := deriv joinCutoff (f x / l x - 4) * (-(f x * δ) / l x ^ 2)
  have hl : Measurable l := ((measurable_joinMain_scale h δ).comp measurable_fst).inv.log
  have hf : Measurable f := (measurable_lam.comp measurable_snd).log
  have hq : Measurable q := ((measurable_deriv joinCutoff).comp ((hf.div hl).sub_const 4)).mul
    ((hf.mul_const δ).neg.div (hl.pow_const (2 : ℕ)))
  have hLpos : ∀ᵐ a ∂ν, 0 < L[h, δ, a] := hL.mono fun _ ha ↦ zero_lt_one.trans_le ha
  have hqeq (a : ℝ) (ha : 0 < L[h, δ, a]) (ξ : Space) :
      joinSymbolDt h δ (a, ξ) = q (a, ξ) := joinSymbolDt_eq hh ha.ne'
  have hi (i : I₁) : ∀ᵐ x ∂(ν.prod volume), Integrable (fun z ↦
      c i (x.1, z) * (joinT1Symbol i (x.2 - z) *
        (joinSymbolDt h δ (x.1, x.2 - z) • w (x.1, x.2 - z)))) := by
    let p (x : ST) := joinT1Symbol i x.2 * (joinSymbolDt h δ x : ℂ)
    have hp₀ : Measurable (fun x : ST ↦ joinT1Symbol i x.2 * (q x : ℂ)) :=
      ((joinMain_t1_symbol_bounds i).1.comp measurable_snd).mul
        (Complex.continuous_ofReal.measurable.comp hq)
    have hp : AEStronglyMeasurable p (ν.prod volume) :=
      hp₀.aestronglyMeasurable.congr
        ((Measure.quasiMeasurePreserving_fst (μ := ν) (ν := (volume : Measure Space))).ae
          hLpos |>.mono fun x hx ↦ by dsimp only [p]; rw [hqeq x.1 hx x.2])
    have hp' : ∀ᵐ a ∂ν, Measurable (fun ξ ↦ p (a, ξ)) ∧
        ∀ ξ, ‖p (a, ξ)‖ ≤ D * lam ξ ^ (1 : ℕ) := by
      filter_upwards [hL] with a ha
      have ha' := zero_lt_one.trans_le ha
      constructor
      · change Measurable (fun ξ ↦ joinT1Symbol i ξ * (joinSymbolDt h δ (a, ξ) : ℂ))
        simp_rw [hqeq a ha']
        exact hp₀.comp (measurable_const.prodMk measurable_id)
      · intro ξ
        dsimp only [p]
        rw [norm_mul, Complex.norm_real, pow_one, mul_comm D]
        exact mul_le_mul ((joinMain_t1_symbol_bounds i).2 ξ)
          ((hDb h hh (a, ξ) ha).1.trans (div_le_self hD ha)) (norm_nonneg _)
          (japaneseBracket_pos ξ).le
    have hm' : ∀ᵐ a ∂ν, Integrable (fun z ↦ lam z ^ (1 + 0 : ℕ) * ‖c i (a, z)‖) := by
      filter_upwards [hm i] with a ha
      refine ha.mono' ((measurable_lam.pow_const _).mul
        (hc i |>.comp (measurable_const.prodMk measurable_id)).norm).aestronglyMeasurable
        (.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (japaneseBracket_pos z).le _) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (one_le_japaneseBracket z) (by decide)) (norm_nonneg _)
    have hk := ae_integrable_main_convolution hD (hc i) hw hp hp' hm'
      (by simpa only [pow_zero, inv_one, one_smul] using hs)
    exact hk.mono fun _ hx ↦ by simpa only [p, Complex.real_smul, mul_assoc] using hx
  filter_upwards [ae_all_iff.mpr hi] with x hx
  simp only [joinMainTransportSymbol, add_mul, Finset.sum_mul]
  have hnone : Integrable (fun z ↦ c none (x.1, z) *
      (joinSymbolDt h δ (x.1, x.2 - z) • w (x.1, x.2 - z))) := by
    simpa only [joinT1Symbol, Option.elim_none, one_mul] using hx none
  refine hnone.add ?_
  exact integrable_finsetSum _ fun i _ ↦ (hx (some i)).congr
    (.of_forall fun _ ↦ (mul_assoc _ _ _).symm)

/-- On the temporal L² and H⁻¹ slices, the actual two convolutions
in each bracket and the time transport integral are absolutely integrable
almost everywhere. The time transport includes the zero shift atom. -/
theorem ae_joinMainIntegrableAt_of_slices {ν : Measure ℝ} [SFinite ν]
    {h δ : ℝ} {c₁ : I₁ → ST → ℂ} {c₂ : I₂ → ST → ℂ} (b₁ : I₁ → ℝ → ℂ)
    {w wDt : ST → ℂ} (hh : 0 < h) (hL : ∀ᵐ a ∂ν, 1 ≤ L[h, δ, a])
    (hc₁ : ∀ i, Measurable (c₁ i)) (hc₂ : ∀ i, Measurable (c₂ i))
    (hw : Measurable w) (hwDt : Measurable wDt)
    (hm₁ : ∀ i, ∀ᵐ a ∂ν, Integrable (fun z ↦ lam z ^ (2 : ℕ) * ‖c₁ i (a, z)‖))
    (hm₂ : ∀ i, ∀ᵐ a ∂ν, Integrable (fun z ↦ lam z ^ (2 : ℕ) * ‖c₂ i (a, z)‖))
    (hs : ∀ᵐ a ∂ν, MemLp (fun ξ ↦ w (a, ξ)) 2 volume)
    (hsDt : ∀ᵐ a ∂ν, MemLp (fun ξ ↦ (lam ξ)⁻¹ • wDt (a, ξ)) 2 volume) :
    ∀ᵐ x ∂(ν.prod volume), JoinMainIntegrableAt h δ c₁ c₂ b₁ w wDt x := by
  have h₁ (i : I₁) := ae_joinSpatialIntegrableAt (h := h) (δ := δ) (d := 1) (s := 1)
    (hc₁ i) hwDt (joinMain_t1_symbol_bounds i).1
    (by simpa only [pow_one] using (joinMain_t1_symbol_bounds i).2) (hm₁ i)
    (by simpa only [pow_one] using hsDt)
  have h₂ (i : I₂) := ae_joinSpatialIntegrableAt (h := h) (δ := δ) (d := 2) (s := 0)
    (hc₂ i) hw (joinMain_t2_symbol_bounds i).1 (joinMain_t2_symbol_bounds i).2 (hm₂ i)
    (by simpa only [pow_zero, inv_one, one_smul] using hs)
  filter_upwards [ae_all_iff.mpr h₁, ae_all_iff.mpr h₂,
    ae_integrable_joinMainTransport_volume hh hL hc₁ hw hm₁ hs] with x hx₁ hx₂ hxt
  unfold JoinMainIntegrableAt
  refine ⟨hx₁, hx₂, ?_⟩
  rw [joinMainShiftMeasure, integrable_add_measure]
  refine ⟨hxt.congr ?_, integrable_dirac eNorm_lt_top⟩
  have hz : ∀ᵐ z : Space, z ≠ 0 := by simp [ae_iff]
  exact hz.mono fun z hz ↦ by
    simp only [joinMainTransportSymbol, joinMainShiftCoefficient, ite_eq_right hz]


/-- The two integrable shift sections of one spatial coefficient term. -/
theorem joinSpatialIntegrableAt_iff {h δ : ℝ} {c u : ST → ℂ} {p : Space → ℂ} {x : ST} :
    JoinSpatialIntegrableAt h δ c u p x ↔
      Integrable (fun z ↦ c (x.1, z) *
        (p (x.2 - z) * ((joinSymbol h δ (x.1, x.2 - z) : ℂ) * u (x.1, x.2 - z)))) ∧
      Integrable (fun z ↦ c (x.1, z) * (p (x.2 - z) * u (x.1, x.2 - z))) :=
  Iff.rfl

/-- The section integrability conditions with the atom in the transport measure. -/
theorem joinMainIntegrableAt_iff {h δ : ℝ} {c₁ : I₁ → ST → ℂ} {c₂ : I₂ → ST → ℂ}
    {b₁ : I₁ → ℝ → ℂ} {w wDt : ST → ℂ} {x : ST} :
    JoinMainIntegrableAt h δ c₁ c₂ b₁ w wDt x ↔
      (∀ i, JoinSpatialIntegrableAt h δ (c₁ i) wDt (joinT1Symbol i) x) ∧
      (∀ i, JoinSpatialIntegrableAt h δ (c₂ i) w (joinT2Symbol i) x) ∧
      Integrable (fun z ↦
        joinMainTransportSymbol (joinMainShiftCoefficient c₁ b₁) (x.1, z) (x.2 - z) *
          (joinSymbolDt h δ (x.1, x.2 - z) • w (x.1, x.2 - z))) joinMainShiftMeasure :=
  Iff.rfl

/-- A temporal lower bound for the weight gives spatial L² and H⁻¹
slices from the two weighted spacetime input bounds. The time-dependent
rescaling is performed separately on each slice. -/
theorem ae_joinMain_input_slices {ν : Measure ℝ} [SFinite ν] {h δ : ℝ}
    {W : ST → ℝ} {w wDt : ST → ℂ} (hh : 0 < h) (hL : ∀ᵐ a ∂ν, 1 ≤ L[h, δ, a])
    (hW : Measurable W) (hlower : ∀ᵐ a ∂ν, ∃ E > (0 : ℝ), ∀ ξ, E ≤ W (a, ξ))
    (hw : Measurable w) (hwDt : Measurable wDt)
    (hg : MemLp (fun x ↦ W x • w x) 2 (ν.prod volume))
    (hgDt : MemLp (fun x ↦ (W x * (lam x.2 + (H[h, δ] x.1)⁻¹)⁻¹) • wDt x)
      2 (ν.prod volume)) :
    (∀ᵐ a ∂ν, MemLp (fun ξ ↦ w (a, ξ)) 2 volume) ∧
    (∀ᵐ a ∂ν, MemLp (fun ξ ↦ (lam ξ)⁻¹ • wDt (a, ξ)) 2 volume) := by
  have hq : Measurable (fun x : ST ↦ (lam x.2 + (H[h, δ] x.1)⁻¹)⁻¹) :=
    ((measurable_lam.comp measurable_snd).add
      ((measurable_joinMain_scale h δ).comp measurable_fst).inv).inv
  have hs := (memLp_slice_two_and_lpNorm_eq_of_prod (hW.smul hw) hg).1
  have hsDt := (memLp_slice_two_and_lpNorm_eq_of_prod ((hW.mul hq).smul hwDt) hgDt).1
  constructor
  · filter_upwards [hlower, hs] with a hwa ha
    obtain ⟨E, hE, hEW⟩ := hwa
    refine (ha.const_smul E⁻¹).of_le
      (hw.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (.of_forall fun ξ ↦ ?_)
    change ‖w (a, ξ)‖ ≤ ‖E⁻¹ • (W (a, ξ) • w (a, ξ))‖
    simp only [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hE.le),
      Real.norm_of_nonneg (hE.le.trans (hEW ξ)), ← mul_assoc]
    have hcoef := mul_le_mul_of_nonneg_left (hEW ξ) (inv_nonneg.mpr hE.le)
    rw [inv_mul_cancel₀ hE.ne'] at hcoef
    exact le_mul_of_one_le_left (norm_nonneg _) hcoef
  · filter_upwards [hL, hlower, hsDt] with a hLa hwa ha
    obtain ⟨E, hE, hEW⟩ := hwa
    let H := H[h, δ] a
    have hH : 0 < H := mul_pos hh (Real.exp_pos _)
    have hH₁ : H ≤ 1 := ((one_lt_inv₀ hH).1
      ((Real.log_pos_iff (inv_nonneg.mpr hH.le)).1 (zero_lt_one.trans_le hLa))).le
    let T := E * H
    have hT : 0 < T := mul_pos hE hH
    have hmeas : AEStronglyMeasurable (fun ξ ↦ (lam ξ)⁻¹ • wDt (a, ξ)) volume :=
      (measurable_lam.inv.smul (hwDt.comp (measurable_const.prodMk measurable_id))).aestronglyMeasurable
    have hb : MemLp (fun ξ ↦ T • ((lam ξ)⁻¹ • wDt (a, ξ))) 2 volume := by
      refine (ha.const_smul (2 : ℝ)).of_le (hmeas.const_smul T) (.of_forall fun ξ ↦ ?_)
      have hξ := japaneseBracket_pos ξ
      have hq₀ : 0 ≤ (lam ξ + H⁻¹)⁻¹ :=
        inv_nonneg.mpr (add_nonneg hξ.le (inv_nonneg.mpr hH.le))
      have hW₀ := hE.le.trans (hEW ξ)
      change ‖T • ((lam ξ)⁻¹ • wDt (a, ξ))‖ ≤
        ‖(2 : ℝ) • ((W (a, ξ) * (lam ξ + H⁻¹)⁻¹) • wDt (a, ξ))‖
      simp only [norm_smul, Real.norm_of_nonneg hT.le,
        Real.norm_of_nonneg (inv_nonneg.mpr hξ.le),
        Real.norm_of_nonneg (mul_nonneg hW₀ hq₀), Real.norm_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
      calc
        _ = (E * (H * (lam ξ)⁻¹)) * ‖wDt (a, ξ)‖ := by dsimp only [T]; ring
        _ ≤ (W (a, ξ) * (2 * (lam ξ + H⁻¹)⁻¹)) * ‖wDt (a, ξ)‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul (hEW ξ) (joinFar_baseline_temporal_weight_le hH hH₁ ξ)
              (mul_nonneg hH.le (inv_nonneg.mpr hξ.le)) hW₀) (norm_nonneg _)
        _ = _ := by ring
    convert hb.const_smul T⁻¹ using 1
    funext ξ
    simp only [Pi.smul_apply, smul_smul, ← mul_assoc, inv_mul_cancel₀ hT.ne', one_mul]

/-- The scheduled weights in the main comparison estimate supply the two
spatial input bounds from the temporal estimate. -/
theorem ae_joinMain_input_slices_of_schedule {ν : Measure ℝ} [SFinite ν]
    {h δ γ s : ℝ} {A t K : ℕ → ℝ} {w wDt : ST → ℂ}
    (hh : 0 < h) (hδ : 0 ≤ δ) (ha : ∀ᵐ a ∂ν, 0 ≤ a) (hL : ∀ᵐ a ∂ν, 1 ≤ L[h, δ, a])
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i)
    (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (hw : Measurable w) (hwDt : Measurable wDt) :
    let W := sourcePlusWeight (sourceActiveLevels _ hB) K (smoothStageIncrement A t δ)
      (fun a ↦ γ * a) H[h, δ] s⁻¹
    MemLp (fun x ↦ W x • w x) 2 (ν.prod volume) →
    MemLp (fun x ↦ (W x * (lam x.2 + (H[h, δ] x.1)⁻¹)⁻¹) • wDt x) 2 (ν.prod volume) →
    (∀ᵐ a ∂ν, MemLp (fun ξ ↦ w (a, ξ)) 2 volume) ∧
      (∀ᵐ a ∂ν, MemLp (fun ξ ↦ (lam ξ)⁻¹ • wDt (a, ξ)) 2 volume) := by
  intro W hg hgDt
  have hW : Measurable W := by
    change Measurable (fun x ↦ W x)
    simpa only [W, sourcePlusWeight, thresholdWeightPlus, inv_inv] using
      (measurable_pos_smooth_schedule_thresholdWeight ht hB K γ h δ s).1
  have hlow : ∀ᵐ a ∂ν, ∃ E > (0 : ℝ), ∀ ξ, E ≤ W (a, ξ) := by
    filter_upwards [ha] with a haz
    refine ⟨Real.exp (γ * a), Real.exp_pos _, fun ξ ↦ ?_⟩
    dsimp only [W]
    rw [sourcePlusWeight, thresholdWeightPlus, thresholdWeight, Real.exp_le_exp]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦
      (smoothStageIncrement_nonneg_le (ht i) (hA i) hδ haz).1)
  exact ae_joinMain_input_slices hh hL hW hlow hw hwDt hg hgDt

/-- With the same scheduled temporal bounds used in the main comparison
estimate, every shift section of the actual five terms is absolutely
integrable almost everywhere. -/
theorem ae_joinMainIntegrableAt_of_temporal_bounds {ν : Measure ℝ} [SFinite ν]
    {h δ γ s : ℝ} {A t K : ℕ → ℝ} {c₁ : I₁ → ST → ℂ} {c₂ : I₂ → ST → ℂ}
    (b₁ : I₁ → ℝ → ℂ) {w wDt : ST → ℂ} (hh : 0 < h) (hδ : 0 ≤ δ)
    (ha : ∀ᵐ a ∂ν, 0 ≤ a) (hL : ∀ᵐ a ∂ν, 1 ≤ L[h, δ, a])
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i)
    (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (hc₁ : ∀ i, Measurable (c₁ i)) (hc₂ : ∀ i, Measurable (c₂ i))
    (hw : Measurable w) (hwDt : Measurable wDt)
    (hm₁ : ∀ i, ∀ᵐ a ∂ν, Integrable (fun z ↦ lam z ^ (2 : ℕ) * ‖c₁ i (a, z)‖))
    (hm₂ : ∀ i, ∀ᵐ a ∂ν, Integrable (fun z ↦ lam z ^ (2 : ℕ) * ‖c₂ i (a, z)‖)) :
    let W := sourcePlusWeight (sourceActiveLevels _ hB) K (smoothStageIncrement A t δ)
      (fun a ↦ γ * a) H[h, δ] s⁻¹
    MemLp (fun x ↦ W x • w x) 2 (ν.prod volume) →
    MemLp (fun x ↦ (W x * (lam x.2 + (H[h, δ] x.1)⁻¹)⁻¹) • wDt x) 2 (ν.prod volume) →
    ∀ᵐ x ∂(ν.prod volume), JoinMainIntegrableAt h δ c₁ c₂ b₁ w wDt x := by
  intro W hg hgDt
  obtain ⟨hs, hsDt⟩ := ae_joinMain_input_slices_of_schedule
    hh hδ ha hL ht hA hB hw hwDt hg hgDt
  exact ae_joinMainIntegrableAt_of_slices b₁ hh hL hc₁ hc₂ hw hwDt hm₁ hm₂ hs hsDt

/-- The join symbol and both actual time derivatives are even in frequency. -/
theorem joinMain_symbols_frequency_neg (h δ a : ℝ) (ξ : Space) :
    joinSymbol h δ (a, -ξ) = joinSymbol h δ (a, ξ) ∧
    joinSymbolDt h δ (a, -ξ) = joinSymbolDt h δ (a, ξ) ∧
    joinSymbolDtt h δ (a, -ξ) = joinSymbolDtt h δ (a, ξ) := by
  have he : (fun t ↦ joinSymbol h δ (t, -ξ)) = fun t ↦ joinSymbol h δ (t, ξ) := by
    funext t
    simp only [joinSymbol, japaneseBracket_neg]
  have hd : (fun t ↦ joinSymbolDt h δ (t, -ξ)) = fun t ↦ joinSymbolDt h δ (t, ξ) := by
    funext t
    simp only [joinSymbolDt, he]
  exact ⟨congrFun he a, congrFun hd a, by simp only [joinSymbolDtt, hd]⟩

/-- A first-order differential symbol reflects to its complex conjugate. -/
theorem joinT1Symbol_neg_eq_conj (i : I₁) (ξ : Space) :
    joinT1Symbol i (-ξ) = conj (joinT1Symbol i ξ) := by
  cases i with
  | none => simp only [joinT1Symbol, Option.elim_none, map_one]
  | some i =>
    change Complex.I * ((-(ξ i) : ℝ) : ℂ) = conj (Complex.I * (ξ i : ℂ))
    rw [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg, neg_mul, mul_neg]

/-- A second-order differential symbol, including each mixed derivative,
reflects to its complex conjugate. -/
theorem joinT2Symbol_neg_eq_conj (i : I₂) (ξ : Space) :
    joinT2Symbol i (-ξ) = conj (joinT2Symbol i ξ) := by
  rcases i with _ | (i | ⟨i, j⟩)
  · simp only [joinT2Symbol, Option.elim_none, map_one]
  · exact joinT1Symbol_neg_eq_conj (some i) ξ
  · simp only [joinT2Symbol, Option.elim_some, Sum.elim_inr, map_mul, joinT1Symbol_neg_eq_conj]

/-- The full factor `(2 * Real.pi)^n` for an unscaled cycles coefficient,
including one at the constant atom, commutes with conjugation. -/
theorem joinCyclesCoefficient_conj (n : ℕ) (c : ℂ) :
    joinCyclesCoefficient n (conj c) = conj (joinCyclesCoefficient n c) := by
  simp only [joinCyclesCoefficient, Complex.real_smul, map_mul, Complex.conj_ofReal]

/-- The first-order symbol in unscaled cycles has multiplier 2πiξⱼ on
the jth derivative coefficient and multiplier one on the multiplication
coefficient. The formula also applies to the constant coefficients. -/
theorem joinMainTransportSymbol_cycles (c : I₁ → ST → ℂ) (x : ST) (ξ : Space) :
    joinMainTransportSymbol (fun i y ↦ joinCyclesCoefficient (i.elim 0 (fun _ ↦ 1)) (c i y)) x ξ =
      c none x + ∑ i : Fin 3, c (some i) x *
        ((2 * Real.pi : ℝ) • (Complex.I * (ξ i : ℂ))) := by
  simp only [joinMainTransportSymbol, joinCyclesCoefficient, Option.elim_none, Option.elim_some,
    pow_zero, pow_one, one_smul, joinT1Symbol, smul_mul_assoc, mul_smul_comm]

/-- Inserting the unscaled cycles factor preserves joint Hermitian symmetry. -/
theorem joint_hermitian_ae.joinCyclesCoefficient {μ : Measure ST} {c : ST → ℂ}
    (hc : joint_hermitian_ae μ c) (n : ℕ) :
    joint_hermitian_ae μ (fun x ↦ joinCyclesCoefficient n (c x)) :=
  hc.mono fun _ hx ↦ by dsimp only; rw [hx, joinCyclesCoefficient_conj]

private theorem joinMain_integral_reflect (f g : Space → ℂ)
    (he : ∀ᵐ z : Space, f (-z) = conj (g z)) :
    (∫ z, f z) = conj (∫ z, g z) := by
  have hm := (LinearIsometryEquiv.neg ℝ (E := Space)).measurePreserving
  rw [← hm.integral_comp measurableEmbedding_neg f, ← integral_conj]
  exact integral_congr_ae he

private theorem joinMain_convolution_reflect {c v : Space → ℂ}
    (hc : hermitian_ae c) (hv : hermitian_ae v) (ξ : Space) :
    complexConvolution c v (-ξ) = conj (complexConvolution c v ξ) := by
  have hs := ((volume : Measure Space).measurePreserving_sub_left ξ).quasiMeasurePreserving.ae hv
  apply joinMain_integral_reflect
  filter_upwards [hc, hs] with z hz hz'
  change v (-(ξ - z)) = conj (v (ξ - z)) at hz'
  rw [neg_sub_neg, ← neg_sub ξ z, hz, hz', map_mul]

private theorem joinSpatialCommutator_reflect {h δ a : ℝ} {c u : ST → ℂ} {p : Space → ℂ}
    (hc : hermitian_ae (fun z ↦ c (a, z))) (hu : hermitian_ae (fun ξ ↦ u (a, ξ)))
    (hp : ∀ ξ, p (-ξ) = conj (p ξ)) (ξ : Space) :
    joinSpatialCommutator h δ a c u p (-ξ) = conj (joinSpatialCommutator h δ a c u p ξ) := by
  have hpu : hermitian_ae (fun η ↦ p η * u (a, η)) :=
    hu.mono fun η hη ↦ by
      dsimp only at hη ⊢
      rw [hp, hη, map_mul]
  have hpJu : hermitian_ae (fun η ↦ p η * ((joinSymbol h δ (a, η) : ℂ) * u (a, η))) :=
    hu.mono fun η hη ↦ by
      dsimp only at hη ⊢
      rw [hp, hη, (joinMain_symbols_frequency_neg h δ a η).1, map_mul, map_mul, Complex.conj_ofReal]
  rw [joinSpatialCommutator, joinSpatialCommutator, joinMain_convolution_reflect hc hpJu,
    joinMain_convolution_reflect hc hpu, (joinMain_symbols_frequency_neg h δ a ξ).1,
    map_sub, map_mul, Complex.conj_ofReal]

private theorem joinMainTransportSymbol_reflect {c d : I₁ → ST → ℂ} {x y : ST}
    (hc : ∀ i, c i x = conj (d i y)) (ξ : Space) :
    joinMainTransportSymbol c x (-ξ) = conj (joinMainTransportSymbol d y ξ) := by
  simp only [joinMainTransportSymbol, hc, joinT1Symbol_neg_eq_conj, map_add, map_sum, map_mul]

/-- The third time term, with the constant atom included in its shift measure. -/
@[expose] noncomputable def joinMainTransportTerm (h δ : ℝ)
    (c : I₁ → ST → ℂ) (b : I₁ → ℝ → ℂ) (w : ST → ℂ) (x : ST) : ℂ :=
  ∫ z, joinMainTransportSymbol (joinMainShiftCoefficient c b) (x.1, z) (x.2 - z) *
    (joinSymbolDt h δ (x.1, x.2 - z) • w (x.1, x.2 - z)) ∂joinMainShiftMeasure

/-- The pure time multipliers and the transport term give the three time
terms in their original order. -/
theorem joinMainTimeTerms_eq_add_transport (h δ : ℝ) (c : I₁ → ST → ℂ)
    (b : I₁ → ℝ → ℂ) (w wDt : ST → ℂ) :
    joinMainTimeTerms h δ c b w wDt =
      (fun x ↦ (2 * joinSymbolDt h δ x) • wDt x) +
        (fun x ↦ joinSymbolDtt h δ x • w x) + joinMainTransportTerm h δ c b w := by
  funext x
  exact joinMainTimeTerms_apply h δ c b w wDt x

/-- Under absolute convergence the constant atom contributes the first-order
Fourier multiplier evaluated at the output frequency. -/
theorem joinMainTransportTerm_apply_of_integrable {h δ : ℝ} {c : I₁ → ST → ℂ}
    (b : I₁ → ℝ → ℂ) {w : ST → ℂ} {x : ST}
    (hi : Integrable (fun z ↦ joinMainTransportSymbol c (x.1, z) (x.2 - z) *
      (joinSymbolDt h δ (x.1, x.2 - z) • w (x.1, x.2 - z)))) :
    joinMainTransportTerm h δ c b w x =
      (∫ z, joinMainTransportSymbol c (x.1, z) (x.2 - z) *
        (joinSymbolDt h δ (x.1, x.2 - z) • w (x.1, x.2 - z))) +
      joinMainTransportSymbol (fun i y ↦ b i y.1) x x.2 * (joinSymbolDt h δ x • w x) := by
  have he := joinMainTimeTerms_apply_of_integrable h δ c b w 0 x hi
  rw [joinMainTimeTerms_eq_add_transport] at he
  exact add_left_cancel he

/-- The two pure time terms, the time transport, and the two spatial brackets,
in the order in which they occur in the main commutator. -/
@[expose] noncomputable def joinMainTerms (h δ : ℝ)
    (c₁ : I₁ → ST → ℂ) (c₂ : I₂ → ST → ℂ) (b₁ : I₁ → ℝ → ℂ)
    (w wDt : ST → ℂ) (x : ST) : ℂ × ℂ × ℂ × ℂ × ℂ :=
  ((2 * joinSymbolDt h δ x) • wDt x, joinSymbolDtt h δ x • w x,
    joinMainTransportTerm h δ c₁ b₁ w x,
    ∑ i, joinSpatialCommutator h δ x.1 (c₁ i) wDt (joinT1Symbol i) x.2,
    ∑ i, joinSpatialCommutator h δ x.1 (c₂ i) w (joinT2Symbol i) x.2)

private theorem joinMainTerms_add {h δ : ℝ} {c₁ : I₁ → ST → ℂ} {c₂ : I₂ → ST → ℂ}
    {b₁ : I₁ → ℝ → ℂ} {u uDt v vDt : ST → ℂ} {x : ST}
    (hu : JoinMainIntegrableAt h δ c₁ c₂ b₁ u uDt x)
    (hv : JoinMainIntegrableAt h δ c₁ c₂ b₁ v vDt x) :
    joinMainTerms h δ c₁ c₂ b₁ (u + v) (uDt + vDt) x =
      joinMainTerms h δ c₁ c₂ b₁ u uDt x + joinMainTerms h δ c₁ c₂ b₁ v vDt x := by
  have hadd {c f g : ST → ℂ} {p : Space → ℂ}
      (hf : JoinSpatialIntegrableAt h δ c f p x) (hg : JoinSpatialIntegrableAt h δ c g p x) :
      joinSpatialCommutator h δ x.1 c (f + g) p x.2 =
        joinSpatialCommutator h δ x.1 c f p x.2 + joinSpatialCommutator h δ x.1 c g p x.2 := by
    simp only [joinSpatialCommutator, complexConvolution, Pi.add_apply, mul_add,
      integral_add hf.1 hg.1, integral_add hf.2 hg.2]
    abel
  simp only [joinMainTerms, Prod.mk_add_mk, Pi.add_apply, smul_add, joinMainTransportTerm,
    mul_add, integral_add hu.2.2 hv.2.2, fun i ↦ hadd (hu.1 i) (hv.1 i),
    fun i ↦ hadd (hu.2.1 i) (hv.2.1 i), Finset.sum_add_distrib]

/-- Each of the five terms is homogeneous under simultaneous real scaling. -/
theorem joinMainTerms_smul (h δ r : ℝ) (c₁ : I₁ → ST → ℂ) (c₂ : I₂ → ST → ℂ)
    (b₁ : I₁ → ℝ → ℂ) (w wDt : ST → ℂ) (x : ST) :
    joinMainTerms h δ c₁ c₂ b₁ (r • w) (r • wDt) x =
      r • joinMainTerms h δ c₁ c₂ b₁ w wDt x := by
  have hsmul (c u : ST → ℂ) (p : Space → ℂ) :
      joinSpatialCommutator h δ x.1 c (r • u) p x.2 =
        r • joinSpatialCommutator h δ x.1 c u p x.2 := by
    simp only [joinSpatialCommutator, complexConvolution, Pi.smul_apply,
      mul_smul_comm, integral_smul, smul_sub]
  simp only [joinMainTerms, Prod.smul_mk, Pi.smul_apply, joinMainTransportTerm, hsmul,
    ← Finset.smul_sum, mul_smul_comm, smul_comm (2 * joinSymbolDt h δ x) r,
    smul_comm (joinSymbolDtt h δ x) r, smul_comm (joinSymbolDt h δ (x.1, _)) r, integral_smul]

/-- Each of the five terms respects real linear combinations of the joint
inputs on the spatial slices supplied by the temporal bounds. -/
theorem joinMainTerms_ae_linear_combination {ν : Measure ℝ} [SFinite ν]
    {h δ : ℝ} {c₁ : I₁ → ST → ℂ} {c₂ : I₂ → ST → ℂ} (b₁ : I₁ → ℝ → ℂ)
    {u uDt v vDt : ST → ℂ} (r s : ℝ) (hh : 0 < h) (hL : ∀ᵐ a ∂ν, 1 ≤ L[h, δ, a])
    (hc₁ : ∀ i, Measurable (c₁ i)) (hc₂ : ∀ i, Measurable (c₂ i))
    (hu : Measurable u) (huDt : Measurable uDt) (hv : Measurable v) (hvDt : Measurable vDt)
    (hm₁ : ∀ i, ∀ᵐ a ∂ν, Integrable (fun z ↦ lam z ^ (2 : ℕ) * ‖c₁ i (a, z)‖))
    (hm₂ : ∀ i, ∀ᵐ a ∂ν, Integrable (fun z ↦ lam z ^ (2 : ℕ) * ‖c₂ i (a, z)‖))
    (hsu : ∀ᵐ a ∂ν, MemLp (fun ξ ↦ u (a, ξ)) 2 volume)
    (hsuDt : ∀ᵐ a ∂ν, MemLp (fun ξ ↦ (lam ξ)⁻¹ • uDt (a, ξ)) 2 volume)
    (hsv : ∀ᵐ a ∂ν, MemLp (fun ξ ↦ v (a, ξ)) 2 volume)
    (hsvDt : ∀ᵐ a ∂ν, MemLp (fun ξ ↦ (lam ξ)⁻¹ • vDt (a, ξ)) 2 volume) :
    joinMainTerms h δ c₁ c₂ b₁ (r • u + s • v) (r • uDt + s • vDt) =ᵐ[ν.prod volume]
      r • joinMainTerms h δ c₁ c₂ b₁ u uDt + s • joinMainTerms h δ c₁ c₂ b₁ v vDt := by
  have scale (f : ST → ℂ) (a k : ℝ)
      (hf : MemLp (fun ξ ↦ (lam ξ)⁻¹ • f (a, ξ)) 2 volume) :
      MemLp (fun ξ ↦ (lam ξ)⁻¹ • (k • f) (a, ξ)) 2 volume := by
    have heq : (fun ξ ↦ (lam ξ)⁻¹ • (k • f) (a, ξ)) =
        k • (fun ξ ↦ (lam ξ)⁻¹ • f (a, ξ)) :=
      funext fun ξ ↦ smul_comm (lam ξ)⁻¹ k (f (a, ξ))
    rw [heq]
    exact hf.const_smul k
  have hir := ae_joinMainIntegrableAt_of_slices b₁ hh hL hc₁ hc₂ (hu.const_smul r)
    (huDt.const_smul r) hm₁ hm₂ (hsu.mono fun _ hx ↦ hx.const_smul r)
    (hsuDt.mono fun a hx ↦ scale uDt a r hx)
  have his := ae_joinMainIntegrableAt_of_slices b₁ hh hL hc₁ hc₂ (hv.const_smul s)
    (hvDt.const_smul s) hm₁ hm₂ (hsv.mono fun _ hx ↦ hx.const_smul s)
    (hsvDt.mono fun a hx ↦ scale vDt a s hx)
  filter_upwards [hir, his] with x hx hy
  change joinMainTerms h δ c₁ c₂ b₁ (r • u + s • v) (r • uDt + s • vDt) x =
    r • joinMainTerms h δ c₁ c₂ b₁ u uDt x + s • joinMainTerms h δ c₁ c₂ b₁ v vDt x
  rw [joinMainTerms_add hx hy, joinMainTerms_smul, joinMainTerms_smul]

/-- The actual five-term sum respects real linear combinations of the joint
inputs on the spatial slices supplied by the temporal bounds. -/
theorem joinMainCommutator_ae_linear_combination {ν : Measure ℝ} [SFinite ν]
    {h δ : ℝ} {c₁ : I₁ → ST → ℂ} {c₂ : I₂ → ST → ℂ} (b₁ : I₁ → ℝ → ℂ)
    {u uDt v vDt : ST → ℂ} (r s : ℝ) (hh : 0 < h) (hL : ∀ᵐ a ∂ν, 1 ≤ L[h, δ, a])
    (hc₁ : ∀ i, Measurable (c₁ i)) (hc₂ : ∀ i, Measurable (c₂ i))
    (hu : Measurable u) (huDt : Measurable uDt) (hv : Measurable v) (hvDt : Measurable vDt)
    (hm₁ : ∀ i, ∀ᵐ a ∂ν, Integrable (fun z ↦ lam z ^ (2 : ℕ) * ‖c₁ i (a, z)‖))
    (hm₂ : ∀ i, ∀ᵐ a ∂ν, Integrable (fun z ↦ lam z ^ (2 : ℕ) * ‖c₂ i (a, z)‖))
    (hsu : ∀ᵐ a ∂ν, MemLp (fun ξ ↦ u (a, ξ)) 2 volume)
    (hsuDt : ∀ᵐ a ∂ν, MemLp (fun ξ ↦ (lam ξ)⁻¹ • uDt (a, ξ)) 2 volume)
    (hsv : ∀ᵐ a ∂ν, MemLp (fun ξ ↦ v (a, ξ)) 2 volume)
    (hsvDt : ∀ᵐ a ∂ν, MemLp (fun ξ ↦ (lam ξ)⁻¹ • vDt (a, ξ)) 2 volume) :
    joinMainCommutator h δ c₁ c₂ b₁ (r • u + s • v) (r • uDt + s • vDt) =ᵐ[ν.prod volume]
      r • joinMainCommutator h δ c₁ c₂ b₁ u uDt + s • joinMainCommutator h δ c₁ c₂ b₁ v vDt := by
  have hl := joinMainTerms_ae_linear_combination b₁ r s hh hL hc₁ hc₂ hu huDt hv hvDt
    hm₁ hm₂ hsu hsuDt hsv hsvDt
  filter_upwards [hl] with x hx
  let total (q : ℂ × ℂ × ℂ × ℂ × ℂ) : ℂ :=
    (q.1 + q.2.1 + q.2.2.1) + (q.2.2.2.1 + q.2.2.2.2)
  have hsum (w wDt : ST → ℂ) :
      total (joinMainTerms h δ c₁ c₂ b₁ w wDt x) = joinMainCommutator h δ c₁ c₂ b₁ w wDt x := by
    rw [joinMainCommutator, Pi.add_apply, joinMainTimeTerms_eq_add_transport]
    rfl
  have he := congrArg total hx
  change total (joinMainTerms h δ c₁ c₂ b₁ (r • u + s • v) (r • uDt + s • vDt) x) =
    total (r • joinMainTerms h δ c₁ c₂ b₁ u uDt x +
      s • joinMainTerms h δ c₁ c₂ b₁ v vDt x) at he
  rw [hsum] at he
  simp only [Pi.add_apply, Pi.smul_apply]
  rw [← hsum u uDt, ← hsum v vDt, he]
  simp only [total, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_add]
  abel

/-- Both spatial brackets preserve Hermitian symmetry for each coefficient
and its corresponding symbol. -/
theorem joinMainSpatialTerms_hermitian {ν : Measure ℝ} {h δ : ℝ}
    {c₁ : I₁ → ST → ℂ} {c₂ : I₂ → ST → ℂ} {w wDt : ST → ℂ}
    (hc₁ : ∀ i, joint_hermitian_ae (ν.prod volume) (c₁ i))
    (hc₂ : ∀ i, joint_hermitian_ae (ν.prod volume) (c₂ i))
    (hw : joint_hermitian_ae (ν.prod volume) w)
    (hwDt : joint_hermitian_ae (ν.prod volume) wDt) :
    (∀ i, joint_hermitian_ae (ν.prod volume)
      (fun x ↦ joinSpatialCommutator h δ x.1 (c₁ i) wDt (joinT1Symbol i) x.2)) ∧
    (∀ i, joint_hermitian_ae (ν.prod volume)
      (fun x ↦ joinSpatialCommutator h δ x.1 (c₂ i) w (joinT2Symbol i) x.2)) := by
  have hs {c u : ST → ℂ} {p : Space → ℂ}
      (hc : joint_hermitian_ae (ν.prod volume) c) (hu : joint_hermitian_ae (ν.prod volume) u)
      (hp : ∀ ξ, p (-ξ) = conj (p ξ)) :
      joint_hermitian_ae (ν.prod volume) (fun x ↦ joinSpatialCommutator h δ x.1 c u p x.2) := by
    have hc' : ∀ᵐ a ∂ν, hermitian_ae (fun z ↦ c (a, z)) := Measure.ae_ae_of_ae_prod hc
    have hu' : ∀ᵐ a ∂ν, hermitian_ae (fun ξ ↦ u (a, ξ)) := Measure.ae_ae_of_ae_prod hu
    exact (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := (volume : Measure Space))).ae
      (hc'.and hu') |>.mono fun x hx ↦ joinSpatialCommutator_reflect hx.1 hx.2 hp x.2
  exact ⟨fun i ↦ hs (hc₁ i) hwDt (joinT1Symbol_neg_eq_conj i),
    fun i ↦ hs (hc₂ i) hw (joinT2Symbol_neg_eq_conj i)⟩

/-- The actual time transport preserves Hermitian symmetry on the input
slices. Varying coefficients reflect in the shift variable, and constant
coefficients are real at the zero shift atom. -/
theorem joinMainTransportTerm_hermitian {ν : Measure ℝ} [SFinite ν]
    {h δ : ℝ} {c : I₁ → ST → ℂ} {b : I₁ → ℝ → ℂ} {w : ST → ℂ}
    (hh : 0 < h) (hL : ∀ᵐ a ∂ν, 1 ≤ L[h, δ, a])
    (hc : ∀ i, Measurable (c i)) (hw : Measurable w)
    (hm : ∀ i, ∀ᵐ a ∂ν, Integrable (fun z ↦ lam z ^ (2 : ℕ) * ‖c i (a, z)‖))
    (hs : ∀ᵐ a ∂ν, MemLp (fun ξ ↦ w (a, ξ)) 2 volume)
    (hcR : ∀ i, joint_hermitian_ae (ν.prod volume) (c i))
    (hbR : ∀ i, ∀ᵐ a ∂ν, b i a = conj (b i a))
    (hwR : joint_hermitian_ae (ν.prod volume) w) :
    joint_hermitian_ae (ν.prod volume) (joinMainTransportTerm h δ c b w) := by
  have hi := ae_integrable_joinMainTransport_volume hh hL hc hw hm hs
  have hn := (MeasurePreserving.id ν).prod
    ((LinearIsometryEquiv.neg ℝ (E := Space)).measurePreserving)
  have hir := hn.quasiMeasurePreserving.ae hi
  have hf := Measure.quasiMeasurePreserving_fst (μ := ν) (ν := (volume : Measure Space))
  have hcs (i : I₁) : ∀ᵐ a ∂ν, hermitian_ae (fun z ↦ c i (a, z)) :=
    Measure.ae_ae_of_ae_prod (hcR i)
  have hws : ∀ᵐ a ∂ν, hermitian_ae (fun ξ ↦ w (a, ξ)) :=
    Measure.ae_ae_of_ae_prod hwR
  filter_upwards [hi, hir, hf.ae (ae_all_iff.mpr hcs), hf.ae (ae_all_iff.mpr hbR),
    hf.ae hws, hwR] with x hix hixr hcx hbx hwx hwξ
  rcases x with ⟨a, ξ⟩
  change Integrable (fun z ↦ joinMainTransportSymbol c (a, z) (-ξ - z) *
    (joinSymbolDt h δ (a, -ξ - z) • w (a, -ξ - z))) at hixr
  change joinMainTransportTerm h δ c b w (a, -ξ) =
    conj (joinMainTransportTerm h δ c b w (a, ξ))
  rw [joinMainTransportTerm_apply_of_integrable b hixr, joinMainTransportTerm_apply_of_integrable b hix,
    map_add]
  have hweight (η : Space) := (joinMain_symbols_frequency_neg h δ a η).2.1
  have hfR : (∫ z, joinMainTransportSymbol c (a, z) (-ξ - z) *
      (joinSymbolDt h δ (a, -ξ - z) • w (a, -ξ - z))) =
      conj (∫ z, joinMainTransportSymbol c (a, z) (ξ - z) *
        (joinSymbolDt h δ (a, ξ - z) • w (a, ξ - z))) := by
    apply joinMain_integral_reflect
    have hws' := ((volume : Measure Space).measurePreserving_sub_left ξ).quasiMeasurePreserving.ae hwx
    filter_upwards [ae_all_iff.mpr hcx, hws'] with z hz hwz
    change w (a, -(ξ - z)) = conj (w (a, ξ - z)) at hwz
    rw [neg_sub_neg, ← neg_sub ξ z, joinMainTransportSymbol_reflect hz, hweight, hwz]
    simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]
  have hb := joinMainTransportSymbol_reflect (c := fun i y ↦ b i y.1)
    (d := fun i y ↦ b i y.1) (x := (a, -ξ)) (y := (a, ξ)) hbx ξ
  rw [hfR, hb, hweight, hwξ]
  simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]

/-- Both pure time terms preserve Hermitian symmetry separately. -/
theorem joinMainPureTimeTerms_hermitian {μ : Measure ST} {h δ : ℝ} {w wDt : ST → ℂ}
    (hw : joint_hermitian_ae μ w) (hwDt : joint_hermitian_ae μ wDt) :
    joint_hermitian_ae μ (fun x ↦ (2 * joinSymbolDt h δ x) • wDt x) ∧
      joint_hermitian_ae μ (fun x ↦ joinSymbolDtt h δ x • w x) :=
  ⟨hwDt.smul_even (w := fun x ↦ 2 * joinSymbolDt h δ x)
    (.of_forall fun x ↦ congrArg (2 * ·) (joinMain_symbols_frequency_neg h δ x.1 x.2).2.1),
    hw.smul_even (w := joinSymbolDtt h δ)
      (.of_forall fun x ↦ (joinMain_symbols_frequency_neg h δ x.1 x.2).2.2)⟩

/-- All five terms preserve joint Hermitian symmetry, with the spatial
coefficients summed and the constant atom retained in the transport. -/
theorem joinMainCommutator_hermitian {ν : Measure ℝ} [SFinite ν]
    {h δ : ℝ} {c₁ : I₁ → ST → ℂ} {c₂ : I₂ → ST → ℂ} {b₁ : I₁ → ℝ → ℂ} {w wDt : ST → ℂ}
    (hh : 0 < h) (hL : ∀ᵐ a ∂ν, 1 ≤ L[h, δ, a])
    (hc₁ : ∀ i, Measurable (c₁ i)) (hw : Measurable w)
    (hm₁ : ∀ i, ∀ᵐ a ∂ν, Integrable (fun z ↦ lam z ^ (2 : ℕ) * ‖c₁ i (a, z)‖))
    (hs : ∀ᵐ a ∂ν, MemLp (fun ξ ↦ w (a, ξ)) 2 volume)
    (hc₁R : ∀ i, joint_hermitian_ae (ν.prod volume) (c₁ i))
    (hc₂R : ∀ i, joint_hermitian_ae (ν.prod volume) (c₂ i))
    (hb₁R : ∀ i, ∀ᵐ a ∂ν, b₁ i a = conj (b₁ i a))
    (hwR : joint_hermitian_ae (ν.prod volume) w)
    (hwDtR : joint_hermitian_ae (ν.prod volume) wDt) :
    joint_hermitian_ae (ν.prod volume) (joinMainCommutator h δ c₁ c₂ b₁ w wDt) := by
  obtain ⟨hfirst, hsecond⟩ := joinMainPureTimeTerms_hermitian (h := h) (δ := δ) hwR hwDtR
  have hthird := joinMainTransportTerm_hermitian hh hL hc₁ hw hm₁ hs hc₁R hb₁R hwR
  obtain ⟨hfourth, hfifth⟩ := joinMainSpatialTerms_hermitian (h := h) (δ := δ) hc₁R hc₂R hwR hwDtR
  have hbrackets : joint_hermitian_ae (ν.prod volume) (joinT1T2Bracket h δ c₁ c₂ wDt w) := by
    filter_upwards [ae_all_iff.mpr hfourth, ae_all_iff.mpr hfifth] with x hx₁ hx₂
    simp only [joinT1T2Bracket, map_add, map_sum]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ hx₁ i)
      (Finset.sum_congr rfl fun i _ ↦ hx₂ i)
  rw [joinMainCommutator, joinMainTimeTerms_eq_add_transport]
  exact ((hfirst.add hsecond).add hthird).add hbrackets

end NLW
