module

public import NLW.Acoustic.VanishCloseAssembleFaceMember
public import NLW.Acoustic.VanishCloseAssembleFaceOperator

import NLW.Acoustic.VanishCloseAssembleFaceCurrent
import NLW.Acoustic.VanishCloseFixedRowsLowSlice
import NLW.Acoustic.VanishCloseFixedRowsFields
import NLW.Acoustic.VanishCloseFixedRowsPairing
import NLW.Scalar.AdjointCarrierCycles
import all NLW.Acoustic.VanishCloseRowsEvolution
import all NLW.Scalar.AdjointPair
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The transport identity of one member

(8.13), at finite scale. The derivative of the current has integral zero, and at each time its
imaginary part is the integrand of `assembleBalance` up to the errors of `exists_assemble_identity`.

* `AssembleMember`: the hypotheses on the coefficients of one member.
* `exists_assembleBalance_le`: the bound of `assembleBalance`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "J" => japaneseBracket
local notation "PS" => ℝ × WeylPhaseAmbient × Space
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))

/-- The hypotheses on one member: smooth coefficients which are flat outside a compact set on each time slice, and on the
times of the support of the test `v` the Fourier coefficients of the drift and of the metric perturbation have the
bounds `A` and `M` and differ by `x₀` from those of the smooth `P`, `g'` at the phase `θ`. -/
structure AssembleMember (P : Fin 3 → WeylPhaseAmbient × Space → ℝ)
    (g' : Fin 3 → Fin 3 → WeylPhaseAmbient × Space → ℝ) (θ : ℝ → WeylPhaseAmbient) (v : CT → ℂ)
    (D : Fin 3 → CT → ℝ) (g : Fin 3 → Fin 3 → CT → ℝ) (x₀ A M : ℝ) : Prop where
  test_smooth : ContDiff ℝ ∞ v
  test_compact : HasCompactSupport v
  drift_smooth : ∀ i, ContDiff ℝ ∞ (D i)
  metric_smooth : ∀ i j, ContDiff ℝ ∞ (g i j)
  drift_compact : ∀ i a, HasCompactSupport (D i ∘ scalarSliceMap a)
  metric_compact : ∀ i j a, HasCompactSupport ((fun x ↦ g i j x - if i = j then 1 else 0) ∘ scalarSliceMap a)
  metric_symm : ∀ i j, g i j = g j i
  drift_close : ∀ x ∈ tsupport v, ∀ i, FixedRowsAmp x₀ fun z _ ↦
    scalarSpatialFourier (fun x ↦ (D i x : ℂ)) (x.1, z) - assembleFourier (P i) (θ x.1) z
  drift_amp : ∀ x ∈ tsupport v, ∀ i, FixedRowsAmp A fun z _ ↦ scalarSpatialFourier (fun x ↦ (D i x : ℂ)) (x.1, z)
  drift_deriv : ∀ x ∈ tsupport v, ∀ i, FixedRowsAmp M fun z _ ↦
    2 * Real.pi * Complex.I * (z i : ℝ) * scalarSpatialFourier (fun x ↦ (D i x : ℂ)) (x.1, z)
  metric_close : ∀ x ∈ tsupport v, ∀ i j, FixedRowsAmp x₀ fun z _ ↦
    fixedRowsSlicePotential g x.1 i j z - assembleFourier (g' i j) (θ x.1) z
  metric_amp : ∀ x ∈ tsupport v, ∀ i j, FixedRowsAmp A fun z _ ↦ fixedRowsSlicePotential g x.1 i j z

private theorem conj_potential (g : Fin 3 → Fin 3 → CT → ℝ) (t : ℝ) (i j : Fin 3) (z : Space) :
    conj (fixedRowsSlicePotential g t i j (-z)) = fixedRowsSlicePotential g t i j z := by
  unfold fixedRowsSlicePotential scalarSpatialFourier
  rw [Real.fourier_eq, Real.fourier_eq, ← integral_conj]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [Circle.smul_def, smul_eq_mul, map_mul, inner_neg_right, neg_neg]
  refine congrArg₂ (· * ·) ?_ (Complex.conj_ofReal _)
  rw [← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv]

private theorem op_zero (G : PS × Space → ℝ) (H : ℝ) (θ : WeylPhaseAmbient) (x : Space) :
    assembleOp G H θ (fun _ ↦ 0) x = 0 := by
  simp [assembleOp, weylFourierOp]

private theorem memLp_slice_norm {f : ST → ℂ} (hf : Measurable f) (h₂ : MemLp f 2 MST) :
    Integrable (fun t ↦ lpNorm (fun x ↦ f (t, x)) 2 volume ^ 2) ∧
      ∫ t, lpNorm (fun x ↦ f (t, x)) 2 volume ^ 2 = lpNorm f 2 MST ^ 2 := by
  obtain ⟨h, he⟩ := memLp_rowsSlice hf h₂
  have hn (t : ℝ) : lpNorm (fun x ↦ f (t, x)) 2 volume = ‖rowsSlice f t‖ := (norm_rowsSlice_eq f t).symm
  simp only [hn]
  exact ⟨h.norm.integrable_sq, by rw [← he, lpNorm_two_sq_eq_integral h.aestronglyMeasurable]⟩

variable {G : PS × Space → ℝ}

/-- (8.13), at finite scale, for one member with the scale `H = k e^{-δ t}`, `k ≤ 1`: if the
gradient, the saturated velocity and the forcing have norms at most `N`, `N` and `N'`, then
`assembleBalance` is bounded by `(C₀ x₀ + C k (1 + M)) N²` and an arbitrarily small multiple of
`N²`, up to a multiple of `N'²`. The constant `C₀` depends on the test and the numbers `δ`, `c`, `Ω`
only. -/
theorem exists_assembleBalance_le (hG : AssembleTest G) {δ : ℝ} (hδ : 0 < δ) (c : ℝ) (Ω : ℝ × ℝ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ {P : Fin 3 → WeylPhaseAmbient × Space → ℝ}
      {g' : Fin 3 → Fin 3 → WeylPhaseAmbient × Space → ℝ}, (∀ i, AssembleSmooth (P i)) →
      (∀ i j, AssembleSmooth (g' i j)) → ∃ C : ℝ, 0 ≤ C ∧ ∀ {k : ℝ}, 0 < k → k ≤ 1 →
      ∀ {θ : ℝ → WeylPhaseAmbient}, AssembleFlow δ Ω (carrierScale k δ) θ → ∀ {v : CT → ℂ}
      {D : Fin 3 → CT → ℝ} {g : Fin 3 → Fin 3 → CT → ℝ} {x₀ A M : ℝ}, 0 ≤ x₀ → 0 ≤ A → 0 ≤ M →
      AssembleMember P g' θ v D g x₀ A M → (∀ x ∈ tsupport v, 0 ≤ x.1) → ∀ {V₀ : ℝ → ℝ} {W₀ : CT → ℝ},
      Continuous V₀ → ∀ {N N' s : ℝ}, 0 < s → adjointBracketNorm v ≤ N →
      lpNorm (fun z : ST ↦ carrierR (carrierScale k δ z.1) (adjointAngularFrequency z.2) •
        scalarSpatialFourier (scalarTransport D v) z) 2 MST ≤ N →
      scalarL2Norm (rowsForcing D g (carrierScale k δ) V₀ W₀ c v) ≤ N' →
      |assembleBalance δ c Ω P g' G (carrierScale k δ) θ (assembleDisplacement (carrierScale k δ) v)
        (scalarSpatialFourier (scalarTransport D v))| ≤
          4 * (C₀ * x₀ + C * (k * (1 + M))) * N ^ 2 + C * (s * N ^ 2 + s⁻¹ * N' ^ 2) := by
  obtain ⟨C₀, hC₀, h⟩ := exists_assemble_identity hG δ c Ω
  refine ⟨C₀, hC₀, fun {P g'} hP hg' ↦ ?_⟩
  obtain ⟨C, hC, h⟩ := h hP hg'
  refine ⟨C, hC, fun {k} hk hk₁ {θ} hF {v D g x₀ A M} hx₀ hA hM hm ht {V₀ W₀} hV {N N' s} hs hN hN₂ hN' ↦ ?_⟩
  obtain ⟨hv, hc, hD, hg, hDc, hgc, hsym, m₁, m₂, m₃, m₄, m₅⟩ := hm
  let H := carrierScale k δ
  have hH (t : ℝ) : 0 < H t := mul_pos hk (Real.exp_pos _)
  have hHk {t : ℝ} (ht : 0 ≤ t) : H t ≤ k :=
    mul_le_of_le_one_right hk.le (Real.exp_le_one_iff.mpr (by nlinarith only [mul_nonneg hδ.le ht]))
  have hHc : Continuous H := hF.continuous.1
  have hT : IsTest (scalarTransport D v) := isTest_transport hD ⟨hv, hc⟩
  have hTs := tsupport_scalarTransport_subset D v
  let U := assembleDisplacement H v
  let Y := scalarSpatialFourier (scalarTransport D v)
  let Fo := scalarSpatialFourier (rowsForcing D g H V₀ W₀ c v)
  let y (z : ST) : ℂ := (√2 * carrierR (H z.1) (adjointAngularFrequency z.2) : ℝ) • Y z
  obtain ⟨hFoc, hFos⟩ := continuous_rowsForcing (W₀ := W₀) (c := c) hD hg hv hc hHc
    (fun t ↦ (hH t).ne') hV
  obtain ⟨hFom, hFo₁, hFo₂, hFoe⟩ := memLp_scalarSpatialFourier_of_continuous hFoc hFos
  obtain ⟨hZm, hZ₁, hZ₂⟩ := memLp_assemble_bracket hv hc
  have hZN : lpNorm (rowsBracketField v) 2 MST = adjointBracketNorm v :=
    (scalarL2Norm_eq_lpNorm hZm.aestronglyMeasurable).symm
  -- the saturated velocity
  have hRm : Measurable fun z : ST ↦ √2 * carrierR (H z.1) (adjointAngularFrequency z.2) := by
    have h₁ : Continuous fun z : ST ↦ H z.1 * japaneseBracket (adjointAngularFrequency z.2) := by
      have : Continuous (japaneseBracket : Space → ℝ) := lipschitzWith_japaneseBracket.continuous
      have : Continuous fun x : Space ↦ adjointAngularFrequency x := by
        simp only [adjointAngularFrequency_apply]
        exact continuous_const_smul _
      fun_prop
    have h₂ : Continuous fun z : ST ↦ carrierR (H z.1) (adjointAngularFrequency z.2) := by
      have e : (fun z : ST ↦ carrierR (H z.1) (adjointAngularFrequency z.2)) = fun z : ST ↦
          H z.1 * japaneseBracket (adjointAngularFrequency z.2) /
            √(1 + (H z.1 * japaneseBracket (adjointAngularFrequency z.2)) ^ 2) := by
        funext z
        rw [carrierR, carrierQ, mul_div_assoc]
      rw [e]
      exact h₁.div (Real.continuous_sqrt.comp (continuous_const.add (h₁.pow 2)))
        fun z ↦ (Real.sqrt_pos.mpr (by positivity)).ne'
    exact (h₂.const_mul _).measurable
  have hRb (z : ST) : |√2 * carrierR (H z.1) (adjointAngularFrequency z.2)| ≤ √2 := by
    have h₁ := (carrierR_compare (hH z.1).le (adjointAngularFrequency z.2)).2.trans (min_le_left _ _)
    have h₀ := fixedRows_carrierR_nonneg (hH z.1).le z.2
    rw [abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) h₀)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) h₁
  obtain ⟨hym, hy₁, hy₂⟩ := memLp_time_mul_scalarSpatialFourier hT.1.continuous hT.2
    (k := fun _ ↦ 1) continuous_const hRm hRb
  simp only [one_mul] at hym hy₁ hy₂
  have hyN : lpNorm y 2 MST ^ 2 ≤ 2 * N ^ 2 := by
    have e : y = √2 • fun z : ST ↦ carrierR (H z.1) (adjointAngularFrequency z.2) • Y z := by
      funext z
      simp only [y, Pi.smul_apply, smul_smul]
    rw [e, lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt zero_le_two]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ lpNorm_nonneg hN₂ 2) zero_le_two
  let a (t : ℝ) := assembleGradientNorm v t
  let b (t : ℝ) := lpNorm (fun x ↦ y (t, x)) 2 volume
  let f (t : ℝ) := lpNorm (fun x ↦ Fo (t, x)) 2 volume
  obtain ⟨ia, ea⟩ := memLp_slice_norm hZm hZ₂
  obtain ⟨ib, eb⟩ := memLp_slice_norm (f := y) hym hy₂
  obtain ⟨iff', ef⟩ := memLp_slice_norm hFom hFo₂
  -- the derivative of the current
  obtain ⟨iR, eR⟩ := integral_assemble_current hG hF hH hv hc hT.1 hT.2
  set R : ℝ → ℂ := fun t ↦ _ with hR
  let I (t : ℝ) : ℝ := (∫ x, assembleOp (assembleTotalSymbol δ c Ω P G) (H t) (θ t) (fun x ↦ U (t, x)) x *
      conj (Y (t, x))).im + 2 * Real.pi *
    (∫ x, assembleOp (assembleMetricSymbol g' G) (H t) (θ t) (fun x ↦ U (t, x)) x * conj (U (t, x))).re
  have hI : assembleBalance δ c Ω P g' G H θ U Y = ∫ t, I t := rfl
  have iI : Integrable I := by
    have j₁ := (integrable_assemble_pairing (hG.totalSymbol δ c Ω hP) hF hH hv hc hT.1 hT.2).1
    have j₂ := (integrable_assemble_pairing (hG.metricSymbol hg') hF hH hv hc hT.1 hT.2).2
    exact j₁.im.add (j₂.re.const_mul _)
  have iRi : Integrable fun t ↦ (R t).im := iR.im
  have eRi : ∫ t, (R t).im = 0 := by
    have h₁ : ∫ t, (R t).im = (∫ t, R t).im := integral_im iR
    rw [h₁, eR, Complex.zero_im]
  let E := C₀ * x₀ + C * (k * (1 + M))
  have hE : 0 ≤ E := by positivity
  have hpt (t : ℝ) : |(R t).im - I t| ≤ E * (2 * a t ^ 2 + b t ^ 2) + C * (s * a t ^ 2 + s⁻¹ * f t ^ 2) := by
    have ha : 0 ≤ a t := lpNorm_nonneg
    have hb : 0 ≤ b t := lpNorm_nonneg
    have hf : 0 ≤ f t := lpNorm_nonneg
    have hrhs : 0 ≤ E * (2 * a t ^ 2 + b t ^ 2) + C * (s * a t ^ 2 + s⁻¹ * f t ^ 2) := by positivity
    by_cases hmem : ∃ x ∈ tsupport v, x.1 = t
    · obtain ⟨x, hx, rfl⟩ := hmem
      have ht₀ := ht x hx
      have hHx := hHk ht₀
      have hS := assembleSlice_member (H := H) hv hc (hH x.1) (hHx.trans hk₁)
      obtain ⟨hk₂, hks⟩ := fixedRowsSliceDrift_bounds hA (m₂ x hx)
      obtain ⟨hYm, B, hYB⟩ := exists_fixedRows_slice_decay hT.1 hT.2
      have hdiv : ∃ m, FixedRowsLe (assembleDivergence (fixedRowsSlicePotential g x.1) (H x.1)
          fun y ↦ U (x.1, y)) m := by
        have hMt := isTest_divergence hg ⟨hv, hc⟩
        have hl := (memLp_scalarSpatialFourier_of_continuous hMt.1.continuous hMt.2).2.1 x.1
        have hne : ((H x.1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hH x.1).ne'
        have e : (fun ξ ↦ ((H x.1 : ℝ) : ℂ) * U (x.1, ξ)) = fun ξ ↦ scalarSpatialFourier v (x.1, ξ) := by
          funext ξ
          simp only [U, assembleDisplacement, Complex.ofReal_inv, mul_inv_cancel_left₀ hne]
        have e' : assembleDivergence (fixedRowsSlicePotential g x.1) (H x.1) (fun y ↦ U (x.1, y)) =
            fun ξ ↦ scalarSpatialFourier (scalarDivergenceOperator g v) (x.1, ξ) := by
          funext ξ
          rw [scalarSpatialFourier_divergence hg hgc hv hc, assembleDivergence, e]
        rw [e']
        exact ⟨_, hl, le_rfl⟩
      have key := h hS (θ x.1) (m₁ x hx) (m₂ x hx) (m₃ x hx) hk₂ hks (m₄ x hx) (m₅ x hx)
        (fun i j ↦ conj_potential g x.1 i j)
        (fun i j ↦ by
          funext z
          simp only [fixedRowsSlicePotential, hsym i j, eq_comm (a := i)])
        (Y := fun ξ ↦ Y (x.1, ξ)) (y := fun ξ ↦ y (x.1, ξ)) (F := fun ξ ↦ Fo (x.1, ξ)) (hYm x.1)
        (fun ξ ↦ assemble_velocity_weight (hH x.1) ξ _) ⟨hy₁ x.1, le_rfl⟩
        (exists_fixedRowsLe_bracket (hYm x.1) fun ξ ↦ (hYB x.1 ξ).1) ⟨hFo₁ x.1, le_rfl⟩ hdiv
        ((H x.1)⁻¹ * V₀ x.1)
      have e₁ (ξ : Space) := assemble_member_velocity (W₀ := W₀) (c := c) hD hDc hg hgc hv hc hHc hH hV x.1 ξ
      have e₂ (ξ : Space) := assemble_member_displacement (H := H) hD hDc hv hc δ x.1 ξ
      have hRe : R x.1 = (∫ ξ, assembleOp G (H x.1) (θ x.1) (fun ξ ↦ U (x.1, ξ)) ξ * conj
            (-assembleDivergence (fixedRowsSlicePotential g x.1) (H x.1) (fun ξ ↦ U (x.1, ξ)) ξ -
              weylFourierOp volume (fixedRowsSliceDrift D x.1) (fun ξ ↦ Y (x.1, ξ)) ξ -
              ((H x.1)⁻¹ * V₀ x.1 : ℝ) * U (x.1, ξ) + Fo (x.1, ξ) - 2 * c * Y (x.1, ξ))) +
          (∫ ξ, assembleOp (assembleTimeSymbol δ Ω G) (H x.1) (θ x.1) (fun ξ ↦ U (x.1, ξ)) ξ *
            conj (Y (x.1, ξ))) +
          ∫ ξ, assembleOp G (H x.1) (θ x.1) (fun ξ ↦ δ * U (x.1, ξ) + ((H x.1 : ℝ) : ℂ)⁻¹ * Y (x.1, ξ) -
            weylFourierOp volume (fixedRowsSliceDrift D x.1) (fun ξ ↦ U (x.1, ξ)) ξ) ξ *
              conj (Y (x.1, ξ)) := by
        refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (integral_congr_ae (.of_forall fun ξ ↦ ?_)) rfl) ?_
        · exact congrArg (fun z : ℂ ↦ assembleOp G (H x.1) (θ x.1) (fun ξ ↦ U (x.1, ξ)) ξ * conj z) (e₁ ξ)
        · exact congrArg (fun f : Space → ℂ ↦ ∫ ξ, assembleOp G (H x.1) (θ x.1) f ξ * conj (Y (x.1, ξ)))
            (funext e₂)
      rw [hRe]
      refine key.trans ?_
      have hle : C₀ * x₀ + C * (H x.1 * (1 + M)) ≤ E :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hHx (by positivity)) hC)
      have h₁ : a x.1 * (a x.1 + b x.1) ≤ 2 * a x.1 ^ 2 + b x.1 ^ 2 := by
        nlinarith only [sq_nonneg (a x.1 - b x.1), sq_nonneg (a x.1), sq_nonneg (b x.1)]
      have h₂ : a x.1 * f x.1 ≤ s * a x.1 ^ 2 + s⁻¹ * f x.1 ^ 2 := by
        have h₃ : 0 ≤ s⁻¹ * (s * a x.1 - f x.1 / 2) ^ 2 := by positivity
        have h₄ : s⁻¹ * (s * a x.1 - f x.1 / 2) ^ 2 = s * a x.1 ^ 2 - a x.1 * f x.1 + s⁻¹ * f x.1 ^ 2 / 4 := by
          field_simp
          ring
        have h₅ : 0 ≤ s⁻¹ * f x.1 ^ 2 := by positivity
        linarith only [h₃, h₄, h₅]
      exact add_le_add (mul_le_mul hle h₁ (by positivity) hE) (mul_le_mul_of_nonneg_left h₂ hC)
    · push Not at hmem
      have hU₀ (x : Space) : U (t, x) = 0 := by
        simp only [U, assembleDisplacement, assemble_fourier_slice_zero hmem x, mul_zero]
      have hY₀ (x : Space) : Y (t, x) = 0 := assemble_fourier_slice_zero (fun x hx ↦ hmem x (hTs hx)) x
      have hop (F : PS × Space → ℝ) (x : Space) : assembleOp F (H t) (θ t) (fun x ↦ U (t, x)) x = 0 := by
        rw [show (fun x ↦ U (t, x)) = fun _ ↦ 0 from funext hU₀]
        exact op_zero F _ _ x
      have hR₀ : R t = 0 := by
        have z₁ {f g : Space → ℂ} (h : ∀ x, f x = 0) : ∫ x, f x * conj (g x) = 0 :=
          integral_eq_zero_of_ae (.of_forall fun x ↦ by simp only [h, zero_mul, Pi.zero_apply])
        have z₂ {f g : Space → ℂ} (h : ∀ x, g x = 0) : ∫ x, f x * conj (g x) = 0 :=
          integral_eq_zero_of_ae (.of_forall fun x ↦ by simp only [h, map_zero, mul_zero, Pi.zero_apply])
        refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (z₁ (hop G)) (z₁ (hop _))) (z₂ hY₀)).trans ?_
        simp only [add_zero]
      have hI₀ : I t = 0 := by
        simp only [I, hop, zero_mul, integral_zero, Complex.zero_im, Complex.zero_re, mul_zero, add_zero]
      rw [hR₀, hI₀, Complex.zero_im, sub_zero, abs_zero]
      exact hrhs
  have i₁ : Integrable fun t ↦ E * (2 * a t ^ 2 + b t ^ 2) := ((ia.const_mul 2).add ib).const_mul E
  have i₂ : Integrable fun t ↦ C * (s * a t ^ 2 + s⁻¹ * f t ^ 2) :=
    ((ia.const_mul s).add (iff'.const_mul s⁻¹)).const_mul C
  have haN : ∫ t, a t ^ 2 ≤ N ^ 2 := by
    rw [show ∫ t, a t ^ 2 = _ from ea]
    exact pow_le_pow_left₀ lpNorm_nonneg (hZN.trans_le hN) 2
  have hbN : ∫ t, b t ^ 2 ≤ 2 * N ^ 2 := by
    rw [show ∫ t, b t ^ 2 = _ from eb]
    exact hyN
  have hfN : ∫ t, f t ^ 2 ≤ N' ^ 2 := by
    rw [show ∫ t, f t ^ 2 = _ from ef, hFoe]
    exact pow_le_pow_left₀ (scalarL2Norm_nonneg _) hN' 2
  have hbal : assembleBalance δ c Ω P g' G H θ U Y = -∫ t, ((R t).im - I t) := by
    rw [hI, integral_sub iRi iI, eRi, zero_sub, neg_neg]
  change |assembleBalance δ c Ω P g' G H θ U Y| ≤ 4 * E * N ^ 2 + C * (s * N ^ 2 + s⁻¹ * N' ^ 2)
  rw [hbal, abs_neg]
  calc _ ≤ ∫ t, (E * (2 * a t ^ 2 + b t ^ 2) + C * (s * a t ^ 2 + s⁻¹ * f t ^ 2)) :=
        (Real.norm_eq_abs _).symm.trans_le (norm_integral_le_of_norm_le (i₁.add i₂) (.of_forall hpt))
    _ = E * (2 * (∫ t, a t ^ 2) + ∫ t, b t ^ 2) + C * (s * (∫ t, a t ^ 2) + s⁻¹ * ∫ t, f t ^ 2) := by
        have j₁ : ∫ t, (2 * a t ^ 2 + b t ^ 2) = 2 * (∫ t, a t ^ 2) + ∫ t, b t ^ 2 :=
          (integral_add (ia.const_mul 2) ib).trans (congrArg (· + ∫ t, b t ^ 2) (integral_const_mul _ _))
        have j₂ : ∫ t, (s * a t ^ 2 + s⁻¹ * f t ^ 2) = s * (∫ t, a t ^ 2) + s⁻¹ * ∫ t, f t ^ 2 :=
          (integral_add (ia.const_mul s) (iff'.const_mul s⁻¹)).trans
            (congrArg₂ (· + ·) (integral_const_mul _ _) (integral_const_mul _ _))
        rw [integral_add i₁ i₂, integral_const_mul, integral_const_mul, j₁, j₂]
    _ ≤ E * (2 * N ^ 2 + 2 * N ^ 2) + C * (s * N ^ 2 + s⁻¹ * N' ^ 2) := by
        have hs' : 0 ≤ s⁻¹ := inv_nonneg.mpr hs.le
        exact add_le_add (mul_le_mul_of_nonneg_left (add_le_add
          (mul_le_mul_of_nonneg_left haN zero_le_two) hbN) hE) (mul_le_mul_of_nonneg_left (add_le_add
            (mul_le_mul_of_nonneg_left haN hs.le) (mul_le_mul_of_nonneg_left hfN hs')) hC)
    _ = _ := by ring

end NLW
