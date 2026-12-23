module

public import NLW.Angular.SphericalLayerEquation
public import NLW.Angular.InwardSphereExterior
public import NLW.Angular.LayerFrozenCoefficients
public import NLW.Angular.LayerActualMotionJets

import NLW.Angular.SlowSecond
import NLW.Angular.InwardMeanError
import NLW.Angular.OutgoingAdjust
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Round curvature and transport coefficients on the moving layer -/

public section

open Filter Set
open scoped BigOperators ContDiff Topology

namespace NLW

section Transport

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The exact round transport, with the fast derivative extracted and the
radial projection term included in both transport orders. -/
theorem layer_round_transport_decomposition (B u : E × F → ℝ) (x : E × F)
    (D₀ K₁ K₂ Kᵣ : E) (S₁ S₂ Sᵣ : F) {ε : ℝ} (J dB : ℝ) (hε : ε ≠ 0) :
    let Y₁ := (K₁, ε • S₁)
    let Y₂ := (K₂, ε • S₂)
    let Yᵣ := (Kᵣ, ε • Sᵣ)
    let q₁ := dB * fderiv ℝ B x Y₁ / (2 * ε ^ 2)
    let q₂ := dB * fderiv ℝ B x Y₂ / (2 * ε ^ 2)
    let qᵣ := (J ^ 2)⁻¹ * (dB * fderiv ℝ B x Yᵣ / (2 * ε ^ 2))
    dB * (fderiv ℝ u x (D₀, 0) / ε -
        inwardRoundPairing J B u x Y₁ Y₂ Yᵣ / (2 * ε ^ 2)) =
      fderiv ℝ u x (D₀, 0) / ε +
        ((dB - 1) / ε * fderiv ℝ u x (D₀, 0) -
          q₁ * fderiv ℝ u x (K₁, 0) - q₂ * fderiv ℝ u x (K₂, 0) +
          qᵣ * fderiv ℝ u x (Kᵣ, 0)) +
        ε * (-q₁ * fderiv ℝ u x (0, S₁) - q₂ * fderiv ℝ u x (0, S₂) +
          qᵣ * fderiv ℝ u x (0, Sᵣ)) := by
  intro Y₁ Y₂ Yᵣ q₁ q₂ qᵣ
  have h := layer_transport_decomposition B u x D₀ K₁ K₂ S₁ S₂ dB hε
  dsimp only at h
  have hs : fderiv ℝ u x Yᵣ = fderiv ℝ u x (Kᵣ, 0) + ε * fderiv ℝ u x (0, Sᵣ) := by
    rw [show Yᵣ = (Kᵣ, 0) + ε • ((0, Sᵣ) : E × F) by simp [Yᵣ],
      map_add, map_smul, smul_eq_mul]
  calc
    _ = dB * (fderiv ℝ u x (D₀, 0) / ε -
          planarDot (fderiv ℝ B x Y₁, fderiv ℝ B x Y₂)
            (fderiv ℝ u x Y₁, fderiv ℝ u x Y₂) / (2 * ε ^ 2)) +
          qᵣ * fderiv ℝ u x Yᵣ := by
      simp only [inwardRoundPairing, planarDot, qᵣ]
      ring
    _ = _ := by
      rw [show Y₁ = (K₁, ε • S₁) from rfl, show Y₂ = (K₂, ε • S₂) from rfl, h, hs]
      dsimp only [q₁, q₂, Y₁, Y₂]
      ring

/-- The exact round layer equation with the singular fast derivative separated
from the bounded-order transport. Both residuals are evaluated on the same
graph as the tilt, transport and curvature. -/
theorem inward_round_graph_layer_equation_split_transport
    {G Gin R Rin : ℝ × (E × F) → ℝ} {B : ℝ → E × F → ℝ}
    (hG : ContDiff ℝ 2 G) (hGin : ContDiff ℝ 2 Gin)
    (hR : ContDiff ℝ 1 R) (hRin : ContDiff ℝ 1 Rin)
    (hGR : ∀ p, R p = 2 * fderiv ℝ G p (1, 0))
    (hGinRin : ∀ p, Rin p = 2 * fderiv ℝ Gin p (1, 0))
    {ε r dB : ℝ} (J L : ℝ) (x : E × F) (D₀ K₁ K₂ Kᵣ : E) (S₁ S₂ Sᵣ : F)
    (hB : ContDiff ℝ 2 (B r))
    (hBr : HasDerivAt (fun t => B t x) (-(ε ^ 2) * dB) r)
    (hε : ε ≠ 0) (hdB : dB ≠ 0) (hU : R (B r x, x) ≠ 0) (hUin : Rin (B r x, x) ≠ 0) :
    let P := fun y => (B r y, y)
    let U := R ∘ P
    let Uin := Rin ∘ P
    let u := fun y => (Uin y - U y) / ε ^ 2
    let h := fun y => (G (P y) - Gin (P y)) / ε ^ 4
    let ur := deriv (fun t => (Rin (B t x, x) - R (B t x, x)) / ε ^ 2) r
    let Y₁ := (K₁, ε • S₁)
    let Y₂ := (K₂, ε • S₂)
    let Yᵣ := (Kᵣ, ε • Sᵣ)
    let Ein := inwardRoundTilt J ε (Uin x) (B r) x (D₀, 0) Y₁ Y₂ Yᵣ
    let A := -Ein / ε ^ 2 + u x / (Uin x * U x)
    let q₁ := dB * fderiv ℝ (B r) x Y₁ / (2 * ε ^ 2)
    let q₂ := dB * fderiv ℝ (B r) x Y₂ / (2 * ε ^ 2)
    let qᵣ := (J ^ 2)⁻¹ * (dB * fderiv ℝ (B r) x Yᵣ / (2 * ε ^ 2))
    let Tfast := (dB - 1) / ε * fderiv ℝ u x (D₀, 0) -
      q₁ * fderiv ℝ u x (K₁, 0) - q₂ * fderiv ℝ u x (K₂, 0) + qᵣ * fderiv ℝ u x (Kᵣ, 0)
    let Tslow := -q₁ * fderiv ℝ u x (0, S₁) - q₂ * fderiv ℝ u x (0, S₂) +
      qᵣ * fderiv ℝ u x (0, Sᵣ)
    let c := dB * (-inwardRoundLaplacian J ε (B r) x Y₁ Y₂ Yᵣ / (4 * ε ^ 2) +
      fderiv ℝ Rin (P x) (1, 0) / (Uin x * U x))
    let residual := fun (F' S : ℝ × (E × F) → ℝ) =>
      flatGraphResidual ε (B r x) (S (P x)) (fderiv ℝ S (P x) (1, 0)) L
        (fderiv ℝ S (P x) (0, (D₀, 0)))
        (inwardRoundLaplacian J ε F' (P x) (0, Y₁) (0, Y₂) (0, Yᵣ))
    A * ur + (fderiv ℝ u x (D₀, 0) / ε + Tfast + ε * Tslow) -
      dB / 2 * inwardRoundLaplacian J ε h x Y₁ Y₂ Yᵣ + c * u x =
      dB / ε ^ 2 * residual Gin Rin - dB / ε ^ 2 * residual G R := by
  simp only [Function.comp_apply]
  rw [← layer_round_transport_decomposition (B r) (fun y ↦
    (Rin (B r y, y) - R (B r y, y)) / ε ^ 2) x D₀ K₁ K₂ Kᵣ S₁ S₂ Sᵣ J dB hε]
  exact inward_round_graph_layer_equation hG hGin hR hRin hGR hGinRin J L x (D₀, 0)
    (K₁, ε • S₁) (K₂, ε • S₂) (Kᵣ, ε • Sᵣ) hB hBr hε hdB hU hUin

end Transport

section Radius

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The inverse-square round factor absorbs a fixed polynomial jet loss.
The factor is constant in all mixed layer derivatives. -/
theorem eventually_layer_round_factor_jet_le {ℓ C : ℝ} (hℓ : 0 < ℓ) (hC : 0 ≤ C)
    (loss q : ℕ) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ α : ℝ, 0 < α →
      |1 / α - ε ^ 2 * ℓ * Real.exp (1 / ε)| ≤ 1 / 2 →
      ∀ (f : E → ℝ) (p : E) (n : ℕ), ContDiff ℝ ∞ f →
      LayerMovingJetLE n p f (C * (ε ^ loss)⁻¹) →
      LayerMovingJetLE n p (fun x ↦ (nullSphereRadius (α * (ε ^ 2 * ℓ)) ^ 2)⁻¹ * f x)
        (4 * C * ε ^ q) := by
  filter_upwards [eventually_inv_round_inward_radius_le_pow_after_loss hℓ loss q]
    with ε hε
  intro α hα ha f p n hf hj j hji
  let J := nullSphereRadius (α * (ε ^ 2 * ℓ))
  change ‖iteratedFDeriv ℝ j ((J ^ 2)⁻¹ • f) p‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply (hf.of_le (by simp)).contDiffAt, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (J ^ 2)⁻¹ * (C * (ε ^ loss)⁻¹) :=
      mul_le_mul_of_nonneg_left (hj j hji) (by positivity)
    _ = (4 * C) * ((ε ^ loss)⁻¹ * (1 / (4 * J ^ 2))) := by
      rw [one_div, mul_inv_rev]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hε α hα ha) (by positivity)

/-- Both round coefficient weights are bounded uniformly on the physical
family. The curvature weight absorbs two polynomial direction losses and
the transport weight absorbs one. -/
theorem eventually_layer_round_coefficient_weights_le_one {ℓ : ℝ} (hℓ : 0 < ℓ)
    (loss : ℕ) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ α : ℝ, 0 < α →
      |1 / α - ε ^ 2 * ℓ * Real.exp (1 / ε)| ≤ 1 / 2 →
      let J := nullSphereRadius (α * (ε ^ 2 * ℓ))
      (J ^ 2)⁻¹ / (4 * ε) * ((ε ^ loss)⁻¹) ^ 2 ≤ 1 ∧
      |(J ^ 2)⁻¹ / 2| * (ε ^ loss)⁻¹ ≤ 1 := by
  filter_upwards [eventually_inv_round_inward_radius_le_pow_after_loss hℓ (loss + loss + 1) 0,
    eventually_inv_round_inward_radius_le_pow_after_loss hℓ loss 1,
    nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with ε hcurv htransport he
  intro α hα ha J
  have hc := hcurv α hα ha
  simp only [pow_zero] at hc
  constructor
  · convert hc using 1
    change (J ^ 2)⁻¹ / (4 * ε) * ((ε ^ loss)⁻¹) ^ 2 =
      (ε ^ (loss + loss + 1))⁻¹ * (1 / (4 * J ^ 2))
    rw [pow_succ, pow_add]
    simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
    ring
  · have ht := htransport α hα ha
    simp only [pow_one] at ht
    rw [abs_of_nonneg (by positivity)]
    calc
      _ = 2 * ((ε ^ loss)⁻¹ * (1 / (4 * J ^ 2))) := by
        simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
        ring
      _ ≤ 2 * ε := mul_le_mul_of_nonneg_left ht (by norm_num)
      _ ≤ 1 := by linarith only [show ε < (1 / 2 : ℝ) from he]

end Radius

section Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem layer_dir_add {f g : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (hg : ContDiff ℝ ∞ g) (v : E) :
    inwardTraceDirectional v (fun x ↦ f x + g x) =
      fun x ↦ inwardTraceDirectional v f x + inwardTraceDirectional v g x := by
  funext x
  exact congrArg (fun L : E →L[ℝ] ℝ ↦ L v)
    (fderiv_fun_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x))

private theorem layer_dir_scale {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (c : ℝ) (v : E) :
    inwardTraceDirectional v (fun x ↦ c * f x) =
      fun x ↦ c * inwardTraceDirectional v f x := by
  funext x
  exact congrArg (fun L : E →L[ℝ] ℝ ↦ L v)
    (((hf.differentiable (by simp) x).hasFDerivAt.const_smul c).fderiv)

private theorem layer_dir_shift (f : E → ℝ) (a b : E) (ε : ℝ) :
    inwardTraceDirectional (a + ε • b) f =
      fun x ↦ inwardTraceDirectional a f x + ε * inwardTraceDirectional b f x := by
  funext x
  unfold inwardTraceDirectional
  rw [map_add, map_smul, smul_eq_mul]

private theorem layer_second_shift {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (x a b : E) (ε : ℝ) :
    graphSecond f x (a + ε • b) = graphSecond f x a +
      ε * (inwardTraceDirectional b (inwardTraceDirectional a f) x +
        inwardTraceDirectional a (inwardTraceDirectional b f) x +
        ε * graphSecond f x b) := by
  change inwardTraceDirectional (a + ε • b) (inwardTraceDirectional (a + ε • b) f) x = _
  rw [layer_dir_shift f, layer_dir_add (contDiff_inwardTraceDirectional hf a)
    (contDiff_const.mul (contDiff_inwardTraceDirectional hf b)),
    layer_dir_scale (contDiff_inwardTraceDirectional hf b),
    layer_dir_shift, layer_dir_shift]
  change _ = inwardTraceDirectional a (inwardTraceDirectional a f) x + ε *
    (inwardTraceDirectional b (inwardTraceDirectional a f) x +
      inwardTraceDirectional a (inwardTraceDirectional b f) x +
      ε * inwardTraceDirectional b (inwardTraceDirectional b f) x)
  ring

/-- The curvature coefficient of the corrected height after its leading
fast Hessian has been removed. Here `Q₀` is the outgoing primitive on the
matching section and `W` is the normalized increment including both height
corrections. The radial Hessian and the round drift are both retained. -/
theorem layer_round_curvature_sub_leading_eq {ε : ℝ} (hε : ε ≠ 0) (J c₀ : ℝ)
    (r : E →L[ℝ] ℝ) {Q₀ W : E → ℝ} (hQ₀ : ContDiff ℝ ∞ Q₀) (hW : ContDiff ℝ ∞ W)
    (x a₁ a₂ b₁ b₂ Yᵣ : E) (hr : r Yᵣ = 0) :
    let B := fun x ↦ (1 + ε ^ 2 * (c₀ - r x)) + ε ^ 2 * (Q₀ x + ε * W x)
    let Y₁ := a₁ + ε • b₁
    let Y₂ := a₂ + ε • b₂
    let Z := -(graphSecond Q₀ x a₁ + graphSecond Q₀ x a₂) / 4
    let M := fun a b ↦ inwardTraceDirectional b (inwardTraceDirectional a Q₀) x +
      inwardTraceDirectional a (inwardTraceDirectional b Q₀) x + ε * graphSecond Q₀ x b
    (-inwardRoundLaplacian J ε B x Y₁ Y₂ Yᵣ / (4 * ε ^ 2) - Z) / ε =
      -(M a₁ b₁ + M a₂ b₂ + graphSecond W x Y₁ + graphSecond W x Y₂) / 4 +
        (J ^ 2)⁻¹ / (4 * ε) *
          (graphSecond Q₀ x Yᵣ + ε * graphSecond W x Yᵣ +
            2 * ε * (fderiv ℝ Q₀ x Yᵣ + ε * fderiv ℝ W x Yᵣ)) := by
  intro B Y₁ Y₂ Z M
  let A := fun x ↦ 1 + ε ^ 2 * (c₀ - r x)
  let T := fun x ↦ Q₀ x + ε * W x
  have hA : ContDiff ℝ ∞ A := contDiff_const.add (contDiff_const.mul (contDiff_const.sub r.contDiff))
  have hT : ContDiff ℝ ∞ T := hQ₀.add (contDiff_const.mul hW)
  have hfirstA (v : E) : inwardTraceDirectional v A = fun _ ↦ -(ε ^ 2) * r v := by
    funext z
    have hd := ((r.hasFDerivAt (x := z)).const_sub c₀).const_smul (ε ^ 2)
    have hd' := hd.const_add 1
    exact (congrArg (fun L : E →L[ℝ] ℝ ↦ L v) hd'.fderiv).trans (by
      change ε ^ 2 * (-r v) = _
      ring)
  have hfirstT (v : E) :
      inwardTraceDirectional v T = fun z ↦ inwardTraceDirectional v Q₀ z +
        ε * inwardTraceDirectional v W z := by
    rw [show T = _ from rfl, layer_dir_add hQ₀ (contDiff_const.mul hW), layer_dir_scale hW]
  have hfirst (v : E) : inwardTraceDirectional v B = fun z ↦
      -(ε ^ 2) * r v + ε ^ 2 * (inwardTraceDirectional v Q₀ z +
        ε * inwardTraceDirectional v W z) := by
    change inwardTraceDirectional v (fun z ↦ A z + ε ^ 2 * T z) = _
    rw [layer_dir_add hA (contDiff_const.mul hT), layer_dir_scale hT, hfirstA, hfirstT]
  have hsecond (v : E) : graphSecond B x v =
      ε ^ 2 * (graphSecond Q₀ x v + ε * graphSecond W x v) := by
    change inwardTraceDirectional v (inwardTraceDirectional v B) x = _
    rw [hfirst, layer_dir_add contDiff_const
      (contDiff_const.mul ((contDiff_inwardTraceDirectional hQ₀ v).add
        (contDiff_const.mul (contDiff_inwardTraceDirectional hW v)))),
      layer_dir_scale ((contDiff_inwardTraceDirectional hQ₀ v).add
        (contDiff_const.mul (contDiff_inwardTraceDirectional hW v))),
      layer_dir_add (contDiff_inwardTraceDirectional hQ₀ v)
        (contDiff_const.mul (contDiff_inwardTraceDirectional hW v)),
      layer_dir_scale (contDiff_inwardTraceDirectional hW v)]
    simp only [inwardTraceDirectional, fderiv_const_apply, zero_apply, zero_add, graphSecond]
    rfl
  have hrad := congrFun (hfirst Yᵣ) x
  simp only [hr, mul_zero, zero_add, inwardTraceDirectional] at hrad
  simp only [inwardRoundLaplacian, hsecond, hrad, Y₁, Y₂, Z, M]
  rw [layer_second_shift hQ₀, layer_second_shift hQ₀]
  field_simp [hε]
  ring

private theorem layer_apply_jet_le {A V : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : E → A →L[ℝ] V} {g : E → A} {n : ℕ} {p : E} {C D : ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hfj : ∀ j ≤ n, ‖iteratedFDeriv ℝ j f p‖ ≤ C)
    (hgj : ∀ j ≤ n, ‖iteratedFDeriv ℝ j g p‖ ≤ D) :
    ∀ j ≤ n, ‖iteratedFDeriv ℝ j (fun z ↦ f z (g z)) p‖ ≤ 2 ^ n * (C * D) := by
  intro j hj
  refine (norm_iteratedFDeriv_clm_apply hf hg p (by simp)).trans ?_
  have hs : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) = 2 ^ j := by
    exact_mod_cast Nat.sum_range_choose j
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (C * D) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hfj i ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hj))
          (hgj (j - i) ((Nat.sub_le _ _).trans hj)) (norm_nonneg _) hC) (by positivity)
    _ = 2 ^ j * (C * D) := by rw [← Finset.sum_mul, hs]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (mul_nonneg hC hD)

private theorem layer_fderiv_fderiv_apply {f : E → ℝ} (hf : ContDiff ℝ ∞ f)
    (x a b : E) :
    fderiv ℝ (fderiv ℝ f) x b a =
      inwardTraceDirectional b (inwardTraceDirectional a f) x := by
  unfold inwardTraceDirectional
  rw [fderiv_clm_apply ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x)
    (differentiableAt_const a), fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add]
  rfl

private theorem layer_moving_hessian_eq {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (v : E → E) :
    (fun z ↦ fderiv ℝ (fderiv ℝ f) z (v z) (v z)) = fun z ↦ graphSecond f z (v z) := by
  funext z
  exact layer_fderiv_fderiv_apply hf z (v z) (v z)

/-- The derivatives of a directional slope with a moving direction are
controlled by the jets of the height and of the direction. -/
theorem layer_moving_direction_slope_jet_le {f : E → ℝ} {v : E → E} {n : ℕ}
    {p : E} {C D : ℝ} (hf : ContDiff ℝ ∞ f) (hv : ContDiff ℝ ∞ v)
    (hC : LayerMovingJetLE (n + 1) p f C) (hD : ∀ j ≤ n, ‖iteratedFDeriv ℝ j v p‖ ≤ D) :
    LayerMovingJetLE n p (fun z ↦ fderiv ℝ f z (v z)) (2 ^ n * (C * D)) := by
  apply layer_apply_jet_le (hf.fderiv_right (m := ∞) (by simp)) hv
    ((norm_nonneg _).trans (hC 0 (Nat.zero_le _)))
    ((norm_nonneg _).trans (hD 0 (Nat.zero_le _))) _ hD
  intro j hj
  rw [norm_iteratedFDeriv_fderiv]
  exact hC (j + 1) (Nat.succ_le_succ hj)

/-- The moving direction is evaluated after forming the Hessian. The mixed
jet estimate therefore counts two factors of the direction's jet bound. -/
theorem layer_moving_direction_hessian_jet_le {f : E → ℝ} {v : E → E} {n : ℕ}
    {p : E} {C D : ℝ} (hf : ContDiff ℝ ∞ f) (hv : ContDiff ℝ ∞ v)
    (hC : LayerMovingJetLE (n + 2) p f C) (hD : ∀ j ≤ n, ‖iteratedFDeriv ℝ j v p‖ ≤ D) :
    LayerMovingJetLE n p (fun z ↦ graphSecond f z (v z))
      (2 ^ n * ((2 ^ n * (C * D)) * D)) := by
  have hf' := hf.fderiv_right (m := ∞) (by simp)
  have hf'' := hf'.fderiv_right (m := ∞) (by simp)
  have hC₀ := (norm_nonneg _).trans (hC 0 (Nat.zero_le _))
  have hD₀ := (norm_nonneg _).trans (hD 0 (Nat.zero_le _))
  have h₁ := layer_apply_jet_le hf'' hv hC₀ hD₀ (n := n) (p := p)
    (fun j hj ↦ by
      rw [norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
      exact hC _ (Nat.succ_le_succ (Nat.succ_le_succ hj))) hD
  have h₂ := layer_apply_jet_le (hf''.clm_apply hv) hv (by positivity) hD₀ h₁ hD
  intro j hj
  rw [← layer_moving_hessian_eq hf v]
  exact h₂ j hj

private theorem layer_jet_add_bound {f g : E → ℝ} {n : ℕ} {p : E} {C D : ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfj : LayerMovingJetLE n p f C) (hgj : LayerMovingJetLE n p g D) :
    LayerMovingJetLE n p (fun z ↦ f z + g z) (C + D) := by
  intro j hj
  change ‖iteratedFDeriv ℝ j (f + g) p‖ ≤ _
  rw [iteratedFDeriv_add_apply (hf.of_le (by simp)).contDiffAt (hg.of_le (by simp)).contDiffAt]
  exact (norm_add_le _ _).trans (add_le_add (hfj j hj) (hgj j hj))

private theorem layer_jet_scale_bound {f : E → ℝ} {n : ℕ} {p : E} {C : ℝ}
    (hf : ContDiff ℝ ∞ f) (hj : LayerMovingJetLE n p f C) (c : ℝ) :
    LayerMovingJetLE n p (fun z ↦ c * f z) (|c| * C) := by
  intro j hk
  change ‖iteratedFDeriv ℝ j (c • f) p‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply (hf.of_le (by simp)).contDiffAt, norm_smul,
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hj j hk) (abs_nonneg _)

private theorem layer_dir_jet_le {f : E → ℝ} {n : ℕ} {p v : E} {C : ℝ}
    (hf : ContDiff ℝ ∞ f) (hfj : LayerMovingJetLE (n + 1) p f C) :
    LayerMovingJetLE n p (inwardTraceDirectional v f) (C * ‖v‖) := by
  intro j hj
  have hd := (hf.contDiffAt (x := p)).fderiv_right (m := ∞) (by simp)
  have h := norm_iteratedFDeriv_clm_apply_const (c := v) hd (n := j) (by simp)
  rw [norm_iteratedFDeriv_fderiv, mul_comm] at h
  exact h.trans (mul_le_mul_of_nonneg_right (hfj _ (Nat.succ_le_succ hj)) (norm_nonneg _))

private theorem layer_mixed_hessian_jet_le {f : E → ℝ} {n : ℕ} {p v w : E} {C : ℝ}
    (hf : ContDiff ℝ ∞ f) (hfj : LayerMovingJetLE (n + 2) p f C) :
    LayerMovingJetLE n p (inwardTraceDirectional w (inwardTraceDirectional v f))
      (C * ‖v‖ * ‖w‖) :=
  layer_dir_jet_le (contDiff_inwardTraceDirectional hf v) (layer_dir_jet_le hf hfj)

private theorem layer_jet_mul_bound {f g : E → ℝ} {n : ℕ} {p : E} {C D : ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfj : LayerMovingJetLE n p f C) (hgj : LayerMovingJetLE n p g D) :
    LayerMovingJetLE n p (fun z ↦ f z * g z) (2 ^ n * (C * D)) := by
  intro j hj
  have hC := (norm_nonneg _).trans (hfj 0 (Nat.zero_le _))
  have hD := (norm_nonneg _).trans (hgj 0 (Nat.zero_le _))
  have hs : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) = 2 ^ j := by
    exact_mod_cast Nat.sum_range_choose j
  refine (norm_iteratedFDeriv_mul_le hf hg p (by simp)).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (C * D) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hfj i ((Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hj))
          (hgj (j - i) ((Nat.sub_le _ _).trans hj)) (norm_nonneg _) hC) (by positivity)
    _ = 2 ^ j * (C * D) := by rw [← Finset.sum_mul, hs]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) (mul_nonneg hC hD)

/-- A mixed-jet budget for the normalized round curvature. The first term
is the planar budget and the second records exactly the inverse radius
factor needed to absorb the moving radial Hessian and drift. -/
theorem layer_round_curvature_sub_leading_jet_le {ε : ℝ}
    (hε : 0 < ε) (J c₀ : ℝ) (r : E →L[ℝ] ℝ)
    {Q₀ W : E → ℝ} (hQ₀ : ContDiff ℝ ∞ Q₀) (hW : ContDiff ℝ ∞ W)
    (a₁ a₂ b₁ b₂ : E) {v : E → E} (hv : ContDiff ℝ ∞ v) (hr : ∀ z, r (v z) = 0)
    {p : E} {n : ℕ} {C D V : ℝ}
    (hq : LayerMovingJetLE (n + 2) p Q₀ C) (hw : LayerMovingJetLE (n + 2) p W D)
    (hvj : ∀ j ≤ n, ‖iteratedFDeriv ℝ j v p‖ ≤ V) :
    let B := fun x ↦ (1 + ε ^ 2 * (c₀ - r x)) + ε ^ 2 * (Q₀ x + ε * W x)
    let Y₁ := a₁ + ε • b₁
    let Y₂ := a₂ + ε • b₂
    let Z := fun x ↦ -(graphSecond Q₀ x a₁ + graphSecond Q₀ x a₂) / 4
    let budget := fun (a b : E) ↦ C * ‖a‖ * ‖b‖ + C * ‖b‖ * ‖a‖ + ε * (C * ‖b‖ * ‖b‖)
    LayerMovingJetLE n p
      (fun x ↦ (-inwardRoundLaplacian J ε B x Y₁ Y₂ (v x) / (4 * ε ^ 2) - Z x) / ε)
      ((budget a₁ b₁ + budget a₂ b₂ + D * ‖Y₁‖ * ‖Y₁‖ + D * ‖Y₂‖ * ‖Y₂‖) / 4 +
        ((J ^ 2)⁻¹ / (4 * ε)) *
          (2 ^ n * ((2 ^ n * ((C + ε * D) * V)) * V) +
            (2 * ε) * (2 ^ n * ((C + ε * D) * V)))) := by
  intro B Y₁ Y₂ Z budget
  let M := fun a b x ↦ inwardTraceDirectional b (inwardTraceDirectional a Q₀) x +
    inwardTraceDirectional a (inwardTraceDirectional b Q₀) x + ε * graphSecond Q₀ x b
  let S := fun x ↦ M a₁ b₁ x + M a₂ b₂ x + graphSecond W x Y₁ + graphSecond W x Y₂
  let T := fun x ↦ Q₀ x + ε * W x
  let A := fun x ↦ graphSecond T x (v x)
  let Dv := fun x ↦ fderiv ℝ T x (v x)
  have hM (a b : E) : ContDiff ℝ ∞ (M a b) :=
    ((contDiff_inwardTraceDirectional (contDiff_inwardTraceDirectional hQ₀ a) b).add
      (contDiff_inwardTraceDirectional (contDiff_inwardTraceDirectional hQ₀ b) a)).add
      (contDiff_const.mul (contDiff_inwardTraceDirectional (contDiff_inwardTraceDirectional hQ₀ b) b))
  have hMj (a b : E) : LayerMovingJetLE n p (M a b) (budget a b) := by
    have h := layer_jet_scale_bound
      (contDiff_inwardTraceDirectional (contDiff_inwardTraceDirectional hQ₀ b) b)
      (layer_mixed_hessian_jet_le (v := b) (w := b) hQ₀ hq) ε
    rw [abs_of_pos hε] at h
    exact layer_jet_add_bound
      ((contDiff_inwardTraceDirectional (contDiff_inwardTraceDirectional hQ₀ a) b).add
        (contDiff_inwardTraceDirectional (contDiff_inwardTraceDirectional hQ₀ b) a))
      (contDiff_const.mul (contDiff_inwardTraceDirectional (contDiff_inwardTraceDirectional hQ₀ b) b))
      (layer_jet_add_bound
        (contDiff_inwardTraceDirectional (contDiff_inwardTraceDirectional hQ₀ a) b)
        (contDiff_inwardTraceDirectional (contDiff_inwardTraceDirectional hQ₀ b) a)
        (layer_mixed_hessian_jet_le hQ₀ hq) (layer_mixed_hessian_jet_le hQ₀ hq)) h
  have hWW (d : E) : ContDiff ℝ ∞ (fun x ↦ graphSecond W x d) :=
    contDiff_inwardTraceDirectional (contDiff_inwardTraceDirectional hW d) d
  have hS : ContDiff ℝ ∞ S := (((hM _ _).add (hM _ _)).add (hWW _)).add (hWW _)
  have hSj : LayerMovingJetLE n p S
      (budget a₁ b₁ + budget a₂ b₂ + D * ‖Y₁‖ * ‖Y₁‖ + D * ‖Y₂‖ * ‖Y₂‖) :=
    layer_jet_add_bound (((hM _ _).add (hM _ _)).add (hWW _)) (hWW _)
      (layer_jet_add_bound ((hM _ _).add (hM _ _)) (hWW _)
        (layer_jet_add_bound (hM _ _) (hM _ _) (hMj _ _) (hMj _ _))
        (layer_mixed_hessian_jet_le hW hw)) (layer_mixed_hessian_jet_le hW hw)
  have hT : ContDiff ℝ ∞ T := hQ₀.add (contDiff_const.mul hW)
  have hTj : LayerMovingJetLE (n + 2) p T (C + ε * D) := by
    have h := layer_jet_scale_bound hW hw ε
    rw [abs_of_pos hε] at h
    exact layer_jet_add_bound hQ₀ (contDiff_const.mul hW) hq h
  have hT' := hT.fderiv_right (m := ∞) (by simp)
  have hA : ContDiff ℝ ∞ A := by
    change ContDiff ℝ ∞ (fun z ↦ graphSecond T z (v z))
    rw [← layer_moving_hessian_eq hT v]
    exact (((hT'.fderiv_right (m := ∞) (by simp)).clm_apply hv).clm_apply hv)
  have hDv : ContDiff ℝ ∞ Dv := hT'.clm_apply hv
  have hAj := layer_moving_direction_hessian_jet_le hT hv hTj hvj
  have hDvj := layer_moving_direction_slope_jet_le hT hv
    (fun j hj ↦ hTj j (hj.trans (Nat.le_succ _))) hvj
  have hRj := layer_jet_add_bound hA (contDiff_const.mul hDv) hAj
    (layer_jet_scale_bound hDv hDvj (2 * ε))
  have hR : ContDiff ℝ ∞ (fun z ↦ A z + (2 * ε) * Dv z) := hA.add (contDiff_const.mul hDv)
  have hsplit : (fun z ↦ (-inwardRoundLaplacian J ε B z Y₁ Y₂ (v z) /
      (4 * ε ^ 2) - Z z) / ε) =
      fun z ↦ (-1 / 4) * S z + ((J ^ 2)⁻¹ / (4 * ε)) * (A z + (2 * ε) * Dv z) := by
    funext z
    rw [layer_round_curvature_sub_leading_eq hε.ne' J c₀ r hQ₀ hW z a₁ a₂ b₁ b₂ (v z) (hr z)]
    have hTs (w : E) : inwardTraceDirectional w T = fun x ↦
        inwardTraceDirectional w Q₀ x + ε * inwardTraceDirectional w W x := by
      change inwardTraceDirectional w (fun x ↦ Q₀ x + ε * W x) = _
      rw [layer_dir_add hQ₀ (contDiff_const.mul hW), layer_dir_scale hW]
    have hTss (w : E) : graphSecond T z w = graphSecond Q₀ z w + ε * graphSecond W z w := by
      change inwardTraceDirectional w (inwardTraceDirectional w T) z = _
      rw [hTs, layer_dir_add (contDiff_inwardTraceDirectional hQ₀ w)
        (contDiff_const.mul (contDiff_inwardTraceDirectional hW w)),
        layer_dir_scale (contDiff_inwardTraceDirectional hW w)]
      rfl
    simp only [A, Dv, S, M, hTss, show fderiv ℝ T z (v z) = _ from congrFun (hTs (v z)) z,
      Y₁, Y₂, inwardTraceDirectional]
    ring
  rw [hsplit]
  have h := layer_jet_add_bound (contDiff_const.mul hS) (contDiff_const.mul hR)
    (layer_jet_scale_bound hS hSj (-1 / 4)) (layer_jet_scale_bound hR hRj ((J ^ 2)⁻¹ / (4 * ε)))
  rw [abs_of_nonneg (show 0 ≤ (2 : ℝ) * ε by positivity),
    abs_of_nonneg (show 0 ≤ (J ^ 2)⁻¹ / (4 * ε) by positivity),
    show |(-1 / 4 : ℝ)| = 1 / 4 by norm_num, one_div_mul_eq_div] at h
  exact h

/-- The curvature budget remains uniform when jets of the moving chart
direction cost a fixed inverse power of epsilon. Both Hessian slots are
included in the radius loss. -/
theorem layer_round_curvature_sub_leading_jet_le_of_radius_budget {ε : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (J c₀ : ℝ) (loss : ℕ)
    (hJ : (J ^ 2)⁻¹ / (4 * ε) * ((ε ^ loss)⁻¹) ^ 2 ≤ 1)
    (r : E →L[ℝ] ℝ) {Q₀ W : E → ℝ} (hQ₀ : ContDiff ℝ ∞ Q₀) (hW : ContDiff ℝ ∞ W)
    (a₁ a₂ b₁ b₂ : E) {v : E → E} (hv : ContDiff ℝ ∞ v) (hr : ∀ z, r (v z) = 0)
    {p : E} {n : ℕ} {C D V : ℝ}
    (hq : LayerMovingJetLE (n + 2) p Q₀ C) (hw : LayerMovingJetLE (n + 2) p W D)
    (hV : 0 ≤ V) (hvj : ∀ j ≤ n, ‖iteratedFDeriv ℝ j v p‖ ≤ V * (ε ^ loss)⁻¹) :
    let B := fun x ↦ (1 + ε ^ 2 * (c₀ - r x)) + ε ^ 2 * (Q₀ x + ε * W x)
    let Y₁ := a₁ + ε • b₁
    let Y₂ := a₂ + ε • b₂
    let Z := fun x ↦ -(graphSecond Q₀ x a₁ + graphSecond Q₀ x a₂) / 4
    let budget := fun (a b : E) ↦ C * ‖a‖ * ‖b‖ + C * ‖b‖ * ‖a‖ + ε * (C * ‖b‖ * ‖b‖)
    LayerMovingJetLE n p
      (fun x ↦ (-inwardRoundLaplacian J ε B x Y₁ Y₂ (v x) / (4 * ε ^ 2) - Z x) / ε)
      ((budget a₁ b₁ + budget a₂ b₂ + D * ‖Y₁‖ * ‖Y₁‖ + D * ‖Y₂‖ * ‖Y₂‖) / 4 +
        (2 ^ n * ((2 ^ n * ((C + ε * D) * V)) * V) +
            (2 * ε) * (2 ^ n * ((C + ε * D) * V)))) := by
  intro B Y₁ Y₂ Z budget
  let w := (ε ^ loss)⁻¹
  have hw₁ : 1 ≤ w := (one_le_inv₀ (pow_pos hε _)).mpr (pow_le_one₀ hε.le hε₁)
  have hw₀ : 0 ≤ w := zero_le_one.trans hw₁
  have hC := (norm_nonneg _).trans (hq 0 (Nat.zero_le _))
  have hD := (norm_nonneg _).trans (hw 0 (Nat.zero_le _))
  let H := 2 ^ n * ((2 ^ n * ((C + ε * D) * V)) * V)
  let F := (2 * ε) * (2 ^ n * ((C + ε * D) * V))
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  intro j hj
  refine (layer_round_curvature_sub_leading_jet_le hε J c₀ r hQ₀ hW a₁ a₂ b₁ b₂
    hv hr hq hw hvj j hj).trans (add_le_add le_rfl ?_)
  change _ ≤ H + F
  calc
    _ = (J ^ 2)⁻¹ / (4 * ε) * (H * w ^ 2 + F * w) := by dsimp [H, F, w]; ring
    _ ≤ (J ^ 2)⁻¹ / (4 * ε) * ((H + F) * w ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [add_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (by rw [sq]; exact le_mul_of_one_le_right hw₀ hw₁) hF)
    _ = (H + F) * ((J ^ 2)⁻¹ / (4 * ε) * w ^ 2) := by ring
    _ ≤ H + F := mul_le_of_le_one_right (add_nonneg hH hF) hJ

/-- On the exactly rounded spheres the normalized curvature budget has
constants independent of the physical radius and of epsilon. The source
budgets may still depend on the logarithmic radial weight. -/
theorem eventually_layer_round_curvature_sub_leading_jet_le {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ α : ℝ, 0 < α →
      |1 / α - ε ^ 2 * ℓ * Real.exp (1 / ε)| ≤ 1 / 2 →
      ∀ (c₀ : ℝ) (r : E →L[ℝ] ℝ) (Q₀ W : E → ℝ),
      ContDiff ℝ ∞ Q₀ → ContDiff ℝ ∞ W →
      ∀ (a₁ a₂ b₁ b₂ : E) (v : E → E), ContDiff ℝ ∞ v → (∀ z, r (v z) = 0) →
      ∀ (p : E) (n : ℕ) (C D V : ℝ), LayerMovingJetLE (n + 2) p Q₀ C →
      LayerMovingJetLE (n + 2) p W D →
      (∀ j ≤ n, ‖iteratedFDeriv ℝ j v p‖ ≤ V) →
      let B := fun x ↦ (1 + ε ^ 2 * (c₀ - r x)) + ε ^ 2 * (Q₀ x + ε * W x)
      let Y₁ := a₁ + ε • b₁
      let Y₂ := a₂ + ε • b₂
      let Z := fun x ↦ -(graphSecond Q₀ x a₁ + graphSecond Q₀ x a₂) / 4
      let J := nullSphereRadius (α * (ε ^ 2 * ℓ))
      let budget := fun (a b : E) ↦ C * (‖a‖ + ‖b‖) ^ 2 + D * (‖a‖ + ‖b‖) ^ 2
      LayerMovingJetLE n p
        (fun x ↦ (-inwardRoundLaplacian J ε B x Y₁ Y₂ (v x) / (4 * ε ^ 2) - Z x) / ε)
        ((budget a₁ b₁ + budget a₂ b₂) / 4 +
          (2 ^ n * ((2 ^ n * ((C + D) * V)) * V) + 2 * (2 ^ n * ((C + D) * V)))) := by
  filter_upwards [eventually_inv_round_inward_radius_le_pow_after_loss hℓ 1 0,
    self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
    with ε hround hε hε₁
  intro α hα ha c₀ r Q₀ W hQ₀ hW a₁ a₂ b₁ b₂ v hv hr p n C D V hq hw hvj B Y₁ Y₂ Z J budget
  have he : 0 < ε := hε
  have he₁ : ε ≤ 1 := (show ε < 1 from hε₁).le
  have hC := (norm_nonneg _).trans (hq 0 (Nat.zero_le _))
  have hD := (norm_nonneg _).trans (hw 0 (Nat.zero_le _))
  have hV := (norm_nonneg _).trans (hvj 0 (Nat.zero_le _))
  have hJ : (J ^ 2)⁻¹ / (4 * ε) ≤ 1 := by
    have hs := hround α hα ha
    simp only [pow_one, pow_zero] at hs
    convert hs using 1
    change (J ^ 2)⁻¹ / (4 * ε) = ε⁻¹ * (1 / (4 * J ^ 2))
    simp only [div_eq_mul_inv, mul_inv_rev, one_mul]
    ring
  have hsmall (a b : E) : ‖a + ε • b‖ ≤ ‖a‖ + ‖b‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos he]
    exact add_le_add_right (mul_le_of_le_one_left (norm_nonneg b) he₁) ‖a‖
  have hB (a b : E) :
      C * ‖a‖ * ‖b‖ + C * ‖b‖ * ‖a‖ + ε * (C * ‖b‖ * ‖b‖) +
        D * ‖a + ε • b‖ * ‖a + ε • b‖ ≤ budget a b := by
    have h₁ := mul_le_of_le_one_left (show 0 ≤ C * ‖b‖ * ‖b‖ by positivity) he₁
    have h₂ := mul_le_mul_of_nonneg_left
      (mul_le_mul (hsmall a b) (hsmall a b) (norm_nonneg _) (by positivity)) hD
    have h₃ : 0 ≤ C * ‖a‖ ^ 2 := by positivity
    dsimp [budget]
    nlinarith only [h₁, h₂, h₃]
  have hA : C + ε * D ≤ C + D := add_le_add_right (mul_le_of_le_one_left hD he₁) C
  have hM : 2 ^ n * ((C + ε * D) * V) ≤ 2 ^ n * ((C + D) * V) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA hV) (by positivity)
  intro j hj
  refine (layer_round_curvature_sub_leading_jet_le he J c₀ r hQ₀ hW a₁ a₂ b₁ b₂
    hv hr hq hw hvj j hj).trans ?_
  apply add_le_add
  · apply div_le_div_of_nonneg_right _ (by norm_num)
    dsimp only [Y₁, Y₂]
    linarith only [hB a₁ b₁, hB a₂ b₂]
  · refine (mul_le_of_le_one_left (by positivity) hJ).trans ?_
    exact add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM hV) (by positivity))
      (mul_le_mul (mul_le_of_le_one_right (by norm_num) he₁) hM (by positivity) (by norm_num))

/-- The normalized outgoing height increment costs one primitive jet.
The segment bound is measured in the scaled normal variable of the
outgoing primitive. -/
theorem layer_outgoing_height_increment_jet_le {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (r : E →L[ℝ] ℝ) (hr : ‖r‖ ≤ 1) {Q : ℝ × E → ℝ}
    (hQ : ContDiff ℝ ∞ Q) {p : E} {n : ℕ} {C K : ℝ}
    (hrj : LayerMovingJetLE n p r C)
    (hQj : ∀ t ∈ Icc (0 : ℝ) 1, LayerMovingJetLE (n + 1) (t * (-ε * r p), p) Q K) :
    LayerMovingJetLE n p (fun z ↦ (Q (-ε * r z, z) - Q (0, z)) / ε)
      (2 ^ n * (C * K)) := by
  let f := inwardTraceDirectional ((1, 0) : ℝ × E) Q
  have hf : ContDiff ℝ ∞ f := contDiff_inwardTraceDirectional hQ _
  have hv : ‖((1, 0) : ℝ × E)‖ = 1 := by simp [Prod.norm_def]
  have ht (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      LayerMovingJetLE n p (fun z ↦ f (t * (-ε * r z), z)) K := by
    let L := ((t * -ε) • r).prod (ContinuousLinearMap.id ℝ E)
    have hL (z : E) : L z = (t * (-ε * r z), z) := by
      change ((t * -ε) * r z, z) = _
      rw [mul_assoc]
    have hLn : ‖L‖ ≤ 1 := by
      apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      intro z
      rw [hL, Prod.norm_def, one_mul, Real.norm_eq_abs, abs_mul, abs_mul,
        abs_neg, abs_of_pos hε, abs_of_nonneg ht.1]
      refine max_le ?_ le_rfl
      rw [← mul_assoc]
      exact (mul_le_of_le_one_left (abs_nonneg _)
        ((mul_le_of_le_one_left hε.le ht.2).trans hε₁)).trans
        ((r.le_opNorm z).trans (mul_le_of_le_one_left (norm_nonneg _) hr))
    intro j hj
    simp_rw [← hL]
    change ‖iteratedFDeriv ℝ j (f ∘ L) p‖ ≤ K
    rw [L.iteratedFDeriv_comp_right hf p (by simp)]
    refine ((iteratedFDeriv ℝ j f (L p)).norm_compContinuousLinearMap_le
      (fun _ ↦ L)).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hLn)).trans ?_
    rw [hL]
    simpa only [f, hv, mul_one] using layer_dir_jet_le (v := ((1, 0) : ℝ × E)) hQ (hQj t ht) j hj
  have hseg (t : ℝ) (ht' : t ∈ Icc (0 : ℝ) 1) :
      LayerMovingJetLE n p (fun z ↦ r z * f (t * (-ε * r z), z)) (2 ^ n * (C * K)) :=
    layer_jet_mul_bound r.contDiff
      (hf.comp ((contDiff_const.mul (contDiff_const.mul r.contDiff)).prodMk contDiff_id))
      hrj (ht t ht')
  let N := fun z ↦ Q (-ε * r z, z) - Q (0, z)
  have hN : ContDiff ℝ ∞ N :=
    (hQ.comp ((contDiff_const.mul r.contDiff).prodMk contDiff_id)).sub
      (hQ.comp (contDiff_const.prodMk contDiff_id))
  have hNj : LayerMovingJetLE n p N (ε * (2 ^ n * (C * K))) := by
    intro j hj
    have hb := norm_iteratedFDeriv_inward_segment_sub_le (δ := -ε)
      (b := fun _ ↦ 0) hQ r.contDiff contDiff_const j p (fun t ht' ↦ by
        simpa only [f, inwardTraceDirectional, zero_add] using hseg t ht' j hj)
    simpa only [N, zero_add, abs_neg, abs_of_pos hε] using hb
  have h := layer_jet_scale_bound hN hNj ε⁻¹
  have hbound : |ε⁻¹| * (ε * (2 ^ n * (C * K))) = 2 ^ n * (C * K) := by
    rw [abs_of_pos (inv_pos.mpr hε), ← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
  rw [hbound] at h
  simpa only [N, div_eq_inv_mul] using h

/-- Raw matching-section and normalized displacement jets give the
curvature budget required by the frozen Taylor construction. A single
radius bound applies to every derivative order. -/
theorem layer_round_curvature_jetGrowth {ι : Type*} {U : ι → Set E} {Wgt : ι → E → ℝ}
    (hWgt : ∀ i p, p ∈ U i → 1 ≤ Wgt i p)
    (ε J c₀ : ι → ℝ) (hε : ∀ i, 0 < ε i) (hε₁ : ∀ i, ε i ≤ 1)
    (hJ : ∀ i, (J i ^ 2)⁻¹ / (4 * ε i) ≤ 1)
    (r : ι → E →L[ℝ] ℝ) (Q₀ W : ι → E → ℝ)
    (hQ₀ : ∀ i, ContDiff ℝ ∞ (Q₀ i)) (hW : ∀ i, ContDiff ℝ ∞ (W i))
    (a₁ a₂ b₁ b₂ : E) (v : ι → E → E)
    (hv : ∀ i, ContDiff ℝ ∞ (v i)) (hr : ∀ i p, r i (v i p) = 0)
    (n : ℕ) (hq : LayerJetGrowth (n + 2) U Wgt Q₀)
    (hw : LayerJetGrowth (n + 2) U Wgt W)
    (hvj : ∃ V ≥ 0, ∃ b : ℕ, ∀ i p, p ∈ U i → ∀ j ≤ n,
      ‖iteratedFDeriv ℝ j (v i) p‖ ≤ V * Wgt i p ^ b) :
    let B := fun i x ↦ (1 + ε i ^ 2 * (c₀ i - r i x)) + ε i ^ 2 * (Q₀ i x + ε i * W i x)
    let Z := fun i x ↦ -(graphSecond (Q₀ i) x a₁ + graphSecond (Q₀ i) x a₂) / 4
    LayerJetGrowth n U Wgt
      (fun i x ↦ (-inwardRoundLaplacian (J i) (ε i) (B i) x (a₁ + ε i • b₁)
        (a₂ + ε i • b₂) (v i x) / (4 * ε i ^ 2) - Z i x) / ε i) := by
  intro B Z
  obtain ⟨C, hC, b, hq⟩ := hq
  obtain ⟨D, hD, d, hw⟩ := hw
  obtain ⟨V, hV, k, hvj⟩ := hvj
  let A := 1 + ‖a₁‖ + ‖a₂‖ + ‖b₁‖ + ‖b₂‖
  let M := (6 * C + 8 * D) * A ^ 2 / 4
  let N := 2 ^ n * ((2 ^ n * ((C + D) * V)) * V) + 2 * (2 ^ n * ((C + D) * V))
  refine ⟨M + N, by dsimp [M, N, A]; positivity, max b d + (k + k), ?_⟩
  intro i p hp j hj
  let x := Wgt i p
  let y := x ^ max b d
  let z := x ^ k
  have hx : 1 ≤ x := hWgt i p hp
  have hy : 1 ≤ y := one_le_pow₀ hx
  have hz : 1 ≤ z := one_le_pow₀ hx
  have hy₀ : 0 ≤ y := zero_le_one.trans hy
  have hz₀ : 0 ≤ z := zero_le_one.trans hz
  have he₀ : 0 ≤ ε i := (hε i).le
  have hQj : LayerMovingJetLE (n + 2) p (Q₀ i) (C * y) := fun m hm ↦
    (hq i p hp m hm).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (le_max_left _ _)) hC)
  have hWj : LayerMovingJetLE (n + 2) p (W i) (D * y) := fun m hm ↦
    (hw i p hp m hm).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (le_max_right _ _)) hD)
  have hVj : ∀ m ≤ n, ‖iteratedFDeriv ℝ m (v i) p‖ ≤ V * z := hvj i p hp
  have hA : ∀ a ∈ [a₁, a₂, b₁, b₂], ‖a‖ ≤ A := by
    intro a ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with he | he | he | he <;> rw [he] <;> dsimp [A] <;>
      linarith only [norm_nonneg a₁, norm_nonneg a₂, norm_nonneg b₁, norm_nonneg b₂]
  have hY (a b : E) (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ A) : ‖a + ε i • b‖ ≤ 2 * A := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hε i)]
    linarith only [ha, hb, mul_le_of_le_one_left (norm_nonneg b) (hε₁ i)]
  have ha₁ : ‖a₁‖ ≤ A := hA a₁ (by simp)
  have ha₂ : ‖a₂‖ ≤ A := hA a₂ (by simp)
  have hb₁ : ‖b₁‖ ≤ A := hA b₁ (by simp)
  have hb₂ : ‖b₂‖ ≤ A := hA b₂ (by simp)
  have hflat (a b : E) (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ A) :
      C * y * ‖a‖ * ‖b‖ + C * y * ‖b‖ * ‖a‖ + ε i * (C * y * ‖b‖ * ‖b‖) ≤
        3 * (C * y * A ^ 2) := by
    have hs (s t : E) (hs : ‖s‖ ≤ A) (ht : ‖t‖ ≤ A) :
        C * y * ‖s‖ * ‖t‖ ≤ C * y * A ^ 2 := by
      rw [mul_assoc, sq]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hs ht (norm_nonneg _) (by dsimp [A]; positivity)) (by positivity)
    linarith only [hs a b ha hb, hs b a hb ha, hs b b hb hb,
      mul_le_of_le_one_left (show 0 ≤ C * y * ‖b‖ * ‖b‖ by positivity) (hε₁ i)]
  have hdisp (a b : E) (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ A) :
      D * y * ‖a + ε i • b‖ * ‖a + ε i • b‖ ≤ 4 * (D * y * A ^ 2) := by
    rw [mul_assoc, show 4 * (D * y * A ^ 2) = D * y * ((2 * A) * (2 * A)) by ring]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hY a b ha hb) (hY a b ha hb)
      (norm_nonneg _) (by dsimp [A]; positivity)) (by positivity)
  have hrad : C * y + ε i * (D * y) ≤ (C + D) * y := by
    rw [add_mul]
    exact add_le_add_right (mul_le_of_le_one_left (by positivity) (hε₁ i)) _
  let R₁ : ℝ := 2 ^ n * ((C + D) * V)
  have hR₁ : 2 ^ n * ((C * y + ε i * (D * y)) * (V * z)) ≤ R₁ * (y * z) := by
    calc
      _ ≤ 2 ^ n * (((C + D) * y) * (V * z)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrad (by positivity)) (by positivity)
      _ = _ := by dsimp [R₁]; ring
  have hyz : y * z ≤ y * (z * z) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (zero_le_one.trans hz) hz) (zero_le_one.trans hy)
  have hyz' : y ≤ y * (z * z) :=
    le_mul_of_one_le_right (zero_le_one.trans hy) (one_le_mul_of_one_le_of_one_le hz hz)
  refine (layer_round_curvature_sub_leading_jet_le (hε i) (J i) (c₀ i) (r i)
    (hQ₀ i) (hW i) a₁ a₂ b₁ b₂ (hv i) (hr i) hQj hWj hVj j hj).trans ?_
  change _ ≤ (M + N) * x ^ (max b d + (k + k))
  conv_rhs => rw [pow_add, pow_add, add_mul]
  change _ ≤ M * (y * (z * z)) + N * (y * (z * z))
  apply add_le_add
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hyz' (by dsimp [M, A]; positivity))
    dsimp [M]
    linarith only [hflat a₁ b₁ ha₁ hb₁, hflat a₂ b₂ ha₂ hb₂,
      hdisp a₁ b₁ ha₁ hb₁, hdisp a₂ b₂ ha₂ hb₂]
  · refine (mul_le_of_le_one_left (by positivity) (hJ i)).trans ?_
    calc
      _ ≤ 2 ^ n * ((R₁ * (y * z)) * (V * z)) + 2 * (R₁ * (y * (z * z))) := by
        refine add_le_add (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hR₁ (by positivity)) (by positivity)) ?_
        exact mul_le_mul (mul_le_of_le_one_right (by norm_num) (hε₁ i))
          (hR₁.trans (mul_le_mul_of_nonneg_left hyz (by dsimp [R₁]; positivity)))
          (by positivity) (by norm_num)
      _ = _ := by dsimp [N, R₁]; ring

end Curvature

section Profiles

local notation "Lift" => ProfilePoint × (ℝ × ℝ)
local notation "T₂" => (2 * Real.pi)

private theorem layer_periodic_slope {f : Lift → ℝ} {v : Lift → Lift} {δ : Lift}
    (hf : Function.Periodic f δ) (hv : Function.Periodic v δ) :
    Function.Periodic (fun p ↦ fderiv ℝ f p (v p)) δ := by
  intro p
  change fderiv ℝ f (p + δ) (v (p + δ)) = fderiv ℝ f p (v p)
  rw [hv p]
  exact periodic_fderiv_apply hf (v p) p

/-- A transport slope produces its Fourier profile with both uniform
seminorm bounds from jets of the height, speed and chart direction.
The scalar multiplier can be the inverse-square round factor. -/
theorem exists_layer_round_slope_profile {ι : Type} (a : ι → ℝ) {R : ℝ} (hR : 0 ≤ R)
    {B speed : ι → Lift → ℝ} {v : ι → Lift → Lift} {w : ι → ℝ}
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hs : ∀ i, ContDiff ℝ ∞ (speed i))
    (hv : ∀ i, ContDiff ℝ ∞ (v i))
    (hB₁ : ∀ i, Function.Periodic (B i) (0, (T₂, 0)))
    (hB₂ : ∀ i, Function.Periodic (B i) (0, (0, T₂)))
    (hs₁ : ∀ i, Function.Periodic (speed i) (0, (T₂, 0)))
    (hs₂ : ∀ i, Function.Periodic (speed i) (0, (0, T₂)))
    (hv₁ : ∀ i, Function.Periodic (v i) (0, (T₂, 0)))
    (hv₂ : ∀ i, Function.Periodic (v i) (0, (0, T₂)))
    (hw : ∀ i, |w i| ≤ 1) :
    let U := fun i ↦ {p : Lift | p.1 ∈ profileDomain (a i) ∧ p.1.1 ≤ R}
    let W := fun (_ : ι) (p : Lift) ↦ 1 + |p.1.1|
    (∀ m, LayerJetGrowth (m + 1) U W B) →
    (∀ m, LayerJetGrowth m U W speed) →
    (∀ m, ∃ C ≥ 0, ∃ b : ℕ, ∀ i p, p ∈ U i → ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j (v i) p‖ ≤ C * W i p ^ b) →
    ∃ u : ∀ i, SlowProfile (a i),
      (∀ i (x : profileDomain (a i)) q, u i x q = torusTiltLatticeCoeff
        (fun θ ↦ ↑(w i * (speed i (x.val, θ) *
          fderiv ℝ (B i) (x.val, θ) (v i (x.val, θ))) : ℝ)) q) ∧
      SlowProfile.LayerUniformBound a (fun _ _ ↦ 1) u ∧
      SlowProfile.LayerCompactBound a R u := by
  intro U W hBj hsj hvj
  let D := fun i (p : Lift) ↦ fderiv ℝ (B i) p (v i p)
  have hD (i : ι) : ContDiff ℝ ∞ (D i) :=
    ((hB i).fderiv_right (m := ∞) (by simp)).clm_apply (hv i)
  let f := fun i p ↦ w i * (speed i p * D i p)
  have hf (i : ι) : ContDiff ℝ ∞ (f i) := contDiff_const.mul ((hs i).mul (hD i))
  have hp (δ : Lift) (hBδ : ∀ i, Function.Periodic (B i) δ)
      (hsδ : ∀ i, Function.Periodic (speed i) δ)
      (hvδ : ∀ i, Function.Periodic (v i) δ) (i : ι) :
      Function.Periodic (f i) δ := by
    intro p
    change w i * (speed i (p + δ) * D i (p + δ)) = w i * (speed i p * D i p)
    rw [hsδ i p, show D i (p + δ) = D i p from layer_periodic_slope (hBδ i) (hvδ i) p]
  have hfj (m : ℕ) : LayerJetGrowth m U W f := by
    obtain ⟨C, hC, b, hCj⟩ := hBj m
    obtain ⟨D', hD', d, hD'j⟩ := hsj m
    obtain ⟨K, hK, k, hKj⟩ := hvj m
    refine ⟨2 ^ m * (D' * (2 ^ m * (C * K))), by positivity, d + (b + k), ?_⟩
    intro i p hmem j hj
    have hdj := layer_moving_direction_slope_jet_le (hB i) (hv i) (hCj i p hmem) (hKj i p hmem)
    have hpj := layer_jet_mul_bound (hs i) (hD i) (hD'j i p hmem) hdj
    refine ((layer_jet_scale_bound ((hs i).mul (hD i)) hpj (w i)) j hj).trans ?_
    refine (mul_le_of_le_one_left (by dsimp [W]; positivity) (hw i)).trans_eq ?_
    rw [pow_add, pow_add]
    ring
  refine exists_layer_torus_profile_on_intervals a hR hf ?_ ?_ hfj
  · intro i x t s
    simpa only [Prod.mk_add_mk, add_zero, zero_add] using hp _ hB₁ hs₁ hv₁ i (x, (s, t))
  · intro i x s t
    simpa only [Prod.mk_add_mk, add_zero, zero_add] using hp _ hB₂ hs₂ hv₂ i (x, (s, t))

/-- Construct both frozen Taylor families with the round curvature budget
deduced from the matching-section height and its normalized increment. -/
theorem exists_layer_round_frozen_taylor_profiles {ι : Type} (a : ι → ℝ)
    {R : ℝ} (hR : 0 ≤ R) (ε J c₀ : ι → ℝ) (hε : ∀ i, 0 < ε i) (hε₁ : ∀ i, ε i ≤ 1)
    (hJ : ∀ i, (J i ^ 2)⁻¹ / (4 * ε i) ≤ 1)
    (r : ι → Lift →L[ℝ] ℝ) (Q₀ W : ι → Lift → ℝ)
    (hQ₀ : ∀ i, ContDiff ℝ ∞ (Q₀ i)) (hW : ∀ i, ContDiff ℝ ∞ (W i))
    (a₁ a₂ b₁ b₂ : Lift) (v : ι → Lift → Lift)
    (hv : ∀ i, ContDiff ℝ ∞ (v i)) (hr : ∀ i p, r i (v i p) = 0)
    (Rin : ι → ℝ × Lift → ℝ) (hRin : ∀ i, ContDiff ℝ ∞ (Rin i))
    (D₀ : Lift) (Γ radial u₀ : ι → Lift → ℝ) :
    let B := fun i x ↦ (1 + ε i ^ 2 * (c₀ i - r i x)) + ε i ^ 2 * (Q₀ i x + ε i * W i x)
    let Z := fun i x ↦ -(graphSecond (Q₀ i) x a₁ + graphSecond (Q₀ i) x a₂) / 4
    let curv := fun i x ↦ -inwardRoundLaplacian (J i) (ε i) (B i) x (a₁ + ε i • b₁)
      (a₂ + ε i • b₂) (v i x) / (4 * ε i ^ 2)
    let V := fun i p ↦ Rin i (B i p, p)
    let tilt := fun i p ↦ -inwardRoundTilt (J i) (ε i) (V i p) (B i) p D₀
      (a₁ + ε i • b₁) (a₂ + ε i • b₂) (v i p) / ε i ^ 2
    let speed := fun i p ↦ -fderiv ℝ (B i) p ((1, 0), 0) / ε i ^ 2
    let U := fun i ↦ {p : Lift | p.1 ∈ profileDomain (a i) ∧ p.1.1 ≤ R}
    let G := fun (_ : ι) (p : Lift) ↦ 1 + |p.1.1|
    let fields := [V, tilt, Γ, curv, radial, speed, Z, u₀]
    (∀ f ∈ fields, ∀ i, ContDiff ℝ ∞ (f i)) →
    (∀ f ∈ fields, ∀ i x t, Function.Periodic (fun s ↦ f i (x, s, t)) T₂) →
    (∀ f ∈ fields, ∀ i x s, Function.Periodic (fun t ↦ f i (x, s, t)) T₂) →
    (∀ i p, 0 < V i p) → (∀ i p, 0 < V i p - ε i ^ 2 * u₀ i p) →
    (∀ i p, p ∈ U i → V i p ∈ Icc (1 / 2) 2) →
    (∀ i p, p ∈ U i → V i p - ε i ^ 2 * u₀ i p ∈ Icc (1 / 2) 2) →
    (∀ m, LayerJetGrowth (m + 2) U G Q₀) →
    (∀ m, LayerJetGrowth (m + 2) U G W) →
    (∀ m, ∃ C ≥ 0, ∃ b : ℕ, ∀ i p, p ∈ U i → ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j (v i) p‖ ≤ C * G i p ^ b) →
    (∀ m f, f ∈ [V, u₀, radial, speed, Z,
      (fun i p ↦ (1 - V i p) / ε i), (fun i p ↦ (tilt i p - Γ i p) / ε i),
      (fun i p ↦ (radial i p - (-1 + Z i p)) / ε i),
      (fun i p ↦ (speed i p - 1) / ε i)] → LayerJetGrowth m U G f) →
    ∃ radialTaylor zerothTaylor : ∀ i, ℕ → SlowProfile (a i),
      (∀ i k (x : profileDomain (a i)) q,
        radialTaylor i k x q = torusTiltLatticeCoeff (fun θ ↦
          (layerRadialTaylor (ε i) (V i (x.val, θ)) (tilt i (x.val, θ))
            (Γ i (x.val, θ)) (u₀ i (x.val, θ)) k : ℂ)) q ∧
        zerothTaylor i k x q = torusTiltLatticeCoeff (fun θ ↦
          (layerZerothTaylor (ε i) (V i (x.val, θ)) (curv i (x.val, θ))
            (radial i (x.val, θ)) (speed i (x.val, θ)) (Z i (x.val, θ))
            (u₀ i (x.val, θ)) k : ℂ)) q) ∧
      (∀ k, SlowProfile.LayerUniformBound a (fun _ _ ↦ 1) (fun i ↦ radialTaylor i k)) ∧
      (∀ k, SlowProfile.LayerUniformBound a (fun _ _ ↦ 1) (fun i ↦ zerothTaylor i k)) ∧
      (∀ k, SlowProfile.LayerCompactBound a R (fun i ↦ radialTaylor i k)) ∧
      (∀ k, SlowProfile.LayerCompactBound a R (fun i ↦ zerothTaylor i k)) := by
  intro B Z curv V tilt speed U G fields hs hp₁ hp₂ hpos hden hVbox hDbox hQj hWj hvj hother
  have hB (i : ι) : ContDiff ℝ ∞ (B i) :=
    (contDiff_const.add (contDiff_const.mul (contDiff_const.sub (r i).contDiff))).add
      (contDiff_const.mul ((hQ₀ i).add (contDiff_const.mul (hW i))))
  apply exists_layer_frozen_taylor_profiles a hR ε hε hε₁ Rin B hRin hB
    tilt Γ curv radial speed Z u₀ hs hp₁ hp₂ hpos hden hVbox hDbox
  intro m f hf
  let e := fun i p ↦ (curv i p - Z i p) / ε i
  by_cases he : f = e
  · subst f
    exact layer_round_curvature_jetGrowth
      (fun i p _ ↦ le_add_of_nonneg_right (abs_nonneg p.1.1)) ε J c₀ hε hε₁ hJ
      r Q₀ W hQ₀ hW a₁ a₂ b₁ b₂ v hv hr m (hQj m) (hWj m) (hvj m)
  · apply hother m f
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf ⊢
    have hen : f ≠ (fun i p ↦ (curv i p - Z i p) / ε i) := he
    tauto

/-- On the whole layer interval, the normalized speed defect and each
transport slope of the corrected height have Fourier profiles with
compact and polynomial logarithmic bounds. The same increment supplies
the speed and the angular slopes. -/
theorem exists_layer_height_transport_profiles {ι : Type} (a : ι → ℝ)
    {R : ℝ} (hR : 0 ≤ R) (ε w : ι → ℝ) (hε : ∀ i, 0 < ε i) (hε₁ : ∀ i, ε i ≤ 1)
    (hw : ∀ i, |w i| ≤ 1) (Q₀ W : ι → Lift → ℝ) (v : ι → Lift → Lift)
    (hQ : ∀ i, ContDiff ℝ ∞ (Q₀ i)) (hW : ∀ i, ContDiff ℝ ∞ (W i))
    (hv : ∀ i, ContDiff ℝ ∞ (v i))
    (hQ₁ : ∀ i, Function.Periodic (Q₀ i) (0, (T₂, 0)))
    (hQ₂ : ∀ i, Function.Periodic (Q₀ i) (0, (0, T₂)))
    (hW₁ : ∀ i, Function.Periodic (W i) (0, (T₂, 0)))
    (hW₂ : ∀ i, Function.Periodic (W i) (0, (0, T₂)))
    (hv₁ : ∀ i, Function.Periodic (v i) (0, (T₂, 0)))
    (hv₂ : ∀ i, Function.Periodic (v i) (0, (0, T₂))) :
    let U := fun i ↦ {p : Lift | p.1 ∈ profileDomain (a i) ∧ p.1.1 ≤ R}
    let G := fun (_ : ι) (p : Lift) ↦ 1 + |p.1.1|
    let T := fun i p ↦ Q₀ i p + ε i * W i p
    let σ := fun i (p : Lift) ↦ -fderiv ℝ (W i) p ((1, 0), 0)
    let speed := fun i p ↦ 1 + ε i * σ i p
    (∀ m, LayerJetGrowth (m + 1) U G Q₀) →
    (∀ m, LayerJetGrowth (m + 1) U G W) →
    (∀ m, ∃ C ≥ 0, ∃ b : ℕ, ∀ i p, p ∈ U i → ∀ j ≤ m,
      ‖iteratedFDeriv ℝ j (v i) p‖ ≤ C * G i p ^ b) →
    ∃ σProfile qProfile : ∀ i, SlowProfile (a i),
      (∀ i (x : profileDomain (a i)) q,
        σProfile i x q = torusTiltLatticeCoeff
          (fun θ ↦ (σ i (x.val, θ) : ℂ)) q ∧
        qProfile i x q = torusTiltLatticeCoeff
          (fun θ ↦ ↑(w i * (speed i (x.val, θ) *
            fderiv ℝ (T i) (x.val, θ) (v i (x.val, θ))) : ℝ)) q) ∧
      SlowProfile.LayerUniformBound a (fun _ _ ↦ 1) σProfile ∧
      SlowProfile.LayerUniformBound a (fun _ _ ↦ 1) qProfile ∧
      SlowProfile.LayerCompactBound a R σProfile ∧ SlowProfile.LayerCompactBound a R qProfile := by
  intro U G T σ speed hQj hWj hvj
  let d : Lift := ((1, 0), 0)
  have hd : ‖d‖ = 1 := by simp [d, Prod.norm_def]
  have hσ (i : ι) : ContDiff ℝ ∞ (σ i) := (contDiff_inwardTraceDirectional (hW i) d).neg
  have hT (i : ι) : ContDiff ℝ ∞ (T i) := (hQ i).add (contDiff_const.mul (hW i))
  have hs (i : ι) : ContDiff ℝ ∞ (speed i) := contDiff_const.add (contDiff_const.mul (hσ i))
  have hσp (δ : Lift) (h : ∀ i, Function.Periodic (W i) δ) (i : ι) :
      Function.Periodic (σ i) δ := by
    intro p
    change -(fderiv ℝ (W i) (p + δ) d) = -(fderiv ℝ (W i) p d)
    exact congrArg (fun x : ℝ ↦ -x) (periodic_fderiv_apply (h i) d p)
  have hTp (δ : Lift) (hQδ : ∀ i, Function.Periodic (Q₀ i) δ)
      (hWδ : ∀ i, Function.Periodic (W i) δ) (i : ι) : Function.Periodic (T i) δ := by
    intro p
    change Q₀ i (p + δ) + ε i * W i (p + δ) = Q₀ i p + ε i * W i p
    rw [hQδ i p, hWδ i p]
  have hsp (δ : Lift) (h : ∀ i, Function.Periodic (W i) δ) (i : ι) :
      Function.Periodic (speed i) δ := by
    intro p
    change 1 + ε i * σ i (p + δ) = 1 + ε i * σ i p
    rw [hσp δ h i p]
  have hσj (m : ℕ) : LayerJetGrowth m U G σ := by
    obtain ⟨C, hC, b, hwj⟩ := hWj m
    refine ⟨C, hC, b, fun i p hp ↦ ?_⟩
    have hj := layer_jet_scale_bound (contDiff_inwardTraceDirectional (hW i) d)
      (layer_dir_jet_le (v := d) (hW i) (hwj i p hp)) (-1)
    simpa only [σ, d, hd, abs_neg, abs_one, mul_one, one_mul, neg_one_mul, inwardTraceDirectional]
      using hj
  have hTj (m : ℕ) : LayerJetGrowth (m + 1) U G T := by
    obtain ⟨C, hC, b, h₁⟩ := hQj m
    obtain ⟨D, hD, k, h₂⟩ := hWj m
    refine ⟨C + D, add_nonneg hC hD, max b k, fun i p hp j hj ↦ ?_⟩
    have hG : 1 ≤ G i p := le_add_of_nonneg_right (abs_nonneg _)
    have h := layer_jet_add_bound (hQ i) (contDiff_const.mul (hW i)) (h₁ i p hp)
      (layer_jet_scale_bound (hW i) (h₂ i p hp) (ε i))
    refine (h j hj).trans ?_
    rw [abs_of_pos (hε i), add_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hG (le_max_left _ _)) hC) ?_
    exact (mul_le_of_le_one_left (mul_nonneg hD (pow_nonneg (zero_le_one.trans hG) _))
      (hε₁ i)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hG (le_max_right _ _)) hD)
  have hsj (m : ℕ) : LayerJetGrowth m U G speed := by
    obtain ⟨C, hC, b, h⟩ := hσj m
    refine ⟨1 + C, by positivity, b, fun i p hp j hj ↦ ?_⟩
    have h₁ : LayerMovingJetLE m p (fun _ : Lift ↦ (1 : ℝ)) 1 := by
      intro k _
      cases k with
      | zero => rw [norm_iteratedFDeriv_zero, norm_one]
      | succ k => simp only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero, zero_le_one]
    have h₂ := layer_jet_add_bound contDiff_const (contDiff_const.mul (hσ i)) h₁
      (layer_jet_scale_bound (hσ i) (h i p hp) (ε i))
    refine (h₂ j hj).trans ?_
    rw [abs_of_pos (hε i), add_mul, one_mul]
    have hG : 1 ≤ G i p := le_add_of_nonneg_right (abs_nonneg _)
    exact add_le_add (one_le_pow₀ hG)
      (mul_le_of_le_one_left (mul_nonneg hC (pow_nonneg (zero_le_one.trans hG) _)) (hε₁ i))
  obtain ⟨s, hsc, hslog, hscompact⟩ := exists_layer_torus_profile_on_intervals a hR hσ
    (fun i x t u ↦ by simpa only [Prod.mk_add_mk, add_zero, zero_add] using (hσp _ hW₁ i (x, (u, t))))
    (fun i x u t ↦ by simpa only [Prod.mk_add_mk, add_zero, zero_add] using (hσp _ hW₂ i (x, (u, t)))) hσj
  obtain ⟨q, hqc, hqlog, hqcompact⟩ := exists_layer_round_slope_profile a hR
    hT hs hv (hTp _ hQ₁ hW₁) (hTp _ hQ₂ hW₂) (hsp _ hW₁) (hsp _ hW₂) hv₁ hv₂ hw hTj hsj hvj
  exact ⟨s, q, fun i x m ↦ ⟨hsc i x m, hqc i x m⟩, hslog, hqlog, hscompact, hqcompact⟩

end Profiles

section ActualHeight

local notation "Lift" => ProfilePoint × (ℝ × ℝ)

/-- At the matching section the actual outgoing time primitive is the
prescribed sine potential. The mean subtraction in each primitive
vanishes because the matching wave is a cosine. -/
theorem layer_actual_outgoing_primitive_zero {N Λ : ℕ} (hN : 1 ≤ N) (hΛ : 0 < Λ)
    (lam : ℝ × ℝ → ℝ) (ε : ℝ) (y θ : ℝ × ℝ) :
    layerActualOutgoingPrimitive N Λ lam ε ((0, y), θ) =
      angularPotential N (incidentAmplitude N Λ lam y) θ := by
  unfold layerActualOutgoingPrimitive angularPotential
  simp only [mul_zero, add_zero, outgoingAngularRoot_one]
  apply Finset.sum_congr rfl
  intro i _
  rw [outgoingAngularPrimitive, outgoing_incident_primitive_trace]
  let c := incidentAmplitude N Λ lam y
  have hsin (s : ℝ) : (∫ t in (0 : ℝ)..s, c * Real.cos t) = c * Real.sin s := by
    rw [intervalIntegral.integral_const_mul, integral_cos, Real.sin_zero, sub_zero]
  have hz : (∫ s in (0 : ℝ)..(2 * Real.pi), c * Real.sin s) = 0 := by
    rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_zero, Real.cos_two_pi,
      sub_self, mul_zero]
  have hs : angularRadial N Λ i ≠ 0 := by
    have hl := (angular_radial_bounds hN (Λ : ℝ) i).1
    have hp : (0 : ℝ) < (Λ : ℝ) ^ 2 / 32 := by positivity
    exact (hp.trans_le hl).ne'
  unfold anglePrimitive
  dsimp only [c] at hsin hz
  simp only [hsin, hz, zero_div, sub_zero, angularSin]
  field_simp [hs]

/-- The fixed fast Hessian of the actual matching-section primitive is the
incoming charge that also occurs in the radial-velocity trace. -/
theorem layer_actual_curvature_leading_eq_charge {N Λ : ℕ} {lam : ℝ × ℝ → ℝ}
    (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) (hlam : ContDiff ℝ ∞ lam)
    (hrange : ∀ y, lam y ∈ Icc (0 : ℝ) 1) (ε : ℝ) (p : Lift) :
    let Q₀ := fun z : Lift ↦ layerActualOutgoingPrimitive N Λ lam ε ((0, z.1.2), z.2);
    -(graphSecond Q₀ p (0, angularX N Λ) + graphSecond Q₀ p (0, angularY N Λ)) / 4 =
      deriv (qIn N Λ lam 1 p.1.2 p.2) 0 := by
  intro Q₀
  let Q := fun z : Lift ↦ angularPotential N (incidentAmplitude N Λ lam z.1.2) z.2
  have heq : Q₀ = Q := funext fun z ↦ layer_actual_outgoing_primitive_zero
    (by omega) (by omega) lam ε z.1.2 z.2
  have hQ : ContDiff ℝ ∞ Q := by
    unfold Q angularPotential
    apply ContDiff.sum
    intro i _
    refine (((contDiff_const.mul (hlam.comp contDiff_fst.snd)).div_const _).div_const _).mul ?_
    exact (contDiff_angularSin N i).comp contDiff_snd
  have hfirst {F : Lift → ℝ} (hF : ContDiff ℝ ∞ F) (x : ProfilePoint) (θ v : ℝ × ℝ) :
      fderiv ℝ (fun θ ↦ F (x, θ)) θ v = fderiv ℝ F (x, θ) (0, v) := by
    exact congrArg (fun L : (ℝ × ℝ) →L[ℝ] ℝ ↦ L v)
      (((hF.differentiable (by simp) (x, θ)).hasFDerivAt.comp θ
        (hasFDerivAt_prodMk_right x θ)).fderiv)
  have hdiag (v : ℝ × ℝ) :
      graphSecond Q p (0, v) = angularSecond (angularPotential N
        (incidentAmplitude N Λ lam p.1.2)) v p.2 := by
    have ht : (fun θ ↦ fderiv ℝ Q (p.1, θ) (0, v)) =
        fun θ ↦ fderiv ℝ (angularPotential N (incidentAmplitude N Λ lam p.1.2)) θ v :=
      funext fun θ ↦ (hfirst hQ p.1 θ v).symm
    unfold graphSecond angularSecond
    change fderiv ℝ (inwardTraceDirectional (0, v) Q) (p.1, p.2) (0, v) = _
    rw [← hfirst (contDiff_inwardTraceDirectional hQ (0, v)) p.1 p.2 v]
    change fderiv ℝ (fun θ ↦ fderiv ℝ Q (p.1, θ) (0, v)) p.2 v = _
    rw [ht]
  rw [heq, hdiag, hdiag, deriv_qIn_one_zero_eq_angular_charge hN hΛ hlam hrange]

/-- The actual corrected height separates into the radius-one graph and
its normalized displacement. The displacement uses the same cutoff
primitive as the tilt and radial speed. -/
theorem layer_actual_corrected_height_eq_increment {ε : ℝ} (hε : ε ≠ 0) (c₀ : ℝ)
    (Q : Lift → ℝ) (H : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (P d : ℕ) (χ : ℝ → ℝ)
    (e : Lift → ℝ) (p : Lift) :
    let Q₀ := Q ((0, p.1.2), p.2)
    let W := (Q ((-ε * p.1.1, p.1.2), p.2) - Q₀) / ε + H (p.1.2, p.2) -
      ε * layerActualMotionCorrection P d χ e p
    layerActualCorrectedHeight ε c₀ Q H P d χ e p =
      (1 + ε ^ 2 * (c₀ - p.1.1)) + ε ^ 2 * (Q₀ + ε * W) := by
  dsimp only [layerActualCorrectedHeight]
  field_simp [hε]
  ring

/-- Mixed jets of the full normalized height increment, including the
cubic height correction and the cutoff primitive of the actual tilt
defect. Only jets of the original primitive along the segment are used. -/
theorem layer_actual_corrected_height_increment_jet_le {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    {Q : Lift → ℝ} (H : (ℝ × ℝ) × (ℝ × ℝ) → ℝ) (P d : ℕ) (χ : ℝ → ℝ)
    (e : Lift → ℝ) (p : Lift) (n : ℕ) {C K F G : ℝ} :
    let Q' := fun z : ℝ × Lift ↦ Q ((z.1, z.2.1.2), z.2.2)
    let H' := fun z : Lift ↦ H (z.1.2, z.2)
    let g := layerActualMotionCorrection P d χ e
    ContDiff ℝ ∞ Q' → ContDiff ℝ ∞ H' → ContDiff ℝ ∞ g →
    LayerMovingJetLE n p (fun z : Lift ↦ z.1.1) C →
    (∀ t ∈ Icc (0 : ℝ) 1, LayerMovingJetLE (n + 1) (t * (-ε * p.1.1), p) Q' K) →
    LayerMovingJetLE n p H' F → LayerMovingJetLE n p g G →
    LayerMovingJetLE n p
      (fun z ↦ (Q ((-ε * z.1.1, z.1.2), z.2) - Q ((0, z.1.2), z.2)) / ε + H' z -
        ε * g z) (2 ^ n * (C * K) + F + ε * G) := by
  intro Q' H' g hQ hH hg hrj hQj hHj hgj
  let r := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
    (ContinuousLinearMap.fst ℝ ProfilePoint (ℝ × ℝ))
  have hr : ‖r‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    rw [one_mul]
    exact (norm_fst_le z.1).trans (norm_fst_le z)
  let N := fun z : Lift ↦ (Q' (-ε * r z, z) - Q' (0, z)) / ε
  have hN : ContDiff ℝ ∞ N :=
    ((hQ.comp ((contDiff_const.mul r.contDiff).prodMk contDiff_id)).sub
      (hQ.comp (contDiff_const.prodMk contDiff_id))).div_const _
  have hNj : LayerMovingJetLE n p N (2 ^ n * (C * K)) :=
    layer_outgoing_height_increment_jet_le hε hε₁ r hr hQ hrj hQj
  have hGj := layer_jet_scale_bound hg hgj (-ε)
  rw [abs_neg, abs_of_pos hε] at hGj
  have h := layer_jet_add_bound (hN.add hH) (contDiff_const.mul hg)
    (layer_jet_add_bound hN hH hNj hHj) hGj
  have hr_apply (z : Lift) : r z = z.1.1 := rfl
  simpa only [N, Q', H', g, hr_apply, neg_mul, ← sub_eq_add_neg] using h

/-- All tangential slopes of the actual corrected height are obtained
from the outgoing primitive sampled on the section, the cubic correction
and the cutoff primitive that also enters the speed and tilt. -/
theorem layer_actual_corrected_height_normalized_slope {ε : ℝ} (hε : ε ≠ 0)
    (c₀ : ℝ) {Q : Lift → ℝ} {H : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    (P d : ℕ) (χ : ℝ → ℝ) (e : Lift → ℝ)
    (hQ : ContDiff ℝ ∞ Q) (hH : ContDiff ℝ ∞ H)
    (hg : ContDiff ℝ ∞ (layerActualMotionCorrection P d χ e))
    (p v : Lift) (hv : v.1.1 = 0) :
    let N := fun z : Lift ↦ Q ((-ε * z.1.1, z.1.2), z.2) + ε * H (z.1.2, z.2) -
      ε ^ 2 * layerActualMotionCorrection P d χ e z
    fderiv ℝ (layerActualCorrectedHeight ε c₀ Q H P d χ e) p v / ε ^ 2 =
      fderiv ℝ N p v := by
  intro N
  have heq : layerActualCorrectedHeight ε c₀ Q H P d χ e =
      fun z ↦ (1 + ε ^ 2 * (c₀ - z.1.1)) + ε ^ 2 * N z := by
    funext z
    simp only [layerActualCorrectedHeight, N]
    ring
  have hN : ContDiff ℝ ∞ N := by
    dsimp only [N]
    refine ((hQ.comp ?_).add (contDiff_const.mul (hH.comp ?_))).sub (contDiff_const.mul hg)
    · exact ((contDiff_const.mul contDiff_fst.fst).prodMk contDiff_fst.snd).prodMk contDiff_snd
    · exact contDiff_fst.snd.prodMk contDiff_snd
  let r := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
    (ContinuousLinearMap.fst ℝ ProfilePoint (ℝ × ℝ))
  have hA : HasFDerivAt (fun z : Lift ↦ 1 + ε ^ 2 * (c₀ - z.1.1))
      (ε ^ 2 • -r) p := (r.hasFDerivAt.const_sub c₀ |>.const_smul (ε ^ 2)).const_add 1
  have hd := (hA.add ((hN.differentiable (by simp) p).hasFDerivAt.const_smul (ε ^ 2))).fderiv
  rw [heq]
  change fderiv ℝ ((fun z : Lift ↦ 1 + ε ^ 2 * (c₀ - z.1.1)) + (ε ^ 2) • N) p v / ε ^ 2 = _
  rw [hd]
  change (ε ^ 2 * (-v.1.1) + ε ^ 2 * fderiv ℝ N p v) / ε ^ 2 = _
  rw [hv, neg_zero, mul_zero, zero_add, mul_div_cancel_left₀ _ (pow_ne_zero 2 hε)]

/-- The rounded curvature budget on the actual corrected graph. A smooth
outgoing representative can be used on the slab provided its matching
section is that of the actual outgoing primitive. The leading coefficient
is the charge of the incoming wave. -/
theorem eventually_layer_actual_corrected_curvature_jet_le {ℓ : ℝ} (hℓ : 0 < ℓ) (loss : ℕ)
    {N Λ P d : ℕ} {lam : ℝ × ℝ → ℝ}
    (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) (hlam : ContDiff ℝ ∞ lam)
    (hrange : ∀ y, lam y ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ α : ℝ, 0 < α →
      |1 / α - ε ^ 2 * ℓ * Real.exp (1 / ε)| ≤ 1 / 2 →
      ∀ (c₀ : ℝ) (Q : Lift → ℝ) (H : (ℝ × ℝ) × (ℝ × ℝ) → ℝ)
        (χ : ℝ → ℝ) (e : Lift → ℝ), ContDiff ℝ ∞ Q → ContDiff ℝ ∞ H →
      ContDiff ℝ ∞ (layerActualMotionCorrection P d χ e) →
      (∀ y θ, Q ((0, y), θ) = layerActualOutgoingPrimitive N Λ lam ε ((0, y), θ)) →
      ∀ (v : Lift → Lift), ContDiff ℝ ∞ v → (∀ z, (v z).1.1 = 0) →
      ∀ (p : Lift) (n : ℕ) (C D V : ℝ),
      let Q₀ := fun z : Lift ↦ Q ((0, z.1.2), z.2)
      let W := fun z : Lift ↦ (Q ((-ε * z.1.1, z.1.2), z.2) - Q₀ z) / ε +
        H (z.1.2, z.2) - ε * layerActualMotionCorrection P d χ e z
      LayerMovingJetLE (n + 2) p Q₀ C →
      LayerMovingJetLE (n + 2) p W D →
      0 ≤ V → (∀ j ≤ n, ‖iteratedFDeriv ℝ j v p‖ ≤ V * (ε ^ loss)⁻¹) →
      let a₁ : Lift := (0, angularX N Λ)
      let a₂ : Lift := (0, angularY N Λ)
      let b₁ : Lift := ((0, (1, 0)), 0)
      let b₂ : Lift := ((0, (0, 1)), 0)
      let J := nullSphereRadius (α * (ε ^ 2 * ℓ))
      let B := layerActualCorrectedHeight ε c₀ Q H P d χ e
      let budget := fun (a b : Lift) ↦ C * ‖a‖ * ‖b‖ + C * ‖b‖ * ‖a‖ +
        ε * (C * ‖b‖ * ‖b‖) + D * ‖a + ε • b‖ * ‖a + ε • b‖
      LayerMovingJetLE n p (fun x ↦
        (-inwardRoundLaplacian J ε B x (a₁ + ε • b₁) (a₂ + ε • b₂) (v x) / (4 * ε ^ 2) -
          deriv (qIn N Λ lam 1 x.1.2 x.2) 0) / ε)
        ((budget a₁ b₁ + budget a₂ b₂) / 4 +
          (2 ^ n * ((2 ^ n * ((C + ε * D) * V)) * V) + (2 * ε) * (2 ^ n * ((C + ε * D) * V)))) := by
  filter_upwards [eventually_layer_round_coefficient_weights_le_one hℓ loss,
    self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))]
    with ε hround hε he
  intro α hα ha c₀ Q H χ e hQ hH hg hmatch v hv hv₀ p n C D V Q₀ W hQj hWj hV hvj a₁ a₂ b₁ b₂ J B budget
  let r := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
    (ContinuousLinearMap.fst ℝ ProfilePoint (ℝ × ℝ))
  have hr (z : Lift) : r z = z.1.1 := rfl
  have hQ₀ : ContDiff ℝ ∞ Q₀ :=
    hQ.comp ((contDiff_const.prodMk contDiff_fst.snd).prodMk contDiff_snd)
  have hW : ContDiff ℝ ∞ W :=
    ((((hQ.comp (((contDiff_const.mul contDiff_fst.fst).prodMk
      contDiff_fst.snd).prodMk contDiff_snd)).sub hQ₀).div_const _).add
        (hH.comp (contDiff_fst.snd.prodMk contDiff_snd))).sub (contDiff_const.mul hg)
  have hB : B = fun x ↦ (1 + ε ^ 2 * (c₀ - r x)) + ε ^ 2 * (Q₀ x + ε * W x) := by
    funext x
    exact layer_actual_corrected_height_eq_increment (show 0 < ε from hε).ne' c₀ Q H P d χ e x
  have hQeq : Q₀ = fun z : Lift ↦ layerActualOutgoingPrimitive N Λ lam ε ((0, z.1.2), z.2) :=
    funext fun z ↦ hmatch z.1.2 z.2
  have hZ (z : Lift) : deriv (qIn N Λ lam 1 z.1.2 z.2) 0 =
      -(graphSecond Q₀ z a₁ + graphSecond Q₀ z a₂) / 4 := by
    rw [hQeq]
    exact (layer_actual_curvature_leading_eq_charge hN hΛ hlam hrange ε z).symm
  simp_rw [hB, hZ]
  have hjet := layer_round_curvature_sub_leading_jet_le_of_radius_budget
    (show 0 < ε from hε) (show ε < 1 from he).le J c₀ loss (hround α hα ha).1
    r hQ₀ hW a₁ a₂ b₁ b₂ hv (fun z ↦ (hr (v z)).trans (hv₀ z)) hQj hWj hV hvj
  refine fun j hj ↦ (hjet j hj).trans_eq ?_
  dsimp [budget]
  ring

/-- The normalized speed defect is a derivative of the same height
increment that supplies the curvature estimates. -/
theorem layer_actual_corrected_height_speed_sub_one_eq_increment {ε : ℝ} (hε : ε ≠ 0)
    (c₀ : ℝ) {Q : Lift → ℝ} {H : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    (P d : ℕ) (χ : ℝ → ℝ) (e : Lift → ℝ)
    (hQ : ContDiff ℝ ∞ Q) (hH : ContDiff ℝ ∞ H)
    (hg : ContDiff ℝ ∞ (layerActualMotionCorrection P d χ e)) (p : Lift) :
    let W := fun z : Lift ↦ (Q ((-ε * z.1.1, z.1.2), z.2) - Q ((0, z.1.2), z.2)) / ε +
      H (z.1.2, z.2) - ε * layerActualMotionCorrection P d χ e z
    (-fderiv ℝ (layerActualCorrectedHeight ε c₀ Q H P d χ e) p ((1, 0), 0) / ε ^ 2 - 1) / ε =
      -fderiv ℝ W p ((1, 0), 0) := by
  intro W
  let Q₀ := fun z : Lift ↦ Q ((0, z.1.2), z.2)
  have hQ₀ : ContDiff ℝ ∞ Q₀ :=
    hQ.comp ((contDiff_const.prodMk contDiff_fst.snd).prodMk contDiff_snd)
  have hW : ContDiff ℝ ∞ W :=
    ((((hQ.comp (((contDiff_const.mul contDiff_fst.fst).prodMk
      contDiff_fst.snd).prodMk contDiff_snd)).sub hQ₀).div_const _).add
        (hH.comp (contDiff_fst.snd.prodMk contDiff_snd))).sub (contDiff_const.mul hg)
  have hB : layerActualCorrectedHeight ε c₀ Q H P d χ e =
      fun x ↦ (1 + ε ^ 2 * (c₀ - x.1.1)) + ε ^ 2 * (Q₀ x + ε * W x) :=
    funext fun x ↦ layer_actual_corrected_height_eq_increment hε c₀ Q H P d χ e x
  let u : Lift := ((1, 0), 0)
  let r := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
    (ContinuousLinearMap.fst ℝ ProfilePoint (ℝ × ℝ))
  have hA : HasFDerivAt (fun z : Lift ↦ 1 + ε ^ 2 * (c₀ - z.1.1))
      (ε ^ 2 • -r) p := (r.hasFDerivAt.const_sub c₀ |>.const_smul (ε ^ 2)).const_add 1
  have hd₀ : fderiv ℝ Q₀ p u = 0 := by
    let L := ((ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).comp
      (ContinuousLinearMap.fst ℝ ProfilePoint (ℝ × ℝ))).prod
      (ContinuousLinearMap.snd ℝ ProfilePoint (ℝ × ℝ))
    have hL : L u = 0 := rfl
    have hslice : Q₀ = (fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦ Q ((0, x.1), x.2)) ∘ L := rfl
    have hsliceD : DifferentiableAt ℝ (fun x : (ℝ × ℝ) × (ℝ × ℝ) ↦ Q ((0, x.1), x.2)) (L p) :=
      ((hQ.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)).differentiable
        (by simp) _)
    rw [hslice, fderiv_comp p hsliceD L.differentiableAt, ContinuousLinearMap.comp_apply,
      L.fderiv, hL, map_zero]
  have hd₁ := (hA.add
    (((hQ₀.differentiable (by simp) p).hasFDerivAt.add
      ((hW.differentiable (by simp) p).hasFDerivAt.const_smul ε)).const_smul (ε ^ 2))).fderiv
  rw [hB]
  change (-fderiv ℝ ((fun z : Lift ↦ 1 + ε ^ 2 * (c₀ - z.1.1)) +
    (ε ^ 2) • (Q₀ + ε • W)) p u / ε ^ 2 - 1) / ε = -fderiv ℝ W p u
  rw [hd₁]
  change (-(ε ^ 2 * (-1) + ε ^ 2 * (fderiv ℝ Q₀ p u + ε * fderiv ℝ W p u)) /
    ε ^ 2 - 1) / ε = _
  rw [hd₀]
  field_simp [hε]
  ring

/-- The corrected height increment has polynomial mixed-jet bounds on
the logarithmic slab. The source bounds are for the outgoing primitive,
the endpoint correction, the unintegrated tilt defect and the cutoff. -/
theorem layer_actual_corrected_height_increment_jetGrowth
    {ι : Type*} {P d : ℕ} {ε : ι → ℝ} (hε : ∀ i, 0 < ε i) (hε₁ : ∀ i, ε i ≤ 1)
    (L R : ℝ) (Q : ι → Lift → ℝ) (H : ι → (ℝ × ℝ) × (ℝ × ℝ) → ℝ)
    (χ : ℝ → ℝ) (e : ι → Lift → ℝ)
    (hχ : ContDiff ℝ ∞ χ) (he : ∀ i, ContDiff ℝ ∞ (e i))
    (he₁ : ∀ i z t, Function.Periodic (fun s ↦ e i (z, (s, t))) (2 * Real.pi))
    (he₂ : ∀ i z s, Function.Periodic (fun t ↦ e i (z, (s, t))) (2 * Real.pi)) (n : ℕ) :
    let U := fun i ↦ {p : Lift | p.1.1 ∈ Icc (-L * Real.log (ε i)⁻¹) R}
    let G := fun (_ : ι) (p : Lift) ↦ 1 + |p.1.1|
    let Q' := fun i (z : ℝ × Lift) ↦ Q i ((z.1, z.2.1.2), z.2.2)
    let H' := fun i (z : Lift) ↦ H i (z.1.2, z.2)
    (∀ i, ContDiff ℝ ∞ (Q' i)) → (∀ i, ContDiff ℝ ∞ (H' i)) →
    (∃ K ≥ 0, ∀ i p, p ∈ U i → ∀ t ∈ Icc (0 : ℝ) 1,
      LayerMovingJetLE (n + 1) (t * (-ε i * p.1.1), p) (Q' i) K) →
    (∃ F ≥ 0, ∀ i p, p ∈ U i → LayerMovingJetLE n p (H' i) F) →
    (∃ K ≥ 0, ∀ i p, p ∈ U i → LayerMovingJetLE n p (fun z : Lift ↦ χ z.1.1) K) →
    LayerJetGrowth (n + 2 * (n + 9)) U G e →
    LayerJetGrowth n U G (fun i (z : Lift) ↦
      (Q i ((-ε i * z.1.1, z.1.2), z.2) - Q i ((0, z.1.2), z.2)) / ε i +
        H' i z - ε i * layerActualMotionCorrection P d χ (e i) z) := by
  intro U G Q' H' hQ hH hQj hHj hχj hej
  obtain ⟨K, hK, hq⟩ := hQj
  obtain ⟨F, hF, hf⟩ := hHj
  obtain ⟨Kχ, hKχ, hχb⟩ := hχj
  obtain ⟨C, hC, b, hb⟩ := hej
  let S := ∑' q : WaveLattice, (latticeWeight q)⁻¹ ^ 8
  let K₁ := 2 ^ n * (Kχ * (3 ^ n * (((P : ℝ) * (2 ^ (n + 9) *
    (2 ^ (n + 9) * (2 ^ (n + 9) * C)))) * S)))
  have hS : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
  have hK₁ : 0 ≤ K₁ := by dsimp [K₁]; positivity
  refine ⟨2 ^ n * K + F + K₁, by positivity, max 1 b, ?_⟩
  intro i p hp
  let r := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp
    (ContinuousLinearMap.fst ℝ ProfilePoint (ℝ × ℝ))
  have hr : ‖r‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro z
    rw [one_mul]
    exact (norm_fst_le z.1).trans (norm_fst_le z)
  have hrj : LayerMovingJetLE n p (fun z : Lift ↦ z.1.1) (G i p) := by
    intro j _
    change ‖iteratedFDeriv ℝ j (r : Lift → ℝ) p‖ ≤ 1 + |r p|
    cases j with
    | zero =>
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
      exact le_add_of_nonneg_left zero_le_one
    | succ j =>
      rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (r : Lift → ℝ) = fun _ ↦ r from
        funext fun _ ↦ r.fderiv]
      cases j with
      | zero => rw [norm_iteratedFDeriv_zero]; exact hr.trans (le_add_of_nonneg_right (abs_nonneg _))
      | succ j => simp only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]; positivity
  have hgj : LayerMovingJetLE n p (layerActualMotionCorrection P d χ (e i))
      (K₁ * G i p ^ b) := by
    have hj := layer_actual_motion_correction_jets (P := P) (d := d) (he i)
      (he₁ i) (he₂ i) hχ p (show 0 ≤ C * G i p ^ b by dsimp [G]; positivity) hKχ
      (fun θ _ ↦ hb i (p.1, θ) hp) (hχb i p hp)
    convert hj using 1
    dsimp only [K₁, S]
    ring
  have hg : ContDiff ℝ ∞ (layerActualMotionCorrection P d χ (e i)) :=
    (hχ.comp contDiff_fst.fst).mul (contDiff_layerMovingDefectPrimitive_of_periodic
      (he i) (he₁ i) (he₂ i))
  have he₁' : ε i ≤ 1 := hε₁ i
  have hj := layer_actual_corrected_height_increment_jet_le (hε i) he₁' (H i) P d χ (e i) p n
    (hQ i) (hH i) hg hrj (hq i p hp) (hf i p hp) hgj
  have hG : 1 ≤ G i p := le_add_of_nonneg_right (abs_nonneg _)
  have hGp : 0 ≤ G i p := zero_le_one.trans hG
  intro j hjn
  refine (hj j hjn).trans ?_
  conv_rhs => rw [add_mul, add_mul]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · calc
      _ = (2 ^ n * K) * G i p := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (by simpa only [pow_one] using pow_le_pow_right₀ hG (le_max_left 1 b)) (by positivity)
  · exact le_mul_of_one_le_right hF (one_le_pow₀ hG)
  · exact (mul_le_of_le_one_left (by positivity) he₁').trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hG (le_max_right 1 b)) hK₁)

/-- The normalized tilt of the actual corrected height is exactly the
scaled reciprocal-velocity expression used for the fast tilt estimates. -/
theorem layer_actual_corrected_height_tilt_eq {ε : ℝ} (hε : ε ≠ 0)
    (J c₀ : ℝ) {Q : Lift → ℝ} {H : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    (P d : ℕ) (χ : ℝ → ℝ) (e : Lift → ℝ)
    (hQ : ContDiff ℝ ∞ Q) (hH : ContDiff ℝ ∞ H)
    (hg : ContDiff ℝ ∞ (layerActualMotionCorrection P d χ e))
    (Rin : ℝ × Lift → ℝ) (p D₀ Y₁ Y₂ Yᵣ : Lift) :
    let A := fun z : Lift ↦ -z.1.1 + Q ((-ε * z.1.1, z.1.2), z.2) + c₀ +
      ε * H (z.1.2, z.2) - ε ^ 2 * layerActualMotionCorrection P d χ e z
    let B := layerActualCorrectedHeight ε c₀ Q H P d χ e;
    -inwardRoundTilt J ε (Rin (B p, p)) B p D₀ Y₁ Y₂ Yᵣ / ε ^ 2 =
      layerMovingNegativeTilt ε J D₀ Y₁ Y₂ Yᵣ
        (fun z ↦ (1 - 1 / Rin (1 + ε * z.1, z.2)) / ε) A p := by
  intro A B
  have hA : ContDiff ℝ ∞ A :=
    (((contDiff_fst.fst.neg.add (hQ.comp (((contDiff_const.mul contDiff_fst.fst).prodMk
      contDiff_fst.snd).prodMk contDiff_snd))).add contDiff_const).add
      (contDiff_const.mul (hH.comp (contDiff_fst.snd.prodMk contDiff_snd)))).sub
      (contDiff_const.mul hg)
  have hB : B = fun z ↦ 1 + ε ^ 2 * A z := by
    funext z
    dsimp only [A, B, layerActualCorrectedHeight]
    ring
  rw [hB]
  exact (layerMovingNegativeTilt_eq_roundTilt hε J D₀ Y₁ Y₂ Yᵣ Rin hA p).symm

/-- The radial derivative used in the exact layer equation is the
normalized speed of the actual corrected height. -/
theorem layer_actual_corrected_height_hasDerivAt {ε : ℝ} (hε : ε ≠ 0)
    (c₀ : ℝ) {Q : Lift → ℝ} {H : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    (P d : ℕ) (χ : ℝ → ℝ) (e : Lift → ℝ)
    (hQ : ContDiff ℝ ∞ Q) (hH : ContDiff ℝ ∞ H)
    (hg : ContDiff ℝ ∞ (layerActualMotionCorrection P d χ e)) (p : Lift) :
    let B := layerActualCorrectedHeight ε c₀ Q H P d χ e
    let dB := -fderiv ℝ B p ((1, 0), 0) / ε ^ 2
    HasDerivAt (fun t ↦ B ((t, p.1.2), p.2)) (-(ε ^ 2) * dB) p.1.1 := by
  intro B dB
  have hB : ContDiff ℝ ∞ B := by
    dsimp only [B, layerActualCorrectedHeight]
    have hQ' : ContDiff ℝ ∞ (fun z : Lift ↦ Q ((-ε * z.1.1, z.1.2), z.2)) :=
      hQ.comp (((contDiff_const.mul contDiff_fst.fst).prodMk contDiff_fst.snd).prodMk contDiff_snd)
    have hH' : ContDiff ℝ ∞ (fun z : Lift ↦ H (z.1.2, z.2)) :=
      hH.comp (contDiff_fst.snd.prodMk contDiff_snd)
    exact ((contDiff_const.add (contDiff_const.mul
      ((contDiff_fst.fst.neg.add hQ').add contDiff_const))).add
        (contDiff_const.mul hH')).sub (contDiff_const.mul hg)
  have hline : HasDerivAt (fun t : ℝ ↦ ((t, p.1.2), p.2)) (((1, 0), 0) : Lift) p.1.1 :=
    ((hasDerivAt_id' p.1.1).prodMk (hasDerivAt_const p.1.1 p.1.2)).prodMk
      (hasDerivAt_const p.1.1 p.2)
  have h := (hB.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq p.1.1 hline
    (Prod.ext (Prod.ext rfl rfl) rfl)
  have hd : -(ε ^ 2) * dB = fderiv ℝ B p ((1, 0), 0) := by
    dsimp only [dB]
    field_simp [hε]
  rw [hd]
  exact h

/-- On a compact chart window the actual outgoing primitive has a common
threshold and uniform scaled jets along every displacement segment of
the logarithmic slab. -/
theorem exists_layer_actual_outgoing_primitive_segment_jets {N Λ : ℕ}
    {lam : ℝ × ℝ → ℝ} (hN : 2457600 ≤ N) (hΛ : 0 < Λ) (hlam : ContDiff ℝ ∞ lam)
    (hrange : ∀ y, lam y ∈ Icc (0 : ℝ) 1) {L R : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R)
    {Y Θ : Set (ℝ × ℝ)} (hY : IsCompact Y) (hΘ : IsCompact Θ) :
    ∃ η > 0, ∀ n : ℕ, ∃ C ≥ 0, ∀ ε ∈ Ioc (0 : ℝ) η, ∀ p : Lift,
      p.1.1 ∈ Icc (-L * Real.log ε⁻¹) R → p.1.2 ∈ Y → p.2 ∈ Θ →
      ∀ t ∈ Icc (0 : ℝ) 1,
      let z := ((t * (-ε * p.1.1), p.1.2), p.2)
      ContDiffAt ℝ ∞ (layerActualOutgoingPrimitive N Λ lam ε) z ∧
        LayerMovingJetLE n z (layerActualOutgoingPrimitive N Λ lam ε) C := by
  let K := (1 + L + R) * Real.exp 1
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let S := (Icc (-K) K ×ˢ Y) ×ˢ Θ
  have hS : IsCompact S := (isCompact_Icc.prod hY).prod hΘ
  obtain ⟨η, hη, h⟩ := exists_bound_iteratedFDeriv_layerActualOutgoingPrimitive hN hΛ hlam hrange hS
  refine ⟨min η 1, lt_min hη zero_lt_one, fun n ↦ ?_⟩
  have hb (j : ℕ) : ∃ C ≥ 0, ∀ ε ∈ Ioc (0 : ℝ) η, ∀ p ∈ S,
      ContDiffAt ℝ ∞ (layerActualOutgoingPrimitive N Λ lam ε) p ∧
        ‖iteratedFDeriv ℝ j (layerActualOutgoingPrimitive N Λ lam ε) p‖ ≤ C := h j
  choose C hC hbound using hb
  refine ⟨∑ j ∈ Finset.range (n + 1), C j, Finset.sum_nonneg (fun j _ ↦ hC j), ?_⟩
  intro ε he p hp hy ht t hts z
  have he₁ : ε ≤ 1 := he.2.trans (min_le_right _ _)
  have hel : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg ((one_le_inv₀ he.1).2 he₁)
  have hr : |p.1.1| ≤ L * Real.log ε⁻¹ + R := by
    apply abs_le.mpr
    constructor <;> linarith only [hp.1, hp.2, hR, mul_nonneg hL hel]
  have hp₁ : ε * (1 + |p.1.1|) ≤ K := by
    simpa only [pow_one, Nat.factorial_one, Nat.cast_one, one_mul, K] using
      layerMoving_epsilon_radial_weight_le he.1 he₁ hL hR hr 1
  have hm : |t * (-ε * p.1.1)| ≤ K := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos he.1, abs_of_nonneg hts.1]
    calc
      _ ≤ ε * |p.1.1| := mul_le_of_le_one_left (mul_nonneg he.1.le (abs_nonneg _)) hts.2
      _ ≤ ε * (1 + |p.1.1|) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) he.1.le
      _ ≤ K := hp₁
  have hz : z ∈ S := ⟨⟨abs_le.mp hm, hy⟩, ht⟩
  have heη : ε ∈ Ioc (0 : ℝ) η := ⟨he.1, he.2.trans (min_le_left _ _)⟩
  refine ⟨(hbound 0 ε heη z hz).1, fun j hj ↦ ?_⟩
  exact ((hbound j ε heη z hz).2).trans
    (Finset.single_le_sum (f := C) (fun k _ ↦ hC k)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

end ActualHeight

end NLW
