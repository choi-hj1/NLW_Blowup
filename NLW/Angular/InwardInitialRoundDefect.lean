module

public import NLW.Angular.InwardMeanError
public import NLW.Angular.SphericalLayerEquation
public import NLW.Angular.InwardSphereExterior

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Curvature in the corrected initial inward sign calculation -/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Plane" => ℝ × ℝ
local notation "Phase" => Plane × Plane

/-- The linear part of the phase translation in the initial packet chart,
scaled so the lifted directions are obtained by multiplication by epsilon. -/
noncomputable def inwardInitialPhaseLift (ε : ℝ) (N Λ : ℕ) : Plane →L[ℝ] Phase :=
  (ε⁻¹ • ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (angularX N Λ) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (angularY N Λ))).prod
    (ContinuousLinearMap.id ℝ Plane)

/-- Multiplication by epsilon gives the lifted derivative at fixed original phase. -/
theorem inwardInitialPhaseLift_smul {ε : ℝ} (hε : ε ≠ 0) (N Λ : ℕ) (y : Plane) :
    ε • inwardInitialPhaseLift ε N Λ y =
      (y.1 • angularX N Λ + y.2 • angularY N Λ, ε • y) := by
  change (ε • (ε⁻¹ • (y.1 • angularX N Λ + y.2 • angularY N Λ)), ε • y) = _
  rw [smul_inv_smul₀ hε]

/-- The normalized square removed by the radial part of the cometric. -/
@[expose] noncomputable def inwardInitialRadialSquare (ε c : ℝ) (N Λ : ℕ)
    (R : ℝ × Phase → ℝ) (Q : Phase → ℝ) (z : Phase) : ℝ :=
  let Y := ε • inwardInitialPhaseLift ε N Λ z.2
  (fderiv ℝ Q z Y + ε * fderiv ℝ (inwardInitialCorrector ε c N Λ R Q) z Y) ^ 2

/-- The curvature correction to the normalized tilt on the actual cubic graph. -/
theorem inward_initial_round_tilt_sub_flat_div_sq {ε c J : ℝ} (hε : ε ≠ 0)
    {N Λ : ℕ} {R : ℝ × Phase → ℝ} {Q : Phase → ℝ}
    (hQ : ContDiff ℝ ∞ Q) (hH : ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q))
    (z : Phase) :
    inwardInitialRoundTilt J ε c N Λ R Q z / ε ^ 2 -
      inwardInitialRoundTilt 0 ε c N Λ R Q z / ε ^ 2 =
      -(1 / (4 * J ^ 2)) * inwardInitialRadialSquare ε c N Λ R Q z := by
  let Y := (z.2.1 • angularX N Λ + z.2.2 • angularY N Λ, ε • z.2)
  have h := ((((hQ.differentiable (by simp) z).hasFDerivAt.add_const c).const_mul
    (ε ^ 2)).const_add 1).add ((hH.differentiable (by simp) z).hasFDerivAt.const_mul (ε ^ 3))
  have hd : fderiv ℝ (inwardInitialHeight ε c N Λ R Q) z Y =
      ε ^ 2 * fderiv ℝ Q z Y +
        ε ^ 3 * fderiv ℝ (inwardInitialCorrector ε c N Λ R Q) z Y := by
    change HasFDerivAt (inwardInitialHeight ε c N Λ R Q) _ z at h
    rw [h.fderiv]
    rfl
  unfold inwardInitialRoundTilt inwardRoundTilt inwardInitialRadialSquare
  dsimp only
  rw [inwardInitialPhaseLift_smul hε]
  change _ - _ = -(1 / (4 * J ^ 2)) * _
  simp only [zero_pow (by decide : 2 ≠ 0), inv_zero, zero_mul, sub_zero]
  rw [show fderiv ℝ (inwardInitialHeight ε c N Λ R Q) z
      (z.2.1 • angularX N Λ + z.2.2 • angularY N Λ, ε • z.2) = _ from hd]
  simp only [div_eq_mul_inv, mul_inv_rev]
  field_simp [hε]
  ring

/-- After translating the phases, the round initial pairing is the scaled
intrinsic pairing at the corresponding packet-chart point. -/
theorem inward_initial_round_pairing_eq_intrinsic {ε c J : ℝ} (hε : ε ≠ 0)
    {N Λ : ℕ} {R : ℝ × Phase → ℝ} {Q : Phase → ℝ}
    (hR : ContDiff ℝ ∞ R) (hQ : ContDiff ℝ ∞ Q)
    (hH : ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q))
    (p s : UnitSphere) (hJ : 0 < J) (hs : J * dist s p < J) (θ : Plane) :
    let y := frameProjection p (J • (s : Space))
    let B := inwardInitialHeight ε c N Λ R Q
    let U := fun z => R (B z, z)
    let T := inwardInitialPhaseLift ε N Λ
    let A := fun w : UnitSphere => T (frameProjection p (J • (w : Space))) + ((θ, y) - T y)
    inwardRoundPairing J B U (θ, y)
      (angularX N Λ, ε • (1, 0)) (angularY N Λ, ε • (0, 1))
      (y.1 • angularX N Λ + y.2 • angularY N Λ, ε • y) =
      ε ^ 2 * (J ^ 2)⁻¹ * (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
        sphereAngularDerivative i j (fun w => B (A w)) s *
        sphereAngularDerivative i j (fun w => U (A w)) s := by
  intro y B U T A
  have hB : ContDiff ℝ ∞ B := (contDiff_const.add (contDiff_const.mul
    (hQ.add contDiff_const))).add (contDiff_const.mul hH)
  have hU : ContDiff ℝ ∞ U := hR.comp (hB.prodMk contDiff_id)
  have hp := inwardRoundPairing_lift_eq_scaled_sphereAngularDerivative hB hU p s hJ hs
    (θ, y) T ε
  change inwardRoundPairing J B U (θ, y) (ε • T (1, 0)) (ε • T (0, 1)) (ε • T y) = _ at hp
  simpa only [T, inwardInitialPhaseLift_smul hε, one_smul, zero_smul, zero_add, add_zero] using hp

/-- The slow Euler derivative of the radial flux includes the derivative
of the radial direction itself. The remaining drift has coefficient one. -/
theorem inward_initial_radial_flux_variable_eq {V₁ V₂ : Plane → ℝ}
    (h₁ : Differentiable ℝ V₁) (h₂ : Differentiable ℝ V₂) (y : Plane) :
    let V := fun x : Plane => x.1 * V₁ x + x.2 * V₂ x
    fderiv ℝ V y y + V y =
      y.1 * (fderiv ℝ V₁ y y + 2 * V₁ y) + y.2 * (fderiv ℝ V₂ y y + 2 * V₂ y) := by
  intro V
  have hd := ((hasFDerivAt_fst (𝕜 := ℝ) (p := y)).mul (h₁ y).hasFDerivAt).add
    ((hasFDerivAt_snd (𝕜 := ℝ) (p := y)).mul (h₂ y).hasFDerivAt)
  change HasFDerivAt V _ y at hd
  rw [hd.fderiv]
  change y.1 * fderiv ℝ V₁ y y + V₁ y * y.1 +
    (y.2 * fderiv ℝ V₂ y y + V₂ y * y.2) + (y.1 * V₁ y + y.2 * V₂ y) = _
  ring

private theorem mean_tilt_sub_flat {R : ℝ × Phase → ℝ} {Q : Phase → ℝ}
    {J ε c : ℝ} {N Λ : ℕ}
    (hε : ε ≠ 0) (hR : Continuous R) (hQ : ContDiff ℝ ∞ Q)
    (hH : ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q))
    (hU : ∀ z, R (inwardInitialHeight ε c N Λ R Q z, z) ≠ 0) (y : Plane) :
    (ε ^ 2)⁻¹ * angularMean (fun θ => inwardInitialRoundTilt J ε c N Λ R Q (θ, y)) -
      (ε ^ 2)⁻¹ * angularMean (fun θ => inwardInitialRoundTilt 0 ε c N Λ R Q (θ, y)) =
      -(1 / (4 * J ^ 2)) * angularMean (fun θ => inwardInitialRadialSquare ε c N Λ R Q (θ, y)) := by
  have hB : ContDiff ℝ ∞ (inwardInitialHeight ε c N Λ R Q) :=
    (contDiff_const.add (contDiff_const.mul (hQ.add contDiff_const))).add
      (contDiff_const.mul hH)
  have htilt (J' : ℝ) : Continuous (fun θ : Plane => inwardInitialRoundTilt J' ε c N Λ R Q (θ, y)) := by
    have hd (v : Phase) := (contDiff_inwardTraceDirectional hB v).continuous.comp
      (continuous_id.prodMk continuous_const : Continuous (fun θ : Plane => (θ, y)))
    have hvel : Continuous (fun θ : Plane =>
        R (inwardInitialHeight ε c N Λ R Q (θ, y), (θ, y))) :=
      (hR.comp (hB.continuous.prodMk continuous_id)).comp
        (continuous_id.prodMk continuous_const)
    unfold inwardInitialRoundTilt inwardRoundTilt
    dsimp only
    exact (((hB.continuous.comp (continuous_id.prodMk continuous_const)).sub
      (continuous_const.div hvel (fun θ => hU (θ, y)))).sub ((hd _).div_const _)).add
      (((((hd _).pow 2).add ((hd _).pow 2)).sub
        (continuous_const.mul ((hd _).pow 2))).div_const _)
  have ht : (fun θ => (ε ^ 2)⁻¹ * inwardInitialRoundTilt J ε c N Λ R Q (θ, y) -
      (ε ^ 2)⁻¹ * inwardInitialRoundTilt 0 ε c N Λ R Q (θ, y)) =
      fun θ => -(1 / (4 * J ^ 2)) * inwardInitialRadialSquare ε c N Λ R Q (θ, y) := by
    funext θ
    simpa only [div_eq_mul_inv, mul_comm (ε ^ 2)⁻¹] using
      inward_initial_round_tilt_sub_flat_div_sq (J := J) hε hQ hH (θ, y)
  have ht' := congrArg angularMean ht
  rw [angularMean_sub (f := fun θ => (ε ^ 2)⁻¹ * inwardInitialRoundTilt J ε c N Λ R Q (θ, y))
    (g := fun θ => (ε ^ 2)⁻¹ * inwardInitialRoundTilt 0 ε c N Λ R Q (θ, y))
    (continuous_const.mul (htilt J)) (continuous_const.mul (htilt 0)),
    angularMean_const_mul, angularMean_const_mul, angularMean_const_mul] at ht'
  exact ht'

/-- Round versus flat graph-mean error. The exact graph identity combines
the Hessian, flux and residual corrections into the slow radial Laplacian
of the actual displaced potential and the mean of the radial square. -/
theorem inward_initial_graph_mean_error_sub_flat_eq
    {G R : ℝ × Phase → ℝ} {Q : Phase → ℝ} {J ε c ℓ : ℝ} {N Λ : ℕ}
    (hε : ε ≠ 0) (hG : ContDiff ℝ ∞ G) (hR : ContDiff ℝ 1 R) (hQ : ContDiff ℝ ∞ Q)
    (hH : ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q))
    (hGR : ∀ z, R z = 2 * fderiv ℝ G z (1, 0))
    (hQp : InwardPhasePeriodic Q)
    (hRp : ∀ κ, InwardPhasePeriodic (fun z => R (κ, z)))
    (hGp : ∀ κ, InwardPhasePeriodic (fun z => G (κ, z)))
    (hU : ∀ z, R (inwardInitialHeight ε c N Λ R Q z, z) ≠ 0) :
    let P := fun y => angularMean (fun θ =>
      G (inwardInitialHeight ε c N Λ R Q (θ, y), (θ, y)))
    (fun y => inwardInitialGraphMeanError J ε c ℓ N Λ G R Q y -
      inwardInitialGraphMeanError 0 ε c ℓ N Λ G R Q y) =
      fun y => (1 / (4 * J ^ 2)) * (2 * (graphSecond P y y + 2 * fderiv ℝ P y y) / ε ^ 2 -
        angularMean (fun θ => inwardInitialRadialSquare ε c N Λ R Q (θ, y))) := by
  intro P
  funext y
  have ht' := mean_tilt_sub_flat (J := J) hε hR.continuous hQ hH hU y
  have hm (J' : ℝ) := inward_initial_round_mean_eq (J := J') (ℓ := ℓ)
    hε (hG.of_le (by simp)) hR (hQ.of_le (by simp)) (hH.of_le (by simp))
    hGR hQp (inwardInitialCorrector_periodic ε c N Λ R Q) hRp hGp y (fun θ => hU (θ, y))
  have hj := hm J
  have h0 := hm 0
  simp only [inwardInitialGamma, neg_neg, inwardRoundLaplacian, zero_pow (by decide : 2 ≠ 0),
    inv_zero, zero_mul, sub_zero, one_mul, div_eq_mul_inv, mul_inv_rev] at hj h0 ⊢
  linear_combination (norm := ring) h0 - hj + ht'

private def jet {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (n : ℕ) (x : X) (f : X → F) (M : ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ k ≤ n, ‖iteratedFDeriv ℝ k f x‖ ≤ M

private theorem jet.mono {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {x : X} {f : X → F} {M K : ℝ}
    (hf : jet n x f M) (h : M ≤ K) : jet n x f K :=
  ⟨hf.1, fun k hk => (hf.2 k hk).trans h⟩

private theorem jet.add {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {x : X} {f g : X → F} {M K : ℝ}
    (hf : jet n x f M) (hg : jet n x g K) : jet n x (fun y => f y + g y) (M + K) := by
  refine ⟨hf.1.add hg.1, fun k hk => ?_⟩
  rw [fun_iteratedFDeriv_add (hf.1.of_le (by simp)) (hg.1.of_le (by simp))]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 k hk) (hg.2 k hk))

private theorem jet.sub {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {x : X} {f g : X → ℝ} {M K : ℝ}
    (hf : jet n x f M) (hg : jet n x g K) : jet n x (fun y => f y - g y) (M + K) := by
  refine ⟨hf.1.sub hg.1, fun k hk => ?_⟩
  rw [fun_iteratedFDeriv_sub (hf.1.of_le (by simp)) (hg.1.of_le (by simp))]
  exact (norm_sub_le _ _).trans (add_le_add (hf.2 k hk) (hg.2 k hk))

private theorem jet.scale {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {x : X} {f : X → ℝ} {M : ℝ} (hf : jet n x f M) (a : ℝ) :
    jet n x (fun y => a * f y) (|a| * M) := by
  refine ⟨contDiff_const.mul hf.1, fun k hk => ?_⟩
  change ‖iteratedFDeriv ℝ k (fun y => a • f y) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (hf.1.contDiffAt.of_le (by simp)), norm_smul,
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hf.2 k hk) (abs_nonneg _)

private theorem jet.derivative {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {x : X} {f : X → F} {M : ℝ}
    (hf : jet (n + 1) x f M) : jet n x (fderiv ℝ f) M :=
  ⟨hf.1.fderiv_right (by simp), fun k hk => by
    rw [norm_iteratedFDeriv_fderiv]
    exact hf.2 (k + 1) (Nat.succ_le_succ hk)⟩

private theorem jet.linear {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {x : X} {L : X →L[ℝ] F} {M : ℝ}
    (hL : ‖L‖ ≤ M) (hx : ‖L x‖ ≤ M) : jet n x L M := by
  refine ⟨L.contDiff, fun k _ => ?_⟩
  cases k with
  | zero => simpa only [norm_iteratedFDeriv_zero] using hx
  | succ k =>
    rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ L = fun _ => L from funext fun _ => L.fderiv]
    cases k with
    | zero => simpa only [norm_iteratedFDeriv_zero] using hL
    | succ k => simpa only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero] using
        (norm_nonneg L).trans hL

private theorem jet.slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {θ x : Plane} {f : Phase → F} {M : ℝ} (hf : jet n (θ, x) f M) :
    jet n x (fun y => f (θ, y)) M := by
  let L := ContinuousLinearMap.inr ℝ Plane Plane
  let g : Phase → F := fun z => f ((θ, 0) + z)
  have hg : ContDiff ℝ ∞ g := hf.1.comp ((contDiff_const (c := (θ, 0))).add contDiff_id)
  have he : (fun y => f (θ, y)) = g ∘ L := by
    funext y
    change f (θ, y) = f (θ + 0, 0 + y)
    rw [add_zero, zero_add]
  refine ⟨hf.1.comp (contDiff_const.prodMk contDiff_id), fun k hk => ?_⟩
  rw [he, L.iteratedFDeriv_comp_right hg x (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [iteratedFDeriv_comp_add_left k (θ, 0) (L x)]
  refine (mul_le_mul_of_nonneg_left (Finset.prod_le_one₀ (fun _ _ => norm_nonneg L)
    (fun _ _ => ContinuousLinearMap.norm_inr_le_one ℝ Plane Plane)) (norm_nonneg _)).trans ?_
  rw [mul_one]
  simpa only [L, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] using hf.2 k hk

private theorem leibniz_le {n k : ℕ} (hk : k ≤ n) {M K : ℝ} (hM : 0 ≤ M) (hK : 0 ≤ K)
    {a b : ℕ → ℝ} (ha : ∀ i ≤ n, a i ≤ M) (hb : ∀ i ≤ n, b i ≤ K)
    (hb₀ : ∀ i, 0 ≤ b i) :
    (∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * a i * b (k - i)) ≤
      (2 : ℝ) ^ n * (M * K) := by
  calc
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (M * K) := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (ha i ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hk))
          (hb _ ((Nat.sub_le _ _).trans hk)) (hb₀ _) hM) (Nat.cast_nonneg _)
    _ = 2 ^ k * (M * K) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (mul_nonneg hM hK)

private theorem jet.eval {X E F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {x : X} {f : X → E →L[ℝ] F} {g : X → E} {M K : ℝ}
    (hf : jet n x f M) (hg : jet n x g K) :
    jet n x (fun y => f y (g y)) ((2 : ℝ) ^ n * (M * K)) :=
  ⟨hf.1.clm_apply hg.1, fun k hk =>
    (norm_iteratedFDeriv_clm_apply hf.1 hg.1 x (by simp)).trans
      (leibniz_le hk ((norm_nonneg _).trans (hf.2 0 (Nat.zero_le _)))
        ((norm_nonneg _).trans (hg.2 0 (Nat.zero_le _))) hf.2 hg.2 (fun _ => norm_nonneg _))⟩

private theorem jet.mul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {x : X} {f g : X → ℝ} {M K : ℝ}
    (hf : jet n x f M) (hg : jet n x g K) :
    jet n x (fun y => f y * g y) ((2 : ℝ) ^ n * (M * K)) :=
  ⟨hf.1.mul hg.1, fun k hk =>
    (norm_iteratedFDeriv_mul_le hf.1 hg.1 x (by simp)).trans
      (leibniz_le hk ((norm_nonneg _).trans (hf.2 0 (Nat.zero_le _)))
        ((norm_nonneg _).trans (hg.2 0 (Nat.zero_le _))) hf.2 hg.2 (fun _ => norm_nonneg _))⟩

private theorem jet.mean {n : ℕ} {x : Plane} {f : Phase → ℝ} {M : ℝ}
    (hf : ContDiff ℝ ∞ f) (hb : ∀ θ : Plane, jet n x (fun y => f (θ, y)) M) :
    jet n x (fun y => angularMean (fun θ => f (θ, y))) M :=
  ⟨contDiff_inward_angularMean hf, fun k hk =>
    norm_iteratedFDeriv_angularMean_slices_le hf k x (fun a b _ _ => (hb (a, b)).2 k hk)⟩

private theorem graphSecond_eq_fderiv_fderiv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (x a : X) :
    graphSecond f x a = fderiv ℝ (fderiv ℝ f) x a a := by
  unfold graphSecond
  rw [fderiv_clm_apply ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x)
    (differentiableAt_const a), fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add]
  rfl

/-- Centering the normalized initial tilt preserves the exact curvature
coefficient and centers its radial square. -/
theorem inward_initial_centered_tilt_sub_flat_eq
    {R : ℝ × Phase → ℝ} {Q : Phase → ℝ} {J ε c : ℝ} {N Λ : ℕ}
    (hε : ε ≠ 0) (hR : Continuous R) (hQ : ContDiff ℝ ∞ Q)
    (hH : ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q))
    (hU : ∀ z, R (inwardInitialHeight ε c N Λ R Q z, z) ≠ 0) (θ : Plane) :
    (fun y => (inwardInitialRoundTilt J ε c N Λ R Q (θ, y) / ε ^ 2 +
      inwardInitialGamma J ε c N Λ R Q y) -
      (inwardInitialRoundTilt 0 ε c N Λ R Q (θ, y) / ε ^ 2 +
      inwardInitialGamma 0 ε c N Λ R Q y)) =
    fun y => -(1 / (4 * J ^ 2)) * (inwardInitialRadialSquare ε c N Λ R Q (θ, y) -
      angularMean (fun α => inwardInitialRadialSquare ε c N Λ R Q (α, y))) := by
  funext y
  have ht := inward_initial_round_tilt_sub_flat_div_sq (J := J) hε hQ hH (θ, y)
  have hm := mean_tilt_sub_flat (J := J) hε hR hQ hH hU y
  simp only [inwardInitialGamma, div_eq_mul_inv] at ht ⊢
  linear_combination (norm := ring) ht - hm

private theorem radial_square_jet {ε c : ℝ} {N Λ n : ℕ} {R : ℝ × Phase → ℝ}
    {Q : Phase → ℝ} {x θ : Plane} {M : ℝ} (he : |ε| ≤ 1)
    (hQ : jet (n + 1) (θ, x) Q M)
    (hH : jet (n + 1) (θ, x) (inwardInitialCorrector ε c N Λ R Q) M)
    (hY : jet n x (ε • inwardInitialPhaseLift ε N Λ) M) :
    jet n x (fun y => inwardInitialRadialSquare ε c N Λ R Q (θ, y))
      (2 ^ n * ((2 * (2 ^ n * (M * M))) * (2 * (2 ^ n * (M * M))))) := by
  have hq := hQ.derivative.slice.eval hY
  have hh := hH.derivative.slice.eval hY
  have hK : 0 ≤ (2 : ℝ) ^ n * (M * M) :=
    mul_nonneg (by positivity) (mul_self_nonneg _)
  have hh' := (hh.scale ε).mono (mul_le_of_le_one_left hK he)
  have h := hq.add hh'
  simpa only [inwardInitialRadialSquare, smul_apply, pow_two, two_mul] using h.mul h

private theorem radial_lap_jet {P : Plane → ℝ} {n : ℕ} {x : Plane} {M : ℝ}
    (hP : jet (n + 2) x P M) (hy : jet n x (ContinuousLinearMap.id ℝ Plane) M) :
    jet n x (fun y => graphSecond P y y + 2 * fderiv ℝ P y y)
      (2 ^ n * ((2 ^ n * (M * M)) * M) + 2 * (2 ^ n * (M * M))) := by
  have h₁ : jet n x (fderiv ℝ P) M :=
    ⟨hP.derivative.1, fun k hk => hP.derivative.2 k (hk.trans (Nat.le_succ _))⟩
  have hh := (hP.derivative.derivative.eval hy).eval hy
  have hd := (h₁.eval hy).scale 2
  simpa only [graphSecond_eq_fderiv_fderiv hP.1, ContinuousLinearMap.id_apply,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)] using hh.add hd

/-- Slow curvature bounds in a packet chart from the joint jets of the
quadratic height, its actual cubic corrector, and the displaced potential.
The chart size and the two lifted direction bounds can share the same budget. -/
theorem norm_iteratedFDeriv_inward_initial_curvature_le
    {G R : ℝ × Phase → ℝ} {Q : Phase → ℝ} {J ε c ℓ M : ℝ} {N Λ n : ℕ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hM : 1 ≤ M)
    (hG : ContDiff ℝ ∞ G) (hR : ContDiff ℝ 1 R) (hQ : ContDiff ℝ ∞ Q)
    (hH : ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q))
    (hGR : ∀ z, R z = 2 * fderiv ℝ G z (1, 0)) (hQp : InwardPhasePeriodic Q)
    (hRp : ∀ κ, InwardPhasePeriodic (fun z => R (κ, z)))
    (hGp : ∀ κ, InwardPhasePeriodic (fun z => G (κ, z)))
    (hU : ∀ z, R (inwardInitialHeight ε c N Λ R Q z, z) ≠ 0) (x : Plane)
    (hx : ‖x‖ ≤ M) (hY : ‖ε • inwardInitialPhaseLift ε N Λ‖ ≤ M)
    (hYx : ‖(ε • inwardInitialPhaseLift ε N Λ) x‖ ≤ M)
    (hQj : ∀ θ : Plane, ∀ k ≤ n + 1, ‖iteratedFDeriv ℝ k Q (θ, x)‖ ≤ M)
    (hHj : ∀ θ : Plane, ∀ k ≤ n + 1, ‖iteratedFDeriv ℝ k
      (inwardInitialCorrector ε c N Λ R Q) (θ, x)‖ ≤ M)
    (hGj : ∀ θ : Plane, ∀ k ≤ n + 2, ‖iteratedFDeriv ℝ k (fun y =>
      G (inwardInitialHeight ε c N Λ R Q (θ, y), (θ, y))) x‖ ≤ M) :
    let C := (8 * (2 : ℝ) ^ (3 * n) + 2 * (2 : ℝ) ^ (2 * n) + 4 * (2 : ℝ) ^ n)
    let K := (1 / (4 * J ^ 2)) * (C * M ^ 4 * (ε ^ 2)⁻¹)
    (∀ θ : Plane, ‖iteratedFDeriv ℝ n (fun y =>
      (inwardInitialRoundTilt J ε c N Λ R Q (θ, y) / ε ^ 2 +
        inwardInitialGamma J ε c N Λ R Q y) -
      (inwardInitialRoundTilt 0 ε c N Λ R Q (θ, y) / ε ^ 2 +
        inwardInitialGamma 0 ε c N Λ R Q y)) x‖ ≤ K) ∧
    ‖iteratedFDeriv ℝ n (fun y => inwardInitialGraphMeanError J ε c ℓ N Λ G R Q y -
      inwardInitialGraphMeanError 0 ε c ℓ N Λ G R Q y) x‖ ≤ K := by
  intro C K
  let S := inwardInitialRadialSquare ε c N Λ R Q
  let F : Phase → ℝ := fun z => G (inwardInitialHeight ε c N Λ R Q z, z)
  have hB : ContDiff ℝ ∞ (inwardInitialHeight ε c N Λ R Q) :=
    (contDiff_const.add (contDiff_const.mul (hQ.add contDiff_const))).add (contDiff_const.mul hH)
  have hF : ContDiff ℝ ∞ F := hG.comp (hB.prodMk contDiff_id)
  have hS : ContDiff ℝ ∞ S := by
    have hL := (ε • inwardInitialPhaseLift ε N Λ).contDiff.comp
      (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : Phase → Plane))
    exact (((hQ.fderiv_right (m := ∞) (by simp)).clm_apply hL).add
      (contDiff_const.mul ((hH.fderiv_right (m := ∞) (by simp)).clm_apply hL))).pow 2
  let B : ℝ := 2 ^ n
  have hB₀ : 0 ≤ B := by positivity
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hSj (θ : Plane) : jet n x (fun y => S (θ, y)) (4 * B ^ 3 * M ^ 4) := by
    have h := radial_square_jet (by rwa [abs_of_pos hε]) ⟨hQ, hQj θ⟩ ⟨hH, hHj θ⟩
      (jet.linear hY hYx)
    convert h using 1
    ring
  have hSm := jet.mean hS hSj
  have hP := jet.mean hF (fun θ => ⟨hF.comp (contDiff_const.prodMk contDiff_id), hGj θ⟩)
  have hId : jet n x (ContinuousLinearMap.id ℝ Plane) M :=
    jet.linear (ContinuousLinearMap.norm_id_le.trans hM) hx
  have hL := radial_lap_jet hP hId
  have hw : 0 ≤ 1 / (4 * J ^ 2) := by positivity
  have hi : 1 ≤ (ε ^ 2)⁻¹ := by
    exact (one_le_inv₀ (pow_pos hε 2)).2 (pow_le_one₀ hε.le hε₁)
  have hM₂ : M ^ 2 ≤ M ^ 4 := pow_le_pow_right₀ hM (by decide)
  have hM₃ : M ^ 3 ≤ M ^ 4 := pow_le_pow_right₀ hM (by decide)
  have hC : C = 8 * B ^ 3 + 2 * B ^ 2 + 4 * B := by
    simp only [C, B, pow_mul, mul_comm 3 n, mul_comm 2 n]
  constructor
  · intro θ
    rw [inward_initial_centered_tilt_sub_flat_eq hε.ne' hR.continuous hQ hH hU θ]
    have ht := ((hSj θ).sub hSm).scale (-(1 / (4 * J ^ 2)))
    rw [abs_neg, abs_of_nonneg hw] at ht
    refine (ht.2 n le_rfl).trans (mul_le_mul_of_nonneg_left ?_ hw)
    rw [hC]
    calc
      _ = (8 * B ^ 3) * M ^ 4 := by ring
      _ ≤ (8 * B ^ 3 + 2 * B ^ 2 + 4 * B) * M ^ 4 := by
        exact mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (by positivity) |>.trans (le_add_of_nonneg_right (by positivity)))
          (by positivity)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hi
  · rw [inward_initial_graph_mean_error_sub_flat_eq hε.ne' hG hR hQ hH hGR hQp hRp hGp hU]
    have ht := ((hL.scale (2 * (ε ^ 2)⁻¹)).sub hSm).scale (1 / (4 * J ^ 2))
    rw [abs_of_nonneg hw, abs_of_nonneg (by positivity : 0 ≤ 2 * (ε ^ 2)⁻¹)] at ht
    have heq (y : Plane) :
        2 * (graphSecond (fun x => angularMean (fun θ => F (θ, x))) y y +
          2 * fderiv ℝ (fun x => angularMean (fun θ => F (θ, x))) y y) / ε ^ 2 =
        (2 * (ε ^ 2)⁻¹) * (graphSecond (fun x => angularMean (fun θ => F (θ, x))) y y +
          2 * fderiv ℝ (fun x => angularMean (fun θ => F (θ, x))) y y) := by
      rw [div_eq_mul_inv]
      ring
    simp only [F] at heq
    simp_rw [heq]
    refine (ht.2 n le_rfl).trans (mul_le_mul_of_nonneg_left ?_ hw)
    rw [hC]
    change 2 * (ε ^ 2)⁻¹ * (B * ((B * (M * M)) * M) + 2 * (B * (M * M))) +
      4 * B ^ 3 * M ^ 4 ≤ _
    calc
      _ = (2 * B ^ 2 * M ^ 3 + 4 * B * M ^ 2) * (ε ^ 2)⁻¹ + 4 * B ^ 3 * M ^ 4 := by ring
      _ ≤ (2 * B ^ 2 * M ^ 4 + 4 * B * M ^ 4) * (ε ^ 2)⁻¹ +
          (8 * B ^ 3 * M ^ 4) * (ε ^ 2)⁻¹ := by
        apply add_le_add
        · gcongr
        · refine (le_mul_of_one_le_right (by positivity : 0 ≤ 4 * B ^ 3 * M ^ 4) hi).trans ?_
          gcongr
          norm_num
      _ = _ := by ring

/-- A fixed constant and a fixed polynomial loss are absorbed by the
rounded round radius, uniformly over all permitted rounding parameters. -/
theorem eventually_inward_initial_round_weight_mul_le_pow {ℓ C : ℝ} (hℓ : 0 < ℓ)
    (loss q : ℕ) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ α : ℝ, 0 < α →
      |1 / α - ε ^ 2 * ℓ * Real.exp (1 / ε)| ≤ 1 / 2 →
      (1 / (4 * nullSphereRadius (α * (ε ^ 2 * ℓ)) ^ 2)) *
        (C * (ε ^ loss)⁻¹) ≤ ε ^ q := by
  have hC : 0 < |C| + 1 := by positivity
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < (|C| + 1)⁻¹ :=
    nhdsWithin_le_nhds (Iio_mem_nhds (inv_pos.mpr hC))
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0), hsmall,
    eventually_inv_round_inward_radius_le_pow_after_loss hℓ (loss + 1) q]
    with ε hε hsmall hround
  intro α hα ha
  have he : 0 < ε := hε
  have hw : 0 ≤ 1 / (4 * nullSphereRadius (α * (ε ^ 2 * ℓ)) ^ 2) := by positivity
  have hc : C ≤ ε⁻¹ := (le_abs_self C).trans
    ((le_add_of_nonneg_right zero_le_one).trans ((le_inv_comm₀ hC he).2 hsmall.le))
  calc
    _ ≤ (1 / (4 * nullSphereRadius (α * (ε ^ 2 * ℓ)) ^ 2)) *
        (ε⁻¹ * (ε ^ loss)⁻¹) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc (by positivity)) hw
    _ = (ε ^ (loss + 1))⁻¹ * (1 / (4 * nullSphereRadius (α * (ε ^ 2 * ℓ)) ^ 2)) := by
      rw [pow_succ ε loss, mul_inv_rev]
      exact mul_comm _ _
    _ ≤ _ := hround α hα ha

/-- The fast part of the radial direction in phase-first coordinates. -/
@[expose] noncomputable def inwardInitialFastRadialDirection (N Λ : ℕ) : Plane →L[ℝ] Phase :=
  (ContinuousLinearMap.inl ℝ Plane Plane).comp
    ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (angularX N Λ) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (angularY N Λ))

private noncomputable def initialSlowDirection : Plane →L[ℝ] Phase :=
  ContinuousLinearMap.inr ℝ Plane Plane

/-- The fast radial direction depends linearly on the two chart coordinates. -/
theorem inwardInitialFastRadialDirection_apply (N Λ : ℕ) (y : Plane) :
    inwardInitialFastRadialDirection N Λ y = (y.1 • angularX N Λ + y.2 • angularY N Λ, 0) := rfl

private theorem initialSlowDirection_apply (y : Plane) : initialSlowDirection y = (0, y) := rfl

private theorem second_along {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f) (z b a : Phase) :
    fderiv ℝ (fun z => fderiv ℝ f z a) z b = fderiv ℝ (fderiv ℝ f) z b a := by
  rw [fderiv_clm_apply ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z)
    (differentiableAt_const a), fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add]
  rfl

/-- The radial Hessian correction before multiplication by the round
coefficient. The direction is frozen in the Hessian, then evaluated at
the slow point. -/
@[expose] noncomputable def inwardInitialNormalizedRadialHessian (ε c : ℝ) (N Λ : ℕ)
    (R : ℝ × Phase → ℝ) (Q : Phase → ℝ) (y : Plane) : ℝ :=
  let B := inwardInitialHeight ε c N Λ R Q
  let Y := ε • inwardInitialPhaseLift ε N Λ y
  (angularMean (fun θ => R (B (θ, y), (θ, y)) * graphSecond B (θ, y) Y) +
    2 * ε * angularMean (fun θ => R (B (θ, y), (θ, y)) * fderiv ℝ B (θ, y) Y)) / ε ^ 4

/-- The normalized radial Hessian has no inverse powers of epsilon once
the exact angular cancellations are used. In its mixed Hessians both
arguments are explicit linear functions of the slow position. -/
theorem inward_initial_normalized_radial_hessian_eq
    {ε c : ℝ} {N Λ : ℕ} (hε : ε ≠ 0)
    {Q : Phase → ℝ} {R : ℝ × Phase → ℝ}
    (hR : Continuous R) (hQ : ContDiff ℝ ∞ Q)
    (hH : ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q))
    (hQp : InwardPhasePeriodic Q)
    (hQm : ∀ y, angularMean (fun θ => Q (θ, y)) = 0)
    (hHm : ∀ y, angularMean (fun θ => inwardInitialCorrector ε c N Λ R Q (θ, y)) = 0)
    (y : Plane) :
    let H := inwardInitialCorrector ε c N Λ R Q
    let B := inwardInitialHeight ε c N Λ R Q
    let q := fun z => fderiv ℝ Q z (angularTime N, 0)
    let W := fun z => (R (B z, z) - 1 - ε * q z) / ε ^ 2
    let v := y.1 • angularX N Λ + y.2 • angularY N Λ
    let a : Phase := (v, 0)
    let b : Phase := (0, y)
    let Y := ε • inwardInitialPhaseLift ε N Λ y
    let K := fun z => fderiv ℝ (fderiv ℝ Q) z a a
    let D := fun z => 2 * fderiv ℝ (fderiv ℝ Q) z a b +
      ε * fderiv ℝ (fderiv ℝ Q) z b b + fderiv ℝ (fderiv ℝ H) z Y Y
    inwardInitialNormalizedRadialHessian ε c N Λ R Q y =
      angularMean (fun θ => W (θ, y) * K (θ, y) + q (θ, y) * D (θ, y)) +
      ε * angularMean (fun θ => W (θ, y) * D (θ, y)) +
      2 * angularMean (fun θ => q (θ, y) * fderiv ℝ Q (θ, y) a) +
      2 * ε * angularMean (fun θ => inwardInitialFluxTail ε c N Λ R Q v y (θ, y)) := by
  intro H B q W v a b Y K D
  simpa only [inwardInitialNormalizedRadialHessian, inwardInitialPhaseLift_smul hε, v, a, b, Y,
    K, D, graphSecond_eq_fderiv_fderiv hQ,
    graphSecond_eq_fderiv_fderiv hH, second_along hQ] using
      inward_initial_radial_hessian_div_four_eq hε hR (hQ.of_le (by simp))
        (hH.of_le (by simp)) hQp hQm hHm y v y

/-- The frozen directional divergence of the radial flux on the actual
initial graph, with its radial drift and its normalization. -/
@[expose] noncomputable def inwardInitialNormalizedRadialFlux (ε c : ℝ) (N Λ : ℕ)
    (R : ℝ × Phase → ℝ) (Q : Phase → ℝ) (y : Plane) : ℝ :=
  let B := inwardInitialHeight ε c N Λ R Q
  let Y := ε • inwardInitialPhaseLift ε N Λ y
  let V := fun x => angularMean (fun θ => R (B (θ, x), (θ, x)) * fderiv ℝ B (θ, x) Y)
  (fderiv ℝ V y y + 2 * V y) / ε ^ 3

private theorem flux_linear_direction {B U : Phase → ℝ} (hB : ContDiff ℝ ∞ B)
    (hU : Continuous U) (L : Plane →L[ℝ] Phase) (x y : Plane) :
    angularMean (fun θ => U (θ, x) * fderiv ℝ B (θ, x) (L y)) =
      y.1 * angularMean (fun θ => U (θ, x) * fderiv ℝ B (θ, x) (L (1, 0))) +
      y.2 * angularMean (fun θ => U (θ, x) * fderiv ℝ B (θ, x) (L (0, 1))) := by
  have hy : y = y.1 • ((1, 0) : Plane) + y.2 • ((0, 1) : Plane) := by
    ext <;> simp [smul_eq_mul]
  have hw (w : Plane) : Continuous (fun θ => U (θ, x) * fderiv ℝ B (θ, x) (L w)) :=
    (hU.mul (contDiff_inwardTraceDirectional hB (L w)).continuous).comp
      (continuous_id.prodMk continuous_const)
  have heq : (fun θ => U (θ, x) * fderiv ℝ B (θ, x) (L y)) =
      fun θ => y.1 * (U (θ, x) * fderiv ℝ B (θ, x) (L (1, 0))) +
        y.2 * (U (θ, x) * fderiv ℝ B (θ, x) (L (0, 1))) := by
    funext θ
    conv_lhs => rw [hy, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
    simp only [smul_eq_mul]
    ring
  rw [heq, angularMean_add
    (f := fun θ => y.1 * (U (θ, x) * fderiv ℝ B (θ, x) (L (1, 0))))
    (g := fun θ => y.2 * (U (θ, x) * fderiv ℝ B (θ, x) (L (0, 1))))
    (continuous_const.mul (hw _)) (continuous_const.mul (hw _)),
    angularMean_const_mul, angularMean_const_mul]

/-- In each fixed coordinate direction the flux has a normalized leading
part and the actual order-four trace tail. Differentiating the variable
radial direction changes the explicit divergence drift from two to one. -/
theorem inward_initial_normalized_radial_flux_eq
    {ε c : ℝ} {N Λ : ℕ} (hε : ε ≠ 0)
    {Q : Phase → ℝ} {R : ℝ × Phase → ℝ}
    (hR : ContDiff ℝ ∞ R) (hQ : ContDiff ℝ ∞ Q)
    (hH : ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q))
    (hQp : InwardPhasePeriodic Q)
    (hQm : ∀ y, angularMean (fun θ => Q (θ, y)) = 0)
    (hHm : ∀ y, angularMean (fun θ => inwardInitialCorrector ε c N Λ R Q (θ, y)) = 0)
    (y : Plane) :
    let F (v w : Plane) (x : Plane) :=
      angularMean (fun θ => fderiv ℝ Q (θ, x) (angularTime N, 0) * fderiv ℝ Q (θ, x) (v, 0)) +
      ε * angularMean (fun θ => inwardInitialFluxTail ε c N Λ R Q v w (θ, x))
    let V := fun x : Plane => x.1 * F (angularX N Λ) (1, 0) x +
      x.2 * F (angularY N Λ) (0, 1) x
    inwardInitialNormalizedRadialFlux ε c N Λ R Q y = fderiv ℝ V y y + V y := by
  intro F V
  let B := inwardInitialHeight ε c N Λ R Q
  let U := fun z => R (B z, z)
  let L := ε • inwardInitialPhaseLift ε N Λ
  let W (w : Plane) (x : Plane) := angularMean (fun θ => U (θ, x) * fderiv ℝ B (θ, x) (L w))
  have hB : ContDiff ℝ ∞ B := (contDiff_const.add (contDiff_const.mul
    (hQ.add contDiff_const))).add (contDiff_const.mul hH)
  have hU : ContDiff ℝ ∞ U := hR.comp (hB.prodMk contDiff_id)
  have hW (w : Plane) : ContDiff ℝ ∞ (W w) :=
    contDiff_inward_angularMean (hU.mul (contDiff_inwardTraceDirectional hB (L w)))
  have hlin : W y = fun x => y.1 * W (1, 0) x + y.2 * W (0, 1) x :=
    funext fun x => flux_linear_direction hB hU.continuous L x y
  have hd := (((hW (1, 0)).differentiable (by simp) y).hasFDerivAt.const_mul y.1).add
    (((hW (0, 1)).differentiable (by simp) y).hasFDerivAt.const_mul y.2)
  change HasFDerivAt (fun x => y.1 * W (1, 0) x + y.2 * W (0, 1) x) _ y at hd
  have heq : fderiv ℝ (W y) y y + 2 * W y y =
      y.1 * (fderiv ℝ (W (1, 0)) y y + 2 * W (1, 0) y) +
      y.2 * (fderiv ℝ (W (0, 1)) y y + 2 * W (0, 1) y) := by
    rw [hlin]
    have heval := congrArg (fun A : Plane →L[ℝ] ℝ => A y) hd.fderiv
    rw [heval]
    change y.1 * fderiv ℝ (W (1, 0)) y y + y.2 * fderiv ℝ (W (0, 1)) y y +
      2 * (y.1 * W (1, 0) y + y.2 * W (0, 1) y) = _
    ring
  let A (v : Plane) (x : Plane) :=
    angularMean (fun θ => fderiv ℝ Q (θ, x) (angularTime N, 0) * fderiv ℝ Q (θ, x) (v, 0))
  let D (v w : Plane) (x : Plane) := angularMean (fun θ => inwardInitialFluxTail ε c N Λ R Q v w (θ, x))
  have hA (v : Plane) : ContDiff ℝ ∞ (A v) := contDiff_inward_angularMean
    ((contDiff_inwardTraceDirectional hQ _).mul (contDiff_inwardTraceDirectional hQ _))
  have hD (v w : Plane) : ContDiff ℝ ∞ (D v w) := by
    have hq := contDiff_inwardTraceDirectional hQ (angularTime N, 0)
    have hk := contDiff_inwardTraceDirectional hQ (v, 0)
    have hs := (contDiff_inwardTraceDirectional hQ (0, w)).add
      (contDiff_inwardTraceDirectional hH (v, ε • w))
    have hw := ((hU.sub (contDiff_const (c := (1 : ℝ)))).sub
      ((contDiff_const (c := ε)).mul hq)).div_const (ε ^ 2)
    exact contDiff_inward_angularMean ((hq.mul hs).add (hw.mul (hk.add ((contDiff_const (c := ε)).mul hs))))
  have hF (v w : Plane) : ContDiff ℝ ∞ (F v w) :=
    (hA v).add (contDiff_const.mul (hD v w))
  have hnorm (v w : Plane) (hw : L w = (v, ε • w)) :
      (fderiv ℝ (W w) y y + 2 * W w y) / ε ^ 3 = fderiv ℝ (F v w) y y + 2 * F v w y := by
    have h := inward_initial_radial_flux_div_three_eq hε hR hQ hH hQp hQm hHm y v w y
    change (fderiv ℝ (fun x => angularMean (fun θ => U (θ, x) *
      fderiv ℝ B (θ, x) (v, ε • w))) y y + 2 * angularMean (fun θ =>
      U (θ, y) * fderiv ℝ B (θ, y) (v, ε • w))) / ε ^ 3 =
      fderiv ℝ (A v) y y + 2 * A v y + ε * (fderiv ℝ (D v w) y y + 2 * D v w y) at h
    have hd' := ((hA v).differentiable (by simp) y).hasFDerivAt.add
      (((hD v w).differentiable (by simp) y).hasFDerivAt.const_mul ε)
    change HasFDerivAt (F v w) _ y at hd'
    rw [hd'.fderiv]
    simp only [W, hw]
    change _ = (fderiv ℝ (A v) y y + ε * fderiv ℝ (D v w) y y) +
      2 * (A v y + ε * D v w y)
    rw [h]
    ring
  have hdir (w : Plane) : L w = (w.1 • angularX N Λ + w.2 • angularY N Λ, ε • w) :=
    inwardInitialPhaseLift_smul hε N Λ w
  have h₁ := hnorm (angularX N Λ) (1, 0) (by simpa only [one_smul, zero_smul, add_zero] using hdir (1, 0))
  have h₂ := hnorm (angularY N Λ) (0, 1) (by simpa only [one_smul, zero_smul, zero_add] using hdir (0, 1))
  change (fderiv ℝ (W y) y y + 2 * W y y) / ε ^ 3 = _
  rw [heq, add_div, mul_div_assoc, mul_div_assoc, h₁, h₂]
  exact (inward_initial_radial_flux_variable_eq ((hF _ _).differentiable (by simp))
    ((hF _ _).differentiable (by simp)) y).symm

/-- The normalized moving radial flux can also be formed before averaging,
using the radial direction at each slow point. -/
theorem inward_initial_normalized_radial_flux_eq_mean
    {ε c : ℝ} {N Λ : ℕ} (hε : ε ≠ 0)
    {Q : Phase → ℝ} {R : ℝ × Phase → ℝ}
    (hR : ContDiff ℝ ∞ R) (hQ : ContDiff ℝ ∞ Q)
    (hH : ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q))
    (hQp : InwardPhasePeriodic Q)
    (hQm : ∀ y, angularMean (fun θ => Q (θ, y)) = 0)
    (hHm : ∀ y, angularMean (fun θ => inwardInitialCorrector ε c N Λ R Q (θ, y)) = 0)
    (y : Plane) :
    let V := fun x : Plane =>
      let v := x.1 • angularX N Λ + x.2 • angularY N Λ
      angularMean (fun θ => fderiv ℝ Q (θ, x) (angularTime N, 0) * fderiv ℝ Q (θ, x) (v, 0)) +
        ε * angularMean (fun θ => inwardInitialFluxTail ε c N Λ R Q v x (θ, x))
    inwardInitialNormalizedRadialFlux ε c N Λ R Q y = fderiv ℝ V y y + V y := by
  intro V
  let B := inwardInitialHeight ε c N Λ R Q
  let U := fun z => R (B z, z)
  let L := ε • inwardInitialPhaseLift ε N Λ
  let F (v w : Plane) (x : Plane) :=
    angularMean (fun θ => fderiv ℝ Q (θ, x) (angularTime N, 0) * fderiv ℝ Q (θ, x) (v, 0)) +
      ε * angularMean (fun θ => inwardInitialFluxTail ε c N Λ R Q v w (θ, x))
  have hB : ContDiff ℝ ∞ B := (contDiff_const.add (contDiff_const.mul
    (hQ.add contDiff_const))).add (contDiff_const.mul hH)
  have hU : Continuous U := hR.continuous.comp (hB.continuous.prodMk continuous_id)
  have hdir (w : Plane) : L w = (w.1 • angularX N Λ + w.2 • angularY N Λ, ε • w) :=
    inwardInitialPhaseLift_smul hε N Λ w
  have hpoint (w v x : Plane) (hw : L w = (v, ε • w)) :
      angularMean (fun θ => U (θ, x) * fderiv ℝ B (θ, x) (L w)) = ε ^ 3 * F v w x := by
    rw [hw]
    have h := angularMean_inward_initial_flux_eq hε hR.continuous (hQ.of_le (by simp))
      (hH.of_le (by simp)) hQp (inwardInitialCorrector_periodic ε c N Λ R Q) hQm hHm x v w
    change angularMean (fun θ => U (θ, x) * fderiv ℝ B (θ, x) (v, ε • w)) =
      ε ^ 3 * angularMean (fun θ => fderiv ℝ Q (θ, x) (angularTime N, 0) * fderiv ℝ Q (θ, x) (v, 0)) +
      ε ^ 4 * angularMean (fun θ => inwardInitialFluxTail ε c N Λ R Q v w (θ, x)) at h
    rw [h]
    unfold F
    ring
  have hV : V = fun x : Plane =>
      x.1 * F (angularX N Λ) (1, 0) x + x.2 * F (angularY N Λ) (0, 1) x := by
    funext x
    let v := x.1 • angularX N Λ + x.2 • angularY N Λ
    have h := flux_linear_direction hB hU L x x
    rw [hpoint x v x (hdir x), hpoint (1, 0) (angularX N Λ) x
      (by simpa only [one_smul, zero_smul, add_zero] using hdir (1, 0)),
      hpoint (0, 1) (angularY N Λ) x
      (by simpa only [one_smul, zero_smul, zero_add] using hdir (0, 1))] at h
    change F v x x = _
    exact mul_left_cancel₀ (pow_ne_zero _ hε) (h.trans (by ring))
  rw [hV]
  exact inward_initial_normalized_radial_flux_eq hε hR hQ hH hQp hQm hHm y

private theorem jet.constant {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {x : E} {M : ℝ} {v : F}
    (hv : ‖v‖ ≤ M) : jet n x (fun _ => v) M := by
  refine ⟨contDiff_const, fun k _ => ?_⟩
  cases k with
  | zero => simpa only [norm_iteratedFDeriv_zero] using hv
  | succ k => simpa only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero] using
      (norm_nonneg v).trans hv

private theorem jet.restrict {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n m : ℕ} {x : E} {M : ℝ} {f : E → F}
    (hf : jet n x f M) (h : m ≤ n) : jet m x f M :=
  ⟨hf.1, fun k hk => hf.2 k (hk.trans h)⟩

private theorem jet.small_scale {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {x : X} {f : X → ℝ} {M a : ℝ} (hf : jet n x f M) (ha : |a| ≤ 1) :
    jet n x (fun y => a * f y) M :=
  (hf.scale a).mono (mul_le_of_le_one_left ((norm_nonneg _).trans (hf.2 0 (Nat.zero_le _))) ha)

/-- The two normalized radial mean terms have polynomial slow jet bounds.
The inputs are the joint height and corrector jets, the slow jets of the
actual second velocity coefficient, and bounds for the linear chart
directions at the chart point. -/
theorem norm_iteratedFDeriv_inward_initial_normalized_radial_le
    {ε c M : ℝ} {N Λ n : ℕ} {Q : Phase → ℝ} {R : ℝ × Phase → ℝ}
    (hε : ε ≠ 0) (he : |ε| ≤ 1) (hM : 1 ≤ M)
    (hR : ContDiff ℝ ∞ R) (hQ : ContDiff ℝ ∞ Q)
    (hH : ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q))
    (hQp : InwardPhasePeriodic Q)
    (hQm : ∀ y, angularMean (fun θ => Q (θ, y)) = 0)
    (hHm : ∀ y, angularMean (fun θ => inwardInitialCorrector ε c N Λ R Q (θ, y)) = 0)
    (x : Plane) (hx : ‖x‖ ≤ M) (hd : ‖((angularTime N, 0) : Phase)‖ ≤ M)
    (ha : ‖inwardInitialFastRadialDirection N Λ‖ ≤ M)
    (hax : ‖inwardInitialFastRadialDirection N Λ x‖ ≤ M)
    (hY : ‖ε • inwardInitialPhaseLift ε N Λ‖ ≤ M)
    (hYx : ‖(ε • inwardInitialPhaseLift ε N Λ) x‖ ≤ M)
    (hQj : ∀ θ : Plane, ∀ k ≤ n + 3, ‖iteratedFDeriv ℝ k Q (θ, x)‖ ≤ M)
    (hHj : ∀ θ : Plane, ∀ k ≤ n + 3, ‖iteratedFDeriv ℝ k
      (inwardInitialCorrector ε c N Λ R Q) (θ, x)‖ ≤ M)
    (hWj : ∀ θ : Plane, ∀ k ≤ n + 1, ‖iteratedFDeriv ℝ k (fun y =>
      (R (inwardInitialHeight ε c N Λ R Q (θ, y), (θ, y)) - 1 -
        ε * fderiv ℝ Q (θ, y) (angularTime N, 0)) / ε ^ 2) x‖ ≤ M) :
    (ContDiff ℝ ∞ (inwardInitialNormalizedRadialHessian ε c N Λ R Q) ∧
      ‖iteratedFDeriv ℝ n (inwardInitialNormalizedRadialHessian ε c N Λ R Q) x‖ ≤
        21 * ((2 : ℝ) ^ (n + 1)) ^ 4 * M ^ 5) ∧
    (ContDiff ℝ ∞ (inwardInitialNormalizedRadialFlux ε c N Λ R Q) ∧
      ‖iteratedFDeriv ℝ n (inwardInitialNormalizedRadialFlux ε c N Λ R Q) x‖ ≤
        12 * ((2 : ℝ) ^ (n + 1)) ^ 4 * M ^ 5) := by
  let H := inwardInitialCorrector ε c N Λ R Q
  let B := inwardInitialHeight ε c N Λ R Q
  let a := inwardInitialFastRadialDirection N Λ
  let b := initialSlowDirection
  let Y := ε • inwardInitialPhaseLift ε N Λ
  let q := fun z : Phase => fderiv ℝ Q z (angularTime N, 0)
  let W := fun z : Phase => (R (B z, z) - 1 - ε * q z) / ε ^ 2
  let K := fun z : Phase => fderiv ℝ (fderiv ℝ Q) z (a z.2) (a z.2)
  let D := fun z : Phase => 2 * fderiv ℝ (fderiv ℝ Q) z (a z.2) (b z.2) +
    ε * fderiv ℝ (fderiv ℝ Q) z (b z.2) (b z.2) +
    fderiv ℝ (fderiv ℝ H) z (Y z.2) (Y z.2)
  let A := fun z : Phase => fderiv ℝ Q z (a z.2)
  let S := fun z : Phase => fderiv ℝ Q z (b z.2) + fderiv ℝ H z (Y z.2)
  let T := fun z : Phase => q z * S z + W z * (A z + ε * S z)
  let P : ℝ := 2 ^ (n + 1)
  have hP : 1 ≤ P := one_le_pow₀ (by norm_num)
  have hP₀ : 0 ≤ P := zero_le_one.trans hP
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hB : ContDiff ℝ ∞ B :=
    (contDiff_const.add (contDiff_const.mul (hQ.add contDiff_const))).add (contDiff_const.mul hH)
  have hqs : ContDiff ℝ ∞ q := contDiff_inwardTraceDirectional hQ _
  have hWs : ContDiff ℝ ∞ W :=
    (((hR.comp (hB.prodMk contDiff_id)).sub contDiff_const).sub (contDiff_const.mul hqs)).div_const _
  have hLs (L : Plane →L[ℝ] Phase) : ContDiff ℝ ∞ (fun z : Phase => L z.2) :=
    L.contDiff.comp contDiff_snd
  have hQs : ContDiff ℝ ∞ (fderiv ℝ Q) := hQ.fderiv_right (by simp)
  have hHs : ContDiff ℝ ∞ (fderiv ℝ H) := hH.fderiv_right (by simp)
  have hAs : ContDiff ℝ ∞ A := hQs.clm_apply (hLs a)
  have hSs : ContDiff ℝ ∞ S := (hQs.clm_apply (hLs b)).add (hHs.clm_apply (hLs Y))
  have hKs : ContDiff ℝ ∞ K :=
    ((hQs.fderiv_right (m := ∞) (by simp)).clm_apply (hLs a)).clm_apply (hLs a)
  have hDs : ContDiff ℝ ∞ D :=
    ((contDiff_const.mul (((hQs.fderiv_right (m := ∞) (by simp)).clm_apply
      (hLs a)).clm_apply (hLs b))).add
      (contDiff_const.mul (((hQs.fderiv_right (m := ∞) (by simp)).clm_apply
        (hLs b)).clm_apply (hLs b)))).add
      (((hHs.fderiv_right (m := ∞) (by simp)).clm_apply (hLs Y)).clm_apply (hLs Y))
  have hTs : ContDiff ℝ ∞ T := (hqs.mul hSs).add (hWs.mul (hAs.add (contDiff_const.mul hSs)))
  have hae (y : Plane) : a y = (y.1 • angularX N Λ + y.2 • angularY N Λ, 0) :=
    inwardInitialFastRadialDirection_apply N Λ y
  have hYe (y : Plane) :
      Y y = (y.1 • angularX N Λ + y.2 • angularY N Λ, ε • y) :=
    inwardInitialPhaseLift_smul hε N Λ y
  have hTe (θ y : Plane) :
      inwardInitialFluxTail ε c N Λ R Q (y.1 • angularX N Λ + y.2 • angularY N Λ) y (θ, y) =
        T (θ, y) := by
    simp only [T, S, A, hae, hYe, initialSlowDirection_apply, b, W, q, B, H, inwardInitialFluxTail]
  have haj : jet (n + 1) x a M := jet.linear ha hax
  have hbj : jet (n + 1) x b M :=
    jet.linear ((ContinuousLinearMap.norm_inr_le_one ℝ Plane Plane).trans hM)
      (by change ‖initialSlowDirection x‖ ≤ M
          rw [initialSlowDirection_apply, Prod.norm_def, norm_zero,
        max_eq_right (norm_nonneg x)]
          exact hx)
  have hYj : jet (n + 1) x Y M := jet.linear hY hYx
  have hjQ (θ : Plane) : jet (n + 3) (θ, x) Q M := ⟨hQ, hQj θ⟩
  have hjH (θ : Plane) : jet (n + 3) (θ, x) H M := ⟨hH, hHj θ⟩
  have hjQ₁ (θ : Plane) : jet (n + 1) (θ, x) (fderiv ℝ Q) M :=
    (hjQ θ).derivative.restrict (Nat.le_succ _)
  have hjH₁ (θ : Plane) : jet (n + 1) (θ, x) (fderiv ℝ H) M :=
    (hjH θ).derivative.restrict (Nat.le_succ _)
  have hqj (θ : Plane) : jet (n + 1) x (fun y => q (θ, y)) (P * (M * M)) :=
    (hjQ₁ θ).slice.eval (jet.constant hd)
  have hAj (θ : Plane) : jet (n + 1) x (fun y => A (θ, y)) (P * (M * M)) :=
    (hjQ₁ θ).slice.eval haj
  have hSj (θ : Plane) : jet (n + 1) x (fun y => S (θ, y)) (2 * P * M ^ 2) := by
    convert ((hjQ₁ θ).slice.eval hbj).add ((hjH₁ θ).slice.eval hYj) using 1
    ring
  have hWj' (θ : Plane) : jet (n + 1) x (fun y => W (θ, y)) M :=
    ⟨hWs.comp (contDiff_const.prodMk contDiff_id), hWj θ⟩
  have hTj (θ : Plane) : jet (n + 1) x (fun y => T (θ, y)) (5 * P ^ 3 * M ^ 4) := by
    refine (((hqj θ).mul (hSj θ)).add
      ((hWj' θ).mul ((hAj θ).add ((hSj θ).small_scale he)))).mono ?_
    change P * ((P * (M * M)) * (2 * P * M ^ 2)) +
      P * (M * (P * (M * M) + 2 * P * M ^ 2)) ≤ _
    have h₁ : P ^ 2 ≤ P ^ 3 := pow_le_pow_right₀ hP (by decide)
    have h₂ : M ^ 3 ≤ M ^ 4 := pow_le_pow_right₀ hM (by decide)
    calc
      _ = 2 * P ^ 3 * M ^ 4 + 3 * P ^ 2 * M ^ 3 := by ring
      _ ≤ 2 * P ^ 3 * M ^ 4 + 3 * P ^ 3 * M ^ 4 := by gcongr
      _ = _ := by ring
  have hqA := jet.mean (hqs.mul hAs) (fun θ => (hqj θ).mul (hAj θ))
  have htm := jet.mean hTs hTj
  constructor
  · have hKj (θ : Plane) : jet (n + 1) x (fun y => K (θ, y)) (P ^ 2 * M ^ 3) := by
      convert (((hjQ θ).derivative.derivative.slice.eval haj).eval haj) using 1
      ring
    have hDj (θ : Plane) : jet (n + 1) x (fun y => D (θ, y)) (4 * P ^ 2 * M ^ 3) := by
      have hqa := (hjQ θ).derivative.derivative.slice.eval haj
      have hqb := (hjQ θ).derivative.derivative.slice.eval hbj
      have hhy := (hjH θ).derivative.derivative.slice.eval hYj
      have hj := (((hqa.eval hbj).scale 2).add ((hqb.eval hbj).small_scale he)).add (hhy.eval hYj)
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hj
      convert hj using 1
      ring
    have hj₁ := jet.mean ((hWs.mul hKs).add (hqs.mul hDs)) (fun θ =>
      ((hWj' θ).mul (hKj θ)).add ((hqj θ).mul (hDj θ)))
    have hj₂ := (jet.mean (hWs.mul hDs) (fun θ => (hWj' θ).mul (hDj θ))).small_scale he
    have hj₃ := hqA.scale 2
    have hj₄ := (htm.small_scale he).scale 2
    have hj := ((hj₁.add hj₂).add hj₃).add hj₄
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hj
    have heq : inwardInitialNormalizedRadialHessian ε c N Λ R Q =
        fun y => angularMean (fun θ => W (θ, y) * K (θ, y) + q (θ, y) * D (θ, y)) +
          ε * angularMean (fun θ => W (θ, y) * D (θ, y)) +
          2 * angularMean (fun θ => q (θ, y) * A (θ, y)) +
          2 * (ε * angularMean (fun θ => T (θ, y))) := by
      funext y
      rw [inward_initial_normalized_radial_hessian_eq hε hR.continuous hQ hH hQp hQm hHm y]
      dsimp only
      simp only [K, D, A, hae, b, initialSlowDirection_apply, W, B, q, Y, H, hTe, mul_assoc, smul_apply]
    rw [heq]
    refine ⟨hj.1, (hj.2 n (Nat.le_succ _)).trans ?_⟩
    change (P * (M * (P ^ 2 * M ^ 3)) + P * ((P * (M * M)) * (4 * P ^ 2 * M ^ 3))) +
      P * (M * (4 * P ^ 2 * M ^ 3)) + 2 * (P * ((P * (M * M)) * (P * (M * M)))) +
      2 * (5 * P ^ 3 * M ^ 4) ≤ _
    calc
      _ = 17 * P ^ 3 * M ^ 4 + 4 * P ^ 4 * M ^ 5 := by ring
      _ ≤ 17 * P ^ 4 * M ^ 5 + 4 * P ^ 4 * M ^ 5 := by
        apply add_le_add _ le_rfl
        exact mul_le_mul (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hP (show 3 ≤ 4 by decide)) (by norm_num))
          (pow_le_pow_right₀ hM (show 4 ≤ 5 by decide)) (by positivity) (by positivity)
      _ = _ := by ring
  · have hV := hqA.add (htm.small_scale he)
    have hxj : jet n x (ContinuousLinearMap.id ℝ Plane) M :=
      jet.linear (ContinuousLinearMap.norm_id_le.trans hM) hx
    have hj := (hV.derivative.eval hxj).add (hV.restrict (Nat.le_succ _))
    have heq : inwardInitialNormalizedRadialFlux ε c N Λ R Q =
        fun y => fderiv ℝ (fun x => angularMean (fun θ => q (θ, x) * A (θ, x)) +
          ε * angularMean (fun θ => T (θ, x))) y y +
          (angularMean (fun θ => q (θ, y) * A (θ, y)) +
            ε * angularMean (fun θ => T (θ, y))) := by
      funext y
      simpa only [q, A, hae, hTe] using
        inward_initial_normalized_radial_flux_eq_mean hε hR hQ hH hQp hQm hHm y
    rw [heq]
    refine ⟨hj.1, (hj.2 n le_rfl).trans ?_⟩
    change (2 : ℝ) ^ n * ((P * ((P * (M * M)) * (P * (M * M))) + 5 * P ^ 3 * M ^ 4) * M) +
      (P * ((P * (M * M)) * (P * (M * M))) + 5 * P ^ 3 * M ^ 4) ≤ _
    have hpow : (2 : ℝ) ^ n ≤ P := pow_le_pow_right₀ (by norm_num) (Nat.le_succ _)
    calc
      _ ≤ P * ((P * ((P * (M * M)) * (P * (M * M))) + 5 * P ^ 3 * M ^ 4) * M) +
          (P * ((P * (M * M)) * (P * (M * M))) + 5 * P ^ 3 * M ^ 4) := by gcongr
      _ = 6 * P ^ 4 * M ^ 5 + 6 * P ^ 3 * M ^ 4 := by ring
      _ ≤ 6 * P ^ 4 * M ^ 5 + 6 * P ^ 4 * M ^ 5 := by
        apply add_le_add le_rfl _
        exact mul_le_mul (mul_le_mul_of_nonneg_left
          (pow_le_pow_right₀ hP (show 3 ≤ 4 by decide)) (by norm_num))
          (pow_le_pow_right₀ hM (show 4 ≤ 5 by decide)) (by positivity) (by positivity)
      _ = _ := by ring


/-- The translated round squared slope, including the radial subtraction
in the initial tilt, is the squared intrinsic angular derivative
with the physical scale of the chart. -/
theorem inward_initial_round_slope_sq_eq_intrinsic {ε c J : ℝ} (hε : ε ≠ 0)
    {N Λ : ℕ} {R : ℝ × Phase → ℝ} {Q : Phase → ℝ}
    (hQ : ContDiff ℝ ∞ Q) (hH : ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q))
    (p s : UnitSphere) (hJ : 0 < J) (hs : J * dist s p < J) (θ : Plane) :
    let y := frameProjection p (J • (s : Space))
    let B := inwardInitialHeight ε c N Λ R Q
    let T := inwardInitialPhaseLift ε N Λ
    let A := fun w : UnitSphere => T (frameProjection p (J • (w : Space))) + ((θ, y) - T y)
    (fderiv ℝ B (θ, y) (angularX N Λ, ε • (1, 0))) ^ 2 +
      (fderiv ℝ B (θ, y) (angularY N Λ, ε • (0, 1))) ^ 2 -
      (J ^ 2)⁻¹ * (fderiv ℝ B (θ, y)
        (y.1 • angularX N Λ + y.2 • angularY N Λ, ε • y)) ^ 2 =
      ε ^ 2 * (J ^ 2)⁻¹ * (1 / 2 : ℝ) * ∑ i : Fin 3, ∑ j : Fin 3,
        (sphereAngularDerivative i j (fun w => B (A w)) s) ^ 2 := by
  intro y B T A
  have hB : ContDiff ℝ ∞ B := (contDiff_const.add (contDiff_const.mul
    (hQ.add contDiff_const))).add (contDiff_const.mul hH)
  have hp := inwardRoundPairing_lift_eq_scaled_sphereAngularDerivative hB hB p s hJ hs
    (θ, y) T ε
  change inwardRoundPairing J B B (θ, y) (ε • T (1, 0)) (ε • T (0, 1)) (ε • T y) = _ at hp
  simpa only [T, inwardInitialPhaseLift_smul hε, one_smul, zero_smul, zero_add,
    add_zero, inwardRoundPairing, pow_two] using hp

/-- Fixed frequencies cost a constant in the direction maps, so on a
packet disk with polynomial radius one extra inverse power bounds the
directions and their first slow derivatives uniformly. -/
theorem eventually_inward_initial_chart_direction_budget (N Λ loss : ℕ) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ x : Plane,
      frameChartPlanarNorm x ≤ (ε ^ loss)⁻¹ →
      let M := (ε ^ (loss + 1))⁻¹
      ‖x‖ ≤ M ∧ ‖((angularTime N, 0) : Phase)‖ ≤ M ∧
      ‖inwardInitialFastRadialDirection N Λ‖ ≤ M ∧
      ‖inwardInitialFastRadialDirection N Λ x‖ ≤ M ∧
      ‖ε • inwardInitialPhaseLift ε N Λ‖ ≤ M ∧
      ‖(ε • inwardInitialPhaseLift ε N Λ) x‖ ≤ M := by
  let A := inwardInitialFastRadialDirection N Λ
  let C := 1 + ‖A‖ + ‖((angularTime N, 0) : Phase)‖
  have hC₁ : 1 ≤ C := by
    dsimp only [C]
    exact (le_add_of_nonneg_right (norm_nonneg A)).trans (le_add_of_nonneg_right (norm_nonneg _))
  have hC : 0 < C := zero_lt_one.trans_le hC₁
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < C⁻¹ :=
    nhdsWithin_le_nhds (Iio_mem_nhds (inv_pos.mpr hC))
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0), hsmall] with ε hε hεC
  intro x hx M
  have he : 0 < ε := hε
  have he₁ : ε ≤ 1 := hεC.le.trans (inv_le_one_of_one_le₀ hC₁)
  have hCP : C ≤ ε⁻¹ := (le_inv_comm₀ hC he).2 hεC.le
  have hp : 1 ≤ (ε ^ loss)⁻¹ := (one_le_inv₀ (pow_pos he _)).2 (pow_le_one₀ he.le he₁)
  have hCM : C * (ε ^ loss)⁻¹ ≤ M := by
    change C * (ε ^ loss)⁻¹ ≤ (ε ^ (loss + 1))⁻¹
    rw [pow_succ ε loss, mul_inv_rev]
    exact mul_le_mul_of_nonneg_right hCP (by positivity)
  have hA : ‖A‖ ≤ C := by dsimp only [C]; linarith only [norm_nonneg ((angularTime N, 0) : Phase)]
  have ht : ‖((angularTime N, 0) : Phase)‖ ≤ C := by
    dsimp only [C]
    linarith only [norm_nonneg A]
  have hx' : ‖x‖ ≤ (ε ^ loss)⁻¹ := by
    refine le_trans ?_ hx
    rw [Prod.norm_def]
    exact max_le (PiLp.norm_apply_le (!₂[x.1, x.2] : EuclideanSpace ℝ (Fin 2)) 0)
      (PiLp.norm_apply_le (!₂[x.1, x.2] : EuclideanSpace ℝ (Fin 2)) 1)
  let Y := ε • inwardInitialPhaseLift ε N Λ
  have hYL : ‖Y‖ ≤ C := by
    refine ContinuousLinearMap.opNorm_le_bound _ hC.le fun y => ?_
    have heq : Y y = A y + (0, ε • y) := by
      rw [show Y y = ε • inwardInitialPhaseLift ε N Λ y from rfl,
        inwardInitialPhaseLift_smul he.ne', show A y = _ from inwardInitialFastRadialDirection_apply N Λ y]
      change (_, ε • y) =
        ((y.1 • angularX N Λ + y.2 • angularY N Λ) + 0, (0 : Plane) + ε • y)
      rw [add_zero, zero_add]
    have hslow : ‖((0 : Plane), ε • y)‖ ≤ ‖y‖ := by
      rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg _), norm_smul, Real.norm_eq_abs,
        abs_of_pos he]
      exact mul_le_of_le_one_left (norm_nonneg _) he₁
    calc
      _ ≤ ‖A y‖ + ‖((0 : Plane), ε • y)‖ := by rw [heq]; exact norm_add_le _ _
      _ ≤ ‖A‖ * ‖y‖ + ‖y‖ := add_le_add (A.le_opNorm y) hslow
      _ = (‖A‖ + 1) * ‖y‖ := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        dsimp only [C]
        linarith only [norm_nonneg ((angularTime N, 0) : Phase)]
  have hL {L : Plane →L[ℝ] Phase} (h : ‖L‖ ≤ C) : ‖L x‖ ≤ M :=
    (L.le_opNorm x).trans ((mul_le_mul h hx' (norm_nonneg _) hC.le).trans hCM)
  have hCM' : C ≤ M := (le_mul_of_one_le_right hC.le hp).trans hCM
  exact ⟨hx'.trans ((le_mul_of_one_le_left (by positivity) hC₁).trans hCM),
    ht.trans hCM', hA.trans hCM', hL hA, hYL.trans hCM', hL hYL⟩


/-- Arbitrary-power curvature bounds for the centered tilt and the initial
graph-mean error, uniformly on any packet-chart family with a fixed
polynomial budget for the displayed source jets. -/
theorem eventually_inward_initial_curvature_le_pow {ℓ : ℝ}
    (hℓ : 0 < ℓ) (N Λ n loss q : ℕ) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ α : ℝ, 0 < α →
      |1 / α - ε ^ 2 * ℓ * Real.exp (1 / ε)| ≤ 1 / 2 →
    ∀ (c : ℝ) (G R : ℝ × Phase → ℝ) (Q : Phase → ℝ) (x : Plane),
    let J := nullSphereRadius (α * (ε ^ 2 * ℓ))
    let M := (ε ^ (loss + 1))⁻¹
    ContDiff ℝ ∞ G → ContDiff ℝ 1 R → ContDiff ℝ ∞ Q →
    ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q) →
    (∀ z, R z = 2 * fderiv ℝ G z (1, 0)) → InwardPhasePeriodic Q →
    (∀ κ, InwardPhasePeriodic (fun z => R (κ, z))) →
    (∀ κ, InwardPhasePeriodic (fun z => G (κ, z))) →
    (∀ z, R (inwardInitialHeight ε c N Λ R Q z, z) ≠ 0) →
    frameChartPlanarNorm x ≤ (ε ^ loss)⁻¹ →
    (∀ θ : Plane, ∀ k ≤ n + 1, ‖iteratedFDeriv ℝ k Q (θ, x)‖ ≤ M) →
    (∀ θ : Plane, ∀ k ≤ n + 1, ‖iteratedFDeriv ℝ k
      (inwardInitialCorrector ε c N Λ R Q) (θ, x)‖ ≤ M) →
    (∀ θ : Plane, ∀ k ≤ n + 2, ‖iteratedFDeriv ℝ k (fun y =>
      G (inwardInitialHeight ε c N Λ R Q (θ, y), (θ, y))) x‖ ≤ M) →
    (∀ θ : Plane, ‖iteratedFDeriv ℝ n (fun y =>
      (inwardInitialRoundTilt J ε c N Λ R Q (θ, y) / ε ^ 2 +
        inwardInitialGamma J ε c N Λ R Q y) -
      (inwardInitialRoundTilt 0 ε c N Λ R Q (θ, y) / ε ^ 2 +
        inwardInitialGamma 0 ε c N Λ R Q y)) x‖ ≤ ε ^ q) ∧
    ‖iteratedFDeriv ℝ n (fun y => inwardInitialGraphMeanError J ε c ℓ N Λ G R Q y -
      inwardInitialGraphMeanError 0 ε c ℓ N Λ G R Q y) x‖ ≤ ε ^ q := by
  let C := 8 * (2 : ℝ) ^ (3 * n) + 2 * (2 : ℝ) ^ (2 * n) + 4 * (2 : ℝ) ^ n
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one),
    eventually_inward_initial_chart_direction_budget N Λ loss,
    eventually_inward_initial_round_weight_mul_le_pow (C := C) hℓ ((loss + 1) * 4 + 2) q]
    with ε hε hε₁ hchart hround
  intro α hα ha c G R Q x J M hG hR hQ hH hGR hQp hRp hGp hU hxdisk hQj hHj hGj
  have he : 0 < ε := hε
  have hM : 1 ≤ M := (one_le_inv₀ (pow_pos he _)).2 (pow_le_one₀ he.le hε₁.le)
  obtain ⟨hx, _, _, _, hY, hYx⟩ := hchart x hxdisk
  have h := norm_iteratedFDeriv_inward_initial_curvature_le (J := J) (ℓ := ℓ) he hε₁.le hM
    hG hR hQ hH hGR hQp hRp hGp hU x hx hY hYx hQj hHj hGj
  have hscale : C * M ^ 4 * (ε ^ 2)⁻¹ = C * (ε ^ ((loss + 1) * 4 + 2))⁻¹ := by
    change C * ((ε ^ (loss + 1))⁻¹) ^ 4 * (ε ^ 2)⁻¹ = _
    rw [pow_add ε ((loss + 1) * 4) 2, pow_mul ε (loss + 1) 4, inv_pow, mul_inv_rev]
    ring
  have hr := hround α hα ha
  refine ⟨fun θ => (h.1 θ).trans ?_, h.2.trans ?_⟩ <;>
    change (1 / (4 * J ^ 2)) * (C * M ^ 4 * (ε ^ 2)⁻¹) ≤ ε ^ q <;>
    rw [hscale] <;> exact hr

private theorem weighted_slow_jet_le {f : Plane → ℝ} {n : ℕ} {x : Plane}
    {a B K : ℝ} (hf : ContDiff ℝ ∞ f) (hb : ‖iteratedFDeriv ℝ n f x‖ ≤ B)
    (hK : |a| * B ≤ K) :
    ‖iteratedFDeriv ℝ n (fun y => a * f y) x‖ ≤ K := by
  change ‖iteratedFDeriv ℝ n (fun y => a • f y) x‖ ≤ K
  rw [iteratedFDeriv_const_smul_apply' (hf.contDiffAt.of_le (by simp)), norm_smul,
    Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans hK

/-- Each of the radial Hessian and flux contributions in the initial mean
error is small to arbitrary power on the packet disks. The budget on the
source jets includes the fixed chart-frequency loss. -/
theorem eventually_inward_initial_radial_mean_terms_le_pow {ℓ : ℝ} (hℓ : 0 < ℓ)
    (N Λ n loss q : ℕ) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ α : ℝ, 0 < α →
      |1 / α - ε ^ 2 * ℓ * Real.exp (1 / ε)| ≤ 1 / 2 →
    ∀ (c : ℝ) (R : ℝ × Phase → ℝ) (Q : Phase → ℝ) (x : Plane),
    let J := nullSphereRadius (α * (ε ^ 2 * ℓ))
    let M := (ε ^ (loss + 1))⁻¹
    frameChartPlanarNorm x ≤ (ε ^ loss)⁻¹ →
    ContDiff ℝ ∞ R → ContDiff ℝ ∞ Q →
    ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q) →
    InwardPhasePeriodic Q →
    (∀ y, angularMean (fun θ => Q (θ, y)) = 0) →
    (∀ y, angularMean (fun θ => inwardInitialCorrector ε c N Λ R Q (θ, y)) = 0) →
    (∀ θ : Plane, ∀ k ≤ n + 3, ‖iteratedFDeriv ℝ k Q (θ, x)‖ ≤ M) →
    (∀ θ : Plane, ∀ k ≤ n + 3, ‖iteratedFDeriv ℝ k
      (inwardInitialCorrector ε c N Λ R Q) (θ, x)‖ ≤ M) →
    (∀ θ : Plane, ∀ k ≤ n + 1, ‖iteratedFDeriv ℝ k (fun y =>
      (R (inwardInitialHeight ε c N Λ R Q (θ, y), (θ, y)) - 1 -
        ε * fderiv ℝ Q (θ, y) (angularTime N, 0)) / ε ^ 2) x‖ ≤ M) →
    ‖iteratedFDeriv ℝ n (fun y => -(1 / (4 * J ^ 2)) *
      inwardInitialNormalizedRadialHessian ε c N Λ R Q y) x‖ ≤ ε ^ q ∧
    ‖iteratedFDeriv ℝ n (fun y => (2 / (4 * J ^ 2)) *
      inwardInitialNormalizedRadialFlux ε c N Λ R Q y) x‖ ≤ ε ^ q := by
  let K : ℝ := ((2 : ℝ) ^ (n + 1)) ^ 4
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one),
    eventually_inward_initial_chart_direction_budget N Λ loss,
    eventually_inward_initial_round_weight_mul_le_pow (C := 24 * K) hℓ ((loss + 1) * 5) q]
    with ε hε hε₁ hchart hround
  intro α hα ha c R Q x J M hx hR hQ hH hQp hQm hHm hQj hHj hWj
  have he : 0 < ε := hε
  have hM : 1 ≤ M := (one_le_inv₀ (pow_pos he _)).2 (pow_le_one₀ he.le hε₁.le)
  have h := hchart x hx
  obtain ⟨hx', hd, hA, hAx, hY, hYx⟩ := h
  have hj := norm_iteratedFDeriv_inward_initial_normalized_radial_le he.ne'
    (by rw [abs_of_pos he]; exact hε₁.le) hM hR hQ hH hQp hQm hHm x hx' hd hA hAx hY hYx hQj hHj hWj
  have hp : M ^ 5 = (ε ^ ((loss + 1) * 5))⁻¹ := by
    change ((ε ^ (loss + 1))⁻¹) ^ 5 = _
    rw [pow_mul, inv_pow]
  have hr : (1 / (4 * J ^ 2)) * (24 * K * M ^ 5) ≤ ε ^ q := by
    rw [hp]
    exact hround α hα ha
  have hw : 0 ≤ 1 / (4 * J ^ 2) := by positivity
  have hK : 0 ≤ K := by positivity
  have hM' : 0 ≤ M ^ 5 := pow_nonneg (zero_le_one.trans hM) _
  have hh : |-(1 / (4 * J ^ 2))| * (21 * K * M ^ 5) ≤ ε ^ q := by
    rw [abs_neg, abs_of_nonneg hw]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (show (21 : ℝ) ≤ 24 by norm_num) hK) hM') hw).trans hr
  have hf : |2 / (4 * J ^ 2)| * (12 * K * M ^ 5) ≤ ε ^ q := by
    have heq : 2 / (4 * J ^ 2) = 2 * (1 / (4 * J ^ 2)) := by
      rw [div_eq_mul_one_div]
    rw [heq, abs_of_nonneg (mul_nonneg (by norm_num) hw), mul_assoc]
    calc
      _ = (1 / (4 * J ^ 2)) * (24 * K * M ^ 5) := by ring
      _ ≤ _ := hr
  exact ⟨weighted_slow_jet_le (f := inwardInitialNormalizedRadialHessian ε c N Λ R Q)
    hj.1.1 hj.1.2 hh, weighted_slow_jet_le (f := inwardInitialNormalizedRadialFlux ε c N Λ R Q)
    hj.2.1 hj.2.2 hf⟩

end NLW
