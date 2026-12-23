module

public import NLW.Angular.InwardActualMeanError
public import NLW.Angular.InwardDisplacedHeatTrace
public import NLW.Angular.InwardIndependentPhaseResidual
public import NLW.Angular.EnvelopeSign

import all NLW.Angular.InwardSignedTilt
import all NLW.Angular.InwardActualMeanError
import all NLW.Angular.InwardTaper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Initial mean on an inward packet chart -/

public section

open Set Filter NLW.SlowProfile
open scoped ContDiff Topology

namespace NLW

local notation "Plane" => ℝ × ℝ
local notation "Phase" => Plane × Plane

private theorem norm_iteratedFDeriv_apply_le
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F →L[ℝ] G} {g : E → F} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {n : ℕ} {x : E} {A B : ℝ} (hA : 0 ≤ A)
    (ha : ∀ k ≤ n, ‖iteratedFDeriv ℝ k f x‖ ≤ A)
    (hb : ∀ k ≤ n, ‖iteratedFDeriv ℝ k g x‖ ≤ B) :
    ‖iteratedFDeriv ℝ n (fun y => f y (g y)) x‖ ≤ (2 : ℝ) ^ n * (A * B) := by
  refine (norm_iteratedFDeriv_clm_apply hf hg x (by simp)).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (A * B) := by
      apply Finset.sum_le_sum
      intro i hi
      have hin := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (ha i hin) (hb (n - i) (Nat.sub_le ..)) (norm_nonneg _) hA)
        (Nat.cast_nonneg _)
    _ = _ := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]

private theorem norm_iteratedFDeriv_packet_chart_dilation_le
    {x : Plane} {J : ℝ} (hJ : 1 ≤ J) (hx : ‖x‖ ≤ J) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (fun y : Plane => J⁻¹ • y) x‖ ≤ 1 := by
  have h := iteratedFDeriv_const_smul_apply' (i := k) (a := J⁻¹) (x := x)
    (contDiff_id.contDiffAt : ContDiffAt ℝ k (id : Plane → Plane) x)
  rw [show (fun y : Plane => J⁻¹ • y) = fun y => J⁻¹ • id y from rfl, h, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hJ))]
  cases k with
  | zero =>
    rw [norm_iteratedFDeriv_zero]
    exact (mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq
      (inv_mul_cancel₀ (zero_lt_one.trans_le hJ).ne')
  | succ k =>
    rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (id : Plane → Plane) =
      fun _ => ContinuousLinearMap.id ℝ Plane from funext fun _ => fderiv_id]
    cases k with
    | zero =>
      rw [norm_iteratedFDeriv_zero, ContinuousLinearMap.norm_id, mul_one]
      exact inv_le_one_of_one_le₀ hJ
    | succ k =>
      simp only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero, mul_zero, zero_le_one]

/-- The slow round Laplacian has a uniform chart estimate through two further
orders. Its coefficients involve the dilated chart coordinate, whose jets
are uniformly bounded when the point has norm at most the radius. -/
theorem norm_iteratedFDeriv_inwardRoundLaplacian_le_of_chart
    {J : ℝ} (hJ : 1 ≤ J) {x : Plane} (hx : ‖x‖ ≤ J) {f : Plane → ℝ}
    (hf : ContDiff ℝ ∞ f) (n : ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hjet : ∀ k ≤ n + 2, ‖iteratedFDeriv ℝ k f x‖ ≤ M) :
    ‖iteratedFDeriv ℝ n (fun y => inwardRoundLaplacian J 1 f y (1, 0) (0, 1) y) x‖ ≤
      (2 + (2 : ℝ) ^ (2 * n) + 2 * (2 : ℝ) ^ n) * M := by
  let a : Plane → Plane := fun y => J⁻¹ • y
  let D := fderiv ℝ f
  let D₂ := fderiv ℝ D
  have ha : ContDiff ℝ ∞ a := contDiff_id.const_smul _
  have hd : ContDiff ℝ ∞ D := hf.fderiv_right (by simp)
  have hd₂ : ContDiff ℝ ∞ D₂ := hd.fderiv_right (by simp)
  have hD (k : ℕ) (hk : k ≤ n) : ‖iteratedFDeriv ℝ k D x‖ ≤ M := by
    rw [show D = fderiv ℝ f from rfl, norm_iteratedFDeriv_fderiv]
    exact hjet _ (by omega)
  have hD₂ (k : ℕ) (hk : k ≤ n) : ‖iteratedFDeriv ℝ k D₂ x‖ ≤ M := by
    rw [show D₂ = fderiv ℝ (fderiv ℝ f) from rfl,
      norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_fderiv]
    exact hjet _ (by omega)
  have haa (k : ℕ) (_ : k ≤ n) : ‖iteratedFDeriv ℝ k a x‖ ≤ 1 :=
    norm_iteratedFDeriv_packet_chart_dilation_le hJ hx k
  have hD₂a : ContDiff ℝ ∞ (fun y => D₂ y (a y)) := hd₂.clm_apply ha
  have hrad : ‖iteratedFDeriv ℝ n (fun y => D₂ y (a y) (a y)) x‖ ≤
      (2 : ℝ) ^ n * ((2 : ℝ) ^ n * M) := by
    refine (norm_iteratedFDeriv_apply_le hD₂a ha (A := (2 : ℝ) ^ n * M) (by positivity) ?_ haa).trans_eq (by rw [mul_one])
    intro k hk
    refine (norm_iteratedFDeriv_apply_le hd₂ ha hM (fun j hj => hD₂ j (hj.trans hk))
      (fun j hj => haa j (hj.trans hk))).trans ?_
    rw [mul_one]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) hM
  have hfirst : ‖iteratedFDeriv ℝ n (fun y => D y (a y)) x‖ ≤ (2 : ℝ) ^ n * M :=
    (norm_iteratedFDeriv_apply_le hd ha hM hD haa).trans_eq (by ring)
  have hdir (v : Plane) (hv : ‖v‖ = 1) :
      ‖iteratedFDeriv ℝ n (fun y => D₂ y v v) x‖ ≤ M := by
    calc
      _ ≤ ‖v‖ * ‖iteratedFDeriv ℝ n (fun y => D₂ y v) x‖ :=
        norm_iteratedFDeriv_clm_apply_const (hd₂.clm_apply contDiff_const).contDiffAt (by simp)
      _ ≤ ‖v‖ * (‖v‖ * ‖iteratedFDeriv ℝ n D₂ x‖) :=
        mul_le_mul_of_nonneg_left
          (norm_iteratedFDeriv_clm_apply_const hd₂.contDiffAt (by simp)) (norm_nonneg _)
      _ ≤ M := by simpa only [hv, one_mul] using hD₂ n le_rfl
  let f₁ := fun y => D₂ y (1, 0) (1, 0)
  let f₂ := fun y => D₂ y (0, 1) (0, 1)
  let r := fun y => D₂ y (a y) (a y)
  let s := fun y => D y (a y)
  let b := 2 * J⁻¹
  have hf₁ : ContDiff ℝ n f₁ := ((hd₂.clm_apply contDiff_const).clm_apply contDiff_const).of_le (by simp)
  have hf₂ : ContDiff ℝ n f₂ := ((hd₂.clm_apply contDiff_const).clm_apply contDiff_const).of_le (by simp)
  have hr : ContDiff ℝ n r := (hD₂a.clm_apply ha).of_le (by simp)
  have hs : ContDiff ℝ n s := (hd.clm_apply ha).of_le (by simp)
  have hb : 0 ≤ b := by unfold b; positivity
  have hb₂ : b ≤ 2 := by
    simpa only [b, mul_one] using mul_le_mul_of_nonneg_left (inv_le_one_of_one_le₀ hJ) (by norm_num : (0 : ℝ) ≤ 2)
  have heq : (fun y => inwardRoundLaplacian J 1 f y (1, 0) (0, 1) y) =
      fun y => (f₁ y + f₂ y) - (r y + b • s y) := by
    funext y
    have hradial : r y = J⁻¹ ^ 2 * D₂ y y y := by
      change D₂ y (a y) (a y) = _
      rw [show D₂ y (a y) = J⁻¹ • D₂ y y from map_smul (D₂ y) J⁻¹ y]
      change J⁻¹ * D₂ y y (a y) = _
      rw [show D₂ y y (a y) = J⁻¹ • D₂ y y y from map_smul (D₂ y y) J⁻¹ y]
      simp only [smul_eq_mul]
      ring
    have hlinear : s y = J⁻¹ * D y y := map_smul (D y) J⁻¹ y
    simp only [inwardRoundLaplacian, graphSecond_eq_fderiv_fderiv hf, mul_one,
      hradial, hlinear, f₁, f₂, D, D₂, b, smul_eq_mul, ← inv_pow]
    ring
  have hbs : ContDiff ℝ n (fun y => b • s y) := hs.const_smul b
  rw [heq, fun_iteratedFDeriv_sub (hf₁.add hf₂) (hr.add hbs),
    fun_iteratedFDeriv_add hf₁ hf₂, fun_iteratedFDeriv_add hr hbs]
  dsimp only
  rw [iteratedFDeriv_const_smul_apply' hs.contDiffAt]
  calc
    _ ≤ (‖iteratedFDeriv ℝ n f₁ x‖ + ‖iteratedFDeriv ℝ n f₂ x‖) +
        (‖iteratedFDeriv ℝ n r x‖ + ‖b • iteratedFDeriv ℝ n s x‖) :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
    _ ≤ (M + M) + ((2 : ℝ) ^ n * ((2 : ℝ) ^ n * M) + 2 * ((2 : ℝ) ^ n * M)) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hb]
      exact add_le_add (add_le_add (hdir (1, 0) (by simp [Prod.norm_def]))
        (hdir (0, 1) (by simp [Prod.norm_def])))
        (add_le_add hrad (mul_le_mul hb₂ hfirst (norm_nonneg _) (by norm_num)))
    _ = _ := by rw [Nat.mul_comm 2 n, pow_mul, pow_two]; ring

private theorem inward_packet_displacement_scale {ε : ℝ} (hε : 0 < ε) :
    ε ^ 3 * (ε ^ (-1 / 128 : ℝ)) ^ 10 = ε ^ 2 * ε ^ (59 / 64 : ℝ) := by
  rw [← Real.rpow_mul_natCast hε.le, ← Real.rpow_natCast ε 3,
    ← Real.rpow_add hε, ← Real.rpow_natCast ε 2, ← Real.rpow_add hε]
  norm_num

/-- A displaced potential with the matching remainder scale retains its
sharp exponent after applying the normalized round Laplacian. -/
theorem norm_iteratedFDeriv_inward_displaced_laplacian_le_rpow
    {J ε M : ℝ} {x : Plane} {P : Plane → ℝ} (hJ : 1 ≤ J) (hx : ‖x‖ ≤ J)
    (hε : 0 < ε) (hM : 0 ≤ M) (hP : ContDiff ℝ ∞ P) (n : ℕ)
    (hjet : ∀ k ≤ n + 2, ‖iteratedFDeriv ℝ k P x‖ ≤
      M * (ε ^ 3 * (ε ^ (-1 / 128 : ℝ)) ^ 10)) :
    ‖iteratedFDeriv ℝ n (fun y =>
      inwardRoundLaplacian J 1 P y (1, 0) (0, 1) y / (2 * ε ^ 2)) x‖ ≤
      ((2 + (2 : ℝ) ^ (2 * n) + 2 * (2 : ℝ) ^ n) * M / 2) * ε ^ (59 / 64 : ℝ) := by
  let f := fun y => inwardRoundLaplacian J 1 P y (1, 0) (0, 1) y
  have hf : ContDiff ℝ ∞ f := by
    have h₁ := hP.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)
    have h₂ := h₁.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)
    simp only [f, inwardRoundLaplacian, graphSecond_eq_fderiv_fderiv hP, mul_one]
    exact (((h₂.clm_apply contDiff_const).clm_apply contDiff_const).add
      ((h₂.clm_apply contDiff_const).clm_apply contDiff_const)).sub
      (contDiff_const.mul (((h₂.clm_apply contDiff_id).clm_apply contDiff_id).add
        (contDiff_const.mul (h₁.clm_apply contDiff_id))))
  have heq : (fun y => f y / (2 * ε ^ 2)) = fun y => (2 * ε ^ 2)⁻¹ • f y := by
    funext y
    rw [smul_eq_mul, div_eq_mul_inv, mul_comm]
  change ‖iteratedFDeriv ℝ n (fun y => f y / (2 * ε ^ 2)) x‖ ≤ _
  rw [heq, iteratedFDeriv_const_smul_apply' (hf.contDiffAt.of_le (by simp)), norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (2 * ε ^ 2)⁻¹)]
  have hj (k : ℕ) (hk : k ≤ n + 2) : ‖iteratedFDeriv ℝ k P x‖ ≤
      M * (ε ^ 2 * ε ^ (59 / 64 : ℝ)) :=
    (hjet k hk).trans_eq (congrArg (M * ·) (inward_packet_displacement_scale hε))
  refine (mul_le_mul_of_nonneg_left
    (norm_iteratedFDeriv_inwardRoundLaplacian_le_of_chart hJ hx hP n
      (by positivity : 0 ≤ M * (ε ^ 2 * ε ^ (59 / 64 : ℝ))) hj) (by positivity)).trans_eq ?_
  generalize (2 + (2 : ℝ) ^ (2 * n) + 2 * 2 ^ n) = b
  generalize ε ^ (59 / 64 : ℝ) = d
  field_simp [hε.ne']

/-- The initial mean retains both sides of the coherent-envelope margin
under the graph, displacement and heat-trace errors. The upper bound uses
the normalized size of the balancing correction. -/
theorem inward_initial_gamma_bounds_of_packet_heat_trace
    {G R : ℝ × Phase → ℝ} {Q : Phase → ℝ} {H₀ F lam : Plane → ℝ}
    {J ε c ℓ Gb aStar CF Cg Cd Ct : ℝ} {N Λ : ℕ} {x : Plane}
    (hN : 1 ≤ N) (hΛ : (4 : ℝ) ≤ Λ) (_haStar : 0 < aStar)
    (hε : 0 < ε) (hℓ : 0 ≤ ℓ)
    (hG : ContDiff ℝ ∞ G) (hR : ContDiff ℝ ∞ R) (hQ : ContDiff ℝ ∞ Q)
    (hH : ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q))
    (hGR : ∀ z, R z = 2 * fderiv ℝ G z (1, 0)) (hQp : InwardPhasePeriodic Q)
    (hRp : ∀ κ, InwardPhasePeriodic (fun z => R (κ, z)))
    (hGp : ∀ κ, InwardPhasePeriodic (fun z => G (κ, z)))
    (hU : ∀ z, R (inwardInitialHeight ε c N Λ R Q z, z) ≠ 0) (hH₀ : ContDiff ℝ 2 H₀)
    (hQform : (fun θ => Q (θ, x)) =
      angularPotential N (245760 * lam x / ((Λ : ℝ) ^ 2 * (N : ℝ))))
    (hlam : lam x ∈ Set.Icc 0 1) :
    let s := (Λ : ℝ) ^ 2 * (N : ℝ)
    let P := fun y => angularMean (fun θ => G (inwardInitialHeight ε c N Λ R Q (θ, y), (θ, y))) -
      (Gb + ε ^ 2 * (H₀ y + c / 2))
    |F x| ≤ CF / s →
    |inwardLeadingFluxDiv N Λ Q x| ≤ aStar / s →
    2 * ℓ + angularEnvelopeFunctional N Λ (lam x) + F x / 2 ≤ -(3 * aStar / 4) / s →
    |inwardInitialGraphMeanError J ε c ℓ N Λ G R Q x| ≤ Cg * ε →
    |inwardRoundLaplacian J 1 P x (1, 0) (0, 1) x / (2 * ε ^ 2)| ≤ Cd * ε ^ (59 / 64 : ℝ) →
    |inwardRoundLaplacian J 1 H₀ x (1, 0) (0, 1) x - F x| ≤ Ct * ε ^ (1 / 256 : ℝ) →
    Cg * ε + Cd * ε ^ (59 / 64 : ℝ) + Ct * ε ^ (1 / 256 : ℝ) / 2 ≤ (aStar / 4) / s →
    (aStar / 4) / s ≤ inwardInitialGamma J ε c N Λ R Q x ∧
      inwardInitialGamma J ε c N Λ R Q x ≤ ((245760 : ℝ) ^ 3 / 2 + CF / 2 + aStar / 2) / s := by
  intro s P hF hflux hsign hg hd ht hsmall
  have hs : 0 < s := by
    have hΛ₀ : 0 < (Λ : ℝ) := (by norm_num : (0 : ℝ) < 4).trans_le hΛ
    have hN₀ : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
    exact mul_pos (sq_pos_of_pos hΛ₀) hN₀
  obtain ⟨_, _, _, c₂, c₃, hc₂, _, hc₃, hc₃', hformula, _⟩ := angular_coherent_triples hN hΛ
  have hmean := congrFun (inward_initial_mean_sub_heat_target_eq
    (J := J) (ℓ := ℓ) (Gb := Gb) (F := F) hε.ne' hG (hR.of_le (by simp)) hQ hH hGR hQp
    (inwardInitialCorrector_periodic ε c N Λ R Q) hRp hGp hU hH₀) x
  change -inwardInitialGamma J ε c N Λ R Q x -
      (2 * ℓ + angularFunctional N Λ (fun θ => Q (θ, x)) + F x / 2 -
        inwardLeadingFluxDiv N Λ Q x / 4) =
    inwardInitialGraphMeanError J ε c ℓ N Λ G R Q x +
      inwardRoundLaplacian J 1 P x (1, 0) (0, 1) x / (2 * ε ^ 2) +
      (inwardRoundLaplacian J 1 H₀ x (1, 0) (0, 1) x - F x) / 2 at hmean
  rw [hQform] at hmean
  change _ - (2 * ℓ + angularEnvelopeFunctional N Λ (lam x) + F x / 2 -
    inwardLeadingFluxDiv N Λ Q x / 4) = _ at hmean
  have hpoly : angularEnvelopeFunctional N Λ (lam x) =
      (c₂ * 245760 ^ 2 * lam x ^ 2 - c₃ * 245760 ^ 3 * lam x ^ 3) / s :=
    (hformula (lam x) hlam.1 hlam.2).2.2.2.1
  have hfun : -((245760 : ℝ) ^ 3 / 2) / s ≤ angularEnvelopeFunctional N Λ (lam x) := by
    rw [hpoly]
    apply div_le_div_of_nonneg_right _ hs.le
    have hcube : lam x ^ 3 ≤ 1 := pow_le_one₀ hlam.1 hlam.2
    have h₂ : 0 ≤ c₂ := (by norm_num : (0 : ℝ) ≤ 1 / 512).trans hc₂
    have h₃ : 0 ≤ c₃ := (by norm_num : (0 : ℝ) ≤ 1 / 12288).trans hc₃
    have hpos : 0 ≤ c₂ * (245760 : ℝ) ^ 2 * lam x ^ 2 := by positivity
    have hbound : c₃ * (245760 : ℝ) ^ 3 * lam x ^ 3 ≤ 245760 ^ 3 / 2 := by
      calc
        _ ≤ c₃ * 245760 ^ 3 := mul_le_of_le_one_right (by positivity) hcube
        _ ≤ (1 / 2) * 245760 ^ 3 := mul_le_mul_of_nonneg_right hc₃' (by norm_num)
        _ = _ := by ring
    linarith only [hpos, hbound]
  rw [show -(3 * aStar / 4) / s = -(3 / 4 : ℝ) * (aStar / s) by ring] at hsign
  rw [show (aStar / 4) / s = (aStar / s) / 4 by ring] at hsmall ⊢
  rw [show ((245760 : ℝ) ^ 3 / 2 + CF / 2 + aStar / 2) / s =
    ((245760 : ℝ) ^ 3 / 2) / s + (CF / s) / 2 + (aStar / s) / 2 by ring]
  rw [neg_div] at hfun
  constructor
  · linarith only [hmean, hsign, (abs_le.mp hflux).1, hsmall,
      (abs_le.mp hg).2, (abs_le.mp hd).2, (abs_le.mp ht).2]
  · linarith only [hmean, hℓ, hfun, (abs_le.mp hF).1, (abs_le.mp hflux).2, hsmall,
      (abs_le.mp hg).1, (abs_le.mp hd).1, (abs_le.mp ht).1]

/-- The cubic graph's normal, Hessian and flux errors have uniform slow jets
from the radius-one traces and radial segment jets. The flux uses one
additional slow derivative and the Hessian reserves two profile orders. -/
theorem exists_inward_initial_flat_mean_terms_le
    (n : ℕ) (M L : ℝ) (hM : 1 ≤ M) (hL : 1 ≤ L) :
    ∃ C ≥ (0 : ℝ), ∀ {ε c : ℝ} {N Λ : ℕ} {R : ℝ × Phase → ℝ} {Q Z : Phase → ℝ},
      0 < ε → ε ≤ 1 → 0 < N →
      |c| ≤ M → ‖angularTime N‖ ≤ L → ‖angularX N Λ‖ ≤ L → ‖angularY N Λ‖ ≤ L →
      ContDiff ℝ ∞ R → ContDiff ℝ ∞ Q → ContDiff ℝ ∞ Z →
      InwardPhasePeriodic Q →
      (∀ y, angularMean (fun θ => Q (θ, y)) = 0) →
      (∀ y, angularMean (fun θ => Z (θ, y)) = 0) →
      ∀ x : Plane,
      let H := inwardInitialCorrector ε c N Λ R Q
      let b := fun z => 1 + ε ^ 2 * (Q z + c)
      let B := inwardInitialHeight ε c N Λ R Q
      let A := fun z => Q z + c + ε * H z
      let U := fun z => R (B z, z)
      let U₀ := fun z => R (b z, z)
      let R₁ := fun p : ℝ × Phase => fderiv ℝ R p (1, 0)
      let q := fun z => fderiv ℝ Q z (angularTime N, 0)
      let T := inwardQuadraticNormalizedTilt ε c (10 * N) Λ
        (fun p => R (p.1, (p.2.2, p.2.1))) (fun p => Q (p.2, p.1))
      let V (Y : Phase) (y : Plane) := angularMean (fun θ => U (θ, y) * fderiv ℝ B (θ, y) Y)
      ContDiff ℝ ∞ H → (∀ y, angularMean (fun θ => H (θ, y)) = 0) →
      (∀ z, U₀ z ≠ 0) → (∀ z, U z ≠ 0) →
      (∀ y t, Function.Periodic (fun s => T (y, s, t)) (2 * Real.pi)) →
      (∀ y s, Function.Periodic (fun t => T (y, s, t)) (2 * Real.pi)) →
      (∀ θ, ∀ k ≤ n + 2, ‖iteratedFDeriv ℝ k Q (θ, x)‖ ≤ M ∧
        ‖iteratedFDeriv ℝ k H (θ, x)‖ ≤ M) →
      (∀ k ≤ n + 1, ∀ θ : Plane,
        ‖iteratedFDeriv ℝ k (fun y => R (1, (θ, y)) - 1 - ε * q (θ, y)) x‖ ≤ M * ε ^ 2) →
      (∀ k ≤ n + 1, ∀ θ : Plane, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖iteratedFDeriv ℝ k (fun y => A (θ, y) *
          R₁ (1 + t * (ε ^ 2 * A (θ, y)), (θ, y))) x‖ ≤ M) →
      (∀ k ≤ n, ∀ θ : Plane, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖iteratedFDeriv ℝ k (fun y => H (θ, y) *
          R₁ (b (θ, y) + t * (ε ^ 3 * H (θ, y)), (θ, y))) x‖ ≤ M) →
      (∀ k ≤ n, ∀ θ : Plane, ‖iteratedFDeriv ℝ k (fun y => (U₀ (θ, y) * U (θ, y))⁻¹) x‖ ≤ M) →
      (∀ k ≤ n, ∀ θ : Plane, ‖iteratedFDeriv ℝ k (fun y => T (y, θ)) x‖ ≤ M) →
      (∀ k ≤ n, ∀ θ : Plane, ‖iteratedFDeriv ℝ k (fun y => Z (θ, y)) x‖ ≤ M) →
      (∀ k ≤ n, ∀ θ : Plane,
        ‖iteratedFDeriv ℝ k (fun y => R₁ (1, (θ, y)) - (-1 + Z (θ, y))) x‖ ≤ M * ε) →
      (∀ k ≤ n, ∀ θ : Plane, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖iteratedFDeriv ℝ k (fun y => A (θ, y) *
          fderiv ℝ R₁ (1 + t * (ε ^ 2 * A (θ, y)), (θ, y)) (1, 0)) x‖ ≤ M / ε) →
      ‖iteratedFDeriv ℝ n (fun y =>
        angularMean (fun θ => inwardInitialRoundTilt 0 ε c N Λ R Q (θ, y) *
          R₁ (B (θ, y), (θ, y))) / ε ^ 2 - inwardInitialGamma 0 ε c N Λ R Q y) x‖ ≤ C * ε ∧
      ‖iteratedFDeriv ℝ n (inwardInitialTangentialHessianError 0 ε c N Λ R Q) x‖ ≤ C * ε ∧
      ‖iteratedFDeriv ℝ n (fun y =>
        (fderiv ℝ (V (angularX N Λ, ε • (1, 0))) y (1, 0) +
          fderiv ℝ (V (angularY N Λ, ε • (0, 1))) y (0, 1)) / (2 * ε ^ 3) -
        inwardLeadingFluxDiv N Λ Q y / 2) x‖ ≤ C * ε := by
  have hM₀ := zero_le_one.trans hM
  have hL₀ := zero_le_one.trans hL
  let D := (2 : ℝ) ^ n * (L * L + L * L)
  let S := M + D * M * M / 2 + D * M ^ 2 / 4 + (2 : ℝ) ^ n * (M * M)
  let M' := 1 + M + (1 + L * M + (M + M)) + (M + S) + 2 * S
  have hD : 0 ≤ D := by unfold D; positivity
  have hS : 0 ≤ S := by unfold S; positivity
  have hM' : 1 ≤ M' := by
    unfold M'
    linarith only [hM₀, hS, mul_nonneg hL₀ hM₀]
  obtain ⟨Ch, hCh, hHess⟩ := exists_norm_iteratedFDeriv_inward_initial_flat_hessian_error_le n M' L hM' hL
  let Cn := (2 : ℝ) ^ n * (2 * S * (1 + M + (M + M)) + (M + S) * (M + M))
  let Cf := (2 : ℝ) ^ (n + 1) * ((L * M) * (M + L * M) + (M + M) * (L * M + (M + L * M)))
  have hCn : 0 ≤ Cn := by unfold Cn; positivity
  have hCf : 0 ≤ Cf := by unfold Cf; positivity
  refine ⟨Cn + Ch + Cf, by positivity, ?_⟩
  intro ε c N Λ R Q Z hε hε₁ hN hc htime hv₁ hv₂ hR hQ hZ hQp hQm hZm x
    H b B A U U₀ R₁ q T V hH hHm hU₀ hU hp₁ hp₂ hQH ht hs hs' hInv hT hZj ht' hss
  have he : |ε| ≤ 1 := by rwa [abs_of_pos hε]
  let w₁ : Plane := (1, 0)
  let w₂ : Plane := (0, 1)
  let v₁ := angularX N Λ
  let v₂ := angularY N Λ
  let Y₁ : Phase := (v₁, ε • w₁)
  let Y₂ : Phase := (v₂, ε • w₂)
  have hw₁ : ‖w₁‖ = 1 := by norm_num [w₁, Prod.norm_def]
  have hw₂ : ‖w₂‖ = 1 := by norm_num [w₂, Prod.norm_def]
  have hnorm (v w : Plane) (hv : ‖v‖ ≤ L) (hw : ‖w‖ = 1) :
      ‖(v, ε • w)‖ ≤ L := by
    rw [Prod.norm_def, max_le_iff, norm_smul, Real.norm_eq_abs, hw, mul_one]
    exact ⟨hv, he.trans hL⟩
  have hY₁ := hnorm v₁ w₁ hv₁ hw₁
  have hY₂ := hnorm v₂ w₂ hv₂ hw₂
  have hW (k : ℕ) (hk : k ≤ n + 1) (θ : Plane) :
      ‖iteratedFDeriv ℝ k (fun y => (U (θ, y) - 1 - ε * q (θ, y)) / ε ^ 2) x‖ ≤ M + M :=
    norm_iteratedFDeriv_inward_initial_velocity_coefficient_of_trace_le hε hR hQ hH k x θ
      (ht k hk θ) (hs k hk θ)
  have hjQ (θ : Plane) : jets (n + 2) (θ, x) Q M := ⟨hQ, fun k hk => (hQH θ k hk).1⟩
  have hjH (θ : Plane) : jets (n + 2) (θ, x) H M := ⟨hH, fun k hk => (hQH θ k hk).2⟩
  have hTj : ContDiff ℝ ∞ (fun z : Phase => T (z.2, z.1)) :=
    (contDiff_inwardQuadraticNormalizedTilt ε c (10 * N) Λ
      (hR.comp (contDiff_fst.prodMk (contDiff_snd.snd.prodMk contDiff_snd.fst)))
      (hQ.comp (contDiff_snd.prodMk contDiff_fst)) (fun p => hU₀ (p.2, p.1))).comp
        (contDiff_snd.prodMk contDiff_fst)
  let F := inwardInitialCubicTiltRemainder ε c N Λ R Q
  have hFj (k : ℕ) (hk : k ≤ n) (θ : Plane) :
      ‖iteratedFDeriv ℝ k (fun y => F (θ, y)) x‖ ≤ S := by
    have h := norm_iteratedFDeriv_inwardInitialCubicTiltRemainder_le
      hR hQ hH k x θ hU₀ hU (fun i hi => (hjH θ).2 i (by omega))
      (fun i hi => (hjQ θ).2 i (by omega))
      (fun i hi => norm_iteratedFDeriv_inward_initial_cubic_velocity_shift_le hε hR hQ hH
        i x θ (hs' i (hi.trans hk) θ)) (fun i hi => hInv i (hi.trans hk) θ)
    have hp : (2 : ℝ) ^ k ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hk
    have hK : (2 : ℝ) ^ k * (‖Y₁‖ * ‖Y₁‖ + ‖Y₂‖ * ‖Y₂‖) ≤ D := by
      unfold D
      gcongr
    change _ ≤ S
    unfold S
    exact h.trans (by
      gcongr
      exact (mul_le_of_le_one_left (by positivity) he).trans hK)
  have hq (θ : Plane) : jets (n + 1) x (fun y => q (θ, y)) (L * M) := by
    refine ((hjQ θ).directional (angularTime N, 0)).slice.mono ?_
    rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right htime hM₀
  have hUf : ContDiff ℝ ∞ U := hR.comp
    (((contDiff_const.add (contDiff_const.mul (hQ.add contDiff_const))).add
      (contDiff_const.mul hH)).prodMk contDiff_id)
  have hUj (θ : Plane) : jets (n + 1) x (fun y => U (θ, y)) (1 + L * M + (M + M)) := by
    let W := fun y => (U (θ, y) - 1 - ε * q (θ, y)) / ε ^ 2
    have hWj : jets (n + 1) x W (M + M) :=
      ⟨(((slice_smooth hUf θ).sub contDiff_const).sub (contDiff_const.mul (hq θ).1)).div_const _,
        fun k hk => hW k hk θ⟩
    have hu : (fun y => U (θ, y)) = fun y => (1 + ε * q (θ, y)) + ε ^ 2 * W y := by
      funext y
      dsimp only [W]
      field_simp [hε.ne']
      ring
    rw [hu]
    have h := ((jets.constant (1 : ℝ)).add ((hq θ).unit_mul he)).add
      (hWj.unit_mul (ε := ε ^ 2) (by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) he))
    simpa only [abs_one] using h
  have hm := jets.mean hTj (fun θ => (show jets n x (fun y => T (y, θ)) M from
    ⟨slice_smooth hTj θ, fun k hk => hT k hk θ⟩))
  have hAj (θ : Plane) : jets n x (fun y => inwardInitialRoundTilt 0 ε c N Λ R Q (θ, y) / ε ^ 2) (M + S) := by
    have heq := inward_initial_flat_tilt_eq_cubic_remainder hε.ne' hN hR hQ
      (hH.differentiable (by simp)) hU₀ hU hp₁ hp₂
    simp_rw [heq]
    have hF : jets n x (fun y => F (θ, y)) S :=
      ⟨slice_smooth (contDiff_inwardInitialCubicTiltRemainder hR hQ hH hU₀ hU) θ,
        fun k hk => hFj k hk θ⟩
    exact hm.add (hF.unit_mul he)
  have hnormal := norm_iteratedFDeriv_inward_initial_flat_normal_error_le
    hε hε₁ hN hR hQ hH hZ hZm hU₀ hU n x hS hM₀ hM₀ hp₁ hp₂ hT hFj hZj ht' hss
  have hhess := hHess hε.ne' he (hc.trans (by dsimp [M']; linarith only [hM₀, hS, mul_nonneg hL₀ hM₀]))
    htime hv₁ hv₂ hR hQ hH hQp hQm hHm hU x
    (fun θ k hk => ((hjQ θ).2 k hk).trans (by dsimp [M']; linarith only [hM₀, hS, mul_nonneg hL₀ hM₀]))
    (fun θ k hk => ((hjH θ).2 k hk).trans (by dsimp [M']; linarith only [hM₀, hS, mul_nonneg hL₀ hM₀]))
    (fun θ k hk => ((hUj θ).2 k (hk.trans (Nat.le_succ _))).trans
      (by dsimp [M']; linarith only [hM₀, hS]))
    (fun θ k hk => (hW k (hk.trans (Nat.le_succ _)) θ).trans
      (by dsimp [M']; linarith only [hM₀, hS, mul_nonneg hL₀ hM₀]))
    (fun θ k hk => ((hAj θ).2 k hk).trans (by dsimp [M']; linarith only [hM₀, hS, mul_nonneg hL₀ hM₀]))
    (fun θ k hk => (norm_iteratedFDeriv_inward_initial_flat_centered_tilt_le
      hε.ne' hN hR hQ hH hU₀ hU k x θ hp₁ hp₂ (hFj k hk)).trans
      (by rw [show 2 * (|ε| * S) = |ε| * (2 * S) by ring]
          exact mul_le_mul_of_nonneg_left (by dsimp [M']; linarith only [hM₀, hS, mul_nonneg hL₀ hM₀])
            (abs_nonneg _)))
  have hflux := norm_iteratedFDeriv_inward_initial_tangential_flux_error_le
    hε.ne' he hR hQ hH hQp hQm hHm n x (show 0 ≤ M + L * M by positivity) (add_nonneg hM₀ hM₀)
    (fun k hk θ => (hq θ).2 k hk) hW (by
      intro v w hvw k hk θ
      have hv : ‖v‖ ≤ L := by rcases hvw with ⟨rfl, _⟩ | ⟨rfl, _⟩; exacts [hv₁, hv₂]
      have hw : ‖w‖ = 1 := by rcases hvw with ⟨_, rfl⟩ | ⟨_, rfl⟩; exacts [hw₁, hw₂]
      have hv' : ‖(v, (0 : Plane))‖ ≤ L := by rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg v)]; exact hv
      have hw' : ‖((0 : Plane), w)‖ = 1 := by rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg w)]; exact hw
      exact ⟨(((hjQ θ).directional (v, 0)).slice.2 k hk).trans (mul_le_mul_of_nonneg_right hv' hM₀),
        ((((hjQ θ).directional (0, w)).slice.add ((hjH θ).directional (v, ε • w)).slice).2 k hk).trans
          (by rw [hw', one_mul]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hnorm v w hv hw) hM₀))⟩)
  rw [abs_of_pos hε] at hhess hflux
  refine ⟨hnormal.trans ?_, hhess.trans ?_, hflux.trans ?_⟩ <;>
    rw [mul_comm _ ε] <;>
    apply mul_le_mul_of_nonneg_left _ hε.le <;>
    linarith only [hCn, hCh, hCf]

/-- The radius-one matching remainder controls every displaced potential
jet through the required order. -/
theorem norm_iteratedFDeriv_inward_packet_displaced_mean_le
    {G R : ℝ × Phase → ℝ} {Q F₀ T : Phase → ℝ} {H₀ : Plane → ℝ}
    {ε c Gb U V K L : ℝ} {N Λ : ℕ} {x : Plane}
    (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hU : 0 ≤ U) (hV : 0 ≤ V) (hK : 0 ≤ K)
    (hG : ContDiff ℝ ∞ G) (hR : ContDiff ℝ ∞ R) (hQ : ContDiff ℝ ∞ Q)
    (hH : ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q))
    (hF₀ : Continuous F₀) (hT : ContDiff ℝ ∞ T)
    (hGR : ∀ z, R z = 2 * fderiv ℝ G z (1, 0))
    (hQm : ∀ y, angularMean (fun θ => Q (θ, y)) = 0)
    (hFm : ∀ y, angularMean (fun θ => F₀ (θ, y)) = 0)
    (htrace : ∀ z, G (1, z) = Gb + ε ^ 2 * (H₀ z.2 + F₀ z) + T z) (n : ℕ) :
    let H := inwardInitialCorrector ε c N Λ R Q
    let A := fun z => Q z + c + ε * H z
    let P := fun y => angularMean (fun θ => G (inwardInitialHeight ε c N Λ R Q (θ, y), (θ, y))) -
      (Gb + ε ^ 2 * (H₀ y + c / 2))
    (∀ k ≤ n + 2, ∀ θ : Plane, ‖iteratedFDeriv ℝ k (fun y => A (θ, y)) x‖ ≤ U) →
    (∀ k ≤ n + 2, ∀ θ : Plane, ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ k (fun y =>
      R (1 + t * (ε ^ 2 * A (θ, y)), (θ, y)) - 1) x‖ ≤ V * ε) →
    (∀ k ≤ n + 2, ∀ θ : Plane, ‖iteratedFDeriv ℝ k (fun y => H (θ, y)) x‖ ≤ K) →
    (∀ k ≤ n + 2, ∀ θ : Plane, ‖iteratedFDeriv ℝ k (fun y => T (θ, y)) x‖ ≤
      L * (ε ^ 3 * (ε ^ (-1 / 128 : ℝ)) ^ 10)) →
    ∀ k ≤ n + 2, ‖iteratedFDeriv ℝ k P x‖ ≤
      ((2 : ℝ) ^ (n + 2) * (U * (V / 2)) + K / 2 + L) *
        (ε ^ 3 * (ε ^ (-1 / 128 : ℝ)) ^ 10) := by
  intro H A P hA hvel hHj hTj
  let D := ε ^ (-1 / 128 : ℝ)
  let M := (2 : ℝ) ^ (n + 2) * (U * (V / 2))
  have hM : 0 ≤ M := by unfold M; positivity
  have hD : 1 ≤ D := by
    simpa only [D, Real.one_rpow] using
      Real.rpow_le_rpow_of_nonpos (z := (-1 / 128 : ℝ)) hε hε₁ (by norm_num)
  have hAs : ContDiff ℝ ∞ A := (hQ.add contDiff_const).add (contDiff_const.mul hH)
  intro k hk
  show ‖iteratedFDeriv ℝ k P x‖ ≤
      (M + K / 2 + L) * (ε ^ 3 * D ^ 10)
  refine norm_iteratedFDeriv_inward_initial_potential_mean_le
      hε hD hM hK hG hQ hH hT hQm hFm hF₀ htrace k x ?_ (hHj k hk) (hTj k hk)
  intro θ t ht
  calc
    _ ≤ (2 : ℝ) ^ k * (U * ((V * ε) / 2)) :=
      norm_iteratedFDeriv_inward_initial_segment_integrand_le hR hG hGR hAs hU k x θ t
        (fun i hi => hA i (hi.trans hk) θ) (fun i hi => hvel i (hi.trans hk) θ t ht)
    _ ≤ (2 : ℝ) ^ (n + 2) * (U * ((V * ε) / 2)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (by positivity)
    _ = M * ε := by unfold M; ring

namespace InwardSequenceStage

variable {ι : Type*} {a J D d D₁ ε : ι → ℝ} {aStar : ℝ} {N Λ M : ℕ}
variable {hN : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ} {ℓ : ℝ}
variable (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))
variable {p : ∀ u k, InitialProfile (a u) (incidentLabels hN hΛ) ((P u).envelope k)}
variable {S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count)}

/-- The matching remainder of a selected history gives a displaced round
Laplacian bound uniform over its core chart. -/
theorem History.exists_inward_displaced_heatTrace_laplacian_le_rpow
    (hist : ∀ u, History (fun _ : Unit ↦ P u) (fun _ ↦ D₁ u) hN hΛ
      (fun _ ↦ p u) c ℓ M (S u))
    (ha₀ : ∀ u, 0 ≤ a u) (ha : ∀ u, a u ≤ 1)
    (hD : ∀ u, 1 ≤ D u) (hJ : ∀ u, 12 * D u ≤ J u)
    (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1)
    (hscale : ∀ u, D₁ u = ε u ^ (-1 / 128 : ℝ))
    (hslow : ∀ n, ∃ C ≥ (0 : ℝ), ∀ u m, m ≤ M →
      ∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ n → ∀ t ≥ a u, ∀ x : UnitSphere,
        |scaledSphereWord (J u) w (fun z ↦ iteratedDerivWithin l
          (fun s ↦ ((S u M).slow () m).value (s, z)) (Ici (a u)) t) x| ≤ C * D₁ u ^ (8 * m + 2))
    (hheat : ∀ n, ∃ C ≥ (0 : ℝ), ∀ u l, 1 ≤ l →
      ∀ (w : List (Fin 3 × Fin 3)), l + w.length ≤ n → ∀ t ≥ a u, ∀ x : UnitSphere,
        |scaledSphereWord (J u) w (fun z ↦ iteratedDerivWithin l
          (fun s ↦ ((S u M).slow () 0).value (s, z)) (Ici (a u)) t) x| ≤ C)
    (hfast : ∀ n, ∃ C ≥ (0 : ℝ), ∀ u k m, m ≤ M + 2 →
      ∀ l ≤ n, ∀ j ≤ n, ∀ z : profileDomain (a u),
        ((S u M).fast () k m).jetSeminorm l j z ≤ C * D₁ u ^ (8 * m))
    (n : ℕ) {U V Hbound : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) (hHbound : 0 ≤ Hbound) :
    ∃ C ≥ 0, ∀ u (k : Fin (P u).count) (x : Plane) {K c₀ : ℝ} (Gb : ℝ → ℝ)
      {G R : ℝ × Phase → ℝ} {Q : Phase → ℝ}, 4 ≤ K →
      ContDiff ℝ ∞ G → ContDiff ℝ ∞ R → ContDiff ℝ ∞ Q →
      (∀ z, R z = 2 * fderiv ℝ G z (1, 0)) →
      (∀ y, angularMean (fun θ => Q (θ, y)) = 0) →
      let A := incidentLabels hN hΛ
      let H := inwardInitialCorrector (ε u) c₀ N Λ R Q
      let B := inwardInitialHeight (ε u) c₀ N Λ R Q
      let Z := fun z => Q z + c₀ + ε u * H z
      let F := fun y => angularMean (fun θ => G (B (θ, y), (θ, y))) -
        (Gb 1 + ε u ^ 2 * (chartMatchingSlow P (S u M) k 0 y + c₀ / 2))
      ContDiff ℝ ∞ H →
      (∀ᶠ y in 𝓝 x, y ∈ frameChartDisk (J u) ∧ frameChartPlanarNorm y ≤ 5 * D u ∧
        dist (frameChartDirection ((P u).centers k) (J u) y) ((P u).centers k) ≤ 3 * D u / J u) →
      (∀ θ : Plane, ∀ᶠ y in 𝓝 x, G (1, (θ, y)) =
        (S u M).physicalPotential (P u) A M (ε u) K Gb
          (1, J u • (frameChartDirection ((P u).centers k) (J u) y : Space),
            θ - ((Λ : ℝ) / (A.P : ℝ) / ε u) • y)) →
      (∀ j ≤ n + 2, ∀ θ : Plane, ‖iteratedFDeriv ℝ j (fun y => Z (θ, y)) x‖ ≤ U) →
      (∀ j ≤ n + 2, ∀ θ : Plane, ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ j (fun y =>
        R (1 + t * (ε u ^ 2 * Z (θ, y)), (θ, y)) - 1) x‖ ≤ V * ε u) →
      (∀ j ≤ n + 2, ∀ θ : Plane, ‖iteratedFDeriv ℝ j (fun y => H (θ, y)) x‖ ≤ Hbound) →
      ‖iteratedFDeriv ℝ n (fun y =>
        inwardRoundLaplacian (J u) 1 F y (1, 0) (0, 1) y / (2 * ε u ^ 2)) x‖ ≤
        C * ε u ^ (59 / 64 : ℝ) := by
  obtain ⟨L, hL, hmatch⟩ := History.exists_inward_matching_remainder P hist ha₀ ha
    hD hJ hε hε₁ hscale hslow hheat hfast (n + 2)
  let C := (2 : ℝ) ^ (n + 2) * (U * (V / 2)) + Hbound / 2 + L
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨(2 + (2 : ℝ) ^ (2 * n) + 2 * (2 : ℝ) ^ n) * C / 2, by positivity, ?_⟩
  intro u k x K c₀ Gb G R Q hK hG hR hQ hGR hQm A H B Z F hH hchart hphys hZj hVj hHj
  obtain ⟨h₀, hf₀, hT, hmean, hsplit, htail⟩ := hmatch u k K Gb G hK hG
  have hX : ‖x‖ ≤ J u := by
    have hrad := (Filter.Eventually.self_of_nhds hchart).2.1
    exact (norm_le_frameChartPlanarNorm x).trans (hrad.trans
      ((mul_le_mul_of_nonneg_right (by norm_num : (5 : ℝ) ≤ 12) (zero_le_one.trans (hD u))).trans (hJ u)))
  have hB : ContDiff ℝ ∞ B :=
    (contDiff_const.add (contDiff_const.mul (hQ.add contDiff_const))).add
      (contDiff_const.mul hH)
  have hF : ContDiff ℝ ∞ F :=
    (contDiff_inward_angularMean (hG.comp (hB.prodMk contDiff_id))).sub
      (contDiff_const.add (contDiff_const.mul (h₀.add contDiff_const)))
  apply norm_iteratedFDeriv_inward_displaced_laplacian_le_rpow (P u).radius_ge_one hX (hε u) hC hF n
  exact norm_iteratedFDeriv_inward_packet_displaced_mean_le (x := x)
    (hε u) (hε₁ u) hU hV hHbound hG hR hQ hH hf₀.continuous hT hGR hQm hmean hsplit n
    hZj hVj hHj (fun j hj θ => by rw [← hscale u]; exact htail x θ hchart (hphys θ) j hj)

end InwardSequenceStage

/-- A radial jet bound in the scaled radius controls its product with a
height coefficient on a displaced slice. Both height segments use this
estimate, with the coefficient in the radial argument chosen for that segment. -/
theorem norm_iteratedFDeriv_inward_segment_product_le
    {f : ℝ × Phase → ℝ} {A W : Phase → ℝ} {ε U V B : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hU : 1 ≤ U) (hV : 0 ≤ V)
    (hf : ContDiff ℝ ∞ f) (hA : ContDiff ℝ ∞ A) (hW : ContDiff ℝ ∞ W)
    (n : ℕ) (x θ : Plane)
    (hAj : ∀ k ≤ n, ‖iteratedFDeriv ℝ k (fun y => A (θ, y)) x‖ ≤ U)
    (hWj : ∀ k ≤ n, ‖iteratedFDeriv ℝ k (fun y => W (θ, y)) x‖ ≤ B)
    (hfj : ∀ k ≤ n, ‖iteratedFDeriv ℝ k (fun z : ℝ × Phase =>
      f (1 + ε * z.1, z.2)) (ε * A (θ, x), (θ, x))‖ ≤ V) :
    ‖iteratedFDeriv ℝ n (fun y =>
      W (θ, y) * f (1 + ε ^ 2 * A (θ, y), (θ, y))) x‖ ≤
      (2 : ℝ) ^ n * (B * ((n.factorial : ℝ) * V * U ^ n)) := by
  let g := fun z : ℝ × Phase => 1 + f z
  let F := fun y => f (1 + ε ^ 2 * A (θ, y), (θ, y))
  have hg : ContDiff ℝ ∞ g := contDiff_const.add hf
  have hs : ContDiff ℝ ∞ (fun y : Plane => (θ, y)) := contDiff_const.prodMk contDiff_id
  have hF : ContDiff ℝ ∞ F :=
    hf.comp ((contDiff_const.add (contDiff_const.mul (hA.comp hs))).prodMk hs)
  have heq₁ : (fun z : ℝ × Phase => g (1 + ε * z.1, z.2) - 1) =
      fun z => f (1 + ε * z.1, z.2) := funext fun _ => by simp [g]
  have heq₂ : (fun y : Plane => g (1 + 1 * (ε ^ 2 * A (θ, y)), (θ, y)) - 1) = F :=
    funext fun _ => by simp [g, F]
  have hFj (k : ℕ) (hk : k ≤ n) :
      ‖iteratedFDeriv ℝ k F x‖ ≤ (n.factorial : ℝ) * V * U ^ n := by
    have h := norm_iteratedFDeriv_inward_segment_velocity_of_scaled_jets_le
      hg hA hε hε₁ (show (1 : ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
      hU (V := V / ε) k x θ (fun i hi => hAj i (hi.trans hk)) (by
        intro i hi
        rw [heq₁, one_mul, div_mul_cancel₀ _ hε.ne']
        exact hfj i (hi.trans hk))
    rw [heq₂, div_mul_cancel₀ _ hε.ne'] at h
    exact h.trans (mul_le_mul
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.factorial_le hk)) hV)
      (pow_le_pow_right₀ hU hk) (by positivity) (by positivity))
  exact ((show jets n x (fun y => W (θ, y)) B from ⟨hW.comp hs, hWj⟩).mul
    ⟨hF, hFj⟩).2 n le_rfl

/-- The normal, Hessian and flux estimates combine with the normalized
residual and the intrinsic curvature difference at the same cubic height. -/
theorem norm_iteratedFDeriv_inward_initial_graph_mean_error_le
    {G R : ℝ × Phase → ℝ} {Q : Phase → ℝ} {J ε c ℓ C Cr Ck : ℝ} {N Λ n : ℕ}
    (hε : 0 < ε) (hG : ContDiff ℝ ∞ G) (hR : ContDiff ℝ ∞ R) (hQ : ContDiff ℝ ∞ Q)
    (hH : ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q))
    (hGR : ∀ z, R z = 2 * fderiv ℝ G z (1, 0)) (hQp : InwardPhasePeriodic Q)
    (hRp : ∀ κ, InwardPhasePeriodic (fun z => R (κ, z)))
    (hGp : ∀ κ, InwardPhasePeriodic (fun z => G (κ, z)))
    (hU : ∀ z, R (inwardInitialHeight ε c N Λ R Q z, z) ≠ 0) (x : Plane) :
    let B := inwardInitialHeight ε c N Λ R Q
    let U := fun z => R (B z, z)
    let R₁ := fun p : ℝ × Phase => fderiv ℝ R p (1, 0)
    let V (Y : Phase) (y : Plane) := angularMean (fun θ => U (θ, y) * fderiv ℝ B (θ, y) Y)
    let Y₁ : Phase := (angularX N Λ, ε • (1, 0))
    let Y₂ : Phase := (angularY N Λ, ε • (0, 1))
    (‖iteratedFDeriv ℝ n (fun y =>
      angularMean (fun θ => inwardInitialRoundTilt 0 ε c N Λ R Q (θ, y) *
        R₁ (B (θ, y), (θ, y))) / ε ^ 2 - inwardInitialGamma 0 ε c N Λ R Q y) x‖ ≤ C * ε) →
    (‖iteratedFDeriv ℝ n (inwardInitialTangentialHessianError 0 ε c N Λ R Q) x‖ ≤ C * ε) →
    (‖iteratedFDeriv ℝ n (fun y =>
      (fderiv ℝ (V Y₁) y (1, 0) + fderiv ℝ (V Y₂) y (0, 1)) / (2 * ε ^ 3) -
        inwardLeadingFluxDiv N Λ Q y / 2) x‖ ≤ C * ε) →
    (‖iteratedFDeriv ℝ n (fun y => angularMean (fun θ =>
      inwardInitialFlatModelResidual ε ℓ N Λ G R (B (θ, y), (θ, y))) / ε ^ 2) x‖ ≤ Cr * ε) →
    (‖iteratedFDeriv ℝ n (fun y => inwardInitialGraphMeanError J ε c ℓ N Λ G R Q y -
      inwardInitialGraphMeanError 0 ε c ℓ N Λ G R Q y) x‖ ≤ Ck * ε) →
    ‖iteratedFDeriv ℝ n (inwardInitialGraphMeanError J ε c ℓ N Λ G R Q) x‖ ≤
      (3 * C + Cr + Ck) * ε := by
  intro B U R₁ V Y₁ Y₂ hn hh hf hr hk
  let g := inwardInitialGraphMeanError 0 ε c ℓ N Λ G R Q
  let g' := inwardInitialGraphMeanError J ε c ℓ N Λ G R Q
  let a := fun y => angularMean (fun θ => inwardInitialRoundTilt 0 ε c N Λ R Q (θ, y) *
    R₁ (B (θ, y), (θ, y))) / ε ^ 2 - inwardInitialGamma 0 ε c N Λ R Q y
  let b := inwardInitialTangentialHessianError 0 ε c N Λ R Q
  let d := fun y => (fderiv ℝ (V Y₁) y (1, 0) + fderiv ℝ (V Y₂) y (0, 1)) / (2 * ε ^ 3) -
    inwardLeadingFluxDiv N Λ Q y / 2
  let r := fun y => angularMean (fun θ =>
    inwardInitialFlatModelResidual ε ℓ N Λ G R (B (θ, y), (θ, y))) / ε ^ 2
  have hB : ContDiff ℝ ∞ B :=
    (contDiff_const.add (contDiff_const.mul (hQ.add contDiff_const))).add
      (contDiff_const.mul hH)
  have hUs : ContDiff ℝ ∞ U := hR.comp (hB.prodMk contDiff_id)
  have hRa : ContDiff ℝ ∞ (fun z => R₁ (B z, z)) :=
    (contDiff_inwardTraceDirectional hR (1, 0)).comp (hB.prodMk contDiff_id)
  have hRes := contDiff_inwardInitialFlatModelResidual_on_graph (ℓ := ℓ) hG hR hQ hH hU
  have hr' : ContDiff ℝ ∞ r := (contDiff_inward_angularMean hRes).div_const _
  have hV (Y : Phase) : ContDiff ℝ ∞ (V Y) :=
    contDiff_inward_angularMean (hUs.mul (contDiff_inwardTraceDirectional hB Y))
  have hdir {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f) (v : Phase) :
      ContDiff ℝ ∞ (fun z => fderiv ℝ f z v) := contDiff_inwardTraceDirectional hf v
  have htilt : ContDiff ℝ ∞ (inwardInitialRoundTilt 0 ε c N Λ R Q) := by
    unfold inwardInitialRoundTilt inwardRoundTilt
    simp only [one_div, zero_pow (by decide : 2 ≠ 0), inv_zero, zero_mul, sub_zero]
    exact ((hB.sub (hUs.inv hU)).sub ((hdir hB _).div_const _)).add
      ((((hdir hB _).pow 2).add ((hdir hB _).pow 2)).div_const _)
  have hΓ : ContDiff ℝ ∞ (inwardInitialGamma 0 ε c N Λ R Q) :=
    ((contDiff_inward_angularMean htilt).div_const _).neg
  have ha : ContDiff ℝ ∞ a :=
    ((contDiff_inward_angularMean (htilt.mul hRa)).div_const _).sub hΓ
  have hsec {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f) (v : Phase) :
      ContDiff ℝ ∞ (fun z => graphSecond f z v) := hdir (hdir hf v) v
  have hslice {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f) (θ y v : Plane) :
      graphSecond (fun α => f (α, y)) θ v = graphSecond f (θ, y) (v, 0) := by
    unfold graphSecond
    simp_rw [fderiv_phase_slice (hf.differentiable (by simp))]
    exact fderiv_phase_slice ((hdir hf (v, 0)).differentiable (by simp)) θ y v
  have hmix (v w : Plane) : ContDiff ℝ ∞ (fun y =>
      angularMean (fun θ => fderiv ℝ Q (θ, y) (angularTime N, 0) *
        fderiv ℝ (fun z => fderiv ℝ Q z (0, w)) (θ, y) (v, 0))) :=
    contDiff_inward_angularMean ((hdir hQ _).mul (hdir (hdir hQ _) _))
  have hb : ContDiff ℝ ∞ b := by
    unfold b inwardInitialTangentialHessianError
    dsimp only
    simp_rw [hslice hQ, hslice hH, fderiv_phase_slice (hQ.differentiable (by simp))]
    have hW := (((((hdir hQ (angularTime N, 0)).pow 2).sub hQ).add
      (hdir hH (angularTime N, 0))).sub (((hdir hQ (angularX N Λ, 0)).pow 2).add
        ((hdir hQ (angularY N Λ, 0)).pow 2) |>.div_const (4 : ℝ))).sub
      ((contDiff_const (c := c)).add (hΓ.comp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : Phase → Plane))))
    have hflat := contDiff_inward_angularMean
      (hUs.mul ((hsec hB Y₁).add (hsec hB Y₂)))
    have hlead := contDiff_inward_angularMean
      ((hW.mul ((hsec hQ (angularX N Λ, 0)).add (hsec hQ (angularY N Λ, 0)))).add
        ((hdir hQ (angularTime N, 0)).mul
          ((hsec hH (angularX N Λ, 0)).add (hsec hH (angularY N Λ, 0)))))
    have hMixed := (contDiff_const (c := (2 : ℝ))).mul
      ((hmix (angularX N Λ) (1, 0)).add (hmix (angularY N Λ) (0, 1)))
    exact ((hflat.div_const (ε ^ 4)).sub (hlead.add hMixed)).div_const (4 : ℝ)
  have hslow {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) (w : Plane) :
      ContDiff ℝ ∞ (fun y => fderiv ℝ f y w) := contDiff_inwardTraceDirectional hf w
  have hflux : ContDiff ℝ ∞ (inwardLeadingFluxDiv N Λ Q) := by
    unfold inwardLeadingFluxDiv
    dsimp only
    exact (hslow (contDiff_inward_angularMean ((hdir hQ _).mul (hdir hQ _))) _).add
      (hslow (contDiff_inward_angularMean ((hdir hQ _).mul (hdir hQ _))) _)
  have hd : ContDiff ℝ ∞ d :=
    (((hslow (hV Y₁) (1, 0)).add (hslow (hV Y₂) (0, 1))).div_const _).sub (hflux.div_const _)
  have hg := inward_initial_graph_mean_error_flat_eq (G := G) (R := R) (ε := ε)
    (c := c) (ℓ := ℓ) (N := N) (Λ := Λ) (hQ.differentiable (by simp)) (hH.differentiable (by simp))
  change g = (fun y => (a y + b y) - d y - r y) at hg
  have hgs : ContDiff ℝ ∞ g := by rw [hg]; exact ((ha.add hb).sub hd).sub hr'
  have hfl : ‖iteratedFDeriv ℝ n g x‖ ≤ (3 * C + Cr) * ε := by
    have ha' : ContDiff ℝ n a := ha.of_le (by simp)
    have hb' : ContDiff ℝ n b := hb.of_le (by simp)
    have hd' : ContDiff ℝ n d := hd.of_le (by simp)
    rw [hg, fun_iteratedFDeriv_sub ((ha'.add hb').sub hd') (hr'.of_le (by simp)),
      fun_iteratedFDeriv_sub (ha'.add hb') hd', fun_iteratedFDeriv_add ha' hb']
    exact ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add hn hh)) hf)) hr)).trans_eq (by ring)
  have hcurv : ContDiff ℝ ∞ (fun y => g' y - g y) := by
    change ContDiff ℝ ∞ (fun y => inwardInitialGraphMeanError J ε c ℓ N Λ G R Q y -
      inwardInitialGraphMeanError 0 ε c ℓ N Λ G R Q y)
    rw [inward_initial_graph_mean_error_sub_flat_eq hε.ne' hG (hR.of_le (by simp))
      hQ hH hGR hQp hRp hGp hU]
    let P := fun y => angularMean (fun θ => G (B (θ, y), (θ, y)))
    have hP : ContDiff ℝ ∞ P := contDiff_inward_angularMean (hG.comp (hB.prodMk contDiff_id))
    change ContDiff ℝ ∞ (fun y => (1 / (4 * J ^ 2)) *
      (2 * (graphSecond P y y + 2 * fderiv ℝ P y y) / ε ^ 2 -
        angularMean (fun θ => inwardInitialRadialSquare ε c N Λ R Q (θ, y))))
    have h₁ := hP.fderiv_right (m := ∞) (by simp)
    have h₂ := h₁.fderiv_right (m := ∞) (by simp)
    have hY := (ε • inwardInitialPhaseLift ε N Λ).contDiff.comp
      (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : Phase → Plane))
    have hsq : ContDiff ℝ ∞ (inwardInitialRadialSquare ε c N Λ R Q) :=
      (((hQ.fderiv_right (m := ∞) (by simp)).clm_apply hY).add
        (contDiff_const.mul ((hH.fderiv_right (m := ∞) (by simp)).clm_apply hY))).pow 2
    simp_rw [graphSecond_eq_fderiv_fderiv hP]
    exact contDiff_const.mul ((((contDiff_const.mul
      (((h₂.clm_apply contDiff_id).clm_apply contDiff_id).add
        (contDiff_const.mul (h₁.clm_apply contDiff_id)))).div_const _).sub
      (contDiff_inward_angularMean hsq)))
  have he : g' = fun y => g y + (g' y - g y) := funext fun y => by ring
  change ‖iteratedFDeriv ℝ n g' x‖ ≤ _
  rw [he, fun_iteratedFDeriv_add (hgs.of_le (by simp)) (hcurv.of_le (by simp))]
  exact ((norm_add_le _ _).trans (add_le_add hfl hk)).trans_eq (by ring)

/-- All three error scales fit within a fixed positive packet margin for
small positive epsilon. The threshold depends only on the budget constants
and the prescribed margin. -/
theorem eventually_inward_packet_mean_error_budget
    {aStar scale : ℝ} (haStar : 0 < aStar) (hscale : 0 < scale) (Cg Cd Ct : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      Cg * ε + Cd * ε ^ (59 / 64 : ℝ) + Ct * ε ^ (1 / 256 : ℝ) / 2 ≤ (aStar / 4) / scale := by
  let f := fun ε : ℝ => Cg * ε + Cd * ε ^ (59 / 64 : ℝ) + Ct * ε ^ (1 / 256 : ℝ) / 2
  have hf : Continuous f :=
    ((continuous_const.mul continuous_id).add
      (continuous_const.mul (Real.continuous_rpow_const (by norm_num)))).add
      ((continuous_const.mul (Real.continuous_rpow_const (by norm_num))).div_const _)
  have hf₀ : f 0 = 0 := by
    simp only [f, mul_zero, Real.zero_rpow (by norm_num : (59 / 64 : ℝ) ≠ 0),
      Real.zero_rpow (by norm_num : (1 / 256 : ℝ) ≠ 0), add_zero, zero_div]
  have ht₀ : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) := hf.continuousAt.continuousWithinAt
  have hlim : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by simpa only [hf₀] using ht₀
  exact (hlim.eventually (Iio_mem_nhds (by positivity : 0 < (aStar / 4) / scale))).mono
    (fun _ h => h.le)

/-- An ambient cubic-order residual bound gives a first-order normalized
mean on the actual height. The height map is differentiated with the angle
held fixed and only its positive-order jets enter the composition estimate. -/
theorem norm_iteratedFDeriv_inward_initial_flat_residual_mean_le_of_ambient
    {G R : ℝ × Phase → ℝ} {Q : Phase → ℝ} {ε c ℓ C D : ℝ} {N Λ : ℕ}
    (hε : 0 < ε) (hG : ContDiff ℝ ∞ G) (hR : ContDiff ℝ ∞ R) (hQ : ContDiff ℝ ∞ Q)
    (hH : ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q))
    (hU : ∀ z, R (inwardInitialHeight ε c N Λ R Q z, z) ≠ 0) (n : ℕ) (x : Plane) :
    let height (θ : Plane) (y : Plane) :=
      (inwardInitialHeight ε c N Λ R Q (θ, y), (θ, y))
    let F := inwardInitialFlatModelResidual ε ℓ N Λ G R
    (∀ θ : Plane, ∀ j ≤ n, ‖iteratedFDeriv ℝ j F (height θ x)‖ ≤ C * ε ^ 3) →
    (∀ (θ : Plane) (j : ℕ), 1 ≤ j → j ≤ n → ‖iteratedFDeriv ℝ j (height θ) x‖ ≤ D ^ j) →
    ‖iteratedFDeriv ℝ n (fun y => angularMean (fun θ => F (height θ y)) / ε ^ 2) x‖ ≤
      ((n.factorial : ℝ) * C * D ^ n) * ε := by
  intro height F hF hheight
  let s : Set (ℝ × Phase) := {z | R z ≠ 0}
  have hs : IsOpen s := hR.continuous.isOpen_preimage _ isClosed_singleton.isOpen_compl
  have hFs : ContDiffOn ℝ ∞ F s := by
    have hdir (v : ℝ × Phase) := (contDiff_inwardTraceDirectional hR v).contDiffOn (s := s)
    have hsec (v : ℝ × Phase) :=
      (contDiff_inwardTraceDirectional (contDiff_inwardTraceDirectional hG v) v).contDiffOn (s := s)
    have hI : ContDiffOn ℝ ∞ (fun z => (R z)⁻¹) s :=
      hR.contDiffOn.inv (fun z hz => hz)
    unfold F inwardInitialFlatModelResidual flatGraphResidual
    simp only [one_div]
    exact ((((hdir _).div_const _).add ((contDiffOn_fst.sub hI).mul (hdir _))).add
      contDiffOn_const).add (((hsec _).add (hsec _)).div_const _)
  have hB : ContDiff ℝ ∞ (inwardInitialHeight ε c N Λ R Q) :=
    (contDiff_const.add (contDiff_const.mul (hQ.add contDiff_const))).add
      (contDiff_const.mul hH)
  refine norm_iteratedFDeriv_inward_initial_flat_residual_mean_le hε hG hR hQ hH hU n x ?_
  intro θ
  have hp : ContDiff ℝ ∞ (fun y : Plane => (θ, y)) := contDiff_const.prodMk contDiff_id
  have hh : ContDiff ℝ ∞ (height θ) := (hB.comp hp).prodMk hp
  have hmaps : MapsTo (height θ) univ s := fun y _ => hU (θ, y)
  have hj (j : ℕ) (hj : j ≤ n) :
      ‖iteratedFDerivWithin ℝ j F s (height θ x)‖ ≤ C * ε ^ 3 := by
    rw [iteratedFDerivWithin_of_isOpen _ hs (hmaps (mem_univ x))]
    exact hF θ j hj
  have h := norm_iteratedFDerivWithin_comp_le hFs hh.contDiffOn (by simp)
    hs.uniqueDiffOn uniqueDiffOn_univ hmaps (mem_univ x) hj (by
      intro j hj hjn
      rw [iteratedFDerivWithin_univ]
      exact hheight θ j hj hjn)
  rw [iteratedFDerivWithin_univ] at h
  exact h.trans_eq (by ring)

/-- Fixed jet budgets on the profiles, radius-one potential and height
segment give a first-order curvature bound for the rounded physical radius. -/
theorem eventually_inward_initial_curvature_le_of_uniform_trace_jets
    {ℓ U V B M : ℝ} (hℓ : 0 < ℓ) (hU : 0 ≤ U) (hV : 0 ≤ V) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (N Λ n loss : ℕ) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ α : ℝ, 0 < α →
      |1 / α - ε ^ 2 * ℓ * Real.exp (1 / ε)| ≤ 1 / 2 →
    ∀ (c : ℝ) (G R : ℝ × Phase → ℝ) (Q : Phase → ℝ) (x : Plane),
    let J := nullSphereRadius (α * (ε ^ 2 * ℓ))
    let H := inwardInitialCorrector ε c N Λ R Q
    let A := fun z => Q z + c + ε * H z
    ContDiff ℝ ∞ G → ContDiff ℝ ∞ R → ContDiff ℝ ∞ Q → ContDiff ℝ ∞ H →
    (∀ z, R z = 2 * fderiv ℝ G z (1, 0)) → InwardPhasePeriodic Q →
    (∀ κ, InwardPhasePeriodic (fun z => R (κ, z))) →
    (∀ κ, InwardPhasePeriodic (fun z => G (κ, z))) →
    (∀ z, R (inwardInitialHeight ε c N Λ R Q z, z) ≠ 0) →
    frameChartPlanarNorm x ≤ (ε ^ loss)⁻¹ →
    (∀ θ : Plane, ∀ k ≤ n + 1, ‖iteratedFDeriv ℝ k Q (θ, x)‖ ≤ M) →
    (∀ θ : Plane, ∀ k ≤ n + 1, ‖iteratedFDeriv ℝ k H (θ, x)‖ ≤ M) →
    (∀ θ : Plane, ∀ k ≤ n + 2, ‖iteratedFDeriv ℝ k (fun y => A (θ, y)) x‖ ≤ U) →
    (∀ θ : Plane, ∀ k ≤ n + 2, ‖iteratedFDeriv ℝ k (fun y => G (1, (θ, y))) x‖ ≤ B) →
    (∀ θ : Plane, ∀ t ∈ Icc (0 : ℝ) 1, ∀ k ≤ n + 2,
      ‖iteratedFDeriv ℝ k (fun y => R (1 + t * (ε ^ 2 * A (θ, y)), (θ, y))) x‖ ≤ V) →
    (∀ θ : Plane, ‖iteratedFDeriv ℝ n (fun y =>
      (inwardInitialRoundTilt J ε c N Λ R Q (θ, y) / ε ^ 2 +
        inwardInitialGamma J ε c N Λ R Q y) -
      (inwardInitialRoundTilt 0 ε c N Λ R Q (θ, y) / ε ^ 2 +
        inwardInitialGamma 0 ε c N Λ R Q y)) x‖ ≤ ε) ∧
    ‖iteratedFDeriv ℝ n (fun y => inwardInitialGraphMeanError J ε c ℓ N Λ G R Q y -
      inwardInitialGraphMeanError 0 ε c ℓ N Λ G R Q y) x‖ ≤ ε := by
  have hδ : 0 < (M + 1)⁻¹ := inv_pos.mpr (by positivity)
  filter_upwards [eventually_inward_initial_curvature_le_pow_of_trace_velocity
    hℓ hU hV hB N Λ n loss 1,
    self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    nhdsWithin_le_nhds (Iio_mem_nhds (lt_min zero_lt_one hδ))]
    with ε hcurv he hδ'
  intro α hα hround c G R Q x J H A hG hR hQ hH hGR hQp hRp hGp hU₀ hx hQj hHj hAj htrace hvel
  have he₀ : 0 < ε := he
  have he₁ : ε ≤ 1 := (lt_min_iff.mp hδ').1.le
  have heM : ε < (M + 1)⁻¹ := (lt_min_iff.mp hδ').2
  have hlarge : M ≤ (ε ^ (loss + 1))⁻¹ := by
    have hpow : ε ^ (loss + 1) ≤ ε := by
      simpa only [pow_one] using pow_le_pow_of_le_one he₀.le he₁ (show 1 ≤ loss + 1 by omega)
    have hmid := (inv_lt_inv₀ hδ he₀).2 heM
    rw [inv_inv] at hmid
    exact (le_add_of_nonneg_right zero_le_one).trans (hmid.le.trans
      ((inv_le_inv₀ he₀ (pow_pos he₀ _)).2 hpow))
  simpa only [pow_one] using hcurv α hα hround c G R Q x hG hR hQ hH hGR hQp hRp hGp hU₀ hx
    (fun θ j hj => (hQj θ j hj).trans hlarge) (fun θ j hj => (hHj θ j hj).trans hlarge)
    hAj htrace hvel

/-- The packet envelope theorem and its first jet supply the leading
margin for the cubic graph. The upper bound uses the packet's normalized
correction bound at the same spherical point. -/
theorem InwardPacketData.inward_initial_gamma_bounds
    {N Λ : ℕ} {aStar J D d : ℝ} (P : InwardPacketData N Λ aStar J D d)
    {G R : ℝ × Phase → ℝ} {Q : Phase → ℝ} {H₀ F : Plane → ℝ}
    {ε c Gb B CF Cg Cd Ct : ℝ} (hN : 1 ≤ N) (hΛ : 4 ≤ Λ) (haStar : 0 < aStar)
    (hlarge : 40 * (245760 : ℝ) ^ 2 * B / aStar ≤ Λ)
    (hε : 0 < ε) (hG : ContDiff ℝ ∞ G) (hR : ContDiff ℝ ∞ R) (hQ : ContDiff ℝ ∞ Q)
    (hH : ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q))
    (hGR : ∀ z, R z = 2 * fderiv ℝ G z (1, 0)) (hQp : InwardPhasePeriodic Q)
    (hRp : ∀ κ, InwardPhasePeriodic (fun z => R (κ, z)))
    (hGp : ∀ κ, InwardPhasePeriodic (fun z => G (κ, z)))
    (hU : ∀ z, R (inwardInitialHeight ε c N Λ R Q z, z) ≠ 0) (hH₀ : ContDiff ℝ 2 H₀)
    (k : Fin P.count) (z : UnitSphere) (hz : dist z (P.centers k) ≤ 3 * D / J) :
    let s := (Λ : ℝ) ^ 2 * (N : ℝ)
    let x := frameProjection (P.centers k) (J • (z : Space))
    let lam := P.envelope k
    let ℓ := (aStar / 16) / s
    let W := fun y => angularMean (fun θ => G (inwardInitialHeight ε c N Λ R Q (θ, y), (θ, y))) -
      (Gb + ε ^ 2 * (H₀ y + c / 2))
    (∀ y, (fun θ => Q (θ, y)) = angularPotential N (245760 * lam y / s)) →
    ‖iteratedFDeriv ℝ 1 lam x‖ ≤ B →
    |s * P.correction z| ≤ CF →
    F x = P.correction z →
    |inwardInitialGraphMeanError J ε c ℓ N Λ G R Q x| ≤ Cg * ε →
    |inwardRoundLaplacian J 1 W x (1, 0) (0, 1) x / (2 * ε ^ 2)| ≤ Cd * ε ^ (59 / 64 : ℝ) →
    |inwardRoundLaplacian J 1 H₀ x (1, 0) (0, 1) x - F x| ≤ Ct * ε ^ (1 / 256 : ℝ) →
    Cg * ε + Cd * ε ^ (59 / 64 : ℝ) + Ct * ε ^ (1 / 256 : ℝ) / 2 ≤ (aStar / 4) / s →
    (aStar / 4) / s ≤ inwardInitialGamma J ε c N Λ R Q x ∧
      inwardInitialGamma J ε c N Λ R Q x ≤ ((245760 : ℝ) ^ 3 / 2 + CF / 2 + aStar / 2) / s := by
  intro s x lam ℓ W hQform hB hCF hF hg hd ht hsmall
  have hΛr : (4 : ℝ) ≤ Λ := Nat.cast_le.mpr hΛ
  have hΛ₀ : 0 < (Λ : ℝ) := (by norm_num : (0 : ℝ) < 4).trans_le hΛr
  have hN₀ : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hs : 0 < s := mul_pos (sq_pos_of_pos hΛ₀) hN₀
  have hlam := P.envelope_range k x
  have hdir (v : Plane) (hv : ‖v‖ = 1) : |fderiv ℝ lam x v| ≤ B := by
    rw [← Real.norm_eq_abs]
    refine ((fderiv ℝ lam x).le_opNorm v).trans ?_
    rw [hv, mul_one, ← norm_iteratedFDeriv_one]
    exact hB
  have hflux := abs_angular_flux_divergence_le hN hΛr (P.envelope_smooth k)
    (by rw [abs_of_nonneg hlam.1]; exact hlam.2) (hdir (1, 0) (by norm_num [Prod.norm_def]))
    (hdir (0, 1) (by norm_num [Prod.norm_def]))
  have hbudget : 40 * (245760 : ℝ) ^ 2 * B / ((Λ : ℝ) ^ 3 * N) ≤ aStar / s := by
    calc
      _ ≤ (Λ : ℝ) * aStar / ((Λ : ℝ) ^ 3 * N) :=
        div_le_div_of_nonneg_right ((div_le_iff₀ haStar).mp hlarge) (by positivity)
      _ = _ := by dsimp only [s]; field_simp [hΛ₀.ne', hN₀.ne']
  have hflux' : |inwardLeadingFluxDiv N Λ Q x| ≤ aStar / s := by
    rw [inwardLeadingFluxDiv_eq_angularFlux (hQ.differentiable (by simp)) hQform x]
    exact hflux.trans hbudget
  have hcorrection : |F x| ≤ CF / s := by
    apply (le_div_iff₀ hs).2
    rw [hF, mul_comm, ← abs_of_pos hs, ← abs_mul]
    exact hCF
  have hsign := P.envelope_sign k z hz
  have hℓ : 0 ≤ ℓ := div_nonneg (by positivity) hs.le
  refine inward_initial_gamma_bounds_of_packet_heat_trace hN hΛr haStar hε hℓ hG hR hQ hH hGR
    hQp hRp hGp hU hH₀ (hQform x) hlam hcorrection hflux' ?_ hg hd ht hsmall
  rw [hF]
  exact hsign

/-- On an open independent-phase chart, the within-jet residual budget
of a history restricts to the cubic height and gives a normalized mean
of order epsilon. -/
theorem norm_iteratedFDeriv_inward_initial_flat_residual_mean_le_of_open_chart
    {G R : ℝ × Phase → ℝ} {Q : Phase → ℝ} {ε c ℓ C D : ℝ} {N Λ : ℕ}
    (hε : 0 < ε) (hG : ContDiff ℝ ∞ G) (hR : ContDiff ℝ ∞ R) (hQ : ContDiff ℝ ∞ Q)
    (hH : ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q))
    (hU : ∀ z, R (inwardInitialHeight ε c N Λ R Q z, z) ≠ 0) (n : ℕ) (x : Plane)
    {s : Set InwardIndependentPoint} (hs : IsOpen s) :
    let height (θ : Plane) (y : Plane) :=
      (inwardInitialHeight ε c N Λ R Q (θ, y), (θ, y))
    let F := inwardInitialFlatModelResidual ε ℓ N Λ G R
    (∀ θ : Plane, (θ, (height θ x).1, x) ∈ s) →
    (∀ θ : Plane, ∀ j ≤ n,
      ‖iteratedFDerivWithin ℝ j F {w | (w.2.1, w.1, w.2.2) ∈ s} (height θ x)‖ ≤ C * ε ^ 3) →
    (∀ (θ : Plane) (j : ℕ), 1 ≤ j → j ≤ n → ‖iteratedFDeriv ℝ j (height θ) x‖ ≤ D ^ j) →
    ‖iteratedFDeriv ℝ n (fun y => angularMean (fun θ => F (height θ y)) / ε ^ 2) x‖ ≤
      ((n.factorial : ℝ) * C * D ^ n) * ε := by
  intro height F hmem hF hheight
  have ht : IsOpen {w : ℝ × Phase | (w.2.1, w.1, w.2.2) ∈ s} :=
    hs.preimage (continuous_snd.fst.prodMk (continuous_fst.prodMk continuous_snd.snd))
  refine norm_iteratedFDeriv_inward_initial_flat_residual_mean_le_of_ambient
    hε hG hR hQ hH hU n x (fun θ j hj => ?_) hheight
  rw [← iteratedFDerivWithin_of_isOpen j ht (show height θ x ∈
    {w : ℝ × Phase | (w.2.1, w.1, w.2.2) ∈ s} from hmem θ)]
  exact hF θ j hj

namespace InwardSequenceStage

open Polynomial

variable {ι : Type*} {a J D d D₁ : ι → ℝ} {aStar : ℝ} {N Λ M : ℕ}
variable {hN : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ} {ℓ : ℝ}
variable (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))
variable {p : ∀ u k, InitialProfile (a u) (incidentLabels hN hΛ) ((P u).envelope k)}
variable {S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count)}
variable (hist : ∀ u, History (fun _ : Unit ↦ P u) (fun _ ↦ D₁ u) hN hΛ
  (fun _ ↦ p u) c ℓ M (S u))
variable (ha : ∀ u, a u ∈ Icc (1 / 2 : ℝ) 1)
variable (hc : c 0 = 1)
variable (hrec : ∀ j : ℕ, 0 < j →
  (j : ℝ) * radialStationaryLogCoeff c j = c j - (if j = 1 then 2 else 0))
variable (hforcing : ∀ u k,
  let A := incidentLabels hN hΛ
  resonantModes A.P A.d Λ (firstInwardForcing A.P A.d Λ (p u k).F0 (p u k).qIn) = 0)
variable (hquarter : ∀ u k (j : AngularIndex N), ∀ t ∈ Ici (a u), ∀ y,
  |angularTemporal N j * incidentAmplitude N Λ ((P u).envelope k) y *
    burgIntegral (angularDamping N Λ j) t| ≤ 1 / 4)
variable (hD : ∀ u, 1 ≤ D u) (hJ : ∀ u, 12 * D u ≤ J u) (hD₁ : ∀ u, 1 ≤ D₁ u)
variable (H₀ : ∀ u, InwardSmoothBackground (a u))
variable (hinit : ∀ u,
  let A := incidentLabels hN hΛ
  let V := fun k (_ : ℕ) ↦ (H₀ u).chart ((P u).centers k)
    (P u).chart_pos (P u).chart_lt (P u).chart_inside
  let F := fun k ↦ (p u k).firstInwardInput
  let Gb := radialPotentialCoeff (a u) c ℓ
  let R := fun k ↦ inwardResonantKnownResidual A ℓ 2 (F k) (V k) Gb
  ∃ hR : ∀ k, RapidProfile (a u) univ (R k).representative,
    let G := fun k ↦ inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ 2
      (inwardAxialPotentialUpdate A.P A.d Λ 2 (F k) (V k) Gb) (V k) Gb
      (IncidentLabels.incidentTransportVelocity hN hΛ ((P u).envelope_smooth k)
        ((P u).envelope_compact k) (hquarter u k)
        ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans (ha u).1) (hR k))
    S u 0 = initial (fun _ : Unit ↦ P u) (fun _ ↦ p u)
      (fun _ k ↦ G k 1) (fun _ k ↦ G k 2) (fun _ ↦ H₀ u))
variable (hfirst : ∀ u, SolvesInwardSphericalHeat (J u)
  (globalFirstHeatSource N Λ (P u).centers (P u).envelope (P u).radius_ge_one (hD u)) (H₀ u))
variable (hdiag : ∀ u k (t : ℝ), a u < t → ∀ w,
  incidentHeatSource N Λ ((P u).envelope k) t w 0 =
    slowIncidentSource Finset.univ (fun _ ↦ incidentAmplitude N Λ ((P u).envelope k))
      (incidentVelocity N Λ) (angularDamping N Λ) t w)
variable (B : ℕ → ℝ)
variable (hB : ∀ u k n y, ‖iteratedFDeriv ℝ n ((P u).envelope k) y‖ ≤ B n)
variable (hfast₀ : ∀ n j b s : ℕ, ∃ C ≥ (0 : ℝ), ∀ u k m, m ≤ 2 →
      ∀ l ≤ n, ∀ w ≤ j, ∀ z : profileDomain (a u),
        profileSlowWeight (tsupport ((P u).envelope k)) b s z * ((S u 0).fast () k m).jetSeminorm l w z ≤
          C * D₁ u ^ (8 * m))
variable (hslow₀ : ∀ n b : ℕ, ∃ C ≥ (0 : ℝ), ∀ u l (w : List (Fin 3 × Fin 3)),
      l + w.length ≤ n → ∀ t ≥ a u, ∀ y : UnitSphere,
        |scaledSphereWord (J u) w (fun x ↦ iteratedDerivWithin l
          (fun s ↦ ((S u 0).slow () 0).value (s, x)) (Ici (a u)) t) y| ≤
          C * D₁ u ^ 2 / (1 + t / D₁ u ^ 2) ^ b)

variable {ε α : ι → ℝ} (hℓ : 0 < ℓ)
variable (hchartScale : ∀ u, D u = ε u ^ (-(1 / 256 : ℝ)))
variable (hheatScale : ∀ u, D₁ u = ε u ^ (-(1 / 128 : ℝ)))
variable (hradius : ∀ u, J u = nullSphereRadius (α u * (ε u ^ 2 * ℓ)))

include hist hc hrec hforcing hquarter hD hJ hD₁ H₀ hinit hfirst hdiag B hB hfast₀ hslow₀
  hℓ hchartScale hheatScale hradius in
/-- At the selected finite history stage, the independent-phase core
estimate with accuracy three gives an order-one normalized residual on
the cubic graph. The open set keeps the within derivatives equal to the
ordinary derivatives at each evaluated height. -/
theorem History.exists_norm_iteratedFDeriv_inward_cubic_residual_mean_le
    {m : ℕ} (hm : 1 ≤ m) (n : ℕ) (loss B₀ K₀ Dh : ℝ) (hDh : 0 ≤ Dh) (hB₀ : 1 ≤ B₀) (hK₀ : 1 ≤ K₀)
    (hloss : 0 ≤ loss) (hdepth : 3 + loss * (2 * n + 1 : ℕ) ≤ ((m + 1 : ℕ) : ℝ))
    (hr : inwardCoreResidualStage n 3 ≤ 2 * m - 2) (hrM : 2 * m - 2 ≤ M)
    (v : ι → ℝ → ℝ) (hε : ∀ u, 0 < ε u)
    (hα : ∀ u, 0 < α u) (hα₁ : ∀ u, α u < 1 / 2)
    (hround : ∀ u, |1 / α u - ε u ^ 2 * ℓ * Real.exp (1 / ε u)| ≤ 1 / 2)
    (hv : ∀ u, ContDiff ℝ ∞ (v u))
    (hode : ∀ u t, 0 < t →
      DifferentiableAt ℝ (v u) t ∧ 0 < v u t ∧ v u t < 1 - α u ∧ 0 < deriv (v u) t ∧
        ((1 - (1 + 2 * α u) * (v u t) ^ 2) / (1 - (v u t) ^ 2)) * deriv (v u) t =
          2 * (1 - α u) - 2 * v u t * (Real.cosh t / Real.sinh t))
    (hcmp : ∀ u t, 0 < t → (1 - α u) * radialReference t ≤ v u t ∧ v u t ≤ radialReference t) :
    ∃ C ≥ (0 : ℝ), ∃ η > (0 : ℝ), ∀ u, ε u < η →
      ∀ k (y : UnitSphere), dist y ((P u).centers k) ≤ 3 * D u / J u →
        ∀ {s : Set InwardIndependentPoint}, IsOpen s →
        s ⊆ univ ×ˢ (Icc (a u) 2 ×ˢ univ) →
        ∀ {G R : ℝ × Phase → ℝ} {Q : Phase → ℝ} {c₀ : ℝ},
          ContDiff ℝ ∞ G → ContDiff ℝ ∞ R → ContDiff ℝ ∞ Q →
          ContDiff ℝ ∞ (inwardInitialCorrector (ε u) c₀ N Λ R Q) →
          (∀ w, R w = 2 * fderiv ℝ G w (1, 0)) →
          (∀ z, R (inwardInitialHeight (ε u) c₀ N Λ R Q z, z) ≠ 0) →
          let r := 2 * m - 2
          let D' := incidentLabels hN hΛ
          let F := truncateProfile (r + 3) ((S u r).fast () k)
          let H := truncateProfile (r + 1) (fun l ↦ ((S u r).slow () l).chart
            ((P u).centers k) (P u).chart_pos (P u).chart_lt (P u).chart_inside)
          let C₀ := inwardIndependentPolynomial D'.d (ε u)
            (X ^ 2 * profilePolynomial (2 * (m + 1)) (fun j ↦ H j + F j))
          let Gb := inwardRadialPotential (α u) (ε u ^ 2 * ℓ) (v u)
          let Gt := inwardIndependentPotential (2 * (m + 1)) D'.d (ε u) F H (radialPotentialCoeff (a u) c ℓ)
          let Δ := fun t ↦ Gb t - inwardRadialTaylorPotential c ℓ (ε u) (m + 1) t
          let g := fun w : InwardIndependentPoint ↦ Gt w + Δ w.2.1
          let er : InwardIndependentPoint := (0, 1, 0)
          let R₀ := fun w ↦ 2 * inwardIndependentDeriv (a u) er g w
          let R₁ := fun w ↦ 2 * inwardIndependentDeriv (a u) er Gt w
          let R₁κ := inwardIndependentDeriv (a u) er R₁
          let x := frameProjection ((P u).centers k) (J u • (y : Space))
          let height (θ w : Plane) :=
            (inwardInitialHeight (ε u) c₀ N Λ R Q (θ, w), (θ, w))
          let z (θ : Plane) : InwardIndependentPoint := (θ, (height θ x).1, x)
          EqOn (fun w : InwardIndependentPoint ↦ Gb w.2.1 + C₀ w)
            (fun w ↦ G (w.2.1, (w.1, w.2.2))) s →
          (∀ w ∈ s, K₀⁻¹ ≤ R₀ w ∧ K₀⁻¹ ≤ R₁ w) →
          (∀ θ : Plane, z θ ∈ s) →
          (∀ θ : Plane, ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i
              (fun w : InwardIndependentPoint ↦ w.2.1) s (z θ)‖ ≤ B₀ * ε u ^ (-loss) ∧
            ‖iteratedFDerivWithin ℝ i R₀ s (z θ)‖ ≤ B₀ * ε u ^ (-loss) ∧
            ‖iteratedFDerivWithin ℝ i R₁ s (z θ)‖ ≤ B₀ * ε u ^ (-loss) ∧
            ‖iteratedFDerivWithin ℝ i R₁κ s (z θ)‖ ≤ B₀ * ε u ^ (-loss)) →
          (∀ (θ : Plane) (i : ℕ), 1 ≤ i → i ≤ n →
            ‖iteratedFDeriv ℝ i (height θ) x‖ ≤ Dh ^ i) →
          ‖iteratedFDeriv ℝ n (fun w => angularMean (fun θ =>
            inwardInitialFlatModelResidual (ε u) ℓ N Λ G R (height θ w)) / ε u ^ 2) x‖ ≤ C * ε u := by
  obtain ⟨C, hC, η, hη, hres⟩ :=
    History.exists_norm_iteratedFDerivWithin_inwardInitialFlatModelResidual_le
      P hist ha hc hrec hforcing hquarter hD hJ hD₁ H₀ hinit hfirst hdiag B hB hfast₀ hslow₀
      hℓ hchartScale hheatScale hradius hm n 3 loss B₀ K₀ hB₀ hK₀ hloss hdepth hr hrM
      v hε hα hα₁ hround hv hode hcmp
  refine ⟨(n.factorial : ℝ) * C * Dh ^ n, by positivity, η, hη, ?_⟩
  intro u hu k y hy s hs hsub G R Q c₀ hG hR hQ hH hGR hU
    r D' F H C₀ Gb Gt Δ g er R₀ R₁ R₁κ x height z hchart hmargin hmem hb hh
  refine norm_iteratedFDeriv_inward_initial_flat_residual_mean_le_of_open_chart
    (hε u) hG hR hQ hH hU n x hs hmem (fun θ i hi => ?_) hh
  let κ : Ici (a u) := ⟨(height θ x).1, (hsub (hmem θ)).2.1.1⟩
  have hκ : (κ : ℝ) ≤ 2 := (hsub (hmem θ)).2.1.2
  have hr := hres u hu k θ κ y hκ hy hs.uniqueDiffOn hsub (hmem θ)
    hG hR hGR hchart hmargin (hb θ) i hi
  rw [← Real.rpow_natCast (ε u) 3]
  exact hr

end InwardSequenceStage


end NLW
