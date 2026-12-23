module

public import NLW.Angular.InwardMeanError
public import NLW.Angular.InwardInitialRoundDefect
public import NLW.Angular.InwardVaryTrace
public import NLW.Angular.InwardCoreResidual
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Initial inward graph error on a packet chart -/

public section

open scoped BigOperators ContDiff Interval Topology

namespace NLW

local notation "Plane" => ℝ × ℝ
local notation "Phase" => Plane × Plane

private def jets {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (n : ℕ) (x : X) (f : X → ℝ) (C : ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ k ≤ n, ‖iteratedFDeriv ℝ k f x‖ ≤ C

private theorem jets.add {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {x : X} {f g : X → ℝ} {C D : ℝ}
    (hf : jets n x f C) (hg : jets n x g D) :
    jets n x (fun y => f y + g y) (C + D) := by
  refine ⟨hf.1.add hg.1, fun k hk => ?_⟩
  rw [fun_iteratedFDeriv_add (hf.1.of_le (by simp)) (hg.1.of_le (by simp))]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 k hk) (hg.2 k hk))

private theorem jets.sub {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {x : X} {f g : X → ℝ} {C D : ℝ}
    (hf : jets n x f C) (hg : jets n x g D) :
    jets n x (fun y => f y - g y) (C + D) := by
  refine ⟨hf.1.sub hg.1, fun k hk => ?_⟩
  rw [fun_iteratedFDeriv_sub (hf.1.of_le (by simp)) (hg.1.of_le (by simp))]
  exact (norm_sub_le _ _).trans (add_le_add (hf.2 k hk) (hg.2 k hk))

private theorem jets.const_mul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {x : X} {f : X → ℝ} {C : ℝ} (hf : jets n x f C) (a : ℝ) :
    jets n x (fun y => a * f y) (|a| * C) := by
  refine ⟨contDiff_const.mul hf.1, fun k hk => ?_⟩
  change ‖iteratedFDeriv ℝ k (fun y => a • f y) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (hf.1.contDiffAt.of_le (by simp)), norm_smul,
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hf.2 k hk) (abs_nonneg _)

private theorem jets.mul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {x : X} {f g : X → ℝ} {C D : ℝ}
    (hf : jets n x f C) (hg : jets n x g D) :
    jets n x (fun y => f y * g y) ((2 : ℝ) ^ n * (C * D)) := by
  have hC := (norm_nonneg _).trans (hf.2 0 (Nat.zero_le n))
  have hD := (norm_nonneg _).trans (hg.2 0 (Nat.zero_le n))
  refine ⟨hf.1.mul hg.1, fun k hk => ?_⟩
  refine (norm_iteratedFDeriv_mul_le hf.1 hg.1 x (by simp)).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (C * D) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hf.2 i (hi'.trans hk)) (hg.2 (k - i) ((Nat.sub_le _ _).trans hk))
          (norm_nonneg _) hC) (Nat.cast_nonneg _)
    _ = 2 ^ k * (C * D) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (mul_nonneg hC hD)

private theorem jets.mean {n : ℕ} {x : Plane} {f : Phase → ℝ} {C : ℝ}
    (hf : ContDiff ℝ ∞ f) (hb : ∀ θ : Plane, jets n x (fun y => f (θ, y)) C) :
    jets n x (fun y => angularMean (fun θ => f (θ, y))) C :=
  ⟨contDiff_inward_angularMean hf, fun k hk =>
    norm_iteratedFDeriv_angularMean_slices_le hf k x (fun a b _ _ => (hb (a, b)).2 k hk)⟩

private theorem slice_smooth {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f) (θ : Plane) :
    ContDiff ℝ ∞ (fun y => f (θ, y)) :=
  hf.comp (contDiff_const.prodMk contDiff_id)

private theorem jets.mono {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {x : X} {f : X → ℝ} {C D : ℝ} (h : jets n x f C) (hle : C ≤ D) :
    jets n x f D :=
  ⟨h.1, fun k hk => (h.2 k hk).trans hle⟩

/-- The normalized quadratic tilt has bounded jets once the second velocity
coefficient has bounded jets. The linear velocity term cancels before
differentiation, so the estimate has no inverse powers of epsilon. -/
theorem norm_iteratedFDeriv_inwardQuadraticNormalizedTilt_le
    {ε c : ℝ} {P Λ : ℕ} {R : ℝ × Phase → ℝ} {Q : Phase → ℝ}
    (hε : ε ≠ 0) (hR : ContDiff ℝ ∞ R) (hQ : ContDiff ℝ ∞ Q)
    (n : ℕ) (x : Phase) {Cq CW CI CA C₁ C₂ : ℝ} :
    let U := fun p => R (1 + ε ^ 2 * (Q p + c), p)
    let q := inwardTraceDirectional (0, (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ))) Q
    let W := fun p => (U p - (1 + ε * q p)) / ε ^ 2
    let g := inwardTiltAngular ε P Λ Q
    (∀ p, U p ≠ 0) →
    (∀ i ≤ n, ‖iteratedFDeriv ℝ i q x‖ ≤ Cq) →
    (∀ i ≤ n, ‖iteratedFDeriv ℝ i W x‖ ≤ CW) →
    (∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun p => (U p)⁻¹) x‖ ≤ CI) →
    (∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun p => Q p + c) x‖ ≤ CA) →
    (∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun p => (g p).1) x‖ ≤ C₁) →
    (∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun p => (g p).2) x‖ ≤ C₂) →
    ‖iteratedFDeriv ℝ n (inwardQuadraticNormalizedTilt ε c P Λ R Q) x‖ ≤
      CA + (2 : ℝ) ^ n * ((CW + (2 : ℝ) ^ n * (Cq * (Cq + |ε| * CW))) * CI) +
        |(1 / 4 : ℝ)| * ((2 : ℝ) ^ n * (C₁ * C₁) + (2 : ℝ) ^ n * (C₂ * C₂)) := by
  intro U q W g hU hq hW hI hA h₁ h₂
  have hAs : ContDiff ℝ ∞ (fun p => Q p + c) := hQ.add contDiff_const
  have hUs : ContDiff ℝ ∞ U :=
    hR.comp ((contDiff_const.add (contDiff_const.mul hAs)).prodMk contDiff_id)
  have hqs : ContDiff ℝ ∞ q := contDiff_inwardTraceDirectional hQ _
  have hWs : ContDiff ℝ ∞ W :=
    (hUs.sub (contDiff_const.add (contDiff_const.mul hqs))).div_const _
  have hIj : jets n x (fun p => (U p)⁻¹) CI := ⟨hUs.inv hU, hI⟩
  have hAj : jets n x (fun p => Q p + c) CA := ⟨hAs, hA⟩
  have hqj : jets n x q Cq := ⟨hqs, hq⟩
  have hWj : jets n x W CW := ⟨hWs, hW⟩
  have h₁j : jets n x (fun p => (g p).1) C₁ :=
    ⟨contDiff_inwardTraceDirectional hQ _, h₁⟩
  have h₂j : jets n x (fun p => (g p).2) C₂ :=
    ⟨contDiff_inwardTraceDirectional hQ _, h₂⟩
  have heq : inwardQuadraticNormalizedTilt ε c P Λ R Q =
      fun p => (Q p + c) + (W p - q p * (q p + ε * W p)) * (U p)⁻¹ +
        (1 / 4 : ℝ) * ((g p).1 * (g p).1 + (g p).2 * (g p).2) := by
    funext p
    unfold inwardQuadraticNormalizedTilt
    rw [inward_tilt_on_quadratic_graph_div_sq_eq R p hε (hQ.differentiable (by simp) p) (hU p)]
    change Q p + c + (W p - q p * (q p + ε * W p)) / U p + planarNormSq (g p) / 4 = _
    unfold planarNormSq
    ring
  rw [heq]
  exact ((hAj.add ((hWj.sub (hqj.mul (hqj.add (hWj.const_mul ε)))).mul hIj)).add
    (((h₁j.mul h₁j).add (h₂j.mul h₂j)).const_mul (1 / 4))).2 n le_rfl

private theorem jets.slice
    {n : ℕ} {θ x : Plane} {f : Phase → ℝ} {M : ℝ} (hf : jets n (θ, x) f M) :
    jets n x (fun y => f (θ, y)) M := by
  let L := ContinuousLinearMap.inr ℝ Plane Plane
  let g : Phase → ℝ := fun z => f ((θ, 0) + z)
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

private theorem jets.directional {n : ℕ} {x : Phase} {f : Phase → ℝ} {M : ℝ}
    (hf : jets (n + 1) x f M) (a : Phase) :
    jets n x (fun z => fderiv ℝ f z a) (‖a‖ * M) := by
  have hs := hf.1.fderiv_right (m := ∞) (by simp)
  refine ⟨hs.clm_apply contDiff_const, fun k hk => ?_⟩
  refine (norm_iteratedFDeriv_clm_apply_const hs.contDiffAt (by simp)).trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  exact mul_le_mul_of_nonneg_left (hf.2 (k + 1) (Nat.succ_le_succ hk)) (norm_nonneg _)

private theorem jets.truncate {n m : ℕ} {x : Phase} {f : Phase → ℝ} {M : ℝ}
    (hf : jets m x f M) (h : n ≤ m) : jets n x f M :=
  ⟨hf.1, fun k hk => hf.2 k (hk.trans h)⟩

private theorem jets.constant {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {x : X} (c : ℝ) :
    jets n x (fun _ => c) |c| := by
  refine ⟨contDiff_const, fun k _ => ?_⟩
  cases k with
  | zero => simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs, le_refl]
  | succ k => simpa only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero] using abs_nonneg c

/-- For either tangential coordinate, the Hessian tail is a product of
the second velocity coefficient difference with the incident Hessian,
plus products carrying an explicit factor of epsilon. -/
theorem norm_iteratedFDeriv_inward_initial_tangential_hessian_tail_le
    {ε c : ℝ} {N Λ : ℕ} {R : ℝ × Phase → ℝ} {Q W₀ : Phase → ℝ}
    (hR : ContDiff ℝ ∞ R) (hQ : ContDiff ℝ ∞ Q) (hW₀ : ContDiff ℝ ∞ W₀)
    (hH : ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q))
    (n : ℕ) (x v w : Plane) {CQ CH CW CE : ℝ} :
    let H := inwardInitialCorrector ε c N Λ R Q
    let q := fun z => fderiv ℝ Q z (angularTime N, 0)
    let W := fun z => (R (inwardInitialHeight ε c N Λ R Q z, z) - 1 - ε * q z) / ε ^ 2
    let Y : Phase := (v, ε • w)
    let A : Phase := (v, 0)
    let B : Phase := (0, w)
    let D := fun z => 2 * fderiv ℝ (fun a => fderiv ℝ Q a B) z A +
      ε * graphSecond Q z B + graphSecond H z Y
    let P := fun z => fderiv ℝ (fun a => fderiv ℝ H a A) z B +
      fderiv ℝ (fun a => fderiv ℝ H a B) z A + ε * graphSecond H z B
    let Kq := ‖((angularTime N, 0) : Phase)‖ * CQ
    let Kd := 2 * (‖A‖ * (‖B‖ * CQ)) + |ε| * (‖B‖ * (‖B‖ * CQ)) +
      ‖Y‖ * (‖Y‖ * CH)
    let Kp := ‖B‖ * (‖A‖ * CH) + ‖A‖ * (‖B‖ * CH) + |ε| * (‖B‖ * (‖B‖ * CH))
    (∀ θ, ∀ i ≤ n + 2, ‖iteratedFDeriv ℝ i Q (θ, x)‖ ≤ CQ) →
    (∀ θ, ∀ i ≤ n + 2, ‖iteratedFDeriv ℝ i H (θ, x)‖ ≤ CH) →
    (∀ θ, ∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun y => W (θ, y)) x‖ ≤ CW) →
    (∀ θ, ∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun y => W (θ, y) - W₀ (θ, y)) x‖ ≤ |ε| * CE) →
    ‖iteratedFDeriv ℝ n (fun y =>
      angularMean (fun θ => (W (θ, y) - W₀ (θ, y)) * graphSecond Q (θ, y) A) +
      ε * angularMean (fun θ => q (θ, y) * graphSecond Q (θ, y) B +
        W (θ, y) * D (θ, y)) + ε * angularMean (fun θ => q (θ, y) * P (θ, y))) x‖ ≤
      |ε| * ((2 : ℝ) ^ n * (CE * (‖A‖ * (‖A‖ * CQ)) +
        Kq * (‖B‖ * (‖B‖ * CQ)) + CW * Kd + Kq * Kp)) := by
  intro H q W Y A B D P Kq Kd Kp hQj hHj hWj hEj
  have hqs : ContDiff ℝ ∞ q := contDiff_inwardTraceDirectional hQ _
  have hheight : ContDiff ℝ ∞ (inwardInitialHeight ε c N Λ R Q) :=
    (contDiff_const.add (contDiff_const.mul (hQ.add contDiff_const))).add
      (contDiff_const.mul hH)
  have hWs : ContDiff ℝ ∞ W :=
    (((hR.comp (hheight.prodMk contDiff_id)).sub contDiff_const).sub
      (contDiff_const.mul hqs)).div_const _
  have h₂ {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f) (a b : Phase) :
      ContDiff ℝ ∞ (fun z => fderiv ℝ (fun p => fderiv ℝ f p a) z b) :=
    contDiff_inwardTraceDirectional (contDiff_inwardTraceDirectional hf a) b
  have hDs : ContDiff ℝ ∞ D :=
    ((contDiff_const.mul (h₂ hQ B A)).add (contDiff_const.mul (h₂ hQ B B))).add (h₂ hH Y Y)
  have hPs : ContDiff ℝ ∞ P :=
    ((h₂ hH A B).add (h₂ hH B A)).add (contDiff_const.mul (h₂ hH B B))
  have hQ₂ (θ) (a b : Phase) := ((show jets (n + 2) (θ, x) Q CQ from
    ⟨hQ, hQj θ⟩).directional a |>.directional b).slice
  have hH₂ (θ) (a b : Phase) := ((show jets (n + 2) (θ, x) H CH from
    ⟨hH, hHj θ⟩).directional a |>.directional b).slice
  have hqj (θ) : jets n x (fun y => q (θ, y)) Kq :=
    (((show jets (n + 2) (θ, x) Q CQ from ⟨hQ, hQj θ⟩).truncate
      (Nat.le_succ (n + 1))).directional (angularTime N, 0)).slice
  have hdj (θ) : jets n x (fun y => D (θ, y)) Kd := by
    have h := (((hQ₂ θ B A).const_mul 2).add ((hQ₂ θ B B).const_mul ε)).add (hH₂ θ Y Y)
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
    exact h
  have hpj (θ) : jets n x (fun y => P (θ, y)) Kp :=
    ((hH₂ θ A B).add (hH₂ θ B A)).add ((hH₂ θ B B).const_mul ε)
  have je (θ) : jets n x (fun y => W (θ, y) - W₀ (θ, y)) (|ε| * CE) :=
    ⟨slice_smooth (hWs.sub hW₀) θ, hEj θ⟩
  have jw (θ) : jets n x (fun y => W (θ, y)) CW := ⟨slice_smooth hWs θ, hWj θ⟩
  have hm₁ := jets.mean ((hWs.sub hW₀).mul (h₂ hQ A A))
    (fun θ => (je θ).mul (hQ₂ θ A A))
  have hm₂ := jets.mean ((hqs.mul (h₂ hQ B B)).add (hWs.mul hDs))
    (fun θ => ((hqj θ).mul (hQ₂ θ B B)).add ((jw θ).mul (hdj θ)))
  have hm₃ := jets.mean (hqs.mul hPs) (fun θ => (hqj θ).mul (hpj θ))
  exact (((hm₁.add (hm₂.const_mul ε)).add (hm₃.const_mul ε)).2 n le_rfl).trans_eq
    (by ring)

/-- The two tangential flux derivatives have an epsilon factor. Their
coefficient uses the trace jets through one additional slow derivative. -/
theorem norm_iteratedFDeriv_inward_initial_tangential_flux_error_le
    {ε c : ℝ} {N Λ : ℕ} {R : ℝ × Phase → ℝ} {Q : Phase → ℝ}
    (hε : ε ≠ 0) (hε₁ : |ε| ≤ 1)
    (hR : ContDiff ℝ ∞ R) (hQ : ContDiff ℝ ∞ Q)
    (hH : ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q))
    (hQp : InwardPhasePeriodic Q)
    (hQm : ∀ y, angularMean (fun θ => Q (θ, y)) = 0)
    (hHm : ∀ y, angularMean (fun θ => inwardInitialCorrector ε c N Λ R Q (θ, y)) = 0)
    (n : ℕ) (x : Plane) {Cq CK CS CW : ℝ} (hCS : 0 ≤ CS) (hCW : 0 ≤ CW) :
    let H := inwardInitialCorrector ε c N Λ R Q
    let B := inwardInitialHeight ε c N Λ R Q
    let U := fun z => R (B z, z)
    let q := fun z => fderiv ℝ Q z (angularTime N, 0)
    let W := fun z => (U z - 1 - ε * q z) / ε ^ 2
    let V (Y : Phase) (y : Plane) := angularMean (fun θ => U (θ, y) * fderiv ℝ B (θ, y) Y)
    let v₁ := angularX N Λ
    let v₂ := angularY N Λ
    let w₁ : Plane := (1, 0)
    let w₂ : Plane := (0, 1)
    (∀ i ≤ n + 1, ∀ θ : Plane, ‖iteratedFDeriv ℝ i (fun y => q (θ, y)) x‖ ≤ Cq) →
    (∀ i ≤ n + 1, ∀ θ : Plane, ‖iteratedFDeriv ℝ i (fun y => W (θ, y)) x‖ ≤ CW) →
    (∀ (v w : Plane), (v = v₁ ∧ w = w₁) ∨ (v = v₂ ∧ w = w₂) →
      ∀ i ≤ n + 1, ∀ θ : Plane,
      ‖iteratedFDeriv ℝ i (fun y => fderiv ℝ Q (θ, y) (v, 0)) x‖ ≤ CK ∧
      ‖iteratedFDeriv ℝ i (fun y => fderiv ℝ Q (θ, y) (0, w) +
        fderiv ℝ H (θ, y) (v, ε • w)) x‖ ≤ CS) →
    ‖iteratedFDeriv ℝ n (fun y =>
      (fderiv ℝ (V (v₁, ε • w₁)) y w₁ + fderiv ℝ (V (v₂, ε • w₂)) y w₂) /
        (2 * ε ^ 3) - inwardLeadingFluxDiv N Λ Q y / 2) x‖ ≤
      |ε| * ((2 : ℝ) ^ (n + 1) * (Cq * CS + CW * (CK + CS))) := by
  intro H B U q W V v₁ v₂ w₁ w₂ hq hW hb
  let V₀ (v : Plane) (y : Plane) :=
    angularMean (fun θ => q (θ, y) * fderiv ℝ Q (θ, y) (v, 0))
  let F (v w : Plane) (y : Plane) := fderiv ℝ (V (v, ε • w)) y w / ε ^ 3 -
    fderiv ℝ (V₀ v) y w
  have hB : ContDiff ℝ ∞ B :=
    (contDiff_const.add (contDiff_const.mul (hQ.add contDiff_const))).add
      (contDiff_const.mul hH)
  have hU : ContDiff ℝ ∞ U := hR.comp (hB.prodMk contDiff_id)
  have hF (v w : Plane) : ContDiff ℝ ∞ (F v w) :=
    ((contDiff_inwardTraceDirectional (contDiff_inward_angularMean
      (hU.mul (contDiff_inwardTraceDirectional hB _))) _).div_const _).sub
        (contDiff_inwardTraceDirectional (contDiff_inward_angularMean
          ((contDiff_inwardTraceDirectional hQ _).mul (contDiff_inwardTraceDirectional hQ _))) _)
  let C : ℝ := (2 : ℝ) ^ (n + 1) * (Cq * CS + CW * (CK + CS))
  have hf (v w : Plane) (hw : ‖w‖ = 1)
      (hvw : (v = v₁ ∧ w = w₁) ∨ (v = v₂ ∧ w = w₂)) :
      ‖iteratedFDeriv ℝ n (F v w) x‖ ≤ |ε| * C := by
    have h := norm_iteratedFDeriv_inward_initial_flux_derivative_error_le
      hε hR hQ hH hQp hQm hHm n x v w w hq (fun i hi θ => (hb v w hvw i hi θ).1)
      (fun i hi θ => (hb v w hvw i hi θ).2) hW
    change ‖iteratedFDeriv ℝ n (F v w) x‖ ≤ _ at h
    rw [hw, one_mul] at h
    refine h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (abs_nonneg _))
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_of_le_one_left hCS hε₁)) hCW)
  have hf₁ := hf v₁ w₁ (by norm_num [w₁, Prod.norm_def]) (Or.inl ⟨rfl, rfl⟩)
  have hf₂ := hf v₂ w₂ (by norm_num [w₂, Prod.norm_def]) (Or.inr ⟨rfl, rfl⟩)
  have heq : (fun y =>
      (fderiv ℝ (V (v₁, ε • w₁)) y w₁ + fderiv ℝ (V (v₂, ε • w₂)) y w₂) /
        (2 * ε ^ 3) - inwardLeadingFluxDiv N Λ Q y / 2) =
      fun y => (1 / 2 : ℝ) • (F v₁ w₁ y + F v₂ w₂ y) := by
    funext y
    unfold inwardLeadingFluxDiv
    change _ - (fderiv ℝ (V₀ v₁) y w₁ + fderiv ℝ (V₀ v₂) y w₂) / 2 = _
    simp only [F, smul_eq_mul]
    ring
  rw [heq, iteratedFDeriv_const_smul_apply' (((hF v₁ w₁).add (hF v₂ w₂)).contDiffAt.of_le
    (by simp)), norm_smul, Real.norm_eq_abs,
    fun_iteratedFDeriv_add ((hF v₁ w₁).of_le (by simp)) ((hF v₂ w₂).of_le (by simp))]
  calc
    _ ≤ |(1 / 2 : ℝ)| * (|ε| * C + |ε| * C) :=
      mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hf₁ hf₂)) (abs_nonneg _)
    _ = |ε| * C := by rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; ring

/-- A negative heat-target margin survives the graph, displacement and
heat-trace errors as long as their absolute budgets total less than the margin. -/
theorem inward_initial_gamma_pos_of_error_budgets
    {G R : ℝ × Phase → ℝ} {Q : Phase → ℝ} {H₀ F : Plane → ℝ}
    {J ε c ℓ Gb m E₁ E₂ E₃ : ℝ} {N Λ : ℕ} {y : Plane}
    (hε : ε ≠ 0) (hG : ContDiff ℝ ∞ G) (hR : ContDiff ℝ 1 R) (hQ : ContDiff ℝ ∞ Q)
    (hH : ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q))
    (hGR : ∀ z, R z = 2 * fderiv ℝ G z (1, 0)) (hQp : InwardPhasePeriodic Q)
    (hRp : ∀ κ, InwardPhasePeriodic (fun z => R (κ, z)))
    (hGp : ∀ κ, InwardPhasePeriodic (fun z => G (κ, z)))
    (hU : ∀ z, R (inwardInitialHeight ε c N Λ R Q z, z) ≠ 0) (hH₀ : ContDiff ℝ 2 H₀)
    (htarget : 2 * ℓ + angularFunctional N Λ (fun θ => Q (θ, y)) + F y / 2 -
      inwardLeadingFluxDiv N Λ Q y / 4 ≤ -m)
    (hsmall : E₁ + E₂ + E₃ < m)
    (hgraph : |inwardInitialGraphMeanError J ε c ℓ N Λ G R Q y| ≤ E₁) :
    let P := fun x => angularMean (fun θ => G (inwardInitialHeight ε c N Λ R Q (θ, x), (θ, x))) -
      (Gb + ε ^ 2 * (H₀ x + c / 2))
    |inwardRoundLaplacian J 1 P y (1, 0) (0, 1) y / (2 * ε ^ 2)| ≤ E₂ →
    |(inwardRoundLaplacian J 1 H₀ y (1, 0) (0, 1) y - F y) / 2| ≤ E₃ →
    0 < inwardInitialGamma J ε c N Λ R Q y := by
  intro P hdisp hheat
  have heq := congrFun (inward_initial_mean_sub_heat_target_eq (J := J) (ℓ := ℓ) (Gb := Gb) (F := F)
    hε hG hR hQ hH hGR hQp (inwardInitialCorrector_periodic ε c N Λ R Q) hRp hGp hU hH₀) y
  change _ = inwardInitialGraphMeanError J ε c ℓ N Λ G R Q y +
    inwardRoundLaplacian J 1 P y (1, 0) (0, 1) y / (2 * ε ^ 2) +
      (inwardRoundLaplacian J 1 H₀ y (1, 0) (0, 1) y - F y) / 2 at heq
  linarith only [heq, htarget, hsmall, (abs_le.mp hgraph).2, (abs_le.mp hdisp).2, (abs_le.mp hheat).2]

private theorem jets.nonneg {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {x : X} {f : X → ℝ} {C : ℝ} (hf : jets n x f C) : 0 ≤ C :=
  (norm_nonneg _).trans (hf.2 0 (Nat.zero_le n))

private theorem jets.unit_mul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {x : X} {f : X → ℝ} {C ε : ℝ} (hf : jets n x f C) (hε : |ε| ≤ 1) :
    jets n x (fun y => ε * f y) C :=
  (hf.const_mul ε).mono (mul_le_of_le_one_left hf.nonneg hε)

/-- The coefficient entering the flat tangential Hessian is accurate to
first order in epsilon. This estimate retains the centered corrected tilt
and bounds the remaining products using jets of the incident and cubic heights. -/
theorem norm_iteratedFDeriv_inward_initial_flat_velocity_quadratic_error_le
    (n : ℕ) (M L : ℝ) (hM : 1 ≤ M) (hL : 1 ≤ L) :
    ∃ C ≥ (0 : ℝ), ∀ {ε c : ℝ} {N Λ : ℕ}
      {Q : Phase → ℝ} {R : ℝ × Phase → ℝ},
      ε ≠ 0 → |ε| ≤ 1 → |c| ≤ M →
      ‖angularTime N‖ ≤ L → ‖angularX N Λ‖ ≤ L → ‖angularY N Λ‖ ≤ L →
      ContDiff ℝ ∞ R → ContDiff ℝ ∞ Q →
      ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q) →
      (∀ z, R (inwardInitialHeight ε c N Λ R Q z, z) ≠ 0) →
      ∀ θ x : Plane,
      let H := inwardInitialCorrector ε c N Λ R Q
      let U := fun z => R (inwardInitialHeight ε c N Λ R Q z, z)
      let A := fun z => inwardInitialRoundTilt 0 ε c N Λ R Q z / ε ^ 2
      let Γ := inwardInitialGamma 0 ε c N Λ R Q
      let q := fun z => fderiv ℝ Q z (angularTime N, 0)
      let W := fun z => (U z - 1 - ε * q z) / ε ^ 2
      let W₀ := fun z => q z ^ 2 - Q z + fderiv ℝ H z (angularTime N, 0) -
        (fderiv ℝ Q z (angularX N Λ, 0) ^ 2 + fderiv ℝ Q z (angularY N Λ, 0) ^ 2) / 4 -
        (c + Γ z.2)
      (∀ i ≤ n + 1, ‖iteratedFDeriv ℝ i Q (θ, x)‖ ≤ M) →
      (∀ i ≤ n + 1, ‖iteratedFDeriv ℝ i H (θ, x)‖ ≤ M) →
      (∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun y => U (θ, y)) x‖ ≤ M) →
      (∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun y => A (θ, y)) x‖ ≤ M) →
      (∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun y => A (θ, y) + Γ y) x‖ ≤ |ε| * M) →
      ‖iteratedFDeriv ℝ n (fun y => W (θ, y) - W₀ (θ, y)) x‖ ≤ |ε| * C := by
  let B : ℝ := 2 ^ n
  let D := L * M
  let K := 4 * M + D + (1 / 4 : ℝ) * (B * ((2 * D) * (2 * D)) + B * ((2 * D) * (2 * D)))
  let T := M + (1 / 4 : ℝ) * (B * ((2 * D) * (3 * D)) + B * ((2 * D) * (3 * D))) +
    B * (M * (B * (B * (D * D) * D) + 2 * (B * (D * K)) + B * ((B * (D * D) + K) * K)))
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hB₀ : 0 ≤ B := by unfold B; positivity
  have hD₀ : 0 ≤ D := mul_nonneg hL₀ hM₀
  have hK₀ : 0 ≤ K := by unfold K; positivity
  refine ⟨M + T, by unfold T; positivity, ?_⟩
  intro ε c N Λ Q R hε hε₁ hc hd hv₁ hv₂ hR hQ hH hU θ x H U A Γ q W W₀ hQb hHb hUb hAb hEb
  let d : Phase := (angularTime N, 0)
  let v₁ := angularX N Λ
  let v₂ := angularY N Λ
  let w₁ : Plane := (1, 0)
  let w₂ : Plane := (0, 1)
  let Y₁ : Phase := (v₁, ε • w₁)
  let Y₂ : Phase := (v₂, ε • w₂)
  let S (v : Phase) (z : Phase) := fderiv ℝ Q z v + ε * fderiv ℝ H z v
  let k (v w : Plane) (z : Phase) := fderiv ℝ Q z (0, w) + fderiv ℝ H z (v, ε • w)
  let g (v : Plane) (z : Phase) := fderiv ℝ Q z (v, 0)
  let a (z : Phase) := Q z + c + ε * H z - fderiv ℝ H z d +
    (S Y₁ z ^ 2 + S Y₂ z ^ 2) / 4 - A z
  have hBs : ContDiff ℝ ∞ (inwardInitialHeight ε c N Λ R Q) :=
    (contDiff_const.add (contDiff_const.mul (hQ.add contDiff_const))).add
      (contDiff_const.mul hH)
  have hUs : ContDiff ℝ ∞ U := hR.comp (hBs.prodMk contDiff_id)
  have hAs : ContDiff ℝ ∞ A := by
    have hz : (fun z => inwardInitialRoundTilt 0 ε c N Λ R Q z / ε ^ 2) =
        fun z => (inwardInitialHeight ε c N Λ R Q z - (U z)⁻¹ -
          fderiv ℝ (inwardInitialHeight ε c N Λ R Q) z d / ε +
          (fderiv ℝ (inwardInitialHeight ε c N Λ R Q) z Y₁ ^ 2 +
            fderiv ℝ (inwardInitialHeight ε c N Λ R Q) z Y₂ ^ 2) / (4 * ε ^ 2)) / ε ^ 2 := by
      funext z
      simp only [inwardInitialRoundTilt, inwardRoundTilt, one_div,
        zero_pow (by decide : 2 ≠ 0), inv_zero, zero_mul, sub_zero]
      rfl
    change ContDiff ℝ ∞ (fun z => inwardInitialRoundTilt 0 ε c N Λ R Q z / ε ^ 2)
    rw [hz]
    exact ((((hBs.sub (hUs.inv hU)).sub
      ((contDiff_inwardTraceDirectional hBs _).div_const _)).add
      ((((contDiff_inwardTraceDirectional hBs _).pow 2).add
        ((contDiff_inwardTraceDirectional hBs _).pow 2)).div_const _))).div_const _
  have hΓ : ContDiff ℝ ∞ Γ := by
    have hΓeq : Γ = fun y => -angularMean (fun θ => A (θ, y)) := by
      funext y
      unfold Γ inwardInitialGamma A
      simp only [div_eq_mul_inv, mul_comm _ ((ε ^ 2)⁻¹), angularMean_const_mul]
    rw [hΓeq]
    exact (contDiff_inward_angularMean hAs).neg
  have hQj : jets (n + 1) (θ, x) Q M := ⟨hQ, hQb⟩
  have hHj : jets (n + 1) (θ, x) H M := ⟨hH, hHb⟩
  have hqd (v : Phase) (hv : ‖v‖ ≤ L) : jets n x (fun y => fderiv ℝ Q (θ, y) v) D :=
    ((hQj.directional v).slice).mono (mul_le_mul_of_nonneg_right hv hM₀)
  have hhd (v : Phase) (hv : ‖v‖ ≤ L) : jets n x (fun y => fderiv ℝ H (θ, y) v) D :=
    ((hHj.directional v).slice).mono (mul_le_mul_of_nonneg_right hv hM₀)
  have hnorm (v w : Plane) (hv : ‖v‖ ≤ L) (hw : ‖w‖ ≤ 1) :
      ‖((v, ε • w) : Phase)‖ ≤ L := by
    rw [Prod.norm_def, max_le_iff, norm_smul, Real.norm_eq_abs]
    exact ⟨hv, ((mul_le_of_le_one_left (norm_nonneg _) hε₁).trans hw).trans hL⟩
  have hwd (v : Plane) (hv : ‖v‖ ≤ L) : ‖((v, 0) : Phase)‖ ≤ L := by
    simpa only [smul_zero] using hnorm v 0 hv (by simp)
  have hw₁ : ‖w₁‖ ≤ 1 := by norm_num [w₁, Prod.norm_def]
  have hw₂ : ‖w₂‖ ≤ 1 := by norm_num [w₂, Prod.norm_def]
  have hkj (v w : Plane) (hv : ‖v‖ ≤ L) (hw : ‖w‖ ≤ 1) :
      jets n x (fun y => k v w (θ, y)) (2 * D) := by
    have hw' : ‖((0, w) : Phase)‖ ≤ L := by
      change max ‖(0 : Plane)‖ ‖w‖ ≤ L
      rw [norm_zero, max_eq_right (norm_nonneg w)]
      exact hw.trans hL
    exact ((hqd (0, w) hw').add (hhd (v, ε • w) (hnorm v w hv hw))).mono (by ring_nf; rfl)
  have hSj (v : Phase) (hv : ‖v‖ ≤ L) : jets n x (fun y => S v (θ, y)) (2 * D) :=
    ((hqd v hv).add ((hhd v hv).unit_mul hε₁)).mono (by ring_nf; rfl)
  have hj₁ := hSj Y₁ (hnorm v₁ w₁ hv₁ hw₁)
  have hj₂ := hSj Y₂ (hnorm v₂ w₂ hv₂ hw₂)
  have hjq := hqd d (hwd (angularTime N) hd)
  have hjA : jets n x (fun y => A (θ, y)) M := ⟨slice_smooth hAs θ, hAb⟩
  have hjE : jets n x (fun y => A (θ, y) + Γ y) (|ε| * M) :=
    ⟨(slice_smooth hAs θ).add hΓ, hEb⟩
  have hjU : jets n x (fun y => U (θ, y)) M := ⟨slice_smooth hUs θ, hUb⟩
  have hQj' := (hQj.truncate (Nat.le_succ n)).slice
  have hHj' := ((hHj.truncate (Nat.le_succ n)).slice).unit_mul hε₁
  have hJc : jets n x (fun _ => c) M := (jets.constant c).mono hc
  have hSquares : jets n x (fun y => (S Y₁ (θ, y) ^ 2 + S Y₂ (θ, y) ^ 2) / 4)
      ((1 / 4 : ℝ) * (B * ((2 * D) * (2 * D)) + B * ((2 * D) * (2 * D)))) := by
    have h := (((hj₁.mul hj₁).add (hj₂.mul hj₂)).const_mul (1 / 4))
    simpa only [pow_two, div_eq_mul_inv, one_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4⁻¹),
      mul_comm (4 : ℝ)⁻¹, B] using h
  have hja : jets n x (fun y => a (θ, y)) K := by
    refine (((((hQj'.add hJc).add hHj').sub (hhd d (hwd (angularTime N) hd))).add hSquares).sub
      hjA).mono ?_
    unfold K
    ring_nf
    rfl
  have hk₁ := hkj v₁ w₁ hv₁ hw₁
  have hk₂ := hkj v₂ w₂ hv₂ hw₂
  have hsum (v : Plane) (Y : Phase) (hv : ‖v‖ ≤ L)
      (hj : jets n x (fun y => S Y (θ, y)) (2 * D)) :
      jets n x (fun y => S Y (θ, y) + g v (θ, y)) (3 * D) :=
    (hj.add (hqd (v, 0) (hwd v hv))).mono (by ring_nf; rfl)
  have hgprod := ((hk₁.mul (hsum v₁ Y₁ hv₁ hj₁)).add (hk₂.mul (hsum v₂ Y₂ hv₂ hj₂))).const_mul
    (1 / 4)
  have hgprod' : jets n x (fun y =>
      (k v₁ w₁ (θ, y) * (S Y₁ (θ, y) + g v₁ (θ, y)) +
        k v₂ w₂ (θ, y) * (S Y₂ (θ, y) + g v₂ (θ, y))) / 4)
      ((1 / 4 : ℝ) * (B * ((2 * D) * (3 * D)) + B * ((2 * D) * (3 * D)))) := by
    simpa only [div_eq_mul_inv, one_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4⁻¹),
      mul_comm (4 : ℝ)⁻¹, B] using hgprod
  have hp := hjU.mul ((((hjq.mul hjq).mul hjq).sub ((hjq.mul hja).const_mul 2)).sub
    ((((hjq.mul hjq).sub hja).mul hja).unit_mul hε₁))
  have heq : (fun y => W (θ, y) - W₀ (θ, y)) = fun y => A (θ, y) + Γ y +
      ε * (0 - H (θ, y) -
        (k v₁ w₁ (θ, y) * (S Y₁ (θ, y) + g v₁ (θ, y)) +
          k v₂ w₂ (θ, y) * (S Y₂ (θ, y) + g v₂ (θ, y))) / 4 +
        U (θ, y) * (q (θ, y) ^ 3 - 2 * (q (θ, y) * a (θ, y)) -
          ε * ((q (θ, y) ^ 2 - a (θ, y)) * a (θ, y)))) := by
    funext y
    have h := inward_initial_velocity_quadratic_error_eq (J := 0) hε
      (hQ.of_le (by simp)) (hH.of_le (by simp)) (θ, y) (hU (θ, y))
    simpa only [zero_pow (by decide : 2 ≠ 0), inv_zero, zero_mul, zero_div,
      sub_zero, add_zero, zero_sub, ← mul_assoc, H, U, q, W, W₀, A, Γ, a, d, v₁, v₂,
      Y₁, Y₂, w₁, w₂, k, g, S] using h
  have htail : jets n x (fun y => 0 - H (θ, y) -
      (k v₁ w₁ (θ, y) * (S Y₁ (θ, y) + g v₁ (θ, y)) +
        k v₂ w₂ (θ, y) * (S Y₂ (θ, y) + g v₂ (θ, y))) / 4 +
      U (θ, y) * (q (θ, y) ^ 3 - 2 * (q (θ, y) * a (θ, y)) -
        ε * ((q (θ, y) ^ 2 - a (θ, y)) * a (θ, y)))) T := by
    have hh := (hHj.truncate (Nat.le_succ n)).slice
    have h := (((jets.constant (0 : ℝ)).sub hh).sub hgprod').add hp
    simpa only [abs_zero, zero_add, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      show ∀ t : ℝ, t ^ 3 = t * t * t from fun t => by ring, pow_two, B, T, d, q,
      ← mul_assoc] using h
  rw [heq]
  exact ((hjE.add (htail.const_mul ε)).2 n le_rfl).trans_eq (by ring)

/-- The normalized cubic displacement is bounded by the jets of its radial
segment integrand. In particular, the segment estimate spends no powers of epsilon
when it is used in the cubic tilt remainder. -/
theorem norm_iteratedFDeriv_inward_initial_cubic_velocity_shift_le
    {ε c : ℝ} {N Λ : ℕ} {Q : Phase → ℝ} {R : ℝ × Phase → ℝ}
    (hε : 0 < ε) (hR : ContDiff ℝ ∞ R) (hQ : ContDiff ℝ ∞ Q)
    (hH : ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q))
    (n : ℕ) (x θ : Plane) {M : ℝ} :
    let H := inwardInitialCorrector ε c N Λ R Q
    let b := fun z => 1 + ε ^ 2 * (Q z + c)
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ n (fun y => H (θ, y) *
        fderiv ℝ R (b (θ, y) + t * (ε ^ 3 * H (θ, y)), (θ, y)) (1, 0)) x‖ ≤ M) →
    ‖iteratedFDeriv ℝ n (fun y =>
      (R (inwardInitialHeight ε c N Λ R Q (θ, y), (θ, y)) - R (b (θ, y), (θ, y))) /
        ε ^ 3) x‖ ≤ M := by
  intro H b hb
  let Rθ : ℝ × Plane → ℝ := fun p => R (p.1, (θ, p.2))
  have hRθ : ContDiff ℝ ∞ Rθ :=
    hR.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
  have hd (p : ℝ × Plane) : fderiv ℝ Rθ p (1, 0) =
      fderiv ℝ R (p.1, (θ, p.2)) (1, 0) := by
    let L : ℝ × Plane →L[ℝ] ℝ × Phase := (ContinuousLinearMap.fst ℝ ℝ Plane).prod
      ((0 : ℝ × Plane →L[ℝ] Plane).prod (ContinuousLinearMap.snd ℝ ℝ Plane))
    have hp : HasFDerivAt (fun a : ℝ × Plane => (a.1, (θ, a.2))) L p :=
      hasFDerivAt_fst.prodMk ((hasFDerivAt_const θ p).prodMk hasFDerivAt_snd)
    have hd' : HasFDerivAt Rθ ((fderiv ℝ R (p.1, (θ, p.2))).comp L) p :=
      (hR.differentiable (by simp) (p.1, (θ, p.2))).hasFDerivAt.comp p hp
    rw [hd'.fderiv]
    change fderiv ℝ R (p.1, (θ, p.2)) (L (1, 0)) = _
    have hL : L (1, 0) = (1, 0) := by simp [L]
    rw [hL]
  have hbs : ContDiff ℝ ∞ b := contDiff_const.add (contDiff_const.mul (hQ.add contDiff_const))
  have hh := slice_smooth hH θ
  have hh₀ := slice_smooth hbs θ
  have h := norm_iteratedFDeriv_inward_segment_sub_le (δ := ε ^ 3) hRθ hh hh₀ n x
    (fun t ht => by simpa only [hd] using hb t ht)
  have hs : ContDiff ℝ ∞ (fun y =>
      Rθ (b (θ, y) + ε ^ 3 * H (θ, y), y) - Rθ (b (θ, y), y)) :=
    (hRθ.comp ((hh₀.add (contDiff_const.mul hh)).prodMk contDiff_id)).sub
      (hRθ.comp (hh₀.prodMk contDiff_id))
  change ‖iteratedFDeriv ℝ n (fun y =>
    (Rθ (b (θ, y) + ε ^ 3 * H (θ, y), y) - Rθ (b (θ, y), y)) / ε ^ 3) x‖ ≤ _
  simp only [div_eq_mul_inv, mul_comm _ (ε ^ 3)⁻¹]
  change ‖iteratedFDeriv ℝ n (fun y =>
    (ε ^ 3)⁻¹ • (Rθ (b (θ, y) + ε ^ 3 * H (θ, y), y) - Rθ (b (θ, y), y))) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (hs.contDiffAt.of_le (by simp)), norm_smul,
    Real.norm_eq_abs, abs_inv, abs_of_pos (pow_pos hε 3)]
  rw [abs_of_pos (pow_pos hε 3)] at h
  exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (pow_nonneg hε.le 3))).trans_eq
    (by rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hε.ne'), one_mul])

/-- The coefficient of the cubic tilt correction after the angularly
constant part of the normalized quadratic tilt has been removed. -/
@[expose] noncomputable def inwardInitialCubicTiltRemainder (ε c : ℝ) (N Λ : ℕ)
    (R : ℝ × Phase → ℝ) (Q : Phase → ℝ) (z : Phase) : ℝ :=
  let H := inwardInitialCorrector ε c N Λ R Q
  let U₀ := R (1 + ε ^ 2 * (Q z + c), z)
  let U := R (inwardInitialHeight ε c N Λ R Q z, z)
  let Y₁ : Phase := (angularX N Λ, ε • (1, 0))
  let Y₂ : Phase := (angularY N Λ, ε • (0, 1))
  let g := (fderiv ℝ Q z Y₁, fderiv ℝ Q z Y₂)
  let k := (fderiv ℝ H z Y₁, fderiv ℝ H z Y₂)
  H z + planarDot g k / 2 + ε * planarNormSq k / 4 + ((U - U₀) / ε ^ 3) / (U₀ * U)

/-- The flat normalized tilt is the quadratic mean plus epsilon times its
cubic remainder. The radial shift in this formula is the exact one. -/
theorem inward_initial_flat_tilt_eq_cubic_remainder
    {ε c : ℝ} {N Λ : ℕ} (hε : ε ≠ 0) (hN : 0 < N)
    {R : ℝ × Phase → ℝ} {Q : Phase → ℝ}
    (hR : ContDiff ℝ ∞ R) (hQ : ContDiff ℝ ∞ Q)
    (hH : Differentiable ℝ (inwardInitialCorrector ε c N Λ R Q))
    (hU₀ : ∀ z, R (1 + ε ^ 2 * (Q z + c), z) ≠ 0)
    (hU : ∀ z, R (inwardInitialHeight ε c N Λ R Q z, z) ≠ 0) :
    let T := inwardQuadraticNormalizedTilt ε c (10 * N) Λ
      (fun p => R (p.1, (p.2.2, p.2.1))) (fun p => Q (p.2, p.1))
    (∀ y t, Function.Periodic (fun s => T (y, s, t)) (2 * Real.pi)) →
    (∀ y s, Function.Periodic (fun t => T (y, s, t)) (2 * Real.pi)) →
    ∀ z, inwardInitialRoundTilt 0 ε c N Λ R Q z / ε ^ 2 =
      angularMean (fun θ => T (z.2, θ)) + ε * inwardInitialCubicTiltRemainder ε c N Λ R Q z := by
  intro T hp₁ hp₂ z
  have h := inward_initial_round_tilt_div_sq_eq_velocity_difference (J := 0)
    hε hN hR hQ hH hU₀ z (hU z) (hp₁ z.2) (hp₂ z.2)
  simpa only [inwardInitialCubicTiltRemainder, zero_pow (by decide : 2 ≠ 0), inv_zero,
    zero_mul, zero_div, sub_zero] using h

/-- Controlling the primitive terms of the cubic tilt remainder bounds all its
slow jets. The shifted velocity quotient can be estimated on its radial segment. -/
theorem norm_iteratedFDeriv_inwardInitialCubicTiltRemainder_le
    {ε c : ℝ} {N Λ : ℕ} {Q : Phase → ℝ} {R : ℝ × Phase → ℝ}
    (hR : ContDiff ℝ ∞ R) (hQ : ContDiff ℝ ∞ Q)
    (hH : ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q))
    (n : ℕ) (x θ : Plane) {CH CQ CW CI : ℝ} :
    let B := inwardInitialHeight ε c N Λ R Q
    let H := inwardInitialCorrector ε c N Λ R Q
    let U₀ := fun z => R (1 + ε ^ 2 * (Q z + c), z)
    let U := fun z => R (B z, z)
    let Y₁ : Phase := (angularX N Λ, ε • (1, 0))
    let Y₂ : Phase := (angularY N Λ, ε • (0, 1))
    let K := (2 : ℝ) ^ n * (‖Y₁‖ * ‖Y₁‖ + ‖Y₂‖ * ‖Y₂‖)
    (∀ z, U₀ z ≠ 0) → (∀ z, U z ≠ 0) →
    (∀ i ≤ n + 1, ‖iteratedFDeriv ℝ i H (θ, x)‖ ≤ CH) →
    (∀ i ≤ n + 1, ‖iteratedFDeriv ℝ i Q (θ, x)‖ ≤ CQ) →
    (∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun y => (U (θ, y) - U₀ (θ, y)) / ε ^ 3) x‖ ≤ CW) →
    (∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun y => (U₀ (θ, y) * U (θ, y))⁻¹) x‖ ≤ CI) →
    ‖iteratedFDeriv ℝ n (fun y => inwardInitialCubicTiltRemainder ε c N Λ R Q (θ, y)) x‖ ≤
      CH + K * CQ * CH / 2 + |ε| * K * CH ^ 2 / 4 + (2 : ℝ) ^ n * (CW * CI) := by
  intro B H U₀ U Y₁ Y₂ K hU₀ hU hHj hQj hW hI
  have hB : ContDiff ℝ ∞ B :=
    (contDiff_const.add (contDiff_const.mul (hQ.add contDiff_const))).add (contDiff_const.mul hH)
  have hUs : ContDiff ℝ ∞ U := hR.comp (hB.prodMk contDiff_id)
  have hU₀s : ContDiff ℝ ∞ U₀ :=
    hR.comp ((contDiff_const.add (contDiff_const.mul (hQ.add contDiff_const))).prodMk contDiff_id)
  have hjH : jets (n + 1) (θ, x) H CH := ⟨hH, hHj⟩
  have hjQ : jets (n + 1) (θ, x) Q CQ := ⟨hQ, hQj⟩
  have hg₁ := (hjQ.directional Y₁).slice
  have hg₂ := (hjQ.directional Y₂).slice
  have hk₁ := (hjH.directional Y₁).slice
  have hk₂ := (hjH.directional Y₂).slice
  have hjW : jets n x (fun y => (U (θ, y) - U₀ (θ, y)) / ε ^ 3) CW :=
    ⟨slice_smooth ((hUs.sub hU₀s).div_const _) θ, hW⟩
  have hjI : jets n x (fun y => (U₀ (θ, y) * U (θ, y))⁻¹) CI :=
    ⟨slice_smooth ((hU₀s.mul hUs).inv (fun z => mul_ne_zero (hU₀ z) (hU z))) θ, hI⟩
  let g (j : Phase) (y : Plane) := fderiv ℝ Q (θ, y) j
  let k (j : Phase) (y : Plane) := fderiv ℝ H (θ, y) j
  have heq : (fun y => inwardInitialCubicTiltRemainder ε c N Λ R Q (θ, y)) =
      fun y => H (θ, y) + (1 / 2 : ℝ) * (g Y₁ y * k Y₁ y + g Y₂ y * k Y₂ y) +
        (ε / 4) * (k Y₁ y * k Y₁ y + k Y₂ y * k Y₂ y) +
        ((U (θ, y) - U₀ (θ, y)) / ε ^ 3) * (U₀ (θ, y) * U (θ, y))⁻¹ := by
    funext y
    simp only [inwardInitialCubicTiltRemainder, planarDot, planarNormSq, g, k]
    change _ + ε * _ / 4 + ((U (θ, y) - U₀ (θ, y)) / ε ^ 3) / (U₀ (θ, y) * U (θ, y)) = _
    ring
  rw [heq]
  have h := ((((hjH.truncate (Nat.le_succ n)).slice).add
    (((hg₁.mul hk₁).add (hg₂.mul hk₂)).const_mul (1 / 2))).add
    (((hk₁.mul hk₁).add (hk₂.mul hk₂)).const_mul (ε / 4))).add (hjW.mul hjI)
  refine (h.2 n le_rfl).trans_eq ?_
  rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), abs_div,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  unfold K
  ring

/-- The rescaled cubic tilt remainder is smooth wherever the velocities on
the quadratic and cubic graphs are nonzero. -/
theorem contDiff_inwardInitialCubicTiltRemainder
    {ε c : ℝ} {N Λ : ℕ} {Q : Phase → ℝ} {R : ℝ × Phase → ℝ}
    (hR : ContDiff ℝ ∞ R) (hQ : ContDiff ℝ ∞ Q)
    (hH : ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q))
    (hU₀ : ∀ z, R (1 + ε ^ 2 * (Q z + c), z) ≠ 0)
    (hU : ∀ z, R (inwardInitialHeight ε c N Λ R Q z, z) ≠ 0) :
    ContDiff ℝ ∞ (inwardInitialCubicTiltRemainder ε c N Λ R Q) := by
  have hB : ContDiff ℝ ∞ (inwardInitialHeight ε c N Λ R Q) :=
    (contDiff_const.add (contDiff_const.mul (hQ.add contDiff_const))).add (contDiff_const.mul hH)
  have h₀ : ContDiff ℝ ∞ (fun z => R (1 + ε ^ 2 * (Q z + c), z)) :=
    hR.comp ((contDiff_const.add (contDiff_const.mul (hQ.add contDiff_const))).prodMk contDiff_id)
  have h₁ := hR.comp (hB.prodMk contDiff_id)
  let Y₁ : Phase := (angularX N Λ, ε • (1, 0))
  let Y₂ : Phase := (angularY N Λ, ε • (0, 1))
  have hg₁ := contDiff_inwardTraceDirectional hQ Y₁
  have hg₂ := contDiff_inwardTraceDirectional hQ Y₂
  have hk₁ := contDiff_inwardTraceDirectional hH Y₁
  have hk₂ := contDiff_inwardTraceDirectional hH Y₂
  have hdot := ((hg₁.mul hk₁).add (hg₂.mul hk₂)).div_const (2 : ℝ)
  have hsq := (contDiff_const (c := ε) |>.mul ((hk₁.pow 2).add (hk₂.pow 2))).div_const (4 : ℝ)
  have hratio := ((h₁.sub h₀).div_const (ε ^ 3)).div (h₀.mul h₁)
    (fun z => mul_ne_zero (hU₀ z) (hU z))
  exact (((hH.add hdot).add hsq).add hratio)

/-- On the cubic graph the centered flat tilt has small slow jets.
Angular centering removes the entire quadratic mean. -/
theorem norm_iteratedFDeriv_inward_initial_flat_centered_tilt_le
    {ε c : ℝ} {N Λ : ℕ} (hε : ε ≠ 0) (hN : 0 < N)
    {R : ℝ × Phase → ℝ} {Q : Phase → ℝ}
    (hR : ContDiff ℝ ∞ R) (hQ : ContDiff ℝ ∞ Q)
    (hH : ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q))
    (hU₀ : ∀ z, R (1 + ε ^ 2 * (Q z + c), z) ≠ 0)
    (hU : ∀ z, R (inwardInitialHeight ε c N Λ R Q z, z) ≠ 0)
    (n : ℕ) (x θ : Plane) {C : ℝ} :
    let T := inwardQuadraticNormalizedTilt ε c (10 * N) Λ
      (fun p => R (p.1, (p.2.2, p.2.1))) (fun p => Q (p.2, p.1))
    (∀ y t, Function.Periodic (fun s => T (y, s, t)) (2 * Real.pi)) →
    (∀ y s, Function.Periodic (fun t => T (y, s, t)) (2 * Real.pi)) →
    (∀ α : Plane, ‖iteratedFDeriv ℝ n (fun y =>
      inwardInitialCubicTiltRemainder ε c N Λ R Q (α, y)) x‖ ≤ C) →
    ‖iteratedFDeriv ℝ n (fun y => inwardInitialRoundTilt 0 ε c N Λ R Q (θ, y) / ε ^ 2 +
      inwardInitialGamma 0 ε c N Λ R Q y) x‖ ≤ 2 * (|ε| * C) := by
  intro T hp₁ hp₂ hbound
  let A := fun z => inwardInitialRoundTilt 0 ε c N Λ R Q z / ε ^ 2
  let S := inwardInitialCubicTiltRemainder ε c N Λ R Q
  let m := fun y => angularMean (fun θ => T (y, θ))
  have hS := contDiff_inwardInitialCubicTiltRemainder hR hQ hH hU₀ hU
  have hA : ∀ z, A z = m z.2 + ε * S z :=
    inward_initial_flat_tilt_eq_cubic_remainder hε hN hR hQ (hH.differentiable (by simp))
      hU₀ hU hp₁ hp₂
  have heq : (fun y => A (θ, y) + inwardInitialGamma 0 ε c N Λ R Q y) =
      fun y => A (θ, y) - angularMean (fun α => A (α, y)) := by
    funext y
    simp only [inwardInitialGamma, A, div_eq_mul_inv, mul_comm _ ((ε ^ 2)⁻¹),
      angularMean_const_mul, sub_eq_add_neg]
  rw [heq]
  exact (norm_iteratedFDeriv_inward_centered_tilt_le hS hA n x hbound θ).trans_eq (by ring)

/-- The normal error on the actual cubic graph has small slow jets.
The radius-one expansion of the normal derivative is transported to the
graph by integrating its second radial derivative. -/
theorem norm_iteratedFDeriv_inward_initial_flat_normal_error_le
    {ε c : ℝ} {N Λ : ℕ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hN : 0 < N)
    {R : ℝ × Phase → ℝ} {Q Z : Phase → ℝ}
    (hR : ContDiff ℝ ∞ R) (hQ : ContDiff ℝ ∞ Q)
    (hH : ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q))
    (hZ : ContDiff ℝ ∞ Z) (hZm : ∀ y, angularMean (fun θ => Z (θ, y)) = 0)
    (hU₀ : ∀ z, R (1 + ε ^ 2 * (Q z + c), z) ≠ 0)
    (hU : ∀ z, R (inwardInitialHeight ε c N Λ R Q z, z) ≠ 0)
    (n : ℕ) (x : Plane) {CT CS CZ C₀ C₁ : ℝ} (hCS : 0 ≤ CS)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) :
    let T := inwardQuadraticNormalizedTilt ε c (10 * N) Λ
      (fun p => R (p.1, (p.2.2, p.2.1))) (fun p => Q (p.2, p.1))
    let H := inwardInitialCorrector ε c N Λ R Q
    let B := inwardInitialHeight ε c N Λ R Q
    let A := fun z => Q z + c + ε * H z
    let R₁ := fun p : ℝ × Phase => fderiv ℝ R p (1, 0)
    (∀ y t, Function.Periodic (fun s => T (y, s, t)) (2 * Real.pi)) →
    (∀ y s, Function.Periodic (fun t => T (y, s, t)) (2 * Real.pi)) →
    (∀ k ≤ n, ∀ θ : Plane, ‖iteratedFDeriv ℝ k (fun y => T (y, θ)) x‖ ≤ CT) →
    (∀ k ≤ n, ∀ θ : Plane, ‖iteratedFDeriv ℝ k (fun y =>
      inwardInitialCubicTiltRemainder ε c N Λ R Q (θ, y)) x‖ ≤ CS) →
    (∀ k ≤ n, ∀ θ : Plane, ‖iteratedFDeriv ℝ k (fun y => Z (θ, y)) x‖ ≤ CZ) →
    (∀ k ≤ n, ∀ θ : Plane,
      ‖iteratedFDeriv ℝ k (fun y => R₁ (1, (θ, y)) - (-1 + Z (θ, y))) x‖ ≤ C₀ * ε) →
    (∀ k ≤ n, ∀ θ : Plane, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ k (fun y => A (θ, y) *
        fderiv ℝ R₁ (1 + t * (ε ^ 2 * A (θ, y)), (θ, y)) (1, 0)) x‖ ≤ C₁ / ε) →
    ‖iteratedFDeriv ℝ n (fun y =>
      angularMean (fun θ => inwardInitialRoundTilt 0 ε c N Λ R Q (θ, y) *
        R₁ (B (θ, y), (θ, y))) / ε ^ 2 - inwardInitialGamma 0 ε c N Λ R Q y) x‖ ≤
      ε * ((2 : ℝ) ^ n *
        (2 * CS * (1 + CZ + (C₀ + C₁)) + (CT + CS) * (C₀ + C₁))) := by
  intro T H B A R₁ hp₁ hp₂ hT hbS hbZ htrace hsegment
  let S := inwardInitialCubicTiltRemainder ε c N Λ R Q
  let m := fun y => angularMean (fun θ => T (y, θ))
  have hS := contDiff_inwardInitialCubicTiltRemainder hR hQ hH hU₀ hU
  have hT' : ContDiff ℝ ∞ T :=
    contDiff_inwardQuadraticNormalizedTilt ε c (10 * N) Λ
      (hR.comp (contDiff_fst.prodMk (contDiff_snd.snd.prodMk contDiff_snd.fst)))
      (hQ.comp (contDiff_snd.prodMk contDiff_fst)) (fun p => hU₀ (p.2, p.1))
  have hTs : ContDiff ℝ ∞ (fun z : Phase => T (z.2, z.1)) :=
    hT'.comp (contDiff_snd.prodMk contDiff_fst)
  have hm : ContDiff ℝ ∞ m := contDiff_inward_angularMean hTs
  have hmj := jets.mean hTs (fun θ => (show jets n x (fun y => T (y, θ)) CT from
    ⟨slice_smooth hTs θ, fun k hk => hT k hk θ⟩))
  have hA : ∀ z, inwardInitialRoundTilt 0 ε c N Λ R Q z / ε ^ 2 =
      m z.2 + ε * S z - ((0 : ℝ) ^ 2)⁻¹ * (0 : ℝ) := by
    intro z
    simp only [mul_zero, sub_zero]
    exact inward_initial_flat_tilt_eq_cubic_remainder hε.ne' hN hR hQ
      (hH.differentiable (by simp)) hU₀ hU hp₁ hp₂ z
  have htr (k : ℕ) (hk : k ≤ n) (θ : Plane) :
      ‖iteratedFDeriv ℝ k (fun y => R₁ (B (θ, y), (θ, y)) - (-1 + Z (θ, y))) x‖ ≤
        (C₀ + C₁) * ε :=
    norm_iteratedFDeriv_inward_initial_normal_trace_le hε hR hQ hH hZ k x θ
      (htrace k hk θ) (hsegment k hk θ)
  have hBs : ContDiff ℝ ∞ B :=
    (contDiff_const.add (contDiff_const.mul (hQ.add contDiff_const))).add (contDiff_const.mul hH)
  have hV : ContDiff ℝ ∞ (fun z => R₁ (B z, z)) :=
    (contDiff_inwardTraceDirectional hR _).comp (hBs.prodMk contDiff_id)
  have hv (k : ℕ) (hk : k ≤ n) (θ : Plane) :
      ‖iteratedFDeriv ℝ k (fun y => R₁ (B (θ, y), (θ, y))) x‖ ≤ 1 + CZ + (C₀ + C₁) := by
    have hz : jets n x (fun y => Z (θ, y)) CZ := ⟨slice_smooth hZ θ, fun j hj => hbZ j hj θ⟩
    have hr : jets n x (fun y => R₁ (B (θ, y), (θ, y)) - (-1 + Z (θ, y))) ((C₀ + C₁) * ε) :=
      ⟨(slice_smooth hV θ).sub (contDiff_const.add hz.1), fun j hj => htr j hj θ⟩
    have he : (fun y => R₁ (B (θ, y), (θ, y))) =
        fun y => (-1 + Z (θ, y)) + (R₁ (B (θ, y), (θ, y)) - (-1 + Z (θ, y))) :=
      funext fun y => by ring
    rw [he]
    have h := (((jets.constant (-1 : ℝ)).add hz).add hr).2 k hk
    rw [abs_neg, abs_one] at h
    exact h.trans (add_le_add le_rfl (mul_le_of_le_one_right (add_nonneg hC₀ hC₁) hε₁))
  have hn := norm_iteratedFDeriv_inward_initial_normal_error_le hε hm hS
    (show ContDiff ℝ ∞ (fun _ : Phase => (0 : ℝ)) from contDiff_const) hR hQ hH hZ hZm
    n x hA hmj.2 hbS
    (fun k hk θ => (jets.constant (0 : ℝ)).2 k hk |>.trans_eq (abs_zero))
    hv htr
  simp only [mul_zero, add_zero] at hn
  refine hn.trans ?_
  calc
    _ = ε * ((2 : ℝ) ^ n *
        (2 * CS * (1 + CZ + (C₀ + C₁)) + (CT + ε * CS) * (C₀ + C₁))) := by ring
    _ ≤ _ := by
      gcongr
      exact mul_le_of_le_one_left hCS hε₁

/-- The two Cartesian Hessian terms in the initial mean identity before the
radial curvature correction. -/
@[expose] noncomputable def inwardInitialTangentialHessianError
    (J ε c : ℝ) (N Λ : ℕ) (R : ℝ × Phase → ℝ) (Q : Phase → ℝ) (y : Plane) : ℝ :=
  let B := inwardInitialHeight ε c N Λ R Q
  let U := fun z => R (B z, z)
  let H := inwardInitialCorrector ε c N Λ R Q
  let d := angularTime N
  let v₁ := angularX N Λ
  let v₂ := angularY N Λ
  let Y₁ : Phase := (v₁, ε • (1, 0))
  let Y₂ : Phase := (v₂, ε • (0, 1))
  let q := fun z => fderiv ℝ Q z (d, 0)
  let W₀ := fun z => q z ^ 2 - Q z + fderiv ℝ H z (d, 0) -
    (fderiv ℝ Q z (v₁, 0) ^ 2 + fderiv ℝ Q z (v₂, 0) ^ 2) / 4 -
    (c + inwardInitialGamma J ε c N Λ R Q z.2)
  let K (f : Plane → ℝ) θ := graphSecond f θ v₁ + graphSecond f θ v₂
  let flat := fun θ => U (θ, y) * (graphSecond B (θ, y) Y₁ + graphSecond B (θ, y) Y₂)
  let lead := fun θ => W₀ (θ, y) * K (fun α => Q (α, y)) θ +
    fderiv ℝ (fun α => Q (α, y)) θ d * K (fun α => H (α, y)) θ
  let mixed (v w : Plane) := angularMean (fun θ => q (θ, y) *
    fderiv ℝ (fun a => fderiv ℝ Q a (0, w)) (θ, y) (v, 0))
  (angularMean flat / ε ^ 4 - (angularMean lead + 2 * (mixed v₁ (1, 0) + mixed v₂ (0, 1)))) / 4

/-- Uniform slow-jet control of the full flat tangential Hessian error.
The order-two coefficient of the actual graph velocity is compared with
the leading one before differentiating either averaged product. -/
theorem exists_norm_iteratedFDeriv_inward_initial_flat_hessian_error_le
    (n : ℕ) (M L : ℝ) (hM : 1 ≤ M) (hL : 1 ≤ L) :
    ∃ C ≥ (0 : ℝ), ∀ {ε c : ℝ} {N Λ : ℕ}
      {Q : Phase → ℝ} {R : ℝ × Phase → ℝ},
      ε ≠ 0 → |ε| ≤ 1 → |c| ≤ M →
      ‖angularTime N‖ ≤ L → ‖angularX N Λ‖ ≤ L → ‖angularY N Λ‖ ≤ L →
      ContDiff ℝ ∞ R → ContDiff ℝ ∞ Q →
      ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q) → InwardPhasePeriodic Q →
      (∀ y, angularMean (fun θ => Q (θ, y)) = 0) →
      (∀ y, angularMean (fun θ => inwardInitialCorrector ε c N Λ R Q (θ, y)) = 0) →
      (∀ z, R (inwardInitialHeight ε c N Λ R Q z, z) ≠ 0) →
      ∀ x : Plane,
      let H := inwardInitialCorrector ε c N Λ R Q
      let U := fun z => R (inwardInitialHeight ε c N Λ R Q z, z)
      let A := fun z => inwardInitialRoundTilt 0 ε c N Λ R Q z / ε ^ 2
      let Γ := inwardInitialGamma 0 ε c N Λ R Q
      let q := fun z => fderiv ℝ Q z (angularTime N, 0)
      let W := fun z => (U z - 1 - ε * q z) / ε ^ 2
      (∀ θ, ∀ i ≤ n + 2, ‖iteratedFDeriv ℝ i Q (θ, x)‖ ≤ M) →
      (∀ θ, ∀ i ≤ n + 2, ‖iteratedFDeriv ℝ i H (θ, x)‖ ≤ M) →
      (∀ θ, ∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun y => U (θ, y)) x‖ ≤ M) →
      (∀ θ, ∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun y => W (θ, y)) x‖ ≤ M) →
      (∀ θ, ∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun y => A (θ, y)) x‖ ≤ M) →
      (∀ θ, ∀ i ≤ n, ‖iteratedFDeriv ℝ i (fun y => A (θ, y) + Γ y) x‖ ≤ |ε| * M) →
      ‖iteratedFDeriv ℝ n (inwardInitialTangentialHessianError 0 ε c N Λ R Q) x‖ ≤ |ε| * C := by
  choose E hE hcoef using fun i : Fin (n + 1) =>
    norm_iteratedFDeriv_inward_initial_flat_velocity_quadratic_error_le i.val M L hM hL
  let CE := ∑ i, E i
  have hCE : 0 ≤ CE := Finset.sum_nonneg (fun i _ => hE i)
  let D := L * (L * M)
  let C := (2 : ℝ) ^ n * (CE * D + L * M * D + M * (4 * D) + L * M * (3 * D))
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hD₀ : 0 ≤ D := by unfold D; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C / 2, by positivity, ?_⟩
  intro ε c N Λ Q R hε hε₁ hc hd hv₁ hv₂ hR hQ hH hQp hQm hHm hU x H U A Γ q W
    hbQ hbH hbU hbW hbA hbE
  let W₀ := fun z => q z ^ 2 - Q z + fderiv ℝ H z (angularTime N, 0) -
    (fderiv ℝ Q z (angularX N Λ, 0) ^ 2 + fderiv ℝ Q z (angularY N Λ, 0) ^ 2) / 4 -
    (c + Γ z.2)
  have hB : ContDiff ℝ ∞ (inwardInitialHeight ε c N Λ R Q) :=
    (contDiff_const.add (contDiff_const.mul (hQ.add contDiff_const))).add (contDiff_const.mul hH)
  have hUs : ContDiff ℝ ∞ U := hR.comp (hB.prodMk contDiff_id)
  have hs {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f) (v : Phase) :
      ContDiff ℝ ∞ (fun z => fderiv ℝ f z v) := contDiff_inwardTraceDirectional hf v
  have hAs : ContDiff ℝ ∞ A := by
    unfold A inwardInitialRoundTilt inwardRoundTilt
    simp only [one_div, zero_pow (by decide : 2 ≠ 0), inv_zero, zero_mul, sub_zero]
    exact ((((hB.sub (hUs.inv hU)).sub ((hs hB _).div_const _)).add
      ((((hs hB _).pow 2).add ((hs hB _).pow 2)).div_const _))).div_const _
  have hΓ : ContDiff ℝ ∞ Γ := by
    have he : Γ = fun y => -angularMean (fun θ => A (θ, y)) := by
      funext y
      simp only [Γ, inwardInitialGamma, A, div_eq_mul_inv, mul_comm _ ((ε ^ 2)⁻¹), angularMean_const_mul]
    rw [he]
    exact (contDiff_inward_angularMean hAs).neg
  have hW₀ : ContDiff ℝ ∞ W₀ :=
    (((((hs hQ _).pow 2).sub hQ).add (hs hH _)).sub
      ((((hs hQ _).pow 2).add ((hs hQ _).pow 2)).div_const _)).sub
      (contDiff_const.add (hΓ.comp contDiff_snd))
  have hWE (θ) (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDeriv ℝ i (fun y => W (θ, y) - W₀ (θ, y)) x‖ ≤ |ε| * CE := by
    let j : Fin (n + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
    have h := hcoef j hε hε₁ hc hd hv₁ hv₂ hR hQ hH hU θ x
      (fun l hl => hbQ θ l (hl.trans (by dsimp [j]; omega)))
      (fun l hl => hbH θ l (hl.trans (by dsimp [j]; omega)))
      (fun l hl => hbU θ l (hl.trans hi)) (fun l hl => hbA θ l (hl.trans hi))
      (fun l hl => hbE θ l (hl.trans hi))
    exact h.trans (mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun k _ => hE k) (Finset.mem_univ j)) (abs_nonneg _))
  let tail (v w : Plane) (y : Plane) :=
    let V : Phase := (v, 0)
    let Z : Phase := (0, w)
    let Y : Phase := (v, ε • w)
    let D' := fun z => 2 * fderiv ℝ (fun a => fderiv ℝ Q a Z) z V +
      ε * graphSecond Q z Z + graphSecond H z Y
    let P' := fun z => fderiv ℝ (fun a => fderiv ℝ H a V) z Z +
      fderiv ℝ (fun a => fderiv ℝ H a Z) z V + ε * graphSecond H z Z
    angularMean (fun θ => (W (θ, y) - W₀ (θ, y)) * graphSecond Q (θ, y) V) +
      ε * angularMean (fun θ => q (θ, y) * graphSecond Q (θ, y) Z + W (θ, y) * D' (θ, y)) +
      ε * angularMean (fun θ => q (θ, y) * P' (θ, y))
  have htail (v w : Plane) (hv : ‖v‖ ≤ L) (hw : ‖w‖ ≤ 1) :
      ‖iteratedFDeriv ℝ n (tail v w) x‖ ≤ |ε| * C := by
    have h := norm_iteratedFDeriv_inward_initial_tangential_hessian_tail_le
      hR hQ hW₀ hH n x v w hbQ hbH hbW hWE
    change ‖iteratedFDeriv ℝ n (tail v w) x‖ ≤ _ at h
    refine h.trans ?_
    have hv' : ‖((v, 0) : Phase)‖ ≤ L := by
      change max ‖v‖ ‖(0 : Plane)‖ ≤ L
      rw [norm_zero, max_eq_left (norm_nonneg v)]
      exact hv
    have hw' : ‖((0, w) : Phase)‖ ≤ L := by
      change max ‖(0 : Plane)‖ ‖w‖ ≤ L
      rw [norm_zero, max_eq_right (norm_nonneg w)]
      exact hw.trans hL
    have hy' : ‖((v, ε • w) : Phase)‖ ≤ L := by
      rw [Prod.norm_def, max_le_iff, norm_smul, Real.norm_eq_abs]
      exact ⟨hv, ((mul_le_of_le_one_left (norm_nonneg _) hε₁).trans hw).trans hL⟩
    have hd' : ‖((angularTime N, 0) : Phase)‖ ≤ L := by
      change max ‖angularTime N‖ ‖(0 : Plane)‖ ≤ L
      rw [norm_zero, max_eq_left (norm_nonneg _)]
      exact hd
    unfold C
    have hK : ∀ {a b : Phase}, ‖a‖ ≤ L → ‖b‖ ≤ L → ‖a‖ * (‖b‖ * M) ≤ D := by
      intro a b ha hb
      exact mul_le_mul ha (mul_le_mul_of_nonneg_right hb hM₀) (by positivity) hL₀
    have hD' : 2 * (‖((v, 0) : Phase)‖ * (‖((0, w) : Phase)‖ * M)) +
        |ε| * (‖((0, w) : Phase)‖ * (‖((0, w) : Phase)‖ * M)) +
        ‖((v, ε • w) : Phase)‖ * (‖((v, ε • w) : Phase)‖ * M) ≤ 4 * D := by
      have h₁ := mul_le_mul_of_nonneg_left (hK hv' hw') (by norm_num : (0 : ℝ) ≤ 2)
      have h₂ := (mul_le_mul_of_nonneg_left (hK hw' hw') (abs_nonneg ε)).trans
        (mul_le_of_le_one_left hD₀ hε₁)
      exact (add_le_add (add_le_add h₁ h₂) (hK hy' hy')).trans_eq (by ring)
    have hP' : ‖((0, w) : Phase)‖ * (‖((v, 0) : Phase)‖ * M) +
        ‖((v, 0) : Phase)‖ * (‖((0, w) : Phase)‖ * M) +
        |ε| * (‖((0, w) : Phase)‖ * (‖((0, w) : Phase)‖ * M)) ≤ 3 * D := by
      have h₃ := (mul_le_mul_of_nonneg_left (hK hw' hw') (abs_nonneg ε)).trans
        (mul_le_of_le_one_left hD₀ hε₁)
      exact (add_le_add (add_le_add (hK hw' hv') (hK hv' hw')) h₃).trans_eq (by ring)
    gcongr
    all_goals first | exact hK hv' hv' | exact hK hw' hw'
  let v₁ := angularX N Λ
  let v₂ := angularY N Λ
  let w₁ : Plane := (1, 0)
  let w₂ : Plane := (0, 1)
  have heq : inwardInitialTangentialHessianError 0 ε c N Λ R Q =
      fun y => (1 / 4 : ℝ) • (tail v₁ w₁ y + tail v₂ w₂ y) := by
    funext y
    have h := inward_initial_tangential_hessian_error_eq (J := 0)
      hε hR hQ hH hQp hQm hHm y
    unfold inwardInitialTangentialHessianError
    simp only [smul_eq_mul, planarNormSq] at h ⊢
    convert congrArg (fun a : ℝ => a / 4) h using 1
    dsimp [tail, W₀, W, q, H, U, Γ, v₁, v₂, w₁, w₂]
    ring
  have ht (v w : Plane) : ContDiff ℝ ∞ (tail v w) := by
    have hWs : ContDiff ℝ ∞ W :=
      ((hUs.sub contDiff_const).sub (contDiff_const.mul (hs hQ _))).div_const _
    have h₂ {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f) (a b : Phase) :
        ContDiff ℝ ∞ (fun z => fderiv ℝ (fun p => fderiv ℝ f p a) z b) :=
      hs (hs hf a) b
    exact ((contDiff_inward_angularMean ((hWs.sub hW₀).mul (h₂ hQ _ _))).add
      (contDiff_const.mul (contDiff_inward_angularMean
        (((hs hQ _).mul (h₂ hQ _ _)).add (hWs.mul
          (((contDiff_const.mul (h₂ hQ _ _)).add (contDiff_const.mul (h₂ hQ _ _))).add
            (h₂ hH _ _))))))).add (contDiff_const.mul (contDiff_inward_angularMean
              ((hs hQ _).mul (((h₂ hH _ _).add (h₂ hH _ _)).add
                (contDiff_const.mul (h₂ hH _ _))))))
  rw [heq, iteratedFDeriv_const_smul_apply' (((ht v₁ w₁).add (ht v₂ w₂)).contDiffAt.of_le
    (by simp)), norm_smul, Real.norm_eq_abs,
    fun_iteratedFDeriv_add ((ht v₁ w₁).of_le (by simp)) ((ht v₂ w₂).of_le (by simp))]
  have h₁ := htail v₁ w₁ hv₁ (by norm_num [w₁, Prod.norm_def])
  have h₂ := htail v₂ w₂ hv₂ (by norm_num [w₂, Prod.norm_def])
  refine (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add h₁ h₂))
    (abs_nonneg _)).trans_eq ?_
  rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  ring

/-- The planar model residual in independent radial, angular and slow
coordinates. Its radial derivative is taken with both chart variables fixed. -/
@[expose] noncomputable def inwardInitialFlatModelResidual
    (ε ℓ : ℝ) (N Λ : ℕ) (G R : ℝ × Phase → ℝ) (p : ℝ × Phase) : ℝ :=
  flatGraphResidual ε p.1 (R p) (fderiv ℝ R p (1, 0)) (ε ^ 2 * ℓ)
    (fderiv ℝ R p (0, (angularTime N, 0)))
    (graphSecond G p (0, (angularX N Λ, ε • (1, 0))) +
      graphSecond G p (0, (angularY N Λ, ε • (0, 1))))

/-- In the planar chart the graph mean error consists of the normal, tangential
Hessian and flux errors and the residual evaluated on the same cubic graph. -/
theorem inward_initial_graph_mean_error_flat_eq
    {ε c ℓ : ℝ} {N Λ : ℕ} {G R : ℝ × Phase → ℝ} {Q : Phase → ℝ} (hQ : Differentiable ℝ Q)
    (hH : Differentiable ℝ (inwardInitialCorrector ε c N Λ R Q)) :
    let B := inwardInitialHeight ε c N Λ R Q
    let U := fun z => R (B z, z)
    let U₁ := fun z => fderiv ℝ R (B z, z) (1, 0)
    let V (Y : Phase) (x : Plane) := angularMean (fun θ => U (θ, x) * fderiv ℝ B (θ, x) Y)
    let Y₁ : Phase := (angularX N Λ, ε • (1, 0))
    let Y₂ : Phase := (angularY N Λ, ε • (0, 1))
    inwardInitialGraphMeanError 0 ε c ℓ N Λ G R Q =
      fun y => (angularMean (fun θ => inwardInitialRoundTilt 0 ε c N Λ R Q (θ, y) * U₁ (θ, y)) /
        ε ^ 2 - inwardInitialGamma 0 ε c N Λ R Q y) +
        inwardInitialTangentialHessianError 0 ε c N Λ R Q y -
        ((fderiv ℝ (V Y₁) y (1, 0) + fderiv ℝ (V Y₂) y (0, 1)) / (2 * ε ^ 3) -
          inwardLeadingFluxDiv N Λ Q y / 2) -
        angularMean (fun θ => inwardInitialFlatModelResidual ε ℓ N Λ G R (B (θ, y), (θ, y))) /
          ε ^ 2 := by
  intro B U U₁ V Y₁ Y₂
  funext y
  have h {f : Phase → ℝ} (hf : Differentiable ℝ f) (θ v : Plane) :
      fderiv ℝ (fun α => f (α, y)) θ v = fderiv ℝ f (θ, y) (v, 0) :=
    congrArg (fun L : Plane →L[ℝ] ℝ => L v)
      (((hf (θ, y)).hasFDerivAt.comp θ (hasFDerivAt_prodMk_left θ y)).fderiv)
  unfold inwardInitialGraphMeanError inwardInitialTangentialHessianError inwardInitialFlatModelResidual
  simp only [inwardRoundLaplacian, planarNormSq, zero_pow (by decide : 2 ≠ 0), inv_zero, zero_mul, sub_zero]
  dsimp only [B, U, U₁, V, Y₁, Y₂]
  simp_rw [h hQ, h hH]
  ring

/-- Smoothness of the planar residual evaluated on the actual graph
uses the nonvanishing of the graph velocity. -/
theorem contDiff_inwardInitialFlatModelResidual_on_graph
    {ε c ℓ : ℝ} {N Λ : ℕ} {G R : ℝ × Phase → ℝ} {Q : Phase → ℝ}
    (hG : ContDiff ℝ ∞ G) (hR : ContDiff ℝ ∞ R) (hQ : ContDiff ℝ ∞ Q)
    (hH : ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q))
    (hU : ∀ z, R (inwardInitialHeight ε c N Λ R Q z, z) ≠ 0) :
    ContDiff ℝ ∞ (fun z => inwardInitialFlatModelResidual ε ℓ N Λ G R
      (inwardInitialHeight ε c N Λ R Q z, z)) := by
  let B := inwardInitialHeight ε c N Λ R Q
  have hB : ContDiff ℝ ∞ B :=
    (contDiff_const.add (contDiff_const.mul (hQ.add contDiff_const))).add (contDiff_const.mul hH)
  have hgraph := hB.prodMk (contDiff_id : ContDiff ℝ ∞ (id : Phase → Phase))
  have hU' : ContDiff ℝ ∞ (fun z => R (B z, z)) := hR.comp hgraph
  have hdir (v : ℝ × Phase) := (contDiff_inwardTraceDirectional hR v).comp hgraph
  have h₂ (v : ℝ × Phase) :=
    (contDiff_inwardTraceDirectional (contDiff_inwardTraceDirectional hG v) v).comp hgraph
  unfold inwardInitialFlatModelResidual flatGraphResidual
  dsimp only
  exact ((((hdir _).div_const _).add
    ((hB.sub (contDiff_const.div hU' hU)).mul (hdir _))).add contDiff_const).add
      (((h₂ _).add (h₂ _)).div_const _)

/-- A core residual of size epsilon cubed in slow jets contributes at
most epsilon times its bound to the normalized mean error. -/
theorem norm_iteratedFDeriv_inward_initial_flat_residual_mean_le
    {ε c ℓ : ℝ} {N Λ : ℕ} {G R : ℝ × Phase → ℝ} {Q : Phase → ℝ}
    (hε : 0 < ε) (hG : ContDiff ℝ ∞ G) (hR : ContDiff ℝ ∞ R) (hQ : ContDiff ℝ ∞ Q)
    (hH : ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q))
    (hU : ∀ z, R (inwardInitialHeight ε c N Λ R Q z, z) ≠ 0)
    (n : ℕ) (x : Plane) {C : ℝ} :
    let B := inwardInitialHeight ε c N Λ R Q
    let F := fun z => inwardInitialFlatModelResidual ε ℓ N Λ G R (B z, z)
    (∀ θ : Plane, ‖iteratedFDeriv ℝ n (fun y => F (θ, y)) x‖ ≤ C * ε ^ 3) →
    ‖iteratedFDeriv ℝ n (fun y => angularMean (fun θ => F (θ, y)) / ε ^ 2) x‖ ≤ C * ε := by
  intro B F hF
  have hf : ContDiff ℝ ∞ F := contDiff_inwardInitialFlatModelResidual_on_graph hG hR hQ hH hU
  have hm := contDiff_inward_angularMean hf
  have hb := norm_iteratedFDeriv_angularMean_slices_le hf n x (fun s t _ _ => hF (s, t))
  simp only [div_eq_mul_inv, mul_comm _ (ε ^ 2)⁻¹]
  change ‖iteratedFDeriv ℝ n (fun y => (ε ^ 2)⁻¹ • angularMean (fun θ => F (θ, y))) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (hm.contDiffAt.of_le (by simp)), norm_smul,
    Real.norm_eq_abs, abs_inv, abs_of_pos (pow_pos hε 2)]
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
  field_simp [hε.ne']

/-- This strict-margin estimate uses the actual round mean identity.
The graph budget includes the planar terms, the core residual on the
cubic graph, and the explicit curvature correction. -/
theorem inward_initial_gamma_pos_of_flat_core_budgets
    {G R : ℝ × Phase → ℝ} {Q : Phase → ℝ} {H₀ F : Plane → ℝ}
    {J ε c ℓ Gb m M En Eh Ef Er Ed Et : ℝ} {N Λ : ℕ} {y : Plane}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hM : 1 ≤ M)
    (hG : ContDiff ℝ ∞ G) (hR : ContDiff ℝ ∞ R) (hQ : ContDiff ℝ ∞ Q)
    (hH : ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q))
    (hGR : ∀ z, R z = 2 * fderiv ℝ G z (1, 0)) (hQp : InwardPhasePeriodic Q)
    (hRp : ∀ κ, InwardPhasePeriodic (fun z => R (κ, z)))
    (hGp : ∀ κ, InwardPhasePeriodic (fun z => G (κ, z)))
    (hU : ∀ z, R (inwardInitialHeight ε c N Λ R Q z, z) ≠ 0) (hH₀ : ContDiff ℝ 2 H₀)
    (hy : ‖y‖ ≤ M) (hY : ‖ε • inwardInitialPhaseLift ε N Λ‖ ≤ M)
    (hYy : ‖(ε • inwardInitialPhaseLift ε N Λ) y‖ ≤ M)
    (hQj : ∀ θ : Plane, ∀ k ≤ 1, ‖iteratedFDeriv ℝ k Q (θ, y)‖ ≤ M)
    (hHj : ∀ θ : Plane, ∀ k ≤ 1, ‖iteratedFDeriv ℝ k
      (inwardInitialCorrector ε c N Λ R Q) (θ, y)‖ ≤ M)
    (hGj : ∀ θ : Plane, ∀ k ≤ 2, ‖iteratedFDeriv ℝ k (fun x =>
      G (inwardInitialHeight ε c N Λ R Q (θ, x), (θ, x))) y‖ ≤ M)
    (htarget : 2 * ℓ + angularFunctional N Λ (fun θ => Q (θ, y)) + F y / 2 -
      inwardLeadingFluxDiv N Λ Q y / 4 ≤ -m) :
    let B := inwardInitialHeight ε c N Λ R Q
    let U := fun z => R (B z, z)
    let U₁ := fun z => fderiv ℝ R (B z, z) (1, 0)
    let V (Y : Phase) (x : Plane) := angularMean (fun θ => U (θ, x) * fderiv ℝ B (θ, x) Y)
    let Y₁ : Phase := (angularX N Λ, ε • (1, 0))
    let Y₂ : Phase := (angularY N Λ, ε • (0, 1))
    let P := fun x => angularMean (fun θ => G (B (θ, x), (θ, x))) -
      (Gb + ε ^ 2 * (H₀ x + c / 2))
    (En + Eh + Ef + Er) * ε + (1 / (4 * J ^ 2)) * (14 * M ^ 4 * (ε ^ 2)⁻¹) + Ed + Et < m →
    |angularMean (fun θ => inwardInitialRoundTilt 0 ε c N Λ R Q (θ, y) * U₁ (θ, y)) /
        ε ^ 2 - inwardInitialGamma 0 ε c N Λ R Q y| ≤ En * ε →
    |inwardInitialTangentialHessianError 0 ε c N Λ R Q y| ≤ Eh * ε →
    |(fderiv ℝ (V Y₁) y (1, 0) + fderiv ℝ (V Y₂) y (0, 1)) / (2 * ε ^ 3) -
          inwardLeadingFluxDiv N Λ Q y / 2| ≤ Ef * ε →
    (∀ θ : Plane, |inwardInitialFlatModelResidual ε ℓ N Λ G R (B (θ, y), (θ, y))| ≤ Er * ε ^ 3) →
    |inwardRoundLaplacian J 1 P y (1, 0) (0, 1) y / (2 * ε ^ 2)| ≤ Ed →
    |(inwardRoundLaplacian J 1 H₀ y (1, 0) (0, 1) y - F y) / 2| ≤ Et →
    0 < inwardInitialGamma J ε c N Λ R Q y := by
  intro B U U₁ V Y₁ Y₂ P hsmall hn hh hf hr hd ht
  have hcurv := (norm_iteratedFDeriv_inward_initial_curvature_le (n := 0) (J := J) (ℓ := ℓ)
    hε hε₁ hM hG (hR.of_le (by simp)) hQ hH hGR hQp hRp hGp hU y hy hY hYy hQj hHj hGj).2
  norm_num [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hcurv
  have hres := norm_iteratedFDeriv_inward_initial_flat_residual_mean_le (ℓ := ℓ) (C := Er)
    hε hG hR hQ hH hU 0 y (by
      intro θ
      simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hr θ)
  simp only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hres
  have he := congrFun (inward_initial_graph_mean_error_flat_eq (G := G) (R := R)
    (ε := ε) (c := c) (ℓ := ℓ) (N := N) (Λ := Λ) (hQ.differentiable (by simp))
    (hH.differentiable (by simp))) y
  have hflat : |inwardInitialGraphMeanError 0 ε c ℓ N Λ G R Q y| ≤ (En + Eh + Ef + Er) * ε := by
    rw [he]
    exact (((abs_sub _ _).trans (add_le_add ((abs_sub _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add hn hh)) hf)) hres)).trans_eq (by ring))
  have hgraph : |inwardInitialGraphMeanError J ε c ℓ N Λ G R Q y| ≤
      (En + Eh + Ef + Er) * ε + (1 / (4 * J ^ 2)) * (14 * M ^ 4 * (ε ^ 2)⁻¹) := by
    rw [show inwardInitialGraphMeanError J ε c ℓ N Λ G R Q y =
      inwardInitialGraphMeanError 0 ε c ℓ N Λ G R Q y +
        (inwardInitialGraphMeanError J ε c ℓ N Λ G R Q y -
          inwardInitialGraphMeanError 0 ε c ℓ N Λ G R Q y) by ring]
    exact (abs_add_le _ _).trans (add_le_add hflat (hcurv.trans_eq (by ring)))
  exact inward_initial_gamma_pos_of_error_budgets (Gb := Gb)
    hε.ne' hG (hR.of_le (by simp)) hQ hH hGR hQp hRp hGp hU hH₀ htarget hsmall hgraph hd ht

/-- The quadratic tilt with the first velocity term canceled algebraically.
This expression is evaluated before taking any Fourier coefficients. -/
@[expose] noncomputable def inwardQuadraticCanceledTilt (ε c : ℝ) (P Λ : ℕ)
    (R : ℝ × Phase → ℝ) (Q : Phase → ℝ) (p : Phase) : ℝ :=
  let U := R (1 + ε ^ 2 * (Q p + c), p)
  let q := inwardTraceDirectional (0, (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ))) Q p
  let W := (U - (1 + ε * q)) / ε ^ 2
  Q p + c + (W - q * (q + ε * W)) / U + planarNormSq (inwardTiltAngular ε P Λ Q p) / 4

/-- The canceled expression is exactly the normalized incident tilt,
including the actual velocity on the quadratic graph. -/
theorem inwardQuadraticNormalizedTilt_eq_canceled {ε c : ℝ} {P Λ : ℕ}
    {R : ℝ × Phase → ℝ} {Q : Phase → ℝ} (hε : ε ≠ 0) (hQ : Differentiable ℝ Q)
    (hU : ∀ p, R (1 + ε ^ 2 * (Q p + c), p) ≠ 0) :
    inwardQuadraticNormalizedTilt ε c P Λ R Q = inwardQuadraticCanceledTilt ε c P Λ R Q := by
  funext p
  exact inward_tilt_on_quadratic_graph_div_sq_eq R p hε (hQ p) (hU p)

private theorem norm_iteratedFDeriv_tilt_character (n : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ n (fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I)) t‖ = 1 := by
  let f := fun s : ℝ ↦ Complex.exp ((s : ℂ) * Complex.I)
  have hd (s : ℝ) : HasDerivAt f (Complex.I * f s) s := by
    simpa only [f, Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul, mul_one, mul_comm] using ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt
      (x := s)).mul_const Complex.I).cexp
  have hj (k : ℕ) : iteratedDeriv k f = fun s ↦ Complex.I ^ k * f s := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [iteratedDeriv_succ, ih]
      funext s
      rw [((hd s).const_mul (Complex.I ^ k)).deriv, pow_succ, mul_assoc]
  change ‖iteratedFDeriv ℝ n f t‖ = 1
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, hj, Complex.norm_mul, norm_pow,
    Complex.norm_I, one_pow, one_mul]
  exact Complex.norm_exp_ofReal_mul_I t

private noncomputable def correctorAngularPhase (q : WaveLattice) : Phase →L[ℝ] ℝ :=
  ((q.1.1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
    (q.1.2 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).comp
      (ContinuousLinearMap.fst ℝ Plane Plane)

private theorem norm_correctorAngularPhase_le (q : WaveLattice) :
    ‖correctorAngularPhase q‖ ≤ latticeWeight q := by
  apply ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans (one_le_lattice_weight q))
  intro z
  change ‖(q.1.1 : ℝ) * z.1.1 + (q.1.2 : ℝ) * z.1.2‖ ≤ _
  have h₁ : ‖z.1.1‖ ≤ ‖z‖ :=
    ((le_max_left _ _ : ‖z.1.1‖ ≤ ‖z.1‖)).trans (le_max_left _ _)
  have h₂ : ‖z.1.2‖ ≤ ‖z‖ :=
    ((le_max_right _ _ : ‖z.1.2‖ ≤ ‖z.1‖)).trans (le_max_left _ _)
  rw [Real.norm_eq_abs]
  refine (abs_add_le _ _).trans ?_
  simp only [abs_mul]
  rw [← Real.norm_eq_abs z.1.1, ← Real.norm_eq_abs z.1.2]
  calc
    _ ≤ |(q.1.1 : ℝ)| * ‖z‖ + |(q.1.2 : ℝ)| * ‖z‖ :=
      add_le_add (mul_le_mul_of_nonneg_left h₁ (abs_nonneg _))
        (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _))
    _ ≤ _ := by
      rw [← add_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      unfold latticeWeight quadHeight
      linarith only [abs_nonneg (q.1.2 : ℝ), abs_nonneg (q.2.1 : ℝ), abs_nonneg (q.2.2 : ℝ)]

private theorem norm_iteratedFDeriv_corrector_character_le (n : ℕ) (q : WaveLattice) (z : Phase) :
    ‖iteratedFDeriv ℝ n (fun p : Phase => latticeChar 1 p.1 0 q) z‖ ≤ latticeWeight q ^ n := by
  let φ := correctorAngularPhase q
  let f := fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)
  have hf : ContDiff ℝ ∞ f := (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp
  have he : (fun p : Phase => latticeChar 1 p.1 0 q) = f ∘ φ := by
    funext p
    simp only [latticeChar, mul_zero, sub_zero]
    rfl
  rw [he, φ.iteratedFDeriv_comp_right hf z (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [norm_iteratedFDeriv_tilt_character, one_mul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_correctorAngularPhase_le q) n

/-- Fourier inversion of the canceled tilt gives uniform joint slow and
angular jets of the cubic height on a family of packet charts. The
Fourier input is the regular, canceled expression and its mixed jets. -/
theorem exists_uniform_inwardInitialCorrector_jets_of_canceled_tilt {ι : Type*}
    (ε c : ι → ℝ) (N Λ : ℕ) (R : ι → ℝ × Phase → ℝ) (Q : ι → Phase → ℝ)
    (hε : ∀ i, ε i ≠ 0) (hR : ∀ i, ContDiff ℝ ∞ (R i)) (hQ : ∀ i, ContDiff ℝ ∞ (Q i))
    (hU : ∀ i z, R i (1 + ε i ^ 2 * (Q i z + c i), z) ≠ 0) :
    let T (i : ι) := inwardQuadraticCanceledTilt (ε i) (c i) (10 * N) Λ
      (fun p => R i (p.1, (p.2.2, p.2.1))) (fun p => Q i (p.2, p.1))
    let F (i : ι) (p : Phase) := ((T i p : ℝ) : ℂ)
    (∀ i y t, Function.Periodic (fun s => T i (y, s, t)) (2 * Real.pi)) →
    (∀ i y s, Function.Periodic (fun t => T i (y, s, t)) (2 * Real.pi)) →
    (∀ m r u : ℕ, ∃ C ≥ 0, ∀ i y, ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ
        Set.Icc (0 : ℝ) (2 * Real.pi), ∀ v : Fin m → Plane,
      ‖torusTiltAngularJet r u (fun α => iteratedFDeriv ℝ m (fun x => F i (x, α)) y v) θ‖ ≤
        C * ∏ j, ‖v j‖) →
    (∀ i, ContDiff ℝ ∞ (inwardInitialCorrector (ε i) (c i) N Λ (R i) (Q i))) ∧
    ∀ n, ∃ C ≥ 0, ∀ i z,
      ‖iteratedFDeriv ℝ n (inwardInitialCorrector (ε i) (c i) N Λ (R i) (Q i)) z‖ ≤ C := by
  intro T F hp₁ hp₂ hmix
  let P := 10 * N
  have heq (i : ι) : inwardQuadraticNormalizedTilt (ε i) (c i) P Λ
      (fun p => R i (p.1, (p.2.2, p.2.1))) (fun p => Q i (p.2, p.1)) = T i :=
    inwardQuadraticNormalizedTilt_eq_canceled (hε i)
      (((hQ i).comp (contDiff_snd.prodMk contDiff_fst)).differentiable (by simp)) (fun p => hU i (p.2, p.1))
  have hF (i : ι) : ContDiff ℝ ∞ (F i) := by
    change ContDiff ℝ ∞ (Complex.ofRealCLM ∘ T i)
    rw [← heq i]
    exact Complex.ofRealCLM.contDiff.comp (contDiff_inwardQuadraticNormalizedTilt _ _ _ _
      ((hR i).comp (contDiff_fst.prodMk (contDiff_snd.snd.prodMk contDiff_snd.fst)))
      ((hQ i).comp (contDiff_snd.prodMk contDiff_fst)) (fun p => hU i (p.2, p.1)))
  have hpF₁ (i y t) : Function.Periodic (fun s => F i (y, s, t)) (2 * Real.pi) :=
    fun s => congrArg Complex.ofReal (hp₁ i y t s)
  have hpF₂ (i y s) : Function.Periodic (fun t => F i (y, s, t)) (2 * Real.pi) :=
    fun t => congrArg Complex.ofReal (hp₂ i y s t)
  choose A hA hAjet using fun n k =>
    exists_weighted_torusTiltLatticeCoeff_family_le hF hpF₁ hpF₂
      (fun _ => Set.univ) (fun _ _ => 1) (fun _ _ _ => zero_le_one)
      (fun m r u => by
        obtain ⟨C, hC, hb⟩ := hmix m r u
        exact ⟨C, hC, fun i y _ θ hθ v => by simpa only [mul_one] using hb i y θ hθ v⟩)
      k (n + 9)
  let coef (i : ι) (q : WaveLattice) (y : Plane) :=
    latticeTemporalPrimitive P (torusTiltLatticeCoeff (fun θ => F i (y, θ))) q
  let X (q : WaveLattice) (z : Phase) := latticeChar 1 z.1 0 q
  let g (i : ι) (q : WaveLattice) (z : Phase) := coef i q z.2 * X q z
  have hcoef (i q) : ContDiff ℝ ∞ (coef i q) := by
    unfold coef latticeTemporalPrimitive
    exact (contDiff_torusTiltLatticeCoeff (hF i) q).div_const _
  have hg (i q) : ContDiff ℝ ∞ (g i q) :=
    ((hcoef i q).comp contDiff_snd).mul ((contDiff_lattice_char 1 q).comp
      (contDiff_fst.prodMk contDiff_const))
  let B (n : ℕ) := ∑ k ∈ Finset.range (n + 1), (P : ℝ) * A n k
  have hB (n : ℕ) : 0 ≤ B n := Finset.sum_nonneg (fun k _ => mul_nonneg (Nat.cast_nonneg _) (hA n k))
  have hc (i q x) (n k : ℕ) (hk : k ≤ n) :
      ‖iteratedFDeriv ℝ k (coef i q) x‖ ≤ B n * (latticeWeight q)⁻¹ ^ (n + 8) := by
    have hw : 0 < latticeWeight q := zero_lt_one.trans_le (one_le_lattice_weight q)
    have h := (weighted_iteratedFDeriv_torusTiltTemporalPrimitive_le (hF i) P k (n + 8) x q).trans
      (mul_le_mul_of_nonneg_left (hAjet n k i x (Set.mem_univ _) q) (Nat.cast_nonneg _))
    simp only [mul_one] at h
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hw _), mul_comm]
    exact h.trans (Finset.single_le_sum (fun k _ => mul_nonneg (Nat.cast_nonneg _) (hA n k))
      (Finset.mem_range_succ_iff.mpr hk))
  let V (n : ℕ) (q : WaveLattice) := (2 : ℝ) ^ n * B n * (latticeWeight q)⁻¹ ^ 8
  have hV (n : ℕ) : Summable (V n) := summable_inv_lattice_weight_pow_eight.mul_left _
  have hterm (i q z) (n : ℕ) : ‖iteratedFDeriv ℝ n (g i q) z‖ ≤ V n q := by
    have hw : 0 < latticeWeight q := zero_lt_one.trans_le (one_le_lattice_weight q)
    have hslow (k : ℕ) (hk : k ≤ n) :
        ‖iteratedFDeriv ℝ k (fun z : Phase => coef i q z.2) z‖ ≤
          B n * (latticeWeight q)⁻¹ ^ (n + 8) := by
      let L := ContinuousLinearMap.snd ℝ Plane Plane
      change ‖iteratedFDeriv ℝ k (coef i q ∘ L) z‖ ≤ _
      rw [L.iteratedFDeriv_comp_right (hcoef i q) z (by simp)]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg L) (ContinuousLinearMap.norm_snd_le ℝ Plane Plane))).trans
          (hc i q (L z) n k hk)
    refine (norm_iteratedFDeriv_mul_le ((hcoef i q).comp contDiff_snd)
      ((contDiff_lattice_char 1 q).comp (contDiff_fst.prodMk contDiff_const)) z (by simp)).trans ?_
    calc
      _ ≤ ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (B n * (latticeWeight q)⁻¹ ^ 8) := by
        apply Finset.sum_le_sum
        intro k hk
        rw [mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        calc
          _ ≤ (B n * (latticeWeight q)⁻¹ ^ (n + 8)) * latticeWeight q ^ n :=
            mul_le_mul (hslow k (Finset.mem_range_succ_iff.mp hk))
              ((norm_iteratedFDeriv_corrector_character_le (n - k) q z).trans
                (pow_le_pow_right₀ (one_le_lattice_weight q) (Nat.sub_le _ _)))
              (norm_nonneg _) (mul_nonneg (hB n) (by positivity))
          _ = _ := by
            rw [pow_add, mul_assoc, mul_right_comm ((latticeWeight q)⁻¹ ^ n),
              ← mul_pow, inv_mul_cancel₀ hw.ne', one_pow, one_mul]
      _ = V n q := by
        unfold V
        rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat,
          mul_assoc]
  let G (i : ι) (z : Phase) := ∑' q, g i q z
  have hGs (i : ι) : ContDiff ℝ ∞ (G i) := by
    rw [contDiff_infty]
    intro n
    exact contDiff_tsum (fun q => (hg i q).of_le (by simp)) (fun k _ => hV k)
      (fun k q z _ => hterm i q z k)
  have hHeq (i : ι) : inwardInitialCorrector (ε i) (c i) N Λ (R i) (Q i) =
      Complex.reCLM ∘ G i := by
    funext z
    unfold inwardInitialCorrector inwardQuadraticTiltCorrector inwardTemporalCorrector layerFastInverse
      latticeReconstruct latticeSeries
    simp only [heq i, P, G, g, X, coef, F, Complex.reCLM_apply, Function.comp_apply]
  refine ⟨fun i => ?_, fun n => ?_⟩
  · rw [hHeq i]
    exact Complex.reCLM.contDiff.comp (hGs i)
  · refine ⟨‖Complex.reCLM‖ * ∑' q, V n q, mul_nonneg (norm_nonneg _)
      (tsum_nonneg (fun q => mul_nonneg (mul_nonneg (by positivity) (hB n)) (by positivity))), fun i z => ?_⟩
    rw [hHeq i]
    refine (Complex.reCLM.norm_iteratedFDeriv_comp_left (hGs i).contDiffAt (by simp)).trans
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    change ‖iteratedFDeriv ℝ n (fun z => ∑' q, g i q z) z‖ ≤ _
    rw [iteratedFDeriv_tsum_apply (N := (n : ℕ∞)) (fun q => (hg i q).of_le (by simp))
      (fun k _ => hV k) (fun k q z _ => hterm i q z k) le_rfl]
    exact tsum_of_norm_bounded (hV n).hasSum (fun q => hterm i q z n)

private theorem iteratedFDeriv_affine_apply {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : F → G} (hf : ContDiff ℝ ∞ f) (L : E →L[ℝ] F) (b : F) (n : ℕ) (x : E)
    (v : Fin n → E) :
    iteratedFDeriv ℝ n (fun y => f (b + L y)) x v =
      iteratedFDeriv ℝ n f (b + L x) (fun j => L (v j)) := by
  let g := fun z => f (b + z)
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_const.add contDiff_id)
  change iteratedFDeriv ℝ n (g ∘ L) x v = _
  rw [L.iteratedFDeriv_comp_right hg x (by simp)]
  change iteratedFDeriv ℝ n (fun z => f (b + z)) (L x) (fun j => L (v j)) = _
  rw [iteratedFDeriv_comp_add_left]

private theorem norm_iteratedFDeriv_affine_le {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : F → G} (hf : ContDiff ℝ ∞ f) {L : E →L[ℝ] F} (hL : ‖L‖ ≤ 1) (b : F) (n : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ n (fun y => f (b + L y)) x‖ ≤ ‖iteratedFDeriv ℝ n f (b + L x)‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
  intro v
  rw [iteratedFDeriv_affine_apply hf L b]
  exact (ContinuousMultilinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀
      (fun _ _ => norm_nonneg _) (fun j _ => (L.le_opNorm _).trans
        (mul_le_of_le_one_left (norm_nonneg (v j)) hL))) (norm_nonneg _))

private theorem norm_iteratedFDeriv_iteratedFDeriv_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ ∞ f) (n m : ℕ) (x : E) :
    ‖iteratedFDeriv ℝ m (iteratedFDeriv ℝ n f) x‖ ≤
      ‖iteratedFDeriv ℝ (n + m) f x‖ := by
  induction n generalizing m with
  | zero =>
    rw [iteratedFDeriv_zero_eq_comp, zero_add]
    exact ((continuousMultilinearCurryFin0 ℝ E F).symm.norm_iteratedFDeriv_comp_left f x m).le
  | succ n ih =>
    let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) F).symm
    let L' := L.toContinuousLinearEquiv.toContinuousLinearMap
    let g := fderiv ℝ (iteratedFDeriv ℝ n f)
    let D := iteratedFDeriv ℝ m g x
    have hs : ContDiff ℝ ∞ g :=
      (hf.iteratedFDeriv_right (i := n) (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)
    have he := L'.iteratedFDeriv_comp_left hs.contDiffAt (i := m) (x := x) (by simp)
    have hb : ‖L'.compContinuousMultilinearMap D‖ ≤ ‖D‖ := by
      apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
      intro v
      change ‖L (D v)‖ ≤ ‖D‖ * ∏ j, ‖v j‖
      rw [L.norm_map]
      exact D.le_opNorm v
    rw [iteratedFDeriv_succ_eq_comp_left]
    change ‖iteratedFDeriv ℝ m (L' ∘ g) x‖ ≤ _
    rw [he]
    refine hb.trans ?_
    change ‖iteratedFDeriv ℝ m (fderiv ℝ (iteratedFDeriv ℝ n f)) x‖ ≤ _
    rw [norm_iteratedFDeriv_fderiv, Nat.succ_add, Nat.add_succ]
    exact ih (m + 1)

private noncomputable def jetEvaluationLinear {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} (v : Fin n → E) : (E [×n]→L[ℝ] F) →ₗ[ℝ] F where
  toFun a := a v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private noncomputable def jetEvaluation {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} (v : Fin n → E) : (E [×n]→L[ℝ] F) →L[ℝ] F :=
  (jetEvaluationLinear v).mkContinuous (∏ j, ‖v j‖) (fun a => by
    change ‖a v‖ ≤ _
    rw [mul_comm]
    exact a.le_opNorm v)

private theorem norm_iteratedFDeriv_jet_eval_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ ∞ f) (n m : ℕ) (x : E) (v : Fin n → E) :
    ‖iteratedFDeriv ℝ m (fun z => iteratedFDeriv ℝ n f z v) x‖ ≤
      ‖iteratedFDeriv ℝ (n + m) f x‖ * ∏ j, ‖v j‖ := by
  let L : (E [×n]→L[ℝ] F) →L[ℝ] F := jetEvaluation v
  have hL : ‖L‖ ≤ ∏ j, ‖v j‖ := LinearMap.mkContinuous_norm_le _ (by positivity) _
  have hd := hf.iteratedFDeriv_right (i := n) (m := ∞) (by simp)
  change ‖iteratedFDeriv ℝ m (L ∘ iteratedFDeriv ℝ n f) x‖ ≤ _
  refine (L.norm_iteratedFDeriv_comp_left hd.contDiffAt (by simp)).trans ?_
  exact (mul_le_mul hL (norm_iteratedFDeriv_iteratedFDeriv_le hf n m x)
    (norm_nonneg _) (Finset.prod_nonneg (fun j _ => norm_nonneg (v j)))).trans_eq (mul_comm _ _)

private theorem contDiff_jet_eval {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ ∞ f) {n : ℕ} (v : Fin n → E) :
    ContDiff ℝ ∞ (fun z => iteratedFDeriv ℝ n f z v) :=
  (jetEvaluation (F := F) v).contDiff.comp (hf.iteratedFDeriv_right (m := ∞) (by simp))

/-- The mixed jets required by the torus coefficient estimate are bounded
by a single joint Fréchet derivative of the same total order. -/
theorem norm_torusTiltAngularJet_slow_le {F : Phase → ℂ} (hF : ContDiff ℝ ∞ F)
    (n r u : ℕ) (x θ : Plane) (v : Fin n → Plane) :
    ‖torusTiltAngularJet r u (fun α => iteratedFDeriv ℝ n (fun y => F (y, α)) x v) θ‖ ≤
      ‖iteratedFDeriv ℝ (n + r + u) F (x, θ)‖ * ∏ j, ‖v j‖ := by
  let S := fun z => iteratedFDeriv ℝ n F z (fun i => (v i, 0))
  have hS := contDiff_jet_eval hF (fun i => (v i, 0))
  have hS₀ (α : Plane) : iteratedFDeriv ℝ n (fun y => F (y, α)) x v = S (x, α) := by
    let L := ContinuousLinearMap.inl ℝ Plane Plane
    simpa only [S, L, ContinuousLinearMap.inl_apply, Prod.mk_add_mk, zero_add, add_zero] using
      iteratedFDeriv_affine_apply hF L (0, α) n x v
  let T := fun α => S (x, α)
  have hT : ContDiff ℝ ∞ T := hS.comp (contDiff_const.prodMk contDiff_id)
  have hTs (k : ℕ) : ‖iteratedFDeriv ℝ k T θ‖ ≤
      ‖iteratedFDeriv ℝ k S (x, θ)‖ := by
    let L := ContinuousLinearMap.inr ℝ Plane Plane
    simpa only [T, L, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, zero_add, add_zero] using
      norm_iteratedFDeriv_affine_le hS (ContinuousLinearMap.norm_inr_le_one ℝ Plane Plane) (x, 0) k θ
  let A := fun p => iteratedFDeriv ℝ r T p (fun _ => (1, 0))
  have hA := contDiff_jet_eval hT (fun _ : Fin r => ((1, 0) : Plane))
  have hAeq (s t : ℝ) :
      iteratedDeriv r (fun b => T (b, t)) s = A (s, t) := by
    let L := ContinuousLinearMap.inl ℝ ℝ ℝ
    rw [iteratedDeriv_eq_iteratedFDeriv]
    simpa only [A, L, ContinuousLinearMap.inl_apply, Prod.mk_add_mk, zero_add, add_zero] using
      iteratedFDeriv_affine_apply hT L (0, t) r s (fun _ => 1)
  unfold torusTiltAngularJet
  simp_rw [hS₀]
  change ‖iteratedDeriv u (fun t => iteratedDeriv r (fun s => T (s, t)) θ.1) θ.2‖ ≤ _
  simp_rw [hAeq]
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have ha : ‖iteratedFDeriv ℝ u (fun t => A (θ.1, t)) θ.2‖ ≤ ‖iteratedFDeriv ℝ u A θ‖ := by
    let L := ContinuousLinearMap.inr ℝ ℝ ℝ
    simpa only [L, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, zero_add, add_zero] using
      norm_iteratedFDeriv_affine_le hA (ContinuousLinearMap.norm_inr_le_one ℝ ℝ ℝ) (θ.1, 0) u θ.2
  refine ha.trans ?_
  have h := norm_iteratedFDeriv_jet_eval_le hT r u θ (fun _ => ((1, 0) : Plane))
  have hnorm (a : Plane) : ‖((a, 0) : Phase)‖ = ‖a‖ := by
    rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
  have he : ‖((1, 0) : Plane)‖ = 1 := by norm_num [Prod.norm_def]
  simp only [he, Finset.prod_const_one, mul_one] at h
  refine h.trans ((hTs (r + u)).trans ?_)
  rw [Nat.add_assoc n r u]
  simpa only [S, hnorm] using
    norm_iteratedFDeriv_jet_eval_le hF n (r + u) (x, θ) (fun i => (v i, 0))

/-- A uniform joint jet bound on the canceled quadratic tilt yields
joint bounds on the actual Fourier corrector. -/
theorem exists_uniform_inwardInitialCorrector_jets {ι : Type*}
    (ε c : ι → ℝ) (N Λ : ℕ) (R : ι → ℝ × Phase → ℝ) (Q : ι → Phase → ℝ)
    (hε : ∀ i, ε i ≠ 0) (hR : ∀ i, ContDiff ℝ ∞ (R i)) (hQ : ∀ i, ContDiff ℝ ∞ (Q i))
    (hU : ∀ i z, R i (1 + ε i ^ 2 * (Q i z + c i), z) ≠ 0) :
    let T (i : ι) := inwardQuadraticCanceledTilt (ε i) (c i) (10 * N) Λ
      (fun p => R i (p.1, (p.2.2, p.2.1))) (fun p => Q i (p.2, p.1))
    (∀ i y t, Function.Periodic (fun s => T i (y, s, t)) (2 * Real.pi)) →
    (∀ i y s, Function.Periodic (fun t => T i (y, s, t)) (2 * Real.pi)) →
    (∀ n, ∃ C ≥ 0, ∀ i z, ‖iteratedFDeriv ℝ n (T i) z‖ ≤ C) →
    (∀ i, ContDiff ℝ ∞ (inwardInitialCorrector (ε i) (c i) N Λ (R i) (Q i))) ∧
    ∀ n, ∃ C ≥ 0, ∀ i z,
      ‖iteratedFDeriv ℝ n (inwardInitialCorrector (ε i) (c i) N Λ (R i) (Q i)) z‖ ≤ C := by
  intro T hp₁ hp₂ hT
  refine exists_uniform_inwardInitialCorrector_jets_of_canceled_tilt ε c N Λ R Q
    hε hR hQ hU hp₁ hp₂ ?_
  intro n r u
  obtain ⟨C, hC, hbound⟩ := hT (n + r + u)
  refine ⟨‖Complex.ofRealCLM‖ * C, mul_nonneg (norm_nonneg _) hC, fun i x θ _ v => ?_⟩
  have hTs : ContDiff ℝ ∞ (T i) := by
    have hQ' : ContDiff ℝ ∞ (fun p : Phase => Q i (p.2, p.1)) :=
      (hQ i).comp (contDiff_snd.prodMk contDiff_fst)
    have he := inwardQuadraticNormalizedTilt_eq_canceled (P := 10 * N) (Λ := Λ)
      (R := fun p => R i (p.1, (p.2.2, p.2.1))) (c := c i)
      (hε i) (hQ'.differentiable (by simp)) (fun p => hU i (p.2, p.1))
    change ContDiff ℝ ∞ (inwardQuadraticCanceledTilt _ _ _ _ _ _)
    rw [← he]
    exact contDiff_inwardQuadraticNormalizedTilt _ _ _ _
      ((hR i).comp (contDiff_fst.prodMk (contDiff_snd.snd.prodMk contDiff_snd.fst)))
      hQ' (fun p => hU i (p.2, p.1))
  have h := norm_torusTiltAngularJet_slow_le (Complex.ofRealCLM.contDiff.comp hTs) n r u x θ v
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg (fun j _ => norm_nonneg _)))
  exact (Complex.ofRealCLM.norm_iteratedFDeriv_comp_left hTs.contDiffAt (by simp)).trans
    (mul_le_mul_of_nonneg_left (hbound i (x, θ)) (norm_nonneg _))

/-- On a family of packet charts, bounds on the quadratic velocity
coefficient and reciprocal velocity suffice for bounded corrector jets.
The Fourier input loses no powers of epsilon. -/
theorem exists_uniform_inwardInitialCorrector_jets_of_velocity {ι : Type*}
    (ε c : ι → ℝ) (N Λ : ℕ) (R : ι → ℝ × Phase → ℝ) (Q : ι → Phase → ℝ)
    (hε : ∀ i, ε i ≠ 0) (hε₁ : ∀ i, |ε i| ≤ 1)
    (hR : ∀ i, ContDiff ℝ ∞ (R i)) (hQ : ∀ i, ContDiff ℝ ∞ (Q i))
    (hU : ∀ i z, R i (1 + ε i ^ 2 * (Q i z + c i), z) ≠ 0) :
    let Q' (i : ι) := fun z : Phase => Q i (z.2, z.1)
    let R' (i : ι) := fun p : ℝ × Phase => R i (p.1, (p.2.2, p.2.1))
    let T (i : ι) := inwardQuadraticCanceledTilt (ε i) (c i) (10 * N) Λ (R' i) (Q' i)
    let U (i : ι) := fun z => R' i (1 + ε i ^ 2 * (Q' i z + c i), z)
    let W (i : ι) := fun z => (U i z - (1 + ε i *
      inwardTraceDirectional (0, (1 / ((10 * N : ℕ) : ℝ), Real.sqrt 2 / ((10 * N : ℕ) : ℝ))) (Q' i) z)) /
        ε i ^ 2
    (∀ i y t, Function.Periodic (fun s => T i (y, s, t)) (2 * Real.pi)) →
    (∀ i y s, Function.Periodic (fun t => T i (y, s, t)) (2 * Real.pi)) →
    (∃ C ≥ 0, ∀ i, |c i| ≤ C) →
    (∀ n, ∃ M ≥ 0, ∀ i z, ∀ j ≤ n + 1, ‖iteratedFDeriv ℝ j (Q' i) z‖ ≤ M) →
    (∀ n, ∃ M ≥ 0, ∀ i z, ∀ j ≤ n, ‖iteratedFDeriv ℝ j (W i) z‖ ≤ M) →
    (∀ n, ∃ M ≥ 0, ∀ i z, ∀ j ≤ n, ‖iteratedFDeriv ℝ j (fun p => (U i p)⁻¹) z‖ ≤ M) →
    (∀ i, ContDiff ℝ ∞ (inwardInitialCorrector (ε i) (c i) N Λ (R i) (Q i))) ∧
    ∀ n, ∃ C ≥ 0, ∀ i z,
      ‖iteratedFDeriv ℝ n (inwardInitialCorrector (ε i) (c i) N Λ (R i) (Q i)) z‖ ≤ C := by
  intro Q' R' T U W hp₁ hp₂ hc hQj hWj hIj
  refine exists_uniform_inwardInitialCorrector_jets ε c N Λ R Q hε hR hQ hU hp₁ hp₂ ?_
  intro n
  obtain ⟨C, hC, hc⟩ := hc
  obtain ⟨CQ, hCQ, hbQ⟩ := hQj n
  obtain ⟨CW, hCW, hbW⟩ := hWj n
  obtain ⟨CI, hCI, hbI⟩ := hIj n
  let P := 10 * N
  let d : Phase := (0, (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ)))
  let L : ℝ := 1 + |(Λ : ℝ) / P|
  let B : ℝ := 2 ^ n
  let D := ‖d‖ * CQ
  have hD : 0 ≤ D := mul_nonneg (norm_nonneg _) hCQ
  have hL : 0 ≤ L := by unfold L; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  refine ⟨CQ + C + B * ((CW + B * (D * (D + CW))) * CI) +
      (1 / 4 : ℝ) * (B * ((L * CQ) * (L * CQ)) + B * ((L * CQ) * (L * CQ))), by positivity, ?_⟩
  intro i z
  have hQ' : ContDiff ℝ ∞ (Q' i) := (hQ i).comp (contDiff_snd.prodMk contDiff_fst)
  have hR' : ContDiff ℝ ∞ (R' i) :=
    (hR i).comp (contDiff_fst.prodMk (contDiff_snd.snd.prodMk contDiff_snd.fst))
  have hqj : jets (n + 1) z (Q' i) CQ := ⟨hQ', hbQ i z⟩
  have hA : jets n z (fun p => Q' i p + c i) (CQ + C) :=
    ((hqj.truncate (Nat.le_succ n)).add (jets.constant (c i))).mono
      (add_le_add le_rfl (hc i))
  let v₁ : Phase := ((ε i, 0), ((Λ : ℝ) / P, 0))
  let v₂ : Phase := ((0, ε i), (0, (Λ : ℝ) / P))
  have h₁ : ‖v₁‖ ≤ L := by
    change max (max ‖ε i‖ ‖(0 : ℝ)‖) (max ‖((Λ : ℝ) / P)‖ ‖(0 : ℝ)‖) ≤ L
    rw [norm_zero, max_eq_left (norm_nonneg _), max_eq_left (norm_nonneg _), max_le_iff]
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact ⟨(hε₁ i).trans (le_add_of_nonneg_right (abs_nonneg _)),
      le_add_of_nonneg_left zero_le_one⟩
  have h₂ : ‖v₂‖ ≤ L := by
    change max (max ‖(0 : ℝ)‖ ‖ε i‖) (max ‖(0 : ℝ)‖ ‖((Λ : ℝ) / P)‖) ≤ L
    rw [norm_zero, max_eq_right (norm_nonneg _), max_eq_right (norm_nonneg _), max_le_iff]
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    exact ⟨(hε₁ i).trans (le_add_of_nonneg_right (abs_nonneg _)),
      le_add_of_nonneg_left zero_le_one⟩
  have h₁j := (hqj.directional v₁).mono (mul_le_mul_of_nonneg_right h₁ hCQ)
  have h₂j := (hqj.directional v₂).mono (mul_le_mul_of_nonneg_right h₂ hCQ)
  have h := norm_iteratedFDeriv_inwardQuadraticNormalizedTilt_le (ε := ε i) (c := c i)
    (P := P) (Λ := Λ) (hε i) hR' hQ' n z (fun p => hU i (p.2, p.1))
    (hqj.directional d).2 (hbW i z) (hbI i z) hA.2 h₁j.2 h₂j.2
  rw [inwardQuadraticNormalizedTilt_eq_canceled (hε i) (hQ'.differentiable (by simp))
    (fun p => hU i (p.2, p.1)), abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)] at h
  exact h.trans (by gcongr; exact mul_le_of_le_one_left hCW (hε₁ i))

/-- The independent-phase residual is the physical planar residual after
the affine packet chart is substituted, at any radius interior to the
history slab. -/
theorem inwardInitialFlatModelResidual_eq_planar
    {a ε ℓ : ℝ} {N Λ : ℕ}
    {G R : ℝ × Phase → ℝ} (hG : ContDiff ℝ ∞ G) (hR : ContDiff ℝ ∞ R)
    (hGR : ∀ z, R z = 2 * fderiv ℝ G z (1, 0))
    (b : ℝ × Phase) (L : InwardPlanarPoint →L[ℝ] ℝ × Phase)
    (hLr : L (0, 1, 0) = (1, 0))
    (hLt : L (1, 0, 0) = ε⁻¹ • ((0, (angularTime N, 0)) : ℝ × Phase))
    (hL₁ : L (0, 0, 1, 0) = ε⁻¹ • ((0, (angularX N Λ, ε • (1, 0))) : ℝ × Phase))
    (hL₂ : L (0, 0, 0, 1) = ε⁻¹ • ((0, (angularY N Λ, ε • (0, 1))) : ℝ × Phase))
    (q : InwardPlanarPoint) (hq : a < q.2.1) (hr : (b + L q).1 = q.2.1) :
    inwardInitialFlatModelResidual ε ℓ N Λ G R (b + L q) =
      inwardPlanarModelResidual a (ε ^ 2 * ℓ) (fun p => G (b + L p)) q := by
  let Ω : Set InwardPlanarPoint := {p | a < p.2.1}
  have hopen : IsOpen Ω := isOpen_lt continuous_const (continuous_fst.comp continuous_snd)
  have hmem (p : InwardPlanarPoint) (hp : p ∈ Ω) : inwardPlanarDomain a ∈ 𝓝 p :=
    Filter.mem_of_superset (hopen.mem_nhds hp) (fun p hp =>
      ⟨Set.mem_univ _, (show a < p.2.1 from hp).le, Set.mem_univ _⟩)
  have hd {f : ℝ × Phase → ℝ} (hf : ContDiff ℝ ∞ f)
      (v p : InwardPlanarPoint) (hp : p ∈ Ω) :
      inwardPlanarDeriv a v (fun z => f (b + L z)) p = fderiv ℝ f (b + L p) (L v) := by
    unfold inwardPlanarDeriv
    rw [fderivWithin_of_mem_nhds (hmem p hp)]
    have h := ((hf.differentiable (by simp) (b + L p)).hasFDerivAt.comp p
      (L.hasFDerivAt.const_add b)).fderiv
    exact congrArg (fun D : InwardPlanarPoint →L[ℝ] ℝ => D v) h
  let U := fun p => 2 * inwardPlanarDeriv a (0, 1, 0) (fun z => G (b + L z)) p
  have hU : U =ᶠ[𝓝 q] fun p => R (b + L p) :=
    Filter.mem_of_superset (hopen.mem_nhds hq) (fun p hp => by
      change 2 * inwardPlanarDeriv a (0, 1, 0) (fun z => G (b + L z)) p = R (b + L p)
      rw [hd hG _ _ hp, hLr, hGR])
  have hUd (v : InwardPlanarPoint) :
      inwardPlanarDeriv a v U q = fderiv ℝ R (b + L q) (L v) := by
    rw [inwardPlanarDeriv, fderivWithin_of_mem_nhds (hmem q hq), hU.fderiv_eq]
    rw [← fderivWithin_of_mem_nhds (hmem q hq)]
    exact hd hR v q hq
  have hG₂ (v : InwardPlanarPoint) :
      inwardPlanarDeriv a v (inwardPlanarDeriv a v (fun p => G (b + L p))) q =
        graphSecond G (b + L q) (L v) := by
    have he : inwardPlanarDeriv a v (fun p => G (b + L p)) =ᶠ[𝓝 q]
        fun p => fderiv ℝ G (b + L p) (L v) :=
      Filter.mem_of_superset (hopen.mem_nhds hq) (fun p hp => hd hG v p hp)
    rw [inwardPlanarDeriv, fderivWithin_of_mem_nhds (hmem q hq), he.fderiv_eq]
    rw [← fderivWithin_of_mem_nhds (hmem q hq)]
    exact hd (contDiff_inwardTraceDirectional hG _) v q hq
  have hscale (v : ℝ × Phase) :
      graphSecond G (b + L q) (ε⁻¹ • v) = (ε⁻¹) ^ 2 * graphSecond G (b + L q) v := by
    unfold graphSecond
    simp only [map_smul, smul_eq_mul]
    have hv : DifferentiableAt ℝ (fun y => fderiv ℝ G y v) (b + L q) :=
      (contDiff_inwardTraceDirectional hG v).differentiable (by simp) _
    rw [fderiv_const_mul hv]
    change ε⁻¹ * (ε⁻¹ * fderiv ℝ (fun y => fderiv ℝ G y v) (b + L q) v) = _
    ring
  unfold inwardPlanarModelResidual
  change _ = inwardPlanarDeriv a (1, 0, 0) U q +
    (q.2.1 - 1 / U q) * inwardPlanarDeriv a (0, 1, 0) U q + (_ + _) / 2 + 2 * (ε ^ 2 * ℓ)
  rw [hUd, hUd, hU.eq_of_nhds, hG₂, hG₂, hLr, hLt, hL₁, hL₂, hscale, hscale, ← hr]
  unfold inwardInitialFlatModelResidual flatGraphResidual
  simp only [map_smul, smul_eq_mul]
  ring

/-- A radius-one velocity expansion with an order-two remainder passes
to the cubic graph by integrating the radial derivative. Every slow jet
retains the same power of epsilon. -/
theorem norm_iteratedFDeriv_inward_initial_velocity_coefficient_of_trace_le
    {R : ℝ × Phase → ℝ} {Q : Phase → ℝ} {ε c : ℝ} {N Λ : ℕ}
    (hε : 0 < ε) (hR : ContDiff ℝ ∞ R) (hQ : ContDiff ℝ ∞ Q)
    (hH : ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q))
    (n : ℕ) (x θ : Plane) {K M : ℝ} :
    let q := fun z => fderiv ℝ Q z (angularTime N, 0)
    let A := fun z => Q z + c + ε * inwardInitialCorrector ε c N Λ R Q z
    (‖iteratedFDeriv ℝ n (fun y => R (1, (θ, y)) - 1 - ε * q (θ, y)) x‖ ≤ K * ε ^ 2) →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ n (fun y => A (θ, y) *
      fderiv ℝ R (1 + t * (ε ^ 2 * A (θ, y)), (θ, y)) (1, 0)) x‖ ≤ M) →
    ‖iteratedFDeriv ℝ n (fun y =>
      (R (inwardInitialHeight ε c N Λ R Q (θ, y), (θ, y)) - 1 - ε * q (θ, y)) / ε ^ 2) x‖ ≤
      K + M := by
  intro q A ht hs
  have hq : ContDiff ℝ ∞ q := contDiff_inwardTraceDirectional hQ _
  have hf : ContDiff ℝ ∞ (fun y => R (1, (θ, y)) - 1 - ε * q (θ, y)) :=
    ((hR.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))).sub
      contDiff_const).sub (contDiff_const.mul (slice_smooth hq θ))
  have ht' : ‖iteratedFDeriv ℝ n (fun y => (R (1, (θ, y)) - 1 - ε * q (θ, y)) / ε ^ 2) x‖ ≤ K := by
    simp only [div_eq_mul_inv, mul_comm _ (ε ^ 2)⁻¹]
    change ‖iteratedFDeriv ℝ n (fun y => (ε ^ 2)⁻¹ • (R (1, (θ, y)) - 1 - ε * q (θ, y))) x‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' (hf.contDiffAt.of_le (by simp)), norm_smul,
      Real.norm_eq_abs, abs_inv, abs_of_pos (pow_pos hε 2)]
    refine (mul_le_mul_of_nonneg_left ht (by positivity)).trans_eq ?_
    field_simp [hε.ne']
  refine norm_iteratedFDeriv_inward_initial_velocity_coefficient_le hε.ne' hR hQ hH n x θ ht' ?_
  have hd (r : ℝ) (y : Plane) : deriv (fun s => R (s, (θ, y))) r =
      fderiv ℝ R (r, (θ, y)) (1, 0) := by
    have hl : HasDerivAt (fun s : ℝ => (s, (θ, y))) ((1 : ℝ), (0 : Phase)) r :=
      (hasDerivAt_id r).prodMk (hasDerivAt_const r (θ, y))
    exact ((hR.differentiable (by simp) (r, (θ, y))).hasFDerivAt.comp_hasDerivAt r hl).deriv
  simpa only [hd] using hs

namespace InwardSequenceStage

open Set SlowProfile

variable {ι : Type*} {a J D d D₁ : ι → ℝ} {aStar : ℝ} {N Λ M : ℕ}
variable {hN : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ} {ℓ : ℝ}
variable (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))
variable {p : ∀ u k, InitialProfile (a u) (incidentLabels hN hΛ) ((P u).envelope k)}
variable {S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count)}

/-- On a short untapered radial segment the finite history velocity has its
leading axial term, with the order-two error at radius one and one inverse
power of epsilon for each additional radial differentiation. -/
theorem History.exists_uniform_fastTrace_velocity_error_of_varying_starts
    (hist : ∀ u, History (fun _ : Unit ↦ P u) (fun _ ↦ D₁ u) hN hΛ
      (fun _ ↦ p u) c ℓ M (S u))
    (ha : ∀ u, a u ∈ Icc (1 / 2 : ℝ) 1)
    (hD : ∀ u, 1 ≤ D u) (hJ : ∀ u, 12 * D u ≤ J u) (hD₁ : ∀ u, 1 ≤ D₁ u)
    (B : ℕ → ℝ)
    (hB : ∀ u k n y, ‖iteratedFDeriv ℝ n ((P u).envelope k) y‖ ≤ B n)
    (K : ∀ u, Fin (P u).count → Set (ℝ × ℝ))
    (hfast₀ : ∀ n j b s : ℕ, ∃ C ≥ (0 : ℝ), ∀ u k m, m ≤ 2 →
      ∀ l ≤ n, ∀ w ≤ j, ∀ z : profileDomain (a u),
        profileSlowWeight (K u k) b s z * ((S u 0).fast () k m).jetSeminorm l w z ≤
          C * D₁ u ^ (8 * m))
    (hslow₀ : ∀ n b : ℕ, ∃ C ≥ (0 : ℝ), ∀ u l (w : List (Fin 3 × Fin 3)),
      l + w.length ≤ n → ∀ t ≥ a u, ∀ y : UnitSphere,
        |scaledSphereWord (J u) w (fun x ↦ iteratedDerivWithin l
          (fun s ↦ ((S u 0).slow () 0).value (s, x)) (Ici (a u)) t) y| ≤
          C * D₁ u ^ 2 / (1 + t / D₁ u ^ 2) ^ b)
    (H₀ : ∀ u, InwardSmoothBackground (a u))
    (hE : ∀ n, 0 ≤ B n)
    (hquarter : ∀ u k (j : AngularIndex N), ∀ t ∈ Ici (a u), ∀ y,
      |angularTemporal N j * incidentAmplitude N Λ ((P u).envelope k) y *
        burgIntegral (angularDamping N Λ j) t| ≤ 1 / 4)
    (hinit : ∀ u,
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
    (Q : ℕ → ℕ → ℝ) (hQ : ∀ n m, 0 ≤ Q n m)
    (hheat : ∀ u n m (w : List (Fin 3 × Fin 3)), w.length ≤ n →
      ∀ t ≥ a u, ∀ y : UnitSphere,
        |scaledSphereWord (J u) w (fun x ↦ iteratedDerivWithin (m + 1)
          (fun s ↦ (H₀ u).value (s, x)) (Ici (a u)) t) y| ≤ Q n m) :
    ∀ n j : ℕ, ∃ C ≥ (0 : ℝ), ∀ u r, r ≤ M → ∀ k (ε : ℝ),
      0 < ε → ε ≤ 1 → D₁ u = ε ^ (-1 / 128 : ℝ) →
      ∀ z : ℝ × InwardTraceParameters, a u ≤ z.1 → z.1 ≤ 2 →
      ∀ v : Fin n → InwardTraceParameters, (∀ i, ‖v i‖ ≤ 1) →
      let F := fastTrace P (incidentLabels hN hΛ).d (S u r) k
      let G := inwardTraceFastPotential r ε F
      let L := iteratedFDerivWithin ℝ (n + (j + 1)) (F 0)
          ((Ici (a u) ×ˢ (univ : Set ℝ)) ×ˢ univ) ((z.1, ε⁻¹ * (z.1 - 1)), z.2)
          (Fin.append (fun i ↦ ((0, 0), v i)) (fun _ : Fin (j + 1) ↦ ((0, 1), 0)))
      |iteratedFDerivWithin ℝ (n + j) (inwardGraphRadial (a u) G) (Ici (a u) ×ˢ univ) z
          (Fin.append (fun i ↦ (0, v i)) (fun _ : Fin j ↦ (1, 0))) -
        (2 * ε * L) / ε ^ j| ≤ C * ε ^ 2 / ε ^ j := by
  obtain ⟨hsm, _, _, hjet⟩ := History.exists_uniform_fastTrace_jets_of_varying_starts P
    hist ha hD hJ hD₁ B hB K hfast₀ hslow₀ H₀ hE hquarter hinit Q hQ hheat
  intro n j
  obtain ⟨C, hC, hbound⟩ := hjet (n + (j + 1))
  refine ⟨2 * (C * (n + (j + 1) : ℕ) + ((M + 1 : ℕ) : ℝ) * C), by positivity, ?_⟩
  intro u r hr k ε hε hε₁ hscale z hz hz₂ v hv F G L
  let s := (Ici (a u) ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set InwardTraceParameters)
  let w : InwardTracePoint := ((z.1, ε⁻¹ * (z.1 - 1)), z.2)
  have hw : w ∈ s := ⟨⟨hz, mem_univ _⟩, mem_univ _⟩
  have hbudget (m : ℕ) (hm : m ≤ r + 1) :
      ‖iteratedFDerivWithin ℝ (n + (j + 1)) (F m) s w‖ ≤
        C * (if m ≤ 1 then 1 else (ε ^ (-1 / 128 : ℝ)) ^ (8 * m)) := by
    obtain ⟨hgen, hfirst, _⟩ := hbound r hr u k w hw
    rw [← hscale]
    split_ifs with hm₁
    · rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
      · simpa only [Nat.mul_zero, pow_zero] using hgen 0 (by omega)
      · simpa only [mul_one] using hfirst hz₂
    · exact hgen m (by omega)
  have h := abs_inwardPhysicalJet_fast_velocity_sub_le hε hε₁ hC F (r + 1)
    (fun m hm => hsm r hr u k m (by omega)) hz j hv hbudget
  change _ ≤ _ at h
  have heq : G = fun w ↦ ∑ m ∈ Finset.range (r + 1 + 1),
      ε ^ (m + 2) * inwardPhysicalAxial ε (F m) w := rfl
  rw [heq]
  refine h.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_succ hr) hC)) (by norm_num))
    (sq_nonneg ε)) (pow_nonneg hε.le _))

end InwardSequenceStage

end NLW
