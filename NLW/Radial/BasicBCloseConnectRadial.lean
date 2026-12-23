module

public import NLW.Radial.BasicBClosePaired
public import NLW.Radial.BasicBCloseFieldJets

import all NLW.Radial.JoinedShellAverages
import all NLW.Radial.JoinedCoefficientProfiles
import all NLW.Radial.BasicBCloseFieldJets
import NLW.Radial.JoinedPrincipalRealization
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The radial divergence paired with the additional test

Section 5.4, (5.41), (5.36) and Lemma 5.6. The radial operator is `Rx = ∂ₓ (P_b U)` for a smooth
field `U`, with no condition on `U` at the ends of the shell. The additional test is `Z U = Π_τ S₀
Π_τ U`, where `S₀` is supported away from the ends, so the Green identity has no boundary term. With
`RZ = P_b ∂ₓ (Z U)` and `B` the averaged large perturbation, the quantity bounded by `O(ε) ‖U‖` is
exactly `Z (Rx + B U) - (RZ + B (Z U))`. This is not the ordinary commutator with `∂ₓ P_b`, which
also contains a term `(∂ₓ P_b) Z U`.

The bound assumes that `S₀` is symmetric, bounded, supported in the interior and
has Lipschitz commutators with radial translations; that `P_b` and `P₁`, with
their radial derivatives, are of size `ε` on the shell, `P₁` having the interior
buffer; and that `[S₀, P] ∂ₓ Π_τ` is at most `e ε` for `P = P_b` and `P = P₁`.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace NNReal Topology

namespace NLW

section Abstract

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private theorem norm_comp_le_mul {X Y : H →L[ℝ] H} {x y : ℝ} (hX : ‖X‖ ≤ x) (hY : ‖Y‖ ≤ y) :
    ‖X.comp Y‖ ≤ x * y :=
  (X.opNorm_comp_le Y).trans (mul_le_mul hX hY (norm_nonneg _) ((norm_nonneg _).trans hX))

private theorem norm_le_of_inner_eq {T T' : H →L[ℝ] H} (h : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T' y⟫_ℝ)
    {e : ℝ} (he : ‖T'‖ ≤ e) : ‖T‖ ≤ e := by
  have he₀ : 0 ≤ e := (norm_nonneg _).trans he
  refine T.opNorm_le_bound he₀ fun x => ?_
  have h₁ : ‖T x‖ * ‖T x‖ ≤ (e * ‖x‖) * ‖T x‖ := by
    rw [← real_inner_self_eq_norm_mul_norm, h]
    refine (real_inner_le_norm _ _).trans ?_
    have h₂ := mul_le_mul_of_nonneg_left (T'.le_of_opNorm_le he (T x)) (norm_nonneg x)
    linarith only [h₂]
  by_cases h₀ : ‖T x‖ = 0
  · rw [h₀]
    positivity
  · exact le_of_mul_le_mul_right h₁ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h₀))

/-- The commutator bound passes to the transposed product. -/
private theorem norm_deriv_comp_comm_le {T D P : H →L[ℝ] H}
    (hT : ∀ x y, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ) (hD : ∀ x y, ⟪D x, y⟫_ℝ = -⟪x, D y⟫_ℝ)
    (hP : ∀ x y, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ) {c : ℝ}
    (hc : ‖(T.comp P - P.comp T).comp D‖ ≤ c) : ‖D.comp (T.comp P - P.comp T)‖ ≤ c := by
  refine norm_le_of_inner_eq (fun x y => ?_) hc
  change ⟪D (T (P x) - P (T x)), y⟫_ℝ = ⟪x, T (P (D y)) - P (T (D y))⟫_ℝ
  rw [hD, inner_sub_left, inner_sub_right, hT, hP, hP, hT]
  ring

/-- Section 5.4, (5.36): bound on the radial Green-pairing difference `(A S) (D M) - M (D (S A))`.
-/
private theorem norm_radial_comm_le {A D S M : H →L[ℝ] H}
    (hSAD : S.comp (A.comp D) = S.comp (D.comp A)) {s b m e l : ℝ}
    (hA : ‖A‖ ≤ 1) (hS : ‖S‖ ≤ s) (hM : ‖M‖ ≤ b)
    (hDM : ‖D.comp M - M.comp D‖ ≤ m) (hSM : ‖(S.comp M - M.comp S).comp D‖ ≤ e)
    (hAM : ‖(A.comp M - M.comp A).comp D‖ ≤ m)
    (hSD : ‖S.comp D - D.comp S‖ ≤ l) (hAS : ‖(A.comp S - S.comp A).comp D‖ ≤ l) :
    ‖(A.comp S).comp (D.comp M) - M.comp (D.comp (S.comp A))‖ ≤ 2 * s * m + e + 4 * b * l := by
  have hid : (A.comp S).comp (D.comp M) - M.comp (D.comp (S.comp A)) =
      (A.comp S).comp (D.comp M - M.comp D) + A.comp ((S.comp M - M.comp S).comp D) +
        (A.comp M - M.comp A).comp (S.comp D - D.comp S) +
        ((A.comp M - M.comp A).comp D).comp S +
        M.comp ((A.comp S - S.comp A).comp D) + M.comp ((S.comp D - D.comp S).comp A) := by
    ext1 u
    have h : S (A (D u)) = S (D (A u)) := congrArg (fun T : H →L[ℝ] H => T u) hSAD
    change A (S (D (M u))) - M (D (S (A u))) =
      A (S (D (M u) - M (D u))) + A (S (M (D u)) - M (S (D u))) +
        (A (M (S (D u) - D (S u))) - M (A (S (D u) - D (S u)))) +
        (A (M (D (S u))) - M (A (D (S u)))) +
        M (A (S (D u)) - S (A (D u))) + M (S (D (A u)) - D (S (A u)))
    simp only [map_sub, h]
    abel
  have hAM₀ : ‖A.comp M - M.comp A‖ ≤ 1 * b + b * 1 :=
    (norm_sub_le _ _).trans (add_le_add (norm_comp_le_mul hA hM) (norm_comp_le_mul hM hA))
  have h₁ := norm_comp_le_mul (norm_comp_le_mul hA hS) hDM
  have h₂ := norm_comp_le_mul hA hSM
  have h₃ := norm_comp_le_mul hAM₀ hSD
  have h₄ := norm_comp_le_mul hAM hS
  have h₅ := norm_comp_le_mul hM hAS
  have h₆ := norm_comp_le_mul hM (norm_comp_le_mul hSD hA)
  rw [hid]
  refine ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)) h₄)) h₅)) h₆)).trans (le_of_eq ?_)
  ring

/-- Section 5.4, (5.36): the commutator of `Π S₀ Π` with the averaged divergence `∂ₓ Π P₁ Π + j Π
(∂ₓ P₁) Π`. -/
private theorem norm_divergence_comm_le {A D S P P' : H →L[ℝ] H} (j : ℕ)
    (hADP : A.comp (D.comp P) = D.comp (A.comp P)) {s p p' m e l d w : ℝ}
    (hA : ‖A‖ ≤ 1) (hS : ‖S‖ ≤ s) (hP : ‖P‖ ≤ p) (hP' : ‖P'‖ ≤ p')
    (hDAP : ‖D.comp (A.comp P - P.comp A)‖ ≤ m)
    (hDSP : ‖D.comp (S.comp P - P.comp S)‖ ≤ e)
    (hSD : ‖S.comp D - D.comp S‖ ≤ l) (hAS : ‖A.comp S - S.comp A‖ ≤ w) (hD : ‖D‖ ≤ d)
    (hwd : w * d ≤ l) :
    let Z := joinedPairingMultiplier A S
    let B := joinedSmoothedDivergence (j : ℝ) A D P P'
    ‖Z.comp B - B.comp Z‖ ≤ 2 * s * m + 2 * p * l + e + 2 * j * p' * s := by
  intro Z B
  have hp : 0 ≤ p := (norm_nonneg _).trans hP
  let N := joinedSmoothedDefect A P'
  have hid : Z.comp B - B.comp Z =
      ((A.comp S).comp (D.comp (A.comp P - P.comp A))).comp A +
        ((A.comp (S.comp D - D.comp S)).comp P).comp (A.comp A) +
        (A.comp (D.comp (S.comp P - P.comp S))).comp (A.comp A) +
        ((D.comp (A.comp P - P.comp A)).comp S).comp (A.comp A) -
        (((D.comp P).comp A).comp (A.comp S - S.comp A)).comp A +
        (j : ℝ) • (Z.comp N - N.comp Z) := by
    ext1 u
    have h₂ (z : H) : A (D (P z)) = D (A (P z)) := congrArg (fun T : H →L[ℝ] H => T z) hADP
    change A (S (A (D (P (A u)) + (j : ℝ) • N u))) -
        (D (P (A (A (S (A u))))) + (j : ℝ) • N (Z u)) =
      A (S (D (A (P (A u)) - P (A (A u))))) +
        A (S (D (P (A (A u)))) - D (S (P (A (A u))))) +
        A (D (S (P (A (A u))) - P (S (A (A u))))) +
        D (A (P (S (A (A u)))) - P (A (S (A (A u))))) -
        D (P (A (A (S (A u)) - S (A (A u))))) +
        (j : ℝ) • (A (S (A (N u))) - N (Z u))
    simp only [map_add, map_sub, map_smul, smul_sub, h₂]
    abel
  have hN : ‖N‖ ≤ p' := (norm_joinedSmoothedDefect_le hA).trans hP'
  have hZ : ‖Z‖ ≤ 1 * (s * 1) := norm_comp_le_mul hA (norm_comp_le_mul hS hA)
  have hAA : ‖A.comp A‖ ≤ 1 * 1 := norm_comp_le_mul hA hA
  have h₁ := norm_comp_le_mul (norm_comp_le_mul (norm_comp_le_mul hA hS) hDAP) hA
  have h₂ := norm_comp_le_mul (norm_comp_le_mul (norm_comp_le_mul hA hSD) hP) hAA
  have h₃ := norm_comp_le_mul (norm_comp_le_mul hA hDSP) hAA
  have h₄ := norm_comp_le_mul (norm_comp_le_mul hDAP hS) hAA
  have h₅ := norm_comp_le_mul (norm_comp_le_mul (norm_comp_le_mul (norm_comp_le_mul hD hP) hA)
    hAS) hA
  have h₆ : ‖(j : ℝ) • (Z.comp N - N.comp Z)‖ ≤ j * (1 * (s * 1) * p' + p' * (1 * (s * 1))) := by
    rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg j)]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (norm_comp_le_mul hZ hN) (norm_comp_le_mul hN hZ))) (Nat.cast_nonneg j)
  have h₇ : p * (w * d) ≤ p * l := mul_le_mul_of_nonneg_left hwd hp
  rw [hid]
  refine ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)) h₄)) h₅)) h₆)).trans ?_
  linarith only [h₇]

/-- Section 5.4: the Green identity of the radial operator against a test whose core `S₀` is
supported in the interior. -/
private theorem inner_radial_green {A D S M : H →L[ℝ] H}
    (hA : ∀ x y, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ) (hS : ∀ x y, ⟪S x, y⟫_ℝ = ⟪x, S y⟫_ℝ)
    (hD : ∀ x y, ⟪D x, y⟫_ℝ = -⟪x, D y⟫_ℝ) (hM : ∀ x y, ⟪M x, y⟫_ℝ = ⟪x, M y⟫_ℝ) {U X : H}
    (hX : S (A X) = S (D (M U))) :
    ⟪X, joinedPairingMultiplier A S U⟫_ℝ = -⟪U, M (D (S (A U)))⟫_ℝ := by
  change ⟪X, A (S (A U))⟫_ℝ = _
  rw [← hA, ← hS, hX, hS, hD, hM]

/-- The two commutators together, on the actual radial field. -/
private theorem norm_radial_combine_le {A D S M B : H →L[ℝ] H} {U X : H}
    (hX : S (A X) = S (D (M U))) {r₁ r₂ r : ℝ}
    (h₁ : ‖(A.comp S).comp (D.comp M) - M.comp (D.comp (S.comp A))‖ ≤ r₁)
    (h₂ : ‖(joinedPairingMultiplier A S).comp B - B.comp (joinedPairingMultiplier A S)‖ ≤ r₂)
    (hr : r₁ + r₂ ≤ r) :
    ‖joinedPairingMultiplier A S (X + B U) -
      (M (D (S (A U))) + B (joinedPairingMultiplier A S U))‖ ≤ r * ‖U‖ := by
  let Z := joinedPairingMultiplier A S
  have hsplit : Z (X + B U) - (M (D (S (A U))) + B (Z U)) =
      ((A.comp S).comp (D.comp M) - M.comp (D.comp (S.comp A))) U +
        (Z.comp B - B.comp Z) U := by
    have h : Z X = A (S (D (M U))) := congrArg A hX
    rw [map_add, h]
    change A (S (D (M U))) + Z (B U) - (M (D (S (A U))) + B (Z U)) =
      A (S (D (M U))) - M (D (S (A U))) + (Z (B U) - B (Z U))
    abel
  change ‖Z (X + B U) - (M (D (S (A U))) + B (Z U))‖ ≤ _
  rw [hsplit]
  refine (norm_add_le _ _).trans ((add_le_add (ContinuousLinearMap.le_of_opNorm_le _ h₁ U)
    (ContinuousLinearMap.le_of_opNorm_le _ h₂ U)).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right hr (norm_nonneg U)

end Abstract

section Kernel

variable {a b S τ : ℝ}

local notation "Y" => OuterTorus × UnitSphere
local notation "Vx" => Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure)
local notation "Hx" => JoinedPhysicalShellScalarL2 a b S

private local instance basicBCloseConnectRadial_compactSphere : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

/-- Section 5.4, (5.36): the numerical constant of the commutators with the radial average, from
moments of its kernel and of its derivative. -/
@[expose] noncomputable def joinedShellKernelConstant : ℝ :=
  (∫ v : ℝ, ‖joinedShellKernel v‖ * |v|) * (∫ v : ℝ, ‖deriv joinedShellKernel v‖) +
    ∫ v : ℝ, ‖deriv joinedShellKernel v‖ * |v|

theorem joinedShellKernelConstant_nonneg : 0 ≤ joinedShellKernelConstant :=
  add_nonneg (mul_nonneg (integral_nonneg fun _ => by positivity)
    (integral_nonneg fun _ => by positivity)) (integral_nonneg fun _ => by positivity)

private theorem mul_moment_le {L : ℝ} (hL : 0 ≤ L) :
    L * (∫ v : ℝ, ‖joinedShellKernel v‖ * |v|) * (∫ v : ℝ, ‖deriv joinedShellKernel v‖) ≤
      L * joinedShellKernelConstant := by
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_right (integral_nonneg fun _ => by positivity)) hL

private theorem mul_moment_deriv_le {L : ℝ} (hL : 0 ≤ L) :
    L * (∫ v : ℝ, ‖deriv joinedShellKernel v‖ * |v|) ≤ L * joinedShellKernelConstant :=
  mul_le_mul_of_nonneg_left (le_add_of_nonneg_left
    (mul_nonneg (integral_nonneg fun _ => by positivity)
      (integral_nonneg fun _ => by positivity))) hL

/-- The radial translation of a shell field, reading zero outside the shell. -/
@[expose] noncomputable def joinedShellTranslate (a b S v : ℝ) :
    JoinedPhysicalShellScalarL2 a b S →L[ℝ] JoinedPhysicalShellScalarL2 a b S :=
  shellRestrictedTranslate (V := Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure))
    (Ioc a b) measurableSet_Ioc v

/-- Section 5.4, (5.36): an operator whose commutator with the radial translation by `v` is at most
`L |v|`. This is the bound for `[∂ₓ, S₀]`. -/
@[expose] def IsShellTranslateLipschitz (L : ℝ≥0) (T : Hx →L[ℝ] Hx) : Prop :=
  ∀ (v : ℝ) (u : Hx),
    ‖joinedShellTranslate a b S v (T u) - T (joinedShellTranslate a b S v u)‖ ≤
      (L : ℝ) * |v| * ‖u‖

private theorem IsShellTranslateLipschitz.average_comm {L : ℝ≥0} {T : Hx →L[ℝ] Hx}
    (h : IsShellTranslateLipschitz L T) (τ : ℝ) :
    ‖(joinedShellAverage a b S τ).comp T - T.comp (joinedShellAverage a b S τ)‖ ≤
      ((L : ℝ) * |τ|) * ∫ v : ℝ, ‖joinedShellKernel v‖ * |v| :=
  norm_shellRestrictedKernel_comm_le_of_translate (Ioc a b) measurableSet_Ioc _ _
    (integrable_shellKernel_moment contDiff_joinedShellKernel.continuous
      hasCompactSupport_joinedShellKernel) τ T h

private theorem IsShellTranslateLipschitz.averageDeriv_comm {L : ℝ≥0} {T : Hx →L[ℝ] Hx}
    (h : IsShellTranslateLipschitz L T) (τ : ℝ) :
    ‖(joinedShellAverageDeriv a b S τ).comp T - T.comp (joinedShellAverageDeriv a b S τ)‖ ≤
      (L : ℝ) * ∫ v : ℝ, ‖deriv joinedShellKernel v‖ * |v| := by
  have h' := norm_shellRestrictedKernel_comm_le_of_translate (Ioc a b) measurableSet_Ioc
    (fun v => -τ⁻¹ * deriv joinedShellKernel v) (integrable_deriv_joinedShellKernel.const_mul _)
    (integrable_shellKernel_moment (continuous_const.mul
      (contDiff_joinedShellKernel.continuous_deriv (by norm_num)))
      hasCompactSupport_joinedShellKernel.deriv.mul_left) τ T h
  simp only [norm_mul, norm_neg, norm_inv, Real.norm_eq_abs τ,
    mul_assoc |τ|⁻¹, integral_const_mul] at h'
  refine h'.trans ?_
  have hi : |τ| * |τ|⁻¹ ≤ 1 := by by_cases ht : τ = 0 <;> simp [ht]
  rw [mul_assoc, ← mul_assoc |τ|]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (integral_nonneg fun _ => by positivity) hi) (by positivity)

/-- The compressed coefficient is fibrewise a multiplier with a global
Lipschitz constant given by the derivative on the shell only. -/
private theorem exists_lipschitz_coefficient (hab : a ≤ b) {q : ℝ → C(Y, ℝ)}
    (hq : ContDiff ℝ 1 q) (hqc : HasCompactSupport q) {L : ℝ≥0}
    (hL : ∀ x ∈ Icc a b, ‖deriv q x‖ ≤ L) :
    ∃ m : ℝ → Vx →L[ℝ] Vx, LipschitzWith L m ∧
      ∀ u : Hx, joinedCoefficientMul a b S q hq.continuous hqc u =ᵐ[shellIntervalMeasure a b]
        fun x => m x (u x) := by
  refine ⟨fun x => joinedCoefficientSliceMul S (q (projIcc a b hab x)), ?_, fun u => ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [dist_eq_norm, ← map_sub]
    have h₁ := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := q) (C := L)
      (fun z _ => (hq.differentiable one_ne_zero) z) hL (convex_Icc a b)
      (projIcc a b hab y).2 (projIcc a b hab x).2
    have h₂ : dist (projIcc a b hab x) (projIcc a b hab y) ≤ dist x y := by
      simpa only [NNReal.coe_one, one_mul] using (LipschitzWith.projIcc hab).dist_le_mul x y
    refine (norm_joinedCoefficientSliceMul_le S _ (norm_nonneg _)
      fun z => ContinuousMap.norm_coe_le_norm _ z).trans (h₁.trans ?_)
    refine mul_le_mul_of_nonneg_left ?_ L.coe_nonneg
    rw [← dist_eq_norm]
    exact h₂
  · filter_upwards [joinedNativeFibreMul_ae (s := Ioc a b) measurableSet_Ioc
      (p := joinedCoefficientSliceMul S ∘ q)
      ((joinedCoefficientSliceMul S).continuous.comp hq.continuous)
      (hqc.comp_left (joinedCoefficientSliceMul S).map_zero) u,
      ae_restrict_mem measurableSet_Ioc] with x hx hxs
    rw [projIcc_of_mem hab ⟨hxs.1.le, hxs.2⟩]
    exact hx

/-- The size of the compressed coefficient only depends on its values on the shell. -/
private theorem norm_coefficient_le {q : ℝ → C(Y, ℝ)} (hq : Continuous q)
    (hqc : HasCompactSupport q) {C : ℝ} (hC : 0 ≤ C) (h : ∀ x ∈ Icc a b, ‖q x‖ ≤ C) :
    ‖joinedCoefficientMul a b S q hq hqc‖ ≤ C :=
  norm_joinedNativeFibreMul_le (s := Ioc a b) measurableSet_Ioc
    ((joinedCoefficientSliceMul S).continuous.comp hq)
    (hqc.comp_left (joinedCoefficientSliceMul S).map_zero) hC fun x hx =>
      norm_joinedCoefficientSliceMul_le S _ hC fun z => (ContinuousMap.norm_coe_le_norm _ z).trans
        (h x ⟨hx.1.le, hx.2⟩)

/-- Next to an interior coefficient the average commutes with its derivative. -/
private theorem coefficient_average_deriv_comm (hτ : τ ≠ 0) {q : ℝ → C(Y, ℝ)}
    (hq : Continuous q) (hqc : HasCompactSupport q)
    (hbuf : ∀ x ∈ Ioc a b, q x ≠ 0 → ∀ t, |t| ≤ |τ| → x + t ∈ Ioc a b) (w : Hx) :
    joinedCoefficientMul a b S q hq hqc
        (joinedShellAverageDeriv a b S τ (joinedShellAverage a b S τ w)) =
      joinedCoefficientMul a b S q hq hqc
        (joinedShellAverage a b S τ (joinedShellAverageDeriv a b S τ w)) :=
  joinedCoefficientMul_averageDeriv_eq hτ hq hqc hbuf _ _
    (hasDerivAt_shellLineAverage τ hτ (shellZeroExtend (Ioc a b) measurableSet_Ioc w))

/-- Section 5.4: `Π ∂ₓ P₁ = ∂ₓ Π P₁` for the interior coefficient `P₁`. -/
private theorem average_deriv_coefficient_comm (hτ : τ ≠ 0) {q : ℝ → C(Y, ℝ)}
    (hq : Continuous q) (hqc : HasCompactSupport q)
    (hbuf : ∀ x ∈ Ioc a b, q x ≠ 0 → ∀ t, |t| ≤ |τ| → x + t ∈ Ioc a b) :
    (joinedShellAverage a b S τ).comp ((joinedShellAverageDeriv a b S τ).comp
        (joinedCoefficientMul a b S q hq hqc)) =
      (joinedShellAverageDeriv a b S τ).comp ((joinedShellAverage a b S τ).comp
        (joinedCoefficientMul a b S q hq hqc)) := by
  let avg := joinedShellAverage a b S τ
  let avgD := joinedShellAverageDeriv a b S τ
  let P := joinedCoefficientMul a b S q hq hqc
  have hAs := joinedShellAverage_symm a b S τ
  have hDs := joinedShellAverageDeriv_skew a b S τ
  have hPs : ∀ x y : Hx, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ := inner_joinedCoefficientMul_comm hq hqc
  ext1 x
  apply ext_inner_right ℝ
  intro y
  change ⟪avg (avgD (P x)), y⟫_ℝ = ⟪avgD (avg (P x)), y⟫_ℝ
  rw [hAs, hDs, hPs, hDs, hAs, hPs]
  exact congrArg (fun z => -⟪x, z⟫_ℝ) (coefficient_average_deriv_comm hτ hq hqc hbuf y)

/-- Section 5.4: `S₀ Π ∂ₓ = S₀ ∂ₓ Π` when `S₀` is supported in the interior. -/
private theorem core_average_deriv_comm (hτ : τ ≠ 0) {S₀ : Hx →L[ℝ] Hx} {q : ℝ → C(Y, ℝ)}
    (hq : Continuous q) (hqc : HasCompactSupport q)
    (hbuf : ∀ x ∈ Ioc a b, q x ≠ 0 → ∀ t, |t| ≤ |τ| → x + t ∈ Ioc a b)
    (hS : S₀.comp (joinedCoefficientMul a b S q hq hqc) = S₀) :
    S₀.comp ((joinedShellAverage a b S τ).comp (joinedShellAverageDeriv a b S τ)) =
      S₀.comp ((joinedShellAverageDeriv a b S τ).comp (joinedShellAverage a b S τ)) := by
  have hSΘ (z : Hx) : S₀ z = S₀ (joinedCoefficientMul a b S q hq hqc z) :=
    (congrArg (fun T : Hx →L[ℝ] Hx => T z) hS).symm
  ext1 z
  change S₀ (joinedShellAverage a b S τ (joinedShellAverageDeriv a b S τ z)) =
    S₀ (joinedShellAverageDeriv a b S τ (joinedShellAverage a b S τ z))
  rw [hSΘ (joinedShellAverage a b S τ _), hSΘ (joinedShellAverageDeriv a b S τ _)]
  exact congrArg S₀ (coefficient_average_deriv_comm hτ hq hqc hbuf z).symm

/-- The two commutators of `S₀` with the average, against the derivative. -/
private theorem IsShellTranslateLipschitz.bounds {L : ℝ≥0} {T : Hx →L[ℝ] Hx}
    (h : IsShellTranslateLipschitz L T) (hτ : τ ≠ 0) :
    ‖T.comp (joinedShellAverageDeriv a b S τ) - (joinedShellAverageDeriv a b S τ).comp T‖ ≤
        L * joinedShellKernelConstant ∧
      (L : ℝ) * |τ| * (∫ v : ℝ, ‖joinedShellKernel v‖ * |v|) *
        (|τ|⁻¹ * ∫ v : ℝ, ‖deriv joinedShellKernel v‖) ≤ L * joinedShellKernelConstant := by
  constructor
  · rw [norm_sub_rev]
    exact (h.averageDeriv_comm τ).trans (mul_moment_deriv_le L.coe_nonneg)
  · refine (le_of_eq ?_).trans (mul_moment_le L.coe_nonneg)
    have ht : |τ| * |τ|⁻¹ = 1 := mul_inv_cancel₀ (abs_ne_zero.mpr hτ)
    linear_combination (L : ℝ) * (∫ v : ℝ, ‖joinedShellKernel v‖ * |v|) *
      (∫ v : ℝ, ‖deriv joinedShellKernel v‖) * ht

end Kernel

section Actual

variable {a b S τ : ℝ}

local notation "Y" => OuterTorus × UnitSphere
local notation "Vx" => Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure)
local notation "Hx" => JoinedPhysicalShellScalarL2 a b S

/-- A radial coefficient as a transverse profile. -/
@[expose] noncomputable def radialCoefficientProfile (p : ℝ → ℝ) (x : ℝ) : C(Y, ℝ) :=
  ContinuousMap.const Y (p x)

theorem radialCoefficientProfile_apply (p : ℝ → ℝ) (x : ℝ) (z : Y) :
    radialCoefficientProfile p x z = p x := rfl

private theorem radialCoefficientProfile_eq (p : ℝ → ℝ) :
    radialCoefficientProfile p = fun x => p x • (1 : C(Y, ℝ)) := by
  funext x
  ext z
  change p x = p x * 1
  rw [mul_one]

theorem contDiff_radialCoefficientProfile {p : ℝ → ℝ} {n : WithTop ℕ∞} (hp : ContDiff ℝ n p) :
    ContDiff ℝ n (radialCoefficientProfile p) := by
  rw [radialCoefficientProfile_eq]
  exact hp.smul contDiff_const

theorem hasCompactSupport_radialCoefficientProfile {p : ℝ → ℝ} (hp : HasCompactSupport p) :
    HasCompactSupport (radialCoefficientProfile p) := by
  rw [radialCoefficientProfile_eq]
  exact hp.smul_right

private theorem norm_radialCoefficientProfile_le (p : ℝ → ℝ) (x : ℝ) :
    ‖radialCoefficientProfile p x‖ ≤ |p x| :=
  (ContinuousMap.norm_le _ (abs_nonneg _)).2 fun _ => le_rfl

private theorem norm_deriv_radialCoefficientProfile_le {p : ℝ → ℝ} (hp : ContDiff ℝ 1 p) (x : ℝ) :
    ‖deriv (radialCoefficientProfile p) x‖ ≤ |deriv p x| := by
  have h : deriv (radialCoefficientProfile p) x = radialCoefficientProfile (deriv p) x := by
    rw [radialCoefficientProfile_eq, radialCoefficientProfile_eq]
    exact ((hp.differentiable one_ne_zero x).hasDerivAt.smul_const (1 : C(Y, ℝ))).deriv
  rw [h]
  exact norm_radialCoefficientProfile_le _ x

/-- The shell field of a smooth compactly supported profile. -/
@[expose] noncomputable def joinedShellField (a b S : ℝ) (w : C(Y, ℝ)) (u : ℝ → C(Y, ℝ))
    (hu : Continuous u) (huc : HasCompactSupport u) : JoinedPhysicalShellScalarL2 a b S :=
  LpToLpRestrictCLM ℝ (Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure)) ℝ
    (volume : Measure ℝ) 2 (Ioc a b) (joinedSmoothField S w u hu huc)

/-- The product `P_b u` has compact support. -/
theorem hasCompactSupport_radial_smul (pb : ℝ → ℝ) {u : ℝ → C(Y, ℝ)}
    (huc : HasCompactSupport u) : HasCompactSupport fun x => pb x • u x := by
  refine huc.mono fun x hx h => hx ?_
  change pb x • u x = 0
  rw [show u x = 0 from h, smul_zero]

/-- The actual radial operator `Rx = ∂ₓ (P_b U)` on the field of the profile `u`. -/
@[expose] noncomputable def joinedRadialField (a b S : ℝ) (w : C(Y, ℝ)) {pb : ℝ → ℝ}
    (hpb : ContDiff ℝ 2 pb) {u : ℝ → C(Y, ℝ)} (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u) :
    JoinedPhysicalShellScalarL2 a b S :=
  joinedShellField a b S w (deriv fun x => pb x • u x)
    ((hpb.smul hu).continuous_deriv (by norm_num)) (hasCompactSupport_radial_smul pb huc).deriv

/-- Section 5.4: the radial field is represented by the weighted derivative of `P_b u`.
-/
theorem joinedRadialField_ae (w : C(Y, ℝ)) {pb : ℝ → ℝ} (hpb : ContDiff ℝ 2 pb)
    {u : ℝ → C(Y, ℝ)} (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u) :
    ∀ᵐ x ∂shellIntervalMeasure a b, joinedRadialField a b S w hpb hu huc x
      =ᵐ[joinedAngularArea S • outerTransverseMeasure]
        fun z => w z * deriv (fun s => pb s • u s) x z :=
  joinedSmoothField_restrict_ae w _ _

/-- The coefficient acts on a smooth field by multiplying its profile. -/
private theorem coefficient_shellField (w : C(Y, ℝ)) {p : ℝ → ℝ}
    {u : ℝ → C(Y, ℝ)} (hu : Continuous u) (huc : HasCompactSupport u)
    (hpu : Continuous fun x => p x • u x) (hpuc : HasCompactSupport fun x => p x • u x)
    (hr : Continuous (radialCoefficientProfile p))
    (hrc : HasCompactSupport (radialCoefficientProfile p)) :
    joinedCoefficientMul a b S (radialCoefficientProfile p) hr hrc
      (joinedShellField a b S w u hu huc) =
      joinedShellField a b S w (fun x => p x • u x) hpu hpuc := by
  apply Lp.ext
  filter_upwards [joinedCoefficientMul_ae hr hrc (joinedShellField a b S w u hu huc),
    joinedSmoothField_restrict_ae (S := S) (a := a) (b := b) w hu huc,
    joinedSmoothField_restrict_ae (S := S) (a := a) (b := b) w hpu hpuc] with x h₁ h₂ h₃
  apply Lp.ext
  filter_upwards [h₁, h₂, h₃] with z e₁ e₂ e₃
  refine e₁.trans ((congrArg (fun r : ℝ => p x * r) e₂).trans (Eq.trans ?_ e₃.symm))
  change p x * (w z * u x z) = w z * (p x * u x z)
  ring

/-- Section 5.4: below an interior core, averaging the actual `∂ₓ (P_b U)` is differentiating the
average of `P_b U`. The field has no end condition. -/
private theorem core_average_radialField (hτ : τ ≠ 0) {S₀ : Hx →L[ℝ] Hx} {q : ℝ → C(Y, ℝ)}
    (hq : Continuous q) (hqc : HasCompactSupport q)
    (hbuf : ∀ x ∈ Ioc a b, q x ≠ 0 → ∀ t, |t| ≤ |τ| → x + t ∈ Ioc a b)
    (hS : S₀.comp (joinedCoefficientMul a b S q hq hqc) = S₀)
    (w : C(Y, ℝ)) {pb : ℝ → ℝ} (hpb : ContDiff ℝ 2 pb)
    (hr : Continuous (radialCoefficientProfile pb))
    (hrc : HasCompactSupport (radialCoefficientProfile pb))
    {u : ℝ → C(Y, ℝ)} (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u) :
    S₀ (joinedShellAverage a b S τ (joinedRadialField a b S w hpb hu huc)) =
      S₀ (joinedShellAverageDeriv a b S τ
        (joinedCoefficientMul a b S (radialCoefficientProfile pb) hr hrc
          (joinedShellField a b S w u hu.continuous huc))) := by
  have hh : ContDiff ℝ 2 (fun x => pb x • u x) := hpb.smul hu
  have hhc : HasCompactSupport (fun x => pb x • u x) :=
    hasCompactSupport_radial_smul pb huc
  have hSΘ (z : Hx) : S₀ z = S₀ (joinedCoefficientMul a b S q hq hqc z) :=
    (congrArg (fun T : Hx →L[ℝ] Hx => T z) hS).symm
  rw [coefficient_shellField w hu.continuous huc hh.continuous hhc hr hrc,
    hSΘ (joinedShellAverage a b S τ _), hSΘ (joinedShellAverageDeriv a b S τ _)]
  exact congrArg S₀ (joinedCoefficientMul_averageDeriv_eq hτ hq hqc hbuf _ _
    (hasDerivAt_shellLineTranslate_joinedSmoothField (S := S) w hh hhc)).symm

/-- Section 5.4, (5.36): bound on the radial Green-pairing difference `Z (∂ₓ P_b) - (∂ₓ P_b) Z` for
the radial coefficient. -/
private theorem norm_core_radial_comm_le (hab : a ≤ b) (hτ : τ ≠ 0) {ε CA e : ℝ} (hε : 0 ≤ ε)
    {L₀ : ℝ≥0} {S₀ : Hx →L[ℝ] Hx} (hS₀n : ‖S₀‖ ≤ CA) (hS₀t : IsShellTranslateLipschitz L₀ S₀)
    (hSAD : S₀.comp ((joinedShellAverage a b S τ).comp (joinedShellAverageDeriv a b S τ)) =
      S₀.comp ((joinedShellAverageDeriv a b S τ).comp (joinedShellAverage a b S τ)))
    {q : ℝ → C(Y, ℝ)} (hq : ContDiff ℝ 1 q) (hqc : HasCompactSupport q)
    (hq₀ : ∀ x ∈ Icc a b, ‖q x‖ ≤ ε) (hq₁ : ∀ x ∈ Icc a b, ‖deriv q x‖ ≤ ε)
    (hSM : ‖(S₀.comp (joinedCoefficientMul a b S q hq.continuous hqc) -
      (joinedCoefficientMul a b S q hq.continuous hqc).comp S₀).comp
        (joinedShellAverageDeriv a b S τ)‖ ≤ e * ε) :
    ‖((joinedShellAverage a b S τ).comp S₀).comp ((joinedShellAverageDeriv a b S τ).comp
        (joinedCoefficientMul a b S q hq.continuous hqc)) -
      (joinedCoefficientMul a b S q hq.continuous hqc).comp
        ((joinedShellAverageDeriv a b S τ).comp (S₀.comp (joinedShellAverage a b S τ)))‖ ≤
      2 * CA * (ε * joinedShellKernelConstant) + e * ε +
        4 * ε * (L₀ * joinedShellKernelConstant) := by
  let M := joinedCoefficientMul a b S q hq.continuous hqc
  obtain ⟨m, hm, hMm⟩ := exists_lipschitz_coefficient (S := S) hab hq hqc (L := ⟨ε, hε⟩) hq₁
  obtain ⟨hSD, hwd⟩ := hS₀t.bounds hτ
  exact norm_radial_comm_le hSAD (norm_joinedShellAverage_le a b S τ) hS₀n
    (norm_coefficient_le hq.continuous hqc hε hq₀)
    ((norm_joinedShellAverageDeriv_comm_le τ M m hm hMm).trans (mul_moment_deriv_le hε)) hSM
    ((norm_joinedShellAverage_comm_comp_deriv_le τ hτ M m hm hMm).trans (mul_moment_le hε)) hSD
    ((norm_comp_le_mul (hS₀t.average_comm τ) (norm_joinedShellAverageDeriv_le a b S τ)).trans hwd)

/-- Section 5.4, (5.36): the commutator of `Π S₀ Π` with the averaged large perturbation. -/
private theorem norm_core_divergence_comm_le (hab : a ≤ b) (hτ : τ ≠ 0) {ε CA e D d : ℝ}
    (hε : 0 ≤ ε) (hD : 0 ≤ D) (hd : 0 ≤ d) (j : ℕ) {L₀ : ℝ≥0} {S₀ : Hx →L[ℝ] Hx}
    (hS₀ : ∀ x y, ⟪S₀ x, y⟫_ℝ = ⟪x, S₀ y⟫_ℝ) (hS₀n : ‖S₀‖ ≤ CA)
    (hS₀t : IsShellTranslateLipschitz L₀ S₀)
    {p : ℝ → C(Y, ℝ)} (hp : ContDiff ℝ 1 p) (hpc : HasCompactSupport p)
    (hpbuf : ∀ x ∈ Ioc a b, p x ≠ 0 → ∀ t, |t| ≤ |τ| → x + t ∈ Ioc a b)
    (hp₀ : ∀ x ∈ Icc a b, ‖p x‖ ≤ D * ε) (hp₁ : ∀ x ∈ Icc a b, ‖deriv p x‖ ≤ d * ε)
    (hSP : ‖(S₀.comp (joinedCoefficientMul a b S p hp.continuous hpc) -
      (joinedCoefficientMul a b S p hp.continuous hpc).comp S₀).comp
        (joinedShellAverageDeriv a b S τ)‖ ≤ e * ε) :
    let Z := joinedPairingMultiplier (joinedShellAverage a b S τ) S₀
    let B := joinedSmoothedDivergence (j : ℝ) (joinedShellAverage a b S τ)
      (joinedShellAverageDeriv a b S τ) (joinedCoefficientMul a b S p hp.continuous hpc)
      (joinedCoefficientMul a b S (deriv p) hp.continuous_deriv_one hpc.deriv)
    ‖Z.comp B - B.comp Z‖ ≤ 2 * CA * (d * ε * joinedShellKernelConstant) +
      2 * (D * ε) * (L₀ * joinedShellKernelConstant) + e * ε + 2 * j * (d * ε) * CA := by
  let P := joinedCoefficientMul a b S p hp.continuous hpc
  have hdε : 0 ≤ d * ε := mul_nonneg hd hε
  obtain ⟨m, hm, hPm⟩ := exists_lipschitz_coefficient (S := S) hab hp hpc
    (L := ⟨d * ε, hdε⟩) hp₁
  obtain ⟨hSD, hwd⟩ := hS₀t.bounds hτ
  have hDs := joinedShellAverageDeriv_skew a b S τ
  have hPs : ∀ x y : Hx, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ :=
    inner_joinedCoefficientMul_comm hp.continuous hpc
  exact norm_divergence_comm_le j (average_deriv_coefficient_comm hτ hp.continuous hpc hpbuf)
    (norm_joinedShellAverage_le a b S τ) hS₀n
    (norm_coefficient_le hp.continuous hpc (mul_nonneg hD hε) hp₀)
    (norm_coefficient_le hp.continuous_deriv_one hpc.deriv hdε hp₁)
    (norm_deriv_comp_comm_le (joinedShellAverage_symm a b S τ) hDs hPs
      ((norm_joinedShellAverage_comm_comp_deriv_le τ hτ P m hm hPm).trans (mul_moment_le hdε)))
    (norm_deriv_comp_comm_le hS₀ hDs hPs hSP) hSD (hS₀t.average_comm τ)
    (norm_joinedShellAverageDeriv_le a b S τ) hwd

/-- Section 5.4, (5.36): the constant `k` of the commutator of the additional test with the radial
divergence terms. It depends on the size `CA` of `S₀`, the bound `L₀` for `[∂ₓ, S₀]`, the bound `e`
for `[S₀, P] ∂ₓ / ε`, the bounds `D, d` for `P₁ / ε, ∂ₓ P₁ / ε`, and the order `m`. -/
@[expose] noncomputable def joinedRadialTestConstant (CA L₀ e D d : ℝ) (m : ℕ) : ℝ :=
  2 * CA * joinedShellKernelConstant + 4 * L₀ * joinedShellKernelConstant +
    2 * CA * d * joinedShellKernelConstant + 2 * D * L₀ * joinedShellKernelConstant +
      2 * e + 2 * m * d * CA

theorem joinedRadialTestConstant_nonneg {CA L₀ e D d : ℝ} (hCA : 0 ≤ CA) (hL₀ : 0 ≤ L₀)
    (he : 0 ≤ e) (hD : 0 ≤ D) (hd : 0 ≤ d) (m : ℕ) : 0 ≤ joinedRadialTestConstant CA L₀ e D d m := by
  have hk := joinedShellKernelConstant_nonneg
  unfold joinedRadialTestConstant
  positivity

private theorem radialTestConstant_split {CA L₀ e D d ε : ℝ} (hCA : 0 ≤ CA) (hd : 0 ≤ d)
    (hε : 0 ≤ ε) {j m : ℕ} (hj : j ≤ m) :
    2 * CA * (ε * joinedShellKernelConstant) + e * ε + 4 * ε * (L₀ * joinedShellKernelConstant) +
      (2 * CA * (d * ε * joinedShellKernelConstant) +
        2 * (D * ε) * (L₀ * joinedShellKernelConstant) + e * ε + 2 * j * (d * ε) * CA) ≤
      ε * joinedRadialTestConstant CA L₀ e D d m := by
  have hjm : (j : ℝ) ≤ m := Nat.cast_le.mpr hj
  have h₃ : (j : ℝ) * (2 * (d * ε) * CA) ≤ m * (2 * (d * ε) * CA) :=
    mul_le_mul_of_nonneg_right hjm (by positivity)
  unfold joinedRadialTestConstant
  linarith only [h₃]

/-- Section 5.4, (5.41), (5.36). Let `U` be the smooth field of a `C²` compactly supported profile
`u`, `Rx = ∂ₓ (P_b U)`, `Z = Π_τ S₀ Π_τ`, `RZ = P_b ∂ₓ (Z U)` and `B = ∂ₓ Π_τ P₁ Π_τ + j Π_τ (∂ₓ P₁)
Π_τ`. Assume:

* `a ≤ b`, `τ ≠ 0`, `0 ≤ ε`, `0 ≤ D`, `0 ≤ d`, `j ≤ m`;
* `S₀` is symmetric, `‖S₀‖ ≤ CA`, and its commutator with the radial translation
  by `v` is at most `L₀ |v|`;
* `S₀ χ = S₀` for a continuous compactly supported cutoff `χ` with the buffer
  property at distance `|τ|`;
* `P_b` is `C²`, its transverse profile has compact support, and `|P_b| ≤ ε`,
  `|∂ₓ P_b| ≤ ε` on `[a, b]`;
* `P₁` is `C¹` with compact support and the same buffer property, `‖P₁‖ ≤ D ε`
  and `‖∂ₓ P₁‖ ≤ d ε` on `[a, b]`;
* `‖[S₀, P_b] ∂ₓ Π_τ‖ ≤ e ε` and `‖[S₀, P₁] ∂ₓ Π_τ‖ ≤ e ε`.

Then `⟪Rx, Z U⟫ = -⟪U, RZ⟫`, and
`‖Z (Rx + B U) - (RZ + B (Z U))‖ ≤ ε k ‖U‖` with
`k = joinedRadialTestConstant CA L₀ e D d m`. -/
theorem joinedRadial_green_and_commutator (hab : a ≤ b) (hτ : τ ≠ 0) {ε CA e D d : ℝ}
    (hε : 0 ≤ ε) (hD : 0 ≤ D) (hd : 0 ≤ d) {j m : ℕ} (hj : j ≤ m) {L₀ : ℝ≥0}
    {S₀ : Hx →L[ℝ] Hx} (hS₀ : ∀ x y, ⟪S₀ x, y⟫_ℝ = ⟪x, S₀ y⟫_ℝ) (hS₀n : ‖S₀‖ ≤ CA)
    (hS₀t : IsShellTranslateLipschitz L₀ S₀)
    {χ : ℝ → C(Y, ℝ)} (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (hχb : ∀ x ∈ Ioc a b, χ x ≠ 0 → ∀ t, |t| ≤ |τ| → x + t ∈ Ioc a b)
    (hS₀χ : S₀.comp (joinedCoefficientMul a b S χ hχ hχc) = S₀)
    {pb : ℝ → ℝ} (hpb : ContDiff ℝ 2 pb)
    (hr : ContDiff ℝ 1 (radialCoefficientProfile pb))
    (hrc : HasCompactSupport (radialCoefficientProfile pb))
    (hpb₀ : ∀ x ∈ Icc a b, |pb x| ≤ ε) (hpb₁ : ∀ x ∈ Icc a b, |deriv pb x| ≤ ε)
    {p : ℝ → C(Y, ℝ)} (hp : ContDiff ℝ 1 p) (hpc : HasCompactSupport p)
    (hpbuf : ∀ x ∈ Ioc a b, p x ≠ 0 → ∀ t, |t| ≤ |τ| → x + t ∈ Ioc a b)
    (hp₀ : ∀ x ∈ Icc a b, ‖p x‖ ≤ D * ε) (hp₁ : ∀ x ∈ Icc a b, ‖deriv p x‖ ≤ d * ε)
    (hSM : ‖(S₀.comp (joinedCoefficientMul a b S _ hr.continuous hrc) -
      (joinedCoefficientMul a b S _ hr.continuous hrc).comp S₀).comp
        (joinedShellAverageDeriv a b S τ)‖ ≤ e * ε)
    (hSP : ‖(S₀.comp (joinedCoefficientMul a b S p hp.continuous hpc) -
      (joinedCoefficientMul a b S p hp.continuous hpc).comp S₀).comp
        (joinedShellAverageDeriv a b S τ)‖ ≤ e * ε)
    (w : C(Y, ℝ)) {u : ℝ → C(Y, ℝ)} (hu : ContDiff ℝ 2 u) (huc : HasCompactSupport u)
    {U Rx RZ : Hx} (hU : U = joinedShellField a b S w u hu.continuous huc)
    (hRx : Rx = joinedRadialField a b S w hpb hu huc)
    (hRZ : RZ = joinedCoefficientMul a b S _ hr.continuous hrc
      (joinedShellAverageDeriv a b S τ (S₀ (joinedShellAverage a b S τ U)))) :
    let Z := joinedPairingMultiplier (joinedShellAverage a b S τ) S₀
    let Dv := joinedSmoothedDivergence (j : ℝ) (joinedShellAverage a b S τ)
      (joinedShellAverageDeriv a b S τ) (joinedCoefficientMul a b S p hp.continuous hpc)
      (joinedCoefficientMul a b S (deriv p) hp.continuous_deriv_one hpc.deriv)
    ⟪Rx, Z U⟫_ℝ = -⟪U, RZ⟫_ℝ ∧
      ‖Z (Rx + Dv U) - (RZ + Dv (Z U))‖ ≤
        ε * joinedRadialTestConstant CA L₀ e D d m * ‖U‖ := by
  have hX : S₀ (joinedShellAverage a b S τ Rx) = S₀ (joinedShellAverageDeriv a b S τ
      (joinedCoefficientMul a b S _ hr.continuous hrc U)) := by
    rw [hRx, hU]
    exact core_average_radialField hτ hχ hχc hχb hS₀χ w hpb hr.continuous hrc hu huc
  have h₁ := norm_core_radial_comm_le hab hτ hε hS₀n hS₀t
    (core_average_deriv_comm hτ hχ hχc hχb hS₀χ) hr hrc
    (fun x hx => (norm_radialCoefficientProfile_le pb x).trans (hpb₀ x hx))
    (fun x hx => (norm_deriv_radialCoefficientProfile_le (hpb.of_le (by norm_num)) x).trans
      (hpb₁ x hx)) hSM
  have h₂ := norm_core_divergence_comm_le hab hτ hε hD hd j hS₀ hS₀n hS₀t hp hpc hpbuf hp₀ hp₁ hSP
  rw [hRZ]
  exact ⟨inner_radial_green (joinedShellAverage_symm a b S τ) hS₀
    (joinedShellAverageDeriv_skew a b S τ)
    (inner_joinedCoefficientMul_comm hr.continuous hrc) hX,
    norm_radial_combine_le hX h₁ h₂
      (radialTestConstant_split ((norm_nonneg _).trans hS₀n) hd hε hj)⟩

end Actual

end NLW
