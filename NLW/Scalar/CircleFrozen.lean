module

public import NLW.Scalar.CircleIntervalLift
public import NLW.Scalar.FrozenCurrentMeasure
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.Algebra.Module.Star
import Mathlib.Tactic.NormNum

/-! # Frozen covariance on a circle-valued angle space

Smooth periodic angle profiles descend to the compact base with their angle derivative.
The weak equation uses these profiles multiplied by weights on the slow space.
The interval pullback supports the existing virial and current estimates,
and the lifted functional agrees with the original pairing on base tests.
-/

public section

namespace NLW

open Function MeasureTheory Set
open scoped ComplexOrder ContDiff ENNReal Matrix Matrix.Norms.Elementwise

variable {X S : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [TopologicalSpace S]

namespace CircleIntervalLift

variable (angle : C(X, AddCircle (2 * Real.pi)))

/-- The angle representative on the pullback, valued in the closed period. -/
@[expose] def intervalAngle : C(CircleIntervalLift angle, Icc (0 : ℝ) (2 * Real.pi)) :=
  ⟨fun z => ⟨repr angle z, repr_mem angle z⟩,
    (repr angle).continuous.subtype_mk (repr_mem angle)⟩

omit [CompactSpace X] [T2Space X] in
/-- The closed-period coordinate has real value equal to the pullback representative. -/
@[simp] theorem covarianceAngle_intervalAngle (z : CircleIntervalLift angle) :
    covarianceAngle (intervalAngle angle) z = repr angle z :=
  covarianceAngle_apply _ _

/-- Descend a periodic continuous test through the interval pullback projection. -/
noncomputable def descendPeriodic {B : Type*} [TopologicalSpace B]
    (Q : C(X × ℝ, B)) (hQ : ∀ x, Periodic (fun t => Q (x, t)) (2 * Real.pi)) : C(X, B) :=
  (existsUnique_descend_periodic angle Q hQ).exists.choose

/-- A descended test evaluates on the pullback at the chosen angle representative. -/
@[simp] theorem descendPeriodic_proj {B : Type*} [TopologicalSpace B]
    (Q : C(X × ℝ, B)) (hQ : ∀ x, Periodic (fun t => Q (x, t)) (2 * Real.pi))
    (z : CircleIntervalLift angle) :
    descendPeriodic angle Q hQ (proj angle z) = Q (proj angle z, repr angle z) := by
  have h := (existsUnique_descend_periodic angle Q hQ).exists.choose_spec
  exact DFunLike.congr_fun h z

private noncomputable def hermitianPartCLM {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {ι : Type*} [Fintype ι] :
    C(Y, Matrix ι ι ℂ) →L[ℝ] C(Y, Matrix ι ι ℂ) :=
  ((1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (Matrix ι ι ℂ) +
    (starL' ℝ).toContinuousLinearMap)).compLeftContinuous ℝ Y

private theorem hermitianPartCLM_eq {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {ι : Type*} [Fintype ι] (A : C(Y, Matrix ι ι ℂ)) :
    hermitianPartCLM A = continuousHermitianPart A := by
  ext y : 1
  rfl

omit [T2Space X] in
/-- A positive adjoint-invariant functional has a positive adjoint-invariant interval
lift preserving its pairing with every original test. -/
theorem exists_star_invariant_positive_matrix_lift {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Λ : C(X, Matrix ι ι ℂ) →L[ℝ] ℝ)
    (hstar : ∀ A, Λ (star A) = Λ A)
    (hpos : ∀ A, (∀ x, (A x).PosSemidef) → 0 ≤ Λ A) :
    ∃ G : C(CircleIntervalLift angle, Matrix ι ι ℂ) →L[ℝ] ℝ,
      (∀ A, G (A.comp (proj angle)) = Λ A) ∧
      (∀ A, G (star A) = G A) ∧
      (∀ A, (∀ z, (A z).PosSemidef) → 0 ≤ G A) := by
  obtain ⟨G, hG, hGpos⟩ := exists_positive_matrix_lift angle Λ hpos
  refine ⟨G.comp hermitianPartCLM, ?_, ?_, ?_⟩
  · intro A
    change G (hermitianPartCLM (A.comp (proj angle))) = Λ A
    have hcomp : continuousHermitianPart (A.comp (proj angle)) =
        (continuousHermitianPart A).comp (proj angle) := by
      ext z : 1
      simp only [continuousHermitianPart_apply, ContinuousMap.comp_apply]
    rw [hermitianPartCLM_eq, hcomp, hG, continuousHermitianPart, map_smul, map_add,
      hstar, smul_eq_mul, ← two_mul, ← mul_assoc]
    norm_num
  · intro A
    change G (hermitianPartCLM (star A)) = G (hermitianPartCLM A)
    rw [hermitianPartCLM_eq, hermitianPartCLM_eq, continuousHermitianPart,
      continuousHermitianPart, star_star, add_comm (star A) A]
  · intro A hA
    change 0 ≤ G (hermitianPartCLM A)
    rw [hermitianPartCLM_eq]
    have heq : continuousHermitianPart A = A := by
      ext z : 1
      rw [continuousHermitianPart_apply, (hA z).isHermitian.eq, ← two_smul ℝ, smul_smul]
      norm_num
    rw [heq]
    exact hGpos A hA

end CircleIntervalLift

open CircleIntervalLift

omit [CompactSpace X] [T2Space X] in
private theorem continuous_circle_hill_generator (slow : C(X, S)) (k : C(S, ℝ))
    (V : C(ℝ, ℝ)) (hk : ∀ s, 0 < k s) :
    Continuous (fun z : X × ℝ => complexScaledHillGenerator (k (slow z.1)) (V z.2)) := by
  have hK : Continuous (fun z : X × ℝ => k (slow z.1)) :=
    k.continuous.comp (slow.continuous.comp continuous_fst)
  have hV := V.continuous.comp (continuous_snd : Continuous (Prod.snd : X × ℝ → ℝ))
  apply continuous_matrix
  simp only [Fin.forall_fin_two, complexScaledHillGenerator, scaledHillGenerator,
    RingHom.mapMatrix_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨⟨continuous_const, Complex.continuous_ofReal.comp hK⟩,
    ⟨Complex.continuous_ofReal.comp (hK.neg.sub (hV.div hK (fun z => (hk (slow z.1)).ne'))),
      continuous_const⟩⟩

private noncomputable def jointCovarianceOperatorTest (slow : C(X, S)) (k : C(S, ℝ))
    (V : C(ℝ, ℝ)) (hk : ∀ s, 0 < k s)
    (Q Qθ : C(X × ℝ, Matrix (Fin 2) (Fin 2) ℂ)) : C(X × ℝ, Matrix (Fin 2) (Fin 2) ℂ) :=
  ⟨fun z => covarianceOperator (complexScaledHillGenerator (k (slow z.1)) (V z.2)) (Q z) (Qθ z),
    let hA := continuous_circle_hill_generator slow k V hk
    (Qθ.continuous.add (hA.matrix_conjTranspose.matrix_mul Q.continuous)).add
      (Q.continuous.matrix_mul hA)⟩

omit [CompactSpace X] [T2Space X] in
private theorem jointCovarianceOperatorTest_periodic (slow : C(X, S)) (k : C(S, ℝ))
    (V : C(ℝ, ℝ)) (hk : ∀ s, 0 < k s) (hV : Periodic V (2 * Real.pi))
    (Q Qθ : C(X × ℝ, Matrix (Fin 2) (Fin 2) ℂ))
    (hQ : ∀ x, Periodic (fun t => Q (x, t)) (2 * Real.pi))
    (hQθ : ∀ x, Periodic (fun t => Qθ (x, t)) (2 * Real.pi)) (x : X) :
    Periodic (fun t => jointCovarianceOperatorTest slow k V hk Q Qθ (x, t)) (2 * Real.pi) := by
  intro t
  change covarianceOperator (complexScaledHillGenerator (k (slow x)) (V (t + 2 * Real.pi)))
    (Q (x, t + 2 * Real.pi)) (Qθ (x, t + 2 * Real.pi)) = _
  have eQ : Q (x, t + 2 * Real.pi) = Q (x, t) := hQ x t
  have eQθ : Qθ (x, t + 2 * Real.pi) = Qθ (x, t) := hQθ x t
  rw [hV t, eQ, eQθ]
  rfl

/-- The weak covariance operator `Qθ + Aᴴ * Q + Q * A` descended from
jointly continuous periodic fields to the circle-valued base. -/
noncomputable def circleCovarianceOperatorTest (angle : C(X, AddCircle (2 * Real.pi)))
    (slow : C(X, S)) (k : C(S, ℝ)) (V : C(ℝ, ℝ)) (hk : ∀ s, 0 < k s)
    (hV : Periodic V (2 * Real.pi)) (Q Qθ : C(X × ℝ, Matrix (Fin 2) (Fin 2) ℂ))
    (hQ : ∀ x, Periodic (fun t => Q (x, t)) (2 * Real.pi))
    (hQθ : ∀ x, Periodic (fun t => Qθ (x, t)) (2 * Real.pi)) :
    C(X, Matrix (Fin 2) (Fin 2) ℂ) :=
  descendPeriodic angle (jointCovarianceOperatorTest slow k V hk Q Qθ)
    (jointCovarianceOperatorTest_periodic slow k V hk hV Q Qθ hQ hQθ)

/-- On the interval pullback, the descended operator is evaluated at its real angle. -/
@[simp] theorem circleCovarianceOperatorTest_proj (angle : C(X, AddCircle (2 * Real.pi)))
    (slow : C(X, S)) (k : C(S, ℝ)) (V : C(ℝ, ℝ)) (hk : ∀ s, 0 < k s)
    (hV : Periodic V (2 * Real.pi)) (Q Qθ : C(X × ℝ, Matrix (Fin 2) (Fin 2) ℂ))
    (hQ : ∀ x, Periodic (fun t => Q (x, t)) (2 * Real.pi))
    (hQθ : ∀ x, Periodic (fun t => Qθ (x, t)) (2 * Real.pi)) (z : CircleIntervalLift angle) :
    circleCovarianceOperatorTest angle slow k V hk hV Q Qθ hQ hQθ (proj angle z) =
      covarianceOperator (complexScaledHillGenerator (k (slow (proj angle z))) (V (repr angle z)))
        (Q (proj angle z, repr angle z)) (Qθ (proj angle z, repr angle z)) := by
  unfold circleCovarianceOperatorTest
  rw [descendPeriodic_proj]
  rfl

omit [CompactSpace X] [T2Space X] in
/-- An angle derivative of a periodic field is periodic with the same period. -/
theorem periodic_angle_derivative (Q Qθ : C(X × ℝ, Matrix (Fin 2) (Fin 2) ℂ))
    (hQ : ∀ x, Periodic (fun t => Q (x, t)) (2 * Real.pi))
    (hderiv : ∀ x t, HasDerivAt (fun u => Q (x, u)) (Qθ (x, t)) t) (x : X) :
    Periodic (fun t => Qθ (x, t)) (2 * Real.pi) := by
  intro t
  change Qθ (x, t + 2 * Real.pi) = Qθ (x, t)
  calc
    Qθ (x, t + 2 * Real.pi) = deriv (fun u => Q (x, u)) (t + 2 * Real.pi) :=
      (hderiv x (t + 2 * Real.pi)).deriv.symm
    _ = deriv (fun u => Q (x, u + 2 * Real.pi)) t :=
      (deriv_comp_add_const (fun u => Q (x, u)) (2 * Real.pi) t).symm
    _ = deriv (fun u => Q (x, u)) t := congrFun (congrArg deriv (funext (hQ x))) t
    _ = Qθ (x, t) := (hderiv x t).deriv

/-- The weak Hill covariance operator on a smooth periodic angle profile, descended to
the circle-valued base. A continuous slow weight multiplies the resulting field. -/
noncomputable def circleFrozenCovarianceTest (angle : C(X, AddCircle (2 * Real.pi)))
    (slow : C(X, S)) (k : C(S, ℝ)) (V : C(ℝ, ℝ)) (hk : ∀ s, 0 < k s)
    (hV : Periodic V (2 * Real.pi)) (R : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hR : ContDiff ℝ ∞ R) (hper : Periodic R (2 * Real.pi)) : C(X, Matrix (Fin 2) (Fin 2) ℂ) :=
  let Q : C(X × ℝ, Matrix (Fin 2) (Fin 2) ℂ) :=
    ⟨fun z => R z.2, hR.continuous.comp continuous_snd⟩
  let Qθ : C(X × ℝ, Matrix (Fin 2) (Fin 2) ℂ) :=
    ⟨fun z => deriv R z.2, (hR.continuous_deriv (by simp)).comp continuous_snd⟩
  let hQ : ∀ x, Periodic (fun t => Q (x, t)) (2 * Real.pi) := fun _ => hper
  let hd (x : X) (t : ℝ) : HasDerivAt (fun u => Q (x, u)) (Qθ (x, t)) t :=
    (hR.differentiable (by simp) t).hasDerivAt
  circleCovarianceOperatorTest angle slow k V hk hV Q Qθ hQ
    (periodic_angle_derivative Q Qθ hQ hd)

/-- On the interval pullback, the profile and its derivative are evaluated at the
real angle representative. -/
@[simp] theorem circleFrozenCovarianceTest_proj (angle : C(X, AddCircle (2 * Real.pi)))
    (slow : C(X, S)) (k : C(S, ℝ)) (V : C(ℝ, ℝ)) (hk : ∀ s, 0 < k s)
    (hV : Periodic V (2 * Real.pi)) (R : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hR : ContDiff ℝ ∞ R) (hper : Periodic R (2 * Real.pi)) (z : CircleIntervalLift angle) :
    circleFrozenCovarianceTest angle slow k V hk hV R hR hper (proj angle z) =
      covarianceOperator (complexScaledHillGenerator (k (slow (proj angle z))) (V (repr angle z)))
        (R (repr angle z)) (deriv R (repr angle z)) := by
  unfold circleFrozenCovarianceTest
  rw [circleCovarianceOperatorTest_proj]
  rfl

/-- The circle-valued weak Hill covariance equation tested by a continuous slow weight
times a smooth periodic matrix profile. The angle derivative acts on the profile. -/
@[expose] def IsCircleFrozenCovariance
    (Λ : C(X, Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℝ] ℝ)
    (angle : C(X, AddCircle (2 * Real.pi))) (slow : C(X, S)) (k : C(S, ℝ))
    (V : C(ℝ, ℝ)) (hk : ∀ s, 0 < k s) (hV : Periodic V (2 * Real.pi)) : Prop :=
  ∀ (w : C(S, ℝ)) (R : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
    (hR : ContDiff ℝ ∞ R) (hper : Periodic R (2 * Real.pi)),
    Λ (w.comp slow • circleFrozenCovarianceTest angle slow k V hk hV R hR hper) = 0

/-- A continuous functional satisfies the weak circle equation if the equation holds
for a dense set of continuous slow weights and every smooth periodic angle profile. -/
theorem IsCircleFrozenCovariance.of_dense_weights [CompactSpace S]
    {Λ : C(X, Matrix (Fin 2) (Fin 2) ℂ) →L[ℝ] ℝ}
    {angle : C(X, AddCircle (2 * Real.pi))} {slow : C(X, S)} {k : C(S, ℝ)}
    {V : C(ℝ, ℝ)} {hk : ∀ s, 0 < k s} {hV : Periodic V (2 * Real.pi)}
    {D : Set C(S, ℝ)} (hD : Dense D)
    (hweak : ∀ w ∈ D, ∀ (R : ℝ → Matrix (Fin 2) (Fin 2) ℂ)
      (hR : ContDiff ℝ ∞ R) (hper : Periodic R (2 * Real.pi)),
      Λ (w.comp slow • circleFrozenCovarianceTest angle slow k V hk hV R hR hper) = 0) :
    IsCircleFrozenCovariance Λ.toLinearMap angle slow k V hk hV := by
  intro w R hR hper
  let A := circleFrozenCovarianceTest angle slow k V hk hV R hR hper
  let scale : C(ℝ × Matrix (Fin 2) (Fin 2) ℂ, Matrix (Fin 2) (Fin 2) ℂ) :=
    ⟨fun p => p.1 • p.2, continuous_fst.smul continuous_snd⟩
  have htest : Continuous (fun v : C(S, ℝ) => v.comp slow • A) :=
    (ContinuousMap.continuous_postcomp scale).comp
      (ContinuousMap.continuous_prodMk.comp
        ((ContinuousMap.continuous_precomp slow).prodMk continuous_const))
  have hclosed : IsClosed {v : C(S, ℝ) | Λ (v.comp slow • A) = 0} :=
    isClosed_eq (Λ.continuous.comp htest) continuous_const
  have hsub : D ⊆ {v : C(S, ℝ) | Λ (v.comp slow • A) = 0} :=
    fun v hv => hweak v hv R hR hper
  exact closure_minimal hsub hclosed (hD w)

/-- Lifting the pairing to the interval pullback transfers the weak equation to
continuous slow weights times smooth periodic angle profiles, including at both endpoints. -/
theorem IsCircleFrozenCovariance.on_intervalLift
    {Λ : C(X, Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℝ] ℝ}
    {angle : C(X, AddCircle (2 * Real.pi))} {slow : C(X, S)} {k : C(S, ℝ)}
    {V : C(ℝ, ℝ)} {hk : ∀ s, 0 < k s} {hV : Periodic V (2 * Real.pi)}
    (hweak : IsCircleFrozenCovariance Λ angle slow k V hk hV)
    (G : C(CircleIntervalLift angle, Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℝ] ℝ)
    (hG : ∀ A, G (A.comp (proj angle)) = Λ A) :
    IsContinuousFrozenCovariance G (slow.comp (proj angle)) (intervalAngle angle) k V hk := by
  intro w R hR hper
  let A := w.comp slow • circleFrozenCovarianceTest angle slow k V hk hV R hR hper
  calc
    _ = G (A.comp (proj angle)) := by
      congr 1
      apply ContinuousMap.ext
      intro z
      simp only [ContinuousMap.smul_apply', ContinuousMap.comp_apply,
        continuousCovarianceOperatorTest_apply, covarianceAngle_intervalAngle, A,
        circleFrozenCovarianceTest_proj]
    _ = Λ A := hG A
    _ = 0 := hweak w R hR hper

/-- A periodic Hill potential evaluated on the circle-valued base. -/
noncomputable def circleHillPotential (angle : C(X, AddCircle (2 * Real.pi)))
    (V : C(ℝ, ℝ)) (hV : Periodic V (2 * Real.pi)) : C(X, ℝ) :=
  descendPeriodic angle (V.comp ⟨Prod.snd, continuous_snd⟩) (fun _ => hV)

/-- The circle potential pulls back to the potential at the real angle coordinate. -/
@[simp] theorem circleHillPotential_proj (angle : C(X, AddCircle (2 * Real.pi)))
    (V : C(ℝ, ℝ)) (hV : Periodic V (2 * Real.pi)) (z : CircleIntervalLift angle) :
    circleHillPotential angle V hV (proj angle z) = V (repr angle z) :=
  descendPeriodic_proj angle _ _ z

/-- The linearized oscillator potential inherits every period of the oscillator. -/
theorem periodic_oscillatorHillPotential {p : ℕ} {P : ℝ → ℝ} (hP : Continuous P)
    (hper : Periodic P (2 * Real.pi)) :
    Periodic (oscillatorHillPotential p P hP) (2 * Real.pi) :=
  hper.comp (fun r : ℝ => (p : ℝ) * r ^ (p - 1))

/-- The circle-valued frozen equation has a positive adjoint-invariant interval lift
agreeing on all base tests and satisfying the continuous frozen equation. -/
theorem IsCircleFrozenCovariance.exists_intervalLift
    {Λ : C(X, Matrix (Fin 2) (Fin 2) ℂ) →L[ℝ] ℝ}
    {angle : C(X, AddCircle (2 * Real.pi))} {slow : C(X, S)} {k : C(S, ℝ)}
    {V : C(ℝ, ℝ)} {hk : ∀ s, 0 < k s} {hV : Periodic V (2 * Real.pi)}
    (hweak : IsCircleFrozenCovariance Λ.toLinearMap angle slow k V hk hV)
    (hstar : ∀ A, Λ (star A) = Λ A)
    (hpositive : ∀ (w : C(X, ℝ)), (∀ x, 0 ≤ w x) → ∀ z : Fin 2 → ℂ,
      0 ≤ Λ (weightedConst w (Matrix.vecMulVec z (star z)))) :
    ∃ G : C(CircleIntervalLift angle, Matrix (Fin 2) (Fin 2) ℂ) →L[ℝ] ℝ,
      (∀ A, G (A.comp (proj angle)) = Λ A) ∧
      (∀ A, G (star A) = G A) ∧
      (∀ (w : C(CircleIntervalLift angle, ℝ)), (∀ z, 0 ≤ w z) → ∀ v : Fin 2 → ℂ,
        0 ≤ G (weightedConst w (Matrix.vecMulVec v (star v)))) ∧
      IsContinuousFrozenCovariance G.toLinearMap (slow.comp (proj angle))
        (intervalAngle angle) k V hk := by
  obtain ⟨G, hG, hGstar, hGpos⟩ := exists_star_invariant_positive_matrix_lift angle Λ hstar
    (nonneg_apply_of_nonneg_weighted_outer_products Λ hpositive)
  refine ⟨G, hG, hGstar, ?_, hweak.on_intervalLift G.toLinearMap hG⟩
  intro w hw v
  apply hGpos
  intro z
  rw [weightedConst_apply]
  exact (Matrix.posSemidef_vecMulVec_self_star v).smul (hw z)

/-- The position, trace, and signed current measures for a circle-valued frozen
oscillator pair with the original circle-based functional. The current density
is uniformly bounded on the closed band starting at one eighth. -/
theorem exists_circle_frozen_current_measures :
    ∃ C : ℝ, 0 < C ∧
      ∀ {X S : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
        [TopologicalSpace S] [CompactSpace S] [T2Space S] [MeasurableSpace S] [BorelSpace S]
        (Λ : C(X, Matrix (Fin 2) (Fin 2) ℂ) →L[ℝ] ℝ)
        (slow : C(X, S)) (angle : C(X, AddCircle (2 * Real.pi))) (k : C(S, ℝ))
        (hk : ∀ s, 0 < k s) {p : ℕ} {P P' : ℝ → ℝ}
        (hP : ∀ t, HasDerivAt P (P' t) t),
        Odd p → 3 ≤ p → (∀ t, HasDerivAt P' (-(P t ^ p)) t) →
        0 < P 0 → P' 0 = 0 →
        ∀ (hleast : IsLeast {r : ℝ | 0 < r ∧ Periodic P r} (2 * Real.pi)),
        (∀ A, Λ (star A) = Λ A) →
        (∀ (w : C(X, ℝ)), (∀ x, 0 ≤ w x) → ∀ z : Fin 2 → ℂ,
          0 ≤ Λ (weightedConst w (Matrix.vecMulVec z (star z)))) →
        let hcont : Continuous P := continuous_iff_continuousAt.mpr (fun t => (hP t).continuousAt)
        let V := oscillatorHillPotential p P hcont
        let hV : Periodic V (2 * Real.pi) := periodic_oscillatorHillPotential hcont hleast.1.2
        IsCircleFrozenCovariance Λ.toLinearMap angle slow k V hk hV →
        let B : Set S := {s | 1 / 8 ≤ k s}
        ∃ (μ τ νpos νneg : Measure S) (v : S → ℝ),
          (IsFiniteMeasure μ ∧ μ.Regular) ∧ (IsFiniteMeasure τ ∧ τ.Regular) ∧
          (IsFiniteMeasure νpos ∧ νpos.Regular) ∧ (IsFiniteMeasure νneg ∧ νneg.Regular) ∧
          (∀ f : C(S, ℝ), (∫ s, f s ∂μ) =
            Λ (slowCovarianceTest slow (Matrix.diagonal ![(1 : ℂ), 0]) f)) ∧
          (∀ f : C(S, ℝ), (∫ s, f s ∂τ) = Λ (slowCovarianceTest slow 1 f)) ∧
          (∀ f : C(S, ℝ), (∫ s, f s ∂νpos) - (∫ s, f s ∂νneg) =
            Λ (slowCovarianceTest slow hillCurrentMatrix f)) ∧
          νpos + νneg = (1 / 2 : ℝ≥0∞) • τ ∧
          μ.real univ = Λ (ContinuousMap.const X (Matrix.diagonal ![(1 : ℂ), 0])) ∧
          τ.real univ = Λ (ContinuousMap.const X 1) ∧
          (∀ f : C(S, ℝ), Λ (f.comp slow • continuousHillCurrentFrequencySymbol (k.comp slow)
            (circleHillPotential angle V hV) (fun x => (hk (slow x)).ne')) = ∫ s, f s ∂μ) ∧
          (∀ E : Set S, MeasurableSet E → E ⊆ B →
            |νpos.real E - νneg.real E| ≤ C * μ.real E) ∧
          Measurable v ∧ (∀ s, |v s| ≤ C) ∧
          (∀ f : S → ℝ, Integrable f (μ.restrict B) →
            Integrable f (νpos.restrict B) → Integrable f (νneg.restrict B) →
            (∫ s in B, f s ∂νpos) - (∫ s in B, f s ∂νneg) = ∫ s in B, v s * f s ∂μ) ∧
          (∀ (f : S → ℝ) (M : ℝ), Measurable f → (∀ s ∈ B, |f s| ≤ M) →
            (∫ s in B, f s ∂νpos) - (∫ s in B, f s ∂νneg) = ∫ s in B, v s * f s ∂μ) ∧
          ∀ f : C(S, ℝ), (∀ s ∉ B, f s = 0) →
            Λ (slowCovarianceTest slow hillCurrentMatrix f) = ∫ s in B, v s * f s ∂μ := by
  obtain ⟨C, hC, hmeasures⟩ := exists_frozen_current_measures
  refine ⟨C, hC, ?_⟩
  intro X S _ _ _ _ _ _ _ _ Λ slow angle k hk p P P' hP hp hp₃ hP' hP₀ hP'₀ hleast
    hstar hpositive hcont V hV hweak B
  obtain ⟨G, hG, hGstar, hGpos, hGweak⟩ := hweak.exists_intervalLift hstar hpositive
  obtain ⟨μ, τ, νpos, νneg, v, hμ, hτ, hpos, hneg, hposition, htrace, hcurrent, hsum,
    hμtotal, hτtotal, hsymbol, hbound, hv, hvbound, hvrep, hvbounded, hvsupported⟩ :=
    hmeasures G (slow.comp (proj angle)) (intervalAngle angle) k hk hP hp hp₃ hP' hP₀
      hP'₀ hleast hGstar hGpos hGweak
  have hslow (A : Matrix (Fin 2) (Fin 2) ℂ) (f : C(S, ℝ)) :
      G (slowCovarianceTest (slow.comp (proj angle)) A f) = Λ (slowCovarianceTest slow A f) :=
    hG (slowCovarianceTest slow A f)
  have hconst (A : Matrix (Fin 2) (Fin 2) ℂ) :
      G (ContinuousMap.const (CircleIntervalLift angle) A) = Λ (ContinuousMap.const X A) :=
    hG (ContinuousMap.const X A)
  refine ⟨μ, τ, νpos, νneg, v, hμ, hτ, hpos, hneg,
    fun f => (hposition f).trans (hslow _ f), fun f => (htrace f).trans (hslow _ f),
    fun f => (hcurrent f).trans (hslow _ f), hsum, hμtotal.trans (hconst _),
    hτtotal.trans (hconst _), ?_, hbound, hv, hvbound, hvrep, hvbounded, ?_⟩
  · intro f
    let A := f.comp slow • continuousHillCurrentFrequencySymbol (k.comp slow)
      (circleHillPotential angle V hV) (fun x => (hk (slow x)).ne')
    have hA : A.comp (proj angle) = f.comp (slow.comp (proj angle)) •
        continuousHillCurrentFrequencySymbol (k.comp (slow.comp (proj angle)))
          (V.comp (covarianceAngle (intervalAngle angle))) (fun z => (hk (slow (proj angle z))).ne') := by
      apply ContinuousMap.ext
      intro z
      simp only [A, ContinuousMap.comp_apply, ContinuousMap.smul_apply',
        continuousHillCurrentFrequencySymbol_apply, circleHillPotential_proj,
        covarianceAngle_intervalAngle]
    exact (hG A).symm.trans ((congrArg G hA).trans (hsymbol f))
  · intro f hf
    exact (hslow _ f).symm.trans (hvsupported f hf)

end NLW
