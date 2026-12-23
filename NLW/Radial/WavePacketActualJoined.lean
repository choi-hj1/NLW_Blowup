module

public import NLW.Radial.JoinedLinearDefsWave
public import NLW.Radial.PrincipalSmallUnit
public import NLW.Radial.WavePacketActualOuter

import NLW.Radial.PrincipalSmallExpPlane
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The wave test for the large coefficient of the joined operator

Lemma 5.5, for the additional test (5.41). For the large coefficient `P₁` of the joined operator the
operator of the wave test is Lipschitz along the flows of `∂ₓ`, `∂_Ω`, the torus and the scaled
rotations. Its pairing with the load `∂_Ω ∂ₓ F + ¼ Δ_* F` replaces the form of `ε⁻¹ ∂ₓ P₁` on `∂ₓ
F`, for every smooth periodic `F`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Outer" => ℝ × (ℝ × ℝ) × Space
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Line[" J "]" => Lp ℝ 2 (smallLineMeasure J)

section Flows

variable {ι : Type*} [Fintype ι] {N : ℕ} {Λ σ D cW G η d R κ P : ℝ} {O : Set ℝ}
  {X : WavePacketAtlas ι N Λ D cW G η d R O} {S₀ : Line[R] →L[ℝ] Line[R]}

private theorem phaseShift_zero (θ : OuterTorus) (t : ℝ) : θ + outerPhaseShift 0 t = θ := by
  simp [outerPhaseShift, Prod.mk_zero_zero]

private theorem smallExpFlow_zero (t : ℝ) (y : UnitSphere) : (smallExpFlow R 0).map t y = y :=
  Subtype.ext (by
    change smallExp ((R⁻¹ * t) • 0) (y : Space) = _
    rw [smul_zero, smallExp_zero])

/-- The commutators of the operator of the wave test with the flows of `∂ₓ`, `∂_Ω` and the scaled
rotations. -/
theorem IsWavePacketOperator.lip_outer (h : IsWavePacketOperator X σ P κ S₀) (hP : 0 ≤ P)
    (Ω : ℝ × ℝ) (i : SmallDirection) :
    SmallLip (smallOuterFlow R Ω i).lpFlow S₀ (P * (1 + |Ω.1| + |Ω.2|)) := by
  have h₀ : P * (1 + |(0 : ℝ × ℝ).1| + |(0 : ℝ × ℝ).2|) ≤ P * (1 + |Ω.1| + |Ω.2|) := by
    refine mul_le_mul_of_nonneg_left ?_ hP
    change 1 + |(0 : ℝ)| + |(0 : ℝ)| ≤ _
    rw [abs_zero]
    linarith only [abs_nonneg Ω.1, abs_nonneg Ω.2]
  rcases i with _ | _ | k
  · refine (h.lip (a := 1) (Ω := 0) (v := 0) (by rw [abs_one]) (by simp) _ fun t q => ?_).mono h₀
    rw [smallOuterFlow_radial, one_mul, phaseShift_zero, smallExpFlow_zero]
  · refine h.lip (a := 0) (Ω := Ω) (v := 0) (by simp) (by simp) _ fun t q => ?_
    rw [smallOuterFlow_phase, zero_mul, add_zero, smallExpFlow_zero]
  · refine (h.lip (a := 0) (Ω := 0) (v := EuclideanSpace.basisFun (Fin 3) ℝ (k + 2)) (by simp)
      ((EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one _).le _ fun t q => ?_).mono h₀
    rw [zero_mul, add_zero, phaseShift_zero, ← smallRotationFlow_map]
    rfl

/-- The commutators of the operator of the wave test with the flows of the averages. -/
theorem IsWavePacketOperator.lip_unit (h : IsWavePacketOperator X σ P κ S₀) (hP : 0 ≤ P)
    (j : Fin 2 ⊕ SmallVector) : SmallLip (smallUnitFlow R j).lpFlow S₀ (P * 2) := by
  rcases j with i | v
  · refine (h.lip (a := 0) (Ω := smallTorusVelocity i) (v := 0) (by simp) (by simp) _
      fun t q => ?_).mono (mul_le_mul_of_nonneg_left ?_ hP)
    · change (q.1, q.2.1 + outerPhaseShift (smallTorusVelocity i) t, q.2.2) = _
      rw [zero_mul, add_zero, smallExpFlow_zero]
    · fin_cases i <;> norm_num [smallTorusVelocity]
  · refine (h.lip (a := 0) (Ω := 0) (v := v) (by simp) (mem_closedBall_zero_iff.1 v.2) _
      fun t q => ?_).mono (mul_le_mul_of_nonneg_left ?_ hP)
    · change (q.1, q.2.1, (smallExpFlow R v).map t q.2.2) = _
      rw [zero_mul, add_zero, phaseShift_zero]
    · change 1 + |(0 : ℝ)| + |(0 : ℝ)| ≤ 2
      norm_num

/-- The commutator of the operator of the wave test with a smooth periodic coefficient, on radial
derivatives. The number `A` is the numerical constant of the extensions from the charts. -/
theorem IsWavePacketOperator.gain_outer (h : IsWavePacketOperator X σ P κ S₀) {A : ℝ}
    (hA : ∀ {p : UnitSphere} {R δ : ℝ} {K : Set Space} {e : Smooth}, 1 ≤ R → 0 ≤ δ →
      IsCompact K → (∀ y ∈ K, 2 * ‖wavePacketAngular y‖ ≤ R) → WavePacketWordBound R 10 δ e →
      ∀ θ : OuterTorus, ∃ g, IsWavePacketExtension p R (A * δ) K
        (fun z => smallLineFun e (wavePacketLinePoint θ z)) g) (hA₀ : 0 ≤ A) (hd : 1 ≤ d)
    (hdR : 12 * d ≤ R) (Ω : ℝ × ℝ) {c : Smooth} {B b : ℝ} (hc : SmallBounded (smallLineFun c) B)
    (hb : 0 ≤ b) (hcb : WavePacketWordBound R 10 b c) :
    SmallGain (flowDeriv (smallOuterFlow R Ω none).lpFlow 0) S₀
      (smallMul (smallLineMeasure R) hc) (P * A * b) := by
  intro u u' hu
  have hu' : HasDerivAt (fun t => (smallOuterFlow R Ω none).lpFlow.act t u) u' 0 := by
    have h₁ : HasDerivAt (fun t => (smallOuterFlow R Ω none).lpFlow.act t u)
      (u' + (0 : Line[R] →L[ℝ] Line[R]) u) 0 := hu
    have h₂ : (0 : Line[R] →L[ℝ] Line[R]) u = 0 := rfl
    rwa [h₂, add_zero] at h₁
  refine (h.gain hc (δ := A * b) (by positivity) (fun θ i => ?_) _
    (fun t q => smallOuterFlow_radial R Ω t q) hu').trans_eq (by ring)
  refine hA (by linarith only [hd, hdR]) hb (X.isCutoff i).compact (fun y hy => ?_) hcb θ
  linarith only [(X.isCutoff i).angular y hy, hd, hdR]

end Flows

variable {N : ℕ}

/-- The form of `∂ₓ P₁` differs from `ε` times the form of the waves by the error of (5.7).
-/
private theorem abs_integral_wave_sub_le {ι : Type*} [Fintype ι] {Λ D cW G η d R : ℝ}
    {O : Set ℝ} (X : WavePacketAtlas ι N Λ D cW G η d R O) (hcW : 0 ≤ cW) {f : Smooth}
    (hf : f ∈ smallPeriodic) {ε r : ℝ} (hX : ∀ (x : ℝ) (Θ : ℝ × ℝ) (y : UnitSphere),
      |(f : Outer → ℝ) (x, Θ, y) - ε * X.wave (x, ((↑Θ.1, ↑Θ.2), y))| ≤ r) (w : Line[R]) :
    |∫ z, smallLineFun f z * w z ^ 2 ∂smallLineMeasure R -
      ε * ∫ z, X.wave z * w z ^ 2 ∂smallLineMeasure R| ≤ r * ‖w‖ ^ 2 := by
  have hw : Integrable (fun z => w z ^ 2) (smallLineMeasure R) := (Lp.memLp w).integrable_sq
  have hX' (z : SmallLine) : |smallLineFun f z - ε * X.wave z| ≤ r := by
    have h := hX z.1 (joinedLinearTorusRep z.2.1) z.2.2
    have h₁ : ((↑(joinedLinearTorusRep z.2.1).1, ↑(joinedLinearTorusRep z.2.1).2) : OuterTorus) =
        z.2.1 := joinedLinearTorusMk_rep z.2.1
    rw [h₁] at h
    exact h
  have hm : Measurable fun z => smallLineFun f z - ε * X.wave z :=
    (continuous_smallLineFun hf).measurable.sub (X.measurable_wave.const_mul ε)
  have h₁ : Integrable (fun z => (smallLineFun f z - ε * X.wave z) * w z ^ 2)
      (smallLineMeasure R) := hw.bdd_mul hm.aestronglyMeasurable (Eventually.of_forall hX')
  have h₂ : Integrable (fun z => X.wave z * w z ^ 2) (smallLineMeasure R) :=
    hw.bdd_mul X.measurable_wave.aestronglyMeasurable (Eventually.of_forall (X.abs_wave_le hcW))
  have h₃ : ∫ z, smallLineFun f z * w z ^ 2 ∂smallLineMeasure R =
      ∫ z, (smallLineFun f z - ε * X.wave z) * w z ^ 2 ∂smallLineMeasure R +
        ε * ∫ z, X.wave z * w z ^ 2 ∂smallLineMeasure R := by
    rw [← integral_const_mul, ← integral_add h₁ (h₂.const_mul ε)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    dsimp only
    ring
  have h₄ : ‖w‖ ^ 2 = ∫ z, w z ^ 2 ∂smallLineMeasure R := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    exact (pow_two (w z)).symm
  rw [h₃, add_sub_cancel_right, h₄, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hw.const_mul r) (Eventually.of_forall fun z => ?_)
  rw [norm_mul, Real.norm_of_nonneg (sq_nonneg (w z))]
  exact mul_le_mul_of_nonneg_right (hX' z) (sq_nonneg _)

/-- Lemma 5.5, for the joined operator. The constants `P` and `R₁` depend on the angular
construction only, that is on `N`, on the class `w` and on `cW`. For parameters `q` with a sphere
which is large compared to the charts, and for a coefficient `P₁` with the properties of (5.7),
there is an operator with all the properties of the wave test. Its pairing with the load of a smooth
periodic function `F` replaces the form of `∂ₓ P₁`, divided by `ε`, on `∂ₓ F` up to `5 cW / √N + R₁
√ε`. Only the values over the interval `1/4 < κ < 3 K / 4` enter. -/
theorem exists_joinedWaveOperator (hN : 1 ≤ N) (m : ℕ) {cW : ℝ} (hcW : 0 ≤ cW)
    (w : JoinedWaveClass N) : ∃ P ≥ (0 : ℝ), ∃ R₁ ≥ (0 : ℝ), ∀ (q : JoinedParams) {P₁ : Smooth},
      q.IsWave m cW w P₁ → 1 ≤ q.chartRadius → 12 * q.chartRadius ≤ q.S →
      (q.S ^ 2)⁻¹ * (1 + q.chartRadius) ^ 2 ≤ q.ε ^ (7 / 8 : ℝ) →
      ∃ (n : ℕ) (X : WavePacketAtlas (Fin n) N w.Λ w.D cW w.G (q.ε ^ (7 / 8 : ℝ)) q.chartRadius
        q.S q.waveInterval) (κ : ℝ) (S₀ : Line[q.S] →L[ℝ] Line[q.S]),
        IsWavePacketOperator X 1 P κ S₀ ∧ ∀ {F : Smooth}, F ∈ smallPeriodic → ∀ u l : Line[q.S],
          (∀ᵐ z ∂smallLineMeasure q.S, z.1 ∈ q.waveInterval →
            u z = smallLineFun (joinedSmoothRadial F) z) →
          (∀ᵐ z ∂smallLineMeasure q.S, z.1 ∈ q.waveInterval →
            l z = smallLineFun (wavePacketOuterLoad q.Ω q.S F) z) →
          |q.ε * ⟪l, S₀ u⟫_ℝ +
              ∫ z, smallLineFun (joinedSmoothRadial P₁) z * u z ^ 2 ∂smallLineMeasure q.S| ≤
            q.ε * (5 * cW / Real.sqrt N + R₁ * q.ε ^ (1 / 2 : ℝ)) * ‖u‖ ^ 2 := by
  obtain ⟨P, hP, R₁, hR₁, hop⟩ :=
    exists_isWavePacketOperator hN w.Λ_pos 1 w.D_nonneg hcW w.one_le_G
  refine ⟨P, hP, R₁ + w.rest, add_nonneg hR₁ w.rest_nonneg, fun q P₁ hq hd hdS hη => ?_⟩
  obtain ⟨n, X, hX⟩ := hq.waves
  have hε := q.eps_pos
  obtain ⟨S₀, hS⟩ := hop q.ε ⟨hε.le, q.eps_lt_one.le⟩ hd hdS hη q.isOpen_waveInterval X
  refine ⟨n, X, _, S₀, hS, fun {F} hF u l hu hl => ?_⟩
  have h₁ := hS.form (isWavePacketField_outer hF _) u l hu (by
    filter_upwards [hl] with z hz hzO
    rw [wavePacketLoad_outer, hz hzO, hq.velocity])
  have h₂ := abs_integral_wave_sub_le X hcW (radial_mem_smallPeriodic hq.periodic) hX u
  rw [one_mul, abs_one, mul_one] at h₁
  have h₃ : q.ε ^ (7 / 8 : ℝ) ≤ q.ε ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hε q.eps_lt_one.le (by norm_num)
  have h₄ : q.ε ^ (3 / 2 : ℝ) = q.ε * q.ε ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_one_add' hε.le (by norm_num)]
    norm_num
  let a := ⟪l, S₀ u⟫_ℝ
  let b := ∫ z, X.wave z * u z ^ 2 ∂smallLineMeasure q.S
  let c := ∫ z, smallLineFun (joinedSmoothRadial P₁) z * u z ^ 2 ∂smallLineMeasure q.S
  have h₅ : |q.ε * (a + b)| ≤ q.ε * ((5 * cW / Real.sqrt N + R₁ * q.ε ^ (1 / 2 : ℝ)) *
      ‖u‖ ^ 2) := by
    rw [abs_mul, abs_of_pos hε]
    refine mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))) hε.le
    have h₆ : R₁ * q.ε ^ (7 / 8 : ℝ) / 2 ≤ R₁ * q.ε ^ (1 / 2 : ℝ) := by
      have h₇ := mul_le_mul_of_nonneg_left h₃ hR₁
      have h₈ : 0 ≤ R₁ * q.ε ^ (7 / 8 : ℝ) := mul_nonneg hR₁ (Real.rpow_nonneg hε.le _)
      linarith only [h₇, h₈]
    calc
      (10 * cW / Real.sqrt N + R₁ * q.ε ^ (7 / 8 : ℝ)) / 2 =
          5 * cW / Real.sqrt N + R₁ * q.ε ^ (7 / 8 : ℝ) / 2 := by ring
      _ ≤ _ := by linarith only [h₆]
  have h₆ : q.ε * a + c = q.ε * (a + b) + (c - q.ε * b) := by ring
  change |q.ε * a + c| ≤ _
  rw [h₆]
  refine (abs_add_le _ _).trans ((add_le_add h₅ h₂).trans_eq ?_)
  rw [h₄]
  ring

end NLW
