module

public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Instances.Matrix
public import NLW.Scalar.CovarianceGap

import NLW.Oscillator.HillParameter
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Order.AtTopBotIxx
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Covariance elimination using continuous tests

A vanishing localized pairing with a real symmetric coercive multiplier
forces the localized trace, position, and current pairings to vanish.
-/

public section

open scoped Matrix

namespace NLW

/-- The continuous test obtained by multiplying a constant matrix by a scalar localizer. -/
@[expose] noncomputable def continuousCovarianceTest {X : Type*} [TopologicalSpace X]
    (φ : C(X, ℝ)) (T : Matrix (Fin 2) (Fin 2) ℂ) : C(X, Matrix (Fin 2) (Fin 2) ℂ) :=
  ⟨fun x => φ x • T, φ.continuous.smul continuous_const⟩

/-- The continuous test obtained by complexifying and localizing a real matrix field. -/
@[expose] noncomputable def continuousRealCovarianceTest {X : Type*} [TopologicalSpace X]
    (φ : C(X, ℝ)) (B : C(X, Matrix (Fin 2) (Fin 2) ℝ)) : C(X, Matrix (Fin 2) (Fin 2) ℂ) :=
  ⟨fun x => φ x • Complex.ofRealHom.mapMatrix (B x),
    φ.continuous.smul (B.continuous.matrix_map Complex.continuous_ofReal)⟩

private theorem covarianceQuadratic_add (M N : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin 2 → ℂ) :
    covarianceQuadratic (M + N) z = covarianceQuadratic M z + covarianceQuadratic N z := by
  simp only [covarianceQuadratic, Matrix.add_mulVec, dotProduct_add, Complex.add_re]

private theorem covarianceQuadratic_sub (M N : Matrix (Fin 2) (Fin 2) ℂ) (z : Fin 2 → ℂ) :
    covarianceQuadratic (M - N) z = covarianceQuadratic M z - covarianceQuadratic N z := by
  simp only [covarianceQuadratic, Matrix.sub_mulVec, dotProduct_sub, Complex.sub_re]

private theorem covarianceQuadratic_smul (r : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (z : Fin 2 → ℂ) : covarianceQuadratic (r • M) z = r * covarianceQuadratic M z := by
  simp only [covarianceQuadratic, Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem covarianceQuadratic_one (z : Fin 2 → ℂ) :
    covarianceQuadratic 1 z = (z 0).re ^ 2 + (z 0).im ^ 2 + (z 1).re ^ 2 + (z 1).im ^ 2 := by
  simp only [covarianceQuadratic, Matrix.one_mulVec, dotProduct, Fin.sum_univ_two,
    Pi.star_apply, Complex.star_def, Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private theorem isHermitian_ofReal_of_isSymm {B : Matrix (Fin 2) (Fin 2) ℝ}
    (hB : B.IsSymm) : (Complex.ofRealHom.mapMatrix B).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe,
    Complex.star_def, Complex.conj_ofReal, hB.apply i j]

private theorem pair_eq_zero_of_quadratic_bounds
    {X : Type*} [TopologicalSpace X] (Λ : C(X, Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℝ] ℝ)
    (hpos : ∀ F, (∀ x, (F x).IsHermitian ∧ ∀ z, 0 ≤ covarianceQuadratic (F x) z) → 0 ≤ Λ F)
    {φ : C(X, ℝ)} (hφ : ∀ x, 0 ≤ φ x)
    (hzero : Λ (continuousCovarianceTest φ 1) = 0)
    {T : Matrix (Fin 2) (Fin 2) ℂ} (hT : T.IsHermitian)
    (hlower : ∀ z, -covarianceQuadratic 1 z ≤ covarianceQuadratic T z)
    (hupper : ∀ z, covarianceQuadratic T z ≤ covarianceQuadratic 1 z) :
    Λ (continuousCovarianceTest φ T) = 0 := by
  have hadd := hpos ((continuousCovarianceTest φ 1) + (continuousCovarianceTest φ T)) (by
    intro x
    change (φ x • 1 + φ x • T).IsHermitian ∧
      ∀ z, 0 ≤ covarianceQuadratic (φ x • 1 + φ x • T) z
    rw [← smul_add]
    refine ⟨(Matrix.isHermitian_one.add hT).smul (IsSelfAdjoint.all _), fun z => ?_⟩
    rw [covarianceQuadratic_smul, covarianceQuadratic_add]
    exact mul_nonneg (hφ x) (neg_le_iff_add_nonneg'.mp (hlower z)))
  have hsub := hpos ((continuousCovarianceTest φ 1) - (continuousCovarianceTest φ T)) (by
    intro x
    change (φ x • 1 - φ x • T).IsHermitian ∧
      ∀ z, 0 ≤ covarianceQuadratic (φ x • 1 - φ x • T) z
    rw [← smul_sub]
    refine ⟨(Matrix.isHermitian_one.sub hT).smul (IsSelfAdjoint.all _), fun z => ?_⟩
    rw [covarianceQuadratic_smul, covarianceQuadratic_sub]
    exact mul_nonneg (hφ x) (sub_nonneg.mpr (hupper z)))
  rw [map_add, hzero, zero_add] at hadd
  rw [map_sub, hzero, sub_nonneg] at hsub
  exact le_antisymm hsub hadd

private theorem covarianceQuadratic_position (z : Fin 2 → ℂ) :
    covarianceQuadratic (Matrix.diagonal ![1, 0]) z = (z 0).re ^ 2 + (z 0).im ^ 2 := by
  simp [covarianceQuadratic, Matrix.mulVec_diagonal, dotProduct, Fin.sum_univ_two, Pi.star_apply,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private theorem hillCurrentMatrix_entries :
    hillCurrentMatrix = !![0, -Complex.I / 2; Complex.I / 2, 0] := by
  have he : (1 : ℂ) / (2 * Complex.I) = -Complex.I / 2 := by
    apply (div_eq_iff (mul_ne_zero (by norm_num) Complex.I_ne_zero)).2
    calc
      (1 : ℂ) = -(Complex.I * Complex.I) := by rw [Complex.I_mul_I, neg_neg]
      _ = -Complex.I / 2 * (2 * Complex.I) := by ring
  simp only [hillCurrentMatrix, he, neg_div, neg_neg]

private theorem covarianceQuadratic_current (z : Fin 2 → ℂ) :
    covarianceQuadratic hillCurrentMatrix z = (z 0).re * (z 1).im - (z 0).im * (z 1).re := by
  rw [hillCurrentMatrix_entries]
  simp [covarianceQuadratic, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- A vanishing pairing with a uniformly coercive real symmetric test removes
the localized position, current, and trace pairings. Coercivity and symmetry
are needed only where the nonnegative localizer is nonzero. -/
theorem continuous_covariance_pairings_eq_zero_of_coercive
    {X : Type*} [TopologicalSpace X] (Λ : C(X, Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℝ] ℝ)
    (hpos : ∀ F, (∀ x, (F x).IsHermitian ∧ ∀ z, 0 ≤ covarianceQuadratic (F x) z) → 0 ≤ Λ F)
    {φ : C(X, ℝ)} (hφ : ∀ x, 0 ≤ φ x) {B : C(X, Matrix (Fin 2) (Fin 2) ℝ)}
    (hsymm : ∀ x, φ x ≠ 0 → (B x).IsSymm)
    {h : ℝ} (hh : 0 < h)
    (hcoercive : ∀ x, φ x ≠ 0 → ∀ y : Fin 2 → ℝ,
      h * (y 0 ^ 2 + y 1 ^ 2) ≤ y ⬝ᵥ (B x *ᵥ y))
    (hzero : Λ (continuousRealCovarianceTest φ B) = 0) :
    Λ (continuousCovarianceTest φ (Matrix.diagonal ![1, 0])) = 0 ∧
    Λ (continuousCovarianceTest φ hillCurrentMatrix) = 0 ∧
    Λ (continuousCovarianceTest φ 1) = 0 := by
  let I := continuousCovarianceTest φ 1
  let F := continuousRealCovarianceTest φ B
  have hI := hpos I (by
    intro x
    change (φ x • (1 : Matrix (Fin 2) (Fin 2) ℂ)).IsHermitian ∧ _
    refine ⟨Matrix.isHermitian_one.smul (IsSelfAdjoint.all _), fun z => ?_⟩
    change 0 ≤ covarianceQuadratic (φ x • 1) z
    rw [covarianceQuadratic_smul, covarianceQuadratic_one]
    exact mul_nonneg (hφ x) (by positivity))
  have hcompare := hpos (F - h • I) (by
    intro x
    change (φ x • Complex.ofRealHom.mapMatrix (B x) - h • (φ x • 1)).IsHermitian ∧
      ∀ z, 0 ≤ covarianceQuadratic (φ x • Complex.ofRealHom.mapMatrix (B x) - h • (φ x • 1)) z
    by_cases hx : φ x = 0
    · simp [hx, covarianceQuadratic]
    rw [smul_comm h (φ x), ← smul_sub]
    refine ⟨((isHermitian_ofReal_of_isSymm (hsymm x hx)).sub
      (Matrix.isHermitian_one.smul (IsSelfAdjoint.all h))).smul (IsSelfAdjoint.all _), fun z => ?_⟩
    rw [covarianceQuadratic_smul, covarianceQuadratic_sub, covarianceQuadratic_smul,
      covarianceQuadratic_one, covarianceQuadratic_ofReal]
    apply mul_nonneg (hφ x)
    have hre := hcoercive x hx (fun i => (z i).re)
    have him := hcoercive x hx (fun i => (z i).im)
    linarith only [hre, him])
  change Λ F = 0 at hzero
  rw [map_sub, map_smul, hzero, sub_nonneg, smul_eq_mul] at hcompare
  have htrace : Λ I = 0 := le_antisymm (nonpos_of_mul_nonpos_right hcompare hh) hI
  refine ⟨pair_eq_zero_of_quadratic_bounds Λ hpos hφ htrace ?_ ?_ ?_,
    pair_eq_zero_of_quadratic_bounds Λ hpos hφ htrace ?_ ?_ ?_, htrace⟩
  · apply Matrix.isHermitian_diagonal_of_self_adjoint
    apply Pi.isSelfAdjoint.mpr
    intro i
    fin_cases i <;> simp
  · intro z
    rw [covarianceQuadratic_one, covarianceQuadratic_position]
    linarith only [sq_nonneg (z 0).re, sq_nonneg (z 0).im, sq_nonneg (z 1).re, sq_nonneg (z 1).im]
  · intro z
    rw [covarianceQuadratic_one, covarianceQuadratic_position]
    linarith only [sq_nonneg (z 1).re, sq_nonneg (z 1).im]
  · apply Matrix.IsHermitian.ext
    rw [hillCurrentMatrix_entries]
    have htwo : starRingEnd ℂ (2 : ℂ) = 2 := star_ofNat 2
    simp [Fin.forall_fin_two, Complex.conj_I, htwo]
  · intro z
    rw [covarianceQuadratic_one, covarianceQuadratic_current]
    nlinarith only [sq_nonneg ((z 0).re + (z 1).im), sq_nonneg ((z 0).im - (z 1).re),
      sq_nonneg (z 0).re, sq_nonneg (z 0).im, sq_nonneg (z 1).re, sq_nonneg (z 1).im]
  · intro z
    rw [covarianceQuadratic_one, covarianceQuadratic_current]
    nlinarith only [sq_nonneg ((z 0).re - (z 1).im), sq_nonneg ((z 0).im + (z 1).re),
      sq_nonneg (z 0).re, sq_nonneg (z 0).im, sq_nonneg (z 1).re, sq_nonneg (z 1).im]

open Filter Set
open scoped ContDiff Matrix.Norms.Elementwise

private theorem continuousOn_normalizedHillTransfer_joint {V : ℝ → ℝ}
    (hV : Continuous V) (a : ℝ) :
    ContinuousOn (fun p : ℝ × ℝ => normalizedHillTransfer p.1 hV a p.2)
      {p | 0 < p.1} := by
  have hfund : Continuous (fun p : ℝ × ℝ => hillFundamentalMatrix p.1 hV a p.2) := by
    have h₀ := continuous_hillSolution_joint (a := a) (p := (1, 0)) hV
    have h₁ := continuous_hillSolution_joint (a := a) (p := (0, 1)) hV
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j
    · exact h₀.fst
    · exact h₁.fst
    · exact h₀.snd
    · exact h₁.snd
  have hscale (r : ℝ → ℝ) (hr : ContinuousOn r (Ioi 0)) :
      ContinuousOn (fun p : ℝ × ℝ => (!![1, 0; 0, r p.1] : Matrix (Fin 2) (Fin 2) ℝ))
        {p | 0 < p.1} := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    refine continuous_matrix fun i j => ?_
    fin_cases i <;> fin_cases j
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const
    · exact (continuousOn_iff_continuous_domRestrict.mp
        (hr.comp continuous_fst.continuousOn fun _ hp => hp))
  have hleft := hscale (fun r => r⁻¹)
    (continuousOn_inv₀.mono fun _ hr => (mem_Ioi.mp hr).ne')
  have hright := hscale id continuous_id.continuousOn
  rw [continuousOn_iff_continuous_domRestrict] at hleft hright ⊢
  exact (hleft.matrix_mul (hfund.comp continuous_subtypeVal)).matrix_mul hright

private theorem continuous_deriv_gapMatrix_joint (σ h : ℝ) :
    Continuous (fun p : Matrix (Fin 2) (Fin 2) ℝ × ℝ => deriv (gapMatrix σ h p.1) p.2) := by
  refine continuous_matrix fun i j => ?_
  let χ := gapInterpolationCutoff
  let s := signedSwap σ i j
  let v := fun M : Matrix (Fin 2) (Fin 2) ℝ => gapPullback M (signedSwap σ) i j
  let U := (1 : Matrix (Fin 2) (Fin 2) ℝ) i j
  let W := fun M : Matrix (Fin 2) (Fin 2) ℝ => gapPullback M 1 i j
  let δ := h / 40
  have hχ : ContDiff ℝ ∞ χ := contDiff_gapInterpolationCutoff
  have hv : Continuous v :=
    ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul
      continuous_id).matrix_elem i j
  have hW : Continuous W :=
    ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul
      continuous_id).matrix_elem i j
  have hvalue (p : Matrix (Fin 2) (Fin 2) ℝ × ℝ) :
      deriv (gapMatrix σ h p.1) p.2 i j =
        δ * ((1 - χ p.2) * U + χ p.2 * W p.1) +
          deriv χ p.2 * (v p.1 - s + δ * (p.2 - Real.pi) * W p.1 - δ * p.2 * U) := by
    have hd := ((contDiff_gapMatrix σ h p.1).differentiable (by simp) p.2).hasDerivAt
    change HasDerivAt (fun t => fun i j => gapMatrix σ h p.1 t i j)
      (fun i j => deriv (gapMatrix σ h p.1) p.2 i j) p.2 at hd
    have he := hasDerivAt_pi.mp (hasDerivAt_pi.mp hd i) j
    simp only [gap_matrix_apply] at he
    exact he.unique (hasDerivAt_gapInterpolation
      ((hχ.differentiable (by simp) p.2).hasDerivAt) s (v p.1) U (W p.1) δ)
  simp_rw [hvalue]
  have hc := hχ.continuous.comp (continuous_snd : Continuous (Prod.snd :
    Matrix (Fin 2) (Fin 2) ℝ × ℝ → ℝ))
  have hc' : Continuous (fun p : Matrix (Fin 2) (Fin 2) ℝ × ℝ => deriv χ p.2) :=
    (hχ.continuous_deriv (by simp)).comp continuous_snd
  have hw : Continuous (fun p : Matrix (Fin 2) (Fin 2) ℝ × ℝ => W p.1) :=
    hW.comp continuous_fst
  have hv' : Continuous (fun p : Matrix (Fin 2) (Fin 2) ℝ × ℝ => v p.1) :=
    hv.comp continuous_fst
  exact (continuous_const.mul (((continuous_const.sub hc).mul continuous_const).add
    (hc.mul hw))).add (hc'.mul (((hv'.sub continuous_const).add
      ((continuous_const.mul (continuous_snd.sub continuous_const)).mul hw)).sub
        ((continuous_const.mul continuous_snd).mul continuous_const)))

private theorem continuous_of_periodic_on_centered_period {Y E : Type*}
    [TopologicalSpace Y] [TopologicalSpace E] {f : Y × ℝ → E}
    (hper : ∀ y, Function.Periodic (fun t => f (y, t)) Real.pi)
    (hf : ContinuousOn f (Prod.snd ⁻¹' Icc (-(Real.pi / 2)) (Real.pi / 2))) :
    Continuous f := by
  let strip (n : ℤ) := Icc (-(Real.pi / 2) + (n : ℝ) * Real.pi)
    (Real.pi / 2 + (n : ℝ) * Real.pi)
  have ht : Tendsto (fun n : ℤ => (n : ℝ) * Real.pi) atTop atTop :=
    tendsto_intCast_atTop_atTop.atTop_mul_const Real.pi_pos
  have hb : Tendsto (fun n : ℤ => (n : ℝ) * Real.pi) atBot atBot :=
    (tendsto_intCast_atBot_iff.mpr tendsto_id).atBot_mul_const Real.pi_pos
  have hfin : LocallyFinite strip := locallyFinite_Icc_of_tendsto
    (tendsto_atTop_add_const_left _ _ ht) (tendsto_atBot_add_const_left _ _ hb)
  refine (hfin.preimage_continuous continuous_snd).continuous ?_
    (fun _ => isClosed_Icc.preimage continuous_snd) ?_
  · apply eq_univ_of_forall
    intro p
    let n := toIcoDiv Real.pi_pos (-(Real.pi / 2)) (p.2 : ℝ)
    have hm := toIcoMod_mem_Ico Real.pi_pos (-(Real.pi / 2)) (p.2 : ℝ)
    rw [← self_sub_toIcoDiv_zsmul] at hm
    change p.2 - n • Real.pi ∈ _ at hm
    rw [zsmul_eq_mul] at hm
    exact mem_iUnion.mpr ⟨n, by
      change -(Real.pi / 2) + (n : ℝ) * Real.pi ≤ p.2 ∧
        p.2 ≤ Real.pi / 2 + (n : ℝ) * Real.pi
      constructor <;> linarith only [hm.1, hm.2, Real.pi_pos]⟩
  · intro n
    let shift : Y × ℝ → Y × ℝ := fun p => (p.1, p.2 - (n : ℝ) * Real.pi)
    have hc : Continuous shift := continuous_fst.prodMk (continuous_snd.sub continuous_const)
    refine (hf.comp hc.continuousOn ?_).congr ?_
    · intro p hp
      change -(Real.pi / 2) + (n : ℝ) * Real.pi ≤ p.2 ∧
        p.2 ≤ Real.pi / 2 + (n : ℝ) * Real.pi at hp
      exact ⟨le_sub_iff_add_le.mpr hp.1, sub_le_iff_le_add.mpr hp.2⟩
    · intro p _
      change f p = f (p.1, p.2 - (n : ℝ) * Real.pi)
      simpa only [zsmul_eq_mul, Prod.eta] using ((hper p.1).sub_zsmul_eq n (x := p.2)).symm

private theorem continuous_normalizedHillTransfer_comp {X : Type*} [TopologicalSpace X]
    {V : ℝ → ℝ} (hV : Continuous V) (a : ℝ) {k t : X → ℝ}
    (hk : Continuous k) (ht : Continuous t) (hpositive : ∀ x, 0 < k x) :
    Continuous (fun x => normalizedHillTransfer (k x) hV a (t x)) := by
  change Continuous ((fun p : ℝ × ℝ => normalizedHillTransfer p.1 hV a p.2) ∘
    (fun x => (k x, t x)))
  exact (continuousOn_normalizedHillTransfer_joint hV a).comp_continuous
    (hk.prodMk ht) hpositive

private theorem centeredHillCovarianceMultiplier_eq_adjugate {V : ℝ → ℝ}
    (hV : Continuous V) (hper : Function.Periodic V Real.pi) {k θ σ h : ℝ}
    (hk : k ≠ 0) (hθ : θ ∈ Icc (-(Real.pi / 2)) (Real.pi / 2)) :
    centeredHillCovarianceMultiplier hV k σ h θ =
      gapPullback (normalizedHillTransfer k hV (-(Real.pi / 2)) θ).adjugate
        (deriv (gapMatrix σ h (normalizedHillTransfer k hV (-(Real.pi / 2)) (Real.pi / 2)))
          (θ + Real.pi / 2)) := by
  rw [centeredHillCovarianceMultiplier, deriv_centered_periodic_hill_form_add hV hk hper hθ,
    Matrix.inv_def, det_normalized_hill_transfer hV hk, Ring.inverse_one, one_smul]

private theorem continuousOn_centeredHillCovarianceMultiplier_period {V : ℝ → ℝ}
    (hV : Continuous V) (hper : Function.Periodic V Real.pi) (σ h : ℝ) :
    ContinuousOn (fun p : Ioi (0 : ℝ) × ℝ =>
      centeredHillCovarianceMultiplier hV p.1 σ h p.2)
      (Prod.snd ⁻¹' Icc (-(Real.pi / 2)) (Real.pi / 2)) := by
  let a := -(Real.pi / 2)
  let P := fun p : Ioi (0 : ℝ) × ℝ => normalizedHillTransfer p.1 hV a p.2
  let M := fun p : Ioi (0 : ℝ) × ℝ => normalizedHillTransfer p.1 hV a (Real.pi / 2)
  have hparam : Continuous (fun p : Ioi (0 : ℝ) × ℝ => (p.1 : ℝ)) :=
    continuous_subtypeVal.comp continuous_fst
  have hP : Continuous P := continuous_normalizedHillTransfer_comp hV a
    hparam continuous_snd (fun p => p.1.property)
  have hM : Continuous M := continuous_normalizedHillTransfer_comp hV a
    hparam continuous_const (fun p => p.1.property)
  have hangle : Continuous (fun p : Ioi (0 : ℝ) × ℝ => p.2 + Real.pi / 2) :=
    continuous_snd.add continuous_const
  have hD : Continuous ((fun p : Matrix (Fin 2) (Fin 2) ℝ × ℝ =>
      deriv (gapMatrix σ h p.1) p.2) ∘ (fun p => (M p, p.2 + Real.pi / 2))) :=
    (continuous_deriv_gapMatrix_joint σ h).comp (hM.prodMk hangle)
  have hP' : Continuous (fun p => (P p).adjugate) := hP.matrix_adjugate
  have htest : Continuous (fun p => gapPullback (P p).adjugate
      (deriv (gapMatrix σ h (M p)) (p.2 + Real.pi / 2))) :=
    (hP'.matrix_transpose.matrix_mul hD).matrix_mul hP'
  exact htest.continuousOn.congr (fun p hp =>
    centeredHillCovarianceMultiplier_eq_adjugate hV hper (mem_Ioi.mp p.1.property).ne' hp)

/-- The actual centered gap multiplier is jointly continuous in positive frequency
and the angle, including the endpoints of each centered period. -/
theorem continuous_centeredHillCovarianceMultiplier {V : ℝ → ℝ}
    (hV : Continuous V) (hper : Function.Periodic V Real.pi) (σ h : ℝ) :
    Continuous (fun p : Ioi (0 : ℝ) × ℝ => centeredHillCovarianceMultiplier hV p.1 σ h p.2) :=
  continuous_of_periodic_on_centered_period
    (f := fun p : Ioi (0 : ℝ) × ℝ => centeredHillCovarianceMultiplier hV p.1 σ h p.2)
    (fun k => periodic_centeredHillCovarianceMultiplier hV hper k σ h)
    (continuousOn_centeredHillCovarianceMultiplier_period hV hper σ h)

/-- A continuous positive frequency and a continuous real angle give a continuous gap field. -/
theorem continuous_centeredHillCovarianceMultiplier_comp {X : Type*} [TopologicalSpace X]
    {k θ : X → ℝ} (hk : Continuous k) (hθ : Continuous θ) (hpositive : ∀ x, 0 < k x)
    {V : ℝ → ℝ} (hV : Continuous V) (hper : Function.Periodic V Real.pi) (σ h : ℝ) :
    Continuous (fun x => centeredHillCovarianceMultiplier hV (k x) σ h (θ x)) := by
  have hp : Continuous (fun x => ((⟨k x, hpositive x⟩ : Ioi (0 : ℝ)), θ x)) :=
    (hk.subtype_mk hpositive).prodMk hθ
  change Continuous ((fun p : Ioi (0 : ℝ) × ℝ =>
    centeredHillCovarianceMultiplier hV p.1 σ h p.2) ∘
      (fun x => ((⟨k x, hpositive x⟩ : Ioi (0 : ℝ)), θ x)))
  exact (continuous_centeredHillCovarianceMultiplier hV hper σ h).comp hp

/-- Localize the actual centered Hill multiplier. The positive-frequency extension
agrees with the given frequency wherever the localizer is nonzero and the frequency
is at least one half. -/
@[expose] noncomputable def continuousCenteredHillCovarianceTest {X : Type*} [TopologicalSpace X]
    (φ : C(X, ℝ)) (k θ : C(X, ℝ)) {V : ℝ → ℝ}
    (hV : Continuous V) (hper : Function.Periodic V Real.pi) (σ h : ℝ) :
    C(X, Matrix (Fin 2) (Fin 2) ℂ) :=
  continuousRealCovarianceTest φ
    ⟨fun x => centeredHillCovarianceMultiplier hV (max (1 / 2) (k x)) σ h (θ x),
      continuous_centeredHillCovarianceMultiplier_comp (continuous_const.max k.continuous)
        θ.continuous (fun x => lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
          (le_max_left _ (k x))) hV hper σ h⟩

/-- When the nonzero localizer sees only frequencies at least one half, the test
evaluates everywhere to the localized multiplier at the original frequency. -/
theorem continuousCenteredHillCovarianceTest_apply {X : Type*} [TopologicalSpace X]
    (φ k θ : C(X, ℝ)) {V : ℝ → ℝ} (hV : Continuous V)
    (hper : Function.Periodic V Real.pi) (σ h : ℝ)
    (hk : ∀ x, φ x ≠ 0 → 1 / 2 ≤ k x) (x : X) :
    continuousCenteredHillCovarianceTest φ k θ hV hper σ h x =
      φ x • Complex.ofRealHom.mapMatrix (centeredHillCovarianceMultiplier hV (k x) σ h (θ x)) := by
  change φ x • Complex.ofRealHom.mapMatrix
    (centeredHillCovarianceMultiplier hV (max (1 / 2) (k x)) σ h (θ x)) = _
  by_cases hx : φ x = 0
  · simp only [hx, zero_smul]
  · rw [max_eq_right (hk x hx)]

/-- A vanishing continuous pairing with the actual centered Hill multiplier
eliminates the localized position, current, and trace. The quantitative transfer
bounds are required only at frequencies where the localizer is nonzero. -/
theorem continuous_covariance_pairings_eq_zero_of_centered_hill_gap
    {X : Type*} [TopologicalSpace X] (Λ : C(X, Matrix (Fin 2) (Fin 2) ℂ) →ₗ[ℝ] ℝ)
    (hpos : ∀ F, (∀ x, (F x).IsHermitian ∧ ∀ z, 0 ≤ covarianceQuadratic (F x) z) → 0 ≤ Λ F)
    {φ : C(X, ℝ)} (hφ : ∀ x, 0 ≤ φ x) (k θ : C(X, ℝ))
    {V : ℝ → ℝ} (hV : Continuous V) (hper : Function.Periodic V Real.pi)
    {σ h C : ℝ} (hC : ∀ t, |V t| ≤ C) (hσ : σ ^ 2 = 1) (hh : 0 < h) (hsmall : h ≤ 1 / 10)
    (hk : ∀ x, φ x ≠ 0 → 1 / 2 ≤ k x)
    (hgap : ∀ x, φ x ≠ 0 →
      let M := normalizedHillTransfer (k x) hV (-(Real.pi / 2)) (Real.pi / 2)
      ∀ y : Fin 2 → ℝ,
        h / 2 * (y 0 ^ 2 + y 1 ^ 2) ≤ y ⬝ᵥ (gapForm σ M *ᵥ y) ∧
        (y 0 ^ 2 + y 1 ^ 2) / 4 ≤ (M *ᵥ y) 0 ^ 2 + (M *ᵥ y) 1 ^ 2 ∧
        (M *ᵥ y) 0 ^ 2 + (M *ᵥ y) 1 ^ 2 ≤ 4 * (y 0 ^ 2 + y 1 ^ 2))
    (hzero : Λ (continuousCenteredHillCovarianceTest φ k θ hV hper σ h) = 0) :
    Λ (continuousCovarianceTest φ (Matrix.diagonal ![1, 0])) = 0 ∧
    Λ (continuousCovarianceTest φ hillCurrentMatrix) = 0 ∧
    Λ (continuousCovarianceTest φ 1) = 0 := by
  unfold continuousCenteredHillCovarianceTest at hzero
  refine continuous_covariance_pairings_eq_zero_of_coercive Λ hpos hφ ?_
    (h := (1 / (160 * Real.exp (4 * Real.pi * C))) * h) (by positivity) ?_ hzero
  · intro x hx
    change (centeredHillCovarianceMultiplier hV (max (1 / 2) (k x)) σ h (θ x)).IsSymm
    rw [max_eq_right (hk x hx)]
    exact isSymm_centeredHillCovarianceMultiplier hV hper
      (((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hk x hx)).ne')
  · intro x hx y
    change _ ≤ y ⬝ᵥ (centeredHillCovarianceMultiplier hV (max (1 / 2) (k x)) σ h (θ x) *ᵥ y)
    rw [max_eq_right (hk x hx)]
    have hbound := (centered_periodic_hill_form_bounds hV hper (hk x hx) hC hσ hh hsmall
      (hgap x hx)).2 (θ x) y
    simpa only [centeredHillCovarianceMultiplier, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two] using hbound

end NLW
