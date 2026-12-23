module

public import NLW.Acoustic.PhaseGraphInverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # The physical inverse-phase tensor

The spatial indices refer to an orthonormal frame for the hyperbolic metric at one point. The time
component is in the direction `∂_τ`. Spatial second jets are covariant Hessian entries in that
frame.
-/

public section

open scoped BigOperators Interval
open Set

namespace NLW

/-- First jets, with the time derivative followed by the spatial components. -/
abbrev SeedFirstJet (n : ℕ) := ℝ × (Fin n → ℝ)

/-- The spatial, mixed, and temporal blocks of a symmetric spacetime second jet.
The same block representation is used for the inverse phase tensor. -/
abbrev SeedHessianJet (n : ℕ) := (Fin n → Fin n → ℝ) × (Fin n → ℝ) × ℝ

variable {n : ℕ}

/-- The slope `w` of the graph in the phase parameter. -/
@[expose] noncomputable def seedSlope (p : SeedFirstJet n) : ℝ := 1 + p.1

/-- The spacelike factor `W` in physical orthonormal coordinates. -/
@[expose] noncomputable def seedSpacelike (p : SeedFirstJet n) : ℝ :=
  1 - ∑ i, p.2 i ^ 2

/-- The graph slope in the same convention as the graph inverse used for the
Cartesian wave operator. The spatial components are immaterial for this equality. -/
theorem seedSlope_eq_phaseGraphSlope {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (α : ℝ) (G : ℝ × E → ℝ) (z : ℝ × E) (v : Fin n → ℝ) :
    seedSlope (α * fderiv ℝ G z (1, 0), v) = phaseGraphSlope α G z := by
  rw [seedSlope, phaseGraphSlope]

/-- Inverse phase tensor at zero damping, as in the physical-coordinate
formula of the seed construction. The mixed block represents both orders. -/
@[expose] noncomputable def seedTensor (α : ℝ) (p : SeedFirstJet n) : SeedHessianJet n :=
  (fun i j => (if i = j then 1 else 0) -
      (2 * α * (p.2 i * p.2 j)) / seedSpacelike p,
    fun i => -(1 + 2 * α) * p.2 i / seedSlope p,
    -(1 + 2 * α) * seedSpacelike p / seedSlope p ^ 2)

/-- Tensor contraction with a physical Hessian, counting the mixed block twice. -/
@[expose] noncomputable def seedContract (H : SeedHessianJet n) : SeedHessianJet n →L[ℝ] ℝ :=
  let S := ContinuousLinearMap.fst ℝ (Fin n → Fin n → ℝ) ((Fin n → ℝ) × ℝ)
  let M := ContinuousLinearMap.snd ℝ (Fin n → Fin n → ℝ) ((Fin n → ℝ) × ℝ)
  (∑ i, ∑ j, H.1 i j • ((ContinuousLinearMap.proj j).comp
    ((ContinuousLinearMap.proj i).comp S))) +
  (∑ i, (2 * H.2.1 i) • ((ContinuousLinearMap.proj i).comp
    ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) ℝ).comp M))) +
  H.2.2 • ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) ℝ).comp M)

/-- Coordinate expansion of the tensor contraction. -/
theorem seedContract_apply (H M : SeedHessianJet n) :
    seedContract H M = (∑ i, ∑ j, H.1 i j * M.1 i j) +
      (∑ i, (2 * H.2.1 i) * M.2.1 i) + H.2.2 * M.2.2 := by
  simp [seedContract]

/-- The inverse phase residual at zero damping, evaluated on first and second jets. -/
@[expose] noncomputable def seedResidual (α : ℝ) (p : SeedFirstJet n)
    (H : SeedHessianJet n) : ℝ :=
  seedContract H (seedTensor α p) - 2 * (1 - α)

/-- Explicit derivative of the spacelike factor on a first-jet increment. -/
@[expose] noncomputable def seedSpacelikeVariation (p v : SeedFirstJet n) : ℝ :=
  -(∑ i, 2 * p.2 i * v.2 i)

/-- Explicit first variation of the three physical tensor blocks. -/
@[expose] noncomputable def seedTensorVariation (α : ℝ) (p v : SeedFirstJet n) :
    SeedHessianJet n :=
  let w := seedSlope p
  let W := seedSpacelike p
  let dW := seedSpacelikeVariation p v
  let k := 1 + 2 * α
  (fun i j => -(2 * α) *
      ((v.2 i * p.2 j + p.2 i * v.2 j) * W - p.2 i * p.2 j * dW) / W ^ 2,
    fun i => -k * (v.2 i * w - p.2 i * v.1) / w ^ 2,
    -k * (dW * w ^ 2 - W * (2 * w * v.1)) / (w ^ 2) ^ 2)

/-- The contracted residual in the trace, log-gradient, and time-quotient
form of the physical inverse phase equation at zero damping. The spacelike
variations use the spatial and temporal rows of the covariant second jet. -/
theorem seedResidual_eq_inverse (α : ℝ) (p : SeedFirstJet n) (H : SeedHessianJet n)
    (hw : seedSlope p ≠ 0) :
    seedResidual α p H =
      (∑ i, H.1 i i) +
      α * (∑ i, p.2 i * (seedSpacelikeVariation p (H.2.1 i, H.1 i) / seedSpacelike p)) +
      (1 + 2 * α) * ((seedSpacelikeVariation p (H.2.2, H.2.1) * seedSlope p -
        seedSpacelike p * H.2.2) / seedSlope p ^ 2) - 2 * (1 - α) := by
  have hrow (i : Fin n) :
      (∑ j, H.1 i j * ((if i = j then 1 else 0) -
        2 * α * (p.2 i * p.2 j) / seedSpacelike p)) =
        H.1 i i + α * (p.2 i *
          (seedSpacelikeVariation p (H.2.1 i, H.1 i) / seedSpacelike p)) := by
    have htrace : (∑ j, H.1 i j * (if i = j then (1 : ℝ) else 0)) = H.1 i i := by
      simp [mul_ite]
    simp only [mul_sub, Finset.sum_sub_distrib, htrace, seedSpacelikeVariation, div_eq_mul_inv,
      neg_mul, mul_neg, ← sub_eq_add_neg]
    congr 1
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hmix :
      (∑ i, (2 * H.2.1 i) * (-(1 + 2 * α) * p.2 i / seedSlope p)) =
        (1 + 2 * α) * seedSpacelikeVariation p (H.2.2, H.2.1) / seedSlope p := by
    simp only [seedSpacelikeVariation, div_eq_mul_inv, mul_neg, Finset.sum_mul,
      Finset.mul_sum, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have htime :
      (∑ i, (2 * H.2.1 i) * (-(1 + 2 * α) * p.2 i / seedSlope p)) +
        H.2.2 * (-(1 + 2 * α) * seedSpacelike p / seedSlope p ^ 2) =
      (1 + 2 * α) * ((seedSpacelikeVariation p (H.2.2, H.2.1) * seedSlope p -
        seedSpacelike p * H.2.2) / seedSlope p ^ 2) := by
    rw [hmix]
    field_simp [hw]
    ring
  simp only [seedResidual, seedContract_apply, seedTensor, hrow, Finset.sum_add_distrib,
    ← Finset.mul_sum, add_assoc, htime]

private theorem seedContract_add_hessian (H K M : SeedHessianJet n) :
    seedContract (H + K) M = seedContract H M + seedContract K M := by
  simp only [seedContract_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, mul_add,
    Finset.sum_add_distrib]
  ring

private theorem seedContract_smul_hessian (c : ℝ) (H M : SeedHessianJet n) :
    seedContract (c • H) M = c * seedContract H M := by
  rw [seedContract_apply, seedContract_apply]
  change (∑ i, ∑ j, (c * H.1 i j) * M.1 i j) +
    (∑ i, (2 * (c * H.2.1 i)) * M.2.1 i) + (c * H.2.2) * M.2.2 = _
  simp only [mul_left_comm 2 c, mul_assoc, ← Finset.mul_sum, mul_add]

private theorem hasDerivAt_seed_spacelike {p : ℝ → SeedFirstJet n}
    {v : SeedFirstJet n} {t : ℝ} (hp : HasDerivAt p v t) :
    HasDerivAt (fun s => seedSpacelike (p s)) (seedSpacelikeVariation (p t) v) t := by
  have h (i : Fin n) : HasDerivAt (fun s => (p s).2 i) (v.2 i) t :=
    ((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ))).hasFDerivAt.comp_hasDerivAt t hp
  have hs : HasDerivAt (fun s => ∑ i, (p s).2 i ^ 2) (∑ i, 2 * (p t).2 i * v.2 i) t := by
    apply HasDerivAt.fun_sum
    intro i _
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using (h i).fun_pow 2
  exact hs.const_sub 1

/-- The three explicit tensor blocks differentiate along any differentiable
first-jet curve on which the two denominators are nonzero at the point. -/
theorem hasDerivAt_seedTensor {α t : ℝ} {p : ℝ → SeedFirstJet n}
    {v : SeedFirstJet n} (hp : HasDerivAt p v t)
    (hW : seedSpacelike (p t) ≠ 0) (hw : seedSlope (p t) ≠ 0) :
    HasDerivAt (fun s => seedTensor α (p s)) (seedTensorVariation α (p t) v) t := by
  have h (i : Fin n) : HasDerivAt (fun s => (p s).2 i) (v.2 i) t :=
    ((ContinuousLinearMap.proj i).comp
      (ContinuousLinearMap.snd ℝ ℝ (Fin n → ℝ))).hasFDerivAt.comp_hasDerivAt t hp
  have ha : HasDerivAt (fun s => (p s).1) v.1 t :=
    (ContinuousLinearMap.fst ℝ ℝ (Fin n → ℝ)).hasFDerivAt.comp_hasDerivAt t hp
  have hSlope : HasDerivAt (fun s => seedSlope (p s)) v.1 t := ha.const_add 1
  have hSpace := hasDerivAt_seed_spacelike hp
  have hSS (i j : Fin n) :
      HasDerivAt (fun s => (seedTensor α (p s)).1 i j)
        ((seedTensorVariation α (p t) v).1 i j) t := by
    have he := (((h i).mul (h j)).const_mul (2 * α)).fun_div hSpace hW
    convert he.const_sub (if i = j then (1 : ℝ) else 0) using 1
    · rfl
    · simp only [seedTensorVariation, Pi.mul_apply]
      ring
  have hAS (i : Fin n) :
      HasDerivAt (fun s => (seedTensor α (p s)).2.1 i)
        ((seedTensorVariation α (p t) v).2.1 i) t := by
    have he := ((h i).const_mul (-(1 + 2 * α))).fun_div hSlope hw
    convert he using 1
    · rfl
    · simp only [seedTensorVariation]
      ring
  have hAA : HasDerivAt (fun s => (seedTensor α (p s)).2.2)
      ((seedTensorVariation α (p t) v).2.2) t := by
    have he := (hSpace.const_mul (-(1 + 2 * α))).fun_div (hSlope.fun_pow 2)
      (pow_ne_zero 2 hw)
    convert he using 1
    · rfl
    · simp only [seedTensorVariation, Nat.cast_ofNat, Nat.reduceSub, pow_one]
      ring
  exact (hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 (hSS i)).prodMk
    ((hasDerivAt_pi.2 hAS).prodMk hAA)

private theorem hasDerivAt_seed_affine (p v : SeedFirstJet n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => p + s • v) v t := by
  simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add p

/-- The Fréchet derivative of the physical tensor, evaluated on a first-jet variation. -/
theorem fderiv_seedTensor_apply {α : ℝ} {p : SeedFirstJet n}
    (hW : seedSpacelike p ≠ 0) (hw : seedSlope p ≠ 0) (v : SeedFirstJet n) :
    fderiv ℝ (seedTensor α) p v = seedTensorVariation α p v := by
  have hd : DifferentiableAt ℝ (seedTensor α) p := by
    have dW : DifferentiableAt ℝ seedSpacelike p := by
      unfold seedSpacelike
      fun_prop
    have dw : DifferentiableAt ℝ seedSlope p := by
      unfold seedSlope
      fun_prop
    unfold seedTensor
    apply DifferentiableAt.prodMk
    · apply differentiableAt_pi.2
      intro i
      apply differentiableAt_pi.2
      intro j
      fun_prop (disch := assumption)
    · apply DifferentiableAt.prodMk
      · apply differentiableAt_pi.2
        intro i
        fun_prop (disch := assumption)
      · have hw₂ : seedSlope p ^ 2 ≠ 0 := pow_ne_zero 2 hw
        fun_prop (disch := assumption)
  have h₀ : HasDerivAt (fun t : ℝ => p + t • v) v 0 := hasDerivAt_seed_affine p v 0
  have hp₀ : p + (0 : ℝ) • v = p := by rw [zero_smul, add_zero]
  have hbase : HasFDerivAt (seedTensor α) (fderiv ℝ (seedTensor α) p) (p + (0 : ℝ) • v) :=
    hp₀.symm ▸ hd.hasFDerivAt
  have h₁ := hbase.comp_hasDerivAt 0 h₀
  have h₂ := hasDerivAt_seedTensor (α := α) h₀ (hp₀.symm ▸ hW) (hp₀.symm ▸ hw)
  rw [hp₀] at h₂
  have h₁' : HasDerivAt (fun t : ℝ => seedTensor α (p + t • v))
      (fderiv ℝ (seedTensor α) p v) 0 := by
    simpa only [Function.comp_def, hp₀] using h₁
  exact h₁'.unique h₂

/-- A trial first jet runs along the segment with velocity `c • v`, which is used with `c = α * ε /
2`. In (6.1) the factor is `α ε`, for a function which is half as large. -/
@[expose] def seedJetSegment (p v : SeedFirstJet n) (c t : ℝ) : SeedFirstJet n :=
  p + t • (c • v)

/-- The physical trial operator applies the endpoint tensor to the new
Hessian direction and averages its first variation against the old Hessian. -/
@[expose] noncomputable def seedTrialOperator (α c : ℝ) (p v q : SeedFirstJet n)
    (H K : SeedHessianJet n) : ℝ :=
  seedContract K (seedTensor α (seedJetSegment p v c 1)) +
    ∫ t in (0 : ℝ)..1, seedContract H (seedTensorVariation α (seedJetSegment p v c t) q)

private theorem continuousOn_seed_tensor_variation {α c : ℝ}
    {p v : SeedFirstJet n} (q : SeedFirstJet n) {s : Set ℝ}
    (hW : ∀ t ∈ s, seedSpacelike (seedJetSegment p v c t) ≠ 0)
    (hw : ∀ t ∈ s, seedSlope (seedJetSegment p v c t) ≠ 0) :
    ContinuousOn (fun t => seedTensorVariation α (seedJetSegment p v c t) q) s := by
  intro t ht
  apply ContinuousAt.continuousWithinAt
  have hp : Continuous (seedJetSegment p v c) := by
    unfold seedJetSegment
    fun_prop
  have hWd : Continuous (fun t => seedSpacelike (seedJetSegment p v c t)) := by
    unfold seedSpacelike
    fun_prop
  have hwd : Continuous (fun t => seedSlope (seedJetSegment p v c t)) := by
    unfold seedSlope
    fun_prop
  have hdW : Continuous (fun t => seedSpacelikeVariation (seedJetSegment p v c t) q) := by
    unfold seedSpacelikeVariation
    fun_prop
  have hW₂ := pow_ne_zero 2 (hW t ht)
  have hw₂ := pow_ne_zero 2 (hw t ht)
  have hw₄ := pow_ne_zero 2 hw₂
  unfold seedTensorVariation
  apply ContinuousAt.prodMk
  · apply continuousAt_pi.2
    intro i
    apply continuousAt_pi.2
    intro j
    fun_prop (disch := assumption)
  · apply ContinuousAt.prodMk
    · apply continuousAt_pi.2
      intro i
      fun_prop (disch := assumption)
    · fun_prop (disch := assumption)

/-- FTC for the physical tensor along the trial first-jet segment, with the
first-jet normalization factored out of the integral. -/
theorem seed_tensor_segment_sub {α c : ℝ} {p v : SeedFirstJet n}
    (H : SeedHessianJet n)
    (hW : ∀ t ∈ Icc (0 : ℝ) 1, seedSpacelike (seedJetSegment p v c t) ≠ 0)
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, seedSlope (seedJetSegment p v c t) ≠ 0) :
    seedContract H (seedTensor α (seedJetSegment p v c 1)) -
      seedContract H (seedTensor α p) =
      c * ∫ t in (0 : ℝ)..1,
        seedContract H (seedTensorVariation α (seedJetSegment p v c t) v) := by
  have hderiv (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun s => seedContract H (seedTensor α (seedJetSegment p v c s)))
        (c * seedContract H (seedTensorVariation α (seedJetSegment p v c t) v)) t := by
    have hp : HasDerivAt (seedJetSegment p v c) (c • v) t :=
      hasDerivAt_seed_affine p (c • v) t
    have h := (seedContract H).hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_seedTensor (α := α) hp (hW t ht) (hw t ht))
    rw [← fderiv_seedTensor_apply (hW t ht) (hw t ht), map_smul,
      fderiv_seedTensor_apply (hW t ht) (hw t ht), map_smul, smul_eq_mul] at h
    exact h
  have hcont : ContinuousOn (fun t => c *
      seedContract H (seedTensorVariation α (seedJetSegment p v c t) v)) (Icc 0 1) :=
    continuousOn_const.mul ((seedContract H).continuous.comp_continuousOn
      (continuousOn_seed_tensor_variation v hW hw))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (show ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt
      (fun s => seedContract H (seedTensor α (seedJetSegment p v c s)))
      (c * seedContract H (seedTensorVariation α (seedJetSegment p v c t) v)) t by
        rw [uIcc_of_le zero_le_one]
        exact hderiv)
    (hcont.intervalIntegrable_of_Icc zero_le_one)
  have hzero : seedJetSegment p v c 0 = p := by
    simp only [seedJetSegment, zero_smul, add_zero]
  rw [intervalIntegral.integral_const_mul, hzero] at hftc
  exact hftc.symm

/-- The exact normalized difference of the physical inverse phase residual
equals the trial operator when the trial first jet is the first jet of the
correction and the new Hessian is the old Hessian plus the scaled correction. -/
theorem seed_normalized_difference {α c : ℝ} {p v : SeedFirstJet n}
    (H K : SeedHessianJet n) (hc : c ≠ 0)
    (hW : ∀ t ∈ Icc (0 : ℝ) 1, seedSpacelike (seedJetSegment p v c t) ≠ 0)
    (hw : ∀ t ∈ Icc (0 : ℝ) 1, seedSlope (seedJetSegment p v c t) ≠ 0) :
    (seedResidual α (seedJetSegment p v c 1) (H + c • K) - seedResidual α p H) / c =
      seedTrialOperator α c p v v H K := by
  apply (div_eq_iff hc).2
  unfold seedResidual seedTrialOperator
  rw [seedContract_add_hessian, seedContract_smul_hessian]
  rw [show ∀ x y z b : ℝ, x + y - b - (z - b) = (x - z) + y from
    fun x y z b => by ring, seed_tensor_segment_sub H hW hw]
  ring

end NLW
