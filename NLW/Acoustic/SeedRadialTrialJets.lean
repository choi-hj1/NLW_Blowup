module

public import NLW.Acoustic.SeedSegment
public import NLW.Acoustic.PolynomialJets

import NLW.Acoustic.AcousticEndpointLinearization
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Center-side coefficients of the physical seed trial operator -/

public section

open Set
open scoped BigOperators ContDiff Interval

namespace NLW

variable {n : ℕ}

/-- Spatial coordinates of the segment in any regular orthonormal frame. -/
theorem seed_jet_segment_space (p v : SeedFirstJet n) (c t : ℝ) (i : Fin n) :
    (seedJetSegment p v c t).2 i = p.2 i + (t * c) * v.2 i := by
  change p.2 i + t * (c * v.2 i) = _
  rw [mul_assoc]

/-- The normalized gap uses the paired ratio `α / W_b`, in a regular
orthonormal frame as well as in a radial frame. -/
theorem seed_normalized_gap (p v : SeedFirstJet n) (α ε t : ℝ)
    (hb : seedSpacelike p ≠ 0) :
    seedSpacelike (seedJetSegment p v (α * ε / 2) t) / seedSpacelike p =
    1 - (t * ε / 2 * (α / seedSpacelike p)) *
      ∑ i, v.2 i * (2 * p.2 i + (t * (α * ε / 2)) * v.2 i) := by
  apply (div_eq_iff hb).2
  rw [show (1 - _) * seedSpacelike p =
      seedSpacelike p - (t * (α * ε / 2)) *
        ∑ i, v.2 i * (2 * p.2 i + (t * (α * ε / 2)) * v.2 i) by
    field_simp [hb]
  ]
  simp only [seedSpacelike, seed_jet_segment_space, Finset.mul_sum]
  rw [sub_sub, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Physical segment margins in the normalized spatial denominator and
the original time denominator. -/
theorem seed_normalized_gap_lower_bounds {p v : SeedFirstJet n} {α ε B κ w₀ t : ℝ}
    (hα : 0 < α) (hε : 0 < ε) (hB : 0 ≤ B) (hκ : 0 < κ)
    (hw : w₀ ≤ seedSlope p) (hW : κ * α ≤ seedSpacelike p)
    (htime : |v.1| ≤ B) (hspace : ∑ i, v.2 i ^ 2 ≤ B ^ 2)
    (hsmall : ε * B ≤ κ / 3) (hbudget : α * ε * B ≤ min w₀ 2)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    w₀ / 2 ≤ seedSlope (seedJetSegment p v (α * ε / 2) t) ∧
      1 / 2 ≤ seedSpacelike (seedJetSegment p v (α * ε / 2) t) / seedSpacelike p := by
  obtain ⟨ht', hs⟩ :=
    seed_segment_lower_bounds_of_radial hα hε hB hκ hw hW htime hspace hsmall hbudget ht
  exact ⟨ht', (le_div_iff₀ ((mul_pos hκ hα).trans_le hW)).2 (by linarith only [hs])⟩

/-- Radial contraction with both occurrences of the gap paired to a
profile numerator. The tangential part retains one extra power of `α`. -/
theorem seed_radial_contraction_normalized {p v : SeedFirstJet (n + 1)}
    {α ε t vξ tangential : ℝ} (hrad : ∀ i : Fin n, p.2 i.succ = 0) :
    let x := seedJetSegment p v (α * ε / 2) t
    seedContract (seedRadialHessian vξ tangential)
      (fun i j => x.2 i * x.2 j, 0, 0) / seedSpacelike p =
      (vξ / seedSpacelike p) * (p.2 0 + (t * (α * ε / 2)) * v.2 0) ^ 2 +
        (α / seedSpacelike p) * (α * tangential) *
          ((t * ε / 2) ^ 2 * ∑ i : Fin n, v.2 i.succ ^ 2) := by
  dsimp only
  rw [seed_radial_contraction_div_spacelike hrad]
  ring

/-- Normalize the spatial variation after contracting with the fixed
Hessian. Only the normalized gap is inverted. -/
theorem seed_contracted_variation_normalized (α b : ℝ) (x q : SeedFirstJet n)
    (H : SeedHessianJet n) (hb : b ≠ 0) (hW : seedSpacelike x ≠ 0) :
    seedContract H (seedTensorVariation α x q) =
      -(2 * (α / b)) *
        ((∑ i, ∑ j, H.1 i j * (q.2 i * x.2 j + x.2 i * q.2 j)) /
          (seedSpacelike x / b) -
          (seedContract H (fun i j => x.2 i * x.2 j, 0, 0) / b) *
            seedSpacelikeVariation x q / (seedSpacelike x / b) ^ 2) +
      (∑ i, (2 * H.2.1 i) * (seedTensorVariation α x q).2.1 i) +
        H.2.2 * (seedTensorVariation α x q).2.2 := by
  rw [seedContract_apply H (seedTensorVariation α x q),
    seedContract_apply H (fun i j => x.2 i * x.2 j, 0, 0)]
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  congr 1
  congr 1
  simp only [seedTensorVariation, div_eq_mul_inv, mul_inv, inv_inv, ← inv_pow,
    Finset.sum_mul]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  field_simp [hb, hW]

/-- At zero trial, the endpoint stays at the base and the averaged
coefficient is the first variation at that base. -/
theorem seed_trial_operator_zero (α c : ℝ) (p q : SeedFirstJet n)
    (H K : SeedHessianJet n) :
    seedTrialOperator α c p 0 q H K =
      seedContract K (seedTensor α p) + seedContract H (seedTensorVariation α p q) := by
  simp [seedTrialOperator, seedJetSegment]

/-- The zero-trial operator is the derivative of the scaled residual
difference at the radial jet, in an arbitrary first and second jet direction. -/
theorem hasDerivAt_seed_normalized_difference_zero {α ε : ℝ}
    {p : SeedFirstJet n} (q : SeedFirstJet n) (H K : SeedHessianJet n)
    (hc : α * ε / 2 ≠ 0) (hW : seedSpacelike p ≠ 0) (hw : seedSlope p ≠ 0) :
    HasDerivAt (fun s : ℝ =>
      (seedResidual α (seedJetSegment p (s • q) (α * ε / 2) 1)
        (H + (α * ε / 2) • (s • K)) - seedResidual α p H) / (α * ε / 2))
      (seedTrialOperator α (α * ε / 2) p 0 q H K) 0 := by
  rw [seed_trial_operator_zero]
  let c := α * ε / 2
  have hp : HasDerivAt (fun s : ℝ => p + s • q) q 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const q).const_add p
  have hH : HasDerivAt (fun s : ℝ => H + s • K) K 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const K).const_add H
  have h := hasDerivAt_acousticInteriorResidual (α := α) (δ := 0) hp hH
    (by simpa only [zero_smul, add_zero] using hW)
    (by simpa only [zero_smul, add_zero] using hw)
  simp only [acousticInteriorResidual, acousticInteriorVariation, mul_zero, zero_mul, add_zero,
    zero_smul] at h
  have hsc : HasDerivAt (fun s : ℝ => c * s) c 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul c
  have h₀ : HasDerivAt (fun s : ℝ => seedResidual α (p + s • q) (H + s • K))
      (seedContract K (seedTensor α p) + seedContract H (seedTensorVariation α p q)) (c * 0) := by
    simpa only [mul_zero] using h
  have h' := ((h₀.comp (0 : ℝ) hsc).sub_const
    (seedResidual α p H)).div_const c
  convert h' using 1
  · ext s
    simp only [Function.comp_apply, seedJetSegment, one_smul, mul_smul]
    rfl
  · exact (mul_div_cancel_right₀ _ hc).symm

section JetAlgebra

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U S : Set E} {P : E → ℝ}

private theorem seed_jets_congr {f g : E → ℝ} (hf : polynomial_jets U S P f)
    (heq : EqOn f g U) (hU : IsOpen U) (hSU : S ⊆ U) :
    polynomial_jets U S P g := by
  refine ⟨hf.contDiffOn.congr (fun x hx => (heq hx).symm), fun m => ?_⟩
  obtain ⟨C, N, hC, h⟩ := hf.bound m
  refine ⟨C, N, hC, fun x hx => ?_⟩
  have he : f =ᶠ[nhds x] g :=
    Filter.mem_of_superset (hU.mem_nhds (hSU hx)) fun y hy => heq hy
  have hd := (he.iteratedFDeriv (𝕜 := ℝ) m).eq_of_nhds
  change ‖iteratedFDeriv ℝ m g x‖ ≤ _
  rw [← hd]
  exact h x hx

private theorem seed_jets_sum {ι : Type*} (s : Finset ι) {f : ι → E → ℝ}
    (h : ∀ i ∈ s, polynomial_jets U S P (f i))
    (hU : IsOpen U) (hSU : S ⊆ U) (hP : ∀ x ∈ S, 1 ≤ P x) :
    polynomial_jets U S P (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using
      (polynomial_jets.const (U := U) (S := S) (B := P) (0 : ℝ))
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (h a (Finset.mem_insert_self a s)).add
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi)) hU hSU hP

private theorem seed_jets_inv_of_lower {f b : E → ℝ} (hf : polynomial_jets U S P f)
    (hne : ∀ x ∈ U, f x ≠ 0) (hb : polynomial_bound S P b)
    (hle : ∀ x ∈ S, 0 < f x ∧ 1 ≤ b x * f x)
    (hU : IsOpen U) (hSU : S ⊆ U) (hP : ∀ x ∈ S, 1 ≤ P x) :
    polynomial_jets U S P (fun x => (f x)⁻¹) := by
  obtain ⟨C, N, hC, h⟩ := hb
  refine hf.inv hne ⟨C, N, hC, fun x hx => ?_⟩ hU hSU hP
  obtain ⟨hp, hle'⟩ := hle x hx
  change |(f x)⁻¹| ≤ _
  rw [abs_of_pos (inv_pos.mpr hp), ← one_div]
  exact ((div_le_iff₀ hp).2 hle').trans (h x hx)

end JetAlgebra

local macro "seed_jet_algebra " hU:ident hSU:ident hP:ident : tactic =>
  `(tactic| first
    | assumption
    | (apply polynomial_jets.const)
    | (apply seed_jets_sum Finset.univ <;>
        first | exact $hU | exact $hSU | exact $hP | intro _ _ | skip)
    | (apply polynomial_jets.add <;> first | exact $hU | exact $hSU | exact $hP | skip)
    | (apply polynomial_jets.sub <;> first | exact $hU | exact $hSU | exact $hP | skip)
    | (apply polynomial_jets.mul <;> first | exact $hU | exact $hSU | exact $hP | skip)
    | (apply polynomial_jets.pow <;> first | exact $hU | exact $hSU | exact $hP | skip)
    | (apply polynomial_jets.neg))

section PolynomialJets

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U S : Set E} {P : E → ℝ}

variable (hU : IsOpen U) (hSU : S ⊆ U) (hP : ∀ x ∈ S, 1 ≤ P x)

include hU hSU hP

/-- Polynomial jet bounds for the normalized denominator and its reciprocal.
The input gap ratio is `α / W_b`, so no bound on the reciprocal of the
unscaled base gap enters the away-from-axis estimate. -/
theorem polynomial_jets_seed_normalized_gap
    {α ε t : E → ℝ} {p v : E → SeedFirstJet n}
    (hα : polynomial_jets U S P α) (hε : polynomial_jets U S P ε)
    (ht : polynomial_jets U S P t)
    (hp : ∀ i, polynomial_jets U S P (fun z => (p z).2 i))
    (hv : ∀ i, polynomial_jets U S P (fun z => (v z).2 i))
    (hA : polynomial_jets U S P (fun z => α z / seedSpacelike (p z)))
    (hb : ∀ z ∈ U, seedSpacelike (p z) ≠ 0)
    (hd : ∀ z ∈ U,
      seedSpacelike (seedJetSegment (p z) (v z) (α z * ε z / 2) (t z)) ≠ 0)
    (hhalf : ∀ z ∈ S, (1 : ℝ) / 2 ≤
      seedSpacelike (seedJetSegment (p z) (v z) (α z * ε z / 2) (t z)) / seedSpacelike (p z)) :
    let d := fun z =>
      seedSpacelike (seedJetSegment (p z) (v z) (α z * ε z / 2) (t z)) / seedSpacelike (p z)
    polynomial_jets U S P d ∧ polynomial_jets U S P (fun z => (d z)⁻¹) := by
  dsimp only
  have hj : polynomial_jets U S P (fun z =>
      1 - (t z * ε z / 2 * (α z / seedSpacelike (p z))) *
        ∑ i, (v z).2 i * (2 * (p z).2 i + (t z * (α z * ε z / 2)) * (v z).2 i)) := by
    have hhalf : ∀ f : E → ℝ, polynomial_jets U S P f →
        polynomial_jets U S P (fun z => f z / 2) := fun f hf => by
      simp only [div_eq_mul_inv]
      exact hf.mul (polynomial_jets.const _) hU hSU hP
    repeat' first | apply hp | apply hv | apply hhalf | seed_jet_algebra hU hSU hP
  have hgap := seed_jets_congr hj
    (fun z hz => (seed_normalized_gap (p z) (v z) (α z) (ε z) (t z) (hb z hz)).symm) hU hSU
  refine ⟨hgap, seed_jets_inv_of_lower hgap
    (fun z hz => div_ne_zero (hd z hz) (hb z hz))
    (polynomial_bound.of_le hP 2 0 (fun z _ => by rw [pow_zero, mul_one]))
    (fun z hz => ⟨by linarith only [hhalf z hz], by linarith only [hhalf z hz]⟩)
    hU hSU hP⟩

/-- The normalized radial Hessian contraction has polynomial jets from the
radial ratio and the paired gap ratio. -/
theorem polynomial_jets_seed_radial_contraction
    {α ε t vξ tangential : E → ℝ} {p v : E → SeedFirstJet (n + 1)}
    (hα : polynomial_jets U S P α) (hε : polynomial_jets U S P ε)
    (ht : polynomial_jets U S P t)
    (hp : polynomial_jets U S P (fun z => (p z).2 0))
    (hv : ∀ i, polynomial_jets U S P (fun z => (v z).2 i))
    (hA : polynomial_jets U S P (fun z => α z / seedSpacelike (p z)))
    (hR : polynomial_jets U S P (fun z => vξ z / seedSpacelike (p z)))
    (hT : polynomial_jets U S P tangential)
    (hrad : ∀ z ∈ U, ∀ i : Fin n, (p z).2 i.succ = 0) :
    polynomial_jets U S P (fun z =>
      let x := seedJetSegment (p z) (v z) (α z * ε z / 2) (t z)
      seedContract (seedRadialHessian (vξ z) (tangential z))
        (fun i j => x.2 i * x.2 j, 0, 0) / seedSpacelike (p z)) := by
  apply seed_jets_congr (f := fun z =>
    (vξ z / seedSpacelike (p z)) *
        ((p z).2 0 + (t z * (α z * ε z / 2)) * (v z).2 0) ^ 2 +
      (α z / seedSpacelike (p z)) * (α z * tangential z) *
        ((t z * ε z / 2) ^ 2 * ∑ i : Fin n, (v z).2 i.succ ^ 2)) _ _ hU hSU
  · have hhalf : ∀ f : E → ℝ, polynomial_jets U S P f →
        polynomial_jets U S P (fun z => f z / 2) := fun f hf => by
      simp only [div_eq_mul_inv]
      exact hf.mul (polynomial_jets.const _) hU hSU hP
    repeat' first | apply hv | apply hhalf | seed_jet_algebra hU hSU hP
  · intro z hz
    exact (seed_radial_contraction_normalized (hrad z hz)).symm


/-- The unnormalized gap is polynomial in regular frame components. -/
theorem polynomial_jets_seed_spacelike {p : E → SeedFirstJet n}
    (hp : ∀ i, polynomial_jets U S P (fun z => (p z).2 i)) :
    polynomial_jets U S P (fun z => seedSpacelike (p z)) := by
  simp only [seedSpacelike]
  repeat' first | apply hp | seed_jet_algebra hU hSU hP

/-- On a regular center chart a positive fixed lower bound gives polynomial
jets of the unscaled reciprocal in the regular frame. -/
theorem polynomial_jets_seed_cartesian_gap_inv {p : E → SeedFirstJet n} {w : ℝ}
    (hp : ∀ i, polynomial_jets U S P (fun z => (p z).2 i))
    (hw : 0 < w) (hne : ∀ z ∈ U, seedSpacelike (p z) ≠ 0)
    (hlo : ∀ z ∈ S, w ≤ seedSpacelike (p z)) :
    polynomial_jets U S P (fun z => (seedSpacelike (p z))⁻¹) := by
  refine seed_jets_inv_of_lower (polynomial_jets_seed_spacelike hU hSU hP hp) hne
    (polynomial_bound.of_le hP w⁻¹ 0 (fun z _ => by rw [pow_zero, mul_one])) ?_ hU hSU hP
  intro z hz
  refine ⟨hw.trans_le (hlo z hz), ?_⟩
  rw [← inv_mul_cancel₀ hw.ne']
  exact mul_le_mul_of_nonneg_left (hlo z hz) (inv_nonneg.mpr hw.le)

/-- The contraction divided by the base gap in a regular frame on a center
chart with a positive, fixed lower bound on the base gap. -/
theorem polynomial_jets_seed_cartesian_contraction
    {b : E → ℝ} {p : E → SeedFirstJet n} {H : E → SeedHessianJet n} {b₀ : ℝ}
    (hb₀ : 0 < b₀) (hb : polynomial_jets U S P b)
    (hbne : ∀ z ∈ U, b z ≠ 0) (hblo : ∀ z ∈ S, b₀ ≤ b z)
    (hp : ∀ i, polynomial_jets U S P (fun z => (p z).2 i))
    (hH : ∀ i j, polynomial_jets U S P (fun z => (H z).1 i j)) :
    polynomial_jets U S P (fun z =>
      seedContract (H z) (fun i j => (p z).2 i * (p z).2 j, 0, 0) / b z) := by
  have hinv := seed_jets_inv_of_lower hb hbne
    (polynomial_bound.of_le hP b₀⁻¹ 0 (fun z _ => by rw [pow_zero, mul_one]))
    (fun z hz => ⟨hb₀.trans_le (hblo z hz), by
      rw [← inv_mul_cancel₀ hb₀.ne']
      exact mul_le_mul_of_nonneg_left (hblo z hz) (inv_nonneg.mpr hb₀.le)⟩) hU hSU hP
  simp only [seedContract_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
    div_eq_mul_inv]
  repeat' first | apply hp | apply hH | seed_jet_algebra hU hSU hP

/-- Fixed-order bounds for the principal coefficient evaluated on any
Hessian test field. The formula uses the normalized reciprocal of the
spatial gap. -/
theorem polynomial_jets_seed_principal
    {α b : E → ℝ} {x : E → SeedFirstJet n} {K : E → SeedHessianJet n}
    (hα : polynomial_jets U S P α)
    (hx : ∀ i, polynomial_jets U S P (fun z => (x z).2 i))
    (hK : ∀ i j, polynomial_jets U S P (fun z => (K z).1 i j))
    (hKm : ∀ i, polynomial_jets U S P (fun z => (K z).2.1 i))
    (hKa : polynomial_jets U S P (fun z => (K z).2.2))
    (hA : polynomial_jets U S P (fun z => α z / b z))
    (hd : polynomial_jets U S P (fun z => (seedSpacelike (x z) / b z)⁻¹))
    (hw : polynomial_jets U S P (fun z => (seedSlope (x z))⁻¹))
    (hb : ∀ z ∈ U, b z ≠ 0) :
    polynomial_jets U S P (fun z => seedContract (K z) (seedTensor (α z) (x z))) := by
  have hW := polynomial_jets_seed_spacelike hU hSU hP hx
  have hnorm (z : E) (hz : z ∈ U) (i j : Fin n) :
      2 * α z * ((x z).2 i * (x z).2 j) / seedSpacelike (x z) =
      2 * (α z / b z) * ((x z).2 i * (x z).2 j) *
        (seedSpacelike (x z) / b z)⁻¹ := by
    simp only [div_eq_mul_inv, mul_inv, inv_inv]
    have hbb : (b z)⁻¹ * b z = 1 := inv_mul_cancel₀ (hb z hz)
    calc
      _ = 2 * α z * ((x z).2 i * (x z).2 j) * (seedSpacelike (x z))⁻¹ *
        ((b z)⁻¹ * b z) := by rw [hbb, mul_one]
      _ = _ := by ring
  apply seed_jets_congr (f := fun z =>
    (∑ i, ∑ j, (K z).1 i j * ((if i = j then 1 else 0) -
      2 * (α z / b z) * ((x z).2 i * (x z).2 j) * (seedSpacelike (x z) / b z)⁻¹)) +
    (∑ i, (2 * (K z).2.1 i) *
      (-(1 + 2 * α z) * (x z).2 i * (seedSlope (x z))⁻¹)) +
    (K z).2.2 * (-(1 + 2 * α z) * seedSpacelike (x z) * (seedSlope (x z))⁻¹ ^ 2)) _ _ hU hSU
  · repeat' first | apply hx | apply hK | apply hKm | seed_jet_algebra hU hSU hP
  · intro z hz
    simp only [seedContract_apply, seedTensor]
    simp_rw [hnorm z hz]
    simp only [div_eq_mul_inv, ← inv_pow]

/-- Fixed-order bounds for the integrand of the averaged coefficient.
The normalized Hessian contraction is supplied by the radial or regular
Cartesian contraction lemma. -/
theorem polynomial_jets_seed_contracted_variation
    {α b : E → ℝ} {x q : E → SeedFirstJet n} {H : E → SeedHessianJet n}
    (hα : polynomial_jets U S P α)
    (hx : ∀ i, polynomial_jets U S P (fun z => (x z).2 i))
    (hq : ∀ i, polynomial_jets U S P (fun z => (q z).2 i))
    (hqa : polynomial_jets U S P (fun z => (q z).1))
    (hH : ∀ i j, polynomial_jets U S P (fun z => (H z).1 i j))
    (hHm : ∀ i, polynomial_jets U S P (fun z => (H z).2.1 i))
    (hHa : polynomial_jets U S P (fun z => (H z).2.2))
    (hA : polynomial_jets U S P (fun z => α z / b z))
    (hJ : polynomial_jets U S P (fun z =>
      seedContract (H z) (fun i j => (x z).2 i * (x z).2 j, 0, 0) / b z))
    (hd : polynomial_jets U S P (fun z => (seedSpacelike (x z) / b z)⁻¹))
    (hw : polynomial_jets U S P (fun z => (seedSlope (x z))⁻¹))
    (hws : polynomial_jets U S P (fun z => seedSlope (x z)))
    (hb : ∀ z ∈ U, b z ≠ 0) (hWne : ∀ z ∈ U, seedSpacelike (x z) ≠ 0) :
    polynomial_jets U S P (fun z => seedContract (H z) (seedTensorVariation (α z) (x z) (q z))) := by
  have hW := polynomial_jets_seed_spacelike hU hSU hP hx
  have hV : polynomial_jets U S P (fun z => seedSpacelikeVariation (x z) (q z)) := by
    simp only [seedSpacelikeVariation]
    repeat' first | apply hx | apply hq | seed_jet_algebra hU hSU hP
  apply seed_jets_congr (f := fun z =>
    -(2 * (α z / b z)) *
      ((∑ i, ∑ j, (H z).1 i j * ((q z).2 i * (x z).2 j + (x z).2 i * (q z).2 j)) *
        (seedSpacelike (x z) / b z)⁻¹ -
        (seedContract (H z) (fun i j => (x z).2 i * (x z).2 j, 0, 0) / b z) *
          seedSpacelikeVariation (x z) (q z) * (seedSpacelike (x z) / b z)⁻¹ ^ 2) +
    (∑ i, (2 * (H z).2.1 i) * (-(1 + 2 * α z) *
      ((q z).2 i * seedSlope (x z) - (x z).2 i * (q z).1) * (seedSlope (x z))⁻¹ ^ 2)) +
    (H z).2.2 * (-(1 + 2 * α z) *
      (seedSpacelikeVariation (x z) (q z) * seedSlope (x z) ^ 2 -
        seedSpacelike (x z) * (2 * seedSlope (x z) * (q z).1)) *
          ((seedSlope (x z))⁻¹ ^ 2) ^ 2)) _ _ hU hSU
  · repeat' first | apply hx | apply hq | apply hH | apply hHm | seed_jet_algebra hU hSU hP
  · intro z hz
    dsimp only
    rw [seed_contracted_variation_normalized _ _ _ _ _ (hb z hz) (hWne z hz)]
    simp only [seedTensorVariation, div_eq_mul_inv, ← inv_pow]

end PolynomialJets


section Averaging

open MeasureTheory
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U S : Set E} {V : Set (E × ℝ)} {P : E → ℝ}

/-- Integrating a smooth scalar coefficient over the closed trial segment
preserves the polynomial bounds on its mixed jets. -/
theorem polynomial_jets_seed_segment_average {f : E × ℝ → ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hSV : U ×ˢ Icc (0 : ℝ) 1 ⊆ V)
    (hSU : S ⊆ U)
    (hf : polynomial_jets V (S ×ˢ Icc (0 : ℝ) 1) (fun z => P z.1) f) :
    polynomial_jets U S P (fun x => ∫ t in (0 : ℝ)..1, f (x, t)) := by
  let I := Icc (0 : ℝ) 1
  have hI : IsCompact I := isCompact_Icc
  have hvol : volume I ≠ ⊤ := hI.measure_lt_top.ne
  have hvolume : volume.real I = 1 := by simp [I, Measure.real, Real.volume_Icc]
  have hInt : (fun x => ∫ t in (0 : ℝ)..1, f (x, t)) =
      (fun x => ∫ t in I, f (x, t)) := by
    funext x
    rw [intervalIntegral.integral_of_le zero_le_one, integral_Icc_eq_integral_Ioc]
  rw [hInt]
  have hc : ContDiffOn ℝ ∞ (fun x => ∫ t in I, f (x, t)) U :=
    ContDiffOn.parametric_integral (f := fun x t => f (x, t)) hU hI (Subset.rfl)
      (hf.contDiffOn.mono hSV) hvol
  refine ⟨hc, fun m => ?_⟩
  obtain ⟨C, N, hC, hCN⟩ := hf.bound m
  refine ⟨C, N, hC, fun x hx => ?_⟩
  have hcont (i : ℕ) : ContinuousOn (fun z => ‖iteratedFDeriv ℝ i f z‖) V := by
    have hD := hf.contDiffOn.continuousOn_iteratedFDerivWithin
      (by simp : (i : ℕ∞ω) ≤ ∞) hV.uniqueDiffOn
    exact hD.norm.congr (fun z hz => congrArg norm (iteratedFDerivWithin_of_isOpen i hV hz).symm)
  have hcomp : IsCompact ({x} ×ˢ I) := isCompact_singleton.prod hI
  have hsub : {x} ×ˢ I ⊆ V := by
    intro z hz
    exact hSV ⟨(mem_singleton_iff.mp hz.1).symm ▸ hSU hx, hz.2⟩
  have hbdd (i : ℕ) : BddAbove ((fun z => ‖iteratedFDeriv ℝ i f z‖) '' ({x} ×ˢ I)) :=
    (hcomp.image_of_continuousOn ((hcont i).mono hsub)).bddAbove
  let M (i : ℕ) : ℝ := Classical.choose (hbdd i) + 1
  let W := V ∩ ⋂ i ∈ Finset.range (m + 1), {z | ‖iteratedFDeriv ℝ i f z‖ < M i}
  have hWO : IsOpen W := by
    have heq : W = ⋂ i ∈ Finset.range (m + 1), (V ∩ {z | ‖iteratedFDeriv ℝ i f z‖ < M i}) := by
      ext z
      simp only [W, mem_inter_iff, mem_iInter, mem_ofPred_eq, Finset.mem_range]
      exact ⟨fun h i hi => ⟨h.1, h.2 i hi⟩, fun h => ⟨(h 0 (Nat.zero_lt_succ m)).1,
        fun i hi => (h i hi).2⟩⟩
    rw [heq]
    apply isOpen_biInter_finset
    intro i _
    exact (hcont i).isOpen_inter_preimage hV isOpen_Iio
  have hWV : W ⊆ V := inter_subset_left
  have hWI : {x} ×ˢ I ⊆ W := by
    intro z hz
    refine ⟨hsub hz, ?_⟩
    simp only [mem_iInter, mem_ofPred_eq]
    intro i _
    exact (Classical.choose_spec (hbdd i) (mem_image_of_mem _ hz)).trans_lt
      (lt_add_one _)
  obtain ⟨u, v, hu, _, hxu, hiv, huv⟩ := generalized_tube_lemma isCompact_singleton hI hWO hWI
  have hx' : x ∈ u := hxu (mem_singleton x)
  have huV : u ×ˢ I ⊆ V := fun _ hz => hWV (huv ⟨hz.1, hiv hz.2⟩)
  let p := ftaylorSeriesWithin ℝ f V
  have hp : HasFTaylorSeriesUpToOn (m : ℕ∞ω) f p V := by
    have h := (hf.contDiffOn.of_le (show (m : ℕ∞ω) ≤ ∞ by simp)).ftaylorSeriesWithin
      hV.uniqueDiffOn
    exact h
  have hi := hasFTaylorSeriesUpToOn_setIntegral_of_le_const
    (F := fun y t => f (y, t)) (μ := volume) hu hI.isSeparable measurableSet_Icc hvol
    (hp.mono huV) (C := M) (fun y hy t ht i hi => by
      have hyt : (y, t) ∈ W := huv ⟨hy, hiv ht⟩
      have hh := hyt.2
      simp only [mem_iInter, mem_ofPred_eq, Finset.mem_range] at hh
      change ‖iteratedFDerivWithin ℝ i f V (y, t)‖ ≤ M i
      rw [iteratedFDerivWithin_of_isOpen _ hV (huV ⟨hy, ht⟩)]
      exact (hh i (Nat.lt_succ_of_le (by exact_mod_cast hi))).le)
  change ‖iteratedFDeriv ℝ m (fun y => ∫ t in I, f (y, t)) x‖ ≤ _
  rw [← iteratedFDerivWithin_of_isOpen _ hu hx',
    ← hi.eq_iteratedFDerivWithin_of_uniqueDiffOn le_rfl hu.uniqueDiffOn hx']
  have hmap (t : ℝ) (ht : t ∈ I) :
      ‖(p (x, t) m).compContinuousLinearMap (fun _ => ContinuousLinearMap.inl ℝ E ℝ)‖
        ≤ C * P x ^ N := by
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    have hnorm : ∏ i : Fin m, ‖(ContinuousLinearMap.inl ℝ E ℝ)‖ ≤ 1 := by
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
        (fun _ _ => ContinuousLinearMap.norm_inl_le_one ℝ E ℝ)
    change ‖iteratedFDerivWithin ℝ m f V (x, t)‖ * _ ≤ _
    rw [iteratedFDerivWithin_of_isOpen _ hV (huV ⟨hx', ht⟩)]
    calc
      _ ≤ ‖iteratedFDeriv ℝ m f (x, t)‖ * 1 :=
        mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)
      _ ≤ C * P x ^ N := by simpa only [mul_one] using hCN (x, t) ⟨hx, ht⟩
  simpa only [hvolume, mul_one] using norm_setIntegral_le_of_norm_le_const_ae hvol.lt_top
    (ae_restrict_of_forall_mem measurableSet_Icc hmap)

/-- A coefficient increment along a scalar amplitude path retains its
amplitude factor through every fixed chart-jet order. -/
theorem polynomial_jets_seed_amplitude_difference {f : E × ℝ → ℝ} {a : ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hSU : S ⊆ U)
    (hP : ∀ z ∈ S, 1 ≤ P z) (hsize : ∀ z ∈ S, ‖z‖ ≤ P z)
    (hmap : ∀ z ∈ U, ∀ t ∈ Icc (0 : ℝ) 1, (z, a * t) ∈ V)
    (hf : polynomial_jets V ((fun z : E × ℝ => (z.1, a * z.2)) '' (S ×ˢ Icc (0 : ℝ) 1))
      (fun z => P z.1) f) :
    ∃ g : E → ℝ, polynomial_jets U S P g ∧ EqOn (fun z => f (z, a) - f (z, 0))
      (fun z => a * g z) U := by
  let D := S ×ˢ Icc (0 : ℝ) 1
  let O := {z : E × ℝ | (z.1, a * z.2) ∈ V}
  let T : E × ℝ →L[ℝ] E × ℝ := (ContinuousLinearMap.fst ℝ E ℝ).prod
    (a • ContinuousLinearMap.snd ℝ E ℝ)
  let M : E × ℝ → ℝ := fun z => P z.1
  let F : E × ℝ → ℝ := fun z => fderiv ℝ f z (0, 1)
  have hO : IsOpen O := by
    change IsOpen (T ⁻¹' V)
    exact hV.preimage T.continuous
  have hOV : U ×ˢ Icc (0 : ℝ) 1 ⊆ O := fun z hz => hmap z.1 hz.1 z.2 hz.2
  have hDO : D ⊆ O := fun _ hz => hOV ⟨hSU hz.1, hz.2⟩
  have hTV : MapsTo T O V := fun _ hz => hz
  have hTD : T '' D ⊆ V := image_subset_iff.mpr (fun z hz => hTV (hDO hz))
  have hM (z : E × ℝ) (hz : z ∈ D) : 1 ≤ M z := hP z.1 hz.1
  have hTM (z : E × ℝ) (hz : z ∈ T '' D) : 1 ≤ M z := by
    obtain ⟨y, hy, rfl⟩ := hz
    exact hM y hy
  have hT : polynomial_jets O D M (fun z => T z) := by
    apply polynomial_jets.of_clm T hM
    intro z hz
    apply max_le (hsize z.1 hz.1)
    change ‖z.2‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg hz.2.1]
    exact hz.2.2.trans (hM z hz)
  have hf' : polynomial_jets V (T '' D) M f := by
    change polynomial_jets V ((fun z : E × ℝ => (z.1, a * z.2)) '' D) M f
    exact hf
  have hdf : polynomial_jets V (T '' D) M (fderiv ℝ f) := by
    refine ⟨hf'.contDiffOn.fderiv_of_isOpen hV (by simp), fun m => ?_⟩
    simpa only [norm_iteratedFDeriv_fderiv] using hf'.bound (m + 1)
  have hF := hdf.clm_comp (ContinuousLinearMap.apply ℝ ℝ (0, 1)) hV hTD hTM
  have hFT : polynomial_jets O D M (fun z => F (T z)) := by
    apply hT.comp (g := F) hF.contDiffOn hTV _ hO hV hDO hM
    intro m
    obtain ⟨C, N, hC, hb⟩ := hF.bound m
    exact ⟨C, N, hC, fun z hz => hb (T z) (mem_image_of_mem T hz)⟩
  refine ⟨fun z => ∫ t in (0 : ℝ)..1, F (T (z, t)),
    polynomial_jets_seed_segment_average hU hO hOV hSU hFT, ?_⟩
  intro z hz
  have hd (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (fun t => f (z, a * t)) (a * F (z, a * t)) t := by
    have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
    have hpa := (hf.contDiffOn.contDiffAt (hV.mem_nhds (hmap z hz t ht'))).differentiableAt
      (by simp)
    have hlin : HasDerivAt (fun t : ℝ => a * t) a t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul a
    have hprod : HasDerivAt (fun t : ℝ => (z, a * t)) ((0 : E), a) t :=
      HasDerivAt.prodMk (hasDerivAt_const t z) hlin
    have h := hpa.hasFDerivAt.comp_hasDerivAt t hprod
    have hvec : ((0 : E), a) = a • ((0 : E), (1 : ℝ)) := by simp
    simpa only [Function.comp_def, F, hvec, map_smul, smul_eq_mul] using h
  have hi : IntervalIntegrable (fun t => a * F (T (z, t))) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
    apply continuousOn_const.mul (hFT.contDiffOn.continuousOn.comp (by fun_prop) _)
    exact fun t ht => hOV ⟨hz, ht⟩
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t : ℝ => f (z, a * t)) (f' := fun t : ℝ => a * F (z, a * t)) hd hi
  rw [intervalIntegral.integral_const_mul, mul_one, mul_zero] at hFTC
  exact hFTC.symm

end Averaging


section TrialOperator

open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U S : Set E} {V : Set (E × ℝ)} {P : E → ℝ}

/-- Assemble the pointwise principal coefficient and the integrated variation
into the actual physical trial operator. Constant coordinate tests extract
individual coefficients. -/
theorem polynomial_jets_seed_trial_operator
    {α ε : E → ℝ} {p v q : E → SeedFirstJet n} {H K : E → SeedHessianJet n}
    (hU : IsOpen U) (hV : IsOpen V) (hSU : S ⊆ U) (hP : ∀ z ∈ S, 1 ≤ P z)
    (hSV : U ×ˢ Icc (0 : ℝ) 1 ⊆ V)
    (hprincipal : polynomial_jets U S P (fun z =>
      seedContract (K z) (seedTensor (α z) (seedJetSegment (p z) (v z) (α z * ε z / 2) 1))))
    (hvariation : polynomial_jets V (S ×ˢ Icc (0 : ℝ) 1) (fun z => P z.1) (fun z =>
      seedContract (H z.1) (seedTensorVariation (α z.1)
        (seedJetSegment (p z.1) (v z.1) (α z.1 * ε z.1 / 2) z.2) (q z.1)))) :
    polynomial_jets U S P (fun z =>
      seedTrialOperator (α z) (α z * ε z / 2) (p z) (v z) (q z) (H z) (K z)) :=
  hprincipal.add (polynomial_jets_seed_segment_average hU hV hSV hSU hvariation) hU hSU hP

private theorem seed_jets_at_endpoint {f : E × ℝ → ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hSU : S ⊆ U)
    (hP : ∀ z ∈ S, 1 ≤ P z) (hsize : ∀ z ∈ S, ‖z‖ ≤ P z)
    (hSV : U ×ˢ Icc (0 : ℝ) 1 ⊆ V)
    (hf : polynomial_jets V (S ×ˢ Icc (0 : ℝ) 1) (fun z => P z.1) f) :
    polynomial_jets U S P (fun z => f (z, 1)) := by
  let g : E → E × ℝ := fun z => (z, 1)
  have hg : polynomial_jets U S P g := by
    have h := (polynomial_jets.of_clm (ContinuousLinearMap.inl ℝ E ℝ) hP hsize).add
      (polynomial_jets.const (0, (1 : ℝ))) hU hSU hP
    convert h using 1
    funext z
    change (z, (1 : ℝ)) = (z, 0) + (0, 1)
    simp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one
  apply hg.comp (g := f) hf.contDiffOn (fun z hz => hSV ⟨hz, h1⟩) _ hU hV hSU hP
  intro m
  obtain ⟨C, N, hC, h⟩ := hf.bound m
  exact ⟨C, N, hC, fun z hz => h (z, 1) ⟨hz, h1⟩⟩

/-- The actual radial trial coefficients have polynomial jets in any
regular spatial and angle variables once the indicated profile and trial
components are controlled. The two spatial ratios are those of the radial
profile before trial insertion. -/
theorem polynomial_jets_seed_radial_trial_operator
    {α ε vξ tangential budget κ : E → ℝ} {p v q : E → SeedFirstJet (n + 1)}
    {K : E → SeedHessianJet (n + 1)} {w₀ : ℝ}
    (hU : IsOpen U) (hV : IsOpen V) (hSU : S ⊆ U) (hP : ∀ z ∈ S, 1 ≤ P z)
    (hsize : ∀ z ∈ S, ‖z‖ ≤ P z)
    (hSV : U ×ˢ Icc (0 : ℝ) 1 ⊆ V)
    (hα : polynomial_jets V (S ×ˢ Icc (0 : ℝ) 1) (fun z => P z.1) (fun z => α z.1))
    (hε : polynomial_jets V (S ×ˢ Icc (0 : ℝ) 1) (fun z => P z.1) (fun z => ε z.1))
    (hp : ∀ i, polynomial_jets V (S ×ˢ Icc (0 : ℝ) 1) (fun z => P z.1)
      (fun z => (p z.1).2 i))
    (hv : ∀ i, polynomial_jets V (S ×ˢ Icc (0 : ℝ) 1) (fun z => P z.1)
      (fun z => (v z.1).2 i))
    (hq : ∀ i, polynomial_jets V (S ×ˢ Icc (0 : ℝ) 1) (fun z => P z.1)
      (fun z => (q z.1).2 i))
    (hqa : polynomial_jets V (S ×ˢ Icc (0 : ℝ) 1) (fun z => P z.1) (fun z => (q z.1).1))
    (hK : ∀ i j, polynomial_jets V (S ×ˢ Icc (0 : ℝ) 1) (fun z => P z.1)
      (fun z => (K z.1).1 i j))
    (hKm : ∀ i, polynomial_jets V (S ×ˢ Icc (0 : ℝ) 1) (fun z => P z.1)
      (fun z => (K z.1).2.1 i))
    (hKa : polynomial_jets V (S ×ˢ Icc (0 : ℝ) 1) (fun z => P z.1) (fun z => (K z.1).2.2))
    (hA : polynomial_jets V (S ×ˢ Icc (0 : ℝ) 1) (fun z => P z.1)
      (fun z => α z.1 / seedSpacelike (p z.1)))
    (hR : polynomial_jets V (S ×ˢ Icc (0 : ℝ) 1) (fun z => P z.1)
      (fun z => vξ z.1 / seedSpacelike (p z.1)))
    (hL : polynomial_jets V (S ×ˢ Icc (0 : ℝ) 1) (fun z => P z.1) (fun z => vξ z.1))
    (hT : polynomial_jets V (S ×ˢ Icc (0 : ℝ) 1) (fun z => P z.1)
      (fun z => tangential z.1))
    (hrad : ∀ z ∈ V, ∀ i : Fin n, (p z.1).2 i.succ = 0)
    (hb : ∀ z ∈ V, seedSpacelike (p z.1) ≠ 0)
    (hw₀ : 0 < w₀)
    (hwn : ∀ z ∈ V, seedSlope (seedJetSegment (p z.1) (v z.1) (α z.1 * ε z.1 / 2) z.2) ≠ 0)
    (hWn : ∀ z ∈ V,
      seedSpacelike (seedJetSegment (p z.1) (v z.1) (α z.1 * ε z.1 / 2) z.2) ≠ 0)
    (hpa : polynomial_jets V (S ×ˢ Icc (0 : ℝ) 1) (fun z => P z.1) (fun z => (p z.1).1))
    (hva : polynomial_jets V (S ×ˢ Icc (0 : ℝ) 1) (fun z => P z.1) (fun z => (v z.1).1))
    (hbudget : ∀ z ∈ S,
      0 < α z ∧ 0 < ε z ∧ 0 ≤ budget z ∧ 0 < κ z ∧
      w₀ ≤ seedSlope (p z) ∧ κ z * α z ≤ seedSpacelike (p z) ∧
      |(v z).1| ≤ budget z ∧ (∑ i, (v z).2 i ^ 2) ≤ (budget z) ^ 2 ∧
      ε z * budget z ≤ κ z / 3 ∧ α z * ε z * budget z ≤ min w₀ 2) :
    polynomial_jets U S P (fun z => seedTrialOperator (α z) (α z * ε z / 2) (p z) (v z) (q z)
      (seedRadialHessian (vξ z) (tangential z)) (K z)) := by
  let D := S ×ˢ Icc (0 : ℝ) 1
  let M : E × ℝ → ℝ := fun z => P z.1
  let x : E × ℝ → SeedFirstJet (n + 1) :=
    fun z => seedJetSegment (p z.1) (v z.1) (α z.1 * ε z.1 / 2) z.2
  have hVS : D ⊆ V := fun _ hz => hSV ⟨hSU hz.1, hz.2⟩
  have hmargins (z : E × ℝ) (hz : z ∈ D) :
      w₀ / 2 ≤ seedSlope (x z) ∧ 1 / 2 ≤ seedSpacelike (x z) / seedSpacelike (p z.1) := by
    obtain ⟨ha, he, hB, hk, hw, hW, hv₁, hv₂, hs, hb'⟩ := hbudget z.1 hz.1
    exact seed_normalized_gap_lower_bounds ha he hB hk hw hW hv₁ hv₂ hs hb' hz.2
  have hM : ∀ z ∈ D, 1 ≤ M z := fun z hz => hP z.1 hz.1
  have ht : polynomial_jets V D M (fun z => z.2) := by
    let L := ContinuousLinearMap.snd ℝ E ℝ
    refine ⟨L.contDiff.contDiffOn, fun m => ?_⟩
    have hL' : fderiv ℝ (fun z => L z) = fun _ => L := funext fun _ => L.fderiv
    cases m with
    | zero =>
        refine polynomial_bound.of_le hM 1 0 (fun z hz => ?_)
        rw [norm_iteratedFDeriv_zero, pow_zero, mul_one, Real.norm_eq_abs, abs_of_nonneg hz.2.1]
        exact hz.2.2
    | succ m =>
        change polynomial_bound D M (fun z => ‖iteratedFDeriv ℝ (m + 1) (fun y => L y) z‖)
        simp only [← norm_iteratedFDeriv_fderiv, hL']
        exact (polynomial_jets.const (U := V) (S := D) (B := M) L).bound m
  have hx (i : Fin (n + 1)) : polynomial_jets V D M (fun z => (x z).2 i) := by
    simp only [x, seed_jet_segment_space]
    have hhalf : ∀ f : E × ℝ → ℝ, polynomial_jets V D M f →
        polynomial_jets V D M (fun z => f z / 2) := fun f hf => by
      simp only [div_eq_mul_inv]
      exact hf.mul (polynomial_jets.const _) hV hVS hM
    repeat' first | apply hp | apply hv | apply hhalf | seed_jet_algebra hV hVS hM
  have hws : polynomial_jets V D M (fun z => seedSlope (x z)) := by
    change polynomial_jets V D M (fun z =>
      1 + ((p z.1).1 + z.2 * ((α z.1 * ε z.1 / 2) * (v z.1).1)))
    have hhalf : ∀ f : E × ℝ → ℝ, polynomial_jets V D M f →
        polynomial_jets V D M (fun z => f z / 2) := fun f hf => by
      simp only [div_eq_mul_inv]
      exact hf.mul (polynomial_jets.const _) hV hVS hM
    repeat' first | apply hhalf | seed_jet_algebra hV hVS hM
  have hd := (polynomial_jets_seed_normalized_gap hV hVS hM hα hε ht hp hv hA hb hWn
    (fun z hz => (hmargins z hz).2)).2
  have hw' := seed_jets_inv_of_lower hws hwn
    (polynomial_bound.of_le hM (2 / w₀) 0 (fun z _ => by rw [pow_zero, mul_one]))
    (fun z hz => ⟨(half_pos hw₀).trans_le (hmargins z hz).1, by
      have he : (2 / w₀) * (w₀ / 2) = 1 := by field_simp [hw₀.ne']
      rw [← he]
      exact mul_le_mul_of_nonneg_left (hmargins z hz).1 (by positivity)⟩) hV hVS hM
  have hj := polynomial_jets_seed_radial_contraction hV hVS hM hα hε ht (hp 0) hv hA hR hT hrad
  have hH (i j : Fin (n + 1)) :
      polynomial_jets V D M (fun z => (seedRadialHessian (vξ z.1) (tangential z.1)).1 i j) := by
    by_cases e : i = j
    · subst j
      cases i using Fin.cases with
      | zero => simpa only [seedRadialHessian, ite_true, Fin.cons_zero] using hL
      | succ k => simpa only [seedRadialHessian, ite_true, Fin.cons_succ] using hT
    · simpa only [seedRadialHessian, ite_eq_right e] using
        (polynomial_jets.const (U := V) (S := D) (B := M) (0 : ℝ))
  have hpr := polynomial_jets_seed_principal hV hVS hM hα hx hK hKm hKa hA hd hw' hb
  have hva := polynomial_jets_seed_contracted_variation hV hVS hM hα hx hq hqa hH
    (fun _ => polynomial_jets.const 0) (polynomial_jets.const 0) hA hj hd hw' hws hb hWn
  exact polynomial_jets_seed_trial_operator hU hV hSU hP hSV
    (seed_jets_at_endpoint hU hV hSU hP hsize hSV hpr) hva

/-- On a center chart, regular frame coefficients and fixed positive
margins for the slope and base gap suffice for all fixed-order bounds on the
physical trial operator. The Cartesian Hessian can have arbitrary blocks. -/
theorem polynomial_jets_seed_cartesian_trial_operator
    {α ε : E → ℝ} {p v q : E → SeedFirstJet n} {H K : E → SeedHessianJet n}
    {w₀ b₀ : ℝ} (hw₀ : 0 < w₀) (hb₀ : 0 < b₀)
    (hU : IsOpen U) (hV : IsOpen V) (hSU : S ⊆ U) (hP : ∀ z ∈ S, 1 ≤ P z)
    (hsize : ∀ z ∈ S, ‖z‖ ≤ P z) (hSV : U ×ˢ Icc (0 : ℝ) 1 ⊆ V) :
    let D := S ×ˢ Icc (0 : ℝ) 1
    let M : E × ℝ → ℝ := fun z => P z.1
    let x := fun z : E × ℝ => seedJetSegment (p z.1) (v z.1) (α z.1 * ε z.1 / 2) z.2
    polynomial_jets V D M (fun z => α z.1) →
    (∀ i, polynomial_jets V D M (fun z => (p z.1).2 i)) →
    (∀ i, polynomial_jets V D M (fun z => (x z).2 i)) →
    (∀ i, polynomial_jets V D M (fun z => (q z.1).2 i)) →
    polynomial_jets V D M (fun z => (q z.1).1) →
    (∀ i j, polynomial_jets V D M (fun z => (H z.1).1 i j)) →
    (∀ i, polynomial_jets V D M (fun z => (H z.1).2.1 i)) →
    polynomial_jets V D M (fun z => (H z.1).2.2) →
    (∀ i j, polynomial_jets V D M (fun z => (K z.1).1 i j)) →
    (∀ i, polynomial_jets V D M (fun z => (K z.1).2.1 i)) →
    polynomial_jets V D M (fun z => (K z.1).2.2) →
    polynomial_jets V D M (fun z => seedSlope (x z)) →
    (∀ z ∈ V, seedSpacelike (p z.1) ≠ 0 ∧ seedSpacelike (x z) ≠ 0 ∧ seedSlope (x z) ≠ 0) →
    (∀ z ∈ D, b₀ ≤ seedSpacelike (p z.1) ∧
      seedSpacelike (p z.1) / 2 ≤ seedSpacelike (x z) ∧ w₀ / 2 ≤ seedSlope (x z)) →
    polynomial_jets U S P (fun z =>
      seedTrialOperator (α z) (α z * ε z / 2) (p z) (v z) (q z) (H z) (K z)) := by
  dsimp only
  intro hα hp hx hq hqa hH hHm hHa hK hKm hKa hws hn hlow
  let D := S ×ˢ Icc (0 : ℝ) 1
  let M : E × ℝ → ℝ := fun z => P z.1
  let x := fun z : E × ℝ => seedJetSegment (p z.1) (v z.1) (α z.1 * ε z.1 / 2) z.2
  let b := fun z : E × ℝ => seedSpacelike (p z.1)
  have hm : ∀ z ∈ D, 1 ≤ M z := fun z hz => hP z.1 hz.1
  have hDV : D ⊆ V := fun _ hz => hSV ⟨hSU hz.1, hz.2⟩
  have hb (z : E × ℝ) (hz : z ∈ V) : b z ≠ 0 := (hn z hz).1
  have hxb (z : E × ℝ) (hz : z ∈ V) : seedSpacelike (x z) ≠ 0 := (hn z hz).2.1
  have hbjets := polynomial_jets_seed_spacelike hV hDV hm hp
  have hbi := polynomial_jets_seed_cartesian_gap_inv hV hDV hm hp hb₀ hb
    (fun z hz => (hlow z hz).1)
  have hA : polynomial_jets V D M (fun z => α z.1 / b z) := by
    simpa only [div_eq_mul_inv] using hα.mul hbi hV hDV hm
  have hW : polynomial_jets V D M (fun z => seedSpacelike (x z)) :=
    polynomial_jets_seed_spacelike hV hDV hm hx
  have hd : polynomial_jets V D M (fun z => seedSpacelike (x z) / b z) := by
    simpa only [div_eq_mul_inv] using hW.mul hbi hV hDV hm
  have hdi := seed_jets_inv_of_lower hd (fun z hz => div_ne_zero (hxb z hz) (hb z hz))
    (polynomial_bound.of_le hm 2 0 (fun z _ => by rw [pow_zero, mul_one]))
    (fun z hz => by
      have hpos : 0 < b z := hb₀.trans_le (hlow z hz).1
      have hhalf : 1 / 2 ≤ seedSpacelike (x z) / b z :=
        (le_div_iff₀ hpos).2 (by linarith only [(hlow z hz).2.1])
      exact ⟨by linarith only [hhalf], by linarith only [hhalf]⟩) hV hDV hm
  have hwi := seed_jets_inv_of_lower hws (fun z hz => (hn z hz).2.2)
    (polynomial_bound.of_le hm (2 / w₀) 0 (fun z _ => by rw [pow_zero, mul_one]))
    (fun z hz => ⟨(half_pos hw₀).trans_le (hlow z hz).2.2, by
      have he : (2 / w₀) * (w₀ / 2) = 1 := by field_simp [hw₀.ne']
      rw [← he]
      exact mul_le_mul_of_nonneg_left (hlow z hz).2.2 (by positivity)⟩) hV hDV hm
  have hJ := polynomial_jets_seed_cartesian_contraction hV hDV hm hb₀ hbjets hb
    (fun z hz => (hlow z hz).1) hx hH
  have hpr := polynomial_jets_seed_principal hV hDV hm hα hx hK hKm hKa hA hdi hwi hb
  have hva := polynomial_jets_seed_contracted_variation hV hDV hm hα hx hq hqa hH hHm hHa
    hA hJ hdi hwi hws hb hxb
  exact polynomial_jets_seed_trial_operator hU hV hSU hP hSV
    (seed_jets_at_endpoint hU hV hSU hP hsize hSV hpr) hva

/-- Compare actual trial operators at the same chart point. The jet
estimate is taken on the joint profile and trial space, so the comparison
keeps the constants of that estimate uniformly across the chart. -/
theorem seed_trial_operator_lipschitz_of_polynomial_jets
    {α ε : E → ℝ} {p q : E → SeedFirstJet n} {H K : E → SeedHessianJet n}
    {U S : Set (E × SeedFirstJet n)} {P : E × SeedFirstJet n → ℝ}
    (hU : IsOpen U) (hSU : S ⊆ U) (hP : ∀ u ∈ S, 1 ≤ P u)
    (h : polynomial_jets U S P (fun z =>
      seedTrialOperator (α z.1) (α z.1 * ε z.1 / 2) (p z.1) z.2 (q z.1) (H z.1) (K z.1))) :
    ∃ (C : ℝ) (N : ℕ), 1 ≤ C ∧ ∀ (M : ℝ) (z : E) (v w : SeedFirstJet n),
      segment ℝ (z, v) (z, w) ⊆ S → (∀ u ∈ segment ℝ (z, v) (z, w), P u ≤ M) →
      |seedTrialOperator (α z) (α z * ε z / 2) (p z) w (q z) (H z) (K z) -
        seedTrialOperator (α z) (α z * ε z / 2) (p z) v (q z) (H z) (K z)| ≤
          C * M ^ N * ‖w - v‖ := by
  obtain ⟨C, N, hC, hCN⟩ := h.bound 1
  refine ⟨C, N, hC, fun M z v w hs hM => ?_⟩
  let f : E × SeedFirstJet n → ℝ := fun u =>
    seedTrialOperator (α u.1) (α u.1 * ε u.1 / 2) (p u.1) u.2 (q u.1) (H u.1) (K u.1)
  have hd (u : E × SeedFirstJet n) (hu : u ∈ segment ℝ (z, v) (z, w)) :
      DifferentiableAt ℝ f u :=
    (h.contDiffOn.contDiffAt (hU.mem_nhds (hSU (hs hu)))).differentiableAt (by simp)
  have hb (u : E × SeedFirstJet n) (hu : u ∈ segment ℝ (z, v) (z, w)) :
      ‖fderiv ℝ f u‖ ≤ C * M ^ N := by
    have h' := hCN u (hs hu)
    change ‖iteratedFDeriv ℝ 1 f u‖ ≤ _ at h'
    rw [norm_iteratedFDeriv_one] at h'
    exact h'.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (zero_le_one.trans (hP u (hs hu))) (hM u hu) _) (zero_le_one.trans hC))
  have hie := (convex_segment (𝕜 := ℝ) (z, v) (z, w)).norm_image_sub_le_of_norm_fderiv_le
    hd hb (left_mem_segment ℝ (z, v) (z, w)) (right_mem_segment ℝ (z, v) (z, w))
  have hnorm : ‖(z, w) - (z, v)‖ = ‖w - v‖ := by
    change max ‖z - z‖ ‖w - v‖ = _
    rw [sub_self, norm_zero, max_eq_right (norm_nonneg _)]
  rw [hnorm] at hie
  simpa only [Real.norm_eq_abs, f] using hie

/-- The ray of diagonal trial operators has the zero-trial operator as
its derivative. This uses the exact normalized difference on a neighborhood
where both physical segment denominators remain nonzero. -/
theorem hasDerivAt_seed_trial_operator_ray_zero {α ε : ℝ}
    {p : SeedFirstJet n} (q : SeedFirstJet n) (H K : SeedHessianJet n)
    (hc : α * ε / 2 ≠ 0) (hW : seedSpacelike p ≠ 0) (hw : seedSlope p ≠ 0) :
    HasDerivAt (fun s : ℝ =>
      seedTrialOperator α (α * ε / 2) p (s • q) (s • q) H (s • K))
      (seedTrialOperator α (α * ε / 2) p 0 q H K) 0 := by
  let f : ℝ × ℝ → SeedFirstJet n :=
    fun z => seedJetSegment p (z.1 • q) (α * ε / 2) z.2
  let V := {z | seedSpacelike (f z) ≠ 0} ∩ {z | seedSlope (f z) ≠ 0}
  have hV : IsOpen V := by
    have h₁ : Continuous (fun z => seedSpacelike (f z)) := by
      unfold f seedJetSegment seedSpacelike
      fun_prop
    have h₂ : Continuous (fun z => seedSlope (f z)) := by
      unfold f seedJetSegment seedSlope
      fun_prop
    exact (isOpen_ne_fun h₁ continuous_const).inter (isOpen_ne_fun h₂ continuous_const)
  have hsub : ({0} : Set ℝ) ×ˢ Icc (0 : ℝ) 1 ⊆ V := by
    rintro ⟨s, t⟩ ⟨hs, _⟩
    have hs' : s = 0 := hs
    subst s
    simpa only [V, f, mem_inter_iff, mem_ofPred_eq, seedJetSegment, zero_smul, smul_zero, add_zero]
      using And.intro hW hw
  obtain ⟨u, v, hu, _, h0, hI, hUV⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ))) (isCompact_Icc (a := (0 : ℝ)) (b := 1)) hV hsub
  apply (hasDerivAt_seed_normalized_difference_zero q H K hc hW hw).congr_of_eventuallyEq
  filter_upwards [hu.mem_nhds (h0 (mem_singleton 0))] with s hs
  have hh (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (s, t) ∈ V := hUV ⟨hs, hI ht⟩
  exact (seed_normalized_difference (α := α) (p := p) (v := s • q) H (s • K) hc
    (fun t ht => (hh t ht).1) (fun t ht => (hh t ht).2)).symm

end TrialOperator

end NLW
