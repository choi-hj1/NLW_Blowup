module

public import NLW.Angular.InwardPacketExteriorSign
public import NLW.Angular.InwardTiltFourier
public import NLW.Angular.InwardVelocityMargin

import all NLW.Angular.InwardGraphJetBudget

import all NLW.Angular.FrameBounds
import NLW.Angular.FrameSupport
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Exterior jets of the normalized quadratic tilt -/

public section

open Set Filter
open scoped Topology ContDiff

namespace NLW

/-- On the spherical packet exterior, subtracting the normalized tilt computed
with the same slow velocity leaves the fast velocity divided by the product
of the two velocities and the normalization factor. -/
theorem InwardPacketData.eventually_inwardQuadraticNormalizedTilt_sub_slow
    {aStar J D d ε c : ℝ} {N Λ : ℕ} (P : InwardPacketData N Λ aStar J D d)
    (v : UnitSphere)
    (hfar : ∀ i q, q ∈ P.packets i → (d / 10 + 1) / J ≤ dist v q)
    (k : Fin P.count) (hactive : dist v (P.centers k) ≤ 4 * D / J)
    (R : ℝ × InwardTraceParameters → ℝ) (S : ℝ × (ℝ × ℝ) → ℝ)
    (θ : ℝ × ℝ)
    (hR : ContinuousAt R (1 + ε ^ 2 * c,
      frameProjection (P.centers k) (J • (v : Space)), θ))
    (hS : ContinuousAt S (1 + ε ^ 2 * c, frameProjection (P.centers k) (J • (v : Space))))
    (hR₀ : R (1 + ε ^ 2 * c, frameProjection (P.centers k) (J • (v : Space)), θ) ≠ 0)
    (hS₀ : S (1 + ε ^ 2 * c, frameProjection (P.centers k) (J • (v : Space))) ≠ 0) :
    let Q := fun y : InwardTraceParameters ↦
      angularPotential N (incidentAmplitude N Λ (P.envelope k) y.1) y.2
    let x := frameProjection (P.centers k) (J • (v : Space))
    let B := 1 + ε ^ 2 * c
    ∀ᶠ z in 𝓝 (x, θ),
      inwardQuadraticNormalizedTilt ε c (10 * N) Λ R Q z -
        (B - (S (B, z.1))⁻¹) / ε ^ 2 =
      (R (B, z) - S (B, z.1)) * ((R (B, z))⁻¹ * (S (B, z.1))⁻¹) / ε ^ 2 := by
  intro Q x B
  have h₁ : ContinuousAt (fun z : InwardTraceParameters ↦ R (B, z)) (x, θ) :=
    hR.comp (continuous_const.prodMk continuous_id).continuousAt
  have h₂ : ContinuousAt (fun z : InwardTraceParameters ↦ S (B, z.1)) (x, θ) :=
    hS.comp (f := fun z : InwardTraceParameters ↦ (B, z.1))
      (continuous_const.prodMk continuous_fst).continuousAt
  have e₁ := h₁.tendsto.eventually (compl_singleton_mem_nhds hR₀)
  have e₂ := h₂.tendsto.eventually (compl_singleton_mem_nhds hS₀)
  filter_upwards [P.eventually_inwardQuadraticNormalizedTilt_eq_reciprocal
    v hfar k hactive R θ, e₁, e₂] with z hz h₁z h₂z
  change R (B, z) ≠ 0 at h₁z
  change S (B, z.1) ≠ 0 at h₂z
  change inwardQuadraticNormalizedTilt ε c (10 * N) Λ R Q z = (B - 1 / R (B, z)) / ε ^ 2 at hz
  rw [hz, ← sub_div]
  congr 1
  field_simp
  ring

section JetAlgebra

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Multiplication by a factor with polynomial jet growth preserves every
power in an exterior jet estimate. The estimating set may include its boundary. -/
theorem exists_rapid_jets_mul_polynomial_jets
    (ε : ι → ℝ) (hε : ∀ i, 0 < ε i) (U X : ι → Set E) (hU : ∀ i, IsOpen (U i))
    (hX : ∀ i, X i ⊆ U i)
    {f g : ι → E → ℝ}
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (U i)) (hg : ∀ i, ContDiffOn ℝ ∞ (g i) (U i))
    (hfast : ∀ (n : ℕ) (q : ℝ), ∃ C ≥ 0, ∀ i x, x ∈ X i →
      ‖iteratedFDeriv ℝ n (f i) x‖ ≤ C * ε i ^ q)
    (hpoly : ∀ n : ℕ, ∃ (B : ℝ) (b : ℕ), 0 ≤ B ∧ ∀ i x, x ∈ X i →
      ‖iteratedFDeriv ℝ n (g i) x‖ ≤ B * (ε i)⁻¹ ^ b)
    (n : ℕ) (q : ℝ) :
    ∃ C ≥ 0, ∀ i x, x ∈ X i →
      ‖iteratedFDeriv ℝ n (fun z ↦ f i z * g i z) x‖ ≤ C * ε i ^ q := by
  classical
  choose B b hB hb using hpoly
  choose A hA ha using fun k : ℕ ↦ hfast k (q + b (n - k))
  let C := ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (A k * B (n - k))
  refine ⟨C, Finset.sum_nonneg (fun k _ ↦
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hA k) (hB (n - k)))), ?_⟩
  intro i x hx
  have hxu := hX i hx
  have h := norm_iteratedFDerivWithin_mul_le (hf i) (hg i) (hU i).uniqueDiffOn hxu
    (n := n) (by simp)
  simp only [iteratedFDerivWithin_of_isOpen _ (hU i) hxu] at h
  refine h.trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  rw [mul_assoc, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  refine (mul_le_mul (ha k i x hx) (hb (n - k) i x hx) (norm_nonneg _)
    (mul_nonneg (hA k) (Real.rpow_nonneg (hε i).le _))).trans_eq ?_
  rw [Real.rpow_add (hε i), Real.rpow_natCast, inv_pow]
  have he := pow_ne_zero (b (n - k)) (hε i).ne'
  field_simp

private theorem affine_slice_jet_apply
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : F → G} (hf : ContDiff ℝ ∞ f) (L : E →L[ℝ] F) (a : F)
    (x : E) (n : ℕ) (w : Fin n → E) :
    iteratedFDeriv ℝ n (fun y ↦ f (L y + a)) x w =
      iteratedFDeriv ℝ n f (L x + a) (fun j ↦ L (w j)) := by
  have h : ContDiff ℝ ∞ (fun y ↦ f (y + a)) := hf.comp (contDiff_id.add contDiff_const)
  change iteratedFDeriv ℝ n ((fun y ↦ f (y + a)) ∘ L) x w = _
  rw [L.iteratedFDeriv_comp_right h x (by simp), iteratedFDeriv_comp_add_right,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]


private theorem norm_iteratedFDeriv_jet
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (x : E) (m n : ℕ) :
    ‖iteratedFDeriv ℝ m (iteratedFDeriv ℝ n f) x‖ = ‖iteratedFDeriv ℝ (n + m) f x‖ := by
  induction m generalizing n with
  | zero => rw [norm_iteratedFDeriv_zero, Nat.add_zero]
  | succ m ih =>
    rw [← norm_iteratedFDeriv_fderiv, fderiv_iteratedFDeriv]
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) ↦ E) F
    have hL := LinearIsometryEquiv.norm_iteratedFDeriv_comp_left
      (𝕜 := ℝ) (E := E) (F := E [×(n + 1)]→L[ℝ] F) (G := E →L[ℝ] E [×n]→L[ℝ] F)
      L (iteratedFDeriv ℝ (n + 1) f) x m
    rw [hL]
    rw [ih (n + 1)]
    rw [Nat.add_right_comm n 1 m]
    rfl

private theorem norm_iteratedFDeriv_eval_jet
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} (hf : ContDiff ℝ ∞ f) (x : E) (n m : ℕ) (w : Fin n → E) :
    ‖iteratedFDeriv ℝ m (fun y ↦ iteratedFDeriv ℝ n f y w) x‖ ≤
      ‖iteratedFDeriv ℝ (n + m) f x‖ * ∏ j, ‖w j‖ := by
  let ev := ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ E) F w
  have h := hf.iteratedFDeriv_right (show (∞ : ℕ∞ω) + n ≤ ∞ by simp)
  change ‖iteratedFDeriv ℝ m (ev ∘ iteratedFDeriv ℝ n f) x‖ ≤ _
  refine (ev.norm_iteratedFDeriv_comp_left h.contDiffAt (by simp)).trans ?_
  rw [norm_iteratedFDeriv_jet x m n, mul_comm]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  apply ContinuousLinearMap.opNorm_le_bound ev (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
  intro g
  rw [mul_comm]
  exact g.le_opNorm w

/-- A joint Fréchet jet controls the corresponding parameter and two angular jets.
The coordinate inclusions for the maximum product norm have norm at most one. -/
theorem norm_torusTiltAngularJet_iteratedFDeriv_le_general
    {F : E × (ℝ × ℝ) → ℂ} (hF : ContDiff ℝ ∞ F) (x : E) (θ : ℝ × ℝ)
    (n r s : ℕ) (v : Fin n → E) :
    ‖torusTiltAngularJet r s
      (fun α ↦ iteratedFDeriv ℝ n (fun y ↦ F (y, α)) x v) θ‖ ≤
      ‖iteratedFDeriv ℝ (n + r + s) F (x, θ)‖ * ∏ j, ‖v j‖ := by
  let A := E × (ℝ × ℝ)
  let L : E →L[ℝ] A := ContinuousLinearMap.inl ℝ E (ℝ × ℝ)
  let R : ℝ →L[ℝ] A := (ContinuousLinearMap.inr ℝ E (ℝ × ℝ)).comp
    (ContinuousLinearMap.inl ℝ ℝ ℝ)
  let S : ℝ →L[ℝ] A := (ContinuousLinearMap.inr ℝ E (ℝ × ℝ)).comp
    (ContinuousLinearMap.inr ℝ ℝ ℝ)
  let g (p : A) := iteratedFDeriv ℝ n F p (fun j ↦ L (v j))
  let h (p : A) := iteratedFDeriv ℝ r g p (fun _ ↦ R 1)
  have hg : ContDiff ℝ ∞ g :=
    (ContinuousMultilinearMap.apply ℝ _ ℂ (fun j ↦ L (v j))).contDiff.comp
      (hF.iteratedFDeriv_right (by simp))
  have hh : ContDiff ℝ ∞ h :=
    (ContinuousMultilinearMap.apply ℝ _ ℂ (fun _ ↦ R 1)).contDiff.comp
      (hg.iteratedFDeriv_right (by simp))
  have hbase (α : ℝ × ℝ) : iteratedFDeriv ℝ n (fun y ↦ F (y, α)) x v = g (x, α) := by
    unfold g
    simpa only [show ∀ y : E, L y = (y, 0) from fun _ ↦ rfl, Prod.mk_add_mk, zero_add, add_zero] using
      affine_slice_jet_apply hF L (0, α) x n v
  have hfirst (t : ℝ) : iteratedDeriv r (fun u ↦ g (x, u, t)) θ.1 = h (x, θ.1, t) := by
    rw [iteratedDeriv_eq_iteratedFDeriv]
    have he (u : ℝ) : R u + (x, 0, t) = (x, u, t) := by
      change ((0 : E), u, (0 : ℝ)) + (x, 0, t) = _
      simp only [Prod.mk_add_mk, zero_add, add_zero]
    simpa only [he, h] using affine_slice_jet_apply hg R (x, 0, t) θ.1 r (fun _ ↦ 1)
  have hsecond : iteratedDeriv s (fun t ↦ h (x, θ.1, t)) θ.2 =
      iteratedFDeriv ℝ s h (x, θ) (fun _ ↦ S 1) := by
    rw [iteratedDeriv_eq_iteratedFDeriv]
    have he (t : ℝ) : S t + (x, θ.1, 0) = (x, θ.1, t) := by
      change ((0 : E), (0 : ℝ), t) + (x, θ.1, 0) = _
      simp only [Prod.mk_add_mk, zero_add, add_zero]
    simpa only [he] using affine_slice_jet_apply hh S (x, θ.1, 0) θ.2 s (fun _ ↦ 1)
  simp_rw [torusTiltAngularJet, hbase, hfirst, hsecond]
  have hL (z : E) : ‖L z‖ = ‖z‖ := by
    change ‖(z, (0 : ℝ × ℝ))‖ = ‖z‖
    rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
  have hR : ‖R 1‖ = 1 := by
    change ‖((0 : E), (1 : ℝ), (0 : ℝ))‖ = 1
    simp only [Prod.norm_def, norm_zero, norm_one, max_eq_left zero_le_one, max_eq_right zero_le_one]
  have hS : ‖S 1‖ = 1 := by
    change ‖((0 : E), (0 : ℝ), (1 : ℝ))‖ = 1
    simp only [Prod.norm_def, norm_zero, norm_one, max_eq_right zero_le_one]
  refine ((iteratedFDeriv ℝ s h (x, θ)).le_opNorm _).trans ?_
  simp only [hS, Finset.prod_const_one, mul_one]
  have hr := norm_iteratedFDeriv_eval_jet hg (x, θ) r s (fun _ ↦ R 1)
  simp only [hR, Finset.prod_const_one, mul_one] at hr
  rw [Nat.add_assoc]
  exact hr.trans (by
    simpa only [g, hL] using
      norm_iteratedFDeriv_eval_jet hF (x, θ) n (r + s) (fun j ↦ L (v j)))

end JetAlgebra

section Fourier

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

local notation "Angles" => (ℝ × ℝ)
local notation "T₂" => (2 * Real.pi)
local notation "I₂" => (Icc (0 : ℝ) T₂)

/-- A uniform joint-jet majorant gives every weighted coefficient estimate
and the weighted summability estimates for the temporal primitive. -/
theorem exists_weighted_torusTiltLatticeCoeff_and_primitive_sum_le_of_joint_jets
    {F : ι → E × Angles → ℂ} (hF : ∀ i, ContDiff ℝ ∞ (F i))
    (hp₁ : ∀ i x t, Function.Periodic (fun s ↦ F i (x, s, t)) T₂)
    (hp₂ : ∀ i x s, Function.Periodic (fun t ↦ F i (x, s, t)) T₂)
    (U : ι → Set E) (W : ι → E → ℝ) (hW : ∀ i x, x ∈ U i → 0 ≤ W i x)
    (hj : ∀ n : ℕ, ∃ B ≥ 0, ∀ i x, x ∈ U i → ∀ θ ∈ I₂ ×ˢ I₂,
      ‖iteratedFDeriv ℝ n (F i) (x, θ)‖ ≤ B * W i x)
    (P n j : ℕ) :
    (∃ C ≥ 0, ∀ i x, x ∈ U i → ∀ k : WaveLattice,
      latticeWeight k ^ j *
        ‖iteratedFDeriv ℝ n (fun y ↦ torusTiltLatticeCoeff (fun θ ↦ F i (y, θ)) k) x‖ ≤
        C * W i x) ∧
    (∃ C ≥ 0, ∀ i x, x ∈ U i →
      let b := fun k : WaveLattice ↦ latticeWeight k ^ j *
        ‖iteratedFDeriv ℝ n (fun y ↦ latticeTemporalPrimitive P
          (torusTiltLatticeCoeff (fun θ ↦ F i (y, θ))) k) x‖
      Summable b ∧ (∑' k, b k) ≤ C * W i x) := by
  have hm (n r s : ℕ) : ∃ B ≥ 0, ∀ i x, x ∈ U i → ∀ θ ∈ I₂ ×ˢ I₂, ∀ v : Fin n → E,
      ‖torusTiltAngularJet r s (fun α ↦ iteratedFDeriv ℝ n (fun y ↦ F i (y, α)) x v) θ‖ ≤
        B * W i x * ∏ l, ‖v l‖ := by
    obtain ⟨B, hB, hb⟩ := hj (n + r + s)
    refine ⟨B, hB, fun i x hx θ hθ v ↦ ?_⟩
    exact (norm_torusTiltAngularJet_iteratedFDeriv_le_general (hF i) x θ n r s v).trans
      (mul_le_mul_of_nonneg_right (hb i x hx θ hθ)
        (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
  exact ⟨exists_weighted_torusTiltLatticeCoeff_family_le hF hp₁ hp₂ U W hW hm n j,
    exists_weighted_torusTiltTemporalPrimitive_sum_le hF hp₁ hp₂ U W hW hm P n j⟩

/-- Angularly constant subtraction leaves each nonzero mode of the actual
tilt unchanged. This identity also holds when the subtracted constant depends
on the slow parameter. -/
theorem torusTiltLatticeCoeff_sub_const_eq_of_angle_ne_zero
    {f : Angles → ℂ} (hf : ContDiff ℝ ∞ f) (b : ℂ) {k : WaveLattice} (hk : k.1 ≠ 0) :
    torusTiltLatticeCoeff (fun α ↦ f α - b) k = torusTiltLatticeCoeff f k := by
  have h := congrFun (latticeTemporalPrimitive_torusTiltLatticeCoeff_sub_const hf b 1) k
  have hq : quadValue k.1 ≠ 0 := by
    intro he
    apply hk
    apply quad_value_injective
    rw [he]
    simp [quadValue]
  unfold latticeTemporalPrimitive at h
  exact (div_left_inj₀ (mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr (div_ne_zero hq (by norm_num : (↑(1 : ℕ) : ℝ) ≠ 0))))).mp h

end Fourier

section Reciprocal

variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem norm_real_inverse_jet (n : ℕ) (y : ℝ) :
    ‖iteratedFDeriv ℝ n (Inv.inv : ℝ → ℝ) y‖ = (n.factorial : ℝ) * |y⁻¹| ^ (n + 1) := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, iter_deriv_inv]
  have h : (-1 - (n : ℤ)) = -((n + 1 : ℕ) : ℤ) := by omega
  rw [h, zpow_neg, zpow_natCast, ← inv_pow]
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_eq_abs,
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n.factorial)]

private theorem uniform_polynomial_jet_constants {ε : ι → ℝ} (hε : ∀ i, 0 < ε i)
    (hε₁ : ∀ i, ε i ≤ 1) {X : ι → Set E}
    {F : ι → E → ℝ}
    (h : ∀ n : ℕ, ∃ (C : ℝ) (b : ℕ), 0 ≤ C ∧ ∀ i x, x ∈ X i →
      ‖iteratedFDeriv ℝ n (F i) x‖ ≤ C * (ε i)⁻¹ ^ b) (n : ℕ) :
    ∃ (C : ℝ) (b : ℕ), 1 ≤ C ∧ ∀ k ≤ n, ∀ i x, x ∈ X i →
      ‖iteratedFDeriv ℝ k (F i) x‖ ≤ C * (ε i)⁻¹ ^ b := by
  classical
  choose C b hC hb using h
  let t := Finset.range (n + 1)
  let D := 1 + ∑ k ∈ t, C k
  let d := ∑ k ∈ t, b k
  have hsum : 0 ≤ ∑ k ∈ t, C k := Finset.sum_nonneg fun k _ ↦ hC k
  refine ⟨D, d, le_add_of_nonneg_right hsum, fun k hk i x hx ↦ ?_⟩
  have ht : k ∈ t := Finset.mem_range_succ_iff.mpr hk
  have hD : C k ≤ D :=
    (Finset.single_le_sum (fun l _ ↦ hC l) ht).trans (le_add_of_nonneg_left zero_le_one)
  have hd : b k ≤ d := Finset.single_le_sum (fun l _ ↦ Nat.zero_le (b l)) ht
  have he : 1 ≤ (ε i)⁻¹ := (one_le_inv₀ (hε i)).mpr (hε₁ i)
  exact (hb k i x hx).trans (mul_le_mul hD (pow_le_pow_right₀ he hd)
    (pow_nonneg (zero_le_one.trans he) _) (zero_le_one.trans (le_add_of_nonneg_right hsum)))

/-- Only the reciprocal values require a velocity margin. Higher reciprocal
jets follow from the original velocity's polynomial jet bounds. -/
theorem exists_polynomial_jets_inv_family
    {ε : ι → ℝ} (hε : ∀ i, 0 < ε i) (hε₁ : ∀ i, ε i ≤ 1)
    {X : ι → Set E} {V : ι → E → ℝ}
    (hV : ∀ i, ContDiff ℝ ∞ (V i))
    (hV₀ : ∀ i x, x ∈ X i → V i x ≠ 0)
    (hVj : ∀ n : ℕ, ∃ (C : ℝ) (b : ℕ), 0 ≤ C ∧ ∀ i x, x ∈ X i →
      ‖iteratedFDeriv ℝ n (V i) x‖ ≤ C * (ε i)⁻¹ ^ b)
    (A : ℝ) (a : ℕ)
    (ha : ∀ i x, x ∈ X i → |(V i x)⁻¹| ≤ A * (ε i)⁻¹ ^ a)
    (n : ℕ) :
    ∃ (C : ℝ) (b : ℕ), 0 ≤ C ∧ ∀ i x, x ∈ X i →
      ‖iteratedFDeriv ℝ n (fun y ↦ (V i y)⁻¹) x‖ ≤ C * (ε i)⁻¹ ^ b := by
  obtain ⟨C, b, hC, hb⟩ := uniform_polynomial_jet_constants hε hε₁ hVj n
  let D := (n.factorial : ℝ) * (max 1 A) ^ (n + 1)
  refine ⟨(n.factorial : ℝ) * D * C ^ n, a * (n + 1) + b * n, by positivity, ?_⟩
  intro i x hx
  have he : 1 ≤ (ε i)⁻¹ := (one_le_inv₀ (hε i)).mpr (hε₁ i)
  have hh (k : ℕ) (hk : k ≤ n) :
      ‖iteratedFDeriv ℝ k (Inv.inv : ℝ → ℝ) (V i x)‖ ≤
        D * (ε i)⁻¹ ^ (a * (n + 1)) := by
    have hbase : 1 ≤ max 1 A * (ε i)⁻¹ ^ a :=
      one_le_mul_of_one_le_of_one_le (le_max_left _ _) (one_le_pow₀ he)
    have hA' := (ha i x hx).trans (mul_le_mul_of_nonneg_right (le_max_right 1 A)
      (pow_nonneg (zero_le_one.trans he) a))
    dsimp only [D]
    rw [norm_real_inverse_jet, pow_mul, mul_assoc, ← mul_pow]
    exact mul_le_mul (Nat.cast_le.mpr (Nat.factorial_le hk))
      ((pow_le_pow_left₀ (abs_nonneg _) hA' _).trans
        (pow_le_pow_right₀ hbase (Nat.succ_le_succ hk)))
      (pow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _)
  let t : Set ℝ := {0}ᶜ
  let u := (V i) ⁻¹' t
  have ht : IsOpen t := isClosed_singleton.isOpen_compl
  have hu : IsOpen u := ht.preimage (hV i).continuous
  have hmap : MapsTo (V i) u t := fun _ hy ↦ hy
  have hxu : x ∈ u := hV₀ i x hx
  have hsize : 1 ≤ C * (ε i)⁻¹ ^ b :=
    one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ he)
  have h := norm_iteratedFDerivWithin_comp_le (contDiffOn_inv ℝ (n := ∞))
    (hV i).contDiffOn (n := n) (by simp) ht.uniqueDiffOn hu.uniqueDiffOn hmap hxu
    (C := D * (ε i)⁻¹ ^ (a * (n + 1))) (D := C * (ε i)⁻¹ ^ b)
    (fun k hk ↦ by rw [iteratedFDerivWithin_of_isOpen _ ht (hmap hxu)]; exact hh k hk)
    (fun k hk hkn ↦ by
      rw [iteratedFDerivWithin_of_isOpen _ hu hxu]
      exact (hb k hkn i x hx).trans (by
        simpa only [pow_one] using (pow_le_pow_right₀ hsize hk)))
  rw [iteratedFDerivWithin_of_isOpen _ hu hxu] at h
  refine h.trans_eq ?_
  rw [pow_add, pow_mul, mul_pow]
  ring

end Reciprocal

section Packet

variable {ι : Type*}

local notation "Plane" => (ℝ × ℝ)

/-- For a packet chart, polynomial velocity jets and a polynomial velocity
margin propagate the rapid exterior velocity difference to the actual
normalized tilt after subtraction of the slow reciprocal. -/
theorem exists_rapid_inwardQuadraticNormalizedTilt_sub_slow_jets
    {N Λ : ℕ} {aStar d c : ℝ} {ε J D : ι → ℝ}
    (P : ∀ i, InwardPacketData N Λ aStar (J i) (D i) d)
    (k : ∀ i, Fin (P i).count)
    (R : ι → ℝ × InwardTraceParameters → ℝ) (S : ι → ℝ × Plane → ℝ)
    (hε : ∀ i, 0 < ε i) (hε₁ : ∀ i, ε i ≤ 1)
    (hR : ∀ i, ContDiff ℝ ∞ (R i)) (hS : ∀ i, ContDiff ℝ ∞ (S i)) :
    let B i := 1 + ε i ^ 2 * c
    let Q i (z : InwardTraceParameters) :=
      angularPotential N (incidentAmplitude N Λ ((P i).envelope (k i)) z.1) z.2
    let V i (z : InwardTraceParameters) := R i (B i, z)
    let W i (z : InwardTraceParameters) := S i (B i, z.1)
    let X (i : ι) : Set Plane := {y | ∃ v : UnitSphere,
      (∀ j p, p ∈ (P i).packets j → (d / 10 + 1) / J i ≤ dist v p) ∧
      dist v ((P i).centers (k i)) ≤ 4 * D i / J i ∧
      y = frameProjection ((P i).centers (k i)) (J i • (v : Space))}
    (∀ i y, y ∈ X i → ∀ θ, V i (y, θ) ≠ 0 ∧ W i (y, θ) ≠ 0) →
    (∀ n : ℕ, ∃ (C : ℝ) (b : ℕ), 0 ≤ C ∧ ∀ i y, y ∈ X i → ∀ θ,
      ‖iteratedFDeriv ℝ n (V i) (y, θ)‖ ≤ C * (ε i)⁻¹ ^ b ∧
      ‖iteratedFDeriv ℝ n (W i) (y, θ)‖ ≤ C * (ε i)⁻¹ ^ b) →
    (∃ (C : ℝ) (b : ℕ), 0 ≤ C ∧ ∀ i y, y ∈ X i → ∀ θ,
      |(V i (y, θ))⁻¹| ≤ C * (ε i)⁻¹ ^ b ∧
      |(W i (y, θ))⁻¹| ≤ C * (ε i)⁻¹ ^ b) →
    (∀ (n : ℕ) (q : ℝ), ∃ C ≥ 0, ∀ i y, y ∈ X i → ∀ θ,
      ‖iteratedFDeriv ℝ n (V i - W i) (y, θ)‖ ≤ C * ε i ^ q) →
    ∀ (n : ℕ) (q : ℝ), ∃ C ≥ 0, ∀ i y, y ∈ X i → ∀ θ,
      ‖iteratedFDeriv ℝ n (fun z ↦
        inwardQuadraticNormalizedTilt (ε i) c (10 * N) Λ (R i) (Q i) z -
          (B i - (W i z)⁻¹) / ε i ^ 2) (y, θ)‖ ≤ C * ε i ^ q := by
  intro B Q V W X hne hpoly hmargin hfast n q
  let Y (i : ι) : Set InwardTraceParameters := {z | z.1 ∈ X i}
  let U (i : ι) : Set InwardTraceParameters := {z | V i z ≠ 0 ∧ W i z ≠ 0}
  have hV i : ContDiff ℝ ∞ (V i) := (hR i).comp (contDiff_const.prodMk contDiff_id)
  have hW i : ContDiff ℝ ∞ (W i) := (hS i).comp (contDiff_const.prodMk contDiff_fst)
  have hU i : IsOpen (U i) :=
    ((hV i).continuous.isOpen_preimage _ isClosed_singleton.isOpen_compl).inter
      ((hW i).continuous.isOpen_preimage _ isClosed_singleton.isOpen_compl)
  have hYU i : Y i ⊆ U i := fun z hz ↦ hne i z.1 hz z.2
  obtain ⟨C, b, _, hb⟩ := hmargin
  have hvpoly m : ∃ (A : ℝ) (a : ℕ), 0 ≤ A ∧ ∀ i z, z ∈ Y i →
      ‖iteratedFDeriv ℝ m (V i) z‖ ≤ A * (ε i)⁻¹ ^ a := by
    obtain ⟨A, a, hA, ha⟩ := hpoly m
    exact ⟨A, a, hA, fun i z hz ↦ (ha i z.1 hz z.2).1⟩
  have hwpoly m : ∃ (A : ℝ) (a : ℕ), 0 ≤ A ∧ ∀ i z, z ∈ Y i →
      ‖iteratedFDeriv ℝ m (W i) z‖ ≤ A * (ε i)⁻¹ ^ a := by
    obtain ⟨A, a, hA, ha⟩ := hpoly m
    exact ⟨A, a, hA, fun i z hz ↦ (ha i z.1 hz z.2).2⟩
  have hvi := exists_polynomial_jets_inv_family hε hε₁ (X := Y) hV
    (fun i z hz ↦ (hYU i hz).1) hvpoly C b (fun i z hz ↦ (hb i z.1 hz z.2).1)
  have hwi := exists_polynomial_jets_inv_family hε hε₁ (X := Y) hW
    (fun i z hz ↦ (hYU i hz).2) hwpoly C b (fun i z hz ↦ (hb i z.1 hz z.2).2)
  have hVs i : ContDiffOn ℝ ∞ (fun z ↦ (V i z)⁻¹) (U i) :=
    (hV i).contDiffOn.inv (fun _ hz ↦ hz.1)
  have hWs i : ContDiffOn ℝ ∞ (fun z ↦ (W i z)⁻¹) (U i) :=
    (hW i).contDiffOn.inv (fun _ hz ↦ hz.2)
  have hsmall (m : ℕ) (p : ℝ) : ∃ A ≥ 0, ∀ i z, z ∈ Y i →
      ‖iteratedFDeriv ℝ m (V i - W i) z‖ ≤ A * ε i ^ p := by
    obtain ⟨A, hA, ha⟩ := hfast m p
    exact ⟨A, hA, fun i z hz ↦ ha i z.1 hz z.2⟩
  have hfirst := exists_rapid_jets_mul_polynomial_jets ε hε U Y hU hYU
    (fun i ↦ ((hV i).sub (hW i)).contDiffOn) hVs hsmall hvi
  obtain ⟨A, hA, ha⟩ := exists_rapid_jets_mul_polynomial_jets ε hε U Y hU hYU
    (fun i ↦ (((hV i).sub (hW i)).contDiffOn).mul (hVs i)) hWs hfirst hwi n (q + 2)
  refine ⟨A, hA, fun i y hy θ ↦ ?_⟩
  have hy' : (y, θ) ∈ Y i := hy
  obtain ⟨v, hv, hk, rfl⟩ := hy
  let x := frameProjection ((P i).centers (k i)) (J i • (v : Space))
  have hpos := hne i x hy' θ
  have he := (P i).eventually_inwardQuadraticNormalizedTilt_sub_slow
    v hv (k i) hk (R i) (S i) θ (hR i).continuous.continuousAt
    (hS i).continuous.continuousAt hpos.1 hpos.2
  let f (z : InwardTraceParameters) := ((V i z - W i z) * (V i z)⁻¹) * (W i z)⁻¹
  have heq : (fun z ↦ inwardQuadraticNormalizedTilt (ε i) c (10 * N) Λ (R i) (Q i) z -
      (B i - (W i z)⁻¹) / ε i ^ 2) =ᶠ[𝓝 (x, θ)] (fun z ↦ (ε i ^ 2)⁻¹ • f z) := by
    filter_upwards [he] with z hz
    rw [hz]
    change (V i z - W i z) * ((V i z)⁻¹ * (W i z)⁻¹) / ε i ^ 2 = _
    simp only [f, smul_eq_mul, div_eq_mul_inv]
    ring
  have hf : ContDiffAt ℝ n f (x, θ) :=
    (((((hV i).sub (hW i)).contDiffAt.mul ((hV i).contDiffAt.inv hpos.1)).mul
      ((hW i).contDiffAt.inv hpos.2)).of_le (by simp))
  rw [(heq.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_const_smul_apply' hf, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (hε i).le 2))]
  refine (mul_le_mul_of_nonneg_left (ha i _ hy') (inv_nonneg.mpr (pow_nonneg (hε i).le 2))).trans_eq ?_
  rw [Real.rpow_add (hε i), Real.rpow_two]
  field_simp [(hε i).ne']

end Packet

section Reconstruction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

local notation "Plane" => (ℝ × ℝ)
local notation "T₂" => (2 * Real.pi)
local notation "I₂" => (Icc (0 : ℝ) T₂)

/-- At a fixed angular evaluation point, the derivative of the temporal inverse
reconstruction is bounded by the sum of the norms of the coefficient jets.
A compactly supported localization justifies differentiating the series. -/
theorem contDiffAt_and_norm_iteratedFDeriv_reconstruct_torusTiltTemporalPrimitive_le_tsum
    {F : E × Plane → ℂ} (hF : ContDiff ℝ ∞ F)
    (hp₁ : ∀ x t, Function.Periodic (fun s ↦ F (x, s, t)) T₂)
    (hp₂ : ∀ x s, Function.Periodic (fun t ↦ F (x, s, t)) T₂)
    (P n : ℕ) (x : E) (θ : Plane)
    :
    ContDiffAt ℝ ∞ (fun y ↦ latticeReconstruct 1 (latticeTemporalPrimitive P
      (torusTiltLatticeCoeff (fun α ↦ F (y, α)))) θ 0) x ∧
    (Summable (fun k : WaveLattice ↦
      ‖iteratedFDeriv ℝ n (fun y ↦ latticeTemporalPrimitive P
        (torusTiltLatticeCoeff (fun α ↦ F (y, α))) k) x‖) →
    ‖iteratedFDeriv ℝ n (fun y ↦ latticeReconstruct 1 (latticeTemporalPrimitive P
      (torusTiltLatticeCoeff (fun α ↦ F (y, α)))) θ 0) x‖ ≤
      ∑' k : WaveLattice, ‖iteratedFDeriv ℝ n (fun y ↦ latticeTemporalPrimitive P
        (torusTiltLatticeCoeff (fun α ↦ F (y, α))) k) x‖) := by
  let β : ContDiffBump x := ⟨1, 2, by norm_num, by norm_num⟩
  let G (p : E × Plane) : ℂ := (β p.1 : ℂ) * F p
  have hG : ContDiff ℝ ∞ G :=
    (Complex.ofRealCLM.contDiff.comp (β.contDiff.comp contDiff_fst)).mul hF
  have hpG₁ y t : Function.Periodic (fun s ↦ G (y, s, t)) T₂ := fun s ↦
    congrArg (fun w : ℂ ↦ (β y : ℂ) * w) (hp₁ y t s)
  have hpG₂ y s : Function.Periodic (fun t ↦ G (y, s, t)) T₂ := fun t ↦
    congrArg (fun w : ℂ ↦ (β y : ℂ) * w) (hp₂ y s t)
  have hJ (m : ℕ) : ∃ B ≥ 0, ∀ y, ∀ α ∈ I₂ ×ˢ I₂,
      ‖iteratedFDeriv ℝ m G (y, α)‖ ≤ B := by
    have hβ : IsCompact (tsupport (β : E → ℝ)) := β.hasCompactSupport
    obtain ⟨B, hB⟩ := (hβ.prod (isCompact_Icc.prod isCompact_Icc)).exists_bound_of_continuousOn
      (hG.continuous_iteratedFDeriv (by simp : (m : ℕ∞ω) ≤ ∞)).continuousOn
    refine ⟨max B 0, le_max_right _ _, fun y α hα ↦ ?_⟩
    by_cases hy : y ∈ tsupport (β : E → ℝ)
    · exact (hB (y, α) ⟨hy, hα⟩).trans (le_max_left _ _)
    · have he : G =ᶠ[𝓝 (y, α)] (0 : E × Plane → ℂ) := by
        filter_upwards [continuous_fst.continuousAt.tendsto.eventually
          (isClosed_closure.isOpen_compl.mem_nhds hy)] with p hp
        have hp' : β p.1 = 0 := image_eq_zero_of_notMem_tsupport hp
        simp only [G, hp', Complex.ofReal_zero, zero_mul, Pi.zero_apply]
      rw [(he.iteratedFDeriv ℝ m).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
      exact le_max_right _ _
  let d (y : E) (k : WaveLattice) :=
    latticeTemporalPrimitive P (torusTiltLatticeCoeff (fun α ↦ F (y, α))) k
  let e (y : E) (k : WaveLattice) :=
    latticeTemporalPrimitive P (torusTiltLatticeCoeff (fun α ↦ G (y, α))) k
  let term (k : WaveLattice) (y : E) := latticeChar 1 θ 0 k • e y k
  have he (k : WaveLattice) : (fun y ↦ e y k) =ᶠ[𝓝 x] fun y ↦ d y k := by
    filter_upwards [β.eventuallyEq_one] with y hy
    have hslice : (fun α ↦ G (y, α)) = fun α ↦ F (y, α) := by
      funext α
      change β y = 1 at hy
      simp only [G, hy, Complex.ofReal_one, one_mul]
    simp only [e, d, hslice]
  have hsum : (fun y ↦ latticeReconstruct 1 (d y) θ 0) =ᶠ[𝓝 x]
      fun y ↦ ∑' k, term k y := by
    filter_upwards [β.eventuallyEq_one] with y hy
    have hslice : (fun α ↦ G (y, α)) = fun α ↦ F (y, α) := by
      funext α
      change β y = 1 at hy
      simp only [G, hy, Complex.ofReal_one, one_mul]
    simp only [latticeReconstruct, latticeSeries, d, term, e, hslice, smul_eq_mul, mul_comm]
  have heSmooth k : ContDiff ℝ ∞ (fun y ↦ e y k) :=
    (contDiff_torusTiltLatticeCoeff hG k).div_const _
  have hterm k : ContDiff ℝ ∞ (term k) := (heSmooth k).const_smul _
  have hnorm (m : ℕ) k y : ‖iteratedFDeriv ℝ m (term k) y‖ =
      ‖iteratedFDeriv ℝ m (fun z ↦ e z k) y‖ := by
    unfold term
    rw [iteratedFDeriv_const_smul_apply' ((heSmooth k).of_le (by simp)).contDiffAt,
      norm_smul, norm_lattice_char, one_mul]
  choose C hC hbound using fun m ↦
    (exists_weighted_torusTiltLatticeCoeff_and_primitive_sum_le_of_joint_jets
      (ι := Unit) (F := fun _ ↦ G) (fun _ ↦ hG) (fun _ ↦ hpG₁) (fun _ ↦ hpG₂)
      (fun _ ↦ univ) (fun _ _ ↦ 1) (fun _ _ _ ↦ zero_le_one)
      (fun l ↦ by
        obtain ⟨B, hB, hb⟩ := hJ l
        exact ⟨B, hB, fun _ y _ α hα ↦ by simpa only [mul_one] using hb y α hα⟩)
      P m 9).1
  let M (m : ℕ) (k : WaveLattice) := ((P : ℝ) * C m) * (latticeWeight k)⁻¹ ^ 8
  have hM m : Summable (M m) := summable_inv_lattice_weight_pow_eight.mul_left _
  have hmajor m k y : ‖iteratedFDeriv ℝ m (term k) y‖ ≤ M m k := by
    rw [hnorm]
    have h := (weighted_iteratedFDeriv_torusTiltTemporalPrimitive_le hG P m 8 y k).trans
      (mul_le_mul_of_nonneg_left (hbound m () y (mem_univ _) k) (Nat.cast_nonneg _))
    simp only [mul_one] at h
    unfold M
    rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀
      (pow_pos (zero_lt_one.trans_le (one_le_lattice_weight k)) 8), mul_comm]
    exact h
  refine ⟨?_, fun hs ↦ ?_⟩
  · refine ContDiffAt.congr_of_eventuallyEq ?_ hsum
    rw [contDiffAt_infty]
    intro m
    exact (contDiff_tsum (N := (m : ℕ∞)) (fun k ↦ (hterm k).of_le (by simp))
      (fun k _ ↦ hM k) (fun k q y _ ↦ hmajor k q y)).contDiffAt
  · change ‖iteratedFDeriv ℝ n (fun y ↦ latticeReconstruct 1 (d y) θ 0) x‖ ≤ _
    rw [(hsum.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_tsum_apply
      (N := (n : ℕ∞)) (fun k ↦ (hterm k).of_le (by simp))
      (fun m _ ↦ hM m) (fun m k y _ ↦ hmajor m k y) le_rfl]
    apply tsum_of_norm_bounded hs.hasSum
    intro k
    rw [hnorm, (he k |>.symm.iteratedFDeriv ℝ n).eq_of_nhds]

end Reconstruction

section Translation

open MeasureTheory
open scoped Interval

local notation "Plane" => (ℝ × ℝ)
local notation "T₂" => (2 * Real.pi)

private noncomputable def circlePhase (k : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (↑((k : ℝ) * x) * Complex.I)

private theorem circlePhase_add (k : ℤ) (x y : ℝ) :
    circlePhase k (x + y) = circlePhase k x * circlePhase k y := by
  simp only [circlePhase, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem circle_fourierCoeffOn_comp_add {f : ℝ → ℂ}
    (hp : Function.Periodic f T₂) (h : ℝ) (k : ℤ) :
    AddCircle.fourierCoeffOn Real.two_pi_pos (fun t ↦ f (t + h)) k =
      circlePhase k h * AddCircle.fourierCoeffOn Real.two_pi_pos f k := by
  have he (t : ℝ) : AddCircle.fourier (-k) (t : AddCircle (T₂ - 0)) = circlePhase (-k) t := by
    rw [AddCircle.fourier_coe_apply, circlePhase, sub_zero]
    congr 1
    simp only [Complex.ofReal_mul, Complex.ofReal_intCast, Complex.ofReal_ofNat]
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  have hperiod : Function.Periodic (circlePhase (-k)) T₂ := by
    intro t
    simpa only [circlePhase, latticeChar, Prod.fst, Prod.snd, Int.cast_zero, zero_mul,
      add_zero, mul_zero, sub_zero] using
      lattice_char_periodic_fst 1 0 0 (((-k, 0), 0) : WaveLattice) t
  let g (t : ℝ) := circlePhase (-k) t * f t
  have hg : Function.Periodic g T₂ := hperiod.mul hp
  have hfac : circlePhase k h * circlePhase (-k) h = 1 := by
    simp only [circlePhase, ← Complex.exp_add, Int.cast_neg, neg_mul, Complex.ofReal_neg,
      neg_mul, add_neg_cancel, Complex.exp_zero]
  simp only [AddCircle.fourierCoeffOn_eq_integral, sub_zero, smul_eq_mul, Complex.real_smul]
  simp_rw [he]
  have heq (t : ℝ) : circlePhase (-k) t * f (t + h) = circlePhase k h * g (t + h) := by
    unfold g
    rw [circlePhase_add]
    linear_combination -(circlePhase (-k) t * f (t + h)) * hfac
  simp_rw [heq]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right]
  rw [zero_add, add_comm T₂ h, hg.intervalIntegral_add_eq h 0, zero_add]
  change _ = circlePhase k h * (_ * ∫ t in (0 : ℝ)..T₂, g t)
  ring

/-- Translation of both lifted angles multiplies the coefficient by its
corresponding character. -/
theorem torusTiltLatticeCoeff_comp_add {f : Plane → ℂ}
    (hp₁ : ∀ t, Function.Periodic (fun s ↦ f (s, t)) T₂)
    (hp₂ : ∀ s, Function.Periodic (fun t ↦ f (s, t)) T₂) (θ : Plane) :
    torusTiltLatticeCoeff (fun α ↦ f (α + θ)) =
      fun k ↦ torusTiltLatticeCoeff f k * latticeChar 1 θ 0 k := by
  funext k
  by_cases hk : k.2 = 0
  · simp only [torusTiltLatticeCoeff, hk, ite_true, torusTiltCoeff]
    have hinner (s : ℝ) : AddCircle.fourierCoeffOn Real.two_pi_pos
        (fun t ↦ f ((s, t) + θ)) k.1.2 =
      circlePhase k.1.2 θ.2 * AddCircle.fourierCoeffOn Real.two_pi_pos
        (fun t ↦ f (s + θ.1, t)) k.1.2 :=
      circle_fourierCoeffOn_comp_add (hp₂ (s + θ.1)) θ.2 k.1.2
    simp_rw [hinner]
    rw [AddCircle.fourierCoeffOn_const_mul]
    have hp : Function.Periodic (fun s ↦ AddCircle.fourierCoeffOn Real.two_pi_pos
        (fun t ↦ f (s, t)) k.1.2) T₂ := fun s ↦
      congrArg (fun g ↦ AddCircle.fourierCoeffOn Real.two_pi_pos g k.1.2)
        (funext fun t ↦ hp₁ t s)
    rw [circle_fourierCoeffOn_comp_add hp θ.1]
    simp only [latticeChar, mul_zero, sub_zero, circlePhase, Complex.ofReal_add,
      add_mul, Complex.exp_add]
    ring
  · simp only [torusTiltLatticeCoeff, hk, ite_false, zero_mul]

end Translation

section Height

variable {ι : Type*}

local notation "Plane" => (ℝ × ℝ)
local notation "T₂" => (2 * Real.pi)

/-- Rapid joint jets of the centered tilt give rapid weighted nonzero
Fourier jets and mixed jets of the actual cubic height contribution after
the physical phase translation. -/
theorem exists_rapid_inwardQuadraticTilt_mode_and_cubic_jets
    {ε : ι → ℝ} (hε : ∀ i, 0 < ε i) (hε₁ : ∀ i, ε i ≤ 1)
    (c ρ : ℝ) (P Λ : ℕ) (R : ι → ℝ × InwardTraceParameters → ℝ)
    (Q : ι → InwardTraceParameters → ℝ) (b : ι → Plane → ℝ) (U : ι → Set Plane)
    (hb : ∀ i, ContDiff ℝ ∞ (b i)) :
    let T i := inwardQuadraticNormalizedTilt (ε i) c P Λ (R i) (Q i)
    (∀ i, ContDiff ℝ ∞ (T i)) →
    (∀ i y t, Function.Periodic (fun s ↦ T i (y, s, t)) T₂) →
    (∀ i y s, Function.Periodic (fun t ↦ T i (y, s, t)) T₂) →
    (∀ (n : ℕ) (q : ℝ), ∃ C ≥ 0, ∀ i y, y ∈ U i → ∀ θ,
      ‖iteratedFDeriv ℝ n (fun p ↦ T i p - b i p.1) (y, θ)‖ ≤ C * ε i ^ q) →
    ∀ (n j : ℕ) (q : ℝ), ∃ C ≥ 0, ∀ i y, y ∈ U i →
      (∀ k : WaveLattice, k.1 ≠ 0 →
        latticeWeight k ^ j * ‖iteratedFDeriv ℝ n (fun z ↦
          torusTiltLatticeCoeff (fun α ↦ (T i (z, α) : ℂ)) k) y‖ ≤ C * ε i ^ q) ∧
      ∀ θ, ‖iteratedFDeriv ℝ n (fun p : InwardTraceParameters ↦
        ε i ^ 3 * inwardQuadraticTiltCorrector (ε i) c P Λ (R i) (Q i)
          p.1 (p.2 + (ρ / ε i) • p.1)) (y, θ)‖ ≤ C * ε i ^ q := by
  intro T hT hp₁ hp₂ hj n j q
  let F (i : ι) (z : InwardTraceParameters) := ((T i z - b i z.1 : ℝ) : ℂ)
  have hreal i : ContDiff ℝ ∞ (fun z ↦ T i z - b i z.1) :=
    (hT i).sub ((hb i).comp contDiff_fst)
  have hF i : ContDiff ℝ ∞ (F i) := Complex.ofRealCLM.contDiff.comp (hreal i)
  have hpF₁ i y t : Function.Periodic (fun s ↦ F i (y, s, t)) T₂ := fun s ↦
    congrArg (fun w : ℝ ↦ ((w - b i y : ℝ) : ℂ)) (hp₁ i y t s)
  have hpF₂ i y s : Function.Periodic (fun t ↦ F i (y, s, t)) T₂ := fun t ↦
    congrArg (fun w : ℝ ↦ ((w - b i y : ℝ) : ℂ)) (hp₂ i y s t)
  have hJF (m : ℕ) (a : ℝ) : ∃ C ≥ 0, ∀ i y, y ∈ U i → ∀ θ,
      ‖iteratedFDeriv ℝ m (F i) (y, θ)‖ ≤ C * ε i ^ a := by
    obtain ⟨C, hC, h⟩ := hj m a
    refine ⟨‖Complex.ofRealCLM‖ * C, by positivity, fun i y hy θ ↦ ?_⟩
    exact (Complex.ofRealCLM.norm_iteratedFDeriv_comp_left (hreal i).contDiffAt (by simp)).trans
      ((mul_le_mul_of_nonneg_left (h i y hy θ) (norm_nonneg _)).trans_eq (mul_assoc _ _ _).symm)
  have hweight i (y : Plane) (_ : y ∈ U i) : 0 ≤ ε i ^ q := Real.rpow_nonneg (hε i).le _
  obtain ⟨A, hA, ha⟩ :=
    (exists_weighted_torusTiltLatticeCoeff_and_primitive_sum_le_of_joint_jets hF hpF₁ hpF₂
      U (fun i _ ↦ ε i ^ q) hweight
      (fun m ↦ by
        obtain ⟨B, hB, hg⟩ := hJF m q
        exact ⟨B, hB, fun i y hy θ _ ↦ hg i y hy θ⟩) P n j).1
  let E := InwardTraceParameters
  let X (i : ι) : Set E := {p | p.1 ∈ U i}
  let sf := ContinuousLinearMap.fst ℝ Plane Plane
  let ss := ContinuousLinearMap.snd ℝ Plane Plane
  let pf := ContinuousLinearMap.fst ℝ E Plane
  let ps := ContinuousLinearMap.snd ℝ E Plane
  let L (i : ι) : E × Plane →L[ℝ] E :=
    (sf.comp pf).prod (ps + ss.comp pf + (ρ / ε i) • sf.comp pf)
  let G (i : ι) := F i ∘ L i
  let shift (i : ι) (p : E) := p.2 + (ρ / ε i) • p.1
  have hL (i : ι) (p : E × Plane) : L i p = (p.1.1, p.2 + shift i p.1) := by
    change (p.1.1, (p.2 + p.1.2) + (ρ / ε i) • p.1.1) = _
    rw [add_assoc]
  have hG i : ContDiff ℝ ∞ (G i) := (hF i).comp (L i).contDiff
  have hpG₁ i (p : E) t : Function.Periodic (fun s ↦ G i (p, s, t)) T₂ := by
    intro s
    change F i (L i (p, s + T₂, t)) = F i (L i (p, s, t))
    rw [hL, hL]
    change F i (p.1, (s + T₂) + (shift i p).1, t + (shift i p).2) =
      F i (p.1, s + (shift i p).1, t + (shift i p).2)
    rw [add_right_comm s]
    exact hpF₁ i p.1 (t + (shift i p).2) (s + (shift i p).1)
  have hpG₂ i (p : E) s : Function.Periodic (fun t ↦ G i (p, s, t)) T₂ := by
    intro t
    change F i (L i (p, s, t + T₂)) = F i (L i (p, s, t))
    rw [hL, hL]
    change F i (p.1, s + (shift i p).1, (t + T₂) + (shift i p).2) =
      F i (p.1, s + (shift i p).1, t + (shift i p).2)
    rw [add_right_comm t]
    exact hpF₂ i p.1 (s + (shift i p).1) (t + (shift i p).2)
  have hLn i : ‖L i‖ ≤ (2 + |ρ|) * (ε i)⁻¹ := by
    have h₁ : 1 ≤ (ε i)⁻¹ := (one_le_inv₀ (hε i)).mpr (hε₁ i)
    have h₂ : ‖ρ / ε i‖ = |ρ| * (ε i)⁻¹ := by
      rw [Real.norm_eq_abs, div_eq_mul_inv, abs_mul, abs_of_nonneg (inv_nonneg.mpr (hε i).le)]
    have hthree : 2 + ‖ρ / ε i‖ ≤ (2 + |ρ|) * (ε i)⁻¹ := by
      rw [h₂, add_mul]
      exact add_le_add_left (le_mul_of_one_le_right (by norm_num : (0 : ℝ) ≤ 2) h₁) _
    refine (ContinuousLinearMap.opNorm_le_bound (L i)
      (by positivity : 0 ≤ 2 + ‖ρ / ε i‖) fun w ↦ ?_).trans hthree
    rw [hL, Prod.norm_def]
    have hl : ‖w.1.1‖ ≤ ‖w‖ := (norm_fst_le w.1).trans (norm_fst_le w)
    have hr : ‖w.1.2‖ ≤ ‖w‖ := (norm_snd_le w.1).trans (norm_fst_le w)
    refine max_le (hl.trans ?_) ?_
    · exact le_mul_of_one_le_left (norm_nonneg _)
        (by linarith only [norm_nonneg (ρ / ε i)])
    · have hshift : ‖shift i w.1‖ ≤ ‖w‖ + ‖ρ / ε i‖ * ‖w‖ := by
        refine (norm_add_le _ _).trans (add_le_add hr ?_)
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left hl (norm_nonneg _)
      exact ((norm_add_le _ _).trans (add_le_add (norm_snd_le w) hshift)).trans_eq (by ring)
  have hJG (m : ℕ) : ∃ C ≥ 0, ∀ i p, p ∈ X i → ∀ α,
      ‖iteratedFDeriv ℝ m (G i) (p, α)‖ ≤ C * ε i ^ q := by
    obtain ⟨B, hB, hh⟩ := hJF m (q + m)
    refine ⟨B * (2 + |ρ|) ^ m, by positivity, fun i p hp α ↦ ?_⟩
    change ‖iteratedFDeriv ℝ m (F i ∘ L i) (p, α)‖ ≤ _
    rw [(L i).iteratedFDeriv_comp_right (hF i) (p, α) (by simp), hL]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine (mul_le_mul (hh i p.1 hp _) (pow_le_pow_left₀ (norm_nonneg _) (hLn i) m)
      (pow_nonneg (norm_nonneg _) _) (mul_nonneg hB (Real.rpow_nonneg (hε i).le _))).trans_eq ?_
    rw [Real.rpow_add (hε i), Real.rpow_natCast, mul_pow, inv_pow]
    field_simp [(hε i).ne']
  obtain ⟨D, hD, hd⟩ :=
    (exists_weighted_torusTiltLatticeCoeff_and_primitive_sum_le_of_joint_jets hG hpG₁ hpG₂
      X (fun i _ ↦ ε i ^ q) (fun i _ _ ↦ Real.rpow_nonneg (hε i).le _)
      (fun m ↦ by
        obtain ⟨B, hB, hg⟩ := hJG m
        exact ⟨B, hB, fun i p hp α _ ↦ hg i p hp α⟩) P n 0).2
  let H (i : ι) (p : E) := latticeReconstruct 1 (latticeTemporalPrimitive P
      (torusTiltLatticeCoeff (fun α ↦ G i (p, α)))) 0 0
  have hH i p (hp : p ∈ X i) : ‖iteratedFDeriv ℝ n (H i) p‖ ≤ D * ε i ^ q := by
    obtain ⟨hs, hh⟩ := hd i p hp
    simp only [pow_zero, one_mul] at hs hh
    exact ((contDiffAt_and_norm_iteratedFDeriv_reconstruct_torusTiltTemporalPrimitive_le_tsum
      (hG i) (hpG₁ i) (hpG₂ i) P n p 0).2 hs).trans hh
  have hIdent i (p : E) : inwardQuadraticTiltCorrector (ε i) c P Λ (R i) (Q i)
      p.1 (shift i p) = (H i p).re := by
    have he : (fun α ↦ G i (p, α)) = fun α ↦ F i (p.1, α + shift i p) := by
      funext α
      exact congrArg (F i) (hL i (p, α))
    unfold H
    rw [he, torusTiltLatticeCoeff_comp_add (f := fun α ↦ F i (p.1, α)) (hpF₁ i p.1) (hpF₂ i p.1),
      lattice_reconstruct_temporal_primitive_translate, zero_add]
    have hs : ContDiff ℝ ∞ (fun α ↦ (T i (p.1, α) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp ((hT i).comp (contDiff_const.prodMk contDiff_id))
    simp_rw [F, Complex.ofReal_sub,
      latticeTemporalPrimitive_torusTiltLatticeCoeff_sub_const hs (b i p.1 : ℂ) P]
    rfl
  have hSmooth i (p : E) : ContDiffAt ℝ ∞ (H i) p :=
    (contDiffAt_and_norm_iteratedFDeriv_reconstruct_torusTiltTemporalPrimitive_le_tsum
      (hG i) (hpG₁ i) (hpG₂ i) P 0 p 0).1
  refine ⟨A + ‖Complex.reCLM‖ * D, by positivity, fun i y hy ↦ ⟨?_, ?_⟩⟩
  · intro k hk
    have he : (fun z ↦ torusTiltLatticeCoeff (fun α ↦ F i (z, α)) k) =
        fun z ↦ torusTiltLatticeCoeff (fun α ↦ (T i (z, α) : ℂ)) k := by
      funext z
      have hs : ContDiff ℝ ∞ (fun α ↦ (T i (z, α) : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp ((hT i).comp (contDiff_const.prodMk contDiff_id))
      simpa only [F, Complex.ofReal_sub] using
        torusTiltLatticeCoeff_sub_const_eq_of_angle_ne_zero hs (b i z : ℂ) hk
    rw [← he]
    exact (ha i y hy k).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) hD))
      (hweight i y hy))
  · intro θ
    change ‖iteratedFDeriv ℝ n (fun p : E ↦
      ε i ^ 3 * inwardQuadraticTiltCorrector (ε i) c P Λ (R i) (Q i) p.1 (shift i p))
      (y, θ)‖ ≤ _
    simp_rw [hIdent]
    change ‖iteratedFDeriv ℝ n (fun p : E ↦ ε i ^ 3 • (Complex.reCLM ∘ H i) p) (y, θ)‖ ≤ _
    have hs := Complex.reCLM.contDiff.contDiffAt.comp (y, θ) (hSmooth i (y, θ))
    rw [iteratedFDeriv_const_smul_apply' (hs.of_le (by simp)), norm_smul,
      Real.norm_of_nonneg (pow_nonneg (hε i).le _)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (hε i).le (hε₁ i))).trans ?_
    refine (Complex.reCLM.norm_iteratedFDeriv_comp_left (hSmooth i (y, θ)) (by simp)).trans ?_
    calc
      _ ≤ ‖Complex.reCLM‖ * (D * ε i ^ q) :=
        mul_le_mul_of_nonneg_left (hH i (y, θ) hy) (norm_nonneg _)
      _ ≤ _ := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA) (hweight i y hy)

end Height

section Taper

/-- Below the flat part of the radial taper, subtraction of the velocity
computed with the same tapered slow potential cancels the radial background
and leaves precisely the physical fast velocity. The identity holds as a
one-sided germ, so it also preserves jets at the initial radius. -/
theorem InwardSequenceStage.eventually_physicalVelocity_sub_taperedSlow
    {N Λ : ℕ} {a aStar J D d ε K : ℝ}
    (P : InwardPacketData N Λ aStar J D d)
    (S : InwardSequenceStage a (fun _ : Unit ↦ P.count))
    (A : IncidentLabels N Λ) (r : ℕ) {Gb : ℝ → ℝ}
    (hGb : ContDiffOn ℝ ∞ Gb (Ici a))
    (hF : ∀ k j, j ≤ r + 2 → RapidProfile a univ (S.fast () k j).representative)
    {z : InwardSpherePoint} (hz : z.1 / K < 1 / 4) :
    (fun w ↦ S.physicalVelocity P A r ε K Gb w -
      inwardGraphRadial a (inwardTaperedGraph K Gb (S.physicalSlow P r ε)) w) =ᶠ[
        𝓝[inwardSphereDomain a] z]
    (fun w ↦ inwardSphereVelocity a (S.sphereCorrection P A r ε) (inwardSphereUnitCoordinates J w) -
      inwardSphereVelocity a (S.sphereSlow P r ε) (inwardSphereUnitCoordinates J w)) := by
  let F := S.sphereCorrection P A r ε
  let H := S.sphereSlow P r ε
  let s := inwardSphereDomain a
  let U := S.physicalCorrection P A r ε
  let V := S.physicalSlow P r ε
  have hpt : ContDiffOn ℝ ∞ U s := S.contDiffOn_physicalCorrection P A r ε hF
  have hsl : ContDiffOn ℝ ∞ V s := S.contDiffOn_physicalSlow P r ε
  have hH : ContDiffOn ℝ ∞ H s := S.contDiffOn_sphereSlow P r ε
  have hfs : ContDiffOn ℝ ∞ F s := hH.add (ContDiffOn.sum fun k _ ↦
    S.contDiffOn_sphereTaperedFast P A r ε k (hF k))
  have ho : IsOpen {w : InwardSpherePoint | w.1 / K < 1 / 4} :=
    isOpen_lt (continuous_fst.div_const _) continuous_const
  have htaper : ∀ᶠ w in 𝓝[s] z, w.1 / K < 1 / 4 :=
    (show ∀ᶠ w in 𝓝 z, w.1 / K < 1 / 4 from ho.mem_nhds hz).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin (s := s), htaper] with w hw ht
  have hw' : inwardSphereUnitCoordinates J w ∈ s := ⟨hw.1, mem_univ _⟩
  have hc : inwardRadialCutoff (w.1 / K) = 1 := inwardRadialCutoff_eq_one (le_of_lt ht)
  have hc' : deriv inwardRadialCutoff (w.1 / K) = 0 := by
    have he : inwardRadialCutoff =ᶠ[𝓝 (w.1 / K)] (fun _ ↦ 1) := by
      filter_upwards [Iio_mem_nhds ht] with t h
      exact inwardRadialCutoff_eq_one h.le
    rw [he.deriv_eq, deriv_const]
  change inwardGraphRadial a (inwardTaperedGraph K Gb U) w -
    inwardGraphRadial a (inwardTaperedGraph K Gb V) w = _
  rw [inwardGraphRadial_tapered hGb hpt hw.1, inwardGraphRadial_tapered hGb hsl hw.1]
  simp only [hc, hc', zero_div, mul_zero, zero_mul, add_zero, one_mul, add_sub_add_left_eq_sub]
  rw [inwardGraphRadial_eq_derivWithin hpt hw.1, inwardGraphRadial_eq_derivWithin hsl hw.1,
    inwardSphereVelocity_eq_derivWithin (hfs.differentiableOn (by simp)) hw',
    inwardSphereVelocity_eq_derivWithin (hH.differentiableOn (by simp)) hw']
  let line (t : ℝ) : InwardSpherePoint := (t, w.2)
  let line' (t : ℝ) : InwardSpherePoint := (t, (inwardSphereUnitCoordinates J w).2)
  have hm : MapsTo line (Ici a) s := fun _ ht' ↦ ⟨ht', mem_univ _⟩
  have hm' : MapsTo line' (Ici a) s := fun _ ht' ↦ ⟨ht', mem_univ _⟩
  have hd : DifferentiableOn ℝ line (Ici a) :=
    (differentiable_id.prodMk (differentiable_const _)).differentiableOn
  have hd' : DifferentiableOn ℝ line' (Ici a) :=
    (differentiable_id.prodMk (differentiable_const _)).differentiableOn
  change 2 * derivWithin (U ∘ line) (Ici a) w.1 -
    2 * derivWithin (V ∘ line) (Ici a) w.1 =
    2 * derivWithin (F ∘ line') (Ici a) w.1 -
    2 * derivWithin (H ∘ line') (Ici a) w.1
  rw [← mul_sub, ← mul_sub, ← derivWithin_sub
    (((hpt.differentiableOn (by simp)).comp hd hm) _ hw.1)
    (((hsl.differentiableOn (by simp)).comp hd hm) _ hw.1),
    ← derivWithin_sub (((hfs.differentiableOn (by simp)).comp hd' hm') _ hw.1)
      (((hH.differentiableOn (by simp)).comp hd' hm') _ hw.1)]
  congr 2
  funext t
  change V (line t) + (F (line' t) - H (line' t)) - V (line t) = _
  exact add_sub_cancel_left _ _

end Taper

namespace InwardSequenceStage

open SlowProfile

local notation "baseTime" => (fun e : ℝ ↦ 1 - e ^ (1 / 8 : ℝ))

/-- The history's exterior jet estimate controls the fast part of the actual
tapered graph velocity at every radius below the radial taper transition. -/
theorem History.exists_uniform_physicalVelocity_sub_taperedSlow_exterior_jets
    {ι : Type*} {ε J D D₁ : ι → ℝ} {aStar d : ℝ} {N Λ M : ℕ}
    {hN : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ} {ℓ : ℝ}
    (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) d)
    {p : ∀ u k, InitialProfile (baseTime (ε u)) (incidentLabels hN hΛ) ((P u).envelope k)}
    {S : ∀ u, ℕ → InwardSequenceStage (baseTime (ε u)) (fun _ : Unit ↦ (P u).count)}
    (hist : ∀ u, History (fun _ : Unit ↦ P u) (fun _ ↦ D₁ u) hN hΛ
      (fun _ ↦ p u) c ℓ M (S u))
    (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1)
    (hd : 0 < d) (hdD : ∀ u, d ≤ D u) (hDge : ∀ u, 1 ≤ D u)
    (hJ : ∀ u, 12 * D u ≤ J u)
    (hc : c 0 = 1)
    (hrec : ∀ (n : ℕ), 0 < n →
      (n : ℝ) * radialStationaryLogCoeff c n = c n - (if n = 1 then 2 else 0))
    (hforcing : ∀ u k, let A := incidentLabels hN hΛ
      resonantModes A.P A.d Λ (firstInwardForcing A.P A.d Λ (p u k).F0 (p u k).qIn) = 0)
    (hquarter : ∀ u k (j : AngularIndex N), ∀ t ∈ Ici (baseTime (ε u)), ∀ y,
      |angularTemporal N j * incidentAmplitude N Λ ((P u).envelope k) y *
        burgIntegral (angularDamping N Λ j) t| ≤ 1 / 4)
    (H₀ : ∀ u, InwardSmoothBackground (baseTime (ε u)))
    (hinit : ∀ u (ha : 0 ≤ baseTime (ε u)),
      let a := baseTime (ε u)
      let A := incidentLabels hN hΛ
      let Gb := radialPotentialCoeff a c ℓ
      let V := fun k (_ : ℕ) ↦ (H₀ u).chart ((P u).centers k)
        (P u).chart_pos (P u).chart_lt (P u).chart_inside
      let F := fun k ↦ (p u k).firstInwardInput
      let R := fun k ↦ inwardResonantKnownResidual A ℓ 2 (F k) (V k) Gb
      ∃ hR : ∀ k, RapidProfile a univ (R k).representative,
        let G := fun k ↦ inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ 2
          (inwardAxialPotentialUpdate A.P A.d Λ 2 (F k) (V k) Gb) (V k) Gb
          (IncidentLabels.incidentTransportVelocity hN hΛ ((P u).envelope_smooth k)
            ((P u).envelope_compact k) (hquarter u k) ha (hR k))
        S u 0 = initial (fun _ : Unit ↦ P u) (fun _ ↦ p u)
          (fun _ k ↦ G k 1) (fun _ k ↦ G k 2) (fun _ ↦ H₀ u))
    (hD₁ : ∀ u, 1 ≤ D₁ u) (hscale : ∀ u, D₁ u ≤ ε u ^ (-(1 / 128 : ℝ)))
    (hbound : ∀ n j s : ℕ, ∃ B ≥ (0 : ℝ), ∀ r ≤ M, ∀ u k m, m ≤ r + 2 →
      ∀ i ≤ n, ∀ l ≤ j, ∀ z : profileDomain (baseTime (ε u)),
        profileSlowWeight (tsupport ((P u).envelope k)) 0 s z *
          ((S u r).fast () k m).jetSeminorm i l z ≤ B * D₁ u ^ (8 * m))
    (K : ι → ℝ) (Gb : ι → ℝ → ℝ) (hGb : ∀ i, ContDiffOn ℝ ∞ (Gb i) (Ici (baseTime (ε i)))) :
    ∃ δ > (0 : ℝ), ∀ (n : ℕ) (q : ℝ), ∃ C ≥ (0 : ℝ),
      ∀ u, ε u ≤ δ → ∀ r ≤ M, ∀ (v : UnitSphere) (t : ℝ) (θ : ℝ × ℝ),
        baseTime (ε u) ≤ t → |t - 1| ≤ ε u ^ (1 / 8 : ℝ) → t / K u < 1 / 4 →
        (∀ k p, p ∈ (P u).packets k → (d / 10 + 1) / J u ≤ dist v p) →
        ‖iteratedFDerivWithin ℝ n (fun w ↦
          (S u r).physicalVelocity (P u) (incidentLabels hN hΛ) r (ε u) (K u) (Gb u) w -
          inwardGraphRadial (baseTime (ε u)) (inwardTaperedGraph (K u) (Gb u)
            ((S u r).physicalSlow (P u) r (ε u))) w)
          (inwardSphereDomain (baseTime (ε u))) (t, J u • (v : Space), θ)‖ ≤ C * ε u ^ q := by
  obtain ⟨δ, hδ, hb⟩ := History.exists_uniform_sphereCorrection_packet_exterior_jets
    P hist hε hε₁ hd hdD hDge hJ hc hrec hforcing hquarter H₀ hinit hD₁ hscale hbound
  refine ⟨δ, hδ, fun n q ↦ ?_⟩
  obtain ⟨C, hC, h⟩ := hb n q
  refine ⟨C, hC, fun u hu r hr v t θ ht htw hK hv ↦ ?_⟩
  have ha : 0 ≤ baseTime (ε u) :=
    sub_nonneg.mpr (Real.rpow_le_one (hε u).le (hε₁ u) (by norm_num))
  have hF k j (hj : j ≤ r + 2) :=
    ((hist u).bounds r hr).rapid_sphere_fast (P u) (S u r) ha k hj
  have he := (S u r).eventually_physicalVelocity_sub_taperedSlow (P u)
    (incidentLabels hN hΛ) r (ε := ε u) (hGb u) hF
    (z := (t, J u • (v : Space), θ)) hK
  have hm : (t, J u • (v : Space), θ) ∈ inwardSphereDomain (baseTime (ε u)) :=
    ⟨ht, mem_univ _⟩
  rw [he.iteratedFDerivWithin_eq (he.eq_of_nhdsWithin hm) n]
  exact (h u hu r hr v t θ ht htw hv).2

end InwardSequenceStage

/-- Pulling back a rapid exterior estimate through charts with polynomial
derivative losses preserves every power of epsilon. Only the image point
must be in the estimating set. -/
theorem exists_rapid_exterior_comp_jets_of_polynomial_chart
    {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ε : ι → ℝ} (hε : ∀ i, 0 < ε i) (hε₁ : ∀ i, ε i ≤ 1)
    (U X : ι → Set E) (V : ι → Set F) (hU : ∀ i, IsOpen (U i)) (hX : ∀ i, X i ⊆ U i)
    (hV : ∀ i, UniqueDiffOn ℝ (V i)) {f : ι → F → ℝ} {g : ι → E → F}
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) (V i)) (hg : ∀ i, ContDiffOn ℝ ∞ (g i) (U i))
    (hmap : ∀ i, MapsTo (g i) (U i) (V i))
    (hfast : ∀ (n : ℕ) (q : ℝ), ∃ B ≥ 0, ∀ i x, x ∈ X i →
      ‖iteratedFDerivWithin ℝ n (f i) (V i) (g i x)‖ ≤ B * ε i ^ q)
    (hchart : ∀ n : ℕ, ∃ (C : ℝ) (a : ℕ), 1 ≤ C ∧ ∀ k ≤ n, 0 < k →
      ∀ i x, x ∈ X i → ‖iteratedFDeriv ℝ k (g i) x‖ ≤ C * (ε i)⁻¹ ^ a)
    (n : ℕ) (q : ℝ) :
    ∃ C ≥ 0, ∀ i x, x ∈ X i →
      ‖iteratedFDeriv ℝ n (f i ∘ g i) x‖ ≤ C * ε i ^ q := by
  classical
  obtain ⟨C, a, hC, hc⟩ := hchart n
  choose B hB hb using fun k : ℕ ↦ hfast k (q + (a * n : ℕ))
  let B' := ∑ k ∈ Finset.range (n + 1), B k
  have hB' : 0 ≤ B' := Finset.sum_nonneg fun k _ ↦ hB k
  refine ⟨(n.factorial : ℝ) * B' * C ^ n, by positivity, fun i x hx ↦ ?_⟩
  have he : 1 ≤ (ε i)⁻¹ := (one_le_inv₀ (hε i)).mpr (hε₁ i)
  have hsize : 1 ≤ C * (ε i)⁻¹ ^ a :=
    one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ he)
  have hxU := hX i hx
  have h := norm_iteratedFDerivWithin_comp_le (hf i) (hg i) (n := n) (by simp)
    (hV i) (hU i).uniqueDiffOn (hmap i) hxU
    (C := B' * ε i ^ (q + (a * n : ℕ))) (D := C * (ε i)⁻¹ ^ a)
    (fun k hk ↦ (hb k i x hx).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun l _ ↦ hB l) (Finset.mem_range_succ_iff.mpr hk))
      (Real.rpow_nonneg (hε i).le _)))
    (fun k hk hkn ↦ by
      rw [iteratedFDerivWithin_of_isOpen _ (hU i) hxU]
      exact (hc k hkn (by omega) i x hx).trans (by
        simpa only [pow_one] using (pow_le_pow_right₀ hsize hk)))
  rw [iteratedFDerivWithin_of_isOpen _ (hU i) hxU] at h
  refine h.trans_eq ?_
  rw [Real.rpow_add (hε i), Real.rpow_natCast, mul_pow, ← pow_mul]
  calc
    _ = ((n.factorial : ℝ) * B' * C ^ n * ε i ^ q) *
        (ε i ^ (a * n) * (ε i)⁻¹ ^ (a * n)) := by ring
    _ = _ := by rw [← mul_pow, mul_inv_cancel₀ (hε i).ne', one_pow, mul_one]

/-- The normalized quadratic tilt on the packet exterior has rapid weighted
nonzero modes, and the actual cubic height correction has rapid mixed
spatial and angular jets after restoring the physical phase. -/
theorem exists_rapid_inwardPacket_exterior_tilt_and_cubic_jets
    {ι : Type*} {N Λ : ℕ} {aStar d c : ℝ} {ε J D : ι → ℝ}
    (P : ∀ i, InwardPacketData N Λ aStar (J i) (D i) d)
    (k : ∀ i, Fin (P i).count)
    (R : ι → ℝ × InwardTraceParameters → ℝ) (S : ι → ℝ × (ℝ × ℝ) → ℝ)
    (hε : ∀ i, 0 < ε i) (hε₁ : ∀ i, ε i ≤ 1)
    (hR : ∀ i, ContDiff ℝ ∞ (R i)) (hS : ∀ i, ContDiff ℝ ∞ (S i)) :
    let B i := 1 + ε i ^ 2 * c
    let Q i (z : InwardTraceParameters) :=
      angularPotential N (incidentAmplitude N Λ ((P i).envelope (k i)) z.1) z.2
    let V i (z : InwardTraceParameters) := R i (B i, z)
    let W i (z : InwardTraceParameters) := S i (B i, z.1)
    let X (i : ι) : Set (ℝ × ℝ) := {y | ∃ v : UnitSphere,
      (∀ j p, p ∈ (P i).packets j → (d / 10 + 1) / J i ≤ dist v p) ∧
      dist v ((P i).centers (k i)) ≤ 4 * D i / J i ∧
      y = frameProjection ((P i).centers (k i)) (J i • (v : Space))}
    let T i := inwardQuadraticNormalizedTilt (ε i) c (10 * N) Λ (R i) (Q i)
    (∀ i y, S i (B i, y) ≠ 0) →
    (∀ i, ContDiff ℝ ∞ (T i)) →
    (∀ i y t, Function.Periodic (fun s ↦ T i (y, s, t)) (2 * Real.pi)) →
    (∀ i y s, Function.Periodic (fun t ↦ T i (y, s, t)) (2 * Real.pi)) →
    (∀ i y, y ∈ X i → ∀ θ, V i (y, θ) ≠ 0 ∧ W i (y, θ) ≠ 0) →
    (∀ n : ℕ, ∃ (C : ℝ) (b : ℕ), 0 ≤ C ∧ ∀ i y, y ∈ X i → ∀ θ,
      ‖iteratedFDeriv ℝ n (V i) (y, θ)‖ ≤ C * (ε i)⁻¹ ^ b ∧
      ‖iteratedFDeriv ℝ n (W i) (y, θ)‖ ≤ C * (ε i)⁻¹ ^ b) →
    (∃ (C : ℝ) (b : ℕ), 0 ≤ C ∧ ∀ i y, y ∈ X i → ∀ θ,
      |(V i (y, θ))⁻¹| ≤ C * (ε i)⁻¹ ^ b ∧
      |(W i (y, θ))⁻¹| ≤ C * (ε i)⁻¹ ^ b) →
    (∀ (n : ℕ) (q : ℝ), ∃ C ≥ 0, ∀ i y, y ∈ X i → ∀ θ,
      ‖iteratedFDeriv ℝ n (V i - W i) (y, θ)‖ ≤ C * ε i ^ q) →
    ∀ (n j : ℕ) (q : ℝ), ∃ C ≥ 0, ∀ i y, y ∈ X i →
      (∀ k' : WaveLattice, k'.1 ≠ 0 →
        latticeWeight k' ^ j * ‖iteratedFDeriv ℝ n (fun z ↦
          torusTiltLatticeCoeff (fun α ↦ (T i (z, α) : ℂ)) k') y‖ ≤ C * ε i ^ q) ∧
      ∀ θ, ‖iteratedFDeriv ℝ n (fun p : InwardTraceParameters ↦
        ε i ^ 3 * inwardQuadraticTiltCorrector (ε i) c (10 * N) Λ (R i) (Q i)
          p.1 (p.2 + (((Λ : ℝ) / ↑(10 * N : ℕ)) / ε i) • p.1)) (y, θ)‖ ≤ C * ε i ^ q := by
  intro B Q V W X T hS₀ hT hp₁ hp₂ hne hpoly hmargin hfast
  let b i (y : ℝ × ℝ) := (B i - (S i (B i, y))⁻¹) / ε i ^ 2
  have hb i : ContDiff ℝ ∞ (b i) :=
    (contDiff_const.sub (((hS i).comp (contDiff_const.prodMk contDiff_id)).inv
      (hS₀ i))).div_const _
  exact exists_rapid_inwardQuadraticTilt_mode_and_cubic_jets hε hε₁ c
    ((Λ : ℝ) / ↑(10 * N : ℕ)) (10 * N) Λ R Q b X hb hT hp₁ hp₂
    (exists_rapid_inwardQuadraticNormalizedTilt_sub_slow_jets P k R S hε hε₁ hR hS
      hne hpoly hmargin hfast)

/-- The inverse angular translation in the physical frame chart costs at most
one inverse power of epsilon in each positive-order derivative. -/
theorem exists_norm_iteratedFDeriv_inwardExteriorChart_le (m : ℕ) (hm : 0 < m) (ρ : ℝ) :
    ∃ C ≥ 0, ∀ (p : UnitSphere) {J ε : ℝ}, 1 ≤ J → 0 < ε → ε ≤ 1 →
      ∀ B : ℝ, ∀ z : InwardTraceParameters, frameChartPlanarNorm z.1 ≤ J / 2 →
        ‖iteratedFDeriv ℝ m (fun w : InwardTraceParameters ↦
          (B, frameChart p J w.1, w.2 - (ρ / ε) • w.1)) z‖ ≤ C * ε⁻¹ := by
  obtain ⟨C, hC, hb⟩ := exists_norm_iteratedFDeriv_frameChart_le_of_one_le m hm
  refine ⟨C + (1 + |ρ|), by positivity, fun p J ε hJ hε hε₁ B z hz ↦ ?_⟩
  let sf := ContinuousLinearMap.fst ℝ (ℝ × ℝ) (ℝ × ℝ)
  let ss := ContinuousLinearMap.snd ℝ (ℝ × ℝ) (ℝ × ℝ)
  let L := ss - (ρ / ε) • sf
  let F := frameChart p J
  let U := frameChartDisk J
  let V := sf ⁻¹' U
  have hu : IsOpen U := isOpen_frameChartDisk (zero_le_one.trans hJ)
  have hv : IsOpen V := hu.preimage sf.continuous
  have hzu : sf z ∈ U := lt_of_le_of_lt hz (by linarith)
  have hF : ContDiffOn ℝ ∞ F U := contDiffOn_frameChart p J
  have hzF : ContDiffAt ℝ ∞ (F ∘ sf) z :=
    ((hF.comp_continuousLinearMap sf) z hzu).contDiffAt (hv.mem_nhds hzu)
  have hFj : ‖iteratedFDeriv ℝ m (F ∘ sf) z‖ ≤ C := by
    have he := sf.iteratedFDerivWithin_comp_right hF hu.uniqueDiffOn hv.uniqueDiffOn hzu
      (i := m) (by simp)
    rw [iteratedFDerivWithin_of_isOpen _ hv hzu, iteratedFDerivWithin_of_isOpen _ hu hzu] at he
    rw [he]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
      (ContinuousLinearMap.norm_fst_le _ _ _))).trans (hb p hJ _ hz)
  have hL : ‖L‖ ≤ (1 + |ρ|) * ε⁻¹ := by
    have he : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε₁
    have hh : ‖ρ / ε‖ = |ρ| * ε⁻¹ := by
      rw [Real.norm_eq_abs, div_eq_mul_inv, abs_mul, abs_of_nonneg (inv_nonneg.mpr hε.le)]
    calc
      ‖L‖ ≤ ‖ss‖ + ‖(ρ / ε) • sf‖ := norm_sub_le _ _
      _ ≤ 1 + ‖ρ / ε‖ := by
        rw [norm_smul]
        exact add_le_add (ContinuousLinearMap.norm_snd_le _ _ _)
          (mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_fst_le _ _ _))
      _ ≤ (1 + |ρ|) * ε⁻¹ := by rw [hh, add_mul, one_mul]; exact add_le_add_left he _
  have hLj : ‖iteratedFDeriv ℝ m (fun w ↦ L w) z‖ ≤ (1 + |ρ|) * ε⁻¹ := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ (fun w ↦ L w) = fun _ ↦ L from
      funext fun _ ↦ L.fderiv]
    by_cases hk : k = 0
    · subst k
      rw [norm_iteratedFDeriv_zero]
      exact hL
    · rw [iteratedFDeriv_const_of_ne hk, Pi.zero_apply, norm_zero]
      positivity
  change ‖iteratedFDeriv ℝ m (fun w : InwardTraceParameters ↦ (B, (F ∘ sf) w, L w)) z‖ ≤ _
  have hLc : ContDiffAt ℝ ∞ (fun w ↦ L w) z := L.contDiff.contDiffAt
  rw [iteratedFDeriv_prodMk contDiffAt_const (hzF.prodMk hLc) (by simp),
    iteratedFDeriv_prodMk hzF hLc (by simp), iteratedFDeriv_const_of_ne hm.ne', Pi.zero_apply]
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun w ↦ ?_
  simp only [ContinuousMultilinearMap.prod_apply, zero_apply,
    Prod.norm_mk, norm_zero]
  rw [max_eq_right (le_max_of_le_left (norm_nonneg _))]
  apply max_le
  · refine ((iteratedFDeriv ℝ m (F ∘ sf) z).le_opNorm w).trans ?_
    apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
    exact hFj.trans ((le_mul_of_one_le_right hC ((one_le_inv₀ hε).mpr hε₁)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (inv_nonneg.mpr hε.le)))
  · exact ((iteratedFDeriv ℝ m (fun w ↦ L w) z).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (hLj.trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hC) (inv_nonneg.mpr hε.le))) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))

/-- Physical exterior velocity jets transfer to the packet frame at the
quadratic radius, with the actual inverse spatial phase translation. -/
theorem exists_rapid_packet_exterior_chart_jets
    {ι : Type*} {N Λ : ℕ} {aStar d : ℝ} {ε J D a B : ι → ℝ}
    (P : ∀ i, InwardPacketData N Λ aStar (J i) (D i) d) (k : ∀ i, Fin (P i).count)
    (hε : ∀ i, 0 < ε i) (hε₁ : ∀ i, ε i ≤ 1) (hJ : ∀ i, 12 * D i ≤ J i)
    (hB : ∀ i, a i ≤ B i)
    (ρ : ℝ) (F : ι → InwardSpherePoint → ℝ)
    (hF : ∀ i, ContDiffOn ℝ ∞ (F i) (inwardSphereDomain (a i)))
    (hfast : ∀ (n : ℕ) (q : ℝ), ∃ C ≥ 0, ∀ i (v : UnitSphere) θ,
      (∀ j p, p ∈ (P i).packets j → (d / 10 + 1) / J i ≤ dist v p) →
      ‖iteratedFDerivWithin ℝ n (F i) (inwardSphereDomain (a i))
        (B i, J i • (v : Space), θ)‖ ≤ C * ε i ^ q)
    (n : ℕ) (q : ℝ) :
    ∃ C ≥ 0, ∀ i (v : UnitSphere) θ,
      (∀ j p, p ∈ (P i).packets j → (d / 10 + 1) / J i ≤ dist v p) →
      dist v ((P i).centers (k i)) ≤ 4 * D i / J i →
      ‖iteratedFDeriv ℝ n (fun z : InwardTraceParameters ↦ F i
        (B i, frameChart ((P i).centers (k i)) (J i) z.1, z.2 - (ρ / ε i) • z.1))
          (frameProjection ((P i).centers (k i)) (J i • (v : Space)), θ)‖ ≤ C * ε i ^ q := by
  classical
  let U i : Set InwardTraceParameters := Prod.fst ⁻¹' frameChartDisk (J i)
  let X i : Set InwardTraceParameters := {z | ∃ v : UnitSphere,
    (∀ j p, p ∈ (P i).packets j → (d / 10 + 1) / J i ≤ dist v p) ∧
    dist v ((P i).centers (k i)) ≤ 4 * D i / J i ∧
    z.1 = frameProjection ((P i).centers (k i)) (J i • (v : Space))}
  let g i (z : InwardTraceParameters) :=
    (B i, frameChart ((P i).centers (k i)) (J i) z.1, z.2 - (ρ / ε i) • z.1)
  have hJ₀ i : 0 < J i := zero_lt_one.trans_le (P i).radius_ge_one
  have hhalf i z (hz : z ∈ X i) : frameChartPlanarNorm z.1 ≤ J i / 2 := by
    obtain ⟨v, _, hv, hx⟩ := hz
    rw [hx]
    refine (frameChart_planarNorm_le_chord ((P i).centers (k i)) (J i) _).trans ?_
    rw [InwardSequenceStage.frameChart_frameProjection_of_mem_inward_taper (P i) (k i) v hv,
      ← smul_sub, norm_smul, Real.norm_of_nonneg (hJ₀ i).le, ← dist_eq_norm]
    refine (mul_le_mul_of_nonneg_left hv (hJ₀ i).le).trans ?_
    rw [mul_div_cancel₀ _ (hJ₀ i).ne']
    linarith only [hJ i, (hJ₀ i).le]
  have hU i : IsOpen (U i) := (isOpen_frameChartDisk (hJ₀ i).le).preimage continuous_fst
  have hX i : X i ⊆ U i := fun z hz ↦ (hhalf i z hz).trans_lt (half_lt_self (hJ₀ i))
  have hg i : ContDiffOn ℝ ∞ (g i) (U i) :=
    contDiffOn_const.prodMk
      (((contDiffOn_frameChart _ _).comp contDiff_fst.contDiffOn (fun _ hz ↦ hz)).prodMk
        (contDiff_snd.sub (contDiff_fst.const_smul _)).contDiffOn)
  have hm i : MapsTo (g i) (U i) (inwardSphereDomain (a i)) := fun _ _ ↦ ⟨hB i, mem_univ _⟩
  have hfast' (m : ℕ) (p : ℝ) : ∃ C ≥ 0, ∀ i z, z ∈ X i →
      ‖iteratedFDerivWithin ℝ m (F i) (inwardSphereDomain (a i)) (g i z)‖ ≤ C * ε i ^ p := by
    obtain ⟨C, hC, hc⟩ := hfast m p
    refine ⟨C, hC, fun i z hz ↦ ?_⟩
    obtain ⟨v, hv, hk, hx⟩ := hz
    have he := InwardSequenceStage.frameChart_frameProjection_of_mem_inward_taper (P i) (k i) v hk
    have hgz : g i z = (B i, J i • (v : Space), z.2 - (ρ / ε i) • z.1) := by
      change (B i, frameChart ((P i).centers (k i)) (J i) z.1, _) = _
      rw [← he, ← hx]
    rw [hgz]
    exact hc i v _ hv
  choose C hC hc using fun m ↦ exists_norm_iteratedFDeriv_inwardExteriorChart_le (m + 1)
    (Nat.succ_pos m) ρ
  have hchart m : ∃ (A : ℝ) (b : ℕ), 1 ≤ A ∧ ∀ l ≤ m, 0 < l →
      ∀ i z, z ∈ X i → ‖iteratedFDeriv ℝ l (g i) z‖ ≤ A * (ε i)⁻¹ ^ b := by
    refine ⟨1 + ∑ l ∈ Finset.range (m + 1), C l, 1,
      le_add_of_nonneg_right (Finset.sum_nonneg fun l _ ↦ hC l), ?_⟩
    intro l hl hpos i z hz
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [pow_one]
    refine (hc j ((P i).centers (k i)) (P i).radius_ge_one (hε i) (hε₁ i)
      (B i) z (hhalf i z hz)).trans ?_
    exact mul_le_mul_of_nonneg_right ((Finset.single_le_sum (fun l _ ↦ hC l)
      (Finset.mem_range.mpr (by omega))).trans (le_add_of_nonneg_left zero_le_one))
      (inv_nonneg.mpr (hε i).le)
  obtain ⟨A, hA, ha⟩ := exists_rapid_exterior_comp_jets_of_polynomial_chart hε hε₁
    U X (fun i ↦ inwardSphereDomain (a i)) hU hX
    (fun i ↦ uniqueDiffOn_inwardSphereDomain (a i)) hF hg hm hfast' hchart n q
  exact ⟨A, hA, fun i v θ hv hk ↦ ha i _ ⟨v, hv, hk, rfl⟩⟩

namespace InwardSequenceStage

open SlowProfile

local notation "baseTime" => (fun e : ℝ ↦ 1 - e ^ (1 / 8 : ℝ))

/-- The actual full and tapered slow velocities have rapidly small mixed
difference jets in the exterior frame at the quadratic radius. This includes
the inverse angular translation needed before taking torus coefficients. -/
theorem History.exists_uniform_physicalVelocity_sub_taperedSlow_exterior_chart_jets
    {ι : Type*} {ε J D D₁ : ι → ℝ} {aStar d : ℝ} {N Λ M : ℕ}
    {hN : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ} {ℓ : ℝ}
    (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) d)
    {p : ∀ u k, InitialProfile (baseTime (ε u)) (incidentLabels hN hΛ) ((P u).envelope k)}
    {S : ∀ u, ℕ → InwardSequenceStage (baseTime (ε u)) (fun _ : Unit ↦ (P u).count)}
    (hist : ∀ u, History (fun _ : Unit ↦ P u) (fun _ ↦ D₁ u) hN hΛ
      (fun _ ↦ p u) c ℓ M (S u))
    (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1)
    (hd : 0 < d) (hdD : ∀ u, d ≤ D u) (hDge : ∀ u, 1 ≤ D u)
    (hJ : ∀ u, 12 * D u ≤ J u)
    (hc : c 0 = 1)
    (hrec : ∀ (n : ℕ), 0 < n →
      (n : ℝ) * radialStationaryLogCoeff c n = c n - (if n = 1 then 2 else 0))
    (hforcing : ∀ u k, let A := incidentLabels hN hΛ
      resonantModes A.P A.d Λ (firstInwardForcing A.P A.d Λ (p u k).F0 (p u k).qIn) = 0)
    (hquarter : ∀ u k (j : AngularIndex N), ∀ t ∈ Ici (baseTime (ε u)), ∀ y,
      |angularTemporal N j * incidentAmplitude N Λ ((P u).envelope k) y *
        burgIntegral (angularDamping N Λ j) t| ≤ 1 / 4)
    (H₀ : ∀ u, InwardSmoothBackground (baseTime (ε u)))
    (hinit : ∀ u (ha : 0 ≤ baseTime (ε u)),
      let a := baseTime (ε u)
      let A := incidentLabels hN hΛ
      let Gb := radialPotentialCoeff a c ℓ
      let V := fun k (_ : ℕ) ↦ (H₀ u).chart ((P u).centers k)
        (P u).chart_pos (P u).chart_lt (P u).chart_inside
      let F := fun k ↦ (p u k).firstInwardInput
      let R := fun k ↦ inwardResonantKnownResidual A ℓ 2 (F k) (V k) Gb
      ∃ hR : ∀ k, RapidProfile a univ (R k).representative,
        let G := fun k ↦ inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ 2
          (inwardAxialPotentialUpdate A.P A.d Λ 2 (F k) (V k) Gb) (V k) Gb
          (IncidentLabels.incidentTransportVelocity hN hΛ ((P u).envelope_smooth k)
            ((P u).envelope_compact k) (hquarter u k) ha (hR k))
        S u 0 = initial (fun _ : Unit ↦ P u) (fun _ ↦ p u)
          (fun _ k ↦ G k 1) (fun _ k ↦ G k 2) (fun _ ↦ H₀ u))
    (hD₁ : ∀ u, 1 ≤ D₁ u) (hscale : ∀ u, D₁ u ≤ ε u ^ (-(1 / 128 : ℝ)))
    (hbound : ∀ n j s : ℕ, ∃ B ≥ (0 : ℝ), ∀ r ≤ M, ∀ u k m, m ≤ r + 2 →
      ∀ i ≤ n, ∀ l ≤ j, ∀ z : profileDomain (baseTime (ε u)),
        profileSlowWeight (tsupport ((P u).envelope k)) 0 s z *
          ((S u r).fast () k m).jetSeminorm i l z ≤ B * D₁ u ^ (8 * m))
    (K : ι → ℝ) (Gb : ι → ℝ → ℝ) (hGb : ∀ i, ContDiffOn ℝ ∞ (Gb i) (Ici (baseTime (ε i))))
    (k : ∀ i, Fin (P i).count) (r : ι → ℕ) (hr : ∀ i, r i ≤ M)
    (hflat : ∀ i, (1 + ε i ^ 2 * c 0) / K i < 1 / 4) :
    ∃ δ > (0 : ℝ), ∀ (n : ℕ) (q : ℝ), ∃ C ≥ 0, ∀ i, ε i ≤ δ →
      ∀ (v : UnitSphere) (θ : ℝ × ℝ),
        (∀ j p, p ∈ (P i).packets j → (d / 10 + 1) / J i ≤ dist v p) →
        dist v ((P i).centers (k i)) ≤ 4 * D i / J i →
        let g (z : InwardTraceParameters) : InwardSpherePoint :=
          (1 + ε i ^ 2 * c 0, frameChart ((P i).centers (k i)) (J i) z.1,
            z.2 - (((Λ : ℝ) / ↑(10 * N : ℕ)) / ε i) • z.1)
        ‖iteratedFDeriv ℝ n (fun z ↦
          (S i (r i)).physicalVelocity (P i) (incidentLabels hN hΛ) (r i) (ε i) (K i) (Gb i) (g z) -
          inwardGraphRadial (baseTime (ε i)) (inwardTaperedGraph (K i) (Gb i)
            ((S i (r i)).physicalSlow (P i) (r i) (ε i))) (g z))
          (frameProjection ((P i).centers (k i)) (J i • (v : Space)), θ)‖ ≤ C * ε i ^ q := by
  obtain ⟨δ, hδ, hfast⟩ := History.exists_uniform_physicalVelocity_sub_taperedSlow_exterior_jets
    P hist hε hε₁ hd hdD hDge hJ hc hrec hforcing hquarter H₀ hinit hD₁ hscale hbound K Gb hGb
  have hB (i : ι) : baseTime (ε i) ≤ 1 + ε i ^ 2 * c 0 := by
    rw [hc]
    have h₁ := Real.rpow_nonneg (hε i).le (1 / 8 : ℝ)
    have h₂ := sq_nonneg (ε i)
    linarith only [h₁, h₂]
  have hnear (i : ι) : |(1 + ε i ^ 2 * c 0) - 1| ≤ ε i ^ (1 / 8 : ℝ) := by
    rw [hc, mul_one, add_sub_cancel_left, abs_of_nonneg (sq_nonneg _), ← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge (hε i) (hε₁ i) (by norm_num)
  let I := {i : ι // ε i ≤ δ}
  let V (i : I) := (S i (r i)).physicalVelocity (P i) (incidentLabels hN hΛ)
    (r i) (ε i) (K i) (Gb i)
  let W (i : I) := inwardGraphRadial (baseTime (ε i)) (inwardTaperedGraph (K i) (Gb i)
    ((S i (r i)).physicalSlow (P i) (r i) (ε i)))
  have hV (i : I) : ContDiffOn ℝ ∞ (V i) (inwardSphereDomain (baseTime (ε i))) := by
    have ha : 0 ≤ baseTime (ε i) :=
      sub_nonneg.mpr (Real.rpow_le_one (hε i).le (hε₁ i) (by norm_num))
    exact (S i (r i)).contDiffOn_physicalVelocity (P i) (incidentLabels hN hΛ) (r i) (ε i) (K i)
      (hGb i) (fun k _ hj ↦ ((hist i).bounds (r i) (hr i)).rapid_sphere_fast (P i) (S i (r i)) ha k hj)
  have hW (i : I) : ContDiffOn ℝ ∞ (W i) (inwardSphereDomain (baseTime (ε i))) := by
    let s := inwardSphereDomain (baseTime (ε i))
    have h := contDiffOn_inwardTaperedGraph (K := K i) (hGb i)
      ((S i (r i)).contDiffOn_physicalSlow (P i) (r i) (ε i))
    have h' := h.fderivWithin (uniqueDiffOn_inwardSphereDomain (baseTime (ε i))) (m := ∞) (by simp)
    have he := (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : InwardSpherePoint)).contDiff.comp_contDiffOn h'
    exact contDiffOn_const.mul (s := s) he
  refine ⟨δ, hδ, fun n q ↦ ?_⟩
  obtain ⟨C, hC, hb⟩ := exists_rapid_packet_exterior_chart_jets
    (ε := fun i : I ↦ ε i) (fun i : I ↦ P i) (fun i ↦ k i)
    (fun i ↦ hε i) (fun i ↦ hε₁ i) (fun i ↦ hJ i)
    (fun i ↦ hB i) ((Λ : ℝ) / ↑(10 * N : ℕ)) (fun i ↦ V i - W i)
    (fun i ↦ (hV i).sub (hW i))
    (fun m p ↦ by
      obtain ⟨C, hC, hh⟩ := hfast m p
      exact ⟨C, hC, fun i v θ hv ↦ hh i i.property (r i) (hr i) v _ θ
        (hB i) (hnear i) (hflat i) hv⟩) n q
  exact ⟨C, hC, fun i hi v θ hv hk ↦ hb ⟨i, hi⟩ v θ hv hk⟩

end InwardSequenceStage

/-- At radii at most two, the lower bound `1 / (2 * t) ≤ R` also
controls the reciprocal of the tapered slow velocity once the fast part
is small. -/
theorem reciprocal_velocity_bounds_of_physical_margin
    {t R S : ℝ} (ht : 0 < t) (ht₂ : t ≤ 2)
    (hR : 1 / (2 * t) ≤ R) (hfast : |R - S| ≤ 1 / 8) :
    0 < R ∧ 0 < S ∧ |R⁻¹| ≤ 8 ∧ |S⁻¹| ≤ 8 := by
  have ht' : 0 < 2 * t := by positivity
  have h₁ : (1 : ℝ) / 4 ≤ 1 / (2 * t) :=
    one_div_le_one_div_of_le ht' (by linarith only [ht₂])
  have h₂ := h₁.trans hR
  have h₃ := (abs_le.mp hfast).2
  have hs : (1 : ℝ) / 8 ≤ S := by linarith only [h₂, h₃]
  have hpR : 0 < R := (by norm_num : (0 : ℝ) < 1 / 4).trans_le h₂
  have hpS : 0 < S := (by norm_num : (0 : ℝ) < 1 / 8).trans_le hs
  refine ⟨hpR, hpS, ?_, ?_⟩
  · rw [abs_of_pos (inv_pos.mpr hpR), ← one_div]
    exact (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 4) h₂).trans (by norm_num)
  · rw [abs_of_pos (inv_pos.mpr hpS), ← one_div]
    exact (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1 / 8) hs).trans (by norm_num)

/-- The physical velocity margin and the fast exterior estimate give a
uniform reciprocal bound for both velocities on a common small-parameter
range. -/
theorem exists_exterior_reciprocal_velocity_bounds
    {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ε B : ι → ℝ} (hε : ∀ i, 0 < ε i)
    (hB : ∀ i, 0 < B i) (hB₂ : ∀ i, B i ≤ 2)
    (X : ι → Set E) (R S : ι → E → ℝ)
    (hR : ∀ i x, x ∈ X i → 1 / (2 * B i) ≤ R i x)
    (hfast : ∃ C ≥ 0, ∀ i x, x ∈ X i →
      ‖iteratedFDeriv ℝ 0 (R i - S i) x‖ ≤ C * ε i) :
    ∃ δ > (0 : ℝ), ∀ i, ε i ≤ δ → ∀ x, x ∈ X i →
      0 < R i x ∧ 0 < S i x ∧ |(R i x)⁻¹| ≤ 8 ∧ |(S i x)⁻¹| ≤ 8 := by
  obtain ⟨C, hC, hc⟩ := hfast
  have hC' : 0 < C + 1 := by linarith only [hC]
  let δ := 1 / (8 * (C + 1))
  refine ⟨δ, by positivity, fun i hi x hx ↦ ?_⟩
  have he : C * ε i ≤ 1 / 8 := by
    calc
      C * ε i ≤ (C + 1) * δ := mul_le_mul (le_add_of_nonneg_right zero_le_one) hi (hε i).le hC'.le
      _ = 1 / 8 := by dsimp [δ]; field_simp [hC'.ne']
  have h := (hc i x hx).trans he
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h
  exact reciprocal_velocity_bounds_of_physical_margin (hB i) (hB₂ i) (hR i x hx) h

/-- The full velocity margin and full velocity jet bounds suffice for the
packet exterior estimates. The tapered slow denominator inherits its own
margin and polynomial jet bounds from the rapid fast difference. -/
theorem exists_rapid_inwardPacket_exterior_tilt_and_cubic_jets_of_velocity_margin
    {ι : Type*} {N Λ : ℕ} {aStar d c : ℝ} {ε J D : ι → ℝ}
    (P : ∀ i, InwardPacketData N Λ aStar (J i) (D i) d)
    (k : ∀ i, Fin (P i).count)
    (R : ι → ℝ × InwardTraceParameters → ℝ) (S : ι → ℝ × (ℝ × ℝ) → ℝ)
    (hε : ∀ i, 0 < ε i) (hε₁ : ∀ i, ε i ≤ 1)
    (hR : ∀ i, ContDiff ℝ ∞ (R i)) (hS : ∀ i, ContDiff ℝ ∞ (S i)) :
    let B i := 1 + ε i ^ 2 * c
    let Q i (z : InwardTraceParameters) :=
      angularPotential N (incidentAmplitude N Λ ((P i).envelope (k i)) z.1) z.2
    let V i (z : InwardTraceParameters) := R i (B i, z)
    let W i (z : InwardTraceParameters) := S i (B i, z.1)
    let X (i : ι) : Set (ℝ × ℝ) := {y | ∃ v : UnitSphere,
      (∀ j p, p ∈ (P i).packets j → (d / 10 + 1) / J i ≤ dist v p) ∧
      dist v ((P i).centers (k i)) ≤ 4 * D i / J i ∧
      y = frameProjection ((P i).centers (k i)) (J i • (v : Space))}
    let T i := inwardQuadraticNormalizedTilt (ε i) c (10 * N) Λ (R i) (Q i)
    (∀ i y, S i (B i, y) ≠ 0) →
    (∀ i, ContDiff ℝ ∞ (T i)) →
    (∀ i y t, Function.Periodic (fun s ↦ T i (y, s, t)) (2 * Real.pi)) →
    (∀ i y s, Function.Periodic (fun t ↦ T i (y, s, t)) (2 * Real.pi)) →
    (∀ i, 0 < B i) →
    (∀ i, B i ≤ 2) →
    (∀ i y, y ∈ X i → ∀ θ, 1 / (2 * B i) ≤ V i (y, θ)) →
    (∀ n : ℕ, ∃ (C : ℝ) (b : ℕ), 0 ≤ C ∧ ∀ i y, y ∈ X i → ∀ θ,
      ‖iteratedFDeriv ℝ n (V i) (y, θ)‖ ≤ C * (ε i)⁻¹ ^ b) →
    (∀ (n : ℕ) (q : ℝ), ∃ C ≥ 0, ∀ i y, y ∈ X i → ∀ θ,
      ‖iteratedFDeriv ℝ n (V i - W i) (y, θ)‖ ≤ C * ε i ^ q) →
    ∃ δ > (0 : ℝ), ∀ (n j : ℕ) (q : ℝ), ∃ C ≥ 0, ∀ i, ε i ≤ δ →
      ∀ y, y ∈ X i →
        (∀ k' : WaveLattice, k'.1 ≠ 0 →
          latticeWeight k' ^ j * ‖iteratedFDeriv ℝ n (fun z ↦
            torusTiltLatticeCoeff (fun α ↦ (T i (z, α) : ℂ)) k') y‖ ≤ C * ε i ^ q) ∧
        ∀ θ, ‖iteratedFDeriv ℝ n (fun p : InwardTraceParameters ↦
          ε i ^ 3 * inwardQuadraticTiltCorrector (ε i) c (10 * N) Λ (R i) (Q i)
            p.1 (p.2 + (((Λ : ℝ) / ↑(10 * N : ℕ)) / ε i) • p.1)) (y, θ)‖ ≤ C * ε i ^ q := by
  intro B Q V W X T hS₀ hT hp₁ hp₂ hB hB₂ hR₀ hpoly hfast
  let Y (i : ι) : Set InwardTraceParameters := {z | z.1 ∈ X i}
  obtain ⟨δ, hδ, hb⟩ := exists_exterior_reciprocal_velocity_bounds hε hB hB₂
    Y V W (fun i z hz ↦ hR₀ i z.1 hz z.2) (by
      obtain ⟨C, hC, hc⟩ := hfast 0 1
      refine ⟨C, hC, fun i z hz ↦ ?_⟩
      simpa only [Real.rpow_one] using hc i z.1 hz z.2)
  have hV i : ContDiff ℝ ∞ (V i) := (hR i).comp (contDiff_const.prodMk contDiff_id)
  have hW i : ContDiff ℝ ∞ (W i) := (hS i).comp (contDiff_const.prodMk contDiff_fst)
  have hpoly' n : ∃ (C : ℝ) (b : ℕ), 0 ≤ C ∧ ∀ i y, y ∈ X i → ∀ θ,
      ‖iteratedFDeriv ℝ n (V i) (y, θ)‖ ≤ C * (ε i)⁻¹ ^ b ∧
      ‖iteratedFDeriv ℝ n (W i) (y, θ)‖ ≤ C * (ε i)⁻¹ ^ b := by
    obtain ⟨A, a, hA, ha⟩ := hpoly n
    obtain ⟨C, hC, hc⟩ := hfast n 0
    refine ⟨A + C, a, add_nonneg hA hC, fun i y hy θ ↦ ⟨?_, ?_⟩⟩
    · exact (ha i y hy θ).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hC) (pow_nonneg (inv_nonneg.mpr (hε i).le) _))
    · have he : W i = V i - (V i - W i) := by
        funext z
        exact (sub_sub_cancel _ _).symm
      rw [he]
      have hVn : ContDiffAt ℝ n (V i) (y, θ) := ((hV i).of_le (by simp)).contDiffAt
      have hFn : ContDiffAt ℝ n (V i - W i) (y, θ) :=
        (((hV i).sub (hW i)).of_le (by simp)).contDiffAt
      rw [iteratedFDeriv_sub_apply hVn hFn]
      refine (norm_sub_le _ _).trans ?_
      rw [add_mul]
      refine add_le_add (ha i y hy θ) ?_
      have hf := hc i y hy θ
      rw [Real.rpow_zero, mul_one] at hf
      exact hf.trans (le_mul_of_one_le_right hC (one_le_pow₀ ((one_le_inv₀ (hε i)).mpr (hε₁ i))))
  let I := {i : ι // ε i ≤ δ}
  refine ⟨δ, hδ, fun n j q ↦ ?_⟩
  obtain ⟨C, hC, h⟩ := exists_rapid_inwardPacket_exterior_tilt_and_cubic_jets
    (ε := fun i : I ↦ ε i) (fun i : I ↦ P i) (fun i ↦ k i) (fun i ↦ R i) (fun i ↦ S i)
    (fun i ↦ hε i) (fun i ↦ hε₁ i) (fun i ↦ hR i) (fun i ↦ hS i)
    (fun i ↦ hS₀ i) (fun i ↦ hT i) (fun i ↦ hp₁ i) (fun i ↦ hp₂ i)
    (fun i y hy θ ↦ by
      obtain ⟨h₁, h₂, _, _⟩ := hb i i.property (y, θ) hy
      exact ⟨h₁.ne', h₂.ne'⟩)
    (fun n ↦ by
      obtain ⟨A, a, hA, ha⟩ := hpoly' n
      exact ⟨A, a, hA, fun i ↦ ha i⟩)
    (by
      refine ⟨8, 0, by norm_num, fun i y hy θ ↦ ?_⟩
      obtain ⟨_, _, h₁, h₂⟩ := hb i i.property (y, θ) hy
      simpa only [pow_zero, mul_one] using And.intro h₁ h₂)
    (fun n q ↦ by
      obtain ⟨A, hA, ha⟩ := hfast n q
      exact ⟨A, hA, fun i ↦ ha i⟩) n j q
  exact ⟨C, hC, fun i hi y hy ↦ h ⟨i, hi⟩ y hy⟩

end NLW
