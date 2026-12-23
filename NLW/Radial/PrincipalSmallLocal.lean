module

public import NLW.Radial.PrincipalSmallGeometry
public import NLW.Radial.PrincipalSmallMixed
public import NLW.Radial.PrincipalSmallRegular

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The tests paired with the averaged small operator

Lemma 5.6, (5.38), for the local multipliers. Let `E f = ∑ e i j (Y_i Y_j f) + ∑ b i (Y_i f) + c f`
have a symmetric principal part of size and Lipschitz constant `δ`, and let the test be `∑ m k (Y_k
f) + m₀ f` (`𝔫 F` in the lemma) with coefficients of size and Lipschitz constant `P`, where `Y_k`
runs over derivatives whose flows commute with all the others and preserve the density. Then the
pairing of `Q E Q f` with the test in the weighted space is at most `C δ P N ^ 2`, where `N` bounds
the weighted norms of the field and its first derivatives. The average `Q` is assumed to be a
regularizer with constant `M` (`SmallRegularizer`). The constant `C` depends on the number of
derivatives, the bound of the logarithmic derivatives of the density, `M` and the number of terms of
the test. It is therefore uniform over a family of averages, for example of all widths, which has a
common `M`. A similar bound is proved for a test `S (Y_k f)` with a nonlocal operator `S`, assuming
the commutator bounds of Lemma 5.5 with a constant `K`; there `C` depends also on `K`.

The coefficients of `E` are differentiated along the flows `Y_i` only. The additional
flows `Z_j` of the average, for example a transverse translation of the torus,
enter through the test and not through the coefficients of `E`.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace NLW

variable {ι X : Type*} [Fintype ι] [TopologicalSpace X] [MeasurableSpace X]

/-- The operator of second order applied to a field with given derivatives. -/
@[expose] noncomputable def smallFieldOperator (e : ι → ι → X → ℝ) (b : ι → X → ℝ) (c : X → ℝ)
    (f : X → ℝ) (u : ι → X → ℝ) (w : ι → ι → X → ℝ) (x : X) : ℝ :=
  (∑ i, ∑ j, e i j x * w i j x) + (∑ i, b i x * u i x) + c x * f x

private theorem coeFn_finset_sum {Z κ : Type*} [MeasurableSpace Z] {μ : Measure Z}
    (s : Finset κ) (g : κ → Lp ℝ 2 μ) :
    (∑ i ∈ s, g i : Lp ℝ 2 μ) =ᵐ[μ] fun x => ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact Lp.coeFn_zero ℝ 2 μ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (g a) (∑ i ∈ s, g i), ih] with x h₁ h₂
    rw [h₁, Pi.add_apply, h₂, Finset.sum_insert ha]

variable {μ : Measure X} [BorelSpace X] [R1Space X] [IsLocallyFiniteMeasure μ]
  [μ.InnerRegularCompactLTTop] {G : SmallGeometry ι X μ} {e : ι → ι → X → ℝ} {b : ι → X → ℝ}
  {c : X → ℝ} {δ : ℝ} {f : X → ℝ} {u : ι → X → ℝ} {w : ι → ι → X → ℝ}

/-- The operator with averages on its two sides, on weighted representatives. -/
@[expose] noncomputable def SmallCoefficientField.averaged (he : SmallCoefficientField G e b c δ)
    (Q : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (hf : SmallField G f u w) : Lp ℝ 2 μ :=
  Q (smallOperator (fun i j => smallMul μ (he.bounded i j))
    (fun i => smallMul μ (he.bounded_first i)) (smallMul μ he.bounded_zeroth)
    (Q (hf.memLp.toLp _)) (fun i => Q ((hf.memLp_first i).toLp _))
    fun i j => Q ((hf.memLp_second i j).toLp _))

omit [BorelSpace X] [R1Space X] [IsLocallyFiniteMeasure μ] [μ.InnerRegularCompactLTTop] in
/-- Without averages the operator is the pointwise one. This is the case of width
zero in the estimates below. -/
theorem SmallCoefficientField.averaged_id_ae (he : SmallCoefficientField G e b c δ)
    (hf : SmallField G f u w) : he.averaged (ContinuousLinearMap.id ℝ _) hf =ᵐ[μ]
      fun x => G.density x * smallFieldOperator e b c f u w x := by
  have h₂ (i j : ι) := (smallMul_ae (he.bounded i j) ((hf.memLp_second i j).toLp _)).and
    (hf.memLp_second i j).coeFn_toLp
  have h₁ (i : ι) := (smallMul_ae (he.bounded_first i) ((hf.memLp_first i).toLp _)).and
    (hf.memLp_first i).coeFn_toLp
  change (smallOperator (fun i j => smallMul μ (he.bounded i j))
    (fun i => smallMul μ (he.bounded_first i)) (smallMul μ he.bounded_zeroth)
    (hf.memLp.toLp _) (fun i => (hf.memLp_first i).toLp _)
    fun i j => (hf.memLp_second i j).toLp _ : Lp ℝ 2 μ) =ᵐ[μ] _
  unfold smallOperator
  filter_upwards [Lp.coeFn_add _ (smallMul μ he.bounded_zeroth (hf.memLp.toLp _)),
    Lp.coeFn_add (∑ i, ∑ j, smallMul μ (he.bounded i j) ((hf.memLp_second i j).toLp _))
      (∑ i, smallMul μ (he.bounded_first i) ((hf.memLp_first i).toLp _)),
    coeFn_finset_sum Finset.univ fun i =>
      ∑ j, smallMul μ (he.bounded i j) ((hf.memLp_second i j).toLp _),
    ae_all_iff.2 fun i => coeFn_finset_sum Finset.univ fun j =>
      smallMul μ (he.bounded i j) ((hf.memLp_second i j).toLp _),
    coeFn_finset_sum Finset.univ fun i =>
      smallMul μ (he.bounded_first i) ((hf.memLp_first i).toLp _),
    ae_all_iff.2 fun i => ae_all_iff.2 (h₂ i), ae_all_iff.2 h₁,
    smallMul_ae he.bounded_zeroth (hf.memLp.toLp _), hf.memLp.coeFn_toLp]
    with x a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉
  rw [a₁, Pi.add_apply, a₂, Pi.add_apply, a₃, a₅, a₈, a₉]
  simp only [a₄, fun i j => (a₆ i j).1, fun i j => (a₆ i j).2, fun i => (a₇ i).1,
    fun i => (a₇ i).2, smallFieldOperator, mul_add, Finset.mul_sum, mul_left_comm (G.density x)]

omit [Fintype ι] [BorelSpace X] [R1Space X] [IsLocallyFiniteMeasure μ]
  [μ.InnerRegularCompactLTTop] in
/-- The coefficients of `s E` for `s` between zero and one. -/
theorem SmallCoefficientField.smul (he : SmallCoefficientField G e b c δ) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : SmallCoefficientField G (fun i j x => s * e i j x)
      (fun i x => s * b i x) (fun x => s * c x) δ := by
  have hle {a : ℝ} (ha : |a| ≤ δ) : |s * a| ≤ δ := by
    rw [abs_mul, abs_of_nonneg hs.1]
    exact (mul_le_mul hs.2 ha (abs_nonneg _) zero_le_one).trans_eq (one_mul δ)
  refine ⟨fun i j x => by rw [he.array_symm i j x], fun i j => ⟨(he.bounded i j).1.const_mul s,
    fun x => hle ((he.bounded i j).2 x)⟩, fun k i j t x => ?_,
    fun i => ⟨(he.bounded_first i).1.const_mul s, fun x => hle ((he.bounded_first i).2 x)⟩,
    ⟨he.bounded_zeroth.1.const_mul s, fun x => hle (he.bounded_zeroth.2 x)⟩⟩
  rw [← mul_sub, abs_mul, abs_of_nonneg hs.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hs.2).trans (he.lip k i j t x)

variable [SecondCountableTopology X] [SFinite μ] {κ : Type*} {Z : κ → SmallPointFlow X μ}
  {D : Set ι} {M : ℝ} {Q Q' : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}

omit [Fintype ι] [SecondCountableTopology X] [SFinite μ] in
/-- A bounded coefficient, Lipschitz along all the flows, is a test operator. -/
theorem smallTestOperator_smallMul (G : SmallGeometry ι X μ) (Z : κ → SmallPointFlow X μ)
    {m : X → ℝ} {P : ℝ} (hP : 0 ≤ P) (hm : SmallBounded m P)
    (hlip : ∀ i t x, |m ((G.flow i).map t x) - m x| ≤ P * |t|)
    (hlip' : ∀ j t x, |m ((Z j).map t x) - m x| ≤ P * |t|) :
    SmallTestOperator G.frame (fun j => (Z j).lpFlow) (smallMul μ hm) P where
  toSmallMultiplier := smallMultiplier_smallMul G hP hm hlip
  lip_aux j := smallLip_smallMul (Z j) hm (hlip' j)

omit [Fintype ι] in
private theorem mixed_le (hD : ∀ k ∈ D, G.Central k) (hf : SmallField G f u w) {k : ι}
    (hk : k ∈ D) {N : ℝ} (i : ι) :
    ‖(hf.memLp_second i k).toLp _ - (hf.memLp_second k i).toLp _‖ ≤ 0 * N := by
  rw [(hD k hk).frame.mixed_eq hf.jet i, sub_self, norm_zero, zero_mul]

/-- Lemma 5.6, (5.38), for a test `S (Y_k f)` with one derivative, where `Y_k` commutes with all the
derivatives and preserves the density. The operator `S` is symmetric of size `P`, its commutators
with the flows are at most `P |t|`, and `[S, e i j] Y_k` is at most `K P δ`. These are the bounds of
Lemma 5.5 for the additional test. The estimate is uniform in the width of the average. -/
theorem SmallCoefficientField.abs_inner_test_le (hD : ∀ k ∈ D, G.Central k)
    (hΛ : 0 ≤ G.bound) (hQ : SmallRegularizer G.frame (fun j => (Z j).lpFlow) D M Q Q')
    (hM : 1 ≤ M) (he : SmallCoefficientField G e b c δ) (hδ : 0 ≤ δ) (hf : SmallField G f u w)
    {S : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} {P : ℝ}
    (hS : SmallTestOperator G.frame (fun j => (Z j).lpFlow) S P) {k : ι} (hk : k ∈ D) {K : ℝ}
    (hK : 0 ≤ K) (hgain : ∀ i j,
      SmallGain (G.frame.deriv k) S (smallMul μ (he.bounded i j)) (K * (P * δ)))
    {N : ℝ} (hF : ‖hf.memLp.toLp _‖ ≤ N) (hu : ∀ i, ‖(hf.memLp_first i).toLp _‖ ≤ N) :
    |⟪he.averaged Q hf, S ((hf.memLp_first k).toLp _)⟫_ℝ| ≤
      smallRegularConstant (Fintype.card ι) G.bound 0 M K * (δ * P * N ^ 2) :=
  abs_inner_regularized_first_le (G.norm_weight_le hΛ) hΛ hQ hM (he.smallCoefficients hδ) hS hk
    hK hgain hf.jet le_rfl (mixed_le hD hf hk) hF hu

/-- Lemma 5.6, (5.38), for the local multipliers. The average `Q` on the two sides of the operator
enters the constant only through its regularizer constant `M`, so the bound is uniform in the width
for a family with a common `M`. The coefficients of the test are Lipschitz along the flows, which
allows the kink of the joined multiplier at the interface. The derivatives `Y_k` in the test commute
with all the others, which is the case for `∂ₓ` and `∂_Ω`. -/
theorem SmallCoefficientField.abs_inner_local_le (hD : ∀ k ∈ D, G.Central k)
    (hΛ : 0 ≤ G.bound) (hQ : SmallRegularizer G.frame (fun j => (Z j).lpFlow) D M Q Q')
    (hM : 1 ≤ M) (he : SmallCoefficientField G e b c δ) (hδ : 0 ≤ δ) (hf : SmallField G f u w)
    {K : Finset ι} (hK : ∀ k ∈ K, k ∈ D) {m : ι → X → ℝ} {m₀ : X → ℝ} {P : ℝ} (hP : 0 ≤ P)
    (hm : ∀ k, SmallBounded (m k) P)
    (hml : ∀ k i t x, |m k ((G.flow i).map t x) - m k x| ≤ P * |t|)
    (hmZ : ∀ k j t x, |m k ((Z j).map t x) - m k x| ≤ P * |t|)
    (hm₀ : SmallBounded m₀ P) (hml₀ : ∀ i t x, |m₀ ((G.flow i).map t x) - m₀ x| ≤ P * |t|)
    (hmZ₀ : ∀ j t x, |m₀ ((Z j).map t x) - m₀ x| ≤ P * |t|)
    {N : ℝ} (hF : ‖hf.memLp.toLp _‖ ≤ N) (hu : ∀ i, ‖(hf.memLp_first i).toLp _‖ ≤ N) :
    |⟪he.averaged Q hf, (∑ k ∈ K, smallMul μ (hm k) ((hf.memLp_first k).toLp _)) +
        smallMul μ hm₀ (hf.memLp.toLp _)⟫_ℝ| ≤
      (K.card + 1) * (smallRegularConstant (Fintype.card ι) G.bound 0 M 0 * (δ * P * N ^ 2)) := by
  have h₁ : ∀ k ∈ K, |⟪he.averaged Q hf, smallMul μ (hm k) ((hf.memLp_first k).toLp _)⟫_ℝ| ≤
      smallRegularConstant (Fintype.card ι) G.bound 0 M 0 * (δ * P * N ^ 2) := fun k hk =>
    he.abs_inner_test_le hD hΛ hQ hM hδ hf
      (smallTestOperator_smallMul G Z hP (hm k) (hml k) (hmZ k)) (hK k hk) le_rfl
      (fun i j => smallGain_smallMul _ (hm k) (he.bounded i j) (by positivity)) hF hu
  have h₂ := abs_inner_regularized_zeroth_le (γ := 0) (G := 0) (G.norm_weight_le hΛ) hΛ hQ hM
    (he.smallCoefficients hδ) (smallTestOperator_smallMul G Z hP hm₀ hml₀ hmZ₀) hf.jet le_rfl
    le_rfl hF hu
  rw [inner_add_right, inner_sum]
  refine (abs_add_le _ _).trans ((add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_card_nsmul _ _ _ h₁)) h₂).trans_eq ?_)
  rw [nsmul_eq_mul]
  ring

end NLW
