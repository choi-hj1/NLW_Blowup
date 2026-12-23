module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-!
# Weighted pairings for the scalar carrier estimate

The operators act on a common real inner product test space with the ambient
norm. Complex tests can be equipped with the real part of their inner product.
The potential `V` represents the rapid potential after multiplication by `H²`.
-/

public section

open scoped RealInnerProductSpace

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {D H M V W Q : E →ₗ[ℝ] E} {c δ K : ℝ}

/-- The commutator of two operators on a common invariant test space. -/
@[expose] def carrierCommutator (A B : E →ₗ[ℝ] E) : E →ₗ[ℝ] E :=
  A.comp B - B.comp A

/-- Evaluate the commutator as a difference of the two compositions. -/
theorem carrierCommutator_apply (A B : E →ₗ[ℝ] E) (x : E) :
    carrierCommutator A B x = A (B x) - B (A x) := rfl

/-- The adjoint scalar operator multiplied by the square of the carrier weight.
Here `W` is the bounded unscaled potential and `V` is the scaled rapid potential. -/
@[expose] def carrierWeightedOperator (D H M V W : E →ₗ[ℝ] E) (c : ℝ) (x : E) : E :=
  H (H (D (D x))) + (2 * c) • H (H (D x)) + c ^ 2 • H (H x) +
    H (H (M x)) + H (H (W x)) + V x

/-- Expand the pairing against the square of the weight using skewness of the drift. -/
theorem carrier_weighted_pairing (x : E)
    (hskew : ∀ u v, ⟪D u, v⟫ = -⟪u, D v⟫)
    (hHs : ∀ u v, ⟪H u, v⟫ = ⟪u, H v⟫)
    (hDH : ∀ u, D (H u) = H (D u) - δ • H u)
    (hMH : ∀ u, M (H u) = H (M u)) :
    ⟪carrierWeightedOperator D H M V W c x, x⟫ =
      -‖H (D x)‖ ^ 2 + (2 * (δ + c)) * ⟪H (D x), H x⟫ + c ^ 2 * ‖H x‖ ^ 2 +
        ⟪M (H x), H x⟫ + ⟪H (W x), H x⟫ + ⟪V x, x⟫ := by
  have hHD (u : E) : H (D u) = D (H u) + δ • H u := by
    rw [hDH]
    abel
  have htime : ⟪H (H (D (D x))), x⟫ =
      -‖H (D x)‖ ^ 2 + 2 * δ * ⟪H (D x), H x⟫ := by
    rw [hHs, hHD (D x), inner_add_left, hskew, hDH x, inner_sub_right,
      real_inner_smul_right, real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  have hshift : ⟪H (H x), x⟫ = ‖H x‖ ^ 2 := by
    rw [hHs, real_inner_self_eq_norm_sq]
  have hspace : ⟪H (H (M x)), x⟫ = ⟪M (H x), H x⟫ := by
    rw [hHs, hMH]
  simp only [carrierWeightedOperator, inner_add_left, real_inner_smul_left, htime,
    hshift, hspace, hHs (H (D x)) x, hHs (H (W x)) x]
  ring

private theorem norm_bound_of_pairing {X T K : ℝ} (hT : 0 ≤ T)
    (hK : 0 ≤ K) (h : X ^ 2 ≤ K * T * X + (5 * K + 1) * T ^ 2) :
    X ≤ (5 * K + 1) * T := by
  by_contra! hlarge
  have hTX : T ≤ X := by nlinarith only [hlarge, mul_nonneg hK hT]
  have hs : T ^ 2 ≤ T * X := by nlinarith only [mul_le_mul_of_nonneg_left hTX hT]
  have hf := mul_le_mul_of_nonneg_left hs (show 0 ≤ 4 * K + 1 by linarith)
  have hdiv : (X - (5 * K + 1) * T) * X > 0 :=
    mul_pos (sub_pos.mpr hlarge) (lt_of_le_of_lt (by nlinarith only [hT, mul_nonneg hK hT]) hlarge)
  nlinarith only [h, hf, hdiv]

/-- The first carrier norm estimate from the exact pairing, spatial form bounds,
and bounded potentials. The forcing enters through the twice-weighted residual. -/
theorem norm_carrier_weighted_drift_le (x : E) {g : ℝ}
    (hg : 0 ≤ g) (hK : 0 ≤ K)
    (hskew : ∀ u v, ⟪D u, v⟫ = -⟪u, D v⟫)
    (hHs : ∀ u v, ⟪H u, v⟫ = ⟪u, H v⟫)
    (hDH : ∀ u, D (H u) = H (D u) - δ • H u)
    (hMH : ∀ u, M (H u) = H (M u))
    (hH : ∀ u, ‖H u‖ ≤ ‖u‖)
    (hcross : |2 * (δ + c)| ≤ K) (hc : c ^ 2 ≤ K)
    (hM : 0 ≤ ⟪M (H x), H x⟫ ∧ ⟪M (H x), H x⟫ ≤ K * g ^ 2)
    (hV : ‖V x‖ ≤ K * ‖x‖) (hW : ‖W x‖ ≤ K * ‖x‖) :
    ‖H (D x)‖ ≤ (5 * K + 1) * (‖x‖ + g + ‖carrierWeightedOperator D H M V W c x‖) := by
  let F := carrierWeightedOperator D H M V W c x
  let T := ‖x‖ + g + ‖F‖
  have hxT : ‖x‖ ≤ T := by dsimp [T]; linarith [norm_nonneg F]
  have hgT : g ≤ T := by dsimp [T]; linarith [norm_nonneg x, norm_nonneg F]
  have hFT : ‖F‖ ≤ T := by dsimp [T]; linarith [norm_nonneg x]
  have hHT : ‖H x‖ ≤ T := (hH x).trans hxT
  have hT : 0 ≤ T := (norm_nonneg x).trans hxT
  have hKT : 0 ≤ K * T := mul_nonneg hK hT
  have hW' : ‖H (W x)‖ ≤ K * T :=
    ((hH (W x)).trans hW).trans (mul_le_mul_of_nonneg_left hxT hK)
  have hV' : ‖V x‖ ≤ K * T := hV.trans (mul_le_mul_of_nonneg_left hxT hK)
  have h₁ : (2 * (δ + c)) * ⟪H (D x), H x⟫ ≤ K * (‖H (D x)‖ * T) := calc
    _ ≤ |(2 * (δ + c)) * ⟪H (D x), H x⟫| := le_abs_self _
    _ = |2 * (δ + c)| * |⟪H (D x), H x⟫| := abs_mul _ _
    _ ≤ _ := mul_le_mul hcross ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left hHT (norm_nonneg _))) (abs_nonneg _) hK
  have h₂ : c ^ 2 * ‖H x‖ ^ 2 ≤ K * T ^ 2 :=
    mul_le_mul hc (pow_le_pow_left₀ (norm_nonneg _) hHT 2) (sq_nonneg _) hK
  have h₃ : ⟪M (H x), H x⟫ ≤ K * T ^ 2 :=
    (le_abs_self _).trans (by
      rw [abs_of_nonneg hM.1]
      exact hM.2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hg hgT 2) hK))
  have h₄ : ⟪H (W x), H x⟫ ≤ K * T * T :=
    (real_inner_le_norm _ _).trans (mul_le_mul hW' hHT (norm_nonneg _) hKT)
  have h₅ : ⟪V x, x⟫ ≤ K * T * T :=
    (real_inner_le_norm _ _).trans (mul_le_mul hV' hxT (norm_nonneg _) hKT)
  have h₆ : -⟪F, x⟫ ≤ T * T :=
    ((le_abs_self (-⟪F, x⟫)).trans (by rw [abs_neg]; exact abs_real_inner_le_norm F x)).trans
      (mul_le_mul hFT hxT (norm_nonneg _) hT)
  have hpair := carrier_weighted_pairing (V := V) (W := W) (c := c) x hskew hHs hDH hMH
  change ⟪F, x⟫ = _ at hpair
  apply norm_bound_of_pairing hT hK
  -- Use the spatial form and both potential bounds before absorbing the mixed term.
  nlinarith only [hpair, h₁, h₂, h₃, h₄, h₅, h₆]

/-- The first drift commutator commutes with the weight when the cutoff does,
because the commutator of the drift with the weight is a scalar multiple of it. -/
theorem carrier_commutator_weight (x : E)
    (hDH : ∀ u, D (H u) = H (D u) - δ • H u)
    (hQH : ∀ u, Q (H u) = H (Q u)) :
    carrierCommutator D Q (H x) = H (carrierCommutator D Q x) := by
  simp only [carrierCommutator_apply, hDH, hQH, map_sub, map_smul]
  abel

/-- The commuted weighted operator has the double drift commutator, twice the
first drift commutator on the derivative, and the lower-order commutators.
The scaled rapid potential commutes with the cutoff. -/
theorem carrier_weighted_operator_cutoff (x : E)
    (hQH : ∀ u, Q (H u) = H (Q u))
    (hVQ : ∀ u, V (Q u) = Q (V u)) :
    carrierWeightedOperator D H M V W c (Q x) =
      Q (carrierWeightedOperator D H M V W c x) +
      H (H (carrierCommutator D (carrierCommutator D Q) x)) +
      (2 : ℝ) • H (H (carrierCommutator D Q (D x))) +
      (2 * c) • H (H (carrierCommutator D Q x)) +
      H (H (carrierCommutator M Q x)) +
      H (H (W (Q x))) - H (H (Q (W x))) := by
  simp only [carrierWeightedOperator, carrierCommutator_apply, hVQ, map_add, map_sub,
    map_smul, hQH]
  module

/-- Bound the twice-weighted residual on the cutoff test from the individual
commutator estimates. The derivative commutator uses the once-weighted drift
norm, and the source needs only one weight. Here `A` is a bound for the spatial
size of the original test and for the cutoff test's norm. -/
theorem norm_carrier_weighted_operator_cutoff_le (x f : E) {A : ℝ}
    (hK : 0 ≤ K) (hx : ‖x‖ ≤ A) (hQx : ‖Q x‖ ≤ A)
    (hH : ∀ u, ‖H u‖ ≤ ‖u‖) (hHQ : ∀ u, ‖H (Q u)‖ ≤ ‖u‖)
    (hDH : ∀ u, D (H u) = H (D u) - δ • H u)
    (hQH : ∀ u, Q (H u) = H (Q u))
    (hVQ : ∀ u, V (Q u) = Q (V u))
    (hc : |2 * c| ≤ K) (hW : ∀ u, ‖W u‖ ≤ K * ‖u‖)
    (hfirst : ∀ u, ‖H (carrierCommutator D Q u)‖ ≤ K * ‖u‖)
    (hsecond : ‖H (carrierCommutator D (carrierCommutator D Q) x)‖ ≤ K * A)
    (hspace : ‖H (carrierCommutator M Q x)‖ ≤ K * A)
    (hf : carrierWeightedOperator D H M V W c x = H (H f)) :
    ‖carrierWeightedOperator D H M V W c (Q x)‖ ≤
      ‖H f‖ + (4 * K + K ^ 2) * A + 2 * K * ‖H (D x)‖ := by
  have hforce : ‖Q (carrierWeightedOperator D H M V W c x)‖ ≤ ‖H f‖ := by
    rw [hf, hQH]
    exact hHQ (H f)
  have hdouble : ‖H (H (carrierCommutator D (carrierCommutator D Q) x))‖ ≤ K * A :=
    (hH _).trans hsecond
  have hderiv : ‖(2 : ℝ) • H (H (carrierCommutator D Q (D x)))‖ ≤ 2 * (K * ‖H (D x)‖) := by
    rw [← carrier_commutator_weight (D x) hDH hQH, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact mul_le_mul_of_nonneg_left (hfirst (H (D x))) (by norm_num)
  have hlinear : ‖(2 * c) • H (H (carrierCommutator D Q x))‖ ≤ K * (K * A) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hc ((hH _).trans ((hfirst x).trans (mul_le_mul_of_nonneg_left hx hK)))
      (norm_nonneg _) hK
  have hspatial : ‖H (H (carrierCommutator M Q x))‖ ≤ K * A :=
    (hH _).trans hspace
  have hWleft : ‖H (H (W (Q x)))‖ ≤ K * A :=
    (hH _).trans ((hH _).trans ((hW _).trans (mul_le_mul_of_nonneg_left hQx hK)))
  have hWright : ‖H (H (Q (W x)))‖ ≤ K * A :=
    (hH _).trans ((hHQ _).trans ((hW _).trans (mul_le_mul_of_nonneg_left hx hK)))
  rw [carrier_weighted_operator_cutoff x hQH hVQ]
  calc
    _ ≤ ‖H f‖ + K * A + 2 * (K * ‖H (D x)‖) + K * (K * A) +
          K * A + K * A + K * A := by
      refine (norm_sub_le _ _).trans (add_le_add ?_ hWright)
      refine (norm_add_le _ _).trans (add_le_add ?_ hWleft)
      refine (norm_add_le _ _).trans (add_le_add ?_ hspatial)
      refine (norm_add_le _ _).trans (add_le_add ?_ hlinear)
      refine (norm_add_le _ _).trans (add_le_add ?_ hderiv)
      exact (norm_add_le _ _).trans (add_le_add hforce hdouble)
    _ = _ := by ring

/-- The two carrier pairings give simultaneous bounds on the weighted drift of
the original and cutoff tests. The size `A` bounds the norm plus weighted
spatial derivative norm of each test and controls the spatial commutator.
The cutoff estimate uses the first pairing through the explicit residual bound. -/
theorem norm_carrier_weighted_drifts_le (x f : E) {A g gQ : ℝ}
    (hK : 0 ≤ K) (hg : 0 ≤ g) (hgQ : 0 ≤ gQ)
    (hx : ‖x‖ + g ≤ A) (hQx : ‖Q x‖ + gQ ≤ A)
    (hskew : ∀ u v, ⟪D u, v⟫ = -⟪u, D v⟫)
    (hHs : ∀ u v, ⟪H u, v⟫ = ⟪u, H v⟫)
    (hDH : ∀ u, D (H u) = H (D u) - δ • H u)
    (hMH : ∀ u, M (H u) = H (M u))
    (hH : ∀ u, ‖H u‖ ≤ ‖u‖) (hHQ : ∀ u, ‖H (Q u)‖ ≤ ‖u‖)
    (hQH : ∀ u, Q (H u) = H (Q u))
    (hVQ : ∀ u, V (Q u) = Q (V u))
    (hcross : |2 * (δ + c)| ≤ K) (hc : c ^ 2 ≤ K) (hlinear : |2 * c| ≤ K)
    (hM : 0 ≤ ⟪M (H x), H x⟫ ∧ ⟪M (H x), H x⟫ ≤ K * g ^ 2)
    (hMQ : 0 ≤ ⟪M (H (Q x)), H (Q x)⟫ ∧ ⟪M (H (Q x)), H (Q x)⟫ ≤ K * gQ ^ 2)
    (hV : ∀ u, ‖V u‖ ≤ K * ‖u‖) (hW : ∀ u, ‖W u‖ ≤ K * ‖u‖)
    (hfirst : ∀ u, ‖H (carrierCommutator D Q u)‖ ≤ K * ‖u‖)
    (hsecond : ‖H (carrierCommutator D (carrierCommutator D Q) x)‖ ≤ K * A)
    (hspace : ‖H (carrierCommutator M Q x)‖ ≤ K * A)
    (hf : carrierWeightedOperator D H M V W c x = H (H f)) :
    ‖H (D x)‖ ≤ (5 * K + 1) * (A + ‖H f‖) ∧
    ‖H (D (Q x))‖ ≤ (5 * K + 1) *
      ((1 + 4 * K + K ^ 2 + 2 * K * (5 * K + 1)) * (A + ‖H f‖)) := by
  have hC : 0 ≤ 5 * K + 1 := by linarith
  have hbase := norm_carrier_weighted_drift_le x hg hK hskew hHs hDH hMH hH
    hcross hc hM (hV x) (hW x)
  rw [hf] at hbase
  have hDrift : ‖H (D x)‖ ≤ (5 * K + 1) * (A + ‖H f‖) :=
    hbase.trans (mul_le_mul_of_nonneg_left (add_le_add hx (hH (H f))) hC)
  refine ⟨hDrift, ?_⟩
  have hres := norm_carrier_weighted_operator_cutoff_le x f hK
    ((le_add_of_nonneg_right hg).trans hx) ((le_add_of_nonneg_right hgQ).trans hQx) hH hHQ
    hDH hQH hVQ hlinear hW hfirst hsecond hspace hf
  have hcut := norm_carrier_weighted_drift_le (Q x) hgQ hK hskew hHs hDH hMH hH
    hcross hc hMQ (hV (Q x)) (hW (Q x))
  refine hcut.trans ((mul_le_mul_of_nonneg_left (add_le_add hQx hres) hC).trans ?_)
  have htwoK : 0 ≤ 2 * K := mul_nonneg (by norm_num) hK
  have hreplace := mul_le_mul_of_nonneg_left hDrift htwoK
  have hforce : 0 ≤ (4 * K + K ^ 2) * ‖H f‖ :=
    mul_nonneg (add_nonneg (mul_nonneg (by norm_num) hK) (sq_nonneg K)) (norm_nonneg _)
  apply mul_le_mul_of_nonneg_left _ hC
  nlinarith only [hreplace, hforce]

/-- Move the cutoff back outside the weighted drift using the first commutator
bound, as needed for the term with the cutoff acting on the carrier derivative. -/
theorem norm_cutoff_carrier_weighted_drift_le (x : E)
    (hQH : ∀ u, Q (H u) = H (Q u))
    (hfirst : ‖H (carrierCommutator D Q x)‖ ≤ K * ‖x‖) :
    ‖Q (H (D x))‖ ≤ ‖H (D (Q x))‖ + K * ‖x‖ := by
  have h : Q (H (D x)) = H (D (Q x)) - H (carrierCommutator D Q x) := by
    rw [hQH, carrierCommutator_apply, map_sub]
    abel
  rw [h]
  exact (norm_sub_le _ _).trans (add_le_add (le_refl _) hfirst)

end NLW
