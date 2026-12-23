module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-! # The low-cutoff carrier pairing (Lemma 8.2)

The inner product represents the real spacetime pairing. The transport operator is evaluated
on the carrier test vectors, so the integration-by-parts hypothesis can be supplied on a
common test domain. The cutoff and residual estimates are inputs from the spatial analysis.
-/

public section

open scoped InnerProductSpace

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pair the second carrier equation against the squared cutoff of the first amplitude.
Self-adjointness of the cutoff produces the squared norm of the cutoff of the second amplitude. -/
theorem carrier_cutoff_pairing
    (A : E → E) (P H : E →ₗ[ℝ] E) (u v r spatial forcing : E) (c δ : ℝ)
    (hself : ∀ x y, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ)
    (hfirst : A u = v + H r)
    (hsecond : A v - δ • v = forcing - spatial)
    (hadjoint : ⟪A v - δ • v, P (P u)⟫_ℝ =
      ⟪v, (2 * c) • P (P u) - A (P (P u))⟫_ℝ) :
    ‖P v‖ ^ 2 = ⟪spatial, P (P u)⟫_ℝ - ⟪forcing, P (P u)⟫_ℝ +
      ⟪v, (2 * c) • P (P u) - (A (P (P u)) - P (P (A u))) - P (P (H r))⟫_ℝ := by
  have hfirstP : P (P (A u)) = P (P v) + P (P (H r)) := by
    rw [hfirst, map_add, map_add]
  have hnorm : ⟪v, P (P v)⟫_ℝ = ‖P v‖ ^ 2 := by
    rw [← hself, real_inner_self_eq_norm_sq]
  have htransport : ⟪v, A (P (P u))⟫_ℝ =
      ⟪v, A (P (P u)) - P (P (A u))⟫_ℝ + (‖P v‖ ^ 2 + ⟪v, P (P (H r))⟫_ℝ) := by
    calc
      _ = ⟪v, (A (P (P u)) - P (P (A u))) + P (P (A u))⟫_ℝ := by
        rw [sub_add_cancel]
      _ = _ := by
        rw [inner_add_right, hfirstP, inner_add_right, hnorm]
  rw [hsecond, inner_sub_left, inner_sub_right, real_inner_smul_right, htransport] at hadjoint
  simp only [inner_sub_right, real_inner_smul_right] at hadjoint ⊢
  linarith only [hadjoint]

omit [InnerProductSpace ℝ E] in
/-- A high-cutoff bound and a quadratic estimate for the low cutoff control the entire
second amplitude. The square-root bound absorbs the term linear in the low-cutoff norm. -/
theorem carrier_norms_of_cutoff_sq_le (P : E → E) (v : E) {T R B : ℝ}
    (hhigh : ‖v - P v‖ ≤ T) (hlow : ‖P v‖ ^ 2 ≤ R + B * ‖v‖) (hB : 0 ≤ B) :
    ‖P v‖ ≤ Real.sqrt (2 * (R + B * T) + B ^ 2) ∧
      ‖v‖ ≤ Real.sqrt (2 * (R + B * T) + B ^ 2) + T := by
  have hsplit : ‖v‖ ≤ ‖P v‖ + T := by
    calc
      ‖v‖ = ‖P v + (v - P v)‖ := by rw [add_sub_cancel]
      _ ≤ ‖P v‖ + ‖v - P v‖ := norm_add_le _ _
      _ ≤ ‖P v‖ + T := add_le_add_right hhigh _
  have hlinear := mul_le_mul_of_nonneg_left hsplit hB
  have habsorb : ‖P v‖ ^ 2 ≤ 2 * (R + B * T) + B ^ 2 := by
    nlinarith only [hlow, hlinear, sq_nonneg (‖P v‖ - B)]
  have hcutoff := Real.le_sqrt_of_sq_le habsorb
  exact ⟨hcutoff, hsplit.trans (add_le_add_left hcutoff T)⟩

/-- Close the last carrier estimate using the prior bounds on the weighted amplitudes.
Here `timeDeriv` and `drift` are the time derivative and the spatial part on `P u`.
The comparison with `q₀ (H v)` supplies the high-frequency tail, and the comparison
with `q₀ u` supplies the unweighted norm used in the commutator bounds. -/
theorem carrier_low_bounds
    (A : E → E) (P H q₀ : E →ₗ[ℝ] E)
    (u v r spatial forcing timeDeriv drift : E) (c δ : ℝ)
    {C₀ CP CH C₁ C₂ U V F S G D : ℝ}
    (hCP : 0 ≤ CP) (hC₀ : 0 ≤ C₀) (hCH : 0 ≤ CH)
    (hself : ∀ x y, ⟪P x, y⟫_ℝ = ⟪x, P y⟫_ℝ)
    (hP : ∀ z, ‖P z‖ ≤ CP * ‖z‖)
    (hq₀ : ∀ z, ‖z‖ ≤ C₀ * ‖q₀ z‖)
    (hhigh : ∀ z, ‖z - P z‖ ≤ CH * ‖q₀ (H z)‖)
    (hU : ‖q₀ u‖ ≤ U) (hV : ‖q₀ (H v)‖ ≤ V)
    (hfirst : A u = v + H r)
    (hsecond : A v - δ • v = forcing - spatial)
    (hadjoint : ⟪A v - δ • v, P (P u)⟫_ℝ =
      ⟪v, (2 * c) • P (P u) - A (P (P u))⟫_ℝ)
    (hcomm : ‖A (P u) - P (A u)‖ ≤ C₁ * ‖u‖) (hC₁ : 0 ≤ C₁)
    (hcommSq : ‖A (P (P u)) - P (P (A u))‖ ≤ C₂ * ‖u‖) (hC₂ : 0 ≤ C₂)
    (hresidual : ‖P (H r)‖ ≤ F)
    (hspatial : |⟪spatial, P (P u)⟫_ℝ| ≤ S)
    (hforcing : |⟪forcing, P (P u)⟫_ℝ| ≤ G)
    (htransport : A (P u) = timeDeriv + (drift + (c + δ / 2) • P u))
    (hdrift : ‖drift‖ ≤ D) :
    let T := CH * V
    let B := (|2 * c| * (CP * CP) + C₂) * (C₀ * U) + CP * F
    let L := Real.sqrt (2 * (S + G + B * T) + B ^ 2)
    ‖v‖ ≤ L + T ∧
      ‖A (P u)‖ ≤ L + F + C₁ * (C₀ * U) ∧
      ‖timeDeriv‖ ≤ L + F + C₁ * (C₀ * U) + (D + |c + δ / 2| * (CP * (C₀ * U))) := by
  dsimp only
  have hu : ‖u‖ ≤ C₀ * U := (hq₀ u).trans (mul_le_mul_of_nonneg_left hU hC₀)
  have hPu : ‖P u‖ ≤ CP * (C₀ * U) := (hP u).trans (mul_le_mul_of_nonneg_left hu hCP)
  have hP₂u : ‖P (P u)‖ ≤ (CP * CP) * (C₀ * U) := by
    rw [mul_assoc]
    exact (hP (P u)).trans (mul_le_mul_of_nonneg_left hPu hCP)
  let err := (2 * c) • P (P u) - (A (P (P u)) - P (P (A u))) - P (P (H r))
  let B := (|2 * c| * (CP * CP) + C₂) * (C₀ * U) + CP * F
  have herr : ‖err‖ ≤ B := by
    have hshift : ‖(2 * c) • P (P u)‖ ≤ |2 * c| * (CP * CP) * (C₀ * U) := by
      rw [norm_smul, Real.norm_eq_abs, mul_assoc]
      exact mul_le_mul_of_nonneg_left hP₂u (abs_nonneg _)
    have hcommBound := hcommSq.trans (mul_le_mul_of_nonneg_left hu hC₂)
    have hresidual₂ := (hP (P (H r))).trans (mul_le_mul_of_nonneg_left hresidual hCP)
    calc
      ‖err‖ ≤ ‖(2 * c) • P (P u)‖ + ‖A (P (P u)) - P (P (A u))‖ +
          ‖P (P (H r))‖ := (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
      _ ≤ B := by
        dsimp only [B]
        rw [add_mul]
        exact add_le_add (add_le_add hshift hcommBound) hresidual₂
  have hpair := carrier_cutoff_pairing A P H u v r spatial forcing c δ
    hself hfirst hsecond hadjoint
  change ‖P v‖ ^ 2 = ⟪spatial, P (P u)⟫_ℝ - ⟪forcing, P (P u)⟫_ℝ + ⟪v, err⟫_ℝ at hpair
  have herrPair : ⟪v, err⟫_ℝ ≤ B * ‖v‖ := by
    rw [mul_comm]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left herr (norm_nonneg _))
  have hlow : ‖P v‖ ^ 2 ≤ S + G + B * ‖v‖ := by
    rw [hpair, sub_eq_add_neg]
    exact add_le_add (add_le_add ((le_abs_self _).trans hspatial)
      ((neg_le_abs _).trans hforcing)) herrPair
  obtain ⟨hPv, hv⟩ := carrier_norms_of_cutoff_sq_le P v
    ((hhigh v).trans (mul_le_mul_of_nonneg_left hV hCH)) hlow ((norm_nonneg _).trans herr)
  have hfirstP : P (A u) = P v + P (H r) := by rw [hfirst, map_add]
  have hAPu : ‖A (P u)‖ ≤
      Real.sqrt (2 * (S + G + B * (CH * V)) + B ^ 2) + F + C₁ * (C₀ * U) := by
    calc
      ‖A (P u)‖ = ‖(P v + P (H r)) + (A (P u) - P (A u))‖ := by
        rw [← hfirstP, add_sub_cancel]
      _ ≤ ‖P v‖ + ‖P (H r)‖ + ‖A (P u) - P (A u)‖ :=
        (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
      _ ≤ _ := add_le_add (add_le_add hPv hresidual)
        (hcomm.trans (mul_le_mul_of_nonneg_left hu hC₁))
  have hshift : ‖(c + δ / 2) • P u‖ ≤ |c + δ / 2| * (CP * (C₀ * U)) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hPu (abs_nonneg _)
  refine ⟨hv, hAPu, ?_⟩
  calc
    ‖timeDeriv‖ = ‖A (P u) - (drift + (c + δ / 2) • P u)‖ := by
      rw [htransport, add_sub_cancel_right]
    _ ≤ ‖A (P u)‖ + (‖drift‖ + ‖(c + δ / 2) • P u‖) :=
      (norm_sub_le _ _).trans (add_le_add_right (norm_add_le _ _) _)
    _ ≤ _ := add_le_add hAPu (add_le_add hdrift hshift)

end NLW
