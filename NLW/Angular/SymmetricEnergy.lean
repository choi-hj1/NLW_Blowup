module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Energy of a symmetrized regularized evolution

The regularizer takes its values in a common smooth domain. Spatial derivatives act only
on that domain, while the time derivative and energy are taken in the ambient space.
The submodule can be a dense smooth core. No closure or density step is needed for
the regularized calculation.
-/

public section

namespace NLW

open scoped BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- The product rule for a time-dependent symmetric quadratic form. -/
theorem hasDerivWithinAt_symmetric_energy {u : ℝ → E} {A : ℝ → E →L[ℝ] E}
    {v : E} {A' : E →L[ℝ] E} {s : Set ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u v s t) (hA : HasDerivWithinAt A A' s t)
    (hAs : (A t : E →ₗ[ℝ] E).IsSymmetric) :
    HasDerivWithinAt (fun r => ⟪u r, A r (u r)⟫)
      (⟪u t, A' (u t)⟫ + 2 * ⟪v, A t (u t)⟫) s t := by
  convert hu.inner ℝ (hA.clm_apply hu) using 1
  rw [inner_add_right, ← hAs.apply_clm (u t) v, real_inner_comm (A t (u t)) v]
  ring

section Domain

variable {D : Submodule ℝ E} {P : E →ₗ[ℝ] D}
variable {A B : E →L[ℝ] E} {X C : D →ₗ[ℝ] E}

/-- Move the outside regularizer to the energy test, then integrate by parts on the
smoothed input. The coefficient derivative is specified by the spatial product rule. -/
theorem neg_two_inner_regularized_transport
    (hP : (D.subtype.comp P).IsSymmetric)
    (hA : (A : E →ₗ[ℝ] E).IsSymmetric)
    (hS : ((A.comp B : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric)
    (hD : ∀ w : D, A (B w) ∈ D)
    (hX : ∀ w z : D, ⟪X w, (z : E)⟫ = -⟪(w : E), X z⟫)
    (hprod : ∀ w : D, X ⟨A (B w), hD w⟩ = A (B (X w)) + C w)
    (u : E) :
    -2 * ⟪(P (B (X (P u))) : E), A u⟫ =
      ⟪(P u : E), C (P u)⟫ -
        2 * ⟪B (X (P u)), (P (A u) : E) - A (P u)⟫ := by
  have hmove : ⟪(P (B (X (P u))) : E), A u⟫ =
      ⟪B (X (P u)), (P (A u) : E)⟫ := hP _ _
  have hskew := hX (P u) ⟨A (B (P u)), hD (P u)⟩
  change ⟪X (P u), A (B (P u))⟫ =
    -⟪(P u : E), X ⟨A (B (P u)), hD (P u)⟩⟫ at hskew
  have hsym : ⟪A (B (X (P u))), (P u : E)⟫ =
      ⟪X (P u), A (B (P u))⟫ := hS _ _
  rw [hprod, inner_add_right, ← real_inner_comm (P u : E) (A (B (X (P u)))),
    hsym] at hskew
  have htest :
      ⟪B (X (P u)), A (P u)⟫ = ⟪X (P u), A (B (P u))⟫ :=
    (hA.apply_clm _ _).symm.trans hsym
  rw [hmove, inner_sub_right, htest]
  linarith only [hskew]

/-- The exact transport contribution is uniformly bounded as the smoothing scale varies.
The factor of the scale in the commutator cancels its reciprocal in the smoothed derivative. -/
theorem abs_regularized_transport_correction_le
    {τ L K M N : ℝ} (hτ : 0 < τ) (hK : 0 ≤ K)
    (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hP : ∀ v, ‖(P v : E)‖ ≤ ‖v‖)
    (hcomm : ∀ v, ‖(P (A v) : E) - A (P v)‖ ≤ (L * τ) * ‖v‖)
    (hXP : ∀ v, ‖X (P v)‖ ≤ (K / τ) * ‖v‖)
    (hB : ∀ v, ‖B v‖ ≤ M * ‖v‖)
    (hC : ∀ w : D, ‖C w‖ ≤ N * ‖(w : E)‖) (u : E) :
    |⟪(P u : E), C (P u)⟫ - 2 * ⟪B (X (P u)), (P (A u) : E) - A (P u)⟫| ≤
      (N + 2 * M * K * L) * ‖u‖ ^ 2 := by
  have hcoef : |⟪(P u : E), C (P u)⟫| ≤ N * ‖u‖ ^ 2 := by
    calc
      _ ≤ ‖(P u : E)‖ * ‖C (P u)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖u‖ * (N * ‖u‖) :=
        mul_le_mul (hP u) ((hC _).trans (mul_le_mul_of_nonneg_left (hP u) hN))
          (norm_nonneg _) (norm_nonneg _)
      _ = _ := by ring
  have herror :
      |⟪B (X (P u)), (P (A u) : E) - A (P u)⟫| ≤ M * K * L * ‖u‖ ^ 2 := by
    calc
      _ ≤ ‖B (X (P u))‖ * ‖(P (A u) : E) - A (P u)‖ := abs_real_inner_le_norm _ _
      _ ≤ (M * ((K / τ) * ‖u‖)) * ((L * τ) * ‖u‖) :=
        mul_le_mul ((hB _).trans (mul_le_mul_of_nonneg_left (hXP u) hM)) (hcomm u)
          (norm_nonneg _) (mul_nonneg hM (mul_nonneg (div_nonneg hK hτ.le) (norm_nonneg _)))
      _ = _ := by field_simp [hτ.ne']
  calc
    _ ≤ |⟪(P u : E), C (P u)⟫| +
        2 * |⟪B (X (P u)), (P (A u) : E) - A (P u)⟫| := by
      rw [sub_eq_add_neg]
      simpa only [abs_neg, abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)] using
        abs_add_le ⟪(P u : E), C (P u)⟫ (-(2 * ⟪B (X (P u)), (P (A u) : E) - A (P u)⟫))
    _ ≤ N * ‖u‖ ^ 2 + 2 * (M * K * L * ‖u‖ ^ 2) :=
      add_le_add hcoef (mul_le_mul_of_nonneg_left herror zero_le_two)
    _ = _ := by ring

/-- Differentiate the energy of one word satisfying the regularized evolution. Its exact
rate consists of the time derivative of the symmetrizer, the forcing, the coefficient
derivatives, and the commutator with the outer regularizer. The bound is scale independent. -/
theorem hasDerivWithinAt_regularized_symmetric_energy
    {ι : Type*} [Fintype ι] {u : ℝ → E} {A : ℝ → E →L[ℝ] E}
    {A' : E →L[ℝ] E} {s : Set ℝ} {t : ℝ}
    {B : ι → E →L[ℝ] E} {X C : ι → D →ₗ[ℝ] E} {g : E}
    {τ L T M₀ : ℝ} {K M N : ι → ℝ}
    (hτ : 0 < τ) (hK : ∀ i, 0 ≤ K i)
    (hM : ∀ i, 0 ≤ M i) (hN : ∀ i, 0 ≤ N i)
    (hu : HasDerivWithinAt u (-(∑ i, (P (B i (X i (P (u t)))) : E)) + g) s t)
    (hA : HasDerivWithinAt A A' s t)
    (hAs : (A t : E →ₗ[ℝ] E).IsSymmetric)
    (hP : (D.subtype.comp P).IsSymmetric)
    (hS : ∀ i, (((A t).comp (B i) : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric)
    (hD : ∀ i (w : D), A t (B i w) ∈ D)
    (hX : ∀ i (w z : D), ⟪X i w, (z : E)⟫ = -⟪(w : E), X i z⟫)
    (hprod : ∀ i (w : D), X i ⟨A t (B i w), hD i w⟩ = A t (B i (X i w)) + C i w)
    (hPn : ∀ v, ‖(P v : E)‖ ≤ ‖v‖)
    (hcomm : ∀ v, ‖(P (A t v) : E) - A t (P v)‖ ≤ (L * τ) * ‖v‖)
    (hXP : ∀ i v, ‖X i (P v)‖ ≤ (K i / τ) * ‖v‖)
    (hBn : ∀ i v, ‖B i v‖ ≤ M i * ‖v‖)
    (hCn : ∀ i (w : D), ‖C i w‖ ≤ N i * ‖(w : E)‖)
    (hAn : ∀ v, ‖A t v‖ ≤ M₀ * ‖v‖) (hAtn : ∀ v, ‖A' v‖ ≤ T * ‖v‖) :
    ∃ e', HasDerivWithinAt (fun r => ⟪u r, A r (u r)⟫) e' s t ∧
      e' = ⟪u t, A' (u t)⟫ + 2 * ⟪g, A t (u t)⟫ +
        ∑ i, (⟪(P (u t) : E), C i (P (u t))⟫ -
          2 * ⟪B i (X i (P (u t))), (P (A t (u t)) : E) - A t (P (u t))⟫) ∧
      |e'| ≤ (T + ∑ i, (N i + 2 * M i * K i * L)) * ‖u t‖ ^ 2 +
        2 * M₀ * ‖g‖ * ‖u t‖ := by
  let q (i : ι) := ⟪(P (u t) : E), C i (P (u t))⟫ -
    2 * ⟪B i (X i (P (u t))), (P (A t (u t)) : E) - A t (P (u t))⟫
  refine ⟨⟪u t, A' (u t)⟫ + 2 * ⟪g, A t (u t)⟫ + ∑ i, q i, ?_, rfl, ?_⟩
  · have he := hasDerivWithinAt_symmetric_energy hu hA hAs
    convert he using 1
    simp only [inner_add_left, inner_neg_left, sum_inner]
    have hterm (i : ι) : -2 * ⟪(P (B i (X i (P (u t)))) : E), A t (u t)⟫ = q i :=
      neg_two_inner_regularized_transport hP hAs (hS i) (hD i) (hX i) (hprod i) (u t)
    rw [← Finset.sum_congr rfl (fun i _ => hterm i), ← Finset.mul_sum]
    ring
  · have htime : |⟪u t, A' (u t)⟫| ≤ T * ‖u t‖ ^ 2 := by
      calc
        _ ≤ ‖u t‖ * ‖A' (u t)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖u t‖ * (T * ‖u t‖) := mul_le_mul_of_nonneg_left (hAtn _) (norm_nonneg _)
        _ = _ := by ring
    have hforce : |2 * ⟪g, A t (u t)⟫| ≤ 2 * M₀ * ‖g‖ * ‖u t‖ := by
      rw [abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
      calc
        _ ≤ 2 * (‖g‖ * ‖A t (u t)‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) zero_le_two
        _ ≤ 2 * (‖g‖ * (M₀ * ‖u t‖)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hAn _) (norm_nonneg _)) zero_le_two
        _ = _ := by ring
    have hsum : |∑ i, q i| ≤ (∑ i, (N i + 2 * M i * K i * L)) * ‖u t‖ ^ 2 := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      exact abs_regularized_transport_correction_le hτ (hK i) (hM i) (hN i)
        hPn hcomm (hXP i) (hBn i) (hCn i) (u t)
    exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add htime hforce)) hsum)).trans_eq (by ring)

end Domain

section Words

variable {ω : Type*} [Fintype ω]
variable {u : ω → ℝ → E} {A : ℝ → E →L[ℝ] E}

/-- Sum the one-word rates. A single use of Young's inequality in each forcing
pairing gives an estimate in terms of the summed squared norms. -/
theorem hasDerivWithinAt_sum_symmetric_word_energy
    {g : ω → E} {e' : ω → ℝ} {s : Set ℝ} {t c M : ℝ}
    (he : ∀ w, HasDerivWithinAt (fun r => ⟪u w r, A r (u w r)⟫) (e' w) s t)
    (hbound : ∀ w, |e' w| ≤ c * ‖u w t‖ ^ 2 + 2 * M * ‖g w‖ * ‖u w t‖) :
    HasDerivWithinAt (fun r => ∑ w, ⟪u w r, A r (u w r)⟫) (∑ w, e' w) s t ∧
      |∑ w, e' w| ≤ (c + 1) * (∑ w, ‖u w t‖ ^ 2) + M ^ 2 * ∑ w, ‖g w‖ ^ 2 := by
  refine ⟨HasDerivWithinAt.fun_sum (fun w _ => he w), ?_⟩
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun w _ => (hbound w).trans ?_)
  nlinarith only [sq_nonneg (‖u w t‖ - M * ‖g w‖)]

/-- Uniform positivity and a uniform squared forcing bound give a Grönwall estimate for
the summed energy on a closed time interval and hence for the summed squared word norms. -/
theorem sum_symmetric_word_energy_le_gronwall
    {g : ω → ℝ → E} {e' : ω → ℝ → ℝ} {a b μ c M G : ℝ}
    (hab : a ≤ b) (hμ : 0 < μ) (hc : 0 ≤ c)
    (hcont : ∀ w, ContinuousOn (fun r => ⟪u w r, A r (u w r)⟫) (Set.Icc a b))
    (he : ∀ t ∈ Set.Ico a b, ∀ w,
      HasDerivWithinAt (fun r => ⟪u w r, A r (u w r)⟫) (e' w t) (Set.Ici t) t)
    (hbound : ∀ t ∈ Set.Ico a b, ∀ w,
      |e' w t| ≤ c * ‖u w t‖ ^ 2 + 2 * M * ‖g w t‖ * ‖u w t‖)
    (hcoer : ∀ t ∈ Set.Icc a b, ∀ v, μ * ‖v‖ ^ 2 ≤ ⟪v, A t v⟫)
    (hg : ∀ t ∈ Set.Ico a b, (∑ w, ‖g w t‖ ^ 2) ≤ G)
    {t : ℝ} (ht : t ∈ Set.Icc a b) :
    let bound := gronwallBound (∑ w, ⟪u w a, A a (u w a)⟫) ((c + 1) / μ) (M ^ 2 * G) (t - a)
    (∑ w, ⟪u w t, A t (u w t)⟫) ≤ bound ∧ (∑ w, ‖u w t‖ ^ 2) ≤ bound / μ := by
  let energy (r : ℝ) := ∑ w, ⟪u w r, A r (u w r)⟫
  have hcoer_sum (r : ℝ) (hr : r ∈ Set.Icc a b) : μ * (∑ w, ‖u w r‖ ^ 2) ≤ energy r := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun w _ => hcoer r hr (u w r)
  have henergy_nonneg (r : ℝ) (hr : r ∈ Set.Icc a b) : 0 ≤ energy r :=
    (mul_nonneg hμ.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (hcoer_sum r hr)
  have hrate (r : ℝ) (hr : r ∈ Set.Ico a b) :=
    hasDerivWithinAt_sum_symmetric_word_energy (he r hr) (hbound r hr)
  have hmajor (r : ℝ) (hr : r ∈ Set.Ico a b) :
      ‖∑ w, e' w r‖ ≤ ((c + 1) / μ) * ‖energy r‖ + M ^ 2 * G := by
    have hr' : r ∈ Set.Icc a b := ⟨hr.1, hr.2.le⟩
    have hn : (∑ w, ‖u w r‖ ^ 2) ≤ energy r / μ :=
      (le_div_iff₀ hμ).2 (by rw [mul_comm]; exact hcoer_sum r hr')
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (henergy_nonneg r hr')]
    calc
      _ ≤ (c + 1) * (∑ w, ‖u w r‖ ^ 2) + M ^ 2 * ∑ w, ‖g w r‖ ^ 2 := (hrate r hr).2
      _ ≤ (c + 1) * (energy r / μ) + M ^ 2 * G :=
        add_le_add (mul_le_mul_of_nonneg_left hn (add_nonneg hc zero_le_one))
          (mul_le_mul_of_nonneg_left (hg r hr) (sq_nonneg _))
      _ = _ := by ring
  have hcontinuous : ContinuousOn energy (Set.Icc a b) :=
    continuousOn_finsetSum _ fun w _ => hcont w
  have hinitial : ‖energy a‖ ≤ energy a :=
    (Real.norm_of_nonneg (henergy_nonneg a ⟨le_rfl, hab⟩)).le
  have henergy := norm_le_gronwallBound_of_norm_deriv_right_le hcontinuous
    (fun r hr => (hrate r hr).1) hinitial hmajor t ht
  rw [Real.norm_of_nonneg (henergy_nonneg t ht)] at henergy
  exact ⟨henergy, (le_div_iff₀ hμ).2 (by rw [mul_comm]; exact (hcoer_sum t ht).trans henergy)⟩

end Words

end NLW
