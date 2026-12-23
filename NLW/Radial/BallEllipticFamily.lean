module

public import NLW.Radial.BallEllipticChart

import all NLW.Radial.PhysicalBallSobolevBootstrap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Exchanging time derivatives for spatial derivatives in a chart

Section 5.5 (the elliptic part of (5.44)). The fields `u n` are the time derivatives of order `n` of
one field. The spatial part of the equation of `u n` is elliptic, and its right side contains the
source, first derivatives of `u n`, first derivatives of `u (n + 1)` and `u (n + 2)`. An induction
over nested balls bounds all spatial derivatives, each additional one using one time derivative
less.
-/

public section

open MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace

namespace NLW

/-- The coefficients of the operator in one ball chart: the second-order spatial
part, the drift, the mixed time and space part and the pure time part. -/
structure BallChartData where
  second : Fin 3 × Fin 3 → Space → ℝ
  first : Fin 3 → Space → ℝ
  mixed : Fin 3 → Space → ℝ
  time : Space → ℝ

/-- Smoothness, the bounds of the derivatives of order at most `m` on the ball of
radius `2 ρ`, and ellipticity at the center, all with one constant `Λ`. -/
structure BallChartData.Regular (D : BallChartData) (m : ℕ) (ρ Λ : ℝ) : Prop where
  smooth_second : ∀ i, ContDiff ℝ ∞ (D.second i)
  smooth_first : ∀ i, ContDiff ℝ ∞ (D.first i)
  smooth_mixed : ∀ i, ContDiff ℝ ∞ (D.mixed i)
  smooth_time : ContDiff ℝ ∞ D.time
  second_le : ∀ i, BallCoeffLe (closedBall 0 (2 * ρ)) m (D.second i) Λ
  first_le : ∀ i, BallCoeffLe (closedBall 0 (2 * ρ)) m (D.first i) Λ
  mixed_le : ∀ i, BallCoeffLe (closedBall 0 (2 * ρ)) m (D.mixed i) Λ
  time_le : BallCoeffLe (closedBall 0 (2 * ρ)) m D.time Λ
  elliptic : ∀ ξ : Space, Λ⁻¹ * ‖ξ‖ ^ 2 ≤
    ∑ i, D.second i 0 * ⟪ξ, ballFrame i.1⟫_ℝ * ⟪ξ, ballFrame i.2⟫_ℝ

/-- The spatial principal part of the chart operator. -/
@[expose] noncomputable def BallChartData.principal (D : BallChartData) (u : Space → ℂ) :
    Space → ℂ :=
  ballChartPrincipal D.second (fun i => ballFrame i.1) (fun i => ballFrame i.2) u

/-- The terms of the equation of `u n` other than the spatial principal part and
the source. -/
@[expose] noncomputable def BallChartData.lower (D : BallChartData) (u : ℕ → Space → ℂ) (n : ℕ) :
    Space → ℂ :=
  (∑ i, (fun x => (D.first i x : ℂ)) * ballChartDerivative (ballFrame i) (u n)) +
    (∑ i, (fun x => (D.mixed i x : ℂ)) * ballChartDerivative (ballFrame i) (u (n + 1))) +
    (fun x => (D.time x : ℂ)) * u (n + 2)

private theorem contDiff_coe' {a : Space → ℝ} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ fun x => (a x : ℂ) := Complex.ofRealCLM.contDiff.comp ha

private theorem contDiff_sum' {f : Fin 3 → Space → ℂ} (hf : ∀ i, ContDiff ℝ ∞ (f i)) :
    ContDiff ℝ ∞ (∑ i, f i) := by
  rw [show (∑ i, f i) = fun x => ∑ i, f i x from funext fun x => Finset.sum_apply _ _ _]
  exact ContDiff.sum fun i _ => hf i

/-- The lower-order terms are controlled by the derivatives of the family. -/
private theorem lower_jetLe {D : BallChartData} {M : ℕ} {ρ Λ : ℝ} (hD : D.Regular M ρ Λ)
    (hΛ : 1 ≤ Λ) {S : Set Space} (hS : IsCompact S) (hSρ : S ⊆ closedBall 0 (2 * ρ))
    {u : ℕ → Space → ℂ} (hu : ∀ n, ContDiff ℝ ∞ (u n)) {n j : ℕ} (hj : j ≤ M) {A : ℝ} (hA : 0 ≤ A)
    (h₀ : BallJetLe S (j + 1) (u n) A) (h₁ : BallJetLe S (j + 1) (u (n + 1)) A)
    (h₂ : BallJetLe S j (u (n + 2)) A) :
    ContDiff ℝ ∞ (D.lower u n) ∧ BallJetLe S j (D.lower u n) (14 * 2 ^ j * Λ * A) := by
  have hΛ₀ : 0 ≤ Λ := zero_le_one.trans hΛ
  have hc {a : Space → ℝ} (h : BallCoeffLe (closedBall 0 (2 * ρ)) M a Λ) : BallCoeffLe S j a Λ :=
    fun w hw x hx => h w (hw.trans hj) x (hSρ hx)
  have hd (n : ℕ) (i : Fin 3) := contDiff_ballChartDerivative (ballFrame i) (hu n)
  have s₁ (i : Fin 3) := (contDiff_coe' (hD.smooth_first i)).mul (hd n i)
  have s₂ (i : Fin 3) := (contDiff_coe' (hD.smooth_mixed i)).mul (hd (n + 1) i)
  have s₃ := (contDiff_coe' hD.smooth_time).mul (hu (n + 2))
  have b₁ := BallJetLe.sum hS s₁ fun i => BallJetLe.coeff_mul hS (hD.smooth_first i) (hd n i) hΛ₀ hA
    (hc (hD.first_le i)) (h₀.derivative (hu n) i)
  have b₂ := BallJetLe.sum hS s₂ fun i => BallJetLe.coeff_mul hS (hD.smooth_mixed i) (hd (n + 1) i)
    hΛ₀ hA (hc (hD.mixed_le i)) (h₁.derivative (hu (n + 1)) i)
  have b₃ := BallJetLe.coeff_mul hS hD.smooth_time (hu (n + 2)) hΛ₀ hA (hc hD.time_le) h₂
  refine ⟨((contDiff_sum' s₁).add (contDiff_sum' s₂)).add s₃, ?_⟩
  have h := BallJetLe.add hS ((contDiff_sum' s₁).add (contDiff_sum' s₂)) s₃
    (BallJetLe.add hS (contDiff_sum' s₁) (contDiff_sum' s₂) b₁ b₂) b₃
  refine fun w hw => (h w hw).trans_eq ?_
  simp only [Fintype.card_fin]
  push_cast
  ring

/-- The nested radii of the induction, as multiples of `ρ`. -/
private noncomputable def nestedRadius (j : ℕ) : ℝ := 1 + ((j : ℝ) + 1)⁻¹

private theorem nestedRadius_zero : nestedRadius 0 = 2 := by norm_num [nestedRadius]

private theorem one_lt_nestedRadius (j : ℕ) : 1 < nestedRadius j :=
  lt_add_of_pos_right _ (by positivity)

private theorem nestedRadius_succ_lt (j : ℕ) : nestedRadius (j + 1) < nestedRadius j := by
  unfold nestedRadius
  have h : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have h' := inv_strictAnti₀ h (by push_cast; linarith : (j : ℝ) + 1 < ((j + 1 : ℕ) : ℝ) + 1)
  linarith only [h']

private theorem nestedRadius_le_two (j : ℕ) : nestedRadius j ≤ 2 := by
  have h : ((j : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [(Nat.cast_nonneg j : (0:ℝ) ≤ j)])
  unfold nestedRadius
  linarith only [h]

/-- The induction over the order of the spatial derivatives, on nested balls. -/
private theorem exists_family_jets_nested (M : ℕ) : ∀ j : ℕ, ∃ (C : ℝ) (q : ℕ), 1 ≤ C ∧
    ∀ (ρ Λ P : ℝ) (D : BallChartData), 0 < ρ → ρ ≤ 1 → 1 ≤ Λ → Λ ≤ P → ρ⁻¹ ≤ P →
      120 * Λ ^ 2 * ρ ≤ 1 →
      D.Regular (M + 1) ρ Λ → ∀ u h : ℕ → Space → ℂ, (∀ n, ContDiff ℝ ∞ (u n)) →
      (∀ n, ContDiff ℝ ∞ (h n)) → (∀ n, D.principal (u n) = h n + D.lower u n) →
      ∀ A : ℝ, 0 ≤ A →
      (∀ n, ∀ w : List (Fin 3), w.length ≤ 1 → w.length + n ≤ M →
        ballChartL2Norm (closedBall 0 (2 * ρ)) (ballChartJet (w.map ballFrame) (u n)) ≤ A) →
      (∀ n, ∀ w : List (Fin 3), w.length + n + 2 ≤ M →
        ballChartL2Norm (closedBall 0 (2 * ρ)) (ballChartJet (w.map ballFrame) (h n)) ≤ A) →
      ∀ n, ∀ w : List (Fin 3), w.length ≤ j → w.length + n ≤ M →
        ballChartL2Norm (closedBall 0 (nestedRadius j * ρ)) (ballChartJet (w.map ballFrame) (u n)) ≤
          C * P ^ q * A := by
  intro j
  induction j with
  | zero =>
    refine ⟨1, 0, le_rfl, ?_⟩
    intro ρ Λ P D _ _ _ _ _ _ _ u h _ _ _ A _ hbase _ n w hw hn
    rw [nestedRadius_zero, pow_zero, one_mul, one_mul]
    exact hbase n w (hw.trans zero_le_one) hn
  | succ j ih =>
    obtain ⟨C, q, hC, ih⟩ := ih
    obtain ⟨C₂, hC₂, hstep⟩ := exists_ballElliptic_second_step
      (zero_lt_one.trans (one_lt_nestedRadius (j + 1))) (nestedRadius_succ_lt j)
      (nestedRadius_le_two j) M
    refine ⟨C₂ * (1 + 14 * 2 ^ M) * C, q + 6, ?_, ?_⟩
    · have h₁ : (1 : ℝ) ≤ 1 + 14 * 2 ^ M := le_add_of_nonneg_right (by positivity)
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hC₂ h₁) hC
    intro ρ Λ P D hρ hρ₁ hΛ₁ hΛP hρP hsmall hD u h hu hh heq A hA hbase hsrc n w hw hn
    have ih := ih ρ Λ P D hρ hρ₁ hΛ₁ hΛP hρP hsmall hD u h hu hh heq A hA hbase hsrc
    have hP₁ : 1 ≤ P := hΛ₁.trans hΛP
    have hP : 0 < P := zero_lt_one.trans_le hP₁
    set r := nestedRadius j with hr
    have hS : IsCompact (closedBall (0 : Space) (r * ρ)) := isCompact_closedBall _ _
    have hSρ : closedBall (0 : Space) (r * ρ) ⊆ closedBall 0 (2 * ρ) :=
      closedBall_subset_closedBall (mul_le_mul_of_nonneg_right (nestedRadius_le_two j) hρ.le)
    have hin : closedBall (0 : Space) (nestedRadius (j + 1) * ρ) ⊆ closedBall 0 (2 * ρ) :=
      closedBall_subset_closedBall (mul_le_mul_of_nonneg_right (nestedRadius_le_two _) hρ.le)
    have hmono {T : Set Space} (hT : T ⊆ closedBall 0 (2 * ρ)) (v : List (Fin 3)) {g : Space → ℂ}
        (hg : ContDiff ℝ ∞ g) : ballChartL2Norm T (ballChartJet (v.map ballFrame) g) ≤
          ballChartL2Norm (closedBall 0 (2 * ρ)) (ballChartJet (v.map ballFrame) g) :=
      ballChartL2Norm_mono (isCompact_closedBall _ _) hT Subset.rfl
        (contDiff_ballChartJet _ hg).continuous
    have hE : (1 : ℝ) ≤ 1 + 14 * 2 ^ M := le_add_of_nonneg_right (by positivity)
    set B := C * P ^ q * A with hB
    have hCq : 1 ≤ C * P ^ q := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hP₁)
    have hAB : A ≤ B := le_mul_of_one_le_left hA hCq
    have hB₀ : 0 ≤ B := hA.trans hAB
    set B' := (1 + 14 * 2 ^ M) * P * B with hB'
    have hBB' : B ≤ B' := le_mul_of_one_le_left hB₀ (one_le_mul_of_one_le_of_one_le hE hP₁)
    have hfin : C₂ * P ^ 5 * B' = C₂ * (1 + 14 * 2 ^ M) * C * P ^ (q + 6) * A := by
      rw [hB', hB]; ring
    have hC₂P : 1 ≤ C₂ * P ^ 5 := one_le_mul_of_one_le_of_one_le hC₂ (one_le_pow₀ hP₁)
    rw [← hfin]
    have hB'₀ : 0 ≤ B' := hB₀.trans hBB'
    have hlow : w.length ≤ 1 → ballChartL2Norm (closedBall 0 (nestedRadius (j + 1) * ρ))
        (ballChartJet (w.map ballFrame) (u n)) ≤ C₂ * P ^ 5 * B' := fun hw₁ =>
      ((hmono hin w (hu n)).trans (hbase n w hw₁ hn)).trans
        ((hAB.trans hBB').trans (le_mul_of_one_le_left hB'₀ hC₂P))
    match w, hw, hn, hlow with
    | [], _, _, hlow => exact hlow (by simp)
    | [k], _, _, hlow => exact hlow (by simp)
    | k :: l :: w, hw, hn, _ =>
      simp only [List.length_cons] at hw hn
      have h₀ : BallJetLe (closedBall 0 (r * ρ)) (w.length + 1) (u n) B :=
        fun v hv => ih n v (by omega) (by omega)
      have h₁ : BallJetLe (closedBall 0 (r * ρ)) (w.length + 1) (u (n + 1)) B :=
        fun v hv => ih (n + 1) v (by omega) (by omega)
      have h₂ : BallJetLe (closedBall 0 (r * ρ)) w.length (u (n + 2)) B :=
        fun v hv => ih (n + 2) v (by omega) (by omega)
      obtain ⟨hs, hl⟩ := lower_jetLe hD hΛ₁ hS hSρ hu (by omega : w.length ≤ M + 1) hB₀ h₀ h₁ h₂
      have hh₁ : BallJetLe (closedBall 0 (r * ρ)) w.length (h n) A := fun v hv =>
        (hmono hSρ v (hh n)).trans (hsrc n v (by omega))
      have hE' := BallJetLe.add hS (hh n) hs hh₁ hl w le_rfl
      rw [← heq n] at hE'
      refine hstep ρ Λ P hρ hρ₁ hΛ₁ hΛP hρP hsmall D.second hD.smooth_second hD.second_le
        hD.elliptic (u n) (hu n) B' hB'₀ w (by omega) (fun v hv => (h₀ v hv).trans hBB')
        (hE'.trans ?_) k l
      have h₃ : (2 : ℝ) ^ w.length ≤ 2 ^ M := pow_le_pow_right₀ one_le_two (by omega)
      have h₄ : 14 * 2 ^ w.length * Λ * B ≤ 14 * 2 ^ M * P * B := by gcongr
      have h₅ : B ≤ P * B := le_mul_of_one_le_left hB₀ hP₁
      rw [hB']
      linarith only [hAB, h₄, h₅]

/-- Section 5.5, the elliptic part of (5.44) in one chart. Let `u n` satisfy the equations whose
spatial part is elliptic and whose right sides contain the source `h n`, `∇ u n`, `∇ u (n + 1)` and
`u (n + 2)`. Then all spatial derivatives of `u n` whose order plus `n` is at most `M` are bounded
on the inner ball by a power of `P` times the bound `A` on the outer ball for the derivatives of
spatial order at most one and for the sources. The radius `ρ` is at most a multiple of `Λ⁻¹ ^ 2` for
the coefficient bound `Λ`, and `P` bounds `Λ` and `ρ⁻¹`. -/
theorem exists_ballElliptic_family (M : ℕ) : ∃ (C : ℝ) (q : ℕ), 1 ≤ C ∧
    ∀ (ρ Λ P : ℝ) (D : BallChartData), 0 < ρ → ρ ≤ 1 → 1 ≤ Λ → Λ ≤ P → ρ⁻¹ ≤ P →
      120 * Λ ^ 2 * ρ ≤ 1 →
      D.Regular (M + 1) ρ Λ → ∀ u h : ℕ → Space → ℂ, (∀ n, ContDiff ℝ ∞ (u n)) →
      (∀ n, ContDiff ℝ ∞ (h n)) → (∀ n, D.principal (u n) = h n + D.lower u n) →
      ∀ A : ℝ, 0 ≤ A →
      (∀ n, ∀ w : List (Fin 3), w.length ≤ 1 → w.length + n ≤ M →
        ballChartL2Norm (closedBall 0 (2 * ρ)) (ballChartJet (w.map ballFrame) (u n)) ≤ A) →
      (∀ n, ∀ w : List (Fin 3), w.length + n + 2 ≤ M →
        ballChartL2Norm (closedBall 0 (2 * ρ)) (ballChartJet (w.map ballFrame) (h n)) ≤ A) →
      ∀ n, ∀ w : List (Fin 3), w.length + n ≤ M →
        ballChartL2Norm (closedBall 0 ρ) (ballChartJet (w.map ballFrame) (u n)) ≤
          C * P ^ q * A := by
  obtain ⟨C, q, hC, H⟩ := exists_family_jets_nested M M
  refine ⟨C, q, hC, fun ρ Λ P D hρ hρ₁ hΛ₁ hΛP hρP hsmall hD u h hu hh heq A hA hbase hsrc
    n w hn => ?_⟩
  refine (ballChartL2Norm_mono (isCompact_closedBall _ _) (closedBall_subset_closedBall ?_)
    Subset.rfl (contDiff_ballChartJet _ (hu n)).continuous).trans
      (H ρ Λ P D hρ hρ₁ hΛ₁ hΛP hρP hsmall hD u h hu hh heq A hA hbase hsrc n w (by omega) hn)
  exact le_mul_of_one_le_left hρ.le (one_lt_nestedRadius M).le

end NLW
