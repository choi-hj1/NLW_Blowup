module

public import NLW.Acoustic.OutgoingFiniteBudget
public import NLW.Acoustic.OutgoingTwoLevelBootstrap

/-! # Outgoing high-order prefix budgets

The known residual gains a power of ε under positive scaled time
commutation. For the full commuted source, the high-order induction is
ordered by spatial degree, so a term may have more time letters than the
word being estimated.
-/

public section

namespace NLW

open Function MeasureTheory Set

local notation "X" => OuterTorus × UnitSphere
local notation "μ" => outerTransverseMeasure

/-- Section 4.4, (4.31): changing each time letter from `ε ∂ₛ` to `ε² ∂ₛ` gives the known residual
its weighted squared source budget. The input can be any fixed spatial derivative of the comparison
residual. -/
theorem outgoing_high_weighted_time_residual_budget
    {m : ℕ} (hm : 1 ≤ m) {ε R₀ b U V : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hR : 1 ≤ R₀)
    (hab : ε ^ 2 * R₀ ≤ b) (hb : b ≤ 3 / 2) (hV : 0 ≤ V)
    {H : ℝ → ℝ} {height ρ : X → ℝ} (hH : Continuous H) (hh : Continuous height)
    (hρ : Continuous ρ) (hρn : ∀ x, 0 ≤ ρ x) (hρV : (∫ x, ρ x ∂μ) ≤ V)
    (N : ℕ) (f : ℝ → X → ℝ)
    (hf : ∀ t ∈ Icc (ε ^ 2 * R₀) b, ∀ x,
      |ε ^ m * iteratedDeriv m (fun s ↦ f s x) t| ≤ U * ε ^ 2) :
    let r (t : ℝ) (x : X) := ε ^ (2 * m) * iteratedDeriv m (fun s ↦ f s x) t
    ContinuousOn (uncurry r) (Icc (ε ^ 2 * R₀) b ×ˢ (univ : Set X)) →
      (∫ t in (ε ^ 2 * R₀)..b, ∫ x, finiteAcousticDiskCutoff N H height t x *
        (ρ x * r t x ^ 2) ∂μ) / (ε ^ 6 * (R₀ ^ (1 / 8 : ℝ)) ^ 2) ≤
        V * U ^ 2 * (3 / 2) / (R₀ ^ (1 / 8 : ℝ)) ^ 2 := by
  intro r hr
  refine outgoing_high_weighted_source_div_bootstrap_le hε hR hab hb hV
    hH hh hρ hρn hρV N hr ?_
  intro t ht x
  exact outgoing_scaled_time_residual_le hm hε.le hε₁ (hf t ht x)

/-- Section 4.4, (4.31): the normalized terminal energy and dissipation are bounded uniformly in the
prefix length when both commuted forcing norms have the known residual size. -/
theorem outgoing_high_normalized_energy_le_of_scaled_source
    {m : ℕ} {ε a b C U I₀ : ℝ} {E E' B w v f h : ℝ → ℝ}
    (hm : 1 ≤ m) (hε : 0 < ε) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 3 / 2)
    (hC : 0 ≤ C) (hsmall : C * ε ≤ 1 / 16) (hI₀ : 0 ≤ I₀)
    (hinit : E a ≤ I₀ * ε ^ 6)
    (hE : ContinuousOn E (Icc a b))
    (hw : IntervalIntegrable (fun t ↦ w t ^ 2) volume a b)
    (hd : ∀ t ∈ Ioo a b, HasDerivAt E (E' t) t)
    (hB : ∀ t ∈ Ioo a b, w t ^ 2 / 4 ≤ B t)
    (hlo : ∀ t ∈ Ioo a b, (t * w t ^ 2 + v t ^ 2) / 4 ≤ E t)
    (hf : ∀ t ∈ Ioo a b, |f t| ≤ U * ε ^ 3 ∧ |h t| ≤ U * ε ^ 3)
    (hout : ∀ t ∈ Ioo a b, E' t ≤ (1 - 2 * (m : ℝ)) * B t +
      C * (t * w t ^ 2 + v t ^ 2 + w t * v t + ε * w t ^ 2 + w t * f t + v t * h t)) :
    (E b + (∫ t in a..b, w t ^ 2) / 16) / ε ^ 6 ≤
      Real.exp ((6 * C + 16 * C ^ 2) * (3 / 2)) *
        (I₀ + (4 * C ^ 2 + C / 2) * (2 * U ^ 2) * (3 / 2)) := by
  let K := 6 * C + 16 * C ^ 2
  let Q := 4 * C ^ 2 + C / 2
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hQ : 0 ≤ Q := by dsimp only [Q]; positivity
  have hlength : b - a ≤ 3 / 2 := (sub_le_self b ha).trans hb
  have henergy := outgoing_high_energy_le_of_scaled_source hm hab ha hC hsmall
    hE hw hd hB hlo hf hout
  have hsrc : E a + Q * (2 * U ^ 2 * ε ^ 6) * (b - a) ≤
      (I₀ + Q * (2 * U ^ 2) * (3 / 2)) * ε ^ 6 := by
    calc
      _ ≤ I₀ * ε ^ 6 + Q * (2 * U ^ 2 * ε ^ 6) * (3 / 2) :=
        add_le_add hinit (mul_le_mul_of_nonneg_left hlength (by positivity))
      _ = _ := by ring
  apply (div_le_iff₀ (pow_pos hε 6)).mpr
  refine henergy.trans ?_
  calc
    _ ≤ Real.exp (K * (b - a)) * ((I₀ + Q * (2 * U ^ 2) * (3 / 2)) * ε ^ 6) :=
      mul_le_mul_of_nonneg_left hsrc (Real.exp_nonneg _)
    _ ≤ Real.exp (K * (3 / 2)) * ((I₀ + Q * (2 * U ^ 2) * (3 / 2)) * ε ^ 6) :=
      mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlength hK)) (by positivity)
    _ = _ := (mul_assoc (Real.exp (K * (3 / 2)))
      (I₀ + Q * (2 * U ^ 2) * (3 / 2)) (ε ^ 6)).symm

private theorem outgoingFullSlab_le_pow_of_lower_rank
    {ι : Type*} (rank : ι → ℕ) {Y : ι → ℝ} {A D : ℝ}
    (hA : 1 ≤ A) (hD : 0 ≤ D)
    (hstep : ∀ i M, 0 ≤ M → (∀ k, rank k < rank i → Y k ≤ M) →
      Y i ≤ D * A * (1 + M)) :
    ∀ i, Y i ≤ ((1 + 2 * D) * A) ^ (rank i + 1) := by
  let P := (1 + 2 * D) * A
  have hD' : 1 ≤ 1 + 2 * D := by linarith only [hD]
  have hP : 1 ≤ P := one_le_mul_of_one_le_of_one_le hD' hA
  have hDA : 0 ≤ D * A := mul_nonneg hD (zero_le_one.trans hA)
  have hcoeff : D * A * 2 ≤ P := by
    calc
      _ = (2 * D) * A := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
        (zero_le_one.trans hA)
  have hbound (r : ℕ) : ∀ i, rank i = r → Y i ≤ P ^ (r + 1) := by
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro i hi
      have hpow : 1 ≤ P ^ r := one_le_pow₀ hP
      have hprev (k : ι) (hk : rank k < rank i) : Y k ≤ P ^ r := by
        rw [hi] at hk
        exact (ih (rank k) hk k rfl).trans (pow_le_pow_right₀ hP (by omega))
      calc
        Y i ≤ D * A * (1 + P ^ r) := hstep i (P ^ r) (zero_le_one.trans hpow) hprev
        _ ≤ D * A * (P ^ r + P ^ r) :=
          mul_le_mul_of_nonneg_left (add_le_add hpow le_rfl) hDA
        _ = (D * A * 2) * P ^ r := by ring
        _ ≤ P * P ^ r := mul_le_mul_of_nonneg_right hcoeff (zero_le_one.trans hpow)
        _ = P ^ (r + 1) := by rw [pow_succ, mul_comm]
  exact fun i ↦ hbound (rank i) i rfl

/-- Section 4.4, (4.31) and the induction in spatial degree: the outgoing damped bulk estimate and a
lower-spatial-degree spacetime source bound yield the high prefix budget of the two-level bootstrap.
The constants are uniform in the prefix, the center, and the time-letter count. The index may
include a center as well as a mixed word. -/
theorem outgoing_high_prefix_inequality_of_spacetime_source
    {ι : Type*} (j : ℕ) (rank order : ι → ℕ)
    (hrank : ∀ i, rank i ≤ j) (horder : ∀ i, 1 ≤ order i)
    {C U : ℝ} (hC : 0 ≤ C) (hU : 0 ≤ U) :
    ∃ C' ≥ (0 : ℝ), ∃ εmax > (0 : ℝ),
      ∀ {ε R₀ b : ℝ}, 0 < ε → ε < εmax → 1 ≤ R₀ →
      let a := ε ^ 2 * R₀
      a ≤ b → b ≤ 3 / 2 →
      ∀ (E E' B w v f h : ι → ℝ → ℝ),
      let H := 1 + Real.log R₀
      let L := outgoingBootstrapLog ε R₀ b
      let A := H * L ^ (j + 1)
      let Y (i : ι) := (ε ^ 3)⁻¹ *
        ((⨆ t : Icc a b, Real.sqrt (t.val * w i t ^ 2 + v i t ^ 2)) +
          Real.sqrt (∫ t in a..b, w i t ^ 2))
      (∀ i, ContinuousOn (E i) (Icc a b)) →
      (∀ i, IntervalIntegrable (fun t ↦ w i t ^ 2) volume a b) →
      (∀ i, IntervalIntegrable (fun t ↦ f i t ^ 2 + h i t ^ 2) volume a b) →
      (∀ i t, t ∈ Ioo a b → HasDerivAt (E i) (E' i t) t) →
      (∀ i t, t ∈ Ioo a b → w i t ^ 2 / 4 ≤ B i t) →
      (∀ i t, t ∈ Icc a b → (t * w i t ^ 2 + v i t ^ 2) / 4 ≤ E i t) →
      (∀ i, E i a ≤ 4 * (a * w i a ^ 2 + v i a ^ 2)) →
      (∀ i t, t ∈ Ioo a b → E' i t ≤ (1 - 2 * (order i : ℝ)) * B i t +
        C * (t * w i t ^ 2 + v i t ^ 2 + w i t * v i t + ε * w i t ^ 2 +
          w i t * f i t + v i t * h i t)) →
      (∀ i, (ε ^ 3)⁻¹ * Real.sqrt (a * w i a ^ 2 + v i a ^ 2) ≤ U * H) →
      (∀ i M, 0 ≤ M → (∀ k, rank k < rank i → Y k ≤ M) →
        (ε ^ 3)⁻¹ * Real.sqrt (∫ t in a..b, f i t ^ 2 + h i t ^ 2) ≤ U * A * (1 + M)) →
      ∀ i, Y i ≤ C' * H ^ (j + 2) * L ^ ((j + 1) ^ 2) +
        outgoingBootstrapRemainder j C' ε R₀ b := by
  let K := 6 * C + 16 * C ^ 2
  let Q := 4 * C ^ 2 + C / 2
  let P := 6 * Real.sqrt (Real.exp (K * (3 / 2)))
  let D := P * ((2 + Real.sqrt Q) * U)
  let C' := (1 + 2 * D) ^ (j + 1)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hD : 0 ≤ D := by dsimp only [D, P]; positivity
  have hC' : 0 ≤ C' := by dsimp only [C']; positivity
  have hden : 0 < 16 * (C + 1) := by positivity
  refine ⟨C', hC', 1 / (16 * (C + 1)), div_pos zero_lt_one hden, ?_⟩
  intro ε R₀ b hε hεs hR a hab hb E E' B w v f h H L A Y
    hE hw hforce hd hB hlo hhi hout hinit hsource
  have hRpos := zero_lt_one.trans_le hR
  have ha : 0 < a := mul_pos (sq_pos_of_pos hε) hRpos
  have hH : 1 ≤ H := le_add_of_nonneg_right (Real.log_nonneg hR)
  have hL : 1 ≤ L :=
    le_add_of_nonneg_right (Real.log_nonneg ((one_le_div ha).mpr hab))
  have hA : 1 ≤ A := one_le_mul_of_one_le_of_one_le hH (one_le_pow₀ hL)
  have hsmall : C * ε ≤ 1 / 16 := by
    have he := (lt_div_iff₀ hden).mp hεs
    nlinarith only [he, hε]
  have hlength : b - a ≤ 3 / 2 := (sub_le_self b ha.le).trans hb
  have hP : 6 * Real.sqrt (Real.exp (K * (b - a))) ≤ P :=
    mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlength hK)))
      (by norm_num)
  have hstep (i : ι) (M : ℝ) (hM : 0 ≤ M)
      (hprev : ∀ k, rank k < rank i → Y k ≤ M) : Y i ≤ D * A * (1 + M) := by
    have hG := outgoing_high_energy_estimate (horder i) hε hRpos
      (show a = ε ^ 2 * R₀ from rfl) hab hC hsmall
      (hE i) (hw i) (hforce i) (hd i) (hB i) (hlo i) (hhi i) (hout i)
    have hHA : H ≤ A :=
      le_mul_of_one_le_right (zero_le_one.trans hH) (one_le_pow₀ hL)
    have hAM : A ≤ A * (1 + M) :=
      le_mul_of_one_le_right (zero_le_one.trans hA) (le_add_of_nonneg_right hM)
    have hinit' := (hinit i).trans (mul_le_mul_of_nonneg_left (hHA.trans hAM) hU)
    have hsrc := hsource i M hM hprev
    have hbudget :
        2 * ((ε ^ 3)⁻¹ * Real.sqrt (a * w i a ^ 2 + v i a ^ 2)) +
          Real.sqrt Q * ((ε ^ 3)⁻¹ * Real.sqrt (∫ t in a..b, f i t ^ 2 + h i t ^ 2)) ≤
          ((2 + Real.sqrt Q) * U) * (A * (1 + M)) := by
      calc
        _ ≤ 2 * (U * (A * (1 + M))) + Real.sqrt Q * (U * A * (1 + M)) :=
          add_le_add (mul_le_mul_of_nonneg_left hinit' (by norm_num))
            (mul_le_mul_of_nonneg_left hsrc (Real.sqrt_nonneg _))
        _ = _ := by ring
    calc
      Y i ≤ (6 * Real.sqrt (Real.exp (K * (b - a)))) *
          (2 * ((ε ^ 3)⁻¹ * Real.sqrt (a * w i a ^ 2 + v i a ^ 2)) +
            Real.sqrt Q * ((ε ^ 3)⁻¹ * Real.sqrt (∫ t in a..b, f i t ^ 2 + h i t ^ 2))) := hG
      _ ≤ (6 * Real.sqrt (Real.exp (K * (b - a)))) *
          (((2 + Real.sqrt Q) * U) * (A * (1 + M))) :=
        mul_le_mul_of_nonneg_left hbudget (by positivity)
      _ ≤ P * (((2 + Real.sqrt Q) * U) * (A * (1 + M))) :=
        mul_le_mul_of_nonneg_right hP
          (mul_nonneg (by positivity)
            (mul_nonneg (zero_le_one.trans hA) (zero_le_one.trans (le_add_of_nonneg_right hM))))
      _ = _ := by dsimp only [D]; ring
  have hbase : 1 ≤ (1 + 2 * D) * A :=
    one_le_mul_of_one_le_of_one_le (by linarith only [hD]) hA
  intro i
  calc
    Y i ≤ ((1 + 2 * D) * A) ^ (rank i + 1) :=
      outgoingFullSlab_le_pow_of_lower_rank rank hA hD hstep i
    _ ≤ ((1 + 2 * D) * A) ^ (j + 1) :=
      pow_le_pow_right₀ hbase (Nat.succ_le_succ (hrank i))
    _ = C' * H ^ (j + 1) * L ^ ((j + 1) ^ 2) := by
      change ((1 + 2 * D) * (H * L ^ (j + 1))) ^ (j + 1) =
        (1 + 2 * D) ^ (j + 1) * H ^ (j + 1) * L ^ ((j + 1) ^ 2)
      rw [mul_pow, mul_pow, ← pow_mul, pow_two (j + 1), mul_assoc]
    _ ≤ C' * H ^ (j + 2) * L ^ ((j + 1) ^ 2) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hH (by omega)) hC')
        (pow_nonneg (zero_le_one.trans hL) _)
    _ ≤ _ := le_add_of_nonneg_right (by
      unfold outgoingBootstrapRemainder
      exact mul_nonneg hC' (mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
        (pow_nonneg (zero_le_one.trans hL) _)))

end NLW
