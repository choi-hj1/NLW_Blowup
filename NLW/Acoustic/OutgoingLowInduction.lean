module

public import NLW.Acoustic.OutgoingLowPrefix

/-! # Low-order commuted source induction for outgoing continuation

Induction over spatial word length for the outgoing low-order weighted
energies. Combines the tame commuted source estimates from
`FinitePhysicalMixedTame`, the moving-cutoff weighted energy inequality and
Gronwall integration, and the logarithmic forcing budget from
`OutgoingLowPrefix` to produce the uniform low-order prefix bound required by
`exists_finiteAcousticNonlinearEvolution_of_twoLevel_budget`.
-/

public section

namespace NLW

open Filter Function MeasureTheory Set
open scoped BigOperators ContDiff Matrix Topology

local notation "X" => OuterTorus × UnitSphere
local notation "μ" => outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "MixedLetter" => AcousticMixedLetter
local notation "Vec" => Fin 6 → ℝ
local notation "Mat" => Fin 6 → Fin 6 → ℝ
local notation "flow" => finiteAcousticTangentialFlow

private theorem outgoingLowInduction_log_integral_le (r : ℕ) {a t : ℝ}
    (ha : 0 < a) (hat : a ≤ t) :
    (∫ s in a..t, (1 + Real.log (s / a)) ^ r / s) ≤ (1 + Real.log (t / a)) ^ (r + 1) := by
  let L (s : ℝ) := 1 + Real.log (s / a)
  let F (s : ℝ) := L s ^ (r + 1) / ((r + 1 : ℕ) : ℝ)
  have hr : (0 : ℝ) < ((r + 1 : ℕ) : ℝ) := by positivity
  have hLc : ContinuousOn L (Icc a t) :=
    continuousOn_const.add
      ((continuousOn_id.div_const a).log fun s hs ↦ (div_pos (ha.trans_le hs.1) ha).ne')
  have hFc : ContinuousOn F (Icc a t) := (hLc.pow (r + 1)).div_const _
  have hfc : ContinuousOn (fun s : ℝ ↦ L s ^ r / s) (Icc a t) :=
    (hLc.pow r).div continuousOn_id fun s hs ↦ (ha.trans_le hs.1).ne'
  have hderiv (s : ℝ) (hs : s ∈ Ioo a t) : HasDerivAt F (L s ^ r / s) s := by
    have hs0 : 0 < s := ha.trans hs.1
    have hdiv : HasDerivAt (fun q : ℝ ↦ q / a) (1 / a) s :=
      (hasDerivAt_id s).div_const a
    have hlog : HasDerivAt (fun q : ℝ ↦ Real.log (q / a)) ((1 / a) / (s / a)) s :=
      hdiv.log (div_pos hs0 ha).ne'
    have hL : HasDerivAt L s⁻¹ s := by
      have heq : (1 / a) / (s / a) = s⁻¹ := by field_simp [ha.ne', hs0.ne']
      rw [heq] at hlog
      exact hlog.const_add (1 : ℝ)
    have hpow := (hL.pow (r + 1)).div_const ((r + 1 : ℕ) : ℝ)
    apply hpow.congr_deriv
    have hcast : ((r + 1 : ℕ) : ℝ) ≠ 0 := hr.ne'
    simp only [Nat.add_sub_cancel]
    field_simp [hcast, hs0.ne']
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hat hFc hderiv
    (hfc.intervalIntegrable_of_Icc hat)]
  have hFa : 0 ≤ F a := by
    dsimp only [F, L]
    rw [div_self ha.ne', Real.log_one, add_zero, one_pow]
    positivity
  have hLt : 0 ≤ L t :=
    zero_le_one.trans (le_add_of_nonneg_right (Real.log_nonneg ((one_le_div ha).mpr hat)))
  have hFt : F t ≤ L t ^ (r + 1) := by
    dsimp only [F]
    exact div_le_self (pow_nonneg hLt (r + 1)) (by exact_mod_cast Nat.succ_pos r)
  linarith only [hFa, hFt]

private theorem outgoingLowInduction_log_source_integral_le
    (r : ℕ) {ε R₀ a t U M : ℝ} {f : ℝ → ℝ}
    (hε : 0 < ε) (hR : 1 ≤ R₀) (ha : a = ε ^ 2 * R₀) (hat : a ≤ t)
    (hU : 0 ≤ U) (hM : 0 ≤ M)
    (hf : ContinuousOn f (Icc a t))
    (hle : ∀ s ∈ Icc a t, f s ≤ U * ε ^ 2 *
      (1 + M * (1 + Real.log R₀) * outgoingBootstrapLog ε R₀ s ^ r)) :
    (∫ s in a..t, f s / s) / ε ^ 2 ≤
      U * (1 + M) * (1 + Real.log R₀) * outgoingBootstrapLog ε R₀ t ^ (r + 1) := by
  subst ha
  have hRpos := zero_lt_one.trans_le hR
  have ha_pos : 0 < ε ^ 2 * R₀ := mul_pos (sq_pos_of_pos hε) hRpos
  let H := 1 + Real.log R₀
  let L (s : ℝ) := outgoingBootstrapLog ε R₀ s
  have hH : 1 ≤ H := le_add_of_nonneg_right (Real.log_nonneg hR)
  have hLt : 1 ≤ L t :=
    le_add_of_nonneg_right (Real.log_nonneg ((one_le_div ha_pos).mpr hat))
  have hinv_c : ContinuousOn (fun s : ℝ ↦ s⁻¹) (Icc (ε ^ 2 * R₀) t) :=
    continuousOn_id.inv₀ fun s hs ↦ (ha_pos.trans_le hs.1).ne'
  have hLc : ContinuousOn L (Icc (ε ^ 2 * R₀) t) :=
    continuousOn_const.add
      ((continuousOn_id.div_const (ε ^ 2 * R₀)).log fun s hs ↦
        (div_pos (ha_pos.trans_le hs.1) ha_pos).ne')
  have hg₁_c : ContinuousOn (fun s : ℝ ↦ (U * ε ^ 2) * s⁻¹) (Icc (ε ^ 2 * R₀) t) :=
    hinv_c.const_mul _
  have hg₂_c : ContinuousOn (fun s : ℝ ↦ (U * ε ^ 2 * M * H) * (L s ^ r / s))
      (Icc (ε ^ 2 * R₀) t) :=
    ((hLc.pow r).div continuousOn_id fun s hs ↦ (ha_pos.trans_le hs.1).ne').const_mul _
  have hf_int : IntervalIntegrable (fun s : ℝ ↦ f s / s) volume (ε ^ 2 * R₀) t :=
    (hf.div continuousOn_id fun s hs ↦ (ha_pos.trans_le hs.1).ne').intervalIntegrable_of_Icc hat
  have hg₁_int : IntervalIntegrable (fun s : ℝ ↦ (U * ε ^ 2) * s⁻¹) volume (ε ^ 2 * R₀) t :=
    hg₁_c.intervalIntegrable_of_Icc hat
  have hg₂_int : IntervalIntegrable (fun s : ℝ ↦ (U * ε ^ 2 * M * H) * (L s ^ r / s))
      volume (ε ^ 2 * R₀) t :=
    hg₂_c.intervalIntegrable_of_Icc hat
  have hmono : (∫ s in ε ^ 2 * R₀..t, f s / s) ≤
      (∫ s in ε ^ 2 * R₀..t, (U * ε ^ 2) * s⁻¹) +
        ∫ s in ε ^ 2 * R₀..t, (U * ε ^ 2 * M * H) * (L s ^ r / s) := by
    rw [← intervalIntegral.integral_add hg₁_int hg₂_int]
    refine intervalIntegral.integral_mono_on hat hf_int (hg₁_int.add hg₂_int) fun s hs ↦ ?_
    have hs_pos := ha_pos.trans_le hs.1
    have hpt := div_le_div_of_nonneg_right (hle s hs) hs_pos.le
    refine hpt.trans_eq ?_
    dsimp only [H, L]
    ring
  have hI₁ : (∫ s in ε ^ 2 * R₀..t, (U * ε ^ 2) * s⁻¹) ≤
      U * ε ^ 2 * (H * L t ^ (r + 1)) := by
    rw [intervalIntegral.integral_const_mul,
      integral_inv_of_pos ha_pos (ha_pos.trans_le hat)]
    have hlog_le : Real.log (t / (ε ^ 2 * R₀)) ≤ H * L t ^ (r + 1) := by
      have h1 : Real.log (t / (ε ^ 2 * R₀)) ≤ L t := le_add_of_nonneg_left zero_le_one
      have h2 : L t ≤ L t ^ (r + 1) := by
        simpa only [pow_one] using pow_le_pow_right₀ hLt (Nat.succ_pos r)
      have h3 : L t ^ (r + 1) ≤ H * L t ^ (r + 1) :=
        le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans hLt) _) hH
      exact h1.trans (h2.trans h3)
    exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
  have hI₂ : (∫ s in ε ^ 2 * R₀..t, (U * ε ^ 2 * M * H) * (L s ^ r / s)) ≤
      (U * ε ^ 2 * M * H) * L t ^ (r + 1) := by
    rw [intervalIntegral.integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (outgoingLowInduction_log_integral_le r ha_pos hat)
      (by have := zero_le_one.trans hH; positivity)
  apply (div_le_iff₀ (sq_pos_of_pos hε)).mpr
  calc
    (∫ s in ε ^ 2 * R₀..t, f s / s)
        ≤ U * ε ^ 2 * (H * L t ^ (r + 1)) + (U * ε ^ 2 * M * H) * L t ^ (r + 1) :=
          hmono.trans (add_le_add hI₁ hI₂)
    _ = U * (1 + M) * H * L t ^ (r + 1) * ε ^ 2 := by ring

private theorem outgoingLowInduction_remainder_mono_coeff
    {j : ℕ} {C₁ C₂ ε R₀ t : ℝ} (hC : C₁ ≤ C₂) (hε : 0 < ε)
    (hR : 1 ≤ R₀) (ht : ε ^ 2 * R₀ ≤ t) :
    outgoingBootstrapRemainder j C₁ ε R₀ t ≤ outgoingBootstrapRemainder j C₂ ε R₀ t := by
  unfold outgoingBootstrapRemainder
  have ha : 0 < ε ^ 2 * R₀ := mul_pos (sq_pos_of_pos hε) (zero_lt_one.trans_le hR)
  have hL : 0 ≤ outgoingBootstrapLog ε R₀ t :=
    zero_le_one.trans (le_add_of_nonneg_right (Real.log_nonneg ((one_le_div ha).mpr ht)))
  exact mul_le_mul_of_nonneg_right hC (by positivity)

private noncomputable def outgoingLowInductionCoeff (C₀ C₁ U : ℝ) : ℕ → ℝ
  | 0 => max (C₀ + U) C₁
  | r + 1 => max (C₀ + U * (1 + outgoingLowInductionCoeff C₀ C₁ U r)) C₁

private theorem outgoingLowInductionCoeff_nonneg {C₀ C₁ U : ℝ}
    (hC₁ : 0 ≤ C₁) : ∀ r, 0 ≤ outgoingLowInductionCoeff C₀ C₁ U r
  | 0 => hC₁.trans (le_max_right _ _)
  | _ + 1 => hC₁.trans (le_max_right _ _)

private theorem outgoingLowInductionCoeff_mono {C₀ C₁ U : ℝ}
    (hC₁ : 0 ≤ C₁) (hU : 0 ≤ U) : Monotone (outgoingLowInductionCoeff C₀ C₁ U) := by
  apply monotone_nat_of_le_succ
  intro r
  induction r with
  | zero =>
    unfold outgoingLowInductionCoeff
    have h0 := outgoingLowInductionCoeff_nonneg (C₀ := C₀) (U := U) hC₁ 0
    have hle : C₀ + U ≤ C₀ + U * (1 + max (C₀ + U) C₁) := by
      have h1 : U ≤ U * (1 + max (C₀ + U) C₁) :=
        le_mul_of_one_le_right hU (le_add_of_nonneg_right h0)
      linarith only [h1]
    exact max_le_max hle le_rfl
  | succ r ih =>
    change max (C₀ + U * (1 + outgoingLowInductionCoeff C₀ C₁ U r)) C₁ ≤
      max (C₀ + U * (1 + outgoingLowInductionCoeff C₀ C₁ U (r + 1))) C₁
    apply max_le_max _ le_rfl
    have hmul := mul_le_mul_of_nonneg_left (add_le_add_left ih 1) hU
    linarith only [hmul]

/-- Section 4.4, (4.32): the prefix inequality for a single word whose commuted source is controlled
by a uniform lower-word bound `M`. Wraps `outgoing_low_prefix_inequality_of_source_budget`. -/
theorem outgoing_low_prefix_inequality_of_lower_budget
    {j : ℕ} {C₀ C₁ U M R₀ ε a b t : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hU : 0 ≤ U) (hM : 0 ≤ M)
    (hR : 1 ≤ R₀) (hε : 0 < ε) (ha : a = ε ^ 2 * R₀) (ht : t ∈ Ioc a b)
    {Xval rem : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a t))
    (hfle : ∀ s ∈ Icc a t, f s ≤ U * ε ^ 2 * (1 + M))
    (hinit : Xval ≤ C₀ * (1 + Real.log R₀) +
      (∫ s in a..t, f s / s) / ε ^ 2 + rem)
    (hrem : rem ≤ outgoingBootstrapRemainder j C₁ ε R₀ t) :
    let C := max (C₀ + U * (1 + M)) C₁
    Xval ≤ C * (1 + Real.log R₀) * outgoingBootstrapLog ε R₀ t ^ (j + 1) +
      outgoingBootstrapRemainder j C ε R₀ t :=
  outgoing_low_prefix_inequality_of_source_budget hC₀ hC₁
    (mul_nonneg hU (by linarith only [hM])) le_rfl hR hε ha ht hf
    (fun s hs ↦ (hfle s hs).trans_eq (by ring)) hinit hrem

/-- Section 4.4, continuation of the outgoing solution, low-order Gronwall step: integrates the
moving-cutoff weighted energy differential inequality from `outgoing_tame_spatial_word_energy_ineq`
on any subprefix `[a, t] ⊆ [a, b]`. -/
theorem outgoing_low_weighted_energy_gronwall_le
    {a b rate : ℝ} (hrate : 0 ≤ rate) {E S : ℝ → ℝ}
    (hE : ContinuousOn E (Icc a b)) (hS : ContinuousOn S (Icc a b))
    (hSn : ∀ s ∈ Icc a b, 0 ≤ S s)
    (hd : ∀ s ∈ Ioo a b, HasDerivAt E (deriv E s) s ∧ deriv E s ≤ rate * E s + S s) :
    ∀ t ∈ Icc a b, E t ≤ Real.exp (rate * (t - a)) * (E a + ∫ s in a..t, S s) := by
  intro t ht
  have hst : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hg := le_exp_integral_mul_add_integral_of_hasDerivAt_le (k := fun _ ↦ rate)
    ht.1 (hE.mono hst) continuousOn_const (hS.mono hst)
    (fun _ _ ↦ hrate) (fun s hs ↦ hSn s (hst hs))
    (fun s hs ↦ (hd s ⟨hs.1, hs.2.trans_le ht.2⟩).1)
    (fun s hs ↦ (hd s ⟨hs.1, hs.2.trans_le ht.2⟩).2)
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm (t - a)] using hg

/-- Section 4.4, continuation of the outgoing solution, low commuted source induction: given a
family of low-order observables indexed by a rank (such as spatial word length through `j`) whose
forcing at rank `r + 1` is bounded by lower-rank words, strong induction over the rank produces the
uniform weighted low-order prefix bound used by
`exists_finiteAcousticNonlinearEvolution_of_twoLevel_budget`. -/
theorem outgoing_low_word_energy_induction
    {ι : Type*} (j : ℕ) (rank : ι → ℕ) (hrank : ∀ i, rank i ≤ j)
    {C₀ C₁ U : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hU : 0 ≤ U) :
    ∃ C ≥ (0 : ℝ),
      ∀ {ε R₀ a b : ℝ}, 0 < ε → 1 ≤ R₀ → a = ε ^ 2 * R₀ → a ≤ b →
      ∀ (Xobs F rem : ι → ℝ → ℝ),
      let H := 1 + Real.log R₀
      let L (s : ℝ) := outgoingBootstrapLog ε R₀ s
      let R (K s : ℝ) := outgoingBootstrapRemainder j K ε R₀ s
      (∀ i, ContinuousOn (F i) (Icc a b)) →
      (∀ i, Xobs i a ≤ C₀ * H + R C₁ a) →
      (∀ i t, t ∈ Ioc a b → Xobs i t ≤ C₀ * H + (∫ s in a..t, F i s / s) / ε ^ 2 + rem i t) →
      (∀ i t, t ∈ Icc a b → rem i t ≤ R C₁ t) →
      (∀ i t, t ∈ Ioc a b → rank i = 0 → ∀ s ∈ Icc a t, F i s ≤ U * ε ^ 2) →
      (∀ i r, rank i = r + 1 → ∀ M, 0 ≤ M → ∀ t ∈ Ioc a b,
        (∀ k, rank k ≤ r → ∀ s ∈ Icc a t, Xobs k s ≤ M * H * L s ^ (r + 1) + R M s) →
        ∀ s ∈ Icc a t, F i s ≤ U * ε ^ 2 * (1 + M * H * L s ^ (r + 1))) →
      ∀ i t, t ∈ Icc a b →
        Xobs i t ≤ C * H * L t ^ (j + 1) + R C t := by
  let coeff := outgoingLowInductionCoeff C₀ C₁ U
  have hcoeff_nn (r : ℕ) : 0 ≤ coeff r := outgoingLowInductionCoeff_nonneg hC₁ r
  have hcoeff_mono : Monotone coeff := outgoingLowInductionCoeff_mono hC₁ hU
  refine ⟨coeff j, hcoeff_nn j, ?_⟩
  intro ε R₀ a b hε hR ha hab Xobs F rem H L R hFc hinit hpref hrem hbase hstep
  have hRpos := zero_lt_one.trans_le hR
  have ha_pos : 0 < a := ha ▸ mul_pos (sq_pos_of_pos hε) hRpos
  have ha_prod_pos : 0 < ε ^ 2 * R₀ := mul_pos (sq_pos_of_pos hε) hRpos
  have hH : 1 ≤ H := le_add_of_nonneg_right (Real.log_nonneg hR)
  have hL (s : ℝ) (hs : a ≤ s) : 1 ≤ L s :=
    le_add_of_nonneg_right (Real.log_nonneg ((one_le_div ha_prod_pos).mpr (ha ▸ hs)))
  have hstep_r (r : ℕ) : ∀ i, rank i ≤ r → ∀ t ∈ Icc a b,
      Xobs i t ≤ coeff r * H * L t ^ (r + 1) + R (coeff r) t := by
    induction r with
    | zero =>
      intro i hi t ht
      have hrank0 : rank i = 0 := Nat.eq_zero_of_le_zero hi
      have hC0 : C₀ ≤ coeff 0 :=
        (le_add_of_nonneg_right hU).trans (le_max_left _ _)
      have hC1 : C₁ ≤ coeff 0 := le_max_right _ _
      rcases eq_or_lt_of_le ht.1 with rfl | hat
      · have hLa : L a = 1 := by simp [L, outgoingBootstrapLog, ha]
        have h1 : C₀ * H ≤ coeff 0 * H * L a ^ 1 := by
          rw [hLa, one_pow, mul_one]
          exact mul_le_mul_of_nonneg_right hC0 (zero_le_one.trans hH)
        have h2 : R C₁ a ≤ R (coeff 0) a :=
          outgoingLowInduction_remainder_mono_coeff hC1 hε hR (ha.symm.le)
        exact (hinit i).trans (add_le_add h1 h2)
      · have hsrc := outgoingLowInduction_log_source_integral_le 0 hε hR ha hat.le hU le_rfl
          ((hFc i).mono (Icc_subset_Icc_right ht.2))
          (fun s hs ↦ by simpa only [zero_mul, add_zero, mul_one] using hbase i t ⟨hat, ht.2⟩ hrank0 s hs)
        change (∫ s in a..t, F i s / s) / ε ^ 2 ≤ U * (1 + 0) * H * L t ^ 1 at hsrc
        have hlead : C₀ * H + U * (1 + 0) * H * L t ^ 1 ≤ coeff 0 * H * L t ^ 1 := by
          have h1 : C₀ * H ≤ C₀ * H * L t ^ 1 := by
            rw [pow_one]
            exact le_mul_of_one_le_right (mul_nonneg hC₀ (zero_le_one.trans hH)) (hL t hat.le)
          have h2 : (C₀ + U) * H * L t ^ 1 ≤ coeff 0 * H * L t ^ 1 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hH))
              (pow_nonneg (zero_le_one.trans (hL t hat.le)) _)
          linarith only [h1, h2]
        have hr : rem i t ≤ R (coeff 0) t :=
          (hrem i t ht).trans (outgoingLowInduction_remainder_mono_coeff hC1 hε hR (ha ▸ hat.le))
        change Xobs i t ≤ coeff 0 * H * L t ^ 1 + R (coeff 0) t
        linarith only [hpref i t ⟨hat, ht.2⟩, hsrc, hlead, hr]
    | succ r ih =>
      intro i hi t ht
      by_cases hle : rank i ≤ r
      · have hprev := ih i hle t ht
        have hcm : coeff r ≤ coeff (r + 1) := hcoeff_mono (Nat.le_succ r)
        have hpow : L t ^ (r + 1) ≤ L t ^ (r + 2) :=
          pow_le_pow_right₀ (hL t ht.1) (Nat.le_succ (r + 1))
        have h1 : coeff r * H * L t ^ (r + 1) ≤ coeff (r + 1) * H * L t ^ (r + 2) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right hcm (zero_le_one.trans hH))
            hpow (pow_nonneg (zero_le_one.trans (hL t ht.1)) _)
            (mul_nonneg (hcoeff_nn (r + 1)) (zero_le_one.trans hH))
        have h2 : R (coeff r) t ≤ R (coeff (r + 1)) t :=
          outgoingLowInduction_remainder_mono_coeff hcm hε hR (ha ▸ ht.1)
        exact hprev.trans (add_le_add h1 h2)
      · have heq : rank i = r + 1 := by omega
        have hC1 : C₁ ≤ coeff (r + 1) := le_max_right _ _
        have hC0 : C₀ ≤ coeff (r + 1) := by
          have : 0 ≤ U * (1 + coeff r) := mul_nonneg hU (by linarith only [hcoeff_nn r])
          exact (le_add_of_nonneg_right this).trans (le_max_left _ _)
        rcases eq_or_lt_of_le ht.1 with rfl | hat
        · have hLa : L a = 1 := by simp [L, outgoingBootstrapLog, ha]
          have h1 : C₀ * H ≤ coeff (r + 1) * H * L a ^ (r + 2) := by
            rw [hLa, one_pow, mul_one]
            exact mul_le_mul_of_nonneg_right hC0 (zero_le_one.trans hH)
          have h2 : R C₁ a ≤ R (coeff (r + 1)) a :=
            outgoingLowInduction_remainder_mono_coeff hC1 hε hR (ha.symm.le)
          exact (hinit i).trans (add_le_add h1 h2)
        · have hfle := hstep i r heq (coeff r) (hcoeff_nn r) t ⟨hat, ht.2⟩
            (fun k hk s hs ↦ ih k hk s ⟨hs.1, hs.2.trans ht.2⟩)
          have hsrc := outgoingLowInduction_log_source_integral_le (r + 1) hε hR ha hat.le
            hU (hcoeff_nn r) ((hFc i).mono (Icc_subset_Icc_right ht.2)) hfle
          have hlead : C₀ * H + U * (1 + coeff r) * H * L t ^ (r + 2) ≤
              coeff (r + 1) * H * L t ^ (r + 2) := by
            have h1 : C₀ * H ≤ C₀ * H * L t ^ (r + 2) :=
              le_mul_of_one_le_right (mul_nonneg hC₀ (zero_le_one.trans hH))
                (one_le_pow₀ (hL t hat.le))
            have h2 : (C₀ + U * (1 + coeff r)) * H * L t ^ (r + 2) ≤
                coeff (r + 1) * H * L t ^ (r + 2) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hH))
                (pow_nonneg (zero_le_one.trans (hL t hat.le)) _)
            linarith only [h1, h2]
          have hr : rem i t ≤ R (coeff (r + 1)) t :=
            (hrem i t ht).trans (outgoingLowInduction_remainder_mono_coeff hC1 hε hR (ha ▸ hat.le))
          linarith only [hpref i t ⟨hat, ht.2⟩, hsrc, hlead, hr]
  exact fun i t ht ↦ hstep_r j i (hrank i) t ht

/-- Proposition 4.6, Step 4 of the proof: on a finite outgoing evolution, a single point-jet `P`
controls the commuted source of every spatial word `w` of length at most `Lmax` simultaneously, with
a single uniform tame constant `Dmax`. -/
theorem outgoing_low_spatial_words_tame_source_family
    {ε : ℝ} {hε : ε ≠ 0} {α ℓ δ γ J : ℝ} {Ω : ℝ × ℝ}
    {B : ℝ → C(X, FiniteAcousticBackground)} {a b c : ℝ} {k : ℕ}
    {g : C(X, Vec)} {G : List Letter → ℝ → C(X, Vec)} {Vvel : ℝ → C(X, Vec)}
    (hL : FiniteAcousticLocalEvolution .outgoing hε α ℓ δ γ J Ω B a b c k g G Vvel)
    (hc : 0 < c)
    (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (y : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = F (t, (θ, y)))
    {Lmax low : ℕ} (hLmax : Lmax + 1 ≤ k) (hcount : Lmax + 1 < 2 * (low + 1)) :
    let C (t : ℝ) := finiteAcousticSectionCoefficientsOfPoint .outgoing hε α ℓ δ γ
      ((B t).prodMk (G [] t))
    let S (j : Letter) (t : ℝ) := finiteAcousticGeneratorFlux Ω (C t).2.1 j
    ∃ (P : AcousticJet FiniteAcousticPoint) (K : Set FiniteAcousticPoint),
      IsCompact K ∧ K ⊆ finiteAcousticPointDomain .outgoing ε α ℓ γ ∧
      HasMixedJets 1 J a b k P ∧
      (∀ t ∈ Ioo a b, ∀ x, P [] t x = (B t x, G [] t x) ∧ P [] t x ∈ K) ∧
      ∀ B₀ : ℝ, 1 ≤ B₀ → ∃ Dmax ≥ (0 : ℝ),
        ∀ w ∈ graphWordsThrough Letter Lmax,
          ∃ f : ℝ → C(X, Vec), ∀ t ∈ Ioo a b, ∀ x,
            (Matrix.of ((C t).1 x) *ᵥ (deriv (G w) t x) +
              (∑ j, Matrix.of (S j t x) *ᵥ G (j :: w) t x) =
              Matrix.of ((C t).2.2.1 x) *ᵥ G w t x + f t x) ∧
            ((∀ p, p.length ≤ low → ‖P p t x‖ ≤ B₀) →
              ‖f t x‖ ≤ Dmax * (1 + ∑ p ∈ graphWordsThrough MixedLetter w.length, ‖P p t x‖)) := by
  classical
  intro C S
  obtain ⟨P, K, hK, hKO, hP, hp⟩ := hL.exists_mixed_point_jets hc F hF hB
  refine ⟨P, K, hK, hKO, hP, hp, fun B₀ hB₀ ↦ ?_⟩
  have hex (w : {w : List Letter // w ∈ graphWordsThrough Letter Lmax}) :
      ∃ D ≥ (0 : ℝ), ∃ f : ℝ → C(X, Vec), ∀ t ∈ Ioo a b, ∀ x,
        (Matrix.of ((C t).1 x) *ᵥ (deriv (G w.val) t x) +
          (∑ j, Matrix.of (S j t x) *ᵥ G (j :: w.val) t x) =
          Matrix.of ((C t).2.2.1 x) *ᵥ G w.val t x + f t x) ∧
        ((∀ p, p.length ≤ low → ‖P p t x‖ ≤ B₀) →
          ‖f t x‖ ≤ D * (1 + ∑ p ∈ graphWordsThrough MixedLetter w.val.length, ‖P p t x‖)) := by
    have hwlen : w.val.length ≤ Lmax := mem_graphWordsThrough.mp w.property
    let low_w := min low w.val.length
    have hlow_w : low_w ≤ w.val.length + 0 := by dsimp only [low_w]; omega
    have hcount_w : w.val.length + 0 + 1 < 2 * (low_w + 1) := by
      dsimp only [low_w]
      by_cases h : low ≤ w.val.length
      · rw [min_eq_left h]; omega
      · rw [min_eq_right (Nat.le_of_not_ge h)]; omega
    obtain ⟨D, hD, f, hf⟩ := hL.exists_tame_mixed_commuted_source hc F hF hB 0 w.val
      (by omega) hlow_w hcount_w hK hKO hB₀ P hP
      (fun t ht x ↦ (hp t ht x).1) (fun t ht x ↦ (hp t ht x).2)
    refine ⟨D, hD, f, fun t ht x ↦ ?_⟩
    obtain ⟨heq, hbd⟩ := hf t ht x
    refine ⟨?_, fun hlo ↦ ?_⟩
    · simpa only [mul_zero, pow_zero, one_smul, zero_add, iteratedDeriv_one,
        iteratedDeriv_zero] using heq
    · let M := 1 + ∑ p ∈ graphWordsThrough MixedLetter w.val.length, ‖P p t x‖
      have hM : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      have hlo_w : ∀ p, p.length ≤ low_w → ‖P p t x‖ ≤ B₀ :=
        fun p hp' ↦ hlo p (hp'.trans (Nat.min_le_left low w.val.length))
      have hhi : ∀ p, p.length ≤ w.val.length + 0 → ‖P p t x‖ ≤ M := fun p hp' ↦
        (Finset.single_le_sum (f := fun q ↦ ‖P q t x‖) (fun _ _ ↦ norm_nonneg _)
          (mem_graphWordsThrough.mpr (by simpa only [Nat.add_zero] using hp'))).trans
          (le_add_of_nonneg_left zero_le_one)
      exact hbd M hM hlo_w hhi
  choose D hD f hf using hex
  let Dmax := ∑ w : {w : List Letter // w ∈ graphWordsThrough Letter Lmax}, D w
  refine ⟨Dmax, Finset.sum_nonneg fun w _ ↦ hD w, fun w hw ↦ ?_⟩
  let ws : {w : List Letter // w ∈ graphWordsThrough Letter Lmax} := ⟨w, hw⟩
  refine ⟨f ws, fun t ht x ↦ ⟨(hf ws t ht x).1, fun hlo ↦ ?_⟩⟩
  have hle : D ws ≤ Dmax :=
    Finset.single_le_sum (fun u _ ↦ hD u) (Finset.mem_univ ws)
  exact ((hf ws t ht x).2 hlo).trans
    (mul_le_mul_of_nonneg_right hle
      (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)))

/-- Section 4.4, continuation of the outgoing solution, spatial-word low-order induction:
specializes `outgoing_low_word_energy_induction` to all spatial words of length at most `j`. -/
theorem outgoing_low_spatial_words_prefix_of_source_induction
    (j : ℕ) {C₀ C₁ U : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hU : 0 ≤ U) :
    ∃ C ≥ (0 : ℝ),
      ∀ {ε R₀ a b : ℝ}, 0 < ε → 1 ≤ R₀ → a = ε ^ 2 * R₀ → a ≤ b →
      ∀ (Xobs F rem : List Letter → ℝ → ℝ),
      let H := 1 + Real.log R₀
      let L (s : ℝ) := outgoingBootstrapLog ε R₀ s
      let R (K s : ℝ) := outgoingBootstrapRemainder j K ε R₀ s
      (∀ w ∈ graphWordsThrough Letter j, ContinuousOn (F w) (Icc a b)) →
      (∀ w ∈ graphWordsThrough Letter j, Xobs w a ≤ C₀ * H + R C₁ a) →
      (∀ w ∈ graphWordsThrough Letter j, ∀ t ∈ Ioc a b,
        Xobs w t ≤ C₀ * H + (∫ s in a..t, F w s / s) / ε ^ 2 + rem w t) →
      (∀ w ∈ graphWordsThrough Letter j, ∀ t ∈ Icc a b, rem w t ≤ R C₁ t) →
      (∀ t ∈ Ioc a b, ∀ s ∈ Icc a t, F [] s ≤ U * ε ^ 2) →
      (∀ w ∈ graphWordsThrough Letter j, ∀ r, w.length = r + 1 →
        ∀ M, 0 ≤ M → ∀ t ∈ Ioc a b,
        (∀ u ∈ graphWordsThrough Letter r, ∀ s ∈ Icc a t,
          Xobs u s ≤ M * H * L s ^ (r + 1) + R M s) →
        ∀ s ∈ Icc a t, F w s ≤ U * ε ^ 2 * (1 + M * H * L s ^ (r + 1))) →
      ∀ w ∈ graphWordsThrough Letter j, ∀ t ∈ Icc a b,
        Xobs w t ≤ C * H * L t ^ (j + 1) + R C t := by
  let ι := {w : List Letter // w ∈ graphWordsThrough Letter j}
  obtain ⟨C, hC, hInd⟩ := outgoing_low_word_energy_induction (ι := ι) j
    (fun w ↦ w.val.length) (fun w ↦ mem_graphWordsThrough.mp w.property) hC₀ hC₁ hU
  refine ⟨C, hC, ?_⟩
  intro ε R₀ a b hε hR ha hab Xobs F rem H L R hFc hinit hpref hrem hbase hstep w hw t ht
  exact hInd hε hR ha hab
    (fun u ↦ Xobs u.val) (fun u ↦ F u.val) (fun u ↦ rem u.val)
    (fun u ↦ hFc u.val u.property)
    (fun u ↦ hinit u.val u.property)
    (fun u s hs ↦ hpref u.val u.property s hs)
    (fun u s hs ↦ hrem u.val u.property s hs)
    (fun u s hs hlen ↦ by
      have hu : u.val = [] := List.eq_nil_of_length_eq_zero hlen
      simpa only [hu] using hbase s hs)
    (fun u r hlen M hM s hs hprev ↦
      hstep u.val u.property r hlen M hM s hs
        (fun v hv q hq ↦ hprev
          ⟨v, mem_graphWordsThrough.mpr ((mem_graphWordsThrough.mp hv).trans
            (by have := mem_graphWordsThrough.mp u.property; omega))⟩
          (mem_graphWordsThrough.mp hv) q hq))
    ⟨w, hw⟩ t ht

end NLW
