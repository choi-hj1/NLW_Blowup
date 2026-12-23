module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Cutoff Riccati inverse and omission symbols (Section 8.8, Lemma 8.12) -/

public section

open Filter Function Set
open scoped Topology ContDiff

namespace NLW

/-- Even smooth cutoff with a plateau extending past one and support inside
the interval of radius `3/2`. -/
@[expose] noncomputable def riccatiCutoff (t : ℝ) : ℝ :=
  Real.smoothTransition ((2 - t ^ 2) * 2)

/-- The cutoff is invariant under reversal of the normalized frequency. -/
theorem riccatiCutoff_even : Function.Even riccatiCutoff := by
  intro t
  simp only [riccatiCutoff, neg_sq]

/-- The Riccati cutoff is smooth. -/
theorem contDiff_riccatiCutoff : ContDiff ℝ ∞ riccatiCutoff :=
  Real.smoothTransition.contDiff.comp (by
    exact (contDiff_const.sub (contDiff_id.pow 2)).mul contDiff_const)

/-- The cutoff is nonnegative. -/
theorem riccatiCutoff_nonneg (t : ℝ) : 0 ≤ riccatiCutoff t :=
  Real.smoothTransition.nonneg _

/-- The cutoff is bounded above by one. -/
theorem riccatiCutoff_le_one (t : ℝ) : riccatiCutoff t ≤ 1 :=
  Real.smoothTransition.le_one _

private theorem cutoff_one {t : ℝ} (ht : |t| ≤ 6 / 5) : riccatiCutoff t = 1 := by
  apply Real.smoothTransition.one_of_one_le
  have h := mul_self_le_mul_self (abs_nonneg t) ht
  rw [← pow_two (|t|), sq_abs] at h
  nlinarith only [h]

private theorem cutoff_zero {t : ℝ} (ht : 10 / 7 ≤ |t|) : riccatiCutoff t = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  have h := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 10 / 7) ht
  rw [← pow_two (|t|), sq_abs] at h
  nlinarith only [h]

/-- The cutoff is one throughout the retained frequency band. -/
theorem riccatiCutoff_eq_one {t : ℝ} (ht : |t| ≤ 1) : riccatiCutoff t = 1 :=
  cutoff_one (ht.trans (by norm_num))

/-- The cutoff vanishes at and beyond the outer edge. -/
theorem riccatiCutoff_eq_zero {t : ℝ} (ht : 3 / 2 ≤ |t|) : riccatiCutoff t = 0 :=
  cutoff_zero ((by norm_num : (10 : ℝ) / 7 ≤ 3 / 2).trans ht)

/-- The complex Fourier symbol of the cutoff inverse of the Riccati operator.
Division is the totalized field operation, and the numerator vanishes near resonance. -/
@[expose] noncomputable def riccatiMultiplier (j k : ℝ) : ℂ :=
  (riccatiCutoff (j / k) : ℂ) / (Complex.I * ((j : ℂ) - 2 * (k : ℂ)))

/-- The real symbol of the forcing omitted by the cutoff inverse. -/
@[expose] noncomputable def riccatiOmission (j k : ℝ) : ℝ :=
  1 - riccatiCutoff (j / k)

/-- The omission symbol is the residual of applying the Riccati operator to
its cutoff inverse, including at resonance. -/
theorem ofReal_riccatiOmission_eq_sub (j : ℝ) {k : ℝ} (hk : 0 < k) :
    (riccatiOmission j k : ℂ) =
      1 - (Complex.I * ((j : ℂ) - 2 * (k : ℂ))) * riccatiMultiplier j k := by
  by_cases hd : Complex.I * ((j : ℂ) - 2 * (k : ℂ)) = 0
  · have hj : j = 2 * k := by
      have h := sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left Complex.I_ne_zero)
      exact_mod_cast h
    have harg : j / k = 2 := by rw [hj, mul_div_cancel_right₀ _ hk.ne']
    rw [riccatiOmission, harg, riccatiCutoff_eq_zero (by norm_num : 3 / 2 ≤ |(2 : ℝ)|),
      sub_zero, Complex.ofReal_one, hd, zero_mul, sub_zero]
  · rw [riccatiOmission, Complex.ofReal_sub, Complex.ofReal_one, riccatiMultiplier,
      mul_div_cancel₀ _ hd]

/-- The logarithmic derivative in a real scale variable. Iteration gives
successive applications of the operator that sends a function to its derivative times the scale. -/
@[expose] noncomputable def scaleDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (k : ℝ) : E :=
  k • deriv f k

/-- Repeated logarithmic differentiation preserves smoothness on open scale domains. -/
theorem contDiffOn_iterate_scaleDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set ℝ} (hs : IsOpen s) {f : ℝ → E} (hf : ContDiffOn ℝ ∞ f s) (m : ℕ) :
    ContDiffOn ℝ ∞ (scaleDeriv^[m] f) s := by
  induction m with
  | zero => exact hf
  | succ m ih =>
    rw [iterate_succ_apply']
    intro k hk
    have hAt := ih.contDiffAt (hs.mem_nhds hk)
    exact (contDiffAt_id.smul (hAt.derivWithin (by simp))).contDiffWithinAt

private theorem eventuallyEq_scaleDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : ℝ → E} {k : ℝ} (h : f =ᶠ[𝓝 k] g) :
    scaleDeriv f =ᶠ[𝓝 k] scaleDeriv g :=
  h.deriv.mono fun x hx => congrArg (fun v => x • v) hx

private theorem eventuallyEq_iterate_scaleDeriv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : ℝ → E} {k : ℝ}
    (m : ℕ) (h : f =ᶠ[𝓝 k] g) : scaleDeriv^[m] f =ᶠ[𝓝 k] scaleDeriv^[m] g := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    exact eventuallyEq_scaleDeriv ih

private noncomputable def profileDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (f : ℝ → E) (t : ℝ) : E :=
  a • f t - t • deriv f t

private theorem contDiff_profileDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (a : ℝ) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (profileDeriv a f) :=
  (contDiff_const.smul hf).sub (contDiff_id.smul (contDiff_infty_iff_deriv.mp hf).2)

private theorem contDiff_iterate_profileDeriv {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    (a : ℝ) (m : ℕ) (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ ((profileDeriv a)^[m] f) := by
  induction m with
  | zero => exact hf
  | succ m ih =>
    rw [iterate_succ_apply']
    exact contDiff_profileDeriv a ih

private theorem eventuallyEq_iterate_profileDeriv_const {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {t : ℝ} {c : E}
    (a : ℝ) (m : ℕ) (h : f =ᶠ[𝓝 t] fun _ => c) :
    (profileDeriv a)^[m] f =ᶠ[𝓝 t] fun _ => a ^ m • c := by
  induction m with
  | zero => simpa only [iterate_zero_apply, pow_zero, one_smul] using h
  | succ m ih =>
    rw [iterate_succ_apply']
    filter_upwards [ih, ih.deriv] with x hx hd
    simp only [profileDeriv, hx, hd, deriv_const, smul_zero, sub_zero, pow_succ', mul_smul]

private theorem scaleDeriv_rescale {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {w : ℝ → ℝ} {a j k : ℝ} (hk : k ≠ 0) (hf : Differentiable ℝ f)
    (hw : HasDerivAt w (a * w k / k) k) :
    scaleDeriv (fun x => w x • f (j / x)) k = w k • profileDeriv a f (j / k) := by
  have harg := (hasDerivAt_const k j).div (hasDerivAt_id k) hk
  have hcomp := (hf (j / k)).hasDerivAt.scomp k harg
  have hprod : HasDerivAt (fun x => w x • f (j / x))
      (w k • (((0 * id k - j * 1) / id k ^ 2) • deriv f (j / k)) +
        (a * w k / k) • f (j / k)) k := hw.smul hcomp
  rw [scaleDeriv, hprod.deriv]
  simp only [id_eq, zero_mul, mul_one, zero_sub, smul_add, smul_sub,
    profileDeriv, smul_smul]
  have h₁ : k * (w k * (-j / k ^ 2)) = -(w k * (j / k)) := by
    field_simp
  have h₂ : k * (a * w k / k) = w k * a := by
    field_simp
  rw [h₁, h₂, neg_smul, add_comm, sub_eq_add_neg]

private theorem iterate_scaleDeriv_rescale {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {w : ℝ → ℝ} {a : ℝ}
    (hf : ContDiff ℝ ∞ f) (hw : ∀ k > 0, HasDerivAt w (a * w k / k) k)
    (m : ℕ) (j : ℝ) {k : ℝ} (hk : 0 < k) :
    (scaleDeriv^[m] (fun x => w x • f (j / x))) k =
      w k • (profileDeriv a)^[m] f (j / k) := by
  induction m generalizing k with
  | zero => rfl
  | succ m ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    have he : scaleDeriv^[m] (fun x => w x • f (j / x)) =ᶠ[𝓝 k]
        fun x => w x • (profileDeriv a)^[m] f (j / x) :=
      (eventually_gt_nhds hk).mono fun _ hx => ih hx
    rw [(eventuallyEq_scaleDeriv he).eq_of_nhds]
    exact scaleDeriv_rescale hk.ne'
      ((contDiff_iterate_profileDeriv a m hf).differentiable (by norm_num)) (hw k hk)

private noncomputable def inverseProfile (t : ℝ) : ℂ :=
  riccatiMultiplier t 1

private theorem inverseProfile_apply (t : ℝ) :
    inverseProfile t = (riccatiCutoff t : ℂ) / (Complex.I * ((t : ℂ) - 2)) := by
  simp [inverseProfile, riccatiMultiplier]

private theorem inverseProfile_zero {t : ℝ} (ht : 10 / 7 ≤ |t|) : inverseProfile t = 0 := by
  rw [inverseProfile_apply, cutoff_zero ht, Complex.ofReal_zero, zero_div]

private theorem contDiff_inverseProfile : ContDiff ℝ ∞ inverseProfile := by
  apply contDiff_iff_contDiffAt.mpr
  intro t
  by_cases ht : t = 2
  · subst t
    have he : inverseProfile =ᶠ[𝓝 (2 : ℝ)] fun _ => (0 : ℂ) := by
      have h : (10 : ℝ) / 7 < |(2 : ℝ)| := by norm_num
      filter_upwards [continuousAt_const.eventually_lt continuous_abs.continuousAt h] with x hx
      exact inverseProfile_zero hx.le
    exact contDiffAt_const.congr_of_eventuallyEq he
  · have hf : ContDiff ℝ ∞ (fun x => (riccatiCutoff x : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_riccatiCutoff
    have hg : ContDiff ℝ ∞ (fun x : ℝ => Complex.I * ((x : ℂ) - 2)) :=
      contDiff_const.mul (Complex.ofRealCLM.contDiff.sub contDiff_const)
    have hne : Complex.I * ((t : ℂ) - 2) ≠ 0 := by
      refine mul_ne_zero Complex.I_ne_zero (sub_ne_zero.mpr fun h => ht ?_)
      exact_mod_cast h
    have hdiv : ContDiffAt ℝ ∞
        (fun x : ℝ => (riccatiCutoff x : ℂ) / (Complex.I * ((x : ℂ) - 2))) t :=
      by simpa only [div_eq_mul_inv] using
        (hf.contDiffAt (x := t)).mul (hg.contDiffAt.fun_inv hne)
    exact hdiv.congr_of_eventuallyEq (Eventually.of_forall inverseProfile_apply)

private theorem riccatiMultiplier_rescale {k : ℝ} (hk : k ≠ 0) (j : ℝ) :
    riccatiMultiplier j k = k⁻¹ • inverseProfile (j / k) := by
  have hd : Complex.I * ((j : ℂ) - 2 * (k : ℂ)) =
      (k : ℂ) * (Complex.I * (((j / k : ℝ) : ℂ) - 2)) := by
    push_cast
    field_simp
  rw [riccatiMultiplier, inverseProfile_apply, hd, div_mul_eq_div_div_swap,
    Complex.real_smul, Complex.ofReal_inv, div_eq_mul_inv, mul_comm]

private theorem hasDerivAt_inv_scale (k : ℝ) (hk : 0 < k) :
    HasDerivAt (fun x : ℝ => x⁻¹) ((-1 : ℝ) * k⁻¹ / k) k := by
  convert hasDerivAt_inv hk.ne' using 1
  field_simp

private theorem iterate_scaleDeriv_riccatiMultiplier_rescale
    (m : ℕ) (j : ℝ) {k : ℝ} (hk : 0 < k) :
    (scaleDeriv^[m] (riccatiMultiplier j)) k =
      k⁻¹ • (profileDeriv (-1))^[m] inverseProfile (j / k) := by
  have he : riccatiMultiplier j =ᶠ[𝓝 k] fun x => x⁻¹ • inverseProfile (j / x) :=
    (eventually_gt_nhds hk).mono fun _ hx => riccatiMultiplier_rescale hx.ne' j
  rw [(eventuallyEq_iterate_scaleDeriv m he).eq_of_nhds]
  exact iterate_scaleDeriv_rescale contDiff_inverseProfile hasDerivAt_inv_scale m j hk

/-- The inverse symbol is smooth in the positive scale, including at resonance. -/
theorem contDiffOn_riccatiMultiplier (j : ℝ) :
    ContDiffOn ℝ ∞ (riccatiMultiplier j) (Ioi 0) := by
  intro k hk
  have hk' : 0 < k := hk
  have harg : ContDiffAt ℝ ∞ (fun x : ℝ => j / x) k :=
    contDiffAt_const.div contDiffAt_id hk'.ne'
  have h : ContDiffAt ℝ ∞ (fun x : ℝ => x⁻¹ • inverseProfile (j / x)) k :=
    (contDiffAt_id.inv hk'.ne').smul (contDiff_inverseProfile.contDiffAt.comp k harg)
  exact (h.congr_of_eventuallyEq ((eventually_gt_nhds hk').mono fun _ hx =>
    riccatiMultiplier_rescale hx.ne' j)).contDiffWithinAt

/-- All logarithmic scale derivatives of the inverse vanish at and beyond the
cutoff radius. In particular they vanish on the resonant line `j = 2 * k`. -/
theorem iterate_scaleDeriv_riccatiMultiplier_eq_zero (m : ℕ) {j k : ℝ}
    (hk : 0 < k) (hj : 3 / 2 * k ≤ |j|) :
    (scaleDeriv^[m] (riccatiMultiplier j)) k = 0 := by
  have ht : (10 : ℝ) / 7 < |j / k| := by
    rw [abs_div, abs_of_pos hk, lt_div_iff₀ hk]
    exact (mul_lt_mul_of_pos_right (by norm_num : (10 : ℝ) / 7 < 3 / 2) hk).trans_le hj
  have he : inverseProfile =ᶠ[𝓝 (j / k)] fun _ => 0 :=
    (continuousAt_const.eventually_lt continuous_abs.continuousAt ht).mono
      fun _ hx => inverseProfile_zero hx.le
  rw [iterate_scaleDeriv_riccatiMultiplier_rescale m j hk,
    (eventuallyEq_iterate_profileDeriv_const (-1) m he).eq_of_nhds, smul_zero, smul_zero]

/-- All logarithmic scale derivatives of the inverse have a bound `C_m / k`
uniform over real frequencies, hence also on the even Fourier harmonics. -/
theorem exists_norm_iterate_scaleDeriv_riccatiMultiplier_le (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j k : ℝ, 0 < k →
      ‖(scaleDeriv^[m] (riccatiMultiplier j)) k‖ ≤ C / k := by
  have hcompact : IsCompact (Icc (-(3 / 2) : ℝ) (3 / 2)) := isCompact_Icc
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn
      (contDiff_iterate_profileDeriv (-1) m contDiff_inverseProfile).continuous.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun j k hk => ?_⟩
  by_cases hj : 3 / 2 * k ≤ |j|
  · rw [iterate_scaleDeriv_riccatiMultiplier_eq_zero m hk hj, norm_zero]
    exact div_nonneg (le_max_right _ _) hk.le
  · have ht : |j / k| ≤ 3 / 2 := by
      rw [abs_div, abs_of_pos hk, div_le_iff₀ hk]
      exact (lt_of_not_ge hj).le
    rw [iterate_scaleDeriv_riccatiMultiplier_rescale m j hk, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hk),
      show max C 0 / k = k⁻¹ * max C 0 by rw [div_eq_mul_inv, mul_comm]]
    exact mul_le_mul_of_nonneg_left
      ((hC _ (abs_le.mp ht)).trans (le_max_left _ _)) (inv_nonneg.mpr hk.le)

private theorem contDiff_omissionProfile :
    ContDiff ℝ ∞ (fun t => 1 - riccatiCutoff t) :=
  contDiff_const.sub contDiff_riccatiCutoff

private theorem iterate_scaleDeriv_riccatiOmission_rescale
    (m : ℕ) (j : ℝ) {k : ℝ} (hk : 0 < k) :
    (scaleDeriv^[m] (riccatiOmission j)) k =
      (profileDeriv 0)^[m] (fun t => 1 - riccatiCutoff t) (j / k) := by
  have hw (x : ℝ) (_ : 0 < x) : HasDerivAt (fun _ : ℝ => (1 : ℝ)) (0 * 1 / x) x := by
    simpa only [zero_mul, zero_div] using hasDerivAt_const x (1 : ℝ)
  change (scaleDeriv^[m] (fun x => 1 - riccatiCutoff (j / x))) k = _
  simpa only [one_smul] using
    iterate_scaleDeriv_rescale contDiff_omissionProfile hw m j hk

/-- The omission symbol is smooth on positive scales. -/
theorem contDiffOn_riccatiOmission (j : ℝ) :
    ContDiffOn ℝ ∞ (riccatiOmission j) (Ioi 0) := by
  intro k hk
  have harg : ContDiffAt ℝ ∞ (fun x : ℝ => j / x) k :=
    contDiffAt_const.div contDiffAt_id (ne_of_gt hk)
  exact (contDiff_omissionProfile.contDiffAt.comp k harg).contDiffWithinAt

/-- The omission symbol and all its logarithmic scale derivatives vanish on
the closed retained band. -/
theorem iterate_scaleDeriv_riccatiOmission_eq_zero (m : ℕ) {j k : ℝ}
    (hk : 0 < k) (hj : |j| ≤ k) :
    (scaleDeriv^[m] (riccatiOmission j)) k = 0 := by
  have ht : |j / k| < 6 / 5 := by
    rw [abs_div, abs_of_pos hk]
    exact ((div_le_one hk).mpr hj).trans_lt (by norm_num)
  have he : (fun t => 1 - riccatiCutoff t) =ᶠ[𝓝 (j / k)] fun _ => 0 :=
    (continuous_abs.continuousAt.eventually_lt continuousAt_const ht).mono fun x hx => by
      change 1 - riccatiCutoff x = 0
      rw [cutoff_one hx.le, sub_self]
  rw [iterate_scaleDeriv_riccatiOmission_rescale m j hk,
    (eventuallyEq_iterate_profileDeriv_const 0 m he).eq_of_nhds, smul_zero]

/-- Each logarithmic scale derivative of the omission symbol is bounded
uniformly in positive scale and real frequency. -/
theorem exists_norm_iterate_scaleDeriv_riccatiOmission_le (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j k : ℝ, 0 < k →
      ‖(scaleDeriv^[m] (riccatiOmission j)) k‖ ≤ C := by
  have hcompact : IsCompact (Icc (-(3 / 2) : ℝ) (3 / 2)) := isCompact_Icc
  obtain ⟨C, hC⟩ := hcompact.exists_bound_of_continuousOn
      (contDiff_iterate_profileDeriv 0 m contDiff_omissionProfile).continuous.continuousOn
  refine ⟨max C 1, zero_le_one.trans (le_max_right _ _), fun j k hk => ?_⟩
  rw [iterate_scaleDeriv_riccatiOmission_rescale m j hk]
  by_cases ht : |j / k| ≤ 3 / 2
  · exact (hC _ (abs_le.mp ht)).trans (le_max_left _ _)
  · have hr : (10 : ℝ) / 7 < |j / k| :=
      (by norm_num : (10 : ℝ) / 7 ≤ 3 / 2).trans_lt (lt_of_not_ge ht)
    have he : (fun t => 1 - riccatiCutoff t) =ᶠ[𝓝 (j / k)] fun _ => 1 :=
      (continuousAt_const.eventually_lt continuous_abs.continuousAt hr).mono fun x hx => by
        change 1 - riccatiCutoff x = 1
        rw [cutoff_zero hx.le, sub_zero]
    rw [(eventuallyEq_iterate_profileDeriv_const 0 m he).eq_of_nhds]
    cases m with
    | zero => simpa only [pow_zero, one_smul, norm_one] using le_max_right C 1
    | succ m =>
      simp only [zero_pow (Nat.succ_ne_zero m), zero_smul, norm_zero]
      exact zero_le_one.trans (le_max_right _ _)

end NLW
