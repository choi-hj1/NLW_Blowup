module

public import NLW.Acoustic.VanishCloseFixedRowsKernel
public import NLW.Scalar.CarrierCutoff
public import NLW.Scalar.AdjointEnergy
public import NLW.Scalar.AdjointCarrierCycles
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import NLW.Scalar.LevelAdjointNormComparison
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Commutators of the drift with frequency multipliers

Lemmas 8.2 and 8.8: on a fixed time slice the drift `B · ∇ + (∇ · B) / 2` has an amplitude of order
one in the frequency. Its commutator with the bracket `Op(λ_b)`, multiplied by the scale `H`, is of
size `H` on `Op(λ_b) w`. Its commutator with the moving cutoff `Π₁`, multiplied by `H`, is of size
`H` on the saturated field `H Λ (1 + (H Λ)²)^(-1/2) D w`; at high frequencies the cutoff is
constant, so no more than this field is needed.

* `FixedRowsDrift`: amplitudes of order one, Lipschitz in the frequency.
* `FixedRowsDrift.commutator_le`: the commutator with a multiplier.
* `FixedRowsDrift.bracket_commutator`, `exists_fixedRows_cutoff_commutator`: the two cases above.
-/

public section

noncomputable section

open Function MeasureTheory

namespace NLW

local notation "J" => japaneseBracket
local notation "Λ" => (scalarBracketFrequency : Space → ℝ)
local notation "σ₁" => (fun t : ℝ ↦ Real.smoothTransition (t - 1))

/-- An amplitude of order one in the frequency with decay `⟨z⟩⁻⁸` in the shift, Lipschitz in the
frequency with the same decay. -/
structure FixedRowsDrift (D : ℝ) (k : Space → Space → ℂ) : Prop where
  measurable : Measurable (uncurry k)
  norm_le : ∀ z ξ, ‖k z ξ‖ ≤ D * J ξ * (J z ^ (8 : ℕ))⁻¹
  lipschitz : ∀ z ξ η, ‖k z ξ - k z η‖ ≤ D * ‖ξ - η‖ * (J z ^ (8 : ℕ))⁻¹

section Bracket

theorem fixedRows_bracket_pos (x : Space) : 0 < Λ x := Real.sqrt_pos.mpr (by positivity)

theorem fixedRows_bracket_eq (x : Space) : Λ x = J (adjointAngularFrequency x) := by
  rw [adjointAngularFrequency_apply, japaneseBracket, norm_smul,
    Real.norm_of_nonneg Real.two_pi_pos.le, mul_pow]
  rfl

theorem fixedRows_two_pi_norm_le (x : Space) : 2 * Real.pi * ‖x‖ ≤ Λ x := by
  rw [← Real.norm_of_nonneg Real.two_pi_pos.le, ← norm_smul, fixedRows_bracket_eq]
  exact norm_le_japaneseBracket _

/-- The bracket is Lipschitz. -/
theorem abs_fixedRows_bracket_sub_le (x y : Space) : |Λ x - Λ y| ≤ 2 * Real.pi * ‖x - y‖ := by
  have h := abs_japaneseBracket_add_sub_le ((2 * Real.pi) • y) ((2 * Real.pi) • (x - y))
  rw [← smul_add, add_sub_cancel, norm_smul, Real.norm_of_nonneg Real.two_pi_pos.le] at h
  simpa only [fixedRows_bracket_eq, adjointAngularFrequency_apply] using h

theorem measurable_fixedRows_bracket : Measurable Λ := by
  unfold scalarBracketFrequency
  fun_prop

/-- The bracket at the middle of a shift. -/
theorem fixedRows_bracket_mid_le (x z : Space) :
    J (x - (1 / 2 : ℝ) • z) ≤ 2 * J z * J (x - z) := by
  have e : x - (1 / 2 : ℝ) • z = (x - z) + (1 / 2 : ℝ) • z := by module
  rw [e]
  refine (japaneseBracket_add_le _ _).trans ?_
  have hz := one_le_japaneseBracket z
  have hx := one_le_japaneseBracket (x - z)
  have hn : ‖(1 / 2 : ℝ) • z‖ ≤ J z := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    linarith [norm_le_japaneseBracket z, norm_nonneg z]
  nlinarith [mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hx)]

end Bracket

namespace FixedRowsDrift

variable {k : Space → Space → ℂ} {D : ℝ}

theorem nonneg (hk : FixedRowsDrift D k) : 0 ≤ D := by
  have h := (norm_nonneg _).trans (hk.norm_le 0 0)
  have h₁ := japaneseBracket_pos (0 : Space)
  exact nonneg_of_mul_nonneg_left (nonneg_of_mul_nonneg_left h (by positivity)) h₁

theorem measurable_kernel (hk : FixedRowsDrift D k) {f : Space → ℂ} (hf : Measurable f) :
    Measurable (uncurry fun x z : Space ↦ k z (x - (1 / 2 : ℝ) • z) * f (x - z)) := by
  have h : Measurable fun p : Space × Space ↦ (p.2, p.1 - (1 / 2 : ℝ) • p.2) := by fun_prop
  exact (hk.measurable.comp h).mul (hf.comp (measurable_fst.sub measurable_snd))

/-- The kernel of the drift on an input with one power of decay. -/
theorem norm_kernel_le (hk : FixedRowsDrift D k) {f : Space → ℂ} (x z : Space) :
    ‖k z (x - (1 / 2 : ℝ) • z) * f (x - z)‖ ≤
      2 * D * (J z * (J z ^ (8 : ℕ))⁻¹) * (J (x - z) * ‖f (x - z)‖) := by
  have hz := japaneseBracket_pos z
  rw [norm_mul]
  calc
    _ ≤ D * (2 * J z * J (x - z)) * (J z ^ (8 : ℕ))⁻¹ * ‖f (x - z)‖ := by
      refine mul_le_mul_of_nonneg_right ((hk.norm_le _ _).trans ?_) (norm_nonneg _)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (fixedRows_bracket_mid_le x z)
        hk.nonneg) (by positivity)
    _ = _ := by ring

theorem integrable_kernel (hk : FixedRowsDrift D k) {f : Space → ℂ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, J x * ‖f x‖ ≤ B) (x : Space) :
    Integrable fun z ↦ k z (x - (1 / 2 : ℝ) • z) * f (x - z) := by
  refine ((integrable_fixedRows_weight.const_mul (2 * D)).mul_const B).mono'
    ((hk.measurable_kernel hf).comp measurable_prodMk_left).aestronglyMeasurable
    (.of_forall fun z ↦ (hk.norm_kernel_le x z).trans ?_)
  have h := fixedRows_weight_le (z := z) (k := 1) (by norm_num)
  rw [pow_one] at h
  have hz := japaneseBracket_pos z
  have hx := japaneseBracket_pos (x - z)
  exact mul_le_mul (mul_le_mul_of_nonneg_left h (mul_nonneg zero_le_two hk.nonneg)) (hB _)
    (by positivity) (mul_nonneg (mul_nonneg zero_le_two hk.nonneg) (by positivity))

/-- The commutator of the drift with a real multiplier, on an input with decay. -/
theorem commutator_le (hk : FixedRowsDrift D k) {m : Space → ℝ} (hm : Measurable m)
    {f F : Space → ℂ} (hf : Measurable f) {B : ℝ} (hB : ∀ x, J x * ‖f x‖ ≤ B)
    (hB' : ∀ x, J x * ‖(m x : ℂ) * f x‖ ≤ B) {a c : ℝ} (hF : FixedRowsLe F a) (hc : 0 ≤ c)
    (h : ∀ x z, ‖k z (x - (1 / 2 : ℝ) • z)‖ * |m x - m (x - z)| * ‖f (x - z)‖ ≤
      c * (J z ^ (4 : ℕ))⁻¹ * ‖F (x - z)‖) :
    FixedRowsLe (fun x ↦ (m x : ℂ) * weylFourierOp volume k f x -
      weylFourierOp volume k (fun y ↦ (m y : ℂ) * f y) x) (fixedRowsMass * c * a) := by
  have hm' : Measurable fun x ↦ (m x : ℂ) := Complex.measurable_ofReal.comp hm
  have hmf : Measurable fun x ↦ (m x : ℂ) * f x := hm'.mul hf
  have hK : Measurable (uncurry fun x z : Space ↦
      (m x : ℂ) * (k z (x - (1 / 2 : ℝ) • z) * f (x - z)) -
        k z (x - (1 / 2 : ℝ) • z) * ((m (x - z) : ℂ) * f (x - z))) :=
    ((hm'.comp measurable_fst).mul (hk.measurable_kernel hf)).sub
      (hk.measurable_kernel hmf)
  refine (fixedRows_kernel hK hF hc fun x z ↦ ?_).2.congr (.of_forall fun x ↦ ?_)
  · refine Eq.trans_le ?_ (h x z)
    rw [show (m x : ℂ) * (k z (x - (1 / 2 : ℝ) • z) * f (x - z)) -
        k z (x - (1 / 2 : ℝ) • z) * ((m (x - z) : ℂ) * f (x - z)) =
      k z (x - (1 / 2 : ℝ) • z) * ((m x - m (x - z) : ℝ) : ℂ) * f (x - z) by push_cast; ring,
      norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  · dsimp only
    rw [integral_sub ((hk.integrable_kernel hf hB x).const_mul _)
      (hk.integrable_kernel hmf hB' x), integral_const_mul]
    rfl

/-- Lemma 8.8: the commutator of the drift with the bracket is bounded by the bracket norm of the
input. -/
theorem bracket_commutator (hk : FixedRowsDrift D k) {f : Space → ℂ} (hf : Measurable f) {B : ℝ}
    (hB : ∀ x, J x * ‖f x‖ ≤ B) (hB' : ∀ x, J x * ‖(Λ x : ℂ) * f x‖ ≤ B) {a : ℝ}
    (hF : FixedRowsLe (fun x ↦ (Λ x : ℂ) * f x) a) :
    FixedRowsLe (fun x ↦ (Λ x : ℂ) * weylFourierOp volume k f x -
      weylFourierOp volume k (fun y ↦ (Λ y : ℂ) * f y) x)
      (fixedRowsMass * (4 * Real.pi * D) * a) := by
  refine hk.commutator_le measurable_fixedRows_bracket hf hB hB' hF
    (mul_nonneg (by positivity) hk.nonneg) fun x z ↦ ?_
  have hz := japaneseBracket_pos z
  have hx := japaneseBracket_pos (x - z)
  have h₁ := abs_fixedRows_bracket_sub_le x (x - z)
  rw [sub_sub_cancel] at h₁
  have h₂ := norm_le_japaneseBracket z
  have h₃ := hk.norm_kernel_le (f := f) x z
  rw [norm_mul] at h₃
  have h₄ := japaneseBracket_le_scalarBracketFrequency (x - z)
  have h₅ := fixedRows_weight_le (z := z) (k := 2) (by norm_num)
  have hw : 0 ≤ (J z ^ (8 : ℕ))⁻¹ := by positivity
  have hD := hk.nonneg
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (fixedRows_bracket_pos _).le]
  calc
    _ = ‖k z (x - (1 / 2 : ℝ) • z)‖ * ‖f (x - z)‖ * |Λ x - Λ (x - z)| := by ring
    _ ≤ 2 * D * (J z * (J z ^ (8 : ℕ))⁻¹) * (Λ (x - z) * ‖f (x - z)‖) * (2 * Real.pi * J z) := by
      refine mul_le_mul (h₃.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₄
        (norm_nonneg _)) (by positivity))) (h₁.trans (mul_le_mul_of_nonneg_left h₂ (by positivity)))
        (abs_nonneg _) (mul_nonneg (by positivity)
          (mul_nonneg (fixedRows_bracket_pos _).le (norm_nonneg _)))
    _ = 4 * Real.pi * D * (J z ^ 2 * (J z ^ (8 : ℕ))⁻¹) * (Λ (x - z) * ‖f (x - z)‖) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₅ (by positivity))
      (mul_nonneg (fixedRows_bracket_pos _).le (norm_nonneg _))

end FixedRowsDrift

section Cutoff

/-- The transition function of the cutoff is Lipschitz. -/
theorem exists_fixedRows_transition_lipschitz :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s t : ℝ, |σ₁ s - σ₁ t| ≤ M * |s - t| := by
  have hc : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hz (s : ℝ) (hs : s ∉ Set.Icc (0 : ℝ) 1) : deriv Real.smoothTransition s = 0 := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hs
    rcases hs with hs | hs
    · have h : Real.smoothTransition =ᶠ[nhds s] fun _ ↦ 0 := by
        filter_upwards [Iio_mem_nhds hs] with t ht
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt ht)
      rw [h.deriv_eq, deriv_const]
    · have h : Real.smoothTransition =ᶠ[nhds s] fun _ ↦ 1 := by
        filter_upwards [Ioi_mem_nhds hs] with t ht
        exact Real.smoothTransition.one_of_one_le (le_of_lt ht)
      rw [h.deriv_eq, deriv_const]
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (hc.continuous_deriv le_rfl).continuousOn
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
  refine ⟨M, hM₀, fun s t ↦ ?_⟩
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (f := Real.smoothTransition) (C := M)
    (s := Set.univ) (x := t - 1) (y := s - 1)
    (fun x _ ↦ (hc.differentiable one_ne_zero).differentiableAt) (fun x _ ↦ ?_) convex_univ
    (Set.mem_univ _) (Set.mem_univ _)
  · simpa only [Real.norm_eq_abs, sub_sub_sub_cancel_right] using h
  · by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · exact hM x hx
    · rw [hz x hx, norm_zero]
      exact hM₀

/-- At bounded values of `H Λ` the saturated weight controls `H Λ`. -/
theorem fixedRows_le_carrierR {H L : ℝ} (hH : 0 ≤ H) (x : Space) (hL : H * Λ x ≤ L) :
    H * Λ x ≤ (1 + L) * carrierR H (adjointAngularFrequency x) := by
  have h₀ : 0 ≤ H * Λ x := mul_nonneg hH (fixedRows_bracket_pos x).le
  have e : carrierR H (adjointAngularFrequency x) = H * Λ x / Real.sqrt (1 + (H * Λ x) ^ 2) := by
    rw [carrierR, carrierQ, ← fixedRows_bracket_eq, mul_div_assoc]
  have hs : 0 < Real.sqrt (1 + (H * Λ x) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hs₁ : Real.sqrt (1 + (H * Λ x) ^ 2) ≤ 1 + L := by
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  rw [e, ← mul_div_assoc, le_div_iff₀ hs, mul_comm (1 + L)]
  exact mul_le_mul_of_nonneg_left hs₁ h₀

theorem fixedRows_carrierR_nonneg {H : ℝ} (hH : 0 ≤ H) (x : Space) :
    0 ≤ carrierR H (adjointAngularFrequency x) :=
  mul_nonneg hH (carrierQ_pos_le_bracket H _).1.le

/-- Lemma 8.8: the commutator of the drift with the moving cutoff `Π₁`, multiplied by the scale, is
of size `H` on the saturated field. The constant depends only on the level `η` of the cutoff. -/
theorem exists_fixedRows_cutoff_commutator {η : ℝ} (hη : 0 < η) (hη₁ : η ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {k : Space → Space → ℂ} {D H : ℝ}, FixedRowsDrift D k → 0 < H → H ≤ 1 →
      ∀ {f : Space → ℂ}, Measurable f → ∀ {B a : ℝ}, (∀ x, J x * ‖f x‖ ≤ B) →
        FixedRowsLe (fun x ↦ (carrierR H (adjointAngularFrequency x) : ℂ) * f x) a →
        FixedRowsLe (fun x ↦ (H : ℂ) * ((carrierP σ₁ (H / η) x : ℂ) * weylFourierOp volume k f x -
          weylFourierOp volume k (fun y ↦ (carrierP σ₁ (H / η) y : ℂ) * f y) x)) (C * D * H * a) := by
  obtain ⟨M, hM, hlip⟩ := exists_fixedRows_transition_lipschitz
  have hπ := Real.two_pi_pos
  let c₀ : ℝ := 2 * (M / η) * (1 + 2 * Real.pi * 3)
  have hc₀ : 0 ≤ c₀ := by positivity
  refine ⟨fixedRowsMass * c₀, mul_nonneg fixedRowsMass_nonneg hc₀, ?_⟩
  intro k D H hk hH hH₁ f hf B a hB hF
  have hD := hk.nonneg
  have hB₀ : 0 ≤ B := (mul_nonneg (japaneseBracket_pos 0).le (norm_nonneg _)).trans (hB 0)
  have hP (x : Space) : |carrierP σ₁ (H / η) x| ≤ 1 := by
    rw [carrierP, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact Real.smoothTransition.le_one _
  have hPm : Measurable (carrierP σ₁ (H / η) : Space → ℝ) := by
    have hJ : Measurable (J : Space → ℝ) := lipschitzWith_japaneseBracket.continuous.measurable
    have hσ : Measurable σ₁ :=
      (Real.smoothTransition.continuous.comp (continuous_id.sub continuous_const)).measurable
    exact hσ.comp (hJ.const_mul _)
  have hB' (x : Space) : J x * ‖(carrierP σ₁ (H / η) x : ℂ) * f x‖ ≤ B := by
    refine (mul_le_mul_of_nonneg_left ?_ (japaneseBracket_pos x).le).trans (hB x)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hP x) (norm_nonneg _) |>.trans_eq (one_mul _)
  have key : ∀ x z : Space, ‖k z (x - (1 / 2 : ℝ) • z)‖ *
      |carrierP σ₁ (H / η) x - carrierP σ₁ (H / η) (x - z)| * ‖f (x - z)‖ ≤
        c₀ * D * (J z ^ (4 : ℕ))⁻¹ * ‖(carrierR H (adjointAngularFrequency (x - z)) : ℂ) * f (x - z)‖ := by
    intro x z
    have hz := japaneseBracket_pos z
    have hz₁ := one_le_japaneseBracket z
    have hy := japaneseBracket_pos (x - z)
    have hR := fixedRows_carrierR_nonneg hH.le (x - z)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR]
    by_cases he : carrierP σ₁ (H / η) x = carrierP σ₁ (H / η) (x - z)
    · rw [he, sub_self, abs_zero, mul_zero, zero_mul]
      positivity
    -- one of the two frequencies is low
    have hlow : H * J (x - z) ≤ 3 * J z := by
      have hdiff : J (x - z) ≤ J x + ‖z‖ := by
        have := japaneseBracket_add_le x (-z)
        rwa [← sub_eq_add_neg, norm_neg] at this
      have hzn := norm_le_japaneseBracket z
      by_contra hcon
      rw [not_le] at hcon
      have h₁ : 2 ≤ H / η * J (x - z) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hη]
        nlinarith
      have h₂ : 2 ≤ H / η * J x := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hη]
        nlinarith [mul_le_mul_of_nonneg_left hdiff hH.le, mul_le_mul hH₁ hzn (norm_nonneg _) zero_le_one]
      refine he ?_
      rw [carrierP, carrierP, Real.smoothTransition.one_of_one_le (by linarith),
        Real.smoothTransition.one_of_one_le (by linarith)]
    have hPd : |carrierP σ₁ (H / η) x - carrierP σ₁ (H / η) (x - z)| ≤ M / η * H * J z := by
      refine (hlip _ _).trans ?_
      have h₁ := abs_japaneseBracket_add_sub_le (x - z) z
      rw [sub_add_cancel] at h₁
      rw [← mul_sub, abs_mul, abs_of_pos (div_pos hH hη)]
      calc
        _ ≤ M * (H / η * J z) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (h₁.trans (norm_le_japaneseBracket z)) (div_pos hH hη).le) hM
        _ = _ := by ring
    have hsat : H * J (x - z) ≤
        (1 + 2 * Real.pi * 3) * J z * carrierR H (adjointAngularFrequency (x - z)) := by
      have hu : Λ (x - z) ≤ 2 * Real.pi * J (x - z) := by
        rw [scalarBracketFrequency, Real.sqrt_le_left (by positivity), mul_pow (2 * Real.pi),
          japaneseBracket, Real.sq_sqrt (by positivity), mul_add, mul_one]
        have : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := one_le_pow₀ (by linarith [Real.two_le_pi])
        linarith
      have h₁ : H * Λ (x - z) ≤ 2 * Real.pi * (3 * J z) := by
        calc
          _ ≤ H * (2 * Real.pi * J (x - z)) := mul_le_mul_of_nonneg_left hu hH.le
          _ = 2 * Real.pi * (H * J (x - z)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hlow hπ.le
      refine (mul_le_mul_of_nonneg_left (japaneseBracket_le_scalarBracketFrequency (x - z))
        hH.le).trans ((fixedRows_le_carrierR hH.le (x - z) h₁).trans ?_)
      refine mul_le_mul_of_nonneg_right ?_ hR
      nlinarith
    have h₃ := hk.norm_kernel_le (f := f) x z
    rw [norm_mul] at h₃
    have h₅ := fixedRows_weight_le (z := z) (k := 3) (by norm_num)
    calc
      _ = ‖k z (x - (1 / 2 : ℝ) • z)‖ * ‖f (x - z)‖ *
          |carrierP σ₁ (H / η) x - carrierP σ₁ (H / η) (x - z)| := by ring
      _ ≤ 2 * D * (J z * (J z ^ (8 : ℕ))⁻¹) * (J (x - z) * ‖f (x - z)‖) * (M / η * H * J z) :=
        mul_le_mul h₃ hPd (abs_nonneg _) (by positivity)
      _ = 2 * D * (M / η) * (J z ^ 2 * (J z ^ (8 : ℕ))⁻¹) * ‖f (x - z)‖ * (H * J (x - z)) := by ring
      _ ≤ 2 * D * (M / η) * (J z ^ 2 * (J z ^ (8 : ℕ))⁻¹) * ‖f (x - z)‖ *
          ((1 + 2 * Real.pi * 3) * J z * carrierR H (adjointAngularFrequency (x - z))) :=
        mul_le_mul_of_nonneg_left hsat (by positivity)
      _ = c₀ * D * (J z ^ 3 * (J z ^ (8 : ℕ))⁻¹) *
          (carrierR H (adjointAngularFrequency (x - z)) * ‖f (x - z)‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₅ (by positivity))
        (by positivity)
  have h := (hk.commutator_le hPm hf hB hB' hF (mul_nonneg hc₀ hD) key).const_mul (H : ℂ)
  refine h.mono (le_of_eq ?_)
  rw [Complex.norm_real, Real.norm_of_nonneg hH.le]
  ring

end Cutoff

end NLW
