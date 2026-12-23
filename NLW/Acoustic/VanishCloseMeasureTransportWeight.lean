module

public import NLW.Acoustic.VanishCloseAssembleFaceMetricPair

import NLW.Acoustic.VanishCloseFixedRowsAmplitude
import NLW.Scalar.LevelAdjointNormComparison
import NLW.Acoustic.VanishCloseFixedRowsLinear
import NLW.Acoustic.VanishCloseFixedRowsPairing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The displacement and the first field of the extraction

Lemma 8.10. With `Z = H Λ U`, `Λ` the bracket of the frequency, the pairings of `U` with the
operator of a test `F` are those of `Z` with the operator of `F` divided by powers of `(H ^ 2 + 4 π
^ 2 |ζ| ^ 2) ^ (1 / 2)`, up to an error of size `H`. The velocity may be cut off at small `H ⟨ξ⟩`.

* `measureTransportWeighted`: the divided test.
* `exists_measureTransport_position`: the position pairing.
* `exists_measureTransport_current`: the pairing with the velocity.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff InnerProductSpace Topology

namespace NLW

local notation "J" => japaneseBracket
local notation "Λ" => (scalarBracketFrequency : Space → ℝ)
local notation "PS" => ℝ × WeylPhaseAmbient × Space
local notation "σ₁" => (fun t : ℝ ↦ Real.smoothTransition (t - 1))

/-- The length `(H ^ 2 + 4 π ^ 2 |ζ| ^ 2) ^ (1 / 2)`. -/
@[expose] def measureTransportLength (x : PS × Space) : ℝ :=
  √(x.1.1 ^ 2 + (2 * Real.pi) ^ 2 * ‖x.1.2.2‖ ^ 2)

/-- A test divided by a power of the length. -/
@[expose] def measureTransportWeighted (k : ℕ) (F : PS × Space → ℝ) (x : PS × Space) : ℝ :=
  (measureTransportLength x ^ k)⁻¹ * F x

variable {F : PS × Space → ℝ}

theorem measureTransportLength_pos {x : PS × Space} (hx : x.1.2.2 ≠ 0) : 0 < measureTransportLength x := by
  have h : 0 < ‖x.1.2.2‖ := norm_pos_iff.mpr hx
  exact Real.sqrt_pos.mpr (by positivity)

theorem AssembleTest.weighted (hF : AssembleTest F) (k : ℕ) : AssembleTest (measureTransportWeighted k F) := by
  refine hF.mul fun x hx ↦ ?_
  have h := measureTransportLength_pos (hF.away x hx)
  have h₁ : ContDiff ℝ ∞ fun x : PS × Space ↦ x.1.1 ^ 2 + (2 * Real.pi) ^ 2 * ‖x.1.2.2‖ ^ 2 :=
    (contDiff_fst.fst.pow 2).add (contDiff_const.mul (contDiff_fst.snd.snd.norm_sq ℝ))
  exact ((h₁.contDiffAt.sqrt (Real.sqrt_pos.mp h).ne').pow k).inv (pow_ne_zero k h.ne')

/-- The bracket of the frequency in scaled variables. -/
theorem measureTransportLength_eq {H : ℝ} (hH : 0 ≤ H) (θ : WeylPhaseAmbient) (ξ y : Space) :
    measureTransportLength ((H, θ, H • ξ), y) = H * Λ ξ := by
  have h : H ^ 2 + (2 * Real.pi) ^ 2 * ‖H • ξ‖ ^ 2 = (H * Λ ξ) ^ 2 := by
    rw [mul_pow H (Λ ξ), fixedRows_bracket_sq, norm_smul, Real.norm_of_nonneg hH]
    ring
  change √(H ^ 2 + (2 * Real.pi) ^ 2 * ‖H • ξ‖ ^ 2) = _
  rw [h, Real.sqrt_sq (mul_nonneg hH (fixedRows_bracket_pos ξ).le)]

/-- The amplitude of the divided test. -/
theorem assembleAmp_weighted (k : ℕ) (F : PS × Space → ℝ) {H : ℝ} (hH : 0 ≤ H) (θ : WeylPhaseAmbient)
    (z ξ : Space) : assembleAmp (measureTransportWeighted k F) H θ z ξ =
      (((H * Λ ξ) ^ k)⁻¹ : ℝ) * assembleAmp F H θ z ξ := by
  unfold assembleAmp assembleFourier
  rw [Real.fourier_eq, Real.fourier_eq, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [measureTransportWeighted, measureTransportLength_eq hH, Circle.smul_def, smul_eq_mul,
    Complex.ofReal_mul]
  ring

section Kernel

variable {q : Space → Space → ℂ} {C c H : ℝ}

/-- An amplitude at frequencies `H ‖ξ‖ ≥ c`, with a factor of size `H ⟨z⟩ ^ 2` at the shift `z`. -/
theorem measureTransport_kernel (hq : FixedRowsAmp C q) (hc : 0 < c) (hH : 0 < H)
    (hs : ∀ z ξ, q z ξ ≠ 0 → c ≤ H * ‖ξ‖) {e : Space → Space → ℝ} (he : Measurable (uncurry e)) {c₀ : ℝ}
    (hc₀ : 0 ≤ c₀) (heb : ∀ x z, q z (x - (1 / 2 : ℝ) • z) ≠ 0 → |e x z| ≤ c₀ * (H * J z ^ 2))
    {ψ f : Space → ℂ} (hψ : Measurable ψ) (hψf : ∀ x, ‖ψ x‖ ≤ assembleWeight H x * ‖f x‖) {a : ℝ}
    (hfa : FixedRowsLe f a) :
    FixedRowsLe (fun x ↦ (assembleWeight H x : ℂ) *
      ∫ z, (e x z : ℂ) * (q z (x - (1 / 2 : ℝ) • z) * ψ (x - z)))
        (fixedRowsMass * ((1 + 2 / c) ^ 2 * C * c₀ * H) * a) := by
  have hC := hq.nonneg
  let K (x z : Space) : ℂ := (assembleWeight H x : ℂ) * ((e x z : ℂ) *
    (q z (x - (1 / 2 : ℝ) • z) * ψ (x - z)))
  have hK : Measurable (uncurry K) := (Complex.measurable_ofReal.comp
    ((measurable_assembleWeight H).comp measurable_fst)).mul
      ((Complex.measurable_ofReal.comp he).mul (hq.measurable_kernel hψ))
  refine (fixedRows_kernel hK hfa (by positivity) fun x z ↦ ?_).2.congr (.of_forall fun x ↦ ?_)
  · simp only [K]
    have hz := japaneseBracket_pos z
    have hw₁ : 0 ≤ assembleWeight H x := zero_le_one.trans (one_le_assembleWeight hH x)
    have hw₂ : 0 ≤ assembleWeight H (x - z) := zero_le_one.trans (one_le_assembleWeight hH _)
    by_cases h : q z (x - (1 / 2 : ℝ) • z) = 0
    · rw [h, zero_mul, mul_zero, mul_zero, norm_zero]
      positivity
    have hξ := hs _ _ h
    have hJ : J ((1 / 2 : ℝ) • z) ≤ J z := by
      have h : ‖(1 / 2 : ℝ) • z‖ ≤ ‖z‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith only [norm_nonneg z]
      exact Real.sqrt_le_sqrt (add_le_add le_rfl (pow_le_pow_left₀ (norm_nonneg _) h 2))
    have hk : 0 ≤ 1 + 2 / c := by positivity
    have h₁ : assembleWeight H x ≤ (1 + 2 / c) * J z := by
      have h := assembleWeight_le hH hc hξ ((1 / 2 : ℝ) • z)
      rw [sub_add_cancel] at h
      exact h.trans (mul_le_mul_of_nonneg_left hJ hk)
    have h₂ : assembleWeight H (x - z) ≤ (1 + 2 / c) * J z := by
      have h := assembleWeight_le hH hc hξ (-((1 / 2 : ℝ) • z))
      have e : x - (1 / 2 : ℝ) • z + -((1 / 2 : ℝ) • z) = x - z := by module
      rw [e, japaneseBracket_neg] at h
      exact h.trans (mul_le_mul_of_nonneg_left hJ hk)
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hw₁,
      Real.norm_eq_abs]
    calc assembleWeight H x * (|e x z| * (‖q z (x - (1 / 2 : ℝ) • z)‖ * ‖ψ (x - z)‖))
        ≤ (1 + 2 / c) * J z * (c₀ * (H * J z ^ 2) * (C * (J z ^ (8 : ℕ))⁻¹ *
            ((1 + 2 / c) * J z * ‖f (x - z)‖))) := by
          refine mul_le_mul h₁ (mul_le_mul (heb x z h) (mul_le_mul (hq.norm_le _ _) ((hψf _).trans
            (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))) (norm_nonneg _) ?_) ?_ ?_) ?_ ?_ <;> positivity
      _ = (1 + 2 / c) ^ 2 * C * c₀ * H * (J z ^ (4 : ℕ) * (J z ^ (8 : ℕ))⁻¹) * ‖f (x - z)‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (fixedRows_weight_le le_rfl)
          (by positivity)) (norm_nonneg _)
  · simp only [K]
    rw [integral_const_mul]

/-- The pairing of an output with weighted norm at most `c` with a field dominated by the weight times a square
integrable function. -/
theorem measureTransport_pair_le (hH : 0 < H) {E φ f : Space → ℂ} {c b : ℝ}
    (hE : FixedRowsLe (fun x ↦ (assembleWeight H x : ℂ) * E x) c) (hφ : Measurable φ)
    (h : ∀ x, ‖φ x‖ ≤ assembleWeight H x * ‖f x‖) (hf : FixedRowsLe f b) :
    Integrable (fun x ↦ E x * conj (φ x)) ∧ ‖∫ x, E x * conj (φ x)‖ ≤ c * b := by
  have hw (x : Space) : 0 < assembleWeight H x := zero_lt_one.trans_le (one_le_assembleWeight hH x)
  have hm : Measurable fun x : Space ↦ ((assembleWeight H x)⁻¹ : ℂ) * φ x :=
    (Complex.measurable_ofReal.comp (measurable_assembleWeight H)).inv.mul hφ
  have h₁ : FixedRowsLe (fun x ↦ ((assembleWeight H x)⁻¹ : ℂ) * φ x) b := by
    have h₂ := hf.of_norm_le hm.aestronglyMeasurable zero_le_one fun x ↦ by
      rw [one_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hw x).le,
        inv_mul_le_iff₀ (hw x)]
      exact h x
    rwa [one_mul] at h₂
  have e (x : Space) : (assembleWeight H x : ℂ) * E x * conj (((assembleWeight H x)⁻¹ : ℂ) * φ x) =
      E x * conj (φ x) := by
    have hne : (assembleWeight H x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hw x).ne'
    rw [map_mul, map_inv₀, Complex.conj_ofReal]
    field_simp
  have hi := fixedRows_integrable_mul_conj hE h₁
  have hb := fixedRows_norm_integral_mul_conj_le hE h₁
  simp only [e] at hi hb
  exact ⟨hi, hb⟩

end Kernel

/-- The brackets at the two ends of a shift, against the one at the midpoint. -/
private theorem mid_ends {H : ℝ} (hH : 0 ≤ H) (x z : Space) :
    |H * Λ x - H * Λ (x - (1 / 2 : ℝ) • z)| ≤ Real.pi * H * J z ∧
      |H * Λ (x - z) - H * Λ (x - (1 / 2 : ℝ) • z)| ≤ Real.pi * H * J z := by
  constructor
  · have h := fixedRows_mid_bracket hH (x - (1 / 2 : ℝ) • z) (-z)
    have e : x - (1 / 2 : ℝ) • z - (1 / 2 : ℝ) • -z = x := by module
    rwa [e, japaneseBracket_neg] at h
  · have h := fixedRows_mid_bracket hH (x - (1 / 2 : ℝ) • z) z
    have e : x - (1 / 2 : ℝ) • z - (1 / 2 : ℝ) • z = x - z := by module
    rwa [e] at h

private theorem bracket_mid_ge {H c : ℝ} (hH : 0 ≤ H) {ξ : Space} (h : c ≤ H * ‖ξ‖) :
    c ≤ H * J ξ ∧ c ≤ H * Λ ξ := by
  have h₁ : H * ‖ξ‖ ≤ H * J ξ := mul_le_mul_of_nonneg_left (norm_le_japaneseBracket ξ) hH
  exact ⟨h.trans h₁, (h.trans h₁).trans
    (mul_le_mul_of_nonneg_left (japaneseBracket_le_scalarBracketFrequency ξ) hH)⟩

/-- Lemma 8.10: the pairing of the displacement with itself is the pairing of `Z = H Λ U` with
itself for the test divided by the square of the length, up to an error of size `H`. -/
theorem exists_measureTransport_position (hF : AssembleTest F) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {H a : ℝ} {U : Space → ℂ}, AssembleSlice H a U → ∀ θ,
      ‖(∫ x, assembleOp F H θ U x * conj (U x)) -
        ∫ x, assembleOp (measureTransportWeighted 2 F) H θ (fun ξ ↦ ((H * Λ ξ : ℝ) : ℂ) * U ξ) x *
          conj (((H * Λ x : ℝ) : ℂ) * U x)‖ ≤ C * H * a ^ 2 := by
  obtain ⟨C, hC, c, hc, h⟩ := exists_assemble_uniform hF
  obtain ⟨C₁, hC₁, h₁⟩ := exists_assembleOp_le hF
  obtain ⟨C₂, hC₂, h₂⟩ := exists_assembleOp_le (hF.weighted 2)
  obtain ⟨C₃, hC₃, h₃⟩ := exists_assembleAmp_le (hF.weighted 2).toAssembleSmooth
  let c₀ := 2 * Real.pi / c + Real.pi ^ 2 / c ^ 2
  refine ⟨fixedRowsMass * ((1 + 2 / c) ^ 2 * C * c₀), mul_nonneg fixedRowsMass_nonneg (by positivity),
    fun {H a U} hU θ ↦ ?_⟩
  have hH := hU.pos
  have hπ := Real.pi_pos
  obtain ⟨hq, -, hs, -⟩ := h hH.le θ
  obtain ⟨B, hB, hBZ, -⟩ := hU.exists_bound
  let Z : Space → ℂ := fun ξ ↦ ((H * Λ ξ : ℝ) : ℂ) * U ξ
  have hZ : Measurable Z := hU.measurable_gradient
  let e (x z : Space) : ℝ := 1 - H * Λ x * (H * Λ (x - z)) * ((H * Λ (x - (1 / 2 : ℝ) • z)) ^ 2)⁻¹
  have hΛm : Measurable Λ := measurable_fixedRows_bracket
  have he : Measurable (uncurry e) := by
    have m₁ : Measurable fun p : Space × Space ↦ Λ p.1 := hΛm.comp measurable_fst
    have m₂ : Measurable fun p : Space × Space ↦ Λ (p.1 - p.2) :=
      hΛm.comp (measurable_fst.sub measurable_snd)
    have m₃ : Measurable fun p : Space × Space ↦ Λ (p.1 - (1 / 2 : ℝ) • p.2) :=
      hΛm.comp (measurable_fst.sub (measurable_snd.fun_const_smul _))
    exact measurable_const.sub (((m₁.const_mul H).mul (m₂.const_mul H)).mul ((m₃.const_mul H).pow_const 2).inv)
  have heb (x z : Space) (hz : assembleAmp F H θ z (x - (1 / 2 : ℝ) • z) ≠ 0) :
      |e x z| ≤ c₀ * (H * J z ^ 2) := by
    obtain ⟨-, hm⟩ := bracket_mid_ge hH.le (hs _ _ hz)
    obtain ⟨d₁, d₂⟩ := mid_ends hH.le x z
    have hJ := one_le_japaneseBracket z
    let M := H * Λ (x - (1 / 2 : ℝ) • z)
    let t := Real.pi * H * J z
    have ht : 0 ≤ t := by positivity
    have hM : 0 < M := hc.trans_le hm
    have hAM : |H * Λ x| ≤ M + t := by
      have := (abs_add_le (H * Λ x - M) M)
      rw [sub_add_cancel, abs_of_pos hM] at this
      linarith only [this, d₁]
    have hE : e x z = ((M - H * Λ x) * M + H * Λ x * (M - H * Λ (x - z))) / M ^ 2 := by
      change 1 - H * Λ x * (H * Λ (x - z)) * (M ^ 2)⁻¹ = _
      field_simp
      ring
    rw [abs_sub_comm] at d₁ d₂
    have hnum : |(M - H * Λ x) * M + H * Λ x * (M - H * Λ (x - z))| ≤ t * M + (M + t) * t := by
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, abs_of_pos hM]
        exact mul_le_mul_of_nonneg_right d₁ hM.le
      · rw [abs_mul]
        exact mul_le_mul hAM d₂ (abs_nonneg _) (by positivity)
    rw [hE, abs_div, abs_of_pos (pow_pos hM 2)]
    calc _ ≤ (t * M + (M + t) * t) / M ^ 2 := div_le_div_of_nonneg_right hnum (sq_nonneg M)
      _ = 2 * t / M + t ^ 2 / M ^ 2 := by field_simp; ring
      _ ≤ 2 * t / c + t ^ 2 / c ^ 2 := add_le_add (div_le_div_of_nonneg_left (by positivity) hc hm)
          (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ hc.le hm 2))
      _ = 2 * Real.pi / c * (H * J z) + Real.pi ^ 2 / c ^ 2 * (H * (H * J z ^ 2)) := by
          simp only [t]
          ring
      _ ≤ 2 * Real.pi / c * (H * J z ^ 2) + Real.pi ^ 2 / c ^ 2 * (1 * (H * J z ^ 2)) := by
          refine add_le_add (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (le_self_pow₀ hJ two_ne_zero) hH.le) (by positivity)) (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hU.le_one (by positivity)) (by positivity))
      _ = c₀ * (H * J z ^ 2) := by
          simp only [c₀]
          ring
  have key := measureTransport_kernel hq hc hH hs he (by positivity) heb hU.measurable hU.norm_le hU.bound
  -- the difference of the two operators
  have hdiff (x : Space) : assembleOp F H θ U x -
      ((H * Λ x : ℝ) : ℂ) * assembleOp (measureTransportWeighted 2 F) H θ Z x =
        ∫ z, (e x z : ℂ) * (assembleAmp F H θ z (x - (1 / 2 : ℝ) • z) * U (x - z)) := by
    unfold assembleOp weylFourierOp
    rw [← integral_const_mul, ← integral_sub (assemble_op_integrable hq hU.measurable hB x).1
      ((assemble_op_integrable (h₃ H θ) hZ hBZ x).1.const_mul _)]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [assembleAmp_weighted 2 F hH.le, Z, e]
    push_cast
    ring
  have i₁ := hU.pair_le (h₁ hH θ hU.measurable hU.norm_le hU.bound) hU.measurable hU.norm_le
  have hZw (x : Space) : ‖Z x‖ ≤ assembleWeight H x * ‖Z x‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (one_le_assembleWeight hH x)
  have i₂ := hU.pair_le (h₂ hH θ hZ hZw hU.bound) hZ hZw
  rw [← integral_sub i₁.1 i₂.1]
  have hpt (x : Space) : assembleOp F H θ U x * conj (U x) -
      assembleOp (measureTransportWeighted 2 F) H θ Z x * conj (Z x) =
        (∫ z, (e x z : ℂ) * (assembleAmp F H θ z (x - (1 / 2 : ℝ) • z) * U (x - z))) * conj (U x) := by
    rw [← hdiff]
    simp only [Z, map_mul, Complex.conj_ofReal]
    ring
  have i₃ := hU.pair_le key hU.measurable hU.norm_le
  rw [integral_congr_ae (.of_forall hpt)]
  exact i₃.2.trans_eq (by ring)

/-- Lemma 8.10: the pairing of the displacement with the velocity is the pairing of `Z = H Λ U` with
the velocity, cut off at `H ⟨ξ⟩ ≈ η` with `4 η ≤ β`, for the test divided by the length, up to an
error of size `H`. Here `β` is a lower bound of the covectors of the test. The velocity is bounded
in the saturated weight only. -/
theorem exists_measureTransport_current (hF : AssembleTest F) {c : ℝ} (hc : 0 < c)
    (hFc : ∀ x ∈ tsupport F, c < ‖x.1.2.2‖) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ η, 0 < η → 4 * η ≤ c → ∀ {H a b : ℝ} {U φ f : Space → ℂ}, AssembleSlice H a U → Measurable φ →
      (∀ x, ‖φ x‖ ≤ assembleWeight H x * ‖f x‖) → FixedRowsLe f b → ∀ θ,
      Integrable (fun x ↦ assembleOp F H θ U x * conj (φ x)) ∧
      Integrable (fun x ↦ assembleOp (measureTransportWeighted 1 F) H θ
        (fun ξ ↦ ((H * Λ ξ : ℝ) : ℂ) * U ξ) x * conj ((carrierP σ₁ (H / η) x : ℂ) * φ x)) ∧
      ‖(∫ x, assembleOp F H θ U x * conj (φ x)) -
        ∫ x, assembleOp (measureTransportWeighted 1 F) H θ (fun ξ ↦ ((H * Λ ξ : ℝ) : ℂ) * U ξ) x *
          conj ((carrierP σ₁ (H / η) x : ℂ) * φ x)‖ ≤ C * H * a * b := by
  obtain ⟨C, hC, h⟩ := exists_assembleAmp_le hF.toAssembleSmooth
  obtain ⟨C₁, hC₁, h₁⟩ := exists_assembleOp_le hF
  obtain ⟨C₂, hC₂, h₂⟩ := exists_assembleOp_le (hF.weighted 1)
  obtain ⟨C₃, hC₃, h₃⟩ := exists_assembleAmp_le (hF.weighted 1).toAssembleSmooth
  let c₀ := 2 / c + Real.pi / c
  refine ⟨fixedRowsMass * ((1 + 2 / c) ^ 2 * C * c₀), mul_nonneg fixedRowsMass_nonneg (by positivity),
    fun η hη hη₄ {H a b U φ f} hU hφ hφf hf θ ↦ ?_⟩
  have hH := hU.pos
  have hπ := Real.pi_pos
  have hq := h H θ
  have hs (z ξ : Space) (hz : assembleAmp F H θ z ξ ≠ 0) : c ≤ H * ‖ξ‖ := by
    obtain ⟨y, hy⟩ := assembleAmp_ne_zero hz
    have h₀ := hFc _ (subset_tsupport F hy)
    change c < ‖H • ξ‖ at h₀
    rw [norm_smul, Real.norm_of_nonneg hH.le] at h₀
    exact h₀.le
  obtain ⟨B, hB, hBZ, -⟩ := hU.exists_bound
  let Z : Space → ℂ := fun ξ ↦ ((H * Λ ξ : ℝ) : ℂ) * U ξ
  have hZ : Measurable Z := hU.measurable_gradient
  let P (x : Space) : ℝ := carrierP σ₁ (H / η) x
  have hP (x : Space) : 0 ≤ P x ∧ P x ≤ 1 := fixedRows_cutoff_mem H η x
  have hPm : Measurable P := by
    have h₀ : Continuous fun x : Space ↦ Real.smoothTransition (H / η * J x - 1) :=
      Real.smoothTransition.continuous.comp ((continuous_const.mul
        (Real.continuous_sqrt.comp (continuous_const.add (continuous_norm.pow 2)))).sub continuous_const)
    exact h₀.measurable
  let e (x z : Space) : ℝ := 1 - P x * (H * Λ (x - z)) * (H * Λ (x - (1 / 2 : ℝ) • z))⁻¹
  have hΛm : Measurable Λ := measurable_fixedRows_bracket
  have he : Measurable (uncurry e) := by
    have m₂ : Measurable fun p : Space × Space ↦ Λ (p.1 - p.2) :=
      hΛm.comp (measurable_fst.sub measurable_snd)
    have m₃ : Measurable fun p : Space × Space ↦ Λ (p.1 - (1 / 2 : ℝ) • p.2) :=
      hΛm.comp (measurable_fst.sub (measurable_snd.fun_const_smul _))
    exact measurable_const.sub (((hPm.comp measurable_fst).mul (m₂.const_mul H)).mul (m₃.const_mul H).inv)
  have heb (x z : Space) (hz : assembleAmp F H θ z (x - (1 / 2 : ℝ) • z) ≠ 0) :
      |e x z| ≤ c₀ * (H * J z ^ 2) := by
    obtain ⟨hmJ, hm⟩ := bracket_mid_ge hH.le (hs _ _ hz)
    obtain ⟨-, d₂⟩ := mid_ends hH.le x z
    have hJ := one_le_japaneseBracket z
    let M := H * Λ (x - (1 / 2 : ℝ) • z)
    have hM : 0 < M := hc.trans_le hm
    have hcut : |1 - P x| ≤ 2 / c * (H * J z) := by
      by_cases hx : P x = 1
      · rw [hx, sub_self, abs_zero]
        positivity
      · have hxz : x - (1 / 2 : ℝ) • z - (1 / 2 : ℝ) • -z = x := by module
        have h₀ := fixedRows_mid_cutoff (z := -z) hH.le hη hη₄ hmJ (by rw [hxz]; exact hx)
        rw [japaneseBracket_neg] at h₀
        rw [abs_of_nonneg (sub_nonneg.mpr (hP x).2)]
        exact (sub_le_self 1 (hP x).1).trans h₀
    have hE : e x z = (1 - P x) + P x * ((M - H * Λ (x - z)) / M) := by
      change 1 - P x * (H * Λ (x - z)) * M⁻¹ = _
      field_simp
      ring
    rw [abs_sub_comm] at d₂
    have h₅ : |P x * ((M - H * Λ (x - z)) / M)| ≤ Real.pi / c * (H * J z) := by
      rw [abs_mul, abs_of_nonneg (hP x).1, abs_div, abs_of_pos hM]
      calc _ ≤ 1 * (Real.pi * H * J z / c) := mul_le_mul (hP x).2
            (div_le_div₀ (by positivity) d₂ hc hm) (by positivity) zero_le_one
        _ = _ := by ring
    rw [hE]
    calc _ ≤ 2 / c * (H * J z) + Real.pi / c * (H * J z) := (abs_add_le _ _).trans (add_le_add hcut h₅)
      _ = c₀ * (H * J z) := by
          simp only [c₀]
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_self_pow₀ hJ two_ne_zero) hH.le)
          (by positivity)
  have key := measureTransport_kernel hq hc hH hs he (by positivity) heb hU.measurable hU.norm_le hU.bound
  have hdiff (x : Space) : assembleOp F H θ U x -
      ((P x : ℝ) : ℂ) * assembleOp (measureTransportWeighted 1 F) H θ Z x =
        ∫ z, (e x z : ℂ) * (assembleAmp F H θ z (x - (1 / 2 : ℝ) • z) * U (x - z)) := by
    unfold assembleOp weylFourierOp
    rw [← integral_const_mul, ← integral_sub (assemble_op_integrable hq hU.measurable hB x).1
      ((assemble_op_integrable (h₃ H θ) hZ hBZ x).1.const_mul _)]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp only [assembleAmp_weighted 1 F hH.le, Z, e, pow_one]
    push_cast
    ring
  have hZw (x : Space) : ‖Z x‖ ≤ assembleWeight H x * ‖Z x‖ :=
    le_mul_of_one_le_left (norm_nonneg _) (one_le_assembleWeight hH x)
  have hPφ (x : Space) : ‖((P x : ℝ) : ℂ) * φ x‖ ≤ assembleWeight H x * ‖f x‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hP x).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hP x).2).trans (hφf x)
  have i₁ := measureTransport_pair_le hH (h₁ hH θ hU.measurable hU.norm_le hU.bound) hφ hφf hf
  let φ' (x : Space) : ℂ := ((P x : ℝ) : ℂ) * φ x
  have hφ' : Measurable φ' := (Complex.measurable_ofReal.comp hPm).mul hφ
  have i₂ := measureTransport_pair_le hH (h₂ hH θ hZ hZw hU.bound) hφ' hPφ hf
  have i₃ := measureTransport_pair_le hH key hφ hφf hf
  refine ⟨i₁.1, i₂.1, ?_⟩
  change ‖(∫ x, assembleOp F H θ U x * conj (φ x)) -
    ∫ x, assembleOp (measureTransportWeighted 1 F) H θ Z x * conj (φ' x)‖ ≤ _
  rw [← integral_sub i₁.1 i₂.1]
  have hpt (x : Space) : assembleOp F H θ U x * conj (φ x) -
      assembleOp (measureTransportWeighted 1 F) H θ Z x * conj (φ' x) =
        (∫ z, (e x z : ℂ) * (assembleAmp F H θ z (x - (1 / 2 : ℝ) • z) * U (x - z))) * conj (φ x) := by
    rw [← hdiff]
    simp only [φ', map_mul, Complex.conj_ofReal]
    ring
  rw [integral_congr_ae (.of_forall hpt)]
  exact i₃.2.trans_eq (by ring)

end NLW
