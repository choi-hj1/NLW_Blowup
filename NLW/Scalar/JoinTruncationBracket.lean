module

public import NLW.Scalar.JoinErrorDelay
public import NLW.Scalar.JoinedError
public import NLW.Scalar.AbsoluteConvolution

import NLW.Scalar.JoinFar
import NLW.Scalar.JoinOrderGain
import NLW.Scalar.JoinedErrorWeights
import NLW.Scalar.SliceMeasurable
import NLW.Scalar.TerminalPotential
import NLW.Scalar.WeylBound
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Spatial coefficient brackets with the localized join error -/

public section

open Filter MeasureTheory
open scoped SchwartzMap Topology BigOperators

namespace NLW

local notation "ST" => ℝ × Space
local notation "lam" => japaneseBracket

/-- The Fourier bracket of a spatial coefficient times a differential symbol
with the truncation multiplier. The coefficient is given in Fourier variables. -/
@[expose] noncomputable def joinTruncationBracket (e c r u : ST → ℂ) (x : ST) : ℂ :=
  complexConvolution (fun z ↦ c (x.1, z))
    (fun η ↦ e (x.1, η) * (r (x.1, η) * u (x.1, η))) x.2 -
  e x * complexConvolution (fun z ↦ c (x.1, z))
    (fun η ↦ r (x.1, η) * u (x.1, η)) x.2

private theorem measurable_bracket {e c r u : ST → ℂ}
    (he : Measurable e) (hc : Measurable c) (hr : Measurable r) (hu : Measurable u) :
    Measurable (joinTruncationBracket e c r u) :=
  (measurable_complexConvolution (f := fun a z ↦ c (a, z))
    (g := fun a z ↦ e (a, z) * (r (a, z) * u (a, z))) hc (he.mul (hr.mul hu))).sub
    (he.mul (measurable_complexConvolution (f := fun a z ↦ c (a, z))
      (g := fun a z ↦ r (a, z) * u (a, z)) hc (hr.mul hu)))

private theorem fourth_profile_le_cubic {H : ℝ} (hH : 0 ≤ H) (h₁ : H ≤ 1) (ξ : Space) :
    0 ≤ (lam ξ)⁻¹ * d4 H (lam ξ) ∧
    (lam ξ)⁻¹ * d4 H (lam ξ) ≤ 2 * lam ξ ^ (3 : ℕ) := by
  have hx := japaneseBracket_pos ξ
  have hi := (inv_le_one₀ hx).2 (one_le_japaneseBracket ξ)
  rw [inv_mul_d4_eq hx.ne', zpow_neg_one, show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast]
  refine ⟨add_nonneg (inv_nonneg.mpr hx.le) (by positivity), ?_⟩
  rw [two_mul]
  exact add_le_add (hi.trans (one_le_pow₀ (one_le_japaneseBracket ξ)))
    (mul_le_of_le_one_left (pow_nonneg hx.le _) (pow_le_one₀ hH h₁))

private theorem truncation_transfer (ξ z : Space) (d s : ℕ) (hout : Bool) :
    lam ξ ^ (3 : ℕ) * lam (ξ - z) ^ (d + s) ≤
      (2 * lam z) ^ (3 + d + s) * lam (if hout then ξ else ξ - z) ^ (3 + d + s) := by
  have h₁ : lam ξ ≤ (2 * lam z) * lam (ξ - z) := by
    simpa only [sub_add_cancel] using japaneseBracket_add_le_mul (ξ - z) z
  have h₂ : lam (ξ - z) ≤ (2 * lam z) * lam ξ := by
    simpa only [sub_eq_add_neg, japaneseBracket_neg] using japaneseBracket_add_le_mul ξ (-z)
  have hz : 1 ≤ 2 * lam z :=
    (one_le_japaneseBracket z).trans (le_mul_of_one_le_left (japaneseBracket_pos z).le (by norm_num))
  have hpow (n : ℕ) (η : Space) :
      lam η ^ n ≤ ((2 * lam z) * lam η) ^ n :=
    pow_le_pow_left₀ (japaneseBracket_pos η).le
      (le_mul_of_one_le_left (japaneseBracket_pos η).le hz) _
  have hz₀ := (japaneseBracket_pos z).le
  have hξ₀ := (japaneseBracket_pos ξ).le
  have hη₀ := (japaneseBracket_pos (ξ - z)).le
  cases hout
  · simp only [Bool.false_eq_true, ↓reduceIte]
    calc
      _ ≤ ((2 * lam z) * lam (ξ - z)) ^ (3 : ℕ) *
          ((2 * lam z) * lam (ξ - z)) ^ (d + s) :=
        mul_le_mul (pow_le_pow_left₀ (japaneseBracket_pos ξ).le h₁ _) (hpow _ _)
          (pow_nonneg (japaneseBracket_pos _).le _) (by positivity)
      _ = _ := by rw [← pow_add, mul_pow, Nat.add_assoc]
  · simp only [↓reduceIte]
    calc
      _ ≤ ((2 * lam z) * lam ξ) ^ (3 : ℕ) * ((2 * lam z) * lam ξ) ^ (d + s) :=
        mul_le_mul (hpow _ _) (pow_le_pow_left₀ (japaneseBracket_pos (ξ - z)).le h₂ _)
          (pow_nonneg (japaneseBracket_pos _).le _) (by positivity)
      _ = _ := by rw [← pow_add, mul_pow, Nat.add_assoc]

private theorem truncation_piece_slice {a H D E : ℝ} (hH : 0 ≤ H) (h₁ : H ≤ 1)
    {e c r u : ST → ℂ} (he : Measurable e) (hc : Measurable c)
    (hr : Measurable r) (hu : Measurable u) (d s : ℕ) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (horder : ∀ η, ‖r (a, η)‖ ≤ D * lam η ^ d)
    (hdec : ∀ η, ‖e (a, η)‖ ≤ E * (lam η ^ (3 + d + s))⁻¹)
    (hm : Integrable (fun z ↦ lam z ^ (3 + d + s) * ‖c (a, z)‖))
    (hin : MemLp (fun η ↦ lam η ^ (-(s : ℤ)) • u (a, η)) 2 volume)
    (hout : Bool) :
    let K := fun ξ z ↦ e (a, if hout then ξ else ξ - z) *
      (c (a, z) * (r (a, ξ - z) * u (a, ξ - z)))
    let v := fun ξ ↦ ((lam ξ)⁻¹ * d4 H (lam ξ)) • ∫ z, K ξ z
    (∀ᵐ ξ ∂(volume : Measure Space), Integrable (K ξ)) ∧
    MemLp v 2 volume ∧ lpNorm v 2 volume ≤
      (2 * D * E * 2 ^ (3 + d + s) * ∫ z, lam z ^ (3 + d + s) * ‖c (a, z)‖) *
        lpNorm (fun η ↦ lam η ^ (-(s : ℤ)) • u (a, η)) 2 volume := by
  intro K v
  let k := 3 + d + s
  let Q (ξ : Space) := (lam ξ)⁻¹ * d4 H (lam ξ)
  let B (z : Space) := (2 * D * E * 2 ^ k) * (lam z ^ k * ‖c (a, z)‖)
  have hl : Measurable (lam : Space → ℝ) := lipschitzWith_japaneseBracket.continuous.measurable
  have hQ : Measurable Q :=
    hl.inv.mul (measurable_const.add ((hl.const_mul (H ^ 5)).pow_const (4 : ℕ)))
  have hsub : Measurable (fun y : Space × Space ↦ y.1 - y.2) := measurable_fst.sub measurable_snd
  have hsite : Measurable (fun y : Space × Space ↦ if hout then y.1 else y.1 - y.2) := by
    cases hout
    · exact hsub
    · exact measurable_fst
  have hK : Measurable (Function.uncurry fun ξ z ↦ Q ξ • K ξ z) :=
    (hQ.comp measurable_fst).smul
      ((he.comp (measurable_const.prodMk hsite)).mul
        ((hc.comp (measurable_const.prodMk measurable_snd)).mul
          ((hr.comp (measurable_const.prodMk hsub)).mul (hu.comp (measurable_const.prodMk hsub)))))
  have hdom (ξ z : Space) : ‖Q ξ • K ξ z‖ ≤
      B z * ‖lam (ξ - z) ^ (-(s : ℤ)) • u (a, ξ - z)‖ := by
    let η := ξ - z
    let τ := if hout then ξ else η
    have hη := japaneseBracket_pos η
    have hτ := japaneseBracket_pos τ
    have hQξ := fourth_profile_le_cubic hH h₁ ξ
    have ht : lam ξ ^ (3 : ℕ) * lam η ^ (d + s) * (lam τ ^ k)⁻¹ ≤
        (2 * lam z) ^ k := by
      apply (mul_inv_le_iff₀ (pow_pos hτ _)).2
      exact truncation_transfer ξ z d s hout
    have hcancel : lam η ^ s * lam η ^ (-(s : ℤ)) = 1 := by
      rw [zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero _ hη.ne')]
    simp only [K, norm_smul, norm_mul]
    rw [Real.norm_of_nonneg (show 0 ≤ Q ξ from hQξ.1),
      Real.norm_of_nonneg (show 0 ≤ lam (ξ - z) ^ (-(s : ℤ)) from zpow_nonneg hη.le _)]
    change Q ξ * (‖e (a, τ)‖ * (‖c (a, z)‖ * (‖r (a, η)‖ * ‖u (a, η)‖))) ≤ _
    calc
      _ ≤ (2 * lam ξ ^ (3 : ℕ)) *
          ((E * (lam τ ^ k)⁻¹) * (‖c (a, z)‖ * ((D * lam η ^ d) * ‖u (a, η)‖))) := by
        have hξ := (japaneseBracket_pos ξ).le
        gcongr
        · exact hQξ.2
        · exact hdec τ
        · exact horder η
      _ = (2 * D * E) * (lam ξ ^ (3 : ℕ) * lam η ^ (d + s) * (lam τ ^ k)⁻¹) *
          (‖c (a, z)‖ * (lam η ^ (-(s : ℤ)) * ‖u (a, η)‖)) := by
        rw [pow_add]
        conv_lhs => rw [← mul_one ‖u (a, η)‖, ← hcancel]
        ring
      _ ≤ (2 * D * E) * (2 * lam z) ^ k *
          (‖c (a, z)‖ * (lam η ^ (-(s : ℤ)) * ‖u (a, η)‖)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by positivity)) (by positivity)
      _ = _ := by
        rw [mul_pow]
        simp only [B, η]
        ring
  obtain ⟨hi, hv, hn⟩ := memLp_integral_of_norm_le_shift hK.aestronglyMeasurable
    (hm.const_mul (2 * D * E * 2 ^ k))
    (.of_forall fun z ↦ show 0 ≤ B z by have := (japaneseBracket_pos z).le; unfold B; positivity)
    hin (.of_forall fun ξ ↦ .of_forall (hdom ξ))
  refine ⟨?_, by simpa only [v, Q, integral_smul] using hv,
    by simpa only [v, Q, integral_smul, B, integral_const_mul] using hn⟩
  filter_upwards [hi] with ξ hξ
  have hQpos : 0 < Q ξ := by
    have hξpos := japaneseBracket_pos ξ
    unfold Q d4
    positivity
  have hi' := hξ.smul (Q ξ)⁻¹
  change Integrable (fun z ↦ (Q ξ)⁻¹ • (Q ξ • K ξ z)) at hi'
  simpa only [smul_smul, inv_mul_cancel₀ hQpos.ne', one_smul] using hi'

/-- Both convolutions in the coefficient bracket are absolutely integrable
for almost every output frequency under the spatial moment and input bounds. -/
theorem ae_integrable_joinTruncationBracket_integrands {a D E : ℝ}
    {e c r u : ST → ℂ} (he : Measurable e) (hc : Measurable c)
    (hr : Measurable r) (hu : Measurable u) (d s : ℕ) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (horder : ∀ η, ‖r (a, η)‖ ≤ D * lam η ^ d)
    (hdec : ∀ η, ‖e (a, η)‖ ≤ E * (lam η ^ (3 + d + s))⁻¹)
    (hm : Integrable (fun z ↦ lam z ^ (3 + d + s) * ‖c (a, z)‖))
    (hin : MemLp (fun η ↦ lam η ^ (-(s : ℤ)) • u (a, η)) 2 volume) :
    ∀ᵐ ξ ∂(volume : Measure Space),
      Integrable (fun z ↦ c (a, z) * (e (a, ξ - z) * (r (a, ξ - z) * u (a, ξ - z)))) ∧
      Integrable (fun z ↦ c (a, z) * (r (a, ξ - z) * u (a, ξ - z))) := by
  let j (x : ST) := ((lam x.2 ^ (3 + d + s))⁻¹ : ℝ)
  have hj : Measurable j :=
    ((lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd).pow_const
      (3 + d + s)).inv
  have hjpos (ξ : Space) : 0 < j (a, ξ) :=
    inv_pos.mpr (pow_pos (japaneseBracket_pos ξ) _)
  have hjdec (ξ : Space) : ‖(j (a, ξ) : ℂ)‖ ≤ 1 * (lam ξ ^ (3 + d + s))⁻¹ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (hjpos ξ).le, one_mul]
  have hi := (truncation_piece_slice (H := 0) le_rfl zero_le_one he hc hr hu
    d s hD hE horder hdec hm hin false).1
  have ho := (truncation_piece_slice (H := 0) le_rfl zero_le_one
    (Complex.continuous_ofReal.measurable.comp hj) hc hr hu
    d s hD zero_le_one horder hjdec hm hin true).1
  filter_upwards [hi, ho] with ξ hξ hξ'
  refine ⟨?_, ?_⟩
  · simpa only [Bool.false_eq_true, ↓reduceIte, mul_left_comm] using hξ
  · have h := hξ'.smul ((j (a, ξ) : ℂ)⁻¹)
    have hne : (j (a, ξ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hjpos ξ).ne'
    change Integrable (fun z ↦ (j (a, ξ) : ℂ)⁻¹ *
      ((j (a, ξ) : ℂ) * (c (a, z) * (r (a, ξ - z) * u (a, ξ - z))))) at h
    simpa only [← mul_assoc, inv_mul_cancel₀ hne, one_mul] using h


/-- The full spatial comparison weight on a coefficient bracket is bounded
by its Fourier moment of degree 3 + d + s, where d is the differential
order and −s the input Sobolev order. -/
theorem memLp_joinTruncationBracket_slice {a H D E : ℝ} (hH : 0 ≤ H) (h₁ : H ≤ 1)
    {e c r u : ST → ℂ} (he : Measurable e) (hc : Measurable c)
    (hr : Measurable r) (hu : Measurable u) (d s : ℕ) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (horder : ∀ η, ‖r (a, η)‖ ≤ D * lam η ^ d)
    (hdec : ∀ η, ‖e (a, η)‖ ≤ E * (lam η ^ (3 + d + s))⁻¹)
    (hm : Integrable (fun z ↦ lam z ^ (3 + d + s) * ‖c (a, z)‖))
    (hin : MemLp (fun η ↦ lam η ^ (-(s : ℤ)) • u (a, η)) 2 volume) :
    let v := fun ξ ↦ ((lam ξ)⁻¹ * d4 H (lam ξ)) • joinTruncationBracket e c r u (a, ξ)
    MemLp v 2 volume ∧ lpNorm v 2 volume ≤
      (4 * D * E * 2 ^ (3 + d + s) * ∫ z, lam z ^ (3 + d + s) * ‖c (a, z)‖) *
        lpNorm (fun η ↦ lam η ^ (-(s : ℤ)) • u (a, η)) 2 volume := by
  intro v
  have h := truncation_piece_slice hH h₁ he hc hr hu d s hD hE horder hdec hm hin
  let Q (ξ : Space) := (lam ξ)⁻¹ * d4 H (lam ξ)
  let f (ξ : Space) := Q ξ • complexConvolution (fun z ↦ c (a, z))
    (fun η ↦ e (a, η) * (r (a, η) * u (a, η))) ξ
  let g (ξ : Space) := Q ξ • (e (a, ξ) * complexConvolution (fun z ↦ c (a, z))
    (fun η ↦ r (a, η) * u (a, η)) ξ)
  let M := (2 * D * E * 2 ^ (3 + d + s) * ∫ z, lam z ^ (3 + d + s) * ‖c (a, z)‖) *
    lpNorm (fun η ↦ lam η ^ (-(s : ℤ)) • u (a, η)) 2 volume
  have hf : MemLp f 2 volume ∧ lpNorm f 2 volume ≤ M := by
    simpa only [M, Bool.false_eq_true, ↓reduceIte, f, Q, complexConvolution, mul_left_comm] using (h false).2
  have hg : MemLp g 2 volume ∧ lpNorm g 2 volume ≤ M := by
    simpa only [M, ↓reduceIte, g, Q, complexConvolution, integral_const_mul] using (h true).2
  have heq : v = f - g := by
    funext ξ
    exact smul_sub _ _ _
  rw [heq]
  refine ⟨hf.1.sub hg.1, ?_⟩
  calc
    _ ≤ lpNorm f 2 volume + lpNorm g 2 volume := by
      simpa only [sub_eq_add_neg, lpNorm_neg] using
        lpNorm_add_le (f := f) (g := -g) hf.1 (by norm_num)
    _ ≤ _ := (add_le_add hf.2 hg.2).trans (le_of_eq (by dsimp only [M]; ring))


/-- A single system of activation delays controls the spatial brackets with
the actual cutoff error at every prescribed power of the initial scale.
Set (d, s, l) to (1, 1, 1) for the bracket on the time derivative and to
(2, 0, 0) for the bracket on the field. The same delays cover both choices
and lower-order coefficient terms. The moment bound allows a loss of H⁻ᑫ. -/
theorem exists_join_truncation_bracket_bounds (χ : 𝓢(Space, ℂ))
    (hχ : (χ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ ↦ 1)
    (a₀ : ℝ) (b₀ : ℕ → ℝ) {h δ : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) :
    ∃ (aₛ : ℝ) (b : ℕ → ℝ), a₀ ≤ aₛ ∧ (∀ j, b₀ j ≤ b j) ∧
      ∀ d s l q R : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ {A t : ℕ → ℝ} {γ : ℝ}, (∀ j, 0 < t j) → (∀ j, 0 ≤ A j) →
          let B := fun j ↦ A j - Real.sqrt (A j)
          Tendsto B atTop atTop → Monotone B → (∀ j, b j ≤ B j) →
          ∀ {aStar : ℝ} {μ : Measure ℝ} [SFinite μ], aₛ ≤ aStar → (∀ᵐ a ∂μ, aStar ≤ a) →
          ∀ {c r u : ST → ℂ}, Measurable c → Measurable r → Measurable u →
          ∀ {D M : ℝ}, 0 ≤ D → 0 ≤ M →
            let H := sourceScheduleScale h δ
            let f := smoothLevelLimit γ (δ / 32) A t
            let U := fun x : ST ↦ (Real.exp (γ * x.1) * H x.1 ^ l) •
              (lam x.2 ^ (-(s : ℤ)) • u x)
            let J := joinTruncationBracket (fun x ↦ joinError χ h δ x.1 x.2) c r u
            (∀ a η, ‖r (a, η)‖ ≤ D * lam η ^ d) →
            (∀ᵐ a ∂μ, Integrable (fun z ↦ lam z ^ (3 + d + s) * ‖c (a, z)‖) ∧
              (∫ z, lam z ^ (3 + d + s) * ‖c (a, z)‖) ≤ M * (H a ^ q)⁻¹) →
            MemLp U 2 (μ.prod volume) →
            MemLp (joinedErrorProfile H f J) 2 (μ.prod volume) ∧
              lpNorm (joinedErrorProfile H f J) 2 (μ.prod volume) ≤
                (C * D * M * H aStar ^ R) * lpNorm U 2 (μ.prod volume) := by
  obtain ⟨a₁, ha₁⟩ := eventually_atTop.1
    (eventually_join_order_gain_tail hh hδ (Real.exp_pos (2 : ℝ)))
  obtain ⟨aₛ, b, hstart, hb₀, herror⟩ :=
    exists_join_error_delay_bounds χ hχ (max a₀ a₁) b₀ hh hδ
  refine ⟨aₛ, b, (le_max_left _ _).trans hstart, hb₀, ?_⟩
  intro d s l q R
  let k := 3 + d + s
  obtain ⟨C, hC, hdec⟩ := herror 0 k (R + l + q + 1)
  let K := 4 * C * (2 : ℝ) ^ k
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨K, hK, ?_⟩
  intro A t γ ht hA B hB hmono hb aStar μ _ haStar ha c r u hc hr hu D M hD hM H f U J horder hm hin
  let e (x : ST) := joinError χ h δ x.1 x.2
  let Q (x : ST) := (lam x.2)⁻¹ * d4 (H x.1) (lam x.2)
  let U₀ (a : ℝ) := Real.exp (γ * a) * H a ^ l
  let V₀ (a : ℝ) := sourceTimeWeight H a * Real.exp (f a)
  let W (a : ℝ) := H a ^ (-(((sourceActiveLevels B hB a).card : ℝ) / 32))
  let E (a : ℝ) := C * H a ^ (R + l + q + 1) * (W a)⁻¹
  let cost (a : ℝ) := 4 * D * E a * 2 ^ k * (M * (H a ^ q)⁻¹)
  have hH (a : ℝ) : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hW (a : ℝ) : 0 < W a := Real.rpow_pos_of_pos (hH a) _
  have hE (a : ℝ) : 0 ≤ E a :=
    mul_nonneg (mul_nonneg (zero_le_one.trans hC) (pow_nonneg (hH a).le _)) (inv_nonneg.mpr (hW a).le)
  have hlate {a : ℝ} (haz : aStar ≤ a) : 0 ≤ a ∧ 1 < Real.log (H a)⁻¹ := by
    obtain ⟨hzero, _, hlog⟩ := ha₁ a (((le_max_right a₀ a₁).trans hstart).trans (haStar.trans haz))
    refine ⟨hzero, one_lt_two.trans_le ?_⟩
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos (2 : ℝ)) hlog
  have hsmall {a : ℝ} (ha : 0 ≤ a) : H a ≤ 1 := by
    unfold H sourceScheduleScale
    exact (mul_le_of_le_one_right hh.le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) ha))).trans hh₁
  have hHmeas : Measurable H := (show Continuous H by unfold H sourceScheduleScale; fun_prop).measurable
  have hlim : Tendsto A atTop atTop :=
    tendsto_atTop_mono (fun j ↦ sub_le_self (A j) (Real.sqrt_nonneg (A j))) hB
  have hf : Measurable f :=
    (contDiff_smoothLevelLimit γ (δ / 32) ht hlim).continuous.measurable
  have hU₀ : Measurable U₀ :=
    (Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul (hHmeas.pow_const l)
  have hV₀ : Measurable V₀ := (hHmeas.inv.log.pow_const (1 / 4 : ℝ)).mul
    (Real.measurable_exp.comp hf)
  have hL {a : ℝ} (haz : aStar ≤ a) : sourceTimeWeight H a ≤ (H a)⁻¹ :=
    (Real.rpow_le_self_of_one_le (hlate haz).2.le (by norm_num)).trans
      ((Real.log_le_sub_one_of_pos (inv_pos.mpr (hH a))).trans (sub_le_self _ zero_le_one))
  have hcost : ∀ᵐ a ∂μ, V₀ a * cost a ≤ (K * D * M * H aStar ^ R) * U₀ a := by
    filter_upwards [ha] with a haz
    have hexp : Real.exp (f a) ≤ Real.exp (γ * a) * W a := by
      dsimp only [f, W, B]
      rw [← sourceFullExponent_eq_smoothLevelLimit ht hB]
      simpa only [neg_div] using
        exp_sourceFullExponent_le_join_active_count (F₀ := fun a ↦ γ * a)
          (levels := sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hB) (hH a)
          (fun i _ ↦ (smoothStageIncrement_bounds (ht i) (hA i) hh hh₁ hδ.le (hlate haz).1).2.2)
    have hpow : H a ^ R ≤ H aStar ^ R :=
      pow_le_pow_left₀ (hH _).le
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left haz (neg_nonpos.mpr hδ.le))) hh.le) R
    have hcost₀ : 0 ≤ cost a := by
      have := (hH a).le
      have := hE a
      unfold cost
      positivity
    calc
      _ ≤ ((H a)⁻¹ * (Real.exp (γ * a) * W a)) * cost a :=
        mul_le_mul_of_nonneg_right (mul_le_mul (hL haz) hexp (Real.exp_pos _).le
          (inv_nonneg.mpr (hH a).le)) hcost₀
      _ = (K * D * M * H a ^ R) * U₀ a := by
        dsimp only [cost, E, K, U₀]
        rw [pow_succ, pow_add, pow_add]
        field_simp [(hH a).ne', (hW a).ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpow (mul_nonneg (mul_nonneg hK hD) hM))
        (mul_nonneg (Real.exp_pos _).le (pow_nonneg (hH a).le _))
  have hl : Measurable (fun x : ST ↦ lam x.2) :=
    lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd
  have hQ : Measurable Q :=
    hl.inv.mul (measurable_const.add (((((hHmeas.comp measurable_fst).pow_const (5 : ℕ)).mul hl)).pow_const (4 : ℕ)))
  have he : Measurable e := measurable_joinError χ h δ
  have hslice : ∀ᵐ a ∂μ, MemLp (fun ξ ↦ lam ξ ^ (-(s : ℤ)) • u (a, ξ)) 2 volume →
      MemLp (fun ξ ↦ Q (a, ξ) • J (a, ξ)) 2 volume ∧
        lpNorm (fun ξ ↦ Q (a, ξ) • J (a, ξ)) 2 volume ≤
          cost a * lpNorm (fun ξ ↦ lam ξ ^ (-(s : ℤ)) • u (a, ξ)) 2 volume := by
    filter_upwards [ha, hm] with a haz hma huv
    have hex (ξ : Space) : ‖e (a, ξ)‖ ≤ E a * (lam ξ ^ k)⁻¹ := by
      have hhdec := hdec B hB hmono hb a (haStar.trans haz) ξ
      rw [iteratedDeriv_zero] at hhdec
      calc
        _ ≤ (C * H a ^ (R + l + q + 1) * (lam ξ ^ k)⁻¹) * (W a)⁻¹ :=
          (le_mul_inv_iff₀ (hW a)).2 (by
            rw [mul_comm]
            simpa only [W, neg_div] using hhdec)
        _ = _ := by
          dsimp only [E]
          rw [mul_right_comm]
    obtain ⟨hv, hn⟩ := memLp_joinTruncationBracket_slice (hH a).le (hsmall (hlate haz).1)
      he hc hr hu d s hD (hE a) (horder a) hex hma.1 huv
    refine ⟨hv, hn.trans ?_⟩
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hma.2 (by
      have := hE a
      positivity)) lpNorm_nonneg
  have hnorm := (memLp_two_prod_smul_and_lpNorm_le_of_slice
    ((hl.pow_const (-(s : ℤ))).smul hu)
    (hQ.smul (measurable_bracket he hc hr hu)) hU₀ hV₀
    (.of_forall fun a ↦ mul_pos (Real.exp_pos _) (pow_pos (hH a) _))
    (ha.mono fun a ha ↦ mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans (hlate ha).2) _)
      (Real.exp_pos _))
    (mul_nonneg (mul_nonneg (mul_nonneg hK hD) hM) (pow_nonneg (hH _).le _)) hcost hin hslice).2
  have hprofile : (fun x : ST ↦ V₀ x.1 • (Q x • J x)) = joinedErrorProfile H f J := by
    funext x
    simp only [V₀, Q, joinedErrorProfile, smul_smul, mul_assoc]
  change MemLp (fun x : ST ↦ V₀ x.1 • (Q x • J x)) 2 (μ.prod volume) ∧
    lpNorm (fun x : ST ↦ V₀ x.1 • (Q x • J x)) 2 (μ.prod volume) ≤
      (K * D * M * H aStar ^ R) * lpNorm U 2 (μ.prod volume) at hnorm
  rwa [hprofile] at hnorm

/-- Finite spatial differential operators satisfy the truncation bracket
estimate with the sum of their symbol constants times their Fourier moment
bounds. The same activation delays work for the first and second spatial
brackets with their respective baseline input weights. -/
theorem exists_join_truncation_bracket_sum_bounds (χ : 𝓢(Space, ℂ))
    (hχ : (χ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ ↦ 1)
    (a₀ : ℝ) (b₀ : ℕ → ℝ) {h δ : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) :
    ∃ (aₛ : ℝ) (b : ℕ → ℝ), a₀ ≤ aₛ ∧ (∀ j, b₀ j ≤ b j) ∧
      ∀ d s l q R : ℕ, ∃ C : ℝ, 0 ≤ C ∧
        ∀ {A t : ℕ → ℝ} {γ : ℝ}, (∀ j, 0 < t j) → (∀ j, 0 ≤ A j) →
          let B := fun j ↦ A j - Real.sqrt (A j)
          Tendsto B atTop atTop → Monotone B → (∀ j, b j ≤ B j) →
          ∀ {aStar : ℝ} {μ : Measure ℝ} [SFinite μ], aₛ ≤ aStar → (∀ᵐ a ∂μ, aStar ≤ a) →
          ∀ {ι : Type*} (I : Finset ι) {c r : ι → ST → ℂ} {u : ST → ℂ},
            Measurable u → ∀ {D M : ι → ℝ},
            let H := sourceScheduleScale h δ
            let f := smoothLevelLimit γ (δ / 32) A t
            let U := fun x : ST ↦ (Real.exp (γ * x.1) * H x.1 ^ l) •
              (lam x.2 ^ (-(s : ℤ)) • u x)
            let J := ∑ i ∈ I, joinTruncationBracket
              (fun x ↦ joinError χ h δ x.1 x.2) (c i) (r i) u
            (∀ i ∈ I, Measurable (c i) ∧ Measurable (r i) ∧ 0 ≤ D i ∧ 0 ≤ M i ∧
              (∀ a η, ‖r i (a, η)‖ ≤ D i * lam η ^ d) ∧
              (∀ᵐ a ∂μ, Integrable (fun z ↦ lam z ^ (3 + d + s) * ‖c i (a, z)‖) ∧
                (∫ z, lam z ^ (3 + d + s) * ‖c i (a, z)‖) ≤ M i * (H a ^ q)⁻¹)) →
            MemLp U 2 (μ.prod volume) →
            MemLp (joinedErrorProfile H f J) 2 (μ.prod volume) ∧
              lpNorm (joinedErrorProfile H f J) 2 (μ.prod volume) ≤
                (∑ i ∈ I, C * D i * M i * H aStar ^ R) * lpNorm U 2 (μ.prod volume) := by
  obtain ⟨aₛ, b, hastart, hbstart, hbound⟩ := exists_join_truncation_bracket_bounds χ hχ a₀ b₀ hh hh₁ hδ
  refine ⟨aₛ, b, hastart, hbstart, ?_⟩
  intro d s l q R
  obtain ⟨C, hC, hterm⟩ := hbound d s l q R
  refine ⟨C, hC, ?_⟩
  intro A t γ ht hA B hB hmono hb aStar μ _ has ha ι I c r u hu D M H f U J hdata hin
  classical
  let P (i : ι) := joinedErrorProfile H f
    (joinTruncationBracket (fun x ↦ joinError χ h δ x.1 x.2) (c i) (r i) u)
  let m (i : ι) := C * D i * M i * H aStar ^ R
  let ν := μ.prod (volume : Measure Space)
  have hP (i : ι) (hi : i ∈ I) :
      MemLp (P i) 2 ν ∧ lpNorm (P i) 2 ν ≤ m i * lpNorm U 2 ν := by
    obtain ⟨hc, hr, hD, hM, horder, hmoment⟩ := hdata i hi
    exact hterm ht hA hB hmono hb has ha hc hr hu hD hM horder hmoment hin
  have hsum (F : Finset ι) (hF : F ⊆ I) :
      MemLp (∑ i ∈ F, P i) 2 ν ∧
        lpNorm (∑ i ∈ F, P i) 2 ν ≤ (∑ i ∈ F, m i) * lpNorm U 2 ν := by
    induction F using Finset.induction_on with
    | empty => simp
    | @insert i F hi ih =>
      have hpi := hP i (hF (Finset.mem_insert_self i F))
      have hrest := ih (fun j hj ↦ hF (Finset.mem_insert_of_mem hj))
      simp only [Finset.sum_insert hi, add_mul]
      exact ⟨hpi.1.add hrest.1, (lpNorm_add_le hpi.1 (by norm_num)).trans
        (add_le_add hpi.2 hrest.2)⟩
  have hprofile : joinedErrorProfile H f J = ∑ i ∈ I, P i := by
    funext x
    simp only [P, J, joinedErrorProfile, Finset.sum_apply, Finset.smul_sum]
  rw [hprofile]
  exact hsum I (fun _ hi ↦ hi)

end NLW
