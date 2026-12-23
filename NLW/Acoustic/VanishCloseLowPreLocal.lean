module

public import NLW.Acoustic.VanishCloseLowPreCommutator
public import NLW.Scalar.AdjointLowPair

import all NLW.Scalar.FreeFrequency
import all NLW.Scalar.WeylBound
import all NLW.Acoustic.VanishCloseLowPreCommutator
import all NLW.Scalar.PositiveDisplacementLocalization
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Spatial localization of nested low Weyl operators

(8.17) and Lemma 8.11. The low fields are the inverse frame, of order zero, applied to the metric
dispersion of the projected displacement and to the projected velocity. The displacement tends to
zero and the velocity escapes bounded frequencies. So every commutator with a spatial cutoff tends
to zero, and the low fields are reproduced by any cutoff which reproduces the unprojected
amplitudes.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "J" => japaneseBracket
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))

/-- Convolution in the spatial frequency at each time. With the Fourier transform of a spatial
cutoff it is multiplication by the cutoff. -/
abbrev lowPreCut (b : Space → ℂ) (u : ℝ × Space → ℂ) : ℝ × Space → ℂ :=
  timeWeylShiftIntegral volume (fun w : ℝ × Space × Space ↦ b w.2.1) u

local notation "Cut" => lowPreCut

/-- The mean value inequality with the weight of the derivative at the shifted point. -/
theorem norm_lowPre_sub_le_of_fderiv {f : Space → ℂ} {C e : ℝ} (hf : Differentiable ℝ f)
    (hC : 0 ≤ C) (he : |e| ≤ 1) (hd : ∀ x, ‖fderiv ℝ f x‖ ≤ C * J x ^ e) (x s : Space) :
    ‖f (x - s) - f x‖ ≤ 2 * C * J s ^ 2 * J (x - s) ^ e := by
  have hp : 0 ≤ J (x - s) ^ e := Real.rpow_nonneg (japaneseBracket_pos _).le e
  have hs : ∀ y ∈ segment ℝ (x - s) x, ‖fderiv ℝ f y‖ ≤ C * (2 * J s * J (x - s) ^ e) := by
    intro y hy
    rw [segment_eq_image'] at hy
    obtain ⟨t, ht, rfl⟩ := hy
    refine (hd _).trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [sub_sub_cancel]
    refine (lowPre_bracket_add (x - s) (t • s) he).trans (mul_le_mul_of_nonneg_right ?_ hp)
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    unfold japaneseBracket
    refine Real.sqrt_le_sqrt (add_le_add_right (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) _)
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  have h := (convex_segment (𝕜 := ℝ) (x - s) x).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ ↦ hf y) hs (right_mem_segment ℝ _ _) (left_mem_segment ℝ _ _)
  rw [sub_sub_cancel_left, norm_neg] at h
  refine h.trans ((mul_le_mul_of_nonneg_left (norm_le_japaneseBracket s) ?_).trans_eq (by ring))
  have := (japaneseBracket_pos s).le
  positivity

/-- A Weyl operator with an integrable shift majorant is additive on square integrable inputs. -/
theorem ae_timeWeylShiftIntegral_sub {ν : Measure Space} [SFinite ν] {a : ℝ × Space × Space → ℂ}
    {W : Space → ℝ} {u v : ℝ × Space → ℂ} (ha : Measurable a) (hu : Measurable u)
    (hv : Measurable v) (hu₂ : MemLp u 2 MST) (hv₂ : MemLp v 2 MST) (hW : Integrable W ν)
    (hb : ∀ t z x, ‖a (t, z, x)‖ ≤ W z) :
    timeWeylShiftIntegral ν a (u - v) =ᵐ[MST]
      timeWeylShiftIntegral ν a u - timeWeylShiftIntegral ν a v := by
  filter_upwards [ae_integrable_timeWeyl_zero ha hu hu₂ hW hb,
    ae_integrable_timeWeyl_zero ha hv hv₂ hW hb] with x hx hy
  simp only [timeWeylShiftIntegral, weylShiftIntegral, Pi.sub_apply, mul_sub]
  exact integral_sub hx hy

private theorem lowPre_lpNorm_congr {f g : ℝ × Space → ℂ} (h : f =ᵐ[MST] g) :
    lpNorm f 2 MST = lpNorm g 2 MST := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_congr_ae h]

private theorem lowPre_moment_one {b : Space → ℂ} (hb : Measurable b)
    (hb₂ : Integrable fun s ↦ ‖b s‖ * J s ^ 2) : Integrable fun s ↦ ‖b s‖ := by
  refine hb₂.mono' hb.norm.aestronglyMeasurable (.of_forall fun s ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (one_le_japaneseBracket s))

section Step

variable {ν : Measure Space} [IsFiniteMeasure ν] {b : Space → ℂ}

/-- An order-zero Weyl operator preserves localization of a sequence which tends to zero in the
norm of order minus one. -/
theorem tendsto_lowPre_localization_order_zero (hν : Integrable (fun z ↦ J z ^ 2) ν)
    (hb : Measurable b) (hb₂ : Integrable fun s ↦ ‖b s‖ * J s ^ 2)
    {Q : ℕ → ℝ × Space × Space → ℂ} {Z : ℕ → ℝ × Space → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hQm : ∀ n, Measurable (Q n))
    (hQ : ∀ n t, ∃ h : WeylAmplitudeBounds (fun z x ↦ Q n (t, z, x)) 0, h.C₀ ≤ M ∧ h.C₁ ≤ M)
    (hZm : ∀ n, Measurable (Z n)) (hZ : ∀ n, MemLp (Z n) 2 MST)
    (hZ₁ : Tendsto (fun n ↦ lpNorm (spatialFourierWeight (-1) (Z n)) 2 MST) atTop (𝓝 0))
    (hloc : Tendsto (fun n ↦ lpNorm (Cut b (Z n) - Z n) 2 MST) atTop (𝓝 0)) :
    (∀ n, MemLp (timeWeylShiftIntegral ν (Q n) (Z n)) 2 MST) ∧
      Tendsto (fun n ↦ lpNorm (Cut b (timeWeylShiftIntegral ν (Q n) (Z n)) -
        timeWeylShiftIntegral ν (Q n) (Z n)) 2 MST) atTop (𝓝 0) := by
  have hb' : Measurable fun w : ℝ × Space × Space ↦ b w.2.1 := hb.comp measurable_snd.fst
  have hbi := lowPre_moment_one hb hb₂
  have hQ₀ (n : ℕ) (t : ℝ) (z x : Space) : ‖Q n (t, z, x)‖ ≤ M := by
    obtain ⟨h, h₀, -⟩ := hQ n t
    have := h.norm_le z x
    rw [Real.rpow_zero, mul_one] at this
    exact this.trans h₀
  have hQd (n : ℕ) (t : ℝ) (z x s : Space) :
      ‖Q n (t, z, x - s) - Q n (t, z, x)‖ ≤ (2 * M) * J z * J s ^ 2 * J (x - s) ^ (-1 : ℝ) := by
    obtain ⟨h, -, h₁⟩ := hQ n t
    have hp (y : Space) : 0 ≤ J y ^ (-1 : ℝ) := Real.rpow_nonneg (japaneseBracket_pos y).le _
    refine (norm_lowPre_sub_le_of_fderiv (e := -1) ((h.contDiff z).differentiable (by norm_num)) hM
      (by norm_num) (fun y ↦ (h.norm_fderiv_le z y).trans ?_) x s).trans ?_
    · rw [zero_sub]
      exact mul_le_mul_of_nonneg_right h₁ (hp y)
    · refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) (one_le_japaneseBracket z)) (sq_nonneg _)) (hp _)
  have hW (n : ℕ) {u : ℝ × Space → ℂ} (hum : Measurable u) (hu : MemLp u 2 MST) :=
    memLp_timeWeyl_zero (ν := ν) (hQm n) hum hu (integrable_const M) (fun _ ↦ hM) (hQ₀ n)
  have hCu {u : ℝ × Space → ℂ} (hum : Measurable u) (hu : MemLp u 2 MST) :=
    memLp_timeWeyl_zero (ν := volume) hb' hum hu hbi (fun _ ↦ norm_nonneg _) (fun _ _ _ ↦ le_rfl)
  have hCm {u : ℝ × Space → ℂ} (hum : Measurable u) : Measurable (Cut b u) :=
    measurable_timeWeylShiftIntegral hb' hum
  refine ⟨fun n ↦ (hW n (hZm n) (hZ n)).1, ?_⟩
  let K := 2 * (2 * M) * (∫ z, J z ^ 2 ∂ν) * ∫ s, ‖b s‖ * J s ^ 2
  refine squeeze_zero (fun _ ↦ lpNorm_nonneg) (g := fun n ↦
    K * lpNorm (spatialFourierWeight (-1) (Z n)) 2 MST +
      (∫ _, M ∂ν) * lpNorm (Cut b (Z n) - Z n) 2 MST) (fun n ↦ ?_)
    (by simpa only [mul_zero, add_zero] using (hZ₁.const_mul K).add (hloc.const_mul (∫ _, M ∂ν)))
  have hweight := (memLp_spatialFourierWeight_of_nonpos (s := -1) (by norm_num) (hZ n)).1
  obtain ⟨hE, hEn⟩ := memLp_lowPre_time_cutoff_commutator (A := M) (D := 2 * M) (j := 0) (r := -1)
    (hQm n) hb (hZm n) hM (by positivity) (by norm_num) (by norm_num)
    (fun t z x ↦ by
      rw [Real.rpow_zero, mul_one]
      exact (hQ₀ n t z x).trans (le_mul_of_one_le_right hM (one_le_japaneseBracket z)))
    (hQd n) hν hb₂ (by simpa only [spatialFourierWeight_zero] using hZ n) hweight
  have hd := (hCu (hZm n) (hZ n)).1.sub (hZ n)
  obtain ⟨hF, hFn⟩ := hW n ((hCm (hZm n)).sub (hZm n)) hd
  have hsub := ae_timeWeylShiftIntegral_sub (ν := ν) (hQm n) (hCm (hZm n)) (hZm n)
    (hCu (hZm n) (hZ n)).1 (hZ n) (integrable_const M) (hQ₀ n)
  have he : Cut b (timeWeylShiftIntegral ν (Q n) (Z n)) - timeWeylShiftIntegral ν (Q n) (Z n)
      =ᵐ[MST] (Cut b (timeWeylShiftIntegral ν (Q n) (Z n)) -
        timeWeylShiftIntegral ν (Q n) (Cut b (Z n))) +
          timeWeylShiftIntegral ν (Q n) (Cut b (Z n) - Z n) := by
    filter_upwards [hsub] with x hx
    simp only [Pi.add_apply, Pi.sub_apply] at hx ⊢
    rw [hx]
    ring
  rw [lowPre_lpNorm_congr he]
  exact (lpNorm_add_le hE (by norm_num)).trans (add_le_add hEn hFn)

end Step

/-- (8.17): localization of nested low Weyl operators. The displacement tends to zero, the velocity
tends to zero in the norm of order minus one, and both are reproduced by the cutoff. The projection
may move with any scale. -/
theorem tendsto_lowPre_nested_localization {ν : Measure Space} [IsFiniteMeasure ν] {b : Space → ℂ}
    (hν : Integrable (fun z ↦ J z ^ 2) ν) (hb : Measurable b)
    (hb₂ : Integrable fun s ↦ ‖b s‖ * J s ^ 2)
    {χ : ℝ → ℝ} {L : ℝ} (hχ : Differentiable ℝ χ) (hχb : ∀ a, |χ a| ≤ 1)
    (hL : 0 ≤ L) (hlog : ∀ a, |deriv χ a * a| ≤ L)
    {H : ℕ → ℝ → ℝ} (hH : ∀ n, Measurable (H n))
    {q : ℕ → ℝ × Space × Space → ℂ} {Q : ℕ → Fin 2 → ℝ × Space × Space → ℂ}
    {u v : ℕ → ℝ × Space → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hqm : ∀ n, Measurable (q n)) (hQm : ∀ n j, Measurable (Q n j))
    (hq : ∀ n t, ∃ h : WeylAmplitudeBounds (fun z x ↦ q n (t, z, x)) 1, h.C₀ ≤ M ∧ h.C₁ ≤ M)
    (hQ : ∀ n j t, ∃ h : WeylAmplitudeBounds (fun z x ↦ Q n j (t, z, x)) 0,
      h.C₀ ≤ M ∧ h.C₁ ≤ M)
    (hum : ∀ n, Measurable (u n)) (hvm : ∀ n, Measurable (v n))
    (hu : ∀ n, MemLp (u n) 2 MST) (hv : ∀ n, MemLp (v n) 2 MST)
    (hu₁ : ∀ n, MemLp (spatialFourierWeight 1 (u n)) 2 MST)
    (hu₀ : Tendsto (fun n ↦ lpNorm (u n) 2 MST) atTop (𝓝 0))
    (hv₀ : Tendsto (fun n ↦ lpNorm (spatialFourierWeight (-1) (v n)) 2 MST) atTop (𝓝 0))
    (huC : ∀ n, Cut b (u n) = u n) (hvC : ∀ n, Cut b (v n) = v n) :
    let P := fun n (x : ℝ × Space) ↦ (carrierP χ (H n x.1) x.2 : ℂ)
    let Y := fun n ↦ timeWeylShiftIntegral ν (Q n 0)
        (timeWeylShiftIntegral ν (q n) (fun x ↦ P n x * u n x)) +
      timeWeylShiftIntegral ν (Q n 1) (fun x ↦ P n x * v n x)
    Tendsto (fun n ↦ lpNorm (Cut b (Y n) - Y n) 2 MST) atTop (𝓝 0) := by
  intro P Y
  have hJ : Measurable (fun x : Space ↦ J x) := lipschitzWith_japaneseBracket.continuous.measurable
  have hb' : Measurable fun w : ℝ × Space × Space ↦ b w.2.1 := hb.comp measurable_snd.fst
  have hbi := lowPre_moment_one hb hb₂
  have hPm (n : ℕ) : Measurable (P n) :=
    Complex.continuous_ofReal.measurable.comp (hχ.continuous.measurable.comp
      (((hH n).comp measurable_fst).mul (hJ.comp measurable_snd)))
  have hPb (n : ℕ) (x : ℝ × Space) : ‖P n x‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact hχb _
  have hrp (y : Space) (e : ℝ) : 0 ≤ J y ^ e := Real.rpow_nonneg (japaneseBracket_pos y).le e
  -- the projection is a symbol of order zero, uniformly in the scale
  have hPd (n : ℕ) (t : ℝ) (x s : Space) :
      ‖P n (t, x - s) - P n (t, x)‖ ≤ 2 * L * J s ^ 2 * J (x - s) ^ (-1 : ℝ) := by
    have hdiff : Differentiable ℝ (carrierP χ (H n t) : Space → ℝ) := by
      change Differentiable ℝ fun x : Space ↦ χ (H n t * Real.sqrt (1 + ‖x‖ ^ 2))
      refine hχ.comp ((Differentiable.sqrt ((differentiable_const _).add
        (contDiff_norm_sq ℝ (n := 1)).differentiable_one) fun x ↦ ?_).const_mul _)
      exact (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖x‖)).ne'
    refine norm_lowPre_sub_le_of_fderiv (f := fun x ↦ (carrierP χ (H n t) x : ℂ))
      (Complex.ofRealCLM.differentiable.comp hdiff) hL (by norm_num) (fun y ↦ ?_) x s
    have hc : HasFDerivAt (fun x ↦ (carrierP χ (H n t) x : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ (carrierP χ (H n t)) y)) y :=
      Complex.ofRealCLM.hasFDerivAt.comp y (hdiff y).hasFDerivAt
    rw [hc.fderiv, Real.rpow_neg_one]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact (mul_le_of_le_one_left (norm_nonneg _)
      Complex.ofRealLI.norm_toContinuousLinearMap_le).trans
        (norm_fderiv_carrierP_le hχ hlog (H n t) y)
  have hPL (n : ℕ) {f : ℝ × Space → ℂ} (hf : MemLp f 2 MST) :=
    memLp_contract (hPm n) hf (hPb n)
  let Z₁ := fun n ↦ timeWeylShiftIntegral ν (q n) (fun x ↦ P n x * u n x)
  let Z₂ := fun n (x : ℝ × Space) ↦ P n x * v n x
  have hq₀ (n : ℕ) (t : ℝ) (z x : Space) : ‖q n (t, z, x)‖ ≤ M * J x := by
    obtain ⟨h, h₀, -⟩ := hq n t
    have := h.norm_le z x
    rw [Real.rpow_one] at this
    exact this.trans (mul_le_mul_of_nonneg_right h₀ (japaneseBracket_pos x).le)
  have hqd (n : ℕ) (t : ℝ) (z x s : Space) :
      ‖q n (t, z, x - s) - q n (t, z, x)‖ ≤ 2 * M * J s ^ 2 := by
    obtain ⟨h, -, h₁⟩ := hq n t
    have := norm_lowPre_sub_le_of_fderiv (e := 0)
      ((h.contDiff z).differentiable (by norm_num)) hM (by norm_num)
      (fun y ↦ (h.norm_fderiv_le z y).trans (by
        rw [sub_self]
        exact mul_le_mul_of_nonneg_right h₁ (hrp y 0))) x s
    rwa [Real.rpow_zero, mul_one] at this
  -- the metric dispersion of the projected displacement as one symbol of order one
  let a (n : ℕ) (w : ℝ × Space × Space) : ℂ :=
    q n w * P n (w.1, w.2.2 - (1 / 2 : ℝ) • w.2.1)
  have ham (n : ℕ) : Measurable (a n) := (hqm n).mul ((hPm n).comp (by fun_prop))
  have haZ (n : ℕ) : timeWeylShiftIntegral ν (a n) (u n) = Z₁ n := by
    funext x
    simp only [timeWeylShiftIntegral, weylShiftIntegral, a, Z₁]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    have hm : x.2 - (1 / 2 : ℝ) • z - (1 / 2 : ℝ) • z = x.2 - z := by module
    simp only [hm, mul_assoc]
  have haA (n : ℕ) (t : ℝ) (z x : Space) : ‖a n (t, z, x)‖ ≤ M * J z * J x ^ (1 : ℝ) := by
    rw [Real.rpow_one, norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (hPb n _)).trans ((hq₀ n t z x).trans ?_)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hM (one_le_japaneseBracket z))
      (japaneseBracket_pos x).le
  have haD (n : ℕ) (t : ℝ) (z x s : Space) : ‖a n (t, z, x - s) - a n (t, z, x)‖ ≤
      (2 * M + 4 * M * L) * J z * J s ^ 2 * J (x - s) ^ (0 : ℝ) := by
    have he : a n (t, z, x - s) - a n (t, z, x) =
        (q n (t, z, x - s) - q n (t, z, x)) * P n (t, x - (1 / 2 : ℝ) • z) +
          q n (t, z, x - s) *
            (P n (t, x - (1 / 2 : ℝ) • z - s) - P n (t, x - (1 / 2 : ℝ) • z)) := by
      simp only [a, sub_right_comm x s]
      ring
    let y := x - (1 / 2 : ℝ) • z - s
    have hy : 0 < J y := japaneseBracket_pos y
    have hJy : J (x - s) ≤ 2 * J z * J y := by
      have := lowPre_bracket_half y z (r := 1) (by norm_num)
      rw [Real.rpow_one, Real.rpow_one] at this
      refine le_trans (le_of_eq (congrArg _ ?_)) this
      simp only [y]
      module
    have h₂ : ‖q n (t, z, x - s) *
        (P n (t, x - (1 / 2 : ℝ) • z - s) - P n (t, x - (1 / 2 : ℝ) • z))‖ ≤
          4 * M * L * J z * J s ^ 2 := by
      rw [norm_mul]
      have hz := (japaneseBracket_pos z).le
      calc
        _ ≤ (M * (2 * J z * J y)) * (2 * L * J s ^ 2 * J y ^ (-1 : ℝ)) :=
          mul_le_mul ((hq₀ n t z _).trans (mul_le_mul_of_nonneg_left hJy hM))
            (hPd n t _ s) (norm_nonneg _) (by positivity)
        _ = _ := by
          rw [Real.rpow_neg_one]
          field_simp
          ring
    have h₁ : ‖(q n (t, z, x - s) - q n (t, z, x)) * P n (t, x - (1 / 2 : ℝ) • z)‖ ≤
        2 * M * J z * J s ^ 2 := by
      rw [norm_mul]
      refine (mul_le_of_le_one_right (norm_nonneg _) (hPb n _)).trans ((hqd n t z x s).trans ?_)
      exact mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) (one_le_japaneseBracket z)) (sq_nonneg _)
    rw [he, Real.rpow_zero, mul_one]
    exact (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  have hZ₁m (n : ℕ) : Measurable (Z₁ n) :=
    measurable_timeWeylShiftIntegral (hqm n) ((hPm n).mul (hum n))
  have hZ₂m (n : ℕ) : Measurable (Z₂ n) := (hPm n).mul (hvm n)
  have haA' (n : ℕ) : ∀ᵐ t ∂(volume : Measure ℝ), ∀ᵐ z ∂ν, ∀ x,
      ‖a n (t, z, x)‖ ≤ (M * J z) * J x ^ (1 : ℝ) :=
    .of_forall fun t ↦ .of_forall fun z x ↦ haA n t z x
  have hmom : Integrable (fun z ↦ (M * J z) * (2 * J z)) ν :=
    (hν.const_mul (2 * M)).congr (.of_forall fun z ↦ by ring)
  have hmom₀ : 0 ≤ ∫ z, (M * J z) * (2 * J z) ∂ν := integral_nonneg fun z ↦ by
    have := (japaneseBracket_pos z).le
    positivity
  have hmom₁ : Integrable (fun z ↦ M * J z) ν := by
    refine hmom.mono' (hJ.const_mul M).aestronglyMeasurable (.of_forall fun z ↦ ?_)
    have h₁ := one_le_japaneseBracket z
    rw [Real.norm_of_nonneg (mul_nonneg hM (by linarith))]
    exact le_mul_of_one_le_right (mul_nonneg hM (by linarith)) (by linarith)
  have hZ₁ (n : ℕ) : MemLp (Z₁ n) 2 MST := by
    have h := (memLp_timeWeylShiftIntegral (τ := (volume : Measure ℝ)) (ν := ν) 1 1 (ham n) (hum n)
      (haA' n) (by simpa using hmom) (C := ∫ z, (M * J z) * (2 * J z) ∂ν) hmom₀ (by simp)
      (hu₁ n)).1
    rwa [sub_self, spatialFourierWeight_zero, haZ] at h
  have hZ₁' : Tendsto (fun n ↦ lpNorm (spatialFourierWeight (-1) (Z₁ n)) 2 MST) atTop (𝓝 0) := by
    -- the output of order minus one is bounded by the plain norm of the input
    refine squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ ?_)
      (by simpa only [mul_zero] using hu₀.const_mul (∫ z, (M * 1) * (2 * J z) ^ 2 ∂ν))
    have hA₁ : ∀ᵐ t ∂(volume : Measure ℝ), ∀ᵐ z ∂ν, ∀ x,
        ‖a n (t, z, x)‖ ≤ (M * 1) * J x ^ (1 : ℝ) :=
      .of_forall fun t ↦ .of_forall fun z x ↦ by
        rw [Real.rpow_one, mul_one, norm_mul]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hPb n _)).trans (hq₀ n t z x)
    have hexp : |(0 : ℝ) - 1| + |(1 : ℝ)| = (2 : ℕ) := by norm_num
    have h := (memLp_timeWeylShiftIntegral (τ := (volume : Measure ℝ)) (ν := ν) 0 1 (ham n) (hum n)
      hA₁ (C := ∫ z, (M * 1) * (2 * J z) ^ 2 ∂ν)
      (by
        simp only [hexp, Real.rpow_natCast]
        exact (hν.const_mul (4 * M)).congr (.of_forall fun z ↦ by ring))
      (integral_nonneg fun z ↦ mul_nonneg (by linarith) (sq_nonneg _))
      (by simp only [hexp, Real.rpow_natCast, le_refl])
      (by simpa only [spatialFourierWeight_zero] using hu n)).2
    rwa [zero_sub, spatialFourierWeight_zero, haZ] at h
  have hZ₂ (n : ℕ) : MemLp (Z₂ n) 2 MST := (hPL n (hv n)).1
  have hZ₂' : Tendsto (fun n ↦ lpNorm (spatialFourierWeight (-1) (Z₂ n)) 2 MST) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ ?_) hv₀
    have h := (hPL n (memLp_spatialFourierWeight_of_nonpos (s := -1) (by norm_num) (hv n)).1).2
    refine le_of_eq_of_le (congrArg (lpNorm · 2 MST) (funext fun x ↦ ?_)) h
    simp only [Z₂, spatialFourierWeight, Complex.real_smul]
    ring
  have hloc₁ : Tendsto (fun n ↦ lpNorm (Cut b (Z₁ n) - Z₁ n) 2 MST) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ ?_) (by
      simpa only [mul_zero] using hu₀.const_mul
        (2 * (2 * M + 4 * M * L) * (∫ z, J z ^ 2 ∂ν) * ∫ s, ‖b s‖ * J s ^ 2))
    have h := (memLp_lowPre_time_cutoff_commutator (j := 1) (r := 0) (ham n) hb (hum n) hM
      (by positivity) (by norm_num) (by norm_num) (haA n) (haD n) hν hb₂ (hu₁ n)
      (by simpa only [spatialFourierWeight_zero] using hu n)).2
    rw [spatialFourierWeight_zero] at h
    simpa only [haZ, huC n] using h
  have hloc₂ : Tendsto (fun n ↦ lpNorm (Cut b (Z₂ n) - Z₂ n) 2 MST) atTop (𝓝 0) := by
    have hδ : Integrable (fun z : Space ↦ J z ^ 2) (Measure.dirac 0) := integrable_dirac (by simp)
    refine squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ ?_) (by
      simpa only [mul_zero] using hv₀.const_mul
        (2 * (2 * L) * (∫ z, J z ^ 2 ∂Measure.dirac (0 : Space)) * ∫ s, ‖b s‖ * J s ^ 2))
    have hPw : Measurable fun w : ℝ × Space × Space ↦ P n (w.1, w.2.2) :=
      (hPm n).comp (by fun_prop)
    have hz (f : ℝ × Space → ℂ) : timeWeylShiftIntegral (Measure.dirac 0)
        (fun w : ℝ × Space × Space ↦ P n (w.1, w.2.2)) f = fun x ↦ P n x * f x := by
      funext x
      simp only [timeWeylShiftIntegral, weylShiftIntegral, integral_dirac, smul_zero, sub_zero]
    have h := (memLp_lowPre_time_cutoff_commutator (ν := Measure.dirac 0) (A := 1) (D := 2 * L)
      (j := 0) (r := -1) hPw hb (hvm n) zero_le_one (by positivity) (by norm_num) (by norm_num)
      (fun t z x ↦ by
        rw [Real.rpow_zero, mul_one, one_mul]
        exact (hPb n _).trans (one_le_japaneseBracket z))
      (fun t z x s ↦ (hPd n t x s).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) (one_le_japaneseBracket z)) (sq_nonneg _))
          (hrp _ _)))
      hδ hb₂ (by simpa only [spatialFourierWeight_zero] using hv n)
      (memLp_spatialFourierWeight_of_nonpos (by norm_num) (hv n)).1).2
    simpa only [hz, hvC n] using h
  obtain ⟨hY₁, hl₁⟩ := tendsto_lowPre_localization_order_zero hν hb hb₂ hM (fun n ↦ hQm n 0)
    (fun n ↦ hQ n 0) hZ₁m hZ₁ hZ₁' hloc₁
  obtain ⟨hY₂, hl₂⟩ := tendsto_lowPre_localization_order_zero hν hb hb₂ hM (fun n ↦ hQm n 1)
    (fun n ↦ hQ n 1) hZ₂m hZ₂ hZ₂' hloc₂
  refine squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ ?_)
    (by simpa only [add_zero] using hl₁.add hl₂)
  let Y₁ := timeWeylShiftIntegral ν (Q n 0) (Z₁ n)
  let Y₂ := timeWeylShiftIntegral ν (Q n 1) (Z₂ n)
  have hY₁m : Measurable Y₁ := measurable_timeWeylShiftIntegral (hQm n 0) (hZ₁m n)
  have hY₂m : Measurable Y₂ := measurable_timeWeylShiftIntegral (hQm n 1) (hZ₂m n)
  have hC₁ := (memLp_timeWeyl_zero (ν := volume) hb' hY₁m (hY₁ n) hbi (fun _ ↦ norm_nonneg _)
    (fun _ _ _ ↦ le_rfl)).1.sub (hY₁ n)
  have he : Cut b (Y n) - Y n =ᵐ[MST] (Cut b Y₁ - Y₁) + (Cut b Y₂ - Y₂) := by
    filter_upwards [ae_integrable_timeWeyl_zero hb' hY₁m (hY₁ n) hbi (fun _ _ _ ↦ le_rfl),
      ae_integrable_timeWeyl_zero hb' hY₂m (hY₂ n) hbi (fun _ _ _ ↦ le_rfl)] with x hx hy
    have hs : timeWeylShiftIntegral volume (fun w : ℝ × Space × Space ↦ b w.2.1) (Y₁ + Y₂) x =
        timeWeylShiftIntegral volume (fun w : ℝ × Space × Space ↦ b w.2.1) Y₁ x +
          timeWeylShiftIntegral volume (fun w : ℝ × Space × Space ↦ b w.2.1) Y₂ x := by
      simp only [timeWeylShiftIntegral, weylShiftIntegral, Pi.add_apply, mul_add]
      exact integral_add hx hy
    change timeWeylShiftIntegral volume (fun w : ℝ × Space × Space ↦ b w.2.1) (Y₁ + Y₂) x -
      (Y₁ x + Y₂ x) = _
    rw [hs]
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  rw [lowPre_lpNorm_congr he]
  exact lpNorm_add_le hC₁ (by norm_num)

end NLW
