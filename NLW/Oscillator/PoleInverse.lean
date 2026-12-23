module

public import NLW.Oscillator.PoleIntegral
public import NLW.Oscillator.PolePower
public import NLW.Oscillator.StripInverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Uniform inversion of the normalized pole coordinate -/

public section

open Metric Set

namespace NLW

/-- The normalized holomorphic coordinate obtained from the regularized pole factor. -/
@[expose] noncomputable def poleH (s : ℝ) (q : ℂ) : ℂ :=
  q * Complex.exp (Complex.log (poleA s q) / ((1 - 2 * s : ℝ) : ℂ))

/-- The normalized coordinate fixes the origin. -/
@[simp] theorem poleH_zero (s : ℝ) : poleH s 0 = 0 := by
  simp [poleH]

private theorem poleH_scale_pos {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 16)) :
    0 < 1 - 2 * s := by linarith only [hs.2]

private theorem norm_poleH_scale_inv_le {s : ℝ} (hs : s ∈ Icc (0 : ℝ) (1 / 16)) :
    ‖(((1 - 2 * s : ℝ) : ℂ)⁻¹)‖ ≤ 2 := by
  have ha := poleH_scale_pos hs
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha]
  exact (inv_le_iff_one_le_mul₀ ha).2 (by linarith only [hs.2])

private theorem slitPlane_of_norm_sub_one_le_half {z : ℂ} (hz : ‖z - 1‖ ≤ 1 / 2) :
    z ∈ Complex.slitPlane := by
  have h := Complex.mem_slitPlane_of_norm_lt_one (hz.trans_lt (by norm_num))
  rwa [add_sub_cancel] at h

private theorem norm_inv_le_two_of_norm_sub_one_le_half {z : ℂ} (hz : ‖z - 1‖ ≤ 1 / 2) :
    ‖z⁻¹‖ ≤ 2 := by
  have h := norm_sub_norm_le (1 : ℂ) z
  rw [norm_one, norm_sub_rev] at h
  have hmin : 1 / 2 ≤ ‖z‖ := by linarith only [h, hz]
  rw [norm_inv]
  exact (inv_le_iff_one_le_mul₀ (by linarith only [hmin])).2 (by linarith only [hmin])

private theorem norm_log_le_two_mul_norm_sub_one {z : ℂ} (hz : ‖z - 1‖ ≤ 1 / 2) :
    ‖Complex.log z‖ ≤ 2 * ‖z - 1‖ := by
  have hm : z ∈ closedBall (1 : ℂ) (1 / 2) := by
    simpa only [mem_closedBall, dist_eq_norm] using hz
  have hb (w : ℂ) (hw : w ∈ closedBall (1 : ℂ) (1 / 2)) : ‖w - 1‖ ≤ 1 / 2 := by
    simpa only [mem_closedBall, dist_eq_norm] using hw
  have h := (convex_closedBall (1 : ℂ) (1 / 2)).norm_image_sub_le_of_norm_deriv_le
    (fun w hw => (Complex.hasDerivAt_log (slitPlane_of_norm_sub_one_le_half (hb w hw))).differentiableAt)
    (fun w hw => by
      rw [(Complex.hasDerivAt_log (slitPlane_of_norm_sub_one_le_half (hb w hw))).deriv]
      exact norm_inv_le_two_of_norm_sub_one_le_half (hb w hw))
    (mem_closedBall_self (by norm_num)) hm
  simpa only [Complex.log_one, sub_zero] using h

private theorem poleH_local_bounds {s C : ℝ} {q : ℂ}
    (hs : s ∈ Icc (0 : ℝ) (1 / 16)) (hC : 0 < C) (hq : ‖q‖ ≤ 1 / 4)
    (hsmall : C * ‖q‖ ^ 2 ≤ 1 / 128)
    (hD : ‖poleD s q‖ ≤ C) (hD' : ‖deriv (poleD s) q‖ ≤ C) :
    DifferentiableAt ℂ (poleH s) q ∧
      ‖deriv (poleH s) q - 1‖ ≤ 32 * C * ‖q‖ ^ 2 ∧
      ‖poleH s q - q‖ ≤ 8 * C * ‖q‖ ^ 3 ∧
      poleA s q ∈ Complex.slitPlane ∧
      ‖Complex.log (poleA s q) / ((1 - 2 * s : ℝ) : ℂ)‖ ≤ 4 * C * ‖q‖ ^ 2 := by
  let a : ℂ := ((1 - 2 * s : ℝ) : ℂ)
  let E := Complex.log (poleA s q) / a
  have hA : ‖poleA s q - 1‖ ≤ C * ‖q‖ ^ 2 := by
    rw [poleA, add_sub_cancel_left, norm_mul, norm_pow, mul_comm]
    exact mul_le_mul_of_nonneg_right hD (sq_nonneg _)
  have hhalf := hA.trans (hsmall.trans (by norm_num : (1 : ℝ) / 128 ≤ 1 / 2))
  have hslit := slitPlane_of_norm_sub_one_le_half hhalf
  have hE : ‖E‖ ≤ 4 * C * ‖q‖ ^ 2 := by
    dsimp only [E]
    rw [div_eq_mul_inv, norm_mul]
    calc
      _ ≤ (2 * (C * ‖q‖ ^ 2)) * 2 :=
        mul_le_mul ((norm_log_le_two_mul_norm_sub_one hhalf).trans
          (mul_le_mul_of_nonneg_left hA (by norm_num))) (norm_poleH_scale_inv_le hs)
          (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hEsmall : ‖E‖ ≤ 1 := by linarith only [hE, hsmall]
  have hF : ‖Complex.exp E - 1‖ ≤ 8 * C * ‖q‖ ^ 2 :=
    (Complex.norm_exp_sub_one_le hEsmall).trans (by linarith only [hE])
  have hF₂ : ‖Complex.exp E‖ ≤ 2 := by
    have h := norm_sub_norm_le (Complex.exp E) 1
    rw [norm_one] at h
    linarith only [h, hF, hsmall]
  have hDA := (analyticOnNhd_poleD (s := s) (by linarith only [hs.2]) q
    (by simpa only [mem_ball, dist_zero_right] using hq.trans_lt (by norm_num : (1 : ℝ) / 4 < 1 / 2))).differentiableAt.hasDerivAt
  have hA' : HasDerivAt (poleA s) (2 * q * poleD s q + q ^ 2 * deriv (poleD s) q) q := by
    unfold poleA
    simpa only [id_eq, Nat.reduceSub, Nat.cast_ofNat, pow_one, mul_one, Pi.pow_apply,
      Pi.add_def, Pi.mul_def] using
      (((hasDerivAt_id q).pow 2).mul hDA).const_add 1
  have hA'bound : ‖2 * q * poleD s q + q ^ 2 * deriv (poleD s) q‖ ≤ 3 * C * ‖q‖ := by
    have hq₂ : ‖q‖ ^ 2 ≤ ‖q‖ := by
      simpa only [pow_two, mul_one] using
        mul_le_mul_of_nonneg_left (hq.trans (by norm_num : (1 : ℝ) / 4 ≤ 1)) (norm_nonneg q)
    calc
      _ ≤ ‖2 * q * poleD s q‖ + ‖q ^ 2 * deriv (poleD s) q‖ := norm_add_le _ _
      _ ≤ (2 * ‖q‖) * C + ‖q‖ * C := by
        simp only [norm_mul, norm_pow, show ‖(2 : ℂ)‖ = 2 by norm_num]
        exact add_le_add (mul_le_mul_of_nonneg_left hD (by positivity))
          (mul_le_mul hq₂ hD' (norm_nonneg _) (norm_nonneg _))
      _ = _ := by ring
  let B := (2 * q * poleD s q + q ^ 2 * deriv (poleD s) q) / poleA s q * a⁻¹
  have hB : ‖B‖ ≤ 12 * C * ‖q‖ := by
    dsimp only [B]
    rw [div_eq_mul_inv, norm_mul, norm_mul]
    calc
      _ ≤ (3 * C * ‖q‖ * 2) * 2 :=
        mul_le_mul (mul_le_mul hA'bound (norm_inv_le_two_of_norm_sub_one_le_half hhalf)
          (norm_nonneg _) (by positivity)) (norm_poleH_scale_inv_le hs)
          (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have hder : HasDerivAt (poleH s) (Complex.exp E + q * (Complex.exp E * B)) q := by
    unfold poleH
    simpa only [E, a, B, id_eq, one_mul, div_eq_mul_inv, Pi.mul_def] using
      (hasDerivAt_id q).mul (((hA'.clog hslit).mul_const a⁻¹).cexp)
  refine ⟨hder.differentiableAt, ?_, ?_, hslit, hE⟩
  · rw [hder.deriv, add_comm, add_sub_assoc]
    calc
      _ ≤ ‖q * (Complex.exp E * B)‖ + ‖Complex.exp E - 1‖ := norm_add_le _ _
      _ ≤ ‖q‖ * (2 * (12 * C * ‖q‖)) + 8 * C * ‖q‖ ^ 2 := by
        rw [norm_mul, norm_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left
          (mul_le_mul hF₂ hB (norm_nonneg _) (by norm_num)) (norm_nonneg _)) hF
      _ = _ := by ring
  · change ‖q * Complex.exp E - q‖ ≤ _
    rw [show q * Complex.exp E - q = q * (Complex.exp E - 1) by ring, norm_mul]
    calc
      _ ≤ ‖q‖ * (8 * C * ‖q‖ ^ 2) := mul_le_mul_of_nonneg_left hF (norm_nonneg _)
      _ = _ := by ring

/-- On a common closed disk the normalized coordinate has quadratic derivative error
and cubic displacement, and its logarithmic correction has small principal argument. -/
theorem exists_poleH_disk_bounds :
    ∃ R C : ℝ, 0 < R ∧ R ≤ 1 / 4 ∧ 0 < C ∧
      ∀ s ∈ Icc (0 : ℝ) (1 / 16), ∀ q : ℂ, ‖q‖ ≤ R →
        DifferentiableAt ℂ (poleH s) q ∧
        ‖deriv (poleH s) q - 1‖ ≤ min (1 / 4) (32 * C * ‖q‖ ^ 2) ∧
        ‖poleH s q - q‖ ≤ 8 * C * ‖q‖ ^ 3 ∧
        poleA s q ∈ Complex.slitPlane ∧
        ‖Complex.log (poleA s q) / ((1 - 2 * s : ℝ) : ℂ)‖ ≤ Real.pi / 8 := by
  obtain ⟨C, hC, hD⟩ := exists_poleD_norm_deriv_bound
  let R := min (1 / 4) (min ((1 / 128) / C) ((Real.pi / 32) / C))
  have hR : 0 < R := by
    dsimp only [R]
    exact lt_min (by norm_num) (lt_min (div_pos (by norm_num) hC)
      (div_pos (div_pos Real.pi_pos (by norm_num)) hC))
  have hR₄ : R ≤ 1 / 4 := min_le_left _ _
  refine ⟨R, C, hR, hR₄, hC, ?_⟩
  intro s hs q hq
  have hq₄ := hq.trans hR₄
  have hq₂ : ‖q‖ ^ 2 ≤ ‖q‖ := by
    simpa only [pow_two, mul_one] using
      mul_le_mul_of_nonneg_left (hq₄.trans (by norm_num : (1 : ℝ) / 4 ≤ 1)) (norm_nonneg q)
  have hsmall : C * ‖q‖ ^ 2 ≤ 1 / 128 := by
    rw [mul_comm]
    apply (le_div_iff₀ hC).mp
    exact hq₂.trans (hq.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hangle : C * ‖q‖ ^ 2 ≤ Real.pi / 32 := by
    rw [mul_comm]
    apply (le_div_iff₀ hC).mp
    exact hq₂.trans (hq.trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨hd, hd₁, he, hslit, hlog⟩ :=
    poleH_local_bounds hs hC hq₄ hsmall (hD s hs q hq₄).1 (hD s hs q hq₄).2
  exact ⟨hd, le_min (hd₁.trans (by linarith only [hsmall])) hd₁, he, hslit,
    hlog.trans (by linarith only [hangle])⟩

/-- The principal logarithm recovers the pole equation from the normalized inverse
equation when the logarithmic correction is small. The preimage lies in the pole sector. -/
theorem poleH_preimage_cpow {s : ℝ} {w q : ℂ} (hs : s ∈ Icc (0 : ℝ) (1 / 16))
    (hw : 0 < w.re) (hA : poleA s q ∈ Complex.slitPlane)
    (hlog : ‖Complex.log (poleA s q) / ((1 - 2 * s : ℝ) : ℂ)‖ ≤ Real.pi / 8)
    (he : poleH s q = polePower s w) :
    q ≠ 0 ∧ |q.arg| < 3 * Real.pi / 4 ∧
      q ^ ((1 - 2 * s : ℝ) : ℂ) * poleA s q = ((1 - 2 * s : ℝ) : ℂ) * w := by
  let a : ℂ := ((1 - 2 * s : ℝ) : ℂ)
  let L := Complex.log (polePower s w)
  let E := Complex.log (poleA s q) / a
  have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr (poleH_scale_pos hs).ne'
  have hp := Complex.slitPlane_ne_zero (pole_power_mem_slitPlane hs hw)
  have hq : q = Complex.exp (L - E) := by
    have hprod := congrArg (fun z => z * Complex.exp (-E)) he
    change q * Complex.exp E * Complex.exp (-E) = polePower s w * Complex.exp (-E) at hprod
    rw [mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one] at hprod
    rw [hprod, Complex.exp_sub, show Complex.exp L = polePower s w from Complex.exp_log hp,
      Complex.exp_neg, div_eq_mul_inv]
  have hq₀ : q ≠ 0 := hq ▸ Complex.exp_ne_zero _
  have hL : |L.im| < 4 * Real.pi / 7 := by
    simpa only [L, Complex.log_im] using abs_arg_pole_power_lt hs hw
  have hE : |E.im| ≤ Real.pi / 8 := (Complex.abs_im_le_norm E).trans hlog
  have hsector : |(L - E).im| < 3 * Real.pi / 4 := by
    rw [Complex.sub_im]
    have h := abs_sub_le (L.im - E.im) L.im 0
    simp only [sub_zero, sub_sub_cancel_left, abs_neg] at h
    linarith only [h, hL, hE, Real.pi_pos]
  have hbranch := abs_lt.mp (hsector.trans (show 3 * Real.pi / 4 < Real.pi by
    linarith only [Real.pi_pos]))
  have hqlog : Complex.log q = L - E := by rw [hq, Complex.log_exp hbranch.1 hbranch.2.le]
  refine ⟨hq₀, ?_, ?_⟩
  · rw [← Complex.log_im, hqlog]
    exact hsector
  · change q ^ a * poleA s q = a * w
    have hcancel : E * a = Complex.log (poleA s q) := by
      exact div_mul_cancel₀ _ ha
    rw [Complex.cpow_def_of_ne_zero hq₀, hqlog, sub_mul, hcancel, Complex.exp_sub,
      Complex.exp_log (Complex.slitPlane_ne_zero hA), div_mul_cancel₀ _
        (Complex.slitPlane_ne_zero hA), ← Complex.cpow_def_of_ne_zero hp]
    exact pole_power_cpow hs hw

/-- The normalized pole coordinates have holomorphic inverses on a common target disk.
The inverse has its reciprocal derivative and a cubic displacement estimate. -/
theorem exists_analyticOnNhd_poleH_inverse :
    ∃ R C : ℝ, 0 < R ∧ R ≤ 1 / 4 ∧ 0 < C ∧
      ∀ s ∈ Icc (0 : ℝ) (1 / 16),
        (∀ z : ℂ, ‖z‖ ≤ R → DifferentiableAt ℂ (poleH s) z ∧
          ‖deriv (poleH s) z - 1‖ ≤ 1 / 4) ∧
        ∃ g : ℂ → ℂ,
        AnalyticOnNhd ℂ g (ball 0 ((1 - 1 / 4) * R)) ∧
        ∀ v ∈ ball (0 : ℂ) ((1 - 1 / 4) * R),
          ‖g v‖ < R ∧ poleH s (g v) = v ∧
          HasDerivAt g (deriv (poleH s) (g v))⁻¹ v ∧
          ‖g v‖ ≤ 2 * ‖v‖ ∧ ‖g v - v‖ ≤ C * ‖v‖ ^ 3 ∧
          poleA s (g v) ∈ Complex.slitPlane ∧
          ‖Complex.log (poleA s (g v)) / ((1 - 2 * s : ℝ) : ℂ)‖ ≤ Real.pi / 8 := by
  obtain ⟨R, C, hR, hR₄, hC, hb⟩ := exists_poleH_disk_bounds
  refine ⟨R, 64 * C, hR, hR₄, by positivity, ?_⟩
  intro s hs
  have hq {q : ℂ} (hq : q ∈ closedBall (0 : ℂ) R) : ‖q‖ ≤ R := by
    simpa only [mem_closedBall, dist_zero_right] using hq
  obtain ⟨g, hg, h⟩ := exists_analyticOnNhd_inverse_ball_of_norm_deriv_sub_one_le
    (f := poleH s) (a := 0) hR (show (1 : ℝ) / 4 < 1 by norm_num)
    (fun q hq' => (hb s hs q (hq hq')).1)
    (fun q hq' => (hb s hs q (hq hq')).2.1.trans (min_le_left _ _))
  rw [poleH_zero] at hg h
  refine ⟨fun z hz => ⟨(hb s hs z hz).1, (hb s hs z hz).2.1.trans (min_le_left _ _)⟩,
    g, hg, ?_⟩
  intro v hv
  obtain ⟨hmem, he, hd, _, hdev⟩ := h v hv
  have hgv : ‖g v‖ < R := by simpa only [mem_ball, dist_zero_right] using hmem
  have hnear : ‖g v - v‖ ≤ ‖v‖ := by
    simp only [sub_self, norm_zero, zero_add, sub_zero] at hdev
    rw [show (1 : ℝ) / 4 * (‖v‖ / (1 - 1 / 4)) = ‖v‖ / 3 by ring] at hdev
    linarith only [hdev, norm_nonneg v]
  have hsize : ‖g v‖ ≤ 2 * ‖v‖ := by
    have h := norm_add_le (g v - v) v
    rw [sub_add_cancel] at h
    linarith only [h, hnear]
  obtain ⟨_, _, hcubic, hslit, harg⟩ := hb s hs (g v) hgv.le
  refine ⟨hgv, he, hd, hsize, ?_, hslit, harg⟩
  rw [he, norm_sub_rev] at hcubic
  calc
    _ ≤ 8 * C * ‖g v‖ ^ 3 := hcubic
    _ ≤ 8 * C * (2 * ‖v‖) ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hsize _) (by positivity)
    _ = _ := by ring

/-- Uniform holomorphic solutions of the principal pole equation on a right half-disk.
Their moduli are at most twice the input modulus, and their displacement from the
principal power is cubic in the modulus of that power. The displacement from the
input also accounts for the parameter dependence of the principal power. -/
theorem exists_analyticOnNhd_pole_inverse :
    ∃ R C : ℝ, 0 < R ∧ R ≤ 1 / 4 ∧ 0 < C ∧
      ∀ s ∈ Icc (0 : ℝ) (1 / 16),
        (∀ z : ℂ, ‖z‖ ≤ R → DifferentiableAt ℂ (poleH s) z ∧
          ‖deriv (poleH s) z - 1‖ ≤ 1 / 4) ∧
        ∃ q : ℂ → ℂ,
        AnalyticOnNhd ℂ q {w : ℂ | 0 < w.re ∧ ‖w‖ < R / 2} ∧
        ∀ w : ℂ, 0 < w.re → ‖w‖ < R / 2 →
          ‖q w‖ < R ∧ poleH s (q w) = polePower s w ∧
          HasDerivAt q ((deriv (poleH s) (q w))⁻¹ *
            (polePower s w / (((1 - 2 * s : ℝ) : ℂ) * w))) w ∧
          ‖q w‖ ≤ 2 * ‖w‖ ∧ ‖q w - polePower s w‖ ≤ C * ‖polePower s w‖ ^ 3 ∧
          q w ≠ 0 ∧ |(q w).arg| < 3 * Real.pi / 4 ∧
          (q w) ^ ((1 - 2 * s : ℝ) : ℂ) * poleA s (q w) = ((1 - 2 * s : ℝ) : ℂ) * w ∧
          ‖q w - w‖ ≤ C * ‖w‖ ^ 3 + 16 * s * ‖w‖ * (1 + |Real.log ‖w‖|) := by
  obtain ⟨R, C, hR, hR₄, hC, hinv⟩ := exists_analyticOnNhd_poleH_inverse
  refine ⟨R, C, hR, hR₄, hC, ?_⟩
  intro s hs
  obtain ⟨hdisk, g, hg, hgs⟩ := hinv s hs
  have ha := poleH_scale_pos hs
  have hpow {w : ℂ} (hw : ‖w‖ < R / 2) : ‖polePower s w‖ ≤ ‖w‖ :=
    norm_pole_power_le hs (by linarith only [hw, hR₄])
  have htarget {w : ℂ} (hw : ‖w‖ < R / 2) :
      polePower s w ∈ ball (0 : ℂ) ((1 - 1 / 4) * R) := by
    rw [mem_ball, dist_zero_right]
    linarith only [hpow hw, hw, hR]
  refine ⟨hdisk, g ∘ polePower s, ?_, ?_⟩
  · intro w hw
    exact (hg _ (htarget hw.2)).comp (analyticOnNhd_pole_power ha w hw.1)
  · intro w hw hr
    obtain ⟨hmem, he, hd, hsize, hdev, hA, hlog⟩ := hgs _ (htarget hr)
    obtain ⟨hne, harg, hidentity⟩ := poleH_preimage_cpow hs hw hA hlog he
    refine ⟨hmem, he, hd.comp w (hasDerivAt_pole_power ha hw),
      hsize.trans (mul_le_mul_of_nonneg_left (hpow hr) (by norm_num)), hdev,
      hne, harg, hidentity, ?_⟩
    have hr₁ : ‖w‖ ≤ 1 := by linarith only [hr, hR₄]
    change ‖g (polePower s w) - w‖ ≤ _
    calc
      _ ≤ ‖g (polePower s w) - polePower s w‖ + ‖polePower s w - w‖ := by
        simpa only [sub_add_sub_cancel] using
          norm_add_le (g (polePower s w) - polePower s w) (polePower s w - w)
      _ ≤ _ := add_le_add
        (hdev.trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) (hpow hr) _) hC.le))
        (norm_pole_power_sub_self_le hs hw hr₁)

end NLW
