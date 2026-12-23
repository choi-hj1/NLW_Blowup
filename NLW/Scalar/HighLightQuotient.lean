module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Fixed-sign light-ray magnitude

Here `T` is the remaining physical time. The outer graph gives
`a + log T = -α * G - log (1 + r / T)`, and the hyperbolic graph gives
`a + log T = log (cosh ξ) - g`. We use the resulting bounds on `T * exp a`
together with the timelike derivative bounds in the physical null covector formula.
-/

public section

open scoped InnerProductSpace

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The quotient of the null derivative by the Minkowski square of the phase gradient. -/
@[expose] noncomputable def highLightQuotient (b : ℝ) (e g : E) : ℝ :=
  |b - ⟪e, g⟫_ℝ| / (b ^ 2 - ‖g‖ ^ 2)

/-- The magnitude given by a constant physical null covector of size `N`. -/
@[expose] noncomputable def highLightMagnitude (δ a N b : ℝ) (e g : E) : ℝ :=
  Real.exp (-δ * a) * N * highLightQuotient b e g

/-- The null quotient lies between the reciprocals of the two extremal null derivatives. -/
theorem high_light_quotient_reciprocal_bounds {b : ℝ} {e g : E}
    (he : ‖e‖ = 1) (hb : ‖g‖ < b) :
    1 / (b + ‖g‖) ≤ highLightQuotient b e g ∧
      highLightQuotient b e g ≤ 1 / (b - ‖g‖) := by
  have hinner : |⟪e, g⟫_ℝ| ≤ ‖g‖ := by
    simpa only [he, one_mul] using abs_real_inner_le_norm e g
  obtain ⟨hlo, hhi⟩ := abs_le.mp hinner
  have hminus : 0 < b - ‖g‖ := sub_pos.mpr hb
  have hplus : 0 < b + ‖g‖ := by linarith only [hb, norm_nonneg g]
  have hnlo := sub_le_sub_left hhi b
  have hnhi : b - ⟪e, g⟫_ℝ ≤ b + ‖g‖ := by linarith only [hlo]
  have hfactor : b ^ 2 - ‖g‖ ^ 2 = (b - ‖g‖) * (b + ‖g‖) := by ring
  have hden : 0 < (b - ‖g‖) * (b + ‖g‖) := mul_pos hminus hplus
  rw [highLightQuotient, abs_of_pos (hminus.trans_le hnlo), hfactor]
  constructor
  · apply (div_le_div_iff₀ hplus hden).mpr
    rw [one_mul]
    exact mul_le_mul_of_nonneg_right hnlo hplus.le
  · apply (div_le_div_iff₀ hden hminus).mpr
    rw [one_mul, mul_comm (b - ‖g‖)]
    exact mul_le_mul_of_nonneg_right hnhi hminus.le

/-- Multiplying the extremal null derivatives by the remaining time gives bounds for the
quotient in units of that time. -/
theorem high_light_quotient_time_bounds {T b c C : ℝ} {e g : E}
    (he : ‖e‖ = 1) (hT : 0 < T) (hc : 0 < c)
    (hminus : c ≤ T * (b - ‖g‖)) (hplus : T * (b + ‖g‖) ≤ C) :
    T / C ≤ highLightQuotient b e g ∧ highLightQuotient b e g ≤ T / c := by
  have hb : ‖g‖ < b :=
    sub_pos.mp (pos_of_mul_pos_right (hc.trans_le hminus) hT.le)
  have hbplus : 0 < b + ‖g‖ := by linarith only [hb, norm_nonneg g]
  have hC : 0 < C := (mul_pos hT hbplus).trans_le hplus
  obtain ⟨hlo, hhi⟩ := high_light_quotient_reciprocal_bounds he hb
  constructor
  · refine le_trans ((div_le_div_iff₀ hC hbplus).mpr ?_) hlo
    rwa [one_mul]
  · refine hhi.trans ((div_le_div_iff₀ (sub_pos.mpr hb) hc).mpr ?_)
    rwa [one_mul]

/-- The physical magnitude is bounded above and below by explicit multiples of
`exp (-δ * a) * N * T`. -/
theorem high_light_magnitude_time_bounds {T b c C δ a N : ℝ} {e g : E}
    (he : ‖e‖ = 1) (hT : 0 < T) (hc : 0 < c) (hN : 0 ≤ N)
    (hminus : c ≤ T * (b - ‖g‖)) (hplus : T * (b + ‖g‖) ≤ C) :
    Real.exp (-δ * a) * N * (T / C) ≤ highLightMagnitude δ a N b e g ∧
      highLightMagnitude δ a N b e g ≤ Real.exp (-δ * a) * N * (T / c) := by
  obtain ⟨hlo, hhi⟩ := high_light_quotient_time_bounds he hT hc hminus hplus
  have hscale := mul_nonneg (Real.exp_pos (-δ * a)).le hN
  exact ⟨mul_le_mul_of_nonneg_left hlo hscale, mul_le_mul_of_nonneg_left hhi hscale⟩

/-- In the orientation in which the phase decreases at unit speed, the fixed physical null
covector gives a log magnitude increment with uniform error at most `2 * log (C / c)`.
The interval may be traversed in either direction. -/
theorem abs_log_ratio_sub_of_high_light_magnitude
    {a T b l : ℝ → ℝ} {g : ℝ → E} {e : E} {s t δ N c C : ℝ}
    (he : ‖e‖ = 1) (hc : 0 < c) (hN : 0 < N)
    (hminus : ∀ x ∈ Set.uIcc s t, c ≤ T x * (b x - ‖g x‖))
    (hplus : ∀ x ∈ Set.uIcc s t, T x * (b x + ‖g x‖) ≤ C)
    (hgraph : ∀ x ∈ Set.uIcc s t, c ≤ T x * Real.exp (a x) ∧ T x * Real.exp (a x) ≤ C)
    (hl : ∀ x ∈ Set.uIcc s t, l x = highLightMagnitude δ (a x) N (b x) e (g x))
    (hdrop : a s - a t = |t - s|) :
    abs (Real.log (l t / l s) - (1 + δ) * |t - s|) ≤ 2 * Real.log (C / c) := by
  have hC : 0 < C := hc.trans_le
    ((hgraph s Set.left_mem_uIcc).1.trans (hgraph s Set.left_mem_uIcc).2)
  let q (x : ℝ) := highLightQuotient (b x) e (g x)
  have hq (x : ℝ) (hx : x ∈ Set.uIcc s t) :
      c / C ≤ q x * Real.exp (a x) ∧ q x * Real.exp (a x) ≤ C / c := by
    obtain ⟨hlo, hhi⟩ := hgraph x hx
    have hexp := Real.exp_pos (a x)
    have hT := pos_of_mul_pos_left (hc.trans_le hlo) hexp.le
    obtain ⟨hqlo, hqhi⟩ := high_light_quotient_time_bounds he hT hc (hminus x hx) (hplus x hx)
    change c / C ≤ highLightQuotient (b x) e (g x) * Real.exp (a x) ∧
      highLightQuotient (b x) e (g x) * Real.exp (a x) ≤ C / c
    constructor
    · calc
        c / C ≤ (T x * Real.exp (a x)) / C := div_le_div_of_nonneg_right hlo hC.le
        _ = T x / C * Real.exp (a x) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hqlo hexp.le
    · calc
        _ ≤ T x / c * Real.exp (a x) := mul_le_mul_of_nonneg_right hqhi hexp.le
        _ = (T x * Real.exp (a x)) / c := by ring
        _ ≤ C / c := div_le_div_of_nonneg_right hhi hc.le
  have hqpos (x : ℝ) (hx : x ∈ Set.uIcc s t) : 0 < q x :=
    pos_of_mul_pos_left ((div_pos hc hC).trans_le (hq x hx).1) (Real.exp_pos (a x)).le
  have hlpos (x : ℝ) (hx : x ∈ Set.uIcc s t) : 0 < l x := by
    rw [hl x hx, highLightMagnitude]
    exact mul_pos (mul_pos (Real.exp_pos _) hN) (hqpos x hx)
  have hlog (x : ℝ) (hx : x ∈ Set.uIcc s t) :
      Real.log (l x) = -(1 + δ) * a x + Real.log N + Real.log (q x * Real.exp (a x)) := by
    rw [hl x hx, highLightMagnitude]
    change Real.log (Real.exp (-δ * a x) * N * q x) = _
    rw [Real.log_mul (mul_pos (Real.exp_pos _) hN).ne' (hqpos x hx).ne',
      Real.log_mul (Real.exp_ne_zero _) hN.ne', Real.log_exp,
      Real.log_mul (hqpos x hx).ne' (Real.exp_ne_zero _), Real.log_exp]
    ring
  have hlog_bounds (x : ℝ) (hx : x ∈ Set.uIcc s t) :
      -Real.log (C / c) ≤ Real.log (q x * Real.exp (a x)) ∧
        Real.log (q x * Real.exp (a x)) ≤ Real.log (C / c) := by
    have hpos := mul_pos (hqpos x hx) (Real.exp_pos (a x))
    obtain ⟨hlo, hhi⟩ := hq x hx
    have hlo' := (Real.log_le_log_iff (div_pos hc hC) hpos).mpr hlo
    rw [Real.log_div hc.ne' hC.ne'] at hlo'
    exact ⟨by rw [Real.log_div hC.ne' hc.ne']; linarith only [hlo'],
      (Real.log_le_log_iff hpos (div_pos hC hc)).mpr hhi⟩
  have hs := Set.left_mem_uIcc (a := s) (b := t)
  have ht := Set.right_mem_uIcc (a := s) (b := t)
  have ⟨hslo, hshi⟩ := hlog_bounds s hs
  have ⟨htlo, hthi⟩ := hlog_bounds t ht
  rw [Real.log_div (hlpos t ht).ne' (hlpos s hs).ne', hlog t ht, hlog s hs, ← hdrop]
  have hcancel :
      (-(1 + δ) * a t + Real.log N + Real.log (q t * Real.exp (a t))) -
        (-(1 + δ) * a s + Real.log N + Real.log (q s * Real.exp (a s))) -
          (1 + δ) * (a s - a t) =
        Real.log (q t * Real.exp (a t)) - Real.log (q s * Real.exp (a s)) := by ring
  rw [hcancel, abs_le]
  constructor
  · linarith only [htlo, hshi]
  · linarith only [hthi, hslo]

end NLW

end
