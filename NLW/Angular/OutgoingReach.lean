module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Slow normal propagation for the outgoing graph system

The time form and the slow normal symbol come from the principal part of (4.19). The resulting speed
integrates to the reach in (4.22).
-/

public section

open Set MeasureTheory
open scoped InnerProductSpace Topology

namespace NLW

section Symbol

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The quadratic time form of the outgoing system. -/
@[expose] def outgoingTimeForm (A W : ℝ) (P : E) : ℝ :=
  A * W ^ 2 + ‖P‖ ^ 2

/-- The normal principal operator after contracting with a slow normal. The argument `g` is the
lifted graph gradient and `n` is the lifted normal (`ε ∇_ω B` and `ε ∇_ω ρ` in the chart system).
The fast transport has zero contraction with this normal. -/
@[expose] noncomputable def outgoingNormalSymbol (ε dB : ℝ) (g n : E) (W : ℝ) (P : E) :
    ℝ × E :=
  (-(dB / (2 * ε ^ 2)) * ⟪g, n⟫_ℝ * W +
      dB / (2 * ε) * ⟪P, n⟫_ℝ, (dB / (2 * ε) * W) • n)

/-- For the outgoing graph, the normalized lifted gradient has a fast
profile part and an `ε`-weighted remainder. The remainder consists of
the slow profile gradient and the lifted gradient of the graph correction.
Once their combined bound times `ε` is at most one, the normal-symbol
estimate can take `K = Kfast + 1`. -/
theorem norm_outgoing_graph_gradient_le {ε Kfast Krest : ℝ} (hε : 0 ≤ ε)
    {fast rest : E} (hfast : ‖fast‖ ≤ Kfast) (hrest : ‖rest‖ ≤ Krest)
    (hsmall : ε * Krest ≤ 1) :
    ‖fast + ε • rest‖ ≤ Kfast + 1 := by
  calc
    _ ≤ ‖fast‖ + ‖ε • rest‖ := norm_add_le _ _
    _ = ‖fast‖ + ε * ‖rest‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hε]
    _ ≤ Kfast + 1 := add_le_add hfast ((mul_le_mul_of_nonneg_left hrest hε).trans hsmall)

/-- Pairing the symbol with the same state yields the normal energy flux.
The two principal cross terms contribute equally. -/
theorem outgoing_normal_symbol_pairing {ε dB : ℝ} (hε : 0 < ε)
    (q ν P : E) (W : ℝ) :
    let F := outgoingNormalSymbol ε dB (ε ^ 2 • q) (ε • ν) W P
    W * F.1 + ⟪P, F.2⟫_ℝ =
      -(dB * ε / 2) * ⟪q, ν⟫_ℝ * W ^ 2 + dB * W * ⟪P, ν⟫_ℝ := by
  dsimp only [outgoingNormalSymbol]
  simp only [real_inner_smul_left, real_inner_smul_right]
  field_simp [hε.ne']
  ring

/-- A numerical bound for the slow normal speed in the time form. The input `K` bounds `∇_ω B / ε`.
In particular the slow transport part costs `3 * K * ε / s`, while the symmetric coupling costs at
most `2 / √s`. -/
theorem abs_outgoing_normal_flux_le {ε dB s A K : ℝ}
    (hε : 0 < ε) (hs : 0 < s) (hA : s / 3 ≤ A)
    (hdB : dB ∈ Icc (1 / 2 : ℝ) 2) {q ν P : E} (hq : ‖q‖ ≤ K)
    (hν : ‖ν‖ ≤ 1) (W : ℝ) :
    let F := outgoingNormalSymbol ε dB (ε ^ 2 • q) (ε • ν) W P
    |W * F.1 + ⟪P, F.2⟫_ℝ| ≤
      (3 * K * ε / s + 2 / Real.sqrt s) * outgoingTimeForm A W P := by
  dsimp only
  rw [outgoing_normal_symbol_pairing hε q ν P W]
  have hd₀ : 0 ≤ dB := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans hdB.1
  have hK := (norm_nonneg q).trans hq
  have hνq := (abs_real_inner_le_norm q ν).trans
    ((mul_le_of_le_one_right (norm_nonneg q) hν).trans hq)
  have hνP := (abs_real_inner_le_norm P ν).trans
    (mul_le_of_le_one_right (norm_nonneg P) hν)
  have hco : dB * ε / 2 ≤ ε := by nlinarith only [mul_le_mul_of_nonneg_right hdB.2 hε.le]
  have hdiag : |-(dB * ε / 2) * ⟪q, ν⟫_ℝ * W ^ 2| ≤ ε * K * W ^ 2 := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ dB * ε / 2),
      abs_of_nonneg (sq_nonneg W)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hco hνq (abs_nonneg _) hε.le) (sq_nonneg W)
  have hcross : |dB * W * ⟪P, ν⟫_ℝ| ≤ 2 * |W| * ‖P‖ := by
    rw [abs_mul, abs_mul, abs_of_nonneg hd₀]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hdB.2 (abs_nonneg W))
      hνP (abs_nonneg _) (by positivity)
  have htime : 0 ≤ outgoingTimeForm A W P := by
    unfold outgoingTimeForm
    have : 0 ≤ A := (by positivity : 0 ≤ s / 3).trans hA
    positivity
  have hdiag' : ε * K * W ^ 2 ≤ (3 * K * ε / s) * outgoingTimeForm A W P := by
    have hAs := (div_le_iff₀ (by norm_num : (0 : ℝ) < 3)).mp hA
    rw [div_mul_eq_mul_div, le_div_iff₀ hs]
    unfold outgoingTimeForm
    nlinarith only [mul_nonneg (mul_nonneg hK hε.le) (sq_nonneg ‖P‖),
      mul_le_mul_of_nonneg_left hAs (show 0 ≤ ε * K * W ^ 2 by positivity)]
  have hcross' : 2 * |W| * ‖P‖ ≤ (2 / Real.sqrt s) * outgoingTimeForm A W P := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (Real.sqrt_pos.2 hs)]
    unfold outgoingTimeForm
    have hw : (Real.sqrt s * |W|) ^ 2 = s * W ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hs.le, sq_abs]
    have hy := sq_nonneg (Real.sqrt s * |W| - 2 * ‖P‖)
    have hz := mul_le_mul_of_nonneg_right hA (sq_nonneg W)
    nlinarith only [hw, hy, hz, sq_nonneg ‖P‖]
  calc
    _ ≤ |-(dB * ε / 2) * ⟪q, ν⟫_ℝ * W ^ 2| + |dB * W * ⟪P, ν⟫_ℝ| := abs_add_le _ _
    _ ≤ _ := by
      rw [add_mul]
      linarith only [hdiag, hdiag', hcross, hcross']

/-- Every characteristic speed of the normal symbol relative to
`diag(A, I)` obeys the same bound as its energy flux. -/
theorem abs_outgoing_normal_characteristic_speed_le {ε dB s A K speed W : ℝ}
    (hε : 0 < ε) (hs : 0 < s) (hA : s / 3 ≤ A)
    (hdB : dB ∈ Icc (1 / 2 : ℝ) 2) {q ν P : E} (hq : ‖q‖ ≤ K)
    (hν : ‖ν‖ ≤ 1) (hstate : W ≠ 0 ∨ P ≠ 0)
    (hsymbol : outgoingNormalSymbol ε dB (ε ^ 2 • q) (ε • ν) W P =
      (speed * (A * W), speed • P)) :
    |speed| ≤ 3 * K * ε / s + 2 / Real.sqrt s := by
  have hb := abs_outgoing_normal_flux_le hε hs hA hdB (P := P) hq hν W
  dsimp only at hb
  rw [hsymbol] at hb
  simp only [real_inner_smul_right, real_inner_self_eq_norm_sq] at hb
  have heq : W * (speed * (A * W)) + speed * ‖P‖ ^ 2 =
      speed * outgoingTimeForm A W P := by
    unfold outgoingTimeForm
    ring
  have hAp : 0 < A := (by positivity : 0 < s / 3).trans_le hA
  have htime : 0 < outgoingTimeForm A W P := by
    unfold outgoingTimeForm
    rcases hstate with hW | hP
    · exact add_pos_of_pos_of_nonneg (mul_pos hAp (sq_pos_of_ne_zero hW)) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hAp.le (sq_nonneg _))
        (pow_pos (norm_pos_iff.mpr hP) _)
  rw [heq, abs_mul, abs_of_pos htime] at hb
  exact le_of_mul_le_mul_right hb htime

end Symbol

/-- The speed used for the radius of a shrinking disk. -/
@[expose] noncomputable def outgoingReachSpeed (C ε s : ℝ) : ℝ :=
  C * (1 / (2 * Real.sqrt s) + ε / s)

/-- The displacement from the layer endpoint `s₀ = ε² R₀`. -/
@[expose] noncomputable def outgoingReach (C ε R₀ s : ℝ) : ℝ :=
  C * (Real.sqrt s - Real.sqrt (ε ^ 2 * R₀) + ε * Real.log (s / (ε ^ 2 * R₀)))

/-- Choosing `C ≥ 4` and `C ≥ 3K` bounds the principal flux by the speed
times the time form. Hence the moving boundary term has favorable sign. -/
theorem outgoing_boundary_flux_nonpos {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {C ε dB s A K : ℝ} (hC : 4 ≤ C) (hCK : 3 * K ≤ C)
    (hε : 0 < ε) (hs : 0 < s) (hA : s / 3 ≤ A)
    (hdB : dB ∈ Icc (1 / 2 : ℝ) 2) {q ν P : E} (hq : ‖q‖ ≤ K) (hν : ‖ν‖ ≤ 1)
    (W : ℝ) :
    let F := outgoingNormalSymbol ε dB (ε ^ 2 • q) (ε • ν) W P
    (-outgoingReachSpeed C ε s * outgoingTimeForm A W P -
      (W * F.1 + ⟪P, F.2⟫_ℝ)) ≤ 0 := by
  have hb := abs_outgoing_normal_flux_le hε hs hA hdB (P := P) hq hν W
  have hspeed : 3 * K * ε / s + 2 / Real.sqrt s ≤ outgoingReachSpeed C ε s := by
    unfold outgoingReachSpeed
    rw [mul_add]
    have h₁ := mul_le_mul_of_nonneg_right hCK (show 0 ≤ ε / s by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hC (show 0 ≤ 1 / (2 * Real.sqrt s) by positivity)
    rw [← mul_div_assoc] at h₁
    have heq : 4 * (1 / (2 * Real.sqrt s)) = 2 / Real.sqrt s := by
      field_simp [(Real.sqrt_pos.2 hs).ne']
      norm_num
    rw [heq] at h₂
    linarith only [h₁, h₂]
  have hAn : 0 ≤ A := (by positivity : 0 ≤ s / 3).trans hA
  have htime : 0 ≤ outgoingTimeForm A W P := by unfold outgoingTimeForm; positivity
  have hm := mul_le_mul_of_nonneg_right hspeed htime
  dsimp only at hb ⊢
  have hlow := (abs_le.mp (hb.trans hm)).1
  linarith only [hlow]

/-- Reach begins at zero at the layer endpoint. -/
@[simp] theorem outgoingReach_initial (C ε R₀ : ℝ) :
    outgoingReach C ε R₀ (ε ^ 2 * R₀) = 0 := by
  unfold outgoingReach
  by_cases h : ε ^ 2 * R₀ = 0
  · simp [h]
  · simp [div_self h]

/-- The radius loss has derivative equal to the selected propagation speed. -/
theorem hasDerivAt_outgoingReach {C ε R₀ s : ℝ} (hε : 0 < ε) (hR : 0 < R₀)
    (hs : 0 < s) :
    HasDerivAt (outgoingReach C ε R₀) (outgoingReachSpeed C ε s) s := by
  have hs₀ : 0 < ε ^ 2 * R₀ := by positivity
  let f : ℝ → ℝ := fun t =>
    C * (Real.sqrt t - Real.sqrt (ε ^ 2 * R₀) +
      ε * (Real.log t - Real.log (ε ^ 2 * R₀)))
  have h : HasDerivAt f (outgoingReachSpeed C ε s) s := by
    convert (((Real.hasDerivAt_sqrt hs.ne').sub_const _).add
      (((Real.hasDerivAt_log hs.ne').sub_const _).const_mul ε)).const_mul C using 1
    simp only [outgoingReachSpeed, div_eq_mul_inv]
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds hs] with t ht
  have ht₀ : 0 < t := ht
  simp only [f, outgoingReach, Real.log_div ht₀.ne' hs₀.ne']

/-- Subtracting the reach from an initial radius produces exactly the
radius derivative used in the boundary-flux inequality. -/
theorem hasDerivAt_outgoing_shrinking_radius {C ε R₀ s : ℝ} (hε : 0 < ε)
    (hR : 0 < R₀) (hs : 0 < s) (radius : ℝ) :
    HasDerivAt (fun t => radius - outgoingReach C ε R₀ t) (-outgoingReachSpeed C ε s) s :=
  (hasDerivAt_outgoingReach hε hR hs).const_sub radius

private theorem outgoingReachSpeed_intervalIntegrable {C ε a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (outgoingReachSpeed C ε) volume a b := by
  apply ContinuousOn.intervalIntegrable_of_Icc hab
  unfold outgoingReachSpeed
  refine continuousOn_const.mul ((continuousOn_const.div
    (continuousOn_const.mul Real.continuous_sqrt.continuousOn) ?_).add
      (continuousOn_const.div continuousOn_id ?_))
  · exact fun t ht => mul_ne_zero (by norm_num) (Real.sqrt_pos.2 (ha.trans_le ht.1)).ne'
  · exact fun t ht => (ha.trans_le ht.1).ne'

/-- The speed integral over the entire outgoing interval is exactly the
square-root and logarithmic reach. -/
theorem integral_outgoingReachSpeed {C ε R₀ S : ℝ} (hε : 0 < ε) (hR : 0 < R₀)
    (hS : ε ^ 2 * R₀ ≤ S) :
    (∫ s in ε ^ 2 * R₀..S, outgoingReachSpeed C ε s) = outgoingReach C ε R₀ S := by
  have hs₀ : 0 < ε ^ 2 * R₀ := by positivity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hasDerivAt_outgoingReach hε hR
      (hs₀.trans_le ((uIcc_of_le hS ▸ hs).1))) (outgoingReachSpeed_intervalIntegrable (C := C) (ε := ε) hs₀ hS),
    outgoingReach_initial, sub_zero]

/-- Any interval-integrable absolute normal speed bounded by the symbol
estimate has total displacement at most the reach. -/
theorem integral_abs_le_outgoingReach {v : ℝ → ℝ} {C ε R₀ S : ℝ}
    (hε : 0 < ε) (hR : 0 < R₀) (hS : ε ^ 2 * R₀ ≤ S)
    (hv : IntervalIntegrable (fun s => |v s|) volume (ε ^ 2 * R₀) S)
    (hbound : ∀ s ∈ Icc (ε ^ 2 * R₀) S, |v s| ≤ outgoingReachSpeed C ε s) :
    (∫ s in ε ^ 2 * R₀..S, |v s|) ≤ outgoingReach C ε R₀ S := by
  rw [← integral_outgoingReachSpeed hε hR hS]
  exact intervalIntegral.integral_mono_on hS hv
    (outgoingReachSpeed_intervalIntegrable (by positivity) hS) hbound

/-- A chart path whose derivative is dominated by the propagation speed has
endpoint distance at most the reach. -/
theorem dist_le_outgoingReach {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {y v : ℝ → E} {C ε R₀ S : ℝ}
    (hε : 0 < ε) (hR : 0 < R₀) (hS : ε ^ 2 * R₀ ≤ S)
    (hy : ∀ t ∈ Icc (ε ^ 2 * R₀) S, HasDerivAt y (v t) t)
    (hv : IntervalIntegrable v volume (ε ^ 2 * R₀) S)
    (hbound : ∀ t ∈ Icc (ε ^ 2 * R₀) S, ‖v t‖ ≤ outgoingReachSpeed C ε t) :
    dist (y S) (y (ε ^ 2 * R₀)) ≤ outgoingReach C ε R₀ S := by
  rw [dist_eq_norm_sub, ← intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hy t (uIcc_of_le hS ▸ ht)) hv, ← integral_outgoingReachSpeed hε hR hS]
  exact (intervalIntegral.norm_integral_le_integral_norm hS).trans
    (intervalIntegral.integral_mono_on hS hv.norm
      (outgoingReachSpeed_intervalIntegrable (by positivity) hS) hbound)

/-- The reach is nonnegative everywhere on the outgoing interval. -/
theorem outgoingReach_nonneg {C ε R₀ s : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    (hR : 0 < R₀) (hs : ε ^ 2 * R₀ ≤ s) : 0 ≤ outgoingReach C ε R₀ s := by
  rw [← integral_outgoingReachSpeed hε hR hs]
  exact intervalIntegral.integral_nonneg hs fun t ht => by
    have ht₀ : 0 < t := (show 0 < ε ^ 2 * R₀ by positivity).trans_le ht.1
    unfold outgoingReachSpeed
    positivity

/-- A uniform upper bound retaining the dependence on the starting scale
`R₀`. Use `log x ≤ 2 (√x - 1)` on the logarithmic part of the reach. -/
theorem outgoingReach_le_sqrt_mul {C ε R₀ s : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    (hR : 0 < R₀) (hs : ε ^ 2 * R₀ ≤ s) :
    outgoingReach C ε R₀ s ≤
      C * (Real.sqrt s - ε * Real.sqrt R₀) * (1 + 2 / Real.sqrt R₀) := by
  have hstart : 0 < ε ^ 2 * R₀ := by positivity
  have hs₀ := hstart.trans_le hs
  have hroot := Real.sqrt_pos.2 hR
  have hsqrt : Real.sqrt (ε ^ 2 * R₀) = ε * Real.sqrt R₀ := by
    rw [Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε.le]
  have hratio : ε * Real.sqrt (s / (ε ^ 2 * R₀)) = Real.sqrt s / Real.sqrt R₀ := by
    rw [Real.sqrt_div hs₀.le, hsqrt]
    field_simp [hε.ne', hroot.ne']
  have hlog := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (div_pos hs₀ hstart))
  rw [Real.log_sqrt (div_nonneg hs₀.le hstart.le)] at hlog
  have hm := mul_le_mul_of_nonneg_left hlog hε.le
  have hsmall : ε * Real.log (s / (ε ^ 2 * R₀)) ≤
      2 * (Real.sqrt s / Real.sqrt R₀ - ε) := by
    linarith only [hm, hratio]
  unfold outgoingReach
  rw [hsqrt]
  calc
    _ ≤ C * (Real.sqrt s - ε * Real.sqrt R₀ +
        2 * (Real.sqrt s / Real.sqrt R₀ - ε)) :=
      mul_le_mul_of_nonneg_left (add_le_add_right hsmall _) hC
    _ = _ := by field_simp [hroot.ne']

/-- On the paper's time interval one can take the numerical total displacement constant to be `4C`,
uniformly for `R₀ ≥ 1`. -/
theorem outgoingReach_le_four_mul {C ε R₀ s : ℝ} (hC : 0 ≤ C) (hε : 0 < ε)
    (hR : 1 ≤ R₀) (hs : ε ^ 2 * R₀ ≤ s) (hsmax : s ≤ 3 / 2) :
    outgoingReach C ε R₀ s ≤ 4 * C := by
  have hR₀ : 0 < R₀ := zero_lt_one.trans_le hR
  have hr : 1 ≤ Real.sqrt R₀ := Real.one_le_sqrt.mpr hR
  have hsqrt : Real.sqrt s ≤ 4 / 3 := by
    apply (Real.sqrt_le_iff).2
    exact ⟨by norm_num, hsmax.trans (by norm_num)⟩
  have hfactor : 1 + 2 / Real.sqrt R₀ ≤ 3 := by
    have h := (div_le_iff₀ (Real.sqrt_pos.2 hR₀)).2
      (show 2 ≤ 2 * Real.sqrt R₀ by linarith only [hr])
    linarith only [h]
  have hnonneg : 0 ≤ 1 + 2 / Real.sqrt R₀ := by positivity
  have hbase : Real.sqrt s - ε * Real.sqrt R₀ ≤ 4 / 3 :=
    (sub_le_self _ (by positivity)).trans hsqrt
  calc
    _ ≤ C * (Real.sqrt s - ε * Real.sqrt R₀) * (1 + 2 / Real.sqrt R₀) :=
      outgoingReach_le_sqrt_mul hC hε hR₀ hs
    _ ≤ C * (4 / 3) * 3 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hbase hC) hfactor hnonneg (by positivity)
    _ = _ := by ring

/-- The extended layer interval `[rmin, R₀ + 1]` overlaps the outgoing
interval in `[ε² R₀, min S (ε² (R₀ + 1))]` in physical time. -/
theorem outgoing_layer_overlap {ε R₀ rmin S : ℝ} (hε : 0 < ε) (hrmin : rmin ≤ R₀) :
    {s | s / ε ^ 2 ∈ Icc rmin (R₀ + 1)} ∩ Icc (ε ^ 2 * R₀) S =
      Icc (ε ^ 2 * R₀) (min S (ε ^ 2 * (R₀ + 1))) := by
  have he : 0 < ε ^ 2 := by positivity
  ext s
  simp only [mem_inter_iff, mem_ofPred_eq, mem_Icc, le_min_iff]
  constructor
  · rintro ⟨⟨_, hright⟩, hleft, hS⟩
    exact ⟨hleft, hS, by simpa only [mul_comm] using (div_le_iff₀ he).mp hright⟩
  · rintro ⟨hleft, hS, hright⟩
    refine ⟨⟨hrmin.trans ((le_div_iff₀ he).2 ?_), (div_le_iff₀ he).2 ?_⟩, hleft, hS⟩
    · simpa only [mul_comm] using hleft
    · simpa only [mul_comm] using hright

/-- The full one-unit overlap in the layer variable has physical width
`ε²`, and the radius lost there is of order `ε / √R₀ + ε / R₀` with an
explicit constant. The same bound applies to a truncated overlap. -/
theorem outgoingReach_le_on_layer_overlap {C ε R₀ s : ℝ} (hC : 0 ≤ C)
    (hε : 0 < ε) (hR : 0 < R₀)
    (hs : s ∈ Icc (ε ^ 2 * R₀) (ε ^ 2 * (R₀ + 1))) :
    s - ε ^ 2 * R₀ ≤ ε ^ 2 ∧
      outgoingReach C ε R₀ s ≤ C * ε * (1 / (2 * Real.sqrt R₀) + 1 / R₀) := by
  have hwidth : s - ε ^ 2 * R₀ ≤ ε ^ 2 := by linarith only [hs.2]
  refine ⟨hwidth, ?_⟩
  have hstart : 0 < ε ^ 2 * R₀ := by positivity
  have hi := outgoingReachSpeed_intervalIntegrable (C := C) (ε := ε) hstart hs.1
  have hnonneg : 0 ≤ outgoingReachSpeed C ε (ε ^ 2 * R₀) := by
    unfold outgoingReachSpeed
    positivity
  calc
    _ = ∫ t in ε ^ 2 * R₀..s, outgoingReachSpeed C ε t :=
      (integral_outgoingReachSpeed hε hR hs.1).symm
    _ ≤ ∫ _ in ε ^ 2 * R₀..s, outgoingReachSpeed C ε (ε ^ 2 * R₀) := by
      apply intervalIntegral.integral_mono_on hs.1 hi intervalIntegrable_const
      intro t ht
      unfold outgoingReachSpeed
      apply mul_le_mul_of_nonneg_left _ hC
      exact add_le_add
        (div_le_div_of_nonneg_left zero_le_one (by positivity)
          (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht.1) (by norm_num)))
        (div_le_div_of_nonneg_left hε.le hstart ht.1)
    _ = (s - ε ^ 2 * R₀) * outgoingReachSpeed C ε (ε ^ 2 * R₀) := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ ε ^ 2 * outgoingReachSpeed C ε (ε ^ 2 * R₀) :=
      mul_le_mul_of_nonneg_right hwidth hnonneg
    _ = _ := by
      rw [outgoingReachSpeed, Real.sqrt_mul (sq_nonneg ε), Real.sqrt_sq hε.le]
      field_simp [hε.ne', hR.ne', (Real.sqrt_pos.2 hR).ne']

/-- The shrinking comparison disk retains radius larger than `D + d`
when the initial margin `D - d` exceeds the total displacement. -/
theorem outgoing_comparison_radius_gt {C ε R₀ s D d : ℝ} (hC : 0 ≤ C)
    (hε : 0 < ε) (hR : 1 ≤ R₀) (hs : ε ^ 2 * R₀ ≤ s) (hsmax : s ≤ 3 / 2)
    (hmargin : d + 4 * C < D) :
    D + d < 2 * D - outgoingReach C ε R₀ s := by
  linarith only [hmargin, outgoingReach_le_four_mul hC hε hR hs hsmax]

/-- An explicit smallness condition on `ε` ensures that the chart scale `D = ε ^ (-1/256)`, which is
`d₁` in the paper, exceeds any prescribed positive margin. -/
theorem le_outgoing_chart_scale {ε L : ℝ} (hε : 0 < ε) (hL : 0 < L)
    (hsmall : ε ≤ (L ^ (256 : ℕ))⁻¹) : L ≤ ε ^ (-(1 : ℝ) / 256) := by
  have heq : L ^ (-(256 : ℝ)) = (L ^ (256 : ℕ))⁻¹ := by
    rw [Real.rpow_neg hL.le, Real.rpow_ofNat]
  rw [← heq] at hsmall
  calc
    L = (L ^ (-(256 : ℝ))) ^ (-(1 : ℝ) / 256) := by
      rw [← Real.rpow_mul hL.le]
      norm_num
    _ ≤ _ := Real.rpow_le_rpow_of_nonpos hε hsmall (by norm_num)

/-- Points within one reach of the initial radius-`3D` disk lie in the
closed radius-`4D` disk. This enlarged disk lies strictly inside the
radius-`6D` chart, leaving room for the chart cutoffs. -/
theorem outgoing_enlarged_disk_subset {X : Type*} [PseudoMetricSpace X]
    {C ε R₀ s D : ℝ} (hC : 0 ≤ C) (hε : 0 < ε) (hR : 1 ≤ R₀)
    (hs : ε ^ 2 * R₀ ≤ s) (hsmax : s ≤ 3 / 2) (hD : 0 < D) (hmargin : 4 * C ≤ D)
    (o : X) :
    (⋃ x ∈ Metric.closedBall o (3 * D), Metric.closedBall x (outgoingReach C ε R₀ s)) ⊆
      Metric.closedBall o (4 * D) ∧ Metric.closedBall o (4 * D) ⊆ Metric.ball o (6 * D) ∧
      Bornology.IsBounded (Metric.closedBall o (4 * D)) := by
  refine ⟨?_, Metric.closedBall_subset_ball (by linarith only [hD]),
    Metric.isBounded_closedBall⟩
  intro z hz
  simp only [mem_iUnion, Metric.mem_closedBall] at hz
  obtain ⟨x, hx, hzx⟩ := hz
  apply Metric.mem_closedBall.2
  linarith only [dist_triangle z x o, hx, hzx,
    outgoingReach_le_four_mul hC hε hR hs hsmax, hmargin]

end NLW
