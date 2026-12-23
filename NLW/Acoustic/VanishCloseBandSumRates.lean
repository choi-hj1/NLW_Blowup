module

public import NLW.Acoustic.VanishCloseBandSumCoefficients

import all NLW.Acoustic.GraphJoinFailureSequence
import all NLW.Acoustic.GraphJoinSignedComposition
import all NLW.Acoustic.GraphJoinSignedDiagonalBalance
import all NLW.Acoustic.GraphJoinSignedMixedSynthesis
import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.LogFaceLowFrequency
import all NLW.Acoustic.VanishCloseTransportBand
import all NLW.Acoustic.VanishCloseTransportForcing
import all NLW.Scalar.HighCrossEvolution
import all NLW.Scalar.HighSignMass
import all NLW.Scalar.PositiveWeakSliceTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two equations of the state of the failure sequence

Lemma 8.8: the state `𝐰` has the displacement `𝐰₁ = Op(λ_b) Π₁ w` and the velocity `𝐰₂ = Π₁ D w` as
components (up to the radian dilation of `graphJoinRadianState`), where `Π₁` is the high cutoff, and
`𝐰₁' = λ_b 𝐰₂ - i 𝐛·ξ 𝐰₁ + Λ₁`, `𝐰₂' = -(λ_b + 𝒱 / (h² λ_b)) 𝐰₁ - i 𝐛·ξ 𝐰₂ + Λ₂`, where `λ_b` is the
root of the metric in unscaled covectors. The forcing `Λ`, which contains the last two terms of
(8.18), is bounded in `L²`.

* `GraphJoinFailureSequence.bandSumState`, `GraphJoinFailureSequence.bandSumRate`: the two fields
  and their rates.
* `GraphJoinFailureSequence.VanishCloseBandSumCoefficients.exists_state_rate`: the equations, at
  every time and almost every frequency.
* `GraphJoinFailureSequence.VanishCloseBandSumCoefficients.exists_forcing_bound`: the bound of the
  forcing for the late members.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ComplexConjugate SchwartzMap Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "νs" => highSignedShiftMeasure
local notation "Slice" => ℝ → Space → Space → ℂ

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)

/-- The state of the extracted member: the displacement and the velocity. -/
@[expose] def bandSumState (m : ℕ) : Fin 2 → FT → ℂ :=
  ![S.bandMode m true + S.bandMode m false,
    Complex.I • (S.bandMode m true - S.bandMode m false)]

/-- The amplitude of the metric root, `inv = false`, or of its reciprocal, `inv = true`. -/
@[expose] def bandSumRootAmp (m : ℕ) (inv : Bool) : Slice :=
  fun t ↦ graphJoinMetricSignedAmplitude (fun i j y ↦ S.metric (S.σ m) i j (t, y)) inv

/-- The amplitude of the drift. -/
@[expose] def bandSumDriftAmp (m : ℕ) : Slice :=
  graphJoinCommonDriftAmplitude (fun i p ↦ S.drift (S.σ m) (levelPhysicalCoordinates p) i)

/-- The amplitude of the rapid potential. -/
@[expose] def bandSumRapidAmp (m : ℕ) : Slice :=
  fun t ↦ graphJoinRapidReciprocalAmplitude (fun i j y ↦ S.metric (S.σ m) i j (t, y))
    (S.bandScale m t) (S.rapidPotential (S.σ m) t)

/-- The forcing of the two equations of the state. -/
@[expose] def bandSumForcing (m : ℕ) (b₁ : ℝ → Fin 3 → Fin 3 → 𝓢(Space, ℂ)) : Fin 2 → FT → ℂ :=
  ![S.bandLower m b₁ true + S.bandLower m b₁ false,
    Complex.I • (S.bandLower m b₁ true - S.bandLower m b₁ false)]

/-- The principal part of the two equations of the state, without the drift. The metric root acts on
the two signed modes, whose combinations are the components of the state. -/
@[expose] def bandSumPrincipal (m : ℕ) : Fin 2 → FT → ℂ :=
  let G (plus : Bool) := graphJoinPhysicalApplyRow (S.bandSumRootAmp m false) (S.bandMode m plus)
  ![Complex.I • (G true - G false), -(G true + G false) -
    (2 : ℂ) • graphJoinPhysicalApplyRow (S.bandSumRapidAmp m) (S.bandSumState m 0)]

/-- The drift acting on the two components of the state, through the signed modes. -/
@[expose] def bandSumDrift (m : ℕ) : Fin 2 → FT → ℂ :=
  let E (plus : Bool) := graphJoinPhysicalApplyRow (S.bandSumDriftAmp m) (S.bandMode m plus)
  ![E true + E false, Complex.I • (E true - E false)]

/-- The right-hand sides of the two equations of the state. -/
@[expose] def bandSumRate (m : ℕ) (b₁ : ℝ → Fin 3 → Fin 3 → 𝓢(Space, ℂ)) (i : Fin 2) : FT → ℂ :=
  S.bandSumPrincipal m i - Complex.I • S.bandSumDrift m i + S.bandSumForcing m b₁ i

/-- The state is the radian state used in the extraction of the limit measures. -/
theorem bandSumState_eq_radianState (m : ℕ) :
    let l := S.σ m
    let U := graphJoinRadianState (g (S.h l) (S.s l)) (F (S.h l)) δ (S.k l) (S.v l)
    S.bandSumState m = ![U.1, U.2] := by
  intro l U
  have h₀ : S.bandMode m true + S.bandMode m false = U.1 := by
    funext p
    simp only [Pi.add_apply, S.bandMode_eq_radianState m, Bool.false_eq_true, ite_false, ite_true]
    change highSignPlus (U.1 p) (U.2 p) + highSignMinus (U.1 p) (U.2 p) = U.1 p
    simp only [highSignPlus, highSignMinus, smul_eq_mul]
    ring
  have h₁ : Complex.I • (S.bandMode m true - S.bandMode m false) = U.2 := by
    funext p
    simp only [Pi.smul_apply, Pi.sub_apply, S.bandMode_eq_radianState m, Bool.false_eq_true,
      ite_false, ite_true]
    change Complex.I * (highSignPlus (U.1 p) (U.2 p) - highSignMinus (U.1 p) (U.2 p)) = U.2 p
    simp only [highSignPlus, highSignMinus, smul_eq_mul]
    linear_combination -(U.2 p) * Complex.I_mul_I
  rw [bandSumState, h₀, h₁]

/-- The rate of a signed mode, with the rows as functions of time and frequency. -/
private theorem signed_rate_eq (m : ℕ) (b₁ : ℝ → Fin 3 → Fin 3 → 𝓢(Space, ℂ)) (plus : Bool)
    (t : ℝ) (x : Space) :
    highCrossRadianRate νs (S.bandSumRootAmp m false t) (S.bandSumDriftAmp m t)
        (S.bandSumRapidAmp m t) plus (fun y ↦ S.bandMode m plus (t, y))
        (fun y ↦ S.bandMode m (!plus) (t, y)) (fun y ↦ S.bandLower m b₁ plus (t, y)) x =
      (if plus then Complex.I else -Complex.I) *
        (graphJoinPhysicalApplyRow (S.bandSumRootAmp m false) (S.bandMode m plus) (t, x) +
          graphJoinPhysicalApplyRow (S.bandSumRapidAmp m) (S.bandSumState m 0) (t, x)) -
        Complex.I * graphJoinPhysicalApplyRow (S.bandSumDriftAmp m) (S.bandMode m plus) (t, x) +
          S.bandLower m b₁ plus (t, x) := by
  have h : (fun y ↦ S.bandMode m plus (t, y) + S.bandMode m (!plus) (t, y)) =
      fun y ↦ S.bandSumState m 0 (t, y) := by
    funext y
    cases plus
    · exact add_comm _ _
    · rfl
  unfold highCrossRadianRate
  rw [h]
  rfl

namespace VanishCloseBandSumCoefficients

variable {S} {K : Set Space} {D κ K₀ : ℝ} (hS : S.VanishCloseBandSumCoefficients K D κ K₀)

include hS

/-- The amplitudes of the metric root, the drift and the rapid potential are bounded by the bracket
on a time slab `t < T`, at a fixed scale. -/
theorem exists_slab_growth (m : ℕ) (T : ℝ) : ∃ C ≥ (0 : ℝ), ∀ t < T, ∀ z ξ,
    ‖S.bandSumRootAmp m false t z ξ‖ ≤ C * J ξ ∧ ‖S.bandSumDriftAmp m t z ξ‖ ≤ C * J ξ ∧
      ‖S.bandSumRapidAmp m t z ξ‖ ≤ C * J ξ := by
  obtain ⟨A, hA, hW⟩ := hS.exists_generator_bounds
  have hK₀ := (hS.energy _ (S.mem (S.σ m)).1).nonneg
  let e := S.k (S.σ m) * Real.exp (-δ * T)
  have he : 0 < e := mul_pos (S.k_pos _) (Real.exp_pos _)
  refine ⟨max A (K₀ / (2 * e ^ 2) * A), hA.trans (le_max_left _ _), fun t ht z ξ ↦ ?_⟩
  obtain ⟨⟨W₁, h₁, -⟩, ⟨W₂, h₂, -⟩, ⟨W₃, h₃, -⟩, -⟩ := hW m t
  have hξ := japaneseBracket_pos ξ
  have hone := one_le_japaneseBracket ξ
  refine ⟨?_, ?_, ?_⟩
  · have h := W₂.norm_le z ξ
    rw [Real.rpow_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (h₂.trans (le_max_left _ _)) hξ.le)
  · have h := W₁.norm_le z ξ
    rw [Real.rpow_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right (h₁.trans (le_max_left _ _)) hξ.le)
  · have hHe : e ≤ S.bandScale m t := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left ht.le (neg_nonpos.mpr hS.damping_pos.le))) (S.k_pos _).le
    have hHp : 0 < S.bandScale m t := he.trans_le hHe
    have h₄ : |S.rapidPotential (S.σ m) t / (2 * S.bandScale m t ^ 2)| ≤ K₀ / (2 * e ^ 2) := by
      rw [abs_div, abs_of_pos (mul_pos two_pos (pow_pos hHp 2))]
      exact div_le_div₀ hK₀ ((hS.energy _ (S.mem _).1).rapid_bound _)
        (mul_pos two_pos (pow_pos he 2))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le hHe 2) two_pos.le)
    have h₅ : J ξ ^ (-1 : ℝ) ≤ J ξ :=
      (Real.rpow_le_rpow_of_exponent_le hone (by norm_num)).trans_eq (Real.rpow_one _)
    have h₆ := (W₃.norm_le z ξ).trans (mul_le_mul h₃ h₅ (Real.rpow_nonneg hξ.le _) hA)
    unfold bandSumRapidAmp graphJoinRapidReciprocalAmplitude
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul h₄ h₆ (norm_nonneg _) (by positivity)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) hξ.le

/-- (8.18), in unscaled covectors: the displacement and the velocity of every member are
differentiable in time, and their rates are the right-hand sides above. -/
theorem exists_state_rate (m : ℕ) : ∃ b₁ : ℝ → Fin 3 → Fin 3 → 𝓢(Space, ℂ),
    (∀ t i j y, ↑(if i = j then (1 : ℝ) else 0) + b₁ t i j y = (S.metric (S.σ m) i j (t, y) : ℂ)) ∧
    (∀ i t x, DifferentiableAt ℝ (fun r ↦ S.bandSumState m i (r, x)) t) ∧
    ∀ i t, ∀ᵐ x ∂(volume : Measure Space),
      HasDerivAt (fun r ↦ S.bandSumState m i (r, x)) (S.bandSumRate m b₁ i (t, x)) t := by
  obtain ⟨A, hA, hW⟩ := hS.exists_generator_bounds
  choose h₁ h₂ h₃ h₄ h₅ using hW m
  choose W₁ w₁ using h₁
  choose W₂ w₂ using h₂
  choose W₃ w₃ using h₃
  choose W₄ w₄ using h₄
  choose W₅ w₅ using h₅
  have hv := S.v_isAdjointTest (S.σ m)
  have hbr (q : Space → Space → ℂ) (W : WeylAmplitudeBounds q 1) (h : W.C₀ ≤ A) (z ξ : Space) :
      ‖q z ξ‖ ≤ A * J ξ := by
    have h' := W.norm_le z ξ
    rw [Real.rpow_one] at h'
    exact h'.trans (mul_le_mul_of_nonneg_right h (japaneseBracket_pos ξ).le)
  obtain ⟨b₁, hb₁, hd, hD⟩ := exists_graph_join_physical_signed_rows (S.metric (S.σ m))
    (S.drift (S.σ m)) hS.isCompact (hS.metric_smooth m) (hS.drift_smooth m) (hS.metric_symm m)
    (hS.metric_exterior m) (hS.drift_exterior m) hS.elliptic_pos.le (hS.metric_elliptic m) hv.1
    hv.2.1 (S.rapidPotential (S.σ m)) (S.slowPotential (S.σ m)) (hS.rapid_smooth m).continuous
    (hS.slow_smooth m).continuous (S.k_pos _) δ S.cStar W₁ W₄ W₂ W₃ W₅
    ⟨A, hA, fun t z ξ ↦ ⟨hbr _ (W₂ t) (w₂ t).1 z ξ, hbr _ (W₅ t) (w₅ t).1 z ξ⟩⟩
  have hd' (plus : Bool) (t : ℝ) (x : Space) :
      DifferentiableAt ℝ (fun r ↦ S.bandMode m plus (r, x)) t := hd plus t x
  have hD' (plus : Bool) (t : ℝ) : ∀ᵐ x ∂(volume : Measure Space),
      HasDerivAt (fun r ↦ S.bandMode m plus (r, x))
        (highCrossRadianRate νs (S.bandSumRootAmp m false t) (S.bandSumDriftAmp m t)
          (S.bandSumRapidAmp m t) plus (fun y ↦ S.bandMode m plus (t, y))
          (fun y ↦ S.bandMode m (!plus) (t, y)) (fun y ↦ S.bandLower m b₁ plus (t, y)) x) t :=
    hD plus t
  refine ⟨b₁, hb₁, fun i t x ↦ ?_, fun i t ↦ ?_⟩
  · fin_cases i
    · exact (hd' true t x).add (hd' false t x)
    · exact ((hd' true t x).sub (hd' false t x)).const_smul Complex.I
  · filter_upwards [hD' true t, hD' false t] with x hp hn
    rw [signed_rate_eq] at hp hn
    simp only [ite_true, Bool.false_eq_true, ite_false] at hp hn
    fin_cases i
    · refine (hp.add hn).congr_deriv ?_
      simp only [bandSumRate, bandSumPrincipal, bandSumDrift, bandSumForcing, Pi.add_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Matrix.cons_val_zero]
      ring
    · refine ((hp.sub hn).const_smul Complex.I).congr_deriv ?_
      simp only [bandSumRate, bandSumPrincipal, bandSumDrift, bandSumForcing, Pi.add_apply,
        Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, Fin.mk_one, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      linear_combination (graphJoinPhysicalApplyRow (S.bandSumRootAmp m false)
          (S.bandMode m true) (t, x) + graphJoinPhysicalApplyRow (S.bandSumRootAmp m false)
          (S.bandMode m false) (t, x) + 2 * graphJoinPhysicalApplyRow (S.bandSumRapidAmp m)
          (S.bandSumState m 0) (t, x)) * Complex.I_mul_I

/-- The forcing of the late members is measurable and bounded in `L²`, uniformly. It consists of the
material factor, the shift, the terms with the low-frequency cutoff, the second Weyl remainders and
the residual of the adjoint equation. -/
theorem exists_forcing_bound (b₁ : ℕ → ℝ → Fin 3 → Fin 3 → 𝓢(Space, ℂ))
    (hb₁ : ∀ m t i j y,
      ↑(if i = j then (1 : ℝ) else 0) + b₁ m t i j y = (S.metric (S.σ m) i j (t, y) : ℂ)) :
    ∃ C : ℝ, ∀ᶠ m in atTop, ∀ i, Measurable (S.bandSumForcing m (b₁ m) i) ∧
      MemLp (S.bandSumForcing m (b₁ m) i) 2 MFT ∧ lpNorm (S.bandSumForcing m (b₁ m) i) 2 MFT ≤ C := by
  classical
  obtain ⟨A, hA, hW⟩ := hS.exists_generator_bounds
  have hres := (S.tendsto_residual.comp S.strictMono.tendsto_atTop).eventually
    (gt_mem_nhds (zero_lt_one (α := ℝ)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp (S.eventually_small.and hres)
  let l (n : ℕ) := S.σ (n + N)
  have hv (n : ℕ) := S.v_isAdjointTest (l n)
  obtain ⟨y₀, hy₀⟩ := hS.exists_exterior
  obtain ⟨-, hamp⟩ := S.exists_coefficient_amplitude_bounds hS.isCompact
    hS.metric_smooth hS.metric_exterior hS.const_pos hS.elliptic_pos hS.metric_slice_jets
    hS.metric_elliptic hS.drift_smooth hS.drift_exterior hS.const_pos.le
    (fun m i t r hr y ↦ hS.drift_slice_jets m i t r (hr.trans (by norm_num)) y)
  obtain ⟨C, hC⟩ := exists_graph_join_normalized_mixed_lower_budget (fun n ↦ S.metric (l n))
    (fun n ↦ S.drift (l n)) hS.isCompact (fun _ ↦ hS.metric_smooth _) (fun _ ↦ hS.drift_smooth _)
    (fun _ ↦ hS.metric_exterior _) (fun n ↦ F (S.h (l n))) hS.damping_pos
    (fun n ↦ hS.energy _ (S.mem (l n)).1) (fun n ↦ S.k (l n)) (fun _ ↦ S.cStar)
    (fun n ↦ S.k_pos (l n)) (fun _ ↦ ⟨hS.shift_nonneg.trans S.cStar_mem.1, S.cStar_mem.2⟩)
    (fun n i p ↦ by simp only [drift, ContinuousLinearEquiv.symm_apply_apply])
    (fun n i j p ↦ S.metric_levelPhysicalCoordinates (l n) i j p) (fun n ↦ S.v (l n))
    (fun n ↦ (hv n).1) (fun n ↦ (hv n).2.1) (fun n ↦ (S.mem (l n)).2.2.2)
    (fun n ↦ (hN _ (Nat.le_add_left N n)).2.le) (fun _ ↦ hS.rapid_smooth _)
    (fun _ ↦ hS.slow_smooth _) (fun n ↦ b₁ (n + N)) (fun _ ↦ hb₁ _)
    (fun n p hp ↦ (carrierScale_mem_Icc (S.k_pos (l n)).le hS.damping_pos.le
      ((hv n).2.2 p hp).1.le).2.trans (hN _ (Nat.le_add_left N n)).1.le)
    ⟨D, hS.const_pos.le, fun _ t i j r hr y ↦ hS.metric_slice_jets _ t i j r
      (hr.trans (by norm_num)) y⟩
    ⟨A, hA, fun n t ↦ (hW (n + N) t).1⟩
    ⟨A, hA, fun n t ↦ by
      obtain ⟨W, h₀, h₁, -⟩ := (hW (n + N) t).2.2.2.1
      exact ⟨W, h₀, h₁⟩⟩
    (fun inv ↦ by
      obtain ⟨D, hD, h⟩ := hamp inv
      exact ⟨D, hD, fun n t ↦ h (n + N) t⟩)
  have hL (plus : Bool) (m : ℕ) (hm : N ≤ m) : Measurable (S.bandLower m (b₁ m) plus) ∧
      MemLp (S.bandLower m (b₁ m) plus) 2 MFT ∧ lpNorm (S.bandLower m (b₁ m) plus) 2 MFT ≤ C := by
    have h := hC plus (m - N)
    simp only [l, Nat.sub_add_cancel hm] at h
    exact h
  refine ⟨C + C, eventually_atTop.mpr ⟨N, fun m hm i ↦ ?_⟩⟩
  obtain ⟨p₁, p₂, p₃⟩ := hL true m hm
  obtain ⟨n₁, n₂, n₃⟩ := hL false m hm
  fin_cases i
  · exact ⟨p₁.add n₁, p₂.add n₂, (lpNorm_add_le p₂ (by norm_num)).trans (add_le_add p₃ n₃)⟩
  · refine ⟨(p₁.sub n₁).const_smul _, (p₂.sub n₂).const_smul _, ?_⟩
    change lpNorm (Complex.I • (S.bandLower m (b₁ m) true - S.bandLower m (b₁ m) false)) 2 MFT ≤ _
    rw [lpNorm_const_smul, Complex.nnNorm_I, NNReal.coe_one, one_mul]
    exact (lpNorm_sub_le p₂ (by norm_num)).trans (add_le_add p₃ n₃)

end VanishCloseBandSumCoefficients
end GraphJoinFailureSequence
end NLW
