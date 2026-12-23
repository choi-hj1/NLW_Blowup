module

public import NLW.Acoustic.VanishCloseBasicNullRanges
public import NLW.Acoustic.VanishCloseBasicNullTests

import all NLW.Scalar.AdjointCoercivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The cut tests of a basic sequence

Sections 8.5 and 8.10: a basic sequence with mass at arbitrarily large values of `H ⟨ξ⟩` keeps this
mass after the cutoff to `H ⟨ξ⟩ ≥ R`. We let the cutoff tend to infinity slowly along the sequence
and normalize by the large-shift norm, which is bounded below by the mass. The normalized cut tests
have vanishing residual and are free of bounded values of `H ⟨ξ⟩`.

* `BasicNullSequence`: the hypotheses on a basic sequence.
* `BasicNullSequence.exists_cut_tests`: the normalized cut tests.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff FourierTransform Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "Fo" => scalarSpatialFourier
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))

/-- A basic sequence of real tests `u` at the scales `h`, supported at times after `a` in the ball of radius `outer`,
with drifts `D`, metrics `1 + γ` and potentials `r(t) + W`. The coefficients are uniform, the gradient and the
truncated velocity are bounded, the tests and their residuals tend to zero. -/
structure BasicNullSequence (δ c a outer A L J E : ℝ) (K : Set Space) (h : ℕ → ℝ) (u : ℕ → ST → ℝ)
    (D : ℕ → Fin 3 → CT → ℝ) (g γ : ℕ → Fin 3 → Fin 3 → CT → ℝ) (r : ℕ → ℝ → ℝ) (W : ℕ → CT → ℝ) : Prop where
  damping : 0 ≤ δ
  start : 0 ≤ a
  scale_pos : ∀ n, 0 < h n
  scale_le : ∀ n, h n ≤ 1
  tendsto_scale : Tendsto h atTop (𝓝 0)
  smooth : ∀ n, ContDiff ℝ ∞ (u n)
  compact : ∀ n, HasCompactSupport (u n)
  support : ∀ n, tsupport (u n) ⊆ Ioi a ×ˢ ball (0 : Space) outer
  drift : ∀ n, BasicNullDrift (D n) K A L
  metric_smooth : ∀ n i j, ContDiff ℝ ∞ (γ n i j)
  metric_eq : ∀ n i j x, g n i j x = (if i = j then 1 else 0) + γ n i j x
  coefficient_smooth : ∀ n α, ContDiff ℝ ∞ (basicNullCoefficient (D n) (γ n) c α)
  coefficient_exterior : ∀ n α t, ∀ y ∉ K, basicNullCoefficient (D n) (γ n) c α (scalarSliceMap t y) = 0
  coefficient_decay : ∀ n α t ξ, ‖𝓕 (fun y : Space ↦
    ((basicNullCoefficient (D n) (γ n) c α (scalarSliceMap t y) : ℝ) : ℂ)) ξ‖ ≤ A * japaneseBracket ξ ^ (-12 : ℤ)
  rapid : ∀ n, Continuous (r n)
  slow : ∀ n, Continuous (W n)
  slow_bound : ∀ n x, |W n x| ≤ J
  energy : ∀ n, basicNullEnergy (h n) δ (levelCoordinateTest (u n)) ≤ E
  tendsto_l2 : Tendsto (fun n ↦ scalarL2Norm (levelCoordinateTest (u n))) atTop (𝓝 0)
  tendsto_residual : Tendsto (fun n ↦ scalarL2Norm (scalarShiftedOperator (D n) (g n)
    (fun x ↦ r n x.1 + W n x) c (levelCoordinateTest (u n)))) atTop (𝓝 0)

private theorem levelCoordinateTest_smul (t : ℝ) (u : ST → ℝ) :
    levelCoordinateTest (t • u) = t • levelCoordinateTest u := by
  funext x
  simp only [levelCoordinateTest, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.real_smul]

variable {δ c a outer A L J E : ℝ} {K : Set Space} {h : ℕ → ℝ} {u : ℕ → ST → ℝ} {D : ℕ → Fin 3 → CT → ℝ}
  {g γ : ℕ → Fin 3 → Fin 3 → CT → ℝ} {r : ℕ → ℝ → ℝ} {W : ℕ → CT → ℝ}

/-- The residual of a member with a given test. -/
abbrev basicNullResidual (D : ℕ → Fin 3 → CT → ℝ) (g : ℕ → Fin 3 → Fin 3 → CT → ℝ) (r : ℕ → ℝ → ℝ)
    (W : ℕ → CT → ℝ) (c : ℝ) (n : ℕ) (w : CT → ℂ) : ℝ :=
  scalarL2Norm (scalarShiftedOperator (D n) (g n) (fun x ↦ r n x.1 + W n x) c w)

/-- Sections 8.5 and 8.10: if a basic sequence has a fixed mass at all large values of `H ⟨ξ⟩`, then
normalized cuts of its members in a larger ball have vanishing residual, vanishing inverse-scale
norm, and vanishing transport at bounded values of `H ⟨ξ⟩`. -/
theorem BasicNullSequence.exists_cut_tests (S : BasicNullSequence δ c a outer A L J E K h u D g γ r W)
    {outer' : ℝ} (hoo : outer < outer') {m₀ : ℝ} (hm₀ : 0 < m₀)
    (hmass : ∀ R : ℝ, ∀ᶠ n in atTop, m₀ ≤
      lpNorm ((basicNullHighSet (h n) δ R).indicator fun p : ST ↦
        scalarBracketFrequency p.2 • Fo (levelCoordinateTest (u n)) p) 2 MST ^ 2 +
      lpNorm ((basicNullHighSet (h n) δ R).indicator
        (Fo (scalarTransport (D n) (levelCoordinateTest (u n))))) 2 MST ^ 2) :
    ∃ (ν : ℕ → ℕ) (w : ℕ → weightedLevelCompactTests (Ioi a ×ˢ ball (0 : Space) outer')),
      Tendsto ν atTop atTop ∧
      (∀ i, adjointLargeNorm (carrierScale (h (ν i)) δ) (levelCoordinateTest (w i)) = 1) ∧
      Tendsto (fun i ↦ basicNullResidual D g r W c (ν i) (levelCoordinateTest (w i))) atTop (𝓝 0) ∧
      Tendsto (fun i ↦ adjointLowNorm (carrierScale (h (ν i)) δ) (levelCoordinateTest (w i))) atTop (𝓝 0) ∧
      Tendsto (fun i ↦ adjointInverseScaleNorm (carrierScale (h (ν i)) δ) (levelCoordinateTest (w i)))
        atTop (𝓝 0) ∧
      ∀ b, 0 < b → Tendsto (fun i ↦ lpNorm ((basicNullLowSet (h (ν i)) δ b).indicator
        (Fo (scalarTransport (D (ν i)) (levelCoordinateTest (w i))))) 2 MST) atTop (𝓝 0) := by
  obtain ⟨k, hk, hkb, C, hC, hsym⟩ := exists_basicNullSymbol
  have hδ := S.damping
  have hA := (S.drift 0).nonneg
  have hL : 0 ≤ L := (abs_nonneg _).trans ((S.drift 0).bound 0 0)
  have hJ : 0 ≤ J := (abs_nonneg _).trans (S.slow_bound 0 0)
  have hE : 0 ≤ E := (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans (S.energy 0)
  have hM := basicNullMass_nonneg
  -- the cut of order `N` of the member `n`
  let v (n : ℕ) : CT → ℂ := levelCoordinateTest (u n)
  let u' (N n : ℕ) : ST → ℝ := basicNullCut k N (carrierScale (h n) δ) (u n)
  let v' (N n : ℕ) : CT → ℂ := levelCoordinateTest (u' N n)
  let m (N : ℕ) (x : Space) : ℂ := 1 - basicNullAverage (𝓕 fun z : Space ↦ ((k z : ℝ) : ℂ)) N x
  have hP (N n : ℕ) (hN : 0 < N) : BasicNullPair (m N) (C / N) (h n) δ (v n) (v' N n) :=
    basicNullPair_of_test hk hkb (hsym N hN) (S.scale_pos n) (S.scale_le n) hδ (S.smooth n) (S.compact n)
      fun p hp ↦ S.start.trans_lt (S.support n hp).1
  let Λ (N n : ℕ) := adjointLargeNorm (carrierScale (h n) δ) (v' N n)
  let C₁ := 2 * ((8 + δ) * (1 + 12 * A) * ((1 + basicNullMass) * E))
  have hC₁ : 0 ≤ C₁ := by positivity
  -- the large-shift norm of a cut is bounded below
  have hlower (N : ℕ) (hN : 0 < N) : ∀ᶠ n in atTop, √m₀ ≤ (4 + 8 * L) * Λ N n + C₁ * (C / N) := by
    obtain ⟨R, hR⟩ := (hsym N hN).high
    filter_upwards [hmass (R + 1)] with n hn
    have hS := hP N n hN
    have hε := hS.const_nonneg
    let x := lpNorm ((basicNullHighSet (h n) δ (R + 1)).indicator fun p : ST ↦
      scalarBracketFrequency p.2 • Fo (v n) p) 2 MST
    let y := lpNorm ((basicNullHighSet (h n) δ (R + 1)).indicator (Fo (scalarTransport (D n) (v n)))) 2 MST
    have hx₀ : 0 ≤ x := lpNorm_nonneg
    have hy₀ : 0 ≤ y := lpNorm_nonneg
    have hx : x ≤ 2 * Λ N n := by
      refine (hS.high_gradient_le hR).trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
      have h₁ : 0 ≤ scalarL2Norm (scalarTimeDeriv (v' N n)) := Real.sqrt_nonneg _
      have h₂ : 0 ≤ adjointInverseScaleNorm (carrierScale (h n) δ) (v' N n) := Real.sqrt_nonneg _
      change _ ≤ adjointBracketNorm (v' N n) + scalarL2Norm (scalarTimeDeriv (v' N n)) +
        adjointInverseScaleNorm (carrierScale (h n) δ) (v' N n)
      linarith only [h₁, h₂]
    have hy : y ≤ 2 * ((1 + 4 * L) * Λ N n) + C₁ * (C / N) := by
      refine (hS.high_transport_le (S.drift n) hR).trans (add_le_add le_rfl ?_)
      have h₁ := S.energy n
      calc _ ≤ 2 * ((8 + δ) * (1 + 12 * A) * (C / N * ((1 + basicNullMass) * E))) := by gcongr
        _ = _ := by
          simp only [C₁]
          ring
    have hxy : √m₀ ≤ x + y := by
      rw [Real.sqrt_le_left (add_nonneg hx₀ hy₀)]
      have hn' : m₀ ≤ x ^ 2 + y ^ 2 := hn
      have h₂ := mul_nonneg hx₀ hy₀
      linarith only [hn', h₂, add_sq x y]
    linarith only [hx, hy, hxy]
  let Λ₀ := √m₀ / (2 * (4 + 8 * L))
  have hs₀ : 0 < √m₀ := Real.sqrt_pos.mpr hm₀
  have hΛ₀ : 0 < Λ₀ := by positivity
  obtain ⟨j₀, hj₀⟩ := exists_nat_gt (2 * (C₁ * C) / √m₀)
  let N (i : ℕ) : ℕ := j₀ + i + 1
  have hN (i : ℕ) : 0 < N i := Nat.succ_pos _
  let ε (i : ℕ) : ℝ := C / (N i)
  have hε₀ (i : ℕ) : 0 ≤ ε i := by positivity
  have hεt : Tendsto ε atTop (𝓝 0) := by
    refine tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ?_)
    refine tendsto_atTop_mono (fun i ↦ ?_) tendsto_id
    change i ≤ j₀ + i + 1
    omega
  have hsmall (i : ℕ) : C₁ * ε i ≤ √m₀ / 2 := by
    have hNi : (0 : ℝ) < N i := by exact_mod_cast hN i
    have hj : (j₀ : ℝ) ≤ N i := by
      exact_mod_cast (by simp only [N]; omega : j₀ ≤ N i)
    have h₁ := (div_lt_iff₀ hs₀).mp (hj₀.trans_le hj)
    simp only [ε]
    rw [← mul_div_assoc, div_le_div_iff₀ hNi zero_lt_two]
    linarith only [h₁]
  -- the choice of the members
  have hchoice (i : ℕ) : ∃ n, i ≤ n ∧ Λ₀ ≤ Λ (N i) n ∧ basicNullResidual D g r W c n (v n) ≤ 1 / ((i : ℝ) + 1) ∧
      scalarL2Norm (v n) ≤ 1 / ((i : ℝ) + 1) ∧ outer + h n ≤ outer' := by
    have hi : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
    have h₁ : ∀ᶠ n in atTop, Λ₀ ≤ Λ (N i) n := by
      filter_upwards [hlower (N i) (hN i)] with n hn
      have hn' : √m₀ ≤ (4 + 8 * L) * Λ (N i) n + C₁ * ε i := hn
      simp only [Λ₀]
      rw [div_le_iff₀ (by positivity)]
      linarith only [hn', hsmall i]
    have h₂ := S.tendsto_residual.eventually (gt_mem_nhds hi)
    have h₃ := S.tendsto_l2.eventually (gt_mem_nhds hi)
    have h₄ := S.tendsto_scale.eventually (gt_mem_nhds (sub_pos.mpr hoo))
    obtain ⟨n, hn₁, hn₂, hn₃, hn₄, hn₅⟩ := ((eventually_ge_atTop i).and (h₁.and (h₂.and (h₃.and h₄)))).exists
    exact ⟨n, hn₁, hn₂, hn₃.le, hn₄.le, by linarith only [hn₅]⟩
  choose ν hν₁ hν₂ hν₃ hν₄ hν₅ using hchoice
  let t (i : ℕ) : ℝ := (Λ (N i) (ν i))⁻¹
  have hΛp (i : ℕ) : 0 < Λ (N i) (ν i) := hΛ₀.trans_le (hν₂ i)
  have ht₀ (i : ℕ) : 0 ≤ t i := (inv_pos.mpr (hΛp i)).le
  have ht (i : ℕ) : t i ≤ Λ₀⁻¹ := inv_anti₀ hΛ₀ (hν₂ i)
  have hmem (i : ℕ) : u' (N i) (ν i) ∈ weightedLevelCompactTests (Ioi a ×ˢ ball (0 : Space) outer') :=
    basicNullCut_mem_tests hk hkb (N i) (S.scale_pos _) hδ S.start (hν₅ i) (S.smooth _) (S.compact _) (S.support _)
  let w (i : ℕ) : weightedLevelCompactTests (Ioi a ×ˢ ball (0 : Space) outer') := t i • ⟨u' (N i) (ν i), hmem i⟩
  have hw (i : ℕ) : levelCoordinateTest (w i) = t i • v' (N i) (ν i) := levelCoordinateTest_smul _ _
  have hSi (i : ℕ) := hP (N i) (ν i) (hN i)
  have hEi (i : ℕ) : basicNullEnergy (h (ν i)) δ (v (ν i)) ≤ E := S.energy _
  have htt {f : ℕ → ℝ} (hf₀ : ∀ i, 0 ≤ f i) (hf : Tendsto f atTop (𝓝 0)) : Tendsto (fun i ↦ t i * f i) atTop (𝓝 0) :=
    squeeze_zero (fun i ↦ mul_nonneg (ht₀ i) (hf₀ i)) (fun i ↦ mul_le_mul_of_nonneg_right (ht i) (hf₀ i))
      (by simpa only [mul_zero] using hf.const_mul Λ₀⁻¹)
  have hone : Tendsto (fun i : ℕ ↦ 1 / ((i : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨ν, w, tendsto_atTop_mono hν₁ tendsto_id, fun i ↦ ?_, ?_, ?_, ?_, fun b hb ↦ ?_⟩
  · rw [hw, large_smul, abs_of_nonneg (ht₀ i)]
    exact inv_mul_cancel₀ (hΛp i).ne'
  · let C₂ := basicNullCommutatorConstant δ c A
    have hC₂ : 0 ≤ C₂ := by
      have : 0 ≤ ∑ α, |basicNullConstant c α| := Finset.sum_nonneg fun α _ ↦ abs_nonneg _
      simp only [C₂, basicNullCommutatorConstant]
      positivity
    have hbound (i : ℕ) : basicNullResidual D g r W c (ν i) (v' (N i) (ν i)) ≤
        2 * (1 / ((i : ℝ) + 1)) + C₂ * (ε i * ((1 + basicNullMass) * E)) + 4 * J * (1 / ((i : ℝ) + 1)) := by
      refine ((hSi i).scalarL2Norm_operator_le (S.drift _).smooth (S.metric_smooth _) (S.metric_eq _)
        (S.coefficient_smooth _) (S.rapid _) (S.slow _) (S.slow_bound _) (S.drift (ν i)).isCompact
        (S.coefficient_exterior _) hA (S.coefficient_decay _)).trans ?_
      have h₁ := hν₃ i
      have h₂ := hν₄ i
      have h₃ : adjointBracketNorm (v (ν i)) + adjointTruncatedTimeNorm (carrierScale (h (ν i)) δ) (v (ν i)) ≤ E :=
        hEi i
      have h₄ := hε₀ i
      exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ zero_le_two) (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h₃ (by positivity)) h₄) hC₂))
          (mul_le_mul_of_nonneg_left h₂ (by positivity))
    have hz : Tendsto (fun i : ℕ ↦ 2 * (1 / ((i : ℝ) + 1)) + C₂ * (ε i * ((1 + basicNullMass) * E)) +
        4 * J * (1 / ((i : ℝ) + 1))) atTop (𝓝 0) := by
      have := ((hone.const_mul 2).add ((hεt.mul_const ((1 + basicNullMass) * E)).const_mul C₂)).add
        (hone.const_mul (4 * J))
      simpa using this
    have hr₀ (i : ℕ) : 0 ≤ basicNullResidual D g r W c (ν i) (v' (N i) (ν i)) := Real.sqrt_nonneg _
    refine (htt hr₀ (squeeze_zero hr₀ hbound hz)).congr fun i ↦ ?_
    rw [hw]
    simp only [basicNullResidual]
    rw [scalarShiftedOperator_smul_const, l2_smul, abs_of_nonneg (ht₀ i)]
  · have hr₀ (i : ℕ) : 0 ≤ adjointLowNorm (carrierScale (h (ν i)) δ) (v' (N i) (ν i)) := Real.sqrt_nonneg _
    refine (htt hr₀ (squeeze_zero hr₀ (fun i ↦ ((hSi i).lowNorm_le).trans
      (mul_le_mul_of_nonneg_left (hEi i) (hε₀ i))) (by simpa only [zero_mul] using hεt.mul_const E))).congr fun i ↦ ?_
    rw [hw, low_smul, abs_of_nonneg (ht₀ i)]
  · have hr₀ (i : ℕ) : 0 ≤ adjointInverseScaleNorm (carrierScale (h (ν i)) δ) (v' (N i) (ν i)) := Real.sqrt_nonneg _
    refine (htt hr₀ (squeeze_zero hr₀ (fun i ↦ ((hSi i).inverseScaleNorm_le).trans
      (mul_le_mul_of_nonneg_left (hEi i) (hε₀ i))) (by simpa only [zero_mul] using hεt.mul_const E))).congr fun i ↦ ?_
    rw [hw]
    simp only [adjointInverseScaleNorm, mul_l2_smul, abs_of_nonneg (ht₀ i)]
  · let T (i : ℕ) : ST → ℂ := (basicNullLowSet (h (ν i)) δ b).indicator
      (Fo (scalarTransport (D (ν i)) (v' (N i) (ν i))))
    have hr₀ (i : ℕ) : 0 ≤ lpNorm (T i) 2 MST := lpNorm_nonneg
    have hbound (i : ℕ) : lpNorm (T i) 2 MST ≤ ε i * ((1 + b) * ((1 + 4 * L) * E) +
        (8 + δ) * (1 + 12 * A) * ((1 + basicNullMass) * E)) := by
      refine ((hSi i).low_transport_le (S.drift _) hb.le).trans ?_
      have h₁ := hEi i
      have h₂ := hε₀ i
      have h₃ : 0 ≤ C / (N i) := h₂
      change C / (N i) * _ ≤ C / (N i) * _
      gcongr
    refine (htt hr₀ (squeeze_zero hr₀ hbound (by simpa only [zero_mul] using hεt.mul_const _))).congr fun i ↦ ?_
    have he : (basicNullLowSet (h (ν i)) δ b).indicator
        (Fo (scalarTransport (D (ν i)) (levelCoordinateTest (w i)))) = t i • T i := by
      rw [hw, scalarTransport_smul_const, fourier_smul_real]
      funext x
      by_cases hx : x ∈ basicNullLowSet (h (ν i)) δ b
      · simp only [T, Pi.smul_apply, indicator_of_mem hx]
      · simp only [T, Pi.smul_apply, indicator_of_notMem hx, smul_zero]
    rw [he, lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg (ht₀ i)]

end NLW
