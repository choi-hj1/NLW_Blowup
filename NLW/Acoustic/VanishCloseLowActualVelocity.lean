module

public import NLW.Scalar.LowSignedFrequencyEscape

import all NLW.Scalar.AdjointGraphConvergence
import all NLW.Scalar.AdjointEnergy
import all NLW.Scalar.AdjointPair
import all NLW.Scalar.CarrierCutoff
import all NLW.Scalar.PhysicalCarrierClosure
import all NLW.Scalar.AdjointLowSpacetime
import all NLW.Scalar.AdjointLowRealization
import all NLW.Scalar.CarrierResidualClosure
import all NLW.Scalar.LowSignedFrequencyEscape

/-! # The velocity at bounded frequencies, uniformly in the drift

Corollary 8.4. The second equation of (8.4) is paired with the square of a fixed frequency cutoff
applied to the first amplitude. The drift of the failure sequence changes with the scale, so the
constant must not depend on the drift. With respect to the drift it depends only on the bound for
its symbol.

* `exists_lowActual_velocity_sq_le`: the velocity below a fixed frequency, for all drifts at once.
* `free_of_bounded_frequencies_lowActual_velocity`: the velocity of a sequence with varying drifts leaves every bounded
  set of frequencies.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology FourierTransform

namespace NLW

noncomputable section

local notation "CT" => ScalarCoordinates 3
local notation "FT" => ℝ × Space
local notation "N" => fun f : FT → ℂ ↦ lpNorm f 2 volume

/-- The velocity below a fixed frequency is controlled by the displacement and the scale. The
constant is the same for all drifts whose symbols have the same bound. -/
theorem exists_lowActual_velocity_sq_le
    {σ : Measure Space} [IsFiniteMeasure σ]
    {A : Space → ℝ} {j : ℝ → ℝ} {K L C M δ c : ℝ}
    (hK : 1 ≤ K) (hj : ContDiff ℝ 2 j) (hj₀ : ∀ x, |j x| ≤ 1)
    (hj₁ : ∀ x, x ≤ K → j x = 1) (hj₂ : ∀ x, 2 * K ≤ x → j x = 0)
    (hL : 0 ≤ L) (hlog : ∀ x, |deriv (j ^ 2) x * x| ≤ L)
    (hC : 0 ≤ C) (hσ : σ.map (fun z ↦ -z) = σ)
    (hI : Integrable (fun z : Space ↦ (1 + ‖z‖) ^ 1) σ)
    (hA : ∀ z, 0 ≤ A z)
    (hI₁ : Integrable (fun z ↦ A z * (2 * japaneseBracket z)) σ)
    (hI₃ : Integrable (fun z ↦ A z * (2 * japaneseBracket z) ^ 3) σ)
    (hM : 0 ≤ M) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {q : ℝ → Space → Space → ℂ}
      {u v : CT → ℂ} {R : FT → ℂ} {α β H : ℝ → ℝ} {h B : ℝ},
      let U := scalarSpatialFourier u
      let V := scalarSpatialFourier v
      let W := adjointCarrierSpatialDrift σ q
      let S := fun x : FT ↦ (H x.1 * α x.1) • R x
      let T := fun x : FT ↦ (-β x.1) • R x
      let Rneg := fun x : FT ↦ (scalarBracketFrequency x.2)⁻¹ • R x
      (∀ a z ξ, star (q a (-z) ξ) = -q a z ξ) →
      Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2) →
      (∀ a z ξ, ‖q a z ξ‖ ≤ C * (1 + ‖z‖ + ‖ξ‖) ^ 1) →
      (∀ a z ξ, ‖q a z ξ‖ ≤ A z * japaneseBracket ξ) →
      ContDiff ℝ ∞ u → HasCompactSupport u → ContDiff ℝ ∞ v → HasCompactSupport v →
      Measurable H → Measurable α → Measurable β →
      (∀ a, |α a| ≤ M) → (∀ a, |β a| ≤ M) →
      0 ≤ h → 0 ≤ B → (∀ x, R x ≠ 0 → |H x.1| ≤ h) →
      MemLp Rneg 2 volume → N Rneg ≤ B → N V ≤ B →
      scalarSpatialFourier (scalarTimeDeriv u) + W U + (c + δ / 2) • U = V + S →
      scalarSpatialFourier (scalarTimeDeriv v) + W V + (c - δ / 2) • V = T →
      N (fun x : FT ↦ j (scalarBracketFrequency x.2) • V x) ^ 2 ≤ D * B * (N U + h * B) := by
  have hj₂s : ContDiff ℝ 2 (j ^ 2) := hj.pow 2
  have hbj (x : ℝ) : |(j ^ 2) x| ≤ 1 := by
    change |j x ^ 2| ≤ 1
    rw [abs_pow]
    nlinarith only [hj₀ x, abs_nonneg (j x)]
  have hone (x : ℝ) (hx : x ≤ K) : (j ^ 2) x = 1 := by simp [hj₁ x hx]
  have hzero (x : ℝ) (hx : 2 * K ≤ x) : (j ^ 2) x = 0 := by simp [hj₂ x hx]
  let J := L * (2 * Real.pi + 1) * ∫ z, A z * (2 * japaneseBracket z) ^ 3 ∂σ
  have hJ : 0 ≤ J := by
    refine mul_nonneg (by positivity) (integral_nonneg fun z ↦ ?_)
    exact mul_nonneg (hA z) (pow_nonneg (mul_nonneg zero_le_two (japaneseBracket_pos z).le) _)
  let D := M * (2 * K) + J + |2 * c|
  have hK₀ : 0 ≤ 2 * K := by linarith
  refine ⟨D, by dsimp only [D]; positivity, ?_⟩
  intro q u v R α β H h B U V W S T Rneg hskew hq hgrowth hqA hu huc hv hvc hH hα hβ hαb hβb hh hB hHR hR hRn hVn he₁ he₂
  let P : (FT → ℂ) → FT → ℂ := fun F x ↦ (j ^ 2) (scalarBracketFrequency x.2) • F x
  have hPm : Measurable (fun x : FT ↦ (j ^ 2) (scalarBracketFrequency x.2)) :=
    hj₂s.continuous.measurable.comp measurable_bracket
  have hP (F : FT → ℂ) (hF : MemLp F 2 volume) : MemLp (P F) 2 volume ∧ N (P F) ≤ N F := by
    simpa only [P, one_mul] using bounded_smul hPm hF zero_le_one
      (fun x ↦ hbj (scalarBracketFrequency x.2))
  have hU := memLp_scalarSpatialFourier_test hu huc
  have hV := memLp_scalarSpatialFourier_test hv hvc
  have hVm := measurable_scalarSpatialFourier hv.continuous
  have hPU := hP U hU
  have hPV := hP V hV
  let m := fun x : FT ↦ scalarBracketFrequency x.2 * (j ^ 2) (scalarBracketFrequency x.2)
  have hm : Measurable m := measurable_bracket.mul hPm
  have hmB (x : FT) : |m x| ≤ 2 * K := by
    change |scalarBracketFrequency x.2 * (j ^ 2) (scalarBracketFrequency x.2)| ≤ 2 * K
    by_cases hx : 2 * K ≤ scalarBracketFrequency x.2
    · rw [hzero _ hx, mul_zero, abs_zero]
      exact hK₀
    · rw [abs_mul, abs_of_nonneg (frequency_bracket_pos x).le]
      exact (mul_le_of_le_one_right (frequency_bracket_pos x).le (hbj _)).trans (le_of_not_ge hx)
  have hsp : MemLp (fun x : FT ↦ scalarBracketFrequency x.2 • P U x) 2 volume ∧
      N (fun x : FT ↦ scalarBracketFrequency x.2 • P U x) ≤ (2 * K) * N U := by
    simpa only [P, smul_smul, m] using bounded_smul hm hU hK₀ hmB
  have hPS : MemLp (P S) 2 volume ∧ N (P S) ≤ (M * (2 * K) * h) * N Rneg := by
    let k := fun x : FT ↦ (if |H x.1| ≤ h then H x.1 else 0) * α x.1 * m x
    have hk : Measurable k := (((hH.comp measurable_fst).ite
      (measurableSet_le (by simpa only [Real.norm_eq_abs, Function.comp_apply] using (hH.comp measurable_fst).norm) measurable_const) measurable_const).mul
        (hα.comp measurable_fst)).mul hm
    have hb (x : FT) : |k x| ≤ M * (2 * K) * h := by
      change |(if |H x.1| ≤ h then H x.1 else 0) * α x.1 * m x| ≤ _
      by_cases hx : |H x.1| ≤ h
      · rw [ite_eq_left hx, abs_mul, abs_mul]
        calc
          _ ≤ h * M * (2 * K) :=
            mul_le_mul (mul_le_mul hx (hαb _) (abs_nonneg _) hh) (hmB x)
              (abs_nonneg _) (mul_nonneg hh hM)
          _ = _ := by ring
      · rw [ite_eq_right hx, zero_mul, zero_mul, abs_zero]
        exact mul_nonneg (mul_nonneg hM hK₀) hh
    have he : P S = fun x ↦ k x • Rneg x := by
      funext x
      by_cases hx : R x = 0
      · simp [P, S, Rneg, hx]
      · simp only [P, S, k, Rneg, ite_eq_left (hHR x hx), smul_smul, m]
        congr 1
        field_simp [(frequency_bracket_pos x).ne']
    rw [he]
    exact bounded_smul hk hR (by positivity) hb
  have hT : MemLp (fun x : FT ↦ (scalarBracketFrequency x.2)⁻¹ • T x) 2 volume ∧
      N (fun x : FT ↦ (scalarBracketFrequency x.2)⁻¹ • T x) ≤ M * N Rneg := by
    simpa only [T, Rneg, smul_comm (scalarBracketFrequency _)⁻¹, Function.comp_apply, Pi.neg_apply] using
      bounded_smul (hβ.neg.comp measurable_fst) hR hM (fun x ↦ by change |-β x.1| ≤ M; rw [abs_neg]; exact hβb x.1)
  have hWD := memLp_carrier_spatial_drift hq hA hqA hI₁
    (hPm.smul (measurable_scalarSpatialFourier hu.continuous)) hsp.1
  have hWV := memLp_carrier_spatial_drift hq hA hqA hI₁ hVm
    (scalarBracketFrequency_plancherel hv hvc).1
  have hVt := memLp_scalarSpatialFourier_test (time_deriv_smooth hv) (hvc.fderiv_apply ℝ (1, 0))
  have htime : MemLp (fun x : FT ↦
      deriv (fun a ↦ (j ^ 2) (carrierScale 1 0 a * scalarBracketFrequency x.2)) x.1 • U x) 2 ∧
    N (fun x : FT ↦
      deriv (fun a ↦ (j ^ 2) (carrierScale 1 0 a * scalarBracketFrequency x.2)) x.1 • U x) ≤
      0 * |(0 : ℝ)| * N U := by
    simp [carrierScale, deriv_const]
  have he₁' : scalarSpatialFourier (scalarTimeDeriv u) + W U + (c + δ / 2 + 0 / 2) • U = V + S := by
    simpa only [zero_div, add_zero] using he₁
  obtain ⟨E, hE, hEn, he⟩ := localized_first_carrier (c := c + δ / 2) hj₂s hbj hL hlog
    hq hC hgrowth hI hA hqA hI₃ hu huc htime he₁'
  have hfixed : carrierScale 1 0 = fun _ ↦ 1 := by funext a; simp [carrierScale]
  have hproj (f : CT → ℂ) : adjointLowFourier (j ^ 2) (carrierScale 1 0) f =
      P (scalarSpatialFourier f) := by funext x; simp [adjointLowFourier, P, hfixed]
  have hEn' : N E ≤ J * N U := by simpa only [abs_zero, mul_zero, zero_add, J] using hEn
  have he' : adjointLowFourierTime (j ^ 2) 1 0 u + W (P U) =
      P V + P S + E - (c + δ / 2) • P U := by
    simpa only [hfixed, one_mul, P, W, zero_div, add_zero] using he
  have hsk := integral_adjointLowFourier_transport_pair (show (0 : ℝ) < 1 from zero_lt_one)
    hj₂s hbj hone hzero hu huc hv hvc hC hσ hskew
    (fun a ↦ hq.comp (measurable_const.prodMk measurable_id)) hgrowth hI
    (by rw [hproj]; exact pair_integrable hWV.1 hPU.1)
    (by rw [hproj]; exact pair_integrable hV hWD.1)
  rw [hproj] at hsk
  have hsk' : pair (scalarSpatialFourier (scalarTimeDeriv v)) (P U) + pair (W V) (P U) =
      -(pair V (adjointLowFourierTime (j ^ 2) 1 0 u) + pair V (W (P U))) := by
    simpa only [pair, W, adjointCarrierSpatialDrift, V, Complex.add_re, Complex.neg_re] using
      congrArg Complex.re hsk
  have heq := localized_pair_energy hV hVt hWV.1 hPU.1 hWD.1 hPV.1 hPS.1 hE hsk' he' he₂
  have hPV₀ := bounded_smul (hj.continuous.measurable.comp measurable_bracket) hV zero_le_one
    (fun x : FT ↦ hj₀ (scalarBracketFrequency x.2))
  rw [show pair V (P V) = N (fun x : FT ↦ j (scalarBracketFrequency x.2) • V x) ^ 2 by
    exact (pair_low_square (fun x : FT ↦ j (scalarBracketFrequency x.2)) V V).trans
      (pair_self hPV₀.1)] at heq
  have h₁ : |pair T (P U)| ≤ (M * (2 * K)) * B * N U := by
    rw [pair_reweight (fun x : FT ↦ scalarBracketFrequency x.2)
      (fun x ↦ (frequency_bracket_pos x).ne')]
    exact (abs_pair_le hT.1 hsp.1).trans
      ((mul_le_mul (hT.2.trans (mul_le_mul_of_nonneg_left hRn hM)) hsp.2
        lpNorm_nonneg (mul_nonneg hM hB)).trans_eq (by ring))
  have h₂ : |pair V (P S)| ≤ (M * (2 * K)) * B * (h * B) :=
    (abs_pair_le hV hPS.1).trans
      ((mul_le_mul hVn (hPS.2.trans (mul_le_mul_of_nonneg_left hRn (by positivity)))
        lpNorm_nonneg hB).trans_eq (by ring))
  have h₃ : |pair V E| ≤ J * B * N U :=
    (abs_pair_le hV hE).trans
      ((mul_le_mul hVn hEn' lpNorm_nonneg hB).trans_eq (by ring))
  have h₄ : 2 * c * pair V (P U) ≤ |2 * c| * B * N U := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((abs_pair_le hV hPU.1).trans
      (mul_le_mul hVn hPU.2 lpNorm_nonneg hB)) (abs_nonneg _)
  rw [heq]
  have hb : M * (2 * K) ≤ D := by dsimp only [D]; linarith [abs_nonneg (2 * c)]
  have h₂' := (neg_le_abs (pair V (P S))).trans
    (h₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hB) (mul_nonneg hh hB)))
  have h₁' := (neg_le_abs (pair T (P U))).trans h₁
  have h₃' := (neg_le_abs (pair V E)).trans h₃
  dsimp only [D] at *
  nlinarith only [h₁', h₂', h₃', h₄]

/-- The velocity of a sequence of carrier solutions with varying drifts leaves every bounded set of
frequencies, when the displacement and the scale vanish. All bounds are uniform in the sequence. -/
theorem free_of_bounded_frequencies_lowActual_velocity
    {σ : Measure Space} [IsFiniteMeasure σ]
    {q : ℕ → ℝ → Space → Space → ℂ} {A : Space → ℝ} {C M δ c B : ℝ}
    (hC : 0 ≤ C) (hσ : σ.map (fun z ↦ -z) = σ)
    (hskew : ∀ n a z ξ, star (q n a (-z) ξ) = -q n a z ξ)
    (hq : ∀ n, Measurable (fun p : ℝ × Space × Space ↦ q n p.1 p.2.1 p.2.2))
    (hgrowth : ∀ n a z ξ, ‖q n a z ξ‖ ≤ C * (1 + ‖z‖ + ‖ξ‖) ^ 1)
    (hI : Integrable (fun z : Space ↦ (1 + ‖z‖) ^ 1) σ)
    (hA : ∀ z, 0 ≤ A z) (hqA : ∀ n a z ξ, ‖q n a z ξ‖ ≤ A z * japaneseBracket ξ)
    (hI₁ : Integrable (fun z ↦ A z * (2 * japaneseBracket z)) σ)
    (hI₃ : Integrable (fun z ↦ A z * (2 * japaneseBracket z) ^ 3) σ)
    (hM : 0 ≤ M) (hB : 0 ≤ B)
    {u v : ℕ → CT → ℂ} {R : ℕ → FT → ℂ} {α β H : ℕ → ℝ → ℝ} {h : ℕ → ℝ}
    (hu : ∀ n, ContDiff ℝ ∞ (u n)) (huc : ∀ n, HasCompactSupport (u n))
    (hv : ∀ n, ContDiff ℝ ∞ (v n)) (hvc : ∀ n, HasCompactSupport (v n))
    (hH : ∀ n, Measurable (H n)) (hα : ∀ n, Measurable (α n)) (hβ : ∀ n, Measurable (β n))
    (hαb : ∀ n a, |α n a| ≤ M) (hβb : ∀ n a, |β n a| ≤ M)
    (hh : ∀ n, 0 ≤ h n) (hh₀ : Tendsto h atTop (𝓝 0))
    (hHR : ∀ n (x : FT), R n x ≠ 0 → |H n x.1| ≤ h n)
    (hu₀ : Tendsto (fun n ↦ N (scalarSpatialFourier (u n))) atTop (𝓝 0)) :
    let U := fun n ↦ scalarSpatialFourier (u n)
    let V := fun n ↦ scalarSpatialFourier (v n)
    let W := fun n ↦ adjointCarrierSpatialDrift σ (q n)
    let Rneg := fun n (x : FT) ↦ (scalarBracketFrequency x.2)⁻¹ • R n x
    (∀ n, MemLp (Rneg n) 2 volume ∧ N (Rneg n) ≤ B) →
    (∀ n, N (V n) ≤ B) →
    (∀ n, scalarSpatialFourier (scalarTimeDeriv (u n)) + W n (U n) + (c + δ / 2) • U n =
      V n + (fun x : FT ↦ (H n x.1 * α n x.1) • R n x)) →
    (∀ n, scalarSpatialFourier (scalarTimeDeriv (v n)) + W n (V n) + (c - δ / 2) • V n =
      (fun x : FT ↦ (-β n x.1) • R n x)) →
    free_of_bounded_frequencies volume V := by
  intro U V W Rneg hR hVn he₁ he₂
  have hV (n : ℕ) := memLp_scalarSpatialFourier_test (hv n) (hvc n)
  refine ⟨hV, ⟨B, hVn⟩, fun r ↦ ?_⟩
  let K := max 1 (Real.sqrt (1 + (2 * Real.pi) ^ 2 * (max 0 r) ^ 2))
  have hK : 1 ≤ K := le_max_left 1 _
  obtain ⟨j, hj, hj₀, hj₁, hj₂, L, hL, hjL⟩ := exists_fixed_bracket_cutoff hK
  obtain ⟨D, _, hfixed⟩ := exists_lowActual_velocity_sq_le (c := c) (δ := δ)
    hK hj hj₀ hj₁ hj₂ hL hjL hC hσ hI hA hI₁ hI₃ hM
  let E : Set FT := {x | japaneseBracket x.2 ≤ r}
  have hplateau (x : FT) (hx : x ∈ E) : j (scalarBracketFrequency x.2) = 1 := by
    apply hj₁
    refine le_trans ?_ (le_max_right 1 (Real.sqrt (1 + (2 * Real.pi) ^ 2 * (max 0 r) ^ 2)))
    apply Real.sqrt_le_sqrt
    refine add_le_add le_rfl ?_
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_le_japaneseBracket _).trans
      ((show japaneseBracket x.2 ≤ r from hx).trans (le_max_right 0 r))) 2
  let F := fun n (x : FT) ↦ j (scalarBracketFrequency x.2) • V n x
  have hF (n : ℕ) : MemLp (F n) 2 volume :=
    (bounded_smul (hj.continuous.measurable.comp measurable_bracket)
      (hV n) zero_le_one (fun x : FT ↦ hj₀ (scalarBracketFrequency x.2))).1
  have hlim : Tendsto (fun n ↦ D * B * (N (U n) + h n * B)) atTop (𝓝 0) := by
    simpa only [zero_mul, add_zero, mul_zero] using
      (hu₀.add (hh₀.mul_const B)).const_mul (D * B)
  refine squeeze_zero (fun _ ↦ lpNorm_nonneg)
    (g := fun n ↦ Real.sqrt (D * B * (N (U n) + h n * B))) ?_ ?_
  · intro n
    have hle : N (E.indicator (V n)) ≤ N (F n) := by
      change lpNorm (E.indicator (V n)) 2 volume ≤ lpNorm (F n) 2 volume
      rw [← lpNorm_norm (hF n).aestronglyMeasurable]
      apply lpNorm_mono_real (hF n).norm
      intro x
      by_cases hx : x ∈ E
      · simp only [F, indicator_of_mem hx, hplateau x hx, one_smul, le_refl]
      · simp only [indicator_of_notMem hx, norm_zero, norm_nonneg]
    exact hle.trans (Real.le_sqrt_of_sq_le
      (hfixed (hskew n) (hq n) (hgrowth n) (hqA n) (hu n) (huc n) (hv n) (hvc n) (hH n) (hα n) (hβ n)
        (hαb n) (hβb n) (hh n) hB (hHR n) (hR n).1 (hR n).2 (hVn n) (he₁ n) (he₂ n)))
  · simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hlim

end

end NLW
