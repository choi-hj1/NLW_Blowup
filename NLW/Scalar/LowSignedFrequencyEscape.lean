module

public import NLW.Scalar.LowSignedWeylEvolution
public import NLW.Scalar.WeylGradientMeasure
public import NLW.Scalar.CarrierAverage
public import NLW.Scalar.CarrierResidualClosure

import all NLW.Scalar.AdjointGraphConvergence
import NLW.Oscillator.Existence
import all NLW.Scalar.AdjointEnergy
import all NLW.Scalar.AdjointPair
import all NLW.Scalar.CarrierCutoff
import all NLW.Scalar.PhysicalCarrierClosure
import all NLW.Scalar.AdjointLowSpacetime
import all NLW.Scalar.AdjointLowRealization
import all NLW.Scalar.CarrierResidualClosure
import all NLW.Acoustic.GraphAdjointExtension

/-! # Bounded-frequency escape in the low signed frame -/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology FourierTransform

namespace NLW

noncomputable section

local notation "CT" => ScalarCoordinates 3
local notation "FT" => ℝ × Space
local notation "N" => fun f : FT → ℂ ↦ lpNorm f 2 volume

private theorem add_free_of_bounded_frequencies
    {u v : ℕ → FT → ℂ} {τ : Measure FT}
    (hu : free_of_bounded_frequencies τ u) (hv : free_of_bounded_frequencies τ v) :
    free_of_bounded_frequencies τ (fun n ↦ u n + v n) := by
  obtain ⟨Bu, hBu⟩ := hu.2.1
  obtain ⟨Bv, hBv⟩ := hv.2.1
  refine ⟨fun n ↦ (hu.1 n).add (hv.1 n), ⟨Bu + Bv, fun n ↦
    (lpNorm_add_le (hu.1 n) (by norm_num)).trans (add_le_add (hBu n) (hBv n))⟩, ?_⟩
  intro R
  let E := {x : FT | japaneseBracket x.2 ≤ R}
  have hE : MeasurableSet E := measurableSet_le
    (lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd) measurable_const
  apply squeeze_zero (fun _ ↦ lpNorm_nonneg)
    (g := fun n ↦ lpNorm (E.indicator (u n)) 2 τ + lpNorm (E.indicator (v n)) 2 τ)
  · intro n
    change lpNorm (E.indicator (fun x ↦ u n x + v n x)) 2 τ ≤ _
    rw [Set.indicator_add]
    exact lpNorm_add_le ((hu.1 n).indicator hE.nullMeasurableSet) (by norm_num)
  · simpa only [add_zero] using (hu.2.2 R).add (hv.2.2 R)

private theorem integrable_low_signed_first_shift :
    Integrable (fun z : Space ↦ 2 * japaneseBracket z) highSignedShiftMeasure := by
  refine integrable_highSignedShiftMeasure_moment.mono'
    (lipschitzWith_japaneseBracket.continuous.measurable.const_mul 2).aestronglyMeasurable
    (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg zero_le_two (japaneseBracket_pos z).le), weylPairMoment, show
    (6 : ℝ) + |(-1 : ℝ) - -1| + |-1| = (7 : ℕ) by norm_num, Real.rpow_natCast]
  simpa only [pow_one] using
    pow_le_pow_right₀ (show 1 ≤ 2 * japaneseBracket z from
      (one_le_japaneseBracket z).trans (le_mul_of_one_le_left (japaneseBracket_pos z).le (by norm_num)))
      (show 1 ≤ (7 : ℕ) by decide)

/-- The physical displacement profile passes through the order-one metric
operator before the order-zero inverse frame acts on both inputs. Uniform
symbol bounds suffice on the full cutoff band, including scaled frequency zero. -/
theorem free_of_bounded_frequencies_lowSignedWeylPhysicalField_of_profiles
    {p : ℕ} {P g : ℝ → ℝ} (hP : Continuous P) (hg : Continuous g)
    {χ χ₀ : ℝ → ℝ} {θ H : ℕ → ℝ → ℝ} {b : ℕ → Fin 3 → CT → ℝ}
    {c δ : ℝ} {w : ℕ → CT → ℂ}
    {lam : ℕ → ℝ → Space → Space → ℝ} {ext : ℕ → ℝ → Space → ℝ}
    {B M C : ℝ} (hM : 0 ≤ M) (hC : 0 ≤ C) :
    let uv := fun n ↦ physicalCarrierAmplitudes p P g (H n) (θ n) (b n) c δ (w n)
    let U := fun n (x : FT) ↦ carrierP χ₀ (H n x.1) x.2 •
      physicalCarrierAngularProfile (fun y ↦ (uv n y).1) x
    let V := fun n (x : FT) ↦ carrierP χ₀ (H n x.1) x.2 •
      physicalCarrierAngularProfile (fun y ↦ (uv n y).2) x
    let q := fun n (x : ℝ × Space × Space) ↦
      highSignedShiftAmplitude (fun ξ ↦ (ext n x.1 ξ : ℂ))
        (fun y ξ ↦ ((lam n x.1 y ξ - ext n x.1 ξ : ℝ) : ℂ)) x.2.1 x.2.2
    let Q := fun n i j (x : ℝ × Space × Space) ↦
      lowSignedWeylFrameAmplitude p hP hg χ (θ n x.1) (H n x.1)
        (lam n x.1) (ext n x.1) i j x.2.1 x.2.2
    (∀ n, Measurable (U n)) → (∀ n, Measurable (V n)) →
    (∀ n, MemLp (U n) 2 volume) →
    (∀ n, MemLp (spatialFourierWeight 1 (U n)) 2 volume) →
    (∀ n, N (spatialFourierWeight 1 (U n)) ≤ B) →
    Tendsto (fun n ↦ N (U n)) atTop (𝓝 0) →
    free_of_bounded_frequencies volume V →
    (∀ n, Measurable (q n)) →
    (∀ n t z ξ, ‖q n (t, z, ξ)‖ ≤ M * japaneseBracket ξ) →
    (∀ n i j, Measurable (Q n i j)) →
    (∀ n i j t z ξ, ‖Q n i j (t, z, ξ)‖ ≤ C) →
    ∀ i, free_of_bounded_frequencies volume (fun n (x : FT) ↦
      lowSignedWeylPhysicalField p hP hg χ χ₀ (θ n) (H n) (b n) c δ (w n)
        (lam n) (ext n) i x.1 x.2) := by
  intro uv U V q Q hUm hVm hU hU₁ hB hU₀ hV hqm hq hQm hQ i
  let ν := highSignedShiftMeasure
  let Z := fun n ↦ timeWeylShiftIntegral ν (q n) (U n)
  let J := fun a : ℝ ↦ ∫ z, a * (2 * japaneseBracket z) ∂ν
  have hi (a : ℝ) : Integrable (fun z ↦ a * (2 * japaneseBracket z)) ν :=
    integrable_low_signed_first_shift.const_mul a
  have hj {a : ℝ} (ha : 0 ≤ a) : 0 ≤ J a :=
    integral_nonneg fun z ↦ mul_nonneg ha (mul_nonneg zero_le_two (japaneseBracket_pos z).le)
  rw [Measure.volume_eq_prod ℝ Space] at hU hU₁ hB hU₀ hV ⊢
  have hz : free_of_bounded_frequencies ((volume : Measure ℝ).prod volume) Z :=
    free_of_bounded_frequencies_timeWeylShiftIntegral_order_one hqm hUm
      (fun n ↦ .of_forall fun t ↦ .of_forall fun z ξ ↦ hq n t z ξ)
      (fun _ ↦ hi M) (hj hM) (fun _ ↦ le_rfl) hU hU₁ hB hU₀
  have hzero (j : Fin 2) {F : ℕ → FT → ℂ}
      (hf : free_of_bounded_frequencies ((volume : Measure ℝ).prod volume) F)
      (hfm : ∀ n, Measurable (F n)) :
      free_of_bounded_frequencies ((volume : Measure ℝ).prod volume)
        (fun n ↦ timeWeylShiftIntegral ν (Q n i j) (F n)) :=
    free_of_bounded_frequencies_timeWeylShiftIntegral_order_zero hf hfm
      (fun n ↦ hQm n i j) (fun n ↦ .of_forall fun t ↦ .of_forall fun z ξ ↦ hQ n i j t z ξ)
      (fun _ ↦ integrable_const C) (fun _ ↦ hi C) (integral_nonneg fun _ ↦ hC) (hj hC)
      (fun _ ↦ le_rfl) (fun _ ↦ le_rfl)
  have h := add_free_of_bounded_frequencies
    (hzero 0 hz (fun n ↦ measurable_timeWeylShiftIntegral (hqm n) (hUm n))) (hzero 1 hV hVm)
  convert h using 1
  funext n x
  simp only [lowSignedWeylPhysicalField, lowSignedWeylField, lowWeylTransform,
    Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rfl

private theorem time_deriv_smooth {u : CT → ℂ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (scalarTimeDeriv u) :=
  (hu.fderiv_right (by simp)).clm_apply contDiff_const

/-- The square of a fixed Fourier cutoff in the adjoint carrier pairing
controls the velocity by the unprojected displacement and the scale of the
first carrier source. The spatial residual uses its negative-order norm. -/
theorem lpNorm_fixed_carrier_velocity_sq_le
    {σ : Measure Space} [IsFiniteMeasure σ]
    {q : ℝ → Space → Space → ℂ} {A : Space → ℝ} {j : ℝ → ℝ} {K L C M δ c : ℝ}
    (hK : 1 ≤ K) (hj : ContDiff ℝ 2 j) (hj₀ : ∀ x, |j x| ≤ 1)
    (hj₁ : ∀ x, x ≤ K → j x = 1) (hj₂ : ∀ x, 2 * K ≤ x → j x = 0)
    (hL : 0 ≤ L) (hlog : ∀ x, |deriv (j ^ 2) x * x| ≤ L)
    (hC : 0 ≤ C) (hσ : σ.map (fun z ↦ -z) = σ)
    (hskew : ∀ a z ξ, star (q a (-z) ξ) = -q a z ξ)
    (hq : Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2))
    (hgrowth : ∀ a z ξ, ‖q a z ξ‖ ≤ C * (1 + ‖z‖ + ‖ξ‖) ^ 1)
    (hI : Integrable (fun z : Space ↦ (1 + ‖z‖) ^ 1) σ)
    (hA : ∀ z, 0 ≤ A z) (hqA : ∀ a z ξ, ‖q a z ξ‖ ≤ A z * japaneseBracket ξ)
    (hI₁ : Integrable (fun z ↦ A z * (2 * japaneseBracket z)) σ)
    (hI₃ : Integrable (fun z ↦ A z * (2 * japaneseBracket z) ^ 3) σ)
    (hM : 0 ≤ M) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {u v : CT → ℂ} {R : FT → ℂ} {α β H : ℝ → ℝ} {h B : ℝ},
      let U := scalarSpatialFourier u
      let V := scalarSpatialFourier v
      let W := adjointCarrierSpatialDrift σ q
      let S := fun x : FT ↦ (H x.1 * α x.1) • R x
      let T := fun x : FT ↦ (-β x.1) • R x
      let Rneg := fun x : FT ↦ (scalarBracketFrequency x.2)⁻¹ • R x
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
  intro u v R α β H h B U V W S T Rneg hu huc hv hvc hH hα hβ hαb hβb hh hB hHR hR hRn hVn he₁ he₂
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

private theorem norm_sq_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → ℂ} (hf : AEStronglyMeasurable f μ) :
    lpNorm f 2 μ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have he : lpNorm f 2 μ = (∫ x, ‖f x‖ ^ (2 : ℝ) ∂μ) ^ (2 : ℝ)⁻¹ := by
    simpa using lpNorm_eq_integral_norm_rpow_toReal (p := 2) (by norm_num) (by simp) hf
  rw [he, show (2 : ℝ)⁻¹ = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  simp_rw [Real.rpow_two]
  exact Real.sq_sqrt (integral_nonneg fun x ↦ sq_nonneg ‖f x‖)

/-- Apply carrier averaging on each spatial Fourier line and integrate in
frequency. The error uses only the joint displacement and time derivative norms. -/
theorem carrier_mean_mul_lpNorm_sq_le
    {g H θ : ℝ → ℝ} {T δ h B : ℝ} {U D : FT → ℂ}
    (hg : Continuous g) (hU : MemLp U 2 volume) (hD : MemLp D 2 volume)
    (hγ : MemLp (fun x : FT ↦ g (θ x.1) • U x) 2 volume)
    (hUc : ∀ ξ, ContDiff ℝ 1 (fun a ↦ U (a, ξ)))
    (hUs : ∀ ξ, HasCompactSupport (fun a ↦ U (a, ξ)))
    (hderiv : ∀ ξ a, deriv (fun t ↦ U (t, ξ)) a = D (a, ξ))
    (hH : ∀ a, HasDerivAt H (-δ * H a) a) (hH₀ : ∀ a, H a ≠ 0)
    (hθ : ∀ a, HasDerivAt θ (1 / H a) a)
    (hh : 0 ≤ h) (hmax : ∀ x, U x ≠ 0 → |H x.1| ≤ h)
    (hB : 0 ≤ B) (hJ : ∀ a, |carrierSquarePrimitive g T a| ≤ B) :
    carrierSquareMean g T * N U ^ 2 ≤
      N (fun x : FT ↦ g (θ x.1) • U x) ^ 2 +
        B * h * ((|δ| + 1) * N U ^ 2 + N D ^ 2) := by
  let G := fun x : FT ↦ g (θ x.1) • U x
  have hθc : Continuous θ := continuous_iff_continuousAt.mpr fun a ↦ (hθ a).continuousAt
  have hGξ (ξ : Space) : Continuous (fun a ↦ G (a, ξ)) :=
    (hg.comp hθc).smul (hUc ξ).continuous
  have hs (ξ : Space) : carrierSquareMean g T * (∫ a, ‖U (a, ξ)‖ ^ 2) ≤
      (∫ a, ‖G (a, ξ)‖ ^ 2) +
        B * h * ((|δ| + 1) * (∫ a, ‖U (a, ξ)‖ ^ 2) + ∫ a, ‖D (a, ξ)‖ ^ 2) := by
    have he := abs_carrier_average_error_le (E := ℂ) hg (hUc ξ) (hUs ξ)
      hH hH₀ hθ hh (fun a ha ↦ hmax (a, ξ) ha) hB hJ
    rw [norm_sq_integral (hGξ ξ).aestronglyMeasurable,
      norm_sq_integral (hUc ξ).continuous.aestronglyMeasurable,
      norm_sq_integral (hUc ξ).continuous_deriv_one.aestronglyMeasurable] at he
    simp_rw [hderiv ξ] at he
    linarith only [(neg_le_abs _).trans he]
  have hi {F : FT → ℂ} (hF : MemLp F 2 volume) :
      Integrable (fun x ↦ ‖F x‖ ^ 2) ((volume : Measure ℝ).prod (volume : Measure Space)) := by
    rw [← Measure.volume_eq_prod]
    exact hF.integrable_norm_pow (by decide)
  have hUi := (hi hU).integral_prod_right
  have hDi := (hi hD).integral_prod_right
  have hGi : Integrable (fun ξ : Space ↦ ∫ a : ℝ, ‖G (a, ξ)‖ ^ 2) volume :=
    (hi hγ).integral_prod_right
  have he := integral_mono (hUi.const_mul (carrierSquareMean g T))
    (hGi.add (((hUi.const_mul (|δ| + 1)).add hDi).const_mul (B * h))) hs
  change (∫ ξ, carrierSquareMean g T * (∫ a, ‖U (a, ξ)‖ ^ 2)) ≤
    ∫ ξ, (∫ a, ‖G (a, ξ)‖ ^ 2) + B * h *
      ((|δ| + 1) * (∫ a, ‖U (a, ξ)‖ ^ 2) + ∫ a, ‖D (a, ξ)‖ ^ 2) at he
  have hsum := integral_add hGi (((hUi.const_mul (|δ| + 1)).add hDi).const_mul (B * h))
  have hsum' := integral_add (hUi.const_mul (|δ| + 1)) hDi
  simp only [Pi.add_apply] at hsum hsum'
  rw [integral_const_mul, hsum, integral_const_mul, hsum', integral_const_mul,
    ← integral_prod_symm _ (hi hU), ← integral_prod_symm _ (hi hγ),
    ← integral_prod_symm _ (hi hD), ← Measure.volume_eq_prod] at he
  rw [norm_sq_integral hU.aestronglyMeasurable, norm_sq_integral hD.aestronglyMeasurable,
    norm_sq_integral hγ.aestronglyMeasurable]
  exact he

private theorem scalarSpatialFourier_eq_zero_of_slice {u : CT → ℂ} (x : FT)
    (hu : ∀ y : CT, y.1 = x.1 → u y = 0) :
    scalarSpatialFourier u x = 0 := by
  have he : u ∘ scalarSliceMap x.1 = 0 := funext fun y ↦ hu (scalarSliceMap x.1 y) rfl
  rw [scalarSpatialFourier, he, Real.fourier_eq']
  simp

private theorem projected_time_smooth {χ : ℝ → ℝ} {h δ : ℝ} {u : CT → ℂ}
    (hχ : ContDiff ℝ 2 χ) (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) (ξ : Space) :
    ContDiff ℝ 1 (fun a ↦ adjointLowFourier χ (carrierScale h δ) u (a, ξ)) := by
  let H := carrierScale h δ
  have hH : ContDiff ℝ 2 H := by unfold H carrierScale; fun_prop
  have hf : Continuous (fun a ↦ scalarSpatialFourier u (a, ξ)) :=
    continuous_iff_continuousAt.mpr fun a ↦ (hasDerivAt_scalarSpatialFourier_time hu huc a ξ).continuousAt
  have hft : Continuous (fun a ↦ scalarSpatialFourier (scalarTimeDeriv u) (a, ξ)) :=
    continuous_iff_continuousAt.mpr fun a ↦ (hasDerivAt_scalarSpatialFourier_time
      (time_deriv_smooth hu) (huc.fderiv_apply ℝ (1, 0)) a ξ).continuousAt
  have hk := hχ.comp (hH.mul (contDiff_const (c := scalarBracketFrequency ξ)))
  apply contDiff_one_iff_deriv.mpr
  refine ⟨fun a ↦ (hasDerivAt_adjointLowFourierTime (hχ.differentiable (by norm_num))
    hu huc a ξ).differentiableAt, ?_⟩
  rw [show deriv (fun a ↦ adjointLowFourier χ H u (a, ξ)) =
      fun a ↦ adjointLowFourierTime χ h δ u (a, ξ) from
    funext fun a ↦ (hasDerivAt_adjointLowFourierTime (hχ.differentiable (by norm_num))
      hu huc a ξ).deriv]
  exact (hk.continuous.smul hft).add ((hk.continuous_deriv (by norm_num)).smul hf)

private theorem projected_time_compact {χ H : ℝ → ℝ} {u : CT → ℂ}
    (huc : HasCompactSupport u) (ξ : Space) :
    HasCompactSupport (fun a ↦ adjointLowFourier χ H u (a, ξ)) := by
  refine HasCompactSupport.of_support_subset_isCompact (huc.image continuous_fst) ?_
  intro a ha
  by_contra hn
  apply ha
  have hf := scalarSpatialFourier_eq_zero_of_slice (u := u) (a, ξ) (fun x hx ↦
    image_eq_zero_of_notMem_tsupport fun hu ↦ hn ⟨x, hu, hx⟩)
  simp only [adjointLowFourier, hf, smul_zero]

/-- A compact sequence with the carrier closure bounds and vanishing original
displacement has vanishing projected and unprojected carrier displacement. -/
theorem tendsto_carrier_displacement_zero_of_compact_bounds
    {χ g : ℝ → ℝ} {θ : ℕ → ℝ → ℝ} {T δ K B : ℝ}
    {h : ℕ → ℝ} {u w : ℕ → CT → ℂ}
    (hg : Continuous g) (hperiod : Periodic g T) (hT : T ≠ 0)
    (hmean : 0 < carrierSquareMean g T) (hδ : 0 ≤ δ)
    (hK : 1 ≤ K) (hχ : ContDiff ℝ 2 χ) (hχb : ∀ a, χ a ∈ Icc (0 : ℝ) 1)
    (hone : ∀ a, a ≤ K → χ a = 1)
    (hh : ∀ n, 0 < h n) (hh₀ : Tendsto h atTop (𝓝 0))
    (hθ : ∀ n a, HasDerivAt (θ n) (carrierScale (h n) δ a)⁻¹ a)
    (hu : ∀ n, ContDiff ℝ ∞ (u n)) (huc : ∀ n, HasCompactSupport (u n))
    (huf : ∀ n (x : CT), x.1 < 0 → u n x = 0)
    (hw : ∀ n, ContDiff ℝ ∞ (w n)) (hwc : ∀ n, HasCompactSupport (w n))
    (hw₀ : Tendsto (fun n ↦ scalarL2Norm (w n)) atTop (𝓝 0)) :
    let H := fun n ↦ carrierScale (h n) δ
    let U := fun n ↦ adjointLowFourier χ (H n) (u n)
    let D := fun n ↦ adjointLowFourierTime χ (h n) δ (u n)
    let Q := fun n (x : FT) ↦ carrierQ (H n x.1) (adjointAngularFrequency x.2) •
      scalarSpatialFourier (u n) x
    let E := fun n (x : FT) ↦ scalarSpatialFourier (w n) x - g (θ n x.1) • U n x
    (∀ n, MemLp (Q n) 2 volume ∧ N (Q n) ≤ B) →
    (∀ n, MemLp (D n) 2 volume ∧ N (D n) ≤ B) →
    (∀ n, N (U n) ≤ B) →
    (∀ n, MemLp (E n) 2 volume ∧ N (E n) ≤ B * h n) →
    Tendsto (fun n ↦ N (U n)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ N (scalarSpatialFourier (u n))) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ scalarL2Norm (u n)) atTop (𝓝 0) := by
  intro H U D Q E hQ hD hUb hE
  have hH (n : ℕ) : Continuous (H n) := by unfold H carrierScale; fun_prop
  have hχa (a : ℝ) : |χ a| ≤ 1 := by rw [abs_of_nonneg (hχb a).1]; exact (hχb a).2
  have hU (n : ℕ) := memLp_adjointLowFourier_test hχ.continuous.measurable (hH n).measurable
    hχa (hu n) (huc n)
  let W := fun n ↦ scalarSpatialFourier (w n)
  let G := fun n (x : FT) ↦ g (θ n x.1) • U n x
  have hWU (n : ℕ) : MemLp (W n) 2 volume := memLp_scalarSpatialFourier_test (hw n) (hwc n)
  have hG (n : ℕ) : MemLp (G n) 2 volume := by
    rw [show G n = W n - E n by ext x; exact (sub_sub_cancel _ _).symm]
    exact (hWU n).sub (hE n).1
  have hW₀ : Tendsto (fun n ↦ N (W n)) atTop (𝓝 0) := by
    simpa only [W, fun n ↦ carrier_plancherel_lpNorm (hw n) (hwc n)] using hw₀
  have hG₀ : Tendsto (fun n ↦ N (G n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ lpNorm_nonneg) (g := fun n ↦ N (W n) + B * h n) ?_ ?_
    · intro n
      rw [show G n = W n - E n by ext x; exact (sub_sub_cancel _ _).symm]
      exact (lpNorm_sub_le (hWU n) (by norm_num)).trans (add_le_add le_rfl (hE n).2)
    · simpa only [mul_zero, add_zero] using hW₀.add (hh₀.const_mul B)
  have hfwd (n : ℕ) (x : FT) (hn : scalarSpatialFourier (u n) x ≠ 0) : 0 ≤ x.1 := by
    by_contra! hx
    exact hn (scalarSpatialFourier_eq_zero_of_slice x (fun y hy ↦ huf n y (hy.symm ▸ hx)))
  have hbound (n : ℕ) (x : FT) (hx : scalarSpatialFourier (u n) x ≠ 0) :
      H n x.1 ∈ Icc 0 (h n) :=
    carrierScale_mem_Icc (hh n).le hδ (hfwd n x hx)
  obtain ⟨J, hJ, hJb⟩ := exists_bound_carrierSquarePrimitive hg hperiod hT
  let C := J * ((|δ| + 1) * B ^ 2 + B ^ 2)
  have hUB (n : ℕ) : N (U n) ^ 2 ≤ (N (G n) ^ 2 + C * h n) / carrierSquareMean g T := by
    apply (le_div_iff₀ hmean).mpr
    rw [mul_comm]
    have he := carrier_mean_mul_lpNorm_sq_le hg (hU n) (hD n).1 (hG n)
      (projected_time_smooth hχ (hu n) (huc n)) (projected_time_compact (huc n))
      (fun ξ a ↦ (hasDerivAt_adjointLowFourierTime (hχ.differentiable (by norm_num))
        (hu n) (huc n) a ξ).deriv)
      (hasDerivAt_carrierScale (h n) δ) (fun a ↦ (mul_pos (hh n) (Real.exp_pos _)).ne')
      (fun a ↦ by simpa only [one_div] using hθ n a) (hh n).le
      (fun x hx ↦ by
        have hx' : scalarSpatialFourier (u n) x ≠ 0 :=
          fun hz ↦ hx (by simp [adjointLowFourier, hz])
        have hb := hbound n x hx'
        rw [abs_of_nonneg hb.1]
        exact hb.2)
      hJ hJb
    refine he.trans (add_le_add le_rfl ?_)
    calc
      _ ≤ J * h n * ((|δ| + 1) * B ^ 2 + B ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ lpNorm_nonneg (hUb n) 2) (by positivity))
          (pow_le_pow_left₀ lpNorm_nonneg (hD n).2 2)) (mul_nonneg hJ (hh n).le)
      _ = C * h n := by dsimp only [C]; ring
  have hlim : Tendsto (fun n ↦ (N (G n) ^ 2 + C * h n) / carrierSquareMean g T) atTop (𝓝 0) := by
    simpa using ((hG₀.pow 2).add (hh₀.const_mul C)).div_const (carrierSquareMean g T)
  have hU₀ : Tendsto (fun n ↦ N (U n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ Real.le_sqrt_of_sq_le (hUB n)) ?_
    simpa only [Real.sqrt_zero, Function.comp_def] using
      (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hlim
  have hu₀ : Tendsto (fun n ↦ N (scalarSpatialFourier (u n))) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ lpNorm_nonneg)
      (g := fun n ↦ N (U n) + (Real.sqrt 2 * B) * h n) (fun n ↦ ?_) ?_
    swap
    · simpa only [mul_zero, add_zero] using hU₀.add (hh₀.const_mul (Real.sqrt 2 * B))
    let F := fun x : FT ↦ scalarSpatialFourier (u n) x - U n x
    have hF : AEStronglyMeasurable F volume :=
      ((measurable_scalarSpatialFourier (hu n).continuous).sub
        ((hχ.continuous.measurable.comp (((hH n).measurable.comp measurable_fst).mul
          measurable_bracket)).smul (measurable_scalarSpatialFourier (hu n).continuous))).aestronglyMeasurable
    have hc := mul_bound (hQ n).1 hF (mul_nonneg (Real.sqrt_nonneg _) (hh n).le)
      (fun x ↦ by
        by_cases hx : scalarSpatialFourier (u n) x = 0
        · simp [F, U, adjointLowFourier, Q, hx]
        have he : F x = (1 - carrierP χ (H n x.1) (adjointAngularFrequency x.2)) •
            scalarSpatialFourier (u n) x := by
          rw [sub_smul, one_smul]
          simp only [F, U, adjointLowFourier, carrierP, japaneseBracket_adjointAngularFrequency]
        dsimp only [Q]
        rw [he, norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_of_nonneg
          (carrierQ_pos_le_bracket _ _).1.le, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (abs_one_sub_carrierP_le_scale (hbound n x hx).1
          (hbound n x hx).2 hK hχb hone _) (norm_nonneg _))
    exact (lpNorm_le_lpNorm_add_lpNorm_sub' (hU n) (by norm_num)).trans
      (add_le_add le_rfl (hc.2.trans ((mul_le_mul_of_nonneg_left (hQ n).2
        (mul_nonneg (Real.sqrt_nonneg _) (hh n).le)).trans_eq (by ring))))
  exact ⟨hU₀, hu₀, by
    simpa only [fun n ↦ carrier_plancherel_lpNorm (hu n) (huc n)] using hu₀⟩

private theorem exists_fixed_bracket_cutoff {K : ℝ} (hK : 1 ≤ K) :
    ∃ j : ℝ → ℝ, ContDiff ℝ 2 j ∧ (∀ x, |j x| ≤ 1) ∧
      (∀ x ≤ K, j x = 1) ∧ (∀ x, 2 * K ≤ x → j x = 0) ∧
      ∃ L : ℝ, 0 ≤ L ∧ ∀ x, |deriv (j ^ 2) x * x| ≤ L := by
  have hKp : 0 < K := zero_lt_one.trans_le hK
  let j : ℝ → ℝ := fun x ↦ 1 - Real.smoothTransition ((x - K) / K)
  have hj : ContDiff ℝ ∞ j :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))
  have hj₁ (x : ℝ) (hx : x ≤ K) : j x = 1 := by
    simp only [j, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hKp.le), sub_zero]
  have hj₂ (x : ℝ) (hx : 2 * K ≤ x) : j x = 0 := by
    change 1 - Real.smoothTransition ((x - K) / K) = 0
    rw [Real.smoothTransition.one_of_one_le ((le_div_iff₀ hKp).2 (by linarith)), sub_self]
  have hb (x : ℝ) : |j x| ≤ 1 := by
    have h0 := Real.smoothTransition.nonneg ((x - K) / K)
    have h1 := Real.smoothTransition.le_one ((x - K) / K)
    change |1 - Real.smoothTransition ((x - K) / K)| ≤ 1
    rw [abs_of_nonneg (sub_nonneg.mpr h1)]
    exact sub_le_self _ h0
  have hc : Continuous (fun x ↦ deriv (j ^ 2) x * x) :=
    ((hj.pow 2).continuous_deriv (by simp)).mul continuous_id
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := K) (b := 2 * K)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨j, hj.of_le (by simp), hb, hj₁, hj₂, max 0 L, le_max_left _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ Icc K (2 * K)
  · exact (by simpa only [Real.norm_eq_abs] using hL x hx : |deriv (j ^ 2) x * x| ≤ L).trans
      (le_max_right _ _)
  have hd : deriv (j ^ 2) x = 0 := by
    have hout : x < K ∨ 2 * K < x := by
      by_contra! h
      exact hx ⟨h.1, h.2⟩
    rcases hout with hx | hx
    · have he : j ^ 2 =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) :=
        (gt_mem_nhds hx).mono fun y hy ↦ by simp [hj₁ y hy.le]
      rw [he.deriv_eq, deriv_const]
    · have he : j ^ 2 =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
        (lt_mem_nhds hx).mono fun y hy ↦ by simp [hj₂ y hy.le]
      rw [he.deriv_eq, deriv_const]
  simp only [hd, zero_mul, abs_zero, le_max_left]

/-- Fixed-band velocity escape for a sequence of compact carrier solutions
with uniformly controlled negative-order sources. The bound on the scale
is needed only on the support of the source. -/
theorem free_of_bounded_frequencies_carrier_velocity
    {σ : Measure Space} [IsFiniteMeasure σ]
    {q : ℝ → Space → Space → ℂ} {A : Space → ℝ} {C M δ c B : ℝ}
    (hC : 0 ≤ C) (hσ : σ.map (fun z ↦ -z) = σ)
    (hskew : ∀ a z ξ, star (q a (-z) ξ) = -q a z ξ)
    (hq : Measurable (fun p : ℝ × Space × Space ↦ q p.1 p.2.1 p.2.2))
    (hgrowth : ∀ a z ξ, ‖q a z ξ‖ ≤ C * (1 + ‖z‖ + ‖ξ‖) ^ 1)
    (hI : Integrable (fun z : Space ↦ (1 + ‖z‖) ^ 1) σ)
    (hA : ∀ z, 0 ≤ A z) (hqA : ∀ a z ξ, ‖q a z ξ‖ ≤ A z * japaneseBracket ξ)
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
    let W := adjointCarrierSpatialDrift σ q
    let Rneg := fun n (x : FT) ↦ (scalarBracketFrequency x.2)⁻¹ • R n x
    (∀ n, MemLp (Rneg n) 2 volume ∧ N (Rneg n) ≤ B) →
    (∀ n, N (V n) ≤ B) →
    (∀ n, scalarSpatialFourier (scalarTimeDeriv (u n)) + W (U n) + (c + δ / 2) • U n =
      V n + (fun x : FT ↦ (H n x.1 * α n x.1) • R n x)) →
    (∀ n, scalarSpatialFourier (scalarTimeDeriv (v n)) + W (V n) + (c - δ / 2) • V n =
      (fun x : FT ↦ (-β n x.1) • R n x)) →
    free_of_bounded_frequencies volume V := by
  intro U V W Rneg hR hVn he₁ he₂
  have hV (n : ℕ) := memLp_scalarSpatialFourier_test (hv n) (hvc n)
  refine ⟨hV, ⟨B, hVn⟩, fun r ↦ ?_⟩
  let K := max 1 (Real.sqrt (1 + (2 * Real.pi) ^ 2 * (max 0 r) ^ 2))
  have hK : 1 ≤ K := le_max_left 1 _
  obtain ⟨j, hj, hj₀, hj₁, hj₂, L, hL, hjL⟩ := exists_fixed_bracket_cutoff hK
  obtain ⟨D, _, hfixed⟩ := lpNorm_fixed_carrier_velocity_sq_le (c := c) (δ := δ)
    hK hj hj₀ hj₁ hj₂ hL hjL hC hσ hskew hq hgrowth hI hA hqA hI₁ hI₃ hM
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
      (hfixed (hu n) (huc n) (hv n) (hvc n) (hH n) (hα n) (hβ n)
        (hαb n) (hβb n) (hh n) hB (hHR n) (hR n).1 (hR n).2 (hVn n) (he₁ n) (he₂ n)))
  · simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto (0 : ℝ)).comp hlim

private theorem free_of_bounded_frequencies_projected_angular_velocity
    {χ : ℝ → ℝ} {H : ℕ → ℝ → ℝ} {v : ℕ → CT → ℂ}
    (hχ : Measurable χ) (hχb : ∀ a, |χ a| ≤ 1) (hH : ∀ n, Measurable (H n))
    (hv : free_of_bounded_frequencies volume (fun n ↦ scalarSpatialFourier (v n))) :
    free_of_bounded_frequencies volume (fun n (x : FT) ↦
      carrierP χ (H n x.1) x.2 • physicalCarrierAngularProfile (v n) x) := by
  let V := fun n ↦ scalarSpatialFourier (v n)
  let F := fun n (x : FT) ↦ carrierP χ (H n x.1) x.2 • physicalCarrierAngularProfile (v n) x
  have hm (n : ℕ) : Measurable (fun x : FT ↦ χ (H n x.1 * scalarBracketFrequency x.2)) :=
    hχ.comp (((hH n).comp measurable_fst).mul measurable_bracket)
  have hn (n : ℕ) : MemLp (F n) 2 volume ∧ N (F n) ≤ N (V n) := by
    have he := physicalCarrierAngularProfile_weight (v n) (fun a ξ ↦ carrierP χ (H n a) ξ)
    simp only [carrierP, japaneseBracket_adjointAngularFrequency] at he
    obtain ⟨hp, hpN⟩ := bounded_smul (hm n) (hv.1 n) zero_le_one
      (fun x : FT ↦ hχb (H n x.1 * scalarBracketFrequency x.2))
    exact ⟨he.1.mpr hp, he.2.le.trans (hpN.trans_eq (one_mul _))⟩
  obtain ⟨B, hB⟩ := hv.2.1
  refine ⟨fun n ↦ (hn n).1, ⟨B, fun n ↦ (hn n).2.trans (hB n)⟩, fun r ↦ ?_⟩
  let E : Set FT := {x | japaneseBracket x.2 ≤ r}
  let E' : Set FT := {x | japaneseBracket x.2 ≤ (1 + (2 * Real.pi)⁻¹) * r}
  have hE' : MeasurableSet E' := measurableSet_le
    (lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd) measurable_const
  refine squeeze_zero (fun _ ↦ lpNorm_nonneg) (g := fun n ↦ N (E'.indicator (V n))) ?_
    (hv.2.2 _)
  intro n
  let m := fun a (ξ : Space) ↦ if japaneseBracket ξ ≤ r then carrierP χ (H n a) ξ else 0
  have he := physicalCarrierAngularProfile_weight (v n) m
  have hleft : (fun x : FT ↦ m x.1 x.2 • physicalCarrierAngularProfile (v n) x) =
      E.indicator (F n) := by
    funext x
    by_cases hx : japaneseBracket x.2 ≤ r <;> simp [m, E, F, hx]
  have hright : (fun x : FT ↦ m x.1 (adjointAngularFrequency x.2) • V n x) =
      fun x : FT ↦ (if scalarBracketFrequency x.2 ≤ r then χ (H n x.1 * scalarBracketFrequency x.2)
        else 0) • (E'.indicator (V n)) x := by
    funext x
    simp only [m, japaneseBracket_adjointAngularFrequency, carrierP]
    split_ifs with hx
    · have hmem : x ∈ E' := (bracket_comparison x).trans
        (mul_le_mul_of_nonneg_left hx (by positivity))
      rw [indicator_of_mem hmem]
    · simp only [zero_smul]
  rw [hleft, hright] at he
  rw [he.2]
  have hf := bounded_smul ((hm n).ite (measurableSet_le measurable_bracket measurable_const)
      measurable_const) ((hv.1 n).indicator hE'.nullMeasurableSet) zero_le_one
    (fun x : FT ↦ by
      change |(if scalarBracketFrequency x.2 ≤ r then χ (H n x.1 * scalarBracketFrequency x.2)
        else 0)| ≤ 1
      split_ifs <;> simp only [hχb, abs_zero, zero_le_one])
  exact hf.2.trans_eq (one_mul _)

private theorem angular_carrier_profile_measurable
    {χ H : ℝ → ℝ} {u : CT → ℂ} (hχ : Measurable χ) (hH : Measurable H)
    (hu : Continuous u) :
    Measurable (fun x : FT ↦ carrierP χ (H x.1) x.2 • physicalCarrierAngularProfile u x) := by
  have hm : Measurable (fun x : FT ↦ carrierP χ (H x.1) x.2) := measurable_carrierP hχ hH
  exact hm.smul (measurable_const.smul
    ((measurable_scalarSpatialFourier hu).comp adjointAngularCoordinates.symm.measurable))

/-- Compact adjoint tests with vanishing displacement yield a strongly
vanishing low displacement profile and a low velocity profile that escapes
every bounded spatial frequency set. -/
theorem compact_low_carrier_frequency_escape
    {p : ℕ} {P g : ℝ → ℝ} (hp : 1 < p) (ho : Odd p)
    (hP : ∀ a, HasDerivAt P (g a) a) (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a)
    (h₀ : P 0 ≠ 0) {T : ℝ} (hT : 0 < T) (hperiod : Periodic g T)
    {b₀ : Fin 3 → ℝ → ℝ} {d : Fin 3 → CT → ℝ} {S : Set Space} {J : ℝ}
    (hS : IsCompact S) (hJ : 0 ≤ J)
    (hb₀ : ∀ i, ContDiff ℝ ∞ (b₀ i)) (hd : ∀ i, ContDiff ℝ ∞ (d i))
    (hds : ∀ i a, tsupport (d i ∘ scalarSliceMap a) ⊆ S)
    (hbc : ∀ i a, |b₀ i a| ≤ J)
    (hdj : ∀ i a j, j ≤ 8 → ∀ y, ‖iteratedFDeriv ℝ j (d i ∘ scalarSliceMap a) y‖ ≤ J)
    {χ : ℝ → ℝ} {K δ c L M B : ℝ}
    (hK : 1 ≤ K) (hχ : ContDiff ℝ 2 χ) (hχb : ∀ a, χ a ∈ Icc (0 : ℝ) 1)
    (hone : ∀ a, a ≤ K → χ a = 1) (hzero : ∀ a, 2 * K ≤ a → χ a = 0)
    (hL : 0 ≤ L) (hlog : ∀ a, |deriv χ a * a| ≤ L) (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    {h : ℕ → ℝ} {θ : ℕ → ℝ → ℝ} {m : ℕ → Fin 3 → Fin 3 → CT → ℝ}
    {W₀ : ℕ → CT → ℝ} {w : ℕ → CT → ℂ}
    (hh : ∀ n, 0 < h n) (hh₁ : ∀ n, h n ≤ 1) (hh₀ : Tendsto h atTop (𝓝 0))
    (hθ : ∀ n a, HasDerivAt (θ n) (carrierScale (h n) δ a)⁻¹ a)
    (hm : ∀ n i j, ContDiff ℝ ∞ (m n i j)) (hmM : ∀ n i j x, |m n i j x| ≤ M)
    (hW₀ : ∀ n, ContDiff ℝ ∞ (W₀ n)) (hW₀M : ∀ n x, |W₀ n x| ≤ M)
    (hw : ∀ n, ContDiff ℝ ∞ (w n)) (hwc : ∀ n, HasCompactSupport (w n))
    (hwf : ∀ n (x : CT), x.1 < 0 → w n x = 0)
    (hw₀ : Tendsto (fun n ↦ scalarL2Norm (w n)) atTop (𝓝 0)) :
    let H := fun n ↦ carrierScale (h n) δ
    let b : Fin 3 → CT → ℝ := fun i x ↦ b₀ i x.1 + d i x
    let f := fun n ↦ scalarShiftedOperator b (m n)
      (fun x ↦ (H n x.1)⁻¹ ^ 2 * ((p : ℝ) * P (θ n x.1) ^ (p - 1)) + W₀ n x) c (w n)
    let u := fun n x ↦ (physicalCarrierAmplitudes p P g (H n) (θ n) b c δ (w n) x).1
    let v := fun n x ↦ (physicalCarrierAmplitudes p P g (H n) (θ n) b c δ (w n) x).2
    let W := fun n (z : FT) ↦ scalarBracketFrequency z.2 • scalarSpatialFourier (w n) z
    let Z := fun n (z : FT) ↦ carrierQ (H n z.1) (adjointAngularFrequency z.2) •
      scalarSpatialFourier (fun x ↦ H n x.1 • scalarTransport b (w n) x) z
    let U := fun n (x : FT) ↦ carrierP χ (H n x.1) x.2 • physicalCarrierAngularProfile (u n) x
    let V := fun n (x : FT) ↦ carrierP χ (H n x.1) x.2 • physicalCarrierAngularProfile (v n) x
    (∀ n, MemLp (Z n) 2 volume) → (∀ n, N (W n) ≤ B) →
    (∀ n, N (Z n) ≤ B) → (∀ n, scalarL2Norm (f n) ≤ B) →
    (∀ n, Measurable (U n)) ∧ (∀ n, Measurable (V n)) ∧ (∀ n, MemLp (U n) 2 volume) ∧
      (∀ n, MemLp (spatialFourierWeight 1 (U n)) 2 volume) ∧
      (∃ C : ℝ, ∀ n, N (spatialFourierWeight 1 (U n)) ≤ C) ∧
      Tendsto (fun n ↦ N (U n)) atTop (𝓝 0) ∧ free_of_bounded_frequencies volume V := by
  intro H b f u v W Z U V hZ hWB hZB hfB
  obtain ⟨C, hC, hclose⟩ := physical_carrier_closure (c := c)
    hp ho hP hg h₀ hS hJ hb₀ hd hds hbc hdj hK hχ hχb hone hzero hL hlog hM hδ
  have hc n := hclose (hh n) (hh₁ n) hB (hθ n) (hm n) (hmM n) (hW₀ n) (hW₀M n)
    (hw n) (hwc n) (hwf n) (hZ n) (hWB n) (hZB n) (hfB n)
  have hH (n : ℕ) : ContDiff ℝ ∞ (H n) := by unfold H carrierScale; fun_prop
  have hHp (n : ℕ) (a : ℝ) : 0 < H n a := mul_pos (hh n) (Real.exp_pos _)
  have hθc (n : ℕ) : ContDiff ℝ ∞ (θ n) := by
    apply contDiff_infty_iff_deriv.mpr
    refine ⟨fun a ↦ (hθ n a).differentiableAt, ?_⟩
    rw [show deriv (θ n) = fun a ↦ (H n a)⁻¹ from funext fun a ↦ (hθ n a).deriv]
    exact (hH n).inv (fun a ↦ (hHp n a).ne')
  obtain ⟨hPc, hgc⟩ := oscillator_contDiff hP hg
  have hb (i : Fin 3) : ContDiff ℝ ∞ (b i) := ((hb₀ i).comp contDiff_fst).add (hd i)
  have hs (n : ℕ) := physical_carrier_amplitudes_smooth_support (c := c) (δ := δ)
    hP hg (hH n) (fun a ↦ (hHp n a).ne') (hθc n) hb (hw n)
  have hu : ∀ n, ContDiff ℝ ∞ (u n) := fun n ↦ (hs n).1.1
  have hv : ∀ n, ContDiff ℝ ∞ (v n) := fun n ↦ (hs n).2.1
  have huc : ∀ n, HasCompactSupport (u n) := fun n ↦ (hc n).1
  have hvc : ∀ n, HasCompactSupport (v n) := fun n ↦ (hc n).2.1
  have huf (n : ℕ) (x : CT) (hx : x.1 < 0) : u n x = 0 :=
    image_eq_zero_of_notMem_tsupport fun ht ↦
      (not_le_of_gt hx) (forward_tsupport (hwf n) ((hs n).1.2 ht))
  have hmean : 0 < carrierSquareMean g T :=
    carrierSquareMean_pos hgc.continuous hperiod hT (by
      by_contra! he
      have hz := (hg 0).deriv
      rw [show g = fun _ ↦ 0 from funext he, deriv_const] at hz
      exact (pow_ne_zero _ h₀) (neg_eq_zero.mp hz.symm))
  have hχa (a : ℝ) : |χ a| ≤ 1 := by rw [abs_of_nonneg (hχb a).1]; exact (hχb a).2
  have hbound (n : ℕ) :
      N (fun x : FT ↦ carrierQ (H n x.1) (adjointAngularFrequency x.2) • scalarSpatialFourier (u n) x) +
      scalarL2Norm (v n) +
      N (fun x : FT ↦ scalarBracketFrequency x.2 • adjointLowFourier χ (H n) (u n) x) +
      N (adjointLowFourierTime χ (h n) δ (u n)) ≤ C * B := (hc n).2.2.2.2.2.2.1
  have hsp (n : ℕ) := (hc n).2.2.2.1
  have hQ (n : ℕ) := (hc n).2.2.1
  have hD (n : ℕ) := (hc n).2.2.2.2.1
  have hE (n : ℕ) := (hc n).2.2.2.2.2.1
  have hEn (n : ℕ) := (hc n).2.2.2.2.2.2.2
  have hDpos (n : ℕ) : 0 ≤ N (adjointLowFourierTime χ (h n) δ (u n)) := lpNorm_nonneg
  have hQpos (n : ℕ) : 0 ≤ N (fun x : FT ↦ carrierQ (H n x.1)
      (adjointAngularFrequency x.2) • scalarSpatialFourier (u n) x) := lpNorm_nonneg
  have hSpPos (n : ℕ) : 0 ≤ N (fun x : FT ↦ scalarBracketFrequency x.2 •
      adjointLowFourier χ (H n) (u n) x) := lpNorm_nonneg
  have hSpB (n : ℕ) : N (fun x : FT ↦ scalarBracketFrequency x.2 •
      adjointLowFourier χ (H n) (u n) x) ≤ C * B := by
    linarith only [hbound n, scalarL2Norm_nonneg (v n), hDpos n, hQpos n]
  have hlowB (n : ℕ) : N (adjointLowFourier χ (H n) (u n)) ≤ C * B := by
    have hle := lpNorm_mono_real (f := adjointLowFourier χ (H n) (u n)) (hsp n).norm
      (fun x ↦ by
        rw [norm_smul, Real.norm_of_nonneg (frequency_bracket_pos x).le]
        exact le_mul_of_one_le_left (norm_nonneg _) (one_le_bracket x))
    rw [lpNorm_norm (hsp n).aestronglyMeasurable] at hle
    exact hle.trans (hSpB n)
  have hdisp := tendsto_carrier_displacement_zero_of_compact_bounds hgc.continuous hperiod hT.ne'
    hmean hδ hK hχ hχb hone hh hh₀ hθ hu huc huf hw hwc hw₀
    (fun n ↦ ⟨hQ n, by linarith only [hbound n, scalarL2Norm_nonneg (v n), hDpos n, hSpPos n]⟩)
    (fun n ↦ ⟨hD n, by linarith only [hbound n, scalarL2Norm_nonneg (v n), hQpos n, hSpPos n]⟩)
    hlowB (fun n ↦ ⟨hE n, (hEn n).trans_eq (by ring)⟩)
  let α := fun n a ↦ oscillatorAlpha p * P (θ n a) / smallHillEnergy p P g
  let β := fun n a ↦ g (θ n a) / smallHillEnergy p P g
  let E₀ := smallHillEnergy p P g
  have hE₀ := smallHillEnergy_pos hp ho hP hg h₀
  have hα₀ : 0 ≤ oscillatorAlpha p :=
    (div_pos zero_lt_two (sub_pos.mpr (by exact_mod_cast hp : (1 : ℝ) < p))).le
  let Q := max (oscillatorAlpha p * max 1 (E₀ / oscillatorAlpha p) / E₀) (Real.sqrt E₀ / E₀)
  have hQ₀ : 0 ≤ Q := (div_nonneg (Real.sqrt_nonneg _) hE₀.le).trans (le_max_right _ _)
  have hαb (n a) : |α n a| ≤ Q := by
    simp only [α, abs_div, abs_mul, abs_of_nonneg hα₀, abs_of_pos hE₀]
    exact (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (carrier_oscillator_bounds hp ho hP hg (θ n a)).2 hα₀)
      hE₀.le).trans (le_max_left _ _)
  have hβb (n a) : |β n a| ≤ Q := by
    simp only [β, abs_div, abs_of_pos hE₀]
    exact (div_le_div_of_nonneg_right (carrier_oscillator_bounds hp ho hP hg (θ n a)).1
      hE₀.le).trans (le_max_right _ _)
  let q := adjointTransportWeylAmplitude (adjointTransportShiftDensity b₀ d)
  let A := 3 * (2 * Real.pi) * max J (compactFourierDecayConstant 4 S * J)
  let σ := adjointTransportShiftMeasure
  have hA₀ : 0 ≤ A := mul_nonneg (by positivity) (hJ.trans (le_max_left _ _))
  have hqm : Measurable (fun x : ℝ × Space × Space ↦ q x.1 x.2.1 x.2.2) := by
    apply Finset.measurable_sum
    intro i _
    exact ((measurable_shiftDensity (fun j ↦ (hb₀ j).continuous.measurable)
      (fun j ↦ (hd j).continuous) i).comp
        (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul
      ((show Continuous (adjointSpatialDerivativeSymbol i) from by
          unfold adjointSpatialDerivativeSymbol
          fun_prop).measurable.comp (measurable_snd.comp measurable_snd))
  have hqA : ∀ a z ξ, ‖q a z ξ‖ ≤ A * japaneseBracket ξ :=
    transport_amplitude_bound (hJ.trans (le_max_left _ _)) (norm_shiftDensity_le hS hd hds hbc hdj)
  have hqg (a : ℝ) (z ξ : Space) : ‖q a z ξ‖ ≤ A * (1 + ‖z‖ + ‖ξ‖) ^ 1 := by
    rw [pow_one]
    refine (hqA a z ξ).trans (mul_le_mul_of_nonneg_left ?_ hA₀)
    have hh := japaneseBracket_add_le (0 : Space) ξ
    simp [japaneseBracket] at hh ⊢
    linarith [norm_nonneg z]
  have hbr (z : Space) : japaneseBracket z ≤ japaneseBracket z ^ 3 := by
    simpa only [pow_one] using pow_le_pow_right₀ (one_le_japaneseBracket z) (by decide : 1 ≤ 3)
  have hi₀ : Integrable (fun z : Space ↦ (1 + ‖z‖) ^ 1) σ := by
    refine (shiftMeasure_bracket_cube.const_mul 2).mono' (by fun_prop) (.of_forall fun z ↦ ?_)
    rw [pow_one, Real.norm_of_nonneg (by positivity)]
    linarith [one_le_japaneseBracket z, norm_le_japaneseBracket z, hbr z]
  have hi₁ : Integrable (fun z ↦ A * (2 * japaneseBracket z)) σ := by
    refine (shiftMeasure_bracket_cube.const_mul (2 * A)).mono'
      ((lipschitzWith_japaneseBracket.continuous.measurable.const_mul 2).const_mul A).aestronglyMeasurable
      (.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg hA₀ (mul_nonneg zero_le_two (japaneseBracket_pos z).le)),
      ← mul_assoc, mul_comm A 2]
    exact mul_le_mul_of_nonneg_left (hbr z) (mul_nonneg zero_le_two hA₀)
  have hi₃ : Integrable (fun z ↦ A * (2 * japaneseBracket z) ^ 3) σ := by
    simpa only [mul_pow, ← mul_assoc] using shiftMeasure_bracket_cube.const_mul (A * 2 ^ 3)
  let r := fun n ↦ scalarDivergenceOperator (m n) (w n) +
    (fun x ↦ (W₀ n x + δ ^ 2 / 4) • w n x) - f n
  let F := fun n x ↦ (W₀ n x + δ ^ 2 / 4) • w n x - f n x
  let G := fun n (i : Fin 3) (x : CT) ↦ ∑ j, m n i j x • scalarSpatialDeriv j (w n) x
  have hflux n := carrier_residual_flux (δ := δ) hPc (hH n) (fun a ↦ (hHp n a).ne')
    (hθc n) hb hM (hm n) (hmM n) (hW₀ n) (hW₀M n) (hw n) (hwc n) (hWB n) (hfB n)
  have hr (n : ℕ) : r n = F n - ∑ i, scalarSpatialDeriv i (G n i) := (hflux n).2.2.2.2.1
  have hrt (n : ℕ) : IsTest (r n) := by
    rw [hr]
    have hs := IsTest.sum Finset.univ (fun i ↦ scalarSpatialDeriv i (G n i)) fun i _ ↦
      IsTest.direction (⟨(hflux n).1 i, (hflux n).2.1 i⟩ : IsTest (G n i))
        (scalarSpatialDirection i)
    exact ⟨(hflux n).2.2.1.sub hs.1, (hflux n).2.2.2.1.sub hs.2⟩
  have hrf (n : ℕ) (x : CT) (hx : x.1 < 0) : r n x = 0 := by
    have hws : x ∉ tsupport (w n) := fun hz ↦ (not_le_of_gt hx) (forward_tsupport (hwf n) hz)
    have hdiv := tsupport_scalarDivergenceOperator_subset (m n) (w n)
    have hf := tsupport_scalarShiftedOperator_subset b (m n)
      (fun x ↦ (H n x.1)⁻¹ ^ 2 * ((p : ℝ) * P (θ n x.1) ^ (p - 1)) + W₀ n x) c (w n)
    have hf₀ : f n x = 0 := image_eq_zero_of_notMem_tsupport (fun hz ↦ hws (hf hz))
    simp only [r, Pi.add_apply, Pi.sub_apply, hwf n x hx, smul_zero, add_zero,
      image_eq_zero_of_notMem_tsupport (fun hz ↦ hws (hdiv hz)), hf₀, sub_self]
  have hsys n := physical_carrier_system (m := m n) (W := W₀ n) (c := c)
    hp ho hP hg h₀ (hH n) (fun a ↦ (hHp n a).ne') (hasDerivAt_carrierScale (h n) δ)
    (hθc n) (hθ n) hb (hw n)
  have hdc (i a) : HasCompactSupport (d i ∘ scalarSliceMap a) :=
    hS.of_isClosed_subset isClosed_closure (hds i a)
  have he n := adjoint_carrier_equations_fourier_of_physical (h := h n) (α := α n) (β := β n) hb₀ hd hdc (hu n) (huc n)
    (hv n) (hvc n) (hrt n).1.continuous (hrt n).2
    ((hPc.continuous.const_mul _ |>.comp (hθc n).continuous).div_const _)
    (hsys n).1 (hsys n).2
  let D := (M + δ ^ 2 / 4 + 1 + 9 * M + C) * B
  have hDB : 0 ≤ D := by dsimp only [D]; positivity
  have hRn (n : ℕ) :
      MemLp (fun x : FT ↦ (scalarBracketFrequency x.2)⁻¹ • scalarSpatialFourier (r n) x) 2 volume ∧
      N (fun x : FT ↦ (scalarBracketFrequency x.2)⁻¹ • scalarSpatialFourier (r n) x) ≤ D := by
    rw [hr]
    obtain ⟨hi, hn⟩ := memLp_adjoint_carrier_residual_of_flux
      (hflux n).2.2.1 (hflux n).2.2.2.1 (hflux n).1 (hflux n).2.1
    have he : lpNorm (scalarSpatialFourier (F n)) 2 volume +
        (∑ i, lpNorm (scalarSpatialFourier (G n i)) 2 volume) =
        scalarL2Norm (F n) + ∑ i, scalarL2Norm (G n i) :=
      congrArg₂ (· + ·) (carrier_plancherel_lpNorm (hflux n).2.2.1 (hflux n).2.2.2.1)
        (Finset.sum_congr rfl fun i _ ↦
          carrier_plancherel_lpNorm ((hflux n).1 i) ((hflux n).2.1 i))
    exact ⟨hi, (hn.trans_eq he).trans ((hflux n).2.2.2.2.2.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC) hB))⟩
  have hVn (n : ℕ) : N (scalarSpatialFourier (v n)) ≤ D := by
    rw [carrier_plancherel_lpNorm (hv n) (hvc n)]
    have hl : scalarL2Norm (v n) ≤ C * B := by
      linarith only [hbound n, hQpos n, hSpPos n, hDpos n]
    exact hl.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hB)
  have hfree := free_of_bounded_frequencies_carrier_velocity (c := c) (δ := δ)
    hA₀ adjointTransportShiftMeasure_neg (transport_amplitude_skew b₀ d) hqm hqg hi₀
    (fun _ ↦ hA₀) hqA hi₁ hi₃ hQ₀ hDB hu huc hv hvc
    (fun n ↦ (hH n).continuous.measurable)
    (fun n ↦ (((hPc.continuous.comp (hθc n).continuous).const_mul (oscillatorAlpha p)).div_const E₀).measurable)
    (fun n ↦ ((hgc.continuous.comp (hθc n).continuous).div_const _).measurable)
    hαb hβb (fun n ↦ (hh n).le) hh₀
    (R := fun n ↦ scalarSpatialFourier (r n))
    (fun n x hx ↦ by
      have hfwd : 0 ≤ x.1 := by
        by_contra! ht
        exact hx (scalarSpatialFourier_eq_zero_of_slice x (fun y hy ↦ hrf n y (hy.symm ▸ ht)))
      obtain ⟨ha, hb⟩ := carrierScale_mem_Icc (hh n).le hδ hfwd
      rwa [abs_of_nonneg ha])
    hdisp.2.1 hRn hVn (fun n ↦ (he n).1) (fun n ↦ (he n).2)
  have hU₀ (n : ℕ) := physicalCarrierAngularProfile_weight (u n) (fun a ξ ↦ carrierP χ (H n a) ξ)
  have hU₁ (n : ℕ) := physicalCarrierAngularProfile_weight (u n)
    (fun a ξ ↦ japaneseBracket ξ * carrierP χ (H n a) ξ)
  simp only [carrierP, japaneseBracket_adjointAngularFrequency] at hU₀ hU₁
  have hUw (n : ℕ) : MemLp (spatialFourierWeight 1 (U n)) 2 volume ∧
      N (spatialFourierWeight 1 (U n)) ≤ C * B := by
    have he : spatialFourierWeight 1 (U n) = fun x : FT ↦
        (japaneseBracket x.2 * carrierP χ (H n x.1) x.2) • physicalCarrierAngularProfile (u n) x := by
      funext x
      simp only [spatialFourierWeight, Real.rpow_one, U, smul_smul]
    rw [he]
    refine ⟨(hU₁ n).1.mpr ?_, (hU₁ n).2.le.trans ?_⟩
    · simpa only [← smul_smul, adjointLowFourier] using hsp n
    · simpa only [← smul_smul, adjointLowFourier] using hSpB n
  have hUeq (n : ℕ) : N (U n) = N (adjointLowFourier χ (H n) (u n)) := (hU₀ n).2
  exact ⟨fun n ↦ angular_carrier_profile_measurable hχ.continuous.measurable
      (hH n).continuous.measurable (hu n).continuous,
    fun n ↦ angular_carrier_profile_measurable hχ.continuous.measurable
      (hH n).continuous.measurable (hv n).continuous,
    fun n ↦ (hU₀ n).1.mpr (memLp_adjointLowFourier_test hχ.continuous.measurable
      (hH n).continuous.measurable hχa (hu n) (huc n)),
    fun n ↦ (hUw n).1, ⟨C * B, fun n ↦ (hUw n).2⟩,
    (by simpa only [hUeq] using hdisp.1),
    free_of_bounded_frequencies_projected_angular_velocity hχ.continuous.measurable hχa
      (fun n ↦ (hH n).continuous.measurable) hfree⟩

/-- Both physical signed components escape bounded spatial frequencies under the
compact adjoint hypotheses and uniform metric and frame symbol bounds. The
conclusion includes the region of zero scaled frequency. -/
theorem free_of_bounded_frequencies_lowSignedWeylPhysicalField
    {p : ℕ} {P g : ℝ → ℝ} (hp : 1 < p) (ho : Odd p)
    (hP : ∀ a, HasDerivAt P (g a) a) (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a)
    (h₀ : P 0 ≠ 0) {T : ℝ} (hT : 0 < T) (hperiod : Periodic g T)
    {b₀ : Fin 3 → ℝ → ℝ} {d : Fin 3 → CT → ℝ} {S : Set Space} {J : ℝ}
    (hS : IsCompact S) (hJ : 0 ≤ J)
    (hb₀ : ∀ i, ContDiff ℝ ∞ (b₀ i)) (hd : ∀ i, ContDiff ℝ ∞ (d i))
    (hds : ∀ i a, tsupport (d i ∘ scalarSliceMap a) ⊆ S)
    (hbc : ∀ i a, |b₀ i a| ≤ J)
    (hdj : ∀ i a j, j ≤ 8 → ∀ y, ‖iteratedFDeriv ℝ j (d i ∘ scalarSliceMap a) y‖ ≤ J)
    {χ : ℝ → ℝ} {K δ c L M B : ℝ}
    (hK : 1 ≤ K) (hχ : ContDiff ℝ 2 χ) (hχb : ∀ a, χ a ∈ Icc (0 : ℝ) 1)
    (hone : ∀ a, a ≤ K → χ a = 1) (hzero : ∀ a, 2 * K ≤ a → χ a = 0)
    (hL : 0 ≤ L) (hlog : ∀ a, |deriv χ a * a| ≤ L) (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    {h : ℕ → ℝ} {θ : ℕ → ℝ → ℝ} {m : ℕ → Fin 3 → Fin 3 → CT → ℝ}
    {W₀ : ℕ → CT → ℝ} {w : ℕ → CT → ℂ}
    (hh : ∀ n, 0 < h n) (hh₁ : ∀ n, h n ≤ 1) (hh₀ : Tendsto h atTop (𝓝 0))
    (hθ : ∀ n a, HasDerivAt (θ n) (carrierScale (h n) δ a)⁻¹ a)
    (hm : ∀ n i j, ContDiff ℝ ∞ (m n i j)) (hmM : ∀ n i j x, |m n i j x| ≤ M)
    (hW₀ : ∀ n, ContDiff ℝ ∞ (W₀ n)) (hW₀M : ∀ n x, |W₀ n x| ≤ M)
    (hw : ∀ n, ContDiff ℝ ∞ (w n)) (hwc : ∀ n, HasCompactSupport (w n))
    (hwf : ∀ n (x : CT), x.1 < 0 → w n x = 0)
    (hw₀ : Tendsto (fun n ↦ scalarL2Norm (w n)) atTop (𝓝 0))
    {χframe : ℝ → ℝ} {lam : ℕ → ℝ → Space → Space → ℝ} {ext : ℕ → ℝ → Space → ℝ}
    {Mmetric Mframe : ℝ} (hMmetric : 0 ≤ Mmetric) (hMframe : 0 ≤ Mframe) :
    let hPc := continuous_iff_continuousAt.mpr fun a ↦ (hP a).continuousAt
    let hgc := continuous_iff_continuousAt.mpr fun a ↦ (hg a).continuousAt
    let H := fun n ↦ carrierScale (h n) δ
    let b : Fin 3 → CT → ℝ := fun i x ↦ b₀ i x.1 + d i x
    let f := fun n ↦ scalarShiftedOperator b (m n)
      (fun x ↦ (H n x.1)⁻¹ ^ 2 * ((p : ℝ) * P (θ n x.1) ^ (p - 1)) + W₀ n x) c (w n)
    let W := fun n (z : FT) ↦ scalarBracketFrequency z.2 • scalarSpatialFourier (w n) z
    let Z := fun n (z : FT) ↦ carrierQ (H n z.1) (adjointAngularFrequency z.2) •
      scalarSpatialFourier (fun x ↦ H n x.1 • scalarTransport b (w n) x) z
    let q := fun n (x : ℝ × Space × Space) ↦
      highSignedShiftAmplitude (fun ξ ↦ (ext n x.1 ξ : ℂ))
        (fun y ξ ↦ ((lam n x.1 y ξ - ext n x.1 ξ : ℝ) : ℂ)) x.2.1 x.2.2
    let Q := fun n i j (x : ℝ × Space × Space) ↦
      lowSignedWeylFrameAmplitude p hPc hgc χframe (θ n x.1) (H n x.1)
        (lam n x.1) (ext n x.1) i j x.2.1 x.2.2
    (∀ n, MemLp (Z n) 2 volume) → (∀ n, N (W n) ≤ B) →
    (∀ n, N (Z n) ≤ B) → (∀ n, scalarL2Norm (f n) ≤ B) →
    (∀ n, Measurable (q n)) →
    (∀ n t z ξ, ‖q n (t, z, ξ)‖ ≤ Mmetric * japaneseBracket ξ) →
    (∀ n i j, Measurable (Q n i j)) →
    (∀ n i j t z ξ, ‖Q n i j (t, z, ξ)‖ ≤ Mframe) →
    ∀ i, free_of_bounded_frequencies volume (fun n (x : FT) ↦
      lowSignedWeylPhysicalField p hPc hgc χframe χ (θ n) (H n) b c δ (w n)
        (lam n) (ext n) i x.1 x.2) := by
  intro hPc hgc H b f W Z q Q hZ hWB hZB hfB hqm hq hQm hQ
  obtain ⟨hUm, hVm, hU, hU₁, ⟨C, hC⟩, hU₀, hV⟩ :=
    compact_low_carrier_frequency_escape hp ho hP hg h₀ hT hperiod hS hJ hb₀ hd hds hbc hdj
      hK hχ hχb hone hzero hL hlog hM hδ hB hh hh₁ hh₀ hθ hm hmM hW₀ hW₀M hw hwc hwf hw₀
      hZ hWB hZB hfB
  exact free_of_bounded_frequencies_lowSignedWeylPhysicalField_of_profiles
    (p := p) (H := H) (b := fun _ ↦ b) (c := c) (δ := δ) (w := w)
    hPc hgc (B := C) hMmetric hMframe hUm hVm hU hU₁ hC hU₀ hV hqm hq hQm hQ

private theorem graph_carrier_test_norm_transfer
    {t₀ η r R K δ c B : ℝ} (hη : 0 < η) (hstart : t₀ + 2 * η < 0)
    (hr : 0 < r) (hrR : r < R) {ψ : FT → ℝ} {n : WithTop ℕ}
    (hn : 8 ≤ n) (hψ : GraphFixedJets t₀ R (fun _ ↦ 1) n 4 ψ)
    {s d : ℝ} (hs : 0 < s) (hd : 0 < d)
    (hslo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, s ≤ phaseGraphSlope 1 ψ z)
    (hdlo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, d ≤ physicalGraphRadicand ψ z)
    {p : ℕ} {P : ℝ → ℝ}
    (hP : ContDiff ℝ ∞ P)
    (hK : 1 ≤ K) (hPK : ∀ a, |(p : ℝ) * P a ^ (p - 1)| ≤ K) (hδ : 0 ≤ δ)
    (hmK : ∀ i j (z : FT), t₀ < z.1 → |graphAdjointExtendedMatrix t₀ hr hrR ψ i j z| ≤ K)
    (hB : 0 ≤ B)
    {h : ℕ → ℝ} {θ : ℕ → ℝ → ℝ} {V : ℕ → FT → ℝ} {w : ℕ → CT → ℂ}
    (hh : ∀ k, 0 < h k) (hh₁ : ∀ k, h k ≤ 1)
    (hV : ∀ k, ContDiffOn ℝ ∞ (V k) (Ioi t₀ ×ˢ Metric.ball (0 : Space) R))
    (hθc : ∀ k, ContDiff ℝ ∞ (θ k))
    (hWK : ∀ k (z : FT), t₀ < z.1 →
      |graphAdjointExtendedPotential t₀ hr hrR p ψ (V k) (carrierScale (h k) δ) (P ∘ θ k) z| ≤ K)
    (hw : ∀ k, ContDiff ℝ ∞ (w k)) (hwc : ∀ k, HasCompactSupport (w k))
    (hwforward : ∀ k, ∀ x ∈ tsupport (w k), 0 ≤ x.1) :
    let H := fun k ↦ carrierScale (h k) δ
    let F := graphTrialProductChart.symm
    let b i := graphAdjointExtendedDrift t₀ hr hrR ψ i ∘ F
    let m i j := graphAdjointExtendedMatrix t₀ hr hrR ψ i j ∘ F
    let f := fun k ↦ scalarShiftedOperator b m (fun x ↦ graphTrialOscillatorPotential p (H k)
      (P ∘ θ k) (F x) + graphAdjointExtendedPotential t₀ hr hrR p ψ (V k) (H k)
        (P ∘ θ k) (F x)) c (w k)
    let b' (i : Fin 3) (z : CT) := graphGlobalDrift t₀ η hr hrR ψ (F z) i
    let m' (i j : Fin 3) := graphGlobalMatrix t₀ η hr hrR ψ i j ∘ F
    let W' (k : ℕ) := graphGlobalPotential t₀ η hr hrR p ψ (V k) (H k) (P ∘ θ k) ∘ F
    let f' := fun k ↦ scalarShiftedOperator b' m'
      (fun x ↦ (H k x.1)⁻¹ ^ 2 * ((p : ℝ) * P (θ k x.1) ^ (p - 1)) + W' k x) c (w k)
    let Z := fun k (z : FT) ↦ carrierQ (H k z.1) (adjointAngularFrequency z.2) •
      scalarSpatialFourier (fun x ↦ H k x.1 • scalarTransport b' (w k) x) z
    (∀ k, scalarL2Norm (fun x : FT ↦ scalarBracketFrequency x.2 • scalarSpatialFourier (w k) x) +
      scalarL2Norm (f k) ≤ B) →
    ∃ C : ℝ, B ≤ C ∧
      (∀ k, scalarTransport b' (w k) = scalarTransport b (w k)) ∧
      (∀ k, MemLp (Z k) 2 volume ∧ N (Z k) ≤ C) ∧
      (∀ k, scalarL2Norm (f' k) ≤ C) := by
  intro H F b m f b' m' W' f' Z hnorm
  obtain ⟨C, hC, htransport⟩ := exists_graph_adjoint_saturated_transport_le_original_residual
    (c := c) hr hrR hn hψ hs hd hslo hdlo p hK hδ hmK
  let U : Set CT := Ioi (t₀ + 2 * η) ×ˢ univ
  have hU : IsOpen U := isOpen_Ioi.prod isOpen_univ
  have hwU k : tsupport (w k) ⊆ U := fun x hx ↦ ⟨hstart.trans_le (hwforward k x hx), mem_univ _⟩
  have htime (z : CT) (hz : z ∈ U) : graphCoefficientTime t₀ η z.1 = z.1 :=
    graph_coefficient_time_eq hη hz.1.le
  have hbe (i : Fin 3) : EqOn (b' i) (b i) U := by
    intro z hz
    simp only [b', b, graph_global_drift_apply, graphCoefficientTimeExtend, Function.comp_apply]
    congr 2
    exact htime z hz
  have hme (i j : Fin 3) : EqOn (m' i j) (m i j) U := by
    intro z hz
    simp only [m', m, graphGlobalMatrix, graphCoefficientTimeExtend, Function.comp_apply]
    congr 2
    exact htime z hz
  have hWe (k : ℕ) : EqOn (W' k)
      (graphAdjointExtendedPotential t₀ hr hrR p ψ (V k) (H k) (P ∘ θ k) ∘ F) U := by
    intro z hz
    simp only [W', graphGlobalPotential, graphCoefficientTimeExtend, Function.comp_apply]
    congr 2
    exact htime z hz
  have hpot (k : ℕ) : EqOn
      (fun z : CT ↦ (H k z.1)⁻¹ ^ 2 * ((p : ℝ) * P (θ k z.1) ^ (p - 1)) + W' k z)
      (fun z ↦ graphTrialOscillatorPotential p (H k) (P ∘ θ k) (F z) +
        graphAdjointExtendedPotential t₀ hr hrR p ψ (V k) (H k) (P ∘ θ k) (F z)) U := by
    intro z hz
    have he : (F z).1 = z.1 := rfl
    simp only [graphTrialOscillatorPotential, Function.comp_apply, he, hWe k hz, div_eq_mul_inv,
      inv_pow, mul_comm ((H k z.1 ^ 2)⁻¹)]
  have hEq k := scalar_adjoint_images_eq_of_eqOn_tsupport hU (hwU k) c hbe hme (hpot k)
  have ht₀ : t₀ < 0 := (lt_add_of_pos_right t₀ (by positivity : 0 < 2 * η)).trans hstart
  have hz k := htransport (hh k) (hh₁ k) (hV k) (hP.comp (hθc k)).contDiffOn
    (fun a _ ↦ hPK (θ k a)) (hWK k) (hw k) (hwc k)
    (fun x hx ↦ ht₀.trans_le (hwforward k x hx)) (hwforward k)
  let B' := (C + 1) * B
  have hBB : B ≤ B' := by dsimp only [B']; nlinarith only [mul_nonneg hC hB]
  refine ⟨B', hBB, fun k ↦ (hEq k).1, ?_, ?_⟩
  · intro k
    have hDe : scalarTransport b' (w k) = scalarTransport b (w k) := (hEq k).1
    have he : Z k = fun z : FT ↦ carrierQ (H k z.1) (adjointAngularFrequency z.2) •
        scalarSpatialFourier (fun x ↦ H k x.1 • scalarTransport b (w k) x) z := by
      simp only [Z, hDe]
    rw [he]
    exact ⟨(hz k).1, (hz k).2.trans ((mul_le_mul_of_nonneg_left (hnorm k) hC).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hB))⟩
  · intro k
    have hfe : f' k = f k := (hEq k).2
    rw [hfe]
    exact ((le_add_of_nonneg_left (scalarL2Norm_nonneg _)).trans (hnorm k)).trans hBB

private theorem lowSignedWeylPhysicalField_eq_of_transport_eq
    {p : ℕ} {P g : ℝ → ℝ} (hP : Continuous P) (hg : Continuous g)
    {χ χ₀ θ H : ℝ → ℝ} {b b' : Fin 3 → CT → ℝ} {c δ : ℝ} {w : CT → ℂ}
    {lam : ℝ → Space → Space → ℝ} {ext : ℝ → Space → ℝ}
    (hD : scalarTransport b w = scalarTransport b' w)
    (i : Fin 2) (x : FT) :
    lowSignedWeylPhysicalField p hP hg χ χ₀ θ H b c δ w lam ext i x.1 x.2 =
      lowSignedWeylPhysicalField p hP hg χ χ₀ θ H b' c δ w lam ext i x.1 x.2 := by
  have hAmp : physicalCarrierAmplitudes p P g H θ b c δ w =
      physicalCarrierAmplitudes p P g H θ b' c δ w := by
    exact congrArg (fun D : CT → ℂ ↦ fun y : CT ↦
      let z := H y.1 • (D y + (c + δ / 2) • w y)
      let uv := carrierInverse p P g (θ y.1) (w y) z
      (uv.1, (H y.1)⁻¹ • uv.2)) hD
  unfold lowSignedWeylPhysicalField
  rw [hAmp]

private theorem graph_carrier_global_coefficients
    {t₀ η r R K δ : ℝ} (hη : 0 < η) (hr : 0 < r) (hrR : r < R)
    {ψ : FT → ℝ} {n : WithTop ℕ}
    (hn : 8 ≤ n) (hψ : GraphFixedJets t₀ R (fun _ ↦ 1) n 4 ψ)
    {s d : ℝ} (hs : 0 < s) (hd : 0 < d)
    (hslo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, s ≤ phaseGraphSlope 1 ψ z)
    (hdlo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, d ≤ physicalGraphRadicand ψ z)
    {p : ℕ} {P : ℝ → ℝ} (hP : ContDiff ℝ ∞ P)
    (hmK : ∀ i j (z : FT), t₀ < z.1 → |graphAdjointExtendedMatrix t₀ hr hrR ψ i j z| ≤ K)
    {h : ℕ → ℝ} {θ : ℕ → ℝ → ℝ} {V : ℕ → FT → ℝ}
    (hh : ∀ k, 0 < h k)
    (hV : ∀ k, ContDiffOn ℝ ∞ (V k) (Ioi t₀ ×ˢ Metric.ball (0 : Space) R))
    (hθ : ∀ k a, HasDerivAt (θ k) ((carrierScale (h k) δ a)⁻¹) a)
    (hWK : ∀ k (z : FT), t₀ < z.1 →
      |graphAdjointExtendedPotential t₀ hr hrR p ψ (V k) (carrierScale (h k) δ) (P ∘ θ k) z| ≤ K) :
    let H := fun k ↦ carrierScale (h k) δ
    let F := graphTrialProductChart.symm
    let b' (i : Fin 3) (z : CT) := graphGlobalDrift t₀ η hr hrR ψ (F z) i
    let m' (i j : Fin 3) := graphGlobalMatrix t₀ η hr hrR ψ i j ∘ F
    let W' (k : ℕ) := graphGlobalPotential t₀ η hr hrR p ψ (V k) (H k) (P ∘ θ k) ∘ F
    (∀ k, ContDiff ℝ ∞ (θ k)) ∧ (∀ i, ContDiff ℝ ∞ (b' i)) ∧
    (∀ i a, tsupport (b' i ∘ scalarSliceMap a) ⊆ tsupport (graphSourceCutoff hr hrR)) ∧
    ∃ J : ℝ, 0 ≤ J ∧
      (∀ i a j, j ≤ 8 → ∀ y, ‖iteratedFDeriv ℝ j (b' i ∘ scalarSliceMap a) y‖ ≤ J) ∧
      (∀ i j, ContDiff ℝ ∞ (m' i j)) ∧ (∀ i j z, |m' i j z| ≤ K) ∧
      (∀ k, ContDiff ℝ ∞ (W' k)) ∧ (∀ k z, |W' k z| ≤ K) := by
  intro H F b' m' W'
  have hs' z hz := hs.trans_le (hslo z hz)
  have hd' z hz := hd.trans_le (hdlo z hz)
  have hψ' := graph_fixed_smooth hψ
  obtain ⟨hb', hbs, J, hJ, hj⟩ := graph_global_drift_slice_bounds hη hr hrR hn hψ hs hd hslo hdlo
  have hH k : ContDiff ℝ ∞ (H k) := by unfold H carrierScale; fun_prop
  have hHne k a : H k a ≠ 0 := (mul_pos (hh k) (Real.exp_pos _)).ne'
  have hθc k : ContDiff ℝ ∞ (θ k) := by
    apply contDiff_infty_iff_deriv.mpr
    refine ⟨fun a ↦ (hθ k a).differentiableAt, ?_⟩
    rw [show deriv (θ k) = fun a ↦ (H k a)⁻¹ from funext fun a ↦ (hθ k a).deriv]
    exact (hH k).inv (hHne k)
  have hPθ k := hP.comp (hθc k)
  have hW' k : ContDiff ℝ ∞ (W' k) :=
    (contDiff_graph_global_potential hη hr hrR p hψ' (hV k) (hH k).contDiffOn (hPθ k).contDiffOn
      (fun a _ ↦ hHne k a) hs' hd').comp graphTrialProductChart.symm.contDiff
  have hm' (i j : Fin 3) : ContDiff ℝ ∞ (m' i j) :=
    ((contDiff_graph_global_metric hη hr hrR hψ' hs' hd').2 i j).comp graphTrialProductChart.symm.contDiff
  have hm'K (i j : Fin 3) (z : CT) : |m' i j z| ≤ K :=
    hmK i j _ (lt_graph_coefficient_time hη (F z).1)
  have hW'K (k : ℕ) (z : CT) : |W' k z| ≤ K :=
    hWK k _ (lt_graph_coefficient_time hη (F z).1)
  exact ⟨hθc, hb', hbs, J, hJ, hj, hm', hm'K, hW', hW'K⟩

/-- Both signed fields of the actual graph adjoint escape bounded spatial
frequencies. The saturated transport estimate is derived from the original
bracket and equation residual on each compact test. -/
theorem free_of_bounded_frequencies_graph_lowSignedWeylPhysicalField
    {t₀ η r R K δ c B : ℝ} (hη : 0 < η) (hstart : t₀ + 2 * η < 0)
    (hr : 0 < r) (hrR : r < R) {ψ : FT → ℝ} {n : WithTop ℕ}
    (hn : 8 ≤ n) (hψ : GraphFixedJets t₀ R (fun _ ↦ 1) n 4 ψ)
    {s d : ℝ} (hs : 0 < s) (hd : 0 < d)
    (hslo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, s ≤ phaseGraphSlope 1 ψ z)
    (hdlo : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) R, d ≤ physicalGraphRadicand ψ z)
    {p : ℕ} {P g : ℝ → ℝ} (hp : 1 < p) (ho : Odd p)
    (hP : ∀ a, HasDerivAt P (g a) a) (hg : ∀ a, HasDerivAt g (-(P a ^ p)) a)
    (h₀ : P 0 ≠ 0) {T : ℝ} (hT : 0 < T) (hperiod : Periodic g T)
    (hK : 1 ≤ K) (hPK : ∀ a, |(p : ℝ) * P a ^ (p - 1)| ≤ K) (hδ : 0 ≤ δ)
    (hmK : ∀ i j (z : FT), t₀ < z.1 → |graphAdjointExtendedMatrix t₀ hr hrR ψ i j z| ≤ K)
    (hB : 0 ≤ B)
    {χ : ℝ → ℝ} {K₀ L : ℝ}
    (hK₀ : 1 ≤ K₀) (hχ : ContDiff ℝ 2 χ) (hχb : ∀ a, χ a ∈ Icc (0 : ℝ) 1)
    (hone : ∀ a, a ≤ K₀ → χ a = 1) (hzero : ∀ a, 2 * K₀ ≤ a → χ a = 0)
    (hL : 0 ≤ L) (hlog : ∀ a, |deriv χ a * a| ≤ L)
    {h : ℕ → ℝ} {θ : ℕ → ℝ → ℝ} {V : ℕ → FT → ℝ} {w : ℕ → CT → ℂ}
    (hh : ∀ k, 0 < h k) (hh₁ : ∀ k, h k ≤ 1) (hh₀ : Tendsto h atTop (𝓝 0))
    (hV : ∀ k, ContDiffOn ℝ ∞ (V k) (Ioi t₀ ×ˢ Metric.ball (0 : Space) R))
    (hθ : ∀ k a, HasDerivAt (θ k) ((carrierScale (h k) δ a)⁻¹) a)
    (hWK : ∀ k (z : FT), t₀ < z.1 →
      |graphAdjointExtendedPotential t₀ hr hrR p ψ (V k) (carrierScale (h k) δ) (P ∘ θ k) z| ≤ K)
    (hw : ∀ k, ContDiff ℝ ∞ (w k)) (hwc : ∀ k, HasCompactSupport (w k))
    (hwforward : ∀ k, ∀ x ∈ tsupport (w k), 0 ≤ x.1)
    (hw₀ : Tendsto (fun k ↦ scalarL2Norm (w k)) atTop (𝓝 0))
    {χframe : ℝ → ℝ} {lam : ℕ → ℝ → Space → Space → ℝ} {ext : ℕ → ℝ → Space → ℝ}
    {Mmetric Mframe : ℝ} (hMmetric : 0 ≤ Mmetric) (hMframe : 0 ≤ Mframe) :
    let hPc := continuous_iff_continuousAt.mpr fun a ↦ (hP a).continuousAt
    let hgc := continuous_iff_continuousAt.mpr fun a ↦ (hg a).continuousAt
    let H := fun k ↦ carrierScale (h k) δ
    let F := graphTrialProductChart.symm
    let b i := graphAdjointExtendedDrift t₀ hr hrR ψ i ∘ F
    let m i j := graphAdjointExtendedMatrix t₀ hr hrR ψ i j ∘ F
    let f := fun k ↦ scalarShiftedOperator b m (fun x ↦ graphTrialOscillatorPotential p (H k)
      (P ∘ θ k) (F x) + graphAdjointExtendedPotential t₀ hr hrR p ψ (V k) (H k)
        (P ∘ θ k) (F x)) c (w k)
    let q := fun k (x : ℝ × Space × Space) ↦
      highSignedShiftAmplitude (fun ξ ↦ (ext k x.1 ξ : ℂ))
        (fun y ξ ↦ ((lam k x.1 y ξ - ext k x.1 ξ : ℝ) : ℂ)) x.2.1 x.2.2
    let Q := fun k i j (x : ℝ × Space × Space) ↦
      lowSignedWeylFrameAmplitude p hPc hgc χframe (θ k x.1) (H k x.1)
        (lam k x.1) (ext k x.1) i j x.2.1 x.2.2
    (∀ k, scalarL2Norm (fun x : FT ↦ scalarBracketFrequency x.2 • scalarSpatialFourier (w k) x) +
      scalarL2Norm (f k) ≤ B) →
    (∀ k, Measurable (q k)) →
    (∀ k t z ξ, ‖q k (t, z, ξ)‖ ≤ Mmetric * japaneseBracket ξ) →
    (∀ k i j, Measurable (Q k i j)) →
    (∀ k i j t z ξ, ‖Q k i j (t, z, ξ)‖ ≤ Mframe) →
    ∀ i, free_of_bounded_frequencies volume (fun k (x : FT) ↦
      lowSignedWeylPhysicalField p hPc hgc χframe χ (θ k) (H k) b c δ (w k)
        (lam k) (ext k) i x.1 x.2) := by
  intro hPc hgc H F b m f q Q hnorm hqm hqb hQm hQb
  let b' (i : Fin 3) (z : CT) := graphGlobalDrift t₀ η hr hrR ψ (F z) i
  let m' (i j : Fin 3) := graphGlobalMatrix t₀ η hr hrR ψ i j ∘ F
  let W' (k : ℕ) := graphGlobalPotential t₀ η hr hrR p ψ (V k) (H k) (P ∘ θ k) ∘ F
  obtain ⟨hθc, hb', hbs, J, hJ, hj, hm', hm'K, hW', hW'K⟩ :=
    graph_carrier_global_coefficients hη hr hrR hn hψ hs hd hslo hdlo
      (oscillator_contDiff hP hg).1 hmK hh hV hθ hWK
  obtain ⟨B', hBB, hDe, hz, hf⟩ := graph_carrier_test_norm_transfer (c := c)
    hη hstart hr hrR hn hψ hs hd hslo hdlo (oscillator_contDiff hP hg).1
    hK hPK hδ hmK hB hh hh₁ hV hθc hWK hw hwc hwforward hnorm
  have hWB (k : ℕ) :
      lpNorm (fun x : FT ↦ scalarBracketFrequency x.2 • scalarSpatialFourier (w k) x) 2 volume ≤ B' := by
    rw [← scalarL2Norm_eq_lpNorm ((scalarBracketFrequency_plancherel (hw k) (hwc k)).1).aestronglyMeasurable]
    exact ((le_add_of_nonneg_right (scalarL2Norm_nonneg (f k))).trans (hnorm k)).trans hBB
  have hwf (k : ℕ) (x : CT) (hx : x.1 < 0) : w k x = 0 :=
    image_eq_zero_of_notMem_tsupport fun ht ↦ (not_le_of_gt hx) (hwforward k x ht)
  have hDrift : ∀ i, free_of_bounded_frequencies volume (fun k (x : FT) ↦
      lowSignedWeylPhysicalField p hPc hgc χframe χ (θ k) (H k) b' c δ (w k)
        (lam k) (ext k) i x.1 x.2) := by
    have hb₀ (i : Fin 3) : ContDiff ℝ ∞ (fun _ : ℝ ↦ (0 : ℝ)) := contDiff_const
    have hbase (i : Fin 3) (a : ℝ) : |(0 : ℝ)| ≤ J := by rw [abs_zero]; exact hJ
    have h := free_of_bounded_frequencies_lowSignedWeylPhysicalField
      (c := c) (b₀ := fun _ _ ↦ 0) (d := b') (m := fun _ ↦ m') (W₀ := W') (B := B')
      hp ho hP hg h₀ hT hperiod (graph_source_cutoff_spec hr hrR).2.1 hJ hb₀ hb' hbs hbase hj
      hK₀ hχ hχb hone hzero hL hlog (zero_le_one.trans hK) hδ (hB.trans hBB)
      hh hh₁ hh₀ hθ (fun _ ↦ hm') (fun _ ↦ hm'K) hW' hW'K hw hwc hwf hw₀
      (χframe := χframe) (lam := lam) (ext := ext) hMmetric hMframe
    have hbz : (fun (i : Fin 3) (x : CT) ↦ 0 + b' i x) = b' :=
      funext fun i ↦ funext fun x ↦ zero_add _
    simp only [hbz] at h
    exact h (fun k ↦ (hz k).1) hWB (fun k ↦ (hz k).2) hf hqm hqb hQm hQb
  intro i
  have he : (fun k (x : FT) ↦
      lowSignedWeylPhysicalField p hPc hgc χframe χ (θ k) (H k) b' c δ (w k)
        (lam k) (ext k) i x.1 x.2) =
      fun k (x : FT) ↦ lowSignedWeylPhysicalField p hPc hgc χframe χ (θ k) (H k) b c δ (w k)
        (lam k) (ext k) i x.1 x.2 := by
    funext k x
    exact lowSignedWeylPhysicalField_eq_of_transport_eq hPc hgc (hDe k) i x
  rw [← he]
  exact hDrift i

end

end NLW
