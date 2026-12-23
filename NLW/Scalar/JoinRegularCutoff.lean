module

public import NLW.Scalar.BackwardSlope
public import NLW.Scalar.HermitianField
public import NLW.Scalar.JoinLowField
public import NLW.Scalar.TemporalProducts

import NLW.Scalar.BackwardCoordinates
import NLW.Scalar.JoinCycles
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The final spatial cutoff in the regular norm

The fixed physical cutoff acts by Fourier convolution after the localized
low join. Its Schwartz moments pay for the change from threshold `2 * Cb`
to `4 * Cb` at the actual number of active stages.
-/

public section

open Filter FourierTransform MeasureTheory Set
open scoped ENNReal FourierTransform SchwartzMap Topology ContDiff

namespace NLW

local notation "ST" => ℝ × Space
local notation "dx" => (volume : Measure Space)
local notation "H" => sourceScheduleScale
local notation "L[" h ", " δ "]" => (fun a : ℝ ↦ Real.log (H h δ a)⁻¹)
local notation "λ₀" => japaneseBracket

/-- Fourier convolution for multiplication by the final spatial cutoff
`ψ`. The kernel cutoff `ρ` in the low joining symbol is separate. -/
@[expose] noncomputable def joinRegularCutoff (ψ : 𝓢(Space, ℂ)) (v : ST → ℂ) (z : ST) : ℂ :=
  complexConvolution (𝓕 (ψ : Space → ℂ)) (fun x ↦ v (z.1, x)) z.2

/-- Every absolute polynomial moment of the final cutoff's Fourier kernel is finite. -/
theorem integrable_joinRegularCutoff_moment (ψ : 𝓢(Space, ℂ)) (m : ℕ) :
    Integrable (fun z ↦ λ₀ z ^ m * ‖𝓕 (ψ : Space → ℂ) z‖) := by
  simpa only [pow_zero, one_smul, SchwartzMap.fourier_coe] using
    integrable_join_cycles_schwartz_coeff_moment ψ 0 m

private theorem join_regular_moment_nonneg (ψ : 𝓢(Space, ℂ)) (m : ℕ) (z : Space) :
    0 ≤ λ₀ z ^ m * ‖𝓕 (ψ : Space → ℂ) z‖ :=
  mul_nonneg (pow_nonneg (japaneseBracket_pos z).le _) (norm_nonneg _)

/-- Shifts beyond `c / H₀` gain an arbitrary power from a higher Schwartz moment. -/
theorem joinRegularCutoff_moment_tail_le (ψ : 𝓢(Space, ℂ)) {c H₀ : ℝ}
    (hc : 0 < c) (hH : 0 < H₀) (m n : ℕ) :
    (∫ z in {z : Space | c / H₀ ≤ ‖z‖}, λ₀ z ^ m * ‖𝓕 (ψ : Space → ℂ) z‖) ≤
      (H₀ / c) ^ n * ∫ z, λ₀ z ^ (m + n) * ‖𝓕 (ψ : Space → ℂ) z‖ := by
  let S := {z : Space | c / H₀ ≤ ‖z‖}
  have hS : MeasurableSet S := measurableSet_le measurable_const continuous_norm.measurable
  have hscale : 0 ≤ (H₀ / c) ^ n := pow_nonneg (div_nonneg hH.le hc.le) _
  calc
    _ ≤ ∫ z in S, (H₀ / c) ^ n * (λ₀ z ^ (m + n) * ‖𝓕 (ψ : Space → ℂ) z‖) := by
      apply setIntegral_mono_on (integrable_joinRegularCutoff_moment ψ m).integrableOn
        ((integrable_joinRegularCutoff_moment ψ (m + n)).const_mul _).integrableOn hS
      intro z hz
      have hcut : c / H₀ ≤ λ₀ z := (show c / H₀ ≤ ‖z‖ from hz).trans
        (norm_le_japaneseBracket z)
      have hb : 1 ≤ (H₀ / c) * λ₀ z := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hc, one_mul]
        simpa only [mul_comm] using (div_le_iff₀ hH).mp hcut
      calc
        _ ≤ ((H₀ / c) * λ₀ z) ^ n * (λ₀ z ^ m * ‖𝓕 (ψ : Space → ℂ) z‖) :=
          le_mul_of_one_le_left (join_regular_moment_nonneg ψ m z) (one_le_pow₀ hb)
        _ = _ := by rw [mul_pow, pow_add]; ac_rfl
    _ = (H₀ / c) ^ n * ∫ z in S, λ₀ z ^ (m + n) * ‖𝓕 (ψ : Space → ℂ) z‖ :=
      integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (setIntegral_le_integral (integrable_joinRegularCutoff_moment ψ (m + n))
        (.of_forall (join_regular_moment_nonneg ψ (m + n)))) hscale

private theorem tendsto_join_regular_scale {h δ : ℝ} (hδ : 0 < δ) :
    Tendsto (H h δ) atTop (𝓝 0) := by
  have hexp := Real.tendsto_exp_atBot.comp
    ((tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hδ)).mpr tendsto_id)
  change Tendsto (fun a : ℝ ↦ h * Real.exp (-δ * a)) atTop (𝓝 0)
  simpa only [Function.comp_apply, mul_zero, id_eq] using hexp.const_mul h

private theorem exists_time_joinRegularCutoff_moment_tail (ψ : 𝓢(Space, ℂ)) {h δ c R : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hc : 0 < c) (hR : 0 < R) (m i : ℕ) :
    ∃ T : ℝ, ∀ a, T ≤ a →
      H h δ a ^ (-(i : ℝ) / 32) *
        (∫ z in {z : Space | c / H h δ a ≤ ‖z‖}, λ₀ z ^ m * ‖𝓕 (ψ : Space → ℂ) z‖) ≤ R := by
  let e : ℝ := (i + 1 : ℕ) - (i : ℝ) / 32
  let M : ℝ := (c⁻¹) ^ (i + 1) * ∫ z, λ₀ z ^ (m + (i + 1)) * ‖𝓕 (ψ : Space → ℂ) z‖
  have he : 0 < e := by
    simp only [e, Nat.cast_add, Nat.cast_one]
    linarith only [Nat.cast_nonneg (α := ℝ) i]
  have hr := (Real.continuousAt_rpow_const 0 e (Or.inr he.le)).tendsto.comp
    (tendsto_join_regular_scale (h := h) hδ)
  have hlim : Tendsto (fun a ↦ M * H h δ a ^ e) atTop (𝓝 0) := by
    rw [Real.zero_rpow he.ne'] at hr
    simpa only [Function.comp_apply, mul_zero] using hr.const_mul M
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hlim.eventually (eventually_lt_nhds hR))
  refine ⟨T, fun a ha ↦ ?_⟩
  have hs : 0 < H h δ a := mul_pos hh (Real.exp_pos _)
  calc
    _ ≤ H h δ a ^ (-(i : ℝ) / 32) * ((H h δ a / c) ^ (i + 1) *
        ∫ z, λ₀ z ^ (m + (i + 1)) * ‖𝓕 (ψ : Space → ℂ) z‖) :=
      mul_le_mul_of_nonneg_left (joinRegularCutoff_moment_tail_le ψ hc hs m (i + 1))
        (Real.rpow_nonneg hs.le _)
    _ = M * H h δ a ^ e := by
      have hp : (H h δ a / c) ^ (i + 1) = H h δ a ^ (i + 1) * c⁻¹ ^ (i + 1) := by
        rw [div_eq_mul_inv, mul_pow]
      have heq : H h δ a ^ e = H h δ a ^ (-(i : ℝ) / 32) * H h δ a ^ (i + 1) := by
        rw [← Real.rpow_natCast (H h δ a) (i + 1), ← Real.rpow_add hs]
        congr 1
        dsimp only [e]
        ring
      rw [hp, heq]
      unfold M
      ring
    _ ≤ R := (hT a ha).le

/-- The starting time handles stage zero. Delaying transition `j` handles
stage `j + 1`, with an arbitrarily small uniform budget for the
stage-weighted large-shift moment. -/
theorem exists_joinRegularCutoff_delays (ψ : 𝓢(Space, ℂ)) {h δ c R : ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hc : 0 < c) (hR : 0 < R) (m : ℕ) :
    ∃ (a₀ : ℝ) (b : ℕ → ℝ), 0 ≤ a₀ ∧ (∀ a ≥ a₀, 1 < L[h, δ] a) ∧
      ∀ (B : ℕ → ℝ) (hB : Tendsto B atTop atTop), Monotone B → (∀ j, b j ≤ B j) →
      ∀ a ≥ a₀,
        H h δ a ^ (-(↑(sourceActiveLevels B hB a).card : ℝ) / 32) *
          (∫ z in {z : Space | c / H h δ a ≤ ‖z‖}, λ₀ z ^ m * ‖𝓕 (ψ : Space → ℂ) z‖) ≤ R := by
  choose T hT using fun i ↦ exists_time_joinRegularCutoff_moment_tail ψ hh hδ hc hR m i
  let a₀ := max 0 (max (T 0) ((2 - Real.log h⁻¹) / δ))
  have h₁ : (2 - Real.log h⁻¹) / δ ≤ a₀ :=
    (le_max_right _ _).trans (le_max_right _ _)
  have h₀ : 0 ≤ a₀ := le_max_left _ _
  refine ⟨a₀, fun j ↦ T (j + 1), h₀, ?_, ?_⟩
  · intro a ha
    have htime := (div_le_iff₀ hδ).mp (h₁.trans ha)
    change 1 < Real.log (H h δ a)⁻¹
    rw [log_inv_sourceScheduleScale hh]
    linarith only [htime, mul_comm a δ]
  · intro B hB hmono hb a ha
    generalize hi : (sourceActiveLevels B hB a).card = i
    cases i with
    | zero => exact hT 0 a (((le_max_left _ _).trans (le_max_right _ _)).trans ha)
    | succ j =>
        have hj : j ∈ sourceActiveLevels B hB a := by
          rw [sourceActiveLevels_eq_range hB hmono a, Finset.mem_range, hi]
          exact Nat.lt_succ_self j
        exact hT (j + 1) a ((hb j).trans (mem_sourceActiveLevels.mp hj))

variable {A : ℕ → ℝ}

/-- The regular Fourier profile with fourth-order factor and the inverse
temporal scale to order `j`. The field uses zero and the velocity uses one. -/
@[expose] noncomputable def joinRegularProfile
    (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (t K : ℕ → ℝ) (γ h δ s : ℝ) (j : ℕ) (v : ST → ℂ) (z : ST) : ℂ :=
  d4 (H h δ z.1) (λ₀ z.2) • sourceTemporalWeightedProfile hB t K γ h δ s j v z

private theorem join_regular_profile_eq_temporalProductWeight
    (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (t K : ℕ → ℝ) (γ h δ s : ℝ) (j : ℕ) (v : ST → ℂ) (z : ST) :
    joinRegularProfile hB t K γ h δ s j v z =
      temporalProductWeight hB t K γ h δ s id 1 0 (-(j : ℝ)) 0 z • v z := by
  have hpow : (λ₀ z.2 + (H h δ z.1)⁻¹) ^ (-(j : ℝ)) =
      (λ₀ z.2 + (H h δ z.1)⁻¹)⁻¹ ^ j := by
    rw [Real.rpow_neg_eq_inv_rpow, Real.rpow_natCast]
  simp only [joinRegularProfile, sourceTemporalWeightedProfile, temporalProductWeight,
    temporalSpatialFactor, id_eq, pow_zero, inv_one, mul_one, pow_one, Real.rpow_zero,
    temporalMu, sourceTemporalMultiplier, thresholdD4, d4, hpow, smul_smul]
  congr 1
  ring

private theorem measurable_join_regular_cutoff_coeff (ψ : 𝓢(Space, ℂ)) :
    Measurable (𝓕 (ψ : Space → ℂ)) := by
  rw [← SchwartzMap.fourier_coe]
  exact (𝓕 ψ).continuous.measurable

/-- After delaying the activation stages, the final spatial cutoff takes the
regular norm at `2 * Cb` to the one at `4 * Cb`. The same constant works for
both the displacement and the velocity. The convolution is absolutely
integrable almost everywhere for either weighted input. -/
theorem exists_joinRegularCutoff_regular_bound (ψ : 𝓢(Space, ℂ)) {h δ Cb : ℝ}
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (hCb : 0 < Cb) :
    ∃ (C a₀ : ℝ) (b : ℕ → ℝ), 0 ≤ C ∧ (∀ a ≥ a₀, 1 < L[h, δ] a) ∧
      ∀ {A : ℕ → ℝ} (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
        (t K : ℕ → ℝ) (γ : ℝ),
        (∀ i, 0 < t i) → (∀ i, 0 ≤ A i) → (∀ i, 1 ≤ K i) →
        Monotone (fun i ↦ A i - Real.sqrt (A i)) →
        (∀ i, b i ≤ A i - Real.sqrt (A i)) →
        ∀ {ν : Measure ℝ} [SFinite ν], (∀ᵐ a ∂ν, a₀ ≤ a) →
        ∀ {j : ℕ}, j ≤ 1 → ∀ v : ST → ℂ,
        MemLp (joinRegularProfile hB t K γ h δ (2 * Cb) j v) 2 (ν.prod dx) →
        (∀ᵐ z ∂(ν.prod dx), Integrable (fun y ↦ 𝓕 (ψ : Space → ℂ) y * v (z.1, z.2 - y))) ∧
        MemLp (joinRegularProfile hB t K γ h δ (4 * Cb) j (joinRegularCutoff ψ v)) 2 (ν.prod dx) ∧
        lpNorm (joinRegularProfile hB t K γ h δ (4 * Cb) j (joinRegularCutoff ψ v)) 2 (ν.prod dx) ≤
          C * lpNorm (joinRegularProfile hB t K γ h δ (2 * Cb) j v) 2 (ν.prod dx) := by
  let M : ℝ := ∫ z, λ₀ z ^ 8 * ‖𝓕 (ψ : Space → ℂ) z‖
  have hM : 0 ≤ M := integral_nonneg (join_regular_moment_nonneg ψ 8)
  have hgap : (4 * Cb - 2 * Cb) * 1 = 2 * Cb := by ring
  obtain ⟨a₀, b, ha₀, hlog, htail⟩ :=
    exists_joinRegularCutoff_delays ψ hh hδ (mul_pos zero_lt_two hCb) zero_lt_one 8
  refine ⟨(2 : ℝ) ^ 8 * (M + 1), a₀, b, by positivity, hlog, ?_⟩
  intro A hB t K γ ht hA hK hmono hb ν _ hν j hj v hv
  have hj' : (j : ℝ) ≤ 1 := by exact_mod_cast hj
  have hord : |(0 : ℝ)| + |-(j : ℝ)| ≤ 4 := by
    rw [abs_zero, zero_add, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
    exact hj'.trans (by norm_num)
  let c : ST → ℂ := fun z ↦ 𝓕 (ψ : Space → ℂ) z.2
  let p : ST → ℂ := fun _ ↦ 1
  have hprod := smoothScheduleWeight_temporal_product hB (γ := γ) (s := 2 * Cb)
    (s' := 4 * Cb) (κ := 1) (B := 0) (M := M) (R := 1) (k := 1) (m := 0)
    (r := 0) (q := -(j : ℝ)) (c₀ := fun _ ↦ 0) (c := c) (p := p) (v := v)
    ht hA hh hh₁ hδ.le (by linarith only [hCb]) zero_lt_one hK le_rfl hord
    le_rfl hM zero_le_one aestronglyMeasurable_const
    ((measurable_join_regular_cutoff_coeff ψ).comp measurable_snd) measurable_const
    (hν.mono fun a ha ↦ ⟨ha₀.trans ha, by simp, fun _ ↦ by simp [p]⟩)
    (hν.mono fun a ha ↦ ⟨integrable_joinRegularCutoff_moment ψ 8, le_rfl, by
      rw [hgap]
      exact htail _ hB hmono hb a ha⟩)
  have hprofile (s : ℝ) (f : ST → ℂ) : joinRegularProfile hB t K γ h δ s j f =
      fun z ↦ temporalProductWeight hB t K γ h δ s id 1 0 (-(j : ℝ)) 0 z • f z :=
    funext (join_regular_profile_eq_temporalProductWeight hB t K γ h δ s j f)
  rw [hprofile] at hv
  simp_rw [hprofile]
  simpa only [c, p, temporalFourierProduct, joinRegularCutoff, zero_mul, zero_add, one_mul,
    Nat.add_zero] using hprod hv

/-- Applying `ψ` after the regular low field and its product-rule velocity gives the two bounds in
(2.28) for this field. The inputs are the already spatially localized field of (9.27) and its
velocity. -/
theorem exists_join_low_field_regular_cutoff_bound (ρ ψ : 𝓢(Space, ℂ))
    (hρ : (ρ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ ↦ 1)
    {h δ Cb : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (hCb : 0 < Cb) :
    ∃ (C a₀ : ℝ) (b : ℕ → ℝ), 0 ≤ C ∧
      ∀ {A : ℕ → ℝ} (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
        (t K : ℕ → ℝ) (γ : ℝ),
        (∀ i, 0 < t i) → (∀ i, 0 ≤ A i) → (∀ i, 1 ≤ K i) →
        Monotone (fun i ↦ A i - Real.sqrt (A i)) →
        (∀ i, b i ≤ A i - Real.sqrt (A i)) →
        ∀ {ν : Measure ℝ} [SFinite ν], (∀ᵐ a ∂ν, a₀ ≤ a) →
        ∀ w wDt : ST → ℂ,
        let W := sourceTemporalWeightedProfile hB t K γ h δ (2 * Cb)
        MemLp (W 0 w) 2 (ν.prod dx) → MemLp (W 1 wDt) 2 (ν.prod dx) →
        let q := fun z ↦ joinLowSymbol ρ h δ z * w z
        let qDt := fun z ↦ joinLowSymbol ρ h δ z * wDt z + joinLowSymbolDt ρ h δ z * w z
        let Q := joinRegularProfile hB t K γ h δ (4 * Cb) 0 (joinRegularCutoff ψ q)
        let QDt := joinRegularProfile hB t K γ h δ (4 * Cb) 1 (joinRegularCutoff ψ qDt)
        (∀ᵐ z ∂(ν.prod dx), Integrable (fun y ↦ 𝓕 (ψ : Space → ℂ) y * q (z.1, z.2 - y))) ∧
        (∀ᵐ z ∂(ν.prod dx), Integrable (fun y ↦ 𝓕 (ψ : Space → ℂ) y * qDt (z.1, z.2 - y))) ∧
        MemLp Q 2 (ν.prod dx) ∧ MemLp QDt 2 (ν.prod dx) ∧
        lpNorm Q 2 (ν.prod dx) + lpNorm QDt 2 (ν.prod dx) ≤
          C * (lpNorm (W 0 w) 2 (ν.prod dx) + lpNorm (W 1 wDt) 2 (ν.prod dx)) := by
  obtain ⟨C₁, hC₁, hlow⟩ := exists_join_low_field_regular_bound ρ hρ δ
  obtain ⟨C₂, a₀, b, hC₂, hlog, hcut⟩ := exists_joinRegularCutoff_regular_bound ψ hh hh₁ hδ hCb
  refine ⟨C₂ * C₁, a₀, b, mul_nonneg hC₂ hC₁, ?_⟩
  intro A hB t K γ ht hA hK hmono hb ν _ hν w wDt W hw hwDt q qDt Q QDt
  have hL : ∀ᵐ z ∂(ν.prod dx), 1 < L[h, δ] z.1 :=
    Measure.quasiMeasurePreserving_fst.ae (hν.mono fun a ha ↦ hlog a ha)
  obtain ⟨hq, hqDt, hn⟩ := hlow hh hL hB t K γ Cb w wDt hw hwDt
  obtain ⟨hqi, hQ, hQN⟩ := hcut hB t K γ ht hA hK hmono hb hν (Nat.zero_le 1) q hq
  obtain ⟨hdi, hQDt, hQDtN⟩ := hcut hB t K γ ht hA hK hmono hb hν
    (j := 1) le_rfl qDt hqDt
  refine ⟨hqi, hdi, hQ, hQDt, (add_le_add hQN hQDtN).trans ?_⟩
  rw [← mul_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left hn hC₂

/-- The final cutoff is additive wherever both convolution integrands are
integrable. The regular estimates provide this condition almost everywhere. -/
theorem joinRegularCutoff_add_ae (ψ : 𝓢(Space, ℂ)) {ν : Measure ST} {u v : ST → ℂ}
    (hu : ∀ᵐ z ∂ν, Integrable (fun y ↦ 𝓕 (ψ : Space → ℂ) y * u (z.1, z.2 - y)))
    (hv : ∀ᵐ z ∂ν, Integrable (fun y ↦ 𝓕 (ψ : Space → ℂ) y * v (z.1, z.2 - y))) :
    joinRegularCutoff ψ (u + v) =ᵐ[ν] joinRegularCutoff ψ u + joinRegularCutoff ψ v := by
  filter_upwards [hu, hv] with z hzu hzv
  simp only [joinRegularCutoff, complexConvolution, Pi.add_apply, mul_add, integral_add hzu hzv]

/-- The final cutoff is homogeneous for real scalars. -/
theorem joinRegularCutoff_smul (ψ : 𝓢(Space, ℂ)) (r : ℝ) (u : ST → ℂ) :
    joinRegularCutoff ψ (r • u) = r • joinRegularCutoff ψ u := by
  funext z
  simp only [joinRegularCutoff, complexConvolution, Pi.smul_apply, mul_smul_comm, integral_smul]

local notation "L2Space" => Lp ℂ 2 dx

/-- On spatial L², Fourier transformation intertwines multiplication by the
physical cutoff with the continuous convolution operator for its Fourier
kernel. Both sides are continuous complex-linear operators. -/
theorem fourier_schwartzMulL2_eq_convolutionL2 (ψ : 𝓢(Space, ℂ)) (u : L2Space) :
    (𝓕 (schwartzMulL2 ψ u) : L2Space) = convolutionL2 (𝓕 ψ) (𝓕 u) := by
  let F := fourierCLM ℂ L2Space
  let U := F ∘L schwartzMulL2 ψ
  let V := convolutionL2 (𝓕 ψ) ∘L F
  have hd : DenseRange (fun f : 𝓢(Space, ℂ) ↦ (f.toLp 2 : L2Space)) :=
    SchwartzMap.denseRange_toLpCLM ENNReal.ofNat_ne_top
  have heq : (U : L2Space → L2Space) = V := hd.equalizer U.continuous V.continuous (by
    funext f
    let B := ContinuousLinearMap.mul ℂ ℂ
    let p := SchwartzMap.pairing B ψ f
    have hp : schwartzMulL2 ψ (f.toLp 2) = p.toLp 2 := by
      apply Lp.ext
      filter_upwards [ae_schwartzMulL2 ψ (f.toLp 2), f.coeFn_toLp two_ne_zero,
        p.coeFn_toLp two_ne_zero] with x hx hf hpx
      rw [hx, hf, hpx, SchwartzMap.pairing_apply_apply]
      rfl
    change (𝓕 (schwartzMulL2 ψ (f.toLp 2)) : L2Space) =
      convolutionL2 (𝓕 ψ) (𝓕 (f.toLp 2))
    rw [hp, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq, convolutionL2_toLp]
    congr 1
    ext1 x
    rw [SchwartzMap.fourier_coe]
    change 𝓕 (p : Space → ℂ) x = SchwartzMap.convolution B (𝓕 ψ) (𝓕 f) x
    rw [show (p : Space → ℂ) = fun y ↦ ψ y * f y from
      funext (fun y ↦ SchwartzMap.pairing_apply_apply B ψ f y),
      fourier_schwartz_mul_eq_complexConvolution, ← SchwartzMap.fourier_coe,
      ← SchwartzMap.fourier_coe, complexConvolution_eq, SchwartzMap.convolution_apply])
  exact congrFun heq u

/-- For any representative of a physical L² slice's Fourier transform, the
actual cutoff convolution gives the Fourier transform of its physical product. -/
theorem ae_fourier_schwartzMulL2_eq_joinRegularCutoff (ψ : 𝓢(Space, ℂ)) (u : L2Space)
    (a : ℝ) {v : ST → ℂ} (hv : (𝓕 u : L2Space) =ᵐ[dx] fun x ↦ v (a, x)) :
    (𝓕 (schwartzMulL2 ψ u) : L2Space) =ᵐ[dx] fun x ↦ joinRegularCutoff ψ v (a, x) := by
  rw [fourier_schwartzMulL2_eq_convolutionL2]
  refine (ae_convolutionL2 (𝓕 ψ) (𝓕 u)).trans (.of_forall fun x ↦ ?_)
  change complexConvolution (𝓕 ψ : 𝓢(Space, ℂ)) (𝓕 u : L2Space) x =
    complexConvolution (𝓕 (ψ : Space → ℂ)) (fun y ↦ v (a, y)) x
  rw [← SchwartzMap.fourier_coe]
  apply integral_congr_ae
  filter_upwards [((volume : Measure Space).measurePreserving_sub_left x).quasiMeasurePreserving.ae hv] with y hy
  exact congrArg (fun w ↦ (𝓕 ψ : 𝓢(Space, ℂ)) y * w) hy

/-- The cutoff of a physical L² slice vanishes almost everywhere outside the
closed support of the cutoff. -/
theorem ae_schwartzMulL2_eq_zero_off_tsupport (ψ : 𝓢(Space, ℂ)) (u : L2Space) :
    (schwartzMulL2 ψ u : Space → ℂ) =ᵐ[(volume : Measure Space).restrict (tsupport (ψ : Space → ℂ))ᶜ] 0 := by
  filter_upwards [ae_restrict_of_ae (ae_schwartzMulL2 ψ u),
    ae_restrict_mem (isClosed_tsupport (ψ : Space → ℂ)).measurableSet.compl] with x hx hs
  rw [hx, image_eq_zero_of_notMem_tsupport hs, zero_mul, Pi.zero_apply]

/-- The fixed physical cutoff commutes with the time derivative of an L²-valued
field, so the cutoff of its velocity is the velocity of the cutoff field. -/
theorem hasDerivAt_schwartzMulL2 (ψ : 𝓢(Space, ℂ)) {u : ℝ → L2Space} {v : L2Space} {a : ℝ}
    (hu : HasDerivAt u v a) :
    HasDerivAt (fun b ↦ schwartzMulL2 ψ (u b)) (schwartzMulL2 ψ v) a :=
  ((schwartzMulL2 ψ).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt a hu

/-- For real `ψ`, the final cutoff preserves the spatial Hermitian symmetry
of the Fourier profile on the product measure. -/
theorem joint_hermitian_ae.joinRegularCutoff {ν : Measure ℝ}
    (ψ : 𝓢(Space, ℂ)) (hψ : ∀ x, (ψ x).im = 0)
    {v : ST → ℂ} (hv : Measurable v) (hr : joint_hermitian_ae (ν.prod dx) v) :
    joint_hermitian_ae (ν.prod dx) (joinRegularCutoff ψ v) := by
  have hk : hermitian_ae (𝓕 (ψ : Space → ℂ)) := by
    rw [show (ψ : Space → ℂ) = fun x ↦ ((ψ x).re : ℂ) from
      funext (fun x ↦ Complex.ext rfl (hψ x))]
    exact hermitian_ae_fourier_ofReal (fun x ↦ (ψ x).re)
  apply joint_hermitian_ae.of_ae_slice (f := fun a x ↦ NLW.joinRegularCutoff ψ v (a, x))
    (measurable_complexConvolution (f := fun _ x ↦ 𝓕 (ψ : Space → ℂ) x)
      (g := fun a x ↦ v (a, x)) ((measurable_join_regular_cutoff_coeff ψ).comp measurable_snd) hv)
  have hs := joint_hermitian_ae.ae_slice (f := fun a x ↦ v (a, x)) hr
  exact hs.mono fun a ha ↦ show hermitian_ae (complexConvolution _ (fun x ↦ v (a, x))) from
    hk.complexConvolution ha

private theorem integrable_join_regular_cutoff_test {a₀ : ℝ} {u : ℝ → L2Space} {φ : ℝ → ℝ}
    (hu : LocallyIntegrableOn u (Ioi a₀)) (hφ : Continuous φ)
    (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioi a₀) :
    Integrable (fun a ↦ φ a • u a) := by
  have hi := (hu.integrableOn_compact_subset hs hc).continuousOn_smul hφ.continuousOn hc
  exact hi.integrable_of_forall_notMem_eq_zero fun a ha ↦
    by rw [image_eq_zero_of_notMem_tsupport ha, zero_smul]

/-- Multiplication by the fixed cutoff preserves the Bochner weak velocity
on the open time tail. -/
theorem weak_time_deriv_schwartzMulL2 (ψ : 𝓢(Space, ℂ)) {a₀ : ℝ} {u v : ℝ → L2Space}
    (hu : LocallyIntegrableOn u (Ioi a₀)) (hv : LocallyIntegrableOn v (Ioi a₀))
    (hweak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a₀ →
      (∫ a, deriv φ a • u a) = -(∫ a, φ a • v a)) :
    LocallyIntegrableOn (fun a ↦ schwartzMulL2 ψ (u a)) (Ioi a₀) ∧
    LocallyIntegrableOn (fun a ↦ schwartzMulL2 ψ (v a)) (Ioi a₀) ∧
    ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a₀ →
      (∫ a, deriv φ a • schwartzMulL2 ψ (u a)) =
        -(∫ a, φ a • schwartzMulL2 ψ (v a)) := by
  let M := (schwartzMulL2 ψ).restrictScalars ℝ
  refine ⟨M.locallyIntegrableOn_comp hu, M.locallyIntegrableOn_comp hv, ?_⟩
  intro φ hφ hc hs
  have hi := integrable_join_regular_cutoff_test hu (contDiff_infty_iff_deriv.mp hφ).2.continuous
    hc.deriv (tsupport_deriv_subset.trans hs)
  have hj := integrable_join_regular_cutoff_test hv hφ.continuous hc hs
  change (∫ a, deriv φ a • M (u a)) = -(∫ a, φ a • M (v a))
  simp_rw [← M.map_smul]
  rw [M.integral_comp_comm hi, M.integral_comp_comm hj, hweak φ hφ hc hs, M.map_neg]

/-- The two terminal coordinate norms from `JoinBackwardOutputs` dominate the
corresponding input regular norm for the final cutoff, at any threshold. -/
theorem joinRegularProfile_le_of_backwardWaveWeight
    {t K : ℕ → ℝ} {γ h δ s : ℝ}
    (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i) (hh : 0 < h) (hδ : 0 ≤ δ)
    {ν : Measure ST} (ha : ∀ᵐ z ∂ν, 0 ≤ z.1 ∧ 1 ≤ L[h, δ] z.1)
    (j : ℕ) (v : ST → ℂ) :
    let T := fun z : ST ↦ (backwardWaveWeight h δ γ A t 0 z.1 *
      (d4 (H h δ z.1) (λ₀ z.2) * (λ₀ z.2)⁻¹ ^ j)) • v z
    MemLp T 2 ν → MemLp (joinRegularProfile hB t K γ h δ s j v) 2 ν ∧
      lpNorm (joinRegularProfile hB t K γ h δ s j v) 2 ν ≤ lpNorm T 2 ν := by
  intro T hT
  let S := fun z : ST ↦ backwardWaveWeight h δ γ A t 0 z.1 *
    (d4 (H h δ z.1) (λ₀ z.2) * (λ₀ z.2)⁻¹ ^ j)
  have hH : Measurable (H h δ) := (show Continuous (H h δ) by unfold sourceScheduleScale; fun_prop).measurable
  have hbr : Measurable (fun z : ST ↦ λ₀ z.2) :=
    lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd
  have hd : Measurable (fun z : ST ↦ d4 (H h δ z.1) (λ₀ z.2)) :=
    ((((hH.comp measurable_fst).pow_const (5 : ℕ)).mul hbr).pow_const (4 : ℕ)).const_add 1
  have hS : Measurable S := by
    have hlim : Tendsto A atTop atTop :=
      tendsto_atTop_mono (fun i ↦ sub_le_self _ (Real.sqrt_nonneg (A i))) hB
    have hw := measurable_backwardWaveWeight (h := h) (δ := δ) (γ := γ) ht hlim 0
    exact (hw.comp measurable_fst).mul (hd.mul (hbr.inv.pow_const j))
  have hSpos (z : ST) (hz : 1 ≤ L[h, δ] z.1) : 0 < S z := by
    simp only [S, backwardWaveWeight, sourceTimeWeight, zpow_zero, mul_one]
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos (zero_lt_one.trans_le hz) _) (Real.exp_pos _))
      (mul_pos (by unfold d4; positivity) (pow_pos (inv_pos.mpr (japaneseBracket_pos _)) _))
  have hvm : AEStronglyMeasurable v ν :=
    (hS.inv.aestronglyMeasurable.smul hT.aestronglyMeasurable).congr
      (ha.mono fun z hz ↦ inv_smul_smul₀ (hSpos z hz.2).ne' (v z))
  have hP : AEStronglyMeasurable (joinRegularProfile hB t K γ h δ s j v) ν := by
    simp_rw [funext (join_regular_profile_eq_temporalProductWeight hB t K γ h δ s j v)]
    have hm := measurable_temporalProductWeight hB (t := t) (K := K) (γ := γ)
      (h := h) (δ := δ) (s := s) ht measurable_id 1 0 (-(j : ℝ)) 0
    exact hm.aestronglyMeasurable.smul hvm
  have hdom : ∀ᵐ z ∂ν, ‖joinRegularProfile hB t K γ h δ s j v z‖ ≤ ‖T z‖ := by
    filter_upwards [ha] with z hz
    have hw : smoothScheduleWeight hB t K γ h δ s z.1 (λ₀ z.2) ≤
        Real.exp (smoothLevelLimit γ (δ / 32) A t z.1) := by
      rw [← sourceFullExponent_eq_smoothLevelLimit ht hB, sourceFullExponent,
        smoothScheduleWeight, thresholdWeight]
      exact Real.exp_le_exp.mpr (add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg
        (fun _ hi ↦ (mem_thresholdLevels.mp hi).1)
        (fun i _ _ ↦ (smoothStageIncrement_nonneg_le (ht i) (hA i) hδ hz.1).1)))
    have hw' : smoothScheduleWeight hB t K γ h δ s z.1 (λ₀ z.2) ≤
        backwardWaveWeight h δ γ A t 0 z.1 := by
      simp only [backwardWaveWeight, sourceTimeWeight, zpow_zero, mul_one]
      exact hw.trans (le_mul_of_one_le_left (Real.exp_pos _).le
        (Real.one_le_rpow hz.2 (by norm_num)))
    have hμ : λ₀ z.2 ≤ sourceTemporalMultiplier h δ z.1 (λ₀ z.2) :=
      le_add_of_nonneg_right (inv_nonneg.mpr (mul_pos hh (Real.exp_pos _)).le)
    have hμp : 0 < sourceTemporalMultiplier h δ z.1 (λ₀ z.2) :=
      (japaneseBracket_pos _).trans_le hμ
    have hμ' := pow_le_pow_left₀ (inv_nonneg.mpr hμp.le)
      (inv_anti₀ (japaneseBracket_pos _) hμ) j
    have hd₀ : 0 ≤ d4 (H h δ z.1) (λ₀ z.2) := by unfold d4; positivity
    have hw₀ : 0 ≤ smoothScheduleWeight hB t K γ h δ s z.1 (λ₀ z.2) := (Real.exp_pos _).le
    unfold joinRegularProfile sourceTemporalWeightedProfile
    change ‖_‖ ≤ ‖S z • v z‖
    rw [smul_smul, norm_smul, norm_smul, Real.norm_of_nonneg (hSpos z hz.2).le,
      Real.norm_of_nonneg (mul_nonneg hd₀ (mul_nonneg hw₀ (pow_nonneg (inv_nonneg.mpr hμp.le) _)))]
    rw [mul_left_comm (d4 (H h δ z.1) (λ₀ z.2))]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hw'
      (mul_le_mul_of_nonneg_left hμ' hd₀)
      (mul_nonneg hd₀ (pow_nonneg (inv_nonneg.mpr hμp.le) _)) (hw₀.trans hw')) (norm_nonneg _)
  refine ⟨hT.of_le hP hdom, ?_⟩
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hT.eLpNorm_ne_top (eLpNorm_mono_ae hP hdom)

/-- The regular Fourier profile distributes over field addition. -/
theorem joinRegularProfile_add
    (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (t K : ℕ → ℝ) (γ h δ s : ℝ) (j : ℕ) (u v : ST → ℂ) :
    joinRegularProfile hB t K γ h δ s j (u + v) =
      joinRegularProfile hB t K γ h δ s j u + joinRegularProfile hB t K γ h δ s j v := by
  funext z
  simp only [joinRegularProfile, sourceTemporalWeightedProfile, Pi.add_apply, smul_add]

/-- The cutoff of the sum of the localized low join and the terminal field
satisfies both final regular estimates. The terminal inputs use the zero-order
and one-loss weights furnished by the backward solver. -/
theorem exists_join_regular_cutoff_sum_bound (ρ ψ : 𝓢(Space, ℂ))
    (hρ : (ρ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ ↦ 1)
    {h δ Cb : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (hCb : 0 < Cb) :
    ∃ (C₁ C₂ a₀ : ℝ) (b : ℕ → ℝ), 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ {A : ℕ → ℝ} (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
        (t K : ℕ → ℝ) (γ : ℝ),
        (∀ i, 0 < t i) → (∀ i, 0 ≤ A i) → (∀ i, 1 ≤ K i) →
        Monotone (fun i ↦ A i - Real.sqrt (A i)) →
        (∀ i, b i ≤ A i - Real.sqrt (A i)) →
        ∀ {ν : Measure ℝ} [SFinite ν], (∀ᵐ a ∂ν, a₀ ≤ a) →
        ∀ w wDt u uDt : ST → ℂ,
        let W := sourceTemporalWeightedProfile hB t K γ h δ (2 * Cb)
        let T := fun (j : ℕ) (v : ST → ℂ) (z : ST) ↦ (backwardWaveWeight h δ γ A t 0 z.1 *
          (d4 (H h δ z.1) (λ₀ z.2) * (λ₀ z.2)⁻¹ ^ j)) • v z
        MemLp (W 0 w) 2 (ν.prod dx) → MemLp (W 1 wDt) 2 (ν.prod dx) →
        MemLp (T 0 u) 2 (ν.prod dx) → MemLp (T 1 uDt) 2 (ν.prod dx) →
        let q := fun z ↦ joinLowSymbol ρ h δ z * w z + u z
        let qDt := fun z ↦ joinLowSymbol ρ h δ z * wDt z + joinLowSymbolDt ρ h δ z * w z + uDt z
        let Q := joinRegularProfile hB t K γ h δ (4 * Cb) 0 (joinRegularCutoff ψ q)
        let QDt := joinRegularProfile hB t K γ h δ (4 * Cb) 1 (joinRegularCutoff ψ qDt)
        (∀ᵐ z ∂(ν.prod dx), Integrable (fun y ↦ 𝓕 (ψ : Space → ℂ) y * q (z.1, z.2 - y))) ∧
        (∀ᵐ z ∂(ν.prod dx), Integrable (fun y ↦ 𝓕 (ψ : Space → ℂ) y * qDt (z.1, z.2 - y))) ∧
        MemLp Q 2 (ν.prod dx) ∧ MemLp QDt 2 (ν.prod dx) ∧
        lpNorm Q 2 (ν.prod dx) + lpNorm QDt 2 (ν.prod dx) ≤
          C₂ * (C₁ * (lpNorm (W 0 w) 2 (ν.prod dx) + lpNorm (W 1 wDt) 2 (ν.prod dx)) +
            (lpNorm (T 0 u) 2 (ν.prod dx) + lpNorm (T 1 uDt) 2 (ν.prod dx))) := by
  obtain ⟨C₁, hC₁, hlow⟩ := exists_join_low_field_regular_bound ρ hρ δ
  obtain ⟨C₂, a₁, b, hC₂, hlog, hcut⟩ := exists_joinRegularCutoff_regular_bound ψ hh hh₁ hδ hCb
  refine ⟨C₁, C₂, max 0 a₁, b, hC₁, hC₂, ?_⟩
  intro A hB t K γ ht hA hK hmono hb ν _ hν w wDt u uDt W T hw hwDt hu huDt q qDt Q QDt
  have hν' := hν.mono fun a ha ↦ (le_max_right 0 a₁).trans ha
  have hL : ∀ᵐ z ∂(ν.prod dx), 1 < L[h, δ] z.1 :=
    Measure.quasiMeasurePreserving_fst.ae (hν'.mono fun a ha ↦ hlog a ha)
  have hT : ∀ᵐ z ∂(ν.prod dx), 0 ≤ z.1 ∧ 1 ≤ L[h, δ] z.1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hν, hL] with z hz hl
    exact ⟨(le_max_left 0 a₁).trans hz, hl.le⟩
  obtain ⟨hl, hlDt, hnLow⟩ := hlow hh hL hB t K γ Cb w wDt hw hwDt
  obtain ⟨hU, hUn⟩ := joinRegularProfile_le_of_backwardWaveWeight
    (K := K) (s := 2 * Cb) hB ht hA hh hδ.le hT 0 u hu
  obtain ⟨hUDt, hUDtn⟩ := joinRegularProfile_le_of_backwardWaveWeight
    (K := K) (s := 2 * Cb) hB ht hA hh hδ.le hT 1 uDt huDt
  let R := joinRegularProfile hB t K γ h δ (2 * Cb)
  have hsum : R 0 q = R 0 (fun z ↦ joinLowSymbol ρ h δ z * w z) + R 0 u :=
    joinRegularProfile_add hB t K γ h δ (2 * Cb) 0 _ _
  have hsumDt : R 1 qDt =
      R 1 (fun z ↦ joinLowSymbol ρ h δ z * wDt z + joinLowSymbolDt ρ h δ z * w z) + R 1 uDt :=
    joinRegularProfile_add hB t K γ h δ (2 * Cb) 1 _ _
  obtain ⟨hqi, hQ, hQn⟩ := hcut hB t K γ ht hA hK hmono hb hν' (Nat.zero_le 1) q
    (by change MemLp (R 0 q) 2 (ν.prod dx); rw [hsum]; exact hl.add hU)
  obtain ⟨hdi, hQDt, hQDtn⟩ := hcut hB t K γ ht hA hK hmono hb hν' (j := 1) le_rfl qDt
    (by change MemLp (R 1 qDt) 2 (ν.prod dx); rw [hsumDt]; exact hlDt.add hUDt)
  refine ⟨hqi, hdi, hQ, hQDt, (add_le_add hQn hQDtn).trans ?_⟩
  change C₂ * lpNorm (R 0 q) 2 (ν.prod dx) + C₂ * lpNorm (R 1 qDt) 2 (ν.prod dx) ≤ _
  rw [← mul_add, hsum, hsumDt]
  apply mul_le_mul_of_nonneg_left _ hC₂
  have hf := lpNorm_add_le hl (by norm_num : (1 : ℝ≥0∞) ≤ 2) (g := R 0 u)
  have hg := lpNorm_add_le hlDt (by norm_num : (1 : ℝ≥0∞) ≤ 2) (g := R 1 uDt)
  exact (add_le_add (hf.trans (add_le_add le_rfl hUn)) (hg.trans (add_le_add le_rfl hUDtn))).trans
    ((add_add_add_comm _ _ _ _).le.trans (add_le_add hnLow le_rfl))

end NLW
