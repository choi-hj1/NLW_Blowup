module

public import NLW.Scalar.LevelGapRealizedBudget

import all NLW.Scalar.LevelGapActualAnnulus
import all NLW.Scalar.LevelGapPrincipalSynthesis
import all NLW.Scalar.LevelGapFreeInsertion
import all NLW.Scalar.LevelGapReverseAction
import all NLW.Scalar.LevelGapCommutatorDecomposition
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Physical displacement and principal insertion estimates -/

public section

noncomputable section

open Function Filter MeasureTheory Set
open scoped ContDiff FourierTransform SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Sc" => 𝓢(Space, ℂ)
local notation "Σ" => (volume + Measure.dirac (0 : Space))
local notation "κ" => (2 * Real.pi)
local notation "T" => Lp.fourierTransformₗᵢ Space ℂ
local notation "GapL²" => WithLp 2 (L² × L²)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

/-- The realized principal insertion action on a Hill row follows from
its two measured symbol envelopes. The operator identity is produced by
the midpoint composition on the actual Fourier square. -/
theorem exists_realized_principal_action_on_hill_rows
    (N w : ℕ → ℝ) (σ : ℕ → ℕ) (i : ℕ)
    (hn : 0 < N (σ i)) (hw : 0 < w (σ i))
    (V : ℝ → ℝ) (S : ℝ → Mat) (θ : ℝ → ℝ)
    {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ}
    (hH : Continuous H) (hg : ∀ j k, Continuous (g j k))
    (a : ℝ) (hHa : H a ∈ Ioc (0 : ℝ) 1) (x₀ : Space) (F G D : Space × Space → ℂ)
    {c C Cb : ℝ} (hc : 0 < c) (hC : 0 < C) (hCb : 0 < Cb)
    (hEll : ∀ y ν : Space,
      c * ‖ν‖ ^ 2 ≤ (∑ j, ∑ k, g j k (a, y) * ν j * ν k) ∧
        (∑ j, ∑ k, g j k (a, y) * ν j * ν k) ≤ C * ‖ν‖ ^ 2)
    (Qop : Fin 2 → Fin 2 → L² →L[ℂ] L²)
    (z : GapL²) (v : Fin 2 → Sc)
    (hz : ∀ k, (T (physicalGapRow z k) : L²) =ᵐ[volume] (v k : Space → ℂ)) :
    let profile := levelGapPhysicalProfile V S (levelGapRadialCutoff (N (σ i)) (w (σ i))) 1
      (fun p ↦ levelScheduleMetric g p.1 p.2) H θ a
    let kernel := levelGapPhysicalMatrixKernel profile x₀
    (∀ j k u, Qop j k u =ᵐ[volume]
      weylFourierOp kernel.measure (fun x ξ ↦ kernel.amplitude x ξ j k) u) →
    let K := fun j ↦ N (σ j) / κ
    let width := fun j ↦ w (σ j) / κ
    let lo := levelTransitionLo K width i
    let hi := levelTransitionHi K width i
    let χ := levelGapCommonCutoff N w σ i V S H θ g a
    let rs := levelGapPrincipalRowSymbols H g lo hi a F G D
    let vel := fun y ξ ↦ (rs (κ • y) ξ).1
    let disp := fun y ξ ↦ (rs (κ • y) ξ).2
    let q := levelGapShiftAmplitude χ (χ x₀)
    0 < 2 * Cb * K i - 1 →
    C * (K i / (2 * Cb)) ^ 2 < lo ^ 2 →
    hi ^ 2 < c * (2 * Cb * K i - 1) ^ 2 →
    (∀ s ∈ ({χ, vel, disp} : Set (Space → Space → ℂ)), ∀ ξ,
      ContDiff ℝ 8 (fun x ↦ s x ξ - s x₀ ξ) ∧ HasCompactSupport (fun x ↦ s x ξ - s x₀ ξ)) →
    ∃ ρ > (0 : ℝ), ∀ (n : ℕ) (k : Fin 2),
      let row := if decide (k = 0) then disp else vel
      let f := levelGapShiftAmplitude row (row x₀)
      Measurable (Function.uncurry f) → Measurable (Function.uncurry q) →
      ∀ (Q A : Space → ℝ), Measurable Q → Measurable A →
      (∀ z, 0 ≤ Q z) → (∀ z, 0 ≤ A z) →
      (∀ z ξ, ‖f z ξ‖ ≤ A z) → (∀ z ξ, ‖q z ξ‖ ≤ Q z) →
      (∀ z ξ η, ‖f z ξ - f z η‖ ≤ H a * A z * ‖ξ - η‖) →
      (∀ z ξ η, ‖q z ξ - q z η‖ ≤ H a * Q z * ‖ξ - η‖) →
      Integrable (fun z ↦ A z * (1 + ‖z‖) ^ 5) Σ →
      Integrable (fun z ↦ Q z * (1 + ‖z‖) ^ 5) Σ →
      Integrable (fun z ↦ A z * (1 + ‖z‖) ^ (2 * (2 * n + 25) + 5)) Σ →
      Integrable (fun z ↦ Q z * (1 + ‖z‖) ^ (2 * (2 * n + 25) + 5)) Σ →
      ∀ {L₁ L₂ D₁ D₂ : ℝ},
      (∫ z, A z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ L₁ →
      (∫ z, Q z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ L₂ →
      (∫ z, A z * (1 + ‖z‖) ^ (2 * (2 * n + 25) + 5) ∂Σ) ≤ D₁ * (H a)⁻¹ ^ (2 * n + 25 + 6) →
      (∫ z, Q z * (1 + ‖z‖) ^ (2 * (2 * n + 25) + 5) ∂Σ) ≤ D₂ * (H a)⁻¹ ^ (2 * n + 25 + 5) →
      let RowLp := Lp ℂ 2 (volume : Measure Space)
      let m := 2 * (2 * n + 25)
      let C₀ := ∫ z : Space, japaneseBracket z ^ (-4 : ℤ) ∂Σ
      ∃ P R E : RowLp →L[ℂ] RowLp, ‖P‖ ≤ L₁ ∧ ‖R‖ ≤ H a * (L₁ * (L₂ + C₀)) ∧
        ‖E‖ ≤ (2 : ℝ) ^ m * (D₁ * (L₂ + C₀) + L₁ * (D₂ + C₀)) * ρ⁻¹ ^ m * H a ^ (2 * n + 20) ∧
        weylFourierOp Σ f (v k) =ᵐ[volume]
          (P (T (physicalGapRow (levelGapWeylBlock Qop z) k)) -
            (R (levelGapFrequencyProjection (measurableSet_enlargedAnnularBand (H a) (K i) Cb)
                (T (physicalGapRow z k))) + E (T (physicalGapRow z k))) : RowLp) := by
  intro profile kernel hQ K width lo hi χ rs vel disp q hout hlo hhi hdata
  obtain ⟨ρ, hρ, hins⟩ := exists_scheduled_principal_hill_insertion_with_moments N w σ i hn hw V S θ
    hH hg a hHa x₀ F G D hc hC hCb hEll hout hlo hhi hdata
  refine ⟨ρ, hρ, ?_⟩
  intro n k row f hfM hqM Q A hQm hAm hQn hAn hf hq hfL hqL ha hq₀ ha' hq₂ L₁ L₂ D₁ D₂ hLa hLq hDa hDq
  obtain ⟨P, R, E, hP, hR, hE, hact⟩ := hins n (decide (k = 0)) hfM hqM
    Q A hQm hAm hQn hAn hf hq hfL hqL ha hq₀ ha' hq₂ hLa hLq hDa hDq
  refine ⟨P, R, E, hP, hR, hE, ?_⟩
  exact ae_realized_gap_principal_insertion_on_hill_rows N w σ i V S H θ g a x₀ Cb Qop z v hz
    (fun _ ↦ f) (fun _ ↦ P) (fun _ ↦ R) (fun _ ↦ E) hQ (fun _ ↦ hact) k

private theorem iteratedFDeriv_complex_const_mul
    {f : Space → ℂ} {n : ℕ} {x : Space} (hf : ContDiffAt ℝ n f x) (c : ℂ) :
    iteratedFDeriv ℝ n (fun y ↦ c * f y) x = c • iteratedFDeriv ℝ n f x := by
  simpa only [smul_eq_mul] using iteratedFDeriv_const_smul_apply' (a := c) hf

private theorem displacement_covector_affine_jet
    (i : Fin 3) (z : Space) {H : ℝ} (hH : 0 ≤ H) :
    let c (ξ : Space) := (H : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) *
      ((ξ - (1 / 2 : ℝ) • z) i : ℂ)
    (∀ ξ (n : ℕ), ‖iteratedFDeriv ℝ n c ξ‖ ≤ κ * H ^ n * (1 + H * ‖ξ‖ + H * ‖z‖)) := by
  intro c ξ n
  let L : Space →L[ℝ] ℂ :=
    ((H : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) • (Complex.ofRealCLM.comp (EuclideanSpace.proj i))
  have hL (x : Space) : L x = (H : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * (x i : ℂ) := by
    rfl
  have hLnorm (x : Space) : ‖L x‖ ≤ (H * κ) * ‖x‖ := by
    rw [hL, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hH,
      Real.norm_of_nonneg Real.pi_pos.le, show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le x i) (mul_nonneg hH (by positivity))
  have hc (x : Space) : c x = L x - L ((1 / 2 : ℝ) • z) := by
    rw [← map_sub, hL]
  have hd (x : Space) : fderiv ℝ c x = L := by
    rw [show c = fun y ↦ L y - L ((1 / 2 : ℝ) • z) from funext hc, fderiv_sub_const, L.fderiv]
  have hκ : 0 ≤ κ := by positivity
  have hrad : 0 ≤ 1 + H * ‖ξ‖ + H * ‖z‖ := by positivity
  obtain rfl | n := n
  · rw [norm_iteratedFDeriv_zero, pow_zero, mul_one]
    have hnorm : ‖ξ - (1 / 2 : ℝ) • z‖ ≤ ‖ξ‖ + ‖z‖ := by
      refine (norm_sub_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)
    change ‖L (ξ - (1 / 2 : ℝ) • z)‖ ≤ _
    calc
      _ ≤ (H * κ) * ‖ξ - (1 / 2 : ℝ) • z‖ := hLnorm _
      _ ≤ (H * κ) * (‖ξ‖ + ‖z‖) := mul_le_mul_of_nonneg_left hnorm (mul_nonneg hH hκ)
      _ = κ * (H * ‖ξ‖ + H * ‖z‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hκ
  obtain rfl | n := n
  · rw [norm_iteratedFDeriv_one, hd, pow_one]
    refine (L.opNorm_le_bound (mul_nonneg hH hκ) hLnorm).trans ?_
    rw [mul_comm H]
    exact le_mul_of_one_le_right (mul_nonneg hκ hH)
      (by linarith only [mul_nonneg hH (norm_nonneg ξ), mul_nonneg hH (norm_nonneg z)])
  rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ c = fun _ ↦ L from funext hd,
    iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _)]
  simp only [Pi.zero_apply, norm_zero]
  exact mul_nonneg (mul_nonneg hκ (pow_nonneg hH _)) hrad

private theorem displacement_covector_product_jet
    {H : ℝ} (hH : 0 ≤ H) (z ξ : Space) (i j : Fin 3) {n : ℕ} (hn : n ≤ 3) :
    let c (k : Fin 3) (η : Space) := (H : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) *
      ((η - (1 / 2 : ℝ) • z) k : ℂ)
    ‖iteratedFDeriv ℝ n (fun η ↦ c i η * c j η) ξ‖ ≤
      (8 * κ ^ 2) * H ^ n * (1 + H * ‖ξ‖ + H * ‖z‖) ^ 2 := by
  intro c
  let W := 1 + H * ‖ξ‖ + H * ‖z‖
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have hc (k : Fin 3) : ContDiff ℝ ∞ (c k) := by
    have hs : ContDiff ℝ ∞ (fun η : Space ↦ η - (1 / 2 : ℝ) • z) := contDiff_id.sub contDiff_const
    have ht := (Complex.ofRealCLM.comp (EuclideanSpace.proj k)).contDiff.comp hs
    exact (contDiff_const (c := (H : ℂ) * (2 * (Real.pi : ℂ) * Complex.I))).mul ht
  have hcB (k : Fin 3) (m : ℕ) : ‖iteratedFDeriv ℝ m (c k) ξ‖ ≤ κ * H ^ m * W :=
    displacement_covector_affine_jet k z hH ξ m
  refine (norm_iteratedFDeriv_mul_le (hc i) (hc j) ξ (n := n) (by simp)).trans ?_
  have hκ : 0 ≤ κ := by positivity
  have hsum : (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ)) = (2 : ℝ) ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  have hpow : (2 : ℝ) ^ n ≤ 8 :=
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn).trans_eq (by norm_num)
  calc
    _ ≤ ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (κ ^ 2 * H ^ n * W ^ 2) := by
      apply Finset.sum_le_sum
      intro k hk
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left
        ((mul_le_mul (hcB i k) (hcB j (n - k)) (norm_nonneg _) (by positivity)).trans_eq ?_)
        (Nat.cast_nonneg _)
      calc
        _ = κ ^ 2 * (H ^ k * H ^ (n - k)) * W ^ 2 := by ring
        _ = _ := by rw [← pow_add, Nat.add_sub_of_le hkn]
    _ = (2 : ℝ) ^ n * (κ ^ 2 * H ^ n * W ^ 2) := by rw [← Finset.sum_mul, hsum]
    _ ≤ 8 * (κ ^ 2 * H ^ n * W ^ 2) :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = _ := by ring

private theorem measurable_displacement_fourier_coefficient (v : Sc) (c : ℂ) :
    Measurable (fun z : Space ↦ if z = 0 then c else (𝓕 v : Sc) z) :=
  measurable_const.ite (measurableSet_singleton _) (𝓕 v : Sc).continuous.measurable

/-- A shift envelope of the actual quadratic displacement amplitude.
Each summand includes its metric or constant-potential atom at zero. -/
@[expose] def levelGapDisplacementShiftDensity
    (q₂ : Fin 3 → Fin 3 → Sc) (q₁ : Fin 3 → Sc) (q₀ : Sc)
    (g₀ : Fin 3 → Fin 3 → ℝ) (b : ℝ) (z : Space) : ℝ :=
  (∑ i, ∑ j, 8 * κ ^ 2 * ‖if z = 0 then -(g₀ i j : ℂ) else (𝓕 (q₂ i j) : Sc) z‖) +
    (∑ i, κ * ‖if z = 0 then (0 : ℂ) else (𝓕 (q₁ i) : Sc) z‖) +
    ‖if z = 0 then ((b ^ 2 : ℝ) : ℂ) else (𝓕 q₀ : Sc) z‖

theorem measurable_levelGapDisplacementShiftDensity
    (q₂ : Fin 3 → Fin 3 → Sc) (q₁ : Fin 3 → Sc) (q₀ : Sc)
    (g₀ : Fin 3 → Fin 3 → ℝ) (b : ℝ) :
    Measurable (levelGapDisplacementShiftDensity q₂ q₁ q₀ g₀ b) := by
  exact ((Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ measurable_const.mul
    (measurable_displacement_fourier_coefficient (q₂ i j) (-(g₀ i j : ℂ))).norm).add
    (Finset.measurable_sum _ fun i _ ↦ measurable_const.mul
      (measurable_displacement_fourier_coefficient (q₁ i) 0).norm)).add
    (measurable_displacement_fourier_coefficient q₀ ((b ^ 2 : ℝ) : ℂ)).norm

theorem levelGapDisplacementShiftDensity_nonneg
    (q₂ : Fin 3 → Fin 3 → Sc) (q₁ : Fin 3 → Sc) (q₀ : Sc)
    (g₀ : Fin 3 → Fin 3 → ℝ) (b : ℝ) (z : Space) :
    0 ≤ levelGapDisplacementShiftDensity q₂ q₁ q₀ g₀ b z := by
  dsimp only [levelGapDisplacementShiftDensity]
  positivity

private theorem displacement_covector_jet_sum
    {ι : Type*} [Fintype ι] {f : ι → Space → ℂ} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    {n : ℕ} {x : Space} {C : ℝ} {A : ι → ℝ}
    (h : ∀ i, ‖iteratedFDeriv ℝ n (f i) x‖ ≤ A i * C) :
    ‖iteratedFDeriv ℝ n (fun y ↦ ∑ i, f i y) x‖ ≤ (∑ i, A i) * C := by
  rw [iteratedFDeriv_fun_sum_apply (fun i _ ↦ ((hf i).of_le (by simp)).contDiffAt)]
  exact ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ h i)).trans_eq (Finset.sum_mul _ _ _).symm

private theorem displacement_covector_jet_add
    {f g : Space → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {n : ℕ} {x : Space} {A B C : ℝ}
    (hA : ‖iteratedFDeriv ℝ n f x‖ ≤ A * C) (hB : ‖iteratedFDeriv ℝ n g x‖ ≤ B * C) :
    ‖iteratedFDeriv ℝ n (fun y ↦ f y + g y) x‖ ≤ (A + B) * C := by
  rw [fun_iteratedFDeriv_add_apply ((hf.of_le (by simp)).contDiffAt) ((hg.of_le (by simp)).contDiffAt)]
  exact ((norm_add_le _ _).trans (add_le_add hA hB)).trans_eq (add_mul _ _ _).symm

/-- The actual displacement polynomial supplies the covector jet bounds
for the cubic remainder on the displacement, with the semiclassical
factor paid once per derivative. -/
theorem level_gap_displacement_synthesis_covector_jets
    (q₂ : Fin 3 → Fin 3 → Sc) (q₁ : Fin 3 → Sc) (q₀ : Sc)
    (g₀ : Fin 3 → Fin 3 → ℝ) (b : ℝ) {H : ℝ} (hH : 0 ≤ H) (hH₁ : H ≤ 1) :
    let f := levelGapDisplacementSynthesisAmplitude q₂ q₁ q₀ g₀ b H
    let A := levelGapDisplacementShiftDensity q₂ q₁ q₀ g₀ b
    (∀ z, ContDiff ℝ ∞ (f z)) ∧
    (∀ z ξ (n : ℕ), n ≤ 3 → ‖iteratedFDeriv ℝ n (f z) ξ‖ ≤
      A z * H ^ n * (1 + H * ‖ξ‖ + H * ‖z‖) ^ 2) := by
  intro f A
  let c (z : Space) (i : Fin 3) (η : Space) := (H : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) *
    ((η - (1 / 2 : ℝ) • z) i : ℂ)
  let a₂ (z : Space) (i j : Fin 3) := if z = 0 then -(g₀ i j : ℂ) else (𝓕 (q₂ i j) : Sc) z
  let a₁ (z : Space) (i : Fin 3) := if z = 0 then (0 : ℂ) else (𝓕 (q₁ i) : Sc) z
  let a₀ (z : Space) := if z = 0 then ((b ^ 2 : ℝ) : ℂ) else (𝓕 q₀ : Sc) z
  let f₂ (z : Space) (i j : Fin 3) (η : Space) := a₂ z i j * (c z i η * c z j η)
  let f₁ (z : Space) (i : Fin 3) (η : Space) := ((H : ℂ) * a₁ z i) * c z i η
  let f₀ (z : Space) (_ : Space) := (H : ℂ) ^ 2 * a₀ z
  have he (z : Space) : f z = fun η ↦ (∑ i, ∑ j, f₂ z i j η) + (∑ i, f₁ z i η) + f₀ z η := by
    funext η
    simp only [f, f₂, f₁, f₀, a₂, a₁, a₀, c, levelGapDisplacementSynthesisAmplitude,
      levelGapMonomialShift, levelDifferentialWeylAmplitude, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, mul_assoc]
  have hc (z : Space) (i : Fin 3) : ContDiff ℝ ∞ (c z i) := by
    have hs : ContDiff ℝ ∞ (fun η : Space ↦ η - (1 / 2 : ℝ) • z) := contDiff_id.sub contDiff_const
    exact contDiff_const.mul ((Complex.ofRealCLM.comp (EuclideanSpace.proj i)).contDiff.comp hs)
  have hf₂ (z : Space) (i j : Fin 3) : ContDiff ℝ ∞ (f₂ z i j) :=
    contDiff_const.mul ((hc z i).mul (hc z j))
  have hf₁ (z : Space) (i : Fin 3) : ContDiff ℝ ∞ (f₁ z i) := contDiff_const.mul (hc z i)
  have hf₀ (z : Space) : ContDiff ℝ ∞ (f₀ z) := contDiff_const
  have hs₂ (z : Space) : ContDiff ℝ ∞ (fun η ↦ ∑ i, ∑ j, f₂ z i j η) :=
    ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ hf₂ z i j
  have hs₁ (z : Space) : ContDiff ℝ ∞ (fun η ↦ ∑ i, f₁ z i η) :=
    ContDiff.sum fun i _ ↦ hf₁ z i
  constructor
  · intro z
    rw [he]
    exact ((hs₂ z).add (hs₁ z)).add (hf₀ z)
  intro z ξ n hn
  let W := 1 + H * ‖ξ‖ + H * ‖z‖
  let J := H ^ n * W ^ 2
  have hW : 1 ≤ W := le_add_of_nonneg_right (by positivity) |>.trans
    (le_add_of_nonneg_right (by positivity : 0 ≤ H * ‖z‖))
  have hJ : 0 ≤ J := by dsimp only [J]; positivity
  have hκ : 0 ≤ κ := by positivity
  have h₂ (i j : Fin 3) : ‖iteratedFDeriv ℝ n (f₂ z i j) ξ‖ ≤ (8 * κ ^ 2 * ‖a₂ z i j‖) * J := by
    rw [show f₂ z i j = fun η ↦ a₂ z i j * (c z i η * c z j η) from rfl,
      iteratedFDeriv_complex_const_mul ((hc z i).mul (hc z j) |>.of_le (by simp) |>.contDiffAt), norm_smul]
    exact (mul_le_mul_of_nonneg_left (displacement_covector_product_jet hH z ξ i j hn)
      (norm_nonneg _)).trans_eq (by dsimp only [J, W]; ring)
  have h₁ (i : Fin 3) : ‖iteratedFDeriv ℝ n (f₁ z i) ξ‖ ≤ (κ * ‖a₁ z i‖) * J := by
    rw [show f₁ z i = fun η ↦ ((H : ℂ) * a₁ z i) * c z i η from rfl,
      iteratedFDeriv_complex_const_mul ((hc z i).of_le (by simp) |>.contDiffAt),
      norm_smul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hH]
    have h := displacement_covector_affine_jet i z hH ξ n
    change ‖iteratedFDeriv ℝ n (c z i) ξ‖ ≤ κ * H ^ n * W at h
    calc
      _ ≤ (H * ‖a₁ z i‖) * (κ * H ^ n * W) := mul_le_mul_of_nonneg_left h (by positivity)
      _ ≤ ‖a₁ z i‖ * (κ * H ^ n * W ^ 2) :=
        mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) hH₁)
          (mul_le_mul_of_nonneg_left (le_self_pow₀ hW (by decide : (2 : ℕ) ≠ 0))
            (mul_nonneg hκ (pow_nonneg hH _))) (by positivity) (norm_nonneg _)
      _ = _ := by dsimp only [J]; ring
  have h₀ : ‖iteratedFDeriv ℝ n (f₀ z) ξ‖ ≤ ‖a₀ z‖ * J := by
    cases n with
    | zero =>
      simp only [norm_iteratedFDeriv_zero, f₀, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hH, J, pow_zero, one_mul]
      calc
        _ ≤ (1 : ℝ) * ‖a₀ z‖ := mul_le_mul_of_nonneg_right (pow_le_one₀ hH hH₁) (norm_nonneg _)
        _ ≤ W ^ 2 * ‖a₀ z‖ := mul_le_mul_of_nonneg_right
          (hW.trans (le_self_pow₀ hW (by decide : (2 : ℕ) ≠ 0))) (norm_nonneg _)
        _ = _ := mul_comm _ _
    | succ n =>
      rw [show f₀ z = fun _ ↦ (H : ℂ) ^ 2 * a₀ z from rfl, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero _)]
      simpa only [Pi.zero_apply, norm_zero] using mul_nonneg (norm_nonneg (a₀ z)) hJ
  rw [he]
  have h := displacement_covector_jet_add ((hs₂ z).add (hs₁ z)) (hf₀ z)
    (displacement_covector_jet_add (hs₂ z) (hs₁ z)
      (displacement_covector_jet_sum (fun i ↦ ContDiff.sum fun j _ ↦ hf₂ z i j)
        (fun i ↦ displacement_covector_jet_sum (hf₂ z i) (h₂ i)))
      (displacement_covector_jet_sum (hf₁ z) h₁)) h₀
  simpa only [A, levelGapDisplacementShiftDensity, a₂, a₁, a₀, J, W, mul_assoc] using h

private theorem displacement_covector_measurable_weighted
    {c : Space → ℂ} (hc : Measurable c) {F : Space × Space → ℂ}
    (hF : ContDiff ℝ ∞ F) :
    Measurable (fun p : Space × Space ↦ c p.1 * F p) ∧
      Measurable (fun p : Space × Space ↦ fderiv ℝ (fun y ↦ c p.1 * F (p.1, y)) p.2) := by
  let J := ContinuousLinearMap.inr ℝ Space Space
  let D := (ContinuousLinearMap.compL ℝ Space (Space × Space) ℂ).flip J
  have hD (p : Space × Space) :
      fderiv ℝ (fun y ↦ c p.1 * F (p.1, y)) p.2 = c p.1 • D (fderiv ℝ F p) := by
    have hJ : HasFDerivAt (fun y : Space ↦ (p.1, y)) J p.2 :=
      (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
    have h := (hF.differentiable (by simp) p).hasFDerivAt.comp p.2 hJ
    exact (h.const_smul (c p.1)).fderiv
  refine ⟨(hc.comp measurable_fst).mul hF.continuous.measurable, ?_⟩
  simp only [hD]
  exact (hc.comp measurable_fst).smul
    (D.continuous.comp (hF.fderiv_right (m := 0) (by simp)).continuous).measurable

private theorem displacement_covector_measurable_sum
    {ι : Type*} [Fintype ι] {f : ι → Space → Space → ℂ}
    (hc : ∀ i z, ContDiff ℝ ∞ (f i z))
    (hm : ∀ i, Measurable (Function.uncurry (f i)) ∧
      Measurable (fun p : Space × Space ↦ fderiv ℝ (f i p.1) p.2)) :
    Measurable (fun p : Space × Space ↦ ∑ i, f i p.1 p.2) ∧
      Measurable (fun p : Space × Space ↦ fderiv ℝ (fun y ↦ ∑ i, f i p.1 y) p.2) := by
  refine ⟨Finset.measurable_sum _ fun i _ ↦ (hm i).1, ?_⟩
  have he (p : Space × Space) :
      fderiv ℝ (fun y ↦ ∑ i, f i p.1 y) p.2 =
        ∑ i, fderiv ℝ (f i p.1) p.2 := fderiv_fun_sum fun i _ ↦ (hc i p.1).differentiable (by simp) p.2
  simp only [he]
  exact Finset.measurable_sum _ fun i _ ↦ (hm i).2

private theorem displacement_covector_measurable_add
    {f g : Space → Space → ℂ} (hf : ∀ z, ContDiff ℝ ∞ (f z)) (hg : ∀ z, ContDiff ℝ ∞ (g z))
    (hfm : Measurable (Function.uncurry f) ∧ Measurable (fun p : Space × Space ↦ fderiv ℝ (f p.1) p.2))
    (hgm : Measurable (Function.uncurry g) ∧ Measurable (fun p : Space × Space ↦ fderiv ℝ (g p.1) p.2)) :
    Measurable (fun p : Space × Space ↦ f p.1 p.2 + g p.1 p.2) ∧
      Measurable (fun p : Space × Space ↦ fderiv ℝ (fun y ↦ f p.1 y + g p.1 y) p.2) := by
  refine ⟨hfm.1.add hgm.1, ?_⟩
  have he (p : Space × Space) :
      fderiv ℝ (fun y ↦ f p.1 y + g p.1 y) p.2 =
        fderiv ℝ (f p.1) p.2 + fderiv ℝ (g p.1) p.2 :=
    fderiv_fun_add ((hf p.1).differentiable (by simp) p.2) ((hg p.1).differentiable (by simp) p.2)
  simp only [he]
  exact hfm.2.add hgm.2

theorem measurable_level_gap_displacement_synthesis_covector
    (q₂ : Fin 3 → Fin 3 → Sc) (q₁ : Fin 3 → Sc) (q₀ : Sc)
    (g₀ : Fin 3 → Fin 3 → ℝ) (b H : ℝ) :
    let f := levelGapDisplacementSynthesisAmplitude q₂ q₁ q₀ g₀ b H
    Measurable (Function.uncurry f) ∧
      Measurable (fun p : Space × Space ↦ fderiv ℝ (f p.1) p.2) := by
  intro f
  let c (i : Fin 3) (p : Space × Space) := (H : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) *
    ((p.2 - (1 / 2 : ℝ) • p.1) i : ℂ)
  let a₂ (i j : Fin 3) (z : Space) := if z = 0 then -(g₀ i j : ℂ) else (𝓕 (q₂ i j) : Sc) z
  let a₁ (i : Fin 3) (z : Space) := if z = 0 then (0 : ℂ) else (𝓕 (q₁ i) : Sc) z
  let a₀ (z : Space) := if z = 0 then ((b ^ 2 : ℝ) : ℂ) else (𝓕 q₀ : Sc) z
  let f₂ (i j : Fin 3) (z η : Space) := a₂ i j z * (c i (z, η) * c j (z, η))
  let f₁ (i : Fin 3) (z η : Space) := ((H : ℂ) * a₁ i z) * c i (z, η)
  let f₀ (z : Space) (_ : Space) := (H : ℂ) ^ 2 * a₀ z
  have he : f = fun z η ↦ (∑ i, ∑ j, f₂ i j z η) + (∑ i, f₁ i z η) + f₀ z η := by
    funext z η
    simp only [f, f₂, f₁, f₀, a₂, a₁, a₀, c, levelGapDisplacementSynthesisAmplitude,
      levelGapMonomialShift, levelDifferentialWeylAmplitude, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil, mul_one, mul_assoc]
  have hc (i : Fin 3) : ContDiff ℝ ∞ (c i) := by
    have h₁ : ContDiff ℝ ∞ (fun p : Space × Space ↦ (1 / 2 : ℝ) • p.1) :=
      ((1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ Space Space).contDiff
    have hs : ContDiff ℝ ∞ (fun p : Space × Space ↦ p.2 - (1 / 2 : ℝ) • p.1) :=
      contDiff_snd.sub h₁
    exact contDiff_const.mul ((Complex.ofRealCLM.comp (EuclideanSpace.proj i)).contDiff.comp hs)
  have hcs (i : Fin 3) (z : Space) : ContDiff ℝ ∞ (fun η ↦ c i (z, η)) :=
    (hc i).comp (contDiff_const.prodMk contDiff_id)
  have hs₂ (i j : Fin 3) (z : Space) : ContDiff ℝ ∞ (f₂ i j z) :=
    contDiff_const.mul ((hcs i z).mul (hcs j z))
  have hs₁ (i : Fin 3) (z : Space) : ContDiff ℝ ∞ (f₁ i z) := contDiff_const.mul (hcs i z)
  have hs₀ (z : Space) : ContDiff ℝ ∞ (f₀ z) := contDiff_const
  have hm₂ (i j : Fin 3) := measurable_displacement_fourier_coefficient (q₂ i j) (-(g₀ i j : ℂ))
  have hm₁ (i : Fin 3) := measurable_displacement_fourier_coefficient (q₁ i) 0
  have hm₀ := measurable_displacement_fourier_coefficient q₀ ((b ^ 2 : ℝ) : ℂ)
  have h₂ (i j : Fin 3) := displacement_covector_measurable_weighted (hm₂ i j) ((hc i).mul (hc j))
  have h₁ (i : Fin 3) := displacement_covector_measurable_weighted
    ((measurable_const (a := (H : ℂ))).mul (hm₁ i)) (hc i)
  have h₀' : Measurable (Function.uncurry f₀) ∧
      Measurable (fun p : Space × Space ↦ fderiv ℝ (f₀ p.1) p.2) := by
    refine ⟨measurable_const.mul (hm₀.comp measurable_fst), ?_⟩
    have hz (p : Space × Space) : fderiv ℝ (f₀ p.1) p.2 = 0 :=
      (hasFDerivAt_const (𝕜 := ℝ) (x := p.2) ((H : ℂ) ^ 2 * a₀ p.1)).fderiv
    simp only [hz]
    exact measurable_const
  rw [he]
  exact displacement_covector_measurable_add (fun z ↦
    (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ hs₂ i j z).add (ContDiff.sum fun i _ ↦ hs₁ i z)) hs₀
    (displacement_covector_measurable_add
      (fun z ↦ ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ hs₂ i j z)
      (fun z ↦ ContDiff.sum fun i _ ↦ hs₁ i z)
      (displacement_covector_measurable_sum (fun i z ↦ ContDiff.sum fun j _ ↦ hs₂ i j z)
        (fun i ↦ displacement_covector_measurable_sum (hs₂ i) (h₂ i)))
      (displacement_covector_measurable_sum hs₁ h₁)) h₀'

private theorem integrable_displacement_coefficient_moment (v : Sc) (c : ℂ) (m : ℕ) :
    Integrable (fun z : Space ↦ ‖if z = 0 then c else (𝓕 v : Sc) z‖ * (1 + ‖z‖) ^ m) Σ := by
  have h₁ : Integrable (fun z : Space ↦ ‖(𝓕 v : Sc) z‖ * japaneseBracket z ^ m) := by
    apply integrable_norm_mul_japaneseBracket_pow (𝓕 v : Sc).integrable
    simpa only [mul_comm] using SchwartzMap.integrable_pow_mul volume (𝓕 v : Sc) m
  have h₁' : Integrable (fun z : Space ↦ ‖(𝓕 v : Sc) z‖ * (1 + ‖z‖) ^ m) := by
    refine (h₁.const_mul ((2 : ℝ) ^ m)).mono_nonneg
      (((𝓕 v : Sc).continuous.measurable.norm).mul
        ((measurable_const.add continuous_norm.measurable).pow_const m)).aestronglyMeasurable
        (.of_forall fun z ↦ by positivity) (.of_forall fun z ↦ ?_)
    have hz : 1 + ‖z‖ ≤ 2 * japaneseBracket z := by
      have h := norm_le_japaneseBracket z
      have h' := one_le_japaneseBracket z
      linarith only [h, h']
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hz m) (norm_nonneg _)).trans_eq
      (by rw [mul_pow]; ring)
  have hz : ∀ᵐ z ∂(volume : Measure Space), z ≠ 0 := by
    apply ae_iff.mpr
    have he : {z : Space | ¬ z ≠ 0} = {0} := by ext z; simp
    rw [he]
    exact measure_singleton _
  have hvol : Integrable (fun z : Space ↦ ‖if z = 0 then c else (𝓕 v : Sc) z‖ * (1 + ‖z‖) ^ m) volume :=
    h₁'.congr (hz.mono fun z hz ↦ by simp only [ite_eq_right hz])
  exact hvol.add_measure (integrable_dirac eNorm_lt_top)

/-- Every natural shift moment of the realized displacement density is
finite on the continuous Fourier shifts and the exterior atom. -/
theorem integrable_levelGapDisplacementShiftDensity_moment
    (q₂ : Fin 3 → Fin 3 → Sc) (q₁ : Fin 3 → Sc) (q₀ : Sc)
    (g₀ : Fin 3 → Fin 3 → ℝ) (b : ℝ) (m : ℕ) :
    Integrable (fun z ↦ levelGapDisplacementShiftDensity q₂ q₁ q₀ g₀ b z * (1 + ‖z‖) ^ m) Σ := by
  have h₂ (i j : Fin 3) := (integrable_displacement_coefficient_moment
    (q₂ i j) (-(g₀ i j : ℂ)) m).const_mul (8 * κ ^ 2)
  have h₁ (i : Fin 3) := (integrable_displacement_coefficient_moment (q₁ i) 0 m).const_mul κ
  have h₀ := integrable_displacement_coefficient_moment q₀ ((b ^ 2 : ℝ) : ℂ) m
  have h := ((integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ h₂ i j).add
    (integrable_finsetSum Finset.univ fun i _ ↦ h₁ i)).add h₀
  convert h using 1
  funext z
  simp only [levelGapDisplacementShiftDensity, Pi.add_apply, add_mul, Finset.sum_mul, mul_assoc]

/-- The common lower-row budget applies to the synthesized quadratic
displacement, including the exterior metric and constant potential.
Only the numerical moment bounds of its explicit density remain. -/
theorem exists_realized_gap_five_row_budget_displacement
    {H : ℝ → ℝ} (hH : ∀ t, 0 < H t) (hHs : ContDiff ℝ ∞ H)
    {g : Fin 3 → Fin 3 → ST → ℝ} (hg : ∀ j k, ContDiff ℝ ∞ (g j k))
    {K widths : ℕ → ℝ} (i : ℕ) {c M C : ℝ}
    (hc : 0 < c) (hM : 1 ≤ M) (hcM : 1 ≤ M * Real.sqrt c)
    (hC : 100 * M ≤ C) (hK : 1 ≤ K i) (hw : 0 < widths i)
    (hEll : ∀ (a : ℝ) (y ξ : Space),
      c * ‖ξ‖ ^ 2 ≤ (∑ j, ∑ k, g j k (a, y) * ξ j * ξ k) ∧
      (∑ j, ∑ k, g j k (a, y) * ξ j * ξ k) ≤ M ^ 2 * ‖ξ‖ ^ 2)
    (x₀ : Space) {Lq Ld Lf : ℝ} (hLq : 0 ≤ Lq) (hLd : 0 ≤ Ld) (hLf : 0 ≤ Lf)
    (Uq Ud Uf : ℕ → ℝ) (hUq : ∀ n, 0 ≤ Uq n) (hUd : ∀ n, 0 ≤ Ud n) :
    ∃ L ≥ (0 : ℝ), ∃ D : ℕ → ℝ, (∀ n, 0 ≤ D n) ∧
    ∀ a, H a ≤ 1 → ∀ {B : Fin 3 → ST → ℝ} (b : Fin 3 → Sc)
      (_hb : ∀ j y, b j y = (B j (a, y) : ℂ)) (s st : Sc)
      (q₂ : Fin 3 → Fin 3 → Sc) (q₁s : Fin 3 → Sc) (q₀ : Sc)
      (g₀ : Fin 3 → Fin 3 → ℝ) (bphys : ℝ) (A : Space → ℝ),
    let lo := levelTransitionLo K widths i
    let hi := levelTransitionHi K widths i
    let q := levelMetricComplementWeylAmplitude H g lo hi a x₀
    let q₁ := levelMetricComplementTimeJetAmplitude H g lo hi a x₀ 1
    let d := levelScaledGraphDriftAmplitude B a (H a)
    let Ad := levelGapDriftDensity B a
    let f := levelGapDisplacementSynthesisAmplitude q₂ q₁s q₀ g₀ bphys (H a)
    let Af := levelGapDisplacementShiftDensity q₂ q₁s q₀ g₀ bphys
    Measurable A → (∀ z, 0 ≤ A z) →
    Measurable (Function.uncurry q₁) →
    Measurable (fun p : Space × Space ↦ fderiv ℝ (q p.1) p.2) →
    (∀ z, ContDiff ℝ 3 (q z)) → (∀ z, ContDiff ℝ 3 (q₁ z)) →
    (∀ z ξ (j : ℕ), j ≤ 3 → ‖iteratedFDeriv ℝ j (q z) ξ‖ ≤ A z * H a ^ j) →
    (∀ z ξ (j : ℕ), j ≤ 3 → ‖iteratedFDeriv ℝ j (q₁ z) ξ‖ ≤ A z * H a ^ j) →
    Integrable (fun z ↦ A z * (1 + ‖z‖) ^ 5) Σ →
    Integrable (fun z ↦ Ad z * (1 + ‖z‖) ^ 5) volume →
    (∫ z, A z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ Lq →
    (∫ z, Ad z * (1 + ‖z‖) ^ 5) ≤ Ld →
    (∫ z, Af z * (1 + ‖z‖) ^ 5 ∂Σ) ≤ Lf →
    ∀ n : ℕ,
    let m := 2 * (2 * n + 25)
    Integrable (fun z ↦ A z * (1 + ‖z‖) ^ (m + 5)) Σ →
    Integrable (fun z ↦ Ad z * (1 + ‖z‖) ^ (m + 5)) volume →
    (∫ z, A z * (1 + ‖z‖) ^ (m + 5) ∂Σ) ≤ Uq n * (H a)⁻¹ ^ (2 * n + 25 + 6) →
    (∫ z, Ad z * (1 + ‖z‖) ^ (m + 5)) ≤ Ud n * (H a)⁻¹ ^ (2 * n + 25 + 5) →
    (∫ z, Af z * (1 + ‖z‖) ^ (m + 5) ∂Σ) ≤ Uf n * (H a)⁻¹ ^ (2 * n + 25 + 5) →
    let P := levelGapFrequencyProjection (measurableSet_enlargedAnnularBand (H a) (K i) (C / 2))
    let sd := adjointSpatialDriftSlice b s
    let s₁ : Sc := ((H a : ℂ)⁻¹) • s
    let s₂ := st + sd
    let w₁ : Sc := 𝓕 s₁
    let w₂ : Sc := 𝓕 s₂
    let Z : Fin 5 → L² := ![T (s₁.toLp 2 volume), T (sd.toLp 2 volume),
      T (s₁.toLp 2 volume), T (s₁.toLp 2 volume), T (s₂.toLp 2 volume)]
    let Qj := weylFourierOp Σ q₁
    let Dd := weylFourierOp volume d
    let pD := levelScaledWeylPoissonAmplitude (H a) q d
    let cj (μ : Measure Space) [SFinite μ] (p : Space → Space → ℂ) (u : Space → ℂ) :=
      fun ξ ↦ (H a : ℂ)⁻¹ * (weylFourierOp Σ q (weylFourierOp μ p u) ξ -
        weylFourierOp μ p (weylFourierOp Σ q u) ξ) -
          weylPairIntegral Σ μ (levelScaledWeylPoissonAmplitude (H a) q p) u ξ
    let jetDrift := weylPairIntegral Σ volume (fun p ξ ↦ q₁ p.1 ξ * d p.2 ξ) w₁
    let driftJet := weylPairIntegral volume Σ (fun p ξ ↦ d p.1 ξ * q₁ p.2 ξ) w₁
    let poissonDrift := levelMidpointShiftIntegral ((Σ.prod volume).prod volume)
      (fun p : (Space × Space) × Space ↦ p.1.1 + p.1.2 + p.2)
      (fun p ξ ↦ pD p.1 ξ * d p.2 ξ) w₁
    let e : Fin 5 → Space → ℂ := ![
      fun ξ ↦ 2 * (Qj (Dd w₁) ξ - weylPairIntegral Σ volume pD (Dd w₁) ξ) -
        2 * (jetDrift ξ - poissonDrift ξ),
      cj volume d (Dd w₁), fun ξ ↦ Dd (Qj w₁) ξ - driftJet ξ, cj Σ f w₁, cj volume d w₂]
    ∃ R E : Fin 5 → L² →L[ℂ] L²,
      (∀ k, ‖R k‖ ≤ H a * L) ∧ (∀ k, ‖E k‖ ≤ D n * H a ^ (2 * n + 20)) ∧
      (∀ k, e k =ᵐ[volume] (R k (P (Z k)) + E k (Z k) : L²)) ∧
      ∀ {A' widths' : ℕ → ℝ} (_ht : ∀ k, 0 < widths' k) (_hA' : ∀ k, 0 ≤ A' k)
        (hs : Tendsto (fun k ↦ A' k - Real.sqrt (A' k)) atTop atTop)
        {h δ : ℝ} (_hC' : 1 ≤ C) (_hK' : ∀ k, 2 < K k / C)
        (_hsep : ∀ k l, k < l → 2 * C ^ 2 * K k < K l)
        (_hh : 0 < h) (_hh₁ : h ≤ 1) (_hδ : 0 ≤ δ) (_ha : 0 ≤ a)
        (_hlog : 1 ≤ Real.log (sourceScheduleScale h δ a)⁻¹)
        (γ : ℝ) (j : ℕ) (_hij : i ≤ j) {v : ScalarCoordinates 3 → ℂ}
        (U : Sc) (_hB : ∀ k, ContDiff ℝ ∞ (B k)) (_hv : ContDiff ℝ ∞ v)
        (_hsv : ∀ y, s y = v (scalarSliceMap a y))
        (_hst : ∀ y, st y = scalarTimeDeriv v (scalarSliceMap a y))
        {r : ℝ} (_hr : r ∈ Icc (0 : ℝ) 1),
        let J := sourceActiveLevels (fun k ↦ A' k - Real.sqrt (A' k)) hs a
        let F := smoothLevel γ (δ / 32) A' widths' j a
        let Δ := fun k ↦ smoothStageIncrement A' widths' δ k a
        let X := annularTailX J K Δ (γ * a) C (H a) (T (s.toLp 2 volume)) (T (st.toLp 2 volume))
        let Y := annularTailY J K Δ (γ * a) C (H a) (T (U.toLp 2 volume))
        let ρ := H a ^ (1 / 4 : ℝ) * (X ^ 2 + Y ^ 2)
        let M' := 2 * ∫ z, projectedTransportDensity b z * japaneseBracket z
        let m' := n + 5 + (n + 8)
        let N := (K i / (2 * C) / 2)⁻¹ ^ m' *
          (2 * ∫ z, projectedTransportDensity b z * japaneseBracket z ^ (m' + 1)) * H a ^ (n + 8)
        let Dproj := 48 * (1 + M' ^ 2) + 24 * N ^ 2
        let Dfar := 32 * (1 + M') ^ 2
        let error := fun ξ ↦ e 0 ξ - 2 * e 1 ξ - 2 * e 2 ξ + e 3 ξ + 2 * e 4 ξ
        sourceScheduleScale h δ a = H a → n = J.card →
        ∃ w : L², error =ᵐ[volume] w ∧ MemLp error 2 volume ∧
          ‖(r * Real.exp (-F)) • w‖ ^ 2 ≤
            (128 * (L ^ 2 * (10 * Dproj) + (D n) ^ 2 * Dfar)) * ρ := by
  obtain ⟨L, hL, D, hD, h⟩ := exists_realized_gap_five_row_budget hH hHs hg i hc hM hcM hC hK hw hEll
    x₀ hLq hLd hLf Uq Ud Uf hUq hUd
  refine ⟨L, hL, D, hD, ?_⟩
  intro a ha B b hb s st q₂ q₁s q₀ g₀ bphys A lo hi q q₁ d Ad f Af hAm hA hq₁m hqd
    hq₃ hq₁₃ hqJ hq₁J hAi hAdi hAlo hAdlo hAflo n m hAhi hAdhi hAup hAdup hAfup
  obtain ⟨hfm, hfd⟩ := measurable_level_gap_displacement_synthesis_covector q₂ q₁s q₀ g₀ bphys (H a)
  obtain ⟨hf, hfJ⟩ := level_gap_displacement_synthesis_covector_jets q₂ q₁s q₀ g₀ bphys (hH a).le ha
  exact h a ha b hb s st (ν := Σ) f A Af hAm
    (measurable_levelGapDisplacementShiftDensity q₂ q₁s q₀ g₀ bphys) hA
    (levelGapDisplacementShiftDensity_nonneg q₂ q₁s q₀ g₀ bphys)
    hq₁m hfm hqd hfd hq₃ hq₁₃ (fun z ↦ (hf z).of_le (by simp))
    hqJ hq₁J hfJ hAi hAdi (integrable_levelGapDisplacementShiftDensity_moment q₂ q₁s q₀ g₀ bphys 5)
    hAlo hAdlo hAflo n hAhi hAdhi
    (integrable_levelGapDisplacementShiftDensity_moment q₂ q₁s q₀ g₀ bphys (m + 5))
    hAup hAdup hAfup

private theorem displacement_monomial_action_integrable
    (v : Sc) (c : ℂ) (is : List (Fin 3)) (his : is.length ≤ 2)
    (H : ℝ) {u : Space → ℂ} (hu : Measurable u) {U : ℝ}
    (hU : ∀ x, ‖u x‖ ≤ U) (ξ : Space) :
    Integrable (fun z ↦ levelGapMonomialShift v c is H z (ξ - (1 / 2 : ℝ) • z) * u (ξ - z)) Σ := by
  let a (z : Space) := if z = 0 then c else (𝓕 v : Sc) z
  let P (i : Fin 3) (z : Space) :=
    (H : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) * ((ξ - z) i : ℂ)
  let L := 1 + ‖(H : ℂ)‖ * κ * (1 + ‖ξ‖)
  have hL : 1 ≤ L := le_add_of_nonneg_right (by positivity)
  have hP (i : Fin 3) (z : Space) : ‖P i z‖ ≤ L * (1 + ‖z‖) := by
    have hκ : 0 ≤ κ := by positivity
    have h₀ := (PiLp.norm_apply_le (ξ - z) i).trans (norm_sub_le ξ z)
    rw [show ‖P i z‖ = ‖(H : ℂ)‖ * κ * ‖(ξ - z) i‖ by
      simp only [P, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
        Real.norm_of_nonneg Real.pi_pos.le, show ‖(2 : ℂ)‖ = 2 by norm_num]]
    refine (mul_le_mul_of_nonneg_left h₀ (mul_nonneg (norm_nonneg _) hκ)).trans ?_
    have hz := mul_nonneg (norm_nonneg (H : ℂ)) hκ
    dsimp only [L]
    nlinarith only [norm_nonneg z, norm_nonneg ξ, hz, mul_nonneg (norm_nonneg ξ) hz,
      mul_nonneg (mul_nonneg (norm_nonneg ξ) hz) (norm_nonneg z)]
  have hPm (i : Fin 3) : Measurable (P i) :=
    measurable_const.mul ((Complex.ofRealCLM.comp (EuclideanSpace.proj i)).continuous.measurable.comp
      (measurable_const.sub measurable_id))
  have hl (js : List (Fin 3)) (z : Space) :
      ‖(js.map (fun i ↦ P i z)).prod‖ ≤ (L * (1 + ‖z‖)) ^ js.length := by
    induction js with
    | nil => simp only [List.map_nil, List.prod_nil, List.length_nil, pow_zero, norm_one, le_refl]
    | cons i js ih =>
      simp only [List.map_cons, List.prod_cons, norm_mul, List.length_cons, pow_succ]
      exact (mul_le_mul (hP i z) ih (norm_nonneg _) (by positivity)).trans_eq (mul_comm _ _)
  have hlm (js : List (Fin 3)) : Measurable (fun z ↦ (js.map (fun i ↦ P i z)).prod) := by
    induction js with
    | nil => exact measurable_const
    | cons i js ih => exact (hPm i).mul ih
  have he (z : Space) : levelGapMonomialShift v c is H z (ξ - (1 / 2 : ℝ) • z) =
      a z * (is.map (fun i ↦ P i z)).prod := levelDifferentialWeylAmplitude_midpoint a is H z ξ
  have hU₀ := (norm_nonneg _).trans (hU 0)
  have hbase (z : Space) : 1 ≤ L * (1 + ‖z‖) :=
    one_le_mul_of_one_le_of_one_le hL (le_add_of_nonneg_right (norm_nonneg _))
  refine ((integrable_displacement_coefficient_moment v c 2).const_mul (L ^ 2 * U)).mono'
    ?_ (.of_forall fun z ↦ ?_)
  · simp only [he]
    exact (((measurable_displacement_fourier_coefficient v c).mul (hlm is)).mul
      (hu.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  · rw [he, norm_mul, norm_mul]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left ((hl is z).trans (pow_le_pow_right₀ (hbase z) his))
      (norm_nonneg _)) (hU _) (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- The scaled quadratic Weyl symbol acts by the physical differential
monomials, including at shift zero, on bounded Fourier data. This
applies both before and after the free cutoff. -/
theorem weyl_fourier_op_displacement_synthesis_eq_ordered_monomials
    (q₂ : Fin 3 → Fin 3 → Sc) (q₁ : Fin 3 → Sc) (q₀ : Sc)
    (g₀ : Fin 3 → Fin 3 → ℝ) (b H : ℝ) {u : Space → ℂ} (hu : Measurable u)
    {U : ℝ} (hU : ∀ x, ‖u x‖ ≤ U) (ξ : Space) :
    (weylFourierOp Σ (levelGapDisplacementSynthesisAmplitude q₂ q₁ q₀ g₀ b H) u) ξ =
      (H : ℂ) ^ 2 * (
        (∑ i, ∑ j, weylFourierOp Σ (levelGapMonomialShift (q₂ i j) (-(g₀ i j : ℂ)) [i, j] 1) u ξ) +
        (∑ i, weylFourierOp Σ (levelGapMonomialShift (q₁ i) 0 [i] 1) u ξ) +
        weylFourierOp Σ (levelGapMonomialShift q₀ ((b ^ 2 : ℝ) : ℂ) [] 1) u ξ) := by
  let f₂ (i j : Fin 3) (z : Space) :=
    levelGapMonomialShift (q₂ i j) (-(g₀ i j : ℂ)) [i, j] 1 z (ξ - (1 / 2 : ℝ) • z) * u (ξ - z)
  let f₁ (i : Fin 3) (z : Space) :=
    levelGapMonomialShift (q₁ i) 0 [i] 1 z (ξ - (1 / 2 : ℝ) • z) * u (ξ - z)
  let f₀ (z : Space) :=
    levelGapMonomialShift q₀ ((b ^ 2 : ℝ) : ℂ) [] 1 z (ξ - (1 / 2 : ℝ) • z) * u (ξ - z)
  have he : levelGapDisplacementSynthesisAmplitude q₂ q₁ q₀ g₀ b H =
      fun z η ↦ (H : ℂ) ^ 2 * levelGapDisplacementSynthesisAmplitude q₂ q₁ q₀ g₀ b 1 z η :=
    funext fun z ↦ funext fun η ↦ level_gap_displacement_synthesis_amplitude_scale q₂ q₁ q₀ g₀ b H z η
  have hi₂ (i j : Fin 3) : Integrable (f₂ i j) Σ :=
    displacement_monomial_action_integrable (q₂ i j) _ [i, j] (by simp) 1 hu hU ξ
  have hi₁ (i : Fin 3) : Integrable (f₁ i) Σ :=
    displacement_monomial_action_integrable (q₁ i) 0 [i] (by simp) 1 hu hU ξ
  have hi₀ : Integrable f₀ Σ := displacement_monomial_action_integrable q₀ _ [] (by decide) 1 hu hU ξ
  have hj₂ (i : Fin 3) : Integrable (fun z ↦ ∑ j, f₂ i j z) Σ :=
    integrable_finsetSum _ fun j _ ↦ hi₂ i j
  have hk₂ : Integrable (fun z ↦ ∑ i, ∑ j, f₂ i j z) Σ := integrable_finsetSum _ fun i _ ↦ hj₂ i
  have hk₁ : Integrable (fun z ↦ ∑ i, f₁ i z) Σ := integrable_finsetSum _ fun i _ ↦ hi₁ i
  rw [he, weylFourierOp]
  simp only [mul_assoc, integral_const_mul]
  have h : (fun z ↦ levelGapDisplacementSynthesisAmplitude q₂ q₁ q₀ g₀ b 1 z
      (ξ - (1 / 2 : ℝ) • z) * u (ξ - z)) =
      fun z ↦ (∑ i, ∑ j, f₂ i j z) + (∑ i, f₁ i z) + f₀ z := by
    funext z
    simp only [levelGapDisplacementSynthesisAmplitude, f₂, f₁, f₀, Complex.ofReal_one, one_mul, one_pow,
      add_mul, Finset.sum_mul]
  have hsplit : (∫ z, (∑ i, ∑ j, f₂ i j z) + (∑ i, f₁ i z) + f₀ z ∂Σ) =
      ((∫ z, ∑ i, ∑ j, f₂ i j z ∂Σ) + (∫ z, ∑ i, f₁ i z ∂Σ)) + ∫ z, f₀ z ∂Σ := by
    calc
      _ = (∫ z, ((fun z ↦ ∑ i, ∑ j, f₂ i j z) + (fun z ↦ ∑ i, f₁ i z)) z ∂Σ) +
          ∫ z, f₀ z ∂Σ := integral_add (hk₂.add hk₁) hi₀
      _ = _ := congrArg (fun x ↦ x + ∫ z, f₀ z ∂Σ) (integral_add' hk₂ hk₁)
  have hsum₂ : (∫ z, ∑ i, ∑ j, f₂ i j z ∂Σ) = ∑ i, ∑ j, ∫ z, f₂ i j z ∂Σ := by
    rw [integral_finsetSum _ (fun i _ ↦ hj₂ i)]
    exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hi₂ i j
  rw [h, hsplit, hsum₂, integral_finsetSum _ (fun i _ ↦ hi₁ i)]
  rfl

/-- The displacement commutator of the actual free physical kernel
uses the scaled quadratic synthesis symbol, in both orders. -/
theorem fourier_realized_gap_scaled_displacement_commutator
    {S : Set Space} (hS : IsCompact S) {y₀ : Space} (hy₀ : y₀ ∉ S)
    {B : Fin 3 → ST → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {W w : ST → ℝ}
    {g₀ : Fin 3 → Fin 3 → ℝ} {lo hi a c b h δ : ℝ}
    (hh : 0 < h) (hc : 0 < c) (hlo : 0 ≤ lo) (hhi : lo < hi)
    (hB : ∀ i, ContDiff ℝ ∞ (B i)) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hW : ContDiff ℝ ∞ W) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hBout : ∀ t x, x ∉ S → ∀ i, B i (t, x) = 0)
    (hgout : ∀ t x, x ∉ S → ∀ i j, g i j (t, x) = g₀ i j)
    (hWout : ∀ t x, x ∉ S → W (t, x) = 0)
    (hell : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j)
    {A : Space → ℝ} (hA : Integrable A Σ) :
    let H := sourceScheduleScale h δ
    let p := physicalLevelMetricComplement H g lo hi
    let k := physicalLevelWeylKernel (fun _ ↦ 1) p
    let q := levelMetricComplementWeylAmplitude H g lo hi a y₀
    let Q := weylFourierOp Σ q
    let D := physicalLevelDisplacementCoefficient B g W b
    let u := fun ξ ↦ weightedLevelTestFourier w (a, ξ)
    let v := fun x ↦ ((D (physicalLevelKernelTest k w) (a, x) -
      physicalLevelKernelTest k (D w) (a, x) : ℝ) : ℂ)
    (∀ z ξ, ‖q z ξ‖ ≤ A z) →
    ∃ (q₂ : Fin 3 → Fin 3 → Sc) (q₁ : Fin 3 → Sc) (q₀ : Sc),
      let f := levelGapDisplacementSynthesisAmplitude q₂ q₁ q₀ g₀ b (H a)
      let G := weylFourierOp Σ f
      (∀ i j x, q₂ i j x - (g₀ i j : ℂ) =
        ((B i (a, x) * B j (a, x) - g i j (a, x) : ℝ) : ℂ)) ∧
      (∀ i x, q₁ i x = (levelDisplacementLinear B g b i (a, x) : ℂ)) ∧
      (∀ x, q₀ x = (levelDisplacementPotentialRemainder B W b (a, x) : ℂ)) ∧
      Integrable v ∧ MemLp (𝓕 v) 2 volume ∧
      ∀ ξ, (H a : ℂ) ^ 2 * 𝓕 v ξ = G (Q u) ξ - Q (G u) ξ := by
  intro H p k q Q D u v hq
  obtain ⟨q₂, q₁, q₀, h₂, h₁, h₀, hv, hv₂, hAct⟩ :=
    fourier_scheduled_free_displacement_commutator hS hy₀ (a := a) (b := b)
      (δ := δ) hh hc hlo hhi hB hg hW hw hwc hBout hgout hWout hell
  let G₀ (v : Space → ℂ) (ξ : Space) :=
    (∑ i, ∑ j, weylFourierOp Σ (levelGapMonomialShift (q₂ i j) (-(g₀ i j : ℂ)) [i, j] 1) v ξ) +
    (∑ i, weylFourierOp Σ (levelGapMonomialShift (q₁ i) 0 [i] 1) v ξ) +
      weylFourierOp Σ (levelGapMonomialShift q₀ ((b ^ 2 : ℝ) : ℂ) [] 1) v ξ
  have hact (ξ : Space) : 𝓕 v ξ = G₀ (Q u) ξ - Q (G₀ u) ξ := hAct ξ
  let s := weightedPhysicalTestSlice (fun z : ST ↦ (w z : ℂ))
    (Complex.ofRealCLM.contDiff.comp hw) (hwc.comp_left Complex.ofReal_zero) a
  let su : Sc := 𝓕 s
  have hs (x : Space) : s x = (w (a, x) : ℂ) := weightedPhysicalTestSlice_apply _ _ a x
  have hsu : (su : Space → ℂ) = u := by
    dsimp only [su]
    rw [SchwartzMap.fourier_coe, funext hs]
    rfl
  let U := SchwartzMap.seminorm ℝ 0 0 su
  have huB (x : Space) : ‖u x‖ ≤ U := by rw [← hsu]; exact SchwartzMap.norm_le_seminorm ℝ su x
  have huM : Measurable u := hsu ▸ su.continuous.measurable
  have hH : ContDiff ℝ ∞ H := contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hqm : Measurable (Function.uncurry q) := measurable_scheduled_metric_amplitude hH hg lo hi a y₀
  have hQuM : Measurable (Q u) := by
    have hx : Measurable (fun p : Space × Space ↦ p.1 - (1 / 2 : ℝ) • p.2) :=
      measurable_fst.sub (measurable_snd.const_smul (1 / 2 : ℝ))
    exact ((hqm.comp (measurable_snd.prodMk hx)).mul (huM.comp
      (measurable_fst.sub measurable_snd))).stronglyMeasurable.integral_prod_right'.measurable
  have hQuB (x : Space) : ‖Q u x‖ ≤ (∫ z, A z ∂Σ) * U := by
    rw [← integral_mul_const]
    apply norm_integral_le_of_norm_le (hA.mul_const U)
    refine .of_forall fun z ↦ ?_
    rw [norm_mul]
    exact mul_le_mul (hq _ _) (huB _) (norm_nonneg _) ((norm_nonneg _).trans (hq z 0))
  refine ⟨q₂, q₁, q₀, h₂, h₁, ?_, hv, hv₂, ?_⟩
  · intro x
    have h' := h₀ x
    rw [eq_sub_of_add_eq h']
    simp only [levelDisplacementPotentialRemainder, Complex.ofReal_sub, Complex.ofReal_add]
    ring
  intro ξ
  let G := weylFourierOp Σ (levelGapDisplacementSynthesisAmplitude q₂ q₁ q₀ g₀ b (H a))
  change (H a : ℂ) ^ 2 * 𝓕 v ξ = G (Q u) ξ - Q (G u) ξ
  have hL : G u = fun x ↦ (H a : ℂ) ^ 2 * G₀ u x := funext fun x ↦
    weyl_fourier_op_displacement_synthesis_eq_ordered_monomials q₂ q₁ q₀ g₀ b (H a) huM huB x
  have hR : G (Q u) ξ = (H a : ℂ) ^ 2 * G₀ (Q u) ξ :=
    weyl_fourier_op_displacement_synthesis_eq_ordered_monomials q₂ q₁ q₀ g₀ b (H a) hQuM hQuB ξ
  have hlin (u₀ : Space → ℂ) (c₀ : ℂ) :
      Q (fun x ↦ c₀ * u₀ x) ξ = c₀ * Q u₀ ξ := by
    simp only [Q, weylFourierOp, mul_left_comm (q _ _) c₀, integral_const_mul]
  rw [hact, hL, hR, hlin, mul_sub]

end NLW
