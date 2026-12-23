module

public import NLW.Scalar.JoinWaveSolution

import all NLW.Scalar.TerminalCoefficient
import NLW.Scalar.TerminalProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.NormNum

/-! # The physical localized terminal potential -/

public section

noncomputable section

open Filter MeasureTheory Set FourierTransform
open scoped ContDiff ENNReal

namespace NLW

local notation "ST" => ℝ × Space

/-- The localized real physical coefficient, regarded as a complex multiplier. -/
@[expose] def joinWavePhysicalCoefficient (H : ℝ → ℝ) (χ : Space → ℝ)
    (V₀ : ℝ → ℝ) (W₀ : ST → ℝ) (s : ℝ) (x : Space) : ℂ :=
  ↑(χ x * (H s ^ (-2 : ℤ) * V₀ s + W₀ (s, x)))

private theorem joinWavePhysicalCoefficient_eq (H : ℝ → ℝ) (χ : Space → ℝ)
    (V₀ : ℝ → ℝ) (W₀ : ST → ℝ) (s : ℝ) (x : Space) :
    joinWavePhysicalCoefficient H χ V₀ W₀ s x =
      (χ x : ℂ) * (H s ^ (-2 : ℤ) • (V₀ s : ℂ) + (W₀ (s, x) : ℂ)) := by
  simp only [joinWavePhysicalCoefficient, Complex.ofReal_mul, Complex.ofReal_add, Complex.real_smul]

/-- The join potential is the spatial Fourier transform of the real physical
coefficient times the inverse spatial Fourier transform of the field. -/
theorem joinWavePotential_eq_fourier_physical_mul (H : ℝ → ℝ) (χ : Space → ℝ)
    (V₀ : ℝ → ℝ) (W₀ : ST → ℝ) (z : ST → ℂ) (q : ST) :
    joinWavePotential H (fun x ↦ (χ x : ℂ)) (fun s _ ↦ (V₀ s : ℂ))
      (fun s x ↦ (W₀ (s, x) : ℂ)) z q =
      𝓕 (fun x ↦ joinWavePhysicalCoefficient H χ V₀ W₀ q.1 x *
        𝓕⁻ (fun ξ ↦ z (q.1, ξ)) x) q.2 := by
  simp_rw [joinWavePhysicalCoefficient_eq, joinWavePotential]

/-- A real smooth compactly supported cutoff, bounded scalar (V₀), and eight
bounded spatial derivatives of (W₀) give the coefficient hypotheses of
the join terminal estimate. The bounds hold on every later tail. -/
theorem exists_joinWavePhysicalPotential_bounds {χ : Space → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {V₀ : ℝ → ℝ} (hV₀ : Measurable V₀) {W₀ : ST → ℝ} (hW₀ : Measurable W₀)
    {a₀ M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hV : ∀ s ∈ Ioi a₀, ‖V₀ s‖ ≤ M₀)
    (hW : ∀ s ∈ Ioi a₀, ContDiff ℝ 8 (fun x ↦ W₀ (s, x)) ∧
      ∀ n : ℕ, n ≤ 8 → ∀ x, ‖iteratedFDeriv ℝ n (fun y ↦ W₀ (s, y)) x‖ ≤ M₁) :
    Measurable (fun x ↦ (χ x : ℂ)) ∧
    Measurable (Function.uncurry (fun s (_x : Space) ↦ (V₀ s : ℂ))) ∧
    Measurable (Function.uncurry (fun s x ↦ (W₀ ((s : ℝ), (x : Space)) : ℂ))) ∧
    ∃ D₀ D₁ : ℝ, 0 ≤ D₀ ∧ 0 ≤ D₁ ∧ ∀ a ≥ a₀,
      JoinWavePotentialBounds (tsupport χ) a D₀ D₁ (fun x ↦ (χ x : ℂ))
        (fun s _ ↦ (V₀ s : ℂ)) (fun s x ↦ (W₀ (s, x) : ℂ)) := by
  obtain ⟨K, hK, hbound⟩ := hχc.exists_bound_iteratedFDeriv hχ 8
  let χC : Space → ℂ := fun x ↦ (χ x : ℂ)
  have hχC : ContDiff ℝ 8 χC := Complex.ofRealCLM.contDiff.comp (hχ.of_le (by simp))
  have hχsupport : tsupport χC ⊆ tsupport χ :=
    tsupport_comp_subset (g := Complex.ofRealCLM) rfl χ
  have hχB (n : ℕ) (hn : n ≤ 8) (x : Space) : ‖iteratedFDeriv ℝ n χC x‖ ≤ K := by
    have hn' : (n : WithTop ℕ∞) ≤ 8 := by exact_mod_cast hn
    change ‖iteratedFDeriv ℝ n (Complex.ofRealLI ∘ χ) x‖ ≤ K
    rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left ((hχ.of_le (by simp) : ContDiff ℝ 8 χ).contDiffAt) hn']
    exact hbound n hn x
  refine ⟨hχC.continuous.measurable, Complex.continuous_ofReal.measurable.comp (hV₀.comp measurable_fst),
    Complex.continuous_ofReal.measurable.comp hW₀, M₀ * K, 2 ^ (8 : ℕ) * K * M₁,
    mul_nonneg hM₀ hK, mul_nonneg (mul_nonneg (by norm_num) hK) hM₁, ?_⟩
  intro a ha
  rw [JoinWavePotentialBounds]
  filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) (measurableSet_Ioi (a := a))] with s hs
  have hs' : s ∈ Ioi a₀ := ha.trans_lt hs
  have hWdiff : ContDiff ℝ 8 (fun x ↦ (W₀ (s, x) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hW s hs').1
  refine ⟨⟨hχC.mul contDiff_const, tsupport_mul_subset_left.trans hχsupport, ?_⟩,
    ⟨hχC.mul hWdiff, tsupport_mul_subset_left.trans hχsupport, ?_⟩⟩
  · intro n hn x
    have hn' : (n : WithTop ℕ∞) ≤ 8 := by exact_mod_cast hn
    have heq : (fun y ↦ (χ y : ℂ) * (V₀ s : ℂ)) = V₀ s • χC := by
      funext y
      simp only [χC, Pi.smul_apply, Complex.real_smul, mul_comm]
    rw [heq, iteratedFDeriv_const_smul_apply ((hχC.of_le hn').contDiffAt), norm_smul]
    exact mul_le_mul (hV s hs') (hχB n hn x) (norm_nonneg _) hM₀
  · intro n hn x
    have hn' : (n : WithTop ℕ∞) ≤ 8 := by exact_mod_cast hn
    calc
      _ ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) *
          ‖iteratedFDeriv ℝ j χC x‖ *
          ‖iteratedFDeriv ℝ (n - j) (fun y ↦ (W₀ (s, y) : ℂ)) x‖ :=
        norm_iteratedFDeriv_mul_le hχC hWdiff x hn'
      _ ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * K * M₁ := by
        refine Finset.sum_le_sum fun j hj ↦ ?_
        have hj8 := (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hn
        have hk8 := (Nat.sub_le n j).trans hn
        have hk' : ((n - j : ℕ) : WithTop ℕ∞) ≤ 8 := by exact_mod_cast hk8
        have hWB : ‖iteratedFDeriv ℝ (n - j) (fun y ↦ (W₀ (s, y) : ℂ)) x‖ ≤ M₁ := by
          change ‖iteratedFDeriv ℝ (n - j) (Complex.ofRealLI ∘ fun y ↦ W₀ (s, y)) x‖ ≤ M₁
          rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left (hW s hs').1.contDiffAt hk']
          exact (hW s hs').2 (n - j) hk8 x
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hχB j hj8 x) (Nat.cast_nonneg _)) hWB
          (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hK)
      _ = 2 ^ n * K * M₁ := by
        simp_rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ 2 ^ (8 : ℕ) * K * M₁ := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) hK) hM₁

/-- For real physical potential data, the output of the join potential map is
Hermitian whenever the decoded backward field is Hermitian. -/
theorem joinWavePotential_joint_hermitian_of_real {a : ℝ} {z : ST → ℂ}
    (hz : joint_hermitian_ae (backwardSourceMeasure a) z)
    {H : ℝ → ℝ} {χ : Space → ℝ} {V₀ : ℝ → ℝ} {W₀ : ST → ℝ}
    (hmeas : Measurable (joinWavePotential H (fun x ↦ (χ x : ℂ)) (fun s _ ↦ (V₀ s : ℂ))
      (fun s x ↦ (W₀ (s, x) : ℂ)) z)) :
    joint_hermitian_ae (backwardSourceMeasure a)
      (joinWavePotential H (fun x ↦ (χ x : ℂ)) (fun s _ ↦ (V₀ s : ℂ))
        (fun s x ↦ (W₀ (s, x) : ℂ)) z) := by
  apply joinWavePotential_joint_hermitian_ae hz _ hmeas
  intro s x
  rw [← joinWavePhysicalCoefficient_eq]
  exact Complex.ofReal_im _

/-- The physical multiplication has the unscaled convolution formula in the
cycles convention. The Fourier moment is obtained from the localized spatial
jets, and the positively weighted order-three field bound gives spatial
Fourier integrability on almost every time slice. -/
theorem exists_joinWavePhysicalPotential_fourier {χ : Space → ℝ} (hχc : HasCompactSupport χ)
    {V₀ : ℝ → ℝ} {W₀ : ST → ℝ} {D₀ D₁ a : ℝ} (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁)
    (hcoeff : JoinWavePotentialBounds (tsupport χ) a D₀ D₁ (fun x ↦ (χ x : ℂ))
      (fun s _ ↦ (V₀ s : ℂ)) (fun s x ↦ (W₀ (s, x) : ℂ)))
    {H U : ℝ → ℝ} (hU : Measurable U)
    (hH : ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioi a), 0 < H s ∧ H s ≤ 1)
    (hUpos : ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioi a), 0 < U s)
    {z : ST → ℂ} (hz : Measurable z)
    (hz₃ : MemLp (fun q : ST ↦ U q.1 • (japaneseBracket q.2 ^ (3 : ℤ) • z q))
      2 (backwardSourceMeasure a)) :
    let k := joinWavePhysicalCoefficient H χ V₀ W₀
    let E := joinWavePotential H (fun x ↦ (χ x : ℂ)) (fun s _ ↦ (V₀ s : ℂ))
      (fun s x ↦ (W₀ (s, x) : ℂ)) z
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioi a),
      Integrable (fun η ↦ japaneseBracket η ^ 3 * ‖𝓕 (k s) η‖) ∧
      (∫ η, japaneseBracket η ^ 3 * ‖𝓕 (k s) η‖) ≤ C * H s ^ (-2 : ℤ) ∧
      Integrable (fun ξ ↦ z (s, ξ)) ∧ Integrable (fun ξ ↦ E (s, ξ)) ∧
      (∀ᵐ ξ : Space, Integrable (fun η ↦ 𝓕 (k s) η * z (s, ξ - η))) ∧
      (∀ ξ, E (s, ξ) = ∫ η, 𝓕 (k s) η * z (s, ξ - η)) ∧
      ∀ x, 𝓕⁻ (fun ξ ↦ E (s, ξ)) x = k s x * 𝓕⁻ (fun ξ ↦ z (s, ξ)) x := by
  intro k E
  obtain ⟨C, hC, hmoment⟩ := exists_cubic_fourier_moment_le_of_support_subset hχc
  refine ⟨C * (D₀ + D₁), mul_nonneg hC (add_nonneg hD₀ hD₁), ?_⟩
  have hzmeas : Measurable (fun q : ST ↦ japaneseBracket q.2 ^ (3 : ℤ) • z q) :=
    ((lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd).pow_const _).smul hz
  rw [backwardSourceMeasure_eq_sourceTailMeasure, sourceTailMeasure] at hz₃
  have hzs := ((memLp_two_prod_smul_iff_slice hzmeas hU hUpos).mp hz₃).1
  unfold JoinWavePotentialBounds at hcoeff
  filter_upwards [hcoeff, hH, hzs] with s hs hHs hzs
  have hkeq : k s =
      H s ^ (-2 : ℤ) • (fun x ↦ (χ x : ℂ) * (V₀ s : ℂ)) +
        (fun x ↦ (χ x : ℂ) * (W₀ (s, x) : ℂ)) := by
    funext x
    simp only [k, joinWavePhysicalCoefficient_eq, Pi.add_apply, Pi.smul_apply, mul_add,
      Complex.real_smul]
    rw [mul_left_comm]
  have hk := contDiff_terminal_potential_split hχc.isClosed hHs.1 hHs.2 hD₁
    hs.1.1 hs.2.1 hs.1.2.1 hs.2.2.1 hs.1.2.2 hs.2.2.2
  rw [← hkeq] at hk
  obtain ⟨hm, hb, hki, hci, hinv⟩ :=
    hmoment hk.1 hk.2.1 hHs.1 (add_nonneg hD₀ hD₁) hk.2.2
  have hzi := integrable_fourier_of_memLp_japaneseBracket_cube_weighted hzs
  have hcs := hχc.of_isClosed_subset isClosed_closure hk.2.1
  have hpi := integrable_mul_fourierInv_of_hasCompactSupport hk.1.continuous hcs hzi
  have heq : (fun ξ ↦ E (s, ξ)) = complexConvolution (𝓕 (k s)) (fun ξ ↦ z (s, ξ)) := by
    have he : (fun ξ ↦ E (s, ξ)) = 𝓕 (fun x ↦ k s x * 𝓕⁻ (fun ξ ↦ z (s, ξ)) x) :=
      funext fun ξ ↦ joinWavePotential_eq_fourier_physical_mul H χ V₀ W₀ z (s, ξ)
    rw [he]
    exact fourier_mul_fourierInv_eq_complexConvolution hki hci hzi hinv hpi
  refine ⟨hm, hb, hzi, heq ▸ integrable_complexConvolution hci hzi,
    ae_integrable_complexConvolution_integrand hci hzi, congrFun heq, ?_⟩
  rw [heq]
  intro x
  rw [fourierInv_complexConvolution hci hzi, hinv]

/-- The regular terminal profile supplies an order-three spatial weight for
the physical product formula. The time factor can be taken as `U₀ * H^20`. -/
theorem memLp_joinWavePhysicalPotential_order_three_of_d4 {a : ℝ} {H U₀ : ℝ → ℝ}
    (hH : Measurable H) (hU₀ : Measurable U₀) {z : ST → ℂ} (hz : Measurable z)
    (hreg : MemLp (fun q : ST ↦ (U₀ q.1 * d4 (H q.1) (japaneseBracket q.2)) • z q)
      2 (backwardSourceMeasure a)) :
    MemLp (fun q : ST ↦ (U₀ q.1 * H q.1 ^ (20 : ℕ)) •
      (japaneseBracket q.2 ^ (3 : ℤ) • z q)) 2 (backwardSourceMeasure a) := by
  have hbr : Measurable (fun q : ST ↦ japaneseBracket q.2) :=
    lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd
  have hmeas := ((hU₀.comp measurable_fst).mul ((hH.comp measurable_fst).pow_const (20 : ℕ))).smul
    ((hbr.pow_const (3 : ℤ)).smul hz)
  refine hreg.mono hmeas.aestronglyMeasurable (.of_forall fun q ↦ ?_)
  have h20 : 0 ≤ H q.1 ^ (20 : ℕ) := Even.pow_nonneg (by decide) _
  have hb : 0 ≤ japaneseBracket q.2 := (japaneseBracket_pos _).le
  have hd4 : d4 (H q.1) (japaneseBracket q.2) =
      1 + H q.1 ^ (20 : ℕ) * japaneseBracket q.2 ^ (4 : ℕ) := by
    rw [d4, mul_pow, ← pow_mul]
  have hd : 0 ≤ d4 (H q.1) (japaneseBracket q.2) := by
    rw [hd4]
    exact add_nonneg zero_le_one (mul_nonneg h20 (pow_nonneg hb _))
  simp only [smul_smul, norm_smul, norm_mul, Real.norm_of_nonneg h20, Real.norm_of_nonneg hd,
    Real.norm_of_nonneg (zpow_nonneg hb (3 : ℤ))]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by decide, zpow_natCast, hd4]
  have hpow := pow_le_pow_right₀ (one_le_japaneseBracket q.2) (by decide : 3 ≤ 4)
  exact (mul_le_mul_of_nonneg_left hpow h20).trans (le_add_of_nonneg_left zero_le_one)

end NLW
