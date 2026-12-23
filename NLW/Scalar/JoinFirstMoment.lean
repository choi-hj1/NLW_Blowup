module

public import NLW.Scalar.JoinNear
public import NLW.Angular.FourierModulation
public import NLW.Scalar.WeightedFourierPhysical

import NLW.Scalar.TerminalCoefficient
import NLW.Scalar.TerminalMoment
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # First Fourier moments of the joining coefficients

Uniform low spatial jets on a common compact support control the first
absolute angular Fourier moment. Spatial constants contribute at zero shift,
where the joining multiplier difference vanishes.
-/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped FourierTransform RealInnerProductSpace

local notation "cπ" => (2 * Real.pi)

/-- The density for coefficient multiplication against ordinary angular-frequency
volume. It includes the convolution factor as well as the unitary transform's
normalization. The removed spatial constant is represented at zero shift. -/
@[expose] noncomputable def joinCoefficientDensity (U : ℝ → Space → ℂ)
    (b : ℝ → ℂ) (a : ℝ) (z : Space) : ℂ :=
  (cπ ^ (3 : ℕ))⁻¹ • angularFourier (fun x ↦ U a x - b a) z

/-- The density uses the plane-wave kernel at the actual angular shift. -/
theorem joinCoefficientDensity_eq_integral (U : ℝ → Space → ℂ) (b : ℝ → ℂ)
    (a : ℝ) (z : Space) :
    joinCoefficientDensity U b a z =
      (cπ ^ (3 : ℕ))⁻¹ • ∫ x : Space, fourierPlaneWave (-z) x * (U a x - b a) := by
  rw [joinCoefficientDensity, angularFourier_eq_integral]

/-- The shift density is the paper's unitary angular transform times the additional
product-to-convolution normalization. -/
theorem joinCoefficientDensity_eq_fourier_dilation (U : ℝ → Space → ℂ) (b : ℝ → ℂ)
    (a : ℝ) (z : Space) :
    joinCoefficientDensity U b a z =
      (Real.sqrt (cπ ^ (3 : ℕ)))⁻¹ •
        𝓕 (angularFourierDilation (fun x ↦ U a x - b a)) z := by
  rw [joinCoefficientDensity_eq_integral, fourier_angularFourierDilation, smul_smul,
    ← mul_inv, Real.mul_self_sqrt (pow_nonneg Real.two_pi_pos.le 3)]
  congr 1
  apply integral_congr_ae
  exact .of_forall fun x ↦ by
    simp only [fourierPlaneWave, inner_neg_left, real_inner_comm z x, mul_comm Complex.I,
      smul_eq_mul]

/-- Joint measurability of physical coefficients and their spatial constants
gives joint measurability of the angular convolution density. -/
theorem measurable_joinCoefficientDensity {U : ℝ → Space → ℂ} {b : ℝ → ℂ}
    (hU : Measurable (Function.uncurry U)) (hb : Measurable b) :
    Measurable (Function.uncurry (joinCoefficientDensity U b)) := by
  have hf : Measurable (Function.uncurry (fun a x ↦ U a x - b a)) :=
    hU.sub (hb.comp measurable_fst)
  have hd : Measurable (fun z : ℝ × Space ↦ (z.1, cπ⁻¹ • z.2)) :=
    measurable_fst.prodMk (continuous_snd.const_smul cπ⁻¹).measurable
  have h := ((measurable_fourier_spatial_slices hf).comp hd).const_smul ((cπ ^ (3 : ℕ))⁻¹)
  convert h using 1
  funext z
  obtain ⟨a, z⟩ := z
  rfl

private theorem first_moment_le_cubic (f : Space → ℂ) (hfi : Integrable f)
    (hf : Integrable (fun η ↦ japaneseBracket η ^ 3 * ‖𝓕 f η‖)) :
    Integrable (fun η ↦ ‖η‖ * ‖𝓕 f η‖) ∧
      (∫ η, ‖η‖ * ‖𝓕 f η‖) ≤ ∫ η, japaneseBracket η ^ 3 * ‖𝓕 f η‖ := by
  have hle (η : Space) : ‖η‖ * ‖𝓕 f η‖ ≤ japaneseBracket η ^ 3 * ‖𝓕 f η‖ :=
    mul_le_mul_of_nonneg_right ((norm_le_japaneseBracket η).trans (by
      simpa only [pow_one] using
        pow_le_pow_right₀ (one_le_japaneseBracket η) (show 1 ≤ 3 by decide))) (norm_nonneg _)
  have hF : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hfi
  have hpos (η : Space) : 0 ≤ ‖η‖ * ‖𝓕 f η‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  refine ⟨hf.mono' (continuous_norm.measurable.mul hF.norm.measurable).aestronglyMeasurable
    (.of_forall fun η ↦ (Real.norm_of_nonneg (hpos η)).trans_le (hle η)),
    integral_mono_of_nonneg (.of_forall hpos) hf (.of_forall hle)⟩

/-- Eight uniform physical jets on a common compact set suffice for an
integrable first absolute moment with a uniform linear bound. The order-zero
bound controls both the coefficient and its exterior constant. Positive-order
jets are unchanged by subtraction. -/
theorem exists_joinCoefficientDensity_first_moment_le {K : Set Space} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {I : Set ℝ} {U : ℝ → Space → ℂ} {b : ℝ → ℂ} {B : ℝ}, 0 ≤ B →
      (∀ a ∈ I, ContDiff ℝ 8 (U a)) →
      (∀ a ∈ I, ∀ x ∉ K, U a x = b a) →
      (∀ a ∈ I, ∀ x, ‖U a x‖ ≤ B) →
      (∀ a ∈ I, ∀ n : ℕ, 1 ≤ n → n ≤ 8 →
        ∀ x, ‖iteratedFDeriv ℝ n (U a) x‖ ≤ B) →
      ∀ a ∈ I,
        Integrable (fun z ↦ ‖z‖ * ‖joinCoefficientDensity U b a z‖) ∧
        (∫ z, ‖z‖ * ‖joinCoefficientDensity U b a z‖) ≤ C * B := by
  obtain ⟨D, hD, hmoment⟩ := exists_cubic_fourier_moment_le_of_support_subset hK
  refine ⟨2 * (cπ * D), by positivity, ?_⟩
  intro I U b B hB hU hout hzero hjet a ha
  let f : Space → ℂ := fun x ↦ U a x - b a
  have hf : ContDiff ℝ 8 f := (hU a ha).sub contDiff_const
  have hs : tsupport f ⊆ K :=
    closure_minimal (fun x hx ↦ by
      by_contra h
      exact hx (sub_eq_zero.mpr (hout a ha x h))) hK.isClosed
  obtain ⟨y, hy⟩ : ∃ y, y ∉ K := by
    by_contra! he
    exact hK.ne_univ (eq_univ_of_forall he)
  have hb₀ : ‖b a‖ ≤ B := hout a ha y hy ▸ hzero a ha y
  have hj (n : ℕ) (hn : n ≤ 8) (x : Space) :
      ‖iteratedFDeriv ℝ n f x‖ ≤ (2 * B) * (1 : ℝ) ^ (-2 : ℤ) := by
    rw [one_zpow, mul_one]
    cases n with
    | zero =>
        rw [norm_iteratedFDeriv_zero]
        exact (norm_sub_le _ _).trans ((add_le_add (hzero a ha x) hb₀).trans_eq (by ring))
    | succ n =>
        rw [show iteratedFDeriv ℝ (n + 1) f x = iteratedFDeriv ℝ (n + 1) (U a) x
          from iteratedFDeriv_sub_const_apply (Nat.succ_pos n) (b a)]
        exact (hjet a ha _ (Nat.succ_pos n) hn x).trans (by linarith only [hB])
  obtain ⟨hm, hbound, hfi, _, _⟩ := hmoment hf hs one_pos (by positivity) hj
  obtain ⟨hm₁, hb₁⟩ := first_moment_le_cubic f hfi hm
  let g : Space → ℝ := fun z ↦ ‖z‖ * ‖𝓕 f z‖
  have hπ : 0 < cπ := Real.two_pi_pos
  have hscale (z : Space) :
      ‖z‖ * ‖joinCoefficientDensity U b a z‖ =
        (cπ * (cπ ^ (3 : ℕ))⁻¹) * g (cπ⁻¹ • z) := by
    simp only [joinCoefficientDensity, angularFourier, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg hπ.le 3)),
      Real.norm_of_nonneg (inv_nonneg.mpr hπ.le), g, f]
    calc
      _ = (cπ * cπ⁻¹) * (‖z‖ * ((cπ ^ (3 : ℕ))⁻¹ * ‖𝓕 f (cπ⁻¹ • z)‖)) := by
        rw [mul_inv_cancel₀ hπ.ne', one_mul]
      _ = _ := by ring
  simp_rw [hscale]
  refine ⟨(hm₁.comp_smul (inv_ne_zero hπ.ne')).const_mul _, ?_⟩
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume g _ (hR := inv_nonneg.mpr hπ.le),
    finrank_euclideanSpace_fin, inv_pow, inv_inv, smul_eq_mul, mul_assoc,
    ← mul_assoc ((cπ ^ (3 : ℕ))⁻¹), inv_mul_cancel₀ (pow_ne_zero _ hπ.ne'), one_mul]
  refine (mul_le_mul_of_nonneg_left (hb₁.trans hbound) hπ.le).trans_eq ?_
  rw [one_zpow, mul_one]
  ring

/-- Multiplication by a spatial constant commutes with the angular Fourier
multiplier on Schwartz functions at every fixed time. -/
theorem angularFourierMultiplier_const_mul (m : Space → ℂ) (b : ℂ)
    (w : SchwartzMap Space ℂ) (x : Space) :
    angularFourierMultiplier m (b • w) x = b * angularFourierMultiplier m w x := by
  rw [map_smul, smul_apply, smul_eq_mul]

/-- The zero-shift atom of a spatially constant coefficient acts by ordinary
scalar multiplication in Fourier space. -/
theorem backwardCoefficientFourier_dirac_zero (b : ℂ) (u : Space → ℂ) (ξ : Space) :
    backwardCoefficientFourier (Measure.dirac 0) (fun _ ↦ b) u ξ = b * u ξ := by
  simp only [backwardCoefficientFourier, integral_dirac, sub_zero]

/-- The near join annihilates the zero-shift atom, including when a spatial
derivative symbol acts on the input. -/
theorem backwardFourierShift_joinNearShift_dirac_zero (h δ a : ℝ)
    (p : Space → ℂ) (b : ℂ) (u : Space → ℂ) (ξ : Space) :
    backwardFourierShift (Measure.dirac 0) (fun _ ↦ b)
      (joinNearShift h δ a p) u ξ = 0 := by
  simp only [backwardFourierShift, integral_dirac, sub_zero, joinNearShift, sub_self,
    Complex.ofReal_zero, mul_zero, ite_self, zero_mul]

private theorem fourierPlaneWave_add_position (z x y : Space) :
    fourierPlaneWave z (x + y) = fourierPlaneWave z x * fourierPlaneWave z y := by
  simp only [fourierPlaneWave, inner_add_right, Complex.ofReal_add, mul_add, Complex.exp_add]

private theorem angularFourier_translate (f : Space → ℂ) (v z : Space) :
    angularFourier (fun x ↦ f (x + v)) z = fourierPlaneWave z v * angularFourier f z := by
  simp only [angularFourier_eq_integral]
  calc
    _ = ∫ x : Space, fourierPlaneWave (-z) (x - v) * f x := by
      simpa only [add_sub_cancel_right] using
        (integral_add_right_eq_self (fun x : Space ↦ fourierPlaneWave (-z) (x - v) * f x) v)
    _ = _ := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact .of_forall fun x ↦ by
        dsimp only
        rw [sub_eq_add_neg, fourierPlaneWave_add_position,
          show fourierPlaneWave (-z) (-v) = fourierPlaneWave z v by
            simp only [fourierPlaneWave, inner_neg_left, inner_neg_right, neg_neg]]
        rw [mul_comm (fourierPlaneWave (-z) x), mul_assoc]

/-- The multiplier written by its angular Fourier integrals commutes with
physical translations. The identity applies on every domain where the
multiplier is given by these integrals, in particular on Schwartz tests. -/
theorem angularFourierInv_multiplier_translate (m f : Space → ℂ) (x v : Space) :
    angularFourierInv (fun z ↦ m z * angularFourier (fun y ↦ f (y + v)) z) x =
      angularFourierInv (fun z ↦ m z * angularFourier f z) (x + v) := by
  simp only [angularFourierInv]
  congr 1
  apply integral_congr_ae
  exact .of_forall fun z ↦ by
    dsimp only
    rw [angularFourier_translate, fourierPlaneWave_add_position]
    ring

local notation "Scale[" h "," δ "]" => sourceScheduleScale h δ
local notation "Log[" h "," δ "," a "]" => Real.log (Scale[h, δ] a)⁻¹
local notation "Start[" A "]" => (fun i ↦ A i - Real.sqrt (A i))
local notation "Level[" γ "," δ "," A "," t "]" => smoothLevelLimit γ (δ / 32) A t
local notation "Weight[" h "," δ "," γ "," A "," t "," K "," hB "," s "]" =>
  sourcePlusWeight (sourceActiveLevels Start[A] hB) K (smoothStageIncrement A t δ)
    (fun a ↦ γ * a) Scale[h, δ] s
local notation "degree[" j "]" => (Bool.rec (motive := fun _ ↦ ℕ) 2 1 j)
local notation "input[" h "," δ "," a "," j "," η "]" =>
  (Bool.rec (motive := fun _ ↦ ℝ) 1 (japaneseBracket η + (Scale[h, δ] a)⁻¹)⁻¹ j)

/-- The near joining estimate for an actual coefficient with uniformly bounded
low spatial jets. Its constant depends on the common compact support and the
constants in the near estimate, with the jet bound `B` appearing linearly. -/
theorem eventually_memLp_sourceX_joinNearShift_of_low_jets
    {h δ s t₀ B : ℝ} {A t K : ℕ → ℝ} {S : Set Space}
    {U : ℝ → Space → ℂ} {b : ℝ → ℂ}
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i) (hB : Tendsto Start[A] atTop atTop)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (hs : 0 < s)
    (hdelay : ∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ Start[A] i)
    (γ : ℝ) {Cplus : ℝ} (hCplus : 1 ≤ Cplus)
    (hS : IsCompact S) (hbound : 0 ≤ B)
    (hU : Measurable (Function.uncurry U)) (hb : Measurable b)
    (hreg : ∀ a ∈ Ioi t₀, ContDiff ℝ 8 (U a))
    (hout : ∀ a ∈ Ioi t₀, ∀ x ∉ S, U a x = b a)
    (hzero : ∀ a ∈ Ioi t₀, ∀ x, ‖U a x‖ ≤ B)
    (hjets : ∀ a ∈ Ioi t₀, ∀ n : ℕ, 1 ≤ n → n ≤ 8 →
      ∀ x, ‖iteratedFDeriv ℝ n (U a) x‖ ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ aStar in atTop,
      ∀ (j : Bool) {p : Space → ℂ} {u : ℝ × Space → ℂ},
      Measurable p → Measurable u → (∀ η, ‖p η‖ ≤ japaneseBracket η ^ degree[j]) →
      let μ := (volume.restrict (Ioi aStar)).prod (volume : Measure Space)
      let g := fun x : ℝ × Space ↦
        (Weight[h, δ, γ, A, t, K, hB, s⁻¹] x * input[h, δ, x.1, j, x.2]) • u x
      let F := fun x : ℝ × Space ↦ backwardFourierShift volume
        (joinCoefficientDensity U b x.1) (joinNearShift h δ x.1 p) (fun η ↦ u (x.1, η)) x.2
      let W := Weight[h, δ, γ, A, t, K, hB, Cplus]
      MemLp g 2 μ →
        MemLp (sourceX0Profile Scale[h, δ] W F) 2 μ ∧
        MemLp (sourceHighProfile Scale[h, δ] Level[γ, δ, A, t] F) 2 μ ∧
        sourceX μ Scale[h, δ] Level[γ, δ, A, t] W F ≤
          (C * Log[h, δ, aStar] ^ (-(3 / 4) : ℝ) * B) * lpNorm g 2 μ := by
  obtain ⟨D, hD, hm⟩ := exists_joinCoefficientDensity_first_moment_le hS
  obtain ⟨E, hE, hn⟩ :=
    eventually_memLp_sourceX_joinNearShift ht hA hB hh hh₁ hδ hs hdelay γ hCplus
  refine ⟨E * D, mul_nonneg hE hD, ?_⟩
  filter_upwards [hn, eventually_ge_atTop t₀] with aStar hnear hlate
  intro j p u hp hu hpB μ g F W hg
  have hmoment : ∀ᵐ a ∂volume.restrict (Ioi aStar),
      Integrable (fun z ↦ ‖z‖ * ‖joinCoefficientDensity U b a z‖) ∧
        (∫ z, ‖z‖ * ‖joinCoefficientDensity U b a z‖) ≤ D * B := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    exact hm hbound hreg hout hzero hjets a (lt_of_le_of_lt hlate ha)
  obtain ⟨h₀, h₁, hnorm⟩ :=
    hnear j hp
      (measurable_joinCoefficientDensity hU hb) hu (mul_nonneg hD hbound) hpB hmoment hg
  refine ⟨h₀, h₁, hnorm.trans_eq ?_⟩
  ring

end NLW
