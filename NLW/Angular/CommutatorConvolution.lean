module

public import NLW.Angular.FourierMoment
public import NLW.Angular.MultiplierSegment

import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weighted square-integral estimates for a spatial commutator spectrum -/

public section

open MeasureTheory
open scoped FourierTransform SchwartzMap Convolution

namespace NLW

local notation "W[" x "]" => (1 + ‖x‖)

private theorem weight_pos (x : Space) : 0 < W[x] := by positivity

private theorem weight_zpow_le (u : ℤ) (x : Space) : W[x] ^ u ≤ W[x] ^ u.natAbs := by
  rw [← zpow_natCast]
  exact zpow_le_zpow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) Int.le_natAbs

private theorem continuous_weight_zpow (u : ℤ) :
    Continuous (fun x : Space ↦ W[x] ^ u) :=
  (continuous_const.add continuous_norm).zpow₀ _ (fun x ↦ Or.inl (weight_pos x).ne')

private theorem weighted_norm_bounded (f : 𝓢(Space, ℂ)) (u : ℤ) :
    ∃ M : ℝ, ∀ x : Space, W[x] ^ u * ‖f x‖ ≤ M := by
  let n := u.natAbs
  refine ⟨2 ^ n * (SchwartzMap.seminorm ℝ 0 0 f + SchwartzMap.seminorm ℝ n 0 f),
    fun x ↦ ?_⟩
  have hw : W[x] ≤ 2 * max 1 ‖x‖ := by
    have h := add_le_add (le_max_left (1 : ℝ) ‖x‖) (le_max_right (1 : ℝ) ‖x‖)
    rwa [← two_mul] at h
  calc
    _ ≤ W[x] ^ n * ‖f x‖ := mul_le_mul_of_nonneg_right (weight_zpow_le u x) (norm_nonneg _)
    _ ≤ (2 * max 1 ‖x‖) ^ n * ‖f x‖ :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (weight_pos x).le hw _) (norm_nonneg _)
    _ = 2 ^ n * (max 1 (‖x‖ ^ n) * ‖f x‖) := by
      rw [mul_pow, max_pow_of_nonneg zero_le_one (norm_nonneg x), one_pow, mul_assoc]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [max_mul_of_nonneg _ _ (norm_nonneg _), one_mul]
      exact max_le
        ((f.norm_le_seminorm ℝ x).trans (le_add_of_nonneg_right (by positivity)))
        ((f.norm_pow_mul_le_seminorm ℝ n x).trans (le_add_of_nonneg_left (by positivity)))

private theorem integral_mul_sq_le (p q : Space → ℝ) (hp : Continuous p) (hq : Continuous q)
    (hp₀ : ∀ x, 0 ≤ p x) (hq₀ : ∀ x, 0 ≤ q x)
    (hp₁ : Integrable p) (hpq₂ : Integrable (fun x ↦ p x * q x ^ 2)) :
    (∫ x, p x * q x) ^ 2 ≤ (∫ x, p x) * (∫ x, p x * q x ^ 2) := by
  let f : Space → ℝ := fun x ↦ Real.sqrt (p x)
  let g : Space → ℝ := fun x ↦ f x * q x
  have hf : Continuous f := Real.continuous_sqrt.comp hp
  have hg : Continuous g := hf.mul hq
  have hf₂ (x : Space) : f x ^ 2 = p x := Real.sq_sqrt (hp₀ x)
  have hg₂ (x : Space) : g x ^ 2 = p x * q x ^ 2 := by
    rw [show g x = f x * q x from rfl, mul_pow, hf₂]
  have hfg (x : Space) : f x * g x = p x * q x := by
    rw [show g x = f x * q x from rfl, ← mul_assoc, ← sq, hf₂]
  have hfLp := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2
    (hp₁.congr (Filter.Eventually.of_forall fun x ↦ (hf₂ x).symm))
  have hgLp := (memLp_two_iff_integrable_sq hg.aestronglyMeasurable).2
    (hpq₂.congr (Filter.Eventually.of_forall fun x ↦ (hg₂ x).symm))
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (f := f) (g := g) Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall fun x ↦ Real.sqrt_nonneg (p x))
    (Filter.Eventually.of_forall fun x ↦ mul_nonneg (Real.sqrt_nonneg (p x)) (hq₀ x))
    (by simpa using hfLp) (by simpa using hgLp)
  simp_rw [Real.rpow_two, ← Real.sqrt_eq_rpow, hf₂, hg₂, hfg] at h
  calc
    _ ≤ (Real.sqrt (∫ x, p x) * Real.sqrt (∫ x, p x * q x ^ 2)) ^ 2 :=
      pow_le_pow_left₀ (integral_nonneg fun x ↦ mul_nonneg (hp₀ x) (hq₀ x)) h _
    _ = _ := by
      rw [mul_pow, Real.sq_sqrt (integral_nonneg hp₀),
        Real.sq_sqrt (integral_nonneg fun x ↦ mul_nonneg (hp₀ x) (sq_nonneg _))]

/-- The Fourier-side commutator integral, with the coefficient and input spectra supplied directly. -/
@[expose] noncomputable def commutatorSpectrum (A a v : Space → ℂ) (ξ : Space) : ℂ :=
  ∫ η, (A ξ - A (ξ - η)) * a η * v (ξ - η)

/-- A symbol whose derivative decays to order `m` gains `m` weights on the commutator
spectrum. The squared bound costs the squared absolute coefficient moment of order
`m + 1 + |u + m|`. The two Schwartz arguments here are frequency amplitudes. -/
theorem commutator_spectrum_weighted_sq_le {A : Space → ℂ} {C : ℝ} {m : ℕ}
    (hA : Differentiable ℝ A) (hDA : ∀ z, ‖fderiv ℝ A z‖ ≤ C / W[z] ^ m)
    (u : ℤ) (a v : 𝓢(Space, ℂ)) :
    (∀ ξ : Space, Integrable (fun η : Space ↦ (A ξ - A (ξ - η)) * a η * v (ξ - η))) ∧
      Integrable (fun ξ : Space ↦ (W[ξ] ^ (u + (m : ℤ)) * ‖commutatorSpectrum A a v ξ‖) ^ 2) ∧
      (∫ ξ : Space, (W[ξ] ^ (u + (m : ℤ)) * ‖commutatorSpectrum A a v ξ‖) ^ 2) ≤
        (C * ∫ η : Space, W[η] ^ (m + 1 + (u + (m : ℤ)).natAbs) * ‖a η‖) ^ 2 *
          (∫ ζ : Space, (W[ζ] ^ u * ‖v ζ‖) ^ 2) := by
  let j := m + 1 + (u + (m : ℤ)).natAbs
  let p : Space → ℝ := fun η ↦ W[η] ^ j * ‖a η‖
  let q : Space → ℝ := fun ζ ↦ W[ζ] ^ u * ‖v ζ‖
  let K : Space → Space → ℝ := fun η ξ ↦ p η * q (ξ - η) ^ 2
  let F : Space → ℝ := fun ξ ↦ (W[ξ] ^ (u + (m : ℤ)) * ‖commutatorSpectrum A a v ξ‖) ^ 2
  have hp : Continuous p := ((continuous_const.add continuous_norm).pow j).mul a.continuous.norm
  have hq : Continuous q := (continuous_weight_zpow u).mul v.continuous.norm
  have hp₀ (η : Space) : 0 ≤ p η := by dsimp [p]; positivity
  have hq₀ (ζ : Space) : 0 ≤ q ζ := by dsimp [q]; positivity
  have hK₀ (η ξ : Space) : 0 ≤ K η ξ := mul_nonneg (hp₀ η) (sq_nonneg _)
  have hp₁ : Integrable p := (weighted_l1_moment_le j a.continuous.aestronglyMeasurable
    (integrable_schwartz_weighted_sq a (j + 2))).1
  have hq₂ : Integrable (fun ζ ↦ q ζ ^ 2) := by
    refine (integrable_schwartz_weighted_sq v u.natAbs).mono' (hq.pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ζ ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (hq₀ ζ)
      (mul_le_mul_of_nonneg_right (weight_zpow_le u ζ) (norm_nonneg _)) _
  obtain ⟨M, hM⟩ := weighted_norm_bounded v u
  have hconv (ξ : Space) : Integrable (fun η ↦ p η * q (ξ - η)) :=
    hp₁.mul_bdd (hq.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun η ↦ by
        rw [Real.norm_of_nonneg (hq₀ _)]
        exact hM _)
  have hinner (ξ : Space) : Integrable (fun η : Space ↦ (A ξ - A (ξ - η)) * a η * v (ξ - η)) := by
    have hsub : Continuous (fun η : Space ↦ ξ - η) := continuous_const.sub continuous_id
    have hcont : Continuous (fun η : Space ↦ (A ξ - A (ξ - η)) * a η * v (ξ - η)) :=
      ((continuous_const.sub (hA.continuous.comp hsub)).mul a.continuous).mul
      (v.continuous.comp hsub)
    let w := W[ξ] ^ (u + (m : ℤ))
    have hw : 0 < w := zpow_pos (weight_pos ξ) _
    refine ((hconv ξ).const_mul (C / w)).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun η ↦ ?_)
    rw [Complex.norm_mul, Complex.norm_mul, div_mul_eq_mul_div, le_div_iff₀' hw]
    have h := weighted_norm_multiplier_sub_le hA hDA u (ξ - η) η
    rw [sub_add_cancel] at h
    calc
      _ = (w * ‖A ξ - A (ξ - η)‖) * (‖a η‖ * ‖v (ξ - η)‖) := by ring
      _ ≤ (C * (W[η] ^ j * W[ξ - η] ^ u)) * (‖a η‖ * ‖v (ξ - η)‖) :=
        mul_le_mul_of_nonneg_right h (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = _ := by dsimp [p, q]; ring
  have hKleft (ξ : Space) : Integrable (fun η ↦ K η ξ) :=
    hp₁.mul_bdd ((hq.comp (continuous_const.sub continuous_id)).pow 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun η ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hq₀ _) (hM _) _)
  have hKright (η : Space) : Integrable (K η) :=
    (hq₂.comp_sub_right η).const_mul (p η)
  have hKint (η : Space) : (∫ ξ, K η ξ) = p η * ∫ ζ, q ζ ^ 2 := by
    simp only [K, integral_const_mul]
    rw [integral_sub_right_eq_self (fun ζ ↦ q ζ ^ 2) η]
  have hK : Integrable (Function.uncurry K) ((volume : Measure Space).prod volume) := by
    refine (integrable_prod_iff ?_).2 ⟨Filter.Eventually.of_forall hKright, ?_⟩
    · exact (hp.comp continuous_fst |>.mul
        ((hq.comp (continuous_snd.sub continuous_fst)).pow 2)).aestronglyMeasurable
    · change Integrable (fun η ↦ ∫ ξ, ‖K η ξ‖)
      simp_rw [Real.norm_of_nonneg (hK₀ _ _), hKint]
      exact hp₁.mul_const (∫ ζ, q ζ ^ 2)
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hDA 0)
  let D : ℝ := C ^ 2 * ∫ η, p η
  have hpoint (ξ : Space) : F ξ ≤ D * ∫ η, K η ξ := by
    have hseg := weighted_norm_integral_multiplier_sub_le volume hA hDA u a v ξ (hconv ξ)
    rw [convolution_mul] at hseg
    have hcs := integral_mul_sq_le p (fun η ↦ q (ξ - η)) hp
      (hq.comp (continuous_const.sub continuous_id)) hp₀ (fun η ↦ hq₀ _) hp₁ (hKleft ξ)
    calc
      F ξ ≤ (C * ∫ η, p η * q (ξ - η)) ^ 2 := pow_le_pow_left₀ (by positivity) hseg _
      _ = C ^ 2 * (∫ η, p η * q (ξ - η)) ^ 2 := mul_pow _ _ _
      _ ≤ C ^ 2 * ((∫ η, p η) * ∫ η, K η ξ) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
      _ = _ := by rw [mul_assoc]
  have hFm : AEStronglyMeasurable F volume := by
    have hkernel : Continuous (fun z : Space × Space ↦
        (A z.1 - A (z.1 - z.2)) * a z.2 * v (z.1 - z.2)) :=
      (((hA.continuous.comp continuous_fst).sub
        (hA.continuous.comp (continuous_fst.sub continuous_snd))).mul
        (a.continuous.comp continuous_snd)).mul
        (v.continuous.comp (continuous_fst.sub continuous_snd))
    exact (((continuous_weight_zpow (u + (m : ℤ))).aestronglyMeasurable.mul
      hkernel.aestronglyMeasurable.integral_prod_right'.norm).pow 2)
  have hdom : Integrable (fun ξ ↦ D * ∫ η, K η ξ) := hK.integral_prod_right.const_mul D
  have hF : Integrable F :=
    hdom.mono' hFm (Filter.Eventually.of_forall fun ξ ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpoint ξ)
  refine ⟨hinner, hF, ?_⟩
  change (∫ ξ, F ξ) ≤ (C * ∫ η, p η) ^ 2 * (∫ ζ, q ζ ^ 2)
  calc
    _ ≤ ∫ ξ, D * ∫ η, K η ξ := integral_mono hF hdom hpoint
    _ = D * ∫ η, ∫ ξ, K η ξ := by rw [integral_const_mul, ← integral_integral_swap hK]
    _ = _ := by simp_rw [hKint, integral_mul_const, D]; ring

/-- For Fourier transforms of Schwartz inputs, the gain of `m` weights is controlled
by a coefficient square integral of order `m + 3 + |u + m|` and an input square
integral of order `u`. The dimensional constant is the integral of the inverse fourth weight. -/
theorem schwartz_fourier_commutator_spectrum_weighted_sq_le {A : Space → ℂ} {C : ℝ} {m : ℕ}
    (hA : Differentiable ℝ A) (hDA : ∀ z, ‖fderiv ℝ A z‖ ≤ C / W[z] ^ m)
    (u : ℤ) (a v : 𝓢(Space, ℂ)) :
    (∀ ξ : Space, Integrable (fun η : Space ↦ (A ξ - A (ξ - η)) * 𝓕 a η * 𝓕 v (ξ - η))) ∧
      Integrable (fun ξ : Space ↦ (W[ξ] ^ (u + (m : ℤ)) *
        ‖commutatorSpectrum A (↑(𝓕 a : 𝓢(Space, ℂ))) (↑(𝓕 v : 𝓢(Space, ℂ))) ξ‖) ^ 2) ∧
      (∫ ξ : Space, (W[ξ] ^ (u + (m : ℤ)) *
        ‖commutatorSpectrum A (↑(𝓕 a : 𝓢(Space, ℂ))) (↑(𝓕 v : 𝓢(Space, ℂ))) ξ‖) ^ 2) ≤
        C ^ 2 * (∫ η : Space, (W[η] ^ (4 : ℕ))⁻¹) *
          (∫ η : Space, (W[η] ^ (m + 1 + (u + (m : ℤ)).natAbs + 2) * ‖𝓕 a η‖) ^ 2) *
          (∫ ζ : Space, (W[ζ] ^ u * ‖𝓕 v ζ‖) ^ 2) := by
  obtain ⟨hinner, hint, hbound⟩ := commutator_spectrum_weighted_sq_le hA hDA u (𝓕 a) (𝓕 v)
  let j := m + 1 + (u + (m : ℤ)).natAbs
  have hmoment := (schwartz_fourier_moment_le a j).2
  rw [← SchwartzMap.fourier_coe] at hmoment
  have hC : 0 ≤ C := by simpa using (norm_nonneg _).trans (hDA 0)
  have hsq := pow_le_pow_left₀
    (show 0 ≤ C * ∫ η : Space, W[η] ^ j * ‖𝓕 a η‖ from
      mul_nonneg hC (integral_nonneg fun η ↦ by positivity))
    (mul_le_mul_of_nonneg_left hmoment hC) 2
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (integral_nonneg fun η : Space ↦ by positivity),
    Real.sq_sqrt (integral_nonneg fun η : Space ↦ sq_nonneg (W[η] ^ (j + 2) * ‖𝓕 a η‖))] at hsq
  refine ⟨hinner, hint, hbound.trans (mul_le_mul_of_nonneg_right ?_
    (integral_nonneg fun ζ : Space ↦ sq_nonneg (W[ζ] ^ u * ‖𝓕 v ζ‖)))⟩
  simpa only [mul_pow, mul_assoc] using hsq

end NLW
