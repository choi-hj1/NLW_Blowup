module

public import NLW.Scalar.BackwardPhysicalMoments

import NLW.Scalar.BackwardEnergyUniform
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity

/-! # Growing Fourier moments of backward coefficients

A fixed compact spatial support converts the spatial jet bounds on a physical
coefficient into polynomial bounds in the reciprocal tail scale. A first
spatial derivative costs one extra moment. The time derivative is treated
using the spatial jets of its own compact remainder.
-/

public section

open FourierTransform MeasureTheory Set
open scoped ContDiff FourierTransform LineDeriv SchwartzMap

namespace NLW

local notation "ST" => ℝ × Space
local notation "S" => 𝓢(Space, ℂ)

/-- The derivative profile is the actual spatial Fourier transform of the
coordinate derivative of the physical remainder. -/
theorem backwardBesselDerivativeProfile_eq_fourier_fderiv
    {a : S} {f : Space → ℂ} (hf : ((𝓕⁻ a : S) : Space → ℂ) = f) (i : Fin 3) :
    (backwardBesselDerivativeProfile i a : Space → ℂ) =
      𝓕 (fun x ↦ fderiv ℝ f x (EuclideanSpace.basisFun (Fin 3) ℝ i)) := by
  rw [← fourier_iteratedLineDeriv_backwardBesselProfile_one i a]
  simpa only [iteratedFDeriv_one_apply] using
    fourier_iteratedLineDeriv_backwardBesselProfile_eq hf
      (fun _ : Fin 1 ↦ EuclideanSpace.basisFun (Fin 3) ℝ i)

private theorem moment_le_of_order_le (a : S) {s r : ℤ} (h : s.natAbs ≤ r.natAbs) :
    backwardBesselMoment s a ≤ backwardBesselMoment r a := by
  refine integral_mono (integrable_backwardBesselMoment_schwartz s a)
    (integrable_backwardBesselMoment_schwartz r a) fun ξ ↦ ?_
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (one_le_japaneseBracket ξ) h) (norm_nonneg _)

private theorem physical_moment_bound_nonneg (K : Set Space) (j : ℕ) :
    0 ≤ backwardPhysicalMomentConstant j K := by
  have h := fourierL1Constant_nonneg
  unfold backwardPhysicalMomentConstant
  positivity

/-- A bound on the zeroth and `j+2)-nd spatial jets of a real compact remainder
controls all Bessel moments of absolute order below `j`, including those of its
first spatial coordinate derivatives. -/
theorem backwardBesselMoment_and_derivative_le_of_real_compact_remainder
    {a : S} {f : Space → ℝ} {K : Set Space} {M : ℝ} (j : ℕ)
    (hK : IsCompact K) (hM : 0 ≤ M) (hf : ContDiff ℝ ∞ f)
    (hs : ∀ x ∉ K, f x = 0) (ha : (a : Space → ℂ) = 𝓕 (fun x ↦ (f x : ℂ)))
    (hzero : ∀ x, ‖iteratedFDeriv ℝ 0 f x‖ ≤ M)
    (hjet : ∀ x, ‖iteratedFDeriv ℝ (j + 2) f x‖ ≤ M)
    (s : ℤ) (hsj : s.natAbs + 1 ≤ j) :
    backwardBesselMoment s a ≤ backwardPhysicalMomentConstant j K * M ∧
    ∀ i : Fin 3, backwardBesselMoment s (backwardBesselDerivativeProfile i a) ≤
      (2 * Real.pi) * (backwardPhysicalMomentConstant j K * M) := by
  have hj := backwardBesselMoment_le_of_real_compact_remainder j hK hM hf hs ha
    (fun x ↦ by simpa only [norm_iteratedFDeriv_zero] using hzero x) hjet
  have horder : (((s.natAbs : ℤ) + 1).natAbs) ≤ (j : ℤ).natAbs := by omega
  refine ⟨(moment_le_of_order_le a (show s.natAbs ≤ (j : ℤ).natAbs by omega)).trans hj, ?_⟩
  intro i
  exact (backwardBesselMoment_derivativeProfile_le s i a).trans
    (mul_le_mul_of_nonneg_left ((moment_le_of_order_le a horder).trans hj)
      (mul_nonneg (by norm_num) Real.pi_pos.le))

private theorem time_remainder_eq_zero_off_compact
    {C : ST → ℝ} {c : ℝ → ℝ} {K : Set Space}
    (hC : ContDiff ℝ ∞ C) (hc : ContDiff ℝ ∞ c)
    (hs : ∀ t x, x ∉ K → C (t, x) = c t) (t : ℝ) (x : Space) (hx : x ∉ K) :
    fderiv ℝ C (t, x) (1, 0) - deriv c t = 0 := by
  have hpath : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
  have h := (hC.differentiable (by simp) (t, x)).hasFDerivAt.comp_hasDerivAt t hpath
  change HasDerivAt (fun s : ℝ ↦ C (s, x)) _ t at h
  rw [show (fun s : ℝ ↦ C (s, x)) = c from funext (fun s ↦ hs s x hx)] at h
  exact sub_eq_zero.mpr (h.unique ((hc.differentiable (by simp) t).hasDerivAt))

private theorem moment_bounds_with_common_constant
    {a : S} {f : Space → ℝ} {K : Set Space} {M : ℝ} (j : ℕ)
    (hK : IsCompact K) (hM : 0 ≤ M) (hf : ContDiff ℝ ∞ f)
    (hs : ∀ x ∉ K, f x = 0) (ha : (a : Space → ℂ) = 𝓕 (fun x ↦ (f x : ℂ)))
    (hzero : ∀ x, ‖iteratedFDeriv ℝ 0 f x‖ ≤ M)
    (hjet : ∀ x, ‖iteratedFDeriv ℝ (j + 2) f x‖ ≤ M)
    (s : ℤ) (hsj : s.natAbs + 1 ≤ j) :
    let R := (1 + 2 * Real.pi) * backwardPhysicalMomentConstant j K * M
    backwardBesselMoment s a ≤ R ∧
    ∀ i : Fin 3, backwardBesselMoment s (backwardBesselDerivativeProfile i a) ≤ R := by
  obtain ⟨h, hd⟩ :=
    backwardBesselMoment_and_derivative_le_of_real_compact_remainder
      j hK hM hf hs ha hzero hjet s hsj
  have hD := mul_nonneg (physical_moment_bound_nonneg K j) hM
  have hπ : 0 ≤ 2 * Real.pi := mul_nonneg (by norm_num) Real.pi_pos.le
  dsimp only
  rw [mul_assoc, add_mul, one_mul]
  exact ⟨h.trans (le_add_of_nonneg_right (mul_nonneg hπ hD)),
    fun i ↦ (hd i).trans (le_add_of_nonneg_left hD)⟩

/-- A real smooth coefficient with a fixed compact spatial remainder has
actual Fourier profiles for itself and its first time derivative. If the
order-`n` spatial jets of both remainders cost at most `Cjet n * H(t)^(-n/2)`,
then the absolute order-`s` Bessel moments of both profiles and their first
spatial derivatives cost at most a fixed constant times
`H(t)^(-(s.natAbs+3)/2)`. A uniform bound through twenty spatial derivatives
gives a single uniform moment bound through absolute order five. -/
theorem exists_backwardBesselCoefficientFamily_with_growing_moments
    {C : ST → ℝ} {c : ℝ → ℝ} {K : Set Space} {T : Set ℝ} {H : ℝ → ℝ}
    {Cjet : ℕ → ℝ} {B : ℝ}
    (hC : ContDiff ℝ ∞ C) (hc : ContDiff ℝ ∞ c) (hK : IsCompact K)
    (hs : ∀ t x, x ∉ K → C (t, x) = c t)
    (hH : ∀ t ∈ T, 0 < H t ∧ H t ≤ 1)
    (hB : 0 ≤ B) (hCjet : ∀ n, 0 ≤ Cjet n)
    (hjet : ∀ t ∈ T, ∀ n : ℕ, ∀ x,
      ‖iteratedFDeriv ℝ n (fun y ↦ C (t, y) - c t) x‖ ≤
        Cjet n * H t ^ (-(n : ℝ) / 2) ∧
      ‖iteratedFDeriv ℝ n (fun y ↦ fderiv ℝ C (t, y) (1, 0) - deriv c t) x‖ ≤
        Cjet n * H t ^ (-(n : ℝ) / 2))
    (hlow : ∀ t ∈ T, ∀ n : ℕ, n ≤ 20 → ∀ x,
      ‖iteratedFDeriv ℝ n (fun y ↦ C (t, y) - c t) x‖ ≤ B ∧
      ‖iteratedFDeriv ℝ n (fun y ↦ fderiv ℝ C (t, y) (1, 0) - deriv c t) x‖ ≤ B) :
    ∃ a : BackwardBesselCoefficientFamily,
      (∀ t, a.constant t = (c t : ℂ)) ∧
      (∀ t, a.constantDeriv t = ((deriv c t : ℝ) : ℂ)) ∧
      (∀ t x, backwardBesselPhysicalCoefficient (a.constant t) (a.profile t) x = (C (t, x) : ℂ)) ∧
      (∀ t x, backwardBesselPhysicalCoefficient (a.constantDeriv t) (a.profileDeriv t) x =
        (fderiv ℝ C (t, x) (1, 0) : ℂ)) ∧
      (∀ t, (a.profile t : Space → ℂ) = 𝓕 (fun x ↦ (↑(C (t, x) - c t) : ℂ))) ∧
      (∀ t, (a.profileDeriv t : Space → ℂ) =
        𝓕 (fun x ↦ (↑(fderiv ℝ C (t, x) (1, 0) - deriv c t) : ℂ))) ∧
      (∀ s : ℤ, ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ T, ∀ p ∈ ({a.profile t, a.profileDeriv t} : Set S),
        backwardBesselMoment s p ≤ D * H t ^ (-((s.natAbs + 3 : ℕ) : ℝ) / 2) ∧
        ∀ i : Fin 3, backwardBesselMoment s (backwardBesselDerivativeProfile i p) ≤
          D * H t ^ (-((s.natAbs + 3 : ℕ) : ℝ) / 2)) ∧
      ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ T, ∀ s : ℤ, s.natAbs ≤ 5 →
        ∀ p ∈ ({a.profile t, a.profileDeriv t} : Set S),
          backwardBesselMoment s p ≤ R ∧
          ∀ i : Fin 3, backwardBesselMoment s (backwardBesselDerivativeProfile i p) ≤ R := by
  obtain ⟨a, hconst, hconstd, hphys, hphysd, hprof, hprofd⟩ :=
    exists_backwardBesselCoefficientFamily_actual_fourier hC hc hK hs
  have hf (t : ℝ) : ContDiff ℝ ∞ (fun x : Space ↦ C (t, x) - c t) :=
    (hC.comp (contDiff_const.prodMk contDiff_id)).sub contDiff_const
  have hfd (t : ℝ) :
      ContDiff ℝ ∞ (fun x : Space ↦ fderiv ℝ C (t, x) (1, 0) - deriv c t) :=
    (((hC.fderiv_right (by simp)).clm_apply contDiff_const).comp
      (contDiff_const.prodMk contDiff_id)).sub contDiff_const
  have hcommon (t : ℝ) (j : ℕ) (s : ℤ) (hsj : s.natAbs + 1 ≤ j) {M : ℝ} (hM : 0 ≤ M)
      (hjets : ∀ n : ℕ, (n = 0 ∨ n = j + 2) → ∀ x,
        ‖iteratedFDeriv ℝ n (fun y ↦ C (t, y) - c t) x‖ ≤ M ∧
        ‖iteratedFDeriv ℝ n (fun y ↦ fderiv ℝ C (t, y) (1, 0) - deriv c t) x‖ ≤ M)
      (p : S) (hp : p ∈ ({a.profile t, a.profileDeriv t} : Set S)) :
      let R := (1 + 2 * Real.pi) * backwardPhysicalMomentConstant j K * M
      backwardBesselMoment s p ≤ R ∧
      ∀ i : Fin 3, backwardBesselMoment s (backwardBesselDerivativeProfile i p) ≤ R := by
    rcases Set.mem_insert_iff.mp hp with rfl | hp
    · exact moment_bounds_with_common_constant j hK hM (hf t)
        (fun x hx ↦ sub_eq_zero.mpr (hs t x hx)) (hprof t)
        (fun x ↦ (hjets 0 (Or.inl rfl) x).1) (fun x ↦ (hjets (j + 2) (Or.inr rfl) x).1) s hsj
    · rw [Set.mem_singleton_iff] at hp
      subst p
      exact moment_bounds_with_common_constant j hK hM (hfd t)
        (time_remainder_eq_zero_off_compact hC hc hs t) (hprofd t)
        (fun x ↦ (hjets 0 (Or.inl rfl) x).2) (fun x ↦ (hjets (j + 2) (Or.inr rfl) x).2) s hsj
  refine ⟨a, hconst, hconstd, hphys, hphysd, hprof, hprofd, ?_, ?_⟩
  · intro s
    let j := s.natAbs + 1
    let A := max (Cjet 0) (Cjet (j + 2))
    have hA : 0 ≤ A := (hCjet 0).trans (le_max_left _ _)
    refine ⟨(1 + 2 * Real.pi) * backwardPhysicalMomentConstant j K * A,
      by have := physical_moment_bound_nonneg K j; positivity, ?_⟩
    intro t ht p hp
    have hpow (n : ℕ) (hn : n ≤ j + 2) :
        H t ^ (-(n : ℝ) / 2) ≤ H t ^ (-((j + 2 : ℕ) : ℝ) / 2) := by
      apply Real.rpow_le_rpow_of_exponent_ge (hH t ht).1 (hH t ht).2
      have hn' : (n : ℝ) ≤ ((j + 2 : ℕ) : ℝ) := Nat.cast_le.mpr hn
      linarith only [hn']
    have hjets (n : ℕ) (hn : n = 0 ∨ n = j + 2) (x : Space) :
        ‖iteratedFDeriv ℝ n (fun y ↦ C (t, y) - c t) x‖ ≤
          A * H t ^ (-((j + 2 : ℕ) : ℝ) / 2) ∧
        ‖iteratedFDeriv ℝ n (fun y ↦ fderiv ℝ C (t, y) (1, 0) - deriv c t) x‖ ≤
          A * H t ^ (-((j + 2 : ℕ) : ℝ) / 2) := by
      have hCj : Cjet n ≤ A := by
        rcases hn with rfl | rfl
        · exact le_max_left _ _
        · exact le_max_right _ _
      have hn' : n ≤ j + 2 := by omega
      have hb := mul_le_mul hCj (hpow n hn') (Real.rpow_nonneg (hH t ht).1.le _) hA
      exact ⟨(hjet t ht n x).1.trans hb, (hjet t ht n x).2.trans hb⟩
    have hm := hcommon t j s le_rfl
      (mul_nonneg hA (Real.rpow_nonneg (hH t ht).1.le _)) hjets p hp
    simpa only [j, mul_assoc] using hm
  · refine ⟨(1 + 2 * Real.pi) * backwardPhysicalMomentConstant 6 K * B,
      by have := physical_moment_bound_nonneg K 6; positivity, ?_⟩
    intro t ht s hsj p hp
    exact hcommon t 6 s (by omega) hB (fun n hn x ↦ hlow t ht n (by omega) x) p hp

end NLW
