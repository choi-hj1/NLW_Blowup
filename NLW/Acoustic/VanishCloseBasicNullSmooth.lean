module

public import NLW.Acoustic.VanishCloseBasicNullDyadic
public import NLW.Acoustic.VanishCloseBasicNullCoefficients

import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Removal of low frequencies at a moving scale

A cutoff `P` in `H ξ` which is one at infinity, as `Π₁` in Section 8.5. Here an average of spatial
mollifications at the scales `2⁻ʲ H(t)`, `j < N`, is subtracted from the function, with one smooth
compactly supported kernel `k`. For smooth `H` this maps smooth compactly supported real functions
to such functions, and no additional spatial cutoff is needed.

On the slice at time `t` this is the Fourier multiplier `1 - basicNullAverage φ N (H(t) ξ)`, that is
`1 - N⁻¹ ∑ φ(2⁻ʲ H(t) ξ)` with the sum over `j < N`, where `φ` is the Fourier transform of `k`.
Three remarks, which are not proved in this file, compare it with `P`. If `H(t) ≠ 0`, the
multiplier tends to one as `|ξ| → ∞`. If `H(t) = 0` and `N > 0`, it is the constant `1 - φ(0)`. It
vanishes at `ξ = 0` if `N > 0` and the integral of `k` is one.

* `basicNullSmooth`: the mollification at scale `H(t)`, with its regularity, its support and its Fourier transform.
* `basicNullCut`: the function without its low frequencies, with the same facts.
-/

public section

noncomputable section

open Function MeasureTheory Metric Set
open scoped ContDiff FourierTransform

namespace NLW

local notation "ST" => ℝ × Space

/-- The spatial mollification with the kernel `k` at the scale `H(t)`. -/
@[expose] def basicNullSmooth (k : Space → ℝ) (H : ℝ → ℝ) (u : ST → ℝ) (p : ST) : ℝ :=
  ∫ z, k z * u (p.1, p.2 - H p.1 • z)

variable {k : Space → ℝ} {H : ℝ → ℝ} {u : ST → ℝ}

theorem contDiff_basicNullSmooth (hk : ContDiff ℝ ∞ k) (hkb : ∀ z ∉ closedBall (0 : Space) 1, k z = 0)
    (hH : ContDiff ℝ ∞ H) (hu : ContDiff ℝ ∞ u) : ContDiff ℝ ∞ (basicNullSmooth k H u) := by
  let g (p : ST) (x : Space) : ℝ := k (-x) * u (p.1, p.2 + H p.1 • x)
  have hg : ContDiff ℝ ∞ ↿g := by
    refine (hk.comp contDiff_snd.neg).mul (hu.comp ?_)
    exact (contDiff_fst.comp contDiff_fst).prodMk ((contDiff_snd.comp contDiff_fst).add
      ((hH.comp (contDiff_fst.comp contDiff_fst)).smul contDiff_snd))
  have h := contDiffOn_convolution_right_with_param (μ := (volume : Measure Space)) (n := (⊤ : ℕ∞))
    (f := fun _ : Space ↦ (1 : ℝ)) (ContinuousLinearMap.lsmul ℝ ℝ) isOpen_univ
    (isCompact_closedBall (0 : Space) 1) (g := g) (fun p x _ hx ↦ ?_)
    (continuous_const.locallyIntegrable) hg.contDiffOn
  · rw [univ_prod_univ, contDiffOn_univ] at h
    have h' := h.comp (contDiff_id.prodMk (contDiff_const (c := (0 : Space))))
    convert h' using 1
    funext p
    change basicNullSmooth k H u p = ∫ z : Space, (1 : ℝ) • (k (-(0 - z)) * u (p.1, p.2 + H p.1 • (0 - z)))
    simp only [basicNullSmooth, zero_sub, neg_neg, one_smul, smul_neg, ← sub_eq_add_neg]
  · have : k (-x) = 0 := hkb _ (by simpa only [mem_closedBall_zero_iff, norm_neg] using hx)
    simp only [g, this, zero_mul]

/-- A point of the support of the mollification is close to a point of the support of the function. -/
theorem exists_of_basicNullSmooth_ne_zero (hkb : ∀ z ∉ closedBall (0 : Space) 1, k z = 0) {p : ST}
    (hp : basicNullSmooth k H u p ≠ 0) : ∃ z ∈ closedBall (0 : Space) 1, u (p.1, p.2 - H p.1 • z) ≠ 0 := by
  by_contra h
  push Not at h
  refine hp (integral_eq_zero_of_ae (.of_forall fun z ↦ ?_))
  by_cases hz : z ∈ closedBall (0 : Space) 1
  · simp only [h z hz, mul_zero, Pi.zero_apply]
  · simp only [hkb z hz, zero_mul, Pi.zero_apply]

/-- The spatial Fourier transform of the mollification. -/
theorem fourier_basicNullSmooth (hk : Continuous k) (hkb : ∀ z ∉ closedBall (0 : Space) 1, k z = 0)
    (hu : Continuous u) (huc : HasCompactSupport u) (t : ℝ) (ξ : Space) :
    𝓕 (fun y : Space ↦ ((basicNullSmooth k H u (t, y) : ℝ) : ℂ)) ξ =
      𝓕 (fun z : Space ↦ ((k z : ℝ) : ℂ)) (H t • ξ) * 𝓕 (fun y : Space ↦ ((u (t, y) : ℝ) : ℂ)) ξ := by
  let e (y : Space) : ℂ := Complex.exp ((↑(-2 * Real.pi * inner ℝ y ξ) : ℂ) * Complex.I)
  have he : Continuous e := by unfold e; fun_prop
  have hadd (x y : Space) : e (x + y) = e x * e y := by
    simp only [e, inner_add_left, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  let G (y z : Space) : ℂ := e y * ((k z : ℂ) * (u (t, y - H t • z) : ℂ))
  have hG : Continuous (uncurry G) := by unfold G uncurry; fun_prop
  let K : Set Space := Prod.snd '' tsupport u
  have hK : IsCompact K := huc.isCompact.image continuous_snd
  have hGc : HasCompactSupport (uncurry G) := by
    let S : Set (Space × Space) := (fun q : Space × Space ↦ (q.1 + H t • q.2, q.2)) ''
      (K ×ˢ closedBall (0 : Space) 1)
    have hS : IsCompact S := (hK.prod (isCompact_closedBall _ _)).image (by fun_prop)
    refine HasCompactSupport.intro hS fun q hq ↦ ?_
    by_contra h
    refine hq ⟨(q.1 - H t • q.2, q.2), ⟨?_, ?_⟩, by simp⟩
    · by_contra hy
      refine h ?_
      have : u (t, q.1 - H t • q.2) = 0 := by
        by_contra hu₀
        exact hy ⟨(t, q.1 - H t • q.2), subset_tsupport u hu₀, rfl⟩
      simp only [G, uncurry, this, Complex.ofReal_zero, mul_zero]
    · by_contra hy
      refine h ?_
      simp only [G, uncurry, hkb q.2 hy, Complex.ofReal_zero, zero_mul, mul_zero]
  have hGi : Integrable (uncurry G) ((volume : Measure Space).prod volume) :=
    hG.integrable_of_hasCompactSupport hGc
  simp only [Real.fourier_eq', smul_eq_mul]
  change ∫ y, e y * _ = _ * ∫ y, e y * _
  have h₁ (y : Space) : e y * ((basicNullSmooth k H u (t, y) : ℝ) : ℂ) = ∫ z, G y z := by
    simp only [basicNullSmooth, G]
    rw [← integral_complex_ofReal, ← integral_const_mul]
    simp only [Complex.ofReal_mul]
  simp only [h₁]
  rw [integral_integral_swap hGi, ← integral_mul_const]
  refine integral_congr_ae (.of_forall fun z ↦ ?_)
  dsimp only
  have h₂ : ∫ y, G y z = ∫ y, e (y + H t • z) * ((k z : ℂ) * (u (t, y) : ℂ)) := by
    rw [← integral_add_right_eq_self (fun y ↦ G y z) (H t • z)]
    simp only [G, add_sub_cancel_right]
  have h₃ : Complex.exp ((↑(-2 * Real.pi * inner ℝ z (H t • ξ)) : ℂ) * Complex.I) = e (H t • z) := by
    simp only [e, inner_smul_left, inner_smul_right]
    simp
  rw [h₂, h₃, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [hadd]
  ring

theorem hasCompactSupport_of_shift {v : ST → ℝ} (hH : Continuous H) (huc : HasCompactSupport u)
    (hv : ∀ p, v p ≠ 0 → ∃ z ∈ closedBall (0 : Space) 1, u (p.1, p.2 - H p.1 • z) ≠ 0) :
    HasCompactSupport v := by
  let S : Set ST := (fun q : ST × Space ↦ (q.1.1, q.1.2 + H q.1.1 • q.2)) ''
    (tsupport u ×ˢ closedBall (0 : Space) 1)
  have hS : IsCompact S := (huc.isCompact.prod (isCompact_closedBall _ _)).image (by fun_prop)
  refine HasCompactSupport.intro hS fun p hp ↦ ?_
  by_contra h
  obtain ⟨z, hz, huz⟩ := hv p h
  exact hp ⟨((p.1, p.2 - H p.1 • z), z), ⟨subset_tsupport u huz, hz⟩, by simp⟩

theorem integrable_slice {v : ST → ℝ} (hv : Continuous v) (hvc : HasCompactSupport v) (t : ℝ) :
    Integrable fun y : Space ↦ ((v (t, y) : ℝ) : ℂ) := by
  refine (Complex.continuous_ofReal.comp (hv.comp (by fun_prop : Continuous fun y : Space ↦
    (t, y)))).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.intro (hvc.isCompact.image continuous_snd) fun y hy ↦ ?_
  have : v (t, y) = 0 := by
    by_contra h
    exact hy ⟨(t, y), subset_tsupport v h, rfl⟩
  simp only [comp_apply, this, Complex.ofReal_zero]

/-- The function without its low frequencies: the difference with the average of the mollifications at the
scales `2⁻ʲ H(t)`, `j < N`. -/
@[expose] def basicNullCut (k : Space → ℝ) (N : ℕ) (H : ℝ → ℝ) (u : ST → ℝ) (p : ST) : ℝ :=
  u p - (N : ℝ)⁻¹ * ∑ j ∈ Finset.range N, basicNullSmooth k (fun t ↦ ((2 : ℝ) ^ j)⁻¹ * H t) u p

theorem contDiff_basicNullCut (hk : ContDiff ℝ ∞ k) (hkb : ∀ z ∉ closedBall (0 : Space) 1, k z = 0)
    (hH : ContDiff ℝ ∞ H) (hu : ContDiff ℝ ∞ u) (N : ℕ) : ContDiff ℝ ∞ (basicNullCut k N H u) :=
  hu.sub (contDiff_const.mul (ContDiff.sum fun _ _ ↦
    contDiff_basicNullSmooth hk hkb (contDiff_const.mul hH) hu))

theorem exists_of_basicNullCut_ne_zero (hkb : ∀ z ∉ closedBall (0 : Space) 1, k z = 0) {N : ℕ} {p : ST}
    (hp : basicNullCut k N H u p ≠ 0) :
    ∃ z ∈ closedBall (0 : Space) 1, u (p.1, p.2 - H p.1 • z) ≠ 0 := by
  by_contra h
  push Not at h
  have h₀ : u p = 0 := by simpa using h 0 (mem_closedBall_self zero_le_one)
  refine hp ?_
  have hs (j : ℕ) : basicNullSmooth k (fun t ↦ ((2 : ℝ) ^ j)⁻¹ * H t) u p = 0 := by
    by_contra hj
    obtain ⟨z, hz, huz⟩ := exists_of_basicNullSmooth_ne_zero hkb hj
    refine huz ?_
    have hc : ‖((2 : ℝ) ^ j)⁻¹‖ ≤ 1 := by
      rw [norm_inv, Real.norm_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
    have h₁ := h (((2 : ℝ) ^ j)⁻¹ • z) (mem_closedBall_zero_iff.mpr (by
      rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans (mem_closedBall_zero_iff.mp hz)))
    rwa [smul_smul, mul_comm (H p.1)] at h₁
  simp only [basicNullCut, hs, h₀, Finset.sum_const_zero, mul_zero, sub_zero]

theorem hasCompactSupport_basicNullCut (hkb : ∀ z ∉ closedBall (0 : Space) 1, k z = 0)
    (hH : Continuous H) (huc : HasCompactSupport u) (N : ℕ) : HasCompactSupport (basicNullCut k N H u) :=
  hasCompactSupport_of_shift hH huc fun _ hp ↦ exists_of_basicNullCut_ne_zero hkb hp

/-- The spatial Fourier transform of the cut function at time `t` is the one of `u` times
`1 - basicNullAverage φ N (H t • ξ)`, where `φ` is the Fourier transform of the kernel. -/
theorem fourier_basicNullCut (hk : ContDiff ℝ ∞ k) (hkb : ∀ z ∉ closedBall (0 : Space) 1, k z = 0)
    (hH : ContDiff ℝ ∞ H) (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) (N : ℕ) (t : ℝ) (ξ : Space) :
    𝓕 (fun y : Space ↦ ((basicNullCut k N H u (t, y) : ℝ) : ℂ)) ξ =
      (1 - basicNullAverage (𝓕 fun z : Space ↦ ((k z : ℝ) : ℂ)) N (H t • ξ)) *
        𝓕 (fun y : Space ↦ ((u (t, y) : ℝ) : ℂ)) ξ := by
  let e (y : Space) : ℂ := Complex.exp ((↑(-2 * Real.pi * inner ℝ y ξ) : ℂ) * Complex.I)
  have he : Continuous e := by unfold e; fun_prop
  have he₁ (y : Space) : ‖e y‖ ≤ 1 := (Complex.norm_exp_ofReal_mul_I _).le
  let S (j : ℕ) : ST → ℝ := basicNullSmooth k (fun t ↦ ((2 : ℝ) ^ j)⁻¹ * H t) u
  have hS (j : ℕ) : ContDiff ℝ ∞ (S j) := contDiff_basicNullSmooth hk hkb (contDiff_const.mul hH) hu
  have hSc (j : ℕ) : HasCompactSupport (S j) :=
    hasCompactSupport_of_shift (contDiff_const.mul hH).continuous huc fun _ hp ↦
      exists_of_basicNullSmooth_ne_zero hkb hp
  have hi {v : ST → ℝ} (hv : Continuous v) (hvc : HasCompactSupport v) :
      Integrable fun y : Space ↦ e y * ((v (t, y) : ℝ) : ℂ) :=
    (integrable_slice hv hvc t).bdd_mul he.aestronglyMeasurable (.of_forall he₁)
  have hF (j : ℕ) := fourier_basicNullSmooth (H := fun t ↦ ((2 : ℝ) ^ j)⁻¹ * H t) hk.continuous hkb
    hu.continuous huc t ξ
  simp only [Real.fourier_eq', smul_eq_mul] at hF ⊢
  change ∀ j, ∫ y, e y * ((S j (t, y) : ℝ) : ℂ) = _ * ∫ y, e y * ((u (t, y) : ℝ) : ℂ) at hF
  change ∫ y, e y * ((basicNullCut k N H u (t, y) : ℝ) : ℂ) = _ * ∫ y, e y * ((u (t, y) : ℝ) : ℂ)
  have h (y : Space) : e y * ((basicNullCut k N H u (t, y) : ℝ) : ℂ) =
      e y * ((u (t, y) : ℝ) : ℂ) - (N : ℂ)⁻¹ * ∑ j ∈ Finset.range N, e y * ((S j (t, y) : ℝ) : ℂ) := by
    simp only [basicNullCut, S, ← Finset.mul_sum]
    push_cast
    ring
  simp only [h]
  rw [integral_sub (hi hu.continuous huc)
      ((integrable_finsetSum _ fun j _ ↦ hi (hS j).continuous (hSc j)).const_mul _),
    integral_const_mul, integral_finsetSum _ fun j _ ↦ hi (hS j).continuous (hSc j)]
  simp only [hF, ← Finset.sum_mul, sub_mul, one_mul, basicNullAverage, Real.fourier_eq', smul_eq_mul,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast, smul_smul, mul_assoc]

end NLW
