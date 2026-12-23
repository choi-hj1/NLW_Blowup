module

public import NLW.Acoustic.BaseFamilyOuterBootReaction

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The outgoing estimate on the chart disks under the bootstrap bounds

Section 4.4, (4.31): both lines for solutions of the differentiated outgoing system on the disks of
(4.22), with the smooth weights about an arbitrary center. The coefficients enter only through
(4.20) and the time-dependent bounds of (4.26). The threshold for `R₀` is chosen before the one for
`ε`.
-/

public section

namespace NLW

open MeasureTheory Set

/-- The localized velocity norm on the chart disk of initial radius `r` about
`o`, with weight center `y`. -/
@[expose] noncomputable def bootSlabNorm {ι : Type*} [Fintype ι] (C ε R₀ r : ℝ) (o y : ℝ × ℝ)
    (n : ℕ) (t : ℝ) (u : BootPlane → ι → ℝ) : ℝ :=
  bootNorm bootMeasure n (bootLevel C ε R₀ r) (fun x ↦ -bootRadius o x.2) (bootWeight y) t u

/-- The localized gradient norm on the same chart disk. -/
@[expose] noncomputable def bootSlabNorm₂ {ι : Type*} [Fintype ι] (C ε R₀ r : ℝ) (o y : ℝ × ℝ)
    (n : ℕ) (t : ℝ) (u : BootPlane → Fin 2 → ι → ℝ) : ℝ :=
  bootNorm₂ bootMeasure n (bootLevel C ε R₀ r) (fun x ↦ -bootRadius o x.2) (bootWeight y) t u

/-- The disks of (4.22) in the chart. -/
@[expose] def bootSlabDisk (C ε R₀ r : ℝ) (o : ℝ × ℝ) (t : ℝ) : Set BootPlane :=
  {x | bootLevel C ε R₀ r t < -bootRadius o x.2}

/-- Section 4.4, (4.31). The constant `κ` bounds the slow transport and fixes the reach constant
`C`; the thresholds and `Q` depend only on the coefficient bounds, the bootstrap constant and
exponent, and the number of fields. They are uniform in the disk, the weight center, the cutoff and
the number `m` of scaled radial derivatives. -/
theorem exists_outgoing_slab_energy_estimates (ι : Type*) [Fintype ι] [DecidableEq ι] (N : ℕ)
    {B c C κ : ℝ} (hB : 0 ≤ B) (hc : 0 ≤ c) (hC : 4 ≤ C) (hCκ : 3 * κ ≤ C) :
    ∃ Q ≥ (0 : ℝ), ∃ Rmin ≥ (1 : ℝ), ∃ ε₁ > (0 : ℝ),
      ∀ {ε R₀ s : ℝ}, 0 < ε → ε ≤ ε₁ → Rmin ≤ R₀ → ε ^ 2 * R₀ < s → s ≤ 3 / 2 →
      ∀ {D : BootChart BootPlane BootLetter ι} {q : BootCoefficient BootPlane BootLetter ι}
        {k : Fin 2 → Fin 2 → ℝ} {m : ℕ} (o y : ℝ × ℝ) (r : ℝ) (n : ℕ), (∀ i v, |k i v| ≤ c) →
      D.IsSolution bootCurve (bootLift ε k) ε m (ε ^ 2 * R₀) s (bootSlabDisk C ε R₀ r o) →
      q.Represents D N B c ε R₀ s (bootSlabDisk C ε R₀ r o) →
      (∀ t ∈ Ioo (ε ^ 2 * R₀) s, ∀ x ∈ bootSlabDisk C ε R₀ r o t, ∀ i,
        |D.T t x (Sum.inr i)| ≤ κ / 2 * ε) →
      ∀ {F₀ : ℝ → BootPlane → ι → ℝ} {H₀ : ℝ → BootPlane → Fin 2 → ι → ℝ},
      D.IsSource c (ε ^ 2 * R₀) s (bootSlabDisk C ε R₀ r o) F₀ H₀ →
      let w := fun t ↦ bootSlabNorm C ε R₀ r o y n t (D.W t)
      let p := fun t ↦ bootSlabNorm₂ C ε R₀ r o y n t (D.P t)
      let f := fun t ↦ bootSlabNorm C ε R₀ r o y n t (F₀ t)
      let h := fun t ↦ bootSlabNorm₂ C ε R₀ r o y n t (H₀ t)
      (m = 0 → outgoingLowSize ε s (w s) (p s) ≤
        Q * outgoingLowSize ε (ε ^ 2 * R₀) (w (ε ^ 2 * R₀)) (p (ε ^ 2 * R₀)) +
          Q * ε⁻¹ ^ 2 * ∫ t in (ε ^ 2 * R₀)..s, f t / t + h t / √t) ∧
      (1 ≤ m → (ε ^ 3)⁻¹ * ((⨆ t : Icc (ε ^ 2 * R₀) s, √(t.val * w t ^ 2 + p t ^ 2)) +
          √(∫ t in (ε ^ 2 * R₀)..s, w t ^ 2)) ≤
        Q * ((ε ^ 3)⁻¹ * √(ε ^ 2 * R₀ * w (ε ^ 2 * R₀) ^ 2 + p (ε ^ 2 * R₀) ^ 2)) +
          Q * ((ε ^ 3)⁻¹ * √(∫ t in (ε ^ 2 * R₀)..s, f t ^ 2 + h t ^ 2))) := by
  obtain ⟨Q₀, hQ₀, Rmin, hRmin, ε₀, hε₀, hε₀', hcoef⟩ :=
    exists_bootCoefficient_bounds ι BootLetter N hB hc
  -- One constant dominates all coefficient bounds and the slow transport.
  let e := bootCoefficientConstant (Fintype.card ι) (Fintype.card BootLetter) c
  let c' := e + Q₀ + |κ|
  have he : 2 + 2 * c ≤ e := by
    dsimp only [e, bootCoefficientConstant]
    exact le_add_of_nonneg_right (by positivity)
  have hκ := abs_nonneg κ
  have hec : e ≤ c' := by dsimp only [c']; linarith only [hQ₀, hκ]
  have hQc : Q₀ ≤ c' := by dsimp only [c']; linarith only [he, hc, hκ]
  have hc₁ : 2 + 2 * c ≤ c' := he.trans hec
  have hc' : 0 ≤ c' := by linarith only [hc₁, hc]
  have hκc : κ / 2 ≤ c' := by
    dsimp only [c']
    linarith only [le_abs_self κ, he, hc, hQ₀, hκ]
  obtain ⟨Q₁, hQ₁, hlow⟩ := exists_bootChart_low_estimate (G := BootPlane) (J := BootLetter)
    (ι := ι) N hc' hC hCκ
  let Cb := bootBulkConstant (Fintype.card ι) (Fintype.card BootLetter) c' * (1 + 2 * c')
  have hCb : 0 ≤ Cb := by
    dsimp only [Cb, bootBulkConstant]
    positivity
  let Z := 6 * √(Real.exp ((6 * Cb + 16 * Cb ^ 2) * (3 / 2)))
  have hZ : 0 ≤ Z := by dsimp only [Z]; positivity
  refine ⟨Q₁ + Z * 2 + Z * √(4 * Cb ^ 2 + Cb / 2), by positivity, Rmin, hRmin,
    min ε₀ (1 / (16 * (Cb + 1))), by positivity, ?_⟩
  intro ε R₀ s hε hε' hR hs hs' D q k m o y r n hk hsol hq hslow F₀ H₀ hsource
    w p f h
  have hR₁ : 1 ≤ R₀ := hRmin.trans hR
  have hRp : 0 < R₀ := zero_lt_one.trans_le hR₁
  have hε1 : ε ≤ 1 := (hε'.trans (min_le_left _ _)).trans hε₀'
  have hsmall : Cb * ε ≤ 1 / 16 := by
    have h := (le_div_iff₀ (by positivity : 0 < 16 * (Cb + 1))).mp
      (hε'.trans (min_le_right _ _))
    linarith only [h, hε]
  have hd := isBootDisk_chart (s := s) (by linarith only [hC] : 0 ≤ C) hε hRp o r
  obtain ⟨hbd, htime⟩ := hcoef hε (hε'.trans (min_le_left _ _)) hR hs hs'
    (fun t ht ↦ (hd.level_deriv t ht).continuousAt.continuousWithinAt) hsol hq
  -- Enlarge the constant in all coefficient bounds.
  have hbd' : D.Bounds ε c' (ε ^ 2 * R₀) s (bootSlabDisk C ε R₀ r o) :=
    ⟨hbd.mass, hbd.form,
      fun t ht x hx i l ↦ ⟨(hbd.entry t ht x hx i l).1.trans hec,
        (hbd.entry t ht x hx i l).2.trans hec⟩,
      fun t ht x hx j ↦ (hbd.speed t ht x hx j).trans hec,
      fun t ht x hx j i l ↦ (hbd.cross t ht x hx j i l).trans hec,
      fun t ht x hx ↦ (hbd.reaction t ht x hx).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hec hε.le) (sq_nonneg _))⟩
  have hcc : c ≤ c' := by linarith only [hc₁, hc]
  have hsource' : D.IsSource c' (ε ^ 2 * R₀) s (bootSlabDisk C ε R₀ r o) F₀ H₀ :=
    ⟨hsource.cont_velocity, hsource.cont_gradient,
      fun t ht x hx ↦ (hsource.velocity t ht x hx).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right hcc (bootLen₂_nonneg _))),
      fun t ht x hx ↦ (hsource.gradient t ht x hx).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right hcc (bootLen_nonneg _)))⟩
  have hη (j : BootLetter) (v : Fin 2) : |bootLift ε k j v| ≤ c' := by
    rcases j with i | i
    · exact (hk i v).trans (by linarith only [hc₁, hc])
    · change |if i = v then ε else 0| ≤ c'
      split_ifs
      · rw [abs_of_pos hε]
        linarith only [hε1, hc₁, hc]
      · rw [abs_zero]
        exact hc'
  have hρ := isWeight_bootWeight (D := D) (k := k) hε (by linarith only [hc₁, hc] : 2 ≤ c')
    (fun t ht x hx i ↦ (hslow t ht x hx i).trans (mul_le_mul_of_nonneg_right hκc hε.le))
    (fun t ht x hx ↦ (hq.bound_d t ht x hx).1) y
  have hnormal := normalBound_chart (D := D) (k := k) (κ := κ) hε hslow
    (fun t ht x hx ↦ (hq.bound_d t ht x hx).1)
  constructor
  · intro hm
    subst hm
    rw [Nat.cast_zero] at hsol
    have hmain := hlow hε hR₁ hs.le hs' (μ := bootMeasure) hη hd hsol hbd' hnormal
      (fun t ht x hx ↦ by
        obtain ⟨_, h₁, h₂⟩ := htime t ht x hx
        have hL : 0 ≤ (1 + Real.log (t / (ε ^ 2 * R₀))) ^ N := by
          have := Real.log_nonneg
            ((one_le_div (mul_pos (sq_pos_of_pos hε) hRp)).mpr ht.1.le)
          positivity
        have hM : 0 ≤ R₀ ^ (1 / 8 : ℝ) := Real.rpow_nonneg hRp.le _
        exact ⟨h₁.trans (mul_le_mul_of_nonneg_right hQc (by positivity)),
          h₂.trans (mul_le_mul_of_nonneg_right hQc (by positivity))⟩) hρ hsource' n
    refine hmain.trans ?_
    have hI : 0 ≤ ∫ t in (ε ^ 2 * R₀)..s, f t / t + h t / √t :=
      intervalIntegral.integral_nonneg hs.le fun t ht ↦ by
        have ht₀ : 0 ≤ t := (mul_pos (sq_pos_of_pos hε) hRp).le.trans ht.1
        have hf : 0 ≤ f t := Real.sqrt_nonneg _
        have hh : 0 ≤ h t := Real.sqrt_nonneg _
        positivity
    have hX : 0 ≤ outgoingLowSize ε (ε ^ 2 * R₀) (w (ε ^ 2 * R₀)) (p (ε ^ 2 * R₀)) := by
      unfold outgoingLowSize
      positivity
    have hle : Q₁ ≤ Q₁ + Z * 2 + Z * √(4 * Cb ^ 2 + Cb / 2) := by
      have h₁ : 0 ≤ Z * √(4 * Cb ^ 2 + Cb / 2) := by positivity
      linarith only [h₁, hZ]
    exact add_le_add (mul_le_mul_of_nonneg_right hle hX) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hle (by positivity)) hI)
  · intro hm
    have hmain := hsol.high_estimate (μ := bootMeasure) hm hε hRp hs.le hc' hη hC hCκ hd hbd'
      hnormal (fun t ht x hx ↦ (htime t ht x hx).1) hρ hsource' hsmall n
    refine hmain.trans ?_
    have hexp : 6 * √(Real.exp ((6 * Cb + 16 * Cb ^ 2) * (s - ε ^ 2 * R₀))) ≤ Z := by
      refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left ?_ (by positivity)))) (by norm_num)
      linarith only [hs', mul_pos (sq_pos_of_pos hε) hRp]
    set X := (ε ^ 3)⁻¹ * √(ε ^ 2 * R₀ * w (ε ^ 2 * R₀) ^ 2 + p (ε ^ 2 * R₀) ^ 2)
    set I := (ε ^ 3)⁻¹ * √(∫ t in (ε ^ 2 * R₀)..s, f t ^ 2 + h t ^ 2)
    have hX : 0 ≤ X := by positivity
    have hI : 0 ≤ I := by positivity
    set S := √(4 * Cb ^ 2 + Cb / 2)
    have hS : 0 ≤ S := Real.sqrt_nonneg _
    refine (mul_le_mul_of_nonneg_right hexp
      (add_nonneg (mul_nonneg zero_le_two hX) (mul_nonneg hS hI))).trans ?_
    have h₁ : 0 ≤ (Q₁ + Z * S) * X := by positivity
    have h₂ : 0 ≤ (Q₁ + Z * 2) * I := by positivity
    linarith only [h₁, h₂]

end NLW
