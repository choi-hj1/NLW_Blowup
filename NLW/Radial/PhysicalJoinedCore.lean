module

public import NLW.Radial.BallBudget
public import NLW.Radial.MatchedTraceFlux
public import NLW.Radial.MatchedBallPair
public import NLW.Radial.JoinedEnergyInverse
public import NLW.Radial.ConjugationCoefficients
public import NLW.Radial.BallIntegrability

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Physical matched modes and the radial multiplier weight

Regular ball shots and their shell continuations realize both separated
forcing sums with a common radial derivative and zero outer trace. The
physical source map has dense range. The radial multiplier estimates use
the clock tail, the regular part of the amplitude, and axis Taylor bounds.
-/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Interval Topology

namespace NLW

/-- Interpolate a constant axis rate with the decreasing clock rate. -/
@[expose] noncomputable def joinedClockRate (ε B : ℝ) (ξ A : ℝ → ℝ) (r : ℝ) : ℝ :=
  2 * B - Real.smoothTransition (4 * ξ r - 1) * (2 * B - ((2 - ε ^ 3) * A r + ε ^ 5))

/-- Below the first cutoff the clock rate equals the axis rate. -/
theorem joinedClockRate_of_le {ε B r : ℝ} {ξ A : ℝ → ℝ} (hr : ξ r ≤ 1 / 4) :
    joinedClockRate ε B ξ A r = 2 * B := by
  rw [joinedClockRate, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul, sub_zero]

/-- Above the second cutoff the clock rate is affine in the clock Jacobian. -/
theorem joinedClockRate_of_ge {ε B r : ℝ} {ξ A : ℝ → ℝ} (hr : 1 / 2 ≤ ξ r) :
    joinedClockRate ε B ξ A r = (2 - ε ^ 3) * A r + ε ^ 5 := by
  rw [joinedClockRate, Real.smoothTransition.one_of_one_le (by linarith), one_mul, sub_sub_cancel]

/-- The interpolated rate has the common differentiability of the clock and its Jacobian. -/
theorem contDiff_joinedClockRate {ε B : ℝ} {ξ A : ℝ → ℝ} {n : ℕ∞}
    (hξ : ContDiff ℝ n ξ) (hA : ContDiff ℝ n A) :
    ContDiff ℝ n (joinedClockRate ε B ξ A) :=
  contDiff_const.sub ((Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul hξ).sub contDiff_const)).mul
    (contDiff_const.sub ((contDiff_const.mul hA).add contDiff_const)))

/-- A nonincreasing tail below the axis value stays nonincreasing through the cutoff. -/
theorem antitone_joinedClockRate {ε B : ℝ} {ξ A : ℝ → ℝ}
    (hξ : Monotone ξ) (hA : Antitone A) (hε : 0 ≤ 2 - ε ^ 3)
    (hB : ∀ r, (2 - ε ^ 3) * A r + ε ^ 5 ≤ 2 * B) :
    Antitone (joinedClockRate ε B ξ A) := by
  intro r s hrs
  apply sub_le_sub_left
  apply mul_le_mul
  · exact Real.smoothTransition.monotone (by linarith only [hξ hrs])
  · exact sub_le_sub_left
      (add_le_add_left (mul_le_mul_of_nonneg_left (hA hrs) hε) _) _
  · exact sub_nonneg.mpr (hB r)
  · exact Real.smoothTransition.nonneg _

/-- Integration in the clock, with Jacobian `A`, gives the exact affine tail. -/
theorem integral_joinedClockRate_tail {ε B r rc : ℝ} {ξ A : ℝ → ℝ}
    (hr : r ≤ rc) (hξ : ∀ u ∈ Icc r rc, HasDerivAt ξ (A u) u)
    (hA : ContinuousOn A (Icc r rc)) (hcut : ∀ u ∈ Icc r rc, 1 / 2 ≤ ξ u) :
    (∫ u in r..rc, joinedClockRate ε B ξ A u) =
      (2 - ε ^ 3) * (ξ rc - ξ r) + ε ^ 5 * (rc - r) := by
  have hAu : ContinuousOn A (uIcc r rc) := by rwa [uIcc_of_le hr]
  have hξu : ∀ u ∈ uIcc r rc, HasDerivAt ξ (A u) u := by rwa [uIcc_of_le hr]
  rw [intervalIntegral.integral_congr (fun u hu => joinedClockRate_of_ge
    (hcut u (uIcc_of_le hr ▸ hu))),
    intervalIntegral.integral_add (hAu.intervalIntegrable.const_mul _) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hξu hAu.intervalIntegrable]
  ring

/-- The full tail differs from twice the hyperbolic length by the two small
affine corrections and a bounded contribution from the interpolation region. -/
theorem abs_integral_joinedClockRate_sub_clock {ε B r rc : ℝ} {ξ A : ℝ → ℝ}
    (hr : r ∈ Icc 0 rc) (hε : ε ∈ Icc 0 1) (hB : B ∈ Icc 0 2)
    (hξ : Monotone ξ) (hξ₀ : ξ 0 = 0) (hξc : 1 / 2 ≤ ξ rc)
    (hA : Continuous A) (hclock : ∀ u, HasDerivAt ξ (A u) u)
    (hA₀ : ∀ u ∈ Icc 0 rc, A u ∈ Icc 0 1)
    (hcenter : ∀ u ∈ Icc 0 rc, ξ u ≤ 1 / 2 → 1 / 2 ≤ A u) :
    |(∫ u in r..rc, joinedClockRate ε B ξ A u) - 2 * (ξ rc - ξ r)| ≤
      4 + ε ^ 3 * ξ rc + ε ^ 5 * rc := by
  let γ := joinedClockRate ε B ξ A
  have hξcont : Continuous ξ := continuous_iff_continuousAt.mpr fun u => (hclock u).continuousAt
  have hγ : Continuous γ := by
    unfold γ joinedClockRate
    exact continuous_const.sub ((Real.smoothTransition.continuous.comp
      ((continuous_const.mul hξcont).sub continuous_const)).mul
      (continuous_const.sub ((continuous_const.mul hA).add continuous_const)))
  have hε3 : 0 ≤ ε ^ 3 := pow_nonneg hε.1 _
  have hε5 : 0 ≤ ε ^ 5 := pow_nonneg hε.1 _
  have hε3' : ε ^ 3 ≤ 1 := pow_le_one₀ hε.1 hε.2
  have hε5' : ε ^ 5 ≤ 1 := pow_le_one₀ hε.1 hε.2
  have htail (s : ℝ) (hs : s ∈ Icc 0 rc) (hs' : 1 / 2 ≤ ξ s) :
      |(∫ u in s..rc, γ u) - 2 * (ξ rc - ξ s)| ≤ ε ^ 3 * ξ rc + ε ^ 5 * rc := by
    rw [integral_joinedClockRate_tail hs.2 (fun u _ => hclock u) hA.continuousOn
      (fun u hu => hs'.trans (hξ hu.1))]
    rw [show (2 - ε ^ 3) * (ξ rc - ξ s) + ε ^ 5 * (rc - s) - 2 * (ξ rc - ξ s) =
      -(ε ^ 3 * (ξ rc - ξ s)) + ε ^ 5 * (rc - s) by ring]
    have hξs : 0 ≤ ξ s := hξ₀ ▸ hξ hs.1
    exact (abs_add_le _ _).trans (by
      rw [abs_neg, abs_of_nonneg (mul_nonneg hε3 (sub_nonneg.mpr (hξ hs.2))),
        abs_of_nonneg (mul_nonneg hε5 (sub_nonneg.mpr hs.2))]
      exact add_le_add (mul_le_mul_of_nonneg_left (sub_le_self _ hξs) hε3)
        (mul_le_mul_of_nonneg_left (sub_le_self _ hs.1) hε5))
  by_cases hcut : 1 / 2 ≤ ξ r
  · linarith only [htail r hr hcut]
  · obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc hr.2 hξcont.continuousOn
      (show (1 / 2 : ℝ) ∈ Icc (ξ r) (ξ rc) from ⟨le_of_not_ge hcut, hξc⟩)
    have hseg : Icc r s ⊆ Icc 0 rc := Icc_subset_Icc hr.1 hs.2
    have hcenter' (u : ℝ) (hu : u ∈ Icc r s) : 1 / 2 ≤ A u :=
      hcenter u (hseg hu) ((hξ hu.2).trans_eq hs')
    have hchange : (∫ u in r..s, A u) = ξ s - ξ r :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hclock u) (hA.intervalIntegrable _ _)
    have hlength := intervalIntegral.integral_mono_on (μ := volume) hs.1
      (f := fun _ => (1 / 2 : ℝ)) (g := A) intervalIntegrable_const
      (hA.intervalIntegrable _ _) hcenter'
    rw [intervalIntegral.integral_const, smul_eq_mul, hchange, hs'] at hlength
    have hξr : 0 ≤ ξ r := hξ₀ ▸ hξ hr.1
    have hlocal : |(∫ u in r..s, γ u) - 2 * (ξ s - ξ r)| ≤ 4 := by
      rw [← hchange, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub (hγ.intervalIntegrable _ _)
          ((hA.intervalIntegrable _ _).const_mul _)]
      apply (intervalIntegral.abs_integral_le_integral_abs hs.1).trans
      have hm := intervalIntegral.integral_mono_on (μ := volume) hs.1
        (f := fun u => |γ u - 2 * A u|) (g := fun _ => (4 : ℝ))
        ((hγ.sub (continuous_const.mul hA)).abs.intervalIntegrable _ _) intervalIntegrable_const
        (fun u hu => by
          let χ := Real.smoothTransition (4 * ξ u - 1)
          have hχ : χ ∈ Icc 0 1 :=
            ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
          have hAu := hA₀ u (hseg hu)
          have hgu : γ u = (1 - χ) * (2 * B) + χ * ((2 - ε ^ 3) * A u + ε ^ 5) := by
            unfold γ joinedClockRate χ
            ring
          have hlow : 0 ≤ γ u := by
            rw [hgu]
            exact add_nonneg (mul_nonneg (sub_nonneg.mpr hχ.2) (by linarith only [hB.1]))
              (mul_nonneg hχ.1 (add_nonneg
                (mul_nonneg (by linarith only [hε3']) hAu.1) hε5))
          have hhigh : γ u ≤ 4 := by
            rw [hgu]
            have hb : 2 * B ≤ 4 := by linarith only [hB.2]
            have ht : (2 - ε ^ 3) * A u + ε ^ 5 ≤ 4 := by
              nlinarith only [hAu.2, hε5', mul_nonneg hε3 hAu.1]
            have ho := add_le_add (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hχ.2))
              (mul_le_mul_of_nonneg_left ht hχ.1)
            linarith only [ho]
          exact abs_le.mpr ⟨by linarith only [hlow, hAu.2], by linarith only [hhigh, hAu.1]⟩)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hm
      exact hm.trans (by linarith only [hlength, hξr])
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hγ.intervalIntegrable r s) (hγ.intervalIntegrable s rc)]
    rw [show (∫ u in r..s, γ u) + (∫ u in s..rc, γ u) - 2 * (ξ rc - ξ r) =
      ((∫ u in r..s, γ u) - 2 * (ξ s - ξ r)) +
        ((∫ u in s..rc, γ u) - 2 * (ξ rc - ξ s)) by ring]
    exact (abs_add_le _ _).trans ((add_le_add hlocal
      (htail s ⟨hr.1.trans hs.1, hs.2⟩ hs'.ge)).trans_eq (by ring))

/-- Normalization, the clock exponential, and a bounded regular amplitude
give a two-sided physical density comparison with explicit constants. -/
theorem joined_physical_density_comparison
    {R ε lam K rc r E lo hi d : ℝ} {ξ γ z : ℝ → ℝ}
    (hlam : 0 ≤ lam) (hz : 0 ≤ z r)
    (hclock : |(∫ u in r..rc, γ u) - 2 * (ξ rc - ξ r)| ≤ E)
    (hnorm : lo * K ≤ R ^ 2 * ε ^ 2 * Real.exp (-2 * ξ rc) ∧
      R ^ 2 * ε ^ 2 * Real.exp (-2 * ξ rc) ≤ hi * K)
    {m M : ℝ} (hm : 0 ≤ m)
    (hamp : m ≤ d * Real.exp (ξ r) / Real.sinh (ξ r) ∧
      d * Real.exp (ξ r) / Real.sinh (ξ r) ≤ M) :
    let ρ := radialWeightRho z r
    let density := R ^ 2 * radialWeight (lam * ε ^ 2 / 2) rc z γ r * d ^ 2 /
      Real.sinh (ξ r) ^ 2
    (lo * (lam * K) * m ^ 2 * Real.exp (-E) / 2) * ρ ≤ density ∧
      density ≤ (hi * (lam * K) * M ^ 2 * Real.exp E / 2) * ρ := by
  intro ρ density
  let W := R ^ 2 * ε ^ 2 * Real.exp (-2 * ξ rc)
  let D := d * Real.exp (ξ r) / Real.sinh (ξ r)
  let η := (∫ u in r..rc, γ u) - 2 * (ξ rc - ξ r)
  have hD : 0 ≤ D := hm.trans hamp.1
  have hρ : 0 ≤ ρ := inv_nonneg.mpr (by linarith only [hz])
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hhi : 0 ≤ hi * K := hW.trans hnorm.2
  have hnorm₁ : lo * K ≤ W := hnorm.1
  have hnorm₂ : W ≤ hi * K := hnorm.2
  have hη : -E ≤ -η ∧ -η ≤ E := ⟨neg_le_neg (abs_le.mp hclock).2,
    by linarith only [(abs_le.mp hclock).1]⟩
  have hid : density = W * D ^ 2 * Real.exp (-η) * (lam / 2 * ρ) := by
    dsimp only [density, W, D, η, radialWeight, ρ]
    rw [div_pow, mul_pow, ← Real.exp_natCast_mul]
    have hex : Real.exp (-2 * ξ rc) * Real.exp (↑(2 : ℕ) * ξ r) *
        Real.exp (-((∫ u in r..rc, γ u) - 2 * (ξ rc - ξ r))) =
        Real.exp (-(∫ u in r..rc, γ u)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      push_cast
      ring
    calc
      _ = (R ^ 2 * ε ^ 2 * (d ^ 2 / Real.sinh (ξ r) ^ 2)) *
          Real.exp (-(∫ u in r..rc, γ u)) * (lam / 2 * radialWeightRho z r) := by ring
      _ = _ := by rw [← hex]; ring
  have hscale : 0 ≤ lam / 2 * ρ := mul_nonneg (div_nonneg hlam (by norm_num)) hρ
  rw [hid]
  constructor
  · calc
      _ = (lo * K * m ^ 2 * Real.exp (-E)) * (lam / 2 * ρ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul hnorm₁ (pow_le_pow_left₀ hm hamp.1 2)
          (sq_nonneg _) hW) (Real.exp_le_exp.mpr hη.1)
          (Real.exp_nonneg _) (mul_nonneg hW (sq_nonneg _))) hscale
  · calc
      _ ≤ (hi * K * M ^ 2 * Real.exp E) * (lam / 2 * ρ) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul hnorm₂ (pow_le_pow_left₀ hD hamp.2 2) (sq_nonneg _) hhi)
            (Real.exp_le_exp.mpr hη.2) (Real.exp_nonneg _) (mul_nonneg hhi (sq_nonneg _))) hscale
      _ = _ := by ring

/-- Removing `sinh ξ * exp (-ξ)` from the normalized ball amplitude leaves
a regular exponential primitive. In particular the singular logarithmic
derivative at the axis cancels before estimating the density. -/
theorem radialConjugationAmplitude_regular_ratio
    {α r rc : ℝ} {ξ A q : ℝ → ℝ} (hr : r ≤ rc)
    (hξ : ∀ u ∈ Icc r rc, 0 < ξ u) (hA : ContinuousOn A (Icc r rc))
    (hclock : ∀ u ∈ Icc r rc, HasDerivAt ξ (A u) u)
    (hq : ∀ u ∈ Icc r rc, q u =
      (1 - A u) * Real.coth (ξ u) + A u - radialConjugationB α) :
    radialConjugationAmplitude α rc ξ r * Real.exp (ξ r) / Real.sinh (ξ r) =
      (Real.exp (ξ rc) / Real.sinh (ξ rc)) * Real.exp (-(∫ u in r..rc, q u)) := by
  have hξc : ContinuousOn ξ (Icc r rc) :=
    fun u hu => (hclock u hu).continuousAt.continuousWithinAt
  have hct : ContinuousOn (Real.coth ∘ ξ) (Icc r rc) := by
    have he : Real.coth = fun x => Real.cosh x / Real.sinh x :=
      funext Real.coth_eq_cosh_div_sinh
    have hct : ContinuousOn Real.coth (Ioi (0 : ℝ)) := by
      rw [he]
      exact Real.continuous_cosh.continuousOn.div Real.continuous_sinh.continuousOn
        (fun _ hu => (Real.sinh_pos_iff.mpr hu).ne')
    exact hct.comp hξc (fun u hu => hξ u hu)
  have hqc : ContinuousOn q (Icc r rc) :=
    (((continuousOn_const.sub hA).mul hct).add hA |>.sub continuousOn_const).congr hq
  have hlog (u : ℝ) (hu : u ∈ Icc r rc) :
      HasDerivAt (fun y => Real.log (Real.sinh (ξ y)) - ξ y)
        (A u * Real.coth (ξ u) - A u) u := by
    have hs := Real.sinh_pos_iff.mpr (hξ u hu)
    have hd := (((Real.hasDerivAt_sinh (ξ u)).comp u (hclock u hu)).log hs.ne').sub (hclock u hu)
    rw [Real.coth_eq_cosh_div_sinh, ← mul_div_assoc, mul_comm (A u)]
    exact hd
  have hi : IntervalIntegrable (fun u => A u * Real.coth (ξ u) - A u) volume r rc :=
    ((hA.mul hct).sub hA).intervalIntegrable_of_Icc hr
  have hprim := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => hlog u (uIcc_of_le hr ▸ hu)) hi
  have heq : (∫ u in r..rc, radialConjugationLogRate α (ξ u)) =
      (∫ u in r..rc, (A u * Real.coth (ξ u) - A u)) + ∫ u in r..rc, q u := by
    rw [← intervalIntegral.integral_add hi (hqc.intervalIntegrable_of_Icc hr)]
    apply intervalIntegral.integral_congr
    intro u hu
    change radialConjugationLogRate α (ξ u) = A u * Real.coth (ξ u) - A u + q u
    rw [radialConjugationLogRate, hq u (uIcc_of_le hr ▸ hu)]
    ring
  have hs₁ := Real.sinh_pos_iff.mpr (hξ r ⟨le_rfl, hr⟩)
  have hs₂ := Real.sinh_pos_iff.mpr (hξ rc ⟨hr, le_rfl⟩)
  rw [radialConjugationAmplitude, radialConjugationLogAmplitude,
    intervalIntegral.integral_symm (f := fun u => radialConjugationLogRate α (ξ u)) r rc,
    heq, hprim]
  rw [show -(Real.log (Real.sinh (ξ rc)) - ξ rc -
      (Real.log (Real.sinh (ξ r)) - ξ r) + (∫ u in r..rc, q u)) =
      (ξ rc - Real.log (Real.sinh (ξ rc))) +
      (Real.log (Real.sinh (ξ r)) - ξ r) - (∫ u in r..rc, q u) by ring,
    Real.exp_sub, Real.exp_add, Real.exp_sub, Real.exp_sub,
    Real.exp_log hs₁, Real.exp_log hs₂, Real.exp_neg]
  field_simp [(Real.exp_pos (ξ r)).ne', hs₁.ne']

/-- One regular real Fourier–harmonic Dirichlet solution, with its complex
amplitudes and physical equations in the two representations. -/
structure PhysicalJoinedDirichletMode
    (ε α a R K Rstar : ℝ) (v : ℝ → ℝ) (c : OuterCoefficients)
    (m : ℤ × ℤ) (Ω : ℝ × ℝ) (l : ℕ) (Y : Space → ℝ) (h g : ℝ → ℂ) where
  center : ℂ
  ballAmplitude : ℝ → ℂ
  ballSlope : ℝ → ℂ
  shellAmplitude : ℝ → ℂ
  shellFlux : ℝ → ℂ
  regular : IsComplexRegularCenterSolution l R center h
    (ballFourierC₁ α (matchedBallFrequency m Ω ε) v)
    (ballFourierC₀ l α (matchedBallFrequency m Ω ε) v) ballAmplitude ballSlope
  matched : IsMatchedShellMode l (matchedBallFrequency m Ω ε) R
    (radialConjugationLogRate α R / radialA α (v R))
    (radialConjugationShiftRate α (v R) / radialA α (v R)) ε K a c.xc c.P
    (shellFourierDrift ε (matchedBallFrequency m Ω ε) c.k c.B)
    (shellFourierPotential l Rstar c.b c.q) g ballAmplitude ballSlope shellAmplitude shellFlux
  dirichlet : shellAmplitude a = 0
  smoothShell : ContDiffOn ℝ ∞ shellAmplitude (Icc a c.xc)
  smoothFlux : ContDiffOn ℝ ∞ shellFlux (Icc a c.xc)
  smoothBall : ContDiffOn ℝ ∞ (fun z : ℝ × Space =>
    acousticModePair (matchedBallFrequency m Ω ε) Y ballAmplitude z.1 z.2)
      (univ ×ˢ Metric.ball 0 R)
  ballEquation : ∀ t y, y ∈ Metric.ball (0 : Space) R →
    acousticCartesianBallOperator α v
      (acousticModePair (matchedBallFrequency m Ω ε) Y ballAmplitude) t y =
        acousticModePair (matchedBallFrequency m Ω ε) Y
          (fun r => radialA α (v r) • h r) t y
  shellEquation : ∀ t x, x ∈ Icc a c.xc → ∀ y,
    acousticShellOperator (Icc a c.xc) ε c.k c.B Rstar c.P c.b c.q
      (acousticShellPair (ε * matchedBallFrequency m Ω ε) Y shellAmplitude) t x y =
        acousticShellPair (ε * matchedBallFrequency m Ω ε) Y g t x y

section PhysicalShot
variable {ε ℓ α a rc T L : ℝ} {v ξ d H : ℝ → ℝ}

local notation "c" => radialOuterCoefficients ε ℓ α v
local notation "R" => ξ rc
local notation "K" => radialCut ε
local notation "A" => (fun y => radialA α (v y))
local notation "Rstar" => radialOuterRadius ε ℓ α
local notation "κ" => radialKappa α (ε ^ 2 * ℓ)
local notation "χ" => (fun y => (κ y - 1) / ε)

/-- Physical matched Dirichlet modes with a regular divided ball forcing and an
independently prescribed shell forcing that has the correct overlap transition. -/
theorem exists_physical_joined_dirichlet_mode
    (m : ℤ × ℤ) (Ω : ℝ × ℝ) {l : ℕ} {Y : Space → ℝ} (hY : IsSolidHarmonic l Y)
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1)
    (hscale : α * (ε ^ 2 * ℓ) * K < 1) (hK : 1 / 2 ≤ K)
    (hξ₁ : 0 < radialXi α (ε ^ 2 * ℓ) 1) (hξc : R = radialXi α (ε ^ 2 * ℓ) K)
    (hc : rc ∈ Ioo 0 T) (hL : 0 < L)
    (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v)
    (hvp : ∀ y, 0 < y → 0 < v y ∧ v y < 1 - α)
    (hξ : ContDiff ℝ 1 ξ) (hξ₀ : ξ 0 = 0) (hξpos : MapsTo ξ (Ioo 0 T) (Ioi 0))
    (hξL : MapsTo ξ (Icc 0 rc) (Ioo (-L) L))
    (hden : ∀ y ∈ Icc (-L) L, 1 - v y ^ 2 ≠ 0)
    (hA : ∀ y ∈ Icc (-L) L, A y ≠ 0)
    (hdenClock : ∀ r ∈ Icc 0 T, 1 - v (ξ r) ^ 2 ≠ 0)
    (hclock : ∀ r ∈ Ioo 0 T, HasDerivAt ξ (A (ξ r)) r)
    (hode : ∀ r ∈ Ioo 0 T, A (ξ r) * deriv v (ξ r) =
      2 * (1 - α) - 2 * v (ξ r) * Real.coth (ξ r))
    (ha : a < (c).xc)
    (hcoeff : ∀ x ∈ Icc a (c).xc, ContDiffAt ℝ ∞ (c).P x ∧ ContDiffAt ℝ ∞ (c).b x ∧
      ContDiffAt ℝ ∞ (c).q x ∧ 0 < (c).P x ∧ 0 ≤ (c).b x)
    {h g : ℝ → ℂ} (hh : ContDiffOn ℝ ∞ h (Icc (-R) R)) (he : Function.Even h)
    (hg : ContDiffOn ℝ ∞ g (Icc a (c).xc))
    (hd₀ : d R = 1) (hH₀ : H R = 0)
    (hd : HasDerivWithinAt d (radialConjugationLogRate α R / A R) (Icc (-R) R) R)
    (hH : HasDerivWithinAt H (radialConjugationShiftRate α (v R) / A R) (Icc (-R) R) R)
    {O outer : Set ℝ} (houter : outer ⊆ Ici R)
    (homap : MapsTo χ outer (Icc a (c).xc)) (hmap : MapsTo χ O (Icc a (c).xc))
    (hsource : EqOn (g ∘ χ)
      (ballToShellModeSource ε (matchedBallFrequency m Ω ε) κ d H
        (fun y => A y * (y : ℂ) ^ l * h y)) O) :
    let ν := matchedBallFrequency m Ω ε
    ∃ solution : PhysicalJoinedDirichletMode ε α a R K Rstar v c m Ω l Y h g,
      ∀ θ : OuterTorus, ∀ y : UnitSphere,
        let left := fun r => ballToShellModeFactor ν d H r * ((r : ℂ) ^ l * solution.ballAmplitude r)
        matchedTorusPair m θ (Y y) (solution.shellAmplitude (χ R)) = matchedTorusPair m θ (Y y) (left R) ∧
        HasDerivWithinAt
          (fun r => matchedTorusPair m θ (Y y) (if r ≤ R then left r else solution.shellAmplitude (χ r)))
          (matchedTorusPair m θ (Y y)
            (ballToShellModeSlope l ν R (radialConjugationLogRate α R / A R)
              (radialConjugationShiftRate α (v R) / A R) (solution.ballAmplitude R) (solution.ballSlope R)))
          (Icc (-R) R ∪ outer) R := by
  intro ν
  have hR : 0 < R := hξpos hc
  have hK₀ : 0 < K := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hK
  have hκ : κ R = K := by
    rw [hξc, radialKappa_radialXi hα (by positivity : 0 < ε ^ 2 * ℓ) hK₀]
  have hRL : R ≤ L := (hξL ⟨hc.1.le, le_rfl⟩).2.le
  have hsub : Icc (-R) R ⊆ Icc (-L) L := Icc_subset_Icc (neg_le_neg hRL) hRL
  have hP₀ : ∀ x ∈ Icc a (c).xc, (c).P x ≠ 0 := fun x hx => (hcoeff x hx).2.2.2.1.ne'
  have htrace := exists_matchedBallShellMode_unit_trace (l := l) (ν := ν)
    hε hℓ hα hα₁ hscale hK hξ₁ hξc hc hL hv ho hvp hξ hξ₀ hξpos
    hξL hden hA hdenClock hclock hode ha.le
    (fun x hx => ⟨(hcoeff x hx).1, (hcoeff x hx).2.1.continuousAt,
      (hcoeff x hx).2.2.1.continuousAt, (hcoeff x hx).2.2.2⟩)
  have hd' : HasDerivWithinAt d ((Real.cosh R / Real.sinh R - (c).B) / A R)
      (Icc (-R) R) R := by
    simpa only [radialConjugationLogRate, Real.coth_eq_cosh_div_sinh, radialOuterCoefficients] using hd
  obtain ⟨z, u, p, F, J, hu, hmat, hz, hF, hJ, hball, hballEq, _, hseam⟩ :=
    exists_physical_matchedBallPair m Ω hY hR hε.ne' hK₀.ne' hκ ha hv ho
      (fun x hx => hden x (hsub hx)) (fun x hx => hA x (hsub hx)) hh he
      (fun x hx => (hcoeff x hx).1.contDiffWithinAt) hP₀
      (fun x hx => (hcoeff x hx).2.1.contDiffWithinAt)
      (fun x hx => (hcoeff x hx).2.2.1.contDiffWithinAt)
      hg hd₀ hH₀ hd' hH houter homap hmap hsource
      (by simpa only [radialConjugationLogRate, Real.coth_eq_cosh_div_sinh,
        radialOuterCoefficients, radialConjugationShiftRate] using htrace)
  refine ⟨⟨z, u, p, F, J, hu, ?_, hz, hF, hJ, hball, hballEq, ?_⟩, ?_⟩
  · simpa only [radialConjugationLogRate, Real.coth_eq_cosh_div_sinh,
      radialOuterCoefficients, radialConjugationShiftRate] using hmat
  · intro t x hx y
    exact hmat.shell.acousticShellPair_equation hY ha hP₀ t x hx y
  · simpa only [radialConjugationLogRate, Real.coth_eq_cosh_div_sinh,
      radialOuterCoefficients, radialConjugationShiftRate] using hseam

end PhysicalShot

/-- The real linear space generated by pairs of finite forcing sums. -/
abbrev JoinedSeparatedCombinations (R a xc : ℝ) :=
  ((BallForcingMode R →₀ ℂ) × (ShellForcingMode a xc →₀ ℂ)) →₀ ℝ

/-- The physical source of a linear combination of separated forcing pairs. -/
noncomputable def joinedSeparatedSourceLinear {R a xc S : ℝ}
    (ρb : C(BallForcingDomain R, ℝ)) (ρx : C(UnitSphere, ℝ))
    {A : ℝ → ℂ} (hA : ContinuousOn A (Icc 0 R)) :
    JoinedSeparatedCombinations R a xc →ₗ[ℝ] JoinedL2Source R a xc S ρb ρx :=
  Finsupp.lsum ℝ fun p => (LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight
    (joinedSeparatedSource ρb ρx hA p.1 p.2)

/-- The source of one generating pair is its physical `L²` representative. -/
theorem joinedSeparatedSourceLinear_single {R a xc S : ℝ}
    (ρb : C(BallForcingDomain R, ℝ)) (ρx : C(UnitSphere, ℝ))
    {A : ℝ → ℂ} (hA : ContinuousOn A (Icc 0 R))
    (cb : BallForcingMode R →₀ ℂ) (cx : ShellForcingMode a xc →₀ ℂ) :
    joinedSeparatedSourceLinear (S := S) ρb ρx hA (Finsupp.single (cb, cx) 1) =
      joinedSeparatedSource ρb ρx hA cb cx := by
  rw [joinedSeparatedSourceLinear, Finsupp.lsum_single]
  exact one_smul ℝ _

/-- The concrete separated source map has dense range in the two physical
source norms. -/
theorem denseRange_joinedSeparatedSourceLinear {R a xc S : ℝ}
    (ρb : C(BallForcingDomain R, ℝ)) (ρx : C(UnitSphere, ℝ))
    {A : ℝ → ℂ} (hA : ContDiffOn ℝ ∞ A (Icc 0 R))
    (hA₀ : ∀ r ∈ Icc 0 R, A r ≠ 0) :
    DenseRange (joinedSeparatedSourceLinear (a := a) (xc := xc) (S := S) ρb ρx hA.continuousOn) :=
  denseRange_joinedSource_of_separated ρb ρx hA hA₀
    (x := fun _ => xc) continuousAt_const rfl 0 0 0 0 1
    (joinedSeparatedSourceLinear (a := a) ρb ρx hA.continuousOn)
    (fun cb cx _ => ⟨Finsupp.single (cb, cx) 1,
      joinedSeparatedSourceLinear_single ρb ρx hA.continuousOn cb cx⟩)

/-- The divided ball forcing vanishes near the matching radius. -/
theorem BallForcingMode.eventually_divided_eq_zero {R : ℝ} (m : BallForcingMode R) :
    ∀ᶠ r in 𝓝 R, m.divided r = 0 := by
  obtain ⟨δ, hδ, hz⟩ := m.vanishes_near_edge
  filter_upwards [lt_mem_nhds (sub_lt_self R hδ)] with r hr
  exact hz r (Or.inr (hr.le.trans (le_abs_self r)))

/-- At the matching radius the pullback of a shell forcing vanishes on a collar. -/
theorem ShellForcingMode.eventually_radial_comp_eq_zero {a xc R : ℝ} {χ : ℝ → ℝ}
    (m : ShellForcingMode a xc) (hχ : ContinuousAt χ R) (hR : χ R = xc) :
    ∀ᶠ r in 𝓝 R, m.radial (χ r) = 0 := by
  obtain ⟨δ, hδ, hz⟩ := m.vanishes_near_edge
  have hh : ∀ᶠ x in 𝓝 (χ R), xc - δ < x := lt_mem_nhds (hR.symm ▸ sub_lt_self xc hδ)
  exact (hχ.eventually hh).mono fun r hr => hz (χ r) (Or.inr hr.le)

section PhysicalShot
variable {ε ℓ α a rc T L : ℝ} {v ξ d H : ℝ → ℝ}

local notation "c" => radialOuterCoefficients ε ℓ α v
local notation "R" => ξ rc
local notation "K" => radialCut ε
local notation "A" => (fun y => radialA α (v y))
local notation "Rstar" => radialOuterRadius ε ℓ α
local notation "κ" => radialKappa α (ε ^ 2 * ℓ)
local notation "χ" => (fun y => (κ y - 1) / ε)

/-- Independent finite ball and shell forcing sums are realized by regular
matched Dirichlet fields. For a shell generator the divided ball source
is zero, and the homogeneous center value is set by the Dirichlet shot.
The factor one half converts the conjugate pair into a real-part summand. -/
theorem exists_physical_joined_separated_modes
    (Ω : ℝ × ℝ)
    (cb : BallForcingMode R →₀ ℂ) (cx : ShellForcingMode a (c).xc →₀ ℂ)
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1)
    (hscale : α * (ε ^ 2 * ℓ) * K < 1) (hK : 1 / 2 ≤ K)
    (hξ₁ : 0 < radialXi α (ε ^ 2 * ℓ) 1) (hξc : R = radialXi α (ε ^ 2 * ℓ) K)
    (hc : rc ∈ Ioo 0 T) (hL : 0 < L)
    (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v)
    (hvp : ∀ y, 0 < y → 0 < v y ∧ v y < 1 - α)
    (hξ : ContDiff ℝ 1 ξ) (hξ₀ : ξ 0 = 0) (hξpos : MapsTo ξ (Ioo 0 T) (Ioi 0))
    (hξL : MapsTo ξ (Icc 0 rc) (Ioo (-L) L))
    (hden : ∀ y ∈ Icc (-L) L, 1 - v y ^ 2 ≠ 0)
    (hA : ∀ y ∈ Icc (-L) L, A y ≠ 0)
    (hdenClock : ∀ r ∈ Icc 0 T, 1 - v (ξ r) ^ 2 ≠ 0)
    (hclock : ∀ r ∈ Ioo 0 T, HasDerivAt ξ (A (ξ r)) r)
    (hode : ∀ r ∈ Ioo 0 T, A (ξ r) * deriv v (ξ r) =
      2 * (1 - α) - 2 * v (ξ r) * Real.coth (ξ r))
    (ha : a < (c).xc)
    (hcoeff : ∀ x ∈ Icc a (c).xc, ContDiffAt ℝ ∞ (c).P x ∧ ContDiffAt ℝ ∞ (c).b x ∧
      ContDiffAt ℝ ∞ (c).q x ∧ 0 < (c).P x ∧ 0 ≤ (c).b x)
    (hd₀ : d R = 1) (hH₀ : H R = 0)
    (hd : HasDerivWithinAt d (radialConjugationLogRate α R / A R) (Icc (-R) R) R)
    (hH : HasDerivWithinAt H (radialConjugationShiftRate α (v R) / A R) (Icc (-R) R) R)
    {outer : Set ℝ} (houter : outer ⊆ Ici R)
    (homap : MapsTo χ outer (Icc a (c).xc)) :
    Nonempty (∀ m : cb.support,
      PhysicalJoinedDirichletMode ε α a R K Rstar v c m.val.frequency Ω
        m.val.degree m.val.harmonic (fun r => (cb m.val / 2) * m.val.divided r) 0) ∧
    Nonempty (∀ m : cx.support,
      PhysicalJoinedDirichletMode ε α a R K Rstar v c m.val.frequency Ω
        m.val.degree m.val.harmonic 0 (fun x => (cx m.val / 2) * m.val.radial x)) := by
  classical
  constructor
  · apply Classical.nonempty_pi.mpr
    intro m
    let O := outer ∩ {r | m.val.divided r = 0}
    have hmap : MapsTo χ O (Icc a (c).xc) := fun _ hr => homap hr.1
    have hsource : EqOn ((0 : ℝ → ℂ) ∘ χ)
        (ballToShellModeSource ε (matchedBallFrequency m.val.frequency Ω ε) κ d H
          (fun r => A r * (r : ℂ) ^ m.val.degree * ((cb m.val / 2) * m.val.divided r))) O := by
      intro r hr
      simp only [Function.comp_apply, Pi.zero_apply, ballToShellModeSource,
        show m.val.divided r = 0 from hr.2, mul_zero]
    obtain ⟨solution, _⟩ := exists_physical_joined_dirichlet_mode m.val.frequency Ω
      m.val.isSolidHarmonic hε hℓ hα hα₁ hscale hK hξ₁ hξc hc hL hv ho hvp hξ hξ₀ hξpos
      hξL hden hA hdenClock hclock hode ha hcoeff
      (contDiffOn_const.mul m.val.smooth_divided)
      (fun r => congrArg ((cb m.val / 2) * ·) (m.val.even_divided r)) contDiffOn_const
      hd₀ hH₀ hd hH houter homap hmap hsource
    exact ⟨solution⟩
  · apply Classical.nonempty_pi.mpr
    intro m
    let O := outer ∩ {r | m.val.radial (χ r) = 0}
    have hmap : MapsTo χ O (Icc a (c).xc) := fun _ hr => homap hr.1
    have hsource : EqOn ((fun x => (cx m.val / 2) * m.val.radial x) ∘ χ)
        (ballToShellModeSource ε (matchedBallFrequency m.val.frequency Ω ε) κ d H
          (fun r => A r * (r : ℂ) ^ m.val.degree * (0 : ℝ → ℂ) r)) O := by
      intro r hr
      simp only [Function.comp_apply, Pi.zero_apply, ballToShellModeSource,
        show m.val.radial (χ r) = 0 from hr.2, mul_zero]
    obtain ⟨solution, _⟩ := exists_physical_joined_dirichlet_mode m.val.frequency Ω
      m.val.isSolidHarmonic hε hℓ hα hα₁ hscale hK hξ₁ hξc hc hL hv ho hvp hξ hξ₀ hξpos
      hξL hden hA hdenClock hclock hode ha hcoeff contDiffOn_const (fun _ => rfl)
      (contDiffOn_const.mul m.val.smooth_radial.contDiffOn)
      hd₀ hH₀ hd hH houter homap hmap hsource
    exact ⟨solution⟩

end PhysicalShot

/-- The outer angular radius gives the exact normalization in the physical
density comparison at the two hyperbolic radii. -/
theorem radialOuterRadius_sq_mul_exp_at_interface {ε ℓ α K ξc : ℝ}
    (hε : ε ≠ 0) (hℓ : 0 < ℓ) (hα : 0 < α)
    (hκ : radialKappa α (ε ^ 2 * ℓ) ξc = K) :
    radialOuterRadius ε ℓ α ^ 2 * ε ^ 2 * Real.exp (-2 * ξc) =
      ((1 - α * (ε ^ 2 * ℓ)) ^ 2 / 4) * K := by
  have hL : 0 < ε ^ 2 * ℓ := mul_pos (sq_pos_of_ne_zero hε) hℓ
  have hαL : 0 < α * (ε ^ 2 * ℓ) := mul_pos hα hL
  let y := radialXi α (ε ^ 2 * ℓ) 1
  have hκ₁ : radialKappa α (ε ^ 2 * ℓ) y = 1 :=
    radialKappa_radialXi hα hL zero_lt_one
  have he₁ : Real.exp (-2 * y) = α * (ε ^ 2 * ℓ) := by
    rw [radialKappa, div_eq_one_iff_eq hαL.ne'] at hκ₁
    exact hκ₁
  have hec : Real.exp (-2 * ξc) = K * (α * (ε ^ 2 * ℓ)) := by
    rw [radialKappa] at hκ
    exact (div_eq_iff hαL.ne').mp hκ
  have hex : Real.exp (-2 * y) = (Real.exp y)⁻¹ ^ 2 := by
    rw [← Real.exp_neg, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  change (Real.sinh y / ε) ^ 2 * ε ^ 2 * Real.exp (-2 * ξc) = _
  rw [hec, ← he₁, Real.sinh_eq, hex, Real.exp_neg]
  field_simp [hε, (Real.exp_pos y).ne']
  ring

/-- For the actual conjugating amplitude, bounds on its regular primitive
and the clock tail give both sides of the physical density comparison. -/
theorem joined_physical_density_comparison_of_primitives
    {R ε lam K rc r α E B lo hi : ℝ} {ξ A γ z q : ℝ → ℝ}
    (hr : r ≤ rc) (hlam : 0 ≤ lam) (hz : 0 ≤ z r)
    (hξ : ∀ u ∈ Icc r rc, 0 < ξ u) (hA : ContinuousOn A (Icc r rc))
    (hderiv : ∀ u ∈ Icc r rc, HasDerivAt ξ (A u) u)
    (hq : ∀ u ∈ Icc r rc, q u =
      (1 - A u) * Real.coth (ξ u) + A u - radialConjugationB α)
    (hamp : |∫ u in r..rc, q u| ≤ B)
    (hclock : |(∫ u in r..rc, γ u) - 2 * (ξ rc - ξ r)| ≤ E)
    (hnorm : lo * K ≤ R ^ 2 * ε ^ 2 * Real.exp (-2 * ξ rc) ∧
      R ^ 2 * ε ^ 2 * Real.exp (-2 * ξ rc) ≤ hi * K) :
    let ρ := radialWeightRho z r
    let amp := Real.exp (ξ rc) / Real.sinh (ξ rc)
    let density := R ^ 2 * radialWeight (lam * ε ^ 2 / 2) rc z γ r *
      radialConjugationAmplitude α rc ξ r ^ 2 / Real.sinh (ξ r) ^ 2
    (lo * (lam * K) * (amp * Real.exp (-B)) ^ 2 * Real.exp (-E) / 2) * ρ ≤ density ∧
      density ≤ (hi * (lam * K) * (amp * Real.exp B) ^ 2 * Real.exp E / 2) * ρ := by
  intro ρ amp density
  have hpos : 0 ≤ amp :=
    div_nonneg (Real.exp_nonneg _) (Real.sinh_pos_iff.mpr (hξ rc ⟨hr, le_rfl⟩)).le
  apply joined_physical_density_comparison hlam hz hclock hnorm
    (mul_nonneg hpos (Real.exp_nonneg _))
  rw [radialConjugationAmplitude_regular_ratio hr hξ hA hderiv hq]
  exact ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (neg_le_neg (abs_le.mp hamp).2)) hpos,
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [(abs_le.mp hamp).1])) hpos⟩

private theorem matchedTorusPair_half (m : ℤ × ℤ) (θ : OuterTorus) (Y : ℝ)
    (z w : ℂ) : matchedTorusPair m θ Y ((z / 2) * w) =
        (z * (w * ballTimeCharacter m θ * (Y : ℂ))).re := by
  have h : z * (w * ballTimeCharacter m θ * (Y : ℂ)) =
      (Y : ℂ) * ((2 : ℂ) * (ballTimeCharacter m θ * ((z / 2) * w))) := by ring
  have htwo : (2 : ℂ) = ((2 : ℝ) : ℂ) := by norm_num
  rw [matchedTorusPair, h, htwo]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem ofReal_re_eq_add_star_div_two (w : ℂ) :
    (w.re : ℂ) = (w + star w) / 2 := by
  rw [Complex.star_def, Complex.add_conj, Complex.ofReal_mul, Complex.ofReal_ofNat,
    mul_comm (2 : ℂ), mul_div_cancel_right₀ _ (by norm_num)]

/-- The PDE source of a ball shot, evaluated in torus and spherical coordinates,
is the corresponding real summand of the physical source space. -/
theorem BallForcingMode.realSource_eq_matchedTorusPair {R : ℝ} (m : BallForcingMode R)
    (A : ℝ → ℂ) (z : ℂ) (r : ℝ) (θ : OuterTorus) (y : UnitSphere) :
    m.realSource A z r θ y = matchedTorusPair m.frequency θ (m.harmonic y)
      (A r * (r : ℂ) ^ m.degree * ((z / 2) * m.divided r)) := by
  rw [show A r * (r : ℂ) ^ m.degree * ((z / 2) * m.divided r) =
    (z / 2) * (A r * (r : ℂ) ^ m.degree * m.divided r) by ring, matchedTorusPair_half]
  apply Complex.ofReal_injective
  rw [m.realSource_pair, ofReal_re_eq_add_star_div_two]
  simp only [star_mul', star_ballTimeCharacter_apply, Complex.star_def, Complex.conj_ofReal]

/-- The PDE source of a shell shot, evaluated in torus and spherical coordinates,
is the corresponding real summand of the physical source space. -/
theorem ShellForcingMode.realSource_eq_matchedTorusPair {a xc : ℝ}
    (m : ShellForcingMode a xc) (z : ℂ) (x : ℝ) (θ : OuterTorus) (y : UnitSphere) :
    m.realSource z x θ y = matchedTorusPair m.frequency θ (m.harmonic y)
      ((z / 2) * m.radial x) := by
  rw [matchedTorusPair_half]
  apply Complex.ofReal_injective
  rw [m.realSource_pair, ofReal_re_eq_add_star_div_two]
  simp only [star_mul', star_ballTimeCharacter_apply, Complex.star_def, Complex.conj_ofReal]

/-- Evaluation of the physical ball forcing sum as the sum of the sources
of the associated real ball shots. -/
theorem ballForcingSum_eq_sum_matchedTorusPair {R : ℝ} {A : ℝ → ℂ}
    (hA : ContinuousOn A (Icc 0 R)) (cb : BallForcingMode R →₀ ℂ) (z : BallForcingDomain R) :
    ballForcingSum hA cb z = ∑ m ∈ cb.support, matchedTorusPair m.frequency z.1.2 (m.harmonic z.2)
      (A z.1.1 * (z.1.1 : ℂ) ^ m.degree * ((cb m / 2) * m.divided z.1.1)) := by
  rw [ballForcingSum_apply]
  exact Finset.sum_congr rfl fun m _ => m.realSource_eq_matchedTorusPair A (cb m) z.1.1 z.1.2 z.2

/-- Evaluation of the physical shell forcing sum as the sum of the sources
of the associated real shell shots. -/
theorem shellForcingSum_eq_sum_matchedTorusPair {a xc : ℝ}
    (cx : ShellForcingMode a xc →₀ ℂ) (z : ShellForcingDomain a xc) :
    shellForcingSum cx z = ∑ m ∈ cx.support, matchedTorusPair m.frequency z.1.2 (m.harmonic z.2)
      ((cx m / 2) * m.radial z.1.1) := by
  rw [shellForcingSum_apply]
  exact Finset.sum_congr rfl fun m _ => m.realSource_eq_matchedTorusPair (cx m) z.1.1 z.1.2 z.2

/-- For the physical clock coefficients, the axis Taylor bounds imply
integrability of both ball multiplier densities. The inverse-square bounds
are obtained from the lower clock bound and the actual coefficient formulas. -/
theorem integrable_localizedBall_pairing_and_bulk_of_axis_jets
    {Z E : Type*} [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure Z} [IsProbabilityMeasure μ]
    {α δ rc m N M : ℝ} {ξ v : ℝ → ℝ}
    (f : Z → BallFields E) (p : Z → BallWeights E)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hδc : δ ≤ rc) (hm : 0 < m) (hM : 0 ≤ M)
    (hclock : ∀ r ∈ Ioc 0 δ, m * r ≤ ξ r)
    (hA : ∀ r ∈ Ioc 0 δ, ‖radialA α (v r)‖ ≤ N)
    (hF : ∀ r ∈ Ioc 0 δ, ∀ z, ‖(f z).F r 0‖ ≤ M * r)
    (hV : ∀ r ∈ Ioc 0 δ, ∀ z, ‖(f z).V r 0‖ ≤ M * r)
    (hG : ∀ r ∈ Ioc 0 δ, ∀ z, ‖(f z).G r 0‖ ≤ M * r)
    (hL : ∀ r ∈ Ioc 0 δ, ∀ z, ‖(f z).lap r 0‖ ≤ M * r)
    (hU : ∀ r ∈ Ioc 0 δ, ∀ z, ‖(f z).U r 0‖ ≤ M)
    (hUr : ∀ r ∈ Ioc 0 δ, ∀ z, ‖deriv (fun y => (f z).U y 0) r‖ ≤ M)
    (hUt : ∀ r ∈ Ioc 0 δ, ∀ z, ‖deriv ((f z).U r) 0‖ ≤ M)
    (hw : ∀ r ∈ Ioc 0 δ, ∀ z, ‖(p z).w r‖ ≤ M)
    (hdw : ∀ r ∈ Ioc 0 δ, ∀ z, ‖deriv (p z).w r‖ ≤ M)
    (hddw : ∀ r ∈ Ioc 0 δ, ∀ z, ‖deriv (deriv (p z).w) r‖ ≤ M)
    (ha : ∀ r ∈ Ioc 0 δ, ∀ z, (p z).a =ᶠ[𝓝 r] fun _ => 0)
    (hGa : ∀ r ∈ Ioc 0 δ, ∀ z, (p z).Ga r = 0)
    (hGw : ∀ r ∈ Ioc 0 δ, ∀ z, (p z).Gw r = 0) :
    let b := localizedBallCoefficients α ξ (fun r => radialA α (v r))
    let pairing := fun q : ℝ × Z => b.multiplierPairing (f q.2) (p q.2) q.1 0
    let bulk := fun q : ℝ × Z => b.multiplierBulk (f q.2) (p q.2) q.1 0
    ContinuousOn pairing (Ioc 0 rc ×ˢ univ) →
    ContinuousOn bulk (Ioc 0 rc ×ˢ univ) →
    Integrable pairing ((volume.restrict (Ioc 0 rc)).prod μ) ∧
      Integrable bulk ((volume.restrict (Ioc 0 rc)).prod μ) := by
  intro b pairing bulk hp hb
  let K := max (N / m ^ 2) ((1 + N) / m ^ 2 + ‖α ^ 2 * (3 - 2 * α)‖ * δ ^ 2)
  have hC (r : ℝ) (hr : r ∈ Ioc 0 δ) : ‖b.C r‖ ≤ K / r ^ 2 := by
    exact (norm_ball_conjugation_coefficients_le_div_sq hm hr.1 hr.2
      (hclock r hr) (hA r hr)).1.trans
      (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg r))
  have hQ (r : ℝ) (hr : r ∈ Ioc 0 δ) : ‖b.Q r‖ ≤ K / r ^ 2 := by
    exact (norm_ball_conjugation_coefficients_le_div_sq hm hr.1 hr.2
      (hclock r hr) (hA r hr)).2.trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (sq_nonneg r))
  obtain ⟨_, _, hpair, hbulk, _⟩ := b.integrable_multiplier_pairing_and_bulk (μ := μ)
    f p 0 hδ hδ₁ hδc hM hC hQ hF hV hG hL hU hUr hUt hw hdw hddw ha hGa hGw hp hb
  exact ⟨hpair, hbulk⟩

/-- The physical smallness assumptions place the affine tail below the
axis rate, so the smoothed interpolation is antitone. -/
theorem antitone_physical_joinedClockRate {ε α : ℝ} {ξ A : ℝ → ℝ}
    (hε : ε ∈ Icc (0 : ℝ) (1 / 2)) (hα : α ∈ Icc 0 (ε ^ 5 / 100))
    (hξ : Monotone ξ) (hA : Antitone A) (hA₁ : ∀ r, A r ≤ 1) :
    Antitone (joinedClockRate ε (radialConjugationB α) ξ A) := by
  have hε₁ : ε ≤ 1 := hε.2.trans (by norm_num)
  have hεsq : ε ^ 2 ≤ 1 / 4 := by
    have h := pow_le_pow_left₀ hε.1 hε.2 2
    norm_num at h ⊢
    exact h
  have hε₃ : ε ^ 3 ≤ 1 := pow_le_one₀ hε.1 hε₁
  have hε₅ : ε ^ 5 ≤ 1 := pow_le_one₀ hε.1 hε₁
  have hα₁ : α ≤ 1 := by linarith only [hα.2, hε₅]
  have hBs : 1 ≤ Real.sqrt (1 + 2 * α) := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (show 1 ≤ 1 + 2 * α by linarith only [hα.1])
  have hB : 1 - α ≤ radialConjugationB α := by
    rw [radialConjugationB]
    exact le_mul_of_one_le_left (sub_nonneg.mpr hα₁) hBs
  have hε₅' : ε ^ 5 ≤ ε ^ 3 / 4 := by
    calc
      ε ^ 5 = ε ^ 2 * ε ^ 3 := by ring
      _ ≤ (1 / 4) * ε ^ 3 := mul_le_mul_of_nonneg_right hεsq (pow_nonneg hε.1 _)
      _ = ε ^ 3 / 4 := by ring
  have htail : 0 ≤ 2 - ε ^ 3 := by linarith only [hε₃]
  apply antitone_joinedClockRate hξ hA htail
  intro r
  have hu := mul_le_mul_of_nonneg_left (hA₁ r) htail
  have he : 0 ≤ ε ^ 3 := pow_nonneg hε.1 _
  linarith only [hu, hB, hα.2, hε₅', he]

/-- On the center strip the temporal multiplier is independent of angle
and the radial multiplier vanishes locally, so both angular commutator
weights vanish there. -/
theorem localizedBallAngularWeights_at_axis
    {ε P rc ξc r : ℝ} {N : ℕ} {ψ ξ γ : ℝ → ℝ}
    (ystar : Space) (y : UnitSphere)
    (hψ : ∀ x ≤ 1, ψ x = 0) (hξ : ξ r ≤ 1)
    (hlog : 0 < Real.log ε⁻¹ ^ 2) (hr : r - rc < -2 * Real.log ε⁻¹ ^ 2) :
    let p := ballAngularWeights (localizedBallWeight ε rc N ψ ξ γ ystar)
      (localizedBallRadialWeight ε P rc ξc N ystar) y
    (p.a =ᶠ[𝓝 r] fun _ => 0) ∧ p.Ga r = 0 ∧ p.Gw r = 0 := by
  intro p
  have ha (s : ℝ) (hs : s - rc ≤ -2 * Real.log ε⁻¹ ^ 2) :
      localizedBallRadialWeight ε P rc ξc N ystar s = fun _ => 0 := by
    funext z
    simp only [localizedBallRadialWeight, ballRadialMultiplier,
      ballRadialCutoff_eq_zero hlog hs, mul_zero]
  have hah : ∀ᶠ s in 𝓝 r, s - rc < -2 * Real.log ε⁻¹ ^ 2 :=
    ((continuous_id.sub continuous_const).continuousAt (x := r)).eventually (gt_mem_nhds hr)
  have haw := hah.mono fun s hs => congrFun (ha s hs.le) (y : Space)
  have hw : localizedBallWeight ε rc N ψ ξ γ ystar r = fun _ =>
      radialWeight (ε ^ (3 / 64 : ℝ) * ε ^ 2 / 2) rc 0 γ r := by
    funext z
    simp only [localizedBallWeight, radialWeight, radialWeightRho, radialWeightCutoff,
      hψ (ξ r) hξ, zero_mul, mul_zero, Pi.zero_apply, add_zero]
  obtain ⟨hGw, hGa⟩ := ballAngularWeights_gradients_eq_zero_of_const y hw (ha r hr.le)
  exact ⟨haw, hGa, hGw⟩

/-- The common-chart radial values and derivatives of a finite sum agree
at the interface, at every torus phase and in every spherical direction. -/
theorem physicalJoinedDirichletMode_sum_paste {ι : Type*} (s : Finset ι)
    {ε ℓ α a R : ℝ} {v d H : ℝ → ℝ} {m : ι → ℤ × ℤ} {Ω : ℝ × ℝ}
    {l : ι → ℕ} {Y : ι → Space → ℝ} {h g : ι → ℝ → ℂ}
    (f : ∀ i, PhysicalJoinedDirichletMode ε α a R (radialCut ε) (radialOuterRadius ε ℓ α)
      v (radialOuterCoefficients ε ℓ α v) (m i) Ω (l i) (Y i) (h i) (g i))
    (hR : 0 ≤ R) (hε : ε ≠ 0) (hK : radialCut ε ≠ 0)
    (hκ : radialKappa α (ε ^ 2 * ℓ) R = radialCut ε)
    (ha : a ≤ (radialCut ε - 1) / ε)
    (hP : (radialOuterCoefficients ε ℓ α v).P ((radialCut ε - 1) / ε) ≠ 0)
    (hd₀ : d R = 1) (hH₀ : H R = 0)
    (hd : HasDerivWithinAt d (radialConjugationLogRate α R / radialA α (v R)) (Icc (-R) R) R)
    (hH : HasDerivWithinAt H (radialConjugationShiftRate α (v R) / radialA α (v R)) (Icc (-R) R) R)
    {outer : Set ℝ} (houter : outer ⊆ Ici R)
    (hmap : MapsTo (fun r => (radialKappa α (ε ^ 2 * ℓ) r - 1) / ε)
      outer (Icc a ((radialCut ε - 1) / ε))) (θ : OuterTorus) (y : UnitSphere) :
    let χ := fun r => (radialKappa α (ε ^ 2 * ℓ) r - 1) / ε
    let left := fun i r => ballToShellModeFactor (matchedBallFrequency (m i) Ω ε) d H r *
      ((r : ℂ) ^ l i * (f i).ballAmplitude r)
    (∑ i ∈ s, matchedTorusPair (m i) θ (Y i y) ((f i).shellAmplitude (χ R))) =
      (∑ i ∈ s, matchedTorusPair (m i) θ (Y i y) (left i R)) ∧
    ∃ slope : ℝ, HasDerivWithinAt
      (fun r => ∑ i ∈ s, matchedTorusPair (m i) θ (Y i y)
        (if r ≤ R then left i r else (f i).shellAmplitude (χ r)))
      slope (Icc (-R) R ∪ outer) R := by
  intro χ left
  have hd' : HasDerivWithinAt d
      ((Real.cosh R / Real.sinh R - radialConjugationB α) / radialA α (v R)) (Icc (-R) R) R := by
    simpa only [radialConjugationLogRate, Real.coth_eq_cosh_div_sinh] using hd
  have hH' : HasDerivWithinAt H
      (((1 + 2 * α) * v R - Real.sqrt (1 + 2 * α)) / radialA α (v R)) (Icc (-R) R) R :=
    hH
  have hpaste (i : ι) :=
    IsMatchedShellMode.physical_pair_paste
      (by simpa only [radialConjugationLogRate, Real.coth_eq_cosh_div_sinh,
        radialConjugationShiftRate, radialOuterCoefficients] using (f i).matched)
      hκ ha hε hK hP hd₀ hH₀ hd' hH'
      ((f i).regular.hasDerivWithinAt_position R ⟨neg_le_self hR, le_rfl⟩)
      hmap (fun _ hr => hr.2) houter (m i) θ (Y i y)
  exact ⟨Finset.sum_congr rfl (fun i _ => (hpaste i).1),
    ⟨_, HasDerivWithinAt.fun_sum (fun i _ => (hpaste i).2)⟩⟩

/-- A finite coefficient sum of regular matched modes gives a single
classical field on each chart, with the summed real PDE sources and zero
artificial-boundary trace. -/
theorem physicalJoinedDirichletMode_sum_equations {ι : Type*} (s : Finset ι)
    {ε α a R K Rstar : ℝ} {v : ℝ → ℝ} {c : OuterCoefficients}
    {m : ι → ℤ × ℤ} {Ω : ℝ × ℝ} {l : ι → ℕ} {Y : ι → Space → ℝ}
    {h g : ι → ℝ → ℂ}
    (f : ∀ i, PhysicalJoinedDirichletMode ε α a R K Rstar v c (m i) Ω (l i) (Y i) (h i) (g i))
    (hY : ∀ i ∈ s, IsSolidHarmonic (l i) (Y i))
    (ha : a < c.xc) (hP : ∀ x ∈ Icc a c.xc, c.P x ≠ 0) :
    let ν := fun i => matchedBallFrequency (m i) Ω ε
    let Ub := fun (t : ℝ) (y : Space) =>
      ∑ i ∈ s, acousticModePair (ν i) (Y i) (f i).ballAmplitude t y
    let Ux := fun (t x : ℝ) (y : UnitSphere) =>
      ∑ i ∈ s, acousticShellPair (ε * ν i) (Y i) (f i).shellAmplitude t x y
    ContDiffOn ℝ ∞ (fun z : ℝ × Space => Ub z.1 z.2) (univ ×ˢ Metric.ball 0 R) ∧
    (∀ t y, y ∈ Metric.ball (0 : Space) R →
      acousticCartesianBallOperator α v Ub t y = ∑ i ∈ s, acousticModePair (ν i) (Y i)
        (fun r => radialA α (v r) • h i r) t y) ∧
    (∀ t x, x ∈ Icc a c.xc → ∀ y,
      acousticShellOperator (Icc a c.xc) ε c.k c.B Rstar c.P c.b c.q Ux t x y =
        ∑ i ∈ s, acousticShellPair (ε * ν i) (Y i) (g i) t x y) ∧
    ∀ t y, Ux t a y = 0 := by
  intro ν Ub Ux
  refine ⟨ContDiffOn.sum (fun i _ => (f i).smoothBall), ?_, ?_, ?_⟩
  · intro t y hy
    rw [acousticCartesianBallOperator_finset_sum s (fun i _ => (f i).smoothBall) t hy]
    exact Finset.sum_congr rfl fun i _ => (f i).ballEquation t y hy
  · intro t x hx y
    exact acousticShellPair_sum_equation s hY (fun i _ => (f i).matched.shell) ha hP t x hx y
  · intro t y
    exact Finset.sum_eq_zero fun i _ => by
      rw [acousticShellPair, (f i).dirichlet, mul_zero, Complex.zero_re, mul_zero, mul_zero]

section PhysicalShot
variable {ε ℓ α a rc T L : ℝ} {v ξ d H : ℝ → ℝ}

local notation "c" => radialOuterCoefficients ε ℓ α v
local notation "R" => ξ rc
local notation "K" => radialCut ε
local notation "A" => (fun y => radialA α (v y))
local notation "Rstar" => radialOuterRadius ε ℓ α
local notation "κ" => radialKappa α (ε ^ 2 * ℓ)
local notation "χ" => (fun y => (κ y - 1) / ε)

/-- Every separated pair in the dense physical source class has a single
matched Dirichlet field. Its PDE evaluates to the continuous representatives
used by the two components of `joinedSeparatedSource`. -/
theorem exists_physical_joined_separated_fields
    (Ω : ℝ × ℝ)
    (cb : BallForcingMode R →₀ ℂ) (cx : ShellForcingMode a (c).xc →₀ ℂ)
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1)
    (hscale : α * (ε ^ 2 * ℓ) * K < 1) (hK : 1 / 2 ≤ K)
    (hξ₁ : 0 < radialXi α (ε ^ 2 * ℓ) 1) (hξc : R = radialXi α (ε ^ 2 * ℓ) K)
    (hc : rc ∈ Ioo 0 T) (hL : 0 < L)
    (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v)
    (hvp : ∀ y, 0 < y → 0 < v y ∧ v y < 1 - α)
    (hξ : ContDiff ℝ 1 ξ) (hξ₀ : ξ 0 = 0) (hξpos : MapsTo ξ (Ioo 0 T) (Ioi 0))
    (hξL : MapsTo ξ (Icc 0 rc) (Ioo (-L) L))
    (hden : ∀ y ∈ Icc (-L) L, 1 - v y ^ 2 ≠ 0)
    (hA : ∀ y ∈ Icc (-L) L, A y ≠ 0)
    (hdenClock : ∀ r ∈ Icc 0 T, 1 - v (ξ r) ^ 2 ≠ 0)
    (hclock : ∀ r ∈ Ioo 0 T, HasDerivAt ξ (A (ξ r)) r)
    (hode : ∀ r ∈ Ioo 0 T, A (ξ r) * deriv v (ξ r) =
      2 * (1 - α) - 2 * v (ξ r) * Real.coth (ξ r))
    (ha : a < (c).xc)
    (hcoeff : ∀ x ∈ Icc a (c).xc, ContDiffAt ℝ ∞ (c).P x ∧ ContDiffAt ℝ ∞ (c).b x ∧
      ContDiffAt ℝ ∞ (c).q x ∧ 0 < (c).P x ∧ 0 ≤ (c).b x)
    (hd₀ : d R = 1) (hH₀ : H R = 0)
    (hd : HasDerivWithinAt d (radialConjugationLogRate α R / A R) (Icc (-R) R) R)
    (hH : HasDerivWithinAt H (radialConjugationShiftRate α (v R) / A R) (Icc (-R) R) R)
    {outer : Set ℝ} (houter : outer ⊆ Ici R)
    (homap : MapsTo χ outer (Icc a (c).xc)) :
    ∃ hApol : ContinuousOn (fun r => (A r : ℂ)) (Icc 0 R),
    ∃ (Ub : ℝ → Space → ℝ) (Ux : ℝ → ℝ → UnitSphere → ℝ)
      (Fb Fx : ℝ → OuterTorus → UnitSphere → ℝ),
      ContDiffOn ℝ ∞ (fun z : ℝ × Space => Ub z.1 z.2) (univ ×ˢ Metric.ball 0 R) ∧
      (∀ t r (y : UnitSphere), 0 ≤ r → Ub t (r • (y : Space)) =
        Fb r (outerPhaseShift (ballPhysicalTorusVelocity Ω ε) t) y) ∧
      (∀ t x y, Ux t x y =
        Fx x (outerPhaseShift (ballPhysicalTorusVelocity Ω ε) (ε * t)) y) ∧
      (∀ θ y, Fx a θ y = 0) ∧
      (∀ t (r : Icc 0 R) (y : UnitSphere), r.val < R →
        acousticCartesianBallOperator α v Ub t (r.val • (y : Space)) =
          ballForcingSum hApol cb ((r, outerPhaseShift (ballPhysicalTorusVelocity Ω ε) t), y)) ∧
      (∀ t (x : Icc a (c).xc) y,
        acousticShellOperator (Icc a (c).xc) ε (c).k (c).B Rstar (c).P (c).b (c).q Ux t x y =
          shellForcingSum cx ((x, outerPhaseShift (ballPhysicalTorusVelocity Ω ε) (ε * t)), y)) ∧
      ∀ θ y,
        let left := fun r => d r * Fb r
          (θ + outerPhaseShift (ballPhysicalTorusVelocity Ω ε) (-H r)) y
        Fx (χ R) θ y = left R ∧ ∃ slope : ℝ,
          HasDerivWithinAt (fun r => if r ≤ R then left r else Fx (χ r) θ y)
            slope (Icc (-R) R ∪ outer) R := by
  classical
  obtain ⟨⟨ub⟩, ⟨ux⟩⟩ := exists_physical_joined_separated_modes Ω cb cx
    hε hℓ hα hα₁ hscale hK hξ₁ hξc hc hL hv ho hvp hξ hξ₀ hξpos
    hξL hden hA hdenClock hclock hode ha hcoeff hd₀ hH₀ hd hH houter homap
  let I := Sum (↑cb.support) (↑cx.support)
  let m : I → ℤ × ℤ := Sum.elim (fun j => j.val.frequency) (fun j => j.val.frequency)
  let l : I → ℕ := Sum.elim (fun j => j.val.degree) (fun j => j.val.degree)
  let Y : I → Space → ℝ := Sum.elim (fun j => j.val.harmonic) (fun j => j.val.harmonic)
  let h : I → ℝ → ℂ := Sum.elim (fun j r => (cb j.val / 2) * j.val.divided r) (fun _ => 0)
  let g : I → ℝ → ℂ := Sum.elim (fun _ => 0) (fun j x => (cx j.val / 2) * j.val.radial x)
  let ν := fun i => matchedBallFrequency (m i) Ω ε
  let f (i : I) : PhysicalJoinedDirichletMode ε α a R K Rstar v c (m i) Ω (l i) (Y i) (h i) (g i) :=
    match i with
    | .inl j => ub j
    | .inr j => ux j
  have hy (i : I) : IsSolidHarmonic (l i) (Y i) := by
    cases i with
    | inl j => exact j.val.isSolidHarmonic
    | inr j => exact j.val.isSolidHarmonic
  have hP (x : ℝ) (hx : x ∈ Icc a (c).xc) : (c).P x ≠ 0 :=
    (hcoeff x hx).2.2.2.1.ne'
  have hR : 0 < R := hξpos hc
  have hRL : R ≤ L := (hξL ⟨hc.1.le, le_rfl⟩).2.le
  have hsub : Icc (-R) R ⊆ Icc (-L) L := Icc_subset_Icc (neg_le_neg hRL) hRL
  have hApol : ContinuousOn (fun r => (A r : ℂ)) (Icc 0 R) :=
    (contDiffOn_ballForcing_radialA hv (fun r hr => hden r (hsub hr))).continuousOn
  let Fb := fun (r : ℝ) (θ : OuterTorus) (y : UnitSphere) =>
    ∑ i : I, matchedTorusPair (m i) θ (Y i y) ((r : ℂ) ^ l i * (f i).ballAmplitude r)
  let Fx := fun x (θ : OuterTorus) (y : UnitSphere) =>
    ∑ i : I, matchedTorusPair (m i) θ (Y i y) ((f i).shellAmplitude x)
  obtain ⟨hsmooth, hb, hx, _⟩ := physicalJoinedDirichletMode_sum_equations Finset.univ f
    (fun i _ => hy i) ha hP
  refine ⟨hApol, (fun t y => ∑ i : I, acousticModePair (ν i) (Y i) (f i).ballAmplitude t y),
    (fun t x y => ∑ i : I, acousticShellPair (ε * ν i) (Y i) (f i).shellAmplitude t x y),
    Fb, Fx, hsmooth, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t r y hr
    exact Finset.sum_congr rfl fun i _ =>
      (matchedTorusPair_cartesianFlow (m i) Ω hε.ne' (Y i) (f i).ballAmplitude t
        (r • (y : Space))).symm.trans ((hy i).matchedTorusPair_polar (m i)
          (outerPhaseShift (ballPhysicalTorusVelocity Ω ε) t) (f i).ballAmplitude hr y)
  · intro t x y
    exact Finset.sum_congr rfl fun i _ =>
      (matchedTorusPair_shellFlow (m i) Ω hε.ne' (Y i) (f i).shellAmplitude t x y).symm
  · intro θ y
    exact Finset.sum_eq_zero fun i _ => by
      rw [matchedTorusPair, (f i).dirichlet, mul_zero, Complex.zero_re, mul_zero, mul_zero]
  · intro t r y hr
    have hnorm : ‖r.val • (y : Space)‖ = r.val := by
      rw [norm_smul, Real.norm_of_nonneg r.property.1, mem_sphere_zero_iff_norm.mp y.property, mul_one]
    have hmem : r.val • (y : Space) ∈ Metric.ball (0 : Space) R := by
      rw [Metric.mem_ball, dist_zero_right, hnorm]
      exact hr
    rw [hb t _ hmem, ballForcingSum_eq_sum_matchedTorusPair]
    have he (i : I) :
        acousticModePair (ν i) (Y i) (fun u => A u • h i u) t (r.val • (y : Space)) =
          matchedTorusPair (m i) (outerPhaseShift (ballPhysicalTorusVelocity Ω ε) t) (Y i y)
            ((A r.val : ℂ) * (r.val : ℂ) ^ l i * h i r.val) := by
      rw [← matchedTorusPair_cartesianFlow (m i) Ω hε.ne' (Y i) (fun u => A u • h i u),
        (hy i).matchedTorusPair_polar (m i) _ (fun u => A u • h i u) r.property.1 y,
        Complex.real_smul]
      congr 1
      ring
    rw [Finset.sum_congr rfl (fun i _ => he i)]
    change (∑ i : (↑cb.support ⊕ ↑cx.support), matchedTorusPair (m i)
      (outerPhaseShift (ballPhysicalTorusVelocity Ω ε) t) (Y i y)
        ((A r.val : ℂ) * (r.val : ℂ) ^ l i * h i r.val)) = _
    rw [Fintype.sum_sum_type]
    simp only [m, Y, l, h, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
      matchedTorusPair, Complex.zero_re, Finset.sum_const_zero, add_zero]
    rw [Finset.univ_eq_attach]
    exact Finset.sum_attach cb.support (fun j =>
      j.harmonic y * (2 * (ballTimeCharacter j.frequency
        (outerPhaseShift (ballPhysicalTorusVelocity Ω ε) t) *
          ((A r.val : ℂ) * (r.val : ℂ) ^ j.degree * ((cb j / 2) * j.divided r.val))).re))
  · intro t x y
    rw [hx t x x.property y, shellForcingSum_eq_sum_matchedTorusPair]
    have he (i : I) :
        acousticShellPair (ε * ν i) (Y i) (g i) t x y =
          matchedTorusPair (m i) (outerPhaseShift (ballPhysicalTorusVelocity Ω ε) (ε * t))
            (Y i y) (g i x) :=
      (matchedTorusPair_shellFlow (m i) Ω hε.ne' (Y i) (g i) t x y).symm
    rw [Finset.sum_congr rfl (fun i _ => he i)]
    change (∑ i : (↑cb.support ⊕ ↑cx.support), matchedTorusPair (m i)
      (outerPhaseShift (ballPhysicalTorusVelocity Ω ε) (ε * t)) (Y i y) (g i x)) = _
    rw [Fintype.sum_sum_type]
    simp only [m, Y, g, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, matchedTorusPair,
      mul_zero, Complex.zero_re, Finset.sum_const_zero, zero_add]
    rw [Finset.univ_eq_attach]
    exact Finset.sum_attach cx.support (fun j =>
      j.harmonic y * (2 * (ballTimeCharacter j.frequency
        (outerPhaseShift (ballPhysicalTorusVelocity Ω ε) (ε * t)) *
          ((cx j / 2) * j.radial x)).re))
  · intro θ y left
    have hK₀ : 0 < K := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hK
    have hκ : κ R = K := by
      rw [hξc, radialKappa_radialXi hα (by positivity : 0 < ε ^ 2 * ℓ) hK₀]
    obtain ⟨htrace, slope, hslope⟩ := physicalJoinedDirichletMode_sum_paste Finset.univ f
      hR.le hε.ne' hK₀.ne' hκ ha.le (hP _ ⟨ha.le, le_rfl⟩)
      hd₀ hH₀ hd hH houter homap θ y
    have hleft (r : ℝ) : (∑ i : I, matchedTorusPair (m i) θ (Y i y)
        (ballToShellModeFactor (ν i) d H r * ((r : ℂ) ^ l i * (f i).ballAmplitude r))) = left r := by
      simp only [left, Fb, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => matchedTorusPair_ballToShell (m i) Ω hε.ne' θ
        (Y i y) d H r ((r : ℂ) ^ l i * (f i).ballAmplitude r)
    refine ⟨htrace.trans (hleft R), slope, ?_⟩
    convert hslope using 1
    funext r
    by_cases hr : r ≤ R
    · simpa only [ite_eq_left hr] using (hleft r).symm
    · simp only [ite_eq_right hr, Fx]

end PhysicalShot

/-- Two-sided density comparison for the interpolated weight and the
normalized physical ball amplitude at the matched angular radius. -/
theorem physical_joined_weight_density {ε ℓ α K rc r lam B : ℝ}
    {ξ A z q : ℝ → ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1)
    (hℓ : 0 < ℓ) (hα : 0 < α) (hlam : 0 ≤ lam)
    (hB : radialConjugationB α ∈ Icc 0 2)
    (hr : r ∈ Icc 0 rc) (hpos : 0 < ξ r) (hz : 0 ≤ z r)
    (hκ : radialKappa α (ε ^ 2 * ℓ) (ξ rc) = K)
    (hξ : Monotone ξ) (hξ₀ : ξ 0 = 0) (hξc : 1 / 2 ≤ ξ rc)
    (hA : Continuous A) (hclock : ∀ u, HasDerivAt ξ (A u) u)
    (hA₀ : ∀ u ∈ Icc 0 rc, A u ∈ Icc 0 1)
    (hcenter : ∀ u ∈ Icc 0 rc, ξ u ≤ 1 / 2 → 1 / 2 ≤ A u)
    (hq : ∀ u ∈ Icc r rc, q u =
      (1 - A u) * Real.coth (ξ u) + A u - radialConjugationB α)
    (hamp : |∫ u in r..rc, q u| ≤ B) :
    let prefactor := (1 - α * (ε ^ 2 * ℓ)) ^ 2 / 4 * (lam * K) / 2
    let E := 4 + ε ^ 3 * ξ rc + ε ^ 5 * rc
    let amp := Real.exp (ξ rc) / Real.sinh (ξ rc)
    let ρ := radialWeightRho z r
    let density := radialOuterRadius ε ℓ α ^ 2 *
      radialWeight (lam * ε ^ 2 / 2) rc z (joinedClockRate ε (radialConjugationB α) ξ A) r *
      radialConjugationAmplitude α rc ξ r ^ 2 / Real.sinh (ξ r) ^ 2
    prefactor * (amp * Real.exp (-B)) ^ 2 * Real.exp (-E) * ρ ≤ density ∧
      density ≤ prefactor * (amp * Real.exp B) ^ 2 * Real.exp E * ρ := by
  intro prefactor E amp ρ density
  have he := abs_integral_joinedClockRate_sub_clock hr ⟨hε.1.le, hε.2⟩
    hB hξ hξ₀ hξc hA hclock hA₀ hcenter
  have hn := radialOuterRadius_sq_mul_exp_at_interface hε.1.ne' hℓ hα hκ
  have hc := joined_physical_density_comparison_of_primitives hr.2 hlam hz
    (fun u hu => hpos.trans_le (hξ hu.1)) hA.continuousOn (fun u _ => hclock u)
    hq hamp he ⟨hn.ge, hn.le⟩
  constructor
  · convert hc.1 using 1
    dsimp only [prefactor, E, amp, ρ]
    ring
  · convert hc.2 using 1
    dsimp only [prefactor, E, amp, ρ]
    ring

end NLW
