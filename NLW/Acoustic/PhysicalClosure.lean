module

public import NLW.Acoustic.CorrectedAxis
public import NLW.Acoustic.FullWave
public import NLW.Acoustic.PhysicalGraphTail
public import NLW.Acoustic.PhysicalRemainder
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Physical reconstruction and Cauchy data from the correction equation -/

public section

open Filter Function Metric Set
open scoped ContDiff

namespace NLW

/-- The strict negative-time cone is open in Cartesian spacetime. -/
theorem isOpen_physicalGraphTail {E : Type*} [NormedAddCommGroup E] (s₀ R : ℝ) :
    IsOpen (physicalGraphTail s₀ R : Set (ℝ × E)) := by
  unfold physicalGraphTail
  exact (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_const).inter
      (isOpen_lt continuous_snd.norm (continuous_fst.neg.mul continuous_const)))

/-- The physical amplitude formed from the positive mass and the shrinking scale. -/
@[expose] noncomputable def physicalAmplitude (p : ℕ) (m H : ℝ → Space → ℝ)
    (t : ℝ) (x : Space) : ℝ :=
  (m t x / H t x) ^ (2 / ((p : ℝ) - 1))

/-- The mass-scale expression is positive and its `(p - 1)`st power is `m²/H²`. -/
theorem physical_amplitude_pos_and_pow {p : ℕ} (hp : 1 < p)
    {m H : ℝ → Space → ℝ} {t : ℝ} {x : Space} (hm : 0 < m t x) (hH : 0 < H t x) :
    0 < physicalAmplitude p m H t x ∧
      physicalAmplitude p m H t x ^ (p - 1) = m t x ^ 2 / H t x ^ 2 := by
  have hratio := div_pos hm hH
  have hcast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
    rw [Nat.cast_sub (Nat.le_of_lt hp), Nat.cast_one]
  have hpne : (p : ℝ) - 1 ≠ 0 := by
    rw [← hcast]
    exact_mod_cast Nat.sub_ne_zero_of_lt hp
  refine ⟨Real.rpow_pos_of_pos hratio _, ?_⟩
  rw [physicalAmplitude, ← Real.rpow_mul_natCast hratio.le, hcast,
    div_mul_cancel₀ _ hpne, Real.rpow_two, div_pow]

/-- The amplitude is smooth wherever the smooth mass and scale are positive. -/
theorem contDiffOn_physical_amplitude {n : WithTop ℕ∞} {U : Set (ℝ × Space)}
    {m H : ℝ → Space → ℝ} (p : ℕ)
    (hm : ContDiffOn ℝ n (uncurry m) U) (hH : ContDiffOn ℝ n (uncurry H) U)
    (hmpos : ∀ z ∈ U, 0 < m z.1 z.2) (hHpos : ∀ z ∈ U, 0 < H z.1 z.2) :
    ContDiffOn ℝ n (uncurry (physicalAmplitude p m H)) U :=
  (hm.div hH fun z hz => (hHpos z hz).ne').rpow_const_of_ne
    (fun z hz => (div_pos (hmpos z hz) (hHpos z hz)).ne')

/-- The trial field plus the correction in Cartesian spacetime. -/
@[expose] noncomputable def physicalCorrectedField (A σ V q : ℝ → Space → ℝ)
    (t : ℝ) (x : Space) : ℝ :=
  A t x * V t x + physicalCorrectionAmplitude A σ t x * q t x

/-- Factoring out the amplitude gives the density-weighted profile. -/
theorem physical_corrected_field_apply (A σ V q : ℝ → Space → ℝ) (t : ℝ) (x : Space) :
    physicalCorrectedField A σ V q t x = A t x * (V t x + σ t x ^ (-1 / 2 : ℝ) * q t x) := by
  rw [physicalCorrectedField, physicalCorrectionAmplitude, mul_add, mul_assoc, neg_div]

/-- On an open physical domain, positive smooth mass, scale and density turn the
conjugated correction equation into a smooth solution of the scalar wave equation. -/
theorem physical_corrected_field_solves_wave {p : ℕ} (hp : 1 < p)
    {U : Set (ℝ × Space)} (hU : IsOpen U)
    {m H σ V q : ℝ → Space → ℝ}
    (hm : ContDiffOn ℝ ∞ (uncurry m) U) (hH : ContDiffOn ℝ ∞ (uncurry H) U)
    (hσ : ContDiffOn ℝ ∞ (uncurry σ) U) (hV : ContDiffOn ℝ ∞ (uncurry V) U)
    (hq : ContDiffOn ℝ ∞ (uncurry q) U)
    (hmpos : ∀ z ∈ U, 0 < m z.1 z.2) (hHpos : ∀ z ∈ U, 0 < H z.1 z.2)
    (hσpos : ∀ z ∈ U, 0 < σ z.1 z.2) :
    let A := physicalAmplitude p m H
    (∀ t x, (t, x) ∈ U →
      physicalConjugatedLinearized p (m t x) A σ V q t x =
        physicalTrialSource p (m t x) (H t x) A σ V t x -
          physicalNonlinearRemainder p (H t x) (σ t x) (V t x) (q t x)) →
    let f := physicalCorrectedField A σ V q
    ContDiffOn ℝ ∞ (uncurry f) U ∧
      ∀ t x, (t, x) ∈ U → waveOperator f t x + f t x ^ p = 0 := by
  dsimp only
  intro heq
  have hA := contDiffOn_physical_amplitude p hm hH hmpos hHpos
  have hdensity : ContDiffOn ℝ ∞ (fun z : ℝ × Space => σ z.1 z.2 ^ (-(1 / 2) : ℝ)) U :=
    hσ.rpow_const_of_ne (fun z hz => (hσpos z hz).ne')
  refine ⟨(hA.mul hV).add ((hA.mul hdensity).mul hq), ?_⟩
  intro t x hz
  have hn := hU.mem_nhds hz
  have hn₂ : (2 : WithTop ℕ∞) ≤ ∞ := by simp
  obtain ⟨hApos, hApow⟩ := physical_amplitude_pos_and_pow hp (hmpos (t, x) hz) (hHpos (t, x) hz)
  exact (physical_wave_eq_zero_iff hp (hmpos (t, x) hz) (hHpos (t, x) hz)
    hApos (hσpos (t, x) hz) hApow
    ((hA.contDiffAt hn).of_le hn₂) ((hσ.contDiffAt hn).of_le hn₂)
    ((hV.contDiffAt hn).of_le hn₂) ((hq.contDiffAt hn).of_le hn₂)).2 (heq t x hz)

/-- Smooth physical fields satisfying the correction equation on a cone of radius
factor greater than one give compactly supported smooth forward data. The forward
solution has finite maximal lifespan and unbounded spatial supremum limsup,
as follows from the corrected oscillatory trace along the phase graph axis. -/
theorem exists_forward_blowup_of_physical_correction
    {p : ℕ} (hp : 1 < p) {s₀ R : ℝ} (hR : 1 < R)
    {m H σ V q : ℝ → Space → ℝ} {phase : ℝ × Space → ℝ}
    (hphase : ContDiffOn ℝ ∞ phase (physicalGraphTail s₀ R))
    (hm : ContDiffOn ℝ ∞ (uncurry m) (physicalGraphTail s₀ R))
    (hσ : ContDiffOn ℝ ∞ (uncurry σ) (physicalGraphTail s₀ R))
    (hV : ContDiffOn ℝ ∞ (uncurry V) (physicalGraphTail s₀ R))
    (hq : ContDiffOn ℝ ∞ (uncurry q) (physicalGraphTail s₀ R))
    (hmpos : ∀ z ∈ physicalGraphTail s₀ R, 0 < m z.1 z.2)
    (hσpos : ∀ z ∈ physicalGraphTail s₀ R, 0 < σ z.1 z.2)
    {δ h c τ B C : ℝ} {P ψ : ℝ → ℝ}
    (hδ : 0 < δ) (hh : 0 < h) (hc : 0 < c) (hτ : 0 < τ)
    (hperiod : Periodic P τ) (hP : 0 < P 0) (hC : 0 ≤ C)
    (hH : ∀ z ∈ physicalGraphTail s₀ R, H z.1 z.2 = acousticScale h δ (phase z))
    (heq : ∀ t x, (t, x) ∈ physicalGraphTail s₀ R →
      physicalConjugatedLinearized p (m t x) (physicalAmplitude p m H) σ V q t x =
        physicalTrialSource p (m t x) (H t x) (physicalAmplitude p m H) σ V t x -
          physicalNonlinearRemainder p (H t x) (σ t x) (V t x) (q t x)) :
    let t := fun a => -Real.exp (-(a + ψ a))
    (∀ᶠ a in atTop, |ψ a| ≤ B) →
    (∀ᶠ a in atTop, phase (t a, 0) = a) →
    (∀ᶠ a in atTop, c ≤ Real.exp (-(a + ψ a)) * m (t a) 0) →
    (∀ᶠ a in atTop, c ≤ σ (t a) 0) →
    (∀ᶠ a in atTop, |V (t a) 0 - P (1 / (δ * acousticScale h δ a))| ≤
      C * acousticScale h δ a ^ 2) →
    (∀ᶠ a in atTop, |q (t a) 0| ≤ C * h ^ (-20 : ℝ) * Real.exp (-80 * δ * a)) →
    ∃ (u₀ u₁ : Space → ℝ) (T : ℝ) (u : ℝ → Space → ℝ),
      ContDiff ℝ ∞ u₀ ∧ HasCompactSupport u₀ ∧
      ContDiff ℝ ∞ u₁ ∧ HasCompactSupport u₁ ∧
      0 < T ∧ IsForwardSolution p u₀ u₁ T u ∧
      (¬ ∃ (S : ℝ) (v : ℝ → Space → ℝ),
        T < S ∧ IsForwardSolution p u₀ u₁ S v ∧
        ∀ t ∈ Ico 0 T, ∀ x, v t x = u t x) ∧
      (∀ M ε : ℝ, 0 < ε →
        ∃ t ∈ Ico 0 T, T - ε < t ∧ ∃ x, M < |u t x|) := by
  let t := fun a => -Real.exp (-(a + ψ a))
  change (∀ᶠ a in atTop, |ψ a| ≤ B) → (∀ᶠ a in atTop, phase (t a, 0) = a) → _
  intro hψ hphaseAxis hmAxis hσAxis hVAxis hqAxis
  have hHsmooth : ContDiffOn ℝ ∞ (uncurry H) (physicalGraphTail s₀ R) := by
    have hscale : ContDiffOn ℝ ∞ (fun z => acousticScale h δ (phase z))
        (physicalGraphTail s₀ R) :=
      contDiffOn_const.mul ((contDiffOn_const.mul hphase).exp)
    exact hscale.congr hH
  have hHpos : ∀ z ∈ physicalGraphTail s₀ R, 0 < H z.1 z.2 := by
    intro z hz
    rw [hH z hz]
    exact mul_pos hh (Real.exp_pos _)
  let f := physicalCorrectedField (physicalAmplitude p m H) σ V q
  obtain ⟨hf, hfPDE⟩ := physical_corrected_field_solves_wave hp
    (isOpen_physicalGraphTail s₀ R) hm hHsmooth hσ hV hq hmpos hHpos hσpos heq
  have hconeAxis : ∀ᶠ a in atTop, (t a, (0 : Space)) ∈ physicalGraphTail s₀ R := by
    filter_upwards [hψ, eventually_gt_atTop (s₀ + B)] with a ha hlate
    have hs : s₀ < a + ψ a := by linarith only [(abs_le.mp ha).1, hlate]
    have hsim : (a + ψ a, (0 : Space)) ∈ Ioi s₀ ×ˢ ball 0 R :=
      ⟨hs, mem_ball_self (zero_lt_one.trans hR)⟩
    simpa only [similarityToPhysical, smul_zero, t] using mapsTo_similarityToPhysical s₀ R hsim
  have hrealized : ∀ᶠ a in atTop, f (t a) 0 =
      (m (t a) 0 / (h * Real.exp (-δ * a))) ^ (2 / ((p : ℝ) - 1)) *
        (V (t a) 0 + σ (t a) 0 ^ (-1 / 2 : ℝ) * q (t a) 0) := by
    filter_upwards [hconeAxis, hphaseAxis] with a ha hphasea
    dsimp only [f]
    rw [physical_corrected_field_apply, physicalAmplitude, hH (t a, 0) ha, hphasea, acousticScale]
  have hp' : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hα : 0 < 2 / ((p : ℝ) - 1) := div_pos (by norm_num) (sub_pos.mpr hp')
  obtain ⟨u₀, u₁, T, u, hu₀, hcu₀, hu₁, hcu₁, _, _, hT, _, hu, hext, hlim⟩ :=
    exists_forward_blowup_of_corrected_negative_time_axis (f := f) (s₀ := s₀)
      (Nat.le_of_lt hp) hR hf (fun t x ht₀ ht hx => hfPDE t x ⟨ht₀, ht, hx⟩)
      hδ hh hα hc hτ hperiod hP hψ hmAxis hσAxis hC hVAxis hqAxis hrealized
  exact ⟨u₀, u₁, T, u, hu₀, hcu₀, hu₁, hcu₁, hT, hu, hext, hlim⟩

end NLW

end
