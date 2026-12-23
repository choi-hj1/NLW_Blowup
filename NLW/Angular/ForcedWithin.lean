module

public import NLW.Angular.ForcedWave
public import NLW.Angular.LineForcing

import NLW.Angular.ForcedPeriod
import NLW.Angular.WithinIntegration
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Ring

/-! # Within-slab regularity of the forced Burgers wave

The characteristic integral is rescaled to the unit interval. Every evaluation of the
forcing then stays in the time domain, including at its endpoints.
-/

public section

open Set
open scoped ContDiff

namespace NLW

/-- The damped integral with a variable final time and fixed labels is jointly smooth
within the convex time domain and the space of labels. -/
theorem contDiffOn_dampedIntegral_with_labels {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : Set ℝ} {b κ₀ : ℝ} {g : ℝ × E → ℝ}
    (hT : Convex ℝ T) (hTd : UniqueDiffOn ℝ T) (h₀ : κ₀ ∈ T)
    (hg : ContDiffOn ℝ ∞ g (T ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun q : ℝ × E ↦ dampedIntegral b κ₀ (fun s ↦ g (s, q.2)) q.1)
      (T ×ˢ univ) := by
  let ψ (q : (ℝ × E) × ℝ) := κ₀ + (q.1.1 - κ₀) * q.2
  let H (p : ℝ × E) (t : ℝ) := Real.exp (-b * (p.1 - ψ (p, t))) * g (ψ (p, t), p.2)
  have hψ : ContDiff ℝ ∞ ψ := by unfold ψ; fun_prop
  have hmap : MapsTo (fun q : (ℝ × E) × ℝ ↦ (ψ q, q.1.2))
      ((T ×ˢ univ) ×ˢ Icc (0 : ℝ) 1) (T ×ˢ univ) := by
    intro q hq
    refine ⟨?_, mem_univ _⟩
    have ht : q.2 ∈ Icc (0 : ℝ) 1 := hq.2
    have hκ : q.1.1 ∈ T := hq.1.1
    have heq : ψ q = (1 - q.2) • κ₀ + q.2 • q.1.1 := by
      simp only [ψ, smul_eq_mul]
      ring
    change ψ q ∈ T
    rw [heq]
    exact hT h₀ hκ (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
  have hH : ContDiffOn ℝ ∞ (Function.uncurry H) ((T ×ˢ univ) ×ˢ Icc (0 : ℝ) 1) := by
    have hweight : ContDiff ℝ ∞ (fun q : (ℝ × E) × ℝ ↦ Real.exp (-b * (q.1.1 - ψ q))) := by
      fun_prop
    exact hweight.contDiffOn.mul (hg.comp (hψ.prodMk (contDiff_snd.comp contDiff_fst)).contDiffOn hmap)
  have hInt := contDiffOn_unit_intervalIntegral (hT.prod convex_univ)
    (hTd.prod uniqueDiffOn_univ) hH
  refine ((contDiff_fst.sub (contDiff_const (c := κ₀))).contDiffOn.smul hInt).congr ?_
  intro q _
  change dampedIntegral b κ₀ (fun s ↦ g (s, q.2)) q.1 = (q.1 - κ₀) • ∫ t in (0 : ℝ)..1, H q t
  unfold dampedIntegral
  simpa only [H, ψ, mul_zero, add_zero, mul_one, add_sub_cancel] using
    (intervalIntegral.smul_integral_comp_add_mul (a := 0) (b := 1)
      (fun t ↦ Real.exp (-b * (q.1 - t)) * g (t, q.2)) (q.1 - κ₀) κ₀).symm

/-- Smooth forcing within the time slab gives a jointly smooth Eulerian forced Burgers
wave up to the boundary. The subcritical bound is imposed on the endpoint labels. -/
theorem contDiffOn_forcedBurgWave {T : Set ℝ} {b n κ₀ : ℝ} {v : ℝ × ℝ}
    {a : ℝ × ℝ → ℝ} {F : ℝ × (ℝ × ℝ) × ℝ → ℝ}
    (hT : Convex ℝ T) (hTd : UniqueDiffOn ℝ T) (h₀ : κ₀ ∈ T)
    (ha : ContDiff ℝ ∞ a) (hF : ContDiffOn ℝ ∞ F (T ×ˢ univ))
    (hsmall : ∀ κ ∈ T, ∀ y₀, |n * a y₀ * burgIntegral b κ| < 1) :
    ContDiffOn ℝ ∞ (forcedBurgWave b n κ₀ v a F) (T ×ˢ univ) := by
  let D : Set (ℝ × (ℝ × ℝ) × ℝ) := T ×ˢ univ
  let P (q : ℝ × (ℝ × ℝ) × ℝ) := burgCharacteristic b n (a q.2.1) v q.2.1 q.2.2 q.1
  let J (q : ℝ × (ℝ × ℝ) × ℝ) := burgJacobian b n (a q.2.1) q.2.2 q.1
  let Q (q : ℝ × (ℝ × ℝ) × ℝ) := (q.1, burgCharacteristicLabel b n v a q)
  have hI := contDiff_burgIntegral b
  have hP : ContDiff ℝ ∞ P := by unfold P burgCharacteristic; fun_prop
  have hJ : ContDiff ℝ ∞ J := by unfold J burgJacobian; fun_prop
  have hQmap : MapsTo Q D D := fun _ hq ↦ ⟨hq.1, mem_univ _⟩
  have hQ : ContDiffOn ℝ ∞ Q D := by
    intro q hq
    let foot (p : ℝ × (ℝ × ℝ) × ℝ) := p.2.1 - (p.1 - 1) • v
    have hfoot : ContDiff ℝ ∞ foot := by unfold foot; fun_prop
    have harg : ContDiff ℝ ∞
        (fun p : ℝ × (ℝ × ℝ) × ℝ ↦ (n * a (foot p) * burgIntegral b p.1, p.2.2)) := by
      fun_prop
    have hangle := (cont_diff_at_burg_inverse (hsmall q.1 hq.1 (foot q))).comp q harg.contDiffAt
    exact (contDiffAt_fst.prodMk (hfoot.contDiffAt.prodMk hangle)).contDiffWithinAt
  have hg : ContDiffOn ℝ ∞ (fun q ↦ J q * F (P q)) D :=
    hJ.contDiffOn.mul (hF.comp hP.contDiffOn (fun _ hq ↦ ⟨hq.1, mem_univ _⟩))
  have hU := contDiffOn_dampedIntegral_with_labels (b := b) hT hTd h₀ hg
  have hJ₀ : ∀ q ∈ D, J q ≠ 0 := fun q hq ↦ (burgJacobian_pos (hsmall q.1 hq.1 q.2.1) _).ne'
  exact (hU.div hJ.contDiffOn hJ₀).comp hQ hQmap

/-- Smooth forcing on a closed half-space gives a jointly smooth forced wave throughout
the closed slab starting at the zero-data time. -/
theorem contDiffOn_forcedBurgWave_Icc {σ b n κ₀ κ₁ : ℝ} {v : ℝ × ℝ}
    {a : ℝ × ℝ → ℝ} {F : ℝ × (ℝ × ℝ) × ℝ → ℝ}
    (hσ : σ ≤ κ₀) (ha : ContDiff ℝ ∞ a) (hF : ContDiffOn ℝ ∞ F (Ici σ ×ˢ univ))
    (hsmall : ∀ κ ∈ Icc κ₀ κ₁, ∀ y₀, |n * a y₀ * burgIntegral b κ| < 1) :
    ContDiffOn ℝ ∞ (forcedBurgWave b n κ₀ v a F) (Icc κ₀ κ₁ ×ˢ univ) := by
  by_cases h : κ₀ < κ₁
  · exact contDiffOn_forcedBurgWave (convex_Icc ..) (uniqueDiffOn_Icc h) ⟨le_rfl, h.le⟩ ha
      (hF.mono fun _ hq ↦ ⟨hσ.trans hq.1.1, hq.2⟩) hsmall
  · refine (contDiffOn_const (c := (0 : ℝ))).congr ?_
    rintro ⟨κ, y, θ⟩ hq
    have heq : κ = κ₀ := le_antisymm (hq.1.2.trans (le_of_not_gt h)) hq.1.1
    subst κ
    exact forcedBurgWave_initial b n κ₀ v a F y θ

/-- The forced wave inherits any integer-turn angular period of the source on the
integration slab. -/
theorem periodic_forcedBurgWave_of_Icc {b n κ₀ κ : ℝ} {v y : ℝ × ℝ} {a : ℝ × ℝ → ℝ}
    {F : ℝ × (ℝ × ℝ) × ℝ → ℝ} {m : ℤ} (hκ : κ₀ ≤ κ)
    (hsmall : |n * a (y - (κ - 1) • v) * burgIntegral b κ| < 1)
    (hF : ∀ s ∈ Icc κ₀ κ, ∀ z, Function.Periodic (fun θ ↦ F (s, z, θ))
      (2 * Real.pi * (m : ℝ))) :
    Function.Periodic (fun θ ↦ forcedBurgWave b n κ₀ v a F (κ, y, θ))
      (2 * Real.pi * (m : ℝ)) := by
  let P : ℝ := 2 * Real.pi * (m : ℝ)
  have hcos : Function.Periodic Real.cos P := by
    simpa only [P, mul_comm] using Real.cos_periodic.int_mul m
  have hsin : Function.Periodic Real.sin P := by
    simpa only [P, mul_comm] using Real.sin_periodic.int_mul m
  intro θ
  simp only [forcedBurgWave, burgCharacteristicLabel, burg_inverse_add_int_mul_two_pi hsmall]
  let y₀ := y - (κ - 1) • v
  let θ₀ := burgInverse (n * a y₀ * burgIntegral b κ, θ)
  change forcedBurgCharacteristic b n (a y₀) κ₀ v y₀ (θ₀ + P) F κ =
    forcedBurgCharacteristic b n (a y₀) κ₀ v y₀ θ₀ F κ
  have hJ (s : ℝ) : burgJacobian b n (a y₀) (θ₀ + P) s = burgJacobian b n (a y₀) θ₀ s := by
    unfold burgJacobian
    rw [hsin θ₀]
  unfold forcedBurgCharacteristic dampedIntegral
  simp only [hJ]
  congr 1
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le hκ] at hs
  unfold burgCharacteristic
  dsimp only
  rw [hcos θ₀, add_right_comm θ₀ P]
  exact congrArg (fun t ↦ Real.exp (-b * (κ - s)) * (burgJacobian b n (a y₀) θ₀ s * t))
    (hF s hs _ _)

/-- The reconstructed rapid line forcing produces a jointly smooth forced wave on the
closed half-space starting at the zero-data time. -/
theorem contDiffOn_forcedBurgWave_lineForcing {b n κ₀ : ℝ} {v : ℝ × ℝ}
    {a : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)} {f : ProfilePoint → WaveLattice → ℂ}
    {p : WaveLattice} {M : ℕ} {φ : ℝ}
    (ha : ContDiff ℝ ∞ a) (hf : RapidProfile κ₀ S f) (hp : p.1 ≠ 0) (hM : 0 < M)
    (hsmall : ∀ κ ∈ Ici κ₀, ∀ y₀, |n * a y₀ * burgIntegral b κ| < 1) :
    ContDiffOn ℝ ∞ (forcedBurgWave b n κ₀ v a (lineForcing p M φ f)) (Ici κ₀ ×ˢ univ) :=
  contDiffOn_forcedBurgWave (convex_Ici κ₀) (uniqueDiffOn_Ici κ₀) le_rfl ha
    (contDiffOn_lineForcing hf hp hM) hsmall

/-- A reconstructed line source yields a smooth wave on a closed slab under the
subcritical bound restricted to that slab. -/
theorem contDiffOn_forcedBurgWave_lineForcing_Icc {σ b n κ₀ κ₁ : ℝ} {v : ℝ × ℝ}
    {a : ℝ × ℝ → ℝ} {S : Set (ℝ × ℝ)} {f : ProfilePoint → WaveLattice → ℂ}
    {p : WaveLattice} {M : ℕ} {φ : ℝ}
    (hσ : σ ≤ κ₀) (ha : ContDiff ℝ ∞ a) (hf : RapidProfile σ S f) (hp : p.1 ≠ 0) (hM : 0 < M)
    (hsmall : ∀ κ ∈ Icc κ₀ κ₁, ∀ y₀, |n * a y₀ * burgIntegral b κ| < 1) :
    ContDiffOn ℝ ∞ (forcedBurgWave b n κ₀ v a (lineForcing p M φ f)) (Icc κ₀ κ₁ ×ˢ univ) :=
  contDiffOn_forcedBurgWave_Icc hσ ha (contDiffOn_lineForcing hf hp hM) hsmall

/-- The forced wave from a line source has the full period of the angular cover. -/
theorem periodic_forcedBurgWave_lineForcing {b n κ₀ κ : ℝ} {v y : ℝ × ℝ} {a : ℝ × ℝ → ℝ}
    {f : ProfilePoint → WaveLattice → ℂ} {p : WaveLattice} {M : ℕ} {φ : ℝ}
    (hκ : κ₀ ≤ κ) (hM : 0 < M)
    (hsmall : |n * a (y - (κ - 1) • v) * burgIntegral b κ| < 1) :
    Function.Periodic (fun θ ↦ forcedBurgWave b n κ₀ v a (lineForcing p M φ f) (κ, y, θ))
      (2 * Real.pi * (M : ℝ)) := by
  simpa only [Int.cast_natCast] using
    periodic_forcedBurgWave_of_Icc (m := (M : ℤ)) hκ hsmall (fun s _ z ↦ by
      simpa only [Int.cast_natCast] using periodic_lineForcing (z := (s, z)) hM)

end NLW
