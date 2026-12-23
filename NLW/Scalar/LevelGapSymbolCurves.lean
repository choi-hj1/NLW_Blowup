module

public import NLW.Scalar.LevelGapSquareIdentification
public import NLW.Scalar.LevelStartBounds
public import NLW.Scalar.LevelCutoffSymbol
public import NLW.Scalar.LowCrossTime

import NLW.Scalar.NarrowWindowTime
import NLW.Scalar.AnnularSeparation
import NLW.Scalar.WeylCompactLimit
import NLW.Scalar.FourierField
import NLW.Scalar.WindowFourierDecay

import NLW.Oscillator.Existence

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Localized periodic Hill symbols for a level transition -/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform Matrix Matrix.Norms.Elementwise Topology

namespace NLW

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

/-- A smooth radial cutoff with support in the full radius and plateau
on the closed interval of half that radius. -/
@[expose] def levelGapRadialCutoff (k r x : ℝ) : ℝ :=
  Real.smoothTransition ((x - (k - r)) / (r / 2)) *
    Real.smoothTransition (((k + r) - x) / (r / 2))

/-- The two one-sided transitions are smooth for every fixed center and width. -/
theorem contDiff_levelGapRadialCutoff (k r : ℝ) :
    ContDiff ℝ ∞ (levelGapRadialCutoff k r) :=
  (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)).mul
  (Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub contDiff_id).div_const _))

/-- The cutoff is one throughout the closed half-width interval. -/
theorem levelGapRadialCutoff_eq_one {k r x : ℝ} (hr : 0 < r)
    (hx : x ∈ Icc (k - r / 2) (k + r / 2)) : levelGapRadialCutoff k r x = 1 := by
  rw [levelGapRadialCutoff, Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le,
    mul_one]
  · exact (le_div_iff₀ (half_pos hr)).2 (by linarith only [hx.2])
  · exact (le_div_iff₀ (half_pos hr)).2 (by linarith only [hx.1])

/-- The topological support fits inside the full-width interval. -/
theorem tsupport_levelGapRadialCutoff_subset {k r : ℝ} (hr : 0 < r) :
    tsupport (levelGapRadialCutoff k r) ⊆ Icc (k - r) (k + r) := by
  apply closure_minimal _ isClosed_Icc
  intro x hx
  by_contra hn
  apply hx
  rcases not_and_or.mp hn with hl | hu
  · rw [levelGapRadialCutoff, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge hl)) (half_pos hr).le),
      zero_mul]
  · rw [levelGapRadialCutoff, Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge hu)) (half_pos hr).le),
      mul_zero]

/-- The frequency-dependent generator in the unscaled Hill velocity coordinates. -/
@[expose] def levelGapGenerator (V : ℝ → ℝ) (x : ℝ × ℝ) : Mat :=
  annularHillGenerator x.1 (V x.2)

private theorem contDiff_levelGapGenerator {V : ℝ → ℝ} (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (levelGapGenerator V) := by
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  fin_cases i <;> fin_cases j
  · exact contDiff_const
  · exact contDiff_const
  · exact ((contDiff_fst.pow 2).add (hV.comp contDiff_snd)).neg
  · exact contDiff_const

/-- The three localized Hill profiles, ordered as the test, the identity
square factor, and the Cholesky square factor. -/
@[expose] def levelGapProfiles (V : ℝ → ℝ) (S : ℝ → Mat) (χ : ℝ → ℝ)
    (j : Fin 3) (x : ℝ × ℝ) : Mat :=
  ![χ x.1 ^ 2 • S x.2, χ x.1 • (1 : Mat),
    χ x.1 • cholesky2 (annularEnergyMatrix (S ∘ Prod.snd) (levelGapGenerator V) (0, 1) x)] j

private theorem levelGap_angle_fderiv {S : ℝ → Mat} (hS : ContDiff ℝ ∞ S)
    (k θ : ℝ) :
    fderiv ℝ (S ∘ (Prod.snd : ℝ × ℝ → ℝ)) (k, θ) (0, 1) = deriv S θ := by
  have hd := (hS.differentiable (by simp) θ).hasFDerivAt.comp (k, θ)
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  change HasFDerivAt (S ∘ Prod.snd) _ (k, θ) at hd
  rw [hd.fderiv]
  rfl

private theorem periodic_levelGapEnergy {V : ℝ → ℝ} {S : ℝ → Mat}
    (hS : ContDiff ℝ ∞ S)
    (hVp : Function.Periodic V Real.pi) (hSp : Function.Periodic S Real.pi) (k : ℝ) :
    Function.Periodic (fun θ ↦ annularEnergyMatrix (S ∘ Prod.snd)
      (levelGapGenerator V) (0, 1) (k, θ)) Real.pi := by
  have hpD : Function.Periodic (deriv S) Real.pi := by
    intro t
    exact (deriv_comp_add_const S Real.pi t).symm.trans
      (congrArg (fun f : ℝ → Mat ↦ deriv f t) (funext hSp))
  intro θ
  simp only [annularEnergyMatrix, levelGap_angle_fderiv hS, levelGapGenerator,
    Function.comp_apply, hpD θ, hVp θ, hSp θ]

private theorem contDiff_levelGapCholesky {V : ℝ → ℝ} {S : ℝ → Mat} {χ : ℝ → ℝ}
    {U : Set ℝ} (hU : IsOpen U) (hV : ContDiff ℝ ∞ V) (hS : ContDiff ℝ ∞ S)
    (hχ : ContDiff ℝ ∞ χ) (hχU : tsupport χ ⊆ U)
    (hpos : ∀ k ∈ U, ∀ θ, (annularEnergyMatrix (S ∘ Prod.snd)
      (levelGapGenerator V) (0, 1) (k, θ)).PosDef) :
    ContDiff ℝ ∞ (fun x : ℝ × ℝ ↦ χ x.1 • cholesky2
      (annularEnergyMatrix (S ∘ Prod.snd) (levelGapGenerator V) (0, 1) x)) := by
  let E := annularEnergyMatrix (S ∘ Prod.snd) (levelGapGenerator V) (0, 1)
  apply contDiff_iff_contDiffAt.mpr
  intro x
  let W : Set (ℝ × ℝ) := Prod.fst ⁻¹' U
  have hW : IsOpen W := hU.preimage continuous_fst
  by_cases hx : x ∈ W
  · exact (contDiffOn_localized_cholesky2
      (contDiffOn_annularEnergyMatrix (0, 1) hW (hS.comp contDiff_snd).contDiffOn
        (contDiff_levelGapGenerator hV).contDiffOn)
      (hχ.comp contDiff_fst).contDiffOn (fun p hp ↦ hpos p.1 hp p.2)).contDiffAt
        (hW.mem_nhds hx)
  · have hz := notMem_tsupport_iff_eventuallyEq.mp (fun hs ↦ hx (hχU hs))
    refine (contDiffAt_const (c := (0 : Mat))).congr_of_eventuallyEq ?_
    filter_upwards [continuous_fst.continuousAt.eventually hz] with y hy
    change χ y.1 • cholesky2 (E y) = 0
    rw [show χ y.1 = 0 from hy, zero_smul]

private theorem contDiff_levelGapProfiles {V : ℝ → ℝ} {S : ℝ → Mat} {χ : ℝ → ℝ}
    {U : Set ℝ} (hU : IsOpen U) (hV : ContDiff ℝ ∞ V) (hS : ContDiff ℝ ∞ S)
    (hχ : ContDiff ℝ ∞ χ) (hχU : tsupport χ ⊆ U)
    (hpos : ∀ k ∈ U, ∀ θ, (annularEnergyMatrix (S ∘ Prod.snd)
      (levelGapGenerator V) (0, 1) (k, θ)).PosDef)
    (j : Fin 3) : ContDiff ℝ ∞ (levelGapProfiles V S χ j) := by
  fin_cases j
  · exact ((hχ.comp contDiff_fst).pow 2).smul (hS.comp contDiff_snd)
  · exact (hχ.comp contDiff_fst).smul contDiff_const
  · exact contDiff_levelGapCholesky hU hV hS hχ hχU hpos

private theorem periodic_levelGapProfiles {V : ℝ → ℝ} {S : ℝ → Mat} {χ : ℝ → ℝ}
    (hS : ContDiff ℝ ∞ S) (hVp : Function.Periodic V Real.pi)
    (hSp : Function.Periodic S Real.pi) (j : Fin 3) (k : ℝ) :
    Function.Periodic (fun θ ↦ levelGapProfiles V S χ j (k, θ)) Real.pi := by
  intro θ
  have h := periodic_levelGapEnergy hS hVp hSp k θ
  change annularEnergyMatrix (S ∘ Prod.snd) (levelGapGenerator V) (0, 1) (k, θ + Real.pi) =
    annularEnergyMatrix (S ∘ Prod.snd) (levelGapGenerator V) (0, 1) (k, θ) at h
  simp only [levelGapProfiles, hSp θ, h]

/-- Every localized profile vanishes outside the radial cutoff. -/
theorem levelGapProfiles_eq_zero_of_cutoff_zero {V : ℝ → ℝ} {S : ℝ → Mat} {χ : ℝ → ℝ}
    {k : ℝ} (hk : χ k = 0) (j : Fin 3) (θ : ℝ) :
    levelGapProfiles V S χ j (k, θ) = 0 := by
  simp only [levelGapProfiles, hk, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_smul]
  fin_cases j <;> rfl

/-- A closed radial support inside the positive neighborhood yields globally
smooth periodic profiles with the same radial support. -/
theorem levelGapProfiles_spec {V : ℝ → ℝ} {S : ℝ → Mat} {χ : ℝ → ℝ}
    {U : Set ℝ} (hU : IsOpen U) (hV : ContDiff ℝ ∞ V) (hS : ContDiff ℝ ∞ S)
    (hVp : Function.Periodic V Real.pi) (hSp : Function.Periodic S Real.pi)
    (hχ : ContDiff ℝ ∞ χ) (hχU : tsupport χ ⊆ U)
    (hpos : ∀ k ∈ U, ∀ θ, (annularEnergyMatrix (S ∘ Prod.snd)
      (levelGapGenerator V) (0, 1) (k, θ)).PosDef) :
    ∀ j, ContDiff ℝ ∞ (levelGapProfiles V S χ j) ∧
      (∀ k, Function.Periodic (fun θ ↦ levelGapProfiles V S χ j (k, θ)) Real.pi) ∧
      (∀ k ∉ tsupport χ, ∀ θ, levelGapProfiles V S χ j (k, θ) = 0) :=
  fun j ↦ ⟨contDiff_levelGapProfiles hU hV hS hχ hχU hpos j,
    periodic_levelGapProfiles hS hVp hSp j,
    fun _ hk ↦ levelGapProfiles_eq_zero_of_cutoff_zero (image_eq_zero_of_notMem_tsupport hk) j⟩

/-- The principal Hill matrix is precisely the sum of the two localized
transpose squares. -/
theorem levelGapProfiles_square_eq {V : ℝ → ℝ} {S : ℝ → Mat} {χ : ℝ → ℝ}
    (hS : ContDiff ℝ ∞ S)
    (hpos : ∀ k, χ k ≠ 0 → ∀ θ, (annularEnergyMatrix (S ∘ Prod.snd)
      (levelGapGenerator V) (0, 1) (k, θ)).PosDef) (x : ℝ × ℝ) :
    let P := fun j ↦ levelGapProfiles V S χ j x
    χ x.1 ^ 2 • deriv S x.2 + (levelGapGenerator V x)ᵀ * P 0 +
      P 0 * levelGapGenerator V x = (P 1)ᵀ * P 1 + (P 2)ᵀ * P 2 := by
  obtain ⟨k, θ⟩ := x
  simpa only [levelGapProfiles, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Function.comp_apply, levelGap_angle_fderiv hS,
    show (1 : Fin 3) = Fin.succ 0 from rfl,
    show (2 : Fin 3) = Fin.succ (Fin.succ 0) from rfl] using
    annular_gap_cholesky_principal_eq (S ∘ Prod.snd) (levelGapGenerator V) (χ ∘ Prod.fst)
      (fun x hx ↦ hpos x.1 hx x.2) (k, θ)

/-- The angular radius of a covector in the Fourier convention of Mathlib. -/
@[expose] def levelGapAngularRadius (B : LevelMetric) (H : ℝ) (ξ : Space) : ℝ :=
  (2 * Real.pi) * Real.sqrt (levelMetricSq B (H • ξ))

/-- The actual low transition in Mathlib covectors equals the angular
transition with both threshold radii multiplied by the Fourier conversion. -/
theorem levelLowCutoffSymbol_eq_angular_transition {B : LevelMetric} {H lo hi : ℝ} {ξ : Space}
    (hlo : 0 ≤ lo) (hhi : lo < hi) (hB : 0 ≤ levelMetricSq B (H • ξ)) :
    levelLowCutoffSymbol ((lo / (2 * Real.pi)) ^ 2) ((hi / (2 * Real.pi)) ^ 2) B (H • ξ) =
      1 - Real.smoothTransition
        ((levelGapAngularRadius B H ξ ^ 2 - lo ^ 2) / (hi ^ 2 - lo ^ 2)) := by
  have hc : (2 * Real.pi : ℝ) ≠ 0 := (mul_pos zero_lt_two Real.pi_pos).ne'
  have hu : hi ^ 2 - lo ^ 2 ≠ 0 := (sub_pos.mpr (pow_lt_pow_left₀ hhi hlo (by decide))).ne'
  have hcu : (hi / (2 * Real.pi)) ^ 2 - (lo / (2 * Real.pi)) ^ 2 ≠ 0 := by
    rw [div_pow, div_pow, ← sub_div]
    exact div_ne_zero hu (pow_ne_zero _ hc)
  unfold levelLowCutoffSymbol levelLowProfile levelGapAngularRadius
  rw [mul_pow, Real.sq_sqrt hB]
  congr 2
  field_simp [hc, hu, hcu]

/-- Converting both the center and the width places the physical transition
inside the region on which the angular Hill cutoff equals one. -/
theorem levelGapRadialCutoff_eq_one_on_levelTransition
    {n w : ℕ → ℝ} {j : ℕ} (hw : 0 < w j) {s : ℝ}
    (hs : s ∈ Icc
      (levelTransitionLo (fun i ↦ n i / (2 * Real.pi)) (fun i ↦ w i / (2 * Real.pi)) j)
      (levelTransitionHi (fun i ↦ n i / (2 * Real.pi)) (fun i ↦ w i / (2 * Real.pi)) j)) :
    levelGapRadialCutoff (n j) (w j) ((2 * Real.pi) * s) = 1 := by
  have hc : 0 < 2 * Real.pi := by positivity
  have hl : n j / (2 * Real.pi) - w j / (2 * Real.pi) / 2 ≤ s :=
    (sub_le_sub_left (min_le_left _ _) _).trans hs.1
  have hu : s ≤ n j / (2 * Real.pi) + w j / (2 * Real.pi) / 2 :=
    hs.2.trans (add_le_add_right (min_le_left _ _) _)
  apply levelGapRadialCutoff_eq_one hw
  constructor
  · rw [mul_comm (2 * Real.pi) s]
    apply (div_le_iff₀ hc).mp
    convert hl using 1
    ring
  · rw [mul_comm (2 * Real.pi) s]
    apply (le_div_iff₀ hc).mp
    convert hu using 1
    ring

/-- A fixed oscillator metric can be used across each sufficiently small
transition about a certified center. The width is selected inside the joint
positivity neighborhood before choosing the physical transition. -/
theorem exists_oscillator_levelGapProfiles :
    ∃ p₀ : ℕ, 3 ≤ p₀ ∧
      ∀ {p : ℕ} {P v : ℝ → ℝ}, Odd p → p₀ ≤ p →
        (∀ θ, HasDerivAt P (v θ) θ) → (∀ θ, HasDerivAt v (-(P θ ^ p)) θ) →
        0 < P 0 → v 0 = 0 →
        IsLeast {r : ℝ | 0 < r ∧ Function.Periodic P r} (2 * Real.pi) →
        let V := fun θ ↦ (p : ℝ) * P θ ^ (p - 1)
        ∃ n : ℕ → ℝ, StrictMono n ∧ Tendsto n atTop atTop ∧
          ∀ i, ∃ r : ℝ, 0 < r ∧ r < n i ∧
            ∃ S : ℝ → Mat, ContDiff ℝ ∞ S ∧ (∀ θ, (S θ).IsSymm) ∧
              (let χ := levelGapRadialCutoff (n i) r
               (∀ k ∈ Icc (n i - r) (n i + r), ∀ θ, (annularEnergyMatrix (S ∘ Prod.snd)
                 (levelGapGenerator V) (0, 1) (k, θ)).PosDef) ∧
               ∀ j, ContDiff ℝ ∞ (levelGapProfiles V S χ j) ∧
                 (∀ k, Function.Periodic (fun θ ↦ levelGapProfiles V S χ j (k, θ)) Real.pi) ∧
                 ∀ k ∉ Icc (n i - r) (n i + r), ∀ θ, levelGapProfiles V S χ j (k, θ) = 0) := by
  obtain ⟨_, _, p₀, hp₀, hgaps⟩ := exists_oscillator_joint_annular_gap_neighborhoods
  refine ⟨p₀, hp₀, ?_⟩
  intro p P v hp hpmin hP hv hP₀ hv₀ hleast V
  obtain ⟨n, w, hmono, htop, hg⟩ := hgaps hp hpmin hP hv hP₀ hv₀ hleast
  have hV : ContDiff ℝ ∞ V := contDiff_const.mul ((oscillator_contDiff hP hv).1.pow _)
  let η := Real.sqrt (((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
  have hη : 0 < η := Real.sqrt_pos_of_pos (by positivity)
  have hηsq : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1) := Real.sq_sqrt (by positivity)
  have hp₁ : 1 < p := (show 1 < 3 by decide).trans_le (hp₀.trans hpmin)
  have hVp : Function.Periodic V Real.pi := oscillator_hill_potential_periodic hp hP hv hv₀
    (oscillator_zero_at_quarter_period_endpoints hp hp₁ hη hηsq hP hv hP₀ hv₀ hleast).2
  refine ⟨n, hmono, htop, fun i ↦ ?_⟩
  obtain ⟨hw, hn, hmetric⟩ := hg i
  have hcenter : n i ∈ Ioo (n i - 4 * w i) (n i + 4 * w i) :=
    ⟨by linarith only [hw], by linarith only [hw]⟩
  obtain ⟨S, hS, hSp, hsym, U, hU, hmem, _, hpos⟩ := hmetric (n i) hcenter
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU (n i) hmem
  let r := min ε (w i) / 2
  have hr : 0 < r := half_pos (lt_min hε hw)
  have hrε : r < ε := by
    have := min_le_left ε (w i)
    dsimp only [r]
    linarith only [this, hε]
  have hrn : r < n i := by
    have := min_le_right ε (w i)
    dsimp only [r]
    linarith only [this, hn, hw]
  have hsub : Icc (n i - r) (n i + r) ⊆ U := by
    intro k hk
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith only [hk.1, hrε], by linarith only [hk.2, hrε]⟩
  refine ⟨r, hr, hrn, S, hS, hsym, fun k hk θ ↦ hpos k (hsub hk) θ, ?_⟩
  intro j
  have hχ := tsupport_levelGapRadialCutoff_subset (k := n i) hr
  have hpj := levelGapProfiles_spec hU hV hS hVp hSp (contDiff_levelGapRadialCutoff _ _)
    (hχ.trans hsub) (fun k hk θ ↦ hpos k hk θ) j
  exact ⟨hpj.1, hpj.2.1, fun k hk ↦ hpj.2.2 k (fun h ↦ hk (hχ h))⟩

/-- Evaluating a radially localized Hill profile on the squared metric radius
is smooth through zero because the profile vanishes on a neighborhood of zero. -/
theorem contDiff_levelGapProfiles_sqrt {V : ℝ → ℝ} {S : ℝ → Mat} {χ : ℝ → ℝ}
    {j : Fin 3} {l : ℝ} (hl : 0 < l)
    (hP : ContDiff ℝ ∞ (levelGapProfiles V S χ j))
    (hzero : ∀ k < l, ∀ θ, levelGapProfiles V S χ j (k, θ) = 0) :
    ContDiff ℝ ∞ (fun x : ℝ × ℝ ↦
      levelGapProfiles V S χ j ((2 * Real.pi) * Real.sqrt x.1, x.2)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro x
  by_cases hx : 0 < x.1
  · exact hP.contDiffAt.comp x
      ((contDiffAt_const.mul (contDiffAt_fst.sqrt hx.ne')).prodMk contDiffAt_snd)
  · have hcont : Continuous (fun x : ℝ × ℝ ↦ (2 * Real.pi) * Real.sqrt x.1) :=
      continuous_const.mul (Real.continuous_sqrt.comp continuous_fst)
    have hlt : (2 * Real.pi) * Real.sqrt x.1 < l := by
      rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_gt hx), mul_zero]
      exact hl
    refine (contDiffAt_const (c := (0 : Mat))).congr_of_eventuallyEq ?_
    filter_upwards [hcont.continuousAt.eventually_lt continuousAt_const hlt] with y hy
    exact hzero _ hy _

/-- The three smooth physical symbols use the angular metric radius, with the
time-dependent scale evaluated at fixed Mathlib Fourier covector. -/
@[expose] def levelGapPhysicalProfile (V : ℝ → ℝ) (S : ℝ → Mat) (χ : ℝ → ℝ)
    (j : Fin 3) (B : ℝ × Space → LevelMetric) (H θ : ℝ → ℝ)
    (t : ℝ) (y ξ : Space) : Mat :=
  levelGapProfiles V S χ j (levelGapAngularRadius (B (t, y)) (H t) ξ, θ t)

/-- Joint smoothness of a physical profile in time, position and covector. -/
theorem contDiff_levelGapPhysicalProfile {V : ℝ → ℝ} {S : ℝ → Mat} {χ : ℝ → ℝ}
    {j : Fin 3} {l : ℝ} (hl : 0 < l)
    (hP : ContDiff ℝ ∞ (levelGapProfiles V S χ j))
    (hzero : ∀ k < l, ∀ θ, levelGapProfiles V S χ j (k, θ) = 0)
    {B : ℝ × Space → LevelMetric} {H θ : ℝ → ℝ}
    (hB : ContDiff ℝ ∞ B) (hH : ContDiff ℝ ∞ H) (hθ : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ (fun x : (ℝ × Space) × Space ↦
      levelGapPhysicalProfile V S χ j B H θ x.1.1 x.1.2 x.2) :=
  (contDiff_levelGapProfiles_sqrt hl hP hzero).comp
    ((contDiff_levelMetricSq.comp ((hB.comp contDiff_fst).prodMk
      ((hH.comp contDiff_fst.fst).smul contDiff_snd))).prodMk (hθ.comp contDiff_fst.fst))

/-- The zeroth symbol has a fast angular derivative and a slow radial
cutoff derivative. The radius is differentiated with covector held fixed. -/
theorem hasDerivAt_levelGapPhysicalProfile_zero
    {V : ℝ → ℝ} {S : ℝ → Mat} {χ : ℝ → ℝ}
    (hS : ContDiff ℝ ∞ S) (hχ : ContDiff ℝ ∞ χ)
    {B : ℝ × Space → LevelMetric} {H θ : ℝ → ℝ}
    (hB : ContDiff ℝ ∞ B) (hH : ContDiff ℝ ∞ H)
    (hHp : ∀ t, 0 < H t) {c : ℝ} (hc : 0 < c)
    (hell : ∀ t y ξ, c * ‖ξ‖ ^ 2 ≤ levelMetricSq (B (t, y)) ξ)
    (t : ℝ) (y ξ : Space) (hθ : HasDerivAt θ (H t)⁻¹ t) :
    let k := fun a ↦ levelGapAngularRadius (B (a, y)) (H a) ξ
    HasDerivAt (fun a ↦ levelGapPhysicalProfile V S χ 0 B H θ a y ξ)
      ((H t)⁻¹ • (χ (k t) ^ 2 • deriv S (θ t)) +
        (2 * χ (k t) * deriv χ (k t) * deriv k t) • S (θ t)) t := by
  intro k
  have hk : DifferentiableAt ℝ k t := by
    by_cases hξ : ξ = 0
    · subst ξ
      have he : k = 0 := by
        funext a
        simp [k, levelGapAngularRadius, levelMetricSq]
      rw [he]
      exact differentiableAt_const _
    · have hsq : 0 < levelMetricSq (B (t, y)) (H t • ξ) :=
        (mul_pos hc (pow_pos (norm_pos_iff.mpr (smul_ne_zero (hHp t).ne' hξ)) 2)).trans_le
          (hell t y _)
      have hj : ContDiff ℝ ∞ (fun a ↦ levelMetricSq (B (a, y)) (H a • ξ)) :=
        contDiff_levelMetricSq.comp ((hB.comp (contDiff_id.prodMk contDiff_const)).prodMk
          (hH.smul contDiff_const))
      exact ((hj.differentiable (by simp) t).sqrt hsq.ne').const_mul _
  have h := hasDerivAt_annular_gap_physical_test (M := S ∘ Prod.snd)
    ((hS.comp contDiff_snd).differentiable (by simp) (k t, θ t))
    ((hχ.differentiable (by simp) (k t)).hasDerivAt) hk.hasDerivAt hθ
  have hz : fderiv ℝ (S ∘ (Prod.snd : ℝ × ℝ → ℝ)) (k t, θ t) (deriv k t, 0) = 0 := by
    have hd := (hS.differentiable (by simp) (θ t)).hasFDerivAt.comp (k t, θ t)
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
    change HasFDerivAt (S ∘ Prod.snd) _ (k t, θ t) at hd
    rw [hd.fderiv]
    change fderiv ℝ S (θ t) 0 = 0
    exact map_zero _
  change HasDerivAt (fun a ↦ χ (k a) ^ 2 • S (θ a)) _ t
  change HasDerivAt (fun a ↦ χ (k a) ^ 2 • S (θ a))
    ((H t)⁻¹ • (χ (k t) ^ 2 • fderiv ℝ (S ∘ Prod.snd) (k t, θ t) (0, 1)) +
      ((2 * χ (k t) * deriv χ (k t) * deriv k t) • S (θ t) +
        χ (k t) ^ 2 • fderiv ℝ (S ∘ Prod.snd) (k t, θ t) (deriv k t, 0))) t at h
  rw [levelGap_angle_fderiv hS, hz, smul_zero, add_zero] at h
  exact h

/-- The exterior value is assigned to shift zero and the compact spatial
difference is Fourier transformed at all other shifts. -/
@[expose] def levelGapShiftAmplitude (f : Space → Space → ℂ) (e : Space → ℂ)
    (z ξ : Space) : ℂ :=
  compactWeylShiftAmplitude (fun p : Unit × Space ↦ e p.2)
    (fun p : Unit × Space × Space ↦ f p.2.1 p.2.2 - e p.2.2) ((), z, ξ)

/-- The spatial shift representation recovers the physical entry, including
its constant exterior. -/
theorem integral_levelGapShiftAmplitude (f : Space → Space → ℂ) (e : Space → ℂ)
    (y ξ : Space) (hf : ContDiff ℝ 8 (fun x ↦ f x ξ - e ξ))
    (hs : HasCompactSupport (fun x ↦ f x ξ - e ξ)) :
    (∫ z, shiftPhase z y * levelGapShiftAmplitude f e z ξ ∂(volume + Measure.dirac 0)) =
      f y ξ := by
  simpa only [levelGapShiftAmplitude, shiftPhase, smul_eq_mul, add_sub_cancel] using
    integral_compactWeylShiftAmplitude (fun p : Unit × Space ↦ e p.2)
      (fun p : Unit × Space × Space ↦ f p.2.1 p.2.2 - e p.2.2) () y ξ hf hs

/-- The Fourier density has even-order bracket decay. The exterior bound
contributes only at zero shift. -/
@[expose] def levelGapShiftEnvelope (n : ℕ) (K : Set Space) (L E : ℝ) (z : Space) : ℝ :=
  if z = 0 then E else compactFourierDecayConstant n K * L * japaneseBracket z ^ (-(↑(2 * n) : ℤ))

private theorem measurable_levelGapShiftEnvelope (n : ℕ) (K : Set Space) (L E : ℝ) :
    Measurable (levelGapShiftEnvelope n K L E) :=
  Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const
    (((lipschitzWith_japaneseBracket (E := Space)).continuous.zpow₀ _
      (fun z ↦ Or.inl (japaneseBracket_pos z).ne')).measurable.const_mul _)

private theorem levelGapShiftEnvelope_nonneg (n : ℕ) (K : Set Space) {L E : ℝ}
    (hL : 0 ≤ L) (hE : 0 ≤ E) (z : Space) : 0 ≤ levelGapShiftEnvelope n K L E z := by
  unfold levelGapShiftEnvelope
  split
  · exact hE
  · exact mul_nonneg (mul_nonneg (by unfold compactFourierDecayConstant; positivity) hL)
      (zpow_nonneg (japaneseBracket_pos z).le _)

/-- Compact-support spatial bounds and the exterior value control the actual
Fourier amplitudes, including amplitudes formed from covector derivatives. -/
theorem norm_levelGapShiftAmplitude_le {n : ℕ} {K : Set Space} (hK : IsCompact K)
    {f : Space → Space → ℂ} {e : Space → ℂ} {L E : ℝ}
    (hf : ∀ ξ, ContDiff ℝ (2 * n : ℕ) (fun y ↦ f y ξ - e ξ))
    (hs : ∀ ξ, tsupport (fun y ↦ f y ξ - e ξ) ⊆ K)
    (hj : ∀ j ≤ 2 * n, ∀ y ξ, ‖iteratedFDeriv ℝ j (fun x ↦ f x ξ - e ξ) y‖ ≤ L)
    (he : ∀ ξ, ‖e ξ‖ ≤ E) (z ξ : Space) :
    ‖levelGapShiftAmplitude f e z ξ‖ ≤ levelGapShiftEnvelope n K L E z := by
  by_cases hz : z = 0
  · simpa only [levelGapShiftAmplitude, levelGapShiftEnvelope, compactWeylShiftAmplitude,
      ite_eq_left hz] using he ξ
  · simpa only [levelGapShiftAmplitude, levelGapShiftEnvelope, compactWeylShiftAmplitude,
      ite_eq_right hz] using norm_fourier_le_compact_derivative_bound hK (hf ξ) (hs ξ)
        (fun j hj' y ↦ hj j hj' y ξ) z

/-- A moment of degree d uses only the gap between the spatial decay order
and the dimension. The estimate is linear in the spatial and exterior bounds. -/
theorem levelGapShiftEnvelope_moment {n d : ℕ} (hd : d + 4 ≤ 2 * n)
    {K : Set Space} {L E : ℝ} (hL : 0 ≤ L) (_hE : 0 ≤ E) :
    let A := levelGapShiftEnvelope n K L E
    Integrable (fun z ↦ A z * (1 + ‖z‖) ^ d) (volume + Measure.dirac 0) ∧
      (∫ z, A z * (1 + ‖z‖) ^ d ∂(volume + Measure.dirac 0)) ≤
        (2 ^ d * compactFourierDecayConstant n K * L) *
          (∫ z : Space, japaneseBracket z ^ (-4 : ℤ)) + E := by
  intro A
  let C := compactFourierDecayConstant n K * L
  let B (z : Space) := C * japaneseBracket z ^ (-(↑(2 * n) : ℤ)) * (1 + ‖z‖) ^ d
  let D (z : Space) := (2 ^ d * C) * japaneseBracket z ^ (-4 : ℤ)
  have hC : 0 ≤ C := by
    dsimp only [C, compactFourierDecayConstant]
    positivity
  have hBm : Measurable B := by
    exact (((lipschitzWith_japaneseBracket (E := Space)).continuous.zpow₀ _
      (fun z ↦ Or.inl (japaneseBracket_pos z).ne')).measurable.const_mul C).mul
      ((measurable_const.add continuous_norm.measurable).pow_const _)
  have hBD (z : Space) : B z ≤ D z := by
    have hb := japaneseBracket_pos z
    have hpow : (1 + ‖z‖) ^ d ≤ (2 * japaneseBracket z) ^ d :=
      pow_le_pow_left₀ (by positivity) (by
        linarith only [one_le_japaneseBracket z, norm_le_japaneseBracket z]) d
    have he : -(↑(2 * n) : ℤ) + (d : ℤ) ≤ -4 := by omega
    calc
      B z ≤ (C * japaneseBracket z ^ (-(↑(2 * n) : ℤ))) * (2 * japaneseBracket z) ^ d :=
        mul_le_mul_of_nonneg_left hpow (mul_nonneg hC (zpow_nonneg hb.le _))
      _ = (2 ^ d * C) * japaneseBracket z ^ (-(↑(2 * n) : ℤ) + (d : ℤ)) := by
        rw [mul_pow, zpow_add₀ hb.ne', zpow_natCast]
        ring
      _ ≤ D z := mul_le_mul_of_nonneg_left
        (zpow_le_zpow_right₀ (one_le_japaneseBracket z) he) (by positivity)
  have hDi : Integrable D := integrable_japaneseBracket_neg_four.const_mul _
  have hBi : Integrable B := hDi.mono' hBm.aestronglyMeasurable (.of_forall fun z ↦ by
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hC
      (zpow_nonneg (japaneseBracket_pos z).le _)) (by positivity))]
    exact hBD z)
  have hAE : (fun z ↦ A z * (1 + ‖z‖) ^ d) =ᵐ[volume] B :=
    (Measure.ae_ne volume (0 : Space)).mono fun z hz ↦ by
      simp only [A, B, C, levelGapShiftEnvelope, ite_eq_right hz]
  have hi := hBi.congr hAE.symm
  have hj : Integrable (fun z ↦ A z * (1 + ‖z‖) ^ d) (Measure.dirac 0) :=
    integrable_dirac eNorm_lt_top
  refine ⟨hi.add_measure hj, ?_⟩
  rw [integral_add_measure hi hj, integral_congr_ae hAE, integral_dirac]
  simp only [A, levelGapShiftEnvelope, ite_true, norm_zero, add_zero, one_pow, mul_one]
  have h := integral_mono hBi hDi hBD
  rw [show (∫ z, D z) = (2 ^ d * C) * ∫ z : Space, japaneseBracket z ^ (-4 : ℤ) from
    integral_const_mul _ _] at h
  simpa only [C, mul_assoc] using add_le_add_left h E

/-- The fixed-covector time derivative commutes with the exterior-atom split
and Fourier transformation of the compact deviation. -/
theorem hasDerivAt_levelGapShiftAmplitude {K : Set Space} (hK : IsCompact K)
    {f ft : ℝ → Space → Space → ℂ} {e et : ℝ → Space → ℂ} {a : ℝ}
    (hsm : ∀ ξ, ContDiff ℝ 1 (fun p : ℝ × Space ↦ f p.1 p.2 ξ - e p.1 ξ))
    (hext : ∀ t y ξ, y ∉ K → f t y ξ = e t ξ)
    (hf : ∀ y ξ, HasDerivAt (fun t ↦ f t y ξ) (ft a y ξ) a)
    (he : ∀ ξ, HasDerivAt (fun t ↦ e t ξ) (et a ξ) a) (z ξ : Space) :
    HasDerivAt (fun t ↦ levelGapShiftAmplitude (f t) (e t) z ξ)
      (levelGapShiftAmplitude (ft a) (et a) z ξ) a := by
  by_cases hz : z = 0
  · simpa only [levelGapShiftAmplitude, compactWeylShiftAmplitude, ite_eq_left hz] using he ξ
  · simpa only [levelGapShiftAmplitude, compactWeylShiftAmplitude, ite_eq_right hz] using
      hasDerivAt_compact_spatial_fourier_time hK (f := fun t y ↦ f t y ξ - e t ξ) (hsm ξ) (fun t y hy ↦ sub_eq_zero.mpr
        (hext t y ξ hy)) (fun y ↦ (hf y ξ).sub (he ξ)) z

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Σ" => (volume + Measure.dirac (0 : Space))

/-- An amplitude has a differentiable Weyl curve when each slice is
quantizable and both fixed-covector derivatives have a common integrable
envelope on a time neighborhood. The resulting derivative is in operator norm. -/
theorem exists_hasDerivAt_levelGapWeylCurve
    {q qt qtt : ℝ → Space → Space → ℂ}
    (hm : ∀ t, Measurable (Function.uncurry (q t)))
    (hmt : ∀ t, Measurable (Function.uncurry (qt t)))
    (hlocal : ∀ a : ℝ, ∃ r > (0 : ℝ), ∃ A : Space → ℝ, Integrable A Σ ∧
      ∀ z, ∀ t ∈ Metric.ball a r, ∀ ξ,
        ‖q t z ξ‖ ≤ A z ∧ ‖qt t z ξ‖ ≤ A z ∧ ‖qtt t z ξ‖ ≤ A z ∧
        HasDerivAt (fun s ↦ q s z ξ) (qt t z ξ) t ∧
        HasDerivAt (fun s ↦ qt s z ξ) (qtt t z ξ) t) :
    ∃ S T : ℝ → L² →L[ℂ] L²,
      (∀ t (u : L²), S t u =ᵐ[volume] weylFourierOp Σ (q t) u) ∧
      (∀ t (u : L²), T t u =ᵐ[volume] weylFourierOp Σ (qt t) u) ∧
      ∀ t, HasDerivAt S (T t) t := by
  classical
  have hs (a : ℝ) : ∃ S : L² →L[ℂ] L², ∀ u : L²,
      S u =ᵐ[volume] weylFourierOp Σ (q a) u := by
    obtain ⟨r, hr, A, hA, hb⟩ := hlocal a
    obtain ⟨S, hS, _⟩ := exists_weylFourierOp_clm (hm a) hA
      (.of_forall fun z ξ ↦ (hb z a (Metric.mem_ball_self hr) ξ).1)
    exact ⟨S, hS⟩
  have ht (a : ℝ) : ∃ T : L² →L[ℂ] L², ∀ u : L²,
      T u =ᵐ[volume] weylFourierOp Σ (qt a) u := by
    obtain ⟨r, hr, A, hA, hb⟩ := hlocal a
    obtain ⟨T, hT, _⟩ := exists_weylFourierOp_clm (hmt a) hA
      (.of_forall fun z ξ ↦ (hb z a (Metric.mem_ball_self hr) ξ).2.1)
    exact ⟨T, hT⟩
  choose S hS using hs
  choose T hT using ht
  refine ⟨S, T, hS, hT, fun a ↦ ?_⟩
  obtain ⟨r, hr, A, hA, hb⟩ := hlocal a
  let J := Metric.ball a r
  let p (s : ℝ) := if s ∈ J then q s else q a
  let R (s : ℝ) := if s ∈ J then S s else S a
  have hp (s : ℝ) (hs : s ∈ J) : p s = q s := ite_eq_left hs
  have hR : ∀ t (u : L²), R t u =ᵐ[volume] weylFourierOp Σ (p t) u := by
    intro t u
    by_cases h : t ∈ J
    · simpa only [p, R, ite_eq_left h] using hS t u
    · simpa only [p, R, ite_eq_right h] using hS a u
  have heq (t : ℝ) (ht : t ∈ J) : ∀ᶠ s in 𝓝 t, p s = q s :=
    (show ∀ᶠ s in 𝓝 t, s ∈ J from Metric.isOpen_ball.mem_nhds ht).mono
      fun s hs ↦ hp s hs
  have hD : HasDerivAt R (T a) a := by
    refine hasDerivAt_weylFourierOp_clm (qtt := qtt) hr hA ?_ (hmt a) ?_
      (.of_forall fun z ξ ↦ (hb z a (Metric.mem_ball_self hr) ξ).2.1) hR (hT a) ?_
    · intro t
      by_cases ht : t ∈ J
      · simpa only [p, ite_eq_left ht] using hm t
      · simpa only [p, ite_eq_right ht] using hm a
    · intro t
      refine .of_forall fun z ξ ↦ ?_
      by_cases ht : t ∈ J
      · simpa only [p, ite_eq_left ht] using (hb z t ht ξ).1
      · simpa only [p, ite_eq_right ht] using (hb z a (Metric.mem_ball_self hr) ξ).1
    · refine .of_forall fun z t ht ξ ↦ ?_
      obtain ⟨_, _, hbound, hd, hdt⟩ := hb z t ht ξ
      exact ⟨hd.congr_of_eventuallyEq ((heq t ht).mono fun s hs ↦ congrFun (congrFun hs z) ξ),
        hdt, hbound⟩
  exact hD.congr_of_eventuallyEq ((show ∀ᶠ s in 𝓝 a, s ∈ J from Metric.ball_mem_nhds a hr).mono fun s hs ↦
    (ite_eq_left hs : R s = S s).symm)

/-- The time derivative at fixed values of all spatial parameters. -/
@[expose] def levelGapTimeJet {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : ℝ × X → ℂ) (x : ℝ × X) : ℂ :=
  fderiv ℝ f x (1, 0)

private theorem contDiff_levelGapTimeJet
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : ℝ × X → ℂ}
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (levelGapTimeJet f) :=
  (hf.fderiv_right (by simp : ∞ + 1 ≤ (∞ : ℕ∞ω))).clm_apply contDiff_const

private theorem hasDerivAt_levelGapTimeJet
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : ℝ × X → ℂ}
    (hf : ContDiff ℝ ∞ f) (a : ℝ) (x : X) :
    HasDerivAt (fun s ↦ f (s, x)) (levelGapTimeJet f (a, x)) a :=
  (hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt a
    ((hasDerivAt_id a).prodMk (hasDerivAt_const a x))

private theorem measurable_levelGapShiftAmplitude {f : Space → Space → ℂ} {e : Space → ℂ}
    (hf : Measurable (Function.uncurry f)) (he : Measurable e) :
    Measurable (Function.uncurry (levelGapShiftAmplitude f e)) := by
  have hg : Measurable (fun p : Space × Space ↦ f p.2 p.1 - e p.1) :=
    (hf.comp (measurable_snd.prodMk measurable_fst)).sub (he.comp measurable_fst)
  have h := (measurable_spatialFourierSlices hg).comp (measurable_snd.prodMk measurable_fst)
  exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    (he.comp measurable_snd) h

private theorem levelGapTimeJet_eq_of_eventuallyEq
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : ℝ × X → ℂ} {g : ℝ × Y → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {t : ℝ} {x : X} {y : Y}
    (he : (fun s ↦ f (s, x)) =ᶠ[𝓝 t] fun s ↦ g (s, y)) :
    levelGapTimeJet f (t, x) = levelGapTimeJet g (t, y) :=
  ((hasDerivAt_levelGapTimeJet hf t x).congr_of_eventuallyEq he.symm).unique
    (hasDerivAt_levelGapTimeJet hg t y)

private theorem levelGapTimeJet_eq_zero_of_eventuallyEq
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : ℝ × X → ℂ}
    (hf : ContDiff ℝ ∞ f) {t : ℝ} {x : X}
    (he : (fun s ↦ f (s, x)) =ᶠ[𝓝 t] 0) : levelGapTimeJet f (t, x) = 0 :=
  ((hasDerivAt_levelGapTimeJet hf t x).congr_of_eventuallyEq he.symm).unique
    (hasDerivAt_const t 0)

private theorem levelGapShiftAmplitude_local_bound {K : Set Space} (hK : IsCompact K)
    {f : ℝ × (Space × Space) → ℂ} {e : ℝ × Space → ℂ}
    (hf : ContDiff ℝ ∞ f) (he : ContDiff ℝ ∞ e)
    (hKext : ∀ t y ξ, y ∉ K → f (t, y, ξ) = e (t, ξ))
    {a r : ℝ} {F : Set Space} (hF : IsCompact F)
    (hzero : ∀ t ∈ Metric.ball a r, ∀ ξ ∉ F, (∀ y, f (t, y, ξ) = 0) ∧ e (t, ξ) = 0) :
    ∃ C ≥ (0 : ℝ), ∀ t ∈ Metric.ball a r, ∀ z ξ,
      ‖levelGapShiftAmplitude (fun y ν ↦ f (t, y, ν)) (fun ν ↦ e (t, ν)) z ξ‖ ≤
        levelGapShiftEnvelope 2 K C C z := by
  let G (p : (ℝ × Space) × Space) := f (p.1.1, p.2, p.1.2) - e p.1
  have hG : ContDiff ℝ ∞ G :=
    (hf.comp (contDiff_fst.fst.prodMk (contDiff_snd.prodMk contDiff_fst.snd))).sub
      (he.comp contDiff_fst)
  have hgK (p : ℝ × Space) : tsupport (fun y ↦ G (p, y)) ⊆ K :=
    closure_minimal (fun y hy ↦ by
      by_contra hn
      exact hy (sub_eq_zero.mpr (hKext p.1 y p.2 hn))) hK.isClosed
  have hJ := (isCompact_closedBall a r).prod hF
  obtain ⟨C, hC, hj⟩ := exists_uniform_spatial_jet_of_compact_parameters hJ hK
    (fun _ _ ↦ hG.contDiffAt) (fun p _ ↦ hgK p) 4
  obtain ⟨D, hD⟩ := hJ.exists_bound_of_continuousOn he.continuous.continuousOn
  refine ⟨C + max D 0, by positivity, ?_⟩
  intro t ht z ξ
  apply norm_levelGapShiftAmplitude_le hK
  · intro ν
    have hh : ContDiff ℝ ∞ (fun y : Space ↦ G ((t, ν), y)) :=
      hG.comp (contDiff_const.prodMk contDiff_id)
    exact hh.of_le (by simp)
  · intro ν
    exact hgK (t, ν)
  · intro m hm y ν
    by_cases hν : ν ∈ F
    · exact (hj (t, ν) ⟨Metric.ball_subset_closedBall ht, hν⟩ m hm y).trans
        (le_add_of_nonneg_right (le_max_right _ _))
    · have hz : (fun x ↦ f (t, x, ν) - e (t, ν)) = 0 := by
        funext x
        rw [(hzero t ht ν hν).1 x, (hzero t ht ν hν).2, sub_zero, Pi.zero_apply]
      rw [hz, iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
      positivity
  · intro ν
    by_cases hν : ν ∈ F
    · exact (hD (t, ν) ⟨Metric.ball_subset_closedBall ht, hν⟩).trans
        ((le_max_left _ _).trans (le_add_of_nonneg_left hC))
    · rw [(hzero t ht ν hν).2, norm_zero]
      positivity

private theorem levelGapShiftAmplitude_sub_smul {f g : Space → Space → ℂ}
    {e d : Space → ℂ} (c : ℝ)
    (hf : ∀ ξ, Integrable (fun y ↦ f y ξ - e ξ))
    (hg : ∀ ξ, Integrable (fun y ↦ g y ξ - d ξ)) (z ξ : Space) :
    levelGapShiftAmplitude (fun y ν ↦ f y ν - c • g y ν) (fun ν ↦ e ν - c • d ν) z ξ =
      levelGapShiftAmplitude f e z ξ - c • levelGapShiftAmplitude g d z ξ := by
  by_cases hz : z = 0
  · simp only [levelGapShiftAmplitude, compactWeylShiftAmplitude, ite_eq_left hz]
  · simp only [levelGapShiftAmplitude, compactWeylShiftAmplitude, ite_eq_right hz, Real.fourier_eq]
    let p := fun y : Space ↦ Real.fourierChar (-inner ℝ y z)
    have hpi (k : Space → ℂ) (hk : Integrable k) : Integrable (fun y ↦ p y • k y) := by
      exact (Real.fourierIntegral_convergent_iff z).2 hk
    have h₁ := hpi _ (hf ξ)
    have h₂ := hpi _ (hg ξ)
    have heq (y : Space) :
        p y • (f y ξ - c • g y ξ - (e ξ - c • d ξ)) =
          p y • (f y ξ - e ξ) - c • (p y • (g y ξ - d ξ)) := by
      rw [show f y ξ - c • g y ξ - (e ξ - c • d ξ) =
        (f y ξ - e ξ) - c • (g y ξ - d ξ) by rw [smul_sub]; abel]
      rw [smul_sub, smul_comm (p y) c]
    change (∫ y, p y • (f y ξ - c • g y ξ - (e ξ - c • d ξ))) =
      (∫ y, p y • (f y ξ - e ξ)) - c • ∫ y, p y • (g y ξ - d ξ)
    simp_rw [heq]
    have h₂c : Integrable (fun y ↦ c • (p y • (g y ξ - d ξ))) := h₂.smul c
    rw [integral_sub h₁ h₂c, integral_smul]

private theorem levelGap_midpoint_integrable {q : Space → Space → ℂ} {A : Space → ℝ}
    (hq : Measurable (Function.uncurry q)) (hA : Integrable A Σ)
    (hb : ∀ z ξ, ‖q z ξ‖ ≤ A z) (v : L²) :
    ∀ᵐ ξ ∂(volume : Measure Space),
      Integrable (fun z ↦ q z (ξ - (1 / 2 : ℝ) • z) * v (ξ - z)) Σ :=
  (memLp_weylShiftIntegral (r := 0) (j := 0) hq
    (by simpa only [Real.rpow_zero, mul_one] using (Eventually.of_forall hb))
    (by simpa only [sub_self, abs_zero, add_zero, Real.rpow_zero, mul_one] using hA)
    (by simpa only [Real.rpow_zero, one_smul] using Lp.memLp v)).1

/-- Smooth physical symbols with a fixed spatial exterior and locally bounded
covector support quantize to differentiable operator curves. Compactness gives
the local second-time envelope directly from the physical symbol. -/
theorem exists_levelGapWeylCurve_of_compact_slices
    {K : Set Space} (hK : IsCompact K)
    {f : ℝ × (Space × Space) → ℂ} {e : ℝ × Space → ℂ}
    (hf : ContDiff ℝ ∞ f) (he : ContDiff ℝ ∞ e)
    (hKext : ∀ t y ξ, y ∉ K → f (t, y, ξ) = e (t, ξ))
    (hfreq : ∀ a, ∃ r > (0 : ℝ), ∃ F : Set Space, IsCompact F ∧
      ∀ t ∈ Metric.ball a r, ∀ ξ ∉ F, (∀ y, f (t, y, ξ) = 0) ∧ e (t, ξ) = 0) :
    ∃ Q Q' : ℝ → L² →L[ℂ] L²,
      (∀ t u, Q t u =ᵐ[volume] weylFourierOp Σ
        (levelGapShiftAmplitude (fun y ξ ↦ f (t, y, ξ)) (fun ξ ↦ e (t, ξ))) u) ∧
      (∀ t u, Q' t u =ᵐ[volume] weylFourierOp Σ
        (levelGapShiftAmplitude (fun y ξ ↦ levelGapTimeJet f (t, y, ξ))
          (fun ξ ↦ levelGapTimeJet e (t, ξ))) u) ∧
      (∀ t, HasDerivAt Q (Q' t) t) ∧
      (∀ t, ∃ A : Space → ℝ, Integrable A Σ ∧ ∀ z ξ,
        ‖levelGapShiftAmplitude (fun y ν ↦ f (t, y, ν)) (fun ν ↦ e (t, ν)) z ξ‖ ≤ A z ∧
        ‖levelGapShiftAmplitude (fun y ν ↦ levelGapTimeJet f (t, y, ν))
          (fun ν ↦ levelGapTimeJet e (t, ν)) z ξ‖ ≤ A z) ∧
      (∀ t ξ, Integrable (fun y ↦ f (t, y, ξ) - e (t, ξ)) ∧
        Integrable (fun y ↦ levelGapTimeJet f (t, y, ξ) - levelGapTimeJet e (t, ξ))) := by
  have hstep {g : ℝ × (Space × Space) → ℂ} {d : ℝ × Space → ℂ}
      (hg : ContDiff ℝ ∞ g) (hd : ContDiff ℝ ∞ d)
      (hx : ∀ t y ξ, y ∉ K → g (t, y, ξ) = d (t, ξ)) :
      ∀ t y ξ, y ∉ K → levelGapTimeJet g (t, y, ξ) = levelGapTimeJet d (t, ξ) :=
    fun t y ξ hy ↦ levelGapTimeJet_eq_of_eventuallyEq hg hd
      (.of_forall fun s ↦ hx s y ξ hy)
  have hzstep {g : ℝ × (Space × Space) → ℂ} {d : ℝ × Space → ℂ}
      (hg : ContDiff ℝ ∞ g) (hd : ContDiff ℝ ∞ d) {a r : ℝ} {F : Set Space}
      (hz : ∀ t ∈ Metric.ball a r, ∀ ξ ∉ F, (∀ y, g (t, y, ξ) = 0) ∧ d (t, ξ) = 0) :
      ∀ t ∈ Metric.ball a r, ∀ ξ ∉ F,
        (∀ y, levelGapTimeJet g (t, y, ξ) = 0) ∧ levelGapTimeJet d (t, ξ) = 0 := by
    intro t ht ξ hξ
    have hJ : ∀ᶠ s in 𝓝 t, s ∈ Metric.ball a r := Metric.isOpen_ball.mem_nhds ht
    exact ⟨fun y ↦ levelGapTimeJet_eq_zero_of_eventuallyEq hg
      (hJ.mono fun s hs ↦ (hz s hs ξ hξ).1 y),
      levelGapTimeJet_eq_zero_of_eventuallyEq hd (hJ.mono fun s hs ↦ (hz s hs ξ hξ).2)⟩
  have ham {g : ℝ × (Space × Space) → ℂ} {d : ℝ × Space → ℂ}
      (hg : ContDiff ℝ ∞ g) (hd : ContDiff ℝ ∞ d) (a : ℝ) :
      Measurable (Function.uncurry
        (levelGapShiftAmplitude (fun y ξ ↦ g (a, y, ξ)) (fun ξ ↦ d (a, ξ)))) :=
    measurable_levelGapShiftAmplitude
      (hg.continuous.comp (continuous_const.prodMk continuous_id)).measurable
      (hd.continuous.comp (continuous_const.prodMk continuous_id)).measurable
  have had {g : ℝ × (Space × Space) → ℂ} {d : ℝ × Space → ℂ}
      (hg : ContDiff ℝ ∞ g) (hd : ContDiff ℝ ∞ d)
      (hx : ∀ t y ξ, y ∉ K → g (t, y, ξ) = d (t, ξ)) (t : ℝ) (z ξ : Space) :
      HasDerivAt (fun s ↦ levelGapShiftAmplitude (fun y ν ↦ g (s, y, ν))
        (fun ν ↦ d (s, ν)) z ξ)
        (levelGapShiftAmplitude (fun y ν ↦ levelGapTimeJet g (t, y, ν))
          (fun ν ↦ levelGapTimeJet d (t, ν)) z ξ) t :=
    hasDerivAt_levelGapShiftAmplitude hK
      (ft := fun s y ν ↦ levelGapTimeJet g (s, y, ν))
      (et := fun s ν ↦ levelGapTimeJet d (s, ν)) (a := t)
      (fun ν ↦ ((hg.comp (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const))).sub
        (hd.comp (contDiff_fst.prodMk contDiff_const))).of_le (by simp))
      hx (fun y ν ↦ hasDerivAt_levelGapTimeJet hg t (y, ν))
      (hasDerivAt_levelGapTimeJet hd t) z ξ
  have hft := contDiff_levelGapTimeJet hf
  have het := contDiff_levelGapTimeJet he
  have hxt := hstep hf he hKext
  let q (t : ℝ) := levelGapShiftAmplitude (fun y ν ↦ f (t, y, ν)) (fun ν ↦ e (t, ν))
  let qt (t : ℝ) := levelGapShiftAmplitude (fun y ν ↦ levelGapTimeJet f (t, y, ν))
    (fun ν ↦ levelGapTimeJet e (t, ν))
  let qtt (t : ℝ) := levelGapShiftAmplitude (fun y ν ↦ levelGapTimeJet (levelGapTimeJet f) (t, y, ν))
    (fun ν ↦ levelGapTimeJet (levelGapTimeJet e) (t, ν))
  have hlocal : ∀ a : ℝ, ∃ r > (0 : ℝ), ∃ A : Space → ℝ, Integrable A Σ ∧
      ∀ z, ∀ t ∈ Metric.ball a r, ∀ ξ,
        ‖q t z ξ‖ ≤ A z ∧ ‖qt t z ξ‖ ≤ A z ∧ ‖qtt t z ξ‖ ≤ A z ∧
        HasDerivAt (fun s ↦ q s z ξ) (qt t z ξ) t ∧
        HasDerivAt (fun s ↦ qt s z ξ) (qtt t z ξ) t := by
    intro a
    obtain ⟨r, hr, F, hF, hZ⟩ := hfreq a
    have hZt := hzstep hf he hZ
    obtain ⟨C, hC, hb⟩ := levelGapShiftAmplitude_local_bound hK hf he hKext hF hZ
    obtain ⟨D, hD, hbt⟩ := levelGapShiftAmplitude_local_bound hK hft het hxt hF hZt
    obtain ⟨E, hE, hbtt⟩ := levelGapShiftAmplitude_local_bound hK
      (contDiff_levelGapTimeJet hft) (contDiff_levelGapTimeJet het) (hstep hft het hxt)
      hF (hzstep hft het hZt)
    let A := levelGapShiftEnvelope 2 K C C + levelGapShiftEnvelope 2 K D D +
      levelGapShiftEnvelope 2 K E E
    have hi (L : ℝ) (hL : 0 ≤ L) : Integrable (levelGapShiftEnvelope 2 K L L) Σ := by
      simpa only [pow_zero, mul_one] using
        (levelGapShiftEnvelope_moment (n := 2) (d := 0) (K := K) (by decide) hL hL).1
    refine ⟨r, hr, A, ((hi C hC).add (hi D hD)).add (hi E hE), ?_⟩
    intro z t ht ξ
    have h₁ := levelGapShiftEnvelope_nonneg 2 K hC hC z
    have h₂ := levelGapShiftEnvelope_nonneg 2 K hD hD z
    have h₃ := levelGapShiftEnvelope_nonneg 2 K hE hE z
    refine ⟨(hb t ht z ξ).trans ?_, (hbt t ht z ξ).trans ?_, (hbtt t ht z ξ).trans ?_,
      had hf he hKext t z ξ, had hft het hxt t z ξ⟩
    all_goals dsimp only [A, Pi.add_apply]; linarith only [h₁, h₂, h₃]

  obtain ⟨Q, Q', hQ, hQ', hd⟩ := exists_hasDerivAt_levelGapWeylCurve (ham hf he) (ham hft het) hlocal
  refine ⟨Q, Q', hQ, hQ', hd, ?_, ?_⟩
  · intro t
    obtain ⟨r, hr, A, hA, hb⟩ := hlocal t
    exact ⟨A, hA, fun z ξ ↦ ⟨(hb z t (Metric.mem_ball_self hr) ξ).1,
      (hb z t (Metric.mem_ball_self hr) ξ).2.1⟩⟩
  · have hi {g : ℝ × (Space × Space) → ℂ} {d : ℝ × Space → ℂ}
        (hg : ContDiff ℝ ∞ g) (hx : ∀ t y ξ, y ∉ K → g (t, y, ξ) = d (t, ξ))
        (t : ℝ) (ξ : Space) : Integrable (fun y ↦ g (t, y, ξ) - d (t, ξ)) := by
      have hcont : Continuous (fun y ↦ g (t, y, ξ) - d (t, ξ)) :=
        (hg.continuous.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))).sub
          continuous_const
      exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_support_subset_isCompact
        hK (fun y hy ↦ by
          by_contra hn
          exact hy (sub_eq_zero.mpr (hx t y ξ hn))))
    exact fun t ξ ↦ ⟨hi hf hKext t ξ, hi hft hxt t ξ⟩

/-- Ellipticity and a positive continuous scale put the entire radial
support in a common compact covector set on a neighborhood of each time. -/
theorem exists_levelGapAngularRadius_outer_support {c u : ℝ} (hc : 0 < c)
    {B : ℝ × Space → LevelMetric} {H : ℝ → ℝ}
    (hH : Continuous H) (hHp : ∀ t, 0 < H t)
    (hell : ∀ t y ξ, c * ‖ξ‖ ^ 2 ≤ levelMetricSq (B (t, y)) ξ)
    (a : ℝ) :
    ∃ r > (0 : ℝ), ∃ F : Set Space, IsCompact F ∧
      ∀ t ∈ Metric.ball a r, ∀ ξ ∉ F, ∀ y, u < levelGapAngularRadius (B (t, y)) (H t) ξ := by
  have hHn : ∀ᶠ t in 𝓝 a, H a / 2 < H t :=
    continuousAt_const.eventually_lt hH.continuousAt (half_lt_self (hHp a))
  obtain ⟨r, hr, hsmall⟩ := Metric.mem_nhds_iff.mp hHn
  let C := (2 * Real.pi) * Real.sqrt c * (H a / 2)
  have hC : 0 < C :=
    mul_pos (mul_pos (mul_pos zero_lt_two Real.pi_pos) (Real.sqrt_pos.2 hc)) (half_pos (hHp a))
  refine ⟨r, hr, Metric.closedBall 0 (u / C), isCompact_closedBall _ _, ?_⟩
  intro t ht ξ hξ y
  have hnorm : u / C < ‖ξ‖ := by
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hξ
  have hs := Real.sqrt_le_sqrt (hell t y (H t • ξ))
  rw [Real.sqrt_mul hc.le, Real.sqrt_sq (norm_nonneg _), norm_smul,
    Real.norm_of_nonneg (hHp t).le] at hs
  calc
    u < C * ‖ξ‖ := by
      rw [mul_comm]
      exact (div_lt_iff₀ hC).mp hnorm
    _ ≤ levelGapAngularRadius (B (t, y)) (H t) ξ := by
      unfold levelGapAngularRadius
      have hm := mul_le_mul_of_nonneg_right (hsmall ht).le (norm_nonneg ξ)
      exact (by
        calc
          C * ‖ξ‖ = (2 * Real.pi) * (Real.sqrt c * ((H a / 2) * ‖ξ‖)) := by
            dsimp only [C]
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_left hm (Real.sqrt_nonneg _)).trans hs)
            (mul_nonneg zero_le_two Real.pi_pos.le))

/-- The normalized Weyl amplitude of one entry of a physical Hill profile.
The exterior metric is obtained from a fixed point in the constant region. -/
@[expose] def levelGapPhysicalAmplitude
    (V : ℝ → ℝ) (S : ℝ → Mat) (χ : ℝ → ℝ) (j : Fin 3)
    (B : ℝ × Space → LevelMetric) (H θ : ℝ → ℝ) (y₀ : Space) (i l : Fin 2)
    (t : ℝ) (z ξ : Space) : ℂ :=
  levelGapShiftAmplitude
    (fun y ν ↦ (levelGapPhysicalProfile V S χ j B H θ t y ν i l : ℂ))
    (fun ν ↦ (levelGapPhysicalProfile V S χ j B H θ t y₀ ν i l : ℂ)) z ξ

/-- When a covector misses the radial support at every spatial point, both
the exterior atom and the Fourier density vanish at that covector. -/
theorem levelGapPhysicalAmplitude_eq_zero
    {V : ℝ → ℝ} {S : ℝ → Mat} {χ : ℝ → ℝ} {j : Fin 3} {l u : ℝ}
    (hs : ∀ k ∉ Icc l u, χ k = 0)
    {B : ℝ × Space → LevelMetric} {H θ : ℝ → ℝ} {t : ℝ} {ξ : Space}
    (hk : ∀ y, levelGapAngularRadius (B (t, y)) (H t) ξ ∉ Icc l u)
    (y₀ : Space) (i k : Fin 2) (z : Space) :
    levelGapPhysicalAmplitude V S χ j B H θ y₀ i k t z ξ = 0 := by
  have hz (y : Space) : levelGapPhysicalProfile V S χ j B H θ t y ξ = 0 :=
    levelGapProfiles_eq_zero_of_cutoff_zero (hs _ (hk y)) j _
  by_cases h : z = 0
  · simp only [levelGapPhysicalAmplitude, levelGapShiftAmplitude, compactWeylShiftAmplitude,
      ite_eq_left h, hz, Matrix.zero_apply, Complex.ofReal_zero]
  · simp only [levelGapPhysicalAmplitude, levelGapShiftAmplitude, compactWeylShiftAmplitude,
      ite_eq_right h, hz, Matrix.zero_apply, Complex.ofReal_zero, sub_zero, Real.fourier_eq,
      smul_zero, integral_zero]

/-- Every entry of each of the three physical Hill symbols has a bounded
Weyl curve. Its operator-norm derivative quantizes the fixed-covector
derivative of the same physical symbol. -/
theorem exists_levelGapPhysicalWeylCurve {V : ℝ → ℝ} {S : ℝ → Mat} {χ : ℝ → ℝ}
    {j : Fin 3} {l u c : ℝ} (hl : 0 < l) (hc : 0 < c)
    (hP : ContDiff ℝ ∞ (levelGapProfiles V S χ j))
    (hs : ∀ k ∉ Icc l u, ∀ θ, levelGapProfiles V S χ j (k, θ) = 0)
    {K : Set Space} (hK : IsCompact K) (y₀ : Space)
    {B : ℝ × Space → LevelMetric} {H θ : ℝ → ℝ}
    (hB : ContDiff ℝ ∞ B) (hH : ContDiff ℝ ∞ H) (hθ : ContDiff ℝ ∞ θ)
    (hHp : ∀ t, 0 < H t)
    (hell : ∀ t y ξ, c * ‖ξ‖ ^ 2 ≤ levelMetricSq (B (t, y)) ξ)
    (hExt : ∀ t y, y ∉ K → B (t, y) = B (t, y₀)) (i k : Fin 2) :
    ∃ Q Q' : ℝ → L² →L[ℂ] L²,
      (∀ t u, Q t u =ᵐ[volume] weylFourierOp Σ
        (levelGapPhysicalAmplitude V S χ j B H θ y₀ i k t) u) ∧
      (∀ t u, Q' t u =ᵐ[volume] weylFourierOp Σ
        (levelGapShiftAmplitude
          (fun y ξ ↦ deriv (fun s ↦ (levelGapPhysicalProfile V S χ j B H θ s y ξ i k : ℂ)) t)
          (fun ξ ↦ deriv (fun s ↦ (levelGapPhysicalProfile V S χ j B H θ s y₀ ξ i k : ℂ)) t)) u) ∧
      (∀ t, HasDerivAt Q (Q' t) t) ∧
      (∀ t, ∃ A : Space → ℝ, Integrable A Σ ∧ ∀ z ξ,
        ‖levelGapPhysicalAmplitude V S χ j B H θ y₀ i k t z ξ‖ ≤ A z ∧
        ‖levelGapShiftAmplitude
          (fun y ν ↦ deriv (fun s ↦ (levelGapPhysicalProfile V S χ j B H θ s y ν i k : ℂ)) t)
          (fun ν ↦ deriv (fun s ↦ (levelGapPhysicalProfile V S χ j B H θ s y₀ ν i k : ℂ)) t)
          z ξ‖ ≤ A z) ∧
      (∀ t ξ,
        Integrable (fun y ↦ (levelGapPhysicalProfile V S χ j B H θ t y ξ i k : ℂ) -
          (levelGapPhysicalProfile V S χ j B H θ t y₀ ξ i k : ℂ)) ∧
        Integrable (fun y ↦ deriv
          (fun s ↦ (levelGapPhysicalProfile V S χ j B H θ s y ξ i k : ℂ)) t -
          deriv (fun s ↦ (levelGapPhysicalProfile V S χ j B H θ s y₀ ξ i k : ℂ)) t)) ∧
      (∀ t, Measurable (Function.uncurry (levelGapPhysicalAmplitude V S χ j B H θ y₀ i k t)) ∧
        Measurable (Function.uncurry (levelGapShiftAmplitude
          (fun y ν ↦ deriv (fun s ↦ (levelGapPhysicalProfile V S χ j B H θ s y ν i k : ℂ)) t)
          (fun ν ↦ deriv (fun s ↦ (levelGapPhysicalProfile V S χ j B H θ s y₀ ν i k : ℂ)) t)))) := by
  let f (p : ℝ × (Space × Space)) :=
    (levelGapPhysicalProfile V S χ j B H θ p.1 p.2.1 p.2.2 i k : ℂ)
  let e (p : ℝ × Space) := f (p.1, y₀, p.2)
  have hg := (contDiff_levelGapPhysicalProfile hl hP
    (fun k hk θ ↦ hs k (fun h ↦ (not_le_of_gt hk) h.1) θ) hB hH hθ).comp
      ((contDiff_fst.prodMk contDiff_snd.fst).prodMk contDiff_snd.snd)
  have hf : ContDiff ℝ ∞ f :=
    Complex.ofRealCLM.contDiff.comp (contDiff_pi.mp (contDiff_pi.mp hg i) k)
  have he : ContDiff ℝ ∞ e := hf.comp
    (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
  have hE (t : ℝ) (y ξ : Space) (hy : y ∉ K) : f (t, y, ξ) = e (t, ξ) := by
    simp only [f, e, levelGapPhysicalProfile, hExt t y hy]
  have hz (a : ℝ) : ∃ r > (0 : ℝ), ∃ F : Set Space, IsCompact F ∧
      ∀ t ∈ Metric.ball a r, ∀ ξ ∉ F, (∀ y, f (t, y, ξ) = 0) ∧ e (t, ξ) = 0 := by
    obtain ⟨r, hr, F, hF, hbound⟩ := exists_levelGapAngularRadius_outer_support
      (u := u) hc hH.continuous hHp hell a
    refine ⟨r, hr, F, hF, fun t ht ξ hξ ↦ ?_⟩
    have hz (y : Space) : f (t, y, ξ) = 0 := by
      simp only [f, levelGapPhysicalProfile,
        hs _ (fun h ↦ (not_le_of_gt (hbound t ht ξ hξ y)) h.2),
        Matrix.zero_apply, Complex.ofReal_zero]
    exact ⟨hz, hz y₀⟩
  obtain ⟨Q, Q', hQ, hQ', hd, hb, hi⟩ := exists_levelGapWeylCurve_of_compact_slices hK hf he hE hz
  have hfd (t : ℝ) (y ξ : Space) :
      deriv (fun s ↦ (levelGapPhysicalProfile V S χ j B H θ s y ξ i k : ℂ)) t =
        levelGapTimeJet f (t, y, ξ) := (hasDerivAt_levelGapTimeJet hf t (y, ξ)).deriv
  have hed (t : ℝ) (ξ : Space) :
      deriv (fun s ↦ (levelGapPhysicalProfile V S χ j B H θ s y₀ ξ i k : ℂ)) t =
        levelGapTimeJet e (t, ξ) := (hasDerivAt_levelGapTimeJet he t ξ).deriv
  refine ⟨Q, Q', hQ, ?_, hd, ?_, ?_, ?_⟩
  · intro t v
    simp_rw [hed t, hfd t]
    exact hQ' t v
  · intro t
    simp_rw [hed t, hfd t]
    exact hb t
  · intro t ξ
    simp_rw [hed t, hfd t]
    exact hi t ξ
  · intro t
    simp_rw [hed t, hfd t]
    exact ⟨measurable_levelGapShiftAmplitude
      (hf.continuous.comp (continuous_const.prodMk continuous_id)).measurable
      (he.continuous.comp (continuous_const.prodMk continuous_id)).measurable,
      measurable_levelGapShiftAmplitude
        ((contDiff_levelGapTimeJet hf).continuous.comp
          (continuous_const.prodMk continuous_id)).measurable
        ((contDiff_levelGapTimeJet he).continuous.comp
          (continuous_const.prodMk continuous_id)).measurable⟩

/-- One scaled frequency derivative commutes with the split into the
exterior atom and the compact spatial Fourier density. -/
theorem hasFDerivAt_levelGapShiftAmplitude {K : Set Space} (hK : IsCompact K)
    {f : Space → Space → ℂ} {e : Space → ℂ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (he : ContDiff ℝ ∞ e)
    (hs : ∀ ξ, tsupport (fun y ↦ f y ξ - e ξ) ⊆ K) (z ξ : Space) :
    HasFDerivAt (levelGapShiftAmplitude f e z)
      (if z = 0 then fderiv ℝ e ξ
        else 𝓕 (fun y ↦ fderiv ℝ (fun ν ↦ f y ν - e ν) ξ) z) ξ := by
  by_cases hz : z = 0
  · have heq : levelGapShiftAmplitude f e z = e := funext fun ν ↦ by
      simp only [levelGapShiftAmplitude, compactWeylShiftAmplitude, ite_eq_left hz]
    rw [heq, ite_eq_left hz]
    exact (he.differentiable (by simp) ξ).hasFDerivAt
  · have hg : ContDiff ℝ ∞ (Function.uncurry (fun y ν ↦ f y ν - e ν)) :=
      hf.sub (he.comp contDiff_snd)
    have heq : levelGapShiftAmplitude f e z = windowSpatialFourier (fun y ν ↦ f y ν - e ν) z :=
      funext fun ν ↦ by
        simp only [levelGapShiftAmplitude, compactWeylShiftAmplitude, ite_eq_right hz,
          windowSpatialFourier]
    rw [heq, ite_eq_right hz]
    exact (window_spatial_fourier_z_derivatives hK hg hs z ξ).1

/-- Separate shifts of magnitude at least a fixed margin over the scale gain an arbitrary
power of the scale. Spatial jets through order twice n may cost the inverse
nth power of the scale, so increasing n still increases the available gain. -/
theorem levelGapShiftEnvelope_high_tail {K : Set Space} {H L ρ : ℝ} (hH : 0 < H)
    (hρ : 0 < ρ) (hL : 0 ≤ L) (m : ℕ) :
    let n := m + 9
    let A := levelGapShiftEnvelope n K (L * H⁻¹ ^ n) (L * H⁻¹ ^ n)
    let J := {z : Space | ρ / H ≤ ‖z‖}
    (∫ z in J, A z * (1 + ‖z‖) ^ 5 ∂Σ) ≤
      ((2 : ℝ) ^ (m + n + 5) * compactFourierDecayConstant n K *
        (∫ z : Space, japaneseBracket z ^ (-4 : ℤ)) + 1) * L * ρ⁻¹ ^ (m + n) * H ^ m := by
  intro n A J
  let d := m + n
  let b (k : ℕ) (z : Space) := A z * (1 + ‖z‖) ^ k
  have hL' : 0 ≤ L * H⁻¹ ^ n := by positivity
  have hA (z : Space) : 0 ≤ A z := levelGapShiftEnvelope_nonneg n K hL' hL' z
  have hj : MeasurableSet J := measurableSet_le measurable_const continuous_norm.measurable
  have hi₀ := (levelGapShiftEnvelope_moment (n := n) (d := 5) (K := K)
    (by dsimp only [n]; omega) hL' hL').1
  have hi := levelGapShiftEnvelope_moment (n := n) (d := d + 5) (K := K)
    (by dsimp only [d, n]; omega) hL' hL'
  have hb (z : Space) (hz : z ∈ J) : b 5 z ≤ (H / ρ) ^ d * b (d + 5) z := by
    have hle : 1 ≤ (H / ρ) * (1 + ‖z‖) := by
      have h := (div_le_iff₀ hH).mp (show ρ / H ≤ ‖z‖ from hz)
      have hh : ρ ≤ H * (1 + ‖z‖) :=
        (by simpa only [mul_comm] using h : ρ ≤ H * ‖z‖).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hH.le)
      rw [div_mul_eq_mul_div]
      exact (le_div_iff₀ hρ).2 (by simpa only [one_mul] using hh)
    have hpow := one_le_pow₀ (n := d) hle
    rw [mul_pow] at hpow
    calc
      b 5 z = b 5 z * 1 := (mul_one _).symm
      _ ≤ b 5 z * ((H / ρ) ^ d * (1 + ‖z‖) ^ d) :=
        mul_le_mul_of_nonneg_left hpow (mul_nonneg (hA z) (by positivity))
      _ = (H / ρ) ^ d * b (d + 5) z := by dsimp only [b]; rw [pow_add]; ring
  calc
    _ ≤ ∫ z in J, (H / ρ) ^ d * b (d + 5) z ∂Σ :=
      setIntegral_mono_on hi₀.integrableOn (hi.1.const_mul _).integrableOn hj hb
    _ ≤ (H / ρ) ^ d * ∫ z, b (d + 5) z ∂Σ := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hi.1 (.of_forall fun z ↦ mul_nonneg (hA z) (by positivity)))
        (by positivity)
    _ ≤ (H / ρ) ^ d * ((2 ^ (d + 5) * compactFourierDecayConstant n K * (L * H⁻¹ ^ n)) *
          (∫ z : Space, japaneseBracket z ^ (-4 : ℤ)) + L * H⁻¹ ^ n) :=
      mul_le_mul_of_nonneg_left hi.2 (by positivity)
    _ = _ := by
      have hp : H ^ d * H⁻¹ ^ n = H ^ m := by
        rw [show d = m + n from rfl, pow_add, mul_assoc (H ^ m), ← mul_pow,
          mul_inv_cancel₀ hH.ne', one_pow, mul_one]
      change _ = ((2 : ℝ) ^ (d + 5) * compactFourierDecayConstant n K *
        (∫ z : Space, japaneseBracket z ^ (-4 : ℤ)) + 1) * L * ρ⁻¹ ^ (m + n) * H ^ m
      rw [div_eq_mul_inv, mul_pow, ← hp]
      ring

/-- Evaluating the differentiated amplitude along a scaled frequency line
gives the amplitude of the physical directional derivative. -/
theorem hasDerivAt_levelGapShiftAmplitude_frequency {K : Set Space} (hK : IsCompact K)
    {f : Space → Space → ℂ} {e : Space → ℂ}
    (hf : ContDiff ℝ ∞ (Function.uncurry f)) (he : ContDiff ℝ ∞ e)
    (hs : ∀ y ν, y ∉ K → f y ν = e ν) (H : ℝ) (z ξ v : Space) :
    HasDerivAt (fun s : ℝ ↦ levelGapShiftAmplitude f e z (ξ + (s * H⁻¹) • v))
      (levelGapShiftAmplitude (fun y ν ↦ fderiv ℝ (f y) ν (H⁻¹ • v))
        (fun ν ↦ fderiv ℝ e ν (H⁻¹ • v)) z ξ) 0 := by
  let p (s : ℝ) (ν : Space) := ν + (s * H⁻¹) • v
  have hp (ν : Space) : ContDiff ℝ ∞ (fun s ↦ p s ν) :=
    contDiff_const.add ((contDiff_id.mul contDiff_const).smul contDiff_const)
  have hpd (ν : Space) : HasDerivAt (fun s ↦ p s ν) (H⁻¹ • v) 0 := by
    simpa only [p, id_eq, one_mul] using
      (((hasDerivAt_id (0 : ℝ)).mul_const H⁻¹).smul_const v).const_add ν
  have h0 (ν : Space) : p 0 ν = ν := by simp only [p, zero_mul, zero_smul, add_zero]
  refine hasDerivAt_levelGapShiftAmplitude hK
    (f := fun s y ν ↦ f y (p s ν)) (e := fun s ν ↦ e (p s ν))
    (ft := fun _ y ν ↦ fderiv ℝ (f y) ν (H⁻¹ • v))
    (et := fun _ ν ↦ fderiv ℝ e ν (H⁻¹ • v)) (a := 0) ?_
    (fun s y ν hy ↦ hs y (p s ν) hy) ?_ ?_ z ξ
  · intro ν
    exact ((hf.comp (contDiff_snd.prodMk ((hp ν).comp contDiff_fst))).sub
      (he.comp ((hp ν).comp contDiff_fst))).of_le (by simp)
  · intro y ν
    have hfy : DifferentiableAt ℝ (f y) (p 0 ν) :=
      (hf.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) _
    simpa only [Function.comp_def, h0] using hfy.hasFDerivAt.comp_hasDerivAt 0 (hpd ν)
  · intro ν
    simpa only [Function.comp_def, h0] using
      (he.differentiable (by simp) (p 0 ν)).hasFDerivAt.comp_hasDerivAt 0 (hpd ν)

/-- Fast and slow derivative entries of the physical Hill test. Only the
angular derivative carries the reciprocal scale in the time derivative. -/
theorem deriv_levelGapPhysicalProfile_entry_zero
    {V : ℝ → ℝ} {S : ℝ → Mat} {χ : ℝ → ℝ}
    (hS : ContDiff ℝ ∞ S) (hχ : ContDiff ℝ ∞ χ)
    {B : ℝ × Space → LevelMetric} {H θ : ℝ → ℝ}
    (hB : ContDiff ℝ ∞ B) (hH : ContDiff ℝ ∞ H)
    (hHp : ∀ t, 0 < H t) {c : ℝ} (hc : 0 < c)
    (hell : ∀ t y ξ, c * ‖ξ‖ ^ 2 ≤ levelMetricSq (B (t, y)) ξ)
    (t : ℝ) (y ξ : Space) (hθ : HasDerivAt θ (H t)⁻¹ t) (i j : Fin 2) :
    let k := fun a ↦ levelGapAngularRadius (B (a, y)) (H a) ξ
    deriv (fun a ↦ (levelGapPhysicalProfile V S χ 0 B H θ a y ξ i j : ℂ)) t =
      (H t)⁻¹ • (levelGapPhysicalProfile V (deriv S) χ 0 B H θ t y ξ i j : ℂ) +
        (2 * χ (k t) * deriv χ (k t) * deriv k t) • (S (θ t) i j : ℂ) := by
  intro k
  let L : Mat →L[ℝ] ℂ := Complex.ofRealCLM.comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Fin 2 → ℝ) i))
  have hd := hasDerivAt_levelGapPhysicalProfile_zero (V := V) hS hχ hB hH hHp hc hell t y ξ hθ
  have h := (L.hasFDerivAt.comp_hasDerivAt t hd).deriv
  change deriv (fun a ↦ (levelGapPhysicalProfile V S χ 0 B H θ a y ξ i j : ℂ)) t =
    L ((H t)⁻¹ • (χ (k t) ^ 2 • deriv S (θ t)) +
      (2 * χ (k t) * deriv χ (k t) * deriv k t) • S (θ t)) at h
  rw [h, map_add]
  repeat rw [map_smul]
  change (H t)⁻¹ • χ (k t) ^ 2 • (deriv S (θ t) i j : ℂ) +
    (2 * χ (k t) * deriv χ (k t) * deriv k t) • (S (θ t) i j : ℂ) =
    (H t)⁻¹ • ((χ (k t) ^ 2 • deriv S (θ t)) i j : ℂ) +
      (2 * χ (k t) * deriv χ (k t) * deriv k t) • (S (θ t) i j : ℂ)
  simp only [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.real_smul]

/-- The fixed-covector chain rule for the annular Weyl test, with the
angular quantization realized as a separate bounded operator curve. -/
theorem exists_levelGapPhysicalWeylCurve_fast_slow
    {V : ℝ → ℝ} {S : ℝ → Mat} {χ : ℝ → ℝ} {l u c : ℝ}
    (hl : 0 < l) (hc : 0 < c) (hS : ContDiff ℝ ∞ S) (hχ : ContDiff ℝ ∞ χ)
    (hs : ∀ k ∉ Icc l u, χ k = 0)
    {K : Set Space} (hK : IsCompact K) (y₀ : Space)
    {B : ℝ × Space → LevelMetric} {H θ : ℝ → ℝ}
    (hB : ContDiff ℝ ∞ B) (hH : ContDiff ℝ ∞ H) (hθ : ContDiff ℝ ∞ θ)
    (hHp : ∀ t, 0 < H t) (hθd : ∀ t, HasDerivAt θ (H t)⁻¹ t)
    (hell : ∀ t y ξ, c * ‖ξ‖ ^ 2 ≤ levelMetricSq (B (t, y)) ξ)
    (hExt : ∀ t y, y ∉ K → B (t, y) = B (t, y₀)) (i j : Fin 2) :
    let fast := fun t y ξ ↦
      (levelGapPhysicalProfile V (deriv S) χ 0 B H θ t y ξ i j : ℂ)
    let slow := fun t y ξ ↦
      let k := fun a ↦ levelGapAngularRadius (B (a, y)) (H a) ξ
      (2 * χ (k t) * deriv χ (k t) * deriv k t) • (S (θ t) i j : ℂ)
    ∃ Q Qfast Qslow : ℝ → L² →L[ℂ] L²,
      (∀ t v, Q t v =ᵐ[volume] weylFourierOp Σ
        (levelGapPhysicalAmplitude V S χ 0 B H θ y₀ i j t) v) ∧
      (∀ t v, Qfast t v =ᵐ[volume] weylFourierOp Σ
        (levelGapShiftAmplitude (fast t) (fast t y₀)) v) ∧
      (∀ t v, Qslow t v =ᵐ[volume] weylFourierOp Σ
        (levelGapShiftAmplitude (slow t) (slow t y₀)) v) ∧
      ∀ t, HasDerivAt Q ((H t)⁻¹ • Qfast t + Qslow t) t := by
  intro fast slow
  have hp {M : ℝ → Mat} (hM : ContDiff ℝ ∞ M) :
      ContDiff ℝ ∞ (levelGapProfiles V M χ 0) :=
    ((hχ.comp contDiff_fst).pow 2).smul (hM.comp contDiff_snd)
  have hv (M : ℝ → Mat) (k : ℝ) (hk : k ∉ Icc l u) (ϑ : ℝ) :
      levelGapProfiles V M χ 0 (k, ϑ) = 0 := by
    change χ k ^ 2 • M ϑ = 0
    simp only [hs k hk, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_smul]
  have hDS : ContDiff ℝ ∞ (deriv S) := (contDiff_infty_iff_deriv.mp hS).2
  obtain ⟨Q, Q', hQ, hQ', hD, hbound, hi, hm⟩ := exists_levelGapPhysicalWeylCurve hl hc (hp hS)
    (hv S) hK y₀ hB hH hθ hHp hell hExt i j
  obtain ⟨Qfast, _, hQfast, _, _, hbfast, hifast, hmfast⟩ := exists_levelGapPhysicalWeylCurve hl hc (hp hDS)
    (hv (deriv S)) hK y₀ hB hH hθ hHp hell hExt i j
  let Qslow (t : ℝ) := Q' t - (H t)⁻¹ • Qfast t
  have hsum (t : ℝ) : (H t)⁻¹ • Qfast t + Qslow t = Q' t := by
    dsimp only [Qslow]
    abel
  refine ⟨Q, Qfast, Qslow, hQ, hQfast, fun t v ↦ ?_, fun t ↦ ?_⟩
  · let ft (y ξ : Space) :=
      deriv (fun s ↦ (levelGapPhysicalProfile V S χ 0 B H θ s y ξ i j : ℂ)) t
    have hd (y ξ : Space) : ft y ξ = (H t)⁻¹ • fast t y ξ + slow t y ξ :=
      deriv_levelGapPhysicalProfile_entry_zero hS hχ hB hH hHp hc hell t y ξ (hθd t) i j
    have hslow (y ξ : Space) : slow t y ξ = ft y ξ - (H t)⁻¹ • fast t y ξ := by
      rw [hd]
      abel
    obtain ⟨A, hA, hb⟩ := hbound t
    obtain ⟨Af, hAf, hbf⟩ := hbfast t
    have hft := levelGap_midpoint_integrable (hm t).2 hA (fun z ξ ↦ (hb z ξ).2) v
    have hfast := levelGap_midpoint_integrable (hmfast t).1 hAf (fun z ξ ↦ (hbf z ξ).1) v
    filter_upwards [hQ' t v, hQfast t v, hft, hfast, Lp.coeFn_sub (Q' t v) ((H t)⁻¹ • Qfast t v),
      Lp.coeFn_smul (H t)⁻¹ (Qfast t v)] with ξ hq hqf hit hif hsub hsmul
    change ((Q' t v - (H t)⁻¹ • Qfast t v : L²) : Space → ℂ) ξ = _
    have hslowf : slow t = fun y ν ↦ ft y ν - (H t)⁻¹ • fast t y ν :=
      funext fun y ↦ funext (hslow y)
    rw [hsub, Pi.sub_apply, hsmul, Pi.smul_apply, hq, hqf, hslowf]
    let Ft (z : Space) := levelGapShiftAmplitude ft (ft y₀) z (ξ - (1 / 2 : ℝ) • z) *
      v (ξ - z)
    let Ff (z : Space) := levelGapShiftAmplitude (fast t) (fast t y₀) z (ξ - (1 / 2 : ℝ) • z) *
      v (ξ - z)
    have hFt : Integrable Ft Σ := hit
    have hFc : Integrable (fun z ↦ (H t)⁻¹ • Ff z) Σ :=
      (show Integrable Ff Σ from hif).smul ((H t)⁻¹ : ℝ)
    have ha (z ν : Space) :
        levelGapShiftAmplitude (fun y η ↦ ft y η - (H t)⁻¹ • fast t y η)
            (fun η ↦ ft y₀ η - (H t)⁻¹ • fast t y₀ η) z ν =
          levelGapShiftAmplitude ft (ft y₀) z ν -
            (H t)⁻¹ • levelGapShiftAmplitude (fast t) (fast t y₀) z ν :=
      levelGapShiftAmplitude_sub_smul (f := ft) (g := fast t) (e := ft y₀) (d := fast t y₀)
        (H t)⁻¹ (fun η ↦ (hi t η).2) (fun η ↦ (hifast t η).1) z ν
    change (∫ z, Ft z ∂Σ) - (H t)⁻¹ • (∫ z, Ff z ∂Σ) =
      weylFourierOp Σ (levelGapShiftAmplitude (fun y η ↦ ft y η - (H t)⁻¹ • fast t y η)
        (fun η ↦ ft y₀ η - (H t)⁻¹ • fast t y₀ η)) v ξ
    simp only [weylFourierOp, ha, sub_mul, smul_mul_assoc]
    change _ = (∫ z, Ft z - (H t)⁻¹ • Ff z ∂Σ)
    rw [integral_sub hFt hFc, integral_smul]
  · rw [hsum]
    exact hD t

local notation "GapL²" => WithLp 2 (L² × L²)

/-- Insert one scalar Fourier operator into the indicated row and column
of the physical pair, conjugating by the spatial Fourier transform. -/
@[expose] def levelGapWeylBlockEntry (i j : Fin 2) :
    (L² →L[ℂ] L²) →L[ℝ] (GapL² →L[ℝ] GapL²) :=
  let F := (Lp.fourierTransformₗᵢ Space ℂ).toContinuousLinearEquiv
  let P := WithLp.prodContinuousLinearEquiv 2 ℂ L² L²
  let I : L² →L[ℂ] GapL² := P.symm.toContinuousLinearMap.comp
    (![ContinuousLinearMap.inl ℂ L² L², ContinuousLinearMap.inr ℂ L² L²] i)
  let J : GapL² →L[ℂ] L² := ![WithLp.fstL 2 ℂ L² L², WithLp.sndL 2 ℂ L² L²] j
  let L := (I.comp F.symm.toContinuousLinearMap).restrictScalars ℝ
  let R := (F.toContinuousLinearMap.comp J).restrictScalars ℝ
  let Res := (ContinuousLinearMap.restrictScalarsIsometry ℂ L² L² ℝ ℝ).toContinuousLinearMap
  (ContinuousLinearMap.compL ℝ GapL² L² GapL² L).comp
    (((ContinuousLinearMap.compL ℝ GapL² L² L²).flip R).comp Res)

/-- The physical operator of a two-by-two matrix of Fourier operators. -/
@[expose] def levelGapWeylBlock (A : Fin 2 → Fin 2 → L² →L[ℂ] L²) : GapL² →L[ℝ] GapL² :=
  ∑ i : Fin 2, ∑ j : Fin 2, levelGapWeylBlockEntry i j (A i j)

private theorem hasDerivAt_levelGapWeylBlockEntry (i j : Fin 2)
    {A : ℝ → L² →L[ℂ] L²} {A' : L² →L[ℂ] L²} {a : ℝ}
    (hA : HasDerivAt A A' a) :
    HasDerivAt (fun t ↦ levelGapWeylBlockEntry i j (A t)) (levelGapWeylBlockEntry i j A') a :=
  (levelGapWeylBlockEntry i j).hasFDerivAt.comp_hasDerivAt a hA

/-- Entrywise operator-norm derivatives assemble into the real operator-norm
derivative required by the integrated physical square pairing. -/
theorem hasDerivAt_levelGapWeylBlock
    {A : ℝ → Fin 2 → Fin 2 → L² →L[ℂ] L²} {A' : Fin 2 → Fin 2 → L² →L[ℂ] L²}
    {a : ℝ} (hA : ∀ i j, HasDerivAt (fun t ↦ A t i j) (A' i j) a) :
    HasDerivAt (fun t ↦ levelGapWeylBlock (A t)) (levelGapWeylBlock A') a := by
  exact HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦
    hasDerivAt_levelGapWeylBlockEntry i j (hA i j)

/-- Real scalar multiplication and addition of Fourier entries give the
same scalar multiplication and addition of the assembled physical operators. -/
theorem levelGapWeylBlock_smul_add (r : ℝ)
    (A B : Fin 2 → Fin 2 → L² →L[ℂ] L²) :
    levelGapWeylBlock (fun i j ↦ r • A i j + B i j) =
      r • levelGapWeylBlock A + levelGapWeylBlock B := by
  have hentry (i j : Fin 2) :
      levelGapWeylBlockEntry i j (r • A i j + B i j) =
        r • levelGapWeylBlockEntry i j (A i j) + levelGapWeylBlockEntry i j (B i j) := by
    rw [map_add, map_smul]
  simp only [levelGapWeylBlock, hentry, Finset.sum_add_distrib, Finset.smul_sum]

/-- Quantize all three physical Hill profiles on the spatial pair. The
test derivative is a sum of the fast angular quantization divided by the
scale and the slow radial term. The two square factors use the same cutoff. -/
theorem exists_levelGapPhysicalWeylBlocks
    {V : ℝ → ℝ} {S : ℝ → Mat} {χ : ℝ → ℝ} {l u c : ℝ}
    (hl : 0 < l) (hc : 0 < c) (hS : ContDiff ℝ ∞ S) (hχ : ContDiff ℝ ∞ χ)
    (hP : ∀ n, ContDiff ℝ ∞ (levelGapProfiles V S χ n))
    (hs : ∀ k ∉ Icc l u, χ k = 0)
    {K : Set Space} (hK : IsCompact K) (y₀ : Space)
    {B : ℝ × Space → LevelMetric} {H θ : ℝ → ℝ}
    (hB : ContDiff ℝ ∞ B) (hH : ContDiff ℝ ∞ H) (hθ : ContDiff ℝ ∞ θ)
    (hHp : ∀ t, 0 < H t) (hθd : ∀ t, HasDerivAt θ (H t)⁻¹ t)
    (hell : ∀ t y ξ, c * ‖ξ‖ ^ 2 ≤ levelMetricSq (B (t, y)) ξ)
    (hExt : ∀ t y, y ∉ K → B (t, y) = B (t, y₀)) :
    ∃ Q C R Qfast Qslow : ℝ → Fin 2 → Fin 2 → L² →L[ℂ] L²,
      (∀ t i j v, Q t i j v =ᵐ[volume] weylFourierOp Σ
        (levelGapPhysicalAmplitude V S χ 0 B H θ y₀ i j t) v) ∧
      (∀ t i j v, C t i j v =ᵐ[volume] weylFourierOp Σ
        (levelGapPhysicalAmplitude V S χ 1 B H θ y₀ i j t) v) ∧
      (∀ t i j v, R t i j v =ᵐ[volume] weylFourierOp Σ
        (levelGapPhysicalAmplitude V S χ 2 B H θ y₀ i j t) v) ∧
      (∀ t i j v, Qfast t i j v =ᵐ[volume] weylFourierOp Σ
        (levelGapPhysicalAmplitude V (deriv S) χ 0 B H θ y₀ i j t) v) ∧
      (∀ t i j v, Qslow t i j v =ᵐ[volume] weylFourierOp Σ
        (levelGapShiftAmplitude
          (fun y ξ ↦
            let k := fun a ↦ levelGapAngularRadius (B (a, y)) (H a) ξ
            (2 * χ (k t) * deriv χ (k t) * deriv k t) • (S (θ t) i j : ℂ))
          (fun ξ ↦
            let k := fun a ↦ levelGapAngularRadius (B (a, y₀)) (H a) ξ
            (2 * χ (k t) * deriv χ (k t) * deriv k t) • (S (θ t) i j : ℂ))) v) ∧
      (∀ t, HasDerivAt (fun s ↦ levelGapWeylBlock (Q s))
        ((H t)⁻¹ • levelGapWeylBlock (Qfast t) + levelGapWeylBlock (Qslow t)) t) := by
  have hz (n : Fin 3) (k : ℝ) (hk : k ∉ Icc l u) (ϑ : ℝ) :
      levelGapProfiles V S χ n (k, ϑ) = 0 :=
    levelGapProfiles_eq_zero_of_cutoff_zero (hs k hk) n ϑ
  choose Q Qfast Qslow hQ hQfast hQslow hQd using fun (i j : Fin 2) ↦
    exists_levelGapPhysicalWeylCurve_fast_slow (V := V) hl hc hS hχ hs hK y₀
      hB hH hθ hHp hθd hell hExt i j
  choose C _ hC _ _ _ _ _ using fun (i j : Fin 2) ↦
    exists_levelGapPhysicalWeylCurve hl hc (hP 1) (hz 1) hK y₀ hB hH hθ hHp hell hExt i j
  choose R _ hR _ _ _ _ _ using fun (i j : Fin 2) ↦
    exists_levelGapPhysicalWeylCurve hl hc (hP 2) (hz 2) hK y₀ hB hH hθ hHp hell hExt i j
  refine ⟨fun t i j ↦ Q i j t, fun t i j ↦ C i j t, fun t i j ↦ R i j t,
    fun t i j ↦ Qfast i j t, fun t i j ↦ Qslow i j t, fun t i j ↦ hQ i j t,
    fun t i j ↦ hC i j t, fun t i j ↦ hR i j t, fun t i j ↦ hQfast i j t,
    fun t i j ↦ hQslow i j t, ?_⟩
  intro t
  rw [← levelGapWeylBlock_smul_add]
  exact hasDerivAt_levelGapWeylBlock (fun i j ↦ hQd i j t)

/-- Composition passes both bounded low jets and scale-dependent high jets
from the metric parameters to a smooth symbol. Apply the same estimate to
the smooth profile differentiated in a fixed scaled frequency direction. -/
theorem norm_iteratedFDeriv_levelGap_comp_le
    {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {f : Y → Z} {g : X → Y} {n : ℕ} {x : X} {C D H : ℝ} (hH : 0 < H)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hC : ∀ j ≤ n, ‖iteratedFDeriv ℝ j f (g x)‖ ≤ C)
    (hD : ∀ j, 1 ≤ j → j ≤ n →
      ‖iteratedFDeriv ℝ j g x‖ ≤ D ^ j * H ^ (-(j : ℝ) / 2)) :
    ‖iteratedFDeriv ℝ n (f ∘ g) x‖ ≤ (n.factorial * C * D ^ n) * H ^ (-(n : ℝ) / 2) := by
  have hp (j : ℕ) : (H ^ (-(1 / 2) : ℝ)) ^ j = H ^ (-(j : ℝ) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hH.le]
    congr 1
    ring
  have hb (j : ℕ) (hj₁ : 1 ≤ j) (hj₂ : j ≤ n) :
      ‖iteratedFDeriv ℝ j g x‖ ≤ (D * H ^ (-(1 / 2) : ℝ)) ^ j := by
    rw [mul_pow, hp]
    exact hD j hj₁ hj₂
  have hh := norm_iteratedFDeriv_comp_le hf hg (by simp : (n : ℕ∞ω) ≤ ∞) x hC hb
  simpa only [mul_pow, hp, mul_assoc] using hh

/-- A single nonnegative shift envelope retains a uniform fifth moment from
low jets and an arbitrary stage-dependent tail from high jets. Either the
original physical symbols or their scaled frequency derivatives can be
used as the entries of the family. -/
theorem exists_levelGapShiftEnvelope_moment_tail
    {ι : Type*} {K : Set Space} (hK : IsCompact K)
    {H L₀ L ρ : ℝ} (hH : 0 < H) (hρ : 0 < ρ) (hL₀ : 0 ≤ L₀) (hL : 0 ≤ L) (m : ℕ)
    {f : ι → Space → Space → ℂ} {e : ι → Space → ℂ}
    (hf : ∀ i ξ, ContDiff ℝ ∞ (fun y ↦ f i y ξ - e i ξ))
    (hs : ∀ i ξ, tsupport (fun y ↦ f i y ξ - e i ξ) ⊆ K)
    (hlow : ∀ i j, j ≤ 10 → ∀ y ξ,
      ‖iteratedFDeriv ℝ j (fun x ↦ f i x ξ - e i ξ) y‖ ≤ L₀)
    (hhigh : ∀ i j, j ≤ 2 * (m + 9) → ∀ y ξ,
      ‖iteratedFDeriv ℝ j (fun x ↦ f i x ξ - e i ξ) y‖ ≤ L * H⁻¹ ^ (m + 9))
    (helow : ∀ i ξ, ‖e i ξ‖ ≤ L₀)
    (hehigh : ∀ i ξ, ‖e i ξ‖ ≤ L * H⁻¹ ^ (m + 9)) :
    ∃ A : Space → ℝ, Measurable A ∧ (∀ z, 0 ≤ A z) ∧
      (∀ i z ξ, ‖levelGapShiftAmplitude (f i) (e i) z ξ‖ ≤ A z) ∧
      Integrable (fun z ↦ A z * (1 + ‖z‖) ^ 5) Σ ∧
      (∫ z, A z * (1 + ‖z‖) ^ 5 ∂Σ) ≤
        ((2 : ℝ) ^ 5 * compactFourierDecayConstant 5 K * L₀) *
          (∫ z : Space, japaneseBracket z ^ (-4 : ℤ)) + L₀ ∧
      (∫ z in {z : Space | ρ / H ≤ ‖z‖}, A z * (1 + ‖z‖) ^ 5 ∂Σ) ≤
        (((2 : ℝ) ^ (m + (m + 9) + 5)) * compactFourierDecayConstant (m + 9) K *
          (∫ z : Space, japaneseBracket z ^ (-4 : ℤ)) + 1) * L * ρ⁻¹ ^ (m + (m + 9)) * H ^ m := by
  let n := m + 9
  let B := levelGapShiftEnvelope 5 K L₀ L₀
  let D := levelGapShiftEnvelope n K (L * H⁻¹ ^ n) (L * H⁻¹ ^ n)
  let A (z : Space) := min (B z) (D z)
  have hm : Measurable A :=
    (measurable_levelGapShiftEnvelope _ _ _ _).min (measurable_levelGapShiftEnvelope _ _ _ _)
  have hn : 0 ≤ L * H⁻¹ ^ n := by positivity
  have hA (z : Space) : 0 ≤ A z :=
    le_min (levelGapShiftEnvelope_nonneg _ _ hL₀ hL₀ z)
      (levelGapShiftEnvelope_nonneg _ _ hn hn z)
  have hb := levelGapShiftEnvelope_moment (n := 5) (d := 5) (K := K)
    (by decide) hL₀ hL₀
  have hd := (levelGapShiftEnvelope_moment (n := n) (d := 5) (K := K)
    (by dsimp only [n]; omega) hn hn).1
  have hleB (z : Space) : A z * (1 + ‖z‖) ^ 5 ≤ B z * (1 + ‖z‖) ^ 5 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
  have hleD (z : Space) : A z * (1 + ‖z‖) ^ 5 ≤ D z * (1 + ‖z‖) ^ 5 :=
    mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
  have hi : Integrable (fun z ↦ A z * (1 + ‖z‖) ^ 5) Σ :=
    hb.1.mono' (hm.mul ((measurable_const.add continuous_norm.measurable).pow_const 5)
      ).aestronglyMeasurable (.of_forall fun z ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hA z) (by positivity))]
      exact hleB z)
  refine ⟨A, hm, hA, ?_, hi, (integral_mono hi hb.1 hleB).trans hb.2, ?_⟩
  · intro i z ξ
    exact le_min (norm_levelGapShiftAmplitude_le (n := 5) hK
      (fun ν ↦ (hf i ν).of_le (by simp)) (hs i) (hlow i) (helow i) z ξ)
      (norm_levelGapShiftAmplitude_le (n := n) hK
        (fun ν ↦ (hf i ν).of_le
          (show ((2 * n : ℕ) : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.2 le_top)) (hs i) (hhigh i) (hehigh i) z ξ)
  · exact (setIntegral_mono_on hi.integrableOn hd.integrableOn
      (measurableSet_le measurable_const continuous_norm.measurable) (fun z _ ↦ hleD z)).trans
      (levelGapShiftEnvelope_high_tail (K := K) hH hρ hL m)

end NLW
