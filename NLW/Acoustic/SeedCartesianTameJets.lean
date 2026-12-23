module

public import NLW.Acoustic.SeedCompatibleInfSup
public import NLW.Acoustic.SeedPhysicalJetRecovery

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Normal jet recovery for physical seed fields

The real shell equation recovers the second normal derivative of a
finite superposition using coefficients independent of the modes.
The native ball diagonal gives a sign obstruction to coercivity
throughout the positive damping interval.
-/

public section

open MeasureTheory Set
open scoped ContDiff

namespace NLW

/-- The coefficients on the radial, mixed, angular, and value slots in
the expanded real shell equation. -/
noncomputable def seedCartesianShellLowerCoeff (ε S : ℝ)
    (c : OuterCoefficients) (a x : ℝ) : Fin 4 → ℝ :=
  ![derivWithin c.P (Icc a c.xc) x - ε * c.B,
    c.k, c.b x / (4 * S ^ 2), -c.q x]

/-- The four shell slots paired with `seedCartesianShellLowerCoeff`. -/
noncomputable def seedCartesianShellLowerJet (a b : ℝ)
    (U : ℝ → ℝ → UnitSphere → ℝ) (t x : ℝ) (y : UnitSphere) : Fin 4 → ℝ :=
  ![derivWithin (fun r => U t r y) (Icc a b) x,
    deriv (fun τ => derivWithin (fun r => U τ r y) (Icc a b) x) t,
    sphereLaplacian (U t x) y, U t x y]

/-- The second normal derivative on the closed shell interval. -/
noncomputable def seedCartesianShellNormalJet (a b : ℝ)
    (U : ℝ → ℝ → UnitSphere → ℝ) (t x : ℝ) (y : UnitSphere) : ℝ :=
  derivWithin (fun r => derivWithin (fun z => U t z y) (Icc a b) r) (Icc a b) x

section Shell

variable {ι : Type*} {ε α a R K S : ℝ} {v : ℝ → ℝ} {c : OuterCoefficients}
  {m : ι → ℤ × ℤ} {Ω : ℝ × ℝ} {l : ι → ℕ} {Y : ι → Space → ℝ}
  {h g : ι → ℝ → ℂ}
variable (s : Finset ι)
variable (f : ∀ i, PhysicalJoinedDirichletMode ε α a R K S v c
  (m i) Ω (l i) (Y i) (h i) (g i))

local notation "ν" => (fun i => matchedBallFrequency (m i) Ω ε)
local notation "U" => (fun t x y =>
  ∑ i ∈ s, acousticShellPair (ε * ν i) (Y i)
    (PhysicalJoinedDirichletMode.shellAmplitude (f i)) t x y)
local notation "G" => (fun t x y =>
  ∑ i ∈ s, acousticShellPair (ε * ν i) (Y i) (g i) t x y)

/-- Section 5.5. Expanding the radial flux in the real equation of the summed shoots identifies the
shell forcing, including at the endpoints. The mixed and angular terms are physical derivatives of
the sum. -/
theorem seedCartesianShellNormalJet_mul_eq
    (hY : ∀ i ∈ s, IsSolidHarmonic (l i) (Y i))
    (ha : a < c.xc) (hP₀ : ∀ x ∈ Icc a c.xc, c.P x ≠ 0)
    (hP : ContDiffOn ℝ 1 c.P (Icc a c.xc))
    (t x : ℝ) (hx : x ∈ Icc a c.xc) (y : UnitSphere) :
    c.P x * seedCartesianShellNormalJet a c.xc U t x y =
      G t x y - ∑ j : Fin 4, seedCartesianShellLowerCoeff ε S c a x j *
        seedCartesianShellLowerJet a c.xc U t x y j := by
  have hU : ContDiffOn ℝ 2 (fun r => U t r y) (Icc a c.xc) := by
    refine ContDiffOn.sum (fun i _ => ?_)
    unfold acousticShellPair
    have hf : ContDiffOn ℝ 2 (f i).shellAmplitude (Icc a c.xc) :=
      (f i).smoothShell.of_le (by simp)
    exact contDiffOn_const.mul (contDiffOn_const.mul
      (Complex.reCLM.contDiff.comp_contDiffOn (contDiffOn_const.mul hf)))
  have hrad : ContDiffOn ℝ 1
      (derivWithin (fun r => U t r y) (Icc a c.xc)) (Icc a c.xc) :=
    hU.derivWithin (uniqueDiffOn_Icc ha) (by norm_num)
  have heq := (physicalJoinedDirichletMode_sum_equations s f hY ha hP₀).2.2.1 t x hx y
  have hshell : acousticShellOperator (Icc a c.xc) ε c.k c.B S c.P c.b c.q U t x y =
      G t x y := heq
  unfold acousticShellOperator at hshell
  rw [derivWithin_fun_mul (hP.differentiableOn (by norm_num) x hx)
    (hrad.differentiableOn (by norm_num) x hx)] at hshell
  rw [Fin.sum_univ_four]
  change c.P x *
      derivWithin (fun r => derivWithin (fun z => U t z y) (Icc a c.xc) r)
        (Icc a c.xc) x =
    G t x y -
      ((derivWithin c.P (Icc a c.xc) x - ε * c.B) *
          derivWithin (fun r => U t r y) (Icc a c.xc) x +
        c.k * deriv (fun τ => derivWithin (fun r => U τ r y) (Icc a c.xc) x) t +
        c.b x / (4 * S ^ 2) * sphereLaplacian (U t x) y +
        (-c.q x) * U t x y)
  linear_combination hshell

/-- Section 5.5. A lower bound on the shell principal coefficient controls the second normal slot of
the physical mode sum in each weighted measure. The estimate uses coefficient bounds independent of
the finite selection of modes. -/
theorem norm_seedCartesianShellNormalJet_toLp_le
    (p : ℕ) (_hp : Odd p) {pMin : ℕ} (_hpMin : pMin ≤ p)
    {ε₀ : ℝ} (_hε : ε ∈ Ioo 0 ε₀)
    (hY : ∀ i ∈ s, IsSolidHarmonic (l i) (Y i))
    (ha : a < c.xc) (hP : ContDiffOn ℝ 1 c.P (Icc a c.xc))
    {p₀ M : ℝ} (hp₀ : 0 < p₀) (hM : 0 ≤ M)
    (hlo : ∀ x ∈ Icc a c.xc, p₀ ≤ c.P x)
    (hcoef : ∀ x ∈ Icc a c.xc, ∀ j, |seedCartesianShellLowerCoeff ε S c a x j| ≤ M)
    {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (time pos : X → ℝ) (ang : X → UnitSphere)
    (hpos : ∀ᵐ z ∂μ, pos z ∈ Icc a c.xc) :
    let normal : X → ℝ :=
      fun z => seedCartesianShellNormalJet a c.xc U (time z) (pos z) (ang z)
    let src : X → ℝ := fun z => G (time z) (pos z) (ang z)
    let lower : Fin 4 → X → ℝ :=
      fun j z => seedCartesianShellLowerJet a c.xc U (time z) (pos z) (ang z) j
    ∀ (hn : MemLp normal 2 μ) (hs : MemLp src 2 μ) (hl : ∀ j, MemLp (lower j) 2 μ),
      ‖hn.toLp normal‖ ≤ p₀⁻¹ * M * ∑ j, ‖(hl j).toLp (lower j)‖ +
        p₀⁻¹ * ‖hs.toLp src‖ := by
  intro normal src lower hn hs hl
  have hP₀ (x : ℝ) (hx : x ∈ Icc a c.xc) : c.P x ≠ 0 :=
    (hp₀.trans_le (hlo x hx)).ne'
  have hLower : ∀ᵐ z ∂μ, ∀ j, ((hl j).toLp (lower j)) z = lower j z :=
    ae_all_iff.2 fun j => (hl j).coeFn_toLp
  have hnorm := Lp.norm_le_of_ae_norm_le (p := 2) (μ := μ)
    (Finset.univ : Finset (Fin 4)) (g := hn.toLp normal) (s := hs.toLp src)
    (h := fun j => (hl j).toLp (lower j)) (inv_nonneg.2 hp₀.le) hM (by
      filter_upwards [hpos, hn.coeFn_toLp, hs.coeFn_toLp, hLower] with z hz hnz hsz hlz
      have heq := seedCartesianShellNormalJet_mul_eq s f hY ha hP₀ hP
        (time z) (pos z) hz (ang z)
      have heq' : c.P (pos z) • normal z =
          src z - ∑ j : Fin 4, seedCartesianShellLowerCoeff ε S c a (pos z) j • lower j z := by
        simpa only [smul_eq_mul] using heq
      have hbound := norm_le_of_smul_eq_sub_sum (Finset.univ : Finset (Fin 4))
        hp₀ (hlo (pos z) hz) (fun j _ => hcoef (pos z) hz j) heq'
      simpa only [hnz, hsz, hlz] using hbound)
  exact hnorm.trans_eq (by ring)

end Shell

/-- Section 5.6. The physical slope bound and a nonzero time direction rule out nonnegative native
diagonal bounds for each positive damping value in the interval. -/
theorem not_seedCompatibleEnergyForm_coercive_of_physicalSlope
    (p : ℕ) (_hp : Odd p) {pMin : ℕ} (_hpMin : pMin ≤ p)
    {R a b S ε ε₀ α : ℝ} {Ω : ℝ × ℝ} {v : ℝ → ℝ} {c : OuterCoefficients}
    (hR : 0 < R) (hab : a < b) (hS : 0 < S) (hε : ε ∈ Ioo 0 ε₀) (hc : c.eps = ε)
    (hΩ : Ω.1 ≠ 0 ∨ Ω.2 ≠ 0) (hα : 0 < α)
    (hv : ContDiff ℝ 1 v) (hden : ∀ x ∈ Icc 0 R, 1 - v x ^ 2 ≠ 0)
    (hvp : ∀ x ∈ Ioo 0 R, 0 < v x ∧ v x < 1 - α)
    (hP : ContinuousOn c.P (Icc a b)) (hb : ContinuousOn c.b (Icc a b))
    (hq : ContinuousOn c.q (Icc a b)) {d : ℝ} (hd : 0 ≤ d) :
    ¬ (∀ u : joinedCompatibleSpace ε Ω S hR hab, d * ‖u‖ ^ 2 ≤
      joinedCompatibleEnergyForm (ε := ε) (Ω := Ω) (S := S)
        hR hab α v c hv hden hP hb hq u u) := by
  intro hcoerc
  have hsub (x : ℝ) (hx : x ∈ Ioo 0 R) : v x ^ 2 < 1 := by
    have hs := hvp x hx
    have hlt : v x < 1 := hs.2.trans (by linarith only [hα])
    simpa only [one_pow] using pow_lt_pow_left₀ hlt hs.1.le (by decide : (2 : ℕ) ≠ 0)
  obtain ⟨q, _, hneg⟩ := exists_seedCompatibleEnergyForm_self_neg_of_shellZero
    hR hab hS hε.1 hc hΩ (by linarith only [hα]) hv hden hsub hP hb hq
  let u : joinedCompatibleSpace ε Ω S hR hab :=
    ⟨q.jet ε Ω S hR hab, q.jet_mem_joinedCompatibleSpace hR hab⟩
  exact (not_lt_of_ge ((mul_nonneg hd (sq_nonneg ‖u‖)).trans (hcoerc u))) hneg

end NLW
