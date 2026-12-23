module

public import NLW.Radial.JoinedCompatibleSpace
public import NLW.Radial.JoinedJetRecovery
public import NLW.Radial.PhysicalBallEllipticJets

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Physical jet recovery on the separated seed core

The shell flux equation controls the second normal derivative on a closed
shell interval. On interior Cartesian charts a bounded operator on five
physical jet slots reads the ball forcing of a finite sum of physical shoots.
The low jets of the same shoots lie in the compatible energy space.
-/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal

namespace NLW

section Shell

variable {a b : ℝ} {P P₁ : ℝ → ℝ} {D : ℂ} {V g F J : ℝ → ℂ}

/-- Section 5.5. Differentiate the flux relation of an actual shell mode and use its forced equation
to recover the second radial derivative, including the two endpoints. -/
theorem IsComplexShellMode.mul_derivWithin_radial_eq
    (h : IsComplexShellMode a b P D V g F J) (hab : a < b)
    (hP₀ : ∀ x ∈ Icc a b, P x ≠ 0)
    (hP : ∀ x ∈ Icc a b,
      HasDerivWithinAt (fun r => (P r : ℂ)) (P₁ x : ℂ) (Icc a b) x)
    (hF : ContDiffOn ℝ 2 F (Icc a b)) {x : ℝ} (hx : x ∈ Icc a b) :
    (P x : ℂ) * derivWithin (derivWithin F (Icc a b)) (Icc a b) x =
      g x - (D + (P₁ x : ℂ)) * derivWithin F (Icc a b) x + V x * F x := by
  have hu := uniqueDiffOn_Icc hab
  have hU : ∀ r ∈ Icc a b, derivWithin F (Icc a b) r = J r / (P r : ℂ) :=
    fun r hr => (h.hasDerivWithinAt_position r hr).derivWithin (hu r hr)
  have hPJ : EqOn (fun r => (P r : ℂ) * derivWithin F (Icc a b) r) J (Icc a b) := by
    intro r hr
    change (P r : ℂ) * derivWithin F (Icc a b) r = J r
    rw [hU r hr, mul_comm, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hP₀ r hr))]
  have hUd : ContDiffOn ℝ 1 (derivWithin F (Icc a b)) (Icc a b) :=
    hF.derivWithin hu (by norm_num)
  have hprod := (hP x hx).mul ((hUd.differentiableOn (by norm_num) x hx).hasDerivWithinAt)
  have hflux := (h.hasDerivWithinAt_flux x hx).congr_of_mem hPJ hx
  have he := (hprod.derivWithin (hu x hx)).symm.trans (hflux.derivWithin (hu x hx))
  rw [← hU x hx] at he
  linear_combination he

/-- Section 5.5. The differentiated flux equation gives an `L²` estimate of the second radial slot
using the value, first radial slot, and actual forcing of the mode. The measure can include a center
weight supported on the closed shell interval. -/
theorem IsComplexShellMode.norm_second_radial_toLp_le
    (h : IsComplexShellMode a b P D V g F J) (hab : a < b)
    (hP : ∀ x ∈ Icc a b,
      HasDerivWithinAt (fun r => (P r : ℂ)) (P₁ x : ℂ) (Icc a b) x)
    (hF : ContDiffOn ℝ 2 F (Icc a b))
    {p₀ M : ℝ} (hp₀ : 0 < p₀) (hM : 0 ≤ M)
    (hlo : ∀ x ∈ Icc a b, p₀ ≤ P x)
    (hD : ∀ x ∈ Icc a b, ‖D + (P₁ x : ℂ)‖ ≤ M)
    (hV : ∀ x ∈ Icc a b, ‖V x‖ ≤ M)
    {μ : Measure ℝ} (hμ : ∀ᵐ x ∂μ, x ∈ Icc a b)
    (hv : MemLp F 2 μ) (hs : MemLp g 2 μ)
    (hu : MemLp (derivWithin F (Icc a b)) 2 μ)
    (huu : MemLp (derivWithin (derivWithin F (Icc a b)) (Icc a b)) 2 μ) :
    ‖huu.toLp _‖ ≤ p₀⁻¹ * (‖hs.toLp _‖ + M * (‖hu.toLp _‖ + ‖hv.toLp _‖)) := by
  let lower : Fin 2 → Lp ℂ 2 μ := ![hu.toLp _, hv.toLp _]
  have hP₀ (x : ℝ) (hx : x ∈ Icc a b) : P x ≠ 0 := (hp₀.trans_le (hlo x hx)).ne'
  have hbound := Lp.norm_le_of_ae_norm_le (p := 2) (μ := μ)
    (Finset.univ : Finset (Fin 2)) (g := huu.toLp _) (s := hs.toLp _) (h := lower)
    (inv_nonneg.2 hp₀.le) hM (by
      filter_upwards [hμ, huu.coeFn_toLp, hs.coeFn_toLp, hu.coeFn_toLp, hv.coeFn_toLp]
        with x hx hxx hsrc hrad hval
      rw [Fin.sum_univ_two]
      change ‖(huu.toLp _) x‖ ≤
        p₀⁻¹ * (‖(hs.toLp _) x‖ + M * (‖(hu.toLp _) x‖ + ‖(hv.toLp _) x‖))
      rw [hxx, hsrc, hrad, hval]
      let U := derivWithin F (Icc a b)
      let W := derivWithin U (Icc a b)
      change ‖W x‖ ≤ p₀⁻¹ * (‖g x‖ + M * (‖U x‖ + ‖F x‖))
      have he : (P x : ℂ) * W x = g x - ((D + (P₁ x : ℂ)) * U x - V x * F x) := by
        change (P x : ℂ) * derivWithin (derivWithin F (Icc a b)) (Icc a b) x = _
        rw [h.mul_derivWithin_radial_eq hab hP₀ hP hF hx]
        ring
      rw [mul_comm, ← div_eq_mul_inv, le_div_iff₀ hp₀, mul_comm ‖W x‖ p₀]
      calc
        p₀ * ‖W x‖ ≤ P x * ‖W x‖ := mul_le_mul_of_nonneg_right (hlo x hx) (norm_nonneg _)
        _ = ‖(P x : ℂ) * W x‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hp₀.le.trans (hlo x hx))]
        _ ≤ ‖g x‖ + (‖(D + (P₁ x : ℂ)) * U x‖ + ‖V x * F x‖) := by
          rw [he]
          exact (norm_sub_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
        _ ≤ ‖g x‖ + M * (‖U x‖ + ‖F x‖) := by
          rw [mul_add, norm_mul, norm_mul]
          exact add_le_add le_rfl
            (add_le_add (mul_le_mul_of_nonneg_right (hD x hx) (norm_nonneg _))
              (mul_le_mul_of_nonneg_right (hV x hx) (norm_nonneg _))))
  rw [Fin.sum_univ_two] at hbound
  exact hbound

end Shell

section Cartesian

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

local notation "BallSlots" => PiLp 2 (fun _ : Fin 5 => Lp ℝ 2 μ)

/-- The five scalar jet contractions used by the Cartesian background
operator, pulled back by a chart with physical time and position. -/
noncomputable def seedPhysicalCartesianJets (time : X → ℝ) (pos : X → Space)
    (F : ℝ → Space → ℝ) : Fin 5 → X → ℝ :=
  ![fun z => Laplacian.laplacian (F (time z)) (pos z),
    fun z => iteratedFDeriv ℝ 2 (F (time z)) (pos z) (fun _ => pos z),
    fun z => fderiv ℝ (F (time z)) (pos z) (pos z),
    fun z => fderiv ℝ (fun y => deriv (fun s => F s y) (time z)) (pos z) (pos z),
    fun z => deriv (fun s => deriv (fun r => F r (pos z)) s) (time z)]

private theorem seedPhysical_memLp_top (q : C(X, ℝ)) : MemLp q ∞ μ :=
  memLp_top_of_bound q.continuous.aestronglyMeasurable ‖q‖
    (ae_of_all _ q.norm_coe_le_norm)

private noncomputable def seedPhysicalCartesianReadback (coeff : Fin 5 → C(X, ℝ)) :
    BallSlots →L[ℝ] Lp ℝ 2 μ :=
  ∑ j, ((ContinuousLinearMap.mul ℝ ℝ).holderL μ ∞ 2 2
    ((seedPhysical_memLp_top (μ := μ) (coeff j)).toLp _)).comp
    (PiLp.proj 2 (fun _ : Fin 5 => Lp ℝ 2 μ) j)

private theorem seedPhysicalCartesianReadback_ae (coeff : Fin 5 → C(X, ℝ))
    (u : BallSlots) :
    seedPhysicalCartesianReadback coeff u =ᵐ[μ] fun z => ∑ j, coeff j z * u j z := by
  let L (j : Fin 5) : Lp ℝ 2 μ :=
    (ContinuousLinearMap.mul ℝ ℝ).holder 2
      ((seedPhysical_memLp_top (μ := μ) (coeff j)).toLp _) (u j)
  have hsum : seedPhysicalCartesianReadback coeff u = ∑ j, L j := by
    simp only [seedPhysicalCartesianReadback, _root_.sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.holderL_apply_apply, L]
    rfl
  have hL : ∀ j : Fin 5, L j =ᵐ[μ] fun z => coeff j z * u j z := by
    intro j
    have hmul := (ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r := 2)
      ((seedPhysical_memLp_top (μ := μ) (coeff j)).toLp _) (u j)
    filter_upwards [hmul, (seedPhysical_memLp_top (μ := μ) (coeff j)).coeFn_toLp]
      with z hz hcz
    change _ = coeff j z * u j z
    rw [show L j z =
      (ContinuousLinearMap.mul ℝ ℝ)
        (((seedPhysical_memLp_top (μ := μ) (coeff j)).toLp _) z) (u j z) from hz, hcz]
    rfl
  rw [hsum]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ L, ae_all_iff.2 hL] with z hz hcz
  exact hz.trans (Finset.sum_congr rfl fun j _ => hcz j)

/-- Section 5.6. The Cartesian ball component of the strong operator reads the actual forcing of
finite sums of physical Dirichlet shoots. The readback acts on all five-slot vectors and is the same
for every positive damping parameter in the specified interval. -/
theorem exists_seedPhysicalCartesianReadback_modal
    {ι : Type*} {α R a K Rstar ε₀ : ℝ} {v : ℝ → ℝ} {c : OuterCoefficients}
    {m : ι → ℤ × ℤ} {Ω : ℝ × ℝ} {l : ι → ℕ} {Y : ι → Space → ℝ}
    {h g : ι → ℝ → ℂ}
    (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v) (hden : ∀ r, 1 - v r ^ 2 ≠ 0)
    (ha : a < c.xc) (hP : ∀ x ∈ Icc a c.xc, c.P x ≠ 0)
    (hY : ∀ i, IsSolidHarmonic (l i) (Y i))
    (time : X → ℝ) (pos : C(X, Space)) (hpos : ∀ z, pos z ∈ Metric.ball 0 R) :
    ∃ A : BallSlots →L[ℝ] Lp ℝ 2 μ,
      ∀ {ε : ℝ}, ε ∈ Ioo 0 ε₀ → ∀ (s : Finset ι)
        (f : ∀ i, PhysicalJoinedDirichletMode ε α a R K Rstar v c
          (m i) Ω (l i) (Y i) (h i) (g i)),
        let ν := fun i => matchedBallFrequency (m i) Ω ε
        let field := fun t y => ∑ i ∈ s, acousticModePair (ν i) (Y i) (f i).ballAmplitude t y
        let src := fun z => ∑ i ∈ s, acousticModePair (ν i) (Y i)
          (fun r => radialA α (v r) • h i r) (time z) (pos z)
        ∀ (hj : ∀ j, MemLp (seedPhysicalCartesianJets time pos field j) 2 μ)
          (hs : MemLp src 2 μ),
          A (WithLp.toLp 2 fun j => (hj j).toLp _) = hs.toLp src := by
  obtain ⟨q₀, q₁, q₂, q₃, q₄, hc₀, hc₁, hc₂, hc₃, hc₄, hop⟩ :=
    exists_smooth_acousticCartesianBallOperator_coefficients (α := α) hv ho hden
  let coeff : Fin 5 → C(X, ℝ) :=
    ![⟨q₀ ∘ pos, hc₀.continuous.comp pos.continuous⟩,
      ⟨q₁ ∘ pos, hc₁.continuous.comp pos.continuous⟩,
      ⟨q₂ ∘ pos, hc₂.continuous.comp pos.continuous⟩,
      ⟨(-q₃) ∘ pos, hc₃.continuous.neg.comp pos.continuous⟩,
      ⟨(-q₄) ∘ pos, hc₄.continuous.neg.comp pos.continuous⟩]
  refine ⟨seedPhysicalCartesianReadback coeff, ?_⟩
  intro ε _ s f ν field src hj hs
  let u : BallSlots := WithLp.toLp 2 fun j => (hj j).toLp _
  have hslot : ∀ᵐ z ∂μ, ∀ j, u j z = seedPhysicalCartesianJets time pos field j z :=
    ae_all_iff.2 fun j => (hj j).coeFn_toLp
  have hball := (physicalJoinedDirichletMode_sum_equations s f (fun i _ => hY i) ha hP).2.1
  apply Lp.ext
  filter_upwards [seedPhysicalCartesianReadback_ae coeff u, hslot, hs.coeFn_toLp]
    with z hz hjz hsz
  change seedPhysicalCartesianReadback coeff u z = (hs.toLp src) z
  rw [hz, hsz]
  calc
    ∑ j, coeff j z * u j z =
        ∑ j, coeff j z * seedPhysicalCartesianJets time pos field j z :=
      Finset.sum_congr rfl fun j _ => by rw [hjz j]
    _ = acousticCartesianBallOperator α v field (time z) (pos z) := by
      rw [Fin.sum_univ_five, hop]
      change
        q₀ (pos z) * Laplacian.laplacian (field (time z)) (pos z) +
        q₁ (pos z) * iteratedFDeriv ℝ 2 (field (time z)) (pos z) (fun _ => pos z) +
        q₂ (pos z) * fderiv ℝ (field (time z)) (pos z) (pos z) +
        (-q₃ (pos z)) *
          fderiv ℝ (fun y => deriv (fun s => field s y) (time z)) (pos z) (pos z) +
        (-q₄ (pos z)) * deriv (fun s => deriv (fun r => field r (pos z)) s) (time z) = _
      ring
    _ = src z := hball (time z) (pos z) (hpos z)

end Cartesian

section Compatibility

variable {ι : Type*} {ε α a R K Rstar : ℝ} {v : ℝ → ℝ} {c : OuterCoefficients}
  {m : ι → ℤ × ℤ} {Ω : ℝ × ℝ} {l : ι → ℕ} {Y : ι → Space → ℝ}
  {h g : ι → ℝ → ℂ}

/-- Section 5.6. The finite physical shooting fields give compatible native energy jets and have
zero exterior trace. -/
theorem seedPhysicalModalJet_mem_compatible
    (hR : 0 < R) (ha : a < c.xc) (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v)
    (hden : ∀ r ∈ Icc (-R) R, 1 - v r ^ 2 ≠ 0)
    (hA : ∀ r ∈ Icc (-R) R, radialA α (v r) ≠ 0)
    (hY : ∀ i, IsSolidHarmonic (l i) (Y i))
    (hh : ∀ i, ContDiffOn ℝ ∞ (h i) (Icc (-R) R)) (he : ∀ i, Function.Even (h i))
    (f : ∀ i, PhysicalJoinedDirichletMode ε α a R K Rstar v c
      (m i) Ω (l i) (Y i) (h i) (g i)) (s : Finset ι) (w : ι → ℝ) :
    let u := ∑ i ∈ s, w i •
      ((f i).toJoinedSmoothJetMode hR (hY i) hv ho hden hA (hh i) (he i)).jet ε Ω Rstar hR ha
    u ∈ joinedCompatibleSpace ε Ω Rstar hR ha ∧ joinedPhysicalModalTrace ha u = 0 := by
  let U := joinedCompatibleSpace ε Ω Rstar hR ha
  let mode (i : ι) := (f i).toJoinedSmoothJetMode hR (hY i) hv ho hden hA (hh i) (he i)
  intro u
  have hu : u ∈ U := by
    change (∑ i ∈ s, w i • (mode i).jet ε Ω Rstar hR ha) ∈ U
    exact U.sum_mem fun i _ =>
      U.smul_mem (w i) ((mode i).jet_mem_joinedCompatibleSpace hR ha)
  exact ⟨hu, joinedPhysicalModalTrace_eq_zero_of_mem_joinedCompatibleSpace hR ha hu⟩

end Compatibility

end NLW
