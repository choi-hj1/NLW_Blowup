module

public import NLW.Radial.JoinedPhysicalIntegral
public import NLW.Radial.JoinedPhysicalNormComparison

import all NLW.Radial.OuterAverage
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Module.FiniteDimension
import all NLW.Radial.JoinedEnergyClosure
import all NLW.Radial.JoinedPhysicalNormComparison

/-! # Unweighted energy in the physical ball and shell norms -/

public section

open Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Interval NNReal

namespace NLW

local notation "Transverse" => OuterTorus × UnitSphere

/-- At each fixed phase and direction the inverse phase translation cancels
the ball clock shift. The resulting radial integral has exactly the polar
Jacobian relative to the shell angular area. -/
theorem integral_ballPhysicalDensity_at_phase {rc R S : ℝ} {ξ A : ℝ → ℝ}
    (hrc : 0 ≤ rc) (hξ : ContinuousOn ξ (Icc 0 rc))
    (hA : ContinuousOn A (Icc 0 rc)) (hmap : MapsTo ξ (Icc 0 rc) (Icc 0 R))
    (hξ₀ : ξ 0 = 0) (hξc : ξ rc = R)
    (hclock : ∀ r ∈ Ioo 0 rc, HasDerivAt ξ (A r) r)
    (shift : ℝ → OuterTorus) (θ : OuterTorus) (y : UnitSphere)
    {f : ℝ × Transverse → ℝ} (hf : ContinuousOn f (Icc 0 R ×ˢ univ)) :
    (∫ r in (0 : ℝ)..rc, ballPhysicalDensity S 1 (ξ r) (A r) *
      f (ξ r, (θ - shift r) + shift r, y)) =
      ∫ x in (0 : ℝ)..R, Real.sinh x ^ 2 / S ^ 2 * f (x, θ, y) := by
  let F := fun x => Real.sinh x ^ 2 / S ^ 2 * f (x, θ, y)
  have hF : ContinuousOn F (Icc 0 R) :=
    ((Real.continuous_sinh.pow 2).div_const _).continuousOn.mul
      (hf.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hx => ⟨hx, mem_univ _⟩))
  have hcomp := intervalIntegral.integral_comp_mul_deriv''
    (by rwa [uIcc_of_le hrc] : ContinuousOn ξ (uIcc 0 rc))
    (by simpa only [min_eq_left hrc, max_eq_right hrc] using
      fun r hr => (hclock r hr).hasDerivWithinAt)
    (by rwa [uIcc_of_le hrc] : ContinuousOn A (uIcc 0 rc))
    (hF.mono (by rw [uIcc_of_le hrc]; exact hmap.image_subset))
  calc
    _ = ∫ r in (0 : ℝ)..rc, F (ξ r) * A r := by
      apply intervalIntegral.integral_congr
      intro r _
      simp only [ballPhysicalDensity, F, sub_add_cancel, one_mul]
      ring
    _ = _ := by simpa only [F, Function.comp_apply, hξ₀, hξc] using hcomp

/-- The unweighted separated sources are dense in the physical ball and
shell source space. The ball forcing factor is the radial principal
coefficient in the physical radius. -/
theorem denseRange_unweighted_joinedSeparatedSourceLinear {α R a b S : ℝ} {v : ℝ → ℝ}
    (hv : ContDiff ℝ ∞ v)
    (hden : ∀ x ∈ Icc (-R) R, 1 - v x ^ 2 ≠ 0)
    (hA₀ : ∀ x ∈ Icc 0 R, radialA α (v x) ≠ 0) :
    DenseRange (joinedSeparatedSourceLinear (a := a) (xc := b) (S := S) 1 1
      (contDiffOn_ballForcing_radialA (α := α) hv hden).continuousOn) :=
  denseRange_joinedSeparatedSourceLinear 1 1 (contDiffOn_ballForcing_radialA hv hden)
    (fun x hx => Complex.ofReal_ne_zero.mpr (hA₀ x hx))

private theorem joined_shell_memLp_of_continuousOn {H : Type*} [NormedAddCommGroup H]
    {a b : ℝ} {F : ℝ → H} (hF : ContinuousOn F (Icc a b)) :
    MemLp F 2 (shellIntervalMeasure a b) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image hF.norm
  apply MemLp.of_bound (μ := shellIntervalMeasure a b)
    ((hF.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) C
  exact (ae_restrict_mem measurableSet_Ioc).mono (fun x hx =>
    hC ⟨x, Ioc_subset_Icc_self hx, rfl⟩)

/-- A continuous linear realization of each shell amplitude preserves the
radial derivative and its homogeneous exterior trace. The realization can
take values in the transverse Hilbert space, retaining all phases at once. -/
theorem shellLeftTrace_joinedModal_sum {ι H : Type*} (s : Finset ι)
    [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]
    {ε α a R K S : ℝ} {v : ℝ → ℝ} {c : OuterCoefficients}
    {m : ι → ℤ × ℤ} {Ω : ℝ × ℝ} {l : ι → ℕ} {Y : ι → Space → ℝ}
    {h g : ι → ℝ → ℂ}
    (f : ∀ i, PhysicalJoinedDirichletMode ε α a R K S v c (m i) Ω (l i) (Y i) (h i) (g i))
    (M : ι → ℂ →L[ℝ] H) (ha : a < c.xc)
    (hP : ∀ x ∈ Icc a c.xc, DifferentiableAt ℝ c.P x ∧ c.P x ≠ 0) :
    let F := fun x => ∑ i ∈ s, M i ((f i).shellAmplitude x)
    let U := fun x => ∑ i ∈ s, M i ((f i).shellFlux x / (c.P x : ℂ))
    ∃ (hF : MemLp F 2 (shellIntervalMeasure a c.xc))
      (hU : MemLp U 2 (shellIntervalMeasure a c.xc)),
      shellLeftTrace ha (hF.toLp F, hU.toLp U) = 0 := by
  intro F U
  choose X J hX hJ hF' hU' using fun i => (f i).matched.shell.exists_shellJetExtension ha hP
  let FX := fun x => ∑ i ∈ s, M i (X i x)
  let UJ := fun x => ∑ i ∈ s, M i (J i x)
  have hd (x : ℝ) (hx : x ∈ Icc a c.xc) : HasDerivAt FX (UJ x) x :=
    HasDerivAt.fun_sum (fun i _ => (M i).hasFDerivAt.comp_hasDerivAt x (hF' i x hx))
  have hUJ : ContinuousOn UJ (Icc a c.xc) :=
    continuousOn_finsetSum s fun i _ => (M i).continuous.comp_continuousOn
      (fun x hx => (hU' i x hx).continuousAt.continuousWithinAt)
  have hFXLp : MemLp FX 2 (shellIntervalMeasure a c.xc) := joined_shell_memLp_of_continuousOn
    (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
  have hUJLp : MemLp UJ 2 (shellIntervalMeasure a c.xc) := joined_shell_memLp_of_continuousOn hUJ
  have hEqX : FX =ᵐ[shellIntervalMeasure a c.xc] F :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hx =>
      Finset.sum_congr rfl fun i _ => congrArg (M i) (hX i (Ioc_subset_Icc_self hx))
  have hEqJ : UJ =ᵐ[shellIntervalMeasure a c.xc] U :=
    (ae_restrict_mem measurableSet_Ioc).mono fun _ hx =>
      Finset.sum_congr rfl fun i _ => congrArg (M i) (hJ i (Ioc_subset_Icc_self hx))
  have hFLp := (memLp_congr_ae hEqX).mp hFXLp
  have hULp := (memLp_congr_ae hEqJ).mp hUJLp
  refine ⟨hFLp, hULp, ?_⟩
  rw [← MemLp.toLp_congr hFXLp hFLp hEqX,
    ← MemLp.toLp_congr hUJLp hULp hEqJ,
    shellLeftTrace_eq_of_hasDerivAt ha hFXLp hUJLp hd hUJ]
  exact Finset.sum_eq_zero fun i _ => by
    rw [hX i (show a ∈ Icc a c.xc from ⟨le_rfl, ha.le⟩), (f i).dirichlet, map_zero]

private local instance : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

/-- Real modal reconstruction on the transverse slice with the sphere
area at the physical shell radius. -/
noncomputable def joinedShellModalSlice (S : ℝ) (m : ℤ × ℤ) {Y : Space → ℝ}
    (hY : Continuous Y) : ℂ →L[ℝ] Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure) :=
  (ContinuousMap.toLp 2 (joinedAngularArea S • outerTransverseMeasure) ℝ).comp
    (LinearMap.toContinuousLinearMap
      { toFun := fun u => ⟨fun z : Transverse => matchedTorusPair m z.1 (Y z.2) u,
          (hY.comp (continuous_subtypeVal.comp continuous_snd)).mul
            (continuous_const.mul (Complex.continuous_re.comp
              (((ballTimeCharacter m).continuous.comp continuous_fst).mul continuous_const)))⟩
        map_add' := fun u w => ContinuousMap.ext fun z =>
          matchedTorusPair_add_amplitude m z.1 (Y z.2) u w
        map_smul' := fun r u => ContinuousMap.ext fun z => by
          change matchedTorusPair m z.1 (Y z.2) (r • u) = r * matchedTorusPair m z.1 (Y z.2) u
          simp only [matchedTorusPair, Complex.real_smul]
          rw [show ballTimeCharacter m z.1 * ((r : ℂ) * u) =
            (r : ℂ) * (ballTimeCharacter m z.1 * u) by ring,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          ring })

/-- The shell slice reconstruction agrees with the pointwise real
Fourier pair almost everywhere in the physical transverse measure. -/
theorem joinedShellModalSlice_ae_eq (S : ℝ) (m : ℤ × ℤ) {Y : Space → ℝ}
    (hY : Continuous Y) (u : ℂ) :
    joinedShellModalSlice S m hY u =ᵐ[joinedAngularArea S • outerTransverseMeasure]
      fun z => matchedTorusPair m z.1 (Y z.2) u := by
  unfold joinedShellModalSlice
  exact ContinuousMap.coeFn_toLp _ _

/-- The simultaneous transverse (L^2) trace of every finite matched
physical solution vanishes at the exterior shell endpoint. -/
theorem shellLeftTrace_joinedPhysicalModal_sum {ι : Type*} (s : Finset ι)
    {ε α a R K S : ℝ} {v : ℝ → ℝ} {c : OuterCoefficients}
    {m : ι → ℤ × ℤ} {Ω : ℝ × ℝ} {l : ι → ℕ} {Y : ι → Space → ℝ}
    {h g : ι → ℝ → ℂ}
    (f : ∀ i, PhysicalJoinedDirichletMode ε α a R K S v c (m i) Ω (l i) (Y i) (h i) (g i))
    (hY : ∀ i, Continuous (Y i)) (ha : a < c.xc)
    (hP : ∀ x ∈ Icc a c.xc, DifferentiableAt ℝ c.P x ∧ c.P x ≠ 0) :
    let M := fun i => joinedShellModalSlice S (m i) (hY i)
    let F := fun x => ∑ i ∈ s, M i ((f i).shellAmplitude x)
    let U := fun x => ∑ i ∈ s, M i ((f i).shellFlux x / (c.P x : ℂ))
    ∃ (hF : MemLp F 2 (shellIntervalMeasure a c.xc))
      (hU : MemLp U 2 (shellIntervalMeasure a c.xc)),
      shellLeftTrace ha (hF.toLp F, hU.toLp U) = 0 :=
  shellLeftTrace_joinedModal_sum s f (fun i => joinedShellModalSlice S (m i) (hY i)) ha hP

/-- The iterated (L^2) shell realization has exactly the physical strip
norm. In particular the angular area is included once, in the transverse
measure, with Lebesgue measure in the shell coordinate. -/
theorem norm_joinedShellModalSlice_sum_toLp {ι : Type*} (s : Finset ι)
    {a b S : ℝ} {m : ι → ℤ × ℤ} {Y : ι → Space → ℝ} {u : ι → ℝ → ℂ}
    (hY : ∀ i, Continuous (Y i)) (hu : ∀ i ∈ s, ContinuousOn (u i) (Icc a b)) :
    let F := fun x => ∑ i ∈ s, joinedShellModalSlice S (m i) (hY i) (u i x)
    ∃ hF : MemLp F 2 (shellIntervalMeasure a b),
      ‖hF.toLp F‖ = joinedShellL2Norm a b S
        (fun z => joinedModalTrace s m Y u z.1 z.2.1 z.2.2) := by
  intro F
  let μ := shellIntervalMeasure a b
  let ν := joinedAngularArea S • outerTransverseMeasure
  let k := fun z : ℝ × Transverse => joinedModalTrace s m Y u z.1 z.2.1 z.2.2
  have hF := joined_shell_memLp_of_continuousOn (F := F)
    (continuousOn_finsetSum s fun i hi => (joinedShellModalSlice S (m i) (hY i)).continuous
      |>.comp_continuousOn (hu i hi))
  refine ⟨hF, ?_⟩
  have hnorm (x : ℝ) : ‖F x‖ ^ 2 = ∫ z, k (x, z) ^ 2 ∂ν := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    have h₀ := Lp.coeFn_fun_finsetSum s (fun i => joinedShellModalSlice S (m i) (hY i) (u i x))
    have h₁ := (Filter.eventually_all_finset s).2 (fun i _ =>
      joinedShellModalSlice_ae_eq S (m i) (hY i) (u i x))
    filter_upwards [h₀, h₁] with z hz hzi
    have hz : (F x : Transverse → ℝ) z = k (x, z) :=
      hz.trans (Finset.sum_congr rfl hzi)
    rw [hz, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have hk : Integrable (fun z => k z ^ 2) (μ.prod ν) := by
    apply joined_compact_strip_integrable
    exact (continuousOn_joinedModalTrace s (fun i _ => hY i) hu).pow 2
  have hsq : ‖hF.toLp F‖ ^ 2 = ∫ z, k z ^ 2 ∂(μ.prod ν) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, integral_prod _ hk]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp hF] with x hx
    rw [hx, real_inner_self_eq_norm_sq, hnorm]
  change ‖hF.toLp F‖ = √(∫ z, k z ^ 2 ∂(μ.prod ν))
  rw [← hsq, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]

/-- Scaling a matched physical Dirichlet mode by a complex amplitude
scales both sources and all four radial slots. This permits arbitrary
real linear combinations of the finite classical fields. -/
@[expose] noncomputable def PhysicalJoinedDirichletMode.const_mul
    {ε α a R K S : ℝ} {v : ℝ → ℝ} {c : OuterCoefficients}
    {m : ℤ × ℤ} {Ω : ℝ × ℝ} {l : ℕ} {Y : Space → ℝ} {h g : ℝ → ℂ}
    (f : PhysicalJoinedDirichletMode ε α a R K S v c m Ω l Y h g)
    (u : ℂ) (hR : 0 < R) (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v)
    (hden : ∀ x ∈ Icc (-R) R, 1 - v x ^ 2 ≠ 0)
    (hA : ∀ x ∈ Icc (-R) R, radialA α (v x) ≠ 0)
    (hY : IsSolidHarmonic l Y) (hh : ContDiffOn ℝ ∞ h (Icc (-R) R)) (he : Function.Even h)
    (ha : a < c.xc) (hP : ∀ x ∈ Icc a c.xc, c.P x ≠ 0) :
    PhysicalJoinedDirichletMode ε α a R K S v c m Ω l Y
      (fun x => u * h x) (fun x => u * g x) := by
  have hb := (f.regular.const_mul u).acousticModePair_cartesian hR hv ho hden hA hY
    (contDiffOn_const.mul hh) (fun r => congrArg (u * ·) (he r))
  exact
    { center := u * f.center
      ballAmplitude := fun x => u * f.ballAmplitude x
      ballSlope := fun x => u * f.ballSlope x
      shellAmplitude := fun x => u * f.shellAmplitude x
      shellFlux := fun x => u * f.shellFlux x
      regular := f.regular.const_mul u
      matched := f.matched.const_mul u
      dirichlet := by rw [f.dirichlet, mul_zero]
      smoothShell := contDiffOn_const.mul f.smoothShell
      smoothFlux := contDiffOn_const.mul f.smoothFlux
      smoothBall := hb.1
      ballEquation := hb.2
      shellEquation := (f.matched.shell.const_mul u).acousticShellPair_equation hY ha hP }

/-- The scalar, radial and time slots carry the hyperbolic volume factor
relative to the strip measure. The angular slot already includes its own
compensating hyperbolic scale. -/
@[expose] noncomputable def joinedBallModalEnergyVector {ι : Type*} (s : Finset ι)
    (S : ℝ) (m : ι → ℤ × ℤ) (Y : ι → Space → ℝ) (P J V : ι → ℝ → ℂ)
    (z : ℝ × Transverse) :
    WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3 × Fin 3)) :=
  let T := fun w => joinedModalTrace s m Y w z.1 z.2.1
  S⁻¹ • WithLp.toLp 2 (Real.sinh z.1 • !₂[T J z.2.2, T V z.2.2, T P z.2.2],
    outerRotationGradient 1 (T P) z.2.2)

/-- The square of the Hilbert vector norm is exactly the physical ball
energy integrand in the strip measure. -/
theorem norm_sq_joinedBallModalEnergyVector {ι : Type*} (s : Finset ι)
    (S : ℝ) (m : ι → ℤ × ℤ) (Y : ι → Space → ℝ) (P J V : ι → ℝ → ℂ)
    (z : ℝ × Transverse) :
    ‖joinedBallModalEnergyVector s S m Y P J V z‖ ^ 2 =
      joinedBallModalEnergyDensity s m Y P J V z / S ^ 2 := by
  rw [joinedBallModalEnergyVector, norm_smul, mul_pow, WithLp.prod_norm_sq_eq_of_L2]
  change |S⁻¹| ^ 2 * (‖Real.sinh z.1 • !₂[
    joinedModalTrace s m Y J z.1 z.2.1 z.2.2,
    joinedModalTrace s m Y V z.1 z.2.1 z.2.2,
    joinedModalTrace s m Y P z.1 z.2.1 z.2.2]‖ ^ 2 +
    ‖outerRotationGradient 1 (joinedModalTrace s m Y P z.1 z.2.1) z.2.2‖ ^ 2) = _
  rw [norm_smul, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Nat.succ_eq_add_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
    Real.norm_eq_abs, sq_abs, joinedBallModalEnergyDensity, div_eq_mul_inv, inv_pow]
  ring

/-- The physical unweighted ball energy integral is the norm in the
Hilbert space of all four ball energy slots. -/
theorem norm_joinedBallModalEnergyVector_toLp {ι : Type*} (s : Finset ι)
    {R S : ℝ} {m : ι → ℤ × ℤ} {Y : ι → Space → ℝ} {P J V : ι → ℝ → ℂ}
    (hY : ∀ i ∈ s, ContDiff ℝ ∞ (Y i))
    (hP : ∀ i ∈ s, ContinuousOn (P i) (Icc 0 R))
    (hJ : ∀ i ∈ s, ContinuousOn (J i) (Icc 0 R))
    (hV : ∀ i ∈ s, ContinuousOn (V i) (Icc 0 R)) :
    let μ := (volume.restrict (Ioc 0 R)).prod (joinedAngularArea S • outerTransverseMeasure)
    let F := joinedBallModalEnergyVector s S m Y P J V
    ∃ hF : MemLp F 2 μ,
      ‖hF.toLp F‖ = √(∫ z, joinedBallModalEnergyDensity s m Y P J V z / S ^ 2 ∂μ) := by
  intro μ F
  have hYc (i : ι) (hi : i ∈ s) : Continuous (Y i) := (hY i hi).continuous
  have hJc := continuousOn_joinedModalTrace s (m := m) hYc hJ
  have hVc := continuousOn_joinedModalTrace s (m := m) hYc hV
  have hPc := continuousOn_joinedModalTrace s (m := m) hYc hP
  have hGc : ContinuousOn (fun z : ℝ × Transverse =>
      outerRotationGradient 1 (joinedModalTrace s m Y P z.1 z.2.1) z.2.2) (Icc 0 R ×ˢ univ) := by
    apply (continuousOn_finsetSum s (fun i hi =>
      continuousOn_outerRotationGradient_matchedTorusPair_transverse (hP i hi) 1 _ (hY i hi))).congr
    intro z _
    exact outerRotationGradient_finset_sum s 1 (fun i hi => (hY i hi).mul contDiff_const) z.2.2
  have hvec : ContinuousOn (fun z : ℝ × Transverse => (!₂[
      joinedModalTrace s m Y J z.1 z.2.1 z.2.2,
      joinedModalTrace s m Y V z.1 z.2.1 z.2.2,
      joinedModalTrace s m Y P z.1 z.2.1 z.2.2] : EuclideanSpace ℝ (Fin 3))) (Icc 0 R ×ˢ univ) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp_continuousOn
    apply continuousOn_pi.mpr
    intro i
    fin_cases i
    · exact hJc
    · exact hVc
    · exact hPc
  have hFc : ContinuousOn F (Icc 0 R ×ˢ univ) := by
    refine (((WithLp.prod_continuous_toLp 2 _ _).comp_continuousOn
      (((Real.continuous_sinh.comp continuous_fst).continuousOn.smul hvec).prodMk hGc)).const_smul S⁻¹).congr ?_
    intro z _
    rfl
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).bddAbove_image hFc.norm
  have hFm : AEStronglyMeasurable F μ := by
    dsimp only [μ]
    rw [Measure.restrict_prod_eq_prod_univ]
    exact (hFc.mono (prod_mono Ioc_subset_Icc_self Subset.rfl)).aestronglyMeasurable
      (measurableSet_Ioc.prod MeasurableSet.univ)
  have hF := MemLp.of_bound (p := 2) hFm C ((joined_strip_ae_mem 0 R (joinedAngularArea S)).mono
    fun z hz => hC ⟨z, ⟨Ioc_subset_Icc_self hz, mem_univ _⟩, rfl⟩)
  refine ⟨hF, ?_⟩
  have hsquare : ‖hF.toLp F‖ ^ 2 = ∫ z, joinedBallModalEnergyDensity s m Y P J V z / S ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp hF] with z hz
    rw [hz, real_inner_self_eq_norm_sq]
    exact norm_sq_joinedBallModalEnergyVector s S m Y P J V z
  rw [← hsquare, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]

/-- The comparison with the unweighted physical integral has constants
one and two on every fixed phase and angular slice, before Haar averaging. -/
theorem integral_ballPhysicalDensity_weight_comparison_at_phase
    {rc R S : ℝ} {ξ A : ℝ → ℝ} (hrc : 0 ≤ rc) (hR : 0 ≤ R)
    (hξ : ContinuousOn ξ (Icc 0 rc)) (hA : ContinuousOn A (Icc 0 rc))
    (hmap : MapsTo ξ (Icc 0 rc) (Icc 0 R)) (hξ₀ : ξ 0 = 0) (hξc : ξ rc = R)
    (hclock : ∀ r ∈ Ioo 0 rc, HasDerivAt ξ (A r) r)
    (shift : ℝ → OuterTorus) (θ : OuterTorus) (y : UnitSphere)
    {w f : ℝ × Transverse → ℝ}
    (hw : ContinuousOn w (Icc 0 R ×ˢ univ)) (hf : ContinuousOn f (Icc 0 R ×ˢ univ))
    (hwrange : ∀ x ∈ Icc 0 R, w (x, θ, y) ∈ Icc (1 / 2 : ℝ) 1)
    (hf₀ : ∀ x ∈ Icc 0 R, 0 ≤ f (x, θ, y)) :
    let B := ∫ r in (0 : ℝ)..rc, ballPhysicalDensity S 1 (ξ r) (A r) *
      f (ξ r, (θ - shift r) + shift r, y)
    let W := ∫ r in (0 : ℝ)..rc, ballPhysicalDensity S 1 (ξ r) (A r) *
      (w (ξ r, (θ - shift r) + shift r, y) * f (ξ r, (θ - shift r) + shift r, y))
    W ≤ B ∧ B ≤ 2 * W := by
  intro B W
  let p := fun x => Real.sinh x ^ 2 / S ^ 2 * f (x, θ, y)
  let q := fun x => Real.sinh x ^ 2 / S ^ 2 * (w (x, θ, y) * f (x, θ, y))
  have hp : ContinuousOn p (Icc 0 R) :=
    ((Real.continuous_sinh.pow 2).div_const _).continuousOn.mul
      (hf.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hx => ⟨hx, mem_univ _⟩))
  have hq : ContinuousOn q (Icc 0 R) :=
    ((Real.continuous_sinh.pow 2).div_const _).continuousOn.mul
      ((hw.mul hf).comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ hx => ⟨hx, mem_univ _⟩))
  have hp₀ (x : ℝ) (hx : x ∈ Icc 0 R) : 0 ≤ p x :=
    mul_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)) (hf₀ x hx)
  have hB : B = ∫ x in (0 : ℝ)..R, p x :=
    integral_ballPhysicalDensity_at_phase hrc hξ hA hmap hξ₀ hξc hclock shift θ y hf
  have hW : W = ∫ x in (0 : ℝ)..R, q x :=
    integral_ballPhysicalDensity_at_phase hrc hξ hA hmap hξ₀ hξc hclock shift θ y (hw.mul hf)
  have hqp (x : ℝ) : q x = w (x, θ, y) * p x := by
    dsimp only [p, q]
    ring
  have hpi := hp.intervalIntegrable_of_Icc (μ := volume) hR
  have hqi := hq.intervalIntegrable_of_Icc (μ := volume) hR
  rw [hB, hW]
  refine ⟨intervalIntegral.integral_mono_on hR hqi hpi (fun x hx => ?_), ?_⟩
  · rw [hqp]
    exact mul_le_of_le_one_left (hp₀ x hx) (hwrange x hx).2
  · rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on hR hpi (hqi.const_mul 2)
    intro x hx
    rw [hqp]
    calc
      p x = 2 * ((1 / 2) * p x) := by ring
      _ ≤ 2 * (w (x, θ, y) * p x) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (hwrange x hx).1 (hp₀ x hx)) zero_le_two

/-- View the angular derivative of a matched shell mode as a continuous
linear map from its complex amplitude to the physical transverse slots. -/
noncomputable def joinedShellModalGradient (S : ℝ) (m : ℤ × ℤ) {Y : Space → ℝ}
    (hY : ContDiff ℝ ∞ Y) :
    ℂ →L[ℝ] Lp (EuclideanSpace ℝ (Fin 3 × Fin 3)) 2
      (joinedAngularArea S • outerTransverseMeasure) :=
  (ContinuousMap.toLp 2 (joinedAngularArea S • outerTransverseMeasure) ℝ).comp
    (LinearMap.toContinuousLinearMap
      { toFun := fun u =>
          ⟨fun z : Transverse =>
              matchedTorusPair m z.1 1 u • outerRotationGradient S Y z.2,
            ((continuous_const.mul (continuous_const.mul (Complex.continuous_re.comp
              (((ballTimeCharacter m).continuous.comp continuous_fst).mul continuous_const)))).smul
              (((PiLp.continuous_toLp 2 (fun _ : Fin 3 × Fin 3 => ℝ)).comp
                (continuous_pi fun ij =>
                  ((contDiff_angular_derivative hY ij.1 ij.2).continuous.const_mul _).const_mul _)).comp
                (continuous_subtypeVal.comp continuous_snd)))⟩
        map_add' := fun u w => ContinuousMap.ext fun z => by
          change matchedTorusPair m z.1 1 (u + w) • outerRotationGradient S Y z.2 =
            matchedTorusPair m z.1 1 u • outerRotationGradient S Y z.2 +
              matchedTorusPair m z.1 1 w • outerRotationGradient S Y z.2
          rw [matchedTorusPair_add_amplitude, add_smul]
        map_smul' := fun r u => ContinuousMap.ext fun z => by
          change matchedTorusPair m z.1 1 (r • u) • outerRotationGradient S Y z.2 =
            r • (matchedTorusPair m z.1 1 u • outerRotationGradient S Y z.2)
          have he : matchedTorusPair m z.1 1 (r • u) = r * matchedTorusPair m z.1 1 u := by
            simp only [matchedTorusPair, one_mul, Complex.real_smul]
            rw [show ballTimeCharacter m z.1 * ((r : ℂ) * u) =
              (r : ℂ) * (ballTimeCharacter m z.1 * u) by ring,
              Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
            ring
          rw [he, mul_smul] })

/-- The (L^2) representative agrees with the pointwise normalized
rotation gradient of the matched real Fourier pair. -/
theorem joinedShellModalGradient_ae_eq (S : ℝ) (m : ℤ × ℤ) {Y : Space → ℝ}
    (hY : ContDiff ℝ ∞ Y) (u : ℂ) :
    joinedShellModalGradient S m hY u =ᵐ[joinedAngularArea S • outerTransverseMeasure]
      fun z => outerRotationGradient S (fun y => matchedTorusPair m z.1 (Y y) u) z.2 := by
  unfold joinedShellModalGradient
  refine (ContinuousMap.coeFn_toLp _ _).trans (Filter.Eventually.of_forall fun z => ?_)
  exact (outerRotationGradient_matchedTorusPair S m z.1 hY u z.2).symm

/-- The iterated shell (L^2) norm of the angular slots uses precisely the
same angular measure as the other physical shell slots. -/
theorem norm_joinedShellModalGradient_sum_toLp {ι : Type*} (s : Finset ι)
    {a b S : ℝ} {m : ι → ℤ × ℤ} {Y : ι → Space → ℝ} {u : ι → ℝ → ℂ}
    (hY : ∀ i, ContDiff ℝ ∞ (Y i)) (hu : ∀ i ∈ s, ContinuousOn (u i) (Icc a b)) :
    let F := fun x => ∑ i ∈ s, joinedShellModalGradient S (m i) (hY i) (u i x)
    ∃ hF : MemLp F 2 (shellIntervalMeasure a b),
      ‖hF.toLp F‖ = joinedShellL2Norm a b S
        (fun z => ‖outerRotationGradient S (joinedModalTrace s m Y u z.1 z.2.1) z.2.2‖) := by
  intro F
  let μ := shellIntervalMeasure a b
  let ν := joinedAngularArea S • outerTransverseMeasure
  let k := fun z : ℝ × Transverse =>
    outerRotationGradient S (joinedModalTrace s m Y u z.1 z.2.1) z.2.2
  have hF := joined_shell_memLp_of_continuousOn (F := F)
    (continuousOn_finsetSum s fun i hi => (joinedShellModalGradient S (m i) (hY i)).continuous
      |>.comp_continuousOn (hu i hi))
  refine ⟨hF, ?_⟩
  have hnorm (x : ℝ) : ‖F x‖ ^ 2 = ∫ z, ‖k (x, z)‖ ^ 2 ∂ν := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    have h₀ := Lp.coeFn_fun_finsetSum s (fun i => joinedShellModalGradient S (m i) (hY i) (u i x))
    have h₁ := (Filter.eventually_all_finset s).2 (fun i _ =>
      joinedShellModalGradient_ae_eq S (m i) (hY i) (u i x))
    filter_upwards [h₀, h₁] with z hz hzi
    have hz' : (F x : Transverse → EuclideanSpace ℝ (Fin 3 × Fin 3)) z = k (x, z) := by
      refine (hz.trans (Finset.sum_congr rfl hzi)).trans ?_
      exact (outerRotationGradient_finset_sum s S
        (fun i _ => (hY i).mul contDiff_const) z.2).symm
    rw [hz', real_inner_self_eq_norm_sq]
  have hkc : ContinuousOn k (Icc a b ×ˢ univ) := by
    apply (continuousOn_finsetSum s (fun i hi =>
      continuousOn_outerRotationGradient_matchedTorusPair_transverse (hu i hi) S _ (hY i))).congr
    intro z _
    exact outerRotationGradient_finset_sum s S (fun i _ => (hY i).mul contDiff_const) z.2.2
  have hk : Integrable (fun z => ‖k z‖ ^ 2) (μ.prod ν) :=
    joined_compact_strip_integrable _ (hkc.norm.pow 2)
  have hsq : ‖hF.toLp F‖ ^ 2 = ∫ z, ‖k z‖ ^ 2 ∂(μ.prod ν) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, integral_prod _ hk]
    apply integral_congr_ae
    filter_upwards [MemLp.coeFn_toLp hF] with x hx
    rw [hx, real_inner_self_eq_norm_sq, hnorm]
  change ‖hF.toLp F‖ = √(∫ z, ‖k z‖ ^ 2 ∂(μ.prod ν))
  rw [← hsq, Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)]

/-- The order-zero physical ball energy space, with the polar factors
included in the representative. -/
noncomputable abbrev JoinedPhysicalBallL2 (R S : ℝ) :=
  Lp (WithLp 2 (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3 × Fin 3))) 2
    ((volume.restrict (Ioc 0 R)).prod (joinedAngularArea S • outerTransverseMeasure))

/-- The scalar shell slots use a radial (L^2) space of transverse
(L^2) slices, so shell endpoint evaluation has its bounded trace. -/
noncomputable abbrev JoinedPhysicalShellScalarL2 (a b S : ℝ) :=
  Lp (Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure)) 2 (shellIntervalMeasure a b)

/-- The angular shell slot lives in the corresponding vector-valued
physical (L^2) space. -/
noncomputable abbrev JoinedPhysicalShellGradientL2 (a b S : ℝ) :=
  Lp (Lp (EuclideanSpace ℝ (Fin 3 × Fin 3)) 2 (joinedAngularArea S • outerTransverseMeasure))
    2 (shellIntervalMeasure a b)

/-- The square sum of the physical ball and shell energy slots. The shell
scalar entries are the value, radial derivative and time derivative. -/
noncomputable abbrev JoinedPhysicalModalL2 (R a b S : ℝ) :=
  WithLp 2 (JoinedPhysicalBallL2 R S ×
    WithLp 2 (PiLp 2 (fun _ : Fin 3 => JoinedPhysicalShellScalarL2 a b S) ×
      JoinedPhysicalShellGradientL2 a b S))

/-- The homogeneous exterior trace on the physical ball and shell energy
product, using the value and radial derivative slots on the shell. -/
noncomputable def joinedPhysicalModalTrace {R a b S : ℝ} (hab : a < b) :
    JoinedPhysicalModalL2 R a b S →L[ℝ] Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure) :=
  let p := (WithLp.fstL 2 ℝ _ _).comp (WithLp.sndL 2 ℝ _ _)
  (shellLeftTrace hab).comp
    (((PiLp.proj (𝕜 := ℝ) 2 _ (0 : Fin 3)).comp p).prod
      ((PiLp.proj (𝕜 := ℝ) 2 _ (1 : Fin 3)).comp p))

/-- The finite modal fields have actual physical (L^2) representatives
in every first-order slot. The norm of the Hilbert product is bounded by
the sum of the physical norms, and its exterior trace is zero. -/
theorem exists_joinedPhysicalModalL2Data {ι : Type*} (s : Finset ι)
    {ε α a R K S : ℝ} {v : ℝ → ℝ} {c : OuterCoefficients}
    {m : ι → ℤ × ℤ} {Ω : ℝ × ℝ} {l : ι → ℕ} {Y : ι → Space → ℝ}
    {h g : ι → ℝ → ℂ}
    (f : ∀ i, PhysicalJoinedDirichletMode ε α a R K S v c (m i) Ω (l i) (Y i) (h i) (g i))
    (hR : 0 < R) (hY : ∀ i, ContDiff ℝ ∞ (Y i)) (ha : a < c.xc)
    (hPc : ContinuousOn c.P (Icc a c.xc))
    (hP : ∀ x ∈ Icc a c.xc, DifferentiableAt ℝ c.P x ∧ c.P x ≠ 0) :
    let P := fun i (x : ℝ) => (x : ℂ) ^ l i * (f i).ballAmplitude x
    let J := fun i (x : ℝ) => (l i : ℂ) * (x : ℂ) ^ (l i - 1) * (f i).ballAmplitude x +
      (x : ℂ) ^ l i * (f i).ballSlope x
    let V := fun i x => Complex.I * (matchedBallFrequency (m i) Ω ε : ℂ) * P i x
    let X := fun i => (f i).shellAmplitude
    let U := fun i x => (f i).shellFlux x / (c.P x : ℂ)
    let W := fun i x => Complex.I * ((ε * matchedBallFrequency (m i) Ω ε : ℝ) : ℂ) * X i x
    let M := fun i => joinedShellModalSlice S (m i) (hY i).continuous
    let T := fun A x => ∑ i ∈ s, M i (A i x)
    let G := fun x => ∑ i ∈ s, joinedShellModalGradient S (m i) (hY i) (X i x)
    let F := joinedBallModalEnergyVector s S m Y P J V
    let μ := (volume.restrict (Ioc 0 R)).prod (joinedAngularArea S • outerTransverseMeasure)
    let τ := shellIntervalMeasure a c.xc
    ∃ (hF : MemLp F 2 μ) (hX : MemLp (T X) 2 τ) (hU : MemLp (T U) 2 τ)
      (hW : MemLp (T W) 2 τ) (hG : MemLp G 2 τ),
      let E : JoinedPhysicalModalL2 R a c.xc S :=
        WithLp.toLp 2 (hF.toLp F, WithLp.toLp 2
          (!₂[hX.toLp (T X), hU.toLp (T U), hW.toLp (T W)], hG.toLp G))
      joinedPhysicalModalTrace (R := R) (S := S) ha E = 0 ∧
      ‖E‖ ≤ √(∫ z, joinedBallModalEnergyDensity s m Y P J V z / S ^ 2 ∂μ) +
        (joinedShellL2Norm a c.xc S (fun z => joinedModalTrace s m Y X z.1 z.2.1 z.2.2) +
          joinedShellL2Norm a c.xc S (fun z => joinedModalTrace s m Y U z.1 z.2.1 z.2.2) +
          joinedShellL2Norm a c.xc S (fun z => joinedModalTrace s m Y W z.1 z.2.1 z.2.2) +
          joinedShellL2Norm a c.xc S (fun z =>
            ‖outerRotationGradient S (joinedModalTrace s m Y X z.1 z.2.1) z.2.2‖)) := by
  intro P J V X U W M T G F μ τ
  have hsub : Icc 0 R ⊆ Icc (-R) R := fun _ hx => ⟨(neg_nonpos.mpr hR.le).trans hx.1, hx.2⟩
  have hpos (i : ι) : ContinuousOn (f i).ballAmplitude (Icc 0 R) :=
    (HasDerivWithinAt.continuousOn (f i).regular.hasDerivWithinAt_position).mono hsub
  have hvel (i : ι) : ContinuousOn (f i).ballSlope (Icc 0 R) :=
    (f i).regular.continuous_velocity.mono hsub
  have hP' (i : ι) (_ : i ∈ s) : ContinuousOn (P i) (Icc 0 R) :=
    (Complex.continuous_ofReal.pow _).continuousOn.mul (hpos i)
  have hJ' (i : ι) (_ : i ∈ s) : ContinuousOn (J i) (Icc 0 R) :=
    (((Complex.continuous_ofReal.pow _).const_mul _).continuousOn.mul (hpos i)).add
      ((Complex.continuous_ofReal.pow _).continuousOn.mul (hvel i))
  have hX' (i : ι) (_ : i ∈ s) : ContinuousOn (X i) (Icc a c.xc) :=
    (f i).smoothShell.continuousOn
  have hU' (i : ι) (_ : i ∈ s) : ContinuousOn (U i) (Icc a c.xc) :=
    (f i).smoothFlux.continuousOn.div (Complex.continuous_ofReal.comp_continuousOn hPc)
      (fun x hx => Complex.ofReal_ne_zero.mpr (hP x hx).2)
  obtain ⟨hF, hFn⟩ := norm_joinedBallModalEnergyVector_toLp (S := S) (m := m) s
    (fun i _ => hY i) hP' hJ' (V := V) (fun i hi => (hP' i hi).const_mul _)
  obtain ⟨hX, hXn⟩ := norm_joinedShellModalSlice_sum_toLp (S := S) (m := m) s
    (fun i => (hY i).continuous) hX'
  obtain ⟨hU, hUn⟩ := norm_joinedShellModalSlice_sum_toLp (S := S) (m := m) s
    (fun i => (hY i).continuous) hU'
  obtain ⟨hW, hWn⟩ := norm_joinedShellModalSlice_sum_toLp (S := S) (m := m) s
    (fun i => (hY i).continuous) (u := W) (fun i hi => (hX' i hi).const_mul _)
  obtain ⟨hG, hGn⟩ := norm_joinedShellModalGradient_sum_toLp (S := S) (m := m) s hY hX'
  refine ⟨hF, hX, hU, hW, hG, ?_, ?_⟩
  · obtain ⟨_, _, ht⟩ := shellLeftTrace_joinedPhysicalModal_sum (S := S) s f
      (fun i => (hY i).continuous) ha hP
    exact ht
  · let E : JoinedPhysicalModalL2 R a c.xc S :=
      WithLp.toLp 2 (hF.toLp F, WithLp.toLp 2
        (!₂[hX.toLp (T X), hU.toLp (T U), hW.toLp (T W)], hG.toLp G))
    change ‖E‖ ≤ _
    rw [← hFn, ← hXn, ← hUn, ← hWn, ← hGn]
    have he : ‖E‖ ^ 2 = ‖hF.toLp F‖ ^ 2 + ‖hX.toLp (T X)‖ ^ 2 +
        ‖hU.toLp (T U)‖ ^ 2 + ‖hW.toLp (T W)‖ ^ 2 + ‖hG.toLp G‖ ^ 2 := by
      dsimp only [E]
      rw [WithLp.prod_norm_sq_eq_of_L2]
      change _ + ‖(WithLp.toLp 2 (!₂[hX.toLp (T X), hU.toLp (T U), hW.toLp (T W)], hG.toLp G) :
        WithLp 2 (PiLp 2 (fun _ : Fin 3 => JoinedPhysicalShellScalarL2 a c.xc S) ×
          JoinedPhysicalShellGradientL2 a c.xc S))‖ ^ 2 = _
      rw [WithLp.prod_norm_sq_eq_of_L2]
      simp only [WithLp.toLp_fst, WithLp.toLp_snd, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
      ring
    nlinarith [norm_nonneg E, norm_nonneg (hF.toLp F), norm_nonneg (hX.toLp (T X)),
      norm_nonneg (hU.toLp (T U)), norm_nonneg (hW.toLp (T W)), norm_nonneg (hG.toLp G)]

private theorem continuous_joinedModalTrace_subtype {ι : Type*} (s : Finset ι) {a b : ℝ}
    {m : ι → ℤ × ℤ} {Y : ι → Space → ℝ} {u : ι → ℝ → ℂ}
    (hY : ∀ i ∈ s, Continuous (Y i)) (hu : ∀ i ∈ s, ContinuousOn (u i) (Icc a b)) :
    Continuous (fun z : (Icc a b × OuterTorus) × UnitSphere =>
      joinedModalTrace s m Y u z.1.1 z.1.2 z.2) := by
  let e := fun z : (Icc a b × OuterTorus) × UnitSphere => ((z.1.1 : ℝ), z.1.2, z.2)
  have he : Continuous e :=
    (continuous_subtypeVal.comp (continuous_fst.comp continuous_fst)).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  exact continuousOn_univ.mp
    ((continuousOn_joinedModalTrace s (m := m) hY hu).comp he.continuousOn
      (fun z _ => ⟨z.1.1.property, mem_univ _⟩))

/-- The finite modal source as an element of the unweighted physical
(L^2) source space. The given ball amplitudes include the principal
coefficient and the power of the physical radius. -/
noncomputable def joinedPhysicalModalSource {ι : Type*} (s : Finset ι) {R a b : ℝ} (S : ℝ)
    (m : ι → ℤ × ℤ) (Y : ι → Space → ℝ) (u g : ι → ℝ → ℂ)
    (hY : ∀ i ∈ s, Continuous (Y i))
    (hu : ∀ i ∈ s, ContinuousOn (u i) (Icc 0 R))
    (hg : ∀ i ∈ s, ContinuousOn (g i) (Icc a b)) :
    JoinedL2Source R a b S 1 1 :=
  WithLp.toLp 1
    (ContinuousMap.toLp 2 (ballForcingMeasure R 1) ℝ
      ⟨fun z => joinedModalTrace s m Y u z.1.1 z.1.2 z.2, continuous_joinedModalTrace_subtype s hY hu⟩,
    ContinuousMap.toLp 2 (shellForcingMeasure a b S 1) ℝ
      ⟨fun z => joinedModalTrace s m Y g z.1.1 z.1.2 z.2, continuous_joinedModalTrace_subtype s hY hg⟩)

/-- The classical physical source norm is exactly the sum of the two
unweighted square-root integrals. -/
theorem norm_joinedPhysicalModalSource {ι : Type*} (s : Finset ι) {R a b : ℝ} (S : ℝ)
    (m : ι → ℤ × ℤ) (Y : ι → Space → ℝ) (u g : ι → ℝ → ℂ)
    (hY : ∀ i ∈ s, Continuous (Y i))
    (hu : ∀ i ∈ s, ContinuousOn (u i) (Icc 0 R))
    (hg : ∀ i ∈ s, ContinuousOn (g i) (Icc a b)) :
    ‖joinedPhysicalModalSource s S m Y u g hY hu hg‖ =
      √(∫ z, joinedModalTrace s m Y u z.1.1 z.1.2 z.2 ^ 2
        ∂ballForcingMeasure R 1) +
      √(∫ z, joinedModalTrace s m Y g z.1.1 z.1.2 z.2 ^ 2
        ∂shellForcingMeasure a b S 1) := by
  unfold joinedPhysicalModalSource
  rw [WithLp.prod_norm_eq_of_L1]
  exact congrArg₂ (· + ·)
    (joined_norm_toLp_eq_sqrt_integral_sq (ContinuousMap.memLp (p := 2) (ballForcingMeasure R 1) ℝ
      ⟨_, continuous_joinedModalTrace_subtype s hY hu⟩))
    (joined_norm_toLp_eq_sqrt_integral_sq (ContinuousMap.memLp (p := 2) (shellForcingMeasure a b S 1) ℝ
      ⟨_, continuous_joinedModalTrace_subtype s hY hg⟩))

/-- The finite physical source of the two separated shooting families
is exactly their joint representative in the unweighted dense source core. -/
theorem joinedPhysicalModalSource_separated {R a b S : ℝ} {A : ℝ → ℂ}
    (hA : ContinuousOn A (Icc 0 R))
    (cb : BallForcingMode R →₀ ℂ) (cx : ShellForcingMode a b →₀ ℂ) :
    let ι := ↑cb.support ⊕ ↑cx.support
    let m : ι → ℤ × ℤ := Sum.elim (fun j => j.val.frequency) (fun j => j.val.frequency)
    let Y : ι → Space → ℝ := Sum.elim (fun j => j.val.harmonic) (fun j => j.val.harmonic)
    let u : ι → ℝ → ℂ := Sum.elim
      (fun j r => A r * (r : ℂ) ^ j.val.degree * ((cb j.val / 2) * j.val.divided r)) (fun _ => 0)
    let g : ι → ℝ → ℂ := Sum.elim (fun _ => 0)
      (fun j x => (cx j.val / 2) * j.val.radial x)
    ∃ (hY : ∀ i ∈ (Finset.univ : Finset ι), Continuous (Y i))
      (hu : ∀ i ∈ (Finset.univ : Finset ι), ContinuousOn (u i) (Icc 0 R))
      (hg : ∀ i ∈ (Finset.univ : Finset ι), ContinuousOn (g i) (Icc a b)),
      joinedPhysicalModalSource Finset.univ S m Y u g hY hu hg = joinedSeparatedSource 1 1 hA cb cx := by
  intro ι m Y u g
  have hY (i : ι) (_ : i ∈ Finset.univ) : Continuous (Y i) := by
    cases i with
    | inl j => exact j.val.isSolidHarmonic.contDiff.continuous
    | inr j => exact j.val.isSolidHarmonic.contDiff.continuous
  have hu (i : ι) (_ : i ∈ Finset.univ) : ContinuousOn (u i) (Icc 0 R) := by
    cases i with
    | inl j =>
      have hj : ContinuousOn j.val.divided (Icc 0 R) := j.val.smooth_divided.continuousOn.mono
        (fun _ hx => ⟨(neg_nonpos.mpr (hx.1.trans hx.2)).trans hx.1, hx.2⟩)
      exact (hA.mul (Complex.continuous_ofReal.pow _).continuousOn).mul (hj.const_mul _)
    | inr j => exact continuousOn_const
  have hg (i : ι) (_ : i ∈ Finset.univ) : ContinuousOn (g i) (Icc a b) := by
    cases i with
    | inl j => exact continuousOn_const
    | inr j => exact (j.val.smooth_radial.continuous.const_mul _).continuousOn
  refine ⟨hY, hu, hg, ?_⟩
  unfold joinedPhysicalModalSource joinedSeparatedSource
  apply congrArg (WithLp.toLp 1)
  refine Prod.ext (congrArg (ContinuousMap.toLp 2 (ballForcingMeasure R 1) ℝ) ?_)
    (congrArg (ContinuousMap.toLp 2 (shellForcingMeasure a b S 1) ℝ) ?_)
  · ext z
    change joinedModalTrace Finset.univ m Y u z.1.1 z.1.2 z.2 = ballForcingSum hA cb z
    rw [ballForcingSum_eq_sum_matchedTorusPair, joinedModalTrace]
    change (∑ i : ↑cb.support ⊕ ↑cx.support,
      matchedTorusPair (m i) z.1.2 (Y i z.2) (u i z.1.1)) = _
    rw [Fintype.sum_sum_type]
    simp only [m, Y, u, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, matchedTorusPair, mul_zero,
      Complex.zero_re, Finset.sum_const_zero, add_zero]
    rw [Finset.univ_eq_attach]
    exact Finset.sum_attach cb.support (fun j =>
      j.harmonic (z.2 : Space) * (2 * (ballTimeCharacter j.frequency z.1.2 *
          (A z.1.1 * (z.1.1 : ℂ) ^ j.degree * ((cb j / 2) * j.divided z.1.1))).re))
  · ext z
    change joinedModalTrace Finset.univ m Y g z.1.1 z.1.2 z.2 = shellForcingSum cx z
    rw [shellForcingSum_eq_sum_matchedTorusPair, joinedModalTrace]
    change (∑ i : ↑cb.support ⊕ ↑cx.support,
      matchedTorusPair (m i) z.1.2 (Y i z.2) (g i z.1.1)) = _
    rw [Fintype.sum_sum_type]
    simp only [m, Y, g, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, matchedTorusPair, mul_zero,
      Complex.zero_re, Finset.sum_const_zero, zero_add]
    rw [Finset.univ_eq_attach]
    exact Finset.sum_attach cx.support (fun j =>
      j.harmonic (z.2 : Space) * (2 * (ballTimeCharacter j.frequency z.1.2 *
        ((cx j / 2) * j.radial z.1.1)).re))

section PhysicalShooting

variable {ε ℓ α a rc T L : ℝ} {v ξ d H : ℝ → ℝ}

local notation "c" => radialOuterCoefficients ε ℓ α v
local notation "R" => ξ rc
local notation "K" => radialCut ε
local notation "A" => (fun y => radialA α (v y))
local notation "Rstar" => radialOuterRadius ε ℓ α
local notation "κ" => radialKappa α (ε ^ 2 * ℓ)
local notation "χ" => (fun y => (κ y - 1) / ε)

/-- The dense separated sources are the actual unweighted sources of the
finite regular Dirichlet shoots. Their ball and shell families are combined
using the disjoint union of the two finite supports. -/
theorem exists_physical_joined_separated_modal_core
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
    let ι := ↑cb.support ⊕ ↑cx.support
    let m : ι → ℤ × ℤ := Sum.elim (fun j => j.val.frequency) (fun j => j.val.frequency)
    let l : ι → ℕ := Sum.elim (fun j => j.val.degree) (fun j => j.val.degree)
    let Y : ι → Space → ℝ := Sum.elim (fun j => j.val.harmonic) (fun j => j.val.harmonic)
    let h : ι → ℝ → ℂ := Sum.elim (fun j r => (cb j.val / 2) * j.val.divided r) (fun _ => 0)
    let g : ι → ℝ → ℂ := Sum.elim (fun _ => 0) (fun j x => (cx j.val / 2) * j.val.radial x)
    let u := fun i r => (A r : ℂ) * (r : ℂ) ^ l i * h i r
    Nonempty (∀ i, PhysicalJoinedDirichletMode ε α a R K Rstar v c (m i) Ω (l i) (Y i) (h i) (g i)) ∧
    (∀ i, IsSolidHarmonic (l i) (Y i)) ∧
    (∀ i, ContDiffOn ℝ ∞ (h i) (Icc (-R) R) ∧ Function.Even (h i)) ∧
    ∃ (hApol : ContinuousOn (fun r => (A r : ℂ)) (Icc 0 R))
      (hY : ∀ i ∈ (Finset.univ : Finset ι), Continuous (Y i))
      (hu : ∀ i ∈ (Finset.univ : Finset ι), ContinuousOn (u i) (Icc 0 R))
      (hg : ∀ i ∈ (Finset.univ : Finset ι), ContinuousOn (g i) (Icc a (c).xc)),
      joinedPhysicalModalSource Finset.univ Rstar m Y u g hY hu hg =
        joinedSeparatedSource 1 1 hApol cb cx := by
  intro ι m l Y h g u
  obtain ⟨⟨ub⟩, ⟨ux⟩⟩ := exists_physical_joined_separated_modes Ω cb cx
    hε hℓ hα hα₁ hscale hK hξ₁ hξc hc hL hv ho hvp hξ hξ₀ hξpos
    hξL hden hA hdenClock hclock hode ha hcoeff hd₀ hH₀ hd hH houter homap
  refine ⟨⟨fun i => match i with | .inl j => ub j | .inr j => ux j⟩, ?_, ?_, ?_⟩
  · intro i
    cases i with
    | inl j => exact j.val.isSolidHarmonic
    | inr j => exact j.val.isSolidHarmonic
  · intro i
    cases i with
    | inl j =>
      exact ⟨contDiffOn_const.mul j.val.smooth_divided,
        fun r => congrArg ((cb j.val / 2) * ·) (j.val.even_divided r)⟩
    | inr j => exact ⟨contDiffOn_const, fun _ => rfl⟩
  · have hRL : R ≤ L := (hξL ⟨hc.1.le, le_rfl⟩).2.le
    have hApol := (contDiffOn_ballForcing_radialA (α := α) hv
      (fun x hx => hden x (Icc_subset_Icc (neg_le_neg hRL) hRL hx))).continuousOn
    obtain ⟨hY, hu, hg, hEq⟩ := joinedPhysicalModalSource_separated (S := Rstar) hApol cb cx
    have hu' (i : ι) (hi : i ∈ Finset.univ) : ContinuousOn (u i) (Icc 0 R) := by
      cases i with
      | inl j => exact hu (.inl j) hi
      | inr j => simpa only [u, h, Sum.elim_inr, Pi.zero_apply, mul_zero] using
          (continuousOn_const : ContinuousOn (fun _ : ℝ => (0 : ℂ)) (Icc 0 R))
    refine ⟨hApol, hY, hu', hg, ?_⟩
    rw [← hEq]
    unfold joinedPhysicalModalSource
    apply congrArg (WithLp.toLp 1)
    refine Prod.ext (congrArg (ContinuousMap.toLp 2 (ballForcingMeasure R 1) ℝ) ?_) rfl
    ext z
    apply Finset.sum_congr rfl
    intro i _
    cases i with
    | inl j => rfl
    | inr j => simp [u, h, matchedTorusPair]

end PhysicalShooting

/-- In physical coordinates the finite matched solution is controlled by the
unweighted polar ball and shell source norms. The ball integral uses the
hyperbolic polar volume and the shell integral uses the area at its physical
radius. The corresponding Hilbert-space realization has the same bound
and has zero exterior trace. -/
theorem physicalJoinedModal_energy_le {ι : Type*} :
    ∃ D : ℝ, 0 ≤ D ∧
    ∀ (s : Finset ι)
    {α a R Rstar rc T : ℝ} {v ξ q : ℝ → ℝ} {c : OuterCoefficients}
    {m : ι → ℤ × ℤ} {Ω : ℝ × ℝ} {l : ι → ℕ} {Y : ι → Space → ℝ} {h g : ι → ℝ → ℂ}
    (f : ∀ i, PhysicalJoinedDirichletMode c.eps α a R c.K Rstar v c (m i) Ω (l i) (Y i) (h i) (g i))
    (_hε : 0 < c.eps) (hY : ∀ i, IsSolidHarmonic (l i) (Y i))
    (_hh : ∀ i, ContDiffOn ℝ ∞ (h i) (Icc (-R) R))
    (_hα : 0 < α) (_hR : 0 < R) (_hc : rc ∈ Ioo 0 T)
    (_hv : ContDiff ℝ ∞ v) (_ho : Function.Odd v)
    (_hξ : ContDiff ℝ ∞ ξ) (_hξ₀ : ξ 0 = 0) (_hξc : ξ rc = R)
    (_hξpos : MapsTo ξ (Ioo 0 T) (Ioi 0)) (_hmono : StrictMonoOn ξ (Icc 0 rc))
    (_hmap : MapsTo ξ (Icc 0 rc) (Icc (-R) R))
    (_hden : ∀ x ∈ Icc (-R) R, 1 - v x ^ 2 ≠ 0)
    (_hA : ∀ x ∈ Icc (-R) R, radialA α (v x) ≠ 0)
    (_hdenClock : ∀ r ∈ Icc 0 T, 1 - v (ξ r) ^ 2 ≠ 0)
    (_hclock : ∀ r ∈ Ioo 0 T, HasDerivAt ξ (radialA α (v (ξ r))) r)
    (_hode : ∀ r ∈ Ioo 0 T, radialA α (v (ξ r)) * deriv v (ξ r) =
      2 * (1 - α) - 2 * v (ξ r) * Real.coth (ξ r))
    (_hqs : ContDiff ℝ ∞ q)
    (_hq : ∀ u ∈ Ioc 0 rc,
      q u = (1 - radialA α (v (ξ u))) * Real.coth (ξ u) +
        radialA α (v (ξ u)) - radialConjugationB α)
    (ha : a < c.xc)
    (_hP₀ : ∀ x ∈ Icc a c.xc, c.P x ≠ 0)
    (_hPs : ∀ x ∈ Icc a c.xc, ContDiffAt ℝ 1 c.P x)
    (_hbs : ∀ x ∈ Icc a c.xc, ContDiffAt ℝ 1 c.b x)
    (_hcs : ∀ x ∈ Icc a c.xc, ContDiffAt ℝ 1 c.q x)
    (_hgS : ∀ i, ContinuousOn (g i) (Icc a c.xc))
    (_hPclock : c.P c.xc = c.K * radialA α (v R))
    (_hRstar : 0 < Rstar)
    (_ystar : UnitSphere) {gap c₀ a₀ Cρ Lψ : ℝ} {ψ γ₀ : ℝ → ℝ}
    (_hψs : ContDiff ℝ ∞ ψ) (_hγs : ContDiff ℝ ∞ γ₀),
    let ε := c.eps
    let A := fun r => radialA α (v (ξ r))
    let b := localizedBallCoefficients α ξ A
    let Ωb := ballPhysicalTorusVelocity Ω ε
    let _Ωx := ε • Ωb
    let ν := fun i => matchedBallFrequency (m i) Ω ε
    let d := joinedRegularAmplitude rc ξ q
    c.eps ≤ 1 / 2 → 4 ≤ Real.log c.eps⁻¹ →
    c.lam = c.eps ^ (3 / 64 : ℝ) → c.K = c.eps ^ (-1 / 32 : ℝ) →
    c.lam * c.K ≤ 1 / 250 → c.xc - a ≤ 4 * c.K / c.eps →
    (9 / 10 ≤ c.k ∧ c.k ≤ 11 / 10) → (9 / 10 ≤ c.B ∧ c.B ≤ 11 / 10) →
    (∀ x ∈ Icc a c.xc, 9 / 10 ≤ c.b x ∧ c.b x ≤ 11 / 10) →
    (∀ x ∈ Icc a c.xc, 0 ≤ c.P x ∧ c.P x ≤ c.K / 10) →
    (∀ x ∈ Icc a c.xc, |deriv c.P x| ≤ c.eps / 10) →
    (∀ x ∈ Icc a c.xc, |deriv c.b x| ≤ c.eps * c.lam / 10) →
    0 < gap → gap ≤ c.eps * c.lam / (20 * c.K) →
    (∀ x ∈ Icc a c.xc,
      |deriv c.q x| / 2 + c.eps * c.lam * |c.q x| + c.eps * c.lam * gap / 6 ≤
        c.eps ^ 3 / (160 * c.K ^ 2)) →
    b.s = c.k → b.B = c.B →
    (b.C rc * Rstar ^ 2 * c.eps ^ 2 / c.P c.xc = c.b c.xc) →
    (c.q c.xc = c.eps ^ 2 * b.Q rc / (4 * c.P c.xc)) →
    α ≤ ε ^ 5 / 100 → 0 < c₀ → c₀ * ε ^ 2 ≤ c.P c.xc →
    2 ≤ ξ rc →
    (∀ r, HasDerivAt ξ (A r) r) → (∀ r, 0 < A r) →
    (∀ r ∈ Ioc 0 rc, A r ≤ 1 ∧ deriv A r ≤ 0 ∧ |deriv A r| ≤ Lψ) →
    (∀ r ∈ Ioc 0 rc, ξ r ≤ 1 / 2 → 1 / 2 ≤ A r) →
    0 < a₀ → (∀ r ∈ Ioc 0 rc, a₀ * ε ^ 2 ≤ A r) →
    Monotone ψ → (∀ x, ψ x ∈ Icc (0 : ℝ) 1) →
    (∀ x ≤ 1, ψ x = 0) → (∀ x ≥ 2, ψ x = 1) →
    1 ≤ Lψ → (∀ x, |deriv ψ x| ≤ Lψ) →
    (∀ x, |deriv (deriv ψ) x| ≤ Lψ) →
    Antitone γ₀ → γ₀ 0 = 2 * b.B →
    (∀ x, 1 / 2 ≤ ξ x → γ₀ x = (2 - ε ^ 3) * A x + ε ^ 5) →
    (∀ r ∈ Ioc 0 rc, -2 * Real.log ε⁻¹ ^ 2 ≤ r - rc →
      1 ≤ ξ r ∧ ξ rc - ξ r ≤ 1 ∧
      -3 ≤ deriv A r / A r - 2 * A r * (Real.cosh (ξ r) / Real.sinh (ξ r)) ∧
      2 * A r * (Real.cosh (ξ r) / Real.sinh (ξ r)) ≤ 3) →
    0 < Cρ →
    (∀ r ∈ Ioc 0 rc,
      let W := Rstar ^ 2 * radialWeight (ε ^ (3 / 64 : ℝ) * ε ^ 2 / 2) rc
        (fun _ => 0) γ₀ r * d r ^ 2 / Real.sinh (ξ r) ^ 2
      |v (ξ r)| ≤ 1 ∧ 1 ≤ Cρ / (c.lam * c.K) * W ∧ W ≤ Cρ * (c.lam * c.K)) →
    4 * (24 * Real.exp 1) ^ 2 * ε ^ 2 ≤ 1 / 32 →
    (24 * Real.exp 1) * (2 * c₀)⁻¹ * ε ^ 2 ≤ 1 / 5 →
    D * (2 * c₀)⁻¹ * ε ≤ 1 / 20 →
    let P := fun i (x : ℝ) => (x : ℂ) ^ l i * (f i).ballAmplitude x
    let J := fun i (x : ℝ) => (l i : ℂ) * (x : ℂ) ^ (l i - 1) * (f i).ballAmplitude x +
      (x : ℂ) ^ l i * (f i).ballSlope x
    let V := fun i x => Complex.I * (ν i : ℂ) * P i x
    let X := fun i => (f i).shellAmplitude
    let U := fun i x => (f i).shellFlux x / (c.P x : ℂ)
    let W := fun i x => Complex.I * ((ε * ν i : ℝ) : ℂ) * X i x
    let Tm := joinedModalTrace s m Y
    let μ := (volume.restrict (Ioc 0 R)).prod (joinedAngularArea Rstar • outerTransverseMeasure)
    let ballSize := √(∫ z, joinedBallModalEnergyDensity s m Y P J V z / Rstar ^ 2 ∂μ)
    let shellSize := joinedShellL2Norm a c.xc Rstar (fun z => Tm X z.1 z.2.1 z.2.2) +
      joinedShellL2Norm a c.xc Rstar (fun z => Tm U z.1 z.2.1 z.2.2) +
      joinedShellL2Norm a c.xc Rstar (fun z => Tm W z.1 z.2.1 z.2.2) +
      joinedShellL2Norm a c.xc Rstar (fun z => ‖outerRotationGradient Rstar (Tm X z.1 z.2.1) z.2.2‖)
    let ballSource := √(∫ z, Tm (fun i x => (radialA α (v x) : ℂ) * (x : ℂ) ^ l i * h i x)
      z.1.1 z.1.2 z.2 ^ 2 ∂ballForcingMeasure R (1 : C(BallForcingDomain R, ℝ)))
    let shellSource := √(∫ z, Tm g z.1.1 z.1.2 z.2 ^ 2
      ∂shellForcingMeasure a c.xc Rstar (1 : C(UnitSphere, ℝ)))
    let C := 32 + Real.exp 2 + a₀⁻¹ + Cρ
    let L := 32 * Cρ * √3 * (9 * (2 * c₀)⁻¹ + 1) * C ^ 3
    let sourceBound :=
      (64 * C ^ 3 + 14) * (8 * (L + 2)) * ε ^ (-51 : ℝ) * (ballSource + shellSource)
    let M := fun i => joinedShellModalSlice Rstar (m i) (hY i).contDiff.continuous
    let shell := fun A x => ∑ i ∈ s, M i (A i x)
    let G := fun x => ∑ i ∈ s, joinedShellModalGradient Rstar (m i) (hY i).contDiff (X i x)
    let F := joinedBallModalEnergyVector s Rstar m Y P J V
    let τ := shellIntervalMeasure a c.xc
    ballSize + shellSize ≤ sourceBound ∧
      ∃ (hF : MemLp F 2 μ) (hX : MemLp (shell X) 2 τ) (hU : MemLp (shell U) 2 τ)
        (hW : MemLp (shell W) 2 τ) (hG : MemLp G 2 τ),
        let E : JoinedPhysicalModalL2 R a c.xc Rstar :=
          WithLp.toLp 2 (hF.toLp F, WithLp.toLp 2
            (!₂[hX.toLp (shell X), hU.toLp (shell U), hW.toLp (shell W)], hG.toLp G))
        joinedPhysicalModalTrace (R := R) (S := Rstar) ha E = 0 ∧ ‖E‖ ≤ sourceBound := by
  obtain ⟨D, hD, hEstimate⟩ := exists_physicalJoinedMultiplierFields_finset_energy_le (ι := ι)
  refine ⟨D, hD, ?_⟩
  rintro s α a R Rstar rc T v ξ q c m Ω l Y h g f hε hY hh hα hR hc hv ho hξ hξ₀ hξc hξpos
    hmono hmap hden hA hdenClock hclock hode hqs hq ha hP₀ hPs hbs hcs hgS hPclock hRstar
    ystar gap c₀ a₀ Cρ Lψ ψ γ₀ hψs hγs ε A b Ωb Ωx ν d
    hε₂ hlog hlam hK hsmall hlength hk hBmatch hbb hPP hP' hb' hgap hgap' hqbulk
    hsk hBc hCb hQc hαsmall hc₀ hPc hξtwo hclockAll hApos hAb hcenter ha₀ hAlow
    hψmono hψrange hψzero hψone hLψ hψL hψ₂L hγmono hγzero hγtail hstrip hCρ hweight
    hsmallPot hsmallZ hsmallD P J V X U W Tm μ ballSize shellSize ballSource shellSource C L sourceBound M TmShell G F τ
  obtain ⟨B, D₁, X₁, U₁, hB, hD₁, hX, hU, _, hbEq, hxEq, _, hbound⟩ :=
    hEstimate s f hε hY hh hα hR hc hv ho hξ hξ₀ hξc hξpos hmono hmap hden hA
      hdenClock hclock hode hqs hq ha hP₀ hPs hbs hcs hgS hPclock hRstar
      ystar hψs hγs hε₂ hlog hlam hK hsmall hlength hk hBmatch hbb hPP hP' hb' hgap hgap'
      hqbulk hsk hBc hCb hQc hαsmall hc₀ hPc hξtwo hclockAll hApos hAb hcenter ha₀ hAlow
      hψmono hψrange hψzero hψone hLψ hψL hψ₂L hγmono hγzero hγtail hstrip hCρ hweight
      hsmallPot hsmallZ hsmallD
  let j := fun z : Transverse => ballOrbitFields Ωb (Tm B) (Tm D₁)
    (Tm (fun i r => Complex.I * (ν i : ℂ) * B i r)) z.1 z.2
  let k := fun z : Transverse => outerOrbitFields Rstar Ωx (Tm X₁) (Tm U₁)
    (Tm (fun i x => Complex.I * ((ε * ν i : ℝ) : ℂ) * X₁ i x)) z.1 z.2
  let μb := (volume.restrict (Ioc 0 rc)).prod (joinedAngularArea Rstar • outerTransverseMeasure)
  let base := fun z : ℝ × Transverse => ballPhysicalDensity Rstar 1 (ξ z.1) (A z.1)
  let e := fun z : ℝ × Transverse =>
    let u := (j z.2).F z.1 0 / d z.1
    let Dt := (j z.2).V z.1 0 / d z.1
    let fξ := ((j z.2).U z.1 0 / d z.1 - (b.s - b.s ^ 2 * v (ξ z.1)) * Dt -
      (Real.coth (ξ z.1) - b.B) * u) / A z.1
    let G := ‖(j z.2).G z.1 0‖ / (|d z.1| * Real.sinh (ξ z.1))
    fξ ^ 2 + Dt ^ 2 + u ^ 2 + G ^ 2
  let Sb := fun z : ℝ × Transverse => b.operator (j z.2) z.1 0 / (d z.1 * A z.1)
  let Sx := fun z : ℝ × Transverse => c.operator (k z.2) z.1 0
  have hbound' : √(∫ z, base z * e z ∂μb) +
      (joinedShellL2Norm a c.xc Rstar (fun z => (k z.2).F z.1 0) +
        joinedShellL2Norm a c.xc Rstar (fun z => (k z.2).U z.1 0) +
        joinedShellL2Norm a c.xc Rstar (fun z => (k z.2).V z.1 0) +
        joinedShellL2Norm a c.xc Rstar (fun z => ‖(k z.2).G z.1 0‖)) ≤
      (64 * C ^ 3 + 14) * (8 * (L + 2)) * ε ^ (-51 : ℝ) *
        (√(∫ z, base z * Sb z ^ 2 ∂μb) + joinedShellL2Norm a c.xc Rstar Sx) := hbound
  have hmap' : MapsTo ξ (Icc 0 rc) (Icc 0 R) := by
    intro r hr
    rw [← hξ₀, ← hξc]
    exact ⟨hmono.monotoneOn ⟨le_rfl, hc.1.le⟩ hr hr.1,
      hmono.monotoneOn hr ⟨hc.1.le, le_rfl⟩ hr.2⟩
  have hpos (r : ℝ) (hr : r ∈ Ioc 0 rc) : 0 < ξ r :=
    hξpos ⟨hr.1, hr.2.trans_lt hc.2⟩
  have hAs : ContinuousOn A (Icc 0 rc) := by
    have hs : ContDiff ℝ ∞ (deriv ξ) := ContDiff.deriv' (by simpa using hξ)
    exact hs.continuous.continuousOn.congr (fun r _ => (hclockAll r).deriv.symm)
  have hconst : ContinuousOn (fun _ : ℝ × UnitSphere => (1 : ℝ)) (Icc 0 R ×ˢ univ) :=
    continuousOn_const
  have hE := (integral_joined_ball_modal_energy s f hε.ne' hc.1 hR hRstar.ne'
    hξ.continuous.continuousOn hξ₀ hξc hmap' hpos hqs.continuous (hv.continuous.comp hξ.continuous)
    hAs (fun r _ => (hApos r).ne') (fun r _ => hclockAll r) hq
    (fun i _ => (hY i).contDiff) (fun i _ => hB i) (fun i _ => hD₁ i) _ hconst).2
  have hE' : √(∫ z, base z * e z ∂μb) = ballSize := by
    apply congrArg Real.sqrt
    simpa only [base, e, j, ballSize, Tm, b, localizedBallCoefficients, Real.sq_sqrt
      (by linarith only [hα] : 0 ≤ 1 + 2 * α), one_div, one_mul, div_eq_mul_inv, mul_comm (Rstar ^ 2)⁻¹]
      using hE
  have hbAe := ball_operator_source_ae_eq_joinedModalTrace (S := Rstar) (q := q) s j
    (fun r hr z => (hbEq r (Ioo_subset_Icc_self hr) z.1 z.2 0).2 hr)
  have hYc (i : ι) (_ : i ∈ s) : Continuous (Y i) := (hY i).contDiff.continuous
  have hh' (i : ι) (_ : i ∈ s) : ContinuousOn (h i) (Icc 0 R) :=
    (hh i).continuousOn.mono (fun _ hr => ⟨(neg_nonpos.mpr hR.le).trans hr.1, hr.2⟩)
  let H := radialConjugationShift α rc (v ∘ ξ)
  let shift := fun r => outerPhaseShift Ωb (-H r)
  let Q := fun z : ℝ × Transverse =>
    Tm (fun i x => (radialA α (v x) : ℂ) * (x : ℂ) ^ l i * h i x) z.1 z.2.1 z.2.2
  let w := fun z : ℝ × Transverse => Real.sinh z.1 ^ 2 / Rstar ^ 2 * Q z ^ 2
  let k' := fun z : ℝ × Transverse => (ξ z.1, z.2.1 + shift z.1, z.2.2)
  have hApr : ContinuousOn (fun x => (radialA α (v x) : ℂ)) (Icc 0 R) :=
    (contDiffOn_ballForcing_radialA hv hden).continuousOn
  have hQ : ContinuousOn Q (Icc 0 R ×ˢ univ) :=
    continuousOn_joinedModalTrace s (m := m) hYc (fun i hi =>
      (hApr.mul (Complex.continuous_ofReal.pow _).continuousOn).mul (hh' i hi))
  have hwc : ContinuousOn w (Icc 0 R ×ˢ univ) :=
    (((Real.continuous_sinh.comp continuous_fst).pow 2).div_const _).continuousOn.mul (hQ.pow 2)
  have hshift : Continuous shift :=
    (continuous_outerPhaseShift Ωb).comp
      ((contDiff_radialConjugationShift (hv.comp hξ) (rc := rc) (α := α)).continuous.neg)
  have haer : ∀ᵐ z : ℝ × Transverse ∂μb, z.1 ∈ Ioo 0 rc := by
    dsimp only [μb]
    rw [← restrict_Ioo_eq_restrict_Ioc, Measure.restrict_prod_eq_prod_univ]
    exact (ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)).mono fun _ hz => hz.1
  have hSb : Sb =ᵐ[μb] Q ∘ k' := by
    filter_upwards [haer, hbAe] with z hz hsource
    have hd := joinedRegularAmplitude_eq_radialConjugationAmplitude hz.2.le
      (fun r hr => hpos r ⟨hz.1.trans_le hr.1, hr.2⟩)
      (hAs.mono (fun _ hr => ⟨hz.1.le.trans hr.1, hr.2⟩))
      (fun r _ => hclockAll r)
      (fun r hr => hq r ⟨hz.1.trans_le hr.1, hr.2⟩)
    rw [show Sb z = _ from hsource]
    dsimp only [Q, k', Function.comp_apply, Tm, joinedModalTrace]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    simpa only [mul_assoc] using matchedTorusPair_normalizedBallModeSource_div
      (v := v) (m i) Ω hε.ne' (hApos z.1).ne' hd z.2.1 (Y i z.2.2)
        ((ξ z.1 : ℂ) ^ l i * h i (ξ z.1))
  have hbSrc' : √(∫ z, base z * Sb z ^ 2 ∂μb) = ballSource := by
    apply congrArg Real.sqrt
    calc
      _ = ∫ z, A z.1 * w (k' z) ∂μb := by
        apply integral_congr_ae
        filter_upwards [hSb] with z hz
        dsimp only [Function.comp_apply] at hz
        rw [hz]
        dsimp only [base, w, k', ballPhysicalDensity]
        ring
      _ = ∫ z, w z ∂μ :=
        integral_joined_clock_phase_change hc.1.le hR.le (joinedAngularArea Rstar)
          hξ.continuous.continuousOn hAs hmap' hξ₀ hξc (fun r _ => hclockAll r)
          hshift.continuousOn hwc
      _ = _ := by
        simpa only [w, one_mul] using (integral_ballForcingMeasure_eq_strip hRstar.ne'
          (fun z => Q z ^ 2) (1 : C(BallForcingDomain R, ℝ)) (fun _ => zero_le_one)
          (fun _ => 1) (fun _ => rfl)).symm
  have hxSrc := joined_shell_operator_source_comparison (R := Rstar) (m := m) (Y := Y) (g := g) s k
    (fun x hx z => (hxEq x hx z.1 z.2 0).2) hYc (fun i _ => hgS i)
    (1 : C(UnitSphere, ℝ)) (fun _ => zero_le_one)
  have hxSrc' : joinedShellL2Norm a c.xc Rstar Sx = shellSource := by
    apply congrArg Real.sqrt
    simpa only [one_apply, one_mul] using hxSrc.2
  have hphase : outerPhaseShift Ωx 0 = 0 := by simp [outerPhaseShift]
  have hae : ∀ᵐ z : ℝ × Transverse ∂((volume.restrict (Ioc a c.xc)).prod
      (joinedAngularArea Rstar • outerTransverseMeasure)), z.1 ∈ Icc a c.xc := by
    rw [Measure.restrict_prod_eq_prod_univ]
    exact (ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)).mono
      fun _ hz => Ioc_subset_Icc_self hz.1
  have hModal (p p' : ι → ℝ → ℂ) (he : ∀ i, EqOn (p i) (p' i) (Icc a c.xc))
      (x : ℝ) (hx : x ∈ Icc a c.xc) (θ : OuterTorus) :
      Tm p x θ = Tm p' x θ := by
    funext y
    exact Finset.sum_congr rfl fun i _ => congrArg (matchedTorusPair (m i) θ (Y i y)) (he i hx)
  have hShell :
      joinedShellL2Norm a c.xc Rstar (fun z => (k z.2).F z.1 0) +
        joinedShellL2Norm a c.xc Rstar (fun z => (k z.2).U z.1 0) +
        joinedShellL2Norm a c.xc Rstar (fun z => (k z.2).V z.1 0) +
        joinedShellL2Norm a c.xc Rstar (fun z => ‖(k z.2).G z.1 0‖) = shellSize := by
    dsimp only [shellSize, joinedShellL2Norm]
    simp only [k, outerOrbitFields, hphase, add_zero]
    congr 1
    · congr 1
      · congr 1
        · exact congrArg Real.sqrt (integral_congr_ae (hae.mono fun z hz => by
            dsimp only
            rw [hModal X₁ X hX z.1 hz z.2.1]))
        · exact congrArg Real.sqrt (integral_congr_ae (hae.mono fun z hz => by
            dsimp only
            rw [hModal U₁ U hU z.1 hz z.2.1]))
      · exact congrArg Real.sqrt (integral_congr_ae (hae.mono fun z hz => by
          dsimp only
          rw [hModal _ W (fun i x hx => congrArg
            (fun u => Complex.I * ((ε * ν i : ℝ) : ℂ) * u) (hX i hx)) z.1 hz z.2.1]))
    · exact congrArg Real.sqrt (integral_congr_ae (hae.mono fun z hz => by
        dsimp only
        rw [hModal X₁ X hX z.1 hz z.2.1]))
  rw [hE', hShell, hbSrc', hxSrc'] at hbound'
  refine ⟨hbound', ?_⟩
  have hPc : ContinuousOn c.P (Icc a c.xc) :=
    fun x hx => (hPs x hx).continuousAt.continuousWithinAt
  obtain ⟨hF, hX, hU, hW, hG, ht, hn⟩ := exists_joinedPhysicalModalL2Data s f hR
    (fun i => (hY i).contDiff) ha hPc
    (fun x hx => ⟨(hPs x hx).differentiableAt_one, hP₀ x hx⟩)
  exact ⟨hF, hX, hU, hW, hG, ht, hn.trans hbound'⟩

end NLW
