module

public import NLW.Radial.JoinedPhysicalModeSeam
public import NLW.Radial.JoinedPhysicalNormComparison

/-! # Native physical pairings for tests on the joined collar -/

public section

open MeasureTheory Set
open scoped ENNReal Interval RealInnerProductSpace

namespace NLW

local notation "Transverse" => OuterTorus × UnitSphere

/-- The real (L^2) pairing with a fixed square-integrable test. -/
noncomputable def joinedL2TestPairing {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {μ : Measure X} {k : X → H}
    (hk : MemLp k 2 μ) : Lp H 2 μ →L[ℝ] ℝ :=
  innerSL ℝ (hk.toLp k)

/-- The pairing agrees with the ordinary integral on any square-integrable representative. -/
theorem joinedL2TestPairing_toLp {X H : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {μ : Measure X} {k f : X → H}
    (hk : MemLp k 2 μ) (hf : MemLp f 2 μ) :
    joinedL2TestPairing hk (hf.toLp f) = ∫ x, ⟪k x, f x⟫ ∂μ := by
  rw [joinedL2TestPairing, innerSL_apply_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hk.coeFn_toLp, hf.coeFn_toLp] with x hx hy
  rw [hx, hy]

/-- A native shell source test on the full joined physical source space. -/
noncomputable def joinedShellSourcePairing {R a b S : ℝ} {k : ShellForcingDomain a b → ℝ}
    (hk : MemLp k 2 (shellForcingMeasure a b S 1)) :
    JoinedL2Source R a b S 1 1 →L[ℝ] ℝ :=
  (joinedL2TestPairing hk).comp (WithLp.sndL 1 ℝ _ _)

/-- Evaluation on a native shell representative retains the shell area measure. -/
theorem joinedShellSourcePairing_toLp {R a b S : ℝ}
    {k f : ShellForcingDomain a b → ℝ} (hk : MemLp k 2 (shellForcingMeasure a b S 1))
    (hf : MemLp f 2 (shellForcingMeasure a b S 1))
    (u : Lp ℝ 2 (ballForcingMeasure R 1)) :
    joinedShellSourcePairing (R := R) hk (WithLp.toLp 1 (u, hf.toLp f)) =
      ∫ z, k z * f z ∂shellForcingMeasure a b S 1 := by
  change joinedL2TestPairing hk (hf.toLp f) = _
  rw [joinedL2TestPairing_toLp]
  simp only [Real.inner_apply]

/-- Evaluation in strip coordinates uses Lebesgue measure and the physical
round angular area, with no additional radial density on the shell. -/
theorem joinedShellSourcePairing_toLp_eq_strip {R a b S : ℝ}
    {k f : ℝ × Transverse → ℝ}
    (hk : MemLp (fun z : ShellForcingDomain a b => k (z.1.1, z.1.2, z.2)) 2
      (shellForcingMeasure a b S 1))
    (hf : MemLp (fun z : ShellForcingDomain a b => f (z.1.1, z.1.2, z.2)) 2
      (shellForcingMeasure a b S 1))
    (u : Lp ℝ 2 (ballForcingMeasure R 1)) :
    joinedShellSourcePairing (R := R) hk (WithLp.toLp 1 (u, hf.toLp _)) =
      ∫ z, k z * f z ∂((volume.restrict (Ioc a b)).prod
        (joinedAngularArea S • outerTransverseMeasure)) := by
  rw [joinedShellSourcePairing_toLp]
  simpa only [one_apply, one_mul] using
    integral_shellForcingMeasure_eq_strip a b S (fun z => k z * f z) 1
      (fun _ => zero_le_one)

/-- A native test of one scalar shell energy slot, including the radial slot. -/
noncomputable def joinedShellEnergyPairing {R a b S : ℝ} (i : Fin 3)
    {k : ℝ → Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure)}
    (hk : MemLp k 2 (shellIntervalMeasure a b)) :
    JoinedPhysicalModalL2 R a b S →L[ℝ] ℝ :=
  (joinedL2TestPairing hk).comp
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => JoinedPhysicalShellScalarL2 a b S) i).comp
      ((WithLp.fstL 2 ℝ (PiLp 2 (fun _ : Fin 3 => JoinedPhysicalShellScalarL2 a b S))
        (JoinedPhysicalShellGradientL2 a b S)).comp (WithLp.sndL 2 ℝ _ _)))

/-- On native shell representatives the energy pairing integrates the
transverse inner product in the Lebesgue shell abscissa. -/
theorem joinedShellEnergyPairing_toLp {R a b S : ℝ} (i : Fin 3)
    {k f : ℝ → Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure)}
    (hk : MemLp k 2 (shellIntervalMeasure a b)) (hf : MemLp f 2 (shellIntervalMeasure a b))
    (u : JoinedPhysicalBallL2 R S) (v : JoinedPhysicalShellGradientL2 a b S)
    (w : PiLp 2 (fun _ : Fin 3 => JoinedPhysicalShellScalarL2 a b S)) (hw : w i = hf.toLp f) :
    joinedShellEnergyPairing (R := R) i hk (WithLp.toLp 2 (u, WithLp.toLp 2 (w, v))) =
      ∫ x, ⟪k x, f x⟫ ∂shellIntervalMeasure a b := by
  change joinedL2TestPairing hk (w i) = _
  rw [hw, joinedL2TestPairing_toLp]

/-- The ball source pairing on the full joined physical source space. -/
noncomputable def joinedBallSourcePairing {R a b S : ℝ} {k : BallForcingDomain R → ℝ}
    (hk : MemLp k 2 (ballForcingMeasure R 1)) :
    JoinedL2Source R a b S 1 1 →L[ℝ] ℝ :=
  (joinedL2TestPairing hk).comp (WithLp.fstL 1 ℝ _ _)

/-- A vector-valued test of the physical ball energy, with the polar factors
already included in the representative. -/
noncomputable def joinedBallEnergyPairing {R a b S : ℝ} (k : JoinedPhysicalBallL2 R S) :
    JoinedPhysicalModalL2 R a b S →L[ℝ] ℝ :=
  (innerSL ℝ k).comp (WithLp.fstL 2 ℝ _ _)

/-- On a compact ball collar bounded away from the center, the physical
source density relative to the angularly normalized energy strip is
bounded above and strictly bounded below. -/
theorem joined_ball_collar_density_bounds {s R S : ℝ} (hs : 0 < s) (hS : S ≠ 0)
    {x : ℝ} (hx : x ∈ Icc s R) :
    0 < Real.sinh s ^ 2 / S ^ 2 ∧
      Real.sinh s ^ 2 / S ^ 2 ≤ Real.sinh x ^ 2 / S ^ 2 ∧
      Real.sinh x ^ 2 / S ^ 2 ≤ Real.sinh R ^ 2 / S ^ 2 := by
  have hpos := Real.sinh_pos_iff.mpr hs
  have hlow := Real.sinh_strictMono.monotone hx.1
  have hhigh := Real.sinh_strictMono.monotone hx.2
  exact ⟨div_pos (pow_pos hpos _) (sq_pos_of_ne_zero hS),
    div_le_div_of_nonneg_right (pow_le_pow_left₀ hpos.le hlow _) (sq_nonneg S),
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (hpos.le.trans hlow) hhigh _) (sq_nonneg S)⟩

/-- A continuous shell test on the closed native collar is square-integrable
in the physical source measure. -/
theorem joined_shell_source_test_memLp {a b S : ℝ} (k : C(ShellForcingDomain a b, ℝ)) :
    MemLp k 2 (shellForcingMeasure a b S 1) :=
  ContinuousMap.memLp (p := 2) (shellForcingMeasure a b S 1) ℝ k

/-- Continuous transverse test slices are square-integrable in the shell
abscissa, including when the test reaches the seam endpoint. -/
theorem joined_shell_energy_test_memLp {a b S : ℝ}
    {k : ℝ → Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure)}
    (hk : ContinuousOn k (Icc a b)) : MemLp k 2 (shellIntervalMeasure a b) := by
  change MemLp k 2 ((volume : Measure ℝ).restrict (Ioc a b))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hk
  refine MemLp.of_bound (μ := (volume : Measure ℝ).restrict (Ioc a b))
    ((hk.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc) C
    ((ae_restrict_mem measurableSet_Ioc).mono fun x hx => hC x (Ioc_subset_Icc_self hx))

/-- The ball source pairing in energy strip coordinates carries the
hyperbolic radial density `sinh²(x)/S²`. -/
theorem joinedBallSourcePairing_toLp_eq_strip {R a b S : ℝ} (hS : S ≠ 0)
    {k f : ℝ × Transverse → ℝ}
    (hk : MemLp (fun z : BallForcingDomain R => k (z.1.1, z.1.2, z.2)) 2
      (ballForcingMeasure R 1))
    (hf : MemLp (fun z : BallForcingDomain R => f (z.1.1, z.1.2, z.2)) 2
      (ballForcingMeasure R 1))
    (u : Lp ℝ 2 (shellForcingMeasure a b S 1)) :
    joinedBallSourcePairing (a := a) (b := b) hk (WithLp.toLp 1 (hf.toLp _, u)) =
      ∫ z, (Real.sinh z.1 ^ 2 / S ^ 2) * (k z * f z)
        ∂((volume.restrict (Ioc 0 R)).prod (joinedAngularArea S • outerTransverseMeasure)) := by
  change joinedL2TestPairing hk (hf.toLp _) = _
  rw [joinedL2TestPairing_toLp]
  simpa only [Real.inner_apply, one_mul] using
    integral_ballForcingMeasure_eq_strip hS (fun z => k z * f z) 1
      (fun _ => zero_le_one) (fun _ => 1) (fun _ => rfl)

section ShellClock

variable {ε ℓ α rc t : ℝ} {v ξ : ℝ → ℝ}

local notation "X" => radialOuterCoordinate ε α (ε ^ 2 * ℓ) ξ
local notation "c" => radialOuterCoefficients ε ℓ α v

/-- The shell forcing change of coordinates for real tests uses the native
abscissa in increasing order and leaves the constant factor `2/ε`. -/
theorem PhysicalJoinedCollarData.integral_clock_real_source_to_shell
    (data : PhysicalJoinedCollarData ε ℓ α v)
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1)
    (hct : rc ≤ t) (hξc : ξ rc = radialXi α (ε ^ 2 * ℓ) (radialCut ε))
    (hξpos : MapsTo ξ (Icc rc t) (Ioi 0))
    (hclock : ∀ r ∈ Icc rc t, HasDerivAt ξ (radialA α (v (ξ r))) r)
    (hphysical : ∀ r ∈ Icc rc t, 1 / 2 ≤ radialKappa α (ε ^ 2 * ℓ) (ξ r))
    {g ψ : ℝ → ℝ}
    (hg : ContinuousOn g (X '' Icc rc t)) (hψ : ContinuousOn ψ (X '' Icc rc t)) :
    (∫ r in rc..t, (4 * (c).P (X r) / ε ^ 2) * g (X r) * ψ (X r)) =
      (2 / ε) * (∫ x in X t..(c).xc, g x * ψ x) := by
  have h := data.integral_clock_source_to_shell hε hℓ hα hα₁ hct hξc hξpos hclock hphysical
    (Complex.continuous_ofReal.comp_continuousOn hg)
    (Complex.continuous_ofReal.comp_continuousOn hψ)
  apply Complex.ofReal_injective
  simpa only [Function.comp_apply, ← Complex.ofReal_mul, intervalIntegral.integral_ofReal] using h

end ShellClock

end NLW
