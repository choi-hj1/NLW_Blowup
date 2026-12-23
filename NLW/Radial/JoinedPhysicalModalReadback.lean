module

public import NLW.Radial.JoinedPhysicalModalPairings

import all NLW.Radial.JoinedPhysicalCoreLinear
import all NLW.Radial.JoinedPhysicalModalPairings
import all NLW.Radial.JoinedPhysicalNormComparison
import all NLW.Radial.OuterAverage

/-! # Native energy readback on separated physical shooting modes -/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal NNReal Interval RealInnerProductSpace

namespace NLW

local notation "Transverse" => OuterTorus × UnitSphere
local notation "BallVector" => WithLp 2
  (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3 × Fin 3))
local notation "BallStrip[" R "," S "]" => (Measure.prod (volume.restrict (Ioc 0 R))
  (joinedAngularArea S • outerTransverseMeasure))

section Native

variable {ι : Type*} {ε α a R K S : ℝ} {v : ℝ → ℝ} {c : OuterCoefficients}
  {m : ι → ℤ × ℤ} {Ω : ℝ × ℝ} {l : ι → ℕ} {Y : ι → Space → ℝ}
  {h g : ι → ℝ → ℂ}
  (f : ∀ i, PhysicalJoinedDirichletMode ε α a R K S v c (m i) Ω (l i) (Y i) (h i) (g i))
  (hY : ∀ i, ContDiff ℝ ∞ (Y i))
  (hR : 0 < R) (ha : a < c.xc)
  (hP : ∀ x ∈ Icc a c.xc, DifferentiableAt ℝ c.P x ∧ c.P x ≠ 0)

local notation "P" => (fun i (x : ℝ) => (x : ℂ) ^ l i * PhysicalJoinedDirichletMode.ballAmplitude (f i) x)
local notation "J" => (fun i (x : ℝ) => (l i : ℂ) * (x : ℂ) ^ (l i - 1) * PhysicalJoinedDirichletMode.ballAmplitude (f i) x +
  (x : ℂ) ^ l i * PhysicalJoinedDirichletMode.ballSlope (f i) x)
local notation "V" => (fun i x => Complex.I * (matchedBallFrequency (m i) Ω ε : ℂ) * P i x)
local notation "E[" i "]" => joinedPhysicalFiniteEnergy f hY {i} hR ha hP

/-- Testing the ball component reads the actual physical strip vector of the shooting mode. -/
theorem joinedBallEnergyPairing_singleton (i : ι) {k : ℝ × Transverse → BallVector}
    (hk : MemLp k 2 BallStrip[R, S]) :
    joinedBallEnergyPairing (hk.toLp k) E[i] =
      ∫ z, ⟪k z, joinedBallModalEnergyVector {i} S m Y P J V z⟫ ∂BallStrip[R, S] := by
  let H := physical_slots_memLp f hY {i} hR ha hP
  change joinedL2TestPairing hk (H.1.toLp _) = _
  exact joinedL2TestPairing_toLp hk H.1

/-- Testing the shell value slot reads the real transverse reconstruction of the shell amplitude. -/
theorem joinedShellEnergyPairing_value_singleton (i : ι)
    {k : ℝ → Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure)}
    (hk : MemLp k 2 (shellIntervalMeasure a c.xc)) :
    joinedShellEnergyPairing 0 hk E[i] =
      ∫ x, ⟪k x, joinedShellModalSlice S (m i) (hY i).continuous ((f i).shellAmplitude x)⟫
        ∂shellIntervalMeasure a c.xc := by
  let H := physical_slots_memLp f hY {i} hR ha hP
  change joinedL2TestPairing hk (H.2.1.toLp _) = _
  rw [joinedL2TestPairing_toLp]
  simp only [Finset.sum_singleton]

/-- Testing the shell radial slot reads the shell conormal divided by the physical principal coefficient. -/
theorem joinedShellEnergyPairing_radial_singleton (i : ι)
    {k : ℝ → Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure)}
    (hk : MemLp k 2 (shellIntervalMeasure a c.xc)) :
    joinedShellEnergyPairing 1 hk E[i] =
      ∫ x, ⟪k x, joinedShellModalSlice S (m i) (hY i).continuous
        ((f i).shellFlux x / (c.P x : ℂ))⟫ ∂shellIntervalMeasure a c.xc := by
  let H := physical_slots_memLp f hY {i} hR ha hP
  change joinedL2TestPairing hk (H.2.2.1.toLp _) = _
  rw [joinedL2TestPairing_toLp]
  simp only [Finset.sum_singleton]

end Native

section ShellCollar

variable {a b u S : ℝ}
local notation "Slice" => Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure)

private theorem shell_collar_memLp {k : ℝ → Slice} (hau : a ≤ u)
    (hk : ContinuousOn k (Icc u b)) :
    MemLp ((Ioc u b).indicator k) 2 (shellIntervalMeasure a b) := by
  have hsub : Ioc u b ⊆ Ioc a b := fun _ hx => ⟨hau.trans_lt hx.1, hx.2⟩
  rw [memLp_indicator_iff_restrict measurableSet_Ioc.nullMeasurableSet]
  change MemLp k 2 ((volume.restrict (Ioc a b)).restrict (Ioc u b))
  rw [Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsub]
  exact joined_shell_energy_test_memLp hk

private theorem integral_shell_collar_inner {k F : ℝ → Slice} (hau : a ≤ u) (hub : u ≤ b) :
    (∫ x, ⟪(Ioc u b).indicator k x, F x⟫ ∂shellIntervalMeasure a b) =
      ∫ x in u..b, ⟪k x, F x⟫ := by
  have hsub : Ioc u b ⊆ Ioc a b := fun _ hx => ⟨hau.trans_lt hx.1, hx.2⟩
  rw [intervalIntegral.integral_of_le hub]
  calc
    _ = ∫ x, (Ioc u b).indicator (fun x => ⟪k x, F x⟫) x ∂shellIntervalMeasure a b := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro x
      by_cases hx : x ∈ Ioc u b
      · simp only [indicator_of_mem hx]
      · simp only [indicator_of_notMem hx, inner_zero_left]
    _ = _ := by
      rw [integral_indicator measurableSet_Ioc, shellIntervalMeasure,
        Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr hsub]

/-- A shell energy test supported on a native collar and using the physical transverse measure. -/
noncomputable def joinedShellCollarEnergyPairing {R : ℝ} (i : Fin 3) (hau : a ≤ u)
    {k : ℝ → Slice} (hk : ContinuousOn k (Icc u b)) :
    JoinedPhysicalModalL2 R a b S →L[ℝ] ℝ :=
  joinedShellEnergyPairing i (shell_collar_memLp hau hk)

end ShellCollar

section BallCollar

variable {u R a b S : ℝ}

private local instance : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

private theorem ball_collar_memLp {k : ℝ × Transverse → BallVector} (hu : 0 ≤ u)
    (hk : ContinuousOn k (Icc u R ×ˢ univ)) :
    MemLp ((Ioc u R ×ˢ univ).indicator k) 2 BallStrip[R, S] := by
  have hmeas : MeasurableSet (Ioc u R ×ˢ (univ : Set Transverse)) :=
    measurableSet_Ioc.prod MeasurableSet.univ
  have hsub : Ioc u R ×ˢ (univ : Set Transverse) ⊆ Ioc 0 R ×ˢ univ :=
    prod_mono (fun _ hx => ⟨hu.trans_lt hx.1, hx.2⟩) Subset.rfl
  rw [memLp_indicator_iff_restrict hmeas.nullMeasurableSet,
    Measure.restrict_prod_eq_prod_univ, Measure.restrict_restrict hmeas, inter_eq_left.mpr hsub]
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hk
  let : IsFiniteMeasure ((volume.prod (joinedAngularArea S • outerTransverseMeasure)).restrict
      (Ioc u R ×ˢ univ)) := by
    rw [← Measure.restrict_prod_eq_prod_univ]
    infer_instance
  exact MemLp.of_bound
    ((hk.mono (prod_mono Ioc_subset_Icc_self Subset.rfl)).aestronglyMeasurable hmeas) C
    ((ae_restrict_mem hmeas).mono fun z hz => hC z ⟨Ioc_subset_Icc_self hz.1, hz.2⟩)

/-- A ball energy pairing supported on a collar separated from the center. -/
noncomputable def joinedBallCollarEnergyPairing {k : ℝ × Transverse → BallVector}
    (hu : 0 ≤ u) (hk : ContinuousOn k (Icc u R ×ˢ univ)) :
    JoinedPhysicalModalL2 R a b S →L[ℝ] ℝ :=
  let H := ball_collar_memLp (S := S) hu hk
  joinedBallEnergyPairing (H.toLp _)

private theorem integral_ball_collar_inner {k F : ℝ × Transverse → BallVector} (hu : 0 ≤ u) :
    (∫ z, ⟪(Ioc u R ×ˢ univ).indicator k z, F z⟫ ∂BallStrip[R, S]) =
      ∫ z, ⟪k z, F z⟫ ∂((volume.restrict (Ioc u R)).prod (joinedAngularArea S • outerTransverseMeasure)) := by
  have hmeas : MeasurableSet (Ioc u R ×ˢ (univ : Set Transverse)) :=
    measurableSet_Ioc.prod MeasurableSet.univ
  have hsub : Ioc u R ×ˢ (univ : Set Transverse) ⊆ Ioc 0 R ×ˢ univ :=
    prod_mono (fun _ hx => ⟨hu.trans_lt hx.1, hx.2⟩) Subset.rfl
  calc
    _ = ∫ z, (Ioc u R ×ˢ univ).indicator (fun z => ⟪k z, F z⟫) z ∂BallStrip[R, S] := by
      apply integral_congr_ae
      apply Filter.Eventually.of_forall
      intro z
      by_cases hz : z ∈ Ioc u R ×ˢ (univ : Set Transverse)
      · simp only [indicator_of_mem hz]
      · simp only [indicator_of_notMem hz, inner_zero_left]
    _ = _ := by
      rw [integral_indicator hmeas, Measure.restrict_prod_eq_prod_univ,
        Measure.restrict_restrict hmeas, inter_eq_left.mpr hsub,
        ← Measure.restrict_prod_eq_prod_univ]

end BallCollar

/-- The clock Jacobian and the phase translation transport real strip integrals
between any closed ball collar and its native abscissa. -/
theorem integral_ball_collar_clock_change {s rc u R : ℝ} {ξ A : ℝ → ℝ}
    {shift : ℝ → OuterTorus} {F : ℝ × Transverse → ℝ}
    (area : ℝ≥0) (hsc : s ≤ rc) (huR : u ≤ R)
    (hξ : ContinuousOn ξ (Icc s rc)) (hA : ContinuousOn A (Icc s rc))
    (hmap : MapsTo ξ (Icc s rc) (Icc u R)) (hξs : ξ s = u) (hξc : ξ rc = R)
    (hclock : ∀ r ∈ Ioo s rc, HasDerivAt ξ (A r) r)
    (hshift : ContinuousOn shift (Icc s rc)) (hF : ContinuousOn F (Icc u R ×ˢ univ)) :
    (∫ z, A z.1 * F (ξ z.1, z.2.1 + shift z.1, z.2.2)
      ∂((volume.restrict (Ioc s rc)).prod (area • outerTransverseMeasure))) =
        ∫ z, F z ∂((volume.restrict (Ioc u R)).prod (area • outerTransverseMeasure)) := by
  let G := fun z : ℝ × Transverse => A z.1 * F (ξ z.1, z.2)
  have hg : ContinuousOn G (Icc s rc ×ˢ univ) :=
    (hA.comp continuous_fst.continuousOn (fun _ (hz : _ ∈ Icc s rc ×ˢ univ) => hz.1)).mul
      (hF.comp ((hξ.comp continuous_fst.continuousOn
        (fun _ (hz : _ ∈ Icc s rc ×ˢ univ) => hz.1)).prodMk continuous_snd.continuousOn)
        fun _ hz => ⟨hmap hz.1, hz.2⟩)
  change (∫ z : ℝ × Transverse, G (z.1, z.2.1 + shift z.1, z.2.2)
    ∂((volume.restrict (Ioc s rc)).prod (area • outerTransverseMeasure))) = _
  rw [integral_joined_strip_shift s rc area hg hshift,
    integral_prod_symm _ (joined_compact_strip_integrable area hg),
    integral_prod_symm _ (joined_compact_strip_integrable area hF)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro z
  change (∫ x in Ioc s rc, G (x, z)) = ∫ x in Ioc u R, F (x, z)
  rw [← intervalIntegral.integral_of_le hsc, ← intervalIntegral.integral_of_le huR]
  have hs : ContinuousOn (fun x => F (x, z)) (Icc u R) :=
    hF.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hx => ⟨hx, mem_univ _⟩
  simpa only [G, Function.comp_apply, mul_comm (A _), hξs, hξc] using
    (intervalIntegral.integral_comp_mul_deriv''
      (by rwa [uIcc_of_le hsc] : ContinuousOn ξ (uIcc s rc))
      (by simpa only [min_eq_left hsc, max_eq_right hsc] using
        fun r hr => (hclock r hr).hasDerivWithinAt)
      (by rwa [uIcc_of_le hsc] : ContinuousOn A (uIcc s rc))
      (hs.mono (by rw [uIcc_of_le hsc]; exact hmap.image_subset)))

/-- The scalar ball test weights select the radial, time and value slots.
The reciprocal hyperbolic factor converts the energy vector to physical amplitudes. -/
noncomputable def joinedBallScalarCollarTest (S : ℝ) (w : ℝ × Transverse → Fin 3 → ℝ)
    (z : ℝ × Transverse) : BallVector :=
  (S / Real.sinh z.1) • WithLp.toLp 2 (WithLp.toLp 2 (w z), 0)

private theorem continuousOn_joinedBallScalarCollarTest {u R S : ℝ} {w : ℝ × Transverse → Fin 3 → ℝ}
    (hu : 0 < u) (hw : ∀ i, ContinuousOn (fun z => w z i) (Icc u R ×ˢ univ)) :
    ContinuousOn (joinedBallScalarCollarTest S w) (Icc u R ×ˢ univ) := by
  have hs : ContinuousOn (fun z : ℝ × Transverse => S / Real.sinh z.1) (Icc u R ×ˢ univ) :=
    continuousOn_const.div (Real.continuous_sinh.comp continuous_fst).continuousOn
      (fun _ hz => (Real.sinh_pos_iff.mpr (hu.trans_le hz.1.1)).ne')
  have hprod : Continuous (WithLp.toLp 2 :
      (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3 × Fin 3)) → BallVector) := by
    fun_prop
  have hpi : Continuous (WithLp.toLp 2 : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) := by
    fun_prop
  exact hs.smul (hprod.comp_continuousOn
    ((hpi.comp_continuousOn (continuousOn_pi.mpr hw)).prodMk continuousOn_const))

private theorem inner_joinedBallScalarCollarTest {ι : Type*} (i : ι)
    {S : ℝ} {m : ι → ℤ × ℤ} {Y : ι → Space → ℝ}
    {P J V : ι → ℝ → ℂ} {w : ℝ × Transverse → Fin 3 → ℝ} {z : ℝ × Transverse}
    (hS : S ≠ 0) (hz : 0 < z.1) :
    ⟪joinedBallScalarCollarTest S w z, joinedBallModalEnergyVector {i} S m Y P J V z⟫ =
      w z 0 * matchedTorusPair (m i) z.2.1 (Y i z.2.2) (J i z.1) +
      w z 1 * matchedTorusPair (m i) z.2.1 (Y i z.2.2) (V i z.1) +
      w z 2 * matchedTorusPair (m i) z.2.1 (Y i z.2.2) (P i z.1) := by
  have hp : Real.sinh z.1 ≠ 0 := (Real.sinh_pos_iff.mpr hz).ne'
  simp only [joinedBallScalarCollarTest, joinedBallModalEnergyVector, WithLp.prod_inner_apply,
    EuclideanSpace.inner_eq_star_dotProduct, WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd,
    WithLp.ofLp_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
    PiLp.smul_apply, Pi.smul_apply, star_trivial, dotProduct, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, smul_eq_mul,
    joinedModalTrace, Finset.sum_singleton]
  field_simp [hS, hp]

section BallScalarReadback

variable {ι : Type*} {ε α a R K S u : ℝ} {v : ℝ → ℝ} {c : OuterCoefficients}
  {m : ι → ℤ × ℤ} {Ω : ℝ × ℝ} {l : ι → ℕ} {Y : ι → Space → ℝ} {h g : ι → ℝ → ℂ}
  (f : ∀ i, PhysicalJoinedDirichletMode ε α a R K S v c (m i) Ω (l i) (Y i) (h i) (g i))
  (hY : ∀ i, ContDiff ℝ ∞ (Y i))

local notation "P" => (fun i (x : ℝ) => (x : ℂ) ^ l i * PhysicalJoinedDirichletMode.ballAmplitude (f i) x)
local notation "J" => (fun i (x : ℝ) => (l i : ℂ) * (x : ℂ) ^ (l i - 1) *
  PhysicalJoinedDirichletMode.ballAmplitude (f i) x +
  (x : ℂ) ^ l i * PhysicalJoinedDirichletMode.ballSlope (f i) x)
local notation "V" => (fun i x => Complex.I * (matchedBallFrequency (m i) Ω ε : ℂ) * P i x)
local notation "M[" i "]" => (fun (z : ℝ × Transverse) => matchedTorusPair (m i) (Prod.fst (Prod.snd z)) (Y i (Subtype.val (Prod.snd (Prod.snd z)))))

/-- The scalar ball collar test reads the radial, time and value amplitudes after
cancelling the hyperbolic scale of the native energy vector. -/
theorem joinedBallCollarEnergyPairing_scalar_singleton (hS : S ≠ 0)
    (hR : 0 < R) (ha : a < c.xc)
    (hP : ∀ x ∈ Icc a c.xc, DifferentiableAt ℝ c.P x ∧ c.P x ≠ 0)
    (hu : 0 < u) {w : ℝ × Transverse → Fin 3 → ℝ}
    (hk : ContinuousOn (joinedBallScalarCollarTest S w) (Icc u R ×ˢ univ)) (i : ι) :
    joinedBallCollarEnergyPairing hu.le hk (joinedPhysicalFiniteEnergy f hY {i} hR ha hP) =
      ∫ z, (w z 0 * M[i] z (J i z.1) + w z 1 * M[i] z (V i z.1) +
        w z 2 * M[i] z (P i z.1))
        ∂((volume.restrict (Ioc u R)).prod (joinedAngularArea S • outerTransverseMeasure)) := by
  unfold joinedBallCollarEnergyPairing
  rw [joinedBallEnergyPairing_singleton, integral_ball_collar_inner hu.le]
  apply integral_congr_ae
  filter_upwards [joined_strip_ae_mem u R (joinedAngularArea S)] with z hz
  exact inner_joinedBallScalarCollarTest i hS (hu.trans hz.1)

end BallScalarReadback

section BallClock

variable {ι : Type*} {ε α a R K S rc s : ℝ} {v ξ q : ℝ → ℝ} {c : OuterCoefficients}
  {m : ι → ℤ × ℤ} {Ω : ℝ × ℝ} {l : ι → ℕ} {Y : ι → Space → ℝ} {h g : ι → ℝ → ℂ}
  (f : ∀ i, PhysicalJoinedDirichletMode ε α a R K S v c (m i) Ω (l i) (Y i) (h i) (g i))
  (hY : ∀ i, ContDiff ℝ ∞ (Y i))

local notation "P" => (fun i (x : ℝ) => (x : ℂ) ^ l i * PhysicalJoinedDirichletMode.ballAmplitude (f i) x)
local notation "J" => (fun i (x : ℝ) => (l i : ℂ) * (x : ℂ) ^ (l i - 1) *
  PhysicalJoinedDirichletMode.ballAmplitude (f i) x +
  (x : ℂ) ^ l i * PhysicalJoinedDirichletMode.ballSlope (f i) x)
local notation "ν" => (fun i => matchedBallFrequency (m i) Ω ε)
local notation "V" => (fun i x => Complex.I * (ν i : ℂ) * P i x)
local notation "A" => (fun r => radialA α (v (ξ r)))
local notation "T" => (fun r => radialConjugationShiftRate α (v (ξ r)))
local notation "L" => (fun r => radialConjugationLogRate α (ξ r))
local notation "d" => joinedRegularAmplitude rc ξ q
local notation "H" => radialConjugationShift α rc (v ∘ ξ)
local notation "σ" => (fun r => outerPhaseShift (ballPhysicalTorusVelocity Ω ε) (-H r))
local notation "B[" i "]" => PhysicalJoinedDirichletMode.ballClockAmplitude (f i) rc ξ q H

private theorem ball_weak_derivative_integrand (hε : ε ≠ 0) (hrc : 0 < rc)
    (hq : Continuous q) (hvξ : Continuous (v ∘ ξ)) (hmap : MapsTo ξ (Icc 0 rc) (Icc (-R) R))
    {r : ℝ} (hr : r ∈ Icc 0 rc) (hξr : ξ r ≠ 0) (hξ : HasDerivAt ξ (A r) r)
    (hq' : q r = (1 - A r) * Real.coth (ξ r) + A r - radialConjugationB α)
    (i : ι) (θ : OuterTorus) (y p p' : ℝ) :
    matchedTorusPair (m i) θ y
      (B[i] r * (p' : ℂ) + derivWithin B[i] (Icc 0 rc) r * (p : ℂ)) =
      d r * (A r * p * matchedTorusPair (m i) (θ + σ r) y (J i (ξ r)) -
        T r * p * matchedTorusPair (m i) (θ + σ r) y (V i (ξ r)) +
        (p' + L r * p) * matchedTorusPair (m i) (θ + σ r) y (P i (ξ r))) := by
  have hH : HasDerivAt H (T r) r :=
    ((continuous_const.mul hvξ).sub continuous_const).integral_hasStrictDerivAt rc r
      |>.hasDerivAt
  have hD := (f i).hasDerivWithinAt_ballClockAmplitude (rc := rc) hmap hr hq hξr hξ hq' hH
  have he := hD.derivWithin ((uniqueDiffOn_Icc hrc) r hr)
  change derivWithin B[i] (Icc 0 rc) r =
    ballToShellModeFactor (ν i) d H r *
      ((A r : ℂ) * J i (ξ r) + ((L r : ℂ) - Complex.I * (ν i : ℂ) * (T r : ℂ)) * P i (ξ r)) at he
  have hb : B[i] r = ballToShellModeFactor (ν i) d H r * P i (ξ r) := rfl
  rw [hb, he, show
    (ballToShellModeFactor (ν i) d H r * P i (ξ r)) * (p' : ℂ) +
      (ballToShellModeFactor (ν i) d H r *
        ((A r : ℂ) * J i (ξ r) + ((L r : ℂ) - Complex.I * (ν i : ℂ) * (T r : ℂ)) * P i (ξ r))) *
        (p : ℂ) =
    ballToShellModeFactor (ν i) d H r *
      (((A r * p : ℝ) : ℂ) * J i (ξ r) - ((T r * p : ℝ) : ℂ) * V i (ξ r) +
        ((p' + L r * p : ℝ) : ℂ) * P i (ξ r)) by push_cast; ring,
    matchedTorusPair_ballToShell (m i) Ω hε]
  simp only [matchedTorusPair_add_amplitude, matchedTorusPair_sub_amplitude, matchedTorusPair_real_mul]

/-- The native ball test vector for a radial clock test and a transverse test.
Its three coefficients include the derivative of the conjugation amplitude
and the time derivative from the moving phase. -/
@[expose] noncomputable def joinedBallWeakDerivativeTestVector
    (ε α rc S : ℝ) (Ω : ℝ × ℝ) (v ξ q ρ : ℝ → ℝ) (k : C(Transverse, ℝ))
    (φ : ℝ → ℝ) : ℝ × Transverse → BallVector :=
  joinedBallScalarCollarTest S fun z =>
    let r := ρ z.1
    let d₀ := joinedRegularAmplitude rc ξ q r
    let A₀ := radialA α (v (ξ r))
    let H₀ := radialConjugationShift α rc (v ∘ ξ) r
    let phase := outerPhaseShift (ballPhysicalTorusVelocity Ω ε) (-H₀)
    k (z.2.1 - phase, z.2.2) • ![d₀ * φ r,
      -(radialConjugationShiftRate α (v (ξ r))) * (d₀ * φ r / A₀),
      d₀ / A₀ * (deriv φ r + radialConjugationLogRate α (ξ r) * φ r)]

/-- One continuous linear test of the native ball energy recovers the ball
part of the weak radial derivative on every shooting mode. -/
theorem exists_joinedBallWeakDerivativePairing
    (hε : ε ≠ 0) (hS : S ≠ 0) (hR : 0 < R) (ha : a < c.xc)
    (hP : ∀ x ∈ Icc a c.xc, DifferentiableAt ℝ c.P x ∧ c.P x ≠ 0)
    (hs : 0 < s) (hsc : s < rc) (hξs : 0 < ξ s) (hξc : ξ rc = R)
    (hξ : ContDiff ℝ ∞ ξ) (hv : ContDiff ℝ ∞ v) (hq : ContDiff ℝ ∞ q)
    (hmap : MapsTo ξ (Icc 0 rc) (Icc (-R) R))
    (hden : ∀ x ∈ Icc (-R) R, 1 - v x ^ 2 ≠ 0)
    (hA : ∀ x ∈ Icc (-R) R, radialA α (v x) ≠ 0)
    (hh : ∀ i, ContDiffOn ℝ ∞ (h i) (Icc (-R) R))
    (hclock : ∀ r ∈ Icc s rc, HasDerivAt ξ (A r) r)
    (hq' : ∀ r ∈ Icc s rc, q r = (1 - A r) * Real.coth (ξ r) + A r - radialConjugationB α)
    (hξmap : MapsTo ξ (Icc s rc) (Icc (ξ s) R))
    {ρ : ℝ → ℝ} (hρ : ContinuousOn ρ (Icc (ξ s) R))
    (hρmap : MapsTo ρ (Icc (ξ s) R) (Icc s rc)) (hρξ : ∀ r ∈ Icc s rc, ρ (ξ r) = r)
    (k : C(Transverse, ℝ)) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    let Kb := joinedBallWeakDerivativeTestVector ε α rc S Ω v ξ q ρ k φ
    ∃ hk : ContinuousOn Kb (Icc (ξ s) R ×ˢ univ), ∀ i,
      let Lk := (innerSL ℝ (ContinuousMap.toLp 2 (joinedAngularArea S • outerTransverseMeasure)
        ℝ k)).comp (joinedShellModalSlice S (m i) (hY i).continuous)
      joinedBallCollarEnergyPairing hξs.le hk (joinedPhysicalFiniteEnergy f hY {i} hR ha hP) =
        Lk (∫ r in s..rc, B[i] r * ((deriv φ r : ℝ) : ℂ) +
          derivWithin B[i] (Icc 0 rc) r * (φ r : ℂ)) := by
  intro Kb
  have hrc := hs.trans hsc
  have hsR := (hξmap (show rc ∈ Icc s rc from ⟨hsc.le, le_rfl⟩)).1.trans_eq hξc
  have hsub : Icc s rc ⊆ Icc 0 rc := Icc_subset_Icc_left hs.le
  have hH : ContDiff ℝ ∞ H := contDiff_radialConjugationShift (hv.comp hξ)
  have hσ : Continuous σ :=
    (continuous_outerPhaseShift _).comp hH.continuous.neg
  have hd := (contDiff_joinedRegularAmplitude (rc := rc) hξ hq).continuous
  have hvξ := (hv.comp hξ).continuous
  have hT : Continuous T := (hvξ.const_mul _).sub continuous_const
  have hAc : ContinuousOn A (Icc s rc) :=
    (continuousOn_const.sub ((hvξ.pow 2).const_mul _).continuousOn).div
      (continuousOn_const.sub (hvξ.pow 2).continuousOn) (fun r hr => hden _ (hmap (hsub hr)))
  have hAn (r : ℝ) (hr : r ∈ Icc s rc) : A r ≠ 0 := hA _ (hmap (hsub hr))
  have hL : ContinuousOn L (Icc s rc) := by
    unfold radialConjugationLogRate
    simp only [Real.coth_eq_cosh_div_sinh]
    exact (((Real.continuous_cosh.comp hξ.continuous).continuousOn).div
      (Real.continuous_sinh.comp hξ.continuous).continuousOn
      (fun r hr => (Real.sinh_pos_iff.mpr (hξs.trans_le (hξmap hr).1)).ne')).sub continuousOn_const
  let wc := fun r : ℝ => ![d r * φ r, -(T r) * (d r * φ r / A r),
    d r / A r * (deriv φ r + L r * φ r)]
  let shiftTest := fun z : ℝ × Transverse => k (z.2.1 - σ (ρ z.1), z.2.2)
  let w := fun z : ℝ × Transverse => shiftTest z • wc (ρ z.1)
  have hwc (j : Fin 3) : ContinuousOn (fun r => wc r j) (Icc s rc) := by
    fin_cases j
    · exact (hd.mul hφ.continuous).continuousOn
    · exact hT.continuousOn.neg.mul ((hd.mul hφ.continuous).continuousOn.div hAc hAn)
    · exact (hd.continuousOn.div hAc hAn).mul
        ((hφ.continuous_deriv le_rfl).continuousOn.add (hL.mul hφ.continuous.continuousOn))
  have hρz : ContinuousOn (fun z : ℝ × Transverse => ρ z.1) (Icc (ξ s) R ×ˢ univ) :=
    hρ.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have hρzm : MapsTo (fun z : ℝ × Transverse => ρ z.1) (Icc (ξ s) R ×ˢ univ) (Icc s rc) :=
    fun _ hz => hρmap hz.1
  have hkshift : ContinuousOn shiftTest (Icc (ξ s) R ×ˢ univ) :=
    k.continuous.comp_continuousOn
      (((continuous_fst.comp continuous_snd).continuousOn.sub (hσ.comp_continuousOn hρz)).prodMk
        (continuous_snd.comp continuous_snd).continuousOn)
  have hw (j : Fin 3) : ContinuousOn (fun z => w z j) (Icc (ξ s) R ×ˢ univ) :=
    hkshift.mul ((hwc j).comp hρz hρzm)
  have htest := continuousOn_joinedBallScalarCollarTest (S := S) hξs hw
  dsimp only [Kb, joinedBallWeakDerivativeTestVector]
  apply Exists.intro htest
  intro i
  let Lk := (innerSL ℝ (ContinuousMap.toLp 2 (joinedAngularArea S • outerTransverseMeasure)
    ℝ k)).comp (joinedShellModalSlice S (m i) (hY i).continuous)
  rw [joinedBallCollarEnergyPairing_scalar_singleton f hY hS hR ha hP hξs htest i]
  let F := fun z : ℝ × Transverse =>
    w z 0 * matchedTorusPair (m i) z.2.1 (Y i z.2.2) (J i z.1) +
    w z 1 * matchedTorusPair (m i) z.2.1 (Y i z.2.2) (V i z.1) +
    w z 2 * matchedTorusPair (m i) z.2.1 (Y i z.2.2) (P i z.1)
  have hphys : Icc (ξ s) R ⊆ Icc (-R) R := Icc_subset_Icc_left ((neg_nonpos.mpr hR.le).trans hξs.le)
  have hp : ContinuousOn (P i) (Icc (ξ s) R) :=
    (Complex.continuous_ofReal.pow _).continuousOn.mul
      ((HasDerivWithinAt.continuousOn (f i).regular.hasDerivWithinAt_position).mono hphys)
  have hj : ContinuousOn (J i) (Icc (ξ s) R) :=
    (((Complex.continuous_ofReal.pow _).const_mul _).continuousOn.mul
      ((HasDerivWithinAt.continuousOn (f i).regular.hasDerivWithinAt_position).mono hphys)).add
      ((Complex.continuous_ofReal.pow _).continuousOn.mul ((f i).regular.continuous_velocity.mono hphys))
  have hF : ContinuousOn F (Icc (ξ s) R ×ˢ univ) :=
    (((hw 0).mul (continuousOn_matchedTorusPair_transverse hj _ (hY i).continuous)).add
      ((hw 1).mul (continuousOn_matchedTorusPair_transverse (hp.const_mul _) _ (hY i).continuous))).add
      ((hw 2).mul (continuousOn_matchedTorusPair_transverse hp _ (hY i).continuous))
  change (∫ z, F z ∂((volume.restrict (Ioc (ξ s) R)).prod
    (joinedAngularArea S • outerTransverseMeasure))) = _
  rw [← integral_ball_collar_clock_change (joinedAngularArea S) hsc.le hsR
    hξ.continuous.continuousOn hAc hξmap rfl hξc
    (fun r hr => hclock r (Ioo_subset_Icc_self hr)) hσ.continuousOn hF]
  let C := fun r => B[i] r * ((deriv φ r : ℝ) : ℂ) + derivWithin B[i] (Icc 0 rc) r * (φ r : ℂ)
  have hB := (f i).contDiffOn_ballClockAmplitude hR hv hden hA (hh i) hξ hq hH hmap
  have hU := (contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc hrc)).mp hB |>.2
  have hC : ContinuousOn C (Icc s rc) :=
    ((hB.continuousOn.mono hsub).mul
      (Complex.continuous_ofReal.comp (hφ.continuous_deriv le_rfl)).continuousOn).add
      ((hU.continuousOn.mono hsub).mul (Complex.continuous_ofReal.comp hφ.continuous).continuousOn)
  let G := fun z : ℝ × Transverse => k z.2 * matchedTorusPair (m i) z.2.1 (Y i z.2.2) (C z.1)
  have hG : ContinuousOn G (Icc s rc ×ˢ univ) :=
    (k.continuous.comp continuous_snd).continuousOn.mul
      (continuousOn_matchedTorusPair_transverse hC _ (hY i).continuous)
  have hweak : (∫ z : ℝ × Transverse, A z.1 * F (ξ z.1, z.2.1 + σ z.1, z.2.2)
      ∂((volume.restrict (Ioc s rc)).prod (joinedAngularArea S • outerTransverseMeasure))) =
      ∫ z, G z ∂((volume.restrict (Ioc s rc)).prod (joinedAngularArea S • outerTransverseMeasure)) := by
    apply integral_congr_ae
    filter_upwards [joined_strip_ae_mem s rc (joinedAngularArea S)] with z hz
    have hr := Ioc_subset_Icc_self hz
    change _ = k z.2 * matchedTorusPair (m i) z.2.1 (Y i z.2.2) (C z.1)
    rw [show C z.1 = B[i] z.1 * ((deriv φ z.1 : ℝ) : ℂ) +
      derivWithin B[i] (Icc 0 rc) z.1 * (φ z.1 : ℂ) from rfl,
      ball_weak_derivative_integrand f hε hrc hq.continuous hvξ hmap (hsub hr)
        (hξs.trans_le (hξmap hr).1).ne' (hclock _ hr) (hq' _ hr)]
    simp only [F, w, wc, shiftTest, hρξ _ hr, add_sub_cancel_right, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
    field_simp [hAn _ hr]
    ring
  rw [hweak, integral_prod _ (joined_compact_strip_integrable (joinedAngularArea S) hG)]
  change (∫ r in Ioc s rc, ∫ z : Transverse, G (r, z)
    ∂(joinedAngularArea S • outerTransverseMeasure)) = Lk (∫ r in s..rc, C r)
  rw [← intervalIntegral.integral_of_le hsc.le, ← Lk.intervalIntegral_comp_comm
    (hC.intervalIntegrable_of_Icc hsc.le)]
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only [Lk]
  rw [ContinuousLinearMap.comp_apply, innerSL_apply_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) (joinedAngularArea S • outerTransverseMeasure) k, joinedShellModalSlice_ae_eq S (m i) (hY i).continuous (C r)] with z hz hm
  simp only [G, Real.inner_apply, hz, hm]

end BallClock

section JoinedClock

variable {ε ℓ α a rc s t T : ℝ} {v ξ q : ℝ → ℝ} {ι : Type*}
  {m : ι → ℤ × ℤ} {Ω : ℝ × ℝ} {l : ι → ℕ} {Y : ι → Space → ℝ} {h g : ι → ℝ → ℂ}

local notation "c" => radialOuterCoefficients ε ℓ α v
local notation "R" => radialXi α (ε ^ 2 * ℓ) (radialCut ε)
local notation "S" => radialOuterRadius ε ℓ α
local notation "X" => radialOuterCoordinate ε α (ε ^ 2 * ℓ) ξ
local notation "A" => (fun r => radialA α (v (ξ r)))
local notation "H" => radialConjugationShift α rc (v ∘ ξ)

/-- For a common-clock radial test and a continuous transverse test, the sum
of the native ball and shell energy pairings vanishes on every separated shoot. -/
theorem PhysicalJoinedCollarData.exists_joinedPhysicalWeakDerivativePairing
    (data : PhysicalJoinedCollarData ε ℓ α v)
    (f : ∀ i, PhysicalJoinedDirichletMode ε α a R (radialCut ε) S v c
      (m i) Ω (l i) (Y i) (h i) (g i))
    (hY : ∀ i, ContDiff ℝ ∞ (Y i))
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1)
    (ha : a < (c).xc)
    (hP : ∀ x ∈ Icc a (c).xc, DifferentiableAt ℝ (c).P x ∧ (c).P x ≠ 0)
    (hS : S ≠ 0)
    (hs : 0 < s) (hsc : s < rc) (hct : rc < t) (ht : t < T)
    (hξ : ContDiff ℝ ∞ ξ) (hξ₀ : ξ 0 = 0) (hξc : ξ rc = R)
    (hξpos : MapsTo ξ (Ioo 0 T) (Ioi 0)) (hmono : StrictMonoOn ξ (Icc 0 rc))
    (hdenClock : ∀ r ∈ Icc 0 T, 1 - v (ξ r) ^ 2 ≠ 0)
    (hclock : ∀ r ∈ Ioo 0 T, HasDerivAt ξ (A r) r)
    (hq : ContDiff ℝ ∞ q)
    (hq' : ∀ r ∈ Ioc 0 rc,
      q r = (1 - A r) * Real.coth (ξ r) + A r - radialConjugationB α)
    (hh : ∀ i, ContDiffOn ℝ ∞ (h i) (Icc (-R) R))
    (hg : ∀ i, ContinuousOn (g i) (Icc a (c).xc))
    (hphysical : ∀ r ∈ Icc rc t, 1 / 2 ≤ radialKappa α (ε ^ 2 * ℓ) (ξ r))
    (hau : a ≤ X t) (hub : X t ≤ (c).xc)
    (hX : MapsTo X (Icc rc t) (Icc (X t) (c).xc))
    {ρb ρs : ℝ → ℝ}
    (hρb : ContinuousOn ρb (Icc (ξ s) R))
    (hρbmap : MapsTo ρb (Icc (ξ s) R) (Icc s rc))
    (hρbξ : ∀ r ∈ Icc s rc, ρb (ξ r) = r)
    (hρs : ContinuousOn ρs (Icc (X t) (c).xc))
    (hρsX : ∀ r ∈ Icc rc t, ρs (X r) = r)
    (k : C(Transverse, ℝ)) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφs : φ s = 0) (hφt : φ t = 0) :
    let k₀ := fun x => (deriv φ (ρs x) / (2 * (c).P x / ε)) •
      ContinuousMap.toLp 2 (joinedAngularArea S • outerTransverseMeasure) ℝ k
    let k₁ := fun x => (-φ (ρs x)) • ContinuousMap.toLp 2 (joinedAngularArea S • outerTransverseMeasure) ℝ k
    let Kb := joinedBallWeakDerivativeTestVector ε α rc S Ω v ξ q ρb k φ
    ∃ (hKb : ContinuousOn Kb (Icc (ξ s) R ×ˢ univ))
      (hk₀ : ContinuousOn k₀ (Icc (X t) (c).xc)) (hk₁ : ContinuousOn k₁ (Icc (X t) (c).xc)),
      ∀ i,
        let E := joinedPhysicalFiniteEnergy f hY {i} data.radius_pos ha hP
        joinedBallCollarEnergyPairing (hξpos ⟨hs, hsc.trans (hct.trans ht)⟩).le hKb E + (joinedShellCollarEnergyPairing 0 hau hk₀ E +
          joinedShellCollarEnergyPairing 1 hau hk₁ E) = 0 := by
  intro k₀ k₁ Kb
  have hrc := hs.trans hsc
  have hrcT := hct.trans ht
  have hleft : Icc s rc ⊆ Ioo 0 T := fun _ hr => ⟨hs.trans_le hr.1, hr.2.trans_lt hrcT⟩
  have hright : Icc rc t ⊆ Ioo 0 T := fun _ hr => ⟨hrc.trans_le hr.1, hr.2.trans_lt ht⟩
  have hmap : MapsTo ξ (Icc 0 rc) (Icc (-R) R) := by
    intro r hr
    have h0 := hmono.monotoneOn ⟨le_rfl, hrc.le⟩ hr hr.1
    have h1 := hmono.monotoneOn hr ⟨hrc.le, le_rfl⟩ hr.2
    rw [hξ₀] at h0
    rw [hξc] at h1
    exact ⟨(neg_nonpos.mpr data.radius_pos.le).trans h0, h1⟩
  have hξmap : MapsTo ξ (Icc s rc) (Icc (ξ s) R) := by
    intro r hr
    have hrs : r ∈ Icc 0 rc := ⟨hs.le.trans hr.1, hr.2⟩
    exact ⟨hmono.monotoneOn ⟨hs.le, hsc.le⟩ hrs hr.1, (hmap hrs).2⟩
  have hcoeff := physical_clock_coefficient_bounds hα hα₁ data.slope_odd data.slope_bounds
  obtain ⟨hKb, hb⟩ := exists_joinedBallWeakDerivativePairing f hY hε.ne' hS
    data.radius_pos ha hP hs hsc (hξpos ⟨hs, hsc.trans hrcT⟩) hξc hξ data.slope_smooth hq hmap
    (fun x _ => (hcoeff x).1.ne') (fun x _ => (hcoeff x).2.1.ne') hh
    (fun r hr => hclock r (hleft hr)) (fun r hr => hq' r ⟨hs.trans_le hr.1, hr.2⟩)
    hξmap hρb hρbmap hρbξ k hφ
  let κ := ContinuousMap.toLp 2 (joinedAngularArea S • outerTransverseMeasure) ℝ k
  have hsub : Icc (X t) (c).xc ⊆ Icc a (c).xc := Icc_subset_Icc_left hau
  have hPc : ContinuousOn (c).P (Icc (X t) (c).xc) :=
    fun x hx => (hP x (hsub hx)).1.continuousAt.continuousWithinAt
  have hD (x : ℝ) (hx : x ∈ Icc (X t) (c).xc) : 2 * (c).P x / ε ≠ 0 :=
    div_ne_zero (mul_ne_zero two_ne_zero (hP x (hsub hx)).2) hε.ne'
  have hdφ := hφ.continuous_deriv le_rfl
  have hk₀ : ContinuousOn k₀ (Icc (X t) (c).xc) :=
    ((hdφ.comp_continuousOn hρs).div ((hPc.const_mul 2).div_const ε) hD).smul continuousOn_const
  have hk₁ : ContinuousOn k₁ (Icc (X t) (c).xc) :=
    (hφ.continuous.comp_continuousOn hρs).neg.smul continuousOn_const
  have hshell (i : ι) :
      let F := joinedPhysicalFiniteEnergy f hY {i} data.radius_pos ha hP
      let L := (innerSL ℝ κ).comp (joinedShellModalSlice S (m i) (hY i).continuous)
      joinedShellCollarEnergyPairing 0 hau hk₀ F + joinedShellCollarEnergyPairing 1 hau hk₁ F =
        L (∫ r in rc..t, (f i).shellAmplitude (X r) * ((deriv φ r : ℝ) : ℂ) +
          ((-2 / ε : ℝ) : ℂ) * (f i).shellFlux (X r) * ((φ r : ℝ) : ℂ)) := by
    intro F L
    unfold joinedShellCollarEnergyPairing
    rw [joinedShellEnergyPairing_value_singleton, joinedShellEnergyPairing_radial_singleton,
      integral_shell_collar_inner hau hub, integral_shell_collar_inner hau hub]
    let G₀ := fun x => (deriv φ (ρs x) / (2 * (c).P x / ε)) • (f i).shellAmplitude x
    let G₁ := fun x => (-φ (ρs x)) • ((f i).shellFlux x / ((c).P x : ℂ))
    have hg₀ : ContinuousOn G₀ (Icc (X t) (c).xc) :=
      ((hdφ.comp_continuousOn hρs).div ((hPc.const_mul 2).div_const ε) hD).smul
        ((f i).smoothShell.continuousOn.mono hsub)
    have hg₁ : ContinuousOn G₁ (Icc (X t) (c).xc) :=
      (hφ.continuous.comp_continuousOn hρs).neg.smul
        (((f i).smoothFlux.continuousOn.mono hsub).div
          (Complex.continuous_ofReal.comp_continuousOn hPc)
          (fun x hx => Complex.ofReal_ne_zero.mpr (hP x (hsub hx)).2))
    have he₀ : (∫ x in X t..(c).xc, ⟪k₀ x,
        joinedShellModalSlice S (m i) (hY i).continuous ((f i).shellAmplitude x)⟫) =
        ∫ x in X t..(c).xc, L (G₀ x) := by
      apply intervalIntegral.integral_congr
      intro x _
      simp only [k₀, L, G₀, ContinuousLinearMap.comp_apply, map_smul, innerSL_apply_apply,
        real_inner_smul_left, smul_eq_mul, κ]
    have he₁ : (∫ x in X t..(c).xc, ⟪k₁ x,
        joinedShellModalSlice S (m i) (hY i).continuous
          ((f i).shellFlux x / ((c).P x : ℂ))⟫) =
        ∫ x in X t..(c).xc, L (G₁ x) := by
      apply intervalIntegral.integral_congr
      intro x _
      simp only [k₁, L, G₁, ContinuousLinearMap.comp_apply, map_smul, innerSL_apply_apply,
        real_inner_smul_left, smul_eq_mul, κ]
    have hg : ContinuousOn (G₀ + G₁) (Icc (X t) (c).xc) := hg₀.add hg₁
    have hchange := data.integral_clock_to_shell hε hℓ hα hα₁ hct.le hξc (fun _ hr => hξpos (hright hr)) (fun r hr => hclock r (hright hr)) hphysical
      (hg.mono hX.image_subset)
    rw [he₀, he₁, L.intervalIntegral_comp_comm (hg₀.intervalIntegrable_of_Icc hub),
      L.intervalIntegral_comp_comm (hg₁.intervalIntegrable_of_Icc hub), ← L.map_add,
      ← intervalIntegral.integral_add (hg₀.intervalIntegrable_of_Icc hub)
        (hg₁.intervalIntegrable_of_Icc hub)]
    change L (∫ x in X t..(c).xc, (G₀ + G₁) x) = _
    rw [← hchange]
    apply congrArg L
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hct.le] at hr
    have hp : ((c).P (X r) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hP _ (hsub (hX hr))).2
    have he : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
    simp only [Pi.add_apply, G₀, G₁, hρsX r hr, Complex.real_smul, Complex.ofReal_div,
      Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_neg]
    field_simp [hp, he]
  apply Exists.intro hKb
  apply Exists.intro hk₀
  apply Exists.intro hk₁
  intro i
  have hC : ContDiff ℝ 1 (fun r => (φ r : ℂ)) := Complex.ofRealCLM.contDiff.comp hφ
  have hD (r : ℝ) : deriv (fun x => (φ x : ℂ)) r = ((deriv φ r : ℝ) : ℂ) :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r
      (hφ.differentiable_one r).hasDerivAt).deriv
  have hweak := (data.mode_weak_clock_transmission (f i) hε hℓ hα hα₁ hs hsc hct ht
    hξ hξ₀ hξc hξpos hmono hdenClock hclock hq hq' (hh i) (hg i)
    (hX.mono_right (Icc_subset_Icc_left hau)) hphysical hC
    (by simp only [hφs, Complex.ofReal_zero]) (by simp only [hφt, Complex.ofReal_zero])).1
  simp only [hD, Function.comp_apply] at hweak
  dsimp only
  rw [hb i, hshell i, ← map_add, hweak, map_zero]

end JoinedClock

/-- A continuous bijection of closed collars has a continuous inverse on
its native interval. This supplies the coordinate inverses used by the tests. -/
theorem exists_continuousOn_collar_inverse {s t u w : ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc s t)) (hbij : BijOn f (Icc s t) (Icc u w)) :
    ∃ ρ : ℝ → ℝ, ContinuousOn ρ (Icc u w) ∧
      MapsTo ρ (Icc u w) (Icc s t) ∧ LeftInvOn ρ f (Icc s t) := by
  classical
  let : CompactSpace (Icc s t) := isCompact_iff_compactSpace.mp isCompact_Icc
  let e : Icc s t ≃ₜ Icc u w :=
    Continuous.homeoOfEquivCompactToT2 (f := hbij.equiv f) (hf.mapsToRestrict hbij.mapsTo)
  let ρ := fun x => if hx : x ∈ Icc u w then (e.symm ⟨x, hx⟩ : ℝ) else s
  apply Exists.intro ρ
  have hρ (x : Icc u w) : ρ x = (e.symm x : ℝ) := dite_eq_left x.property
  refine And.intro (continuousOn_iff_continuous_domRestrict.mpr
    ((continuous_subtypeVal.comp e.symm.continuous).congr (fun x => (hρ x).symm))) (And.intro
      (fun x hx => (hρ ⟨x, hx⟩).symm ▸ (e.symm ⟨x, hx⟩).property) (fun r hr => by
        have he : e ⟨r, hr⟩ = ⟨f r, hbij.mapsTo hr⟩ := rfl
        rw [show ρ (f r) = (e.symm ⟨f r, hbij.mapsTo hr⟩ : ℝ) from hρ ⟨f r, hbij.mapsTo hr⟩,
          ← he, e.symm_apply_apply]))

/-- The separated physical inverse takes values in the closed subspace
defined by the native common-clock radial derivative tests and the exterior trace. -/
theorem exists_joinedPhysicalSeparatedCoreWeakDerivativeInverse :
    ∀ {ε ℓ α a rc T : ℝ} {v ξ q : ℝ → ℝ}
    (_data : PhysicalJoinedCollarData ε ℓ α v)
    (_hℓ : 0 < ℓ) (_hα₁ : α < 1),
    let c := radialOuterCoefficients ε ℓ α v
    let R := radialXi α (ε ^ 2 * ℓ) (radialCut ε)
    let Rstar := radialOuterRadius ε ℓ α
    ∀
    [DecidableEq (JoinedSeparatedModeIndex R a c.xc)] {Ω : ℝ × ℝ},
    ∃ D : ℝ, 0 ≤ D ∧
    let ι := JoinedSeparatedModeIndex R a c.xc
    let m : ι → ℤ × ℤ := JoinedSeparatedModeIndex.frequency
    let l : ι → ℕ := JoinedSeparatedModeIndex.degree
    let Y : ι → Space → ℝ := JoinedSeparatedModeIndex.harmonic
    let h : ι → ℝ → ℂ := JoinedSeparatedModeIndex.ball
    let g : ι → ℝ → ℂ := JoinedSeparatedModeIndex.shell
    ∀ (f : ∀ i, PhysicalJoinedDirichletMode c.eps α a R c.K Rstar v c (m i) Ω (l i) (Y i) (h i) (g i))
    (_hε : 0 < c.eps)
    (_hα : 0 < α) (hR : 0 < R) (_hc : rc ∈ Ioo 0 T)
    (hv : ContDiff ℝ ∞ v) (_ho : Function.Odd v)
    (_hξ : ContDiff ℝ ∞ ξ) (_hξ₀ : ξ 0 = 0) (_hξc : ξ rc = R)
    (_hξpos : MapsTo ξ (Ioo 0 T) (Ioi 0)) (_hmono : StrictMonoOn ξ (Icc 0 rc))
    (_hmap : MapsTo ξ (Icc 0 rc) (Icc (-R) R))
    (hden : ∀ x ∈ Icc (-R) R, 1 - v x ^ 2 ≠ 0)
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
    (hP₀ : ∀ x ∈ Icc a c.xc, c.P x ≠ 0)
    (hPs : ∀ x ∈ Icc a c.xc, ContDiffAt ℝ 1 c.P x)
    (_hbs : ∀ x ∈ Icc a c.xc, ContDiffAt ℝ 1 c.b x)
    (_hcs : ∀ x ∈ Icc a c.xc, ContDiffAt ℝ 1 c.q x)
    (_hPclock : c.P c.xc = c.K * radialA α (v R))
    (_hRstar : 0 < Rstar)
    (_ystar : UnitSphere) {gap c₀ a₀ Cρ Lψ : ℝ} {ψ γ₀ : ℝ → ℝ}
    (_hψs : ContDiff ℝ ∞ ψ) (_hγs : ContDiff ℝ ∞ γ₀),
    let hY : ∀ i : ι, IsSolidHarmonic (l i) (Y i) := fun i => i.isSolidHarmonic
    let hh : ∀ i : ι, ContDiffOn ℝ ∞ (h i) (Icc (-R) R) := fun i => i.ball_smooth_even.1
    let hgS : ∀ i : ι, ContinuousOn (g i) (Icc a c.xc) := fun i => i.shell_continuous.continuousOn
    let A := fun r => radialA α (v (ξ r))
    let b := localizedBallCoefficients α ξ A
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
    let hP := fun x (hx : x ∈ Icc a c.xc) => ⟨(hPs x hx).differentiableAt_one, hP₀ x hx⟩
    let energy := fun i => joinedPhysicalFiniteEnergy f (fun i => (hY i).contDiff) {i} hR ha hP
    let source := joinedPhysicalModeSource (S := Rstar) m l Y h g
      (fun i => (hY i).contDiff.continuous)
      (contDiffOn_ballForcing_radialA (α := α) hv hden).continuousOn
      (fun i => (hh i).continuousOn.mono
        (fun _ hx => ⟨(neg_nonpos.mpr hR.le).trans hx.1, hx.2⟩)) hgS
    let C := 32 + Real.exp 2 + a₀⁻¹ + Cρ
    let L := 32 * Cρ * √3 * (9 * (2 * c₀)⁻¹ + 1) * C ^ 3
    let M := (64 * C ^ 3 + 14) * (8 * (L + 2)) * ε ^ (-51 : ℝ)
    let E := JoinedPhysicalModalL2 R a c.xc Rstar
    let Src := JoinedL2Source R a c.xc Rstar 1 1
    let trace := joinedPhysicalModalTrace (R := R) (S := Rstar) ha
    ∀ {s t : ℝ} (hs : 0 < s) (hsc : s < rc) (hct : rc < t) (ht : t < T),
    let X := radialOuterCoordinate ε α (ε ^ 2 * ℓ) ξ
    ∀ (_hphysical : ∀ r ∈ Icc rc t, 1 / 2 ≤ radialKappa α (ε ^ 2 * ℓ) (ξ r))
      (hau : a ≤ X t) (_hub : X t ≤ c.xc)
      (_hX : MapsTo X (Icc rc t) (Icc (X t) c.xc))
      {ρb ρs : ℝ → ℝ}
      (_hρb : ContinuousOn ρb (Icc (ξ s) R))
      (_hρbmap : MapsTo ρb (Icc (ξ s) R) (Icc s rc))
      (_hρbξ : ∀ r ∈ Icc s rc, ρb (ξ r) = r)
      (_hρs : ContinuousOn ρs (Icc (X t) c.xc))
      (_hρsX : ∀ r ∈ Icc rc t, ρs (X r) = r)
      {J : Type*} (k : J → C(Transverse, ℝ)) (φ : J → ℝ → ℝ)
      (_hφ : ∀ j, ContDiff ℝ 1 (φ j)) (_hφs : ∀ j, φ j s = 0) (_hφt : ∀ j, φ j t = 0),
      let k₀ := fun j x => (deriv (φ j) (ρs x) / (2 * c.P x / ε)) •
        ContinuousMap.toLp 2 (joinedAngularArea Rstar • outerTransverseMeasure) ℝ (k j)
      let k₁ := fun j x => (-φ j (ρs x)) •
        ContinuousMap.toLp 2 (joinedAngularArea Rstar • outerTransverseMeasure) ℝ (k j)
      let Kb := fun j => joinedBallWeakDerivativeTestVector ε α rc Rstar Ω v ξ q ρb (k j) (φ j)
      ∃ (hb : ∀ j, ContinuousOn (Kb j) (Icc (ξ s) R ×ˢ univ))
        (hk₀ : ∀ j, ContinuousOn (k₀ j) (Icc (X t) c.xc))
        (hk₁ : ∀ j, ContinuousOn (k₁ j) (Icc (X t) c.xc)),
        let test : J → E →L[ℝ] ℝ := fun j =>
          joinedBallCollarEnergyPairing (R := R) (a := a) (b := c.xc) (S := Rstar) (_hξpos ⟨hs, hsc.trans (hct.trans ht)⟩).le (hb j) +
          (joinedShellCollarEnergyPairing (R := R) (a := a) (b := c.xc) (S := Rstar) 0 hau (hk₀ j) +
            joinedShellCollarEnergyPairing (R := R) (a := a) (b := c.xc) (S := Rstar) 1 hau (hk₁ j))
        ∃ G : Src →L[ℝ] joinedDirichletEnergy test trace,
          ‖G‖ ≤ M ∧
          ∀ w, (G (joinedModalSuperposition source w) : E) = joinedModalSuperposition energy w := by
  intro ε ℓ α a rc T v ξ q data hℓ hα₁ c R Rstar inst Ω
  obtain ⟨D, hD, hBase⟩ := exists_joinedPhysicalSeparatedCoreInverse (α := α) (a := a)
    (R := R) (Rstar := Rstar) (rc := rc) (T := T) (v := v) (ξ := ξ) (q := q) (c := c) (Ω := Ω)
  apply Exists.intro D
  apply And.intro hD
  intro ι m l Y h g f hε hα hR hc hv ho hξ hξ₀ hξc hξpos hmono hmap hden hA
    hdenClock hclock hode hqs hq ha hP₀ hPs hbs hcs hPclock hRstar ystar gap c₀ a₀ Cρ Lψ ψ γ₀
    hψs hγs hY hh hgS A b d hε₂ hlog hlam hK hsmall hlength hk hBmatch hbb hPP hP' hb' hgap
    hgap' hqbulk hsk hBc hCb hQc hαsmall hc₀ hPc hξtwo hclockAll hApos hAb hcenter ha₀ hAlow
    hψmono hψrange hψzero hψone hLψ hψL hψ₂L hγmono hγzero hγtail hstrip hCρ hweight
    hsmallPot hsmallZ hsmallD hP energy source C L M E Src trace
    s t hs hsc hct ht X hphysical hau hub hX ρb ρs hρb hρbmap hρbξ hρs hρsX J k φ hφ hφs hφt
    k₀ k₁ Kb
  have hread (j : J) := data.exists_joinedPhysicalWeakDerivativePairing f
    (fun i => (hY i).contDiff) hε hℓ hα hα₁ ha hP hRstar.ne'
    hs hsc hct ht hξ hξ₀ hξc hξpos hmono hdenClock hclock hqs hq hh hgS
    hphysical hau hub hX hρb hρbmap hρbξ hρs hρsX (k j) (hφ j) (hφs j) (hφt j)
  choose hKb hk₀ hk₁ hreadback using hread
  apply Exists.intro hKb
  apply Exists.intro hk₀
  apply Exists.intro hk₁
  intro test
  obtain ⟨_, _, hext⟩ := hBase f hε hα hR hc hv ho hξ hξ₀ hξc hξpos hmono hmap hden hA
    hdenClock hclock hode hqs hq ha hP₀ hPs hbs hcs hPclock hRstar ystar hψs hγs
    hε₂ hlog hlam hK hsmall hlength hk hBmatch hbb hPP hP' hb' hgap hgap' hqbulk hsk hBc hCb hQc
    hαsmall hc₀ hPc hξtwo hclockAll hApos hAb hcenter ha₀ hAlow hψmono hψrange hψzero hψone hLψ
    hψL hψ₂L hγmono hγzero hγtail hstrip hCρ hweight hsmallPot hsmallZ hsmallD
  have htest (i : ι) (j : J) : test j (energy i) = 0 := hreadback j i
  obtain ⟨G, hG, hagree, _⟩ := hext test (fun e : Empty => e.elim)
    (fun e : Empty => e.elim) htest (fun _ e => e.elim)
  exact ⟨G, hG, hagree⟩

end NLW
