module

public import NLW.Radial.JoinedPhysicalModalReadback

import all NLW.Radial.JoinedPhysicalModalReadback
import all NLW.Radial.JoinedPhysicalCoreLinear
import all NLW.Radial.JoinedPhysicalCompletion
import all NLW.Radial.OuterAverage
import NLW.Angular.SphericalGreen
import NLW.Angular.SpectralDecay

/-! # Native weak equation on the joined physical collar -/

public section

open MeasureTheory Set
open scoped ContDiff ENNReal NNReal Interval RealInnerProductSpace

namespace NLW

local notation "Tr" => OuterTorus × UnitSphere

private local instance : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

/-- A continuous phase test times the restriction of an ambient sphere test. -/
@[expose] noncomputable def joinedProductTest (k : C(OuterTorus, ℝ)) (K : Space → ℝ)
    (hK : Continuous K) : C(Tr, ℝ) :=
  ⟨fun z => k z.1 * K z.2,
    (k.continuous.comp continuous_fst).mul
      (hK.comp (continuous_subtypeVal.comp continuous_snd))⟩

/-- Pairing a complex modal amplitude with a real transverse test. -/
noncomputable def joinedModalTest (S : ℝ) (k : C(Tr, ℝ)) (m : ℤ × ℤ)
    {Y : Space → ℝ} (hY : Continuous Y) : ℂ →L[ℝ] ℝ :=
  (innerSL ℝ (ContinuousMap.toLp 2 (joinedAngularArea S • outerTransverseMeasure) ℝ k)).comp
    (joinedShellModalSlice S m hY)

/-- The modal test is integration against the real Fourier reconstruction. -/
theorem joinedModalTest_apply (S : ℝ) (k : C(Tr, ℝ)) (m : ℤ × ℤ)
    {Y : Space → ℝ} (hY : Continuous Y) (z : ℂ) :
    joinedModalTest S k m hY z =
      ∫ y : Tr, k y * matchedTorusPair m y.1 (Y y.2) z
        ∂(joinedAngularArea S • outerTransverseMeasure) := by
  rw [joinedModalTest, ContinuousLinearMap.comp_apply, innerSL_apply_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2)
    (joinedAngularArea S • outerTransverseMeasure) k,
    joinedShellModalSlice_ae_eq S m hY z] with y hy hz
  simp only [Real.inner_apply, hy, hz]

private theorem matchedTorusPair_mul_sphere (m : ℤ × ℤ) (θ : OuterTorus) (y : ℝ) (z : ℂ) :
    matchedTorusPair m θ y z = matchedTorusPair m θ 1 z * y := by
  simp [matchedTorusPair, mul_comm]

private theorem joinedModalTest_product (S : ℝ) (k : C(OuterTorus, ℝ)) (m : ℤ × ℤ)
    {Y K : Space → ℝ} (hY : Continuous Y) (hK : Continuous K) (z : ℂ) :
    joinedModalTest S (joinedProductTest k K hK) m hY z =
      (joinedAngularArea S : ℝ) *
        ((∫ θ, k θ * matchedTorusPair m θ 1 z ∂outerTorusMeasure) *
         (∫ y : UnitSphere, K y * Y y ∂sphereProb)) := by
  rw [joinedModalTest_apply, integral_smul_nnreal_measure]
  congr 1
  change (∫ y : Tr, (k y.1 * K y.2) * matchedTorusPair m y.1 (Y y.2) z
    ∂(outerTorusMeasure.prod sphereProb)) = _
  trans ∫ y : Tr, (k y.1 * matchedTorusPair m y.1 1 z) * (K y.2 * Y y.2)
    ∂(outerTorusMeasure.prod sphereProb)
  · apply integral_congr_ae
    exact Filter.Eventually.of_forall fun y => by dsimp only; rw [matchedTorusPair_mul_sphere]; ring
  · exact integral_prod_mul (μ := outerTorusMeasure) (ν := sphereProb)
      (fun θ => k θ * matchedTorusPair m θ 1 z) (fun y : UnitSphere => K y * Y y)

/-- The angular Laplacian on a smooth transverse test transfers the spherical eigenvalue. -/
theorem joinedModalTest_neg_laplacian (S : ℝ) (k : C(OuterTorus, ℝ)) (m : ℤ × ℤ)
    {l : ℕ} {Y K : Space → ℝ} (hY : IsSolidHarmonic l Y) (hK : ContDiff ℝ ∞ K) (z : ℂ) :
    joinedModalTest S
        (joinedProductTest k (fun y => -sphericalLaplaceAt K y)
          (contDiff_sphericalLaplaceAt hK).continuous.neg) m hY.contDiff.continuous z =
      ((l : ℝ) * (l + 1)) * joinedModalTest S
        (joinedProductTest k K hK.continuous) m hY.contDiff.continuous z := by
  rw [joinedModalTest_product, joinedModalTest_product]
  have he (y : UnitSphere) :
      sphereLaplacian (fun x : UnitSphere => Y x) y = -((l : ℝ) * (l + 1)) * Y y := by
    rw [sphereLaplacian_restrict hY.contDiff,
      sphericalLaplaceAt_of_homogeneous hY.contDiff hY.homogeneous y, hY.laplacian_eq_zero,
      zero_sub, neg_mul]
  have hg := integral_mul_sphereLaplacian_comm hY.contDiff hK
  simp_rw [sphereLaplacian_restrict hK, he] at hg
  have hangular : (∫ y : UnitSphere, -sphericalLaplaceAt K y * Y y ∂sphereProb) =
      ((l : ℝ) * (l + 1)) * (∫ y : UnitSphere, K y * Y y ∂sphereProb) := by
    simp_rw [neg_mul, mul_comm (sphericalLaplaceAt K _), integral_neg, hg,
      show ∀ y : UnitSphere, K y * (-((l : ℝ) * (l + 1)) * Y y) =
        (-((l : ℝ) * (l + 1))) * (K y * Y y) from fun _ => by ring,
      integral_const_mul, neg_mul, neg_neg]
  rw [hangular]
  ring

/-- A phase derivative can be transferred to the Fourier amplitude with the opposite sign. -/
theorem joinedModalTest_phase_derivative (S : ℝ) {ε : ℝ} (hε : ε ≠ 0) (Ω : ℝ × ℝ)
    (k dk : C(OuterTorus, ℝ)) (m : ℤ × ℤ)
    (hk : ∀ θ, HasDerivAt
      (fun τ => k (θ + outerPhaseShift (ballPhysicalTorusVelocity Ω ε) τ)) (dk θ) 0)
    {Y K : Space → ℝ} (hY : Continuous Y) (hK : Continuous K) (z : ℂ) :
    joinedModalTest S (joinedProductTest k K hK) m hY
        (Complex.I * (matchedBallFrequency m Ω ε : ℂ) * z) =
      -joinedModalTest S (joinedProductTest dk K hK) m hY z := by
  rw [joinedModalTest_product, joinedModalTest_product]
  let w := Complex.I * (matchedBallFrequency m Ω ε : ℂ) * z
  have hc (u : ℂ) : Continuous (fun θ : OuterTorus => matchedTorusPair m θ 1 u) :=
    by
      unfold matchedTorusPair
      exact continuous_const.mul (continuous_const.mul
        (Complex.continuous_re.comp ((ballTimeCharacter m).continuous.mul continuous_const)))
  have hz := integral_outer_torus_derivative_eq_zero (ballPhysicalTorusVelocity Ω ε)
    (k.continuous.mul (hc z)) ((k.continuous.mul (hc w)).add ((hc z).mul dk.continuous))
    (fun θ => by
      change HasDerivAt (fun τ => k (θ + outerPhaseShift (ballPhysicalTorusVelocity Ω ε) τ) *
        matchedTorusPair m (θ + outerPhaseShift (ballPhysicalTorusVelocity Ω ε) τ) 1 z)
        (k θ * matchedTorusPair m θ 1 w + matchedTorusPair m θ 1 z * dk θ) 0
      have hd := (hk θ).fun_mul (hasDerivAt_matchedTorusPair_physicalFlow m Ω hε θ 1 z 0)
      rw [outerPhaseShift_zero, add_zero, add_comm, mul_comm (dk θ)] at hd
      exact hd)
  change (∫ θ, k θ * matchedTorusPair m θ 1 w +
    matchedTorusPair m θ 1 z * dk θ ∂outerTorusMeasure) = 0 at hz
  change (joinedAngularArea S : ℝ) *
    ((∫ θ, k θ * matchedTorusPair m θ 1 w ∂outerTorusMeasure) *
      (∫ y : UnitSphere, K y * Y y ∂sphereProb)) = _
  have hi : Integrable (fun θ => k θ * matchedTorusPair m θ 1 w) outerTorusMeasure :=
    (k.continuous.mul (hc w)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hj : Integrable (fun θ => matchedTorusPair m θ 1 z * dk θ) outerTorusMeasure :=
    ((hc z).mul dk.continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_add hi hj] at hz
  simp_rw [mul_comm (matchedTorusPair m _ 1 z)] at hz
  rw [eq_neg_of_add_eq_zero_left hz]
  ring

section BallEnergy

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

/-- One continuous linear test of the native ball energy recovers the ball
energy terms for independent clock weights on the amplitude and its radial derivative. -/
theorem exists_joinedBallClockEnergyPairing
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
    (k : C(Tr, ℝ)) {p j : ℝ → ℝ}
    (hp : ContinuousOn p (Icc s rc)) (hj : ContinuousOn j (Icc s rc)) :
    ∃ pairing : JoinedPhysicalModalL2 R a c.xc S →L[ℝ] ℝ, ∀ i,
      pairing (joinedPhysicalFiniteEnergy f hY {i} hR ha hP) =
        joinedModalTest S k (m i) (hY i).continuous
          (∫ r in s..rc, B[i] r * (p r : ℂ) +
            derivWithin B[i] (Icc 0 rc) r * (j r : ℂ)) := by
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
  let wc := fun r : ℝ => ![d r * j r, -(T r) * (d r * j r / A r),
    d r / A r * (p r + L r * j r)]
  let shiftTest := fun z : ℝ × Tr => k (z.2.1 - σ (ρ z.1), z.2.2)
  let w := fun z : ℝ × Tr => shiftTest z • wc (ρ z.1)
  have hwc (j : Fin 3) : ContinuousOn (fun r => wc r j) (Icc s rc) := by
    fin_cases j
    · exact hd.continuousOn.mul hj
    · exact hT.continuousOn.neg.mul ((hd.continuousOn.mul hj).div hAc hAn)
    · exact (hd.continuousOn.div hAc hAn).mul (hp.add (hL.mul hj))
  have hρz : ContinuousOn (fun z : ℝ × Tr => ρ z.1) (Icc (ξ s) R ×ˢ univ) :=
    hρ.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have hρzm : MapsTo (fun z : ℝ × Tr => ρ z.1) (Icc (ξ s) R ×ˢ univ) (Icc s rc) :=
    fun _ hz => hρmap hz.1
  have hkshift : ContinuousOn shiftTest (Icc (ξ s) R ×ˢ univ) :=
    k.continuous.comp_continuousOn
      (((continuous_fst.comp continuous_snd).continuousOn.sub (hσ.comp_continuousOn hρz)).prodMk
        (continuous_snd.comp continuous_snd).continuousOn)
  have hw (j : Fin 3) : ContinuousOn (fun z => w z j) (Icc (ξ s) R ×ˢ univ) :=
    hkshift.mul ((hwc j).comp hρz hρzm)
  have htest := continuousOn_joinedBallScalarCollarTest (S := S) hξs hw
  refine ⟨joinedBallCollarEnergyPairing hξs.le htest, ?_⟩
  intro i
  let Lk := joinedModalTest S k (m i) (hY i).continuous
  change _ = Lk _
  rw [joinedBallCollarEnergyPairing_scalar_singleton f hY hS hR ha hP hξs htest i]
  let F := fun z : ℝ × Tr =>
    w z 0 * matchedTorusPair (m i) z.2.1 (Y i z.2.2) (J i z.1) +
    w z 1 * matchedTorusPair (m i) z.2.1 (Y i z.2.2) (V i z.1) +
    w z 2 * matchedTorusPair (m i) z.2.1 (Y i z.2.2) (P i z.1)
  have hphys : Icc (ξ s) R ⊆ Icc (-R) R := Icc_subset_Icc_left ((neg_nonpos.mpr hR.le).trans hξs.le)
  have hposAmp : ContinuousOn (P i) (Icc (ξ s) R) :=
    (Complex.continuous_ofReal.pow _).continuousOn.mul
      ((HasDerivWithinAt.continuousOn (f i).regular.hasDerivWithinAt_position).mono hphys)
  have hradAmp : ContinuousOn (J i) (Icc (ξ s) R) :=
    (((Complex.continuous_ofReal.pow _).const_mul _).continuousOn.mul
      ((HasDerivWithinAt.continuousOn (f i).regular.hasDerivWithinAt_position).mono hphys)).add
      ((Complex.continuous_ofReal.pow _).continuousOn.mul ((f i).regular.continuous_velocity.mono hphys))
  have hF : ContinuousOn F (Icc (ξ s) R ×ˢ univ) :=
    (((hw 0).mul (continuousOn_matchedTorusPair_transverse hradAmp _ (hY i).continuous)).add
      ((hw 1).mul (continuousOn_matchedTorusPair_transverse (hposAmp.const_mul _) _ (hY i).continuous))).add
      ((hw 2).mul (continuousOn_matchedTorusPair_transverse hposAmp _ (hY i).continuous))
  change (∫ z, F z ∂((volume.restrict (Ioc (ξ s) R)).prod
    (joinedAngularArea S • outerTransverseMeasure))) = _
  rw [← integral_ball_collar_clock_change (joinedAngularArea S) hsc.le hsR
    hξ.continuous.continuousOn hAc hξmap rfl hξc
    (fun r hr => hclock r (Ioo_subset_Icc_self hr)) hσ.continuousOn hF]
  let C := fun r => B[i] r * ((p r : ℝ) : ℂ) + derivWithin B[i] (Icc 0 rc) r * (j r : ℂ)
  have hB := (f i).contDiffOn_ballClockAmplitude hR hv hden hA (hh i) hξ hq hH hmap
  have hU := (contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc hrc)).mp hB |>.2
  have hC : ContinuousOn C (Icc s rc) :=
    ((hB.continuousOn.mono hsub).mul
      (Complex.continuous_ofReal.comp_continuousOn hp)).add
      ((hU.continuousOn.mono hsub).mul (Complex.continuous_ofReal.comp_continuousOn hj))
  let G := fun z : ℝ × Tr => k z.2 * matchedTorusPair (m i) z.2.1 (Y i z.2.2) (C z.1)
  have hG : ContinuousOn G (Icc s rc ×ˢ univ) :=
    (k.continuous.comp continuous_snd).continuousOn.mul
      (continuousOn_matchedTorusPair_transverse hC _ (hY i).continuous)
  have hweak : (∫ z : ℝ × Tr, A z.1 * F (ξ z.1, z.2.1 + σ z.1, z.2.2)
      ∂((volume.restrict (Ioc s rc)).prod (joinedAngularArea S • outerTransverseMeasure))) =
      ∫ z, G z ∂((volume.restrict (Ioc s rc)).prod (joinedAngularArea S • outerTransverseMeasure)) := by
    apply integral_congr_ae
    filter_upwards [joined_strip_ae_mem s rc (joinedAngularArea S)] with z hz
    have hr := Ioc_subset_Icc_self hz
    change _ = k z.2 * matchedTorusPair (m i) z.2.1 (Y i z.2.2) (C z.1)
    rw [show C z.1 = B[i] z.1 * ((p z.1 : ℝ) : ℂ) +
      derivWithin B[i] (Icc 0 rc) z.1 * (j z.1 : ℂ) from rfl,
      ball_weak_derivative_integrand f hε hrc hq.continuous hvξ hmap (hsub hr)
        (hξs.trans_le (hξmap hr).1).ne' (hclock _ hr) (hq' _ hr)]
    simp only [F, w, wc, shiftTest, hρξ _ hr, add_sub_cancel_right, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
    field_simp [hAn _ hr]
    ring
  rw [hweak, integral_prod _ (joined_compact_strip_integrable (joinedAngularArea S) hG)]
  change (∫ r in Ioc s rc, ∫ z : Tr, G (r, z)
    ∂(joinedAngularArea S • outerTransverseMeasure)) = Lk (∫ r in s..rc, C r)
  rw [← intervalIntegral.integral_of_le hsc.le, ← Lk.intervalIntegral_comp_comm
    (hC.intervalIntegrable_of_Icc hsc.le)]
  apply intervalIntegral.integral_congr
  intro r _
  exact (joinedModalTest_apply S k (m i) (hY i).continuous (C r)).symm


end BallEnergy

section ShellEnergy

variable {ε ℓ α a rc t : ℝ} {v ξ : ℝ → ℝ} {ι : Type*}
  {m : ι → ℤ × ℤ} {Ω : ℝ × ℝ} {l : ι → ℕ} {Y : ι → Space → ℝ} {h g : ι → ℝ → ℂ}

local notation "c" => radialOuterCoefficients ε ℓ α v
local notation "R" => radialXi α (ε ^ 2 * ℓ) (radialCut ε)
local notation "S" => radialOuterRadius ε ℓ α
local notation "X" => radialOuterCoordinate ε α (ε ^ 2 * ℓ) ξ
local notation "A" => (fun r => radialA α (v (ξ r)))

/-- Native shell energy readback for independent clock weights on position and flux. -/
theorem PhysicalJoinedCollarData.exists_joinedShellClockEnergyPairing
    (data : PhysicalJoinedCollarData ε ℓ α v)
    (f : ∀ i, PhysicalJoinedDirichletMode ε α a R (radialCut ε) S v c
      (m i) Ω (l i) (Y i) (h i) (g i))
    (hY : ∀ i, ContDiff ℝ ∞ (Y i))
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1)
    (ha : a < (c).xc)
    (hP : ∀ x ∈ Icc a (c).xc, DifferentiableAt ℝ (c).P x ∧ (c).P x ≠ 0)
    (hct : rc ≤ t) (hξc : ξ rc = R)
    (hξpos : MapsTo ξ (Icc rc t) (Ioi 0))
    (hclock : ∀ r ∈ Icc rc t, HasDerivAt ξ (A r) r)
    (hphysical : ∀ r ∈ Icc rc t, 1 / 2 ≤ radialKappa α (ε ^ 2 * ℓ) (ξ r))
    (hau : a ≤ X t) (hub : X t ≤ (c).xc)
    (hX : MapsTo X (Icc rc t) (Icc (X t) (c).xc))
    {ρ : ℝ → ℝ} (hρ : ContinuousOn ρ (Icc (X t) (c).xc))
    (hρmap : MapsTo ρ (Icc (X t) (c).xc) (Icc rc t))
    (hρX : ∀ r ∈ Icc rc t, ρ (X r) = r)
    (k : C(Tr, ℝ)) {p j : ℝ → ℝ}
    (hp : ContinuousOn p (Icc rc t)) (hj : ContinuousOn j (Icc rc t)) :
    ∃ pairing : JoinedPhysicalModalL2 R a (c).xc S →L[ℝ] ℝ, ∀ i,
      pairing (joinedPhysicalFiniteEnergy f hY {i} data.radius_pos ha hP) =
        joinedModalTest S k (m i) (hY i).continuous
          (∫ r in rc..t, (f i).shellAmplitude (X r) * (p r : ℂ) +
            ((-2 / ε : ℝ) : ℂ) * (f i).shellFlux (X r) * (j r : ℂ)) := by
  let κ := ContinuousMap.toLp 2 (joinedAngularArea S • outerTransverseMeasure) ℝ k
  let p₀ := fun x => p (ρ x) / (2 * (c).P x / ε)
  let p₁ := fun x => -j (ρ x)
  have hsub := Icc_subset_Icc_left (b := (c).xc) hau
  have hPc : ContinuousOn (c).P (Icc (X t) (c).xc) :=
    fun x hx => (hP x (hsub hx)).1.continuousAt.continuousWithinAt
  have hp₀ : ContinuousOn p₀ (Icc (X t) (c).xc) :=
    (hp.comp hρ hρmap).div ((hPc.const_mul 2).div_const ε)
      (fun x hx => div_ne_zero (mul_ne_zero two_ne_zero (hP x (hsub hx)).2) hε.ne')
  have hp₁ : ContinuousOn p₁ (Icc (X t) (c).xc) := (hj.comp hρ hρmap).neg
  let k₀ := fun x => p₀ x • κ
  let k₁ := fun x => p₁ x • κ
  have hk₀ : ContinuousOn k₀ (Icc (X t) (c).xc) := hp₀.smul continuousOn_const
  have hk₁ : ContinuousOn k₁ (Icc (X t) (c).xc) := hp₁.smul continuousOn_const
  refine ⟨joinedShellCollarEnergyPairing 0 hau hk₀ + joinedShellCollarEnergyPairing 1 hau hk₁, ?_⟩
  intro i
  let L := joinedModalTest S k (m i) (hY i).continuous
  change joinedShellCollarEnergyPairing 0 hau hk₀ _ + joinedShellCollarEnergyPairing 1 hau hk₁ _ = L _
  unfold joinedShellCollarEnergyPairing
  rw [joinedShellEnergyPairing_value_singleton, joinedShellEnergyPairing_radial_singleton,
    integral_shell_collar_inner hau hub, integral_shell_collar_inner hau hub]
  let G₀ := fun x => p₀ x • (f i).shellAmplitude x
  let G₁ := fun x => p₁ x • ((f i).shellFlux x / ((c).P x : ℂ))
  have hg₀ : ContinuousOn G₀ (Icc (X t) (c).xc) :=
    hp₀.smul ((f i).smoothShell.continuousOn.mono hsub)
  have hg₁ : ContinuousOn G₁ (Icc (X t) (c).xc) :=
    hp₁.smul (((f i).smoothFlux.continuousOn.mono hsub).div
      (Complex.continuous_ofReal.comp_continuousOn hPc)
      (fun x hx => Complex.ofReal_ne_zero.mpr (hP x (hsub hx)).2))
  have he₀ : (∫ x in X t..(c).xc, ⟪k₀ x,
      joinedShellModalSlice S (m i) (hY i).continuous ((f i).shellAmplitude x)⟫) =
      ∫ x in X t..(c).xc, L (G₀ x) := by
    apply intervalIntegral.integral_congr
    intro x _
    simp only [k₀, L, G₀, joinedModalTest, ContinuousLinearMap.comp_apply, map_smul,
      innerSL_apply_apply, real_inner_smul_left, smul_eq_mul, κ]
  have he₁ : (∫ x in X t..(c).xc, ⟪k₁ x,
      joinedShellModalSlice S (m i) (hY i).continuous
        ((f i).shellFlux x / ((c).P x : ℂ))⟫) =
      ∫ x in X t..(c).xc, L (G₁ x) := by
    apply intervalIntegral.integral_congr
    intro x _
    simp only [k₁, L, G₁, joinedModalTest, ContinuousLinearMap.comp_apply, map_smul,
      innerSL_apply_apply, real_inner_smul_left, smul_eq_mul, κ]
  have hg : ContinuousOn (G₀ + G₁) (Icc (X t) (c).xc) := hg₀.add hg₁
  have hchange := data.integral_clock_to_shell hε hℓ hα hα₁ hct hξc hξpos hclock hphysical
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
  rw [uIcc_of_le hct] at hr
  have hpx : ((c).P (X r) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hP _ (hsub (hX hr))).2
  have he : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  simp only [Pi.add_apply, G₀, G₁, p₀, p₁, hρX r hr, Complex.real_smul, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_neg]
  field_simp [hpx, he]

end ShellEnergy

section SourceReadback

variable {ι : Type*} {R a b S u w : ℝ}
  {m : ι → ℤ × ℤ} {Y : ι → Space → ℝ} {F g : ι → ℝ → ℂ}
  (hY : ∀ i, Continuous (Y i))
  (hF : ∀ i, ContinuousOn (F i) (Icc 0 R))
  (hg : ∀ i, ContinuousOn (g i) (Icc a b))

private theorem collar_source_test_memLp {D : Type*} [TopologicalSpace D] [MeasurableSpace D]
    [OpensMeasurableSpace D] {μ : Measure D} [IsFiniteMeasure μ]
    {e : D → ℝ × Tr} (he : Continuous e) {u w : ℝ} {k : ℝ × Tr → ℝ}
    (hk : ContinuousOn k (Icc u w ×ˢ univ)) :
    MemLp (fun z => (Ioc u w ×ˢ univ).indicator k (e z)) 2 μ := by
  have hm : MeasurableSet (e ⁻¹' (Ioc u w ×ˢ (univ : Set Tr))) :=
    he.measurable (measurableSet_Ioc.prod MeasurableSet.univ)
  change MemLp ((e ⁻¹' (Ioc u w ×ˢ univ)).indicator (k ∘ e)) 2 μ
  rw [memLp_indicator_iff_restrict hm.nullMeasurableSet]
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hk
  have hmap : MapsTo e (e ⁻¹' (Ioc u w ×ˢ univ)) (Icc u w ×ˢ univ) :=
    fun _ hz => ⟨Ioc_subset_Icc_self hz.1, hz.2⟩
  refine MemLp.of_bound ((hk.comp he.continuousOn hmap).aestronglyMeasurable hm) C ?_
  exact (ae_restrict_mem hm).mono fun z hz => hC (e z) ⟨Ioc_subset_Icc_self hz.1, hz.2⟩

private theorem integral_collar_source {a u w S : ℝ} (hau : a ≤ u)
    {k : ℝ × Tr → ℝ} {F : ℝ × Tr → ℝ} :
    (∫ z, (Ioc u w ×ˢ univ).indicator k z * F z
      ∂((volume.restrict (Ioc a w)).prod (joinedAngularArea S • outerTransverseMeasure))) =
      ∫ z, k z * F z
        ∂((volume.restrict (Ioc u w)).prod (joinedAngularArea S • outerTransverseMeasure)) := by
  have hm : MeasurableSet (Ioc u w ×ˢ (univ : Set Tr)) :=
    measurableSet_Ioc.prod MeasurableSet.univ
  have hsub : Ioc u w ×ˢ (univ : Set Tr) ⊆ Ioc a w ×ˢ univ :=
    prod_mono (fun _ hx => ⟨hau.trans_lt hx.1, hx.2⟩) Subset.rfl
  simp_rw [← indicator_mul_left]
  rw [integral_indicator hm, Measure.restrict_prod_eq_prod_univ,
    Measure.restrict_restrict hm, inter_eq_left.mpr hsub, ← Measure.restrict_prod_eq_prod_univ]

/-- Bounded physical source tests on the two native collars, including their actual volume densities. -/
theorem exists_joinedNativeCollarSourcePairing (hS : S ≠ 0) (hu : 0 ≤ u) (hw : a ≤ w)
    {kb ks : ℝ × Tr → ℝ} (hkb : ContinuousOn kb (Icc u R ×ˢ univ))
    (hks : ContinuousOn ks (Icc w b ×ˢ univ)) :
    ∃ pairing : JoinedL2Source R a b S 1 1 →L[ℝ] ℝ, ∀ i,
      pairing (joinedPhysicalModalSource {i} S m Y F g (fun j _ => hY j)
        (fun j _ => hF j) (fun j _ => hg j)) =
        (∫ z : ℝ × Tr, kb z * (Real.sinh z.1 ^ 2 / S ^ 2 *
          matchedTorusPair (m i) z.2.1 (Y i z.2.2) (F i z.1))
          ∂((volume.restrict (Ioc u R)).prod (joinedAngularArea S • outerTransverseMeasure))) +
        ∫ z : ℝ × Tr, ks z * matchedTorusPair (m i) z.2.1 (Y i z.2.2) (g i z.1)
          ∂((volume.restrict (Ioc w b)).prod (joinedAngularArea S • outerTransverseMeasure)) := by
  let eb := fun z : BallForcingDomain R => ((z.1.1 : ℝ), z.1.2, z.2)
  let es := fun z : ShellForcingDomain a b => ((z.1.1 : ℝ), z.1.2, z.2)
  have heb : Continuous eb :=
    (continuous_subtypeVal.comp (continuous_fst.comp continuous_fst)).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  have hes : Continuous es :=
    (continuous_subtypeVal.comp (continuous_fst.comp continuous_fst)).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  let hb := collar_source_test_memLp (μ := ballForcingMeasure R 1) heb hkb
  let hs := collar_source_test_memLp (μ := shellForcingMeasure a b S 1) hes hks
  refine ⟨joinedBallSourcePairing hb + joinedShellSourcePairing hs, ?_⟩
  intro i
  let Fb := fun z : ℝ × Tr => matchedTorusPair (m i) z.2.1 (Y i z.2.2) (F i z.1)
  let Fs := fun z : ℝ × Tr => matchedTorusPair (m i) z.2.1 (Y i z.2.2) (g i z.1)
  have hfb : Continuous (Fb ∘ eb) := by
    simpa only [Fb, eb, Function.comp_def, joinedModalTrace, Finset.sum_singleton] using
      (continuous_joinedModalTrace_subtype {i} (fun j _ => hY j) (fun j _ => hF j) (m := m))
  have hfs : Continuous (Fs ∘ es) := by
    simpa only [Fs, es, Function.comp_def, joinedModalTrace, Finset.sum_singleton] using
      (continuous_joinedModalTrace_subtype {i} (fun j _ => hY j) (fun j _ => hg j) (m := m))
  let hbF := ContinuousMap.memLp (p := 2) (ballForcingMeasure R 1) ℝ ⟨Fb ∘ eb, hfb⟩
  let hsF := ContinuousMap.memLp (p := 2) (shellForcingMeasure a b S 1) ℝ ⟨Fs ∘ es, hfs⟩
  have he : joinedPhysicalModalSource {i} S m Y F g (fun j _ => hY j)
      (fun j _ => hF j) (fun j _ => hg j) =
      WithLp.toLp 1 (hbF.toLp _, hsF.toLp _) := by
    unfold joinedPhysicalModalSource
    apply congrArg (WithLp.toLp 1)
    refine Prod.ext (congrArg (ContinuousMap.toLp 2 (ballForcingMeasure R 1) ℝ) ?_)
      (congrArg (ContinuousMap.toLp 2 (shellForcingMeasure a b S 1) ℝ) ?_)
    · ext z
      simp only [ContinuousMap.coe_mk, joinedModalTrace, Finset.sum_singleton, Fb, eb,
        Function.comp_apply]
    · ext z
      simp only [ContinuousMap.coe_mk, joinedModalTrace, Finset.sum_singleton, Fs, es,
        Function.comp_apply]
  rw [he]
  change joinedBallSourcePairing hb (WithLp.toLp 1 (hbF.toLp _, hsF.toLp _)) +
    joinedShellSourcePairing hs (WithLp.toLp 1 (hbF.toLp _, hsF.toLp _)) = _
  have hbe := joinedBallSourcePairing_toLp_eq_strip
    (k := (Ioc u R ×ˢ univ).indicator kb) (f := Fb) hS hb hbF (hsF.toLp _)
  have hse := joinedShellSourcePairing_toLp_eq_strip
    (k := (Ioc w b ×ˢ univ).indicator ks) (f := Fs) hs hsF (hbF.toLp _)
  change joinedBallSourcePairing hb (WithLp.toLp 1 (hbF.toLp _, hsF.toLp _)) = _ at hbe
  change joinedShellSourcePairing hs (WithLp.toLp 1 (hbF.toLp _, hsF.toLp _)) = _ at hse
  rw [hbe, hse, integral_collar_source hw]
  congr 1
  rw [← integral_collar_source (S := S) hu (k := kb)
    (F := fun z => Real.sinh z.1 ^ 2 / S ^ 2 * Fb z)]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun _ => by ring

end SourceReadback

private theorem integral_strip_modal {s t S : ℝ} (hst : s ≤ t)
    (k : C(Tr, ℝ)) (m : ℤ × ℤ) {Y : Space → ℝ} (hY : Continuous Y)
    {F : ℝ → ℂ} (hF : ContinuousOn F (Icc s t)) :
    (∫ z : ℝ × Tr, k z.2 * matchedTorusPair m z.2.1 (Y z.2.2) (F z.1)
      ∂((volume.restrict (Ioc s t)).prod (joinedAngularArea S • outerTransverseMeasure))) =
      joinedModalTest S k m hY (∫ r in s..t, F r) := by
  have hc : ContinuousOn (fun z : ℝ × Tr =>
      k z.2 * matchedTorusPair m z.2.1 (Y z.2.2) (F z.1)) (Icc s t ×ˢ univ) :=
    (k.continuous.comp continuous_snd).continuousOn.mul
      (continuousOn_matchedTorusPair_transverse hF m hY)
  rw [integral_prod _ (joined_compact_strip_integrable (joinedAngularArea S) hc)]
  change (∫ r in Ioc s t, ∫ z : Tr, k z * matchedTorusPair m z.1 (Y z.2) (F r)
    ∂(joinedAngularArea S • outerTransverseMeasure)) = _
  simp_rw [← joinedModalTest_apply S k m hY]
  rw [← intervalIntegral.integral_of_le hst,
    (joinedModalTest S k m hY).intervalIntegral_comp_comm (hF.intervalIntegrable_of_Icc hst)]

/-- The energy part of the clock equation on one complex shooting mode.
The sign is chosen so that its negative pairs with the physical forcing. -/
@[expose] noncomputable def joinedClockEquationEnergyTerm (b : BallCoefficients)
    (ν : ℝ) (l : ℕ) (φ P U : ℝ → ℂ) (r : ℝ) : ℂ :=
  U r * deriv φ r + (-(↑(2 * b.B) + Complex.I * ↑(-2 * b.s * ν)) * U r +
    ↑((l : ℝ) * (l + 1) * b.C r + b.Q r) * P r) * φ r

private theorem integral_joined_equation_split
    {S ε u w : ℝ} {Ω : ℝ × ℝ} {m : ℤ × ℤ} {l : ℕ}
    {Y K : Space → ℝ} (hY : IsSolidHarmonic l Y) (hK : ContDiff ℝ ∞ K)
    (hε : ε ≠ 0) (k dk : C(OuterTorus, ℝ))
    (hk : ∀ θ, HasDerivAt
      (fun τ => k (θ + outerPhaseShift (ballPhysicalTorusVelocity Ω ε) τ)) (dk θ) 0)
    (b : BallCoefficients) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (huw : u ≤ w)
    (hC : ContinuousOn b.C (Icc u w)) (hQ : ContinuousOn b.Q (Icc u w))
    {P U G : ℝ → ℂ} (hP : ContinuousOn P (Icc u w))
    (hU : ContinuousOn U (Icc u w)) (hG : ContinuousOn G (Icc u w)) :
    let L := joinedModalTest S (joinedProductTest k K hK.continuous) m hY.contDiff.continuous
    let LT := joinedModalTest S (joinedProductTest dk K hK.continuous) m hY.contDiff.continuous
    let LA := joinedModalTest S (joinedProductTest k (fun y => -sphericalLaplaceAt K y)
      (contDiff_sphericalLaplaceAt hK).continuous.neg) m hY.contDiff.continuous
    let D : ℂ := ((2 * b.B : ℝ) : ℂ) + Complex.I * ((-2 * b.s * matchedBallFrequency m Ω ε : ℝ) : ℂ)
    let V := fun r => (((l : ℝ) * (l + 1) * b.C r + b.Q r : ℝ) : ℂ)
    L (∫ r in u..w, P r * (b.Q r * φ r : ℝ) + U r * (deriv φ r - 2 * b.B * φ r : ℝ)) +
      LT (∫ r in u..w, P r * (0 : ℂ) + U r * (-2 * b.s * φ r : ℝ)) +
      LA (∫ r in u..w, P r * (b.C r * φ r : ℝ) + U r * (0 : ℂ)) +
      L (∫ r in u..w, G r * (φ r : ℂ)) =
      L (∫ r in u..w, U r * (deriv φ r : ℝ) + (G r - D * U r + V r * P r) * (φ r : ℂ)) := by
  intro L LT LA D V
  have hφc := hφ.continuous.continuousOn (s := Icc u w)
  have hφd := (hφ.continuous_deriv le_rfl).continuousOn (s := Icc u w)
  let Fc := Complex.continuous_ofReal
  let F₀ := fun r => P r * ((b.Q r * φ r : ℝ) : ℂ) + U r * ((deriv φ r - 2 * b.B * φ r : ℝ) : ℂ)
  let F₁ := fun r => P r * (0 : ℂ) + U r * ((-2 * b.s * φ r : ℝ) : ℂ)
  let F₂ := fun r => P r * ((b.C r * φ r : ℝ) : ℂ) + U r * (0 : ℂ)
  let F₃ := fun r => G r * (φ r : ℂ)
  let F₄ := fun r => U r * (deriv φ r : ℝ) + (G r - D * U r + V r * P r) * (φ r : ℂ)
  have h₀ : ContinuousOn F₀ (Icc u w) := (hP.mul (Fc.comp_continuousOn (hQ.mul hφc))).add
    (hU.mul (Fc.comp_continuousOn (hφd.sub (hφc.const_mul (2 * b.B)))))
  have h₁ : ContinuousOn F₁ (Icc u w) := (hP.mul continuousOn_const).add
    (hU.mul (Fc.comp_continuousOn (hφc.const_mul (-2 * b.s))))
  have h₂ : ContinuousOn F₂ (Icc u w) := (hP.mul (Fc.comp_continuousOn (hC.mul hφc))).add
    (hU.mul continuousOn_const)
  have h₃ : ContinuousOn F₃ (Icc u w) := hG.mul (Fc.comp_continuousOn hφc)
  have h₄ : ContinuousOn F₄ (Icc u w) :=
    (hU.mul (Fc.comp_continuousOn hφd)).add
      (((hG.sub (hU.const_mul D)).add
        ((Fc.comp_continuousOn ((hC.const_mul ((l : ℝ) * (l + 1))).add hQ)).mul hP)).mul
          (Fc.comp_continuousOn hφc))
  change L (∫ r in u..w, F₀ r) + LT (∫ r in u..w, F₁ r) + LA (∫ r in u..w, F₂ r) +
    L (∫ r in u..w, F₃ r) = L (∫ r in u..w, F₄ r)
  rw [← L.intervalIntegral_comp_comm (h₀.intervalIntegrable_of_Icc huw),
    ← LT.intervalIntegral_comp_comm (h₁.intervalIntegrable_of_Icc huw),
    ← LA.intervalIntegral_comp_comm (h₂.intervalIntegrable_of_Icc huw),
    ← L.intervalIntegral_comp_comm (h₃.intervalIntegrable_of_Icc huw),
    ← L.intervalIntegral_comp_comm (h₄.intervalIntegrable_of_Icc huw)]
  have hi₀ : IntervalIntegrable (fun r => L (F₀ r)) volume u w :=
    (L.continuous.comp_continuousOn h₀).intervalIntegrable_of_Icc huw
  have hi₁ : IntervalIntegrable (fun r => LT (F₁ r)) volume u w :=
    (LT.continuous.comp_continuousOn h₁).intervalIntegrable_of_Icc huw
  have hi₂ : IntervalIntegrable (fun r => LA (F₂ r)) volume u w :=
    (LA.continuous.comp_continuousOn h₂).intervalIntegrable_of_Icc huw
  have hi₃ : IntervalIntegrable (fun r => L (F₃ r)) volume u w :=
    (L.continuous.comp_continuousOn h₃).intervalIntegrable_of_Icc huw
  rw [← intervalIntegral.integral_add hi₀ hi₁, ← intervalIntegral.integral_add (hi₀.add hi₁) hi₂,
    ← intervalIntegral.integral_add ((hi₀.add hi₁).add hi₂) hi₃]
  apply intervalIntegral.integral_congr
  intro r _
  have ht (z : ℂ) : LT z = -L (Complex.I * (matchedBallFrequency m Ω ε : ℂ) * z) := by
    dsimp only [L, LT]
    rw [joinedModalTest_phase_derivative S hε Ω k dk m hk hY.contDiff.continuous hK.continuous]
    exact neg_neg _ |>.symm
  have ha (z : ℂ) : LA z = L ((((l : ℝ) * (l + 1) : ℝ) : ℂ) * z) := by
    dsimp only [L, LA]
    rw [joinedModalTest_neg_laplacian S k m hY hK, ← smul_eq_mul, ← map_smul, Complex.real_smul]
  simp only [F₀, F₁, F₂, F₃, F₄, mul_zero, zero_add, add_zero, ht, ha, ← map_neg, ← map_add]
  apply congrArg L
  dsimp only [D, V]
  push_cast
  ring

section JoinedEquation

variable {ε ℓ α a rc s t T : ℝ} {v ξ q : ℝ → ℝ} {ι : Type*}
  {m : ι → ℤ × ℤ} {Ω : ℝ × ℝ} {l : ι → ℕ} {Y : ι → Space → ℝ} {h g : ι → ℝ → ℂ}

local notation "c" => radialOuterCoefficients ε ℓ α v
local notation "R" => radialXi α (ε ^ 2 * ℓ) (radialCut ε)
local notation "RS" => radialOuterRadius ε ℓ α
local notation "X" => radialOuterCoordinate ε α (ε ^ 2 * ℓ) ξ
local notation "A" => (fun r => radialA α (v (ξ r)))
local notation "H" => radialConjugationShift α rc (v ∘ ξ)
local notation "σ" => (fun r => outerPhaseShift (ballPhysicalTorusVelocity Ω ε) (-H r))
local notation "d" => joinedRegularAmplitude rc ξ q
local notation "bc" => localizedBallCoefficients α ξ A
local notation "ν" => (fun i => matchedBallFrequency (m i) Ω ε)
local notation "F" => (fun i x => (radialA α (v x) : ℂ) * (x : ℂ) ^ l i * h i x)
local notation "fB" => (fun i r => normalizedBallModeFactor α (ν i) rc v ξ r *
  ((A r : ℂ) ^ 2 * (ξ r : ℂ) ^ l i * h i (ξ r)))
local notation "fS" => (fun i r => ((4 * OuterCoefficients.P c (X r) / ε ^ 2 : ℝ) : ℂ) * g i (X r))

/-- The clock forcing tests on both collars act on the ordinary physical source space. -/
theorem PhysicalJoinedCollarData.exists_joinedClockSourcePairing [DecidableEq ι]
    (data : PhysicalJoinedCollarData ε ℓ α v)
    (hY : ∀ i, Continuous (Y i))
    (hF : ∀ i, ContinuousOn (F i) (Icc 0 R))
    (hg : ∀ i, ContinuousOn (g i) (Icc a (c).xc))
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1)
    (hS : RS ≠ 0)
    (hsc : s ≤ rc) (hct : rc ≤ t) (hξs : 0 < ξ s) (hξc : ξ rc = R)
    (hξ : ContDiff ℝ ∞ ξ) (hq : ContDiff ℝ ∞ q)
    (hA : ContinuousOn A (Icc s rc))
    (hξmap : MapsTo ξ (Icc s rc) (Icc (ξ s) R))
    (hclockb : ∀ r ∈ Icc s rc, HasDerivAt ξ (A r) r)
    (hq' : ∀ r ∈ Icc s rc, q r = (1 - A r) * Real.coth (ξ r) + A r - radialConjugationB α)
    (hξpos : MapsTo ξ (Icc rc t) (Ioi 0))
    (hclocks : ∀ r ∈ Icc rc t, HasDerivAt ξ (A r) r)
    (hphysical : ∀ r ∈ Icc rc t, 1 / 2 ≤ radialKappa α (ε ^ 2 * ℓ) (ξ r))
    (hau : a ≤ X t) (hub : X t ≤ (c).xc)
    (hX : MapsTo X (Icc rc t) (Icc (X t) (c).xc))
    {ρb ρs : ℝ → ℝ} (hρb : ContinuousOn ρb (Icc (ξ s) R))
    (hρbξ : ∀ r ∈ Icc s rc, ρb (ξ r) = r)
    (hρs : ContinuousOn ρs (Icc (X t) (c).xc))
    (hρsX : ∀ r ∈ Icc rc t, ρs (X r) = r)
    (k : C(Tr, ℝ)) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    ∃ pairing : JoinedL2Source R a (c).xc RS 1 1 →L[ℝ] ℝ, ∀ i,
      pairing (joinedPhysicalModalSource {i} RS m Y F g (fun j _ => hY j)
        (fun j _ => hF j) (fun j _ => hg j)) =
        joinedModalTest RS k (m i) (hY i)
          ((∫ r in s..rc, fB i r * (φ r : ℂ)) + ∫ r in rc..t, fS i r * (φ r : ℂ)) := by
  have hσ : Continuous σ := (continuous_outerPhaseShift _).comp
    (contDiff_radialConjugationShift (α := α) (rc := rc) (data.slope_smooth.comp hξ)).continuous.neg
  have hd := (contDiff_joinedRegularAmplitude (rc := rc) hξ hq).continuous
  let W := fun z : ℝ × Tr => d (ρb z.1) * φ (ρb z.1) *
    k (z.2.1 - σ (ρb z.1), z.2.2)
  let kb := fun z : ℝ × Tr => (RS ^ 2 / Real.sinh z.1 ^ 2) * W z
  let ks := fun z : ℝ × Tr => (2 / ε) * φ (ρs z.1) * k z.2
  have hρz : ContinuousOn (fun z : ℝ × Tr => ρb z.1) (Icc (ξ s) R ×ˢ univ) :=
    hρb.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have hW : ContinuousOn W (Icc (ξ s) R ×ˢ univ) :=
    ((hd.mul hφ).comp_continuousOn hρz).mul
      (k.continuous.comp_continuousOn
        (((continuous_fst.comp continuous_snd).continuousOn.sub (hσ.comp_continuousOn hρz)).prodMk
          (continuous_snd.comp continuous_snd).continuousOn))
  have hsinh : ContinuousOn (fun z : ℝ × Tr => Real.sinh z.1 ^ 2) (Icc (ξ s) R ×ˢ univ) :=
    ((Real.continuous_sinh.comp continuous_fst).pow 2).continuousOn
  have hkb : ContinuousOn kb (Icc (ξ s) R ×ˢ univ) :=
    (continuousOn_const.div hsinh
      (fun _ hz => pow_ne_zero _ (Real.sinh_pos_iff.mpr (hξs.trans_le hz.1.1)).ne')).mul hW
  have hρsz : ContinuousOn (fun z : ℝ × Tr => ρs z.1) (Icc (X t) (c).xc ×ˢ univ) :=
    hρs.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have hks : ContinuousOn ks (Icc (X t) (c).xc ×ˢ univ) :=
    ((hφ.comp_continuousOn hρsz).const_mul _).mul (k.continuous.comp continuous_snd).continuousOn
  obtain ⟨pairing, htest⟩ := exists_joinedNativeCollarSourcePairing hY hF hg hS hξs.le hau hkb hks
  refine ⟨pairing, fun i => ?_⟩
  rw [htest, map_add]
  congr 1
  · let N := fun z : ℝ × Tr => W z * matchedTorusPair (m i) z.2.1 (Y i z.2.2) (F i z.1)
    have hsR : ξ s ≤ R := (hξmap ⟨hsc, le_rfl⟩).1.trans_eq hξc
    have hF' := (hF i).mono (Icc_subset_Icc_left (b := R) hξs.le)
    have hN : ContinuousOn N (Icc (ξ s) R ×ˢ univ) :=
      hW.mul (continuousOn_matchedTorusPair_transverse hF' _ (hY i))
    have he : (∫ z : ℝ × Tr, kb z * (Real.sinh z.1 ^ 2 / RS ^ 2 *
        matchedTorusPair (m i) z.2.1 (Y i z.2.2) (F i z.1))
        ∂((volume.restrict (Ioc (ξ s) R)).prod (joinedAngularArea RS • outerTransverseMeasure))) =
        ∫ z, N z ∂((volume.restrict (Ioc (ξ s) R)).prod (joinedAngularArea RS • outerTransverseMeasure)) := by
      apply integral_congr_ae
      filter_upwards [joined_strip_ae_mem (ξ s) R (joinedAngularArea RS)] with z hz
      dsimp only [kb, N]
      field_simp [hS, (Real.sinh_pos_iff.mpr (hξs.trans hz.1)).ne']
    rw [he, ← integral_ball_collar_clock_change (joinedAngularArea RS) hsc hsR
      hξ.continuous.continuousOn hA hξmap rfl hξc
      (fun r hr => hclockb r (Ioo_subset_Icc_self hr)) hσ.continuousOn hN]
    have hdEq (r : ℝ) (hr : r ∈ Icc s rc) :
        d r = radialConjugationAmplitude α rc ξ r :=
      joinedRegularAmplitude_eq_radialConjugationAmplitude hr.2
        (fun _ hx => hξs.trans_le (hξmap (Icc_subset_Icc_left hr.1 hx)).1)
        (hA.mono (Icc_subset_Icc_left hr.1))
        (fun x hx => hclockb x (Icc_subset_Icc_left hr.1 hx))
        (fun x hx => hq' x (Icc_subset_Icc_left hr.1 hx))
    let C := fun r => fB i r * (φ r : ℂ)
    have hsrc (r : ℝ) (hr : r ∈ Icc s rc) :
        C r = ballToShellModeFactor (ν i) d H r * ((A r * φ r : ℝ) : ℂ) * F i (ξ r) := by
      simp only [C, normalizedBallModeFactor, ballToShellModeFactor, hdEq r hr, Complex.ofReal_mul]
      ring
    have hex := Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        (contDiff_radialConjugationShift (α := α) (rc := rc) (data.slope_smooth.comp hξ)).continuous).const_mul
          (-(Complex.I * (ν i : ℂ))))
    have hC : ContinuousOn C (Icc s rc) :=
      (((Complex.continuous_ofReal.comp hd).mul hex).continuousOn.mul
        (Complex.continuous_ofReal.comp_continuousOn (hA.mul hφ.continuousOn))).mul
        (hF'.comp hξ.continuous.continuousOn hξmap) |>.congr (fun r hr => hsrc r hr)
    rw [← integral_strip_modal hsc k (m i) (hY i) hC]
    apply integral_congr_ae
    filter_upwards [joined_strip_ae_mem s rc (joinedAngularArea RS)] with z hz
    have hr := Ioc_subset_Icc_self hz
    rw [hsrc _ hr, mul_assoc, matchedTorusPair_ballToShell (m i) Ω hε.ne',
      matchedTorusPair_real_mul]
    simp only [N, W, hρbξ _ hr, add_sub_cancel_right]
    ring
  · let G := fun x => ((2 / ε * φ (ρs x) : ℝ) : ℂ) * g i x
    have hG : ContinuousOn G (Icc (X t) (c).xc) :=
      (Complex.continuous_ofReal.comp_continuousOn
        ((hφ.comp_continuousOn hρs).const_mul _)).mul ((hg i).mono (Icc_subset_Icc_left hau))
    calc
      _ = joinedModalTest RS k (m i) (hY i) (∫ x in X t..(c).xc, G x) := by
        rw [← integral_strip_modal hub k (m i) (hY i) hG]
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun z => by
          dsimp only [ks, G]
          rw [matchedTorusPair_real_mul]
          ring
      _ = _ := by
        rw [← data.integral_clock_to_shell hε hℓ hα hα₁ hct hξc hξpos hclocks hphysical
          (hG.mono hX.image_subset)]
        apply congrArg (joinedModalTest RS k (m i) (hY i))
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le hct] at hr
        simp only [G, hρsX r hr, Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_div,
          Complex.ofReal_ofNat, Complex.ofReal_pow]
        field_simp [Complex.ofReal_ne_zero.mpr hε.ne']
        ring

/-- The native energy and source pairings satisfy the collar equation on every
separated shooting mode. The radial test may have a nonzero value at the seam. -/
theorem PhysicalJoinedCollarData.exists_joinedPhysicalWeakEquationPairing [DecidableEq ι]
    (data : PhysicalJoinedCollarData ε ℓ α v)
    (f : ∀ i, PhysicalJoinedDirichletMode ε α a R (radialCut ε) RS v c
      (m i) Ω (l i) (Y i) (h i) (g i))
    (hY : ∀ i, IsSolidHarmonic (l i) (Y i))
    (hε : 0 < ε) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1)
    (ha : a < (c).xc)
    (hP : ∀ x ∈ Icc a (c).xc, DifferentiableAt ℝ (c).P x ∧ (c).P x ≠ 0)
    (hS : RS ≠ 0)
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
    (hρsmap : MapsTo ρs (Icc (X t) (c).xc) (Icc rc t))
    (hρsX : ∀ r ∈ Icc rc t, ρs (X r) = r)
    (k dk : C(OuterTorus, ℝ))
    (hk : ∀ θ, HasDerivAt
      (fun τ => k (θ + outerPhaseShift (ballPhysicalTorusVelocity Ω ε) τ)) (dk θ) 0)
    {K : Space → ℝ} (hK : ContDiff ℝ ∞ K)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) (hφs : φ s = 0) (hφt : φ t = 0) :
    let hA := fun x => (physical_clock_coefficient_bounds hα hα₁ data.slope_odd data.slope_bounds x).1.ne'
    let source := joinedPhysicalModeSource (S := RS) m l Y h g
      (fun i => (hY i).contDiff.continuous)
      (contDiffOn_ballForcing_radialA (α := α) data.slope_smooth (fun x _ => hA x)).continuousOn
      (fun i => (hh i).continuousOn.mono (Icc_subset_Icc_left (b := R) (neg_nonpos.mpr data.radius_pos.le))) hg
    ∃ (lhs : JoinedPhysicalModalL2 R a (c).xc RS →L[ℝ] ℝ)
      (rhs : JoinedL2Source R a (c).xc RS 1 1 →L[ℝ] ℝ),
      (∀ i, lhs (joinedPhysicalFiniteEnergy f (fun i => (hY i).contDiff) {i} data.radius_pos ha hP) =
        rhs (source i)) ∧
      (∀ i, rhs (source i) = joinedModalTest RS (joinedProductTest k K hK.continuous) (m i)
        (hY i).contDiff.continuous
          ((∫ r in s..rc, fB i r * (φ r : ℂ)) + ∫ r in rc..t, fS i r * (φ r : ℂ))) ∧
      ∀ i,
        let B := (f i).ballClockAmplitude rc ξ q H
        let U := derivWithin B (Icc 0 rc)
        let P := (f i).shellAmplitude ∘ X
        let J := fun r => ((-2 / ε : ℝ) : ℂ) * (f i).shellFlux (X r)
        let term := joinedClockEquationEnergyTerm bc (ν i) (l i) (fun r => (φ r : ℂ))
        lhs (joinedPhysicalFiniteEnergy f (fun i => (hY i).contDiff) {i} data.radius_pos ha hP) =
          -joinedModalTest RS (joinedProductTest k K hK.continuous) (m i) (hY i).contDiff.continuous
            ((∫ r in s..rc, term B U r) + ∫ r in rc..t, term P J r) := by
  intro _ source
  have hrc := hs.trans hsc
  have hleft : Icc s rc ⊆ Ioo 0 T := fun _ hr => ⟨hs.trans_le hr.1, hr.2.trans_lt (hct.trans ht)⟩
  have hright : Icc rc t ⊆ Ioo 0 T := fun _ hr => ⟨hrc.trans_le hr.1, hr.2.trans_lt ht⟩
  have hclockb := fun r hr => hclock r (hleft hr)
  have hclocks := fun r hr => hclock r (hright hr)
  have hξs := hξpos ⟨hs, hsc.trans (hct.trans ht)⟩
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
  have hqleft : ∀ r ∈ Icc s rc, q r =
      (1 - A r) * Real.coth (ξ r) + A r - radialConjugationB α :=
    fun r hr => hq' r ⟨hs.trans_le hr.1, hr.2⟩
  have hcoeff := physical_clock_coefficient_bounds hα hα₁ data.slope_odd data.slope_bounds
  have hden (x : ℝ) : 1 - v x ^ 2 ≠ 0 := (hcoeff x).1.ne'
  have hAn (x : ℝ) : radialA α (v x) ≠ 0 := (hcoeff x).2.1.ne'
  have hAc : Continuous A := by
    have hvξ := (data.slope_smooth.comp hξ).continuous
    exact (continuous_const.sub ((hvξ.pow 2).const_mul _)).div
      (continuous_const.sub (hvξ.pow 2)) (fun r => hden (ξ r))
  have hSin (r : ℝ) (hr : r ∈ Icc s t) : Real.sinh (ξ r) ^ 2 ≠ 0 :=
    pow_ne_zero _ (Real.sinh_pos_iff.mpr (hξpos ⟨hs.trans_le hr.1, hr.2.trans_lt ht⟩)).ne'
  have hSinh := ((Real.continuous_sinh.comp hξ.continuous).pow 2).continuousOn (s := Icc s t)
  have hC : ContinuousOn (BallCoefficients.C bc) (Icc s t) := hAc.continuousOn.div hSinh hSin
  have hQ : ContinuousOn (BallCoefficients.Q bc) (Icc s t) :=
    ((continuousOn_const.sub hAc.continuousOn).div hSinh hSin).add continuousOn_const
  have hF : ∀ i, ContinuousOn (F i) (Icc 0 R) := fun i =>
    (((contDiffOn_ballForcing_radialA (α := α) data.slope_smooth (fun x _ => hden x)).continuousOn).mul
      (Complex.continuous_ofReal.pow _).continuousOn).mul
        ((hh i).continuousOn.mono (Icc_subset_Icc_left (b := R) (neg_nonpos.mpr data.radius_pos.le)))
  let k₀ := joinedProductTest k K hK.continuous
  let k₁ := joinedProductTest dk K hK.continuous
  let k₂ := joinedProductTest k (fun y => -sphericalLaplaceAt K y)
    (contDiff_sphericalLaplaceAt hK).continuous.neg
  let p₀ := fun r => BallCoefficients.Q bc r * φ r
  let j₀ := fun r => deriv φ r - 2 * BallCoefficients.B bc * φ r
  let j₁ := fun r => -2 * BallCoefficients.s bc * φ r
  let p₂ := fun r => BallCoefficients.C bc r * φ r
  have hp₀ := hQ.mul (hφ.continuous.continuousOn)
  have hj₀ : Continuous j₀ := (hφ.continuous_deriv le_rfl).sub (hφ.continuous.const_mul _)
  have hj₁ : Continuous j₁ := hφ.continuous.const_mul _
  have hp₂ := hC.mul (hφ.continuous.continuousOn)
  have hb := exists_joinedBallClockEnergyPairing f (fun i => (hY i).contDiff)
    hε.ne' hS data.radius_pos ha hP hs hsc hξs hξc hξ data.slope_smooth hq hmap
    (fun x _ => hden x) (fun x _ => hAn x) hh hclockb hqleft hξmap hρb hρbmap hρbξ
  have hr := data.exists_joinedShellClockEnergyPairing f (fun i => (hY i).contDiff)
    hε hℓ hα hα₁ ha hP hct.le hξc (fun _ hr => hξpos (hright hr)) hclocks hphysical
    hau hub hX hρs hρsmap hρsX
  have hbl : Icc s rc ⊆ Icc s t := Icc_subset_Icc_right hct.le
  have hsr : Icc rc t ⊆ Icc s t := Icc_subset_Icc_left hsc.le
  obtain ⟨Lb₀, hb₀⟩ := hb k₀ (hp₀.mono hbl) hj₀.continuousOn
  obtain ⟨Lb₁, hb₁⟩ := hb k₁ (p := fun _ => 0) continuousOn_const hj₁.continuousOn
  obtain ⟨Lb₂, hb₂⟩ := hb k₂ (j := fun _ => 0) (hp₂.mono hbl) continuousOn_const
  obtain ⟨Ls₀, hs₀⟩ := hr k₀ (hp₀.mono hsr) hj₀.continuousOn
  obtain ⟨Ls₁, hs₁⟩ := hr k₁ (p := fun _ => 0) continuousOn_const hj₁.continuousOn
  obtain ⟨Ls₂, hs₂⟩ := hr k₂ (j := fun _ => 0) (hp₂.mono hsr) continuousOn_const
  obtain ⟨rhs, hsrc⟩ := data.exists_joinedClockSourcePairing (Ω := Ω) (q := q)
    (fun i => (hY i).contDiff.continuous) hF hg hε hℓ hα hα₁ hS hsc.le hct.le hξs hξc hξ hq
    hAc.continuousOn hξmap hclockb hqleft (fun _ hr => hξpos (hright hr)) hclocks hphysical
    hau hub hX hρb hρbξ hρs hρsX k₀ hφ.continuous
  let lhs := -(Lb₀ + Lb₁ + Lb₂ + (Ls₀ + Ls₁ + Ls₂))
  have hmode (i : ι) :
      let B := (f i).ballClockAmplitude rc ξ q H
      let U := derivWithin B (Icc 0 rc)
      let P := (f i).shellAmplitude ∘ X
      let J := fun r => ((-2 / ε : ℝ) : ℂ) * (f i).shellFlux (X r)
      let term := joinedClockEquationEnergyTerm bc (ν i) (l i) (fun r => (φ r : ℂ))
      let E := joinedPhysicalFiniteEnergy f (fun i => (hY i).contDiff) {i} data.radius_pos ha hP
      lhs E = rhs (source i) ∧
        lhs E = -joinedModalTest RS k₀ (m i) (hY i).contDiff.continuous
          ((∫ r in s..rc, term B U r) + ∫ r in rc..t, term P J r) := by
    let E := joinedPhysicalFiniteEnergy f (fun i => (hY i).contDiff) {i} data.radius_pos ha hP
    let L := joinedModalTest RS k₀ (m i) (hY i).contDiff.continuous
    let B := (f i).ballClockAmplitude rc ξ q H
    let U := derivWithin B (Icc 0 rc)
    let P := (f i).shellAmplitude ∘ X
    let J := fun r => ((-2 / ε : ℝ) : ℂ) * (f i).shellFlux (X r)
    have hB := (f i).contDiffOn_ballClockAmplitude data.radius_pos data.slope_smooth
      (fun x _ => hden x) (fun x _ => hAn x) (hh i) hξ hq
      (contDiff_radialConjugationShift (α := α) (rc := rc) (data.slope_smooth.comp hξ)) hmap
    have hU := (contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc hrc)).mp hB |>.2
    have hXc : Continuous X := by
      unfold radialOuterCoordinate radialKappa
      fun_prop
    have hXfull := hX.mono_right (Icc_subset_Icc_left hau)
    have hPc := ((f i).smoothShell.continuousOn.comp hXc.continuousOn hXfull)
    have hJc := ((f i).smoothFlux.continuousOn.comp hXc.continuousOn hXfull).const_mul
      (((-2 / ε : ℝ) : ℂ))
    have hBsrc : ContinuousOn (fB i) (Icc s rc) := by
      have hdEq (r : ℝ) (hr : r ∈ Icc s rc) :
          d r = radialConjugationAmplitude α rc ξ r :=
        joinedRegularAmplitude_eq_radialConjugationAmplitude hr.2
          (fun _ hx => hξs.trans_le (hξmap (Icc_subset_Icc_left hr.1 hx)).1)
          (hAc.continuousOn.mono (Icc_subset_Icc_left hr.1))
          (fun x hx => hclockb x (Icc_subset_Icc_left hr.1 hx))
          (fun x hx => hqleft x (Icc_subset_Icc_left hr.1 hx))
      have hdc := (contDiff_joinedRegularAmplitude (rc := rc) hξ hq).continuous
      have hphase := Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (contDiff_radialConjugationShift (α := α) (rc := rc) (data.slope_smooth.comp hξ)).continuous).const_mul
            (-(Complex.I * (ν i : ℂ))))
      have hFc := (hF i).comp hξ.continuous.continuousOn
        (hξmap.mono_right (Icc_subset_Icc_left hξs.le))
      apply ((((Complex.continuous_ofReal.comp hdc).mul hphase).continuousOn.mul
        (Complex.continuous_ofReal.comp hAc).continuousOn).mul hFc).congr
      intro r hr
      simp only [normalizedBallModeFactor, Pi.mul_apply, Function.comp_apply, hdEq r hr]
      ring
    have hPcont : ContinuousOn (c).P (Icc a (c).xc) :=
      fun x hx => (hP x hx).1.continuousAt.continuousWithinAt
    have hSsrc : ContinuousOn (fS i) (Icc rc t) :=
      (Complex.continuous_ofReal.comp_continuousOn
        (((hPcont.comp hXc.continuousOn hXfull).const_mul 4).div_const _)).mul
          ((hg i).comp hXc.continuousOn hXfull)
    have hsub : Icc s rc ⊆ Icc 0 rc := Icc_subset_Icc_left hs.le
    have hball := integral_joined_equation_split (S := RS) (Ω := Ω) (m := m i) (hY i) hK hε.ne' k dk hk bc hφ
      hsc.le (hC.mono hbl) (hQ.mono hbl) (hB.continuousOn.mono hsub)
      (hU.continuousOn.mono hsub) hBsrc
    have hshell := integral_joined_equation_split (S := RS) (Ω := Ω) (m := m i) (hY i) hK hε.ne' k dk hk bc hφ
      hct.le (hC.mono hsr) (hQ.mono hsr) hPc hJc hSsrc
    have hD (r : ℝ) : deriv (fun x => (φ x : ℂ)) r = ((deriv φ r : ℝ) : ℂ) :=
      (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r (hφ.differentiable_one r).hasDerivAt).deriv
    constructor
    · have htestφ : ContDiff ℝ 1 (fun r => (φ r : ℂ)) := Complex.ofRealCLM.contDiff.comp hφ
      have hweak := (data.mode_weak_clock_transmission (f i) hε hℓ hα hα₁ hs hsc hct ht
        hξ hξ₀ hξc hξpos hmono hdenClock hclock hq hq' (hh i) (hg i) hXfull hphysical
        htestφ (by simp only [hφs, Complex.ofReal_zero]) (by simp only [hφt, Complex.ofReal_zero])).2
      simp only [hD, Function.comp_apply] at hweak
      have hw := congrArg L hweak
      rw [map_add, map_zero] at hw
      change -(Lb₀ E + Lb₁ E + Lb₂ E + (Ls₀ E + Ls₁ E + Ls₂ E)) = rhs (source i)
      have hsrc' : rhs (source i) =
          L ((∫ r in s..rc, fB i r * (φ r : ℂ)) + ∫ r in rc..t, fS i r * (φ r : ℂ)) := hsrc i
      rw [hb₀, hb₁, hb₂, hs₀, hs₁, hs₂, hsrc', map_add]
      dsimp only [L, k₀, k₁, k₂, j₀, j₁, Pi.mul_apply, Function.comp_apply] at hball hshell hw ⊢
      simp only [Complex.ofReal_zero] at ⊢
      linear_combination -hball - hshell - hw
    · have hzeroB : ContinuousOn (fun _ : ℝ => (0 : ℂ)) (Icc s rc) := continuousOn_const
      have hzeroS : ContinuousOn (fun _ : ℝ => (0 : ℂ)) (Icc rc t) := continuousOn_const
      have hball₀ := integral_joined_equation_split (S := RS) (Ω := Ω) (m := m i)
        (hY i) hK hε.ne' k dk hk bc hφ hsc.le (hC.mono hbl) (hQ.mono hbl)
        (hB.continuousOn.mono hsub) (hU.continuousOn.mono hsub) hzeroB
      have hshell₀ := integral_joined_equation_split (S := RS) (Ω := Ω) (m := m i)
        (hY i) hK hε.ne' k dk hk bc hφ hct.le (hC.mono hsr) (hQ.mono hsr)
        hPc hJc hzeroS
      change -(Lb₀ E + Lb₁ E + Lb₂ E + (Ls₀ E + Ls₁ E + Ls₂ E)) =
        -L ((∫ r in s..rc, joinedClockEquationEnergyTerm bc (ν i) (l i) (fun r => (φ r : ℂ)) B U r) +
          ∫ r in rc..t, joinedClockEquationEnergyTerm bc (ν i) (l i) (fun r => (φ r : ℂ)) P J r)
      rw [hb₀, hb₁, hb₂, hs₀, hs₁, hs₂, map_add]
      dsimp only [L, k₀, k₁, k₂, j₀, j₁, P, B, U, J, Pi.mul_apply, Function.comp_apply,
        joinedClockEquationEnergyTerm] at hball₀ hshell₀ ⊢
      simp only [hD, zero_mul, intervalIntegral.integral_zero, map_zero, add_zero, zero_sub,
        neg_mul, Complex.ofReal_zero] at hball₀ hshell₀ ⊢
      linear_combination -hball₀ - hshell₀
  exact ⟨lhs, rhs, fun i => (hmode i).1, fun i => hsrc i, fun i => (hmode i).2⟩

end JoinedEquation

/-- A separated real equation test in the common clock. Its transverse factors
are a phase function with a continuous flow derivative and a smooth sphere restriction. -/
structure JoinedCollarEquationTest (ε : ℝ) (Ω : ℝ × ℝ) (s t : ℝ) where
  phase : C(OuterTorus, ℝ)
  phaseDeriv : C(OuterTorus, ℝ)
  phase_hasDeriv : ∀ θ, HasDerivAt
    (fun τ => phase (θ + outerPhaseShift (ballPhysicalTorusVelocity Ω ε) τ)) (phaseDeriv θ) 0
  sphere : Space → ℝ
  sphere_smooth : ContDiff ℝ ∞ sphere
  radial : ℝ → ℝ
  radial_smooth : ContDiff ℝ 1 radial
  radial_left : radial s = 0
  radial_right : radial t = 0

/-- The collar equation tests include the constant transverse function
times the quadratic clock test vanishing at both endpoints. -/
@[expose] def joinedCollarQuadraticTest (ε : ℝ) (Ω : ℝ × ℝ) (s t : ℝ) :
    JoinedCollarEquationTest ε Ω s t where
  phase := ContinuousMap.const _ 1
  phaseDeriv := ContinuousMap.const _ 0
  phase_hasDeriv := fun _ => hasDerivAt_const _ _
  sphere := fun _ => 1
  sphere_smooth := contDiff_const
  radial := fun r => (r - s) * (t - r)
  radial_smooth := (contDiff_id.sub contDiff_const).mul (contDiff_const.sub contDiff_id)
  radial_left := by rw [sub_self, zero_mul]
  radial_right := by rw [sub_self, mul_zero]

instance (ε : ℝ) (Ω : ℝ × ℝ) (s t : ℝ) : Nonempty (JoinedCollarEquationTest ε Ω s t) :=
  ⟨joinedCollarQuadraticTest ε Ω s t⟩

/-- The quadratic test is nonzero throughout the open collar, including the seam. -/
theorem joinedCollarQuadraticTest_radial_pos {ε s t r : ℝ} {Ω : ℝ × ℝ}
    (hs : s < r) (ht : r < t) : 0 < (joinedCollarQuadraticTest ε Ω s t).radial r :=
  mul_pos (sub_pos.mpr hs) (sub_pos.mpr ht)

/-- The separated physical inverse satisfies all collar equation tests as well as
the chosen weak radial derivative tests, with the original norm bound and exterior trace. -/
theorem exists_joinedPhysicalSeparatedCoreWeakEquationInverse :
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
      (_hρsmap : MapsTo ρs (Icc (X t) c.xc) (Icc rc t))
      (_hρsX : ∀ r ∈ Icc rc t, ρs (X r) = r)
      {J : Type*} (k : J → C(Tr, ℝ)) (φ : J → ℝ → ℝ)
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
        let Q := JoinedCollarEquationTest ε Ω s t
        ∃ (lhs : Q → E →L[ℝ] ℝ) (rhs : Q → Src →L[ℝ] ℝ)
          (G : Src →L[ℝ] joinedDirichletEnergy test trace),
          ‖G‖ ≤ M ∧
          (∀ w, (G (joinedModalSuperposition source w) : E) = joinedModalSuperposition energy w) ∧
          (∀ z θ, lhs θ (G z : E) = rhs θ z) ∧
          (∀ i θ, rhs θ (source i) =
            joinedModalTest Rstar (joinedProductTest θ.phase θ.sphere θ.sphere_smooth.continuous)
              (m i) (hY i).contDiff.continuous
              ((∫ r in s..rc, normalizedBallModeFactor α (matchedBallFrequency (m i) Ω ε) rc v ξ r *
                ((A r : ℂ) ^ 2 * (ξ r : ℂ) ^ l i * h i (ξ r)) * (θ.radial r : ℂ)) +
               ∫ r in rc..t, ((4 * c.P (X r) / ε ^ 2 : ℝ) : ℂ) * g i (X r) * (θ.radial r : ℂ))) ∧
          ∀ i θ,
            let B := (f i).ballClockAmplitude rc ξ q (radialConjugationShift α rc (v ∘ ξ))
            let U := derivWithin B (Icc 0 rc)
            let P := (f i).shellAmplitude ∘ X
            let V := fun r => ((-2 / ε : ℝ) : ℂ) * (f i).shellFlux (X r)
            let term := joinedClockEquationEnergyTerm b (matchedBallFrequency (m i) Ω ε)
              (l i) (fun r => (θ.radial r : ℂ))
            lhs θ (energy i) =
              -joinedModalTest Rstar (joinedProductTest θ.phase θ.sphere θ.sphere_smooth.continuous)
                (m i) (hY i).contDiff.continuous
                ((∫ r in s..rc, term B U r) + ∫ r in rc..t, term P V r) := by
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
    s t hs hsc hct ht X hphysical hau hub hX ρb ρs hρb hρbmap hρbξ hρs hρsmap hρsX J k φ hφ hφs hφt
    k₀ k₁ Kb
  have hread (j : J) := data.exists_joinedPhysicalWeakDerivativePairing f
    (fun i => (hY i).contDiff) hε hℓ hα hα₁ ha hP hRstar.ne'
    hs hsc hct ht hξ hξ₀ hξc hξpos hmono hdenClock hclock hqs hq hh hgS
    hphysical hau hub hX hρb hρbmap hρbξ hρs hρsX (k j) (hφ j) (hφs j) (hφt j)
  choose hKb hk₀ hk₁ hreadback using hread
  apply Exists.intro hKb
  apply Exists.intro hk₀
  apply Exists.intro hk₁
  intro test Q
  obtain ⟨_, _, hext⟩ := hBase f hε hα hR hc hv ho hξ hξ₀ hξc hξpos hmono hmap hden hA
    hdenClock hclock hode hqs hq ha hP₀ hPs hbs hcs hPclock hRstar ystar hψs hγs
    hε₂ hlog hlam hK hsmall hlength hk hBmatch hbb hPP hP' hb' hgap hgap' hqbulk hsk hBc hCb hQc
    hαsmall hc₀ hPc hξtwo hclockAll hApos hAb hcenter ha₀ hAlow hψmono hψrange hψzero hψone hLψ
    hψL hψ₂L hγmono hγzero hγtail hstrip hCρ hweight hsmallPot hsmallZ hsmallD
  have htest (i : ι) (j : J) : test j (energy i) = 0 := hreadback j i
  have hequation (θ : Q) := data.exists_joinedPhysicalWeakEquationPairing f hY
    hε hℓ hα hα₁ ha hP hRstar.ne' hs hsc hct ht hξ hξ₀ hξc hξpos hmono hdenClock hclock
    hqs hq hh hgS hphysical hau hub hX hρb hρbmap hρbξ hρs hρsmap hρsX
    θ.phase θ.phaseDeriv θ.phase_hasDeriv θ.sphere_smooth θ.radial_smooth θ.radial_left θ.radial_right
  choose lhs rhs hmode using hequation
  obtain ⟨G, hG, hagree, hweak⟩ := hext test lhs rhs htest (fun i θ => (hmode θ).1 i)
  exact ⟨lhs, rhs, G, hG, hagree, hweak,
    fun i θ => (hmode θ).2.1 i, fun i θ => (hmode θ).2.2 i⟩

end NLW
