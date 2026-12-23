module

public import NLW.Acoustic.SeedJoinedPhysicalWeakReadback

import all NLW.Radial.ComplexRegularMode
import all NLW.Radial.JoinedBasePairing
import all NLW.Radial.JoinedFullDomainLoads
import all NLW.Radial.JoinedBaseAssembly
import all NLW.Radial.JoinedCompatibleSpace
import all NLW.Radial.JoinedFullDomainForm
import all NLW.Radial.JoinedPhysicalNormComparison
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # The physical ball modal form

Section 5.6. Transverse integration transfers both time derivatives and the spherical Laplacian to
the field. Radial integration then leaves the physical source and the conormal at the joining
sphere.
-/

public section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace Interval Topology

namespace NLW

section Ball

variable {R a b S ε α : ℝ} {Ω : ℝ × ℝ} {v : ℝ → ℝ}

local notation "Tr" => (OuterTorus × UnitSphere)
local notation "ν" => (joinedAngularArea S • outerTransverseMeasure)
local notation "μ" => (Measure.prod (Measure.restrict volume (Ioc 0 R))
  (joinedAngularArea S • outerTransverseMeasure))
local notation "⟪" x ", " y "⟫" => inner ℝ x y

private noncomputable def seedBallModalTime (p : JoinedSmoothJetMode R a b)
    (ε : ℝ) (Ω : ℝ × ℝ) (u : ℂ) : ℂ :=
  Complex.I * (matchedBallFrequency p.frequency Ω ε : ℂ) * u

private theorem seedBallModal_time_skew (hε : ε ≠ 0)
    (p q : JoinedSmoothJetMode R a b) (u w : ℂ) :
    ⟪p.shellSlice S (seedBallModalTime p ε Ω u), q.shellSlice S w⟫ =
      -⟪p.shellSlice S u, q.shellSlice S (seedBallModalTime q ε Ω w)⟫ := by
  have hscale (r : JoinedSmoothJetMode R a b) (z : ℂ) :
      r.shellSlice S (Complex.I * ((ε * matchedBallFrequency r.frequency Ω ε : ℝ) : ℂ) * z) =
        ε • r.shellSlice S (seedBallModalTime r ε Ω z) := by
    rw [← map_smul, Complex.real_smul]
    congr 1
    unfold seedBallModalTime
    push_cast
    ring
  have h := shellSlice_time_skew (S := S) (Ω := Ω) hε p q u w
  rw [hscale, hscale, real_inner_smul_left, real_inner_smul_right, ← mul_neg] at h
  exact mul_left_cancel₀ hε h

private theorem seedBallModal_scalar_integral
    (p q : JoinedSmoothJetMode R a b) (hR : 0 < R) (hS : S ≠ 0)
    {k : ℝ → ℝ} {u w : ℝ → ℂ} {P Q : ℝ × Tr → ℝ}
    (hP : ∀ z, P z =
      S⁻¹ * Real.sinh z.1 * matchedTorusPair p.frequency z.2.1 (p.harmonic z.2.2) (u z.1))
    (hQ : ∀ z, Q z =
      S⁻¹ * Real.sinh z.1 * matchedTorusPair q.frequency z.2.1 (q.harmonic z.2.2) (w z.1))
    (hk : ContinuousOn k (Icc 0 R)) (hu : ContinuousOn u (Icc 0 R))
    (hw : ContinuousOn w (Icc 0 R)) :
    S ^ 2 * (∫ z : ℝ × Tr, k z.1 * P z * Q z ∂μ) =
      ∫ x in 0..R, (Real.sinh x ^ 2 * k x) *
        ⟪p.shellSlice S (u x), q.shellSlice S (w x)⟫ := by
  simp only [hP, hQ]
  let d := fun z : ℝ × Tr => S⁻¹ * Real.sinh z.1
  let U := fun z : ℝ × Tr => matchedTorusPair p.frequency z.2.1 (p.harmonic z.2.2) (u z.1)
  let W := fun z : ℝ × Tr => matchedTorusPair q.frequency z.2.1 (q.harmonic z.2.2) (w z.1)
  let F := fun z : ℝ × Tr => k z.1 * (d z * U z) * (d z * W z)
  change S ^ 2 * (∫ z, F z ∂μ) = _
  have hd : Continuous d := (Real.continuous_sinh.comp continuous_fst).const_mul _
  have hU : ContinuousOn U (Icc 0 R ×ˢ univ) := by
    have h := continuousOn_joinedModalTrace ({()} : Finset Unit)
      (m := fun _ => p.frequency) (Y := fun _ => p.harmonic) (u := fun _ => u)
      (fun _ _ => p.solid.contDiff.continuous) (fun _ _ => hu)
    simpa only [U, joinedModalTrace, Finset.sum_singleton] using h
  have hW : ContinuousOn W (Icc 0 R ×ˢ univ) := by
    have h := continuousOn_joinedModalTrace ({()} : Finset Unit)
      (m := fun _ => q.frequency) (Y := fun _ => q.harmonic) (u := fun _ => w)
      (fun _ _ => q.solid.contDiff.continuous) (fun _ _ => hw)
    simpa only [W, joinedModalTrace, Finset.sum_singleton] using h
  have hK : ContinuousOn (fun z : ℝ × Tr => k z.1) (Icc 0 R ×ˢ univ) :=
    hk.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  have hF : Integrable F μ :=
    joined_compact_strip_integrable (joinedAngularArea S)
      ((hK.mul (hd.continuousOn.mul hU)).mul (hd.continuousOn.mul hW))
  rw [← integral_const_mul, integral_prod _ (hF.const_mul _),
    ← intervalIntegral.integral_of_le hR.le]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  rw [L2.inner_def, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [joinedShellModalSlice_ae_eq S p.frequency p.solid.contDiff.continuous (u x),
    joinedShellModalSlice_ae_eq S q.frequency q.solid.contDiff.continuous (w x)] with z hz hz'
  change p.shellSlice S (u x) z = U (x, z) at hz
  change q.shellSlice S (w x) z = W (x, z) at hz'
  rw [hz, hz', Real.inner_apply]
  dsimp only [F, d]
  field_simp [hS]

private theorem seedBallModal_rotation_scale (r : ℝ) (f : Space → ℝ) (y : Space) :
    r⁻¹ • outerRotationGradient 1 f y = outerRotationGradient r f y := by
  apply PiLp.ext
  intro ij
  change r⁻¹ * ((Real.sqrt 2)⁻¹ * scaledAngularWord 1 [ij] f y) =
    (Real.sqrt 2)⁻¹ * scaledAngularWord r [ij] f y
  simp only [scaledAngularWord, inv_one, one_mul]
  ring

private theorem seedBallModal_angular_integral
    (p q : JoinedSmoothJetMode R a b) (hR : 0 < R) (hab : a < b) (hS : S ≠ 0) :
    S ^ 2 * (∫ z, ⟪p.ballAngularProfile S z, q.ballAngularProfile S z⟫ ∂μ) =
      ∫ x in 0..R,
        -⟪p.shellSlice S ((-(p.degree : ℝ) * (p.degree + 1)) • p.ballValue x),
          q.shellSlice S (q.ballValue x)⟫ := by
  let G := fun z : ℝ × Tr => ⟪p.ballAngularProfile S z, q.ballAngularProfile S z⟫
  let P := fullBallAngularSlot (p.jet 0 0 S hR hab)
  let Q := fullBallAngularSlot (q.jet 0 0 S hR hab)
  have hi : Integrable G μ := by
    apply (L2.integrable_inner P Q).congr
    filter_upwards [p.ballGradient_ae (ε := 0) (Ω := 0) (S := S) hR hab,
      q.ballGradient_ae (ε := 0) (Ω := 0) (S := S) hR hab] with z hz hz'
    change P z = p.ballAngularProfile S z at hz
    change Q z = q.ballAngularProfile S z at hz'
    change ⟪P z, Q z⟫ = G z
    rw [hz, hz']
  change S ^ 2 * (∫ z, G z ∂μ) = _
  rw [← integral_const_mul, integral_prod _ (hi.const_mul _),
    ← intervalIntegral.integral_of_le hR.le]
  apply intervalIntegral.integral_congr
  intro x _
  dsimp only
  let u := p.ballValue x
  let w := q.ballValue x
  let L : ℝ := -(p.degree : ℝ) * (p.degree + 1)
  let U := joinedShellModalGradient S p.frequency p.solid.contDiff u
  let W := joinedShellModalGradient S q.frequency q.solid.contDiff w
  have hfiber : (∫ z : Tr, G (x, z) ∂ν) = ⟪U, W⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [joinedShellModalGradient_ae_eq S p.frequency p.solid.contDiff u,
      joinedShellModalGradient_ae_eq S q.frequency q.solid.contDiff w] with z hz hz'
    change G (x, z) = ⟪U z, W z⟫
    rw [hz, hz']
    simp only [G, JoinedSmoothJetMode.ballAngularProfile, seedBallModal_rotation_scale, u, w]
  rw [integral_const_mul, hfiber]
  have h := p.shellSlice_angular_green (S := S) q u w
  change ⟪p.shellSlice S ((((S ^ 2)⁻¹ * L : ℝ) : ℂ) * u), q.shellSlice S w⟫ =
    -⟪U, W⟫ at h
  have hcast : (((S ^ 2)⁻¹ * L : ℝ) : ℂ) * u = ((S ^ 2)⁻¹ * L : ℝ) • u :=
    Complex.real_smul.symm
  rw [hcast, map_smul, real_inner_smul_left] at h
  change S ^ 2 * ⟪U, W⟫ = -⟪p.shellSlice S (L • u), q.shellSlice S w⟫
  rw [map_smul, real_inner_smul_left]
  calc
    _ = S ^ 2 * (-(-⟪U, W⟫)) := by rw [neg_neg]
    _ = _ := by rw [← h]; field_simp [hS]

private noncomputable def seedBallModalBulkDensity (p q : JoinedSmoothJetMode R a b)
    (ε : ℝ) (Ω : ℝ × ℝ) (S α : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  (Real.sinh x ^ 2 * radialA α (v x)) *
      ⟪p.shellSlice S (p.ballRadial x), q.shellSlice S (q.ballRadial x)⟫ +
    (Real.sinh x ^ 2 * (-2 * (1 + 2 * α) * v x)) *
      ⟪p.shellSlice S (p.ballRadial x), q.shellSlice S (seedBallModalTime q ε Ω (q.ballValue x))⟫ +
    (Real.sinh x ^ 2 * (-(1 + 2 * α) * (1 - v x ^ 2))) *
      ⟪p.shellSlice S (seedBallModalTime p ε Ω (p.ballValue x)),
        q.shellSlice S (seedBallModalTime q ε Ω (q.ballValue x))⟫ +
    (Real.sinh x ^ 2 * joinedBallGreenDrift α v x) *
      ⟪p.shellSlice S (p.ballRadial x), q.shellSlice S (q.ballValue x)⟫ -
    ⟪p.shellSlice S ((-(p.degree : ℝ) * (p.degree + 1)) • p.ballValue x),
      q.shellSlice S (q.ballValue x)⟫

private theorem seedBallModal_intervalIntegrable
    (p q : JoinedSmoothJetMode R a b) (hR : 0 < R) {k : ℝ → ℝ} {u w : ℝ → ℂ}
    (hk : ContinuousOn k (Icc 0 R)) (hu : ContinuousOn u (Icc 0 R))
    (hw : ContinuousOn w (Icc 0 R)) :
    IntervalIntegrable (fun x => (Real.sinh x ^ 2 * k x) *
      ⟪p.shellSlice S (u x), q.shellSlice S (w x)⟫) volume 0 R := by
  have hs : ContinuousOn (fun x : ℝ => Real.sinh x ^ 2) (Icc 0 R) :=
    (Real.continuous_sinh.pow 2).continuousOn
  have hu' : ContinuousOn (fun x => p.shellSlice S (u x)) (Icc 0 R) :=
    (p.shellSlice S).continuous.comp_continuousOn hu
  have hw' : ContinuousOn (fun x => q.shellSlice S (w x)) (Icc 0 R) :=
    (q.shellSlice S).continuous.comp_continuousOn hw
  exact ((hs.mul hk).mul (hu'.inner hw')).intervalIntegrable_of_Icc hR.le

private theorem seedBallModal_angular_intervalIntegrable
    (p q : JoinedSmoothJetMode R a b) (hR : 0 < R) :
    IntervalIntegrable (fun x => -⟪p.shellSlice S
      ((-(p.degree : ℝ) * (p.degree + 1)) • p.ballValue x),
      q.shellSlice S (q.ballValue x)⟫) volume 0 R := by
  have hu : ContinuousOn (fun x => p.shellSlice S
      ((-(p.degree : ℝ) * (p.degree + 1)) • p.ballValue x)) (Icc 0 R) :=
    (p.shellSlice S).continuous.comp_continuousOn
      ((p.ballValue_smooth hR).continuousOn.const_smul ((-(p.degree : ℝ) * (p.degree + 1)) : ℝ))
  have hw : ContinuousOn (fun x => q.shellSlice S (q.ballValue x)) (Icc 0 R) :=
    (q.shellSlice S).continuous.comp_continuousOn (q.ballValue_smooth hR).continuousOn
  exact (hu.inner hw).neg.intervalIntegrable_of_Icc hR.le

private theorem seedBallModal_bulk_integral
    (p q : JoinedSmoothJetMode R a b) (hR : 0 < R) (hab : a < b) (hS : S ≠ 0)
    (hv : ContDiff ℝ 1 v) (hden : ∀ x ∈ Icc 0 R, 1 - v x ^ 2 ≠ 0) :
    S ^ 2 * p.joinedBallBulk q ε Ω S α v =
      ∫ x in 0..R, seedBallModalBulkDensity p q ε Ω S α v x := by
  have hvc : ContinuousOn v (Icc 0 R) := hv.continuous.continuousOn
  have hA : ContinuousOn (fun x => radialA α (v x)) (Icc 0 R) := continuousOn_radialA_comp hvc hden
  have hM : ContinuousOn (fun x => -2 * (1 + 2 * α) * v x) (Icc 0 R) := hvc.const_mul _
  have hN : ContinuousOn (fun x => -(1 + 2 * α) * (1 - v x ^ 2)) (Icc 0 R) :=
    (continuousOn_const.sub (hvc.pow 2)).const_mul _
  have hD : ContinuousOn (joinedBallGreenDrift α v) (Icc 0 R) :=
    joinedBallGreenDrift_continuousOn α hv hden
  have hT (r : JoinedSmoothJetMode R a b) :
      ContinuousOn (fun x => seedBallModalTime r ε Ω (r.ballValue x)) (Icc 0 R) :=
    (r.ballValue_smooth hR).continuousOn.const_mul _
  have h₁ := seedBallModal_scalar_integral (u := p.ballRadial) (w := q.ballRadial)
    (P := p.ballScalarProfile ε Ω S 0) (Q := q.ballScalarProfile ε Ω S 0) p q hR hS
    (fun _ => rfl) (fun _ => rfl) hA (p.ballRadial_continuousOn hR) (q.ballRadial_continuousOn hR)
  have h₂ := seedBallModal_scalar_integral (u := p.ballRadial)
    (w := fun x => seedBallModalTime q ε Ω (q.ballValue x))
    (P := p.ballScalarProfile ε Ω S 0) (Q := q.ballScalarProfile ε Ω S 1) p q hR hS
    (fun _ => rfl) (fun _ => rfl) hM (p.ballRadial_continuousOn hR) (hT q)
  have h₃ := seedBallModal_scalar_integral (u := fun x => seedBallModalTime p ε Ω (p.ballValue x))
    (w := fun x => seedBallModalTime q ε Ω (q.ballValue x))
    (P := p.ballScalarProfile ε Ω S 1) (Q := q.ballScalarProfile ε Ω S 1) p q hR hS
    (fun _ => rfl) (fun _ => rfl) hN (hT p) (hT q)
  have h₄ := seedBallModal_scalar_integral (u := p.ballRadial) (w := q.ballValue)
    (P := p.ballScalarProfile ε Ω S 0) (Q := q.ballScalarProfile ε Ω S 2) p q hR hS
    (fun _ => rfl) (fun _ => rfl) hD (p.ballRadial_continuousOn hR)
    (q.ballValue_smooth hR).continuousOn
  have h₅ := seedBallModal_angular_integral p q hR hab hS
  rw [JoinedSmoothJetMode.joinedBallBulk, mul_add, mul_add, mul_add, mul_add, h₁, h₂, h₃,
    h₄, h₅]
  have i₁ := seedBallModal_intervalIntegrable (S := S) p q hR hA (p.ballRadial_continuousOn hR)
    (q.ballRadial_continuousOn hR)
  have i₂ := seedBallModal_intervalIntegrable (S := S) p q hR hM (p.ballRadial_continuousOn hR) (hT q)
  have i₃ := seedBallModal_intervalIntegrable (S := S) p q hR hN (hT p) (hT q)
  have i₄ := seedBallModal_intervalIntegrable (S := S) p q hR hD (p.ballRadial_continuousOn hR)
    (q.ballValue_smooth hR).continuousOn
  have i₅ := seedBallModal_angular_intervalIntegrable (S := S) p q hR
  rw [← intervalIntegral.integral_add i₁ i₂,
    ← intervalIntegral.integral_add (i₁.add i₂) i₃,
    ← intervalIntegral.integral_add ((i₁.add i₂).add i₃) i₄,
    ← intervalIntegral.integral_add (((i₁.add i₂).add i₃).add i₄) i₅]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [seedBallModalBulkDensity]
  ring

private theorem seedBallModal_divergence
    (p : JoinedSmoothJetMode R a b) (hR : 0 < R)
    (hv : ContDiff ℝ ∞ v) (hden : ∀ x ∈ Icc 0 R, 1 - v x ^ 2 ≠ 0)
    {F : ℝ → ℂ}
    (hEq : ∀ x ∈ Ioo 0 R,
      (radialA α (v x) : ℂ) * deriv p.ballRadial x +
        ballFourierDrift α (matchedBallFrequency p.frequency Ω ε) v x * p.ballRadial x +
        ballFourierPotential p.degree α (matchedBallFrequency p.frequency Ω ε) v x *
          p.ballValue x = F x)
    (hD : ∀ x ∈ Ioo 0 R,
      joinedBallGreenDrift α v x = 2 * (radialA α (v x) - 1) * Real.coth x)
    (x : ℝ) (hx : x ∈ Ioo 0 R) :
    let A := fun y => radialA α (v y)
    let w := Real.sinh x ^ 2
    let u := p.ballValue x
    let j := p.ballRadial x
    derivWithin (fun y => Real.sinh y ^ 2 • (A y • p.shellSlice S (p.ballRadial y)))
      (Icc 0 R) x +
      (- (w * joinedBallGreenDrift α v x)) • p.shellSlice S j +
      (w * (-2 * (1 + 2 * α) * v x)) • p.shellSlice S (seedBallModalTime p ε Ω j) +
      (w * (-(1 + 2 * α) * (1 - v x ^ 2))) •
        p.shellSlice S (seedBallModalTime p ε Ω (seedBallModalTime p ε Ω u)) +
      (-(p.degree : ℝ) * (p.degree + 1)) • p.shellSlice S u =
        w • p.shellSlice S (F x) := by
  intro A w u j
  let κ := matchedBallFrequency p.frequency Ω ε
  let M := -2 * (1 + 2 * α) * v x
  let N := -(1 + 2 * α) * (1 - v x ^ 2)
  let L : ℝ := -(p.degree : ℝ) * (p.degree + 1)
  let D := joinedBallGreenDrift α v x
  have hn := Icc_mem_nhds hx.1 hx.2
  have hAc : ContDiffOn ℝ ∞ A (Icc 0 R) :=
    contDiffOn_radialA_fourier (α := α) hv.contDiffOn hden
  have hjc : ContDiffOn ℝ ∞ p.ballRadial (Icc 0 R) :=
    ((contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc hR)).mp (p.ballValue_smooth hR)).2
  have hA := ((hAc.differentiableOn (by simp)).differentiableAt hn).hasDerivAt
  have hj := ((hjc.differentiableOn (by simp)).differentiableAt hn).hasDerivAt
  have hd := ((Real.hasDerivAt_sinh x).pow 2).smul
    (hA.smul ((p.shellSlice S).hasFDerivAt.comp_hasDerivAt x hj))
  let H : ℂ := (2 * Real.sinh x * Real.cosh x * A x + w * deriv A x : ℝ) • j +
    (w * A x : ℝ) • deriv p.ballRadial x
  have hd' : HasDerivAt
      (fun y => Real.sinh y ^ 2 • (A y • p.shellSlice S (p.ballRadial y)))
      (p.shellSlice S H) x := by
    convert hd using 1
    · funext y
      rfl
    · simp only [H, w, j, map_add, map_smul, Pi.pow_apply, Function.comp_apply, Pi.smul_apply',
        Nat.cast_ofNat, Nat.reduceSub, pow_one]
      module
  rw [hd'.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hR x (Ioo_subset_Icc_self hx))]
  have hs : Real.sinh x ≠ 0 := (Real.sinh_pos_iff.mpr hx.1).ne'
  have hc : 2 * Real.sinh x * Real.cosh x * A x - w * D =
      w * (2 * (Real.cosh x / Real.sinh x)) := by
    dsimp only [D, w]
    rw [hD x hx, Real.coth_eq_cosh_div_sinh]
    field_simp [hs]
    ring
  have hc' := congrArg (fun r : ℝ => (r : ℂ)) hc
  push_cast at hc'
  have hp : (w : ℂ) * ballFourierPotential p.degree α κ v x =
      (L : ℂ) - (w : ℂ) * (N : ℂ) * (κ : ℂ) ^ 2 := by
    have hpR : w * (-(p.degree : ℝ) * (p.degree + 1) / Real.sinh x ^ 2 +
        (1 + 2 * α) * (1 - v x ^ 2) * κ ^ 2) = L - w * N * κ ^ 2 := by
      dsimp only [w, N, L]
      field_simp
      ring
    rw [ballFourierPotential, ← Complex.ofReal_mul, hpR]
    push_cast
    ring
  have hload :
      H + (-(w * D)) • j + (w * M) • seedBallModalTime p ε Ω j +
        (w * N) • seedBallModalTime p ε Ω (seedBallModalTime p ε Ω u) + L • u =
          w • F x := by
    calc
      _ = (w : ℂ) * ((A x : ℂ) * deriv p.ballRadial x +
          ballFourierDrift α κ v x * j + ballFourierPotential p.degree α κ v x * u) := by
        rw [mul_add, mul_add, ← mul_assoc (w : ℂ) (ballFourierPotential p.degree α κ v x), hp,
          ballFourierDrift]
        simp only [H, Complex.real_smul, seedBallModalTime]
        dsimp only [M, κ]
        push_cast
        linear_combination j * hc' + ((w : ℂ) * (N : ℂ) * (κ : ℂ) ^ 2 * u) * Complex.I_sq
      _ = w • F x := by rw [hEq x hx, Complex.real_smul]
  simpa only [map_add, map_smul] using congrArg (p.shellSlice S) hload

/-- Section 5.6. The native ball form of a modal solution equals its radial conormal minus its
physical ball load. -/
theorem JoinedSmoothJetMode.seedBallModalBulk_eq_conormal_sub_load
    (p q : JoinedSmoothJetMode R a b) (hR : 0 < R) (hab : a < b)
    (hS : S ≠ 0) (hε : ε ≠ 0)
    (hv : ContDiff ℝ ∞ v) (hden : ∀ x ∈ Icc 0 R, 1 - v x ^ 2 ≠ 0)
    {F : ℝ → ℂ} (hF : ContinuousOn F (Icc 0 R))
    (hEq : ∀ x ∈ Ioo 0 R,
      (radialA α (v x) : ℂ) * deriv p.ballRadial x +
        ballFourierDrift α (matchedBallFrequency p.frequency Ω ε) v x * p.ballRadial x +
        ballFourierPotential p.degree α (matchedBallFrequency p.frequency Ω ε) v x *
          p.ballValue x = F x)
    (hD : ∀ x ∈ Ioo 0 R,
      joinedBallGreenDrift α v x = 2 * (radialA α (v x) - 1) * Real.coth x) :
    S ^ 2 * p.joinedBallBulk q ε Ω S α v =
      Real.sinh R ^ 2 *
        ⟪radialA α (v R) • p.shellSlice S (p.ballRadial R), q.shellSlice S (q.ballValue R)⟫ -
      ∫ x in 0..R, Real.sinh x ^ 2 * ⟪p.shellSlice S (F x), q.shellSlice S (q.ballValue x)⟫ := by
  let J := fun x => radialA α (v x) • p.shellSlice S (p.ballRadial x)
  let T := fun x => q.shellSlice S (q.ballValue x)
  let DJ := derivWithin (fun x => Real.sinh x ^ 2 • J x) (Icc 0 R)
  let rad := fun x => Real.sinh x ^ 2 * ⟪J x, q.shellSlice S (q.ballRadial x)⟫
  let load := fun x => Real.sinh x ^ 2 * ⟪p.shellSlice S (F x), T x⟫
  let bulk := seedBallModalBulkDensity p q ε Ω S α v
  have hgreen := p.seedJoinedPhysical_radialGreen (S := S) (α := α) q hR hv hden
  change (∫ x in 0..R, ⟪DJ x, T x⟫ + rad x) =
    Real.sinh R ^ 2 * ⟪J R, T R⟫ at hgreen
  have hpoint (x : ℝ) (hx : x ∈ Ioo 0 R) :
      ⟪DJ x, T x⟫ + rad x = load x + bulk x := by
    have hd := seedBallModal_divergence (S := S) (ε := ε) (Ω := Ω) p hR hv hden hEq hD x hx
    have h := congrArg (fun z => ⟪z, T x⟫) hd
    simp only [inner_add_left, real_inner_smul_left] at h
    have ht₁ := seedBallModal_time_skew (S := S) (Ω := Ω) hε p q (p.ballRadial x) (q.ballValue x)
    have ht₂ := seedBallModal_time_skew (S := S) (Ω := Ω) hε p q
      (seedBallModalTime p ε Ω (p.ballValue x)) (q.ballValue x)
    change _ at h
    rw [ht₁, ht₂] at h
    simp only [bulk, seedBallModalBulkDensity, rad, load, J, T, DJ, map_smul,
      real_inner_smul_left]
    linarith only [h]
  have hcA := continuousOn_radialA_comp (α := α) hv.continuous.continuousOn hden
  have hcv : ContDiff ℝ 1 v := hv.of_le (by simp)
  have hcr := (p.shellSlice S).continuous.comp_continuousOn (p.ballRadial_continuousOn hR)
  have hcqr := (q.shellSlice S).continuous.comp_continuousOn (q.ballRadial_continuousOn hR)
  have hcT : ContinuousOn T (Icc 0 R) :=
    (q.shellSlice S).continuous.comp_continuousOn (q.ballValue_smooth hR).continuousOn
  have hcs : ContinuousOn (fun x => Real.sinh x ^ 2) (Icc 0 R) :=
    (Real.continuous_sinh.pow 2).continuousOn
  have hcl : ContinuousOn load (Icc 0 R) :=
    hcs.mul (((p.shellSlice S).continuous.comp_continuousOn hF).inner hcT)
  have hcp (r : JoinedSmoothJetMode R a b) :
      ContinuousOn (fun x => r.shellSlice S (seedBallModalTime r ε Ω (r.ballValue x)))
        (Icc 0 R) :=
    (r.shellSlice S).continuous.comp_continuousOn ((r.ballValue_smooth hR).continuousOn.const_mul _)
  have hvc : ContinuousOn v (Icc 0 R) := hv.continuous.continuousOn
  have hcb : ContinuousOn bulk (Icc 0 R) := by
    unfold bulk seedBallModalBulkDensity
    exact ((((hcs.mul hcA).mul (hcr.inner hcqr)).add
      ((hcs.mul (hvc.const_mul _)).mul (hcr.inner (hcp q)))).add
      ((hcs.mul ((continuousOn_const.sub (hvc.pow 2)).const_mul _)).mul
        ((hcp p).inner (hcp q)))).add
      ((hcs.mul (joinedBallGreenDrift_continuousOn α hcv hden)).mul (hcr.inner hcT)) |>.sub
        (((p.shellSlice S).continuous.comp_continuousOn
          ((p.ballValue_smooth hR).continuousOn.const_smul
            ((-(p.degree : ℝ) * (p.degree + 1)) : ℝ))).inner hcT)
  rw [intervalIntegral.integral_congr_Ioo_of_le hR.le hpoint,
    intervalIntegral.integral_add (hcl.intervalIntegrable_of_Icc hR.le)
      (hcb.intervalIntegrable_of_Icc hR.le)] at hgreen
  rw [seedBallModal_bulk_integral p q hR hab hS hcv hden]
  change (∫ x in 0..R, bulk x) = Real.sinh R ^ 2 * ⟪J R, T R⟫ - ∫ x in 0..R, load x
  linarith only [hgreen]

end Ball

end NLW
