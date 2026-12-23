module

public import NLW.Radial.JoinedBaseAssembly
public import NLW.Radial.JoinedLocalMultiplierSeam
public import NLW.Radial.JoinedBasePairing

import all NLW.Radial.JoinedBasePairing
import all NLW.Radial.OuterAverage
import all NLW.Radial.JoinedFullDomainForm
import all NLW.Radial.JoinedCompatibleSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Transmission and transverse testing for the joined local multiplier

Step 5 of the proof of Proposition 5.4 (the interface), for (5.40). The seam is tested in the weak
equation with a nonzero common trace. This test is distinct from the strong local multiplier, which
can have a nonzero exterior trace.
-/

public section

open MeasureTheory Set
open scoped ContDiff Interval InnerProductSpace

namespace NLW

section Transmission

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {rc a b : ℝ}
local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- Step 5 of the proof of Proposition 5.4 (the interface), for (5.40): conormal recovery from the
weak joined equation. The strong bulk equations have been used to express the lower order terms and
forcing as the radial derivatives `dB`, `dJ` of the two conormals. The test functions have common
value, but need not have common derivatives. `k` is the signed conversion factor with the change of
orientation included (`2/ε` for the ball clock and native shell abscissa). -/
theorem joined_conormal_eq_of_weak_equation (hrc : 0 < rc) (hab : a < b)
    (k : ℝ) {B dB J dJ : ℝ → H}
    (hB : ContinuousOn B (Icc 0 rc)) (hdB : ContinuousOn dB (Icc 0 rc))
    (hJ : ContinuousOn J (Icc a b)) (hdJ : ContinuousOn dJ (Icc a b))
    (hDB : ∀ r ∈ Ioo 0 rc, HasDerivAt B (dB r) r)
    (hDJ : ∀ x ∈ Ioo a b, HasDerivAt J (dJ x) x)
    (hweak : ∀ (φ ψ : ℝ → H), ContDiff ℝ 1 φ → ContDiff ℝ 1 ψ →
      φ 0 = 0 → ψ a = 0 → φ rc = ψ b →
      (∫ r in 0..rc, ⟪dB r, φ r⟫ + ⟪B r, deriv φ r⟫) +
        k * (∫ x in a..b, ⟪dJ x, ψ x⟫ + ⟪J x, deriv ψ x⟫) = 0) :
    B rc = (-k) • J b := by
  let v := B rc + k • J b
  let φ := fun r : ℝ => (r / rc) • v
  let ψ := fun x : ℝ => ((x - a) / (b - a)) • v
  have hφ : ContDiff ℝ 1 φ := (contDiff_id.div_const rc).smul contDiff_const
  have hψ : ContDiff ℝ 1 ψ := ((contDiff_id.sub contDiff_const).div_const _).smul contDiff_const
  have hφ₀ : φ 0 = 0 := by simp [φ]
  have hψ₀ : ψ a = 0 := by simp [ψ]
  have hφc : φ rc = v := by simp [φ, hrc.ne']
  have hψb : ψ b = v := by simp [ψ, sub_ne_zero.mpr hab.ne']
  have h := hweak φ ψ hφ hψ hφ₀ hψ₀ (hφc.trans hψb.symm)
  rw [integral_inner_product_rule hrc.le hB hdB hφ.continuous.continuousOn
    (hφ.continuous_deriv le_rfl).continuousOn hDB
    (fun r _ => (hφ.differentiable_one r).hasDerivAt),
    integral_inner_product_rule hab.le hJ hdJ hψ.continuous.continuousOn
    (hψ.continuous_deriv le_rfl).continuousOn hDJ
    (fun x _ => (hψ.differentiable_one x).hasDerivAt),
    hφ₀, hψ₀, hφc, hψb, inner_zero_right, inner_zero_right, sub_zero, sub_zero,
    ← real_inner_smul_left, ← inner_add_left, real_inner_self_eq_norm_sq] at h
  have hv : v = 0 := norm_eq_zero.mp (by simpa only [pow_two, mul_eq_zero, or_self] using h)
  exact (eq_neg_of_add_eq_zero_left hv).trans (neg_smul k (J b)).symm

/-- In the common collar the recovered conormal is the derivative of the
shell value in the reversed clock. This is the normal-jet hypothesis of
`eventually_integral_radial_joined_pairing_le`, not another value match. -/
theorem hasDerivAt_joined_shell_clock_of_conormal {ε P rc : ℝ}
    {X : ℝ → ℝ} {F : ℝ → H} {U B : H}
    (hX : HasDerivAt X (-(2 * P / ε)) rc)
    (hF : HasDerivAt F U (X rc)) (hB : B = (- (2 / ε)) • (P • U)) :
    HasDerivAt (F ∘ X) B rc := by
  apply (hF.scomp rc hX).congr_deriv
  rw [hB, smul_smul]
  congr 1
  ring

end Transmission

/-- Step 5 of the proof of Proposition 5.4 (the interface), for (5.40): the physical ball test, with
its negative sign and the forcing-density conversion `2/ε`, has the same seam trace as the weighted
outer test. The normal relation in this statement can be obtained from
`joined_conormal_eq_of_weak_equation`. -/
theorem PhysicalJoinedCollarData.joined_local_multiplier_trace
    {ε ℓ α : ℝ} {v : ℝ → ℝ} (data : PhysicalJoinedCollarData ε ℓ α v)
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1)
    (z γ₀ : ℝ → ℝ) (U D₀ F B : ℝ) :
    let c := radialOuterCoefficients ε ℓ α v
    let rc := ∫ u in (0 : ℝ)..radialXi α (ε ^ 2 * ℓ) (radialCut ε), (radialA α (v u))⁻¹
    let ρc := radialWeightRho z rc
    let t := radialWeight (c.lam * ε ^ 2 / 2) rc z γ₀ rc
    0 ≤ z rc → B = -(2 * c.P c.xc / ε) * U →
    -(2 / ε) * (ballRadialMultiplier ε (c.P c.xc) ρc rc rc * B + t * (D₀ / ε - F)) =
      ρc * (U + c.eta c.xc * D₀ + ε * c.lam * F) := by
  intro c rc ρc t hz hB
  have h := data.joined_ball_local_test_interface hε hℓ hα hα₁ z γ₀ hz U D₀ F
  change joinedBallLocalTest ε (c.P c.xc) (c.P c.xc) ρc rc rc t U D₀ F = _ at h
  rw [← h, hB, joinedBallLocalTest]
  have hρ : ρc ≠ 0 := (inv_pos.mpr (show 0 < 1 + z rc by linarith)).ne'
  field_simp [hε.1.ne', hρ]
  ring

section Transverse

/-- Phase Green identity on torus times sphere, also for an angular weight.
No commutation of the phase flow with a nonlocal multiplier is required. -/
theorem integral_joined_phase_mul_eq_neg (Ω : ℝ × ℝ)
    {u v du dv : OuterTorus → UnitSphere → ℝ} (ρ : UnitSphere → ℝ)
    (hu : ∀ y, Continuous (fun θ => u θ y)) (hv : ∀ y, Continuous (fun θ => v θ y))
    (hdu : ∀ y, Continuous (fun θ => du θ y)) (hdv : ∀ y, Continuous (fun θ => dv θ y))
    (hU : ∀ θ y, HasDerivAt (fun t => u (θ + outerPhaseShift Ω t) y) (du θ y) 0)
    (hV : ∀ θ y, HasDerivAt (fun t => v (θ + outerPhaseShift Ω t) y) (dv θ y) 0)
    (hi : Integrable (fun z : OuterTorus × UnitSphere => ρ z.2 * (du z.1 z.2 * v z.1 z.2))
      outerTransverseMeasure)
    (hj : Integrable (fun z : OuterTorus × UnitSphere => ρ z.2 * (u z.1 z.2 * dv z.1 z.2))
      outerTransverseMeasure) :
    (∫ z : OuterTorus × UnitSphere, ρ z.2 * (du z.1 z.2 * v z.1 z.2) ∂outerTransverseMeasure) =
      -(∫ z : OuterTorus × UnitSphere, ρ z.2 * (u z.1 z.2 * dv z.1 z.2) ∂outerTransverseMeasure) := by
  rw [outerTransverseMeasure, integral_prod_symm _ hi, integral_prod_symm _ hj, ← integral_neg]
  apply integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  have h := integral_outer_torus_derivative_eq_zero Ω
    (f := fun θ => u θ y * v θ y) (D := fun θ => du θ y * v θ y + u θ y * dv θ y)
    ((hu y).mul (hv y)) (((hdu y).mul (hv y)).add ((hu y).mul (hdv y))) (fun θ => by
      simpa only [outerPhaseShift_zero, add_zero] using (hU θ y).fun_mul (hV θ y))
  have hcompact {f : OuterTorus → ℝ} (hf : Continuous f) : Integrable f outerTorusMeasure :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_add (f := fun θ => du θ y * v θ y) (g := fun θ => u θ y * dv θ y)
    (hcompact ((hdu y).mul (hv y))) (hcompact ((hu y).mul (hdv y)))] at h
  dsimp only
  simp only [integral_const_mul]
  rw [eq_neg_of_add_eq_zero_left h, mul_neg]

/-- Angular Green identity on the joined transversal, retaining the
weight-gradient contribution. `M` is the actual angular test profile;
for the unweighted identity take `ρ = 1`. -/
theorem integral_joined_angular_product_div_eq_zero (R : ℝ)
    {ρ : Space → ℝ} {M F : OuterTorus → Space → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hM : ∀ θ, ContDiff ℝ ∞ (M θ)) (hF : ∀ θ, ContDiff ℝ ∞ (F θ))
    (hi : Integrable (fun z : OuterTorus × UnitSphere =>
      ρ z.2 * M z.1 z.2 * ((R ^ 2)⁻¹ * sphereLaplacian (fun y => F z.1 y) z.2) +
      ρ z.2 * ⟪outerRotationGradient R (M z.1) z.2, outerRotationGradient R (F z.1) z.2⟫_ℝ +
      M z.1 z.2 * ⟪outerRotationGradient R ρ z.2, outerRotationGradient R (F z.1) z.2⟫_ℝ)
      outerTransverseMeasure) :
    (∫ z : OuterTorus × UnitSphere,
      ρ z.2 * M z.1 z.2 * ((R ^ 2)⁻¹ * sphereLaplacian (fun y => F z.1 y) z.2) +
      ρ z.2 * ⟪outerRotationGradient R (M z.1) z.2, outerRotationGradient R (F z.1) z.2⟫_ℝ +
      M z.1 z.2 * ⟪outerRotationGradient R ρ z.2, outerRotationGradient R (F z.1) z.2⟫_ℝ
        ∂outerTransverseMeasure) = 0 := by
  rw [outerTransverseMeasure, integral_prod _ hi]
  simp only [integral_outer_angular_product_div_eq_zero R hρ (hM _) (hF _), integral_zero]

end Transverse

section ModalShell

variable {R a b S ε : ℝ} {Ω : ℝ × ℝ}
local notation "⟪" x ", " y "⟫" => inner ℝ x y
local notation "Tr" => OuterTorus × UnitSphere

private theorem continuous_shell_modal_value (p : JoinedSmoothJetMode R a b) (z : ℂ) :
    Continuous (fun t : Tr => matchedTorusPair p.frequency t.1 (p.harmonic t.2) z) := by
  unfold matchedTorusPair
  have hY : Continuous (fun t : Tr => p.harmonic t.2) :=
    p.solid.contDiff.continuous.comp (continuous_subtypeVal.comp continuous_snd)
  have hχ : Continuous (fun t : Tr => ((ballTimeCharacter p.frequency) t.1 * z).re) :=
    Complex.continuous_re.comp (((ballTimeCharacter p.frequency).continuous.comp continuous_fst).mul_const z)
  exact hY.mul (hχ.const_mul 2)

private theorem continuous_shell_modal_gradient (p : JoinedSmoothJetMode R a b) (S : ℝ) (z : ℂ) :
    Continuous (fun t : Tr => outerRotationGradient S
      (fun y => matchedTorusPair p.frequency t.1 (p.harmonic y) z) t.2) := by
  simp_rw [outerRotationGradient_matchedTorusPair S p.frequency _ p.solid.contDiff]
  have hY : Continuous (fun t : Tr => outerRotationGradient S p.harmonic t.2) :=
    (continuous_outerRotationGradient S p.solid.contDiff).comp (continuous_subtypeVal.comp continuous_snd)
  have hχ : Continuous (fun t : Tr => ((ballTimeCharacter p.frequency) t.1 * z).re) :=
    Complex.continuous_re.comp (((ballTimeCharacter p.frequency).continuous.comp continuous_fst).mul_const z)
  exact (show Continuous (fun t : Tr => matchedTorusPair p.frequency t.1 1 z) by
    simpa only [matchedTorusPair, one_mul] using hχ.const_mul 2).smul hY

/-- In physical-area slices, the actual modal angular Laplacian and
rotation-gradient slots satisfy the angular Green identity. -/
theorem JoinedSmoothJetMode.shellSlice_angular_green (p q : JoinedSmoothJetMode R a b)
    (z w : ℂ) :
    let L : ℝ := (S ^ 2)⁻¹ * (-(p.degree : ℝ) * (p.degree + 1))
    ⟪p.shellSlice S ((L : ℂ) * z), q.shellSlice S w⟫ =
      -⟪joinedShellModalGradient S p.frequency p.solid.contDiff z,
        joinedShellModalGradient S q.frequency q.solid.contDiff w⟫ := by
  intro L
  let F := fun θ y => matchedTorusPair p.frequency θ (p.harmonic y) z
  let M := fun θ y => matchedTorusPair q.frequency θ (q.harmonic y) w
  let lap := fun θ y => matchedTorusPair p.frequency θ (p.harmonic y) ((L : ℂ) * z)
  have hF (θ : OuterTorus) : ContDiff ℝ ∞ (F θ) := p.solid.contDiff.mul contDiff_const
  have hM (θ : OuterTorus) : ContDiff ℝ ∞ (M θ) := q.solid.contDiff.mul contDiff_const
  have hlap (θ : OuterTorus) (y : UnitSphere) :
      (S ^ 2)⁻¹ * sphereLaplacian (fun u => F θ u) y = lap θ y := by
    rw [p.solid.sphereLaplacian_matchedTorusPair]
    dsimp only [lap, L]
    rw [matchedTorusPair_real_mul]
    ring
  have hconst (y : Space) : outerRotationGradient S (fun _ => 1) y = 0 := by
    apply PiLp.ext
    intro ij
    simp [outerRotationGradient, scaledAngularWord, angularDerivative]
  let g := fun t : OuterTorus × UnitSphere => lap t.1 t.2 * M t.1 t.2
  let d := fun t : OuterTorus × UnitSphere =>
    ⟪outerRotationGradient S (F t.1) t.2, outerRotationGradient S (M t.1) t.2⟫
  have hg : Integrable g outerTransverseMeasure :=
    ((continuous_shell_modal_value p ((L : ℂ) * z)).mul (continuous_shell_modal_value q w))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hd : Integrable d outerTransverseMeasure :=
    ((continuous_shell_modal_gradient p S z).inner (continuous_shell_modal_gradient q S w))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have heq (t : OuterTorus × UnitSphere) :
      (1 : ℝ) * M t.1 t.2 * ((S ^ 2)⁻¹ * sphereLaplacian (fun y => F t.1 y) t.2) +
      1 * ⟪outerRotationGradient S (M t.1) t.2, outerRotationGradient S (F t.1) t.2⟫ +
      M t.1 t.2 * ⟪outerRotationGradient S (fun _ => 1) t.2, outerRotationGradient S (F t.1) t.2⟫ =
      g t + d t := by
    rw [hconst, hlap, inner_zero_left, mul_zero, add_zero, one_mul, one_mul,
      mul_comm (M t.1 t.2), real_inner_comm]
  have h := integral_joined_angular_product_div_eq_zero S (ρ := fun _ => 1) contDiff_const hM hF
    ((hg.add hd).congr (Filter.Eventually.of_forall fun t => (heq t).symm))
  simp_rw [heq] at h
  rw [integral_add hg hd] at h
  rw [L2.inner_def, L2.inner_def]
  have h₁ : (∫ t, ⟪p.shellSlice S ((L : ℂ) * z) t, q.shellSlice S w t⟫
      ∂(joinedAngularArea S • outerTransverseMeasure)) =
      ∫ t, g t ∂(joinedAngularArea S • outerTransverseMeasure) := by
    apply integral_congr_ae
    filter_upwards [joinedShellModalSlice_ae_eq S p.frequency p.solid.contDiff.continuous ((L : ℂ) * z),
      joinedShellModalSlice_ae_eq S q.frequency q.solid.contDiff.continuous w] with t ht ht'
    change p.shellSlice S ((L : ℂ) * z) t = _ at ht
    change q.shellSlice S w t = _ at ht'
    rw [ht, ht', Real.inner_apply]
  have h₂ : (∫ t, ⟪joinedShellModalGradient S p.frequency p.solid.contDiff z t,
      joinedShellModalGradient S q.frequency q.solid.contDiff w t⟫
      ∂(joinedAngularArea S • outerTransverseMeasure)) =
      ∫ t, d t ∂(joinedAngularArea S • outerTransverseMeasure) :=
    integral_congr_ae (by
      filter_upwards [joinedShellModalGradient_ae_eq S p.frequency p.solid.contDiff z,
        joinedShellModalGradient_ae_eq S q.frequency q.solid.contDiff w] with t ht ht'
      rw [ht, ht'])
  rw [h₁, h₂, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
    eq_neg_of_add_eq_zero_left h, smul_neg]

local notation "Slice" => Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure)

/-- Step 4 of the proof of Proposition 5.4 (the outer interval), for (5.40): the actual local
multiplier of a separated smooth jet is an ambient shell test. The time and angular slots are its
transverse derivatives. The exterior Green contribution is retained with its full coefficient, not
set to zero by the field's Dirichlet condition. -/
theorem JoinedSmoothJetMode.integral_shell_local_multiplier_add_form_eq_flux
    (p : JoinedSmoothJetMode R a b) (hR : 0 < R) (hab : a < b) (hε : ε ≠ 0)
    (c : OuterCoefficients) (hP : ContinuousOn c.P (Icc a b))
    (hb : ContinuousOn c.b (Icc a b)) (hq : ContinuousOn c.q (Icc a b))
    {Jd : ℝ → ℂ} (hJd : ContinuousOn Jd (Icc a b))
    (hdJ : ∀ x ∈ Ioo a b, HasDerivAt (fun x => (c.P x : ℂ) * p.shellRadial x) (Jd x) x) :
    let s := p.shellSlice S
    let ν := Complex.I * ((ε * matchedBallFrequency p.frequency Ω ε : ℝ) : ℂ)
    let lapScale : ℝ := (S ^ 2)⁻¹ * (-(p.degree : ℝ) * (p.degree + 1))
    let t := fun x => p.shellRadial x + (c.eta x : ℂ) * (ν * p.shellValue x) +
      ((c.eps * c.lam : ℝ) : ℂ) * p.shellValue x
    ∃ w : JoinedPhysicalModalL2 R a b S,
      (∫ x in a..b, ⟪s (Jd x) + c.k • s (ν * p.shellRadial x) +
        (c.b x / 4) • s ((lapScale : ℂ) * p.shellValue x) -
        (c.eps * c.B) • s (p.shellRadial x) - c.q x • s (p.shellValue x), s (t x)⟫) +
      joinedFullDomainShellEnergyForm c hP hb hq (p.jet ε Ω S hR hab) w =
        c.P b * ⟪s (p.shellRadial b), s (t b)⟫ - c.P a * ‖s (p.shellRadial a)‖ ^ 2 := by
  intro s ν lapScale t
  have hU := (contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc hab)).mp p.shell_smooth |>.2
  change ContDiffOn ℝ ∞ p.shellRadial (Icc a b) at hU
  have hη : ContDiff ℝ ∞ (fun x => (c.eta x : ℂ)) := by
    apply Complex.ofRealCLM.contDiff.comp
    change ContDiff ℝ ∞ (fun x : ℝ => -c.lam * (1 + c.eps * (c.xc - x) / c.K))
    have h : ContDiff ℝ ∞ (fun x : ℝ => c.xc - x) := contDiff_const.sub contDiff_id
    exact contDiff_const.mul (contDiff_const.add ((contDiff_const.mul h).div_const c.K))
  have ht : ContDiffOn ℝ ∞ t (Icc a b) :=
    (hU.add (hη.contDiffOn.mul (contDiffOn_const.mul p.shell_smooth))).add
      (contDiffOn_const.mul p.shell_smooth)
  let td := derivWithin t (Icc a b)
  have htd := ((contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc hab)).mp ht).2.continuousOn
  have hc {f : ℝ → ℂ} (hf : ContinuousOn f (Icc a b)) : ContinuousOn (s ∘ f) (Icc a b) :=
    s.continuous.comp_continuousOn hf
  have hG : ContinuousOn (joinedShellModalGradient S p.frequency p.solid.contDiff ∘ t) (Icc a b) :=
    (joinedShellModalGradient S p.frequency p.solid.contDiff).continuous.comp_continuousOn ht.continuousOn
  have hTa : t a = p.shellRadial a := by simp [t, p.outer]
  have he := integral_joined_shell_strong_add_ambient_form_eq_flux (ε := ε) (Ω := Ω)
    p hR hab c hP hb hq (hc hJd) (hc (hU.continuousOn.const_mul ν))
    (hc (p.shell_smooth.continuousOn.const_mul (lapScale : ℂ)))
    (hc ht.continuousOn) (hc htd) (hc (ht.continuousOn.const_mul ν)) hG
  have hJs (x : ℝ) (hx : x ∈ Ioo a b) :
      HasDerivAt (fun y => c.P y • s (p.shellRadial y)) (s (Jd x)) x := by
    have hp := s.hasFDerivAt.comp_hasDerivAt x (hdJ x hx)
    simpa only [Function.comp_def, ← Complex.real_smul, map_smul] using hp
  have htD (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt (s ∘ t) (s (td x)) x := by
    have hd := (ht.differentiableOn (by simp) x (Ioo_subset_Icc_self hx)).hasDerivWithinAt
    exact s.hasFDerivAt.comp_hasDerivAt x (hd.hasDerivAt
      (Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Ioo_subset_Icc_self))
  have hh := he hJs htD (fun x _ => shellSlice_time_skew (Ω := Ω) hε p p (p.shellRadial x) (t x))
    (fun x _ => p.shellSlice_angular_green p (p.shellValue x) (t x))
  refine ⟨joinedShellAmbientTest (R := R) (hc ht.continuousOn) (hc htd)
    (hc (ht.continuousOn.const_mul ν)) hG, ?_⟩
  change _ + _ = c.P b * ⟪s (p.shellRadial b), s (t b)⟫ -
    c.P a * ⟪s (p.shellRadial a), s (t a)⟫ at hh
  simpa only [Function.comp_apply, hTa, real_inner_self_eq_norm_sq] using hh

/-- Pointwise readback of the shell multiplier used in the ambient test.
The radial, phase and mass factors are those of the physical orbit field. -/
theorem JoinedSmoothJetMode.shell_local_multiplier_ae_eq
    (p : JoinedSmoothJetMode R a b) (c : OuterCoefficients) (x : ℝ) :
    let ν := Complex.I * ((ε * matchedBallFrequency p.frequency Ω ε : ℝ) : ℂ)
    let F := fun r θ y => matchedTorusPair p.frequency θ (p.harmonic y) (p.shellValue r)
    let U := fun r θ y => matchedTorusPair p.frequency θ (p.harmonic y) (p.shellRadial r)
    let V := fun r θ y => matchedTorusPair p.frequency θ (p.harmonic y) (ν * p.shellValue r)
    p.shellSlice S (p.shellRadial x + (c.eta x : ℂ) * (ν * p.shellValue x) +
      ((c.eps * c.lam : ℝ) : ℂ) * p.shellValue x) =ᵐ[joinedAngularArea S • outerTransverseMeasure]
      fun z => c.multiplier (outerOrbitFields S (ε • ballPhysicalTorusVelocity Ω ε) F U V z.1 z.2) x 0 := by
  intro ν F U V
  refine (joinedShellModalSlice_ae_eq S p.frequency p.solid.contDiff.continuous _).trans
    (Filter.Eventually.of_forall fun z => ?_)
  simp only [OuterCoefficients.multiplier, outerOrbitFields, outerPhaseShift_zero, add_zero, F, U, V,
    matchedTorusPair_add_amplitude, matchedTorusPair_real_mul]

end ModalShell

section Commutator

variable {a b S : ℝ}
local notation "Hx" => JoinedPhysicalShellScalarL2 a b S
local notation "Vx" => Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure)

private theorem lipschitz_shell_eta (c : OuterCoefficients) :
    LipschitzWith ⟨|c.eps * c.lam / c.K|, abs_nonneg _⟩ c.eta := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, Real.dist_eq, show c.eta x - c.eta y = (c.eps * c.lam / c.K) * (x - y) by
    unfold OuterCoefficients.eta
    simp only [div_eq_mul_inv]
    ring, abs_mul]
  exact le_rfl

/-- Section 5.4, (5.36): the concrete affine temporal coefficient has a commutator with the
differentiated radial kernel that is uniform in the averaging width. This estimate uses compression,
not an assertion that raw finite-interval differentiation commutes with extension by zero. -/
theorem norm_joinedShellAverageDeriv_eta_comm_le (τ : ℝ) (c : OuterCoefficients)
    (M : Hx →L[ℝ] Hx)
    (hM : ∀ u : Hx, M u =ᵐ[shellIntervalMeasure a b] fun x => c.eta x • u x) :
    ‖(joinedShellAverageDeriv a b S τ).comp M - M.comp (joinedShellAverageDeriv a b S τ)‖ ≤
      |c.eps * c.lam / c.K| * ∫ v : ℝ, ‖deriv joinedShellKernel v‖ * |v| := by
  let m := fun x => c.eta x • ContinuousLinearMap.id ℝ Vx
  have hm : LipschitzWith ⟨|c.eps * c.lam / c.K|, abs_nonneg _⟩ m := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, show m x - m y = (c.eta x - c.eta y) • ContinuousLinearMap.id ℝ Vx by
      exact (sub_smul ..).symm]
    calc
      _ ≤ ‖c.eta x - c.eta y‖ * ‖ContinuousLinearMap.id ℝ Vx‖ := norm_smul_le _ _
      _ ≤ _ := (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le).trans
        (by rw [← dist_eq_norm]; exact (lipschitz_shell_eta c).dist_le_mul x y)
  exact norm_joinedShellAverageDeriv_comm_le τ M m hm hM

/-- Multiplication by the actual temporal coefficient on the native shell. -/
noncomputable def joinedShellEta (a b S : ℝ) (c : OuterCoefficients) :
    JoinedPhysicalShellScalarL2 a b S →L[ℝ] JoinedPhysicalShellScalarL2 a b S :=
  mulShellCoeff (a := a) (b := b) (V := Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure))
    (lipschitz_shell_eta c).continuous.continuousOn

theorem joinedShellEta_ae (c : OuterCoefficients) (u : Hx) :
    joinedShellEta a b S c u =ᵐ[shellIntervalMeasure a b] fun x => c.eta x • u x :=
  mulEnergyCoeff_ae (shell_memLp_top (lipschitz_shell_eta c).continuous.continuousOn) u

/-- Uniform concrete radial commutator for the native temporal multiplier. -/
theorem norm_joinedShellAverageDeriv_joinedShellEta_comm_le (τ : ℝ) (c : OuterCoefficients) :
    let M := joinedShellEta a b S c
    ‖(joinedShellAverageDeriv a b S τ).comp M - M.comp (joinedShellAverageDeriv a b S τ)‖ ≤
      |c.eps * c.lam / c.K| * ∫ v : ℝ, ‖deriv joinedShellKernel v‖ * |v| :=
  norm_joinedShellAverageDeriv_eta_comm_le τ (a := a) (b := b) (S := S) c _ (joinedShellEta_ae c)

/-- The native temporal test has the constant `5 λ`, as in step 5 of the proof of Proposition 5.7.
The length assumption is the outer annulus primitive bound. -/
theorem norm_joinedShellEta_apply_le (c : OuterCoefficients) (he : 0 ≤ c.eps)
    (hK : 0 < c.K) (hlam : 0 ≤ c.lam) (hlen : c.eps * (c.xc - a) / c.K ≤ 4)
    (u : JoinedPhysicalShellScalarL2 a c.xc S) :
    ‖joinedShellEta a c.xc S c u‖ ≤ 5 * c.lam * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [joinedShellEta_ae c u,
    ae_restrict_mem (μ := volume) (s := Ioc a c.xc) measurableSet_Ioc] with x hx hxm
  rw [hx, norm_smul, Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have hδ : 0 ≤ c.eps * (c.xc - x) / c.K :=
    div_nonneg (mul_nonneg he (sub_nonneg.mpr hxm.2)) hK.le
  have hδ' : c.eps * (c.xc - x) / c.K ≤ 4 :=
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sub_le_sub_left hxm.1.le _) he) hK.le).trans hlen
  rw [OuterCoefficients.eta, neg_mul, abs_neg, abs_of_nonneg (by positivity)]
  calc
    _ ≤ c.lam * 5 := mul_le_mul_of_nonneg_left (by linarith only [hδ']) hlam
    _ = _ := mul_comm ..

end Commutator

section BasicB

variable {a b S τ : ℝ}
local notation "Hx" => JoinedPhysicalShellScalarL2 a b S
local notation "⟪" x ", " y "⟫" => inner ℝ x y

private theorem split_joined_source_pairing {X L R Q J E T M U hx : Hx} {δ : ℝ}
    (hX : X = L + R + δ • U) (heq : hx = X + (Q + J) + E) :
    ⟪hx, M + T⟫ = ⟪X, M⟫ + ⟪Q + J, M⟫ + ⟪L, T⟫ +
      ⟪δ • U, T⟫ + ⟪R + (Q + J), T⟫ + ⟪E, M + T⟫ := by
  have hh : ⟪X, T⟫ = ⟪L, T⟫ + ⟪R, T⟫ + ⟪δ • U, T⟫ := by rw [hX, inner_add_left, inner_add_left]
  rw [heq, inner_add_left, inner_add_left, inner_add_right, inner_add_right, hh]
  simp only [inner_add_left]
  ring

/-- Proposition 5.7, (5.40), conditional on strong local coercivity and on bounds for the remaining
nondamping perturbations. The shell source is a vector equation, and its additional test and its
damping use the actual compressed radial average. The signed wave bound is assumed in integrated
form over the whole phase torus (not fibrewise, which is false in general). -/
theorem joined_basic_B_of_integrated_wave_test
    (S₀ W : Hx →L[ℝ] Hx) {U V F MV X L R Q J E hx : Hx}
    {ε lam K B C Cwave rRadial rWave A Ib pb Cb Sb : ℝ} {j m N : ℕ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hlam : 0 < lam) (hK : 1 ≤ K)
    (hC : 0 ≤ C) (hCwave : 0 ≤ Cwave) (hr : 0 ≤ rRadial) (hrw : 0 ≤ rWave)
    (hIb : 0 ≤ Ib) (hCb : 0 ≤ Cb) (hSb : 0 ≤ Sb)
    (hF : ‖F‖ ≤ (4 * K / ε) * ‖U‖) (hM : ‖MV‖ ≤ 5 * lam * ‖V‖)
    (hX : X = L + R + (-(ε * B)) • U) (heq : hx = X + (Q + J) + E)
    (hbase : ⟪X, U + (MV + (ε * lam) • F)⟫ - pb ≤ -Ib - ε * (7 / 30 * ‖U‖ ^ 2 +
      (lam / K / 5) * ‖V‖ ^ 2 + (lam / 8) * A ^ 2))
    (hEta : |⟪Q, MV⟫| ≤ C * ε * lam * ‖U‖ ^ 2 + C * ε * (ε * lam / K) * ‖U‖ * ‖V‖)
    (hMass : |⟪Q, (ε * lam) • F⟫| ≤ C * ε ^ 2 * lam * ‖U‖ ^ 2)
    (hJ : |⟪J, MV + (ε * lam) • F⟫| ≤
      C * ε * lam * ‖U‖ * ‖V‖ + C * ε ^ 2 * lam * ‖U‖ * ‖F‖)
    (hDamp : |B| * ‖S₀‖ ≤ C)
    (hbudget : outerZeroOrderBudget ε lam K C Cwave rRadial rWave m N ≤ 1 / 16) :
    let avg := joinedShellAverage a b S τ
    let T := ε • joinedPairingMultiplier avg S₀ U
    let WU := joinedPairingMultiplier avg W U
    let E₀ := Ib + ε * (‖U‖ ^ 2 + (lam / K) * ‖V‖ ^ 2 + lam * A ^ 2)
    let ℬ := (Real.sqrt ε)⁻¹ * Real.sqrt E₀
    (|⟪L, T⟫ + ε * ((j : ℝ) + 1 / 2) * ⟪WU, U⟫| ≤
      ε * (Cwave * (m + 1) / Real.sqrt N + rWave) * ‖U‖ ^ 2) →
    (|⟪Q + J, U⟫ - ε * ((j : ℝ) + 1 / 2) * ⟪WU, U⟫| ≤ ε * rRadial * ‖U‖ ^ 2) →
    (|⟪R + (Q + J), T⟫| ≤ C * ε ^ 2 * ‖U‖ ^ 2) →
    (|⟪E, U + (MV + (ε * lam) • F) + T⟫| ≤ E₀ / 32) →
    (|pb| ≤ Cb * Sb * ℬ) →
    ε * ℬ ≤ ((1 + 5 * Real.sqrt (lam * K) + 4 * (lam * K) + ε * ‖S₀‖) * ‖hx‖ + Cb * Sb) / (1 / 32) := by
  intro avg T WU E₀ ℬ hWave hRad hDiv hErr hBall
  let M := U + (MV + (ε * lam) • F)
  have hdamp : |⟪(-(ε * B)) • U, T⟫| ≤ C * ε ^ 2 * ‖U‖ ^ 2 :=
    (abs_inner_joinedShellAverage_damping_le (τ := τ) S₀ ε B U).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDamp (sq_nonneg ε)) (sq_nonneg ‖U‖))
  have herr : ⟪E, M + T⟫ ≤ (1 / 16 - 1 / 32) * E₀ :=
    ((le_abs_self _).trans hErr).trans_eq (by ring)
  have h := joined_basic_coercive_of_local_and_wave_test hε hε₁ hlam hK
    hC hCwave hr hrw hF hIb hbase hRad hWave hEta hMass hJ hdamp hDiv hbudget herr
  have hp := split_joined_source_pairing (M := M) (T := T) hX heq
  change (1 / 32) * E₀ ≤ pb - _ at h
  rw [← hp] at h
  exact joined_basic_B_of_absorbed_pairing (τ := τ) hε hlam.le (zero_lt_one.trans_le hK)
    (by norm_num : (0 : ℝ) < 1 / 32) hIb hCb hSb hF hM h hBall

end BasicB

end NLW
