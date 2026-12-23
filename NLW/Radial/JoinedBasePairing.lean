module

public import NLW.Radial.JoinedCompatibleSpace
public import NLW.Radial.OuterAveragedDivergenceEnergy
public import NLW.Radial.JoinedBasicCoercivity

import all NLW.Radial.JoinedCompatibleSpace
import all NLW.Radial.JoinedFullDomainForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The local multiplier and the native joined pairing

Section 5.4, (5.40). The exterior term cannot be dropped in converting a strong pairing against the
local multiplier to a first-order Green form: the field is Dirichlet, but its multiplier need not be
Dirichlet.
-/

public section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace Interval

namespace NLW

section Shell

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {a b : ℝ}
local notation "⟪" x ", " y "⟫" => inner ℝ x y

private theorem integral_inner_product_rule (hab : a ≤ b)
    {J J' T T' : ℝ → H}
    (hJ : ContinuousOn J (Icc a b)) (hJ' : ContinuousOn J' (Icc a b))
    (hT : ContinuousOn T (Icc a b)) (hT' : ContinuousOn T' (Icc a b))
    (hdJ : ∀ x ∈ Ioo a b, HasDerivAt J (J' x) x)
    (hdT : ∀ x ∈ Ioo a b, HasDerivAt T (T' x) x) :
    (∫ x in a..b, ⟪J' x, T x⟫ + ⟪J x, T' x⟫) = ⟪J b, T b⟫ - ⟪J a, T a⟫ :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hJ.inner hT)
    (fun x hx => (HasDerivAt.inner ℝ (hdJ x hx) (hdT x hx)).congr_deriv (add_comm _ _))
    (((hJ'.inner hT).add (hJ.inner hT')).intervalIntegrable_of_Icc hab)

/-- Section 5.4, (5.40), shell Green identity in the native abscissa. `D₀U` and `L` denote the
transverse derivatives of the radial slot and `Δ*F`, and `Vt` and `Gt` are the time and angular
derivatives of the test. The same identity holds on slices with the angular density in the inner
product, provided the weighted angular Green identity is used (with its weight-gradient term kept
separately). -/
theorem integral_joined_shell_strong_eq_green
    {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (c : OuterCoefficients) (hab : a ≤ b)
    {F U D₀U L J' T T' Vt : ℝ → H} {Grad Gt : ℝ → G}
    (hP : ContinuousOn c.P (Icc a b)) (hb : ContinuousOn c.b (Icc a b))
    (hq : ContinuousOn c.q (Icc a b))
    (hF : ContinuousOn F (Icc a b)) (hU : ContinuousOn U (Icc a b))
    (hJ' : ContinuousOn J' (Icc a b)) (hD₀U : ContinuousOn D₀U (Icc a b))
    (hL : ContinuousOn L (Icc a b)) (hT : ContinuousOn T (Icc a b))
    (hT' : ContinuousOn T' (Icc a b)) (hVt : ContinuousOn Vt (Icc a b))
    (hGrad : ContinuousOn Grad (Icc a b)) (hGt : ContinuousOn Gt (Icc a b))
    (hdJ : ∀ x ∈ Ioo a b, HasDerivAt (fun y => c.P y • U y) (J' x) x)
    (hdT : ∀ x ∈ Ioo a b, HasDerivAt T (T' x) x)
    (hTime : ∀ x ∈ Ioo a b, ⟪D₀U x, T x⟫ = -⟪U x, Vt x⟫)
    (hAngular : ∀ x ∈ Ioo a b, ⟪L x, T x⟫ = -⟪Grad x, Gt x⟫) :
    (∫ x in a..b, ⟪J' x + c.k • D₀U x + (c.b x / 4) • L x -
        (c.eps * c.B) • U x - c.q x • F x, T x⟫) +
      (∫ x in a..b, c.P x * ⟪U x, T' x⟫ + c.k * ⟪U x, Vt x⟫ +
        (c.eps * c.B) * ⟪U x, T x⟫ + (c.b x / 4) * ⟪Grad x, Gt x⟫ +
        c.q x * ⟪F x, T x⟫) = c.P b * ⟪U b, T b⟫ - c.P a * ⟪U a, T a⟫ := by
  have hi (f : ℝ → ℝ) (hf : ContinuousOn f (Icc a b)) :=
    hf.intervalIntegrable_of_Icc (μ := volume) hab
  have i₁ : IntervalIntegrable (fun x => ⟪J' x + c.k • D₀U x + (c.b x / 4) • L x -
        (c.eps * c.B) • U x - c.q x • F x, T x⟫) volume a b :=
    hi _ (((((hJ'.add (hD₀U.const_smul c.k)).add ((hb.div_const 4).smul hL)).sub
      (hU.const_smul (c.eps * c.B))).sub (hq.smul hF)).inner hT)
  have i₂ : IntervalIntegrable (fun x => c.P x * ⟪U x, T' x⟫ + c.k * ⟪U x, Vt x⟫ +
        (c.eps * c.B) * ⟪U x, T x⟫ + (c.b x / 4) * ⟪Grad x, Gt x⟫ +
        c.q x * ⟪F x, T x⟫) volume a b :=
    hi _ (((((hP.mul (hU.inner hT')).add ((hU.inner hVt).const_mul c.k)).add
      ((hU.inner hT).const_mul (c.eps * c.B))).add ((hb.div_const 4).mul (hGrad.inner hGt))).add
      (hq.mul (hF.inner hT)))
  rw [← intervalIntegral.integral_add i₁ i₂]
  calc
    _ = ∫ x in a..b, ⟪J' x, T x⟫ + ⟪c.P x • U x, T' x⟫ := by
      apply intervalIntegral.integral_congr_Ioo_of_le hab
      intro x hx
      simp only [inner_sub_left, inner_add_left, real_inner_smul_left, hTime x hx, hAngular x hx]
      ring
    _ = _ := by
      simpa only [Pi.smul_apply, real_inner_smul_left] using
        integral_inner_product_rule (J := fun x => c.P x • U x) hab
          (hP.smul hU) hJ' hT hT' hdJ hdT

/-- At the Dirichlet end the local multiplier has value `U(a)`, not zero.
Consequently the unintegrated Green boundary term there is
`-P(a)‖U(a)‖²`; after the radial multiplier integration by parts the
corresponding energy flux is half of this term. -/
theorem joined_shell_local_test_left_flux (c : OuterCoefficients)
    {F U V : ℝ → H} (hF : F a = 0) (hV : V a = 0) :
    -(c.P a * ⟪U a, U a + (c.eta a • V a + (c.eps * c.lam) • F a)⟫) =
      -(c.P a * ‖U a‖ ^ 2) := by
  rw [hF, hV, smul_zero, smul_zero, add_zero, add_zero, real_inner_self_eq_norm_sq]

/-- Exact contribution of the radial test `U` to the radial divergence and
leading damping on the shell. At the exterior Dirichlet end the multiplier
reduces to this test, so the remaining flux is `-P(a)‖U(a)‖²/2`. -/
theorem integral_joined_shell_radial_damping
    (c : OuterCoefficients) (hab : a ≤ b) {U U' : ℝ → H} {P' : ℝ → ℝ}
    (hP : ContinuousOn c.P (Icc a b)) (hP' : ContinuousOn P' (Icc a b))
    (hU : ContinuousOn U (Icc a b)) (hU' : ContinuousOn U' (Icc a b))
    (hdP : ∀ x ∈ Ioo a b, HasDerivAt c.P (P' x) x)
    (hdU : ∀ x ∈ Ioo a b, HasDerivAt U (U' x) x) :
    (∫ x in a..b, ⟪P' x • U x + c.P x • U' x - (c.eps * c.B) • U x, U x⟫) =
      (c.P b * ‖U b‖ ^ 2 - c.P a * ‖U a‖ ^ 2) / 2 +
        ∫ x in a..b, (P' x / 2 - c.eps * c.B) * ‖U x‖ ^ 2 := by
  let E := fun x => c.P x / 2 * ⟪U x, U x⟫
  let D := fun x => P' x / 2 * ⟪U x, U x⟫ + c.P x * ⟪U' x, U x⟫
  let R := fun x => (P' x / 2 - c.eps * c.B) * ‖U x‖ ^ 2
  have hEc : ContinuousOn E (Icc a b) := (hP.div_const 2).mul (hU.inner hU)
  have hDc : ContinuousOn D (Icc a b) :=
    ((hP'.div_const 2).mul (hU.inner hU)).add (hP.mul (hU'.inner hU))
  have hRc : ContinuousOn R (Icc a b) :=
    ((hP'.div_const 2).sub continuousOn_const).mul (hU.norm.pow 2)
  have hd (x : ℝ) (hx : x ∈ Ioo a b) : HasDerivAt E (D x) x := by
    apply (((hdP x hx).div_const 2).mul (HasDerivAt.inner ℝ (hdU x hx) (hdU x hx))).congr_deriv
    dsimp only [D]
    rw [real_inner_comm (U x) (U' x)]
    ring
  calc
    _ = ∫ x in a..b, D x + R x := by
      apply intervalIntegral.integral_congr
      intro x _
      simp only [D, R, inner_sub_left, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add (hDc.intervalIntegrable_of_Icc hab) (hRc.intervalIntegrable_of_Icc hab),
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hEc hd
          (hDc.intervalIntegrable_of_Icc hab)]
      simp only [E, R, real_inner_self_eq_norm_sq]
      ring

/-- Radial Green identity on the physical ball: the center flux vanishes
because the spherical Jacobian vanishes there, even when the regular
unweighted test has a nonzero value at the axis. -/
theorem integral_joined_ball_radial_green {R : ℝ} (hR : 0 ≤ R)
    {J J' T T' : ℝ → H}
    (hJ : ContinuousOn J (Icc 0 R)) (hJ' : ContinuousOn J' (Icc 0 R))
    (hT : ContinuousOn T (Icc 0 R)) (hT' : ContinuousOn T' (Icc 0 R))
    (hdJ : ∀ x ∈ Ioo 0 R, HasDerivAt (fun y => Real.sinh y ^ 2 • J y) (J' x) x)
    (hdT : ∀ x ∈ Ioo 0 R, HasDerivAt T (T' x) x) :
    (∫ x in 0..R, ⟪J' x, T x⟫ + Real.sinh x ^ 2 * ⟪J x, T' x⟫) =
      Real.sinh R ^ 2 * ⟪J R, T R⟫ := by
  have hc : ContinuousOn (fun y => Real.sinh y ^ 2 • J y) (Icc 0 R) :=
    (Real.continuous_sinh.pow 2).continuousOn.smul hJ
  simpa only [real_inner_smul_left, Real.sinh_zero, zero_pow (by decide : (2 : ℕ) ≠ 0),
    zero_mul, sub_zero] using integral_inner_product_rule hR hc hJ' hT hT' hdJ hdT

end Shell

section Trace

variable {ε R a b S : ℝ} {Ω : ℝ × ℝ}
local notation "Slice" => (Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure))

/-- On a smooth core jet the outer local multiplier, read as a transverse
slice, is its radial slice at the Dirichlet endpoint. Thus a nonzero radial
slice rules out realizing the multiplier by the value profile of another
smooth Dirichlet core jet. -/
theorem JoinedSmoothJetMode.localMultiplier_ne_dirichlet_of_radial_ne_zero
    (p q : JoinedSmoothJetMode R a b) (c : OuterCoefficients)
    (h : p.shellSlice S (p.shellRadial a) ≠ 0) :
    (fun x => p.shellSlice S (p.shellRadial x + (c.eta x : ℂ) *
      (Complex.I * ((ε * matchedBallFrequency p.frequency Ω ε : ℝ) : ℂ) * p.shellValue x) +
      ((c.eps * c.lam : ℝ) : ℂ) * p.shellValue x)) ≠
    (fun x => q.shellSlice S (q.shellValue x) : ℝ → Slice) := by
  intro heq
  have ha := congrFun heq a
  simp only [p.outer, q.outer, mul_zero, add_zero, map_zero] at ha
  exact h ha

/-- Value matching and the Dirichlet trace on the smooth core do not
constrain the shell normal trace. A quadratic perturbation leaves the entire
ball jet and the two shell values unchanged while prescribing the change of
the shell normal derivative at the seam. -/
theorem JoinedSmoothJetMode.exists_shellRadial_shift
    (p : JoinedSmoothJetMode R a b) (hab : a < b) (d : ℂ) :
    ∃ q : JoinedSmoothJetMode R a b,
      q.ballQuotient = p.ballQuotient ∧ q.frequency = p.frequency ∧
      q.harmonic = p.harmonic ∧ q.shellValue b = p.shellValue b ∧
      q.shellRadial b = p.shellRadial b + d ∧ q.shellRadial a = p.shellRadial a - d := by
  let k : ℂ := d / ((b - a : ℝ) : ℂ)
  let s : ℝ → ℂ := fun x => ((x : ℂ) - a) * ((x : ℂ) - b) * k
  have hs : ContDiff ℝ ∞ s :=
    (((Complex.ofRealCLM.contDiff.sub contDiff_const).mul
      (Complex.ofRealCLM.contDiff.sub contDiff_const)).mul contDiff_const)
  have hsa : s a = 0 := by simp [s]
  have hsb : s b = 0 := by simp [s]
  let q : JoinedSmoothJetMode R a b := {p with
    shellValue := fun x => p.shellValue x + s x
    shell_smooth := p.shell_smooth.add hs.contDiffOn
    seam := by rw [hsb, add_zero, p.seam]
    outer := by rw [hsa, p.outer, add_zero] }
  have hsD (x : ℝ) : HasDerivAt s ((((x : ℂ) - b) + ((x : ℂ) - a)) * k) x := by
    have hc : HasDerivAt (fun u : ℝ => (u : ℂ)) 1 x :=
      Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := x)
    simpa only [s, one_mul, mul_one, add_comm] using
      (((hc.sub_const (a : ℂ)).fun_mul (hc.sub_const (b : ℂ))).mul_const k)
  have hqD (x : ℝ) (hx : x ∈ Icc a b) : q.shellRadial x =
      p.shellRadial x + ((((x : ℂ) - b) + ((x : ℂ) - a)) * k) :=
    ((p.shellValue_hasDerivWithinAt x hx).add (hsD x).hasDerivWithinAt).derivWithin
      ((uniqueDiffOn_Icc hab) x hx)
  have hba : ((b - a : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hab.ne')
  have hk : ((b - a : ℝ) : ℂ) * k = d := by
    dsimp [k]
    field_simp
  refine ⟨q, rfl, rfl, rfl, by change p.shellValue b + s b = _; rw [hsb, add_zero], ?_, ?_⟩
  · rw [hqD b ⟨hab.le, le_rfl⟩, sub_self, zero_add, ← Complex.ofReal_sub, hk]
  · rw [hqD a ⟨le_rfl, hab.le⟩, sub_self, add_zero, ← neg_sub, ← Complex.ofReal_sub,
      neg_mul, hk, sub_eq_add_neg]

end Trace

section NativeReadback

variable {R a b S ε : ℝ} {Ω : ℝ × ℝ}
local notation "τ" => shellIntervalMeasure a b
local notation "⟪" x ", " y "⟫" => inner ℝ x y

private theorem integral_inner_shell_slots {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (hab : a ≤ b)
    {f g : Lp H 2 τ} {F G : ℝ → H} (hf : f =ᵐ[τ] F) (hg : g =ᵐ[τ] G) :
    ⟪f, g⟫ = ∫ x in a..b, ⟪F x, G x⟫ := by
  rw [L2.inner_def, intervalIntegral.integral_of_le hab]
  apply integral_congr_ae
  filter_upwards [hf, hg] with x hx hy
  rw [hx, hy]

private theorem integral_inner_weighted_shell_slots {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (hab : a ≤ b)
    {f g : Lp H 2 τ} {F G : ℝ → H} (hf : f =ᵐ[τ] F) (hg : g =ᵐ[τ] G)
    {w : ℝ → ℝ} (hw : ContinuousOn w (Icc a b)) :
    ⟪mulShellCoeff hw f, g⟫ = ∫ x in a..b, w x * ⟪F x, G x⟫ := by
  have he : mulShellCoeff hw f =ᵐ[τ] fun x => w x • F x := by
    filter_upwards [mulEnergyCoeff_ae (shell_memLp_top hw) f, hf] with x hx hy
    rw [show mulShellCoeff hw f x = w x • f x from hx, hy]
  simpa only [real_inner_smul_left] using integral_inner_shell_slots hab he hg

/-- The native shell Green form on smooth separated compatible jets is
exactly the sum of the five slice integrals, with the native damping sign.
The result does not identify the multiplier itself with a compatible test. -/
theorem joinedFullDomainShellEnergyForm_jet_eq_integrals
    (p q : JoinedSmoothJetMode R a b) (hR : 0 < R) (hab : a < b)
    (c : OuterCoefficients) (hP : ContinuousOn c.P (Icc a b))
    (hb : ContinuousOn c.b (Icc a b)) (hq : ContinuousOn c.q (Icc a b)) :
    let u := p.jet ε Ω S hR hab
    let v := q.jet ε Ω S hR hab
    let F := p.shellSlice S ∘ p.shellValue
    let U := p.shellSlice S ∘ p.shellRadial
    let T := q.shellSlice S ∘ q.shellValue
    let T' := q.shellSlice S ∘ q.shellRadial
    let Vt := q.shellSlice S ∘ (fun x => Complex.I *
      ((ε * matchedBallFrequency q.frequency Ω ε : ℝ) : ℂ) * q.shellValue x)
    let A := joinedShellModalGradient S p.frequency p.solid.contDiff ∘ p.shellValue
    let At := joinedShellModalGradient S q.frequency q.solid.contDiff ∘ q.shellValue
    joinedFullDomainShellEnergyForm c hP hb hq u v =
      (∫ x in a..b, c.P x * ⟪U x, T' x⟫) + c.k * (∫ x in a..b, ⟪U x, Vt x⟫) +
      (c.eps * c.B) * (∫ x in a..b, ⟪U x, T x⟫) +
      (1 / 4 : ℝ) * (∫ x in a..b, c.b x * ⟪A x, At x⟫) +
      (∫ x in a..b, c.q x * ⟪F x, T x⟫) := by
  intro u v F U T T' Vt A At
  let s := fullShellScalarSlot (R := R) (a := a) (b := b) (S := S)
  let z := fullShellAngularSlot (R := R) (a := a) (b := b) (S := S)
  change ⟪mulShellCoeff hP (s 1 u), s 1 v⟫ + c.k * ⟪s 1 u, s 2 v⟫ +
    (c.eps * c.B) * ⟪s 1 u, s 0 v⟫ + (1 / 4 : ℝ) * ⟪mulShellCoeff hb (z u), z v⟫ +
    ⟪mulShellCoeff hq (s 0 u), s 0 v⟫ = _
  have pu : s 1 u =ᵐ[τ] U := p.shellScalar_ae (ε := ε) (Ω := Ω) (S := S) hR hab 1
  have pv : s 0 u =ᵐ[τ] F := p.shellScalar_ae hR hab 0
  have qt : s 0 v =ᵐ[τ] T := q.shellScalar_ae hR hab 0
  have qd : s 1 v =ᵐ[τ] T' := q.shellScalar_ae hR hab 1
  have qw : s 2 v =ᵐ[τ] Vt := q.shellScalar_ae hR hab 2
  have pg : z u =ᵐ[τ] A := p.shellGradient_ae hR hab
  have qg : z v =ᵐ[τ] At := q.shellGradient_ae hR hab
  rw [integral_inner_weighted_shell_slots hab.le pu qd hP,
    integral_inner_shell_slots hab.le pu qw, integral_inner_shell_slots hab.le pu qt,
    integral_inner_weighted_shell_slots hab.le pg qg hb,
    integral_inner_weighted_shell_slots hab.le pv qt hq]

private theorem shellSlice_hasDerivAt (p : JoinedSmoothJetMode R a b) {x : ℝ}
    (hx : x ∈ Ioo a b) : HasDerivAt (p.shellSlice S ∘ p.shellValue)
      (p.shellSlice S (p.shellRadial x)) x :=
  ((p.shellSlice S).hasFDerivAt.comp_hasDerivWithinAt x
    (p.shellValue_hasDerivWithinAt x (Ioo_subset_Icc_self hx))).hasDerivAt
    (Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Ioo_subset_Icc_self)

private theorem shellSlice_inner (p q : JoinedSmoothJetMode R a b) (z w : ℂ) :
    ⟪p.shellSlice S z, q.shellSlice S w⟫ = (joinedAngularArea S : ℝ) *
      ((∫ θ, matchedTorusPair p.frequency θ 1 z * matchedTorusPair q.frequency θ 1 w
        ∂outerTorusMeasure) * (∫ y : UnitSphere, p.harmonic y * q.harmonic y ∂sphereProb)) := by
  rw [L2.inner_def]
  trans ∫ t : OuterTorus × UnitSphere,
    (matchedTorusPair p.frequency t.1 1 z * matchedTorusPair q.frequency t.1 1 w) *
    (p.harmonic t.2 * q.harmonic t.2) ∂(joinedAngularArea S • outerTransverseMeasure)
  · apply integral_congr_ae
    filter_upwards [joinedShellModalSlice_ae_eq S p.frequency p.solid.contDiff.continuous z,
      joinedShellModalSlice_ae_eq S q.frequency q.solid.contDiff.continuous w] with t ht ht'
    change ((p.shellSlice S z : Lp ℝ 2 _) : _ → ℝ) t = _ at ht
    change ((q.shellSlice S w : Lp ℝ 2 _) : _ → ℝ) t = _ at ht'
    rw [ht, ht', Real.inner_apply]
    simp only [matchedTorusPair, one_mul]
    ring
  · rw [integral_smul_nnreal_measure, outerTransverseMeasure,
      integral_prod_mul (fun θ : OuterTorus => matchedTorusPair p.frequency θ 1 z *
        matchedTorusPair q.frequency θ 1 w) (fun y : UnitSphere => p.harmonic y * q.harmonic y)]
    rfl

private theorem shellSlice_time_skew (hε : ε ≠ 0) (p q : JoinedSmoothJetMode R a b)
    (z w : ℂ) :
    ⟪p.shellSlice S (Complex.I * ((ε * matchedBallFrequency p.frequency Ω ε : ℝ) : ℂ) * z),
      q.shellSlice S w⟫ =
    -⟪p.shellSlice S z,
      q.shellSlice S (Complex.I * ((ε * matchedBallFrequency q.frequency Ω ε : ℝ) : ℂ) * w)⟫ := by
  let f (p : JoinedSmoothJetMode R a b) (z : ℂ) θ := matchedTorusPair p.frequency θ 1 z
  let z' := Complex.I * ((ε * matchedBallFrequency p.frequency Ω ε : ℝ) : ℂ) * z
  let w' := Complex.I * ((ε * matchedBallFrequency q.frequency Ω ε : ℝ) : ℂ) * w
  have hc (p : JoinedSmoothJetMode R a b) (z : ℂ) : Continuous (f p z) := by
    unfold f matchedTorusPair
    exact continuous_const.mul (continuous_const.mul
      (Complex.continuous_re.comp ((ballTimeCharacter p.frequency).continuous.mul continuous_const)))
  have hz := integral_outer_torus_derivative_eq_zero (ε • ballPhysicalTorusVelocity Ω ε)
    ((hc p z).mul (hc q w)) (((hc p z').mul (hc q w)).add ((hc p z).mul (hc q w')))
    (fun θ => by
      have ht := (hasDerivAt_matchedTorusPair_shellFlow p.frequency Ω hε θ 1 z 0).fun_mul
        (hasDerivAt_matchedTorusPair_shellFlow q.frequency Ω hε θ 1 w 0)
      change HasDerivAt (fun t => f p z (θ + outerPhaseShift (ε • ballPhysicalTorusVelocity Ω ε) t) *
        f q w (θ + outerPhaseShift (ε • ballPhysicalTorusVelocity Ω ε) t))
        (f p z' θ * f q w θ + f p z θ * f q w' θ) 0
      simpa only [f, z', w', outerPhaseShift_zero, add_zero] using ht)
  have hi (p q : JoinedSmoothJetMode R a b) (z w : ℂ) :
      Integrable (fun θ => f p z θ * f q w θ) outerTorusMeasure :=
    ((hc p z).mul (hc q w)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ θ, f p z' θ * f q w θ + f p z θ * f q w' θ ∂outerTorusMeasure) = 0 at hz
  rw [integral_add (hi p q z' w) (hi p q z w')] at hz
  rw [shellSlice_inner, shellSlice_inner]
  change (joinedAngularArea S : ℝ) * ((∫ θ, f p z' θ * f q w θ ∂outerTorusMeasure) * _) = _
  rw [eq_neg_of_add_eq_zero_left hz]
  ring

/-- The lifted interface correction of the native form reduces to the two
seam traces. The time derivative is transferred by torus skew-adjointness,
with no radial boundary condition on the derivative slots. -/
theorem joinedFullDomainInterfaceForm_jet_eq_endpoint
    (p q : JoinedSmoothJetMode R a b) (hR : 0 < R) (hab : a < b) (hε : ε ≠ 0) (α vR : ℝ) :
    let u := p.jet ε Ω S hR hab
    let v := q.jet ε Ω S hR hab
    let F := p.shellSlice S ∘ p.shellValue
    let T := q.shellSlice S ∘ q.shellValue
    let Dt := fun (p : JoinedSmoothJetMode R a b) (f : ℝ → ℂ) x => p.shellSlice S
      (Complex.I * ((ε * matchedBallFrequency p.frequency Ω ε : ℝ) : ℂ) * f x)
    joinedFullDomainInterfaceForm ε α vR u v =
      radialConjugationLogRate α R * ⟪F b, T b⟫ -
      (radialConjugationShiftRate α vR / ε) * ⟪Dt p p.shellValue b, T b⟫ := by
  intro u v F T Dt
  let U := p.shellSlice S ∘ p.shellRadial
  let Td := q.shellSlice S ∘ q.shellRadial
  have hskew (x : ℝ) : ⟪Dt p p.shellRadial x, T x⟫ = -⟪U x, Dt q q.shellValue x⟫ :=
    shellSlice_time_skew (S := S) (Ω := Ω) hε p q (p.shellRadial x) (q.shellValue x)
  let s := fullShellScalarSlot (R := R) (a := a) (b := b) (S := S)
  have pu : s 1 u =ᵐ[τ] U := p.shellScalar_ae hR hab 1
  have pv : s 0 u =ᵐ[τ] F := p.shellScalar_ae hR hab 0
  have pw : s 2 u =ᵐ[τ] Dt p p.shellValue := p.shellScalar_ae hR hab 2
  have qt : s 0 v =ᵐ[τ] T := q.shellScalar_ae hR hab 0
  have qd : s 1 v =ᵐ[τ] Td := q.shellScalar_ae hR hab 1
  have qw : s 2 v =ᵐ[τ] Dt q q.shellValue := q.shellScalar_ae hR hab 2
  change radialConjugationLogRate α R * (⟪s 1 u, s 0 v⟫ + ⟪s 0 u, s 1 v⟫) -
    (radialConjugationShiftRate α vR / ε) * (⟪s 2 u, s 1 v⟫ - ⟪s 1 u, s 2 v⟫) = _
  rw [integral_inner_shell_slots hab.le pu qt, integral_inner_shell_slots hab.le pv qd,
    integral_inner_shell_slots hab.le pw qd, integral_inner_shell_slots hab.le pu qw]
  have hF : ContinuousOn F (Icc a b) := (p.shellSlice S).continuous.comp_continuousOn
    p.shell_smooth.continuousOn
  have hU : ContinuousOn U (Icc a b) := (p.shellSlice S).continuous.comp_continuousOn
    (p.shellRadial_continuousOn hab)
  have hT : ContinuousOn T (Icc a b) := (q.shellSlice S).continuous.comp_continuousOn
    q.shell_smooth.continuousOn
  have hTd : ContinuousOn Td (Icc a b) := (q.shellSlice S).continuous.comp_continuousOn
    (q.shellRadial_continuousOn hab)
  have hdt (p : JoinedSmoothJetMode R a b) (f : ℝ → ℂ)
      (hf : ContinuousOn f (Icc a b)) : ContinuousOn (Dt p f) (Icc a b) :=
    (p.shellSlice S).continuous.comp_continuousOn (hf.const_mul _)
  have hT0 : T a = 0 := by simp only [T, Function.comp_apply, q.outer, map_zero]
  have h₁ : (∫ x in a..b, ⟪U x, T x⟫) + (∫ x in a..b, ⟪F x, Td x⟫) = ⟪F b, T b⟫ := by
    rw [← intervalIntegral.integral_add ((hU.inner hT).intervalIntegrable_of_Icc hab.le)
      ((hF.inner hTd).intervalIntegrable_of_Icc hab.le),
      integral_inner_product_rule hab.le hF hU hT hTd (fun _ hx => shellSlice_hasDerivAt p hx)
        (fun _ hx => shellSlice_hasDerivAt q hx), hT0, inner_zero_right, sub_zero]
  have h₂ : (∫ x in a..b, ⟪Dt p p.shellValue x, Td x⟫) -
      (∫ x in a..b, ⟪U x, Dt q q.shellValue x⟫) = ⟪Dt p p.shellValue b, T b⟫ := by
    rw [← intervalIntegral.integral_sub
      (((hdt p _ p.shell_smooth.continuousOn).inner hTd).intervalIntegrable_of_Icc hab.le)
      ((hU.inner (hdt q _ q.shell_smooth.continuousOn)).intervalIntegrable_of_Icc hab.le)]
    calc
      _ = ∫ x in a..b, ⟪Dt p p.shellRadial x, T x⟫ + ⟪Dt p p.shellValue x, Td x⟫ := by
        apply intervalIntegral.integral_congr_Ioo_of_le hab.le
        intro x hx
        dsimp only
        rw [hskew x, sub_eq_neg_add]
      _ = _ := by
        rw [integral_inner_product_rule hab.le (hdt p _ p.shell_smooth.continuousOn)
          (hdt p _ (p.shellRadial_continuousOn hab)) hT hTd ?_ (fun _ hx => shellSlice_hasDerivAt q hx),
          hT0, inner_zero_right, sub_zero]
        intro x hx
        have hd := (p.shellValue_hasDerivWithinAt x (Ioo_subset_Icc_self hx)).hasDerivAt
          (Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Ioo_subset_Icc_self)
        exact (p.shellSlice S).hasFDerivAt.comp_hasDerivAt x (hd.const_mul _)
  rw [h₁, h₂]

end NativeReadback

section Assembly

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- Section 5.4, (5.40): the conjugated averaged shell perturbation paired against the three local
tests. `D`, `Y`, `Π`, `P`, `M` realize `∂ₓ`, `D₀ = Ω · ∂_Θ` (`∂_Ω` in the paper), `Πτ`, `P₁`, `η` on
a common smooth inner-product domain. The retained signed term is `w = ε σ₀ (W Πτ U, Πτ U)`, `σ₀ =
j₀ + 1/2`. The wave test must therefore bound `wave + w`, not `wave - w`. The two derivative
identities in this statement are for the interior averaging calculation, not for the unperturbed
finite-interval Green form. -/
theorem joined_averaged_local_pairing_bounds
    {D Y Avg P M W : Module.End ℝ H}
    (hD : ∀ x y, ⟪D x, y⟫ = -⟪x, D y⟫)
    (hY : ∀ x y, ⟪Y x, y⟫ = -⟪x, Y y⟫)
    (hP : P.IsSymmetric) (hM : M.IsSymmetric) (hAv : Avg.IsSymmetric)
    (hAvD : Commute Avg D) (hAvY : Commute Avg Y) (hDY : Commute D Y)
    (hMP : Commute M P) (hYM : Commute Y M) (hAvn : ∀ u, ‖Avg u‖ ≤ ‖u‖)
    {ε lam K C r d a : ℝ} (hε : 0 < ε) (hlam : 0 ≤ lam) (hK : 0 < K)
    (hC : 0 ≤ C) (hr : 0 ≤ r) (hda : d + a ≤ ε * lam / K)
    (hPn : ∀ u, ‖P u‖ ≤ C * ε * ‖u‖) (hMn : ∀ u, ‖M u‖ ≤ 5 * lam * ‖u‖)
    (hYP : ∀ u, ‖(Y * P - P * Y) u‖ ≤ C * ε * ‖u‖)
    (hDM : ∀ u, ‖(D * M - M * D) u‖ ≤ d * ‖u‖)
    (hcomm : ∀ u, ‖((Avg * M - M * Avg) * D) u‖ ≤ a * ‖u‖)
    (hP' : ∀ u, ‖(D * P - P * D) u‖ ≤ C * ε * ‖u‖)
    (hW : ∀ u, ‖(D * P - P * D - ε • W) u‖ ≤ (ε * r) * ‖u‖)
    {j m : ℕ} (hj : j ≤ m) (F : H) :
    let U := D F
    let V := Y F
    let Q := D (Avg (P (Avg U)))
    let J := (j : ℝ) • Avg ((D * P - P * D) (Avg U))
    let w := ε * ((j : ℝ) + 1 / 2) * ⟪W (Avg U), Avg U⟫
    let C₀ := 5 * ((m : ℝ) + 1) * C
    |⟪Q + J, U⟫ - w| ≤ ε * (((m : ℝ) + 1 / 2) * r) * ‖U‖ ^ 2 ∧
    |⟪Q, M V⟫| ≤ C₀ * ε * lam * ‖U‖ ^ 2 + C₀ * ε * (ε * lam / K) * ‖U‖ * ‖V‖ ∧
    |⟪Q, (ε * lam) • F⟫| ≤ C₀ * ε ^ 2 * lam * ‖U‖ ^ 2 ∧
    |⟪J, M V + (ε * lam) • F⟫| ≤ C₀ * ε * lam * ‖U‖ * ‖V‖ +
      C₀ * ε ^ 2 * lam * ‖U‖ * ‖F‖ := by
  intro U V Q J w C₀
  have hm : 0 ≤ (m : ℝ) := Nat.cast_nonneg _
  have hc₀ : C ≤ C₀ := by
    dsimp [C₀]
    nlinarith only [hC, mul_nonneg hm hC]
  have hc₁ : 5 * C / 2 ≤ C₀ := by
    dsimp [C₀]
    nlinarith only [hC, mul_nonneg hm hC]
  have hc₂ : (m : ℝ) * C * 5 ≤ C₀ := by
    dsimp [C₀]
    linarith only [hC]
  have hc₃ : (m : ℝ) * C ≤ C₀ := (by linarith only [mul_nonneg hm hC] : _ ≤ (m : ℝ) * C * 5).trans hc₂
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h := abs_inner_outer_averaged_radial_sub_le hD hP hAv hAvD.symm hAvn
      (mul_nonneg hε.le hr) hW hj U
    exact h.trans_eq (by ring)
  · have h := abs_inner_outer_averaged_eta_le hD hY hP hM hAv hAvD hAvY hDY hMP hYM hAvn
      (mul_nonneg hC hε.le) (mul_nonneg hC hε.le) (mul_nonneg (by norm_num) hlam)
      hPn hMn hYP hDM hcomm F
    refine h.trans (add_le_add ?_ ?_)
    · calc
        _ = (5 * C / 2) * ε * lam * ‖U‖ ^ 2 := by ring
        _ ≤ _ := by gcongr
    · calc
        _ ≤ C * ε * (ε * lam / K) * ‖U‖ * ‖V‖ := by gcongr
        _ ≤ _ := by gcongr
  · exact (abs_inner_outer_averaged_mass_le hD hAv hAvn hε.le hlam hC hPn F).trans
      (by gcongr)
  · refine (abs_inner_outer_averaged_coefficient_test_le hAvn hε.le hlam hC hP' hMn hj U V F).trans ?_
    calc
      _ = ((m : ℝ) * C * 5) * ε * lam * ‖U‖ * ‖V‖ +
          ((m : ℝ) * C) * ε ^ 2 * lam * ‖U‖ * ‖F‖ := by ring
      _ ≤ _ := by gcongr

/-- The radial divergence and the differentiated coefficient against the
additional test are non-wave terms. The three commutators bound the former;
the zeroth-order bound suffices for the latter. Here `P` is the sum of the
unperturbed radial coefficient and the sandwiched perturbation, `J` is the
sandwiched differentiated coefficient including `j₀`, and `S` is `Sτ`. -/
theorem abs_inner_joined_additional_radial_le
    {D P S J : Module.End ℝ H}
    (hD : ∀ x y, ⟪D x, y⟫ = -⟪x, D y⟫) (hP : P.IsSymmetric) (hS : S.IsSymmetric)
    {ε cSP cDP cDS cP cS cJ : ℝ} (hε : 0 ≤ ε)
    (hSP : ∀ u, ‖(S * P - P * S) (D u)‖ ≤ (ε * cSP) * ‖u‖)
    (hDP : ∀ u, ‖(D * P - P * D) u‖ ≤ (ε * cDP) * ‖u‖)
    (hDS : ∀ u, ‖(D * S - S * D) u‖ ≤ cDS * ‖u‖)
    (hPn : ∀ u, ‖P u‖ ≤ (ε * cP) * ‖u‖)
    (hSn : ∀ u, ‖S u‖ ≤ cS * ‖u‖)
    (hJn : ∀ u, ‖J u‖ ≤ (ε * cJ) * ‖u‖) (U : H) :
    |⟪D (P U) + J U, ε • S U⟫| ≤
      ((cSP + cDP * cS + cDS * cP) / 2 + cJ * cS) * ε ^ 2 * ‖U‖ ^ 2 := by
  have hd := two_abs_re_inner_divergence_symmetric_le_mul_norm_sq hD hP hS
    hSP hDP hDS hPn hSn U
  change 2 * |⟪D (P U), S U⟫| ≤ _ at hd
  have hd' : |⟪D (P U), S U⟫| ≤
      ((ε * cSP + ε * cDP * cS + cDS * (ε * cP)) / 2) * ‖U‖ ^ 2 := by
    linarith only [hd]
  have hj := (abs_real_inner_le_norm (J U) (S U)).trans
    (mul_le_mul (hJn U) (hSn U) (norm_nonneg _) ((norm_nonneg _).trans (hJn U)))
  rw [real_inner_smul_right, abs_mul, abs_of_nonneg hε, inner_add_left]
  calc
    _ ≤ ε * (|⟪D (P U), S U⟫| + |⟪J U, S U⟫|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) hε
    _ ≤ _ := (mul_le_mul_of_nonneg_left (add_le_add hd' hj) hε).trans_eq (by ring)

/-- Section 5.4, (5.40), non-wave absorption after the matched strong local Green estimate. The
quantity on the right retains `+w` in the positive energy convention, so adding the wave test
subtracts `wave + w`. The local matched estimate is already proved for physical multiplier fields by
`eventually_integral_radial_joined_pairing_le`; connecting those fields to the native compatible
form is a separate step. -/
theorem joined_base_pairing_le_of_local_estimate
    {ε lam K C r U V A F pb px Ib radial eta mass j damp div w err d : ℝ} {m : ℕ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hlam : 0 < lam) (hK : 1 ≤ K)
    (hC : 0 ≤ C) (hr : 0 ≤ r) (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hF : F ≤ (4 * K / ε) * U) (hIb : 0 ≤ Ib)
    (hbase : px - pb ≤ -Ib - ε * (7 / 30 * U ^ 2 + (lam / K / 5) * V ^ 2 + (lam / 8) * A ^ 2))
    (hRadial : |radial - w| ≤ ε * r * U ^ 2)
    (hEta : |eta| ≤ C * ε * lam * U ^ 2 + C * ε * (ε * lam / K) * U * V)
    (hMass : |mass| ≤ C * ε ^ 2 * lam * U ^ 2)
    (hJ : |j| ≤ C * ε * lam * U * V + C * ε ^ 2 * lam * U * F)
    (hDamp : |damp| ≤ C * ε ^ 2 * U ^ 2) (hDiv : |div| ≤ C * ε ^ 2 * U ^ 2)
    (hbudget : outerZeroOrderBudget ε lam K C 0 r 0 m 1 ≤ 1 / 16)
    (herr : err ≤ (1 / 16 - d) * (Ib + ε * (U ^ 2 + (lam / K) * V ^ 2 + lam * A ^ 2))) :
    d * (Ib + ε * (U ^ 2 + (lam / K) * V ^ 2 + lam * A ^ 2)) ≤
      pb - (px + (radial + eta + mass + j + damp + div) + err) + w := by
  refine joined_basic_coercive_of_zero_order_pairings (wave := -w) (N := 1)
    hε hε₁ hlam hK hC le_rfl hr le_rfl hU hV hF hIb hbase hRadial ?_
    hEta hMass hJ hDamp hDiv hbudget herr (by ring)
  simp

/-- Section 5.4, (5.40), combining the local estimate with the wave test. Here the unperturbed local
bound is the strong-pairing result of `OuterPairingConversion`. The five non-principal correction
costs are separated so that the wave hypothesis concerns only `D₀U + Δ*F/4` tested with `ε Sτ U`.
The local averaged bounds can be supplied by `joined_averaged_local_pairing_bounds`. -/
theorem joined_basic_coercive_of_local_and_wave_test
    {U V F Q J T L WU : H} {ε lam K C Cwave rRadial rWave A Ib pb px damp div err d : ℝ}
    {j m N : ℕ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hlam : 0 < lam) (hK : 1 ≤ K)
    (hC : 0 ≤ C) (hCwave : 0 ≤ Cwave) (hr : 0 ≤ rRadial) (hrw : 0 ≤ rWave)
    (hF : ‖F‖ ≤ (4 * K / ε) * ‖U‖) (hIb : 0 ≤ Ib)
    (hbase : px - pb ≤ -Ib - ε * (7 / 30 * ‖U‖ ^ 2 +
      (lam / K / 5) * ‖V‖ ^ 2 + (lam / 8) * A ^ 2))
    (hRadial : |⟪Q + J, U⟫ - ε * ((j : ℝ) + 1 / 2) * ⟪WU, U⟫| ≤ ε * rRadial * ‖U‖ ^ 2)
    (hWave : |⟪L, T⟫ + ε * ((j : ℝ) + 1 / 2) * ⟪WU, U⟫| ≤
      ε * (Cwave * (m + 1) / Real.sqrt N + rWave) * ‖U‖ ^ 2)
    {MV : H}
    (hEta : |⟪Q, MV⟫| ≤ C * ε * lam * ‖U‖ ^ 2 + C * ε * (ε * lam / K) * ‖U‖ * ‖V‖)
    (hMass : |⟪Q, (ε * lam) • F⟫| ≤ C * ε ^ 2 * lam * ‖U‖ ^ 2)
    (hJ : |⟪J, MV + (ε * lam) • F⟫| ≤ C * ε * lam * ‖U‖ * ‖V‖ + C * ε ^ 2 * lam * ‖U‖ * ‖F‖)
    (hDamp : |damp| ≤ C * ε ^ 2 * ‖U‖ ^ 2) (hDiv : |div| ≤ C * ε ^ 2 * ‖U‖ ^ 2)
    (hbudget : outerZeroOrderBudget ε lam K C Cwave rRadial rWave m N ≤ 1 / 16)
    (herr : err ≤ (1 / 16 - d) * (Ib + ε * (‖U‖ ^ 2 + (lam / K) * ‖V‖ ^ 2 + lam * A ^ 2))) :
    d * (Ib + ε * (‖U‖ ^ 2 + (lam / K) * ‖V‖ ^ 2 + lam * A ^ 2)) ≤
      pb - (px + ⟪Q + J, U + (MV + (ε * lam) • F)⟫ + ⟪L, T⟫ + damp + div + err) := by
  apply joined_basic_coercive_of_zero_order_pairings hε hε₁ hlam hK hC hCwave hr hrw
    (norm_nonneg _) (norm_nonneg _) hF hIb hbase hRadial hWave hEta hMass hJ hDamp hDiv hbudget herr
  simp only [inner_add_left, inner_add_right]
  ring

end Assembly

end NLW
