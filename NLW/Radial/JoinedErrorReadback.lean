module

public import NLW.Radial.JoinedNativeBaseBounds
public import NLW.Radial.JoinedPerturbationAssembly

import all NLW.Radial.JoinedLocalCoercivity
import all NLW.Radial.JoinedPerturbationAssembly
import all NLW.Radial.JoinedRegularizationCompact
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! # Native readback for the joined local test

The native perturbation retains both chart contributions, with a reciprocal
source conversion on the ball and the forward conversion on the shell.
-/

public section

open MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace Interval Topology

namespace NLW

local notation "Annulus" => ℝ × (OuterTorus × UnitSphere)

section NativeSource

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ε α L δ R a b S : ℝ} {Ω : ℝ × ℝ} {H d : ℝ → ℝ}

/-- Section 5.4, (5.40): both components of the native regularized source have the continuous chart
formulas as representatives. Neither output is obtained by discarding the contribution from the
other chart. -/
theorem joinedNativeFixedWidthPerturbation_ae_eq
    (ρb : C(BallForcingDomain R, ℝ)) (ρx : C(UnitSphere, ℝ))
    (hH : Continuous H) (hε : 0 < ε) (hα : 0 < α) (hL : 0 < L) (hδ : 0 < δ)
    (hd : Continuous d) (hd₀ : ∀ ξ, d ξ ≠ 0) (B O : C(Annulus, E →L[ℝ] ℝ)) (u : E) :
    let p := joinedNativeFixedWidthPerturbation (a := a) (xc := b) (S := S) (Ω := Ω)
      ρb ρx hH hε hα hL hδ hd hd₀ B O u
    (p.fst =ᵐ[ballForcingMeasure R ρb] fun z =>
      B (joinedNativeAnnularCoordinates z) u +
      joinedBallInverseSourceScale ε α L hε hα hL hd hd₀ z *
        O (joinedAnnularChart ε α L Ω H (joinedNativeAnnularCoordinates z)) u) ∧
    (p.snd =ᵐ[shellForcingMeasure a b S ρx] fun z =>
      joinedShellSourceScale ε α L δ Ω hH hα hL hδ hd z *
        B (joinedAnnularClampedInverse ε α L δ Ω hH hα hL hδ
          (joinedNativeAnnularCoordinates z)) u + O (joinedNativeAnnularCoordinates z) u) := by
  dsimp only [joinedNativeFixedWidthPerturbation, joinedFixedWidthPerturbation,
    joinedContinuousSourceMap, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
  constructor
  · refine (ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) _ _).trans ?_
    exact Eventually.of_forall fun z => by
      change (joinedKernelOperator _) u z = _
      rw [joinedKernelOperator_apply]
      rfl
  · refine (ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) _ _).trans ?_
    exact Eventually.of_forall fun z => by
      change (joinedKernelOperator _) u z = _
      rw [joinedKernelOperator_apply]
      rfl

/-- Section 5.4, (5.40): pairing the native ball and shell perturbations against square-integrable
tests reads back the transferred chart functions in their respective source measures. -/
theorem inner_joinedNativeFixedWidthPerturbation_eq_integrals
    (ρb : C(BallForcingDomain R, ℝ)) (ρx : C(UnitSphere, ℝ))
    (hH : Continuous H) (hε : 0 < ε) (hα : 0 < α) (hL : 0 < L) (hδ : 0 < δ)
    (hd : Continuous d) (hd₀ : ∀ ξ, d ξ ≠ 0) (B O : C(Annulus, E →L[ℝ] ℝ)) (u : E)
    (t : JoinedL2Source R a b S ρb ρx) :
    let p := joinedNativeFixedWidthPerturbation (Ω := Ω) ρb ρx hH hε hα hL hδ hd hd₀ B O u
    (⟪p.fst, t.fst⟫_ℝ = ∫ z, (B (joinedNativeAnnularCoordinates z) u +
      joinedBallInverseSourceScale ε α L hε hα hL hd hd₀ z *
        O (joinedAnnularChart ε α L Ω H (joinedNativeAnnularCoordinates z)) u) * t.fst z
        ∂ballForcingMeasure R ρb) ∧
    (⟪p.snd, t.snd⟫_ℝ = ∫ z, (joinedShellSourceScale ε α L δ Ω hH hα hL hδ hd z *
        B (joinedAnnularClampedInverse ε α L δ Ω hH hα hL hδ
          (joinedNativeAnnularCoordinates z)) u + O (joinedNativeAnnularCoordinates z) u) * t.snd z
        ∂shellForcingMeasure a b S ρx) := by
  intro p
  obtain ⟨hb, hx⟩ := joinedNativeFixedWidthPerturbation_ae_eq (a := a) (b := b) (S := S)
    (Ω := Ω) ρb ρx hH hε hα hL hδ hd hd₀ B O u
  constructor
  · rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hb] with z hz
    rw [Real.inner_apply, show p.fst z = _ from hz, mul_comm]
  · rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hx] with z hz
    rw [Real.inner_apply, show p.snd z = _ from hz, mul_comm]

end NativeSource

/-- Section 5.4, Lemma 5.6: convert a polynomial chart loss into an explicit decrement of the
small-coefficient power. -/
theorem joined_error_power_of_polynomial_loss {ε B C Z err : ℝ} {m : ℕ}
    (he : 0 < ε) (he₁ : ε ≤ 1) (hC : 0 ≤ C)
    (h : |err| ≤ ε ^ B * C * (1 + ε⁻¹) ^ m * Z ^ 2) :
    |err| ≤ (C * 2 ^ m) * ε ^ (B - (m : ℝ)) * Z ^ 2 := by
  have ht : 1 + ε⁻¹ ≤ 2 * ε⁻¹ := by
    have := (one_le_inv₀ he).2 he₁
    linarith only [this]
  calc
    _ ≤ ε ^ B * C * (2 * ε⁻¹) ^ m * Z ^ 2 := h.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) ht m) (mul_nonneg (Real.rpow_nonneg he.le _) hC))
        (sq_nonneg _))
    _ = _ := by
      rw [Real.rpow_sub he, Real.rpow_natCast, mul_pow, inv_pow, div_eq_mul_inv]
      ring

/-- Section 5.4, (5.40): a power bound on each tested error gives the two separate absorption
margins required by the split-ball estimate. No bound on a second derivative of the solution is used
in this step. -/
theorem eventually_joined_error_split_absorb {D p q : ℝ} (hD : 0 ≤ D) (hpq : p < q) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ {errBall errShell Z energy : ℝ},
      0 ≤ energy → Z ^ 2 ≤ ε ^ (-p) * energy →
      |errBall| ≤ D * ε ^ q * Z ^ 2 → |errShell| ≤ D * ε ^ q * Z ^ 2 →
      |errBall| ≤ energy / 64 ∧ |errShell| ≤ energy / 64 := by
  have hp : 0 < q - p := sub_pos.mpr hpq
  have ht : Tendsto (fun ε : ℝ => D * ε ^ (q - p)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.zero_rpow hp.ne', mul_zero] using
      (((Real.continuousAt_rpow_const 0 (q - p) (Or.inr hp.le)).tendsto.mono_left
        nhdsWithin_le_nhds).const_mul D)
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    ht.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 64 by norm_num))] with ε he hs
  intro errBall errShell Z energy hE hZE hb hx
  have he' : 0 < ε := he
  have hs' : D * ε ^ (q - p) ≤ 1 / 64 := le_of_lt hs
  have h : D * ε ^ q * Z ^ 2 ≤ energy / 64 := calc
    _ ≤ (D * ε ^ q) * (ε ^ (-p) * energy) :=
      mul_le_mul_of_nonneg_left hZE (mul_nonneg hD (Real.rpow_nonneg he'.le _))
    _ = (D * ε ^ (q - p)) * energy := by
      rw [mul_assoc D, ← mul_assoc (ε ^ q), ← Real.rpow_add he', ← sub_eq_add_neg, mul_assoc]
    _ ≤ _ := (mul_le_mul_of_nonneg_right hs' hE).trans_eq (by ring)
  exact ⟨hb.trans h, hx.trans h⟩

/-- Section 5.4, (5.40): turn the polynomial bounds for the two local pairings and the correction
into the margin for their signed sum. Here `p` is the loss in the squared first-order energy
comparison. -/
theorem eventually_joined_combined_error_absorb
    {B p C₁ C₂ C₃ : ℝ} {m₁ m₂ m₃ : ℕ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hp : p < B - (max m₁ (max m₂ m₃) : ℕ)) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ {ball shell correction Z energy : ℝ},
      0 ≤ energy → Z ^ 2 ≤ ε ^ (-p) * energy →
      |shell| ≤ ε ^ B * C₁ * (1 + ε⁻¹) ^ m₁ * Z ^ 2 →
      |ball| ≤ ε ^ B * C₂ * (1 + ε⁻¹) ^ m₂ * Z ^ 2 →
      |correction| ≤ ε ^ B * C₃ * (1 + ε⁻¹) ^ m₃ * Z ^ 2 →
      |shell - ball + ε * correction| ≤ energy / 32 := by
  let m := max m₁ (max m₂ m₃)
  have hC : 0 ≤ C₁ + C₂ + C₃ := by positivity
  have hD : 0 ≤ (C₁ + C₂ + C₃) * (2 : ℝ) ^ m := by positivity
  have ht : Tendsto (fun ε : ℝ => ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    ht.eventually (Iio_mem_nhds zero_lt_one), eventually_joined_error_split_absorb hD hp]
    with ε he he₁ habs
  intro ball shell correction Z energy hE hZE hx hb hc
  have he' : 0 < ε := he
  have hε₁ : ε ≤ 1 := le_of_lt he₁
  have h := joined_error_power_of_polynomial_loss (m := m) he' hε₁ hC
    (abs_joined_error_pairing_le he' hε₁ (Real.rpow_nonneg he'.le B) hC₁ hC₂ hC₃ hx hb hc)
  have hh := (habs hE hZE h h).1
  linarith only [hh, hE]

section WeakReadback

private theorem eqOn_of_interval_smooth_test {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf : ContinuousOn f (Icc a b))
    (hz : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ Ioo a b →
      (∫ x in a..b, f x * g x) = 0) : EqOn f 0 (Icc a b) := by
  have hi : IntegrableOn f (Icc a b) := hf.integrableOn_compact isCompact_Icc
  have ha := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((hi.mono_set Ioo_subset_Icc_self).locallyIntegrableOn) (fun g hg hc hs => by
      have hn : ∀ x ∉ Ioo a b, g x = 0 := fun x hx =>
        image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))
      have he := hz g hg hc hs
      rw [intervalIntegral.integral_of_le hab.le,
        setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
          rw [hn x (fun h => hx (Ioo_subset_Ioc_self h)), mul_zero])] at he
      simpa only [smul_eq_mul, mul_comm] using he)
  have ha' : f =ᵐ[volume.restrict (Ioo a b)] (0 : ℝ → ℝ) :=
    (ae_restrict_iff' measurableSet_Ioo).2 ha
  have h := Measure.eqOn_Ioo_of_ae_eq volume ha' (hf.mono Ioo_subset_Icc_self) continuousOn_const
  exact h.of_subset_closure hf continuousOn_const Ioo_subset_Icc_self (closure_Ioo hab.ne).ge

/-- Section 5.4, (5.40): localizing the weak equation in either interval recovers the two bulk
equations; testing with a nonzero joining value then recovers the signed conormal. The lower order
slots include the loads. -/
theorem joined_bulk_and_conormal_of_weak_clock_equation {rc a b k : ℝ}
    (hrc : 0 < rc) (hab : a < b) (hk : k ≠ 0)
    {B dB J dJ loadB loadJ : ℝ → ℝ}
    (hB : ContinuousOn B (Icc 0 rc)) (hdB : ContinuousOn dB (Icc 0 rc))
    (hJ : ContinuousOn J (Icc a b)) (hdJ : ContinuousOn dJ (Icc a b))
    (hLB : ContinuousOn loadB (Icc 0 rc)) (hLJ : ContinuousOn loadJ (Icc a b))
    (hDB : ∀ r ∈ Ioo 0 rc, HasDerivAt B (dB r) r)
    (hDJ : ∀ x ∈ Ioo a b, HasDerivAt J (dJ x) x)
    (hweak : ∀ (φ ψ : ℝ → ℝ), ContDiff ℝ 1 φ → ContDiff ℝ 1 ψ →
      φ 0 = 0 → ψ a = 0 → φ rc = ψ b →
      (∫ r in 0..rc, loadB r * φ r + B r * deriv φ r) +
        k * (∫ x in a..b, loadJ x * ψ x + J x * deriv ψ x) = 0) :
    EqOn loadB dB (Icc 0 rc) ∧ EqOn loadJ dJ (Icc a b) ∧ B rc = -k * J b := by
  have reduce {a b : ℝ} (hab : a ≤ b) {p dp l φ : ℝ → ℝ}
      (hp : ContinuousOn p (Icc a b)) (hdp : ContinuousOn dp (Icc a b))
      (hl : ContinuousOn l (Icc a b)) (hD : ∀ x ∈ Ioo a b, HasDerivAt p (dp x) x)
      (hφ : ContDiff ℝ 1 φ) (ha : φ a = 0) (hb : φ b = 0) :
      (∫ x in a..b, l x * φ x + p x * deriv φ x) = ∫ x in a..b, (l x - dp x) * φ x := by
    have hφc := hφ.continuous.continuousOn (s := Icc a b)
    have h₁ : IntervalIntegrable (fun x => l x * φ x) volume a b :=
      (hl.mul hφc).intervalIntegrable_of_Icc hab
    have h₂ : IntervalIntegrable (fun x => dp x * φ x) volume a b :=
      (hdp.mul hφc).intervalIntegrable_of_Icc hab
    have h₃ : IntervalIntegrable (fun x => p x * deriv φ x) volume a b :=
      (hp.mul (hφ.continuous_deriv le_rfl).continuousOn).intervalIntegrable_of_Icc hab
    have hfc : (∫ x in a..b, dp x * φ x + p x * deriv φ x) = 0 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hp.mul hφc)
        (fun x hx => (hD x hx).mul (hφ.differentiable_one x).hasDerivAt) (h₂.add h₃)
      simpa only [Pi.mul_apply, ha, hb, mul_zero, sub_zero] using h
    simp only [sub_mul, intervalIntegral.integral_add h₁ h₃, intervalIntegral.integral_sub h₁ h₂]
    rw [intervalIntegral.integral_add h₂ h₃] at hfc
    linarith only [hfc]
  have hend {s t : ℝ} {g : ℝ → ℝ} (hs : tsupport g ⊆ Ioo s t) : g s = 0 ∧ g t = 0 :=
    ⟨image_eq_zero_of_notMem_tsupport (fun h => lt_irrefl _ (hs h).1),
      image_eq_zero_of_notMem_tsupport (fun h => lt_irrefl _ (hs h).2)⟩
  have eb : EqOn loadB dB (Icc 0 rc) := by
    have ez := eqOn_of_interval_smooth_test hrc (hLB.sub hdB) (fun g hg _ hs => by
      obtain ⟨h₀, h₁⟩ := hend hs
      have hg₁ : ContDiff ℝ 1 g := hg.of_le (by simp)
      have hh := hweak g 0 hg₁ contDiff_const h₀ rfl h₁
      rw [reduce hrc.le hB hdB hLB hDB hg₁ h₀ h₁] at hh
      simpa only [Pi.sub_apply, Pi.zero_apply, deriv_zero, mul_zero, add_zero,
        intervalIntegral.integral_zero] using hh)
    exact fun x hx => sub_eq_zero.mp (ez hx)
  have ej : EqOn loadJ dJ (Icc a b) := by
    have ez := eqOn_of_interval_smooth_test hab (hLJ.sub hdJ) (fun g hg _ hs => by
      obtain ⟨h₀, h₁⟩ := hend hs
      have hg₁ : ContDiff ℝ 1 g := hg.of_le (by simp)
      have hh := hweak 0 g contDiff_const hg₁ rfl h₀ h₁.symm
      rw [reduce hab.le hJ hdJ hLJ hDJ hg₁ h₀ h₁] at hh
      simp only [Pi.zero_apply, deriv_zero, mul_zero, add_zero, zero_add,
        intervalIntegral.integral_zero] at hh
      exact (mul_eq_zero.mp hh).resolve_left hk)
    exact fun x hx => sub_eq_zero.mp (ez hx)
  refine ⟨eb, ej, ?_⟩
  obtain hh := joined_conormal_eq_of_weak_equation hrc hab k hB hdB hJ hdJ hDB hDJ
    (fun φ ψ hφ hψ hφ₀ hψ₀ ht => by
      have hb : (∫ r in 0..rc, loadB r * φ r + B r * deriv φ r) =
        ∫ r in 0..rc, ⟪dB r, φ r⟫_ℝ + ⟪B r, deriv φ r⟫_ℝ := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le hrc.le] at hr
        simp only [eb hr, RCLike.inner_apply, conj_trivial, mul_comm]
      have hj : (∫ x in a..b, loadJ x * ψ x + J x * deriv ψ x) =
        ∫ x in a..b, ⟪dJ x, ψ x⟫_ℝ + ⟪J x, deriv ψ x⟫_ℝ := by
        apply intervalIntegral.integral_congr
        intro x hx
        rw [uIcc_of_le hab.le] at hx
        simp only [ej hx, RCLike.inner_apply, conj_trivial, mul_comm]
      rw [← hb, ← hj]
      exact hweak φ ψ hφ hψ hφ₀ hψ₀ ht)
  exact hh

end WeakReadback

section ActualClock

variable {ε ℓ α rc a : ℝ} {v ξ : ℝ → ℝ}

/-- The clock load minus the nonradial part of the actual ball operator.
The source is in conjugated clock normalization. -/
@[expose] noncomputable def joinedBallClockLoad {E : Type*} (b : BallCoefficients)
    (f : BallFields E) (source : ℝ → ℝ) (r : ℝ) : ℝ :=
  source r - 2 * b.B * f.U r 0 + 2 * b.s * deriv (f.U r) 0 -
    b.C r * f.lap r 0 + b.Q r * f.F r 0

/-- The shell load minus the nonradial part of the actual outer operator.
Here `source` is the full source with the regularized terms subtracted. -/
@[expose] noncomputable def joinedShellClockLoad {E : Type*} (c : OuterCoefficients)
    (f : OuterFields E) (source : ℝ → ℝ) (x : ℝ) : ℝ :=
  source x - c.k * deriv (f.U x) 0 + c.eps * c.B * f.U x 0 -
    c.b x / 4 * f.lap x 0 + c.q x * f.F x 0

local notation "Couter" => (radialOuterCoefficients ε ℓ α v)
local notation "Cball" => (localizedBallCoefficients α ξ (fun r => radialA α (v (ξ r))))

/-- Section 5.4, (5.40): at the actual joining radius, the scalar clock weak equation gives both
strong loads and the normal jet used in `eventually_integral_radial_joined_pairing_le`. The scalar
equation may be applied to a transverse projection of the clock equation. -/
theorem joinedActual_load_and_normal_of_weak_clock_equation {E : Type*}
    {f : OuterFields E} {g : BallFields E} {sB sJ : ℝ → ℝ}
    (he : 0 < ε) (hℓ : 0 < ℓ) (hα : 0 < α) (hα₁ : α < 1)
    (hK : 1 ≤ radialCut ε) (hrc : 0 < rc) (hab : a < (Couter).xc)
    (hξ₁ : 0 < radialXi α (ε ^ 2 * ℓ) 1)
    (hξc : ξ rc = radialXi α (ε ^ 2 * ℓ) (radialCut ε)) (hξpos : 0 < ξ rc)
    (hv : 0 < v (ξ rc)) (hv₁ : v (ξ rc) < 1 - α)
    (hclock : HasDerivAt ξ (radialA α (v (ξ rc))) rc)
    (hF : HasDerivAt (fun x => f.F x 0) (f.U (Couter).xc 0) (Couter).xc)
    (hB : ContDiffOn ℝ 1 (fun r => g.U r 0) (Icc 0 rc))
    (hJ : ContDiffOn ℝ 1 (fun x => (Couter).P x * f.U x 0) (Icc a (Couter).xc))
    (hLB : ContinuousOn (joinedBallClockLoad Cball g sB) (Icc 0 rc))
    (hLJ : ContinuousOn (joinedShellClockLoad Couter f sJ) (Icc a (Couter).xc))
    (hweak : ∀ (φ ψ : ℝ → ℝ), ContDiff ℝ 1 φ → ContDiff ℝ 1 ψ →
      φ 0 = 0 → ψ a = 0 → φ rc = ψ (Couter).xc →
      (∫ r in 0..rc, joinedBallClockLoad Cball g sB r * φ r + g.U r 0 * deriv φ r) +
        (2 / ε) * (∫ x in a..(Couter).xc,
          joinedShellClockLoad Couter f sJ x * ψ x + ((Couter).P x * f.U x 0) * deriv ψ x) = 0) :
    (∀ r ∈ Ioo 0 rc, (Cball).operator g r 0 = sB r) ∧
    (∀ x ∈ Ioo a (Couter).xc, (Couter).operator f x 0 = sJ x) ∧
    HasDerivAt (fun r => f.F (radialOuterCoordinate ε α (ε ^ 2 * ℓ) ξ r) 0)
      (g.U rc 0) rc := by
  have contD {a b : ℝ} {u : ℝ → ℝ} (hab : a < b) (hu : ContDiffOn ℝ 1 u (Icc a b)) :
      ContinuousOn (derivWithin u (Icc a b)) (Icc a b) :=
    hu.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hasD {a b : ℝ} {u : ℝ → ℝ} (hu : ContDiffOn ℝ 1 u (Icc a b)) (x : ℝ)
      (hx : x ∈ Ioo a b) : HasDerivAt u (derivWithin u (Icc a b) x) x :=
    ((hu.differentiableOn one_ne_zero x (Ioo_subset_Icc_self hx)).hasDerivWithinAt).hasDerivAt
      (Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) Ioo_subset_Icc_self)
  obtain ⟨hb, hj, ht⟩ := joined_bulk_and_conormal_of_weak_clock_equation hrc hab
    (div_ne_zero two_ne_zero he.ne') hB.continuousOn (contD hrc hB)
    hJ.continuousOn (contD hab hJ) hLB hLJ (hasD hB) (hasD hJ) hweak
  refine ⟨fun r hr => ?_, fun x hx => ?_, ?_⟩
  · unfold BallCoefficients.operator
    have h := (hasD hB r hr).deriv
    rw [← hb (Ioo_subset_Icc_self hr)] at h
    rw [h, joinedBallClockLoad]
    ring
  · unfold OuterCoefficients.operator
    have h := (hasD hJ x hx).deriv
    rw [← hj (Ioo_subset_Icc_self hx)] at h
    rw [h, joinedShellClockLoad]
    ring
  · let X := radialOuterCoordinate ε α (ε ^ 2 * ℓ) ξ
    have hL : 0 < ε ^ 2 * ℓ := mul_pos (pow_pos he _) hℓ
    have hKp := zero_lt_one.trans_le hK
    have hxc : X rc = (Couter).xc := radialOuterCoordinate_interface hα hL hKp hξc
    have hκ : radialKappa α (ε ^ 2 * ℓ) (ξ rc) = radialCut ε := by
      rw [hξc, radialKappa_radialXi hα hL hKp]
    have hp := (radial_outer_physical_coefficients he hℓ hα hα₁ hξpos hξ₁ hv hv₁
      (hκ ▸ (show 1 / 2 ≤ radialCut ε by linarith only [hK]))).2.1
    change (Couter).P (X rc) = radialKappa α (ε ^ 2 * ℓ) (ξ rc) * radialA α (v (ξ rc)) at hp
    rw [hxc] at hp
    have hX : HasDerivAt X (-(2 * (Couter).P (Couter).xc / ε)) rc := by
      rw [hp]
      exact hasDerivAt_radialOuterCoordinate hclock
    apply (hF.comp_of_eq rc hX hxc.symm).congr_deriv
    rw [ht]
    ring

end ActualClock

/-- Section 5.4, Lemma 5.6: an unpaired seam term cannot be bounded by the first-order energy, even
for the radial principal term with constant coefficient. The profiles here are radial derivatives of
smooth primitives with zero left value. -/
theorem not_exists_radial_derivative_pairing_bound_at_seam :
    ¬ ∃ C : ℝ, ∀ u : ℝ → ℝ, ContDiff ℝ ∞ u → u 0 = 0 →
      |∫ x in (0 : ℝ)..1, deriv u x * u x| ≤ C * ∫ x in (0 : ℝ)..1, u x ^ 2 := by
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (max C 0)
  have hn₀ : n ≠ 0 := by
    intro hz
    rw [hz, Nat.cast_zero] at hn
    exact (not_lt_of_ge (le_max_right C 0)) hn
  let u := fun x : ℝ => x ^ n
  have hu : ContDiff ℝ ∞ u := contDiff_id.pow _
  have h₀ : u 0 = 0 := zero_pow hn₀
  have h₁ : u 1 = 1 := one_pow _
  have hi : IntervalIntegrable (fun x => deriv u x * u x) volume 0 1 :=
    ((hu.continuous_deriv (by simp)).mul hu.continuous).intervalIntegrable _ _
  have hp : (∫ x in (0 : ℝ)..1, deriv u x * u x) = 1 / 2 := by
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      ((hu.continuous.pow 2).div_const 2).continuousOn
      (f' := fun x => deriv u x * u x) (fun x _ => by
        have hd := ((hu.differentiable (by simp) x).hasDerivAt.pow 2).div_const 2
        exact hd.congr_deriv (by ring)) hi
    simpa only [Pi.pow_apply, h₀, h₁, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, one_pow, sub_zero] using he
  have hu₂ : (∫ x in (0 : ℝ)..1, u x ^ 2) = 1 / (2 * (n : ℝ) + 1) := by
    simp only [u, ← pow_mul, integral_pow, one_pow,
      zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_mul, Nat.cast_ofNat, mul_comm]
  have hh := hC u hu h₀
  rw [hp, abs_of_pos (by norm_num), hu₂, mul_one_div,
    le_div_iff₀ (by positivity : 0 < 2 * (n : ℝ) + 1)] at hh
  linarith only [hh, (le_max_left C 0).trans_lt hn]

section CombinedError

variable {a b S τ : ℝ}
local notation "Hx" => JoinedPhysicalShellScalarL2 a b S

/-- Section 5.4, (5.40): the signed combined error is sufficient. In the common collar the two local
tests match after source conversion. Thus it is the combined error that the integration by parts
naturally controls. -/
theorem joined_basic_B_of_integrated_wave_test_of_combined_error
    (S₀ W : Hx →L[ℝ] Hx) {U V F MV X L R Q J E hx : Hx}
    {ε lam K B C Cwave rRadial rWave A Ib pb₀ pb Cb Sb : ℝ} {j m N : ℕ}
    (he : 0 < ε) (he₁ : ε ≤ 1) (hlam : 0 < lam) (hK : 1 ≤ K)
    (hC : 0 ≤ C) (hCwave : 0 ≤ Cwave) (hr : 0 ≤ rRadial) (hrw : 0 ≤ rWave)
    (hIb : 0 ≤ Ib) (hCb : 0 ≤ Cb) (hSb : 0 ≤ Sb)
    (hF : ‖F‖ ≤ (4 * K / ε) * ‖U‖) (hM : ‖MV‖ ≤ 5 * lam * ‖V‖)
    (hX : X = L + R + (-(ε * B)) • U) (heq : hx = X + (Q + J) + E)
    (hbase : ⟪X, U + (MV + (ε * lam) • F)⟫_ℝ - pb₀ ≤ -Ib - ε * (7 / 30 * ‖U‖ ^ 2 +
      (lam / K / 5) * ‖V‖ ^ 2 + (lam / 8) * A ^ 2))
    (hEta : |⟪Q, MV⟫_ℝ| ≤ C * ε * lam * ‖U‖ ^ 2 + C * ε * (ε * lam / K) * ‖U‖ * ‖V‖)
    (hMass : |⟪Q, (ε * lam) • F⟫_ℝ| ≤ C * ε ^ 2 * lam * ‖U‖ ^ 2)
    (hJ : |⟪J, MV + (ε * lam) • F⟫_ℝ| ≤ C * ε * lam * ‖U‖ * ‖V‖ +
      C * ε ^ 2 * lam * ‖U‖ * ‖F‖)
    (hDamp : |B| * ‖S₀‖ ≤ C)
    (hbudget : outerZeroOrderBudget ε lam K C Cwave rRadial rWave m N ≤ 1 / 16) :
    let avg := joinedShellAverage a b S τ
    let T := ε • joinedPairingMultiplier avg S₀ U
    let WU := joinedPairingMultiplier avg W U
    let E₀ := Ib + ε * (‖U‖ ^ 2 + (lam / K) * ‖V‖ ^ 2 + lam * A ^ 2)
    let ℬ := (Real.sqrt ε)⁻¹ * Real.sqrt E₀
    (|⟪L, T⟫_ℝ + ε * ((j : ℝ) + 1 / 2) * ⟪WU, U⟫_ℝ| ≤
      ε * (Cwave * (m + 1) / Real.sqrt N + rWave) * ‖U‖ ^ 2) →
    (|⟪Q + J, U⟫_ℝ - ε * ((j : ℝ) + 1 / 2) * ⟪WU, U⟫_ℝ| ≤ ε * rRadial * ‖U‖ ^ 2) →
    (|⟪R + (Q + J), T⟫_ℝ| ≤ C * ε ^ 2 * ‖U‖ ^ 2) →
    (⟪E, U + (MV + (ε * lam) • F) + T⟫_ℝ - (pb - pb₀) ≤ E₀ / 32) →
    (|pb| ≤ Cb * Sb * ℬ) →
    ε * ℬ ≤ ((1 + 5 * Real.sqrt (lam * K) + 4 * (lam * K) + ε * ‖S₀‖) * ‖hx‖ + Cb * Sb) / (1 / 32) := by
  intro avg T WU E₀ ℬ hWave hRad hDiv hErr hBall
  let M := U + (MV + (ε * lam) • F)
  have hD : |⟪(-(ε * B)) • U, T⟫_ℝ| ≤ C * ε ^ 2 * ‖U‖ ^ 2 :=
    (abs_inner_joinedShellAverage_damping_le (τ := τ) S₀ ε B U).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDamp (sq_nonneg ε)) (sq_nonneg ‖U‖))
  have herr : ⟪E, M + T⟫_ℝ - (pb - pb₀) ≤ (1 / 16 - 1 / 32) * E₀ :=
    hErr.trans_eq (by ring)
  have h := joined_basic_coercive_of_local_and_wave_test he he₁ hlam hK
    hC hCwave hr hrw hF hIb hbase hRad hWave hEta hMass hJ hD hDiv hbudget herr
  have hpair : (1 / 32) * E₀ ≤ pb - ⟪hx, M + T⟫_ℝ := by
    have hs := split_joined_source_pairing (M := M) (T := T) hX heq
    change (1 / 32) * E₀ ≤ pb₀ - (⟪X, M⟫_ℝ + ⟪Q + J, M⟫_ℝ + ⟪L, T⟫_ℝ +
      ⟪(-(ε * B)) • U, T⟫_ℝ + ⟪R + (Q + J), T⟫_ℝ + (⟪E, M + T⟫_ℝ - (pb - pb₀))) at h
    rw [hs]
    linarith only [h]
  exact joined_basic_B_of_absorbed_pairing (τ := τ) he hlam.le (zero_lt_one.trans_le hK)
    (by norm_num : (0 : ℝ) < 1 / 32) hIb hCb hSb hF hM hpair hBall

end CombinedError

end NLW
