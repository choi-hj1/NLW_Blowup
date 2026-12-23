module

public import NLW.Acoustic.BaseFamilyInverseTest

import all NLW.Acoustic.BaseFamilyInverseBallForm
import all NLW.Radial.JoinedBasePairing
import all NLW.Radial.JoinedCompatibleSpace
import all NLW.Radial.JoinedFullDomainForm
import all NLW.Radial.JoinedFullDomainLoads
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # A reflection that transposes the joined base form

Section 5.6. The reflection of the two phases, composed with a time shift that depends on the radius
and with multiplication by a positive radial weight, exchanges the field and the test in the joined
base form. The weight and the shift absorb the first-order terms. The seam correction is symmetric
under the reflection. This module assumes the weights and shifts, as a `JoinedReflectWeight`, and
proves only the form identity. `BasicBCloseConnectKernel` constructs them and shows that the
reflected shoots, not the radial shoots themselves, solve the transposed equation with the
correspondingly transformed source pairing.
-/

public section

open MeasureTheory Set
open scoped ComplexConjugate ContDiff InnerProductSpace Interval Topology

namespace NLW

local notation "⟪" x ", " y "⟫" => inner ℝ x y

section Slice

local instance instLeftInvariantTorusBasicBCloseConnectReflect :
    outerTorusMeasure.IsAddLeftInvariant :=
  inferInstanceAs (((volume : Measure UnitAddCircle).prod
    (volume : Measure UnitAddCircle)).IsAddLeftInvariant)

local instance instNegInvariantTorusBasicBCloseConnectReflect :
    outerTorusMeasure.IsNegInvariant :=
  ⟨by
    change Measure.map (Prod.map Neg.neg Neg.neg) ((volume : Measure UnitAddCircle).prod
      (volume : Measure UnitAddCircle)) = _
    rw [← Measure.map_prod_map _ _ measurable_neg measurable_neg, Measure.map_neg_eq_self]
    rfl⟩

/-- The factor of the frequency `ν` for the weight `ρ` and the time shift `t`. -/
noncomputable def joinedReflectFactor (ν ρ t : ℝ) : ℂ :=
  (ρ : ℂ) * acousticTimeCharacter ν t

variable {R a b S ε : ℝ} {Ω : ℝ × ℝ}

private theorem matchedTorusPair_reflect (hε : ε ≠ 0) (m : ℤ × ℤ) (θ : OuterTorus)
    (ρ t : ℝ) (u : ℂ) :
    matchedTorusPair m θ 1 (conj (joinedReflectFactor (matchedBallFrequency m Ω ε) ρ t * u)) =
      ρ * matchedTorusPair m
        (outerPhaseShift (ballPhysicalTorusVelocity Ω ε) t - θ) 1 u := by
  set σ := outerPhaseShift (ballPhysicalTorusVelocity Ω ε) t with hσ
  have hn : conj (ballTimeCharacter m θ) * ballTimeCharacter m θ = 1 := by
    have h : ‖ballTimeCharacter m θ‖ = 1 := by
      rw [ballTimeCharacter_apply, norm_mul]
      simp [AddCircle.fourier_apply]
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h]
    simp
  have hχ : ballTimeCharacter m (σ - θ) =
      ballTimeCharacter m σ * conj (ballTimeCharacter m θ) := by
    have h := ballTimeCharacter_phase_add m (σ - θ) θ
    rw [sub_add_cancel] at h
    rw [h]
    linear_combination -(ballTimeCharacter m (σ - θ)) * hn
  have he : acousticTimeCharacter (matchedBallFrequency m Ω ε) t = ballTimeCharacter m σ :=
    (ballTimeCharacter_physicalFlow m Ω hε t).symm
  have hz : ballTimeCharacter m θ *
        conj (joinedReflectFactor (matchedBallFrequency m Ω ε) ρ t * u) =
      conj ((ρ : ℂ) * (ballTimeCharacter m (σ - θ) * u)) := by
    rw [joinedReflectFactor, he, hχ]
    simp only [map_mul, Complex.conj_conj, Complex.conj_ofReal]
    ring
  rw [matchedTorusPair, matchedTorusPair, hz, Complex.conj_re, Complex.re_ofReal_mul]
  ring

/-- Section 5.6. At a fixed radius, the reflected phase shift with a real factor is symmetric on the
transverse slices. -/
theorem JoinedSmoothJetMode.shellSlice_reflect (hε : ε ≠ 0) (p q : JoinedSmoothJetMode R a b)
    (ρ t : ℝ) (u w : ℂ) :
    ⟪p.shellSlice S (conj (joinedReflectFactor (matchedBallFrequency p.frequency Ω ε) ρ t * u)),
        q.shellSlice S w⟫ =
      ⟪p.shellSlice S u,
        q.shellSlice S
          (conj (joinedReflectFactor (matchedBallFrequency q.frequency Ω ε) ρ t * w))⟫ := by
  rw [shellSlice_inner, shellSlice_inner]
  congr 2
  simp only [matchedTorusPair_reflect hε]
  have h := integral_sub_left_eq_self (fun θ : OuterTorus =>
    matchedTorusPair p.frequency θ 1 u * (ρ * matchedTorusPair q.frequency
      (outerPhaseShift (ballPhysicalTorusVelocity Ω ε) t - θ) 1 w)) outerTorusMeasure
      (outerPhaseShift (ballPhysicalTorusVelocity Ω ε) t)
  rw [← h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
  simp only [sub_sub_cancel]
  ring

/-- The spherical eigenvalues of two slices may be exchanged in their pairing. -/
theorem JoinedSmoothJetMode.degree_mul_shellSlice_inner (p q : JoinedSmoothJetMode R a b)
    (u w : ℂ) :
    (-(p.degree : ℝ) * (p.degree + 1)) * ⟪p.shellSlice S u, q.shellSlice S w⟫ =
      (-(q.degree : ℝ) * (q.degree + 1)) * ⟪p.shellSlice S u, q.shellSlice S w⟫ := by
  by_cases h : p.degree = q.degree
  · rw [h]
  · rw [show ⟪p.shellSlice S u, q.shellSlice S w⟫ = 0 from
      joinedShellModalSlice_inner_eq_zero_of_degree_ne p.solid q.solid h S _ _ u w,
      mul_zero, mul_zero]

private theorem gradient_reflect (hε : ε ≠ 0) (p q : JoinedSmoothJetMode R a b)
    (ρ t : ℝ) (u w : ℂ) :
    ⟪joinedShellModalGradient S p.frequency p.solid.contDiff u,
        joinedShellModalGradient S q.frequency q.solid.contDiff
          (conj (joinedReflectFactor (matchedBallFrequency q.frequency Ω ε) ρ t * w))⟫ =
      ⟪joinedShellModalGradient S q.frequency q.solid.contDiff w,
        joinedShellModalGradient S p.frequency p.solid.contDiff
          (conj (joinedReflectFactor (matchedBallFrequency p.frequency Ω ε) ρ t * u))⟫ := by
  have hg (r s : JoinedSmoothJetMode R a b) (z y : ℂ) :
      ⟪joinedShellModalGradient S r.frequency r.solid.contDiff z,
        joinedShellModalGradient S s.frequency s.solid.contDiff y⟫ =
      -((S ^ 2)⁻¹ * ((-(r.degree : ℝ) * (r.degree + 1)) *
        ⟪r.shellSlice S z, s.shellSlice S y⟫)) := by
    have h := r.shellSlice_angular_green (S := S) s z y
    change ⟪r.shellSlice S ((((S ^ 2)⁻¹ * (-(r.degree : ℝ) * (r.degree + 1)) : ℝ) : ℂ) * z),
      s.shellSlice S y⟫ = _ at h
    rw [← Complex.real_smul, map_smul, real_inner_smul_left] at h
    linarith only [h]
  rw [hg, hg, p.degree_mul_shellSlice_inner q, ← p.shellSlice_reflect hε q,
    real_inner_comm]

end Slice

/-- The radial weights and time shifts of the transposing reflection, in the
ball and on the shell. They agree at the seam and absorb the first-order terms
of the two equations. -/
structure JoinedReflectWeight (R a b α : ℝ) (v : ℝ → ℝ) (c : OuterCoefficients) where
  ballAmp : ℝ → ℝ
  ballTime : ℝ → ℝ
  shellAmp : ℝ → ℝ
  shellTime : ℝ → ℝ
  ballAmp_smooth : ContDiff ℝ ∞ ballAmp
  ballTime_smooth : ContDiff ℝ ∞ ballTime
  ballAmp_even : Function.Even ballAmp
  ballTime_even : Function.Even ballTime
  ballAmp_pos : ∀ x, 0 < ballAmp x
  shellAmp_smooth : ContDiffOn ℝ ∞ shellAmp (Icc a b)
  shellTime_smooth : ContDiffOn ℝ ∞ shellTime (Icc a b)
  shellAmp_pos : ∀ x, 0 < shellAmp x
  seam_amp : ballAmp R = shellAmp b
  seam_time : ballTime R = shellTime b
  ballAmp_deriv : ∀ x, radialA α (v x) * deriv ballAmp x = -joinedBallGreenDrift α v x * ballAmp x
  ballTime_deriv : ∀ x, radialA α (v x) * deriv ballTime x = -2 * (1 + 2 * α) * v x
  shellAmp_deriv : ∀ x ∈ Icc a b,
    c.P x * derivWithin shellAmp (Icc a b) x = -(c.eps * c.B) * shellAmp x
  shellTime_deriv : ∀ x ∈ Icc a b, c.P x * derivWithin shellTime (Icc a b) x = c.k * c.eps

namespace JoinedReflectWeight

variable {R a b α S : ℝ} {Ω : ℝ × ℝ} {v : ℝ → ℝ} {c : OuterCoefficients}

/-- The factor of a mode in the ball. -/
noncomputable def ballFactor (W : JoinedReflectWeight R a b α v c) (ν x : ℝ) : ℂ :=
  joinedReflectFactor ν (W.ballAmp x) (W.ballTime x)

/-- The factor of a mode on the shell. -/
noncomputable def shellFactor (W : JoinedReflectWeight R a b α v c) (ν x : ℝ) : ℂ :=
  joinedReflectFactor ν (W.shellAmp x) (W.shellTime x)

private theorem contDiffOn_factor {s : Set ℝ} {ρ t : ℝ → ℝ} (hρ : ContDiffOn ℝ ∞ ρ s)
    (ht : ContDiffOn ℝ ∞ t s) (ν : ℝ) :
    ContDiffOn ℝ ∞ (fun x => joinedReflectFactor ν (ρ x) (t x)) s := by
  unfold joinedReflectFactor acousticTimeCharacter
  exact (Complex.ofRealCLM.contDiff.comp_contDiffOn hρ).mul
    (Complex.contDiff_exp.comp_contDiffOn
      (contDiffOn_const.mul (Complex.ofRealCLM.contDiff.comp_contDiffOn ht)))

private theorem hasDerivWithinAt_factor {s : Set ℝ} {ρ t : ℝ → ℝ} {ρ' t' x : ℝ} (ν : ℝ)
    (hρ : HasDerivWithinAt ρ ρ' s x) (ht : HasDerivWithinAt t t' s x) :
    HasDerivWithinAt (fun x => joinedReflectFactor ν (ρ x) (t x))
      ((ρ' : ℂ) * acousticTimeCharacter ν (t x) +
        Complex.I * ν * t' * joinedReflectFactor ν (ρ x) (t x)) s x := by
  unfold joinedReflectFactor acousticTimeCharacter
  refine (hρ.ofReal_comp.mul ((ht.ofReal_comp.const_mul (Complex.I * ν)).cexp)).congr_deriv ?_
  ring

private theorem contDiffOn_conj {s : Set ℝ} {f : ℝ → ℂ} (hf : ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ ∞ (fun x => conj (f x)) s :=
  Complex.conjCLE.contDiff.comp_contDiffOn hf

/-- Section 5.6. The reflection of a smooth compatible jet. The two profiles are multiplied by the
weights and conjugated. -/
noncomputable def reflect (W : JoinedReflectWeight R a b α v c) (Ω : ℝ × ℝ)
    (q : JoinedSmoothJetMode R a b) : JoinedSmoothJetMode R a b where
  frequency := q.frequency
  degree := q.degree
  harmonic := q.harmonic
  solid := q.solid
  ballQuotient x := conj (W.ballFactor (matchedBallFrequency q.frequency Ω c.eps) x *
    q.ballQuotient x)
  shellValue x := conj (W.shellFactor (matchedBallFrequency q.frequency Ω c.eps) x *
    q.shellValue x)
  ball_smooth := contDiffOn_conj
    ((contDiffOn_factor W.ballAmp_smooth.contDiffOn W.ballTime_smooth.contDiffOn _).mul
      q.ball_smooth)
  ball_even x hx := by
    simp only [ballFactor]
    rw [W.ballAmp_even x, W.ballTime_even x, q.ball_even x hx]
  shell_smooth := contDiffOn_conj
    ((contDiffOn_factor W.shellAmp_smooth W.shellTime_smooth _).mul q.shell_smooth)
  seam := by
    simp only [ballFactor, shellFactor]
    rw [W.seam_amp, W.seam_time, ← q.seam]
    simp only [map_mul, map_pow, Complex.conj_ofReal]
    ring
  outer := by rw [q.outer, mul_zero, map_zero]

variable (W : JoinedReflectWeight R a b α v c)

private theorem reflect_ballValue (q : JoinedSmoothJetMode R a b) (x : ℝ) :
    (W.reflect Ω q).ballValue x =
      conj (W.ballFactor (matchedBallFrequency q.frequency Ω c.eps) x * q.ballValue x) := by
  simp only [JoinedSmoothJetMode.ballValue, reflect, map_mul, map_pow, Complex.conj_ofReal]
  ring

private theorem reflect_shellValue (q : JoinedSmoothJetMode R a b) (x : ℝ) :
    (W.reflect Ω q).shellValue x =
      conj (W.shellFactor (matchedBallFrequency q.frequency Ω c.eps) x * q.shellValue x) := rfl

private theorem reflect_slice (q : JoinedSmoothJetMode R a b) (S : ℝ) :
    (W.reflect Ω q).shellSlice S = q.shellSlice S := rfl

/- The radial slot of the reflected ball profile. The weight equations turn the
first-order terms into the reflected radial slot. -/
private theorem reflect_ballRadial (q : JoinedSmoothJetMode R a b) (hR : 0 < R)
    {x : ℝ} (hx : x ∈ Icc 0 R) :
    let ν := matchedBallFrequency q.frequency Ω c.eps
    (radialA α (v x) : ℂ) * (W.reflect Ω q).ballRadial x +
        ((-2 * (1 + 2 * α) * v x : ℝ) : ℂ) * (Complex.I * ν * (W.reflect Ω q).ballValue x) +
        (joinedBallGreenDrift α v x : ℂ) * (W.reflect Ω q).ballValue x =
      (radialA α (v x) : ℂ) * conj (W.ballFactor ν x * q.ballRadial x) := by
  intro ν
  have hq : HasDerivWithinAt q.ballValue (q.ballRadial x) (Icc 0 R) x :=
    ((q.ballValue_smooth hR).differentiableOn (by simp) x hx).hasDerivWithinAt
  have hρ := (W.ballAmp_smooth.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt (s := Icc 0 R)
  have ht := (W.ballTime_smooth.differentiable (by simp) x).hasDerivAt.hasDerivWithinAt
    (s := Icc 0 R)
  have hd := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt x
    ((hasDerivWithinAt_factor ν hρ ht).mul hq)
  have hfun : (W.reflect Ω q).ballValue = fun y => conj (W.ballFactor ν y * q.ballValue y) :=
    funext (W.reflect_ballValue q)
  have hrad : (W.reflect Ω q).ballRadial x = conj ((((deriv W.ballAmp x : ℝ) : ℂ) *
      acousticTimeCharacter ν (W.ballTime x) + Complex.I * ν * ((deriv W.ballTime x : ℝ) : ℂ) *
        W.ballFactor ν x) * q.ballValue x + W.ballFactor ν x * q.ballRadial x) := by
    change derivWithin (W.reflect Ω q).ballValue (Icc 0 R) x = _
    rw [hfun]
    exact hd.derivWithin (uniqueDiffOn_Icc hR x hx)
  have h₁ := congrArg (fun r : ℝ => (r : ℂ)) (W.ballAmp_deriv x)
  have h₂ := congrArg (fun r : ℝ => (r : ℂ)) (W.ballTime_deriv x)
  push_cast at h₁ h₂
  have hw : W.ballFactor ν x = (W.ballAmp x : ℂ) * acousticTimeCharacter ν (W.ballTime x) := rfl
  rw [hrad, W.reflect_ballValue q, show matchedBallFrequency q.frequency Ω c.eps = ν from rfl, hw]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  linear_combination
    (conj (acousticTimeCharacter ν (W.ballTime x)) * conj (q.ballValue x)) * h₁ -
      (Complex.I * ν * W.ballAmp x * conj (acousticTimeCharacter ν (W.ballTime x)) *
        conj (q.ballValue x)) * h₂

private theorem reflect_shellRadial (q : JoinedSmoothJetMode R a b) (hab : a < b)
    {x : ℝ} (hx : x ∈ Icc a b) :
    let ν := matchedBallFrequency q.frequency Ω c.eps
    (c.P x : ℂ) * (W.reflect Ω q).shellRadial x +
        (c.k : ℂ) * (Complex.I * ((c.eps * ν : ℝ) : ℂ) * (W.reflect Ω q).shellValue x) +
        ((c.eps * c.B : ℝ) : ℂ) * (W.reflect Ω q).shellValue x =
      (c.P x : ℂ) * conj (W.shellFactor ν x * q.shellRadial x) := by
  intro ν
  have hq := q.shellValue_hasDerivWithinAt x hx
  have hρ := (W.shellAmp_smooth.differentiableOn (by simp) x hx).hasDerivWithinAt
  have ht := (W.shellTime_smooth.differentiableOn (by simp) x hx).hasDerivWithinAt
  have hd := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt x
    ((hasDerivWithinAt_factor ν hρ ht).mul hq)
  have hrad : (W.reflect Ω q).shellRadial x =
      conj ((((derivWithin W.shellAmp (Icc a b) x : ℝ) : ℂ) *
      acousticTimeCharacter ν (W.shellTime x) + Complex.I * ν *
        ((derivWithin W.shellTime (Icc a b) x : ℝ) : ℂ) * W.shellFactor ν x) * q.shellValue x +
          W.shellFactor ν x * q.shellRadial x) :=
    hd.derivWithin (uniqueDiffOn_Icc hab x hx)
  have h₁ := congrArg (fun r : ℝ => (r : ℂ)) (W.shellAmp_deriv x hx)
  have h₂ := congrArg (fun r : ℝ => (r : ℂ)) (W.shellTime_deriv x hx)
  push_cast at h₁ h₂
  have hw : W.shellFactor ν x = (W.shellAmp x : ℂ) * acousticTimeCharacter ν (W.shellTime x) := rfl
  rw [hrad, W.reflect_shellValue q, show matchedBallFrequency q.frequency Ω c.eps = ν from rfl, hw]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  linear_combination
    (conj (acousticTimeCharacter ν (W.shellTime x)) * conj (q.shellValue x)) * h₁ -
      (Complex.I * ν * W.shellAmp x * conj (acousticTimeCharacter ν (W.shellTime x)) *
        conj (q.shellValue x)) * h₂

private theorem ballDensity_reflect (p q : JoinedSmoothJetMode R a b) (hR : 0 < R)
    {x : ℝ} (hx : x ∈ Icc 0 R) :
    let F := W.ballFactor (matchedBallFrequency q.frequency Ω c.eps) x
    seedBallModalBulkDensity p (W.reflect Ω q) c.eps Ω S α v x =
      Real.sinh x ^ 2 * (radialA α (v x) *
          ⟪p.shellSlice S (p.ballRadial x), q.shellSlice S (conj (F * q.ballRadial x))⟫ +
        (1 + 2 * α) * (1 - v x ^ 2) *
          ⟪p.shellSlice S (seedBallModalTime p c.eps Ω (p.ballValue x)),
            q.shellSlice S (conj (F * seedBallModalTime q c.eps Ω (q.ballValue x)))⟫) -
        (-(p.degree : ℝ) * (p.degree + 1)) *
          ⟪p.shellSlice S (p.ballValue x), q.shellSlice S (conj (F * q.ballValue x))⟫ := by
  intro F
  have h := congrArg (fun z => ⟪p.shellSlice S (p.ballRadial x), q.shellSlice S z⟫)
    (W.reflect_ballRadial (Ω := Ω) q hR hx)
  simp only [map_add, ← Complex.real_smul, map_smul, inner_add_right,
    real_inner_smul_right] at h
  have ht : Complex.I * (matchedBallFrequency q.frequency Ω c.eps : ℂ) *
      (W.reflect Ω q).ballValue x =
        -conj (F * seedBallModalTime q c.eps Ω (q.ballValue x)) := by
    rw [W.reflect_ballValue q, seedBallModalTime]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, F]
    ring
  have hv' : (W.reflect Ω q).ballValue x = conj (F * q.ballValue x) := W.reflect_ballValue q x
  unfold seedBallModalBulkDensity
  change _ * ⟪_, q.shellSlice S ((W.reflect Ω q).ballRadial x)⟫ +
    _ * ⟪_, q.shellSlice S (Complex.I * (matchedBallFrequency q.frequency Ω c.eps : ℂ) *
      (W.reflect Ω q).ballValue x)⟫ + _ * ⟪_, q.shellSlice S (Complex.I *
        (matchedBallFrequency q.frequency Ω c.eps : ℂ) * (W.reflect Ω q).ballValue x)⟫ +
    _ * ⟪_, q.shellSlice S ((W.reflect Ω q).ballValue x)⟫ -
    ⟪_, q.shellSlice S ((W.reflect Ω q).ballValue x)⟫ = _
  rw [map_smul, real_inner_smul_left, ← hv', ← h]
  have hn := congrArg (fun z => ⟪p.shellSlice S
    (seedBallModalTime p c.eps Ω (p.ballValue x)), q.shellSlice S z⟫) ht
  simp only [map_neg, inner_neg_right] at hn
  rw [hn]
  ring

private theorem shellDensity_reflect (p q : JoinedSmoothJetMode R a b) (hab : a < b)
    {x : ℝ} (hx : x ∈ Icc a b) :
    let F := W.shellFactor (matchedBallFrequency q.frequency Ω c.eps) x
    c.P x * ⟪p.radialSlice S x, (W.reflect Ω q).radialSlice S x⟫ +
        c.k * ⟪p.radialSlice S x,
          (W.reflect Ω q).timeSlice c.eps Ω S (W.reflect Ω q).shellValue x⟫ +
        (c.eps * c.B) * ⟪p.radialSlice S x, (W.reflect Ω q).valueSlice S x⟫ =
      c.P x * ⟪p.shellSlice S (p.shellRadial x),
        q.shellSlice S (conj (F * q.shellRadial x))⟫ := by
  intro F
  have h := congrArg (fun z => ⟪p.shellSlice S (p.shellRadial x), q.shellSlice S z⟫)
    (W.reflect_shellRadial (Ω := Ω) q hab hx)
  simp only [map_add, ← Complex.real_smul, map_smul, inner_add_right,
    real_inner_smul_right] at h
  exact h

private theorem ballBulk_reflect_comm (hε : c.eps ≠ 0) (hS : S ≠ 0)
    (p q : JoinedSmoothJetMode R a b) (hR : 0 < R) (hab : a < b)
    (hv : ContDiff ℝ 1 v) (hden : ∀ x ∈ Icc 0 R, 1 - v x ^ 2 ≠ 0) :
    p.joinedBallBulk (W.reflect Ω q) c.eps Ω S α v =
      q.joinedBallBulk (W.reflect Ω p) c.eps Ω S α v := by
  have hS2 : S ^ 2 ≠ 0 := pow_ne_zero 2 hS
  apply mul_left_cancel₀ hS2
  rw [seedBallModal_bulk_integral p _ hR hab hS hv hden,
    seedBallModal_bulk_integral q _ hR hab hS hv hden]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hR.le] at hx
  rw [W.ballDensity_reflect p q hR hx, W.ballDensity_reflect q p hR hx]
  have hr (u w : ℂ) :
      ⟪p.shellSlice S u, q.shellSlice S
          (conj (W.ballFactor (matchedBallFrequency q.frequency Ω c.eps) x * w))⟫ =
        ⟪q.shellSlice S w, p.shellSlice S
          (conj (W.ballFactor (matchedBallFrequency p.frequency Ω c.eps) x * u))⟫ :=
    (p.shellSlice_reflect hε q (W.ballAmp x) (W.ballTime x) u w).symm.trans
      (real_inner_comm _ _)
  rw [p.degree_mul_shellSlice_inner q, hr, hr, hr]

private theorem shellBulk_reflect_comm (hε : c.eps ≠ 0)
    (p q : JoinedSmoothJetMode R a b) (hab : a < b)
    (hP : ContinuousOn c.P (Icc a b)) (hb : ContinuousOn c.b (Icc a b))
    (hq : ContinuousOn c.q (Icc a b)) :
    p.joinedShellBulk (W.reflect Ω q) c.eps Ω S c =
      q.joinedShellBulk (W.reflect Ω p) c.eps Ω S c := by
  rw [p.joinedShellBulk_eq_integral _ hab c hP hb hq,
    q.joinedShellBulk_eq_integral _ hab c hP hb hq]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [uIcc_of_le hab.le] at hx
  have hr (u w : ℂ) :
      ⟪p.shellSlice S u, q.shellSlice S
          (conj (W.shellFactor (matchedBallFrequency q.frequency Ω c.eps) x * w))⟫ =
        ⟪q.shellSlice S w, p.shellSlice S
          (conj (W.shellFactor (matchedBallFrequency p.frequency Ω c.eps) x * u))⟫ :=
    (p.shellSlice_reflect hε q (W.shellAmp x) (W.shellTime x) u w).symm.trans
      (real_inner_comm _ _)
  have hg : ⟪p.gradientSlice S x, (W.reflect Ω q).gradientSlice S x⟫ =
      ⟪q.gradientSlice S x, (W.reflect Ω p).gradientSlice S x⟫ :=
    gradient_reflect hε p q (W.shellAmp x) (W.shellTime x) (p.shellValue x) (q.shellValue x)
  have hv : ⟪p.valueSlice S x, (W.reflect Ω q).valueSlice S x⟫ =
      ⟪q.valueSlice S x, (W.reflect Ω p).valueSlice S x⟫ := hr _ _
  beta_reduce
  rw [W.shellDensity_reflect p q hab hx, W.shellDensity_reflect q p hab hx, hg, hv, hr]

private theorem seam_reflect_comm (hε : c.eps ≠ 0) (p q : JoinedSmoothJetMode R a b)
    (vR : ℝ) :
    p.joinedSeamInterface (W.reflect Ω q) c.eps Ω S α vR =
      q.joinedSeamInterface (W.reflect Ω p) c.eps Ω S α vR := by
  have hv (r s : JoinedSmoothJetMode R a b) (u : ℂ) :
      ⟪r.shellSlice S u, (W.reflect Ω s).valueSlice S b⟫ =
        ⟪s.valueSlice S b, r.shellSlice S
          (conj (W.shellFactor (matchedBallFrequency r.frequency Ω c.eps) b * u))⟫ :=
    (r.shellSlice_reflect hε s (W.shellAmp b) (W.shellTime b) u (s.shellValue b)).symm.trans
      (real_inner_comm _ _)
  have h₀ : ⟪p.valueSlice S b, (W.reflect Ω q).valueSlice S b⟫ =
      ⟪q.valueSlice S b, (W.reflect Ω p).valueSlice S b⟫ := hv p q _
  have h₁ : ⟪p.timeSlice c.eps Ω S p.shellValue b, (W.reflect Ω q).valueSlice S b⟫ =
      ⟪q.timeSlice c.eps Ω S q.shellValue b, (W.reflect Ω p).valueSlice S b⟫ := by
    have ht : conj (W.shellFactor (matchedBallFrequency p.frequency Ω c.eps) b *
        (Complex.I * ((c.eps * matchedBallFrequency p.frequency Ω c.eps : ℝ) : ℂ) *
          p.shellValue b)) =
        -(Complex.I * ((c.eps * matchedBallFrequency p.frequency Ω c.eps : ℝ) : ℂ) *
          (W.reflect Ω p).shellValue b) := by
      rw [W.reflect_shellValue p]
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
      ring
    have hs := shellSlice_time_skew (S := S) (Ω := Ω) hε q (W.reflect Ω p)
      (q.shellValue b) ((W.reflect Ω p).shellValue b)
    calc
      _ = ⟪q.valueSlice S b, p.shellSlice S (conj (W.shellFactor
          (matchedBallFrequency p.frequency Ω c.eps) b *
          (Complex.I * ((c.eps * matchedBallFrequency p.frequency Ω c.eps : ℝ) : ℂ) *
            p.shellValue b)))⟫ := hv p q _
      _ = _ := by
        rw [ht, map_neg, inner_neg_right]
        exact hs.symm
  rw [JoinedSmoothJetMode.joinedSeamInterface, JoinedSmoothJetMode.joinedSeamInterface, h₀, h₁]

/-- Section 5.6. Given a `JoinedReflectWeight` `W`, `c.eps ≠ 0`, `S ≠ 0`, `0 < R`, `a < b`, a `C¹`
profile `v` with `1 - v² ≠ 0` on `[0, R]` and coefficients `P`, `b`, `q` continuous on `[a, b]`, the
joined base form of smooth compatible jets satisfies `E (p, W q) = E (q, W p)`, where `W` denotes
the reflection `W.reflect Ω`. -/
theorem energyForm_reflect_comm (hε : c.eps ≠ 0) (hS : S ≠ 0)
    (p q : JoinedSmoothJetMode R a b) (hR : 0 < R) (hab : a < b)
    (hv : ContDiff ℝ 1 v) (hden : ∀ x ∈ Icc 0 R, 1 - v x ^ 2 ≠ 0)
    (hP : ContinuousOn c.P (Icc a b)) (hb : ContinuousOn c.b (Icc a b))
    (hq : ContinuousOn c.q (Icc a b)) :
    joinedFullDomainEnergyForm α v c hv hden hP hb hq
        (p.jet c.eps Ω S hR hab) ((W.reflect Ω q).jet c.eps Ω S hR hab) =
      joinedFullDomainEnergyForm α v c hv hden hP hb hq
        (q.jet c.eps Ω S hR hab) ((W.reflect Ω p).jet c.eps Ω S hR hab) := by
  rw [joinedFullDomainEnergyForm_jet_eq_core p _ hR hab α v c hv hden hP hb hq hε rfl,
    joinedFullDomainEnergyForm_jet_eq_core q _ hR hab α v c hv hden hP hb hq hε rfl,
    W.ballBulk_reflect_comm hε hS p q hR hab hv hden,
    W.shellBulk_reflect_comm hε p q hab hP hb hq, W.seam_reflect_comm hε p q]

end JoinedReflectWeight

end NLW
