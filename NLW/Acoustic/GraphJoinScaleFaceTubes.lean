module

public import NLW.Acoustic.GraphJoinRayCover
public import NLW.Acoustic.GraphJoinPathGeometry
public import NLW.Acoustic.GraphJoinTransportField
import NLW.Scalar.HighAction
import NLW.Scalar.HighMagnitude
import NLW.Scalar.LiftControlField
import NLW.Scalar.SignExclusion
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-! # Ray tubes on the interior of the finite-scale face

At any point of the finite-scale face `x.2.2.2.1 = 1` with positive logarithmic
compact radius `0 < x.2.2.2.2`, choosing `l₀ = x.2.2.2.2 / 2` gives an open
neighbourhood `D = {x | l₀ / (1 + l₀) < x.2.2.2.2}` in the carrier on which the
compact logarithmic radius stays bounded away from zero.

This module encodes the resolved ray phase and its sign-lift coordinate in
`Fin 12 → ℝ` via `graphJoinScaleFaceEquiv`, constructs the globally continuous
cutoff lifted field `graphJoinScaleFaceField`, proves non-degeneracy of the
control direction `A x 1 ≠ A x 0` wherever the first torus frequency is nonzero
and the cutoff is nonzero, pairs it with the projection recovery
`rayTubeControlRecovery`, proves action growth along admissible rays from
`torusBandPathGeometry` and physical null arcs, and assembles a
`GraphJoinRayTube` on `D` with localized weak stationarity as the only
remaining analytical hypothesis.

Where `A x 1 ≠ A x 0` can fail: at `Ω.1 = 0` (the first torus phase does not
rotate under the control), off the phase torus where `q.1.1 = (0, 0)`, or
outside the support of the cutoff `ψ` (which equals `1` on the compact base set
`K₀` and vanishes outside a compact neighbourhood inside the metric-positivity
region).
-/

public section

open Filter MeasureTheory Set Metric
open scoped ContDiff Topology NNReal InnerProductSpace

namespace NLW

local notation "Carrier" r => weylPolynomialTestSet (r + 1) (closedBall (0 : Space) 1)

section Coordinates

/-- Linear homeomorphism identifying `ResolvedRayPhase Space × ℝ` (four torus
phase coordinates, three position coordinates, one compact logarithmic radius,
three direction coordinates, and one sign-lift height) with `Fin 12 → ℝ`. -/
@[expose] noncomputable def graphJoinScaleFaceEquiv :
    (ResolvedRayPhase Space × ℝ) ≃L[ℝ] (Fin 12 → ℝ) where
  toFun p :=
    ![p.1.1.1.1, p.1.1.1.2, p.1.1.2.1, p.1.1.2.2,
      p.1.2.1 0, p.1.2.1 1, p.1.2.1 2,
      p.1.2.2.1,
      p.1.2.2.2 0, p.1.2.2.2 1, p.1.2.2.2 2,
      p.2]
  invFun y :=
    ((((y 0, y 1), (y 2, y 3)),
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ![y 4, y 5, y 6],
      y 7,
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ![y 8, y 9, y 10]),
      y 11)
  left_inv := by
    rintro ⟨⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, x, r, u⟩, z⟩
    refine Prod.ext (Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl ?_))) rfl
    · ext i; fin_cases i <;> rfl
    · ext i; fin_cases i <;> rfl
  right_inv y := by
    funext i
    fin_cases i <;> rfl
  map_add' p q := by
    funext i
    fin_cases i <;> rfl
  map_smul' c p := by
    funext i
    fin_cases i <;> rfl
  continuous_toFun := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact continuous_fst.fst.fst.fst
    · exact continuous_fst.fst.fst.snd
    · exact continuous_fst.fst.snd.fst
    · exact continuous_fst.fst.snd.snd
    · exact (EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_fst.snd.fst
    · exact (EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_fst.snd.fst
    · exact (EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_fst.snd.fst
    · exact continuous_fst.snd.snd.fst
    · exact (EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_fst.snd.snd.snd
    · exact (EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_fst.snd.snd.snd
    · exact (EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_fst.snd.snd.snd
    · exact continuous_snd
  continuous_invFun := by
    have hpos : Continuous (fun y : Fin 12 → ℝ ↦
        (EuclideanSpace.equiv (Fin 3) ℝ).symm ![y 4, y 5, y 6]) := by
      refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
      fin_cases i
      · exact continuous_apply 4
      · exact continuous_apply 5
      · exact continuous_apply 6
    have hdir : Continuous (fun y : Fin 12 → ℝ ↦
        (EuclideanSpace.equiv (Fin 3) ℝ).symm ![y 8, y 9, y 10]) := by
      refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
      fin_cases i
      · exact continuous_apply 8
      · exact continuous_apply 9
      · exact continuous_apply 10
    exact ((((continuous_apply 0).prodMk (continuous_apply 1)).prodMk
      ((continuous_apply 2).prodMk (continuous_apply 3))).prodMk
      (hpos.prodMk ((continuous_apply 7).prodMk hdir))).prodMk (continuous_apply 11)

/-- Compact logarithmic radius coordinate in `Fin 12 → ℝ`. -/
theorem graphJoinScaleFaceEquiv_apply_seven (p : ResolvedRayPhase Space × ℝ) :
    graphJoinScaleFaceEquiv p 7 = highCompactRadius p.1 := rfl

/-- Sign-lift height coordinate in `Fin 12 → ℝ`. -/
theorem graphJoinScaleFaceEquiv_apply_eleven (p : ResolvedRayPhase Space × ℝ) :
    graphJoinScaleFaceEquiv p 11 = p.2 := rfl

end Coordinates

section RecoveryAndNonDegeneracy

/-- Pointwise left-inverse property of `rayTubeControlRecovery` at any state
whose control direction is nonzero. -/
theorem rayTubeControlRecovery_apply_of_ne {X : Type*} {n : ℕ}
    (A : X → ℝ →ᵃ[ℝ] ((Fin n → ℝ) × ℝ)) {x : X} (hinj : A x 1 ≠ A x 0) (v : ℝ) :
    rayTubeControlRecovery A (x, A x v) = v := by
  have h1 : A x v - A x 0 = v • (A x 1 - A x 0) := by
    have ha := (A x).linear_apply_vsub v 0
    have hb := (A x).linear_apply_vsub 1 0
    simp only [vsub_eq_sub, sub_zero] at ha hb
    rw [← ha, ← hb, ← LinearMap.map_smul, smul_eq_mul, mul_one]
  have hpos := rayTubeDot_self_pos (sub_ne_zero.mpr hinj)
  unfold rayTubeControlRecovery
  dsimp only
  rw [h1, rayTubeDot_smul_left, mul_div_cancel_right₀ _ hpos.ne']

/-- Pointwise continuity of `rayTubeControlRecovery` at any point whose base
state has a nonzero control direction. -/
theorem continuousAt_rayTubeControlRecovery_of_ne {X : Type*} [TopologicalSpace X] {n : ℕ}
    {A : X → ℝ →ᵃ[ℝ] ((Fin n → ℝ) × ℝ)}
    (hA : Continuous (fun z : X × ℝ ↦ A z.1 z.2))
    {q : X × ((Fin n → ℝ) × ℝ)} (hinj : A q.1 1 ≠ A q.1 0) :
    ContinuousAt (rayTubeControlRecovery A) q := by
  have h0 : Continuous (fun p : X × ((Fin n → ℝ) × ℝ) ↦ A p.1 0) :=
    hA.comp (continuous_fst.prodMk continuous_const)
  have h1 : Continuous (fun p : X × ((Fin n → ℝ) × ℝ) ↦ A p.1 1) :=
    hA.comp (continuous_fst.prodMk continuous_const)
  have hd := h1.sub h0
  refine ((continuous_rayTubeDot.comp ((continuous_snd.sub h0).prodMk hd)).continuousAt).div
    ((continuous_rayTubeDot.comp (hd.prodMk hd)).continuousAt) ?_
  exact (rayTubeDot_self_pos (sub_ne_zero.mpr hinj)).ne'

/-- Non-degeneracy of the control direction for the compact high ray field:
on the embedded phase torus with `Ω.1 ≠ 0`, the first phase circle rotates
at speed `(-Ω.1 * v * q.1.1.2, Ω.1 * v * q.1.1.1)`, so `v = 1` and `v = 0`
give distinct velocities. -/
theorem highCompactRayVelocity_one_ne_zero
    (k m : TorusRayPhase Space → ℝ) {Ω : ℝ × ℝ} (δ : ℝ)
    {q : ResolvedRayPhase Space} (hΩ : Ω.1 ≠ 0) (hq : q.1 ∈ torusPhaseSet) :
    highCompactRayVelocity k m Ω δ q 1 ≠ highCompactRayVelocity k m Ω δ q 0 := by
  intro heq
  have h1 : torusRayTimeCircle (torusRayVelocity k m Ω δ (resolvedRayUnit q) 1) =
      torusRayTimeCircle (torusRayVelocity k m Ω δ (resolvedRayUnit q) 0) := by
    have hp := congrArg (fun z : ResolvedRayPhase Space ↦ z.1.1) heq
    simpa only [highCompactRayVelocity, resolved_rayVelocity_apply, resolved_raySplit_apply,
      torusRayTimeCircle_apply] using hp
  rw [torus_ray_timeCircle_velocity, torus_ray_timeCircle_velocity] at h1
  have ha : -Ω.1 * q.1.1.2 = 0 := by
    have hfst := congrArg Prod.fst h1
    change -Ω.1 * 1 * q.1.1.2 = -Ω.1 * 0 * q.1.1.2 at hfst
    linarith only [hfst]
  have hb : Ω.1 * q.1.1.1 = 0 := by
    have hsnd := congrArg Prod.snd h1
    change Ω.1 * 1 * q.1.1.1 = Ω.1 * 0 * q.1.1.1 at hsnd
    linarith only [hsnd]
  have hq2 : q.1.1.2 = 0 := (mul_eq_zero.mp ha).resolve_left (neg_ne_zero.mpr hΩ)
  have hq1 : q.1.1.1 = 0 := (mul_eq_zero.mp hb).resolve_left hΩ
  have hc : q.1.1.1 ^ 2 + q.1.1.2 ^ 2 = 1 := hq.1
  rw [hq1, hq2] at hc
  norm_num at hc

/-- Non-degeneracy of the control direction for the actual carrier transport
field `graphJoinCarrierTransport` on the phase torus when `Ω.1 ≠ 0`. -/
theorem graphJoinCarrierTransport_one_ne_zero
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    (b : P × (TorusPhase × Space) → Space →L[ℝ] Space)
    (B : P × (TorusPhase × Space) → Space) (p : P)
    {Ω : ℝ × ℝ} (δ : ℝ) {w : WeylTestAmbient}
    (hΩ : Ω.1 ≠ 0) (hw : graphJoinChartPhase w.1 ∈ torusPhaseSet) :
    graphJoinCarrierTransport b B p Ω δ w 1 ≠ graphJoinCarrierTransport b B p Ω δ w 0 := by
  intro heq
  have hc := congrArg graphJoinCarrierChart heq
  rw [graphJoinCarrierChart_carrierTransport, graphJoinCarrierChart_carrierTransport] at hc
  exact highCompactRayVelocity_one_ne_zero _ _ δ hΩ hw hc

end RecoveryAndNonDegeneracy

section FieldConstruction

/-- Cutoff affine velocity and action-rate field on `ResolvedRayPhase Space`.
Multiplying by a continuous cutoff `ψ` that equals `1` on the base compact set
and vanishes outside a compact subset of the metric-positivity region yields a
globally continuous field. -/
@[expose] noncomputable def graphJoinScaleFaceBaseField
    (k m : TorusRayPhase Space → ℝ) (Ω : ℝ × ℝ) (δ c : ℝ)
    (ψ : ResolvedRayPhase Space → ℝ) (q : ResolvedRayPhase Space) :
    ℝ →ᵃ[ℝ] (ResolvedRayPhase Space × ℝ) :=
  let v1 := highCompactRayVelocity k m Ω δ q 1
  let v0 := highCompactRayVelocity k m Ω δ q 0
  let r1 := 2 * c + resolvedRayError k m Ω q
  ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (ψ q • (v1 - v0), ψ q * r1)).toAffineMap +
    AffineMap.const ℝ ℝ (ψ q • v0, 0)

theorem graphJoinScaleFaceBaseField_apply
    (k m : TorusRayPhase Space → ℝ) (Ω : ℝ × ℝ) (δ c : ℝ)
    (ψ : ResolvedRayPhase Space → ℝ) (q : ResolvedRayPhase Space) (v : ℝ) :
    graphJoinScaleFaceBaseField k m Ω δ c ψ q v =
      (ψ q • highCompactRayVelocity k m Ω δ q v,
        ψ q * ((2 * c + resolvedRayError k m Ω q) * v)) := by
  let T := torusRayVelocity k m Ω δ (resolvedRayUnit q)
  have hT : v • (T 1 - T 0) + T 0 = T v := by
    have ha := T.linear_apply_vsub v 0
    have hb := T.linear_apply_vsub 1 0
    simp only [vsub_eq_sub, sub_zero] at ha hb
    have hc : v • (T 1 - T 0) = T v - T 0 := by
      rw [← ha, ← hb, ← LinearMap.map_smul, smul_eq_mul, mul_one]
    rw [hc, sub_add_cancel]
  have hv_lin : v • (highCompactRayVelocity k m Ω δ q 1 - highCompactRayVelocity k m Ω δ q 0) +
      highCompactRayVelocity k m Ω δ q 0 = highCompactRayVelocity k m Ω δ q v := by
    refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
    · simpa only [highCompactRayVelocity, resolved_rayVelocity_apply, resolved_raySplit_apply,
        Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
        using congrArg Prod.fst hT
    · simpa only [highCompactRayVelocity, resolved_rayVelocity_apply, resolved_raySplit_apply,
        Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
        using congrArg (fun z : TorusRayPhase Space ↦ z.2.1) hT
    · dsimp only [highCompactRayVelocity, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
        Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      ring
    · have hw : v • ((T 1).2.2 - (T 0).2.2) + (T 0).2.2 = (T v).2.2 :=
        congrArg (fun z : TorusRayPhase Space ↦ z.2.2) hT
      dsimp only [highCompactRayVelocity, resolved_rayVelocity_apply, resolved_raySplit_apply,
        Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
      rw [← hw, inner_add_right, inner_smul_right, inner_sub_right]
      module
  change v • (ψ q • (highCompactRayVelocity k m Ω δ q 1 - highCompactRayVelocity k m Ω δ q 0),
      ψ q * (2 * c + resolvedRayError k m Ω q)) +
    (ψ q • highCompactRayVelocity k m Ω δ q 0, 0) = _
  refine Prod.ext ?_ ?_
  · change v • (ψ q • (highCompactRayVelocity k m Ω δ q 1 - highCompactRayVelocity k m Ω δ q 0)) +
      ψ q • highCompactRayVelocity k m Ω δ q 0 = ψ q • highCompactRayVelocity k m Ω δ q v
    rw [smul_comm v (ψ q), ← smul_add, hv_lin]
  · change v * (ψ q * (2 * c + resolvedRayError k m Ω q)) + 0 =
      ψ q * ((2 * c + resolvedRayError k m Ω q) * v)
    ring

/-- The cutoff lifted affine field in `Fin 12 → ℝ` coordinates, obtained by
applying `liftControlField` with separator `highCompactRadius q - 10 / 11` and
height `signLiftHeight`, then conjugating by `graphJoinScaleFaceEquiv`. -/
@[expose] noncomputable def graphJoinScaleFaceField
    (k m : TorusRayPhase Space → ℝ) (Ω : ℝ × ℝ) (δ c : ℝ)
    (ψ : ResolvedRayPhase Space → ℝ) (x : Fin 12 → ℝ) :
    ℝ →ᵃ[ℝ] ((Fin 12 → ℝ) × ℝ) :=
  let d : ResolvedRayPhase Space → ℝ := fun q ↦ highCompactRadius q - 10 / 11
  let lifted := liftControlField d signLiftHeight (graphJoinScaleFaceBaseField k m Ω δ c ψ)
  ((graphJoinScaleFaceEquiv.toLinearMap.prodMap (LinearMap.id : ℝ →ₗ[ℝ] ℝ)).toAffineMap).comp
    (lifted (graphJoinScaleFaceEquiv.symm x))

theorem graphJoinScaleFaceField_apply
    (k m : TorusRayPhase Space → ℝ) (Ω : ℝ × ℝ) (δ c : ℝ)
    (ψ : ResolvedRayPhase Space → ℝ) (x : Fin 12 → ℝ) (v : ℝ) :
    let y := graphJoinScaleFaceEquiv.symm x
    let d : ResolvedRayPhase Space → ℝ := fun q ↦ highCompactRadius q - 10 / 11
    graphJoinScaleFaceField k m Ω δ c ψ x v =
      (graphJoinScaleFaceEquiv
        ((graphJoinScaleFaceBaseField k m Ω δ c ψ y.1 v).1,
          min 1 (max (-1) (y.2 / signLiftHeight (d y.1))) * deriv signLiftHeight (d y.1) *
            fderiv ℝ d y.1 (graphJoinScaleFaceBaseField k m Ω δ c ψ y.1 v).1),
        (graphJoinScaleFaceBaseField k m Ω δ c ψ y.1 v).2) := by
  intro y d
  unfold graphJoinScaleFaceField
  simp only [AffineMap.comp_apply, LinearMap.coe_toAffineMap, LinearMap.prodMap_apply,
    liftControlField_apply, LinearMap.id_apply]
  rfl

/-- Non-degeneracy of the lifted cutoff field `graphJoinScaleFaceField`
wherever `Ω.1 ≠ 0`, the phase lies on the torus, and the cutoff is nonzero. -/
theorem graphJoinScaleFaceField_one_ne_zero
    (k m : TorusRayPhase Space → ℝ) {Ω : ℝ × ℝ} (δ c : ℝ)
    (ψ : ResolvedRayPhase Space → ℝ) {x : Fin 12 → ℝ}
    (hΩ : Ω.1 ≠ 0)
    (hphase : (graphJoinScaleFaceEquiv.symm x).1.1 ∈ torusPhaseSet)
    (hψ : ψ (graphJoinScaleFaceEquiv.symm x).1 ≠ 0) :
    graphJoinScaleFaceField k m Ω δ c ψ x 1 ≠ graphJoinScaleFaceField k m Ω δ c ψ x 0 := by
  intro heq
  rw [graphJoinScaleFaceField_apply, graphJoinScaleFaceField_apply] at heq
  have h1 := graphJoinScaleFaceEquiv.injective (congrArg Prod.fst heq)
  have h2 := congrArg Prod.fst h1
  rw [graphJoinScaleFaceBaseField_apply, graphJoinScaleFaceBaseField_apply] at h2
  have h3 := smul_right_injective (ResolvedRayPhase Space) hψ h2
  exact highCompactRayVelocity_one_ne_zero k m δ hΩ hphase h3

/-- Given a compact base set `K₀` inside the metric-positivity region for
`C²` symbols `b, B`, there exists a continuous cutoff `ψ` equal to `1` on `K₀`
such that the lifted field `graphJoinScaleFaceField` is jointly continuous on
all of `(Fin 12 → ℝ) × ℝ`. -/
theorem exists_cutoff_continuous_graphJoinScaleFaceField
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {b : P × (TorusPhase × Space) → Space →L[ℝ] Space}
    {B : P × (TorusPhase × Space) → Space} (p : P) (Ω : ℝ × ℝ) (δ c : ℝ)
    (hb : ContDiff ℝ 2 b) (hB : ContDiff ℝ 2 B)
    {K₀ : Set (ResolvedRayPhase Space)} (hK₀ : IsCompact K₀)
    (hpos : ∀ q ∈ K₀, 0 < ⟪b (p, q.1, q.2.1) q.2.2.2, q.2.2.2⟫_ℝ) :
    ∃ ψ : ResolvedRayPhase Space → ℝ, Continuous ψ ∧ (∀ q ∈ K₀, ψ q = 1) ∧
      Continuous (fun z : (Fin 12 → ℝ) × ℝ ↦
        graphJoinScaleFaceField (graphJoinLimitMagnitude b p)
          (graphJoinLimitMomentum B p) Ω δ c ψ z.1 z.2) := by
  let k := graphJoinLimitMagnitude b p
  let m := graphJoinLimitMomentum B p
  let U : Set (ResolvedRayPhase Space) :=
    {q | 0 < ⟪b (p, q.1, q.2.1) q.2.2.2, q.2.2.2⟫_ℝ}
  have hb₀ : ContDiff ℝ 2 (fun u : TorusPhase × Space ↦ b (p, u)) :=
    hb.comp (contDiff_const.prodMk contDiff_id)
  have hB₀ : ContDiff ℝ 2 (fun u : TorusPhase × Space ↦ B (p, u)) :=
    hB.comp (contDiff_const.prodMk contDiff_id)
  have hU_open : IsOpen U := by
    refine isOpen_lt continuous_const ?_
    have hc : Continuous (fun q : ResolvedRayPhase Space ↦ b (p, q.1, q.2.1)) :=
      hb₀.continuous.comp (continuous_fst.prodMk continuous_snd.fst)
    exact (hc.clm_apply continuous_snd.snd.snd).inner continuous_snd.snd.snd
  obtain ⟨L, hL_compact, hK₀L, hLU⟩ := exists_compact_between hK₀ hU_open hpos
  obtain ⟨ψf, hψ_zero, hψ_one, _⟩ :=
    exists_continuous_zero_one_of_isClosed (isClosed_compl_iff.mpr isOpen_interior)
      hK₀.isClosed (disjoint_compl_left_iff_subset.mpr hK₀L)
  let ψ : ResolvedRayPhase Space → ℝ := fun q ↦ ψf q
  have hψ_cont : Continuous ψ := ψf.continuous
  have hψ_K₀ : ∀ q ∈ K₀, ψ q = 1 := fun q hq ↦ hψ_one hq
  have hψ_compl : ∀ q, q ∉ interior L → ψ q = 0 := fun q hq ↦ hψ_zero hq
  have hbase_cont : Continuous (fun z : ResolvedRayPhase Space × ℝ ↦
      graphJoinScaleFaceBaseField k m Ω δ c ψ z.1 z.2) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨q, v⟩
    by_cases hq : q ∈ L
    · have hqU : 0 < ⟪b (p, q.1, q.2.1) q.2.2.2, q.2.2.2⟫_ℝ := hLU hq
      have hk : ContDiffAt ℝ 2 k (resolvedRayUnit q) :=
        contDiffAt_graph_hamiltonianK hb₀.contDiffAt hqU
      have hm : ContDiffAt ℝ 2 m (resolvedRayUnit q) :=
        contDiffAt_graph_hamiltonianM hB₀.contDiffAt
      have hW : ContDiffAt ℝ 1 (fun z : ResolvedRayPhase Space × ℝ ↦
          resolvedRayVelocity k m Ω δ z.1 z.2) (q, v) :=
        contDiffAt_resolved_rayVelocity Ω δ hk hm
      have hE : ContDiffAt ℝ 1 (resolvedRayError k m Ω) q :=
        contDiffAt_resolved_rayError Ω hk hm (graph_hamiltonianK_pos hqU)
      have hWc := hW.continuousAt
      have hrc : ContinuousAt (fun z : ResolvedRayPhase Space × ℝ ↦
          highCompactRadius z.1) (q, v) :=
        ((highCompactRadius (E := Space)).continuous.comp continuous_fst).continuousAt
      have hEc : ContinuousAt (fun z : ResolvedRayPhase Space × ℝ ↦
          resolvedRayError k m Ω z.1) (q, v) :=
        ContinuousAt.comp (g := resolvedRayError k m Ω) (f := Prod.fst)
          hE.continuousAt continuous_fst.continuousAt
      have hG : ContinuousAt (fun z : ResolvedRayPhase Space × ℝ ↦
          highCompactRayVelocity k m Ω δ z.1 z.2) (q, v) :=
        hWc.fst.prodMk (hWc.snd.fst.prodMk
          ((((hrc.mul (continuousAt_const.sub hrc)).mul
            (continuousAt_const.add hEc)).mul continuousAt_snd).prodMk
            hWc.snd.snd.snd))
      have hψA : ContinuousAt (fun z : ResolvedRayPhase Space × ℝ ↦ ψ z.1) (q, v) :=
        (hψ_cont.comp continuous_fst).continuousAt
      have heq_fn : (fun z : ResolvedRayPhase Space × ℝ ↦
          graphJoinScaleFaceBaseField k m Ω δ c ψ z.1 z.2) =
          (fun z : ResolvedRayPhase Space × ℝ ↦
            (ψ z.1 • highCompactRayVelocity k m Ω δ z.1 z.2,
              ψ z.1 * ((2 * c + resolvedRayError k m Ω z.1) * z.2))) :=
        funext fun z ↦ graphJoinScaleFaceBaseField_apply k m Ω δ c ψ z.1 z.2
      rw [heq_fn]
      exact (hψA.smul hG).prodMk
        (hψA.mul ((continuousAt_const.add hEc).mul continuous_snd.continuousAt))
    · have hev : (fun z : ResolvedRayPhase Space × ℝ ↦
          graphJoinScaleFaceBaseField k m Ω δ c ψ z.1 z.2) =ᶠ[𝓝 (q, v)]
          (fun _ ↦ ((0 : ResolvedRayPhase Space), (0 : ℝ))) := by
        filter_upwards [(hL_compact.isClosed.isOpen_compl.preimage continuous_fst).mem_nhds hq]
          with z hz
        have hψ0 : ψ z.1 = 0 := hψ_compl z.1 (fun hi ↦ hz (interior_subset hi))
        rw [graphJoinScaleFaceBaseField_apply, hψ0, zero_smul, zero_mul]
      exact continuousAt_const.congr hev.symm
  have hd_smooth : ContDiff ℝ 1 (fun q : ResolvedRayPhase Space ↦
      highCompactRadius q - 10 / 11) :=
    (highCompactRadius (E := Space)).contDiff.sub contDiff_const
  have hlifted_cont : Continuous (fun z : (ResolvedRayPhase Space × ℝ) × ℝ ↦
      liftControlField (fun q ↦ highCompactRadius q - 10 / 11) signLiftHeight
        (graphJoinScaleFaceBaseField k m Ω δ c ψ) z.1 z.2) :=
    continuous_liftControlField hd_smooth (contDiff_signLiftHeight.of_le (by simp))
      (fun _ ht ↦ signLiftHeight_eq_zero_of_nonpos ht)
      (fun _ ht ↦ signLiftHeight_pos ht) hbase_cont
  refine ⟨ψ, hψ_cont, hψ_K₀, ?_⟩
  have hconj := hlifted_cont.comp (graphJoinScaleFaceEquiv.symm.continuous.prodMap continuous_id)
  exact ((graphJoinScaleFaceEquiv.continuous.comp hconj.fst).prodMk hconj.snd)

end FieldConstruction

section Growth

/-- A continuous sign-lift height `z` that never vanishes on a preconnected
time set `S` forces a constant sign of the control `v` whenever `v = ±1` follows
the sign of `z` almost everywhere. -/
theorem ae_fixed_sign_of_continuous_nonzero_lift {r v z : ℝ → ℝ}
    (hzc : Continuous z)
    (hz : ∀ t, (10 : ℝ) / 11 < r t → z t ≠ 0)
    (hvz : ∀ᵐ t ∂volume, (10 : ℝ) / 11 < r t → (0 < z t → v t = 1) ∧ (z t < 0 → v t = -1))
    (S : Set ℝ) (hS : IsPreconnected S) (hrS : ∀ t ∈ S, (10 : ℝ) / 11 < r t) :
    (∀ᵐ t ∂volume.restrict S, v t = 1) ∨ (∀ᵐ t ∂volume.restrict S, v t = -1) := by
  have hmeas : MeasurableSet S := (isPreconnected_iff_ordConnected.mp hS).measurableSet
  rcases S.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · left
    rw [Measure.restrict_empty]
    exact ae_zero.symm ▸ Filter.eventually_bot
  have hI := hS.image z hzc.continuousOn
  rcases lt_or_gt_of_ne (hz t₀ (hrS t₀ ht₀)) with hneg | hpos
  · right
    have hall : ∀ t ∈ S, z t < 0 := by
      intro t ht
      by_contra! hge
      have h0 : (0 : ℝ) ∈ z '' S := hI.Icc_subset ⟨t₀, ht₀, rfl⟩ ⟨t, ht, rfl⟩ ⟨hneg.le, hge⟩
      obtain ⟨u, hu, hu0⟩ := h0
      exact hz u (hrS u hu) hu0
    filter_upwards [ae_restrict_of_ae hvz, ae_restrict_mem hmeas] with t h ht
    exact (h (hrS t ht)).2 (hall t ht)
  · left
    have hall : ∀ t ∈ S, 0 < z t := by
      intro t ht
      by_contra! hle
      have h0 : (0 : ℝ) ∈ z '' S := hI.Icc_subset ⟨t, ht, rfl⟩ ⟨t₀, ht₀, rfl⟩ ⟨hle, hpos.le⟩
      obtain ⟨u, hu, hu0⟩ := h0
      exact hz u (hrS u hu) hu0
    filter_upwards [ae_restrict_of_ae hvz, ae_restrict_mem hmeas] with t h ht
    exact (h (hrS t ht)).1 (hall t ht)

/-- Action growth along admissible rays of the lifted scale-face tube field,
proved from `torusBandPathGeometry` and physical null arcs. -/
theorem graphJoinScaleFace_growth
    {k m : TorusRayPhase Space → ℝ} {Ω : ℝ × ℝ} {δ c l₀ c₀ C₀ : ℝ}
    {ψ : ResolvedRayPhase Space → ℝ}
    {K₀ : Set (ResolvedRayPhase Space)} {S : Set (TorusRayPhase Space)}
    {C : Set ((Fin 12 → ℝ) × ℝ)}
    (hK₀ : IsCompact K₀) (hψ : ∀ q ∈ K₀, ψ q = 1)
    (hl₀ : 0 < l₀) (hr : ∀ q ∈ K₀, highCompactRadius q ∈ Icc (l₀ / (1 + l₀)) 1)
    (hk : ∀ q ∈ K₀, ContDiffAt ℝ 2 k (resolvedRayUnit q))
    (hm : ∀ q ∈ K₀, ContDiffAt ℝ 2 m (resolvedRayUnit q))
    (hkh : torus_ray_pos_homogeneous k) (hmh : torus_ray_pos_homogeneous m)
    (hp : ∀ q ∈ K₀, 0 < k (resolvedRayUnit q))
    (hδ : 0 ≤ 1 + δ) (hc : 0 < 2 * c + 1) (hcoeff : 0 < 2 * c - δ)
    (hS : ∀ q ∈ K₀, ∀ l > 0, resolvedRayBlowDown (highRayWithMagnitude k q l) ∈ S)
    (geo : torusBandPathGeometry S k (torusRayVelocity k m Ω δ) (10 / l₀))
    (hc₀ : 0 < c₀) (hcC : c₀ ≤ C₀)
    (hlight : ∀ (y : ℝ → TorusRayPhase Space) (s t σ : ℝ), s ≠ t →
      (σ = 1 ∨ σ = -1) → MapsTo y (uIcc s t) S →
      AbsolutelyContinuousOnInterval y s t →
      (∀ᵐ u ∂volume.restrict (uIcc s t),
        HasDerivAt y (torusRayVelocity k m Ω δ (y u) σ) u) →
      Nonempty (HighPhysicalNullArc (fun u ↦ k (y u)) s t σ δ c₀ C₀))
    (hCbound : ∀ x v, v ∈ controlInterval C x → |v| ≤ 1)
    (hCsign : ∀ x v, v ∈ controlInterval C x → (10 : ℝ) / 11 < x 7 →
      (0 < x 11 → v = 1) ∧ (x 11 < 0 → v = -1)) :
    let d : ResolvedRayPhase Space → ℝ := fun q ↦ highCompactRadius q - 10 / 11
    let K : Set (Fin 12 → ℝ) := graphJoinScaleFaceEquiv '' signLiftStateSet d K₀
    let A := graphJoinScaleFaceField k m Ω δ c ψ
    ∀ (L : ℝ≥0) (x : ℝ → Fin 12 → ℝ) (I v : ℝ → ℝ),
      LipschitzWith L (fun t ↦ (x t, I t)) → MapsTo x univ K → Measurable v → I 0 = 0 →
      (∀ a b, AbsolutelyContinuousOnInterval (fun t ↦ (x t, I t)) a b) →
      (∀ᵐ t ∂volume, v t ∈ controlInterval C (x t) ∧
        HasDerivAt x (A (x t) (v t)).1 t ∧ HasDerivAt I (A (x t) (v t)).2 t) →
      (∀ a b, IntervalIntegrable (fun s ↦ (A (x s) (v s)).2) volume a b ∧
        I b - I a = ∫ s in a..b, (A (x s) (v s)).2) →
      0 < limsup (fun t ↦ (∫ s in 0..t, (A (x s) (v s)).2) / t) atTop ∨
      0 < limsup (fun t ↦ (∫ s in 0..(-t), (A (x s) (v s)).2) / t) atTop := by
  intro d K A L x I v hLip hxK hv _ _ hd _
  let q (t : ℝ) : ResolvedRayPhase Space := (graphJoinScaleFaceEquiv.symm (x t)).1
  let z (t : ℝ) : ℝ := (graphJoinScaleFaceEquiv.symm (x t)).2
  have hmem (t : ℝ) : (q t, z t) ∈ signLiftStateSet d K₀ := by
    have ht : x t ∈ K := hxK (mem_univ t)
    obtain ⟨y, hy, hye⟩ := ht
    change graphJoinScaleFaceEquiv.symm (x t) ∈ signLiftStateSet d K₀
    rw [← hye, graphJoinScaleFaceEquiv.symm_apply_apply]
    exact hy
  have hqK (t : ℝ) : q t ∈ K₀ := by
    rcases hmem t with ⟨a, ha, h⟩ | ⟨a, ha, h⟩
    · have hfst : a = q t := by
        simpa only [signLiftGraph, signLift, id_eq] using congrArg Prod.fst h
      exact hfst ▸ ha
    · have hfst : a = q t := by
        simpa only [signLiftGraph, signLift, id_eq] using congrArg Prod.fst h
      exact hfst ▸ ha
  have hz_ne (t : ℝ) (hr' : (10 : ℝ) / 11 < highCompactRadius (q t)) : z t ≠ 0 := by
    have hdp : 0 < d (q t) := sub_pos.mpr hr'
    rcases hmem t with ⟨a, _, h⟩ | ⟨a, _, h⟩
    · have hf : a = q t := by
        simpa only [signLiftGraph, signLift, id_eq] using congrArg Prod.fst h
      have hs : z t = signLiftHeight (d a) := by
        simpa [signLiftGraph, signLift] using (congrArg Prod.snd h).symm
      rw [hs, hf]
      exact (signLiftHeight_pos hdp).ne'
    · have hf : a = q t := by
        simpa only [signLiftGraph, signLift, id_eq] using congrArg Prod.fst h
      have hs : z t = -signLiftHeight (d a) := by
        simpa [signLiftGraph, signLift] using (congrArg Prod.snd h).symm
      rw [hs, hf]
      exact neg_ne_zero.mpr (signLiftHeight_pos hdp).ne'
  have hxLip : LipschitzWith L x := by
    simpa only [one_mul, Function.comp_def] using LipschitzWith.prod_fst.comp hLip
  let qProj : (Fin 12 → ℝ) →L[ℝ] ResolvedRayPhase Space :=
    (ContinuousLinearMap.fst ℝ (ResolvedRayPhase Space) ℝ).comp
      graphJoinScaleFaceEquiv.symm.toContinuousLinearMap
  have hqac (a b : ℝ) : AbsolutelyContinuousOnInterval q a b :=
    qProj.lipschitzWith.comp_absolutelyContinuousOnInterval
      ((LipschitzWith.prod_fst.comp hLip).lipschitzOnWith.absolutelyContinuousOnInterval)
  have hrac (a b : ℝ) : AbsolutelyContinuousOnInterval (fun t ↦ highCompactRadius (q t)) a b :=
    (highCompactRadius (E := Space)).lipschitzWith.comp_absolutelyContinuousOnInterval (hqac a b)
  have hzcont : Continuous z :=
    continuous_snd.comp (graphJoinScaleFaceEquiv.symm.continuous.comp hxLip.continuous)
  have hqd : ∀ᵐ t ∂volume, HasDerivAt q (highCompactRayVelocity k m Ω δ (q t) (v t)) t := by
    filter_upwards [hd] with t ⟨_, hxt, _⟩
    have hcomp := qProj.hasFDerivAt.comp_hasDerivAt t hxt
    have heq : qProj (A (x t) (v t)).1 = highCompactRayVelocity k m Ω δ (q t) (v t) := by
      change (graphJoinScaleFaceEquiv.symm (A (x t) (v t)).1).1 = _
      dsimp only [A]
      rw [graphJoinScaleFaceField_apply, graphJoinScaleFaceEquiv.symm_apply_apply]
      change (graphJoinScaleFaceBaseField k m Ω δ c ψ (q t) (v t)).1 = _
      rw [graphJoinScaleFaceBaseField_apply, hψ (q t) (hqK t), one_smul]
    rwa [heq] at hcomp
  have hrate (t : ℝ) : (A (x t) (v t)).2 = (2 * c + resolvedRayError k m Ω (q t)) * v t := by
    dsimp only [A]
    rw [graphJoinScaleFaceField_apply, graphJoinScaleFaceBaseField_apply,
      hψ (q t) (hqK t), one_mul]
  have hV : ∀ᵐ t ∂volume, |v t| ≤ 1 := hd.mono fun t ht ↦ hCbound (x t) (v t) ht.1
  have hR : ∀ᵐ t ∂volume, HasDerivAt (fun s ↦ highCompactRadius (q s))
      (highCompactRadius (q t) * (1 - highCompactRadius (q t)) *
        (δ + resolvedRayError k m Ω (q t)) * v t) t :=
    hqd.mono fun t ht ↦ (highCompactRadius (E := Space)).hasFDerivAt.comp_hasDerivAt t ht
  let e (t : ℝ) := resolvedRayError k m Ω (q t)
  have heK : ContinuousOn (resolvedRayError k m Ω) K₀ := fun u hu ↦
    (contDiffAt_resolved_rayError (n := 1) Ω (hk u hu) (hm u hu) (hp u hu)).continuousAt.continuousWithinAt
  have he : Measurable e :=
    (heK.comp_continuous (qProj.continuous.comp hxLip.continuous) hqK).measurable
  obtain ⟨B, hB⟩ := hK₀.exists_bound_of_continuousOn heK
  have hE : ∀ᵐ t ∂volume, |e t| ≤ B :=
    .of_forall fun t ↦ by simpa only [e, Real.norm_eq_abs] using hB _ (hqK t)
  let f (t : ℝ) := (δ + e t) * v t
  have hfmeas : Measurable f := (measurable_const.add he).mul hv
  have hfb : ∀ᵐ t ∂volume, ‖f t‖ ≤ |δ| + B := by
    filter_upwards [hV, hE] with t ht he'
    change ‖(δ + e t) * v t‖ ≤ |δ| + B
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ht).trans
      ((abs_add_le _ _).trans (add_le_add_right he' _))
  have hloc : LocallyIntegrable f volume := by
    rw [locallyIntegrable_iff]
    intro U hU
    let : IsFiniteMeasure (volume.restrict U) := ⟨by
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
      exact hU.measure_lt_top⟩
    exact Integrable.of_bound hfmeas.aestronglyMeasurable (|δ| + B) (ae_restrict_of_ae hfb)
  have hint (a b : ℝ) : IntervalIntegrable f volume a b :=
    intervalIntegrable_iff.mpr ((hloc.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  let l (t : ℝ) := (1 : ℝ) * Real.exp (∫ u in 0..t, f u)
  obtain ⟨_, hl, hlac, hlog⟩ := reconstructed_magnitude_log_ratio (a := 0) zero_lt_one hint
  change ∀ s t, Real.log (l t / l s) = ∫ u in s..t, f u at hlog
  have hld : ∀ᵐ t ∂volume, HasDerivAt l (f t * l t) t := by
    filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hloc] with t ht
    simpa only [l, one_mul, mul_comm] using ((ht 0).exp.const_mul (1 : ℝ))
  let y (t : ℝ) := resolvedRayBlowDown (highRayWithMagnitude k (q t) (l t))
  have hyK (t : ℝ) : y t ∈ S := hS _ (hqK t) _ (hl t)
  have hyL (t : ℝ) : k (y t) = l t :=
    high_ray_withMagnitude_magnitude hkh (hp _ (hqK t)) (hl t)
  obtain ⟨hyAC, hyD⟩ := high_ray_blowDown_ac_and_ae_hasDerivAt hkh hmh
    (fun t ↦ (hk _ (hqK t)).of_le (by norm_num))
    (fun t ↦ (hm _ (hqK t)).differentiableAt (by norm_num)) (fun t ↦ hp _ (hqK t))
    hl hqac hlac hqd hld
  have hcompare (s t σ : ℝ) (hsig : σ = 1 ∨ σ = -1)
      (hdir : σ * (t - s) = |t - s|)
      (hs : ∀ᵐ u ∂volume.restrict (uIcc s t), v u = σ) :
      (1 + δ) * |t - s| - 2 * Real.log (C₀ / c₀) ≤ ∫ u in s..t, f u := by
    by_cases hst : s = t
    · subst t
      have hn := Real.log_nonneg ((le_div_iff₀ hc₀).2 (by simpa only [one_mul] using hcC))
      rw [sub_self, abs_zero, mul_zero, intervalIntegral.integral_same]
      linarith only [hn]
    obtain ⟨arc⟩ := hlight y s t σ hst hsig (fun u _ ↦ hyK u) (hyAC s t) (by
      filter_upwards [ae_restrict_of_ae hyD, hs] with u hu hσu
      rw [← hσu]
      exact hu)
    have hcont : ContinuousOn (fun u ↦ k (y u)) (uIcc s t) := by
      simpa only [hyL] using (hlac s t).continuousOn
    rw [← hlog s t, ← hyL s, ← hyL t]
    exact high_log_comparison_of_physical_arc hdir arc.position_ac arc.covector_ac
      arc.timeCovector_ne arc.covector_deriv arc.covector_null arc.position_deriv arc.phase_ac
      arc.phase_deriv arc.timeDerivative_continuousOn arc.gradient_continuousOn hcont
      arc.magnitude_pairing hc₀ hcC arc.timelike_lower arc.timelike_upper arc.phase_bound
  have hsign := ae_fixed_sign_of_continuous_nonzero_lift
    (r := fun t ↦ highCompactRadius (q t)) (v := v) (z := z) hzcont hz_ne
    (hd.mono fun t ht hr' ↦ by
      have heq : highCompactRadius (q t) = x t 7 := by
        change highCompactRadius (graphJoinScaleFaceEquiv.symm (x t)).1 = x t 7
        rw [← graphJoinScaleFaceEquiv_apply_seven (graphJoinScaleFaceEquiv.symm (x t)),
          graphJoinScaleFaceEquiv.apply_symm_apply]
      have hr7 : (10 : ℝ) / 11 < x t 7 := by rwa [← heq]
      exact hCsign (x t) (v t) ht.1 hr7)
  have hres :
      0 < limsup (fun t ↦ (∫ s in 0..t, (2 * c + e s) * v s) / t) atTop ∨
      0 < limsup (fun t ↦ (∫ s in 0..(-t), (2 * c + e s) * v s) / t) atTop := by
    refine high_action_limsup_pos (l₀ := l₀) (M := 10 / l₀)
      hl₀ hδ hc hcoeff le_rfl hrac (fun t ↦ hr _ (hqK t)) he hv hE hV
      (hR.mono fun _ ht ↦ ht.deriv) hsign hcompare ?_
    intro Cp hmag hsign'
    exact high_control_liminf_of_torus_band_path_geometry hqK hS geo hkh hmh
      (fun u hu ↦ (hk u hu).of_le (by norm_num))
      (fun u hu ↦ (hm u hu).differentiableAt (by norm_num)) hp hqac hqd
      (fun t ↦ lt_of_le_of_ne (hr _ (hqK t)).2 (fun ht ↦ by
        have hlo := (hmag t).1
        rw [ht, sub_self, div_zero, zero_div] at hlo
        exact one_pos.not_ge hlo))
      hR hmag hsign' hv hV
  simpa only [hrate, e] using hres

end Growth

section Assembly

/-- Assemble a `GraphJoinRayTube` on a relative neighbourhood `D` of any
interior point `x₀` of the finite-scale face (`x₀.val.2.2.2.1 = 1` and
`0 < x₀.val.2.2.2.2`), with `l₀ = x₀.val.2.2.2.2 / 2` and
`D = {x | l₀ / (1 + l₀) < x.val.2.2.2.2}`.

The inputs are: torus phase membership, a.e. unit directions, `C²` smoothness
and positivity of the limiting metric/drift symbols, `Ω.1 ≠ 0`, action
parameters, `torusBandPathGeometry` and physical null arcs for the lifted rays,
a bounded control graph `Craw` over the lifted compact base whose vertical
closure fixes `v = ±1` on the two sheets above the join, and the localized
weak stationarity as the only remaining analytical hypothesis. -/
theorem graphJoinScaleFaceTube_of_path_geometry
    {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {outer : ℝ} {p m : Measure ↥(Carrier outer)}
    {b : P × (TorusPhase × Space) → Space →L[ℝ] Space}
    {B : P × (TorusPhase × Space) → Space} (p₀ : P)
    {Ω : ℝ × ℝ} {δ c c₀ C₀ : ℝ}
    {x₀ : ↥(Carrier outer)} (hx₀ : 0 < x₀.val.2.2.2.2)
    (hphase : ∀ x : ↥(Carrier outer), graphJoinChartPhase x.val.1 ∈ torusPhaseSet)
    (hb : ContDiff ℝ 2 b) (hB : ContDiff ℝ 2 B)
    (hΩ : Ω.1 ≠ 0) (hδ : 0 ≤ 1 + δ) (hc : 0 < 2 * c + 1) (hcoeff : 0 < 2 * c - δ)
    (hpos_b : ∀ q ∈ torusPhaseSet ×ˢ
        (closedBall (0 : Space) (outer + 1) ×ˢ
          (Icc ((x₀.val.2.2.2.2 / 2) / (1 + x₀.val.2.2.2.2 / 2)) 1 ×ˢ
            Metric.sphere (0 : Space) 1)),
      0 < ⟪b (p₀, q.1, q.2.1) q.2.2.2, q.2.2.2⟫_ℝ)
    {S : Set (TorusRayPhase Space)}
    (hS : ∀ q ∈ torusPhaseSet ×ˢ
        (closedBall (0 : Space) (outer + 1) ×ˢ
          (Icc ((x₀.val.2.2.2.2 / 2) / (1 + x₀.val.2.2.2.2 / 2)) 1 ×ˢ
            Metric.sphere (0 : Space) 1)),
      ∀ l > 0, resolvedRayBlowDown
        (highRayWithMagnitude (graphJoinLimitMagnitude b p₀) q l) ∈ S)
    (geo : torusBandPathGeometry S (graphJoinLimitMagnitude b p₀)
      (torusRayVelocity (graphJoinLimitMagnitude b p₀) (graphJoinLimitMomentum B p₀) Ω δ)
      (10 / (x₀.val.2.2.2.2 / 2)))
    (hc₀ : 0 < c₀) (hcC : c₀ ≤ C₀)
    (hlight : ∀ (y : ℝ → TorusRayPhase Space) (s t σ : ℝ), s ≠ t →
      (σ = 1 ∨ σ = -1) → MapsTo y (uIcc s t) S →
      AbsolutelyContinuousOnInterval y s t →
      (∀ᵐ u ∂volume.restrict (uIcc s t),
        HasDerivAt y (torusRayVelocity (graphJoinLimitMagnitude b p₀)
          (graphJoinLimitMomentum B p₀) Ω δ (y u) σ) u) →
      Nonempty (HighPhysicalNullArc (fun u ↦ graphJoinLimitMagnitude b p₀ (y u))
        s t σ δ c₀ C₀)) :
    let l₀ := x₀.val.2.2.2.2 / 2
    let D : Set ↥(Carrier outer) := {x | l₀ / (1 + l₀) < x.val.2.2.2.2}
    let k := graphJoinLimitMagnitude b p₀
    let mom := graphJoinLimitMomentum B p₀
    let d : ResolvedRayPhase Space → ℝ := fun q ↦ highCompactRadius q - 10 / 11
    let K₀ : Set (ResolvedRayPhase Space) :=
      torusPhaseSet ×ˢ (closedBall (0 : Space) (outer + 1) ×ˢ
        (Icc (l₀ / (1 + l₀)) 1 ×ˢ Metric.sphere (0 : Space) 1))
    let K : Set (Fin 12 → ℝ) := graphJoinScaleFaceEquiv '' signLiftStateSet d K₀
    let eP : ↥(Carrier outer) → Fin 12 → ℝ :=
      fun x ↦ graphJoinScaleFaceEquiv (signLiftGraph d true (graphJoinCarrierChart x.val))
    let eM : ↥(Carrier outer) → Fin 12 → ℝ :=
      fun x ↦ graphJoinScaleFaceEquiv (signLiftGraph d false (graphJoinCarrierChart x.val))
    (∀ᵐ x ∂(p.restrict D + m.restrict D), ‖x.val.2.2.1‖ = 1) →
    ∃ ψ : ResolvedRayPhase Space → ℝ, Continuous ψ ∧ (∀ q ∈ K₀, ψ q = 1) ∧
      ∀ (Craw : Set ((Fin 12 → ℝ) × ℝ)) (uP uM : (Fin 12 → ℝ) → ℝ),
        Craw ⊆ K ×ˢ Icc (-1 : ℝ) 1 →
        (∀ x v, (x, v) ∈ Craw → (10 : ℝ) / 11 < x 7 →
          (0 < x 11 → v = 1) ∧ (x 11 < 0 → v = -1)) →
        AEMeasurable uP ((p.restrict D).map eP) →
        AEMeasurable uM ((m.restrict D).map eM) →
        (∀ᵐ x ∂(p.restrict D).map eP,
          x ∈ K ∧ uP x ∈ controlInterval (closure Craw) x) →
        (∀ᵐ x ∂(m.restrict D).map eM,
          x ∈ K ∧ uM x ∈ controlInterval (closure Craw) x) →
        (∀ f : (Fin 12 → ℝ) → ℝ, ContDiff ℝ ∞ f →
          (∫ x, fderiv ℝ f x (graphJoinScaleFaceField k mom Ω δ c ψ x (uP x)).1 +
            (graphJoinScaleFaceField k mom Ω δ c ψ x (uP x)).2 * f x ∂(p.restrict D).map eP) +
          (∫ x, fderiv ℝ f x (graphJoinScaleFaceField k mom Ω δ c ψ x (uM x)).1 +
            (graphJoinScaleFaceField k mom Ω δ c ψ x (uM x)).2 * f x ∂(m.restrict D).map eM) = 0) →
        D ∈ 𝓝[graphJoinFaceSet outer] x₀ ∧ Nonempty (GraphJoinRayTube outer p m D) := by
  intro l₀ D k mom d K₀ K eP eM hunit
  have hl₀ : 0 < l₀ := half_pos hx₀
  have hmemD : x₀ ∈ D := by
    change l₀ / (1 + l₀) < x₀.val.2.2.2.2
    have h1 : l₀ / (1 + l₀) < l₀ := by
      rw [div_lt_iff₀ (add_pos zero_lt_one hl₀)]
      nlinarith only [hl₀]
    exact h1.trans (half_lt_self hx₀)
  have hDopen : IsOpen D :=
    isOpen_lt continuous_const
      (continuous_snd.snd.snd.snd.comp continuous_subtypeVal)
  have hDnhds : D ∈ 𝓝[graphJoinFaceSet outer] x₀ :=
    mem_nhdsWithin_of_mem_nhds (hDopen.mem_nhds hmemD)
  have hK₀ : IsCompact K₀ :=
    isCompact_torusPhaseSet.prod
      ((isCompact_closedBall (0 : Space) (outer + 1)).prod
        (isCompact_Icc.prod (isCompact_sphere (0 : Space) 1)))
  have hd_smooth : ContDiff ℝ ∞ d :=
    (highCompactRadius (E := Space)).contDiff.sub contDiff_const
  have hd_cont : Continuous d := hd_smooth.continuous
  have hK : IsCompact K := (isCompact_signLiftStateSet hd_cont hK₀).image
    graphJoinScaleFaceEquiv.continuous
  obtain ⟨ψ, hψ_cont, hψ_K₀, hA_cont⟩ :=
    exists_cutoff_continuous_graphJoinScaleFaceField p₀ Ω δ c hb hB hK₀ hpos_b
  refine ⟨ψ, hψ_cont, hψ_K₀, ?_⟩
  intro Craw uP uM hCraw_sub hCraw_sign huP huM hP hM hstat
  let C : Set ((Fin 12 → ℝ) × ℝ) := closure Craw
  let A := graphJoinScaleFaceField k mom Ω δ c ψ
  have hC : IsCompact C := (hK.prod isCompact_Icc).closure_of_subset hCraw_sub
  have hC_sub : C ⊆ K ×ˢ Icc (-1 : ℝ) 1 := closure_minimal hCraw_sub (hK.isClosed.prod isClosed_Icc)
  have hC_sign : ∀ x v, (x, v) ∈ C → (10 : ℝ) / 11 < x 7 →
      (0 < x 11 → v = 1) ∧ (x 11 < 0 → v = -1) := by
    let T : Set ((Fin 12 → ℝ) × ℝ) :=
      {q | (10 : ℝ) / 11 < q.1 7 → (0 < q.1 11 → q.2 = 1) ∧ (q.1 11 < 0 → q.2 = -1)}
    have hclosed : IsClosed T := by
      have h1 : IsClosed {q : (Fin 12 → ℝ) × ℝ |
          ((10 : ℝ) / 11 < q.1 7 ∧ 0 < q.1 11) → q.2 = 1} := by
        rw [show {q : (Fin 12 → ℝ) × ℝ | ((10 : ℝ) / 11 < q.1 7 ∧ 0 < q.1 11) → q.2 = 1} =
            {q | (10 : ℝ) / 11 < q.1 7 ∧ 0 < q.1 11}ᶜ ∪ {q | q.2 = 1} by
          ext q; simp [imp_iff_not_or]]
        exact (isClosed_compl_iff.mpr
          ((isOpen_lt continuous_const ((continuous_apply 7).comp continuous_fst)).inter
            (isOpen_lt continuous_const ((continuous_apply 11).comp continuous_fst)))).union
          (isClosed_eq continuous_snd continuous_const)
      have h2 : IsClosed {q : (Fin 12 → ℝ) × ℝ |
          ((10 : ℝ) / 11 < q.1 7 ∧ q.1 11 < 0) → q.2 = -1} := by
        rw [show {q : (Fin 12 → ℝ) × ℝ | ((10 : ℝ) / 11 < q.1 7 ∧ q.1 11 < 0) → q.2 = -1} =
            {q | (10 : ℝ) / 11 < q.1 7 ∧ q.1 11 < 0}ᶜ ∪ {q | q.2 = -1} by
          ext q; simp [imp_iff_not_or]]
        exact (isClosed_compl_iff.mpr
          ((isOpen_lt continuous_const ((continuous_apply 7).comp continuous_fst)).inter
            (isOpen_lt ((continuous_apply 11).comp continuous_fst) continuous_const))).union
          (isClosed_eq continuous_snd continuous_const)
      have hTeq : T = {q : (Fin 12 → ℝ) × ℝ | ((10 : ℝ) / 11 < q.1 7 ∧ 0 < q.1 11) → q.2 = 1} ∩
          {q : (Fin 12 → ℝ) × ℝ | ((10 : ℝ) / 11 < q.1 7 ∧ q.1 11 < 0) → q.2 = -1} := by
        ext q
        simp only [T, mem_ofPred_eq, mem_inter_iff]
        tauto
      rw [hTeq]
      exact h1.inter h2
    have hcl : C ⊆ T := closure_minimal (fun q hq hr' ↦ hCraw_sign q.1 q.2 hq hr') hclosed
    exact fun x v hxv hr' ↦ hcl hxv hr'
  have hK_nondeg : ∀ x ∈ K, A x 1 ≠ A x 0 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := hx
    have hy1 : y.1 ∈ K₀ := by
      rcases hy with ⟨a, ha, h⟩ | ⟨a, ha, h⟩
      · have hfst : a = y.1 := by
          simpa only [signLiftGraph, signLift, id_eq] using congrArg Prod.fst h
        exact hfst ▸ ha
      · have hfst : a = y.1 := by
          simpa only [signLiftGraph, signLift, id_eq] using congrArg Prod.fst h
        exact hfst ▸ ha
    apply graphJoinScaleFaceField_one_ne_zero k mom δ c ψ hΩ
    · rw [graphJoinScaleFaceEquiv.symm_apply_apply]; exact hy1.1
    · rw [graphJoinScaleFaceEquiv.symm_apply_apply, hψ_K₀ y.1 hy1]; exact one_ne_zero
  have hCI_bound : ∀ x v, v ∈ controlInterval C x → |v| ≤ 1 := by
    rintro x v ⟨lo, hi, hlo, hhi, hlv, hvh⟩
    exact abs_le.mpr ⟨(hC_sub hlo).2.1.trans hlv, hvh.trans (hC_sub hhi).2.2⟩
  have hCI_sign : ∀ x v, v ∈ controlInterval C x → (10 : ℝ) / 11 < x 7 →
      (0 < x 11 → v = 1) ∧ (x 11 < 0 → v = -1) := by
    rintro x v ⟨lo, hi, hlo, hhi, hlv, hvh⟩ hr'
    constructor
    · intro hz
      have h1 := (hC_sign x lo hlo hr').1 hz
      have h2 := (hC_sign x hi hhi hr').1 hz
      linarith only [hlv, hvh, h1, h2]
    · intro hz
      have h1 := (hC_sign x lo hlo hr').2 hz
      have h2 := (hC_sign x hi hhi hr').2 hz
      linarith only [hlv, hvh, h1, h2]
  have hb₀ : ContDiff ℝ 2 (fun u : TorusPhase × Space ↦ b (p₀, u)) :=
    hb.comp (contDiff_const.prodMk contDiff_id)
  have hB₀ : ContDiff ℝ 2 (fun u : TorusPhase × Space ↦ B (p₀, u)) :=
    hB.comp (contDiff_const.prodMk contDiff_id)
  have hkh : torus_ray_pos_homogeneous k := fun r hr' q ↦ by
    change graphHamiltonianK (fun w ↦ b (p₀, w)) (torusRayFiberScale r q) =
      r * graphHamiltonianK (fun w ↦ b (p₀, w)) q
    simp only [graphHamiltonianK, torusRayFiberScale_apply, map_smul,
      real_inner_smul_left, real_inner_smul_right]
    rw [show r * (r * ⟪b (p₀, q.1, q.2.1) q.2.2, q.2.2⟫_ℝ) =
      r ^ 2 * ⟪b (p₀, q.1, q.2.1) q.2.2, q.2.2⟫_ℝ by ring,
      Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr'.le]
  have hmh : torus_ray_pos_homogeneous mom := fun r hr' q ↦ by
    change graphHamiltonianM (fun w ↦ B (p₀, w)) (torusRayFiberScale r q) =
      r * graphHamiltonianM (fun w ↦ B (p₀, w)) q
    simp only [graphHamiltonianM, torusRayFiberScale_apply, real_inner_smul_right]
  have _ := hunit
  refine ⟨hDnhds, ⟨{
    n := 12
    eP := eP
    eM := eM
    measurable_eP := (graphJoinScaleFaceEquiv.continuous.comp
      ((contDiff_signLiftGraph le_rfl hd_smooth true).continuous.comp
        (graphJoinCarrierChart.continuous.comp continuous_subtypeVal))).measurable
    measurable_eM := (graphJoinScaleFaceEquiv.continuous.comp
      ((contDiff_signLiftGraph le_rfl hd_smooth false).continuous.comp
        (graphJoinCarrierChart.continuous.comp continuous_subtypeVal))).measurable
    K := K
    C := C
    A := A
    B := rayTubeControlRecovery A
    uP := uP
    uM := uM
    isCompact_K := hK
    isCompact_C := hC
    continuous_A := hA_cont
    continuousOn_B := fun q hq ↦ by
      obtain ⟨⟨x, v⟩, ⟨lo, hi, hlo, _, _, _⟩, hqx⟩ := hq
      have hxK : x ∈ K := (hC_sub hlo).1
      have hq1 : q.1 = x := (congrArg Prod.fst hqx).symm
      exact (continuousAt_rayTubeControlRecovery_of_ne hA_cont (hq1 ▸ hK_nondeg x hxK)).continuousWithinAt
    recover := fun x v ⟨lo, _, hlo, _, _, _⟩ ↦
      rayTubeControlRecovery_apply_of_ne A (hK_nondeg x (hC_sub hlo).1) v
    aemeasurable_uP := huP
    aemeasurable_uM := huM
    ae_mem_P := hP
    ae_mem_M := hM
    stationary := hstat
    growth := graphJoinScaleFace_growth hK₀ hψ_K₀ hl₀
      (fun q hq ↦ hq.2.2.1)
      (fun q hq ↦ contDiffAt_graph_hamiltonianK hb₀.contDiffAt (hpos_b q hq))
      (fun q hq ↦ contDiffAt_graph_hamiltonianM hB₀.contDiffAt)
      hkh hmh
      (fun q hq ↦ graph_hamiltonianK_pos (hpos_b q hq))
      hδ hc hcoeff hS geo hc₀ hcC hlight hCI_bound hCI_sign
  }⟩⟩

end Assembly

end NLW
