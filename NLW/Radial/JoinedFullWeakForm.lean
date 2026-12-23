module

public import NLW.Radial.JoinedPhysicalModalReadback

import all NLW.Radial.JoinedPhysicalModalReadback
import all NLW.Radial.JoinedPhysicalModalPairings
import all NLW.Radial.JoinedPhysicalCompletion

/-! # The collar weak form of the joined problem does not see the inner ball

Section 5.6. The concrete left-hand side of the joined weak equation
(`PhysicalJoinedCollarData.exists_joinedPhysicalWeakEquationPairing`) is assembled from the collar
pairings `joinedBallCollarEnergyPairing` (ball abscissae in `Ioc (ξ s) R`) and
`joinedShellCollarEnergyPairing` (shell abscissae in `Ioc (X t) xc`). This module exhibits a nonzero
field of the physical energy product, with vanishing exterior trace, which is annihilated by every
such collar pairing: its ball slot is a constant vector on the inner strip `Ioc 0 u × Tr` and all
shell slots vanish. Hence uniqueness of the weak problem tested only on collar tests fails on the
full energy space.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace NLW

local notation "Transverse" => OuterTorus × UnitSphere
local notation "BallVector" => WithLp 2
  (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3 × Fin 3))
local notation "BallStrip[" R "," S "]" => (Measure.prod (volume.restrict (Ioc 0 R))
  (joinedAngularArea S • outerTransverseMeasure))

/-- The angular area of a nondegenerate radius is nonzero. -/
theorem joinedAngularArea_ne_zero {S : ℝ} (hS : S ≠ 0) : joinedAngularArea S ≠ 0 := by
  unfold joinedAngularArea
  refine mul_ne_zero ?_ ?_
  · exact (ENNReal.toNNReal_pos
      (Measure.measure_univ_ne_zero.mpr (Measure.toSphere_ne_zero _))
      (measure_ne_top _ _)).ne'
  · exact (Real.toNNReal_pos.mpr (pow_pos_of_ne_zero hS)).ne'
where
  pow_pos_of_ne_zero {S : ℝ} (hS : S ≠ 0) : 0 < S ^ 2 := by positivity

theorem measurableSet_joinedInnerBallStrip (u : ℝ) :
    MeasurableSet (Ioc 0 u ×ˢ (univ : Set Transverse)) :=
  measurableSet_Ioc.prod MeasurableSet.univ

theorem joinedInnerBallStrip_ne_top (u R S : ℝ) :
    BallStrip[R, S] (Ioc 0 u ×ˢ (univ : Set Transverse)) ≠ ∞ :=
  measure_ne_top _ _

/-- The inner strip has positive measure for a positive inner radius. -/
theorem joinedInnerBallStrip_ne_zero {u R S : ℝ} (hu : 0 < u) (hR : 0 < R) (hS : S ≠ 0) :
    BallStrip[R, S] (Ioc 0 u ×ˢ (univ : Set Transverse)) ≠ 0 := by
  rw [Measure.prod_prod]
  refine mul_ne_zero ?_ ?_
  · rw [Measure.restrict_apply measurableSet_Ioc, Ioc_inter_Ioc, max_self, Real.volume_Ioc]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr (lt_min hu hR))).ne'
  · rw [_root_.smul_apply, measure_univ, ENNReal.smul_def, smul_eq_mul, mul_one]
    exact ENNReal.coe_ne_zero.mpr (joinedAngularArea_ne_zero hS)

/-- A field of the physical energy product whose ball slot is the constant
vector `e` on the inner strip `Ioc 0 u × Tr` and whose shell slots vanish. -/
noncomputable def joinedInnerBallField (R a b S u : ℝ) (e : BallVector) :
    JoinedPhysicalModalL2 R a b S :=
  WithLp.toLp 2 (indicatorConstLp 2 (measurableSet_joinedInnerBallStrip u)
    (joinedInnerBallStrip_ne_top u R S) e, 0)

/-- The inner ball field is nonzero as soon as `0 < u`, `0 < R`, `S ≠ 0`, `e ≠ 0`. -/
theorem joinedInnerBallField_ne_zero {R a b S u : ℝ} {e : BallVector}
    (hu : 0 < u) (hR : 0 < R) (hS : S ≠ 0) (he : e ≠ 0) :
    joinedInnerBallField R a b S u e ≠ 0 := by
  intro h0
  have h1 := congrArg norm h0
  rw [norm_zero, joinedInnerBallField, WithLp.norm_toLp_fst,
    norm_indicatorConstLp (by norm_num) (by norm_num)] at h1
  rcases mul_eq_zero.mp h1 with h | h
  · exact he (norm_eq_zero.mp h)
  · have hpos : 0 < BallStrip[R, S].real (Ioc 0 u ×ˢ (univ : Set Transverse)) :=
      ENNReal.toReal_pos (joinedInnerBallStrip_ne_zero hu hR hS)
        (joinedInnerBallStrip_ne_top u R S)
    have := Real.rpow_pos_of_pos hpos (1 / (2 : ℝ≥0∞).toReal)
    exact this.ne' h

/-- The inner ball field has zero exterior trace. -/
theorem joinedPhysicalModalTrace_joinedInnerBallField {R a b S u : ℝ} (hab : a < b)
    (e : BallVector) :
    joinedPhysicalModalTrace (R := R) (S := S) hab (joinedInnerBallField R a b S u e) = 0 := by
  unfold joinedPhysicalModalTrace joinedInnerBallField
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    WithLp.sndL_apply, WithLp.toLp_snd, map_zero, Prod.mk_zero_zero]

/-- Every shell energy pairing annihilates the inner ball field. -/
theorem joinedShellEnergyPairing_joinedInnerBallField {R a b S u : ℝ} (i : Fin 3)
    {k : ℝ → Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure)}
    (hk : MemLp k 2 (shellIntervalMeasure a b)) (e : BallVector) :
    joinedShellEnergyPairing (R := R) i hk (joinedInnerBallField R a b S u e) = 0 := by
  unfold joinedShellEnergyPairing joinedInnerBallField
  simp only [ContinuousLinearMap.comp_apply, WithLp.sndL_apply, WithLp.toLp_snd, map_zero]

/-- Every shell collar pairing annihilates the inner ball field. -/
theorem joinedShellCollarEnergyPairing_joinedInnerBallField {R a b S u w : ℝ} (i : Fin 3)
    (haw : a ≤ w) {k : ℝ → Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure)}
    (hk : ContinuousOn k (Icc w b)) (e : BallVector) :
    joinedShellCollarEnergyPairing (R := R) i haw hk (joinedInnerBallField R a b S u e) = 0 :=
  joinedShellEnergyPairing_joinedInnerBallField i _ e

/-- Every ball collar pairing on a collar `Ioc w R` with `u ≤ w` annihilates
the inner ball field supported in `Ioc 0 u`. -/
theorem joinedBallCollarEnergyPairing_joinedInnerBallField {R a b S u w : ℝ} (huw : u ≤ w)
    (hw : 0 ≤ w) {k : ℝ × Transverse → BallVector} (hk : ContinuousOn k (Icc w R ×ˢ univ))
    (e : BallVector) :
    joinedBallCollarEnergyPairing (a := a) (b := b) (S := S) hw hk
      (joinedInnerBallField R a b S u e) = 0 := by
  unfold joinedBallCollarEnergyPairing joinedBallEnergyPairing
  simp only [ContinuousLinearMap.comp_apply, WithLp.fstL_apply, joinedInnerBallField,
    WithLp.toLp_fst, innerSL_apply_apply]
  rw [L2.inner_def]
  apply integral_eq_zero_of_ae
  filter_upwards [MemLp.coeFn_toLp (ball_collar_memLp (S := S) hw hk),
    indicatorConstLp_coeFn (p := 2) (hs := measurableSet_joinedInnerBallStrip u)
      (hμs := joinedInnerBallStrip_ne_top u R S) (c := e)] with z h1 h2
  rw [h1, h2]
  by_cases hz : z ∈ Ioc w R ×ˢ (univ : Set Transverse)
  · have hz' : z ∉ Ioc 0 u ×ˢ (univ : Set Transverse) := fun h =>
      absurd (h.1.2.trans huw) (not_le.mpr hz.1.1)
    simp only [indicator_of_notMem hz', inner_zero_right, Pi.zero_apply]
  · simp only [indicator_of_notMem hz, inner_zero_left, Pi.zero_apply]

/-- Section 5.6, failure of uniqueness for the collar weak form. For `0 < u ≤ w`, `0 < R` and `S ≠
0` there is a nonzero field of the physical energy product with zero exterior trace which is
annihilated by every ball collar pairing on `Ioc w R` and by every shell collar pairing. The
left-hand side built in `PhysicalJoinedCollarData.exists_joinedPhysicalWeakEquationPairing` is a sum
of such pairings with `w = ξ s`. -/
theorem exists_joinedInnerBallField_collar_invisible {R a b S u w : ℝ} (hab : a < b)
    (hu : 0 < u) (huw : u ≤ w) (hR : 0 < R) (hS : S ≠ 0) :
    ∃ E : JoinedPhysicalModalL2 R a b S, E ≠ 0 ∧
      joinedPhysicalModalTrace (R := R) (S := S) hab E = 0 ∧
      (∀ (hw : 0 ≤ w) (k : ℝ × Transverse → BallVector)
        (hk : ContinuousOn k (Icc w R ×ˢ univ)),
        joinedBallCollarEnergyPairing (a := a) (b := b) (S := S) hw hk E = 0) ∧
      (∀ (i : Fin 3) (v : ℝ) (hav : a ≤ v)
        (k : ℝ → Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure))
        (hk : ContinuousOn k (Icc v b)),
        joinedShellCollarEnergyPairing (R := R) i hav hk E = 0) := by
  let e : BallVector := WithLp.toLp 2 (EuclideanSpace.single 0 1, 0)
  have he : e ≠ 0 := by
    intro h
    have := congrArg (fun x : BallVector => (WithLp.ofLp x).1 0) h
    simp [e] at this
  exact ⟨joinedInnerBallField R a b S u e, joinedInnerBallField_ne_zero hu hR hS he,
    joinedPhysicalModalTrace_joinedInnerBallField hab e,
    fun hw _ hk => joinedBallCollarEnergyPairing_joinedInnerBallField huw hw hk e,
    fun i _ hav _ hk => joinedShellCollarEnergyPairing_joinedInnerBallField i hav hk e⟩

/-- The abstract obstruction to a uniqueness clause of the form `huniq`
(`JoinedModeIdentification.lean`): a nonzero `u` invisible to all equation
tests and to the lower-order source readout forbids every such clause. -/
theorem not_joined_weak_uniqueness_of_invisible {Q E F G : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] [AddCommGroup G] [Module ℝ G]
    (lhs : Q → E →ₗ[ℝ] ℝ) (rhs : Q → F →ₗ[ℝ] ℝ) (P : E →ₗ[ℝ] F) (H : F → E)
    {u : E} (hu : u ≠ 0) (hl : ∀ q, lhs q u = 0) (hr : ∀ q, rhs q (P u) = 0) :
    ¬ ∀ f v, (∀ q, lhs q v + rhs q (P v) = rhs q f) → H f = v := by
  intro huniq
  have h1 := huniq 0 u fun q => by rw [hl, hr, map_zero, add_zero]
  have h2 := huniq 0 0 fun q => by simp only [map_zero, add_zero]
  exact hu (h1.symm.trans h2)

end NLW
