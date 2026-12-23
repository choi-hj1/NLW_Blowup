module

public import NLW.Acoustic.ShiftedPeriodicEnergySpace
import all NLW.Acoustic.ShiftedPeriodicInterior

/-! # The actual coefficient array of the shifted periodic problem

Theorem 3(i) and Proposition 5.3. The solver chain of `ShiftedActualSolver`,
`ShiftedPeriodicEnergySpace` and `ShiftedTangentialOrders` works for an abstract coefficient array.
This module writes down the concrete array for the normalized shifted interior operator
`shiftedInteriorNormalizedOperator` at a base graph.

* `shiftedActualLowerMap` is the first and zeroth order part of the
  constant-direction flux identity
  `shiftedInteriorNormalizedOperator_eq_cartesianFlux`, as a linear map on the
  value and the differential of the unknown. Its values on the dual
  Cartesian jets are the lower coefficients.
* `shiftedActualPointArray` is the full array in the energy convention of
  `periodicEnergyForm`: index `none` is the value slot, `some l` the
  derivative along the constant Cartesian direction `l`; the principal block
  is the negative flux matrix.
* `shiftedActualCoefficient` evaluates the array of the slow slice of a base
  graph on the real angle cover; `shiftedActualCoefficient_add_angle`
  records periodicity in the angles.
* `shiftedInteriorNormalizedOperator_mul_eq_divergence_add_array` is the
  pointwise weak identity: the operator times a test equals a divergence in
  constant directions plus the array paired with the two jets.
  `shiftedInteriorNormalizedOperator_mul_eq_periodicEnergyJet` states it in
  the jet slots of the periodic energy space, and
  `shiftedInteriorSource_mul_eq_periodicEnergyJet` connects the source
  normalization `shiftedInteriorSourceWeight`.
* `shiftedActualExtendedCoefficient` blends the actual array with a reference
  array by a spatial cutoff, as in the extension to the auxiliary ball.

Not proved here: the integration of the divergence over the torus and the
ball, regularity of the lower coefficients, quantitative derivative bounds,
and the tangential smallness hypothesis of
`sum_norm_tangentialOrder_le_of_matchingDirections`.
-/

public section

open Function
open scoped ContDiff RealInnerProductSpace

namespace NLW

local notation "ST" => ℝ × Space
local notation "Chart" => (ℝ × ℝ) × Space

/-- Coordinate functionals dual to the constant Cartesian directions
`shiftedInteriorCartesianDirection`. -/
@[expose] noncomputable def shiftedCartesianDual (e : OrthonormalBasis (Fin 3) ℝ Space) :
    Option (Fin 3) → ST →L[ℝ] ℝ
  | none => ContinuousLinearMap.fst ℝ ℝ Space
  | some i => (innerSL ℝ (e i)).comp (ContinuousLinearMap.snd ℝ ℝ Space)

/-- A differential is recovered from its values on the constant Cartesian directions. -/
theorem sum_smul_shiftedCartesianDual (e : OrthonormalBasis (Fin 3) ℝ Space)
    (L : ST →L[ℝ] ℝ) :
    ∑ l, L (shiftedInteriorCartesianDirection e l) • shiftedCartesianDual e l = L := by
  refine ContinuousLinearMap.ext fun q ↦ ?_
  have hq : q = q.1 • ((1 : ℝ), (0 : Space)) + ∑ i, ⟪e i, q.2⟫ • ((0 : ℝ), e i) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, e.sum_repr']
  conv_rhs => rw [hq]
  simp only [_root_.add_apply, _root_.sum_apply, _root_.smul_apply,
    Fintype.sum_option, shiftedCartesianDual, shiftedInteriorCartesianDirection,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_snd', innerSL_apply_apply, map_add, map_smul, map_sum, smul_eq_mul]
  rw [mul_comm]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- The shifted first jet entering the endpoint variation, as a function of
the value and the differential of the unknown. -/
@[expose] noncomputable def shiftedActualLowerFirst (γ : ℝ) (e : OrthonormalBasis (Fin 3) ℝ Space)
    (x : Space) (j : ℝ × (ST →L[ℝ] ℝ)) : SeedFirstJet 3 :=
  (j.2 (1, 0) - γ * j.1, fun i ↦ j.2 (0, interiorHyperbolicFrameMap x (e i)))

/-- The shift part of the second jet of the centered variation, as a function
of the value and the differential of the unknown. -/
@[expose] noncomputable def shiftedActualLowerSecond (γ : ℝ)
    (e : OrthonormalBasis (Fin 3) ℝ Space) (x : Space) (j : ℝ × (ST →L[ℝ] ℝ)) :
    SeedHessianJet 3 :=
  (0, fun i ↦ -γ * j.2 (0, interiorHyperbolicFrameMap x (e i)),
    -2 * γ * j.2 (1, 0) + γ ^ 2 * j.1)

theorem shiftedActualLowerFirst_linComb (γ : ℝ) (e : OrthonormalBasis (Fin 3) ℝ Space)
    (x : Space) (a b : ℝ) (j j' : ℝ × (ST →L[ℝ] ℝ)) :
    shiftedActualLowerFirst γ e x (a • j + b • j') =
      a • shiftedActualLowerFirst γ e x j + b • shiftedActualLowerFirst γ e x j' := by
  ext <;> simp [shiftedActualLowerFirst]
  ring

theorem shiftedActualLowerSecond_linComb (γ : ℝ) (e : OrthonormalBasis (Fin 3) ℝ Space)
    (x : Space) (a b : ℝ) (j j' : ℝ × (ST →L[ℝ] ℝ)) :
    shiftedActualLowerSecond γ e x (a • j + b • j') =
      a • shiftedActualLowerSecond γ e x j + b • shiftedActualLowerSecond γ e x j' := by
  ext <;> simp [shiftedActualLowerSecond] <;> ring

/-- The first and zeroth order part of the constant-direction flux identity (Theorem 3(i)),
evaluated on a value `j.1` and a differential `j.2`. -/
@[expose] noncomputable def shiftedActualLowerForm (α δ γ : ℝ)
    (e : OrthonormalBasis (Fin 3) ℝ Space) (G : ST → ℝ) (z : ST)
    (j : ℝ × (ST →L[ℝ] ℝ)) : ℝ :=
  -(∑ k, ∑ l, fderiv ℝ (shiftedInteriorCartesianFluxMatrix α e G k l) z
      (shiftedInteriorCartesianDirection e k) * j.2 (shiftedInteriorCartesianDirection e l)) -
    ∑ i : Fin 3, ∑ m : Fin 3, shiftedInteriorFluxMatrix α e G (some i) (some m) z *
      j.2 (0, interiorHyperbolicConnection z.2 (shiftedInteriorFluxDirection e (some i) z).2
        (shiftedInteriorFluxDirection e (some m) z).2) +
    acousticInteriorVariation α δ (acousticInteriorCartesianFirst e G z)
      (shiftedActualLowerFirst γ e z.2 j) (acousticInteriorCartesianSecond e G z)
      (shiftedActualLowerSecond γ e z.2 j)

private theorem sum_sum_linComb_shiftedActual {ι κ : Type*} [Fintype ι] [Fintype κ]
    (c X Y : ι → κ → ℝ) (a b : ℝ) :
    ∑ k, ∑ l, c k l * (a * X k l + b * Y k l) =
      a * ∑ k, ∑ l, c k l * X k l + b * ∑ k, ∑ l, c k l * Y k l := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem shiftedActualLowerForm_linComb (α δ γ : ℝ) (e : OrthonormalBasis (Fin 3) ℝ Space)
    (G : ST → ℝ) (z : ST) (a b : ℝ) (j j' : ℝ × (ST →L[ℝ] ℝ)) :
    shiftedActualLowerForm α δ γ e G z (a • j + b • j') =
      a * shiftedActualLowerForm α δ γ e G z j + b * shiftedActualLowerForm α δ γ e G z j' := by
  unfold shiftedActualLowerForm
  rw [shiftedActualLowerFirst_linComb, shiftedActualLowerSecond_linComb,
    acousticInteriorVariation_linComb]
  simp only [Prod.snd_add, Prod.smul_snd, _root_.add_apply, _root_.smul_apply, smul_eq_mul,
    sum_sum_linComb_shiftedActual]
  ring

/-- The lower-order part as a linear map on (value, differential). -/
@[expose] noncomputable def shiftedActualLowerMap (α δ γ : ℝ)
    (e : OrthonormalBasis (Fin 3) ℝ Space) (G : ST → ℝ) (z : ST) :
    (ℝ × (ST →L[ℝ] ℝ)) →ₗ[ℝ] ℝ where
  toFun := shiftedActualLowerForm α δ γ e G z
  map_add' j j' := by simpa using shiftedActualLowerForm_linComb α δ γ e G z 1 1 j j'
  map_smul' c j := by simpa using shiftedActualLowerForm_linComb α δ γ e G z c 0 j 0

/-- Zeroth order coefficient. -/
@[expose] noncomputable def shiftedActualZeroth (α δ γ : ℝ)
    (e : OrthonormalBasis (Fin 3) ℝ Space) (G : ST → ℝ) (z : ST) : ℝ :=
  shiftedActualLowerMap α δ γ e G z (1, 0)

/-- First order coefficient of the derivative in the Cartesian direction `l`. -/
@[expose] noncomputable def shiftedActualFirst (α δ γ : ℝ)
    (e : OrthonormalBasis (Fin 3) ℝ Space) (G : ST → ℝ) (z : ST) (l : Option (Fin 3)) : ℝ :=
  shiftedActualLowerMap α δ γ e G z (0, shiftedCartesianDual e l)

/-- The lower-order part is given by its coefficients. -/
theorem shiftedActualLowerForm_eq (α δ γ : ℝ) (e : OrthonormalBasis (Fin 3) ℝ Space)
    (G : ST → ℝ) (z : ST) (j : ℝ × (ST →L[ℝ] ℝ)) :
    shiftedActualLowerForm α δ γ e G z j = shiftedActualZeroth α δ γ e G z * j.1 +
      ∑ l, shiftedActualFirst α δ γ e G z l * j.2 (shiftedInteriorCartesianDirection e l) := by
  have hj : j = j.1 • ((1 : ℝ), (0 : ST →L[ℝ] ℝ)) +
      ∑ l, j.2 (shiftedInteriorCartesianDirection e l) • ((0 : ℝ), shiftedCartesianDual e l) := by
    refine Prod.ext ?_ ?_
    · simp [Prod.fst_sum]
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sum, smul_zero, zero_add]
      exact (sum_smul_shiftedCartesianDual e j.2).symm
  change shiftedActualLowerMap α δ γ e G z j = _
  conv_lhs => rw [hj]
  rw [map_add, map_smul, map_sum]
  simp only [map_smul, smul_eq_mul, shiftedActualZeroth, shiftedActualFirst]
  rw [mul_comm]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Energy-convention coefficient array at one point (Proposition 5.3): `none` is the value slot and
`some l` the Cartesian derivative slot; the first index is the trial slot, the second the test slot.
-/
@[expose] noncomputable def shiftedActualPointArray (α δ γ : ℝ)
    (e : OrthonormalBasis (Fin 3) ℝ Space) (G : ST → ℝ) (z : ST) :
    Option (Option (Fin 3)) → Option (Option (Fin 3)) → ℝ
  | none, none => shiftedActualZeroth α δ γ e G z
  | none, some _ => 0
  | some l, none => shiftedActualFirst α δ γ e G z l
  | some l, some k => -shiftedInteriorCartesianFluxMatrix α e G k l z

/-- Value and constant-direction derivatives of a function at a point. -/
@[expose] noncomputable def shiftedCartesianJet (e : OrthonormalBasis (Fin 3) ℝ Space)
    (u : ST → ℝ) (z : ST) : Option (Option (Fin 3)) → ℝ
  | none => u z
  | some l => fderiv ℝ u z (shiftedInteriorCartesianDirection e l)

/-- The constant-direction flux identity with the lower-order part collected. -/
theorem shiftedInteriorNormalizedOperator_eq_flux_add_lower {α δ γ ε : ℝ}
    (hα : α ≠ 0) (hε : ε ≠ 0) (e : OrthonormalBasis (Fin 3) ℝ Space)
    (G u : ST → ℝ) (y : Space) (hu : ContDiffAt ℝ 2 u (0, similarityToHyperboloid y))
    (hA : ∀ k l, DifferentiableAt ℝ (shiftedInteriorCartesianFluxMatrix α e G k l)
      (0, similarityToHyperboloid y)) :
    shiftedInteriorNormalizedOperator α δ γ ε e G u y =
      ∑ k, ∑ l, fderiv ℝ (fun q ↦ shiftedInteriorCartesianFluxMatrix α e G k l q *
          fderiv ℝ u q (shiftedInteriorCartesianDirection e l)) (0, similarityToHyperboloid y)
          (shiftedInteriorCartesianDirection e k) +
        shiftedActualLowerForm α δ γ e G (0, similarityToHyperboloid y)
          (u (0, similarityToHyperboloid y), fderiv ℝ u (0, similarityToHyperboloid y)) := by
  have h := shiftedInteriorNormalizedOperator_eq_cartesianFlux (δ := δ) (γ := γ) hα hε e G u y
    hu hA
  dsimp only at h
  rw [h]
  simp only [shiftedActualLowerForm, shiftedActualLowerFirst, shiftedActualLowerSecond,
    acousticInteriorCartesianFirst, Finset.sum_sub_distrib]
  ring

/-- **Pointwise weak identity of the shifted operator** (Theorem 3(i), with the energy convention of
Proposition 5.3). At a physical point the normalized operator times a test `w` is a divergence in
the constant Cartesian directions plus the coefficient array `shiftedActualPointArray` paired with
the jets of the unknown and the test. -/
theorem shiftedInteriorNormalizedOperator_mul_eq_divergence_add_array {α δ γ ε : ℝ}
    (hα : α ≠ 0) (hε : ε ≠ 0) (e : OrthonormalBasis (Fin 3) ℝ Space)
    (G u w : ST → ℝ) (y : Space) (hu : ContDiffAt ℝ 2 u (0, similarityToHyperboloid y))
    (hA : ∀ k l, DifferentiableAt ℝ (shiftedInteriorCartesianFluxMatrix α e G k l)
      (0, similarityToHyperboloid y))
    (hw : DifferentiableAt ℝ w (0, similarityToHyperboloid y)) :
    shiftedInteriorNormalizedOperator α δ γ ε e G u y * w (0, similarityToHyperboloid y) =
      ∑ k, ∑ l, fderiv ℝ (fun q ↦ shiftedInteriorCartesianFluxMatrix α e G k l q *
          fderiv ℝ u q (shiftedInteriorCartesianDirection e l) * w q)
          (0, similarityToHyperboloid y) (shiftedInteriorCartesianDirection e k) +
        ∑ i, ∑ j, shiftedActualPointArray α δ γ e G (0, similarityToHyperboloid y) i j *
          shiftedCartesianJet e u (0, similarityToHyperboloid y) i *
          shiftedCartesianJet e w (0, similarityToHyperboloid y) j := by
  set z : ST := (0, similarityToHyperboloid y)
  have hdu : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (hu.fderiv_right (m := 1) le_rfl).differentiableAt_one
  have hprod (k l : Option (Fin 3)) :
      fderiv ℝ (fun q ↦ shiftedInteriorCartesianFluxMatrix α e G k l q *
          fderiv ℝ u q (shiftedInteriorCartesianDirection e l) * w q) z
          (shiftedInteriorCartesianDirection e k) =
        fderiv ℝ (fun q ↦ shiftedInteriorCartesianFluxMatrix α e G k l q *
          fderiv ℝ u q (shiftedInteriorCartesianDirection e l)) z
          (shiftedInteriorCartesianDirection e k) * w z +
        shiftedInteriorCartesianFluxMatrix α e G k l z *
          fderiv ℝ u z (shiftedInteriorCartesianDirection e l) *
          fderiv ℝ w z (shiftedInteriorCartesianDirection e k) := by
    have hF : DifferentiableAt ℝ (fun q ↦ shiftedInteriorCartesianFluxMatrix α e G k l q *
        fderiv ℝ u q (shiftedInteriorCartesianDirection e l)) z :=
      (hA k l).mul (hdu.clm_apply (differentiableAt_const _))
    rw [fderiv_fun_mul hF hw]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
    ring
  rw [shiftedInteriorNormalizedOperator_eq_flux_add_lower hα hε e G u y hu hA,
    shiftedActualLowerForm_eq]
  simp only [hprod, Fintype.sum_option, Fin.sum_univ_three, shiftedActualPointArray,
    shiftedCartesianJet]
  ring

/-! ### The array of a base graph on the angle cover -/

/-- The actual coefficient array (Theorem 3(i)) at the point `p = (η, x)` of the real angle cover,
for the base graph `g` on the slow variables: the point array of the slow slice through the angle
`η`, at the hyperboloid point `x`. -/
@[expose] noncomputable def shiftedActualCoefficient (α δ γ : ℝ)
    (e : OrthonormalBasis (Fin 3) ℝ Space) (rate : ℝ × ℝ) (g : Chart → ℝ)
    (i j : Option (Option (Fin 3))) (p : Chart) : ℝ :=
  shiftedActualPointArray α δ γ e (graphTrialBallSlowSlice rate p.1 g) (0, p.2) i j

theorem graphTrialBallSlowSlice_add_angle {rate τ : ℝ × ℝ} {g : Chart → ℝ}
    (hg : ∀ q : Chart, g (q.1 + τ, q.2) = g q) (η : ℝ × ℝ) :
    graphTrialBallSlowSlice rate (η + τ) g = graphTrialBallSlowSlice rate η g := by
  funext z
  simp only [graphTrialBallSlowSlice, ← add_assoc]
  exact hg (z.1 • rate + η, z.2)

/-- Periodicity: an angle period of the base graph is a period of the array. -/
theorem shiftedActualCoefficient_add_angle (α δ γ : ℝ) (e : OrthonormalBasis (Fin 3) ℝ Space)
    {rate τ : ℝ × ℝ} {g : Chart → ℝ} (hg : ∀ q : Chart, g (q.1 + τ, q.2) = g q)
    (i j : Option (Option (Fin 3))) (p : Chart) :
    shiftedActualCoefficient α δ γ e rate g i j (p.1 + τ, p.2) =
      shiftedActualCoefficient α δ γ e rate g i j p := by
  simp only [shiftedActualCoefficient, graphTrialBallSlowSlice_add_angle hg]

/-- Lifts of functions on the torus product are invariant under integer angle shifts. -/
theorem periodicEnergyCover_add_int (F : OuterTorus × Space → ℝ) (m n : ℤ) (q : Chart) :
    (F ∘ periodicEnergyCover) (q.1 + ((m : ℝ), (n : ℝ)), q.2) = (F ∘ periodicEnergyCover) q := by
  have h (a : ℝ) (k : ℤ) : (((a + k : ℝ)) : UnitAddCircle) = a := by
    rw [AddCircle.coe_add,
      (AddCircle.coe_eq_zero_iff (p := (1 : ℝ)) (x := (k : ℝ))).mpr ⟨k, by simp⟩, add_zero]
  simp only [comp_apply, periodicEnergyCover, Prod.fst_add, Prod.snd_add, h]

/-- The array of a base graph lifted from the torus is periodic in both angles. -/
theorem shiftedActualCoefficient_add_int (α δ γ : ℝ) (e : OrthonormalBasis (Fin 3) ℝ Space)
    (rate : ℝ × ℝ) (F : OuterTorus × Space → ℝ) (m n : ℤ)
    (i j : Option (Option (Fin 3))) (p : Chart) :
    shiftedActualCoefficient α δ γ e rate (F ∘ periodicEnergyCover) i j
        (p.1 + ((m : ℝ), (n : ℝ)), p.2) =
      shiftedActualCoefficient α δ γ e rate (F ∘ periodicEnergyCover) i j p :=
  shiftedActualCoefficient_add_angle α δ γ e (periodicEnergyCover_add_int F m n) i j p

theorem contDiff_graphTrialBallSlowSlice {n : WithTop ℕ∞} {F : Chart → ℝ}
    (hF : ContDiff ℝ n F) (rate η : ℝ × ℝ) :
    ContDiff ℝ n (graphTrialBallSlowSlice rate η F) :=
  hF.comp (((contDiff_fst.smul contDiff_const).add contDiff_const).prodMk contDiff_snd)

/-- The energy jet slots of a smooth core field are the Cartesian jets of its slow slice. -/
theorem periodicEnergyJet_eq_shiftedCartesianJet (rate : ℝ × ℝ)
    (e : OrthonormalBasis (Fin 3) ℝ Space) {R : ℝ} (f : periodicDirichletCore R)
    (η : ℝ × ℝ) (x : Space) (i : Option (Option (Fin 3))) :
    periodicEnergyJet (shiftedPeriodicEnergyDirection rate e) f.val
        (periodicEnergyCover (η, x)) i =
      shiftedCartesianJet e (graphTrialBallSlowSlice rate η (f.val ∘ periodicEnergyCover))
        (0, x) i := by
  cases i with
  | none => simp [periodicEnergyJet, shiftedCartesianJet, graphTrialBallSlowSlice]
  | some l => exact periodicEnergyJet_eq_shiftedSlice_fderiv rate e f η x l

/-- **The weak equation of the actual array is the shifted equation** (Theorem 3(i); Proposition
5.3). For smooth core fields `f`, `w` at a physical point `x = similarityToHyperboloid y`, the
shifted operator on the slow slice of `f`, times `w`, is a divergence in the constant directions
plus the integrand of `periodicEnergyForm` with the actual array `shiftedActualCoefficient` in the
jet slots of `shiftedPeriodicEnergyDirection`. -/
theorem shiftedInteriorNormalizedOperator_mul_eq_periodicEnergyJet {α δ γ ε : ℝ}
    (hα : α ≠ 0) (hε : ε ≠ 0) (rate : ℝ × ℝ) (e : OrthonormalBasis (Fin 3) ℝ Space)
    (g : Chart → ℝ) {R : ℝ} (f w : periodicDirichletCore R) (η : ℝ × ℝ) (y : Space)
    (hg : ContDiffAt ℝ 2 (graphTrialBallSlowSlice rate η g) (0, similarityToHyperboloid y))
    (hW : seedSpacelike (acousticInteriorCartesianFirst e (graphTrialBallSlowSlice rate η g)
      (0, similarityToHyperboloid y)) ≠ 0)
    (hw : seedSlope (acousticInteriorCartesianFirst e (graphTrialBallSlowSlice rate η g)
      (0, similarityToHyperboloid y)) ≠ 0) :
    shiftedInteriorNormalizedOperator α δ γ ε e (graphTrialBallSlowSlice rate η g)
        (graphTrialBallSlowSlice rate η (f.val ∘ periodicEnergyCover)) y *
        w.val (periodicEnergyCover (η, similarityToHyperboloid y)) =
      ∑ k, ∑ l, fderiv ℝ (fun q ↦
          shiftedInteriorCartesianFluxMatrix α e (graphTrialBallSlowSlice rate η g) k l q *
          fderiv ℝ (graphTrialBallSlowSlice rate η (f.val ∘ periodicEnergyCover)) q
            (shiftedInteriorCartesianDirection e l) *
          graphTrialBallSlowSlice rate η (w.val ∘ periodicEnergyCover) q)
          (0, similarityToHyperboloid y) (shiftedInteriorCartesianDirection e k) +
        ∑ i, ∑ j, shiftedActualCoefficient α δ γ e rate g i j (η, similarityToHyperboloid y) *
          periodicEnergyJet (shiftedPeriodicEnergyDirection rate e) f.val
            (periodicEnergyCover (η, similarityToHyperboloid y)) i *
          periodicEnergyJet (shiftedPeriodicEnergyDirection rate e) w.val
            (periodicEnergyCover (η, similarityToHyperboloid y)) j := by
  have hf2 : ContDiffAt ℝ 2 (graphTrialBallSlowSlice rate η (f.val ∘ periodicEnergyCover))
      (0, similarityToHyperboloid y) :=
    ((contDiff_graphTrialBallSlowSlice f.property.1 rate η).of_le (by simp)).contDiffAt
  have hw1 : DifferentiableAt ℝ (graphTrialBallSlowSlice rate η (w.val ∘ periodicEnergyCover))
      (0, similarityToHyperboloid y) :=
    (contDiff_graphTrialBallSlowSlice w.property.1 rate η).differentiable (by simp) _
  have hval : w.val (periodicEnergyCover (η, similarityToHyperboloid y)) =
      graphTrialBallSlowSlice rate η (w.val ∘ periodicEnergyCover)
        (0, similarityToHyperboloid y) := by
    simp [graphTrialBallSlowSlice]
  rw [hval, shiftedInteriorNormalizedOperator_mul_eq_divergence_add_array hα hε e _ _ _ y hf2
    (fun k l ↦ differentiableAt_shiftedInteriorCartesianFluxMatrix α e hg hW hw k l) hw1]
  simp only [periodicEnergyJet_eq_shiftedCartesianJet]
  rfl

/-- The source normalization (Theorem 3(i)): where the shifted interior equation holds with source
`b` and weight `shiftedInteriorSourceWeight`, the weighted source times the test is the divergence
plus the actual array paired with the jet slots. -/
theorem shiftedInteriorSource_mul_eq_periodicEnergyJet {α δ γ ε : ℝ}
    (hα : α ≠ 0) (hε : ε ≠ 0) (rate : ℝ × ℝ) (e : OrthonormalBasis (Fin 3) ℝ Space)
    (g : Chart → ℝ) {R : ℝ} (f w : periodicDirichletCore R) (η : ℝ × ℝ) (y : Space) (b : ℝ)
    (hg : ContDiffAt ℝ 2 (graphTrialBallSlowSlice rate η g) (0, similarityToHyperboloid y))
    (hW : seedSpacelike (acousticInteriorCartesianFirst e (graphTrialBallSlowSlice rate η g)
      (0, similarityToHyperboloid y)) ≠ 0)
    (hw : seedSlope (acousticInteriorCartesianFirst e (graphTrialBallSlowSlice rate η g)
      (0, similarityToHyperboloid y)) ≠ 0)
    (heq : shiftedInteriorNormalizedOperator α δ γ ε e (graphTrialBallSlowSlice rate η g)
        (graphTrialBallSlowSlice rate η (f.val ∘ periodicEnergyCover)) y =
      shiftedInteriorSourceWeight e (graphTrialBallSlowSlice rate η g) y * b) :
    shiftedInteriorSourceWeight e (graphTrialBallSlowSlice rate η g) y * b *
        w.val (periodicEnergyCover (η, similarityToHyperboloid y)) =
      ∑ k, ∑ l, fderiv ℝ (fun q ↦
          shiftedInteriorCartesianFluxMatrix α e (graphTrialBallSlowSlice rate η g) k l q *
          fderiv ℝ (graphTrialBallSlowSlice rate η (f.val ∘ periodicEnergyCover)) q
            (shiftedInteriorCartesianDirection e l) *
          graphTrialBallSlowSlice rate η (w.val ∘ periodicEnergyCover) q)
          (0, similarityToHyperboloid y) (shiftedInteriorCartesianDirection e k) +
        ∑ i, ∑ j, shiftedActualCoefficient α δ γ e rate g i j (η, similarityToHyperboloid y) *
          periodicEnergyJet (shiftedPeriodicEnergyDirection rate e) f.val
            (periodicEnergyCover (η, similarityToHyperboloid y)) i *
          periodicEnergyJet (shiftedPeriodicEnergyDirection rate e) w.val
            (periodicEnergyCover (η, similarityToHyperboloid y)) j := by
  rw [← heq]
  exact shiftedInteriorNormalizedOperator_mul_eq_periodicEnergyJet hα hε rate e g f w η y
    hg hW hw

/-! ### Extension to the auxiliary ball -/

/-- Extension of the actual array to the auxiliary ball: a spatial cutoff `χ`
(equal to one on the physical region) blends it with a reference array `A₀`
used near the Dirichlet end. -/
@[expose] noncomputable def shiftedActualExtendedCoefficient (χ : Space → ℝ)
    (A₀ : Option (Option (Fin 3)) → Option (Option (Fin 3)) → Chart → ℝ) (α δ γ : ℝ)
    (e : OrthonormalBasis (Fin 3) ℝ Space) (rate : ℝ × ℝ) (g : Chart → ℝ)
    (i j : Option (Option (Fin 3))) (p : Chart) : ℝ :=
  χ p.2 * shiftedActualCoefficient α δ γ e rate g i j p + (1 - χ p.2) * A₀ i j p

/-- Where the cutoff is one the extension is the actual array. -/
theorem shiftedActualExtendedCoefficient_of_cutoff_eq_one {χ : Space → ℝ}
    (A₀ : Option (Option (Fin 3)) → Option (Option (Fin 3)) → Chart → ℝ) (α δ γ : ℝ)
    (e : OrthonormalBasis (Fin 3) ℝ Space) (rate : ℝ × ℝ) (g : Chart → ℝ)
    (i j : Option (Option (Fin 3))) {p : Chart} (hχ : χ p.2 = 1) :
    shiftedActualExtendedCoefficient χ A₀ α δ γ e rate g i j p =
      shiftedActualCoefficient α δ γ e rate g i j p := by
  simp [shiftedActualExtendedCoefficient, hχ]

/-- Where the cutoff vanishes the extension is the reference array. -/
theorem shiftedActualExtendedCoefficient_of_cutoff_eq_zero {χ : Space → ℝ}
    (A₀ : Option (Option (Fin 3)) → Option (Option (Fin 3)) → Chart → ℝ) (α δ γ : ℝ)
    (e : OrthonormalBasis (Fin 3) ℝ Space) (rate : ℝ × ℝ) (g : Chart → ℝ)
    (i j : Option (Option (Fin 3))) {p : Chart} (hχ : χ p.2 = 0) :
    shiftedActualExtendedCoefficient χ A₀ α δ γ e rate g i j p = A₀ i j p := by
  simp [shiftedActualExtendedCoefficient, hχ]

/-- The extension keeps the angle periods common to the base graph and the reference. -/
theorem shiftedActualExtendedCoefficient_add_angle (χ : Space → ℝ)
    {A₀ : Option (Option (Fin 3)) → Option (Option (Fin 3)) → Chart → ℝ} (α δ γ : ℝ)
    (e : OrthonormalBasis (Fin 3) ℝ Space) {rate τ : ℝ × ℝ} {g : Chart → ℝ}
    (hg : ∀ q : Chart, g (q.1 + τ, q.2) = g q)
    (hA₀ : ∀ i j (q : Chart), A₀ i j (q.1 + τ, q.2) = A₀ i j q)
    (i j : Option (Option (Fin 3))) (p : Chart) :
    shiftedActualExtendedCoefficient χ A₀ α δ γ e rate g i j (p.1 + τ, p.2) =
      shiftedActualExtendedCoefficient χ A₀ α δ γ e rate g i j p := by
  simp only [shiftedActualExtendedCoefficient, shiftedActualCoefficient_add_angle α δ γ e hg,
    hA₀]

end NLW
