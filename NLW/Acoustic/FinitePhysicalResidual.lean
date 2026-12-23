module

public import NLW.Acoustic.FinitePhysicalVelocity
public import NLW.Acoustic.FinitePhysicalJet
public import NLW.Acoustic.FiniteNonlinearPatch
import all NLW.Acoustic.FiniteNonlinearPatch
import all NLW.Acoustic.FiniteNonlinearGalerkin

public section

open scoped BigOperators Matrix

namespace NLW

local notation "Vec" => Fin 6 → ℝ

private theorem physicalResidual_shiftFirst_zero (h : ℝ) (v : AcousticOuterFirstJet) :
    acousticOuterShiftFirst 0 h v = v := by
  rcases v with ⟨a, b, c, d⟩
  simp [acousticOuterShiftFirst]

private theorem physicalResidual_shiftV_zero (h : ℝ) (v : Fin 5 → ℝ) :
    finitePhysicalJetShiftV 0 h v = v := by
  funext i
  simp [finitePhysicalJetShiftV]

private theorem physicalResidual_shiftH_zero (h : ℝ) (v : Fin 5 → ℝ)
    (H : Matrix (Fin 5) (Fin 5) ℝ) :
    finitePhysicalJetShiftH 0 h v H = H := by
  ext i j
  simp [finitePhysicalJetShiftH, pow_two]

private theorem physicalResidual_first_match
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (p : FiniteAcousticPoint) (h u : ℝ) (q : Fin 4 → ℝ)
    (hUndo : p.undoShift = 1)
    (hU : p.2 = Fin.cases h
      (Fin.cases (u + mode.eta ε * q 0) (finiteGraphJ ε *ᵥ q))) :
    let S := acousticOuterSignedFrame mode ε p.speed p.shear (ε⁻¹ • Matrix.of p.frame)
    let w := S *ᵥ finitePhysicalJetV (mode.b ε p.speed) u q
    finiteAcousticPointJet mode ε 0 p - p.prevFirst =
      mode.potentialVariationScale ε • ((2 * w 0, w 1, w 2, w 3) : AcousticOuterFirstJet) := by
  let r : Fin 4 → ℝ := fun i => p.2 i.succ.succ
  have hclock : p.2 1 = u + mode.eta ε * q 0 := by
    have hc : p.2 ((0 : Fin 5).succ) = u + mode.eta ε * q 0 := by
      simpa only [Fin.cases_succ, Fin.cases_zero] using!
        congrFun hU ((0 : Fin 5).succ)
    rw [show (0 : Fin 5).succ = (1 : Fin 6) from rfl] at hc
    exact hc
  have hr : r = fun i => finiteGraphWeight ε i * q i := by
    funext i
    simpa only [r, Fin.cases_succ, finite_graph_j_mulVec] using
      congrFun hU i.succ.succ
  have hu : finiteGraphOrdinaryVelocity ε (mode.eta ε) (p.2 1) r = u := by
    rw [hclock, hr]
    exact finite_graph_ordinary_velocity_eq q hε
  have hq : (fun i => (finiteGraphWeight ε i)⁻¹ * r i) = q := by
    funext i
    have hi : finiteGraphWeight ε i ≠ 0 := by
      by_cases hz : i = 0
      · simpa only [finiteGraphWeight, hz, ite_true] using pow_ne_zero 2 hε
      · simpa only [finiteGraphWeight, hz, ite_false] using (one_ne_zero : (1 : ℝ) ≠ 0)
    rw [hr]
    change (finiteGraphWeight ε i)⁻¹ * (finiteGraphWeight ε i * q i) = q i
    rw [← mul_assoc, inv_mul_cancel₀ hi, one_mul]
  let b := mode.b ε p.speed
  let S := acousticOuterSignedFrame mode ε p.speed p.shear (ε⁻¹ • Matrix.of p.frame)
  let v : Fin 5 → ℝ := Fin.cases
    (b * finiteGraphOrdinaryVelocity ε (mode.eta ε) (p.2 1) r)
    (fun i => (finiteGraphWeight ε i)⁻¹ * r i)
  let a := S *ᵥ v
  let w := S *ᵥ finitePhysicalJetV b u q
  have hv : v = finitePhysicalJetV b u q := by
    unfold v finitePhysicalJetV b
    rw [hu, hq] <;> rfl
  have ha : a = w := congrArg (fun x : Fin 5 → ℝ => S *ᵥ x) hv
  change p.prevFirst + (mode.potentialVariationScale ε * p.undoShift) •
      acousticOuterShiftFirst 0 (p.2 0) (2 * a 0, a 1, a 2, a 3) - p.prevFirst =
    mode.potentialVariationScale ε • ((2 * w 0, w 1, w 2, w 3) : AcousticOuterFirstJet)
  simp only [ha, hUndo, mul_one, physicalResidual_shiftFirst_zero, add_sub_cancel_left]

/-- The completed point system implies the scalar residual at the compatible
physical jet, without conjugation. -/
theorem finiteAcousticPhysicalPoint_residual
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ : ℝ) (p : FiniteAcousticPoint) (y : UnitSphere)
    (h u ut ht : ℝ) (q pt Yu hy : Fin 4 → ℝ)
    (P : Matrix (Fin 4) (Fin 4) ℝ) (V : Vec) (W : Fin 4 → Vec)
    (hd : p.speed ≠ 0) (hUndo : p.undoShift = 1)
    (hU : p.2 = Fin.cases h
      (Fin.cases (u + mode.eta ε * q 0) (finiteGraphJ ε *ᵥ q)))
    (hV : V = Fin.cases ht
      (Fin.cases (ut + mode.eta ε * pt 0) (finiteGraphJ ε *ᵥ pt)))
    (hW : W = fun k => Fin.cases (hy k)
      (Fin.cases (Yu k + mode.eta ε * P k 0) (finiteGraphJ ε *ᵥ P k)))
    (hP : ∀ i, P i 0 = P 0 i)
    (hpt : ∀ i, pt i = mode.b ε p.speed * Yu i + p.weightGrad i * u)
    (hn : ∀ j : Fin 3,
      ∑ i : Fin 3, shiftedRotationKernel (y : Space) i * P i.succ j.succ = 0)
    (hsys : let C := finiteAcousticPhysicalPointCoefficients mode ε α ℓ δ 0 p y
      Matrix.of C.1 *ᵥ V + (∑ j, Matrix.of (C.2.1 j) *ᵥ W j) =
        Matrix.of C.2.2.1 *ᵥ p.2 + C.2.2.2)
    (hN : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      acousticOuterNumerator α ℓ p.height
        (AffineMap.lineMap p.prevFirst (finiteAcousticPointJet mode ε 0 p) s) ≠ 0)
    (hw : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      acousticOuterSlope α
        (AffineMap.lineMap p.prevFirst (finiteAcousticPointJet mode ε 0 p) s) ≠ 0)
    (hK :
      let b := mode.b ε p.speed
      let S := acousticOuterSignedFrame mode ε p.speed p.shear (ε⁻¹ • Matrix.of p.frame)
      let v := finitePhysicalJetV b u q
      let J := finitePhysicalJetH b p.weightTime p.weightGrad u ut Yu P
      let K := S * J * Sᵀ + Matrix.of fun i j => p.connection i j ⬝ᵥ v
      K.IsSymm) :
    let b := mode.b ε p.speed
    let S := acousticOuterSignedFrame mode ε p.speed p.shear (ε⁻¹ • Matrix.of p.frame)
    let v := finitePhysicalJetV b u q
    let J := finitePhysicalJetH b p.weightTime p.weightGrad u ut Yu P
    let K := S * J * Sᵀ + Matrix.of fun i j => p.connection i j ⬝ᵥ v
    acousticOuterResidual α ℓ p.height δ (finiteAcousticPointJet mode ε 0 p)
      (p.prevSecond + mode.potentialVariationScale ε •
        ![2 * K 0 0, 2 * K 1 0, K 1 1, K 0 2, K 0 3, K 1 2, K 1 3,
          K 2 2, K 2 3, K 3 3]) = 0 := by
  let b := mode.b ε p.speed
  let η := mode.eta ε
  let jet := finiteAcousticPointJet mode ε 0 p
  let X : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of p.frame
  let n := shiftedRotationKernel (y : Space)
  let G := acousticOuterPhysicalSignedPrincipal mode ε p.speed α ℓ p.height jet p.shear X
  let Q := acousticOuterSignedSecantLower mode ε p.speed α ℓ p.height δ 0 jet
    p.prevFirst p.prevSecond p.shear p.weightGrad p.weightTime (ε⁻¹ • X) p.connection
  let N := finiteGraphModifiedMatrix ε η G.1 b G.2.1 (finiteGraphComplete n G.2.2)
  let F := acousticOuterSignedComparisonSource mode ε p.speed
    (acousticOuterResidual α ℓ p.height δ p.prevFirst p.prevSecond)
  have hb : b ≠ 0 := finite_graph_normalization_b_ne_zero mode hε hd
  have ofMat (B : Matrix (Fin 6) (Fin 6) ℝ) :
      Matrix.of (B : Fin 6 → Fin 6 → ℝ) = B := by
    ext i j
    exact Matrix.of_apply _ _ _
  have harray :
      finiteGraphPotentialMass G.1 N *ᵥ V +
          (∑ k, finiteGraphPotentialPrincipal ε η G.1 b G.2.1 N k *ᵥ W k) =
        finiteGraphLowerMatrix ε η G.1 b Q.1 Q.2.2 Q.2.1 p.weightGrad N *ᵥ p.2 +
          Fin.cases 0 (Fin.cases F fun _ => 0) := by
    simpa only [finiteAcousticPhysicalPointCoefficients, acousticOuterCompletedMass,
      acousticOuterCompletedFlux, finiteGraphOverlapMass, finiteGraphOverlapFlux,
      acousticOuterCompletedSecantLower, acousticOuterCompletedLowerMatrix,
      acousticOuterSignedComparisonForcing, ofMat] using! hsys
  have hvel :
      G.1 * ut + G.2.1 ⬝ᵥ Yu - b * finiteGraphContract G.2.2 P +
        Q.1 * u + Q.2.1 ⬝ᵥ q + Q.2.2 * h = F :=
    finite_graph_velocity_eq_of_array (ε := ε) (η := η) (A := G.1)
      (T := G.2.1) (M := G.2.2) (c := Q.1) (e := Q.2.1) (z := Q.2.2)
      (p := q) (h := h) (ut := ut) (f := F) hε hb hP hpt n hn ht hy (by
        rw [hU, hV, hW] at harray
        exact harray)
  have hfirst := physicalResidual_first_match mode hε p h u q hUndo hU
  have hcriterion := acoustic_outer_graph_finite_physical_secant_residual_iff
    mode hε hd α ℓ p.height δ 0 p.weightTime jet p.prevFirst p.prevSecond
    p.shear p.weightGrad X p.connection h u ut Yu q P hb hN hw
  have hiff := hcriterion
    (by simpa only [mul_zero, physicalResidual_shiftV_zero] using hfirst)
    (by simpa only [mul_zero, physicalResidual_shiftV_zero, physicalResidual_shiftH_zero]
      using hK)
  have hzero := hiff.mp hvel
  simpa only [mul_zero, physicalResidual_shiftV_zero, physicalResidual_shiftH_zero] using hzero

end NLW
