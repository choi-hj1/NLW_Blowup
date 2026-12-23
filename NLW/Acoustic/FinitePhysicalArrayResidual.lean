module

public import NLW.Acoustic.FinitePhysicalResidual
import NLW.Acoustic.FinitePhysicalConstraint
import all NLW.Acoustic.FiniteNonlinearGalerkin

public section

open scoped BigOperators Matrix

namespace NLW

local notation "Vec" => Fin 6 → ℝ

private theorem finiteAcousticArray_weight_ne_zero
    {ε : ℝ} (hε : ε ≠ 0) (i : Fin 4) :
    finiteGraphWeight ε i ≠ 0 := by
  by_cases hi : i = 0
  · simpa only [finiteGraphWeight, hi, ite_true] using pow_ne_zero 2 hε
  · simpa only [finiteGraphWeight, hi, ite_false] using (one_ne_zero : (1 : ℝ) ≠ 0)

theorem finiteAcousticArray_weighted_rows
    {ε : ℝ} (hε : ε ≠ 0) (η : ℝ) (x : Vec) :
    let q : Fin 4 → ℝ := fun i => (finiteGraphWeight ε i)⁻¹ * x i.succ.succ
    let u := x 1 - η * q 0
    x = Fin.cases (x 0) (Fin.cases (u + η * q 0) (finiteGraphJ ε *ᵥ q)) := by
  intro q u
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro j
    refine Fin.cases ?_ ?_ j
    · simp only [Fin.cases_succ, Fin.cases_zero]
      change x 1 = x 1 - η * q 0 + η * q 0
      rw [sub_add_cancel]
    · intro k
      simp only [Fin.cases_succ, finite_graph_j_mulVec]
      change x k.succ.succ =
        finiteGraphWeight ε k * ((finiteGraphWeight ε k)⁻¹ * x k.succ.succ)
      rw [← mul_assoc, mul_inv_cancel₀ (finiteAcousticArray_weight_ne_zero hε k), one_mul]

theorem finiteAcousticPhysicalPoint_array_residual
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ : ℝ) (p : FiniteAcousticPoint) (y : UnitSphere)
    (V : Vec) (W : Fin 4 → Vec)
    (hd : p.speed ≠ 0) (hUndo : p.undoShift = 1)
    {μ : ℝ} (hμ : 0 < μ)
    (hmass : let C := finiteAcousticPhysicalPointCoefficients mode ε α ℓ δ 0 p y
      ∀ w : Vec, μ * (∑ i, w i ^ 2) ≤ w ⬝ᵥ (Matrix.of C.1 *ᵥ w))
    (hsys : let C := finiteAcousticPhysicalPointCoefficients mode ε α ℓ δ 0 p y
      Matrix.of C.1 *ᵥ V + (∑ j, Matrix.of (C.2.1 j) *ᵥ W j) =
        Matrix.of C.2.2.1 *ᵥ p.2 + C.2.2.2)
    (hN : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      acousticOuterNumerator α ℓ p.height
        (AffineMap.lineMap p.prevFirst (finiteAcousticPointJet mode ε 0 p) s) ≠ 0)
    (hw : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      acousticOuterSlope α
        (AffineMap.lineMap p.prevFirst (finiteAcousticPointJet mode ε 0 p) s) ≠ 0) :
    let η := mode.eta ε
    let q : Fin 4 → ℝ := fun i => (finiteGraphWeight ε i)⁻¹ * p.2 i.succ.succ
    let u := p.2 1 - η * q 0
    let pt : Fin 4 → ℝ := fun i => (finiteGraphWeight ε i)⁻¹ * V i.succ.succ
    let ut := V 1 - η * pt 0
    let P : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.of fun i j => (finiteGraphWeight ε j)⁻¹ * W i j.succ.succ
    let Yu : Fin 4 → ℝ := fun i => W i 1 - η * P i 0
    let b := mode.b ε p.speed
    let S := acousticOuterSignedFrame mode ε p.speed p.shear (ε⁻¹ • Matrix.of p.frame)
    let v := finitePhysicalJetV b u q
    let J := finitePhysicalJetH b p.weightTime p.weightGrad u ut Yu P
    let K := S * J * Sᵀ + Matrix.of fun i j => p.connection i j ⬝ᵥ v
    ∀ (hP : ∀ i, P i 0 = P 0 i)
      (hn : ∀ j : Fin 3,
        ∑ i : Fin 3, shiftedRotationKernel (y : Space) i * P i.succ j.succ = 0)
      (hK : K.IsSymm),
      acousticOuterResidual α ℓ p.height δ (finiteAcousticPointJet mode ε 0 p)
        (p.prevSecond + mode.potentialVariationScale ε •
          ![2 * K 0 0, 2 * K 1 0, K 1 1, K 0 2, K 0 3, K 1 2, K 1 3,
            K 2 2, K 2 3, K 3 3]) = 0 := by
  intro η q u pt ut P Yu b S v J K hP hn hK
  have hU : p.2 = Fin.cases (p.2 0)
      (Fin.cases (u + η * q 0) (finiteGraphJ ε *ᵥ q)) :=
    finiteAcousticArray_weighted_rows hε η p.2
  have hV : V = Fin.cases (V 0)
      (Fin.cases (ut + η * pt 0) (finiteGraphJ ε *ᵥ pt)) :=
    finiteAcousticArray_weighted_rows hε η V
  have hW : W = fun k => Fin.cases (W k 0)
      (Fin.cases (Yu k + η * P k 0) (finiteGraphJ ε *ᵥ P k)) := by
    funext k
    exact finiteAcousticArray_weighted_rows hε η (W k)
  have hu :
      finiteGraphOrdinaryVelocity ε η (p.2 1) (fun i => p.2 i.succ.succ) = u := by
    simp only [finiteGraphOrdinaryVelocity, u, q, mul_assoc]
  have hrows := finiteAcousticPhysicalPoint_unweighted_kinematic_rows
    mode hε α ℓ δ 0 p y V W hμ hmass hsys
  have hpt : ∀ i, pt i = b * Yu i + p.weightGrad i * u := by
    intro i
    have hi := hrows.2 i
    change pt i =
      b * Yu i + p.weightGrad i *
        finiteGraphOrdinaryVelocity ε η (p.2 1) (fun j => p.2 j.succ.succ) -
        η * b * (P 0 i - P i 0) at hi
    rw [hu, hP i, sub_self, mul_zero, sub_zero] at hi
    exact hi
  exact finiteAcousticPhysicalPoint_residual mode hε α ℓ δ p y
    (p.2 0) u ut (V 0) q pt Yu (fun k => W k 0) P V W
    hd hUndo hU hV hW hP hpt hn hsys hN hw hK

end NLW
