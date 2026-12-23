module

public import NLW.Acoustic.BaseFamilyOuterLeadingFrame
import all NLW.Acoustic.BaseFamilyOuterLeadingFrame
import all NLW.Acoustic.FiniteNonlinearGalerkin
import all NLW.Acoustic.ShiftedOuterSystemRealization
import Mathlib.Tactic.FinCases

/-! # The outgoing matrices as functions of all parameters

Section 6.2, (6.9). The mass, the fluxes, the reaction and the forcing of the finite outgoing system
are polynomial in the principal tensor, the averaged differential of the residual, the coordinates,
`ε⁻¹` and the reciprocal of the height speed.
-/

public section

noncomputable section

open Set
open scoped ContDiff BigOperators Matrix Topology

namespace NLW

local notation "Z" => FiniteAcousticPoint × (ℝ × ℝ × ℝ × ℝ × ℝ)
local notation "PJ" => polynomial_jets
local notation "First" => AcousticOuterFirstJet

variable {U S : Set Z} {B : Z → ℝ}

/-- The graph matrices are polynomial in the tensor, the averaged differential
and the coordinates, with `ε⁻¹` and the reciprocal speed. -/
private theorem PointFrame.coefficients (h : PointFrame U S B)
    (htensor : ∀ i j, PJ U S B (fun z =>
      acousticOuterPhysicalTensor z.2.2.1 z.2.2.2.1 z.1.height (pointJet z) i j))
    (hsecant : PJ U S B (fun z => acousticOuterFirstSecant z.2.2.1 z.2.2.2.1 z.1.height
      z.2.2.2.2.1 (pointJet z) z.1.prevFirst z.1.prevSecond))
    (hforcing : PJ U S B (fun z => acousticOuterResidual z.2.2.1 z.2.2.2.1 z.1.height
      z.2.2.2.2.1 z.1.prevFirst z.1.prevSecond)) :
    PJ U S B (fun z => finiteAcousticPointCoefficients .outgoing z.2.1 z.2.2.1 z.2.2.2.1
      z.2.2.2.2.1 z.2.2.2.2.2 z.1) := by
  let C (z : Z) := acousticOuterSignedTensor .outgoing z.2.1 z.1.speed z.2.2.1 z.2.2.2.1
    z.1.height (pointJet z) z.1.shear (z.2.1⁻¹ • Matrix.of z.1.frame)
  let D (z : Z) := acousticOuterSignedSecantFirst .outgoing z.2.1 z.1.speed z.2.2.1 z.2.2.2.1
    z.1.height z.2.2.2.2.1 (pointJet z) z.1.prevFirst z.1.prevSecond z.1.shear
    (z.2.1⁻¹ • Matrix.of z.1.frame) z.1.connection
  let b (z : Z) := FiniteGraphNormalization.outgoing.b z.2.1 z.1.speed
  let η (z : Z) := FiniteGraphNormalization.outgoing.eta z.2.1
  let A (z : Z) := b z * C z 0 0
  let T (z : Z) (i : Fin 4) := b z * (C z 0 i.succ + C z i.succ 0)
  let M₀ (z : Z) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => -C z i.succ j.succ / b z
  let M (z : Z) := finiteGraphComplete (shiftedRotationKernel z.1.sphere) (M₀ z)
  let N (z : Z) := finiteGraphModifiedMatrix z.2.1 (η z) (A z) (b z) (T z) (M z)
  let Q (z : Z) := acousticOuterGraphLower (b z) z.1.weightTime z.1.weightGrad (C z) (D z) 0
    (z.2.1 * z.2.2.2.2.2)
  have c0 (c : ℝ) : PJ U S B (fun _ => c) := polynomial_jets.const c
  have hscale : PJ U S B (fun z => FiniteGraphNormalization.outgoing.signedResidualScale z.2.1
      z.1.speed) := (h.mul h.speed h.eps).neg
  have hc (i j : Fin 5) : PJ U S B (fun z => C z i j) := by
    change PJ U S B (fun z => FiniteGraphNormalization.outgoing.signedResidualScale z.2.1
      z.1.speed * acousticOuterSectionTensor (acousticOuterPhysicalTensor z.2.2.1 z.2.2.2.1
        z.1.height (pointJet z)) (acousticTrialPointFrame .outgoing z.2.1 z.1) i j)
    apply h.mul hscale
    simp only [acousticOuterSectionTensor, Matrix.mul_apply, Matrix.transpose_apply]
    exact h.sum fun k => h.mul (h.sum fun l => h.mul (h.frameEntry l i) (htensor l k))
      (h.frameEntry k j)
  have hs (i : Fin 5) : PJ U S B (fun z => D z i) := by
    let sec (z : Z) := acousticOuterFirstSecant z.2.2.1 z.2.2.2.1 z.1.height z.2.2.2.2.1
      (pointJet z) z.1.prevFirst z.1.prevSecond
    have hv (v : First) : PJ U S B (fun z => sec z v) :=
      hsecant.clm_comp (ContinuousLinearMap.apply ℝ ℝ v) h.isOpen h.subset h.one_le
    have he (j : Fin 4) : PJ U S B (fun z => ![sec z (2, 0, 0, 0), sec z (0, 1, 0, 0),
        sec z (0, 0, 1, 0), sec z (0, 0, 0, 1)] j) := by
      fin_cases j <;> exact hv _
    change PJ U S B (fun z => FiniteGraphNormalization.outgoing.signedResidualScale z.2.1
      z.1.speed * acousticOuterSectionFirst (acousticOuterPhysicalTensor z.2.2.1 z.2.2.2.1
        z.1.height (pointJet z)) (fun j => ![sec z (2, 0, 0, 0), sec z (0, 1, 0, 0),
          sec z (0, 0, 1, 0), sec z (0, 0, 0, 1)] j)
        (acousticTrialPointFrame .outgoing z.2.1 z.1) z.1.connection i)
    apply h.mul hscale
    unfold acousticOuterSectionFirst
    exact h.add (h.sum fun j => h.mul (he j) (h.frameEntry j i))
      (h.sum fun j => h.sum fun l => h.mul (htensor j l) (h.connection j l i))
  have hb : PJ U S B b := h.b
  have hbi : PJ U S B (fun z => (b z)⁻¹) := h.bInv
  have hη : PJ U S B η := h.eta
  have hA : PJ U S B A := h.mul hb (hc 0 0)
  have hT (i : Fin 4) : PJ U S B (fun z => T z i) :=
    h.mul hb (h.add (hc 0 i.succ) (hc i.succ 0))
  have hker (i : Fin 4) : PJ U S B
      (fun z => finiteGraphKernel (shiftedRotationKernel z.1.sphere) i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact c0 0
    · exact h.sphere (j + 2)
  have hM (i j : Fin 4) : PJ U S B (fun z => M z i j) :=
    h.add (h.div (hc i.succ j.succ).neg hbi) (h.mul (hker i) (hker j))
  have hN (i j : Fin 4) : PJ U S B (fun z => N z i j) := by
    simp only [N, finite_graph_modified_matrix_apply, finiteGraphShiftedMatrix, Matrix.add_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
    refine h.mul (h.mul (h.weightInv i) (h.sub (h.add (hM i j) ?_) ?_)) (h.weightInv j)
    · exact h.mul (h.div (h.div hη hbi) (c0 (2 : ℝ)⁻¹))
        (h.add (h.mul (hT i) (c0 _)) (h.mul (c0 _) (hT j)))
    · exact h.mul (h.mul hA (h.pow hη 2)) (c0 _)
  have hrate : PJ U S B (fun z => z.2.1 * z.2.2.2.2.2) := h.mul h.eps h.shift
  have hQ₁ : PJ U S B (fun z => (Q z).1) :=
    h.add (h.add (h.mul (hc 0 0) h.weightTime)
      (h.sum fun j => h.mul (h.add (hc 0 j.succ) (hc j.succ 0)) (h.weightGrad j)))
      (h.mul hb (h.sub (hs 0) (h.mul hrate (h.add (hc 0 1) (hc 1 0)))))
  have hQ₂ (i : Fin 4) : PJ U S B (fun z => (Q z).2.1 i) :=
    h.sub (hs i.succ) (h.mul hrate (h.add (hc i.succ 1) (hc 1 i.succ)))
  have hQ₃ : PJ U S B (fun z => (Q z).2.2) :=
    h.add (h.sub (c0 0) (h.mul hrate (hs 1))) (h.mul (h.pow hrate 2) (hc 1 1))
  have hJ (i j : Fin 4) : PJ U S B (fun z => finiteGraphJ z.2.1 i j) := by
    by_cases hij : i = j
    · subst hij
      simpa only [finiteGraphJ, Matrix.diagonal_apply_eq] using h.weight i
    · simpa only [finiteGraphJ, Matrix.diagonal_apply_ne _ hij] using c0 0
  have hJi (i j : Fin 4) : PJ U S B (fun z => finiteGraphJInv z.2.1 i j) := by
    by_cases hij : i = j
    · subst hij
      simpa only [finiteGraphJInv, Matrix.diagonal_apply_eq] using h.weightInv i
    · simpa only [finiteGraphJInv, Matrix.diagonal_apply_ne _ hij] using c0 0
  let F (z : Z) := finiteAcousticPointCoefficients .outgoing z.2.1 z.2.2.1 z.2.2.2.1
    z.2.2.2.2.1 z.2.2.2.2.2 z.1
  have hmass (i j : Fin 6) : PJ U S B (fun z => (F z).1 i j) := by
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j
      · exact c0 1
      · exact c0 0
    · refine Fin.cases ?_ (fun j => ?_) j
      · exact c0 0
      · refine Fin.cases ?_ (fun i => ?_) i
        · refine Fin.cases ?_ (fun j => ?_) j
          · exact hA
          · exact c0 0
        · refine Fin.cases ?_ (fun j => ?_) j
          · exact c0 0
          · exact hN i j
  have hflux (k : Fin 4) (i j : Fin 6) : PJ U S B (fun z => (F z).2.1 k i j) := by
    refine Fin.cases ?_ (fun i => ?_) i
    · exact c0 0
    refine Fin.cases ?_ (fun j => ?_) j
    · exact c0 0
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j
      · exact h.sub (hT k) (h.mul (h.mul (h.mul hA hη) hb) (c0 (finiteGraphE0 k)))
      · change PJ U S B (fun z => -b z * (finiteGraphJ z.2.1 * N z) k j)
        simp only [Matrix.mul_apply]
        exact h.mul hb.neg (h.sum fun l => h.mul (hJ k l) (hN l j))
    · refine Fin.cases ?_ (fun j => ?_) j
      · change PJ U S B (fun z => -b z * (N z * finiteGraphJ z.2.1) i k)
        simp only [Matrix.mul_apply]
        exact h.mul hb.neg (h.sum fun l => h.mul (hN i l) (hJ l k))
      · change PJ U S B (fun z => if k = 0 then η z * b z * N z i j else 0)
        by_cases hk : k = 0
        · simpa only [hk, ite_true] using h.mul (h.mul hη hb) (hN i j)
        · simpa only [hk, ite_false] using c0 0
  have hlower (i j : Fin 6) : PJ U S B (fun z => (F z).2.2.1 i j) := by
    let c (z : Z) := finiteGraphModifiedC (η z) (A z) (Q z).1 (z.1.weightGrad 0)
    let g (z : Z) := finiteGraphSourceVector z.2.1 (η z) (c z) (Q z).2.1
    let n (z : Z) := N z *ᵥ (finiteGraphJ z.2.1 *ᵥ z.1.weightGrad)
    have hw : PJ U S B (fun z => η z * (finiteGraphWeight z.2.1 0)⁻¹) :=
      h.mul hη (h.weightInv 0)
    have hc' : PJ U S B c := h.sub hQ₁ (h.mul (h.mul hA hη) (h.weightGrad 0))
    have hg (i : Fin 4) : PJ U S B (fun z => g z i) := by
      simp only [g, finiteGraphSourceVector, Matrix.mulVec, dotProduct]
      exact h.sum fun l => h.mul (hJi i l)
        (h.sub (h.mul (h.mul hc' hη) (c0 (finiteGraphE0 l))) (hQ₂ l))
    have hn (i : Fin 4) : PJ U S B (fun z => n z i) := by
      simp only [n, Matrix.mulVec, dotProduct]
      exact h.sum fun l => h.mul (hN i l) (h.sum fun k => h.mul (hJ l k) (h.weightGrad k))
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases ?_ (fun j => ?_) j
      · exact c0 0
      · refine Fin.cases ?_ (fun j => ?_) j
        · exact hb
        · exact h.mul (h.mul hb.neg hw) (c0 (finiteGraphE0 j))
    · refine Fin.cases ?_ (fun i => ?_) i
      · refine Fin.cases ?_ (fun j => ?_) j
        · exact hQ₃.neg
        · refine Fin.cases ?_ (fun j => ?_) j
          · exact hc'.neg
          · exact hg j
      · refine Fin.cases ?_ (fun j => ?_) j
        · exact c0 0
        · refine Fin.cases ?_ (fun j => ?_) j
          · exact hn i
          · exact h.mul (h.mul (hn i).neg hw) (c0 (finiteGraphE0 j))
  have hforce (i : Fin 6) : PJ U S B (fun z => (F z).2.2.2 i) := by
    refine Fin.cases ?_ (fun i => ?_) i
    · exact c0 0
    · refine Fin.cases ?_ (fun j => ?_) i
      · exact h.mul h.speed.neg hforcing
      · exact c0 0
  have h1 : PJ U S B (fun z => (F z).1) :=
    h.pi (G := Fin 6 → ℝ) (f := fun z => (F z).1) fun i =>
      h.pi (G := ℝ) (f := fun z => (F z).1 i) fun j => hmass i j
  have h2 : PJ U S B (fun z => (F z).2.1) :=
    h.pi (G := Fin 6 → Fin 6 → ℝ) (f := fun z => (F z).2.1) fun k =>
      h.pi (G := Fin 6 → ℝ) (f := fun z => (F z).2.1 k) fun i =>
        h.pi (G := ℝ) (f := fun z => (F z).2.1 k i) fun j => hflux k i j
  have h3 : PJ U S B (fun z => (F z).2.2.1) :=
    h.pi (G := Fin 6 → ℝ) (f := fun z => (F z).2.2.1) fun i =>
      h.pi (G := ℝ) (f := fun z => (F z).2.2.1 i) fun j => hlower i j
  have h4 : PJ U S B (fun z => (F z).2.2.2) :=
    h.pi (G := ℝ) (f := fun z => (F z).2.2.2) hforce
  exact h.prod (f := fun z => (F z).1) h1 (h.prod (f := fun z => (F z).2.1) h2
    (h.prod (f := fun z => (F z).2.2.1) h3 h4))

end NLW
