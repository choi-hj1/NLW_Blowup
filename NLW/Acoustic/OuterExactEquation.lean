module

public import NLW.Acoustic.OuterExactJets
import NLW.Acoustic.FinitePhysicalResidual
import NLW.Acoustic.FinitePhysicalConstraint
import all NLW.Acoustic.OuterExactJets
import all NLW.Acoustic.OuterExactPullback
import all NLW.Acoustic.OuterExactReadout
import all NLW.Acoustic.OuterExactHandover
import all NLW.Acoustic.FinitePhysicalResidual
import all NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.FiniteNonlinearPatch
import all NLW.Acoustic.FiniteNonlinearGalerkin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The scaled equation as a finite system, for both rows

Section 6.2, (6.3), (6.6) and the equivalence with the phase equation after it. At a point of the
moving section where the coefficients are defined and the time matrix is positive, the array of a
graph with two derivatives satisfies the finite system of either normalization if and only if the
graph solves the scaled equation there. The proof is that of `OuterDampingEquivalence`.

The results summarized here hold under the hypotheses of
`outerExact_system_iff_scaledAcousticGraphRhs`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff InnerProductSpace Matrix Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "P" => AcousticPhysicalSectionPoint
local notation "Vec" => Fin 6 → ℝ

variable {mode : FiniteGraphNormalization} {ε J α L δ : ℝ} {Ω : Angles} {height U f : P → ℝ}

/-- The velocity row of the completed system, for arrays which satisfy the
kinematic relations. The time derivative of the velocity enters linearly. -/
private theorem outerExact_velocity_row (hε : ε ≠ 0) (p : FiniteAcousticPoint) (y : UnitSphere)
    (h u ut ht : ℝ) (q pt Yu hy : Fin 4 → ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ) (hd : p.speed ≠ 0)
    (hU : p.2 = Fin.cases h (Fin.cases (u + mode.eta ε * q 0)
      (finiteGraphJ ε *ᵥ q)))
    (hP : ∀ i, M i 0 = M 0 i)
    (hpt : ∀ i, pt i = mode.b ε p.speed * Yu i + p.weightGrad i * u)
    (hn : ∀ j : Fin 3, ∑ i : Fin 3, shiftedRotationKernel (y : Space) i * M i.succ j.succ = 0)
    (hsys : let C := finiteAcousticPhysicalPointCoefficients mode ε α L δ 0 p y
      Matrix.of C.1 *ᵥ (Fin.cases ht (Fin.cases (ut + mode.eta ε *
          pt 0) (finiteGraphJ ε *ᵥ pt)) : Vec) +
        (∑ k, Matrix.of (C.2.1 k) *ᵥ (Fin.cases (hy k) (Fin.cases (Yu k +
          mode.eta ε * M k 0) (finiteGraphJ ε *ᵥ M k)) : Vec)) =
        Matrix.of C.2.2.1 *ᵥ p.2 + C.2.2.2) :
      let jet := finiteAcousticPointJet mode ε 0 p
    let X : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of p.frame
    let b := mode.b ε p.speed
    let G := acousticOuterPhysicalSignedPrincipal mode ε p.speed α L p.height jet p.shear X
    let Q := acousticOuterSignedSecantLower mode ε p.speed α L p.height δ 0 jet
      p.prevFirst p.prevSecond p.shear p.weightGrad p.weightTime (ε⁻¹ • X) p.connection
    G.1 * ut + G.2.1 ⬝ᵥ Yu - b * finiteGraphContract G.2.2 M + Q.1 * u + Q.2.1 ⬝ᵥ q + Q.2.2 * h =
      acousticOuterSignedComparisonSource mode ε p.speed
        (acousticOuterResidual α L p.height δ p.prevFirst p.prevSecond) := by
  intro jet X b G Q
  let η := mode.eta ε
  let n := shiftedRotationKernel (y : Space)
  let N := finiteGraphModifiedMatrix ε η G.1 b G.2.1 (finiteGraphComplete n G.2.2)
  let F := acousticOuterSignedComparisonSource mode ε p.speed
    (acousticOuterResidual α L p.height δ p.prevFirst p.prevSecond)
  have hb : b ≠ 0 := finite_graph_normalization_b_ne_zero mode hε hd
  have ofMat (B : Matrix (Fin 6) (Fin 6) ℝ) : Matrix.of (B : Fin 6 → Fin 6 → ℝ) = B := by
    ext i j
    exact Matrix.of_apply _ _ _
  let V : Vec := Fin.cases ht (Fin.cases (ut + η * pt 0) (finiteGraphJ ε *ᵥ pt))
  let W : Fin 4 → Vec := fun k ↦ Fin.cases (hy k) (Fin.cases (Yu k + η * M k 0)
    (finiteGraphJ ε *ᵥ M k))
  have harray : finiteGraphPotentialMass G.1 N *ᵥ V +
      (∑ k, finiteGraphPotentialPrincipal ε η G.1 b G.2.1 N k *ᵥ W k) =
      finiteGraphLowerMatrix ε η G.1 b Q.1 Q.2.2 Q.2.1 p.weightGrad N *ᵥ p.2 +
        Fin.cases 0 (Fin.cases F fun _ ↦ 0) := by
    simpa only [finiteAcousticPhysicalPointCoefficients, acousticOuterCompletedMass,
      acousticOuterCompletedFlux, finiteGraphOverlapMass, finiteGraphOverlapFlux,
      acousticOuterCompletedSecantLower, acousticOuterCompletedLowerMatrix,
      acousticOuterSignedComparisonForcing, ofMat] using! hsys
  rw [hU] at harray
  exact finite_graph_velocity_eq_of_array (ε := ε) (η := η) (A := G.1)
    (T := G.2.1) (M := G.2.2) (c := Q.1) (e := Q.2.1) (z := Q.2.2)
    (p := q) (h := h) (ut := ut) (f := F) hε hb hP hpt n hn ht hy harray

/-- The velocity entry of the time matrix is bounded below with it. -/
theorem outerExact_velocity_mass_le {p : FiniteAcousticPoint} {y : UnitSphere} {μ : ℝ}
    (hmass : ∀ w : Vec, μ * (∑ i, w i ^ 2) ≤ w ⬝ᵥ (Matrix.of
      (finiteAcousticPhysicalPointCoefficients mode ε α L δ 0 p y).1 *ᵥ w)) :
    μ ≤ (acousticOuterPhysicalSignedPrincipal mode ε p.speed α L p.height
      (finiteAcousticPointJet mode ε 0 p) p.shear (Matrix.of p.frame)).1 := by
  have h := hmass (Pi.single 1 1)
  have hs : ∑ i, (Pi.single 1 1 : Vec) i ^ 2 = 1 := by
    rw [Finset.sum_eq_single 1] <;> simp +contextual
  rw [hs, mul_one] at h
  refine h.trans (le_of_eq ?_)
  rw [Matrix.mulVec_single_one, single_dotProduct, one_mul]
  rfl

section Point

variable (hh : ContDiff ℝ ∞ height) (hnz : ∀ x : P, fderiv ℝ height x (1, (0, 0), 0) ≠ 0)
  {t : ℝ} {θ : Angles} {y : UnitSphere} (pole : UnitSphere)
  (hU : ContDiffAt ℝ 2 U (height (t, θ, (y : Space)), θ, (y : Space)))
  (hf : ContDiffAt ℝ 2 f (height (t, θ, (y : Space)), θ, (y : Space)))

include hh hnz hU hf

/-- Section 6.2, (6.3) and (6.6), at one point of the moving section: the array of the graph `U`
with respect to the comparison potential `f` satisfies the finite system at damping `δ` if and only
if `U` solves the scaled equation at damping `δ` at the corresponding height. The coefficients are
defined at the point, the time matrix is positive, `ε ≠ 0` and `nullSphereRadius (α L) = ε J`. -/
theorem outerExact_system_iff_scaledAcousticGraphRhs (hε : ε ≠ 0)
    (hJ : nullSphereRadius (α * L) = ε * J) {r : ℝ}
    (hcap : (y : Space) ∈ acousticSphericalCap pole r) {μ : ℝ} (hμ : 0 < μ) :
    let x : P := (t, θ, (y : Space))
    let p : FiniteAcousticPoint := (acousticCapBackground pole y
      (acousticPhysicalTensorBackground mode ε J Ω height f x),
        outerExactState mode ε J Ω height U f x)
    let C := finiteAcousticPhysicalPointCoefficients mode ε α L δ 0 p y
    p ∈ finiteAcousticPointDomain mode ε α L 0 →
    (∀ w : Vec, μ * (∑ i, w i ^ 2) ≤ w ⬝ᵥ (Matrix.of C.1 *ᵥ w)) →
    (Matrix.of C.1 *ᵥ fderiv ℝ (outerExactState mode ε J Ω height U f) x (1, (0, 0), 0) +
        (∑ k : Fin 4, Matrix.of (C.2.1 k) *ᵥ fderiv ℝ (outerExactState mode ε J Ω height U f) x
          (acousticPhysicalSectionGenerators J Ω (y : Space) k.succ)) =
        Matrix.of C.2.2.1 *ᵥ p.2 + C.2.2.2 ↔
      scaledAcousticGraphRhs α L δ (fun s ↦ U (dampingOrbit ε Ω θ s)) 0 (height x) y = 0) := by
  intro x p C hdom hmass
  let j := outerExactJet mode ε J Ω height U f x
  let b := mode.b ε p.speed
  let G : ℝ × ℝ × Space → ℝ := fun s ↦ U (dampingOrbit ε Ω θ s)
  let jt := scaledAcousticGraphJet (nullSphereRadius (α * L)) G 0 (height x) y
    (acousticCapBasis pole y hcap)
  obtain ⟨hAd, hAt, hAs⟩ := hasFDerivAt_outerExactState (mode := mode) (ε := ε) (J := J) (Ω := Ω) (x := x) hh hU hf
  obtain ⟨hk₁, hk₂, -, hk₄, hk₅⟩ :=
    outerExactJet_kinematic (mode := mode) (J := J) (Ω := Ω) (x := x) hh hU hf hε
  have hstate : p.2 = j.state mode ε := outerExactState_eq_state x
  have hfirst : finiteAcousticPointJet mode ε 0 p = acousticOuterFirst jt :=
    finiteAcousticPointJet_outerExactState (mode := mode) (J := J) (Ω := Ω) hh hnz pole hU hf hε hJ hcap
  obtain ⟨hKs, hsecond⟩ :=
    outerExactSecondJet_eq (mode := mode) (J := J) (Ω := Ω) hh hnz pole hU hf hε hJ hcap
  have hseg : p.speed ≠ 0 ∧ ∀ s ∈ Icc (0 : ℝ) 1,
      ScaledAcousticJet.chartDenom α L p.height ≠ 0 ∧
      acousticOuterNumerator α L p.height
        (AffineMap.lineMap p.prevFirst (finiteAcousticPointJet mode ε 0 p) s) ≠ 0 ∧
      acousticOuterSlope α
        (AffineMap.lineMap p.prevFirst (finiteAcousticPointJet mode ε 0 p) s) ≠ 0 := hdom
  have hd := hseg.1
  have hN := fun s hs ↦ (hseg.2 s hs).2.1
  have hw := fun s hs ↦ (hseg.2 s hs).2.2
  -- The scaled equation in terms of the residual at the jets of the array.
  have hG : ContDiffAt ℝ 2 G (0, height x, (y : Space)) := by
    have h₀ : dampingOrbit ε Ω θ (0, height x, (y : Space)) = (height x, θ, (y : Space)) := by
      simp [dampingOrbit]
    refine ContDiffAt.comp (0, height x, (y : Space)) (g := U) ?_
      (contDiff_dampingOrbit ε Ω θ).contDiffAt
    rw [h₀]
    exact hU
  have he := hseg.2 1 (right_mem_Icc.mpr zero_le_one)
  rw [AffineMap.lineMap_apply_one, hfirst] at he
  have hrhs : acousticOuterResidual α L p.height δ (acousticOuterFirst jt)
      (acousticOuterSecond jt) = scaledAcousticGraphRhs α L δ G 0 (height x) y := by
    rw [acousticOuterResidual, acousticOuterJet_split]
    exact scaledAcousticGraphJet_scaledRhs_eq (acousticCapBasis_apply pole y hcap 0) hG he.1 he.2.2
  -- The velocity equation at the actual second derivatives.
  have hbne : b ≠ 0 := finite_graph_normalization_b_ne_zero mode hε hd
  have hcrit := acoustic_outer_graph_finite_physical_secant_residual_iff
    mode hε hd α L p.height δ 0 p.weightTime (finiteAcousticPointJet mode ε 0 p) p.prevFirst
    p.prevSecond p.shear p.weightGrad (Matrix.of p.frame) p.connection j.h j.u j.ut j.Yu j.q j.hess
    hbne hN hw
  have hiff := hcrit
    (by simpa only [mul_zero, physicalResidual_shiftV_zero] using
      physicalResidual_first_match mode hε p j.h j.u j.q rfl hstate)
    (by simpa only [mul_zero, physicalResidual_shiftV_zero, physicalResidual_shiftH_zero]
      using hKs)
  let X : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of p.frame
  let G₀ := acousticOuterPhysicalSignedPrincipal mode ε p.speed α L p.height
    (finiteAcousticPointJet mode ε 0 p) p.shear X
  let Q := acousticOuterSignedSecantLower mode ε p.speed α L p.height δ 0
    (finiteAcousticPointJet mode ε 0 p) p.prevFirst p.prevSecond p.shear p.weightGrad p.weightTime
    (ε⁻¹ • X) p.connection
  let rest : ℝ := G₀.2.1 ⬝ᵥ j.Yu - b * finiteGraphContract G₀.2.2 j.hess + Q.1 * j.u +
    Q.2.1 ⬝ᵥ j.q + Q.2.2 * j.h
  let F := acousticOuterSignedComparisonSource mode ε p.speed
    (acousticOuterResidual α L p.height δ p.prevFirst p.prevSecond)
  have hform (s : ℝ) : G₀.1 * s + G₀.2.1 ⬝ᵥ j.Yu - b * finiteGraphContract G₀.2.2 j.hess +
      Q.1 * j.u + Q.2.1 ⬝ᵥ j.q + Q.2.2 * j.h = G₀.1 * s + rest := by
    simp only [rest]
    ring
  have hscaled : (G₀.1 * j.ut + rest = F) ↔
      scaledAcousticGraphRhs α L δ G 0 (height x) y = 0 := by
    rw [← hform]
    refine hiff.trans ?_
    simp only [mul_zero, physicalResidual_shiftV_zero, physicalResidual_shiftH_zero]
    rw [show p.prevSecond + _ = acousticOuterSecond jt from hsecond, hfirst, hrhs]
  change (Matrix.of C.1 *ᵥ fderiv ℝ (outerExactState mode ε J Ω height U f) x (1, (0, 0), 0) +
    (∑ k : Fin 4, Matrix.of (C.2.1 k) *ᵥ fderiv ℝ (outerExactState mode ε J Ω height U f) x
      (acousticPhysicalSectionGenerators J Ω x.2.2 k.succ)) = _) ↔ _
  rw [hAt]
  simp only [hAs]
  have hrow (ut ht : ℝ) (h : Matrix.of C.1 *ᵥ (Fin.cases ht (Fin.cases (ut + mode.eta ε * j.pt 0)
      (finiteGraphJ ε *ᵥ j.pt)) : Vec) + (∑ k, Matrix.of (C.2.1 k) *ᵥ j.space mode ε k) =
        Matrix.of C.2.2.1 *ᵥ p.2 + C.2.2.2) : G₀.1 * ut + rest = F := by
    rw [← hform]
    exact outerExact_velocity_row (mode := mode) (α := α) (L := L) (δ := δ) hε p y j.h j.u ut ht
      j.q j.pt j.Yu j.q j.hess hd hstate hk₄ hk₂ hk₅ h
  constructor
  · intro hsys
    exact hscaled.mp (hrow j.ut j.ht hsys)
  · intro hzero
    have hvel := hscaled.mpr hzero
    -- The unique solution of the system for the time derivative.
    let A : Vec →ₗ[ℝ] Vec := (Matrix.of C.1).mulVecLin
    have hAi : Function.Injective A := by
      refine (injective_iff_map_eq_zero A).mpr fun w hw₀ ↦ ?_
      have h := hmass w
      rw [show Matrix.of C.1 *ᵥ w = 0 from hw₀, dotProduct_zero] at h
      have hsum : ∑ i, w i ^ 2 = 0 := le_antisymm
        (le_of_mul_le_mul_left (by rwa [mul_zero]) hμ) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
      funext i
      exact pow_eq_zero_iff two_ne_zero |>.mp
        ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sq_nonneg (w i)).mp hsum i
          (Finset.mem_univ i))
    obtain ⟨V, hV⟩ := LinearMap.injective_iff_surjective.mp hAi
      (Matrix.of C.2.2.1 *ᵥ p.2 + C.2.2.2 - ∑ k, Matrix.of (C.2.1 k) *ᵥ j.space mode ε k)
    have hV' : Matrix.of C.1 *ᵥ V + ∑ k, Matrix.of (C.2.1 k) *ᵥ j.space mode ε k =
        Matrix.of C.2.2.1 *ᵥ p.2 + C.2.2.2 := by
      rw [show Matrix.of C.1 *ᵥ V = _ from hV, sub_add_cancel]
    -- Its kinematic rows are those of the array.
    have hkin := finiteAcousticPhysicalPoint_unweighted_kinematic_rows mode hε α L δ 0 p y V
      (j.space mode ε) hμ hmass hV'
    obtain ⟨hs₁, hs₂⟩ := outerExactSlots hε j.h j.u j.q (mode.eta ε)
    have hsp (k : Fin 4) := outerExactSlots hε (j.q k) (j.Yu k) (j.hess k) (mode.eta ε)
    have hsp₁ (k i : Fin 4) : (finiteGraphWeight ε i)⁻¹ * j.space mode ε k i.succ.succ = j.hess k i :=
      (hsp k).1 i
    have hsp₂ (k : Fin 4) : j.space mode ε k 1 - mode.eta ε * j.hess k 0 = j.Yu k := by
      have h := (hsp k).2
      rw [(hsp k).1 0] at h
      exact h
    have hu : finiteGraphOrdinaryVelocity ε (mode.eta ε) (p.2 1) (fun i ↦ p.2 i.succ.succ) =
        j.u := by
      have h : p.2 1 - mode.eta ε * ((finiteGraphWeight ε 0)⁻¹ * p.2 (0 : Fin 4).succ.succ) =
          j.u := by rw [hstate]; exact hs₂
      rw [← h, finiteGraphOrdinaryVelocity]
      ring
    dsimp only at hkin
    rw [hu] at hkin
    have hVpt (i : Fin 4) : (finiteGraphWeight ε i)⁻¹ * V i.succ.succ = j.pt i := by
      rw [hkin.2 i, hsp₁, hsp₁, hsp₂, hk₄ i, sub_self, mul_zero, sub_zero, hk₂ i]
      rfl
    let ut := V 1 - mode.eta ε * j.pt 0
    have hVform : V = Fin.cases (V 0) (Fin.cases (ut + mode.eta ε * j.pt 0)
        (finiteGraphJ ε *ᵥ j.pt)) := by
      funext i
      refine Fin.cases rfl (fun i ↦ Fin.cases ?_ (fun i ↦ ?_) i) i
      · change V 1 = V 1 - mode.eta ε * j.pt 0 + mode.eta ε * j.pt 0
        rw [sub_add_cancel]
      · change V i.succ.succ = (finiteGraphJ ε *ᵥ j.pt) i
        rw [finite_graph_j_mulVec, ← hVpt i, mul_inv_cancel_left₀ (outerExactWeight_ne_zero hε i)]
    have hsysV := hV'
    rw [hVform] at hsysV
    have hrowV := hrow ut (V 0) hsysV
    have hpos : μ ≤ G₀.1 := outerExact_velocity_mass_le hmass
    have hut : ut = j.ut :=
      mul_left_cancel₀ (lt_of_lt_of_le hμ hpos).ne' (add_right_cancel (hrowV.trans hvel.symm))
    have hV0 : V 0 = j.ht := hkin.1.trans hk₁.symm
    have hVeq : V = j.time mode ε := by
      rw [hVform, hut, hV0]
      rfl
    rw [← hVeq]
    exact hV'

end Point

end NLW
