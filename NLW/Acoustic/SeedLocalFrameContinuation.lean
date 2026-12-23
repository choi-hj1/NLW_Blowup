module

public import NLW.Acoustic.FinitePhysicalGradientSolution
public import NLW.Acoustic.GraphTrialSeedFamilyAssembly
import all NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.FiniteNonlinearPatch
import all NLW.Acoustic.FiniteNonlinearGalerkin
import all NLW.Acoustic.FiniteNonlinearGluing
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! # Local frame continuation for the outer seed

The finite state has six components in the global rotation generators. Its
coefficients can be evaluated in any valid cap frame. The similarity readout
uses the null height and radial normalization of the spatial argument.
-/

public section

noncomputable section

open Filter Set
open scoped BigOperators ContDiff Matrix Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "P" => AcousticPhysicalSectionPoint
local notation "ST" => ℝ × Space
local notation "Cover" => Angles × ℝ × Space
local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ
local notation "Letter" => ShiftedAcousticTangentialLetter

private theorem seedPhysical_cap_domain_and_coefficients
    (mode : FiniteGraphNormalization) (ε α L δ J : ℝ) (Ω : Angles)
    (height reference : P → ℝ) (href : ContDiff ℝ ∞ reference)
    (t : ℝ) (θ : Angles) (y p q : UnitSphere) {r s : ℝ}
    (hp : (y : Space) ∈ acousticSphericalCap p r)
    (hq : (y : Space) ∈ acousticSphericalCap q s) (z : Vec) :
    let B := acousticPhysicalTensorBackground mode ε J Ω height reference (t, θ, y)
    let pp : FiniteAcousticPoint := (acousticCapBackground p y B, z)
    let pq : FiniteAcousticPoint := (acousticCapBackground q y B, z)
    pq ∈ finiteAcousticPointDomain mode ε α L 0 →
    pp ∈ finiteAcousticPointDomain mode ε α L 0 ∧
      finiteAcousticPhysicalPointCoefficients mode ε α L δ 0 pp y =
        finiteAcousticPhysicalPointCoefficients mode ε α L δ 0 pq y := by
  intro B pp pq hdom
  obtain ⟨Q, hQ, hframe⟩ := acousticCapBackground_overlap
    (acousticPhysicalTensorBackground mode ε J Ω height reference)
    (fun x u v ↦ acousticPhysicalProfileHessian_symmetric ε J Ω href
      (height x, x.2) u v) p q t θ y hp hq z
  have hframe' : pp = finiteAcousticPointChangeFrame Q pq := hframe
  obtain ⟨hdom', hcoeff⟩ :=
    finiteAcousticPoint_overlap_compatible_of_frame hQ mode ε α L δ 0 hdom hframe'
  have hpC : finiteAcousticPointCoefficients mode ε α L δ 0 pp =
      finiteAcousticPhysicalPointCoefficients mode ε α L δ 0 pp y :=
    finiteAcousticPointCoefficients_physical mode ε α L δ 0 pp y rfl
  have hqC : finiteAcousticPointCoefficients mode ε α L δ 0 pq =
      finiteAcousticPhysicalPointCoefficients mode ε α L δ 0 pq y :=
    finiteAcousticPointCoefficients_physical mode ε α L δ 0 pq y rfl
  exact ⟨hdom', hpC.symm.trans (hcoeff.trans hqC)⟩

private theorem seedPhysical_mem_cap_of_mem_core {p y : UnitSphere}
    (hy : y ∈ acousticPhysicalChartCore p (1 / 4)) :
    (y : Space) ∈ acousticSphericalCap p (1 / 4) := by
  have hr : 0 < (1 / 4 : ℝ) := by norm_num
  have hr₁ : (1 / 4 : ℝ) < 1 := by norm_num
  apply (mem_acousticSphericalCap_iff hr hr₁).mpr
  have hs : 0 ≤ 1 - (1 / 4 : ℝ) ^ 2 := by norm_num
  have hlt : 1 - (1 / 4 : ℝ) ^ 2 < 1 - ((1 / 4 : ℝ) / 2) ^ 2 := by norm_num
  simp only [acousticPhysicalChartCore, Set.mem_ofPred_eq] at hy
  exact (Real.sqrt_lt_sqrt hs hlt).trans_le hy

/-- Corollary 6.4: Construct the physical Cauchy evolution from periodic scalar data. Initial domain
and mass need only be checked in the cap centered at each point. The same solution satisfies the
finite equation and the residual identity in every valid cap frame. -/
theorem exists_seedLocalFrameEvolution_of_periodicScalarData
    (m : ℕ) (hm : 10 ≤ m) (mode : FiniteGraphNormalization)
    {ε J : ℝ} (hε : ε ≠ 0) (Ω : Angles) (hJ : 4 ≤ J)
    (α L δ a : ℝ) (height reference potential velocity : P → ℝ)
    (hh : ContDiff ℝ ∞ height) (href : ContDiff ℝ ∞ reference)
    (hp : ContDiff ℝ ∞ potential) (hv : ContDiff ℝ ∞ velocity)
    (hhp : AcousticPhysicalPeriodic height) (hrp : AcousticPhysicalPeriodic reference)
    (hpp : AcousticPhysicalPeriodic potential) (hvp : AcousticPhysicalPeriodic velocity)
    (hrate : ∀ x, fderiv ℝ height x (1, (0, 0), 0) ≠ 0)
    (c : ℝ) (hc : 0 < c)
    (hinit : ∀ (θ : Angles) (y : UnitSphere),
      let p := acousticPhysicalInitialPoint mode ε J Ω a height reference potential velocity y y θ
      let C := finiteAcousticPhysicalPointCoefficients mode ε α L δ 0 p y
      p ∈ finiteAcousticPointDomain mode ε α L 0 ∧
        ∀ z : Vec, c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of C.1 *ᵥ z)) :
    ∃ T > (0 : ℝ), ∃ c' > (0 : ℝ),
      ∃ (G : List Letter → ℝ → C(X, Vec)) (V : ℝ → C(X, Vec)),
        let I := Icc a (a + T)
        (∀ (θ : Angles) (y : UnitSphere),
          G [] a (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
            acousticPhysicalInitialArray mode ε J Ω a potential velocity (θ, y)) ∧
        Continuous V ∧ (∀ w, Continuous (G w)) ∧
        (∀ t ∈ I, HasDerivWithinAt (G []) (V t) I t) ∧
        (∀ t ∈ I, ∀ w : List Letter, w.length < m - 5 → ∀ (j : Letter) (u : ℝ),
          HasDerivAt (fun s ↦ (G w t).comp (finiteAcousticTangentialFlow J j s))
            ((G (j :: w) t).comp (finiteAcousticTangentialFlow J j u)) u) ∧
        (∀ t ∈ I, ∀ (θ : Angles) (y : UnitSphere) (i : Fin 4),
          (finiteGraphWeight ε i)⁻¹ *
            G [] t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) i.succ.succ =
            fderiv ℝ (fun z ↦ finiteAcousticAmbientLift (G [] t) z 0) (θ, y)
              (acousticPhysicalSectionGenerators J Ω (y : Space) i.succ).2) ∧
        ∀ t ∈ I, ∀ (θ : Angles) (y pole : UnitSphere) (r : ℝ),
          (y : Space) ∈ acousticSphericalCap pole r →
          let x : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
          let B := acousticPhysicalTensorBackground mode ε J Ω height reference (t, θ, y)
          let p : FiniteAcousticPoint := (acousticCapBackground pole y B, G [] t x)
          let W := finiteAcousticClockDirections Ω (fun j ↦ G [j] t x)
          let C := finiteAcousticPhysicalPointCoefficients mode ε α L δ 0 p y
          p ∈ finiteAcousticPointDomain mode ε α L 0 ∧
          (∀ z : Vec, c' * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of C.1 *ᵥ z)) ∧
          (Matrix.of C.1 *ᵥ V t x + (∑ j, Matrix.of (C.2.1 j) *ᵥ W j) =
            Matrix.of C.2.2.1 *ᵥ G [] t x + C.2.2.2) ∧
          acousticOuterResidual α L p.height δ (finiteAcousticPointJet mode ε 0 p)
            (seedOuterPhysicalSecondJet mode ε p (V t x) W) = 0 := by
  have hentry (p y : UnitSphere) (θ : Angles)
      (hy : (y : Space) ∈ acousticSphericalCap p (1 / 2)) :
      let u := acousticPhysicalInitialPoint mode ε J Ω a height reference potential velocity p y θ
      let C := finiteAcousticPhysicalPointCoefficients mode ε α L δ 0 u y
      u ∈ finiteAcousticPointDomain mode ε α L 0 ∧
        ∀ z : Vec, c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of C.1 *ᵥ z) := by
    dsimp only
    obtain ⟨hdom, hC⟩ := seedPhysical_cap_domain_and_coefficients mode ε α L δ J Ω
      height reference href a θ y p y hy (acousticPole_mem_cap y (r := 1 / 2) (by norm_num))
      (acousticPhysicalInitialArray mode ε J Ω a potential velocity (θ, y)) (hinit θ y).1
    refine ⟨hdom, ?_⟩
    intro z
    change c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ
      (Matrix.of (finiteAcousticPhysicalPointCoefficients mode ε α L δ 0
        (acousticCapBackground p y
          (acousticPhysicalTensorBackground mode ε J Ω height reference (a, θ, y)),
          acousticPhysicalInitialArray mode ε J Ω a potential velocity (θ, y)) y).1 *ᵥ z)
    rw [hC]
    exact (hinit θ y).2 z
  obtain ⟨T, hT, c', hc', S, G, V, hcover, htrace, hVc, hGc, htime, hflow, hgrad, hlocal⟩ :=
    exists_finiteAcousticPhysicalGradientSolution_of_periodicScalarData
      m hm mode hε Ω hJ α L δ a height reference potential velocity
      hh href hp hv hhp hrp hpp hvp hrate
      (fun p y θ hy ↦ (hentry p y θ hy).1) c hc
      (fun p y θ hy ↦ (hentry p y θ hy).2)
  refine ⟨T, hT, c', hc', G, V, htrace, hVc, hGc, htime, hflow, hgrad, ?_⟩
  intro t ht θ y pole r hy
  dsimp only
  have hmem : y ∈ ⋃ q ∈ S, interior (acousticPhysicalChartCore q (1 / 4)) :=
    hcover (mem_univ y)
  simp only [mem_iUnion] at hmem
  obtain ⟨q, hqS, hq⟩ := hmem
  obtain ⟨hdom, hmass, heq⟩ := hlocal q hqS t ht θ y hq
  obtain ⟨hdom', hC⟩ := seedPhysical_cap_domain_and_coefficients mode ε α L δ J Ω
    height reference href t θ y pole q hy
    (seedPhysical_mem_cap_of_mem_core (interior_subset hq))
    (G [] t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)) hdom
  have hmass' := hmass
  have heq' := heq
  rw [← hC] at hmass' heq'
  refine ⟨hdom', hmass', heq', ?_⟩
  have hJ₀ : J ≠ 0 := ne_of_gt ((by norm_num : (0 : ℝ) < 4).trans_le hJ)
  have hflow₀ (w : List Letter) (hw : w.length < 2) (j : Letter) :
      HasDerivAt (fun s ↦ (G w t).comp (finiteAcousticTangentialFlow J j s))
        (G (j :: w) t) 0 := by
    have hw' : w.length < m - 5 := by omega
    simpa only [finiteAcousticTangentialFlow_zero, ContinuousMap.comp_id] using
      hflow t ht w hw' j 0
  exact finiteAcousticPhysicalPoint_local_residual_of_height mode hε hJ₀ α L δ Ω
    height reference (fun w ↦ G w t) hflow₀ (hgrad t ht) t θ y pole
    (V t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y))
    hc' hh hrate hy hdom' hmass' heq'

/-- The slow-angle and fixed-height arguments of the outer similarity trace. -/
@[expose] def seedOuterSimilaritySection (α L ε : ℝ) (Ω : Angles) (z : ST) : Cover :=
  (z.1 • (ε⁻¹ • Ω), (nullPlaneCoords (α * L) 1 ‖z.2‖).2, (sphereNormalize z.2 : Space))

private theorem contDiffAt_seedOuterSimilaritySection
    {α L ε : ℝ} {Ω : Angles} {z : ST} (hαL : α * L ≠ 0) (hz : z.2 ≠ 0) :
    ContDiffAt ℝ ∞ (seedOuterSimilaritySection α L ε Ω) z := by
  have hn : ContDiffAt ℝ ∞ (fun q : ST ↦ ‖q.2‖) z :=
    (contDiffAt_norm ℝ hz).comp z contDiffAt_snd
  have hinput : ContDiffAt ℝ ∞ (fun q : ST ↦ ((1 : ℝ), ‖q.2‖)) z :=
    contDiffAt_const.prodMk hn
  have hnull : ContDiffAt ℝ ∞
      (fun q : ℝ × ℝ ↦ nullPlaneCoords (α * L) q.1 q.2) (1, ‖z.2‖) :=
    contDiffAt_nullPlaneCoords hαL
      (ne_of_gt (add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg z.2)))
  have hcomp : ContDiffAt ℝ ∞
      ((fun q : ℝ × ℝ ↦ nullPlaneCoords (α * L) q.1 q.2) ∘
        (fun q : ST ↦ ((1 : ℝ), ‖q.2‖))) z :=
    hnull.comp z hinput
  have hk : ContDiffAt ℝ ∞ (fun q : ST ↦ (nullPlaneCoords (α * L) 1 ‖q.2‖).2) z := by
    simpa only [Function.comp_apply] using hcomp.snd
  exact (contDiffAt_fst.smul contDiffAt_const).prodMk
    (hk.prodMk ((contDiffAt_sphereNormalize hz).comp z contDiffAt_snd))

/-- The limit `δ → 0` in Corollary 6.4. A bound for the fixed-height scalar difference through order
48 transfers to the similarity trace. The additive logarithm cancels before differentiation.
-/
theorem seedAssemblyOuterTrace_deriv_le_of_fixedHeight
    {α L ε D τ : ℝ} {Ω : Angles} {z : ST} {U V : Cover → ℝ}
    (hαL : α * L ≠ 0) (hz : z.2 ≠ 0) (hD : 1 ≤ D) (hτ : 0 ≤ τ)
    (hs : ContDiffAt ℝ 48 (U - V) (seedOuterSimilaritySection α L ε Ω z))
    (hjet : ∀ i ≤ (48 : ℕ),
      ‖iteratedFDeriv ℝ i (U - V) (seedOuterSimilaritySection α L ε Ω z)‖ ≤ τ)
    (hchart : ∀ i : ℕ, 1 ≤ i → i ≤ 48 →
      ‖iteratedFDeriv ℝ i (seedOuterSimilaritySection α L ε Ω) z‖ ≤ D ^ i) :
    ∀ j ≤ (48 : ℕ),
      ‖iteratedFDeriv ℝ j
        (seedAssemblyOuterTrace α L ε Ω U - seedAssemblyOuterTrace α L ε Ω V) z‖ ≤
        (‖α‖ * ((48 : ℕ).factorial : ℝ) * D ^ 48) * τ := by
  intro j hj
  let F := U - V
  let Q := seedOuterSimilaritySection α L ε Ω
  have hj' : (j : ℕ∞ω) ≤ 48 := by exact_mod_cast hj
  have hF : ContDiffAt ℝ (j : ℕ) F (Q z) := hs.of_le hj'
  have hQ : ContDiffAt ℝ (j : ℕ) Q z :=
    (contDiffAt_seedOuterSimilaritySection hαL hz).of_le (by simp)
  obtain ⟨B, hB, hzB, hFB⟩ := hF.contDiffOn' le_rfl (by simp)
  obtain ⟨A, hA, hzA, hQA⟩ := hQ.contDiffOn' le_rfl (by simp)
  simp only [insert_eq_of_mem (mem_univ _), univ_inter] at hFB hQA
  obtain ⟨S, hS, hSo, hzS⟩ := mem_nhds_iff.mp
    (inter_mem (hA.mem_nhds hzA) (hQ.continuousAt.preimage_mem_nhds (hB.mem_nhds hzB)))
  have hmap : MapsTo Q S B := fun x hx ↦ (hS hx).2
  have hb := norm_iteratedFDerivWithin_comp_le hFB
    (hQA.mono (fun x hx ↦ (hS hx).1)) le_rfl hB.uniqueDiffOn hSo.uniqueDiffOn hmap hzS
    (C := τ) (D := D) (fun i hi ↦ by
      have hi' : (i : ℕ∞ω) ≤ j := by exact_mod_cast hi
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hB.uniqueDiffOn (hF.of_le hi') hzB]
      exact hjet i (hi.trans hj)) (fun i hi hij ↦ by
      have hi' : (i : ℕ∞ω) ≤ j := by exact_mod_cast hij
      rw [iteratedFDerivWithin_eq_iteratedFDeriv hSo.uniqueDiffOn (hQ.of_le hi') hzS]
      exact hchart i hi (hij.trans hj))
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hSo.uniqueDiffOn (hF.comp z hQ) hzS] at hb
  have he : seedAssemblyOuterTrace α L ε Ω U - seedAssemblyOuterTrace α L ε Ω V =
      fun q ↦ α • (F ∘ Q) q := by
    funext q
    simp only [seedAssemblyOuterTrace, outerSimilarityGraph, Pi.sub_apply, F, Q,
      seedOuterSimilaritySection, Function.comp_apply, smul_eq_mul]
    ring
  rw [he, iteratedFDeriv_const_smul_apply' (hF.comp z hQ), norm_smul]
  have hf : (j.factorial : ℝ) ≤ ((48 : ℕ).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_le hj
  have hpow := pow_le_pow_right₀ hD hj
  calc
    _ ≤ ‖α‖ * ((j.factorial : ℝ) * τ * D ^ j) :=
      mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ ≤ ‖α‖ * ((((48 : ℕ).factorial : ℝ) * τ) * D ^ 48) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (mul_le_mul_of_nonneg_right hf hτ) hpow
          (pow_nonneg (zero_le_one.trans hD) _) (mul_nonneg (by positivity) hτ))
        (norm_nonneg _)
    _ = _ := by ring

end NLW
