module

public import NLW.Acoustic.SeedIntrinsicOuterSlab
public import NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.FinitePhysicalSlabAgreement
import all NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.FiniteNonlinearGluing
import all NLW.Acoustic.FiniteNonlinearGalerkin
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Seed patch bounds

A smooth matched scalar profile supplies a common potential and radial
velocity for local cap evolutions. There is a common positive time and
mass margin for finitely many caps. The outgoing normalization also gives
a necessary bound on the height variation in the intrinsic slab theorem.
-/

public section

noncomputable section

open Set
open scoped BigOperators ContDiff Matrix

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Vec" => Fin 6 → ℝ

/-- Corollary 6.4: Construct local cap evolutions from a smooth periodic scalar profile `U`
supplying the matched trace, using both its value and its fixed-height derivative. The common time
lies in the interval with the numerical outgoing reach budget. -/
theorem exists_seedBufferedLocalPatches_of_matchedScalarProfile
    {ι : Type*} [Fintype ι] (pole : ι → UnitSphere)
    (m : ℕ) (hm : 10 ≤ m) (mode : FiniteGraphNormalization)
    {ε α L δ J Rstart Kreach c : ℝ} (hε : 0 < ε)
    (hRstart : 1 ≤ Rstart) (hsmall : ε < (Rstart + 1)⁻¹)
    (hKreach : 0 ≤ Kreach) (hJ : 4 ≤ J) (hc : 0 < c) (Ω : Angles)
    (height reference U : Phys → ℝ)
    (hh : ContDiff ℝ ∞ height) (href : ContDiff ℝ ∞ reference)
    (hU : ContDiff ℝ ∞ U)
    (hhp : AcousticPhysicalPeriodic height) (hrp : AcousticPhysicalPeriodic reference)
    (hUp : AcousticPhysicalPeriodic U)
    (hrate : ∀ x, fderiv ℝ height x (1, (0, 0), 0) ≠ 0) :
    let a := ε ^ 2 * Rstart
    let Q := U - reference
    let potential : Phys → ℝ := fun x ↦
      (mode.potentialVariationScale ε)⁻¹ * Q (height x, x.2)
    let velocity : Phys → ℝ := fun x ↦
      (mode.velocityVariationScale ε)⁻¹ *
        (2 * fderiv ℝ Q (height x, x.2) (1, (0, 0), 0))
    (∀ (p y : UnitSphere) (θ : Angles), (y : Space) ∈ acousticSphericalCap p (1 / 2) →
      acousticPhysicalInitialPoint mode ε J Ω a height reference potential velocity p y θ ∈
        finiteAcousticPointDomain mode ε α L 0) →
    (∀ (p y : UnitSphere) (θ : Angles), (y : Space) ∈ acousticSphericalCap p (1 / 2) →
      ∀ z : Vec, c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ
        (Matrix.of (finiteAcousticPhysicalPointCoefficients mode ε α L δ 0
          (acousticPhysicalInitialPoint mode ε J Ω a height reference potential velocity p y θ)
          y).1 *ᵥ z)) →
    ∃ b μ : ℝ, a < b ∧ b ≤ 3 / 2 ∧ 0 < μ ∧
      ∃ A : ι → FiniteAcousticPatchEvolution mode hε.ne' α L δ 0 J Ω a (m - 5),
        (∀ i, b ≤ (A i).stop) ∧ (∀ i, μ ≤ (A i).margin) ∧
        (∀ i, (A i).region =
          {y : UnitSphere | (y : Space) ∈ acousticSphericalCap (pole i) (1 / 4)}) ∧
        (∀ i t (θ : Angles) (y : UnitSphere), y ∈ (A i).region →
          (A i).background t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
            acousticCapBackground (pole i) y
              (acousticPhysicalTensorBackground mode ε J Ω height reference (t, θ, y))) ∧
        (∀ i (θ : Angles) (y : UnitSphere), y ∈ (A i).region →
          (A i).initial (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
            acousticPhysicalInitialArray mode ε J Ω a potential velocity (θ, y)) ∧
        ∀ t ∈ Icc a b, outgoingReach Kreach ε Rstart t ≤ 4 * Kreach := by
  classical
  intro a Q potential velocity hdom hmass
  have hQ : ContDiff ℝ ∞ Q := hU.sub href
  have hQp : AcousticPhysicalPeriodic Q := by
    intro i x
    change U (x + acousticPhysicalAnglePeriod i) - reference (x + acousticPhysicalAnglePeriod i) =
      U x - reference x
    rw [hUp i x, hrp i x]
  have hsection : ContDiff ℝ ∞ (fun x : Phys ↦ (height x, x.2)) :=
    hh.prodMk contDiff_snd
  have hpot : ContDiff ℝ ∞ potential :=
    contDiff_const.mul (hQ.comp hsection)
  have hrad : ContDiff ℝ ∞ (fun x : Phys ↦ fderiv ℝ Q x (1, (0, 0), 0)) :=
    (hQ.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiff_const
  have hvel : ContDiff ℝ ∞ velocity :=
    contDiff_const.mul (contDiff_const.mul (hrad.comp hsection))
  have hshift (i : Fin 2) (x : Phys) :
      (height (x + acousticPhysicalAnglePeriod i), (x + acousticPhysicalAnglePeriod i).2) =
        (height x, x.2) + acousticPhysicalAnglePeriod i := by
    refine Prod.ext ?_ rfl
    simpa [acousticPhysicalAnglePeriod] using hhp i x
  have hpotp : AcousticPhysicalPeriodic potential := by
    intro i x
    dsimp only [potential]
    rw [hshift i x, hQp i (height x, x.2)]
  have hvelp : AcousticPhysicalPeriodic velocity := by
    intro i x
    dsimp only [velocity]
    rw [hshift i x, hQp.fderiv i (height x, x.2)]
  obtain ⟨g, charts, hg, hchart, hradius, _⟩ :=
    exists_finiteAcousticCharts_of_periodicScalarData mode hε.ne' J Ω α L δ a
      height reference potential velocity hh href hpot hvel hhp hrp hpotp hvelp hrate
      hdom c hc hmass
  have hlocal (i : ι) :=
    exists_acousticPatchEvolution_of_physicalChart (Ω := Ω) m hm hε.ne' hJ (charts (pole i))
  choose A _hcore hregion hbackground hinit using hlocal
  obtain ⟨τ, hτ, htime⟩ :=
    exists_pos_le_finite (Finset.univ : Finset ι) (fun i ↦ (A i).stop - a)
      (fun i _ ↦ sub_pos.mpr (A i).time_pos)
  obtain ⟨μ, hμ, hmargin⟩ :=
    exists_pos_le_finite (Finset.univ : Finset ι) (fun i ↦ (A i).margin)
      (fun i _ ↦ (A i).margin_pos)
  have hprod : ε * (Rstart + 1) < 1 :=
    (lt_div_iff₀ (show 0 < Rstart + 1 by linarith only [hRstart])).mp
      (by simpa only [one_div] using hsmall)
  have heR : ε * Rstart < 1 := by
    linarith only [hprod, hε]
  have he₁ : ε < 1 := by
    linarith only [hprod, mul_nonneg hε.le (zero_le_one.trans hRstart)]
  have haD : a < (3 / 2 : ℝ) := by
    have ha₁ : a < 1 := calc
      a = ε * (ε * Rstart) := by dsimp only [a]; ring
      _ < ε * 1 := mul_lt_mul_of_pos_left heR hε
      _ ≤ 1 := by simpa only [mul_one] using he₁.le
    linarith only [ha₁]
  let b := a + min ((3 / 2 : ℝ) - a) τ
  have hb : a < b :=
    lt_add_of_pos_right a (lt_min (sub_pos.mpr haD) hτ)
  have hbD : b ≤ 3 / 2 := by
    dsimp only [b]
    linarith only [min_le_left ((3 / 2 : ℝ) - a) τ]
  refine ⟨b, μ, hb, hbD, hμ, A, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    calc
      b ≤ a + τ := add_le_add le_rfl (min_le_right ((3 / 2 : ℝ) - a) τ)
      _ ≤ (A i).stop := by linarith only [htime i (Finset.mem_univ i)]
  · exact fun i ↦ hmargin i (Finset.mem_univ i)
  · intro i
    rw [hregion i, (hradius (pole i)).1]
  · intro i t θ y hy
    exact (hbackground i t θ y hy).trans (hchart (pole i) (t, θ, y))
  · intro i θ y hy
    exact (hinit i (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) hy).trans (hg θ y)
  · intro t ht
    exact outgoingReach_le_four_mul hKreach hε hRstart ht.1 (ht.2.trans hbD)

/-- Corollary 6.4: The symmetric completed mass controls its gradient block by testing with zero
potential and velocity. -/
theorem seedBuffered_modifiedMatrix_nonneg_of_mass
    (mode : FiniteGraphNormalization) (ε α L δ γ : ℝ) (p : FiniteAcousticPoint)
    {μ : ℝ} (hμ : 0 ≤ μ)
    (hmass : ∀ z : Vec, μ * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α L δ γ p).1 *ᵥ z)) :
    let P := acousticOuterPhysicalSignedPrincipal mode ε p.speed α L p.height
      (finiteAcousticPointJet mode ε γ p) p.shear (Matrix.of p.frame)
    let M := finiteGraphComplete (shiftedRotationKernel p.sphere) P.2.2
    let N := finiteGraphModifiedMatrix ε (mode.eta ε) P.1 (mode.b ε p.speed) P.2.1 M
    N.IsSymm ∧ ∀ q : Fin 4 → ℝ, 0 ≤ q ⬝ᵥ (N *ᵥ q) := by
  intro P M N
  have hP : P.2.2.IsSymm :=
    acoustic_outer_signed_principal_isSymm mode ε p.speed α L p.height
      (finiteAcousticPointJet mode ε γ p) p.shear (ε⁻¹ • Matrix.of p.frame)
  have hM : M.IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    simp only [M, finiteGraphComplete, Matrix.add_apply, Matrix.vecMulVec_apply, hP.apply i j,
      mul_comm (finiteGraphKernel (shiftedRotationKernel p.sphere) i)]
  refine ⟨finite_graph_modified_matrix_isSymm ε (mode.eta ε) P.1
    (mode.b ε p.speed) P.2.1 hM, ?_⟩
  intro q
  let z : Vec := Fin.cases 0 (Fin.cases 0 q)
  have hz := (mul_nonneg hμ (Finset.sum_nonneg (fun i (_ : i ∈ Finset.univ) ↦
    sq_nonneg (z i)))).trans (hmass z)
  change 0 ≤ z ⬝ᵥ (finiteGraphPotentialMass P.1 N *ᵥ z) at hz
  have hz₀ : z 0 = 0 := by
    simp only [z, Fin.cases_zero]
  have hz₁ : z 1 = 0 := by
    rw [show (1 : Fin 6) = (0 : Fin 5).succ from rfl]
    simp only [z, Fin.cases_succ, Fin.cases_zero]
  rw [finite_graph_potential_mass_quadratic, hz₀, hz₁] at hz
  simpa [z] using hz

/-- Corollary 6.4: The lower bound `1 / 2` for the speed `d_B` of the graphs, which follows from
Lemma 4.2(i), contradicts the clock coefficient bound used by the intrinsic slab when `0 < ε < 1 /
8`. -/
theorem not_seedBuffered_outgoingPrincipalBounds_of_heightRate
    {ε α L J γ C t : ℝ} (hε : ε ∈ Ioo (0 : ℝ) (1 / 8))
    (Ω θ : Angles) (pole y : UnitSphere) (height reference : Phys → ℝ) (u : Vec)
    (hspeed : 1 / 2 ≤ -(fderiv ℝ height (t, θ, y) (1, (0, 0), 0))) :
    ¬ FiniteAcousticOutgoingPrincipalBounds .outgoing ε α L γ C t
      (acousticCapBackground pole y
        (acousticPhysicalTensorBackground .outgoing ε J Ω height reference (t, θ, y)), u) := by
  intro h
  have hb := h.2.1
  change |-(fderiv ℝ height (t, θ, y) (1, (0, 0), 0)) / (2 * ε)| ≤ 2 at hb
  have hd : 0 < 2 * ε := mul_pos zero_lt_two hε.1
  rw [abs_div, abs_neg, abs_of_pos hd] at hb
  have hle := (div_le_iff₀ hd).mp hb
  have hneg := neg_le_abs (fderiv ℝ height (t, θ, y) (1, (0, 0), 0))
  linarith only [hspeed, hneg, hle, hε.2]

end NLW
