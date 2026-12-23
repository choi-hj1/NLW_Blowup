module

public import NLW.Acoustic.OuterExactGerm
public import NLW.Acoustic.OuterExactPhaseSolution
import all NLW.Acoustic.OuterExactGerm
import all NLW.Acoustic.OuterExactPullback
import all NLW.Acoustic.OuterExactReadout
import all NLW.Acoustic.OuterExactHandover
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.FiniteFlowCharts
import all NLW.Acoustic.FinitePhysicalTensorSolution
import all NLW.Acoustic.FinitePhysicalFrames
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The words of the transition array on a graph

Section 6.3, the differences on the initial surface. The array of a phase relative to the transition
comparison is a linear expression in the restrictions to the graph of the difference `w`, of `∂_κ w`
and of the tangential derivatives of the first one. The powers of `ε` are those of the normalization
`transition`. The tangential words of the array through order `k` are thus bounded by the
derivatives of `w` at fixed height through order `k + 1`, at the cost of `ε ^ (-4)`. The bound is
proved in `NLW.Acoustic.OuterExactSeedData`; this file contains the lemmas on the array and on
linear maps.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Matrix Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Vec" => Fin 6 → ℝ
local notation "MixedLetter" => AcousticMixedLetter
local notation "L" => ShiftedAcousticTangentialLetter
local notation "Phys" => AcousticPhysicalSectionPoint

variable {W W' : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup W']
  [NormedSpace ℝ W'] {J : ℝ}

theorem outerExactWord_clm_germ (T : W →L[ℝ] W') {F : Phys → W} {n : ℕ} {q : Phys}
    (hF : ContDiffAt ℝ n F q) (w : List MixedLetter) (hw : w.length ≤ n) :
    dampingAmbientWord J (fun z ↦ T (F z)) w =ᶠ[𝓝 q] fun z ↦ T (dampingAmbientWord J F w z) := by
  induction w with
  | nil => exact Eventually.of_forall fun _ ↦ rfl
  | cons j w ih =>
    have hw' : w.length + 1 ≤ n := by simpa only [List.length_cons] using hw
    filter_upwards [(ih (by omega)).fderiv (𝕜 := ℝ), eventually_differentiableAt_word hF w hw']
      with z hz h₁
    simp only [dampingAmbientWord, hz]
    exact congrArg (fun A : Phys →L[ℝ] W' ↦ A (dampingVelocity J j z))
      (T.hasFDerivAt.comp z h₁.hasFDerivAt).fderiv

private theorem outerExactWord_sum_germ {ι : Type*} (s : Finset ι) {F : ι → Phys → W} {n : ℕ}
    {q : Phys} (hF : ∀ i, ContDiffAt ℝ n (F i) q) (w : List MixedLetter) (hw : w.length ≤ n) :
    dampingAmbientWord J (fun z ↦ ∑ i ∈ s, F i z) w =ᶠ[𝓝 q]
      fun z ↦ ∑ i ∈ s, dampingAmbientWord J (F i) w z := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine Eventually.of_forall fun z ↦ ?_
    have h := outerExactWord_clm (J := J) (0 : ℝ →L[ℝ] W) (F := fun _ : Phys ↦ (0 : ℝ))
      contDiff_const w
    simp only [zero_apply] at h
    exact congrFun h z
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    refine (outerExactWord_add_germ (hF i) (ContDiffAt.sum fun k _ ↦ hF k) w hw).trans ?_
    filter_upwards [ih] with z hz
    rw [hz]

/-- The coefficients of the transition array: of the difference, of its derivative in the
height, and of its tangential derivatives, on the graph. -/
private def seedVec₀ (ε : ℝ) : Vec := Pi.single 0 (ε ^ 4)⁻¹

private def seedVec₁ (ε : ℝ) : Vec := Pi.single 1 ((-ε ^ 2)⁻¹ * 2)

private def seedVecL (ε : ℝ) (Ω : Angles) : L → Vec
  | .inl i => (if i = 0 then Ω.1 else Ω.2) •
      (Pi.single 1 (ε ^ 5 * (ε ^ 4)⁻¹) + Pi.single 2 (ε ^ 2 * (ε ^ 4)⁻¹))
  | .inr j => Pi.single j.succ.succ.succ (ε ^ 4)⁻¹

/-- The array of a phase relative to the transition comparison, on the graphs. -/
private theorem seed_state_eq {ε : ℝ} {Ω : Angles} {hgt U ref : Phys → ℝ} (hh : ContDiff ℝ ∞ hgt)
    (hr : ContDiff ℝ ∞ ref) {e : Phys} (hU : ContDiffAt ℝ 1 U (hgt e, e.2)) :
    outerExactState .transition ε J Ω hgt U ref e =
      outerExactRestrict hgt (fun z ↦ U z - ref z) e • seedVec₀ ε +
        (outerExactRestrict hgt (dampingAmbientWord J (fun z ↦ U z - ref z) [none]) e • seedVec₁ ε +
          ∑ l : L, dampingAmbientWord J (outerExactRestrict hgt (fun z ↦ U z - ref z)) [some l] e •
            seedVecL ε Ω l) := by
  let w : Phys → ℝ := fun z ↦ U z - ref z
  let F := outerExactRestrict hgt w
  have hw : DifferentiableAt ℝ w (hgt e, e.2) :=
    (hU.differentiableAt (by simp)).sub (hr.differentiable (by simp) _)
  have hF : DifferentiableAt ℝ F e :=
    DifferentiableAt.comp (g := w) (f := fun z : Phys ↦ ((hgt z, z.2) : Phys)) e hw
      ((hh.differentiable (by simp) e).prodMk differentiableAt_snd)
  let D (l : L) : ℝ := dampingAmbientWord J F [some l] e
  have hpot : fderiv ℝ (outerExactPotential .transition ε hgt U ref) e =
      (ε ^ 4)⁻¹ • fderiv ℝ F e := (hF.hasFDerivAt.const_mul (ε ^ 4)⁻¹).fderiv
  have hrot (j : Fin 3) : acousticPhysicalSectionGradient J Ω
      (outerExactPotential .transition ε hgt U ref) e j.succ = (ε ^ 4)⁻¹ * D (.inr j) := by
    simp only [acousticPhysicalSectionGradient, hpot, smul_apply, smul_eq_mul]
    rfl
  have hclock : acousticPhysicalSectionGradient J Ω
      (outerExactPotential .transition ε hgt U ref) e 0 =
        (ε ^ 4)⁻¹ * (Ω.1 * D (.inl 0) + Ω.2 * D (.inl 1)) := by
    have hv : ((0, Ω, 0) : Phys) = Ω.1 • ((0, ((1, 0), 0)) : Phys) + Ω.2 • ((0, ((0, 1), 0)) : Phys) := by
      ext <;> simp
    simp only [acousticPhysicalSectionGradient, hpot, smul_apply, smul_eq_mul]
    change (ε ^ 4)⁻¹ * fderiv ℝ F e (0, Ω, 0) = _
    rw [hv, map_add, map_smul, map_smul]
    rfl
  have hvel : outerExactVelocity .transition ε hgt U ref e =
      (-ε ^ 2)⁻¹ * (2 * dampingAmbientWord J w [none] (hgt e, e.2)) := rfl
  have hstate : outerExactState .transition ε J Ω hgt U ref e =
      Fin.cases ((ε ^ 4)⁻¹ * F e) (Fin.cases (outerExactVelocity .transition ε hgt U ref e + ε ^ 5 *
        acousticPhysicalSectionGradient J Ω (outerExactPotential .transition ε hgt U ref) e 0)
        (fun i ↦ finiteGraphWeight ε i * acousticPhysicalSectionGradient J Ω
          (outerExactPotential .transition ε hgt U ref) e i)) := rfl
  rw [hstate, hvel, hclock]
  change _ = F e • seedVec₀ ε + (dampingAmbientWord J w [none] (hgt e, e.2) • seedVec₁ ε +
    ∑ l : L, D l • seedVecL ε Ω l)
  rw [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_three]
  funext i
  refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun j ↦ ?_) i) i) i
  · simp [seedVec₀, seedVec₁, seedVecL]
    ring
  · change (-ε ^ 2)⁻¹ * (2 * dampingAmbientWord J w [none] (hgt e, e.2)) +
      ε ^ 5 * ((ε ^ 4)⁻¹ * (Ω.1 * D (.inl 0) + Ω.2 * D (.inl 1))) = _
    simp [seedVec₀, seedVec₁, seedVecL]
    ring
  · refine (congrArg (finiteGraphWeight ε 0 * ·) hclock).trans ?_
    simp [seedVec₀, seedVec₁, seedVecL, finiteGraphWeight]
    ring
  · refine (congrArg (finiteGraphWeight ε j.succ * ·) (hrot j)).trans ?_
    fin_cases j <;> simp [seedVec₀, seedVec₁, seedVecL, finiteGraphWeight] <;> ring

end NLW
