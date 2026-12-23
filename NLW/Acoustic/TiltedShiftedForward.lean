module

public import NLW.Acoustic.OutwardFoliationForward
public import NLW.Acoustic.TiltedShiftedScalar
public import NLW.Acoustic.TiltedShiftedSolves
import all NLW.Acoustic.OutwardFoliationForward

/-! # The shifted forward problem from a tilted graph

(4.8), Lemma 6.5 and Theorem 3(i). The interior solution is exact only above a tilted graph `κ =
B(s)` of height larger than one, where round spheres are not yet spacelike. The evolution therefore
starts on a level of a time function `τ` whose levels are tilted graphs first and round spheres near
and beyond the light cone. This module solves the forward problem of the shifted linearization on
such a foliation, and proves conditional, per-source `GraphJoinShiftedSolves` at a fixed base and
shift from an interior solver satisfying the true equation only for tests in a ball inside the
region of exactness. Linearity of the solution in the source and bounds uniform in both small shifts
are not proved here. That the levels are spacelike is a hypothesis here.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set TemperedDistribution LineDeriv
open scoped BigOperators ContDiff ENNReal InnerProductSpace Topology SchwartzMap LineDeriv

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Index" => Option (Fin 3)
local notation "Order" => {n : ℕ // 3 ≤ n ∧ n ≤ 200}
local notation "Coord" => EuclideanSpace ℝ (Fin 5)

/-- The principal form of the shifted operator on `dτ`, as a function. -/
private def tiltedShiftedForm (α δ : ℝ) (rate : Angles) (base τ : Slow → ℝ) (z : Slow) : ℝ :=
  ∑ i, ∑ j, outwardFoliationPrincipal α δ rate base i j z * outwardFoliationGradient rate τ z i *
    outwardFoliationGradient rate τ z j

private theorem isOpen_tiltedShifted_region {α δ : ℝ} {rate : Angles} {base τ : Slow → ℝ}
    (hbase : ContDiff ℝ 2 base) (hτ : ContDiff ℝ 1 τ) :
    IsOpen {z | z ∈ outwardFoliationAdmissible rate base ∧
      tiltedShiftedForm α δ rate base τ z < 0} := by
  have hAdm : IsOpen (outwardFoliationAdmissible rate base) :=
    isOpen_outwardFoliationAdmissible (hbase.of_le (by norm_num))
  have hgrad (i : Fin 4) : Continuous fun z ↦ outwardFoliationGradient rate τ z i :=
    (hτ.continuous_fderiv (by simp)).clm_apply continuous_const
  refine isOpen_iff_mem_nhds.mpr fun z hz ↦ ?_
  have hc : ContinuousAt (tiltedShiftedForm α δ rate base τ) z :=
    tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦
      ((((contDiffAt_outwardFoliation_coefficients (α := α) (δ := δ) (γ := 0) (k := 0) hz.1
        hbase.contDiffAt).1 i j).continuousAt).mul (hgrad i).continuousAt).mul
          (hgrad j).continuousAt
  filter_upwards [hAdm.mem_nhds hz.1, hc.eventually_lt_const hz.2] with x h₁ h₂
  exact ⟨h₁, h₂⟩

private theorem periodic_tiltedShifted_region {α δ : ℝ} {rate : Angles} {base τ : Slow → ℝ}
    {d : Angles} (hbase : Periodic base (d, 0)) (hτ : Periodic τ (d, 0)) :
    Periodic (fun z ↦ z ∈ {z | z ∈ outwardFoliationAdmissible rate base ∧
      tiltedShiftedForm α δ rate base τ z < 0}) (d, 0) := fun z ↦ by
  have h₁ : (z + (d, 0) ∈ outwardFoliationAdmissible rate base) =
      (z ∈ outwardFoliationAdmissible rate base) := by
    simp only [outwardFoliationAdmissible, mem_ofPred_eq,
      periodic_outwardFoliationGradient hbase z, Prod.snd_add, add_zero]
  have h₂ : tiltedShiftedForm α δ rate base τ (z + (d, 0)) =
      tiltedShiftedForm α δ rate base τ z := by
    simp only [tiltedShiftedForm, periodic_outwardFoliationGradient hτ z,
      (periodic_outwardFoliation_coefficients (α := α) (δ := δ) (γ := 0) (rate := rate)
        hbase).1 _ _ z]
  simp only [mem_ofPred_eq, h₁, h₂]

/-- Lemma 6.5 and Theorem 3(i). For a time function with the geometry `TiltedRadii` and a base of
class `C^(k+2)` with positive slope and timelike gradient on the closed target ball, the forward
problem with zero data on the level `τ = a` is solvable, with a loss of five derivatives. The levels
of `τ` need not be spheres. That they are spacelike with margin `μ₀` is the premise inside
`ShiftedCloseGraphForwardSolve`. -/
theorem TiltedRadii.shiftedCloseGraphForwardSolve {α δ γ : ℝ} {rate : Angles}
    {base τ : Slow → ℝ} {r₀ ρ₀ S' S σ a a' R μ₀ : ℝ} {k m : ℕ}
    (H : TiltedRadii τ r₀ ρ₀ S' S σ a a') (hμ₀ : 0 < μ₀) (hR : 1 ≤ R) (hk : 7 ≤ k)
    (hmk : m + 5 ≤ k) (hbase : ContDiff ℝ (k + 2 : ℕ) base)
    (hbase₁ : Periodic base ((1, 0), 0)) (hbase₂ : Periodic base ((0, 1), 0))
    (hadm : ∀ z : Slow, ‖z.2‖ ≤ R → z ∈ outwardFoliationAdmissible rate base) :
    ShiftedCloseGraphForwardSolve α δ γ rate base τ r₀ a R μ₀ k m := by
  intro hspace g hg hg₁ hg₂ hg0
  have hbase2 : ContDiff ℝ 2 base := hbase.of_le (by exact_mod_cast (show 2 ≤ k + 2 by omega))
  have hcoeff {z : Slow} (hz : z ∈ outwardFoliationAdmissible rate base) :=
    contDiffAt_outwardFoliation_coefficients (α := α) (δ := δ) (γ := γ) (k := k) hz
      hbase.contDiffAt
  let G : Set Slow := {z | z ∈ outwardFoliationAdmissible rate base ∧
    tiltedShiftedForm α δ rate base τ z < 0}
  have hGsub (z : Slow) (hz₁ : a ≤ τ z) (hz₂ : ‖z.2‖ ≤ R) : z ∈ G := by
    have hzρ : ρ₀ < ‖z.2‖ := lt_of_not_ge fun hle ↦ (H.inside z hle).not_ge hz₁
    have h := hspace.symbol_neg hμ₀ (H.radii.2.1.trans hzρ) hz₂ hz₁
    rw [shiftedCloseGraphSymbol_eq_principal (hadm z hz₂) hbase2.contDiffAt
      (contDiff_infty.mp H.smooth 2).contDiffAt] at h
    exact ⟨hadm z hz₂, h⟩
  obtain ⟨R', hR', v, hreg, hvper, hv0, hveq⟩ := H.exists_tiltedShifted_scalar (rate := rate)
    (a := outwardFoliationPrincipal α δ rate base) (b := outwardFoliationDrift α δ γ rate base)
    (c := outwardFoliationPotential α δ γ rate base) (g := g) (G := G) hk hR
    (isOpen_tiltedShifted_region hbase2 (H.smooth.of_le (by exact_mod_cast le_top)))
    (periodic_tiltedShifted_region hbase₁ H.periodic₁)
    (periodic_tiltedShifted_region hbase₂ H.periodic₂) hGsub
    (fun i j z hz ↦ (hcoeff hz.1).1 i j) (fun i z hz ↦ (hcoeff hz.1).2.1 i)
    (fun z hz ↦ (hcoeff hz.1).2.2) hg
    (fun d hd ↦ by
      rcases hd with rfl | rfl
      · obtain ⟨p₁, p₂, p₃⟩ := periodic_outwardFoliation_coefficients (α := α) (δ := δ) (γ := γ)
          (rate := rate) hbase₁
        exact ⟨p₁, p₂, p₃, hg₁⟩
      · obtain ⟨p₁, p₂, p₃⟩ := periodic_outwardFoliation_coefficients (α := α) (δ := δ) (γ := γ)
          (rate := rate) hbase₂
        exact ⟨p₁, p₂, p₃, hg₂⟩)
    (fun z i j ↦ outwardFoliationPrincipal_symm i j z) (fun z hz ↦ hz.2)
    (fun z hz w hw ↦ by
      obtain ⟨K, hK⟩ := exists_outwardFoliationPrincipal_quadratic α δ rate base z
      exact outwardFoliation_energy_pos hz.1.1 hz.1.2
        (A := fun i j ↦ outwardFoliationPrincipal α δ rate base i j z)
        (fun i j ↦ outwardFoliationPrincipal_symm i j z) hK hz.2 hw)
    hg0
  refine ⟨R', hR', v, fun z hz ↦ (hreg m hmk z hz.2).contDiffWithinAt, hvper _ (by simp),
    hvper _ (by simp), hv0, fun z hz₁ hz₂ ↦ ?_⟩
  rcases lt_or_ge (τ z) a with hz | hz
  · rw [hg0 z hz]
    refine shiftedCloseGraphOperator_eq_zero ?_
    filter_upwards [(isOpen_lt H.smooth.continuous continuous_const).mem_nhds hz] with x hx
    exact hv0 x hx
  · rw [shiftedCloseGraphOperator_eq_coefficients (hadm z hz₂) hbase2.contDiffAt
      (hreg 2 (by omega) z (hz₂.trans_lt hR'))]
    exact hveq z hz hz₂

/-- Theorem 3(i), with unit angle periods. Shifted solves for a base satisfying
`GraphJoinBaseInputs`, from an interior solver which satisfies the weak equation only for tests
supported in the cylinder of radius `ρ`, and whose Sobolev words of length at most `m + 11` are
locally square integrable there. The time function has the geometry `TiltedRadii`. Its levels above
`a` are spacelike with a positive margin. The similarity ball of radius `S < 1` containing the
initial graph is the image of a hyperboloidal ball of radius smaller than `ρ`. The radius `S` need
not lie in the collar at the light cone where round spheres are spacelike. Beyond the cylinder of
radius `ρ` the coefficient array `A` is a zero reference array. It is not seen by the tests. -/
theorem GraphJoinBaseInputs.shiftedSolves_of_tiltedInterior {p : ℕ}
    (hp : conditionalBlowupThreshold ≤ p) {R δ εb r₀ ρ₀ S' S σ a a' μ₀ ρ R₀ : ℝ} (rate : Angles)
    (base τ : Slow → ℝ) (e : OrthonormalBasis (Fin 3) ℝ Space)
    (hbase : GraphJoinBaseInputs p rate 1 1 δ R εb base)
    (hgeom : TiltedRadii τ r₀ ρ₀ S' S σ a a') (hμ₀ : 0 < μ₀)
    (hspace : ShiftedCloseGraphSpacelike (2 / ((p : ℝ) - 1)) δ rate base τ r₀ a R μ₀)
    (hρ : S / √(1 - S ^ 2) < ρ) (hρR₀ : ρ < R₀) :
    let g₀ := hyperboloidBaseGraph base
    let m := fun n : Order ↦ trialPhaseBallOrder (n.val - 1)
    let dirs := shiftedPeriodicEnergyDirection rate e
    let W : Set Slow := univ ×ˢ ball (0 : Space) ρ
    let U := conditionalBlowupSlowEquiv ⁻¹' W
    let periods : Set Slow := (fun t : Angles ↦ (t, (0 : Space))) '' {(1, 0), (0, 1)}
    let src : Order → (Slow → ℝ) → Lp ℝ 2 (periodicEnergyMeasure R₀) :=
      fun _ b ↦ shiftedCloseSource R₀ (shiftedOrderChartWeightedSource rate e g₀ b)
    let A : Order → PeriodicEnergyCoefficients Index R₀ :=
      fun n i j ↦ (hbase.memLp_shiftedCloseGraphArray e ρ R₀ n i j).toLp _
    ∀ (G : Order → Lp ℝ 2 (periodicEnergyMeasure R₀) →L[ℝ]
        (periodicDirichletEnergy dirs R₀ : Type _))
      (_hG : ∀ n s, ∀ v ∈ periodicLocalTests ρ R₀,
        periodicEnergyForm dirs R₀ (A n) (G n s) (periodicDirichletCoreInclusion dirs R₀ v) =
          periodicEnergySourceTest dirs R₀ s (periodicDirichletCoreInclusion dirs R₀ v))
      (_hwords : ∀ n b B, 0 ≤ B → TrialSlowJets periods (trialWaveBallOrder n.val) b B →
        ∀ x ∈ U, ∃ (V : Set Coord) (v : Lp ℂ 2 volume)
          (basis : OrthonormalBasis (Fin 5) ℝ Coord)
          (D : Option (Fin 4) → Coord) (idx : Fin 5 → Option (Fin 4)),
          IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
          v =ᵐ[volume.restrict V] (fun y ↦
            (((G n (src n b)).val none) (periodicEnergyCover (conditionalBlowupSlowEquiv y)) : ℂ)) ∧
          (∀ j, basis j = D (idx j)) ∧
          ∀ w, w.length ≤ m n + 11 →
            MemSobolev 0 2 (shiftedWeakWord D w (v : 𝓢'(Coord, ℂ)))),
      GraphJoinShiftedSolves p rate 1 1 δ R base := by
  intro g₀ m dirs W U periods src A G hG hwords
  obtain ⟨hr₀, hr₀ρ, hρS', hS'S, hS1, -, -⟩ := hgeom.radii
  have hper := hbase.2.2.2.2.2.2.1
  refine graphJoinShiftedSolves_of_baseInputs_graph_localWeak hp rate base τ e hbase
    hr₀ρ (hr₀.trans hr₀ρ) hρS' hS'S hS1 hρ hρR₀.le hgeom.levels.2 hgeom.smooth hgeom.periodic₁
    hgeom.periodic₂ hgeom.inside hgeom.outside hspace G hG hwords fun n ↦ ?_
  have hn := n.property
  refine hgeom.shiftedCloseGraphForwardSolve hμ₀ hbase.one_lt_radius.le ?_ le_rfl
    (hbase.2.2.2.2.2.1.of_le ?_) (hper _ (by simp)) (hper _ (by simp))
    hbase.mem_outwardFoliationAdmissible
  · change 7 ≤ trialPhaseBallOrder (n.val - 1) + 5
    unfold trialPhaseBallOrder trialWaveBallOrder
    omega
  · have h : trialPhaseBallOrder (n.val - 1) + 5 + 2 ≤ trialWaveBallOrder 2 + 3 := by
      unfold trialPhaseBallOrder trialWaveBallOrder
      omega
    exact_mod_cast h

end NLW
