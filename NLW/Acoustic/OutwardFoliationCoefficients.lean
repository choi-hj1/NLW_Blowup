module

public import NLW.Acoustic.OutwardFoliationCartesian
public import NLW.Acoustic.OutwardFoliationSymbol
public import NLW.Acoustic.ShiftedCloseGraphGlue

import all NLW.Acoustic.OutwardFoliationSymbol
import all NLW.Acoustic.ShiftedCloseGraphGlue
import all NLW.Acoustic.TimeLineClosePerturbed
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Coefficients of the shifted operator in the slow variables

Section 6.5, Theorem 3(i). The shifted linearized operator at a base graph is a second order
operator in the orbit direction and the three space directions. Its coefficients are values of the
derivative of the scale-free jet map at the two-jet of the base. At admissible points, a `C^(k+2)`
base gives `C^k` coefficients. The coefficients have the same angle periods as the base.
-/

public section

noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Jet" => ℝ × (Fin 4 → ℝ) × (Fin 4 → Fin 4 → ℝ)
local notation "UnitJet" => Space × (Fin 4 → ℝ) × (Fin 4 → Fin 4 → ℝ)
local notation "rateST" => (fun i : Fin 4 ↦ Prod.fst (spacetimeBasisDirection i))

variable {α δ γ : ℝ} {rate : Angles} {base : Slow → ℝ}

/-- The first derivatives of the base in the four slow directions. -/
@[expose] def outwardFoliationGradient (rate : Angles) (base : Slow → ℝ) (z : Slow)
    (i : Fin 4) : ℝ :=
  fderiv ℝ base z (outwardFoliationDirection rate i)

/-- The set where the graph has positive slope and timelike gradient. -/
@[expose] def outwardFoliationAdmissible (rate : Angles) (base : Slow → ℝ) : Set Slow :=
  {z | 0 < 1 + outwardFoliationGradient rate base z 0 ∧
    0 < outwardFoliationMass z.2 (outwardFoliationGradient rate base z)}

private def outwardFoliationUnitJet (δ : ℝ) (rate : Angles) (base : Slow → ℝ) (z : Slow) :
    UnitJet :=
  (z.2, (shiftedCloseGraphJet δ rate 0 base z).2)

private def outwardFoliationLinear (α δ : ℝ) (rate : Angles) (base : Slow → ℝ) (z : Slow) :
    UnitJet →L[ℝ] ℝ :=
  fderiv ℝ (unitAcousticJetMap α δ) (outwardFoliationUnitJet δ rate base z)

private def outwardFoliationFirst (α δ : ℝ) (rate : Angles) (base : Slow → ℝ) (i : Fin 4)
    (z : Slow) : ℝ :=
  outwardFoliationLinear α δ rate base z (0, Pi.single i 1, 0)

private def outwardFoliationSecond (α δ : ℝ) (rate : Angles) (base : Slow → ℝ) (i j : Fin 4)
    (z : Slow) : ℝ :=
  outwardFoliationLinear α δ rate base z
    (0, 0, fun k l ↦ (Pi.single i 1 : Fin 4 → ℝ) k * (Pi.single j 1 : Fin 4 → ℝ) l)

/-- The symmetrized principal coefficients of the shifted operator. -/
def outwardFoliationPrincipal (α δ : ℝ) (rate : Angles) (base : Slow → ℝ) (i j : Fin 4)
    (z : Slow) : ℝ :=
  (outwardFoliationSecond α δ rate base i j z + outwardFoliationSecond α δ rate base j i z) / 2

/-- The first order coefficients of the shifted operator. -/
def outwardFoliationDrift (α δ γ : ℝ) (rate : Angles) (base : Slow → ℝ) (i : Fin 4)
    (z : Slow) : ℝ :=
  outwardFoliationFirst α δ rate base i z - γ * ∑ j, (spacetimeBasisDirection j).1 *
    (outwardFoliationSecond α δ rate base i j z + outwardFoliationSecond α δ rate base j i z)

/-- The zeroth order coefficient of the shifted operator. -/
def outwardFoliationPotential (α δ γ : ℝ) (rate : Angles) (base : Slow → ℝ) (z : Slow) : ℝ :=
  -(γ * ∑ i, (spacetimeBasisDirection i).1 * outwardFoliationFirst α δ rate base i z) +
    γ ^ 2 * ∑ i, ∑ j, (spacetimeBasisDirection i).1 * (spacetimeBasisDirection j).1 *
      outwardFoliationSecond α δ rate base i j z

theorem outwardFoliationPrincipal_symm (i j : Fin 4) (z : Slow) :
    outwardFoliationPrincipal α δ rate base i j z =
      outwardFoliationPrincipal α δ rate base j i z := by
  unfold outwardFoliationPrincipal
  ring

private theorem outwardFoliation_jet_gradient (z : Slow) :
    (shiftedCloseGraphJet δ rate 0 base z).2.1 = outwardFoliationGradient rate base z := by
  funext i
  simp [shiftedCloseGraphJet, shiftedCloseGraphField, outwardFoliationGradient,
    outwardFoliationDirection]

private theorem outwardFoliation_linear_apply (F : UnitJet →L[ℝ] ℝ) (P : Fin 4 → ℝ)
    (K : Fin 4 → Fin 4 → ℝ) : F (0, P, K) = (∑ i, P i * F (0, Pi.single i 1, 0)) +
      ∑ i, ∑ j, K i j * F (0, 0, fun k l ↦
        (Pi.single i 1 : Fin 4 → ℝ) k * (Pi.single j 1 : Fin 4 → ℝ) l) := by
  have h : ((0, P, K) : UnitJet) = (∑ i, P i • ((0, Pi.single i 1, 0) : UnitJet)) +
      ∑ i, ∑ j, K i j • ((0, 0, fun k l ↦
        (Pi.single i 1 : Fin 4 → ℝ) k * (Pi.single j 1 : Fin 4 → ℝ) l) : UnitJet) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [Prod.fst_sum]
    · funext k
      simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    · funext k l
      simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [h, map_add, map_sum, map_sum]
  simp only [map_sum, map_smul, smul_eq_mul]

private theorem outwardFoliation_fderiv_jet {z : Slow}
    (hz : z ∈ outwardFoliationAdmissible rate base) (dJ : Jet) :
    fderiv ℝ (graphTrialAcousticJetMap α δ (0, z.2)) (shiftedCloseGraphJet δ rate 0 base z) dJ =
      outwardFoliationLinear α δ rate base z (0, dJ.2.1, dJ.2.2) := by
  refine fderiv_graphTrialAcousticJetMap_eq_unit α δ (0, z.2) _ dJ ?_ ?_
  · rw [outwardFoliation_jet_gradient]
    exact hz.1.ne'
  · rw [outwardFoliation_jet_gradient]
    exact hz.2.ne'

private theorem outwardFoliationPrincipal_quadratic {z : Slow} (ξ : Fin 4 → ℝ) :
    ∑ i, ∑ j, outwardFoliationPrincipal α δ rate base i j z * ξ i * ξ j =
      fderiv ℝ (unitAcousticJetMap α δ) (z.2, outwardFoliationGradient rate base z,
        (shiftedCloseGraphJet δ rate 0 base z).2.2) (0, 0, fun i j ↦ ξ i * ξ j) := by
  rw [← outwardFoliation_jet_gradient (δ := δ), outwardFoliation_linear_apply]
  change _ = _ + ∑ i, ∑ j, ξ i * ξ j * outwardFoliationSecond α δ rate base i j z
  simp only [outwardFoliationPrincipal, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add,
    Fin.sum_univ_four]
  ring

/-- The principal coefficients as a quadratic form. -/
theorem exists_outwardFoliationPrincipal_quadratic (α δ : ℝ) (rate : Angles) (base : Slow → ℝ)
    (z : Slow) : ∃ K : Fin 4 → Fin 4 → ℝ, ∀ ξ : Fin 4 → ℝ,
      ∑ i, ∑ j, outwardFoliationPrincipal α δ rate base i j z * ξ i * ξ j =
        fderiv ℝ (unitAcousticJetMap α δ) (z.2, outwardFoliationGradient rate base z, K)
          (0, 0, fun i j ↦ ξ i * ξ j) :=
  ⟨_, fun ξ ↦ outwardFoliationPrincipal_quadratic ξ⟩

/-- The spacelike quantity of the foliation is the principal form on `dτ`. -/
theorem shiftedCloseGraphSymbol_eq_principal {τ : Slow → ℝ} {z : Slow}
    (hz : z ∈ outwardFoliationAdmissible rate base) (hbase : ContDiffAt ℝ 2 base z)
    (hτ : ContDiffAt ℝ 2 τ z) :
    shiftedCloseGraphSymbol α δ rate base τ z =
      ∑ i, ∑ j, outwardFoliationPrincipal α δ rate base i j z *
        outwardFoliationGradient rate τ z i * outwardFoliationGradient rate τ z j := by
  have hξ (i : Fin 4) : acousticFieldDeriv (trialChartDirection i)
      (graphTrialBallSlowSlice rate z.1 τ) (0, z.2) = outwardFoliationGradient rate τ z i := by
    have h := congrArg (fun J : Jet ↦ J.2.1 i) (shiftedCloseGraph_slice_jet 0 rate 0 hτ)
    simpa [trialDegreeJet, trialDegreeField, shiftedCloseGraphJet, shiftedCloseGraphField,
      outwardFoliationGradient, outwardFoliationDirection] using h
  unfold shiftedCloseGraphSymbol
  simp only [hξ]
  rw [shiftedCloseGraph_slice_jet δ rate 0 hbase, outwardFoliation_fderiv_jet hz,
    outwardFoliationPrincipal_quadratic, ← outwardFoliation_jet_gradient (δ := δ) (base := base)]
  rfl

/-- Section 6.5, Theorem 3(i): the shifted operator as a second order operator with explicit
coefficients in the slow directions. -/
theorem shiftedCloseGraphOperator_eq_coefficients {u : Slow → ℝ} {z : Slow}
    (hz : z ∈ outwardFoliationAdmissible rate base) (hbase : ContDiffAt ℝ 2 base z)
    (hu : ContDiffAt ℝ 2 u z) :
    shiftedCloseGraphOperator α δ γ rate base u z =
      (∑ i, ∑ j, outwardFoliationPrincipal α δ rate base i j z * fderiv ℝ
        (fun x ↦ fderiv ℝ u x (outwardFoliationDirection rate j)) z
          (outwardFoliationDirection rate i)) +
        (∑ i, outwardFoliationDrift α δ γ rate base i z *
          fderiv ℝ u z (outwardFoliationDirection rate i)) +
            outwardFoliationPotential α δ γ rate base z * u z := by
  let e (i : Fin 4) : Slow := outwardFoliationDirection rate i
  let t (i : Fin 4) : ℝ := (spacetimeBasisDirection i).1
  let D (i j : Fin 4) : ℝ := fderiv ℝ (fun x ↦ fderiv ℝ u x (e j)) z (e i)
  have hd : DifferentiableAt ℝ (fderiv ℝ u) z :=
    (hu.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hu1 : DifferentiableAt ℝ u z := hu.differentiableAt (by simp)
  have hdj (j : Fin 4) : HasFDerivAt (fun x ↦ fderiv ℝ u x (e j))
      ((ContinuousLinearMap.apply ℝ ℝ (e j)).comp (fderiv ℝ (fderiv ℝ u) z)) z :=
    (ContinuousLinearMap.apply ℝ ℝ (e j)).hasFDerivAt.comp z hd.hasFDerivAt
  have hD (i j : Fin 4) : D i j = D j i := by
    change fderiv ℝ (fun x ↦ fderiv ℝ u x (e j)) z (e i) =
      fderiv ℝ (fun x ↦ fderiv ℝ u x (e i)) z (e j)
    rw [(hdj j).fderiv, (hdj i).fderiv]
    exact (hu.isSymmSndFDerivAt (by simp)) (e i) (e j)
  have hfst (i : Fin 4) : (shiftedCloseGraphJet γ rate 1 u z).2.1 i =
      fderiv ℝ u z (e i) - γ * t i * u z := by
    simp [shiftedCloseGraphJet, shiftedCloseGraphField, e, t, outwardFoliationDirection]
  have hsnd (i j : Fin 4) : (shiftedCloseGraphJet γ rate 1 u z).2.2 i j =
      D i j - γ * t j * fderiv ℝ u z (e i) - γ * t i * (fderiv ℝ u z (e j) - γ * t j * u z) := by
    have h : fderiv ℝ (shiftedCloseGraphField γ rate 1 j u) z (e i) =
        D i j - γ * t j * fderiv ℝ u z (e i) := by
      have h₁ : shiftedCloseGraphField γ rate 1 j u =
          fun x ↦ fderiv ℝ u x (e j) - γ * t j * u x := by
        funext x
        simp [shiftedCloseGraphField, e, t, outwardFoliationDirection]
      have h₂ : HasFDerivAt (fun x ↦ fderiv ℝ u x (e j) - γ * t j * u x)
          (fderiv ℝ (fun x ↦ fderiv ℝ u x (e j)) z - (γ * t j) • fderiv ℝ u z) z :=
        (hdj j).differentiableAt.hasFDerivAt.sub (hu1.hasFDerivAt.const_mul (γ * t j))
      rw [h₁, h₂.fderiv]
      rfl
    change shiftedCloseGraphField γ rate 1 i (shiftedCloseGraphField γ rate 1 j u) z = _
    have h₂ : shiftedCloseGraphField γ rate 1 i (shiftedCloseGraphField γ rate 1 j u) z =
        fderiv ℝ (shiftedCloseGraphField γ rate 1 j u) z (e i) -
          γ * t i * shiftedCloseGraphField γ rate 1 j u z := by
      simp only [shiftedCloseGraphField, Nat.cast_one, one_mul]
      rfl
    rw [h₂, h]
    congr 2
    exact hfst j
  unfold shiftedCloseGraphOperator graphTrialShiftedPhaseLinearization
  rw [shiftedCloseGraph_slice_jet δ rate 0 hbase, shiftedCloseGraph_slice_jet γ rate 1 hu,
    outwardFoliation_fderiv_jet hz, outwardFoliation_linear_apply]
  change (∑ i, _ * outwardFoliationFirst α δ rate base i z) +
    (∑ i, ∑ j, _ * outwardFoliationSecond α δ rate base i j z) =
      (∑ i, ∑ j, outwardFoliationPrincipal α δ rate base i j z * D i j) +
        (∑ i, outwardFoliationDrift α δ γ rate base i z * fderiv ℝ u z (e i)) + _
  simp only [hfst, hsnd, outwardFoliationPrincipal, outwardFoliationDrift,
    outwardFoliationPotential]
  change _ = _ + (∑ i, (_ - γ * ∑ j, t j * _) * _) + (-(γ * ∑ i, t i * _) +
    γ ^ 2 * ∑ i, ∑ j, t i * t j * _) * u z
  generalize outwardFoliationFirst α δ rate base = F
  generalize outwardFoliationSecond α δ rate base = G
  simp only [Fin.sum_univ_four, hD 1 0, hD 2 0, hD 3 0, hD 2 1, hD 3 1, hD 3 2]
  ring

/-- The base graph of class `C^(k+2)` gives a linearization of class `C^k`. -/
private theorem contDiffAt_outwardFoliationLinear {k : ℕ} {z : Slow}
    (hz : z ∈ outwardFoliationAdmissible rate base) (hbase : ContDiffAt ℝ (k + 2 : ℕ) base z) :
    ContDiffAt ℝ k (outwardFoliationLinear α δ rate base) z := by
  have hA : AnalyticAt ℝ (unitAcousticJetMap α δ) (outwardFoliationUnitJet δ rate base z) := by
    refine analyticAt_unitAcousticJetMap α δ ?_ ?_
    · change 1 + (shiftedCloseGraphJet δ rate 0 base z).2.1 0 ≠ 0
      rw [outwardFoliation_jet_gradient]
      exact hz.1.ne'
    · change outwardFoliationMass z.2 (shiftedCloseGraphJet δ rate 0 base z).2.1 ≠ 0
      rw [outwardFoliation_jet_gradient]
      exact hz.2.ne'
  exact ContDiffAt.comp z (hA.fderiv.contDiffAt (n := (k : ℕ∞ω)))
    (contDiffAt_snd.prodMk (shiftedCloseGraphJet_contDiffAt hbase).snd)

/-- Regularity of the three groups of coefficients. -/
theorem contDiffAt_outwardFoliation_coefficients {k : ℕ} {z : Slow}
    (hz : z ∈ outwardFoliationAdmissible rate base) (hbase : ContDiffAt ℝ (k + 2 : ℕ) base z) :
    (∀ i j, ContDiffAt ℝ k (outwardFoliationPrincipal α δ rate base i j) z) ∧
      (∀ i, ContDiffAt ℝ k (outwardFoliationDrift α δ γ rate base i) z) ∧
        ContDiffAt ℝ k (outwardFoliationPotential α δ γ rate base) z := by
  have hL := contDiffAt_outwardFoliationLinear (α := α) (δ := δ) hz hbase
  have hF (i : Fin 4) : ContDiffAt ℝ k (outwardFoliationFirst α δ rate base i) z :=
    hL.clm_apply contDiffAt_const
  have hG (i j : Fin 4) : ContDiffAt ℝ k (outwardFoliationSecond α δ rate base i j) z :=
    hL.clm_apply contDiffAt_const
  refine ⟨fun i j ↦ ((hG i j).add (hG j i)).div_const _, fun i ↦ (hF i).sub
    (contDiffAt_const.mul (ContDiffAt.sum fun j _ ↦ contDiffAt_const.mul
      ((hG i j).add (hG j i)))), ?_⟩
  exact (contDiffAt_const.mul (ContDiffAt.sum fun i _ ↦ contDiffAt_const.mul (hF i))).neg.add
    (contDiffAt_const.mul (ContDiffAt.sum fun i _ ↦ ContDiffAt.sum fun j _ ↦
      contDiffAt_const.mul (hG i j)))

private theorem periodic_outwardFoliationField {q : ℕ} {i : Fin 4} {u : Slow → ℝ} {d : Slow}
    (hu : Periodic u d) : Periodic (shiftedCloseGraphField γ rate q i u) d := fun z ↦ by
  have h : fderiv ℝ u (z + d) = fderiv ℝ u z := by
    rw [← fderiv_comp_add_right]
    exact congrArg (fun f ↦ fderiv ℝ f z) (funext hu)
  simp only [shiftedCloseGraphField, h, hu z]

theorem periodic_outwardFoliationGradient {d : Slow} (hbase : Periodic base d) :
    Periodic (outwardFoliationGradient rate base) d := fun z ↦ by
  funext i
  have h : fderiv ℝ base (z + d) = fderiv ℝ base z := by
    rw [← fderiv_comp_add_right]
    exact congrArg (fun f ↦ fderiv ℝ f z) (funext hbase)
  simp only [outwardFoliationGradient, h]

/-- The coefficients have the angle periods of the base. -/
theorem periodic_outwardFoliation_coefficients {d : Angles} (hbase : Periodic base (d, 0)) :
    (∀ i j, Periodic (outwardFoliationPrincipal α δ rate base i j) (d, 0)) ∧
      (∀ i, Periodic (outwardFoliationDrift α δ γ rate base i) (d, 0)) ∧
        Periodic (outwardFoliationPotential α δ γ rate base) (d, 0) := by
  have hL : Periodic (outwardFoliationLinear α δ rate base) (d, 0) := fun z ↦ by
    have hJ : outwardFoliationUnitJet δ rate base (z + (d, 0)) =
        outwardFoliationUnitJet δ rate base z := by
      refine Prod.ext (by simp [outwardFoliationUnitJet]) (Prod.ext (funext fun i ↦ ?_)
        (funext fun i ↦ funext fun j ↦ ?_))
      · exact periodic_outwardFoliationField hbase z
      · exact periodic_outwardFoliationField (periodic_outwardFoliationField hbase) z
    simp only [outwardFoliationLinear, hJ]
  have hF (i : Fin 4) : Periodic (outwardFoliationFirst α δ rate base i) (d, 0) := fun z ↦ by
    simp only [outwardFoliationFirst, hL z]
  have hG (i j : Fin 4) : Periodic (outwardFoliationSecond α δ rate base i j) (d, 0) := fun z ↦ by
    simp only [outwardFoliationSecond, hL z]
  exact ⟨fun i j z ↦ by simp only [outwardFoliationPrincipal, hG _ _ z],
    fun i z ↦ by simp only [outwardFoliationDrift, hF _ z, hG _ _ z],
    fun z ↦ by simp only [outwardFoliationPotential, hF _ z, hG _ _ z]⟩

end NLW
