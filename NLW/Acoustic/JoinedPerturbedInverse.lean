module

public import NLW.Radial.JoinedPhysicalModalEquation
public import NLW.Radial.JoinedPerturbationAssembly

import all NLW.Radial.JoinedPerturbationAssembly

import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Tactic.Linarith

/-! # Neumann correction on the joined physical source space

The series is taken in the endomorphisms of the source space, so that each
iterate is measured in the same ball and shell norms. The unperturbed solver
then puts the sum in the weak derivative graph with homogeneous exterior trace.
-/

public section

namespace NLW

private theorem neumann_half {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] (T : X →L[ℝ] X) (hT : ‖T‖ ≤ 1 / 2) :
    let N := ∑' n : ℕ, T ^ n
    (1 - T) * N = 1 ∧ N * (1 - T) = 1 ∧ ‖N‖ ≤ 2 := by
  have ht : ‖T‖ < 1 := hT.trans_lt (by norm_num)
  refine ⟨mul_neg_geom_series T ht, geom_series_mul_neg T ht, ?_⟩
  have hinv : (1 - ‖T‖)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) (by linarith only [hT])
  have hone : ‖(1 : X →L[ℝ] X)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hb := tsum_geometric_le_of_norm_lt_one T ht
  norm_num at hinv
  linarith only [hone, hinv, hb]

open MeasureTheory

local notation "Annulus" => ℝ × (OuterTorus × UnitSphere)

private theorem norm_joinedKernelOperator_le {X E : Type*} [TopologicalSpace X]
    [CompactSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : C(X, E →L[ℝ] ℝ)) : ‖joinedKernelOperator k‖ ≤ ‖k‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg k) fun u ↦ ?_
  refine (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg k) (norm_nonneg u))).2 fun x ↦ ?_
  rw [joinedKernelOperator_apply]
  exact ((k x).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (ContinuousMap.norm_coe_le_norm k x) (norm_nonneg u))

section Sandwich

variable {E X Y Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
variable [TopologicalSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
variable [TopologicalSpace Z]
variable (μ : Measure X) [IsFiniteMeasure μ] (ν : Measure Y) [IsFiniteMeasure ν]

/-- A fixed-width chart term costs the supremum norm of its coefficient,
with an explicit factor for the two kernels, the weighted embedding and
readout of the energy slot. This estimate need not be uniform in the width. -/
theorem norm_joinedExtendedSandwich_le (outer : C(Z × Y, ℝ)) (c : C(Y, ℝ))
    (inner : C(Y × X, ℝ)) (slot : E →L[ℝ] Lp ℝ 2 μ) (z : Z) :
    ‖joinedExtendedSandwich μ ν outer c inner slot z‖ ≤
      ‖joinedKernelFamily ν outer z‖ * (‖(ContinuousMap.toLp 2 ν ℝ : C(Y, ℝ) →L[ℝ] Lp ℝ 2 ν)‖ *
        (‖c‖ * (‖joinedKernelFamily μ inner‖ * ‖slot‖))) := by
  let L := ContinuousLinearMap.mul ℝ C(Y, ℝ) c
  have hL : ‖L‖ ≤ ‖c‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg c)
    fun v ↦ norm_mul_le c v
  let K := joinedKernelOperator (joinedKernelFamily μ inner)
  have hK : ‖K.comp slot‖ ≤ ‖joinedKernelFamily μ inner‖ * ‖slot‖ :=
    (K.opNorm_comp_le slot).trans (mul_le_mul_of_nonneg_right
      (norm_joinedKernelOperator_le _) (norm_nonneg slot))
  change ‖(joinedKernelFamily ν outer z).comp
    ((ContinuousMap.toLp 2 ν ℝ).comp (L.comp (K.comp slot)))‖ ≤ _
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (L.opNorm_comp_le _).trans (mul_le_mul hL hK (norm_nonneg _) (norm_nonneg c))

omit [MeasurableSpace Y] [BorelSpace Y] in
/-- Neither member of the joined overlap partition increases a coefficient's
supremum norm, regardless of the radius or chart. -/
theorem norm_joinedShellErrorCutoffs_le (K : ℝ) (κ : C(Y, ℝ)) :
    let χ : C(Y, ℝ) := ⟨fun y ↦ joinedShellErrorCutoff K (κ y),
      (contDiff_joinedShellErrorCutoff K).continuous.comp κ.continuous⟩
    ‖χ‖ ≤ 1 ∧ ‖(1 : C(Y, ℝ)) - χ‖ ≤ 1 := by
  dsimp only
  have h (y : Y) : 0 ≤ joinedShellErrorCutoff K (κ y) ∧ joinedShellErrorCutoff K (κ y) ≤ 1 := by
    unfold joinedShellErrorCutoff
    exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
      sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  constructor
  · apply (ContinuousMap.norm_le _ zero_le_one).2
    intro y
    change |joinedShellErrorCutoff K (κ y)| ≤ 1
    rw [abs_of_nonneg (h y).1]
    exact (h y).2
  · apply (ContinuousMap.norm_le _ zero_le_one).2
    intro y
    change |1 - joinedShellErrorCutoff K (κ y)| ≤ 1
    rw [abs_of_nonneg (sub_nonneg.mpr (h y).2)]
    exact sub_le_self _ (h y).1

/-- The coefficient bound persists under the actual intermediate-chart
partition, without differentiating the partition a second time. -/
theorem norm_joinedPartitionedSandwich_le (χ : C(Y, ℝ)) (hχ : ‖χ‖ ≤ 1)
    (d : JoinedSandwichData E X Y Z μ) (z : Z) :
    ‖joinedPartitionedSandwich ν χ d z‖ ≤
      ‖joinedKernelFamily ν d.outer z‖ * (‖(ContinuousMap.toLp 2 ν ℝ :
        C(Y, ℝ) →L[ℝ] Lp ℝ 2 ν)‖ *
          (‖d.coeff‖ * (‖joinedKernelFamily μ d.inner‖ * ‖d.slot‖))) := by
  change ‖joinedExtendedSandwich μ ν d.outer (χ * d.coeff) d.inner d.slot z‖ ≤ _
  refine (norm_joinedExtendedSandwich_le μ ν _ _ _ _ _).trans ?_
  gcongr
  exact (norm_mul_le χ d.coeff).trans (mul_le_of_le_one_left (norm_nonneg d.coeff) hχ)

end Sandwich

section Assembly

variable {E Zb Zx : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [TopologicalSpace Zb] [TopologicalSpace Zx]
variable {R a b S : ℝ}

/-- The two weighted output embeddings and the four native evaluations suffice
for an operator norm bound on the assembled fixed-width perturbation. -/
theorem norm_joinedFixedWidthPerturbation_le
    (ρb : C(BallForcingDomain R, ℝ)) (ρx : C(UnitSphere, ℝ))
    (B : C(Zb, E →L[ℝ] ℝ)) (O : C(Zx, E →L[ℝ] ℝ))
    (bb : C(BallForcingDomain R, Zb)) (bx : C(BallForcingDomain R, Zx))
    (xb : C(ShellForcingDomain a b, Zb)) (xx : C(ShellForcingDomain a b, Zx))
    (invScale : C(BallForcingDomain R, ℝ)) (scale : C(ShellForcingDomain a b, ℝ)) :
    ‖joinedFixedWidthPerturbation (S := S) ρb ρx B O bb bx xb xx invScale scale‖ ≤
      ‖joinedContinuousSourceMap (a := a) (xc := b) (S := S) ρb ρx‖ *
        max ‖joinedBallPerturbationFamily B O bb bx invScale‖
          ‖joinedShellPerturbationFamily B O xb xx scale‖ := by
  unfold joinedFixedWidthPerturbation
  refine ContinuousLinearMap.opNorm_comp_le _ _ |>.trans ?_
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine ContinuousLinearMap.opNorm_le_bound _ (le_trans
    (norm_nonneg (joinedBallPerturbationFamily B O bb bx invScale)) (le_max_left _ _)) ?_
  intro u
  rw [ContinuousLinearMap.prod_apply, Prod.norm_def]
  apply max_le
  · exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ((norm_joinedKernelOperator_le _).trans (le_max_left _ _))
        (norm_nonneg _))
  · exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right ((norm_joinedKernelOperator_le _).trans (le_max_right _ _))
        (norm_nonneg _))

end Assembly

section Collar

variable {R a b S ε s t : ℝ} {Ω : ℝ × ℝ} {J : Type*}
variable {ρb : C(BallForcingDomain R, ℝ)} {ρx : C(UnitSphere, ℝ)}

local notation "Src" => JoinedL2Source R a b S ρb ρx
local notation "Energy" => JoinedPhysicalModalL2 R a b S
local notation "Q" => JoinedCollarEquationTest ε Ω s t

/-- Section 5.6: a source-valued perturbation of the physical collar tests with `‖B‖
* M ≤ 1/2` admits a weak Dirichlet solver with at most twice the unperturbed norm bound. This uses a
Neumann series on `JoinedL2Source`, including its two density parameters, not a series of pointwise
solutions in the collar. -/
theorem exists_joinedPhysicalPerturbedWeakInverse (hab : a < b)
    (test : J → Energy →L[ℝ] ℝ)
    (lhs : Q → Energy →L[ℝ] ℝ) (rhs : Q → Src →L[ℝ] ℝ)
    (G : Src →L[ℝ] joinedDirichletEnergy test (joinedPhysicalModalTrace hab))
    (B : joinedDirichletEnergy test (joinedPhysicalModalTrace hab) →L[ℝ] Src)
    {M : ℝ} (hG : ‖G‖ ≤ M) (hB : ‖B‖ * M ≤ 1 / 2)
    (h₀ : ∀ f q, lhs q (G f : Energy) = rhs q f) :
    ∃ H : Src →L[ℝ] joinedDirichletEnergy test (joinedPhysicalModalTrace hab),
      H = G.comp (∑' n : ℕ, (-(B.comp G)) ^ n) ∧ ‖H‖ ≤ 2 * M ∧
      (∀ f q, lhs q (H f : Energy) + rhs q (B (H f)) = rhs q f) ∧
      ((∀ u v : joinedDirichletEnergy test (joinedPhysicalModalTrace hab),
          (∀ q, lhs q (u : Energy) = lhs q (v : Energy)) → u = v) →
        ∀ f (u : joinedDirichletEnergy test (joinedPhysicalModalTrace hab)),
          (∀ q, lhs q (u : Energy) + rhs q (B u) = rhs q f) → H f = u) := by
  let T : Src →L[ℝ] Src := -(B.comp G)
  let N : Src →L[ℝ] Src := ∑' n : ℕ, T ^ n
  have hT : ‖T‖ ≤ 1 / 2 := by
    rw [show T = -(B.comp G) from rfl, norm_neg]
    exact (B.opNorm_comp_le G).trans ((mul_le_mul_of_nonneg_left hG (norm_nonneg B)).trans hB)
  obtain ⟨hleft, hright, hn⟩ := neumann_half T hT
  refine ⟨G.comp N, rfl, (G.opNorm_comp_le N).trans ?_, ?_, ?_⟩
  · exact (mul_le_mul hG hn (norm_nonneg N) ((norm_nonneg G).trans hG)).trans_eq (mul_comm M 2)
  · intro f q
    have he : N f + B (G (N f)) = f := by
      have hh := DFunLike.congr_fun hleft f
      change N f - -(B (G (N f))) = f at hh
      simpa only [sub_neg_eq_add] using hh
    change lhs q (G (N f) : Energy) + rhs q (B (G (N f))) = rhs q f
    rw [h₀, ← map_add, he]
  · intro hinj f u hu
    let g := f - B u
    have hg : G g = u := hinj _ _ fun q ↦ by
      rw [h₀, show g = f - B u from rfl, map_sub, sub_eq_iff_eq_add]
      exact (hu q).symm
    have he : (1 - T : Src →L[ℝ] Src) g = f := by
      change g - -(B (G g)) = f
      rw [sub_neg_eq_add, hg, show g = f - B u from rfl, sub_add_cancel]
    have hN := DFunLike.congr_fun hright g
    change N ((1 - T : Src →L[ℝ] Src) g) = g at hN
    rw [he] at hN
    change G (N f) = u
    rw [hN, hg]

/-- Section 5.4, (5.37), and Section 5.6: apply the Neumann correction to the project's native
fixed-width operator, with annular coordinate changes and reciprocal acoustic source normalization.
-/
theorem exists_joinedPhysicalFixedWidthWeakInverse (hab : a < b)
    (test : J → Energy →L[ℝ] ℝ)
    (lhs : Q → Energy →L[ℝ] ℝ) (rhs : Q → Src →L[ℝ] ℝ)
    (G : Src →L[ℝ] joinedDirichletEnergy test (joinedPhysicalModalTrace hab))
    {α L δ : ℝ} {d clock : ℝ → ℝ}
    (hclock : Continuous clock) (hε : 0 < ε) (hα : 0 < α) (hL : 0 < L) (hδ : 0 < δ)
    (hd : Continuous d) (hd₀ : ∀ ξ, d ξ ≠ 0)
    (ball shell : C(Annulus, joinedDirichletEnergy test (joinedPhysicalModalTrace hab) →L[ℝ] ℝ))
    {M : ℝ} (hG : ‖G‖ ≤ M) (h₀ : ∀ f q, lhs q (G f : Energy) = rhs q f)
    (hsmall : ‖joinedNativeFixedWidthPerturbation (a := a) (xc := b) (S := S) (Ω := Ω) ρb ρx hclock hε hα hL hδ
      hd hd₀ ball shell‖ * M ≤ 1 / 2) :
    let B := joinedNativeFixedWidthPerturbation (a := a) (xc := b) (S := S) (Ω := Ω) ρb ρx hclock hε hα hL hδ
      hd hd₀ ball shell
    ∃ H : Src →L[ℝ] joinedDirichletEnergy test (joinedPhysicalModalTrace hab),
      H = G.comp (∑' n : ℕ, (-(B.comp G)) ^ n) ∧ ‖H‖ ≤ 2 * M ∧
      (∀ f q, lhs q (H f : Energy) + rhs q (B (H f)) = rhs q f) ∧
      ((∀ u v : joinedDirichletEnergy test (joinedPhysicalModalTrace hab),
          (∀ q, lhs q (u : Energy) = lhs q (v : Energy)) → u = v) →
        ∀ f (u : joinedDirichletEnergy test (joinedPhysicalModalTrace hab)),
          (∀ q, lhs q (u : Energy) + rhs q (B u) = rhs q f) → H f = u) :=
  exists_joinedPhysicalPerturbedWeakInverse hab test lhs rhs G _ hG hsmall h₀

end Collar

end NLW
