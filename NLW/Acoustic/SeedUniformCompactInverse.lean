module

public import NLW.Acoustic.SeedRadialWeakCore
public import NLW.Acoustic.JoinedPerturbedInverse

import all NLW.Acoustic.GraphTrialSeedInverseInputsNext
import all NLW.Radial.JoinedPerturbationAssembly
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform absorption for the native joined seed correction

The two chart kernels are measured after the acoustic source transfers.
A fixed positive smoothing width gives compactness. Bounds for the
transferred kernels give a positive parameter interval on which the
correction can be absorbed against a base solve with polynomial loss.
-/

public section

open MeasureTheory Set
open scoped ContDiff

namespace NLW

private theorem seedUniformCompactInverse_absorb
    {F U : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (B : U →L[ℝ] U →L[ℝ] ℝ) (rhs : F →L[ℝ] U →L[ℝ] ℝ)
    (G : F →L[ℝ] U) (K : U →L[ℝ] F) {M : ℝ}
    (hM : 0 ≤ M) (hG : ∀ g, ‖G g‖ ≤ M * ‖g‖)
    (huniq : ∀ g u, B u = rhs g → G g = u)
    (hsmall : M * ‖K‖ ≤ 1 / 2)
    (f : F) (u : U) (hu : (B + rhs.comp K) u = rhs f) :
    ‖u‖ ≤ (2 * M) * ‖f‖ := by
  change B u + rhs (K u) = rhs f at hu
  have heq : B u = rhs (f - K u) := by
    rw [map_sub, ← hu, add_sub_cancel_right]
  have huG := huniq (f - K u) u heq
  have hsub : ‖f - K u‖ ≤ ‖f‖ + ‖K‖ * ‖u‖ :=
    (norm_sub_le f _).trans (add_le_add le_rfl (K.le_opNorm u))
  have hbound : ‖u‖ ≤ M * (‖f‖ + ‖K‖ * ‖u‖) := calc
    ‖u‖ = ‖G (f - K u)‖ := congrArg (fun z : U ↦ ‖z‖) huG.symm
    _ ≤ M * ‖f - K u‖ := hG _
    _ ≤ M * (‖f‖ + ‖K‖ * ‖u‖) := mul_le_mul_of_nonneg_left hsub hM
  rw [mul_add, ← mul_assoc M ‖K‖ ‖u‖] at hbound
  have herror := mul_le_mul_of_nonneg_right hsmall (norm_nonneg u)
  have hgoal : (2 * M) * ‖f‖ = 2 * (M * ‖f‖) := mul_assoc _ _ _
  rw [hgoal]
  linarith only [hbound, herror]

section NativeCorrection

variable {R a b S₀ ε α L δ : ℝ} {Ω : ℝ × ℝ} {d clock : ℝ → ℝ}
variable (hR : 0 < R) (hab : a < b)
variable (hclock : Continuous clock) (hα : 0 < α) (hL : 0 < L) (hδ : 0 < δ)
variable (hd : Continuous d) (hd₀ : ∀ ξ, d ξ ≠ 0)

local notation "Energy" => JoinedPhysicalModalL2 R a b S₀
local notation "Src" => JoinedL2Source R a b S₀ 1 1
local notation "U" => (joinedCompatibleSpace ε Ω S₀ hR hab)
local notation "Annulus" => ℝ × (OuterTorus × UnitSphere)

variable (ball shell : C(Annulus, Energy →L[ℝ] ℝ))

local notation "BallChart" =>
  (joinedNativeAnnularCoordinates : C(BallForcingDomain R, Annulus))
local notation "ShellChart" =>
  (joinedNativeAnnularCoordinates : C(ShellForcingDomain a b, Annulus))
local notation "Forward" =>
  (ContinuousMap.mk (joinedAnnularChart ε α L Ω clock)
    (continuous_joinedAnnularChart ε α L Ω hclock) : C(Annulus, Annulus))
local notation "Backward" =>
  (joinedAnnularClampedInverse ε α L δ Ω hclock hα hL hδ)
local notation "BallKernel[" hpos "]" =>
  (joinedBallPerturbationFamily ball shell BallChart (ContinuousMap.comp Forward BallChart)
    (joinedBallInverseSourceScale ε α L hpos hα hL hd hd₀))
local notation "ShellKernel" =>
  (joinedShellPerturbationFamily ball shell (ContinuousMap.comp Backward ShellChart) ShellChart
    (joinedShellSourceScale ε α L δ Ω hclock hα hL hδ hd))
local notation "Native[" hpos "]" =>
  (joinedNativeFixedWidthPerturbation (a := a) (xc := b) (S := S₀) (Ω := Ω)
    1 1 hclock hpos hα hL hδ hd hd₀ ball shell)
local notation "Correction[" hpos "]" =>
  (ContinuousLinearMap.comp (Native[hpos]) (Submodule.subtypeL U))
local notation "Assemble" =>
  (joinedContinuousSourceMap (R := R) (a := a) (xc := b) (S := S₀) 1 1)

/-- Section 5.6. Pointwise bounds on the two transferred kernels control the compatible restriction
of the native correction in the native source norm. -/
theorem norm_seedUniformNativeCorrection_le
    (hpos : 0 < ε) (m : ℕ) {D N : ℝ} (hD : 0 ≤ D) (hN : 0 ≤ N)
    (hEmbed : ‖Assemble‖ ≤ D)
    (hBall : ∀ z, ‖BallKernel[hpos] z‖ ≤ ε ^ (m + 1) * N)
    (hShell : ∀ z, ‖ShellKernel z‖ ≤ ε ^ (m + 1) * N) :
    ‖Correction[hpos]‖ ≤ ε ^ (m + 1) * (D * N) := by
  have hbudget : 0 ≤ ε ^ (m + 1) * N := mul_nonneg (pow_nonneg hpos.le _) hN
  have hballNorm : ‖BallKernel[hpos]‖ ≤ ε ^ (m + 1) * N :=
    (ContinuousMap.norm_le _ hbudget).2 hBall
  have hshellNorm : ‖ShellKernel‖ ≤ ε ^ (m + 1) * N :=
    (ContinuousMap.norm_le _ hbudget).2 hShell
  have hnative : ‖Native[hpos]‖ ≤ ‖Assemble‖ * max ‖BallKernel[hpos]‖ ‖ShellKernel‖ := by
    rw [joinedNativeFixedWidthPerturbation]
    exact norm_joinedFixedWidthPerturbation_le (S := S₀) 1 1 ball shell
      BallChart (ContinuousMap.comp Forward BallChart)
      (ContinuousMap.comp Backward ShellChart) ShellChart
      (joinedBallInverseSourceScale ε α L hpos hα hL hd hd₀)
      (joinedShellSourceScale ε α L δ Ω hclock hα hL hδ hd)
  calc
    ‖Correction[hpos]‖ ≤ ‖Native[hpos]‖ * ‖Submodule.subtypeL U‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖Native[hpos]‖ :=
      mul_le_of_le_one_right (norm_nonneg _) (Submodule.norm_subtypeL_le U)
    _ ≤ ‖Assemble‖ * max ‖BallKernel[hpos]‖ ‖ShellKernel‖ := hnative
    _ ≤ D * (ε ^ (m + 1) * N) :=
      mul_le_mul hEmbed (max_le hballNorm hshellNorm)
        ((norm_nonneg (BallKernel[hpos])).trans (le_max_left _ _)) hD
    _ = ε ^ (m + 1) * (D * N) := by ring

variable (v : ℝ → ℝ) (c : OuterCoefficients)
variable (hv : ContDiff ℝ 1 v) (hden : ∀ x ∈ Icc 0 R, 1 - v x ^ 2 ≠ 0)
variable (hP : ContinuousOn c.P (Icc a b)) (hb : ContinuousOn c.b (Icc a b))
variable (hq : ContinuousOn c.q (Icc a b)) (hS : S₀ ≠ 0)

local notation "Base" =>
  (joinedCompatibleEnergyForm (ε := ε) (Ω := Ω) (S := S₀) hR hab α v c hv hden hP hb hq)
local notation "Test" =>
  (ContinuousLinearMap.comp (seedRadialWeakTest (ε := ε) hS) (Submodule.subtypeL U))
local notation "Embed" =>
  (ContinuousLinearEquiv.toContinuousLinearMap (seedModalPhysicalSourceEquiv R a b S₀))

variable {S I T Q V : Type*} [Fintype S]
variable {X E : S → Type*} [∀ j, MeasurableSpace (X j)]
variable [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℝ (E j)]
variable [∀ j, CompleteSpace (E j)]
variable {μ : (j : S) → Measure (X j)} {ν : I → (j : S) → Measure (X j)}
variable [NormedAddCommGroup Q] [NormedSpace ℝ Q]
variable [AddCommGroup V] [Module ℝ V]

local notation "Slots" => SeedJoinedSlots E μ

/-- Sections 5.6 and 6.1. Degree-kernel uniqueness lets us apply the base shoot estimate to the
residual source. The native correction is then absorbed and dense physical tests separate higher
sources. Taking `m = 0` gives a bound for a uniformly bounded family of base shoots.
-/
theorem exists_seedJoinedFrozenInverse_of_nativeKernelBounds
    (p : ℕ) (hp : Odd p) {pMin : ℕ} (hpMin : pMin ≤ p)
    (m : ℕ) {ε₀ M D N : ℝ} (hM : 0 ≤ M) (hD : 0 ≤ D) (hN : 0 ≤ N)
    (hε : ε ∈ Ioo 0 (min ε₀ (1 / (2 * (M * (D * N) + 1)))))
    (hEmbed : ‖Assemble‖ ≤ D)
    (hBall : ∀ z, ‖BallKernel[hε.1] z‖ ≤ ε ^ (m + 1) * N)
    (hShell : ∀ z, ‖ShellKernel z‖ ≤ ε ^ (m + 1) * N) :
    let rhs : Src →L[ℝ] U →L[ℝ] ℝ := joinedCompatibleInnerRhs hR hab Test Embed
    let K : U →L[ℝ] Src := Correction[hε.1]
    let B : U →L[ℝ] U →L[ℝ] ℝ := Base
    let P : U →L[ℝ] U →L[ℝ] ℝ := B + rhs.comp K
    let C : ℝ := 2 * (M / ε ^ m)
    ∀ (hdeg : ∀ l (z : U),
        z.val ∈ joinedCompatibleDegreeSpace ε Ω S₀ hR hab l → B z = 0 → z = 0)
      (G : Src →L[ℝ] U) (hG : ε ^ m * ‖G‖ ≤ M)
      (hweak : ∀ f, B (G f) = rhs f)
      (hTest : DenseRange Test) (toSource : Q →L[ℝ] Src)
      (htoSource : Function.Injective toSource)
      (forget : Slots →L[ℝ] Energy) (tests : T → Slots →L[ℝ] ℝ)
      (weight : (i : I) → (j : S) → Lp (E j) 2 (μ j) →L[ℝ] Lp (E j) 2 (ν i j))
      (ref : I) (href : ∀ j (z : Lp (E j) 2 (μ j)), ‖weight ref j z‖ = ‖z‖)
      (source : V →ₗ[ℝ] Q) (jet : V →ₗ[ℝ] Slots)
      (hdense : DenseRange source)
      (hmem : ∀ w, forget (jet w) ∈ U)
      (htest : ∀ w k, tests k (jet w) = 0)
      (hcore : ∀ w, P ⟨forget (jet w), hmem w⟩ = rhs (toSource (source w)))
      (order : S → ℕ) {C₀ C₁ : ℝ} (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
      (hrec : ∀ i w j, ‖weight i j (jet w j)‖ ≤
        C₁ * ∑ k ∈ Finset.univ.filter (fun k ↦ order k < order j),
          ‖weight i k (jet w k)‖ + C₀ * ‖source w‖)
      (A : Slots →ₗ[ℝ] Q)
      (hOp : ∀ u (hu : forget u ∈ U), (∀ k, tests k u = 0) →
        P ⟨forget u, hu⟩ = rhs (toSource (A u))),
      ∃ (H : Src →L[ℝ] U) (Gi : Q →L[ℝ] Slots),
        ‖H‖ ≤ C ∧
        (∀ f, P (H f) = rhs f) ∧
        (∀ f u, P u = rhs f → H f = u) ∧
        ‖Gi‖ ≤ seedJoinedRecoveryConstant order C₀ C₁ ∧
        (∀ y, A (Gi y) = y) ∧
        (∀ y, forget (Gi y) = (H (toSource y) : Energy)) ∧
        (∀ y, forget (Gi y) ∈ U) ∧
        (∀ y, joinedPhysicalModalTrace hab (forget (Gi y)) = 0) ∧
        (∀ y (w : ℝ → ℝ) (hw : ContDiff ℝ 1 w), w b = 0 →
          joinedCompatibleShellRadialTest w hw (forget (Gi y)) = 0) ∧
        (∀ y k, tests k (Gi y) = 0) ∧
        (∀ i y, seedJoinedCenterNorm weight i (Gi y) ≤
          seedJoinedRecoveryConstant order C₀ C₁ * ‖y‖) ∧
        (∀ y, ‖forget (Gi y)‖ ≤ (C * ‖toSource‖) * ‖y‖) ∧
        (∀ u, forget u ∈ U → (∀ k, tests k u = 0) →
          ‖forget u‖ ≤ (C * ‖toSource‖) * ‖A u‖) := by
  intro rhs K B P C hdeg G hG hweak hTest toSource htoSource
    forget tests weight ref href source jet hdense hmem htest hcore
    order C₀ C₁ hC₀ hC₁ hrec A hOp
  have hpow : 0 < ε ^ m := pow_pos hε.1 _
  have hbaseNonneg : 0 ≤ M / ε ^ m := div_nonneg hM hpow.le
  have hGnorm : ‖G‖ ≤ M / ε ^ m :=
    (le_div_iff₀ hpow).2 (by simpa only [mul_comm] using hG)
  have hKnorm : ‖K‖ ≤ ε ^ (m + 1) * (D * N) :=
    norm_seedUniformNativeCorrection_le (Ω := Ω) hR hab hclock hα hL hδ hd hd₀
      ball shell hε.1 m hD hN hEmbed hBall hShell
  have hcompact : IsCompactOperator K :=
    (isCompactOperator_joinedNativeFixedWidthPerturbation
      (a := a) (xc := b) (S := S₀) (Ω := Ω)
      1 1 hclock hε.1 hα hL hδ hd hd₀ ball shell).comp_clm (Submodule.subtypeL U)
  have hfactor : 0 < 2 * (M * (D * N) + 1) :=
    mul_pos (by norm_num) (add_pos_of_nonneg_of_pos (mul_nonneg hM (mul_nonneg hD hN)) one_pos)
  have hcut := (lt_div_iff₀ hfactor).1 (hε.2.trans_le (min_le_right _ _))
  have hexpand : ε * (2 * (M * (D * N) + 1)) = 2 * (M * (ε * (D * N))) + 2 * ε := by
    ring
  rw [hexpand] at hcut
  have hhalf : (M / ε ^ m) * ‖K‖ ≤ 1 / 2 := by
    calc
      _ ≤ (M / ε ^ m) * (ε ^ (m + 1) * (D * N)) :=
        mul_le_mul_of_nonneg_left hKnorm hbaseNonneg
      _ = ((M / ε ^ m) * ε ^ m) * (ε * (D * N)) := by
        rw [pow_succ]
        ring
      _ = M * (ε * (D * N)) := by rw [div_mul_cancel₀ _ hpow.ne']
      _ ≤ 1 / 2 := by linarith only [hcut, hε.1]
  have huniq (f : Src) (u : U) (he : B u = rhs f) : G f = u :=
    joinedCompatible_huniq_of_degree_kernel hR hab α v c hv hden hP hb hq
      rhs G hweak hdeg f u (fun q ↦ congrArg (fun F : U →L[ℝ] ℝ ↦ F q) he)
  have hbase (f : Src) : ‖G f‖ ≤ (M / ε ^ m) * ‖f‖ :=
    (G.le_opNorm f).trans (mul_le_mul_of_nonneg_right hGnorm (norm_nonneg f))
  have hbasicB (f : Src) (u : U) (hu : P u = rhs f) : ‖u‖ ≤ C * ‖f‖ :=
    seedUniformCompactInverse_absorb B rhs G K hbaseNonneg hbase huniq hhalf f u hu
  have hsep : Function.Injective (rhs.comp toSource) :=
    injective_rhs_comp_of_denseRange hR hab Test hTest (ContinuousLinearMap.comp Embed toSource)
      ((seedModalPhysicalSourceEmbed_injective R a b S₀).comp htoSource)
  have hdenseBase : DenseRange (LinearMap.id : Src →ₗ[ℝ] Src) :=
    (Function.surjective_id : Function.Surjective (LinearMap.id : Src →ₗ[ℝ] Src)).denseRange
  have hC : 0 ≤ C := mul_nonneg (by norm_num) hbaseNonneg
  exact exists_seedJoinedFrozenInverse_of_compactInputs hR hab α v c hv hden hP hb hq
    p hp hpMin hε rhs (LinearMap.id : Src →ₗ[ℝ] Src) G.toLinearMap
    hdenseBase hbase hweak K hcompact hC hbasicB
    toSource hsep forget tests weight ref href source jet hdense hmem htest hcore
    order hC₀ hC₁ hrec A hOp

end NativeCorrection

end NLW
