module

public import NLW.Acoustic.FiniteNonlinearOverlap
public import NLW.Angular.OutgoingReach
import all NLW.Acoustic.FiniteNonlinearOverlap
import all NLW.Acoustic.FiniteNonlinearUniqueness
import all NLW.Acoustic.FiniteNonlinearEvolution
import all NLW.Acoustic.FiniteNonlinearCauchy
import all NLW.Acoustic.FiniteNonlinearTrace
import all NLW.Acoustic.ShiftedWordLimitAssembly
import all NLW.Acoustic.AcousticOverlapEnergy
import all NLW.Acoustic.TorusSphereProjectionSobolev
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

public section

namespace NLW

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff InnerProductSpace Matrix NNReal Topology

local notation "X" => OuterTorus × UnitSphere
local notation "H" => L2Array (Fin 6) outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "Vec" => Fin 6 → ℝ
local notation "Mat" => Fin 6 → Fin 6 → ℝ
local notation "lift" => shiftedAcousticArrayToL2
local notation "mult" => continuousMatrixMultiplier (ν := outerTransverseMeasure)
local notation "act" => acousticContinuousMatrixAction
local notation "flow" => finiteAcousticTangentialFlow

local instance : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

local instance {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] : IsBoundedSMul C(X, ℝ) C(X, E) :=
  IsBoundedSMul.of_norm_smul_le fun f g =>
    (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr fun x => by
      change ‖f x • g x‖ ≤ ‖f‖ * ‖g‖
      rw [norm_smul]
      exact mul_le_mul (f.norm_coe_le_norm x) (g.norm_coe_le_norm x) (norm_nonneg _) (norm_nonneg _)

/-- A cutoff with displacement `D` gives vanishing on the shrinking chord region.
The derivative of `D` suffices; no separate continuity assumption on `σ` is needed. -/
theorem chordCutoff_hilbert_variableSpeed
    {a b J c K B L R : ℝ} (pole : UnitSphere) (hab : a ≤ b)
    (hc : 0 < c) (hK : 0 ≤ K) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (D σ : ℝ → ℝ) (hD_initial : D a = 0)
    (hD_nonneg : ∀ t ∈ Icc a b, 0 ≤ D t)
    (hD_deriv : ∀ t ∈ Icc a b, HasDerivAt D (σ t) t)
    (q : Letter → ℝ → C(X, ℝ))
    (hqc : ∀ j, Continuous (fun p : ℝ × X => q j p.1 p.2))
    (hq : ∀ j s x, HasDerivAt (fun r => acousticChordSq pole (flow J j r x)) (q j s x) s)
    (w v r : ℝ → C(X, Vec)) (d : Letter → ℝ → C(X, Vec))
    (m : ℝ → C(X, Mat)) (s : Letter → ℝ → C(X, Mat))
    (A' : ℝ → H →L[ℝ] H) (S' : Letter → ℝ → H →L[ℝ] H)
    (hw : ContinuousOn w (Icc a b)) (hm : ContinuousOn (fun t => mult (m t)) (Icc a b))
    (hwd : ∀ t ∈ Ioo a b, HasDerivAt w (v t) t)
    (hAd : ∀ t ∈ Ioo a b, HasDerivAt (fun t => mult (m t)) (A' t) t)
    (hcoer : ∀ t ∈ Icc a b, ∀ z, c * ‖z‖ ^ 2 ≤ inner ℝ z (mult (m t) z))
    (hAs : ∀ t ∈ Ioo a b, (mult (m t) : H →ₗ[ℝ] H).IsSymmetric)
    (hSs : ∀ t ∈ Ioo a b, ∀ j, (mult (s j t) : H →ₗ[ℝ] H).IsSymmetric)
    (hSd : ∀ t ∈ Ioo a b, ∀ j, HasShiftedCoefficientDeriv J j (mult (s j t)) (S' j t))
    (hwdx : ∀ t ∈ Ioo a b, ∀ j, HasDerivAt (fun z => (w t).comp (flow J j z)) (d j t) 0)
    (hAb : ∀ t ∈ Ioo a b, ‖A' t‖ ≤ K)
    (hSb : ∀ t ∈ Ioo a b, ∀ j, ‖S' j t‖ ≤ B)
    (heq : ∀ t ∈ Ioo a b, ∀ x : X, acousticChordSq pole x < R →
      Matrix.of (m t x) *ᵥ v t x + ∑ j, Matrix.of (s j t x) *ᵥ d j t x = r t x)
    (hr : ∀ t ∈ Ioo a b, ∀ x : X, acousticChordSq pole x < R → ‖r t x‖ ≤ L * ‖w t x‖)
    (hspeed : ∀ t ∈ Ioo a b, ∀ x : X, acousticChordSq pole x + D t < R → ∀ z : Vec,
      0 ≤ z ⬝ᵥ (Matrix.of (σ t • m t x + ∑ j, q j 0 x • s j t x) *ᵥ z))
    (hinit : ∀ x : X, acousticChordSq pole x < R → w a x = 0) :
    ∀ t ∈ Icc a b, ∀ x : X, acousticChordSq pole x + D t < R → w t x = 0 := by
  obtain ⟨χlin, lamlin, hχlin, hlamlin, hχlin_t, hχlin_d⟩ :=
    exists_acousticTravelingWeight pole J 0 R 1 q hqc hq
  let χ (t : ℝ) := χlin (D t)
  let lam (t : ℝ) := lamlin (D t)
  have hχ (t : ℝ) (x : X) :
      χ t x = expNegInvGlue (R - D t - acousticChordSq pole x) := by
    simpa only [χ, sub_zero, one_mul] using hχlin (D t) x
  have hlam (t : ℝ) (x : X) : 0 ≤ lam t x := hlamlin (D t) x
  have hχt (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt χ (-(σ t) • lam t) t := by
    simpa only [χ, lam, Function.comp_def, neg_smul, one_smul, smul_neg] using
      (hχlin_t (D t)).scomp t (hD_deriv t ht)
  have hχd (j : Letter) (t : ℝ) :
      HasDerivAt (fun r => (χ t).comp (flow J j r)) (-(lam t * q j 0)) 0 :=
    hχlin_d j (D t)
  let U (t : ℝ) := χ t • w t
  let V (t : ℝ) := χ t • v t + (-(σ t) • lam t) • w t
  let Dx (j : Letter) (t : ℝ) := χ t • d j t + (-(lam t * q j 0)) • w t
  let T (t : ℝ) := σ t • m t + ∑ j, q j 0 • s j t
  let G (t : ℝ) := (-lam t) • act (T t) (w t)
  have hχ₀ (t : ℝ) (ht : t ∈ Icc a b) (x : X) (hx : R ≤ acousticChordSq pole x) :
      χ t x = 0 := by
    rw [hχ, expNegInvGlue.zero_iff_nonpos]
    linarith only [hD_nonneg t ht, hx]
  have hχp (t : ℝ) (x : X) : 0 ≤ χ t x := by
    rw [hχ]
    exact expNegInvGlue.nonneg _
  have hχc : ContinuousOn χ (Icc a b) := HasDerivAt.continuousOn fun t ht => hχt t ht
  have hUc : ContinuousOn U (Icc a b) := hχc.smul hw
  have hUt (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt U (V t) t :=
    (hχt t ⟨ht.1.le, ht.2.le⟩).fun_smul (hwd t ht)
  have hUx (t : ℝ) (ht : t ∈ Ioo a b) (j : Letter) :
      HasShiftedAcousticTangentialDeriv J j (lift (U t)) (lift (Dx j t)) := by
    apply strong_flow_derivative
    have hh := (hχd j t).fun_smul (hwdx t ht j)
    rw [finiteAcousticTangentialFlow_zero, ContinuousMap.comp_id, ContinuousMap.comp_id] at hh
    apply hh.congr_of_eventuallyEq
    exact Eventually.of_forall fun z => ContinuousMap.ext fun x => rfl
  have hG (t : ℝ) (ht : t ∈ Ioo a b) : inner ℝ (lift (U t)) (lift (G t)) ≤ 0 := by
    apply inner_lift_nonpos
    intro x
    by_cases hx : acousticChordSq pole x + D t < R
    · change (χ t x • w t x) ⬝ᵥ ((-lam t x) • (Matrix.of (T t x) *ᵥ w t x)) ≤ 0
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
      apply mul_nonpos_of_nonpos_of_nonneg
      · exact mul_nonpos_of_nonneg_of_nonpos (hχp t x) (neg_nonpos.mpr (hlam t x))
      · simpa only [T, add_apply, sum_apply, smul_apply, ContinuousMap.smul_apply'] using
          hspeed t ht x hx (w t x)
    · have hχx : χ t x = 0 := by
        rw [hχ, expNegInvGlue.zero_iff_nonpos]
        linarith only [le_of_not_gt hx]
      change (χ t x • w t x) ⬝ᵥ G t x ≤ 0
      rw [hχx, zero_smul, zero_dotProduct]
  have hres (t : ℝ) (ht : t ∈ Ioo a b) :
      ‖lift (χ t • r t)‖ ≤ (6 * (6 * L)) * ‖lift (U t)‖ := by
    apply norm_lift_le_of_pointwise hL
    intro x
    change ‖χ t x • r t x‖ ≤ L * ‖χ t x • w t x‖
    rw [norm_smul, norm_smul, mul_left_comm L]
    by_cases hx : acousticChordSq pole x < R
    · exact mul_le_mul_of_nonneg_left (hr t ht x hx) (norm_nonneg _)
    · simp only [hχ₀ t ⟨ht.1.le, ht.2.le⟩ x (le_of_not_gt hx), norm_zero, zero_mul, le_refl]
  have hEq (t : ℝ) (ht : t ∈ Ioo a b) :
      mult (m t) (lift (V t)) + ∑ j, mult (s j t) (lift (Dx j t)) =
        lift (χ t • r t) + lift (G t) := by
    have he : act (m t) (V t) + ∑ j, act (s j t) (Dx j t) = χ t • r t + G t := by
      apply ContinuousMap.ext
      intro x
      have hloc : χ t x • (Matrix.of (m t x) *ᵥ v t x + ∑ j, Matrix.of (s j t x) *ᵥ d j t x) =
          χ t x • r t x := by
        by_cases hx : acousticChordSq pole x < R
        · rw [heq t ht x hx]
        · rw [hχ₀ t ⟨ht.1.le, ht.2.le⟩ x (le_of_not_gt hx), zero_smul, zero_smul]
      have hT : Matrix.of (T t x) = σ t • Matrix.of (m t x) +
          ∑ j, q j 0 x • Matrix.of (s j t x) := by
        ext i k
        simp only [T, add_apply, sum_apply, smul_apply, ContinuousMap.smul_apply', Matrix.of_apply,
          Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply]
      simp only [V, Dx, G, add_apply, sum_apply, ContinuousMap.smul_apply', smul_apply, neg_apply,
        mul_apply, acousticContinuousMatrixAction, ContinuousMap.coe_mk, hT,
        Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec,
        Finset.sum_add_distrib, smul_add, Finset.smul_sum, smul_smul] at hloc ⊢
      rw [← hloc]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, neg_mul, mul_assoc]
      ring
    have h := congrArg (fun f : C(X, Vec) => lift f) he
    simpa only [map_add, map_sum, shiftedAcousticArrayToL2_continuousMatrixAction,
      finiteAcousticSectionMultiplier] using h
  have hzero : lift (U a) = 0 := by
    suffices h : U a = 0 by rw [h, map_zero]
    apply ContinuousMap.ext
    intro x
    change χ a x • w a x = 0
    by_cases hx : acousticChordSq pole x < R
    · rw [hinit x hx, smul_zero]
    · have h : χ a x = 0 := by
        rw [hχ, hD_initial, expNegInvGlue.zero_iff_nonpos]
        linarith only [le_of_not_gt hx]
      rw [h, zero_smul]
  have hz := shifted_acoustic_difference_eq_zero_of_dissipative_forcing hab hc hK hB
    (show 0 ≤ 6 * (6 * L) by positivity) (shiftedAcousticArrayToL2.continuous.comp_continuousOn hUc) hm
    (fun t ht => shiftedAcousticArrayToL2.hasFDerivAt.comp_hasDerivAt t (hUt t ht))
    hAd hcoer hAs hSs hSd hUx hEq hAb hSb hres hG hzero
  intro t ht x hx
  have he : U t = 0 := shiftedAcousticArrayToL2_injective (by rw [map_zero]; exact hz ht)
  have hv : χ t x • w t x = 0 := congrArg (fun W : C(X, Vec) => W x) he
  have hχ' : 0 < χ t x := by
    rw [hχ]
    exact expNegInvGlue.pos_of_pos (by linarith only [hx])
  exact (smul_eq_zero.mp hv).resolve_left hχ'.ne'

/-- Specialization to outgoing reach starting at `ε ^ 2 * R₀`. -/
theorem chordCutoff_hilbert_outgoingReach
    {b J c K B L R C ε R₀ : ℝ} (pole : UnitSphere) (hab : ε ^ 2 * R₀ ≤ b)
    (hc : 0 < c) (hK : 0 ≤ K) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hC : 0 ≤ C) (hε : 0 < ε) (hR₀ : 0 < R₀)
    (q : Letter → ℝ → C(X, ℝ))
    (hqc : ∀ j, Continuous (fun p : ℝ × X => q j p.1 p.2))
    (hq : ∀ j s x, HasDerivAt (fun r => acousticChordSq pole (flow J j r x)) (q j s x) s)
    (w v r : ℝ → C(X, Vec)) (d : Letter → ℝ → C(X, Vec))
    (m : ℝ → C(X, Mat)) (s : Letter → ℝ → C(X, Mat))
    (A' : ℝ → H →L[ℝ] H) (S' : Letter → ℝ → H →L[ℝ] H)
    (hw : ContinuousOn w (Icc (ε ^ 2 * R₀) b))
    (hm : ContinuousOn (fun t => mult (m t)) (Icc (ε ^ 2 * R₀) b))
    (hwd : ∀ t ∈ Ioo (ε ^ 2 * R₀) b, HasDerivAt w (v t) t)
    (hAd : ∀ t ∈ Ioo (ε ^ 2 * R₀) b, HasDerivAt (fun t => mult (m t)) (A' t) t)
    (hcoer : ∀ t ∈ Icc (ε ^ 2 * R₀) b, ∀ z, c * ‖z‖ ^ 2 ≤ inner ℝ z (mult (m t) z))
    (hAs : ∀ t ∈ Ioo (ε ^ 2 * R₀) b, (mult (m t) : H →ₗ[ℝ] H).IsSymmetric)
    (hSs : ∀ t ∈ Ioo (ε ^ 2 * R₀) b, ∀ j, (mult (s j t) : H →ₗ[ℝ] H).IsSymmetric)
    (hSd : ∀ t ∈ Ioo (ε ^ 2 * R₀) b, ∀ j, HasShiftedCoefficientDeriv J j (mult (s j t)) (S' j t))
    (hwdx : ∀ t ∈ Ioo (ε ^ 2 * R₀) b, ∀ j,
      HasDerivAt (fun z => (w t).comp (flow J j z)) (d j t) 0)
    (hAb : ∀ t ∈ Ioo (ε ^ 2 * R₀) b, ‖A' t‖ ≤ K)
    (hSb : ∀ t ∈ Ioo (ε ^ 2 * R₀) b, ∀ j, ‖S' j t‖ ≤ B)
    (heq : ∀ t ∈ Ioo (ε ^ 2 * R₀) b, ∀ x : X, acousticChordSq pole x < R →
      Matrix.of (m t x) *ᵥ v t x + ∑ j, Matrix.of (s j t x) *ᵥ d j t x = r t x)
    (hr : ∀ t ∈ Ioo (ε ^ 2 * R₀) b, ∀ x : X,
      acousticChordSq pole x < R → ‖r t x‖ ≤ L * ‖w t x‖)
    (hspeed : ∀ t ∈ Ioo (ε ^ 2 * R₀) b, ∀ x : X,
      acousticChordSq pole x + outgoingReach C ε R₀ t < R → ∀ z : Vec,
      0 ≤ z ⬝ᵥ (Matrix.of (outgoingReachSpeed C ε t • m t x + ∑ j, q j 0 x • s j t x) *ᵥ z))
    (hinit : ∀ x : X, acousticChordSq pole x < R → w (ε ^ 2 * R₀) x = 0) :
    ∀ t ∈ Icc (ε ^ 2 * R₀) b, ∀ x : X,
      acousticChordSq pole x + outgoingReach C ε R₀ t < R → w t x = 0 := by
  refine chordCutoff_hilbert_variableSpeed pole hab hc hK hB hL
    (outgoingReach C ε R₀) (outgoingReachSpeed C ε) (outgoingReach_initial C ε R₀)
    (fun t ht => outgoingReach_nonneg hC hε hR₀ ht.1) ?_
    q hqc hq w v r d m s A' S' hw hm hwd hAd hcoer hAs hSs hSd hwdx hAb hSb heq hr hspeed hinit
  intro t ht
  exact hasDerivAt_outgoingReach hε hR₀ ((show 0 < ε ^ 2 * R₀ by positivity).trans_le ht.1)

end NLW
