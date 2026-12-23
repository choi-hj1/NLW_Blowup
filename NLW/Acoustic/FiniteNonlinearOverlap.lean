module

public import NLW.Acoustic.FiniteNonlinearUniqueness
public import NLW.Acoustic.FiniteNonlinearPatch
import all NLW.Acoustic.FiniteNonlinearUniqueness
import all NLW.Acoustic.FiniteNonlinearEvolution
import all NLW.Acoustic.FiniteNonlinearCauchy
import all NLW.Acoustic.FiniteNonlinearTrace
import all NLW.Acoustic.ShiftedWordLimitAssembly
import all NLW.Acoustic.AcousticOverlapEnergy
import all NLW.Acoustic.TorusSphereProjectionSobolev
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Finite-speed uniqueness for nonlinear acoustic sections -/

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

/-- Squared ambient chord distance to a pole, constant in the phase
coordinates. It is smooth even at the pole and antipode. -/
noncomputable def acousticChordSq (pole : UnitSphere) : C(X, ℝ) :=
  ⟨fun x => ‖(x.2 : Space) - (pole : Space)‖ ^ 2,
    ((continuous_subtypeVal.comp continuous_snd).sub continuous_const).norm.pow 2⟩

/-- The squared chord function has continuous derivatives along every
generator, jointly with its flow parameter. -/
theorem exists_acousticChordSq_flow_derivative (pole : UnitSphere) (J : ℝ) :
    ∃ q : Letter → ℝ → C(X, ℝ),
      (∀ j, Continuous (fun p : ℝ × X => q j p.1 p.2)) ∧
      ∀ j s x, HasDerivAt (fun r => acousticChordSq pole (flow J j r x)) (q j s x) s := by
  let F (j : Letter) (p : ℝ × Space) :=
    ‖shiftedAcousticTangentialRotation J j p.1 p.2 - (pole : Space)‖ ^ 2
  have hF (j : Letter) : ContDiff ℝ ∞ (F j) := by
    let E (p : ℝ × Space) : ℝ × ((ℝ × ℝ) × Space) := (p.1, (0, p.2))
    have hE : ContDiff ℝ ∞ E := contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd)
    have hR := (contDiff_traceAmbientFlow J j).comp hE |>.snd
    exact (contDiff_norm_sq ℝ).comp (hR.sub contDiff_const)
  let Q (j : Letter) (p : ℝ × Space) := fderiv ℝ (F j) p (1, 0)
  have hQc (j : Letter) : Continuous (Q j) := by
    have hd : ContDiff ℝ ∞ (fderiv ℝ (F j)) := (hF j).fderiv_right (by simp)
    exact hd.continuous.clm_apply continuous_const
  let q (j : Letter) (s : ℝ) : C(X, ℝ) :=
    ⟨fun x => Q j (s, (x.2 : Space)),
      (hQc j).comp (continuous_const.prodMk (continuous_subtypeVal.comp continuous_snd))⟩
  refine ⟨q, fun j => (hQc j).comp
    (continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd.snd)), ?_⟩
  intro j s x
  have h := ((hF j).differentiable (by simp) (s, (x.2 : Space))).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s (x.2 : Space)))
  exact h

private theorem exists_acousticTravelingWeight (pole : UnitSphere) (J a R σ : ℝ)
    (q : Letter → ℝ → C(X, ℝ))
    (hqc : ∀ j, Continuous (fun p : ℝ × X => q j p.1 p.2))
    (hq : ∀ j s x, HasDerivAt (fun r => acousticChordSq pole (flow J j r x)) (q j s x) s) :
    ∃ (χ lam : ℝ → C(X, ℝ)),
      (∀ t x, χ t x = expNegInvGlue (R - σ * (t - a) - acousticChordSq pole x)) ∧
      (∀ t x, 0 ≤ lam t x) ∧
      (∀ t, HasDerivAt χ (-σ • lam t) t) ∧
      ∀ j t, HasDerivAt (fun r => (χ t).comp (flow J j r)) (-(lam t * q j 0)) 0 := by
  have hd := expNegInvGlue.contDiff (n := 1)
  let f (t : ℝ) (x : X) := R - σ * (t - a) - acousticChordSq pole x
  let χ (t : ℝ) : C(X, ℝ) := ⟨fun x => expNegInvGlue (f t x),
    hd.continuous.comp (continuous_const.sub (acousticChordSq pole).continuous)⟩
  let lam (t : ℝ) : C(X, ℝ) := ⟨fun x => deriv expNegInvGlue (f t x),
    (hd.continuous_deriv le_rfl).comp
      (continuous_const.sub (acousticChordSq pole).continuous)⟩
  have hc (j : Letter) (t : ℝ) :
      Continuous (fun p : ℝ × X => -(deriv expNegInvGlue (f t (flow J j p.1 p.2)) * q j p.1 p.2)) :=
    (((lam t).continuous.comp (continuous_finiteAcousticTangentialFlow J j)).mul (hqc j)).neg
  have ht (t : ℝ) (x : X) : HasDerivAt (fun s => χ s x) ((-σ • lam t) x) t := by
    change HasDerivAt (fun s => expNegInvGlue (f s x)) (-σ * deriv expNegInvGlue (f t x)) t
    have hi : HasDerivAt (fun s => f s x) (-σ) t := by
      simpa only [f, id_eq, mul_one] using
        ((((hasDerivAt_id t).sub_const a).const_mul σ).const_sub R |>.sub_const (acousticChordSq pole x))
    exact (hd.differentiable one_ne_zero (f t x)).hasDerivAt.scomp t hi
  refine ⟨χ, lam, fun _ _ => rfl,
    fun _ _ => expNegInvGlue.monotone.deriv_nonneg, ?_, ?_⟩
  · intro t
    apply hasDerivAt_continuousMap_of_joint_deriv _ ht
    have hf : Continuous (fun p : ℝ × X => f p.1 p.2) :=
      (continuous_const.sub (continuous_const.mul (continuous_fst.sub continuous_const))).sub
        ((acousticChordSq pole).continuous.comp continuous_snd)
    exact continuous_const.mul ((hd.continuous_deriv le_rfl).comp hf)
  · intro j t
    let F (s : ℝ) := (χ t).comp (flow J j s)
    let F' (s : ℝ) : C(X, ℝ) := -((lam t).comp (flow J j s) * q j s)
    have hp (s : ℝ) (x : X) : HasDerivAt (fun r => F r x) (F' s x) s := by
      have h := (hd.differentiable one_ne_zero
        (f t (flow J j s x))).hasDerivAt.scomp s
          ((hq j s x).const_sub (R - σ * (t - a)))
      change HasDerivAt (fun r => expNegInvGlue (f t (flow J j r x)))
        (-(deriv expNegInvGlue (f t (flow J j s x)) * q j s x)) s
      apply h.congr_deriv
      change (-q j s x) * deriv expNegInvGlue (f t (flow J j s x)) = _
      ring
    have hh := hasDerivAt_continuousMap_of_joint_deriv (hc j t) hp 0
    simpa only [F, F', finiteAcousticTangentialFlow_zero, ContinuousMap.comp_id] using hh

private theorem inner_lift_nonpos (u v : C(X, Vec))
    (h : ∀ x, u x ⬝ᵥ v x ≤ 0) : inner ℝ (lift u) (lift v) ≤ 0 := by
  rw [PiLp.inner_apply]
  simp only [L2.inner_def]
  rw [← integral_finsetSum _ (fun i _ => L2.integrable_inner (lift u i) (lift v i))]
  apply integral_nonpos_of_ae
  filter_upwards [shiftedAcousticArrayToL2_ae u, shiftedAcousticArrayToL2_ae v] with x hu hv
  simpa only [dotProduct, RCLike.inner_apply, conj_trivial, hu, hv, mul_comm, Pi.zero_apply] using h x

private theorem chordCutoff_hilbert
    {a b J c K B L R σ : ℝ} (pole : UnitSphere) (hab : a ≤ b)
    (hc : 0 < c) (hK : 0 ≤ K) (hB : 0 ≤ B) (hL : 0 ≤ L) (hσ : 0 ≤ σ)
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
    (hspeed : ∀ t ∈ Ioo a b, ∀ x : X, acousticChordSq pole x < R → ∀ z : Vec,
      0 ≤ z ⬝ᵥ (Matrix.of (σ • m t x + ∑ j, q j 0 x • s j t x) *ᵥ z))
    (hinit : ∀ x : X, acousticChordSq pole x < R → w a x = 0) :
    ∀ t ∈ Icc a b, ∀ x : X, acousticChordSq pole x + σ * (t - a) < R → w t x = 0 := by
  obtain ⟨χ, lam, hχ, hlam, hχt, hχd⟩ := exists_acousticTravelingWeight pole J a R σ q hqc hq
  let U (t : ℝ) := χ t • w t
  let V (t : ℝ) := χ t • v t + (-σ • lam t) • w t
  let D (j : Letter) (t : ℝ) := χ t • d j t + (-(lam t * q j 0)) • w t
  let T (t : ℝ) := σ • m t + ∑ j, q j 0 • s j t
  let G (t : ℝ) := (-lam t) • act (T t) (w t)
  have hχ₀ (t : ℝ) (ht : a ≤ t) (x : X) (hx : R ≤ acousticChordSq pole x) : χ t x = 0 := by
    rw [hχ, expNegInvGlue.zero_iff_nonpos]
    linarith [mul_nonneg hσ (sub_nonneg.mpr ht)]
  have hχp (t : ℝ) (x : X) : 0 ≤ χ t x := by rw [hχ]; exact expNegInvGlue.nonneg _
  have hχc : ContinuousOn χ (Icc a b) := HasDerivAt.continuousOn fun t _ => hχt t
  have hUc : ContinuousOn U (Icc a b) := hχc.smul hw
  have hUt (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt U (V t) t :=
    (hχt t).fun_smul (hwd t ht)
  have hUx (t : ℝ) (ht : t ∈ Ioo a b) (j : Letter) :
      HasShiftedAcousticTangentialDeriv J j (lift (U t)) (lift (D j t)) := by
    apply strong_flow_derivative
    have hh := (hχd j t).fun_smul (hwdx t ht j)
    rw [finiteAcousticTangentialFlow_zero, ContinuousMap.comp_id, ContinuousMap.comp_id] at hh
    apply hh.congr_of_eventuallyEq
    exact Eventually.of_forall fun z => ContinuousMap.ext fun x => rfl
  have hG (t : ℝ) (ht : t ∈ Ioo a b) : inner ℝ (lift (U t)) (lift (G t)) ≤ 0 := by
    apply inner_lift_nonpos
    intro x
    by_cases hx : acousticChordSq pole x < R
    · change (χ t x • w t x) ⬝ᵥ ((-lam t x) • (Matrix.of (T t x) *ᵥ w t x)) ≤ 0
      rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc]
      apply mul_nonpos_of_nonpos_of_nonneg
      · exact mul_nonpos_of_nonneg_of_nonpos (hχp t x) (neg_nonpos.mpr (hlam t x))
      · simpa only [T, add_apply, sum_apply, smul_apply, ContinuousMap.smul_apply'] using
          hspeed t ht x hx (w t x)
    · change (χ t x • w t x) ⬝ᵥ G t x ≤ 0
      rw [hχ₀ t ht.1.le x (le_of_not_gt hx), zero_smul, zero_dotProduct]
  have hres (t : ℝ) (ht : t ∈ Ioo a b) : ‖lift (χ t • r t)‖ ≤ (6 * (6 * L)) * ‖lift (U t)‖ := by
    apply norm_lift_le_of_pointwise hL
    intro x
    change ‖χ t x • r t x‖ ≤ L * ‖χ t x • w t x‖
    rw [norm_smul, norm_smul, mul_left_comm L]
    by_cases hx : acousticChordSq pole x < R
    · exact mul_le_mul_of_nonneg_left (hr t ht x hx) (norm_nonneg _)
    · simp only [hχ₀ t ht.1.le x (le_of_not_gt hx), norm_zero, zero_mul, le_refl]
  have hEq (t : ℝ) (ht : t ∈ Ioo a b) :
      mult (m t) (lift (V t)) + ∑ j, mult (s j t) (lift (D j t)) = lift (χ t • r t) + lift (G t) := by
    have he : act (m t) (V t) + ∑ j, act (s j t) (D j t) = χ t • r t + G t := by
      apply ContinuousMap.ext
      intro x
      have hloc : χ t x • (Matrix.of (m t x) *ᵥ v t x + ∑ j, Matrix.of (s j t x) *ᵥ d j t x) =
          χ t x • r t x := by
        by_cases hx : acousticChordSq pole x < R
        · rw [heq t ht x hx]
        · rw [hχ₀ t ht.1.le x (le_of_not_gt hx), zero_smul, zero_smul]
      have hT : Matrix.of (T t x) = σ • Matrix.of (m t x) +
          ∑ j, q j 0 x • Matrix.of (s j t x) := by
        ext i k
        simp only [T, add_apply, sum_apply, smul_apply, ContinuousMap.smul_apply', Matrix.of_apply,
          Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, Pi.add_apply, Pi.smul_apply, Finset.sum_apply]
      simp only [V, D, G, add_apply, sum_apply, ContinuousMap.smul_apply', smul_apply, neg_apply,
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
    · rw [hχ₀ a le_rfl x (le_of_not_gt hx), zero_smul]
  have hz := shifted_acoustic_difference_eq_zero_of_dissipative_forcing hab hc hK hB
    (show 0 ≤ 6 * (6 * L) by positivity) (shiftedAcousticArrayToL2.continuous.comp_continuousOn hUc) hm
    (fun t ht => shiftedAcousticArrayToL2.hasFDerivAt.comp_hasDerivAt t (hUt t ht))
    hAd hcoer hAs hSs hSd hUx hEq hAb hSb hres hG hzero
  intro t ht x hx
  have he : U t = 0 := shiftedAcousticArrayToL2_injective (by rw [map_zero]; exact hz ht)
  have hv : χ t x • w t x = 0 := congrArg (fun W : C(X, Vec) => W x) he
  have hχ' : 0 < χ t x := by rw [hχ]; exact expNegInvGlue.pos_of_pos (by linarith)
  exact (smul_eq_zero.mp hv).resolve_left hχ'.ne'

private theorem matrix_quadratic_lower (A : Mat) (z : Vec) {B : ℝ} (hB : 0 ≤ B)
    (hA : ∀ i j, |A i j| ≤ B) :
    -(6 * B) * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of A *ᵥ z) := by
  have hterm (i j : Fin 6) : -(B * (z i ^ 2 + z j ^ 2) / 2) ≤ z i * (A i j * z j) := by
    have hprod : |z i| * |z j| ≤ (z i ^ 2 + z j ^ 2) / 2 := by
      nlinarith only [sq_nonneg (|z i| - |z j|), sq_abs (z i), sq_abs (z j)]
    have hh : |z i * (A i j * z j)| ≤ B * ((z i ^ 2 + z j ^ 2) / 2) := by
      rw [abs_mul, abs_mul]
      calc
        _ = |A i j| * (|z i| * |z j|) := by ring
        _ ≤ B * ((z i ^ 2 + z j ^ 2) / 2) :=
          mul_le_mul (hA i j) hprod (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hB
    exact (neg_le_neg (hh.trans_eq (by ring))).trans (neg_abs_le _)
  conv_rhs => simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
  have he : ∑ i : Fin 6, ∑ j : Fin 6, -(B * (z i ^ 2 + z j ^ 2) / 2) =
      -(6 * B) * (∑ i, z i ^ 2) := by
    simp only [mul_add, add_div, neg_add, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, ← Finset.mul_sum,
      ← Finset.sum_div, Finset.sum_neg_distrib]
    ring
  rw [← he]
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j

private theorem exists_acousticChordSpeed
    {a b c : ℝ} (hc : 0 < c) (q : Letter → ℝ → C(X, ℝ))
    (m : ℝ → C(X, Mat)) (s : Letter → ℝ → C(X, Mat))
    (hs : ∀ j, ContinuousOn (s j) (Icc a b))
    (hm : ∀ t ∈ Icc a b, ∀ x : X, ∀ z : Vec,
      c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of (m t x) *ᵥ z)) :
    ∃ σ > (0 : ℝ), ∀ t ∈ Icc a b, ∀ x : X, ∀ z : Vec,
      0 ≤ z ⬝ᵥ (Matrix.of (σ • m t x + ∑ j, q j 0 x • s j t x) *ᵥ z) := by
  let Q (t : ℝ) : C(X, Mat) := ∑ j, q j 0 • s j t
  have hQ : ContinuousOn Q (Icc a b) :=
    continuousOn_finsetSum _ fun j _ =>
      (continuousOn_const : ContinuousOn (fun _ : ℝ => q j 0) (Icc a b)).smul (hs j)
  obtain ⟨B, hB, hQb⟩ := continuousOn_norm_bounded hQ
  let σ := (6 * B + 1) / c
  have hσ : 0 < σ := div_pos (by positivity) hc
  refine ⟨σ, hσ, fun t ht x z => ?_⟩
  have hB' (i j : Fin 6) : |Q t x i j| ≤ B :=
    (norm_le_pi_norm (Q t x i) j).trans
      ((norm_le_pi_norm (Q t x) i).trans (((Q t).norm_coe_le_norm x).trans (hQb t ht)))
  have hq := matrix_quadratic_lower (Q t x) z hB hB'
  have hsum : Matrix.of (σ • m t x + ∑ j, q j 0 x • s j t x) =
      σ • Matrix.of (m t x) + Matrix.of (Q t x) := by
    ext i k
    simp only [Q, sum_apply, ContinuousMap.smul_apply', Matrix.of_apply, Matrix.add_apply,
      Matrix.smul_apply, Pi.add_apply, Pi.smul_apply]
  rw [hsum, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hh := mul_le_mul_of_nonneg_left (hm t ht x z) hσ.le
  rw [← mul_assoc, show σ * c = 6 * B + 1 from div_mul_cancel₀ _ hc.ne'] at hh
  have hn : 0 ≤ ∑ i, z i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (z i)
  nlinarith only [hh, hq, hn]

/-- Two local acoustic evolutions agree in a shrinking squared-chord cap
when their initial sections and coefficient outputs agree there. For the
coefficient comparison both backgrounds are evaluated at the second
solution's state. The backgrounds may differ outside the cap. -/
theorem finiteAcousticLocalEvolution_eq_on_shrinking_cap
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ J : ℝ) (Ω : ℝ × ℝ)
    {a b c₁ c₂ R R₀ : ℝ} (hab : a ≤ b) (hc : 0 < c₁) (hR : R < R₀)
    (pole : UnitSphere) {k : ℕ} (hk : 1 ≤ k)
    {B₁ B₂ : ℝ → C(X, FiniteAcousticBackground)} (hB₁ : ContDiff ℝ 1 B₁)
    {Bx : Letter → ℝ → C(X, FiniteAcousticBackground)}
    (hBxc : ∀ j, ContinuousOn (Bx j) (Icc a b))
    (hBx : ∀ t ∈ Icc a b, ∀ j, HasDerivAt (fun s => (B₁ t).comp (flow J j s)) (Bx j t) 0)
    {g₁ g₂ : C(X, Vec)} {G₁ G₂ : List Letter → ℝ → C(X, Vec)} {V₁ V₂ : ℝ → C(X, Vec)}
    (h₁ : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B₁ a b c₁ k g₁ G₁ V₁)
    (h₂ : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B₂ a b c₂ k g₂ G₂ V₂)
    (hcompat : ∀ t ∈ Icc a b, ∀ x : X, acousticChordSq pole x < R₀ →
      (B₁ t x, G₂ [] t x) ∈ finiteAcousticPointDomain mode ε α ℓ γ ∧
        finiteAcousticPointCoefficients mode ε α ℓ δ γ (B₁ t x, G₂ [] t x) =
          finiteAcousticPointCoefficients mode ε α ℓ δ γ (B₂ t x, G₂ [] t x))
    (hinit : ∀ x : X, acousticChordSq pole x < R₀ → g₁ x = g₂ x) :
    ∃ σ > (0 : ℝ), ∀ t ∈ Icc a b, ∀ x : X,
      acousticChordSq pole x + σ * (t - a) < R → G₁ [] t x = G₂ [] t x := by
  let I := Icc a b
  let u := G₁ []
  let v := G₂ []
  let ux (j : Letter) := G₁ [j]
  let vx (j : Letter) := G₂ [j]
  let P (w : ℝ → C(X, Vec)) (t : ℝ) := (B₁ t).prodMk (w t)
  let C (t : ℝ) := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ (P u t)
  let C₂ (t : ℝ) := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ ((B₂ t).prodMk (v t))
  have hu := h₁.2.2.1 [] (Nat.zero_le _)
  have hv := h₂.2.2.1 [] (Nat.zero_le _)
  have hut (t : ℝ) (ht : t ∈ I) := (h₁.2.2.2.2 t ht).1
  have hvt (t : ℝ) (ht : t ∈ I) := (h₂.2.2.2.2 t ht).1
  have hux (t : ℝ) (ht : t ∈ I) (j : Letter) :
      HasDerivAt (fun s => (u t).comp (flow J j s)) (ux j t) 0 := by
    simpa only [finiteAcousticTangentialFlow_zero, ContinuousMap.comp_id] using
      h₁.2.2.2.1 t ht [] (show 0 < k by omega) j 0
  have hvx (t : ℝ) (ht : t ∈ I) (j : Letter) :
      HasDerivAt (fun s => (v t).comp (flow J j s)) (vx j t) 0 := by
    simpa only [finiteAcousticTangentialFlow_zero, ContinuousMap.comp_id] using
      h₂.2.2.2.1 t ht [] (show 0 < k by omega) j 0
  have hPc (w : ℝ → C(X, Vec)) (hw : ContinuousOn w I) : ContinuousOn (P w) I :=
    section_pair_continuousOn hB₁.continuous.continuousOn hw
  have hpu (t : ℝ) (ht : t ∈ I) (x : X) :
      P u t x ∈ finiteAcousticPointDomain mode ε α ℓ γ := ((h₁.2.2.2.2 t ht).2 x).1
  have hpv (t : ℝ) (ht : t ∈ I) (x : X) :
      ((B₂ t).prodMk (v t)) x ∈ finiteAcousticPointDomain mode ε α ℓ γ := ((h₂.2.2.2.2 t ht).2 x).1
  let D := {y : I × X | acousticChordSq pole y.2 ≤ R}
  have hD : IsCompact D :=
    (isClosed_le ((acousticChordSq pole).continuous.comp continuous_snd) continuous_const).isCompact
  let p (w : ℝ → C(X, Vec)) (y : I × X) : FiniteAcousticPoint := P w y.1 y.2
  have hpc (w : ℝ → C(X, Vec)) (hw : ContinuousOn w I) : Continuous (p w) :=
    continuous_section_eval (hPc w hw)
  let K := range (p u) ∪ p v '' D
  have hK : IsCompact K := (isCompact_range (hpc u hu)).union (hD.image (hpc v hv))
  have hKU : K ⊆ finiteAcousticPointDomain mode ε α ℓ γ := by
    rintro _ (⟨⟨t, x⟩, rfl⟩ | ⟨⟨t, x⟩, hx, rfl⟩)
    · exact hpu t t.property x
    · exact (hcompat t t.property x (lt_of_le_of_lt (show acousticChordSq pole x ≤ R from hx) hR)).1
  obtain ⟨N, _, hKN, F₀, hF₀, hFN⟩ := exists_smooth_eqOn_open_near_compact
    (isOpen_finiteAcousticPointDomain mode hε α ℓ γ) hK hKU
    (contDiffOn_finiteAcousticPointCoefficients mode hε α ℓ δ γ)
  have hFu₀ (t : ℝ) (ht : t ∈ I) (x : X) :
      F₀ (P u t x) = ((C t).1 x, fun j => (C t).2.1 j x, (C t).2.2.1 x, (C t).2.2.2 x) := by
    have he : P u t x ∈ K := Or.inl (mem_range_self (f := p u) (⟨t, ht⟩, x))
    exact (hFN (hKN he)).trans
      (finiteAcousticSectionCoefficientsOfPoint_apply mode hε α ℓ δ γ (P u t) (hpu t ht) x).symm
  have hFv₀ (t : ℝ) (ht : t ∈ I) (x : X) (hx : acousticChordSq pole x ≤ R) :
      F₀ (P v t x) = ((C₂ t).1 x, fun j => (C₂ t).2.1 j x, (C₂ t).2.2.1 x, (C₂ t).2.2.2 x) := by
    have hkv : P v t x ∈ K := Or.inr (mem_image_of_mem (p v) (show (⟨t, ht⟩, x) ∈ D from hx))
    exact ((hFN (hKN hkv)).trans (hcompat t ht x (hx.trans_lt hR)).2).trans
      (finiteAcousticSectionCoefficientsOfPoint_apply mode hε α ℓ δ γ
        ((B₂ t).prodMk (v t)) (hpv t ht) x).symm
  let s₁ (t : ℝ) := finiteAcousticGeneratorFlux Ω (C t).2.1
  let s₂ (t : ℝ) := finiteAcousticGeneratorFlux Ω (C₂ t).2.1
  let F := expandAcousticPointCoefficients Ω ∘ F₀
  have hF₁ : ContDiff ℝ 1 F := (contDiff_expandAcousticPointCoefficients Ω).comp (hF₀.of_le (by simp))
  have hFu (t : ℝ) (ht : t ∈ I) (x : X) :
      F (P u t x) = ((C t).1 x, fun j => s₁ t j x, (C t).2.2.1 x, (C t).2.2.2 x) := by
    change expandAcousticPointCoefficients Ω (F₀ (P u t x)) = _
    rw [hFu₀ t ht x]
    exact expandAcousticPointCoefficients_readback Ω (C t) x
  have hFv (t : ℝ) (ht : t ∈ I) (x : X) (hx : acousticChordSq pole x ≤ R) :
      F (P v t x) = ((C₂ t).1 x, fun j => s₂ t j x, (C₂ t).2.2.1 x, (C₂ t).2.2.2 x) := by
    change expandAcousticPointCoefficients Ω (F₀ (P v t x)) = _
    rw [hFv₀ t ht x hx]
    exact expandAcousticPointCoefficients_readback Ω (C₂ t) x
  let pt (t : ℝ) := (deriv B₁ t).prodMk (V₁ t)
  let px (j : Letter) (t : ℝ) := (Bx j t).prodMk (ux j t)
  have hpt (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt (P u) (pt t) t :=
    section_pair_derivative (hB₁.differentiable one_ne_zero t).hasDerivAt
      ((hut t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  have hpx (t : ℝ) (ht : t ∈ I) (j : Letter) :
      HasDerivAt (fun s => (P u t).comp (flow J j s)) (px j t) 0 :=
    section_pair_derivative (hBx t ht j) (hux t ht j)
  obtain ⟨A, A', S, S', M, B, hA, hS, hAc, hAd, hSd, hM, hB, hAb, hSb⟩ :=
    coefficient_operators hF₁ (hPc u hu) hpt hpx
      (section_pair_continuousOn (hB₁.continuous_deriv le_rfl).continuousOn h₁.2.1)
      (fun j => section_pair_continuousOn (hBxc j) (h₁.2.2.1 [j] hk))
      (fun t ht x => congrArg Prod.fst (hFu t ht x))
      (fun t ht j x => congrArg (fun z : GeneratorCoefficients => z.2.1 j) (hFu t ht x))
  let rest (w : ℝ → C(X, Vec)) (y : I × X) :
      FiniteAcousticPoint × (Vec × (Letter → Vec)) :=
    (P w y.1 y.2, V₂ y.1 y.2, fun j => vx j y.1 y.2)
  have hrest (w : ℝ → C(X, Vec)) (hw : ContinuousOn w I) : Continuous (rest w) :=
    (hpc w hw).prodMk ((continuous_section_eval h₂.2.1).prodMk
      (continuous_pi fun j => continuous_section_eval (h₂.2.2.1 [j] hk)))
  let K' := range (rest u) ∪ range (rest v)
  have hK' : IsCompact K' := (isCompact_range (hrest u hu)).union (isCompact_range (hrest v hv))
  have hrC : Continuous (point_residual F) := (contDiff_point_residual hF₁).continuous
  have hloc : LocallyLipschitzOn K' (point_residual F) := by
    intro x _
    obtain ⟨L, Z, hZ, hLip⟩ := ((contDiff_point_residual hF₁).contDiffAt
      (x := x)).exists_lipschitzOnWith
    exact ⟨L, Z, mem_nhdsWithin_of_mem_nhds hZ, hLip⟩
  obtain ⟨L, hLip⟩ := hloc.exists_lipschitzOnWith_of_compact hK'
  let r (t : ℝ) : C(X, Vec) :=
    ⟨fun x => point_residual F (P u t x, V₂ t x, fun j => vx j t x) -
      point_residual F (P v t x, V₂ t x, fun j => vx j t x),
      (hrC.comp ((P u t).continuous.prodMk ((V₂ t).continuous.prodMk
        (continuous_pi fun j => (vx j t).continuous)))).sub
      (hrC.comp ((P v t).continuous.prodMk ((V₂ t).continuous.prodMk
        (continuous_pi fun j => (vx j t).continuous))))⟩
  have hr (t : ℝ) (ht : t ∈ I) (x : X) : ‖r t x‖ ≤ (L : ℝ) * ‖(u t - v t) x‖ := by
    let y : I × X := (⟨t, ht⟩, x)
    have hl := hLip.dist_le_mul (x := rest u y) (y := rest v y)
      (Or.inl (mem_range_self y)) (Or.inr (mem_range_self y))
    change dist (point_residual F (rest u y)) (point_residual F (rest v y)) ≤ (L : ℝ) *
      dist ((B₁ t x, u t x), V₂ t x, fun j => vx j t x)
        ((B₁ t x, v t x), V₂ t x, fun j => vx j t x) at hl
    rw [dist_eq_norm, Prod.dist_eq, Prod.dist_eq, dist_self, dist_self,
      max_eq_right dist_nonneg, max_eq_left dist_nonneg, dist_eq_norm] at hl
    exact hl
  have heq (t : ℝ) (ht : t ∈ I) (x : X) (hx : acousticChordSq pole x < R) :
      Matrix.of ((C t).1 x) *ᵥ (V₁ t - V₂ t) x +
        ∑ j, Matrix.of (s₁ t j x) *ᵥ (ux j t - vx j t) x = r t x := by
    change _ = point_residual F (P u t x, V₂ t x, fun j => vx j t x) -
      point_residual F (P v t x, V₂ t x, fun j => vx j t x)
    have huE := ((h₁.2.2.2.2 t ht).2 x).2.2
    have hvE := ((h₂.2.2.2.2 t ht).2 x).2.2
    change Matrix.of ((C t).1 x) *ᵥ V₁ t x +
      (∑ j, Matrix.of ((C t).2.1 j x) *ᵥ finiteAcousticClockDirections Ω (fun i => ux i t x) j) =
      Matrix.of ((C t).2.2.1 x) *ᵥ u t x + (C t).2.2.2 x at huE
    change Matrix.of ((C₂ t).1 x) *ᵥ V₂ t x +
      (∑ j, Matrix.of ((C₂ t).2.1 j x) *ᵥ finiteAcousticClockDirections Ω (fun i => vx i t x) j) =
      Matrix.of ((C₂ t).2.2.1 x) *ᵥ v t x + (C₂ t).2.2.2 x at hvE
    rw [sum_physicalFlux_eq_generator Ω _ (fun i => ux i t x) x] at huE
    rw [sum_physicalFlux_eq_generator Ω _ (fun i => vx i t x) x] at hvE
    simp only [point_residual, hFu t ht x, hFv t ht x hx.le, sub_apply, Matrix.mulVec_sub,
      Finset.sum_sub_distrib]
    change _ = (Matrix.of ((C t).2.2.1 x) *ᵥ u t x + (C t).2.2.2 x -
        (Matrix.of ((C t).1 x) *ᵥ V₂ t x + ∑ j, Matrix.of (s₁ t j x) *ᵥ vx j t x)) -
      (Matrix.of ((C₂ t).2.2.1 x) *ᵥ v t x + (C₂ t).2.2.2 x -
        (Matrix.of ((C₂ t).1 x) *ᵥ V₂ t x + ∑ j, Matrix.of (s₂ t j x) *ᵥ vx j t x))
    rw [← huE, ← hvE]
    abel
  have hMass (t : ℝ) (ht : t ∈ I) (x : X) (z : Vec) :
      c₁ * (∑ i, z i ^ 2) ≤ z ⬝ᵥ (Matrix.of ((C t).1 x) *ᵥ z) := ((h₁.2.2.2.2 t ht).2 x).2.1 z
  have hcoer (t : ℝ) (ht : t ∈ I) (z : H) : c₁ * ‖z‖ ^ 2 ≤ inner ℝ z (mult (C t).1 z) := by
    apply finiteAcousticSectionCoefficientsOfPoint_coercive mode hε α ℓ δ γ (P u t) (hpu t ht)
    intro x y
    rw [← congrArg Prod.fst (finiteAcousticSectionCoefficientsOfPoint_apply mode hε α ℓ δ γ
      (P u t) (hpu t ht) x)]
    exact hMass t ht x y
  have hms (t : ℝ) (ht : t ∈ I) := actual_section_symmetry mode hε α ℓ δ γ Ω (P u t) (hpu t ht)
  have hSc (j : Letter) : ContinuousOn (fun t => s₁ t j) I := by
    let F' (p : FiniteAcousticPoint) := (F p).2.1 j
    have hf' := (contDiff_pi.mp hF₁.snd.fst) j |>.continuous
    have he (t : ℝ) (ht : t ∈ I) :
        (⟨F', hf'⟩ : C(FiniteAcousticPoint, Mat)).comp (P u t) = s₁ t j :=
      ContinuousMap.ext fun x => congrArg (fun z : GeneratorCoefficients => z.2.1 j) (hFu t ht x)
    exact ((ContinuousMap.continuous_postcomp _).comp_continuousOn (hPc u hu)).congr
      (fun t ht => (he t ht).symm)
  obtain ⟨q, hqc, hq⟩ := exists_acousticChordSq_flow_derivative pole J
  obtain ⟨σ, hσ, hsigma⟩ := exists_acousticChordSpeed hc q (fun t => (C t).1)
    (fun j t => s₁ t j) hSc hMass
  have huniq := chordCutoff_hilbert pole hab hc hM hB L.coe_nonneg hσ.le q hqc hq
    (fun t => u t - v t) (fun t => V₁ t - V₂ t) r (fun j t => ux j t - vx j t)
    (fun t => (C t).1) (fun j t => s₁ t j) A' S' (hu.sub hv)
    (hAc.congr fun t ht => (hA t ht).symm)
    (fun t ht => ((hut t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).sub
      ((hvt t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)))
    (fun t ht => (hAd t ht).congr_of_eventuallyEq
      (mem_of_superset (Icc_mem_nhds ht.1 ht.2) fun s hs => (hA s hs).symm))
    hcoer (fun t ht => (hms t (Ioo_subset_Icc_self ht)).1)
    (fun t ht => (hms t (Ioo_subset_Icc_self ht)).2)
    (fun t ht j => hS t (Ioo_subset_Icc_self ht) j ▸ hSd t (Ioo_subset_Icc_self ht) j)
    (fun t ht j => (hux t (Ioo_subset_Icc_self ht) j).sub (hvx t (Ioo_subset_Icc_self ht) j))
    (fun t ht => hAb t (Ioo_subset_Icc_self ht))
    (fun t ht => hSb t (Ioo_subset_Icc_self ht)) (fun t ht x hx => heq t (Ioo_subset_Icc_self ht) x hx)
    (fun t ht x _ => hr t (Ioo_subset_Icc_self ht) x)
    (fun t ht x _ => hsigma t (Ioo_subset_Icc_self ht) x)
    (fun x hx => by change (G₁ [] a - G₂ [] a) x = 0; rw [h₁.1, h₂.1, sub_apply, hinit x (hx.trans hR), sub_self])
  exact ⟨σ, hσ, fun t ht x hx => sub_eq_zero.mp (huniq t ht x hx)⟩

/-- A smooth ambient background has continuous derivatives in the
continuous-section norm along every angular and phase generator. -/
theorem exists_finiteAcousticBackground_flow_words (J : ℝ)
    (B : ℝ → C(X, FiniteAcousticBackground))
    (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (y : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = F (t, (θ, y))) :
    ∃ Bx : Letter → ℝ → C(X, FiniteAcousticBackground),
      (∀ j, Continuous (Bx j)) ∧
      ∀ t j, HasDerivAt (fun s => (B t).comp (flow J j s)) (Bx j t) 0 := by
  obtain ⟨_, hwords, _⟩ := finiteAcousticBackground_regular_of_ambient J B F hF hB
  let Bx (j : Letter) (t : ℝ) : C(X, FiniteAcousticBackground) :=
    ⟨finiteTrialWord J [j] (B t), (hwords [j]).comp (continuous_const.prodMk continuous_id)⟩
  refine ⟨Bx, fun j => ContinuousMap.continuous_of_continuous_uncurry _ (hwords [j]), ?_⟩
  intro t j
  let b (s : ℝ) := (B t).comp (flow J j s)
  let f (p : ℝ × ((ℝ × ℝ) × Space)) := F (t, traceAmbientFlow J j p.1 p.2)
  have hf : ContDiff ℝ ∞ f :=
    hF.comp (contDiff_const.prodMk (contDiff_traceAmbientFlow J j))
  have hb (s : ℝ) (θ : ℝ × ℝ) (y : UnitSphere) :
      b s (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = f (s, (θ, y)) := by
    change B t (traceFlow J j s (traceCoverMap (θ, y))) = _
    rw [← traceCoverMap_flow]
    exact hB t (traceCoverFlow J j s (θ, y)).1 (traceCoverFlow J j s (θ, y)).2
  have hbDiff := (finiteAcousticBackground_regular_of_ambient J b f hf hb).1.differentiable
    (by simp) 0
  have hder : deriv b 0 = Bx j t := by
    apply ContinuousMap.ext
    intro x
    let ev : C(X, FiniteAcousticBackground) →L[ℝ] FiniteAcousticBackground := ContinuousMap.evalCLM ℝ x
    have hd := (ev.hasFDerivAt.comp_hasDerivAt 0 hbDiff.hasDerivAt).deriv
    change deriv (fun r => B t (finiteTrialFlow J j r x)) 0 = _
      at hd
    exact hd.symm
  rw [← hder]
  exact hbDiff.hasDerivAt

/-- On any smaller closed chord cap strictly inside the region of initial
and coefficient agreement, two evolutions agree for a positive time.
The first auxiliary background can be any smooth ambient extension. -/
theorem finiteAcousticLocalEvolution_eq_on_smaller_cap
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0) (α ℓ δ γ J : ℝ) (Ω : ℝ × ℝ)
    {a b c₁ c₂ r R : ℝ} (hab : a < b) (hc : 0 < c₁) (hr : r < R)
    (pole : UnitSphere) {k : ℕ} (hk : 1 ≤ k)
    {B₁ B₂ : ℝ → C(X, FiniteAcousticBackground)}
    (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (y : UnitSphere),
      B₁ t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = F (t, (θ, y)))
    {g₁ g₂ : C(X, Vec)} {G₁ G₂ : List Letter → ℝ → C(X, Vec)} {V₁ V₂ : ℝ → C(X, Vec)}
    (h₁ : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B₁ a b c₁ k g₁ G₁ V₁)
    (h₂ : FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B₂ a b c₂ k g₂ G₂ V₂)
    (hcompat : ∀ t ∈ Icc a b, ∀ x : X, acousticChordSq pole x < R →
      (B₁ t x, G₂ [] t x) ∈ finiteAcousticPointDomain mode ε α ℓ γ ∧
        finiteAcousticPointCoefficients mode ε α ℓ δ γ (B₁ t x, G₂ [] t x) =
          finiteAcousticPointCoefficients mode ε α ℓ δ γ (B₂ t x, G₂ [] t x))
    (hinit : ∀ x : X, acousticChordSq pole x < R → g₁ x = g₂ x) :
    ∃ T > (0 : ℝ), a + T ≤ b ∧
      ∀ t ∈ Icc a (a + T), ∀ x : X, acousticChordSq pole x ≤ r → G₁ [] t x = G₂ [] t x := by
  have hB₁ := (finiteAcousticBackground_regular_of_ambient J B₁ F hF hB).1.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  obtain ⟨Bx, hBxc, hBx⟩ := exists_finiteAcousticBackground_flow_words J B₁ F hF hB
  let R₁ := (r + R) / 2
  have hr₁ : r < R₁ := by dsimp [R₁]; linarith
  have hR₁ : R₁ < R := by dsimp [R₁]; linarith
  obtain ⟨σ, hσ, he⟩ := finiteAcousticLocalEvolution_eq_on_shrinking_cap mode hε α ℓ δ γ J Ω
    hab.le hc hR₁ pole hk hB₁ (fun j => (hBxc j).continuousOn) (fun t _ j => hBx t j) h₁ h₂ hcompat hinit
  let T := min (b - a) ((R₁ - r) / (2 * σ))
  have hT : 0 < T := lt_min (sub_pos.mpr hab) (div_pos (sub_pos.mpr hr₁) (by positivity))
  have hTb : a + T ≤ b := by linarith [min_le_left (b - a) ((R₁ - r) / (2 * σ))]
  refine ⟨T, hT, hTb, fun t ht x hx => he t ⟨ht.1, ht.2.trans hTb⟩ x ?_⟩
  have hmul : (t - a) * (2 * σ) ≤ R₁ - r := by
    apply (le_div_iff₀ (show 0 < 2 * σ by positivity)).mp
    exact (show t - a ≤ T by linarith [ht.2]).trans (min_le_right _ _)
  nlinarith only [hmul, hx, hr₁]

end NLW
