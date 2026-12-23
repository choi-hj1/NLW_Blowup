module

public import NLW.Oscillator.HillPeriod
public import NLW.Oscillator.CurrentDerivative
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

import NLW.Oscillator.LinearJet
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring

/-!
# Normalized traveling Hill frames

The real scaled fundamental matrix transports the positive-current eigenvector.
Removing its Bloch phase gives an antiperiodic column, and its conjugate gives
the opposite traveling direction.
-/

public section

open scoped Matrix ComplexConjugate

namespace NLW

/-- Complex evolution by the actual real scaled fundamental matrix. -/
@[expose] noncomputable def hillEvolvedVector (k : ℝ) {V : ℝ → ℝ} (hV : Continuous V)
    (z : Fin 2 → ℂ) (t : ℝ) : Fin 2 → ℂ :=
  ((normalizedHillTransfer k hV 0 t).map Complex.ofRealHom) *ᵥ z

/-- The untwisted evolution starts at the prescribed vector. -/
theorem hill_evolved_vector_zero {k : ℝ} {V : ℝ → ℝ} (hV : Continuous V)
    (hk : k ≠ 0) (z : Fin 2 → ℂ) : hillEvolvedVector k hV z 0 = z := by
  rw [hillEvolvedVector, normalized_hill_transfer_initial hV hk]
  simp

private theorem hasDerivAt_hillEvolvedVector_entry {k : ℝ} {V : ℝ → ℝ}
    (hV : Continuous V) (hk : k ≠ 0) (z : Fin 2 → ℂ) (t : ℝ) (i : Fin 2) :
    HasDerivAt (fun s => hillEvolvedVector k hV z s i)
      ((((scaledHillGenerator k (V t)).map Complex.ofRealHom) *ᵥ
        hillEvolvedVector k hV z t) i) t := by
  have h (j : Fin 2) := hasDerivAt_pi.mp
    (hasDerivAt_pi.mp (hasDerivAt_normalizedHillTransfer (a := 0) hV hk t) i) j
  have hc (j : Fin 2) :
      HasDerivAt (fun s => (↑(normalizedHillTransfer k hV 0 s i j) : ℂ))
        (↑((scaledHillGenerator k (V t) * normalizedHillTransfer k hV 0 t) i j) : ℂ) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (h j)
  have hd := ((hc 0).mul_const (z 0)).fun_add ((hc 1).mul_const (z 1))
  unfold hillEvolvedVector
  rw [Matrix.mulVec_mulVec, ← Matrix.map_mul (f := Complex.ofRealHom)]
  simpa only [hillEvolvedVector, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.map_apply, Complex.ofRealHom_eq_coe] using hd

/-- The position of the complex frame before twisting solves the scaled Hill equation. -/
theorem hasDerivAt_hillEvolvedVector_zero {k : ℝ} {V : ℝ → ℝ}
    (hV : Continuous V) (hk : k ≠ 0) (z : Fin 2 → ℂ) (t : ℝ) :
    HasDerivAt (fun s => hillEvolvedVector k hV z s 0)
      ((k : ℂ) * hillEvolvedVector k hV z t 1) t := by
  simpa [scaledHillGenerator, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
    hasDerivAt_hillEvolvedVector_entry hV hk z t 0

/-- The scaled velocity of the complex frame before twisting solves the scaled Hill equation. -/
theorem hasDerivAt_hillEvolvedVector_one {k : ℝ} {V : ℝ → ℝ}
    (hV : Continuous V) (hk : k ≠ 0) (z : Fin 2 → ℂ) (t : ℝ) :
    HasDerivAt (fun s => hillEvolvedVector k hV z s 1)
      (-(↑(k + V t / k) : ℂ) * hillEvolvedVector k hV z t 0) t := by
  simpa [scaledHillGenerator, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg,
    neg_add_rev, add_comm] using hasDerivAt_hillEvolvedVector_entry hV hk z t 1

/-- The positive Bloch column, with its phase removed and initial current normalized. -/
@[expose] noncomputable def smallHillFrame (k : ℝ) {V : ℝ → ℝ} (hV : Continuous V)
    (β : ℝ) (z : Fin 2 → ℂ) (t : ℝ) : Fin 2 → ℂ :=
  (Complex.exp ((↑(-β * t) : ℂ) * Complex.I) *
    (↑(Real.sqrt (conj (z 0) * z 1).im) : ℂ)⁻¹) • hillEvolvedVector k hV z t

private theorem hasDerivAt_smallHillFrame_entry {k β : ℝ} {V : ℝ → ℝ}
    (hV : Continuous V) (z : Fin 2 → ℂ) (t : ℝ) (i : Fin 2) {d : ℂ}
    (hd : HasDerivAt (fun s => hillEvolvedVector k hV z s i) d t) :
    HasDerivAt (fun s => smallHillFrame k hV β z s i)
      (Complex.exp ((↑(-β * t) : ℂ) * Complex.I) *
        (↑(Real.sqrt (conj (z 0) * z 1).im) : ℂ)⁻¹ * d -
          (β : ℂ) * Complex.I * smallHillFrame k hV β z t i) t := by
  have h := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id' t).const_mul (-β))).mul_const Complex.I
  have he := (Complex.hasStrictFDerivAt_exp_real _).hasFDerivAt.comp_hasDerivAt t h
  refine ((he.mul_const _).fun_mul hd).congr_deriv ?_
  simp only [smallHillFrame, Pi.smul_apply, smul_eq_mul, Complex.ofRealCLM_apply,
    mul_one, Complex.ofReal_neg, Function.comp_apply]
  change (Complex.exp ((↑(-β * t) : ℂ) * Complex.I) * (-(β : ℂ) * Complex.I)) *
    _ * _ + _ = _
  ring

/-- The position of the normalized frame solves the first twisted Hill equation. -/
theorem hasDerivAt_smallHillFrame_zero {k β : ℝ} {V : ℝ → ℝ}
    (hV : Continuous V) (hk : 0 < k) (z : Fin 2 → ℂ) (t : ℝ) :
    HasDerivAt (fun s => smallHillFrame k hV β z s 0)
      ((k : ℂ) * smallHillFrame k hV β z t 1 -
        (β : ℂ) * Complex.I * smallHillFrame k hV β z t 0) t := by
  refine (hasDerivAt_smallHillFrame_entry hV z t 0
    (hasDerivAt_hillEvolvedVector_zero hV hk.ne' z t)).congr_deriv ?_
  simp only [smallHillFrame, Pi.smul_apply, smul_eq_mul]
  ring

/-- The scaled velocity of the normalized frame solves the second twisted Hill equation. -/
theorem hasDerivAt_smallHillFrame_one {k β : ℝ} {V : ℝ → ℝ}
    (hV : Continuous V) (hk : 0 < k) (z : Fin 2 → ℂ) (t : ℝ) :
    HasDerivAt (fun s => smallHillFrame k hV β z s 1)
      (-(↑(k + V t / k) : ℂ) * smallHillFrame k hV β z t 0 -
        (β : ℂ) * Complex.I * smallHillFrame k hV β z t 1) t := by
  refine (hasDerivAt_smallHillFrame_entry hV z t 1
    (hasDerivAt_hillEvolvedVector_one hV hk.ne' z t)).congr_deriv ?_
  simp only [smallHillFrame, Pi.smul_apply, smul_eq_mul]
  ring

/-- A monodromy eigenvector with multiplier `-exp(iπβ)` gives a π-antiperiodic column. -/
theorem small_hill_frame_add_pi {k β : ℝ} {V : ℝ → ℝ}
    (hV : Continuous V) (hk : 0 < k) (hper : Function.Periodic V Real.pi)
    (z : Fin 2 → ℂ)
    (heig : hillEvolvedVector k hV z Real.pi =
      (-Complex.exp ((↑(β * Real.pi) : ℂ) * Complex.I)) • z) (t : ℝ) :
    smallHillFrame k hV β z (t + Real.pi) = -smallHillFrame k hV β z t := by
  have hshift : hillEvolvedVector k hV z (t + Real.pi) =
      (-Complex.exp ((↑(β * Real.pi) : ℂ) * Complex.I)) • hillEvolvedVector k hV z t := by
    unfold hillEvolvedVector at heig ⊢
    rw [normalized_hill_transfer_zero_period_shift hV hk.ne' hper, Matrix.map_mul (f := Complex.ofRealHom),
      ← Matrix.mulVec_mulVec, heig, Matrix.mulVec_smul]
  have hphase :
      Complex.exp ((↑(-β * (t + Real.pi)) : ℂ) * Complex.I) *
        Complex.exp ((↑(β * Real.pi) : ℂ) * Complex.I) =
          Complex.exp ((↑(-β * t) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  ext i
  simp only [smallHillFrame, hshift, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
  linear_combination -(↑(Real.sqrt (conj (z 0) * z 1).im) : ℂ)⁻¹ *
    hillEvolvedVector k hV z t i * hphase

/-- The normalized frame is periodic over the full angle period. -/
theorem periodic_smallHillFrame {k β : ℝ} {V : ℝ → ℝ}
    (hV : Continuous V) (hk : 0 < k) (hper : Function.Periodic V Real.pi)
    (z : Fin 2 → ℂ)
    (heig : hillEvolvedVector k hV z Real.pi =
      (-Complex.exp ((↑(β * Real.pi) : ℂ) * Complex.I)) • z) :
    Function.Periodic (smallHillFrame k hV β z) (2 * Real.pi) := by
  intro t
  rw [show t + 2 * Real.pi = (t + Real.pi) + Real.pi by ring,
    small_hill_frame_add_pi hV hk hper z heig, small_hill_frame_add_pi hV hk hper z heig,
    neg_neg]

/-- The conjugate column has the same full angle period as the positive column. -/
theorem periodic_smallHillFrame_conj {k β : ℝ} {V : ℝ → ℝ}
    (hV : Continuous V) (hk : 0 < k) (hper : Function.Periodic V Real.pi)
    (z : Fin 2 → ℂ)
    (heig : hillEvolvedVector k hV z Real.pi =
      (-Complex.exp ((↑(β * Real.pi) : ℂ) * Complex.I)) • z) :
    Function.Periodic (fun t i => conj (smallHillFrame k hV β z t i)) (2 * Real.pi) := by
  intro t
  exact congrArg (fun v : Fin 2 → ℂ => fun i => conj (v i))
    (periodic_smallHillFrame hV hk hper z heig t)

/-- The transported and twisted column has unit current at every angle. -/
theorem small_hill_frame_current {k β : ℝ} {V : ℝ → ℝ}
    (hV : Continuous V) (hk : 0 < k) (z : Fin 2 → ℂ)
    (hz : 0 < (conj (z 0) * z 1).im) (t : ℝ) :
    (conj (smallHillFrame k hV β z t 0) * smallHillFrame k hV β z t 1).im = 1 := by
  have hc := hill_current_eq (V := V)
    (hasDerivAt_hillEvolvedVector_zero hV hk.ne' z)
    (hasDerivAt_hillEvolvedVector_one hV hk.ne' z) t 0
  rw [hill_evolved_vector_zero hV hk.ne'] at hc
  let c := (conj (z 0) * z 1).im
  let r : ℂ := Real.sqrt c
  let p := Complex.exp ((↑(-β * t) : ℂ) * Complex.I)
  have hp : conj p * p = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      Complex.norm_exp_ofReal_mul_I, one_pow, Complex.ofReal_one]
  have hr : conj r = r := Complex.conj_ofReal _
  have hs : (Real.sqrt c) ^ 2 = c := Real.sq_sqrt hz.le
  have hmul : r⁻¹ * r⁻¹ = (↑(c⁻¹) : ℂ) := by
    rw [← mul_inv, ← pow_two]
    change ((↑(Real.sqrt c) : ℂ) ^ 2)⁻¹ = _
    rw [← Complex.ofReal_pow, hs, Complex.ofReal_inv]
  change (conj ((p * r⁻¹) * hillEvolvedVector k hV z t 0) *
    ((p * r⁻¹) * hillEvolvedVector k hV z t 1)).im = 1
  rw [map_mul, map_mul, map_inv₀, hr,
    mul_mul_mul_comm (conj p * r⁻¹) _ (p * r⁻¹),
    mul_mul_mul_comm (conj p) _ p, hp, one_mul, hmul,
    Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hc]
  exact inv_mul_cancel₀ hz.ne'

open Set Filter
open scoped ContDiff Topology Matrix.Norms.Elementwise

private theorem contDiffOn_succ_of_partials {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {S : Set (ℝ × ℝ)} (hS : IsOpen S) {n : ℕ}
    {f fx fy : ℝ → ℝ → E}
    (hx : ∀ p ∈ S, HasDerivAt (fun u => f u p.2) (fx p.1 p.2) p.1)
    (hy : ∀ p ∈ S, HasDerivAt (f p.1) (fy p.1 p.2) p.2)
    (hsx : ContDiffOn ℝ n (Function.uncurry fx) S)
    (hsy : ContDiffOn ℝ n (Function.uncurry fy) S) :
    ContDiffOn ℝ (↑n + 1) (Function.uncurry f) S := by
  let Lx := StrongDual.smulRightL ℝ (ℝ × ℝ) E (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let Ly := StrongDual.smulRightL ℝ (ℝ × ℝ) E (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hd p (hp : p ∈ S) :
      HasFDerivAt (Function.uncurry f) (Lx (fx p.1 p.2) + Ly (fy p.1 p.2)) p := by
    have hx' : ∀ᶠ q in 𝓝 p, HasFDerivAt (fun u => f u q.2)
        (ContinuousLinearMap.toSpanSingleton ℝ (fx q.1 q.2)) q.1 :=
      Filter.mem_of_superset (hS.mem_nhds hp) fun q hq => (hx q hq).hasFDerivAt
    have hy' : ∀ᶠ q in 𝓝 p, HasFDerivAt (f q.1)
        (ContinuousLinearMap.toSpanSingleton ℝ (fy q.1 q.2)) q.2 :=
      Filter.mem_of_superset (hS.mem_nhds hp) fun q hq => (hy q hq).hasFDerivAt
    have hxc : ContinuousAt (fun q : ℝ × ℝ =>
        ContinuousLinearMap.toSpanSingleton ℝ (fx q.1 q.2)) p :=
       (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := E)).continuous.continuousAt.comp
      ((hsx.continuousOn p hp).continuousAt (hS.mem_nhds hp))
    have hyc : ContinuousAt (fun q : ℝ × ℝ =>
        ContinuousLinearMap.toSpanSingleton ℝ (fy q.1 q.2)) p :=
       (ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := E)).continuous.continuousAt.comp
      ((hsy.continuousOn p hp).continuousAt (hS.mem_nhds hp))
    refine (hasStrictFDerivAt_uncurry_coprod
      (f := f) (f₁ := fun u t => ContinuousLinearMap.toSpanSingleton ℝ (fx u t))
      (f₂ := fun u t => ContinuousLinearMap.toSpanSingleton ℝ (fy u t)) hx' hy' hxc hyc).hasFDerivAt.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro q
    rfl
  refine (contDiffOn_succ_iff_fderiv_of_isOpen hS).mpr
    ⟨fun p hp => (hd p hp).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  exact ((Lx.contDiff.comp_contDiffOn hsx).add (Ly.contDiff.comp_contDiffOn hsy)).congr
    (fun p hp => (hd p hp).fderiv)

private theorem contDiffOn_affine_homogeneous {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a b c d : ℝ} (hab : a ≤ b)
    {U : Set ℝ} (hU : IsOpen U) (hcd : Icc c d ⊆ U)
    {L : ℝ → ℝ → E →L[ℝ] E} {Y : ℝ → ℝ → E} {x₀ : E}
    (hL : ContDiffOn ℝ ∞ (Function.uncurry L) (U ×ˢ (univ : Set ℝ)))
    (h₀ : ∀ u ∈ Icc c d, Y u a = x₀)
    (hY : ∀ u ∈ Icc c d, ∀ t, HasDerivAt (Y u) (L u t (Y u t)) t) :
    ContDiffOn ℝ ∞ (Function.uncurry Y) (Ioo c d ×ˢ Ioo a b) := by
  let S := Ioo c d ×ˢ Ioo a b
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_Ioo
  have hO : IsOpen (U ×ˢ (univ : Set ℝ)) := hU.prod isOpen_univ
  let A : ℕ → (ℝ × ℝ) → E →L[ℝ] E :=
    Nat.rec (Function.uncurry L) (fun _ Ai p => fderiv ℝ Ai p (1, 0))
  have hA (i : ℕ) : ContDiffOn ℝ ∞ (A i) (U ×ˢ (univ : Set ℝ)) := by
    induction i with
    | zero => exact hL
    | succ i ih =>
      exact (contDiffOn_infty_iff_fderiv_of_isOpen hO |>.mp ih).2.clm_apply contDiffOn_const
  have hA' (i : ℕ) (u : ℝ) (hu : u ∈ U) (t : ℝ) :
      HasDerivAt (fun v => A i (v, t)) (A (i + 1) (u, t)) u :=
    ((hA i).differentiableOn (by simp) (u, t) ⟨hu, mem_univ _⟩
      |>.differentiableAt (hO.mem_nhds ⟨hu, mem_univ _⟩) |>.hasFDerivAt).comp_hasDerivAt u
      ((hasDerivAt_id' u).prodMk (hasDerivAt_const u t))
  apply contDiffOn_infty.mpr
  intro n
  let B (i : ℕ) (u t : ℝ) := A i (u, t)
  obtain ⟨J, hJ₀, hJc, _, hJt, hJu⟩ :=
    exists_linearParameterJet (L := B) (g := fun _ _ _ => 0) hab n
      (fun i _ => (hA i).continuousOn.mono (prod_mono hcd (subset_univ _)))
      (fun _ _ => continuousOn_const)
      (fun i _ u hu t _ => hA' i u (hcd (Ioo_subset_Icc_self hu)) t)
      (fun _ _ _ _ _ _ => hasDerivAt_const _ _)
      (fun u hu => HasDerivAt.continuousOn (fun t _ => hY u hu t)) h₀
      (fun u hu t _ => by simpa only [add_zero, B, A, Nat.rec_zero, Function.uncurry_apply_pair] using hY u hu t)
  have hsub : S ⊆ Icc c d ×ˢ Icc a b := prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hAs (i : ℕ) (m : ℕ) : ContDiffOn ℝ m (A i) S :=
    ((hA i).of_le (by simp)).mono (prod_mono (Ioo_subset_Icc_self.trans hcd) (subset_univ _))
  have H (m : ℕ) : ∀ j, j + m ≤ n → ContDiffOn ℝ m (Function.uncurry (J j)) S := by
    induction m with
    | zero =>
      intro j hj
      exact contDiffOn_zero.mpr ((hJc j (by simpa using hj)).mono hsub)
    | succ m ih =>
      intro j hj
      let F (u t : ℝ) := ∑ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) • B i u t (J (j - i) u t)
      have hsF : ContDiffOn ℝ m (Function.uncurry F) S := by
        apply ContDiffOn.sum
        intro i _
        exact ((hAs i m).clm_apply (ih (j - i) (by omega))).const_smul _
      apply contDiffOn_succ_of_partials hS (fx := J (j + 1)) (fy := F)
      · intro p hp
        exact (hJu j (by omega) p.1 (hsub hp).1 p.2 (hsub hp).2).hasDerivAt
          (Icc_mem_nhds hp.1.1 hp.1.2)
      · intro p hp
        have ht := (hJt j (by omega) p.1 (hsub hp).1 p.2 (hsub hp).2).hasDerivAt
          (Icc_mem_nhds hp.2.1 hp.2.2)
        rwa [add_linearJetForcing_eq_sum, add_zero] at ht
      · exact ih (j + 1) (by omega)
      · exact hsF
  rw [← hJ₀]
  exact H n 0 (by simp)

local notation "HillMatrix" => Fin 2 → Fin 2 → ℝ

private noncomputable def hillMatrixMul : HillMatrix →L[ℝ] HillMatrix →L[ℝ] HillMatrix :=
  LinearMap.toContinuousLinearMap
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (LinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℝ)))

/-- The scaled fundamental matrix is jointly smooth for positive frequencies and a
jointly smooth family of real potentials. -/
theorem contDiffAt_normalizedHillTransfer_family {U : Set ℝ} (hU : IsOpen U)
    {V : ℝ → ℝ → ℝ} (hV : ∀ u, Continuous (V u))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry V) (U ×ˢ (univ : Set ℝ)))
    {k : ℝ} (hkU : k ∈ U) (hk : 0 < k) (t : ℝ) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => normalizedHillTransfer p.1 (hV p.1) 0 p.2) (k, t) := by
  let a := min 0 t - 1
  let b := max 0 t + 1
  have ha₀ : a < 0 := (sub_lt_self _ zero_lt_one).trans_le (min_le_left ..)
  have hat : a < t := (sub_lt_self _ zero_lt_one).trans_le (min_le_right ..)
  have hb₀ : 0 < b := (le_max_left ..).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  have htb : t < b := (le_max_right ..).trans_lt (lt_add_of_pos_right _ zero_lt_one)
  let W := U ∩ Ioi (0 : ℝ)
  have hW : IsOpen W := hU.inter isOpen_Ioi
  have hkW : k ∈ W := ⟨hkU, hk⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hW k hkW
  have hleft : k - ε / 2 < k := sub_lt_self _ (half_pos hε)
  have hright : k < k + ε / 2 := lt_add_of_pos_right _ (half_pos hε)
  have hbox : Icc (k - ε / 2) (k + ε / 2) ⊆ W := by
    intro u hu
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hu.1, hu.2]
  let M (u s : ℝ) : HillMatrix := normalizedHillTransfer u (hV u) a s
  have hgen : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ => (scaledHillGenerator p.1 (V p.1 p.2) : HillMatrix)) (W ×ˢ (univ : Set ℝ)) := by
    have hpot : ContDiffOn ℝ ∞ (Function.uncurry V) (W ×ˢ (univ : Set ℝ)) :=
      hs.mono (prod_mono inter_subset_left (subset_refl _))
    have hc : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => V p.1 p.2 / p.1)
        (W ×ˢ (univ : Set ℝ)) :=
      hpot.div contDiffOn_fst (fun p hp => (show 0 < p.1 from hp.1.2).ne')
    apply contDiffOn_pi.mpr
    intro i
    apply contDiffOn_pi.mpr
    intro j
    fin_cases i <;> fin_cases j
    · exact contDiffOn_const
    · exact contDiffOn_fst
    · exact contDiffOn_fst.neg.sub hc
    · exact contDiffOn_const
  have huv (u : ℝ) (hu : u ∈ Icc (k - ε / 2) (k + ε / 2)) : u ≠ 0 :=
    (show 0 < u from (hbox hu).2).ne'
  have hmul : ContDiff ℝ ∞ (fun A : HillMatrix => hillMatrixMul A) :=
    hillMatrixMul.contDiff
  have hM : ContDiffOn ℝ ∞ (Function.uncurry M)
      (Ioo (k - ε / 2) (k + ε / 2) ×ˢ Ioo a b) :=
    contDiffOn_affine_homogeneous (ha₀.trans hb₀).le hW hbox
      (L := fun u s => hillMatrixMul (scaledHillGenerator u (V u s)))
      (hmul.comp_contDiffOn hgen)
      (fun u hu => normalized_hill_transfer_initial (hV u) (huv u hu))
      (fun u hu s => hasDerivAt_normalizedHillTransfer (hV u) (huv u hu) s)
  have hm s (has : a < s) (hsb : s < b) :
      ContDiffAt ℝ ∞ (Function.uncurry M) (k, s) :=
    hM.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds ⟨⟨hleft, hright⟩, ⟨has, hsb⟩⟩)
  have hm₀ : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => M p.1 0) (k, t) :=
    (hm 0 ha₀ hb₀).comp (k, t) (contDiffAt_fst.prodMk contDiffAt_const)
  have hadj : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => ((normalizedHillTransfer p.1 (hV p.1) a 0).adjugate : HillMatrix)) (k, t) := by
    apply contDiffAt_pi.mpr
    intro i
    apply contDiffAt_pi.mpr
    intro j
    change ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (normalizedHillTransfer p.1 (hV p.1) a 0).adjugate i j) (k, t)
    simp only [Matrix.adjugate_fin_two]
    fin_cases i <;> fin_cases j
    · exact contDiffAt_pi.mp (contDiffAt_pi.mp hm₀ 1) 1
    · exact (contDiffAt_pi.mp (contDiffAt_pi.mp hm₀ 0) 1).neg
    · exact (contDiffAt_pi.mp (contDiffAt_pi.mp hm₀ 1) 0).neg
    · exact contDiffAt_pi.mp (contDiffAt_pi.mp hm₀ 0) 0
  have hprod := (hmul.contDiffAt.comp (k, t) (hm t hat htb)).clm_apply hadj
  apply hprod.congr_of_eventuallyEq
  filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds
    (show k ∈ Ioo (k - ε / 2) (k + ε / 2) from ⟨hleft, hright⟩)] with p hp
  have hne := huv p.1 (Ioo_subset_Icc_self hp)
  have hdet := det_normalized_hill_transfer (a := a) (b := 0) (hV p.1) hne
  have hinv : (normalizedHillTransfer p.1 (hV p.1) a 0)⁻¹ =
      (normalizedHillTransfer p.1 (hV p.1) a 0).adjugate := by
    rw [Matrix.inv_def, hdet, Ring.inverse_one, one_smul]
  have heq : normalizedHillTransfer p.1 (hV p.1) 0 p.2 =
      normalizedHillTransfer p.1 (hV p.1) a p.2 *
        (normalizedHillTransfer p.1 (hV p.1) a 0).adjugate := by
    rw [← hinv, inv_normalized_hill_transfer (hV p.1) hne,
      normalized_hill_transfer_mul (hV p.1) hne]
  exact heq

/-- The normalized positive column is jointly smooth in frequency and angle wherever
the input family and phase are smooth and the initial current is positive. -/
theorem contDiffAt_smallHillFrame_family {U : Set ℝ} (hU : IsOpen U)
    {V : ℝ → ℝ → ℝ} (hV : ∀ u, Continuous (V u))
    (hs : ContDiffOn ℝ ∞ (Function.uncurry V) (U ×ˢ (univ : Set ℝ)))
    {β : ℝ → ℝ} {z : ℝ → Fin 2 → ℂ} {k : ℝ} (hkU : k ∈ U) (hk : 0 < k)
    (hβ : ContDiffAt ℝ ∞ β k) (hz : ContDiffAt ℝ ∞ z k)
    (hj : 0 < (conj (z k 0) * z k 1).im) (t : ℝ) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => smallHillFrame p.1 (hV p.1) (β p.1) (z p.1) p.2)
      (k, t) := by
  have hm := contDiffAt_normalizedHillTransfer_family hU hV hs hkU hk t
  have hphase : ContDiffAt ℝ ∞
      (fun p : ℝ × ℝ => Complex.exp ((↑(-β p.1 * p.2) : ℂ) * Complex.I)) (k, t) :=
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp (k, t)
      (hβ.comp (k, t) contDiffAt_fst |>.neg.mul contDiffAt_snd)).mul contDiffAt_const).cexp
  have hza (j : Fin 2) : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => z p.1 j) (k, t) :=
    (contDiffAt_pi.mp hz j).comp (k, t) contDiffAt_fst
  have hjoint : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => (conj (z p.1 0) * z p.1 1).im) (k, t) :=
    Complex.imCLM.contDiff.contDiffAt.comp (k, t)
      ((Complex.conjCLE.toContinuousLinearMap.contDiff.contDiffAt.comp (k, t) (hza 0)).mul (hza 1))
  have hr : ContDiffAt ℝ ∞
      (fun p : ℝ × ℝ => (↑(Real.sqrt (conj (z p.1 0) * z p.1 1).im) : ℂ)⁻¹) (k, t) :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp (k, t) (hjoint.sqrt hj.ne')).inv
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hj).ne')
  apply contDiffAt_pi.mpr
  intro i
  have hrow (j : Fin 2) : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ =>
      (↑(normalizedHillTransfer p.1 (hV p.1) 0 p.2 i j) : ℂ) * z p.1 j) (k, t) :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp (k, t)
      (contDiffAt_pi.mp (contDiffAt_pi.mp hm i) j)).mul (hza j)
  simpa only [smallHillFrame, hillEvolvedVector, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct, Fin.sum_univ_two, Matrix.map_apply, Complex.ofRealHom_eq_coe] using
    (hphase.mul hr).mul ((hrow 0).add (hrow 1))

/-- The Hermitian current form on the positive column and its conjugate is diagonal
with entries `1` and `-1`. -/
theorem small_hill_frame_current_pairing {k β : ℝ} {V : ℝ → ℝ}
    (hV : Continuous V) (hk : 0 < k) (z : Fin 2 → ℂ)
    (hz : 0 < (conj (z 0) * z 1).im) (t : ℝ) :
    let x := smallHillFrame k hV β z t 0
    let y := smallHillFrame k hV β z t 1
    hillCurrentPairing x y x y = 1 ∧
      hillCurrentPairing (conj x) (conj y) (conj x) (conj y) = -1 ∧
      hillCurrentPairing x y (conj x) (conj y) = 0 ∧
      hillCurrentPairing (conj x) (conj y) x y = 0 := by
  dsimp only
  let x := smallHillFrame k hV β z t 0
  let y := smallHillFrame k hV β z t 1
  have hself (u v : ℂ) : hillCurrentPairing u v u v = (↑(conj u * v).im : ℂ) := by
    rw [hillCurrentPairing, Complex.im_eq_sub_conj, map_mul, Complex.conj_conj, mul_comm u]
  have hx : (conj x * y).im = 1 := small_hill_frame_current hV hk z hz t
  have hy : (conj (conj x) * conj y).im = -1 := by
    rw [show conj (conj x) * conj y = conj (conj x * y) from (map_mul _ _ _).symm,
      Complex.conj_im, hx]
  refine ⟨by rw [hself, hx, Complex.ofReal_one],
    by rw [hself, hy, Complex.ofReal_neg, Complex.ofReal_one], ?_, ?_⟩
  · change hillCurrentPairing x y (conj x) (conj y) = 0
    rw [hillCurrentPairing, mul_comm (conj y), sub_self, zero_div]
  · change hillCurrentPairing (conj x) (conj y) x y = 0
    rw [hillCurrentPairing, Complex.conj_conj, Complex.conj_conj, mul_comm y, sub_self, zero_div]

/-- The conjugate column satisfies the Hill equations with the opposite Bloch phase. -/
theorem hasDerivAt_smallHillFrame_conj {k β : ℝ} {V : ℝ → ℝ}
    (hV : Continuous V) (hk : 0 < k) (z : Fin 2 → ℂ) (t : ℝ) :
    HasDerivAt (fun s => conj (smallHillFrame k hV β z s 0))
      ((k : ℂ) * conj (smallHillFrame k hV β z t 1) +
        (β : ℂ) * Complex.I * conj (smallHillFrame k hV β z t 0)) t ∧
    HasDerivAt (fun s => conj (smallHillFrame k hV β z s 1))
      (-(↑(k + V t / k) : ℂ) * conj (smallHillFrame k hV β z t 0) +
        (β : ℂ) * Complex.I * conj (smallHillFrame k hV β z t 1)) t := by
  constructor
  · refine (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_smallHillFrame_zero hV hk z t)).congr_deriv ?_
    change conj (_ - _) = _
    simp only [map_sub, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  · refine (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      (hasDerivAt_smallHillFrame_one hV hk z t)).congr_deriv ?_
    change conj (_ - _) = _
    simp only [map_sub, map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I]
    ring

/-- For a fixed potential, the normalized frame gives the derivative of the Bloch phase
as the full-period mean of the squared position norm. -/
theorem deriv_small_hill_phase_eq_average_norm_sq {U : Set ℝ} (hU : IsOpen U)
    (hpos : ∀ u ∈ U, 0 < u) {V : ℝ → ℝ} (hV : ContDiff ℝ ∞ V)
    (hper : Function.Periodic V Real.pi) {β : ℝ → ℝ} {z : ℝ → Fin 2 → ℂ}
    (hβ : ContDiffOn ℝ ∞ β U) (hz : ContDiffOn ℝ ∞ z U)
    (hc : ∀ u ∈ U, 0 < (conj (z u 0) * z u 1).im)
    (heig : ∀ u ∈ U, hillEvolvedVector u hV.continuous (z u) Real.pi =
      (-Complex.exp ((↑(β u * Real.pi) : ℂ) * Complex.I)) • z u)
    {k : ℝ} (hk : k ∈ U) :
    deriv β k = (∫ s in 0..(2 * Real.pi),
      ‖smallHillFrame k hV.continuous (β k) (z k) s 0‖ ^ 2) / (2 * Real.pi) := by
  let X (u s : ℝ) := smallHillFrame u hV.continuous (β u) (z u) s 0
  let Y (u s : ℝ) := smallHillFrame u hV.continuous (β u) (z u) s 1
  have hs : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => V p.2) (U ×ˢ (univ : Set ℝ)) :=
    (hV.comp contDiff_snd).contDiffOn
  have hframe (u : ℝ) (hu : u ∈ U) (s : ℝ) :
      ContDiffAt ℝ 2 (fun p : ℝ × ℝ => smallHillFrame p.1 hV.continuous (β p.1) (z p.1) p.2)
        (u, s) :=
    (contDiffAt_smallHillFrame_family hU (fun _ => hV.continuous) hs hu (hpos u hu)
      (hβ.contDiffAt (hU.mem_nhds hu)) (hz.contDiffAt (hU.mem_nhds hu)) (hc u hu) s).of_le (by simp)
  have hp (u : ℝ) (hu : u ∈ U) :=
    periodic_smallHillFrame hV.continuous (hpos u hu) hper (z u) (heig u hu)
  exact deriv_bloch_phase_eq_average_norm_sq (X := X) (Y := Y) hU hk
    (fun u hu s => contDiffAt_pi.mp (hframe u hu s) 0)
    (fun u hu s => contDiffAt_pi.mp (hframe u hu s) 1)
    ((hβ.contDiffAt (hU.mem_nhds hk)).differentiableAt (by simp))
    (fun u hu s => hasDerivAt_smallHillFrame_zero hV.continuous (hpos u hu) (z u) s)
    (fun u hu s => hasDerivAt_smallHillFrame_one hV.continuous (hpos u hu) (z u) s)
    (mul_pos (by norm_num) Real.pi_pos) (hpos k hk) hV.continuous.continuousOn
    (fun u hu s => congrFun (hp u hu s) 0)
    (fun u hu s => congrFun (hp u hu s) 1)
    (small_hill_frame_current hV.continuous (hpos k hk) (z k) (hc k hk) 0)

end NLW
