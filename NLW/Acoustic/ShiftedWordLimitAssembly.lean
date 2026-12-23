module

public import NLW.Acoustic.ShiftedProjectedWordEnergy
public import NLW.Acoustic.ShiftedOuterSobolevLimit
public import NLW.Acoustic.TorusSphereProjectionSobolev
import all NLW.Acoustic.ShiftedTorusContinuation
import all NLW.Cauchy.Sphere
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Passing shifted acoustic Galerkin words to the limit

The rectangular torus and full-degree spherical cutoff gives a quantitative
tail estimate for each differentiated defect. Skewness against trial sections
identifies the spatial derivatives of the full-sequence limit.
-/

public section

namespace NLW

open Filter MeasureTheory Set
open scoped Topology

local notation "SectionL2" => L2Array (Fin 6) outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter

private theorem cutoff_rate_tendsto_zero (C : ℝ) :
    Tendsto (fun n : ℕ => C / (n + 1 : ℝ)) atTop (𝓝 0) := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    (tendsto_add_atTop_iff_nat (f := fun n : ℕ => C / (n : ℝ)) 1).mpr
      (tendsto_const_div_atTop_nhds_zero_nat C)

/-- A bound on the five first derivatives gives a cutoff tail bound with
one inverse power of the cutoff, uniformly in the section being projected. -/
theorem norm_shifted_cutoff_tail_le {J B : ℝ} (hJ : J ≠ 0) (hB : 0 ≤ B)
    (N : ℕ) (x : SectionL2) (d : Letter → SectionL2)
    (hd : ∀ i, HasShiftedAcousticTangentialDeriv J i x (d i))
    (hb : ∀ i, ‖d i‖ ≤ B) :
    ‖x - (shiftedAcousticTrial N).starProjection x‖ ≤
      (max (2 * Real.pi)⁻¹ |J| * (Real.sqrt (Fintype.card Letter) * B)) / (N + 1 : ℝ) := by
  have hs : (∑ i, ‖d i‖ ^ 2) ≤ (Fintype.card Letter : ℝ) * B ^ 2 := by
    calc
      _ ≤ ∑ _ : Letter, B ^ 2 := Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hb i) 2
      _ = _ := by simp
  have hroot : Real.sqrt (∑ i, ‖d i‖ ^ 2) ≤ Real.sqrt (Fintype.card Letter) * B := by
    simpa only [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hB] using Real.sqrt_le_sqrt hs
  calc
    _ ≤ max (2 * Real.pi)⁻¹ |J| / (N + 1 : ℝ) * Real.sqrt (∑ i, ‖d i‖ ^ 2) :=
      norm_sub_shiftedAcousticTrial_starProjection_le hJ N x d hd
    _ ≤ max (2 * Real.pi)⁻¹ |J| / (N + 1 : ℝ) * (Real.sqrt (Fintype.card Letter) * B) :=
      mul_le_mul_of_nonneg_left hroot (div_nonneg ((abs_nonneg J).trans (le_max_right _ _))
        (by positivity))
    _ = _ := div_mul_eq_mul_div ..

/-- Projection of a strong derivative is computed by the concrete trial
generator on the projected section. -/
theorem shifted_trial_deriv_projection {J : ℝ} {i : Letter} {x y : SectionL2}
    (h : HasShiftedAcousticTangentialDeriv J i x y) (N : ℕ) :
    (shiftedAcousticTrialTangentialDeriv N J i
      ((shiftedAcousticTrial N).orthogonalProjectionOnto x) : SectionL2) =
        (shiftedAcousticTrial N).starProjection y := by
  exact (hasShiftedAcousticTangentialDeriv_trial N J i _).unique
    (hasDerivAt_shiftedAcousticPullback_starProjection N _ _ h)

/-- Full-sequence convergence at one word order lifts through one more
generator if the five derivatives of its output are uniformly bounded.
The retained part is controlled by a continuous finite-dimensional operator. -/
theorem exists_tendstoUniformlyOn_shifted_tangential_deriv
    {T : Type*} {s : Set T} {J B : ℝ} {i : Letter} (hJ : J ≠ 0) (hB : 0 ≤ B)
    {x y : ℕ → T → SectionL2} {X : T → SectionL2}
    (hx : TendstoUniformlyOn x X atTop s)
    (hy : ∀ n t, t ∈ s → HasShiftedAcousticTangentialDeriv J i (x n t) (y n t))
    (z : ℕ → T → Letter → SectionL2)
    (hz : ∀ n t, t ∈ s → ∀ j, HasShiftedAcousticTangentialDeriv J j (y n t) (z n t j))
    (hb : ∀ n t, t ∈ s → ∀ j, ‖z n t j‖ ≤ B) :
    ∃ Y : T → SectionL2, TendstoUniformlyOn y Y atTop s := by
  let C := max (2 * Real.pi)⁻¹ |J| * (Real.sqrt (Fintype.card Letter) * B)
  apply exists_tendstoUniformlyOn_of_pairwise_dist
  intro ε hε
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (Metric.tendsto_nhds.mp (cutoff_rate_tendsto_zero C) (ε / 4) (by linarith))
  have hsmall : C / (M + 1 : ℝ) < ε / 4 := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg (show 0 ≤ C / (M + 1 : ℝ) by
      exact div_nonneg (mul_nonneg ((abs_nonneg J).trans (le_max_right _ _))
        (mul_nonneg (Real.sqrt_nonneg _) hB)) (by positivity))] using hM M le_rfl
  let V := shiftedAcousticTrial M
  let L : SectionL2 →L[ℝ] SectionL2 :=
    V.subtypeL.comp ((shiftedAcousticTrialTangentialDeriv M J i).comp V.orthogonalProjectionOnto)
  have hL (n : ℕ) (t : T) (ht : t ∈ s) : L (x n t) = V.starProjection (y n t) :=
    shifted_trial_deriv_projection (hy n t ht) M
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (Metric.tendstoUniformlyOn_iff.mp hx (ε / 4 / (‖L‖ + 1))
      (div_pos (by linarith) (by positivity)))
  refine ⟨N, fun n hn m hm t ht => ?_⟩
  have hr (k : ℕ) (hk : N ≤ k) : ‖L (x k t - X t)‖ < ε / 4 := by
    have hh : ‖x k t - X t‖ < ε / 4 / (‖L‖ + 1) := by
      simpa only [dist_comm (X t), dist_eq_norm] using hN k hk t ht
    calc
      _ ≤ (‖L‖ + 1) * ‖x k t - X t‖ := L.le_of_opNorm_le (by linarith) _
      _ < (‖L‖ + 1) * (ε / 4 / (‖L‖ + 1)) := mul_lt_mul_of_pos_left hh (by positivity)
      _ = ε / 4 := by rw [mul_comm, div_mul_cancel₀ _ (by positivity)]
  have htail (k : ℕ) : ‖y k t - V.starProjection (y k t)‖ < ε / 4 :=
    (norm_shifted_cutoff_tail_le hJ hB M _ _ (hz k t ht) (hb k t ht)).trans_lt hsmall
  have hret : ‖V.starProjection (y n t) - V.starProjection (y m t)‖ < ε / 4 + ε / 4 := by
    rw [← hL n t ht, ← hL m t ht]
    have he : L (x n t) - L (x m t) = L (x n t - X t) - L (x m t - X t) := by
      simp only [map_sub]
      abel
    rw [he]
    exact (norm_sub_le _ _).trans_lt (add_lt_add (hr n hn) (hr m hm))
  rw [dist_eq_norm, show y n t - y m t =
    ((y n t - V.starProjection (y n t)) +
      (V.starProjection (y n t) - V.starProjection (y m t))) -
        (y m t - V.starProjection (y m t)) by abel]
  exact (norm_sub_le _ _).trans_lt
    ((add_lt_add ((norm_add_le _ _).trans_lt (add_lt_add (htail n) hret)) (htail m)).trans_le
      (by linarith))

/-- The derivative of a strong limit is identified by distributional
pairing with every Galerkin test section, in each of the five directions. -/
theorem inner_shifted_tangential_limit_eq_neg
    {J : ℝ} {i : Letter} {x y : ℕ → SectionL2} {X Y : SectionL2}
    (hx : Tendsto x atTop (𝓝 X)) (hy : Tendsto y atTop (𝓝 Y))
    (h : ∀ n, HasShiftedAcousticTangentialDeriv J i (x n) (y n))
    (M : ℕ) (φ : shiftedAcousticTrial M) :
    inner ℝ Y (φ : SectionL2) =
      -inner ℝ X (shiftedAcousticTrialTangentialDeriv M J i φ : SectionL2) := by
  have hφ := hasShiftedAcousticTangentialDeriv_trial M J i φ
  exact tendsto_nhds_unique (hy.inner tendsto_const_nhds)
    (((hx.inner tendsto_const_nhds).neg).congr fun n => ((h n).inner_eq_neg hφ).symm)


/-- The trial pairings extend to every section in the strong domain of the
test derivative, by projecting both the test and its derivative. -/
theorem inner_shifted_tangential_test_eq_neg
    {J : ℝ} {i : Letter} {X Y ψ dψ : SectionL2}
    (hd : HasShiftedAcousticTangentialDeriv J i ψ dψ)
    (h : ∀ M (φ : shiftedAcousticTrial M),
      inner ℝ Y (φ : SectionL2) =
        -inner ℝ X (shiftedAcousticTrialTangentialDeriv M J i φ : SectionL2)) :
    inner ℝ Y ψ = -inner ℝ X dψ := by
  have he (M : ℕ) : inner ℝ Y ((shiftedAcousticTrial M).starProjection ψ) =
      -inner ℝ X ((shiftedAcousticTrial M).starProjection dψ) := by
    simpa only [← Submodule.starProjection_apply, shifted_trial_deriv_projection hd M] using
      h M ((shiftedAcousticTrial M).orthogonalProjectionOnto ψ)
  exact tendsto_nhds_unique (tendsto_const_nhds.inner (tendsto_shiftedAcousticTrial_starProjection ψ))
    (((tendsto_const_nhds.inner (tendsto_shiftedAcousticTrial_starProjection dψ)).neg).congr
      fun M => (he M).symm)

private theorem shifted_pullback_zero (J : ℝ) (i : Letter) (x : SectionL2) :
    shiftedAcousticPullback (shiftedAcousticTangentialPhase i 0)
      (shiftedAcousticTangentialRotation J i 0) x = x := by
  have hθ : shiftedAcousticTangentialPhase i 0 = 0 := by
    cases i with
    | inl i => simp [shiftedAcousticTangentialPhase, outerPhaseShift]
    | inr i => rfl
  have hQ : shiftedAcousticTangentialRotation J i 0 = LinearIsometryEquiv.refl ℝ Space := by
    cases i with
    | inl i => rfl
    | inr i =>
      apply LinearIsometryEquiv.ext
      intro y
      change rotPlane i (i + 1) (ne_fin_three_succ i) (J⁻¹ * 0) y = y
      rw [mul_zero, rot_plane_zero_apply]
  rw [hθ, hQ]
  apply PiLp.ext
  intro j
  change torusSpherePullback 0 (LinearIsometryEquiv.refl ℝ Space) (x j) = x j
  apply Lp.ext
  change (Lp.compMeasurePreserving (torusSphereTransform 0 (LinearIsometryEquiv.refl ℝ Space))
    (measurePreserving_torusSphereTransform 0 (LinearIsometryEquiv.refl ℝ Space)) (x j) : _ → ℝ)
      =ᵐ[outerTransverseMeasure] (x j : _ → ℝ)
  filter_upwards [Lp.coeFn_compMeasurePreserving (x j)
    (measurePreserving_torusSphereTransform 0 (LinearIsometryEquiv.refl ℝ Space))] with y hy
  have he : torusSphereTransform 0 (LinearIsometryEquiv.refl ℝ Space) y = y := by
    apply Prod.ext
    · change y.1 + 0 = y.1
      exact add_zero _
    · change sphereMap (LinearIsometryEquiv.refl ℝ Space) y.2 = y.2
      exact Subtype.ext rfl
  exact hy.trans (congrArg (x j : _ → ℝ) he)

local notation "pull" => fun J i r =>
  shiftedAcousticPullback (shiftedAcousticTangentialPhase i r)
    (shiftedAcousticTangentialRotation J i r)

/-- The coefficient derivative is the operator-norm derivative of the
transported coefficient along a coordinate angle or rotation. -/
@[expose] def HasShiftedCoefficientDeriv (J : ℝ) (i : Letter)
    (A B : SectionL2 →L[ℝ] SectionL2) : Prop :=
  ∃ a : ℝ → SectionL2 →L[ℝ] SectionL2, a 0 = A ∧ HasDerivAt a B 0 ∧
    ∀ x, ∀ᶠ r in 𝓝 (0 : ℝ), pull J i r (A x) = a r (pull J i r x)

private theorem shifted_coeff_mul_deriv {J : ℝ} {i : Letter}
    {A B : SectionL2 →L[ℝ] SectionL2} {x y : SectionL2}
    (hA : HasShiftedCoefficientDeriv J i A B)
    (hx : HasShiftedAcousticTangentialDeriv J i x y) :
    HasShiftedAcousticTangentialDeriv J i (A x) (B x + A y) := by
  obtain ⟨a, ha, hd, hc⟩ := hA
  have h := hd.clm_apply hx
  rw [ha, shifted_pullback_zero] at h
  exact h.congr_of_eventuallyEq (hc x)

/-- Differentiating the transported ambient multiplier supplies the
compressed Leibniz identity for the concrete Galerkin generators. -/
theorem shifted_trial_deriv_compression {J : ℝ} {i : Letter}
    {A B : SectionL2 →L[ℝ] SectionL2} (h : HasShiftedCoefficientDeriv J i A B)
    (N : ℕ) (x : shiftedAcousticTrial N) :
    shiftedAcousticTrialTangentialDeriv N J i
        (graphGalerkinCompression (shiftedAcousticTrial N) A x) =
      graphGalerkinCompression (shiftedAcousticTrial N) B x +
        graphGalerkinCompression (shiftedAcousticTrial N) A
          (shiftedAcousticTrialTangentialDeriv N J i x) := by
  have hd := shifted_coeff_mul_deriv h (hasShiftedAcousticTangentialDeriv_trial N J i x)
  apply Subtype.ext
  change (shiftedAcousticTrialTangentialDeriv N J i
      ((shiftedAcousticTrial N).orthogonalProjectionOnto (A x)) : SectionL2) =
    (shiftedAcousticTrial N).starProjection (B x) +
      (shiftedAcousticTrial N).starProjection (A (shiftedAcousticTrialTangentialDeriv N J i x))
  rw [shifted_trial_deriv_projection hd N, map_add]

private theorem shifted_deriv_add {J : ℝ} {i : Letter} {x y dx dy : SectionL2}
    (hx : HasShiftedAcousticTangentialDeriv J i x dx)
    (hy : HasShiftedAcousticTangentialDeriv J i y dy) :
    HasShiftedAcousticTangentialDeriv J i (x + y) (dx + dy) := by
  apply (hx.fun_add hy).congr_of_eventuallyEq
  filter_upwards with r
  exact (PiLp.ext fun j => map_add (torusSpherePullback _ _) (x j) (y j))

private theorem shifted_deriv_sub {J : ℝ} {i : Letter} {x y dx dy : SectionL2}
    (hx : HasShiftedAcousticTangentialDeriv J i x dx)
    (hy : HasShiftedAcousticTangentialDeriv J i y dy) :
    HasShiftedAcousticTangentialDeriv J i (x - y) (dx - dy) := by
  apply (hx.fun_sub hy).congr_of_eventuallyEq
  filter_upwards with r
  exact (PiLp.ext fun j => map_sub (torusSpherePullback _ _) (x j) (y j))

private theorem shifted_deriv_sum {J : ℝ} {i : Letter} {ι : Type*} {s : Finset ι}
    {x dx : ι → SectionL2}
    (hx : ∀ j ∈ s, HasShiftedAcousticTangentialDeriv J i (x j) (dx j)) :
    HasShiftedAcousticTangentialDeriv J i (∑ j ∈ s, x j) (∑ j ∈ s, dx j) := by
  apply (HasDerivAt.fun_sum hx).congr_of_eventuallyEq
  filter_upwards with r
  apply PiLp.ext
  intro j
  let P : SectionL2 →L[ℝ] Lp ℝ 2 outerTransverseMeasure :=
    PiLp.proj 2 (fun _ : Fin 6 => Lp ℝ 2 outerTransverseMeasure) j
  change torusSpherePullback _ _ (P (∑ k ∈ s, x k)) = P (∑ k ∈ s, pull J i r (x k))
  rw [map_sum, map_sum, map_sum]
  rfl

private noncomputable def shiftedProductWord
    (A : List Letter → SectionL2 →L[ℝ] SectionL2) (x : List Letter → SectionL2)
    (w : List Letter) : SectionL2 :=
  ((graphWordSplits w).map fun p => A p.1 (x p.2)).sum

private theorem shifted_deriv_list_sum {J : ℝ} {i : Letter} {ι : Type*} {s : List ι}
    {x dx : ι → SectionL2}
    (hx : ∀ j ∈ s, HasShiftedAcousticTangentialDeriv J i (x j) (dx j)) :
    HasShiftedAcousticTangentialDeriv J i (s.map x).sum (s.map dx).sum := by
  induction s with
  | nil =>
    change HasDerivAt (fun r => pull J i r (0 : SectionL2)) 0 0
    exact (hasDerivAt_const (x := (0 : ℝ)) (c := (0 : SectionL2))).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => (PiLp.ext fun _ => map_zero (torusSpherePullback _ _)))
  | cons a s ih =>
    exact shifted_deriv_add (hx a List.mem_cons_self)
      (ih fun j hj => hx j (List.mem_cons_of_mem _ hj))

private theorem shifted_product_word_deriv {J : ℝ} {i : Letter} {w : List Letter}
    {A : List Letter → SectionL2 →L[ℝ] SectionL2} {x : List Letter → SectionL2}
    (hA : ∀ p, p.length ≤ w.length → HasShiftedCoefficientDeriv J i (A p) (A (i :: p)))
    (hx : ∀ p, p.length ≤ w.length →
      HasShiftedAcousticTangentialDeriv J i (x p) (x (i :: p))) :
    HasShiftedAcousticTangentialDeriv J i
      (shiftedProductWord A x w) (shiftedProductWord A x (i :: w)) := by
  have h := shifted_deriv_list_sum (s := graphWordSplits w)
    (x := fun p => A p.1 (x p.2))
    (dx := fun p => A (i :: p.1) (x p.2) + A p.1 (x (i :: p.2)))
    (fun p hp => by
      have hlen := graphWordSplits_length hp
      exact shifted_coeff_mul_deriv (hA p.1 (by omega)) (hx p.2 (by omega)))
  have he : shiftedProductWord A x (i :: w) =
      ((graphWordSplits w).map fun p => A (i :: p.1) (x p.2) + A p.1 (x (i :: p.2))).sum := by
    simp only [shiftedProductWord, graphWordSplits, List.map_append, List.map_map, Function.comp_def,
      List.sum_append, List.sum_map_add]
  rw [he]
  exact h

private theorem shifted_word_split_count (w : List Letter) :
    (graphWordSplits w).length = 2 ^ w.length := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [graphWordSplits, List.length_append, List.length_map, List.length_cons,
      ih, pow_succ, Nat.mul_two]

private theorem norm_shifted_list_sum_le {ι : Type*} (l : List ι) (x : ι → SectionL2)
    {B : ℝ} (h : ∀ i ∈ l, ‖x i‖ ≤ B) : ‖(l.map x).sum‖ ≤ (l.length : ℝ) * B := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul]
    exact (norm_add_le _ _).trans (add_comm B _ ▸ add_le_add
      (h i List.mem_cons_self) (ih fun j hj => h j (List.mem_cons_of_mem _ hj)))

private theorem norm_shifted_product_word_le {A : List Letter → SectionL2 →L[ℝ] SectionL2}
    {x : List Letter → SectionL2} {w : List Letter} {k : ℕ} {B R : ℝ}
    (hw : w.length ≤ k) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hA : ∀ p, p.length ≤ w.length → ‖A p‖ ≤ B)
    (hx : ∀ p, p.length ≤ w.length → ‖x p‖ ≤ R) :
    ‖shiftedProductWord A x w‖ ≤ (2 : ℝ) ^ k * B * R := by
  refine (norm_shifted_list_sum_le _ _ (B := B * R) ?_).trans ?_
  · intro p hp
    have hlen := graphWordSplits_length hp
    exact ((A p.1).le_of_opNorm_le (hA p.1 (by omega)) _).trans
      (mul_le_mul_of_nonneg_left (hx p.2 (by omega)) hB)
  · rw [shifted_word_split_count, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hw) (mul_nonneg hB hR)

/-- The projected equation forces the projection of every differentiated
residual to vanish. The first derivatives of that residual word bound its
entire ambient norm. -/
theorem norm_shifted_galerkin_defect_word_le
    {J B : ℝ} {N : ℕ} {w : List Letter} {r d : SectionL2} (hJ : J ≠ 0) (hB : 0 ≤ B)
    (hr : (shiftedAcousticTrial N).starProjection r = 0)
    (hd : HasShiftedAcousticTangentialWord J w r d)
    (v : Letter → SectionL2)
    (hv : ∀ i, HasShiftedAcousticTangentialDeriv J i d (v i))
    (hb : ∀ i, ‖v i‖ ≤ B) :
    ‖d‖ ≤ (max (2 * Real.pi)⁻¹ |J| * (Real.sqrt (Fintype.card Letter) * B)) / (N + 1 : ℝ) := by
  have hp := graphTangentialWord_shiftedAcoustic_initialTrace N hd
  have h0 : (shiftedAcousticTrial N).orthogonalProjectionOnto r = 0 := Subtype.ext hr
  rw [h0, map_zero] at hp
  simpa only [← hp, Submodule.coe_zero, sub_zero] using norm_shifted_cutoff_tail_le hJ hB N d v hv hb


/-- The actual mass, four fluxes, lower-order operator and source of the
projected shifted equation have a discarded defect of order `1/(N+1)`
through every word of length `k-2`. The input bounds are on the trial
solution words, its first normal derivative, and the coefficient and
source jets. -/
theorem exists_shifted_galerkin_defect_word_le
    (P : FiniteGraphOverlapCoefficients (OuterTorus × UnitSphere)) (t : ℝ)
    {N k : ℕ} {J B R : ℝ} (hJ : J ≠ 0) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (u v : shiftedAcousticTrial N)
    (A Q : List Letter → SectionL2 →L[ℝ] SectionL2)
    (S : Fin 4 → List Letter → SectionL2 →L[ℝ] SectionL2)
    (f : List Letter → SectionL2)
    (hA : A [] = P.mass t) (hS : ∀ j, S j [] = P.flux j t)
    (hcoef : ∀ p, p.length ≤ k →
      ‖A p‖ ≤ B ∧ ‖Q p‖ ≤ B ∧ ∀ j, ‖S j p‖ ≤ B)
    (hder : ∀ p, p.length < k → ∀ i,
      HasShiftedCoefficientDeriv J i (A p) (A (i :: p)) ∧
      HasShiftedCoefficientDeriv J i (Q p) (Q (i :: p)) ∧
      ∀ j, HasShiftedCoefficientDeriv J i (S j p) (S j (i :: p)))
    (hf : ∀ p, p.length ≤ k → ‖f p‖ ≤ R)
    (hdf : ∀ p, p.length < k → ∀ i, HasShiftedAcousticTangentialDeriv J i (f p) (f (i :: p)))
    (hu : ∀ p, p.length ≤ k → ‖graphTangentialWord (shiftedAcousticTrialTangentialDeriv N J) p u‖ ≤ R)
    (hv : ∀ p, p.length + 1 ≤ k → ‖graphTangentialWord (shiftedAcousticTrialTangentialDeriv N J) p v‖ ≤ R)
    (he : (shiftedAcousticTrial N).orthogonalProjectionOnto
      (P.mass t v + ∑ j, P.flux j t
        (shiftedAcousticTrialTangentialDeriv N J (shiftedAcousticFluxDirection j) u)) =
      (shiftedAcousticTrial N).orthogonalProjectionOnto (Q [] u + f []))
    (w : List Letter) (hw : w.length + 2 ≤ k) :
    ∃ d : SectionL2,
      HasShiftedAcousticTangentialWord J w
        (P.mass t v + (∑ j, P.flux j t
          (shiftedAcousticTrialTangentialDeriv N J (shiftedAcousticFluxDirection j) u)) -
          (Q [] u + f [])) d ∧
      ‖d‖ ≤ (max (2 * Real.pi)⁻¹ |J| *
        (Real.sqrt (Fintype.card Letter) * (6 * ((2 : ℝ) ^ k * B * R) + R))) /
          (N + 1 : ℝ) := by
  let D := shiftedAcousticTrialTangentialDeriv N J
  let W (x : shiftedAcousticTrial N) (p : List Letter) : SectionL2 := graphTangentialWord D p x
  let H (j : Fin 4) (p : List Letter) : SectionL2 := W (D (shiftedAcousticFluxDirection j) u) p
  let r (p : List Letter) :=
    shiftedProductWord A (W v) p + (∑ j, shiftedProductWord (S j) (H j) p) -
      (shiftedProductWord Q (W u) p + f p)
  have hW (x : shiftedAcousticTrial N) (i : Letter) (p : List Letter) :
      HasShiftedAcousticTangentialDeriv J i (W x p) (W x (i :: p)) :=
    hasShiftedAcousticTangentialDeriv_trial N J i (graphTangentialWord D p x)
  have hr₀ : r [] = P.mass t v + (∑ j, P.flux j t (D (shiftedAcousticFluxDirection j) u)) -
      (Q [] u + f []) := by
    simp only [r, shiftedProductWord, graphWordSplits, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, W, H, graphTangentialWord,
      ContinuousLinearMap.id_apply, hA, hS]
  have hstep (p : List Letter) (hp : p.length < k) (i : Letter) :
      HasShiftedAcousticTangentialDeriv J i (r p) (r (i :: p)) := by
    apply shifted_deriv_sub
    · apply shifted_deriv_add
      · exact shifted_product_word_deriv (fun q hq => (hder q (hq.trans_lt hp) i).1)
          (fun q _ => hW v i q)
      · apply shifted_deriv_sum
        intro j _
        exact shifted_product_word_deriv (fun q hq => (hder q (hq.trans_lt hp) i).2.2 j)
          (fun q _ => hW (D (shiftedAcousticFluxDirection j) u) i q)
    · exact shifted_deriv_add
        (shifted_product_word_deriv (fun q hq => (hder q (hq.trans_lt hp) i).2.1)
          (fun q _ => hW u i q)) (hdf p hp i)
  have hword (p : List Letter) (hp : p.length ≤ k) :
      HasShiftedAcousticTangentialWord J p (r []) (r p) := by
    induction p with
    | nil => rfl
    | cons i p ih => exact ⟨r p, ih (by simp only [List.length_cons] at hp; omega), hstep p (by simpa using hp) i⟩
  have hbound (p : List Letter) (hp : p.length + 1 ≤ k) :
      ‖r p‖ ≤ 6 * ((2 : ℝ) ^ k * B * R) + R := by
    let C := (2 : ℝ) ^ k * B * R
    have hM : ‖shiftedProductWord A (W v) p‖ ≤ C :=
      norm_shifted_product_word_le (by omega) hB hR
        (fun q hq => (hcoef q (by omega)).1) (fun q hq => hv q (by omega))
    have hQ : ‖shiftedProductWord Q (W u) p‖ ≤ C :=
      norm_shifted_product_word_le (by omega) hB hR
        (fun q hq => (hcoef q (by omega)).2.1) (fun q hq => hu q (by omega))
    have hS (j : Fin 4) : ‖shiftedProductWord (S j) (H j) p‖ ≤ C := by
      apply norm_shifted_product_word_le (by omega) hB hR
        (fun q hq => (hcoef q (by omega)).2.2 j)
      intro q hq
      change ‖graphTangentialWord D q (D (shiftedAcousticFluxDirection j) u)‖ ≤ R
      have hh := hu (q ++ [shiftedAcousticFluxDirection j]) (by simp; omega)
      simpa only [graph_tangentialWord_append_apply, graphTangentialWord,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using hh
    have hsum : ‖∑ j, shiftedProductWord (S j) (H j) p‖ ≤ 4 * C := by
      calc
        _ ≤ ∑ j : Fin 4, ‖shiftedProductWord (S j) (H j) p‖ := norm_sum_le _ _
        _ ≤ ∑ _ : Fin 4, C := Finset.sum_le_sum fun j _ => hS j
        _ = _ := by simp
    calc
      ‖r p‖ ≤ (‖shiftedProductWord A (W v) p‖ +
          ‖∑ j, shiftedProductWord (S j) (H j) p‖) + (‖shiftedProductWord Q (W u) p‖ + ‖f p‖) :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))
      _ ≤ _ := by linarith only [hM, hQ, hsum, hf p (by omega)]
  have hzero : (shiftedAcousticTrial N).starProjection (r []) = 0 := by
    rw [hr₀, map_sub, sub_eq_zero]
    exact congrArg Subtype.val he
  have hd := hword w (by omega)
  refine ⟨r w, hr₀ ▸ hd, ?_⟩
  exact norm_shifted_galerkin_defect_word_le hJ (by positivity) hzero hd
    (fun i => r (i :: w)) (hstep w (by omega)) (fun i => hbound (i :: w) (by simp only [List.length_cons]; omega))


/-- Strong convergence of the full Galerkin sequence lifts from order zero
through order `k-1`, using its uniform order-`k` bounds. The limit words
satisfy the distributional integration-by-parts relation against every
finite section, and retain the original pointwise word bounds. -/
theorem exists_shifted_galerkin_word_limits
    {T : Type*} {s : Set T} {k : ℕ} {J B : ℝ}
    (hJ : J ≠ 0) (hB : 0 ≤ B)
    (u : (n : ℕ) → T → shiftedAcousticTrial n) (U : T → SectionL2)
    (hu : TendstoUniformlyOn (fun n t => (u n t : SectionL2)) U atTop s)
    (hb : ∀ n t, t ∈ s → ∀ w : List Letter, w.length ≤ k →
      ‖graphTangentialWord (shiftedAcousticTrialTangentialDeriv n J) w (u n t)‖ ≤ B) :
    ∃ F : (w : List Letter) → w.length < k → T → SectionL2,
      (∀ w hw, TendstoUniformlyOn
        (fun n t => (graphTangentialWord (shiftedAcousticTrialTangentialDeriv n J) w (u n t) :
          SectionL2)) (F w hw) atTop s) ∧
      (∀ hw, EqOn (F [] hw) U s) ∧
      (∀ w hw t, t ∈ s → ‖F w hw t‖ ≤ B) ∧
      ∀ (i : Letter) w (hw : (i :: w).length < k) t, t ∈ s →
        ∀ M (φ : shiftedAcousticTrial M),
        inner ℝ (F (i :: w) hw t) (φ : SectionL2) =
          -inner ℝ (F w (by simp only [List.length_cons] at hw; omega) t) (shiftedAcousticTrialTangentialDeriv M J i φ : SectionL2) := by
  let x (w : List Letter) (n : ℕ) (t : T) : SectionL2 :=
    graphTangentialWord (shiftedAcousticTrialTangentialDeriv n J) w (u n t)
  have hd (i : Letter) (w : List Letter) (n : ℕ) (t : T) :
      HasShiftedAcousticTangentialDeriv J i (x w n t) (x (i :: w) n t) :=
    hasShiftedAcousticTangentialDeriv_trial n J i
      (graphTangentialWord (shiftedAcousticTrialTangentialDeriv n J) w (u n t))
  have h (w : List Letter) (hw : w.length < k) :
      ∃ F : T → SectionL2, TendstoUniformlyOn (x w) F atTop s := by
    induction w with
    | nil => exact ⟨U, hu⟩
    | cons i w ih =>
      obtain ⟨G, hG⟩ := ih (by simp only [List.length_cons] at hw; omega)
      exact exists_tendstoUniformlyOn_shifted_tangential_deriv hJ hB hG
        (fun n t _ => hd i w n t) (fun n t j => x (j :: i :: w) n t)
        (fun n t _ j => hd j (i :: w) n t) (fun n t ht j => hb n t ht _ (by simp only [List.length_cons] at hw ⊢; omega))
  choose F hF using h
  refine ⟨F, hF, fun hw t ht => ?_, fun w hw t ht => ?_, fun i w hw t ht M φ => ?_⟩
  · exact tendsto_nhds_unique ((hF [] hw).tendsto_at ht) (hu.tendsto_at ht)
  · exact le_of_tendsto ((hF w hw).tendsto_at ht).norm
      (Eventually.of_forall fun n => hb n t ht w hw.le)
  · exact inner_shifted_tangential_limit_eq_neg ((hF w (by simp only [List.length_cons] at hw; omega)).tendsto_at ht)
      ((hF (i :: w) hw).tendsto_at ht) (fun n => hd i w n t) M φ

/-- A uniform inverse-cutoff bound on the discarded residual implies
uniform decay on the full closed normal interval. -/
theorem tendstoUniformlyOn_shifted_cutoff_residual
    {T : Type*} {s : Set T} {C : ℝ} {r : ℕ → T → SectionL2}
    (h : ∀ n t, t ∈ s → ‖r n t‖ ≤ C / (n + 1 : ℝ)) :
    TendstoUniformlyOn r (fun _ => 0) atTop s := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp (cutoff_rate_tendsto_zero C) ε hε] with n hn t ht
  rw [dist_comm, dist_zero_right]
  exact (h n t ht).trans_lt (by
    rw [Real.dist_eq, sub_zero] at hn
    exact (le_abs_self _).trans_lt hn)


private theorem shifted_difference_energy
    {K B L : ℝ} {J : ℝ} {t : ℝ} {x : ℝ → SectionL2} {v g : SectionL2}
    {A : ℝ → SectionL2 →L[ℝ] SectionL2} {A' Q : SectionL2 →L[ℝ] SectionL2}
    {S C : Fin 4 → SectionL2 →L[ℝ] SectionL2} {y : Fin 4 → SectionL2}
    (hA : HasDerivAt A A' t) (hx : HasDerivAt x v t)
    (hAs : (A t : SectionL2 →ₗ[ℝ] SectionL2).IsSymmetric)
    (hSs : ∀ i, (S i : SectionL2 →ₗ[ℝ] SectionL2).IsSymmetric)
    (hS : ∀ i, HasShiftedCoefficientDeriv J (shiftedAcousticFluxDirection i) (S i) (C i))
    (hy : ∀ i, HasShiftedAcousticTangentialDeriv J (shiftedAcousticFluxDirection i) (x t) (y i))
    (he : A t v + ∑ i, S i (y i) = Q (x t) + g)
    (hAt : ‖A'‖ ≤ K) (hCt : ∀ i, ‖C i‖ ≤ B) (hQt : ‖Q‖ ≤ L) :
    ∃ e' : ℝ, HasDerivAt (fun s => inner ℝ (x s) (A s (x s))) e' t ∧
      |e'| ≤ (K + 4 * B + 2 * L + 1) * ‖x t‖ ^ 2 + ‖g‖ ^ 2 := by
  let e' := inner ℝ (x t) (A' (x t)) + (∑ i, inner ℝ (x t) (C i (x t))) +
    2 * inner ℝ (x t) (Q (x t) + g)
  refine ⟨e', ?_, ?_⟩
  · have hcancel (i : Fin 4) : 2 * inner ℝ (x t) (S i (y i)) =
        -inner ℝ (x t) (C i (x t)) := by
      have hh := (hy i).inner_eq_neg (shifted_coeff_mul_deriv (hS i) (hy i))
      have hsymm : inner ℝ (y i) (S i (x t)) = inner ℝ (x t) (S i (y i)) :=
        ((hSs i).apply_clm _ _).symm.trans (real_inner_comm _ _)
      rw [hsymm, inner_add_right] at hh
      linarith only [hh]
    have hpair := congrArg (fun z : SectionL2 => inner ℝ (x t) z) he
    simp only [inner_add_right, inner_sum] at hpair
    have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (Fin 4))) rfl
      (fun i _ => hcancel i)
    rw [← Finset.mul_sum, Finset.sum_neg_distrib] at hsum
    have henergy := hasDerivWithinAt_symmetric_energy hx.hasDerivWithinAt
      (s := Set.univ) hA.hasDerivWithinAt hAs
    apply hasDerivWithinAt_univ.mp
    convert henergy using 1
    rw [real_inner_comm (A t (x t)) v, hAs.apply_clm (x t) v]
    simp only [e', inner_add_right]
    linarith only [hpair, hsum]
  · have hcoef (F : SectionL2 →L[ℝ] SectionL2) (N : ℝ) (hN : ‖F‖ ≤ N) :
        |inner ℝ (x t) (F (x t))| ≤ N * ‖x t‖ ^ 2 :=
      (abs_real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left (F.le_of_opNorm_le hN _) (norm_nonneg _)).trans_eq (by ring))
    have hdiv : |∑ i, inner ℝ (x t) (C i (x t))| ≤ 4 * B * ‖x t‖ ^ 2 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _ : Fin 4, B * ‖x t‖ ^ 2 := Finset.sum_le_sum fun i _ => hcoef _ _ (hCt i)
        _ = _ := by simp [mul_assoc]
    have hpair : |inner ℝ (x t) (Q (x t) + g)| ≤ L * ‖x t‖ ^ 2 + ‖x t‖ * ‖g‖ := by
      rw [inner_add_right]
      exact (abs_add_le _ _).trans (add_le_add (hcoef _ _ hQt) (abs_real_inner_le_norm _ _))
    have hforcing : |2 * inner ℝ (x t) (Q (x t) + g)| ≤
        2 * (L * ‖x t‖ ^ 2 + ‖x t‖ * ‖g‖) := by
      rw [abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2)]
      exact mul_le_mul_of_nonneg_left hpair zero_le_two
    dsimp only [e']
    have hsum := (abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add (hcoef A' K hAt) hdiv)) hforcing)
    nlinarith only [hsum, sq_nonneg (‖x t‖ - ‖g‖)]

/-- Uniform residual decay and convergence of the projected initial trace
give full-sequence convergence on the closed interval. Symmetry cancels
the principal fluxes against the actual phase and rotation derivatives. -/
theorem exists_shifted_galerkin_base_limit
    (P : FiniteGraphOverlapCoefficients (OuterTorus × UnitSphere))
    {a b s c K B L J C₀ : ℝ} (hs : s ∈ Icc a b) (hc : 0 < c)
    (hK : 0 ≤ K) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (Q A' : ℝ → SectionL2 →L[ℝ] SectionL2)
    (C : Fin 4 → ℝ → SectionL2 →L[ℝ] SectionL2) (f : ℝ → SectionL2) (u₀ : SectionL2)
    (u v : (n : ℕ) → ℝ → shiftedAcousticTrial n)
    (hA : ∀ t ∈ Icc a b, HasDerivAt (P.mass (ν := outerTransverseMeasure)) (A' t) t)
    (hM : ∀ t ∈ Icc a b, ∀ x, (P.M t x).IsSymm)
    (hcoer : ∀ t ∈ Icc a b, ∀ x : SectionL2, c * ‖x‖ ^ 2 ≤ inner ℝ x (P.mass t x))
    (hS : ∀ t ∈ Icc a b, ∀ i,
      HasShiftedCoefficientDeriv J (shiftedAcousticFluxDirection i) (P.flux i t) (C i t))
    (hbounds : ∀ t ∈ Icc a b, ‖A' t‖ ≤ K ∧ ‖Q t‖ ≤ L ∧ ∀ i, ‖C i t‖ ≤ B)
    (hu : ∀ n t, t ∈ Icc a b → HasDerivAt (u n) (v n t) t)
    (hinit : Tendsto (fun n => (u n s : SectionL2)) atTop (𝓝 u₀))
    (hr : ∀ n t, t ∈ Icc a b →
      ‖P.mass t (v n t) + (∑ i, P.flux i t
        (shiftedAcousticTrialTangentialDeriv n J (shiftedAcousticFluxDirection i) (u n t))) -
        (Q t (u n t) + f t)‖ ≤ C₀ / (n + 1 : ℝ)) :
    ∃ U : ℝ → SectionL2, TendstoUniformlyOn (fun n t => (u n t : SectionL2)) U atTop (Icc a b) := by
  let X (n : ℕ) (t : ℝ) : SectionL2 := u n t
  let V (n : ℕ) (t : ℝ) : SectionL2 := v n t
  let Y (n : ℕ) (i : Fin 4) (t : ℝ) : SectionL2 :=
    shiftedAcousticTrialTangentialDeriv n J (shiftedAcousticFluxDirection i) (u n t)
  let r (n : ℕ) (t : ℝ) := P.mass t (V n t) + (∑ i, P.flux i t (Y n i t)) - (Q t (X n t) + f t)
  let d (n : ℕ) := 2 * (C₀ / (n + 1 : ℝ)) ^ 2
  let E := (K + 4 * B + 2 * L + 1) / c
  let F := Real.exp ((E + 1) * (b - a)) / c
  let M := max ‖P.mass (ν := outerTransverseMeasure) s‖ 1
  have hE : 0 ≤ E := div_nonneg (by linarith) hc.le
  have hF : 0 ≤ F := div_nonneg (Real.exp_pos _).le hc.le
  have hM₀ : 0 ≤ M := zero_le_one.trans (le_max_right ..)
  apply exists_tendstoUniformlyOn_of_squared_stability X u₀ d (t₀ := s) (C := F * M)
    (mul_nonneg hF hM₀)
  · exact hinit
  · simpa only [d, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using
      (cutoff_rate_tendsto_zero C₀).pow 2 |>.const_mul 2
  · intro n m t ht
    let x (z : ℝ) := X n z - X m z
    let e (z : ℝ) := inner ℝ (x z) (P.mass z (x z))
    have hx (j : ℕ) (z : ℝ) (hz : z ∈ Icc a b) : HasDerivAt (X j) (V j z) z :=
      (shiftedAcousticTrial j).subtypeL.hasFDerivAt.comp_hasDerivAt z (hu j z hz)
    have hxc : ContinuousOn x (Icc a b) :=
      fun z hz => ((hx n z hz).sub (hx m z hz)).continuousAt.continuousWithinAt
    have hAc : ContinuousOn (P.mass (ν := outerTransverseMeasure)) (Icc a b) :=
      fun z hz => (hA z hz).continuousAt.continuousWithinAt
    have hec : ContinuousOn e (Icc a b) := hxc.inner (hAc.clm_apply hxc)
    have hnon (z : ℝ) (hz : z ∈ Icc a b) : 0 ≤ e z :=
      (mul_nonneg hc.le (sq_nonneg _)).trans (hcoer z hz _)
    have hh (z : ℝ) (hz : z ∈ Ioo a b) :
        ∃ e' : ℝ, HasDerivAt e e' z ∧ |e'| ≤ E * e z + (d n + d m) := by
      have hz' := Ioo_subset_Icc_self hz
      have hsym := P.symmetric (ν := outerTransverseMeasure) z (hM z hz')
      have hshift (j i) := hasShiftedAcousticTangentialDeriv_trial j J
        (shiftedAcousticFluxDirection i) (u j z)
      have heq : P.mass z (V n z - V m z) +
          (∑ i, P.flux i z (Y n i z - Y m i z)) =
            Q z (x z) + (r n z - r m z) := by
        simp only [r, x, map_sub, Finset.sum_sub_distrib]
        abel
      obtain ⟨e', hder, hrate⟩ := shifted_difference_energy (hA z hz')
        ((hx n z hz').sub (hx m z hz')) hsym.1 hsym.2 (hS z hz')
        (fun i => shifted_deriv_sub (hshift n i) (hshift m i)) heq
        (hbounds z hz').1 (hbounds z hz').2.2 (hbounds z hz').2.1
      have hd : ‖r n z - r m z‖ ^ 2 ≤ d n + d m := by
        have hnn := pow_le_pow_left₀ (norm_nonneg _) (hr n z hz') 2
        have hmm := pow_le_pow_left₀ (norm_nonneg _) (hr m z hz') 2
        have hnm := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (r n z) (r m z)) 2
        dsimp only [d]
        nlinarith only [hnn, hmm, hnm, sq_nonneg (‖r n z‖ - ‖r m z‖)]
      have hmass := mul_le_mul_of_nonneg_left (hcoer z hz' (x z)) hE
      change E * (c * ‖x z‖ ^ 2) ≤ E * e z at hmass
      dsimp only [E] at hmass
      rw [← mul_assoc, div_mul_cancel₀ _ hc.ne'] at hmass
      exact ⟨e', hder, hrate.trans (add_le_add hmass hd)⟩
    let e' (z : ℝ) := deriv e z
    have hder (z : ℝ) (hz : z ∈ Ioo a b) : HasDerivAt e (e' z) z := by
      dsimp only [e']
      rw [(hh z hz).choose_spec.1.deriv]
      exact (hh z hz).choose_spec.1
    have hrate (z : ℝ) (hz : z ∈ Ioo a b) : |e' z| ≤ E * e z + (d n + d m) := by
      dsimp only [e']
      rw [(hh z hz).choose_spec.1.deriv]
      exact (hh z hz).choose_spec.2
    have hd₀ (n : ℕ) : 0 ≤ d n := mul_nonneg zero_le_two (sq_nonneg _)
    have henergy := le_exp_mul_of_abs_deriv_le_on_Icc hE (add_nonneg (hd₀ n) (hd₀ m))
      hec hder hnon hrate hs ht
    have he₀ : e s ≤ ‖P.mass (ν := outerTransverseMeasure) s‖ * ‖x s‖ ^ 2 := by
      exact (real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left ((P.mass s).le_opNorm (x s)) (norm_nonneg _)).trans_eq (by ring))
    rw [dist_eq_norm, dist_eq_norm]
    change ‖x t‖ ^ 2 ≤ F * M * (‖x s‖ ^ 2 + d n + d m)
    apply (mul_le_mul_iff_right₀ hc).mp
    have hbound : e s + (d n + d m) ≤ M * (‖x s‖ ^ 2 + d n + d m) := by
      have h₁ := mul_le_mul_of_nonneg_right (le_max_left ‖P.mass (ν := outerTransverseMeasure) s‖ 1)
        (sq_nonneg ‖x s‖)
      have h₂ := mul_le_mul_of_nonneg_right (le_max_right ‖P.mass (ν := outerTransverseMeasure) s‖ 1)
        (add_nonneg (hd₀ n) (hd₀ m))
      dsimp only [M]
      linarith only [he₀, h₁, h₂]
    calc
      c * ‖x t‖ ^ 2 ≤ e t := hcoer t ht _
      _ ≤ _ := henergy
      _ ≤ Real.exp ((E + 1) * (b - a)) * (M * (‖x s‖ ^ 2 + d n + d m)) :=
        mul_le_mul_of_nonneg_left hbound (Real.exp_pos _).le
      _ = _ := by
        have hcancel : c * F = Real.exp ((E + 1) * (b - a)) := by
          dsimp only [F]
          rw [mul_comm, div_mul_cancel₀ _ hc.ne']
        rw [← hcancel]
        ring


/-- Projecting a fixed initial section supplies the trace convergence in
the closed-interval assembly. -/
theorem tendsto_shifted_galerkin_fixed_trace
    {x : SectionL2} {u : (n : ℕ) → shiftedAcousticTrial n}
    (hu : ∀ n, u n = (shiftedAcousticTrial n).orthogonalProjectionOnto x) :
    Tendsto (fun n => (u n : SectionL2)) atTop (𝓝 x) := by
  exact (tendsto_shiftedAcousticTrial_starProjection x).congr
    (fun n => by rw [hu n, ← Submodule.starProjection_apply])

/-- Convergence of the transition sequence supplies the outgoing initial
trace after the exact rescaling at the common section. -/
theorem tendsto_shifted_galerkin_outgoing_trace
    {ε R₀ a : ℝ} {u v : (n : ℕ) → ℝ → shiftedAcousticTrial n} {U : ℝ → SectionL2}
    (ha : a ≤ R₀)
    (hu : TendstoUniformlyOn (fun n t => (u n t : SectionL2)) U atTop (Icc a R₀))
    (htrace : ∀ n, v n (ε ^ 2 * R₀) = (shiftedAcousticTrial n).orthogonalProjectionOnto
      (shiftedOuterTraceMap ε (u n R₀))) :
    Tendsto (fun n => (v n (ε ^ 2 * R₀) : SectionL2)) atTop
      (𝓝 (shiftedOuterTraceMap ε (U R₀))) := by
  have h := (shiftedOuterTraceMap ε).continuous.continuousAt.tendsto.comp
    (hu.tendsto_at ⟨ha, le_rfl⟩)
  refine h.congr fun n => ?_
  have hm := shiftedOuterTraceMap_mem_trial (u n R₀).property ε
  change shiftedOuterTraceMap ε (u n R₀) = (v n (ε ^ 2 * R₀) : SectionL2)
  rw [htrace n, ← Submodule.starProjection_apply]
  exact (Submodule.starProjection_eq_self_iff.mpr hm).symm

/-- For either outer normalization, cutoff-uniform mixed word bounds pass
to an actual solution of the unprojected normal integral equation on the
closed continuation interval. Its tangential words converge uniformly
through order `k-1`, retain their bounds, and are identified by pairing
against the torus–sphere trial sections. -/
theorem exists_shifted_galerkin_continuation_on_Icc
    (P : FiniteGraphOverlapCoefficients (OuterTorus × UnitSphere))
    {a b s c T B R J : ℝ} {k : ℕ} (hk : 2 ≤ k) (hs : s ∈ Icc a b) (hc : 0 < c)
    (hJ : J ≠ 0) (hT : 0 ≤ T) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (A Q : ℝ → List Letter → SectionL2 →L[ℝ] SectionL2)
    (S : ℝ → Fin 4 → List Letter → SectionL2 →L[ℝ] SectionL2)
    (A' : ℝ → SectionL2 →L[ℝ] SectionL2)
    (f : ℝ → List Letter → SectionL2) (u₀ : SectionL2)
    (u v : (n : ℕ) → ℝ → shiftedAcousticTrial n)
    (hA : ∀ t ∈ Icc a b, A t [] = P.mass t) (hS : ∀ t ∈ Icc a b, ∀ j, S t j [] = P.flux j t)
    (hAt : ∀ t ∈ Icc a b, HasDerivAt (P.mass (ν := outerTransverseMeasure)) (A' t) t)
    (hT' : ∀ t ∈ Icc a b, ‖A' t‖ ≤ T)
    (hM : ∀ t ∈ Icc a b, ∀ x, (P.M t x).IsSymm)
    (hcoer : ∀ t ∈ Icc a b, ∀ x : SectionL2, c * ‖x‖ ^ 2 ≤ inner ℝ x (P.mass t x))
    (hSc : ∀ i, ContinuousOn (P.flux (ν := outerTransverseMeasure) i) (Icc a b))
    (hQc : ContinuousOn (fun t => Q t []) (Icc a b))
    (hcoef : ∀ t ∈ Icc a b, ∀ p, p.length ≤ k →
      ‖A t p‖ ≤ B ∧ ‖Q t p‖ ≤ B ∧ ∀ j, ‖S t j p‖ ≤ B)
    (hder : ∀ t ∈ Icc a b, ∀ p, p.length < k → ∀ i,
      HasShiftedCoefficientDeriv J i (A t p) (A t (i :: p)) ∧
      HasShiftedCoefficientDeriv J i (Q t p) (Q t (i :: p)) ∧
      ∀ j, HasShiftedCoefficientDeriv J i (S t j p) (S t j (i :: p)))
    (hf : ∀ t ∈ Icc a b, ∀ p, p.length ≤ k → ‖f t p‖ ≤ R)
    (hdf : ∀ t ∈ Icc a b, ∀ p, p.length < k → ∀ i,
      HasShiftedAcousticTangentialDeriv J i (f t p) (f t (i :: p)))
    (hu : ∀ n t, t ∈ Icc a b → ∀ p : List Letter, p.length ≤ k →
      ‖graphTangentialWord (shiftedAcousticTrialTangentialDeriv n J) p (u n t)‖ ≤ R)
    (hv : ∀ n t, t ∈ Icc a b → ∀ p : List Letter, p.length + 1 ≤ k →
      ‖graphTangentialWord (shiftedAcousticTrialTangentialDeriv n J) p (v n t)‖ ≤ R)
    (hvc : ∀ n, ContinuousOn (v n) (Icc a b))
    (hdu : ∀ n t, t ∈ Icc a b → HasDerivAt (u n) (v n t) t)
    (hinit : Tendsto (fun n => (u n s : SectionL2)) atTop (𝓝 u₀))
    (he : ∀ n t, t ∈ Icc a b → (shiftedAcousticTrial n).orthogonalProjectionOnto
      (P.mass t (v n t) + ∑ j, P.flux j t
        (shiftedAcousticTrialTangentialDeriv n J (shiftedAcousticFluxDirection j) (u n t))) =
      (shiftedAcousticTrial n).orthogonalProjectionOnto (Q t [] (u n t) + f t [])) :
    ∃ (U V : ℝ → SectionL2) (W : (w : List Letter) → w.length < k → ℝ → SectionL2),
      U s = u₀ ∧
      TendstoUniformlyOn (fun n t => (u n t : SectionL2)) U atTop (Icc a b) ∧
      TendstoUniformlyOn (fun n t => (v n t : SectionL2)) V atTop (Icc a b) ∧
      (∀ w hw, TendstoUniformlyOn
        (fun n t => (graphTangentialWord (shiftedAcousticTrialTangentialDeriv n J) w (u n t) :
          SectionL2)) (W w hw) atTop (Icc a b)) ∧
      (∀ hw, EqOn (W [] hw) U (Icc a b)) ∧
      (∀ w hw t, t ∈ Icc a b → ‖W w hw t‖ ≤ R) ∧
      (∀ t ∈ Icc a b, ‖V t‖ ≤ R) ∧
      (∀ (i : Letter) w (hw : (i :: w).length < k) t, t ∈ Icc a b →
        ∀ M (φ : shiftedAcousticTrial M),
        inner ℝ (W (i :: w) hw t) (φ : SectionL2) =
          -inner ℝ (W w (by simp only [List.length_cons] at hw; omega) t)
            (shiftedAcousticTrialTangentialDeriv M J i φ : SectionL2)) ∧
      (∀ t ∈ Icc a b, P.mass t (V t) +
        (∑ j, P.flux j t (W [shiftedAcousticFluxDirection j] (by simp; omega) t)) =
          Q t [] (U t) + f t []) ∧
      ∀ r ∈ Icc a b, ∀ t ∈ Icc a b, U t = U r + ∫ z in r..t, V z := by
  let C := max (2 * Real.pi)⁻¹ |J| *
    (Real.sqrt (Fintype.card Letter) * (6 * ((2 : ℝ) ^ k * B * R) + R))
  let Y (n : ℕ) (j : Fin 4) : shiftedAcousticTrial n →L[ℝ] SectionL2 :=
    (shiftedAcousticTrial n).subtypeL.comp
      (shiftedAcousticTrialTangentialDeriv n J (shiftedAcousticFluxDirection j))
  let r (n : ℕ) (t : ℝ) := P.mass t (v n t) +
    (∑ j, P.flux j t (Y n j (u n t))) - (Q t [] (u n t) + f t [])
  have hr (n : ℕ) (t : ℝ) (ht : t ∈ Icc a b) : ‖r n t‖ ≤ C / (n + 1 : ℝ) := by
    obtain ⟨d, hd, hb⟩ := exists_shifted_galerkin_defect_word_le P t hJ hB hR (u n t) (v n t)
      (A t) (Q t) (S t) (f t) (hA t ht) (hS t ht) (hcoef t ht) (hder t ht)
      (hf t ht) (hdf t ht) (hu n t ht) (hv n t ht) (he n t ht) [] (by simpa using hk)
    change r n t = d at hd
    rwa [hd]
  obtain ⟨U, hU⟩ := exists_shifted_galerkin_base_limit P hs hc hT hB hB
    (fun t => Q t []) A' (fun i t => S t i [shiftedAcousticFluxDirection i]) (fun t => f t []) u₀
    u v hAt hM hcoer (fun t ht i => by
      rw [← hS t ht i]
      exact (hder t ht [] (by simp; omega) (shiftedAcousticFluxDirection i)).2.2 i)
    (fun t ht => ⟨hT' t ht, (hcoef t ht [] (by simp)).2.1, fun i =>
      (hcoef t ht [_] (by simp; omega)).2.2 i⟩) hdu hinit hr
  obtain ⟨W, hW, hW₀, hWb, hpair⟩ := exists_shifted_galerkin_word_limits hJ hR u U hU hu
  let W₁ (j : Fin 4) := W [shiftedAcousticFluxDirection j] (by simp; omega)
  have hY (j : Fin 4) :
      TendstoUniformlyOn (fun n t => Y n j (u n t)) (W₁ j) atTop (Icc a b) := by
    simpa only [W₁, Y, graphTangentialWord, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, Submodule.subtypeL_apply] using
        hW [shiftedAcousticFluxDirection j] (by simp; omega)
  have hd : TendstoUniformlyOn r (fun _ => 0) atTop (Icc a b) :=
    tendstoUniformlyOn_shifted_cutoff_residual hr
  have hd' : TendstoUniformlyOn (fun n t =>
      (ContinuousLinearMap.id ℝ SectionL2 - (shiftedAcousticTrial n).starProjection) (r n t))
      (fun _ => 0) atTop (Icc a b) :=
    hd.congr (Eventually.of_forall fun n t ht =>
      graph_galerkin_defect_eq_discarded (shiftedAcousticTrial n) (P.mass t) (Q t [])
        (fun i => P.flux i t) (v n t) (u n t) (f t []) (fun j => Y n j (u n t)) (he n t ht))
  obtain ⟨V, _, hV, hEq, hInt⟩ := exists_shifted_acoustic_normal_limit P hc Y
    (fun t => Q t []) (fun t => f t []) u v U W₁ hcoer hSc hQc hvc hdu he hU hY hd'
  refine ⟨U, V, W, ?_, hU, hV, hW, hW₀, hWb, ?_, hpair, hEq, hInt⟩
  · exact tendsto_nhds_unique (hU.tendsto_at hs) hinit
  · intro t ht
    apply le_of_tendsto ((hV.tendsto_at ht).norm)
    exact Eventually.of_forall fun n => by
      change ‖v n t‖ ≤ R
      simpa only [graphTangentialWord, ContinuousLinearMap.id_apply] using hv n t ht [] (by simp; omega)


/-- Whenever the differentiated Galerkin paths converge together with
their normal derivatives, the normal integral identity passes to each
tangential word on the closed interval. -/
theorem shifted_galerkin_word_normal_integral
    {a b J : ℝ} (u v : (n : ℕ) → ℝ → shiftedAcousticTrial n)
    (w : List Letter) {U V : ℝ → SectionL2}
    (hv : ∀ n, ContinuousOn (v n) (Icc a b))
    (hd : ∀ n t, t ∈ Icc a b → HasDerivAt (u n) (v n t) t)
    (hU : TendstoUniformlyOn (fun n t =>
      (graphTangentialWord (shiftedAcousticTrialTangentialDeriv n J) w (u n t) : SectionL2))
      U atTop (Icc a b))
    (hV : TendstoUniformlyOn (fun n t =>
      (graphTangentialWord (shiftedAcousticTrialTangentialDeriv n J) w (v n t) : SectionL2))
      V atTop (Icc a b)) :
    ContinuousOn V (Icc a b) ∧
      ∀ r ∈ Icc a b, ∀ t ∈ Icc a b, U t = U r + ∫ z in r..t, V z := by
  let L (n : ℕ) : shiftedAcousticTrial n →L[ℝ] SectionL2 :=
    (shiftedAcousticTrial n).subtypeL.comp
      (graphTangentialWord (shiftedAcousticTrialTangentialDeriv n J) w)
  have hc (n : ℕ) : ContinuousOn (fun t => L n (v n t)) (Icc a b) :=
    (L n).continuous.comp_continuousOn (hv n)
  have hs (n : ℕ) (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivAt (fun t => L n (u n t)) (L n (v n t)) t :=
    (L n).hasFDerivAt.comp_hasDerivAt t (hd n t ht)
  have hI : ∀ t ∈ Icc a b, ∀ x : SectionL2,
      1 * ‖x‖ ^ 2 ≤ inner ℝ x (ContinuousLinearMap.id ℝ SectionL2 x) := by
    intro t ht x
    simp only [one_mul, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq, le_refl]
  exact ⟨hV.continuousOn (Eventually.of_forall hc).frequently, by
    obtain ⟨V', _, _, heq, hInt⟩ := exists_normal_integral_limit_of_mass
      (c := 1) (A := fun _ => ContinuousLinearMap.id ℝ SectionL2) zero_lt_one hI hc hs hU hV
    intro r hr t ht
    rw [hInt r hr t ht]
    congr 1
    apply intervalIntegral.integral_congr
    intro z hz
    have hz' : z ∈ Icc a b :=
      ⟨(le_min hr.1 ht.1).trans hz.1, hz.2.trans (max_le hr.2 ht.2)⟩
    exact heq z hz'⟩


/-- The normal derivatives of the Galerkin word limits converge through
tangential order `k-2`. The limit retains the mixed bounds and satisfies
the normal integral identity for each of those words. -/
theorem exists_shifted_galerkin_mixed_word_limits
    {a b J R : ℝ} {k : ℕ} (hk : 2 ≤ k) (hJ : J ≠ 0) (hR : 0 ≤ R)
    (u v : (n : ℕ) → ℝ → shiftedAcousticTrial n) (V : ℝ → SectionL2)
    (U : (w : List Letter) → w.length + 2 ≤ k → ℝ → SectionL2)
    (hvc : ∀ n, ContinuousOn (v n) (Icc a b))
    (hdu : ∀ n t, t ∈ Icc a b → HasDerivAt (u n) (v n t) t)
    (hV : TendstoUniformlyOn (fun n t => (v n t : SectionL2)) V atTop (Icc a b))
    (hU : ∀ w hw, TendstoUniformlyOn (fun n t =>
      (graphTangentialWord (shiftedAcousticTrialTangentialDeriv n J) w (u n t) : SectionL2))
      (U w hw) atTop (Icc a b))
    (hv : ∀ n t, t ∈ Icc a b → ∀ w : List Letter, w.length + 1 ≤ k →
      ‖graphTangentialWord (shiftedAcousticTrialTangentialDeriv n J) w (v n t)‖ ≤ R) :
    ∃ Z : (w : List Letter) → w.length + 2 ≤ k → ℝ → SectionL2,
      (∀ w hw, TendstoUniformlyOn (fun n t =>
        (graphTangentialWord (shiftedAcousticTrialTangentialDeriv n J) w (v n t) : SectionL2))
        (Z w hw) atTop (Icc a b)) ∧
      (∀ w hw t, t ∈ Icc a b → ‖Z w hw t‖ ≤ R) ∧
      ∀ w hw, ContinuousOn (Z w hw) (Icc a b) ∧
        ∀ r ∈ Icc a b, ∀ t ∈ Icc a b, U w hw t = U w hw r + ∫ z in r..t, Z w hw z := by
  obtain ⟨W, hW, _, hb, _⟩ :=
    exists_shifted_galerkin_word_limits (k := k - 1) hJ hR v V hV
      (fun n t ht w hw => hv n t ht w (by omega))
  let Z (w : List Letter) (hw : w.length + 2 ≤ k) := W w (by omega)
  have hZ (w : List Letter) (hw : w.length + 2 ≤ k) :
      TendstoUniformlyOn (fun n t =>
        (graphTangentialWord (shiftedAcousticTrialTangentialDeriv n J) w (v n t) : SectionL2))
        (Z w hw) atTop (Icc a b) := hW w _
  exact ⟨Z, hZ, fun w hw => hb w _, fun w hw =>
    shifted_galerkin_word_normal_integral u v w hvc hdu (hU w hw) (hZ w hw)⟩

end NLW
