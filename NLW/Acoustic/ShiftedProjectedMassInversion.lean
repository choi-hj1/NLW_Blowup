module

public import NLW.Acoustic.ShiftedCompletedMass
public import NLW.Acoustic.ShiftedWordLimitAssembly
import all NLW.Acoustic.ShiftedTorusContinuation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Inversion of the projected completed acoustic mass

The quadratic margin survives orthogonal compression. Tangential derivatives
of the inverse are estimated using the compressed Leibniz rule and the
strictly shorter field words in its mass commutator.
-/

public section

namespace NLW

open MeasureTheory
open scoped Matrix

local notation "SectionL2" => L2Array (Fin 6) outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "compression" => graphGalerkinCompression

/-- The pointwise quadratic margin gives a uniform inverse on every shifted
acoustic trial space. -/
theorem shifted_projected_mass_exists_inverse
    (P : FiniteGraphOverlapCoefficients (OuterTorus × UnitSphere)) (t : ℝ) {c : ℝ}
    (hc : 0 < c)
    (hP : ∀ x z, c * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (finiteGraphOverlapMass P.mode P.ε (P.d t x) (P.A t x) (P.T t x) (P.M t x) *ᵥ z))
    (N : ℕ) :
    let V := shiftedAcousticTrial N
    ∃ e : V ≃L[ℝ] V, (e : V →L[ℝ] V) = compression V (P.mass t) ∧
      ‖(e.symm : V →L[ℝ] V)‖ ≤ c⁻¹ :=
  graphGalerkinCompression_exists_inverse _ _ hc
    (fun v => shifted_outer_interval_mass_coercive P t hP (v : SectionL2))

private def operatorCommutator {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : E →L[ℝ] E) : (E →L[ℝ] E) →ₗ[ℝ] (E →L[ℝ] E) where
  toFun A := D.comp A - A.comp D
  map_add' A B := by
    apply ContinuousLinearMap.ext
    intro x
    change D (A x + B x) - (A (D x) + B (D x)) =
      (D (A x) - A (D x)) + (D (B x) - B (D x))
    rw [map_add]
    abel
  map_smul' c A := by
    apply ContinuousLinearMap.ext
    intro x
    change D (c • A x) - c • A (D x) = c • (D (A x) - A (D x))
    rw [map_smul, smul_sub]

private theorem compressed_coefficient_word_eq
    {N m : ℕ} {J : ℝ} (A : List Letter → SectionL2 →L[ℝ] SectionL2)
    (hA : ∀ p : List Letter, p.length < m → ∀ i, HasShiftedCoefficientDeriv J i (A p) (A (i :: p)))
    (w : List Letter) (hw : w.length ≤ m) :
    let V := shiftedAcousticTrial N
    let D := shiftedAcousticTrialTangentialDeriv N J
    graphCoefficientWord (fun i => operatorCommutator (D i)) w (compression V (A [])) =
      compression V (A w) := by
  dsimp only
  induction w with
  | nil => rfl
  | cons i w ih =>
    have hw' : w.length < m := Nat.lt_of_succ_le hw
    rw [graphCoefficientWord, LinearMap.comp_apply, ih hw'.le]
    apply ContinuousLinearMap.ext
    intro x
    change shiftedAcousticTrialTangentialDeriv N J i
        (compression (shiftedAcousticTrial N) (A w) x) -
        compression (shiftedAcousticTrial N) (A w) (shiftedAcousticTrialTangentialDeriv N J i x) = _
    rw [shifted_trial_deriv_compression (hA w hw' i) N x, add_sub_cancel_right]

/-- The ordered commutator with the compressed multiplier involves only
strictly shorter words on the field, with the ambient coefficient jets
compressed after differentiation. -/
theorem shifted_projected_word_commutator_eq
    {N m : ℕ} {J : ℝ} (A : List Letter → SectionL2 →L[ℝ] SectionL2)
    (hA : ∀ p : List Letter, p.length < m → ∀ i, HasShiftedCoefficientDeriv J i (A p) (A (i :: p)))
    (w : List Letter) (hw : w.length ≤ m) (x : shiftedAcousticTrial N) :
    let V := shiftedAcousticTrial N
    let D := shiftedAcousticTrialTangentialDeriv N J
    graphTangentialWord D w (compression V (A []) x) -
      compression V (A []) (graphTangentialWord D w x) =
      ((graphWordCoefficientSplits w).map fun p =>
        compression V (A p.1) (graphTangentialWord D p.2 x)).sum := by
  let D := shiftedAcousticTrialTangentialDeriv N J
  let V := shiftedAcousticTrial N
  change graphTangentialWord D w (compression V (A []) x) -
    compression V (A []) (graphTangentialWord D w x) = _
  rw [graph_tangential_word_commutator_eq D (fun i => operatorCommutator (D i))
    (fun B z => B z) (fun i B z => (sub_add_cancel (D i (B z)) (B (D i z))).symm)]
  congr 1
  exact List.map_congr_left fun p hp => by
    rw [compressed_coefficient_word_eq A hA p.1
      ((graphWordCoefficientSplits_lengths hp).1.trans hw)]

private theorem length_coefficient_splits_le {ι : Type*} (w : List ι) :
    (graphWordCoefficientSplits w).length ≤ 2 ^ w.length := by
  have hall (p : List ι) : (graphWordSplits p).length = 2 ^ p.length := by
    induction p with
    | nil => rfl
    | cons i p ih =>
      simp only [graphWordSplits, List.length_append, List.length_map, List.length_cons,
        ih, pow_succ, Nat.mul_two]
  induction w with
  | nil => exact Nat.zero_le _
  | cons i w ih =>
    simp only [graphWordCoefficientSplits, List.length_append, List.length_map, List.length_cons,
      hall, pow_succ, Nat.mul_two]
    exact Nat.add_le_add_left ih _

private theorem norm_mapped_list_sum_le {ι E : Type*} [NormedAddCommGroup E]
    (s : List ι) (x : ι → E) {K : ℝ} (h : ∀ i ∈ s, ‖x i‖ ≤ K) :
    ‖(s.map x).sum‖ ≤ (s.length : ℝ) * K := by
  induction s with
  | nil => simp
  | cons i s ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    exact (norm_add_le _ _).trans ((add_le_add (h i List.mem_cons_self)
      (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))).trans_eq (by ring))

/-- The mass commutator bound includes all ordered splits, counted with
their multiplicities. Its field bounds stop one word below the output. -/
theorem norm_shifted_projected_word_commutator_le
    {N m : ℕ} {J B R : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R)
    (A : List Letter → SectionL2 →L[ℝ] SectionL2)
    (hA : ∀ p : List Letter, p.length < m → ∀ i, HasShiftedCoefficientDeriv J i (A p) (A (i :: p)))
    (hbound : ∀ p : List Letter, p.length ≤ m → ‖A p‖ ≤ B)
    (w : List Letter) (hw : w.length ≤ m) (x : shiftedAcousticTrial N)
    (hx : ∀ p : List Letter, p.length < w.length →
      ‖graphTangentialWord (shiftedAcousticTrialTangentialDeriv N J) p x‖ ≤ R) :
    let V := shiftedAcousticTrial N
    let D := shiftedAcousticTrialTangentialDeriv N J
    ‖graphTangentialWord D w (compression V (A []) x) -
      compression V (A []) (graphTangentialWord D w x)‖ ≤ (2 : ℝ) ^ m * B * R := by
  dsimp only
  rw [shifted_projected_word_commutator_eq A hA w hw x]
  have hcount : ((graphWordCoefficientSplits w).length : ℝ) ≤ (2 : ℝ) ^ m := by
    apply le_trans (Nat.cast_le.mpr (length_coefficient_splits_le w))
    rw [Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) hw
  refine (norm_mapped_list_sum_le _ _ (K := B * R) ?_).trans
    ((mul_le_mul_of_nonneg_right hcount (mul_nonneg hB hR)).trans_eq (mul_assoc _ _ _).symm)
  intro p hp
  obtain ⟨hp₁, hp₂⟩ := graphWordCoefficientSplits_lengths hp
  exact ((compression (shiftedAcousticTrial N) (A p.1)).le_of_opNorm_le
    ((norm_graphGalerkinCompression_le _ _).trans (hbound p.1 (hp₁.trans hw))) _).trans
    (mul_le_mul_of_nonneg_left (hx p.2 hp₂) hB)

/-- The constants of the inverse induction with a fixed bound on the
coefficient commutator at the highest word order. -/
@[expose] noncomputable def shiftedProjectedMassWordConstant (c L : ℝ) : ℕ → ℝ
  | 0 => c⁻¹
  | k + 1 => shiftedProjectedMassWordConstant c L k +
      (1 + L * shiftedProjectedMassWordConstant c L k) / c

private theorem word_constant_nonnegative {c L : ℝ} (hc : 0 < c) (hL : 0 ≤ L) (k : ℕ) :
    0 ≤ shiftedProjectedMassWordConstant c L k := by
  induction k with
  | zero => exact inv_nonneg.mpr hc.le
  | succ k ih =>
    change 0 ≤ shiftedProjectedMassWordConstant c L k +
      (1 + L * shiftedProjectedMassWordConstant c L k) / c
    positivity

/-- A compressed mass solve controls each field word through order `m` by
the corresponding bound on all right-hand-side words. Neither the constant
nor the required mass jet bounds depend on the cutoff. -/
theorem norm_shifted_projected_mass_solve_word_le
    {N m : ℕ} {J c B R : ℝ} (hc : 0 < c) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (A : List Letter → SectionL2 →L[ℝ] SectionL2)
    (hA : ∀ p : List Letter, p.length < m → ∀ i, HasShiftedCoefficientDeriv J i (A p) (A (i :: p)))
    (hbound : ∀ p : List Letter, p.length ≤ m → ‖A p‖ ≤ B)
    (x f : shiftedAcousticTrial N)
    (hcoer : ∀ z : shiftedAcousticTrial N, c * ‖(z : SectionL2)‖ ^ 2 ≤ inner ℝ (z : SectionL2) (A [] z))
    (heq : compression (shiftedAcousticTrial N) (A []) x = f)
    (hf : ∀ w : List Letter, w.length ≤ m →
      ‖graphTangentialWord (shiftedAcousticTrialTangentialDeriv N J) w f‖ ≤ R) :
    ∀ w : List Letter, w.length ≤ m →
      ‖graphTangentialWord (shiftedAcousticTrialTangentialDeriv N J) w x‖ ≤
        shiftedProjectedMassWordConstant c ((2 : ℝ) ^ m * B) m * R := by
  let D := shiftedAcousticTrialTangentialDeriv N J
  let V := shiftedAcousticTrial N
  let L := (2 : ℝ) ^ m * B
  let C := shiftedProjectedMassWordConstant c L
  have hC := word_constant_nonnegative hc (show 0 ≤ L by dsimp [L]; positivity)
  have h (k : ℕ) (hk : k ≤ m) (w : List Letter) (hw : w.length ≤ k) :
      ‖graphTangentialWord D w x‖ ≤ C k * R := by
    induction k generalizing w with
    | zero =>
      have hw₀ : w = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hw)
      subst w
      have hf₀ : ‖f‖ ≤ R := by
        simpa only [graphTangentialWord, ContinuousLinearMap.id_apply] using hf [] (Nat.zero_le m)
      have h₀ := mul_norm_le_graphGalerkinCompression V (A []) hcoer x
      rw [heq] at h₀
      change ‖x‖ ≤ c⁻¹ * R
      rw [inv_mul_eq_div]
      exact (le_div_iff₀ hc).mpr ((mul_comm _ _).le.trans (h₀.trans hf₀))
    | succ k ih =>
      have hcomm := norm_shifted_projected_word_commutator_le hB
        (mul_nonneg (hC k) hR) A hA hbound w (hw.trans hk) x
        (fun p hp => ih ((Nat.le_succ k).trans hk) p (Nat.lt_succ_iff.mp (hp.trans_le hw)))
      change ‖graphTangentialWord D w (compression V (A []) x) -
        compression V (A []) (graphTangentialWord D w x)‖ ≤ L * (C k * R) at hcomm
      rw [heq] at hcomm
      have h₀ := mul_norm_le_graphGalerkinCompression V (A []) hcoer (graphTangentialWord D w x)
      have hnorm : c * ‖graphTangentialWord D w x‖ ≤ R + L * (C k * R) := calc
        _ ≤ ‖compression V (A []) (graphTangentialWord D w x)‖ := h₀
        _ = ‖graphTangentialWord D w f -
            (graphTangentialWord D w f - compression V (A []) (graphTangentialWord D w x))‖ := by
          rw [sub_sub_cancel]
        _ ≤ _ := (norm_sub_le _ _).trans (add_le_add (hf w (hw.trans hk)) hcomm)
      calc
        _ ≤ (R + L * (C k * R)) / c := (le_div_iff₀ hc).mpr ((mul_comm _ _).le.trans hnorm)
        _ = ((1 + L * C k) / c) * R := by ring
        _ ≤ C (k + 1) * R := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hC k)) hR
  exact h m le_rfl

/-- The Sobolev norm on a trial section sums the squared (L^2) norms
of the concrete torus and rotation words through the given order. -/
@[expose] noncomputable def shiftedProjectedWordNorm {N : ℕ} (J : ℝ) (m : ℕ)
    (x : shiftedAcousticTrial N) : ℝ :=
  Real.sqrt (∑ w ∈ graphWordsThrough Letter m,
    ‖graphTangentialWord (shiftedAcousticTrialTangentialDeriv N J) w x‖ ^ 2)

/-- Every individual word is bounded by the Sobolev norm at its order. -/
theorem norm_shifted_projected_word_le_word_norm
    {N m : ℕ} {J : ℝ} {w : List Letter} (hw : w.length ≤ m) (x : shiftedAcousticTrial N) :
    ‖graphTangentialWord (shiftedAcousticTrialTangentialDeriv N J) w x‖ ≤
      shiftedProjectedWordNorm J m x := by
  have h := Finset.single_le_sum
    (f := fun p => ‖graphTangentialWord (shiftedAcousticTrialTangentialDeriv N J) p x‖ ^ 2)
    (fun _ _ => sq_nonneg _) (mem_graphWordsThrough.mpr hw)
  simpa only [Real.sqrt_sq (norm_nonneg _), shiftedProjectedWordNorm] using Real.sqrt_le_sqrt h

/-- The inverse is bounded on each integer word Sobolev norm with a constant
depending only on the order, the coercivity margin and the mass jets. -/
theorem shifted_projected_word_norm_mass_solve_le
    {N m : ℕ} {J c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (A : List Letter → SectionL2 →L[ℝ] SectionL2)
    (hA : ∀ p : List Letter, p.length < m → ∀ i, HasShiftedCoefficientDeriv J i (A p) (A (i :: p)))
    (hbound : ∀ p : List Letter, p.length ≤ m → ‖A p‖ ≤ B)
    (x f : shiftedAcousticTrial N)
    (hcoer : ∀ z : shiftedAcousticTrial N, c * ‖(z : SectionL2)‖ ^ 2 ≤ inner ℝ (z : SectionL2) (A [] z))
    (heq : compression (shiftedAcousticTrial N) (A []) x = f) :
    shiftedProjectedWordNorm J m x ≤
      Real.sqrt (graphWordsThrough Letter m).card *
        (shiftedProjectedMassWordConstant c ((2 : ℝ) ^ m * B) m *
          shiftedProjectedWordNorm J m f) := by
  let R := shiftedProjectedWordNorm J m f
  let C := shiftedProjectedMassWordConstant c ((2 : ℝ) ^ m * B) m
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hC : 0 ≤ C := word_constant_nonnegative hc (by positivity) m
  have hw := norm_shifted_projected_mass_solve_word_le hc hB hR A hA hbound x f hcoer heq
    (fun _ h => norm_shifted_projected_word_le_word_norm h f)
  have hsum : (∑ w ∈ graphWordsThrough Letter m,
      ‖graphTangentialWord (shiftedAcousticTrialTangentialDeriv N J) w x‖ ^ 2) ≤
      (graphWordsThrough Letter m).card * (C * R) ^ 2 := calc
    _ ≤ ∑ _ ∈ graphWordsThrough Letter m, (C * R) ^ 2 := Finset.sum_le_sum fun w hw' =>
      pow_le_pow_left₀ (norm_nonneg _) (hw w (mem_graphWordsThrough.mp hw')) 2
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hroot := Real.sqrt_le_sqrt hsum
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (mul_nonneg hC hR)] at hroot
  exact hroot

/-- The actual compressed mass has a Sobolev-bounded inverse at every
cutoff once its pointwise quadratic margin and tangential jets are given. -/
theorem shifted_projected_mass_exists_sobolev_inverse
    (P : FiniteGraphOverlapCoefficients (OuterTorus × UnitSphere)) (t : ℝ)
    (m : ℕ) {J c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (hP : ∀ x z, c * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (finiteGraphOverlapMass P.mode P.ε (P.d t x) (P.A t x) (P.T t x) (P.M t x) *ᵥ z))
    (A : List Letter → SectionL2 →L[ℝ] SectionL2) (h₀ : A [] = P.mass t)
    (hA : ∀ p : List Letter, p.length < m → ∀ i, HasShiftedCoefficientDeriv J i (A p) (A (i :: p)))
    (hbound : ∀ p : List Letter, p.length ≤ m → ‖A p‖ ≤ B) :
    ∀ N : ℕ, let V := shiftedAcousticTrial N
      ∃ e : V ≃L[ℝ] V, (e : V →L[ℝ] V) = compression V (P.mass t) ∧
        ‖(e.symm : V →L[ℝ] V)‖ ≤ c⁻¹ ∧
        ∀ f : V, shiftedProjectedWordNorm J m (e.symm f) ≤
          Real.sqrt (graphWordsThrough Letter m).card *
            (shiftedProjectedMassWordConstant c ((2 : ℝ) ^ m * B) m *
              shiftedProjectedWordNorm J m f) := by
  intro N
  obtain ⟨e, he, hnorm⟩ := shifted_projected_mass_exists_inverse P t hc hP N
  refine ⟨e, he, hnorm, fun f => shifted_projected_word_norm_mass_solve_le hc hB A hA hbound
    (e.symm f) f ?_ ?_⟩
  · intro z
    rw [h₀]
    exact shifted_outer_interval_mass_coercive P t hP (z : SectionL2)
  · rw [h₀, ← he]
    exact e.apply_symm_apply f

/-- The physical clock-and-tangent block bounds give a Sobolev-bounded
inverse for the completed mass at every cutoff. The inverse has `L²`
operator norm at most `(min a (1 / 2))⁻¹`. -/
theorem shifted_projected_completed_mass_exists_sobolev_inverse
    (P : FiniteGraphOverlapCoefficients (OuterTorus × UnitSphere)) (t : ℝ)
    {d₀ a C_A C_B ρ : ℝ}
    (X : OuterTorus × UnitSphere → Matrix (Fin 2) (Fin 3) ℝ)
    (n : OuterTorus × UnitSphere → Fin 3 → ℝ)
    (M : OuterTorus × UnitSphere → Matrix (Fin 4) (Fin 4) ℝ)
    (g : OuterTorus × UnitSphere → Fin 2 → ℝ)
    (hε : 0 < P.ε) (hε₁ : P.ε ≤ 1) (hd₀ : 0 < d₀) (ha₀ : 0 < a)
    (hd : ∀ x, d₀ ≤ P.d t x) (ha : ∀ x, a ≤ P.A t x) (hA : ∀ x, |P.A t x| ≤ C_A)
    (hX : ∀ x, X x * (X x)ᵀ = 1) (hn : ∀ x, n x ⬝ᵥ n x = 1)
    (hXn : ∀ x, X x *ᵥ n x = 0)
    (hcomplete : ∀ x, P.M t x = finiteGraphComplete (n x) (M x))
    (hTn : ∀ x, finiteGraphKernel (n x) ⬝ᵥ P.T t x = 0)
    (hMn : ∀ x, M x *ᵥ finiteGraphKernel (n x) = 0)
    (hMnt : ∀ x, (M x)ᵀ *ᵥ finiteGraphKernel (n x) = 0)
    (hB : ∀ x i, |g x i| ≤ C_B * P.ε ^ 2)
    (hT : ∀ x (i : Fin 3),
      |(finiteGraphCompletedFrame (X x) (n x) *ᵥ P.T t x) i.castSucc -
        Fin.cases (P.d t x / P.ε) (fun j => -(P.d t x * g x j) / (2 * P.ε ^ 2)) i| ≤ ρ)
    (hM : ∀ x (i j : Fin 3),
      |(finiteGraphCompletedFrame (X x) (n x) * M x *
        (finiteGraphCompletedFrame (X x) (n x))ᵀ) i.castSucc j.castSucc -
        (if i = j ∧ i ≠ 0 then 1 else 0)| ≤ ρ)
    (hsmall : ρ / P.ε ^ 4 + 2 * ρ / d₀ + C_A * P.ε ^ 4 + C_B * P.ε ^ 3 / 2 ≤ 1 / 8)
    (m : ℕ) {J B : ℝ} (hB₀ : 0 ≤ B)
    (A : List Letter → SectionL2 →L[ℝ] SectionL2) (h₀ : A [] = P.mass t)
    (hder : ∀ p : List Letter, p.length < m → ∀ i, HasShiftedCoefficientDeriv J i (A p) (A (i :: p)))
    (hbound : ∀ p : List Letter, p.length ≤ m → ‖A p‖ ≤ B) :
    ∀ N : ℕ, let V := shiftedAcousticTrial N
      ∃ e : V ≃L[ℝ] V, (e : V →L[ℝ] V) = compression V (P.mass t) ∧
        ‖(e.symm : V →L[ℝ] V)‖ ≤ (min a (1 / 2))⁻¹ ∧
        ∀ f : V, shiftedProjectedWordNorm J m (e.symm f) ≤
          Real.sqrt (graphWordsThrough Letter m).card *
            (shiftedProjectedMassWordConstant (min a (1 / 2)) ((2 : ℝ) ^ m * B) m *
              shiftedProjectedWordNorm J m f) := by
  have hc : 0 < min a (1 / 2) := lt_min ha₀ (by norm_num)
  refine shifted_projected_mass_exists_sobolev_inverse P t m hc hB₀ ?_ A h₀ hder hbound
  intro x z
  rw [hcomplete x]
  exact finite_graph_completed_mass_quadratic_lower_of_kernel P.mode hε hε₁ hd₀
    (hd x) (ha x) (hA x) (X x) (n x) (hX x) (hn x) (hXn x) (g x) (P.T t x) (M x)
    (hTn x) (hMn x) (hMnt x) (hB x) (hT x) (hM x) hsmall z

private theorem norm_shifted_projected_product_word_le
    {N m : ℕ} {J B R : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R)
    (A : List Letter → SectionL2 →L[ℝ] SectionL2)
    (hA : ∀ p : List Letter, p.length < m → ∀ i, HasShiftedCoefficientDeriv J i (A p) (A (i :: p)))
    (hbound : ∀ p : List Letter, p.length ≤ m → ‖A p‖ ≤ B)
    (w : List Letter) (hw : w.length ≤ m) (x : shiftedAcousticTrial N)
    (hx : ∀ p : List Letter, p.length ≤ w.length →
      ‖graphTangentialWord (shiftedAcousticTrialTangentialDeriv N J) p x‖ ≤ R) :
    ‖graphTangentialWord (shiftedAcousticTrialTangentialDeriv N J) w
      (compression (shiftedAcousticTrial N) (A []) x)‖ ≤ (1 + (2 : ℝ) ^ m) * B * R := by
  let D := shiftedAcousticTrialTangentialDeriv N J
  let V := shiftedAcousticTrial N
  let z := graphTangentialWord D w (compression V (A []) x)
  let y := compression V (A []) (graphTangentialWord D w x)
  have hy : ‖y‖ ≤ B * R :=
    ((compression V (A [])).le_of_opNorm_le
      ((norm_graphGalerkinCompression_le V _).trans (hbound [] (Nat.zero_le _))) _).trans
      (mul_le_mul_of_nonneg_left (hx w le_rfl) hB)
  have hz : ‖z - y‖ ≤ (2 : ℝ) ^ m * B * R :=
    norm_shifted_projected_word_commutator_le hB hR A hA hbound w hw x (fun p hp => hx p hp.le)
  calc
    ‖z‖ = ‖z - y + y‖ := by rw [sub_add_cancel]
    _ ≤ (2 : ℝ) ^ m * B * R + B * R := (norm_add_le _ _).trans (add_le_add hz hy)
    _ = _ := by ring

/-- The normal derivative in the continuation equation costs one additional
tangential word of the state. The estimate uses the four actual fluxes and
the projected source and is uniform over the cutoffs. -/
theorem norm_shifted_projected_normal_word_le
    (P : FiniteGraphOverlapCoefficients (OuterTorus × UnitSphere)) (t : ℝ)
    {N m : ℕ} {J c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (A Q : List Letter → SectionL2 →L[ℝ] SectionL2)
    (S : Fin 4 → List Letter → SectionL2 →L[ℝ] SectionL2)
    (h₀ : A [] = P.mass t) (hS : ∀ j, S j [] = P.flux j t)
    (hder : ∀ p : List Letter, p.length < m → ∀ i,
      HasShiftedCoefficientDeriv J i (A p) (A (i :: p)) ∧
      HasShiftedCoefficientDeriv J i (Q p) (Q (i :: p)) ∧
      ∀ j, HasShiftedCoefficientDeriv J i (S j p) (S j (i :: p)))
    (hb : ∀ p : List Letter, p.length ≤ m →
      ‖A p‖ ≤ B ∧ ‖Q p‖ ≤ B ∧ ∀ j, ‖S j p‖ ≤ B)
    (u v : shiftedAcousticTrial N) (f : SectionL2)
    (hcoer : ∀ z : SectionL2, c * ‖z‖ ^ 2 ≤ inner ℝ z (P.mass t z))
    (he : (shiftedAcousticTrial N).orthogonalProjectionOnto
        (P.mass t v + ∑ j, P.flux j t
          (shiftedAcousticTrialTangentialDeriv N J (shiftedAcousticFluxDirection j) u)) =
      (shiftedAcousticTrial N).orthogonalProjectionOnto (Q [] u + f)) :
    ∀ w : List Letter, w.length ≤ m →
      ‖graphTangentialWord (shiftedAcousticTrialTangentialDeriv N J) w v‖ ≤
        shiftedProjectedMassWordConstant c ((2 : ℝ) ^ m * B) m *
          (5 * ((1 + (2 : ℝ) ^ m) * B * shiftedProjectedWordNorm J (m + 1) u) +
            shiftedProjectedWordNorm J m ((shiftedAcousticTrial N).orthogonalProjectionOnto f)) := by
  let V := shiftedAcousticTrial N
  let D := shiftedAcousticTrialTangentialDeriv N J
  let fV := V.orthogonalProjectionOnto f
  let F := compression V (Q []) u + fV -
    ∑ j, compression V (S j []) (D (shiftedAcousticFluxDirection j) u)
  let R := shiftedProjectedWordNorm J (m + 1) u
  let K := (1 + (2 : ℝ) ^ m) * B * R
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hF : compression V (A []) v = F := by
    apply eq_sub_of_add_eq
    simpa only [F, fV, h₀, hS, graphGalerkinCompression, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, map_add, map_sum] using he
  have hpos : 0 ≤ 5 * K + shiftedProjectedWordNorm J m fV := by
    have := Real.sqrt_nonneg (∑ w ∈ graphWordsThrough Letter m, ‖graphTangentialWord D w fV‖ ^ 2)
    change 0 ≤ shiftedProjectedWordNorm J m fV at this
    dsimp only [K]
    positivity
  apply norm_shifted_projected_mass_solve_word_le hc hB hpos A
    (fun p hp i => (hder p hp i).1) (fun p hp => (hb p hp).1) v F
    (fun z => by rw [h₀]; exact hcoer z) hF
  intro w hw
  have hq : ‖graphTangentialWord D w (compression V (Q []) u)‖ ≤ K :=
    norm_shifted_projected_product_word_le hB hR Q (fun p hp i => (hder p hp i).2.1)
      (fun p hp => (hb p hp).2.1) w hw u (fun p hp =>
        norm_shifted_projected_word_le_word_norm (hp.trans (hw.trans (Nat.le_succ _))) u)
  have hs (j : Fin 4) :
      ‖graphTangentialWord D w (compression V (S j []) (D (shiftedAcousticFluxDirection j) u))‖ ≤ K := by
    apply norm_shifted_projected_product_word_le hB hR (S j)
      (fun p hp i => (hder p hp i).2.2 j) (fun p hp => (hb p hp).2.2 j) w hw
    intro p hp
    have hj := norm_shifted_projected_word_le_word_norm (J := J) (m := m + 1)
      (w := p ++ [shiftedAcousticFluxDirection j]) (by simp only [List.length_append, List.length_singleton]; omega) u
    simpa only [graph_tangentialWord_append_apply, graphTangentialWord, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply] using hj
  dsimp only [F]
  rw [map_sub, map_add, map_sum]
  have hsum : ‖∑ j, graphTangentialWord D w
      (compression V (S j []) (D (shiftedAcousticFluxDirection j) u))‖ ≤ 4 * K := calc
    _ ≤ ∑ j, ‖graphTangentialWord D w
        (compression V (S j []) (D (shiftedAcousticFluxDirection j) u))‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin 4, K := Finset.sum_le_sum fun j _ => hs j
    _ = _ := by simp
  exact ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add hq (norm_shifted_projected_word_le_word_norm hw fV))) hsum)).trans_eq (by ring)

/-- In the differentiated energy, the explicit mass derivative and the
commutator against the normal derivative enter with the indicated signs.
The other terms are the flux divergence and the commuted spatial and source
terms of the same projected continuation equation. -/
theorem hasDerivWithinAt_shifted_projected_commuted_energy
    (P : FiniteGraphOverlapCoefficients (OuterTorus × UnitSphere))
    {N : ℕ} {J t : ℝ} {s : Set ℝ} {A' Q : SectionL2 →L[ℝ] SectionL2}
    {u : ℝ → shiftedAcousticTrial N} {v : shiftedAcousticTrial N} {f : SectionL2}
    (C : Fin 4 → SectionL2 →L[ℝ] SectionL2)
    (hA : HasDerivWithinAt (P.mass (ν := outerTransverseMeasure)) A' s t)
    (hu : HasDerivWithinAt u v s t)
    (hm : ∀ x, (P.M t x).IsSymm)
    (hC : ∀ j, HasShiftedCoefficientDeriv J (shiftedAcousticFluxDirection j) (P.flux j t) (C j))
    (he : (shiftedAcousticTrial N).orthogonalProjectionOnto
        (P.mass t v + ∑ j, P.flux j t
          (shiftedAcousticTrialTangentialDeriv N J (shiftedAcousticFluxDirection j) (u t))) =
      (shiftedAcousticTrial N).orthogonalProjectionOnto (Q (u t) + f))
    (w : List Letter) :
    let V := shiftedAcousticTrial N
    let D := shiftedAcousticTrialTangentialDeriv N J
    let W := graphTangentialWord D w
    let z := W (u t)
    let flux (x : V) := ∑ j, compression V (P.flux j t) (D (shiftedAcousticFluxDirection j) x)
    let massComm := W (compression V (P.mass t) v) - compression V (P.mass t) (W v)
    let remainder := W (V.orthogonalProjectionOnto (Q (u t) + f) - flux (u t)) + flux z
    HasDerivWithinAt (fun r => inner ℝ (W (u r) : SectionL2) (P.mass r (W (u r))))
      ((inner ℝ (z : SectionL2) (A' z) - 2 * inner ℝ z massComm) +
        (∑ j, inner ℝ (z : SectionL2) (C j z)) + 2 * inner ℝ z remainder) s t := by
  dsimp only
  let V := shiftedAcousticTrial N
  let D := shiftedAcousticTrialTangentialDeriv N J
  let W := graphTangentialWord D w
  let z := W (u t)
  let flux (x : V) := ∑ j, compression V (P.flux j t) (D (shiftedAcousticFluxDirection j) x)
  let massComm := W (compression V (P.mass t) v) - compression V (P.mass t) (W v)
  let remainder := W (V.orthogonalProjectionOnto (Q (u t) + f) - flux (u t)) + flux z
  have heq : compression V (P.mass t) v + flux (u t) =
      V.orthogonalProjectionOnto (Q (u t) + f) := by
    simpa only [flux, graphGalerkinCompression, ContinuousLinearMap.comp_apply,
      Submodule.subtypeL_apply, map_add, map_sum] using he
  have hcomm : compression V (P.mass t) (W v) + flux z = remainder - massComm := by
    dsimp only [remainder, massComm]
    rw [← heq, add_sub_cancel_right]
    abel
  have hsym := P.symmetric (ν := outerTransverseMeasure) t hm
  have hid := hasDerivWithinAt_graph_projected_word_energy V hA
    (W.hasFDerivAt.comp_hasDerivWithinAt t hu) hsym.1 hsym.2
    (fun j => inner_shiftedAcousticTrialTangentialDeriv_eq_neg N J (shiftedAcousticFluxDirection j))
    (fun j x => (shifted_trial_deriv_compression (hC j) N x).trans (add_comm _ _)) hcomm
  have hr : inner ℝ (z : SectionL2) (A' z) + (∑ j, inner ℝ (z : SectionL2) (C j z)) +
        2 * inner ℝ z (remainder - massComm) =
      (inner ℝ (z : SectionL2) (A' z) - 2 * inner ℝ z massComm) +
        (∑ j, inner ℝ (z : SectionL2) (C j z)) + 2 * inner ℝ z remainder := by
    rw [inner_sub_right]
    ring
  rw [← hr]
  exact hid.1

/-- Both mass terms in the differentiated energy are bounded by the
Sobolev norm of the state and the projected source. The commutator uses
normal words through order `m` at energy order `m + 1`. -/
theorem abs_shifted_projected_mass_time_terms_le
    (P : FiniteGraphOverlapCoefficients (OuterTorus × UnitSphere)) (t : ℝ)
    {N m : ℕ} {J c B : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (A Q : List Letter → SectionL2 →L[ℝ] SectionL2)
    (S : Fin 4 → List Letter → SectionL2 →L[ℝ] SectionL2)
    (h₀ : A [] = P.mass t) (hS : ∀ j, S j [] = P.flux j t)
    (hAd : ∀ p : List Letter, p.length < m + 1 → ∀ i,
      HasShiftedCoefficientDeriv J i (A p) (A (i :: p)))
    (hSd : ∀ p : List Letter, p.length < m → ∀ i,
      HasShiftedCoefficientDeriv J i (Q p) (Q (i :: p)) ∧
      ∀ j, HasShiftedCoefficientDeriv J i (S j p) (S j (i :: p)))
    (hAb : ∀ p : List Letter, p.length ≤ m + 1 → ‖A p‖ ≤ B)
    (hSb : ∀ p : List Letter, p.length ≤ m → ‖Q p‖ ≤ B ∧ ∀ j, ‖S j p‖ ≤ B)
    (A' : SectionL2 →L[ℝ] SectionL2) (u v : shiftedAcousticTrial N) (f : SectionL2)
    (hcoer : ∀ z : SectionL2, c * ‖z‖ ^ 2 ≤ inner ℝ z (P.mass t z))
    (he : (shiftedAcousticTrial N).orthogonalProjectionOnto
        (P.mass t v + ∑ j, P.flux j t
          (shiftedAcousticTrialTangentialDeriv N J (shiftedAcousticFluxDirection j) u)) =
      (shiftedAcousticTrial N).orthogonalProjectionOnto (Q [] u + f))
    (w : List Letter) (hw : w.length ≤ m + 1) :
    let V := shiftedAcousticTrial N
    let D := shiftedAcousticTrialTangentialDeriv N J
    let W := graphTangentialWord D w
    let z := W u
    let massComm := W (compression V (P.mass t) v) - compression V (P.mass t) (W v)
    let U := shiftedProjectedWordNorm J (m + 1) u
    let F := shiftedProjectedWordNorm J m (V.orthogonalProjectionOnto f)
    let C := shiftedProjectedMassWordConstant c ((2 : ℝ) ^ m * B) m
    |inner ℝ (z : SectionL2) (A' z) - 2 * inner ℝ z massComm| ≤
      ‖A'‖ * ‖z‖ ^ 2 + 2 * ‖z‖ *
        ((2 : ℝ) ^ (m + 1) * B * (C * (5 * ((1 + (2 : ℝ) ^ m) * B * U) + F))) := by
  let V := shiftedAcousticTrial N
  let D := shiftedAcousticTrialTangentialDeriv N J
  let W := graphTangentialWord D w
  let z := W u
  let massComm := W (compression V (P.mass t) v) - compression V (P.mass t) (W v)
  let U := shiftedProjectedWordNorm J (m + 1) u
  let F := shiftedProjectedWordNorm J m (V.orthogonalProjectionOnto f)
  let C := shiftedProjectedMassWordConstant c ((2 : ℝ) ^ m * B) m
  let R := C * (5 * ((1 + (2 : ℝ) ^ m) * B * U) + F)
  change |inner ℝ (z : SectionL2) (A' z) - 2 * inner ℝ z massComm| ≤
    ‖A'‖ * ‖z‖ ^ 2 + 2 * ‖z‖ * ((2 : ℝ) ^ (m + 1) * B * R)
  have hv := norm_shifted_projected_normal_word_le P t hc hB A Q S h₀ hS
    (m := m) (fun p hp i => ⟨hAd p (hp.trans (Nat.lt_succ_self m)) i, hSd p hp i⟩)
    (fun p hp => ⟨hAb p (hp.trans (Nat.le_succ m)), hSb p hp⟩) u v f hcoer he
  have hR : 0 ≤ R := (norm_nonneg _).trans (hv [] (Nat.zero_le m))
  have hcomm := norm_shifted_projected_word_commutator_le hB hR A hAd hAb w hw v
    (fun p hp => hv p (Nat.lt_succ_iff.mp (hp.trans_le hw)))
  rw [h₀] at hcomm
  have ht : |inner ℝ (z : SectionL2) (A' z)| ≤ ‖A'‖ * ‖z‖ ^ 2 :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (A'.le_opNorm _)
      (norm_nonneg (z : SectionL2))).trans_eq (by change ‖z‖ * (‖A'‖ * ‖z‖) = _; ring))
  have hm : |2 * inner ℝ z massComm| ≤ 2 * ‖z‖ * ((2 : ℝ) ^ (m + 1) * B * R) := by
    rw [abs_mul, abs_of_nonneg (zero_le_two : (0 : ℝ) ≤ 2), mul_assoc]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left hcomm (norm_nonneg z))) zero_le_two
  have habs := abs_add_le (inner ℝ (z : SectionL2) (A' z)) (-(2 * inner ℝ z massComm))
  rw [← sub_eq_add_neg, abs_neg] at habs
  exact habs.trans (add_le_add ht hm)

end NLW
