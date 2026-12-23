module

public import NLW.Acoustic.FiniteNonlinearGalerkin
public import NLW.Acoustic.ShiftedProjectedMassInversion
import all NLW.Acoustic.FiniteNonlinearGalerkin
import all NLW.Acoustic.ShiftedOuterSystemRealization
import all NLW.Acoustic.ShiftedTorusContinuation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Mixed-norm tame estimates for finite acoustic trial words -/

public section

namespace NLW

open Filter MeasureTheory
open scoped ENNReal

local notation "X" => OuterTorus × UnitSphere
local notation "H" => L2Array (Fin 6) outerTransverseMeasure
local notation "V" => shiftedAcousticTrial
local notation "D" => shiftedAcousticTrialTangentialDeriv
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "MatrixField" => C(X, Fin 6 → Fin 6 → ℝ)
local notation "P" => continuousMatrixMultiplier (ν := outerTransverseMeasure)
local notation "W" => graphTangentialWord
local notation "sectionμ" => outerTransverseMeasure

/-- The scalar section L² class of an entry of a continuous matrix coefficient. -/
@[expose] noncomputable def shiftedCoefficientEntryL2 (A : MatrixField) (i j : Fin 6) :
    Lp ℝ 2 sectionμ :=
  ContinuousMap.toLp 2 sectionμ ℝ
    ⟨fun x => A x i j, (continuous_apply j).comp ((continuous_apply i).comp A.continuous)⟩

/-- The L² entry agrees almost everywhere with the original continuous entry. -/
theorem shiftedCoefficientEntryL2_ae (A : MatrixField) (i j : Fin 6) :
    ∀ᵐ x ∂sectionμ, shiftedCoefficientEntryL2 A i j x = A x i j :=
  ContinuousMap.coeFn_toLp _ _

private theorem shiftedTrialArrayLift_ae {N : ℕ} (u : V N) (j : Fin 6) :
    ∀ᵐ x ∂sectionμ, (u : H) j x = shiftedAcousticTrialArrayLift N u x j := by
  rw [← shiftedAcousticArrayToL2_trial N u]
  exact ContinuousMap.coeFn_toLp _ _

private theorem norm_scalar_section_le_of_ae {f g : Lp ℝ 2 sectionμ} {B : ℝ}
    (hB : 0 ≤ B) (h : ∀ᵐ x ∂sectionμ, ‖f x‖ ≤ B * ‖g x‖) :
    ‖f‖ ≤ B * ‖g‖ := by
  have he := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Lp.aestronglyMeasurable f) h 2
  simpa only [Lp.norm_def, ENNReal.toReal_mul, ENNReal.toReal_ofReal hB] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top g)) he

/-- A high coefficient word can be paired entrywise in L² with a trial
vector in the uniform norm of its continuous lift. -/
theorem norm_shifted_trial_compression_le_entry_l2 {N : ℕ} (A : MatrixField) (u : V N)
    {B : ℝ} (hB : 0 ≤ B) (hA : ∀ i j, ‖shiftedCoefficientEntryL2 A i j‖ ≤ B) :
    ‖graphGalerkinCompression (V N) (P A) u‖ ≤
      36 * B * ‖shiftedAcousticTrialArrayLift N u‖ := by
  let a (i j : Fin 6) : Lp ℝ 2 sectionμ := shiftedCoefficientEntryL2 A i j
  let U := shiftedAcousticTrialArrayLift N u
  let b (i j : Fin 6) : C(X, ℝ) :=
    ⟨fun x => A x i j * U x j,
      ((continuous_apply j).comp ((continuous_apply i).comp A.continuous)).mul
        ((continuous_apply j).comp U.continuous)⟩
  let l (i j : Fin 6) := ContinuousMap.toLp 2 sectionμ ℝ (b i j)
  have hl (i j : Fin 6) : ‖l i j‖ ≤ B * ‖U‖ := by
    refine (norm_scalar_section_le_of_ae (f := l i j) (g := a i j) (norm_nonneg U) ?_).trans
      ((mul_le_mul_of_nonneg_left (hA i j) (norm_nonneg U)).trans_eq (mul_comm _ _))
    filter_upwards [ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) sectionμ (b i j),
      shiftedCoefficientEntryL2_ae A i j] with x hb ha
    change l i j x = A x i j * U x j at hb
    change a i j x = A x i j at ha
    rw [hb, ha, norm_mul, mul_comm ‖A x i j‖]
    exact mul_le_mul_of_nonneg_right
      ((norm_le_pi_norm (U x) j).trans (U.norm_coe_le_norm x)) (norm_nonneg _)
  have hr (i : Fin 6) : (P A (u : H)) i = ∑ j, l i j := by
    apply Lp.ext
    filter_upwards [continuous_matrix_multiplier_ae A (u : H),
      eventually_all.mpr (shiftedTrialArrayLift_ae u),
      eventually_all.mpr (fun j => ContinuousMap.coeFn_toLp (𝕜 := ℝ) (p := 2) sectionμ (b i j)),
      Lp.coeFn_fun_finsetSum Finset.univ (l i)] with x hmul hu hb hsum
    rw [hmul i, hsum]
    exact Finset.sum_congr rfl (fun j _ => by rw [hu j]; exact (hb j).symm)
  have hrow (i : Fin 6) : ‖(P A (u : H)) i‖ ≤ 6 * (B * ‖U‖) := by
    rw [hr]
    calc
      _ ≤ ∑ j, ‖l i j‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin 6, B * ‖U‖ := Finset.sum_le_sum fun j _ => hl i j
      _ = _ := by simp
  change ‖(V N).orthogonalProjectionOnto (P A (u : H))‖ ≤ _
  refine ((V N).norm_orthogonalProjectionOnto_apply_le _).trans ?_
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [PiLp.norm_sq_eq_of_L2]
  calc
    _ ≤ ∑ _ : Fin 6, (6 * (B * ‖U‖)) ^ 2 :=
      Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hrow i) 2
    _ = 6 * (6 * (B * ‖U‖)) ^ 2 := by simp
    _ ≤ _ := by
      change 6 * (6 * (B * ‖U‖)) ^ 2 ≤ (36 * B * ‖U‖) ^ 2
      nlinarith only [sq_nonneg (B * ‖U‖)]

/-- A low coefficient word uses the uniform matrix norm and the L² trial norm. -/
theorem norm_shifted_trial_compression_le_sup {N : ℕ} (A : MatrixField) (u : V N) :
    ‖graphGalerkinCompression (V N) (P A) u‖ ≤ 6 * ‖A‖ * ‖u‖ := by
  apply (graphGalerkinCompression (V N) (P A)).le_of_opNorm_le
  apply (norm_graphGalerkinCompression_le _ _).trans
  change ‖continuousMatrixAction (ν := sectionμ) A‖ ≤ _
  unfold continuousMatrixAction
  simpa only [Fintype.card_fin, Nat.cast_ofNat, coe_nnNorm] using
    norm_l2MatrixMultiplier_le (μ := sectionμ)
      (a := fun x => Matrix.of (A x))
      (fun i j => ((continuous_apply j).comp ((continuous_apply i).comp A.continuous)).measurable)
      (B := ‖A‖₊) (continuous_matrix_entry_bound A)

private theorem norm_list_map_sum_le_length {E ι : Type*} [NormedAddCommGroup E]
    (s : List ι) (f : ι → E) {K : ℝ} (h : ∀ i ∈ s, ‖f i‖ ≤ K) :
    ‖(s.map f).sum‖ ≤ (s.length : ℝ) * K := by
  induction s with
  | nil => simp
  | cons i s ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    exact (norm_add_le _ _).trans ((add_le_add (h i List.mem_cons_self)
      (ih fun j hj => h j (List.mem_cons_of_mem _ hj))).trans_eq (by ring))

private theorem length_splits (w : List Letter) :
    (graphWordSplits w).length = 2 ^ w.length := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [graphWordSplits, List.length_append, List.length_map, List.length_cons,
      ih, pow_succ, Nat.mul_two]

private theorem length_coefficient_splits (w : List Letter) :
    (graphWordCoefficientSplits w).length ≤ 2 ^ w.length := by
  induction w with
  | nil => simp [graphWordCoefficientSplits]
  | cons i w ih =>
    simp only [graphWordCoefficientSplits, List.length_append, List.length_map,
      List.length_cons, length_splits, pow_succ, Nat.mul_two]
    exact Nat.add_le_add_left ih _

private theorem mem_splits_of_mem_coefficient_splits {w : List Letter} {p : List Letter × List Letter}
    (hp : p ∈ graphWordCoefficientSplits w) : p ∈ graphWordSplits w := by
  induction w generalizing p with
  | nil => simp [graphWordCoefficientSplits] at hp
  | cons i w ih =>
    simp only [graphWordCoefficientSplits, graphWordSplits, List.mem_append, List.mem_map] at hp ⊢
    rcases hp with hp | ⟨q, hq, rfl⟩
    · exact Or.inl hp
    · exact Or.inr ⟨q, ih hq, rfl⟩

/-- The mixed coefficient and field norm bound for one split, with four
spare field derivatives on the factor estimated in the uniform norm. -/
theorem norm_shifted_trial_tame_product_le {N m n d : ℕ} {J L B C : ℝ}
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (A : List Letter → MatrixField) (x : V N) (p q : List Letter)
    (hlo : p.length ≤ m / 2 → ‖A p‖ ≤ L)
    (hhi : m / 2 < p.length → ∀ i j, ‖shiftedCoefficientEntryL2 (A p) i j‖ ≤ B)
    (hSob : q.length + 4 ≤ d →
      ‖shiftedAcousticTrialArrayLift N (W (D N J) q x)‖ ≤ C * shiftedProjectedWordNorm J d x)
    (hqn : q.length ≤ n) (hqd : m / 2 < p.length → q.length + 4 ≤ d) :
    ‖graphGalerkinCompression (V N) (P (A p)) (W (D N J) q x)‖ ≤
      6 * L * shiftedProjectedWordNorm J n x + 36 * B * C * shiftedProjectedWordNorm J d x := by
  have hn : 0 ≤ shiftedProjectedWordNorm J n x := Real.sqrt_nonneg _
  have hd : 0 ≤ shiftedProjectedWordNorm J d x := Real.sqrt_nonneg _
  by_cases hp : p.length ≤ m / 2
  · refine (norm_shifted_trial_compression_le_sup _ _).trans ?_
    calc
      _ ≤ 6 * L * shiftedProjectedWordNorm J n x := by
        gcongr
        · exact hlo hp
        · exact norm_shifted_projected_word_le_word_norm hqn x
      _ ≤ _ := le_add_of_nonneg_right (by positivity)
  · have hp' := Nat.lt_of_not_ge hp
    refine (norm_shifted_trial_compression_le_entry_l2 _ _ hB (hhi hp')).trans ?_
    calc
      _ ≤ 36 * B * (C * shiftedProjectedWordNorm J d x) :=
        mul_le_mul_of_nonneg_left (hSob (hqd hp')) (by positivity)
      _ = 36 * B * C * shiftedProjectedWordNorm J d x := by ring
      _ ≤ _ := le_add_of_nonneg_left (by positivity)

/-- The compressed mass commutator at order `k` uses the velocity through
`k - 1`. Its high coefficient branch uses at most `m / 2 + 4` velocity
derivatives, and always stays below the current induction order. -/
theorem norm_shifted_projected_mass_commutator_tame_le
    {N m k : ℕ} {J L B C : ℝ} (hm : 10 ≤ m) (hk : k ≤ m)
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (A : List Letter → MatrixField)
    (hA : ∀ p : List Letter, p.length < m → ∀ i,
      HasShiftedCoefficientDeriv J i (P (A p)) (P (A (i :: p))))
    (hlo : ∀ p : List Letter, p.length ≤ m / 2 → ‖A p‖ ≤ L)
    (hhi : ∀ p : List Letter, m / 2 < p.length → p.length ≤ m →
      ∀ i j, ‖shiftedCoefficientEntryL2 (A p) i j‖ ≤ B)
    (x : V N)
    (hSob : ∀ q : List Letter, q.length + 4 ≤ min (k - 1) (m / 2 + 4) →
      ‖shiftedAcousticTrialArrayLift N (W (D N J) q x)‖ ≤
        C * shiftedProjectedWordNorm J (min (k - 1) (m / 2 + 4)) x)
    (w : List Letter) (hw : w.length ≤ k) :
    ‖W (D N J) w (graphGalerkinCompression (V N) (P (A [])) x) -
        graphGalerkinCompression (V N) (P (A [])) (W (D N J) w x)‖ ≤
      (2 : ℝ) ^ k * (6 * L * shiftedProjectedWordNorm J (k - 1) x +
        36 * B * C * shiftedProjectedWordNorm J (min (k - 1) (m / 2 + 4)) x) := by
  rw [shifted_projected_word_commutator_eq (fun p => P (A p)) hA w (hw.trans hk) x]
  have hcount : ((graphWordCoefficientSplits w).length : ℝ) ≤ (2 : ℝ) ^ k := by
    have hn := (length_coefficient_splits w).trans (Nat.pow_le_pow_right (by decide) hw)
    exact_mod_cast hn
  refine (norm_list_map_sum_le_length _ _ ?_).trans (mul_le_mul_of_nonneg_right hcount ?_)
  · intro p hp
    have hlen := graphWordSplits_length (mem_splits_of_mem_coefficient_splits hp)
    obtain ⟨hp₁, hp₂⟩ := graphWordCoefficientSplits_lengths hp
    refine norm_shifted_trial_tame_product_le (m := m) hL hB hC A x p.1 p.2
      (hlo p.1) (fun h => hhi p.1 h (hp₁.trans (hw.trans hk))) (hSob p.2) (by omega) ?_
    intro hp'
    exact le_min (by omega) (by omega)
  · unfold shiftedProjectedWordNorm
    positivity

local notation "T" => (fun n => graphGalerkinCompression (V n))

local notation "β" => (fun r => shiftedAcousticTangentialBracket (shiftedAcousticRotationBracket r))

private noncomputable def trialOperatorDerivation {N : ℕ} (J : ℝ) (i : Letter) :
    (V N →L[ℝ] V N) →ₗ[ℝ] (V N →L[ℝ] V N) where
  toFun A := (D N J i).comp A - A.comp (D N J i)
  map_add' A B := by
    ext x : 1
    change D N J i (A x + B x) - (A (D N J i x) + B (D N J i x)) =
      (D N J i (A x) - A (D N J i x)) + (D N J i (B x) - B (D N J i x))
    rw [map_add]
    abel
  map_smul' c A := by
    ext x : 1
    change D N J i (c • A x) - c • A (D N J i x) =
      c • (D N J i (A x) - A (D N J i x))
    rw [map_smul, smul_sub]

private theorem trial_operator_derivation_compression {N : ℕ} {J : ℝ} {i : Letter}
    {A A' : H →L[ℝ] H} (hA : HasShiftedCoefficientDeriv J i A A') :
    trialOperatorDerivation (N := N) J i (T N A) = T N A' := by
  ext x : 1
  change D N J i (T N A x) - T N A (D N J i x) = T N A' x
  rw [shifted_trial_deriv_compression hA N x, add_sub_cancel_right]

/-- Realize the algebraic word-split identity by compressed matrix jets.
The flux jet recursion includes the bracket correction of the concrete
shifted generators. -/
theorem shifted_trial_commuted_forcing_eq_matrix_splits
    {N m : ℕ} {J : ℝ} (A Q : List Letter → MatrixField)
    (S : List Letter → Letter → MatrixField) (u v f : V N)
    (hjets : ∀ p : List Letter, p.length < m → ∀ i,
      HasShiftedCoefficientDeriv J i (P (A p)) (P (A (i :: p))) ∧
      HasShiftedCoefficientDeriv J i (P (Q p)) (P (Q (i :: p))) ∧
      ∀ k, HasShiftedCoefficientDeriv J i (P (S p k))
        (P (S (i :: p) k) - ∑ j, β J i j k • P (S p j)))
    (heq : T N (P (A [])) v + (∑ j, T N (P (S [] j)) (D N J j u)) =
      T N (P (Q [])) u + f)
    (w : List Letter) (hw : w.length ≤ m) :
    graphCommutedForcing (D N J) (T N (P (A []))) (fun j => T N (P (S [] j)))
      u v (T N (P (Q [])) u + f) w =
      W (D N J) w f +
        ((graphWordSplits w).map fun p => T N (P (Q p.1)) (W (D N J) p.2 u)).sum -
        ((graphWordCoefficientSplits w).map fun p => T N (P (A p.1)) (W (D N J) p.2 v)).sum -
        ((graphWordCoefficientSplits w).map fun p =>
          ∑ j, T N (P (S p.1 j)) (W (D N J) (j :: p.2) u)).sum := by
  let δ := trialOperatorDerivation (N := N) J
  let M : (V N →L[ℝ] V N) →ₗ[ℝ] (V N →L[ℝ] V N) := LinearMap.id
  have hjet (F : List Letter → MatrixField)
      (hF : ∀ p : List Letter, p.length < m → ∀ i,
        HasShiftedCoefficientDeriv J i (P (F p)) (P (F (i :: p))))
      (p : List Letter) (hp : p.length ≤ m) :
      graphCoefficientWord δ p (T N (P (F []))) = T N (P (F p)) := by
    induction p with
    | nil => rfl
    | cons i p ih =>
      have hp' : p.length < m := Nat.lt_of_succ_le hp
      rw [graphCoefficientWord, LinearMap.comp_apply, ih hp'.le]
      exact trial_operator_derivation_compression (hF p hp' i)
  have hflux (p : List Letter) (hp : p.length ≤ m) :
      graphCoefficientWord (graphFluxDerivation δ (β J)) p (fun j => T N (P (S [] j))) =
        fun j => T N (P (S p j)) := by
    induction p with
    | nil => rfl
    | cons i p ih =>
      have hp' : p.length < m := Nat.lt_of_succ_le hp
      rw [graphCoefficientWord, LinearMap.comp_apply, ih hp'.le]
      funext k
      have hδ := trial_operator_derivation_compression (N := N) ((hjets p hp' i).2.2 k)
      change δ i (T N (P (S p k))) =
        graphGalerkinCompressionLinear (V N) (P (S (i :: p) k) -
          ∑ j, β J i j k • P (S p j)) at hδ
      rw [map_sub, map_sum] at hδ
      simp only [map_smul] at hδ
      simp [graphFluxDerivation, LinearMap.sum_apply, hδ, graphGalerkinCompressionLinear]
  have hexp := graph_commuted_forcing_eq_word_coefficient_splits
    (D N J) δ M (β J) (fun i b z => (sub_add_cancel (D N J i (b z)) (b (D N J i z))).symm)
    (shiftedAcousticTrialTangentialDeriv_bracket N J)
    (T N (P (A []))) (T N (P (Q []))) (fun j => T N (P (S [] j))) u v f heq w
  simp only [M, LinearMap.id_apply] at hexp
  rw [hexp]
  have hQ (p : List Letter × List Letter) (hp : p ∈ graphWordSplits w) :=
    hjet Q (fun q h i => (hjets q h i).2.1) p.1 (by have := graphWordSplits_length hp; omega)
  have hA (p : List Letter × List Letter) (hp : p ∈ graphWordCoefficientSplits w) :=
    hjet A (fun q h i => (hjets q h i).1) p.1 ((graphWordCoefficientSplits_lengths hp).1.trans hw)
  have hS (p : List Letter × List Letter) (hp : p ∈ graphWordCoefficientSplits w) :=
    hflux p.1 ((graphWordCoefficientSplits_lengths hp).1.trans hw)
  apply congrArg₂ (· - ·)
  · apply congrArg₂ (· - ·)
    · apply congrArg (fun z => W (D N J) w f + z)
      apply congrArg List.sum
      exact List.map_congr_left fun p hp => by rw [hQ p hp]
    · apply congrArg List.sum
      exact List.map_congr_left fun p hp => by rw [hA p hp]
  · apply congrArg List.sum
    exact List.map_congr_left fun p hp => by
      rw [hS p hp]
      rfl

/-- Tame bound for each commuted shifted trial forcing and its sum through
order `m`. Coefficients through `m / 2` use the uniform norm. Higher
matrix words use only the scalar section L² norms of their entries.
The state needs order `m`, the velocity needs order `m - 1`, and the
uniform estimates for the field factors spend four derivatives. -/
theorem norm_shifted_trial_commuted_forcing_tame_le
    {N m : ℕ} {J L B C : ℝ} (hm : 10 ≤ m)
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (A Q : List Letter → MatrixField) (S : List Letter → Letter → MatrixField)
    (u v f : V N)
    (hjets : ∀ p : List Letter, p.length < m → ∀ i,
      HasShiftedCoefficientDeriv J i (P (A p)) (P (A (i :: p))) ∧
      HasShiftedCoefficientDeriv J i (P (Q p)) (P (Q (i :: p))) ∧
      ∀ k, HasShiftedCoefficientDeriv J i (P (S p k))
        (P (S (i :: p) k) - ∑ j, β J i j k • P (S p j)))
    (heq : T N (P (A [])) v + (∑ j, T N (P (S [] j)) (D N J j u)) =
      T N (P (Q [])) u + f)
    (hlo : ∀ p : List Letter, p.length ≤ m / 2 →
      ‖A p‖ ≤ L ∧ ‖Q p‖ ≤ L ∧ ∀ j, ‖S p j‖ ≤ L)
    (hhi : ∀ p : List Letter, m / 2 < p.length → p.length ≤ m → ∀ i j,
      ‖shiftedCoefficientEntryL2 (A p) i j‖ ≤ B ∧
      ‖shiftedCoefficientEntryL2 (Q p) i j‖ ≤ B ∧
      ∀ k, ‖shiftedCoefficientEntryL2 (S p k) i j‖ ≤ B)
    (hSob : ∀ (d : ℕ) (q : List Letter) (x : V N), d ≤ m → q.length + 4 ≤ d →
      ‖shiftedAcousticTrialArrayLift N (W (D N J) q x)‖ ≤ C * shiftedProjectedWordNorm J d x) :
    let G := graphCommutedForcing (D N J) (T N (P (A []))) (fun j => T N (P (S [] j)))
      u v (T N (P (Q [])) u + f)
    let K (x : V N) (n d : ℕ) :=
      6 * L * shiftedProjectedWordNorm J n x + 36 * B * C * shiftedProjectedWordNorm J d x
    let R := (2 : ℝ) ^ m * (K u m (m / 2 + 4) + K v (m - 1) (m / 2 + 4) +
      (Fintype.card Letter : ℝ) * K u m (m / 2 + 5))
    (∀ w : List Letter, w.length ≤ m → ‖G w‖ ≤ ‖W (D N J) w f‖ + R) ∧
    (∑ w ∈ graphWordsThrough Letter m, ‖G w‖) ≤
      (∑ w ∈ graphWordsThrough Letter m, ‖W (D N J) w f‖) +
        (graphWordsThrough Letter m).card * R := by
  intro G K R
  have hK (x : V N) (n d : ℕ) : 0 ≤ K x n d := by
    dsimp only [K, shiftedProjectedWordNorm]
    positivity
  have hword (w : List Letter) (hw : w.length ≤ m) : ‖G w‖ ≤ ‖W (D N J) w f‖ + R := by
    have hn : ((graphWordSplits w).length : ℝ) ≤ (2 : ℝ) ^ m := by
      have h := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hw
      rw [length_splits]
      exact_mod_cast h
    have hc : ((graphWordCoefficientSplits w).length : ℝ) ≤ (2 : ℝ) ^ m := by
      have h := (length_coefficient_splits w).trans (Nat.pow_le_pow_right (by decide) hw)
      exact_mod_cast h
    have hQ : ‖((graphWordSplits w).map fun p =>
        T N (P (Q p.1)) (W (D N J) p.2 u)).sum‖ ≤ (2 : ℝ) ^ m * K u m (m / 2 + 4) := by
      refine (norm_list_map_sum_le_length _ _ ?_).trans (mul_le_mul_of_nonneg_right hn (hK ..))
      intro p hp
      have hlen := graphWordSplits_length hp
      exact norm_shifted_trial_tame_product_le (m := m) hL hB hC Q u p.1 p.2
        (fun h => (hlo p.1 h).2.1) (fun h i j => (hhi p.1 h (by omega) i j).2.1)
        (hSob _ _ _ (by omega)) (by omega) (by omega)
    have hA : ‖((graphWordCoefficientSplits w).map fun p =>
        T N (P (A p.1)) (W (D N J) p.2 v)).sum‖ ≤ (2 : ℝ) ^ m * K v (m - 1) (m / 2 + 4) := by
      refine (norm_list_map_sum_le_length _ _ ?_).trans (mul_le_mul_of_nonneg_right hc (hK ..))
      intro p hp
      have hlen := graphWordSplits_length (mem_splits_of_mem_coefficient_splits hp)
      have hshort := (graphWordCoefficientSplits_lengths hp).2
      exact norm_shifted_trial_tame_product_le (m := m) hL hB hC A v p.1 p.2
        (fun h => (hlo p.1 h).1) (fun h i j => (hhi p.1 h (by omega) i j).1)
        (hSob _ _ _ (by omega)) (by omega) (by omega)
    have hS : ‖((graphWordCoefficientSplits w).map fun p =>
        ∑ j, T N (P (S p.1 j)) (W (D N J) (j :: p.2) u)).sum‖ ≤
          (2 : ℝ) ^ m * ((Fintype.card Letter : ℝ) * K u m (m / 2 + 5)) := by
      refine (norm_list_map_sum_le_length _ _ ?_).trans
        (mul_le_mul_of_nonneg_right hc (mul_nonneg (Nat.cast_nonneg _) (hK ..)))
      intro p hp
      have hlen := graphWordSplits_length (mem_splits_of_mem_coefficient_splits hp)
      have hshort := (graphWordCoefficientSplits_lengths hp).2
      rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      exact norm_shifted_trial_tame_product_le (m := m) hL hB hC (fun q => S q j) u p.1 (j :: p.2)
        (fun h => (hlo p.1 h).2.2 j) (fun h a b => (hhi p.1 h (by omega) a b).2.2 j)
        (hSob _ _ _ (by omega)) (by simp only [List.length_cons]; omega)
        (by simp only [List.length_cons]; omega)
    dsimp only [G]
    rw [shifted_trial_commuted_forcing_eq_matrix_splits A Q S u v f hjets heq w hw]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl hQ)) hA)) hS) |>.trans_eq ?_
    dsimp only [R]
    ring
  refine ⟨hword, ?_⟩
  calc
    _ ≤ ∑ w ∈ graphWordsThrough Letter m, (‖W (D N J) w f‖ + R) :=
      Finset.sum_le_sum fun w hw => hword w (mem_graphWordsThrough.mp hw)
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]

end NLW
