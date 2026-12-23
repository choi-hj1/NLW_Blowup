module

public import NLW.Acoustic.GraphJoinSignedComposition

import all NLW.Acoustic.GraphJoinSignedExtraction
import all NLW.Acoustic.GraphTrialUniformMetric
import all NLW.Acoustic.GraphTrialAllMetricJets
import all NLW.Scalar.HighRiccatiWeylEnvelope
import all NLW.Scalar.PositiveWeakSliceTransfer

/-! # The material metric rate for the physical signed graph fields -/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace ComplexConjugate FourierTransform Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "J" => japaneseBracket

/-- Matrix numerator of the material logarithmic rate. The last term
accounts for the change of covector along the drift Hamiltonian. -/
@[expose] def graphJoinMaterialMatrix
    (b : Fin 3 → Fin 3 → FT → ℝ) (B : FT → Space) (i j : Fin 3) (z : FT) : ℝ :=
  (1 / 2 : ℝ) * fderiv ℝ (b i j) z (1, B z) -
    ∑ k, b k i z * (fderiv ℝ B z (0, EuclideanSpace.basisFun (Fin 3) ℝ k)) j

/-- The scaled numerator uses physical angular covectors. -/
@[expose] def graphJoinMaterialRate (b m : Fin 3 → Fin 3 → Space → ℝ) (y ξ : Space) : ℝ :=
  (∑ i, ∑ j, m i j y * (ξ i * ξ j)) /
    (graphMetricRoot b y ((2 * Real.pi : ℝ)⁻¹ • ξ)) ^ 2

private theorem graph_join_material_jets_mul
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : X → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {z : X} {A B : ℝ} (hA : 0 ≤ A) (_hB : 0 ≤ B) {n : ℕ}
    (ha : ∀ i ≤ n, ‖iteratedFDeriv ℝ i f z‖ ≤ A)
    (hb : ∀ i ≤ n, ‖iteratedFDeriv ℝ i g z‖ ≤ B) :
    ‖iteratedFDeriv ℝ n (fun y ↦ f y * g y) z‖ ≤ (2 : ℝ) ^ n * (A * B) := by
  refine (norm_iteratedFDeriv_mul_le hf hg z (by simp)).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (A * B) := by
      apply Finset.sum_le_sum
      intro i hi
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (ha i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
          (hb (n - i) (Nat.sub_le _ _)) (norm_nonneg _) hA)
        (Nat.cast_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]

private theorem norm_graph_join_material_projection (i : Fin 3) :
    ‖PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact PiLp.norm_apply_le x i

/-- A bounded jet of the spacetime metric controls its directional first
derivative after evaluation in a fixed unit direction. -/
private theorem graph_join_material_directional_jets
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : FT → E} (hf : ContDiff ℝ ∞ f) {e : FT} (he : ‖e‖ ≤ 1)
    {A : ℝ} (_hA : 0 ≤ A) {N : ℕ}
    (hb : ∀ n ≤ N + 1, ∀ z, ‖iteratedFDeriv ℝ n f z‖ ≤ A) :
    ContDiff ℝ ∞ (fun z ↦ fderiv ℝ f z e) ∧
    ∀ n ≤ N, ∀ z, ‖iteratedFDeriv ℝ n (fun z ↦ fderiv ℝ f z e) z‖ ≤ A := by
  let L := ContinuousLinearMap.apply ℝ E e
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro g
    change ‖g e‖ ≤ 1 * ‖g‖
    rw [one_mul]
    exact (g.le_opNorm e).trans (mul_le_of_le_one_right (norm_nonneg _) he)
  have hs : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (m := ∞) (by simp)
  refine ⟨L.contDiff.comp hs, fun n hn z ↦ ?_⟩
  have h := L.norm_iteratedFDeriv_comp_left (x := z) hs.contDiffAt (by simp : (n : ℕ∞ω) ≤ ∞)
  refine h.trans ((mul_le_of_le_one_left (norm_nonneg _) hL).trans ?_)
  rw [norm_iteratedFDeriv_fderiv]
  exact hb (n + 1) (by omega) z

private theorem norm_graph_join_material_slice_jet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : FT → E} (hf : ContDiff ℝ ∞ f) {A : ℝ} {N : ℕ}
    (hb : ∀ n ≤ N, ∀ z, ‖iteratedFDeriv ℝ n f z‖ ≤ A) (t : ℝ) :
    (ContDiff ℝ ∞ (fun y : Space ↦ f (t, y))) ∧
    ∀ n ≤ N, ∀ y, ‖iteratedFDeriv ℝ n (fun x : Space ↦ f (t, x)) y‖ ≤ A := by
  refine ⟨hf.comp (contDiff_const.prodMk contDiff_id), fun n hn y ↦ ?_⟩
  let L := ContinuousLinearMap.inr ℝ ℝ Space
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_inr_le_one ℝ ℝ Space
  have he : (fun x : Space ↦ f ((t, 0) + L x)) = fun x ↦ f (t, x) := by
    funext x
    simp only [L, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add]
  rw [← he]
  have htranslate : ContDiff ℝ ∞ (fun z ↦ f ((t, (0 : Space)) + z)) :=
    hf.comp (contDiff_const.add contDiff_id)
  change ‖iteratedFDeriv ℝ n ((fun z ↦ f ((t, (0 : Space)) + z)) ∘ L) y‖ ≤ _
  rw [L.iteratedFDeriv_comp_right htranslate y (by simp : (n : ℕ∞ω) ≤ ∞),
    iteratedFDeriv_comp_add_left]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀
    (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ hL))).trans ?_
  simpa only [L, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, add_zero, zero_add] using hb n hn (t, y)

/-- Joint drift and metric jets bound every entry of the material matrix
uniformly on spatial slices. One joint derivative is spent forming the
material derivative. -/
theorem exists_graph_join_material_matrix_jet_bound
    {I : Type*} (b : I → Fin 3 → Fin 3 → FT → ℝ) (B : I → FT → Space)
    (hb : ∀ a i j, ContDiff ℝ ∞ (b a i j)) (hB : ∀ a, ContDiff ℝ ∞ (B a))
    {D : ℝ} (hD : 0 ≤ D)
    (hjb : ∀ a i j n, n ≤ 15 → ∀ z, ‖iteratedFDeriv ℝ n (b a i j) z‖ ≤ D)
    (hjB : ∀ a n, n ≤ 15 → ∀ z, ‖iteratedFDeriv ℝ n (B a) z‖ ≤ D) :
    ∃ C ≥ (0 : ℝ), ∀ a i j t,
      ContDiff ℝ ∞ (fun y ↦ graphJoinMaterialMatrix (b a) (B a) i j (t, y)) ∧
      ∀ n ≤ 14, ∀ y, ‖iteratedFDeriv ℝ n
        (fun x ↦ graphJoinMaterialMatrix (b a) (B a) i j (t, x)) y‖ ≤ C := by
  let C₀ := (2 : ℝ) ^ (14 : ℕ) * D ^ 2
  have hC₀ : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  refine ⟨D + 6 * C₀, add_nonneg hD (mul_nonneg (by norm_num) hC₀), fun a i j t ↦ ?_⟩
  let E (k : Fin 3) : Space := EuclideanSpace.basisFun (Fin 3) ℝ k
  let P (k : Fin 3) := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) k
  have hP (k : Fin 3) : ‖P k‖ ≤ 1 := norm_graph_join_material_projection k
  have hE (k : Fin 3) : ‖((0, E k) : FT)‖ ≤ 1 := by
    change max ‖(0 : ℝ)‖ ‖E k‖ ≤ 1
    simp [E]
  have ht : ‖((1, 0) : FT)‖ ≤ 1 := by simp
  let T := fun y : Space ↦ fderiv ℝ (b a i j) (t, y) (1, 0)
  let S := fun k y ↦ fderiv ℝ (b a i j) (t, y) (0, E k)
  let U := fun k y ↦ P k (B a (t, y))
  let G := fun k y ↦ P j (fderiv ℝ (B a) (t, y) (0, E k))
  let M := fun k y ↦ b a k i (t, y)
  have hT : ContDiff ℝ ∞ T ∧
      ∀ n ≤ 14, ∀ y, ‖iteratedFDeriv ℝ n T y‖ ≤ D := by
    obtain ⟨hs, hj⟩ := graph_join_material_directional_jets (N := 14) (hb a i j) ht hD (hjb a i j)
    exact norm_graph_join_material_slice_jet hs hj t
  have hS (k : Fin 3) : ContDiff ℝ ∞ (S k) ∧
      ∀ n ≤ 14, ∀ y, ‖iteratedFDeriv ℝ n (S k) y‖ ≤ D := by
    obtain ⟨hs, hj⟩ := graph_join_material_directional_jets (N := 14) (hb a i j) (hE k) hD (hjb a i j)
    exact norm_graph_join_material_slice_jet hs hj t
  have hU (k : Fin 3) : ContDiff ℝ ∞ (U k) ∧
      ∀ n ≤ 14, ∀ y, ‖iteratedFDeriv ℝ n (U k) y‖ ≤ D := by
    obtain ⟨hs, hj⟩ := norm_graph_join_material_slice_jet (N := 15) (hB a) (hjB a) t
    refine ⟨(P k).contDiff.comp hs, fun n hn y ↦ ?_⟩
    exact ((P k).norm_iteratedFDeriv_comp_left hs.contDiffAt (by simp : (n : ℕ∞ω) ≤ ∞)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (hP k)).trans (hj n (by omega) y))
  have hG (k : Fin 3) : ContDiff ℝ ∞ (G k) ∧
      ∀ n ≤ 14, ∀ y, ‖iteratedFDeriv ℝ n (G k) y‖ ≤ D := by
    obtain ⟨hs, hj⟩ := graph_join_material_directional_jets (N := 14) (hB a) (hE k) hD (hjB a)
    obtain ⟨hs', hj'⟩ := norm_graph_join_material_slice_jet hs hj t
    refine ⟨(P j).contDiff.comp hs', fun n hn y ↦ ?_⟩
    exact ((P j).norm_iteratedFDeriv_comp_left hs'.contDiffAt (by simp : (n : ℕ∞ω) ≤ ∞)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (hP j)).trans (hj' n hn y))
  have hM (k : Fin 3) : ContDiff ℝ ∞ (M k) ∧
      ∀ n ≤ 14, ∀ y, ‖iteratedFDeriv ℝ n (M k) y‖ ≤ D :=
    norm_graph_join_material_slice_jet (N := 14) (hb a k i)
      (fun n hn ↦ hjb a k i n (by omega)) t
  have heq : (fun y ↦ graphJoinMaterialMatrix (b a) (B a) i j (t, y)) =
      fun y ↦ (1 / 2 : ℝ) • (T y + ∑ k, U k y * S k y) - ∑ k, M k y * G k y := by
    funext y
    have he : (1, B a (t, y)) = (1, 0) +
      ∑ k : Fin 3, U k y • ((0 : ℝ), E k) := by
      apply Prod.ext
      · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_mk, smul_zero, Finset.sum_const_zero, add_zero]
      · simpa only [Prod.snd_add, Prod.snd_sum, Prod.smul_mk, zero_add, U, P, E, PiLp.proj_apply,
          EuclideanSpace.basisFun_repr] using
            ((EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (B a (t, y))).symm
    unfold graphJoinMaterialMatrix
    rw [he, map_add, map_sum]
    simp only [T, S, U, G, M, P, smul_eq_mul, map_smul]
    rfl
  rw [heq]
  have hUS (k : Fin 3) : ContDiff ℝ ∞ (fun y ↦ U k y * S k y) := (hU k).1.mul (hS k).1
  have hMG (k : Fin 3) : ContDiff ℝ ∞ (fun y ↦ M k y * G k y) := (hM k).1.mul (hG k).1
  have hUSsum : ContDiff ℝ ∞ (fun y ↦ ∑ k, U k y * S k y) := ContDiff.sum fun i _ ↦ hUS i
  have hMGsum : ContDiff ℝ ∞ (fun y ↦ ∑ k, M k y * G k y) := ContDiff.sum fun i _ ↦ hMG i
  refine ⟨((hT.1.add hUSsum).const_smul _).sub hMGsum, fun n hn y ↦ ?_⟩
  have hp (f g : Fin 3 → Space → ℝ)
      (hf : ∀ k, ContDiff ℝ ∞ (f k)) (hg : ∀ k, ContDiff ℝ ∞ (g k))
      (hjf : ∀ k i, i ≤ n → ‖iteratedFDeriv ℝ i (f k) y‖ ≤ D)
      (hjg : ∀ k i, i ≤ n → ‖iteratedFDeriv ℝ i (g k) y‖ ≤ D) :
      ‖iteratedFDeriv ℝ n (fun x ↦ ∑ k, f k x * g k x) y‖ ≤ 3 * C₀ := by
    rw [iteratedFDeriv_fun_sum_apply (fun k _ ↦ ((hf k).mul (hg k)).contDiffAt.of_le (by simp))]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ : Fin 3 ↦ C₀) fun k _ ↦ ?_).trans_eq ?_)
    · exact (graph_join_material_jets_mul (hf k) (hg k) hD hD (hjf k) (hjg k)).trans
        (by change _ ≤ (2 : ℝ) ^ (14 : ℕ) * D ^ 2
            rw [pow_two]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn) (mul_nonneg hD hD))
    · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
  have h₁ := hp U S (fun k ↦ (hU k).1) (fun k ↦ (hS k).1)
    (fun k i hi ↦ (hU k).2 i (hi.trans hn) y) (fun k i hi ↦ (hS k).2 i (hi.trans hn) y)
  have h₂ := hp M G (fun k ↦ (hM k).1) (fun k ↦ (hG k).1)
    (fun k i hi ↦ (hM k).2 i (hi.trans hn) y) (fun k i hi ↦ (hG k).2 i (hi.trans hn) y)
  let V : Space → ℝ := T + (fun y ↦ ∑ k, U k y * S k y)
  let L : Space → ℝ := (1 / 2 : ℝ) • V
  let R : Space → ℝ := fun y ↦ ∑ k, M k y * G k y
  have hV : ContDiff ℝ ∞ V := hT.1.add hUSsum
  have hL : ContDiff ℝ ∞ L := by
    change ContDiff ℝ ∞ (fun y ↦ (1 / 2 : ℝ) • V y)
    exact hV.const_smul (1 / 2 : ℝ)
  have hR : ContDiff ℝ ∞ R := hMGsum
  change ‖iteratedFDeriv ℝ n (L - R) y‖ ≤ _
  rw [iteratedFDeriv_sub_apply (f := L) (g := R) (hL.contDiffAt.of_le (by simp)) (hR.contDiffAt.of_le (by simp))]
  change ‖iteratedFDeriv ℝ n (fun x ↦ (1 / 2 : ℝ) • V x) y - iteratedFDeriv ℝ n R y‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (hV.contDiffAt.of_le (by simp))]
  change ‖(1 / 2 : ℝ) • iteratedFDeriv ℝ n (T + (fun y ↦ ∑ k, U k y * S k y)) y -
    iteratedFDeriv ℝ n R y‖ ≤ _
  rw [iteratedFDeriv_add_apply (f := T) (g := fun y ↦ ∑ k, U k y * S k y)
    (hT.1.contDiffAt.of_le (by simp)) (hUSsum.contDiffAt.of_le (by simp))]
  refine (norm_sub_le _ _).trans (add_le_add (b := D + 3 * C₀) ?_ h₂)
    |>.trans (by linarith only [hC₀])
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans
    ((norm_add_le _ _).trans (add_le_add (hT.2 n hn y) h₁))

private theorem exists_graph_join_material_quadratic_jet_bound
    {I : Type*} (m : I → Fin 3 → Fin 3 → Space → ℝ)
    (hm : ∀ a i j, ContDiff ℝ ∞ (m a i j))
    {C : ℝ} (hC : 0 ≤ C)
    (hj : ∀ a i j n, n ≤ 14 → ∀ y, ‖iteratedFDeriv ℝ n (m a i j) y‖ ≤ C) :
    let Q := fun a (z : Space × Space) ↦ ∑ i, ∑ j, m a i j z.1 * (z.2 i * z.2 j)
    (∀ a, ContDiff ℝ ∞ (Q a)) ∧
    ∃ D ≥ (0 : ℝ), ∀ a n, n ≤ 14 → ∀ (z : Space × Space), ‖z.2‖ ≤ 1 →
      ‖iteratedFDeriv ℝ n (Q a) z‖ ≤ D := by
  intro Q
  let F := fun (i j : Fin 3) (x : Space) ↦ x i * x j
  have hF (i j : Fin 3) : ContDiff ℝ ∞ (F i j) :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).contDiff).mul
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) j).contDiff)
  have hCij (i j : Fin 3) : ∃ A ≥ (1 : ℝ), ∀ n ≤ 14, ∀ x ∈ Metric.closedBall (0 : Space) 1,
      ‖iteratedFDeriv ℝ n (F i j) x‖ ≤ A :=
    exists_compact_jet_bound (isCompact_closedBall _ _) (hF i j) 14
  choose A hA hAj using hCij
  let L := ContinuousLinearMap.fst ℝ Space Space
  let R := ContinuousLinearMap.snd ℝ Space Space
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_fst_le _ _ _
  have hR : ‖R‖ ≤ 1 := ContinuousLinearMap.norm_snd_le _ _ _
  have hs (a : I) (i j : Fin 3) :
      ContDiff ℝ ∞ (fun z : Space × Space ↦ m a i j z.1 * F i j z.2) :=
    ((hm a i j).comp contDiff_fst).mul ((hF i j).comp contDiff_snd)
  refine ⟨fun a ↦ ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ hs a i j, ?_⟩
  let D := ∑ i : Fin 3, ∑ j : Fin 3, (2 : ℝ) ^ (14 : ℕ) * (C * A i j)
  have hD : 0 ≤ D := Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (by positivity) (mul_nonneg hC (zero_le_one.trans (hA i j)))
  refine ⟨D, hD, fun a n hn z hz ↦ ?_⟩
  unfold Q
  rw [iteratedFDeriv_fun_sum_apply (fun i _ ↦
    (ContDiffAt.sum fun j _ ↦ (hs a i j).contDiffAt.of_le (by simp)))]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [iteratedFDeriv_fun_sum_apply (fun j _ ↦ (hs a i j).contDiffAt.of_le (by simp))]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  have h₁ (k : ℕ) (hk : k ≤ n) :
      ‖iteratedFDeriv ℝ k (fun x : Space × Space ↦ m a i j x.1) z‖ ≤ C := by
    change ‖iteratedFDeriv ℝ k (m a i j ∘ L) z‖ ≤ C
    rw [L.iteratedFDeriv_comp_right (hm a i j) z (by simp : (k : ℕ∞ω) ≤ ∞)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    exact (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀
      (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ hL))).trans
      (hj a i j k (hk.trans hn) z.1)
  have h₂ (k : ℕ) (hk : k ≤ n) :
      ‖iteratedFDeriv ℝ k (fun x : Space × Space ↦ F i j x.2) z‖ ≤ A i j := by
    change ‖iteratedFDeriv ℝ k (F i j ∘ R) z‖ ≤ A i j
    rw [R.iteratedFDeriv_comp_right (hF i j) z (by simp : (k : ℕ∞ω) ≤ ∞)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    exact (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀
      (fun _ _ ↦ norm_nonneg _) (fun _ _ ↦ hR))).trans
      (hAj i j k (hk.trans hn) z.2 (mem_closedBall_zero_iff.mpr hz))
  exact (graph_join_material_jets_mul ((hm a i j).comp contDiff_fst) ((hF i j).comp contDiff_snd)
    hC (zero_le_one.trans (hA i j)) h₁ h₂).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn)
        (mul_nonneg hC (zero_le_one.trans (hA i j))))

/-- Angular normalization leaves exactly order zero in the material rate.
The two inverse-root factors cancel the two powers of the covector in
the material matrix numerator. -/
theorem exists_graph_join_material_rate_normalized_jets
    {I : Type*} (b m : I → Fin 3 → Fin 3 → Space → ℝ)
    {B κ C : ℝ} (hB : 0 < B) (hκ : 0 < κ) (hC : 0 ≤ C)
    (hb : ∀ a i j, ContDiff ℝ ∞ (b a i j))
    (hm : ∀ a i j, ContDiff ℝ ∞ (m a i j))
    (hjb : ∀ a i j n, n ≤ 30 → ∀ y, ‖iteratedFDeriv ℝ n (b a i j) y‖ ≤ B)
    (hjm : ∀ a i j n, n ≤ 14 → ∀ y, ‖iteratedFDeriv ℝ n (m a i j) y‖ ≤ C)
    (hell : ∀ a y (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, b a i j y * (ξ i * ξ j)) :
    let r := fun a ↦ graphJoinMaterialRate (b a) (m a)
    (∀ a, ContDiff ℝ ∞ (Function.uncurry (r a))) ∧
    ∃ D ≥ (0 : ℝ), ∀ a n, n ≤ 14 → ∀ y ξ,
      ‖iteratedFDeriv ℝ n (fun x : Space × Space ↦ r a x.1 (J ξ • x.2))
        (y, (J ξ)⁻¹ • ξ)‖ ≤ D := by
  intro r
  obtain ⟨hl, hl₀, _, _, M, hM, _, hInv⟩ :=
    exists_graph_join_metric_angular_normalized_jets b hB hκ hb hjb hell
  obtain ⟨hQ, D, hD, hQj⟩ := exists_graph_join_material_quadratic_jet_bound m hm hC hjm
  let Q := fun a (z : Space × Space) ↦ ∑ i, ∑ j, m a i j z.1 * (z.2 i * z.2 j)
  have hQ' (a : I) : ContDiff ℝ ∞ (Q a) := hQ a
  refine ⟨fun a ↦ (hQ' a).div ((hl a).pow 2)
    (fun z ↦ pow_ne_zero _ (hl₀ a z.1 z.2).ne'), ?_⟩
  let A := (2 : ℝ) ^ (14 : ℕ)
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  refine ⟨A * (D * (A * (M * M))), by positivity, ?_⟩
  intro a n hn y ξ
  let S := J ξ
  have hS : 0 < S := japaneseBracket_pos ξ
  let z : Space × Space := (y, S⁻¹ • ξ)
  have hz : ‖z.2‖ ≤ 1 := by
    change ‖S⁻¹ • ξ‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hS.le), inv_mul_eq_div, div_le_one hS]
    exact norm_le_japaneseBracket ξ
  let L := fun x : Space × Space ↦
    (graphMetricRoot (b a) x.1 ((2 * Real.pi : ℝ)⁻¹ • (S • x.2)))⁻¹
  have hL : ContDiff ℝ ∞ L :=
    ((hl a).inv (fun x ↦ (hl₀ a x.1 x.2).ne')).comp
      (contDiff_fst.prodMk ((contDiff_const (c := S)).fun_smul contDiff_snd))
  have hLn (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDeriv ℝ i L z‖ ≤ M * S⁻¹ := hInv a i (hi.trans hn) y ξ
  have hLL (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDeriv ℝ i (fun x ↦ L x * L x) z‖ ≤ A * ((M * S⁻¹) * (M * S⁻¹)) :=
    (graph_join_material_jets_mul hL hL (mul_nonneg hM (inv_nonneg.mpr hS.le))
      (mul_nonneg hM (inv_nonneg.mpr hS.le))
      (fun k hk ↦ hLn k (hk.trans hi)) (fun k hk ↦ hLn k (hk.trans hi))).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hi.trans hn))
          (mul_nonneg (mul_nonneg hM (inv_nonneg.mpr hS.le)) (mul_nonneg hM (inv_nonneg.mpr hS.le))))
  have hQL := graph_join_material_jets_mul (hQ' a) (hL.mul hL) hD
    (show 0 ≤ A * ((M * S⁻¹) * (M * S⁻¹)) by positivity)
    (fun i hi ↦ hQj a i (hi.trans hn) z hz) hLL
  have hsc : (fun x : Space × Space ↦ r a x.1 (S • x.2)) =
      fun x ↦ S ^ 2 • (Q a x * (L x * L x)) := by
    funext x
    have hN : (∑ i, ∑ j, m a i j x.1 * ((S • x.2 : Space) i * (S • x.2 : Space) j)) =
        S ^ 2 * Q a x := by
      unfold Q
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [PiLp.smul_apply, smul_eq_mul]
      ring
    unfold r graphJoinMaterialRate
    rw [hN, div_eq_mul_inv, ← inv_pow, smul_eq_mul]
    simp only [L, pow_two]
    ring
  rw [hsc, iteratedFDeriv_const_smul_apply' (((hQ' a).mul (hL.mul hL)).of_le (by simp)).contDiffAt,
    norm_smul, Real.norm_of_nonneg (sq_nonneg S)]
  change S ^ 2 * ‖iteratedFDeriv ℝ n (fun x ↦ Q a x * (L x * L x)) z‖ ≤ _
  have hh := hQL.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hn)
    (show 0 ≤ D * (A * ((M * S⁻¹) * (M * S⁻¹))) by positivity))
  refine (mul_le_mul_of_nonneg_left hh (sq_nonneg S)).trans_eq ?_
  field_simp [hS.ne']
  ring

/-- The material rate is a real compact perturbation with zero exterior. -/
@[expose] def graphJoinMaterialRateAmplitude
    (b : Fin 3 → Fin 3 → FT → ℝ) (B : FT → Space) (t : ℝ) : Space → Space → ℂ :=
  highSignedShiftAmplitude 0 (fun y ξ ↦ (graphJoinMaterialRate
    (fun i j x ↦ b i j (t, x)) (fun i j x ↦ graphJoinMaterialMatrix b B i j (t, x)) y ξ : ℂ))

/-- The material matrix vanishes on the flat exterior of the physical
metric and drift. -/
theorem graph_join_material_matrix_eq_zero_off
    {K : Set Space} (hK : IsClosed K)
    (b : Fin 3 → Fin 3 → FT → ℝ) (B : FT → Space)
    (hb : ∀ i j z, z.2 ∉ K → b i j z = if i = j then 1 else 0)
    (hB : ∀ z, z.2 ∉ K → B z = 0)
    (i j : Fin 3) (z : FT) (hz : z.2 ∉ K) : graphJoinMaterialMatrix b B i j z = 0 := by
  have hne : ∀ᶠ x in 𝓝 z, x.2 ∉ K :=
    continuous_snd.continuousAt.eventually (hK.isOpen_compl.mem_nhds hz)
  have hb₀ : fderiv ℝ (b i j) z = 0 := by
    have he : b i j =ᶠ[𝓝 z] fun _ : FT ↦ if i = j then (1 : ℝ) else 0 :=
      hne.mono (fun _ h ↦ hb i j _ h)
    rw [he.fderiv_eq]
    exact (hasFDerivAt_const _ _).fderiv
  have hB₀ : fderiv ℝ B z = 0 := by
    have he : B =ᶠ[𝓝 z] fun _ : FT ↦ (0 : Space) := hne.mono (fun _ h ↦ hB _ h)
    rw [he.fderiv_eq]
    exact (hasFDerivAt_const _ _).fderiv
  unfold graphJoinMaterialMatrix
  rw [hb₀, hB₀]
  change (1 / 2 : ℝ) * 0 - ∑ k, b k i z * (0 : ℝ) = 0
  simp only [mul_zero, Finset.sum_const_zero, sub_zero]

/-- Uniform material-rate Weyl bounds follow from the same physical metric
and drift jets used by the realized graph construction. One derivative
forms the material matrix, after which normalized spatial and covector
jets give a common order-zero amplitude. -/
theorem exists_graph_join_material_rate_amplitude_bounds
    {I : Type*} (b : I → Fin 3 → Fin 3 → FT → ℝ) (B : I → FT → Space)
    {K : Set Space} (hK : IsCompact K) {y₀ : Space} (hy₀ : y₀ ∉ K)
    {D κ : ℝ} (hD : 0 < D) (hκ : 0 < κ)
    (hb : ∀ a i j, ContDiff ℝ ∞ (b a i j)) (hB : ∀ a, ContDiff ℝ ∞ (B a))
    (hjb : ∀ a i j n, n ≤ 30 → ∀ z, ‖iteratedFDeriv ℝ n (b a i j) z‖ ≤ D)
    (hjB : ∀ a n, n ≤ 15 → ∀ z, ‖iteratedFDeriv ℝ n (B a) z‖ ≤ D)
    (hbE : ∀ a i j z, z.2 ∉ K → b a i j z = if i = j then 1 else 0)
    (hBE : ∀ a z, z.2 ∉ K → B a z = 0)
    (hell : ∀ a z (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, b a i j z * (ξ i * ξ j)) :
    ∃ C ≥ (0 : ℝ), ∀ a t,
      ∃ P : WeylAmplitudeBounds (graphJoinMaterialRateAmplitude (b a) (B a) t) 0,
        P.C₀ = C ∧ P.C₁ = C ∧ P.C₂ = C := by
  let β (z : I × ℝ) (i j : Fin 3) (y : Space) := b z.1 i j (z.2, y)
  let m (z : I × ℝ) (i j : Fin 3) (y : Space) := graphJoinMaterialMatrix (b z.1) (B z.1) i j (z.2, y)
  have hb₀ (a : I × ℝ) (i j : Fin 3) :
      ContDiff ℝ ∞ (β a i j) ∧
        ∀ n ≤ 30, ∀ y, ‖iteratedFDeriv ℝ n (β a i j) y‖ ≤ D :=
    norm_graph_join_material_slice_jet (hb a.1 i j) (hjb a.1 i j) a.2
  obtain ⟨C, hC, hm⟩ := exists_graph_join_material_matrix_jet_bound b B hb hB hD.le
    (fun a i j n hn ↦ hjb a i j n (hn.trans (by decide))) hjB
  obtain ⟨hr, A, hA, hrj⟩ := exists_graph_join_material_rate_normalized_jets β m hD hκ hC
    (fun a i j ↦ (hb₀ a i j).1) (fun a i j ↦ (hm a.1 i j a.2).1)
    (fun a i j ↦ (hb₀ a i j).2) (fun a i j ↦ (hm a.1 i j a.2).2)
    (fun a y ξ ↦ hell a.1 (a.2, y) ξ)
  let r := fun a : I × ℝ ↦ graphJoinMaterialRate (β a) (m a)
  have hr₀ (a : I × ℝ) (y : Space) (hy : y ∉ K) : r a y = 0 := by
    funext ξ
    have hm₀ (i j : Fin 3) : m a i j y = 0 :=
      graph_join_material_matrix_eq_zero_off hK.isClosed (b a.1) (B a.1) (hbE a.1) (hBE a.1) i j (a.2, y) hy
    simp only [r, graphJoinMaterialRate, hm₀, zero_mul, Finset.sum_const_zero, zero_div, Pi.zero_apply]
  obtain ⟨E, hE, hW⟩ := exists_graph_join_signed_real_amplitude_from_jets (j := 0) hK r
    (fun _ _ ↦ 0) hA hr
    (fun a y hy ↦ hr₀ a y hy) hy₀
    (fun a n hn y ξ ↦ by simpa only [Real.rpow_zero, mul_one] using hrj a n hn y ξ)
  refine ⟨E, hE, fun a t ↦ ?_⟩
  have he : highSignedShiftAmplitude (fun _ : Space ↦ ((0 : ℝ) : ℂ))
      (fun y ξ ↦ (r (a, t) y ξ : ℂ) - ((0 : ℝ) : ℂ)) = graphJoinMaterialRateAmplitude (b a) (B a) t := by
    unfold graphJoinMaterialRateAmplitude
    apply congrArg₂ highSignedShiftAmplitude
    · funext ξ
      exact Complex.ofReal_zero
    · funext y ξ
      change (r (a, t) y ξ : ℂ) - ((0 : ℝ) : ℂ) = (r (a, t) y ξ : ℂ)
      rw [Complex.ofReal_zero, sub_zero]
  exact he ▸ hW (a, t)

open scoped ComplexConjugate in
/-- Compact synthesis of the material rate is Hermitian in the common
signed shift measure. -/
theorem graph_join_material_rate_amplitude_hermitian
    (b : Fin 3 → Fin 3 → FT → ℝ) (B : FT → Space) (t : ℝ) (z ξ : Space) :
    conj (graphJoinMaterialRateAmplitude b B t (-z) ξ) = graphJoinMaterialRateAmplitude b B t z ξ :=
  graph_join_real_symbol_hermitian 0 _ z ξ

/-- The actual global trial metric and drift have a uniform material rate
in all translated physical frames and over all positive trial scales. -/
theorem exists_graph_join_realized_material_rate_amplitude_bounds
    {G Y : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [MeasureSpace Y] [BorelSpace Y] [Measure.IsAddHaarMeasure (volume : Measure Y)]
    {p : ℕ} (rate : ℝ × ℝ) (eG : G ≃L[ℝ] (ℝ × ℝ) × Space)
    (eW : Y ≃L[ℝ] ((ℝ × ℝ) × ℝ) × Space)
    (base : (ℝ × ℝ) × Space → ℝ) {L₁ L₂ δ a₀ r R ε w M t₀ h₀ b μ η r₀ : ℝ}
    {P v : ℝ → ℝ} {corr : ℕ → (ℝ × ℝ) × Space → ℝ}
    {wave : ℕ → ((ℝ × ℝ) × ℝ) × Space → ℝ}
    (hData : GraphJoinRealizedTrialData p rate eG eW base L₁ L₂ δ a₀ r R ε w M P v corr wave t₀ h₀ b μ)
    (hη : 0 < η) (hr₀ : 0 < r₀) (hr₀r : r₀ < r) (hw : 0 < w) (hε : 0 < ε) :
    let L := graphTrialBallGraphChart eG
    let Bext := trialBallCoefficientExtension eG 2060 R base
    let Fext := fun i ↦ trialBallCoefficientExtension eG (trialPhaseBallOrder i) R (corr i)
    let ψ (h : ℝ) (q : FT) := graphTrialIndependentSmoothedGraph L Bext Fext
      ((q.1 • rate, acousticScale h δ q.1), q)
    let g (h s : ℝ) (i j : Fin 3) (z : FT) :=
      graphGlobalMatrix t₀ η hr₀ hr₀r (ψ h) i j (z.1 + s, z.2)
    let B (h s : ℝ) (z : FT) := graphGlobalDrift t₀ η hr₀ hr₀r (ψ h) (z.1 + s, z.2)
    ∃ C ≥ (0 : ℝ), ∀ h ∈ Ioo (0 : ℝ) h₀, ∀ s t,
      ∃ Q : WeylAmplitudeBounds (graphJoinMaterialRateAmplitude (g h s) (B h s) t) 0,
        Q.C₀ = C ∧ Q.C₁ = C ∧ Q.C₂ = C := by
  intro L Bext Fext ψ g B
  rcases hData with ⟨hPC, _, _, _, _, _, _, _, hleast, _, _, _, _, _, _, _, _,
    _, _, _, _, hG103, hG103bd, hU200, hU200bd, _, _, hangle, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, hrealize⟩
  let hscale (a : ℝ) (ha : a ∈ Ioo (0 : ℝ) h₀) := (hrealize a ha).2.1
  obtain ⟨κ, hκ, D, hD, hmet⟩ := exists_graph_trial_uniform_metric_bounds rate L
    hη hr₀ hr₀r (half_pos hw) (half_pos hε) hscale hG103 hG103bd
  let K := tsupport (graphSourceCutoff hr₀ hr₀r)
  have hK : IsCompact K := (graph_source_cutoff_spec hr₀ hr₀r).2.1
  let y₀ := (r + 1) • (EuclideanSpace.basisFun (Fin 3) ℝ 0)
  have hy₀ : y₀ ∉ K := by
    intro hy
    have h := mem_ball_zero_iff.mp ((graph_source_cutoff_spec hr₀ hr₀r).2.2.1 hy)
    have hr : 0 < r := hr₀.trans hr₀r
    rw [show ‖y₀‖ = r + 1 by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), OrthonormalBasis.norm_eq_one, mul_one]] at h
    linarith only [h]
  let I := Ioo (0 : ℝ) h₀ × ℝ
  have hU (a : I) :
      (∀ i j, ContDiff ℝ ∞ (g a.1 a.2 i j)) ∧ ContDiff ℝ ∞ (B a.1 a.2) ∧
      (∀ n ≤ 102, ∀ z, ‖iteratedFDeriv ℝ n (B a.1 a.2) z‖ ≤ D ∧
        ∀ i j, ‖iteratedFDeriv ℝ n (g a.1 a.2 i j) z‖ ≤ D) ∧
      ∀ z (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g a.1 a.2 i j z * (ξ i * ξ j) := by
    obtain ⟨_, _, graph, hrad, hgap, hmin, _, _, _, _, hψ, _, _⟩ := hrealize a.1 a.1.property
    obtain ⟨hBc, hgc, _, hell, _, hjet, _, _⟩ :=
      hmet a.1 a.1.property graph hrad hmin.ge hgap.ge hψ
    rw [show graph.ψ = ψ a.1 from hψ] at hBc hgc hell hjet
    change Ioo (0 : ℝ) h₀ × ℝ at a
    have he (z : FT) : ((a.2, 0) : FT) + z = (z.1 + a.2, z.2) := by
      exact Prod.ext (add_comm _ _) (zero_add _)
    refine ⟨fun i j ↦ (hgc i j).comp (by fun_prop), hBc.comp (by fun_prop), ?_,
      fun z ξ ↦ (hell (z.1 + a.2, z.2) ξ).1⟩
    intro n hn z
    have htr {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : FT → E) :
        iteratedFDeriv ℝ n (fun x ↦ f (x.1 + a.2, x.2)) z =
          iteratedFDeriv ℝ n f (z.1 + a.2, z.2) := by
      simp_rw [← he, iteratedFDeriv_comp_add_left]
    constructor
    · change ‖iteratedFDeriv ℝ n (fun x : FT ↦ graphGlobalDrift t₀ η hr₀ hr₀r (ψ a.1)
        (x.1 + a.2, x.2)) z‖ ≤ D
      rw [htr]
      exact (hjet n hn _).1
    · intro i j
      change ‖iteratedFDeriv ℝ n (fun x : FT ↦ graphGlobalMatrix t₀ η hr₀ hr₀r (ψ a.1) i j
        (x.1 + a.2, x.2)) z‖ ≤ D
      rw [htr]
      exact (hjet n hn _).2 i j
  have hext (a : I) (z : FT) (hz : z.2 ∉ K) :=
    graph_global_coefficients_eq_exterior (t₀ := t₀) (η := η) hr₀ hr₀r
      p (ψ a.1) (fun _ ↦ 0) (sourceScheduleScale a.1 δ) (fun _ ↦ 0)
      (z := (z.1 + a.2, z.2)) hz
  obtain ⟨C, hC, hQ⟩ := exists_graph_join_material_rate_amplitude_bounds
    (fun a : I ↦ g a.1 a.2) (fun a : I ↦ B a.1 a.2) hK hy₀ (zero_lt_one.trans_le hD) hκ
    (fun a ↦ (hU a).1) (fun a ↦ (hU a).2.1)
    (fun a i j n hn z ↦ ((hU a).2.2.1 n (by omega) z).2 i j)
    (fun a n hn z ↦ ((hU a).2.2.1 n (by omega) z).1)
    (fun a i j z hz ↦ (hext a z hz).2.1 i j) (fun a z hz ↦ (hext a z hz).1)
    (fun a ↦ (hU a).2.2.2)
  exact ⟨C, hC, fun h hh s t ↦ hQ (⟨h, hh⟩, s) t⟩

/-- Along the Hamilton directions of the physical drift, the
material rate is the derivative of the logarithm of the actual metric root. -/
theorem graph_join_material_rate_hasDerivAt_log_root
    (b : Fin 3 → Fin 3 → FT → ℝ) (B : FT → Space)
    (hb : ∀ i j, ContDiff ℝ 1 (b i j))
    (hsym : ∀ z i j, b i j z = b j i z)
    (hell : ∀ z (ξ : Space), 0 ≤ ∑ i, ∑ j, b i j z * (ξ i * ξ j))
    {z : ℝ → FT} {v : ℝ → Space} {a : ℝ}
    (hz : HasDerivAt z (1, B (z a)) a)
    (hv : ∀ i, HasDerivAt (fun s ↦ v s i)
      (-∑ k, (fderiv ℝ B (z a) (0, EuclideanSpace.basisFun (Fin 3) ℝ i)) k * v a k) a) :
    HasDerivAt (fun s ↦ Real.log (graphMetricRoot (fun i j y ↦ b i j ((z s).1, y))
      (z s).2 ((2 * Real.pi : ℝ)⁻¹ • v s)))
      (graphJoinMaterialRate (fun i j y ↦ b i j ((z a).1, y))
        (fun i j y ↦ graphJoinMaterialMatrix b B i j ((z a).1, y)) (z a).2 (v a)) a := by
  let c (i j : Fin 3) := (fderiv ℝ B (z a) (0, EuclideanSpace.basisFun (Fin 3) ℝ i)) j
  let d (i j : Fin 3) := fderiv ℝ (b i j) (z a) (1, B (z a))
  let x := v a
  let w (i : Fin 3) := -∑ k, c i k * x k
  let A (i j : Fin 3) := b i j (z a)
  let q (s : ℝ) := 1 + ∑ i, ∑ j, b i j (z s) * (v s i * v s j)
  let m := ∑ i, ∑ j, graphJoinMaterialMatrix b B i j (z a) * (x i * x j)
  have hqb (s : ℝ) : 0 < q s := add_pos_of_pos_of_nonneg zero_lt_one (hell (z s) (v s))
  have hroot (s : ℝ) : graphMetricRoot (fun i j y ↦ b i j ((z s).1, y))
      (z s).2 ((2 * Real.pi : ℝ)⁻¹ • v s) = Real.sqrt (q s) := by
    unfold graphMetricRoot graphMetricQuadratic q
    congr 2
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [PiLp.smul_apply, smul_eq_mul, Prod.mk.eta]
    field_simp [Real.two_pi_pos.ne']
  have hb' (i j : Fin 3) : HasDerivAt (fun s ↦ b i j (z s)) (d i j) a :=
    ((hb i j).differentiable (by decide) (z a)).hasFDerivAt.comp_hasDerivAt a hz
  have hq : HasDerivAt q
      (∑ i, ∑ j, (d i j * (x i * x j) + A i j * (w i * x j + x i * w j))) a := by
    unfold q
    apply HasDerivAt.const_add
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.fun_sum
    intro j _
    exact (hb' i j).mul ((hv i).mul (hv j))
  have hswap : (∑ i, ∑ j, A i j * (x i * w j)) = ∑ i, ∑ j, A i j * (w i * x j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [show A j i = A i j from hsym (z a) j i]
    ring
  have hmove : (∑ i, ∑ j, A i j * (w i * x j)) =
      -(∑ i, ∑ j, (∑ k, A k i * c k j) * (x i * x j)) := by
    simp only [w, neg_mul, mul_neg, Finset.sum_neg_distrib, neg_inj, Finset.sum_mul, Finset.mul_sum]
    conv_lhs => enter [2, i]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_rhs => enter [2, i]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs => enter [2, j]; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hnum : (∑ i, ∑ j, (d i j * (x i * x j) + A i j * (w i * x j + x i * w j))) = 2 * m := by
    unfold m graphJoinMaterialMatrix
    simp only [show ∀ i j, fderiv ℝ (b i j) (z a) (1, B (z a)) = d i j from fun _ _ ↦ rfl,
      show ∀ i j, b i j (z a) = A i j from fun _ _ ↦ rfl,
      show ∀ i j, (fderiv ℝ B (z a) (0, EuclideanSpace.basisFun (Fin 3) ℝ i)) j = c i j
        from fun _ _ ↦ rfl, mul_add, Finset.sum_add_distrib, sub_mul, Finset.sum_sub_distrib,
      hswap, hmove]
    have he : (∑ i, ∑ j, 1 / 2 * d i j * (x i * x j)) =
        1 / 2 * (∑ i, ∑ j, d i j * (x i * x j)) := by
      simp only [Finset.mul_sum, mul_assoc]
    rw [he]
    ring
  rw [hnum] at hq
  have hd := ((hq.log (hqb a).ne').const_mul (1 / 2 : ℝ))
  convert hd using 1
  · funext s
    rw [hroot, Real.log_sqrt (hqb s).le]
    ring
  · unfold graphJoinMaterialRate
    rw [hroot, Real.sq_sqrt (hqb a).le]
    change m / q a = _
    ring

/-- The actual material amplitude is jointly measurable in physical
time, shift and covector. -/
theorem measurable_graph_join_material_rate_amplitude
    (b : Fin 3 → Fin 3 → FT → ℝ) (B : FT → Space)
    (hb : ∀ i j, ContDiff ℝ ∞ (b i j)) (hB : ContDiff ℝ ∞ B) :
    Measurable (fun w : ℝ × Space × Space ↦ graphJoinMaterialRateAmplitude b B w.1 w.2.1 w.2.2) := by
  have hm (i j : Fin 3) : Continuous (graphJoinMaterialMatrix b B i j) := by
    have hs (i j : Fin 3) : ContDiff ℝ ∞ (fderiv ℝ (b i j)) :=
      (hb i j).fderiv_right (by simp)
    have hBs : ContDiff ℝ ∞ (fderiv ℝ B) := hB.fderiv_right (by simp)
    have h₁ := (hs i j).continuous.clm_apply
      ((continuous_const (y := (1 : ℝ))).prodMk hB.continuous)
    have h₂ (k : Fin 3) := (hBs.continuous.clm_apply
      (continuous_const (y := ((0, EuclideanSpace.basisFun (Fin 3) ℝ k) : FT))))
    have hp (k : Fin 3) := (hb k i).continuous.mul
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) j).continuous.comp (h₂ k))
    exact ((continuous_const (y := (1 / 2 : ℝ))).mul h₁).sub
      (continuous_finsetSum _ fun k _ ↦ hp k)
  let S := ℝ × Space × Space
  let z (w : S) : FT := (w.1, w.2.1)
  let c := (2 * Real.pi : ℝ)⁻¹
  let r (w : S) := graphJoinMaterialRate (fun i j x ↦ b i j (w.1, x))
    (fun i j x ↦ graphJoinMaterialMatrix b B i j (w.1, x)) w.2.1 w.2.2
  have hz : Measurable z := measurable_fst.prodMk measurable_snd.fst
  have hξ (i : Fin 3) : Measurable (fun w : S ↦ w.2.2 i) :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).continuous.measurable.comp measurable_snd.snd
  have hξ' (i : Fin 3) : Measurable (fun w : S ↦ (c • w.2.2) i) := by
    simpa only [PiLp.smul_apply, smul_eq_mul] using (hξ i).const_mul c
  have hr : Measurable r := by
    unfold r graphJoinMaterialRate graphMetricRoot graphMetricQuadratic
    exact (Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦
      ((hm i j).measurable.comp hz).mul ((hξ i).mul (hξ j))).div
        ((measurable_const.add ((Finset.measurable_sum _ fun i _ ↦
          Finset.measurable_sum _ fun j _ ↦ ((hb i j).continuous.measurable.comp hz).mul
            ((hξ' i).mul (hξ' j))).const_mul _)).sqrt.pow_const _)
  exact measurable_graph_join_signed_shift_family (p := fun _ _ ↦ 0)
    (a := fun t y ξ ↦ (r (t, y, ξ) : ℂ)) (Complex.continuous_ofReal.measurable.comp hr) measurable_const

/-- The material rate amplitude reconstructs the physical pointwise rate,
with the angular covector converted to the spatial Fourier convention. -/
theorem graph_join_material_rate_symbol
    (b : Fin 3 → Fin 3 → FT → ℝ) (B : FT → Space)
    {K : Set Space} (hK : IsCompact K)
    (hb : ∀ i j, ContDiff ℝ ∞ (b i j)) (hB : ContDiff ℝ ∞ B)
    (hbE : ∀ i j z, z.2 ∉ K → b i j z = if i = j then 1 else 0)
    (hBE : ∀ z, z.2 ∉ K → B z = 0)
    (hell : ∀ z (ξ : Space), 0 ≤ ∑ i, ∑ j, b i j z * (ξ i * ξ j))
    (t : ℝ) (y ξ : Space) :
    let r := graphJoinMaterialRate (fun i j x ↦ b i j (t, x))
      (fun i j x ↦ graphJoinMaterialMatrix b B i j (t, x))
    Integrable (fun z ↦ graphJoinMaterialRateAmplitude b B t z ξ) highSignedShiftMeasure ∧
      weylShiftSymbol highSignedShiftMeasure (graphJoinMaterialRateAmplitude b B t) y ξ = (r y ξ : ℂ) := by
  intro r
  let S : Space → FT := fun x ↦ (t, x)
  have hS : ContDiff ℝ ∞ S := contDiff_const.prodMk contDiff_id
  have hm (i j : Fin 3) : ContDiff ℝ ∞ (fun x ↦ graphJoinMaterialMatrix b B i j (t, x)) := by
    have hs (i j : Fin 3) : ContDiff ℝ ∞ (fderiv ℝ (b i j)) :=
      (hb i j).fderiv_right (by simp)
    have hBs : ContDiff ℝ ∞ (fderiv ℝ B) := hB.fderiv_right (by simp)
    let e := EuclideanSpace.basisFun (Fin 3) ℝ
    have h₁ := ((hs i j).comp hS).clm_apply ((contDiff_const (c := (1 : ℝ))).prodMk (hB.comp hS))
    have h₂ (k : Fin 3) := ((hBs.comp hS).clm_apply
      (contDiff_const (c := ((0, e k) : FT))))
    have hp (k : Fin 3) := ((hb k i).comp hS).mul
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) j).contDiff.comp (h₂ k))
    exact ((contDiff_const (c := (1 / 2 : ℝ))).mul h₁).sub (ContDiff.sum fun k _ ↦ hp k)
  have hr : ContDiff ℝ ∞ (fun x ↦ r x ξ) := by
    let v := (2 * Real.pi : ℝ)⁻¹ • ξ
    have hroot := (contDiff_graphMetricRoot (fun i j x ↦ b i j (t, x))
      (fun i j ↦ (hb i j).comp hS) (fun x u ↦ by simpa only [graphMetricQuadratic, mul_assoc] using mul_nonneg (sq_nonneg (2 * Real.pi)) (hell (t, x) u))).comp
        (contDiff_id.prodMk (contDiff_const (c := v)))
    have hpos (x : Space) : 0 < graphMetricRoot (fun i j x ↦ b i j (t, x)) x v :=
      Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg zero_lt_one (by simpa only [graphMetricQuadratic, mul_assoc] using mul_nonneg (sq_nonneg (2 * Real.pi)) (hell (t, x) v)))
    apply ContDiff.div _ (hroot.pow 2) (fun x ↦ pow_ne_zero _ (hpos x).ne')
    exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ (hm i j).mul contDiff_const
  have hr₀ (x : Space) (hx : x ∉ K) : r x ξ = 0 := by
    have hm₀ (i j : Fin 3) : graphJoinMaterialMatrix b B i j (t, x) = 0 :=
      graph_join_material_matrix_eq_zero_off hK.isClosed b B hbE hBE i j (t, x) hx
    simp [r, graphJoinMaterialRate, hm₀]
  have hc : HasCompactSupport (fun x ↦ (r x ξ : ℂ)) := hK.of_isClosed_subset (isClosed_tsupport _)
    (closure_minimal (fun {x} hx ↦ by by_contra hn; exact hx (show (r x ξ : ℂ) = 0 by rw [hr₀ x hn, Complex.ofReal_zero]))
      hK.isClosed)
  simpa only [graphJoinMaterialRateAmplitude, r, Pi.zero_apply, zero_add] using
    weylShiftSymbol_highSignedShiftAmplitude (a := fun x v ↦ (r x v : ℂ)) 0 y ξ
      ((Complex.ofRealCLM.contDiff.comp hr).of_le (by simp)) hc

/-- The rapid potential contributes half its second-row coefficient to
each signed generator. The reciprocal is that of the actual metric. -/
@[expose] def graphJoinRapidReciprocalAmplitude
    (b : Fin 3 → Fin 3 → Space → ℝ) (H V : ℝ) : Space → Space → ℂ :=
  fun z ξ ↦ ((V / (2 * H ^ 2) : ℝ) : ℂ) * graphJoinMetricSignedAmplitude b true z ξ

theorem weylFourierOp_graph_join_rapid_reciprocal
    (b : Fin 3 → Fin 3 → Space → ℝ) (H V : ℝ) (u : Space → ℂ) (x : Space) :
    2 * weylFourierOp highSignedShiftMeasure (graphJoinRapidReciprocalAmplitude b H V) u x =
      ((V / H ^ 2 : ℝ) : ℂ) *
        weylFourierOp highSignedShiftMeasure (graphJoinMetricSignedAmplitude b true) u x := by
  simp only [graphJoinRapidReciprocalAmplitude, weylFourierOp, mul_assoc, integral_const_mul]
  rw [← mul_assoc]
  congr 1
  rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul]
  congr 1
  by_cases hH : H = 0
  · simp [hH]
  · field_simp

/-- Synthesis of the same rapid generator gives the reciprocal root
times half the physical rapid potential. -/
theorem graph_join_rapid_reciprocal_symbol
    (b : Fin 3 → Fin 3 → Space → ℝ) {K : Set Space} (hK : IsCompact K)
    (hb : ∀ i j, ContDiff ℝ ∞ (b i j))
    (hext : ∀ i j y, y ∉ K → b i j y = if i = j then 1 else 0)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hell : ∀ y (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, b i j y * (ξ i * ξ j))
    (H V : ℝ) (y ξ : Space) :
    weylShiftSymbol highSignedShiftMeasure (graphJoinRapidReciprocalAmplitude b H V) y ξ =
      ((V / (2 * H ^ 2) : ℝ) : ℂ) *
        (graphMetricRoot b y ((2 * Real.pi : ℝ)⁻¹ • ξ) : ℂ)⁻¹ := by
  have h := ((graph_join_metric_signed_symbol b hK hb hext hκ hell y ξ).1 true).2
  simp only [ite_true] at h
  rw [← h]
  simp only [weylShiftSymbol, graphJoinRapidReciprocalAmplitude, mul_left_comm (radianPhase y _),
    integral_const_mul]

/-- The principal product of the rapid generator in the physical rows
with the gap quotient is precisely the inverse-square test. -/
theorem graph_join_rapid_reciprocal_principal
    (b : Fin 3 → Fin 3 → Space → ℝ) {K : Set Space} (hK : IsCompact K)
    (hb : ∀ i j, ContDiff ℝ ∞ (b i j))
    (hext : ∀ i j y, y ∉ K → b i j y = if i = j then 1 else 0)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hell : ∀ y (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, b i j y * (ξ i * ξ j))
    {H : ℝ} (hH : 0 < H) (V : ℝ)
    {Q : Space → Space → ℂ} (hQ : ∀ ξ, ContDiff ℝ 8 (fun y ↦ Q y ξ))
    (hQc : ∀ ξ, HasCompactSupport (fun y ↦ Q y ξ)) :
    let lam (w : Space × Space) := graphMetricRoot b w.1 ((2 * Real.pi : ℝ)⁻¹ • w.2)
    let q := graphJoinLogGapAmplitude Q lam
    ∀ y ξ, weylPairShiftSymbol highSignedShiftMeasure highSignedShiftMeasure
      (fun z x ↦ q z.1 x * graphJoinRapidReciprocalAmplitude b H V z.2 x) y ξ =
        weylShiftSymbol radianShiftMeasure
          (highCrossPotentialAmplitude (fun a x ↦ H * lam (a, x)) (fun a x ↦ Q a x / 2) V) y ξ := by
  intro lam q y ξ
  have hLam : ContDiff ℝ ∞ lam := (contDiff_graphMetricRoot b hb
    (graph_join_metric_quadratic_nonneg b hκ hell)).comp
      (contDiff_fst.prodMk (contDiff_const.fun_smul contDiff_snd))
  have hpos (x : Space × Space) : 0 < lam x :=
    Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg zero_lt_one
      (graph_join_metric_quadratic_nonneg b hκ hell x.1 ((2 * Real.pi : ℝ)⁻¹ • x.2)))
  have hquot (a x : Space) :
      weylShiftSymbol highSignedShiftMeasure q a x = Q a x / (2 * (lam (a, x) : ℂ)) := by
    have hsl : ContDiff ℝ 8 (fun a ↦ lam (a, x)) :=
      (hLam.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)
    have hd₀ : ContDiff ℝ 8 (fun a ↦ ((2 * lam (a, x))⁻¹ : ℝ)) :=
      (contDiff_const.mul hsl).inv (fun a ↦ mul_ne_zero (by norm_num) (hpos (a, x)).ne')
    have hd : ContDiff ℝ 8 (fun a ↦ Q a x / (2 * (lam (a, x) : ℂ))) := by
      simpa only [Function.comp_apply, Complex.ofRealCLM_apply, Complex.ofReal_inv, Complex.ofReal_mul,
        Complex.ofReal_ofNat, ← div_eq_mul_inv] using (hQ x).mul (Complex.ofRealCLM.contDiff.comp hd₀)
    have hs : HasCompactSupport (fun a ↦ Q a x / (2 * (lam (a, x) : ℂ))) := by
      simp only [div_eq_mul_inv]
      exact (hQc x).mul_right
    simpa only [q, graphJoinLogGapAmplitude, Pi.zero_apply, zero_add] using
      (weylShiftSymbol_highSignedShiftAmplitude
        (a := fun a x ↦ Q a x / (2 * (lam (a, x) : ℂ))) 0 a x hd hs).2
  refine high_physical_log_potential_symbol (k := fun a x ↦ H * lam (a, x)) (N := 0)
    (fun a x _ ↦ by simpa only [mul_zero] using (mul_pos hH (hpos (a, x))).le)
    (fun a x _ ↦ (hpos (a, x)).ne') hquot ?_ (fun x ↦ contDiff_const.mul
      ((hLam.comp (contDiff_id.prodMk contDiff_const)).of_le (by simp)))
    (fun a x ↦ (mul_pos hH (hpos (a, x))).ne') hQ hQc y ξ
  intro a x _
  rw [graph_join_rapid_reciprocal_symbol b hK hb hext hκ hell]
  change ((V / (2 * H ^ 2) : ℝ) : ℂ) * ((lam (a, x) : ℂ)⁻¹) =
    (lam (a, x) : ℂ) * ((V / (2 * (H * lam (a, x)) ^ 2) : ℝ) : ℂ)
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
  congr 1
  field_simp [hH.ne', (hpos (a, x)).ne']

private theorem graph_join_reciprocal_pair_bounds
    {p q : Space → Space → ℂ} (hp : WeylAmplitudeBounds p (-1)) (hq : WeylAmplitudeBounds q 1)
    {W : Space → ℝ} (hW₀ : ∀ z, 1 + ‖z‖ ≤ W z) (z : Space × Space) (ξ : Space) :
    ‖p z.1 ξ * q z.2 ξ‖ ≤ hp.C₀ * hq.C₀ ∧
      ‖fderiv ℝ (p z.1) ξ z.2 * q z.2 ξ - p z.1 ξ * fderiv ℝ (q z.2) ξ z.1‖ ≤
        (hp.C₁ * hq.C₀ + hp.C₀ * hq.C₁) * (W z.1 * W z.2) := by
  have hcoef :
      0 ≤ (hp).C₀ ∧ 0 ≤ (hp).C₁ ∧ 0 ≤ (hq).C₀ ∧ 0 ≤ (hq).C₁ :=
    ⟨nonneg_of_le_bracket ((hp).norm_le 0 0) (norm_nonneg _),
      nonneg_of_le_bracket ((hp).norm_fderiv_le 0 0) (norm_nonneg _),
      nonneg_of_le_bracket ((hq).norm_le 0 0) (norm_nonneg _),
      nonneg_of_le_bracket ((hq).norm_fderiv_le 0 0) (norm_nonneg _)⟩
  obtain ⟨hp₀, hp₁, hq₀, hq₁⟩ := hcoef
  have hJ := japaneseBracket_pos ξ
  have hJ₀ : (J ξ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_japaneseBracket ξ)
  have hJ₁ : (J ξ)⁻¹ ^ 2 * J ξ = (J ξ)⁻¹ := by field_simp [hJ.ne']
  have hP₀ : ‖p z.1 ξ‖ ≤ (hp).C₀ * (J ξ)⁻¹ := by
    simpa only [Real.rpow_neg_one] using (hp).norm_le z.1 ξ
  have hQ₀ : ‖q z.2 ξ‖ ≤ (hq).C₀ * J ξ := by simpa using (hq).norm_le z.2 ξ
  have hP₁ : ‖fderiv ℝ (p z.1) ξ z.2‖ ≤ (hp).C₁ * (J ξ)⁻¹ ^ 2 * ‖z.2‖ := by
    refine ((fderiv ℝ (p z.1) ξ).le_opNorm z.2).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have h := (hp).norm_fderiv_le z.1 ξ
    norm_num [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hJ.le, Real.rpow_two, inv_pow] at h
    simpa only [inv_pow] using h
  have hQ₁ : ‖fderiv ℝ (q z.2) ξ z.1‖ ≤ (hq).C₁ * ‖z.1‖ := by
    refine ((fderiv ℝ (q z.2) ξ).le_opNorm z.1).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    simpa only [sub_self, Real.rpow_zero, mul_one] using (hq).norm_fderiv_le z.2 ξ
  have hW₁ : ‖z.1‖ ≤ W z.1 * W z.2 :=
    ((le_add_of_nonneg_left zero_le_one).trans (hW₀ z.1)).trans
      (le_mul_of_one_le_right (by linarith [hW₀ z.1, norm_nonneg z.1]) (by linarith [hW₀ z.2, norm_nonneg z.2]))
  have hW₂ : ‖z.2‖ ≤ W z.1 * W z.2 :=
    ((le_add_of_nonneg_left zero_le_one).trans (hW₀ z.2)).trans
      (le_mul_of_one_le_left (by linarith [hW₀ z.2, norm_nonneg z.2]) (by linarith [hW₀ z.1, norm_nonneg z.1]))
  refine ⟨?_, (norm_sub_le _ _).trans ?_⟩
  · rw [norm_mul]
    convert mul_le_mul hP₀ hQ₀ (norm_nonneg _) (by positivity) using 1
    field_simp [hJ.ne']
  · rw [norm_mul, norm_mul, add_mul]
    apply add_le_add
    · refine (mul_le_mul hP₁ hQ₀ (norm_nonneg _) (by positivity)).trans ?_
      rw [show (hp).C₁ * (J ξ)⁻¹ ^ 2 * ‖z.2‖ * ((hq).C₀ * J ξ) =
        ((hp).C₁ * (hq).C₀) * ((J ξ)⁻¹ ^ 2 * J ξ) * ‖z.2‖ by ring, hJ₁]
      exact mul_le_mul (mul_le_of_le_one_right (mul_nonneg hp₁ hq₀) hJ₀) hW₂
        (norm_nonneg _) (mul_nonneg hp₁ hq₀)
    · refine (mul_le_mul hP₀ hQ₁ (norm_nonneg _) (by positivity)).trans ?_
      rw [show (hp).C₀ * (J ξ)⁻¹ * ((hq).C₁ * ‖z.1‖) =
        ((hp).C₀ * (hq).C₁) * (J ξ)⁻¹ * ‖z.1‖ by ring]
      exact mul_le_mul (mul_le_of_le_one_right (mul_nonneg hp₀ hq₁) hJ₀) hW₁
        (norm_nonneg _) (mul_nonneg hp₀ hq₁)

private theorem integrable_graph_join_reciprocal_poisson
    {p q : Space → Space → ℂ} (hp : WeylAmplitudeBounds p (-1)) (hq : WeylAmplitudeBounds q 1)
    {W : Space → ℝ} (hW₀ : ∀ z, 1 + ‖z‖ ≤ W z)
    (hW : Integrable W highSignedShiftMeasure)
    (hT : Measurable (Function.uncurry (weylPairTaylorAmplitude p q)))
    (y ξ : Space) :
    Integrable (fun z ↦ radianPhase y (z.1 + z.2) * weylPairPoissonAmplitude p q z ξ)
      (highSignedShiftMeasure.prod highSignedShiftMeasure) := by
  have hphase : Measurable (radianPhase y) := by unfold radianPhase; fun_prop
  have hA : Measurable (fun z : Space × Space ↦ p z.1 ξ * q z.2 ξ) :=
    (hp.measurable.comp (measurable_fst.prodMk measurable_const)).mul
      (hq.measurable.comp (measurable_snd.prodMk measurable_const))
  have hD := (hT.comp (measurable_id.prodMk (measurable_const (a := ξ)))).sub hA
  have he (z : Space × Space) : weylPairPoissonAmplitude p q z ξ =
      Complex.I * (fderiv ℝ (p z.1) ξ z.2 * q z.2 ξ -
        p z.1 ξ * fderiv ℝ (q z.2) ξ z.1) := by unfold weylPairPoissonAmplitude; ring
  have he' (z : Space × Space) : weylPairPoissonAmplitude p q z ξ =
      (2 * Complex.I) * (weylPairTaylorAmplitude p q z ξ - p z.1 ξ * q z.2 ξ) := by
    rw [he, weylPairTaylorAmplitude, weylShiftCorrection, Complex.real_smul]
    change _ = (2 * Complex.I) * (_ + ((1 / 2 : ℝ) : ℂ) * _ - _)
    push_cast
    ring
  have hm' : Measurable (fun z : Space × Space ↦ weylPairPoissonAmplitude p q z ξ) := by
    simp_rw [he']
    exact hD.const_mul _
  refine ((hW.mul_prod hW).const_mul
    (hp.C₁ * hq.C₀ + hp.C₀ * hq.C₁)).mono'
      ((hphase.comp (measurable_fst.add measurable_snd)).aestronglyMeasurable.mul hm'.aestronglyMeasurable)
      (.of_forall fun z ↦ ?_)
  rw [norm_mul, norm_radianPhase, one_mul, he, norm_mul, Complex.norm_I, one_mul]
  exact (graph_join_reciprocal_pair_bounds hp hq hW₀ z ξ).2

private theorem graph_join_reciprocal_taylor_bound
    {p q : Space → Space → ℂ} (hp : WeylAmplitudeBounds p (-1)) (hq : WeylAmplitudeBounds q 1)
    {W : Space → ℝ} (hW₀ : ∀ z, 1 + ‖z‖ ≤ W z) (z : Space × Space) (ξ : Space) :
    ‖weylPairTaylorAmplitude p q z ξ‖ ≤
      (hp.C₀ * hq.C₀ + (hp.C₁ * hq.C₀ + hp.C₀ * hq.C₁)) * (W z.1 * W z.2) := by
  have hcoef  :
      0 ≤ hp.C₀ ∧ 0 ≤ hp.C₁ ∧ 0 ≤ hq.C₀ ∧ 0 ≤ hq.C₁ :=
    ⟨nonneg_of_le_bracket (hp.norm_le 0 0) (norm_nonneg _),
      nonneg_of_le_bracket (hp.norm_fderiv_le 0 0) (norm_nonneg _),
      nonneg_of_le_bracket (hq.norm_le 0 0) (norm_nonneg _),
      nonneg_of_le_bracket (hq.norm_fderiv_le 0 0) (norm_nonneg _)⟩
  have hpair  (z : Space × Space) (ξ : Space) :=
    graph_join_reciprocal_pair_bounds hp hq hW₀ z ξ
  obtain ⟨hp₀, hp₁, hq₀, hq₁⟩ := hcoef
  have hW' : 1 ≤ W z.1 * W z.2 :=
    one_le_mul_of_one_le_of_one_le (by linarith [hW₀ z.1, norm_nonneg z.1])
      (by linarith [hW₀ z.2, norm_nonneg z.2])
  unfold weylPairTaylorAmplitude weylShiftCorrection
  have h' : ‖(1 / 2 : ℝ) • (fderiv ℝ (p z.1) ξ z.2 * q z.2 ξ -
      p z.1 ξ * fderiv ℝ (q z.2) ξ z.1)‖ ≤
        (hp.C₁ * hq.C₀ + hp.C₀ * hq.C₁) * (W z.1 * W z.2) := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans (hpair z ξ).2
  exact ((norm_add_le _ _).trans (add_le_add ((hpair z ξ).1.trans
    (le_mul_of_one_le_right (mul_nonneg hp₀ hq₀) hW')) h')).trans_eq (by ring)

private theorem measurable_graph_join_reciprocal_taylor
    {p q : ℝ → Space → Space → ℂ}
    (hpm : Measurable (fun w : ℝ × Space × Space ↦ p w.1 w.2.1 w.2.2))
    (hqm : Measurable (fun w : ℝ × Space × Space ↦ q w.1 w.2.1 w.2.2))
    (hp : ∀ t, WeylAmplitudeBounds (p t) (-1)) (hq : ∀ t, WeylAmplitudeBounds (q t) 1) :
    Measurable (fun w : ℝ × (Space × Space) × Space ↦
      weylPairTaylorAmplitude (p w.1) (q w.1) w.2.1 w.2.2) := by
  let X₁ := ℝ × (Space × Space) × Space
  let mid₁ (w : X₁) := (w.1, w.2.1.1, w.2.2 + (1 / 2 : ℝ) • w.2.1.2)
  let mid₂ (w : X₁) := (w.1, w.2.1.2, w.2.2 - (1 / 2 : ℝ) • w.2.1.1)
  let ρ (w : (ℝ × Space) × Space) := (w.1.1, w.1.2, w.2)
  have hR := measurable_graph_join_weyl_pair_remainder (q := p) (f := q)
    (hpm.comp (by fun_prop : Measurable ρ)) (hqm.comp (by fun_prop : Measurable ρ))
    (fun t z ↦ ((hp t).contDiff z).differentiable (by norm_num))
    (fun t z ↦ ((hq t).contDiff z).differentiable (by norm_num))
  have hC := (hpm.comp (by fun_prop : Measurable mid₁)).mul (hqm.comp (by fun_prop : Measurable mid₂))
  convert hC.sub hR using 1
  funext w
  change _ = (p w.1 w.2.1.1 (w.2.2 + (1 / 2 : ℝ) • w.2.1.2) *
    q w.1 w.2.1.2 (w.2.2 - (1 / 2 : ℝ) • w.2.1.1)) -
      weylPairRemainderAmplitude (p w.1) (q w.1) w.2.1 w.2.2
  simp only [weylPairRemainderAmplitude, weylComposeAmplitude, sub_sub_cancel]

private theorem ae_graph_join_scaled_reciprocal_transfer
    {τ : Measure ℝ} [SFinite τ] {p q : ℝ → Space → Space → ℂ}
    (hp : ∀ t, WeylAmplitudeBounds (p t) (-1)) (hq : ∀ t, WeylAmplitudeBounds (q t) 1)
    (hpm : Measurable (fun w : ℝ × Space × Space ↦ p w.1 w.2.1 w.2.2))
    (hqm : Measurable (fun w : ℝ × Space × Space ↦ q w.1 w.2.1 w.2.2))
    (hpI : ∀ t : ℝ, ∀ ξ : Space, Integrable (fun z ↦ p t z ξ) highSignedShiftMeasure)
    (hqI : ∀ t : ℝ, ∀ ξ : Space, Integrable (fun z ↦ q t z ξ) highSignedShiftMeasure)
    (hrec : ∀ t y ξ, weylShiftSymbol highSignedShiftMeasure (p t) y ξ *
      weylShiftSymbol highSignedShiftMeasure (q t) y ξ = 1)
    (hbr : ∀ t y ξ, weylPairShiftSymbol highSignedShiftMeasure highSignedShiftMeasure
      (weylPairPoissonAmplitude (p t) (q t)) y ξ = 0)
    {u : FT → ℂ} (hu : Measurable u) (hu₂ : MemLp u 2 (τ.prod volume))
    (H V : ℝ → ℝ) :
    (fun w : FT ↦ (V w.1 : ℂ) • ((H w.1 ^ 2)⁻¹ •
      (weylFourierOp highSignedShiftMeasure (p w.1)
        (weylFourierOp highSignedShiftMeasure (q w.1) (fun y ↦ u (w.1, y))) w.2 - u w)))
      =ᵐ[τ.prod volume] fun w ↦ (V w.1 : ℂ) • ((H w.1 ^ 2)⁻¹ •
        weylPairIntegral highSignedShiftMeasure highSignedShiftMeasure
          (weylPairRemainderAmplitude (p w.1) (q w.1)) (fun y ↦ u (w.1, y)) w.2) := by
  let ν := highSignedShiftMeasure
  have hT := measurable_graph_join_reciprocal_taylor hpm hqm hp hq
  let W (z : Space) := weylPairMoment (-2) (-2) z
  have hW : Integrable W ν := integrable_graph_join_signed_reciprocal_moment
  have hpow : (6 : ℝ) + |(-2 : ℝ) - -2| + |-2| = (8 : ℕ) := by norm_num
  have hWe (z : Space) : W z = (2 * J z) ^ (8 : ℕ) := by
    unfold W
    rw [weylPairMoment, hpow, Real.rpow_natCast]
  have hWm : Measurable W := by
    change Measurable (fun z ↦ W z)
    simp_rw [hWe]
    exact ((lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.const_mul _).pow_const _
  have hW₀ (z : Space) : 1 + ‖z‖ ≤ W z := by
    have hz : 1 + ‖z‖ ≤ 2 * J z := by
      simpa only [two_mul] using add_le_add (one_le_japaneseBracket z) (norm_le_japaneseBracket z)
    refine hz.trans ?_
    have hbase : 1 ≤ 2 * J z := by linarith [one_le_japaneseBracket z]
    rw [hWe, ← Real.rpow_natCast]
    simpa only [Nat.cast_ofNat, Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hbase (by norm_num : (1 : ℝ) ≤ 8))
  let C (t : ℝ) := (hp t).C₀ * (hq t).C₀ +
    ((hp t).C₁ * (hq t).C₀ + (hp t).C₀ * (hq t).C₁)
  let E (t : ℝ) (z : Space × Space) := C t * (W z.1 * W z.2)
  have hAB (t : ℝ) (z : Space × Space) (ξ : Space) :
      ‖weylPairTaylorAmplitude (p t) (q t) z ξ‖ ≤ E t z :=
    graph_join_reciprocal_taylor_bound (hp t) (hq t) hW₀ z ξ
  have hphase (y : Space) : Measurable (radianPhase y) := by unfold radianPhase; fun_prop
  have hphaseI {a : Space → ℂ} (ha : Integrable a ν) (y : Space) :
      Integrable (fun z ↦ radianPhase y z * a z) ν := ha.norm.mono'
    ((hphase y).aestronglyMeasurable.mul ha.aestronglyMeasurable) (.of_forall fun z ↦ by
      rw [norm_mul, norm_radianPhase, one_mul])
  have hBI (t : ℝ) (y ξ : Space) :
      Integrable (fun z ↦ radianPhase y (z.1 + z.2) * weylPairPoissonAmplitude (p t) (q t) z ξ)
        (ν.prod ν) :=
    integrable_graph_join_reciprocal_poisson (hp t) (hq t) hW₀ hW
      (hT.comp (measurable_const.prodMk measurable_id)) y ξ
  exact ae_scaled_weyl_reciprocal_comp_joint (τ := τ) (V := fun t ↦ (V t : ℂ))
    (H := H) (μ := ν) (ν := ν) hu hu₂ hp hq hW hW hpm hqm hT
    (fun t ↦ measurable_const.mul ((hWm.comp measurable_fst).mul
      (hWm.comp measurable_snd))) (fun t ↦ (hW.mul_prod hW).const_mul (C t)) hAB
    (fun t y ξ ↦ hphaseI (hpI t ξ) y)
    (fun t y ξ ↦ hphaseI (hqI t ξ) y)
    hBI hrec hbr

/-- Factoring the physical rapid term through the angular metric
displacement leaves exactly the reciprocal Taylor remainder on the original
unweighted field. This equality holds with each test's time measure. -/
theorem ae_graph_join_rapid_reciprocal_transfer
    {τ : Measure ℝ} [SFinite τ]
    (b : ℝ → Fin 3 → Fin 3 → Space → ℝ) {K : Set Space} (hK : IsCompact K)
    (hb : ∀ t i j, ContDiff ℝ ∞ (b t i j))
    (hbm : ∀ i j, Measurable (fun w : FT ↦ b w.1 i j w.2))
    (hext : ∀ t i j y, y ∉ K → b t i j y = if i = j then 1 else 0)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hell : ∀ t y (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, b t i j y * (ξ i * ξ j))
    (hp : ∀ t, WeylAmplitudeBounds (graphJoinMetricSignedAmplitude (b t) true) (-1))
    (hq : ∀ t, WeylAmplitudeBounds (graphJoinMetricSignedAmplitude (b t) false) 1)
    {u : FT → ℂ} (hu : Measurable u) (hu₂ : MemLp u 2 (τ.prod volume))
    (H V : ℝ → ℝ) :
    let p t := graphJoinMetricSignedAmplitude (b t) true
    let q t := graphJoinMetricSignedAmplitude (b t) false
    let X t := weylFourierOp highSignedShiftMeasure (q t) (fun y ↦ u (t, y))
    (fun w : FT ↦ 2 * weylFourierOp highSignedShiftMeasure
      (graphJoinRapidReciprocalAmplitude (b w.1) (H w.1) (V w.1)) (X w.1) w.2 -
        ((V w.1 / H w.1 ^ 2 : ℝ) : ℂ) * u w) =ᵐ[τ.prod volume]
      fun w ↦ (V w.1 : ℂ) • ((H w.1 ^ 2)⁻¹ •
        weylPairIntegral highSignedShiftMeasure highSignedShiftMeasure
          (weylPairRemainderAmplitude (p w.1) (q w.1)) (fun y ↦ u (w.1, y)) w.2) := by
  intro p q X
  let ν := highSignedShiftMeasure
  have hpm := measurable_graph_join_metric_signed_amplitude_family b hbm true
  have hqm := measurable_graph_join_metric_signed_amplitude_family b hbm false
  have hs (t : ℝ) (y ξ : Space) := graph_join_metric_signed_symbol (b t) hK
    (hb t) (hext t) hκ (hell t) y ξ
  have hr (t : ℝ) (y ξ : Space) := graph_join_metric_signed_reciprocal_poisson (b t) hK
    (hb t) (hext t) hκ (hell t) (hp t) (hq t) y ξ
  have ha := ae_graph_join_scaled_reciprocal_transfer (τ := τ) hp hq hpm hqm
    (fun t ξ ↦ ((hs t 0 ξ).1 true).1) (fun t ξ ↦ ((hs t 0 ξ).1 false).1)
    (fun t y ξ ↦ by rw [mul_comm, (hs t y ξ).2]) hr hu hu₂ H V
  filter_upwards [ha] with w hw
  rw [weylFourierOp_graph_join_rapid_reciprocal]
  rw [← hw]
  simp only [smul_eq_mul, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_div, X]
  ring

/-- On the original cutoff carrier the difference between the rapid
metric insertion and the physical rapid potential tends strongly to zero. -/
theorem tendsto_graph_join_rapid_reciprocal_transfer
    (b : ℕ → ℝ → Fin 3 → Fin 3 → Space → ℝ) {K : Set Space} (hK : IsCompact K)
    (hb : ∀ n t i j, ContDiff ℝ ∞ (b n t i j))
    (hbm : ∀ n i j, Measurable (fun w : FT ↦ b n w.1 i j w.2))
    (hext : ∀ n t i j y, y ∉ K → b n t i j y = if i = j then 1 else 0)
    {κ : ℝ} (hκ : 0 ≤ κ)
    (hell : ∀ n t y (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, b n t i j y * (ξ i * ξ j))
    (hamp : ∀ inv : Bool, ∃ D ≥ (0 : ℝ), ∀ n t,
      ∃ B : WeylAmplitudeBounds (graphJoinMetricSignedAmplitude (b n t) inv) (if inv then -1 else 1),
        B.C₀ = D ∧ B.C₁ = D ∧ B.C₂ = D)
    (F : ℕ → AdjointProfiles 3 (2 * Real.pi)) {δ K₀ : ℝ}
    (hF : ∀ n, (F n).EnergyBounds δ 0 1 K₀) {k : ℕ → ℝ} (hk : ∀ n, 0 < k n)
    (v : ℕ → ScalarCoordinates 3 → ℂ)
    (hv : ∀ n, ContDiff ℝ ∞ (v n)) (hvc : ∀ n, HasCompactSupport (v n))
    (hv₀ : Tendsto (fun n ↦ scalarL2Norm (v n)) atTop (𝓝 0)) :
    let M := (volume : Measure ℝ).prod (volume : Measure Space)
    let H := fun n ↦ carrierScale (k n) δ
    let V := fun n ↦ (F n).V₀ δ (k n)
    let U := fun n (p : FT) ↦
      carrierP (fun a ↦ Real.smoothTransition (a - 1)) (H n p.1) p.2 • physicalCarrierAngularProfile (v n) p
    let X := fun n t ↦ weylFourierOp highSignedShiftMeasure (graphJoinMetricSignedAmplitude (b n t) false)
      (fun y ↦ U n (t, y))
    let E := fun n (p : FT) ↦ 2 * weylFourierOp highSignedShiftMeasure
      (graphJoinRapidReciprocalAmplitude (b n p.1) (H n p.1) (V n p.1)) (X n p.1) p.2 -
        ((V n p.1 / H n p.1 ^ 2 : ℝ) : ℂ) * U n p
    (∀ n, MemLp (E n) 2 M) ∧ Tendsto (fun n ↦ lpNorm (E n) 2 M) atTop (𝓝 0) := by
  intro M H V U X E
  obtain ⟨hp₀, _, hp⟩ := hamp true
  obtain ⟨hq₀, _, hq⟩ := hamp false
  have hB₁ (n : ℕ) (t : ℝ) : WeylAmplitudeBounds (graphJoinMetricSignedAmplitude (b n t) true) (-1) :=
    (hp n t).choose
  have hB₂ (n : ℕ) (t : ℝ) : WeylAmplitudeBounds (graphJoinMetricSignedAmplitude (b n t) false) 1 :=
    (hq n t).choose
  have hU (n : ℕ) : Measurable (U n) ∧ MemLp (U n) 2 M := by
    let χ := fun a : ℝ ↦ Real.smoothTransition (a - 1)
    have hχ : Measurable χ := Real.smoothTransition.continuous.measurable.comp (measurable_id.sub_const _)
    have hH : Measurable (H n) :=
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).const_mul _).measurable
    have hJ : Measurable (fun p : FT ↦ J p.2) :=
      (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.comp measurable_snd
    have hc := hχ.comp ((hH.comp measurable_fst).mul hJ)
    have hum : Measurable (physicalCarrierAngularProfile (v n)) :=
      ((measurable_scalarSpatialFourier (hv n).continuous).comp adjointAngularCoordinates.symm.measurable).const_smul _
    have hν : (volume : Measure FT) = M := Measure.volume_eq_prod ℝ Space
    have e := physicalCarrierAngularProfile_weight (v n) (fun _ _ ↦ 1)
    simp only [one_smul, hν] at e
    have hu := e.1.mpr (hν ▸ memLp_scalarSpatialFourier_test (hv n) (hvc n))
    refine ⟨hc.smul hum, hu.mono (hc.smul hum).aestronglyMeasurable (.of_forall fun p ↦ ?_)⟩
    change ‖χ (H n p.1 * J p.2) • physicalCarrierAngularProfile (v n) p‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)
  have hE (n : ℕ) := ae_graph_join_rapid_reciprocal_transfer (b n) hK (hb n) (hbm n) (hext n)
    hκ (hell n) (hB₁ n) (hB₂ n) (hU n).1 (hU n).2 (H n) (V n)
  obtain ⟨hR, hR₀⟩ := tendsto_graph_join_realized_reciprocal_remainder b hbm hamp F hF hk v hv hvc hv₀
  refine ⟨fun n ↦ (hR n).2.ae_eq (hE n).symm, hR₀.congr fun n ↦ ?_⟩
  exact congrArg ENNReal.toReal (eLpNorm_congr_ae (hE n).symm)

/-- The exactly synthesized rapid insertion gives the physical second
row after multiplication by two, on the original metric displacement. -/
theorem ae_hasDerivAt_graph_join_rapid_signed_slice
    {z₁ z₂ : ℝ → Space → ℂ} {t c H V : ℝ}
    (b : Fin 3 → Fin 3 → Space → ℝ)
    {D : Space → Space → ℂ} {R F₁ F₂ : Space → ℂ}
    (hd₁ : ∀ x, DifferentiableAt ℝ (fun s ↦ z₁ s x) t)
    (hd₂ : ∀ x, DifferentiableAt ℝ (fun s ↦ z₂ s x) t)
    (he₁ : ∀ᵐ x ∂(volume : Measure Space), deriv (fun s ↦ z₁ s x) t =
      weylFourierOp highSignedShiftMeasure (graphJoinMetricSignedAmplitude b false) (z₂ t) x -
        Complex.I * weylFourierOp highSignedShiftMeasure D (z₁ t) x + R x + F₁ x)
    (he₂ : ∀ᵐ x ∂(volume : Measure Space), deriv (fun s ↦ z₂ s x) t =
      -weylFourierOp highSignedShiftMeasure (graphJoinMetricSignedAmplitude b false) (z₁ t) x -
        ((V / H ^ 2 : ℝ) : ℂ) *
          weylFourierOp highSignedShiftMeasure (graphJoinMetricSignedAmplitude b true) (z₁ t) x -
        Complex.I * weylFourierOp highSignedShiftMeasure D (z₂ t) x - (2 * (c : ℂ)) * z₂ t x + F₂ x)
    (hF : ∀ i : Fin 2, ∀ᵐ x ∂(volume : Measure Space),
      Integrable (fun z ↦ graphJoinMetricSignedAmplitude b false z (x - (1 / 2 : ℝ) • z) *
        (if i = 0 then z₁ else z₂) t (x - z)) highSignedShiftMeasure)
    (hD : ∀ i : Fin 2, ∀ᵐ x ∂(volume : Measure Space),
      Integrable (fun z ↦ D z (x - (1 / 2 : ℝ) • z) *
        (if i = 0 then z₁ else z₂) t (x - z)) highSignedShiftMeasure)
    (other : Bool) :
    let sign := if other then highSignPlus else highSignMinus
    let Y (x : Space) := sign (z₁ t x) (z₂ t x)
    let W (x : Space) := (if other then highSignMinus else highSignPlus) (z₁ t x) (z₂ t x)
    let L (x : Space) := (1 / 2 : ℂ) * R x - (c : ℂ) * (Y x - W x) + sign (F₁ x) (F₂ x)
    ∀ᵐ x ∂(volume : Measure Space),
      HasDerivAt (fun s ↦ sign (z₁ s x) (z₂ s x))
        (highCrossRadianRate highSignedShiftMeasure (graphJoinMetricSignedAmplitude b false)
          D (graphJoinRapidReciprocalAmplitude b H V) other Y W L x) t := by
  exact ae_hasDerivAt_high_physical_signed_slice hd₁ hd₂ he₁
    (he₂.mono fun x hx ↦ by rw [weylFourierOp_graph_join_rapid_reciprocal]; exact hx)
    (by simpa using hF 0) (by simpa using hF 1)
    (by simpa using hD 0) (by simpa using hD 1) other

end NLW
