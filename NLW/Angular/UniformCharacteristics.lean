module

public import NLW.Angular.BurgersJacobian
public import NLW.Angular.ForcedWave

import NLW.Angular.CharacteristicJets
import NLW.Angular.IncidentComposition
import NLW.Angular.LabelComposition
import NLW.Angular.LabelInverse
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.NormNum

/-! # Common characteristic jet bounds on varying radial slabs

The bounds are chosen from a single sequence of envelope jet majorants before
the envelope or the left endpoint of its slab is chosen.
-/

public section

open Set
open scoped BigOperators ContDiff

namespace NLW

local notation "Labels" => ℝ × (ℝ × ℝ) × ℝ
local notation "Slab[" a "]" => (Set.prod (Ici a) (univ : Set ((ℝ × ℝ) × ℝ)))

private noncomputable def radial : Labels →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ ((ℝ × ℝ) × ℝ)

private noncomputable def spatial : Labels →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ ((ℝ × ℝ) × ℝ))

private noncomputable def angular : Labels →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ ((ℝ × ℝ) × ℝ))

private theorem uniqueDiffOn_radial_slab (a : ℝ) : UniqueDiffOn ℝ Slab[a] :=
  (uniqueDiffOn_Ici a).prod uniqueDiffOn_univ

private theorem norm_affine_jet_le
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Labels →L[ℝ] F) (c : F) {m : ℕ} (hm : 0 < m) (p : Labels) :
    ‖iteratedFDeriv ℝ m (fun q ↦ L q + c) p‖ ≤ ‖L‖ := by
  rw [iteratedFDeriv_add_const_apply hm c]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [← norm_iteratedFDeriv_fderiv]
  have hL : fderiv ℝ (fun q ↦ L q) = fun _ ↦ L := funext fun _ ↦ L.fderiv
  rw [hL]
  cases j with
  | zero => rw [norm_iteratedFDeriv_zero]
  | succ j =>
    rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
    exact norm_nonneg _

private theorem norm_comp_affine_jet_le
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → ℝ}
    (L : Labels →L[ℝ] F) (c : F) (hf : ContDiff ℝ ∞ f)
    (m : ℕ) (p : Labels) {C : ℝ} (hC : ‖iteratedFDeriv ℝ m f (L p + c)‖ ≤ C) :
    ‖iteratedFDeriv ℝ m (fun q ↦ f (L q + c)) p‖ ≤ C * ‖L‖ ^ m := by
  let g : F → ℝ := fun z ↦ f (z + c)
  have hg : ContDiff ℝ ∞ g := hf.comp (contDiff_id.add contDiff_const)
  change ‖iteratedFDeriv ℝ m (g ∘ L) p‖ ≤ _
  rw [L.iteratedFDeriv_comp_right hg p (by simp)]
  calc
    _ ≤ ‖iteratedFDeriv ℝ m g (L p)‖ * ‖L‖ ^ m := by
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (iteratedFDeriv ℝ m g (L p)).norm_compContinuousLinearMap_le (fun _ ↦ L)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (pow_nonneg (norm_nonneg _) _)
      dsimp only [g]
      rwa [iteratedFDeriv_comp_add_right]

private theorem norm_mul_jet_le {f g : Labels → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (m : ℕ) (p : Labels)
    (U V : ℕ → ℝ) (hU : ∀ j, 0 ≤ U j)
    (hF : ∀ j, ‖iteratedFDeriv ℝ j f p‖ ≤ U j)
    (hG : ∀ j, ‖iteratedFDeriv ℝ j g p‖ ≤ V j) :
    ‖iteratedFDeriv ℝ m (fun q ↦ f q * g q) p‖ ≤
      ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * U j * V (m - j) :=
  (norm_iteratedFDeriv_mul_le hf hg p (by simp)).trans
    (Finset.sum_le_sum fun j _ ↦
      mul_le_mul (mul_le_mul_of_nonneg_left (hF j) (Nat.cast_nonneg _)) (hG (m - j))
        (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hU j)))

private theorem norm_comp_jet_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → ℝ} {g : Labels → F} {p : Labels}
    (hf : ContDiffAt ℝ ∞ f (g p)) (hg : ContDiffAt ℝ ∞ g p)
    (m : ℕ) (U V : ℕ → ℝ)
    (hU : ∀ j, 0 ≤ U j)
    (hF : ∀ j, (0 < m → 0 < j) → ‖iteratedFDeriv ℝ j f (g p)‖ ≤ U j)
    (hG : ∀ j, 0 < j → ‖iteratedFDeriv ℝ j g p‖ ≤ V j) :
    ‖iteratedFDeriv ℝ m (f ∘ g) p‖ ≤
      ∑ c : OrderedFinpartition m, U c.length * ∏ j : Fin c.length, V (c.partSize j) := by
  have h := norm_iteratedFDerivWithin_comp_le_sum_orderedFinpartition
    (n := m) ((hf.of_le (by simp)).contDiffWithinAt (s := univ))
    ((hg.of_le (by simp)).contDiffWithinAt (s := univ))
    uniqueDiffOn_univ uniqueDiffOn_univ (mem_univ p) (mapsTo_univ g univ)
  simp only [iteratedFDerivWithin_univ] at h
  exact h.trans (Finset.sum_le_sum fun c _ ↦
    mul_le_mul (hF _ c.length_pos)
      (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ hG _ (c.partSize_pos j)))
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (hU _))

private theorem exists_bound_burg_parameter_jet
    {b n : ℝ} (hb : 0 < b) (B : ℕ → ℝ)
    (L : Labels →L[ℝ] (ℝ × ℝ)) (c : ℝ × ℝ) :
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧
      ∀ A : ℝ × ℝ → ℝ, ContDiff ℝ ∞ A →
        (∀ j y, ‖iteratedFDeriv ℝ j A y‖ ≤ B j) →
        ∀ j (p : Labels), (1 / 2 : ℝ) ≤ p.1 →
          ‖iteratedFDeriv ℝ j (fun q ↦ n * A (L q + c) * burgIntegral b q.1) p‖ ≤ C j := by
  choose I hI hIJet using exists_bound_iteratedFDeriv_burgIntegral_comp radial (1 / 2) hb
  let M := fun j ↦ ‖n‖ * (max 0 (B j) * ‖L‖ ^ j)
  have hM (j : ℕ) : 0 ≤ M j := by
    exact mul_nonneg (norm_nonneg _) (mul_nonneg (le_max_left _ _) (pow_nonneg (norm_nonneg _) _))
  refine ⟨fun m ↦ ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * M j * I (m - j),
    fun m ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hM j)) (hI _), ?_⟩
  intro A hA hAJet m p hp
  let f : Labels → ℝ := fun q ↦ A (L q + c)
  have hf : ContDiff ℝ ∞ f := hA.comp (L.contDiff.add contDiff_const)
  apply norm_mul_jet_le (contDiff_const.mul hf)
    ((contDiff_burgIntegral b).comp radial.contDiff) m p M I hM _ (fun j ↦ hIJet j p hp)
  intro j
  change ‖iteratedFDeriv ℝ j (fun q ↦ n • f q) p‖ ≤ M j
  rw [iteratedFDeriv_const_smul_apply' (hf.contDiffAt.of_le (by simp)), norm_smul]
  exact mul_le_mul_of_nonneg_left
    (norm_comp_affine_jet_le L c hA j p ((hAJet j _).trans (le_max_right _ _)))
    (norm_nonneg _)

private theorem exists_bound_burg_angle_term_jet
    {b n : ℝ} (hb : 0 < b) (B : ℕ → ℝ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgJet : ∀ j z, |iteratedDeriv j g z| ≤ 1) :
    ∃ C : ℕ → ℝ, (∀ j, 0 ≤ C j) ∧
      ∀ A : ℝ × ℝ → ℝ, ContDiff ℝ ∞ A →
        (∀ j y, ‖iteratedFDeriv ℝ j A y‖ ≤ B j) →
        ∀ j (p : Labels), (1 / 2 : ℝ) ≤ p.1 →
          ‖iteratedFDeriv ℝ j (fun q : Labels ↦ n * A q.2.1 * burgIntegral b q.1 * g q.2.2) p‖
            ≤ C j := by
  obtain ⟨U, hU, hUJet⟩ := exists_bound_burg_parameter_jet (n := n) hb B spatial 0
  let V := fun j ↦ ‖angular‖ ^ j
  refine ⟨fun m ↦ ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * U j * V (m - j),
    fun m ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hU j)) (pow_nonneg (norm_nonneg _) _), ?_⟩
  intro A hA hAJet m p hp
  have hparam : ContDiff ℝ ∞ (fun q : Labels ↦ n * A q.2.1 * burgIntegral b q.1) :=
    (contDiff_const.mul (hA.comp spatial.contDiff)).mul
      ((contDiff_burgIntegral b).comp radial.contDiff)
  apply norm_mul_jet_le hparam (hg.comp angular.contDiff) m p U V hU
  · intro j
    change ‖iteratedFDeriv ℝ j (fun q ↦ n * A (spatial q) * burgIntegral b q.1) p‖ ≤ U j
    simpa only [add_zero] using hUJet A hA hAJet j p hp
  · intro j
    have h := norm_comp_affine_jet_le angular 0 hg j p (C := 1) (by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
      exact hgJet j _)
    change ‖iteratedFDeriv ℝ j (fun q ↦ g (angular q)) p‖ ≤ ‖angular‖ ^ j
    simpa only [add_zero, one_mul] using h

/-- Every positive-order jet of the Burgers characteristic has a common
bound for envelopes with the given jet majorants and for slabs starting at or above one half. -/
theorem exists_uniform_bound_iteratedFDerivWithin_burgCharacteristic
    {b n : ℝ} (hb : 0 < b) (v : ℝ × ℝ) (B : ℕ → ℝ) (m : ℕ) (hm : 0 < m) :
    ∃ C ≥ (0 : ℝ), ∀ (a : ℝ) (A : ℝ × ℝ → ℝ), 1 / 2 ≤ a →
      ContDiff ℝ ∞ A → (∀ j y, ‖iteratedFDeriv ℝ j A y‖ ≤ B j) →
      ∀ p ∈ Slab[a],
        ‖iteratedFDerivWithin ℝ m
          (fun q : Labels ↦ burgCharacteristic b n (A q.2.1) v q.2.1 q.2.2 q.1)
          Slab[a] p‖ ≤ C := by
  obtain ⟨U, _, hUJet⟩ := exists_bound_burg_angle_term_jet (n := n) hb B
    Real.contDiff_cos Real.abs_iteratedDeriv_cos_le_one
  let L : Labels →L[ℝ] (ℝ × ℝ) := spatial + radial.smulRight v
  refine ⟨max ‖radial‖ (max ‖L‖ (‖angular‖ + U m)),
    (norm_nonneg _).trans (le_max_left _ _), ?_⟩
  intro a A ha hA hAJet p hp
  let δ : Labels → ℝ := fun q ↦ n * A q.2.1 * burgIntegral b q.1 * Real.cos q.2.2
  have hδ : ContDiff ℝ ∞ δ :=
    ((contDiff_const.mul (hA.comp spatial.contDiff)).mul
      ((contDiff_burgIntegral b).comp radial.contDiff)).mul
      (Real.contDiff_cos.comp angular.contDiff)
  have hfoot (q : Labels) : L q + (-v) = q.2.1 + (q.1 - 1) • v := by
    change q.2.1 + q.1 • v + -v = _
    rw [sub_smul, one_smul, sub_eq_add_neg, add_assoc]
  have hF : (fun q : Labels ↦ burgCharacteristic b n (A q.2.1) v q.2.1 q.2.2 q.1) =
      fun q ↦ (radial q, L q + (-v), angular q + δ q) := by
    funext q
    rw [hfoot]
    rfl
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_radial_slab a)
    ((contDiff_burgCharacteristic_labels hA).contDiffAt.of_le (by simp)) hp, hF]
  have ht : ContDiffAt ℝ ∞ (fun q ↦ radial q) p := radial.contDiff.contDiffAt
  have hy : ContDiffAt ℝ ∞ (fun q ↦ L q + (-v)) p :=
    (L.contDiff.add contDiff_const).contDiffAt
  have hz : ContDiffAt ℝ ∞ (fun q ↦ angular q + δ q) p :=
    (angular.contDiff.add hδ).contDiffAt
  rw [iteratedFDeriv_prodMk ht (hy.prodMk hz) (by simp),
    iteratedFDeriv_prodMk hy hz (by simp),
    ContinuousMultilinearMap.opNorm_prod, ContinuousMultilinearMap.opNorm_prod]
  refine max_le_max ?_ (max_le_max (norm_affine_jet_le L (-v) hm p) ?_)
  · simpa only [add_zero] using norm_affine_jet_le radial 0 hm p
  · change ‖iteratedFDeriv ℝ m ((fun q ↦ angular q) + δ) p‖ ≤ _
    rw [iteratedFDeriv_add_apply (i := m) angular.contDiff.contDiffAt
      (hδ.contDiffAt.of_le (by simp))]
    exact (norm_add_le _ _).trans (add_le_add
      (by simpa only [add_zero] using norm_affine_jet_le angular 0 hm p)
      (hUJet A hA hAJet m p (ha.trans hp.1)))

/-- Under the quarter-strip condition, all reciprocal Jacobian jets have a common
bound determined by the envelope jet majorants and the fixed Burgers coefficients.
This includes the reciprocal itself and the jets at the left endpoint of each slab. -/
theorem exists_uniform_bound_iteratedFDerivWithin_inv_burgJacobian
    {b n : ℝ} (hb : 0 < b) (B : ℕ → ℝ) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (a : ℝ) (A : ℝ × ℝ → ℝ), 1 / 2 ≤ a →
      ContDiff ℝ ∞ A → (∀ j y, ‖iteratedFDeriv ℝ j A y‖ ≤ B j) →
      (∀ t ≥ a, ∀ y, |n * A y * burgIntegral b t| ≤ 1 / 4) →
      ∀ p ∈ Slab[a],
        ‖iteratedFDerivWithin ℝ m
          (fun q : Labels ↦ (burgJacobian b n (A q.2.1) q.2.2 q.1)⁻¹)
          Slab[a] p‖ ≤ C := by
  let K := Icc (3 / 4 : ℝ) (5 / 4)
  have hinv (x : ℝ) (hx : x ∈ K) : ContDiffAt ℝ ∞ (Inv.inv : ℝ → ℝ) x :=
    contDiffAt_inv ℝ ((by norm_num : (0 : ℝ) < 3 / 4).trans_le hx.1).ne'
  have hInvJet (j : ℕ) : ∃ C ≥ (0 : ℝ), ∀ x ∈ K,
      ‖iteratedFDeriv ℝ j (Inv.inv : ℝ → ℝ) x‖ ≤ C := by
    have hK : IsCompact K := isCompact_Icc
    have hc : ContinuousOn (iteratedFDeriv ℝ j (Inv.inv : ℝ → ℝ)) K :=
      fun x hx ↦ ((hinv x hx).continuousAt_iteratedFDeriv (by simp)).continuousWithinAt
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc
    exact ⟨max 0 C, le_max_left _ _, fun x hx ↦ (hC x hx).trans (le_max_right _ _)⟩
  choose U hU hUJet using hInvJet
  obtain ⟨D, hD, hDJet⟩ := exists_bound_burg_angle_term_jet (n := n) hb B
    Real.contDiff_sin Real.abs_iteratedDeriv_sin_le_one
  let V := fun j ↦ 1 + D j
  refine ⟨∑ c : OrderedFinpartition m, U c.length * ∏ j : Fin c.length, V (c.partSize j),
    Finset.sum_nonneg fun c _ ↦ mul_nonneg (hU _) (Finset.prod_nonneg fun j _ ↦
      add_nonneg zero_le_one (hD _)), ?_⟩
  intro a A ha hA hAJet hstrip p hp
  let J : Labels → ℝ := fun q ↦ burgJacobian b n (A q.2.1) q.2.2 q.1
  have hJ : ContDiff ℝ ∞ J := contDiff_burgJacobian_labels hA
  have hJK : J p ∈ K := burgJacobian_mem_Icc_of_abs_le_quarter (hstrip p.1 hp.1 p.2.1)
  have hrecip := (hinv (J p) hJK).comp p hJ.contDiffAt
  change ‖iteratedFDerivWithin ℝ m ((Inv.inv : ℝ → ℝ) ∘ J) Slab[a] p‖ ≤ _
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_radial_slab a)
    (hrecip.of_le (by simp)) hp]
  apply norm_comp_jet_le (hinv (J p) hJK) hJ.contDiffAt m U V hU (fun j _ ↦ hUJet j _ hJK)
  intro j _
  let δ : Labels → ℝ := fun q ↦ n * A q.2.1 * burgIntegral b q.1 * Real.sin q.2.2
  have hδ : ContDiff ℝ ∞ δ :=
    ((contDiff_const.mul (hA.comp spatial.contDiff)).mul
      ((contDiff_burgIntegral b).comp radial.contDiff)).mul
      (Real.contDiff_sin.comp angular.contDiff)
  change ‖iteratedFDeriv ℝ j ((fun _ : Labels ↦ (1 : ℝ)) - δ) p‖ ≤ 1 + D j
  rw [iteratedFDeriv_sub_apply contDiffAt_const (hδ.contDiffAt.of_le (by simp))]
  have hone : ‖iteratedFDeriv ℝ j (fun _ : Labels ↦ (1 : ℝ)) p‖ ≤ 1 := by
    cases j with
    | zero => simp only [norm_iteratedFDeriv_zero, norm_one, le_refl]
    | succ j => simp only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero, zero_le_one]
  exact (norm_sub_le _ _).trans (add_le_add hone (hDJet A hA hAJet j p (ha.trans hp.1)))

/-- Under the quarter-strip condition, every positive-order jet of the
time-preserving inverse label has a common bound across all envelopes with
the given jet majorants and all their radial slabs starting at or above one half. -/
theorem exists_uniform_bound_iteratedFDerivWithin_burgCharacteristicLabel_with_time
    {b n : ℝ} (hb : 0 < b) (v : ℝ × ℝ) (B : ℕ → ℝ) (m : ℕ) (hm : 0 < m) :
    ∃ C ≥ (0 : ℝ), ∀ (a : ℝ) (A : ℝ × ℝ → ℝ), 1 / 2 ≤ a →
      ContDiff ℝ ∞ A → (∀ j y, ‖iteratedFDeriv ℝ j A y‖ ≤ B j) →
      (∀ t ≥ a, ∀ y, |n * A y * burgIntegral b t| ≤ 1 / 4) →
      ∀ p ∈ Slab[a],
        ‖iteratedFDerivWithin ℝ m
          (fun q : Labels ↦ (q.1, burgCharacteristicLabel b n v A q))
          Slab[a] p‖ ≤ C := by
  let L : Labels →L[ℝ] (ℝ × ℝ) := spatial - radial.smulRight v
  obtain ⟨D, _, hDJet⟩ := exists_bound_burg_parameter_jet (n := n) hb B L v
  choose W hW hWJet using
    fun j : ℕ ↦ exists_bound_iteratedFDeriv_burg_inverse (j + 1) (Nat.succ_pos j)
  let U := fun j ↦ W (j - 1)
  let V := fun j ↦ max (D j) ‖angular‖
  let C := ∑ c : OrderedFinpartition m, U c.length * ∏ j : Fin c.length, V (c.partSize j)
  refine ⟨max ‖radial‖ (max ‖L‖ C), (norm_nonneg _).trans (le_max_left _ _), ?_⟩
  intro a A ha hA hAJet hstrip p hp
  let foot : Labels → ℝ × ℝ := fun q ↦ L q + v
  have hfoot (q : Labels) : foot q = q.2.1 - (q.1 - 1) • v := by
    change q.2.1 - q.1 • v + v = _
    rw [sub_smul, one_smul]
    simp only [sub_eq_add_neg, neg_add_rev, neg_neg]
    ac_rfl
  let u : Labels → ℝ := fun q ↦ n * A (foot q) * burgIntegral b q.1
  let arg : Labels → ℝ × ℝ := fun q ↦ (u q, angular q)
  have hfootSmooth : ContDiff ℝ ∞ foot := L.contDiff.add contDiff_const
  have hu : ContDiff ℝ ∞ u :=
    (contDiff_const.mul (hA.comp hfootSmooth)).mul
      ((contDiff_burgIntegral b).comp radial.contDiff)
  have harg : ContDiff ℝ ∞ arg := hu.prodMk angular.contDiff
  have hquarter : |(arg p).1| ≤ 1 / 4 := by
    change |n * A (foot p) * burgIntegral b p.1| ≤ 1 / 4
    exact hstrip p.1 hp.1 (foot p)
  have hinv := cont_diff_at_burg_inverse (hquarter.trans_lt (by norm_num))
  have hangle := hinv.comp p harg.contDiffAt
  have hangleJet : ‖iteratedFDeriv ℝ m (burgInverse ∘ arg) p‖ ≤ C := by
    apply norm_comp_jet_le hinv harg.contDiffAt m U V (fun j ↦ hW (j - 1))
    · intro j hj
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (hj hm).ne'
      exact hWJet k _ hquarter
    · intro j hj
      change ‖iteratedFDeriv ℝ j (fun q ↦ (u q, angular q)) p‖ ≤ _
      rw [iteratedFDeriv_prodMk hu.contDiffAt angular.contDiff.contDiffAt (by simp),
        ContinuousMultilinearMap.opNorm_prod]
      exact max_le_max (hDJet A hA hAJet j p (ha.trans hp.1))
        (by simpa only [add_zero] using norm_affine_jet_le angular 0 hj p)
  have hlabel :
      (fun q : Labels ↦ (q.1, burgCharacteristicLabel b n v A q)) =
      fun q ↦ (radial q, (foot q, (burgInverse ∘ arg) q)) := by
    funext q
    simp only [burgCharacteristicLabel, Function.comp_apply, arg, u, hfoot]
    rfl
  have ht : ContDiffAt ℝ ∞ (fun q ↦ radial q) p := radial.contDiff.contDiffAt
  have hy := hfootSmooth.contDiffAt (x := p)
  rw [hlabel, iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_radial_slab a)
    ((ht.prodMk (hy.prodMk hangle)).of_le (by simp)) hp,
    iteratedFDeriv_prodMk ht (hy.prodMk hangle) (by simp),
    iteratedFDeriv_prodMk hy hangle (by simp),
    ContinuousMultilinearMap.opNorm_prod, ContinuousMultilinearMap.opNorm_prod]
  exact max_le_max (by simpa only [add_zero] using norm_affine_jet_le radial 0 hm p)
    (max_le_max (norm_affine_jet_le L v hm p) hangleJet)

end NLW
