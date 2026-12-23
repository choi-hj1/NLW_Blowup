module

public import NLW.Angular.BurgersJacobian

import NLW.Angular.IncidentComposition
import NLW.Angular.LabelComposition
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Uniform mixed jets of Burgers characteristics and angular Jacobians

The characteristic is an affine translation plus an angular correction with bounded jets.
The noncrossing estimate places the Jacobian in a compact positive interval.
-/

public section

open Set
open scoped ContDiff

namespace NLW

local notation "Labels" => ℝ × (ℝ × ℝ) × ℝ
local notation "Slab[" k "]" => Set.prod (Ici k) (univ : Set ((ℝ × ℝ) × ℝ))

private theorem uniqueDiffOn_slab (κ₀ : ℝ) : UniqueDiffOn ℝ Slab[κ₀] :=
  (uniqueDiffOn_Ici κ₀).prod uniqueDiffOn_univ

private noncomputable def radialCLM : Labels →L[ℝ] ℝ :=
  ContinuousLinearMap.fst ℝ ℝ ((ℝ × ℝ) × ℝ)

private noncomputable def spatialCLM : Labels →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ ((ℝ × ℝ) × ℝ))

private noncomputable def angleCLM : Labels →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp
    (ContinuousLinearMap.snd ℝ ℝ ((ℝ × ℝ) × ℝ))

private theorem bound_comp_clm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → ℝ} (L : Labels →L[ℝ] F) (hf : ContDiff ℝ ∞ f)
    (m : ℕ) {C : ℝ} (hC : ∀ x, ‖iteratedFDeriv ℝ m f x‖ ≤ C) (p : Labels) :
    ‖iteratedFDeriv ℝ m (f ∘ L) p‖ ≤ C * ‖L‖ ^ m := by
  rw [L.iteratedFDeriv_comp_right hf p (by simp)]
  calc
    _ ≤ ‖iteratedFDeriv ℝ m f (L p)‖ * ‖L‖ ^ m := by
      simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
        (iteratedFDeriv ℝ m f (L p)).norm_compContinuousLinearMap_le (fun _ ↦ L)
    _ ≤ _ := mul_le_mul_of_nonneg_right (hC _) (pow_nonneg (norm_nonneg _) _)

private theorem bound_mul {s : Set Labels} {f g : Labels → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hfJet : ∀ m : ℕ, ∃ C ≥ (0 : ℝ), ∀ p ∈ s, ‖iteratedFDeriv ℝ m f p‖ ≤ C)
    (hgJet : ∀ m : ℕ, ∃ C ≥ (0 : ℝ), ∀ p ∈ s, ‖iteratedFDeriv ℝ m g p‖ ≤ C) :
    ∀ m : ℕ, ∃ C ≥ (0 : ℝ), ∀ p ∈ s,
      ‖iteratedFDeriv ℝ m (fun q ↦ f q * g q) p‖ ≤ C := by
  simpa only [mul_one] using
    (exists_bound_iteratedFDeriv_mul_of_weight (s := s) (w := fun _ ↦ 1)
      isOpen_univ (subset_univ s) hf.contDiffOn hg.contDiffOn
      (fun _ _ ↦ zero_le_one) (by simpa only [mul_one] using hfJet) hgJet)

private theorem bound_angle_term {κ₀ b n : ℝ} (hb : 0 < b) {a : (ℝ × ℝ) → ℝ}
    (ha : ContDiff ℝ ∞ a)
    (haJet : ∀ m : ℕ, ∃ C ≥ (0 : ℝ), ∀ y, ‖iteratedFDeriv ℝ m a y‖ ≤ C)
    {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgJet : ∀ m : ℕ, ∀ z, |iteratedDeriv m g z| ≤ 1) :
    ∀ m : ℕ, ∃ C ≥ (0 : ℝ), ∀ p : Labels, p ∈ Slab[κ₀] →
      ‖iteratedFDeriv ℝ m
        (fun q : Labels ↦ n * a q.2.1 * burgIntegral b q.1 * g q.2.2) p‖ ≤ C := by
  let A : Labels → ℝ := a ∘ spatialCLM
  let I : Labels → ℝ := burgIntegral b ∘ radialCLM
  let G : Labels → ℝ := g ∘ angleCLM
  have hA : ContDiff ℝ ∞ A := ha.comp spatialCLM.contDiff
  have hI : ContDiff ℝ ∞ I := (contDiff_burgIntegral b).comp radialCLM.contDiff
  have hG : ContDiff ℝ ∞ G := hg.comp angleCLM.contDiff
  have hNA : ContDiff ℝ ∞ (fun p ↦ n * A p) := contDiff_const.mul hA
  have hNAJet (m : ℕ) : ∃ C ≥ (0 : ℝ), ∀ p ∈ Slab[κ₀],
      ‖iteratedFDeriv ℝ m (fun q ↦ n * A q) p‖ ≤ C := by
    obtain ⟨C, hC, hbound⟩ := haJet m
    refine ⟨‖n‖ * (C * ‖spatialCLM‖ ^ m), by positivity, ?_⟩
    intro p _
    change ‖iteratedFDeriv ℝ m (fun q ↦ n • A q) p‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' (hA.contDiffAt.of_le (by simp)), norm_smul]
    exact mul_le_mul_of_nonneg_left (bound_comp_clm spatialCLM ha m hbound p) (norm_nonneg n)
  have hIJet (m : ℕ) : ∃ C ≥ (0 : ℝ), ∀ p ∈ Slab[κ₀],
      ‖iteratedFDeriv ℝ m I p‖ ≤ C := by
    obtain ⟨C, hC, hbound⟩ := exists_bound_iteratedFDeriv_burgIntegral_comp radialCLM κ₀ hb m
    exact ⟨C, hC, fun p hp ↦ hbound p hp.1⟩
  have hGJet (m : ℕ) : ∃ C ≥ (0 : ℝ), ∀ p ∈ Slab[κ₀],
      ‖iteratedFDeriv ℝ m G p‖ ≤ C := by
    refine ⟨1 * ‖angleCLM‖ ^ m, by positivity, fun p _ ↦ ?_⟩
    apply bound_comp_clm angleCLM hg m _ p
    intro z
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    exact hgJet m z
  exact bound_mul (hNA.mul hI) hG (bound_mul hNA hI hNAJet hIJet) hGJet

/-- The joint Burgers characteristic is smooth in the radial, spatial, and angular labels. -/
theorem contDiff_burgCharacteristic_labels {b n : ℝ} {v : ℝ × ℝ} {a : (ℝ × ℝ) → ℝ}
    (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (fun p : Labels ↦ burgCharacteristic b n (a p.2.1) v p.2.1 p.2.2 p.1) := by
  simp only [burgCharacteristic]
  have hI : ContDiff ℝ ∞ (fun p : Labels ↦ burgIntegral b p.1) :=
    (contDiff_burgIntegral b).comp contDiff_fst
  fun_prop

/-- The joint Burgers characteristic preserves the radial slab. -/
theorem mapsTo_burgCharacteristic_labels (κ₀ b n : ℝ) (v : ℝ × ℝ) (a : (ℝ × ℝ) → ℝ) :
    MapsTo (fun p : Labels ↦ burgCharacteristic b n (a p.2.1) v p.2.1 p.2.2 p.1)
      Slab[κ₀] Slab[κ₀] :=
  fun _ hp ↦ ⟨hp.1, mem_univ _⟩

/-- Every positive-order within jet of the characteristic is uniformly bounded
on the radial slab, including at its left endpoint. -/
theorem exists_bound_iteratedFDerivWithin_burgCharacteristic
    {κ₀ b n : ℝ} (hb : 0 < b) (v : ℝ × ℝ) {a : (ℝ × ℝ) → ℝ} (ha : ContDiff ℝ ∞ a)
    (haJet : ∀ m : ℕ, ∃ C ≥ (0 : ℝ), ∀ y, ‖iteratedFDeriv ℝ m a y‖ ≤ C) :
    ∀ m : ℕ, 0 < m → ∃ C ≥ (0 : ℝ), ∀ p : Labels, p ∈ Slab[κ₀] →
      ‖iteratedFDerivWithin ℝ m
        (fun q : Labels ↦ burgCharacteristic b n (a q.2.1) v q.2.1 q.2.2 q.1)
        Slab[κ₀] p‖ ≤ C := by
  intro m hm
  let L : Labels →L[ℝ] Labels :=
    ContinuousLinearMap.id ℝ Labels + radialCLM.smulRight (0, v, 0)
  let c : Labels := (0, -v, 0)
  let T : ℝ →L[ℝ] Labels := (ContinuousLinearMap.id ℝ ℝ).smulRight (0, 0, 1)
  let δ : Labels → ℝ := fun p ↦ n * a p.2.1 * burgIntegral b p.1 * Real.cos p.2.2
  have hδ : ContDiff ℝ ∞ δ :=
    ((contDiff_const.mul (ha.comp spatialCLM.contDiff)).mul
      ((contDiff_burgIntegral b).comp radialCLM.contDiff)).mul
        (Real.contDiff_cos.comp angleCLM.contDiff)
  have hF : (fun p : Labels ↦ burgCharacteristic b n (a p.2.1) v p.2.1 p.2.2 p.1) =
      (fun p ↦ L p + c) + T ∘ δ := by
    funext p
    change (p.1, p.2.1 + (p.1 - 1) • v, p.2.2 + δ p) =
      p + p.1 • (0, v, 0) + (0, -v, 0) + δ p • (0, 0, 1)
    rcases p with ⟨t, y, z⟩
    rw [sub_smul, one_smul]
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero,
      smul_eq_mul, mul_one, mul_zero, sub_eq_add_neg, add_assoc]
  obtain ⟨C, hC, hbound⟩ := bound_angle_term (κ₀ := κ₀) (n := n) hb ha haJet
    Real.contDiff_cos Real.abs_iteratedDeriv_cos_le_one m
  refine ⟨‖L‖ + ‖T‖ * C, by positivity, fun p hp ↦ ?_⟩
  have hLc : ContDiff ℝ ∞ (fun q ↦ L q + c) := L.contDiff.add contDiff_const
  have hTδ : ContDiff ℝ ∞ (T ∘ δ) := T.contDiff.comp hδ
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_slab κ₀)
    ((contDiff_burgCharacteristic_labels ha).contDiffAt.of_le (by simp)) hp, hF,
    iteratedFDeriv_add_apply (hLc.contDiffAt.of_le (by simp)) (hTδ.contDiffAt.of_le (by simp)),
    iteratedFDeriv_add_const_apply hm c]
  have hL : ‖iteratedFDeriv ℝ m (fun q ↦ L q) p‖ ≤ ‖L‖ := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [← norm_iteratedFDeriv_fderiv]
    have hderiv : fderiv ℝ (fun q ↦ L q) = fun _ ↦ L := funext fun _ ↦ L.fderiv
    rw [hderiv]
    cases j with
    | zero => rw [norm_iteratedFDeriv_zero]
    | succ j =>
      rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
      exact norm_nonneg _
  exact (norm_add_le _ _).trans (add_le_add hL
    ((T.norm_iteratedFDeriv_comp_left hδ.contDiffAt (by simp)).trans
      (mul_le_mul_of_nonneg_left (hbound p hp) (norm_nonneg T))))

/-- The angular Burgers Jacobian is smooth in the joint labels. -/
theorem contDiff_burgJacobian_labels {b n : ℝ} {a : (ℝ × ℝ) → ℝ} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (fun p : Labels ↦ burgJacobian b n (a p.2.1) p.2.2 p.1) := by
  simp only [burgJacobian]
  have hI : ContDiff ℝ ∞ (fun p : Labels ↦ burgIntegral b p.1) :=
    (contDiff_burgIntegral b).comp contDiff_fst
  fun_prop

/-- All within jets of the angular Jacobian, including its value, are
uniformly bounded on the radial slab. -/
theorem exists_bound_iteratedFDerivWithin_burgJacobian
    {κ₀ b n : ℝ} (hb : 0 < b) {a : (ℝ × ℝ) → ℝ} (ha : ContDiff ℝ ∞ a)
    (haJet : ∀ m : ℕ, ∃ C ≥ (0 : ℝ), ∀ y, ‖iteratedFDeriv ℝ m a y‖ ≤ C) :
    ∀ m : ℕ, ∃ C ≥ (0 : ℝ), ∀ p : Labels, p ∈ Slab[κ₀] →
      ‖iteratedFDerivWithin ℝ m
        (fun q : Labels ↦ burgJacobian b n (a q.2.1) q.2.2 q.1) Slab[κ₀] p‖ ≤ C := by
  intro m
  let δ : Labels → ℝ := fun p ↦ n * a p.2.1 * burgIntegral b p.1 * Real.sin p.2.2
  have hδ : ContDiff ℝ ∞ δ :=
    ((contDiff_const.mul (ha.comp spatialCLM.contDiff)).mul
      ((contDiff_burgIntegral b).comp radialCLM.contDiff)).mul
        (Real.contDiff_sin.comp angleCLM.contDiff)
  obtain ⟨C, hC, hbound⟩ := bound_angle_term (κ₀ := κ₀) (n := n) hb ha haJet
    Real.contDiff_sin Real.abs_iteratedDeriv_sin_le_one m
  refine ⟨1 + C, by positivity, fun p hp ↦ ?_⟩
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_slab κ₀)
    ((contDiff_burgJacobian_labels ha).contDiffAt.of_le (by simp)) hp]
  change ‖iteratedFDeriv ℝ m ((fun _ : Labels ↦ (1 : ℝ)) - δ) p‖ ≤ _
  rw [iteratedFDeriv_sub_apply contDiffAt_const (hδ.contDiffAt.of_le (by simp))]
  have hc : ‖iteratedFDeriv ℝ m (fun _ : Labels ↦ (1 : ℝ)) p‖ ≤ 1 := by
    cases m with
    | zero => simp only [norm_iteratedFDeriv_zero, norm_one, le_refl]
    | succ m => simp only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero, zero_le_one]
  exact (norm_sub_le _ _).trans (add_le_add hc (hbound p hp))

/-- A quarter-strip noncrossing bound places the Jacobian between three quarters and five quarters. -/
theorem burgJacobian_mem_Icc_of_abs_le_quarter {b n a₀ θ₀ κ : ℝ}
    (h : |n * a₀ * burgIntegral b κ| ≤ 1 / 4) :
    burgJacobian b n a₀ θ₀ κ ∈ Icc (3 / 4 : ℝ) (5 / 4) := by
  have hterm : |n * a₀ * burgIntegral b κ * Real.sin θ₀| ≤ 1 / 4 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one θ₀)).trans h
  obtain ⟨hl, hu⟩ := abs_le.mp hterm
  exact ⟨by unfold burgJacobian; linarith only [hu], by unfold burgJacobian; linarith only [hl]⟩

/-- The reciprocal Jacobian is smooth within the slab under the quarter-strip bound. -/
theorem contDiffOn_inv_burgJacobian_labels {κ₀ b n : ℝ} {a : (ℝ × ℝ) → ℝ}
    (ha : ContDiff ℝ ∞ a)
    (hstrip : ∀ p : Labels, p ∈ Slab[κ₀] → |n * a p.2.1 * burgIntegral b p.1| ≤ 1 / 4) :
    ContDiffOn ℝ ∞ (fun p : Labels ↦ (burgJacobian b n (a p.2.1) p.2.2 p.1)⁻¹) Slab[κ₀] := by
  apply (contDiff_burgJacobian_labels ha).contDiffOn.inv
  intro p hp
  exact ((by norm_num : (0 : ℝ) < 3 / 4).trans_le
    (burgJacobian_mem_Icc_of_abs_le_quarter (θ₀ := p.2.2) (hstrip p hp)).1).ne'

/-- All within jets of the reciprocal angular Jacobian are uniformly bounded on
the radial slab under the quarter-strip noncrossing bound. -/
theorem exists_bound_iteratedFDerivWithin_inv_burgJacobian
    {κ₀ b n : ℝ} (hb : 0 < b) {a : (ℝ × ℝ) → ℝ} (ha : ContDiff ℝ ∞ a)
    (haJet : ∀ m : ℕ, ∃ C ≥ (0 : ℝ), ∀ y, ‖iteratedFDeriv ℝ m a y‖ ≤ C)
    (hstrip : ∀ p : Labels, p ∈ Slab[κ₀] → |n * a p.2.1 * burgIntegral b p.1| ≤ 1 / 4) :
    ∀ m : ℕ, ∃ C ≥ (0 : ℝ), ∀ p : Labels, p ∈ Slab[κ₀] →
      ‖iteratedFDerivWithin ℝ m
        (fun q : Labels ↦ (burgJacobian b n (a q.2.1) q.2.2 q.1)⁻¹) Slab[κ₀] p‖ ≤ C := by
  let K := Icc (3 / 4 : ℝ) (5 / 4)
  let J : Labels → ℝ := fun p ↦ burgJacobian b n (a p.2.1) p.2.2 p.1
  have hK : UniqueDiffOn ℝ K := uniqueDiffOn_Icc (by norm_num : (3 / 4 : ℝ) < 5 / 4)
  have hinv : ContDiffOn ℝ ∞ (Inv.inv : ℝ → ℝ) K := by
    apply contDiffOn_id.inv
    intro x hx
    exact ((by norm_num : (0 : ℝ) < 3 / 4).trans_le hx.1).ne'
  have hmap : MapsTo J Slab[κ₀] K :=
    fun p hp ↦ burgJacobian_mem_Icc_of_abs_le_quarter (hstrip p hp)
  have hInvJet (m : ℕ) : ∃ C ≥ (0 : ℝ), ∀ x ∈ K,
      ‖iteratedFDerivWithin ℝ m (Inv.inv : ℝ → ℝ) K x‖ ≤ C * (1 : ℝ) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (3 / 4 : ℝ)) (b := 5 / 4)).exists_bound_of_continuousOn
      (hinv.continuousOn_iteratedFDerivWithin (m := m) (by simp) hK)
    refine ⟨max 0 C, le_max_left _ _, fun x hx ↦ ?_⟩
    rw [mul_one]
    exact (hC x hx).trans (le_max_right _ _)
  simpa only [mul_one, Function.comp_def] using
    (exists_bound_iteratedFDerivWithin_comp_weighted hinv
      (contDiff_burgJacobian_labels ha).contDiffOn hK (uniqueDiffOn_slab κ₀) hmap
      (w := fun _ ↦ 1) (fun _ _ ↦ zero_le_one) hInvJet
      (fun m _ ↦ exists_bound_iteratedFDerivWithin_burgJacobian (κ₀ := κ₀) (n := n)
        hb ha haJet m))

end NLW
