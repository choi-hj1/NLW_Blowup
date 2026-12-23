module

public import NLW.Angular.InwardVaryTrace
public import NLW.Angular.InwardRadialTaper
public import NLW.Angular.InwardSpherePatch
import NLW.Angular.InwardRadialReplacement

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Mixed derivatives of the composed inward graph -/

public section

open Set Filter
open scoped ContDiff Pointwise BigOperators

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Insert the physical axial argument while holding the slow position and angles fixed. -/
@[expose] noncomputable def inwardPhysicalAxial (ε : ℝ) (f : (ℝ × ℝ) × E → ℝ)
    (z : ℝ × E) : ℝ :=
  f ((z.1, ε⁻¹ * (z.1 - 1)), z.2)

/-- The appended radial slot takes the actual derivative of the potential. -/
theorem iteratedFDerivWithin_inwardGraphRadial_apply {a : ℝ} {G : ℝ × E → ℝ}
    (hG : ContDiffOn ℝ ∞ G (Ici a ×ˢ univ)) {z : ℝ × E} (hz : a ≤ z.1)
    (n : ℕ) (v : Fin n → ℝ × E) :
    iteratedFDerivWithin ℝ n (inwardGraphRadial a G) (Ici a ×ˢ univ) z v =
      2 * iteratedFDerivWithin ℝ (n + 1) G (Ici a ×ˢ univ) z (Fin.snoc v (1, 0)) := by
  let s : Set (ℝ × E) := Ici a ×ˢ univ
  have hu : UniqueDiffOn ℝ s := (uniqueDiffOn_Ici a).prod uniqueDiffOn_univ
  have hzs : z ∈ s := ⟨hz, mem_univ _⟩
  have hD := hG.fderivWithin hu (m := ∞) (by simp)
  have he := iteratedFDerivWithin_clm_apply_const_apply hu hD
    (i := n) (by simp) hzs (u := ((1, 0) : ℝ × E)) (m := v)
  have hs := (ContinuousLinearMap.apply ℝ ℝ ((1, 0) : ℝ × E)).contDiff.comp_contDiffOn hD
  change ContDiffOn ℝ ∞ (fun w ↦ fderivWithin ℝ G s w (1, 0)) s at hs
  change iteratedFDerivWithin ℝ n ((2 : ℝ) • fun w ↦ fderivWithin ℝ G s w (1, 0)) s z v = _
  rw [iteratedFDerivWithin_const_smul_apply ((hs z hzs).of_le (by simp)) hu hzs]
  simp only [smul_apply, smul_eq_mul]
  change 2 * iteratedFDerivWithin ℝ n (fun w ↦ fderivWithin ℝ G s w (1, 0)) s z v =
    2 * iteratedFDerivWithin ℝ (n + 1) G s z (Fin.snoc v (1, 0))
  rw [he, iteratedFDerivWithin_succ_apply_right hu hzs, Fin.init_snoc, Fin.snoc_last]

/-- Axial substitution is smooth up to the left endpoint. -/
theorem contDiffOn_inwardPhysicalAxial {a ε : ℝ} {f : (ℝ × ℝ) × E → ℝ}
    (hf : ContDiffOn ℝ ∞ f ((Ici a ×ˢ (univ : Set ℝ)) ×ˢ univ)) :
    ContDiffOn ℝ ∞ (inwardPhysicalAxial ε f) (Ici a ×ˢ univ) :=
  hf.comp ((contDiff_fst.prodMk (contDiff_const.mul (contDiff_fst.sub contDiff_const))).prodMk
    contDiff_snd).contDiffOn (fun _ hz ↦ ⟨⟨hz.1, mem_univ _⟩, mem_univ _⟩)

/-- The mixed within-jet after axial composition, valid also at the starting radius. -/
theorem iteratedFDerivWithin_inwardPhysicalAxial_apply {a ε : ℝ} {f : (ℝ × ℝ) × E → ℝ}
    (hf : ContDiffOn ℝ ∞ f ((Ici a ×ˢ (univ : Set ℝ)) ×ˢ univ))
    {z : ℝ × E} (hz : a ≤ z.1) (n : ℕ) (v : Fin n → ℝ × E) :
    iteratedFDerivWithin ℝ n (inwardPhysicalAxial ε f) (Ici a ×ˢ univ) z v =
      iteratedFDerivWithin ℝ n f ((Ici a ×ˢ (univ : Set ℝ)) ×ˢ univ)
        ((z.1, ε⁻¹ * (z.1 - 1)), z.2) (fun i ↦ (((v i).1, ε⁻¹ * (v i).1), (v i).2)) := by
  let L : (ℝ × E) →L[ℝ] (ℝ × ℝ) × E :=
    ((ContinuousLinearMap.fst ℝ ℝ E).prod (ε⁻¹ • ContinuousLinearMap.fst ℝ ℝ E)).prod
      (ContinuousLinearMap.snd ℝ ℝ E)
  let b : (ℝ × ℝ) × E := ((0, -ε⁻¹), 0)
  let t : Set ((ℝ × ℝ) × E) := (Ici a ×ˢ (univ : Set ℝ)) ×ˢ univ
  let s : Set (ℝ × E) := Ici a ×ˢ univ
  have ht : UniqueDiffOn ℝ t := ((uniqueDiffOn_Ici a).prod uniqueDiffOn_univ).prod uniqueDiffOn_univ
  have hs : UniqueDiffOn ℝ s := (uniqueDiffOn_Ici a).prod uniqueDiffOn_univ
  have hp : L ⁻¹' t = s := by
    ext w
    change (a ≤ w.1 ∧ ε⁻¹ * w.1 ∈ univ) ∧ w.2 ∈ univ ↔ a ≤ w.1 ∧ w.2 ∈ univ
    simp only [mem_univ, and_true]
  have hb : b +ᵥ t = t := by
    ext w
    rw [mem_vadd_set_iff_neg_vadd_mem]
    change (a ≤ -b.1.1 + w.1.1 ∧ (-b + w).1.2 ∈ univ) ∧ (-b + w).2 ∈ univ ↔ w ∈ t
    simp [b, t]
  have htrans : ContDiffOn ℝ ∞ (fun w ↦ f (w + b)) t :=
    hf.comp (contDiff_id.add contDiff_const).contDiffOn (fun w hw ↦ by
      change (a ≤ w.1.1 + 0 ∧ (w + b).1.2 ∈ univ) ∧ (w + b).2 ∈ univ
      exact ⟨⟨by simpa only [add_zero] using (mem_Ici.mp hw.1.1), mem_univ _⟩, mem_univ _⟩)
  have he (w : ℝ × E) : L w + b = ((w.1, ε⁻¹ * (w.1 - 1)), w.2) := by
    change ((w.1 + 0, ε⁻¹ * w.1 + -ε⁻¹), w.2 + 0) = _
    rw [add_zero, add_zero, mul_sub, mul_one, sub_eq_add_neg]
  have heq : inwardPhysicalAxial ε f = (fun w ↦ f (w + b)) ∘ L :=
    funext fun w ↦ congrArg f (he w).symm
  have hd := L.iteratedFDerivWithin_comp_right htrans ht (hp.symm ▸ hs)
    (show L z ∈ t from ⟨⟨hz, mem_univ _⟩, mem_univ _⟩) (i := n) (by simp)
  rw [hp, iteratedFDerivWithin_comp_add_right, hb, he z] at hd
  rw [heq]
  exact congrArg (fun u : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ ℝ × E) ℝ ↦ u v) hd

/-- A mixed potential jet with radial arguments normalized by the physical scale.
The other arguments differentiate only the slow position and torus parameters. -/
@[expose] noncomputable def inwardPhysicalJet (a ε : ℝ) {n : ℕ} (r : ℕ)
    (G : ℝ × E → ℝ) (z : ℝ × E) (v : Fin n → E) : ℝ :=
  iteratedFDerivWithin ℝ (n + r) G (Ici a ×ˢ univ) z
    (Fin.append (fun i ↦ (0, v i)) (fun _ : Fin r ↦ (ε, 0)))

/-- One normalized radial slot in the velocity gives one more such slot in the
potential, with an accompanying factor of the physical scale. -/
theorem mul_inwardPhysicalJet_velocity {a ε : ℝ} {G : ℝ × E → ℝ}
    (hG : ContDiffOn ℝ ∞ G (Ici a ×ˢ univ)) {z : ℝ × E} (hz : a ≤ z.1)
    (r : ℕ) {n : ℕ} (v : Fin n → E) :
    ε * inwardPhysicalJet a ε r (inwardGraphRadial a G) z v =
      2 * inwardPhysicalJet a ε (r + 1) G z v := by
  rw [inwardPhysicalJet, iteratedFDerivWithin_inwardGraphRadial_apply hG hz]
  let M := iteratedFDerivWithin ℝ (n + r + 1) G (Ici a ×ˢ univ) z
  let w : Fin (n + r) → ℝ × E := Fin.append (fun i ↦ ((0, v i) : ℝ × E)) (fun _ : Fin r ↦ (ε, 0))
  have hs (c : ℝ × E) :
      Function.update (Fin.snoc w (1, 0)) (Fin.last (n + r)) c = (Fin.snoc w c : Fin (n + r + 1) → ℝ × E) := by
    funext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Function.update_self, Fin.snoc_last]
    · rw [Function.update_of_ne (Fin.castSucc_ne_last j), Fin.snoc_castSucc, Fin.snoc_castSucc]
  have h := M.map_update_smul (Fin.snoc w (1, 0)) (Fin.last (n + r)) ε (1, 0)
  rw [hs, hs, show ε • ((1, 0) : ℝ × E) = (ε, 0) by simp, smul_eq_mul] at h
  have he : Fin.append (fun i ↦ ((0, v i) : ℝ × E)) (fun _ : Fin (r + 1) ↦ (ε, 0)) =
      Fin.snoc w (ε, 0) := by
    rw [← Fin.append_snoc]
    congr 1
    funext i
    exact Fin.lastCases (by simp) (fun j ↦ by simp) i
  rw [inwardPhysicalJet, he]
  change ε * (2 * M (Fin.snoc w (1, 0))) = 2 * M (Fin.snoc w (ε, 0))
  rw [h]
  ring

/-- The normalized axial jet has radial directions `(ε, 1)`. The angular
directions are identical to the angular directions before axial composition. -/
theorem inwardPhysicalJet_axial {a ε : ℝ} (hε : ε ≠ 0) {f : (ℝ × ℝ) × E → ℝ}
    (hf : ContDiffOn ℝ ∞ f ((Ici a ×ˢ (univ : Set ℝ)) ×ˢ univ))
    {z : ℝ × E} (hz : a ≤ z.1) (r : ℕ) {n : ℕ} (v : Fin n → E) :
    inwardPhysicalJet a ε r (inwardPhysicalAxial ε f) z v =
      iteratedFDerivWithin ℝ (n + r) f ((Ici a ×ˢ (univ : Set ℝ)) ×ˢ univ)
        ((z.1, ε⁻¹ * (z.1 - 1)), z.2)
        (Fin.append (fun i ↦ ((0, 0), v i)) (fun _ : Fin r ↦ ((ε, 1), 0))) := by
  rw [inwardPhysicalJet, iteratedFDerivWithin_inwardPhysicalAxial_apply hf hz]
  congr 1
  funext i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · simp only [Fin.append_left, mul_zero]
  · simp only [Fin.append_right, inv_mul_cancel₀ hε]

omit [NormedSpace ℝ E] in
private theorem norm_inwardPhysical_arguments_le {ε : ℝ} (hε : |ε| ≤ 1)
    {n : ℕ} (r : ℕ) {v : Fin n → E} (hv : ∀ i, ‖v i‖ ≤ 1) :
    ‖(Fin.append (fun i ↦ ((0, 0), v i))
      (fun _ : Fin r ↦ ((ε, 1), 0)) : Fin (n + r) → (ℝ × ℝ) × E)‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).2
  intro i
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
  · simpa only [Fin.append_left, show ((0, 0) : ℝ × ℝ) = 0 from rfl,
      Prod.norm_def, norm_zero, max_le_iff, zero_le_one, true_and] using hv j
  · simp only [Fin.append_right, Prod.norm_def, norm_zero, Real.norm_eq_abs,
      abs_one, max_le_iff, hε, le_rfl, zero_le_one, and_self]

/-- Normalized radial and unit angular slots cost at most one before axial evaluation. -/
theorem abs_inwardPhysicalJet_axial_le {a ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    {f : (ℝ × ℝ) × E → ℝ}
    (hf : ContDiffOn ℝ ∞ f ((Ici a ×ˢ (univ : Set ℝ)) ×ˢ univ))
    {z : ℝ × E} (hz : a ≤ z.1) (r : ℕ) {n : ℕ} {v : Fin n → E} (hv : ∀ i, ‖v i‖ ≤ 1) :
    |inwardPhysicalJet a ε r (inwardPhysicalAxial ε f) z v| ≤
      ‖iteratedFDerivWithin ℝ (n + r) f ((Ici a ×ˢ (univ : Set ℝ)) ×ˢ univ)
        ((z.1, ε⁻¹ * (z.1 - 1)), z.2)‖ := by
  rw [inwardPhysicalJet_axial hε.ne' hf hz, ← Real.norm_eq_abs]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  refine mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) ?_)
  exact fun i _ ↦ (pi_norm_le_iff_of_nonneg zero_le_one).1
    (norm_inwardPhysical_arguments_le (by rwa [abs_of_pos hε]) r hv) i

/-- Replacing the slow part of each normalized radial direction by zero changes
the jet by at most one power of epsilon. At time one the evaluation point has
axial coordinate zero, so the pure axial directions give the matching data. -/
theorem abs_inwardPhysicalJet_axial_sub_pure_le {a ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    {f : (ℝ × ℝ) × E → ℝ}
    (hf : ContDiffOn ℝ ∞ f ((Ici a ×ˢ (univ : Set ℝ)) ×ˢ univ))
    {z : ℝ × E} (hz : a ≤ z.1) (r : ℕ) {n : ℕ} {v : Fin n → E} (hv : ∀ i, ‖v i‖ ≤ 1) :
    |inwardPhysicalJet a ε r (inwardPhysicalAxial ε f) z v -
      iteratedFDerivWithin ℝ (n + r) f ((Ici a ×ˢ (univ : Set ℝ)) ×ˢ univ)
        ((z.1, ε⁻¹ * (z.1 - 1)), z.2)
        (Fin.append (fun i ↦ ((0, 0), v i)) (fun _ : Fin r ↦ ((0, 1), 0)))| ≤
      ‖iteratedFDerivWithin ℝ (n + r) f ((Ici a ×ˢ (univ : Set ℝ)) ×ˢ univ)
        ((z.1, ε⁻¹ * (z.1 - 1)), z.2)‖ * (n + r : ℕ) * ε := by
  let b (δ : ℝ) : Fin (n + r) → (ℝ × ℝ) × E :=
    Fin.append (fun i ↦ ((0, 0), v i)) (fun _ : Fin r ↦ ((δ, 1), 0))
  let M := iteratedFDerivWithin ℝ (n + r) f ((Ici a ×ˢ (univ : Set ℝ)) ×ˢ univ)
    ((z.1, ε⁻¹ * (z.1 - 1)), z.2)
  have hb : ‖b ε‖ ≤ 1 := norm_inwardPhysical_arguments_le (by rwa [abs_of_pos hε]) r hv
  have hc : ‖b 0‖ ≤ 1 := norm_inwardPhysical_arguments_le (by simp) r hv
  have hd : ‖b ε - b 0‖ ≤ ε := (pi_norm_le_iff_of_nonneg hε.le).2 fun i ↦ by
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simp only [Pi.sub_apply, b, Fin.append_left, sub_self, norm_zero, hε.le]
    · simp only [Pi.sub_apply, b, Fin.append_right, Prod.mk_sub_mk, sub_self, sub_zero,
        Prod.norm_def, norm_zero, Real.norm_eq_abs, abs_of_pos hε,
        max_eq_left hε.le, le_rfl]
  rw [inwardPhysicalJet_axial hε.ne' hf hz, ← Real.norm_eq_abs]
  change ‖M (b ε) - M (b 0)‖ ≤ _
  refine (M.norm_image_sub_le _ _).trans ?_
  rw [Fintype.card_fin]
  have hp : max ‖b ε‖ ‖b 0‖ ^ (n + r - 1) ≤ 1 :=
    pow_le_one₀ (le_max_of_le_left (norm_nonneg _)) (max_le hb hc)
  calc
    _ ≤ (‖M‖ * (n + r : ℕ)) * 1 * ε :=
      mul_le_mul (mul_le_mul_of_nonneg_left hp (by positivity)) hd (norm_nonneg _) (by positivity)
    _ = _ := by rw [mul_one]

/-- The normalized mixed jet is linear in a scalar-weighted finite sum of smooth
potentials. The formula keeps the same spatial, torus and radial slots in each term. -/
theorem inwardPhysicalJet_sum {ι : Type*} {a ε : ℝ} (I : Finset ι)
    {F : ι → ℝ × E → ℝ} (c : ι → ℝ)
    (hF : ∀ i ∈ I, ContDiffOn ℝ ∞ (F i) (Ici a ×ˢ univ))
    {z : ℝ × E} (hz : a ≤ z.1) (r : ℕ) {n : ℕ} (v : Fin n → E) :
    inwardPhysicalJet a ε r (fun w ↦ ∑ i ∈ I, c i * F i w) z v =
      ∑ i ∈ I, c i * inwardPhysicalJet a ε r (F i) z v := by
  let s : Set (ℝ × E) := Ici a ×ˢ univ
  have hu : UniqueDiffOn ℝ s := (uniqueDiffOn_Ici a).prod uniqueDiffOn_univ
  have hzs : z ∈ s := ⟨hz, mem_univ _⟩
  let w : Fin (n + r) → ℝ × E := Fin.append (fun i ↦ (0, v i)) (fun _ : Fin r ↦ (ε, 0))
  have h (i : ι) (hi : i ∈ I) : ContDiffWithinAt ℝ (↑(n + r)) (c i • F i) s z :=
    (((contDiffOn_const.smul (hF i hi)) z hzs)).of_le (by simp)
  change iteratedFDerivWithin ℝ (n + r) (fun y ↦ ∑ i ∈ I, (c i • F i) y) s z w = _
  rw [iteratedFDerivWithin_fun_sum_apply hu hzs h, sum_apply]
  apply Finset.sum_congr rfl
  intro i hi
  rw [iteratedFDerivWithin_const_smul_apply ((hF i hi z hzs).of_le (by simp)) hu hzs]
  rfl

private theorem inward_physical_higher_weight_le {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    {j : ℕ} (hj : 1 ≤ j) :
    ε ^ (j + 2) * (if j = 1 then 1 else (ε ^ (-1 / 128 : ℝ)) ^ (8 * j)) ≤ ε ^ 3 := by
  split_ifs with h
  · subst j
    rw [mul_one]
  · rw [inward_trace_power_mul_scale_eq hε, ← Real.rpow_natCast ε 3]
    apply Real.rpow_le_rpow_of_exponent_ge hε hε₁
    push_cast
    have hj' : (2 : ℝ) ≤ (j : ℝ) := by exact_mod_cast (show 2 ≤ j by omega)
    linarith only [hj']

/-- In each normalized mixed slot, the full finite fast potential differs from
its pure axial leading jet by order epsilon cubed. The first correction uses
its sharp bound, while all later corrections use the history growth budget. -/
theorem abs_inwardPhysicalJet_fast_sum_sub_le {a ε C : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hC : 0 ≤ C)
    (F : ℕ → (ℝ × ℝ) × E → ℝ) (M : ℕ)
    (hF : ∀ j ≤ M, ContDiffOn ℝ ∞ (F j) ((Ici a ×ˢ (univ : Set ℝ)) ×ˢ univ))
    {z : ℝ × E} (hz : a ≤ z.1) (r : ℕ) {n : ℕ} {v : Fin n → E} (hv : ∀ i, ‖v i‖ ≤ 1)
    (hjet : ∀ j ≤ M,
      ‖iteratedFDerivWithin ℝ (n + r) (F j) ((Ici a ×ˢ (univ : Set ℝ)) ×ˢ univ)
        ((z.1, ε⁻¹ * (z.1 - 1)), z.2)‖ ≤
      C * (if j ≤ 1 then 1 else (ε ^ (-1 / 128 : ℝ)) ^ (8 * j))) :
    |inwardPhysicalJet a ε r
        (fun w ↦ ∑ j ∈ Finset.range (M + 1), ε ^ (j + 2) * inwardPhysicalAxial ε (F j) w) z v -
      ε ^ 2 * iteratedFDerivWithin ℝ (n + r) (F 0) ((Ici a ×ˢ (univ : Set ℝ)) ×ˢ univ)
        ((z.1, ε⁻¹ * (z.1 - 1)), z.2)
        (Fin.append (fun i ↦ ((0, 0), v i)) (fun _ : Fin r ↦ ((0, 1), 0)))| ≤
      (C * (n + r : ℕ) + (M : ℝ) * C) * ε ^ 3 := by
  let J (j : ℕ) := inwardPhysicalJet a ε r (inwardPhysicalAxial ε (F j)) z v
  let L := iteratedFDerivWithin ℝ (n + r) (F 0) ((Ici a ×ˢ (univ : Set ℝ)) ×ˢ univ)
    ((z.1, ε⁻¹ * (z.1 - 1)), z.2)
    (Fin.append (fun i ↦ ((0, 0), v i)) (fun _ : Fin r ↦ ((0, 1), 0)))
  rw [inwardPhysicalJet_sum _ _ (fun j hj ↦
    contDiffOn_inwardPhysicalAxial (hF j (Finset.mem_range_succ_iff.mp hj))) hz,
    Finset.sum_range_succ']
  change |(∑ j ∈ Finset.range M, ε ^ (j + 1 + 2) * J (j + 1)) + ε ^ 2 * J 0 -
    ε ^ 2 * L| ≤ _
  have h₀ := abs_inwardPhysicalJet_axial_sub_pure_le hε hε₁ (hF 0 (Nat.zero_le M)) hz r hv
  have h₀' : |J 0 - L| ≤ C * (n + r : ℕ) * ε := h₀.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by simpa only [ite_eq_left (Nat.zero_le 1), mul_one] using hjet 0 (Nat.zero_le M))
      (Nat.cast_nonneg _)) hε.le)
  have hsum : |∑ j ∈ Finset.range M, ε ^ (j + 1 + 2) * J (j + 1)| ≤
      (M : ℝ) * (C * ε ^ 3) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ Finset.range M, C * ε ^ 3 := by
        apply Finset.sum_le_sum
        intro j hj
        have hjM := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
        have hb := (abs_inwardPhysicalJet_axial_le hε hε₁ (hF _ hjM) hz r hv).trans (hjet _ hjM)
        have he : j.succ ≤ 1 ↔ j.succ = 1 := ⟨fun h ↦ by omega, fun h ↦ h.le⟩
        simp only [he] at hb
        rw [abs_mul, abs_of_nonneg (pow_nonneg hε.le _)]
        refine (mul_le_mul_of_nonneg_left hb (pow_nonneg hε.le _)).trans ?_
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_left
          (inward_physical_higher_weight_le hε hε₁ (Nat.succ_pos j)) hC
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [add_sub_assoc, ← mul_sub]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg (sq_nonneg ε)]
  refine (add_le_add hsum (mul_le_mul_of_nonneg_left h₀' (sq_nonneg ε))).trans_eq ?_
  ring

namespace InwardSequenceStage

variable {a aStar J D d : ℝ} {N Λ : ℕ}
    (P : InwardPacketData N Λ aStar J D d)
    (S : InwardSequenceStage a (fun _ : Unit ↦ P.count))

/-- The patched fast coefficient with an independent axial argument. It uses
the same chord cutoffs and physical phase shifts as the spherical graph. -/
@[expose] noncomputable def sphereFastAxialProfile (A : IncidentLabels N Λ) (ε : ℝ)
    (j : ℕ) (z : (ℝ × ℝ) × (Space × (ℝ × ℝ))) : ℝ :=
  ∑ k, radialCutoff P.taper_pos P.taper_lt (z.2.1 - (P.centers k : Space)) *
    fastTrace (a := fun _ : Unit ↦ a) (fun _ : Unit ↦ P) A.d (u := ()) S k j
      (z.1, frameProjection (P.centers k) (J • z.2.1),
        z.2.2 + ((Λ : ℝ) / (A.P : ℝ) / ε) • frameProjection (P.centers k) (J • z.2.1))

/-- Smooth independent chart profiles give a smooth patched profile before the
physical axial substitution. -/
theorem contDiffOn_sphereFastAxialProfile (A : IncidentLabels N Λ) (ε : ℝ) (j : ℕ)
    (hF : ∀ k, ContDiffOn ℝ ∞
      (fastTrace (a := fun _ : Unit ↦ a) (fun _ : Unit ↦ P) A.d (u := ()) S k j)
      ((Ici a ×ˢ (univ : Set ℝ)) ×ˢ univ)) :
    ContDiffOn ℝ ∞ (S.sphereFastAxialProfile P A ε j)
      ((Ici a ×ˢ (univ : Set ℝ)) ×ˢ univ) := by
  unfold sphereFastAxialProfile
  apply ContDiffOn.sum
  intro k _
  let y := fun z : (ℝ × ℝ) × (Space × (ℝ × ℝ)) ↦
    frameProjection (P.centers k) (J • z.2.1)
  have hy : ContDiff ℝ ∞ y :=
    (contDiff_frameProjection _).comp ((contDiff_fst.comp contDiff_snd).const_smul J)
  have hθ : ContDiff ℝ ∞
      (fun z : (ℝ × ℝ) × (Space × (ℝ × ℝ)) ↦
        z.2.2 + ((Λ : ℝ) / (A.P : ℝ) / ε) • y z) :=
    (contDiff_snd.comp contDiff_snd).add (hy.const_smul _)
  have hχ : ContDiff ℝ ∞
      (fun z : (ℝ × ℝ) × (Space × (ℝ × ℝ)) ↦
        radialCutoff P.taper_pos P.taper_lt (z.2.1 - (P.centers k : Space))) :=
    (contDiff_radialCutoff _ _).comp ((contDiff_fst.comp contDiff_snd).sub contDiff_const)
  exact hχ.contDiffOn.mul ((hF k).comp (contDiff_fst.prodMk (hy.prodMk hθ)).contDiffOn
    (fun _ hz ↦ ⟨hz.1, mem_univ _⟩))

/-- Axial substitution and the finite order sum reconstruct the existing
spherical patch, including the partial top fast coefficient. -/
theorem sphereCorrection_eq_sum_physicalAxial (A : IncidentLabels N Λ) (r : ℕ) (ε : ℝ)
    (z : InwardSpherePoint) :
    S.sphereCorrection P A r ε z = S.sphereSlow P r ε z +
      ∑ j ∈ Finset.range (r + 3), ε ^ (j + 2) *
        inwardPhysicalAxial ε (S.sphereFastAxialProfile P A ε j) z := by
  rw [sphereCorrection]
  congr 1
  simp only [sphereTaperedFast, sphereChartFast, inwardPhysicalAxial, sphereFastAxialProfile,
    Finset.mul_sum, fastTrace]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  rw [div_eq_mul_inv (z.1 - 1), mul_comm (z.1 - 1) ε⁻¹, mul_left_comm]

/-- A mixed jet of the physical velocity on the inner radial taper is twice
the corresponding jet of the graph with an appended radial direction. -/
theorem iteratedFDerivWithin_taperedSphereVelocity_inner_apply
    (A : IncidentLabels N Λ) (r : ℕ) (ε K : ℝ) (Gb : ℝ → ℝ)
    (hK : 0 < K) (hGb : ContDiffOn ℝ ∞ Gb (Ici a))
    (hS : ContDiffOn ℝ ∞ (S.sphereCorrection P A r ε) (Ici a ×ˢ univ))
    {z : InwardSpherePoint} (hz : a ≤ z.1) (hinner : z.1 < K / 4)
    (n : ℕ) (v : Fin n → InwardSpherePoint) :
    iteratedFDerivWithin ℝ n (inwardGraphRadial a
      (inwardTaperedGraph K Gb (S.sphereCorrection P A r ε))) (Ici a ×ˢ univ) z v =
      2 * iteratedFDerivWithin ℝ (n + 1)
        (fun w ↦ Gb w.1 + S.sphereCorrection P A r ε w) (Ici a ×ˢ univ) z
        (Fin.snoc v (1, 0)) := by
  rw [iteratedFDerivWithin_inwardGraphRadial_apply
    (contDiffOn_inwardTaperedGraph hGb hS) hz]
  have he : inwardTaperedGraph K Gb (S.sphereCorrection P A r ε) =ᶠ[nhds z]
      fun w ↦ Gb w.1 + S.sphereCorrection P A r ε w := by
    have hh : ∀ᶠ w : InwardSpherePoint in nhds z, w.1 < K / 4 :=
      (continuous_fst.continuousAt : ContinuousAt Prod.fst z).eventually_lt
        continuousAt_const hinner
    filter_upwards [hh] with w hw
    rw [inwardTaperedGraph, inwardRadialCutoff_eq_one ((div_le_iff₀ hK).2 (by linarith)),
      one_mul]
  rw [(he.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq he.eq_of_nhds (n + 1)]

end InwardSequenceStage

/-- Normalizing exactly the radial slots multiplies the mixed jet by the
corresponding power of epsilon. -/
theorem inwardPhysicalJet_eq_pow_mul {a ε : ℝ} (G : ℝ × E → ℝ) (z : ℝ × E)
    (r : ℕ) {n : ℕ} (v : Fin n → E) :
    inwardPhysicalJet a ε r G z v = ε ^ r *
      iteratedFDerivWithin ℝ (n + r) G (Ici a ×ˢ univ) z
        (Fin.append (fun i ↦ (0, v i)) (fun _ : Fin r ↦ (1, 0))) := by
  let c : Fin (n + r) → ℝ := Fin.append (fun _ : Fin n ↦ 1) (fun _ : Fin r ↦ ε)
  let w : Fin (n + r) → ℝ × E := Fin.append (fun i ↦ (0, v i)) (fun _ : Fin r ↦ (1, 0))
  let L := iteratedFDerivWithin ℝ (n + r) G (Ici a ×ˢ univ) z
  have hc : ∏ i, c i = ε ^ r := by
    rw [Fin.prod_univ_add]
    simp only [c, Fin.append_left, Fin.append_right, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, one_pow, one_mul]
  have hw : (fun i ↦ c i • w i) =
      Fin.append (fun i ↦ (0, v i)) (fun _ : Fin r ↦ (ε, 0)) := by
    funext i
    refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) i
    · simp only [c, w, Fin.append_left, one_smul]
    · simp only [c, w, Fin.append_right, Prod.smul_mk, smul_eq_mul, mul_one, smul_zero]
  have hm := L.map_smul_univ c w
  rwa [hc, hw, smul_eq_mul] at hm

/-- For the finite fast potential, the velocity and its radial derivatives
inherit the leading axial jets. Each additional physical radial slot costs
one inverse power of epsilon. -/
theorem abs_inwardPhysicalJet_fast_velocity_sub_le {a ε C : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hC : 0 ≤ C)
    (F : ℕ → (ℝ × ℝ) × E → ℝ) (M : ℕ)
    (hF : ∀ j ≤ M, ContDiffOn ℝ ∞ (F j) ((Ici a ×ˢ (univ : Set ℝ)) ×ˢ univ))
    {z : ℝ × E} (hz : a ≤ z.1) (r : ℕ) {n : ℕ} {v : Fin n → E} (hv : ∀ i, ‖v i‖ ≤ 1)
    (hjet : ∀ j ≤ M,
      ‖iteratedFDerivWithin ℝ (n + (r + 1)) (F j) ((Ici a ×ˢ (univ : Set ℝ)) ×ˢ univ)
        ((z.1, ε⁻¹ * (z.1 - 1)), z.2)‖ ≤
      C * (if j ≤ 1 then 1 else (ε ^ (-1 / 128 : ℝ)) ^ (8 * j))) :
    let G := fun w ↦ ∑ j ∈ Finset.range (M + 1), ε ^ (j + 2) * inwardPhysicalAxial ε (F j) w
    let L := iteratedFDerivWithin ℝ (n + (r + 1)) (F 0)
        ((Ici a ×ˢ (univ : Set ℝ)) ×ˢ univ) ((z.1, ε⁻¹ * (z.1 - 1)), z.2)
        (Fin.append (fun i ↦ ((0, 0), v i)) (fun _ : Fin (r + 1) ↦ ((0, 1), 0)))
    |iteratedFDerivWithin ℝ (n + r) (inwardGraphRadial a G) (Ici a ×ˢ univ) z
        (Fin.append (fun i ↦ (0, v i)) (fun _ : Fin r ↦ (1, 0))) -
      (2 * ε * L) / ε ^ r| ≤
      (2 * (C * (n + (r + 1) : ℕ) + (M : ℝ) * C)) * ε ^ 2 / ε ^ r := by
  intro G L
  have hG : ContDiffOn ℝ ∞ G (Ici a ×ˢ univ) :=
    ContDiffOn.sum fun j hj ↦ contDiffOn_const.mul
      (contDiffOn_inwardPhysicalAxial (hF j (Finset.mem_range_succ_iff.mp hj)))
  have h := abs_inwardPhysicalJet_fast_sum_sub_le hε hε₁ hC F M hF hz (r + 1) hv hjet
  have hεr : 0 < ε ^ r := pow_pos hε _
  apply (le_div_iff₀ hεr).2
  rw [show ∀ x : ℝ, |x| * ε ^ r = |x * ε ^ r| from fun x ↦ by rw [abs_mul, abs_of_pos hεr]]
  rw [show ∀ x : ℝ, (x - (2 * ε * L) / ε ^ r) * ε ^ r = ε ^ r * x - 2 * ε * L from
    fun x ↦ by rw [sub_mul, div_mul_cancel₀ _ hεr.ne', mul_comm x]]
  rw [← inwardPhysicalJet_eq_pow_mul]
  apply (le_of_mul_le_mul_left ?_ hε)
  rw [show ∀ x : ℝ, ε * |x| = |ε * x| from fun x ↦ by rw [abs_mul, abs_of_pos hε],
    mul_sub, mul_inwardPhysicalJet_velocity hG hz]
  change |2 * inwardPhysicalJet a ε (r + 1) G z v - ε * (2 * ε * L)| ≤ _
  rw [show ε * (2 * ε * L) = 2 * (ε ^ 2 * L) by ring, ← mul_sub,
    abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans_eq (by ring)

namespace InwardSequenceStage

/-- Exterior bounds on the tapered chart jets pass to the patched fast
potential. At each point only a chart whose closed outer ball contains that
point enters the estimate. The bound is independent of the number of charts. -/
theorem norm_iteratedFDerivWithin_sphereCorrection_sub_slow_le
    {a aStar J D d : ℝ} {N Λ : ℕ} (P : InwardPacketData N Λ aStar J D d)
    (S : InwardSequenceStage a (fun _ : Unit ↦ P.count)) (A : IncidentLabels N Λ)
    (r : ℕ) (ε : ℝ) (n : ℕ) (z : InwardSpherePoint) {B : ℝ} (hB : 0 ≤ B)
    (hchart : ∀ k : Fin P.count, dist z.2.1 (P.centers k : Space) ≤ 4 * D / J →
      ‖iteratedFDerivWithin ℝ n (S.sphereTaperedFast P A r ε k) (inwardSphereDomain a) z‖ ≤ B) :
    ‖iteratedFDerivWithin ℝ n (fun w ↦ S.sphereCorrection P A r ε w - S.sphereSlow P r ε w)
      (inwardSphereDomain a) z‖ ≤ B := by
  by_cases h : ∃ k : Fin P.count, dist z.2.1 (P.centers k : Space) ≤ 4 * D / J
  · obtain ⟨k, hk⟩ := h
    have he := S.sphereCorrection_eventuallyEq_add_taperedFast P A r ε k z hk
    have hf : (fun w ↦ S.sphereCorrection P A r ε w - S.sphereSlow P r ε w) =ᶠ[nhds z]
        S.sphereTaperedFast P A r ε k := by
      filter_upwards [he] with w hw
      exact (congrArg (fun x : ℝ ↦ x - S.sphereSlow P r ε w) hw).trans (add_sub_cancel_left _ _)
    rw [(hf.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq hf.eq_of_nhds n]
    exact hchart k hk
  · have he := S.sphereCorrection_eventuallyEq_sphereSlow P A r ε z
      (fun k ↦ lt_of_not_ge (fun hk ↦ h ⟨k, hk⟩))
    have hf : (fun w ↦ S.sphereCorrection P A r ε w - S.sphereSlow P r ε w) =ᶠ[nhds z]
        (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [he] with w hw
      exact sub_eq_zero.mpr hw
    rw [(hf.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq hf.eq_of_nhds n]
    change ‖iteratedFDerivWithin ℝ n (0 : InwardSpherePoint → ℝ) (inwardSphereDomain a) z‖ ≤ B
    simpa only [iteratedFDerivWithin_zero, Pi.zero_apply, norm_zero] using hB

end InwardSequenceStage

/-- Radial replacement in the actual physical velocity preserves the common
correction, including any taper. Its mixed-jet error is exactly the ordinary
radial replacement error with one extra derivative. -/
theorem iteratedFDerivWithin_inwardGraphRadial_sub_radial {a : ℝ}
    (ha : 0 < a) {f g : ℝ → ℝ} {U : ℝ × E → ℝ}
    (hf : ContDiffOn ℝ ∞ f (Ioi 0)) (hg : ContDiffOn ℝ ∞ g (Ioi 0))
    (hU : ContDiffOn ℝ ∞ U (Ici a ×ˢ univ))
    {z : ℝ × E} (hz : a ≤ z.1) (n : ℕ) (v : Fin n → ℝ × E) :
    iteratedFDerivWithin ℝ n (inwardGraphRadial a (fun w ↦ f w.1 + U w)) (Ici a ×ˢ univ) z v -
      iteratedFDerivWithin ℝ n (inwardGraphRadial a (fun w ↦ g w.1 + U w)) (Ici a ×ˢ univ) z v =
      2 * (∏ i, (v i).1) * iteratedDeriv (n + 1) (fun t ↦ f t - g t) z.1 := by
  let s : Set (ℝ × E) := Ici a ×ˢ univ
  let L : (ℝ × E) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ E
  have hs : UniqueDiffOn ℝ s := (uniqueDiffOn_Ici a).prod uniqueDiffOn_univ
  have hz' : z ∈ s := ⟨hz, mem_univ _⟩
  have hm : MapsTo L s (Ioi 0) := fun _ h ↦ ha.trans_le h.1
  have hf' := hf.comp L.contDiff.contDiffOn hm
  have hg' := hg.comp L.contDiff.contDiffOn hm
  have hfU : ContDiffOn ℝ ∞ (fun w ↦ f w.1 + U w) s := hf'.add hU
  have hgU : ContDiffOn ℝ ∞ (fun w ↦ g w.1 + U w) s := hg'.add hU
  rw [iteratedFDerivWithin_inwardGraphRadial_apply hfU hz,
    iteratedFDerivWithin_inwardGraphRadial_apply hgU hz, ← mul_sub]
  let w : Fin (n + 1) → ℝ × E := Fin.snoc v (1, 0)
  change 2 * (iteratedFDerivWithin ℝ (n + 1) ((f ∘ L) + U) s z w -
    iteratedFDerivWithin ℝ (n + 1) ((g ∘ L) + U) s z w) = _
  rw [iteratedFDerivWithin_add_apply ((hf' z hz').of_le (by simp)) ((hU z hz').of_le (by simp)) hs hz',
    iteratedFDerivWithin_add_apply ((hg' z hz').of_le (by simp)) ((hU z hz').of_le (by simp)) hs hz',
    add_apply, add_apply, add_sub_add_right_eq_sub,
    ← sub_apply, ← iteratedFDerivWithin_sub_apply ((hf' z hz').of_le (by simp))
      ((hg' z hz').of_le (by simp)) hs hz']
  have hp : 0 < z.1 := ha.trans_le hz
  have hfga := (hf.sub hg).contDiffAt (Ioi_mem_nhds hp)
  have hc : (f ∘ L) - (g ∘ L) = (f - g) ∘ L := rfl
  have hpre : IsOpen (L ⁻¹' Ioi (0 : ℝ)) := isOpen_Ioi.preimage L.continuous
  have hzL : L z ∈ Ioi (0 : ℝ) := hp
  have hcomp := L.iteratedFDerivWithin_comp_right (hf.sub hg) isOpen_Ioi.uniqueDiffOn
    hpre.uniqueDiffOn hzL (i := n + 1) (by simp)
  have hfc : ContDiffAt ℝ (↑(n + 1) : ℕ∞ω) (f - g) (L z) := hfga.of_le (by simp)
  have hgc : ContDiffAt ℝ (↑(n + 1) : ℕ∞ω) ((f - g) ∘ L) z :=
    hfc.comp z L.contDiff.contDiffAt
  change iteratedFDerivWithin ℝ (n + 1) ((f - g) ∘ L) (L ⁻¹' Ioi 0) z =
    (iteratedFDerivWithin ℝ (n + 1) (f - g) (Ioi 0) (L z)).compContinuousLinearMap (fun _ ↦ L) at hcomp
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hpre.uniqueDiffOn hgc hzL,
    iteratedFDerivWithin_eq_iteratedFDeriv isOpen_Ioi.uniqueDiffOn hfc hzL] at hcomp
  rw [hc, iteratedFDerivWithin_eq_iteratedFDeriv hs hgc hz', hcomp]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, Fin.prod_univ_castSucc, w, Fin.snoc_castSucc,
    Fin.snoc_last, L, ContinuousLinearMap.coe_fst', mul_one]
  change 2 * ((∏ i, (v i).1) * iteratedDeriv (n + 1) (f - g) z.1) =
    2 * (∏ i, (v i).1) * iteratedDeriv (n + 1) (f - g) z.1
  ring

end NLW
