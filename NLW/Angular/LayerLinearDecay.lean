module

public import NLW.Angular.LayerMeanAtZero
public import NLW.Angular.ProfileSeminorm

import NLW.Angular.LayerMeanBounds
import NLW.Angular.WithinIntegration
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Inward decay for the zero-normalized layer mean solver

The scalar response to the root itself supplies the decaying prefactor. Rescaling
the oriented integral gives estimates through the closed left endpoint.
-/

public section

open Set MeasureTheory
open scoped ContDiff Topology

namespace NLW

noncomputable section

private abbrev CoeffPoint := ℝ × ℝ
private def positiveCoeff : Set CoeffPoint := {p | 0 < p.1}
private def inwardStrip (lo hi : ℝ) : Set CoeffPoint :=
  {p | lo ≤ p.1 ∧ p.1 ≤ hi ∧ p.2 ≤ 0}
private def inwardRadius (r : ℝ) : ℝ := 1 + |r|

private theorem one_le_inwardRadius (r : ℝ) : 1 ≤ inwardRadius r :=
  le_add_of_nonneg_right (abs_nonneg r)

private theorem isOpen_positiveCoeff : IsOpen positiveCoeff :=
  isOpen_lt continuous_const continuous_fst

private abbrev scalarRoot (p : CoeffPoint) : ℝ := layerRoot p.1 p.2
private abbrev scalarSlope (p : CoeffPoint) : ℝ := scalarRoot p / (p.1 + scalarRoot p)

private theorem scalarRoot_smooth : ContDiffOn ℝ ∞ scalarRoot positiveCoeff :=
  contDiffOn_layer_root

private theorem scalarSlope_smooth : ContDiffOn ℝ ∞ scalarSlope positiveCoeff :=
  scalarRoot_smooth.div (contDiff_fst.contDiffOn.add scalarRoot_smooth)
    (fun _ hp ↦ (add_pos hp (layer_root_pos hp)).ne')

private theorem finite_polynomial_envelope {X ι : Type*} (s : Finset ι) {S : Set X}
    {R W : X → ℝ} {F : ι → X → ℝ}
    (hR : ∀ x ∈ S, 1 ≤ R x) (hW : ∀ x ∈ S, 0 ≤ W x)
    (hF : ∀ i ∈ s, ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ,
      ∀ x ∈ S, F i x ≤ C * R x ^ d * W x) :
    ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ, ∀ i ∈ s, ∀ x ∈ S, F i x ≤ C * R x ^ d * W x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, 0, by simp⟩
  | insert i s hi ih =>
    obtain ⟨C, hC, d, hb⟩ := hF i (Finset.mem_insert_self i s)
    obtain ⟨D, hD, e, hc⟩ := ih (fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))
    refine ⟨max C D, hC.trans_le (le_max_left _ _), max d e, ?_⟩
    intro j hj x hx
    have hpow (k : ℕ) : 0 ≤ R x ^ k := pow_nonneg (zero_le_one.trans (hR x hx)) k
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact (hb x hx).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul (le_max_left _ _) (pow_le_pow_right₀ (hR x hx) (le_max_left _ _))
          (hpow _) (hC.le.trans (le_max_left _ _))) (hW x hx))
    · exact (hc j hj x hx).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul (le_max_right _ _) (pow_le_pow_right₀ (hR x hx) (le_max_right _ _))
          (hpow _) (hD.le.trans (le_max_right _ _))) (hW x hx))

private theorem scalarRoot_jet_bound {lo hi : ℝ} (hlo : 0 < lo) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ, ∀ p ∈ inwardStrip lo hi,
      ‖iteratedFDeriv ℝ n scalarRoot p‖ ≤ C * inwardRadius p.2 ^ d * Real.exp (p.2 / p.1) := by
  classical
  let e : Bool → CoeffPoint := fun i ↦ if i then (1, 0) else (0, 1)
  obtain ⟨C, hC, d, hb⟩ := finite_polynomial_envelope (Finset.univ : Finset (Fin n → Bool))
    (S := inwardStrip lo hi) (R := fun p ↦ inwardRadius p.2) (W := fun p ↦ Real.exp (p.2 / p.1))
    (fun p _ ↦ one_le_inwardRadius p.2) (fun _ _ ↦ (Real.exp_pos _).le)
    (F := fun i p ↦ |iteratedFDeriv ℝ n scalarRoot p (e ∘ i)|) (fun i _ ↦ by
      obtain ⟨D, hD, k, h⟩ := iteratedFDeriv_layer_root_left_bound (Γmax := hi) hlo n (e ∘ i)
      exact ⟨D, hD, k, fun p hp ↦ h p.1 p.2 hp.1 hp.2.1 hp.2.2⟩)
  have hcard : 0 < (Fintype.card (Fin n → Bool) : ℝ) := by exact_mod_cast Fintype.card_pos
  refine ⟨(Fintype.card (Fin n → Bool) : ℝ) * C, mul_pos hcard hC, d, fun p hp ↦ ?_⟩
  have hR := one_le_inwardRadius p.2
  let A := iteratedFDeriv ℝ n scalarRoot p
  apply ContinuousMultilinearMap.opNorm_le_bound (f := A) (by positivity)
  intro v
  let c : Fin n → Bool → ℝ := fun i j ↦ if j then (v i).1 else (v i).2
  have hv : (fun i ↦ ∑ j : Bool, c i j • e j) = v := by
    funext i
    simp [c, e, Prod.smul_mk]
  calc
    ‖A v‖ = ‖∑ j : Fin n → Bool, (∏ i, c i (j i)) • A (e ∘ j)‖ := by
      rw [← hv]
      change ‖A.toMultilinearMap (fun i ↦ ∑ j, c i j • e j)‖ = _
      rw [A.toMultilinearMap.map_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ A.map_smul_univ (fun i ↦ c i (j i)) (e ∘ j)
    _ ≤ ∑ j : Fin n → Bool, ‖(∏ i, c i (j i)) • A (e ∘ j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin n → Bool, (C * inwardRadius p.2 ^ d * Real.exp (p.2 / p.1)) *
        ∏ i, ‖v i‖ := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul, norm_prod, mul_comm]
      refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
      · simpa only [Real.norm_eq_abs, A] using hb j (Finset.mem_univ j) p hp
      · apply Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
        intro i _
        cases j i <;> simp only [c, Bool.false_eq_true, ite_false, ite_true]
        · exact norm_snd_le (v i)
        · exact norm_fst_le (v i)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

private theorem scalarPrefactor_jet_bound {lo hi : ℝ} (hlo : 0 < lo) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ, ∀ p ∈ inwardStrip lo hi,
      ‖iteratedFDeriv ℝ n (fun p ↦ p.2 * scalarSlope p) p‖ ≤
        C * inwardRadius p.2 ^ d * Real.exp (p.2 / p.1) := by
  obtain ⟨C, hC, d, hb⟩ := norm_iteratedFDeriv_layerLinear_left_bound
    (Γmax := hi) hlo scalarRoot_smooth
    (iteratedFDeriv_layer_root_left_bound hlo) n
  refine ⟨C, hC, d, fun p hp ↦ ?_⟩
  have he : (fun p ↦ p.2 * scalarSlope p) =ᶠ[𝓝 p]
      (fun q : CoeffPoint ↦ layerLinear q.1 (layerRoot q.1) (layerRoot q.1) q.2) := by
    filter_upwards [isOpen_positiveCoeff.mem_nhds (show p ∈ positiveCoeff from hlo.trans_le hp.1)]
      with q hq
    rw [layerLinear_apply]
    simp only [div_self (layer_root_pos hq).ne', intervalIntegral.integral_const, sub_zero,
      smul_eq_mul, mul_one, mul_comm]
  rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) he n).eq_of_nhds]
  exact hb p.1 p.2 hp.1 hp.2.1 hp.2.2

private theorem norm_iteratedFDeriv_const_mul_real {f : CoeffPoint → ℝ} {p : CoeffPoint} {n : ℕ}
    (hf : ContDiffAt ℝ n f p) (c : ℝ) :
    ‖iteratedFDeriv ℝ n (fun q ↦ c * f q) p‖ = |c| * ‖iteratedFDeriv ℝ n f p‖ := by
  rw [show iteratedFDeriv ℝ n (fun q ↦ c * f q) p = c • iteratedFDeriv ℝ n f p from
    iteratedFDeriv_const_smul_apply' (a := c) hf, norm_smul, Real.norm_eq_abs]

private theorem scalarInverseRoot_jet_bound {lo hi : ℝ} (hlo : 0 < lo) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ d : ℕ, ∀ p ∈ inwardStrip lo hi,
      ‖iteratedFDeriv ℝ n (fun p ↦ (scalarRoot p)⁻¹) p‖ ≤
        C * inwardRadius p.2 ^ d * (Real.exp (p.2 / p.1))⁻¹ := by
  obtain ⟨C, hC, d, hb⟩ := finite_polynomial_envelope (Finset.range (n + 1))
    (S := inwardStrip lo hi) (R := fun p ↦ inwardRadius p.2) (W := fun p ↦ Real.exp (p.2 / p.1))
    (fun p _ ↦ one_le_inwardRadius p.2) (fun _ _ ↦ (Real.exp_pos _).le)
    (fun i _ ↦ scalarRoot_jet_bound hlo i)
  let B := 1 + ∑ i ∈ Finset.range (n + 1), ‖iteratedFDeriv ℝ i (fun t : ℝ ↦ t⁻¹) 1‖
  have hB : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  let c := Real.exp (-1 / lo)
  have hc : 0 < c := Real.exp_pos _
  refine ⟨c⁻¹ * ((n.factorial : ℝ) * B * (1 + C / c) ^ n), by positivity, d * n, ?_⟩
  intro p hp
  have hpos : p ∈ positiveCoeff := hlo.trans_le hp.1
  have hroot := layer_root_pos (r := p.2) hpos
  have hR := one_le_inwardRadius p.2
  have hlow : c * Real.exp (p.2 / p.1) ≤ scalarRoot p := by
    refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le).trans
      (layer_root_left_bounds hpos hp.2.2).1
    simpa only [neg_div] using neg_le_neg (one_div_le_one_div_of_le hlo hp.1)
  have hinv : (scalarRoot p)⁻¹ ≤ c⁻¹ * (Real.exp (p.2 / p.1))⁻¹ := by
    rw [← mul_inv]
    exact inv_anti₀ (mul_pos hc (Real.exp_pos _)) hlow
  let g : CoeffPoint → ℝ := fun q ↦ (scalarRoot p)⁻¹ * scalarRoot q
  have hg : ContDiffOn ℝ ∞ g positiveCoeff := contDiffOn_const.mul scalarRoot_smooth
  have hgp : g p = 1 := inv_mul_cancel₀ hroot.ne'
  have hmap : MapsTo g positiveCoeff (Ioi (0 : ℝ)) :=
    fun q hq ↦ mul_pos (inv_pos.mpr hroot) (layer_root_pos hq)
  have houter : ContDiffOn ℝ ∞ (fun t : ℝ ↦ t⁻¹) (Ioi 0) :=
    contDiffOn_id.inv (fun _ ht ↦ (mem_Ioi.mp ht).ne')
  let D := (1 + C / c) * inwardRadius p.2 ^ d
  have hD : 1 ≤ D := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (div_nonneg hC.le hc.le)) (one_le_pow₀ hR)
  have hcomp := norm_iteratedFDerivWithin_comp_le houter hg (n := n) (by simp)
    isOpen_Ioi.uniqueDiffOn isOpen_positiveCoeff.uniqueDiffOn hmap hpos (C := B) (D := D)
    (fun i hi ↦ by
      rw [hgp, iteratedFDerivWithin_of_isOpen _ isOpen_Ioi (show (1 : ℝ) ∈ Ioi 0 from zero_lt_one)]
      exact (Finset.single_le_sum (f := fun k ↦ ‖iteratedFDeriv ℝ k (fun t : ℝ ↦ t⁻¹) 1‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans
        (le_add_of_nonneg_left zero_le_one))
    (fun i hi hin ↦ by
      rw [iteratedFDerivWithin_of_isOpen _ isOpen_positiveCoeff hpos]
      change ‖iteratedFDeriv ℝ i (fun q ↦ (scalarRoot p)⁻¹ * scalarRoot q) p‖ ≤ _
      rw [norm_iteratedFDeriv_const_mul_real
        (((scalarRoot_smooth p hpos).contDiffAt (isOpen_positiveCoeff.mem_nhds hpos)).of_le (by simp)),
        abs_of_pos (inv_pos.mpr hroot)]
      calc
        _ ≤ (c⁻¹ * (Real.exp (p.2 / p.1))⁻¹) *
            (C * inwardRadius p.2 ^ d * Real.exp (p.2 / p.1)) :=
          mul_le_mul hinv (hb i (Finset.mem_range.mpr (Nat.lt_succ_of_le hin)) p hp)
            (norm_nonneg _) (by positivity)
        _ = (C / c) * inwardRadius p.2 ^ d := by
          rw [div_eq_mul_inv]
          field_simp [Real.exp_ne_zero]
        _ ≤ D := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
          (pow_nonneg (zero_le_one.trans hR) _)
        _ ≤ D ^ i := by simpa only [pow_one] using pow_le_pow_right₀ hD hi)
  rw [iteratedFDerivWithin_of_isOpen n isOpen_positiveCoeff hpos] at hcomp
  have he : (fun q ↦ (scalarRoot q)⁻¹) = fun q ↦ (scalarRoot p)⁻¹ * ((fun t : ℝ ↦ t⁻¹) ∘ g) q := by
    funext q
    simp only [Function.comp_apply, g, mul_inv, inv_inv]
    rw [← mul_assoc, inv_mul_cancel₀ hroot.ne', one_mul]
  rw [he, norm_iteratedFDeriv_const_mul_real
    (((houter.comp hg hmap) p hpos).contDiffAt (isOpen_positiveCoeff.mem_nhds hpos) |>.of_le
      (by simp)), abs_of_pos (inv_pos.mpr hroot)]
  calc
    _ ≤ (c⁻¹ * (Real.exp (p.2 / p.1))⁻¹) * ((n.factorial : ℝ) * B * D ^ n) :=
      mul_le_mul hinv hcomp (norm_nonneg _) (by positivity)
    _ = _ := by dsimp only [D]; rw [mul_pow, pow_mul]; ring

private theorem norm_iteratedFDeriv_fst_le (z : ProfilePoint) {i : ℕ} (hi : 1 ≤ i) :
    ‖iteratedFDeriv ℝ i (Prod.fst : ProfilePoint → ℝ) z‖ ≤ 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hi)
  rw [← norm_iteratedFDeriv_fderiv,
    show fderiv ℝ (Prod.fst : ProfilePoint → ℝ) =
      fun _ ↦ ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) from funext fun _ ↦ fderiv_fst]
  cases k with
  | zero => rw [norm_iteratedFDeriv_zero]; exact ContinuousLinearMap.norm_fst_le ℝ ℝ (ℝ × ℝ)
  | succ k => rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]; exact zero_le_one

private theorem norm_iteratedFDeriv_linear_precomp_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : F → ℝ} (hg : ContDiff ℝ ∞ g) {L : E →L[ℝ] F} (hL : ‖L‖ ≤ 1)
    (z : E) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (g ∘ L) z‖ ≤ ‖iteratedFDeriv ℝ i g (L z)‖ := by
  rw [L.iteratedFDeriv_comp_right hg z (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)

private theorem bound_pullback_scalar {lo hi : ℝ} (hlo : 0 < lo)
    {g : CoeffPoint → ℝ} (hg : ContDiffOn ℝ ∞ g positiveCoeff)
    {W : CoeffPoint → ℝ} (hW : ∀ p ∈ inwardStrip lo hi, 0 ≤ W p)
    (n : ℕ) (B : ℝ) {C : ℝ} (hC : 0 < C) {d : ℕ}
    (hb : ∀ i ≤ n, ∀ p ∈ inwardStrip lo hi,
      ‖iteratedFDeriv ℝ i g p‖ ≤ C * inwardRadius p.2 ^ d * W p)
    (Γ : ℝ × ℝ → ℝ) (hΓ : ContDiff ℝ ∞ Γ)
    (hbox : ∀ y, lo ≤ Γ y ∧ Γ y ≤ hi)
    (hpar : ∀ i, 1 ≤ i → i ≤ n → ∀ y, ‖iteratedFDeriv ℝ i Γ y‖ ≤ B)
    {a : ℝ} (z : profileDomain a) (hz : z.val.1 ≤ 0) (k : ℕ) (hk : k ≤ n) :
    ‖iteratedFDerivWithin ℝ k (fun w : ProfilePoint ↦ (g (Γ w.2, w.1) : ℂ))
      (profileDomain a) z.val‖ ≤
      ((n.factorial : ℝ) * (max 1 B) ^ n * C) *
        inwardRadius z.val.1 ^ d * W (Γ z.val.2, z.val.1) := by
  let D := max 1 B
  have hD : 1 ≤ D := le_max_left _ _
  let T : ProfilePoint → CoeffPoint := fun w ↦ (Γ w.2, w.1)
  have hT : ContDiff ℝ ∞ T := (hΓ.comp contDiff_snd).prodMk contDiff_fst
  have hmap : MapsTo T univ positiveCoeff := fun w _ ↦ hlo.trans_le (hbox w.2).1
  have hzp : T z.val ∈ positiveCoeff := hmap (mem_univ _)
  have hzstrip : T z.val ∈ inwardStrip lo hi := ⟨(hbox z.val.2).1, (hbox z.val.2).2, hz⟩
  have hpull : ContDiff ℝ ∞ (g ∘ T) := contDiffOn_univ.mp (hg.comp hT.contDiffOn hmap)
  have hcomp := norm_iteratedFDerivWithin_comp_le hg hT.contDiffOn (n := k) (by simp)
    isOpen_positiveCoeff.uniqueDiffOn uniqueDiffOn_univ hmap (mem_univ z.val) (D := D)
    (fun i hi ↦ by
      rw [iteratedFDerivWithin_of_isOpen i isOpen_positiveCoeff hzp]
      exact hb i (hi.trans hk) _ hzstrip)
    (fun i hi hin ↦ by
      rw [iteratedFDerivWithin_univ]
      change ‖iteratedFDeriv ℝ i (fun w : ProfilePoint ↦ ((Γ ∘ Prod.snd) w, w.1)) z.val‖ ≤ D ^ i
      rw [iteratedFDeriv_prodMk (hΓ.comp contDiff_snd).contDiffAt contDiff_fst.contDiffAt (by simp)]
      refine (ContinuousMultilinearMap.opNorm_le_bound (show 0 ≤ D from zero_le_one.trans hD)
        (fun v ↦ ?_)).trans ?_
      · rw [ContinuousMultilinearMap.prod_apply, norm_prod_le_iff]
        refine ⟨?_, ?_⟩
        · apply (ContinuousMultilinearMap.le_opNorm _ _).trans
          apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
          exact (norm_iteratedFDeriv_linear_precomp_le hΓ
            (L := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
            (ContinuousLinearMap.norm_snd_le ℝ ℝ (ℝ × ℝ)) z.val i).trans
            ((hpar i hi (hin.trans hk) z.val.2).trans (le_max_right _ _))
        · exact (ContinuousMultilinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
            ((norm_iteratedFDeriv_fst_le z.val hi).trans hD)
            (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
      · simpa only [pow_one] using pow_le_pow_right₀ hD hi)
  rw [iteratedFDerivWithin_univ] at hcomp
  change ‖iteratedFDerivWithin ℝ k (Complex.ofRealCLM ∘ (g ∘ T)) (profileDomain a) z.val‖ ≤ _
  have hnorm : ‖Complex.ofRealCLM‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    simp only [Complex.ofRealCLM_apply, Complex.norm_real, one_mul, le_refl]
  have hcast := Complex.ofRealCLM.norm_iteratedFDeriv_comp_left (n := k) (x := z.val)
    hpull.contDiffAt (by simp : (k : ℕ∞ω) ≤ ∞)
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_profile_domain a)
    ((Complex.ofRealCLM.contDiff.comp hpull).contDiffAt.of_le (by simp)) z.property]
  refine hcast.trans ((mul_le_of_le_one_left (norm_nonneg _) hnorm).trans (hcomp.trans ?_))
  have hd : 0 ≤ C * inwardRadius z.val.1 ^ d * W (T z.val) :=
    mul_nonneg (mul_nonneg hC.le (pow_nonneg (zero_le_one.trans (one_le_inwardRadius _)) _))
      (hW _ hzstrip)
  calc
    _ = ((k.factorial : ℝ) * D ^ k) * (C * inwardRadius z.val.1 ^ d * W (T z.val)) := by ring
    _ ≤ ((n.factorial : ℝ) * D ^ n) * (C * inwardRadius z.val.1 ^ d * W (T z.val)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul (by exact_mod_cast Nat.factorial_le hk)
        (pow_le_pow_right₀ hD hk) (by positivity) (Nat.cast_nonneg _)) hd
    _ = _ := by change _ = _ * _ * W (T z.val); ring

private def contractRadius (t : ℝ) : ProfilePoint →L[ℝ] ProfilePoint :=
  (t • ContinuousLinearMap.id ℝ ℝ).prodMap (ContinuousLinearMap.id ℝ (ℝ × ℝ))

private theorem contractRadius_apply (t : ℝ) (z : ProfilePoint) :
    contractRadius t z = (t * z.1, z.2) := rfl

private theorem contractRadius_mem {a : ℝ} (ha : a ≤ 0) {t : ℝ} (ht : t ∈ Icc 0 1)
    {z : ProfilePoint} (hz : z ∈ profileDomain a) : contractRadius t z ∈ profileDomain a := by
  refine ⟨?_, mem_univ _⟩
  change a ≤ t * z.1
  calc
    a = t * a + (1 - t) * a := by ring
    _ ≤ t * z.1 + 0 := add_le_add (mul_le_mul_of_nonneg_left hz.1 ht.1)
      (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) ha)
    _ = _ := add_zero _

private theorem contDiff_contractRadius :
    ContDiff ℝ ∞ (fun p : ProfilePoint × ℝ ↦ contractRadius p.2 p.1) := by
  simp only [contractRadius_apply]
  fun_prop

private theorem norm_contractRadius_le {t : ℝ} (ht : t ∈ Icc 0 1) :
    ‖contractRadius t‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  rw [contractRadius_apply, one_mul, Prod.norm_def, norm_mul, Real.norm_eq_abs t,
    abs_of_nonneg ht.1]
  exact max_le ((mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (norm_fst_le z)) (norm_snd_le z)

private theorem norm_contractRadius_jet_le {a : ℝ} (ha : a ≤ 0)
    {g : ProfilePoint → ℂ} (hg : ContDiffOn ℝ ∞ g (profileDomain a))
    {z : ProfilePoint} (hz : z ∈ profileDomain a) {t : ℝ} (ht : t ∈ Icc 0 1) (n : ℕ) :
    ‖iteratedFDerivWithin ℝ n (g ∘ contractRadius t) (profileDomain a) z‖ ≤
      ‖iteratedFDerivWithin ℝ n g (profileDomain a) (contractRadius t z)‖ := by
  have hu := uniqueDiffOn_profile_domain a
  have hT := (hg.ftaylorSeriesWithin hu).comp_continuousAffineMap (contractRadius t).toContinuousAffineMap
  have he := (hT.mono (fun w hw ↦ contractRadius_mem ha ht hw)).eq_iteratedFDerivWithin_of_uniqueDiffOn
    (m := n) (by simp) hu hz
  change ‖iteratedFDerivWithin ℝ n (g ∘ (contractRadius t).toContinuousAffineMap) (profileDomain a) z‖ ≤ _
  rw [← he]
  change ‖ContinuousMultilinearMap.compContinuousLinearMap
    (iteratedFDerivWithin ℝ n g (profileDomain a) (contractRadius t z))
    (fun _ ↦ contractRadius t)‖ ≤ _
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (norm_contractRadius_le ht))

private def finiteJetSum (a : ℝ) (s : Finset WaveLattice) (f : WaveLattice → ProfilePoint → ℂ)
    (n j : ℕ) (x : ProfilePoint) : ℝ :=
  ∑ q ∈ s, latticeWeight q ^ j * ‖iteratedFDerivWithin ℝ n (f q) (profileDomain a) x‖

private theorem latticeWeight_pow_nonneg (q : WaveLattice) (j : ℕ) :
    0 ≤ latticeWeight q ^ j :=
  pow_nonneg (zero_le_one.trans (one_le_lattice_weight q)) j

private theorem finiteJetSum_mul_le {a : ℝ} {g : ProfilePoint → ℂ}
    {f : WaveLattice → ProfilePoint → ℂ}
    (hg : ContDiffOn ℝ ∞ g (profileDomain a))
    (hf : ∀ q, ContDiffOn ℝ ∞ (f q) (profileDomain a))
    (s : Finset WaveLattice) (z : profileDomain a) (n j : ℕ) {A B : ℝ} (hA : 0 ≤ A)
    (hgb : ∀ k ≤ n, ‖iteratedFDerivWithin ℝ k g (profileDomain a) z.val‖ ≤ A)
    (hfb : ∀ k ≤ n, finiteJetSum a s f k j z.val ≤ B) :
    finiteJetSum a s (fun q x ↦ g x * f q x) n j z.val ≤ (2 : ℝ) ^ n * (A * B) := by
  let D (k : ℕ) := ‖iteratedFDerivWithin ℝ k g (profileDomain a) z.val‖
  let F (k : ℕ) (q : WaveLattice) :=
    latticeWeight q ^ j * ‖iteratedFDerivWithin ℝ k (f q) (profileDomain a) z.val‖
  calc
    _ ≤ ∑ q ∈ s, ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (D k * F (n - k) q) := by
      unfold finiteJetSum
      apply Finset.sum_le_sum
      intro q _
      have h := mul_le_mul_of_nonneg_left (norm_iteratedFDerivWithin_mul_le hg (hf q)
        (uniqueDiffOn_profile_domain a) z.property (n := n) (by simp)) (latticeWeight_pow_nonneg q j)
      rw [Finset.mul_sum] at h
      refine h.trans_eq (Finset.sum_congr rfl fun k _ ↦ ?_)
      dsimp only [D, F]
      ring
    _ = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (D k * finiteJetSum a s f (n - k) j z.val) := by
      rw [Finset.sum_comm]
      simp only [finiteJetSum, F, Finset.mul_sum]
    _ ≤ ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (A * B) := by
      apply Finset.sum_le_sum
      intro k hk
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hgb k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)))
          (hfb _ (Nat.sub_le n k))
          (Finset.sum_nonneg fun q _ ↦ mul_nonneg (latticeWeight_pow_nonneg q j) (norm_nonneg _))
          hA) (Nat.cast_nonneg _)
    _ = _ := by
      rw [← Finset.sum_mul]
      congr 1
      exact_mod_cast Nat.sum_range_choose n

private theorem finiteJetSum_integral_le {a : ℝ} (ha : a ≤ 0)
    {g : WaveLattice → ProfilePoint → ℂ}
    (hg : ∀ q, ContDiffOn ℝ ∞ (g q) (profileDomain a))
    (s : Finset WaveLattice) (z : profileDomain a) (n j : ℕ) {C : ℝ}
    (hb : ∀ t ∈ Icc (0 : ℝ) 1, finiteJetSum a s g n j (contractRadius t z.val) ≤ C) :
    finiteJetSum a s (fun q x ↦ ∫ t in (0 : ℝ)..1, g q (contractRadius t x)) n j z.val ≤ C := by
  let F (q : WaveLattice) (t : ℝ) :=
    ‖iteratedFDerivWithin ℝ n (g q) (profileDomain a) (contractRadius t z.val)‖
  have hF (q : WaveLattice) : ContinuousOn (F q) (Icc 0 1) := by
    have hc : Continuous (fun t : ℝ ↦ contractRadius t z.val) :=
      contDiff_contractRadius.continuous.comp (continuous_const.prodMk continuous_id)
    exact ((hg q).continuousOn_iteratedFDerivWithin (m := n) (by simp)
      (uniqueDiffOn_profile_domain a)).norm.comp hc.continuousOn
      (fun _ ht ↦ contractRadius_mem ha ht z.property)
  have hG (q : WaveLattice) : ContDiffOn ℝ ∞
      (Function.uncurry fun x t ↦ g q (contractRadius t x))
      (profileDomain a ×ˢ Icc (0 : ℝ) 1) :=
    (hg q).comp contDiff_contractRadius.contDiffOn (fun _ h ↦ contractRadius_mem ha h.2 h.1)
  have h0 : (0 : ℝ) ≤ 1 := zero_le_one
  have hi (q : WaveLattice) : IntervalIntegrable (F q) volume 0 1 :=
    (hF q).intervalIntegrable_of_Icc h0
  have hsum : ContinuousOn (fun t ↦ finiteJetSum a s g n j (contractRadius t z.val)) (Icc 0 1) :=
    continuousOn_finsetSum _ (fun q _ ↦ continuousOn_const.mul (hF q))
  calc
    _ ≤ ∑ q ∈ s, latticeWeight q ^ j * ∫ t in (0 : ℝ)..1, F q t := by
      unfold finiteJetSum
      apply Finset.sum_le_sum
      intro q _
      apply mul_le_mul_of_nonneg_left _ (latticeWeight_pow_nonneg q j)
      rw [iteratedFDerivWithin_unit_intervalIntegral ((convex_Ici a).prod convex_univ)
        (uniqueDiffOn_profile_domain a) (hG q) n z.property]
      exact intervalIntegral.norm_integral_le_of_norm_le h0
        (Filter.Eventually.of_forall fun t ht ↦
          norm_contractRadius_jet_le ha (hg q) z.property (Ioc_subset_Icc_self ht) n)
        (hi q)
    _ = ∫ t in (0 : ℝ)..1, finiteJetSum a s g n j (contractRadius t z.val) := by
      change _ = ∫ t in (0 : ℝ)..1, ∑ q ∈ s, latticeWeight q ^ j * F q t
      rw [intervalIntegral.integral_finsetSum (fun q _ ↦ (hi q).const_mul (latticeWeight q ^ j))]
      exact Finset.sum_congr rfl fun q _ ↦
        (intervalIntegral.integral_const_mul (latticeWeight q ^ j) (F q)).symm
    _ ≤ ∫ _t in (0 : ℝ)..1, C :=
      intervalIntegral.integral_mono_on h0 (hsum.intervalIntegrable_of_Icc h0)
        (intervalIntegrable_const) hb
    _ = C := by simp

namespace SlowProfile

/-- The radius-zero normalized linear inverse preserves the rate `exp (r / Γ y)`
at every fixed slow derivative order and frequency weight. The constant and the
additional polynomial degree can be chosen using only the positive coefficient
interval, the derivative order, and the bound for the positive-order jets of
`Γ`. The estimate holds at the left endpoint and keeps the same frequency
weight. It applies to arbitrary forcing, in particular to angular means. -/
theorem jetSeminorm_layerProfileLinearInverseAtZero_le
    {lo hi : ℝ} (hlo : 0 < lo) (n : ℕ) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ loss : ℕ,
      ∀ (Γ : ℝ × ℝ → ℝ) (hΓ : ContDiff ℝ ∞ Γ)
      (hbox : ∀ y, lo ≤ Γ y ∧ Γ y ≤ hi),
      (∀ k, 1 ≤ k → k ≤ n → ∀ y, ‖iteratedFDeriv ℝ k Γ y‖ ≤ B) →
      ∀ {a : ℝ} (ha : a ≤ 0) (f : SlowProfile a) (j N : ℕ) {A : ℝ}, 0 ≤ A →
      (∀ k ≤ n, ∀ z : profileDomain a, z.val.1 ≤ 0 →
        f.jetSeminorm k j z ≤ A * (1 + |z.val.1|) ^ N * Real.exp (z.val.1 / Γ z.val.2)) →
      ∀ (z : profileDomain a), z.val.1 ≤ 0 →
        (layerProfileLinearInverseAtZero hΓ (fun y ↦ hlo.trans_le (hbox y).1) ha f).jetSeminorm
          n j z ≤ C * A * (1 + |z.val.1|) ^ (N + loss) * Real.exp (z.val.1 / Γ z.val.2) := by
  let W : CoeffPoint → ℝ := fun p ↦ Real.exp (p.2 / p.1)
  let P : CoeffPoint → ℝ := fun p ↦ p.2 * scalarSlope p
  let V : CoeffPoint → ℝ := fun p ↦ (scalarRoot p)⁻¹
  have hP : ContDiffOn ℝ ∞ P positiveCoeff := contDiff_snd.contDiffOn.mul scalarSlope_smooth
  have hV : ContDiffOn ℝ ∞ V positiveCoeff :=
    scalarRoot_smooth.inv (fun _ hp ↦ (layer_root_pos hp).ne')
  have hW (p : CoeffPoint) : 0 < W p := Real.exp_pos _
  obtain ⟨CP, hCP, dP, hPb⟩ := finite_polynomial_envelope (Finset.range (n + 1))
    (S := inwardStrip lo hi) (R := fun p ↦ inwardRadius p.2) (W := W)
    (fun p _ ↦ one_le_inwardRadius p.2) (fun p _ ↦ (hW p).le)
    (fun i _ ↦ scalarPrefactor_jet_bound hlo i)
  obtain ⟨CV, hCV, dV, hVb⟩ := finite_polynomial_envelope (Finset.range (n + 1))
    (S := inwardStrip lo hi) (R := fun p ↦ inwardRadius p.2) (W := fun p ↦ (W p)⁻¹)
    (fun p _ ↦ one_le_inwardRadius p.2) (fun p _ ↦ (inv_pos.mpr (hW p)).le)
    (fun i _ ↦ scalarInverseRoot_jet_bound hlo i)
  let L := (n.factorial : ℝ) * (max 1 B) ^ n
  have hL : 0 < L := by
    have : 0 < max 1 B := zero_lt_one.trans_le (le_max_left _ _)
    positivity
  let S := (2 : ℝ) ^ n
  have hS : 0 < S := by positivity
  refine ⟨S * (L * CP * (S * (L * CV))), by positivity, dV + dP, ?_⟩
  intro Γ hΓ hbox hpar a ha f j N A hA hf z hz
  let pref : ProfilePoint → ℂ := fun x ↦ P (Γ x.2, x.1)
  let recip : ProfilePoint → ℂ := fun x ↦ V (Γ x.2, x.1)
  have hT : ContDiff ℝ ∞ (fun x : ProfilePoint ↦ (Γ x.2, x.1)) :=
    (hΓ.comp contDiff_snd).prodMk contDiff_fst
  have hmap : MapsTo (fun x : ProfilePoint ↦ (Γ x.2, x.1)) univ positiveCoeff :=
    fun x _ ↦ hlo.trans_le (hbox x.2).1
  have hpref : ContDiffOn ℝ ∞ pref (profileDomain a) :=
    (Complex.ofRealCLM.contDiff.comp
      (contDiffOn_univ.mp (hP.comp hT.contDiffOn hmap))).contDiffOn
  have hrec : ContDiffOn ℝ ∞ recip (profileDomain a) :=
    (Complex.ofRealCLM.contDiff.comp
      (contDiffOn_univ.mp (hV.comp hT.contDiffOn hmap))).contDiffOn
  let g (q : WaveLattice) (x : ProfilePoint) := recip x * f.representative x q
  have hg (q : WaveLattice) : ContDiffOn ℝ ∞ (g q) (profileDomain a) :=
    hrec.mul (f.locallyRapid_representative.contDiffOn q)
  let I (q : WaveLattice) (x : ProfilePoint) :=
    ∫ t in (0 : ℝ)..1, g q (contractRadius t x)
  have hI (q : WaveLattice) : ContDiffOn ℝ ∞ (I q) (profileDomain a) := by
    apply contDiffOn_unit_intervalIntegral ((convex_Ici a).prod convex_univ)
      (uniqueDiffOn_profile_domain a)
    exact (hg q).comp contDiff_contractRadius.contDiffOn
      (fun _ ht ↦ contractRadius_mem ha ht.2 ht.1)
  let sol := layerProfileLinearInverseAtZero hΓ (fun y ↦ hlo.trans_le (hbox y).1) ha f
  have he (x : profileDomain a) (q : WaveLattice) : pref x.val * I q x.val = sol x q := by
    rw [layerProfileLinearInverseAtZero_apply, deriv_layer_root (hlo.trans_le (hbox x.val.2).1)]
    have hsub : (∫ t in (0 : ℝ)..x.val.1,
        f.representative (t, x.val.2) q / (layerRoot (Γ x.val.2) t : ℂ)) =
          (x.val.1 : ℂ) * I q x.val := by
      simpa only [I, g, recip, V, contractRadius_apply, Complex.ofReal_inv, div_eq_inv_mul,
        Complex.real_smul, mul_zero, mul_one, mul_comm x.val.1, zero_mul, one_mul, scalarRoot] using
        (intervalIntegral.smul_integral_comp_mul_left (a := (0 : ℝ)) (b := (1 : ℝ))
          (f := fun t ↦ f.representative (t, x.val.2) q /
            (layerRoot (Γ x.val.2) t : ℂ)) x.val.1).symm
    rw [hsub, ← mul_assoc]
    dsimp only [pref, P, scalarSlope, scalarRoot]
    rw [Complex.ofReal_mul, mul_comm (x.val.1 : ℂ)]
  have hR (x : ProfilePoint) : 0 ≤ inwardRadius x.1 := zero_le_one.trans (one_le_inwardRadius _)
  have hproduct (s : Finset WaveLattice) (x : profileDomain a) (hx : x.val.1 ≤ 0)
      (k : ℕ) (hk : k ≤ n) :
      finiteJetSum a s g k j x.val ≤ S * (L * CV) * A * inwardRadius x.val.1 ^ (N + dV) := by
    have hb (i : ℕ) (hi : i ≤ k) :
        finiteJetSum a s (fun q w ↦ f.representative w q) i j x.val ≤
          A * inwardRadius x.val.1 ^ N * W (Γ x.val.2, x.val.1) :=
      ((f.summable_jetSeminorm i j x).sum_le_tsum s
        (fun q _ ↦ mul_nonneg (latticeWeight_pow_nonneg q j) (norm_nonneg _))).trans
        (hf i (hi.trans hk) x hx)
    have h0 : 0 ≤ L * CV * inwardRadius x.val.1 ^ dV * (W (Γ x.val.2, x.val.1))⁻¹ := by
      have := hW (Γ x.val.2, x.val.1)
      have := hR x.val
      positivity
    refine (finiteJetSum_mul_le hrec f.locallyRapid_representative.contDiffOn s x k j
      h0 (fun i hi ↦ bound_pullback_scalar hlo hV
        (fun p _ ↦ (inv_pos.mpr (hW p)).le) n B hCV
        (fun m hm ↦ hVb m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm)))
        Γ hΓ hbox hpar x hx i (hi.trans hk)) hb).trans ?_
    calc
      _ = (2 : ℝ) ^ k * ((L * CV) * A * inwardRadius x.val.1 ^ (N + dV)) := by
        rw [pow_add]
        field_simp [(hW (Γ x.val.2, x.val.1)).ne']
      _ ≤ _ := by
        rw [show S * (L * CV) * A * inwardRadius x.val.1 ^ (N + dV) =
          S * ((L * CV) * A * inwardRadius x.val.1 ^ (N + dV)) by ring]
        have := hR x.val
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (by positivity)
  have hIb (s : Finset WaveLattice) (k : ℕ) (hk : k ≤ n) :
      finiteJetSum a s I k j z.val ≤ S * (L * CV) * A * inwardRadius z.val.1 ^ (N + dV) := by
    apply finiteJetSum_integral_le ha hg s z k j
    intro t ht
    let x : profileDomain a := ⟨contractRadius t z.val, contractRadius_mem ha ht z.property⟩
    have hx : x.val.1 ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht.1 hz
    refine (hproduct s x hx k hk).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    apply pow_le_pow_left₀ (hR _)
    change 1 + |t * z.val.1| ≤ 1 + |z.val.1|
    rw [abs_mul, abs_of_nonneg ht.1]
    exact add_le_add_right (mul_le_of_le_one_left (abs_nonneg _) ht.2) 1
  rw [jetSeminorm_eq_of_representative sol (fun x q ↦ pref x * I q x) he]
  unfold profileJetSeminorm
  apply Real.tsum_le_of_sum_le (fun q ↦ mul_nonneg (latticeWeight_pow_nonneg q j) (norm_nonneg _))
  intro s
  have h0 : 0 ≤ L * CP * inwardRadius z.val.1 ^ dP * W (Γ z.val.2, z.val.1) := by
    have := hW (Γ z.val.2, z.val.1)
    have := hR z.val
    positivity
  refine (finiteJetSum_mul_le hpref hI s z n j h0
    (fun i hi ↦ bound_pullback_scalar hlo hP (fun p _ ↦ (hW p).le) n B hCP
      (fun m hm ↦ hPb m (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))) Γ hΓ hbox hpar z hz i hi)
    (hIb s)).trans_eq ?_
  change _ = _ * A * inwardRadius z.val.1 ^ (N + (dV + dP)) * W (Γ z.val.2, z.val.1)
  rw [← Nat.add_assoc, pow_add]
  ring

/-- A solution of the linearized equation with zero trace at radius zero satisfies
the same bound as the inverse. This applies to the recursively determined mean
once its equation and its trace have been identified. -/
theorem jetSeminorm_le_of_layerProfileLinearOperator_eq
    {lo hi : ℝ} (hlo : 0 < lo) (n : ℕ) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ loss : ℕ,
      ∀ (Γ : ℝ × ℝ → ℝ) (hΓ : ContDiff ℝ ∞ Γ)
      (hbox : ∀ y, lo ≤ Γ y ∧ Γ y ≤ hi),
      (∀ k, 1 ≤ k → k ≤ n → ∀ y, ‖iteratedFDeriv ℝ k Γ y‖ ≤ B) →
      ∀ {a : ℝ} (ha : a ≤ 0) (b f : SlowProfile a) (j N : ℕ) {A : ℝ}, 0 ≤ A →
      layerProfileLinearOperator hΓ (fun y ↦ hlo.trans_le (hbox y).1) b = f →
      (∀ y, b (layerZeroPoint ha y) = 0) →
      (∀ k ≤ n, ∀ z : profileDomain a, z.val.1 ≤ 0 →
        f.jetSeminorm k j z ≤ A * (1 + |z.val.1|) ^ N * Real.exp (z.val.1 / Γ z.val.2)) →
      ∀ (z : profileDomain a), z.val.1 ≤ 0 →
        b.jetSeminorm n j z ≤ C * A * (1 + |z.val.1|) ^ (N + loss) * Real.exp (z.val.1 / Γ z.val.2) := by
  obtain ⟨C, hC, loss, hb⟩ := jetSeminorm_layerProfileLinearInverseAtZero_le (hi := hi) hlo n B
  refine ⟨C, hC, loss, ?_⟩
  intro Γ hΓ hbox hpar a ha b f j N A hA he hz hf z hr
  have h := layerProfileLinearInverseAtZero_layerProfileLinearOperator
    hΓ (fun y ↦ hlo.trans_le (hbox y).1) ha b hz
  rw [he] at h
  rw [← h]
  exact hb Γ hΓ hbox hpar ha f j N hA hf z hr

end SlowProfile

end

end NLW
