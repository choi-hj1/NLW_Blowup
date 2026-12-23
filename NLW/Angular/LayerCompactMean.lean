module

public import NLW.Angular.LayerMeanAtZero
public import NLW.Angular.ProfileSeminorm

import all NLW.Angular.LayerLinearDecay
import NLW.Angular.WithinIntegration
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Compact radial bounds for the zero-normalized layer mean solver

On the nonnegative radial interval the root factors have uniformly bounded jets
on the compact coefficient–radius rectangle. The unit-interval representation
of the primitive samples the forcing between zero and the evaluation radius.
-/

public section

open Set MeasureTheory
open scoped ContDiff

namespace NLW

noncomputable section

private theorem exists_compact_pullback_jet_bound {lo hi : ℝ} (hlo : 0 < lo)
    (R : ℝ) (n : ℕ) (B : ℝ) {g : ℝ × ℝ → ℂ} (hg : ContDiffOn ℝ ∞ g positiveCoeff) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Γ : ℝ × ℝ → ℝ), ContDiff ℝ ∞ Γ →
      (∀ y, lo ≤ Γ y ∧ Γ y ≤ hi) →
      (∀ i, 1 ≤ i → i ≤ n → ∀ y, ‖iteratedFDeriv ℝ i Γ y‖ ≤ B) →
      ∀ {a : ℝ} (z : profileDomain a), z.val.1 ∈ Icc 0 R → ∀ k ≤ n,
        ‖iteratedFDerivWithin ℝ k (fun x : ProfilePoint ↦ g (Γ x.2, x.1))
          (profileDomain a) z.val‖ ≤ C := by
  let K := Icc lo hi ×ˢ Icc 0 R
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKU : K ⊆ positiveCoeff := fun p hp ↦ hlo.trans_le hp.1.1
  have hcompact (i : ℕ) : ∃ H : ℝ, ∀ p ∈ K, ‖iteratedFDeriv ℝ i g p‖ ≤ H := by
    obtain ⟨H, hH⟩ := hK.bddAbove_image
      (((hg.continuousOn_iteratedFDerivWithin (m := i) (by simp)
        isOpen_positiveCoeff.uniqueDiffOn).norm).mono hKU)
    refine ⟨H, fun p hp ↦ ?_⟩
    rw [← iteratedFDerivWithin_of_isOpen i isOpen_positiveCoeff (hKU hp)]
    exact hH (mem_image_of_mem _ hp)
  choose H hH using hcompact
  let M := 1 + ∑ i ∈ Finset.range (n + 1), |H i|
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one
    (le_add_of_nonneg_right (Finset.sum_nonneg fun i _ ↦ abs_nonneg (H i)))
  have hMb (i : ℕ) (hi : i ≤ n) (p : ℝ × ℝ) (hp : p ∈ K) :
      ‖iteratedFDeriv ℝ i g p‖ ≤ M :=
    (hH i p hp).trans ((le_abs_self _).trans
      ((Finset.single_le_sum (f := fun i ↦ |H i|) (fun i _ ↦ abs_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans
        (le_add_of_nonneg_left zero_le_one)))
  let D := max 1 B
  have hD : 1 ≤ D := le_max_left _ _
  refine ⟨(n.factorial : ℝ) * M * D ^ n, by positivity [hD], ?_⟩
  intro Γ hΓ hbox hpar a z hz k hk
  let T : ProfilePoint → ℝ × ℝ := fun x ↦ (Γ x.2, x.1)
  have hT : ContDiff ℝ ∞ T := (hΓ.comp contDiff_snd).prodMk contDiff_fst
  have hmap : range T ⊆ positiveCoeff := by
    rintro _ ⟨x, rfl⟩
    exact hlo.trans_le (hbox x.2).1
  have hTK : T z.val ∈ K := ⟨hbox z.val.2, hz⟩
  have hs : ContDiff ℝ ∞ (g ∘ T) :=
    contDiffOn_univ.mp (hg.comp hT.contDiffOn (fun x _ ↦ hmap (mem_range_self x)))
  have hTbound (i : ℕ) (hi : 1 ≤ i) (hik : i ≤ k) :
      ‖iteratedFDeriv ℝ i T z.val‖ ≤ D ^ i := by
    change ‖iteratedFDeriv ℝ i (fun x : ProfilePoint ↦ ((Γ ∘ Prod.snd) x, x.1)) z.val‖ ≤ _
    rw [iteratedFDeriv_prodMk (hΓ.comp contDiff_snd).contDiffAt contDiff_fst.contDiffAt (by simp)]
    refine (ContinuousMultilinearMap.opNorm_le_bound (zero_le_one.trans hD) (fun v ↦ ?_)).trans ?_
    · rw [ContinuousMultilinearMap.prod_apply, norm_prod_le_iff]
      have hv : 0 ≤ ∏ l, ‖v l‖ := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
      exact ⟨(ContinuousMultilinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
        ((norm_iteratedFDeriv_linear_precomp_le hΓ
          (L := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
          (ContinuousLinearMap.norm_snd_le ℝ ℝ (ℝ × ℝ)) z.val i).trans
            ((hpar i hi (hik.trans hk) z.val.2).trans (le_max_right _ _))) hv),
        (ContinuousMultilinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
          ((norm_iteratedFDeriv_fst_le z.val hi).trans hD) hv)⟩
    · simpa only [pow_one] using pow_le_pow_right₀ hD hi
  change ‖iteratedFDerivWithin ℝ k (g ∘ T) (profileDomain a) z.val‖ ≤ _
  rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_profile_domain a)
    (hs.contDiffAt.of_le (by simp)) z.property]
  refine (norm_iteratedFDeriv_comp_le' hmap isOpen_positiveCoeff.uniqueDiffOn hg hT (by simp)
    z.val (C := M) (D := D) (fun i hi ↦ ?_) hTbound).trans ?_
  · rw [iteratedFDerivWithin_of_isOpen i isOpen_positiveCoeff (hKU hTK)]
    exact hMb i (hi.trans hk) _ hTK
  · exact mul_le_mul
      (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hk) hM.le)
      (pow_le_pow_right₀ hD hk) (by positivity [hD]) (by positivity)

namespace SlowProfile

/-- On the radial interval `[0,R]`, the radius-zero normalized linear inverse
is bounded in the order-`n` slow jet seminorm by a common bound for the source
jets through order `n`. The constant is uniform in the left endpoint, the
frequency weight, and all coefficient fields in the prescribed positive box
with the prescribed derivative bound. -/
theorem jetSeminorm_layerProfileLinearInverseAtZero_le_on_Icc
    {lo hi : ℝ} (hlo : 0 < lo) (R : ℝ) (n : ℕ) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Γ : ℝ × ℝ → ℝ) (hΓ : ContDiff ℝ ∞ Γ)
      (hbox : ∀ y, lo ≤ Γ y ∧ Γ y ≤ hi),
      (∀ k, 1 ≤ k → k ≤ n → ∀ y, ‖iteratedFDeriv ℝ k Γ y‖ ≤ B) →
      ∀ {a : ℝ} (ha : a ≤ 0) (f : SlowProfile a) (j : ℕ) {A : ℝ}, 0 ≤ A →
      (∀ k ≤ n, ∀ z : profileDomain a, z.val.1 ∈ Icc 0 R → f.jetSeminorm k j z ≤ A) →
      ∀ (z : profileDomain a), z.val.1 ∈ Icc 0 R →
        (layerProfileLinearInverseAtZero hΓ (fun y ↦ hlo.trans_le (hbox y).1) ha f).jetSeminorm
          n j z ≤ C * A := by
  let P : ℝ × ℝ → ℂ := fun p ↦ ((p.2 * scalarSlope p : ℝ) : ℂ)
  let V : ℝ × ℝ → ℂ := fun p ↦ (((scalarRoot p)⁻¹ : ℝ) : ℂ)
  have hP : ContDiffOn ℝ ∞ P positiveCoeff :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (contDiff_snd.contDiffOn.mul scalarSlope_smooth)
  have hV : ContDiffOn ℝ ∞ V positiveCoeff :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      (scalarRoot_smooth.inv (fun _ hp ↦ (layer_root_pos hp).ne'))
  obtain ⟨CP, hCP, hPb⟩ := exists_compact_pullback_jet_bound (hi := hi) hlo R n B hP
  obtain ⟨CV, hCV, hVb⟩ := exists_compact_pullback_jet_bound (hi := hi) hlo R n B hV
  let S := (2 : ℝ) ^ n
  have hS : 0 < S := by positivity
  refine ⟨S * (CP * (S * CV)), by positivity, ?_⟩
  intro Γ hΓ hbox hpar a ha f j A hA hf z hz
  let pref : ProfilePoint → ℂ := fun x ↦ P (Γ x.2, x.1)
  let recip : ProfilePoint → ℂ := fun x ↦ V (Γ x.2, x.1)
  have hT : ContDiff ℝ ∞ (fun x : ProfilePoint ↦ (Γ x.2, x.1)) :=
    (hΓ.comp contDiff_snd).prodMk contDiff_fst
  have hmap : MapsTo (fun x : ProfilePoint ↦ (Γ x.2, x.1)) (profileDomain a) positiveCoeff :=
    fun x _ ↦ hlo.trans_le (hbox x.2).1
  have hpref : ContDiffOn ℝ ∞ pref (profileDomain a) := hP.comp hT.contDiffOn hmap
  have hrec : ContDiffOn ℝ ∞ recip (profileDomain a) := hV.comp hT.contDiffOn hmap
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
  have hIb (s : Finset WaveLattice) (k : ℕ) (hk : k ≤ n) :
      finiteJetSum a s I k j z.val ≤ S * (CV * A) := by
    apply finiteJetSum_integral_le ha hg s z k j
    intro t ht
    let x : profileDomain a := ⟨contractRadius t z.val, contractRadius_mem ha ht z.property⟩
    have hx : x.val.1 ∈ Icc 0 R := by
      change t * z.val.1 ∈ Icc 0 R
      exact ⟨mul_nonneg ht.1 hz.1, (mul_le_of_le_one_left hz.1 ht.2).trans hz.2⟩
    refine (finiteJetSum_mul_le hrec f.locallyRapid_representative.contDiffOn s x k j (B := A)
      hCV.le (fun i hi ↦ hVb Γ hΓ hbox hpar x hx i (hi.trans hk)) (fun i hi ↦ ?_)).trans ?_
    · exact ((f.summable_jetSeminorm i j x).sum_le_tsum s
        (fun q _ ↦ mul_nonneg (latticeWeight_pow_nonneg q j) (norm_nonneg _))).trans
        (hf i (hi.trans hk) x hx)
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (mul_nonneg hCV.le hA)
  rw [jetSeminorm_eq_of_representative sol (fun x q ↦ pref x * I q x) he]
  unfold profileJetSeminorm
  apply Real.tsum_le_of_sum_le (fun q ↦ mul_nonneg (latticeWeight_pow_nonneg q j) (norm_nonneg _))
  intro s
  refine (finiteJetSum_mul_le hpref hI s z n j hCP.le (hPb Γ hΓ hbox hpar z hz)
    (hIb s)).trans_eq ?_
  change S * (CP * (S * (CV * A))) = _
  ring

/-- A solution of the linear layer equation with zero trace at radius zero
satisfies the compact radial jet bound in terms of its forcing. -/
theorem jetSeminorm_le_on_Icc_of_layerProfileLinearOperator_eq
    {lo hi : ℝ} (hlo : 0 < lo) (R : ℝ) (n : ℕ) (B : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Γ : ℝ × ℝ → ℝ) (hΓ : ContDiff ℝ ∞ Γ)
      (hbox : ∀ y, lo ≤ Γ y ∧ Γ y ≤ hi),
      (∀ k, 1 ≤ k → k ≤ n → ∀ y, ‖iteratedFDeriv ℝ k Γ y‖ ≤ B) →
      ∀ {a : ℝ} (ha : a ≤ 0) (b f : SlowProfile a) (j : ℕ) {A : ℝ}, 0 ≤ A →
      layerProfileLinearOperator hΓ (fun y ↦ hlo.trans_le (hbox y).1) b = f →
      (∀ y, b (layerZeroPoint ha y) = 0) →
      (∀ k ≤ n, ∀ z : profileDomain a, z.val.1 ∈ Icc 0 R → f.jetSeminorm k j z ≤ A) →
      ∀ (z : profileDomain a), z.val.1 ∈ Icc 0 R → b.jetSeminorm n j z ≤ C * A := by
  obtain ⟨C, hC, hb⟩ := jetSeminorm_layerProfileLinearInverseAtZero_le_on_Icc (hi := hi) hlo R n B
  refine ⟨C, hC, ?_⟩
  intro Γ hΓ hbox hpar a ha b f j A hA he hzero hf z hz
  have h := layerProfileLinearInverseAtZero_layerProfileLinearOperator
    hΓ (fun y ↦ hlo.trans_le (hbox y).1) ha b hzero
  rw [he] at h
  rw [← h]
  exact hb Γ hΓ hbox hpar ha f j hA hf z hz

end SlowProfile

end

end NLW
