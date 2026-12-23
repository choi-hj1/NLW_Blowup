module

public import NLW.Angular.LayerProfileRoot
public import NLW.Angular.LayerProfileNormalize
public import NLW.Angular.ProfileSeminorm
import NLW.Angular.LayerRootJets
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform inward jets of the leading layer

The joint root estimates pass to operator norms and then to the slow-profile
seminorms. The weight retains the local value of the layer coefficient.
Subtracting the finite left-endpoint correction preserves this bound.
-/

public section

open Set
open scoped BigOperators ContDiff

namespace NLW.SlowProfile

private theorem finite_envelope {J X : Type*} (s : Finset J)
    (b w : X → ℝ) (hb : ∀ x, 1 ≤ b x) (hw : ∀ x, 0 ≤ w x)
    (g : J → X → ℝ)
    (hg : ∀ j ∈ s, ∃ C : ℝ, 0 ≤ C ∧ ∃ m : ℕ,
      ∀ x, g j x ≤ C * b x ^ m * w x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ m : ℕ, ∀ j ∈ s, ∀ x, g j x ≤ C * b x ^ m * w x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, le_rfl, 0, fun j hj ↦ (Finset.notMem_empty j hj).elim⟩
  | @insert j s hjs ih =>
    obtain ⟨C, hC, m, h₁⟩ := hg j (Finset.mem_insert_self _ _)
    obtain ⟨D, hD, l, h₂⟩ := ih fun k hk ↦ hg k (Finset.mem_insert_of_mem hk)
    refine ⟨C + D, add_nonneg hC hD, max m l, fun k hk x ↦ ?_⟩
    rcases Finset.mem_insert.mp hk with rfl | hk
    · exact (h₁ x).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul (le_add_of_nonneg_right hD) (pow_le_pow_right₀ (hb x) (le_max_left _ _))
          (by positivity [hb x]) (add_nonneg hC hD)) (hw x))
    · exact (h₂ k hk x).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul (le_add_of_nonneg_left hC) (pow_le_pow_right₀ (hb x) (le_max_right _ _))
          (by positivity [hb x]) (add_nonneg hC hD)) (hw x))

private def axis (b : Bool) : ℝ × ℝ := if b then (0, 1) else (1, 0)

private theorem norm_multilinear_le_of_axis {n : ℕ}
    (L : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ ℝ × ℝ) ℝ)
    {A : ℝ} (hA : 0 ≤ A) (h : ∀ v : Fin n → Bool, |L (axis ∘ v)| ≤ A) :
    ‖L‖ ≤ (2 : ℝ) ^ n * A := by
  classical
  refine L.opNorm_le_bound (mul_nonneg (by positivity) hA) fun v ↦ ?_
  let c (j : Fin n) (b : Bool) := if b then (v j).2 else (v j).1
  have hv : v = fun j ↦ ∑ b : Bool, c j b • axis b := by
    funext j
    simp [c, axis, Prod.smul_mk]
  have he : L v = ∑ u : Fin n → Bool, (∏ j, c j (u j)) • L (axis ∘ u) := by
    calc
      L v = L (fun j ↦ ∑ b : Bool, c j b • axis b) := congrArg (fun w ↦ L w) hv
      _ = _ := by
        change L.toMultilinearMap (fun j ↦ ∑ b, c j b • axis b) = _
        rw [L.toMultilinearMap.map_sum]
        exact Finset.sum_congr rfl fun u _ ↦ L.toMultilinearMap.map_smul_univ _ _
  rw [he]
  calc
    ‖∑ u : Fin n → Bool, (∏ j, c j (u j)) • L (axis ∘ u)‖ ≤
        ∑ u : Fin n → Bool, ‖(∏ j, c j (u j)) • L (axis ∘ u)‖ := norm_sum_le _ _
    _ ≤ ∑ _u : Fin n → Bool, (∏ j, ‖v j‖) * A := by
      apply Finset.sum_le_sum
      intro u _
      rw [norm_smul, norm_prod, Real.norm_eq_abs (L (axis ∘ u))]
      refine mul_le_mul (Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun j _ ↦ ?_))
        (h u) (abs_nonneg _) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
      cases hu : u j
      · simpa only [c, hu, Bool.false_eq_true, ite_false] using norm_fst_le (v j)
      · simpa only [c, hu, ite_true] using norm_snd_le (v j)
    _ = _ := by simp [Fintype.card_pi]; ring

private theorem outer_norm_bound {lo hi : ℝ} {g : ℝ × ℝ → ℝ}
    (h : ∀ n (v : Fin n → ℝ × ℝ), ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ,
      ∀ γ r, lo ≤ γ → γ ≤ hi → r ≤ 0 →
        |iteratedFDeriv ℝ n g (γ, r) v| ≤ C * (1 + |r|) ^ m * Real.exp (r / γ))
    (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ m : ℕ, ∀ j ≤ n, ∀ γ r, lo ≤ γ → γ ≤ hi → r ≤ 0 →
      ‖iteratedFDeriv ℝ j g (γ, r)‖ ≤ C * (1 + |r|) ^ m * Real.exp (r / γ) := by
  let X := {p : ℝ × ℝ // lo ≤ p.1 ∧ p.1 ≤ hi ∧ p.2 ≤ 0}
  let b (p : X) : ℝ := 1 + |p.val.2|
  let w (p : X) : ℝ := Real.exp (p.val.2 / p.val.1)
  have hb (p : X) : 1 ≤ b p := le_add_of_nonneg_right (abs_nonneg _)
  have hw (p : X) : 0 ≤ w p := (Real.exp_pos _).le
  have horders (j : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∃ m : ℕ, ∀ p : X,
      ‖iteratedFDeriv ℝ j g p.val‖ ≤ C * b p ^ m * w p := by
    obtain ⟨C, hC, m, H⟩ := finite_envelope Finset.univ b w hb hw
      (fun u : Fin j → Bool ↦ fun p ↦ |iteratedFDeriv ℝ j g p.val (axis ∘ u)|)
      (fun u _ ↦ by
        obtain ⟨C, hC, m, H⟩ := h j (axis ∘ u)
        exact ⟨C, hC.le, m, fun p ↦ H p.val.1 p.val.2 p.property.1
          p.property.2.1 p.property.2.2⟩)
    refine ⟨2 ^ j * C, mul_nonneg (by positivity) hC, m, fun p ↦ ?_⟩
    exact (norm_multilinear_le_of_axis _ (mul_nonneg (mul_nonneg hC (by positivity [hb p])) (hw p))
      (fun u ↦ H u (Finset.mem_univ _) p)).trans_eq (by ring)
  obtain ⟨C, hC, m, H⟩ := finite_envelope (Finset.range (n + 1)) b w hb hw
    (fun j p ↦ ‖iteratedFDeriv ℝ j g p.val‖) (fun j _ ↦ horders j)
  exact ⟨C, hC, m, fun j hj γ r hlo hhi hr ↦
    H j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)) ⟨(γ, r), hlo, hhi, hr⟩⟩

private theorem norm_iteratedFDeriv_fst_le (z : ProfilePoint) {j : ℕ} (hj : 1 ≤ j) :
    ‖iteratedFDeriv ℝ j (Prod.fst : ProfilePoint → ℝ) z‖ ≤ 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt hj)
  rw [← norm_iteratedFDeriv_fderiv,
    show fderiv ℝ (Prod.fst : ProfilePoint → ℝ) =
      fun _ ↦ ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ) from funext fun _ ↦ fderiv_fst]
  cases k with
  | zero => rw [norm_iteratedFDeriv_zero]; exact ContinuousLinearMap.norm_fst_le ℝ ℝ (ℝ × ℝ)
  | succ k => rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]; exact zero_le_one

private theorem norm_iteratedFDeriv_snd_comp_le {g : ℝ × ℝ → ℝ}
    (hg : ContDiff ℝ ∞ g) (z : ProfilePoint) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (g ∘ Prod.snd) z‖ ≤ ‖iteratedFDeriv ℝ j g z.2‖ := by
  let L := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)
  change ‖iteratedFDeriv ℝ j (g ∘ L) z‖ ≤ _
  rw [L.iteratedFDeriv_comp_right hg z (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ ℝ (ℝ × ℝ)))

private theorem jetSeminorm_zeroMode_ambient {a : ℝ} {g : ProfilePoint → ℝ}
    (hg : ContDiff ℝ ∞ g) (n k : ℕ) (z : profileDomain a) :
    (zeroMode (a := a) (Complex.ofRealCLM ∘ g)
      (Complex.ofRealCLM.contDiff.comp hg).contDiffOn).jetSeminorm n k z = ‖iteratedFDeriv ℝ n g z.val‖ := by
  rw [jetSeminorm_eq_of_representative _
    (fun x q ↦ (Complex.ofRealCLM ∘ g) x * latticeDelta q)
    (fun x q ↦ (zeroMode_apply _ _ x q).symm)]
  unfold profileJetSeminorm
  rw [tsum_eq_single (0 : WaveLattice)]
  · have hw : latticeWeight (0 : WaveLattice) = 1 := by norm_num [latticeWeight, quadHeight]
    simp only [hw, latticeDelta, ite_true, mul_one, one_pow, one_mul]
    change ‖iteratedFDerivWithin ℝ n (Complex.ofRealLI ∘ g) (profileDomain a) z.val‖ = _
    rw [Complex.ofRealLI.norm_iteratedFDerivWithin_comp_left hg.contDiffAt.contDiffWithinAt
        (uniqueDiffOn_profile_domain a) z.property (by simp),
      iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_profile_domain a)
        (hg.contDiffAt.of_le (by simp)) z.property]
  · intro q hq
    simp only [latticeDelta, ite_eq_right hq, mul_zero]
    change latticeWeight q ^ k * ‖iteratedFDerivWithin ℝ n (0 : ProfilePoint → ℂ) _ _‖ = 0
    rw [iteratedFDerivWithin_zero, Pi.zero_apply, norm_zero, mul_zero]

variable {ι : Type} (a : ι → ℝ) (Γ : ι → ℝ × ℝ → ℝ)
  (hΓ : ∀ i, ContDiff ℝ ∞ (Γ i)) {lo hi : ℝ} (hlo : 0 < lo)
  (hbox : ∀ i y, lo ≤ Γ i y ∧ Γ i y ≤ hi)
  (B : ℕ → ℝ) (hB : ∀ j, 1 ≤ j → ∀ i y, ‖iteratedFDeriv ℝ j (Γ i) y‖ ≤ B j)

include hΓ hlo hbox B hB in
private theorem pullback_norm_bound {g : ℝ × ℝ → ℝ}
    (hg : ∀ p : ℝ × ℝ, 0 < p.1 → ContDiffAt ℝ ∞ g p)
    (h : ∀ n (v : Fin n → ℝ × ℝ), ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ,
      ∀ γ r, lo ≤ γ → γ ≤ hi → r ≤ 0 →
        |iteratedFDeriv ℝ n g (γ, r) v| ≤ C * (1 + |r|) ^ m * Real.exp (r / γ))
    (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ m : ℕ, ∀ i (z : ProfilePoint), z.1 ≤ 0 →
      ‖iteratedFDeriv ℝ n (fun x : ProfilePoint ↦ g (Γ i x.2, x.1)) z‖ ≤
        C * (1 + |z.1|) ^ m * Real.exp (z.1 / Γ i z.2) := by
  obtain ⟨C, hC, m, H⟩ := outer_norm_bound h n
  let D : ℝ := 1 + ∑ j ∈ Finset.range (n + 1), |B j|
  have hD : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  refine ⟨(n.factorial : ℝ) * C * D ^ n, by positivity [hD], m, ?_⟩
  intro i z hz
  let T : ProfilePoint → ℝ × ℝ := fun x ↦ (Γ i x.2, x.1)
  let P : Set (ℝ × ℝ) := Prod.fst ⁻¹' Ioi (0 : ℝ)
  have hP : IsOpen P := isOpen_Ioi.preimage continuous_fst
  have hT : ContDiff ℝ ∞ T := ((hΓ i).comp contDiff_snd).prodMk contDiff_fst
  have hmap : range T ⊆ P := by
    rintro _ ⟨x, rfl⟩
    exact hlo.trans_le (hbox i x.2).1
  have hs : ContDiffOn ℝ ∞ g P := fun p hp ↦ (hg p hp).contDiffWithinAt
  change ‖iteratedFDeriv ℝ n (g ∘ T) z‖ ≤ _
  refine (norm_iteratedFDeriv_comp_le' hmap hP.uniqueDiffOn hs hT (by simp) z
    (C := C * (1 + |z.1|) ^ m * Real.exp (z.1 / Γ i z.2))
    (D := D) (fun j hj ↦ ?_) (fun j hj hjn ↦ ?_)).trans_eq (by ring)
  · rw [iteratedFDerivWithin_of_isOpen j hP (hmap (mem_range_self z))]
    exact H j hj _ _ (hbox i z.2).1 (hbox i z.2).2 hz
  · change ‖iteratedFDeriv ℝ j
      (fun x : ProfilePoint ↦ ((Γ i ∘ Prod.snd) x, x.1)) z‖ ≤ D ^ j
    rw [iteratedFDeriv_prodMk ((hΓ i).comp contDiff_snd).contDiffAt
      contDiff_fst.contDiffAt (by simp)]
    refine (ContinuousMultilinearMap.opNorm_le_bound (zero_le_one.trans hD)
      (fun v ↦ ?_)).trans ?_
    · rw [ContinuousMultilinearMap.prod_apply, norm_prod_le_iff]
      refine ⟨?_, ?_⟩
      · refine (ContinuousMultilinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
        refine (norm_iteratedFDeriv_snd_comp_le (hΓ i) z j).trans ((hB j hj i z.2).trans ?_)
        exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun k ↦ |B k|)
          (fun k _ ↦ abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hjn))).trans
          (le_add_of_nonneg_left zero_le_one))
      · exact (ContinuousMultilinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right ((norm_iteratedFDeriv_fst_le z hj).trans hD)
            (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
    · simpa only [pow_one] using pow_le_pow_right₀ hD hj

include B hB

/-- The leading layer velocity has uniform exponential-polynomial bounds in every
slow jet seminorm on the nonpositive radial interval. -/
theorem exists_uniform_jetSeminorm_layerProfileU₀_le_exp_poly :
    ∀ n k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ m : ℕ, ∀ i (x : profileDomain (a i)), x.val.1 ≤ 0 →
      (layerProfileU₀ (a i) (Γ i) (hΓ i) (fun y ↦ hlo.trans_le (hbox i y).1)).jetSeminorm n k x ≤
        C * (1 + |x.val.1|) ^ m * Real.exp (x.val.1 / Γ i x.val.2) := by
  intro n k
  obtain ⟨C, hC, m, H⟩ := pullback_norm_bound Γ hΓ hlo hbox B hB
    (fun p hp ↦ contDiffAt_layer_root (r := p.2) hp)
    (iteratedFDeriv_layer_root_left_bound hlo) n
  refine ⟨C, hC, m, fun i x hx ↦ ?_⟩
  rw [layerProfileU₀, jetSeminorm_zeroMode_ambient
    (contDiff_layerProfileRoot (hΓ i) (fun y ↦ hlo.trans_le (hbox i y).1))]
  exact H i x.val hx

/-- The leading potential normalized at the inward end has the same type of
uniform slow jet estimates as the leading layer velocity. -/
theorem exists_uniform_jetSeminorm_layerProfileH₀_le_exp_poly :
    ∀ n k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ m : ℕ, ∀ i (x : profileDomain (a i)), x.val.1 ≤ 0 →
      (layerProfileH₀ (a i) (Γ i) (hΓ i) (fun y ↦ hlo.trans_le (hbox i y).1)).jetSeminorm n k x ≤
        C * (1 + |x.val.1|) ^ m * Real.exp (x.val.1 / Γ i x.val.2) := by
  intro n k
  obtain ⟨C, hC, m, H⟩ := pullback_norm_bound Γ hΓ hlo hbox B hB
    (fun p hp ↦ contDiffAt_layer_primitive (r := p.2) hp)
    (iteratedFDeriv_layer_primitive_left_bound hlo) n
  refine ⟨C, hC, m, fun i x hx ↦ ?_⟩
  rw [layerProfileH₀, jetSeminorm_zeroMode_ambient
    (contDiff_layerProfilePrimitive (hΓ i) (fun y ↦ hlo.trans_le (hbox i y).1))]
  exact H i x.val hx


omit B hB

private noncomputable def endpointAffine (r : ℝ) : ProfilePoint →ᴬ[ℝ] ProfilePoint :=
  ((0 : ProfilePoint →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).toContinuousAffineMap +
    ContinuousAffineMap.const ℝ ProfilePoint (r, (0, 0))

private theorem endpointAffine_apply (r : ℝ) (z : ProfilePoint) :
    endpointAffine r z = (r, z.2) := by
  change ((0 : ℝ) + r, z.2 + 0) = _
  rw [zero_add, add_zero]

private theorem norm_endpointAffine_contLinear_le (r : ℝ) :
    ‖(endpointAffine r).contLinear‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ ?_
  rw [endpointAffine, ContinuousAffineMap.add_contLinear,
    ContinuousLinearMap.toContinuousAffineMap_contLinear, ContinuousAffineMap.const_contLinear,
    add_zero]
  change ‖((0 : ℝ), z.2)‖ ≤ 1 * ‖z‖
  rw [one_mul, Prod.norm_def, Prod.norm_def, norm_zero]
  exact max_le_max (norm_nonneg _) le_rfl

private theorem contDiff_endpoint (r : ℝ) :
    ContDiff ℝ ∞ (fun z : ProfilePoint ↦ (r, z.2)) :=
  contDiff_const.prodMk contDiff_snd

private theorem norm_iteratedFDeriv_endpoint_le {g : ProfilePoint → ℝ}
    (hg : ContDiff ℝ ∞ g) (r : ℝ) (n : ℕ) (z : ProfilePoint) :
    ‖iteratedFDeriv ℝ n (fun x : ProfilePoint ↦ g (r, x.2)) z‖ ≤
      ‖iteratedFDeriv ℝ n g (r, z.2)‖ := by
  have h := ((hg.contDiffOn (s := (univ : Set ProfilePoint))).ftaylorSeriesWithin
    uniqueDiffOn_univ).comp_continuousAffineMap (endpointAffine r)
  have he := h.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := n) (by simp)
    (show UniqueDiffOn ℝ ((endpointAffine r) ⁻¹' univ) by rw [preimage_univ]; exact uniqueDiffOn_univ)
    (show z ∈ (endpointAffine r) ⁻¹' univ from mem_univ _)
  simp only [preimage_univ, iteratedFDerivWithin_univ] at he
  have he' : ContinuousMultilinearMap.compContinuousLinearMap
      (iteratedFDeriv ℝ n g (endpointAffine r z)) (fun _ ↦ (endpointAffine r).contLinear) =
      iteratedFDeriv ℝ n (g ∘ endpointAffine r) z := by
    simpa only [ftaylorSeriesWithin, iteratedFDerivWithin_univ] using he
  have hfun : (fun x : ProfilePoint ↦ g (r, x.2)) = g ∘ endpointAffine r :=
    funext fun x ↦ congrArg g (endpointAffine_apply r x).symm
  rw [hfun, ← he']
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, endpointAffine_apply]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (norm_endpointAffine_contLinear_le r))

private theorem jetSeminorm_radialSliceExtension_zeroMode_le {l r : ℝ}
    (hlr : l ≤ r) {g : ProfilePoint → ℝ} (hg : ContDiff ℝ ∞ g)
    (n k : ℕ) (x : profileDomain l) :
    ((zeroMode (a := l) (Complex.ofRealCLM ∘ g)
      (Complex.ofRealCLM.contDiff.comp hg).contDiffOn).radialSliceExtension hlr).jetSeminorm n k x ≤
    (zeroMode (a := l) (Complex.ofRealCLM ∘ g)
      (Complex.ofRealCLM.contDiff.comp hg).contDiffOn).jetSeminorm n k ⟨(r, x.val.2), hlr, mem_univ _⟩ := by
  have hs := hg.comp (contDiff_endpoint r)
  have he : (zeroMode (Complex.ofRealCLM ∘ g)
      (Complex.ofRealCLM.contDiff.comp hg).contDiffOn).radialSliceExtension hlr =
      zeroMode (Complex.ofRealCLM ∘ fun z : ProfilePoint ↦ g (r, z.2))
        (Complex.ofRealCLM.contDiff.comp hs).contDiffOn := by
    apply ext
    intro z q
    rw [radialSliceExtension_apply, zeroMode_apply, zeroMode_apply]
    rfl
  let y : profileDomain l := ⟨(r, x.val.2), hlr, mem_univ _⟩
  calc
    _ = ‖iteratedFDeriv ℝ n (fun z : ProfilePoint ↦ g (r, z.2)) x.val‖ :=
      (congrArg (fun u : SlowProfile l ↦ u.jetSeminorm n k x) he).trans
        (jetSeminorm_zeroMode_ambient (g := fun z ↦ g (r, z.2)) hs n k x)
    _ ≤ ‖iteratedFDeriv ℝ n g y.val‖ := norm_iteratedFDeriv_endpoint_le hg r n x.val
    _ = _ := (jetSeminorm_zeroMode_ambient hg n k y).symm

include B hB

/-- The correction subtracted to normalize the leading potential at a finite
left endpoint is controlled in every slow jet seminorm by the inward weight
at that endpoint, uniformly in its location. -/
theorem exists_uniform_jetSeminorm_layerProfileH₀_left_correction_le_exp_poly :
    ∀ n k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ m : ℕ, ∀ i, a i ≤ 0 →
      ∀ x : profileDomain (a i),
        ((layerProfileH₀ (a i) (Γ i) (hΓ i) (fun y ↦ hlo.trans_le (hbox i y).1)).radialSliceExtension le_rfl).jetSeminorm n k x ≤
          C * (1 + |a i|) ^ m * Real.exp (a i / Γ i x.val.2) := by
  intro n k
  obtain ⟨C, hC, m, H⟩ := exists_uniform_jetSeminorm_layerProfileH₀_le_exp_poly
    a Γ hΓ hlo hbox B hB n k
  refine ⟨C, hC, m, fun i ha x ↦ ?_⟩
  have h := H i ⟨(a i, x.val.2), le_rfl, mem_univ _⟩ ha
  unfold layerProfileH₀ at h ⊢
  exact (jetSeminorm_radialSliceExtension_zeroMode_le le_rfl
    (contDiff_layerProfilePrimitive (hΓ i) (fun y ↦ hlo.trans_le (hbox i y).1)) n k x).trans h

omit B hB in
private theorem exp_poly_left_le {γ hi r t : ℝ} (hγ : 0 < γ) (hhi : γ ≤ hi)
    (htr : t ≤ r) (hr : r ≤ 0) (m : ℕ) :
    (1 + |t|) ^ m * Real.exp (t / γ) ≤
      (((1 + hi) ^ m * (m.factorial : ℝ)) * Real.exp 1) *
        ((1 + |r|) ^ m * Real.exp (r / γ)) := by
  have hhi₀ := hγ.trans_le hhi
  let d := r - t
  have hd : 0 ≤ d := sub_nonneg.mpr htr
  have hbase : 1 + |t| ≤ (1 + |r|) * (1 + d) := by
    rw [abs_of_nonpos (htr.trans hr), abs_of_nonpos hr]
    dsimp [d]
    nlinarith only [mul_nonneg (neg_nonneg.mpr hr) hd]
  have hdhi := div_nonneg hd hhi₀.le
  have hscale : 1 + d ≤ (1 + hi) * (1 + d / hi) := by
    have he := mul_div_cancel₀ d hhi₀.ne'
    nlinarith only [he, hdhi, hhi₀]
  have hpow := Real.pow_div_factorial_le_exp (1 + d / hi) (by positivity) m
  rw [div_le_iff₀ (by positivity : 0 < (m.factorial : ℝ))] at hpow
  have hs : t / γ + (1 + d / hi) ≤ r / γ + 1 := by
    have hh := div_le_div_of_nonneg_left hd hγ hhi
    change d / hi ≤ (r - t) / γ at hh
    rw [sub_div r t γ] at hh
    linarith only [hh]
  calc
    _ ≤ ((1 + |r|) * (1 + d)) ^ m * Real.exp (t / γ) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hbase _) (Real.exp_pos _).le
    _ ≤ (1 + |r|) ^ m * ((1 + hi) * (1 + d / hi)) ^ m * Real.exp (t / γ) := by
      rw [mul_pow ((1 + |r|) : ℝ)]
      gcongr
    _ ≤ (1 + |r|) ^ m * ((1 + hi) ^ m *
        (Real.exp (1 + d / hi) * (m.factorial : ℝ))) * Real.exp (t / γ) := by
      rw [mul_pow ((1 + hi) : ℝ)]
      gcongr
    _ = (1 + |r|) ^ m * ((1 + hi) ^ m * (m.factorial : ℝ)) *
        Real.exp (t / γ + (1 + d / hi)) := by simp only [Real.exp_add]; ring
    _ ≤ (1 + |r|) ^ m * ((1 + hi) ^ m * (m.factorial : ℝ)) *
        Real.exp (r / γ + 1) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hs) (by positivity)
    _ = _ := by simp only [Real.exp_add]; ring

omit B hB in
private theorem normalizeRadial_eq_sub_left {l : ℝ} (u : SlowProfile l) :
    u.normalizeRadial (r₀ := l) le_rfl =
      u - u.radialSliceExtension (r₀ := l) le_rfl := by
  apply ext
  intro x q
  let y : profileDomain l := ⟨(l, x.val.2), le_rfl, mem_univ _⟩
  have hm : MapsTo (fun t : ℝ ↦ (t, x.val.2)) (Ici l) (profileDomain l) :=
    fun _ ht ↦ ⟨ht, mem_univ _⟩
  have hc (v : SlowProfile l) : ContinuousOn (fun t : ℝ ↦ v.representative (t, x.val.2) q)
      (Ici l) :=
    (v.locallyRapid_representative.contDiffOn q).continuousOn.comp
      (continuous_id.prodMk continuous_const).continuousOn hm
  have hsub : uIcc l x.val.1 ⊆ Ici l := by
    rw [uIcc_of_le x.property.1]
    exact fun _ ht ↦ ht.1
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right
    ((hc u).mono hsub) (fun t ht ↦ ?_)
    (((hc (kappaDerivation l u)).mono hsub).intervalIntegrable)
  · rw [normalizeRadial_apply_eq_integral, hFTC, u.representative_apply x q, u.representative_apply y q]
    change u x q - u y q = eval x (u - u.radialSliceExtension le_rfl) q
    rw [map_sub, RapidSeries.sub_apply]
    change u x q - u y q = u x q - u.radialSliceExtension le_rfl x q
    rw [radialSliceExtension_apply]
  · rw [min_eq_left x.property.1] at ht
    let z : profileDomain l := ⟨(t, x.val.2), ht.1.le, mem_univ _⟩
    rw [(kappaDerivation l u).representative_apply z q]
    exact ((u.hasDerivWithinAt_radialLine z q).hasDerivAt (Ici_mem_nhds ht.1)).hasDerivWithinAt

/-- The leading potential normalized at the actual finite left endpoint retains
the local exponential weight on the whole nonpositive part of the slow domain. -/
theorem exists_uniform_jetSeminorm_normalizeRadial_layerProfileH₀_le_exp_poly :
    ∀ n k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∃ m : ℕ, ∀ i (x : profileDomain (a i)), x.val.1 ≤ 0 →
      ((layerProfileH₀ (a i) (Γ i) (hΓ i) (fun y ↦ hlo.trans_le (hbox i y).1)).normalizeRadial le_rfl).jetSeminorm n k x ≤
        C * (1 + |x.val.1|) ^ m * Real.exp (x.val.1 / Γ i x.val.2) := by
  intro n k
  obtain ⟨C, hC, m, H⟩ := exists_uniform_jetSeminorm_layerProfileH₀_le_exp_poly
    a Γ hΓ hlo hbox B hB n k
  let K := ((1 + hi) ^ m * (m.factorial : ℝ)) * Real.exp 1
  refine ⟨C + C * |K|, by positivity, m, fun i x hx ↦ ?_⟩
  let u := layerProfileH₀ (a i) (Γ i) (hΓ i) (fun y ↦ hlo.trans_le (hbox i y).1)
  let v := u.radialSliceExtension (r₀ := a i) le_rfl
  have hv : v.jetSeminorm n k x ≤ C * (1 + |a i|) ^ m * Real.exp (a i / Γ i x.val.2) :=
    (jetSeminorm_radialSliceExtension_zeroMode_le le_rfl
      (contDiff_layerProfilePrimitive (hΓ i) (fun y ↦ hlo.trans_le (hbox i y).1)) n k x).trans
      (H i ⟨(a i, x.val.2), le_rfl, mem_univ _⟩ (x.property.1.trans hx))
  have hneg : (-v).jetSeminorm n k x = v.jetSeminorm n k x := by
    rw [← neg_one_smul ℚ v, jetSeminorm_rat_smul]
    simp
  have hK := exp_poly_left_le (hlo.trans_le (hbox i x.val.2).1) (hbox i x.val.2).2
    x.property.1 hx m
  change (u.normalizeRadial (r₀ := a i) le_rfl).jetSeminorm n k x ≤ _
  rw [normalizeRadial_eq_sub_left, sub_eq_add_neg]
  change (u + -v).jetSeminorm n k x ≤ _
  refine (jetSeminorm_add_le u (-v) n k x).trans ?_
  rw [hneg]
  calc
    _ ≤ C * (1 + |x.val.1|) ^ m * Real.exp (x.val.1 / Γ i x.val.2) +
        C * (1 + |a i|) ^ m * Real.exp (a i / Γ i x.val.2) := add_le_add (H i x hx) hv
    _ ≤ C * (1 + |x.val.1|) ^ m * Real.exp (x.val.1 / Γ i x.val.2) +
        C * (|K| * ((1 + |x.val.1|) ^ m * Real.exp (x.val.1 / Γ i x.val.2))) := by
      rw [mul_assoc C ((1 + |a i|) ^ m)]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (hK.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))) hC)
    _ = _ := by ring

end NLW.SlowProfile
