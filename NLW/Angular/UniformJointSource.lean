module

public import NLW.Angular.JointJetBound
public import NLW.Angular.ProfileSeminorm
public import NLW.Angular.TaperSeparation

import NLW.Angular.ChartSourceJets
import NLW.Angular.ProfileDivision
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Uniform mixed jets of the inward joint source

The joint lattice coefficient is selected before chart projection and tapering.
The time derivatives are taken on the closed slow-time half-line.
-/

public section

open Set
open scoped ContDiff Pointwise

namespace NLW

noncomputable section

variable {a : ℝ}

private theorem time_slice_jets {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × E → F}
    (hf : ContDiffOn ℝ ∞ f (Ici a ×ˢ (univ : Set E))) (m : ℕ) :
    let s := Ici a ×ˢ (univ : Set E)
    let g := fun z : ℝ × E ↦ iteratedDerivWithin m (fun t ↦ f (t, z.2)) (Ici a) z.1
    ContDiffOn ℝ ∞ g s ∧ ∀ n z, z ∈ s →
      ‖iteratedFDerivWithin ℝ n g s z‖ ≤ ‖iteratedFDerivWithin ℝ (n + m) f s z‖ := by
  let s := Ici a ×ˢ (univ : Set E)
  have hs : UniqueDiffOn ℝ s := (uniqueDiffOn_Ici a).prod uniqueDiffOn_univ
  induction m with
  | zero =>
    simpa only [iteratedDerivWithin_zero, Prod.eta, Nat.add_zero] using
      (show ContDiffOn ℝ ∞ f s ∧ ∀ (n : ℕ) z, z ∈ s →
        ‖iteratedFDerivWithin ℝ n f s z‖ ≤ ‖iteratedFDerivWithin ℝ n f s z‖ from
        ⟨hf, fun _ _ _ ↦ le_rfl⟩)
  | succ m ih =>
    let g := fun z : ℝ × E ↦ iteratedDerivWithin m (fun t ↦ f (t, z.2)) (Ici a) z.1
    let v : ℝ × E := (1, 0)
    have hg : ContDiffOn ℝ ∞ g s := ih.1
    have hD := hg.fderivWithin hs (m := ∞) (by simp)
    have he : EqOn (fun z : ℝ × E ↦ iteratedDerivWithin (m + 1)
        (fun t ↦ f (t, z.2)) (Ici a) z.1) (fun z ↦ fderivWithin ℝ g s z v) s := by
      intro z hz
      change iteratedDerivWithin (m + 1) (fun t ↦ f (t, z.2)) (Ici a) z.1 = _
      rw [iteratedDerivWithin_succ]
      have hline : HasDerivWithinAt (fun t : ℝ ↦ (t, z.2)) v (Ici a) z.1 :=
        (hasDerivAt_id' _).hasDerivWithinAt.prodMk (hasDerivWithinAt_const _ _ _)
      have hmap : MapsTo (fun t : ℝ ↦ (t, z.2)) (Ici a) s :=
        fun _ ht ↦ ⟨ht, mem_univ _⟩
      have hd := (hg.differentiableOn (by simp) z hz).hasFDerivWithinAt
      exact (hd.comp_hasDerivWithinAt_of_eq z.1 hline hmap (Prod.eta z)).derivWithin
          (uniqueDiffOn_Ici a z.1 hz.1)
    refine ⟨(hD.clm_apply contDiffOn_const).congr he, fun n z hz ↦ ?_⟩
    rw [iteratedFDerivWithin_congr he hz n]
    have hstep := norm_iteratedFDerivWithin_clm_apply_const (c := v) (n := n)
      (hD z hz) hs hz (by simp)
    have hv : ‖v‖ = 1 := by simp [v, Prod.norm_def]
    rw [hv, one_mul, norm_iteratedFDerivWithin_fderivWithin hs hz] at hstep
    rw [show n + (m + 1) = (n + 1) + m by omega]
    exact hstep.trans (ih.2 (n + 1) z hz)

/-- A spatial linear pullback of a time jet is smooth, with one factor of the
operator norm per spatial derivative. Time slots contribute no loss. -/
theorem contDiff_and_norm_mixed_timeJet_comp_clm_le
    {E X F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × E → F} (hf : ContDiffOn ℝ ∞ f (Ici a ×ˢ (univ : Set E)))
    (A : X →L[ℝ] E) (m : ℕ) {t : ℝ} (ht : a ≤ t) :
    let g := fun x : X ↦ iteratedDerivWithin m (fun s ↦ f (s, A x)) (Ici a) t
    ContDiff ℝ ∞ g ∧ ∀ n x, ‖iteratedFDeriv ℝ n g x‖ ≤
      ‖iteratedFDerivWithin ℝ (n + m) f (Ici a ×ˢ (univ : Set E)) (t, A x)‖ * ‖A‖ ^ n := by
  let s := Ici a ×ˢ (univ : Set E)
  let g := fun z : ℝ × E ↦ iteratedDerivWithin m (fun r ↦ f (r, z.2)) (Ici a) z.1
  obtain ⟨hg, hjet⟩ := time_slice_jets hf m
  let B := (ContinuousLinearMap.inr ℝ ℝ E).comp A
  let G := fun z : ℝ × E ↦ g (z + (t, 0))
  have hp : B ⁻¹' ((fun z : ℝ × E ↦ z + (t, 0)) ⁻¹' s) = univ := by
    ext x
    change (0 + t, A x + 0) ∈ s ↔ x ∈ univ
    simp [s, ht]
  have hshift : ContDiffOn ℝ ∞ G ((fun z : ℝ × E ↦ z + (t, 0)) ⁻¹' s) :=
    hg.comp (contDiff_id.add contDiff_const).contDiffOn (fun _ hz ↦ hz)
  have hG : ContDiff ℝ ∞ (G ∘ B) := by
    rw [← contDiffOn_univ, ← hp]
    exact hshift.comp_continuousLinearMap B
  change ContDiff ℝ ∞ (fun x ↦ g (t, A x)) ∧ _
  have he : G ∘ B = fun x ↦ g (t, A x) := by
    funext x
    change g (0 + t, A x + 0) = _
    rw [zero_add, add_zero]
  refine ⟨he ▸ hG, fun n x ↦ ?_⟩
  change ‖iteratedFDeriv ℝ n (fun x ↦ g (t, A x)) x‖ ≤ _
  have hq : (t, A x) ∈ s := ⟨ht, mem_univ _⟩
  have hs : UniqueDiffOn ℝ s := (uniqueDiffOn_Ici a).prod uniqueDiffOn_univ
  have hshiftUnique : UniqueDiffOn ℝ ((fun z : ℝ × E ↦ z + (t, 0)) ⁻¹' s) := by
    have heq : ((fun z : ℝ × E ↦ z + (t, 0)) ⁻¹' s) = Ici (a - t) ×ˢ univ := by
      ext z
      change (a ≤ z.1 + t ∧ z.2 + 0 ∈ univ) ↔ (a - t ≤ z.1 ∧ z.2 ∈ univ)
      simp only [mem_univ, and_true, sub_le_iff_le_add]
    rw [heq]
    exact (uniqueDiffOn_Ici _).prod uniqueDiffOn_univ
  have hx : B x ∈ (fun z : ℝ × E ↦ z + (t, 0)) ⁻¹' s := by
    rw [← mem_preimage, hp]
    exact mem_univ _
  have hd := B.iteratedFDerivWithin_comp_right hshift hshiftUnique
    (by rw [hp]; exact uniqueDiffOn_univ) hx
    (show (n : ℕ∞ω) ≤ ∞ by simp)
  rw [hp, iteratedFDerivWithin_univ] at hd
  rw [← he, hd]
  have htrans : iteratedFDerivWithin ℝ n G ((fun z : ℝ × E ↦ z + (t, 0)) ⁻¹' s) (B x) =
      iteratedFDerivWithin ℝ n g s (t, A x) := by
    unfold G
    rw [iteratedFDerivWithin_comp_add_right']
    have hset : ((t, 0) : ℝ × E) +ᵥ ((fun z : ℝ × E ↦ z + (t, 0)) ⁻¹' s) = s := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        change w + (t, 0) ∈ s at hw
        simpa only [vadd_eq_add, add_comm] using hw
      · intro hz
        refine ⟨z - (t, 0), ?_, ?_⟩
        · change z - (t, 0) + (t, 0) ∈ s
          rwa [sub_add_cancel]
        · change (t, 0) + (z - (t, 0)) = z
          exact add_sub_cancel _ _
    rw [hset]
    change iteratedFDerivWithin ℝ n g s (0 + t, A x + 0) = _
    rw [zero_add, add_zero]
  rw [htrans]
  have hB : ‖B‖ ≤ ‖A‖ := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one ℝ ℝ E))
  refine ((iteratedFDerivWithin ℝ n g s (t, A x)).norm_compContinuousLinearMap_le
    (fun _ ↦ B)).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul (hjet n (t, A x) hq)
    (pow_le_pow_left₀ (norm_nonneg _) hB _) (pow_nonneg (norm_nonneg _) _) (norm_nonneg _)

/-- The representative of the extracted joint coefficient, taking its real part
for use as a real-valued sphere source. -/
@[expose] def SlowProfile.jointMean (u : SlowProfile a) (z : ProfilePoint) : ℝ :=
  ((u.jointConstant).representative z 0).re

/-- On the closed slab, the extracted mean evaluates at the simultaneous zero
angular and radial lattice index. -/
theorem SlowProfile.jointMean_apply (u : SlowProfile a) (z : profileDomain a) :
    u.jointMean z = (u z 0).re := by
  simp only [SlowProfile.jointMean, SlowProfile.representative_apply,
    SlowProfile.jointConstant_apply, ite_true]

/-- The extracted real joint mean is smooth on the closed profile slab. -/
theorem SlowProfile.contDiffOn_jointMean (u : SlowProfile a) :
    ContDiffOn ℝ ∞ u.jointMean (profileDomain a) :=
  Complex.reCLM.contDiff.comp_contDiffOn
    ((u.jointConstant).locallyRapid_representative.contDiffOn 0)

/-- The complex joint zero coefficient is bounded by one weighted absolute
jet sum, including at the initial time. -/
theorem SlowProfile.norm_iteratedFDerivWithin_jointConstant_le_jetSeminorm
    (u : SlowProfile a) (n j : ℕ) (z : profileDomain a) :
    ‖iteratedFDerivWithin ℝ n (fun w ↦ u.jointConstant.representative w 0)
        (profileDomain a) z‖ ≤ u.jetSeminorm n j z := by
  have he : EqOn (fun w ↦ u.jointConstant.representative w 0)
      (fun w ↦ u.representative w 0) (profileDomain a) := by
    intro w hw
    change u.jointConstant.representative (⟨w, hw⟩ : profileDomain a) 0 =
      u.representative (⟨w, hw⟩ : profileDomain a) 0
    rw [(u.jointConstant).representative_apply ⟨w, hw⟩ 0,
      u.representative_apply ⟨w, hw⟩ 0, SlowProfile.jointConstant_apply, ite_eq_left rfl]
  rw [iteratedFDerivWithin_congr he z.property n]
  have hnonneg (q : WaveLattice) : 0 ≤ latticeWeight q ^ j *
      ‖iteratedFDerivWithin ℝ n (fun y ↦ u.representative y q) (profileDomain a) z‖ :=
    mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_lattice_weight q)) _) (norm_nonneg _)
  refine (le_mul_of_one_le_left (norm_nonneg _)
    (one_le_pow₀ (one_le_lattice_weight (0 : WaveLattice)) : 1 ≤ latticeWeight 0 ^ j)).trans ?_
  exact (u.summable_jetSeminorm n j z).le_tsum 0 (fun q _ ↦ hnonneg q)

/-- The real joint mean has the same jet bound as its complex coefficient. -/
theorem SlowProfile.norm_iteratedFDerivWithin_jointMean_le_jetSeminorm
    (u : SlowProfile a) (n j : ℕ) (z : profileDomain a) :
    ‖iteratedFDerivWithin ℝ n u.jointMean (profileDomain a) z‖ ≤ u.jetSeminorm n j z := by
  let f := fun w : ProfilePoint ↦ u.jointConstant.representative w 0
  have hf := u.jointConstant.locallyRapid_representative.contDiffOn 0
  change ‖iteratedFDerivWithin ℝ n (Complex.reCLM ∘ f) (profileDomain a) z‖ ≤ _
  have h := Complex.reCLM.norm_iteratedFDerivWithin_comp_left (hf z z.property)
    (uniqueDiffOn_profile_domain a) z.property (show (n : ℕ∞ω) ≤ ∞ by simp)
  have hnorm : ‖Complex.reCLM‖ ≤ 1 := Complex.reCLM.opNorm_le_bound zero_le_one
    (fun c ↦ by simpa only [Complex.reCLM_apply, Real.norm_eq_abs, one_mul] using
      Complex.abs_re_le_norm c)
  exact h.trans ((mul_le_of_le_one_left (norm_nonneg _) hnorm).trans
    (u.norm_iteratedFDerivWithin_jointConstant_le_jetSeminorm n j z))

/-- Mixed derivatives of the complex joint coefficient in its original chart
are bounded by the total-order weighted jet sum, with constant one. -/
theorem SlowProfile.norm_mixed_jointConstant_le_jetSeminorm
    (u : SlowProfile a) (m n j : ℕ) {t : ℝ} (ht : a ≤ t) (x : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ n (fun y ↦ iteratedDerivWithin m
      (fun s ↦ u.jointConstant.representative (s, y) 0) (Ici a) t) x‖ ≤
      u.jetSeminorm (n + m) j ⟨(t, x), ht, mem_univ _⟩ := by
  have h := (contDiff_and_norm_mixed_timeJet_comp_clm_le
    (u.jointConstant.locallyRapid_representative.contDiffOn 0)
    (ContinuousLinearMap.id ℝ (ℝ × ℝ)) m ht).2 n x
  simp only [ContinuousLinearMap.id_apply, ContinuousLinearMap.norm_id, one_pow, mul_one] at h
  exact h.trans (u.norm_iteratedFDerivWithin_jointConstant_le_jetSeminorm (n + m) j
    ⟨(t, x), ht, mem_univ _⟩)

/-- The same constants work for the complex joint coefficients of a whole
family with common weighted seminorm bounds. -/
theorem norm_mixed_jointConstant_le_of_uniform_jetSeminorm
    {ι : Type*} {a : ι → ℝ} (R : ∀ k, SlowProfile (a k))
    (W : ι → ℝ → ℝ) (C : ℕ → ℝ) (j : ℕ)
    (hb : ∀ k n (z : profileDomain (a k)), (R k).jetSeminorm n j z ≤ C n * W k z.val.1)
    (k : ι) (m n : ℕ) {t : ℝ} (ht : a k ≤ t) (x : ℝ × ℝ) :
    ‖iteratedFDeriv ℝ n (fun y ↦ iteratedDerivWithin m
      (fun s ↦ (R k).jointConstant.representative (s, y) 0) (Ici (a k)) t) x‖ ≤
      C (n + m) * W k t :=
  ((R k).norm_mixed_jointConstant_le_jetSeminorm m n j ht x).trans (hb k (n + m) _)

/-- The real joint mean in ambient unit-sphere coordinates. The chart projection
is evaluated at radius `J` in the same way as in the inward source. -/
@[expose] def SlowProfile.projectedJointMean (u : SlowProfile a) (p : UnitSphere)
    (J : ℝ) (t : ℝ) (x : Space) : ℝ :=
  u.jointMean (t, frameProjection p (J • x))

/-- The mixed jets required by the chart-taper estimates follow at the
projected point from a single weighted lattice sum of the total order. -/
theorem SlowProfile.contDiff_and_norm_mixed_projectedJointMean_le
    (u : SlowProfile a) (p : UnitSphere) {J t : ℝ} (hJ : 0 ≤ J) (ht : a ≤ t) (m j : ℕ) :
    let g := fun x ↦ iteratedDerivWithin m (fun s ↦ u.projectedJointMean p J s x) (Ici a) t
    ContDiff ℝ ∞ g ∧ ∀ n x, ‖iteratedFDeriv ℝ n g x‖ ≤
      u.jetSeminorm (n + m) j ⟨(t, frameProjection p (J • x)), ht, mem_univ _⟩ * J ^ n := by
  let A := J • frameProjectionCLM p
  have hA : ‖A‖ ≤ J := by
    change ‖J • frameProjectionCLM p‖ ≤ J
    rw [norm_smul, Real.norm_of_nonneg hJ]
    exact mul_le_of_le_one_right hJ (norm_frameProjectionCLM_le_one p)
  have he (x : Space) : A x = frameProjection p (J • x) := by
    change J • frameProjectionCLM p x = _
    rw [← map_smul, frameProjectionCLM_apply]
  obtain ⟨hg, hb⟩ := contDiff_and_norm_mixed_timeJet_comp_clm_le u.contDiffOn_jointMean A m ht
  simp only [he] at hg hb
  refine ⟨hg, fun n x ↦ (hb n x).trans ?_⟩
  exact mul_le_mul (u.norm_iteratedFDerivWithin_jointMean_le_jetSeminorm (n + m) j
    ⟨(t, frameProjection p (J • x)), ht, mem_univ _⟩)
    (pow_le_pow_left₀ (norm_nonneg _) hA _) (pow_nonneg (norm_nonneg _) _) (u.jetSeminorm_nonneg _ _ _)

/-- A common weighted jet bound for a family gives common bounds on the mixed
derivatives of its actual projected joint mean. The source loss and the time
weight pass through to the mixed estimate. -/
theorem norm_mixed_projectedJointMean_le_of_uniform_jetSeminorm
    {ι : Type*} {a J L : ι → ℝ} (R : ∀ k, SlowProfile (a k)) (p : ι → UnitSphere)
    (hJ : ∀ k, 0 ≤ J k) (W : ι → ℝ → ℝ) (C : ℕ → ℝ) (j : ℕ)
    (hb : ∀ k n (z : profileDomain (a k)),
      (R k).jetSeminorm n j z ≤ C n * (L k * W k z.val.1))
    (k : ι) (m n : ℕ) {t : ℝ} (ht : a k ≤ t) (x : Space) :
    ‖iteratedFDeriv ℝ n (fun y ↦ iteratedDerivWithin m
      (fun s ↦ (R k).projectedJointMean (p k) (J k) s y) (Ici (a k)) t) x‖ ≤
      (C (n + m) * (L k * W k t)) * J k ^ n :=
  ((R k).contDiff_and_norm_mixed_projectedJointMean_le (p k) (hJ k) ht m j).2 n x
    |>.trans (mul_le_mul_of_nonneg_right (hb k (n + m) _) (pow_nonneg (hJ k) _))

/-- Uniform weighted slow jets yield mixed derivatives of the actual chart
source with the three-to-four radius taper. The taper contributes a constant
depending only on the spatial order, while the weight keeps its factor of `L`. -/
theorem exists_bound_mixed_chartTapered_jointMean :
    ∃ C : ℕ → ℝ, (∀ n, 0 ≤ C n) ∧
      ∀ {ι : Type*} {a J D L : ι → ℝ} (R : ∀ k, SlowProfile (a k)) (p : ι → UnitSphere)
        (_hJ : ∀ k, 1 ≤ J k) (_hD : ∀ k, 1 ≤ D k) (_hL : ∀ k, 1 ≤ L k)
        (hr : ∀ k, 0 < 3 * D k / J k) (hrR : ∀ k, 3 * D k / J k < 4 * D k / J k)
        (W : ι → ℝ → ℝ) (_hW : ∀ k t, a k ≤ t → 0 ≤ W k t)
        {M : ℝ} (_hM : 0 ≤ M) (j m n : ℕ) (k : ι),
        (∀ l, l ≤ n → ∀ z : profileDomain (a k),
          (R k).jetSeminorm (l + m) j z ≤ M * (L k * W k z.val.1)) →
        ∀ t ≥ a k, ∀ x : Space,
          ‖iteratedFDeriv ℝ n (fun y ↦ iteratedDerivWithin m
            (fun s ↦ chartTaperedSource (p k) (hr k) (hrR k)
              ((R k).projectedJointMean (p k) (J k)) s y) (Ici (a k)) t) x‖ ≤
            C n * (M * (L k * W k t)) * J k ^ n := by
  choose C hC hcut using exists_bound_iteratedFDeriv_chartTaperedSource
  refine ⟨fun n ↦ C n n, fun n ↦ hC n n, ?_⟩
  intro ι a J D L R p hJ hD hL hr hrR W hW M hM j m n k hb t ht x
  let g := fun y ↦ iteratedDerivWithin m
    (fun s ↦ (R k).projectedJointMean (p k) (J k) s y) (Ici (a k)) t
  have hg := (R k).contDiff_and_norm_mixed_projectedJointMean_le (p k)
    (zero_le_one.trans (hJ k)) ht m j
  have he (y : Space) : iteratedDerivWithin m
      (fun s ↦ chartTaperedSource (p k) (hr k) (hrR k)
        ((R k).projectedJointMean (p k) (J k)) s y) (Ici (a k)) t =
      chartTaperedSource (p k) (hr k) (hrR k) (fun _ ↦ g) t y := by
    unfold chartTaperedSource
    exact iteratedDerivWithin_const_mul_field _ _
  simp only [he]
  have hgs : ContDiff ℝ ∞ g := hg.1
  have hnonneg : 0 ≤ M * (L k * W k t) :=
    mul_nonneg hM (mul_nonneg (zero_le_one.trans (hL k)) (hW k t ht))
  have hspatial (l : ℕ) (hl : l ≤ n) :
      ‖iteratedFDeriv ℝ l g x‖ ≤ (M * (L k * W k t)) * J k ^ l :=
    (hg.2 l x).trans (mul_le_mul_of_nonneg_right (hb l hl _)
      (pow_nonneg (zero_le_one.trans (hJ k)) _))
  exact hcut n (J := J k) (D := D k) (hJ k) (hD k) (hr k) (hrR k) (p k)
    (g := fun _ ↦ g) (t := t) hgs (x := x) hnonneg hspatial n le_rfl

/-- The extraction applied to the inward oscillatory heat profile recovers the
real part of the actual radially subtracted chart source. -/
theorem inwardOscillatoryHeatProfile_projectedJointMean_eq
    (P d Λ : ℕ) (c : ℕ → ℝ) (ℓ : ℝ) (F : ℕ → SlowProfile a)
    (H : ℕ → ProfilePoint → ℂ) (hH : ∀ j, ContDiffOn ℝ ∞ (H j) (profileDomain a))
    (i : ℕ) (p : UnitSphere) (J : ℝ) {t : ℝ} (ht : a ≤ t) (x : Space) :
    (inwardOscillatoryHeatProfile P d Λ c ℓ F H hH i).projectedJointMean p J t x =
      (inwardOscillatoryHeatSource P d Λ c ℓ F H hH i
        ⟨(t, frameProjection p (J • x)), ht, mem_univ _⟩).re := by
  rw [SlowProfile.projectedJointMean,
    (inwardOscillatoryHeatProfile P d Λ c ℓ F H hH i).jointMean_apply
      ⟨(t, frameProjection p (J • x)), ht, mem_univ _⟩,
    inwardOscillatoryHeatProfile_apply_zero]

/-- The projected and tapered mean is jointly smooth on the whole closed
ambient time slab. -/
theorem SlowProfile.contDiffOn_chartTapered_projectedJointMean
    (u : SlowProfile a) (p : UnitSphere) (J : ℝ) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) :
    ContDiffOn ℝ ∞ (Function.uncurry (chartTaperedSource p hr hrR (u.projectedJointMean p J)))
      (Ici a ×ˢ (univ : Set Space)) := by
  have hproject : ContDiff ℝ ∞ (fun x : ℝ × Space ↦ frameProjection p (J • x.2)) :=
    (contDiff_frameProjection p).comp (contDiff_snd.const_smul J)
  exact ((contDiff_radialCutoff hr hrR).comp (contDiff_snd.sub contDiff_const)).contDiffOn.mul
    (u.contDiffOn_jointMean.comp (contDiff_fst.prodMk hproject).contDiffOn
      (fun _ hz ↦ ⟨hz.1, mem_univ _⟩))

/-- The mixed estimates also control the total-order joint derivative of the
tapered source. The constant depends only on the total order, and there is
at most one projection-scale factor per derivative. -/
theorem exists_bound_joint_chartTapered_jointMean (N : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {ι : Type*} {a J D L : ι → ℝ}
      (R : ∀ k, SlowProfile (a k)) (p : ι → UnitSphere)
      (_hJ : ∀ k, 1 ≤ J k) (_hD : ∀ k, 1 ≤ D k) (_hL : ∀ k, 1 ≤ L k)
      (hr : ∀ k, 0 < 3 * D k / J k) (hrR : ∀ k, 3 * D k / J k < 4 * D k / J k)
      (W : ι → ℝ → ℝ) (_hW : ∀ k t, a k ≤ t → 0 ≤ W k t)
      {M : ℝ} (_hM : 0 ≤ M) (j : ℕ),
      (∀ k l, l ≤ N → ∀ z : profileDomain (a k),
        (R k).jetSeminorm l j z ≤ M * (L k * W k z.val.1)) →
      ∀ k t, a k ≤ t → ∀ x : Space,
        ‖iteratedFDerivWithin ℝ N
          (Function.uncurry (chartTaperedSource (p k) (hr k) (hrR k)
            ((R k).projectedJointMean (p k) (J k)))) (Ici (a k) ×ˢ univ) (t, x)‖ ≤
          C * ((M * (L k * W k t)) * J k ^ N) := by
  obtain ⟨C, hC, hcut⟩ := exists_bound_mixed_chartTapered_jointMean
  let A : ℝ := ∑ n ∈ Finset.range (N + 1), C n
  have hA : 0 ≤ A := Finset.sum_nonneg (fun n _ ↦ hC n)
  refine ⟨(2 : ℝ) ^ N * A, mul_nonneg (pow_nonneg (by norm_num) _) hA, ?_⟩
  intro ι a J D L R p hJ hD hL hr hrR W hW M hM j hb k t ht x
  let g := chartTaperedSource (p k) (hr k) (hrR k) ((R k).projectedJointMean (p k) (J k))
  let V := M * (L k * W k t)
  have hV : 0 ≤ V := mul_nonneg hM (mul_nonneg (zero_le_one.trans (hL k)) (hW k t ht))
  have hJ₀ : 0 ≤ J k := zero_le_one.trans (hJ k)
  change ‖iteratedFDerivWithin ℝ N (Function.uncurry g) (Ici (a k) ×ˢ univ) (t, x)‖ ≤
    (2 : ℝ) ^ N * A * (V * J k ^ N)
  rw [mul_assoc ((2 : ℝ) ^ N)]
  apply norm_iteratedFDerivWithin_slab_le_of_mixed isOpen_univ ht (mem_univ x) N
    ((R k).contDiffOn_chartTapered_projectedJointMean (p k) (J k) (hr k) (hrR k))
    (mul_nonneg hA (mul_nonneg hV (pow_nonneg hJ₀ _)))
  intro m n hmn
  have hn : n ≤ N := by omega
  have hmixed :
      ‖iteratedFDeriv ℝ n (fun y ↦ iteratedDerivWithin m (fun s ↦ g s y) (Ici (a k)) t) x‖ ≤
        C n * V * J k ^ n :=
    hcut R p hJ hD hL hr hrR W hW hM j m n k (fun l hl z ↦ hb k (l + m) (by omega) z)
      t ht x
  have hCA : C n ≤ A := Finset.single_le_sum (fun i _ ↦ hC i) (Finset.mem_range.mpr (by omega))
  rw [← mul_assoc]
  exact hmixed.trans (mul_le_mul (mul_le_mul_of_nonneg_right hCA hV)
    (pow_le_pow_right₀ (hJ k) hn) (pow_nonneg hJ₀ _) (mul_nonneg hA hV))

end

end NLW
