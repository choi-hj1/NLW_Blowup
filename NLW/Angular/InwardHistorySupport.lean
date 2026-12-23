module

public import NLW.Angular.InwardSequence
public import NLW.Angular.InwardFirstPhysical

import NLW.Angular.InwardOffSupportStep
import NLW.Angular.JointSuccessor
import NLW.Angular.JetMultipliers
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Prod
import NLW.Angular.InwardHistoryDefect
import Mathlib.Tactic.Positivity

/-! # Initial-slice support of inward profiles

The nonjoint part of each known residual contains a fast factor. Consequently
the algebraic updates preserve vanishing of every within-jet at a slow point.
-/

public section

open Set Filter
open scoped ContDiff Topology

namespace NLW

open SlowProfile

/-- Vanishing of every coefficient jet at one slow point implies vanishing
of every lattice-weighted jet seminorm there. -/
theorem SlowProfile.jetSeminorm_eq_zero_of_forall_coefficient_jet_eq_zero {a : ℝ}
    (f : SlowProfile a) (z : profileDomain a) (n j : ℕ)
    (h : ∀ q, iteratedFDerivWithin ℝ n (fun x ↦ f.representative x q)
      (profileDomain a) z.val = 0) : f.jetSeminorm n j z = 0 := by
  unfold jetSeminorm profileJetSeminorm
  refine tsum_congr (g := fun _ ↦ 0) ?_ |>.trans tsum_zero
  intro q
  rw [h q, norm_zero, mul_zero]

/-- A zero weighted seminorm forces every jet of that order to vanish. -/
theorem SlowProfile.coefficient_jet_eq_zero_of_jetSeminorm_eq_zero {a : ℝ}
    (f : SlowProfile a) (z : profileDomain a) (n j : ℕ)
    (h : f.jetSeminorm n j z = 0) (q : WaveLattice) :
    iteratedFDerivWithin ℝ n (fun x ↦ f.representative x q) (profileDomain a) z.val = 0 := by
  have hw : 0 < latticeWeight q ^ j :=
    pow_pos (zero_lt_one.trans_le (one_le_lattice_weight q)) _
  have hle := (f.summable_jetSeminorm n j z).le_tsum q
    (fun r _ ↦ mul_nonneg
      (pow_nonneg (zero_le_one.trans (one_le_lattice_weight r)) _) (norm_nonneg _))
  change latticeWeight q ^ j * ‖iteratedFDerivWithin ℝ n
    (fun x ↦ f.representative x q) (profileDomain a) z.val‖ ≤ f.jetSeminorm n j z at hle
  rw [h] at hle
  exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right hle hw)

private theorem flat_add {a : ℝ} {f g : SlowProfile a} {z : profileDomain a}
    (hf : ∀ n j, f.jetSeminorm n j z = 0) (hg : ∀ n j, g.jetSeminorm n j z = 0)
    (n j : ℕ) : (f + g).jetSeminorm n j z = 0 := by
  apply le_antisymm _ (jetSeminorm_nonneg _ _ _ _)
  simpa only [hf n j, hg n j, add_zero] using jetSeminorm_add_le f g n j z

private theorem flat_radialPrimitive {a : ℝ} {f : SlowProfile a} {z : profileDomain a}
    (hd : ℕ) (hf : ∀ n j, f.jetSeminorm n j z = 0) (n j : ℕ) :
    (radialPrimitive hd f).jetSeminorm n j z = 0 := by
  apply le_antisymm _ (jetSeminorm_nonneg _ _ _ _)
  simpa only [hf n (j + 1), mul_zero] using jetSeminorm_radialPrimitive_le hd f n j z

/-- The nonjoint known residual is flat wherever the preceding fast profiles
are flat. The joint profiles may have arbitrary jets at that point. -/
theorem jetSeminorm_mask_inward_known_residual_eq_zero {a : ℝ} (P d Λ : ℕ)
    {i : ℕ} (hi : 2 ≤ i) (T : Set WaveLattice) (hT : 0 ∉ T)
    (ℓ : ℝ) (F H Gb : ℕ → SlowProfile a) (z : profileDomain a) (hz : 0 ≤ z.val.1)
    (hH : ∀ m (x : profileDomain a) q, q ≠ 0 → H m x q = 0)
    (hGb : ∀ m (x : profileDomain a) q, q ≠ 0 → Gb m x q = 0)
    (hF : ∀ m < i, ∀ n j, (F m).jetSeminorm n j z = 0) (n j : ℕ) :
    let O := inwardProfileOperators a P d Λ
    (mask T (profileResidualCoeff O (kappa a) (ell a ℓ) i F H Gb -
      profilePrincipal O (F i))).jetSeminorm n j z = 0 := by
  classical
  let s := (Finset.range i ×ˢ Finset.range (n + 3)) ×ˢ Finset.range (j + 2)
  let bh (p : (ℕ × ℕ) × ℕ) :=
    (H p.1.1).jetSeminorm p.1.2 p.2 z * (1 + z.val.1) ^ (2 * (i + 1))
  let bg (p : (ℕ × ℕ) × ℕ) := (Gb p.1.1).jetSeminorm (p.1.2 + 1) p.2 z
  let CH := ∑ p ∈ s, bh p
  let CG := ∑ p ∈ s, bg p
  have hh p : 0 ≤ bh p := by
    exact mul_nonneg (jetSeminorm_nonneg _ _ _ _) (by positivity)
  have hg p : 0 ≤ bg p := jetSeminorm_nonneg _ _ _ _
  obtain ⟨K, _, hb⟩ := jetSeminorm_mask_inward_residual_le_of_fast_small P d Λ i n j 0 hi
    (CF := 0) (CH := CH) (CG := CG) le_rfl
    (Finset.sum_nonneg fun p _ ↦ hh p) (Finset.sum_nonneg fun p _ ↦ hg p)
  have hmem (m k w : ℕ) (hm : m ≤ i - 2) (hk : k ≤ n + 2) (hw : w ≤ j + 1) :
      ((m, k), w) ∈ s :=
    Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
      Finset.mem_range.mpr (by dsimp only; omega)⟩, Finset.mem_range.mpr (by dsimp only; omega)⟩
  have h1 : 0 < 1 + z.val.1 := by positivity
  have h := hb T hT ℓ F H Gb z hz 1 le_rfl 0 le_rfl zero_le_one hH hGb
    (fun m hm k _ w _ ↦ by simp [hF m hm])
    (fun m hm k hk w hw ↦ by
      simpa only [one_pow, mul_one, div_one, add_zero] using
        (le_div_iff₀ (pow_pos h1 (2 * (i + 1)))).2
          (Finset.single_le_sum (f := bh) (fun p _ ↦ hh p) (hmem m k w hm hk hw)))
    (fun m hm k hk w hw ↦
      (Finset.single_le_sum (f := bg) (fun p _ ↦ hg p) (hmem m k w hm (by omega) hw)).trans
        (le_mul_of_one_le_right (Finset.sum_nonneg fun p _ ↦ hg p)
          (one_le_pow₀ (le_add_of_nonneg_right hz))))
  dsimp only at h ⊢
  exact le_antisymm (by simpa only [mul_zero] using h) (jetSeminorm_nonneg _ _ _ _)

/-- The actual axial replacement is flat when all preceding fast inputs
are flat and the new-order input is zero. -/
theorem jetSeminorm_inward_axial_update_eq_zero {a : ℝ} {P d Λ i : ℕ}
    (hP : 0 < P) (hd : 0 < d) (hi : 2 ≤ i) (ℓ : ℝ)
    (F H Gb : ℕ → SlowProfile a) (z : profileDomain a) (hz : 0 ≤ z.val.1)
    (hH : ∀ m (x : profileDomain a) q, q ≠ 0 → H m x q = 0)
    (hGb : ∀ m (x : profileDomain a) q, q ≠ 0 → Gb m x q = 0)
    (hAngular : ∀ (x : profileDomain a) q, q.1 = 0 → F 0 x q = 0)
    (hPrincipal : profilePrincipal (inwardProfileOperators a P d Λ) (F 0) = 0)
    (hzero : F i = 0)
    (hF : ∀ m < i, ∀ n j, (F m).jetSeminorm n j z = 0) {m : ℕ} (hm : m < i)
    (n j : ℕ) : (inwardAxialPotentialUpdate P d Λ i F H Gb m).jetSeminorm n j z = 0 := by
  by_cases he : m = i - 1
  · subst m
    rw [inwardAxialPotentialUpdate_eq_add_axial_residual_primitive hP hd ℓ F H Gb hi
      hAngular hPrincipal (hH _) (hGb _)]
    apply flat_add (hF _ (by omega))
    apply flat_radialPrimitive
    intro k w
    have hr := jetSeminorm_mask_inward_known_residual_eq_zero P d Λ hi meanOscillationModes
      (fun h ↦ h.2 rfl) ℓ F H Gb z hz hH hGb hF k w
    simpa only [hzero, profilePrincipal, map_zero, mul_zero, add_zero, sub_zero] using hr
  · change (Function.update F _ _ m).jetSeminorm n j z = 0
    rw [Function.update_of_ne he]
    exact hF m hm n j

/-- The new divided coefficient is flat if every preceding input is flat
and the input at the order of division is zero. -/
theorem jetSeminorm_inward_principal_update_eq_zero {a : ℝ} {P d Λ i : ℕ}
    (hP : 0 < P) (hd : 0 < d) (hi : 2 ≤ i) (ℓ : ℝ)
    (F H Gb : ℕ → SlowProfile a) (z : profileDomain a) (hz : 0 ≤ z.val.1)
    (hH : ∀ m (x : profileDomain a) q, q ≠ 0 → H m x q = 0)
    (hGb : ∀ m (x : profileDomain a) q, q ≠ 0 → Gb m x q = 0)
    (hzero : F i = 0)
    (hF : ∀ m < i, ∀ n j, (F m).jetSeminorm n j z = 0) (n j : ℕ) :
    (inwardPrincipalUpdate P d Λ hP hd ℓ i F H Gb i).jetSeminorm n j z = 0 := by
  let T : Set WaveLattice := {q | latticeInwardSymbol P d Λ q ≠ 0}
  let E := profileResidualCoeff (inwardProfileOperators a P d Λ) (kappa a) (ell a ℓ) i F H Gb
  have hT : 0 ∉ T := by simp [T, latticeInwardSymbol, planarNormSq, quadValue]
  have hE (k w : ℕ) : (mask T E).jetSeminorm k w z = 0 := by
    have hr := jetSeminorm_mask_inward_known_residual_eq_zero P d Λ hi T hT
      ℓ F H Gb z hz hH hGb hF k w
    simpa only [hzero, profilePrincipal, map_zero, mul_zero, add_zero, sub_zero] using hr
  have he : divInwardSymbol P d Λ hP hd (-E) =
      divInwardSymbol P d Λ hP hd (-mask T E) := by
    apply SlowProfile.ext
    intro x q
    by_cases hq : q ∈ T
    · have hm : mask T E x q = E x q := by rw [mask_apply, indicator_of_mem hq]
      simp only [divInwardSymbol_apply, ← zero_sub]
      change eval x (0 - E) q / _ = eval x (0 - mask T E) q / _
      simp only [map_sub, RapidSeries.sub_apply, eval_apply, hm]
    · have hq₀ : latticeInwardSymbol P d Λ q = 0 := not_not.mp hq
      rw [divInwardSymbol_apply_of_resonant P d Λ hP hd _ x hq₀,
        divInwardSymbol_apply_of_resonant P d Λ hP hd _ x hq₀]
  rw [inwardPrincipalUpdate_self, hzero, zero_add, inwardPrincipalCorrection]
  change (divInwardSymbol P d Λ hP hd (-E)).jetSeminorm n j z = 0
  rw [he]
  apply le_antisymm _ (jetSeminorm_nonneg _ _ _ _)
  have hb := jetSeminorm_divInwardSymbol_le P d Λ hP hd (-mask T E) n j z
  simpa only [show -mask T E = (-1 : ℚ) • mask T E by simp, jetSeminorm_rat_smul, hE,
    mul_zero] using hb


private noncomputable def slowDirectional (a : ℝ) (v : ProfilePoint)
    (f : ProfilePoint → ℂ) (x : ProfilePoint) : ℂ :=
  fderivWithin ℝ f (profileDomain a) x v

private theorem smooth_slowDirectional {a : ℝ} {f : ProfilePoint → ℂ}
    (hf : ContDiffOn ℝ ∞ f (profileDomain a)) (v : ProfilePoint) :
    ContDiffOn ℝ ∞ (slowDirectional a v f) (profileDomain a) :=
  ((contDiffOn_succ_iff_fderivWithin (uniqueDiffOn_profile_domain a)).mp hf).2.2.clm_apply
    contDiffOn_const

private theorem jet_succ_apply_eq_slowDirectional {a : ℝ} {f : ProfilePoint → ℂ}
    (hf : ContDiffOn ℝ ∞ f (profileDomain a)) {x : ProfilePoint} (hx : x ∈ profileDomain a)
    {n : ℕ} (m : Fin (n + 1) → ProfilePoint) :
    iteratedFDerivWithin ℝ (n + 1) f (profileDomain a) x m =
      slowDirectional a (m 0)
        (fun y ↦ iteratedFDerivWithin ℝ n f (profileDomain a) y (Fin.tail m)) x := by
  rw [iteratedFDerivWithin_succ_apply_left, slowDirectional,
    fderivWithin_continuousMultilinear_apply_const_apply (uniqueDiffOn_profile_domain a x hx)]
  exact hf.differentiableOn_iteratedFDerivWithin (by simp) (uniqueDiffOn_profile_domain a) x hx

private theorem slowDirectional_comm {a : ℝ} {f : ProfilePoint → ℂ}
    (hf : ContDiffOn ℝ ∞ f (profileDomain a)) (v w : ProfilePoint) {x : ProfilePoint}
    (hx : x ∈ profileDomain a) :
    slowDirectional a v (slowDirectional a w f) x =
      slowDirectional a w (slowDirectional a v f) x := by
  have hs := uniqueDiffOn_profile_domain a
  have hd : ContDiffOn ℝ ∞ (fderivWithin ℝ f (profileDomain a)) (profileDomain a) :=
    ((contDiffOn_succ_iff_fderivWithin hs).mp hf).2.2
  have hdiff := hd.differentiableOn (by simp) x hx
  have hcl : x ∈ closure (interior (profileDomain a)) := by
    simpa only [profileDomain, interior_prod_eq, interior_Ici, interior_univ, closure_prod_eq,
      closure_Ioi, closure_univ] using hx
  have hsym := (hf x hx).isSymmSndFDerivWithinAt (by simp) hs hcl hx v w
  unfold slowDirectional
  rw [fderivWithin_clm_apply (hs x hx) hdiff (differentiableWithinAt_const w),
    fderivWithin_clm_apply (hs x hx) hdiff (differentiableWithinAt_const v)]
  simpa only [fderivWithin_const_apply, ContinuousLinearMap.comp_zero, zero_add,
    ContinuousLinearMap.flip_apply] using hsym

private theorem jet_slowDirectional_apply {a : ℝ} {f : ProfilePoint → ℂ}
    (hf : ContDiffOn ℝ ∞ f (profileDomain a)) (v : ProfilePoint)
    {x : ProfilePoint} (hx : x ∈ profileDomain a) {n : ℕ} (m : Fin n → ProfilePoint) :
    iteratedFDerivWithin ℝ n (slowDirectional a v f) (profileDomain a) x m =
      slowDirectional a v (fun y ↦ iteratedFDerivWithin ℝ n f (profileDomain a) y m) x := by
  induction n generalizing x with
  | zero => simp only [iteratedFDerivWithin_zero_apply]
  | succ n ih =>
    rw [jet_succ_apply_eq_slowDirectional (smooth_slowDirectional hf v) hx m]
    let g := fun y ↦ iteratedFDerivWithin ℝ n f (profileDomain a) y (Fin.tail m)
    have he : EqOn
        (fun y ↦ iteratedFDerivWithin ℝ n (slowDirectional a v f) (profileDomain a) y (Fin.tail m))
        (slowDirectional a v g) (profileDomain a) := fun _ hy ↦ ih hy (Fin.tail m)
    unfold slowDirectional at *
    rw [fderivWithin_congr' he hx]
    change slowDirectional a (m 0) (slowDirectional a v g) x = _
    rw [slowDirectional_comm (f := g) ?_ (m 0) v hx]
    · unfold slowDirectional
      exact congrArg (fun L : ProfilePoint →L[ℝ] ℂ ↦ L v)
        (fderivWithin_congr' (fun _ hy ↦ (jet_succ_apply_eq_slowDirectional hf hy m).symm) hx)
    · exact (ContinuousMultilinearMap.apply ℝ _ ℂ (Fin.tail m)).contDiff.comp_contDiffOn
        (fun p hp ↦ (hf p hp).iteratedFDerivWithin_right (uniqueDiffOn_profile_domain a) (by simp) hp)

private theorem slowDirectional_tangent_eq_zero {a : ℝ} {f : ProfilePoint → ℂ}
    (hf : DifferentiableOn ℝ f (profileDomain a)) {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    (hf₀ : ∀ y ∈ V, f (a, y) = 0) {y : ℝ × ℝ} (hy : y ∈ V) (w : ℝ × ℝ) :
    slowDirectional a (0, w) f (a, y) = 0 := by
  have hx : (a, y) ∈ profileDomain a := ⟨le_rfl, mem_univ _⟩
  let L (t : ℝ) : ProfilePoint := (a, y + t • w)
  have hL : HasDerivAt L (0, w) 0 := by
    have h := (hasDerivAt_const (x := (0 : ℝ)) y).add ((hasDerivAt_id 0).smul_const w)
    simpa [L] using HasDerivAt.prodMk (hasDerivAt_const (x := (0 : ℝ)) a) h
  have hc := (hf _ hx).hasFDerivWithinAt.comp_hasDerivAt_of_eq (0 : ℝ) hL
    (Eventually.of_forall fun t ↦ show L t ∈ profileDomain a from ⟨le_rfl, mem_univ _⟩)
    (by simp [L])
  have he : (fun t ↦ f (L t)) =ᶠ[𝓝 (0 : ℝ)] (fun _ ↦ 0) := by
    have hcont : Continuous (fun t : ℝ ↦ y + t • w) :=
      continuous_const.add (continuous_id.smul continuous_const)
    filter_upwards [hcont.continuousAt.eventually (hV.mem_nhds (by simpa using hy))] with t ht
    exact hf₀ _ ht
  have hc' : HasDerivAt (fun t ↦ f (L t)) (slowDirectional a (0, w) f (a, y)) 0 := by
    simpa [L, Function.comp_def, slowDirectional] using hc
  exact hc'.unique ((hasDerivAt_const (x := (0 : ℝ)) (0 : ℂ)).congr_of_eventuallyEq he)

/-- For a smooth scalar transport equation near an open part of the initial
slice, zero initial data and a flat source give zero jets of every order.
The direction has unit radial component, and the damping is constant. -/
theorem iteratedFDerivWithin_eq_zero_of_initial_transport {a : ℝ}
    {V : Set (ℝ × ℝ)} (hV : IsOpen V) {f g : ProfilePoint → ℂ}
    (hf : ContDiffOn ℝ ∞ f (profileDomain a)) (hg : ContDiffOn ℝ ∞ g (profileDomain a))
    (v : ℝ × ℝ) (b : ℂ)
    (he : ∀ y ∈ V,
      (fun x ↦ fderivWithin ℝ f (profileDomain a) x (1, v)) =ᶠ[𝓝[profileDomain a] (a, y)]
        (fun x ↦ g x - b * f x))
    (hf₀ : ∀ y ∈ V, f (a, y) = 0)
    (hg₀ : ∀ y ∈ V, ∀ n, iteratedFDerivWithin ℝ n g (profileDomain a) (a, y) = 0)
    (n : ℕ) (y : ℝ × ℝ) (hy : y ∈ V) :
    iteratedFDerivWithin ℝ n f (profileDomain a) (a, y) = 0 := by
  induction n generalizing y with
  | zero =>
    ext m
    simp only [iteratedFDerivWithin_zero_apply, _root_.zero_apply, hf₀ y hy]
  | succ n ih =>
    have hx : (a, y) ∈ profileDomain a := ⟨le_rfl, mem_univ _⟩
    have hs := uniqueDiffOn_profile_domain a
    ext m
    rw [_root_.zero_apply, jet_succ_apply_eq_slowDirectional hf hx m]
    let j := fun x ↦ iteratedFDerivWithin ℝ n f (profileDomain a) x (Fin.tail m)
    have hj : ContDiffOn ℝ ∞ j (profileDomain a) :=
      (ContinuousMultilinearMap.apply ℝ _ ℂ (Fin.tail m)).contDiff.comp_contDiffOn
        (fun p hp ↦ (hf p hp).iteratedFDerivWithin_right hs (by simp) hp)
    have ht (w : ℝ × ℝ) : slowDirectional a (0, w) j (a, y) = 0 :=
      slowDirectional_tangent_eq_zero (hj.differentiableOn (by simp)) hV
        (fun y hy ↦ by simp only [j, ih y hy, _root_.zero_apply]) hy w
    have hv : slowDirectional a (1, v) j (a, y) = 0 := by
      change slowDirectional a (1, v)
        (fun x ↦ iteratedFDerivWithin ℝ n f (profileDomain a) x (Fin.tail m)) (a, y) = 0
      rw [← jet_slowDirectional_apply hf (1, v) hx]
      have heq : slowDirectional a (1, v) f =ᶠ[𝓝[profileDomain a] (a, y)]
          (fun x ↦ g x - b * f x) := he y hy
      rw [heq.iteratedFDerivWithin_eq (heq.eq_of_nhdsWithin hx) n]
      change iteratedFDerivWithin ℝ n (g - fun x ↦ b • f x) (profileDomain a) (a, y) (Fin.tail m) = 0
      rw [iteratedFDerivWithin_sub_apply (hg _ hx |>.of_le (by simp))
        ((hf.const_smul b) _ hx |>.of_le (by simp)) hs hx]
      have hsm : (fun x ↦ b • f x) = b • f := rfl
      rw [hsm, iteratedFDerivWithin_const_smul_apply (hf _ hx |>.of_le (by simp)) hs hx,
        hg₀ y hy n, ih y hy]
      simp only [_root_.zero_apply, smul_zero, sub_zero]
    change slowDirectional a (m 0) j (a, y) = 0
    have hv' : m 0 = (m 0).1 • ((1, v) : ProfilePoint) + (0, (m 0).2 - (m 0).1 • v) := by
      ext <;> simp [add_sub_cancel]
    unfold slowDirectional at *
    rw [hv', map_add, map_smul, hv, ht, smul_zero, add_zero]


private theorem incident_coefficients_eventually_zero {N Λ : ℕ} {lam : ℝ × ℝ → ℝ}
    (A : IncidentLabels N Λ) {y : ℝ × ℝ} (hy : y ∉ tsupport lam) :
    (fun x : ProfilePoint ↦ incidentCoefficients A lam x.1 x.2) =ᶠ[𝓝[profileDomain 1] (1, y)] 0 := by
  let V : Set ProfilePoint :=
    ⋂ k : AngularIndex N, (fun x : ProfilePoint ↦
      x.2 - (x.1 - 1) • incidentVelocity N Λ k) ⁻¹' (tsupport lam)ᶜ
  have hV : IsOpen V := isOpen_iInter_of_finite fun k ↦
    (isClosed_closure : IsClosed (tsupport lam)).isOpen_compl.preimage
      (continuous_snd.sub ((continuous_fst.sub continuous_const).smul continuous_const))
  have hmem : (1, y) ∈ V := mem_iInter.mpr fun k ↦ by
    change y - (1 - 1 : ℝ) • incidentVelocity N Λ k ∉ tsupport lam
    simpa only [sub_self, zero_smul, sub_zero] using hy
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hV.mem_nhds hmem)] with x hx
  exact (incident_series_eq_zero_of_envelope_eq_zero A
    (fun k ↦ image_eq_zero_of_notMem_tsupport (mem_iInter.mp hx k))).2.1

/-- The actual normalized resonant solver is flat at the initial slice
outside the envelope support if its forcing is flat there. -/
theorem IncidentLabels.jetSeminorm_incidentTransportVelocity_eq_zero
    {N Λ : ℕ} {S : Set (ℝ × ℝ)} {lam : ℝ × ℝ → ℝ}
    {R : ProfilePoint → WaveLattice → ℂ}
    (hN : 0 < N) (hΛ : 4 ≤ Λ) (hlam : ContDiff ℝ ∞ lam)
    (hcompact : HasCompactSupport lam)
    (hquarter : ∀ (k : AngularIndex N), ∀ t ∈ Ici (1 : ℝ), ∀ y,
      |angularTemporal N k * incidentAmplitude N Λ lam y *
        burgIntegral (angularDamping N Λ k) t| ≤ 1 / 4)
    (hR : RapidProfile 1 S R)
    (hreal : ∀ x ∈ profileDomain 1, LatticeConjSymmetric (R x))
    (hflat : ∀ y ∉ tsupport lam, ∀ n q,
      iteratedFDerivWithin ℝ n (fun x ↦ R x q) (profileDomain 1) (1, y) = 0)
    (y : ℝ × ℝ) (hy : y ∉ tsupport lam) (n j : ℕ) :
    (IncidentLabels.incidentTransportVelocity hN hΛ hlam hcompact hquarter zero_le_one hR).jetSeminorm n j ⟨(1, y), le_rfl, mem_univ _⟩ = 0 := by
  let A := incidentLabels hN hΛ
  let U := IncidentLabels.incidentTransportVelocity hN hΛ hlam hcompact hquarter zero_le_one hR
  let B := incidentTransportBackground hN hΛ hlam hcompact hquarter
  apply jetSeminorm_eq_zero_of_forall_coefficient_jet_eq_zero
  intro q
  by_cases hq : q ∈ A.nonzeroAngularResonances
  · let b : ℂ := (planarNormSq (latticeVelocity Λ q.1) : ℂ)
    apply iteratedFDerivWithin_eq_zero_of_initial_transport
      (V := (tsupport lam)ᶜ) (isClosed_closure : IsClosed (tsupport lam)).isOpen_compl
      (U.locallyRapid_representative.contDiffOn q) (g := fun x ↦ b • R x q)
      ((hR.1 q).const_smul b) (latticeVelocity Λ q.1) b _ _ _ n y hy
    · intro w hw
      filter_upwards [incident_coefficients_eventually_zero A hw, self_mem_nhdsWithin] with x hx hxd
      let z : profileDomain 1 := ⟨x, hxd⟩
      have hb : B z = 0 := by
        ext p
        rw [incident_transport_background_apply hN hΛ hlam hcompact hquarter z]
        exact congrFun hx p
      have hprod : eval z (B * U) = 0 := by
        rw [map_mul, eval_apply, eval_apply, hb, zero_mul]
      have hcoupling : fastAxialDerivation A.d (B * U) z q = 0 := by
        rw [fastAxialDerivation_apply]
        change _ * eval z (B * U) q = 0
        rw [hprod, RapidSeries.zero_apply, mul_zero]
      have he := IncidentLabels.incident_transport_velocity_equation hN hΛ hlam hcompact
        hquarter zero_le_one hR hreal z hq
      change directionalDerivation (1, latticeVelocity Λ q.1) U z q + b * U z q -
        b * (x.1 : ℂ) ^ 2 * fastAxialDerivation A.d (B * U) z q = b * R x q at he
      rw [hcoupling, mul_zero, sub_zero, directionalDerivation_apply] at he
      rw [U.representative_apply z q]
      exact eq_sub_of_add_eq he
    · intro w _
      rw [U.representative_apply ⟨(1, w), le_rfl, mem_univ _⟩ q]
      exact IncidentLabels.incident_transport_velocity_initial hN hΛ hlam hcompact hquarter
        zero_le_one hR w q
    · intro w hw k
      change iteratedFDerivWithin ℝ k (b • fun x ↦ R x q) (profileDomain 1) (1, w) = 0
      rw [iteratedFDerivWithin_const_smul_apply]
      · rw [hflat w hw k q, smul_zero]
      · exact (hR.1 q _ ⟨le_rfl, mem_univ _⟩).of_le (by simp)
      · exact uniqueDiffOn_profile_domain 1
      · exact ⟨le_rfl, mem_univ _⟩
  · have hz : EqOn (fun x ↦ U.representative x q) (0 : ProfilePoint → ℂ)
        (profileDomain 1) := by
      intro x hx
      let z : profileDomain 1 := ⟨x, hx⟩
      change U.representative z.val q = 0
      rw [U.representative_apply z q]
      by_contra hn
      exact hq (IncidentLabels.support_incident_transport_velocity hN hΛ hlam hcompact
        hquarter zero_le_one hR hreal z hn)
    rw [iteratedFDerivWithin_congr hz (show (1, y) ∈ profileDomain 1 from ⟨le_rfl, mem_univ _⟩),
      iteratedFDerivWithin_zero, Pi.zero_apply]


/-- The normalized axial, transport and principal updates send an input flat
off the initial envelope support to an output flat there. -/
theorem InitialProfile.jetSeminorm_inward_resonant_successor_eq_zero
    {N Λ : ℕ} {lam : ℝ × ℝ → ℝ} (hN : 0 < N) (hΛ : 4 ≤ Λ)
    (p : InitialProfile 1 (incidentLabels hN hΛ) lam)
    (hlam : ContDiff ℝ ∞ lam) (hcompact : HasCompactSupport lam)
    (hquarter : ∀ (k : AngularIndex N), ∀ t ∈ Ici (1 : ℝ), ∀ y,
      |angularTemporal N k * incidentAmplitude N Λ lam y *
        burgIntegral (angularDamping N Λ k) t| ≤ 1 / 4)
    (ℓ : ℝ) (c : ℕ → ℝ) {i : ℕ} (hi : 2 ≤ i)
    (F H : ℕ → SlowProfile 1) (hF₀ : F 0 = p.F0) (hzero : F i = 0)
    (hH : ∀ m (x : profileDomain 1) q, q ≠ 0 → H m x q = 0)
    (hFsym : ∀ m < i, ∀ x : profileDomain 1, LatticeConjSymmetric (F m x))
    (hHsym : ∀ m ≤ i - 2, ∀ x : profileDomain 1, LatticeConjSymmetric (H m x))
    (hF : ∀ y ∉ tsupport lam, ∀ m < i, ∀ n j,
      (F m).jetSeminorm n j ⟨(1, y), le_rfl, mem_univ _⟩ = 0) :
    let A := incidentLabels hN hΛ
    let Gb := radialPotentialCoeff 1 c ℓ
    let Fa := inwardAxialPotentialUpdate A.P A.d Λ i F H Gb
    let R := inwardResonantKnownResidual A ℓ i F H Gb
    ∀ (hR : RapidProfile 1 univ R.representative)
      (y : ℝ × ℝ), y ∉ tsupport lam → ∀ m ≤ i, ∀ n j,
      let U := IncidentLabels.incidentTransportVelocity hN hΛ hlam hcompact hquarter zero_le_one hR
      (inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ i Fa H Gb U m).jetSeminorm n j
        ⟨(1, y), le_rfl, mem_univ _⟩ = 0 := by
  intro A Gb Fa R hR
  let U := IncidentLabels.incidentTransportVelocity hN hΛ hlam hcompact hquarter zero_le_one hR
  let Fr := inwardResonantPotentialUpdate A.d i Fa U
  have hprincipal : profilePrincipal (inwardProfileOperators 1 A.P A.d Λ) (F 0) = 0 := by
    rw [hF₀]
    exact p.profilePrincipal_F0_eq_zero
  have hAngular (x : profileDomain 1) (q : WaveLattice) (hq : q.1 = 0) : F 0 x q = 0 := by
    rw [hF₀]
    by_contra hn
    exact (p.support_F0 x hn).2.1 hq
  have hGb (m : ℕ) (x : profileDomain 1) (q : WaveLattice) (hq : q ≠ 0) : Gb m x q = 0 := by
    rw [radialPotentialCoeff_apply, latticeDelta, ite_eq_right hq, mul_zero]
  have hFa₀ : Fa i = 0 := (Function.update_of_ne (by omega) _ _).trans hzero
  have hFa (y : ℝ × ℝ) (hy : y ∉ tsupport lam) (m : ℕ) (hm : m < i) (n j : ℕ) :
      (Fa m).jetSeminorm n j ⟨(1, y), le_rfl, mem_univ _⟩ = 0 :=
    jetSeminorm_inward_axial_update_eq_zero A.P_pos A.d_pos hi ℓ F H Gb
      ⟨(1, y), le_rfl, mem_univ _⟩ zero_le_one hH hGb hAngular hprincipal hzero (hF y hy) hm n j
  have hRflat (y : ℝ × ℝ) (hy : y ∉ tsupport lam) (n : ℕ) (q : WaveLattice) :
      iteratedFDerivWithin ℝ n (fun x ↦ R.representative x q) (profileDomain 1) (1, y) = 0 := by
    apply coefficient_jet_eq_zero_of_jetSeminorm_eq_zero R
      ⟨(1, y), le_rfl, mem_univ _⟩ n 0 _ q
    have hr := jetSeminorm_mask_inward_known_residual_eq_zero A.P A.d Λ hi
      A.nonzeroAngularResonances (fun h ↦ h.1 rfl) ℓ Fa H Gb ⟨(1, y), le_rfl, mem_univ _⟩
      zero_le_one hH hGb (hFa y hy) n 0
    simpa only [R, inwardResonantKnownResidual, hFa₀, profilePrincipal, map_zero, mul_zero,
      add_zero, sub_zero] using hr
  have hreal (x : ProfilePoint) (hx : x ∈ profileDomain 1) :
      LatticeConjSymmetric (R.representative x) := by
    rw [show R.representative x = (R ⟨x, hx⟩ : WaveLattice → ℂ) from
      funext (R.representative_apply ⟨x, hx⟩)]
    change LatticeConjSymmetric (inwardResonantKnownResidual A ℓ i F H Gb ⟨x, hx⟩)
    rw [inwardResonantKnownResidual_eq_inwardKnownResonantResidual]
    exact conj_symmetric_inward_known_resonant_residual A.P_pos A.d_pos ℓ c F H hi
      hprincipal hFsym hHsym _
  intro y hy m hm n j
  let z : profileDomain 1 := ⟨(1, y), le_rfl, mem_univ _⟩
  change (inwardPrincipalUpdate A.P A.d Λ A.P_pos A.d_pos ℓ i Fr H Gb m).jetSeminorm n j z = 0
  have hFr (k : ℕ) (hk : k < i) (l w : ℕ) : (Fr k).jetSeminorm l w z = 0 := by
    by_cases he : k = i - 1
    · subst k
      change (Function.update Fa (i - 1) _ (i - 1)).jetSeminorm l w z = 0
      rw [Function.update_self]
      exact flat_add (hFa y hy _ (by omega)) (flat_radialPrimitive A.d
        (fun s v ↦ IncidentLabels.jetSeminorm_incidentTransportVelocity_eq_zero hN hΛ hlam hcompact
          hquarter hR hreal hRflat y hy s v)) l w
    · change (Function.update Fa (i - 1) _ k).jetSeminorm l w z = 0
      rw [Function.update_of_ne he]
      exact hFa y hy k hk l w
  by_cases he : m = i
  · subst m
    exact jetSeminorm_inward_principal_update_eq_zero A.P_pos A.d_pos hi ℓ Fr H Gb z zero_le_one
      hH hGb ((Function.update_of_ne (by omega) _ _).trans hFa₀) hFr n j
  · rw [inwardPrincipalUpdate_of_ne A.P_pos A.d_pos ℓ Fr H Gb he]
    exact hFr m (by omega) n j


private theorem initial_input_jets_eq_zero {N Λ : ℕ} {A : IncidentLabels N Λ}
    {lam : ℝ × ℝ → ℝ} (p : InitialProfile 1 A lam) {y : ℝ × ℝ} (hy : y ∉ tsupport lam)
    {m : ℕ} (hm : m < 2) (n j : ℕ) :
    (p.firstInwardInput m).jetSeminorm n j ⟨(1, y), le_rfl, mem_univ _⟩ = 0 := by
  let z : profileDomain 1 := ⟨(1, y), le_rfl, mem_univ _⟩
  have hq : p.qIn.representative =ᶠ[𝓝[profileDomain 1] z.val] 0 := by
    filter_upwards [incident_coefficients_eventually_zero A hy, self_mem_nhdsWithin] with x hx hxd
    funext q
    rw [p.qIn.representative_apply ⟨x, hxd⟩ q, p.qIn_apply]
    exact congrFun hx q
  have hF : p.F0.representative =ᶠ[𝓝[profileDomain 1] z.val] 0 := by
    filter_upwards [hq, self_mem_nhdsWithin] with x hx hxd
    funext q
    rw [p.F0.representative_apply ⟨x, hxd⟩ q, p.F0_eq, radialPrimitive_apply,
      latticeRadialPrimitive, ← p.qIn.representative_apply ⟨x, hxd⟩ q, hx]
    exact zero_div _
  have h1 : p.F1Nonresonant.representative =ᶠ[𝓝[profileDomain 1] z.val] 0 := by
    filter_upwards [hq, hF,
      profileDirectionalDerivative_eventuallyEq (1, 0, 0) hF,
      profileDirectionalDerivative_eventuallyEq (0, 1, 0) hF,
      profileDirectionalDerivative_eventuallyEq (0, 0, 1) hF, self_mem_nhdsWithin]
      with x hqx _ ht h₁ h₂ hxd
    let u : profileDomain 1 := ⟨x, hxd⟩
    have hder (v : ProfilePoint)
        (hv : profileDirectionalDerivative 1 v p.F0.representative x =
          profileDirectionalDerivative 1 v 0 x) : eval u (directionalDerivation v p.F0) = 0 := by
      ext q
      rw [eval_apply, RapidSeries.zero_apply, directionalDerivation_apply]
      simpa only [profileDirectionalDerivative, Pi.zero_apply, fderivWithin_const_apply,
        _root_.zero_apply] using congrFun hv q
    have hq' : eval u p.qIn = 0 := by
      ext q
      rw [eval_apply, RapidSeries.zero_apply, ← p.qIn.representative_apply u q]
      exact congrFun hqx q
    have he : eval u (firstInwardForcing A.P A.d Λ p.F0 p.qIn) = 0 := by
      have htime : eval u (fastTemporalDerivation A.P (kappaDerivation 1 p.F0)) = 0 := by
        ext q
        change fastTemporalDerivation A.P (kappaDerivation 1 p.F0) u q = 0
        rw [fastTemporalDerivation_apply]
        change _ * eval u (directionalDerivation (1, 0, 0) p.F0) q = 0
        rw [hder _ ht, RapidSeries.zero_apply, mul_zero]
      have hs₁ : eval u (fastSpatialDerivation₁ A.P Λ (spatialDerivation₁ 1 p.F0)) = 0 := by
        ext q
        change fastSpatialDerivation₁ A.P Λ (spatialDerivation₁ 1 p.F0) u q = 0
        rw [fastSpatialDerivation₁_apply]
        change _ * eval u (directionalDerivation (0, 1, 0) p.F0) q = 0
        rw [hder _ h₁, RapidSeries.zero_apply, mul_zero]
      have hs₂ : eval u (fastSpatialDerivation₂ A.P Λ (spatialDerivation₂ 1 p.F0)) = 0 := by
        ext q
        change fastSpatialDerivation₂ A.P Λ (spatialDerivation₂ 1 p.F0) u q = 0
        rw [fastSpatialDerivation₂_apply]
        change _ * eval u (directionalDerivation (0, 0, 1) p.F0) q = 0
        rw [hder _ h₂, RapidSeries.zero_apply, mul_zero]
      simp only [firstInwardForcing, profileMixed, inwardProfileOperators, Derivation.coeFn_coe,
        map_add, map_sub, map_mul, htime, hs₁, hs₂, hq', mul_zero, zero_mul, sub_zero, add_zero]
    funext q
    rw [p.F1Nonresonant.representative_apply u q, p.F1Nonresonant_apply]
    change -(eval u (firstInwardForcing A.P A.d Λ p.F0 p.qIn)) q / _ = 0
    rw [he, RapidSeries.zero_apply, neg_zero, zero_div]
  have flat (f : SlowProfile 1) (hf : f.representative =ᶠ[𝓝[profileDomain 1] z.val] 0) :
      f.jetSeminorm n j z = 0 := by
    apply jetSeminorm_eq_zero_of_forall_coefficient_jet_eq_zero
    intro q
    rw [profile_jet_eq_of_eventuallyEq z.property hf n q]
    change iteratedFDerivWithin ℝ n (0 : ProfilePoint → ℂ) (profileDomain 1) z.val = 0
    simp only [iteratedFDerivWithin_zero, Pi.zero_apply]
  rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
  · exact flat p.F0 hF
  · exact flat p.F1Nonresonant h1

namespace InwardSequenceStage

variable {ι : Type*} {aStar : ℝ} {J D d D₁ : ι → ℝ} {N Λ : ℕ}
variable (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))
variable {hN : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ} {ℓ : ℝ}
variable {p : ∀ u k, InitialProfile 1 (incidentLabels hN hΛ) ((P u).envelope k)}
variable {M : ℕ} {S : ℕ → InwardSequenceStage 1 (fun u ↦ (P u).count)}

/-- With the canonical order-two start, all fast coefficient jets of a
finite inward history vanish at the initial slice off the local envelope
support. The estimate covers the partial top coefficient at each stage. -/
theorem History.fast_initial_jetSeminorm_eq_zero
    (hist : History P D₁ hN hΛ p c ℓ M S) (hc : c 0 = 1)
    (hrec : ∀ n : ℕ, 0 < n →
      (n : ℝ) * radialStationaryLogCoeff c n = c n - (if n = 1 then 2 else 0))
    (hforcing : ∀ u k, let A := incidentLabels hN hΛ
      resonantModes A.P A.d Λ (firstInwardForcing A.P A.d Λ (p u k).F0 (p u k).qIn) = 0)
    (hquarter : ∀ u k (j : AngularIndex N), ∀ t ∈ Ici (1 : ℝ), ∀ y,
      |angularTemporal N j * incidentAmplitude N Λ ((P u).envelope k) y *
        burgIntegral (angularDamping N Λ j) t| ≤ 1 / 4)
    (hD : ∀ u, 1 ≤ D u) (hJ : ∀ u, 12 * D u ≤ J u) (H₀ : ι → InwardSmoothBackground 1)
    (hinit :
      let A := incidentLabels hN hΛ
      let Gb := radialPotentialCoeff 1 c ℓ
      let V := fun u k (_ : ℕ) ↦ (H₀ u).chart ((P u).centers k)
        (P u).chart_pos (P u).chart_lt (P u).chart_inside
      let F := fun u k ↦ (p u k).firstInwardInput
      let R := fun u k ↦ inwardResonantKnownResidual A ℓ 2 (F u k) (V u k) Gb
      ∃ hR : ∀ u k, RapidProfile 1 univ (R u k).representative,
        let G := fun u k ↦ inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ 2
          (inwardAxialPotentialUpdate A.P A.d Λ 2 (F u k) (V u k) Gb) (V u k) Gb
          (IncidentLabels.incidentTransportVelocity hN hΛ ((P u).envelope_smooth k)
            ((P u).envelope_compact k) (hquarter u k) zero_le_one (hR u k))
        S 0 = initial P p (fun u k ↦ G u k 1) (fun u k ↦ G u k 2) H₀) :
    ∀ r ≤ M, ∀ u k, ∀ y ∉ tsupport ((P u).envelope k), ∀ m n j,
      ((S r).fast u k m).jetSeminorm n j ⟨(1, y), le_rfl, mem_univ _⟩ = 0 := by
  let A := incidentLabels hN hΛ
  let Gb := radialPotentialCoeff 1 c ℓ
  let V (r : ℕ) u k m := ((S r).slow u m).chart ((P u).centers k)
    (P u).chart_pos (P u).chart_lt (P u).chart_inside
  have hdef := hist.defect_stages P zero_le_one hc hrec hforcing hquarter hD hJ H₀ hinit
  suffices h : ∀ r ≤ M, ∀ u k, ∀ y ∉ tsupport ((P u).envelope k), ∀ m ≤ r + 2, ∀ n j,
      ((S r).fast u k m).jetSeminorm n j ⟨(1, y), le_rfl, mem_univ _⟩ = 0 by
    intro r hr u k y hy m n j
    by_cases hm : m ≤ r + 2
    · exact h r hr u k y hy m hm n j
    · rw [(hdef r hr u k).tail_zero m (Nat.lt_of_not_ge hm), jetSeminorm_zero]
  intro r
  induction r with
  | zero =>
    intro _ u k y hy m hm n j
    let H : ℕ → SlowProfile 1 := fun _ ↦ (H₀ u).chart ((P u).centers k)
      (P u).chart_pos (P u).chart_lt (P u).chart_inside
    obtain ⟨hR, hS⟩ := hinit
    let U := fun u k ↦ IncidentLabels.incidentTransportVelocity hN hΛ ((P u).envelope_smooth k)
      ((P u).envelope_compact k) (hquarter u k) zero_le_one (hR u k)
    let V₀ := fun u k (_ : ℕ) ↦ (H₀ u).chart ((P u).centers k)
      (P u).chart_pos (P u).chart_lt (P u).chart_inside
    let G := fun u k ↦ inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ 2
      (inwardAxialPotentialUpdate A.P A.d Λ 2 (p u k).firstInwardInput (V₀ u k) Gb)
      (V₀ u k) Gb (U u k)
    change S 0 = initial P p (fun u k ↦ G u k 1) (fun u k ↦ G u k 2) H₀ at hS
    have hG : (initial P p (fun u k ↦ G u k 1) (fun u k ↦ G u k 2) H₀).fast u k = G u k :=
      initial_fast_eq_order_two_successor P (p := p) (c := c) (ℓ := ℓ) H₀ U u k
    rw [hS, hG]
    obtain ⟨F, hF⟩ := (p u k).inward_joint_stage_one (hforcing u k) ℓ H Gb
    have hprev := hF.to_defect_stage
    have hsym (l : ℕ) (_ : l < 2) (z : profileDomain 1) :
        LatticeConjSymmetric ((p u k).firstInwardInput l z) := by
      rw [← hprev.eq_firstInwardInput]
      exact (hprev.regular l).2 z
    exact (p u k).jetSeminorm_inward_resonant_successor_eq_zero hN hΛ
      ((P u).envelope_smooth k) ((P u).envelope_compact k) (hquarter u k) ℓ c (by decide)
      (p u k).firstInwardInput H rfl rfl
      (fun _ z _ hq ↦ inwardBackgroundProfile_apply_of_ne_zero _ _ _ _ (H₀ u).smooth z hq)
      hsym (fun _ _ z ↦ inwardBackgroundProfile_conjSymmetric _ _ _ _ (H₀ u).smooth z)
      (fun w hw _ hl l b ↦ initial_input_jets_eq_zero (p u k) hw hl l b)
      (hR u k) y hy m hm n j
  | succ r ih =>
    intro hr u k y hy m hm n j
    have step := hist.step r (by omega)
    obtain ⟨ha, hq, hR, hup, _⟩ := step.fast_update
    let F := Function.update ((S r).fast u k) (r + 3) (0 : SlowProfile 1)
    have hF (l : ℕ) (hl : l < r + 3) : F l = (S r).fast u k l :=
      Function.update_of_ne (ne_of_lt hl) _ _
    have hlead : F 0 = (p u k).F0 :=
      (hF 0 (by omega)).trans ((hist.bounds r (by omega)).leading u k)
    rw [hup u k]
    exact (p u k).jetSeminorm_inward_resonant_successor_eq_zero hN hΛ
      ((P u).envelope_smooth k) ((P u).envelope_compact k) (hq u k) ℓ c (by omega)
      F (V (r + 1) u k) hlead (Function.update_self _ _ _)
      (fun l z _ hne ↦ inwardBackgroundProfile_apply_of_ne_zero _ _ _ _
        ((S (r + 1)).slow u l).smooth z hne)
      (fun l hl z ↦ hF l hl ▸ ((hdef r (by omega) u k).regular l).2 z)
      (fun l _ z ↦ inwardBackgroundProfile_conjSymmetric _ _ _ _ ((S (r + 1)).slow u l).smooth z)
      (fun w hw l hl b s ↦ by rw [hF l hl]; exact ih (by omega) u k w hw l (by omega) b s)
      (hR u k) y hy m (by omega) n j

end InwardSequenceStage
end NLW
