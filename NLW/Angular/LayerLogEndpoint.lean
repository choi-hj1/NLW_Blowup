module

public import NLW.Angular.LayerUniform

import NLW.Angular.JetMultipliers
import NLW.Angular.LayerTaper
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Uniform smallness at the logarithmic left endpoint

The exponential layer bounds absorb fixed polynomial growth and fixed power
losses on a translated unit strip. The left taper is applied to the potential
before differentiation to obtain the corresponding velocity correction.
-/

public section

open scoped ContDiff

namespace NLW.SlowProfile

private theorem jetSeminorm_le_of_weight_le {a : ℝ} (f : SlowProfile a) (n : ℕ)
    {j k : ℕ} (hj : j ≤ k) (x : profileDomain a) :
    f.jetSeminorm n j x ≤ f.jetSeminorm n k x := by
  unfold jetSeminorm profileJetSeminorm
  exact (f.summable_jetSeminorm n j x).tsum_le_tsum
    (fun mode ↦ mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_lattice_weight mode) hj)
      (norm_nonneg _)) (f.summable_jetSeminorm n k x)

namespace LayerUniformBound

/-- Slow jet orders and lattice weights up to fixed limits share a single power bound.
The offset may be any fixed real number, and the estimate holds for the whole
family, including families with a different small parameter on each slice. -/
theorem log_endpoint {ι : Type} {a ε : ι → ℝ} {f : ∀ i, SlowProfile (a i)}
    {Γ : ι → ℝ × ℝ → ℝ}
    (hf : LayerUniformBound a (fun i x ↦ Real.exp (x.1 / Γ i x.2)) f)
    {Γmax M B loss l : ℝ} (hΓmax : 0 < Γmax) (hM : 0 < M)
    (hmargin : loss + l < M / Γmax)
    (hΓ : ∀ i (x : profileDomain (a i)), x.val.1 ≤ 0 → 0 < Γ i x.val.2 ∧ Γ i x.val.2 ≤ Γmax)
    (N k q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, 0 < ε i → ε i ≤ min 1 (Real.exp (-B / M)) →
      ∀ x : profileDomain (a i), x.val.1 ≤ -M * Real.log (ε i)⁻¹ + B →
      ∀ n ≤ N, ∀ j ≤ k, (1 + |x.val.1|) ^ q * ((ε i) ^ (-loss) * (f i).jetSeminorm n j x) ≤
        C * (ε i) ^ l := by
  obtain ⟨H, hH, p, hp⟩ :=
    hf.uniform (fun _ _ _ ↦ Real.exp_nonneg _) N k
  obtain ⟨K, hK, htail⟩ :=
    exists_bound_layer_tail (↑(q + p)) loss l M Γmax B hM hΓmax hmargin
  refine ⟨H * K, mul_nonneg hH hK, ?_⟩
  intro i hε hsmall x hx n hn j hj
  have hlog := (Real.log_le_iff_le_exp hε).2 (hsmall.trans (min_le_right _ _))
  have hmul := (le_div_iff₀ hM).1 hlog
  have hx₀ : x.val.1 ≤ 0 := hx.trans (by
    rw [Real.log_inv, neg_mul_neg, mul_comm M]
    linarith only [hmul])
  obtain ⟨hpos, hle⟩ := hΓ i x hx₀
  have hpow := pow_nonneg (add_nonneg zero_le_one (abs_nonneg x.val.1)) q
  have hεpow := Real.rpow_nonneg hε.le (-loss)
  calc
    _ ≤ (1 + |x.val.1|) ^ q *
        ((ε i) ^ (-loss) * (H * (1 + |x.val.1|) ^ p * Real.exp (x.val.1 / Γ i x.val.2))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((jetSeminorm_le_of_weight_le (f i) n hj x).trans (hp n hn i x hx₀)) hεpow) hpow
    _ = H * ((ε i) ^ (-loss) *
        ((1 + |x.val.1|) ^ (↑(q + p) : ℝ) * Real.exp (x.val.1 / Γ i x.val.2))) := by
      rw [Real.rpow_natCast, pow_add]
      ring
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (htail hε (hsmall.trans (min_le_left _ _)) hpos hle hx₀ hx) hH

/-- One endpoint speed works for every fixed jet order and radial polynomial
loss at the prescribed target accuracy and small-parameter loss. -/
theorem exists_log_endpoint_speed {Γmax loss l : ℝ} (hΓmax : 0 < Γmax) :
    ∃ M : ℝ, 0 < M ∧ loss + l < M / Γmax := by
  refine ⟨Γmax * (max 0 (loss + l) + 1), mul_pos hΓmax (by positivity), ?_⟩
  apply (lt_div_iff₀ hΓmax).2
  rw [mul_comm Γmax]
  exact mul_lt_mul_of_pos_right (lt_add_of_le_of_pos (le_max_right _ _) zero_lt_one) hΓmax

end LayerUniformBound

/-- The radial cutoff for the part removed by the left taper. The multiplier
is one through r₀ and zero from r₀ + 1 onward. -/
noncomputable def layerLeftCutoff (r₀ : ℝ) : ℝ → ℝ :=
  fun r ↦ Real.smoothTransition (1 - (r - r₀))

/-- The left cutoff is smooth, including at the ends of the unit transition. -/
theorem contDiff_layerLeftCutoff (r₀ : ℝ) : ContDiff ℝ ∞ (layerLeftCutoff r₀) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.sub contDiff_const))

/-- The removed multiplier equals one up to the left endpoint. -/
theorem layerLeftCutoff_eq_one {r₀ r : ℝ} (hr : r ≤ r₀) : layerLeftCutoff r₀ r = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith only [hr])

/-- The removed multiplier vanishes from the right end of the strip onward. -/
theorem layerLeftCutoff_eq_zero {r₀ r : ℝ} (hr : r₀ + 1 ≤ r) : layerLeftCutoff r₀ r = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith only [hr])

/-- Embed the removed multiplier as a radial zero mode in the slow-profile algebra. -/
noncomputable def layerLeftCutoffProfile (a r₀ : ℝ) : SlowProfile a :=
  zeroMode (fun x ↦ Complex.ofRealCLM (layerLeftCutoff r₀ x.1))
    (Complex.ofRealCLM.contDiff.comp ((contDiff_layerLeftCutoff r₀).comp contDiff_fst)).contDiffOn

/-- The removed profile is given by its scalar multiplier in the joint zero mode. -/
theorem layerLeftCutoffProfile_apply (a r₀ : ℝ) (x : profileDomain a) (q : WaveLattice) :
    layerLeftCutoffProfile a r₀ x q = (layerLeftCutoff r₀ x.val.1 : ℂ) * latticeDelta q :=
  zeroMode_apply _ _ x q

/-- Multiplying by the cutoff scales each coefficient by the same radial multiplier. -/
theorem layerLeftCutoffProfile_mul_apply {a : ℝ} (r₀ : ℝ) (f : SlowProfile a)
    (x : profileDomain a) (q : WaveLattice) :
    (layerLeftCutoffProfile a r₀ * f) x q = (layerLeftCutoff r₀ x.val.1 : ℂ) * f x q :=
  zeroMode_mul_apply _ _ f x q

/-- The tapered potential uses the complementary scalar cutoff on every mode. -/
theorem layerLeftTaper_apply {a : ℝ} (r₀ : ℝ) (f : SlowProfile a)
    (x : profileDomain a) (q : WaveLattice) :
    (f - layerLeftCutoffProfile a r₀ * f) x q =
      (1 - (layerLeftCutoff r₀ x.val.1 : ℂ)) * f x q := by
  have h := congrArg (fun g : SlowProfile a ↦ g x q)
    (sub_add_cancel f (layerLeftCutoffProfile a r₀ * f))
  change (f - layerLeftCutoffProfile a r₀ * f + layerLeftCutoffProfile a r₀ * f) x q = _ at h
  rw [add_apply, layerLeftCutoffProfile_mul_apply] at h
  rw [sub_mul, one_mul, eq_sub_iff_add_eq]
  exact h

private theorem jetSeminorm_layerLeftCutoffProfile_le {a r₀ : ℝ} (n k : ℕ)
    (x : profileDomain a) :
    (layerLeftCutoffProfile a r₀).jetSeminorm n k x ≤
      ‖iteratedFDeriv ℝ n (layerLeftCutoff 0) (x.val.1 - r₀)‖ := by
  let g : ProfilePoint → ℝ := layerLeftCutoff r₀ ∘ Prod.fst
  have hg : ContDiff ℝ ∞ g := (contDiff_layerLeftCutoff r₀).comp contDiff_fst
  have heq : (layerLeftCutoffProfile a r₀).jetSeminorm n k x = ‖iteratedFDeriv ℝ n g x.val‖ := by
    rw [jetSeminorm_eq_of_representative _
      (fun z q ↦ (Complex.ofRealCLM ∘ g) z * latticeDelta q)
      (fun z q ↦ (layerLeftCutoffProfile_apply a r₀ z q).symm)]
    unfold profileJetSeminorm
    rw [tsum_eq_single (0 : WaveLattice)]
    · have hw : latticeWeight (0 : WaveLattice) = 1 := by norm_num [latticeWeight, quadHeight]
      simp only [hw, latticeDelta, ite_true, mul_one, one_pow, one_mul]
      change ‖iteratedFDerivWithin ℝ n (Complex.ofRealLI ∘ g) (profileDomain a) x.val‖ = _
      rw [Complex.ofRealLI.norm_iteratedFDerivWithin_comp_left hg.contDiffAt.contDiffWithinAt
          (uniqueDiffOn_profile_domain a) x.property (by simp),
        iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_profile_domain a)
          (hg.contDiffAt.of_le (by simp)) x.property]
    · intro q hq
      simp only [latticeDelta, ite_eq_right hq, mul_zero]
      change latticeWeight q ^ k * ‖iteratedFDerivWithin ℝ n (0 : ProfilePoint → ℂ) _ _‖ = 0
      rw [iteratedFDerivWithin_zero, Pi.zero_apply, norm_zero, mul_zero]
  let L := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  rw [heq]
  change ‖iteratedFDeriv ℝ n (layerLeftCutoff r₀ ∘ L) x.val‖ ≤ _
  rw [L.iteratedFDeriv_comp_right (contDiff_layerLeftCutoff r₀) x.val (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hshift : layerLeftCutoff r₀ = fun r ↦ layerLeftCutoff 0 (r - r₀) :=
    funext fun r ↦ by simp only [layerLeftCutoff, sub_zero]
  have hderiv := iteratedFDeriv_comp_sub (𝕜 := ℝ) (f := layerLeftCutoff 0) n r₀ x.val.1
  rw [← hshift] at hderiv
  change ‖iteratedFDeriv ℝ n (layerLeftCutoff r₀) x.val.1‖ * ‖L‖ ^ n ≤ _
  rw [hderiv]
  exact mul_le_of_le_one_right (norm_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ ℝ (ℝ × ℝ)))

private theorem iteratedFDeriv_layerLeftCutoff_zero {r : ℝ} (hr : 1 < r) (n : ℕ) :
    iteratedFDeriv ℝ n (layerLeftCutoff 0) r = 0 := by
  have he : layerLeftCutoff 0 =ᶠ[nhds r] (0 : ℝ → ℝ) := by
    filter_upwards [isOpen_Ioi.mem_nhds hr] with t ht
    exact layerLeftCutoff_eq_zero (by simpa only [zero_add] using le_of_lt ht)
  rw [(he.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_zero, Pi.zero_apply]

/-- Translation of a left cutoff preserves uniform radial and slow jet bounds.
The bound also holds at the boundary of each closed profile domain. -/
theorem layerUniformBound_layerLeftCutoffProfile {ι : Type} (a r₀ : ι → ℝ) :
    LayerUniformBound a (fun _ _ ↦ 1) (fun i ↦ layerLeftCutoffProfile (a i) (r₀ i)) := by
  intro n k
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    ((contDiff_layerLeftCutoff 0).continuous_iteratedFDeriv (m := n) (by simp)).continuousOn
  refine ⟨max 1 A, zero_le_one.trans (le_max_left _ _), 0, fun i x _ ↦ ?_⟩
  simp only [pow_zero, mul_one]
  refine (jetSeminorm_layerLeftCutoffProfile_le n k x).trans ?_
  let r := x.val.1 - r₀ i
  change ‖iteratedFDeriv ℝ n (layerLeftCutoff 0) r‖ ≤ max 1 A
  rcases lt_or_ge r 0 with hr | hr
  · have he : layerLeftCutoff 0 =ᶠ[nhds r] (fun _ ↦ 1) := by
      filter_upwards [isOpen_Iio.mem_nhds hr] with t ht
      exact layerLeftCutoff_eq_one (le_of_lt ht)
    rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
    cases n with
    | zero => rw [norm_iteratedFDeriv_zero, norm_one]; exact le_max_left _ _
    | succ n =>
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n), Pi.zero_apply, norm_zero]
      exact zero_le_one.trans (le_max_left _ _)
  · rcases le_or_gt r 1 with hr' | hr'
    · exact (hA r ⟨hr, hr'⟩).trans (le_max_right _ _)
    · rw [iteratedFDeriv_layerLeftCutoff_zero hr', norm_zero]
      exact zero_le_one.trans (le_max_left _ _)

/-- Every jet of the removed multiplier vanishes strictly to the right of the strip. -/
theorem jetSeminorm_layerLeftCutoffProfile_eq_zero {a r₀ : ℝ} (n k : ℕ)
    (x : profileDomain a) (hx : r₀ + 1 < x.val.1) :
    (layerLeftCutoffProfile a r₀).jetSeminorm n k x = 0 := by
  refine le_antisymm ((jetSeminorm_layerLeftCutoffProfile_le n k x).trans_eq ?_)
    (jetSeminorm_nonneg _ n k x)
  rw [iteratedFDeriv_layerLeftCutoff_zero (by linarith only [hx]), norm_zero]

/-- Subtracting the removed potential and then differentiating changes the velocity
by the derivative of exactly that removed potential, multiplied by the graph factor. -/
theorem layerLeftCutoff_velocity_difference {a : ℝ} (r₀ : ℝ) (b f : SlowProfile a) :
    b * kappaDerivation a f - b * kappaDerivation a (f - layerLeftCutoffProfile a r₀ * f) =
      b * kappaDerivation a (layerLeftCutoffProfile a r₀ * f) := by
  rw [map_sub, ← mul_sub, sub_sub_cancel]

/-- Left tapering at the logarithmic endpoint costs at most the prescribed power
in both the potential and its differentiated velocity. The graph factor, such
as 2 / d_B, can have polynomially growing jets. The two estimates use one constant
for every point, member of the family, slow order through N, and lattice weight through k. -/
theorem LayerUniformBound.log_endpoint_taper {ι : Type} {a ε : ι → ℝ}
    {f b : ∀ i, SlowProfile (a i)} {Γ : ι → ℝ × ℝ → ℝ}
    (hf : LayerUniformBound a (fun i x ↦ Real.exp (x.1 / Γ i x.2)) f)
    (hb : LayerUniformBound a (fun _ _ ↦ 1) b)
    {Γmax M loss l : ℝ} (hΓmax : 0 < Γmax) (hM : 0 < M)
    (hmargin : loss + l < M / Γmax)
    (hΓ : ∀ i (x : profileDomain (a i)), x.val.1 ≤ 0 → 0 < Γ i x.val.2 ∧ Γ i x.val.2 ≤ Γmax)
    (N k q : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, 0 < ε i → ε i ≤ min 1 (Real.exp (-1 / M)) →
      ∀ (x : profileDomain (a i)), ∀ n ≤ N, ∀ j ≤ k,
        let removed := layerLeftCutoffProfile (a i) (-M * Real.log (ε i)⁻¹) * f i
        (1 + |x.val.1|) ^ q * ((ε i) ^ (-loss) * removed.jetSeminorm n j x) ≤ C * (ε i) ^ l ∧
        (1 + |x.val.1|) ^ q *
          ((ε i) ^ (-loss) * (b i * kappaDerivation (a i) removed).jetSeminorm n j x) ≤
          C * (ε i) ^ l := by
  let r₀ := fun i ↦ -M * Real.log (ε i)⁻¹
  let removed := fun i ↦ layerLeftCutoffProfile (a i) (r₀ i) * f i
  have hP : LayerUniformBound a (fun i x ↦ Real.exp (x.1 / Γ i x.2)) removed :=
    (layerUniformBound_layerLeftCutoffProfile a r₀).mul_of_polynomial hf
      (fun _ _ _ ↦ Real.exp_nonneg _)
  have hD : LayerUniformBound a (fun i x ↦ Real.exp (x.1 / Γ i x.2))
      (fun i ↦ kappaDerivation (a i) (removed i)) :=
    hP.directionalDerivation (1, 0, 0)
  have hV := hb.mul_of_polynomial hD (fun _ _ _ ↦ Real.exp_nonneg _)
  obtain ⟨A, hA, hpot⟩ := hP.log_endpoint (ε := ε) (B := 1) hΓmax hM hmargin hΓ N k q
  obtain ⟨D, hD₀, hvel⟩ := hV.log_endpoint (ε := ε) (B := 1) hΓmax hM hmargin hΓ N k q
  refine ⟨max A D, hA.trans (le_max_left _ _), ?_⟩
  intro i hε hsmall x n hn j hj
  have hεl := Real.rpow_nonneg hε.le l
  by_cases hx : x.val.1 ≤ r₀ i + 1
  · exact ⟨(hpot i hε hsmall x hx n hn j hj).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hεl),
      (hvel i hε hsmall x hx n hn j hj).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hεl)⟩
  · have hright := lt_of_not_ge hx
    have hPzero (m : ℕ) : (removed i).jetSeminorm m j x = 0 := by
      refine le_antisymm ((jetSeminorm_mul_le_of_le _ _ m j x
        (fun p _ ↦ (jetSeminorm_layerLeftCutoffProfile_eq_zero p j x hright).le)
        (B := ∑ p ∈ Finset.range (m + 1), (f i).jetSeminorm p j x)
        (fun p hp ↦ Finset.single_le_sum (fun s _ ↦ jetSeminorm_nonneg (f i) s j x)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hp)))).trans_eq ?_)
        (jetSeminorm_nonneg _ m j x)
      rw [zero_mul, mul_zero]
    have hVzero : (b i * kappaDerivation (a i) (removed i)).jetSeminorm n j x = 0 := by
      have hd (m : ℕ) : (kappaDerivation (a i) (removed i)).jetSeminorm m j x ≤ 0 := by
        have h := jetSeminorm_directionalDerivation_le (1, 0, 0) (removed i) m j x
        rwa [hPzero (m + 1), mul_zero] at h
      refine le_antisymm ((jetSeminorm_mul_le_of_le _ _ n j x
        (A := ∑ p ∈ Finset.range (n + 1), (b i).jetSeminorm p j x)
        (fun p hp ↦ Finset.single_le_sum (fun s _ ↦ jetSeminorm_nonneg (b i) s j x)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hp)))
        (fun p _ ↦ hd p)).trans_eq ?_) (jetSeminorm_nonneg _ n j x)
      rw [mul_zero, mul_zero]
    change _ * (_ * (removed i).jetSeminorm n j x) ≤ _ ∧
      _ * (_ * (b i * kappaDerivation (a i) (removed i)).jetSeminorm n j x) ≤ _
    rw [hPzero n, hVzero]
    simp only [mul_zero, and_self]
    exact mul_nonneg (hA.trans (le_max_left _ _)) hεl

end NLW.SlowProfile
