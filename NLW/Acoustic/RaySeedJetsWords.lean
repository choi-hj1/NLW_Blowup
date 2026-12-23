module

public import NLW.Acoustic.OuterDampingAmbient
public import NLW.Angular.SphereExtension

import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.FiniteNonlinearTrace
import all NLW.Acoustic.FiniteFlowCharts
import all NLW.Acoustic.FinitePhysicalMixedTame
import NLW.Acoustic.OuterExactGerm
import NLW.Acoustic.SeedTaperParts
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The words of the section in a chart of the sphere of radius `J`

Section 6.2 and Proposition 6.1. The words of a function of the height, the time angles and the
position are its iterated derivatives in the height, in the angles and along the rotations divided
by `J`. In the chart `y = u + v / J` about a direction `u` the rotation divided by `J` is an affine
vector field in `v`, whose coefficients are bounded for `J ≥ 1`. So the words at the center are
bounded by the derivatives in the chart, with a constant which depends only on the order of the
words.

* `exists_raySeedJets_param_bound`: derivatives of a function with parameters in a compact set.
* `exists_raySeedJets_word_le`: the bound of the words.
* `raySeedJets_word_unit`: the words of a function which is read at the unit direction of the
  position.
-/

public section

noncomputable section

open Filter Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Phys" => ℝ × (ℝ × ℝ) × Space
local notation "MixedLetter" => AcousticMixedLetter

/-- The derivatives in `x` at zero of a function of a parameter `p` and of `x` are bounded uniformly
for the parameters in a compact set, if the function is smooth at all points `(p, 0)` with `p` in
the set. -/
theorem exists_raySeedJets_param_bound {A X Y : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {K : Set A}
    (hK : IsCompact K) {F : A × X → Y} (hF : ∀ p ∈ K, ContDiffAt ℝ ∞ F (p, 0)) (i : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ p ∈ K, ContDiffAt ℝ ∞ (fun x ↦ F (p, x)) 0 ∧
      ‖iteratedFDeriv ℝ i (fun x ↦ F (p, x)) 0‖ ≤ C := by
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ p ∈ K, ‖iteratedFDeriv ℝ i F (p, 0)‖ ≤ C := by
    refine hK.exists_bound_of_continuousOn fun p hp ↦ ContinuousAt.continuousWithinAt ?_
    have h₁ : ContinuousAt (iteratedFDeriv ℝ i F) (p, 0) :=
      ((hF p hp).iteratedFDeriv_right (m := 0) (by simp)).continuousAt
    exact ContinuousAt.comp (f := fun p : A ↦ (p, (0 : X))) h₁
      (continuous_id.prodMk continuous_const).continuousAt
  refine ⟨|C|, abs_nonneg C, fun p hp ↦ ?_⟩
  let ι : X →L[ℝ] A × X := ContinuousLinearMap.inr ℝ A X
  have he : (fun x ↦ F (p, x)) = fun q ↦ F (ι q + (p, 0)) := by
    funext q
    have h₁ : ι q + (p, (0 : X)) = (p, q) := by
      change ((0 : A), q) + (p, 0) = _
      rw [Prod.mk_add_mk, zero_add, add_zero]
    rw [h₁]
  have h₀ : ι 0 + (p, (0 : X)) = (p, 0) := by rw [map_zero, zero_add]
  have hF' : ContDiffAt ℝ ∞ F (ι 0 + (p, 0)) := by
    rw [h₀]
    exact hF p hp
  rw [he]
  refine ⟨ContDiffAt.comp (f := fun q : X ↦ ι q + (p, 0)) 0 hF'
    (ι.contDiff.add contDiff_const).contDiffAt, ?_⟩
  refine (seedTaper_norm_iteratedFDeriv_comp_affine_le ι (ContinuousLinearMap.norm_inr_le_one ℝ A X)
    (p, (0 : X)) hF' i).trans ?_
  rw [h₀]
  exact (hC p hp).trans (le_abs_self C)

/-- The Leibniz bound for the derivatives of a linear map applied to a vector, at one point. -/
private theorem norm_iteratedFDeriv_apply_le {f : Phys → Phys →L[ℝ] ℝ} {g : Phys → Phys} {x : Phys}
    {n : ℕ} (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ‖iteratedFDeriv ℝ n (fun y ↦ f y (g y)) x‖ ≤ ∑ i ∈ Finset.range (n + 1),
      (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ * ‖iteratedFDeriv ℝ (n - i) g x‖ := by
  obtain ⟨U, hU, hxU, hfU⟩ := hf.contDiffOn' le_rfl (by simp)
  obtain ⟨V, hV, hxV, hgV⟩ := hg.contDiffOn' le_rfl (by simp)
  simp only [insert_eq_of_mem (mem_univ _), univ_inter] at hfU hgV
  have hW : IsOpen (U ∩ V) := hU.inter hV
  have hxW : x ∈ U ∩ V := ⟨hxU, hxV⟩
  have h := norm_iteratedFDerivWithin_clm_apply (𝕜 := ℝ) (hfU.mono inter_subset_left)
    (hgV.mono inter_subset_right) hW.uniqueDiffOn hxW le_rfl
  simpa only [iteratedFDerivWithin_of_isOpen _ hW hxW] using h

/-- The letters in the chart `y = u + s v`, with `s = 1 / J`. -/
private def chartVelocity (p : Space × ℝ) (j : MixedLetter) (z : Phys) : Phys :=
  dampingVelocity 1 j (z.1, (z.2.1, p.1 + p.2 • z.2.2))

/-- The words along the letters in the chart. -/
private def chartWord (p : Space × ℝ) (G : Phys → ℝ) : List MixedLetter → Phys → ℝ
  | [] => G
  | j :: w => fun z ↦ fderiv ℝ (chartWord p G w) z (chartVelocity p j z)

private theorem contDiff_chartVelocity (j : MixedLetter) :
    ContDiff ℝ ∞ fun x : (Space × ℝ) × Phys ↦ chartVelocity x.1 j x.2 :=
  (contDiff_dampingVelocity 1 j).comp (contDiff_snd.fst.prodMk (contDiff_snd.snd.fst.prodMk
    (contDiff_fst.fst.add (contDiff_fst.snd.smul contDiff_snd.snd.snd))))

private theorem contDiffAt_chartWord (p : Space × ℝ) {G : Phys → ℝ} {k : ℕ} {x : Phys}
    (hG : ContDiffAt ℝ k G x) (w : List MixedLetter) {n : ℕ} (hw : w.length + n ≤ k) :
    ContDiffAt ℝ n (chartWord p G w) x := by
  induction w generalizing n with
  | nil => exact hG.of_le (by exact_mod_cast (by simpa using hw))
  | cons j w ih =>
    have h := ih (n := n + 1) (by simp only [List.length_cons] at hw; omega)
    exact (h.fderiv_right (m := n) (by exact_mod_cast le_rfl)).clm_apply
      (((contDiff_chartVelocity j).comp (contDiff_const.prodMk
        contDiff_id)).contDiffAt.of_le (by simp))

/-- The bound of the derivatives of a word in the chart at the center. -/
private theorem exists_chartWord_le (w : List MixedLetter) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ p ∈ sphere (0 : Space) 1 ×ˢ Icc (0 : ℝ) 1, ∀ {G : Phys → ℝ} {k : ℕ},
      ContDiffAt ℝ k G 0 → w.length + n ≤ k → ∀ {B : ℝ}, 0 ≤ B →
        (∀ i ≤ w.length + n, ‖iteratedFDeriv ℝ i G 0‖ ≤ B) →
          ‖iteratedFDeriv ℝ n (chartWord p G w) 0‖ ≤ C * B := by
  induction w generalizing n with
  | nil =>
    refine ⟨1, zero_le_one, fun p _ {G k} _ _ {B} _ hB ↦ ?_⟩
    rw [one_mul]
    exact hB n (by simp)
  | cons j w ih =>
    choose C hC hbound using ih
    have hV (i : ℕ) := exists_raySeedJets_param_bound
      ((isCompact_sphere (0 : Space) 1).prod (isCompact_Icc (a := (0 : ℝ)) (b := 1)))
      (fun p _ ↦ (contDiff_chartVelocity j).contDiffAt (x := (p, 0))) i
    choose V hV₀ hV using hV
    refine ⟨∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * C (i + 1) * V (n - i),
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hC _)) (hV₀ _), ?_⟩
    intro p hp G k hG hk B hB₀ hB
    simp only [List.length_cons] at hk hB
    have hw := contDiffAt_chartWord p hG w (n := n + 1) (by omega)
    refine (norm_iteratedFDeriv_apply_le (hw.fderiv_right (m := n) (by exact_mod_cast le_rfl))
      ((hV 0 p hp).1.of_le (by simp))).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h₁ : ‖iteratedFDeriv ℝ i (fderiv ℝ (chartWord p G w)) 0‖ ≤ C (i + 1) * B := by
      rw [norm_iteratedFDeriv_fderiv]
      exact hbound (i + 1) p hp hG (by omega) hB₀ fun l hl ↦ hB l (by omega)
    calc
      _ ≤ (n.choose i : ℝ) * (C (i + 1) * B) * V (n - i) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg _)) (hV _ p hp).2 (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hC _) hB₀))
      _ = _ := by ring

/-- The linear part of the chart. -/
private def chartEquiv {J : ℝ} (hJ : J ≠ 0) : Phys ≃L[ℝ] Phys :=
  (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr ((ContinuousLinearEquiv.refl ℝ Angles).prodCongr
    (ContinuousLinearEquiv.smulLeft (Units.mk0 J⁻¹ (inv_ne_zero hJ))))

private theorem chartEquiv_apply {J : ℝ} (hJ : J ≠ 0) (z : Phys) :
    chartEquiv hJ z = (z.1, (z.2.1, J⁻¹ • z.2.2)) := rfl

/-- The words of a function in the chart are the words along the letters in the chart. No regularity
is needed, since the chart is an affine isomorphism. -/
private theorem word_chart {J : ℝ} (hJ : J ≠ 0) (F : Phys → ℝ) (c : Phys) (w : List MixedLetter)
    (z : Phys) : dampingAmbientWord J F w (c + chartEquiv hJ z) =
      chartWord (c.2.2, J⁻¹) (fun z ↦ F (c + chartEquiv hJ z)) w z := by
  induction w generalizing z with
  | nil => rfl
  | cons j w ih =>
    have h₁ : chartWord (c.2.2, J⁻¹) (fun z ↦ F (c + chartEquiv hJ z)) w =
        (fun x ↦ dampingAmbientWord J F w (c + x)) ∘ chartEquiv hJ := funext fun z ↦ (ih z).symm
    change fderiv ℝ (dampingAmbientWord J F w) (c + chartEquiv hJ z)
      (dampingVelocity J j (c + chartEquiv hJ z)) =
        fderiv ℝ (chartWord (c.2.2, J⁻¹) (fun z ↦ F (c + chartEquiv hJ z)) w) z
          (chartVelocity (c.2.2, J⁻¹) j z)
    rw [h₁, (chartEquiv hJ).comp_right_fderiv, fderiv_comp_add_left]
    refine congrArg (fderiv ℝ (dampingAmbientWord J F w) (c + chartEquiv hJ z)) ?_
    change _ = chartEquiv hJ (chartVelocity (c.2.2, J⁻¹) j z)
    rw [chartEquiv_apply, chartEquiv_apply]
    rcases j with _ | i | i
    · exact Prod.ext rfl (Prod.ext rfl (smul_zero J⁻¹).symm)
    · exact Prod.ext rfl (Prod.ext rfl (smul_zero J⁻¹).symm)
    · refine Prod.ext rfl (Prod.ext rfl ?_)
      let y : Space := c.2.2 + J⁻¹ • z.2.2
      change J⁻¹ • (y i • EuclideanSpace.basisFun (Fin 3) ℝ (i + 1) -
        y (i + 1) • EuclideanSpace.basisFun (Fin 3) ℝ i) =
          J⁻¹ • ((1 : ℝ)⁻¹ • (y i • EuclideanSpace.basisFun (Fin 3) ℝ (i + 1) -
            y (i + 1) • EuclideanSpace.basisFun (Fin 3) ℝ i))
      rw [inv_one, one_smul]

/-- **The words of the section in the chart of the sphere of radius `J`.** For every order `k` there
is a constant `C`, which depends only on `k`, such that for all `J ≥ 1`, at every point with height
`κ`, time angles `θ` and unit direction `u`, and for every function `F` of class `C^k` at this
point: if the derivatives of order at most `k` of `(σ, ϑ, v) ↦ F (κ + σ, θ + ϑ, u + v / J)` at zero
are at most `B`, the words of `F` of length at most `k` at the point are at most `C B`. -/
theorem exists_raySeedJets_word_le (k : ℕ) : ∃ C ≥ (0 : ℝ), ∀ {J : ℝ}, 1 ≤ J →
    ∀ {F : Phys → ℝ} {κ : ℝ} {θ : Angles} {u : UnitSphere},
      ContDiffAt ℝ k F (κ, (θ, (u : Space))) → ∀ {B : ℝ}, 0 ≤ B →
      (∀ i ≤ k, ‖iteratedFDeriv ℝ i
        (fun z : Phys ↦ F (κ + z.1, (θ + z.2.1, (u : Space) + J⁻¹ • z.2.2))) 0‖ ≤ B) →
      ∀ w : List MixedLetter, w.length ≤ k →
        |dampingAmbientWord J F w (κ, (θ, (u : Space)))| ≤ C * B := by
  choose C hC h using fun w ↦ exists_chartWord_le w 0
  refine ⟨∑ w ∈ graphWordsThrough MixedLetter k, C w, Finset.sum_nonneg fun w _ ↦ hC w, ?_⟩
  intro J hJ F κ θ u hF B hB₀ hB w hw
  have hJ₀ : J ≠ 0 := (one_pos.trans_le hJ).ne'
  let c : Phys := (κ, (θ, (u : Space)))
  have hc : c + chartEquiv hJ₀ 0 = c := by rw [map_zero, add_zero]
  have hG : ContDiffAt ℝ k (fun z ↦ F (c + chartEquiv hJ₀ z)) 0 := by
    refine ContDiffAt.comp (g := F) (0 : Phys) ?_
      (contDiff_const.add (chartEquiv hJ₀).contDiff).contDiffAt
    rwa [hc]
  have h₁ := h w ((u : Space), J⁻¹)
    ⟨u.2, inv_nonneg.2 (zero_le_one.trans hJ), inv_le_one_of_one_le₀ hJ⟩
    hG (by simpa using hw) hB₀ fun i hi ↦ hB i (by omega)
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, ← word_chart hJ₀ F c w 0, hc] at h₁
  exact h₁.trans (mul_le_mul_of_nonneg_right (Finset.single_le_sum (f := C) (fun w _ ↦ hC w)
    (mem_graphWordsThrough.mpr hw)) hB₀)

/-- The projection of the position to its unit direction. -/
private def unitMap (z : Phys) : Phys := (z.1, (z.2.1, (sphereNormalize z.2.2 : Space)))

/-- The projection to the unit direction carries the letters to the letters. -/
private theorem unitMap_velocity {z : Phys} (hz : z.2.2 ≠ 0) (J : ℝ) (l : MixedLetter) :
    DifferentiableAt ℝ unitMap z ∧
      fderiv ℝ unitMap z (dampingVelocity J l z) = dampingVelocity J l (unitMap z) := by
  have h₁ : HasFDerivAt (fun z : Phys ↦ z.2.2) ((ContinuousLinearMap.snd ℝ Angles Space).comp
      (ContinuousLinearMap.snd ℝ ℝ (Angles × Space))) z :=
    ((ContinuousLinearMap.snd ℝ Angles Space).comp
      (ContinuousLinearMap.snd ℝ ℝ (Angles × Space))).hasFDerivAt
  have h₂ : HasFDerivAt (fun z : Phys ↦ z.2.1) ((ContinuousLinearMap.fst ℝ Angles Space).comp
      (ContinuousLinearMap.snd ℝ ℝ (Angles × Space))) z :=
    ((ContinuousLinearMap.fst ℝ Angles Space).comp
      (ContinuousLinearMap.snd ℝ ℝ (Angles × Space))).hasFDerivAt
  have h₃ := HasFDerivAt.comp (g := fun y : Space ↦ (sphereNormalize y : Space))
    (f := fun z : Phys ↦ z.2.2) z (hasFDerivAt_sphereNormalize hz) h₁
  have h₄ : HasFDerivAt unitMap _ z := (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).prodMk (h₂.prodMk h₃)
  have e₁ : (dampingVelocity J l z).1 = (dampingVelocity J l (unitMap z)).1 := by
    rcases l with _ | i | i <;> rfl
  have e₂ : (dampingVelocity J l z).2.1 = (dampingVelocity J l (unitMap z)).2.1 := by
    rcases l with _ | i | i <;> rfl
  refine ⟨h₄.differentiableAt,
    (DFunLike.congr_fun h₄.fderiv _).trans (Prod.ext e₁ (Prod.ext e₂ ?_))⟩
  have hn : (sphereNormalize z.2.2 : Space) = ‖z.2.2‖⁻¹ • z.2.2 := coe_sphereNormalize_of_ne_zero hz
  let v : Space := (dampingVelocity J l z).2.2
  -- The letters are orthogonal to the position.
  have h₅ : ⟪z.2.2, v⟫_ℝ = 0 := by
    rcases l with _ | i | i
    · exact inner_zero_right _
    · exact inner_zero_right _
    · have h (j : Fin 3) : ⟪z.2.2, EuclideanSpace.basisFun (Fin 3) ℝ j⟫_ℝ = z.2.2 j := by
        rw [real_inner_comm, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
        simp
      change ⟪z.2.2, J⁻¹ • (z.2.2 i • EuclideanSpace.basisFun (Fin 3) ℝ (i + 1) -
        z.2.2 (i + 1) • EuclideanSpace.basisFun (Fin 3) ℝ i)⟫_ℝ = 0
      rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, h,
        h, mul_comm (z.2.2 i), sub_self, mul_zero]
  have h₆ : ⟪(sphereNormalize z.2.2 : Space), v⟫_ℝ = 0 := by
    rw [hn, real_inner_smul_left, h₅, mul_zero]
  have h₇ : (dampingVelocity J l (unitMap z)).2.2 = ‖z.2.2‖⁻¹ • v := by
    rcases l with _ | i | i
    · exact (smul_zero _).symm
    · exact (smul_zero _).symm
    · change J⁻¹ • ((sphereNormalize z.2.2 : Space) i • EuclideanSpace.basisFun (Fin 3) ℝ (i + 1) -
        (sphereNormalize z.2.2 : Space) (i + 1) • EuclideanSpace.basisFun (Fin 3) ℝ i) =
          ‖z.2.2‖⁻¹ • (J⁻¹ • (z.2.2 i • EuclideanSpace.basisFun (Fin 3) ℝ (i + 1) -
            z.2.2 (i + 1) • EuclideanSpace.basisFun (Fin 3) ℝ i))
      rw [hn, PiLp.smul_apply, PiLp.smul_apply, smul_comm ‖z.2.2‖⁻¹ J⁻¹, smul_sub ‖z.2.2‖⁻¹,
        smul_smul, smul_smul, smul_eq_mul, smul_eq_mul]
  change ‖z.2.2‖⁻¹ •
    (v - ⟪(sphereNormalize z.2.2 : Space), v⟫_ℝ • (sphereNormalize z.2.2 : Space)) = _
  rw [h₆, zero_smul, sub_zero, h₇]

/-- **Words and the unit direction.** Let `F` be of class `C^n` at a point with unit direction.
There the words of length at most `n` of `F` are the words of the function which reads `F` at the
unit direction of the position. -/
theorem raySeedJets_word_unit {F : Phys → ℝ} {n : ℕ} {κ : ℝ} {θ : Angles} {u : UnitSphere}
    (hF : ContDiffAt ℝ n F (κ, (θ, (u : Space)))) (J : ℝ) {w : List MixedLetter}
    (hw : w.length ≤ n) :
    dampingAmbientWord J (fun z : Phys ↦ F (z.1, (z.2.1, (sphereNormalize z.2.2 : Space)))) w
      (κ, (θ, (u : Space))) = dampingAmbientWord J F w (κ, (θ, (u : Space))) := by
  let z₀ : Phys := (κ, (θ, (u : Space)))
  have hu : (u : Space) ≠ 0 := ne_zero_of_mem_unit_sphere u
  have hz₀ : unitMap z₀ = z₀ := by
    change (κ, (θ, (sphereNormalize (u : Space) : Space))) = z₀
    rw [sphereNormalize_coe]
  have hne : ∀ᶠ z : Phys in 𝓝 z₀, z.2.2 ≠ 0 := continuousAt_snd.snd.eventually_ne hu
  have ht : Tendsto unitMap (𝓝 z₀) (𝓝 z₀) := by
    have := (unitMap_velocity (z := z₀) hu J none).1.continuousAt.tendsto
    rwa [hz₀] at this
  have key : ∀ᶠ z in 𝓝 z₀, dampingAmbientWord J (F ∘ unitMap) w z =
      dampingAmbientWord J F w (unitMap z) := by
    induction w with
    | nil => exact Eventually.of_forall fun z ↦ rfl
    | cons l w ih =>
      have hw' : w.length + 1 ≤ n := by simpa only [List.length_cons] using hw
      filter_upwards [(ih (by omega)).eventually_nhds, ht.eventually (hF.eventually (by simp)), hne]
        with z hz hFz hz0
      obtain ⟨hd, hv⟩ := unitMap_velocity hz0 J l
      have hW : DifferentiableAt ℝ (dampingAmbientWord J F w) (unitMap z) :=
        (contDiffAt_outerExactWord hFz w (m := 1) hw').differentiableAt (by simp)
      have h₁ : dampingAmbientWord J (F ∘ unitMap) w =ᶠ[𝓝 z]
          dampingAmbientWord J F w ∘ unitMap := hz
      change fderiv ℝ (dampingAmbientWord J (F ∘ unitMap) w) z (dampingVelocity J l z) =
        fderiv ℝ (dampingAmbientWord J F w) (unitMap z) (dampingVelocity J l (unitMap z))
      rw [h₁.fderiv_eq, fderiv_comp z hW hd, ← hv]
      rfl
  have h := key.self_of_nhds
  rw [hz₀] at h
  exact h

end NLW
