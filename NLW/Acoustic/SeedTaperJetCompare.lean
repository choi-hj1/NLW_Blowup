module

public import NLW.Angular.InwardExteriorResidual
public import NLW.Angular.InwardGraphJetBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The scaled residual of one graph and the model residual of another graph

Section 3.1, (3.5) and (3.6), and Section 3.5. The library estimate for the difference of the two
residuals is stated at one point, for two potentials in the physical coordinates `(κ, J y, θ)`. The
errors are `α` and the difference of the first two derivatives, with a polynomial loss.
-/

public section

noncomputable section

open Set
open scoped ContDiff

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Chart" => ℝ × ℝ × Space

/-- The graph of a potential in the physical coordinates `(κ, J y, θ)` along the
clock with rates `Ω / ε`. -/
@[expose] def seedTaperClock (Ω : Angles) (ε J : ℝ) (V : InwardSpherePoint → ℝ) : Chart → ℝ :=
  inwardPhaseGraph Ω ε fun q ↦ V (q.2.1, J • q.2.2, q.1)

/-- The point of the physical coordinates on the clock. -/
@[expose] def seedTaperClockPoint (Ω : Angles) (ε J t κ : ℝ) (y : UnitSphere) : InwardSpherePoint :=
  (κ, J • (y : Space), (t / ε) • Ω)

private def clockMap (Ω : Angles) (ε J : ℝ) : Chart →L[ℝ] InwardSpherePoint :=
  (inwardPhysicalPhaseMap Ω ε).comp (inwardAngularDirection J⁻¹)

private theorem clock_eq (Ω : Angles) (ε J : ℝ) (V : InwardSpherePoint → ℝ) :
    seedTaperClock Ω ε J V = V ∘ clockMap Ω ε J :=
  inwardPhaseGraph_eq_physical_dilation Ω ε J V

private theorem clockMap_apply {J : ℝ} (Ω : Angles) (ε t κ : ℝ) (y : UnitSphere) :
    clockMap Ω ε J (t, κ, (y : Space)) = seedTaperClockPoint Ω ε J t κ y := by
  change inwardPhysicalPhaseMap Ω ε (t, κ, J⁻¹⁻¹ • (y : Space)) = _
  rw [inwardPhysicalPhaseMap_apply, inv_inv]
  rfl

private theorem clockMap_direction {J : ℝ} (hJ : J ≠ 0) (Ω : Angles) (ε : ℝ) (z : Chart) :
    clockMap Ω ε J (inwardAngularDirection J z) = inwardPhysicalPhaseMap Ω ε z := by
  change inwardPhysicalPhaseMap Ω ε (z.1, z.2.1, J⁻¹⁻¹ • (J⁻¹ • z.2.2)) = _
  rw [inv_inv, smul_inv_smul₀ hJ]

private theorem norm_phaseMap_le {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (Ω : Angles) (z : Chart) :
    ‖inwardPhysicalPhaseMap Ω ε z‖ ≤ (1 + ‖Ω‖) * ε⁻¹ * ‖z‖ := by
  have h1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 hε₁
  have h2 : 1 ≤ (1 + ‖Ω‖) * ε⁻¹ :=
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (norm_nonneg Ω)) h1
  rw [inwardPhysicalPhaseMap_apply, norm_prod_le_iff, norm_prod_le_iff]
  refine ⟨((norm_fst_le z.2).trans (norm_snd_le z)).trans (le_mul_of_one_le_left (norm_nonneg z) h2),
    ((norm_snd_le z.2).trans (norm_snd_le z)).trans (le_mul_of_one_le_left (norm_nonneg z) h2), ?_⟩
  rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hε, div_eq_mul_inv]
  have h3 : |z.1| ≤ ‖z‖ := norm_fst_le z
  have h4 : ‖Ω‖ ≤ 1 + ‖Ω‖ := le_add_of_nonneg_left zero_le_one
  calc |z.1| * ε⁻¹ * ‖Ω‖ ≤ ‖z‖ * ε⁻¹ * (1 + ‖Ω‖) := by gcongr
    _ = _ := by ring

section Differentials

variable {Ω : Angles} {ε J : ℝ} {W : InwardSpherePoint → ℝ}

private theorem fderiv_comp_clock (hW : ContDiff ℝ ∞ W) (p : Chart) :
    fderiv ℝ (W ∘ clockMap Ω ε J) p =
      (fderiv ℝ W (clockMap Ω ε J p)).comp (clockMap Ω ε J) := by
  rw [fderiv_comp p (hW.differentiable (by simp) _) (clockMap Ω ε J).differentiableAt,
    ContinuousLinearMap.fderiv]

private theorem fderiv_fderiv_comp_clock (hW : ContDiff ℝ ∞ W) (p u v : Chart) :
    fderiv ℝ (fderiv ℝ (W ∘ clockMap Ω ε J)) p u v =
      fderiv ℝ (fderiv ℝ W) (clockMap Ω ε J p) (clockMap Ω ε J u) (clockMap Ω ε J v) := by
  let T := clockMap Ω ε J
  have h1 : fderiv ℝ (W ∘ T) = fun p ↦ (fderiv ℝ W (T p)).comp T :=
    funext fun p ↦ fderiv_comp_clock hW p
  have h2 : DifferentiableAt ℝ (fderiv ℝ W) (T p) :=
    (hW.fderiv_right (m := ∞) (by simp)).differentiable (by simp) _
  have h3 : HasFDerivAt (fun p ↦ fderiv ℝ W (T p)) ((fderiv ℝ (fderiv ℝ W) (T p)).comp T) p :=
    h2.hasFDerivAt.comp p T.hasFDerivAt
  have h4 := (h3.clm_comp (hasFDerivAt_const T p)).fderiv
  change fderiv ℝ (fderiv ℝ (W ∘ T)) p u v = _
  rw [h1, h4]
  change (fderiv ℝ W (T p)) ((0 : Chart →L[ℝ] Chart →L[ℝ] InwardSpherePoint) u v) + _ = _
  rw [_root_.zero_apply, _root_.zero_apply, map_zero, zero_add]
  rfl

private theorem norm_differential_le (hε : 0 < ε) (hε₁ : ε ≤ 1) (hJ : J ≠ 0)
    (hW : ContDiff ℝ ∞ W) (p : Chart) :
    ‖inwardPhysicalDifferential J (W ∘ clockMap Ω ε J) p‖ ≤
      (1 + ‖Ω‖) * ε⁻¹ * ‖fderiv ℝ W (clockMap Ω ε J p)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun z ↦ ?_
  change ‖fderiv ℝ (W ∘ clockMap Ω ε J) p (inwardAngularDirection J z)‖ ≤ _
  rw [fderiv_comp_clock hW, ContinuousLinearMap.comp_apply, clockMap_direction hJ]
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  refine (mul_le_mul_of_nonneg_left (norm_phaseMap_le hε hε₁ Ω z) (norm_nonneg _)).trans_eq ?_
  ring

private theorem norm_second_differential_le (hε : 0 < ε) (hε₁ : ε ≤ 1) (hJ : J ≠ 0)
    (hW : ContDiff ℝ ∞ W) (p : Chart) :
    ‖inwardPhysicalSecondDifferential J (W ∘ clockMap Ω ε J) p‖ ≤
      ((1 + ‖Ω‖) * ε⁻¹) ^ 2 * ‖fderiv ℝ (fderiv ℝ W) (clockMap Ω ε J p)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound₂ _ (by positivity) fun u v ↦ ?_
  change ‖fderiv ℝ (fderiv ℝ (W ∘ clockMap Ω ε J)) p (inwardAngularDirection J u)
    (inwardAngularDirection J v)‖ ≤ _
  rw [fderiv_fderiv_comp_clock hW, clockMap_direction hJ, clockMap_direction hJ]
  refine (ContinuousLinearMap.le_opNorm₂ _ _ _).trans ?_
  have hu := norm_phaseMap_le hε hε₁ Ω u
  have hv := norm_phaseMap_le hε hε₁ Ω v
  calc _ ≤ ‖fderiv ℝ (fderiv ℝ W) (clockMap Ω ε J p)‖ * ((1 + ‖Ω‖) * ε⁻¹ * ‖u‖) *
        ((1 + ‖Ω‖) * ε⁻¹ * ‖v‖) := by gcongr
    _ = _ := by ring

/-- The null velocity on the clock is the radial derivative at the physical point. -/
theorem phaseGraphRadial_seedTaperClock (hW : ContDiff ℝ ∞ W) (t κ : ℝ) (y : UnitSphere) :
    phaseGraphRadial (seedTaperClock Ω ε J W) (t, κ, (y : Space)) =
      2 * fderiv ℝ W (seedTaperClockPoint Ω ε J t κ y) (1, 0) := by
  rw [phaseGraphRadial, clock_eq, fderiv_comp_clock hW, clockMap_apply]
  refine congrArg (fun z ↦ 2 * fderiv ℝ W _ z) ?_
  change inwardPhysicalPhaseMap Ω ε (0, 1, J⁻¹⁻¹ • (0 : Space)) = _
  rw [inwardPhysicalPhaseMap_apply, smul_zero, zero_div, zero_smul]
  rfl

end Differentials

/-- Sections 3.1 and 3.5: the difference of the scaled residual of one potential and of the model
residual of another potential at a point. The bound `B` controls the clock rate, the parameters, the
first two derivatives of both potentials and the reciprocals of their velocities; `w` controls the
difference of the derivatives. -/
theorem exists_seedTaper_scaled_sub_model_le : ∃ (C : ℝ) (b : ℕ), 1 ≤ C ∧
    ∀ {α L ε J B w t κ : ℝ} {Ω : Angles} {V₁ V₂ : InwardSpherePoint → ℝ} {y : UnitSphere},
      J = nullSphereRadius (α * L) → 1 ≤ J → 0 < ε → ε ≤ 1 → ContDiff ℝ ∞ V₁ → ContDiff ℝ ∞ V₂ →
      (1 + ‖Ω‖) * ε⁻¹ ≤ B → |κ| ≤ B → |L| ≤ B → |α| ≤ (C * B ^ b)⁻¹ → 0 < w →
      ‖fderiv ℝ V₁ (seedTaperClockPoint Ω ε J t κ y)‖ ≤ B →
      ‖fderiv ℝ (fderiv ℝ V₁) (seedTaperClockPoint Ω ε J t κ y)‖ ≤ B →
      ‖fderiv ℝ V₂ (seedTaperClockPoint Ω ε J t κ y)‖ ≤ B →
      ‖fderiv ℝ (fderiv ℝ V₂) (seedTaperClockPoint Ω ε J t κ y)‖ ≤ B →
      ‖fderiv ℝ (V₁ - V₂) (seedTaperClockPoint Ω ε J t κ y)‖ ≤ w →
      ‖fderiv ℝ (fderiv ℝ (V₁ - V₂)) (seedTaperClockPoint Ω ε J t κ y)‖ ≤ w →
      B⁻¹ ≤ 2 * fderiv ℝ V₁ (seedTaperClockPoint Ω ε J t κ y) (1, 0) →
      B⁻¹ ≤ 2 * fderiv ℝ V₂ (seedTaperClockPoint Ω ε J t κ y) (1, 0) →
      |scaledAcousticGraphRhs α L 0 (seedTaperClock Ω ε J V₁) t κ y -
        acousticModelGraphRhs J L 0 (seedTaperClock Ω ε J V₂) t κ y| ≤ C * B ^ b * (|α| + w) := by
  obtain ⟨C, b, hC, h⟩ := exists_norm_iteratedFDerivWithin_inward_physical_sub_slow_le 0
  refine ⟨256 * C * 2 ^ (b + 1), 36 + 9 * b + 5, ?_, ?_⟩
  · have h1 : (1 : ℝ) ≤ 2 ^ (b + 1) := one_le_pow₀ (by norm_num)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (by norm_num) hC) h1
  intro α L ε J B w t κ Ω V₁ V₂ y hJα hJ hε hε₁ hV₁ hV₂ hX hκ hL hα hw d₁ d₁' d₂ d₂' d₃ d₃' r₁ r₂
  have hX₁ : 1 ≤ (1 + ‖Ω‖) * ε⁻¹ := one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_right (norm_nonneg Ω)) ((one_le_inv₀ hε).2 hε₁)
  have hB : 1 ≤ B := hX₁.trans hX
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hJ₀ : J ≠ 0 := (zero_lt_one.trans_le hJ).ne'
  obtain ⟨e, he⟩ : ∃ e : OrthonormalBasis (Fin 3) ℝ Space, e 0 = (y : Space) :=
    exists_acoustic_orthonormalBasis_radial y
  let p : Chart := (t, κ, (y : Space))
  have hp : clockMap Ω ε J p = seedTaperClockPoint Ω ε J t κ y := clockMap_apply Ω ε t κ y
  have hsm {V : InwardSpherePoint → ℝ} (hV : ContDiff ℝ ∞ V) :
      ContDiff ℝ ∞ (seedTaperClock Ω ε J V) := by
    rw [clock_eq]
    exact hV.comp (clockMap Ω ε J).contDiff
  have hy : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  have hJi : |J⁻¹| ≤ B := by
    rw [abs_of_pos (inv_pos.2 (zero_lt_one.trans_le hJ))]
    exact (inv_le_one_of_one_le₀ hJ).trans hB
  have hsq : ((1 + ‖Ω‖) * ε⁻¹) ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (zero_le_one.trans hX₁) hX 2
  have zeroth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {v : ℝ}
      (hf : ‖f 0‖ ≤ v) : ∀ i ≤ 0, ‖iteratedFDerivWithin ℝ i f univ 0‖ ≤ v := by
    intro i hi
    obtain rfl := Nat.le_zero.1 hi
    rwa [norm_iteratedFDerivWithin_zero]
  -- The parameters of the difference of two potentials.
  have key {V V' : InwardSpherePoint → ℝ} (hV : ContDiff ℝ ∞ V) (hV' : ContDiff ℝ ∞ V') {v : ℝ}
      (hv : 0 < v) (h₁ : ‖fderiv ℝ (V - V') (seedTaperClockPoint Ω ε J t κ y)‖ ≤ v)
      (h₂ : ‖fderiv ℝ (fderiv ℝ (V - V')) (seedTaperClockPoint Ω ε J t κ y)‖ ≤ v) :
      ‖(inwardAcousticParameters J L 0 (seedTaperClock Ω ε J V) (fun _ : ℝ ↦ t) (fun _ ↦ κ)
          (fun _ ↦ y) (fun _ ↦ e) 0).1 -
        (inwardAcousticParameters J L 0 (seedTaperClock Ω ε J V') (fun _ : ℝ ↦ t) (fun _ ↦ κ)
          (fun _ ↦ y) (fun _ ↦ e) 0).1‖ ≤ 2 * B ^ 5 * v := by
    have hd : seedTaperClock Ω ε J V - seedTaperClock Ω ε J V' = (V - V') ∘ clockMap Ω ε J := by
      rw [clock_eq, clock_eq]
      rfl
    have h3 : ‖inwardPhysicalDifferential J (seedTaperClock Ω ε J V - seedTaperClock Ω ε J V') p‖ ≤
        B ^ 2 * v := by
      rw [hd]
      refine (norm_differential_le hε hε₁ hJ₀ (hV.sub hV') p).trans ?_
      rw [hp]
      exact mul_le_mul (hX.trans (le_self_pow₀ hB two_ne_zero)) h₁ (norm_nonneg _) (by positivity)
    have h4 : ‖inwardPhysicalSecondDifferential J
        (seedTaperClock Ω ε J V - seedTaperClock Ω ε J V') p‖ ≤ B ^ 2 * v := by
      rw [hd]
      refine (norm_second_differential_le hε hε₁ hJ₀ (hV.sub hV') p).trans ?_
      rw [hp]
      exact mul_le_mul hsq h₂ (by positivity) (by positivity)
    have h5 := norm_iteratedFDerivWithin_inwardAcousticParameters_sub_le (n := 0) (s := univ)
      (x := (0 : ℝ)) (J := J) (L := L) (δ := 0) (B := B) (w := B ^ 2 * v)
      (t := fun _ ↦ t) (κ := fun _ ↦ κ) (y := fun _ ↦ y) (e := fun _ ↦ e)
      uniqueDiffOn_univ (mem_univ _) (hsm hV) (hsm hV') contDiffOn_const contDiffOn_const
      contDiffOn_const (fun _ ↦ contDiffOn_const) hB (by positivity) hJi (zeroth h3) (zeroth h4)
      (zeroth hκ) (zeroth (hy.trans_le hB)) (fun j ↦ zeroth ((e.norm_eq_one j).trans_le hB))
    rw [norm_iteratedFDerivWithin_zero] at h5
    refine h5.trans_eq ?_
    ring
  -- The parameters of one potential.
  have size {V : InwardSpherePoint → ℝ} (hV : ContDiff ℝ ∞ V)
      (h₁ : ‖fderiv ℝ V (seedTaperClockPoint Ω ε J t κ y)‖ ≤ B)
      (h₂ : ‖fderiv ℝ (fderiv ℝ V) (seedTaperClockPoint Ω ε J t κ y)‖ ≤ B) :
      ‖inwardAcousticParameters J L 0 (seedTaperClock Ω ε J V) (fun _ : ℝ ↦ t) (fun _ ↦ κ)
          (fun _ ↦ y) (fun _ ↦ e) 0‖ ≤ 2 * B ^ 9 := by
    have hB₃ : B ≤ B ^ 3 := le_self_pow₀ hB (by norm_num)
    have h3 : ‖inwardPhysicalDifferential J (seedTaperClock Ω ε J V) p‖ ≤ B ^ 3 := by
      rw [clock_eq]
      refine (norm_differential_le hε hε₁ hJ₀ hV p).trans ?_
      rw [hp]
      refine (mul_le_mul (hX.trans (le_self_pow₀ hB two_ne_zero)) h₁ (norm_nonneg _)
        (by positivity)).trans_eq ?_
      ring
    have h4 : ‖inwardPhysicalSecondDifferential J (seedTaperClock Ω ε J V) p‖ ≤ B ^ 3 := by
      rw [clock_eq]
      refine (norm_second_differential_le hε hε₁ hJ₀ hV p).trans ?_
      rw [hp]
      refine (mul_le_mul hsq h₂ (by positivity) (by positivity)).trans_eq ?_
      ring
    have h5 := norm_iteratedFDerivWithin_inwardAcousticParameters_le (n := 0) (s := univ)
      (x := (0 : ℝ)) (J := J) (L := L) (δ := 0) (B := B ^ 3)
      (a := fun _ ↦ t) (κ := fun _ ↦ κ) (ang := fun _ ↦ y) (e := fun _ ↦ e)
      uniqueDiffOn_univ (mem_univ _) (hsm hV) contDiffOn_const contDiffOn_const
      contDiffOn_const (fun _ ↦ contDiffOn_const) (hB.trans hB₃) (hJi.trans hB₃) (hL.trans hB₃)
      (abs_zero.trans_le (by positivity)) (zeroth h3) (zeroth h4) (zeroth (hκ.trans hB₃))
      (zeroth (hy.trans_le (hB.trans hB₃)))
      (fun j ↦ zeroth ((e.norm_eq_one j).trans_le (hB.trans hB₃)))
    rw [norm_iteratedFDerivWithin_zero] at h5
    refine h5.trans_eq ?_
    ring
  have hB₉ : B ≤ 2 * B ^ 9 := (le_self_pow₀ hB (by norm_num)).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num))
  have hinv : (2 * B ^ 9)⁻¹ ≤ B⁻¹ := inv_anti₀ hB₀ hB₉
  have hα₁ : |α| ≤ (16 * (2 * B ^ 9) ^ 4)⁻¹ := by
    refine hα.trans (inv_anti₀ (by positivity) ?_)
    have h1 : (1 : ℝ) ≤ C * 2 ^ (b + 1) := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by norm_num))
    have h2 : B ^ 36 ≤ B ^ (36 + 9 * b + 5) := pow_le_pow_right₀ hB (by omega)
    calc 16 * (2 * B ^ 9) ^ 4 = 256 * 1 * B ^ 36 := by ring
      _ ≤ 256 * (C * 2 ^ (b + 1)) * B ^ (36 + 9 * b + 5) := by gcongr
      _ = _ := by ring
  have s₁ := size hV₁ d₁ d₁'
  have s₂ := size hV₂ d₂ d₂'
  have hαB : |α| ≤ 2 * B ^ 9 := by
    refine hα₁.trans ((inv_le_one_of_one_le₀ ?_).trans (hB.trans hB₉))
    exact one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (hB.trans hB₉))
  have h1 := h (s := univ) (x := (0 : ℝ)) (α := α) (L := L) (δ := 0) (B := 2 * B ^ 9)
    (w := 2 * B ^ 5 * w) (F := seedTaperClock Ω ε J V₁) (H := seedTaperClock Ω ε J V₂)
    (t := fun _ ↦ t) (κ := fun _ ↦ κ) (y := fun _ ↦ y) (e := fun _ ↦ e)
    uniqueDiffOn_univ (mem_univ _) (fun _ _ ↦ he)
    (fun _ _ ↦ ((hsm hV₁).of_le (by simp)).contDiffAt)
    (fun _ _ ↦ ((hsm hV₂).of_le (by simp)).contDiffAt) contDiffOn_const contDiffOn_const
    (hB.trans hB₉) (by positivity) hα₁
    (fun z _ ↦ by
      rw [← hJα]
      have h2 := norm_prod_le_iff.1 s₁
      have h3 := norm_prod_le_iff.1 h2.2
      have h4 := norm_prod_le_iff.1 h3.2
      exact norm_prod_le_iff.2 ⟨h2.1, norm_prod_le_iff.2 ⟨h3.1, norm_prod_le_iff.2
        ⟨h4.1, norm_prod_le_iff.2 ⟨h4.2, hαB⟩⟩⟩⟩)
    (fun _ _ ↦ by
      rw [phaseGraphRadial_seedTaperClock hV₁]
      exact hinv.trans r₁)
    (fun _ _ ↦ by
      rw [phaseGraphRadial_seedTaperClock hV₂]
      exact hinv.trans r₂)
    (by rw [← hJα]; exact zeroth s₁) (by rw [← hJα]; exact zeroth s₂)
    (by rw [← hJα]; exact zeroth (key hV₁ hV₂ hw d₃ d₃'))
  rw [norm_iteratedFDerivWithin_zero, Real.norm_eq_abs, ← hJα] at h1
  refine h1.trans ?_
  have h2 : |α| + 2 * B ^ 5 * w ≤ 2 * B ^ 5 * (|α| + w) := by
    have h3 : 1 ≤ 2 * B ^ 5 := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hB)
    have h4 := le_mul_of_one_le_left (abs_nonneg α) h3
    linarith only [h4, mul_add (2 * B ^ 5) |α| w]
  have h3 : B ^ (9 * b + 5) ≤ B ^ (36 + 9 * b + 5) := pow_le_pow_right₀ hB (by omega)
  calc C * (2 * B ^ 9) ^ b * (|α| + 2 * B ^ 5 * w)
      ≤ C * (2 * B ^ 9) ^ b * (2 * B ^ 5 * (|α| + w)) := by gcongr
    _ = 1 * C * 2 ^ (b + 1) * B ^ (9 * b + 5) * (|α| + w) := by ring
    _ ≤ 256 * C * 2 ^ (b + 1) * B ^ (36 + 9 * b + 5) * (|α| + w) := by
        gcongr
        norm_num

end NLW
