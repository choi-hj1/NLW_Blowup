module

public import NLW.Radial.WaveActualCoefficientJet
public import NLW.Radial.JoinedHighOrderCloseWords
public import NLW.Angular.InwardSpherePatch
public import NLW.Acoustic.SeedTrialOpSphere

import all NLW.Acoustic.SeedTrialOpSphere
import all NLW.Radial.JoinedHighOrderCloseModel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The scaled derivatives on the sphere in local coordinates

(5.7). The fields `∂ₓ`, `∂_Θ` and the rotations divided by the radius `R` are tangent to the sphere.
A function of the outer variables which agrees on the sphere with a function of `(x, R y, 2 π Θ)`
has, for `R ≥ 1`, derivatives along these fields which are bounded by a constant times the bound of
the derivatives of the second function.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Outer" => ℝ × (ℝ × ℝ) × Space
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Letters" => Fin 2 ⊕ Fin 3

/-- The variables `(x, R y, 2 π Θ)`. The angles of the inward waves have period `2 π`. -/
@[expose] noncomputable def waveActualScale (R : ℝ) (z : Outer) : InwardSpherePoint :=
  (z.1, R • z.2.2, (2 * Real.pi) • z.2.1)

/-- The variables `(x, R y, 2 π Θ)` as a linear map. -/
@[expose] noncomputable def waveActualScaleCLM (R : ℝ) : Outer →L[ℝ] InwardSpherePoint :=
  (ContinuousLinearMap.fst ℝ ℝ _).prod
    ((R • (ContinuousLinearMap.snd ℝ (ℝ × ℝ) Space).comp (ContinuousLinearMap.snd ℝ ℝ _)).prod
      ((2 * Real.pi) • (ContinuousLinearMap.fst ℝ (ℝ × ℝ) Space).comp
        (ContinuousLinearMap.snd ℝ ℝ _)))

theorem waveActualScaleCLM_apply (R : ℝ) (z : Outer) :
    waveActualScaleCLM R z = waveActualScale R z := rfl

theorem hasFDerivAt_waveActualScale (R : ℝ) (z : Outer) :
    HasFDerivAt (waveActualScale R) (waveActualScaleCLM R) z := (waveActualScaleCLM R).hasFDerivAt

theorem continuous_waveActualScale (R : ℝ) : Continuous (waveActualScale R) :=
  (waveActualScaleCLM R).continuous

/-- Functions which agree on the sphere have the same derivatives in the tangent directions. -/
private theorem fderiv_eq_of_sphere {f h : Outer → ℝ} {z u : Outer} (hz : ‖z.2.2‖ = 1)
    (hu : inner ℝ z.2.2 u.2.2 = 0) (hf : DifferentiableAt ℝ f z) (hh : DifferentiableAt ℝ h z)
    (he : ∀ᶠ w in 𝓝 z, ‖w.2.2‖ = 1 → f w = h w) : fderiv ℝ f z u = fderiv ℝ h z u := by
  let c : ℝ → Outer := fun t => (z.1 + t • u.1, z.2.1 + t • u.2.1, circle z.2.2 u.2.2 t)
  have h₁ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] (a b : G) :
      HasDerivAt (fun t : ℝ => a + t • b) b 0 := by
    have h := ((hasDerivAt_id' (0 : ℝ)).smul_const b).const_add a
    refine h.congr_deriv ?_
    rw [one_smul]
  have hc : HasDerivAt c u 0 := (h₁ z.1 u.1).prodMk ((h₁ z.2.1 u.2.1).prodMk (hasDerivAt_circle _ _))
  have h₀ : c 0 = z := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · change z.1 + (0 : ℝ) • u.1 = z.1
      rw [zero_smul, add_zero]
    · change z.2.1 + (0 : ℝ) • u.2.1 = z.2.1
      rw [zero_smul, add_zero]
    · change circle z.2.2 u.2.2 0 = z.2.2
      simp [circle]
  have hd {f : Outer → ℝ} (hf : DifferentiableAt ℝ f z) :
      HasDerivAt (fun t => f (c t)) (fderiv ℝ f z u) 0 := by
    have hf' : HasFDerivAt f (fderiv ℝ f z) (c 0) := by
      rw [h₀]
      exact hf.hasFDerivAt
    exact hf'.comp_hasDerivAt 0 hc
  have hcont : Tendsto c (𝓝 0) (𝓝 z) := by
    have h := hc.continuousAt.tendsto
    rwa [h₀] at h
  refine (hd hf).unique ((hd hh).congr_of_eventuallyEq ?_)
  filter_upwards [hcont.eventually he] with t ht
  exact ht (norm_circle hz hu t)

/-- One derivative along a tangent affine field. -/
private theorem step {R B : ℝ} {n : ℕ} {f : Smooth} {g : InwardSpherePoint → ℝ} {z : Outer}
    (hg : WaveActualJet (n + 1) g (waveActualScale R z) B)
    (he : ∀ᶠ w in 𝓝 z, ‖w.2.2‖ = 1 → (f : Outer → ℝ) w = g (waveActualScale R w))
    {v₀ : Outer} {L₀ : Outer →L[ℝ] Outer} {v : InwardSpherePoint}
    {L : InwardSpherePoint →L[ℝ] InwardSpherePoint}
    (ht : ∀ w : Outer, inner ℝ w.2.2 (v₀ + L₀ w).2.2 = 0)
    (hs : ∀ w : Outer, waveActualScale R (v₀ + L₀ w) = v + L (waveActualScale R w))
    (hv : ‖v + L (waveActualScale R z)‖ ≤ 8) (hL : ‖L‖ ≤ 8) :
    ∃ g' : InwardSpherePoint → ℝ, WaveActualJet n g' (waveActualScale R z) ((2 : ℝ) ^ n * (B * 8)) ∧
      ∀ᶠ w in 𝓝 z, ‖w.2.2‖ = 1 →
        (joinedAffineDerivation v₀ L₀ f : Outer → ℝ) w = g' (waveActualScale R w) := by
  refine ⟨_, hg.affine (by norm_num) hv hL, ?_⟩
  filter_upwards [he.eventually_nhds,
    (continuous_waveActualScale R).continuousAt.eventually hg.1] with w hw hgw hw₁
  have hd := (hgw.differentiableAt (by simp)).hasFDerivAt.comp w (hasFDerivAt_waveActualScale R w)
  rw [joinedAffineDerivation_apply, fderiv_eq_of_sphere hw₁ (ht w)
    ((joinedSmoothAlgebra_contDiff f).differentiable (by simp) w) hd.differentiableAt hw, hd.fderiv]
  change fderiv ℝ g (waveActualScale R w) (waveActualScale R (v₀ + L₀ w)) = _
  rw [hs]

private theorem norm_rotation_le (i : Fin 3) (y : Space) : ‖joinedRotation i y‖ ≤ 2 * ‖y‖ := by
  have h : joinedRotation i y = y i • EuclideanSpace.basisFun (Fin 3) ℝ (i + 1) -
      y (i + 1) • EuclideanSpace.basisFun (Fin 3) ℝ i := by
    simp [joinedRotation]
  have h₁ (j k : Fin 3) : ‖y j • EuclideanSpace.basisFun (Fin 3) ℝ k‖ ≤ ‖y‖ := by
    rw [norm_smul, (EuclideanSpace.basisFun (Fin 3) ℝ).norm_eq_one, mul_one]
    exact PiLp.norm_apply_le y j
  rw [h]
  exact (norm_sub_le _ _).trans ((add_le_add (h₁ _ _) (h₁ _ _)).trans_eq (by ring))

/-- The rotation divided by the radius, on the scaled variables. -/
private noncomputable def scaledRotation (R : ℝ) (i : Fin 3) :
    InwardSpherePoint →L[ℝ] InwardSpherePoint :=
  ContinuousLinearMap.prod 0 ((R⁻¹ • (joinedRotation i).comp
    ((ContinuousLinearMap.fst ℝ Space (ℝ × ℝ)).comp (ContinuousLinearMap.snd ℝ ℝ _))).prod 0)

private theorem scaledRotation_apply (R : ℝ) (i : Fin 3) (w : InwardSpherePoint) :
    scaledRotation R i w = (0, R⁻¹ • joinedRotation i w.2.1, 0) := rfl

private theorem norm_scaledRotation_le {R : ℝ} (hR : 1 ≤ R) (i : Fin 3) :
    ‖scaledRotation R i‖ ≤ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w => ?_
  have h₁ : ‖R⁻¹ • joinedRotation i w.2.1‖ ≤ 2 * ‖w‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (zero_le_one.trans hR))]
    refine (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hR)).trans ?_
    exact (norm_rotation_le i _).trans (mul_le_mul_of_nonneg_left
      ((norm_fst_le w.2).trans (norm_snd_le w)) (by norm_num))
  rw [scaledRotation_apply]
  simp only [Prod.norm_def, norm_zero]
  exact max_le (by positivity) (max_le h₁ (by positivity))

private theorem norm_scaledRotation_apply_le {R : ℝ} (hR : 1 ≤ R) (i : Fin 3) {z : Outer}
    (hz : ‖z.2.2‖ = 1) : ‖scaledRotation R i (waveActualScale R z)‖ ≤ 2 := by
  have hR₀ : R ≠ 0 := (zero_lt_one.trans_le hR).ne'
  have h₁ : ‖R⁻¹ • joinedRotation i (R • z.2.2)‖ ≤ 2 := by
    rw [map_smul, inv_smul_smul₀ hR₀]
    exact (norm_rotation_le i _).trans_eq (by rw [hz, mul_one])
  rw [scaledRotation_apply]
  simp only [Prod.norm_def, norm_zero]
  exact max_le (by norm_num) (max_le h₁ (by norm_num))

private theorem step_radial {R B : ℝ} {n : ℕ} {f : Smooth} {g : InwardSpherePoint → ℝ}
    {z : Outer} (hg : WaveActualJet (n + 1) g (waveActualScale R z) B)
    (he : ∀ᶠ w in 𝓝 z, ‖w.2.2‖ = 1 → (f : Outer → ℝ) w = g (waveActualScale R w)) :
    ∃ g' : InwardSpherePoint → ℝ, WaveActualJet n g' (waveActualScale R z) ((2 : ℝ) ^ n * (B * 8)) ∧
      ∀ᶠ w in 𝓝 z, ‖w.2.2‖ = 1 →
        (joinedSmoothRadial f : Outer → ℝ) w = g' (waveActualScale R w) := by
  have h₀ (w : InwardSpherePoint) :
      ((1, 0, 0) : InwardSpherePoint) + (0 : InwardSpherePoint →L[ℝ] InwardSpherePoint) w =
        (1, 0, 0) := add_zero _
  refine step (v₀ := (1, 0, 0)) (L₀ := 0) (v := (1, 0, 0)) (L := 0) hg he (fun w => ?_)
    (fun w => ?_) ?_ (by rw [norm_zero]; norm_num)
  · change inner ℝ w.2.2 (0 + 0 : Space) = 0
    rw [add_zero, inner_zero_right]
  · rw [h₀]
    change ((1 + 0, R • (0 + 0 : Space), (2 * Real.pi) • (0 + 0 : ℝ × ℝ)) : InwardSpherePoint) = _
    simp only [add_zero, smul_zero]
  · rw [h₀]
    simp only [Prod.norm_def, norm_zero, norm_one]
    norm_num

private theorem step_letter {R B : ℝ} (hR : 1 ≤ R) {n : ℕ} {f : Smooth}
    {g : InwardSpherePoint → ℝ} {z : Outer} (hz : ‖z.2.2‖ = 1)
    (hg : WaveActualJet (n + 1) g (waveActualScale R z) B)
    (he : ∀ᶠ w in 𝓝 z, ‖w.2.2‖ = 1 → (f : Outer → ℝ) w = g (waveActualScale R w)) (j : Letters) :
    ∃ g' : InwardSpherePoint → ℝ, WaveActualJet n g' (waveActualScale R z) ((2 : ℝ) ^ n * (B * 8)) ∧
      ∀ᶠ w in 𝓝 z, ‖w.2.2‖ = 1 →
        (joinedSmoothLetter R j f : Outer → ℝ) w = g' (waveActualScale R w) := by
  cases j with
  | inl i =>
    change ∃ g' : InwardSpherePoint → ℝ, _ ∧ ∀ᶠ w in 𝓝 z, ‖w.2.2‖ = 1 → (joinedAffineDerivation
      ((0, (if i = 0 then (1, 0) else (0, 1)), 0) : Outer) 0 f : Outer → ℝ) w = _
    have hb : ‖((if i = 0 then (1, 0) else (0, 1)) : ℝ × ℝ)‖ ≤ 1 := by
      split <;> simp [Prod.norm_def]
    generalize ((if i = 0 then (1, 0) else (0, 1)) : ℝ × ℝ) = b at hb ⊢
    have h₀ (w : InwardSpherePoint) : ((0, 0, (2 * Real.pi) • b) : InwardSpherePoint) +
        (0 : InwardSpherePoint →L[ℝ] InwardSpherePoint) w = (0, 0, (2 * Real.pi) • b) := add_zero _
    refine step (v₀ := (0, b, 0)) (L₀ := 0) (v := (0, 0, (2 * Real.pi) • b)) (L := 0) hg he
      (fun w => ?_) (fun w => ?_) ?_ (by rw [norm_zero]; norm_num)
    · change inner ℝ w.2.2 (0 + 0 : Space) = 0
      rw [add_zero, inner_zero_right]
    · rw [h₀]
      change ((0 + 0, R • (0 + 0 : Space), (2 * Real.pi) • (b + 0)) : InwardSpherePoint) = _
      simp only [add_zero, smul_zero]
    · rw [h₀]
      have h₁ : ‖(2 * Real.pi) • b‖ ≤ 8 := by
        rw [norm_smul, Real.norm_of_nonneg Real.two_pi_pos.le]
        refine (mul_le_of_le_one_right Real.two_pi_pos.le hb).trans ?_
        linarith only [Real.pi_le_four]
      simp only [Prod.norm_def, norm_zero] at h₁ ⊢
      exact max_le (by norm_num) (max_le (by norm_num) h₁)
  | inr i =>
    change ∃ g' : InwardSpherePoint → ℝ, _ ∧ ∀ᶠ w in 𝓝 z, ‖w.2.2‖ = 1 →
      (joinedAffineDerivation (0 : Outer) (joinedOuterRotation R i) f : Outer → ℝ) w = _
    have hR₀ : R ≠ 0 := (zero_lt_one.trans_le hR).ne'
    refine step (v₀ := 0) (L₀ := joinedOuterRotation R i) (v := 0) (L := scaledRotation R i) hg
      he (fun w => ?_) (fun w => ?_) ?_ ((norm_scaledRotation_le hR i).trans (by norm_num))
    · rw [zero_add, joinedOuterRotation_apply, inner_smul_right, seedTrialOp_inner_rotation,
        mul_zero]
    · rw [zero_add, zero_add, joinedOuterRotation_apply, scaledRotation_apply]
      change ((0, R • (R⁻¹ • joinedRotation i w.2.2), (2 * Real.pi) • (0 : ℝ × ℝ)) :
        InwardSpherePoint) = (0, R⁻¹ • joinedRotation i (R • w.2.2), 0)
      rw [map_smul, smul_inv_smul₀ hR₀, inv_smul_smul₀ hR₀, smul_zero]
    · rw [zero_add]
      exact (norm_scaledRotation_apply_le hR i hz).trans (by norm_num)

private noncomputable def cost (n : ℕ) : ℝ := (2 : ℝ) ^ n * 8

private theorem cost_mono {n m : ℕ} (h : n ≤ m) {B : ℝ} (hB : 0 ≤ B) :
    (2 : ℝ) ^ n * (B * 8) ≤ cost m * B := by
  rw [cost, mul_assoc, mul_comm (8 : ℝ)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) (by positivity)

/-- (5.7): the derivatives of order at most `n` along `∂ₓ`, `∂_Θ` and the rotations divided by `R ≥
1`, at a point of the unit sphere, of a function which agrees on the sphere with a function `g` of
`(x, R y, 2 π Θ)`, are bounded by the derivatives of `g` of order at most `n`. The constant depends
only on `n`. -/
theorem exists_abs_word_le_of_waveActualJet (n : ℕ) : ∃ C ≥ (0 : ℝ), ∀ {R : ℝ}, 1 ≤ R →
    ∀ (a : List Letters) (i : ℕ), a.length + i ≤ n → ∀ (f : Smooth) {z : Outer}, ‖z.2.2‖ = 1 →
      ∀ {g : InwardSpherePoint → ℝ} {B : ℝ}, WaveActualJet n g (waveActualScale R z) B →
      (∀ᶠ w in 𝓝 z, ‖w.2.2‖ = 1 → (f : Outer → ℝ) w = g (waveActualScale R w)) →
      |(derivationPower joinedSmoothRadial i (derivationWord (joinedSmoothLetter R) a f) :
        Outer → ℝ) z| ≤ C * B := by
  have hc : 1 ≤ cost n := by
    have h := one_le_pow₀ (M₀ := ℝ) (n := n) one_le_two
    rw [cost]
    linarith only [h]
  have hc₀ := zero_le_one.trans hc
  refine ⟨cost n ^ n, pow_nonneg hc₀ n, ?_⟩
  intro R hR a i hai f z hz g B hg he
  have hB := hg.nonneg
  have h₁ (a : List Letters) (ha : a.length ≤ n) : ∃ g' : InwardSpherePoint → ℝ,
      WaveActualJet (n - a.length) g' (waveActualScale R z) (cost n ^ a.length * B) ∧
        ∀ᶠ w in 𝓝 z, ‖w.2.2‖ = 1 →
          (derivationWord (joinedSmoothLetter R) a f : Outer → ℝ) w = g' (waveActualScale R w) := by
    induction a with
    | nil => exact ⟨g, by simpa using hg, he⟩
    | cons j a ih =>
      rw [List.length_cons] at ha
      obtain ⟨g', hg', he'⟩ := ih (Nat.le_of_succ_le ha)
      rw [show n - a.length = n - (a.length + 1) + 1 by omega] at hg'
      obtain ⟨g'', hg'', he''⟩ := step_letter hR hz hg' he' j
      refine ⟨g'', (hg''.mono ?_).of_le (by simp), he''⟩
      refine (cost_mono (Nat.sub_le n _) hg'.nonneg).trans_eq ?_
      rw [List.length_cons, pow_succ']
      ring
  obtain ⟨g₀, hg₀, he₀⟩ := h₁ a (by omega)
  have h₂ (i : ℕ) (hi : a.length + i ≤ n) : ∃ g' : InwardSpherePoint → ℝ,
      WaveActualJet (n - (a.length + i)) g' (waveActualScale R z)
        (cost n ^ (a.length + i) * B) ∧ ∀ᶠ w in 𝓝 z, ‖w.2.2‖ = 1 →
          (derivationPower joinedSmoothRadial i (derivationWord (joinedSmoothLetter R) a f) :
            Outer → ℝ) w = g' (waveActualScale R w) := by
    induction i with
    | zero => exact ⟨g₀, hg₀, he₀⟩
    | succ i ih =>
      obtain ⟨g', hg', he'⟩ := ih (by omega)
      rw [show n - (a.length + i) = n - (a.length + (i + 1)) + 1 by omega] at hg'
      obtain ⟨g'', hg'', he''⟩ := step_radial hg' he'
      refine ⟨g'', hg''.mono ?_, he''⟩
      refine (cost_mono (Nat.sub_le n _) hg'.nonneg).trans_eq ?_
      rw [← add_assoc, pow_succ']
      ring
  obtain ⟨g', hg', he'⟩ := h₂ i hai
  rw [he'.self_of_nhds hz]
  exact hg'.abs_le.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hc hai) hB)

/-- The derivative `∂ₓ` of a function which agrees on the sphere with a function of
`(x, R y, 2 π Θ)`. -/
theorem joinedSmoothRadial_eq_of_waveActualScale {R : ℝ} {f : Smooth} {z : Outer}
    (hz : ‖z.2.2‖ = 1) {g : InwardSpherePoint → ℝ}
    (hg : DifferentiableAt ℝ g (waveActualScale R z))
    (he : ∀ᶠ w in 𝓝 z, ‖w.2.2‖ = 1 → (f : Outer → ℝ) w = g (waveActualScale R w)) :
    (joinedSmoothRadial f : Outer → ℝ) z = fderiv ℝ g (waveActualScale R z) (1, 0, 0) := by
  have hd := hg.hasFDerivAt.comp z (hasFDerivAt_waveActualScale R z)
  have h₁ : ((1, 0, 0) : Outer) + (0 : Outer →L[ℝ] Outer) z = (1, 0, 0) := add_zero _
  change (joinedAffineDerivation (1, 0, 0) 0 f : Outer → ℝ) z = _
  rw [joinedAffineDerivation_apply, h₁, fderiv_eq_of_sphere hz (inner_zero_right _)
    ((joinedSmoothAlgebra_contDiff f).differentiable (by simp) z) hd.differentiableAt he, hd.fderiv]
  change fderiv ℝ g (waveActualScale R z) (1, R • (0 : Space), (2 * Real.pi) • (0 : ℝ × ℝ)) = _
  rw [smul_zero, smul_zero]

end NLW
