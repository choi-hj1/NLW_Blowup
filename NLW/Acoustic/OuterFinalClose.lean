module

public import NLW.Acoustic.OuterFinalPassage
public import NLW.Acoustic.OuterExactReadout
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.OuterExactPullback
import all NLW.Acoustic.OuterExactHandover
import all NLW.Acoustic.OuterExactReadout
import all NLW.Acoustic.FiniteClock
import all NLW.Acoustic.FiniteFlowCharts
import all NLW.Acoustic.FiniteNonlinearTrace
import all NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.FinitePhysicalTensorSolution
import NLW.Acoustic.OuterExactPhaseSolution
import NLW.Acoustic.OuterDampingReadback
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The second jet of the exact phase relative to its comparison function

Section 6.2, (6.3). The solution array on the graphs contains the potential, the velocity and the
first derivatives of the difference of the exact phase and the comparison function. The first two
derivatives of this difference at fixed height follow from the array, its tangential words through
order two and its derivative in the evolution parameter.
-/

public section

open Filter Metric Set
open scoped ContDiff Matrix Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "E" => (ℝ × ℝ) × Space
local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "MixedLetter" => AcousticMixedLetter
local notation "Phys" => AcousticPhysicalSectionPoint

/-- The derivative along one tangential letter of a function on the lifted section which agrees near a point with a section over the
torus and the sphere. -/
private theorem letter_eq {J : ℝ} (hJ : J ≠ 0) {g : C(X, Vec)} {d : Letter → C(X, Vec)}
    (hd : ∀ j, HasDerivAt (fun r ↦ g.comp (finiteAcousticTangentialFlow J j r)) (d j) 0)
    {A : Phys → Vec} {t : ℝ} {θ : Angles} {y : UnitSphere} (hA : DifferentiableAt ℝ A (t, θ, (y : Space)))
    (heq : ∀ᶠ z : E in 𝓝 (θ, (y : Space)), ∀ hz : ‖z.2‖ = 1,
      A (t, z) = g (((z.1.1 : UnitAddCircle), (z.1.2 : UnitAddCircle)), ⟨z.2, mem_sphere_zero_iff_norm.mpr hz⟩)) (l : Letter) :
    fderiv ℝ A (t, θ, (y : Space)) (dampingVelocity J (some l) (t, θ, (y : Space))) =
      d l (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) := by
  rcases l with i | j
  · fin_cases i
    · have h := finiteAcousticClockDirections_eq_fderiv hJ (1, 0) hd hA heq 0
      rw [finiteAcousticClockDirections_zero, one_smul, zero_smul, add_zero] at h
      exact h.symm
    · have h := finiteAcousticClockDirections_eq_fderiv hJ (0, 1) hd hA heq 0
      rw [finiteAcousticClockDirections_zero, one_smul, zero_smul, zero_add] at h
      exact h.symm
  · have h := finiteAcousticClockDirections_eq_fderiv hJ (0, 0) hd hA heq j.succ
    rw [finiteAcousticClockDirections_succ] at h
    exact h.symm

variable {mode : FiniteGraphNormalization} {ε α L δ J : ℝ} {Ω : Angles} {height ref U : Phys → ℝ} {a b μ : ℝ} {k : ℕ}
  {G : List Letter → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)}

private theorem potentialScale_ne (hε : ε ≠ 0) : mode.potentialVariationScale ε ≠ 0 := by
  cases mode
  · exact pow_ne_zero _ hε
  · exact neg_ne_zero.mpr hε

private theorem velocityScale_ne (hε : ε ≠ 0) : mode.velocityVariationScale ε ≠ 0 := by
  cases mode
  · exact neg_ne_zero.mpr (pow_ne_zero _ hε)
  · exact one_ne_zero

private theorem scales_le (hε : 0 < ε) (hε₁ : ε ≤ 1) : |mode.potentialVariationScale ε| ≤ 1 ∧
    |mode.velocityVariationScale ε| ≤ 1 ∧ |mode.eta ε * (ε ^ 2)⁻¹| ≤ 1 := by
  have h (n : ℕ) : ε ^ n ≤ 1 := pow_le_one₀ hε.le hε₁
  cases mode
  · refine ⟨?_, ?_, ?_⟩
    · change |ε ^ 4| ≤ 1
      rw [abs_of_pos (pow_pos hε 4)]
      exact h 4
    · change |-ε ^ 2| ≤ 1
      rw [abs_neg, abs_of_pos (pow_pos hε 2)]
      exact h 2
    · change |ε ^ 5 * (ε ^ 2)⁻¹| ≤ 1
      have h₁ : ε ^ 5 * (ε ^ 2)⁻¹ = ε ^ 3 := by field_simp
      rw [h₁, abs_of_pos (pow_pos hε 3)]
      exact h 3
  · refine ⟨?_, ?_, ?_⟩
    · change |-ε| ≤ 1
      rwa [abs_neg, abs_of_pos hε]
    · change |(1 : ℝ)| ≤ 1
      rw [abs_one]
    · change |ε ^ 4 * (ε ^ 2)⁻¹| ≤ 1
      have h₁ : ε ^ 4 * (ε ^ 2)⁻¹ = ε ^ 2 := by field_simp
      rw [h₁, abs_of_pos (pow_pos hε 2)]
      exact h 2

/-- The difference on the graphs and its derivative in the height, in terms of the array. -/
private theorem read_array (hε : ε ≠ 0) (z : Phys) :
    (U (height z, z.2) - ref (height z, z.2) =
      mode.potentialVariationScale ε * outerExactState mode ε J Ω height U ref z 0) ∧
    fderiv ℝ (fun q ↦ U q - ref q) (height z, z.2) (1, 0) =
      mode.velocityVariationScale ε / 2 * (outerExactState mode ε J Ω height U ref z 1 -
        mode.eta ε * (ε ^ 2)⁻¹ * outerExactState mode ε J Ω height U ref z 2) := by
  have h₁ := potentialScale_ne (mode := mode) hε
  have h₂ := velocityScale_ne (mode := mode) hε
  constructor
  · change _ = _ * ((mode.potentialVariationScale ε)⁻¹ * (U - ref) (height z, z.2))
    rw [mul_inv_cancel_left₀ h₁]
    rfl
  · let q := acousticPhysicalSectionGradient J Ω (outerExactPotential mode ε height U ref) z 0
    change _ = mode.velocityVariationScale ε / 2 * (((mode.velocityVariationScale ε)⁻¹ *
      (2 * fderiv ℝ (fun q ↦ U q - ref q) (height z, z.2) (1, 0)) + mode.eta ε * q) - mode.eta ε * (ε ^ 2)⁻¹ * (ε ^ 2 * q))
    have h₃ : mode.eta ε * (ε ^ 2)⁻¹ * (ε ^ 2 * q) = mode.eta ε * q := by
      rw [mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero 2 hε)]
    rw [h₃, add_sub_cancel_right]
    field_simp

/-- **The second jet of the exact phase relative to its comparison.** Let `U` be the profile of an exact solution on the graphs `a ≤ t ≤ b`,
twice differentiable at the point over an interior point `(t, θ, y)`. Suppose the tangential words of the solution through order two
and its derivative in the evolution parameter are at most `γ` there, the rate of the height is at least `ρ` in absolute value, `0 < ρ ≤ 1`, and
the tangential words of the height of length one and two are at most `H ≥ 1`. Then the words of length one and two of
`U - ref`, in the height, the angles and the rotations divided by `J` at fixed height, are at most `5 H² γ / ρ`. -/
theorem OuterExactSolution.outerFinal_words_le (hS : OuterExactSolution mode ε α L δ J Ω height ref a b μ k G V)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hJ : J ≠ 0) (hk : 2 ≤ k) (hμ : 0 < μ) (hh : ContDiff ℝ ∞ height) (href : ContDiff ℝ ∞ ref)
    (hrate₀ : ∀ x, fderiv ℝ height x (1, (0, 0), 0) ≠ 0) (hU : OuterExactProfile mode ε height ref a b G U) {t : ℝ}
    (ht : t ∈ Ioo a b) (θ : Angles) (y : UnitSphere) (hU₂ : ContDiffAt ℝ 2 U (height (t, θ, (y : Space)), θ, (y : Space)))
    {ρ H γ : ℝ} (hρ : 0 < ρ) (hρ₁ : ρ ≤ 1) (hH : 1 ≤ H)
    (hG : ∀ v : List Letter, v.length ≤ 2 → ‖G v t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)‖ ≤ γ)
    (hV : ‖V t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)‖ ≤ γ)
    (hrate : ρ ≤ |fderiv ℝ height (t, θ, (y : Space)) (1, (0, 0), 0)|)
    (hF₁ : ∀ l, |dampingAmbientWord J height [some l] (t, (θ, (y : Space)))| ≤ H)
    (hF₂ : ∀ l m, |dampingAmbientWord J height [some l, some m] (t, (θ, (y : Space)))| ≤ H)
    (q : List MixedLetter) (hq₀ : 0 < q.length) (hq : q.length ≤ 2) :
    ‖dampingAmbientWord J (fun z ↦ U z - ref z) q (height (t, θ, (y : Space)), (θ, (y : Space)))‖ ≤ 5 * H ^ 2 * γ / ρ := by
  let x : Phys := (t, θ, (y : Space))
  let ξ : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
  let A : Phys → Vec := outerExactState mode ε J Ω height U ref
  let σ := mode.potentialVariationScale ε
  let τ := mode.velocityVariationScale ε
  let η := mode.eta ε * (ε ^ 2)⁻¹
  obtain ⟨hσ, hτ, hη⟩ := scales_le (mode := mode) hε hε₁
  have hγ : 0 ≤ γ := (norm_nonneg _).trans hV
  have href₂ : ContDiffAt ℝ 2 ref (height x, x.2) := (href.of_le (by simp)).contDiffAt
  have hA : ContDiffAt ℝ 1 A x := contDiffAt_outerExactState hh hU₂ href₂
  have hAd : DifferentiableAt ℝ A x := hA.differentiableAt (by simp)
  have hW : ContDiffAt ℝ 2 (fun z ↦ U z - ref z) (height x, x.2) := hU₂.sub href₂
  let P : Phys → Phys := fun z ↦ (height z, z.2)
  have hP : ContDiff ℝ ∞ P := hh.prodMk contDiff_snd
  have hUev : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ U (P z) :=
    hP.continuous.continuousAt.eventually ((hU₂.eventually (by simp)).mono fun z hz ↦ hz.differentiableAt (by simp))
  have hAev : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ A z := (hA.eventually (by simp)).mono fun z hz ↦ hz.differentiableAt (by simp)
  have htI := Ioo_subset_Icc_self ht
  -- The array is the solution on the sphere near the point.
  have hread : ∀ᶠ z : Phys in 𝓝 x, ∀ hz : ‖z.2.2‖ = 1, A z = G [] z.1
      (((z.2.1.1 : UnitAddCircle), (z.2.1.2 : UnitAddCircle)), ⟨z.2.2, mem_sphere_zero_iff_norm.mpr hz⟩) := by
    have h₁ : ∀ᶠ z : Phys in 𝓝 x, z.1 ∈ Ioo a b := continuous_fst.continuousAt.eventually (Ioo_mem_nhds ht.1 ht.2)
    filter_upwards [h₁, hUev] with z hz₁ hz₂ hz
    exact (hS.state_eq_array hε.ne' hJ (by omega) hμ hh href hU hz₁ z.2.1 ⟨z.2.2, mem_sphere_zero_iff_norm.mpr hz⟩
      (hrate₀ _) hz₂).symm
  have hread' : ∀ᶠ z : Phys in 𝓝 x, ∀ᶠ e : E in 𝓝 z.2, ∀ hz : ‖e.2‖ = 1, A (z.1, e) = G [] z.1
      (((e.1.1 : UnitAddCircle), (e.1.2 : UnitAddCircle)), ⟨e.2, mem_sphere_zero_iff_norm.mpr hz⟩) := by
    filter_upwards [hread.eventually_nhds] with z hz
    exact (Continuous.prodMk_right z.1).continuousAt.eventually hz
  -- The first derivatives of the array on the sphere near the point.
  have hletter (l : Letter) : ∀ᶠ z : Phys in 𝓝 x, ∀ hz : ‖z.2.2‖ = 1, fderiv ℝ A z (dampingVelocity J (some l) z) =
      G [l] z.1 (((z.2.1.1 : UnitAddCircle), (z.2.1.2 : UnitAddCircle)), ⟨z.2.2, mem_sphere_zero_iff_norm.mpr hz⟩) := by
    have h₁ : ∀ᶠ z : Phys in 𝓝 x, z.1 ∈ Ioo a b := continuous_fst.continuousAt.eventually (Ioo_mem_nhds ht.1 ht.2)
    filter_upwards [h₁, hAev, hread'] with z hz₁ hz₂ hz₃ hz
    exact letter_eq hJ (d := fun j ↦ G [j] z.1) (fun j ↦ by
      have h := hS.flow_deriv z.1 (Ioo_subset_Icc_self hz₁) [] (by simp only [List.length_nil]; omega) j 0
      rwa [finiteAcousticTangentialFlow_zero, ContinuousMap.comp_id] at h)
      (y := ⟨z.2.2, mem_sphere_zero_iff_norm.mpr hz⟩) hz₂ hz₃ l
  have hyn : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
  have hAl (l : Letter) : fderiv ℝ A x (dampingVelocity J (some l) x) = G [l] t ξ := (hletter l).self_of_nhds hyn
  have hAt : fderiv ℝ A x (1, 0) = V t ξ := by
    refine (section_time_eq_fderiv (ht.1.trans ht.2) htI (hS.time_deriv t htI) hAd ?_).symm
    have h₁ : ∀ᶠ s in 𝓝 t, ∀ hz : ‖(y : Space)‖ = 1, A (s, θ, (y : Space)) = G [] s
        (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), ⟨(y : Space), mem_sphere_zero_iff_norm.mpr hz⟩) :=
      (Continuous.prodMk_left (θ, (y : Space))).continuousAt.eventually hread
    exact (h₁.filter_mono nhdsWithin_le_nhds).mono fun s hs ↦ hs hyn
  -- Components of the array as functions.
  have hcomp (i : Fin 6) (z : Phys) (hz : DifferentiableAt ℝ A z) (v : Phys) :
      fderiv ℝ (fun z ↦ A z i) z v = fderiv ℝ A z v i := by
    have h : HasFDerivAt (fun z ↦ A z i) ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) i).comp (fderiv ℝ A z)) z :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) i).hasFDerivAt.comp z hz.hasFDerivAt
    rw [h.fderiv]
    rfl
  have hci (i : Fin 6) (z : Phys) (hz : DifferentiableAt ℝ A z) : DifferentiableAt ℝ (fun z ↦ A z i) z :=
    differentiableAt_pi.mp hz i
  let f : Phys → ℝ := fun z ↦ U (height z, z.2) - ref (height z, z.2)
  let g : Phys → ℝ := fun z ↦ fderiv ℝ (fun q ↦ U q - ref q) (height z, z.2) (1, 0)
  have hf : f = fun z ↦ σ * A z 0 := funext fun z ↦ (read_array (J := J) (Ω := Ω) hε.ne' z).1
  have hg : g = fun z ↦ τ / 2 * (A z 1 - η * A z 2) := funext fun z ↦ (read_array (J := J) (Ω := Ω) hε.ne' z).2
  have hfd (z : Phys) (hz : DifferentiableAt ℝ A z) (v : Phys) : fderiv ℝ f z v = σ * fderiv ℝ A z v 0 := by
    rw [hf, fderiv_const_mul (hci 0 z hz)]
    change σ * fderiv ℝ (fun z ↦ A z 0) z v = _
    rw [hcomp 0 z hz]
  have hgd (v : Phys) : fderiv ℝ g x v = τ / 2 * (fderiv ℝ A x v 1 - η * fderiv ℝ A x v 2) := by
    rw [hg, fderiv_const_mul ((hci 1 x hAd).fun_sub ((hci 2 x hAd).const_mul η)), fderiv_fun_sub (hci 1 x hAd)
      ((hci 2 x hAd).const_mul η), fderiv_const_mul (hci 2 x hAd)]
    change τ / 2 * (fderiv ℝ (fun z ↦ A z 1) x v - η * fderiv ℝ (fun z ↦ A z 2) x v) = _
    rw [hcomp 1 x hAd, hcomp 2 x hAd]
  -- The bounds.
  have hvec {v : Vec} (hv : ‖v‖ ≤ γ) (i : Fin 6) : |v i| ≤ γ := (norm_le_pi_norm v i).trans hv
  have hpair {v : Vec} (hv : ‖v‖ ≤ γ) : |τ / 2 * (v 1 - η * v 2)| ≤ γ := by
    have h₁ : |η * v 2| ≤ γ := by
      rw [abs_mul]
      exact (mul_le_mul hη (hvec hv 2) (abs_nonneg _) zero_le_one).trans_eq (one_mul γ)
    have h₂ : |v 1 - η * v 2| ≤ 2 * γ := (abs_sub _ _).trans (by linarith only [hvec hv 1, h₁])
    have h₃ : |τ / 2| ≤ 1 / 2 := by
      rw [abs_div, abs_two]
      linarith only [hτ]
    rw [abs_mul]
    exact (mul_le_mul h₃ h₂ (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have hone {v : Vec} (hv : ‖v‖ ≤ γ) : |σ * v 0| ≤ γ := by
    rw [abs_mul]
    exact (mul_le_mul hσ (hvec hv 0) (abs_nonneg _) zero_le_one).trans_eq (one_mul γ)
  have hA₀ : A x = G [] t ξ := hread.self_of_nhds hyn
  -- The second tangential words of the potential.
  have hsecond (l m : Letter) : dampingAmbientWord J f [some l, some m] x = σ * G [l, m] t ξ 0 := by
    let fm : Phys → ℝ := dampingAmbientWord J f [some m]
    have hfC : ContDiffAt ℝ 2 f x := hW.comp x (hP.of_le (by simp)).contDiffAt
    have hfm : DifferentiableAt ℝ fm x := by
      have h : ContDiffAt ℝ 1 (fun z ↦ fderiv ℝ f z (dampingVelocity J (some m) z)) x :=
        (hfC.fderiv_right (m := 1) (by norm_num)).clm_apply (contDiff_dampingVelocity J (some m)).contDiffAt
      exact h.differentiableAt (by simp)
    let Q : Vec →L[ℝ] Vec := ContinuousLinearMap.pi fun _ ↦ σ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 6 ↦ ℝ) 0
    let Q' : C(X, Vec) →L[ℝ] C(X, Vec) := Q.compLeftContinuous ℝ X
    have hA' : DifferentiableAt ℝ (fun z ↦ (fun _ : Fin 6 ↦ fm z)) x := differentiableAt_pi.mpr fun _ ↦ hfm
    have hev : ∀ᶠ e : E in 𝓝 (θ, (y : Space)), ∀ hz : ‖e.2‖ = 1, (fun _ : Fin 6 ↦ fm (t, e)) = Q' (G [m] t)
        (((e.1.1 : UnitAddCircle), (e.1.2 : UnitAddCircle)), ⟨e.2, mem_sphere_zero_iff_norm.mpr hz⟩) := by
      have h₁ : ∀ᶠ z : Phys in 𝓝 x, ∀ hz : ‖z.2.2‖ = 1, (fun _ : Fin 6 ↦ fm z) = Q' (G [m] z.1)
          (((z.2.1.1 : UnitAddCircle), (z.2.1.2 : UnitAddCircle)), ⟨z.2.2, mem_sphere_zero_iff_norm.mpr hz⟩) := by
        filter_upwards [hletter m, hAev] with z hz hzA hz₁
        funext i
        change fderiv ℝ f z (dampingVelocity J (some m) z) = σ * _
        rw [hfd z hzA, hz hz₁]
        rfl
      exact (Continuous.prodMk_right t).continuousAt.eventually h₁
    have h₂ := letter_eq hJ (g := Q' (G [m] t)) (d := fun j ↦ Q' (G [j, m] t)) (fun j ↦ by
      have h₃ := hS.flow_deriv t htI [m] (by simp only [List.length_singleton]; omega) j 0
      have h₄ := Q'.hasFDerivAt.comp_hasDerivAt 0 h₃
      have h₅ : (G (j :: [m]) t).comp (finiteAcousticTangentialFlow J j 0) = G [j, m] t := by
        rw [finiteAcousticTangentialFlow_zero, ContinuousMap.comp_id]
      rw [h₅] at h₄
      exact h₄) hA' hev l
    have h₆ := congrFun h₂ 0
    have h₇ : HasFDerivAt (fun z ↦ (fun _ : Fin 6 ↦ fm z)) (ContinuousLinearMap.pi fun _ : Fin 6 ↦ fderiv ℝ fm x) x :=
      hasFDerivAt_pi.mpr fun _ ↦ hfm.hasFDerivAt
    rw [h₇.fderiv] at h₆
    exact h₆
  -- Conclusion.
  have hmain := outerFinal_words_of_graph (W := fun z ↦ U z - ref z) (J := J) hh hW hρ hρ₁ hH hγ hrate hF₁ hF₂
    (fun l ↦ by
      change |fderiv ℝ f x (dampingVelocity J (some l) x)| ≤ γ
      rw [hfd x hAd, hAl l]
      exact hone (hG [l] (by simp)))
    (fun l m ↦ by
      change |dampingAmbientWord J f [some l, some m] x| ≤ γ
      rw [hsecond l m]
      exact hone (hG [l, m] le_rfl))
    (by
      change |g x| ≤ γ
      rw [hg]
      change |τ / 2 * (A x 1 - η * A x 2)| ≤ γ
      rw [hA₀]
      exact hpair (hG [] (Nat.zero_le _)))
    (fun j ↦ by
      change |fderiv ℝ g x (dampingVelocity J j x)| ≤ γ
      rw [hgd]
      rcases j with _ | l
      · change |τ / 2 * (fderiv ℝ A x (1, 0) 1 - η * fderiv ℝ A x (1, 0) 2)| ≤ γ
        rw [hAt]
        exact hpair hV
      · rw [hAl l]
        exact hpair (hG [l] (by simp)))
    q hq₀ hq
  rw [Real.norm_eq_abs]
  exact hmain

end NLW
