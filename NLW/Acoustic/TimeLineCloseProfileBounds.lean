module

public import NLW.Acoustic.GraphJoinDampingFamily
public import NLW.Acoustic.ConditionalFiniteTimeBlowup

/-! # Reference-profile bounds for the acoustic time-line inverse

Theorem 3(ii). The coefficient bounds which are needed for this theorem use a reference profile with
bounded first and second derivatives, slope `1 + ∂ₜψ` bounded below, and acoustic mass square
bounded below, uniformly on the open cylinder `univ ×ˢ ball 0 r`.

For the undamped reference profile `ψ z = base 0 (z.1 • rate, z.2)` of
`GraphJoinFourInputs.exists_finite_time_blowup_of_four_inputs` these bounds
follow from the first input alone: the `C⁴⁸` limit of the base family at
`r = conditionalBlowupRadius R` and Group (A) (`GraphJoinBaseInputs`) at one
small positive damping. The periodicity of `base δ` in both angles bounds its
derivatives on the cylinder, the strict graph margin `ε` bounds the acoustic
mass square below, and the slope bound `1 / 2` bounds `1 + ∂ₜψ` below. The
`C²` closeness of `base 0` and `base δ` (first and second derivatives) transfers all bounds, with losses
controlled by `ε / 2` and `1 / 4`.

The acoustic mass square of the scale-free acoustic velocity is computed in
closed form: `((1 - ⟪∇ψ, y⟫)² - |∇ψ|²) / (1 + ∂ₜψ)²`.
-/

public section

noncomputable section

open Set Function
open scoped InnerProductSpace

namespace NLW

local notation "ST" => ℝ × Space
local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space

section Periodic

/-- A continuous function on `Angles × Space`, periodic in both angles, is
bounded over every closed ball in space. -/
theorem exists_bound_of_periodic_slow {F : Type*} [NormedAddCommGroup F] {g : Slow → F}
    (hg : Continuous g) {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (h₁ : Periodic g (((L₁, 0) : Angles), (0 : Space)))
    (h₂ : Periodic g (((0, L₂) : Angles), (0 : Space))) (ρ : ℝ) :
    ∃ M, 0 ≤ M ∧ ∀ x : Slow, ‖x.2‖ ≤ ρ → ‖g x‖ ≤ M := by
  let K : Set Slow := (Icc 0 L₁ ×ˢ Icc 0 L₂) ×ˢ Metric.closedBall 0 ρ
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _)
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun ⟨⟨a, b⟩, y⟩ hy ↦ ?_⟩
  have hp₁ : Periodic (fun a' ↦ g ((a', b), y)) L₁ := fun a' ↦ by
    simpa using h₁ ((a', b), y)
  obtain ⟨a', ha', hga⟩ := hp₁.exists_mem_Ico₀ hL₁ a
  have hp₂ : Periodic (fun b' ↦ g ((a', b'), y)) L₂ := fun b' ↦ by
    simpa using h₂ ((a', b'), y)
  obtain ⟨b', hb', hgb⟩ := hp₂.exists_mem_Ico₀ hL₂ b
  have hg' : g ((a, b), y) = g ((a', b'), y) := hga.trans hgb
  rw [hg']
  exact (hM _ ⟨⟨Ico_subset_Icc_self ha', Ico_subset_Icc_self hb'⟩,
    by simpa using hy⟩).trans (le_max_left _ _)

/-- Iterated derivatives of a periodic function are periodic. -/
theorem periodic_iteratedFDeriv_of_periodic {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {c : E}
    (h : Periodic f c) (n : ℕ) : Periodic (iteratedFDeriv ℝ n f) c := fun x ↦ by
  rw [← iteratedFDeriv_comp_add_right]
  congr 1
  funext z
  exact h z

/-- The slow-orbit restriction `z ↦ (z.1 • rate, z.2)` as a continuous linear map. -/
@[expose] def timeLineSlowOrbitCLM (rate : Angles) : ST →L[ℝ] Slow :=
  ((ContinuousLinearMap.fst ℝ ℝ Space).smulRight rate).prod (ContinuousLinearMap.snd ℝ ℝ Space)

@[simp]
theorem timeLineSlowOrbitCLM_apply (rate : Angles) (z : ST) :
    timeLineSlowOrbitCLM rate z = (z.1 • rate, z.2) := rfl

/-- The derivatives of order at most `48` of the slow-orbit restriction of a
`C⁴⁸` function periodic in both angles are bounded over every cylinder. -/
theorem exists_bound_iteratedFDeriv_slowOrbit {f : Slow → ℝ} (hf : ContDiff ℝ (48 : ℕ) f)
    {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (h₁ : Periodic f (((L₁, 0) : Angles), (0 : Space)))
    (h₂ : Periodic f (((0, L₂) : Angles), (0 : Space))) (rate : Angles) (ρ : ℝ)
    {j : ℕ} (hj : j ≤ 48) :
    ∃ M, 0 ≤ M ∧ ∀ z : ST, ‖z.2‖ ≤ ρ →
      ‖iteratedFDeriv ℝ j (fun z : ST ↦ f (z.1 • rate, z.2)) z‖ ≤ M := by
  have hj' : (j : WithTop ℕ∞) ≤ ((48 : ℕ) : WithTop ℕ∞) := by exact_mod_cast hj
  obtain ⟨M, hM0, hM⟩ := exists_bound_of_periodic_slow (hf.continuous_iteratedFDeriv hj')
    hL₁ hL₂ (periodic_iteratedFDeriv_of_periodic h₁ j) (periodic_iteratedFDeriv_of_periodic h₂ j) ρ
  let L := timeLineSlowOrbitCLM rate
  refine ⟨M * ‖L‖ ^ j, by positivity, fun z hz ↦ ?_⟩
  have hcomp : (fun z : ST ↦ f (z.1 • rate, z.2)) = f ∘ L := rfl
  rw [hcomp, L.iteratedFDeriv_comp_right hf z hj']
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_mul_of_nonneg_right (hM (L z) hz) (by positivity)

end Periodic

section Mass

/-- Closed form of the scale-free acoustic mass square: with `p = ∇ₜ,ₓψ`, the
wave trace of the square of the time component of the scale-free acoustic
velocity is `((1 - ⟪∇ₓψ, y⟫)² - |∇ₓψ|²) / (1 + ∂ₜψ)²`. -/
theorem graphWaveTrace_unitVelocity_sq (y : Space) (p : Fin 4 → ℝ) :
    graphWaveTrace (fun v : ST ↦
        ((v.1 - ∑ i, boxCoordinates (0, v.2 + v.1 • y) i * p i) / (1 + p 0)) ^ 2) =
      ((1 - ∑ j : Fin 3, y j * p j.succ) ^ 2 - ∑ j : Fin 3, p j.succ ^ 2) / (1 + p 0) ^ 2 := by
  generalize 1 + p 0 = d
  simp [graphWaveTrace, Fin.sum_univ_succ, div_pow]
  ring

end Mass

section BaseZero

/-- The fixed directions `(1, 0)` and `(0, w)` have norms `1` and `‖w‖`. -/
private theorem abs_fderiv_apply_time_le {f : ST → ℝ} (z : ST) :
    |fderiv ℝ f z (1, 0)| ≤ ‖fderiv ℝ f z‖ := by
  refine ((fderiv ℝ f z).le_opNorm _).trans_eq ?_
  simp

private theorem abs_fderiv_apply_space_le {f : ST → ℝ} (z : ST) (w : Space) :
    |fderiv ℝ f z (0, w)| ≤ ‖fderiv ℝ f z‖ * ‖w‖ := by
  refine ((fderiv ℝ f z).le_opNorm _).trans_eq ?_
  simp

/-- The spatial gradient of `x ↦ f (t, x)` read through the full derivative. -/
private theorem inner_gradient_slice {f : ST → ℝ} (hf : Differentiable ℝ f) (t : ℝ)
    (y w : Space) : ⟪gradient (fun x ↦ f (t, x)) y, w⟫_ℝ = fderiv ℝ f (t, y) (0, w) := by
  have h : HasFDerivAt (fun x ↦ f (t, x))
      ((fderiv ℝ f (t, y)).comp (ContinuousLinearMap.inr ℝ ℝ Space)) y :=
    (hf (t, y)).hasFDerivAt.comp y (hasFDerivAt_prodMk_right t y)
  rw [gradient, h.fderiv, InnerProductSpace.toDual_symm_apply]
  rfl

/-- Theorem 3(ii), reference profile. For the undamped profile `ψ z = base 0 (z.1 • rate, z.2)` the
`C⁴⁸` limit of the base family and Group (A) at small positive damping give, on the open cylinder of
radius `conditionalBlowupRadius R`, uniform bounds on the first and second derivatives of `ψ`, the
slope bound `1 / 4 ≤ |1 + ∂ₜψ|`, and a positive lower bound on the closed-form acoustic mass square.
-/
theorem exists_baseZero_timeLine_profile_bounds {p : ℕ} {rate : Angles} {L₁ L₂ R ε : ℝ}
    {base : ℝ → Slow → ℝ} (hR : 1 < R)
    (hlim : GraphJoinBaseFamilyC48Limit rate (conditionalBlowupRadius R) base)
    (hbase : ∃ δ₁ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₁, GraphJoinBaseInputs p rate L₁ L₂ δ R ε (base δ)) :
    ∃ P₁ P₂ m₂ : ℝ, 0 < m₂ ∧
      ContDiff ℝ (48 : ℕ) (fun z : ST ↦ base 0 (z.1 • rate, z.2)) ∧
      ∀ z ∈ (univ : Set ℝ) ×ˢ Metric.ball (0 : Space) (conditionalBlowupRadius R),
        let ψ : ST → ℝ := fun z ↦ base 0 (z.1 • rate, z.2)
        let q : Fin 4 → ℝ := fun i ↦ fderiv ℝ ψ z (spacetimeBasisDirection i)
        ‖fderiv ℝ ψ z‖ ≤ P₁ ∧ ‖iteratedFDeriv ℝ 2 ψ z‖ ≤ P₂ ∧
          1 / 4 ≤ |1 + q 0| ∧
          m₂ ≤ ((1 - ∑ j : Fin 3, z.2 j * q j.succ) ^ 2 - ∑ j : Fin 3, q j.succ ^ 2) /
            (1 + q 0) ^ 2 := by
  obtain ⟨δ₁, hδ₁, hin⟩ := hbase
  obtain ⟨hb0, hconv⟩ := hlim
  have hε : 0 < ε := (hin δ₁ ⟨hδ₁, le_rfl⟩).2.2.2.2.1
  have hR0 : 0 < R := zero_lt_one.trans hR
  set τ : ℝ := min (1 / 4) (ε / (2 * (R + 1))) with hτdef
  have hτ : 0 < τ := lt_min (by norm_num) (by positivity)
  have hτ₁ : τ ≤ 1 / 4 := min_le_left _ _
  have hτ₂ : τ * (R + 1) ≤ ε / 2 := by
    have h := min_le_right (1 / 4 : ℝ) (ε / (2 * (R + 1)))
    rw [← hτdef] at h
    calc τ * (R + 1) ≤ ε / (2 * (R + 1)) * (R + 1) :=
          mul_le_mul_of_nonneg_right h (by linarith)
      _ = ε / 2 := by field_simp
  obtain ⟨δ₀, hδ₀, hcl⟩ := hconv τ hτ
  set δ : ℝ := min δ₁ δ₀
  have hδpos : 0 < δ := lt_min hδ₁ hδ₀
  obtain ⟨hbδ, hclose⟩ := hcl δ ⟨hδpos, min_le_right _ _⟩
  obtain ⟨hL₁, hL₂, -, -, -, -, hper, hgeom, -⟩ := hin δ ⟨hδpos, min_le_left _ _⟩
  have h₁ : Periodic (base δ) (((L₁, 0) : Angles), (0 : Space)) := hper _ (by simp)
  have h₂ : Periodic (base δ) (((0, L₂) : Angles), (0 : Space)) := hper _ (by simp)
  set ψ : ST → ℝ := fun z ↦ base 0 (z.1 • rate, z.2) with hψdef
  set ψδ : ST → ℝ := fun z ↦ base δ (z.1 • rate, z.2) with hψδdef
  have hψ : ContDiff ℝ (48 : ℕ) ψ := contDiff_graphJoinBaseFamily_reference hb0
  have hψδ : ContDiff ℝ (48 : ℕ) ψδ := contDiff_graphJoinBaseFamily_reference hbδ
  obtain ⟨M₁, hM₁0, hM₁⟩ := exists_bound_iteratedFDeriv_slowOrbit hbδ hL₁ hL₂ h₁ h₂ rate
    (conditionalBlowupRadius R) (j := 1) (by norm_num)
  obtain ⟨M₂, -, hM₂⟩ := exists_bound_iteratedFDeriv_slowOrbit hbδ hL₁ hL₂ h₁ h₂ rate
    (conditionalBlowupRadius R) (j := 2) (by norm_num)
  set P₁ : ℝ := M₁ + τ
  have hP₁ : 0 ≤ P₁ := by positivity
  refine ⟨P₁, M₂ + τ, (ε / 2) ^ 2 / (1 + P₁) ^ 2, by positivity, hψ, ?_⟩
  intro z hz
  have hΩ : IsOpen ((univ : Set ℝ) ×ˢ Metric.ball (0 : Space) (conditionalBlowupRadius R)) :=
    isOpen_univ.prod Metric.isOpen_ball
  have hy : ‖z.2‖ < conditionalBlowupRadius R := by simpa using hz.2
  have hyR : ‖z.2‖ < R := hy.trans (conditionalBlowupRadius_lt hR)
  -- closeness of the iterated derivatives of `d = ψδ - ψ`
  have hd : ∀ j ≤ (48 : ℕ), ‖iteratedFDeriv ℝ j (ψδ - ψ) z‖ ≤ τ := fun j hj ↦ by
    rw [← iteratedFDerivWithin_of_isOpen j hΩ hz]
    exact hclose j hj z hz
  have hsplit : ∀ j ≤ (48 : ℕ), iteratedFDeriv ℝ j ψ z =
      iteratedFDeriv ℝ j ψδ z - iteratedFDeriv ℝ j (ψδ - ψ) z := fun j hj ↦ by
    have hj' : (j : WithTop ℕ∞) ≤ ((48 : ℕ) : WithTop ℕ∞) := by exact_mod_cast hj
    rw [iteratedFDeriv_sub_apply ((hψδ.of_le hj').contDiffAt) ((hψ.of_le hj').contDiffAt)]
    abel
  have hz2 : ‖z.2‖ ≤ conditionalBlowupRadius R := hy.le
  have hD1 : ‖fderiv ℝ (ψδ - ψ) z‖ ≤ τ := by
    rw [← norm_iteratedFDeriv_one]; exact hd 1 (by norm_num)
  have hfd : fderiv ℝ ψ z = fderiv ℝ ψδ z - fderiv ℝ (ψδ - ψ) z := by
    have hdiff : fderiv ℝ (ψδ - ψ) z = fderiv ℝ ψδ z - fderiv ℝ ψ z :=
      fderiv_sub ((hψδ.differentiable (by norm_num)) z) ((hψ.differentiable (by norm_num)) z)
    rw [hdiff]; abel
  have hsub : ∀ w, (fderiv ℝ ψδ z - fderiv ℝ (ψδ - ψ) z) w =
      fderiv ℝ ψδ z w - fderiv ℝ (ψδ - ψ) z w := fun _ ↦ rfl
  have hP₁z : ‖fderiv ℝ ψ z‖ ≤ P₁ := by
    rw [← norm_iteratedFDeriv_one, hsplit 1 (by norm_num)]
    exact (norm_sub_le _ _).trans (add_le_add (hM₁ z hz2) (hd 1 (by norm_num)))
  refine ⟨hP₁z, ?_, ?_⟩
  · rw [hsplit 2 (by norm_num)]
    exact (norm_sub_le _ _).trans (add_le_add (hM₂ z hz2) (hd 2 (by norm_num)))
  -- the geometric inputs of Group (A) at the angle `z.1 • rate`
  obtain ⟨hgrad, hslope⟩ := hgeom (z.1 • rate) z.2 (by simpa using hyR)
  have hdiffδ : Differentiable ℝ ψδ := hψδ.differentiable (by norm_num)
  have hdiff0 : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  have hsliceδ : graphTrialBallSlowSlice rate (z.1 • rate) (base δ) =
      fun w : ST ↦ ψδ (w + (z.1, 0)) := by
    funext w
    simp [graphTrialBallSlowSlice, hψδdef, add_smul]
  have hslopeδ : 1 / 2 ≤ 1 + fderiv ℝ ψδ z (1, 0) := by
    have h : 1 / 2 ≤ phaseGraphSlope 1 (graphTrialBallSlowSlice rate (z.1 • rate) (base δ))
        (0, z.2) := hslope
    rw [phaseGraphSlope, hsliceδ, fderiv_comp_add_right] at h
    simpa using h
  have hq0 : 1 / 4 ≤ 1 + fderiv ℝ ψ z (spacetimeBasisDirection 0) := by
    have h := abs_fderiv_apply_time_le (f := ψδ - ψ) z
    rw [spacetimeBasisDirection_zero, hfd, hsub]
    have := (abs_le.mp (h.trans hD1)).2
    linarith
  have hq0le : 1 + fderiv ℝ ψ z (spacetimeBasisDirection 0) ≤ 1 + P₁ := by
    have h := abs_fderiv_apply_time_le (f := ψ) z
    rw [spacetimeBasisDirection_zero]
    linarith [(abs_le.mp (h.trans hP₁z)).2]
  refine ⟨by rw [abs_of_pos (by linarith)]; exact hq0, ?_⟩
  -- the mass square
  set u : Space := gradient (fun x ↦ base δ (z.1 • rate, x)) z.2 with hudef
  set u₀ : Space := gradient (fun x ↦ ψ (z.1, x)) z.2 with hu₀def
  have hu : ∀ w, ⟪u, w⟫_ℝ = fderiv ℝ ψδ z (0, w) := fun w ↦
    inner_gradient_slice hdiffδ z.1 z.2 w
  have hu₀ : ∀ w, ⟪u₀, w⟫_ℝ = fderiv ℝ ψ z (0, w) := fun w ↦
    inner_gradient_slice hdiff0 z.1 z.2 w
  have hdu : ‖u₀ - u‖ ≤ τ := by
    have hw : ‖u₀ - u‖ ^ 2 ≤ τ * ‖u₀ - u‖ := by
      rw [← real_inner_self_eq_norm_sq, inner_sub_left, hu₀, hu, hfd,
        hsub]
      have h := abs_fderiv_apply_space_le (f := ψδ - ψ) z (u₀ - u)
      have h' := (abs_le.mp h).1
      nlinarith [norm_nonneg (u₀ - u)]
    rcases (norm_nonneg (u₀ - u)).eq_or_lt with h0 | hpos
    · rw [← h0]; exact hτ.le
    · nlinarith
  have hcomp : ∀ j : Fin 3, fderiv ℝ ψ z (spacetimeBasisDirection j.succ) = u₀ j := fun j ↦ by
    rw [spacetimeBasisDirection_succ, ← hu₀]
    simp [EuclideanSpace.inner_single_right]
  have hsum : ∑ j : Fin 3, z.2 j * fderiv ℝ ψ z (spacetimeBasisDirection j.succ) =
      ⟪u₀, z.2⟫_ℝ := by
    simp only [hcomp, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have hsq : ∑ j : Fin 3, fderiv ℝ ψ z (spacetimeBasisDirection j.succ) ^ 2 = ‖u₀‖ ^ 2 := by
    simp only [hcomp, EuclideanSpace.real_norm_sq_eq]
  simp only
  rw [hsum, hsq]
  -- numerator
  have hinner : |⟪u₀ - u, z.2⟫_ℝ| ≤ τ * ‖z.2‖ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hdu (norm_nonneg _))
  have hnorm : ‖u₀‖ ≤ ‖u‖ + τ := by
    calc ‖u₀‖ = ‖u + (u₀ - u)‖ := by rw [add_sub_cancel]
      _ ≤ ‖u‖ + ‖u₀ - u‖ := norm_add_le _ _
      _ ≤ ‖u‖ + τ := by linarith
  have hgap : ε / 2 ≤ (1 - ⟪u₀, z.2⟫_ℝ) - ‖u₀‖ := by
    rw [inner_sub_left] at hinner
    have := (abs_le.mp hinner).2
    have : τ * ‖z.2‖ ≤ τ * R := mul_le_mul_of_nonneg_left hyR.le hτ.le
    nlinarith
  have hnum : (ε / 2) ^ 2 ≤ (1 - ⟪u₀, z.2⟫_ℝ) ^ 2 - ‖u₀‖ ^ 2 := by
    nlinarith [norm_nonneg u₀]
  have hden : 0 < (1 + fderiv ℝ ψ z (spacetimeBasisDirection 0)) ^ 2 := by positivity
  exact div_le_div₀ (by nlinarith) hnum hden (pow_le_pow_left₀ (by linarith) hq0le 2)

end BaseZero

end NLW
