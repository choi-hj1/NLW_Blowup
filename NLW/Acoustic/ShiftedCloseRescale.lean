module

public import NLW.Acoustic.ConditionalFiniteTimeBlowup

/-! # Rescaling the angle periods of the shifted solves to one

Theorem 3(i). The angles enter the shifted linearization only through the slices along the slow
orbit. The linear change of angles `(θ₁, θ₂) ↦ (L₁ θ₁, L₂ θ₂)` turns a base with periods `(L₁, 0),
(0, L₂)` and rate `(rate.1 / L₁, rate.2 / L₂)` into the same slices. Hence the base conditions and
the shifted solves may be stated with unit periods, which is the normalization of the periodic
energy space.
-/

public section

open Function Metric Set
open scoped ContDiff RealInnerProductSpace

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space

/-- The angle scaling `((θ₁, θ₂), x) ↦ ((c₁ θ₁, c₂ θ₂), x)`. -/
@[expose] noncomputable def slowAngleScale (c₁ c₂ : ℝ) : Slow →L[ℝ] Slow :=
  ((c₁ • ContinuousLinearMap.id ℝ ℝ).prodMap (c₂ • ContinuousLinearMap.id ℝ ℝ)).prodMap
    (ContinuousLinearMap.id ℝ Space)

@[simp] theorem slowAngleScale_apply (c₁ c₂ : ℝ) (z : Slow) :
    slowAngleScale c₁ c₂ z = ((c₁ * z.1.1, c₂ * z.1.2), z.2) :=
  rfl

/-- Slices of a rescaled function are slices at the rescaled rate and angle. -/
theorem graphTrialBallSlowSlice_comp_slowAngleScale (c₁ c₂ : ℝ) (rate η : Angles)
    (f : Slow → ℝ) :
    graphTrialBallSlowSlice rate η (f ∘ slowAngleScale c₁ c₂) =
      graphTrialBallSlowSlice (c₁ * rate.1, c₂ * rate.2) (c₁ * η.1, c₂ * η.2) f := by
  funext z
  simp only [graphTrialBallSlowSlice, comp_apply, slowAngleScale_apply, Prod.fst_add,
    Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  congr 1
  ext <;> simp <;> ring

theorem slowAngleScale_comp_inv {c₁ c₂ : ℝ} (h₁ : c₁ ≠ 0) (h₂ : c₂ ≠ 0) (z : Slow) :
    slowAngleScale c₁ c₂ (slowAngleScale c₁⁻¹ c₂⁻¹ z) = z := by
  simp [mul_inv_cancel_left₀ h₁, mul_inv_cancel_left₀ h₂]

/-- Jets are transported by a linear change of variables mapping periods to
periods, at the cost of a fixed power of its norm. -/
theorem TrialSlowJets.comp_continuousLinearMap {P P' : Set Slow} {m : ℕ} {b : Slow → ℝ}
    {B : ℝ} (hb : TrialSlowJets P m b B) (S : Slow →L[ℝ] Slow) (hS : ∀ a ∈ P', S a ∈ P)
    (hB : 0 ≤ B) :
    TrialSlowJets P' m (b ∘ S) (B * max 1 ‖S‖ ^ m) := by
  refine ⟨hb.contDiff.comp S.contDiff, fun a ha z ↦ ?_, fun x k hk ↦ ?_⟩
  · simp only [comp_apply, map_add]
    exact hb.periodic _ (hS a ha) (S z)
  · rw [S.iteratedFDeriv_comp_right hb.contDiff x (by exact_mod_cast hk)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have h1 : ‖S‖ ^ k ≤ max 1 ‖S‖ ^ m :=
      (pow_le_pow_left₀ (norm_nonneg S) (le_max_right 1 ‖S‖) k).trans
        (pow_le_pow_right₀ (le_max_left 1 ‖S‖) hk)
    exact mul_le_mul (hb.bound (S x) k hk) h1 (by positivity) hB

/-- Section 6.5. The base conditions are invariant under rescaling the angle periods to one. -/
theorem GraphJoinBaseInputs.unitPeriods {p : ℕ} {rate : Angles} {L₁ L₂ δ R ε : ℝ}
    {base : Slow → ℝ} (h : GraphJoinBaseInputs p rate L₁ L₂ δ R ε base) :
    GraphJoinBaseInputs p (rate.1 / L₁, rate.2 / L₂) 1 1 δ R ε
      (base ∘ slowAngleScale L₁ L₂) := by
  obtain ⟨hL₁, hL₂, hδ, hR, hε, hC, hper, hgeom, hac⟩ := h
  have hslice (θ : Angles) :
      graphTrialBallSlowSlice (rate.1 / L₁, rate.2 / L₂) θ (base ∘ slowAngleScale L₁ L₂) =
        graphTrialBallSlowSlice rate (L₁ * θ.1, L₂ * θ.2) base := by
    rw [graphTrialBallSlowSlice_comp_slowAngleScale]
    simp only [mul_div_cancel₀ _ hL₁.ne', mul_div_cancel₀ _ hL₂.ne']
  refine ⟨one_pos, one_pos, hδ, hR, hε, hC.comp (slowAngleScale L₁ L₂).contDiff, ?_, ?_, ?_⟩
  · intro θ hθ z
    rcases hθ with rfl | rfl
    · have := hper (L₁, 0) (by simp) (slowAngleScale L₁ L₂ z)
      simpa [mul_add] using this
    · have := hper (0, L₂) (by simp) (slowAngleScale L₁ L₂ z)
      simpa [mul_add] using this
  · intro θ y hy
    have hg := hgeom (L₁ * θ.1, L₂ * θ.2) y hy
    simp only [comp_apply, slowAngleScale_apply] at hg ⊢
    rw [hslice θ]
    exact hg
  · intro θ y hy hy0
    dsimp only
    rw [hslice θ]
    exact hac _ y hy hy0

/-- Theorem 3(i). Shifted solves with unit periods for the rescaled base give the shifted solves
with periods `L₁, L₂`. -/
theorem GraphJoinShiftedSolves.of_unitPeriods {p : ℕ} {rate : Angles} {L₁ L₂ δ R : ℝ}
    {base : Slow → ℝ} (hL₁ : L₁ ≠ 0) (hL₂ : L₂ ≠ 0)
    (h : GraphJoinShiftedSolves p (rate.1 / L₁, rate.2 / L₂) 1 1 δ R
      (base ∘ slowAngleScale L₁ L₂)) :
    GraphJoinShiftedSolves p rate L₁ L₂ δ R base := by
  intro n hn hn' b B hB hb
  set S := slowAngleScale L₁ L₂
  set T := slowAngleScale L₁⁻¹ L₂⁻¹
  have hb' := hb.comp_continuousLinearMap S (P' := (fun a : Angles ↦ (a, (0 : Space))) ''
    {((1 : ℝ), (0 : ℝ)), ((0 : ℝ), (1 : ℝ))}) (by
      rintro _ ⟨a, ha, rfl⟩
      rcases ha with rfl | rfl
      · exact ⟨(L₁, 0), by simp, by simp [S]⟩
      · exact ⟨(0, L₂), by simp, by simp [S]⟩) hB
  obtain ⟨u', K', hK', hu', heq⟩ := h n hn hn' (b ∘ S) _ (by positivity) hb'
  have hu := hu'.comp_continuousLinearMap T (P' := (fun a : Angles ↦ (a, (0 : Space))) ''
    {(L₁, (0 : ℝ)), ((0 : ℝ), L₂)}) (by
      rintro _ ⟨a, ha, rfl⟩
      rcases ha with rfl | rfl
      · exact ⟨(1, 0), by simp, by simp [T, inv_mul_cancel₀ hL₁]⟩
      · exact ⟨(0, 1), by simp, by simp [T, inv_mul_cancel₀ hL₂]⟩) hK'
  refine ⟨u' ∘ T, _, by positivity, hu, fun θ y hy ↦ ?_⟩
  have h₀ := heq (L₁⁻¹ * θ.1, L₂⁻¹ * θ.2) y hy
  have hbase : graphTrialBallSlowSlice (rate.1 / L₁, rate.2 / L₂) (L₁⁻¹ * θ.1, L₂⁻¹ * θ.2)
      (base ∘ S) = graphTrialBallSlowSlice rate θ base := by
    rw [graphTrialBallSlowSlice_comp_slowAngleScale]
    congr 1 <;> ext <;> field_simp
  have hu : graphTrialBallSlowSlice rate θ (u' ∘ T) =
      graphTrialBallSlowSlice (rate.1 / L₁, rate.2 / L₂) (L₁⁻¹ * θ.1, L₂⁻¹ * θ.2) u' := by
    rw [graphTrialBallSlowSlice_comp_slowAngleScale]
    congr 1
    ext <;> simp [div_eq_inv_mul]
  dsimp only at h₀ ⊢
  rw [hbase, ← hu] at h₀
  rw [h₀]
  simp [S, mul_inv_cancel_left₀ hL₁, mul_inv_cancel_left₀ hL₂]

end NLW
