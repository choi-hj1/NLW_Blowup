module

public import NLW.Acoustic.OuterDampingSphere
public import NLW.Acoustic.OuterDampingSecondJet
import NLW.Acoustic.PhaseGraphMetric
import all NLW.Acoustic.ScaledModelEstimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Stability of the pointwise budgets

Section 6.4, signs and sizes along the exact phase, and the limit `δ → 0` in Corollary 6.4. The
radial derivative, the angular gradient and the clock derivative of a graph depend on its values on
the unit sphere, and they change little when the first derivatives do. Bounds with a gap for the
undamped graph therefore give the bounds of the damped graphs.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "P" => AcousticPhysicalSectionPoint
local notation "Chart" => ℝ × ℝ × Space

/-- The bounds of the first derivatives of a graph at a point, with a gap `ς`.
The graph is a function of the height, the angles and the direction and is
read on the clock orbit through `θ`. -/
@[expose] def DampingBudget (ε α L c₀ C₀ A ς : ℝ) (Ω : ℝ × ℝ) (F : P → ℝ) (θ : ℝ × ℝ) (κ : ℝ)
    (y : UnitSphere) : Prop :=
  let G : Chart → ℝ := fun s ↦ F (dampingOrbit ε Ω θ s)
  c₀ / max 1 κ + ς ≤ phaseGraphRadial G (0, κ, (y : Space)) ∧
    phaseGraphRadial G (0, κ, (y : Space)) + ς ≤ C₀ / max 1 κ ∧
    ‖phaseGraphAngularGradient (nullSphereRadius (α * L)) G 0 κ y‖ + ς ≤ A ∧
    α * |fderiv ℝ G (0, κ, (y : Space)) (1, 0, 0)| + ς ≤ 1 / 2

variable {ε α L c₀ C₀ A ς : ℝ} {Ω : ℝ × ℝ}

theorem dampingOrbit_zero (θ : ℝ × ℝ) (κ : ℝ) (y : Space) :
    dampingOrbit ε Ω θ (0, κ, y) = (κ, θ, y) := by
  simp [dampingOrbit]

/-- Regularity of a graph along the clock orbit. -/
theorem contDiffAt_dampingOrbit_comp {n : ℕ∞ω} {F : P → ℝ} {θ : ℝ × ℝ} {κ : ℝ} {y : Space}
    (hF : ContDiffAt ℝ n F (κ, θ, y)) (hn : n ≤ ∞) :
    ContDiffAt ℝ n (fun s ↦ F (dampingOrbit ε Ω θ s)) (0, κ, y) := by
  rw [← dampingOrbit_zero (ε := ε) (Ω := Ω)] at hF
  exact hF.comp (0, κ, y) ((contDiff_dampingOrbit ε Ω θ).contDiffAt.of_le hn)

/-- Functions which agree on the unit sphere near a point agree along the clock
orbit. -/
theorem eventually_dampingOrbit_sphere {F₁ F₂ : P → ℝ} {θ : ℝ × ℝ} {κ : ℝ} {y : Space}
    (h : ∀ᶠ q in 𝓝 ((κ, θ, y) : P), ‖q.2.2‖ = 1 → F₁ q = F₂ q) :
    ∀ᶠ s : Chart in 𝓝 (0, κ, y), ‖s.2.2‖ = 1 →
      F₁ (dampingOrbit ε Ω θ s) = F₂ (dampingOrbit ε Ω θ s) := by
  have hs : ContDiff ℝ ∞ (dampingOrbit ε Ω θ) := contDiff_dampingOrbit ε Ω θ
  have hc := hs.continuous.tendsto ((0, κ, y) : Chart)
  rw [dampingOrbit_zero] at hc
  exact (hc.eventually h).mono fun s hs hn ↦ hs hn

/-- The budgets depend on the values on the unit sphere only. -/
theorem DampingBudget.congr_sphere {F₁ F₂ : P → ℝ} {θ : ℝ × ℝ} {κ : ℝ} {y : UnitSphere}
    (h : DampingBudget ε α L c₀ C₀ A ς Ω F₁ θ κ y) (h₁ : ContDiffAt ℝ 2 F₁ (κ, θ, (y : Space)))
    (h₂ : ContDiffAt ℝ 2 F₂ (κ, θ, (y : Space)))
    (he : ∀ᶠ q in 𝓝 ((κ, θ, (y : Space)) : P), ‖q.2.2‖ = 1 → F₁ q = F₂ q) :
    DampingBudget ε α L c₀ C₀ A ς Ω F₂ θ κ y := by
  obtain ⟨e, he0⟩ := exists_acoustic_orthonormalBasis_radial y
  have g₁ := contDiffAt_dampingOrbit_comp (ε := ε) (Ω := Ω) h₁ (by simp)
  have g₂ := contDiffAt_dampingOrbit_comp (ε := ε) (Ω := Ω) h₂ (by simp)
  have hj := scaledAcousticGraphJet_congr_sphere (J := nullSphereRadius (α * L)) g₁ g₂
    (eventually_dampingOrbit_sphere he) e he0
  have hR := congrArg ScaledAcousticJet.R hj
  have hG := congrArg ScaledAcousticJet.Ga hj
  have a₁ := graphJet_grad_coordinates (J := nullSphereRadius (α * L)) he0
    (g₁.differentiableAt (by simp))
  have a₂ := graphJet_grad_coordinates (J := nullSphereRadius (α * L)) he0
    (g₂.differentiableAt (by simp))
  dsimp only at a₁ a₂
  rw [hj, ← a₂] at a₁
  unfold DampingBudget at h ⊢
  dsimp only at h ⊢
  change phaseGraphRadial _ _ = phaseGraphRadial _ _ at hR
  change fderiv ℝ _ _ (1, 0, 0) = fderiv ℝ _ _ (1, 0, 0) at hG
  rw [← hR, ← hG, ← a₁]
  exact h

private theorem fderiv_dampingOrbit_comp {F : P → ℝ} {θ : ℝ × ℝ} {κ : ℝ} {y : Space}
    (hF : DifferentiableAt ℝ F (κ, θ, y)) (v : Chart) :
    fderiv ℝ (fun s ↦ F (dampingOrbit ε Ω θ s)) (0, κ, y) v =
      fderiv ℝ F (κ, θ, y) (v.2.1, v.1 • (ε⁻¹ • Ω), v.2.2) := by
  have hφ : HasFDerivAt (dampingOrbit ε Ω θ)
      ((ContinuousLinearMap.fst ℝ ℝ Space ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × Space)).prod
        (((ContinuousLinearMap.fst ℝ ℝ (ℝ × Space)).smulRight (ε⁻¹ • Ω)).prod
          (ContinuousLinearMap.snd ℝ ℝ Space ∘L ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))))
      (0, κ, y) :=
    (hasFDerivAt_snd.fst).prodMk (((hasFDerivAt_fst.smul_const _).add_const _).prodMk
      hasFDerivAt_snd.snd)
  have hF' := hF.hasFDerivAt
  rw [← dampingOrbit_zero (ε := ε) (Ω := Ω)] at hF'
  have h := (hF'.comp (0, κ, y) hφ).fderiv
  rw [dampingOrbit_zero] at h
  exact DFunLike.congr_fun h v

/-- The limit `δ → 0` in Corollary 6.4: bounds with a gap for one graph give the bounds of a graph
with close first derivatives. -/
theorem DampingBudget.of_close {F₁ F₂ : P → ℝ} {θ : ℝ × ℝ} {κ ϱ : ℝ} {y : UnitSphere}
    (hα : 0 ≤ α) (h : DampingBudget ε α L c₀ C₀ A ς Ω F₂ θ κ y)
    (h₁ : DifferentiableAt ℝ F₁ (κ, θ, (y : Space)))
    (h₂ : DifferentiableAt ℝ F₂ (κ, θ, (y : Space)))
    (hd : ‖fderiv ℝ F₁ (κ, θ, (y : Space)) - fderiv ℝ F₂ (κ, θ, (y : Space))‖ ≤ ϱ)
    (hϱ : (2 + 2 * |(nullSphereRadius (α * L))⁻¹| + α * ‖ε⁻¹ • Ω‖) * ϱ ≤ ς) :
    DampingBudget ε α L c₀ C₀ A 0 Ω F₁ θ κ y := by
  let J := nullSphereRadius (α * L)
  let p : P := (κ, θ, (y : Space))
  have hϱ0 : 0 ≤ ϱ := (norm_nonneg _).trans hd
  have hy : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  have hdiff (v : P) : |fderiv ℝ F₁ p v - fderiv ℝ F₂ p v| ≤ ϱ * ‖v‖ :=
    ((fderiv ℝ F₁ p - fderiv ℝ F₂ p).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  let G₁ : Chart → ℝ := fun s ↦ F₁ (dampingOrbit ε Ω θ s)
  let G₂ : Chart → ℝ := fun s ↦ F₂ (dampingOrbit ε Ω θ s)
  have hG {F : P → ℝ} (hF : DifferentiableAt ℝ F p) :
      DifferentiableAt ℝ (fun s ↦ F (dampingOrbit ε Ω θ s)) ((0, κ, (y : Space)) : Chart) := by
    have hs : ContDiff ℝ ∞ (dampingOrbit ε Ω θ) := contDiff_dampingOrbit ε Ω θ
    refine DifferentiableAt.comp (g := F) _ ?_ (hs.differentiable (by simp) _)
    rw [dampingOrbit_zero]
    exact hF
  -- The radial derivative.
  have hrad : |phaseGraphRadial G₁ (0, κ, (y : Space)) - phaseGraphRadial G₂ (0, κ, (y : Space))| ≤
      2 * ϱ := by
    have h' := hdiff (1, 0, 0)
    have hn : ‖((1, 0, 0) : P)‖ = 1 := by simp [Prod.norm_def]
    rw [hn, mul_one] at h'
    simp only [phaseGraphRadial, G₁, G₂]
    rw [fderiv_dampingOrbit_comp h₁, fderiv_dampingOrbit_comp h₂, ← mul_sub, abs_mul, abs_two]
    simp only [zero_smul]
    exact mul_le_mul_of_nonneg_left h' two_pos.le
  -- The clock derivative.
  have hclock : |fderiv ℝ G₁ (0, κ, (y : Space)) (1, 0, 0) -
      fderiv ℝ G₂ (0, κ, (y : Space)) (1, 0, 0)| ≤ ϱ * ‖ε⁻¹ • Ω‖ := by
    have h' := hdiff (0, ε⁻¹ • Ω, 0)
    have hn : ‖((0, ε⁻¹ • Ω, 0) : P)‖ = ‖ε⁻¹ • Ω‖ := by
      change max ‖(0 : ℝ)‖ (max ‖ε⁻¹ • Ω‖ ‖(0 : Space)‖) = _
      rw [norm_zero, norm_zero, max_eq_left (norm_nonneg _), max_eq_right (norm_nonneg _)]
    rw [hn] at h'
    simp only [G₁, G₂]
    rw [fderiv_dampingOrbit_comp h₁, fderiv_dampingOrbit_comp h₂]
    simp only [one_smul]
    exact h'
  -- The angular gradient.
  let g := phaseGraphAngularGradient J G₁ 0 κ y - phaseGraphAngularGradient J G₂ 0 κ y
  have hang : ‖g‖ ≤ 2 * |J⁻¹| * ϱ := by
    let w : Space := g - ⟪(y : Space), g⟫_ℝ • (y : Space)
    have hw : ‖w‖ ≤ 2 * ‖g‖ := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, hy, mul_one, Real.norm_eq_abs]
      have := abs_real_inner_le_norm (y : Space) g
      rw [hy, one_mul] at this
      linarith only [this]
    have hsq : ‖g‖ * ‖g‖ ≤ 2 * |J⁻¹| * ϱ * ‖g‖ := by
      have e₁ := inner_phaseGraphAngularGradient J (hG h₁) g
      have e₂ := inner_phaseGraphAngularGradient J (hG h₂) g
      have hs : ⟪g, g⟫_ℝ = J⁻¹ * (fderiv ℝ F₁ p (0, 0, w) - fderiv ℝ F₂ p (0, 0, w)) := by
        conv_lhs => rw [show g = phaseGraphAngularGradient J G₁ 0 κ y -
          phaseGraphAngularGradient J G₂ 0 κ y from rfl]
        rw [inner_sub_left, e₁, e₂, fderiv_dampingOrbit_comp h₁, fderiv_dampingOrbit_comp h₂,
          ← mul_sub]
        simp only [zero_smul]
        rfl
      rw [← real_inner_self_eq_norm_mul_norm, hs]
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      have h' := hdiff (0, 0, w)
      have hn : ‖((0, 0, w) : P)‖ = ‖w‖ := by simp [Prod.norm_def]
      rw [hn] at h'
      calc
        _ ≤ |J⁻¹| * (ϱ * (2 * ‖g‖)) := mul_le_mul_of_nonneg_left
          (h'.trans (mul_le_mul_of_nonneg_left hw hϱ0)) (abs_nonneg _)
        _ = _ := by ring
    rcases (norm_nonneg g).eq_or_lt with h0 | h0
    · rw [← h0]
      positivity
    · exact le_of_mul_le_mul_right hsq h0
  have hJ0 := mul_nonneg (abs_nonneg J⁻¹) hϱ0
  have hΩ0 := mul_nonneg (mul_nonneg hα (norm_nonneg (ε⁻¹ • Ω))) hϱ0
  have hexp : (2 + 2 * |J⁻¹| + α * ‖ε⁻¹ • Ω‖) * ϱ =
      2 * ϱ + 2 * (|J⁻¹| * ϱ) + α * ‖ε⁻¹ • Ω‖ * ϱ := by ring
  have hϱ' : 2 * ϱ + 2 * (|J⁻¹| * ϱ) + α * ‖ε⁻¹ • Ω‖ * ϱ ≤ ς := hexp ▸ hϱ
  obtain ⟨b₁, b₂, b₃, b₄⟩ := h
  have hr := abs_le.mp hrad
  refine ⟨?_, ?_, ?_, ?_⟩
  · change c₀ / max 1 κ + 0 ≤ phaseGraphRadial G₁ (0, κ, (y : Space))
    change c₀ / max 1 κ + ς ≤ phaseGraphRadial G₂ (0, κ, (y : Space)) at b₁
    linarith only [b₁, hr.1, hϱ', hJ0, hΩ0]
  · change phaseGraphRadial G₁ (0, κ, (y : Space)) + 0 ≤ C₀ / max 1 κ
    change phaseGraphRadial G₂ (0, κ, (y : Space)) + ς ≤ C₀ / max 1 κ at b₂
    linarith only [b₂, hr.2, hϱ', hJ0, hΩ0]
  · change ‖phaseGraphAngularGradient J G₁ 0 κ y‖ + 0 ≤ A
    change ‖phaseGraphAngularGradient J G₂ 0 κ y‖ + ς ≤ A at b₃
    have h' : ‖phaseGraphAngularGradient J G₁ 0 κ y‖ ≤
        ‖g‖ + ‖phaseGraphAngularGradient J G₂ 0 κ y‖ := by
      have := norm_add_le g (phaseGraphAngularGradient J G₂ 0 κ y)
      rwa [show g + phaseGraphAngularGradient J G₂ 0 κ y =
        phaseGraphAngularGradient J G₁ 0 κ y from sub_add_cancel _ _] at this
    linarith only [b₃, h', hang, hϱ', hϱ0, hΩ0]
  · change α * |fderiv ℝ G₁ (0, κ, (y : Space)) (1, 0, 0)| + 0 ≤ 1 / 2
    change α * |fderiv ℝ G₂ (0, κ, (y : Space)) (1, 0, 0)| + ς ≤ 1 / 2 at b₄
    have h' : |fderiv ℝ G₁ (0, κ, (y : Space)) (1, 0, 0)| ≤
        |fderiv ℝ G₂ (0, κ, (y : Space)) (1, 0, 0)| + ϱ * ‖ε⁻¹ • Ω‖ := by
      have := abs_sub_abs_le_abs_sub (fderiv ℝ G₁ (0, κ, (y : Space)) (1, 0, 0))
        (fderiv ℝ G₂ (0, κ, (y : Space)) (1, 0, 0))
      linarith only [this, hclock]
    have h'' := mul_le_mul_of_nonneg_left h' hα
    have h₃ : α * (|fderiv ℝ G₂ (0, κ, (y : Space)) (1, 0, 0)| + ϱ * ‖ε⁻¹ • Ω‖) =
        α * |fderiv ℝ G₂ (0, κ, (y : Space)) (1, 0, 0)| + α * ‖ε⁻¹ • Ω‖ * ϱ := by ring
    linarith only [b₄, h'', h₃, hϱ', hϱ0, hJ0]

/-- The slope of a graph with the budgets does not vanish. -/
theorem DampingBudget.slope_ne_zero {F : P → ℝ} {θ : ℝ × ℝ} {κ : ℝ} {y : UnitSphere} (hα : 0 ≤ α)
    (h : DampingBudget ε α L c₀ C₀ A 0 Ω F θ κ y) :
    phaseGraphSlope α (fun s ↦ F (dampingOrbit ε Ω θ s)) ((0, κ, (y : Space)) : Chart) ≠ 0 := by
  have h₁ := h.2.2.2
  have h₂ : |α * fderiv ℝ (fun s ↦ F (dampingOrbit ε Ω θ s)) (0, κ, (y : Space)) (1, 0, 0)| ≤
      1 / 2 := by
    rw [abs_mul, abs_of_nonneg hα]
    linarith only [h₁]
  have h₃ := (abs_le.mp h₂).1
  change 1 + α * fderiv ℝ (fun s ↦ F (dampingOrbit ε Ω θ s)) (0, κ, (y : Space)) (1, 0) ≠ 0
  rw [show ((1, 0) : Chart) = (1, 0, 0) from rfl]
  linarith only [h₃]

end NLW
