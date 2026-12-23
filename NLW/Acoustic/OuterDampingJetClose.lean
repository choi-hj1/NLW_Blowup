module

public import NLW.Acoustic.OuterDampingBudget
public import NLW.Acoustic.FiniteNonlinearGalerkin
import all NLW.Acoustic.FiniteNonlinearGalerkin
import all NLW.Acoustic.ScaledModelEstimate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The first jet read from a small state

Section 6.2, (6.3). The first jet of the actual phase is the first jet of the comparison plus a
linear expression in the state, whose coefficients are polynomials in `ε⁻¹` and in the size of the
geometry of the graphs. No inverse of the speed of the graphs enters. If the state is small enough,
the bounds of the comparison with a gap give those of the phase.
-/

public section

noncomputable section

open Set
open scoped ContDiff Matrix Topology

namespace NLW

local notation "P" => AcousticPhysicalSectionPoint
local notation "Chart" => ℝ × ℝ × Space

/-- The normal part of the potential differential in the two rows. -/
private theorem damping_scale_normal (mode : FiniteGraphNormalization) {ε d : ℝ} (hε : 0 < ε)
    (hε₁ : ε ≤ 1) (hd : d ≠ 0) :
    |mode.potentialVariationScale ε * (mode.b ε d / mode.heightRate ε d)| ≤ 1 / 2 := by
  have hε0 := hε.ne'
  cases mode with
  | transition =>
    have h : FiniteGraphNormalization.transition.potentialVariationScale ε *
        (FiniteGraphNormalization.transition.b ε d /
          FiniteGraphNormalization.transition.heightRate ε d) = -(ε ^ 2 / 2) := by
      change ε ^ 4 * (d / 2 / (-ε ^ 2 * d)) = _
      field_simp
    rw [h, abs_neg, abs_of_nonneg (by positivity)]
    linarith only [pow_le_one₀ hε.le hε₁ (n := 2)]
  | outgoing =>
    have h : FiniteGraphNormalization.outgoing.potentialVariationScale ε *
        (FiniteGraphNormalization.outgoing.b ε d /
          FiniteGraphNormalization.outgoing.heightRate ε d) = 1 / 2 := by
      change -ε * (d / (2 * ε) / (-d)) = _
      field_simp
    rw [h, abs_of_pos (by norm_num)]

private theorem damping_scale_le_one (mode : FiniteGraphNormalization) {ε : ℝ} (hε : 0 < ε)
    (hε₁ : ε ≤ 1) : |mode.potentialVariationScale ε| ≤ 1 := by
  cases mode with
  | transition =>
    change |ε ^ 4| ≤ 1
    rw [abs_of_pos (pow_pos hε 4)]
    exact pow_le_one₀ hε.le hε₁
  | outgoing =>
    change |-ε| ≤ 1
    rw [abs_neg, abs_of_pos hε]
    exact hε₁

private theorem damping_eta_weight (mode : FiniteGraphNormalization) {ε : ℝ} (hε : 0 < ε)
    (hε₁ : ε ≤ 1) : |mode.eta ε * (ε ^ 2)⁻¹| ≤ 1 := by
  have hε0 := hε.ne'
  cases mode with
  | transition =>
    have h : FiniteGraphNormalization.transition.eta ε * (ε ^ 2)⁻¹ = ε ^ 3 := by
      change ε ^ 5 * (ε ^ 2)⁻¹ = _
      field_simp
    rw [h, abs_of_pos (pow_pos hε 3)]
    exact pow_le_one₀ hε.le hε₁
  | outgoing =>
    have h : FiniteGraphNormalization.outgoing.eta ε * (ε ^ 2)⁻¹ = ε ^ 2 := by
      change ε ^ 4 * (ε ^ 2)⁻¹ = _
      field_simp
    rw [h, abs_of_pos (pow_pos hε 2)]
    exact pow_le_one₀ hε.le hε₁

/-- Section 6.2, (6.3): the first jet of the phase differs from that of the comparison by at most a
polynomial factor times the state. -/
theorem damping_pointJet_close (mode : FiniteGraphNormalization) {ε Λ : ℝ} (hε : 0 < ε)
    (hε₁ : ε ≤ 1) {p : FiniteAcousticPoint} (hd : p.speed ≠ 0) (hshift : p.undoShift = 1)
    (hΛ : ‖p.1‖ ≤ Λ) :
    ‖finiteAcousticPointJet mode ε 0 p - p.prevFirst‖ ≤
      16 * (ε ^ 3)⁻¹ * (1 + Λ) ^ 2 * ‖p.2‖ := by
  let σ := mode.potentialVariationScale ε
  let b := mode.b ε p.speed
  let ρ := mode.heightRate ε p.speed
  let q : Fin 4 → ℝ := fun i ↦ p.2 i.succ.succ
  let u := finiteGraphOrdinaryVelocity ε (mode.eta ε) (p.2 1) q
  let r : Fin 4 → ℝ := fun i ↦ (finiteGraphWeight ε i)⁻¹ * q i
  let W : Fin 5 → ℝ := Fin.cases (b * u) r
  let X : Matrix (Fin 2) (Fin 3) ℝ := ε⁻¹ • Matrix.of p.frame
  let F : Matrix (Fin 3) (Fin 4) ℝ :=
    Matrix.of (Fin.cases (ε⁻¹ • finiteGraphE0) (fun i ↦ Fin.cases 0 (X i)))
  let w := acousticTrialPointFrame mode ε p *ᵥ W
  let N := ‖p.2‖
  have hN : 0 ≤ N := norm_nonneg _
  have hΛ₀ : 0 ≤ Λ := (norm_nonneg _).trans hΛ
  have hinv : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε₁
  have hinv0 : 0 ≤ ε⁻¹ := zero_le_one.trans hinv
  have hσ : |σ| ≤ 1 := damping_scale_le_one mode hε hε₁
  have hσb : |σ * (b / ρ)| ≤ 1 / 2 := damping_scale_normal mode hε hε₁ hd
  have hu : |u| ≤ 2 * N := by
    have h₁ : |p.2 1| ≤ N := norm_le_pi_norm p.2 1
    have h₂ : |q 0| ≤ N := norm_le_pi_norm p.2 _
    have h₃ : |mode.eta ε * (finiteGraphWeight ε 0)⁻¹| ≤ 1 := damping_eta_weight mode hε hε₁
    have h₄ : |mode.eta ε * (finiteGraphWeight ε 0)⁻¹ * q 0| ≤ N := by
      rw [abs_mul]
      exact (mul_le_mul h₃ h₂ (abs_nonneg _) zero_le_one).trans_eq (one_mul N)
    have h₅ := abs_sub (p.2 1) (mode.eta ε * (finiteGraphWeight ε 0)⁻¹ * q 0)
    change |p.2 1 - mode.eta ε * (finiteGraphWeight ε 0)⁻¹ * q 0| ≤ _
    linarith only [h₁, h₄, h₅]
  have hr (i : Fin 4) : |r i| ≤ (ε ^ 2)⁻¹ * N := by
    have h₂ : |q i| ≤ N := norm_le_pi_norm p.2 _
    have h₁ : |(finiteGraphWeight ε i)⁻¹| ≤ (ε ^ 2)⁻¹ := by
      unfold finiteGraphWeight
      split_ifs
      · rw [abs_of_pos (inv_pos.mpr (pow_pos hε 2))]
      · rw [inv_one, abs_one]
        exact (one_le_inv₀ (pow_pos hε 2)).mpr (pow_le_one₀ hε.le hε₁)
    change |(finiteGraphWeight ε i)⁻¹ * q i| ≤ _
    rw [abs_mul]
    exact mul_le_mul h₁ h₂ (abs_nonneg _) (by positivity)
  have hshear (j : Fin 4) : |p.shear j| ≤ Λ := by
    have h₁ : ‖p.shear‖ ≤ ‖p.1‖ := (norm_fst_le p.1.1.1.2).trans
      ((norm_snd_le p.1.1.1).trans ((norm_fst_le p.1.1).trans (norm_fst_le p.1)))
    exact (norm_le_pi_norm p.shear j).trans (h₁.trans hΛ)
  have hframe (i : Fin 2) (j : Fin 3) : |p.frame i j| ≤ Λ := by
    have h₁ : ‖p.frame‖ ≤ ‖p.1‖ := (norm_snd_le p.1.1.1.2).trans
      ((norm_snd_le p.1.1.1).trans ((norm_fst_le p.1.1).trans (norm_fst_le p.1)))
    exact ((norm_le_pi_norm (p.frame i) j).trans (norm_le_pi_norm p.frame i)).trans (h₁.trans hΛ)
  let B := ε⁻¹ * (1 + Λ)
  have hB : 0 ≤ B := mul_nonneg hinv0 (by linarith only [hΛ₀])
  have hF (i : Fin 3) (j : Fin 4) : |F i j| ≤ B := by
    refine Fin.cases ?_ (fun i ↦ ?_) i
    · change |ε⁻¹ * finiteGraphE0 j| ≤ B
      rw [abs_mul, abs_of_nonneg hinv0]
      refine mul_le_mul_of_nonneg_left ?_ hinv0
      refine Fin.cases ?_ (fun j ↦ ?_) j
      · change |(1 : ℝ)| ≤ 1 + Λ
        rw [abs_one]
        linarith only [hΛ₀]
      · change |(0 : ℝ)| ≤ 1 + Λ
        rw [abs_zero]
        linarith only [hΛ₀]
    · refine Fin.cases ?_ (fun j ↦ ?_) j
      · change |(0 : ℝ)| ≤ B
        rw [abs_zero]
        exact hB
      · change |ε⁻¹ * p.frame i j| ≤ B
        rw [abs_mul, abs_of_nonneg hinv0]
        exact mul_le_mul_of_nonneg_left ((hframe i j).trans (by linarith only)) hinv0
  -- The rows of the frame.
  have hw₀ : w 0 = b / ρ * u := by
    change (∑ k, acousticTrialPointFrame mode ε p 0 k * W k) = _
    rw [Fin.sum_univ_succ]
    have h₀ : (∑ k : Fin 4, acousticTrialPointFrame mode ε p 0 k.succ * W k.succ) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ zero_mul _
    rw [h₀, add_zero]
    change ρ⁻¹ * (b * u) = _
    ring
  have hw₁ (i : Fin 3) : w i.succ = -(F i ⬝ᵥ p.shear) * (b / ρ * u) + ∑ j, F i j * r j := by
    change (∑ k, acousticTrialPointFrame mode ε p i.succ k * W k) = _
    rw [Fin.sum_univ_succ]
    change -(F i ⬝ᵥ p.shear) / ρ * (b * u) + ∑ j, F i j * r j = _
    ring
  have hdot (i : Fin 3) : |F i ⬝ᵥ p.shear| ≤ 4 * (B * Λ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j : Fin 4, B * Λ := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (hF i j) (hshear j) (abs_nonneg _) hB
      _ = _ := by simp
  have hsum (i : Fin 3) : |∑ j, F i j * r j| ≤ 4 * (B * ((ε ^ 2)⁻¹ * N)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j : Fin 4, B * ((ε ^ 2)⁻¹ * N) := Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul]
        exact mul_le_mul (hF i j) (hr j) (abs_nonneg _) hB
      _ = _ := by simp
  have hinv₂ : 1 ≤ (ε ^ 2)⁻¹ := (one_le_inv₀ (pow_pos hε 2)).mpr (pow_le_one₀ hε.le hε₁)
  have hinv₃ : (ε ^ 3)⁻¹ = ε⁻¹ * (ε ^ 2)⁻¹ := by
    rw [pow_succ, mul_inv, mul_comm]
  let T := 16 * (ε ^ 3)⁻¹ * (1 + Λ) ^ 2 * N
  have hBN : B * ((ε ^ 2)⁻¹ * N) * (1 + Λ) = (ε ^ 3)⁻¹ * (1 + Λ) ^ 2 * N := by
    rw [hinv₃]
    simp only [B]
    ring
  have hBN0 : 0 ≤ B * ((ε ^ 2)⁻¹ * N) := by positivity
  have hBN1 : B * N ≤ B * ((ε ^ 2)⁻¹ * N) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hN hinv₂) hB
  have hNB : N ≤ B * N := by
    refine le_mul_of_one_le_left hN ?_
    exact one_le_mul_of_one_le_of_one_le hinv (by linarith only [hΛ₀])
  have hT : 16 * (B * ((ε ^ 2)⁻¹ * N)) ≤ T := by
    have h₁ : B * ((ε ^ 2)⁻¹ * N) ≤ B * ((ε ^ 2)⁻¹ * N) * (1 + Λ) :=
      le_mul_of_one_le_right hBN0 (by linarith only [hΛ₀])
    rw [hBN] at h₁
    simp only [T]
    linarith only [h₁]
  have hn₀ : |σ * w 0| ≤ N := by
    rw [hw₀, ← mul_assoc, abs_mul]
    have := mul_le_mul hσb hu (abs_nonneg _) (by norm_num)
    linarith only [this]
  have hn₁ (i : Fin 3) : |σ * w i.succ| ≤ T := by
    have e : σ * w i.succ = -(F i ⬝ᵥ p.shear) * (σ * (b / ρ) * u) + σ * ∑ j, F i j * r j := by
      rw [hw₁]
      ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have h₁ : |-(F i ⬝ᵥ p.shear) * (σ * (b / ρ) * u)| ≤ 4 * (B * Λ) * N := by
      rw [abs_mul, abs_neg]
      refine mul_le_mul (hdot i) ?_ (abs_nonneg _) (by positivity)
      rw [abs_mul]
      have := mul_le_mul hσb hu (abs_nonneg _) (by norm_num)
      linarith only [this]
    have h₂ : |σ * ∑ j, F i j * r j| ≤ 4 * (B * ((ε ^ 2)⁻¹ * N)) := by
      rw [abs_mul]
      exact (mul_le_mul hσ (hsum i) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h₃ : 4 * (B * Λ) * N ≤ 4 * (B * ((ε ^ 2)⁻¹ * N) * (1 + Λ)) := by
      have h₄ := mul_le_mul_of_nonneg_right hBN1 hΛ₀
      linarith only [h₄, hBN0, mul_add (B * ((ε ^ 2)⁻¹ * N)) 1 Λ, mul_right_comm B N Λ]
    have h₅ : B * ((ε ^ 2)⁻¹ * N) ≤ B * ((ε ^ 2)⁻¹ * N) * (1 + Λ) :=
      le_mul_of_one_le_right hBN0 (by linarith only [hΛ₀])
    rw [hBN] at h₃ h₅
    simp only [T]
    linarith only [h₁, h₂, h₃, h₅, mul_nonneg (mul_nonneg (inv_nonneg.mpr (pow_pos hε 3).le)
      (sq_nonneg (1 + Λ))) hN]
  have hjet : finiteAcousticPointJet mode ε 0 p - p.prevFirst =
      (σ * (2 * w 0), σ * w 1, σ * w 2, σ * w 3) := by
    have h : finiteAcousticPointJet mode ε 0 p = p.prevFirst + (σ * p.undoShift) •
        acousticOuterShiftFirst 0 (p.2 0) (2 * w 0, w 1, w 2, w 3) := rfl
    rw [h, add_sub_cancel_left, hshift, mul_one]
    simp only [acousticOuterShiftFirst, zero_mul, sub_zero]
    rfl
  rw [hjet]
  have hT₀ : 0 ≤ T := (abs_nonneg _).trans (hn₁ 0)
  refine max_le ?_ (max_le (hn₁ 0) (max_le (hn₁ 1) (hn₁ 2)))
  change |σ * (2 * w 0)| ≤ T
  have h₂ : σ * (2 * w 0) = 2 * (σ * w 0) := by ring
  rw [h₂, abs_mul, abs_two]
  linarith only [hn₀, hNB, hBN1, hT, hBN0]

variable {ε α L c₀ C₀ A ς ς' ϱ : ℝ} {Ω : ℝ × ℝ}

/-- Section 6.2: the bounds of a graph with a gap pass to a graph with a close first jet in some
orthonormal frame. -/
theorem DampingBudget.of_first_close {F₁ F₂ : P → ℝ} {θ : ℝ × ℝ} {κ : ℝ} {y : UnitSphere}
    (hα : 0 ≤ α) (hα₁ : α ≤ 1) (h : DampingBudget ε α L c₀ C₀ A ς Ω F₂ θ κ y)
    (h₁ : DifferentiableAt ℝ F₁ (κ, θ, (y : Space)))
    (h₂ : DifferentiableAt ℝ F₂ (κ, θ, (y : Space)))
    {e : OrthonormalBasis (Fin 3) ℝ Space} (he : e 0 = (y : Space))
    (hd : ‖acousticOuterFirst (scaledAcousticGraphJet (nullSphereRadius (α * L))
        (fun s ↦ F₁ (dampingOrbit ε Ω θ s)) 0 κ y e) -
      acousticOuterFirst (scaledAcousticGraphJet (nullSphereRadius (α * L))
        (fun s ↦ F₂ (dampingOrbit ε Ω θ s)) 0 κ y e)‖ ≤ ϱ) (hϱ : ς' + 2 * ϱ ≤ ς) :
    DampingBudget ε α L c₀ C₀ A ς' Ω F₁ θ κ y := by
  let J := nullSphereRadius (α * L)
  let G₁ : Chart → ℝ := fun s ↦ F₁ (dampingOrbit ε Ω θ s)
  let G₂ : Chart → ℝ := fun s ↦ F₂ (dampingOrbit ε Ω θ s)
  let j₁ := scaledAcousticGraphJet J G₁ 0 κ y e
  let j₂ := scaledAcousticGraphJet J G₂ 0 κ y e
  have hϱ0 : 0 ≤ ϱ := (norm_nonneg _).trans hd
  have hG {F : P → ℝ} (hF : DifferentiableAt ℝ F (κ, θ, (y : Space))) :
      DifferentiableAt ℝ (fun s ↦ F (dampingOrbit ε Ω θ s)) ((0, κ, (y : Space)) : Chart) := by
    have hs : ContDiff ℝ ∞ (dampingOrbit ε Ω θ) := contDiff_dampingOrbit ε Ω θ
    refine DifferentiableAt.comp (g := F) _ ?_ (hs.differentiable (by simp) _)
    rw [dampingOrbit_zero]
    exact hF
  have hR : |j₁.R - j₂.R| ≤ ϱ := (norm_fst_le _).trans hd
  have hs := (norm_snd_le _).trans hd
  have hGa : |j₁.Ga - j₂.Ga| ≤ ϱ := (norm_fst_le _).trans hs
  have hs' := (norm_snd_le _).trans hs
  have hG₁ : |j₁.G₁ - j₂.G₁| ≤ ϱ := (norm_fst_le _).trans hs'
  have hG₂ : |j₁.G₂ - j₂.G₂| ≤ ϱ := (norm_snd_le _).trans hs'
  have a₁ : phaseGraphAngularGradient J G₁ 0 κ y = j₁.G₁ • e 1 + j₁.G₂ • e 2 :=
    graphJet_grad_coordinates he (hG h₁)
  have a₂ : phaseGraphAngularGradient J G₂ 0 κ y = j₂.G₁ • e 1 + j₂.G₂ • e 2 :=
    graphJet_grad_coordinates he (hG h₂)
  have hang : ‖phaseGraphAngularGradient J G₁ 0 κ y‖ ≤
      ‖phaseGraphAngularGradient J G₂ 0 κ y‖ + 2 * ϱ := by
    have hsplit : phaseGraphAngularGradient J G₁ 0 κ y = phaseGraphAngularGradient J G₂ 0 κ y +
        ((j₁.G₁ - j₂.G₁) • e 1 + (j₁.G₂ - j₂.G₂) • e 2) := by
      rw [a₁, a₂, sub_smul, sub_smul]
      abel
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, e.orthonormal.norm_eq_one, e.orthonormal.norm_eq_one, mul_one,
      mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
    linarith only [hG₁, hG₂]
  obtain ⟨b₁, b₂, b₃, b₄⟩ := h
  have hr := abs_le.mp hR
  refine ⟨?_, ?_, ?_, ?_⟩
  · change c₀ / max 1 κ + ς' ≤ j₁.R
    change c₀ / max 1 κ + ς ≤ j₂.R at b₁
    linarith only [b₁, hr.1, hϱ, hϱ0]
  · change j₁.R + ς' ≤ C₀ / max 1 κ
    change j₂.R + ς ≤ C₀ / max 1 κ at b₂
    linarith only [b₂, hr.2, hϱ, hϱ0]
  · change ‖phaseGraphAngularGradient J G₁ 0 κ y‖ + ς' ≤ A
    change ‖phaseGraphAngularGradient J G₂ 0 κ y‖ + ς ≤ A at b₃
    linarith only [b₃, hang, hϱ]
  · change α * |j₁.Ga| + ς' ≤ 1 / 2
    change α * |j₂.Ga| + ς ≤ 1 / 2 at b₄
    have h' : |j₁.Ga| ≤ |j₂.Ga| + ϱ := by
      have := abs_sub_abs_le_abs_sub j₁.Ga j₂.Ga
      linarith only [this, hGa]
    have h'' := mul_le_mul_of_nonneg_left h' hα
    have h₃ : α * ϱ ≤ ϱ := mul_le_of_le_one_left hϱ0 hα₁
    linarith only [b₄, h'', h₃, hϱ, hϱ0, mul_add α |j₂.Ga| ϱ]

end NLW
