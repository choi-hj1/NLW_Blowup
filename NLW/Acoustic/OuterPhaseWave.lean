module

public import NLW.Acoustic.OuterPhaseJet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The sizes of the derivatives of a sum of waves

The proof of Theorem 2 (Section 6.4). Near a point the profile is `g(κ) + ε² Σ Φᵢ(ψᵢ / ε)` up to
small errors, with at most `4 M` waves. The derivative of the phase `ψᵢ` is bounded in `a`, of size
`Λ` on the sphere and at most `Λ²` in `κ`, and the first two derivatives of `Φᵢ` are at most `ρᵢ`,
with `ρᵢ ≲ Λ^(-7/2) / M` and `|∂_κ ψᵢ| ρᵢ ≲ Λ^(-2) / M`. The last two bounds are assumed in
`OuterPhaseWaveSize`, with a factor `δ`. `OuterPhaseSizes` obtains them from hypotheses of the form
(3.28) for the inward waves and (4.6) for the outgoing ones. The estimates of this file have
constants which depend only on `c`.
-/

public section

noncomputable section

open Set
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

local notation "Profile" => ℝ × ℝ × Space

/-- The derivatives of one wave at a point: those of the phase in `a`, in `κ` and on the sphere
of radius `J`, and the first two derivatives of the profile in the phase. -/
structure OuterPhaseWave where
  slope : ℝ
  radial : ℝ
  space : Space
  first : ℝ
  second : ℝ

/-- The derivative of the phase in the direction `(t, r, v)`, with `v` tangent to the sphere of
radius `J`. -/
@[expose] def OuterPhaseWave.phase (w : OuterPhaseWave) (t r : ℝ) (v : Space) : ℝ :=
  w.slope * t + w.radial * r + ⟪w.space, v⟫_ℝ

variable {ι : Type*}

/-- The sizes of the waves, with the constant `c`, the scale `Λ`, the number `M` and the factor
`δ`, which is `1` near `κ = 1` and small for `κ ≥ 2`. -/
structure OuterPhaseWaveSize (c Λ M δ : ℝ) (s : Finset ι) (w : ι → OuterPhaseWave) : Prop where
  card : (s.card : ℝ) ≤ 4 * M
  slope : ∀ i ∈ s, |(w i).slope| ≤ c
  radial : ∀ i ∈ s, |(w i).radial| ≤ c * Λ ^ 2
  space : ∀ i ∈ s, ‖(w i).space‖ ≤ c * Λ
  amplitude : ∀ i ∈ s, max |(w i).first| |(w i).second| ≤ c * δ / (Λ ^ (7 / 2 : ℝ) * M)
  velocity : ∀ i ∈ s, |(w i).radial| * max |(w i).first| |(w i).second| ≤ c * δ / (Λ ^ 2 * M)

/-- The first two derivatives of the profile `G` at the point `(0, κ, n)` are, up to `η`, those of
a radial function with derivatives `g₁`, `g₂` and of the waves `w`. Directions on the sphere are
measured at radius `J`, and its second derivatives are covariant, so that only the values
of `G` on the unit sphere enter. -/
structure OuterPhaseLeading (J ε η g₁ g₂ : ℝ) (s : Finset ι) (w : ι → OuterPhaseWave)
    (G : Profile → ℝ) (κ : ℝ) (n : UnitSphere) : Prop where
  regular : ContDiffAt ℝ 2 G (0, κ, (n : Space))
  radial_first : |fderiv ℝ G (0, κ, (n : Space)) (0, 1, 0) - g₁| ≤ η
  slow_first : ∀ (t : ℝ) (v : Space), ⟪(n : Space), v⟫_ℝ = 0 →
    |fderiv ℝ G (0, κ, (n : Space)) (t, 0, J⁻¹ • v) -
      ε * ∑ i ∈ s, (w i).first * (w i).phase t 0 v| ≤ ε * η * (|t| + ‖v‖)
  second : ∀ (t r t' r' : ℝ) (v : Space), ⟪(n : Space), v⟫_ℝ = 0 →
    |outerPhaseSecond G (0, κ, (n : Space)) (t, r, J⁻¹ • v) (t', r', 0) -
      (g₂ * r * r' + ∑ i ∈ s, (w i).second * ((w i).phase t r v * (w i).phase t' r' 0))| ≤
        η * (|t| + |r| + ‖v‖) * (|t'| + |r'|)
  hessian : ∀ Y e : Space, ⟪(n : Space), Y⟫_ℝ = 0 → ⟪(n : Space), e⟫_ℝ = 0 →
    |⟪rayGeomHess J G 0 κ n Y, e⟫_ℝ -
      ∑ i ∈ s, (w i).second * ((w i).phase 0 0 Y * (w i).phase 0 0 e)| ≤ η * (‖Y‖ * ‖e‖)

private theorem abs_sum_le {s : Finset ι} {f : ι → ℝ} {M b : ℝ} (hM : 0 < M) (hb : 0 ≤ b)
    (hs : (s.card : ℝ) ≤ 4 * M) (h : ∀ i ∈ s, |f i| ≤ b / M) : |∑ i ∈ s, f i| ≤ 4 * b := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  calc (s.card : ℝ) * (b / M) ≤ 4 * M * (b / M) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by field_simp

namespace OuterPhaseWaveSize

variable {c Λ M δ : ℝ} {s : Finset ι} {w : ι → OuterPhaseWave}

/-- The first derivatives of the waves in `a` and on the sphere. -/
theorem first_le (h : OuterPhaseWaveSize c Λ M δ s w) (hc : 0 ≤ c) (hΛ : 1 ≤ Λ) (hM : 0 < M)
    (hδ : 0 ≤ δ) (v : Space) :
    |∑ i ∈ s, (w i).first * (w i).phase 1 0 0| ≤ 4 * (c ^ 2 * δ / Λ ^ (7 / 2 : ℝ)) ∧
      |∑ i ∈ s, (w i).first * (w i).phase 0 0 v| ≤ 4 * (c ^ 2 * δ / Λ ^ (5 / 2 : ℝ) * ‖v‖) := by
  have hΛ₀ : 0 < Λ := one_pos.trans_le hΛ
  have hp : 0 < Λ ^ (7 / 2 : ℝ) := Real.rpow_pos_of_pos hΛ₀ _
  have hp' : Λ ^ (7 / 2 : ℝ) = Λ ^ (5 / 2 : ℝ) * Λ := by
    rw [← Real.rpow_add_one hΛ₀.ne']
    norm_num
  have hp₂ : 0 < Λ ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos hΛ₀ _
  constructor
  · refine abs_sum_le hM (by positivity) h.card fun i hi ↦ ?_
    have h₁ := (le_max_left _ _).trans (h.amplitude i hi)
    have h₂ : (w i).phase 1 0 0 = (w i).slope := by simp [OuterPhaseWave.phase]
    rw [h₂, abs_mul]
    refine (mul_le_mul h₁ (h.slope i hi) (abs_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  · refine abs_sum_le hM (by positivity) h.card fun i hi ↦ ?_
    have h₁ := (le_max_left _ _).trans (h.amplitude i hi)
    have h₂ : (w i).phase 0 0 v = ⟪(w i).space, v⟫_ℝ := by simp [OuterPhaseWave.phase]
    have h₃ : |⟪(w i).space, v⟫_ℝ| ≤ c * Λ * ‖v‖ := (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (h.space i hi) (norm_nonneg v))
    rw [h₂, abs_mul]
    refine (mul_le_mul h₁ h₃ (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [hp']
    field_simp

/-- The second derivatives of the waves in `a` and on the sphere. -/
theorem second_le (h : OuterPhaseWaveSize c Λ M δ s w) (hc : 0 ≤ c) (hΛ : 1 ≤ Λ) (hM : 0 < M)
    (hδ : 0 ≤ δ) (v v' : Space) :
    |∑ i ∈ s, (w i).second * ((w i).phase 1 0 0 * (w i).phase 1 0 0)| ≤
        4 * (c ^ 3 * δ / Λ ^ (7 / 2 : ℝ)) ∧
      |∑ i ∈ s, (w i).second * ((w i).phase 0 0 v * (w i).phase 1 0 0)| ≤
        4 * (c ^ 3 * δ / Λ ^ (5 / 2 : ℝ) * ‖v‖) ∧
      |∑ i ∈ s, (w i).second * ((w i).phase 0 0 v * (w i).phase 0 0 v')| ≤
        4 * (c ^ 3 * δ / Λ ^ (3 / 2 : ℝ) * (‖v‖ * ‖v'‖)) := by
  have hΛ₀ : 0 < Λ := one_pos.trans_le hΛ
  have hp₂ : 0 < Λ ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos hΛ₀ _
  have hp₃ : 0 < Λ ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hΛ₀ _
  have hp : 0 < Λ ^ (7 / 2 : ℝ) := Real.rpow_pos_of_pos hΛ₀ _
  have hp' : Λ ^ (7 / 2 : ℝ) = Λ ^ (5 / 2 : ℝ) * Λ := by
    rw [← Real.rpow_add_one hΛ₀.ne']
    norm_num
  have hp'' : Λ ^ (5 / 2 : ℝ) = Λ ^ (3 / 2 : ℝ) * Λ := by
    rw [← Real.rpow_add_one hΛ₀.ne']
    norm_num
  have h₂ (i : ι) : (w i).phase 1 0 0 = (w i).slope := by simp [OuterPhaseWave.phase]
  have h₃ (i : ι) (hi : i ∈ s) (v : Space) : |(w i).phase 0 0 v| ≤ c * Λ * ‖v‖ := by
    have h₄ : (w i).phase 0 0 v = ⟪(w i).space, v⟫_ℝ := by simp [OuterPhaseWave.phase]
    rw [h₄]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (h.space i hi) (norm_nonneg v))
  have h₁ (i : ι) (hi : i ∈ s) := (le_max_right _ _).trans (h.amplitude i hi)
  refine ⟨abs_sum_le hM (by positivity) h.card fun i hi ↦ ?_,
    abs_sum_le hM (by positivity) h.card fun i hi ↦ ?_,
    abs_sum_le hM (by positivity) h.card fun i hi ↦ ?_⟩
  · rw [h₂, abs_mul, abs_mul]
    refine (mul_le_mul (h₁ i hi) (mul_le_mul (h.slope i hi) (h.slope i hi) (abs_nonneg _) hc)
      (by positivity) (by positivity)).trans_eq ?_
    field_simp
  · rw [h₂, abs_mul, abs_mul]
    refine (mul_le_mul (h₁ i hi) (mul_le_mul (h₃ i hi v) (h.slope i hi) (abs_nonneg _)
      (by positivity)) (by positivity) (by positivity)).trans_eq ?_
    rw [hp']
    field_simp
  · rw [abs_mul, abs_mul]
    refine (mul_le_mul (h₁ i hi) (mul_le_mul (h₃ i hi v) (h₃ i hi v') (abs_nonneg _)
      (by positivity)) (by positivity) (by positivity)).trans_eq ?_
    rw [hp', hp'']
    field_simp

/-- The derivatives of the velocity of the waves. -/
theorem radial_le (h : OuterPhaseWaveSize c Λ M δ s w) (hc : 0 ≤ c) (hΛ : 1 ≤ Λ) (hM : 0 < M)
    (hδ : 0 ≤ δ) (v : Space) :
    |∑ i ∈ s, (w i).second * ((w i).phase 0 1 0 * (w i).phase 0 1 0)| ≤ 4 * (c ^ 2 * δ) ∧
      |∑ i ∈ s, (w i).second * ((w i).phase 1 0 0 * (w i).phase 0 1 0)| ≤
        4 * (c ^ 2 * δ / Λ ^ 2) ∧
      |∑ i ∈ s, (w i).second * ((w i).phase 0 0 v * (w i).phase 0 1 0)| ≤
        4 * (c ^ 2 * δ / Λ * ‖v‖) := by
  have hΛ₀ : 0 < Λ := one_pos.trans_le hΛ
  have h₂ (i : ι) : (w i).phase 1 0 0 = (w i).slope := by simp [OuterPhaseWave.phase]
  have h₂' (i : ι) : (w i).phase 0 1 0 = (w i).radial := by simp [OuterPhaseWave.phase]
  have h₃ (i : ι) (hi : i ∈ s) (v : Space) : |(w i).phase 0 0 v| ≤ c * Λ * ‖v‖ := by
    have h₄ : (w i).phase 0 0 v = ⟪(w i).space, v⟫_ℝ := by simp [OuterPhaseWave.phase]
    rw [h₄]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (h.space i hi) (norm_nonneg v))
  have h₁ (i : ι) (hi : i ∈ s) : |(w i).radial| * |(w i).second| ≤ c * δ / (Λ ^ 2 * M) :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg _)).trans (h.velocity i hi)
  have key (i : ι) (hi : i ∈ s) {x b : ℝ} (hx : |x| ≤ b) (hb : 0 ≤ b) :
      |(w i).second * (x * (w i).phase 0 1 0)| ≤ b * (c * δ / (Λ ^ 2 * M)) := by
    rw [h₂', abs_mul, abs_mul]
    calc _ = |x| * (|(w i).radial| * |(w i).second|) := by ring
      _ ≤ _ := mul_le_mul hx (h₁ i hi) (by positivity) hb
  refine ⟨abs_sum_le hM (by positivity) h.card fun i hi ↦ ?_,
    abs_sum_le hM (by positivity) h.card fun i hi ↦ ?_,
    abs_sum_le hM (by positivity) h.card fun i hi ↦ ?_⟩
  · refine (key i hi (h₂' i ▸ h.radial i hi) (by positivity)).trans_eq ?_
    field_simp
  · refine (key i hi (h₂ i ▸ h.slope i hi) hc).trans_eq ?_
    field_simp
  · refine (key i hi (h₃ i hi v) (by positivity)).trans_eq ?_
    field_simp

end OuterPhaseWaveSize

end NLW
