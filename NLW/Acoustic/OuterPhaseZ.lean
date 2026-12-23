module

public import NLW.Acoustic.OuterPhaseMain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The primitive of the leading waves

Theorem 2, (2.11) (Section 6.4). On the inward side the primitive is `-ε κ² Σ (sᵢ / nᵢ) qᵢ` and on
the outgoing side `-ε κ Σ (μᵢ / nᵢ) qᵢ`, where `sᵢ = λᵢ(1)` and `μᵢ = λᵢ(κ)` in the notation (4.3).
In terms of the leading primitive `ε² Σ Φᵢ` of the phase, with radial frequencies `mᵢ` and slopes
`nᵢ`, both have the form `ε Σ Ψᵢ(q, ϑᵢ(q))` with `∂_ϑ Ψᵢ nᵢ = 2 σ ∂_ϑ² Φᵢ mᵢ²`, where `σ = κ²` or `σ
= κ`. This relation is assumed (`OuterPhasePrimitiveTerm.relation`). The derivative in the slow time
is then, up to a small error, the oscillating part of `1 + κ R_κ / R`.
-/

public section

noncomputable section

open Filter Set
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

local notation "Profile" => ℝ × ℝ × Space

variable {ι : Type*} {J ε η g₁ g₂ κ K M σ : ℝ} {s : Finset ι} {Z F : Profile → ℝ} {n : UnitSphere}
  {Ψ : ι → Profile × ℝ → ℝ} {ϑ : ι → Profile → ℝ} {w : ι → OuterPhaseWave}

/-- Bounds at a point for one term `Ψ(q, ϑ(q))` of the primitive: its value is at most `A`, its slow
derivatives are at most `K`, and its derivative in the phase times the derivatives of `ε ϑ` in `κ` and
on the sphere of radius `J` is at most `B`. The wave `w` has the entries of the phase of this term. -/
structure OuterPhasePrimitiveTerm (J ε K A B σ : ℝ) (Ψ : Profile × ℝ → ℝ) (ϑ : Profile → ℝ)
    (w : OuterPhaseWave) (p : Profile) : Prop where
  profile : DifferentiableAt ℝ Ψ (p, ϑ p)
  phase : DifferentiableAt ℝ ϑ p
  phase_eq : ∀ (t r : ℝ) (v : Space), w.phase t r v = ε * fderiv ℝ ϑ p (t, r, J⁻¹ • v)
  size : |Ψ (p, ϑ p)| ≤ A
  slow : ∀ (t r : ℝ) (v : Space),
    |fderiv ℝ Ψ (p, ϑ p) ((t, r, J⁻¹ • v), 0)| ≤ K * (|t| + |r| + ‖v‖)
  fast : ∀ (r : ℝ) (v : Space), |fderiv ℝ Ψ (p, ϑ p) (0, 1) * w.phase 0 r v| ≤ B * (|r| + ‖v‖)
  /-- The relation of the primitive to the second derivative of the phase. -/
  relation : fderiv ℝ Ψ (p, ϑ p) (0, 1) * w.phase 1 0 0 =
    2 * σ * (w.second * (w.phase 0 1 0 * w.phase 0 1 0))

/-- The bounds of the primitive `ε Σ Ψᵢ(q, ϑᵢ(q))` at a point, for `ε > 0`, `M > 0`, `A, B, K ≥ 0` and at most
`4 M` terms with values at most `A / M` and radial and spatial derivatives at most `B / M`: its value is at most `4 A ε`, the sum of
its radial derivative and of its gradient on the sphere of radius `J` is at most `8 B` up to `8 ε M K`,
and its derivative in `a` is the oscillating part of `1 + κ R_κ / R` up to `4 ε M K`. -/
theorem outerPhase_primitive_bounds {A B : ℝ} (hε : 0 < ε) (hM : 0 < M) (hK : 0 ≤ K) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hcard : (s.card : ℝ) ≤ 4 * M)
    (h : ∀ i ∈ s, OuterPhasePrimitiveTerm J ε K (A / M) (B / M) σ (Ψ i) (ϑ i) (w i) (0, κ, (n : Space)))
    (hZ : Z =ᶠ[𝓝 (0, κ, (n : Space))] fun q ↦ ∑ i ∈ s, ε * outerPhaseProfile (Ψ i) (ϑ i) q) :
    |Z (0, κ, (n : Space))| ≤ 4 * A * ε ∧
      |fderiv ℝ Z (0, κ, (n : Space)) (0, 1, 0)| + ‖phaseGraphAngularGradient J Z 0 κ n‖ ≤
        8 * B + 8 * ε * M * K ∧
      |fderiv ℝ Z (0, κ, (n : Space)) (1, 0, 0) -
        2 * σ * ∑ i ∈ s, (w i).second * ((w i).phase 0 1 0 * (w i).phase 0 1 0)| ≤ 4 * ε * M * K := by
  set p : Profile := (0, κ, (n : Space)) with hp
  have hsum {f : ι → ℝ} {b : ℝ} (hb : 0 ≤ b) (hf : ∀ i ∈ s, |f i| ≤ b) : |∑ i ∈ s, f i| ≤ 4 * M * b := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hf).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard hb
  have hterm (i : ι) (hi : i ∈ s) : HasFDerivAt (fun q ↦ ε * outerPhaseProfile (Ψ i) (ϑ i) q)
      (ε • fderiv ℝ (outerPhaseProfile (Ψ i) (ϑ i)) p) p :=
    (((h i hi).profile.comp p (differentiableAt_id.prodMk (h i hi).phase)).hasFDerivAt).const_mul ε
  have hd : HasFDerivAt Z (∑ i ∈ s, ε • fderiv ℝ (outerPhaseProfile (Ψ i) (ϑ i)) p) p :=
    (HasFDerivAt.fun_sum hterm).congr_of_eventuallyEq hZ
  have hD (t r : ℝ) (v : Space) : fderiv ℝ Z p (t, r, J⁻¹ • v) =
      ∑ i ∈ s, fderiv ℝ (Ψ i) (p, ϑ i p) (0, 1) * (w i).phase t r v +
        ∑ i ∈ s, ε * fderiv ℝ (Ψ i) (p, ϑ i p) ((t, r, J⁻¹ • v), 0) := by
    rw [hd.fderiv, sum_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    change ε * fderiv ℝ (outerPhaseProfile (Ψ i) (ϑ i)) p (t, r, J⁻¹ • v) = _
    rw [fderiv_outerPhaseProfile (h i hi).profile (h i hi).phase, (h i hi).phase_eq]
    ring
  have hslow (t r : ℝ) (v : Space) :
      |∑ i ∈ s, ε * fderiv ℝ (Ψ i) (p, ϑ i p) ((t, r, J⁻¹ • v), 0)| ≤
        4 * ε * M * K * (|t| + |r| + ‖v‖) := by
    refine (hsum (b := ε * (K * (|t| + |r| + ‖v‖))) (by positivity) fun i hi ↦ ?_).trans_eq (by ring)
    rw [abs_mul, abs_of_pos hε]
    exact mul_le_mul_of_nonneg_left ((h i hi).slow t r v) hε.le
  have hfast (r : ℝ) (v : Space) : |fderiv ℝ Z p (0, r, J⁻¹ • v)| ≤
      (4 * B + 4 * ε * M * K) * (|r| + ‖v‖) := by
    rw [hD]
    have h₁ : |∑ i ∈ s, fderiv ℝ (Ψ i) (p, ϑ i p) (0, 1) * (w i).phase 0 r v| ≤ 4 * B * (|r| + ‖v‖) := by
      refine (hsum (b := B / M * (|r| + ‖v‖)) (by positivity) fun i hi ↦ (h i hi).fast r v).trans_eq ?_
      field_simp
    have h₂ := hslow 0 r v
    rw [abs_zero, zero_add] at h₂
    refine (abs_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq ?_)
    ring
  have hK' : 0 ≤ 4 * ε * M * K := by positivity
  refine ⟨?_, ?_, ?_⟩
  · rw [hZ.eq_of_nhds]
    refine (hsum (b := ε * (A / M)) (by positivity) fun i hi ↦ ?_).trans_eq (by field_simp)
    rw [abs_mul, abs_of_pos hε]
    exact mul_le_mul_of_nonneg_left (h i hi).size hε.le
  · have h₁ := hfast 1 0
    simp only [smul_zero, abs_one, norm_zero, add_zero, mul_one] at h₁
    have h₂ : ‖phaseGraphAngularGradient J Z 0 κ n‖ ≤ 4 * B + 4 * ε * M * K := by
      refine norm_phaseGraphAngularGradient_le_of_tangent (by positivity) hd.differentiableAt fun v _ ↦ ?_
      have h₃ := hfast 0 v
      rwa [abs_zero, zero_add] at h₃
    linarith only [h₁, h₂]
  · have h₁ := hslow 1 0 0
    have h₂ := hD 1 0 0
    simp only [smul_zero, abs_one, abs_zero, norm_zero, add_zero, mul_one] at h₁ h₂
    have h₃ : ∑ i ∈ s, fderiv ℝ (Ψ i) (p, ϑ i p) (0, 1) * (w i).phase 1 0 0 =
        2 * σ * ∑ i ∈ s, (w i).second * ((w i).phase 0 1 0 * (w i).phase 0 1 0) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i hi ↦ (h i hi).relation
    rw [h₂, h₃, add_sub_cancel_left]
    exact h₁

end NLW
