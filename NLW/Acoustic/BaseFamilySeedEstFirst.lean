module

public import NLW.Acoustic.BaseFamilySeedCoreAssembly
public import NLW.Acoustic.BaseFamilySeedEstLocal
import NLW.Acoustic.BaseFamilySeedInputsField
import NLW.Radial.JoinedWeightedAveragePairing
import NLW.Radial.LogDerivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The estimates on the smooth core from local weighted norms

Sections 5.1 and 6.1. The first derivative at a point in the hyperbolic chart recentered there
bounds the hyperbolic gradient, the clock derivative, and the first jet in the null chart. The
change to the null chart costs only a bounded factor and the size of the rescaled clock. With the
local Sobolev embedding, the estimates on the smooth core follow from bounds of the local square
integrals by the localized norms.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology RealInnerProductSpace

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "ST" => ℝ × Space
local notation "Slow" => Angles × Space
local notation "Chart" => ℝ × ℝ × Space
local notation "Cover" => Angles × ℝ × Space
local notation "Torus[" L₁ "," L₂ "]" => (AddCircle L₁ × AddCircle L₂)

section Pointwise

/-- The spatial gradient of a field of the angles and the hyperboloid
coordinate. -/
@[expose] def seedSpatialGradient (f : Slow → ℝ) (θ : Angles) (x : Space) : Space :=
  (InnerProductSpace.toDual ℝ Space).symm
    ((fderiv ℝ f (θ, x)).comp (ContinuousLinearMap.inr ℝ Angles Space))

theorem inner_seedSpatialGradient (f : Slow → ℝ) (θ : Angles) (x w : Space) :
    ⟪seedSpatialGradient f θ x, w⟫ = fderiv ℝ f (θ, x) (0, w) :=
  InnerProductSpace.toDual_symm_apply

/-- The first derivative in the chart recentered at `x` bounds the hyperbolic dual norm of the
gradient and the derivatives in the angles (Section 5.1). -/
theorem seedHyperbolicJet_one_bounds {f : Slow → ℝ} {θ : Angles} {x : Space}
    (hf : ContDiff ℝ 1 f) :
    ‖hyperboloidDualVector x (seedSpatialGradient f θ x)‖ ≤ ‖seedHyperbolicJet 1 f θ x‖ ∧
      ∀ v : Angles, |fderiv ℝ f (θ, x) (v, 0)| ≤ ‖seedHyperbolicJet 1 f θ x‖ * ‖v‖ := by
  let g := seedBoostField x f
  have hg : DifferentiableAt ℝ g (θ, 0) :=
    (contDiff_seedBoostField x (by simp) hf).differentiable one_ne_zero _
  have hfd : DifferentiableAt ℝ f (θ, x) := hf.differentiable one_ne_zero _
  have hN : ‖seedHyperbolicJet 1 f θ x‖ = ‖fderiv ℝ g (θ, 0)‖ := norm_iteratedFDeriv_one g
  rw [hN]
  -- The derivative in a spatial direction.
  have hsp (u : Space) : fderiv ℝ g (θ, 0) (0, u) = fderiv ℝ f (θ, x)
      (0, u + (⟪u, x⟫ / (1 + joinedHyperboloidTime x)) • x) := by
    have hl : HasDerivAt (fun t : ℝ ↦ ((θ, t • u) : Slow)) (0, u) 0 := by
      have h := (hasDerivAt_const (0 : ℝ) θ).prodMk ((hasDerivAt_id' (0 : ℝ)).smul_const u)
      simpa only [one_smul] using h
    have h1 := hg.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
    have h2 := hfd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) θ).prodMk (hasDerivAt_joinedHyperboloidBoost_centered_line x u))
      (by rw [zero_smul, seedLocal_boost_pole])
    exact h1.unique h2
  have han (v : Angles) : fderiv ℝ g (θ, 0) (v, 0) = fderiv ℝ f (θ, x) (v, 0) := by
    have hl (z : Space) : HasDerivAt (fun t : ℝ ↦ ((θ + t • v, z) : Slow)) (v, 0) 0 := by
      have h := (((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add θ).prodMk
        (hasDerivAt_const (0 : ℝ) z)
      simpa only [one_smul] using h
    have h1 := hg.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hl 0) (by simp)
    have h2 := hfd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hl x) (by simp)
    have he : g ∘ (fun t : ℝ ↦ ((θ + t • v, (0 : Space)) : Slow)) =
        f ∘ fun t : ℝ ↦ ((θ + t • v, x) : Slow) := by
      funext t
      change f (θ + t • v, joinedHyperboloidBoost 0 (-x)) = _
      rw [seedLocal_boost_pole]
      rfl
    rw [he] at h1
    exact h1.unique h2
  constructor
  · let G := seedSpatialGradient f θ x
    let T := joinedHyperboloidTime x
    have hT : 0 < T := Real.sqrt_pos.2 (by positivity)
    have hT2 : T ^ 2 = 1 + ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)
    let w : Space := G + (⟪G, x⟫ / (1 + T)) • x
    have hw : ‖w‖ ^ 2 = ‖hyperboloidDualVector x G‖ ^ 2 := by
      rw [norm_hyperboloidDualVector_sq, norm_add_sq_real, real_inner_smul_right, norm_smul,
        mul_pow, Real.norm_eq_abs, sq_abs, show ‖x‖ ^ 2 = T ^ 2 - 1 by linarith only [hT2]]
      field_simp
      ring
    have hww : ‖w‖ = ‖hyperboloidDualVector x G‖ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hw
    have hD : fderiv ℝ g (θ, 0) (0, w) = ‖w‖ ^ 2 := by
      have h1 : ⟪w, w⟫ = ⟪G, w⟫ + ⟪G, x⟫ / (1 + T) * ⟪x, w⟫ := by
        change ⟪G + (⟪G, x⟫ / (1 + T)) • x, w⟫ = _
        rw [inner_add_left, real_inner_smul_left]
      rw [hsp, ← inner_seedSpatialGradient, ← real_inner_self_eq_norm_sq, h1]
      change ⟪G, w + (⟪w, x⟫ / (1 + T)) • x⟫ = _
      rw [inner_add_right, real_inner_smul_right, real_inner_comm x w]
      ring
    have hle : ‖w‖ ^ 2 ≤ ‖fderiv ℝ g (θ, 0)‖ * ‖w‖ := by
      rw [← hD]
      refine (le_abs_self _).trans (((fderiv ℝ g (θ, 0)).le_opNorm _).trans_eq ?_)
      rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg _)]
    change ‖hyperboloidDualVector x G‖ ≤ _
    rw [← hww]
    rcases (norm_nonneg w).eq_or_lt with h | h
    · rw [← h]; exact norm_nonneg _
    · rw [sq] at hle
      exact le_of_mul_le_mul_right hle h
  · intro v
    rw [← han]
    refine ((fderiv ℝ g (θ, 0)).le_opNorm _).trans_eq ?_
    rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]

/-- The physical radius at null height `κ ≥ 1/2` is at most four times the
reference radius of the null sphere. -/
theorem sinh_radialXi_le_four_mul_nullSphereRadius {α L κ : ℝ} (hα : 0 < α) (hL : 0 < L)
    (hαL : α * L ≤ 1 / 2) (hκ : 1 / 2 ≤ κ) :
    Real.sinh (radialXi α L κ) ≤ 4 * nullSphereRadius (α * L) := by
  have hκ₀ : 0 < κ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hκ
  have hp : 0 < α * L := mul_pos hα hL
  let s := Real.sqrt (α * L)
  have hs : 0 < s := Real.sqrt_pos.2 hp
  have hk : 1 / 2 ≤ Real.sqrt κ := Real.le_sqrt_of_sq_le (by linarith only [hκ])
  have hk₀ : 0 < Real.sqrt κ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hk
  rw [sinh_radialXi_eq hα hL hκ₀, Real.sqrt_mul hp.le, nullSphereRadius]
  change (1 - α * L * κ) / (2 * (s * Real.sqrt κ)) ≤ 4 * ((1 - α * L) / (2 * s))
  have h1 : (1 - α * L * κ) / (2 * (s * Real.sqrt κ)) ≤ 1 / s := by
    rw [div_le_div_iff₀ (by positivity) hs]
    have h2 : 0 ≤ α * L * κ * s := by positivity
    have h3 : s * (1 / 2) ≤ s * Real.sqrt κ := mul_le_mul_of_nonneg_left hk hs.le
    linarith only [h2, h3]
  refine h1.trans ?_
  rw [mul_div_assoc', div_le_div_iff₀ hs (by positivity)]
  have h2 : s * (1 / 2) ≤ s * (1 - α * L) :=
    mul_le_mul_of_nonneg_left (by linarith only [hαL]) hs.le
  linarith only [h2]

/-- Section 5.1, the comparison of coordinates on the shell for first derivatives. For `κ ≥ 1/2` the
first jet in the null chart is bounded by the first derivative in the recentered hyperbolic chart.
The factor contains only the size of the rescaled clock. -/
theorem norm_acousticOuterFirst_seedInputsNullField_le {α L ε κ : ℝ} (hα : 0 < α) (hL : 0 < L)
    (hαL : α * L ≤ 1 / 2) (hκ : 1 / 2 ≤ κ) (hκ' : α * L * κ ≤ 1) (Ω : Angles) {f : Slow → ℝ}
    (hf : ContDiff ℝ 1 f) (θ : Angles) (y : UnitSphere) (e : OrthonormalBasis (Fin 3) ℝ Space)
    (he : e 0 = (y : Space)) :
    ‖acousticOuterFirst (scaledAcousticGraphJet (nullSphereRadius (α * L))
      (seedInputsNullField α L ε Ω f θ) 0 κ y e)‖ ≤
        (4 + ‖ε⁻¹ • Ω‖) * ‖seedHyperbolicJet 1 f θ
          (Real.sinh (radialXi α L κ) • (y : Space))‖ := by
  have hκ₀ : 0 < κ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hκ
  have hp : 0 < α * L := mul_pos hα hL
  let ξ := radialXi α L κ
  let s := Real.sinh ξ
  let x : Space := s • (y : Space)
  let N := ‖seedHyperbolicJet 1 f θ x‖
  let G := seedSpatialGradient f θ x
  let F := seedInputsNullField α L ε Ω f θ
  let q₀ : Chart := (0, κ, (y : Space))
  let J := nullSphereRadius (α * L)
  have hN : 0 ≤ N := norm_nonneg _
  have hy : ‖(y : Space)‖ = 1 := by rw [← he]; exact e.orthonormal.1 0
  obtain ⟨hdual, hang⟩ := seedHyperbolicJet_one_bounds (θ := θ) (x := x) hf
  have hs : 0 ≤ s := by
    change 0 ≤ Real.sinh (radialXi α L κ)
    rw [sinh_radialXi_eq hα hL hκ₀]
    exact div_nonneg (sub_nonneg.mpr hκ') (by positivity)
  have hJ : 0 < J := div_pos (by linarith only [hαL]) (mul_pos two_pos (Real.sqrt_pos.2 hp))
  have hsJ : J⁻¹ * s ≤ 4 := by
    rw [inv_mul_le_iff₀ hJ, mul_comm]
    exact sinh_radialXi_le_four_mul_nullSphereRadius hα hL hαL hκ
  have hsq : ‖G‖ ^ 2 + ⟪G, x⟫ ^ 2 ≤ N ^ 2 := by
    rw [← norm_hyperboloidDualVector_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hdual 2
  have hGN : ‖G‖ ≤ N := by
    refine (sq_le_sq₀ (norm_nonneg _) hN).mp ?_
    linarith only [hsq, sq_nonneg ⟪G, x⟫]
  have hrad : |Real.cosh ξ * ⟪G, (y : Space)⟫| ≤ N := by
    refine abs_le_of_sq_le_sq ?_ hN
    have h1 : ⟪G, (y : Space)⟫ ^ 2 ≤ ‖G‖ ^ 2 := by
      have h := abs_real_inner_le_norm G (y : Space)
      rw [hy, mul_one] at h
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
    have h2 : ⟪G, x⟫ = s * ⟪G, (y : Space)⟫ := real_inner_smul_right _ _ _
    have h3 : Real.cosh ξ ^ 2 = s ^ 2 + 1 := Real.cosh_sq ξ
    rw [h2] at hsq
    rw [mul_pow, h3]
    linarith only [hsq, h1]
  have hF : DifferentiableAt ℝ F q₀ :=
    (contDiffAt_seedInputsNullField hα hL Ω (by simp) hf θ hκ₀).differentiableAt one_ne_zero
  have hfd : DifferentiableAt ℝ f (θ, x) := hf.differentiable one_ne_zero _
  -- The three directional derivatives.
  have hD1 : fderiv ℝ F q₀ (0, 1, 0) = Real.cosh ξ * (-1 / (2 * κ)) * ⟪G, (y : Space)⟫ := by
    have hl : HasDerivAt (fun t : ℝ ↦ ((0, t, (y : Space)) : Chart)) (0, 1, 0) κ :=
      (hasDerivAt_const κ (0 : ℝ)).prodMk ((hasDerivAt_id κ).prodMk (hasDerivAt_const κ _))
    have h1 := hF.hasFDerivAt.comp_hasDerivAt_of_eq κ hl rfl
    have h2 := hfd.hasFDerivAt.comp_hasDerivAt_of_eq κ ((hasDerivAt_const κ θ).prodMk
      ((hasDerivAt_radial_xi hα hL hκ₀).sinh.smul_const (y : Space))) rfl
    have hfe : F ∘ (fun t : ℝ ↦ ((0, t, (y : Space)) : Chart)) =
        f ∘ fun t ↦ ((θ, Real.sinh (radialXi α L t) • (y : Space)) : Slow) := by
      funext t
      change f ((0 : ℝ) • (ε⁻¹ • Ω) + θ, _) = _
      rw [zero_smul, zero_add]
      rfl
    rw [hfe] at h1
    rw [h1.unique h2, ← inner_seedSpatialGradient, real_inner_smul_right]
  have hD2 : fderiv ℝ F q₀ (1, 0, 0) = fderiv ℝ f (θ, x) (ε⁻¹ • Ω, 0) := by
    have hl : HasDerivAt (fun t : ℝ ↦ ((t, κ, (y : Space)) : Chart)) (1, 0, 0) 0 :=
      (hasDerivAt_id 0).prodMk (hasDerivAt_const 0 _)
    have h1 := hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl rfl
    have h2 := hfd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      ((((hasDerivAt_id (0 : ℝ)).smul_const (ε⁻¹ • Ω)).add_const θ).prodMk (hasDerivAt_const 0 x))
      (by simp)
    rw [one_smul] at h2
    exact h1.unique h2
  have hD3 (w : Space) : fderiv ℝ F q₀ (0, 0, w) = s * ⟪G, w⟫ := by
    have hw : HasDerivAt (fun t : ℝ ↦ (y : Space) + t • w) w 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add (y : Space)
    have h1 := hF.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      ((hasDerivAt_const 0 (0 : ℝ)).prodMk ((hasDerivAt_const 0 κ).prodMk hw)) (by simp [q₀])
    have h2 := hfd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
      ((hasDerivAt_const 0 θ).prodMk (hw.const_smul s)) (by simp [x])
    have hfe : F ∘ (fun t : ℝ ↦ ((0, κ, (y : Space) + t • w) : Chart)) =
        f ∘ fun t ↦ ((θ, s • ((y : Space) + t • w)) : Slow) := by
      funext t
      change f ((0 : ℝ) • (ε⁻¹ • Ω) + θ, _) = _
      rw [zero_smul, zero_add]
      rfl
    rw [hfe] at h1
    rw [h1.unique h2, ← inner_seedSpatialGradient, real_inner_smul_right]
  have hm : 0 ≤ ‖ε⁻¹ • Ω‖ := norm_nonneg _
  have h4 : 4 * N ≤ (4 + ‖ε⁻¹ • Ω‖) * N :=
    mul_le_mul_of_nonneg_right (by linarith only [hm]) hN
  have b1 : |2 * fderiv ℝ F q₀ (0, 1, 0)| ≤ (4 + ‖ε⁻¹ • Ω‖) * N := by
    rw [hD1, show 2 * (Real.cosh ξ * (-1 / (2 * κ)) * ⟪G, (y : Space)⟫) =
      -((Real.cosh ξ * ⟪G, (y : Space)⟫) / κ) by field_simp, abs_neg, abs_div, abs_of_pos hκ₀,
      div_le_iff₀ hκ₀]
    have h5 : 4 * N * (1 / 2) ≤ (4 + ‖ε⁻¹ • Ω‖) * N * κ :=
      mul_le_mul h4 hκ (by norm_num) (by positivity)
    linarith only [hrad, h5, hN]
  have b2 : |fderiv ℝ F q₀ (1, 0, 0)| ≤ (4 + ‖ε⁻¹ • Ω‖) * N := by
    rw [hD2]
    refine (hang _).trans ?_
    change N * _ ≤ _
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith only) hN
  have b3 (i : Fin 3) : |J⁻¹ * fderiv ℝ F q₀ (0, 0, e i)| ≤ (4 + ‖ε⁻¹ • Ω‖) * N := by
    rw [hD3, ← mul_assoc, abs_mul, abs_of_nonneg (mul_nonneg (inv_pos.mpr hJ).le hs)]
    refine le_trans (mul_le_mul hsJ ?_ (abs_nonneg _) (by norm_num)) h4
    have h := abs_real_inner_le_norm G (e i)
    rw [e.orthonormal.1 i, mul_one] at h
    exact h.trans hGN
  change ‖((2 * fderiv ℝ F q₀ (0, 1, 0), fderiv ℝ F q₀ (1, 0, 0),
    J⁻¹ * fderiv ℝ F q₀ (0, 0, e 1), J⁻¹ * fderiv ℝ F q₀ (0, 0, e 2)) : ℝ × ℝ × ℝ × ℝ)‖ ≤ _
  simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
  exact ⟨b1, b2, b3 1, b3 2⟩

end Pointwise

section Core

variable {S I Lo M G Gm Q V : Type*} [Fintype S] {X : S → Type*} {E : S → Type*}
  [∀ i, MeasurableSpace (X i)] [∀ i, NormedAddCommGroup (E i)]
  [∀ i, InnerProductSpace ℝ (E i)] {μ : (i : S) → Measure (X i)}
  {ν : I → (i : S) → Measure (X i)}
  [NormedAddCommGroup Lo] [NormedSpace ℝ Lo] [NormedAddCommGroup M] [InnerProductSpace ℝ M]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup Gm] [NormedSpace ℝ Gm]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [AddCommGroup V] [Module ℝ V]

/-- Section 6.1: the estimates on the smooth core of the solver from its local weighted norms. Let
the square integral of four derivatives over the ball of radius `r` about each point be bounded by
the norm with a weight chosen for the point, with constant `D`. Let the square integrals of the
higher derivatives be bounded by the intermediate norm, with any constant. Then the core has the
Sobolev bounds and the first derivative bounds. The constant `C` depends only on `r`, so the radius
of the trial ball must absorb only `D` and the rescaled clock. -/
theorem exists_seedCoreEstimates_of_localEnergy {r : ℝ} (hr : 0 < r) : ∃ C ≥ (0 : ℝ),
    ∀ {jet : V →ₗ[ℝ] SeedJoinedSlots E μ}
      {f : SeedCoreSolver E μ ν (joinedHigherSource jet) Lo M G Gm Q}
      {L₁ L₂ α L K ε low ρ B Bo D D' : ℝ} {Ω : Angles} {P : Cover → ℝ}
      {val : V →ₗ[ℝ] (Torus[L₁,L₂] × Space → ℝ)},
      0 < α → 0 < L → α * L ≤ 1 / 2 → 1 / 2 ≤ low → low < K → α * L * (3 / 2 * K) ≤ 1 →
      Real.sinh (radialXi α L low) ≤ ρ → 0 ≤ D → 0 ≤ D' →
      (4+ ‖ε⁻¹ • Ω‖) * (C * D) * f.radius ≤ B → (4 + ‖ε⁻¹ • Ω‖) * (C * D) * f.radius ≤ Bo →
      (∀ v, ContDiff ℝ (trialWaveBallOrder 2 + 3 + 3 : ℕ) (graphTrialSeedLift (val v))) →
      (∀ (θ : Angles) (c : Space), ‖c‖ ≤ ρ → ∃ i, ∀ v,
        seedLocalJetEnergy (1 + 3) (graphTrialSeedLift (val v)) θ c r ≤
          ENNReal.ofReal ((D * seedJoinedCenterNorm f.weight i (jet v)) ^ 2)) →
      (∀ (θ : Angles) (c : Space), ‖c‖ ≤ ρ → ∀ v,
        seedLocalJetEnergy (trialWaveBallOrder 2 + 3 + 3) (graphTrialSeedLift (val v)) θ c r ≤
          ENNReal.ofReal ((D' * ‖f.mid (jet v)‖) ^ 2)) →
      (∀ θ : Angles, ∀ κ ∈ Ioo low K, ∀ y : UnitSphere,
        ContDiffAt ℝ 2 P (θ, κ, (y : Space))) →
      SeedCoreEstimates jet f α L K ε low ρ B Bo Ω P val := by
  obtain ⟨C, hC, hfirst⟩ := exists_seedHyperbolicJet_le_localEnergy 1 hr
  obtain ⟨C₂, hC₂, hhigh⟩ := exists_seedHyperbolicJet_le_localEnergy (trialWaveBallOrder 2 + 3) hr
  refine ⟨C, hC, fun {jet f L₁ L₂ α L K ε low ρ B Bo D D' Ω P val} hα hL hαL hlow hlowK hcut hρ
    hD hD' hB hBo hsm hloc hmid hP ↦ ?_⟩
  have hlow₀ : 0 < low := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hlow
  have hm : 0 ≤ ‖ε⁻¹ • Ω‖ := norm_nonneg _
  have hs1 (v) : ContDiff ℝ 1 (graphTrialSeedLift (val v)) := (hsm v).of_le (by
    exact_mod_cast (by omega : 1 ≤ trialWaveBallOrder 2 + 3 + 3))
  have hcn (i v) : 0 ≤ seedJoinedCenterNorm f.weight i (jet v) :=
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  -- The first derivative at a point in the localized norm of that point.
  have hjet (θ : Angles) (c : Space) (hc : ‖c‖ ≤ ρ) : ∃ i, ∀ v,
      ‖seedHyperbolicJet 1 (graphTrialSeedLift (val v)) θ c‖ ≤
        C * D * seedJoinedCenterNorm f.weight i (jet v) := by
    obtain ⟨i, hi⟩ := hloc θ c hc
    refine ⟨i, fun v ↦ ?_⟩
    rw [mul_assoc]
    exact hfirst _ ((hsm v).of_le (by
      exact_mod_cast (by omega : 1 + 3 ≤ trialWaveBallOrder 2 + 3 + 3))) θ c _
        (mul_nonneg hD (hcn i v)) (hi v) 1 le_rfl
  have hCD : 0 ≤ C * D := mul_nonneg hC hD
  refine ⟨fun v ↦ (hsm v).of_le (by exact_mod_cast Nat.le_add_right _ 3), ?_, ?_, ?_, hP⟩
  · obtain ⟨C₃, hC₃, hb⟩ := exists_iteratedFDeriv_le_seedHyperbolicJet
      (trialWaveBallOrder 2 + 3) ρ
    refine ⟨C₃ * ((trialWaveBallOrder 2 + 3 + 1 : ℕ) * (C₂ * D')), by positivity, fun v i hi z hz ↦ ?_⟩
    refine (hb _ ((hsm v).of_le (by exact_mod_cast Nat.le_add_right _ 3)) z.1 z.2 hz i hi).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC₃
    refine (Finset.sum_le_card_nsmul _ _ (C₂ * D' * ‖f.mid (jet v)‖) fun k hk ↦ ?_).trans_eq ?_
    · rw [mul_assoc]
      exact hhigh _ (hsm v) z.1 z.2 _ (mul_nonneg hD' (norm_nonneg _)) (hmid z.1 z.2 hz v) k
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    · rw [Finset.card_range, nsmul_eq_mul, ← mul_assoc _ (C₂ * D')]
  · refine ⟨(4 + ‖ε⁻¹ • Ω‖) * (C * D), by positivity, hB, fun θ x hx ↦ ?_⟩
    have hxρ : ‖x‖ ≤ ρ := hx.trans ((sinh_radialXi_lt hα hL hlow₀ hlowK).le.trans hρ)
    obtain ⟨i, hi⟩ := hjet θ x hxρ
    refine ⟨i, fun v ↦ ?_⟩
    intro corr
    obtain ⟨e1, e2⟩ := seedInputs_first_eq ε Ω θ (f := val v)
      ((hs1 v).differentiable one_ne_zero (θ, x))
    obtain ⟨h1, h2⟩ := seedHyperbolicJet_one_bounds (θ := θ) (x := x) (hs1 v)
    have h0 := norm_nonneg (seedHyperbolicJet 1 (graphTrialSeedLift (val v)) θ x)
    have h3 := mul_le_mul_of_nonneg_left (hi v) (by positivity : 0 ≤ 4 + ‖ε⁻¹ • Ω‖)
    rw [← mul_assoc] at h3
    dsimp only at e1 e2
    constructor
    · rw [e1]
      refine (h1.trans ?_).trans h3
      exact le_mul_of_one_le_left h0 (by linarith only [hm])
    · rw [e2]
      refine ((h2 _).trans ?_).trans h3
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right (by linarith only) h0
  · refine ⟨(4 + ‖ε⁻¹ • Ω‖) * (C * D), by positivity, hBo, fun θ κ hκ y e he ↦ ?_⟩
    have hκ₀ : 0 < κ := hlow₀.trans hκ.1
    have hcutκ : α * L * κ ≤ 1 :=
      (mul_le_mul_of_nonneg_left hκ.2.le (mul_pos hα hL).le).trans hcut
    have hsn : 0 ≤ Real.sinh (radialXi α L κ) := by
      rw [sinh_radialXi_eq hα hL hκ₀]
      exact div_nonneg (sub_nonneg.mpr hcutκ) (by positivity)
    have hxρ : ‖Real.sinh (radialXi α L κ) • (y : Space)‖ ≤ ρ := by
      have hy : ‖(y : Space)‖ = 1 := by rw [← he]; exact e.orthonormal.1 0
      rw [norm_smul, hy, mul_one, Real.norm_eq_abs, abs_of_nonneg hsn]
      exact (sinh_radialXi_lt hα hL hlow₀ hκ.1).le.trans hρ
    obtain ⟨i, hi⟩ := hjet θ _ hxρ
    refine ⟨i, fun v ↦ (norm_acousticOuterFirst_seedInputsNullField_le hα hL hαL
      (hlow.trans hκ.1.le) hcutκ Ω (hs1 v) θ y e he).trans ?_⟩
    have h3 := mul_le_mul_of_nonneg_left (hi v) (by positivity : 0 ≤ 4 + ‖ε⁻¹ • Ω‖)
    rwa [← mul_assoc] at h3

end Core

end NLW
