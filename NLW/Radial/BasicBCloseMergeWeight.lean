module

public import NLW.Radial.BasicBCloseFieldBase

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The basic estimate in the norm of weight one

Section 5.4, (5.40) with the constant weight. The consumers of the basic estimate measure the joined
field and its source in the physical norms with weight one, while the estimate is proved for the
localized weights `ρ, ρ_c` of order `N₀`. At a fixed `ε < 1`, if the weighted estimate is assumed
for all `N₀ ≥ 4` with the same constants, then, since the weights increase to one uniformly on the
sphere as `N₀ → ∞` (`ε^{N₀} → 0`), the estimate with weight one follows with the same constants. The
weighted estimate is a hypothesis here. This module does not establish it and gives no common
small-`ε` threshold. No total mass enters.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace NLW

private local instance basicBCloseMergeWeight_compactSphere : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

local notation "Y" => OuterTorus × UnitSphere

/-- The uniform lower bound on the sphere for the interface weight of order
`N` at the radius `ξ`. -/
@[expose] noncomputable def interfaceRhoLower (ε ξ : ℝ) (N : ℕ) : ℝ :=
  (1 + (ε ^ N * Real.exp ((1 - ε ^ 3) * ξ)) ^ 2 * 4)⁻¹

theorem interfaceRhoLower_pos (ε ξ : ℝ) (N : ℕ) : 0 < interfaceRhoLower ε ξ N := by
  unfold interfaceRhoLower
  positivity

/-- Section 5.1, (5.11): the interface weights are at most one. -/
theorem ballInterfaceRho_le_one (ε : ℝ) (N : ℕ) (ξ : ℝ) (y ystar : Space) :
    ballInterfaceRho ε N ξ y ystar ≤ 1 := by
  unfold ballInterfaceRho
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))

/-- Section 5.1, (5.11): the interface weights are bounded below on the sphere, uniformly in the two
points. -/
theorem interfaceRhoLower_le (ε : ℝ) (N : ℕ) (ξ : ℝ) (y ystar : UnitSphere) :
    interfaceRhoLower ε ξ N ≤ ballInterfaceRho ε N ξ (y : Space) ystar := by
  have hn (z : UnitSphere) : ‖(z : Space)‖ = 1 := by
    simpa only [mem_sphere_iff_norm, sub_zero] using z.property
  have h : ‖(y : Space) - ystar‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [hn, hn]
    norm_num
  have h2 : ‖(y : Space) - ystar‖ ^ 2 ≤ 4 :=
    (pow_le_pow_left₀ (norm_nonneg _) h 2).trans (by norm_num)
  unfold interfaceRhoLower ballInterfaceRho
  gcongr

/-- Section 5.6 (weight one): at a fixed `ε` in `(0,1)` the lower bounds of the weights tend to one
as the order `N` grows. -/
theorem tendsto_interfaceRhoLower {ε : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (ξ : ℝ) :
    Tendsto (interfaceRhoLower ε ξ) atTop (𝓝 1) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one hε.1.le hε.2
  have h₁ := ((((h.mul_const (Real.exp ((1 - ε ^ 3) * ξ))).pow 2).mul_const 4).const_add 1).inv₀
    (by simp)
  change Tendsto (fun N => (1 + (ε ^ N * Real.exp ((1 - ε ^ 3) * ξ)) ^ 2 * 4)⁻¹) atTop (𝓝 1)
  simpa using h₁

/-- Section 5.6 (weight one). If the conclusion of the basic estimate holds for all orders `N ≥ 4`
with the same constants, with energies at least `s_N E` and source norms at most `H, B`, where `s_N
→ 1`, then it holds for `E, H, B`. -/
theorem basic_B_conclusion_of_forall_order {ε k Cb E H B : ℝ} {s EN HN BN : ℕ → ℝ}
    (hε : 0 < ε) (hk : 0 ≤ k) (hCb : 0 ≤ Cb) (hs : Tendsto s atTop (𝓝 1))
    (hE : ∀ N ≥ 4, s N * E ≤ EN N) (hH : ∀ N ≥ 4, HN N ≤ H) (hB : ∀ N ≥ 4, BN N ≤ B)
    (hbasic : ∀ N ≥ 4, ε * ((Real.sqrt ε)⁻¹ * Real.sqrt (EN N)) ≤
      (k * HN N + Cb * BN N) / (1 / 32)) :
    ε * ((Real.sqrt ε)⁻¹ * Real.sqrt E) ≤ (k * H + Cb * B) / (1 / 32) := by
  have hlim : Tendsto (fun N => ε * ((Real.sqrt ε)⁻¹ * Real.sqrt (s N * E))) atTop
      (𝓝 (ε * ((Real.sqrt ε)⁻¹ * Real.sqrt (1 * E)))) :=
    (((Real.continuous_sqrt.tendsto _).comp (hs.mul_const E)).const_mul _).const_mul _
  rw [one_mul] at hlim
  refine le_of_tendsto hlim (eventually_atTop.2 ⟨4, fun N hN => ?_⟩)
  calc
    _ ≤ ε * ((Real.sqrt ε)⁻¹ * Real.sqrt (EN N)) := by
      gcongr
      exact hE N hN
    _ ≤ (k * HN N + Cb * BN N) / (1 / 32) := hbasic N hN
    _ ≤ _ := by
      gcongr
      · exact hH N hN
      · exact hB N hN

section Shell

variable {a b S : ℝ}

/-- A pointwise factor in `[s, 1]` changes the native shell norm by a factor
in `[s, 1]`. No integrability or total mass is used. -/
theorem norm_joinedShell_factor_bounds {s : ℝ} (hs : 0 ≤ s)
    {U W : JoinedPhysicalShellScalarL2 a b S} {u : ℝ → Y → ℝ} {w : Y → ℝ}
    (hw : ∀ z, s ≤ w z ∧ w z ≤ 1)
    (hU : ∀ᵐ r ∂shellIntervalMeasure a b,
      U r =ᵐ[joinedAngularArea S • outerTransverseMeasure] u r)
    (hW : ∀ᵐ r ∂shellIntervalMeasure a b,
      W r =ᵐ[joinedAngularArea S • outerTransverseMeasure] fun z => w z * u r z) :
    s * ‖U‖ ≤ ‖W‖ ∧ ‖W‖ ≤ ‖U‖ := by
  constructor
  · have h : ‖s • U‖ ≤ ‖W‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [hU, hW, Lp.coeFn_smul s U] with r h₁ h₂ h₃
      rw [h₃, Pi.smul_apply]
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [h₁, h₂, Lp.coeFn_smul s (U r)] with z k₁ k₂ k₃
      rw [k₃, Pi.smul_apply, k₁, k₂, smul_eq_mul, norm_mul, norm_mul, Real.norm_of_nonneg hs,
        Real.norm_of_nonneg (hs.trans (hw z).1)]
      exact mul_le_mul_of_nonneg_right (hw z).1 (norm_nonneg _)
    rwa [norm_smul, Real.norm_of_nonneg hs] at h
  · apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hU, hW] with r h₁ h₂
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [h₁, h₂] with z k₁ k₂
    rw [k₁, k₂, norm_mul, Real.norm_of_nonneg (hs.trans (hw z).1)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hw z).2

/-- Section 5.4, (5.40): the shell norm of the smooth field with weight `ρ_c^{1/2}` of order `N`
compared with the one of weight one. -/
theorem norm_joinedSmoothField_weight_bounds (ε ℓ α : ℝ) (N : ℕ) (ystar : UnitSphere)
    {g : ℝ → C(Y, ℝ)} (hg : Continuous g) (hc : HasCompactSupport g) :
    let Rres : Lp (Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure)) 2
        (volume : Measure ℝ) →L[ℝ] JoinedPhysicalShellScalarL2 a b S :=
      LpToLpRestrictCLM ℝ (Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure)) ℝ
        (volume : Measure ℝ) 2 (Ioc a b)
    let U := Rres (joinedSmoothField S 1 g hg hc)
    let W := Rres (joinedSmoothField S (joinedOuterRhoWeight ε ℓ α N ystar) g hg hc)
    Real.sqrt (interfaceRhoLower ε (radialXi α (ε ^ 2 * ℓ) (radialCut ε)) N) * ‖U‖ ≤ ‖W‖ ∧
      ‖W‖ ≤ ‖U‖ := by
  intro Rres U W
  refine norm_joinedShell_factor_bounds (Real.sqrt_nonneg _)
    (u := fun r z => g r z) (w := joinedOuterRhoWeight ε ℓ α N ystar) (fun z => ⟨?_, ?_⟩) ?_
    (joinedSmoothField_restrict_ae _ hg hc)
  · exact Real.sqrt_le_sqrt (interfaceRhoLower_le ε N _ z.2 ystar)
  · exact Real.sqrt_le_one.2 (ballInterfaceRho_le_one ε N _ _ _)
  · filter_upwards [joinedSmoothField_restrict_ae (a := a) (b := b) (S := S) 1 hg hc] with r hr
    filter_upwards [hr] with z hz
    exact hz.trans (one_mul _)

/-- Section 5.4, (5.40) with the constant weight. Suppose the conclusion of the basic estimate holds
for the smooth field of the profiles `g, q` and for the weights of all orders `N ≥ 4`, with a common
bound `k` for the source constant. Then it holds with weight one: the shell slots are measured in
the physical norm, and the ball energy `Ib`, the rotation gradient `A`, and the sources `H, B` are
any quantities comparable with the weighted ones as in `interfaceRhoLower`.
-/
theorem joined_basic_B_weight_one_of_forall_order {ε ℓ α lam K k Cb : ℝ}
    (hε : ε ∈ Ioo (0 : ℝ) 1) (hlam : 0 ≤ lam) (hK : 0 ≤ K) (hk : 0 ≤ k) (hCb : 0 ≤ Cb)
    (ystar : UnitSphere) {u v : ℝ → C(Y, ℝ)} (hu : Continuous u) (huc : HasCompactSupport u)
    (hv : Continuous v) (hvc : HasCompactSupport v)
    {Ib A H B : ℝ} {IbN AN HN BN : ℕ → ℝ} :
    let Rres : Lp (Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure)) 2
        (volume : Measure ℝ) →L[ℝ] JoinedPhysicalShellScalarL2 a b S :=
      LpToLpRestrictCLM ℝ (Lp ℝ 2 (joinedAngularArea S • outerTransverseMeasure)) ℝ
        (volume : Measure ℝ) 2 (Ioc a b)
    let s := interfaceRhoLower ε (radialXi α (ε ^ 2 * ℓ) (radialCut ε))
    let UN := fun N => Rres (joinedSmoothField S (joinedOuterRhoWeight ε ℓ α N ystar) u hu huc)
    let VN := fun N => Rres (joinedSmoothField S (joinedOuterRhoWeight ε ℓ α N ystar) v hv hvc)
    let U := Rres (joinedSmoothField S 1 u hu huc)
    let V := Rres (joinedSmoothField S 1 v hv hvc)
    (∀ N ≥ 4, s N * Ib ≤ IbN N) → (∀ N ≥ 4, s N * A ^ 2 ≤ AN N ^ 2) →
    (∀ N ≥ 4, HN N ≤ H) → (∀ N ≥ 4, BN N ≤ B) →
    (∀ N ≥ 4, ε * ((Real.sqrt ε)⁻¹ * Real.sqrt (IbN N + ε * (‖UN N‖ ^ 2 +
      (lam / K) * ‖VN N‖ ^ 2 + lam * AN N ^ 2))) ≤ (k * HN N + Cb * BN N) / (1 / 32)) →
    ε * ((Real.sqrt ε)⁻¹ * Real.sqrt (Ib + ε * (‖U‖ ^ 2 + (lam / K) * ‖V‖ ^ 2 + lam * A ^ 2))) ≤
      (k * H + Cb * B) / (1 / 32) := by
  intro Rres s UN VN U V hIb hA hH hB hbasic
  have hsq {X W : JoinedPhysicalShellScalarL2 a b S} {N : ℕ}
      (h : Real.sqrt (s N) * ‖X‖ ≤ ‖W‖) : s N * ‖X‖ ^ 2 ≤ ‖W‖ ^ 2 := by
    have h' := pow_le_pow_left₀ (by positivity) h 2
    rwa [mul_pow, Real.sq_sqrt (interfaceRhoLower_pos _ _ _).le] at h'
  refine basic_B_conclusion_of_forall_order hε.1 hk hCb
    (tendsto_interfaceRhoLower hε (radialXi α (ε ^ 2 * ℓ) (radialCut ε))) (fun N hN => ?_)
    hH hB hbasic
  have h₁ : s N * ‖U‖ ^ 2 ≤ ‖UN N‖ ^ 2 :=
    hsq (norm_joinedSmoothField_weight_bounds (a := a) (b := b) (S := S) ε ℓ α N ystar hu huc).1
  have h₂ : s N * ‖V‖ ^ 2 ≤ ‖VN N‖ ^ 2 :=
    hsq (norm_joinedSmoothField_weight_bounds (a := a) (b := b) (S := S) ε ℓ α N ystar hv hvc).1
  have he := hε.1.le
  calc
    s N * (Ib + ε * (‖U‖ ^ 2 + (lam / K) * ‖V‖ ^ 2 + lam * A ^ 2)) =
        s N * Ib + ε * (s N * ‖U‖ ^ 2 + (lam / K) * (s N * ‖V‖ ^ 2) + lam * (s N * A ^ 2)) := by
      ring
    _ ≤ _ := by
      gcongr
      · exact hIb N hN
      · exact hA N hN

end Shell

end NLW
