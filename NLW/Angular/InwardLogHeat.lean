module

public import NLW.Angular.InwardScaleProducts
public import NLW.Angular.UniformTaperedHeat

public import NLW.Angular.HeatIntrinsic

import NLW.Angular.HeatRegularity
import Mathlib.Data.Fintype.Option
import NLW.Angular.JetMultipliers
import NLW.Angular.InwardFactorBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform inward logarithmic heat forcing

The joint projection eliminates the axial logarithmic derivative. Radial
subtraction removes the purely radial products before the remaining time
derivative and the scaled spherical heat inverse are estimated.
-/

public section

open Function Set Filter
open scoped BigOperators ContDiff Topology

namespace NLW

open SlowProfile

variable {a : ℝ}

/-- The bundled half time derivative of the inward logarithmic coefficient
after subtracting the purely radial coefficient. -/
@[expose] noncomputable def inwardLogHeatProfile (P d Λ : ℕ)
    (F H Gb : ℕ → SlowProfile a) (i : ℕ) : SlowProfile a :=
  let O := inwardProfileOperators a P d Λ
  (1 / 2 : ℚ) • kappaDerivation a
    (logCoeff (kappa a) (profileVelocity O F H Gb) i -
      logCoeff (kappa a) (profileVelocity O 0 0 Gb) i)

/-- The profile realizes the existing causal joint source using the actual
velocities. The logarithmic coefficient already ignores orders at or above
the source order. -/
theorem inwardLogHeatProfile_apply_zero (P d Λ : ℕ)
    (F H Gb : ℕ → SlowProfile a) (i : ℕ) (z : profileDomain a) :
    let O := inwardProfileOperators a P d Λ
    inwardLogHeatProfile P d Λ F H Gb i z 0 =
      inwardJointHeatSource i (profileVelocity O F H Gb) (profileVelocity O 0 0 Gb) z := by
  dsimp only
  rw [inwardLogHeatProfile, inwardJointHeatSource,
    ← inward_profile_logCoeff_eq_truncate P d Λ F H Gb i,
    ← inward_profile_logCoeff_eq_truncate P d Λ 0 0 Gb i,
    SlowProfile.rat_smul_apply]
  push_cast
  ring

/-- Joint projection kills the axial derivative of the next logarithmic
coefficient in the radial-subtracted residual. The remaining logarithmic
part is twice the projected heat profile. -/
theorem inward_logarithmic_residual_sub_radial_apply_zero (P d Λ : ℕ)
    (F H Gb : ℕ → SlowProfile a) (i : ℕ) (z : profileDomain a) :
    let O := inwardProfileOperators a P d Λ
    let T := fun j ↦ logCoeff (kappa a) (profileVelocity O F H Gb) j -
      logCoeff (kappa a) (profileVelocity O 0 0 Gb) j
    (O.slow (T i) + O.fast (T (i + 1))) z 0 =
      2 * inwardLogHeatProfile P d Λ F H Gb i z 0 := by
  dsimp only
  rw [SlowProfile.add_apply]
  change kappaDerivation a _ z 0 + fastAxialDerivation d _ z 0 = _
  rw [fastAxialDerivation_apply_of_axial_eq_zero d _ z 0 rfl, add_zero, inwardLogHeatProfile,
    SlowProfile.rat_smul_apply]
  push_cast
  ring

/-- One extra slow jet controls the source. The rapid decay on scale one
is bounded by the slow decay on scale `D₁²`, so the two logarithmic sectors
give a common bound with amplitude `D₁^(8*(i-2))`. -/
theorem jetSeminorm_inwardLogHeatProfile_le (P d Λ : ℕ)
    (F H Gb : ℕ → SlowProfile a) (i n q h : ℕ) (z : profileDomain a) (hz : 0 ≤ z.val.1)
    {D₁ C : ℝ} (hD₁ : 1 ≤ D₁) (hC : 0 ≤ C)
    (hfactor : ∀ j < i, ∀ k ≤ n + 1, ∀ c : InwardFactor,
      (inwardVelocityFactor (inwardProfileOperators a P d Λ) F H Gb j c).jetSeminorm k q z ≤
        match c with
        | .fast => C * D₁ ^ (8 * (j - 1)) / (1 + z.val.1) ^ (2 * i + h)
        | .slow => C * D₁ ^ (8 * (j - 2) + 2) / (1 + z.val.1 / D₁ ^ 2) ^ (2 * i + h)
        | .radial => C * (1 + z.val.1) ^ (j - 2)) :
    (inwardLogHeatProfile P d Λ F H Gb i).jetSeminorm n q z ≤
      inwardLogBudget i (n + 1) C * D₁ ^ (8 * (i - 2)) *
        ((1 + z.val.1 / D₁ ^ 2) ^ h)⁻¹ := by
  let O := inwardProfileOperators a P d Λ
  let T := logCoeff (kappa a) (profileVelocity O F H Gb) i -
    logCoeff (kappa a) (profileVelocity O 0 0 Gb) i
  have hb := SlowProfile.jetSeminorm_inward_logCoeff_sub_radial_le O F H Gb i (n + 1) q h z hz hD₁ hC
    (fun j hj k hk ↦ hfactor j hj k hk .fast)
    (fun j hj k hk ↦ hfactor j hj k hk .slow)
    (fun j hj k hk ↦ hfactor j hj k hk .radial)
  have hslow : 1 + z.val.1 / D₁ ^ 2 ≤ 1 + z.val.1 :=
    add_le_add_right (div_le_self hz (one_le_pow₀ hD₁)) _
  have hslow₀ : 0 < 1 + z.val.1 / D₁ ^ 2 := by positivity
  have hdenom := pow_le_pow_left₀ hslow₀.le hslow h
  have hbudget : 0 ≤ inwardLogBudget i (n + 1) C := by
    unfold inwardLogBudget
    positivity
  have hfast : D₁ ^ (8 * (i - 2)) / (1 + z.val.1) ^ h ≤
      D₁ ^ (8 * (i - 2)) / (1 + z.val.1 / D₁ ^ 2) ^ h :=
    div_le_div_of_nonneg_left (by positivity) (pow_pos hslow₀ h) hdenom
  change ((1 / 2 : ℚ) • kappaDerivation a T).jetSeminorm n q z ≤ _
  rw [jetSeminorm_rat_smul]
  norm_num [norm_div]
  refine (mul_le_mul_of_nonneg_left ((jetSeminorm_kappaDerivation_le T n q z).trans
    (hb.trans (add_le_add_left (mul_le_mul_of_nonneg_left hfast hbudget) _))) (by norm_num)).trans_eq ?_
  rw [div_eq_mul_inv]
  ring

/-- On the slab the tapered profile sum is the finite sum of the actual
projected, radial-subtracted joint chart sources. -/
theorem sumChartTaperedJointMean_inwardLogHeatProfile_eq {ι : Type*}
    {J D : ℝ} (hJ : 1 ≤ J) (hD : 1 ≤ D)
    (s : Finset ι) (p : ι → UnitSphere) (P d Λ : ℕ)
    (F H : ι → ℕ → SlowProfile a) (Gb : ℕ → SlowProfile a) (i : ℕ)
    {t : ℝ} (ht : a ≤ t) (x : Space) :
    let O := inwardProfileOperators a P d Λ
    sumChartTaperedJointMean hJ hD s p (fun k ↦ inwardLogHeatProfile P d Λ (F k) (H k) Gb i) t x =
      ∑ k ∈ s, radialCutoff (chart_taper_inner_pos hJ hD) (chart_taper_inner_lt_outer hJ hD)
        (x - (p k : Space)) *
        (inwardJointHeatSource i (profileVelocity O (F k) (H k) Gb) (profileVelocity O 0 0 Gb)
          ⟨(t, frameProjection (p k) (J • x)), ht, mem_univ _⟩).re := by
  intro O
  unfold sumChartTaperedJointMean
  apply Finset.sum_congr rfl
  intro k _
  rw [chartTaperedSource, SlowProfile.projectedJointMean,
    (inwardLogHeatProfile P d Λ (F k) (H k) Gb i).jointMean_apply
      ⟨(t, frameProjection (p k) (J • x)), ht, mem_univ _⟩,
    inwardLogHeatProfile_apply_zero]

/-- A common coefficient budget for all jet orders through `N`. The sum
majorizes the budget at each such order and stays strictly positive. -/
@[expose] noncomputable def inwardLogHeatBudget (i N : ℕ) (C : ℝ) : ℝ :=
  1 + ∑ n ∈ Finset.range (N + 1), inwardLogBudget i (n + 1) C

private theorem inwardLogBudget_nonneg (i n : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    0 ≤ inwardLogBudget i n C := by
  unfold inwardLogBudget
  positivity

private theorem inwardLogHeatBudget_pos (i N : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    0 < inwardLogHeatBudget i N C :=
  add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun _ _ ↦ inwardLogBudget_nonneg _ _ hC)

private theorem inwardLogBudget_le_inwardLogHeatBudget (i : ℕ) {n N : ℕ} (hn : n ≤ N)
    {C : ℝ} (hC : 0 ≤ C) :
    inwardLogBudget i (n + 1) C ≤ inwardLogHeatBudget i N C := by
  have hb : inwardLogBudget i (n + 1) C ≤ ∑ m ∈ Finset.range (N + 1), inwardLogBudget i (m + 1) C :=
    Finset.single_le_sum (fun m _ ↦ inwardLogBudget_nonneg i (m + 1) hC)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
  exact hb.trans (le_add_of_nonneg_left zero_le_one)

/-- Uniform fast, slow, and radial velocity jets from earlier orders give
scale-`D₁²` decay for every time and scaled angular jet of the tapered
projected source. Its actual spherical heat inverse is smooth up to the
initial slab and adds only the factor `D₁²` to these amplitude bounds. -/
theorem exists_uniform_inward_log_heat_source_and_inverse_jets :
    ∃ B : ℕ → ℝ, (∀ L, 0 ≤ B L) ∧
    ∃ K : ℕ → ℕ → ℕ → ℝ, (∀ m L h, 0 ≤ K m L h) ∧
      ∀ {ι : Type*} {a J D D₁ : ℝ} (_ha : 0 ≤ a) (hJ : 1 ≤ J) (hD : 1 ≤ D)
        (_hD₁ : 1 ≤ D₁) (s : Finset ι) (p : ι → UnitSphere) (P d Λ : ℕ)
        (F H : ι → ℕ → SlowProfile a) (Gb : ℕ → SlowProfile a) (i : ℕ) (_hi : 2 ≤ i)
        (C : ℕ → ℕ → ℝ) (_hC : ∀ N h, 0 ≤ C N h),
        (∀ N h k, k ∈ s → ∀ j < i, ∀ n ≤ N + 1, ∀ z : profileDomain a, ∀ c : InwardFactor,
          (inwardVelocityFactor (inwardProfileOperators a P d Λ) (F k) (H k) Gb j c).jetSeminorm n 0 z ≤
            match c with
            | .fast => C N h * D₁ ^ (8 * (j - 1)) / (1 + z.val.1) ^ (2 * i + h)
            | .slow => C N h * D₁ ^ (8 * (j - 2) + 2) / (1 + z.val.1 / D₁ ^ 2) ^ (2 * i + h)
            | .radial => C N h * (1 + z.val.1) ^ (j - 2)) →
        let A := sumChartTaperedJointMean hJ hD s p
          (fun k ↦ inwardLogHeatProfile P d Λ (F k) (H k) Gb i)
        let U := angularHeatInverse (1 / (2 * J)) (D₁ ^ 2) a A
        (∀ (m L h : ℕ) (w : List (Fin 3 × Fin 3)), w.length ≤ L → ∀ t ≥ a, ∀ y : UnitSphere,
          |iteratedDerivWithin m (fun u ↦ scaledSphereWord J w (fun z ↦ A u z) y) (Ici a) t| ≤
            B L * (s.card : ℝ) * inwardLogHeatBudget i (m + L) (C (m + L) h) *
              D₁ ^ (8 * (i - 2)) * ((1 + t / D₁ ^ 2) ^ h)⁻¹) ∧
        ∃ G : ℝ × Space → ℝ, ContDiffOn ℝ ∞ G (Ici a ×ˢ (univ : Set Space)) ∧
          (∀ t ≥ a, ∀ y : UnitSphere, G (t, y) = U t y) ∧
          ∀ (m L h : ℕ) (w : List (Fin 3 × Fin 3)), w.length ≤ L → ∀ t ≥ a, ∀ y : UnitSphere,
            |scaledSphereWord J w
              (fun z ↦ iteratedDerivWithin m (fun u ↦ U u z) (Ici a) t) y| ≤
              K m L h * (s.card : ℝ) *
                inwardLogHeatBudget i (L + 3 * m) (C (L + 3 * m) (h + 2)) *
                D₁ ^ (8 * (i - 2) + 2) * ((1 + t / D₁ ^ 2) ^ h)⁻¹ := by
  choose B hB hsource using exists_bound_iteratedDerivWithin_scaledSphereWord_sumChartTaperedJointMean
  obtain ⟨K, hK, hinverse⟩ := exists_uniform_angularHeatInverse_sumChartTaperedJointMean_jets
  refine ⟨B, hB, K, hK, ?_⟩
  intro ι a J D D₁ ha hJ hD hD₁ s p P d Λ F H Gb i hi C hC hfactor A U
  let R := fun k ↦ inwardLogHeatProfile P d Λ (F k) (H k) Gb i
  let M := fun N h ↦ inwardLogHeatBudget i N (C N h)
  have hM (N h : ℕ) : 0 < M N h := inwardLogHeatBudget_pos i N (hC N h)
  have hrapid (N h : ℕ) (k : ι) (hk : k ∈ s) (n : ℕ) (hn : n ≤ N) (z : profileDomain a) :
      (R k).jetSeminorm n 0 z ≤ M N h * D₁ ^ (8 * (i - 2)) * ((1 + z.val.1 / D₁ ^ 2) ^ h)⁻¹ := by
    have hz : 0 ≤ z.val.1 := ha.trans z.property.1
    have hjet := jetSeminorm_inwardLogHeatProfile_le P d Λ (F k) (H k) Gb i n 0 h z hz
      hD₁ (hC N h) (fun j hj l hl c ↦ hfactor N h k hk j hj l (hl.trans (Nat.succ_le_succ hn)) z c)
    exact hjet.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (inwardLogBudget_le_inwardLogHeatBudget i hn (hC N h)) (by positivity))
      (by positivity))
  refine ⟨?_, hinverse ha hJ hD hD₁ s p R (i - 2) M hM hrapid⟩
  intro m L h w hw t ht y
  let W := fun u : ℝ ↦ M (m + L) h * D₁ ^ (8 * (i - 2)) * ((1 + u / D₁ ^ 2) ^ h)⁻¹
  have hW (u : ℝ) (hu : a ≤ u) : 0 < W u := by
    have hu₀ := ha.trans hu
    have hD₁₀ := zero_lt_one.trans_le hD₁
    dsimp only [W]
    have hpos := hM (m + L) h
    positivity
  exact (hsource L hJ hD s p R W hW m 0 (hrapid (m + L) h) w hw t ht y).trans_eq
    (by dsimp only [W, M]; ac_rfl)

/-- The chart correction used by the global source removes the very same
slow velocities from the full logarithmic coefficient. -/
theorem inwardOscillatoryHeatProfile_eq_sub_inwardLogHeatProfile
    (P d Λ : ℕ) (c : ℕ → ℝ) (ℓ : ℝ) (F : ℕ → SlowProfile a)
    (H : ℕ → ProfilePoint → ℂ) (hH : ∀ j, ContDiffOn ℝ ∞ (H j) (profileDomain a)) (i : ℕ) :
    let Hb := fun j ↦ zeroMode (H j) (hH j)
    let Gb := radialPotentialCoeff a c ℓ
    inwardOscillatoryHeatProfile P d Λ c ℓ F H hH i =
      inwardLogHeatProfile P d Λ F Hb Gb i - inwardLogHeatProfile P d Λ 0 Hb Gb i := by
  dsimp only
  simp only [inwardOscillatoryHeatProfile, inwardLogHeatProfile,
    ← inward_profile_logCoeff_eq_truncate, ← Algebra.smul_def, ← smul_sub, ← map_sub, sub_sub_sub_cancel_right]

private theorem inward_log_heat_jetSeminorm_sub_le (u v : SlowProfile a) (n q : ℕ)
    (z : profileDomain a) :
    (u - v).jetSeminorm n q z ≤ u.jetSeminorm n q z + v.jetSeminorm n q z := by
  have hv : (-v).jetSeminorm n q z = v.jetSeminorm n q z := by
    rw [show -v = (-1 : ℚ) • v from by simp, jetSeminorm_rat_smul]
    norm_num
  rw [sub_eq_add_neg, ← hv]
  exact jetSeminorm_add_le _ _ _ _ _

/-- Scaled rotation words preserve equality on an open subset of the sphere. -/
theorem scaledSphereWord_eqOn_of_isOpen (J : ℝ) (w : List (Fin 3 × Fin 3))
    {u v : UnitSphere → ℝ} {S : Set UnitSphere} (hS : IsOpen S) (he : EqOn u v S) :
    EqOn (scaledSphereWord J w u) (scaledSphereWord J w v) S := by
  induction w with
  | nil => exact he
  | cons ij w ih =>
    intro y hy
    simp only [scaledSphereWord]
    congr 1
    unfold sphereAngularDerivative
    split
    next hij =>
      have hcont : Continuous (fun s ↦ sphereMap (rotPlane ij.1 ij.2 hij s) y) :=
        ((continuous_rot_plane ij.1 ij.2 hij).comp (continuous_id.prodMk continuous_const)).subtype_mk _
      have hn : (fun s ↦ sphereMap (rotPlane ij.1 ij.2 hij s) y) ⁻¹' S ∈ 𝓝 (0 : ℝ) := by
        apply (hS.preimage hcont).mem_nhds
        change sphereMap (rotPlane ij.1 ij.2 hij 0) y ∈ S
        rwa [show sphereMap (rotPlane ij.1 ij.2 hij 0) y = y from
          Subtype.ext (rot_plane_zero_apply ij.1 ij.2 hij (y : Space))]
      have heq : (fun s ↦ scaledSphereWord J w u (sphereMap (rotPlane ij.1 ij.2 hij s) y)) =ᶠ[𝓝 (0 : ℝ)]
          (fun s ↦ scaledSphereWord J w v (sphereMap (rotPlane ij.1 ij.2 hij s) y)) :=
        eventually_of_mem hn (fun _ hs ↦ ih hs)
      exact heq.deriv_eq
    next => rfl

private theorem inwardSlowHeatSource_chart_eq (p y : UnitSphere) {J B E : ℝ}
    (hJ : 0 < J) (hB : 0 < B) (hBE : B < E) (hEJ : E < J) (hy : J * dist y p ≤ B)
    (c : ℕ → ℝ) (ℓ : ℝ) (H : ℕ → ℝ × Space → ℂ) (i : ℕ) (t : ℝ) :
    inwardSlowHeatSource a c ℓ (fun j ↦ inwardChartSlowPotential p J hB hBE (H j))
      i t (frameProjection p (J • (y : Space))) =
      inwardSlowHeatSource a c ℓ H i t (y : Space) := by
  have he (j : ℕ) :
      (fun u ↦ inwardChartSlowPotential p J hB hBE (H j)
        (u, frameProjection p (J • (y : Space)))) = fun u ↦ H j (u, y) :=
    funext fun u ↦ inward_chart_slow_potential_eq p y hJ hB hBE hEJ (H j) u hy
  unfold inwardSlowHeatSource inwardScalarSlowVelocity
  simp only [he]

/-- Near any spherical point the actual global forcing is represented by a
tapered chart sum. The extra chart represents the untapered global slow term
locally, while the packet charts carry their oscillatory corrections. -/
theorem inwardPacketHeatSourceAmbient_re_eq_local_sum {ι : Type*} [Fintype ι]
    {J D B E : ℝ} (hJ : 1 ≤ J) (hD : 1 ≤ D) (hB : 0 < B) (hBE : B < E) (hEJ : E < J)
    (P d Λ : ℕ) (c : ℕ → ℝ) (ℓ : ℝ) (H : ℕ → ℝ × Space → ℂ)
    (hH : ∀ j, ContDiffOn ℝ ∞ (H j) (Ici a ×ˢ (univ : Set Space)))
    (F : ι → ℕ → SlowProfile a) (p : ι → UnitSphere) (i : ℕ) (x : UnitSphere) :
    let hr := chart_taper_inner_pos hJ hD
    let hrR := chart_taper_inner_lt_outer hJ hD
    let K := fun (y : UnitSphere) j ↦ inwardChartSlowPotential y J hB hBE (H j)
    let hK := fun (y : UnitSphere) j ↦ contDiffOn_inwardChartSlowPotential y hB hBE hEJ (hH j)
    let R : Option ι → SlowProfile a := fun k ↦ k.elim
      (inwardLogHeatProfile P d Λ 0 (fun j ↦ zeroMode (K x j) (hK x j)) (radialPotentialCoeff a c ℓ) i)
      (fun k ↦ inwardOscillatoryHeatProfile P d Λ c ℓ (F k) (K (p k)) (hK (p k)) i)
    ∀ t ≥ a, ∀ y : UnitSphere, dist y x < min (B / J) (3 * D / J) →
      (inwardPacketHeatSourceAmbient P d Λ c ℓ H hH F p hr hrR hB hBE hEJ i t y).re =
      sumChartTaperedJointMean hJ hD Finset.univ (fun k : Option ι ↦ k.elim x p) R t y := by
  intro hr hrR K hK R t ht y hy
  have hJ₀ := zero_lt_one.trans_le hJ
  have hyB : J * dist y x ≤ B := by
    rw [mul_comm, ← le_div_iff₀ hJ₀]
    exact ((lt_min_iff.mp hy).1).le
  have hyD : ‖(y : Space) - (x : Space)‖ ≤ 3 * D / J := by
    rw [← dist_eq_norm]
    exact ((lt_min_iff.mp hy).2).le
  have hslow := inward_slow_heat_source_comp_chart a c ℓ H (fun y : UnitSphere ↦ (y : Space)) i t y
  rw [inwardPacketHeatSourceAmbient_restrict P d Λ c ℓ H hH F p hr hrR hB hBE hEJ i ⟨t, ht⟩ y,
    inwardPacketHeatSource, globalInwardHeatSource, hslow, Complex.add_re, Complex.re_sum,
    sumChartTaperedJointMean, Fintype.sum_option]
  change _ = chartTaperedSource x hr hrR ((R none).projectedJointMean x J) t y +
    ∑ k : ι, chartTaperedSource (p k) hr hrR ((R (some k)).projectedJointMean (p k) J) t y
  congr 1
  · rw [chartTaperedSource, radialCutoff_eq_one hr hrR hyD, one_mul, SlowProfile.projectedJointMean,
      (R none).jointMean_apply ⟨(t, frameProjection x (J • (y : Space))), ht, mem_univ _⟩]
    change _ = (inwardLogHeatProfile P d Λ 0 _ _ i _ 0).re
    rw [inwardLogHeatProfile_apply_zero, inward_joint_heat_source_slow_eq P d Λ c ℓ (K x) (hK x)]
    exact congrArg Complex.re
      (inwardSlowHeatSource_chart_eq x y hJ₀ hB hBE hEJ hyB c ℓ H i t).symm
  · apply Finset.sum_congr rfl
    intro k _
    rw [chartTaperedSource, show R (some k) =
      inwardOscillatoryHeatProfile P d Λ c ℓ (F k) (K (p k)) (hK (p k)) i from rfl,
      inwardOscillatoryHeatProfile_projectedJointMean_eq P d Λ c ℓ (F k) (K (p k)) (hK (p k))
        i (p k) J ht (y : Space), Complex.re_ofReal_mul]
    rfl

/-- The actual globally patched logarithmic source and its real spherical heat
inverse have uniform mixed jet bounds. The earlier slow velocities are tested
in cutoff charts centered at every spherical point, which allows the slow
source to remain global. The oscillatory velocities need bounds only in the
packet charts. -/
theorem exists_uniform_inwardPacketHeatSource_and_inverse_jets :
    ∃ B : ℕ → ℝ, (∀ L, 0 ≤ B L) ∧
    ∃ K : ℕ → ℕ → ℕ → ℝ, (∀ m L h, 0 ≤ K m L h) ∧
      ∀ {ι : Type*} [Fintype ι] {a J D D₁ b e : ℝ}
        (_ha : 0 ≤ a) (hJ : 1 ≤ J) (hD : 1 ≤ D) (_hD₁ : 1 ≤ D₁)
        (hb : 0 < b) (hbe : b < e) (heJ : e < J)
        (P d Λ : ℕ) (c : ℕ → ℝ) (ℓ : ℝ) (H : ℕ → ℝ × Space → ℂ)
        (hH : ∀ j, ContDiffOn ℝ ∞ (H j) (Ici a ×ˢ (univ : Set Space)))
        (F : ι → ℕ → SlowProfile a) (p : ι → UnitSphere) (i : ℕ) (_hi : 2 ≤ i)
        (C : ℕ → ℕ → ℝ) (_hC : ∀ N h, 0 ≤ C N h),
        let O := inwardProfileOperators a P d Λ
        let Gb := radialPotentialCoeff a c ℓ
        let V := fun (y : UnitSphere) j ↦ zeroMode (inwardChartSlowPotential y J hb hbe (H j))
          (contDiffOn_inwardChartSlowPotential y hb hbe heJ (hH j))
        (∀ N h (k : ι ⊕ UnitSphere) j, j < i → ∀ n ≤ N + 1, ∀ z : profileDomain a,
          ∀ v : InwardFactor,
          (inwardVelocityFactor O (k.elim F (fun _ ↦ 0)) (V (k.elim p id)) Gb j v).jetSeminorm n 0 z ≤
            match v with
            | .fast => C N h * D₁ ^ (8 * (j - 1)) / (1 + z.val.1) ^ (2 * i + h)
            | .slow => C N h * D₁ ^ (8 * (j - 2) + 2) / (1 + z.val.1 / D₁ ^ 2) ^ (2 * i + h)
            | .radial => C N h * (1 + z.val.1) ^ (j - 2)) →
        let A := fun t x ↦ (inwardPacketHeatSourceAmbient P d Λ c ℓ H hH F p
          (chart_taper_inner_pos hJ hD) (chart_taper_inner_lt_outer hJ hD) hb hbe heJ i t x).re
        let U := angularHeatInverse (1 / (2 * J)) (D₁ ^ 2) a A
        (∀ (m L h : ℕ) (w : List (Fin 3 × Fin 3)), w.length ≤ L → ∀ t ≥ a, ∀ y : UnitSphere,
          |iteratedDerivWithin m (fun u ↦ scaledSphereWord J w (fun z ↦ A u z) y) (Ici a) t| ≤
            B L * (Fintype.card ι + 1 : ℝ) * inwardLogHeatBudget i (m + L) (C (m + L) h) *
              D₁ ^ (8 * (i - 2)) * ((1 + t / D₁ ^ 2) ^ h)⁻¹) ∧
        ∃ G : ℝ × Space → ℝ, ContDiffOn ℝ ∞ G (Ici a ×ˢ (univ : Set Space)) ∧
          (∀ t ≥ a, ∀ y : UnitSphere, G (t, y) = U t y) ∧
          ∀ (m L h : ℕ) (w : List (Fin 3 × Fin 3)), w.length ≤ L → ∀ t ≥ a, ∀ y : UnitSphere,
            |scaledSphereWord J w
              (fun z ↦ iteratedDerivWithin m (fun u ↦ U u z) (Ici a) t) y| ≤
              K m L h * (Fintype.card ι + 1 : ℝ) *
                inwardLogHeatBudget i (L + 3 * m) (C (L + 3 * m) (h + 2)) *
                D₁ ^ (8 * (i - 2) + 2) * ((1 + t / D₁ ^ 2) ^ h)⁻¹ := by
  choose B hB hsource using exists_bound_iteratedDerivWithin_scaledSphereWord_sumChartTaperedJointMean
  choose K hK hinverse using exists_uniform_angularHeatInverse_jets
  refine ⟨fun L ↦ 2 * B L, fun L ↦ mul_nonneg (by norm_num) (hB L),
    fun m L h ↦ 2 * K m h * B (L + 2 * m),
    fun m L h ↦ mul_nonneg (mul_nonneg (by norm_num) (hK m h)) (hB _), ?_⟩
  intro ι inst a J D D₁ b e ha hJ hD hD₁ hb hbe heJ P d Λ c ℓ H hH F p i hi C hC O Gb V hv A U
  let W := fun N h (t : ℝ) ↦ inwardLogHeatBudget i N (C N h) * D₁ ^ (8 * (i - 2)) *
    ((1 + t / D₁ ^ 2) ^ h)⁻¹
  have hW (N h : ℕ) (t : ℝ) (ht : a ≤ t) : 0 < W N h t := by
    have ht₀ := ha.trans ht
    have hD₀ := zero_lt_one.trans_le hD₁
    have hpos := inwardLogHeatBudget_pos i N (hC N h)
    dsimp only [W]
    positivity
  let Q := fun (k : ι ⊕ UnitSphere) ↦
    inwardLogHeatProfile P d Λ (k.elim F (fun _ ↦ 0)) (V (k.elim p id)) Gb i
  have hQ (N h : ℕ) (k : ι ⊕ UnitSphere) (n : ℕ) (hn : n ≤ N) (z : profileDomain a) :
      (Q k).jetSeminorm n 0 z ≤ W N h z.val.1 := by
    have hz := ha.trans z.property.1
    have hh := jetSeminorm_inwardLogHeatProfile_le P d Λ (k.elim F (fun _ ↦ 0))
      (V (k.elim p id)) Gb i n 0 h z hz hD₁ (hC N h)
      (fun j hj l hl v ↦ hv N h k j hj l (hl.trans (Nat.succ_le_succ hn)) z v)
    exact hh.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (inwardLogBudget_le_inwardLogHeatBudget i hn (hC N h)) (by positivity))
      (by positivity))
  let R := fun (y : UnitSphere) (k : Option ι) ↦
    k.elim (Q (.inr y)) (fun k ↦ Q (.inl k) - Q (.inr (p k)))
  have hR (N h : ℕ) (y : UnitSphere) (k : Option ι) (n : ℕ) (hn : n ≤ N) (z : profileDomain a) :
      (R y k).jetSeminorm n 0 z ≤ 2 * W N h z.val.1 := by
    cases k with
    | none =>
      exact (hQ N h (.inr y) n hn z).trans
        (le_mul_of_one_le_left (hW N h z.val.1 z.property.1).le (by norm_num))
    | some k =>
      rw [two_mul]
      exact (inward_log_heat_jetSeminorm_sub_le _ _ n 0 z).trans
        (add_le_add (hQ N h (.inl k) n hn z) (hQ N h (.inr (p k)) n hn z))
  have hjet (N L h m : ℕ) (hm : m + L ≤ N)
      (w : List (Fin 3 × Fin 3)) (hw : w.length ≤ L) (t : ℝ) (ht : a ≤ t) (y : UnitSphere) :
      |iteratedDerivWithin m (fun u ↦ scaledSphereWord J w (fun z ↦ A u z) y) (Ici a) t| ≤
        B L * (Fintype.card ι + 1 : ℝ) * (2 * W N h t) := by
    let S := Metric.ball y (min (b / J) (3 * D / J))
    have hy : y ∈ S := Metric.mem_ball_self (lt_min (div_pos hb (zero_lt_one.trans_le hJ))
      (chart_taper_inner_pos hJ hD))
    let Ay := sumChartTaperedJointMean hJ hD Finset.univ (fun k : Option ι ↦ k.elim y p) (R y)
    have heq (u : ℝ) (hu : a ≤ u) : EqOn (fun z : UnitSphere ↦ A u z) (fun z : UnitSphere ↦ Ay u z) S := by
      intro z hz
      have hh := inwardPacketHeatSourceAmbient_re_eq_local_sum hJ hD hb hbe heJ P d Λ c ℓ
        H hH F p i y u hu z hz
      refine hh.trans ?_
      apply congrFun (congrFun (congrArg (sumChartTaperedJointMean hJ hD Finset.univ
        (fun k : Option ι ↦ k.elim y p)) ?_) u) (z : Space)
      funext k
      cases k with
      | none => rfl
      | some k =>
        exact inwardOscillatoryHeatProfile_eq_sub_inwardLogHeatProfile P d Λ c ℓ (F k)
          (fun j ↦ inwardChartSlowPotential (p k) J hb hbe (H j))
          (fun j ↦ contDiffOn_inwardChartSlowPotential (p k) hb hbe heJ (hH j)) i
    have htime : EqOn (fun u ↦ scaledSphereWord J w (fun z ↦ A u z) y)
        (fun u ↦ scaledSphereWord J w (fun z ↦ Ay u z) y) (Ici a) :=
      fun u hu ↦ scaledSphereWord_eqOn_of_isOpen J w Metric.isOpen_ball (heq u hu) hy
    rw [iteratedDerivWithin_congr htime ht]
    simpa only [Finset.card_univ, Fintype.card_option, Nat.cast_add, Nat.cast_one] using
      hsource L hJ hD Finset.univ (fun k : Option ι ↦ k.elim y p) (R y) (fun u ↦ 2 * W N h u)
        (fun u hu ↦ mul_pos (by norm_num) (hW N h u hu)) m 0
        (fun k _ n hn z ↦ hR N h y k n (hn.trans hm) z) w hw t ht y
  refine ⟨fun m L h w hw t ht y ↦ (hjet (m + L) L h m le_rfl w hw t ht y).trans_eq
    (by dsimp only [W]; ac_rfl), ?_⟩
  have hA : ContDiffOn ℝ ∞ (uncurry A) (Ici a ×ˢ (univ : Set Space)) :=
    Complex.reCLM.contDiff.comp_contDiffOn
      (contDiffOn_inwardPacketHeatSourceAmbient P d Λ c ℓ H hH F p
        (chart_taper_inner_pos hJ hD) (chart_taper_inner_lt_outer hJ hD) hb hbe heJ i)
  obtain ⟨f₀, hf₀, htrace⟩ := exists_contDiff_eqOn_timeSlab_unitSphere
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hA)
  let f := fun (t : ℝ) (x : Space) ↦ (f₀ (t, x)).re
  have hf : ContDiff ℝ ∞ (uncurry f) := Complex.reCLM.contDiff.comp hf₀
  have he (t : ℝ) (ht : a ≤ t) (y : UnitSphere) : f t y = A t y :=
    (congrArg Complex.re (htrace ⟨t, ht⟩ y)).trans (Complex.ofReal_re _)
  have hdec : HasScaledSphereSourceDecay J a (D₁ ^ 2) f := by
    apply HasScaledSphereSourceDecay.congr (f := A) _ (fun t ht y ↦ (he t ht y).symm)
    intro w h
    let N := w.length
    refine ⟨B N * (Fintype.card ι + 1 : ℝ) * 2 * inwardLogHeatBudget i N (C N h) * D₁ ^ (8 * (i - 2)),
      ?_, ?_⟩
    · have := hB N
      have := inwardLogHeatBudget_pos i N (hC N h)
      positivity
    · intro t ht y
      simpa only [iteratedDerivWithin_zero, zero_add, W, mul_assoc] using
        hjet N N h 0 (by rw [zero_add]) w le_rfl t ht y
  have hb₁ : 1 ≤ D₁ ^ 2 := one_le_pow₀ hD₁
  have heU (t : ℝ) (ht : a ≤ t) (y : UnitSphere) :
      angularHeatInverse (1 / (2 * J)) (D₁ ^ 2) a f t y = U t y :=
    angularHeatInverse_congr_on_timeSlab he ht y
  obtain ⟨G, hG, hGf⟩ := exists_contDiffOn_angularHeatInverse_joint_extension hf
    (zero_lt_one.trans_le hJ) ha hb₁ (zero_lt_one.trans_le hb₁) le_rfl hdec
  refine ⟨G, hG, fun t ht y ↦ (hGf t ht y).trans (heU t ht y), ?_⟩
  intro m L h w hw t ht y
  let N := L + 3 * m
  let L₀ := L + 2 * m
  let M := B L₀ * (Fintype.card ι + 1 : ℝ) * 2 * inwardLogHeatBudget i N (C N (h + 2))
  have hforcing (k : ℕ) (hk : k ≤ m) (v : List (Fin 3 × Fin 3)) (hv : v.length ≤ L₀)
      (t : ℝ) (ht : a ≤ t) (y : UnitSphere) :
      |iteratedDerivWithin k (fun u ↦ scaledSphereWord J v (fun z ↦ f u z) y) (Ici a) t| ≤
        M * D₁ ^ (8 * (i - 2)) * ((1 + t / D₁ ^ 2) ^ (h + 2))⁻¹ := by
    have heq : EqOn (fun u ↦ scaledSphereWord J v (fun z ↦ f u z) y)
        (fun u ↦ scaledSphereWord J v (fun z ↦ A u z) y) (Ici a) :=
      fun u hu ↦ congrFun (congrArg (scaledSphereWord J v) (funext (he u hu))) y
    rw [iteratedDerivWithin_congr heq ht]
    have hN : k + L₀ ≤ N := by dsimp only [L₀, N]; omega
    exact (hjet N L₀ (h + 2) k hN v hv t ht y).trans_eq (by dsimp only [W, M]; ac_rfl)
  obtain ⟨_, _, _, hbound⟩ := hinverse m h (i - 2) L M hJ hD₁ ha hf hdec hforcing
  have htime : (fun z : UnitSphere ↦ iteratedDerivWithin m (fun u ↦ U u z) (Ici a) t) =
      fun z : UnitSphere ↦ iteratedDerivWithin m
        (fun u ↦ angularHeatInverse (1 / (2 * J)) (D₁ ^ 2) a f u z) (Ici a) t :=
    funext fun z ↦ iteratedDerivWithin_congr (fun u hu ↦ (heU u hu z).symm) ht
  rw [htime]
  exact (hbound w hw t ht y).trans_eq (by dsimp only [M, N, L₀]; ac_rfl)

/-- Earlier potential jets also give the chart source estimate directly.
The velocity followed by the source derivative uses at most two extra
slow derivatives and one extra lattice weight. -/
theorem jetSeminorm_inwardLogHeatProfile_le_of_potential_jets (P d Λ : ℕ)
    (F H Gb : ℕ → SlowProfile a) (i n q h : ℕ) (z : profileDomain a) (hz : 0 ≤ z.val.1)
    {D₁ CF CH CG : ℝ} (hD₁ : 1 ≤ D₁) (hCF : 0 ≤ CF) (hCH : 0 ≤ CH) (hCG : 0 ≤ CG)
    (hF : ∀ j, j + 1 < i → ∀ k ≤ n + 2, ∀ w ≤ q + 1,
      (F j).jetSeminorm k w z ≤ CF * D₁ ^ (8 * j) / (1 + z.val.1) ^ (2 * i + h))
    (hH : ∀ j, j + 2 < i → ∀ k ≤ n + 2,
      (H j).jetSeminorm k q z ≤ CH * D₁ ^ (8 * j + 2) / (1 + z.val.1 / D₁ ^ 2) ^ (2 * i + h))
    (hGb : ∀ j, j + 2 < i → ∀ k ≤ n + 1,
      (Gb j).jetSeminorm (k + 1) q z ≤ CG * (1 + z.val.1) ^ j) :
    let C := 2 * (|(d : ℝ)⁻¹| + 1) * CF + 2 * CH + 2 * CG
    (inwardLogHeatProfile P d Λ F H Gb i).jetSeminorm n q z ≤
      inwardLogBudget i (n + 1) C * D₁ ^ (8 * (i - 2)) * ((1 + z.val.1 / D₁ ^ 2) ^ h)⁻¹ := by
  intro C
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  obtain ⟨hf, hs, hg⟩ := inwardVelocityFactor_bounds_of_potential_jets P d Λ F H Gb i (n + 1) q h
    z hz hD₁ hCF hCH hCG hF hH hGb
  refine jetSeminorm_inwardLogHeatProfile_le P d Λ F H Gb i n q h z hz hD₁ hC ?_
  intro j hj k hk v
  cases v with
  | fast => exact hf j hj k hk
  | slow => exact hs j hj k hk
  | radial => exact hg j hj k hk

end NLW
