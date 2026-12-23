module

public import NLW.Acoustic.BaseFamilySeedCoreAssembly
public import NLW.Acoustic.OddExponentParameter
public import NLW.Radial.CutScale
import all NLW.Acoustic.OddExponentParameter
import NLW.Angular.InwardSelectedCollarTrace
import NLW.Radial.Principal
import NLW.Radial.ScaleLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The first jet of the approximation under the seed

Section 3.2, (3.10), and Corollary 4.4: the derivative of the scaled background potential `G_b` of a
regular radial background is `R / 2` with `R = 2 ∂_κ G_b` and `1 < κ R ≤ 257` on `1/2 ≤ κ ≤ 8K`, for
all small `ε` and every odd exponent in the rounding interval. A tapered correction of size `O(ε)`
with radial derivative `O(ε)` changes `κ R` by `O(ε K)`, so twice the radial derivative of the
approximation, in the same convention, is at least `1/(2 max(1, κ))`. Its first jet is polynomial in
`1/ε` if the first jet of the correction is.
-/

public section

noncomputable section

open Filter Function Set
open scoped ContDiff Topology RealInnerProductSpace

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Chart" => ℝ × ℝ × Space
local notation "Cover" => Angles × ℝ × Space

/-- Section 3.2, (3.10), with Section 2.1, (2.5): for all small `ε` and every odd `p` in the
rounding interval, the radial derivative of the scaled background potential of any regular radial
background is half of a number `R` with `1 < κ R ≤ 257`, for `1/2 ≤ κ ≤ 8K`. -/
theorem eventually_hasDerivAt_seedRadialPotential_bounds {ℓ : ℝ} (hℓ : 0 < ℓ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      let α : ℝ := 2 / ((p : ℝ) - 1)
      let L := ε ^ 2 * ℓ
      ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → Function.Even g →
        (∀ x ≠ 0, HasDerivAt (deriv g) (radialField α x (deriv g x)) x) →
        ∀ κ ∈ Icc (1 / 2) (8 * radialCut ε), ∃ R : ℝ,
          HasDerivAt (seedRadialPotential α L g) (R / 2) κ ∧ 1 < κ * R ∧ κ * R ≤ 257 := by
  filter_upwards [self_mem_nhdsWithin, eventually_three_lt_radial_scale hℓ,
    eventually_radial_principal hℓ (by norm_num : (0 : ℝ) < 1 / 2)] with ε hε hlarge hprin
  intro p _ hround α L g hg hge hode κ hκ
  have hε' : 0 < ε := hε
  unfold oddExponentParameter at hround
  have hp5 : (5 : ℝ) < p := by linarith only [(abs_le.mp hround).1, hlarge]
  have hp0 : (0 : ℝ) < (p : ℝ) - 1 := by linarith only [hp5]
  have hα : 0 < α := div_pos two_pos hp0
  have hαhalf : α < 1 / 2 := (div_lt_iff₀ hp0).2 (by linarith only [hp5])
  have hL : 0 < L := mul_pos (pow_pos hε' 2) hℓ
  have hinv : |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 := by
    have h1 : 1 / α = ((p : ℝ) - 1) / 2 := one_div_div _ _
    rw [h1]
    obtain ⟨h2, h3⟩ := abs_le.mp hround
    exact abs_le.mpr ⟨by linarith only [h2], by linarith only [h3]⟩
  have hv : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hg).2
  have hv0 : deriv g 0 = 0 := by
    have h1 := deriv_comp_neg g 0
    have h2 : (fun x ↦ g (-x)) = g := funext hge
    rw [h2, neg_zero] at h1
    linarith only [h1]
  have hcomp := radial_comparison_of_smooth_axis_solution hα (hαhalf.trans (by norm_num)) hv hv0
    hode
  obtain ⟨-, h1, h2, -⟩ := hprin α hα hαhalf hinv
    (abs_log_rounded_radial_scale_sub_inv_le hα hαhalf hL hinv) (deriv g)
    (fun t ht ↦ (hcomp t ht).1) (fun t ht ↦ (hcomp t ht).2) κ hκ
  exact ⟨_, hasDerivAt_seedRadialPotential hα hL ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hκ.1)
    (hg.differentiable (by simp) _).hasDerivAt, h1, h2⟩

/-- The derivative of the taper of the approximation, with the scale of its transition (Section
6.1). -/
theorem exists_abs_mul_deriv_acousticRamp_le :
    ∃ B ≥ (0 : ℝ), ∀ K > 0, ∀ κ ∈ Icc 0 (K / 2),
      |κ * deriv (acousticRamp (K / 4) (K / 2)) κ| ≤ B := by
  have hc : Continuous fun u ↦ |deriv Real.smoothTransition u| :=
    ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).abs
  obtain ⟨u, -, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (-1 : ℝ) ≤ 1)) hc.continuousOn
  refine ⟨2 * |deriv Real.smoothTransition u|, by positivity, fun K hK κ hκ ↦ ?_⟩
  have hs : (κ - K / 4) / (K / 2 - K / 4) ∈ Icc (-1 : ℝ) 1 := by
    have h : 0 < K / 2 - K / 4 := by linarith only [hK]
    exact ⟨(le_div_iff₀ h).2 (by linarith only [hκ.1]), (div_le_iff₀ h).2 (by linarith only [hκ.2])⟩
  have h1 : HasDerivAt (fun t : ℝ ↦ (t - K / 4) / (K / 2 - K / 4)) (1 / (K / 2 - K / 4)) κ :=
    ((hasDerivAt_id' κ).sub_const _).div_const _
  have h2 := (((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    ((κ - K / 4) / (K / 2 - K / 4))).hasDerivAt.comp κ h1).deriv
  change deriv (acousticRamp (K / 4) (K / 2)) κ = _ at h2
  rw [h2, mul_comm (deriv _ _), ← mul_assoc, abs_mul]
  refine mul_le_mul ?_ (hmax hs) (abs_nonneg _) (by norm_num)
  rw [show K / 2 - K / 4 = K / 4 by ring, abs_of_nonneg (mul_nonneg hκ.1 (by positivity)),
    mul_one_div, div_le_iff₀ (by positivity)]
  linarith only [hκ.2]

/-- The first derivative of the approximation on a clock orbit. -/
theorem fderiv_seedShellBase_apply {K ε R κ : ℝ} {Ω : Angles} {Gb : ℝ → ℝ} {P : Cover → ℝ}
    {θ : Angles} {y : Space} (hG : HasDerivAt Gb (R / 2) κ)
    (hP : DifferentiableAt ℝ P (θ, κ, y)) (v : Chart) :
    fderiv ℝ (seedShellBase K ε Ω Gb P θ) (0, κ, y) v =
      R / 2 * v.2.1 + ((1 - acousticRamp (K / 4) (K / 2) κ) *
        fderiv ℝ P (θ, κ, y) (v.1 • (ε⁻¹ • Ω), v.2) -
          deriv (acousticRamp (K / 4) (K / 2)) κ * v.2.1 * P (θ, κ, y)) := by
  have hk : HasFDerivAt (fun q : Chart ↦ q.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ Space).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space)))
      (0, κ, y) := hasFDerivAt_fst.comp (0, κ, y) hasFDerivAt_snd
  have h1 := HasDerivAt.comp_hasFDerivAt (0, κ, y) (f := fun q : Chart ↦ q.2.1) hG hk
  have hr : HasDerivAt (fun t ↦ 1 - acousticRamp (K / 4) (K / 2) t)
      (-deriv (acousticRamp (K / 4) (K / 2)) κ) κ :=
    (((contDiff_acousticRamp (K / 4) (K / 2)).differentiable (by simp) κ).hasDerivAt).const_sub 1
  have h2 := HasDerivAt.comp_hasFDerivAt (0, κ, y) (f := fun q : Chart ↦ q.2.1) hr hk
  have ho : HasFDerivAt (fun q : Chart ↦ (q.1 • (ε⁻¹ • Ω) + θ, q.2))
      (((ContinuousLinearMap.fst ℝ ℝ (ℝ × Space)).smulRight (ε⁻¹ • Ω)).prod
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))) (0, κ, y) :=
    ((hasFDerivAt_fst.smul_const (ε⁻¹ • Ω)).add_const θ).prodMk hasFDerivAt_snd
  have hP' : HasFDerivAt P (fderiv ℝ P (θ, κ, y))
      ((fun q : Chart ↦ (q.1 • (ε⁻¹ • Ω) + θ, q.2)) (0, κ, y)) := by
    simpa only [zero_smul, zero_add] using hP.hasFDerivAt
  have h3 := hP'.comp (0, κ, y) ho
  have h := (h1.add (h2.mul h3)).fderiv
  change fderiv ℝ (seedShellBase K ε Ω Gb P θ) (0, κ, y) = _ at h
  rw [h]
  change R / 2 * v.2.1 + ((1 - acousticRamp (K / 4) (K / 2) κ) *
    fderiv ℝ P (θ, κ, y) (v.1 • (ε⁻¹ • Ω), v.2) + P ((0 : ℝ) • (ε⁻¹ • Ω) + θ, κ, y) *
      (-deriv (acousticRamp (K / 4) (K / 2)) κ * v.2.1)) = _
  rw [zero_smul, zero_add]
  ring

/-- The first-order bounds of a correction `P` of the radial background, before the taper (Section
4.2, Section 6.1). It is regular for `low < κ < K`. For `κ ≤ K/2` its value and radial derivative
are at most `b`, and its derivatives along the clock and along the sphere of radius `J` are at most
`m`. -/
structure SeedCorrectionBounds (b m ε K J low : ℝ) (Ω : Angles) (P : Cover → ℝ) : Prop where
  /-- The regularity used by the outer residual. -/
  regular : ∀ θ : Angles, ∀ κ ∈ Ioo low K, ∀ y : UnitSphere,
    ContDiffAt ℝ 2 P (θ, κ, (y : Space))
  /-- The value is small. -/
  value : ∀ θ : Angles, ∀ κ ∈ Ioc low (K / 2), ∀ y : UnitSphere, |P (θ, κ, (y : Space))| ≤ b
  /-- The radial derivative is small. -/
  radial : ∀ θ : Angles, ∀ κ ∈ Ioc low (K / 2), ∀ y : UnitSphere,
    |fderiv ℝ P (θ, κ, (y : Space)) (0, 1, 0)| ≤ b
  /-- The derivative along the clock orbit. -/
  clock : ∀ θ : Angles, ∀ κ ∈ Ioc low (K / 2), ∀ y : UnitSphere,
    |fderiv ℝ P (θ, κ, (y : Space)) (ε⁻¹ • Ω, 0, 0)| ≤ m
  /-- The tangential derivatives at the physical radius. -/
  tangential : ∀ θ : Angles, ∀ κ ∈ Ioc low (K / 2), ∀ y : UnitSphere, ∀ w : Space, ‖w‖ = 1 →
    ⟪(y : Space), w⟫ = 0 → |J⁻¹ * fderiv ℝ P (θ, κ, (y : Space)) (0, 0, w)| ≤ m

/-- The bounds of two corrections add. This is used for the inward part and the tapered layer part
of the approximation (Corollary 4.4). -/
theorem SeedCorrectionBounds.add {b b' m m' ε K J low : ℝ} {Ω : Angles} {P Q : Cover → ℝ}
    (hK : 0 < K) (hP : SeedCorrectionBounds b m ε K J low Ω P)
    (hQ : SeedCorrectionBounds b' m' ε K J low Ω Q) :
    SeedCorrectionBounds (b + b') (m + m') ε K J low Ω (P + Q) := by
  have hd : ∀ θ : Angles, ∀ κ ∈ Ioc low (K / 2), ∀ y : UnitSphere,
      fderiv ℝ (P + Q) (θ, κ, (y : Space)) =
        fderiv ℝ P (θ, κ, (y : Space)) + fderiv ℝ Q (θ, κ, (y : Space)) := fun θ κ hκ y ↦ by
    have hκ' : κ ∈ Ioo low K := ⟨hκ.1, hκ.2.trans_lt (half_lt_self hK)⟩
    exact fderiv_add ((hP.regular θ κ hκ' y).differentiableAt (by simp))
      ((hQ.regular θ κ hκ' y).differentiableAt (by simp))
  refine ⟨fun θ κ hκ y ↦ (hP.regular θ κ hκ y).add (hQ.regular θ κ hκ y), fun θ κ hκ y ↦
    (abs_add_le _ _).trans (add_le_add (hP.value θ κ hκ y) (hQ.value θ κ hκ y)),
    fun θ κ hκ y ↦ ?_, fun θ κ hκ y ↦ ?_, fun θ κ hκ y w hw hyw ↦ ?_⟩ <;> rw [hd θ κ hκ y]
  · exact (abs_add_le _ _).trans (add_le_add (hP.radial θ κ hκ y) (hQ.radial θ κ hκ y))
  · exact (abs_add_le _ _).trans (add_le_add (hP.clock θ κ hκ y) (hQ.clock θ κ hκ y))
  · change |J⁻¹ * (fderiv ℝ P (θ, κ, (y : Space)) (0, 0, w) +
      fderiv ℝ Q (θ, κ, (y : Space)) (0, 0, w))| ≤ _
    rw [mul_add]
    exact (abs_add_le _ _).trans
      (add_le_add (hP.tangential θ κ hκ y w hw hyw) (hQ.tangential θ κ hκ y w hw hyw))

/-- Corollary 4.4 and Section 6.1: the bounds of the approximation used by the trial segment. The
value and the radial derivative of the correction `P` are `O(ε)`, and its derivatives along the
clock and along the sphere of radius `J` are `O(ε^{-N})`. Then for all small `ε` and every odd
exponent in the rounding interval, the first jet `(R, G_a, G_1, G_2)` of the tapered approximation
has `R ≥ 1/(2 max(1, κ))` and norm `O(ε^{-N})`. -/
theorem eventually_seedShellBase_first_jet {ℓ C T : ℝ} (N : ℕ) (hℓ : 0 < ℓ) (hT : 0 ≤ T) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      let α : ℝ := 2 / ((p : ℝ) - 1)
      let L := ε ^ 2 * ℓ
      let K := radialCut ε
      let J := nullSphereRadius (α * L)
      ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → Function.Even g →
        (∀ x ≠ 0, HasDerivAt (deriv g) (radialField α x (deriv g x)) x) →
        ∀ (low : ℝ) (Ω : Angles) (P : Cover → ℝ), 1 / 2 ≤ low →
          SeedCorrectionBounds (C * ε) (T / ε ^ N) ε K J low Ω P →
          ∀ θ : Angles, ∀ κ ∈ Ioo low (3 / 2 * K), ∀ (y : UnitSphere)
            (e : OrthonormalBasis (Fin 3) ℝ Space), e 0 = (y : Space) →
            let q := acousticOuterFirst (scaledAcousticGraphJet J
              (seedShellBase K ε Ω (seedRadialPotential α L g) P θ) 0 κ y e)
            (1 / 2) / max 1 κ ≤ q.1 ∧ ‖q‖ ≤ (516 + T) / ε ^ N := by
  obtain ⟨B, hB, hramp⟩ := exists_abs_mul_deriv_acousticRamp_le
  have he : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hlim : Tendsto (fun ε : ℝ ↦ (ε * radialCut ε) * C + ε * (2 * B * C)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul, add_zero] using
      (tendsto_mul_radialCut_zero.mul_const C).add (he.mul_const (2 * B * C))
  filter_upwards [self_mem_nhdsWithin, eventually_hasDerivAt_seedRadialPotential_bounds hℓ,
    nhdsWithin_le_nhds (Iio_mem_nhds (one_pos : (0 : ℝ) < 1)),
    hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with ε hε hrad hε₁ hsmall
  intro p hp hround α L K J g hg hge hode low Ω P hlow hP θ κ hκ y e hey
  have hε' : 0 < ε := hε
  have hε₁' : ε < 1 := hε₁
  have hK : 0 < K := radialCut_pos hε'
  have hκh : 1 / 2 < κ := hlow.trans_lt hκ.1
  have hκ₀ : 0 < κ := (by norm_num : (0 : ℝ) < 1 / 2).trans hκh
  obtain ⟨R, hR, hR1, hR2⟩ := hrad p hp hround g hg hge hode κ
    ⟨hκh.le, hκ.2.le.trans (by linarith only [hK])⟩
  have hN : 0 < ε ^ N := pow_pos hε' N
  have hN₁ : ε ^ N ≤ 1 := pow_le_one₀ hε'.le hε₁'.le
  have hTN : 0 ≤ T / ε ^ N := div_nonneg hT hN.le
  let D := fderiv ℝ (seedShellBase K ε Ω (seedRadialPotential α L g) P θ) (0, κ, (y : Space))
  -- The four entries of the first jet.
  have hD : |κ * (2 * D (0, 1, 0)) - κ * R| ≤ 1 / 2 ∧ |D (1, 0, 0)| ≤ T / ε ^ N ∧
      ∀ w : Space, ‖w‖ = 1 → ⟪(y : Space), w⟫ = 0 → |J⁻¹ * D (0, 0, w)| ≤ T / ε ^ N := by
    by_cases hκK : κ ≤ K / 2
    · have hd := (hP.regular θ κ ⟨hκ.1, hκK.trans_lt (half_lt_self hK)⟩ y).differentiableAt
        (by simp)
      have h0 := hP.value θ κ ⟨hκ.1, hκK⟩ y
      have h1 := hP.radial θ κ ⟨hκ.1, hκK⟩ y
      have h2 := hP.clock θ κ ⟨hκ.1, hκK⟩ y
      have h3 := hP.tangential θ κ ⟨hκ.1, hκK⟩ y
      have hχ : |1 - acousticRamp (K / 4) (K / 2) κ| ≤ 1 := by
        have ha : 0 ≤ acousticRamp (K / 4) (K / 2) κ := Real.smoothTransition.nonneg _
        have hb : acousticRamp (K / 4) (K / 2) κ ≤ 1 := Real.smoothTransition.le_one _
        exact abs_le.mpr ⟨by linarith only [hb], by linarith only [ha]⟩
      have hform := fun v : Chart ↦ fderiv_seedShellBase_apply (K := K) (ε := ε) (Ω := Ω) hR hd v
      refine ⟨?_, ?_, fun w hw hyw ↦ ?_⟩
      · have hv : D (0, 1, 0) = _ := hform (0, 1, 0)
        rw [hv]
        simp only [zero_smul, mul_one]
        rw [show κ * (2 * (R / 2 + ((1 - acousticRamp (K / 4) (K / 2) κ) *
            fderiv ℝ P (θ, κ, (y : Space)) (0, 1, 0) -
              deriv (acousticRamp (K / 4) (K / 2)) κ * P (θ, κ, (y : Space))))) - κ * R =
          (2 * κ) * ((1 - acousticRamp (K / 4) (K / 2) κ) *
            fderiv ℝ P (θ, κ, (y : Space)) (0, 1, 0)) -
              2 * ((κ * deriv (acousticRamp (K / 4) (K / 2)) κ) * P (θ, κ, (y : Space))) by ring]
        have t1 : |(2 * κ) * ((1 - acousticRamp (K / 4) (K / 2) κ) *
            fderiv ℝ P (θ, κ, (y : Space)) (0, 1, 0))| ≤ K * (1 * (C * ε)) := by
          rw [abs_mul, abs_mul (1 - _), abs_of_pos (by positivity : 0 < 2 * κ)]
          exact mul_le_mul (by linarith only [hκK])
            (mul_le_mul hχ h1 (abs_nonneg _) zero_le_one) (by positivity) hK.le
        have t2 : |2 * ((κ * deriv (acousticRamp (K / 4) (K / 2)) κ) * P (θ, κ, (y : Space)))| ≤
            2 * (B * (C * ε)) := by
          rw [abs_mul, abs_mul (κ * _), abs_of_pos (two_pos : (0 : ℝ) < 2)]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul (hramp K hK κ ⟨hκ₀.le, hκK⟩) h0 (abs_nonneg _) hB) two_pos.le
        have hs : (ε * K) * C + ε * (2 * B * C) < 1 / 2 := hsmall
        refine (abs_sub _ _).trans ((add_le_add t1 t2).trans (le_of_eq_of_le ?_ hs.le))
        ring
      · have hv : D (1, 0, 0) = _ := hform (1, 0, 0)
        rw [hv]
        simp only [one_smul, mul_zero, zero_mul, zero_add, sub_zero]
        rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) hχ).trans h2
      · have hv : D (0, 0, w) = _ := hform (0, 0, w)
        rw [hv]
        simp only [zero_smul, mul_zero, zero_mul, zero_add, sub_zero]
        rw [mul_left_comm, abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) hχ).trans (h3 w hw hyw)
    · -- Past `K/2` only the radial background remains.
      have hc : ContinuousAt (fun q : Chart ↦ q.2.1) (0, κ, (y : Space)) := by fun_prop
      have hloc : seedShellBase K ε Ω (seedRadialPotential α L g) P θ =ᶠ[𝓝 (0, κ, (y : Space))]
          seedShellBase K ε Ω (seedRadialPotential α L g) (fun _ ↦ 0) θ := by
        filter_upwards [hc.eventually (Ioi_mem_nhds (not_le.mp hκK))] with q hq
        have hq' : K / 2 < q.2.1 := hq
        simp only [seedShellBase, acousticRamp_eq_one (by linarith only [hK] : K / 4 < K / 2)
          hq'.le, sub_self, zero_mul]
      have hform : ∀ v : Chart, D v = R / 2 * v.2.1 := fun v ↦ by
        change fderiv ℝ _ _ v = _
        rw [hloc.fderiv_eq, fderiv_seedShellBase_apply hR (differentiableAt_const _)]
        simp
      refine ⟨?_, ?_, fun w _ _ ↦ ?_⟩
      · rw [hform, show κ * (2 * (R / 2 * ((0, 1, 0) : Chart).2.1)) - κ * R = 0 by
          simp only [mul_one]; ring, abs_zero]
        norm_num
      · rw [hform]
        simpa only [mul_zero, abs_zero] using hTN
      · rw [hform]
        simpa only [mul_zero, abs_zero] using hTN
  obtain ⟨hD1, hD2, hD3⟩ := hD
  obtain ⟨hlo, hhi⟩ := abs_le.mp hD1
  have hlo' : 1 / 2 ≤ κ * (2 * D (0, 1, 0)) := by linarith only [hlo, hR1]
  have hhi' : κ * (2 * D (0, 1, 0)) ≤ 258 := by linarith only [hhi, hR2]
  have hpos : 0 < 2 * D (0, 1, 0) := by
    by_contra! hn
    have := mul_nonpos_of_nonneg_of_nonpos hκ₀.le hn
    linarith only [this, hlo']
  have htan (i : Fin 3) (hi : i ≠ 0) : |J⁻¹ * D (0, 0, e i)| ≤ T / ε ^ N :=
    hD3 (e i) (e.orthonormal.1 i) (hey ▸ e.orthonormal.inner_eq_zero (Ne.symm hi))
  have hle : T / ε ^ N ≤ (516 + T) / ε ^ N :=
    div_le_div_of_nonneg_right (by linarith only) hN.le
  have hR516 : |2 * D (0, 1, 0)| ≤ (516 + T) / ε ^ N := by
    rw [abs_of_pos hpos, le_div_iff₀ hN]
    have h1 : 1 / 2 * (2 * D (0, 1, 0)) ≤ 258 :=
      (mul_le_mul_of_nonneg_right hκh.le hpos.le).trans hhi'
    have h2 : 2 * D (0, 1, 0) * ε ^ N ≤ 2 * D (0, 1, 0) := mul_le_of_le_one_right hpos.le hN₁
    linarith only [h1, h2, hT]
  change (1 / 2) / max 1 κ ≤ 2 * D (0, 1, 0) ∧
    ‖((2 * D (0, 1, 0), D (1, 0, 0), J⁻¹ * D (0, 0, e 1), J⁻¹ * D (0, 0, e 2)) :
      ℝ × ℝ × ℝ × ℝ)‖ ≤ _
  constructor
  · rw [div_le_iff₀ (lt_max_of_lt_left one_pos), mul_comm]
    exact hlo'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hpos.le)
  · simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
    exact ⟨hR516, hD2.trans hle, (htan 1 (by decide)).trans hle, (htan 2 (by decide)).trans hle⟩

end NLW
