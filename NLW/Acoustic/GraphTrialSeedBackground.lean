module

public import NLW.Acoustic.SeedPhysicalChartMatch
public import NLW.Radial.HyperboloidCartesian
public import NLW.Radial.Principal
public import NLW.Radial.JoinedPhysicalInverse
import NLW.Radial.PhysicalJoinedCollar
import NLW.Radial.RatioExpansion
import NLW.Radial.JetBox
import NLW.Acoustic.InteriorCartesianLinearization

/-! # Radial data for the acoustic seed

The regular radial trajectory provides the stationary Cartesian graph, the
conjugating clock and amplitude, and the reference potential on the positive
scaled radial chart. The regular radial reference is not itself the phase
continued through the light cone.
-/

public section

open Filter Function Set
open scoped ContDiff Topology RealInnerProductSpace

namespace NLW

/-- The stationary reference written in the positive scaled coordinate. -/
noncomputable def seedRadialPotential (α L : ℝ) (g : ℝ → ℝ) (κ : ℝ) : ℝ :=
  (g (radialXi α L κ) - radialXi α L κ) / α

/-- Exact matching on radial rays (in particular throughout the open overlap). -/
theorem seedRadialPotential_match {α L : ℝ} (hα : 0 < α) {g : ℝ → ℝ}
    (he : Function.Even g) (κ : ℝ) (ang : UnitSphere) :
    hyperboloidReferenceHeight g (Real.sinh (radialXi α L κ) • (ang : Space)) =
      radialXi α L κ + α * seedRadialPotential α L g κ := by
  rw [hyperboloidReferenceHeight_sinh_smul he (mem_sphere_zero_iff_norm.mp ang.property),
    seedRadialPotential, mul_comm α, div_mul_cancel₀ _ hα.ne']
  ring

/-- All orders of the stationary reference are available at positive `κ`. -/
theorem contDiffAt_seedRadialPotential {α L κ : ℝ} {g : ℝ → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hκ : 0 < κ) (hg : ContDiff ℝ ∞ g) :
    ContDiffAt ℝ ∞ (seedRadialPotential α L g) κ := by
  have h := contDiffAt_radial_xi hα hL hκ
  exact ((hg.contDiffAt.comp κ h).sub h).div_const α

/-- The radial speed in the scaled chart, including its factor of `1/2`. -/
theorem hasDerivAt_seedRadialPotential {α L κ : ℝ} {g v : ℝ → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hκ : 0 < κ)
    (hg : HasDerivAt g (v (radialXi α L κ)) (radialXi α L κ)) :
    HasDerivAt (seedRadialPotential α L g)
      (radialRatio α L v (radialXi α L κ) / 2) κ := by
  have h := hasDerivAt_radial_xi hα hL hκ
  convert (((hg.comp κ h).sub h).div_const α) using 1
  · rfl
  · rw [radialRatio, radialKappa_radialXi hα hL hκ]
    field_simp [hα.ne', hκ.ne']
    ring

/-- The conjugating functions of Section 5.2, normalized at `κ = K`. The regular amplitude, unlike
its punctured formula, has value zero at the center. -/
theorem exists_seedRadialConjugation {α L K : ℝ} {v : ℝ → ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hL : 0 < L) (hK : 0 < K) (hscale : α * L * K < 1)
    (hv : ContDiff ℝ ∞ v) (ho : Function.Odd v)
    (hrange : ∀ y, 0 < y → 0 < v y ∧ v y < 1 - α) :
    let r := fun y => ∫ u in (0 : ℝ)..y, (radialA α (v u))⁻¹
    let rc := r (radialXi α L K)
    ∃ ξ q H d : ℝ → ℝ, LeftInverse ξ r ∧ ContDiff ℝ ∞ ξ ∧ ContDiff ℝ ∞ q ∧
      (∀ y ≠ 0, q y = (1 - radialA α (v (ξ y))) * Real.coth (ξ y) +
        radialA α (v (ξ y)) - radialConjugationB α) ∧
      H = radialConjugationShift α rc (v ∘ ξ) ∘ r ∘ radialXi α L ∧
      d = joinedRegularAmplitude rc ξ q ∘ r ∘ radialXi α L ∧
      H K = 0 ∧ d K = 1 ∧ d (radialKappa α L 0) = 0 ∧
      (∀ κ > 0, ContDiffAt ℝ ∞ H κ ∧ ContDiffAt ℝ ∞ d κ) ∧
      ∀ κ, 0 < radialXi α L κ → r (radialXi α L κ) ≤ rc →
        d κ = radialConjugationAmplitude α rc ξ (r (radialXi α L κ)) := by
  intro r rc
  let A := fun y => radialA α (v y)
  have hb := physical_clock_coefficient_bounds hα hα₁ ho hrange
  have hA : ContDiff ℝ ∞ A :=
    (contDiff_const.sub (contDiff_const.mul (hv.pow 2))).div
      (contDiff_const.sub (hv.pow 2)) (fun y => (hb y).1.ne')
  obtain ⟨ξ, hl, _, hξ0, hξmono, hξ1, hdξ⟩ :=
    exists_normalized_physical_clock hA.continuous (fun y => (hb y).2.1) (fun y => (hb y).2.2)
  have hξ : ContDiff ℝ ∞ ξ := by
    have he : deriv ξ = A ∘ ξ := funext fun y => (hdξ y).deriv
    apply contDiff_infty.mpr
    intro n
    induction n with
    | zero => exact hξ1.of_le (by simp)
    | succ n ih =>
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      exact ⟨fun y => (hdξ y).differentiableAt, by simp, he ▸ (hA.of_le (by simp)).comp ih⟩
  obtain ⟨q, hq, hqe⟩ := exists_smooth_radialConjugationRemainder (α := α) hv ho
    (fun y => (hb y).1.ne')
  let H := radialConjugationShift α rc (v ∘ ξ) ∘ r ∘ radialXi α L
  let d := joinedRegularAmplitude rc ξ (q ∘ ξ) ∘ r ∘ radialXi α L
  have hξc : 0 < radialXi α L K := by
    by_contra! hn
    have he := mul_radial_kappa_eq_exp (ξ := radialXi α L K) hα.ne' hL.ne'
    rw [radialKappa_radialXi hα hL hK] at he
    exact (not_le_of_gt hscale) (he ▸ Real.one_le_exp (by linarith))
  have hAs : ContDiff ℝ ∞ (fun y => (A y)⁻¹) := hA.inv (fun y => (hb y).2.1.ne')
  have hr : ContDiff ℝ ∞ r := by
    have hh (y : ℝ) : HasDerivAt r (A y)⁻¹ y :=
      (hAs.continuous.integral_hasStrictDerivAt 0 y).hasDerivAt
    exact contDiff_infty_iff_deriv.mpr ⟨fun y => (hh y).differentiableAt,
      (funext fun y => (hh y).deriv) ▸ hAs⟩
  refine ⟨ξ, q ∘ ξ, H, d, hl, hξ, hq.comp hξ, ?_, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro y hy
    exact hqe _ (fun he => hy (hξmono.injective (he.trans hξ0.symm)))
  · exact radialConjugationShift_base α rc (v ∘ ξ)
  · change joinedRegularAmplitude rc ξ (q ∘ ξ) rc = 1
    rw [joinedRegularAmplitude, intervalIntegral.integral_same, sub_self, sub_zero,
      Real.exp_zero, hl _, mul_one_div_cancel (Real.sinh_pos_iff.mpr hξc).ne']
  · change joinedRegularAmplitude rc ξ (q ∘ ξ) (r (radialXi α L (radialKappa α L 0))) = 0
    rw [radialXi_radialKappa hα hL]
    have hr0 : r 0 = 0 := intervalIntegral.integral_same
    rw [hr0]
    exact joinedRegularAmplitude_zero hξ0
  · intro κ hκ
    have hx := hr.contDiffAt.comp κ (contDiffAt_radial_xi hα hL hκ)
    exact ⟨(contDiff_radialConjugationShift (hv.comp hξ)).contDiffAt.comp κ hx,
      (contDiff_joinedRegularAmplitude hξ (hq.comp hξ)).contDiffAt.comp κ hx⟩
  · intro κ hκ hrκ
    have hp (s : ℝ) (hs : s ∈ Icc (r (radialXi α L κ)) rc) : 0 < ξ s :=
      hκ.trans_le ((hl _).symm.trans_le (hξmono.monotone hs.1))
    apply joinedRegularAmplitude_eq_radialConjugationAmplitude hrκ hp
      (hA.continuous.comp hξ.continuous).continuousOn (fun s _ => hdξ s)
    exact fun s hs => hqe (ξ s) (hp s hs).ne'

/-- **The exact phase inside the cone** (Section 6.1): for the rounded odd exponent, the regular
radial solution supplies the stationary ball background, the overlap identity and the background
part of `seed_similarity_graph_full_cone_margin`, with `c = 1`. The numerical reserves hold for any
fixed proposed correction bound `B` and outer budget constants `m`, `M`, `A`; this does not assert
the continued outer budget. -/
theorem eventually_exists_graphTrialSeedBackground {ℓ B m M A : ℝ}
    (hℓ : 0 < ℓ) (hB : 0 ≤ B) (hm : 0 < m) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      let L := ε ^ 2 * ℓ
      let K := radialCut ε
      ∃ p : ℕ, Odd p ∧ 5 < p ∧
        |(p : ℝ) - (1 + 2 * L * Real.exp (1 / ε))| ≤ 1 ∧
        let α : ℝ := 2 / ((p : ℝ) - 1)
        0 < ε ∧ 0 < α ∧ α < 1 ∧ α ≤ ε ∧ 0 < L ∧ 0 < K ∧ α * L < 1 ∧
        α * L * K ≤ 1 / 2 ∧ ε * B ≤ 1 / 3 ∧ α * ε * B ≤ 1 ∧
        α * (K * M ^ 2 + 4 * A ^ 2) ≤ m ∧
        ∃ v g : ℝ → ℝ, ContDiff ℝ ∞ v ∧ Function.Odd v ∧
          (∀ x ≠ 0, HasDerivAt v (radialField α x (v x)) x) ∧
          (∀ x > 0, 0 < v x ∧ v x < 1 - α) ∧
          ContDiff ℝ ∞ g ∧ Function.Even g ∧ deriv g = v ∧
          g (radialXi α L 1) = radialXi α L 1 ∧
          let gb := hyperboloidReferenceHeight g
          let Gb := seedRadialPotential α L g
          ContDiff ℝ ∞ gb ∧ (∀ κ > 0, ContDiffAt ℝ ∞ Gb κ) ∧
          (∀ κ ∈ Ioo (K / 2) (2 * K), ∀ ang : UnitSphere,
            gb (Real.sinh (radialXi α L κ) • (ang : Space)) = radialXi α L κ + α * Gb κ) ∧
          (∀ y : Space, let x := similarityToHyperboloid y
            DifferentiableAt ℝ gb x ∧
              1 * α ≤ 1 - ‖hyperboloidDualVector x (gradient gb x)‖ ^ 2) ∧
          ∀ κ ∈ Icc (K / 2) (2 * K), 1 / (4 * K) ≤ deriv Gb κ ∧ deriv Gb κ ≤ 257 / K := by
  have he : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hBlim : Tendsto (fun ε : ℝ => ε * B) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul] using he.mul_const B
  have hMlim : Tendsto (fun ε : ℝ => ε * (radialCut ε * M ^ 2 + 4 * A ^ 2))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_add, mul_assoc, zero_mul, add_zero] using
      (tendsto_mul_radialCut_zero.mul_const (M ^ 2)).add (he.mul_const (4 * A ^ 2))
  filter_upwards [eventually_exists_regular_radial_principal hℓ (c := 1) zero_lt_one,
    eventually_rounded_radial_scale_le_pow hℓ 1, self_mem_nhdsWithin,
    tendsto_radialCut_atTop.eventually_ge_atTop 2,
    (tendsto_sq_mul_radialCut_zero ℓ).eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)),
    hBlim.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / 3 by norm_num)),
    hMlim.eventually (Iio_mem_nhds hm)] with ε hprincipal hpow hε hK₂ hLK hεB houter
  intro L K
  obtain ⟨p, hodd, hp, hround, hα, hαhalf, hinv, _, hαL, _, v, g, hv, hvo, hv0, _,
    hode, hrange, hg, hge, hgv, hgn, hprincipal⟩ := hprincipal
  let α : ℝ := 2 / ((p : ℝ) - 1)
  have hε' : 0 < ε := hε
  have hK : 0 < K := radialCut_pos hε'
  have hL : 0 < L := mul_pos (pow_pos hε' _) hℓ
  have hα₁ : α < 1 := hαhalf.trans (by norm_num)
  have hαε : α ≤ ε := by simpa only [pow_one] using hpow α hα hinv
  have hLK' : L * K < 1 / 2 := hLK
  have hscale : α * L * K ≤ 1 / 2 := by
    rw [mul_assoc]
    exact (mul_le_of_le_one_left (mul_nonneg hL.le hK.le) hα₁.le).trans hLK'.le
  have hεB' : ε * B < 1 / 3 := hεB
  have hbudget : α * ε * B ≤ 1 := by
    rw [mul_assoc]
    exact (mul_le_of_le_one_left (mul_nonneg hε'.le hB) hα₁.le).trans
      (hεB'.le.trans (by norm_num))
  have hout : α * (K * M ^ 2 + 4 * A ^ 2) ≤ m :=
    (mul_le_mul_of_nonneg_right hαε (by positivity)).trans (le_of_lt houter)
  have hb (x : ℝ) (hx : 0 < x) : 0 < v x ∧ v x < 1 - α :=
    ⟨(hrange x hx).1, (hrange x hx).2.1⟩
  refine ⟨p, hodd, hp, hround, hε', hα, hα₁, hαε, hL, hK, hαL, hscale, hεB'.le, hbudget,
    hout, v, g, hv, hvo, hode, hb, hg, hge, hgv, hgn,
    contDiff_hyperboloidReferenceHeight hg hge, fun κ hκ => contDiffAt_seedRadialPotential hα hL hκ hg,
    fun κ _ ang => seedRadialPotential_match hα hge κ ang, ?_, ?_⟩
  · apply hyperboloidReferenceHeight_interior_premises hg hge
    rw [hgv]
    exact fun _ ht => radial_slope_gap hα hα₁ hv0 hb ht
  · intro κ hκ
    have hκ₀ : 0 < κ := (half_pos hK).trans_le hκ.1
    have hK₂' : 2 ≤ K := hK₂
    have hκ' : κ ∈ Icc 1 (8 * K) :=
      ⟨(show 1 ≤ K / 2 by linarith only [hK₂']).trans hκ.1,
        hκ.2.trans (by linarith only [hK])⟩
    obtain ⟨_, hlo, hhi, hR, _⟩ := hprincipal κ hκ'
    have hg' := (hg.differentiable (by simp) (radialXi α L κ)).hasDerivAt
    rw [hgv] at hg'
    rw [(hasDerivAt_seedRadialPotential hα hL hκ₀ hg').deriv]
    constructor
    · apply (div_le_iff₀ (by positivity)).2
      have := mul_le_mul_of_nonneg_right hκ.2 hR.le
      linarith only [this, hlo]
    · apply (le_div_iff₀ hK).2
      have := mul_le_mul_of_nonneg_right hκ.1 hR.le
      linarith only [this, hhi]

/-- The regular radial branch cannot meet an outer radial upper budget all
 the way to the cone if the added correction has bounded radial derivative.
The departing comparison must replace this singular branch, not merely
perturb its first jet by a uniformly small amount. -/
theorem seedRadialPotential_not_bounded_radial_budget
    {α L K B M : ℝ} {g v f : ℝ → ℝ} (hα : 0 < α) (hL : 0 < L) (hK : 0 < K)
    (hg : ∀ x, HasDerivAt g (v x) x) (hv : ∀ x > 0, v x < 1 - α)
    (hf : ∀ κ ∈ Ioo 0 K, DifferentiableAt ℝ f κ)
    (hB : ∀ κ ∈ Ioo 0 K, |deriv f κ| ≤ B) :
    ¬ ∀ κ ∈ Ioo 0 K, deriv (fun k => seedRadialPotential α L g k + f k) κ ≤ M := by
  intro hM
  let κ := min (K / 2) (min (1 / (2 * (α * L))) (1 / (2 * (|M + B| + 1))))
  have hκ : 0 < κ := lt_min (half_pos hK) (lt_min (by positivity) (by positivity))
  have hκ₁ : κ ∈ Ioo 0 K := ⟨hκ, (min_le_left _ _).trans_lt (half_lt_self hK)⟩
  have hκ₂ : κ ≤ 1 / (2 * (α * L)) := (min_le_right _ _).trans (min_le_left _ _)
  have hκ₃ : κ ≤ 1 / (2 * (|M + B| + 1)) := (min_le_right _ _).trans (min_le_right _ _)
  have hξ : 0 < radialXi α L κ := by
    by_contra! hn
    have he := mul_radial_kappa_eq_exp (ξ := radialXi α L κ) hα.ne' hL.ne'
    rw [radialKappa_radialXi hα hL hκ] at he
    have h := (le_div_iff₀ (by positivity : 0 < 2 * (α * L))).mp hκ₂
    have hl := Real.one_le_exp (show 0 ≤ -2 * radialXi α L κ by linarith)
    rw [← he] at hl
    linarith only [hl, h]
  have hd := hasDerivAt_seedRadialPotential hα hL hκ (hg (radialXi α L κ))
  have hh := hM κ hκ₁
  change deriv (seedRadialPotential α L g + f) κ ≤ M at hh
  rw [(hd.add (hf κ hκ₁).hasDerivAt).deriv] at hh
  have hub : radialRatio α L v (radialXi α L κ) / 2 ≤ M + B := by
    linarith only [hh, (abs_le.mp (hB κ hκ₁)).1]
  have hlo : 1 / (2 * κ) < radialRatio α L v (radialXi α L κ) / 2 := by
    rw [radialRatio, radialKappa_radialXi hα hL hκ, div_div]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have h := mul_lt_mul_of_pos_right (show α < 1 - v (radialXi α L κ) by
      linarith only [hv _ hξ]) (show 0 < 2 * κ by positivity)
    linarith only [h]
  have hle : |M + B| + 1 ≤ 1 / (2 * κ) := by
    apply (le_div_iff₀ (by positivity)).2
    have h := (le_div_iff₀ (by positivity : 0 < 2 * (|M + B| + 1))).mp hκ₃
    linarith only [h]
  linarith only [hle, hlo, hub, le_abs_self (M + B)]

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Seed" => Angles × ℝ × Space

/-- The real-valued polar readback uses the total inverse. A zero amplitude
at the axis therefore forces zero there, regardless of the chosen lift. -/
theorem seedBallCorrection_axis_of_amplitude_zero {α L ε : ℝ} {Ω : Angles}
    {Θ : ℝ → Angles} {H d : ℝ → ℝ} {F : Seed → ℝ}
    (hd : d (radialKappa α L 0) = 0) (a : ℝ) :
    seedBallCorrection α L ε Ω Θ H d F (a, 0) = 0 := by
  have hzero : seedHyperboloidRadius 0 = 0 := by
    change Real.arsinh ‖(0 : Space)‖ = 0
    rw [norm_zero, Real.arsinh_zero]
  simp only [seedBallCorrection, acousticOuterFieldToBall, hzero, hd, inv_zero, zero_mul]

/-- The stationary radial background supplies all its differentiability and
spacelike-gap terms in the time-zero interior budget. Only first derivatives
of the Cartesian readback of `F` enter the two smallness bounds. -/
theorem seed_interior_budget_of_radial_background {α L K ε B : ℝ} {Ω : Angles}
    {g H d : ℝ → ℝ} {F : Seed → ℝ} (hg : ContDiff ℝ ∞ g) (he : Function.Even g)
    (hgap : ∀ r ≥ 0, α ≤ 1 - deriv g r ^ 2)
    (hF : ∀ θ : Angles, ∀ y : Space, ‖y‖ ≤ interiorSimilarityRadius α L K →
      let f := seedBallCorrection α L ε Ω (fun a ↦ a • (ε⁻¹ • Ω) + θ) H d F
      let x := similarityToHyperboloid y
      DifferentiableAt ℝ f (0, x) ∧
        ‖hyperboloidDualVector x (gradient (fun u ↦ f (0, u)) x)‖ ≤ B ∧
        |fderiv ℝ f (0, x) (1, 0)| ≤ B) :
    ∀ θ : Angles, ∀ y : Space, ‖y‖ ≤ interiorSimilarityRadius α L K →
      let f := seedBallCorrection α L ε Ω (fun a ↦ a • (ε⁻¹ • Ω) + θ) H d F
      let x := similarityToHyperboloid y
      let gb := hyperboloidReferenceHeight g
      DifferentiableAt ℝ gb x ∧ DifferentiableAt ℝ f (0, x) ∧
        1 * α ≤ 1 - ‖hyperboloidDualVector x (gradient gb x)‖ ^ 2 ∧
        ‖hyperboloidDualVector x (gradient (fun u ↦ f (0, u)) x)‖ ≤ B ∧
        |fderiv ℝ f (0, x) (1, 0)| ≤ B := by
  intro θ y hy
  obtain ⟨hgb, hw⟩ := hyperboloidReferenceHeight_interior_premises hg he hgap y
  obtain ⟨hf, hs, ht⟩ := hF θ y hy
  exact ⟨hgb, hf, hw, hs, ht⟩

/-- At any finite order (in particular `trialWaveBallOrder 2 + 3`), Cartesian
regularity of the correction suffices for the interior chart input `hu`.
The hyperbolic coordinate change uses `‖y‖²` and is smooth at the axis. -/
theorem seed_interior_chart_regular_of_radial_background {n : ℕ∞ω}
    {α L K ε : ℝ} {g : ℝ → ℝ} {f : Slow → ℝ}
    (hn : n ≤ ∞) (hα : 0 < α) (hL : 0 < L) (hK : 0 < K)
    (hg : ContDiff ℝ ∞ g) (he : Function.Even g) {z : Slow}
    (hz : ‖z.2‖ ≤ interiorSimilarityRadius α L K)
    (hf : ContDiffAt ℝ n f (z.1, similarityToHyperboloid z.2)) :
    ContDiffAt ℝ n (fun q : Slow ↦ interiorSimilarityGraph
      (seedBallGraph α ε (hyperboloidReferenceHeight g) (fun p ↦ f (q.1, p.2)))
      (0, q.2)) z := by
  have hr : interiorSimilarityRadius α L K < 1 := by
    unfold interiorSimilarityRadius
    rw [div_lt_iff₀ (by positivity)]
    linarith only [mul_pos (mul_pos hα hL) hK]
  have hy := hz.trans_lt hr
  have hx : ContDiffAt ℝ n (fun q : Slow ↦ similarityToHyperboloid q.2) z :=
    ((contDiffAt_similarityToHyperboloid_of_norm_lt_one hy).of_le hn).comp z contDiffAt_snd
  have hφ := (contDiffAt_fst (n := n) (p := z)).prodMk hx
  have hgb : ContDiffAt ℝ n (fun q : Slow ↦ hyperboloidReferenceHeight g
      (similarityToHyperboloid q.2)) z :=
    (((contDiff_hyperboloidReferenceHeight hg he).of_le hn).contDiffAt).comp z hx
  have hN : ContDiffAt ℝ n (fun q : Slow ↦ 1 - ‖q.2‖ ^ 2) z :=
    contDiffAt_const.sub ((contDiff_norm_sq ℝ).contDiffAt.comp z contDiffAt_snd)
  have hpos : 0 < 1 - ‖z.2‖ ^ 2 := by
    nlinarith only [mul_pos (sub_pos.mpr hy) (show 0 < 1 + ‖z.2‖ by positivity)]
  have hf' : ContDiffAt ℝ n (fun q : Slow ↦ f (q.1, similarityToHyperboloid q.2)) z :=
    hf.comp z hφ
  simp only [interiorSimilarityGraph, seedBallGraph]
  have hmul : ContDiffAt ℝ n (fun q : Slow ↦ (α * ε / 2) *
      f (q.1, similarityToHyperboloid q.2)) z := contDiffAt_const.mul hf'
  exact (hgb.add hmul).add ((hN.log hpos.ne').div_const 2)

end NLW
