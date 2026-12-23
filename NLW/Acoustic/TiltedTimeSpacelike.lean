module

public import NLW.Acoustic.TiltedTimeNegative
import all NLW.Acoustic.OutwardFoliationRadial
import all NLW.Acoustic.TimeLineClosePerturbed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The tilted foliation of the base family

Lemma 6.5 and Theorem 3; Section 4.1, (4.8). The solution of the interior problem is exact only
above the tilted graph near `s = s₁`, and round spheres are spacelike only below the height one. For
the base family of Theorem 2 this module gives one time function `τ` with initial levels inside the
region of exactness, whose levels are tilted graphs and, near and outside the light cone, round
spheres. They are spacelike for all small damping, on the torus up to the radius `R`, and for all
graphs close to the undamped base on the time line.

The data are the section height with the positive lower bound of the time coefficient `A' = 𝒜(R)` on
the graphs (`SeedTiltedTime`) and the outer representation of the undamped base inside the light
cone (`TiltedTimeBaseGraph`).
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "ST" => ℝ × Space
local notation "Cover" => Angles × ℝ × Space
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "rad" => (outwardFoliationRadius (E := ℝ × ℝ))

/-- A function with both angle periods is determined by its values at angles in
the unit square. -/
theorem periodic_eq_fract {X : Type*} {F : Slow → X} (h₁ : Periodic F ((1, 0), 0))
    (h₂ : Periodic F ((0, 1), 0)) (z : Slow) :
    F z = F ((Int.fract z.1.1, Int.fract z.1.2), z.2) := by
  let w : Slow := ((Int.fract z.1.1, Int.fract z.1.2), z.2)
  have he : z = w + ⌊z.1.1⌋ • (((1, 0), 0) : Slow) + ⌊z.1.2⌋ • (((0, 1), 0) : Slow) := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_
    · simp [w, Int.fract_add_floor]
    · simp [w, Int.fract_add_floor]
    · simp [w]
  conv_lhs => rw [he]
  rw [h₂.zsmul, h₁.zsmul]

/-- A lower bound of the radius bounds the null height from above. -/
theorem tiltedNullHeight_le_of_radius {l r : ℝ} (hl : 0 < l) (hr : 0 ≤ r) {y : Space}
    (h : r ≤ ‖y‖) : tiltedNullHeight l y ≤ (nullPlaneCoords l 1 r).2 := by
  have hn : ‖r • (sphereNormalize y : Space)‖ = r := by
    rw [norm_smul, norm_sphereNormalize, mul_one, Real.norm_of_nonneg hr]
  refine (tiltedNullHeight_le hl (hn.trans_le h)).trans_eq ?_
  rw [tiltedNullHeight, hn]

/-- Section 6.5: negativity of the principal form above the initial level holds with a uniform
margin, for all graphs with a close first differential. -/
theorem exists_tiltedTime_margin {α a r : ℝ} {rate : Angles} {base τ : Slow → ℝ}
    (hbase : ContDiff ℝ 2 base) (hτ : ContDiff ℝ 2 τ)
    (hb₁ : Periodic base ((1, 0), 0)) (hb₂ : Periodic base ((0, 1), 0))
    (hτ₁ : Periodic τ ((1, 0), 0)) (hτ₂ : Periodic τ ((0, 1), 0))
    (hadm : ∀ z : Slow, ‖z.2‖ ≤ r → z ∈ outwardFoliationAdmissible rate base)
    (hneg : ∀ z : Slow, ‖z.2‖ ≤ r → a ≤ τ z → tiltedCovectorForm α z.2
      (outwardFoliationGradient rate base z) (outwardFoliationGradient rate τ z) < 0) :
    ∃ d > (0 : ℝ), ∃ μ₀ > (0 : ℝ), ∀ z : Slow, ‖z.2‖ ≤ r → a ≤ τ z → ∀ p : Fin 4 → ℝ,
      ‖p - outwardFoliationGradient rate base z‖ ≤ d → 0 < 1 + p 0 ∧
        0 < outwardFoliationMass z.2 p ∧
          tiltedCovectorForm α z.2 p (outwardFoliationGradient rate τ z) ≤ -μ₀ := by
  let K : Set Slow := ((Icc 0 1 ×ˢ Icc 0 1) ×ˢ closedBall (0 : Space) r) ∩ {z | a ≤ τ z}
  have hK : IsCompact K := ((isCompact_Icc.prod isCompact_Icc).prod
    (isCompact_closedBall _ _)).inter_right (isClosed_le continuous_const hτ.continuous)
  have hKr (z : Slow) (hz : z ∈ K) : ‖z.2‖ ≤ r := by simpa using hz.1.2
  obtain ⟨d, hd, μ₀, hμ₀, h⟩ := exists_tiltedCovectorForm_margin hK α
    (y := fun z ↦ z.2) (p := outwardFoliationGradient rate base)
    (ξ := outwardFoliationGradient rate τ) continuous_snd.continuousOn
    (continuous_outwardFoliationGradient (hbase.of_le (by norm_num))).continuousOn
    (continuous_outwardFoliationGradient (hτ.of_le (by norm_num))).continuousOn
    (fun z hz ↦ (hadm z (hKr z hz)).1) (fun z hz ↦ (hadm z (hKr z hz)).2)
    (fun z hz ↦ hneg z (hKr z hz) hz.2)
  refine ⟨d, hd, μ₀, hμ₀, fun z hz ha p hp ↦ ?_⟩
  let w : Slow := ((Int.fract z.1.1, Int.fract z.1.2), z.2)
  have hw : w ∈ K := ⟨⟨⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩, by simpa [w] using hz⟩,
      ha.trans_eq (periodic_eq_fract hτ₁ hτ₂ z)⟩
  have e₁ : outwardFoliationGradient rate base z = outwardFoliationGradient rate base w :=
    periodic_eq_fract (periodic_outwardFoliationGradient hb₁)
      (periodic_outwardFoliationGradient hb₂) z
  have e₂ : outwardFoliationGradient rate τ z = outwardFoliationGradient rate τ w :=
    periodic_eq_fract (periodic_outwardFoliationGradient hτ₁)
      (periodic_outwardFoliationGradient hτ₂) z
  rw [e₁] at hp
  rw [e₂]
  exact h w hw p hp

/-- Section 6.5: the round spheres are spacelike for the undamped base from some radius `σ₀ < 1` on.
-/
theorem exists_radius_form_neg {α r e : ℝ} {rate : Angles} {base : Slow → ℝ} (hα : 0 < α)
    (hr : 0 < r) (he : 0 < e) (hbase : ContDiff ℝ 2 base)
    (hb₁ : Periodic base ((1, 0), 0)) (hb₂ : Periodic base ((0, 1), 0))
    (hcone : ∀ z : Slow, ‖z.2‖ ≤ r → OutwardFoliationCone ((fderiv ℝ base z).comp
      (((ContinuousLinearMap.fst ℝ ℝ Space).smulRight rate).prod
        (ContinuousLinearMap.snd ℝ ℝ Space))) z.2 (1 / 2) e) {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    ∃ σ₀ ∈ Ioo ρ 1, ∀ z : Slow, σ₀ ≤ ‖z.2‖ → ‖z.2‖ ≤ r → tiltedCovectorForm α z.2
      (outwardFoliationGradient rate base z) (outwardFoliationGradient rate rad z) < 0 := by
  have hfper {c : Slow} (hc : Periodic base c) : Periodic (fderiv ℝ base) c := fun x ↦ by
    rw [← fderiv_comp_add_right]
    exact congrArg (fun f ↦ fderiv ℝ f x) (funext hc)
  obtain ⟨M, hM0, hM⟩ := exists_bound_of_periodic_slow (hbase.continuous_fderiv (by simp))
    one_pos one_pos (hfper hb₁) (hfper hb₂) r
  have h1 : 1 ≤ 1 + M * r := by
    have : 0 ≤ M * r := by positivity
    linarith
  set η := outwardFoliationCollar α (1 + M * r) with hη
  have hη0 : 0 < η := outwardFoliationCollar_pos hα h1
  have hη1 : η < 1 := outwardFoliationCollar_lt_one h1
  have hsq : √(1 - η) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    linarith
  set m := max ρ √(1 - η) with hm
  have hm1 : m < 1 := max_lt hρ.2 hsq
  refine ⟨(1 + m) / 2, ⟨by linarith [le_max_left ρ √(1 - η)], by linarith⟩, fun z hz hzr ↦ ?_⟩
  refine tiltedCovectorForm_radius_neg hα one_half_pos he h1 (hcone z hzr) ?_ ?_
  · have h₁ : |fderiv ℝ base z (0, z.2)| ≤ M * r := by
      refine ((fderiv ℝ base z).le_opNorm _).trans ?_
      rw [show ‖((0, z.2) : Slow)‖ = ‖z.2‖ by simp]
      exact mul_le_mul (hM z hzr) hzr (norm_nonneg _) hM0
    linarith [(abs_le.1 h₁).1]
  · have h₁ : √(1 - η) ≤ ‖z.2‖ := by linarith [le_max_right ρ √(1 - η)]
    calc 1 - η = √(1 - η) ^ 2 := (Real.sq_sqrt (by linarith)).symm
      _ ≤ ‖z.2‖ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h₁ 2

/-- On the time line, the margin of the torus gives uniformly spacelike levels
for every graph close to the undamped base. -/
theorem timeLineOutwardContSpacelike_of_margin {α a R d μ₀ : ℝ} {rate : Angles}
    {base τ : Slow → ℝ} (hbase : ContDiff ℝ (48 : ℕ) base) (hτ : ContDiff ℝ 2 τ) (hd : 0 < d)
    (h : ∀ z : Slow, ‖z.2‖ ≤ R → a ≤ τ z → ∀ p : Fin 4 → ℝ,
      ‖p - outwardFoliationGradient rate base z‖ ≤ d → 0 < 1 + p 0 ∧
        0 < outwardFoliationMass z.2 p ∧
          tiltedCovectorForm α z.2 p (outwardFoliationGradient rate τ z) ≤ -μ₀) :
    TimeLineOutwardContSpacelike α a R μ₀ (fun z ↦ τ (z.1 • rate, z.2))
      (fun _ z ↦ base (z.1 • rate, z.2)) := by
  refine ⟨1, one_pos, 1, one_pos, d, hd, fun δ _ γ _ ψ hψ hclose z hz haz ↦ ?_⟩
  have hzR : ‖z.2‖ < R := by simpa using hz.2
  have hdiff := norm_fderiv_sub_le_of_iteratedFDerivWithin hψ
    ((contDiff_graphJoinBaseFamily_reference (rate := rate) hbase).of_le (by norm_num)).contDiffOn
      hclose hz
  have hp : ‖(fun i ↦ fderiv ℝ ψ z (spacetimeBasisDirection i)) -
      outwardFoliationGradient rate base (z.1 • rate, z.2)‖ ≤ d := by
    refine (pi_norm_le_iff_of_nonneg hd.le).2 fun i ↦ ?_
    have he := ((fderiv ℝ ψ z - fderiv ℝ (fun z : ST ↦ base (z.1 • rate, z.2)) z).le_opNorm
      (spacetimeBasisDirection i)).trans (mul_le_mul_of_nonneg_right hdiff (norm_nonneg _))
    rw [norm_spacetimeBasisDirection, mul_one, sub_apply,
      fderiv_orbit_eq_gradient (hbase.differentiable (by norm_num))] at he
    exact he
  obtain ⟨h₁, h₂, h₃⟩ := h (z.1 • rate, z.2) hzR.le haz _ hp
  rw [timeLineOutwardContSymbol_eq_form h₁ h₂]
  have hξ : (fun i ↦ fderiv ℝ (fun z : ST ↦ τ (z.1 • rate, z.2)) z (spacetimeBasisDirection i)) =
      outwardFoliationGradient rate τ (z.1 • rate, z.2) :=
    funext fun i ↦ fderiv_orbit_eq_gradient (hτ.differentiable (by simp)) z _
  rw [hξ]
  exact h₃

/-- On the torus, the margin of the undamped base gives uniformly spacelike
levels for the damped base, up to the radius `R` of the base inputs. -/
theorem GraphJoinBaseInputs.tilted_spacelike_of_margin {p : ℕ} (hp : 1 < p) {rate : Angles}
    {δ R ε : ℝ} {base₀ base τ : Slow → ℝ} (h : GraphJoinBaseInputs p rate 1 1 δ R ε base)
    {r₀ ρ₀ S' S σ a a' d μ₀ : ℝ} (hgeom : TiltedRadii τ r₀ ρ₀ S' S σ a a') (hμ₀ : 0 < μ₀)
    (hmargin : ∀ z : Slow, ‖z.2‖ ≤ 1 → a ≤ τ z → ∀ q : Fin 4 → ℝ,
      ‖q - outwardFoliationGradient rate base₀ z‖ ≤ d → 0 < 1 + q 0 ∧
        0 < outwardFoliationMass z.2 q ∧ tiltedCovectorForm (2 / ((p : ℝ) - 1)) z.2 q
          (outwardFoliationGradient rate τ z) ≤ -μ₀)
    (hclose : ∀ z : Slow, ‖z.2‖ ≤ 1 →
      ‖outwardFoliationGradient rate base z - outwardFoliationGradient rate base₀ z‖ ≤ d) :
    ∃ μ₁ > (0 : ℝ),
      ShiftedCloseGraphSpacelike (2 / ((p : ℝ) - 1)) δ rate base τ r₀ a R μ₁ := by
  obtain ⟨η, hη, μ₂, hμ₂, hsph⟩ := h.exists_shiftedCloseGraphSpacelike hp
  have hε : 0 < ε := h.2.2.2.2.1
  have hb : Differentiable ℝ base := h.2.2.2.2.2.1.differentiable (by simp [trialWaveBallOrder])
  have hτd : Differentiable ℝ τ := hgeom.smooth.differentiable (by simp)
  refine ⟨min μ₀ μ₂, lt_min hμ₀ hμ₂, fun z hr₀ hzR ha ↦ ⟨hgeom.radial z ?_, ?_⟩⟩
  · by_contra hlt
    exact absurd ha (not_le.2 (hgeom.inside z (not_le.1 hlt).le))
  have hadm := (h.outwardFoliationCone z hzR).mem_admissible one_half_pos hε
  rcases le_or_gt ‖z.2‖ 1 with hz₁ | hz₁
  · rw [shiftedCloseGraphSymbol_eq_form hadm (hb z) (hτd z)]
    exact (hmargin z hz₁ ha _ (hclose z hz₁)).2.2.trans (neg_le_neg (min_le_left _ _))
  · have he : τ =ᶠ[𝓝 z] rad := by
      filter_upwards [continuousAt_const.eventually_lt (continuous_snd.norm).continuousAt
        (hgeom.radii.2.2.2.2.2.2.trans hz₁)] with x hx
      exact hgeom.sphere x (le_of_lt hx)
    have hq : Differentiable ℝ rad :=
      (contDiff_outwardFoliationRadius (n := 1)).differentiable (by simp)
    have hgrad : outwardFoliationGradient rate τ z = outwardFoliationGradient rate rad z := by
      unfold outwardFoliationGradient
      rw [he.fderiv_eq]
    have h₁ : (1 : ℝ) ≤ rad z := one_le_pow₀ hz₁.le
    have h₂ := (hsph 1 (by linarith [hη.1]) 0 z (zero_lt_one.trans hz₁) hzR h₁).2
    rw [shiftedCloseGraphSymbol_eq_form hadm (hb z) (hq z)] at h₂
    rw [shiftedCloseGraphSymbol_eq_form hadm (hb z) (hτd z), hgrad]
    exact h₂.trans (neg_le_neg (min_le_right _ _))

/-- Theorem 3, with the graphs (4.8): the tilted foliation of the base family.

Assumed are: the section height with the lower bound `μ > 0` of the time coefficient `A' = 𝒜(R)` on
the graphs from `s₁` on; the outer representation of the undamped base inside the light cone; the
`C⁴⁸` limit of the base family, its base inputs at small damping, periodicity of the undamped base,
and an irrational clock direction; the slab starts away from the center, and the graph with
parameter `t₂` lies inside the ball of radius `Sx < 1`, the region of exactness of the interior
solution. The time function and its radii depend on the undamped base only and are chosen before the
damping. -/
theorem exists_tiltedTime_spacelike {p : ℕ} (hp : 1 < p) {ε α L J s₁ μ R εb : ℝ}
    {Ω rate : Angles} {height : Phys → ℝ} {G : Cover → ℝ} {base : ℝ → Slow → ℝ}
    (hα : α = 2 / ((p : ℝ) - 1)) (hε : 0 < ε) (hL : 0 < L) (hlam : α * L < 1)
    (hJ : nullSphereRadius (α * L) = ε * J) (hrate : rate = ε⁻¹ • Ω) (hrate₁ : rate.1 ≠ 0)
    (hirr : Irrational (rate.2 / rate.1)) (hR : 1 < R)
    (H : SeedTiltedTime ε α L J s₁ μ Ω height G) (hμ : 0 < μ)
    (hgr : TiltedTimeBaseGraph α L s₁ height G (base 0))
    (hlim : GraphJoinBaseFamilyC48Limit rate (conditionalBlowupRadius R) base)
    (hbase : ∃ δ₁ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₁, GraphJoinBaseInputs p rate 1 1 δ R εb (base δ))
    (hp₁ : Periodic (base 0) ((1, 0), 0)) (hp₂ : Periodic (base 0) ((0, 1), 0))
    {t₂ Sx : ℝ} (ht₂ : t₂ ∈ Ioo s₁ (3 / 2)) (hSx : Sx ∈ Ioo (0 : ℝ) 1)
    (hcenter : ∀ (θ : Angles) (y : UnitSphere), height (s₁, θ, (y : Space)) < 1 / (α * L))
    (hexact : ∀ (θ : Angles) (y : UnitSphere),
      (nullPlaneCoords (α * L) 1 Sx).2 < height (t₂, θ, (y : Space))) :
    ∃ (τ : Slow → ℝ) (r₀ ρ₀ S' S σ a a' : ℝ), S < Sx ∧ TiltedRadii τ r₀ ρ₀ S' S σ a a' ∧
      (∃ δ₁ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₁, ∃ μ₀ > (0 : ℝ),
        ShiftedCloseGraphSpacelike α δ rate (base δ) τ r₀ a R μ₀) ∧
      ∃ μ₀ > (0 : ℝ), TimeLineOutwardContSpacelike α a (conditionalBlowupRadius R) μ₀
        (fun z ↦ τ (z.1 • rate, z.2)) (fun _ z ↦ base 0 (z.1 • rate, z.2)) := by
  have hα0 : 0 < α := by
    rw [hα]
    exact div_pos two_pos (sub_pos.2 (by exact_mod_cast hp))
  have hl : 0 < α * L := mul_pos hα0 hL
  have hr1 : 1 < conditionalBlowupRadius R := one_lt_conditionalBlowupRadius hR
  have hεb : 0 < εb := by
    obtain ⟨δ₁, hδ₁, hin⟩ := hbase
    exact (hin δ₁ ⟨hδ₁, le_rfl⟩).2.2.2.2.1
  have hb2 : ContDiff ℝ 2 (base 0) := hlim.1.of_le (by norm_num)
  have hcone := outwardFoliationCone_baseZero_all hrate₁ hirr hR hlim hbase hp₁ hp₂
  have hadm (z : Slow) (hz : ‖z.2‖ ≤ conditionalBlowupRadius R) :
      z ∈ outwardFoliationAdmissible rate (base 0) :=
    (hcone z hz).mem_admissible one_half_pos hεb
  obtain ⟨σ₀, hσ₀, hrad⟩ := exists_radius_form_neg hα0 (zero_lt_one.trans hr1) hεb hb2 hp₁ hp₂
    hcone hSx
  -- the parameters of the time function
  set t₁ := (s₁ + t₂) / 2 with ht₁
  have hsetup : TiltedTimeSetup height (α * L) s₁ (s₁ + (t₁ - s₁) / 3) (s₁ + 2 * (t₁ - s₁) / 3)
      t₁ σ₀ ((1 + σ₀) / 2) :=
    { smooth := H.height_smooth
      speed := H.speed
      stop := fun θ y ↦ (H.stop θ y).trans (by norm_num)
      center := exists_tilted_center hl H.height_smooth H.height_periodic hcenter
      l_pos := hl
      lt₀ := by linarith [ht₂.1]
      lt₁ := by linarith [ht₂.1]
      lt₂ := by linarith [ht₂.1]
      lt₃ := by linarith [ht₂.1, ht₂.2]
      σ₀_pos := hSx.1.trans hσ₀.1
      σ₀_lt := by linarith [hσ₀.2]
      σ_lt := by linarith [hσ₀.2] }
  have ht₂' : t₂ ∈ Ioo t₁ (3 / 2) := ⟨by linarith [ht₂.1], ht₂.2⟩
  obtain ⟨r₀, ρ₀, S', S, a', hS, hgeom⟩ := hsetup.exists_tiltedRadii H.height_periodic ht₂' hSx.1
    hσ₀.1.le hexact
  set τ := tiltedTime height (α * L) s₁ (s₁ + (t₁ - s₁) / 3) (s₁ + 2 * (t₁ - s₁) / 3) t₁ σ₀
    ((1 + σ₀) / 2) with hτ
  have hout (z : Slow) (hz : σ₀ ≤ ‖z.2‖) : tiltedNullHeight (α * L) z.2 <
      height (t₁, z.1, (sphereNormalize z.2 : Space)) := by
    refine ((tiltedNullHeight_le_of_radius hl hSx.1.le (hσ₀.1.le.trans hz)).trans_lt
      (hexact z.1 (sphereNormalize z.2))).trans ?_
    exact strictAntiOn_tiltedSection H.height_smooth H.speed z.1 (sphereNormalize z.2)
      ⟨by linarith [ht₂.1], by linarith [ht₂.1, ht₂.2]⟩ ⟨ht₂.1.le, ht₂.2.le⟩ ht₂'.1
  have hneg (z : Slow) (hz : ‖z.2‖ ≤ conditionalBlowupRadius R) (ha : σ₀ ^ 2 / 2 ≤ τ z) :
      tiltedCovectorForm α z.2 (outwardFoliationGradient rate (base 0) z)
        (outwardFoliationGradient rate τ z) < 0 := by
    rw [hrate] at hadm hrad ⊢
    exact H.time_form_neg hμ hε hα0 hL hlam hJ hgr hb2 hadm hsetup hrad hout hz ha
  have hτ2 : ContDiff ℝ 2 τ := hgeom.smooth.of_le (by simp)
  obtain ⟨d, hd, μ₀, hμ₀, hmargin⟩ := exists_tiltedTime_margin hb2 hτ2 hp₁ hp₂ hgeom.periodic₁
    hgeom.periodic₂ hadm hneg
  have hper : ∃ δ₁ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₁, Periodic (base δ) ((1, 0), 0) ∧
      Periodic (base δ) ((0, 1), 0) := by
    obtain ⟨δ₁, hδ₁, hin⟩ := hbase
    refine ⟨δ₁, hδ₁, fun δ hδ ↦ ?_⟩
    obtain ⟨-, -, -, -, -, -, h, -, -⟩ := hin δ hδ
    exact ⟨h _ (by simp), h _ (by simp)⟩
  refine ⟨τ, r₀, ρ₀, S', S, (1 + σ₀) / 2, σ₀ ^ 2 / 2, a', hS, hgeom, ?_, μ₀, hμ₀,
    timeLineOutwardContSpacelike_of_margin hlim.1 hτ2 hd hmargin⟩
  obtain ⟨δ₀, hδ₀, hclose⟩ := exists_gradient_close_of_limit hrate₁ hirr hlim hp₁ hp₂ hper hd
  obtain ⟨δ₁, hδ₁, hin⟩ := hbase
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun δ hδ ↦ ?_⟩
  subst hα
  exact (hin δ ⟨hδ.1, hδ.2.trans (min_le_right _ _)⟩).tilted_spacelike_of_margin hp hgeom hμ₀
    (fun z hz ↦ hmargin z (hz.trans hr1.le))
    (fun z hz ↦ hclose δ ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩ z (hz.trans_lt hr1))

end NLW
