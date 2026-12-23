module

public import NLW.Acoustic.SeedTaperSlabCompare
import NLW.Acoustic.OuterDampingSphere
import all NLW.Angular.InwardSpherePatch
import all NLW.Angular.InwardGraphJetBudget
import all NLW.Angular.InwardSphereExterior
import NLW.Angular.InwardRoundCombined
import NLW.Angular.InwardHistoryStart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The scaled residual of the inward potential away from the packets

Proposition 3.9. At distance at least `3 d₁` from all packet centers and for `κ < K/4`, with `K =
κ_+` the radial cut, the tapered inward potential differs from its slow part by a small power of
`ε`, with two derivatives. So its scaled residual is at most a constant times a prescribed power of
`ε`, for `d > 0`, `L₀ > 0`, small `ε` and a large enough stage of the history.
-/

public section

noncomputable section

open Filter Metric Set
open scoped ContDiff Topology

namespace NLW

open InwardSequenceStage

local notation "Angles" => ℝ × ℝ
local notation "Chart" => ℝ × ℝ × Space

/-- Two graphs which agree on the cylinder over the unit sphere give the same value
of the model equation there. -/
theorem seedTaper_acousticModelGraphRhs_congr_sphere {J L a κ : ℝ} {y : UnitSphere}
    {G₁ G₂ : Chart → ℝ} (h₁ : ContDiffAt ℝ 2 G₁ (a, κ, (y : Space)))
    (h₂ : ContDiffAt ℝ 2 G₂ (a, κ, (y : Space)))
    (h : ∀ᶠ q : Chart in 𝓝 (a, κ, (y : Space)), ‖q.2.2‖ = 1 → G₁ q = G₂ q) :
    acousticModelGraphRhs J L 0 G₁ a κ y = acousticModelGraphRhs J L 0 G₂ a κ y := by
  obtain ⟨e, he⟩ := exists_acoustic_orthonormalBasis_radial y
  rw [← scaledAcousticGraphJet_modelRhs_eq he h₁, ← scaledAcousticGraphJet_modelRhs_eq he h₂,
    scaledAcousticGraphJet_congr_sphere h₁ h₂ h e he]

/-- The first two derivatives at an interior point, from one-sided derivatives. -/
theorem seedTaper_fderiv_le_of_eventuallyEq {a b : ℝ} {V U : InwardSpherePoint → ℝ}
    {z : InwardSpherePoint} (hz : a < z.1) (h : V =ᶠ[𝓝 z] U)
    (hb : ∀ k ≤ 2, ‖iteratedFDerivWithin ℝ k U (inwardSphereDomain a) z‖ ≤ b) :
    ‖fderiv ℝ V z‖ ≤ b ∧ ‖fderiv ℝ (fderiv ℝ V) z‖ ≤ b := by
  have hn : inwardSphereDomain a ∈ 𝓝 z :=
    mem_of_superset (prod_mem_nhds (Ioi_mem_nhds hz) univ_mem) fun w hw ↦ ⟨hw.1.le, hw.2⟩
  have key (k : ℕ) (hk : k ≤ 2) : ‖iteratedFDeriv ℝ k V z‖ ≤ b := by
    rw [(h.iteratedFDeriv ℝ k).eq_of_nhds, ← iteratedFDerivWithin_univ,
      ← iteratedFDerivWithin_inter (s := univ) hn, univ_inter]
    exact hb k hk
  have h1 := key 1 (by norm_num)
  have h2 := key 2 le_rfl
  rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at h1
  rw [← norm_iteratedFDeriv_fderiv, ← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_zero] at h2
  exact ⟨h1, h2⟩

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

/-- The radial potential with the tapered slow part of the correction, in the physical
coordinates. -/
@[expose] def slabSlow (u : H.Index) : InwardSpherePoint → ℝ :=
  inwardTaperedGraph (radialCut u.eps) (H.radialPotential u)
    ((H.stage u r).physicalSlow (H.packet u) r u.eps)

theorem slabSlow_contDiffOn (hℓ : 0 < seedTaperEll N Λ aStar) (u : H.Index) :
    ContDiffOn ℝ ∞ (H.slabSlow u) (inwardSphereDomain u.start) :=
  contDiffOn_inwardTaperedGraph (H.radialPotential_contDiffOn hℓ u)
    ((H.stage u r).contDiffOn_physicalSlow (H.packet u) r u.eps)

/-- The difference of the correction and of its slow part in the physical coordinates. -/
private def fastDefect (u : H.Index) (z : InwardSpherePoint) : ℝ :=
  (H.stage u r).sphereCorrection (H.packet u) (incidentLabels hN hΛ) r u.eps
      (inwardSphereUnitCoordinates u.radius z) -
    (H.stage u r).sphereSlow (H.packet u) r u.eps (inwardSphereUnitCoordinates u.radius z)

private theorem slab_sub_eventuallyEq (u : H.Index) {z : InwardSpherePoint}
    (hz : z.1 < radialCut u.eps / 4) :
    (fun w ↦ H.slabPotential u w - H.slabSlow u w) =ᶠ[𝓝 z] H.fastDefect u := by
  have hK : 0 < radialCut u.eps := radialCut_pos u.eps_pos
  filter_upwards [continuous_fst.continuousAt.eventually (Iio_mem_nhds hz)] with w hw
  have h1 : inwardRadialCutoff (w.1 / radialCut u.eps) = 1 := by
    refine inwardRadialCutoff_eq_one ?_
    rw [div_le_iff₀ hK]
    have h2 : w.1 < radialCut u.eps / 4 := hw
    linarith only [h2]
  simp only [slabPotential, physicalPotential, slabSlow, inwardTaperedGraph, physicalCorrection, h1]
  change _ = (H.stage u r).sphereCorrection (H.packet u) (incidentLabels hN hΛ) r u.eps _ - _
  change _ + 1 * (_ + ((H.stage u r).sphereCorrection (H.packet u) (incidentLabels hN hΛ) r u.eps
    (inwardSphereUnitCoordinates u.radius w) - (H.stage u r).sphereSlow (H.packet u) r u.eps
      (inwardSphereUnitCoordinates u.radius w))) - _ = _
  ring

/-- The fast part is small with two derivatives away from the packets. -/
private theorem exists_fastDefect_le (hd : 0 < d) (A : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (u : H.Index) (κ : ℝ), u.start ≤ κ → ∀ (y : UnitSphere) (θ : Angles),
      (∀ k, 3 * u.packetScale ≤ dist (u.radius • (y : Space))
        (u.radius • ((H.packet u).centers k : Space))) → ∀ n ≤ 2,
      ‖iteratedFDerivWithin ℝ n (H.fastDefect u) (inwardSphereDomain u.start)
        (κ, u.radius • (y : Space), θ)‖ ≤ C * u.eps ^ A := by
  have hgb (u : H.Index) := inward_packet_history_scale_bounds (by norm_num : (1 : ℝ) ≤ 20)
    (H.scales u).twenty_le (H.scales u).packet_le (H.scales u).loss_le
  obtain ⟨Be, -, henv⟩ := H.envelope_bound
  obtain ⟨C, hC, h⟩ := History.exists_uniform_inward_round_annulus_patch_jets
    (fun u : H.Index ↦ H.packet u) H.history (fun u ↦ ⟨(H.start_mem u).1, (H.start_mem u).2.le⟩)
    (fun u ↦ (hgb u).1) (fun u ↦ (hgb u).2.1) (fun u ↦ (hgb u).2.2) Be henv H.weighted_fast
    H.weighted_slow (ε := SeedTaperIndex.eps)
    (fun u ↦ congrArg (u.eps ^ ·) (by norm_num : (-1 / 256 : ℝ) = -(1 / 256)))
    (fun u ↦ congrArg (u.eps ^ ·) (by norm_num : (-1 / 128 : ℝ) = -(1 / 128)))
    (fun u ↦ u.eps_pos) (fun u ↦ (H.scales u).eps_le_one) (fun _ ↦ hd) (fun u ↦ (H.scales u).d_le)
    le_rfl 2 A
  refine ⟨C, hC, fun u κ hκ y θ hy n hn ↦ ?_⟩
  have hJ : 0 < u.radius := (H.scales u).radius_pos
  by_cases hk : ∃ k, dist (u.radius • (y : Space)) (u.radius • ((H.packet u).centers k : Space)) ≤
      4 * u.packetScale
  · obtain ⟨k, hk⟩ := hk
    have h1 := h u k ⟨κ, hκ⟩ y θ (hy k) hk n hn
    rwa [Real.rpow_natCast] at h1
  · push Not at hk
    let z : InwardSpherePoint := (κ, u.radius • (y : Space), θ)
    have h1 : H.fastDefect u =ᶠ[𝓝 z] fun _ ↦ 0 := by
      have h2 := (H.stage u r).sphereCorrection_eventuallyEq_sphereSlow (H.packet u)
        (incidentLabels hN hΛ) r u.eps (inwardSphereUnitCoordinates u.radius z) (fun k ↦ by
          have h3 := hk k
          rw [dist_smul₀, Real.norm_of_nonneg hJ.le] at h3
          change 4 * u.packetScale / u.radius < dist (u.radius⁻¹ • (u.radius • (y : Space))) _
          rw [inv_smul_smul₀ hJ.ne', div_lt_iff₀ hJ, mul_comm (dist _ _)]
          exact h3)
      have h3 : ContinuousAt (inwardSphereUnitCoordinates u.radius) z := by
        unfold inwardSphereUnitCoordinates
        fun_prop
      filter_upwards [h3.eventually h2] with w hw
      exact sub_eq_zero.2 hw
    have hD := uniqueDiffOn_inwardSphereDomain u.start
    rw [(h1.filter_mono nhdsWithin_le_nhds).iteratedFDerivWithin_eq h1.eq_of_nhds n]
    have h2 : iteratedFDerivWithin ℝ n (fun _ : InwardSpherePoint ↦ (0 : ℝ))
        (inwardSphereDomain u.start) z = 0 := by
      rw [iteratedFDerivWithin_fun_zero]
    rw [h2, norm_zero]
    exact mul_nonneg hC (pow_nonneg u.eps_pos.le _)

/-- The null velocity of a smooth extension of the tapered potential. -/
theorem slabVelocity_eq {u : H.Index} {V : InwardSpherePoint → ℝ}
    (he : EqOn V (H.slabPotential u) (Ici u.start ×ˢ univ)) {z : InwardSpherePoint}
    (hz : u.start < z.1) :
    (H.stage u r).physicalVelocity (H.packet u) (incidentLabels hN hΛ) r u.eps (radialCut u.eps)
      (H.radialPotential u) z = 2 * fderiv ℝ V z (1, 0) := by
  have hn : (Ici u.start ×ˢ univ : Set InwardSpherePoint) ∈ 𝓝 z :=
    mem_of_superset (prod_mem_nhds (Ioi_mem_nhds hz) univ_mem) fun w hw ↦ ⟨hw.1.le, hw.2⟩
  have h1 : V =ᶠ[𝓝 z] H.slabPotential u := by filter_upwards [hn] with w hw using he hw
  change 2 * fderivWithin ℝ (H.slabPotential u) (Ici u.start ×ˢ univ) z (1, 0) = _
  rw [fderivWithin_of_mem_nhds hn, h1.fderiv_eq]

/-- The model residual sees the slow part only on the unit sphere. -/
private theorem model_slabSlow_eq (hℓ : 0 < seedTaperEll N Λ aStar) (u : H.Index)
    {V : InwardSpherePoint → ℝ} (hV : ContDiff ℝ ∞ V)
    (he : EqOn V (H.slabSlow u) (Ici u.start ×ˢ univ)) (Ω : Angles) (L t : ℝ) {κ : ℝ}
    (hκ : u.start < κ) (y : UnitSphere) :
    acousticModelGraphRhs u.radius L 0 (seedTaperClock Ω u.eps u.radius V) t κ y =
      acousticModelGraphRhs u.radius L 0 (inwardPhysicalTaperedGraph (radialCut u.eps) u.eps Ω
        (H.radialPotential u) ((H.stage u r).sphereSlow (H.packet u) r u.eps)) t κ y := by
  have hJ : 0 < u.radius := (H.scales u).radius_pos
  have hn : ∀ᶠ q : Chart in 𝓝 (t, κ, (y : Space)), u.start < q.2.1 :=
    (continuous_fst.comp continuous_snd).continuousAt.eventually (Ioi_mem_nhds hκ)
  refine seedTaper_acousticModelGraphRhs_congr_sphere ?_ ?_ ?_
  · have h1 : ContDiff ℝ ∞ (seedTaperClock Ω u.eps u.radius V) :=
      hV.comp (contDiff_snd.fst.prodMk ((contDiff_snd.snd.const_smul _).prodMk
        ((contDiff_fst.div_const _).smul contDiff_const)))
    exact (h1.of_le (by simp)).contDiffAt
  · have h1 := contDiffOn_inwardTaperedGraph (K := radialCut u.eps)
      (H.radialPotential_contDiffOn hℓ u)
      ((H.stage u r).contDiffOn_sphereSlow (H.packet u) r u.eps)
    have h2 : ContDiff ℝ ∞ (fun q : Chart ↦ ((q.2.1, q.2.2, (q.1 / u.eps) • Ω) :
        InwardSpherePoint)) :=
      contDiff_snd.fst.prodMk (contDiff_snd.snd.prodMk
        ((contDiff_fst.div_const _).smul contDiff_const))
    have h3 := h1.comp h2.contDiffOn (s := {q : Chart | u.start < q.2.1}) fun q hq ↦
      ⟨le_of_lt hq, mem_univ _⟩
    exact ((h3 _ hκ).contDiffAt hn).of_le (by simp)
  · filter_upwards [hn] with q hq hq₁
    let w : UnitSphere := ⟨q.2.2, mem_sphere_zero_iff_norm.2 hq₁⟩
    have h1 : seedTaperClock Ω u.eps u.radius V q =
        H.slabSlow u (q.2.1, u.radius • q.2.2, (q.1 / u.eps) • Ω) := he ⟨le_of_lt hq, mem_univ _⟩
    have h2 : (H.stage u r).physicalSlow (H.packet u) r u.eps
        (q.2.1, u.radius • q.2.2, (q.1 / u.eps) • Ω) =
          (H.stage u r).sphereSlow (H.packet u) r u.eps (q.2.1, q.2.2, (q.1 / u.eps) • Ω) := by
      refine Finset.sum_congr rfl fun j _ ↦ congrArg (u.eps ^ (j + 2) * ·) ?_
      change sphereJointNormalExtension _ (q.2.1, u.radius⁻¹ • (u.radius • q.2.2)) = _
      rw [inv_smul_smul₀ hJ.ne']
      exact sphereJointNormalExtension_coe _ q.2.1 w
    rw [h1]
    change H.radialPotential u q.2.1 + inwardRadialCutoff (q.2.1 / radialCut u.eps) *
      (H.stage u r).physicalSlow (H.packet u) r u.eps (q.2.1, u.radius • q.2.2,
        (q.1 / u.eps) • Ω) = _
    rw [h2]
    rfl

private theorem norm_le_of_sub {E : Type*} [NormedAddCommGroup E] {x y : E} {a b : ℝ}
    (hx : ‖x‖ ≤ a) (h : ‖x - y‖ ≤ b) : ‖y‖ ≤ a + b := by
  have h1 := norm_sub_le x (x - y)
  rw [sub_sub_cancel] at h1
  exact h1.trans (add_le_add hx h)

/-- Proposition 3.9: the scaled residual of the tapered inward potential for `κ < K/4` at distance
at least `3 d₁` from all packet centers. The function `V` is any smooth extension of the potential
from the slab. -/
theorem exists_far_residual_le (hd : 0 < d) (hℓ : 0 < seedTaperEll N Λ aStar) {m : ℕ} (hm : 1 ≤ m)
    (hr : r = 2 * m - 2) (accuracy : ℝ) (hA : accuracy + 1 ≤ m) (Ω : Angles) :
    ∃ C ≥ (0 : ℝ), ∃ η > (0 : ℝ), ∀ u : H.Index, u.eps < η →
      ∀ κ, u.start < κ → κ < radialCut u.eps / 4 → ∀ y : UnitSphere,
        (∀ k, 3 * u.packetScale ≤ dist (u.radius • (y : Space))
          (u.radius • ((H.packet u).centers k : Space))) → ∀ (t : ℝ) (V : InwardSpherePoint → ℝ),
        ContDiff ℝ ∞ V → EqOn V (H.slabPotential u) (Ici u.start ×ˢ univ) →
        |scaledAcousticGraphRhs u.alpha (u.eps ^ 2 * seedTaperEll N Λ aStar) 0
          (seedTaperClock Ω u.eps u.radius V) t κ y| ≤ C * u.eps ^ accuracy := by
  obtain ⟨C₁, hC₁, e, η₁, hη₁, h₁⟩ := H.exists_slabPotential_jet_le hℓ 2
  obtain ⟨η₂, hη₂, h₂⟩ := H.exists_slabVelocity_bounds hℓ
  obtain ⟨C₃, hC₃, η₃, hη₃, h₃⟩ := H.exists_slow_model_le hd hℓ hm hr accuracy hA
  obtain ⟨A, C₄, hC₄, η₄, hη₄, h₄⟩ := H.exists_slab_compare hℓ Ω
    (show 0 < C₁ + 1 by positivity) e accuracy
  obtain ⟨C₅, hC₅, h₅⟩ := H.exists_fastDefect_le hd (A + 2)
  refine ⟨C₄ + C₃, by positivity, min (min η₁ η₂) (min (min η₃ η₄) (1 / (2 * (C₅ + 1)))),
    by positivity, fun u hu κ hκ hκK y hy t V hV hVe ↦ ?_⟩
  have hε := u.eps_pos
  have hε₁ := (H.scales u).eps_le_one
  have hK : 0 < radialCut u.eps := radialCut_pos hε
  have hκ₀ : 0 < κ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le ((H.start_mem u).1.trans hκ.le)
  have hκm : κ ∈ Icc u.start (2 * radialCut u.eps) := ⟨hκ.le, by linarith only [hκK, hK]⟩
  obtain ⟨V₂, hV₂, hVe₂, -⟩ := exists_seedTaper_extension (H.slabSlow_contDiffOn hℓ u)
  let z := seedTaperClockPoint Ω u.eps u.radius t κ y
  have hz : u.start < z.1 := hκ
  have hn : (Ici u.start ×ˢ univ : Set InwardSpherePoint) ∈ 𝓝 z :=
    mem_of_superset (prod_mem_nhds (Ioi_mem_nhds hz) univ_mem) fun w hw ↦ ⟨hw.1.le, hw.2⟩
  -- The jets of the potential and of the fast part.
  have j₁ := seedTaper_fderiv_le_of_eventuallyEq hz
    (show V =ᶠ[𝓝 z] H.slabPotential u by filter_upwards [hn] with w hw using hVe hw)
    fun k hk ↦ h₁ u (hu.trans_le ((min_le_left _ _).trans (min_le_left _ _))) k hk κ hκm y
      ((t / u.eps) • Ω)
  have hsub : (V - V₂) =ᶠ[𝓝 z] H.fastDefect u := by
    refine EventuallyEq.trans ?_ (H.slab_sub_eventuallyEq u hκK)
    filter_upwards [hn] with w hw
    exact congrArg₂ (· - ·) (hVe hw) (hVe₂ hw)
  have j₃ := seedTaper_fderiv_le_of_eventuallyEq hz hsub
    fun k hk ↦ h₅ u κ hκ.le y ((t / u.eps) • Ω) hy k hk
  have hsmall : C₅ * u.eps ≤ 1 / 2 := by
    have h6 : u.eps ≤ 1 / (2 * (C₅ + 1)) :=
      (hu.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
    rw [le_div_iff₀ (by positivity)] at h6
    linarith only [h6, hε]
  have hA₁ : u.eps ^ A ≤ 1 := pow_le_one₀ hε.le hε₁
  have hdiff : C₅ * u.eps ^ (A + 2) ≤ u.eps / 2 * u.eps ^ A := by
    calc C₅ * u.eps ^ (A + 2) = C₅ * u.eps * u.eps * u.eps ^ A := by ring
      _ ≤ 1 / 2 * u.eps * u.eps ^ A := by gcongr
      _ = _ := by ring
  have hdiff₁ : C₅ * u.eps ^ (A + 2) ≤ (C₁ + 1) * u.eps ^ A := by
    refine hdiff.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hε.le _))
    linarith only [hε₁, hC₁]
  have hdiff₂ : C₅ * u.eps ^ (A + 2) ≤ u.eps / 2 :=
    hdiff.trans (mul_le_of_le_one_right (by positivity) hA₁)
  have hi : 1 ≤ u.eps⁻¹ ^ e := one_le_pow₀ ((one_le_inv₀ hε).2 hε₁)
  have hdiff₃ : C₁ * u.eps⁻¹ ^ e + C₅ * u.eps ^ (A + 2) ≤ (C₁ + 1) * u.eps⁻¹ ^ e := by
    linarith only [hdiff₂, hε₁, hi]
  have hC₁' : C₁ * u.eps⁻¹ ^ e ≤ (C₁ + 1) * u.eps⁻¹ ^ e := by linarith only [hi]
  have hdV := hV.differentiable (by simp)
  have hdV₂ := hV₂.differentiable (by simp)
  have hDV := (hV.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have hDV₂ := (hV₂.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  have e₁ : fderiv ℝ (V - V₂) = fderiv ℝ V - fderiv ℝ V₂ := funext fun w ↦ fderiv_sub (hdV w) (hdV₂ w)
  have e₂ : fderiv ℝ (fderiv ℝ (V - V₂)) z = fderiv ℝ (fderiv ℝ V) z - fderiv ℝ (fderiv ℝ V₂) z := by
    rw [e₁]
    exact fderiv_sub (hDV z) (hDV₂ z)
  have j₂ : ‖fderiv ℝ V₂ z‖ ≤ (C₁ + 1) * u.eps⁻¹ ^ e := by
    have h6 : fderiv ℝ V₂ z = fderiv ℝ V z - fderiv ℝ (V - V₂) z := by
      rw [e₁, Pi.sub_apply, sub_sub_cancel]
    rw [h6]
    exact ((norm_sub_le _ _).trans (add_le_add j₁.1 j₃.1)).trans hdiff₃
  have j₂' : ‖fderiv ℝ (fderiv ℝ V₂) z‖ ≤ (C₁ + 1) * u.eps⁻¹ ^ e := by
    refine (norm_le_of_sub (x := fderiv ℝ (fderiv ℝ V) z) j₁.2 ?_).trans hdiff₃
    rw [← e₂]
    exact j₃.2
  -- The velocities.
  have hv₁ : 2 * u.eps ≤ 2 * fderiv ℝ V z (1, 0) := by
    have h6 := (h₂ u (hu.trans_le ((min_le_left _ _).trans (min_le_right _ _))) κ hκm y
      ((t / u.eps) • Ω)).1
    have h7 := H.slabVelocity_eq hVe hz
    rw [← h7]
    refine le_trans ?_ h6
    have h8 : radialCut u.eps ≤ u.eps⁻¹ := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
    rw [le_div_iff₀ (by positivity)]
    have h9 : u.eps * κ ≤ u.eps * (u.eps⁻¹ / 4) :=
      mul_le_mul_of_nonneg_left (by linarith only [hκK, h8]) hε.le
    have h10 : u.eps * (u.eps⁻¹ / 4) = 1 / 4 := by
      rw [← mul_div_assoc, mul_inv_cancel₀ hε.ne']
    linarith only [h9, h10]
  have hv₂ : u.eps / 8 ≤ 2 * fderiv ℝ V₂ z (1, 0) := by
    have h6 : fderiv ℝ V₂ z (1, 0) = fderiv ℝ V z (1, 0) - fderiv ℝ (V - V₂) z (1, 0) := by
      rw [e₁, Pi.sub_apply, _root_.sub_apply, sub_sub_cancel]
    have h7 : |fderiv ℝ (V - V₂) z (1, 0)| ≤ u.eps / 2 := by
      have h8 := (fderiv ℝ (V - V₂) z).le_opNorm (1, 0)
      have h9 : ‖((1, 0) : InwardSpherePoint)‖ = 1 := by
        rw [Prod.norm_mk, norm_one, norm_zero, max_eq_left zero_le_one]
      rw [h9, mul_one, Real.norm_eq_abs] at h8
      exact (h8.trans j₃.1).trans hdiff₂
    rw [h6]
    linarith only [hv₁, (abs_le.1 h7).2, hε]
  have h6 := h₄ u (hu.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans
    (min_le_right _ _)))) κ hκm y t V V₂ hV hV₂ (j₁.1.trans hC₁') (j₁.2.trans hC₁') j₂ j₂'
    (j₃.1.trans hdiff₁) (j₃.2.trans hdiff₁) (by linarith only [hv₁, hε]) hv₂
  have h7 := h₃ u (hu.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans
    (min_le_left _ _)))) κ hκ hκK y hy Ω t
  rw [← H.model_slabSlow_eq hℓ u hV₂ hVe₂ Ω _ t hκ y] at h7
  have h8 := abs_le.1 h6
  have h9 := abs_le.1 h7
  rw [add_mul]
  exact abs_le.2 ⟨by linarith only [h8.1, h9.1], by linarith only [h8.2, h9.2]⟩

end SeedTaperHistory

end NLW
