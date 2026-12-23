module

public import NLW.Acoustic.SeedTaperFar
public import NLW.Acoustic.SeedTaperOrbit
public import NLW.Acoustic.SeedTaperPhysical
import NLW.Angular.InwardHistoryStart
import all NLW.Angular.InwardGraphJetBudget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The model residual of the inward potential in the charts

Proposition 3.9. For `κ < K/4` the model residual of the inward potential is at most a constant
times a prescribed power of `ε` at all points of the sphere in the charts and for all angles,
uniformly in all odd exponents of the rounding window. Here `K = κ_+` is the radial cut. This holds
for `d > 0`, `L₀ > 0`, small `ε`, `κ` above the start of the slab and a large enough stage of the
history.
-/

public section

noncomputable section

open Filter Metric Set
open scoped ContDiff Topology

namespace NLW

open InwardSequenceStage

local notation "Angles" => ℝ × ℝ
local notation "Cover" => Angles × ℝ × Space
local notation "Chart" => ℝ × ℝ × Space
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

/-- Proposition 3.9: the model residual of the tapered inward potential on the clock through angle
zero, for `κ < K/4` and all points of the sphere. -/
theorem exists_clock_model_le (hd : 0 < d) (hℓ : 0 < seedTaperEll N Λ aStar) {m : ℕ} (hm : 1 ≤ m)
    (hr : r = 2 * m - 2) (accuracy : ℝ) (hA : accuracy + 1 ≤ m)
    (hcore : inwardCoreResidualStage 0 accuracy ≤ r) :
    ∃ C ≥ (0 : ℝ), ∃ η > (0 : ℝ), ∀ u : H.Index, u.eps < η →
      ∀ κ, u.start < κ → κ < radialCut u.eps / 4 → ∀ (y : UnitSphere) (t : ℝ)
        (V : InwardSpherePoint → ℝ), ContDiff ℝ ∞ V →
        EqOn V (H.slabPotential u) (Ici u.start ×ˢ univ) →
        |acousticModelGraphRhs u.radius (u.eps ^ 2 * seedTaperEll N Λ aStar) 0
          (seedTaperClock (seedTaperRates N) u.eps u.radius V) t κ y| ≤ C * u.eps ^ accuracy := by
  obtain ⟨C₁, hC₁, e, η₁, hη₁, h₁⟩ := H.exists_slabPotential_jet_le hℓ 2
  obtain ⟨η₂, hη₂, h₂⟩ := H.exists_slabVelocity_bounds hℓ
  obtain ⟨C₃, hC₃, η₃, hη₃, h₃⟩ := H.exists_core_residual_le hℓ accuracy hcore
  obtain ⟨C₅, hC₅, η₅, hη₅, h₅⟩ := H.exists_far_residual_le hd hℓ hm hr accuracy hA
    (seedTaperRates N)
  obtain ⟨A, C₄, hC₄, η₄, hη₄, h₄⟩ := H.exists_slab_compare hℓ (seedTaperRates N)
    (show 0 < C₁ + 1 by positivity) e accuracy
  refine ⟨C₄ + (C₃ + C₅), by positivity, min (min η₁ η₂) (min (min η₃ η₄) η₅), by positivity,
    fun u hu κ hκ hκK y t V hV hVe ↦ ?_⟩
  have hε := u.eps_pos
  have hε₁ := (H.scales u).eps_le_one
  have hK : 0 < radialCut u.eps := radialCut_pos hε
  have hκ₀ : 0 < κ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le ((H.start_mem u).1.trans hκ.le)
  have hκm : κ ∈ Icc u.start (2 * radialCut u.eps) := ⟨hκ.le, by linarith only [hκK, hK]⟩
  have hεA : 0 ≤ u.eps ^ accuracy := Real.rpow_nonneg hε.le _
  let z := seedTaperClockPoint (seedTaperRates N) u.eps u.radius t κ y
  have hz : u.start < z.1 := hκ
  have hn : (Ici u.start ×ˢ univ : Set InwardSpherePoint) ∈ 𝓝 z :=
    mem_of_superset (prod_mem_nhds (Ioi_mem_nhds hz) univ_mem) fun w hw ↦ ⟨hw.1.le, hw.2⟩
  have j₁ := seedTaper_fderiv_le_of_eventuallyEq hz
    (show V =ᶠ[𝓝 z] H.slabPotential u by filter_upwards [hn] with w hw using hVe hw)
    fun k hk ↦ h₁ u (hu.trans_le ((min_le_left _ _).trans (min_le_left _ _))) k hk κ hκm y
      ((t / u.eps) • seedTaperRates N)
  have hi : 1 ≤ u.eps⁻¹ ^ e := one_le_pow₀ ((one_le_inv₀ hε).2 hε₁)
  have hC₁' : C₁ * u.eps⁻¹ ^ e ≤ (C₁ + 1) * u.eps⁻¹ ^ e := by linarith only [hi]
  have hv₁ : u.eps / 8 ≤ 2 * fderiv ℝ V z (1, 0) := by
    have h6 := (h₂ u (hu.trans_le ((min_le_left _ _).trans (min_le_right _ _))) κ hκm y
      ((t / u.eps) • seedTaperRates N)).1
    rw [← H.slabVelocity_eq hVe hz]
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
  have hzero : ‖fderiv ℝ (V - V) z‖ ≤ (C₁ + 1) * u.eps ^ A ∧
      ‖fderiv ℝ (fderiv ℝ (V - V)) z‖ ≤ (C₁ + 1) * u.eps ^ A := by
    have h6 : 0 ≤ (C₁ + 1) * u.eps ^ A := by positivity
    refine seedTaper_fderiv_le_of_eventuallyEq hz (U := fun _ ↦ 0)
      (Eventually.of_forall fun w ↦ sub_self (V w)) fun k _ ↦ ?_
    rw [iteratedFDerivWithin_fun_zero]
    exact norm_zero.trans_le h6
  have h6 := h₄ u (hu.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans
    (min_le_right _ _)))) κ hκm y t V V hV hV (j₁.1.trans hC₁') (j₁.2.trans hC₁')
      (j₁.1.trans hC₁') (j₁.2.trans hC₁') hzero.1 hzero.2 hv₁ hv₁
  have h7 : |scaledAcousticGraphRhs u.alpha (u.eps ^ 2 * seedTaperEll N Λ aStar) 0
      (seedTaperClock (seedTaperRates N) u.eps u.radius V) t κ y| ≤
        (C₃ + C₅) * u.eps ^ accuracy := by
    by_cases hy : ∃ k, dist (u.radius • (y : Space))
        (u.radius • ((H.packet u).centers k : Space)) < 3 * u.packetScale
    · obtain ⟨k, hk⟩ := hy
      refine (h₃ u (hu.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans
        (min_le_left _ _)))) k (fun q ↦ V (q.2.1, u.radius • q.2.2, q.1))
          (hV.comp (contDiff_snd.fst.prodMk ((contDiff_snd.snd.const_smul _).prodMk contDiff_fst)))
          (fun q hq ↦ hVe ⟨hq.2.1, mem_univ _⟩) t κ hκm y hk).trans ?_
      rw [add_mul]
      exact le_add_of_nonneg_right (mul_nonneg hC₅ hεA)
    · push Not at hy
      refine (h₅ u (hu.trans_le ((min_le_right _ _).trans (min_le_right _ _))) κ hκ hκK y hy t V
        hV hVe).trans ?_
      rw [add_mul]
      exact le_add_of_nonneg_left (mul_nonneg hC₃ hεA)
  have h8 := abs_le.1 h6
  have h9 := abs_le.1 h7
  rw [add_mul]
  exact abs_le.2 ⟨by linarith only [h8.2, h9.1], by linarith only [h8.1, h9.2]⟩

/-- Regularity of the terms of the model residual in a chart. -/
private theorem continuousAt_model {G : H.family.ChartIndex → Lift → ℝ} {k : H.family.ChartIndex}
    {p : Lift} (hp : p.1.2 ∈ H.family.atlas.disk k) (hG : ContDiffAt ℝ ∞ (G k) p)
    (hR : 2 * fderiv ℝ (G k) p seedTaperNull ≠ 0) (L : H.Index → ℝ) :
    ContinuousAt (H.family.atlas.model L G k) p := by
  have h1 : ContDiffAt ℝ ∞ (fun p ↦ 2 * fderiv ℝ (G k) p seedTaperNull) p :=
    contDiffAt_const.mul ((hG.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)
  have h2 (v : Lift) : ContinuousAt
      (fun p ↦ fderiv ℝ (fun p ↦ 2 * fderiv ℝ (G k) p seedTaperNull) p v) p :=
    ((h1.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const).continuousAt
  have h3 (a : Fin 3 × Fin 3) : ContinuousAt (H.family.atlas.rot a (H.family.atlas.rot a G) k) p :=
    (SeedTaperAtlas.contDiffAt_rot (F := H.family.atlas.rot a G)
      (SeedTaperAtlas.contDiffAt_rot hG hp a) hp a).continuousAt
  have h4 : ContinuousAt (fun p : Lift ↦ p.1.1) p := by fun_prop
  exact ((((h2 _).div_const _).add ((h4.sub (continuousAt_const.div h1.continuousAt hR)).mul
    (h2 _))).add (continuousAt_const.mul (continuousAt_const.mul
      (tendsto_finsetSum _ fun a _ ↦ h3 a)))).add continuousAt_const

/-- Proposition 3.9: the model residual of the inward potential in the charts for `κ < K/4` and all
angles. -/
theorem exists_potential_model_le (hd : 0 < d) (hℓ : 0 < seedTaperEll N Λ aStar) {m : ℕ}
    (hm : 1 ≤ m) (hr : r = 2 * m - 2) (accuracy : ℝ) (hA : accuracy + 1 ≤ m)
    (hcore : inwardCoreResidualStage 0 accuracy ≤ r) :
    ∃ C ≥ (0 : ℝ), ∃ η > (0 : ℝ), ∀ k : H.family.ChartIndex, k.1.eps < η →
      ∀ p : Lift, p.1.2 ∈ H.family.atlas.disk k → k.1.start < p.1.1 →
        p.1.1 < radialCut k.1.eps / 4 →
        |H.family.atlas.model (fun u ↦ u.eps ^ 2 * seedTaperEll N Λ aStar) H.potential k p| ≤
          C * k.1.eps ^ accuracy := by
  obtain ⟨C, hC, η, hη, h⟩ := H.exists_clock_model_le hd hℓ hm hr accuracy hA hcore
  obtain ⟨η₂, hη₂, h₂⟩ := H.exists_slabVelocity_bounds hℓ
  refine ⟨C, hC, min η η₂, by positivity, fun k hk p hy hp hpK ↦ ?_⟩
  let A := H.family.atlas
  let u := k.1
  have hε := u.eps_pos
  have hK : 0 < radialCut u.eps := radialCut_pos hε
  have hJ : 0 < u.radius := (H.scales u).radius_pos
  obtain ⟨V, hV, hVe, -⟩ := exists_seedTaper_extension (H.slabPotential_contDiffOn hℓ u)
  let s : Angles := (A.shear / A.eps (A.base k)) • p.1.2
  let v := A.point k p.1.2
  let Ω : Angles := (1 / (A.time : ℝ), Real.sqrt 2 / (A.time : ℝ))
  -- The taper is one for `κ < K/4`.
  have hag {q : Cover} (hqK : q.2.1 < radialCut u.eps / 4) :
      H.inward u q = H.slabPotential u (q.2.1, u.radius • q.2.2, q.1) := by
    have h2 : inwardRadialCutoff (q.2.1 / radialCut u.eps) = 1 := by
      refine inwardRadialCutoff_eq_one ?_
      rw [div_le_iff₀ hK]
      linarith only [hqK]
    change _ = _ + _ * _
    rw [h2, one_mul]
    rfl
  let M : Angles → ℝ := fun θ ↦ A.model (fun u ↦ u.eps ^ 2 * seedTaperEll N Λ aStar) H.potential k
    (p.1, θ + s)
  -- The model residual in terms of the potential on the slab.
  have hM (θ : Angles) : M θ = acousticModelGraphRhs u.radius
      (u.eps ^ 2 * seedTaperEll N Λ aStar) 0 (fun q : Chart ↦ H.slabPotential u
        (q.2.1, u.radius • q.2.2, q.1 • (u.eps⁻¹ • Ω) + θ)) 0 p.1.1 v := by
    have h1 := SeedTaperAtlas.acousticModelGraphRhs_eq_model (A := A) (G := H.inward)
      (fun u ↦ u.eps ^ 2 * seedTaperEll N Λ aStar) (k := k) (p := (p.1, θ + s)) hy
      (by
        have h2 : ContinuousAt (fun q : Cover ↦ q.2.1) ((θ + s) - s, p.1.1, (v : Space)) := by
          fun_prop
        filter_upwards [h2.eventually (Ioi_mem_nhds hp)] with q hq
        exact H.inward_contDiffAt hℓ u hq)
    refine h1.symm.trans (acousticModelGraphRhs_eq_of_eventuallyEq ?_)
    have h6 : ContinuousAt (fun q : Chart ↦ q.2.1) (0, p.1.1, (v : Space)) := by fun_prop
    filter_upwards [h6.eventually (Iio_mem_nhds hpK)] with q hq
    refine (hag hq).trans ?_
    change H.slabPotential u (q.2.1, u.radius • q.2.2, q.1 • (u.eps⁻¹ • Ω) + (θ + s - s)) = _
    rw [add_sub_cancel_right]
  have horbit (t : ℝ) : |M (t • Ω)| ≤ C * u.eps ^ accuracy := by
    have h4 := h u (hk.trans_le (min_le_left _ _)) p.1.1 hp hpK v (u.eps * t) V hV hVe
    rw [← seedTaper_acousticModelGraphRhs_translate] at h4
    rw [hM]
    refine (le_of_eq (congrArg abs ?_)).trans h4
    have h6 : ContinuousAt (fun q : Chart ↦ q.2.1) (0, p.1.1, (v : Space)) := by fun_prop
    refine acousticModelGraphRhs_eq_of_eventuallyEq ?_
    filter_upwards [h6.eventually (Ioi_mem_nhds hp)] with q hq
    have h7 : V (q.2.1, u.radius • q.2.2, ((q.1 + u.eps * t) / u.eps) • Ω) =
        H.slabPotential u (q.2.1, u.radius • q.2.2, ((q.1 + u.eps * t) / u.eps) • Ω) :=
      hVe ⟨le_of_lt hq, mem_univ _⟩
    refine Eq.trans ?_ h7.symm
    refine congrArg (fun α : Angles ↦ H.slabPotential u (q.2.1, u.radius • q.2.2, α)) ?_
    rw [smul_smul, ← add_smul]
    refine congrArg (· • Ω) ?_
    field_simp
  -- The null velocity does not vanish.
  have hvel (θ : Angles) : 2 * fderiv ℝ (H.potential k) (p.1, θ + s) seedTaperNull ≠ 0 := by
    let z : InwardSpherePoint := (p.1.1, u.radius • (v : Space), θ)
    have hz : u.start < z.1 := hp
    have hκ₀ : 0 < p.1.1 := (by norm_num : (0 : ℝ) < 1 / 2).trans_le
      ((H.start_mem u).1.trans hp.le)
    have h1 := (h₂ u (hk.trans_le (min_le_right _ _)) p.1.1
      ⟨hp.le, by linarith only [hpK, hK]⟩ v θ).1
    rw [H.slabVelocity_eq hVe hz] at h1
    have h2 : HasDerivAt (fun τ : ℝ ↦ ((p.1, θ + s) : Lift) + τ • seedTaperNull)
        seedTaperNull 0 := by
      have h3 := ((hasDerivAt_id' (0 : ℝ)).smul_const (seedTaperNull : Lift)).const_add
        ((p.1, θ + s) : Lift)
      rwa [one_smul] at h3
    have h3 : HasDerivAt (fun τ : ℝ ↦ z + τ • ((1, 0) : InwardSpherePoint)) (1, 0) 0 := by
      have h4 := ((hasDerivAt_id' (0 : ℝ)).smul_const ((1, 0) : InwardSpherePoint)).const_add z
      rwa [one_smul] at h4
    have h4 : HasFDerivAt (H.potential k) (fderiv ℝ (H.potential k) (p.1, θ + s))
        (((p.1, θ + s) : Lift) + (0 : ℝ) • seedTaperNull) := by
      rw [zero_smul, add_zero]
      exact ((H.potential_contDiffAt hℓ (p := (p.1, θ + s)) hy hp).differentiableAt
        (by simp)).hasFDerivAt
    have h5 : HasFDerivAt V (fderiv ℝ V z) (z + (0 : ℝ) • ((1, 0) : InwardSpherePoint)) := by
      rw [zero_smul, add_zero]
      exact (hV.differentiable (by simp) z).hasFDerivAt
    have h6 := h4.comp_hasDerivAt (0 : ℝ) h2
    have h7 := h5.comp_hasDerivAt (0 : ℝ) h3
    have h8 : (H.potential k ∘ fun τ : ℝ ↦ ((p.1, θ + s) : Lift) + τ • seedTaperNull) =ᶠ[𝓝 0]
        V ∘ fun τ : ℝ ↦ z + τ • ((1, 0) : InwardSpherePoint) := by
      have h9 : ContinuousAt (fun τ : ℝ ↦ p.1.1 + τ) 0 := by fun_prop
      have h10 : p.1.1 + 0 ∈ Ioo u.start (radialCut u.eps / 4) := by
        rw [add_zero]
        exact ⟨hp, hpK⟩
      filter_upwards [h9.eventually (Ioo_mem_nhds h10.1 h10.2)] with τ hτ
      have h11 : ((p.1, θ + s) : Lift) + τ • seedTaperNull = ((p.1.1 + τ, p.1.2), θ + s) := by
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        · change p.1.1 + τ * 1 = _
          rw [mul_one]
        · change p.1.2 + τ • (0 : ℝ × ℝ) = _
          rw [smul_zero, add_zero]
        · change θ + s + τ • (0 : ℝ × ℝ) = _
          rw [smul_zero, add_zero]
      have h12 : z + τ • ((1, 0) : InwardSpherePoint) = (p.1.1 + τ, u.radius • (v : Space), θ) := by
        refine Prod.ext ?_ ?_
        · change p.1.1 + τ * 1 = _
          rw [mul_one]
        · change (u.radius • (v : Space), θ) + τ • (0 : Space × Angles) = _
          rw [smul_zero, add_zero]
      rw [Function.comp_apply, Function.comp_apply, h11, h12,
        hVe (x := (p.1.1 + τ, u.radius • (v : Space), θ)) ⟨hτ.1.le, mem_univ _⟩]
      have h13 : H.potential k ((p.1.1 + τ, p.1.2), θ + s) =
          H.inward u (θ + s - s, p.1.1 + τ, (v : Space)) := rfl
      rw [h13, hag hτ.2, add_sub_cancel_right]
    have h9 : fderiv ℝ (H.potential k) (p.1, θ + s) seedTaperNull = fderiv ℝ V z (1, 0) :=
      h6.unique (h7.congr_of_eventuallyEq h8)
    rw [h9]
    exact ((by positivity : 0 < 1 / (2 * p.1.1)).trans_le h1).ne'
  have hcont : Continuous M := by
    rw [continuous_iff_continuousAt]
    intro θ
    exact (H.continuousAt_model (p := (p.1, θ + s)) hy (H.potential_contDiffAt hℓ hy hp) (hvel θ)
      _).comp (f := fun θ : Angles ↦ ((p.1, θ + s) : Lift)) (by fun_prop)
  have hper {w : Angles} (hw : ∀ (t : ℝ) (x : Space) (θ : Angles),
      H.slabPotential u (t, x, θ + w) = H.slabPotential u (t, x, θ)) (θ : Angles) :
      M (θ + w) = M θ := by
    rw [hM, hM]
    refine congrArg (fun G : Chart → ℝ ↦ acousticModelGraphRhs u.radius
      (u.eps ^ 2 * seedTaperEll N Λ aStar) 0 G 0 p.1.1 v) (funext fun q ↦ ?_)
    rw [← add_assoc, hw]
  have h3 := seedTaper_abs_le_of_orbit hcont
    (fun t x ↦ by
      have h4 := hper (w := (2 * Real.pi, 0)) (fun t x θ ↦ by
        have h5 := (H.stage u r).physicalPotential_periodic_fst (H.packet u)
          (incidentLabels hN hΛ) r u.eps (radialCut u.eps) (H.radialPotential u) t x θ.2 θ.1
        change H.slabPotential u (t, x, (θ.1 + 2 * Real.pi, θ.2 + 0)) = _
        rw [add_zero]
        exact h5) (x, t)
      change M (x + 2 * Real.pi, t + 0) = _ at h4
      rwa [add_zero] at h4)
    (fun x t ↦ by
      have h4 := hper (w := (0, 2 * Real.pi)) (fun t x θ ↦ by
        have h5 := (H.stage u r).physicalPotential_periodic_snd (H.packet u)
          (incidentLabels hN hΛ) r u.eps (radialCut u.eps) (H.radialPotential u) t x θ.1 θ.2
        change H.slabPotential u (t, x, (θ.1 + 0, θ.2 + 2 * Real.pi)) = _
        rw [add_zero]
        exact h5) (x, t)
      change M (x + 0, t + 2 * Real.pi) = _ at h4
      rwa [add_zero] at h4)
    A.time_pos horbit (p.2 - s)
  change |A.model _ H.potential k (p.1, p.2 - s + s)| ≤ _ at h3
  rwa [sub_add_cancel] at h3

end SeedTaperHistory

end NLW
