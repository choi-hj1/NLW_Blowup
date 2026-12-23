module

public import NLW.Acoustic.SeedTaperSlabCompare
public import NLW.Acoustic.ScaledModelEstimate
public import NLW.Radial.WaveActualCoefficientJet
import NLW.Acoustic.OuterDampingSphere
import NLW.Acoustic.SeedSourceActualTail
import NLW.Angular.InwardExactCore
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Comparison of the scaled equation and the model equation at a point

Section 3.1, (3.2) and (3.5), and Proposition 3.9. The coefficients of the scaled equation differ
from those of the model equation by a multiple of `α`, which is exponentially small in `1/ε`. The
comparison of `SeedTaperSlabCompare` is stated here for potentials which are smooth near one point
of the slab only, and for graphs which agree with them on the unit sphere up to a constant.
-/

public section

noncomputable section

open Filter Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Chart" => ℝ × ℝ × Space

/-- The graph of a potential `V(κ, J y, θ)` along the orbit of the clock through `θ`. -/
@[expose] def seedSourceGraph (Ω : Angles) (ε J : ℝ) (V : InwardSpherePoint → ℝ) (θ : Angles)
    (q : Chart) : ℝ := V (q.2.1, J • q.2.2, (q.1 / ε) • Ω + θ)

/-- Two graphs which differ on the cylinder over the unit sphere by a constant have the same jet
there. -/
theorem seedSource_graphJet_congr {J a κ c : ℝ} {y : UnitSphere} {G₁ G₂ : Chart → ℝ}
    (h₁ : ContDiffAt ℝ 2 G₁ (a, κ, (y : Space))) (h₂ : ContDiffAt ℝ 2 G₂ (a, κ, (y : Space)))
    (h : ∀ᶠ q : Chart in 𝓝 (a, κ, (y : Space)), ‖q.2.2‖ = 1 → G₁ q = G₂ q + c)
    (e : OrthonormalBasis (Fin 3) ℝ Space) (he : e 0 = (y : Space)) :
    scaledAcousticGraphJet J G₁ a κ y e = scaledAcousticGraphJet J G₂ a κ y e := by
  have h₃ : fderiv ℝ (fun q : Chart ↦ G₂ q + c) = fderiv ℝ G₂ :=
    funext fun q ↦ fderiv_add_const c
  rw [scaledAcousticGraphJet_congr_sphere h₁ (h₂.add contDiffAt_const) h e he]
  simp only [scaledAcousticGraphJet, phaseGraphRadial, h₃]

/-- A function which is smooth near a point has there the germ of a smooth function. -/
private theorem exists_germ {f : InwardSpherePoint → ℝ} {z : InwardSpherePoint}
    (h : ∀ᶠ w in 𝓝 z, ContDiffAt ℝ ∞ f w) :
    ∃ g : InwardSpherePoint → ℝ, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 z] f := by
  obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.mp h
  let B : ContDiffBump z := ⟨r / 4, r / 2, by linarith only [hr], by linarith only [hr]⟩
  refine ⟨fun w ↦ B w * f w, contDiff_iff_contDiffAt.mpr fun w ↦ ?_, ?_⟩
  · by_cases hw : w ∈ closedBall z B.rOut
    · refine B.contDiffAt.mul (hrB (mem_ball.mpr ((mem_closedBall.mp hw).trans_lt ?_)))
      change r / 2 < r
      linarith only [hr]
    · have he : (fun w ↦ B w * f w) =ᶠ[𝓝 w] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hw] with v hv
        have hv' : v ∉ Function.support B := by
          rw [B.support_eq]
          exact fun hm ↦ hv (ball_subset_closedBall hm)
        rw [Function.notMem_support.mp hv', zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq he
  · filter_upwards [ball_mem_nhds z B.rIn_pos] with w hw
    rw [B.one_of_mem_closedBall (ball_subset_closedBall hw), one_mul]

/-- The first two differentials after a translation. -/
private theorem fderiv_shift (f : InwardSpherePoint → ℝ) (s w : InwardSpherePoint) :
    fderiv ℝ (fun w ↦ f (w + s)) w = fderiv ℝ f (w + s) ∧
      fderiv ℝ (fderiv ℝ fun w ↦ f (w + s)) w = fderiv ℝ (fderiv ℝ f) (w + s) := by
  have h (w : InwardSpherePoint) : fderiv ℝ (fun w ↦ f (w + s)) w = fderiv ℝ f (w + s) :=
    fderiv_comp_add_right s
  refine ⟨h w, ?_⟩
  rw [show fderiv ℝ (fun w ↦ f (w + s)) = fun w ↦ fderiv ℝ f (w + s) from funext h]
  exact fderiv_comp_add_right s

/-- The derivative in time of the graph of a smooth potential. -/
private theorem fderiv_time {Ω : Angles} {ε J : ℝ} {W : InwardSpherePoint → ℝ} (hW : ContDiff ℝ ∞ W)
    (hG : ContDiff ℝ ∞ (seedTaperClock Ω ε J W)) (t κ : ℝ) (y : UnitSphere) :
    fderiv ℝ (seedTaperClock Ω ε J W) (t, κ, (y : Space)) (1, 0) =
      fderiv ℝ W (seedTaperClockPoint Ω ε J t κ y) (0, 0, ε⁻¹ • Ω) := by
  have h₁ : HasDerivAt (fun s : ℝ ↦ ((s, κ, (y : Space)) : Chart)) (1, 0) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t (κ, (y : Space)))
  have h₂ : HasDerivAt (fun s : ℝ ↦ seedTaperClockPoint Ω ε J s κ y) (0, 0, ε⁻¹ • Ω) t := by
    have h₃ : HasDerivAt (fun s : ℝ ↦ (s / ε) • Ω) (ε⁻¹ • Ω) t := by
      have h₄ := ((hasDerivAt_id' t).div_const ε).smul_const Ω
      rwa [one_div] at h₄
    exact (hasDerivAt_const t κ).prodMk ((hasDerivAt_const t (J • (y : Space))).prodMk h₃)
  have h₃ := ((hG.differentiable (by simp)) (t, κ, (y : Space))).hasFDerivAt.comp_hasDerivAt t h₁
  have h₄ := ((hW.differentiable (by simp))
    (seedTaperClockPoint Ω ε J t κ y)).hasFDerivAt.comp_hasDerivAt t h₂
  exact h₃.unique h₄

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

/-- The two denominators `1 - α L κ` and `1 + α ∂_τ G` of the scaled equation do not vanish for
small `ε`, as `α` is smaller than every power of `ε`. Here `G` is the graph of a smooth potential
`W` with first derivatives at most `M ε^(-e)` at the point, and `1 - ε^(1/8) < κ ≤ 2 K`. -/
theorem exists_seedSource_denominator (hℓ : 0 < seedTaperEll N Λ aStar) (Ω : Angles) {M : ℝ} (hM : 0 < M)
    (e : ℕ) : ∃ η > (0 : ℝ), ∀ u : H.Index, u.eps < η → ∀ κ, u.start < κ →
      κ ≤ 2 * radialCut u.eps → u.alpha * (u.eps ^ 2 * seedTaperEll N Λ aStar) * κ < 1 ∧
      ∀ (y : UnitSphere) (W : InwardSpherePoint → ℝ), ContDiff ℝ ∞ W →
        ContDiff ℝ ∞ (seedTaperClock Ω u.eps u.radius W) →
        ‖fderiv ℝ W (seedTaperClockPoint Ω u.eps u.radius 0 κ y)‖ ≤ M * u.eps⁻¹ ^ e →
          phaseGraphSlope u.alpha (seedTaperClock Ω u.eps u.radius W) (0, κ, (y : Space)) ≠ 0 := by
  set ℓ := seedTaperEll N Λ aStar
  obtain ⟨η, hη, hα⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((eventually_rounded_radial_scale_mul_inv_pow_le_rpow hℓ (e + 1) 1).and
      (nhdsWithin_le_nhds (Iio_mem_nhds
        (show (0 : ℝ) < (2 * ℓ + M * ‖Ω‖ + 1)⁻¹ by positivity))))
  refine ⟨η, hη, fun u hu κ hκ hκK ↦ ?_⟩
  obtain ⟨hα₁, hα₂⟩ := hα (show u.eps ∈ Ioo 0 η from ⟨u.eps_pos, hu⟩)
  replace hα₁ := hα₁ u.alpha (H.scales u).alpha_pos (H.scales u).round
  rw [Real.rpow_one, abs_of_pos (H.scales u).alpha_pos] at hα₁
  have hε := u.eps_pos
  have hε₁ := (H.scales u).eps_le_one
  have hαp := (H.scales u).alpha_pos
  have hi : 1 ≤ u.eps⁻¹ := (one_le_inv₀ hε).2 hε₁
  have hκ₀ : 0 < κ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le ((H.start_mem u).1.trans hκ.le)
  have hsmall : u.eps * (2 * ℓ + M * ‖Ω‖ + 1) < 1 := by
    have h₁ : u.eps < (2 * ℓ + M * ‖Ω‖ + 1)⁻¹ := hα₂
    rwa [← one_div, lt_div_iff₀ (by positivity)] at h₁
  have h₂ : 0 ≤ u.eps * ℓ := by positivity
  have h₃ : 0 ≤ u.eps * (M * ‖Ω‖) := by positivity
  constructor
  · have h₄ : κ ≤ 2 * u.eps⁻¹ ^ (e + 1) := by
      have h₅ : radialCut u.eps ≤ u.eps⁻¹ := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
      have h₆ : u.eps⁻¹ ≤ u.eps⁻¹ ^ (e + 1) := le_self_pow₀ hi (Nat.succ_ne_zero e)
      linarith only [hκK, h₅, h₆]
    have h₅ : u.alpha * (u.eps ^ 2 * ℓ) * κ ≤ 2 * (u.eps * ℓ) := by
      calc u.alpha * (u.eps ^ 2 * ℓ) * κ ≤
            u.alpha * (1 * ℓ) * (2 * u.eps⁻¹ ^ (e + 1)) := by
              have h₆ : u.eps ^ 2 ≤ 1 := pow_le_one₀ hε.le hε₁
              gcongr
        _ = 2 * ((u.alpha * u.eps⁻¹ ^ (e + 1)) * ℓ) := by ring
        _ ≤ 2 * (u.eps * ℓ) := by gcongr
    linarith only [h₅, hsmall, h₃, hε]
  · intro y W hW hG hb
    rw [phaseGraphSlope, fderiv_time hW hG]
    set D := fderiv ℝ W (seedTaperClockPoint Ω u.eps u.radius 0 κ y) (0, 0, u.eps⁻¹ • Ω)
    have h₄ : ‖((0, 0, u.eps⁻¹ • Ω) : InwardSpherePoint)‖ ≤ u.eps⁻¹ * ‖Ω‖ := by
      have h₅ : 0 ≤ u.eps⁻¹ * ‖Ω‖ := by positivity
      refine max_le (norm_zero.trans_le h₅) (max_le (norm_zero.trans_le h₅) ?_)
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hε).le]
    have h₅ : |D| ≤ M * u.eps⁻¹ ^ e * (u.eps⁻¹ * ‖Ω‖) :=
      (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hb h₄ (norm_nonneg _) (by positivity))
    have h₆ : |u.alpha * D| ≤ u.eps * (M * ‖Ω‖) := by
      rw [abs_mul, abs_of_pos hαp]
      calc u.alpha * |D| ≤ u.alpha * (M * u.eps⁻¹ ^ e * (u.eps⁻¹ * ‖Ω‖)) := by gcongr
        _ = u.alpha * u.eps⁻¹ ^ (e + 1) * (M * ‖Ω‖) := by ring
        _ ≤ _ := by gcongr
    have h₇ := (abs_le.1 h₆).1
    have h₈ : 0 < 1 + u.alpha * D := by linarith only [h₇, hsmall, h₂, hε]
    exact h₈.ne'

/-- Section 3.1, (3.5) and (3.6), and Section 3.5 at one point `(κ, J y, θ)` with `1 - ε^(1/8) < κ ≤
2 K`, where `K = κ_+`. The potentials `V₁`, `V₂` have derivatives through order two at most `M
ε^(-e)` there, their velocities are at least `ε/8`, and the derivatives of the difference are at
most `M ε^A`, where `A` depends on `e` and on the accuracy. The graphs `G₁`, `G₂` agree with the
graphs of the potentials on the unit sphere, up to constants. Then the residual of `G₁` in the
scaled equation and the residual of `G₂` in the model equation differ by at most `C ε ^ accuracy`.
-/
theorem exists_seedSource_compare (hℓ : 0 < seedTaperEll N Λ aStar) (Ω : Angles) {M : ℝ} (hM : 0 < M)
    (e : ℕ) (accuracy : ℝ) :
    ∃ A : ℕ, ∃ C ≥ (0 : ℝ), ∃ η > (0 : ℝ), ∀ u : H.Index, u.eps < η → ∀ κ, u.start < κ →
      κ ≤ 2 * radialCut u.eps → ∀ (y : UnitSphere) (θ : Angles) (V₁ V₂ : InwardSpherePoint → ℝ),
        let z : InwardSpherePoint := (κ, u.radius • (y : Space), θ)
        WaveActualJet 2 V₁ z (M * u.eps⁻¹ ^ e) → WaveActualJet 2 V₂ z (M * u.eps⁻¹ ^ e) →
        WaveActualJet 2 (fun w ↦ V₁ w - V₂ w) z (M * u.eps ^ A) →
        u.eps / 8 ≤ 2 * fderiv ℝ V₁ z (1, 0) → u.eps / 8 ≤ 2 * fderiv ℝ V₂ z (1, 0) →
        ∀ (c₁ c₂ : ℝ) (G₁ G₂ : Chart → ℝ), ContDiffAt ℝ 2 G₁ (0, κ, (y : Space)) →
        ContDiffAt ℝ 2 G₂ (0, κ, (y : Space)) →
        (∀ᶠ q : Chart in 𝓝 (0, κ, (y : Space)), ‖q.2.2‖ = 1 →
          G₁ q = seedSourceGraph Ω u.eps u.radius V₁ θ q + c₁) →
        (∀ᶠ q : Chart in 𝓝 (0, κ, (y : Space)), ‖q.2.2‖ = 1 →
          G₂ q = seedSourceGraph Ω u.eps u.radius V₂ θ q + c₂) →
        ∀ b : OrthonormalBasis (Fin 3) ℝ Space, b 0 = (y : Space) →
          |(scaledAcousticGraphJet u.radius G₁ 0 κ y b).scaledRhs u.alpha
              (u.eps ^ 2 * seedTaperEll N Λ aStar) κ 0 -
            (scaledAcousticGraphJet u.radius G₂ 0 κ y b).modelRhs
              (u.eps ^ 2 * seedTaperEll N Λ aStar) κ 0| ≤ C * u.eps ^ accuracy := by
  obtain ⟨A, C, hC, η, hη, h⟩ := H.exists_slab_compare hℓ Ω hM e accuracy
  obtain ⟨η', hη', h'⟩ := H.exists_seedSource_denominator hℓ Ω hM e
  refine ⟨A, C, hC, min η η', lt_min hη hη', ?_⟩
  intro u hu κ hκ hκK y θ V₁ V₂ z j₁ j₂ j₃ r₁ r₂ c₁ c₂ G₁ G₂ hG₁ hG₂ e₁ e₂ b hb
  let s : InwardSpherePoint := (0, 0, θ)
  let z₀ := seedTaperClockPoint Ω u.eps u.radius 0 κ y
  have hz₀ : z₀ + s = z := by
    refine Prod.ext (add_zero κ) (Prod.ext (add_zero _) ?_)
    change (0 / u.eps) • Ω + θ = θ
    rw [zero_div, zero_smul, zero_add]
  have hclock {W : InwardSpherePoint → ℝ} (hW : ContDiff ℝ ∞ W) :
      ContDiff ℝ ∞ (seedTaperClock Ω u.eps u.radius W) :=
    hW.comp (contDiff_snd.fst.prodMk ((contDiff_snd.snd.const_smul _).prodMk
      ((contDiff_fst.div_const _).smul contDiff_const)))
  obtain ⟨g₁, hg₁, hge₁⟩ := exists_germ j₁.1
  obtain ⟨g₂, hg₂, hge₂⟩ := exists_germ j₂.1
  let W₁ : InwardSpherePoint → ℝ := fun w ↦ g₁ (w + s)
  let W₂ : InwardSpherePoint → ℝ := fun w ↦ g₂ (w + s)
  have hW₁ : ContDiff ℝ ∞ W₁ := hg₁.comp (contDiff_id.add contDiff_const)
  have hW₂ : ContDiff ℝ ∞ W₂ := hg₂.comp (contDiff_id.add contDiff_const)
  have d₁ := (j₁.congr hge₁).seedSource_fderiv_le
  have d₂ := (j₂.congr hge₂).seedSource_fderiv_le
  have d₃ := (j₃.congr (hge₁.sub hge₂)).seedSource_fderiv_le
  have f₁ := fderiv_shift g₁ s z₀
  have f₂ := fderiv_shift g₂ s z₀
  have f₃ := fderiv_shift (fun w ↦ g₁ w - g₂ w) s z₀
  rw [hz₀] at f₁ f₂ f₃
  have hcmp := h u (hu.trans_le (min_le_left _ _)) κ ⟨hκ.le, hκK⟩ y 0 W₁ W₂ hW₁ hW₂
    (f₁.1 ▸ d₁.1) (f₁.2 ▸ d₁.2) (f₂.1 ▸ d₂.1) (f₂.2 ▸ d₂.2) (f₃.1 ▸ d₃.1) (f₃.2 ▸ d₃.2)
    (by rw [f₁.1, hge₁.fderiv_eq]; exact r₁) (by rw [f₂.1, hge₂.fderiv_eq]; exact r₂)
  -- the graphs of the smooth potentials
  have hgraph {V g : InwardSpherePoint → ℝ} {G : Chart → ℝ} {c : ℝ} (hg : ContDiff ℝ ∞ g)
      (hge : g =ᶠ[𝓝 z] V) (hG : ContDiffAt ℝ 2 G (0, κ, (y : Space)))
      (he : ∀ᶠ q : Chart in 𝓝 (0, κ, (y : Space)), ‖q.2.2‖ = 1 →
        G q = seedSourceGraph Ω u.eps u.radius V θ q + c) :
      scaledAcousticGraphJet u.radius G 0 κ y b = scaledAcousticGraphJet u.radius
        (seedTaperClock Ω u.eps u.radius fun w ↦ g (w + s)) 0 κ y b := by
    have hW : ContDiff ℝ ∞ fun w ↦ g (w + s) := hg.comp (contDiff_id.add contDiff_const)
    have hc : ContinuousAt (fun q : Chart ↦
        ((q.2.1, u.radius • q.2.2, (q.1 / u.eps) • Ω + θ) : InwardSpherePoint))
          (0, κ, (y : Space)) := by fun_prop
    have hz : ((κ, u.radius • (y : Space), ((0 : ℝ) / u.eps) • Ω + θ) : InwardSpherePoint) = z := by
      rw [zero_div, zero_smul, zero_add]
    refine seedSource_graphJet_congr (c := c) hG ((hclock hW).of_le (by simp)).contDiffAt ?_ b hb
    have hge' := hge
    rw [← hz] at hge'
    filter_upwards [he, hc.eventually hge'] with q hq hq' hn
    rw [hq hn]
    refine congrArg (· + c) (hq'.symm.trans (congrArg g ?_))
    exact Prod.ext (add_zero _).symm (Prod.ext (add_zero _).symm rfl)
  obtain ⟨hden, hslope⟩ := h' u (hu.trans_le (min_le_right _ _)) κ hκ hκK
  have hs₁ : (scaledAcousticGraphJet u.radius G₁ 0 κ y b).scaledRhs u.alpha
      (u.eps ^ 2 * seedTaperEll N Λ aStar) κ 0 = scaledAcousticGraphRhs u.alpha
        (u.eps ^ 2 * seedTaperEll N Λ aStar) 0 (seedTaperClock Ω u.eps u.radius W₁) 0 κ y := by
    rw [hgraph hg₁ hge₁ hG₁ e₁]
    exact scaledAcousticGraphJet_scaledRhs_eq hb ((hclock hW₁).of_le (by simp)).contDiffAt
      (sub_pos.2 hden).ne'
      (hslope y W₁ hW₁ (hclock hW₁) (f₁.1 ▸ d₁.1))
  have hs₂ : (scaledAcousticGraphJet u.radius G₂ 0 κ y b).modelRhs
      (u.eps ^ 2 * seedTaperEll N Λ aStar) κ 0 = acousticModelGraphRhs u.radius
        (u.eps ^ 2 * seedTaperEll N Λ aStar) 0 (seedTaperClock Ω u.eps u.radius W₂) 0 κ y := by
    rw [hgraph hg₂ hge₂ hG₂ e₂]
    exact scaledAcousticGraphJet_modelRhs_eq hb ((hclock hW₂).of_le (by simp)).contDiffAt
  rw [hs₁, hs₂]
  exact hcmp

end SeedTaperHistory

end NLW
