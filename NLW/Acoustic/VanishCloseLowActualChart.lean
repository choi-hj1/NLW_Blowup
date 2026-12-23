module

public import NLW.Acoustic.VanishCloseHighFaceLimitChart
public import NLW.Acoustic.VanishCloseHighFaceSlow
public import NLW.Acoustic.VanishCloseLowActualRadial

import all NLW.Acoustic.VanishCloseLowActualEntries
import NLW.Acoustic.VanishCloseHighFaceCutoff
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The diagonal symbol of the energy identity in a compact chart

Step 3 of the proof of Lemma 8.11. For a real test which is a function of the phases, of the
position, of the scaled frequency and of the direction, the diagonal symbol `∂ₐ q + {G, q} + (r₁
- 2 c) q` of the energy identity is the slow symbol of the compact chart minus the sign times `ν'(H
λ)` times the bracket with the root.

* `lowChartMetric`, `lowChartDrift`: the coefficients as functions of time and position.
* `vanishCloseLowActualTransport_eq_rate`: the logarithmic rate `r₁` in the chart.
* `lowActual_diagonal_eq_chart`: the diagonal symbol.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "J" => japaneseBracket
local notation "Sym" => (ℝ → Space → Space → ℂ)
local notation "Mat" => (Space →L[ℝ] Space)
local notation "RayR" => ResolvedRayPhase Space
local notation "𝐞" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- The entries of a metric as functions of time and position. -/
@[expose] def lowChartMetric (A : ℝ → Space → Mat) (i j : Fin 3) (z : FT) : ℝ :=
  highEntry i j (A z.1 z.2)

/-- A drift as a function of time and position. -/
@[expose] def lowChartDrift (b : ℝ → Space → Space) (z : FT) : Space := b z.1 z.2

section Basic

variable {A : ℝ → Space → Mat} {b : ℝ → Space → Space}

theorem highRootAt_lowChartMetric (A : ℝ → Space → Mat) (t : ℝ) (w : Space × Space) :
    highRootAt (lowChartMetric A) t w = vanishCloseLowActualRoot (A t w.1) w.2 := by
  rw [highRootAt, vanishCloseLowActualRoot]
  congr 2
  exact quad_highEntry (A t w.1) w.2

theorem highMomentumAt_lowChartDrift (b : ℝ → Space → Space) (t : ℝ) (w : Space × Space) :
    highMomentumAt (lowChartDrift b) t w = ⟪b t w.1, w.2⟫_ℝ := by
  rw [highMomentumAt, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

theorem differentiable_lowChartMetric (hA : ContDiff ℝ ∞ (uncurry A)) (i j : Fin 3) :
    Differentiable ℝ (lowChartMetric A i j) :=
  (contDiff_const.inner ℝ (hA.clm_apply contDiff_const)).differentiable (by simp)

end Basic

/-- A Poisson bracket of functions which are real near the point is real. -/
private theorem hamilton_ofReal {f g : Space × Space → ℂ} {F G : Space × Space → ℝ}
    {w : Space × Space} (hf : f = fun x ↦ (F x : ℂ)) (hg : g =ᶠ[𝓝 w] fun x ↦ (G x : ℂ))
    (hF : DifferentiableAt ℝ F w) (hG : DifferentiableAt ℝ G w) :
    highSignedHamilton f g w = (vanishCloseHighPoisson F G w : ℂ) := by
  have h₁ (v : Space × Space) : fderiv ℝ f w v = ((fderiv ℝ F w v : ℝ) : ℂ) := by
    rw [hf]
    exact congrArg (fun N ↦ N v) (Complex.ofRealCLM.hasFDerivAt.comp w hF.hasFDerivAt).fderiv
  have h₂ (v : Space × Space) : fderiv ℝ g w v = ((fderiv ℝ G w v : ℝ) : ℂ) := by
    rw [hg.fderiv_eq]
    exact congrArg (fun N ↦ N v) (Complex.ofRealCLM.hasFDerivAt.comp w hG.hasFDerivAt).fderiv
  simp only [highSignedHamilton, vanishCloseHighPoisson, h₁, h₂]
  push_cast
  rfl

private theorem highPoisson_sub_mul {M Λ G F : Space × Space → ℝ} {w : Space × Space} {a : ℝ}
    (h : ∀ v, fderiv ℝ G w v = fderiv ℝ M w v - a * fderiv ℝ Λ w v) :
    vanishCloseHighPoisson G F w =
      vanishCloseHighPoisson M F w - a * vanishCloseHighPoisson Λ F w := by
  simp only [vanishCloseHighPoisson, h, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

section Chart

variable {K : Set Space} {y₀ : Space} {κ D δ : ℝ} {A A' : ℝ → Space → Mat}
  {b : ℝ → Space → Space} {H θ : ℝ → ℝ}

/-- The rate `r₁` of the root along the slow flow, in the chart. -/
theorem vanishCloseLowActualTransport_eq_rate (h : VanishCloseLowActualGeometry K y₀ κ D δ A A' b H θ)
    (hκ : 0 < κ) (hb : Differentiable ℝ (lowChartDrift b)) (ϑ : TorusPhase) (η R ν t : ℝ)
    (y ξ : Space) :
    vanishCloseLowActualTransport A A' b t y ξ = ((highChartAt (lowChartMetric A) (lowChartDrift b)
      ϑ η R ν (J ξ) t (y, (J ξ)⁻¹ • ξ)).rate : ℂ) := by
  have hJ := japaneseBracket_pos ξ
  let w : Space × Space := (y, (J ξ)⁻¹ • ξ)
  let g := highChartAt (lowChartMetric A) (lowChartDrift b) ϑ η R ν (J ξ) t w
  have hw : (w.1, J ξ • w.2) = (y, ξ) := by
    dsimp only [w]
    rw [smul_inv_smul₀ hJ.ne']
  have hr := vanishCloseLowActualRoot_pos hκ (h.elliptic t y) ξ
  have hpos : 0 < 1 + HighChart.quad (fun i j ↦ lowChartMetric A i j (t, w.1)) (J ξ • w.2) := by
    refine Real.sqrt_pos.1 ?_
    have h₁ : √(1 + HighChart.quad (fun i j ↦ lowChartMetric A i j (t, w.1)) (J ξ • w.2)) =
        vanishCloseLowActualRoot (A t y) ξ := by
      rw [show J ξ • w.2 = ξ from congrArg Prod.snd hw]
      exact highRootAt_lowChartMetric A t (y, ξ)
    rw [h₁]
    exact hr
  have hbd := fun i j ↦ differentiable_lowChartMetric h.smooth i j
  have hlen : vanishCloseLowActualRoot (A t y) ξ = J ξ * g.length := by
    have h₁ := highRootAt_eq (b := lowChartMetric A) (B := lowChartDrift b) (θ := ϑ) (h := η) (R := R)
      (ν := ν) (t := t) hJ w
    rwa [hw, highRootAt_lowChartMetric] at h₁
  have hg₀ : g.length ≠ 0 := by
    intro h₀
    rw [h₀, mul_zero] at hlen
    exact hr.ne' hlen
  -- the derivative in time
  have ht : (vanishCloseLowActualRate A A' t y ξ).re * vanishCloseLowActualRoot (A t y) ξ =
      J ξ * (HighChart.quad g.1.2.2.1 w.2 / (2 * g.length)) := by
    have h₁ := hasDerivAt_highRootAt (B := lowChartDrift b) (θ := ϑ) (h := η) (R := R) (ν := ν)
      hbd hJ hpos
    simp only [hw, highRootAt_lowChartMetric] at h₁
    exact (hasDerivAt_root h hκ t y ξ).unique h₁
  -- the bracket
  obtain ⟨d₁, f₁, b₁⟩ := highRootAt_gradients (B := lowChartDrift b) (θ := ϑ) (h := η) (R := R) (ν := ν)
    hbd hpos hJ
  obtain ⟨d₂, f₂, b₂⟩ := highMomentumAt_gradients (b := lowChartMetric A) (θ := ϑ) (h := η) (R := R)
    (ν := ν) (r := J ξ) (t := t) hb w
  rw [hw] at d₁ f₁ b₁ d₂ f₂ b₂
  have hP : vanishCloseLowActualPoisson (vanishCloseLowActualDrift b)
      (vanishCloseLowActualRootSymbol A) t y ξ =
        ((J ξ * (⟪b t y, g.base⟫_ℝ - ⟪g.momentum, g.fiber⟫_ℝ) : ℝ) : ℂ) := by
    refine (hamilton_ofReal (F := highMomentumAt (lowChartDrift b) t)
      (G := highRootAt (lowChartMetric A) t) (funext fun x ↦ ?_) (.of_forall fun x ↦ ?_) d₂ d₁).trans ?_
    · rw [highMomentumAt_lowChartDrift]
      rfl
    · exact (congrArg Complex.ofReal (highRootAt_lowChartMetric A t x)).symm
    · rw [highPoisson_eq_inner, f₁, b₁, f₂, b₂, real_inner_smul_left, real_inner_smul_right, ← mul_sub]
      rfl
  have hrate := rate_real (A := A) (A' := A') t y ξ
  have hrr : (vanishCloseLowActualRate A A' t y ξ).re =
      HighChart.quad g.1.2.2.1 w.2 / (2 * g.length) / g.length := by
    rw [hlen] at ht
    have h₂ : J ξ ≠ 0 := hJ.ne'
    field_simp at ht ⊢
    linarith only [ht]
  rw [vanishCloseLowActualTransport, hP, ← hrate, hrr, hlen, ← Complex.ofReal_mul,
    ← Complex.ofReal_add]
  congr 1
  change _ = (HighChart.quad g.1.2.2.1 w.2 / (2 * g.length) + ⟪b t y, g.base⟫_ℝ -
    ⟪g.momentum, g.fiber⟫_ℝ) / g.length
  have h₂ : J ξ ≠ 0 := hJ.ne'
  field_simp
  ring

/-- Step 3 of the proof of Lemma 8.11. The diagonal symbol of the energy identity in the compact
chart, for a real test which is a function of the phases, of the position, of the compact radius `c₀
H λ / (1 + c₀ H λ)` and of the direction at frequencies of length above one. -/
theorem lowActual_diagonal_eq_chart (h : VanishCloseLowActualGeometry K y₀ κ D δ A A' b H θ)
    (hκ : 0 < κ) (hsym : ∀ t y i j, highEntry i j (A t y) = highEntry j i (A t y))
    (hb : Differentiable ℝ (lowChartDrift b)) {ζ : ℝ → ℝ} (hζ : Differentiable ℝ ζ) {Ω : ℝ × ℝ}
    {ϑ : ℝ → TorusPhase} {t : ℝ} (hϑ : HasDerivAt ϑ (torusAngularVelocity Ω (ϑ t)) t)
    {f : RayR → ℝ} (hf : Differentiable ℝ f) {c₀ : ℝ} (hc₀ : 0 < c₀) (c : ℝ) {q q' : Sym}
    (hq : ∀ s y ξ, 1 < ‖ξ‖ → q s y ξ = ((f (ϑ s, y, c₀ * H s * vanishCloseLowActualRoot (A s y) ξ /
      (1 + c₀ * H s * vanishCloseLowActualRoot (A s y) ξ), ‖ξ‖⁻¹ • ξ) : ℝ) : ℂ))
    {y ξ : Space} (hξ : 1 < ‖ξ‖) (hq' : HasDerivAt (fun s ↦ q s y ξ) (q' t y ξ) t) (i : Bool) {R : ℝ}
    (hR : ‖ξ‖ < R) :
    let g := highChartAt (lowChartMetric A) (lowChartDrift b) (ϑ t) (H t) R 0 (J ξ) t
      (y, (J ξ)⁻¹ • ξ)
    let k := H t * vanishCloseLowActualRoot (A t y) ξ
    q' t y ξ + vanishCloseLowActualPoisson (vanishCloseLowActualGenerator ζ i A b H θ) q t y ξ +
        (vanishCloseLowActualTransport A A' b t y ξ - 2 * c) * q t y ξ =
      ((highChartSlow c₀ Ω δ c f g -
        lowSheetSign i * (ζ k + k * deriv ζ k) * highChartRoot c₀ f g : ℝ) : ℂ) := by
  intro g k
  have hJ := japaneseBracket_pos ξ
  have hR₀ : 0 < R := (zero_le_one.trans_lt hξ).trans hR
  let w : Space × Space := (y, (J ξ)⁻¹ • ξ)
  have hw₂ : J ξ • w.2 = ξ := smul_inv_smul₀ hJ.ne' ξ
  have hw : (w.1, J ξ • w.2) = (y, ξ) := Prod.ext rfl hw₂
  have hξ₀ : ξ ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans hξ)
  have hx : w.2 ≠ 0 := smul_ne_zero (inv_ne_zero hJ.ne') hξ₀
  let bb := lowChartMetric A
  let BB := lowChartDrift b
  have hrA (s : ℝ) (y ξ : Space) : highRootAt bb s (y, ξ) = vanishCloseLowActualRoot (A s y) ξ :=
    highRootAt_lowChartMetric A s (y, ξ)
  have hpos : 0 < 1 + HighChart.quad (fun i j ↦ bb i j (t, w.1)) (J ξ • w.2) := by
    refine Real.sqrt_pos.1 ?_
    have h₁ : √(1 + HighChart.quad (fun i j ↦ bb i j (t, w.1)) (J ξ • w.2)) =
        highRootAt bb t (y, ξ) := by rw [hw₂]; rfl
    rw [h₁, hrA]
    exact vanishCloseLowActualRoot_pos hκ (h.elliptic t y) ξ
  have hbd := fun i j ↦ differentiable_lowChartMetric h.smooth i j
  let P (s : ℝ) := vanishCloseHighProduct (vanishCloseFrequencyCutoff R) f (ϑ s) (c₀ * H s)
    (highRootAt bb s)
  -- the test is the product near the point
  have hqP (s : ℝ) (y' ξ' : Space) (h₁ : 1 < ‖ξ'‖) (h₂ : ‖ξ'‖ < R) :
      q s y' ξ' = (P s (y', ξ') : ℂ) := by
    rw [hq s y' ξ' h₁]
    congr 1
    dsimp only [P, vanishCloseHighProduct]
    rw [vanishCloseFrequencyCutoff_one hR₀ h₂.le, one_mul, hrA]
  have hnear : uncurry (q t) =ᶠ[𝓝 (y, ξ)] fun x ↦ (P t x : ℂ) := by
    have hc : Continuous fun x : Space × Space ↦ ‖x.2‖ := continuous_snd.norm
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hξ),
      hc.continuousAt.eventually (gt_mem_nhds hR)] with x h₁ h₂
    exact hqP t x.1 x.2 h₁ h₂
  -- the slow part
  obtain ⟨D₁, hD₁, hslow⟩ := highSlow_test (b := bb) (B := BB) (ν := 0) (ϑ := ϑ) (η := H) hϑ
    ((h.hasDerivAt_scale t).congr_deriv (by ring)) (h.scale_pos t) hbd hb
    (fun i j z ↦ hsym z.1 z.2 i j) hR₀ hJ hc₀ hf c hx hpos
  have hdamp := vanishCloseDampingSymbol_eq (b := bb) (B := BB) (θ := ϑ t) (h := H t) (R := R)
    (ν := 0) (fun i j z ↦ hsym z.1 z.2 i j) hJ c hpos
  have hrate := vanishCloseLowActualTransport_eq_rate h hκ hb (ϑ t) (H t) R 0 t y ξ
  have hroot := highPoisson_root_test (b := bb) (B := BB) (θ := ϑ t) (R := R) (ν := 0) hbd
    (h.scale_pos t) hR₀ hJ hc₀ hf hx hpos
  -- the derivative in time
  have hq'₁ : q' t y ξ = (D₁ : ℂ) := by
    refine hq'.unique ((hD₁.ofReal_comp).congr_of_eventuallyEq (.of_forall fun s ↦ ?_))
    change q s y ξ = (P s (w.1, J ξ • w.2) : ℂ)
    rw [hw]
    exact hqP s y ξ hξ hR
  -- the bracket
  obtain ⟨d₁, -, -⟩ := highRootAt_gradients (B := BB) (θ := ϑ t) (h := H t) (R := R) (ν := 0)
    hbd hpos hJ
  obtain ⟨d₂, -, -⟩ := highMomentumAt_gradients (b := bb) (θ := ϑ t) (h := H t) (R := R)
    (ν := 0) (r := J ξ) (t := t) hb w
  have hr₀ : 0 < highRootAt bb t (w.1, J ξ • w.2) := by
    rw [hw, hrA]
    exact vanishCloseLowActualRoot_pos hκ (h.elliptic t y) ξ
  have d₃ := (highPoisson_highProduct (H := highRootAt bb t) (θ := ϑ t) (w := (w.1, J ξ • w.2))
    ((contDiff_vanishCloseFrequencyCutoff hR₀).differentiable (by simp) _) hf d₁
      (smul_ne_zero hJ.ne' hx) (mul_nonneg hc₀.le (h.scale_pos t).le) hr₀).1
  rw [hw] at d₁ d₂ d₃ hslow hdamp hroot
  let a := lowSheetSign i * (ζ k + k * deriv ζ k)
  let Gr (x : Space × Space) : ℝ := highMomentumAt BB t x -
    lowSheetSign i * (highRootAt bb t x * ζ (H t * highRootAt bb t x))
  have hGr : HasFDerivAt Gr (fderiv ℝ (highMomentumAt BB t) (y, ξ) -
      a • fderiv ℝ (highRootAt bb t) (y, ξ)) (y, ξ) := by
    have h₁ := d₁.hasFDerivAt
    have h₂ := (hζ (H t * highRootAt bb t (y, ξ))).hasDerivAt.comp_hasFDerivAt (y, ξ)
      (h₁.const_mul (H t))
    refine (d₂.hasFDerivAt.sub ((h₁.mul h₂).const_mul (lowSheetSign i))).congr_fderiv ?_
    ext v
    all_goals
      change _ - lowSheetSign i * (highRootAt bb t (y, ξ) * (deriv ζ _ * (H t * _)) + _ * _) =
        _ - a * _
      dsimp only [a, k, comp_apply]
      rw [hrA]
      ring
  have hpoisson : vanishCloseLowActualPoisson (vanishCloseLowActualGenerator ζ i A b H θ) q t y ξ =
      ((vanishCloseHighPoisson (highMomentumAt BB t) (P t) (y, ξ) -
        a * highChartRoot c₀ f g : ℝ) : ℂ) := by
    refine (hamilton_ofReal (F := Gr) (G := P t) (funext fun x ↦ ?_) hnear hGr.differentiableAt
      d₃).trans ?_
    · change (⟪b t x.1, x.2⟫_ℝ : ℂ) - lowSheetSign i * (vanishCloseLowActualRoot (A t x.1) x.2 *
        ζ (H t * vanishCloseLowActualRoot (A t x.1) x.2)) = _
      dsimp only [Gr]
      rw [highMomentumAt_lowChartDrift, show highRootAt bb t x = _ from hrA t x.1 x.2]
      push_cast
      rfl
    · rw [highPoisson_sub_mul (M := highMomentumAt BB t) (Λ := highRootAt bb t) (a := a) fun v ↦ by
        rw [hGr.fderiv]; rfl,
        show vanishCloseHighPoisson (highRootAt bb t) (P t) (y, ξ) = highChartRoot c₀ f g from hroot]
  have hrate' : vanishCloseLowActualTransport A A' b t y ξ = (g.rate : ℂ) := hrate
  rw [hdamp] at hslow
  have hs : highChartSlow c₀ Ω δ c f g = D₁ + vanishCloseHighPoisson (highMomentumAt BB t) (P t)
    (y, ξ) + (g.rate - 2 * c) * P t (y, ξ) := hslow.symm
  rw [hq'₁, hpoisson, hrate', hqP t y ξ hξ hR, hs]
  dsimp only [a]
  push_cast
  ring

end Chart

end NLW
