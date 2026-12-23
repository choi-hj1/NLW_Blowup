module

public import NLW.Acoustic.VanishCloseSlopeBoost
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Positivity of the cosine rate for the interior seed

Step 3 of the proof of Lemma 7.6. The interior graph along an orbit of the time angles is a radial
function `g_b` of the hyperbolic radius plus a small multiple of the seed correction. Its covariant
jets are those of the radial function up to the jets of the correction, so the comparison of
`VanishCloseSlopeFrame` applies along the actual rays.

* `slopeCoreGraph`: the graph.
* `slopeCoreGraph_split`: the split of its covariant jets into radial and correction jets.
* `core_cosine_rate_ge`: the lower bound for the derivative of the core cosine.
-/

public section

noncomputable section

open Filter Metric Set
open scoped InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space

/-! ### Linearity -/

theorem kleinHess_add (S S' : Space →L[ℝ] Space) (y a a' p q : Space) :
    kleinHess (S + S') y (a + a') p q = kleinHess S y a p q + kleinHess S' y a' p q := by
  have h : (S + S') (kleinDual y p) = S (kleinDual y p) + S' (kleinDual y p) := rfl
  simp only [kleinHess, h, inner_add_left, kleinPair_add_left]
  ring

theorem kleinHess_smul (c : ℝ) (S : Space →L[ℝ] Space) (y a p q : Space) :
    kleinHess (c • S) y (c • a) p q = c * kleinHess S y a p q := by
  have h : (c • S) (kleinDual y p) = c • S (kleinDual y p) := rfl
  simp only [kleinHess, h, real_inner_smul_left, kleinPair_smul_left]
  ring

/-! ### The radial part -/

/-- The differential of the hyperbolic radius. -/
theorem hasFDerivAt_vanishCloseHyperbolic {y : Space} (hy₀ : y ≠ 0) (hy : ‖y‖ < 1) :
    HasFDerivAt (fun y : Space ↦ vanishCloseHyperbolic ‖y‖) (innerSL ℝ (pathCoreGradient y)) y := by
  let p : TorusPhase := 0
  obtain ⟨hd, he⟩ := hasFDerivAt_pathCoreCoordinate (z := (p, y)) hy₀ hy
  have h := hd.hasFDerivAt.comp y (hasFDerivAt_prodMk_right p y)
  refine HasFDerivAt.congr_fderiv h (ContinuousLinearMap.ext fun x ↦ ?_)
  change fderiv ℝ pathCoreCoordinate (p, y) (0, x) = ⟪pathCoreGradient y, x⟫_ℝ
  rw [he, pathCoreGradient, real_inner_smul_left]
  ring

theorem contDiffAt_vanishCloseHyperbolic {y : Space} (hy₀ : y ≠ 0) (hy : ‖y‖ < 1) :
    ContDiffAt ℝ 2 (fun y : Space ↦ vanishCloseHyperbolic ‖y‖) y := by
  let p : TorusPhase := 0
  have h : ContDiffAt ℝ 2 pathCoreCoordinate (p, y) := contDiffAt_pathCoreCoordinate hy₀ hy
  exact h.comp y (contDiffAt_const.prodMk contDiffAt_id)

/-- The radial graph in time and similarity variables. -/
@[expose] def slopeRadialGraph (g : ℝ → ℝ) (z : ST) : ℝ := g (vanishCloseHyperbolic ‖z.2‖)

section Radial

variable {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {y : Space} (hy₀ : y ≠ 0) (hy : ‖y‖ < 1)

include hg hy₀ hy

theorem contDiffAt_slopeRadialGraph : ContDiffAt ℝ 2 (slopeRadialGraph g) (0, y) :=
  hg.contDiffAt.comp ((0 : ℝ), y)
    ((contDiffAt_vanishCloseHyperbolic hy₀ hy).comp ((0 : ℝ), y) contDiffAt_snd)

omit hy₀ hy in
theorem slopeRadialGraph_first {z : ST} (hz₀ : z.2 ≠ 0) (hz : ‖z.2‖ < 1) :
    slopeGradient (slopeRadialGraph g) z =
        deriv g (vanishCloseHyperbolic ‖z.2‖) • pathCoreGradient z.2 ∧
      fderiv ℝ (slopeRadialGraph g) z (1, 0) = 0 := by
  have hgd : HasDerivAt g (deriv g (vanishCloseHyperbolic ‖z.2‖)) (vanishCloseHyperbolic ‖z.2‖) :=
    ((hg.differentiable (by simp)) _).hasDerivAt
  have h₁ := (hasFDerivAt_vanishCloseHyperbolic hz₀ hz).comp z
    (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
  have h : HasFDerivAt (slopeRadialGraph g) _ z := hgd.comp_hasFDerivAt z h₁
  constructor
  · refine ext_inner_right ℝ fun x ↦ ?_
    rw [inner_slopeGradient, h.fderiv, real_inner_smul_left]
    rfl
  · rw [h.fderiv]
    change deriv g _ * ⟪pathCoreGradient z.2, (0 : Space)⟫_ℝ = 0
    rw [inner_zero_right, mul_zero]

theorem slopeRadialGraph_second (t : ℝ) (x : Space) :
    fderiv ℝ (slopeGradient (slopeRadialGraph g)) (0, y) (t, x) =
      (deriv (deriv g) (vanishCloseHyperbolic ‖y‖) * ⟪pathCoreGradient y, x⟫_ℝ) •
          pathCoreGradient y +
        deriv g (vanishCloseHyperbolic ‖y‖) • fderiv ℝ pathCoreGradient y x := by
  have hd : HasDerivAt (deriv g) (deriv (deriv g) (vanishCloseHyperbolic ‖y‖))
      (vanishCloseHyperbolic ‖y‖) := by
    have h : ContDiff ℝ 1 (deriv g) := ((contDiff_succ_iff_deriv (n := 1)).mp hg).2.2
    exact ((h.differentiable (by simp)) _).hasDerivAt
  have h₁ := hd.comp_hasFDerivAt y (hasFDerivAt_vanishCloseHyperbolic hy₀ hy)
  have h₂ := (hasFDerivAt_pathCoreGradient hy₀ hy).1.hasFDerivAt
  have h₃ := (h₁.smul h₂).comp ((0 : ℝ), y) (hasFDerivAt_snd (𝕜 := ℝ) (p := ((0 : ℝ), y)))
  have heq : slopeGradient (slopeRadialGraph g) =ᶠ[𝓝 ((0 : ℝ), y)]
      (fun u : Space ↦ (deriv g ∘ fun y : Space ↦ vanishCloseHyperbolic ‖y‖) u •
        pathCoreGradient u) ∘ Prod.snd := by
    have hc : ContinuousAt (Prod.snd : ST → Space) (0, y) := continuous_snd.continuousAt
    filter_upwards [hc.eventually (isOpen_ne.mem_nhds hy₀),
      hc.norm.eventually (Iio_mem_nhds hy)] with z hz₀ hz
    exact (slopeRadialGraph_first hg hz₀ hz).1
  rw [(h₃.congr_of_eventuallyEq heq).fderiv]
  change deriv g (vanishCloseHyperbolic ‖y‖) • fderiv ℝ pathCoreGradient y x +
    (deriv (deriv g) (vanishCloseHyperbolic ‖y‖) * ⟪pathCoreGradient y, x⟫_ℝ) •
      pathCoreGradient y = _
  exact add_comm _ _

/-- The covariant Hessian of a radial function. -/
theorem kleinHess_slopeRadialGraph (p q : Space) :
    let e := pathCoreGradient y
    let ξ := vanishCloseHyperbolic ‖y‖
    kleinHess (slopeHessian (slopeRadialGraph g) (0, y)) y
        (slopeGradient (slopeRadialGraph g) (0, y)) p q =
      deriv (deriv g) ξ * (kleinPair y e p * kleinPair y e q) + deriv g ξ * ‖y‖⁻¹ *
        (kleinPair y p q - kleinPair y e p * kleinPair y e q) := by
  intro e ξ
  have h := kleinHess_pathCoreGradient hy₀ hy p q
  rw [kleinHess] at h ⊢
  change ⟪fderiv ℝ (slopeGradient (slopeRadialGraph g)) (0, y) (0, kleinDual y p),
    kleinDual y q⟫_ℝ - _ = _
  rw [slopeRadialGraph_second hg hy₀ hy, (slopeRadialGraph_first (z := ((0 : ℝ), y)) hg hy₀ hy).1,
    inner_add_left, real_inner_smul_left, real_inner_smul_left, inner_kleinDual_right,
    inner_kleinDual_right, kleinPair_smul_left, kleinPair_smul_left]
  change deriv (deriv g) ξ * kleinPair y e p * kleinPair y e q + deriv g ξ * _ -
    (1 - ‖y‖ ^ 2) * (⟪y, p⟫_ℝ * (deriv g ξ * kleinPair y e q) +
      ⟪y, q⟫_ℝ * (deriv g ξ * kleinPair y e p)) = _
  linear_combination deriv g ξ * h

end Radial

/-! ### The seed graph -/

/-- The interior graph of the seed along an orbit of the time angles, in the
similarity variable: the radial reference plus `t` times the correction. -/
@[expose] def slopeCoreGraph (g : ℝ → ℝ) (t : ℝ) (f : Slow → ℝ) (r θ : Angles) (z : ST) : ℝ :=
  slopeRadialGraph g z + t * slopeOrbit f r θ z

section Graph

variable {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {y : Space} (hy₀ : y ≠ 0) (hy : ‖y‖ < 1) (t : ℝ)
  {f : Slow → ℝ} {r θ : Angles} (hf : ContDiffAt ℝ 2 f (θ, similarityToHyperboloid y))

include hg hy₀ hy hf

theorem contDiffAt_slopeCoreGraph : ContDiffAt ℝ 2 (slopeCoreGraph g t f r θ) (0, y) :=
  (contDiffAt_slopeRadialGraph hg hy₀ hy).add (contDiffAt_const.mul (contDiffAt_slopeOrbit hy hf))

private theorem eventually_slopeCoreGraph_first : ∀ᶠ z : ST in 𝓝 (0, y),
    slopeGradient (slopeCoreGraph g t f r θ) z = slopeGradient (slopeRadialGraph g) z +
        t • slopeGradient (slopeOrbit f r θ) z ∧
      fderiv ℝ (slopeCoreGraph g t f r θ) z (1, 0) =
        t * fderiv ℝ (slopeOrbit f r θ) z (1, 0) := by
  have hc : ContinuousAt (Prod.snd : ST → Space) (0, y) := continuous_snd.continuousAt
  filter_upwards [(contDiffAt_slopeRadialGraph hg hy₀ hy).eventually (by simp),
    (contDiffAt_slopeOrbit (r := r) hy hf).eventually (by simp),
    hc.eventually (isOpen_ne.mem_nhds hy₀), hc.norm.eventually (Iio_mem_nhds hy)]
    with z h₁ h₂ hz₀ hz
  have h := (h₁.differentiableAt (by simp)).hasFDerivAt.add
    ((h₂.differentiableAt (by simp)).hasFDerivAt.const_mul t)
  have h' : fderiv ℝ (slopeCoreGraph g t f r θ) z =
      fderiv ℝ (slopeRadialGraph g) z + t • fderiv ℝ (slopeOrbit f r θ) z := h.fderiv
  constructor
  · refine ext_inner_right ℝ fun x ↦ ?_
    rw [inner_slopeGradient, h', inner_add_left, real_inner_smul_left, inner_slopeGradient,
      inner_slopeGradient]
    rfl
  · rw [h']
    change fderiv ℝ (slopeRadialGraph g) z (1, 0) + t * fderiv ℝ (slopeOrbit f r θ) z (1, 0) = _
    rw [(slopeRadialGraph_first hg hz₀ hz).2, zero_add]

/-- The jets of the graph split into the radial part and the correction. -/
theorem slopeCoreGraph_split :
    let G := slopeCoreGraph g t f r θ
    slopeGradient G (0, y) = deriv g (vanishCloseHyperbolic ‖y‖) • pathCoreGradient y +
        t • slopeGradient (slopeOrbit f r θ) (0, y) ∧
      slopeClock G (0, y) = 1 + t * fderiv ℝ (slopeOrbit f r θ) (0, y) (1, 0) ∧
      slopeMixed G (0, y) = t • slopeMixed (slopeOrbit f r θ) (0, y) ∧
      slopeHessian G (0, y) = slopeHessian (slopeRadialGraph g) (0, y) +
        t • slopeHessian (slopeOrbit f r θ) (0, y) := by
  intro G
  have hev := eventually_slopeCoreGraph_first hg hy₀ hy t (r := r) hf
  have h₀ := hev.self_of_nhds
  have hR := contDiffAt_slopeRadialGraph hg hy₀ hy
  have hO := contDiffAt_slopeOrbit (r := r) hy hf
  have h := (differentiableAt_slopeGradient hR).hasFDerivAt.add
    ((differentiableAt_slopeGradient hO).hasFDerivAt.const_smul t)
  have heq : slopeGradient G =ᶠ[𝓝 ((0 : ℝ), y)]
      slopeGradient (slopeRadialGraph g) + t • slopeGradient (slopeOrbit f r θ) :=
    hev.mono fun z hz ↦ hz.1
  have hd := (h.congr_of_eventuallyEq heq).fderiv
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h₀.1, (slopeRadialGraph_first (z := ((0 : ℝ), y)) hg hy₀ hy).1]
  · rw [slopeClock, h₀.2]
  · rw [slopeMixed, hd]
    change fderiv ℝ (slopeGradient (slopeRadialGraph g)) (0, y) (1, 0) +
      t • fderiv ℝ (slopeGradient (slopeOrbit f r θ)) (0, y) (1, 0) = _
    rw [slopeRadialGraph_second hg hy₀ hy, inner_zero_right, mul_zero, zero_smul, map_zero,
      smul_zero, add_zero, zero_add]
    rfl
  · rw [slopeHessian, hd]
    rfl

end Graph

variable {R : ℝ}

/-- **The slope of the core cosine** (after (7.24)). Along the controlled ray field over the
interior graph of the seed, the core cosine increases at rate at least `Γ / 8` where its absolute
value is at most `2 n₀`, under the displayed radial comparisons and perturbation budgets, for `Γ =
(coth ξ - v_b v_b' / (1 - v_b²)) / (1 - v_b²)`. The jets of the correction have size `σ` and the
time angles rotate at velocity `r`; the products `t σ` and `t σ |r|` are at most `e₀`. -/
theorem core_cosine_rate_ge (L : GraphJoinPlateauLimitSymbols R) {p : TorusPhase}
    (hp : p ∈ torusPhaseSet) {y : Space} (hyR : y ∈ closedBall (0 : Space) R) (hy₀ : y ≠ 0)
    (hy : ‖y‖ < 1) {ζ : Space} (hζ : ζ ≠ 0) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) {t σ e₀ : ℝ}
    {f : Slow → ℝ} {r θ : Angles} (hf : ContDiffAt ℝ 2 f (θ, similarityToHyperboloid y))
    (h₁ : ‖fderiv ℝ (seedBallChart f θ (similarityToHyperboloid y)) 0‖ ≤ σ)
    (h₂ : ‖fderiv ℝ (fderiv ℝ (seedBallChart f θ (similarityToHyperboloid y))) 0‖ ≤ σ)
    (hsymb : SlopeSymbols L p (slopeCoreGraph g t f r θ) y) (ht : 0 ≤ t) (htσ : t * σ ≤ e₀)
    (htr : t * (σ * ‖r‖) ≤ e₀) {δ v Λ n₀ X : ℝ} (hv : |v| ≤ Λ - 1)
    (hu₀ : 0 ≤ deriv g (vanishCloseHyperbolic ‖y‖)) :
    let ξ := vanishCloseHyperbolic ‖y‖
    let u := deriv g ξ
    let u' := deriv (deriv g) ξ
    let s := 1 - u ^ 2
    let Γ := (‖y‖⁻¹ - u * u' / s) / s
    0 < s → e₀ ≤ s / 16 → 0 ≤ u' → u' ≤ 2 * s → u * ‖y‖⁻¹ ≤ 1 → 0 ≤ Γ → u' / s ≤ 4 * Γ →
    1 / s ^ 2 ≤ X * Γ → Λ * e₀ * (3 * X + 1) ≤ 1 / 24000 → 4 * n₀ ≤ 1 → 20 * (Λ - 1) * n₀ ≤ 1 →
    |L.pathCosine pathCoreCoordinate (p, y, ζ)| ≤ 2 * n₀ →
      Γ / 8 ≤ fderiv ℝ (L.pathCosine pathCoreCoordinate) (p, y, ζ)
        (torusRayVelocity L.k L.mom L.Ω δ (p, y, ζ) v) := by
  intro ξ u u' s Γ hs hes hu' hu'' huc hΓ hdv hX hsmall hn₀ hwidth hn
  have hσ : 0 ≤ σ := (norm_nonneg _).trans h₁
  have he₀ : 0 ≤ e₀ := (mul_nonneg ht hσ).trans htσ
  have hΛ : 0 ≤ Λ := by linarith only [(abs_nonneg v).trans hv]
  have hu₁ : u ≤ 1 := by
    refine (sq_le_sq₀ hu₀ zero_le_one).mp ?_
    rw [one_pow]
    exact (sub_pos.mp hs).le
  have hc : 0 ≤ ‖y‖⁻¹ := inv_nonneg.mpr (norm_nonneg y)
  obtain ⟨j₁, j₂, j₃, j₄⟩ := slopeOrbit_jets (r := r) hy hf h₁ h₂
  obtain ⟨ga, gc, gm, gh⟩ := slopeCoreGraph_split hg hy₀ hy t (r := r) hf
  let G := slopeCoreGraph g t f r θ
  let e := pathCoreGradient y
  obtain ⟨ζ₀, hnorm, hcos, hrate, -⟩ := fderiv_pathCosine_core_eq L hp hyR hy₀ hy hζ
    (contDiffAt_slopeCoreGraph hg hy₀ hy t (r := r) hf) hsymb δ v
  have hdiff : slopeGradient G (0, y) - u • e = t • slopeGradient (slopeOrbit f r θ) (0, y) := by
    rw [show slopeGradient G (0, y) = _ from ga]
    exact add_sub_cancel_left _ _
  have hsq (P : Space) : 0 ≤ Real.sqrt (kleinPair y P P) := Real.sqrt_nonneg _
  have ha : kleinPair y (slopeGradient G (0, y) - u • e) (slopeGradient G (0, y) - u • e) ≤
      e₀ ^ 2 := by
    let P := slopeGradient (slopeOrbit f r θ) (0, y)
    have hP := j₂ P
    have hPn := kleinPair_self_nonneg hy P
    rw [abs_of_nonneg hPn] at hP
    have hq : Real.sqrt (kleinPair y P P) ≤ σ := by
      by_cases h0 : Real.sqrt (kleinPair y P P) = 0
      · rw [h0]
        exact hσ
      · refine le_of_mul_le_mul_right ?_ (lt_of_le_of_ne (hsq P) (Ne.symm h0))
        rw [Real.mul_self_sqrt hPn]
        exact hP
    have h₃ := pow_le_pow_left₀ (mul_nonneg ht (hsq P))
      ((mul_le_mul_of_nonneg_left hq ht).trans htσ) 2
    rw [mul_pow, Real.sq_sqrt hPn] at h₃
    rw [hdiff, kleinPair_smul_left, kleinPair_comm, kleinPair_smul_left]
    linarith only [h₃]
  have hH (P Q : Space) : |kleinHess (slopeHessian G (0, y)) y (slopeGradient G (0, y)) P Q -
      (u' * (kleinPair y e P * kleinPair y e Q) + u * ‖y‖⁻¹ *
        (kleinPair y P Q - kleinPair y e P * kleinPair y e Q))| ≤
        e₀ * (Real.sqrt (kleinPair y P P) * Real.sqrt (kleinPair y Q Q)) := by
    have hrad := kleinHess_slopeRadialGraph hg hy₀ hy P Q
    have e₁ : slopeGradient G (0, y) = slopeGradient (slopeRadialGraph g) (0, y) +
        t • slopeGradient (slopeOrbit f r θ) (0, y) := by
      rw [(slopeRadialGraph_first (z := ((0 : ℝ), y)) hg hy₀ hy).1]
      exact ga
    rw [show slopeHessian G (0, y) = _ from gh, e₁, kleinHess_add, kleinHess_smul,
      show kleinHess (slopeHessian (slopeRadialGraph g) (0, y)) y
        (slopeGradient (slopeRadialGraph g) (0, y)) P Q = _ from hrad]
    change |u' * _ + u * ‖y‖⁻¹ * _ + _ - _| ≤ _
    rw [add_sub_cancel_left, abs_mul, abs_of_nonneg ht]
    have h₃ := mul_le_mul_of_nonneg_left (j₄ P Q) ht
    have h₄ := mul_le_mul_of_nonneg_right htσ (mul_nonneg (hsq P) (hsq Q))
    linarith only [h₃, h₄]
  have hω (P : Space) : |kleinPair y (slopeMixed G (0, y)) P| ≤
      e₀ * Real.sqrt (kleinPair y P P) := by
    rw [show slopeMixed G (0, y) = _ from gm, kleinPair_smul_left, abs_mul, abs_of_nonneg ht]
    have h₃ := mul_le_mul_of_nonneg_left (j₃ P) ht
    have h₄ := mul_le_mul_of_nonneg_right htr (hsq P)
    linarith only [h₃, h₄]
  have hw : |slopeClock G (0, y) - 1| ≤ e₀ := by
    rw [show slopeClock G (0, y) = _ from gc, add_sub_cancel_left, abs_mul, abs_of_nonneg ht]
    exact (mul_le_mul_of_nonneg_left j₁ ht).trans htr
  obtain ⟨-, -, -, -, hcmp⟩ := core_frame_rate_sub_reference_le (T := fderiv ℝ pathCoreGradient y)
    (s := s) (v := v) (Λ := Λ) hy (kleinPair_pathCoreGradient hy₀ hy) ha hH
    (kleinHess_pathCoreGradient hy₀ hy) hω he₀ rfl hs (by rwa [abs_of_nonneg hu₀]) hes hw hu' hu''
    hc (by rwa [abs_of_nonneg (mul_nonneg hu₀ hc)]) hv hnorm
  rw [hcos] at hn
  rw [hrate]
  exact core_rate_ge hs (sub_le_self _ (sq_nonneg u)) hu₀ hu₁ hu' hu'' hΛ he₀ hdv hX hΓ hsmall hv
    hn hn₀ hwidth hcmp

end NLW
