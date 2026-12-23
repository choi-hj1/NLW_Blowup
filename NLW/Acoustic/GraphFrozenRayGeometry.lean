module

public import NLW.Acoustic.GraphFrozenRayBudgets
public import NLW.Acoustic.GraphTrialSeedFixedPoint
public import NLW.Scalar.LightArcTransfer
import NLW.Radial.Deficit
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! # Cotangent transport and core bounds for the frozen graph

The cotangent calculation uses the full base, including the lifted clock.
The core estimates read the translated correction in its native Cartesian chart.
-/

public section

open ContinuousLinearMap Filter MeasureTheory Set
open scoped Topology ContDiff InnerProductSpace

namespace NLW

section Cotangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
local notation "D" => StrongDual ℝ E

/-- Section 7.3: the cotangent change preserves both Hamilton equations, including a scalar fiber
dilation. Apply this on the clock-space base to include a time-dependent spatial chart. The Hessian
of the inverse chart is retained in the base derivative of the symbol. -/
theorem hasDerivAt_ray_chart_hamiltonian
    {Φ Ψ : E → E} {H : E × D → ℝ} {x : ℝ → E} {p : ℝ → D}
    {t scale : ℝ} {u : E} {p' : D}
    (hx : HasDerivAt x u t) (hp : HasDerivAt p p' t)
    (hΦ : DifferentiableAt ℝ Φ (x t)) (hΨ : ContDiffAt ℝ 2 Ψ (Φ (x t)))
    (hinv : ∀ w, fderiv ℝ Φ (x t) (fderiv ℝ Ψ (Φ (x t)) w) = w) :
    let y := Φ ∘ x
    let q := fun s ↦ (p s).comp (fderiv ℝ Ψ (y s))
    let pull := fun r : E × D ↦ (Φ r.1, r.2.comp (fderiv ℝ Ψ (Φ r.1)))
    DifferentiableAt ℝ H (y t, q t) →
    (∀ ζ : D, ζ u = fderiv ℝ (H ∘ pull) (x t, p t) (0, ζ)) →
    (∀ w, p' w = -fderiv ℝ (H ∘ pull) (x t, p t) (w, 0) + scale * p t w) →
    ∃ v d, HasDerivAt y v t ∧ HasDerivAt q d t ∧
      (∀ ζ : D, ζ v = fderiv ℝ H (y t, q t) (0, ζ)) ∧
      ∀ w, d w = -fderiv ℝ H (y t, q t) (w, 0) + scale * q t w := by
  intro y q pull hH hu hp'
  let A := fderiv ℝ Ψ (y t)
  let B := fderiv ℝ (fderiv ℝ Ψ) (y t)
  let v := fderiv ℝ Φ (x t) u
  have hv : HasDerivAt y v t := hΦ.hasFDerivAt.comp_hasDerivAt t hx
  have hA : HasFDerivAt (fderiv ℝ Ψ) B (y t) :=
    ((hΨ.fderiv_right_succ (n := 1)).differentiableAt (by decide)).hasFDerivAt
  have hq := hp.clm_comp (hA.comp_hasDerivAt t hv)
  let J := fderiv ℝ Φ (x t)
  have hJ := hΦ.hasFDerivAt.comp (x t, p t) (hasFDerivAt_fst (𝕜 := ℝ))
  have hP := hJ.prodMk ((hasFDerivAt_snd (𝕜 := ℝ) (p := (x t, p t))).clm_comp
    (hA.comp (x t, p t) hJ))
  have hD := (hH.hasFDerivAt.comp (x t, p t) hP).fderiv
  change fderiv ℝ (H ∘ pull) (x t, p t) = _ at hD
  have hf (ζ : D) : ζ v = fderiv ℝ H (y t, q t) (0, ζ) := by
    have h := hu (ζ.comp J)
    rw [hD] at h
    have he : (ζ.comp J).comp A = ζ := by
      ext w
      exact congrArg ζ (hinv w)
    simpa only [comp_apply, ContinuousLinearMap.prod_apply, coe_fst', coe_snd', map_zero,
      zero_add, add_apply, compL_apply, flip_apply, Function.comp_apply,
      show fderiv ℝ Ψ (Φ (x t)) = A from rfl, show fderiv ℝ Φ (x t) = J from rfl, he] using h
  refine ⟨v, _, hv, hq, hf, ?_⟩
  intro w
  have hb := hp' (A w)
  rw [hD] at hb
  have hsym : B w v = B v w := (hΨ.isSymmSndFDerivAt (by simp)).eq w v
  have hc := hf ((p t).comp (B w))
  change p t (B w v) = _ at hc
  change (p'.comp A + (p t).comp (B v)) w = _
  simp only [comp_apply, ContinuousLinearMap.prod_apply, coe_fst', coe_snd',
    add_apply, compL_apply, Function.comp_apply, map_zero, add_zero] at hb
  rw [show fderiv ℝ Φ (x t) (A w) = w from hinv w] at hb
  change p' (A w) = -fderiv ℝ H (y t, q t) (w, (p t).comp (B w)) + scale * p t (A w) at hb
  rw [show (w, (p t).comp (B w)) = (w, 0) + (0, (p t).comp (B w)) by simp,
    map_add, ← hc, hsym] at hb
  simp only [add_apply, comp_apply]
  change _ = _ + scale * p t (A w)
  linarith only [hb]

/-- The chart phase path is absolutely continuous on compact intervals on
which both coordinate maps are regular. No derivative of the control is used. -/
theorem absolutelyContinuousOnInterval_ray_chart {Φ Ψ : E → E} {x : ℝ → E}
    {p : ℝ → D} {a b : ℝ}
    (hac : AbsolutelyContinuousOnInterval (fun s ↦ (x s, p s)) a b)
    (hΦ : ∀ s ∈ uIcc a b, ContDiffAt ℝ 1 Φ (x s))
    (hΨ : ∀ s ∈ uIcc a b, ContDiffAt ℝ 2 Ψ (Φ (x s))) :
    AbsolutelyContinuousOnInterval
      (fun s ↦ (Φ (x s), (p s).comp (fderiv ℝ Ψ (Φ (x s))))) a b := by
  let path : ℝ → E × D := fun s ↦ (x s, p s)
  let G : E × D → E × D := fun r ↦ (Φ r.1, r.2.comp (fderiv ℝ Ψ (Φ r.1)))
  have hloc : LocallyLipschitzOn (path '' uIcc a b) G := by
    rintro _ ⟨s, hs, rfl⟩
    have h₁ := (hΦ s hs).comp (path s) (contDiffAt_fst (𝕜 := ℝ))
    have h₂ := ((hΨ s hs).fderiv_right_succ (n := 1)).comp (path s) h₁
    have hG : ContDiffAt ℝ 1 G (path s) := h₁.prodMk (contDiffAt_snd.clm_comp h₂)
    obtain ⟨L, U, hU, hL⟩ := hG.exists_lipschitzOnWith
    exact ⟨L, U, mem_nhdsWithin_of_mem_nhds hU, hL⟩
  obtain ⟨L, hL⟩ := hloc.exists_lipschitzOnWith_of_compact
    (isCompact_uIcc.image_of_continuousOn hac.continuousOn)
  exact hL.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hac

/-- The pointwise canonical transformation applies almost everywhere to
controlled rays. The Hamiltonian and dilation may be selected separately
at each time, so no time differentiability of the control is required. -/
theorem ae_ray_chart_hamiltonian {Φ Ψ : E → E} {H : ℝ → E × D → ℝ}
    {x : ℝ → E} {p : ℝ → D} {u : ℝ → E} {p' : ℝ → D} {scale : ℝ → ℝ}
    {a b : ℝ} (hac : AbsolutelyContinuousOnInterval (fun s ↦ (x s, p s)) a b)
    (hΦ : ∀ s ∈ uIcc a b, ContDiffAt ℝ 1 Φ (x s))
    (hΨ : ∀ s ∈ uIcc a b, ContDiffAt ℝ 2 Ψ (Φ (x s)))
    (hinv : ∀ s ∈ uIcc a b, ∀ w, fderiv ℝ Φ (x s) (fderiv ℝ Ψ (Φ (x s)) w) = w) :
    let y := Φ ∘ x
    let q := fun s ↦ (p s).comp (fderiv ℝ Ψ (y s))
    let pull := fun r : E × D ↦ (Φ r.1, r.2.comp (fderiv ℝ Ψ (Φ r.1)))
    (∀ᵐ s ∂volume.restrict (uIcc a b), HasDerivAt x (u s) s ∧ HasDerivAt p (p' s) s ∧
      DifferentiableAt ℝ (H s) (y s, q s) ∧
      (∀ ζ : D, ζ (u s) = fderiv ℝ (H s ∘ pull) (x s, p s) (0, ζ)) ∧
      (∀ w, p' s w = -fderiv ℝ (H s ∘ pull) (x s, p s) (w, 0) + scale s * p s w)) →
    AbsolutelyContinuousOnInterval (fun s ↦ (y s, q s)) a b ∧
      ∀ᵐ s ∂volume.restrict (uIcc a b), ∃ v d, HasDerivAt y v s ∧ HasDerivAt q d s ∧
        (∀ ζ : D, ζ v = fderiv ℝ (H s) (y s, q s) (0, ζ)) ∧
        ∀ w, d w = -fderiv ℝ (H s) (y s, q s) (w, 0) + scale s * q s w := by
  intro y q pull h
  refine ⟨absolutelyContinuousOnInterval_ray_chart hac hΦ hΨ, ?_⟩
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_uIcc, h] with s hs hd
  exact hasDerivAt_ray_chart_hamiltonian hd.1 hd.2.1
    ((hΦ s hs).differentiableAt (by decide)) (hΨ s hs) (hinv s hs) hd.2.2.1 hd.2.2.2.1 hd.2.2.2.2

/-- Section 7.3: the clock row of the cotangent pullback contributes the time derivative of the
spatial chart to its new drift. Here `A` and `c` are respectively its spatial and clock rows in the
spatial component. -/
theorem ray_clock_preserving_hamiltonian_pullback
    (J : (ℝ × E) →L[ℝ] (ℝ × E)) (A : E →L[ℝ] E) (c B : E)
    (hJ : ∀ s w, J (s, w) = (s, s • c + A w))
    (q : StrongDual ℝ (ℝ × E)) (k : StrongDual ℝ E → ℝ) (v : ℝ) :
    k ((q.comp J).comp (inr ℝ ℝ E)) - v * (q.comp J) (1, B) =
      k ((q.comp (inr ℝ ℝ E)).comp A) -
        v * (q (1, 0) + (q.comp (inr ℝ ℝ E)) (c + A B)) := by
  have hf : (q.comp J).comp (inr ℝ ℝ E) = (q.comp (inr ℝ ℝ E)).comp A := by
    ext w
    change q (J (0, w)) = q (0, A w)
    rw [hJ, zero_smul, zero_add]
  rw [hf]
  congr 1
  rw [comp_apply, hJ, one_smul]
  change _ * q (1, c + A B) = _ * (q (1, 0) + q (0, c + A B))
  rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]

end Cotangent

section Core

local notation "ST" => ℝ × Space
local notation "Angles" => ℝ × ℝ
local notation "Seed" => Angles × ℝ × Space

/-- Native core amplitude and first jets: the angular translation is taken
before testing the hyperbolic spatial norm and clock derivative. -/
@[expose] def frozenCoreSeedJets (α L K ε : ℝ) (Ω : Angles) (H d : ℝ → ℝ)
    (F : Seed → ℝ) (B : ℝ) : Prop :=
  ∀ θ : Angles, ∀ z : ST, K < radialKappa α L (seedHyperboloidRadius z.2) →
    let f := seedBallCorrection α L ε Ω (fun a ↦ a • (ε⁻¹ • Ω) + θ) H d F
    DifferentiableAt ℝ f z ∧ |f z| ≤ B ∧
    |fderiv ℝ f z (1, 0)| ≤ B ∧
    ‖hyperboloidDualVector z.2 (gradient (fun x ↦ f (z.1, x)) z.2)‖ ≤ B

/-- Seed inputs separated from ray estimates. The gap jet condition is in the
outer chart, whereas the core condition is on the dechirped Cartesian lift. -/
@[expose] def frozenSeedRayEstimates {ι : Type*} (α L K ε A c dist : ℝ)
    (Ω : Angles) (H d Gb : ℝ → ℝ) (P F : Seed → ℝ)
    (gapDistance : UnitSphere → ι → ℝ) (BG BP BF BC : ℝ) : Prop :=
  frozenOuterSeedAmplitude K d Gb P F BG BP BF ∧
    frozenOuterSeedGapJets α L K ε A c dist Ω H d Gb P F gapDistance ∧
    frozenCoreSeedJets α L K ε Ω H d F BC

/-- The strict core has the interior germ, independently of any matching
assumption at the seam. -/
theorem graphTrialFrozenBase_slice_eventuallyEq_interior
    {α L K ε : ℝ} (Ω θ : Angles) (H d Gb : ℝ → ℝ) (gb : Space → ℝ)
    (P F : Seed → ℝ) {z : ST} (hz : ‖z.2‖ < interiorSimilarityRadius α L K) :
    graphTrialBallSlowSlice (ε⁻¹ • Ω) θ (graphTrialFrozenBase α L K ε Ω H d Gb gb P F)
      =ᶠ[𝓝 z] interiorSimilarityGraph (seedBallGraph α ε gb
        (seedBallCorrection α L ε Ω (fun a ↦ a • (ε⁻¹ • Ω) + θ) H d F)) := by
  rw [graphTrialFrozenBase_slice]
  filter_upwards [continuousAt_snd.norm.eventually_lt_const hz] with w hw
  exact ite_eq_left hw.le

/-- (7.9): the clock on the interior chart is bounded by the integrated radial deficit plus the
damped correction. -/
theorem abs_frozen_interior_clock_le {α ε X B : ℝ} {gb : Space → ℝ}
    {g v : ℝ → ℝ} {f : ST → ℝ} {z : ST}
    (hα : 0 < α) (hz : ‖z.2‖ < 1)
    (hv : ContinuousOn v (Ici 0)) (hlower : ∀ t > 0, (1 - α) * radialReference t ≤ v t)
    (hupper : ∀ t > 0, v t ≤ 1) (hg : ∀ t ≥ 0, HasDerivAt g (v t) t)
    (h0 : g 0 = 0)
    (hread : gb (similarityToHyperboloid z.2) =
      g (Real.log ((1 + ‖z.2‖) / (1 - ‖z.2‖)) / 2))
    (hX : Real.log ((1 + ‖z.2‖) / (1 - ‖z.2‖)) / 2 ≤ X)
    (hf : |f (z.1, similarityToHyperboloid z.2)| ≤ B) :
    |interiorSimilarityGraph (seedBallGraph α ε gb f) z| ≤ α * X + 16 + 1 + |α * ε / 2| * B := by
  let r := ‖z.2‖
  let ξ := Real.log ((1 + r) / (1 - r)) / 2
  have hr : 0 ≤ r := norm_nonneg _
  have hm : 0 < 1 - r := sub_pos.mpr hz
  have hp : 0 < 1 + r := by positivity
  have hξ : 0 ≤ ξ := div_nonneg (Real.log_nonneg ((le_div_iff₀ hm).2 (by linarith only [hr]))) (by norm_num)
  have hvar := radial_primitive_variation_le hα (hξ.trans hX) hv hlower hupper hg
    (y := ξ) (z := 0) ⟨hξ, hX⟩ ⟨le_rfl, hξ.trans hX⟩
  rw [h0, sub_zero, sub_zero] at hvar
  have hlog : Real.log (1 - r ^ 2) / 2 = Real.log (1 + r) - ξ := by
    rw [show 1 - r ^ 2 = (1 + r) * (1 - r) by ring, Real.log_mul hp.ne' hm.ne']
    dsimp only [ξ]
    rw [Real.log_div hp.ne' hm.ne']
    ring
  have hlt : |Real.log (1 + r)| ≤ 1 := by
    rw [abs_of_nonneg (Real.log_nonneg (le_add_of_nonneg_right hr))]
    exact (Real.log_le_sub_one_of_pos hp).trans (by linarith only [hz])
  rw [interiorSimilarityGraph, seedBallGraph, hread, hlog]
  rw [show g ξ + α * ε / 2 * f (z.1, similarityToHyperboloid z.2) + (Real.log (1 + r) - ξ) =
    (g ξ - ξ + Real.log (1 + r)) + α * ε / 2 * f (z.1, similarityToHyperboloid z.2) by ring]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add hvar hlt))
    (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hf (abs_nonneg _)))

/-- The strict core condition in null coordinates implies a strict
similarity-radius inequality, including at the axis. -/
theorem norm_lt_interiorSimilarityRadius_of_core {α L K : ℝ} {y : Space}
    (hα : 0 < α) (hL : 0 < L) (hK : 0 < K)
    (hy : K < (nullPlaneCoords (α * L) 1 ‖y‖).2) :
    ‖y‖ < interiorSimilarityRadius α L K := by
  change K < (1 - ‖y‖) / (α * L * (1 + ‖y‖)) at hy
  have h := (lt_div_iff₀ (by positivity : 0 < α * L * (1 + ‖y‖))).1 hy
  unfold interiorSimilarityRadius
  apply (lt_div_iff₀ (by positivity : 0 < 1 + α * L * K)).2
  linarith only [show K * (α * L * (1 + ‖y‖)) = α * L * K + ‖y‖ * (α * L * K) by ring, h]

private theorem frozen_normal_components {phase : ST → ℝ} {p : ST} {n : StrongDual ℝ ST}
    (h : HasFDerivAt phase n p) :
    (lightCovectorComponents n).1 = deriv (fun u ↦ phase (u, p.2)) p.1 ∧
      (lightCovectorComponents n).2 = gradient (fun x ↦ phase (p.1, x)) p.2 := by
  have hline : HasDerivAt (fun u : ℝ ↦ (u, p.2)) ((1, 0) : ST) p.1 :=
    (hasDerivAt_id' p.1).prodMk (hasDerivAt_const p.1 p.2)
  constructor
  · change _ = deriv (phase ∘ fun u ↦ (u, p.2)) p.1
    rw [(h.comp_hasDerivAt p.1 hline).deriv, light_covector_apply_eq]
    simp only [mul_one, inner_zero_right, add_zero]
  · apply ext_inner_left ℝ
    intro v
    rw [real_inner_comm (lightCovectorComponents n).2 v, real_inner_comm (gradient _ _) v,
      inner_gradient_left]
    change ⟪(lightCovectorComponents n).2, v⟫_ℝ = fderiv ℝ (phase ∘ Prod.mk p.1) p.2 v
    rw [(h.comp p.2 (hasFDerivAt_prodMk_right p.1 p.2)).fderiv]
    change _ = n (0, v)
    rw [light_covector_apply_eq, mul_zero, zero_add]

/-- (7.8), second line: the extremal physical null derivative on the damped core. The radial
reference is used only through its radial projection and the scaled slope deficit; the perturbation
is measured before the singular conversion to physical derivative units. -/
theorem frozen_interior_null_derivative_le {α L K ε B v : ℝ}
    {gb : Space → ℝ} {f ψ phase : ST → ℝ} {z : ST}
    (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) (hLK : L * K ≤ 1)
    (hz : ‖z.2‖ < 1)
    (hcore : K < (nullPlaneCoords (α * L) 1 ‖z.2‖).2)
    (hgerm : ψ =ᶠ[𝓝 z] interiorSimilarityGraph (seedBallGraph α ε gb f))
    (hψ : DifferentiableAt ℝ ψ z)
    (hgb : DifferentiableAt ℝ gb (similarityToHyperboloid z.2))
    (hf : DifferentiableAt ℝ f (z.1, similarityToHyperboloid z.2))
    (hproj : ⟪gradient gb (similarityToHyperboloid z.2), similarityToHyperboloid z.2⟫_ℝ = v * ‖z.2‖)
    (hv : v ≤ 1)
    (hdef : (1 - v) * (1 + ‖z.2‖) * L / (1 - ‖z.2‖) ≤ 2 / K)
    (hjet : ‖hyperboloidDualVector (similarityToHyperboloid z.2)
      (gradient (fun x ↦ f (z.1, x)) (similarityToHyperboloid z.2))‖ ≤ B)
    (hslope : 1 / 2 ≤ phaseGraphSlope 1 ψ z)
    (htime : ‖gradient (fun y ↦ ψ (z.1, y)) z.2‖ ≤
      1 - ⟪gradient (fun y ↦ ψ (z.1, y)) z.2, z.2⟫_ℝ) :
    let P := physicalGraphMap ψ z
    let T := Real.exp (-(z.1 + ψ z))
    DifferentiableAt ℝ phase P → phase P = z.1 →
    (∀ᶠ q in 𝓝 P, phase q + ψ (phase q, (physicalToSimilarity q).2) =
      (physicalToSimilarity q).1) →
    let n := lightCovectorComponents (fderiv ℝ phase P)
    n.1 + ‖n.2‖ ≤ (4 * (3 + |ε / 2| * B)) / (T * L * K) := by
  intro P T ha ha₀ hinv n
  let r := ‖z.2‖
  let S := 1 - r ^ 2
  let x := similarityToHyperboloid z.2
  let g := seedBallGraph α ε gb f
  let w := phaseGraphSlope 1 ψ z
  let p := gradient (fun y ↦ ψ (z.1, y)) z.2
  have hr : 0 ≤ r := norm_nonneg _
  have hm : 0 < 1 - r := sub_pos.mpr hz
  have hplus : 0 < 1 + r := by positivity
  have hS : 0 < S := by dsimp only [S]; rw [show 1 - r ^ 2 = (1 - r) * (1 + r) by ring]; positivity
  have hw : 0 < w := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hslope
  have hT : 0 < T := Real.exp_pos _
  have hPT : -P.1 = T := neg_neg _
  have hsim : (physicalToSimilarity P).2 = z.2 := by
    change (physicalToSimilarity (similarityToPhysical (z.1 + ψ z, z.2))).2 = _
    rw [physicalToSimilarity_similarityToPhysical]
  have hg : DifferentiableAt ℝ g (z.1, x) :=
    (hgb.comp (z.1, x) (differentiableAt_snd (𝕜 := ℝ))).add
      ((differentiableAt_const (c := α * ε / 2)).mul hf)
  have hsproj : gradient (fun y ↦ interiorSimilarityGraph g (z.1, y)) z.2 = p := by
    unfold p gradient
    congr 1
    exact (hgerm.comp_tendsto (continuous_const.prodMk continuous_id).continuousAt).fderiv_eq.symm
  have hn := (interiorSimilarityGraph_numerator_radicand hz hg).1
  rw [hsproj] at hn
  change 1 - ⟪p, z.2⟫_ℝ = (1 - ⟪gradient (fun y ↦ g (z.1, y)) x, x⟫_ℝ) / S at hn
  let fc := gradient (fun y ↦ f (z.1, y)) x
  have hj : |⟪fc, x⟫_ℝ| ≤ B := by
    apply le_trans _ hjet
    apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).1
    rw [norm_hyperboloidDualVector_sq, sq_abs]
    exact le_add_of_nonneg_left (sq_nonneg _)
  have hgrad : ⟪gradient (fun y ↦ g (z.1, y)) x, x⟫_ℝ =
      v * r + (α * ε / 2) * ⟪fc, x⟫_ℝ := by
    have hd := hgb.hasFDerivAt.add (hasFDerivAt_const (α * ε / 2) x |>.mul
      (hf.hasFDerivAt.comp x (hasFDerivAt_prodMk_right z.1 x)))
    have hd' : HasFDerivAt (fun y ↦ g (z.1, y)) _ x := hd
    have hfc : HasFDerivAt (fun y ↦ f (z.1, y)) _ x :=
      hf.hasFDerivAt.comp x (hasFDerivAt_prodMk_right z.1 x)
    rw [inner_gradient_left, hd'.fderiv, show fc = _ from rfl, inner_gradient_left, hfc.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul, zero_apply, mul_zero, add_zero]
    rw [← inner_gradient_left, hproj]
  have hR : α * L * K ≤ S := by
    change K < (1 - r) / (α * L * (1 + r)) at hcore
    have h := (lt_div_iff₀ (by positivity : 0 < α * L * (1 + r))).1 hcore
    have h₁ : α * L * K ≤ α * L * K * (1 + r) := le_mul_of_one_le_right (by positivity) (by linarith only [hr])
    have h₂ : 1 - r ≤ S := by dsimp only [S]; nlinarith only [mul_nonneg hr hm.le]
    have h₃ : α * L * K * (1 + r) ≤ 1 - r := by
      linarith only [h, show K * (α * L * (1 + r)) = α * L * K * (1 + r) by ring]
    exact h₁.trans (h₃.trans h₂)
  have hdef' : (1 - v) * r * (L * K) ≤ S * 2 := by
    have h₁ := (div_le_div_iff₀ hm hK).1 hdef
    have h₂ : (1 - v) * r ≤ (1 - v) * (1 + r) := by gcongr; linarith only [hr]
    have h₃ := mul_le_mul_of_nonneg_right h₂ (mul_pos hL hK).le
    have h₄ : 1 - r ≤ S := by dsimp only [S]; nlinarith only [mul_nonneg hr hm.le]
    linarith only [h₁, h₃, h₄, show (1 - v) * (1 + r) * (L * K) =
      (1 - v) * (1 + r) * L * K by ring]
  have hbase : (1 - v * r) * (L * K) ≤ S * 3 := by
    have hk := mul_le_mul_of_nonneg_left hLK hm.le
    have h₄ : 1 - r ≤ S := by dsimp only [S]; nlinarith only [mul_nonneg hr hm.le]
    rw [show (1 - v * r) * (L * K) = (1 - r) * (L * K) + (1 - v) * r * (L * K) by ring]
    linarith only [hk, h₄, hdef']
  have he : -(α * ε / 2 * ⟪fc, x⟫_ℝ) * (L * K) ≤ S * (|ε / 2| * B) := by
    have h := mul_le_mul_of_nonneg_right
      ((neg_le_abs (α * ε / 2 * ⟪fc, x⟫_ℝ)).trans_eq (abs_mul _ _)) (mul_pos hL hK).le
    have hcoef : |α * ε / 2| = α * |ε / 2| := by rw [mul_div_assoc, abs_mul, abs_of_pos hα]
    rw [hcoef] at h
    have h₁ := mul_le_mul_of_nonneg_left hj (abs_nonneg (ε / 2))
    have h₂ := mul_le_mul_of_nonneg_left h₁ (mul_pos (mul_pos hα hL) hK).le
    have h₃ := mul_le_mul_of_nonneg_right hR (mul_nonneg (abs_nonneg (ε / 2)) ((abs_nonneg _).trans hj))
    apply h.trans
    linarith only [h₂, h₃, show α * |ε / 2| * |⟪fc, x⟫_ℝ| * (L * K) =
      α * L * K * (|ε / 2| * |⟪fc, x⟫_ℝ|) by ring]
  have hN : (1 - ⟪p, z.2⟫_ℝ) * (L * K) ≤ 3 + |ε / 2| * B := by
    rw [hn, hgrad, div_mul_eq_mul_div, div_le_iff₀ hS]
    rw [show (1 - (v * r + α * ε / 2 * ⟪fc, x⟫_ℝ)) * (L * K) =
      (1 - v * r) * (L * K) + -(α * ε / 2 * ⟪fc, x⟫_ℝ) * (L * K) by ring]
    linarith only [hbase, he]
  have hpoint : (phase P, (physicalToSimilarity P).2) = z := Prod.ext ha₀ hsim
  have hd := physical_graph_phase_partials (t := P.1) (x := P.2)
    (show P.1 < 0 by linarith only [hPT, hT]) ha (hpoint.symm ▸ hψ) (hpoint.symm ▸ hw.ne') hinv
  dsimp only at hd
  rw [ha₀, hsim, hPT] at hd
  have hn' := frozen_normal_components ha.hasFDerivAt
  change n.1 = _ ∧ n.2 = _ at hn'
  change ‖p‖ ≤ 1 - ⟪p, z.2⟫_ℝ at htime
  rw [hn'.1, hn'.2, hd.1, hd.2]
  change (1 - ⟪p, z.2⟫_ℝ) / (T * w) + ‖(-(T * w)⁻¹) • p‖ ≤ _
  rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.mpr (mul_pos hT hw))]
  have hb : 0 ≤ 3 + |ε / 2| * B := by have := (abs_nonneg _).trans hj; positivity
  calc
    _ ≤ 2 * (1 - ⟪p, z.2⟫_ℝ) / (T * w) := by
      rw [inv_mul_eq_div, ← add_div]
      apply div_le_div_of_nonneg_right _ (mul_pos hT hw).le
      linarith only [htime]
    _ ≤ (4 * (3 + |ε / 2| * B)) / (T * L * K) := by
      apply (div_le_div_iff₀ (mul_pos hT hw) (mul_pos (mul_pos hT hL) hK)).2
      have h₁ := mul_le_mul_of_nonneg_left hN (show 0 ≤ 2 * T by positivity)
      have h₂ := mul_le_mul_of_nonneg_left hslope (show 0 ≤ 4 * (3 + |ε / 2| * B) * T by positivity)
      linarith only [h₁, h₂, show 2 * (1 - ⟪p, z.2⟫_ℝ) * (T * L * K) =
        2 * T * ((1 - ⟪p, z.2⟫_ℝ) * (L * K)) by ring,
        show 4 * (3 + |ε / 2| * B) * (T * w) = 4 * (3 + |ε / 2| * B) * T * w by ring]

section SeedReadback

open scoped ENNReal

variable {S I : Type*} [Fintype S] {X E : S → Type*} [∀ j, MeasurableSpace (X j)]
  [∀ j, NormedAddCommGroup (E j)] [∀ j, InnerProductSpace ℝ (E j)]
  {μ : (j : S) → Measure (X j)} {ν : I → (j : S) → Measure (X j)}

/-- Core seed readback on a joined high ball (in particular on the ball of
`exists_seedJoined_fixedPoint_of_chirp_slack`). The localized Sobolev input
is on the *native* ball representative, with no chirp in its angle or its
spatial gradient. The time row pays explicitly for the lifted clock rate. -/
theorem frozenCoreSeedJets_of_joinedBall {L₁ L₂ α L K ε splice C radius : ℝ}
    {Ω : Angles} {H d : ℝ → ℝ} (hα : 0 < α) (hL : 0 < L)
    (hHd : Continuous d) (hsplice : splice ≤ K)
    (hd : ∀ κ > K, d κ ≠ 0)
    {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {J : Type*} {forget : SeedJoinedSlots E μ →L[ℝ] B} {dirichlet : Submodule ℝ B}
    {tests : J → SeedJoinedSlots E μ →L[ℝ] ℝ}
    {weight : (i : I) → (j : S) → Lp (E j) 2 (μ j) →L[ℝ] Lp (E j) 2 (ν i j)}
    {u : SeedJoinedSlots E μ} (hu : u ∈ seedJoinedTrialBall forget dirichlet tests weight radius)
    (center : Space → I)
    (ball : (AddCircle L₁ × AddCircle L₂) × Space → ℝ)
    (shell : (AddCircle L₁ × AddCircle L₂) × ℝ × Space → ℝ)
    (hC : 0 ≤ C)
    (hread : ∀ q : Angles × Space, K < radialKappa α L (seedHyperboloidRadius q.2) →
      let U := graphTrialSeedLift ball
      let N := C * seedJoinedCenterNorm weight (center q.2) u
      DifferentiableAt ℝ U q ∧ |U q| ≤ N ∧
      ‖fderiv ℝ (fun θ ↦ U (θ, q.2)) q.1‖ ≤ N ∧
      ‖hyperboloidDualVector q.2 (gradient (fun x ↦ U (q.1, x)) q.2)‖ ≤ N) :
    frozenCoreSeedJets α L K ε Ω H d
      (graphTrialSeedLift (graphTrialSeedPolar α L splice ε Ω H d ball shell))
      ((C * radius) * max 1 ‖ε⁻¹ • Ω‖) := by
  intro θ z hz f
  let rate : Angles := ε⁻¹ • Ω
  let Θ : ℝ → Angles := fun a ↦ a • rate + θ
  let U := graphTrialSeedLift ball
  let q : Angles × Space := (Θ z.1, z.2)
  have he := seedBallCorrection_graphTrialSeedPolar_eventuallyEq (ε := ε) Ω Θ H d ball shell
    hα hL z hHd (hsplice.trans_lt hz) (hd _ hz)
  change f =ᶠ[𝓝 z] fun p ↦ U (Θ p.1, p.2) at he
  obtain ⟨hU, ha, ht, hs⟩ := hread q hz
  have hn : C * seedJoinedCenterNorm weight (center q.2) u ≤ C * radius :=
    mul_le_mul_of_nonneg_left (hu.2.2 _) hC
  have hN : 0 ≤ C * radius := (abs_nonneg _).trans (ha.trans hn)
  have hb : C * radius ≤ C * radius * max 1 ‖rate‖ := le_mul_of_one_le_right hN (le_max_left _ _)
  have hΘ : HasDerivAt Θ rate z.1 := by
    simpa only [one_smul] using ((hasDerivAt_id' z.1).smul_const rate).add_const θ
  have hmap : DifferentiableAt ℝ (fun p : ST ↦ (Θ p.1, p.2)) z :=
    (hΘ.differentiableAt.comp z differentiableAt_fst).prodMk differentiableAt_snd
  have hU' : DifferentiableAt ℝ (fun p : ST ↦ U (Θ p.1, p.2)) z :=
    DifferentiableAt.comp (g := U) z hU hmap
  refine ⟨(hU'.hasFDerivAt.congr_of_eventuallyEq he).differentiableAt, ?_, ?_, ?_⟩
  · rw [he.eq_of_nhds]
    exact ha.trans (hn.trans hb)
  · rw [he.fderiv_eq]
    have hline : HasDerivAt (fun a : ℝ ↦ (a, z.2)) ((1, 0) : ST) z.1 :=
      (hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2)
    have hpart := hU'.hasFDerivAt.comp_hasDerivAt z.1 hline
    have hangle := hU.hasFDerivAt.comp q.1
      ((hasFDerivAt_id q.1).prodMk (hasFDerivAt_const z.2 q.1))
    have hangle' : HasFDerivAt (fun a ↦ U (a, q.2))
        (fderiv ℝ (fun a ↦ U (a, q.2)) q.1) (Θ z.1) := hangle.differentiableAt.hasFDerivAt
    have htime := hangle'.comp_hasDerivAt z.1 hΘ
    have h := hpart.unique (show HasDerivAt (fun a ↦ U (Θ a, z.2)) _ z.1 from htime)
    change fderiv ℝ (fun p : ST ↦ U (Θ p.1, p.2)) z (1, 0) = _ at h
    rw [h, ← Real.norm_eq_abs]
    refine ((fderiv ℝ (fun θ ↦ U (θ, q.2)) q.1).le_opNorm rate).trans ?_
    exact (mul_le_mul_of_nonneg_right (ht.trans hn) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hN)
  · have he' := he.comp_tendsto
        (continuous_const.prodMk continuous_id : Continuous (fun x : Space ↦ (z.1, x))).continuousAt
    have hG : gradient (fun x ↦ f (z.1, x)) z.2 = gradient (fun x ↦ U (q.1, x)) q.2 := by
      unfold gradient
      congr 1
      exact he'.fderiv_eq
    rw [hG]
    exact hs.trans (hn.trans hb)

end SeedReadback

private theorem frozen_core_radial_coordinates {α L : ℝ} {y : Space} (hy : ‖y‖ < 1) :
    let ξ := seedHyperboloidRadius (similarityToHyperboloid y)
    ξ = Real.log ((1 + ‖y‖) / (1 - ‖y‖)) / 2 ∧
      radialKappa α L ξ = (nullPlaneCoords (α * L) 1 ‖y‖).2 := by
  let r := ‖y‖
  let s := Real.sqrt (1 - r ^ 2)
  have hp : 0 < 1 + r := by dsimp [r]; positivity
  have hm : 0 < 1 - r := sub_pos.mpr hy
  have ht : 0 < 1 - r ^ 2 := by
    rw [show 1 - r ^ 2 = (1 + r) * (1 - r) by ring]
    exact mul_pos hp hm
  have hs : 0 < s := Real.sqrt_pos.2 ht
  have hs₂ : s ^ 2 = 1 - r ^ 2 := Real.sq_sqrt ht.le
  have hx : ‖similarityToHyperboloid y‖ = r / s := by
    rw [similarityToHyperboloid, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hs)]
    exact (div_eq_inv_mul r s).symm
  have hroot : Real.sqrt (1 + (r / s) ^ 2) = s⁻¹ := by
    rw [show 1 + (r / s) ^ 2 = (s⁻¹) ^ 2 by
      field_simp [hs.ne']
      linarith only [hs₂], Real.sqrt_sq_eq_abs, abs_of_pos (inv_pos.2 hs)]
  have hξ : seedHyperboloidRadius (similarityToHyperboloid y) = Real.log ((1 + r) / s) := by
    rw [seedHyperboloidRadius, hx, hroot, add_div, one_div, add_comm]
  have hlogs : Real.log s + Real.log s = Real.log (1 + r) + Real.log (1 - r) := by
    rw [← Real.log_mul hs.ne' hs.ne', ← Real.log_mul hp.ne' hm.ne', ← pow_two, hs₂]
    congr 1
    ring
  have htwo : -2 * Real.log ((1 + r) / s) = Real.log ((1 - r) / (1 + r)) := by
    rw [Real.log_div hp.ne' hs.ne', Real.log_div hm.ne' hp.ne']
    linarith only [hlogs]
  dsimp only
  rw [hξ]
  refine ⟨?_, ?_⟩
  · rw [Real.log_div hp.ne' hs.ne', Real.log_div hp.ne' hm.ne']
    linarith only [hlogs]
  · rw [radialKappa, htwo, Real.exp_log (div_pos hm hp)]
    change ((1 - r) / (1 + r)) / (α * L) = (1 - r) / (α * L * (1 + r))
    rw [div_div, mul_comm (1 + r)]

/-- Radial projection of the reference gradient in hyperboloid coordinates,
 valid also at the axis because differentiation is along the dilation line. -/
theorem frozen_core_radial_gradient_pairing {gb : Space → ℝ} {g : ℝ → ℝ}
    {y : Space} {v : ℝ} (hy : ‖y‖ < 1)
    (hgb : DifferentiableAt ℝ gb (similarityToHyperboloid y))
    (hread : gb =ᶠ[𝓝 (similarityToHyperboloid y)] g ∘ seedHyperboloidRadius)
    (hg : HasDerivAt g v (seedHyperboloidRadius (similarityToHyperboloid y))) :
    ⟪gradient gb (similarityToHyperboloid y), similarityToHyperboloid y⟫_ℝ = v * ‖y‖ := by
  let x := similarityToHyperboloid y
  let line : ℝ → Space := fun t ↦ t • x
  have hline : HasDerivAt line x 1 := by
    simpa only [one_smul] using (hasDerivAt_id' (1 : ℝ)).smul_const x
  have h₁ : line 1 = x := one_smul _ _
  have hn : HasDerivAt (fun t ↦ ‖line t‖) ‖x‖ 1 := by
    have hh : HasDerivAt (fun t : ℝ ↦ t * ‖x‖) ‖x‖ 1 := by
      simpa only [one_mul] using (hasDerivAt_id' (1 : ℝ)).mul_const ‖x‖
    refine hh.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1)] with t ht
    exact (by rw [show line t = t • x from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos ht])
  have hxnorm : ‖line 1‖ = ‖x‖ := congrArg norm h₁
  have hrad : HasDerivAt (seedHyperboloidRadius ∘ line)
      ((Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ * ‖x‖) 1 := by
    have hh : HasDerivAt Real.arsinh (Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ ‖line 1‖ := by
      rw [hxnorm]; exact Real.hasDerivAt_arsinh _
    have hh' : HasDerivAt (Real.arsinh ∘ fun t ↦ ‖line t‖)
        ((Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ * ‖x‖) 1 := hh.comp 1 hn
    exact hh'
  have hgb' : DifferentiableAt ℝ gb (line 1) := by rw [h₁]; exact hgb
  have hleft := hgb'.hasFDerivAt.comp_hasDerivAt (1 : ℝ) hline
  have hg' : HasDerivAt g v (seedHyperboloidRadius (line 1)) := by rw [h₁]; exact hg
  have hright := hg'.comp 1 hrad
  have hnear : Tendsto line (𝓝 1) (𝓝 x) := by
    rw [← h₁]; exact hline.continuousAt
  have hright' : HasDerivAt (gb ∘ line) _ 1 :=
    hright.congr_of_eventuallyEq (hread.comp_tendsto hnear)
  have hh := hleft.unique hright'
  rw [h₁] at hh
  rw [inner_gradient_left]
  change fderiv ℝ gb x x = _
  change fderiv ℝ gb x x = v * ((Real.sqrt (1 + ‖x‖ ^ 2))⁻¹ * ‖x‖) at hh
  rw [hh]
  have hs : 0 < 1 - ‖y‖ ^ 2 := sub_pos.mpr (by
    simpa only [one_pow] using (sq_lt_sq₀ (norm_nonneg _) zero_le_one).2 hy)
  let d := Real.sqrt (1 - ‖y‖ ^ 2)
  have hd : 0 < d := Real.sqrt_pos.2 hs
  have hd₂ : d ^ 2 = 1 - ‖y‖ ^ 2 := Real.sq_sqrt hs.le
  have hnx : ‖x‖ = d⁻¹ * ‖y‖ := by
    change ‖d⁻¹ • y‖ = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hd)]
  have hd' : Real.sqrt (1 + ‖x‖ ^ 2) = d⁻¹ := by
    rw [hnx, show 1 + (d⁻¹ * ‖y‖) ^ 2 = (d⁻¹) ^ 2 by
      field_simp [hd.ne']; linarith only [hd₂], Real.sqrt_sq_eq_abs, abs_of_pos (inv_pos.2 hd)]
  rw [hd', inv_inv, hnx, ← mul_assoc d, mul_inv_cancel₀ hd.ne', one_mul]

/-- The core null derivative's deficit input follows from monotonicity of
 the scaled radial deficit and its value at an outer reference radius. -/
theorem frozen_core_radial_deficit_le {α L K X : ℝ} {y : Space} {v : ℝ → ℝ}
    (hy : ‖y‖ < 1)
    (hmono : MonotoneOn (fun t ↦ (1 - v t) * Real.exp (2 * t) * L) (Icc 0 X))
    (hX : (1 - v X) * Real.exp (2 * X) * L ≤ 2 / K)
    (hcut : seedHyperboloidRadius (similarityToHyperboloid y) ≤ X) :
    let ξ := seedHyperboloidRadius (similarityToHyperboloid y)
    (1 - v ξ) * (1 + ‖y‖) * L / (1 - ‖y‖) ≤ 2 / K := by
  intro ξ
  have hξ : ξ = Real.log ((1 + ‖y‖) / (1 - ‖y‖)) / 2 :=
    (frozen_core_radial_coordinates (α := α) (L := L) hy).1
  have hp : 0 < 1 + ‖y‖ := by positivity
  have hm : 0 < 1 - ‖y‖ := sub_pos.mpr hy
  have hξ₀ : 0 ≤ ξ := by
    rw [hξ]
    apply div_nonneg (Real.log_nonneg ((le_div_iff₀ hm).2 _)) (by norm_num)
    linarith only [norm_nonneg y]
  have he : Real.exp (2 * ξ) = (1 + ‖y‖) / (1 - ‖y‖) := by
    rw [hξ, show 2 * (Real.log ((1 + ‖y‖) / (1 - ‖y‖)) / 2) =
      Real.log ((1 + ‖y‖) / (1 - ‖y‖)) by ring, Real.exp_log (div_pos hp hm)]
  have h := (hmono ⟨hξ₀, hcut⟩ ⟨hξ₀.trans hcut, le_rfl⟩ hcut).trans hX
  change (1 - v ξ) * Real.exp (2 * ξ) * L ≤ 2 / K at h
  rw [he] at h
  rwa [show (1 - v ξ) * ((1 + ‖y‖) / (1 - ‖y‖)) * L =
    (1 - v ξ) * (1 + ‖y‖) * L / (1 - ‖y‖) by ring] at h

/-- Core clock of the actual frozen base, with no gluing assumption inside
 the strict core. -/
theorem abs_graphTrialFrozenBase_core_clock_le
    {α L K ε X B : ℝ} {Ω θ : Angles} {H d Gb : ℝ → ℝ} {gb : Space → ℝ}
    {P F : Seed → ℝ} {z : ST} {g v : ℝ → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hK : 0 < K)
    (hz : K < (nullPlaneCoords (α * L) 1 ‖z.2‖).2)
    (hseed : frozenCoreSeedJets α L K ε Ω H d F B)
    (hv : ContinuousOn v (Ici 0)) (hlower : ∀ t > 0, (1 - α) * radialReference t ≤ v t)
    (hupper : ∀ t > 0, v t ≤ 1) (hg : ∀ t ≥ 0, HasDerivAt g (v t) t) (h0 : g 0 = 0)
    (hread : gb (similarityToHyperboloid z.2) = g (seedHyperboloidRadius (similarityToHyperboloid z.2)))
    (hX : seedHyperboloidRadius (similarityToHyperboloid z.2) ≤ X) :
    |graphTrialBallSlowSlice (ε⁻¹ • Ω) θ (graphTrialFrozenBase α L K ε Ω H d Gb gb P F) z| ≤
      α * X + 16 + 1 + |α * ε / 2| * B := by
  have hi := norm_lt_interiorSimilarityRadius_of_core hα hL hK hz
  have hr : ‖z.2‖ < 1 := hi.trans (by
    unfold interiorSimilarityRadius
    exact (div_lt_one (by positivity)).2 (by linarith only [mul_pos (mul_pos hα hL) hK]))
  obtain ⟨hξ, hκ⟩ := frozen_core_radial_coordinates (α := α) (L := L) hr
  rw [hξ] at hread hX
  rw [(graphTrialFrozenBase_slice_eventuallyEq_interior Ω θ H d Gb gb P F hi).eq_of_nhds]
  exact abs_frozen_interior_clock_le hα hr hv hlower hupper hg h0 hread hX
    (hseed θ (z.1, similarityToHyperboloid z.2) (hκ.symm ▸ hz)).2.1

/-- Uniform clock bound on the entire frozen ray ball. The overlap germ
 supplies the outer chart at equality `κ = K`, so the clock proof does not
 require a closed-core estimate for the fixed-point readback. -/
theorem abs_graphTrialFrozenBase_clock_le
    {α L K ε X BG BP BF BC : ℝ} {Ω θ : Angles} {H d Gb : ℝ → ℝ} {gb : Space → ℝ}
    {P F : Seed → ℝ} {z : ST} {g v : ℝ → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) (hscale : α * L * K ≤ 1 / 2)
    (hGb : ∀ κ ∈ Ioo (K / 2) (2 * K), ∀ ang : UnitSphere,
      gb (Real.sinh (radialXi α L κ) • (ang : Space)) = radialXi α L κ + α * Gb κ)
    (hz : -(1 / 8 : ℝ) ≤ (nullPlaneCoords (α * L) 1 ‖z.2‖).2) (hx : ‖z.2‖ ≤ 2)
    (ho : frozenOuterSeedAmplitude K d Gb P F BG BP BF)
    (hi : frozenCoreSeedJets α L K ε Ω H d F BC)
    (hv : ContinuousOn v (Ici 0)) (hlower : ∀ t > 0, (1 - α) * radialReference t ≤ v t)
    (hupper : ∀ t > 0, v t ≤ 1) (hg : ∀ t ≥ 0, HasDerivAt g (v t) t) (h0 : g 0 = 0)
    (hcore : K < (nullPlaneCoords (α * L) 1 ‖z.2‖).2 →
      let ξ := seedHyperboloidRadius (similarityToHyperboloid z.2)
      gb (similarityToHyperboloid z.2) = g ξ ∧ ξ ≤ X) :
    |graphTrialBallSlowSlice (ε⁻¹ • Ω) θ (graphTrialFrozenBase α L K ε Ω H d Gb gb P F) z| ≤
      max (|α| * (BG + BP + |ε / 2| * BF) + 2) (α * X + 16 + 1 + |α * ε / 2| * BC) := by
  let κ := (nullPlaneCoords (α * L) 1 ‖z.2‖).2
  rcases lt_or_ge K κ with hc | hoK
  · exact (abs_graphTrialFrozenBase_core_clock_le (Ω := Ω) (θ := θ) (Gb := Gb) (P := P)
      hα hL hK hc hi hv hlower hupper hg h0 (hcore hc).1 (hcore hc).2).trans (le_max_right _ _)
  · have he : graphTrialBallSlowSlice (ε⁻¹ • Ω) θ
        (graphTrialFrozenBase α L K ε Ω H d Gb gb P F) z =
        outerSimilarityGraph α L (graphTrialFrozenOuterProfile K ε Ω θ H d Gb P F) z := by
      rcases hoK.lt_or_eq with hlt | hEq
      · have hr : interiorSimilarityRadius α L K < ‖z.2‖ := by
          change (1 - ‖z.2‖) / (α * L * (1 + ‖z.2‖)) < K at hlt
          have h := (div_lt_iff₀ (by positivity : 0 < α * L * (1 + ‖z.2‖))).1 hlt
          unfold interiorSimilarityRadius
          apply (div_lt_iff₀ (by positivity : 0 < 1 + α * L * K)).2
          linarith only [h, show K * (α * L * (1 + ‖z.2‖)) = α * L * K + ‖z.2‖ * (α * L * K) by ring]
        rw [graphTrialFrozenBase_slice]
        exact (seed_similarity_graph_eventuallyEq_outer (a := z.1) hr).eq_of_nhds
      · have hm : κ ∈ Ioo (K / 2) (2 * K) := by rw [hEq]; exact ⟨by linarith, by linarith⟩
        exact (graphTrialFrozenBase_slice_eventuallyEq_outer_on_overlap (a := z.1) (ε := ε)
          hα hL hK hscale Ω θ H d Gb gb P F hGb hm).eq_of_nhds
    rw [he]
    exact (abs_outer_frozen_clock_le ho ⟨hz, hoK⟩ hx).trans (le_max_left _ _)

/-- The core null derivative estimate specialized to the actual frozen graph. -/
theorem graphTrialFrozenBase_core_null_derivative_le
    {α L K ε B v : ℝ} {Ω θ : Angles} {H d Gb : ℝ → ℝ} {gb : Space → ℝ}
    {P F : Seed → ℝ} {z : ST} {phase : ST → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hK : 0 < K) (hLK : L * K ≤ 1)
    (hz : K < (nullPlaneCoords (α * L) 1 ‖z.2‖).2)
    (hseed : frozenCoreSeedJets α L K ε Ω H d F B)
    (hgb : DifferentiableAt ℝ gb (similarityToHyperboloid z.2))
    (hproj : ⟪gradient gb (similarityToHyperboloid z.2), similarityToHyperboloid z.2⟫_ℝ = v * ‖z.2‖)
    (hv : v ≤ 1) (hdef : (1 - v) * (1 + ‖z.2‖) * L / (1 - ‖z.2‖) ≤ 2 / K) :
    let ψ := graphTrialBallSlowSlice (ε⁻¹ • Ω) θ (graphTrialFrozenBase α L K ε Ω H d Gb gb P F)
    let Q := physicalGraphMap ψ z
    let T := Real.exp (-(z.1 + ψ z))
    DifferentiableAt ℝ ψ z →
    1 / 2 ≤ phaseGraphSlope 1 ψ z →
    ‖gradient (fun y ↦ ψ (z.1, y)) z.2‖ ≤
      1 - ⟪gradient (fun y ↦ ψ (z.1, y)) z.2, z.2⟫_ℝ →
    DifferentiableAt ℝ phase Q → phase Q = z.1 →
    (∀ᶠ q in 𝓝 Q, phase q + ψ (phase q, (physicalToSimilarity q).2) =
      (physicalToSimilarity q).1) →
    let n := lightCovectorComponents (fderiv ℝ phase Q)
    n.1 + ‖n.2‖ ≤ (4 * (3 + |ε / 2| * B)) / (T * L * K) := by
  intro ψ Q T hψ hslope htime ha ha₀ hinv
  have hi := norm_lt_interiorSimilarityRadius_of_core hα hL hK hz
  have hr : ‖z.2‖ < 1 := hi.trans (by
    unfold interiorSimilarityRadius
    exact (div_lt_one (by positivity)).2 (by linarith only [mul_pos (mul_pos hα hL) hK]))
  obtain ⟨_, hκ⟩ := frozen_core_radial_coordinates (α := α) (L := L) hr
  obtain ⟨hf, _, _, hjet⟩ := hseed θ (z.1, similarityToHyperboloid z.2) (hκ.symm ▸ hz)
  exact frozen_interior_null_derivative_le hα hL hK hLK hr hz
    (graphTrialFrozenBase_slice_eventuallyEq_interior Ω θ H d Gb gb P F hi)
    hψ hgb hf hproj hv hdef hjet hslope htime ha ha₀ hinv

end Core
end NLW
