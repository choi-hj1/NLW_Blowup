module

public import NLW.Acoustic.PhysicalGraphTail
public import NLW.Acoustic.Trial
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Physical derivatives and the Lorentzian norm of an inverse phase graph -/

public section

open Filter Set
open scoped ContDiff RealInnerProductSpace Topology

namespace NLW

variable {E : Type*} [NormedAddCommGroup E]

/-- The physical tail is open, so its graph identity holds on a neighborhood of each point. -/
theorem isOpen_physicalGraphTail (s₀ R : ℝ) :
    IsOpen (physicalGraphTail s₀ R : Set (ℝ × E)) := by
  change IsOpen ({p : ℝ × E | -Real.exp (-s₀) < p.1} ∩ ({p | p.1 < 0} ∩
    {p | ‖p.2‖ < -p.1 * R}))
  have ht : Continuous (fun p : ℝ × E => p.1) := continuous_fst
  exact (isOpen_lt continuous_const ht).inter ((isOpen_lt ht continuous_const).inter
    (isOpen_lt continuous_snd.norm (ht.neg.mul continuous_const)))

variable [NormedSpace ℝ E]

private theorem physicalToSimilarity_derivatives {p : ℝ × E} (ht : p.1 < 0) (v : ℝ × E) :
    DifferentiableAt ℝ physicalToSimilarity p ∧ fderiv ℝ physicalToSimilarity p v =
      (v.1 / (-p.1), (-p.1)⁻¹ • (v.2 + v.1 • (physicalToSimilarity p).2)) := by
  have hT : -p.1 ≠ 0 := (neg_pos.mpr ht).ne'
  have hneg := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).neg
  have hs := ((Real.hasDerivAt_log hT).comp_hasFDerivAt p hneg).neg
  have hscale := (hasDerivAt_inv hT).comp_hasFDerivAt p hneg
  have hcoord := hs.prodMk (hscale.smul (hasFDerivAt_snd (𝕜 := ℝ) (p := p)))
  change HasFDerivAt physicalToSimilarity _ p at hcoord
  refine ⟨hcoord.differentiableAt, ?_⟩
  rw [hcoord.fderiv]
  change (-((-p.1)⁻¹ * -v.1),
    (-p.1)⁻¹ • v.2 + (-((-p.1) ^ 2)⁻¹ * -v.1) • p.2) = _
  apply Prod.ext
  · change -((-p.1)⁻¹ * -v.1) = v.1 / (-p.1)
    ring
  · change (-p.1)⁻¹ • v.2 + (-((-p.1) ^ 2)⁻¹ * -v.1) • p.2 =
      (-p.1)⁻¹ • (v.2 + v.1 • ((-p.1)⁻¹ • p.2))
    rw [smul_add, smul_smul, smul_smul]
    congr 2
    field_simp [ne_of_lt ht]

/-- The logarithmic time and spatial ratio differentiated in a physical direction. -/
theorem fderiv_physicalToSimilarity_apply {p : ℝ × E} (ht : p.1 < 0) (v : ℝ × E) :
    fderiv ℝ physicalToSimilarity p v =
      (v.1 / (-p.1), (-p.1)⁻¹ • (v.2 + v.1 • (physicalToSimilarity p).2)) :=
  (physicalToSimilarity_derivatives ht v).2

/-- The tail inverse slope is one plus the phase-time partial derivative of the graph. -/
theorem phaseGraphSlope_one_eq_one_add_deriv {ψ : ℝ × E → ℝ} {a : ℝ} {y : E}
    (hψ : DifferentiableAt ℝ ψ (a, y)) :
    phaseGraphSlope 1 ψ (a, y) = 1 + deriv (fun u => ψ (u, y)) a := by
  have hline : HasDerivAt (fun u : ℝ => (u, y)) ((1, 0) : ℝ × E) a :=
    (hasDerivAt_id' a).prodMk (hasDerivAt_const a y)
  have hpartial : HasDerivAt (fun u => ψ (u, y)) (fderiv ℝ ψ (a, y) (1, 0)) a :=
    HasFDerivAt.comp_hasDerivAt a hψ.hasFDerivAt hline
  rw [hpartial.deriv, phaseGraphSlope, one_mul]

/-- Implicit differentiation of the physical graph equation in an arbitrary spacetime direction.
The denominator is the same graph slope as for the similarity-coordinate inverse. -/
theorem fderiv_physical_graph_phase_apply {ψ phase : ℝ × E → ℝ} {p : ℝ × E}
    (ht : p.1 < 0) (ha : DifferentiableAt ℝ phase p)
    (hψ : DifferentiableAt ℝ ψ (phase p, (physicalToSimilarity p).2))
    (hw : phaseGraphSlope 1 ψ (phase p, (physicalToSimilarity p).2) ≠ 0)
    (hgraph : ∀ᶠ q in 𝓝 p, phase q + ψ (phase q, (physicalToSimilarity q).2) =
      (physicalToSimilarity q).1)
    (v : ℝ × E) :
    fderiv ℝ phase p v =
      (v.1 - fderiv ℝ ψ (phase p, (physicalToSimilarity p).2)
        (0, v.2 + v.1 • (physicalToSimilarity p).2)) /
        ((-p.1) * phaseGraphSlope 1 ψ (phase p, (physicalToSimilarity p).2)) := by
  have hT : -p.1 ≠ 0 := (neg_pos.mpr ht).ne'
  obtain ⟨hdiff, hsim⟩ := physicalToSimilarity_derivatives ht v
  let z := (phase p, (physicalToSimilarity p).2)
  have hpair := ha.hasFDerivAt.prodMk hdiff.hasFDerivAt.snd
  have hleft := ha.hasFDerivAt.add (hψ.hasFDerivAt.comp p hpair)
  have hv := DFunLike.congr_fun
    ((hleft.congr_of_eventuallyEq (Filter.EventuallyEq.symm hgraph)).unique hdiff.hasFDerivAt.fst) v
  change fderiv ℝ phase p v + fderiv ℝ ψ z
    (fderiv ℝ phase p v, (fderiv ℝ physicalToSimilarity p v).2) =
    (fderiv ℝ physicalToSimilarity p v).1 at hv
  rw [hsim] at hv
  dsimp only at hv
  have hsplit : (fderiv ℝ phase p v, (-p.1)⁻¹ • (v.2 + v.1 • (physicalToSimilarity p).2)) =
      (fderiv ℝ phase p v) • ((1, 0) : ℝ × E) +
        (-p.1)⁻¹ • ((0, v.2 + v.1 • (physicalToSimilarity p).2) : ℝ × E) := by
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, smul_zero, mul_zero, add_zero,
      zero_add]
  rw [hsplit, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hv
  change fderiv ℝ phase p v =
    (v.1 - fderiv ℝ ψ z (0, v.2 + v.1 • (physicalToSimilarity p).2)) /
      ((-p.1) * phaseGraphSlope 1 ψ z)
  apply (eq_div_iff (mul_ne_zero hT hw)).2
  unfold phaseGraphSlope
  calc
    _ = (-p.1) * (fderiv ℝ phase p v +
        (fderiv ℝ phase p v * fderiv ℝ ψ z (1, 0) +
          (-p.1)⁻¹ * fderiv ℝ ψ z (0, v.2 + v.1 • (physicalToSimilarity p).2))) -
        fderiv ℝ ψ z (0, v.2 + v.1 • (physicalToSimilarity p).2) := by
      dsimp only [z]
      field_simp [ne_of_lt ht]
      ring
    _ = _ := by rw [hv, mul_comm (-p.1), div_mul_cancel₀ _ hT]

/-- The time partial and the Euclidean spatial gradient of the inverse physical phase. -/
theorem physical_graph_phase_partials {ψ phase : ℝ × Space → ℝ} {t : ℝ} {x : Space}
    (ht : t < 0) (ha : DifferentiableAt ℝ phase (t, x))
    (hψ : DifferentiableAt ℝ ψ (phase (t, x), (physicalToSimilarity (t, x)).2))
    (hw : phaseGraphSlope 1 ψ (phase (t, x), (physicalToSimilarity (t, x)).2) ≠ 0)
    (hgraph : ∀ᶠ q in 𝓝 (t, x), phase q + ψ (phase q, (physicalToSimilarity q).2) =
      (physicalToSimilarity q).1) :
    let y := (physicalToSimilarity (t, x)).2
    let w := phaseGraphSlope 1 ψ (phase (t, x), y)
    let g := gradient (fun v => ψ (phase (t, x), v)) y
    deriv (fun u => phase (u, x)) t = (1 - ⟪g, y⟫) / ((-t) * w) ∧
      gradient (fun v => phase (t, v)) x = (-(((-t) * w)⁻¹)) • g := by
  let y := (physicalToSimilarity (t, x)).2
  let w := phaseGraphSlope 1 ψ (phase (t, x), y)
  let g := gradient (fun v => ψ (phase (t, x), v)) y
  have hψspace (v : Space) : fderiv ℝ ψ (phase (t, x), y) (0, v) = ⟪g, v⟫ := by
    change _ = ⟪gradient (fun u => ψ (phase (t, x), u)) y, v⟫
    rw [inner_gradient_left]
    exact (DFunLike.congr_fun
      (hψ.hasFDerivAt.comp y (hasFDerivAt_prodMk_right (phase (t, x)) y)).fderiv v).symm
  have hspace := ha.hasFDerivAt.comp x (hasFDerivAt_prodMk_right t x)
  refine ⟨?_, ?_⟩
  · have hline : HasDerivAt (fun u : ℝ => (u, x)) ((1, 0) : ℝ × Space) t :=
      (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
    have htime : HasDerivAt (fun u => phase (u, x)) (fderiv ℝ phase (t, x) (1, 0)) t :=
      HasFDerivAt.comp_hasDerivAt t ha.hasFDerivAt hline
    rw [htime.deriv, fderiv_physical_graph_phase_apply ht ha hψ hw hgraph (1, 0)]
    simp only [one_smul, zero_add]
    exact congrArg (fun d : ℝ => (1 - d) / ((-t) * w)) (hψspace y)
  · apply ext_inner_left ℝ
    intro v
    rw [real_inner_comm (gradient (fun u => phase (t, u)) x) v,
      inner_gradient_left, real_inner_smul_right]
    change fderiv ℝ (phase ∘ Prod.mk t) x v = -(((-t) * w)⁻¹) * ⟪v, g⟫
    rw [hspace.fderiv]
    change fderiv ℝ phase (t, x) (0, v) = -(((-t) * w)⁻¹) * ⟪v, g⟫
    rw [fderiv_physical_graph_phase_apply ht ha hψ hw hgraph (0, v)]
    simp only [zero_smul, add_zero, zero_sub, div_eq_mul_inv]
    change -fderiv ℝ ψ (phase (t, x), y) (0, v) * ((-t) * w)⁻¹ =
      -(((-t) * w)⁻¹) * ⟪v, g⟫
    rw [hψspace v]
    rw [real_inner_comm g v]
    ring

/-- The numerator of the squared, time-rescaled Lorentzian norm in graph coordinates. -/
@[expose] noncomputable def physicalGraphRadicand (ψ : ℝ × Space → ℝ)
    (z : ℝ × Space) : ℝ :=
  let g := gradient (fun y => ψ (z.1, y)) z.2
  (1 - ⟪g, z.2⟫) ^ 2 - ‖g‖ ^ 2

/-- The squared Lorentzian norm computed from the physical time and spatial derivatives. -/
theorem phaseLorentzSquare_physical_graph {ψ phase : ℝ × Space → ℝ} {t : ℝ} {x : Space}
    (ht : t < 0) (ha : DifferentiableAt ℝ phase (t, x))
    (hψ : DifferentiableAt ℝ ψ (phase (t, x), (physicalToSimilarity (t, x)).2))
    (hw : phaseGraphSlope 1 ψ (phase (t, x), (physicalToSimilarity (t, x)).2) ≠ 0)
    (hgraph : ∀ᶠ q in 𝓝 (t, x), phase q + ψ (phase q, (physicalToSimilarity q).2) =
      (physicalToSimilarity q).1) :
    let z := (phase (t, x), (physicalToSimilarity (t, x)).2)
    phaseLorentzSquare (fun u v => phase (u, v)) t x =
      physicalGraphRadicand ψ z / ((-t) * phaseGraphSlope 1 ψ z) ^ 2 := by
  obtain ⟨htime, hspace⟩ := physical_graph_phase_partials ht ha hψ hw hgraph
  dsimp only
  rw [phaseLorentzSquare, htime, hspace, physicalGraphRadicand]
  simp only [norm_smul, norm_neg, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, div_eq_mul_inv]
  ring

/-- The positive timelike mass and its rescaling by the physical time T = -t. -/
theorem physical_graph_mass {ψ phase : ℝ × Space → ℝ} {t : ℝ} {x : Space}
    (ht : t < 0) (ha : DifferentiableAt ℝ phase (t, x))
    (hψ : DifferentiableAt ℝ ψ (phase (t, x), (physicalToSimilarity (t, x)).2))
    (hw : 0 < phaseGraphSlope 1 ψ (phase (t, x), (physicalToSimilarity (t, x)).2))
    (hgraph : ∀ᶠ q in 𝓝 (t, x), phase q + ψ (phase q, (physicalToSimilarity q).2) =
      (physicalToSimilarity q).1) :
    let z := (phase (t, x), (physicalToSimilarity (t, x)).2)
    let m := Real.sqrt (phaseLorentzSquare (fun u v => phase (u, v)) t x)
    (0 < m ↔ 0 < physicalGraphRadicand ψ z) ∧
      m = Real.sqrt (physicalGraphRadicand ψ z) / ((-t) * phaseGraphSlope 1 ψ z) ∧
      (-t) * m = Real.sqrt (physicalGraphRadicand ψ z) / phaseGraphSlope 1 ψ z := by
  have hT := neg_pos.mpr ht
  have hden := mul_pos hT hw
  dsimp only
  rw [phaseLorentzSquare_physical_graph ht ha hψ hw.ne' hgraph,
    Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hden.le]
  refine ⟨(div_pos_iff_of_pos_right hden).trans Real.sqrt_pos, rfl, ?_⟩
  field_simp [ne_of_lt ht]

/-- The tail inverse satisfies the metric and rescaled mass identities on its physical cone.
The radicand detects exactly where the resulting mass is positive. -/
theorem physical_graph_tail_metric {ψ phase : ℝ × Space → ℝ} {a₀ s₀ R t : ℝ} {x : Space}
    (hψ : ContDiffOn ℝ ∞ ψ (Ioi a₀ ×ˢ Metric.ball 0 R))
    (hslope : ∀ z ∈ Ioi a₀ ×ˢ Metric.ball 0 R, 0 < 1 + fderiv ℝ ψ z (1, 0))
    (ha : ContDiffOn ℝ ∞ phase (physicalGraphTail s₀ R))
    (hinverse : ∀ q ∈ physicalGraphTail s₀ R,
      (phase q, (physicalToSimilarity q).2) ∈ Ioi a₀ ×ˢ Metric.ball 0 R ∧
      phase q + ψ (phase q, (physicalToSimilarity q).2) = -Real.log (-q.1))
    (hp : (t, x) ∈ physicalGraphTail s₀ R) :
    let z := (phase (t, x), (physicalToSimilarity (t, x)).2)
    let M := phaseLorentzSquare (fun u v => phase (u, v)) t x
    M = physicalGraphRadicand ψ z / ((-t) * phaseGraphSlope 1 ψ z) ^ 2 ∧
      (0 < M ↔ 0 < physicalGraphRadicand ψ z) ∧
      (-t) * Real.sqrt M = Real.sqrt (physicalGraphRadicand ψ z) / phaseGraphSlope 1 ψ z := by
  have hopen := isOpen_physicalGraphTail (E := Space) s₀ R
  have hdom : IsOpen (Ioi a₀ ×ˢ Metric.ball (0 : Space) R) :=
    isOpen_Ioi.prod Metric.isOpen_ball
  have hsource := (hinverse (t, x) hp).1
  have hψat : ContDiffAt ℝ ∞ ψ (phase (t, x), (physicalToSimilarity (t, x)).2) :=
    hdom.contDiffOn_iff.mp hψ hsource
  have haat : ContDiffAt ℝ ∞ phase (t, x) := hopen.contDiffOn_iff.mp ha hp
  have hψdiff := hψat.differentiableAt (by simp)
  have hadiff := haat.differentiableAt (by simp)
  have ht : t < 0 := hp.2.1
  have hw : 0 < phaseGraphSlope 1 ψ (phase (t, x), (physicalToSimilarity (t, x)).2) := by
    simpa only [phaseGraphSlope, one_mul] using hslope _ hsource
  have hgraph : ∀ᶠ q in 𝓝 (t, x), phase q + ψ (phase q, (physicalToSimilarity q).2) =
      (physicalToSimilarity q).1 := by
    filter_upwards [hopen.mem_nhds hp] with q hq
    exact (hinverse q hq).2
  have hM := phaseLorentzSquare_physical_graph ht hadiff hψdiff hw.ne' hgraph
  refine ⟨hM, ?_, (physical_graph_mass ht hadiff hψdiff hw hgraph).2.2⟩
  rw [hM]
  exact div_pos_iff_of_pos_right (pow_pos (mul_pos (neg_pos.mpr ht) hw) 2)

end NLW
