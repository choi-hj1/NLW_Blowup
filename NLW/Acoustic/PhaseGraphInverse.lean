module

public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import NLW.Angular.SphereExtension
import Mathlib.Tactic.Ring

/-! # Local inversion of the phase graph -/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The derivative in the unknown `a` of the graph `a + α * G (a, e)`. -/
@[expose] noncomputable def phaseGraphSlope (α : ℝ) (G : ℝ × E → ℝ) (z : ℝ × E) : ℝ :=
  1 + α * fderiv ℝ G z (1, 0)

/-- The derivative of any differentiable local solution of the graph equation,
evaluated on an arbitrary increment of the graph value and the parameters. -/
theorem fderiv_phase_graph_inverse_apply {α : ℝ} {G : ℝ × E → ℝ}
    {a : ℝ × E → ℝ} {x : ℝ × E}
    (ha : DifferentiableAt ℝ a x) (hG : DifferentiableAt ℝ G (a x, x.2))
    (hw : phaseGraphSlope α G (a x, x.2) ≠ 0)
    (hgraph : ∀ᶠ y in 𝓝 x, a y + α * G (a y, y.2) = y.1)
    (v : ℝ × E) :
    fderiv ℝ a x v =
      (v.1 - α * fderiv ℝ G (a x, x.2) (0, v.2)) / phaseGraphSlope α G (a x, x.2) := by
  have hpair := ha.hasFDerivAt.prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := x))
  have hcomp := hG.hasFDerivAt.comp x hpair
  have h := (ha.hasFDerivAt.add (hcomp.const_mul α)).congr_of_eventuallyEq
    (Filter.EventuallyEq.symm hgraph)
  have hv := DFunLike.congr_fun (h.unique hasFDerivAt_fst) v
  change fderiv ℝ a x v + α * fderiv ℝ G (a x, x.2) (fderiv ℝ a x v, v.2) = v.1 at hv
  have hsplit : (fderiv ℝ a x v, v.2) =
      (fderiv ℝ a x v) • ((1, 0) : ℝ × E) + (0, v.2) := by
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, mul_one, smul_zero, add_zero, zero_add]
  rw [hsplit, map_add, map_smul, smul_eq_mul] at hv
  apply (eq_div_iff hw).2
  unfold phaseGraphSlope
  calc
    fderiv ℝ a x v * (1 + α * fderiv ℝ G (a x, x.2) (1, 0)) =
        (fderiv ℝ a x v + α * (fderiv ℝ a x v * fderiv ℝ G (a x, x.2) (1, 0) +
          fderiv ℝ G (a x, x.2) (0, v.2))) - α * fderiv ℝ G (a x, x.2) (0, v.2) := by ring
    _ = _ := by rw [hv]

variable [CompleteSpace E]

/-- The implicit phase through a graph point inherits its pointwise regularity,
including `ContDiffAt ℝ ∞`, and is the unique nearby root of the phase graph. -/
theorem exists_phase_graph_inverse_at {n : ℕ∞ω} {α s₀ a₀ : ℝ} {e₀ : E}
    {G : ℝ × E → ℝ} (hn : n ≠ 0) (hG : ContDiffAt ℝ n G (a₀, e₀))
    (hbase : a₀ + α * G (a₀, e₀) = s₀) (hw : phaseGraphSlope α G (a₀, e₀) ≠ 0) :
    ∃ a : ℝ × E → ℝ, a (s₀, e₀) = a₀ ∧ ContDiffAt ℝ n a (s₀, e₀) ∧
      (∀ᶠ x in 𝓝 (s₀, e₀), a x + α * G (a x, x.2) = x.1) ∧
      ∀ᶠ y : (ℝ × E) × ℝ in 𝓝 ((s₀, e₀), a₀),
        y.2 + α * G (y.2, y.1.2) = y.1.1 ↔ a y.1 = y.2 := by
  let z : (ℝ × E) × ℝ := ((s₀, e₀), a₀)
  let F : (ℝ × E) × ℝ → ℝ := fun y => y.2 + α * G (y.2, y.1.2) - y.1.1
  have hF : ContDiffAt ℝ n F z := by
    have harg : ContDiffAt ℝ n (fun y : (ℝ × E) × ℝ => (y.2, y.1.2)) z := by fun_prop
    exact (contDiffAt_snd.add ((hG.comp z harg).const_smul α)).sub
      (contDiffAt_fst.comp z contDiffAt_fst)
  have harg := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).prodMk
    (hasFDerivAt_snd.comp z hasFDerivAt_fst)
  have hF' := (hasFDerivAt_snd.add
    ((hG.differentiableAt hn).hasFDerivAt.comp z harg |>.const_mul α)).sub
    (hasFDerivAt_fst.comp z hasFDerivAt_fst)
  have hpartial : fderiv ℝ F z ∘L ContinuousLinearMap.inr ℝ (ℝ × E) ℝ =
      phaseGraphSlope α G (a₀, e₀) • ContinuousLinearMap.id ℝ ℝ := by
    change HasFDerivAt F _ z at hF'
    rw [hF'.fderiv]
    apply ContinuousLinearMap.ext
    intro t
    change t + α * fderiv ℝ G (a₀, e₀) (t, 0) - 0 =
      phaseGraphSlope α G (a₀, e₀) * t
    have ht : (t, (0 : E)) = t • ((1, 0) : ℝ × E) := by
      simp only [Prod.smul_mk, smul_eq_mul, mul_one, smul_zero]
    rw [ht, map_smul, smul_eq_mul]
    unfold phaseGraphSlope
    ring
  have hinv : (fderiv ℝ F z ∘L ContinuousLinearMap.inr ℝ (ℝ × E) ℝ).IsInvertible := by
    rw [hpartial]
    apply ContinuousLinearMap.IsInvertible.of_inverse
      (g := (phaseGraphSlope α G (a₀, e₀))⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    · apply ContinuousLinearMap.ext
      intro t
      change phaseGraphSlope α G (a₀, e₀) * ((phaseGraphSlope α G (a₀, e₀))⁻¹ * t) = t
      rw [← mul_assoc, mul_inv_cancel₀ hw, one_mul]
    · apply ContinuousLinearMap.ext
      intro t
      change (phaseGraphSlope α G (a₀, e₀))⁻¹ * (phaseGraphSlope α G (a₀, e₀) * t) = t
      rw [← mul_assoc, inv_mul_cancel₀ hw, one_mul]
  have hzero : F z = 0 := sub_eq_zero.mpr hbase
  refine ⟨hF.implicitFunction hn hinv, hF.implicitFunction_apply_self hn hinv,
    hF.contDiffAt_implicitFunction hn hinv, ?_, ?_⟩
  · filter_upwards [hF.eventually_apply_implicitFunction hn hinv] with x hx
    exact sub_eq_zero.mp (hx.trans hzero)
  · filter_upwards [hF.eventually_apply_eq_iff_implicitFunction hn hinv] with y hy
    rw [hzero] at hy
    exact sub_eq_zero.symm.trans hy

/-- If the graph has regularity `n` near the base point, its local inverse has
the same regularity on an open neighborhood. On a product of open neighborhoods
the graph equation characterizes the solution uniquely. The slope stays positive,
and the differential formula holds in every direction at each point of the branch. -/
theorem exists_phase_graph_inverse {n : ℕ∞ω} {α s₀ a₀ : ℝ} {e₀ : E}
    {G : ℝ × E → ℝ} (hn : n ≠ 0)
    (hG : ∀ᶠ z in 𝓝 (a₀, e₀), ContDiffAt ℝ n G z)
    (hbase : a₀ + α * G (a₀, e₀) = s₀) (hw : 0 < phaseGraphSlope α G (a₀, e₀)) :
    ∃ (U : Set (ℝ × E)) (V : Set ℝ) (a : ℝ × E → ℝ),
      IsOpen U ∧ (s₀, e₀) ∈ U ∧ IsOpen V ∧ a₀ ∈ V ∧
      a (s₀, e₀) = a₀ ∧ MapsTo a U V ∧ ContDiffOn ℝ n a U ∧
      (∀ x ∈ U, a x + α * G (a x, x.2) = x.1) ∧
      (∀ x ∈ U, ∀ b ∈ V, b + α * G (b, x.2) = x.1 ↔ a x = b) ∧
      ∀ x ∈ U, 0 < phaseGraphSlope α G (a x, x.2) ∧
        ∀ v : ℝ × E, fderiv ℝ a x v =
          (v.1 - α * fderiv ℝ G (a x, x.2) (0, v.2)) / phaseGraphSlope α G (a x, x.2) := by
  obtain ⟨a, ha, haDiff, hgraph, huniq⟩ :=
    exists_phase_graph_inverse_at hn hG.self_of_nhds hbase hw.ne'
  obtain ⟨U₀, V, hU₀, hx₀, hV, ha₀, hUV⟩ := mem_nhds_prod_iff'.mp huniq
  have huniq' (x : ℝ × E) (hx : x ∈ U₀) (b : ℝ) (hb : b ∈ V) :
      b + α * G (b, x.2) = x.1 ↔ a x = b := hUV (show (x, b) ∈ U₀ ×ˢ V from ⟨hx, hb⟩)
  have haCont := haDiff.continuousAt
  have harg : ContinuousAt (fun x : ℝ × E => (a x, x.2)) (s₀, e₀) :=
    haCont.prodMk continuousAt_snd
  have hGnear : ∀ᶠ x in 𝓝 (s₀, e₀), ContDiffAt ℝ n G (a x, x.2) :=
    harg.eventually (by simpa only [ha] using hG)
  have hslope : ContinuousAt (phaseGraphSlope α G) (a₀, e₀) := by
    have hd := (hG.self_of_nhds.continuousAt_fderiv hn).clm_apply
      (g := fun _ : ℝ × E => ((1, 0) : ℝ × E)) continuousAt_const
    exact continuousAt_const.add (continuousAt_const.mul hd)
  have hwnear : ∀ᶠ x in 𝓝 (s₀, e₀), 0 < phaseGraphSlope α G (a x, x.2) :=
    harg.eventually (by
      have h := hslope.eventually (isOpen_Ioi.mem_nhds hw)
      simpa only [ha, mem_Ioi] using h)
  have haNear : ∀ᶠ x in 𝓝 (s₀, e₀), ContDiffAt ℝ 1 a x :=
    (haDiff.of_le (ENat.one_le_iff_ne_zero_withTop.mpr hn)).eventually (by simp)
  have hall : ∀ᶠ x in 𝓝 (s₀, e₀),
      x ∈ U₀ ∧ a x ∈ V ∧ ContDiffAt ℝ n G (a x, x.2) ∧
      0 < phaseGraphSlope α G (a x, x.2) ∧
      ContDiffAt ℝ 1 a x ∧ a x + α * G (a x, x.2) = x.1 := by
    filter_upwards [hU₀.mem_nhds hx₀, haCont.eventually (hV.mem_nhds (ha.symm ▸ ha₀)),
      hGnear, hwnear, haNear, hgraph] with x hx hxV hxG hxw hxa hxgraph
    exact ⟨hx, hxV, hxG, hxw, hxa, hxgraph⟩
  obtain ⟨U, hUsub, hU, hxU⟩ := mem_nhds_iff.mp hall
  refine ⟨U, V, a, hU, hxU, hV, ha₀, ha, fun x hx => (hUsub hx).2.1,
    ?_, fun x hx => (hUsub hx).2.2.2.2.2, ?_, ?_⟩
  · intro x hx
    -- Reapply the pointwise theorem and identify the two branches by local uniqueness.
    obtain ⟨hx₀, hxV, hxG, hxw, _, hxgraph⟩ := hUsub hx
    obtain ⟨b, hb, hbDiff, hbgraph, _⟩ :=
      exists_phase_graph_inverse_at hn hxG hxgraph hxw.ne'
    apply ContDiffAt.contDiffWithinAt
    apply hbDiff.congr_of_eventuallyEq
    have hbV : ∀ᶠ y in 𝓝 x, b y ∈ V :=
      hbDiff.continuousAt.eventually (hV.mem_nhds (hb.symm ▸ hxV))
    filter_upwards [hU₀.mem_nhds hx₀, hbV, hbgraph] with y hy hyV hygraph
    exact (huniq' y hy (b y) hyV).mp hygraph
  · exact fun x hx => huniq' x (hUsub hx).1
  · intro x hx
    obtain ⟨_, _, hxG, hxw, hxa, _⟩ := hUsub hx
    refine ⟨hxw, fderiv_phase_graph_inverse_apply (hxa.differentiableAt_one)
      (hxG.differentiableAt hn) hxw.ne' ?_⟩
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (hUsub hy).2.2.2.2.2

/-- Radial normalization of the angular input preserves regularity up to
`ContDiffAt ℝ ∞` away from the origin. -/
theorem contDiffAt_phase_graph_sphereNormalize {n : ℕ∞ω} {G : ℝ × ℝ × Space → ℝ}
    {a κ : ℝ} {ω₀ : Space} (hω₀ : ω₀ ≠ 0) (hn : n ≤ ∞)
    (hG : ContDiffAt ℝ n G (a, κ, (sphereNormalize ω₀ : Space))) :
    ContDiffAt ℝ n (fun z : ℝ × ℝ × Space =>
      G (z.1, z.2.1, (sphereNormalize z.2.2 : Space))) (a, κ, ω₀) := by
  have hang : ContDiffAt ℝ n (fun z : ℝ × ℝ × Space => (sphereNormalize z.2.2 : Space))
      (a, κ, ω₀) := by
    have hproj : ContDiffAt ℝ n (fun z : ℝ × ℝ × Space => z.2.2) (a, κ, ω₀) :=
      contDiffAt_snd.comp _ contDiffAt_snd
    exact ContDiffAt.comp (a, κ, ω₀) (g := fun y : Space => (sphereNormalize y : Space))
      ((contDiffAt_sphereNormalize hω₀).of_le hn) hproj
  exact ContDiffAt.comp (a, κ, ω₀)
    (f := fun z : ℝ × ℝ × Space => (z.1, z.2.1, (sphereNormalize z.2.2 : Space))) hG
    (contDiffAt_fst.prodMk ((contDiffAt_fst.comp _ contDiffAt_snd).prodMk hang))

/-- The angular increment in a normalized phase graph is projected tangentially
and divided by the radius. The two scalar increments are unchanged. -/
theorem fderiv_phase_graph_sphereNormalize_apply {G : ℝ × ℝ × Space → ℝ}
    {a κ : ℝ} {ω₀ : Space} (hω₀ : ω₀ ≠ 0)
    (hG : DifferentiableAt ℝ G (a, κ, (sphereNormalize ω₀ : Space)))
    (v : ℝ × ℝ × Space) :
    fderiv ℝ (fun z : ℝ × ℝ × Space => G (z.1, z.2.1, (sphereNormalize z.2.2 : Space)))
      (a, κ, ω₀) v =
    fderiv ℝ G (a, κ, (sphereNormalize ω₀ : Space))
      (v.1, v.2.1, (‖ω₀‖⁻¹ • (ContinuousLinearMap.id ℝ Space -
        (innerSL ℝ (sphereNormalize ω₀ : Space)).smulRight (sphereNormalize ω₀ : Space))) v.2.2) := by
  let z : ℝ × ℝ × Space := (a, κ, ω₀)
  have hproj : HasFDerivAt (fun y : ℝ × ℝ × Space => y.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ Space).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))) z :=
    hasFDerivAt_snd.comp z hasFDerivAt_snd
  have hang := (hasFDerivAt_sphereNormalize hω₀).comp z hproj
  have hpair := (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).prodMk
    ((hasFDerivAt_fst.comp z hasFDerivAt_snd).prodMk hang)
  exact DFunLike.congr_fun (hG.hasFDerivAt.comp z hpair).fderiv v

end NLW
