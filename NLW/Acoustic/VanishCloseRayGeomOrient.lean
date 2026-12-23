module

public import NLW.Acoustic.VanishCloseRayGeomPointSlope
public import NLW.Acoustic.VanishCloseSlopeGraph

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The orientation of the low states

Sections 7.5 and 7.6, for class (ii). The joined cosine is the Cartesian cosine near the axis, the
core cosine for `κ ≥ K` and the outer cosine beyond the interface. On a set of low states which are
not tangent in the packet region it increases where its absolute value is at most `n₀`; the escape
coordinate and the primitive have the signs needed for (7.3). All functions are read at the unit
direction, so the states of zero magnitude are included.

* `RayGeomOrientData`: the pointwise data.
* `RayGeomOrientData.orientation`: `ResolvedRayOrientation` on the set of states.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "RayT" => TorusRayPhase Space
local notation "RayR" => ResolvedRayPhase Space

variable {R : ℝ}

/-- The data of the orientation on a set `Σ` of low states: the pointwise path estimates over a box
which contains the unit directions, the joined cosine near the axis, and the exclusion of tangency
in the packet region. -/
structure RayGeomOrientData (L : GraphJoinPlateauLimitSymbols R) (δ C₀ lo hi : ℝ)
    (f : TorusPhase × Space → ℝ) (vb : ℝ → ℝ) (nc no : RayT → ℝ) (packet : Set RayT)
    (α a b c ξ₀ n₀ N e τ ρ₁ : ℝ) (states : Set RayR) where
  fields : RayGeomPathFields L δ C₀ lo hi f vb nc no packet α a b c ξ₀ n₀
  lo_pos : 0 < lo
  subset : states ⊆ vanishCloseLowStates L N
  box : ∀ q ∈ vanishCloseLowStates L N, resolvedRayUnit q ∈ vanishCloseTorusBox L lo hi
  transversal : ∀ q ∈ states, resolvedRayUnit q ∈ packet → n₀ < |no (resolvedRayUnit q)|
  core_scale : ∀ r : ℝ, 0 < r → ∀ x : RayT, nc (torusRayFiberScale r x) = nc x
  outer_scale : ∀ r : ℝ, 0 < r → ∀ x : RayT, no (torusRayFiberScale r x) = no x
  ρ₁_pos : 0 < ρ₁
  ρ₁_lt : ρ₁ < a
  ρ₁_escape : vanishCloseHyperbolic ρ₁ < ξ₀
  loss : τ + e ≤ n₀ / 2
  narrow : n₀ * (1 + e) < 1 - e
  axis : ∀ q ∈ vanishCloseLowStates L N, ‖q.2.1‖ ≤ ρ₁ →
    (∀ v : ℝ, |v| ≤ C₀ →
      ‖(torusRayVelocity L.k L.mom L.Ω δ (resolvedRayUnit q) v).2.1 - q.2.2.2‖ ≤ e) ∧
    (q.2.1 ≠ 0 → |rayGeomAxisCosine ρ₁ nc (resolvedRayUnit q) -
        graphBandCartesianCosine (resolvedRayUnit q)| ≤ τ ∧
      ContDiffAt ℝ 1 (rayGeomAxisCosine ρ₁ nc) (resolvedRayUnit q) ∧
      ∀ v : ℝ, |v| ≤ C₀ → |rayGeomAxisCosine ρ₁ nc (resolvedRayUnit q)| ≤ n₀ →
        1 ≤ fderiv ℝ (rayGeomAxisCosine ρ₁ nc) (resolvedRayUnit q)
          (torusRayVelocity L.k L.mom L.Ω δ (resolvedRayUnit q) v))

/-- The joined cosine on the three regions. -/
@[expose] def rayGeomJoinedCosine (a b ρ₁ : ℝ) (nc no : RayT → ℝ) : RayT → ℝ :=
  graphBandPatch a b (rayGeomAxisCosine ρ₁ nc) no

namespace RayGeomOrientData

variable {L : GraphJoinPlateauLimitSymbols R} {δ C₀ lo hi : ℝ} {f : TorusPhase × Space → ℝ}
  {vb : ℝ → ℝ} {nc no : RayT → ℝ} {packet : Set RayT} {α a b c ξ₀ n₀ N e τ ρ₁ : ℝ}
  {states : Set RayR}
  (h : RayGeomOrientData L δ C₀ lo hi f vb nc no packet α a b c ξ₀ n₀ N e τ ρ₁ states)
include h

/-- Beyond the radius `ρ₁` the joined cosine is the join of the core and outer cosines. -/
theorem joined_eventuallyEq {x : RayT} (hx : ρ₁ < ‖x.2.1‖) :
    rayGeomJoinedCosine a b ρ₁ nc no =ᶠ[𝓝 x] graphBandPatch a b nc no := by
  have hc : ContinuousAt (fun z : RayT ↦ ‖z.2.1‖) x := continuous_snd.fst.norm.continuousAt
  filter_upwards [hc.eventually (Ioi_mem_nhds hx)] with z hz
  have e₁ : rayGeomAxisCosine ρ₁ nc z = nc z :=
    graph_band_patch_eq_outer (half_lt_self h.ρ₁_pos) (le_of_lt hz)
  rw [rayGeomJoinedCosine, graphBandPatch, e₁]
  rfl

/-- Inside the core radius the joined cosine is the one near the axis. -/
theorem joined_eventuallyEq_axis {x : RayT} (hx : ‖x.2.1‖ < a) :
    rayGeomJoinedCosine a b ρ₁ nc no =ᶠ[𝓝 x] rayGeomAxisCosine ρ₁ nc := by
  have hc : ContinuousAt (fun z : RayT ↦ ‖z.2.1‖) x := continuous_snd.fst.norm.continuousAt
  filter_upwards [hc.eventually (Iio_mem_nhds hx)] with z hz
  exact graph_band_patch_eq_inner h.fields.a_lt (le_of_lt hz)

/-- The joined cosine is homogeneous of degree zero. -/
theorem joined_scale {r : ℝ} (hr : 0 < r) (x : RayT) :
    rayGeomJoinedCosine a b ρ₁ nc no (torusRayFiberScale r x) =
      rayGeomJoinedCosine a b ρ₁ nc no x := by
  have h₁ : graphBandCartesianCosine (torusRayFiberScale r x) = graphBandCartesianCosine x := by
    have e₁ : graphBandAxisDirection (torusRayFiberScale r x) = graphBandAxisDirection x := by
      change ‖r • x.2.2‖⁻¹ • r • x.2.2 = ‖x.2.2‖⁻¹ • x.2.2
      rw [norm_smul, Real.norm_of_nonneg hr.le, smul_smul, mul_inv, mul_comm r⁻¹, mul_assoc,
        inv_mul_cancel₀ hr.ne', mul_one]
    rw [graphBandCartesianCosine, e₁]
    rfl
  have h₂ := h.core_scale r hr x
  have h₃ := h.outer_scale r hr x
  have h₄ : rayGeomAxisCosine ρ₁ nc (torusRayFiberScale r x) = rayGeomAxisCosine ρ₁ nc x := by
    rw [rayGeomAxisCosine, graphBandPatch, h₁, h₂]
    rfl
  rw [rayGeomJoinedCosine, graphBandPatch, h₃, h₄]
  rfl

/-- The joined cosine is regular off the axis. -/
theorem joined_regular {q : RayR} (hq : q ∈ vanishCloseLowStates L N) (hy : q.2.1 ≠ 0) :
    ContDiffAt ℝ 1 (rayGeomJoinedCosine a b ρ₁ nc no) (resolvedRayUnit q) := by
  have hx := h.box q hq
  rcases le_or_gt ‖q.2.1‖ ρ₁ with hρ | hρ
  · exact ((h.axis q hq hρ).2 hy).2.1.congr_of_eventuallyEq
      (h.joined_eventuallyEq_axis (hρ.trans_lt h.ρ₁_lt))
  · refine ContDiffAt.congr_of_eventuallyEq ?_ (h.joined_eventuallyEq hρ)
    exact contDiffAt_graph_band_patch h.fields.a_lt hy (fun hb ↦ h.fields.regular_core _ hx hy hb)
      (fun ha ↦ h.fields.regular_outer _ hx ha)

/-- The slope of the joined cosine at a state. -/
theorem joined_slope {q : RayR} (hq : q ∈ states) (hy : q.2.1 ≠ 0) {v : ℝ} (hv : |v| ≤ C₀)
    (hn : |rayGeomJoinedCosine a b ρ₁ nc no (resolvedRayUnit q)| ≤ n₀) :
    min 1 (min h.fields.γ₀ (h.fields.γ / 2 / α)) ≤
      fderiv ℝ (rayGeomJoinedCosine a b ρ₁ nc no) (resolvedRayUnit q)
        (torusRayVelocity L.k L.mom L.Ω δ (resolvedRayUnit q) v) := by
  have hqN := h.subset hq
  rcases le_or_gt ‖q.2.1‖ ρ₁ with hρ | hρ
  · have he := h.joined_eventuallyEq_axis (x := resolvedRayUnit q) (hρ.trans_lt h.ρ₁_lt)
    rw [he.fderiv_eq]
    rw [he.eq_of_nhds] at hn
    exact (min_le_left _ _).trans (((h.axis q hqN hρ).2 hy).2.2 v hv hn)
  · have he := h.joined_eventuallyEq (x := resolvedRayUnit q) hρ
    rw [he.fderiv_eq]
    rw [he.eq_of_nhds] at hn
    exact (min_le_right _ _).trans (h.fields.cosine_slope_at (h.box q hqN) hv h.lo_pos hy
      (h.transversal q hq) hn)

/-- The escape coordinate is above the threshold beyond the core radius. -/
theorem lt_escape {H : ℝ} (hH : ξ₀ < H) {x : RayT} (hx : a ≤ ‖x.2.1‖) :
    ξ₀ < graphBandPatch a b graphBandHyperbolicRadius (fun _ ↦ H) x := by
  rcases le_or_gt b ‖x.2.1‖ with hb | hb
  · rwa [graph_band_patch_eq_outer h.fields.a_lt hb]
  · have h₁ : ξ₀ < graphBandHyperbolicRadius x :=
      h.fields.threshold.trans_le (vanishCloseHyperbolic_mono h.fields.a_pos.le hx
        (hb.trans h.fields.b_lt))
    set w := graphBandCoreWeight a b x
    have hw₀ : 0 ≤ w := Real.smoothTransition.nonneg _
    have hw₁ : w ≤ 1 := Real.smoothTransition.le_one _
    change ξ₀ < H + w * (graphBandHyperbolicRadius x - H)
    rcases hw₀.eq_or_lt with hw | hw
    · rw [← hw, zero_mul, add_zero]
      exact hH
    · have h₂ := mul_pos hw (sub_pos.mpr h₁)
      have h₃ := mul_nonneg (sub_nonneg.mpr hw₁) (sub_pos.mpr hH).le
      linarith only [h₂, h₃]

/-- The slope of the hyperbolic radius below the escape threshold. -/
theorem radius_slope {q : RayR} (hq : q ∈ vanishCloseLowStates L N) (hy : q.2.1 ≠ 0) {v : ℝ}
    (hv : |v| ≤ C₀) (ha : ‖q.2.1‖ < a) (hξ : graphBandHyperbolicRadius (resolvedRayUnit q) ≤ ξ₀) :
    let x := resolvedRayUnit q
    let d := fderiv ℝ graphBandHyperbolicRadius x (torusRayVelocity L.k L.mom L.Ω δ x v)
    (n₀ ≤ rayGeomJoinedCosine a b ρ₁ nc no x → n₀ / 2 ≤ d) ∧
      (rayGeomJoinedCosine a b ρ₁ nc no x ≤ -n₀ → d ≤ -(n₀ / 2)) := by
  intro x d
  have hx := h.box q hq
  rw [(h.joined_eventuallyEq_axis (x := x) ha).eq_of_nhds]
  rcases le_or_gt ‖q.2.1‖ ρ₁ with hρ | hρ
  · obtain ⟨hcone, hax⟩ := h.axis q hq hρ
    obtain ⟨hcl, -, -⟩ := hax hy
    have hu : ‖q.2.2.2‖ = 1 := hq.1.2.2
    have hyn : 0 < ‖q.2.1‖ := norm_pos_iff.mpr hy
    have hy₁ : ‖q.2.1‖ < 1 := ha.trans (h.fields.a_lt.trans h.fields.b_lt)
    set y' := (torusRayVelocity L.k L.mom L.Ω δ x v).2.1 with hy'
    have hd : d = (1 - ‖q.2.1‖ ^ 2)⁻¹ * (⟪q.2.1, y'⟫_ℝ / ‖q.2.1‖) := by
      let Y : RayT →L[ℝ] Space := (ContinuousLinearMap.fst ℝ Space Space).comp
        (ContinuousLinearMap.snd ℝ TorusPhase (Space × Space))
      have h₁ : HasFDerivAt (fun y : Space ↦ vanishCloseHyperbolic ‖y‖)
          (innerSL ℝ (pathCoreGradient q.2.1)) (Y x) := hasFDerivAt_vanishCloseHyperbolic hy hy₁
      have h₂ : HasFDerivAt graphBandHyperbolicRadius
          ((innerSL ℝ (pathCoreGradient q.2.1)).comp Y) x := h₁.comp x Y.hasFDerivAt
      change fderiv ℝ graphBandHyperbolicRadius x _ = _
      rw [h₂.fderiv]
      change ⟪pathCoreGradient q.2.1, y'⟫_ℝ = _
      rw [pathCoreGradient, real_inner_smul_left]
      ring
    have hc : graphBandCartesianCosine x = ⟪q.2.2.2, q.2.1⟫_ℝ / ‖q.2.1‖ := by
      change ⟪‖q.2.2.2‖⁻¹ • q.2.2.2, q.2.1⟫_ℝ / ‖q.2.1‖ = _
      rw [hu, inv_one, one_smul]
    have h₁ : |⟪q.2.1, y'⟫_ℝ / ‖q.2.1‖ - graphBandCartesianCosine x| ≤ e := by
      have e₁ : ⟪q.2.1, y'⟫_ℝ / ‖q.2.1‖ - graphBandCartesianCosine x =
          ⟪q.2.1, y' - q.2.2.2⟫_ℝ / ‖q.2.1‖ := by
        rw [hc, inner_sub_right, real_inner_comm q.2.1 q.2.2.2]
        ring
      rw [e₁, abs_div, abs_of_pos hyn, div_le_iff₀ hyn, mul_comm]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hcone v hv) hyn.le)
    have hfac : 1 ≤ (1 - ‖q.2.1‖ ^ 2)⁻¹ := by
      have h₂ := one_sub_norm_sq_pos hy₁
      rw [one_le_inv₀ h₂]
      exact sub_le_self _ (sq_nonneg _)
    obtain ⟨c₁, c₂⟩ := abs_le.mp hcl
    obtain ⟨d₁, d₂⟩ := abs_le.mp h₁
    have hn₀ := half_pos h.fields.n₀_pos
    have hloss := h.loss
    rw [hd]
    constructor
    · intro hn
      have h₂ : n₀ / 2 ≤ ⟪q.2.1, y'⟫_ℝ / ‖q.2.1‖ := by linarith only [hn, c₂, d₁, hloss]
      calc n₀ / 2 ≤ 1 * (⟪q.2.1, y'⟫_ℝ / ‖q.2.1‖) := by rw [one_mul]; exact h₂
        _ ≤ _ := mul_le_mul_of_nonneg_right hfac (hn₀.le.trans h₂)
    · intro hn
      have h₂ : ⟪q.2.1, y'⟫_ℝ / ‖q.2.1‖ ≤ -(n₀ / 2) := by linarith only [hn, c₁, d₂, hloss]
      calc _ ≤ 1 * (⟪q.2.1, y'⟫_ℝ / ‖q.2.1‖) :=
            mul_le_mul_of_nonpos_right hfac (h₂.trans (by linarith only [hn₀]))
        _ ≤ _ := by rw [one_mul]; exact h₂
  · have e₁ : rayGeomAxisCosine ρ₁ nc x = nc x :=
      graph_band_patch_eq_outer (half_lt_self h.ρ₁_pos) hρ.le
    rw [e₁]
    exact h.fields.escape_slope_at hx hv h.lo_pos hy ha hξ

/-- **The orientation of the low states** (Sections 7.5 and 7.6): `ResolvedRayOrientation` on a set
of low states which are not tangent in the packet region. -/
theorem orientation : Nonempty (ResolvedRayOrientation states
    (resolvedRayVelocity L.k L.mom L.Ω δ) C₀) := by
  let D := h.fields
  let H := vanishCloseHyperbolic a + 1
  have hH : ξ₀ < H := D.threshold.trans (lt_add_one _)
  have hH₀ : 0 ≤ H := add_nonneg (vanishCloseHyperbolic_nonneg D.a_pos.le (D.a_lt.trans D.b_lt))
    zero_le_one
  let n := rayGeomJoinedCosine a b ρ₁ nc no
  let esc := graphBandPatch a b graphBandHyperbolicRadius (fun _ ↦ H)
  let P := graphBandPatch a b (graphRayCorePrimitive vb c D.x₀ D.F₀ ∘ graphBandHyperbolicRadius)
    (graphBandOuterPrimitive f)
  obtain ⟨he₁, he₂⟩ := graph_band_patched_escape_regular (H := H) D.a_lt D.b_lt hH₀
  obtain ⟨BP, hBP⟩ := exists_abs_graph_band_patched_primitive_le (x₀ := D.x₀) (F₀ := D.F₀)
    D.smooth_phase D.continuous_speed D.c_pos D.a_lt D.b_lt R
  have hPreg : ∀ x : RayT, x.2.1 ≠ 0 → ContDiffAt ℝ 1 P x := fun x hx ↦
    contDiffAt_graph_band_patched_primitive D.smooth_phase D.continuous_speed D.c_pos D.a_lt D.b_lt
      hx
  have hcomp {F : RayT → ℝ} {q : RayR} (hF : ContDiffAt ℝ 1 F (resolvedRayUnit q)) :
      ContDiffAt ℝ 1 (fun q : RayR ↦ F (resolvedRayUnit q)) q :=
    hF.comp q (resolvedRayUnit (E := Space)).contDiff.contDiffAt
  -- the derivatives along the resolved field
  have hdn {q : RayR} (hq : q ∈ states) (hy : q.2.1 ≠ 0) (v : ℝ) :=
    fderiv_comp_resolvedRayUnit (k := L.k) (m := L.mom) (Ω := L.Ω) (δ := δ) (v := v) (F := n)
      ((h.joined_regular (h.subset hq) hy).differentiableAt (by simp))
      (fun r hr ↦ h.joined_scale hr _)
  have hde {q : RayR} (hy : q.2.1 ≠ 0) (v : ℝ) :=
    fderiv_comp_resolvedRayUnit (k := L.k) (m := L.mom) (Ω := L.Ω) (δ := δ) (v := v) (F := esc)
      (q := q) ((he₁ (resolvedRayUnit q) hy).differentiableAt (by simp)) (fun r hr ↦ rfl)
  have hdP {q : RayR} (hy : q.2.1 ≠ 0) (v : ℝ) :=
    fderiv_comp_resolvedRayUnit (k := L.k) (m := L.mom) (Ω := L.Ω) (δ := δ) (v := v) (F := P)
      (q := q) ((hPreg (resolvedRayUnit q) hy).differentiableAt (by simp)) (fun r hr ↦ rfl)
  -- the sign of the escape coordinate
  have hesc {q : RayR} (hq : q ∈ states) (hy : q.2.1 ≠ 0) {v : ℝ} (hv : |v| ≤ C₀)
      (hle : esc (resolvedRayUnit q) ≤ ξ₀) :
      let d := fderiv ℝ esc (resolvedRayUnit q)
        (torusRayVelocity L.k L.mom L.Ω δ (resolvedRayUnit q) v)
      (n₀ ≤ n (resolvedRayUnit q) → n₀ / 2 ≤ d) ∧
        (n (resolvedRayUnit q) ≤ -n₀ → d ≤ -(n₀ / 2)) := by
    have ha : ‖q.2.1‖ < a := by
      by_contra! hge
      exact (h.lt_escape hH (x := resolvedRayUnit q) hge).not_ge hle
    have hev : esc =ᶠ[𝓝 (resolvedRayUnit q)] graphBandHyperbolicRadius := by
      have hc : ContinuousAt (fun z : RayT ↦ ‖z.2.1‖) (resolvedRayUnit q) :=
        continuous_snd.fst.norm.continuousAt
      filter_upwards [hc.eventually (Iio_mem_nhds ha)] with z hz
      exact graph_band_patch_eq_inner D.a_lt (le_of_lt hz)
    rw [hev.eq_of_nhds] at hle
    rw [hev.fderiv_eq]
    exact h.radius_slope (h.subset hq) hy hv ha hle
  -- the sign of the primitive
  have hprim {q : RayR} (hq : q ∈ states) (hy : q.2.1 ≠ 0) {v : ℝ} (hv : |v| ≤ C₀)
      (hlt : ξ₀ < esc (resolvedRayUnit q)) :
      let d := fderiv ℝ P (resolvedRayUnit q)
        (torusRayVelocity L.k L.mom L.Ω δ (resolvedRayUnit q) v)
      (n₀ ≤ n (resolvedRayUnit q) → n₀ / 2 ≤ d + v) ∧
        (n (resolvedRayUnit q) ≤ -n₀ → d + v ≤ -(n₀ / 2)) := by
    have hξ : ‖q.2.1‖ ≤ b → ξ₀ < graphBandHyperbolicRadius (resolvedRayUnit q) := by
      intro hb
      rcases lt_or_ge ‖q.2.1‖ a with ha | ha
      · have e₁ : esc (resolvedRayUnit q) = graphBandHyperbolicRadius (resolvedRayUnit q) :=
          graph_band_patch_eq_inner D.a_lt ha.le
        rwa [e₁] at hlt
      · exact D.threshold.trans_le (vanishCloseHyperbolic_mono D.a_pos.le ha (hb.trans_lt D.b_lt))
    have hρ : ρ₁ < ‖q.2.1‖ := by
      by_contra! hle
      have h₁ := hξ (hle.trans (h.ρ₁_lt.le.trans D.a_lt.le))
      have h₂ : graphBandHyperbolicRadius (resolvedRayUnit q) ≤ vanishCloseHyperbolic ρ₁ :=
        vanishCloseHyperbolic_mono (norm_nonneg _) hle (h.ρ₁_lt.trans (D.a_lt.trans D.b_lt))
      linarith only [h₁, h₂, h.ρ₁_escape]
    have e₁ : n (resolvedRayUnit q) = graphBandPatch a b nc no (resolvedRayUnit q) :=
      (h.joined_eventuallyEq (x := resolvedRayUnit q) hρ).eq_of_nhds
    rw [e₁]
    exact D.primitive_slope_at (h.box q (h.subset hq)) hv h.lo_pos hy hξ (hPreg _ hy)
  exact ⟨
    { cosine := fun q ↦ n (resolvedRayUnit q)
      escape := fun q ↦ esc (resolvedRayUnit q)
      primitive := fun _ q ↦ P (resolvedRayUnit q)
      axis := {q | ‖q.2.1‖ < ρ₁ / 2}
      speed := fun _ _ ↦ 1
      n₀ := n₀
      γ := min 1 (min D.γ₀ (D.γ / 2 / α))
      c₄ := ξ₀
      escapeLower := 0
      primitiveBound := fun _ ↦ BP
      speedLower := 1
      coneError := e
      n₀_pos := D.n₀_pos
      γ_pos := lt_min one_pos (lt_min D.γ₀_pos (div_pos (half_pos D.γ_pos) D.α_pos))
      speedLower_pos := one_pos
      cone_narrow := h.narrow
      axis_open := isOpen_lt continuous_snd.fst.norm continuous_const
      axis_mem := fun q _ hy ↦ by
        change ‖q.2.1‖ < ρ₁ / 2
        rw [hy, norm_zero]
        exact half_pos h.ρ₁_pos
      cosine_cartesian := fun q hq hy ↦ by
        have hlt : ‖q.2.1‖ < ρ₁ / 2 := hq.2
        have hu : ‖q.2.2.2‖ = 1 := (h.subset hq.1).1.2.2
        have ha : ‖q.2.1‖ < a := (hlt.trans (half_lt_self h.ρ₁_pos)).trans h.ρ₁_lt
        have e₁ : n (resolvedRayUnit q) = rayGeomAxisCosine ρ₁ nc (resolvedRayUnit q) :=
          (h.joined_eventuallyEq_axis (x := resolvedRayUnit q) ha).eq_of_nhds
        have e₂ : rayGeomAxisCosine ρ₁ nc (resolvedRayUnit q) =
            graphBandCartesianCosine (resolvedRayUnit q) :=
          graph_band_patch_eq_inner (half_lt_self h.ρ₁_pos) hlt.le
        rw [e₁, e₂]
        change ⟪‖q.2.2.2‖⁻¹ • q.2.2.2, q.2.1⟫_ℝ / ‖q.2.1‖ = _
        rw [hu, inv_one, one_smul]
      velocity_cone := fun q hq v hv ↦ by
        have hlt : ‖q.2.1‖ < ρ₁ / 2 := hq.2
        refine ⟨le_rfl, ?_⟩
        rw [one_smul, mul_one]
        exact (h.axis q (h.subset hq.1) (hlt.le.trans (half_le_self h.ρ₁_pos.le))).1 v hv
      cosine_smooth := fun q hq hy ↦ hcomp (h.joined_regular (h.subset hq) hy)
      escape_smooth := fun q _ hy ↦ hcomp (he₁ (resolvedRayUnit q) hy)
      primitive_smooth := fun _ q _ hy ↦ hcomp (hPreg (resolvedRayUnit q) hy)
      escape_lower := fun q _ _ ↦ he₂ _
      primitive_bound := fun _ q hq _ _ _ ↦ hBP _ (h.subset hq).1.1 (h.subset hq).2.1
      cosine_slope := fun q hq hy v hv hn ↦ by
        rw [hdn hq hy v]
        exact h.joined_slope hq hy hv hn
      escape_slope := fun d q hq hy v hv hn hle ↦ by
        rw [hde hy v]
        obtain ⟨h₁, h₂⟩ := hesc hq hy hv hle
        cases d
        · have := h₂ (by linarith only [show n₀ ≤ -n (resolvedRayUnit q) from hn])
          change n₀ / 2 ≤ -_
          linarith only [this]
        · exact h₁ hn
      primitive_slope := fun d q hq hy v hv hn hlt ↦ by
        rw [hdP hy v]
        obtain ⟨h₁, h₂⟩ := hprim hq hy hv hlt
        cases d
        · have := h₂ (by linarith only [show n₀ ≤ -n (resolvedRayUnit q) from hn])
          change n₀ / 2 ≤ -(_ + v)
          linarith only [this]
        · exact h₁ hn }⟩

end RayGeomOrientData

end NLW
