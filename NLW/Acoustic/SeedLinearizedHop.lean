module

public import NLW.Acoustic.SeedLinearizedTransition
public import NLW.Acoustic.JoinedLinearShiftedRead
import NLW.Acoustic.JoinedLinearShiftedClosure
import NLW.Acoustic.SeedLinearizedLeading
import NLW.Acoustic.ShiftedSolvesActualLocal
import NLW.Radial.JetBox
import NLW.Radial.JoinedLinearDefsConjugate
import NLW.Radial.WaveActualCoefficientRadial
import all NLW.Acoustic.SeedTrialOpWaveShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The shifted linearization at the seed as a joined operator

Section 6.5. At the points with `κ > 1 - ε ^ (1/8) / 2` the shifted linearization at the seed `g_b +
α A + (α ε / 2) u`, for a smooth joined field `u`, with the damping `δ` and the shift `γ`, is the
joined operator `L + ∂_x (P₁ ∂_x) + E` with the small part `E = seedLinearizedOperator`. For `κ ≥ K`
this is the ball formula, for `κ < K` the outer formula. Both formulas are the linearization of the
same equation.
-/

public section

open Filter Finset Set
open scoped BigOperators ContDiff Topology

namespace NLW

open JoinedParams (hyperbolicRadius)

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Frame" => Option (Option (Fin 3))
local notation "stdBasis" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- The data of the seed for the identity: the radial profile, the background on the outer interval, the
regularity of the coefficients, the large coefficient `P₁`, the support of the correction `A` and the
lower bounds of the denominators at the seed. -/
structure SeedLinearizedHopData (m a M : ℕ) (q : JoinedParams) (g : ℝ → ℝ) (A P₁ : Smooth) (δ γ : ℝ)
    (u : Ball × Smooth) : Prop where
  profile : SeedTrialOpProfile q g
  far : SeedTrialOpFarAll (M + 1) q
  edge : q.ε ^ (1 / 8 : ℝ) < 3 / 20
  spread : SeedLinearizedSpread q A u.2 δ γ
  wave : SeedTrialOpWaveBase m a q A P₁
  support : ∀ w : Outer, 9 / 10 * q.K < 1 + q.ε * w.1 → (A : Outer → ℝ) w = 0
  ball : SeedTrialOpBallAdmissible q g (u.1 : Cell → ℝ)
  base : ∀ z, SeedTrialOpFarRegion q z → seedTrialOpFirstAt q A z none ≠ 0
  radial : ∀ z, SeedTrialOpFarRegion q z → seedTrialOpFirstAt q 0 z none ≠ 0
  numerator : ∀ z, SeedTrialOpFarRegion q z →
    1 / 2 ≤ q.ε⁻¹ ^ a * |(seedTrialOpInvOf (seedTrialOpFirstAt q (seedLinearizedBase q A u.2) z) 0).numerator
      q.α q.L (1 + q.ε * z.1)|
  slope : ∀ z, SeedTrialOpFarRegion q z →
    1 / 2 ≤ |(seedTrialOpInvOf (seedTrialOpFirstAt q (seedLinearizedBase q A u.2) z) 0).slope q.α|

section Local

variable {q : JoinedParams}

/-- The operator at a point depends only on the germ of the function. -/
private theorem hatApply_congr {F F' : Smooth} {w : Outer} (h : (F : Outer → ℝ) =ᶠ[𝓝 w] F') (k : Frame) :
    (seedTrialOpHatApply q k F : Outer → ℝ) =ᶠ[𝓝 w] seedTrialOpHatApply q k F' := by
  have h₁ (n : Frame) := joinedLinearDerivation_congr (q.outerField n) h
  filter_upwards [h, eventually_all.2 h₁] with v hv hv₁
  let ev : Smooth →ₐ[ℝ] ℝ :=
    (Pi.evalAlgHom ℝ (fun _ : Outer => ℝ) v).comp (joinedSmoothAlgebra Outer).val
  have e₀ : ev F = ev F' := hv
  have e₁ (n : Frame) : ev (q.outerField n F) = ev (q.outerField n F') := hv₁ n
  have hev (G : Smooth) : (G : Outer → ℝ) v = ev G := rfl
  refine (hev _).trans (Eq.trans ?_ (hev _).symm)
  simp only [seedTrialOpHatApply, map_add, map_sum, map_mul, e₀, e₁]

private theorem far_congr {A V F F' : Smooth} {w : Outer} (h : (F : Outer → ℝ) =ᶠ[𝓝 w] F') :
    seedLinearizedFar q A V F w = seedLinearizedFar q A V F' w := by
  have h₁ (k : Frame) := (hatApply_congr (q := q) h k).self_of_nhds
  have h₂ (k l : Frame) := (hatApply_congr (q := q) (hatApply_congr (q := q) h l) k).self_of_nhds
  simp only [seedLinearizedFar, h₁, h₂]

end Local

section Points

variable {q : JoinedParams} {y : Cell}

private theorem ne_zero (h : q.ballKappa y.2 < q.K) : y.2 ≠ 0 := by
  intro h₀
  have h₁ := q.three_mul_K_lt_ballKappa_zero
  rw [← h₀] at h₁
  linarith only [h₁, h, q.K_pos]

private theorem readPoint_height (y : Cell) : 1 + q.ε * (q.readPoint y).1 = q.ballKappa y.2 := by
  change 1 + q.ε * ((q.ballKappa y.2 - 1) / q.ε) = _
  rw [mul_div_cancel₀ _ q.eps_pos.ne', add_sub_cancel]

private theorem norm_readPoint (h : y.2 ≠ 0) : ‖(q.readPoint y).2.2‖ = 1 := by
  change ‖‖y.2‖⁻¹ • y.2‖ = 1
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]

private theorem region (h₁ : 17 / 20 < q.ballKappa y.2) (h₂ : q.ballKappa y.2 < q.K) :
    SeedTrialOpFarRegion q (q.readPoint y) :=
  ⟨norm_readPoint (ne_zero h₂), by rw [readPoint_height]; exact h₁.le, by
    rw [readPoint_height]
    exact h₂.le⟩

/-- In the overlap the two changes of variables agree. -/
private theorem readPoint_eq (h₁ : 9 / 10 * q.K < q.ballKappa y.2) (h₂ : q.ballKappa y.2 < 3 / 2 * q.K) :
    q.readPoint y = q.ballPoint y ∧ q.sourceFactorAt y.2 = q.sourceFactor (q.ballOuter y.2) := by
  have hK := q.K_pos
  have hx := q.xi_ballOuter (Y := y.2) (by linarith only [h₁, hK]) (by linarith only [h₂, hK])
  have hk : q.kappa (q.ballOuter y.2) = q.ballKappa y.2 := by
    rw [q.kappa_eq (by rw [q.one_add_eps_ballOuter]; linarith only [h₁, hK])
      (by rw [q.one_add_eps_ballOuter]; linarith only [h₂, hK]), q.one_add_eps_ballOuter]
  constructor
  · change (q.ballOuter y.2, y.1 - q.phaseAt (hyperbolicRadius y.2) • q.Ω, _) =
      (q.ballOuter y.2, y.1 - q.phaseAt (q.xi (q.ballOuter y.2)) • q.Ω, _)
    rw [hx]
  · change q.amplitudeAt (hyperbolicRadius y.2) * (q.ε ^ 2 / (4 * q.ballKappa y.2)) =
      q.amplitudeAt (q.xi (q.ballOuter y.2)) * (q.ε ^ 2 / (4 * q.kappa (q.ballOuter y.2)))
    rw [hx, hk]

end Points

/-- The two cutoffs of the operator form a partition of unity to the right of the left cutoff. -/
private theorem weight_add_blend {q : JoinedParams} {x : ℝ} (h : 1 - q.ε ^ (1 / 8 : ℝ) / 2 ≤ 1 + q.ε * x) :
    seedTrialOpFarWeight q x + seedTrialOpBlend q.K (1 + q.ε * x) = 1 := by
  rw [seedTrialOpFarWeight, waveActualLeft_eq_one q.eps_pos h]
  ring

namespace SeedLinearizedHopData

variable {m a M : ℕ} {q : JoinedParams} {g : ℝ → ℝ} {A P₁ : Smooth} {δ γ : ℝ} {u : q.fieldSpace}
  (H : SeedLinearizedHopData m a M q g A P₁ δ γ (u : Ball × Smooth)) {graph : Cell → ℝ} {y : Cell}

include H

/-- For `κ > 0.9 K` the graph is the one of the ball prescription. -/
private theorem graph_ball (hK : 9 / 10 * q.K < q.ballKappa y.2)
    (hgraph : ∀ᶠ y' in 𝓝 y, graph y' = hyperboloidReferenceHeight g y'.2 +
      q.α * (q.outerPull A : Cell → ℝ) y' + q.α * q.ε / 2 * q.readField (u : Ball × Smooth) y') :
    graph =ᶠ[𝓝 y] fun y' => hyperboloidReferenceHeight g y'.2 +
      q.α * q.ε / 2 * ((u : Ball × Smooth).1 : Cell → ℝ) y' := by
  have hc : ContinuousAt (fun y' : Cell => q.ballKappa y'.2) y :=
    (q.continuous_ballKappa.comp continuous_snd).continuousAt
  filter_upwards [hgraph, hc.eventually (lt_mem_nhds hK)] with y' h₃ h₄
  have h₅ : (q.outerPull A : Cell → ℝ) y' = 0 := by
    rw [q.outerPull_apply, H.support _ (by rw [readPoint_height]; linarith only [h₄, q.K_pos]), mul_zero]
  rw [h₃, h₅, q.readField_eq_readBall u.2, q.readBall_eq_ball u.2 h₄, mul_zero, add_zero]

section OuterPoints

variable (h₁ : 1 - q.ε ^ (1 / 8 : ℝ) / 2 < q.ballKappa y.2) (h₂ : q.ballKappa y.2 < q.K)

include h₁

private theorem lower : 17 / 20 < q.ballKappa y.2 := by linarith only [h₁, H.edge]

include h₂

private theorem height : SeedLinearizedHeight q (q.ballKappa y.2) := ⟨H.lower h₁, h₂⟩

/-- For `κ < K` the graph is the one of the outer prescription. -/
private theorem graph_outer (hgraph : ∀ᶠ y' in 𝓝 y, graph y' = hyperboloidReferenceHeight g y'.2 +
      q.α * (q.outerPull A : Cell → ℝ) y' + q.α * q.ε / 2 * q.readField (u : Ball × Smooth) y') :
    ∀ᶠ y' in 𝓝 y, graph y' = hyperboloidReferenceHeight g y'.2 +
      q.α * (seedLinearizedBase q A (u : Ball × Smooth).2 : Outer → ℝ) (q.readPoint y') := by
  have hc : ContinuousAt (fun y' : Cell => q.ballKappa y'.2) y :=
    (q.continuous_ballKappa.comp continuous_snd).continuousAt
  filter_upwards [hgraph, hc.eventually (lt_mem_nhds (H.lower h₁)), hc.eventually (gt_mem_nhds h₂)]
    with y' h₃ h₄ h₅
  have hD : (seedTrialOpDampField q : Outer → ℝ) (q.readPoint y') =
      (q.amplitudeAt (hyperbolicRadius y'.2))⁻¹ := by
    refine (coe_seedTrialOpRadialOf (contDiff_seedTrialOpFarDamp H.far) _).trans ?_
    refine (seedTrialOpFarDamp_eq H.far h₄ h₅.le).trans ?_
    rw [show radialXi q.α q.L (q.ballKappa y'.2) = hyperbolicRadius y'.2 from
      radialXi_radialKappa q.alpha_pos q.L_pos _]
  have hR : q.readField (u : Ball × Smooth) y' = (q.amplitudeAt (hyperbolicRadius y'.2))⁻¹ *
      ((u : Ball × Smooth).2 : Outer → ℝ) (q.readPoint y') := by
    rw [JoinedParams.readField, ite_eq_right (not_le.2 h₅)]
  rw [h₃, hR, q.outerPull_eq A (by linarith only [h₅, q.K_pos])]
  change _ = _ + q.α * ((A : Outer → ℝ) _ + q.ε / 2 * ((seedTrialOpDampField q : Outer → ℝ) _ *
    ((u : Ball × Smooth).2 : Outer → ℝ) _))
  rw [hD]
  ring

/-- The part on the ball in the outer variables. -/
private theorem ballPart_outer (z : q.fieldSpace)
    (hgraph : ∀ᶠ y' in 𝓝 y, graph y' = hyperboloidReferenceHeight g y'.2 +
      q.α * (q.outerPull A : Cell → ℝ) y' + q.α * q.ε / 2 * q.readField (u : Ball × Smooth) y')
    (hS : q.sourceFactorAt y.2 * shiftedInteriorChartOperator q.α δ γ (q.ε⁻¹ • q.Ω) stdBasis
        (fun η => graphTrialBallSlowSlice (q.ε⁻¹ • q.Ω) η graph) (q.readOuter (z : Ball × Smooth).2) y =
      seedLinearizedFarShift q δ γ (seedLinearizedBase q A (u : Ball × Smooth).2) (z : Ball × Smooth).2
        (q.readPoint y)) :
    (q.smallOuter (seedLinearizedBallPart q g (u : Ball × Smooth).1 δ γ)
        (z : Ball × Smooth).2 : Outer → ℝ) (q.readPoint y) = seedTrialOpBlend q.K (q.ballKappa y.2) *
      (seedLinearizedFarShift q δ γ (seedLinearizedBase q A (u : Ball × Smooth).2) (z : Ball × Smooth).2
        (q.readPoint y) - seedLinearizedFar q 0 0 (z : Ball × Smooth).2 (q.readPoint y)) := by
  have hK := q.K_pos
  have hv := joinedSmoothAlgebra_contDiff (u : Ball × Smooth).1
  have hy := ne_zero h₂
  set w := q.readPoint y with hw
  have hκ : 1 + q.ε * w.1 = q.ballKappa y.2 := readPoint_height y
  rcases le_or_gt (q.ballKappa y.2) (9 / 10 * q.K) with h | h
  · -- the coefficients vanish
    rw [seedTrialOpBlend_eq_zero hK (by linarith only [h, hK]), zero_mul]
    by_cases hc : w.1 ∈ q.clampInterval
    · obtain ⟨c₂, c₁, c₀⟩ := coe_seedLinearizedChange δ γ H.profile hv H.ball
      have hk : q.ballKappa (q.outerPoint w).2 = q.ballKappa y.2 := by
        change q.ballKappa (q.radius w.1 • w.2.2) = _
        rw [q.ballKappa_radius_smul w.1 (norm_readPoint hy)]
        rw [q.mem_clampInterval] at hc
        rw [q.kappa_eq hc.1.le hc.2.le, hκ]
      have hb : seedTrialOpBlend q.K (q.ballKappa (q.outerPoint w).2) = 0 :=
        seedTrialOpBlend_eq_zero hK (by rw [hk]; linarith only [h, hK])
      let ev : Smooth →ₐ[ℝ] ℝ :=
        (Pi.evalAlgHom ℝ (fun _ : Outer => ℝ) w).comp (joinedSmoothAlgebra Outer).val
      have p₂ (k l : Option (Fin 3)) : ev (seedTrialOpPull q (seedTrialOpBallCut q
          (seedLinearizedChange₂ q g (u : Ball × Smooth).1 k l))) = 0 :=
        (congrFun (c₂ k l) (q.outerPoint w)).trans (by rw [hb, zero_mul])
      have p₁ (k : Option (Fin 3)) : ev (seedTrialOpPull q (seedTrialOpBallCut q
          (seedLinearizedChange₁ q g (u : Ball × Smooth).1 δ γ k))) = 0 :=
        (congrFun (c₁ k) (q.outerPoint w)).trans (by rw [hb, zero_mul])
      have p₀ : ev (seedTrialOpPull q (seedTrialOpBallCut q
          (seedLinearizedChange₀ q g (u : Ball × Smooth).1 δ γ))) = 0 :=
        (congrFun c₀ (q.outerPoint w)).trans (by rw [hb, zero_mul])
      refine smallOuter_eq_zero_of_coefficients q ⟨fun n p => ?_, fun p => ?_, ?_⟩ _
      · change ev (seedTrialOpTransferC₂ q _ n p) = 0
        simp only [seedTrialOpTransferC₂, map_mul, map_sum, p₂, zero_mul, sum_const_zero, mul_zero]
      · change ev (seedTrialOpTransferC₁ q _ _ p) = 0
        simp only [seedTrialOpTransferC₁, map_mul, map_add, map_sum, p₂, p₁, zero_mul, sum_const_zero,
          add_zero, mul_zero]
      · change ev (seedTrialOpTransferC₀ q _ _ _) = 0
        simp only [seedTrialOpTransferC₀, map_mul, map_add, map_sum, p₂, p₁, p₀, zero_mul, sum_const_zero,
          add_zero, mul_zero]
    · have h₃ := seedTrialOpJoined_eq_zero (q := q)
        (b₂ := fun k l => seedTrialOpBallCut q
          (seedLinearizedChange₂ q g (u : Ball × Smooth).1 k l))
        (b₁ := fun k => seedTrialOpBallCut q
          (seedLinearizedChange₁ q g (u : Ball × Smooth).1 δ γ k))
        (b₀ := seedTrialOpBallCut q (seedLinearizedChange₀ q g (u : Ball × Smooth).1 δ γ))
      exact smallOuter_eq_zero_of_coefficients q ⟨fun n p => h₃.1 n p w hc, fun p => h₃.2.1 p w hc,
        h₃.2.2 w hc⟩ _
  · -- the change of representation
    have h₃ : q.ballKappa y.2 < 3 / 2 * q.K := by linarith only [h₂, hK]
    obtain ⟨hpt, hsf⟩ := readPoint_eq h h₃
    have hov : w.1 ∈ q.overlap := q.mem_overlap.2 (by rw [hκ]; exact ⟨h, h₃⟩)
    have hcl := q.overlap_subset_clampInterval hov
    have hF := q.fieldSpace_eventuallyEq z hov
    have hout : q.outerPoint w = y := by rw [hw, hpt, q.outerPoint_ballPoint h h₃]
    have hsrc (f : Ball) : (q.sourceTransition f : Outer → ℝ) w = q.sourceFactorAt y.2 * (f : Cell → ℝ) y := by
      change q.sourceFactor (q.ballOuter y.2) * (f : Cell → ℝ) (q.outerPoint w) = _
      rw [hout, hsf]
    have hcut : (seedTrialOpTransferCut q : Outer → ℝ) w = 1 := by
      refine joinedLinearBand_eq_one ?_ ?_
      · rw [le_div_iff₀ hK, hκ]
        linarith only [h]
      · rw [div_le_iff₀ hK, hκ]
        linarith only [h₂, hK]
    have hL : seedLinearizedFar q 0 0 (z : Ball × Smooth).2 w =
        q.sourceFactorAt y.2 * (q.ballOperator (z : Ball × Smooth).1 : Cell → ℝ) y := by
      rw [far_congr hF, seedLinearizedFar_zero H.far (by rw [hκ]; exact H.lower h₁) (by rw [hκ]; exact h₂) 0 0,
        q.outer_transition 0 0 _ hcl (norm_readPoint hy), hsrc]
    have hf : (q.readOuter (z : Ball × Smooth).2 : Cell → ℝ) =ᶠ[𝓝 y] ((z : Ball × Smooth).1 : Cell → ℝ) := by
      have hc : ContinuousAt (fun y' : Cell => q.ballKappa y'.2) y :=
        (q.continuous_ballKappa.comp continuous_snd).continuousAt
      filter_upwards [hc.eventually (lt_mem_nhds h), hc.eventually (gt_mem_nhds h₃)] with y' h₄ h₅
      exact q.readOuter_eq_ball z.2 h₄ h₅
    have hval := (q.smallOuter_congr (seedLinearizedBallPart q g (u : Ball × Smooth).1 δ γ)
      hF).self_of_nhds
    rw [hval, smallOuter_eq_seedTrialOpApply]
    refine (seedTrialOpTransfer_apply _ _ _ (z : Ball × Smooth).1 hcl (norm_readPoint hy)).trans ?_
    rw [hcut, one_mul, hsrc, hL, ← hS]
    have hb := smallBall_seedLinearizedBallPart δ γ H.profile hv H.ball (z : Ball × Smooth).1 h
    rw [smallBall_eq_seedTrialOpApply] at hb
    refine (congrArg (q.sourceFactorAt y.2 * ·) hb).trans ?_
    rw [shiftedInteriorChartOperator_congr hf,
      shiftedInteriorChartOperator_graph_congr (H.graph_ball h hgraph)]
    ring

/-- The identity for `κ < K`. -/
private theorem readSource_outer (z : q.fieldSpace)
    (hgraph : ∀ᶠ y' in 𝓝 y, graph y' = hyperboloidReferenceHeight g y'.2 +
      q.α * (q.outerPull A : Cell → ℝ) y' + q.α * q.ε / 2 * q.readField (u : Ball × Smooth) y') :
    q.readSource (q.smoothOperator P₁ (seedLinearizedOperator q g A P₁ δ γ (u : Ball × Smooth)) 0 0 z) y =
      shiftedInteriorChartOperator q.α δ γ (q.ε⁻¹ • q.Ω) stdBasis
        (fun η => graphTrialBallSlowSlice (q.ε⁻¹ • q.Ω) η graph) (q.readField (z : Ball × Smooth)) y := by
  have hK := q.K_pos
  have hy := ne_zero h₂
  have hreg := region (H.lower h₁) h₂
  have hht := H.height h₁ h₂
  set w := q.readPoint y with hw
  set F := (z : Ball × Smooth).2 with hF
  set V := (u : Ball × Smooth).2 with hV
  have hκ : 1 + q.ε * w.1 = q.ballKappa y.2 := readPoint_height y
  have hn : ‖w.2.2‖ = 1 := hreg.norm
  have hN₀ := H.numerator w hreg
  rw [hκ] at hN₀
  have hN : (seedTrialOpInvOf (seedTrialOpFirstAt q (seedLinearizedBase q A V) w) 0).numerator q.α q.L
      (q.ballKappa y.2) ≠ 0 := fun h => by
    rw [h, abs_zero, mul_zero] at hN₀
    norm_num at hN₀
  have hw₀ : (seedTrialOpInvOf (seedTrialOpFirstAt q (seedLinearizedBase q A V) w) 0).slope q.α ≠ 0 := fun h => by
    have h₃ := H.slope w hreg
    rw [h, abs_zero] at h₃
    norm_num at h₃
  have hS := seedLinearized_shifted_outer H.profile H.far stdBasis δ γ (F := F) hht
    (H.graph_outer h₁ h₂ hgraph) hN hw₀
  -- the leading part
  have hcont : ContinuousAt (fun x : ℝ => 1 + q.ε * x) w.1 := by fun_prop
  have hlead : SeedLinearizedLeadingAt q A w := by
    refine ⟨hn, ?_, H.base w hreg, H.radial w hreg⟩
    rcases lt_or_ge (q.ballKappa y.2) (91 / 100 * q.K) with h | h
    · refine Or.inl ?_
      filter_upwards [hcont.eventually (lt_mem_nhds (hκ ▸ h₁)), hcont.eventually (gt_mem_nhds (hκ ▸ h))]
        with x h₃ h₄
      exact seedTrialOpFarWeight_eq_one h₃.le h₄.le
    · refine Or.inr ?_
      have h₃ : 9 / 10 * q.K < 1 + q.ε * w.1 := by rw [hκ]; linarith only [h, hK]
      have hc : Continuous fun v : Outer => 1 + q.ε * v.1 := by fun_prop
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h₃)] with v hv
      exact H.support v hv
  have hE := smallOuter_seedTrialOpFarE_eq hlead H.spread.gap H.spread.rate H.spread.second H.spread.first F
  -- the correction
  have hC : (q.smallOuter (seedLinearizedFarCorr q A V δ γ) F : Outer → ℝ) w =
      seedTrialOpFarWeight q w.1 * (seedLinearizedFarShift q δ γ (seedLinearizedBase q A V) F w -
        seedLinearizedFar q A V F w) := by
    let ev : Smooth →ₐ[ℝ] ℝ :=
      (Pi.evalAlgHom ℝ (fun _ : Outer => ℝ) w).comp (joinedSmoothAlgebra Outer).val
    have e₁ (k : Frame) : ev (seedTrialOpSpread (seedTrialOpFarWeight q) (seedLinearizedCorr₁ q A V δ γ k)) =
        seedTrialOpFarWeight q w.1 * seedLinearizedCorr₁ q A V δ γ k w := (H.spread.corr₁ k).apply hn
    have e₀ : ev (seedTrialOpSpread (seedTrialOpFarWeight q) (seedLinearizedCorr₀ q A V δ γ)) =
        seedTrialOpFarWeight q w.1 * seedLinearizedCorr₀ q A V δ γ w := H.spread.corr₀.apply hn
    have hev (G : Smooth) : (G : Outer → ℝ) w = ev G := rfl
    rw [smallOuter_seedLinearizedFarCorr, seedLinearizedFarShift_eq]
    refine (hev _).trans ?_
    simp only [map_add, map_sum, map_mul, e₁, e₀, mul_assoc, ← mul_sum]
    change _ * ∑ k, _ * (seedTrialOpHatApply q k F : Outer → ℝ) w + _ * (_ * (F : Outer → ℝ) w) = _
    ring
  -- the change of the large coefficient
  have hP : (q.smallOuter (seedTrialOpWaveShift q A P₁) F : Outer → ℝ) w =
      (q.outerField none (seedTrialOpWave q A * q.outerField none F) : Outer → ℝ) w -
        (joinedSmoothRadial (P₁ * joinedSmoothRadial F) : Outer → ℝ) w := by
    rw [smallOuter_seedTrialOpWaveShift]
    have h₃ := hasDerivAt_joinedSmoothRadial (seedTrialOpWaveGap q A P₁ * joinedSmoothRadial F) w.1 w.2
    have h₄ := (hasDerivAt_joinedSmoothRadial (seedTrialOpWave q A * joinedSmoothRadial F) w.1 w.2).sub
      (hasDerivAt_joinedSmoothRadial (P₁ * joinedSmoothRadial F) w.1 w.2)
    refine h₃.unique (h₄.congr_of_eventuallyEq (Eventually.of_forall fun x => ?_))
    change (seedTrialOpWaveGap q A P₁ : Outer → ℝ) (x, w.2) * _ = _
    rw [seedTrialOpWaveGap_apply H.spread.gap H.wave H.edge (w := (x, w.2)) hn, sub_mul]
    rfl
  have hB := H.ballPart_outer h₁ h₂ z hgraph hS
  have hright : w.1 ≤ q.right := by
    change (q.ballKappa y.2 - 1) / q.ε ≤ (q.K - 1) / q.ε
    exact div_le_div_of_nonneg_right (by linarith only [h₂]) q.eps_pos.le
  have hsum : (q.smallOuter (seedLinearizedOperator q g A P₁ δ γ (u : Ball × Smooth)) F : Outer → ℝ) w =
      seedLinearizedFarShift q δ γ (seedLinearizedBase q A V) F w - seedLinearizedFar q 0 0 F w -
        (joinedSmoothRadial (P₁ * joinedSmoothRadial F) : Outer → ℝ) w := by
    rw [seedLinearizedOperator, seedLinearized_smallOuter_add, seedLinearized_smallOuter_add,
      seedLinearized_smallOuter_add]
    change ((q.smallOuter _ F : Outer → ℝ) w + (q.smallOuter _ F : Outer → ℝ) w) +
      ((q.smallOuter _ F : Outer → ℝ) w + (q.smallOuter _ F : Outer → ℝ) w) = _
    rw [hE, hC, hP, hB]
    have h₃ := weight_add_blend (q := q) (x := w.1) (by rw [hκ]; exact h₁.le)
    rw [hκ] at h₃
    rw [eq_sub_of_add_eq h₃]
    ring
  have hzero := seedLinearizedFar_zero H.far (z := w) (by rw [hκ]; exact hht.lower)
    (by rw [hκ]; exact hht.upper) P₁ 0 F
  rw [JoinedParams.readSource, ite_eq_right (not_le.2 h₂), q.lineOperator_outer _ P₁ z hright hn]
  have hval : ((((q.calculus P₁ 0).L F + joinedSmoothRadial (P₁ * joinedSmoothRadial F) +
      q.smallOuter (seedLinearizedOperator q g A P₁ δ γ (u : Ball × Smooth)) F : Smooth)) : Outer → ℝ) w =
        q.sourceFactorAt y.2 * shiftedInteriorChartOperator q.α δ γ (q.ε⁻¹ • q.Ω) stdBasis
          (fun η => graphTrialBallSlowSlice (q.ε⁻¹ • q.Ω) η graph) (q.readOuter F) y := by
    rw [hS]
    change ((q.calculus P₁ 0).L F : Outer → ℝ) w + _ + (q.smallOuter _ F : Outer → ℝ) w = _
    rw [hsum, ← hzero]
    ring
  rw [hval, inv_mul_cancel_left₀ (q.sourceFactorAt_pos _).ne']
  refine shiftedInteriorChartOperator_congr ?_
  have hc : ContinuousAt (fun y' : Cell => q.ballKappa y'.2) y :=
    (q.continuous_ballKappa.comp continuous_snd).continuousAt
  filter_upwards [hc.eventually (gt_mem_nhds h₂)] with y' h₃
  rw [q.readField_eq_readBall z.2, q.readBall_eq_outer _ (by linarith only [h₃, hK])]

end OuterPoints

/-- The identity for `κ ≥ K`. -/
private theorem readSource_ball (h : q.K ≤ q.ballKappa y.2) (z : q.fieldSpace)
    (hgraph : ∀ᶠ y' in 𝓝 y, graph y' = hyperboloidReferenceHeight g y'.2 +
      q.α * (q.outerPull A : Cell → ℝ) y' + q.α * q.ε / 2 * q.readField (u : Ball × Smooth) y') :
    q.readSource (q.smoothOperator P₁ (seedLinearizedOperator q g A P₁ δ γ (u : Ball × Smooth)) 0 0 z) y =
      shiftedInteriorChartOperator q.α δ γ (q.ε⁻¹ • q.Ω) stdBasis
        (fun η => graphTrialBallSlowSlice (q.ε⁻¹ • q.Ω) η graph) (q.readField (z : Ball × Smooth)) y := by
  have hK := q.K_pos
  have h₁ : 9 / 10 * q.K < q.ballKappa y.2 := by linarith only [h, hK]
  have hv := joinedSmoothAlgebra_contDiff (u : Ball × Smooth).1
  have h₀ (E : JoinedSmallOperator) (hE : E.BallForall (· = 0)) (f : Ball) : q.smallBall E f = 0 := by
    rw [q.smallBall_apply]
    simp only [hE.1 _ _, hE.2.1 _, hE.2.2, zero_mul, sum_const_zero, add_zero]
  have hsum : q.smallBall (seedLinearizedOperator q g A P₁ δ γ (u : Ball × Smooth)) (z : Ball × Smooth).1 =
      q.smallBall (seedLinearizedBallPart q g (u : Ball × Smooth).1 δ γ)
        (z : Ball × Smooth).1 := by
    rw [seedLinearizedOperator, seedLinearized_smallBall_add, seedLinearized_smallBall_add,
      seedLinearized_smallBall_add, h₀ _ ⟨fun _ _ => rfl, fun _ => rfl, rfl⟩,
      h₀ _ ⟨fun _ _ => rfl, fun _ => rfl, rfl⟩, h₀ _ ⟨fun _ _ => rfl, fun _ => rfl, rfl⟩, zero_add, zero_add,
      zero_add]
  rw [JoinedParams.readSource, ite_eq_left h,
    q.lineOperator_ball (seedLinearizedOperator_transition H.spread H.wave) P₁ z h, hsum]
  change (q.ballOperator (z : Ball × Smooth).1 : Cell → ℝ) y + (q.smallBall _ _ : Cell → ℝ) y = _
  rw [smallBall_seedLinearizedBallPart δ γ H.profile hv H.ball (z : Ball × Smooth).1 h₁,
    seedTrialOpBlend_eq_one hK (by linarith only [h, hK]), one_mul, add_sub_cancel,
    ← shiftedInteriorChartOperator_graph_congr (H.graph_ball h₁ hgraph)]
  refine shiftedInteriorChartOperator_congr ?_
  have hc : ContinuousAt (fun y' : Cell => q.ballKappa y'.2) y :=
    (q.continuous_ballKappa.comp continuous_snd).continuousAt
  filter_upwards [hc.eventually (lt_mem_nhds h₁)] with y' h₃
  rw [q.readField_eq_readBall z.2, q.readBall_eq_ball z.2 h₃]

/-- Section 6.5: the shifted linearization at the seed is the joined operator with the large
coefficient `P₁` and the small part `seedLinearizedOperator`, at every point with `κ > 1 - ε ^ (1/8)
/ 2`, for every smooth joined field `z`. Near the point the graph is `g_b + α A + (α ε / 2) u` with
a smooth joined field `u`. For `κ ≥ K` the condition `LineTransition`, proved in
`seedLinearizedOperator_transition`, is used. No equation is assumed for the graph. -/
theorem readSource_eq (h₁ : 1 - q.ε ^ (1 / 8 : ℝ) / 2 < q.ballKappa y.2) (z : q.fieldSpace)
    (hgraph : ∀ᶠ y' in 𝓝 y, graph y' = hyperboloidReferenceHeight g y'.2 +
      q.α * (q.outerPull A : Cell → ℝ) y' + q.α * q.ε / 2 * q.readField (u : Ball × Smooth) y') :
    q.readSource (q.smoothOperator P₁ (seedLinearizedOperator q g A P₁ δ γ (u : Ball × Smooth)) 0 0 z) y =
      shiftedInteriorChartOperator q.α δ γ (q.ε⁻¹ • q.Ω) stdBasis
        (fun η => graphTrialBallSlowSlice (q.ε⁻¹ • q.Ω) η graph) (q.readField (z : Ball × Smooth)) y := by
  rcases le_or_gt q.K (q.ballKappa y.2) with h | h
  · exact H.readSource_ball h z hgraph
  · exact H.readSource_outer h₁ h z hgraph

end SeedLinearizedHopData

end NLW
