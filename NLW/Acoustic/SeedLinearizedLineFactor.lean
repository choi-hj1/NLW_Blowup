module

public import NLW.Acoustic.JoinedLinearLineReadback
public import NLW.Acoustic.SeedLinearizedLineJets
public import NLW.Acoustic.SeedTrialOpBallPart
import NLW.Acoustic.JoinedLinearLineTorus
import NLW.Acoustic.SeedTrialOpChart
import NLW.Radial.DirectionalLinearBallNorm
import NLW.Radial.JoinedLinearBallActual
import NLW.Radial.JoinedLinearDefsTame
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The factor between the two forms of the linearization

Section 6.5 and (5.10). At a point where a smooth graph solves the undamped equation and `W`, `w`
are positive, the linearization in the hyperboloidal coordinates is `W / w` times the linearization
in the physical coordinates (`seedLinearized_lineEval_true` in `SeedLinearizedLineTrue`). Here, for
a smooth graph on the ball, a smooth periodic function of the physical point is constructed which is
`W / w` for `|y|² ≤ a`, where `w ≥ d`, and one for `|y|² ≥ b`. It has a positive lower bound under
`d ≤ W` and `d ≤ w ≤ D`, and its derivatives are bounded uniformly for a sequence of graphs with
bounded derivatives.
-/

public section

open Filter Finset Set
open scoped ContDiff Topology

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "stdBasis" => EuclideanSpace.basisFun (Fin 3) ℝ

section Inverse

/-- A smooth function of one variable which is `1 / s` for `s ≥ d`. -/
private noncomputable def safeInv (d s : ℝ) : ℝ := Real.smoothTransition (2 * s / d - 1) / s

private theorem contDiff_safeInv {d : ℝ} (hd : 0 < d) : ContDiff ℝ ∞ (safeInv d) :=
  contDiff_iff_contDiffAt.2 fun s => by
    have hc : ContDiff ℝ ∞ fun s : ℝ => Real.smoothTransition (2 * s / d - 1) :=
      Real.smoothTransition.contDiff.comp (((contDiff_const.mul contDiff_id).div_const d).sub contDiff_const)
    by_cases hs : s = 0
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have h : s < d / 2 := by rw [hs]; exact half_pos hd
      filter_upwards [gt_mem_nhds h] with t ht
      have h₁ : 2 * t / d - 1 ≤ 0 := by
        rw [sub_nonpos, div_le_one hd]
        linarith only [ht]
      rw [safeInv, Real.smoothTransition.zero_of_nonpos h₁, zero_div]
    · exact hc.contDiffAt.div contDiffAt_id hs

private theorem safeInv_eq {d s : ℝ} (hd : 0 < d) (hs : d ≤ s) : safeInv d s = s⁻¹ := by
  have h₁ : 1 ≤ 2 * s / d - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ hd]
    linarith only [hs]
  rw [safeInv, Real.smoothTransition.one_of_one_le h₁, one_div]

end Inverse

section Jets

variable (q : JoinedParams)

/-- The spacelike factor `W = 1 - |∇g|²` of a smooth graph, as a smooth function on the ball. -/
@[expose] noncomputable def seedLinearizedSpacelike (G : Ball) : Ball :=
  1 + (-1 : ℝ) • ∑ i : Fin 3, q.ballField (some i) G * q.ballField (some i) G

/-- The slope `w = 1 + ∂_τ g` of a smooth graph, as a smooth function on the ball. -/
@[expose] noncomputable def seedLinearizedSlope (G : Ball) : Ball := 1 + q.ballField none G

theorem seedLinearizedSpacelike_apply (G : Ball) (y : Cell) : (seedLinearizedSpacelike q G : Cell → ℝ) y =
    seedSpacelike (seedTrialOpBallFirst q.ε q.Ω stdBasis (G : Cell → ℝ) y) := by
  have h := acousticInteriorCartesianFirst_seedInputsOrbit stdBasis q.ε q.Ω
    ((joinedSmoothAlgebra_contDiff G).of_le (by simp)) y
  let ev : Ball →ₐ[ℝ] ℝ := (Pi.evalAlgHom ℝ (fun _ : Cell => ℝ) y).comp (joinedSmoothAlgebra Cell).val
  have h₁ (i : Fin 3) : ev (q.ballField (some i) G) =
      fderiv ℝ (G : Cell → ℝ) y (0, interiorHyperbolicFrameMap y.2 (stdBasis i)) :=
    congrFun (coe_ballField q (some i) G) y
  change ev (seedLinearizedSpacelike q G) = _
  rw [seedTrialOpBallFirst, h, seedLinearizedSpacelike, map_add, map_one, map_smul, map_sum, seedSpacelike,
    smul_eq_mul, neg_one_mul, sub_eq_add_neg]
  refine congrArg (fun x => 1 + -x) (sum_congr rfl fun i _ => ?_)
  rw [map_mul, h₁, sq]

theorem seedLinearizedSlope_apply (G : Ball) (y : Cell) : (seedLinearizedSlope q G : Cell → ℝ) y =
    seedSlope (seedTrialOpBallFirst q.ε q.Ω stdBasis (G : Cell → ℝ) y) := by
  have h := acousticInteriorCartesianFirst_seedInputsOrbit stdBasis q.ε q.Ω
    ((joinedSmoothAlgebra_contDiff G).of_le (by simp)) y
  rw [seedTrialOpBallFirst, h]
  exact congrArg (1 + ·) (congrFun (coe_ballField q none G) y)

theorem seedLinearizedSpacelike_periodic {G : Ball} (hG : G ∈ joinedLinearBallPeriodic) :
    seedLinearizedSpacelike q G ∈ joinedLinearBallPeriodic :=
  add_mem (one_mem _) (Subalgebra.smul_mem _ (sum_mem fun _ _ =>
    mul_mem (q.ballField_mem_periodic _ hG) (q.ballField_mem_periodic _ hG)) _)

theorem seedLinearizedSlope_periodic {G : Ball} (hG : G ∈ joinedLinearBallPeriodic) :
    seedLinearizedSlope q G ∈ joinedLinearBallPeriodic := add_mem (one_mem _) (q.ballField_mem_periodic _ hG)

/-- The quotient `W / w` of a smooth graph where `w ≥ d`, as a smooth function on the ball. -/
private noncomputable def quotient (d : ℝ) (hd : 0 < d) (G : Ball) : Ball :=
  seedLinearizedSpacelike q G * seedLinearizedComp (safeInv d) (contDiff_safeInv hd) (seedLinearizedSlope q G)

end Jets

section Factor

variable (q : JoinedParams) {a b d : ℝ} (hab : a < b) (hb : b < 1) (hd : 0 < d)

/-- The cutoff in the physical coordinates. -/
private noncomputable def cut (_hab : a < b) : Ball :=
  ⟨fun p => lineRadialCut a b p.2, mem_joinedSmoothAlgebra (contDiff_lineRadialCut.comp contDiff_snd)⟩

/-- The factor of the linearization at a smooth graph in the physical coordinates: it is `W / w` for `|y|² ≤ a`, if
`w ≥ d` there, and one for `|y|² ≥ b`. -/
noncomputable def seedLinearizedFactor (G : Ball) : Ball :=
  lineReadBall a b hab hb (quotient q d hd G) + (1 + (-1 : ℝ) • cut hab)

private theorem factor_apply (G : Ball) (p : Cell) : (seedLinearizedFactor q hab hb hd G : Cell → ℝ) p =
    lineRadialCut a b p.2 * (quotient q d hd G : Cell → ℝ) (lineBallInverse p) +
      (1 - lineRadialCut a b p.2) := by
  change lineRadialCut a b p.2 * _ + (1 + -1 * lineRadialCut a b p.2) = _
  ring

private theorem quotient_apply {G : Ball} {y : Cell} (h : d ≤ (seedLinearizedSlope q G : Cell → ℝ) y) :
    (quotient q d hd G : Cell → ℝ) y = (seedLinearizedSpacelike q G : Cell → ℝ) y /
      (seedLinearizedSlope q G : Cell → ℝ) y := by
  change _ * safeInv d ((seedLinearizedSlope q G : Cell → ℝ) y) = _
  rw [safeInv_eq hd h, div_eq_mul_inv]

theorem seedLinearizedFactor_eq {G : Ball} {p : Cell} (hp : ‖p.2‖ ^ 2 ≤ a)
    (h : d ≤ (seedLinearizedSlope q G : Cell → ℝ) (lineBallInverse p)) :
    (seedLinearizedFactor q hab hb hd G : Cell → ℝ) p =
      (seedLinearizedSpacelike q G : Cell → ℝ) (lineBallInverse p) /
        (seedLinearizedSlope q G : Cell → ℝ) (lineBallInverse p) := by
  rw [factor_apply, lineRadialCut_eq_one hab hp, one_mul, sub_self, add_zero, quotient_apply q hd h]

theorem seedLinearizedFactor_periodic {G : Ball} (hG : G ∈ joinedLinearBallPeriodic) :
    seedLinearizedFactor q hab hb hd G ∈ joinedLinearBallPeriodic := fun i p => by
  have hq : quotient q d hd G ∈ joinedLinearBallPeriodic :=
    mul_mem (seedLinearizedSpacelike_periodic q hG) fun i y =>
      congrArg (safeInv d) (seedLinearizedSlope_periodic q hG i y)
  have h₁ : (p + joinedLinearTorusUnit i).2 = p.2 := add_zero _
  have h₂ : lineBallInverse (p + joinedLinearTorusUnit i) = lineBallInverse p + joinedLinearTorusUnit i := by
    refine Prod.ext rfl ?_
    change (Real.sqrt (1 - ‖(p + joinedLinearTorusUnit i).2‖ ^ 2))⁻¹ • (p + joinedLinearTorusUnit i).2 = _ + 0
    rw [h₁, add_zero]
    rfl
  rw [factor_apply, factor_apply, h₁, h₂, hq i]

/-- The factor has a positive lower bound, if `W ≥ d` and `d ≤ w ≤ D` at the points of the ball with `|y|² < b`. -/
theorem seedLinearizedFactor_lower {G : Ball} {D : ℝ} (hD : d ≤ D)
    (h : ∀ p : Cell, ‖p.2‖ ^ 2 < b → d ≤ (seedLinearizedSpacelike q G : Cell → ℝ) (lineBallInverse p) ∧
      d ≤ (seedLinearizedSlope q G : Cell → ℝ) (lineBallInverse p) ∧
        (seedLinearizedSlope q G : Cell → ℝ) (lineBallInverse p) ≤ D) (p : Cell) :
    min 1 (d / D) ≤ (seedLinearizedFactor q hab hb hd G : Cell → ℝ) p := by
  have hD₀ : 0 < D := hd.trans_le hD
  rw [factor_apply]
  by_cases hp : ‖p.2‖ ^ 2 < b
  · obtain ⟨h₁, h₂, h₃⟩ := h p hp
    have hχ₀ : 0 ≤ lineRadialCut a b p.2 := Real.smoothTransition.nonneg _
    have hχ₁ : lineRadialCut a b p.2 ≤ 1 := Real.smoothTransition.le_one _
    have h₄ : d / D ≤ (quotient q d hd G : Cell → ℝ) (lineBallInverse p) := by
      rw [quotient_apply q hd h₂]
      exact div_le_div₀ (hd.le.trans h₁) h₁ (hd.trans_le h₂) h₃
    have h₅ := mul_le_mul_of_nonneg_left ((min_le_right 1 (d / D)).trans h₄) hχ₀
    have h₆ := mul_le_mul_of_nonneg_left (min_le_left 1 (d / D)) (sub_nonneg.2 hχ₁)
    linarith only [h₅, h₆]
  · rw [lineRadialCut_eq_zero hab (not_lt.1 hp), zero_mul, zero_add, sub_zero]
    exact min_le_left _ _

/-- The factors of two graphs, if at the points of the ball with `|y|² < b` both slopes are at least `d`, the factor
`W` of the second graph is at most `D`, and the denominators differ by at most `t`. -/
theorem abs_seedLinearizedFactor_sub_le {G G' : Ball} {D t : ℝ} (ht : 0 ≤ t) (hD : 0 ≤ D)
    (h : ∀ p : Cell, ‖p.2‖ ^ 2 < b → d ≤ (seedLinearizedSlope q G : Cell → ℝ) (lineBallInverse p) ∧
      d ≤ (seedLinearizedSlope q G' : Cell → ℝ) (lineBallInverse p) ∧
        |(seedLinearizedSpacelike q G' : Cell → ℝ) (lineBallInverse p)| ≤ D ∧
          |(seedLinearizedSpacelike q G : Cell → ℝ) (lineBallInverse p) -
            (seedLinearizedSpacelike q G' : Cell → ℝ) (lineBallInverse p)| ≤ t ∧
              |(seedLinearizedSlope q G : Cell → ℝ) (lineBallInverse p) -
                (seedLinearizedSlope q G' : Cell → ℝ) (lineBallInverse p)| ≤ t) (p : Cell) :
    |(seedLinearizedFactor q hab hb hd G : Cell → ℝ) p - (seedLinearizedFactor q hab hb hd G' : Cell → ℝ) p| ≤
      (1 / d + D / (d * d)) * t := by
  have hR : 0 ≤ (1 / d + D / (d * d)) * t := by positivity
  rw [factor_apply, factor_apply, add_sub_add_right_eq_sub, ← mul_sub, abs_mul]
  by_cases hp : ‖p.2‖ ^ 2 < b
  · obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h p hp
    have hχ₀ : 0 ≤ lineRadialCut a b p.2 := Real.smoothTransition.nonneg _
    have hχ₁ : lineRadialCut a b p.2 ≤ 1 := Real.smoothTransition.le_one _
    rw [quotient_apply q hd h₁, quotient_apply q hd h₂, abs_of_nonneg hχ₀]
    set W := (seedLinearizedSpacelike q G : Cell → ℝ) (lineBallInverse p)
    set W' := (seedLinearizedSpacelike q G' : Cell → ℝ) (lineBallInverse p)
    set w := (seedLinearizedSlope q G : Cell → ℝ) (lineBallInverse p)
    set w' := (seedLinearizedSlope q G' : Cell → ℝ) (lineBallInverse p)
    have hw : 0 < w := hd.trans_le h₁
    have hw' : 0 < w' := hd.trans_le h₂
    have h₆ : W / w - W' / w' = (W - W') / w + W' * (w' - w) / (w * w') := by
      field_simp
      ring
    have h₇ : |(W - W') / w| ≤ 1 / d * t := by
      rw [abs_div, abs_of_pos hw, div_mul_eq_mul_div, one_mul]
      exact div_le_div₀ ht h₄ hd h₁
    have h₈ : |W' * (w' - w) / (w * w')| ≤ D / (d * d) * t := by
      rw [abs_div, abs_mul, abs_of_pos (mul_pos hw hw'), abs_sub_comm w' w, div_mul_eq_mul_div]
      exact div_le_div₀ (by positivity) (mul_le_mul h₃ h₅ (abs_nonneg _) hD) (mul_pos hd hd)
        (mul_le_mul h₁ h₂ hd.le hw.le)
    refine (mul_le_of_le_one_left (abs_nonneg _) hχ₁).trans ?_
    rw [h₆, add_mul]
    exact (abs_add_le _ _).trans (add_le_add h₇ h₈)
  · rw [lineRadialCut_eq_zero hab (not_lt.1 hp), abs_zero, zero_mul]
    exact hR

end Factor

section Bound

variable (q : JoinedParams) {a b d : ℝ} (hab : a < b) (hb : b < 1) (hd : 0 < d)

/-- The set of the ball which covers the points with `|y|² ≤ (1 + b) / 2` of the physical unit ball, up to
translations of the torus. -/
@[expose] noncomputable def seedLinearizedCompact (b : ℝ) : Set Cell :=
  (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ Metric.closedBall 0 (√((1 - b) / 2))⁻¹

theorem isCompact_seedLinearizedCompact (b : ℝ) : IsCompact (seedLinearizedCompact b) :=
  (isCompact_Icc.prod isCompact_Icc).prod (isCompact_closedBall _ _)

theorem lineBallInverse_mem_seedLinearizedCompact {b : ℝ} (hb : b < 1) {p : Cell} (hp₁ : p.1 ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (hp : ‖p.2‖ ^ 2 ≤ (1 + b) / 2) : lineBallInverse p ∈ seedLinearizedCompact b := by
  refine ⟨hp₁, mem_closedBall_zero_iff.2 ?_⟩
  have h₁ : 0 < (1 - b) / 2 := half_pos (sub_pos.2 hb)
  have h₂ : 0 < √((1 - b) / 2) := Real.sqrt_pos.2 h₁
  have h₃ : √((1 - b) / 2) ≤ √(1 - ‖p.2‖ ^ 2) := Real.sqrt_le_sqrt (by linarith only [hp])
  have h₄ : ‖p.2‖ ≤ 1 := by
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [one_pow]
    linarith only [hp, hb]
  change ‖(√(1 - ‖p.2‖ ^ 2))⁻¹ • p.2‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _))]
  calc (√(1 - ‖p.2‖ ^ 2))⁻¹ * ‖p.2‖ ≤ (√(1 - ‖p.2‖ ^ 2))⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left h₄ (inv_nonneg.2 (Real.sqrt_nonneg _))
    _ ≤ _ := by
        rw [mul_one]
        exact inv_anti₀ h₂ h₃

/-- The physical derivatives of a periodic function at equivalent points of the torus. -/
private theorem smallJet_phys_periodic {g : Ball} (hg : g ∈ joinedLinearBallPeriodic) (k : ℕ) (p : Cell) :
    smallJet (joinedLinearPoint p) q.linePhys k g =
      smallJet (joinedLinearPoint (joinedLinearTorusRep (joinedLinearTorusMk p.1), p.2)) q.linePhys k g := by
  have h {g : Ball} (hg : g ∈ joinedLinearBallPeriodic) : joinedLinearPoint p g =
      joinedLinearPoint (joinedLinearTorusRep (joinedLinearTorusMk p.1), p.2) g :=
    congrArg abs (joinedLinearBallPeriodic_eq_of_mk_eq hg p.1 _ p.2 (joinedLinearTorusMk_rep _).symm)
  have hl (i : Fin 4) {g : Ball} (hg : g ∈ joinedLinearBallPeriodic) :
      q.linePhys i g ∈ joinedLinearBallPeriodic := fun j y => by
    rw [linePhys_eq_fderiv, linePhys_eq_fderiv]
    have h₁ : (fun y => (g : Cell → ℝ) (y + joinedLinearTorusUnit j)) = g := funext fun y => hg j y
    rw [← fderiv_comp_add_right, h₁]
  induction k generalizing g with
  | zero => exact h hg
  | succ k ih => exact congrArg₂ (· + ·) (h hg) (sum_congr rfl fun i _ => ih (hl i hg))

/-- The derivatives of order at most `k` of the factors of a sequence of periodic smooth graphs in the physical
coordinates are bounded on all of space, uniformly along the sequence, if the derivatives of order at most
`k + 1` of the graphs are bounded on the compact set `seedLinearizedCompact b`. -/
theorem exists_seedLinearizedFactor_le {G : ℕ → Ball} (hG : ∀ n, G n ∈ joinedLinearBallPeriodic) {k : ℕ}
    (h : SeedLinearizedJetBound (seedLinearizedCompact b) (k + 1) G) : ∃ C : ℝ, ∀ n, ∀ p : Cell,
      smallJet (joinedLinearPoint p) q.linePhys k (seedLinearizedFactor q hab hb hd (G n)) ≤ C := by
  have hQ := isCompact_seedLinearizedCompact b
  have hf (i : Option (Fin 3)) := h.ballField hQ q i
  have hW : SeedLinearizedJetBound (seedLinearizedCompact b) k fun n => seedLinearizedSpacelike q (G n) :=
    (SeedLinearizedJetBound.const hQ k 1).add ((SeedLinearizedJetBound.sum _ fun i _ => (hf _).mul (hf _)).smul _)
  have hw : SeedLinearizedJetBound (seedLinearizedCompact b) k fun n => seedLinearizedSlope q (G n) :=
    (SeedLinearizedJetBound.const hQ k 1).add (hf none)
  have hpull (n : ℕ) : lineBallPull (seedLinearizedFactor q hab hb hd (G n)) =
      lineBallPull (cut hab) * quotient q d hd (G n) + (1 + (-1 : ℝ) • lineBallPull (cut hab)) := by
    refine Subtype.ext (funext fun y => ?_)
    rw [lineBallPull_apply, factor_apply, lineBallInverse_point]
    change _ = lineRadialCut a b (lineBallPoint y).2 * _ + (1 + -1 * lineRadialCut a b (lineBallPoint y).2)
    ring
  have hM : SeedLinearizedJetBound (seedLinearizedCompact b) k fun n =>
      lineBallPull (seedLinearizedFactor q hab hb hd (G n)) := by
    simp only [hpull]
    exact ((SeedLinearizedJetBound.const hQ k _).mul (hW.mul (hw.comp (contDiff_safeInv hd)))).add
      (SeedLinearizedJetBound.const hQ k _)
  obtain ⟨C, hC, hphys⟩ := hM.physical hQ q
  refine ⟨max C 1, fun n p => ?_⟩
  by_cases hp : ‖p.2‖ ^ 2 ≤ (1 + b) / 2
  · rw [smallJet_phys_periodic q (seedLinearizedFactor_periodic q hab hb hd (hG n))]
    set p' : Cell := (joinedLinearTorusRep (joinedLinearTorusMk p.1), p.2) with hp'
    have h₁ : ‖p'.2‖ < 1 := by
      have h₂ : ‖p.2‖ ^ 2 < 1 := by linarith only [hp, hb]
      exact (sq_lt_one_iff₀ (norm_nonneg _)).1 h₂
    have h₂ := hphys n _ (lineBallInverse_mem_seedLinearizedCompact hb (p := p') (joinedLinearTorusRep_mem _) hp)
    rw [lineBallPoint_inverse h₁] at h₂
    exact h₂.trans (le_max_left _ _)
  · -- the factor is one near the point
    have hc : ContinuousAt (fun p : Cell => ‖p.2‖ ^ 2) p := by fun_prop
    have hlt : b < ‖p.2‖ ^ 2 := by linarith only [not_le.1 hp, hb]
    have h₁ : (seedLinearizedFactor q hab hb hd (G n) : Cell → ℝ) =ᶠ[𝓝 p] ((1 : Ball) : Cell → ℝ) := by
      filter_upwards [hc.eventually (lt_mem_nhds hlt)] with p' hp'
      rw [factor_apply, lineRadialCut_eq_zero hab hp'.le, zero_mul, zero_add, sub_zero]
      rfl
    have h₂ (k : ℕ) {u v : Ball} (h : (u : Cell → ℝ) =ᶠ[𝓝 p] (v : Cell → ℝ)) :
        smallJet (joinedLinearPoint p) q.linePhys k u = smallJet (joinedLinearPoint p) q.linePhys k v := by
      induction k generalizing u v with
      | zero => exact congrArg abs h.self_of_nhds
      | succ k ih =>
        exact congrArg₂ (· + ·) (congrArg abs h.self_of_nhds)
          (sum_congr rfl fun i _ => ih (joinedLinearDerivation_congr (q.linePhys i) h))
    have h₃ : smallJet (joinedLinearPoint p) q.linePhys k (1 : Ball) = 1 := by
      have h₄ : joinedLinearPoint p (1 : Ball) = 1 := abs_one
      cases k with
      | zero => exact h₄
      | succ k =>
        change joinedLinearPoint p (1 : Ball) + ∑ i, smallJet _ _ k (q.linePhys i 1) = 1
        have h₅ (i : Fin 4) : smallJet (joinedLinearPoint p) q.linePhys k (q.linePhys i 1) = 0 := by
          rw [Derivation.map_one_eq_zero, smallJet_zero]
        rw [h₄, sum_congr rfl fun i _ => h₅ i, sum_const_zero, add_zero]
    rw [h₂ k h₁, h₃]
    exact le_max_right _ _

end Bound

end NLW
