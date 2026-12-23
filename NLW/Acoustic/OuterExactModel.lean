module

public import NLW.Acoustic.OuterDampingAmbient
public import NLW.Acoustic.OuterDampingSecondJet
public import NLW.Acoustic.ScaledModelEstimate
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.OuterExactJetFrame
import all NLW.Acoustic.OuterDampingSecondJet
import all NLW.Angular.HeatPolynomial
import all NLW.Acoustic.FiniteFlowCharts
import all NLW.Acoustic.FiniteNonlinearTrace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The leading equation in words at fixed height

Section 3.3, (3.16) before the graph is inserted. The residual of the leading equation at a point is
written with the derivatives of the potential in the height, the two time angles and the three
rotations divided by the slow radius `Q = ε J`.

The results summarized here hold under the hypotheses of
`acousticModelGraphRhs_eq_outerExactModel` and `outerExactModel_sub`.
-/

public section

open Set
open scoped ContDiff InnerProductSpace

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "MixedLetter" => AcousticMixedLetter

/-- The residual of the leading equation `R_a + (κ - 1 / R) R_κ + Δ_y G / 2 + 2 L` with `R = 2 G_κ`, on
the sphere of radius `Q`, for the velocity `ν` of the angles in the time `a`. -/
@[expose] noncomputable def outerExactModel (Q L : ℝ) (ν : Angles) (G : Phys → ℝ) (q : Phys) : ℝ :=
  2 * (ν.1 * dampingAmbientWord Q G [some (.inl 0), none] q +
    ν.2 * dampingAmbientWord Q G [some (.inl 1), none] q) +
  (q.1 - 1 / (2 * dampingAmbientWord Q G [none] q)) * (2 * dampingAmbientWord Q G [none, none] q) +
  (∑ i : Fin 3, dampingAmbientWord Q G [some (.inr i), some (.inr i)] q) / 2 + 2 * L

private theorem word_cons_none {Q : ℝ} {G : Phys → ℝ} {q : Phys} (hG : ContDiffAt ℝ 2 G q)
    (j : MixedLetter) : dampingAmbientWord Q G [j, none] q =
      fderiv ℝ (fderiv ℝ G) q (dampingVelocity Q j q) (1, 0) := by
  rw [word_two_eq hG j none]
  have h₀ : velocityMap Q none (dampingVelocity Q j q) = 0 := rfl
  rw [h₀, map_zero, add_zero]
  rfl

/-- The sum of the squares of the three rotations is the round Laplacian, for a function which
has two derivatives at the point. -/
private theorem sum_rotation_sq {Q : ℝ} {G : Phys → ℝ} (κ : ℝ) (θ : Angles) (y : UnitSphere)
    (hG : ContDiffAt ℝ 2 G (κ, (θ, (y : Space)))) :
    ∑ i : Fin 3, dampingAmbientWord Q G [some (.inr i), some (.inr i)] (κ, (θ, (y : Space))) =
      sphericalLaplaceAtRadius Q (fun z ↦ G (κ, (θ, z))) y := by
  let q : Phys := (κ, (θ, (y : Space)))
  let ι : Space →L[ℝ] Phys := (ContinuousLinearMap.inr ℝ ℝ (Angles × Space)).comp
    (ContinuousLinearMap.inr ℝ Angles Space)
  let f : Space → ℝ := fun z ↦ G (κ, (θ, z))
  have hι (z : Space) : HasFDerivAt (fun z : Space ↦ ((κ, (θ, z)) : Phys)) ι z := by
    have h := (hasFDerivAt_const κ z).prodMk ((hasFDerivAt_const θ z).prodMk (hasFDerivAt_id (𝕜 := ℝ) z))
    exact h.congr_fderiv (by ext <;> simp [ι])
  have hc : ContinuousAt (fun z : Space ↦ ((κ, (θ, z)) : Phys)) (y : Space) := (hι _).continuousAt
  have hev : fderiv ℝ f =ᶠ[nhds (y : Space)] fun z ↦ (fderiv ℝ G (κ, (θ, z))).comp ι := by
    filter_upwards [hc.eventually (hG.eventually (by simp))] with z hz
    exact ((hz.differentiableAt (by simp)).hasFDerivAt.comp z (hι z)).fderiv
  have h₁ (v : Space) : fderiv ℝ f (y : Space) v = fderiv ℝ G q (ι v) :=
    congrArg (fun T : Space →L[ℝ] ℝ ↦ T v) hev.self_of_nhds
  have h₂ (u v : Space) : fderiv ℝ (fderiv ℝ f) (y : Space) u v =
      fderiv ℝ (fderiv ℝ G) q (ι u) (ι v) := by
    have hd : DifferentiableAt ℝ (fderiv ℝ G) q :=
      (hG.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    have h := (hd.hasFDerivAt.comp (y : Space) (hι _)).clm_comp (hasFDerivAt_const ι (y : Space))
    have h' : fderiv ℝ (fun z : Space ↦ (fderiv ℝ G (κ, (θ, z))).comp ι) (y : Space) = _ := h.fderiv
    rw [(hev.fderiv_eq (𝕜 := ℝ)), h']
    simp [q]
  have hw (i : Fin 3) : dampingAmbientWord Q G [some (.inr i), some (.inr i)] q =
      (Q ^ 2)⁻¹ * (fderiv ℝ (fderiv ℝ f) (y : Space) (acousticOuterRotationVector (y : Space) i)
        (acousticOuterRotationVector (y : Space) i) + fderiv ℝ f (y : Space)
          (acousticOuterRotationVector (acousticOuterRotationVector (y : Space) i) i)) := by
    rw [word_two_eq hG, h₂, h₁]
    have hv : dampingVelocity Q (some (.inr i)) q = Q⁻¹ • ι (acousticOuterRotationVector (y : Space) i) := by
      change ((0, (0, Q⁻¹ • acousticOuterRotationVector (y : Space) i)) : Phys) = _
      exact Prod.ext (by simp [ι]) (Prod.ext (by simp [ι]) (by simp [ι]))
    have hm : velocityMap Q (some (.inr i)) (ι (acousticOuterRotationVector (y : Space) i)) =
        Q⁻¹ • ι (acousticOuterRotationVector (acousticOuterRotationVector (y : Space) i) i) := by
      change ((0, (0, Q⁻¹ • acousticOuterRotationVector _ i)) : Phys) = _
      exact Prod.ext (by simp [ι]) (Prod.ext (by simp [ι]) (by simp [ι]))
    rw [hv, map_smul, map_smul, smul_apply, map_smul, map_smul, hm, map_smul]
    simp only [smul_eq_mul, ← inv_pow]
    ring
  change ∑ i, dampingAmbientWord Q G [some (.inr i), some (.inr i)] q =
    (Q ^ 2)⁻¹ * sphericalLaplaceAt f (y : Space)
  simp only [hw, ← Finset.mul_sum]
  congr 1
  rw [sphericalLaplaceAt_eq_trace]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  set B := fderiv ℝ (fderiv ℝ f) (y : Space)
  set D := fderiv ℝ f (y : Space)
  set x : Space := (y : Space)
  have hx : x = x 0 • b 0 + x 1 • b 1 + x 2 • b 2 := by
    ext i
    fin_cases i <;> simp [b, EuclideanSpace.basisFun_apply]
  have hn : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 1 := by
    have h : ‖x‖ ^ 2 = 1 := by rw [mem_sphere_zero_iff_norm.mp y.property, one_pow]
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three] at h
    simpa only [Real.norm_eq_abs, sq_abs] using h
  have hrot (z : Space) (i : Fin 3) : acousticOuterRotationVector z i =
      z i • b (i + 1) - z (i + 1) • b i := by
    simp only [acousticOuterRotationVector, b]
  have hc₀ : (0 : Fin 3) + 1 = 1 := rfl
  have hc₁ : (1 : Fin 3) + 1 = 2 := rfl
  have hc₂ : (2 : Fin 3) + 1 = 0 := rfl
  have hBx (u : Space) : B u x = x 0 * B u (b 0) + x 1 * B u (b 1) + x 2 * B u (b 2) := by
    conv_lhs => rw [hx]
    simp only [map_add, map_smul, smul_eq_mul]
  have hBx' (u : Space) : B x u = x 0 * B (b 0) u + x 1 * B (b 1) u + x 2 * B (b 2) u := by
    conv_lhs => rw [hx]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul]
  have hDx : D x = x 0 * D (b 0) + x 1 * D (b 1) + x 2 * D (b 2) := by
    conv_lhs => rw [hx]
    simp only [map_add, map_smul, smul_eq_mul]
  have hcoord (z : Space) (i j : Fin 3) : (z i • b (i + 1) - z (i + 1) • b i) j =
      z i * (if j = i + 1 then 1 else 0) - z (i + 1) * (if j = i then 1 else 0) := by
    simp [b, EuclideanSpace.basisFun_apply, PiLp.single_apply]
  simp only [Fin.sum_univ_three, hrot, hcoord, hc₀, hc₁, hc₂, map_sub, map_smul, sub_apply, smul_apply,
    smul_eq_mul, hBx, hBx', hDx, b, Fin.isValue, ite_true, one_ne_zero, zero_ne_one, ite_false,
    Fin.reduceEq, mul_one, mul_zero, sub_zero, zero_sub]
  linear_combination (B (b 0) (b 0) + B (b 1) (b 1) + B (b 2) (b 2)) * hn

/-- The residual of the leading equation in the graph coordinates along an orbit of the time
angles, in words at fixed height. -/
theorem acousticModelGraphRhs_eq_outerExactModel (Q L ε : ℝ) (Ω θ : Angles) (κ : ℝ) (y : UnitSphere)
    {G : Phys → ℝ} (hG : ContDiffAt ℝ 2 G (κ, (θ, (y : Space)))) :
    acousticModelGraphRhs Q L 0 (fun s ↦ G (dampingOrbit ε Ω θ s)) 0 κ y =
      outerExactModel Q L (ε⁻¹ • Ω) G (κ, (θ, (y : Space))) := by
  let q : Phys := (κ, (θ, (y : Space)))
  let s : ℝ × ℝ × Space := (0, κ, (y : Space))
  let T := dampingOrbitLinear ε Ω
  have hor : dampingOrbit ε Ω θ s = q := by
    simp [dampingOrbit, s, q]
  have hc : ContinuousAt (dampingOrbit ε Ω θ) s := (hasFDerivAt_dampingOrbit ε Ω θ s).continuousAt
  have hG' : ContDiffAt ℝ 2 G (dampingOrbit ε Ω θ s) := by rw [hor]; exact hG
  have hev : phaseGraphRadial (fun s ↦ G (dampingOrbit ε Ω θ s)) =ᶠ[nhds s] fun z ↦
      2 * fderiv ℝ G (dampingOrbit ε Ω θ z) (T (0, 1, 0)) := by
    filter_upwards [hc.eventually (hG'.eventually (by simp))] with z hz
    have h := (hz.differentiableAt (by simp)).hasFDerivAt.comp z (hasFDerivAt_dampingOrbit ε Ω θ z)
    have h' : fderiv ℝ (fun s ↦ G (dampingOrbit ε Ω θ s)) z = _ := h.fderiv
    rw [phaseGraphRadial, h']
    rfl
  have hd : DifferentiableAt ℝ (fderiv ℝ G) (dampingOrbit ε Ω θ s) :=
    (hG'.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have hR (u : ℝ × ℝ × Space) : fderiv ℝ (phaseGraphRadial fun s ↦ G (dampingOrbit ε Ω θ s)) s u =
      2 * fderiv ℝ (fderiv ℝ G) q (T u) (T (0, 1, 0)) := by
    have h := (((hd.hasFDerivAt.comp s (hasFDerivAt_dampingOrbit ε Ω θ s)).clm_apply
      (hasFDerivAt_const (T (0, 1, 0)) s)).const_mul 2)
    have h' : fderiv ℝ (fun z ↦ 2 * fderiv ℝ G (dampingOrbit ε Ω θ z) (T (0, 1, 0))) s = _ := h.fderiv
    rw [(hev.fderiv_eq (𝕜 := ℝ)), h', hor]
    simp [T]
  have hT : T (0, 1, 0) = (1, 0) := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp [T, dampingOrbitLinear]
  have hTa : T (1, 0, 0) = (ε⁻¹ • Ω).1 • dampingVelocity Q (some (.inl 0)) q +
      (ε⁻¹ • Ω).2 • dampingVelocity Q (some (.inl 1)) q := by
    refine Prod.ext ?_ (Prod.ext (Prod.ext ?_ ?_) ?_) <;>
      simp [T, dampingOrbitLinear, dampingVelocity, flowVelocity, tracePhaseVelocity]
  have hlap : sphericalLaplaceAtRadius Q
      (fun z ↦ (fun s ↦ G (dampingOrbit ε Ω θ s)) (0, κ, z)) y =
        ∑ i : Fin 3, dampingAmbientWord Q G [some (.inr i), some (.inr i)] q := by
    rw [sum_rotation_sq κ θ y hG]
    congr 1
    funext z
    simp [dampingOrbit]
  have hR₀ : phaseGraphRadial (fun s ↦ G (dampingOrbit ε Ω θ s)) s = 2 * dampingAmbientWord Q G [none] q := by
    refine hev.self_of_nhds.trans ?_
    change 2 * fderiv ℝ G (dampingOrbit ε Ω θ s) (T (0, 1, 0)) = _
    rw [hor, hT]
    rfl
  change fderiv ℝ (phaseGraphRadial fun s ↦ G (dampingOrbit ε Ω θ s)) s (1, 0, 0) +
    (κ - 1 / phaseGraphRadial (fun s ↦ G (dampingOrbit ε Ω θ s)) s) *
      fderiv ℝ (phaseGraphRadial fun s ↦ G (dampingOrbit ε Ω θ s)) s (0, 1, 0) +
    sphericalLaplaceAtRadius Q (fun z ↦ (fun s ↦ G (dampingOrbit ε Ω θ s)) (0, κ, z)) y / 2 +
      0 * phaseGraphRadial (fun s ↦ G (dampingOrbit ε Ω θ s)) s + 2 * L = _
  rw [hR, hR, hlap, hR₀, hTa, hT]
  simp only [outerExactModel, word_cons_none hG, map_add, map_smul, add_apply, smul_apply,
    smul_eq_mul, zero_mul, add_zero]
  rfl

/-- The difference `d` of two functions of class `C²` with nonzero velocities at a point: a linear expression in `d`
is equal to the difference of the residuals of the leading equation there. -/
theorem outerExactModel_sub {Q L : ℝ} {ν : Angles} {G₁ G₂ : Phys → ℝ} {q : Phys}
    (h₁ : ContDiff ℝ 2 G₁) (h₂ : ContDiff ℝ 2 G₂) (hR₁ : dampingAmbientWord Q G₁ [none] q ≠ 0)
    (hR₂ : dampingAmbientWord Q G₂ [none] q ≠ 0) :
    let d := fun z ↦ G₁ z - G₂ z
    2 * (ν.1 * dampingAmbientWord Q d [some (.inl 0), none] q +
      ν.2 * dampingAmbientWord Q d [some (.inl 1), none] q) +
    (q.1 - 1 / (2 * dampingAmbientWord Q G₁ [none] q)) * (2 * dampingAmbientWord Q d [none, none] q) +
    (2 * dampingAmbientWord Q G₂ [none, none] q) / ((2 * dampingAmbientWord Q G₁ [none] q) *
      (2 * dampingAmbientWord Q G₂ [none] q)) * (2 * dampingAmbientWord Q d [none] q) +
    (∑ i : Fin 3, dampingAmbientWord Q d [some (.inr i), some (.inr i)] q) / 2 =
      outerExactModel Q L ν G₁ q - outerExactModel Q L ν G₂ q := by
  intro d
  have hw (w : List MixedLetter) (hw : w.length ≤ 2) : dampingAmbientWord Q d w q =
      dampingAmbientWord Q G₁ w q - dampingAmbientWord Q G₂ w q :=
    congrFun (dampingAmbientWord_sub Q (k := 2) (by exact_mod_cast h₁) (by exact_mod_cast h₂) w hw) q
  unfold outerExactModel
  have hs : ∑ i : Fin 3, dampingAmbientWord Q d [some (.inr i), some (.inr i)] q =
      ∑ i : Fin 3, dampingAmbientWord Q G₁ [some (.inr i), some (.inr i)] q -
        ∑ i : Fin 3, dampingAmbientWord Q G₂ [some (.inr i), some (.inr i)] q := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ hw _ le_rfl
  rw [hs, hw _ le_rfl, hw _ le_rfl, hw _ le_rfl, hw _ (by simp)]
  have hred : 2 * dampingAmbientWord Q G₂ [none, none] q / (2 * dampingAmbientWord Q G₁ [none] q *
      (2 * dampingAmbientWord Q G₂ [none] q)) *
        (2 * (dampingAmbientWord Q G₁ [none] q - dampingAmbientWord Q G₂ [none] q)) =
      (1 / (2 * dampingAmbientWord Q G₂ [none] q) - 1 / (2 * dampingAmbientWord Q G₁ [none] q)) *
        (2 * dampingAmbientWord Q G₂ [none, none] q) := by
    field_simp
  rw [hred]
  ring

end NLW
