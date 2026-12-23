module

public import NLW.Acoustic.OuterPhaseTerm
public import NLW.Acoustic.OuterPhasePrimitive
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The phase bounds from the leading expansion near a point

Theorem 2 (Section 6.4). Assume that the profile is, near a point, a radial function plus the
leading primitive `ε² Σ Φᵢ(q, ϑᵢ(q))` plus a small remainder. This gives the description
`OuterPhaseLeading` and the lower bound of `1 + κ R_κ / R` in (2.11). The descriptions
`OuterPhaseNear` and `OuterPhaseFar` are derived in `OuterPhaseMain` (`outerPhaseNear_of_expansion`,
`exists_outerPhaseFar_of_expansion`).
-/

public section

noncomputable section

open Filter Set
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

local notation "Profile" => ℝ × ℝ × Space

variable {ι : Type*} {J ε η η' g₁ g₂ κ K c Λ M δ : ℝ} {s : Finset ι} {w : ι → OuterPhaseWave}
  {F E : Profile → ℝ} {n : UnitSphere} {g : ℝ → ℝ} {Φ : ι → Profile × ℝ → ℝ} {ϑ : ι → Profile → ℝ}

/-- A function of `κ` alone has the radial description with its two derivatives. -/
theorem outerPhaseLeading_radial (J ε : ℝ) (w : ι → OuterPhaseWave) (n : UnitSphere)
    (hg : ContDiffAt ℝ 2 g κ) :
    OuterPhaseLeading J ε 0 (deriv g κ) (deriv (deriv g) κ) ∅ w (fun q ↦ g q.2.1) κ n := by
  let π : Profile →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ Space).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))
  have hreg : ContDiffAt ℝ 2 (fun q : Profile ↦ g q.2.1) (0, κ, (n : Space)) :=
    ContDiffAt.comp (0, κ, (n : Space)) (f := fun q : Profile ↦ q.2.1) hg contDiffAt_snd.fst
  have hc : ContinuousAt (fun q : Profile ↦ q.2.1) (0, κ, (n : Space)) := by fun_prop
  have hev : fderiv ℝ (fun q : Profile ↦ g q.2.1) =ᶠ[𝓝 (0, κ, (n : Space))]
      fun q ↦ deriv g q.2.1 • π := by
    filter_upwards [hc.eventually (hg.eventually (by simp))] with q hq
    exact ((hq.differentiableAt (by simp)).hasDerivAt.comp_hasFDerivAt q π.hasFDerivAt).fderiv
  have h₁ (v : Profile) : fderiv ℝ (fun q : Profile ↦ g q.2.1) (0, κ, (n : Space)) v =
      deriv g κ * v.2.1 := by
    rw [hev.eq_of_nhds]
    rfl
  have hg' : HasDerivAt (deriv g) (deriv (deriv g) κ) κ := by
    have h : DifferentiableAt ℝ (fun x ↦ fderiv ℝ g x 1) κ :=
      ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).clm_apply
        (differentiableAt_const _)
    have he : deriv g = fun x ↦ fderiv ℝ g x 1 := funext fun x ↦ fderiv_apply_one_eq_deriv.symm
    rw [he]
    exact h.hasDerivAt
  have h₂ (v v' : Profile) : outerPhaseSecond (fun q : Profile ↦ g q.2.1) (0, κ, (n : Space)) v v' =
      deriv (deriv g) κ * v.2.1 * v'.2.1 := by
    have h := (hg'.comp_hasFDerivAt (0, κ, (n : Space)) π.hasFDerivAt).smul_const π
    rw [outerPhaseSecond, hev.fderiv_eq]
    exact congrFun (congrArg DFunLike.coe (congrFun (congrArg DFunLike.coe h.fderiv) v)) v'
  refine ⟨hreg, by simp [h₁], fun t v hv ↦ by simp [h₁], fun t r t' r' v hv ↦ by simp [h₂],
    fun Y e hY he ↦ ?_⟩
  rw [inner_outerPhase_hessian hreg hY he, h₂, h₁]
  simp

/-- The description of a profile which near the point is a radial function, the leading primitive
`ε² Σ Φᵢ(q, ϑᵢ(q))` and a remainder `E`. The error is that of the remainder and `4 ε (K + K²)` for each
wave, where `K` bounds the slow derivatives and the scaled derivatives of the phases. -/
theorem outerPhaseLeading_of_expansion (hJ : 1 ≤ J) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hK : 0 ≤ K)
    (hg : ContDiffAt ℝ 2 g κ)
    (hΦ : ∀ i ∈ s, OuterPhaseTermBound J ε K (Φ i) (ϑ i) (0, κ, (n : Space)))
    {w' : ι → OuterPhaseWave} (hE : OuterPhaseLeading J ε η' 0 0 ∅ w' E κ n)
    (hF : F =ᶠ[𝓝 (0, κ, (n : Space))] fun q ↦ g q.2.1 +
      ∑ i ∈ s, ε ^ 2 * outerPhaseProfile (Φ i) (ϑ i) q + E q) :
    OuterPhaseLeading J ε (s.card * (4 * ε * (K + K ^ 2)) + η') (deriv g κ) (deriv (deriv g) κ) s
      (fun i ↦ outerPhaseWaveAt J ε (Φ i) (ϑ i) (0, κ, (n : Space))) F κ n := by
  classical
  set w : ι → OuterPhaseWave := fun i ↦ outerPhaseWaveAt J ε (Φ i) (ϑ i) (0, κ, (n : Space))
  have h₁ := outerPhaseLeading_sum (w := w) s fun i hi ↦ (hΦ i hi).leading hJ hε hε₁ hK i rfl
  have h₂ := (outerPhaseLeading_radial J ε w n hg).add_disjoint (Finset.disjoint_empty_left s) h₁
  have h₃ := (h₂.add hE).congr hF
  simpa only [zero_add, add_zero, Finset.empty_union] using h₃

/-- (2.11), the lower bound of `1 + κ R_κ / R` at a point of the inward side, `κ > 0`. The radial
part is within `η₁` of `(log κ) / 2` in the scaled first derivative and within `η₂` in the scaled
second one. If the derivative of the primitive in the slow time is within `η₃` of `2 κ² Σ ∂_ϑ² Φᵢ
(∂_κ ψᵢ)²`, whose absolute value is at most `2 κ² S₀`, the bound holds with the loss displayed. -/
theorem OuterPhaseLeading.expansion_inward {S₀ Za η₁ η₂ η₃ : ℝ}
    (h : OuterPhaseLeading J ε η g₁ g₂ s w F κ n) (hκ : 0 < κ) (hη₁ : η₁ ≤ 1 / 2)
    (hR : |κ * phaseGraphRadial F (0, κ, (n : Space)) - 1| ≤ η₁) (hg₂ : |2 * κ ^ 2 * g₂ + 1| ≤ η₂)
    (hS : |∑ i ∈ s, (w i).second * ((w i).phase 0 1 0 * (w i).phase 0 1 0)| ≤ S₀)
    (hZ : |Za - 2 * κ ^ 2 * ∑ i ∈ s, (w i).second * ((w i).phase 0 1 0 * (w i).phase 0 1 0)| ≤ η₃) :
    let R := phaseGraphRadial F
    let q : Profile := (0, κ, (n : Space))
    Za - (η₂ + η₃ + 2 * κ ^ 2 * η + 2 * η₁ * (1 + η₂ + 2 * κ ^ 2 * S₀ + 2 * κ ^ 2 * η)) ≤
      1 + κ * fderiv ℝ R q (0, 1, 0) / R q := by
  intro R q
  set S := ∑ i ∈ s, (w i).second * ((w i).phase 0 1 0 * (w i).phase 0 1 0)
  have h₁ := h.second 0 1 0 1 0 (inner_zero_right _)
  simp only [smul_zero, abs_one, abs_zero, norm_zero, add_zero, zero_add, mul_one] at h₁
  have hRκ : fderiv ℝ R q (0, 1, 0) = 2 * outerPhaseSecond F q (0, 1, 0) (0, 1, 0) :=
    fderiv_outerPhase_radial h.regular _
  set u := outerPhaseSecond F q (0, 1, 0) (0, 1, 0)
  have hκ2 : 0 < κ ^ 2 := by positivity
  have hη₁₀ : 0 ≤ η₁ := (abs_nonneg _).trans hR
  -- The scaled radial derivative.
  have hx : |κ ^ 2 * (2 * u) + 1 - 2 * κ ^ 2 * S| ≤ η₂ + 2 * κ ^ 2 * η := by
    have h₂ : κ ^ 2 * (2 * u) + 1 - 2 * κ ^ 2 * S =
        (2 * κ ^ 2 * g₂ + 1) + 2 * κ ^ 2 * (u - (g₂ + S)) := by ring
    rw [h₂]
    refine (abs_add_le _ _).trans (add_le_add hg₂ ?_)
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left h₁ (by positivity)
  have hxs : |κ ^ 2 * (2 * u)| ≤ 1 + η₂ + 2 * κ ^ 2 * S₀ + 2 * κ ^ 2 * η := by
    have h₂ : κ ^ 2 * (2 * u) = (κ ^ 2 * (2 * u) + 1 - 2 * κ ^ 2 * S) + (2 * κ ^ 2 * S - 1) := by ring
    have h₃ : |2 * κ ^ 2 * S - 1| ≤ 2 * κ ^ 2 * S₀ + 1 := by
      refine (abs_sub _ _).trans ?_
      rw [abs_one, abs_mul, abs_of_nonneg (by positivity)]
      gcongr
    rw [h₂]
    refine (abs_add_le _ _).trans ?_
    linarith only [hx, h₃]
  have hmain := outerPhase_slope_lower (x := κ ^ 2 * (2 * u)) hη₁ hR
  have hquot : κ ^ 2 * (2 * u) / (κ * R q) = κ * fderiv ℝ R q (0, 1, 0) / R q := by
    rw [hRκ, pow_two, mul_assoc, mul_div_mul_left _ _ hκ.ne']
  rw [hquot] at hmain
  have h₄ := mul_le_mul_of_nonneg_left hxs (by positivity : 0 ≤ 2 * η₁)
  linarith only [hmain, h₄, (abs_le.mp hx).1, (abs_le.mp hZ).2]

/-- (2.11), the lower bound of `1 + κ R_κ / R` at a point where `R` is within `η₁` of one, on the
transition and on the outgoing side, `|κ| ≤ 2`. The radial part enters only through `1 + 2 κ g₂ ≥
-η₂` and `|g₂| ≤ g₀`. The case `η₂ = 0` is meant for the layer, whose contribution to `1 + κ R_κ` is
nonnegative up to small terms. The derivative of the primitive in the slow time is within `η₃` of `2
κ Σ ∂_ϑ² Φᵢ (∂_κ ψᵢ)²`. -/
theorem OuterPhaseLeading.expansion_outgoing {S₀ Za g₀ η₁ η₂ η₃ : ℝ}
    (h : OuterPhaseLeading J ε η g₁ g₂ s w F κ n) (hκ : |κ| ≤ 2) (hη₁ : η₁ ≤ 1 / 2)
    (hR : |phaseGraphRadial F (0, κ, (n : Space)) - 1| ≤ η₁) (hg₂ : -η₂ ≤ 1 + 2 * κ * g₂)
    (hg₀ : |g₂| ≤ g₀)
    (hS : |∑ i ∈ s, (w i).second * ((w i).phase 0 1 0 * (w i).phase 0 1 0)| ≤ S₀)
    (hZ : |Za - 2 * κ * ∑ i ∈ s, (w i).second * ((w i).phase 0 1 0 * (w i).phase 0 1 0)| ≤ η₃) :
    let R := phaseGraphRadial F
    let q : Profile := (0, κ, (n : Space))
    Za - (η₂ + η₃ + 4 * η + 8 * η₁ * (g₀ + S₀ + η)) ≤
      1 + κ * fderiv ℝ R q (0, 1, 0) / R q := by
  intro R q
  set S := ∑ i ∈ s, (w i).second * ((w i).phase 0 1 0 * (w i).phase 0 1 0)
  have h₁ := h.second 0 1 0 1 0 (inner_zero_right _)
  simp only [smul_zero, abs_one, abs_zero, norm_zero, add_zero, zero_add, mul_one] at h₁
  have hRκ : fderiv ℝ R q (0, 1, 0) = 2 * outerPhaseSecond F q (0, 1, 0) (0, 1, 0) :=
    fderiv_outerPhase_radial h.regular _
  set u := outerPhaseSecond F q (0, 1, 0) (0, 1, 0)
  have hη₁₀ : 0 ≤ η₁ := (abs_nonneg _).trans hR
  have hdiff : |2 * κ * (u - (g₂ + S))| ≤ 4 * η := by
    rw [abs_mul, abs_mul, abs_two]
    calc _ ≤ 2 * 2 * η := by gcongr
      _ = _ := by ring
  have hu : |u| ≤ g₀ + S₀ + η := by
    have h₂ : u = (u - (g₂ + S)) + (g₂ + S) := by ring
    rw [h₂]
    refine (abs_add_le _ _).trans ?_
    linarith only [h₁, abs_add_le g₂ S, hg₀, hS]
  have hx : |κ * (2 * u)| ≤ 4 * (g₀ + S₀ + η) := by
    rw [abs_mul, abs_mul, abs_two]
    calc _ ≤ 2 * (2 * (g₀ + S₀ + η)) := by gcongr
      _ = _ := by ring
  have hmain := outerPhase_slope_lower (x := κ * (2 * u)) hη₁ hR
  have hquot : κ * (2 * u) / R q = κ * fderiv ℝ R q (0, 1, 0) / R q := by rw [hRκ]
  rw [hquot] at hmain
  have h₄ := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2 * η₁)
  have h₅ := (abs_le.mp hdiff).1
  linarith only [hmain, h₄, h₅, hg₂, (abs_le.mp hZ).2]

end NLW
