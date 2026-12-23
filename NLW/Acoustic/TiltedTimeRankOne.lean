module

public import NLW.Acoustic.GraphTrialInverseNormalization
public import NLW.Acoustic.ShiftedOuterSystemRealization
public import NLW.Acoustic.OutwardFoliationSymbol
import all NLW.Acoustic.TimeLineClosePerturbed
import NLW.Acoustic.BaseFamilyInteriorShell
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Variations by the square of a function vanishing at the point

Section 6.2, (6.6). If a `C²` function `f` vanishes at a point, then `f ^ 2` has zero value and zero
gradient there and its second differential is `2 df ⊗ df`. The linearized acoustic operator applied
to `f ^ 2` is therefore twice its principal form on the covector `df`. In the outer chart the scaled
jet of `f ^ 2` is twice a tensor square. The conversion into a contraction of the principal tensor
of the scaled equation is in `TiltedTimeOuterForm`, under its positivity hypotheses. The first
differential of the graph is arbitrary; no equation for the graph is assumed.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology Matrix

namespace NLW

local notation "ST" => ℝ × Space
local notation "Point" => ST × ℝ
local notation "Chart" => ℝ × ℝ × Space
local notation "Jet" => ℝ × (Fin 4 → ℝ) × (Fin 4 → Fin 4 → ℝ)
local notation "rateST" => (fun i : Fin 4 ↦ Prod.fst (spacetimeBasisDirection i))

section Square

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For a `C²` function vanishing at `p`, the first differential of its square
vanishes at `p` and the second is `2 df ⊗ df`. -/
theorem fderiv_sq_of_eq_zero {f : E → ℝ} {p : E} (hf : ContDiffAt ℝ 2 f p) (h₀ : f p = 0) :
    fderiv ℝ (fun x ↦ f x ^ 2) p = 0 ∧ ∀ v w, fderiv ℝ (fderiv ℝ (fun x ↦ f x ^ 2)) p v w =
      2 * (fderiv ℝ f p v * fderiv ℝ f p w) := by
  have h {x : E} (hx : ContDiffAt ℝ 2 f x) :
      fderiv ℝ (fun x ↦ f x ^ 2) x = (2 * f x) • fderiv ℝ f x := by
    have h₁ : HasFDerivAt (fun x ↦ f x ^ 2) _ x :=
      (hx.differentiableAt (by simp)).hasFDerivAt.pow 2
    rw [h₁.fderiv]
    simp
  refine ⟨by rw [h hf, h₀, mul_zero, zero_smul], fun v w ↦ ?_⟩
  have he : fderiv ℝ (fun x ↦ f x ^ 2) =ᶠ[𝓝 p] fun x ↦ (2 * f x) • fderiv ℝ f x := by
    filter_upwards [hf.eventually (by simp)] with x hx
    exact h hx
  have hd : HasFDerivAt (fun x ↦ (2 * f x) • fderiv ℝ f x) _ p :=
    ((hf.differentiableAt (by simp)).hasFDerivAt.const_mul 2).smul
      (hf.fderiv_right (m := 1) le_rfl).differentiableAt_one.hasFDerivAt
  rw [he.fderiv_eq, hd.fderiv]
  change (2 * f p) * fderiv ℝ (fderiv ℝ f) p v w + (2 * fderiv ℝ f p v) * fderiv ℝ f p w = _
  rw [h₀]
  ring

end Square

/-- The components of the differential of a chart function: the derivatives in
`κ` and in the clock variable `a`, and `J⁻¹` times those in the directions `e 1`
and `e 2`. The latter two are tangent to the sphere when `e 0` is the radial
unit vector. -/
@[expose] def tiltedOuterCovector (J : ℝ) (f : Chart → ℝ) (a κ : ℝ) (ang : UnitSphere)
    (e : OrthonormalBasis (Fin 3) ℝ Space) : Fin 4 → ℝ :=
  let D := fderiv ℝ f (a, κ, (ang : Space))
  ![D (0, 1, 0), D (1, 0, 0), J⁻¹ * D (0, 0, e 1), J⁻¹ * D (0, 0, e 2)]

/-- For a `C²` chart function vanishing at the point, the first scaled jet of its
square vanishes and the second is twice a tensor square. -/
theorem acousticOuter_scaledAcousticGraphJet_sq {J a κ : ℝ} {ang : UnitSphere}
    {f : Chart → ℝ} (e : OrthonormalBasis (Fin 3) ℝ Space)
    (hf : ContDiffAt ℝ 2 f (a, κ, (ang : Space))) (h₀ : f (a, κ, (ang : Space)) = 0) :
    acousticOuterFirst (scaledAcousticGraphJet J (fun p ↦ f p ^ 2) a κ ang e) = 0 ∧
      acousticOuterSecond (scaledAcousticGraphJet J (fun p ↦ f p ^ 2) a κ ang e) =
        let M := Matrix.vecMulVec (tiltedOuterCovector J f a κ ang e)
          (tiltedOuterCovector J f a κ ang e)
        (2 : ℝ) • ![2 * M 0 0, 2 * M 1 0, M 1 1, M 0 2, M 0 3, M 1 2, M 1 3, M 2 2, M 2 3,
          M 3 3] := by
  obtain ⟨h₁, h₂⟩ := fderiv_sq_of_eq_zero hf h₀
  constructor
  · simp [acousticOuterFirst, scaledAcousticGraphJet, phaseGraphRadial, h₁]
  · funext i
    fin_cases i <;> simp [acousticOuterSecond, scaledAcousticGraphJet, h₁, h₂,
      tiltedOuterCovector, Matrix.vecMulVec_apply] <;> ring

/-- The linearized operator applied to the square of a `C²` function vanishing at
the point is twice the principal form on its differential. -/
theorem graphTrialShiftedPhaseLinearization_sq (α δ : ℝ) (ψ : ST → ℝ) {g : ST → ℝ} {z : ST}
    (hg : ContDiffAt ℝ 2 g z) (h₀ : g z = 0) :
    graphTrialShiftedPhaseLinearization α δ 0 ψ (fun x ↦ g x ^ 2) z =
      2 * fderiv ℝ (graphTrialAcousticJetMap α δ z)
        (trialDegreeJet δ rateST trialChartDirection 0 ψ z)
          (0, 0, fun i j ↦ fderiv ℝ g z (spacetimeBasisDirection i) *
            fderiv ℝ g z (spacetimeBasisDirection j)) := by
  obtain ⟨h₁, h₂⟩ := fderiv_sq_of_eq_zero hg h₀
  have hsq : ContDiffAt ℝ 2 (fun x ↦ g x ^ 2) z := hg.pow 2
  have hfield (i : Fin 4) (u : ST → ℝ) :
      trialDegreeField 0 (rateST i) (trialChartDirection i) 1 u =
        fun x ↦ fderiv ℝ u x (spacetimeBasisDirection i) := by
    funext x
    simp [trialDegreeField, acousticFieldDeriv, trialChartDirection]
  have hsecond (i j : Fin 4) :
      fderiv ℝ (fun x ↦ fderiv ℝ (fun x ↦ g x ^ 2) x (spacetimeBasisDirection j)) z
        (spacetimeBasisDirection i) = 2 * (fderiv ℝ g z (spacetimeBasisDirection i) *
          fderiv ℝ g z (spacetimeBasisDirection j)) := by
    rw [← h₂]
    have hd := (hsq.fderiv_right (m := 1) le_rfl).differentiableAt_one.hasFDerivAt
    exact DFunLike.congr_fun ((ContinuousLinearMap.apply ℝ ℝ
      (spacetimeBasisDirection j)).hasFDerivAt.comp z hd).fderiv (spacetimeBasisDirection i)
  have hjet : trialDegreeJet 0 rateST trialChartDirection 1 (fun x ↦ g x ^ 2) z =
      (2 : ℝ) • ((0, 0, fun i j ↦ fderiv ℝ g z (spacetimeBasisDirection i) *
        fderiv ℝ g z (spacetimeBasisDirection j)) : Jet) := by
    simp only [trialDegreeJet, hfield]
    refine Prod.ext (by simp [h₀]) (Prod.ext (funext fun i ↦ ?_)
      (funext fun i ↦ funext fun j ↦ ?_))
    · simp [h₁]
    · simp only [hsecond, Prod.smul_mk, Pi.smul_apply, smul_eq_mul]
  unfold graphTrialShiftedPhaseLinearization
  rw [hjet, map_smul, smul_eq_mul]

end NLW
