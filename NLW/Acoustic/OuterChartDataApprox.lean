module

public import NLW.Acoustic.OuterChartDataJetWord
public import NLW.Acoustic.OuterChartDataCollar
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Approximate flat solutions on the moving graphs near an initial section

Section 4.4. The structure `OuterChartApprox` records the properties of the transition approximation
which the comparison of the Cauchy data at `s₀ = ε² R` assumes: near the graphs `κ = 1 + ε² A` it is
a smooth potential whose velocity is bounded below, its velocity, radial derivative of the velocity
and residual divided by `ε^j` are bounded with all derivatives in `r = s / ε²`, the slow position
and the angles, and its normalized time coefficient is `Γ + R̂₀(r) + O(ε)`. This file also gives the
change of variables to `r`.
-/

public section

namespace NLW

open Set Filter
open scoped Topology ContDiff

/-- The point of the graph `κ = 1 + e² A` over a point `(r, y, θ)`. -/
@[expose] def outerChartHeightPoint (e : ℝ) (A : OuterChartPoint → ℝ) (q : OuterChartPoint) :
    OuterChartPoint := (1 + e ^ 2 * A q, q.2)

/-- The part `B - ∂_Ω B / e + |e ∇_ω B|² / (4 e²)` of `-𝒜(R)` on the graph `B = 1 + e² A` which does
not involve the velocity, see (4.1). Here `e` is the scale `ε`. -/
@[expose] noncomputable def outerChartTiltPart (F : OuterFrame) (e : ℝ) (A : OuterChartPoint → ℝ)
    (q : OuterChartPoint) : ℝ :=
  1 + e ^ 2 * A q - e * outerDir F.D A q +
    e ^ 2 / 4 * (outerDir (F.Y e 0) A q ^ 2 + outerDir (F.Y e 1) A q ^ 2)

/-- An approximate solution of the flat equation near the graphs `κ = 1 + ε² A i` over `|r - R| < 1`
and the slow positions `Y i`. The function `A i` is given in `r = s / ε²`. The potential `Gl i` is
smooth near the graphs, where it is `Φ i` and its velocity `2 ∂_κ Gl i` is `V i`. The velocity is
bounded below. The residual is `ε^j` times a bounded function, the combination `1 - V E` with `E =
outerChartTiltPart` is `ε²` times a bounded function, and the normalized time coefficient is `Γ +
R̂₀(r) + O(ε)`. All bounds are uniform over the family. -/
structure OuterChartApprox {P : Type*} (F : OuterFrame) (ε : P → ℝ) (Y : P → Set (ℝ × ℝ))
    (R : ℝ) (L : P → ℝ) (j : ℕ) (Γ : P → ℝ × ℝ → ℝ) (A V Φ Gl : P → OuterChartPoint → ℝ) :
    Prop where
  graph : OuterChartBandBounded R Y A
  velocity : OuterChartBandBounded R Y V
  lower : ∃ b > 0, ∀ i, ∀ q ∈ outerChartBand R (Y i), b ≤ V i q
  smooth : ∀ i, ∀ q ∈ outerChartBand R (Y i),
    ∀ᶠ p in 𝓝 (outerChartHeightPoint (ε i) (A i) q), ContDiffAt ℝ ∞ (Gl i) p
  potential_eq : ∀ i, ∀ q ∈ outerChartBand R (Y i),
    Gl i (outerChartHeightPoint (ε i) (A i) q) = Φ i q
  velocity_eq : ∀ i, ∀ q ∈ outerChartBand R (Y i),
    OuterProfile.radialVelocity (Gl i) (outerChartHeightPoint (ε i) (A i) q) = V i q
  radial : ∃ W, OuterChartBandBounded R Y W ∧ ∀ i, ∀ q ∈ outerChartBand R (Y i),
    fderiv ℝ (OuterProfile.radialVelocity (Gl i)) (outerChartHeightPoint (ε i) (A i) q) (1, 0) =
      W i q
  residual : ∃ E, OuterChartBandBounded R Y E ∧ ∀ i, ∀ q ∈ outerChartBand R (Y i),
    OuterProfile.flatResidual F (ε i) (L i) (Gl i) (outerChartHeightPoint (ε i) (A i) q) =
      ε i ^ j * E i q
  mass : ∃ M, OuterChartBandBounded R Y M ∧ ∀ i, ∀ q ∈ outerChartBand R (Y i),
    1 - V i q * outerChartTiltPart F (ε i) (A i) q = ε i ^ 2 * M i q
  density : ∃ T, 0 ≤ T ∧ ∀ i, ∀ q ∈ outerChartBand R (Y i),
    |((V i q)⁻¹ - outerChartTiltPart F (ε i) (A i) q) / ε i ^ 2 -
      (Γ i q.2.1 + layerRoot (Γ i q.2.1) q.1)| ≤ T * ε i

/-- Functions which are smooth near a point have the germ of a globally smooth function. -/
theorem outerChart_exists_germ_of_eventually {f : OuterChartPoint → ℝ} {q : OuterChartPoint}
    (hf : ∀ᶠ p in 𝓝 q, ContDiffAt ℝ ∞ f p) :
    ∃ g : OuterChartPoint → ℝ, ContDiff ℝ ∞ g ∧ g =ᶠ[𝓝 q] f := by
  obtain ⟨W, hW, hWo, hqW⟩ := eventually_nhds_iff.mp hf
  exact outerChart_exists_germ hWo (fun p hp ↦ (hW p hp).contDiffWithinAt) hqW

/-- The change of variables `(s, x) ↦ (s / e², x)`. -/
@[expose] noncomputable def outerChartUnscaleTime (e : ℝ) (q : OuterChartPoint) :
    OuterChartPoint := (q.1 / e ^ 2, q.2)

theorem contDiff_outerChartUnscaleTime (e : ℝ) : ContDiff ℝ ∞ (outerChartUnscaleTime e) :=
  (contDiff_fst.div_const _).prodMk contDiff_snd

theorem outerChartUnscaleTime_start {e : ℝ} (he : e ≠ 0) (R : ℝ) (x : InwardTraceParameters) :
    outerChartUnscaleTime e (e ^ 2 * R, x) = (R, x) := by
  unfold outerChartUnscaleTime
  rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 he)]

/-- Derivatives of a function of `(s / e², x)`. No regularity is needed for `e ≠ 0`. -/
theorem outerChart_fderiv_unscaleTime {e : ℝ} (he : e ≠ 0) (f : OuterChartPoint → ℝ)
    (q d : OuterChartPoint) : fderiv ℝ (fun q ↦ f (outerChartUnscaleTime e q)) q d =
      fderiv ℝ f (outerChartUnscaleTime e q) (d.1 / e ^ 2, d.2) := by
  let u : ℝˣ := Units.mk0 (e ^ 2)⁻¹ (inv_ne_zero (pow_ne_zero 2 he))
  let T : OuterChartPoint ≃L[ℝ] OuterChartPoint :=
    (ContinuousLinearEquiv.unitsEquivAut ℝ u).prodCongr (ContinuousLinearEquiv.refl ℝ _)
  have hT (z : OuterChartPoint) : T z = outerChartUnscaleTime e z :=
    Prod.ext (div_eq_mul_inv _ _).symm rfl
  have h₁ : (fun q ↦ f (outerChartUnscaleTime e q)) = f ∘ T :=
    funext fun z ↦ congrArg f (hT z).symm
  have h₂ : fderiv ℝ (f ∘ T) q = (fderiv ℝ f (T q)).comp (T : OuterChartPoint →L[ℝ] _) :=
    T.comp_right_fderiv
  rw [h₁, h₂, hT]
  exact congrArg (fderiv ℝ f (outerChartUnscaleTime e q)) (hT d)

end NLW
