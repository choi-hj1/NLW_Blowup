module

public import NLW.Acoustic.SeedSourceActualApprox
public import NLW.Acoustic.SeedSourceActualBase
public import NLW.Acoustic.SeedSourceActualNorm
public import NLW.Acoustic.SeedTrialOpFarOperator
public import NLW.Acoustic.SeedTrialOpWaveActual
import NLW.Acoustic.BaseFamilySeedEstSource
import NLW.Acoustic.SeedTrialOpFarPeriodic
import NLW.Radial.WaveActualCoefficientShell
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The source of the seed problem for the actual histories

Section 6.1. The source of the outer prescription is `ε d_b` times the negative residual of the
approximation `G_b + (1 - χ) (U + Q)` in the scaled equation, with a cutoff in `κ` which is one for
`low ≤ κ ≤ K/2`; the residual is zero for `κ ≥ K/2`. The number `low` is at least `1 + ε² (M₁ log
(1/ε) + C₀ + 1)`, so that the points in the support of the cutoff lie before the second taper of the
layer (they have `ŝ ≤ ŝ₁ = -M₁ log (1/ε)`). The cutoff is a function of `κ`; it is not the cutoff
`χ_s` in the variable `ŝ` of (4.8) which is used in the proof of Proposition 6.1; that cutoff is one
at these points. For every power of `ε`, if the stage of the histories is large enough, the source
is a source of the joined problem whose norm of order `k`, uniformly over all localized weights, is
at most this power.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

open JoinedParams (hyperbolicRadius)

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Slow" => Angles × Space
local notation "Cover" => Angles × ℝ × Space
local notation "Outer" => ℝ × Slow
local notation "Chart" => ℝ × ℝ × Space
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Slow

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

/-- The parameters `q` of the joined problem belong to the pair `u` of an `ε` and an odd exponent. The angles
of the joined problem have period one. -/
structure SeedSourceMatch (u : H.Index) (q : JoinedParams) : Prop where
  eps : q.ε = u.eps
  ell : q.ℓ = seedTaperEll N Λ aStar
  alpha : q.α = u.alpha
  omega : q.Ω = (2 * Real.pi)⁻¹ • angularTime N

variable {H}

namespace SeedSourceMatch

variable {u : H.Index} {q : JoinedParams} (h : H.SeedSourceMatch u q)

include h

theorem scale : q.L = u.eps ^ 2 * seedTaperEll N Λ aStar := by
  change q.ε ^ 2 * q.ℓ = _
  rw [h.eps, h.ell]

theorem cut : q.K = radialCut u.eps := congrArg radialCut h.eps

theorem radius : nullSphereRadius (q.α * q.L) = u.radius := by
  rw [h.alpha, h.scale]
  rfl

/-- The base graph of the outer prescription is the graph of the approximation of Corollary 4.4
along the orbit through `2 π θ`. -/
theorem shell_eq (Q : Cover → ℝ) (g : ℝ → ℝ) (θ : Angles) :
    seedShellBase q.K q.ε q.Ω (seedRadialPotential q.α q.L g) (seedSourceCover (H.seedSourceSum u Q)) θ =
      H.seedSourceShell u Q g ((2 * Real.pi) • θ) := by
  have hπ : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hrates : angularTime N = seedTaperRates N := by
    rw [angularTime, seedTaperRates]
    push_cast
    rfl
  funext x
  have h₁ : (2 * Real.pi) • (x.1 • (q.ε⁻¹ • q.Ω) + θ) =
      (x.1 / u.eps) • seedTaperRates N + (2 * Real.pi) • θ := by
    rw [smul_add, h.omega, h.eps, hrates, smul_smul, smul_smul, smul_smul]
    congr 2
    field_simp
  change _ + (1 - acousticRamp (q.K / 4) (q.K / 2) x.2.1) * H.seedSourceSum u Q
    ((2 * Real.pi) • (x.1 • (q.ε⁻¹ • q.Ω) + θ), x.2.1, (sphereNormalize x.2.2 : Space)) = _
  rw [h₁, waveActual_one_sub_acousticRamp q.K_pos, h.cut, h.alpha, h.scale]
  rfl

end SeedSourceMatch

/-- The condition `SeedResidualFinalBase` for the approximation. -/
theorem seedSourceSum_base (H : SeedTaperHistory hN hΛ aStar d r) (hℓ : 0 < seedTaperEll N Λ aStar)
    {u : H.Index} {q : JoinedParams} {Q : Cover → ℝ} {A : Smooth}
    (hQ : ∀ (θ : Angles) (κ : ℝ) (v : UnitSphere), ContDiffAt ℝ ∞ Q (θ, κ, (v : Space)))
    (hA : SeedTrialOpRepresents q (H.seedSourceSum u Q) A) {low : ℝ} (h₁ : 1 ≤ low) (h₂ : low < q.K) :
    SeedResidualFinalBase q (seedSourceCover (H.seedSourceSum u Q)) A low := by
  have hε : 0 < q.ε ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos q.eps_pos _
  refine ⟨by linarith only [h₁], h₂, fun w hw hw' hy => ?_, fun θ κ hκ y => ?_⟩
  · rw [hA w hy (by linarith only [hw, h₁, hε]) hw', waveActual_one_sub_acousticRamp q.K_pos,
      seedSourceCover, coe_sphereNormalize_of_ne_zero (norm_ne_zero_iff.1 (hy.trans_ne one_ne_zero)), hy,
      inv_one, one_smul]
  · have hy : (y : Space) ≠ 0 :=
      norm_ne_zero_iff.1 ((mem_sphere_zero_iff_norm.1 y.property).trans_ne one_ne_zero)
    exact (contDiffAt_seedSourceCover (x := (θ, κ, (y : Space))) hy (H.seedSourceSum_contDiffAt hℓ
      ((H.start_mem u).2.trans (h₁.trans_lt hκ.1)) (hQ _ κ _))).of_le (by simp)

end SeedTaperHistory

section Field

variable {q : JoinedParams} {A : Smooth}

/-- The normalized source has period one in the angles if the approximation has. -/
private theorem seedSourceAt_periodic (hA : A ∈ smallPeriodic) (i : Fin 2) (z : Outer) :
    seedSourceAt q A (z + smallTorusUnit i) = seedSourceAt q A z := by
  have h₁ : seedTrialOpFirstAt q A (z + smallTorusUnit i) = seedTrialOpFirstAt q A z :=
    funext fun k => seedTrialOpShellFirst_mem_smallPeriodic q hA k i z
  have h₂ : seedTrialOpSecondAt q A (z + smallTorusUnit i) = seedTrialOpSecondAt q A z :=
    funext fun k => funext fun n => seedTrialOpShellSecond_mem_smallPeriodic q hA k n i z
  have h₃ : (z + smallTorusUnit i).1 = z.1 := add_zero z.1
  rw [seedSourceAt, seedSourceAt, h₁, h₂, h₃]

/-- The source is a source of the joined problem which is zero on the ball. -/
private theorem seedSourceField_mem {low : ℝ} (hA : A ∈ smallPeriodic)
    (hs : SeedTrialOpSpreadable (seedSourceCut q low) (seedSourceWindow q) (seedSourceAt q A)) :
    ((0, seedSourceField q A low) : Ball × Smooth) ∈ q.sourceSpace := by
  refine q.seedSource_mem (hs.periodic (seedSourceAt_periodic hA)) fun z hz hy => ?_
  refine hs.eq_zero (seedSourceCut_eq_zero (Or.inr ?_))
  have h := (q.mem_overlap.1 hz).1
  linarith only [h, q.K_pos]

/-- Section 6.1: for `low ≤ κ < K` the source is `ε d_b` times the undamped source of the outer
prescription. For `κ > K/2` both are zero. -/
private theorem seedSourceField_readPoint {M : ℕ} (hq : SeedTrialOpFarAll (M + 1) q) {low low' : ℝ}
    (hs : SeedTrialOpSpreadable (seedSourceCut q low) (seedSourceWindow q) (seedSourceAt q A))
    {g : ℝ → ℝ} (hg : SeedTrialOpProfile q g) {P : Cover → ℝ} (hP : SeedResidualFinalBase q P A low')
    (hlow : low' < low) {z : Slow} (h₁ : low ≤ q.ballKappa z.2) (h₂ : q.ballKappa z.2 < q.K)
    (e : OrthonormalBasis (Fin 3) ℝ Space) (he : e 0 = (sphereNormalize z.2 : Space)) :
    (seedSourceField q A low : Outer → ℝ) (q.readPoint z) = q.ε * q.amplitudeAt (hyperbolicRadius z.2) *
      seedInputsOuterSource q.α q.L q.K q.ε 0 q.Ω (seedRadialPotential q.α q.L g) P e z := by
  have hz : SeedLinearizedHeight q (q.ballKappa z.2) := ⟨hP.low_ge.trans_lt (hlow.trans_le h₁), h₂⟩
  obtain ⟨hz₀, -, -, -⟩ := seedResidual_point hz
  have hn : ‖(q.readPoint z).2.2‖ = 1 := by
    change ‖‖z.2‖⁻¹ • z.2‖ = 1
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hz₀)]
  have hx : 1 + q.ε * (q.readPoint z).1 = q.ballKappa z.2 := by
    change 1 + q.ε * ((q.ballKappa z.2 - 1) / q.ε) = _
    rw [mul_div_cancel₀ _ q.eps_pos.ne', add_sub_cancel]
  rw [seedSourceField, hs.apply hn, seedSourceAt_readPoint hq hg hP (hlow.trans_le h₁) h₂ e he]
  rcases le_or_gt (q.ballKappa z.2) (q.K / 2) with h | h
  · rw [seedSourceCut_eq_one (by rw [hx]; exact h₁) (by rw [hx]; exact h), one_mul]
  · have hα₁ : q.α < 1 := q.alpha_lt.trans (by norm_num)
    have hode : ∀ x ≠ 0, HasDerivAt (deriv g) (radialField q.α x (deriv g x)) x := by
      rw [hg.slope]
      exact q.slope.seedSource_hasDerivAt q.alpha_pos hα₁
    rw [seedInputsOuterSource_zero_eq_zero q.alpha_pos hα₁ q.L_pos q.K_pos hg.smooth hg.even hode e hz₀ h,
      mul_zero, mul_zero]

end Field

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  {H : SeedTaperHistory hN hΛ aStar d r}

/-- The values of the source with its cutoff, from the residual of the approximation. -/
private theorem abs_cut_mul_le (hℓ : 0 < seedTaperEll N Λ aStar) {u : H.Index} {q : JoinedParams}
    (hm : H.SeedSourceMatch u q) {M : ℕ} (hq : SeedTrialOpFarAll (M + 1) q) {Q : Cover → ℝ} {A : Smooth}
    (hQ : ∀ (θ : Angles) (κ : ℝ) (v : UnitSphere), ContDiffAt ℝ ∞ Q (θ, κ, (v : Space)))
    (hA : SeedTrialOpRepresents q (H.seedSourceSum u Q) A) {low : ℝ} (hlow : 1 + q.ε ^ 2 ≤ low)
    (hd : ∀ x : ℝ, 3 / 4 < 1 + q.ε * x → 1 + q.ε * x ≤ q.K → q.ε ≤ seedTrialOpFarDamp q x) {δ : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → Function.Even g →
      (∀ x ≠ 0, HasDerivAt (deriv g) (radialField u.alpha x (deriv g x)) x) →
        ∀ (θ : Angles) (κ : ℝ) (y : UnitSphere), low - q.ε ^ 2 < κ → κ ≤ radialCut u.eps →
          ∀ b : OrthonormalBasis (Fin 3) ℝ Space, b 0 = (y : Space) →
            |(scaledAcousticGraphJet u.radius (H.seedSourceShell u Q g θ) 0 κ y b).scaledRhs u.alpha
              (u.eps ^ 2 * seedTaperEll N Λ aStar) κ 0| ≤ δ) {z : Outer} (hz : ‖z.2.2‖ = 1) :
    |seedSourceCut q low z.1 * seedSourceAt q A z| ≤ δ := by
  have hK := q.K_pos
  by_cases h₁ : 1 + q.ε * z.1 ≤ low - q.ε ^ 2
  · rw [seedSourceCut_eq_zero (Or.inl h₁), zero_mul, abs_zero]
    exact hδ₀
  by_cases h₂ : 3 / 4 * q.K ≤ 1 + q.ε * z.1
  · rw [seedSourceCut_eq_zero (Or.inr h₂), zero_mul, abs_zero]
    exact hδ₀
  rw [not_le] at h₁ h₂
  have h₃ : 1 + q.ε * z.1 < q.K := by linarith only [h₂, hK]
  have h₄ : 1 ≤ low - q.ε ^ 2 := by linarith only [hlow]
  obtain ⟨g, hg, hge, hgv⟩ := q.slope.exists_seedSource_primitive
  have hode : ∀ x ≠ 0, HasDerivAt (deriv g) (radialField u.alpha x (deriv g x)) x := by
    rw [hgv, ← hm.alpha]
    exact q.slope.seedSource_hasDerivAt q.alpha_pos (q.alpha_lt.trans (by norm_num))
  have hP := H.seedSourceSum_base hℓ hQ hA h₄ (h₁.trans h₃)
  have h₅ : |seedSourceAt q A z| ≤ δ := by
    refine abs_seedSourceAt_le hq ⟨hg, hge, hgv⟩ hP hz h₁ h₃ (hd _ (by linarith only [h₁, h₄]) h₃.le)
      fun θ y e he => ?_
    rw [hm.shell_eq, hm.radius, hm.alpha, hm.scale]
    exact hδ g hg hge hode _ _ y h₁ (by rw [← hm.cut]; exact h₃.le) e he
  have h₆ := seedSourceCut_mem q low z.1
  rw [abs_mul, abs_of_nonneg h₆.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) h₆.2).trans h₅

/-- Section 6.1: the source of the seed problem for the actual histories and a given layer. Let `k`
be the order of the source norm, `a` the exponent of the bounds of the approximation, `N₀` the
exponent of the angular localization and `B` the accuracy. There is a number `E`, which depends on
these numbers only, with the following property. Let the stage `r = 2 m - 2` of a history satisfy `E
+ 1 ≤ m` and `inwardCoreResidualStage 0 E ≤ r`, let the packet constant `d` and `ℓ = (aStar / 16) /
(Λ² N)` be positive, and let `T` be traces with the potential of the history. There is a number
`C₀`, which depends on `T` only. Let the gap be at most `D`, let `n ≥ 2` and `n + 1 < M₁ / D`, and
let `w` be a given expansion of the layer with residual of order `J ≥ E` on an interval of length `M
> E D`. Let `Q` be the layer potential `seedSourceLayer` of `w`. Then for all small `ε` and every
odd exponent of the rounding interval:

* `Q` satisfies the bounds `WaveActualLayer` of order `n` with the constant one, it is smooth near the unit
  sphere, and it vanishes near the points with `κ ≥ 2`;
* for all parameters `q` which belong to the pair, for every function `A` which represents `U + Q` on the
  outer interval and has the bounds `SeedTrialOpCorrection (k + 3) a`, and for every number
  `low ≥ 1 + ε² (M₁ log (1/ε) + C₀ + 1)`, the source `seedSourceField q A low`, with the function zero on the ball,
  belongs to the joined problem, and its norm of order `k`, with the supremum over the localized weights,
  is at most `ε ^ B`;
* for `low ≤ κ < K` this source is `ε d_b` times the undamped source of the outer prescription
  `seedInputsOuterSource` for the approximation `seedSourceCover (U + Q)`.

The two conditions on `A` are conclusions of `exists_seedTrialOpBase_of_budget`. -/
theorem exists_seedSource_source (k a N₀ B : ℕ) : ∃ E : ℕ, ∀ {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ}
    {aStar d : ℝ} {r : ℕ} (H : SeedTaperHistory hN hΛ aStar d r) (T : SeedTaperTraces H.family.atlas),
    T.inward = H.potential → 0 < d → 0 < seedTaperEll N Λ aStar → ∀ {m : ℕ}, r = 2 * m - 2 → E + 1 ≤ m →
    inwardCoreResidualStage 0 E ≤ r → ∃ C₀ ≥ (0 : ℝ), ∀ {D M₁ : ℝ}, 0 < D → 0 < M₁ →
      (∀ k, ∀ q ∈ H.family.atlas.dom k, T.gap k q ≤ D) → ∀ {n : ℕ}, 2 ≤ n → (n : ℝ) + 1 < M₁ / D →
      ∀ {M hi ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi} {hε₀ : ε₀ < 1} (hs : T.Small M hi ε₀ hM hhi hε₀),
        (E : ℝ) < M / D → ∀ {J : ℕ}, E ≤ J →
      ∀ {w : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ ε₀} → Lift → ℝ}
        (hw : hs.SeedSourceExpansion J w),
      ∃ η > (0 : ℝ), ∀ u : H.Index, u.eps < η →
          (∀ {R K' : ℝ}, 1 ≤ R → R * u.eps = u.radius →
            WaveActualLayer n 1 u.eps R K' (hs.seedSourceLayer hw.good M₁ u)) ∧
          (∀ (θ : Angles) (κ : ℝ) (v : UnitSphere), (∀ᶠ z in 𝓝 ((θ, κ, (v : Space)) : Cover),
            ContDiffAt ℝ ∞ (hs.seedSourceLayer hw.good M₁ u) z) ∧
              (2 ≤ κ → hs.seedSourceLayer hw.good M₁ u =ᶠ[𝓝 (θ, κ, (v : Space))] fun _ ↦ 0)) ∧
          ∀ q : JoinedParams, H.SeedSourceMatch u q → q.N₀ = N₀ → ∀ A : Smooth,
            SeedTrialOpCorrection (k + 3) a q A →
            SeedTrialOpRepresents q (H.seedSourceSum u (hs.seedSourceLayer hw.good M₁ u)) A →
            ∀ low : ℝ, 1 + u.eps ^ 2 * (M₁ * Real.log u.eps⁻¹ + C₀ + 1) ≤ low →
              ∃ h : ((0, seedSourceField q A low) : Ball × Smooth) ∈ q.sourceSpace,
                (∀ y₀ : UnitSphere, ‖q.seedSourceOf k y₀ ⟨_, h⟩‖ ≤ q.ε ^ B) ∧
                ∀ g : ℝ → ℝ, SeedTrialOpProfile q g → ∀ z : Slow, low ≤ q.ballKappa z.2 →
                  q.ballKappa z.2 < q.K → ∀ e : OrthonormalBasis (Fin 3) ℝ Space,
                    e 0 = (sphereNormalize z.2 : Space) →
                    (seedSourceField q A low : Outer → ℝ) (q.readPoint z) =
                      q.ε * q.amplitudeAt (hyperbolicRadius z.2) * seedInputsOuterSource q.α q.L q.K q.ε 0
                        q.Ω (seedRadialPotential q.α q.L g) (seedSourceCover (H.seedSourceSum u
                          (hs.seedSourceLayer hw.good M₁ u))) e z := by
  obtain ⟨N₁, M₂, hbound⟩ := exists_seedSourceField_bound (k + 1) a
  obtain ⟨E₀, M₃, hsmall⟩ := exists_seedSourceField_small k a (B + (N₀ + 6))
  obtain ⟨M₄, hdamp⟩ := exists_eps_le_seedTrialOpFarDamp
  refine ⟨E₀ + 1, fun {N Λ hN hΛ aStar d r} H T hT hd hℓ {m} hr hE hcore => ?_⟩
  obtain ⟨C₀, hC₀, h⟩ := H.exists_seedSource_approximation T hT hd hℓ (by omega : 1 ≤ m) hr
  refine ⟨C₀, hC₀, fun {D M₁} hD hM₁ hΓ {n} hn hnM {M hi ε₀ hM hhi hε₀} hs hMD {J} hJ {w} hw => ?_⟩
  obtain ⟨C, hC, η₁, hη₁, h⟩ := h hD hM₁ hΓ hn hnM (accuracy := ((E₀ + 1 : ℕ) : ℝ)) (Nat.cast_nonneg _)
    (by exact_mod_cast hE) hcore hs hMD (by exact_mod_cast hJ) hw
  let Ω₀ : ℝ := ‖(2 * Real.pi)⁻¹ • angularTime N‖
  obtain ⟨η₂, hη₂, hev⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((JoinedParams.eventually_norm_seedSourceOf_le k hℓ).and
      (eventually_seedTrialOpFar_place (k + 1) a (M₂ + M₃ + M₄) Ω₀ hℓ))
  replace hη₂ : 0 < η₂ := hη₂
  refine ⟨min η₁ (min η₂ (1 / (C + 1))), by positivity, fun u hu => ?_⟩
  have hε := u.eps_pos
  have hε₁ := (H.scales u).eps_le_one
  obtain ⟨hlay, hsm, hres⟩ := h u (hu.trans_le (min_le_left _ _))
  refine ⟨hlay, hsm, fun q hm hN₀ A hA hAU low hlow => ?_⟩
  have hsm' (θ : Angles) (κ : ℝ) (v : UnitSphere) :
      ContDiffAt ℝ ∞ (hs.seedSourceLayer hw.good M₁ u) (θ, κ, (v : Space)) :=
    (hsm θ κ v).1.self_of_nhds
  obtain ⟨hnorm, hplace⟩ := hev (show u.eps ∈ Ioo 0 η₂ from
    ⟨hε, hu.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩)
  obtain ⟨-, -, hαM, hpl⟩ := hplace u.exponent u.odd_exponent u.abs_exponent_sub_le q hm.eps hm.ell
    hm.alpha (by rw [hm.omega]) A hA
  -- the size of the parameters
  have hq := q.eps_pos
  have h20 : q.ε ≤ 1 / 20 := by
    rw [hm.eps]
    exact (H.scales u).eps_le
  have h4 : 4 ≤ q.ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hq]
    linarith only [h20]
  have h1 : 1 ≤ q.ε⁻¹ := by linarith only [h4]
  have hsq : q.ε ^ 2 ≤ 1 / 20 := by
    rw [pow_two]
    exact (mul_le_of_le_one_left hq.le (h20.trans (by norm_num))).trans h20
  have hα {M : ℕ} (hM : M ≤ M₂ + M₃ + M₄) : q.α * q.ε⁻¹ ^ M ≤ 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1 hM) q.alpha_pos.le).trans hαM
  have hlog : 0 ≤ q.ε ^ 2 * (M₁ * Real.log u.eps⁻¹ + C₀) :=
    mul_nonneg (sq_nonneg _) (add_nonneg (mul_nonneg hM₁.le (Real.log_nonneg
      ((one_le_inv₀ hε).2 hε₁))) hC₀)
  have hlow₀ : 1 + q.ε ^ 2 * (M₁ * Real.log u.eps⁻¹ + C₀) + q.ε ^ 2 ≤ low := by
    rw [← hm.eps] at hlow
    refine le_trans (le_of_eq ?_) hlow
    rw [hm.eps]
    ring
  have hlow₁ : 1 + q.ε ^ 2 ≤ low := by linarith only [hlow₀, hlog]
  have hlow₂ : 17 / 20 + q.ε ^ 2 < low := by linarith only [hlow₁]
  have hall : SeedTrialOpFarAll (k + 1 + 2) q := by
    refine (hpl (0, 0, smallAxis 0) ⟨norm_smallAxis 0, ?_, ?_⟩).far.all
    · change 17 / 20 ≤ 1 + q.ε * 0
      norm_num
    · change 1 + q.ε * 0 ≤ q.K
      rw [mul_zero, add_zero]
      exact q.one_le_K
  have hpl' (z : Outer) (h₁ : ‖z.2.2‖ = 1) (h₂ : 17 / 20 ≤ 1 + q.ε * z.1) (h₃ : 1 + q.ε * z.1 ≤ q.K) :
      SeedTrialOpFarPlace (k + 1) a q A z := hpl z ⟨h₁, h₂, h₃⟩
  obtain ⟨hspread, -⟩ := hbound q A low hpl' (hα (by omega)) hlow₂ h4
  -- the values of the source
  have hCε : C * u.eps ^ (((E₀ + 1 : ℕ) : ℝ)) ≤ q.ε ^ E₀ := by
    have h₁ : u.eps < 1 / (C + 1) := hu.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [lt_div_iff₀ (by positivity)] at h₁
    have h₂ : C * u.eps ≤ 1 := by linarith only [h₁, hε]
    rw [Real.rpow_natCast, hm.eps, pow_succ]
    calc C * (u.eps ^ E₀ * u.eps) = C * u.eps * u.eps ^ E₀ := by ring
      _ ≤ 1 * u.eps ^ E₀ := mul_le_mul_of_nonneg_right h₂ (pow_pos hε _).le
      _ = _ := one_mul _
  have hval (z : Outer) (hz : ‖z.2.2‖ = 1) :
      |seedSourceCut q low z.1 * seedSourceAt q A z| ≤ q.ε ^ E₀ := by
    refine abs_cut_mul_le hℓ hm (M := k + 2) hall hsm' hAU hlow₁ (fun x h₁ h₂ => hdamp q x
      ⟨fun y hy hy' => (hall y hy hy').of_le (by omega), h₁, h₂⟩ (hα (by omega))) (pow_pos hq _).le
        (fun g hg hge hode θ κ y h₁ h₂ b hb => (hres g hg hge hode θ κ y ?_ h₂ b hb).trans hCε) hz
    rw [← hm.eps]
    refine lt_of_le_of_lt ?_ h₁
    rw [hm.eps] at hlow₀ ⊢
    linarith only [hlow₀]
  have hjet := hsmall q A low hpl' (hα (by omega)) hlow₂ h4 hval
  refine ⟨seedSourceField_mem hA.periodic hspread, fun y₀ => ?_, fun g hg z h₁ h₂ e he => ?_⟩
  · refine (hnorm u.exponent u.odd_exponent u.abs_exponent_sub_le q hm.eps hm.ell hm.alpha y₀ ⟨_, _⟩ rfl
      (q.ε ^ (B + (N₀ + 6))) (pow_pos hq _).le hjet).trans (le_of_eq ?_)
    rw [hN₀, pow_add q.ε B (N₀ + 6), mul_left_comm, ← mul_pow, inv_mul_cancel₀ hq.ne', one_pow, mul_one]
  · exact seedSourceField_readPoint (M := k + 2) hall hspread hg (H.seedSourceSum_base hℓ hsm' hAU
      (low := low - q.ε ^ 2) (by linarith only [hlow₁]) (by linarith only [h₁, h₂, pow_pos hq 2]))
        (sub_lt_self low (pow_pos hq 2)) h₁ h₂ e he

end SeedTaperHistory

end NLW
