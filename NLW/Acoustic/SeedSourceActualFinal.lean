module

public import NLW.Acoustic.SeedSourceActualMain
public import NLW.Acoustic.SeedSourceActualFirst
public import NLW.Acoustic.SeedTaperActual
public import NLW.Radial.WaveActualCoefficientHistory
import NLW.Acoustic.SeedTrialOpBaseActual
import NLW.Acoustic.SeedLinearizedRadialOperator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # The approximation and the source of the seed problem for the actual histories

Section 6.1. The inward histories of Sections 3.4 and 3.5 and the traces of Sections 4.1 and 4.2
exist for all small `ε`, uniformly in the odd exponents of the rounding interval. This file collects
what they give for the seed problem, with one approximation `U + Q`: the bounds which are used for
the large coefficient, the regularity, the period and the first derivatives of the approximation,
and the smallness of the normalized source of any prescribed order and accuracy.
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
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Slow

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}
  (H : SeedTaperHistory hN hΛ aStar d r)

/-- What the approximation `U + Q` of an actual history gives for the seed problem at one pair `u` of an `ε` and
an odd exponent. The numbers `Bd` are the bounds of the history, `W` is the class of the waves, `M₁`, `C₀` give the
position of the interior taper of the layer, `k` is the order of the wave coefficient and of the source, `a` the
exponent of the bounds of the outer representation, `N₀` the exponent of the angular localization and `B` the
accuracy. -/
structure SeedSourceData (k a N₀ B : ℕ) (Bd : ℕ → ℕ → ℕ → ℕ → ℝ) (W : JoinedWaveClass N) (M₁ C₀ : ℝ)
    (u : H.Index) (Q : Cover → ℝ) : Prop where
  /-- The bounds (3.30) of the history. -/
  history : WaveActualHistoryBounds Bd r (u.eps ^ (-1 / 128 : ℝ)) (H.packet u) (H.stage u)
  /-- The bounds of the layer in the scaled variables, with the constant one. -/
  layer : ∀ {R K' : ℝ}, 1 ≤ R → R * u.eps = u.radius → WaveActualLayer (k + 3) 1 u.eps R K' Q
  /-- The large coefficient `P₁ = χ (1/R_b - 1/R^app)` of the approximation extends from the unit
  sphere to a smooth function in the wave class of order `k`. -/
  wave : ∀ q : JoinedParams, H.SeedSourceMatch u q → ∃ P₁ : Smooth,
    (∀ z : Outer, ‖z.2.2‖ = 1 → (P₁ : Outer → ℝ) z = waveActualOuter q.ε q.α (q.ε ^ 2 * q.ℓ) q.v q.K
      (H.seedSourceSum u Q) z) ∧ q.IsWave k joinedConePrincipalConstant W P₁
  /-- The regularity of the approximation. -/
  smooth : ∀ x : Cover, u.start < x.2.1 → x.2.2 ≠ 0 →
    ContDiffAt ℝ ∞ (seedSourceCover (H.seedSourceSum u Q)) x
  /-- The approximation has period one in both angles. -/
  periodic : ∀ (i : Fin 2) (x : Cover), seedSourceCover (H.seedSourceSum u Q)
    (x.1 + Fin.cases (1, 0) (fun _ ↦ (0, 1)) i, x.2) = seedSourceCover (H.seedSourceSum u Q) x
  /-- The radial derivative of the approximation is positive, and its first derivatives are bounded. -/
  first : ∀ q : JoinedParams, H.SeedSourceMatch u q → ∀ g : ℝ → ℝ, SeedTrialOpProfile q g →
    ∀ low ≥ u.start, ∀ θ : Angles, ∀ κ ∈ Ioo low (3 / 2 * q.K), ∀ (y : UnitSphere)
      (e : OrthonormalBasis (Fin 3) ℝ Space), e 0 = (y : Space) →
      let a := acousticOuterFirst (scaledAcousticGraphJet (nullSphereRadius (q.α * q.L))
        (seedShellBase q.K q.ε q.Ω (seedRadialPotential q.α q.L g)
          (seedSourceCover (H.seedSourceSum u Q)) θ) 0 κ y e)
      1 / 2 / max 1 κ ≤ a.1 ∧ ‖a‖ ≤ 517
  /-- The source belongs to the joined problem, its norm is small, and for `low ≤ κ < K` it is `ε d_b` times
  the source `seedInputsOuterSource` of the outer prescription. -/
  source : ∀ q : JoinedParams, H.SeedSourceMatch u q → q.N₀ = N₀ → ∀ A : Smooth,
    SeedTrialOpCorrection (k + 3) a q A → SeedTrialOpRepresents q (H.seedSourceSum u Q) A →
    ∀ low : ℝ, 1 + u.eps ^ 2 * (M₁ * Real.log u.eps⁻¹ + C₀ + 1) ≤ low →
      ∃ h : ((0, seedSourceField q A low) : Ball × Smooth) ∈ q.sourceSpace,
        (∀ y₀ : UnitSphere, ‖q.seedSourceOf k y₀ ⟨_, h⟩‖ ≤ q.ε ^ B) ∧
        ∀ g : ℝ → ℝ, SeedTrialOpProfile q g → ∀ z : Slow, low ≤ q.ballKappa z.2 →
          q.ballKappa z.2 < q.K → ∀ e : OrthonormalBasis (Fin 3) ℝ Space,
            e 0 = (sphereNormalize z.2 : Space) →
            (seedSourceField q A low : Outer → ℝ) (q.readPoint z) =
              q.ε * q.amplitudeAt (hyperbolicRadius z.2) * seedInputsOuterSource q.α q.L q.K q.ε 0 q.Ω
                (seedRadialPotential q.α q.L g) (seedSourceCover (H.seedSourceSum u Q)) e z

/-- The correction `U + Q` has period `2 π` on the unit sphere if the layer has. -/
private theorem sum_periodic {u : H.Index} {Q : Cover → ℝ}
    (h₁ : ∀ θ κ (y : UnitSphere), Q (θ + (2 * Real.pi, 0), κ, y) = Q (θ, κ, y))
    (h₂ : ∀ θ κ (y : UnitSphere), Q (θ + (0, 2 * Real.pi), κ, y) = Q (θ, κ, y)) (θ : Angles) (κ : ℝ)
    (y : UnitSphere) : H.seedSourceSum u Q (θ + (2 * Real.pi, 0), κ, y) = H.seedSourceSum u Q (θ, κ, y) ∧
      H.seedSourceSum u Q (θ + (0, 2 * Real.pi), κ, y) = H.seedSourceSum u Q (θ, κ, y) := by
  have h (θ : Angles) : H.seedSourceSum u Q (θ, κ, (y : Space)) = (H.stage u r).sphereCorrection
      (H.packet u) (incidentLabels hN hΛ) r u.eps (κ, (y : Space), θ) + Q (θ, κ, (y : Space)) :=
    congrArg (· + Q (θ, κ, (y : Space))) ((H.stage u r).physicalCorrection_smul (H.packet u)
      (incidentLabels hN hΛ) r u.eps κ y θ)
  have e₁ : θ + (2 * Real.pi, 0) = (θ.1 + 2 * Real.pi, θ.2) := Prod.ext rfl (add_zero _)
  have e₂ : θ + (0, 2 * Real.pi) = (θ.1, θ.2 + 2 * Real.pi) := Prod.ext (add_zero _) rfl
  rw [h, h, h, h₁, h₂, e₁, e₂]
  exact ⟨congrArg (· + _) ((H.stage u r).sphereCorrection_periodic_fst (H.packet u) _ r u.eps κ y θ.2 θ.1),
    congrArg (· + _) ((H.stage u r).sphereCorrection_periodic_snd (H.packet u) _ r u.eps κ y θ.1 θ.2)⟩

/-- The bounds of all orders of a history, as one family. -/
private theorem exists_bounds : ∃ Bd : ℕ → ℕ → ℕ → ℕ → ℝ, (∀ n j b s, 0 ≤ Bd n j b s) ∧
    ∀ u : H.Index, WaveActualHistoryBounds Bd r (u.eps ^ (-1 / 128 : ℝ)) (H.packet u) (H.stage u) := by
  choose Bd hBd hf hs using H.weighted
  exact ⟨Bd, hBd, fun u n j b s ↦ ⟨fun q hq k i hi l hl w hw z ↦ hf n j b s q hq u k i hi l hl w hw z,
    fun q hq i hi l w hlw t ht y ↦ hs n j b s q hq u i hi l w hlw t ht y⟩⟩

variable {H} in
/-- The radius `S` of the joined problem is `J / ε`, and it is at least one. -/
theorem SeedSourceMatch.sphere {u : H.Index} {q : JoinedParams} (hq : H.SeedSourceMatch u q) :
    q.S * u.eps = u.radius ∧ 1 ≤ q.S := by
  have hS : q.S * u.eps = u.radius := by
    rw [← hq.radius, seedLinearized_nullSphereRadius_eq, hq.eps, mul_comm]
  refine ⟨hS, le_of_mul_le_mul_right ?_ u.eps_pos⟩
  rw [one_mul, hS]
  exact (H.scales u).eps_le_one.trans (H.one_le_radius u)

/-- Section 6.1: the correction `U + Q` of an actual history has an outer representation `A` with
the two conditions which are used in `SeedSourceData`. The exponent `a` depends on the order `k`
only. The layer has the bounds `WaveActualLayer` of order `k + 3` with the constant one, and `ε` is
small, depending on the history. -/
theorem exists_seedSource_representation (k : ℕ) : ∃ a ≥ 2, ∀ {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ}
    {aStar d : ℝ} {r : ℕ} (H : SeedTaperHistory hN hΛ aStar d r), 0 < seedTaperEll N Λ aStar →
    ∃ η > (0 : ℝ), ∀ u : H.Index, u.eps < η → ∀ Q : Cover → ℝ,
      (∀ {R K' : ℝ}, 1 ≤ R → R * u.eps = u.radius → WaveActualLayer (k + 3) 1 u.eps R K' Q) →
      ∀ q : JoinedParams, H.SeedSourceMatch u q → ∃ A : Smooth, SeedTrialOpCorrection (k + 3) a q A ∧
        SeedTrialOpRepresents q (H.seedSourceSum u Q) A := by
  obtain ⟨a, ha, h⟩ := exists_seedTrialOpBase_of_budget (k + 2)
  refine ⟨a, ha, fun {N Λ hN hΛ aStar d r} H hℓ ↦ ?_⟩
  obtain ⟨B₀, hB₀, hbud⟩ := H.exists_seedSource_budget (k + 2 + 2)
  obtain ⟨η, hη, hev⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h (incidentLabels hN hΛ) r
    (add_nonneg hB₀ zero_le_one) (seedTaperEll N Λ aStar) ‖(2 * Real.pi)⁻¹ • angularTime N‖ hℓ)
  refine ⟨η, hη, fun u hu Q hQ q hq ↦ ?_⟩
  obtain ⟨hS, hS₁⟩ := hq.sphere
  have h₁ := hev (⟨u.eps_pos, hu⟩ : u.eps ∈ Ioo 0 η)
  exact h₁ u.exponent u.odd_exponent u.abs_exponent_sub_le q hq.eps hq.ell hq.alpha (by rw [hq.omega])
    (a := u.start) (J := u.radius) (D := u.packetScale) (d := d) rfl (by rw [hq.alpha]; rfl) rfl
      (H.packet u) (H.stage u r) le_rfl (hbud _ (le_add_of_nonneg_right zero_le_one) u) Q
        ((hQ hS₁ hS).mono (le_add_of_nonneg_left hB₀))

end SeedTaperHistory

/-- The rates of the clock for angles of period one are at most one. -/
private theorem norm_rates_le {N : ℕ} (hN : 0 < N) : ‖(2 * Real.pi)⁻¹ • angularTime N‖ ≤ 1 := by
  have h₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h₂ : (2 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [Real.two_le_pi])
  have h₃ : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    norm_num
  have h₄ : ‖angularTime N‖ ≤ 1 := by
    have h₅ : 0 < 10 * (N : ℝ) := by positivity
    refine max_le ?_ ?_
    · change ‖1 / (10 * (N : ℝ))‖ ≤ 1
      rw [Real.norm_of_nonneg (by positivity), div_le_one h₅]
      linarith only [h₁]
    · change ‖Real.sqrt 2 / (10 * (N : ℝ))‖ ≤ 1
      rw [Real.norm_of_nonneg (by positivity), div_le_one h₅]
      linarith only [h₁, h₃]
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  exact (mul_le_of_le_one_left (norm_nonneg _) h₂).trans h₄

/-- Corollary 4.4 and Section 6.1 for an actual inward history and a given layer. Let `k` be the
order of the wave coefficient and of the source, `a` the exponent of the bounds of the outer
representation, `N₀` the exponent of the localization and `B` the accuracy. There is a number `E`
which depends on these numbers only. Then the order of the choices is: a history `H` of `r = 2 m -
2` stages with `E + 1 ≤ m`, `inwardCoreResidualStage 0 E ≤ r`, `d > 0` and `ℓ = (aStar / 16) / (Λ²
N) > 0`; the bounds `Bd` of the history and the class `W` of the waves; traces `T` with the
potential of the history; the constant `C₀`; a bound `D` of the gap, the position `M₁ > (k + 4) D`
of the interior taper, a logarithmic interval of length `M > E D`, and a given expansion `w` of the
layer on it with residual of order `J ≥ E`; then the range of `ε`. For every pair of a small `ε` and
an odd exponent of the rounding interval the approximation `U + Q`, with the layer potential `Q =
seedSourceLayer` of `w`, satisfies `SeedSourceData`. The part of `SeedSourceData` on the source is
for every outer representation `A` with the exponent `a`; the theorem
`exists_seedSource_representation` gives such a function. -/
theorem exists_seedSourceData_of_layer (k a N₀ B : ℕ) : ∃ E : ℕ, ∀ {N Λ : ℕ}, 56033280 ≤ N →
    ∀ {hN₁ : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ} (H : SeedTaperHistory hN₁ hΛ aStar d r), 0 < d →
    0 < seedTaperEll N Λ aStar → ∀ {m : ℕ}, r = 2 * m - 2 → E + 1 ≤ m → inwardCoreResidualStage 0 E ≤ r →
    ∃ (Bd : ℕ → ℕ → ℕ → ℕ → ℝ) (W : JoinedWaveClass N), (∀ n j b s, 0 ≤ Bd n j b s) ∧
      ∀ T : SeedTaperTraces H.family.atlas, T.inward = H.potential → ∃ C₀ ≥ (0 : ℝ),
      ∀ {D M₁ : ℝ}, 0 < D → 0 < M₁ → (∀ k, ∀ q ∈ H.family.atlas.dom k, T.gap k q ≤ D) →
        (k : ℝ) + 4 < M₁ / D →
      ∀ {M hi ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi} {hε₀ : ε₀ < 1} (hs : T.Small M hi ε₀ hM hhi hε₀),
        (E : ℝ) < M / D → ∀ {J : ℕ}, E ≤ J →
      ∀ {w : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ ε₀} → Lift → ℝ}
        (hw : hs.SeedSourceExpansion J w), ∃ η > (0 : ℝ), ∀ u : H.Index, u.eps < η →
          H.SeedSourceData k a N₀ B Bd W M₁ C₀ u (hs.seedSourceLayer hw.good M₁ u) := by
  obtain ⟨E, hE⟩ := SeedTaperHistory.exists_seedSource_source k a N₀ B
  refine ⟨E, fun {N Λ} hN {hN₁ hΛ aStar d r} H hd hℓ {m} hr hEm hcore ↦ ?_⟩
  obtain ⟨Bd, hBd, hbd⟩ := H.exists_bounds
  obtain ⟨W, hW⟩ := exists_isWave_of_history hN hΛ hN₁ k r hBd zero_le_one
  refine ⟨Bd, W, hBd, fun T hT ↦ ?_⟩
  obtain ⟨C₀, hC₀, hQ⟩ := hE H T hT hd hℓ hr hEm hcore
  refine ⟨C₀, hC₀, fun {D M₁} hD hM₁ hΓ hkM {M hi ε₀ hM hhi hε₀} hs hMD {J} hJ {w} hw ↦ ?_⟩
  obtain ⟨η₁, hη₁, hQ⟩ := hQ hD hM₁ hΓ (n := k + 3) (by omega) (by push_cast; linarith only [hkM]) hs hMD hJ
    hw
  obtain ⟨η₂, hη₂, hfirst⟩ := H.exists_seedSource_first hℓ zero_le_one
  obtain ⟨η₃, hη₃, hwave⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hW _ hℓ)
  refine ⟨min η₁ (min η₂ η₃), lt_min hη₁ (lt_min hη₂ hη₃), fun u hu ↦ ?_⟩
  obtain ⟨hlay, hsm, hsrc⟩ := hQ u (hu.trans_le (min_le_left _ _))
  have hu₂ : u.eps < η₂ := hu.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hu₃ : u.eps < η₃ := hu.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hε := u.eps_pos
  have hR : 1 ≤ u.radius / u.eps := by
    rw [le_div_iff₀ hε, one_mul]
    exact (H.scales u).eps_le_one.trans (H.one_le_radius u)
  have hRJ : u.radius / u.eps * u.eps = u.radius := div_mul_cancel₀ _ hε.ne'
  have hsm' (θ : Angles) (κ : ℝ) (v : UnitSphere) :
      ContDiffAt ℝ ∞ (hs.seedSourceLayer hw.good M₁ u) (θ, κ, (v : Space)) :=
    (hsm θ κ v).1.self_of_nhds
  have hl := hlay (K' := 8 * radialCut u.eps) hR hRJ
  refine ⟨hbd u, hlay, fun q hq ↦ ?_, fun x hx hx' ↦ contDiffAt_seedSourceCover hx'
    (H.seedSourceSum_contDiffAt hℓ hx (hsm' _ _ _)), fun i x ↦ seedSourceCover_periodic
      (fun θ κ y ↦ (H.sum_periodic hl.periodic₁ hl.periodic₂ θ κ y).1)
      (fun θ κ y ↦ (H.sum_periodic hl.periodic₁ hl.periodic₂ θ κ y).2) i x,
    fun q hq g hg low hlow θ κ hκ y e he ↦ ?_, hsrc⟩
  · obtain ⟨hS, hS₁⟩ := hq.sphere
    have h₁ := hlay (K' := q.K) hS₁ hS
    have h₂ := hwave (⟨hε, hu₃⟩ : u.eps ∈ Ioo 0 η₃)
    exact h₂ u.exponent u.odd_exponent u.abs_exponent_sub_le q hq.eps hq.ell hq.alpha hq.omega
      (a := u.start) (J := u.radius) (D := u.packetScale) (d := d) rfl (by rw [hq.alpha]; rfl) rfl hd
        (H.packet u) (H.profile u) (H.stage u) u.lossScale H.coeff (seedTaperEll N Λ aStar) (H.history u)
          (hbd u) r le_rfl _ ⟨h₁.periodic₁, h₁.periodic₂, fun w hw h₃ h₄ ↦ (h₁.jets w hw h₃ h₄).of_le
            (by omega)⟩
  have hl' : WaveActualLayer 1 1 u.eps (u.radius / u.eps) (8 * radialCut u.eps)
      (hs.seedSourceLayer hw.good M₁ u) :=
    ⟨hl.periodic₁, hl.periodic₂, fun w hw h₁ h₂ ↦ (hl.jets w hw h₁ h₂).of_le (by omega)⟩
  have hode : ∀ x ≠ 0, HasDerivAt (deriv g) (radialField u.alpha x (deriv g x)) x := by
    rw [hg.slope, ← hq.alpha]
    exact q.slope.seedSource_hasDerivAt q.alpha_pos (q.alpha_lt.trans (by norm_num))
  have hΩ : ‖q.Ω‖ ≤ 1 := by
    rw [hq.omega]
    exact norm_rates_le hN₁
  have hfin := hfirst u hu₂ _ hl' hsm' q.Ω hΩ g hg.smooth hg.even hode low
    hlow θ κ (by rw [← hq.cut]; exact hκ) y e he
  rw [hq.radius, hq.cut, hq.alpha, hq.scale, hq.eps]
  exact hfin

/-- Corollary 4.4 and Section 6.1 for the actual inward histories, without a hypothesis besides the
ranges of the parameters. The order of the choices is: `aStar` and `Λ₀`; then `N`, `Λ ≥ Λ₀` and the
packet constant `d`, which give `ℓ = (aStar / 16) / (Λ² N)`; then the order `k` of the wave
coefficient and of the source, the exponent `a` of the bounds of the outer representation, the
exponent `N₀` of the localization and the accuracy `B`; then the number `m ≥ m₀` of the stages `2 m
- 2` and the constant `c₀` of the graphs; then the history, its bounds `Bd`, the class `W` of the
waves, the traces and the constant `C₀`. The position `M₁` of the interior taper is arbitrary with
`M₁ > (k + 4) D`, where `D` is any bound of the gap of the traces; so it can be prescribed before
`B` and the number of stages if such a bound is known before them. Then follow the layer with an
expansion `w` whose residual is of order `J`, for any prescribed `J ≥ m₀`, and the range of `ε`. For
every pair of a small `ε` and an odd exponent `p` with `|p - (1 + 2 ε² ℓ exp (1/ε))| ≤ 1` the
approximation satisfies `SeedSourceData`. The statement for every given history and layer is
`exists_seedSourceData_of_layer`. -/
theorem exists_seedSourceData : ∃ (aStar : ℝ) (Λ₀ : ℕ), 0 < aStar ∧ aStar ≤ 1 ∧ 4 ≤ Λ₀ ∧
    ∀ {N Λ : ℕ} (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ), Λ₀ ≤ Λ → ∀ d : ℝ, 1 ≤ d →
      0 < seedTaperEll N Λ aStar ∧ ∀ k a N₀ B : ℕ, ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (J : ℕ) (c₀ : ℝ), m₀ ≤ J →
      ∃ (H : SeedTaperHistory (N := N) (Λ := Λ) ((by decide : 0 < (56033280 : ℕ)).trans_le hN) hΛ
          aStar d (2 * m - 2)) (Bd : ℕ → ℕ → ℕ → ℕ → ℝ) (W : JoinedWaveClass N)
        (T : SeedTaperTraces H.family.atlas) (C₀ : ℝ), T.inward = H.potential ∧ T.shift = c₀ ∧
        (∀ n j b s, 0 ≤ Bd n j b s) ∧ 0 ≤ C₀ ∧
        ∀ {D M₁ : ℝ}, 0 < D → (∀ k, ∀ q ∈ H.family.atlas.dom k, T.gap k q ≤ D) → ((k : ℝ) + 4) * D < M₁ →
        ∃ (M ε₀ : ℝ) (hM : 0 < M) (hε₀ : ε₀ < 1) (hs : T.Small M 4 ε₀ hM four_pos hε₀)
          (w : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ ε₀} → Lift → ℝ)
          (hw : hs.SeedSourceExpansion J w), ∃ η > (0 : ℝ), ∀ u : H.Index, u.eps < η →
            H.SeedSourceData k a N₀ B Bd W M₁ C₀ u (hs.seedSourceLayer hw.good M₁ u) := by
  obtain ⟨aStar, Λ₀, m₀, ha, ha₁, hΛ₀, h⟩ := exists_seedTaperInwardTraces
  refine ⟨aStar, Λ₀, ha, ha₁, hΛ₀, fun {N Λ} hN hΛ hΛN d hd ↦ ⟨?_, fun k a N₀ B ↦ ?_⟩⟩
  · obtain ⟨H₀, Be, η₀, -, hη₀, h⟩ := h hN hΛ hΛN d hd m₀ le_rfl
    exact (h η₀ hη₀ le_rfl).1.ell_pos
  obtain ⟨E, hE⟩ := exists_seedSourceData_of_layer k a N₀ B
  refine ⟨max m₀ (max (E + 1) (inwardCoreResidualStage 0 E + 1)), fun m hm J c₀ hJ ↦ ?_⟩
  have hm₁ : E + 1 ≤ m := ((le_max_left _ _).trans (le_max_right _ _)).trans hm
  have hm₂ : inwardCoreResidualStage 0 E + 1 ≤ m :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hm
  have hJE : E ≤ J := (Nat.le_succ E).trans (((le_max_left _ _).trans (le_max_right _ _)).trans hJ)
  obtain ⟨H₀, Be, η₀, -, hη₀, h⟩ := h hN hΛ hΛN d hd m ((le_max_left _ _).trans hm)
  obtain ⟨htr, h⟩ := h η₀ hη₀ le_rfl
  obtain ⟨I, hI, -, -, -, -, T, hT, -, -, hTs⟩ := h c₀
  obtain ⟨Bd, W, hBd, hE⟩ := hE hN (H₀.shrink η₀ hη₀) (zero_lt_one.trans_le hd) htr.ell_pos (m := m) rfl hm₁
    (by omega)
  obtain ⟨C₀, hC₀, hE⟩ := hE T (hT.trans hI)
  refine ⟨H₀.shrink η₀ hη₀, Bd, W, T, C₀, hT.trans hI, hTs, hBd, hC₀, fun {D M₁} hD hΓ hkM ↦ ?_⟩
  have hM : 0 < ((E : ℝ) + 1) * D := by positivity
  have hM₁ : 0 < M₁ := lt_of_le_of_lt (by positivity) hkM
  obtain ⟨ε₀, hε₀, hs, w, hw⟩ := T.exists_seedSourceExpansion (((E : ℝ) + 1) * D) 4 hM (by norm_num) J
  obtain ⟨η, hη, hdata⟩ := hE hD hM₁ hΓ ((lt_div_iff₀ hD).2 hkM) hs
    (by rw [mul_div_cancel_right₀ _ hD.ne']; linarith only) hJE hw
  exact ⟨_, ε₀, hM, hε₀, hs, w, hw, η, hη, hdata⟩

end NLW
