module

public import NLW.Acoustic.OuterPhasePrimitiveOutSide
import NLW.Acoustic.OuterPhasePrimitiveDefect
import NLW.Acoustic.SeedTaperRadialJets
import NLW.Acoustic.SeedWaveCoefficient
import NLW.Angular.InwardRadialReplacement
import NLW.Radial.CutScale
import NLW.Radial.LogDerivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The coefficient `(κ - 1 / R)₊` for `κ ≤ 1` and the descriptions of the profile

Theorem 2, (2.11): in the transition and on the outgoing side one uses `R = 1 + O(ε)`. The module
states the two descriptions of a profile by a history which are used for (2.11), and proves the
first inequality from the outgoing one, if `R ≥ 1 / 2`. The number `a` in the bounds of the radial
derivatives by `a ε` is fixed before `ε`.
-/

public section

noncomputable section

open Filter Function Set
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space
local notation "Seed" => Angles × ℝ × Space

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r : ℕ}

/-- The description of a profile `Gc` by the inward waves at one point `(θ, κ, n)`: near the point
and on the orbit of the clock, it is the tapered inward potential of the history plus a profile `E`
which has the description without waves with the second radial derivative `b` and an error `η`,
where `κ² η ≤ τ`, `-τ ≤ 2 κ² b ≤ 2` and `κ² |∂_κ E| ≤ a ε`. The number `b` is the contribution of
the layer near `κ = 1`, which is nonnegative up to small terms but not small. -/
@[expose] def OuterPhaseInwardCloseAt (H : SeedTaperHistory hN hΛ aStar d r) (u : H.Index) (a τ : ℝ)
    (Gc : Seed → ℝ) (θ : Angles) (κ : ℝ) (n : UnitSphere) : Prop :=
  ∃ (E : Profile → ℝ) (b η : ℝ) (w : ℕ → OuterPhaseWave), (0 ≤ η ∧ κ ^ 2 * η ≤ τ) ∧
    (-τ ≤ 2 * κ ^ 2 * b ∧ 2 * κ ^ 2 * b ≤ 2) ∧ OuterPhaseLeading u.radius u.eps η 0 b ∅ w E κ n ∧
    κ ^ 2 * |fderiv ℝ E (0, κ, (n : Space)) (0, 1, 0)| ≤ a * u.eps ∧
    rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ Gc =ᶠ[𝓝 (0, κ, (n : Space))]
      fun q ↦ rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (H.tapered u) q + E q

/-- The hypothesis on a profile `Gc` on the inward side: the description `OuterPhaseInwardCloseAt`
at every point with `1 - ε² ≤ κ ≤ K`. -/
@[expose] def OuterPhaseInwardClose (H : SeedTaperHistory hN hΛ aStar d r) (u : H.Index) (a τ : ℝ)
    (Gc : Seed → ℝ) : Prop :=
  ∀ (θ : Angles), ∀ κ ∈ Icc (1 - u.eps ^ 2) (radialCut u.eps), ∀ n : UnitSphere,
    H.OuterPhaseInwardCloseAt u a τ Gc θ κ n

/-- The description of a profile `Gc` by the outgoing waves at one point `(θ, κ, n)`: near the point
and on the orbit of the clock, `Gc` is the sum of a function `g(κ)` with `|2 g' - 1| ≤ τ`,
`2 g' ≤ 1 + a ε`, `|g''| ≤ 1` and `1 + 2 κ g'' ≥ -τ`, of `ε²` times the primitives of the outgoing
waves with their cutoffs, and of a profile `E` with the description without waves, an error at most
`τ` and `|∂_κ E| ≤ a ε`. -/
@[expose] def OuterPhaseOutgoingCloseAt (H : SeedTaperHistory hN hΛ aStar d r) (u : H.Index) (a τ : ℝ)
    (Gc : Seed → ℝ) (θ : Angles) (κ : ℝ) (n : UnitSphere) : Prop :=
  ∃ (g : ℝ → ℝ) (E : Profile → ℝ) (η : ℝ) (w : ℕ → OuterPhaseWave), ContDiffAt ℝ 2 g κ ∧
    (|2 * deriv g κ - 1| ≤ τ ∧ 2 * deriv g κ ≤ 1 + a * u.eps) ∧ |deriv (deriv g) κ| ≤ 1 ∧
    -τ ≤ 1 + 2 * κ * deriv (deriv g) κ ∧ (0 ≤ η ∧ η ≤ τ) ∧
    OuterPhaseLeading u.radius u.eps η 0 0 ∅ w E κ n ∧
    |fderiv ℝ E (0, κ, (n : Space)) (0, 1, 0)| ≤ a * u.eps ∧
    rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ Gc =ᶠ[𝓝 (0, κ, (n : Space))] fun q ↦ g q.2.1 +
      ∑ x ∈ H.outerPhaseActiveSet u n, u.eps ^ 2 * outerPhaseProfile
        (outerPhaseExpandTerm u.radius (H.outerPhaseOutgoingProfile u x))
          (rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (H.outerPhaseOutgoingPhase u x)) q + E q

/-- The hypothesis on a profile `Gc` on the transition and the outgoing side: the description
`OuterPhaseOutgoingCloseAt` at every point with `-1/4 ≤ κ ≤ 1`. -/
@[expose] def OuterPhaseOutgoingClose (H : SeedTaperHistory hN hΛ aStar d r) (u : H.Index) (a τ : ℝ)
    (Gc : Seed → ℝ) : Prop :=
  ∀ (θ : Angles), ∀ κ ∈ Icc (-(1 / 4 : ℝ)) 1, ∀ n : UnitSphere, H.OuterPhaseOutgoingCloseAt u a τ Gc θ κ n

variable (H : SeedTaperHistory hN hΛ aStar d r)

/-- The derivative of the radial potential for small `ε` and `1 / 2 ≤ κ ≤ K`: `2 κ G_b'` is within
`C ε² κ` of one. The constant and the bound on `ε` depend on the history with `ℓ > 0`. -/
theorem exists_outerPhase_radial_linear (hℓ : 0 < seedTaperEll N Λ aStar) : ∃ C ≥ (0 : ℝ), ∃ δ > (0 : ℝ),
    ∀ u : H.Index, u.eps < δ → ∀ κ ∈ Icc (1 / 2 : ℝ) (radialCut u.eps),
      |2 * κ * deriv (H.radialPotential u) κ - 1| ≤ C * (u.eps ^ 2 * κ) := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_eventually_seed_wave_radial_log_jet 0 hℓ
    (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨δ, hδ, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h₀
  refine ⟨C₀ * seedTaperEll N Λ aStar, mul_nonneg hC₀ hℓ.le, δ, hδ, fun u hu κ hκ ↦ ?_⟩
  have he := u.eps_pos
  have k₀ := hs ⟨he, hu⟩
  have hκp : 0 < κ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le hκ.1
  have hα := (H.scales u).alpha_pos
  have hL : 0 < u.eps ^ 2 * seedTaperEll N Λ aStar := mul_pos (pow_pos he 2) hℓ
  have b₀ : |κ * H.radialVelocity u κ - 1| ≤ C₀ * (u.eps ^ 2 * seedTaperEll N Λ aStar * κ) :=
    k₀ u.alpha hα (H.scales u).alpha_lt (H.scales u).round (H.scales u).log_round (H.slope u)
      (H.slope_smooth u).1 (H.slope_ode u) (H.slope_compare u) κ
        ⟨hκ.1, hκ.2.trans (by linarith only [radialCut_pos he])⟩
  have h₂ : deriv (H.radialPotential u) κ = H.radialVelocity u κ / 2 :=
    (hasDerivAt_inwardRadialPotential hα hL (H.slope_smooth u).1 hκp).deriv
  have h₃ : 2 * κ * deriv (H.radialPotential u) κ - 1 = κ * H.radialVelocity u κ - 1 := by
    rw [h₂]
    ring
  rw [h₃]
  refine b₀.trans_eq ?_
  ring

/-- The first inequality of (2.11) for `-1/4 ≤ κ ≤ 1`. For a history with `N ≥ 2457600`, `a ≥ 0` and
all small `ε`, depending on the history: a profile `Gc` which on the orbit of the clock through `θ`
is near the point the sum of a function `g(κ)` with `2 g' ≤ 1 + a ε`, of `ε²` times the primitives
of the outgoing waves and of `E` with `|∂_κ E| ≤ a ε` satisfies `(κ - 1 / R)₊ ≤ 3 (3 a + 8 c + 8) ε`
with `c = 491520³`, if `R ≥ 1 / 2` at the point. -/
theorem exists_outerPhase_outgoing_defect (hN' : 2457600 ≤ N) : ∃ δ₀ > (0 : ℝ),
    ∀ u : H.Index, u.eps < δ₀ → ∀ (Gc : Seed → ℝ) (θ : Angles), ∀ κ ∈ Icc (-(1 / 4 : ℝ)) 1, ∀ (n : UnitSphere)
      (g : ℝ → ℝ) (E : Profile → ℝ) {a : ℝ}, 0 ≤ a → DifferentiableAt ℝ g κ →
        DifferentiableAt ℝ E (0, κ, (n : Space)) → 2 * deriv g κ ≤ 1 + a * u.eps →
        |fderiv ℝ E (0, κ, (n : Space)) (0, 1, 0)| ≤ a * u.eps →
        (rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ Gc =ᶠ[𝓝 (0, κ, (n : Space))] fun q ↦ g q.2.1 +
          ∑ x ∈ H.outerPhaseActiveSet u n, u.eps ^ 2 * outerPhaseProfile
            (outerPhaseExpandTerm u.radius (H.outerPhaseOutgoingProfile u x))
              (rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ (H.outerPhaseOutgoingPhase u x)) q + E q) →
        1 / 2 ≤ phaseGraphRadial (rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ Gc) (0, κ, (n : Space)) →
        max (κ - 1 / phaseGraphRadial (rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ Gc)
          (0, κ, (n : Space))) 0 ≤ 3 * (3 * a + 8 * outerPhaseExpandConst + 8) * u.eps := by
  obtain ⟨K, hK, hact⟩ := H.exists_outerPhaseOutgoing_active hN'
  have hN₀ : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hΛ₁ : (1 : ℝ) ≤ Λ := by exact_mod_cast (by norm_num : 1 ≤ 4).trans hΛ
  have hc : 0 ≤ outerPhaseExpandConst := zero_le_one.trans one_le_outerPhaseExpandConst
  refine ⟨1 / (N * K + 1), by positivity, ?_⟩
  intro u hu Gc θ κ hκ n g E a ha hg hE hg₁ hE₁ hG hR
  have he := u.eps_pos
  have hsmall : N * K * u.eps ≤ 1 := by
    have h := hu.le
    rw [le_div_iff₀ (by positivity)] at h
    linarith only [h, he]
  have hactive := hact u θ κ ⟨by linarith only [hκ.1], hκ.2⟩ n
  have h := abs_outerPhase_radial_sub_le he hΛ₁ hN₀ hc zero_le_one hK hg hactive.bound hactive.waves hE hE₁ hG
  refine outerPhase_coefficient_near (a := 3 * a + 8 * outerPhaseExpandConst + 8) (by positivity) he.le hR ?_
    ?_ le_rfl
  · have h₁ := (abs_le.mp h).2
    change 2 * fderiv ℝ (rayGeomSlice (u.eps⁻¹ • seedTaperRates N) θ Gc) (0, κ, (n : Space)) (0, 1, 0) ≤ _
    have h₂ : N * K * u.eps * (4 * u.eps) ≤ 1 * (4 * u.eps) :=
      mul_le_mul_of_nonneg_right hsmall (by positivity)
    linarith only [h₁, h₂, hg₁]
  · have : 0 ≤ (3 * a + 8 * outerPhaseExpandConst + 8) * u.eps := by positivity
    linarith only [this, hκ.2]

end SeedTaperHistory

end NLW
