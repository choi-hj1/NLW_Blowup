module

public import NLW.Acoustic.RaySeedActualBall
public import NLW.Acoustic.OuterDampingSeedBase
public import NLW.Acoustic.OuterDampingAmbient

import NLW.Acoustic.RaySeedJetsChart
import NLW.Acoustic.RaySeedJetsLimit
import NLW.Acoustic.BaseFamilySeedEstLocal
import NLW.Radial.CutScale
import NLW.Radial.JoinedKernelSupports
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The words of all orders of the ball fields of the actual seed

The contraction in the proof of Proposition 6.1, for the comparison in Section 6.3. The fields on
the ball are read from the trial ball of radius `ε ^ Br` of the solver from the joined linear
theory. For every order `k` their derivatives of order at most `k` in the hyperbolic charts lose a
power `ε ^ (-c)` against the localized norms, where `c` depends only on `k`. So the words of length
at most `k` in the variables of the section have any prescribed size `ε ^ n`, if the order of the
solver is at least `k + 3` and `Br` is large. No power of the radius of the null sphere is lost.

* `exists_eventually_raySeedJets_smoothJet_le`: the derivatives of smooth joined fields.
* `exists_eventually_raySeedJets_trial_word_le`: the words of the trial fields.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Smooth" => joinedSmoothAlgebra (ℝ × ((ℝ × ℝ) × Space))
local notation "Torus" => (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))

/-- Section 6.1: for every order `k` there is an exponent `c`, which depends only on `k`, such that
for all small `ε`, for odd `p` with `|p - oddExponentParameter ℓ ε| ≤ 1` and `α = 2 / (p - 1)`, at
every center `a` with `κ ≥ 0.88`, the derivatives of order at most `k` of the function of a smooth
joined field, in the hyperbolic chart centered at `a`, are at most `ε ^ (-c)` times the localized
norm of order `m ≥ k + 3` of one center of the sphere. The threshold for `ε` depends on `k`, on `ℓ`
and on the bound `Ω₀` of the velocity. -/
theorem exists_eventually_raySeedJets_smoothJet_le (k : ℕ) : ∃ c : ℕ, ∀ (Ω₀ : ℝ) {ℓ : ℝ}, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → |q.Ω.1| + |q.Ω.2| ≤ Ω₀ →
        ∀ (y₀ : UnitSphere) (θ : Angles) (a : Space), ‖a‖ ≤ q.seedCoreRadius → ∃ y : UnitSphere,
          ∀ {m : ℕ}, k + 3 ≤ m → ∀ z : q.fieldSpace, ∀ i ≤ k,
            ‖seedHyperbolicJet i (q.readBall z.1 : Slow → ℝ) θ a‖ ≤
              q.ε⁻¹ ^ c * q.fieldNorm (some y) (q.fieldJet m (some y₀) z) := by
  obtain ⟨c, h⟩ := exists_eventually_seedLocalJetEnergy_le (k + 3)
  obtain ⟨C, hC, hsob⟩ := exists_seedHyperbolicJet_le_localEnergy k (r := 1 / 60) (by norm_num)
  refine ⟨c + 1, fun Ω₀ ℓ hℓ ↦ ?_⟩
  filter_upwards [h Ω₀ hℓ, (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).eventually_ge_atTop C] with ε h hCε
  rintro p hp hpr q rfl hqℓ hα hΩ y₀ θ a ha
  obtain ⟨y, hy⟩ := h p hp hpr q rfl hqℓ hα hΩ y₀ θ a ha
  refine ⟨y, fun {m} hm z i hi ↦ ?_⟩
  have hε₀ : 0 ≤ q.ε⁻¹ ^ c := pow_nonneg (inv_nonneg.2 q.eps_pos.le) c
  have hn : 0 ≤ q.fieldNorm (some y) (q.fieldJet m (some y₀) z) := q.slotNorm_nonneg _ _
  have hs : ContDiff ℝ (k + 3 : ℕ) (q.readBall z.1 : Slow → ℝ) :=
    (joinedSmoothAlgebra_contDiff _).of_le (by simp)
  refine (hsob _ hs θ a _ (mul_nonneg hε₀ hn) (hy hm z) i hi).trans ?_
  calc C * (q.ε⁻¹ ^ c * q.fieldNorm (some y) (q.fieldJet m (some y₀) z)) ≤
        q.ε⁻¹ * (q.ε⁻¹ ^ c * q.fieldNorm (some y) (q.fieldJet m (some y₀) z)) :=
        mul_le_mul_of_nonneg_right hCε (mul_nonneg hε₀ hn)
    _ = _ := by rw [pow_succ]; ring

open JoinedParams in
/-- The derivatives of order at most `k` of the trial fields in the hyperbolic charts centered at
points with `κ > low` are at most `ε ^ n`, for all small `ε`. -/
private theorem exists_eventually_trialJet_le (k : ℕ) : ∃ c : ℕ, ∀ (Ω₀ : ℝ) {ℓ : ℝ}, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → |q.Ω.1| + |q.Ω.2| ≤ Ω₀ →
        ∀ {n Br : ℕ}, c + n ≤ Br → ∀ {P₁ : Smooth} {m mid c' : ℕ} {y₀ : UnitSphere}
        {Ev Ed : q.FieldSlots m (some y₀) → q.Field 32 (some y₀) →L[ℝ] q.SourceSlots 0 (some y₀)}
        {src chirp : q.SupSource m y₀} {cap t t' d b : ℝ}
        (h : SeedTheory q P₁ m mid c' y₀ Ev Ed src chirp (q.ε ^ Br) cap t t' d b), k + 3 ≤ m →
        ∀ {low : ℝ}, 9 / 10 ≤ low →
        ∀ {rd : q.FieldSlots mid (some y₀) →ₗ[ℝ] (Torus × Space → ℝ)}, RaySeedReadout h low rd →
          (∀ u, ContDiff ℝ k (graphTrialSeedLift (rd u))) →
          ∀ φ ∈ dampingTrialFields h.solver rd, ∀ (θ : Angles) (x : Space),
            ‖x‖ < Real.sinh (radialXi q.α q.L low) → ∀ i ≤ k,
              ‖seedHyperbolicJet i φ θ x‖ ≤ q.ε ^ n := by
  obtain ⟨c, h⟩ := exists_eventually_raySeedJets_smoothJet_le k
  refine ⟨c, fun Ω₀ ℓ hℓ ↦ ?_⟩
  filter_upwards [h Ω₀ hℓ] with ε hε
  rintro p hp hpr q rfl hqℓ hα hΩ n Br hBr P₁ m mid c' y₀ Ev Ed src chirp cap t t' d b h hm low hlow
    rd hrd hreg φ ⟨u, hu, rfl⟩ θ x hx i hi
  obtain ⟨C, hbound⟩ := hrd.bounded
  have hxc : ‖x‖ ≤ q.seedCoreRadius := hx.le.trans (Real.sinh_le_sinh.2
    (radialXi_lt_of_kappa_lt q.alpha_pos q.L_pos (by norm_num) (by linarith only [hlow])).le)
  obtain ⟨y₁, hy₁⟩ := hε p hp hpr q rfl hqℓ hα hΩ y₀ θ x hxc
  have hD : 0 ≤ q.ε⁻¹ ^ c := pow_nonneg (inv_nonneg.2 q.eps_pos.le) c
  have hvalue (u : q.FieldSlots mid (some y₀)) (z : Slow) :
      |graphTrialSeedLift (rd u) z| ≤ C * ‖u‖ := by
    have h₁ := hbound u 0 (Nat.zero_le _) z
    rwa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h₁
  refine (raySeedJets_hyperbolicJet_le_of_mem_ball h.solver (val := q.seedValue) (i₀ := y₁) hD hreg
    hvalue (fun v z hz ↦ (hrd.value v z hz).trans
      (congrFun (q.lift_seedValue v) z).symm) hx hi (fun v ↦ ?_) hu).trans ?_
  · rw [q.lift_seedValue]
    exact hy₁ hm v i hi
  · change q.ε⁻¹ ^ c * q.ε ^ Br ≤ q.ε ^ n
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hBr
    rw [inv_pow, add_assoc, pow_add, inv_mul_cancel_left₀ (pow_ne_zero c q.eps_pos.ne')]
    exact pow_le_pow_of_le_one q.eps_pos.le q.eps_lt_one.le (Nat.le_add_right n j)

open JoinedParams in
/-- **The words of all orders of the trial fields** (Proposition 6.1, for Corollary 6.4). For every
order `k` there is an exponent `c`, which depends only on `k`, with the following property. Let the
hypotheses `SeedTheory` of the solver hold with the radius `ε ^ Br` of the trial ball, `c + n ≤ Br`,
and with an order `m ≥ k + 3`. Let `low ≥ 9 / 10`, and let `rd` be a readout with the properties
`RaySeedReadout` whose functions are all of class `C^k`. Then for all small `ε`, for odd `p` with
`|p - oddExponentParameter ℓ ε| ≤ 1` and `α = 2 / (p - 1)`, for every field `φ` read from the trial
ball, for every number `J` with `ε J = nullSphereRadius (α L)`, and at every point with height `low
< κ ≤ 2`, time angles `θ` and unit direction `y`: the function `z ↦ φ (dampingBallMap α L z)` of the
variables of the section is of class `C^k` at the point, and its words of length at most `k`, with
the rotations divided by `J`, are there at most `ε ^ n`. The threshold for `ε` depends on `k`, on
`ℓ` and on the bound `Ω₀` of the velocity, and not on `n`, `Br` or the readout.
-/
theorem exists_eventually_raySeedJets_trial_word_le (k : ℕ) : ∃ c : ℕ, ∀ (Ω₀ : ℝ) {ℓ : ℝ}, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → |q.Ω.1| + |q.Ω.2| ≤ Ω₀ →
        ∀ {n Br : ℕ}, c + n ≤ Br → ∀ {P₁ : Smooth} {m mid c' : ℕ} {y₀ : UnitSphere}
        {Ev Ed : q.FieldSlots m (some y₀) → q.Field 32 (some y₀) →L[ℝ] q.SourceSlots 0 (some y₀)}
        {src chirp : q.SupSource m y₀} {cap t t' d b : ℝ}
        (h : SeedTheory q P₁ m mid c' y₀ Ev Ed src chirp (q.ε ^ Br) cap t t' d b), k + 3 ≤ m →
        ∀ {low : ℝ}, 9 / 10 ≤ low →
        ∀ {rd : q.FieldSlots mid (some y₀) →ₗ[ℝ] (Torus × Space → ℝ)}, RaySeedReadout h low rd →
          (∀ u, ContDiff ℝ k (graphTrialSeedLift (rd u))) →
          ∀ φ ∈ dampingTrialFields h.solver rd, ∀ {J : ℝ}, q.ε * J = nullSphereRadius (q.α * q.L) →
            ∀ (θ : Angles) (y : UnitSphere) {κ : ℝ}, low < κ → κ ≤ 2 →
              let x : Phys := (κ, (θ, (y : Space)))
              ContDiffAt ℝ k (fun z : Phys ↦ φ (dampingBallMap q.α q.L z)) x ∧
                ∀ v : List AcousticMixedLetter, v.length ≤ k →
                  |dampingAmbientWord J (fun z : Phys ↦ φ (dampingBallMap q.α q.L z)) v x| ≤
                    q.ε ^ n := by
  obtain ⟨c, h⟩ := exists_eventually_trialJet_le k
  obtain ⟨C, hC, hword⟩ := exists_raySeedJets_ball_word_le k
  refine ⟨c + 1, fun Ω₀ ℓ hℓ ↦ ?_⟩
  filter_upwards [h Ω₀ hℓ, (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).eventually_ge_atTop C,
    tendsto_radialCut_atTop.eventually (eventually_ge_atTop (3 : ℝ))] with ε h hCε hK₃
  rintro p hp hpr q rfl hqℓ hα hΩ n Br hBr P₁ m mid c' y₀ Ev Ed src chirp cap t t' d b hS hm low
    hlow rd hrd hreg φ hφ J hJ θ y κ hκ hκ₂ x
  have hαL : 0 < q.α * q.L := mul_pos q.alpha_pos q.L_pos
  have hcap : q.α * q.L * (3 * radialCut q.ε) < 1 := q.cap
  have h₁ : q.α * q.L * 9 ≤ q.α * q.L * (3 * radialCut q.ε) :=
    mul_le_mul_of_nonneg_left (by linarith only [hK₃]) hαL.le
  have hαL₁ : q.α * q.L ≤ 1 / 8 := by linarith only [hcap, h₁, hαL]
  have hκ₁ : q.α * q.L * κ < 1 := by
    have h₂ := mul_le_mul_of_nonneg_left hκ₂ hαL.le
    linarith only [h₂, hαL₁]
  have hκ₀ : 0 < low := by linarith only [hlow]
  have hy : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.2
  -- The radius is at least that of the null sphere.
  have hR : 0 < nullSphereRadius (q.α * q.L) := nullSphereRadius_pos hαL (by linarith only [hαL₁])
  have hJ₀ : 0 < J := pos_of_mul_pos_right (hJ ▸ hR) q.eps_pos.le
  have hJ₁ : nullSphereRadius (q.α * q.L) ≤ J := by
    rw [← hJ]
    exact mul_le_of_le_one_left hJ₀.le q.eps_lt_one.le
  have hφk : ContDiff ℝ k φ := by
    obtain ⟨u, -, rfl⟩ := hφ
    exact hreg _
  have hx : ‖Real.sinh (radialXi q.α q.L κ) • (y : Space)‖ < Real.sinh (radialXi q.α q.L low) := by
    have h₂ : 0 ≤ Real.sinh (radialXi q.α q.L κ) := Real.sinh_nonneg_iff.mpr
      (radialXi_pos_of_mul_lt_one q.alpha_pos q.L_pos (hκ₀.trans hκ) hκ₁).le
    rw [norm_smul, hy, mul_one, Real.norm_eq_abs, abs_of_nonneg h₂]
    exact Real.sinh_lt_sinh.2 (radialXi_lt_of_kappa_lt q.alpha_pos q.L_pos hκ₀ hκ)
  have hjets := h p hp hpr q rfl hqℓ hα hΩ (n := n + 1)
    (by omega : c + (n + 1) ≤ Br) hS hm hlow hrd hreg φ hφ θ _ hx
  obtain ⟨hreg', hw⟩ := hword q.alpha_pos q.L_pos hαL₁ (by linarith only [hlow, hκ]) hκ₁
    hJ₁ hφk hjets
  refine ⟨hreg', fun v hv ↦ (hw v hv).trans ?_⟩
  calc C * q.ε ^ (n + 1) ≤ q.ε⁻¹ * q.ε ^ (n + 1) :=
        mul_le_mul_of_nonneg_right hCε (pow_nonneg q.eps_pos.le _)
    _ = q.ε ^ n := by rw [pow_succ', inv_mul_cancel_left₀ q.eps_pos.ne']

end NLW
