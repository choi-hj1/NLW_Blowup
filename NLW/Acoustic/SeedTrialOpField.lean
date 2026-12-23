module

public import NLW.Acoustic.SeedTrialOpSetup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The trial operator of the ball in the local norms

Proof of Lemma 6.2 in the ball. The operator of a trial field in the ball, on the actual radial
background, is estimated at every point with `ρ ≤ ρ_+ + 1` by the derivatives in the hyperbolic
chart recentered at the point. These are the pointwise quantities of the uniformly local norms. The
bounds are polynomial in `1 / ε`, uniformly in the point, although the reciprocal of `W_b` is
exponentially large.
-/

public section

open Filter Set
open scoped BigOperators ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "ST" => ℝ × Space
local notation "Slow" => Angles × Space

variable {g : ℝ → ℝ} {v w u : Slow → ℝ}

private theorem cast_le_infty (n : ℕ) : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top

private theorem contDiff_orbit {n : ℕ∞ω} (hv : ContDiff ℝ n v) (ε : ℝ) (Ω θ : Angles) :
    ContDiff ℝ n (seedInputsOrbit ε Ω v θ) :=
  hv.comp (((contDiff_fst.smul contDiff_const).add contDiff_const).prodMk contDiff_snd)

/-- The undamped ball prescription is the operator of the frame jets. -/
theorem seedInputsBallTrial_zero (α ε : ℝ) (Ω : Angles) (g : ℝ → ℝ)
    (b : OrthonormalBasis (Fin 3) ℝ Space) (v u : Slow → ℝ) (z : Slow) :
    seedInputsBallTrial α ε 0 Ω g b v u z =
      seedTrialOperator α (α * ε / 2)
        (acousticInteriorCartesianFirst b (fun q : ST => hyperboloidReferenceHeight g q.2) (0, z.2))
        (acousticInteriorCartesianFirst b (seedInputsOrbit ε Ω v z.1) (0, z.2))
        (acousticInteriorCartesianFirst b (seedInputsOrbit ε Ω u z.1) (0, z.2))
        (acousticInteriorCartesianSecond b (fun q : ST => hyperboloidReferenceHeight g q.2) (0, z.2))
        (acousticInteriorCartesianSecond b (seedInputsOrbit ε Ω u z.1) (0, z.2)) := by
  simp only [seedInputsBallTrial, zero_mul, add_zero]

/-- The ball prescription in the chart recentered at `x` is the same formula for
the fields in that chart. -/
theorem seedInputsBallTrial_boost (α ε : ℝ) (Ω : Angles) (b : OrthonormalBasis (Fin 3) ℝ Space)
    (hg : ContDiff ℝ ∞ g) (hge : Function.Even g) (hv : ContDiff ℝ 1 v) (hu : ContDiff ℝ 2 u)
    (x : Space) (z : Slow) :
    seedBoostField x (seedInputsBallTrial α ε 0 Ω g b v u) z =
      seedTrialOperator α (α * ε / 2)
        (acousticInteriorCartesianFirst b (seedTrialOpChartBase g x) (0, z.2))
        (acousticInteriorCartesianFirst b (seedInputsOrbit ε Ω (seedBoostField x v) z.1) (0, z.2))
        (acousticInteriorCartesianFirst b (seedInputsOrbit ε Ω (seedBoostField x u) z.1) (0, z.2))
        (acousticInteriorCartesianSecond b (seedTrialOpChartBase g x) (0, z.2))
        (acousticInteriorCartesianSecond b (seedInputsOrbit ε Ω (seedBoostField x u) z.1)
          (0, z.2)) := by
  have hG : ContDiff ℝ ∞ (fun q : ST => hyperboloidReferenceHeight g q.2) :=
    (contDiff_hyperboloidReferenceHeight hg hge).comp contDiff_snd
  have h := seedTrialOperator_comp_boost α (α * ε / 2) b b (z := ((0 : ℝ), z.2)) (c := -x)
    (hG.contDiffAt.of_le (by simp))
    ((contDiff_orbit hv ε Ω z.1).differentiable one_ne_zero _)
    (contDiff_orbit hu ε Ω z.1).contDiffAt
  exact (seedInputsBallTrial_zero α ε Ω g b v u (z.1, joinedHyperboloidBoost z.2 (-x))).trans h.symm

/-- A bound with every larger size gives the bound with the size. -/
theorem seedTrialOp_le_mul_of_forall_gt {a K S : ℝ} (hK : 0 ≤ K) (h : ∀ T > S, a ≤ K * T) :
    a ≤ K * S := by
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have h1 := h (S + δ / (K + 1)) (by have := div_pos hδ (by linarith : 0 < K + 1); linarith)
  have h2 : K * (δ / (K + 1)) ≤ δ := by
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    nlinarith
  linarith

/-- Proof of Lemma 6.2 in the ball: the operator of the trial field in the ball on the actual radial
background. There is an exponent `N`, which depends only on `m`, such that for all small `ε`, every
admissible exponent `p`, every point with `ρ ≤ ρ_+ + 1`, and trial fields `v, w` such that, in the
chart recentered at the point, the derivatives through order `m` of their first derivatives (along
the clock and along the frame) are at most one there, the derivatives through order `m` satisfy

* `op(v) u` is at most `ε ^ (-N)` times the derivatives of `u` through order `m + 2`;
* `op(v) u - op(w) u` is at most `ε ^ (-N)` times the bound `η` of the derivatives through
  order `m` of the first derivatives of `v - w`, times the derivatives of `u` through
  order `m + 2`.

For `m = 0` this is the pointwise Lipschitz bound of Lemma 6.2. No global norm of the fields is
used. -/
theorem exists_seedInputsBallTrial_lipschitz (m : ℕ) : ∃ N : ℕ, ∀ ℓ Ω₀ : ℝ, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      let α : ℝ := 2 / ((p : ℝ) - 1)
      let L := ε ^ 2 * ℓ
      ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → Function.Even g →
        (∀ x ≠ 0, HasDerivAt (deriv g) (radialField α x (deriv g x)) x) →
        ∀ (b : OrthonormalBasis (Fin 3) ℝ Space) (Ω : Angles), ‖Ω‖ ≤ Ω₀ →
        ∀ v w u : Slow → ℝ, ContDiff ℝ (m + 1 : ℕ) v → ContDiff ℝ (m + 1 : ℕ) w →
          ContDiff ℝ (m + 2 : ℕ) u →
        ∀ (θ : Angles) (x : Space), Real.arsinh ‖x‖ ≤ radialXi α L (radialCut ε) + 1 →
        SeedTrialOpChartJets m 1 ε Ω b v θ x → SeedTrialOpChartJets m 1 ε Ω b w θ x →
        ∀ η S : ℝ, SeedTrialOpChartJets m η ε Ω b (v - w) θ x →
          (∀ i ≤ m + 2, ‖seedHyperbolicJet i u θ x‖ ≤ S) →
        SeedTrialOpJet m (seedBoostField x (seedInputsBallTrial α ε 0 Ω g b v u)) (θ, 0)
            (ε⁻¹ ^ N * S) ∧
          SeedTrialOpJet m (seedBoostField x fun z =>
            seedInputsBallTrial α ε 0 Ω g b v u z - seedInputsBallTrial α ε 0 Ω g b w u z) (θ, 0)
            (ε⁻¹ ^ N * η * S) := by
  obtain ⟨k, hsetup⟩ := exists_seedTrialOp_setup m
  obtain ⟨C₂, hC₂, harg⟩ := exists_seedTrialOpArg_orbit m
  obtain ⟨N, hN⟩ := exists_seedTrialOperator_lipschitz (n := 3) (E := Slow) m (k + 5)
  refine ⟨N, fun ℓ Ω₀ hℓ => ?_⟩
  filter_upwards [self_mem_nhdsWithin, hsetup (C₂ + |Ω₀|) ℓ Ω₀ hℓ] with ε hε hs₀
  intro p hp hround α L g hg hge hode b Ω hΩ v w u hv hw hu θ x hx hv1 hw1 η S hη hS
  obtain ⟨hbig, hα, hs₁⟩ := hs₀ p hp hround
  obtain ⟨hs, hP, hF, hgv, hgw⟩ := hs₁ g hg hge hode b Ω hΩ v w hv hw θ x hx hv1 hw1 η hη
  have h1 : 1 ≤ ε⁻¹ := hs.one_le
  have h0 : 0 ≤ ε⁻¹ := hs.nonneg
  have hη0 : 0 ≤ η := hs.eta
  have hS0 : 0 ≤ S := (norm_nonneg _).trans (hS 0 (Nat.zero_le _))
  have hΩ' : ‖ε⁻¹ • Ω‖ ≤ ε⁻¹ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg h0, sq]
    exact mul_le_mul_of_nonneg_left (hΩ.trans ((le_abs_self _).trans (by linarith))) h0
  have hsU : ContDiff ℝ (m + 2 : ℕ) (seedBoostField x u) :=
    contDiff_seedBoostField x (cast_le_infty _) hu
  have hvb (f : Slow → ℝ) (hf : ContDiff ℝ (m + 1 : ℕ) f) (z : Slow) :=
    seedInputsBallTrial_boost α ε Ω b hg hge (hf.of_le (by exact_mod_cast Nat.le_add_left 1 m))
      (hu.of_le (by exact_mod_cast Nat.le_add_left 2 m)) x z
  have main (T : ℝ) (hT : S < T) :
      SeedTrialOpJet m (seedBoostField x (seedInputsBallTrial α ε 0 Ω g b v u)) (θ, 0)
          (ε⁻¹ ^ N * T) ∧
        SeedTrialOpJet m (seedBoostField x fun z =>
          seedInputsBallTrial α ε 0 Ω g b v u z - seedInputsBallTrial α ε 0 Ω g b w u z) (θ, 0)
          (ε⁻¹ ^ N * η * T) := by
    have hT0 : 0 < T := hS0.trans_lt hT
    have hA := harg b ε Ω θ 2 (by linarith [abs_nonneg Ω₀]) hΩ' hsU fun i hi => (hS i hi).trans hT.le
    have hle : ε⁻¹ ^ (2 * 2 + 1) * T ≤ ε⁻¹ ^ (k + 5) * T :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (by omega)) hT0.le
    obtain ⟨h2, h3⟩ := hN hs (hP.mono h1 (by omega : k ≤ k + 5))
      (hF.mono h1 hη0 (by omega : k ≤ k + 5)) hgv hgw hT0
      ⟨hA.time.mono hle, fun i => (hA.space i).mono hle, fun i j => (hA.hess i j).mono hle,
        fun i => (hA.mixed i).mono hle, hA.second.mono hle⟩
    refine ⟨h2.congr (Eventually.of_forall fun z => hvb v hv z), (h3.mono ?_).congr
      (Eventually.of_forall fun z => congrArg₂ (· - ·) (hvb v hv z) (hvb w hw z))⟩
    have h4 : ε * η ≤ η := mul_le_of_le_one_left hη0 hs.eps_le
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 (pow_nonneg h0 N)) hT0.le
  have hK : 0 ≤ ε⁻¹ ^ N := pow_nonneg h0 N
  exact ⟨.of_forall_le (main (S + 1) (by linarith)).1.smooth fun i hi =>
      seedTrialOp_le_mul_of_forall_gt hK fun T hT => (main T hT).1.le i hi,
    .of_forall_le (main (S + 1) (by linarith)).2.smooth fun i hi =>
      seedTrialOp_le_mul_of_forall_gt (mul_nonneg hK hη0) fun T hT => (main T hT).2.le i hi⟩

end NLW
