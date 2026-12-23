module

public import NLW.Acoustic.SeedLinearizedFamily
public import NLW.Acoustic.ShiftedSolvesActualFixed
import NLW.Acoustic.JoinedLinearSeedOperator
import NLW.Acoustic.SeedLinearizedCartesian
import NLW.Acoustic.SeedLinearizedContinuity
import NLW.Acoustic.SeedLinearizedGraphGap
import NLW.Acoustic.SeedLinearizedLevel
import NLW.Acoustic.SeedLinearizedNorm
import NLW.Acoustic.SeedTrialOpAction
import NLW.Acoustic.SeedTrialOpFamily
import NLW.Acoustic.SeedTrialOpSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The shifted linearization at the graph of a trial field

(2.12) and Section 6.5. The graph of a trial field of the seed is the sum of the radial background,
of the nonradial approximation and of `α ε / 2` times the trial field, which is a limit of smooth
joined fields. The operators of the smooth fields are small of order `M`, they converge in the norm
of the bounded operators from the fields of order `32` to the sources of order zero, and at every
point with `κ > low ≥ 1 - ε ^ (1/8) / 2` their values converge to those of the shifted linearization
at the graph. This is the hypothesis `ShiftedOperatorIdentity`, which is used for Theorem 3(i), with
the factor `θ = 1`.
-/

public section

open Filter Finset Set
open scoped BigOperators ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Cell" => Angles × Space
local notation "Cover" => Angles × ℝ × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "stdBasis" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- The function `A` of the outer variables represents the nonradial approximation `P` with its cutoff for
`low < κ < K`, in the coordinates of the ball. -/
@[expose] def SeedLinearizedRepresents (q : JoinedParams) (low : ℝ) (P : Cover → ℝ) (A : Smooth) : Prop :=
  ∀ y : Cell, low < q.ballKappa y.2 → q.ballKappa y.2 < q.K → (A : Outer → ℝ) (q.readPoint y) =
    (1 - acousticRamp (q.K / 4) (q.K / 2) (q.ballKappa y.2)) *
      P (y.1, q.ballKappa y.2, (sphereNormalize y.2 : Space))

/-- A function on the ball is a trial field on the points with `κ > low`: it is the limit there of the functions of
a sequence of smooth joined fields, whose localized norms of order `m` are at most `r`, and which is a Cauchy
sequence in the Hilbert norm of order `m`. -/
structure SeedLinearizedApprox (q : JoinedParams) (m : ℕ) (i₀ : Option UnitSphere) (low r : ℝ)
    (z : ℕ → q.fieldSpace) (f : Cell → ℝ) : Prop where
  le : ∀ k, ∀ y : UnitSphere, q.fieldNorm (some y) (q.fieldJet m i₀ (z k)) ≤ r
  cauchy : CauchySeq fun k => q.fieldJet m i₀ (z k)
  tendsto : ∀ y : Cell, low < q.ballKappa y.2 →
    Tendsto (fun k => (q.readBall (z k : Ball × Smooth) : Cell → ℝ) y) atTop (𝓝 (f y))

section Graph

variable {q : JoinedParams} {g : ℝ → ℝ} {low : ℝ} {P : Cover → ℝ} {A : Smooth}

/-- The hyperboloidal graph of the glued base of a function on the ball near a point with `κ > low`. -/
theorem seedLinearized_graph_eventuallyEq (hg : Function.Even g) (hP : SeedLinearizedRepresents q low P A)
    (hA : ∀ w : Outer, 9 / 10 * q.K < 1 + q.ε * w.1 → (A : Outer → ℝ) w = 0) (f : Cell → ℝ) {y : Cell}
    (hy : low < q.ballKappa y.2) :
    hyperboloidBaseGraph (seedTrialBase q.α q.L q.K q.ε g P f) =ᶠ[𝓝 y] fun y' =>
      (hyperboloidReferenceHeight g y'.2 + q.α * (q.outerPull A : Cell → ℝ) y') + q.α * q.ε / 2 * f y' := by
  have hK := q.K_pos
  have hc : ContinuousAt (fun y' : Cell => q.ballKappa y'.2) y :=
    (q.continuous_ballKappa.comp continuous_snd).continuousAt
  filter_upwards [hc.eventually (lt_mem_nhds hy)] with y' h₁
  have h₀ : q.ballKappa y'.2 < q.K → y'.2 ≠ 0 := by
    intro h h₂
    have h₃ := q.three_mul_K_lt_ballKappa_zero
    rw [← h₂] at h₃
    linarith only [h₃, h, hK]
  have hκ : 1 + q.ε * (q.readPoint y').1 = q.ballKappa y'.2 := by
    change 1 + q.ε * ((q.ballKappa y'.2 - 1) / q.ε) = _
    rw [mul_div_cancel₀ _ q.eps_pos.ne', add_sub_cancel]
  rw [seedLinearized_hyperboloidBaseGraph q.alpha_pos q.L_pos hK hg P f y' h₀, seedInputsGraph]
  have h₂ : (q.outerPull A : Cell → ℝ) y' = (1 - acousticRamp (q.K / 4) (q.K / 2) (q.ballKappa y'.2)) *
      P (y'.1, q.ballKappa y'.2, (sphereNormalize y'.2 : Space)) := by
    rcases lt_or_ge (q.ballKappa y'.2) q.K with h | h
    · rw [q.outerPull_eq A (by linarith only [h, hK]), hP y' h₁ h]
    · rw [q.outerPull_apply, hA _ (by rw [hκ]; linarith only [h, hK]), mul_zero,
        acousticRamp_eq_one (by linarith only [hK]) (by linarith only [h, hK]), sub_self, zero_mul]
  rw [h₂]
  rfl

end Graph

/-- A Cauchy sequence in a normed group. -/
private theorem cauchySeq_of_norm {X : Type*} [SeminormedAddCommGroup X] {f : ℕ → X}
    (h : ∀ t > (0 : ℝ), ∃ N, ∀ k ≥ N, ∀ k' ≥ N, ‖f k - f k'‖ < t) : CauchySeq f :=
  Metric.cauchySeq_iff.2 fun t ht => by
    obtain ⟨N, hN⟩ := h t ht
    exact ⟨N, fun k hk k' hk' => by rw [dist_eq_norm]; exact hN k hk k' hk'⟩

/-- (2.12) and Section 6.5: the operator identity which is used for Theorem 3(i) for the graph of a
trial field. Let `u` be a function of class `C²` on the ball which is a limit of smooth joined
fields with localized norms at most `η`, `0 < η ≤ ε ^ c`, of order `M + 8`, `M ≥ 10`, and let `|δ|,
|γ| ≤ η`. Then the shifted linearization at the hyperboloidal graph of the glued base of `u` is, on
the cylinder of the points with null height above `low`, where `1 - ε ^ (1/8) / 2 ≤ low < K`, the
joined operator with the large coefficient `P₁` and with small parts of order `M` and size `ε ^ (-c)
(α + η)`, in the sense of `ShiftedOperatorIdentity`, for the standard basis.

The hypotheses on the base are the conditions `SeedTrialOpCorrection` for the outer representation `A` of the
nonradial approximation `P`, that `A` vanishes for `κ > 0.9 K`, the condition `SeedTrialOpWaveBase` on `P₁`, and
`SeedLinearizedRepresents`. The exponent `c` depends only on `M` and on the exponent `a ≥ 2` in these conditions. -/
theorem exists_seedLinearized_shiftedOperatorIdentity (M a : ℕ) (hM : 10 ≤ M) (ha : 2 ≤ a) : ∃ c : ℕ,
    ∀ ℓ Ω₀ : ℝ, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      ∀ q : JoinedParams, q.ε = ε → q.ℓ = ℓ → q.α = 2 / ((p : ℝ) - 1) → ‖q.Ω‖ ≤ Ω₀ →
        ∀ g : ℝ → ℝ, SeedTrialOpProfile q g → ∀ A P₁ : Smooth, SeedTrialOpCorrection (M + 3) a q A →
          (∀ w : Outer, 9 / 10 * q.K < 1 + q.ε * w.1 → (A : Outer → ℝ) w = 0) →
          SeedTrialOpWaveBase (M + 2) a q A P₁ → ∀ (low : ℝ) (P : Cover → ℝ),
            1 - ε ^ (1 / 8 : ℝ) / 2 ≤ low → low < q.K → SeedLinearizedRepresents q low P A →
            ∀ (i₀ : Option UnitSphere) (η : ℝ), 0 < η → η ≤ ε ^ c →
            ∀ (z : ℕ → q.fieldSpace) (f : Cell → ℝ), SeedLinearizedApprox q (M + 8) i₀ low η z f →
              ContDiff ℝ 2 f → ∀ δ γ : ℝ, |δ| ≤ η → |γ| ≤ η → ∀ r : ℕ,
                q.ShiftedOperatorIdentity P₁ M r (ε⁻¹ ^ c * (q.α + η))
                  (hyperboloidRadiusOf (levelRadius (q.α * q.L) low)) q.α δ γ stdBasis
                    (hyperboloidBaseGraph (seedTrialBase q.α q.L q.K q.ε g P f)) := by
  obtain ⟨c₁, h₁⟩ := exists_seedLinearizedOperator_small M a hM ha
  obtain ⟨c₂, h₂⟩ := exists_seedLinearizedOperator_sub M a ha
  refine ⟨c₁ + c₂, fun ℓ Ω₀ hℓ => ?_⟩
  filter_upwards [h₁ ℓ Ω₀ hℓ, h₂ ℓ Ω₀ hℓ, eventually_joinedLinearOrderSmall (M + 1) (2 * Ω₀) hℓ]
    with ε h₁ h₂ hsm p hp hpε q hε hq hα hΩ g hg A P₁ hA hA₀ hP low P hlow hlowK hrep i₀ η hη hηε z f hz hf
      δ γ hδ hγ r
  have hΩ' : |q.Ω.1| + |q.Ω.2| ≤ 2 * Ω₀ := by
    have h₁ : |q.Ω.1| ≤ ‖q.Ω‖ := norm_fst_le q.Ω
    have h₂ : |q.Ω.2| ≤ ‖q.Ω‖ := norm_snd_le q.Ω
    linarith
  have hs := hsm p hp hpε q hε hq hα hΩ'
  have h₁ := h₁ p hp hpε q hε hq hα hΩ g hg A P₁ hA hA₀ hP i₀
  have h₂ := h₂ p hp hpε q hε hq hα hΩ g hg A P₁ hA hA₀ hP i₀
  subst hε
  have hε := q.eps_pos
  have hK := q.K_pos
  have h4 := hs.trialOp_four_le
  have h1 : 1 ≤ q.ε⁻¹ := by linarith only [h4]
  have h0 : 0 ≤ q.ε⁻¹ := by linarith only [h4]
  have hα₀ := q.alpha_pos
  have hle {b : ℕ} (hb : b ≤ c₁ + c₂) : η ≤ q.ε ^ b :=
    hηε.trans (pow_le_pow_of_le_one hε.le q.eps_lt_one.le hb)
  have hone : η ≤ 1 := (hle (Nat.zero_le _)).trans_eq (pow_zero _)
  let E (k : ℕ) := seedLinearizedOperator q g A P₁ δ γ (z k : Ball × Smooth)
  have hE (k : ℕ) : SeedLinearizedHopData (M + 2) a M q g A P₁ δ γ (z k : Ball × Smooth) ∧
      (E k).Small q M (q.ε⁻¹ ^ (c₁ + c₂) * (q.α + η)) := by
    obtain ⟨h₃, h₄⟩ := h₁ (z k) δ γ η hη (hle (by omega)) (hz.le k) hδ hγ
    refine ⟨h₃, h₄.of_le (by positivity) ?_⟩
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h1 (by omega)) (by positivity)
  -- the limit in norm
  obtain ⟨L, hL, hnorm⟩ := exists_seedLinearized_norm_sub_le hs none
  have hacts (k k' : ℕ) : SeedTrialOpActs q (E k + (-1 : ℝ) • E k') :=
    ((hE k).2.add (by positivity) ((hE k').2.smul (by rw [abs_neg, abs_one]))).acts
  have hdiff (k k' : ℕ) {t : ℝ} (ht : 0 < t)
      (h : ∀ y : UnitSphere, q.fieldNorm (some y) (q.fieldJet (M + 8) i₀ (z k - z k')) ≤ t) :
      ‖q.smallField (E k) none - q.smallField (E k') none‖ ≤ L * (q.ε⁻¹ ^ c₂ * t) := by
    obtain ⟨-, -, h₃⟩ := h₂ (z k) (z k') δ δ γ γ t ⟨fun y => (hz.le k y).trans (hle (by omega)),
      fun y => (hz.le k' y).trans (hle (by omega)), ht, h, hδ.trans hone, hδ.trans hone, hγ.trans hone,
      hγ.trans hone, by rw [sub_self, abs_zero]; exact ht.le, by rw [sub_self, abs_zero]; exact ht.le⟩
    exact hnorm _ _ (by positivity) (hacts k k') (h₃.order_le (Nat.zero_le _))
  have hcau : CauchySeq fun k => q.smallField (E k) none := by
    obtain ⟨D, hD, hslot⟩ : ∃ D : ℝ, 0 ≤ D ∧ ∀ (y : UnitSphere) (u : q.fieldSpace),
        q.fieldNorm (some y) (q.fieldJet (M + 8) i₀ u) ≤ D * ‖q.fieldJet (M + 8) i₀ u‖ := by
      obtain ⟨D, hD, h⟩ := exists_fieldNorm_lower_le q (le_refl (M + 8)) i₀
      exact ⟨D, hD, fun y u => h (some y) u⟩
    refine cauchySeq_of_norm (X := q.Field 32 none →L[ℝ] q.SourceSlots 0 none)
      (f := fun k => q.smallField (E k) none) fun t ht => ?_
    set B := L * q.ε⁻¹ ^ c₂ with hB
    have hB₀ : 0 ≤ B := by positivity
    have hs₀ : 0 < t / (2 * (B + 1)) := by positivity
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hz.cauchy (t / (2 * (B + 1)) / (D + 1)) (by positivity)
    refine ⟨N, fun k hk k' hk' => ?_⟩
    refine (hdiff k k' hs₀ fun y => ?_).trans_lt ?_
    · refine (hslot y _).trans ?_
      have h₃ := (hN k hk k' hk').le
      rw [dist_eq_norm, ← map_sub, le_div_iff₀ (by positivity)] at h₃
      refine le_trans ?_ h₃
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
    · rw [← mul_assoc, ← hB, mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
  obtain ⟨T, hT⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨E, T, fun _ => 1, fun k => (hE k).2, hT, contDiff_const, fun _ => rfl, fun _ => rfl,
    fun _ _ => one_ne_zero, fun h hh y hy => ?_⟩
  -- the values at a point of the cylinder
  have hlow₀ : 0 < low := by
    have h₃ : q.ε ^ (1 / 8 : ℝ) ≤ 1 := Real.rpow_le_one hε.le q.eps_lt_one.le (by norm_num)
    linarith only [h₃, hlow]
  have hy₁ : low < q.ballKappa y.2 := JoinedParams.seedLinearized_lt_ballKappa hlow₀
    (q.mul_L_mul_lt (by linarith only [hlowK, hK])) hy
  have hy₂ := hlow.trans_lt hy₁
  have hc : ContinuousAt (fun y' : Cell => q.ballKappa y'.2) y :=
    (q.continuous_ballKappa.comp continuous_snd).continuousAt
  let B : Cell → ℝ := fun y' => hyperboloidReferenceHeight g y'.2 + q.α * (q.outerPull A : Cell → ℝ) y'
  let v (k : ℕ) : Cell → ℝ := (q.readBall (z k : Ball × Smooth) : Cell → ℝ)
  have hB : ContDiff ℝ 2 B := by
    have h₃ : ContDiff ℝ ∞ B :=
      ((contDiff_hyperboloidReferenceHeight hg.smooth hg.even).comp contDiff_snd).add
        (contDiff_const.mul (joinedSmoothAlgebra_contDiff _))
    exact h₃.of_le (by simp)
  have hv (k : ℕ) : ContDiff ℝ 2 (v k) := (joinedSmoothAlgebra_contDiff _).of_le (by simp)
  let G (k : ℕ) : Cell → ℝ := fun y' => B y' + q.α * q.ε / 2 * v k y'
  have hG (k : ℕ) : ∀ᶠ y' in 𝓝 y, G k y' = hyperboloidReferenceHeight g y'.2 +
      q.α * (q.outerPull A : Cell → ℝ) y' + q.α * q.ε / 2 * q.readField (z k : Ball × Smooth) y' :=
    Eventually.of_forall fun y' => by
      rw [q.readField_eq_readBall (z k).2]
  obtain ⟨d, hd, hden⟩ := exists_seedLinearized_denominator_le (M + 2) a M q g hy₂
  have hden' (k : ℕ) := hden A P₁ δ γ (z k) (hE k).1 (G k) (hG k)
  have hleft : q.left + 1 < q.ballOuter y.2 := by
    have e₁ : q.left = -3 * q.K / q.ε := rfl
    have e₂ : q.ballOuter y.2 = (q.ballKappa y.2 - 1) / q.ε := rfl
    rw [e₁, e₂, div_add_one hε.ne', div_lt_div_iff_of_pos_right hε]
    linarith only [q.one_le_K, hlow₀, hy₁, q.eps_lt_one]
  obtain ⟨f₁, f₂⟩ := seedLinearized_tendsto_readBall (m := M + 8) (by omega) hz.cauchy hleft
    ((hc.eventually (lt_mem_nhds hy₁)).mono fun y' h₃ => hz.tendsto y' h₃)
  have hh₂ : ContDiff ℝ 2 (q.readField h) := by
    rw [show q.readField h = (q.readBall h : Cell → ℝ) from q.readField_eq_readBall hh]
    exact (joinedSmoothAlgebra_contDiff _).of_le (by simp)
  have hlim := seedLinearized_tendsto_shiftedOperator hα₀.ne' δ γ q.ε (q.α * q.ε / 2) q.Ω stdBasis hB hf hv hh₂
    f₁ f₂ hd (fun k => (hden' k).1) fun k => (hden' k).2
  rw [one_mul, shiftedInteriorChartOperator_graph_congr (seedLinearized_graph_eventuallyEq hg.even hrep hA₀ f hy₁)]
  refine hlim.congr fun k => ?_
  exact ((hE k).1.readSource_eq (y := y) hy₂ ⟨h, hh⟩ (hG k)).symm

end NLW
