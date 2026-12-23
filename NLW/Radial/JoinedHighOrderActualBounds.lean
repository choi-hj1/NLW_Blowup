module

public import NLW.Radial.JoinedHighOrderActualCoefficients
public import NLW.Radial.JoinedHighOrderActualCutoff
public import NLW.Radial.JoinedHighOrderActualMeasure
public import NLW.Radial.JoinedHighOrderCloseRadial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The coefficient bounds of the actual joined operator

Section 5.5. The calculus of the commuted equations is instantiated with the actual coefficients
`P_b, b_J, q_b` of the outer operator, the actual cutoff `θ` and the radial averages. For the
weighted `L²` norms on the outer interval all the coefficient bounds used in the estimate of order
`m`, and those of the recovery of all directions, hold for every small `ε`, every rounded parameter
`α` and all small widths of the averages. The only input is (5.7) through `m + 1` derivatives.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "Space₃" => EuclideanSpace ℝ (Fin 3)
local notation "Cell" => (ℝ × ℝ) × Space₃
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer

/-- Section 5.5: the calculus of the commuted equations with the actual coefficients, for the
angular radius `S`, the frequency `Ω`, the large perturbation `P₁` and the average of width `τ`. -/
@[expose] noncomputable def joinedActualCalculus (ε ℓ α : ℝ) (v : ℝ → ℝ)
    (hP : ContDiff ℝ ∞ (joinedOuterP ε ℓ α v)) (hb : ContDiff ℝ ∞ (joinedOuterB ε ℓ α))
    (hq : ContDiff ℝ ∞ (joinedOuterQ ε ℓ α v)) (S : ℝ) (Ω : ℝ × ℝ) (P₁ : Smooth) (τ : ℝ) :
    JoinedOuterCalculus (Fin 2 ⊕ Fin 3) Smooth :=
  joinedSmoothCalculus S Ω (Real.sqrt (1 + 2 * α)) (ε * radialConjugationB α) hP hb hq
    (contDiff_joinedOuterTheta ε) P₁ (joinedSmoothAverage joinedRadialUnit τ)
    (joinedSmoothRadial_average τ) (joinedSmoothLetter_average S τ)

/-- (5.7): the large perturbation is supported in `1/2 ≤ κ ≤ K/2`, and its derivatives through order
`m + 1` are at most `C₁ ε` on the support of the measure. -/
structure JoinedLargeCoefficient (m : ℕ) (C₁ ε S : ℝ) (M : Measure Outer) (P₁ : Smooth) :
    Prop where
  support : JoinedRadialSupport (Icc (-(1 / 2) / ε) ((radialCut ε / 2 - 1) / ε)) P₁
  bound : ∀ (a : List (Fin 2 ⊕ Fin 3)) (i : ℕ), a.length + i ≤ m + 1 → ∀ᵐ z ∂M,
    |(derivationPower joinedSmoothRadial i (derivationWord (joinedSmoothLetter S) a P₁) :
      Outer → ℝ) z| ≤ C₁ * ε

/-- The region `-K ≤ κ ≤ 0.65 K` on which the cutoff is one. -/
@[expose] noncomputable def joinedThetaRegion (ε : ℝ) : Set Outer :=
  Icc ((-radialCut ε - 1) / ε) ((13 / 20 * radialCut ε - 1) / ε) ×ˢ univ

private theorem radial_mul_le {M : Measure Outer}
    (hμ : ∀ f : Smooth, MemLp (f : Outer → ℝ) 2 M) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {i : ℕ}
    {c : ℝ} (hc : ∀ x, |iteratedDeriv i g x| ≤ c) (v : Smooth) :
    joinedWeightedSeminorm hμ (derivationPower joinedSmoothRadial i
      (joinedSmoothRadialFunction g hg) * v) ≤ c * joinedWeightedSeminorm hμ v :=
  joinedWeightedSeminorm_mul_le hμ _ v (Eventually.of_forall fun z => by
    rw [derivationPower_radialFunction_apply]
    exact hc _)

private theorem mul_apply (f g : Smooth) (z : Outer) :
    ((f * g : Smooth) : Outer → ℝ) z = (f : Outer → ℝ) z * (g : Outer → ℝ) z := rfl

private theorem support_mul {C : Set ℝ} {f : Smooth} (hf : JoinedRadialSupport C f) (g : Smooth) :
    JoinedRadialSupport C (f * g) := fun z hz => by rw [mul_apply, hf z hz, zero_mul]

private theorem support_average {x₁ x₂ τ : ℝ} (hτ : |τ| ≤ 1) {f : Smooth}
    (hf : JoinedRadialSupport (Icc x₁ x₂) f) :
    JoinedRadialSupport (Icc (x₁ - 1) (x₂ + 1)) (joinedSmoothAverage joinedRadialUnit τ f) := by
  intro z hz
  have h : (joinedSmoothAverage joinedRadialUnit τ f : Outer → ℝ) z =
      (joinedSmoothAverage joinedRadialUnit τ 0 : Outer → ℝ) z := by
    refine joinedSmoothAverage_congr fun t ht => ?_
    refine (hf _ fun h => hz ?_).trans rfl
    rw [joinedRadialUnit_shift] at h
    obtain ⟨h₁, h₂⟩ := abs_le.1 (ht.trans hτ)
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  rw [h, map_zero]
  rfl

/-- The scales for the cutoff in step 3 of the proof of Proposition 5.8: `(ε / K) λ^{-1/2} = ε
ε^{1/128}`. -/
theorem div_radialCut_mul_rpow {ε : ℝ} (hε : 0 < ε) :
    ε / radialCut ε * ε ^ (-(3 / 128) : ℝ) = ε * ε ^ (1 / 128 : ℝ) := by
  rw [radialCut, div_eq_mul_inv, ← Real.rpow_neg hε.le, mul_assoc, ← Real.rpow_add hε]
  norm_num

private theorem speed_le {α : ℝ} (hα : 0 < α) (hα₁ : α < 1 / 2) :
    |Real.sqrt (1 + 2 * α)| ≤ 2 ∧ |radialConjugationB α| ≤ 2 := by
  have h₁ : Real.sqrt (1 + 2 * α) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith
  have h₀ := Real.sqrt_nonneg (1 + 2 * α)
  refine ⟨by rwa [abs_of_nonneg h₀], ?_⟩
  rw [radialConjugationB, abs_mul, abs_of_nonneg h₀, abs_of_nonneg (by linarith : 0 ≤ 1 - α)]
  exact (mul_le_of_le_one_right h₀ (by linarith)).trans h₁

/-- Section 5.5: the hypotheses of the estimate of order `m` on the coefficients hold for the actual
joined operator. The constant `D` of the cutoff is numerical, the smallness `σ₀` of the returned
terms is arbitrary and the exponent `a ≥ 3` is arbitrary. The bounds are uniform in the width of the
averages below a threshold which may depend on the weight, and include the width zero.
-/
theorem exists_eventually_joinedActual_bounds (m : ℕ) {a : ℕ} (ha : 3 ≤ a) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {ℓ σ₀ C₁ Ω₀ : ℝ}, 0 < ℓ → 0 < σ₀ → 0 ≤ C₁ → 0 ≤ Ω₀ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ α : ℝ, 0 < α → α < 1 / 2 →
      |1 / α - ε ^ 2 * ℓ * Real.exp (1 / ε)| ≤ 1 / 2 →
      |Real.log (1 / (α * (ε ^ 2 * ℓ))) - 1 / ε| ≤ α →
      ∀ v : ℝ → ℝ, IsActualRadialSlope α v →
      ∀ (hP : ContDiff ℝ ∞ (joinedOuterP ε ℓ α v)) (hb : ContDiff ℝ ∞ (joinedOuterB ε ℓ α))
        (hq : ContDiff ℝ ∞ (joinedOuterQ ε ℓ α v)) (S : ℝ) (Ω : ℝ × ℝ), |Ω.1| + |Ω.2| ≤ Ω₀ →
      ∀ (ν : Measure Cell) [IsFiniteMeasure ν] (T : Set Cell) (hT : IsCompact T)
        (hν : ∀ᵐ y ∂ν, y ∈ T) (w : Outer → ℝ) (hw : Continuous w), (∀ z, 0 < w z) →
      ∀ P₁ : Smooth,
      let M := joinedOuterMeasure (-3 * radialCut ε / ε) ((radialCut ε - 1) / ε) ν w
      let hμ : ∀ f : Smooth, MemLp (f : Outer → ℝ) 2 M := joinedOuterMeasure_memLp hT hν hw
      JoinedLargeCoefficient m C₁ ε S M P₁ →
      ∃ δ > 0, ∀ τ : ℝ, |τ| ≤ δ →
        let d := joinedActualCalculus ε ℓ α v hP hb hq S Ω P₁ τ
        d.Bounds (joinedWeightedSeminorm hμ) m (σ₀ * ε) (D * (ε / radialCut ε)) (ε ^ 3)
          (ε ^ (-(3 / 128) : ℝ)) (Ω₀ + 4) (ε⁻¹ ^ a) (4 * C₁ * ε) ∧
        d.RegionBounds (joinedWeightedSeminorm hμ)
          (joinedWeightedSeminorm fun f => (hμ f).restrict (joinedThetaRegion ε))
          (joinedWeightedSeminorm fun f => (hμ f).restrict (joinedThetaRegion ε)ᶜ)
          m (ε⁻¹ ^ a) := by
  obtain ⟨D, hD₁, hθD⟩ := exists_iteratedDeriv_joinedOuterTheta_le 2
  refine ⟨D, hD₁, fun {ℓ σ₀ C₁ Ω₀} hℓ hσ₀ hC₁ hΩ₀ => ?_⟩
  have hD₀ : 0 < D := zero_lt_one.trans_le hD₁
  have hc₀ : 0 < min 1 (ℓ / 16) := lt_min one_pos (by positivity)
  have he : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hlin (c : ℝ) : ∀ᶠ ε : ℝ in 𝓝[>] 0, c * ε < 1 := by
    have h : Tendsto (fun ε : ℝ => c * ε) (𝓝[>] 0) (𝓝 0) := by simpa using he.const_mul c
    exact h.eventually (gt_mem_nhds one_pos)
  have hpow : ∀ᶠ ε : ℝ in 𝓝[>] 0, D * ε ^ (1 / 128 : ℝ) < σ₀ := by
    have h₁ : Tendsto (fun ε : ℝ => ε ^ (1 / 128 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (Real.continuousAt_rpow_const 0 (1 / 128 : ℝ)
        (Or.inr (by norm_num))).tendsto.mono_left nhdsWithin_le_nhds
    have h : Tendsto (fun ε : ℝ => D * ε ^ (1 / 128 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      simpa using h₁.const_mul D
    exact h.eventually (gt_mem_nhds hσ₀)
  filter_upwards [self_mem_nhdsWithin, he.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / 10 by norm_num)),
    tendsto_radialCut_atTop.eventually_ge_atTop 1, he.eventually (gt_mem_nhds hσ₀),
    eventually_joinedOuterCoefficientBounds (m + 1) 3 hℓ (lt_min hσ₀ one_pos), hpow,
    hlin (m * D), hlin (4 * D), hlin (4 * C₁), hlin (Ω₀ + 4), hlin (min 1 (ℓ / 16))⁻¹, hlin σ₀]
    with ε hε hε₁₀ hK hεσ hcoef hpow hmD h4D h4C hM₀ hinv hσε
  intro α hα hα₁ hround hlog v hv hP hb hq S Ω hΩ ν _ T hT hν w hw hw₀ P₁ M hμ hP₁
  have hε : 0 < ε := hε
  set K := radialCut ε with hKdef
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hc := hcoef α hα hα₁ hround hlog v hv
  have hε₁ : ε ≤ 1 := by linarith
  have ht₁ : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 hε₁
  have hta : ε⁻¹ ≤ ε⁻¹ ^ a := le_self_pow₀ ht₁ (by omega)
  have ht3 : ε⁻¹ ^ 3 ≤ ε⁻¹ ^ a := pow_le_pow_right₀ ht₁ ha
  have hM₁ : (1 : ℝ) ≤ ε⁻¹ ^ a := one_le_pow₀ ht₁
  have hlarge {c : ℝ} (h : c * ε < 1) : c ≤ ε⁻¹ ^ a := by
    refine le_trans ?_ hta
    rw [← one_div, le_div_iff₀ hε]
    exact h.le
  have hεK : ε / K ≤ ε := div_le_self hε.le hK
  have hεK₀ : 0 < ε / K := by positivity
  -- the points of the support of `P₁` and of the averages
  set x₁ := -(1 / 2) / ε with hx₁
  set x₂ := (K / 2 - 1) / ε with hx₂
  have hεx₁ : ε * x₁ = -(1 / 2) := by rw [hx₁]; field_simp
  have hεx₂ : ε * x₂ = K / 2 - 1 := by rw [hx₂]; field_simp
  have hκ {x : ℝ} (hx : x ∈ Icc (x₁ - 1) (x₂ + 1)) :
      -K < 1 + ε * x ∧ 1 + ε * x < 13 / 20 * K := by
    have h₁ := mul_le_mul_of_nonneg_left hx.1 hε.le
    have h₂ := mul_le_mul_of_nonneg_left hx.2 hε.le
    rw [mul_sub, hεx₁] at h₁
    rw [mul_add, hεx₂] at h₂
    constructor <;> linarith
  have hθ₁ {x : ℝ} (hx : x ∈ Icc (x₁ - 1) (x₂ + 1)) : joinedOuterTheta ε x = 1 :=
    joinedOuterTheta_eq_one hK₀ (hκ hx).1.le (hκ hx).2.le
  have hdθ₁ {x : ℝ} (hx : x ∈ Icc (x₁ - 1) (x₂ + 1)) : deriv (joinedOuterTheta ε) x = 0 := by
    have hcont : Continuous fun y : ℝ => 1 + ε * y := by fun_prop
    have h : joinedOuterTheta ε =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [hcont.continuousAt.eventually (Ioo_mem_nhds (hκ hx).1 (hκ hx).2)] with y hy
      exact joinedOuterTheta_eq_one hK₀ hy.1.le hy.2.le
    rw [h.deriv_eq, deriv_const]
  have hsub : (Icc (x₁ - 1) (x₂ + 1) ×ˢ univ : Set Outer) ⊆
      Icc (-3 * K / ε) ((K - 1) / ε) ×ˢ univ := by
    refine prod_mono (Icc_subset_Icc ?_ ?_) subset_rfl
    · rw [div_le_iff₀ hε, sub_mul, mul_comm x₁, hεx₁]
      linarith
    · rw [le_div_iff₀ hε, add_mul, mul_comm x₂, hεx₂]
      linarith
  have hregion : (Icc (x₁ - 1) (x₂ + 1) ×ˢ univ : Set Outer) ⊆ joinedThetaRegion ε := by
    refine fun z hz => ⟨⟨?_, ?_⟩, mem_univ _⟩
    · rw [div_le_iff₀ hε]
      linarith [(hκ hz.1).1]
    · rw [le_div_iff₀ hε]
      linarith [(hκ hz.1).2]
  obtain ⟨δ, hδ, htrans⟩ := exists_joinedOuterMeasure_translationBound (a := -3 * K / ε)
    (b := (K - 1) / ε) hT hν hw hw₀
  have hfin : IsFiniteMeasure M := isFiniteMeasure_joinedOuterMeasure hT hν hw
  refine ⟨min 1 δ, lt_min one_pos hδ, fun τ hτ => ?_⟩
  have hτ₁ : |τ| ≤ 1 := hτ.trans (min_le_left _ _)
  have hτδ : |τ| ≤ δ := hτ.trans (min_le_right _ _)
  intro d
  set N := joinedWeightedSeminorm hμ with hN
  have hSX : ∀ z ∈ (Icc x₁ x₂ ×ˢ univ : Set Outer), ∀ t : ℝ, |t| ≤ |τ| →
      z + t • joinedRadialUnit ∈ (Icc (x₁ - 1) (x₂ + 1) ×ˢ univ : Set Outer) := by
    intro z hz t ht
    refine ⟨?_, mem_univ _⟩
    rw [joinedRadialUnit_shift]
    obtain ⟨h₁, h₂⟩ := abs_le.1 (ht.trans hτ₁)
    exact ⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩
  have hsupp (b : List (Fin 2 ⊕ Fin 3)) (i : ℕ) :
      JoinedRadialSupport (Icc x₁ x₂) (d.D i (d.W b d.P₁)) :=
    (hP₁.support.word isClosed_Icc S b).power isClosed_Icc i
  have hθsmooth : ContDiff ℝ ∞ (joinedOuterTheta ε) := contDiff_joinedOuterTheta ε
  have hθpow (l : ℕ) (u : Smooth) {z : Outer} (hz : z.1 ∈ Icc (x₁ - 1) (x₂ + 1)) :
      ((d.θ ^ l * u : Smooth) : Outer → ℝ) z = (u : Outer → ℝ) z := by
    change joinedOuterTheta ε z.1 ^ l * (u : Outer → ℝ) z = _
    rw [hθ₁ hz, one_pow, one_mul]
  -- replacing the field inside the average next to the support of `P₁`
  have hinner (b : List (Fin 2 ⊕ Fin 3)) (i : ℕ) {u u' : Smooth}
      (h : ∀ z : Outer, z.1 ∈ Icc (x₁ - 1) (x₂ + 1) → (u : Outer → ℝ) z = (u' : Outer → ℝ) z) :
      d.D i (d.W b d.P₁) * d.av u = d.D i (d.W b d.P₁) * d.av u' := by
    refine Subtype.ext <| funext fun z => ?_
    rw [mul_apply, mul_apply]
    by_cases hz : z.1 ∈ Icc x₁ x₂
    · congr 1
      exact joinedSmoothAverage_congr fun t ht => h _ (hSX z ⟨hz, mem_univ _⟩ t ht).1
    · rw [hsupp b i z hz, zero_mul, zero_mul]
  have hPle (i : ℕ) (hi : i ≤ m + 1) (x : ℝ) :
      |iteratedDeriv i (joinedOuterP ε ℓ α v) x| ≤ 1 :=
    (hc.P_le x i hi).trans ((mul_le_of_le_one_right (le_min hσ₀.le zero_le_one)
      (pow_le_one₀ hε.le hε₁)).trans (min_le_right _ _))
  have hε3 : ε ^ 3 ≤ 1 := pow_le_one₀ hε.le hε₁
  have hble (x : ℝ) : |joinedOuterB ε ℓ α x| ≤ 2 := by
    have h := abs_add_le (joinedOuterB ε ℓ α x - 1) 1
    rw [sub_add_cancel, abs_one] at h
    linarith [hc.b_le x]
  have hbder (i : ℕ) (hi : i ≤ m) (x : ℝ) :
      |iteratedDeriv i (joinedOuterB ε ℓ α) x| ≤ 2 := by
    rcases Nat.eq_zero_or_pos i with rfl | hi₀
    · rw [iteratedDeriv_zero]
      exact hble x
    · linarith [hc.b_deriv_le x i hi₀ (by omega)]
  obtain ⟨hk, hBb⟩ := speed_le hα hα₁
  have hee : |d.e| ≤ 1 := by
    change |ε * radialConjugationB α| ≤ 1
    rw [abs_mul, abs_of_pos hε]
    have h := mul_le_mul_of_nonneg_left hBb hε.le
    linarith
  have htime : ∑ i, |d.time i| ≤ Ω₀ + 4 := by
    have h : ∑ i, |d.time i| = |Ω.1| + |Ω.2| := by
      simp [d, joinedActualCalculus, joinedSmoothCalculus, Fintype.sum_sum_type]
    linarith
  have hrot : ∑ i, |d.rot i| ≤ Ω₀ + 4 := by
    have h : ∑ i, |d.rot i| = 3 := by
      simp [d, joinedActualCalculus, joinedSmoothCalculus, Fintype.sum_sum_type]
    linarith
  have hθD₀ (x : ℝ) : |deriv (joinedOuterTheta ε) x| ≤ D * (ε / K) := by
    have h := hθD ε hε.le hK₀ x 1 (by norm_num)
    rwa [iteratedDeriv_one, pow_one] at h
  have hθD₂ (x : ℝ) : |iteratedDeriv 2 (joinedOuterTheta ε) x| ≤ D * (ε / K) ^ 2 :=
    hθD ε hε.le hK₀ x 2 le_rfl
  have hεK2 : D * (ε / K) ^ 2 ≤ D := by
    refine mul_le_of_le_one_right hD₀.le (pow_le_one₀ hεK₀.le (hεK.trans hε₁))
  have hrad (i : ℕ) {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) {c : ℝ}
      (h : ∀ x, |iteratedDeriv i g x| ≤ c) (u : Smooth) :
      N (derivationPower joinedSmoothRadial i (joinedSmoothRadialFunction g hg) * u) ≤ c * N u :=
    radial_mul_le hμ hg h u
  constructor
  · refine
      { σ_nonneg := by positivity
        σ_le_one := hσε.le
        σθ_nonneg := by positivity
        β_nonneg := by positivity
        one_le_ν := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε₁ (by norm_num)
        one_le_M₀ := by linarith
        one_le_M := hM₁
        ε₁_nonneg := by positivity
        ε₁_le_one := h4C.le
        mσθ := ?_
        σθν := ?_
        βν := ?_
        θ_le := fun u => ?_
        dθ := fun u => ?_
        ddθ := fun u => ?_
        dθ_sq := fun u => ?_
        P_le := fun u => ?_
        dP := fun u => ?_
        DP := fun i _ hi u => ?_
        Db := fun i hi u => ?_
        Db_small := fun i hi₁ hi u => ?_
        Dq := fun i hi u => ?_
        k_le := hk.trans (by linarith)
        e_le := hee.trans hM₁
        time_le := htime
        rot_le := hrot
        large := fun b i hi u l => ?_
        av_θ := fun b i u => ?_
        large_θ := fun b i u => ?_
        large_dθ := fun b i u => ?_ }
    · have h : (m : ℝ) * (D * (ε / K)) ≤ m * D * ε := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left hεK (by positivity)
      exact h.trans hmD.le
    · rw [mul_assoc, div_radialCut_mul_rpow hε]
      have h := mul_le_mul_of_nonneg_left hpow.le hε.le
      linarith
    · have h₁ : ε ^ (-(3 / 128) : ℝ) ≤ ε⁻¹ := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
      calc
        _ ≤ ε ^ 3 * ε⁻¹ := mul_le_mul_of_nonneg_left h₁ (by positivity)
        _ = ε * ε := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hεσ.le hε.le
    · have h := hrad 0 hθsmooth (c := 1) (fun x => by
        rw [iteratedDeriv_zero, abs_of_nonneg (joinedOuterTheta_nonneg ε x)]
        exact joinedOuterTheta_le_one ε x) u
      rwa [one_mul] at h
    · exact hrad 1 hθsmooth (fun x => by rw [iteratedDeriv_one]; exact hθD₀ x) u
    · exact (hrad 2 hθsmooth hθD₂ u).trans (mul_le_mul_of_nonneg_right
        (hεK2.trans (hlarge (by linarith))) (apply_nonneg N _))
    · refine (joinedWeightedSeminorm_dθ_sq_le hμ hθsmooth (joinedOuterTheta_nonneg ε)
        (M := D * (ε / K) ^ 2) (by positivity) (fun x => ?_) u).trans
          (mul_le_mul_of_nonneg_right ?_ (apply_nonneg N _))
      · have h := hθD₂ x
        rwa [iteratedDeriv_succ, iteratedDeriv_one] at h
      · exact (mul_le_mul_of_nonneg_left hεK2 (by norm_num)).trans (hlarge h4D)
    · exact (hrad 0 hP (hPle 0 (Nat.zero_le _)) u).trans
        (mul_le_mul_of_nonneg_right hM₁ (apply_nonneg N _))
    · refine hrad 1 hP (fun x => (hc.P_le x 1 (by omega)).trans ?_) u
      rw [pow_one]
      exact mul_le_mul_of_nonneg_right (min_le_left _ _) hε.le
    · exact (hrad i hP (hPle i hi) u).trans
        (mul_le_mul_of_nonneg_right hM₁ (apply_nonneg N _))
    · exact (hrad i hb (hbder i hi) u).trans
        (mul_le_mul_of_nonneg_right (by linarith) (apply_nonneg N _))
    · exact hrad i hb (fun x => hc.b_deriv_le x i hi₁ (by omega)) u
    · exact (hrad i hq (fun x => (hc.q_le x i (by omega)).trans (hε3.trans hM₁)) u)
    · have h := joinedWeightedSeminorm_average_mul_average_le hμ (e := joinedRadialUnit)
        (δ := δ) (τ := τ) (C := C₁ * ε) (q := 2) (S := Icc x₁ x₂ ×ˢ univ)
        (X := Icc (x₁ - 1) (x₂ + 1) ×ˢ univ) (by norm_num) (by positivity)
        (measurableSet_Icc.prod .univ) (measurableSet_Icc.prod .univ) (htrans _ hsub) hτδ hSX
        (d.D i (d.W b d.P₁)) u (d.θ ^ l * u) (hP₁.bound b i hi)
        (fun z hz => hsupp b i z fun h => hz ⟨h, mem_univ _⟩)
        (fun z hz => hθpow l u hz.1)
      refine h.trans (le_of_eq ?_)
      ring
    · refine Subtype.ext <| funext fun z => ?_
      rw [mul_apply]
      by_cases hz : z.1 ∈ Icc (x₁ - 1) (x₂ + 1)
      · change joinedOuterTheta ε z.1 * _ = _
        rw [hθ₁ hz, one_mul]
      · have h := support_average hτ₁ (support_mul (hsupp b i) u) z hz
        change _ * (joinedSmoothAverage joinedRadialUnit τ _ : Outer → ℝ) z =
          (joinedSmoothAverage joinedRadialUnit τ _ : Outer → ℝ) z
        rw [h, mul_zero]
    · congr 1
      refine hinner b i fun z hz => ?_
      have h := hθpow 1 u hz
      rwa [pow_one] at h
    · have h : d.D i (d.W b d.P₁) * d.av (d.dx d.θ * u) = 0 := by
        rw [hinner b i (u' := 0) fun z hz => ?_, map_zero, mul_zero]
        rw [mul_apply]
        have h₁ : (d.dx d.θ : Outer → ℝ) z = deriv (joinedOuterTheta ε) z.1 := by
          change ((joinedSmoothRadial (joinedSmoothRadialFunction _ hθsmooth) : Smooth) :
            Outer → ℝ) z = _
          rw [joinedSmoothRadial_radialFunction]
          rfl
        rw [h₁, hdθ₁ hz, zero_mul]
        rfl
      rw [h, map_zero]
  · have hRm : MeasurableSet (joinedThetaRegion ε) := measurableSet_Icc.prod .univ
    have hμ₂ : ∀ f : Smooth, MemLp (f : Outer → ℝ) 2 (M.restrict (joinedThetaRegion ε)ᶜ) :=
      fun f => (hμ f).restrict _
    refine
      { one_le := hM₁
        le_add := joinedWeightedSeminorm_le_add_compl hμ hRm
        cutoff := fun l u => ?_
        le := joinedWeightedSeminorm_restrict_le hμ _
        inv := fun u => ?_
        DP := fun i hi u => (radial_mul_le hμ₂ hP (hPle i (by omega)) u).trans
          (mul_le_mul_of_nonneg_right hM₁ (apply_nonneg _ _))
        Db := fun i hi u => (radial_mul_le hμ₂ hb (hbder i hi) u).trans
          (mul_le_mul_of_nonneg_right (hlarge (by linarith)) (apply_nonneg _ _))
        Dq := fun i hi u => radial_mul_le hμ₂ hq
          (fun x => (hc.q_le x i (by omega)).trans (hε3.trans hM₁)) u
        k_le := hk.trans (hlarge (by linarith))
        e_le := hee.trans hM₁
        time_le := htime.trans (hlarge hM₀)
        rot_le := hrot.trans (hlarge hM₀)
        large := fun i b F => ?_ }
    · refine joinedWeightedSeminorm_restrict_le_of_eqOn hμ hRm fun z hz => ?_
      change _ = joinedOuterTheta ε z.1 ^ l * (u : Outer → ℝ) z
      have h₁ := hz.1.1
      have h₂ := hz.1.2
      rw [div_le_iff₀ hε] at h₁
      rw [le_div_iff₀ hε] at h₂
      rw [joinedOuterTheta_eq_one hK₀ (by linarith) (by linarith), one_pow, one_mul]
    · have hcp : 0 < min 1 (ℓ / 16) * ε ^ 2 := by positivity
      refine (joinedWeightedSeminorm_le_mul hμ₂ hcp (joinedSmoothRadialFunction _ hP) u
        (Eventually.of_forall fun z => (hc.P_lower z.1).trans (le_abs_self _))).trans
          (mul_le_mul_of_nonneg_right ?_ (apply_nonneg _ _))
      have h₁ : (min 1 (ℓ / 16))⁻¹ ≤ ε⁻¹ := by
        rw [← one_div ε, le_div_iff₀ hε]
        exact hinv.le
      calc
        _ = (min 1 (ℓ / 16))⁻¹ * ε⁻¹ ^ 2 := by rw [mul_inv, inv_pow]
        _ ≤ ε⁻¹ * ε⁻¹ ^ 2 := mul_le_mul_of_nonneg_right h₁ (by positivity)
        _ = ε⁻¹ ^ 3 := by ring
        _ ≤ _ := ht3
    · have h₁ : JoinedRadialSupport (Icc (x₁ - 1) (x₂ + 1)) (d.T 0 F) := by
        have h₂ := (support_average hτ₁ (support_mul hP₁.support (d.av (d.dx F)))).radial isClosed_Icc
        rw [JoinedOuterCalculus.T, zero_smul, add_zero]
        exact h₂
      have h₂ : JoinedRadialSupport (Icc (x₁ - 1) (x₂ + 1)) (d.D i (d.W b (d.T 0 F))) :=
        (h₁.word isClosed_Icc S b).power isClosed_Icc i
      refine joinedWeightedSeminorm_eq_zero hμ₂ ((ae_restrict_mem hRm.compl).mono fun z hz => ?_)
      exact h₂ z fun h => hz (hregion ⟨h, mem_univ _⟩)

end NLW
