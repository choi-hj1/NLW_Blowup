module

public import NLW.Acoustic.OuterSlowStartTrace
import NLW.Acoustic.SeedTaperExpansion
import NLW.Acoustic.SeedTaperEval
import NLW.Angular.Mean
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The angular mean of the potential of the layer where the outgoing primitive vanishes

Section 4.2, (4.13) and Lemma 4.7(i). At the chart positions near which the outgoing primitive
vanishes, the angular mean of the potential of the transition approximation on the moving graphs is
the mean of the inward potential at `κ = 1`, plus the constant `ε² (c₀ - r) / 2`, up to `ε³` times a
function of the layer algebra.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

variable {ι K : Type*} {S : SeedTaperAtlas ι K}

namespace SeedTaperTraces

variable {T : SeedTaperTraces S}

/-- The inward potential on the slices near `κ = 1`, by integration of its velocity `1 + ε wave`. -/
theorem outerSlowStart_inward_eq {k : K} {p : Lift} (hp : p ∈ S.dom k) :
    T.inward k ((1 + S.eps (S.base k) * p.1.1, p.1.2), p.2) = T.inward k ((1, p.1.2), p.2) +
      S.eps (S.base k) / 2 * p.1.1 + S.eps (S.base k) ^ 2 / 2 * (p.1.1 * seedTaperAvg 0 T.wave k p) := by
  set ε := S.eps (S.base k)
  obtain ⟨⟨x, y⟩, θ⟩ := p
  have hmem (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : (((t * x, y), θ) : Lift) ∈ S.dom k := by
    rw [uIcc_of_le zero_le_one] at ht
    have h₁ := hp.1.1
    rw [T.lo_eq, T.hi_eq] at h₁
    refine ⟨⟨?_, hp.1.2⟩, mem_univ _⟩
    rw [T.lo_eq, T.hi_eq]
    have h₂ : |t * x| < 2 := by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (abs_nonneg _) ht.2).trans_lt (abs_lt.mpr h₁)
    exact abs_lt.mp h₂
  have hd (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) 1) : HasDerivAt (fun t : ℝ ↦ T.inward k ((1 + ε * (t * x), y), θ))
      (ε / 2 * x + ε ^ 2 / 2 * x * T.wave k ((t * x, y), θ)) t := by
    have h₁ := ((T.inward_smooth k _ (hmem t ht)).differentiableAt (by simp)).hasFDerivAt
    have h₂ : HasDerivAt (fun t : ℝ ↦ (((1 + ε * (t * x), y), θ) : Lift)) ((ε * x) • seedTaperNull) t := by
      have h₀ : HasDerivAt (fun t : ℝ ↦ 1 + ε * (t * x)) (ε * (1 * x)) t :=
        (((hasDerivAt_id' t).mul_const x).const_mul ε).const_add 1
      have h₃ : HasDerivAt (fun t : ℝ ↦ (((1 + ε * (t * x), y), θ) : Lift)) ((ε * (1 * x), 0), 0) t :=
        (h₀.prodMk (hasDerivAt_const t y)).prodMk (hasDerivAt_const t θ)
      refine h₃.congr_deriv (Prod.ext (Prod.ext ?_ ?_) ?_)
      · change ε * (1 * x) = ε * x * 1
        ring
      · exact (smul_zero _).symm
      · exact (smul_zero _).symm
    have h₃ := h₁.comp_hasDerivAt t h₂
    refine h₃.congr_deriv ?_
    have h₄ := T.inward_eq k _ (hmem t ht)
    rw [map_smul, smul_eq_mul]
    change ε * x * fderiv ℝ (T.inward k) ((1 + ε * (t * x), y), θ) seedTaperNull = _
    change 2 * fderiv ℝ (T.inward k) ((1 + ε * (t * x), y), θ) seedTaperNull = 1 + ε * T.wave k ((t * x, y), θ) at h₄
    linear_combination ε * x / 2 * h₄
  have hw : ContinuousOn (fun t : ℝ ↦ T.wave k ((t * x, y), θ)) (uIcc (0 : ℝ) 1) := fun t ht ↦
    ((T.wave_good.reg.contDiffAt (hmem t ht)).continuousAt.comp (f := fun t : ℝ ↦ (((t * x, y), θ) : Lift))
      (by fun_prop)).continuousWithinAt
  have hc : ContinuousOn (fun t : ℝ ↦ ε / 2 * x + ε ^ 2 / 2 * x * T.wave k ((t * x, y), θ)) (uIcc (0 : ℝ) 1) :=
    continuousOn_const.add (continuousOn_const.mul hw)
  have h₁ := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
  rw [intervalIntegral.integral_add intervalIntegrable_const (hw.intervalIntegrable.const_mul _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul] at h₁
  have h₂ : seedTaperAvg 0 T.wave k ((x, y), θ) = ∫ t in (0 : ℝ)..1, T.wave k ((t * x, y), θ) := by
    unfold seedTaperAvg
    simp only [pow_zero, one_mul]
  dsimp only
  rw [h₂]
  simp only [one_mul, zero_mul, mul_zero, add_zero, sub_zero, one_smul] at h₁
  linear_combination -h₁

variable {M hi ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi} {hε₀ : ε₀ < 1}

local notation "𝕂" => {k // S.eps (S.base k) ≤ ε₀}
local notation "𝔸" => SeedTaperAtlas.layer S M hi ε₀ hM hhi hε₀

/-- The potential of the transition approximation on the graphs. -/
@[expose] def outerSlowStartPot (hs : T.Small M hi ε₀ hM hhi hε₀) (w : 𝕂 → Lift → ℝ) (k : 𝕂) (q : Lift) : ℝ :=
  T.inward k.1 ((1 + S.eps (S.base k.1) * T.inArg ε₀ k q, q.1.2), q.2) +
    S.eps (S.base k.1) ^ 4 * (hs.coeff.root k q * hs.coeff.pot w k q)

/-- The remainder of order `ε³` of the potential before the mean. -/
@[expose] def outerSlowStartPotRest (hs : T.Small M hi ε₀ hM hhi hε₀) (w : 𝕂 → Lift → ℝ) (k : 𝕂) (q : Lift) : ℝ :=
  1 / 2 * S.traceAt ε₀ T.correction k q +
    1 / 2 * (T.rise ε₀ k q * S.evalAt (seedTaperAvg 0 T.wave) (T.inArg ε₀) k q) +
      S.eps (S.base k.1) * (hs.coeff.root k q * hs.coeff.pot w k q)

theorem outerSlowStartPotRest_good (hs : T.Small M hi ε₀ hM hhi hε₀) {w : 𝕂 → Lift → ℝ} (hw : (𝔸).Good w) :
    (𝔸).Good (outerSlowStartPotRest hs w) :=
  (((SeedTaperAtlas.Good.const _ (1 / 2)).mul (T.correction_good.traceAt T.lo_eq)).add
    ((SeedTaperAtlas.Good.const _ (1 / 2)).mul (hs.rise_good.mul (hs.in_good (T.wave_good.avg 0))))).add
      ((SeedTaperAtlas.Good.eps (𝔸)).mul (hs.coeff.root_good.mul (SeedTaperCoeff.pot_good hw)))

/-- Section 4.2, (4.13), where the outgoing primitive vanishes: the angular mean of the potential of
the transition approximation on the graphs. -/
theorem outerSlowStart_mean_potential (hs : T.Small M hi ε₀ hM hhi hε₀) {w : 𝕂 → Lift → ℝ} (hw : (𝔸).Good w)
    {k : 𝕂} {q : Lift} (hq : q ∈ (𝔸).dom k) (h : T.OuterSlowStartQuiet k.1 q.1.2) :
    seedTaperMean (outerSlowStartPot hs w) k q = S.eps (S.base k.1) ^ 2 / 2 * (T.shift - q.1.1) +
      angularMean (fun α ↦ T.inward k.1 ((1, q.1.2), α)) +
        S.eps (S.base k.1) ^ 3 * seedTaperMean (outerSlowStartPotRest hs w) k q := by
  set ε := S.eps (S.base k.1)
  have hmem (α : Angles) : ((q.1, α) : Lift) ∈ (𝔸).dom k := ⟨hq.1, mem_univ _⟩
  have hpot (α : Angles) : outerSlowStartPot hs w k (q.1, α) = ε ^ 2 / 2 * (T.shift - q.1.1) +
      1 * T.inward k.1 ((1, q.1.2), α) + ε ^ 3 * outerSlowStartPotRest hs w k (q.1, α) := by
    have h₁ := outerSlowStart_inward_eq (T := T) (hs.in_mem (hmem α))
    have h₂ := outerSlowStart_rise hs (hmem α) h
    have h₃ : T.inArg ε₀ k (q.1, α) = ε * T.rise ε₀ k (q.1, α) := rfl
    have h₄ : S.evalAt (seedTaperAvg 0 T.wave) (T.inArg ε₀) k (q.1, α) =
      seedTaperAvg 0 T.wave k.1 ((T.inArg ε₀ k (q.1, α), q.1.2), α) := rfl
    unfold outerSlowStartPot outerSlowStartPotRest
    rw [h₄]
    dsimp only at h₁ h₂ ⊢
    rw [h₁, h₃]
    linear_combination ε ^ 2 / 2 * h₂
  have hf : Continuous fun α : Angles ↦ T.inward k.1 ((1, q.1.2), α) := by
    refine continuous_iff_continuousAt.mpr fun α ↦ ?_
    have h₁ := T.inward_smooth k.1 _ (trace_mem_dom T (hmem α))
    have h₂ : ((1 + ε * 0, q.1.2), α) = (((1, q.1.2), α) : Lift) := by rw [mul_zero, add_zero]
    change ContDiffAt ℝ ∞ (T.inward k.1) ((1 + ε * 0, q.1.2), α) at h₁
    rw [h₂] at h₁
    exact h₁.continuousAt.comp (f := fun α : Angles ↦ (((1, q.1.2), α) : Lift)) (by fun_prop)
  have hg := (outerSlowStartPotRest_good hs hw).reg.continuous_angles hq
  change angularMean (fun α ↦ outerSlowStartPot hs w k (q.1, α)) = _
  rw [funext hpot, outerSlowStart_mean_affine hf hg, one_mul]
  rfl

end SeedTaperTraces

end NLW
