module

public import NLW.Acoustic.OuterChartDataLayerMass
public import NLW.Acoustic.SeedTaperMoveGraph
public import NLW.Acoustic.SeedTaperReduce
import NLW.Acoustic.SeedTaperExpansion
import NLW.Acoustic.SeedTaperEval
import NLW.Angular.Mean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # The angular mean of the velocity of the layer where the outgoing primitive vanishes

Section 4.2, (4.13) and Lemma 4.7(i). At the chart positions near which the outgoing primitive
vanishes, the angular mean of the velocity of the transition approximation on the moving graphs is
`1 + ε² (r - c₀ - Γ - R̂₀(r))` up to `ε³` times a function of the layer algebra. The coefficient of
`ε²` does not involve the inward velocity, since the mean tilt is `Γ` up to a multiple of `ε`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

variable {ι K : Type*} {S : SeedTaperAtlas ι K}

/-- The outgoing primitive of the traces vanishes at all slices and angles near the position `y` of the chart `k`. -/
@[expose] def SeedTaperTraces.OuterSlowStartQuiet (T : SeedTaperTraces S) (k : K) (y : ℝ × ℝ) : Prop :=
  ∀ᶠ y' in 𝓝 y, ∀ x ∈ Ioo (-2 : ℝ) 2, ∀ θ : Angles, T.outgoing k ((x, y'), θ) = 0

/-- The mean of an affine combination. -/
theorem outerSlowStart_mean_affine {f g : Angles → ℝ} (hf : Continuous f) (hg : Continuous g) (a b c : ℝ) :
    angularMean (fun α ↦ a + b * f α + c * g α) = a + b * angularMean f + c * angularMean g := by
  have h₁ : angularMean (fun α ↦ a + b * f α) = a + b * angularMean f := by
    have h := angularMean_add (f := fun _ ↦ a) (g := fun α ↦ b * f α) continuous_const (continuous_const.mul hf)
    rw [h, angularMean_const, angularMean_const_mul]
  have h₂ := angularMean_add (f := fun α ↦ a + b * f α) (g := fun α ↦ c * g α)
    (continuous_const.add (continuous_const.mul hf)) (continuous_const.mul hg)
  rw [h₂, h₁, angularMean_const_mul]

namespace SeedTaperTraces

variable {T : SeedTaperTraces S}

section Zero

variable {k : K} {y : ℝ × ℝ} (h : T.OuterSlowStartQuiet k y)
include h

private theorem eventually_zero {x : ℝ} (hx : x ∈ Ioo (-2 : ℝ) 2) (θ : Angles) :
    T.outgoing k =ᶠ[𝓝 ((x, y), θ)] fun _ ↦ 0 := by
  have h₁ : Tendsto (fun p : Lift ↦ p.1.2) (𝓝 ((x, y), θ)) (𝓝 y) :=
    (continuous_snd.comp continuous_fst).tendsto' _ _ rfl
  have h₂ : Tendsto (fun p : Lift ↦ p.1.1) (𝓝 ((x, y), θ)) (𝓝 x) :=
    (continuous_fst.comp continuous_fst).tendsto' _ _ rfl
  filter_upwards [h₁.eventually h, h₂.eventually (Ioo_mem_nhds hx.1 hx.2)] with p hp hp'
  exact hp p.1.1 hp' p.2

/-- All directional derivatives of the outgoing primitive vanish near the position. -/
theorem outerSlowStart_dir_zero {x : ℝ} (hx : x ∈ Ioo (-2 : ℝ) 2) (θ : Angles) (e : Lift) :
    seedTaperDir e T.outgoing k =ᶠ[𝓝 ((x, y), θ)] fun _ ↦ 0 := by
  filter_upwards [(eventually_zero h hx θ).eventuallyEq_nhds] with p hp
  change fderiv ℝ (T.outgoing k) p e = 0
  rw [hp.fderiv_eq, fderiv_const_apply, zero_apply]

/-- The charge vanishes, if it is the one of the outgoing primitive. -/
theorem outerSlowStart_charge_zero (hc : T.charge = seedTaperCharge S T.outgoing) (x : ℝ) (θ : Angles) :
    T.charge k ((x, y), θ) = 0 := by
  rw [hc]
  change fderiv ℝ (seedTaperDir (seedTaperTimeDir S.time) T.outgoing k) ((0, y), θ) ((1, 0), 0) = 0
  rw [(outerSlowStart_dir_zero h (by norm_num) θ _).fderiv_eq, fderiv_const_apply, zero_apply]

/-- At `κ = 1` the scaled inward velocity is `ε` times the error of the velocity. -/
theorem outerSlowStart_wave_zero {x : ℝ} {θ : Angles} (hq : (((x, y), θ) : Lift) ∈ S.dom k) :
    T.wave k ((0, y), θ) = S.eps (S.base k) * T.value k ((0, y), θ) := by
  have h₁ := T.value_eq k _ hq
  have h₂ : seedTaperZero (seedTaperDir (seedTaperTimeDir S.time) T.outgoing) k ((x, y), θ) = 0 :=
    (outerSlowStart_dir_zero h (by norm_num) θ _).self_of_nhds
  rw [h₂, sub_zero, T.value_zero k _ hq] at h₁
  exact h₁

/-- (3.35) where the outgoing primitive vanishes: the mean of `-value + ε² value²` at `κ = 1` is `Γ
+ ε mean`. -/
theorem outerSlowStart_mean_value (hc : T.charge = seedTaperCharge S T.outgoing) (hy : y ∈ S.disk k) (θ : Angles) :
    angularMean (fun α ↦ -T.value k ((0, y), α) + S.eps (S.base k) ^ 2 * T.value k ((0, y), α) ^ 2) =
      T.gap k ((0, y), θ) + S.eps (S.base k) * T.mean k ((0, y), θ) := by
  have hmem (α : Angles) : (((0, y), α) : Lift) ∈ S.dom k :=
    ⟨⟨by rw [T.lo_eq, T.hi_eq]; exact ⟨by norm_num, by norm_num⟩, hy⟩, mem_univ _⟩
  rw [← T.mean_eq k _ (hmem θ)]
  refine congrArg angularMean (funext fun α ↦ ?_)
  change _ = -T.value k ((0, y), α) - (T.outgoing k ((0, y), α) + T.shift) * T.charge k ((0, y), α) +
    T.wave k ((0, y), α) ^ 2 - 1 / 4 * (1 / 2 * ∑ a, seedTaperZero (S.rot a T.outgoing) k ((0, y), α) ^ 2)
  have h₁ (a : Fin 3 × Fin 3) : seedTaperZero (S.rot a T.outgoing) k ((0, y), α) = 0 := by
    change fderiv ℝ (T.outgoing k) ((0, y), α) _ = 0
    rw [(eventually_zero h (by norm_num) α).fderiv_eq, fderiv_const_apply, zero_apply]
  rw [outerSlowStart_charge_zero h hc, outerSlowStart_wave_zero h (hmem α)]
  simp only [h₁]
  norm_num
  ring

end Zero

variable {M hi ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi} {hε₀ : ε₀ < 1}

local notation "𝕂" => {k // S.eps (S.base k) ≤ ε₀}
local notation "𝔸" => SeedTaperAtlas.layer S M hi ε₀ hM hhi hε₀

/-- The graphs where the outgoing primitive vanishes. -/
theorem outerSlowStart_rise (hs : T.Small M hi ε₀ hM hhi hε₀) {k : 𝕂} {q : Lift} (hq : q ∈ (𝔸).dom k)
    (h : T.OuterSlowStartQuiet k.1 q.1.2) : T.rise ε₀ k q = -q.1.1 + T.shift +
      S.eps (S.base k.1) * S.traceAt ε₀ T.correction k q := by
  have h₁ : S.evalAt T.outgoing (outArg S) k q = 0 := by
    have h₂ := hs.outArg_mem k q hq
    rw [T.lo_eq, T.hi_eq] at h₂
    exact h.self_of_nhds _ h₂ _
  unfold rise
  rw [h₁, add_zero]

/-- The remainder of order `ε³` of the velocity before the mean. -/
@[expose] def outerSlowStartVelRest (hs : T.Small M hi ε₀ hM hhi hε₀) (w : 𝕂 → Lift → ℝ) (k : 𝕂) (q : Lift) : ℝ :=
  T.rise ε₀ k q * S.traceAt ε₀ T.slope k q + T.rise ε₀ k q ^ 2 * S.evalAt (seedTaperAvg 0
    (seedTaperDir ((1, 0), 0) (seedTaperAvg 0 (seedTaperDir ((1, 0), 0) T.wave)))) (T.inArg ε₀) k q -
      S.traceAt ε₀ T.correction k q - hs.coeff.root k q * w k q - S.traceAt ε₀ T.mean k q +
        S.eps (S.base k.1) * S.traceAt ε₀ T.value k q ^ 2

theorem outerSlowStartVelRest_good (hs : T.Small M hi ε₀ hM hhi hε₀) {w : 𝕂 → Lift → ℝ} (hw : (𝔸).Good w) :
    (𝔸).Good (outerSlowStartVelRest hs w) := by
  have h₁ := hs.rise_good
  have h₂ : (𝔸).Good fun k q ↦ T.rise ε₀ k q ^ 2 := (h₁.mul h₁).congr fun _ _ _ ↦ sq _
  have h₃ := T.value_good.traceAt (hM := hM) (hhi := hhi) (hε₀ := hε₀) T.lo_eq
  have h₄ : (𝔸).Good fun k q ↦ S.traceAt ε₀ T.value k q ^ 2 := (h₃.mul h₃).congr fun _ _ _ ↦ sq _
  exact (((((h₁.mul (T.slope_good.traceAt T.lo_eq)).add (h₂.mul (hs.in_good ((T.wave_good.dirR.avg 0).dirR.avg 0)))).sub
    (T.correction_good.traceAt T.lo_eq)).sub (hs.coeff.root_good.mul hw)).sub (T.mean_good.traceAt T.lo_eq)).add
      ((SeedTaperAtlas.Good.eps (𝔸)).mul h₄)

/-- Section 4.2, (4.13), where the outgoing primitive vanishes: the angular mean of the velocity of
the transition approximation on the graphs. -/
theorem outerSlowStart_mean_velocity (hs : T.Small M hi ε₀ hM hhi hε₀) {w : 𝕂 → Lift → ℝ} (hw : (𝔸).Good w)
    (hc : T.charge = seedTaperCharge S T.outgoing) {k : 𝕂} {q : Lift} (hq : q ∈ (𝔸).dom k)
    (h : T.OuterSlowStartQuiet k.1 q.1.2) :
    seedTaperMean (hs.graph.outerChartVel w) k q = 1 + S.eps (S.base k.1) ^ 2 *
      (q.1.1 - T.shift - T.gap k.1 ((0, q.1.2), q.2) - layerRoot (T.gap k.1 ((0, q.1.2), q.2)) q.1.1) +
        S.eps (S.base k.1) ^ 3 * seedTaperMean (outerSlowStartVelRest hs w) k q := by
  set ε := S.eps (S.base k.1)
  have hmem (α : Angles) : ((q.1, α) : Lift) ∈ (𝔸).dom k := ⟨hq.1, mem_univ _⟩
  have hz (α : Angles) := trace_mem_dom T (hmem α)
  have hgap (α : Angles) : T.gap k.1 ((0, q.1.2), α) = T.gap k.1 ((0, q.1.2), q.2) :=
    T.gap_prop.indep k.1 _ (hz α) _ (hz q.2) rfl
  have hmean₀ (α : Angles) : ε * T.mean k.1 ((0, q.1.2), α) = ε * T.mean k.1 ((0, q.1.2), q.2) := by
    have h₁ := outerSlowStart_mean_value h hc hq.1.2 α
    have h₂ := outerSlowStart_mean_value h hc hq.1.2 q.2
    rw [h₁, hgap α] at h₂
    linarith only [h₂]
  let c := q.1.1 - T.shift - layerRoot (T.gap k.1 ((0, q.1.2), q.2)) q.1.1 +
    ε * T.mean k.1 ((0, q.1.2), q.2)
  let f : Angles → ℝ := fun α ↦ -T.value k.1 ((0, q.1.2), α) + ε ^ 2 * T.value k.1 ((0, q.1.2), α) ^ 2
  -- The velocity before the mean.
  have hvel (α : Angles) : hs.graph.outerChartVel w k (q.1, α) = (1 + ε ^ 2 * c) + -ε ^ 2 * f α +
      ε ^ 3 * outerSlowStartVelRest hs w k (q.1, α) := by
    have h₁ := SeedTaperAtlas.evalAt_eq_add_add T.wave_good hs.inArg_mem (hmem α)
    have h₂ : S.traceAt ε₀ T.wave k (q.1, α) = ε * T.value k.1 ((0, q.1.2), α) := outerSlowStart_wave_zero h (hz α)
    have h₃ : S.traceAt ε₀ (seedTaperDir ((1, 0), 0) T.wave) k (q.1, α) =
        -1 + T.charge k.1 ((0, q.1.2), α) + ε * T.slope k.1 ((0, q.1.2), α) := by
      have h₄ := T.slope_eq k.1 _ (hz α)
      exact h₄
    rw [outerSlowStart_charge_zero h hc, add_zero] at h₃
    have h₄ : hs.coeff.root k (q.1, α) = layerRoot (T.gap k.1 ((0, q.1.2), q.2)) q.1.1 :=
      congrArg (layerRoot · q.1.1) (hgap α)
    have h₅ := outerSlowStart_rise hs (hmem α) h
    have h₆ : T.inArg ε₀ k (q.1, α) = ε * T.rise ε₀ k (q.1, α) := rfl
    have h₇ : (𝔸).one w k (q.1, α) = 1 + ε * w k (q.1, α) := rfl
    have h₈ : hs.graph.outerChartVel w k (q.1, α) = 1 + ε * S.evalAt T.wave (T.inArg ε₀) k (q.1, α) -
        ε ^ 2 * (hs.coeff.root k (q.1, α) * (𝔸).one w k (q.1, α)) := rfl
    have h₉ : S.traceAt ε₀ T.mean k (q.1, α) = T.mean k.1 ((0, q.1.2), α) := rfl
    have h₁₀ : S.traceAt ε₀ T.value k (q.1, α) = T.value k.1 ((0, q.1.2), α) := rfl
    have h₁₁ : S.traceAt ε₀ T.slope k (q.1, α) = T.slope k.1 ((0, q.1.2), α) := rfl
    have h₁₂ := hmean₀ α
    unfold outerSlowStartVelRest
    rw [h₈, h₁, h₂, h₃, h₇, h₆, h₄, h₉, h₁₀, h₁₁]
    dsimp only at h₅ ⊢
    simp only [c, f]
    linear_combination (-ε ^ 2) * h₅ + ε ^ 2 * h₁₂
  have hf : Continuous f := by
    have h₁ := (T.value_good.reg.continuous_angles (hz q.2))
    exact h₁.neg.add (continuous_const.mul (h₁.pow 2))
  have hg := (outerSlowStartVelRest_good hs hw).reg.continuous_angles hq
  change angularMean (fun α ↦ hs.graph.outerChartVel w k (q.1, α)) = _
  rw [funext hvel, outerSlowStart_mean_affine hf hg]
  have h₁ : angularMean f = _ := outerSlowStart_mean_value h hc hq.1.2 q.2
  rw [h₁]
  change _ = _ + ε ^ 3 * angularMean _
  simp only [c]
  ring

end SeedTaperTraces

end NLW
