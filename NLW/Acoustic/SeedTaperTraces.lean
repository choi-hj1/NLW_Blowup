module

public import NLW.Acoustic.SeedTaperCompose
public import NLW.Acoustic.SeedTaperResidual
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The traces at `κ = 1` which determine the moving graph

Section 4.1. The graphs of the layer are built from the outgoing primitive and from the inward
velocity near `κ = 1`. This module states what is used of them: uniform derivatives in the scaled
coordinate `x = (κ - 1)/ε`, the agreement of the two profiles at `κ = 1` in value and in slope to
leading order, the wave equation at `κ = 1` to leading order, and the sign of the mean of the
normalized tilt. These are assumptions of `SeedTaperTraces`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Plane" => Fin 3 × Fin 3

variable {ι K : Type*}

/-- The profiles near `κ = 1` in the coordinate `x = (κ - 1)/ε`, `|x| < 2`, and their traces at `x =
0` (Section 4.1, (3.33)). The inward velocity is `R = 1 + ε wave`, the outgoing primitive `Q^out` is
`outgoing`, the charge is `q_z`, and the gap is `Γ`. The remainders `value`, `slope`,
`outgoingSlope`, `curvature` and `mean` are bounded with all derivatives. -/
structure SeedTaperTraces (S : SeedTaperAtlas ι K) where
  wave : K → Lift → ℝ
  outgoing : K → Lift → ℝ
  charge : K → Lift → ℝ
  gap : K → Lift → ℝ
  inward : K → Lift → ℝ
  value : K → Lift → ℝ
  slope : K → Lift → ℝ
  outgoingSlope : K → Lift → ℝ
  curvature : K → Lift → ℝ
  mean : K → Lift → ℝ
  /-- The constant `c₀` of the graphs. -/
  shift : ℝ
  lo_eq : ∀ k, S.lo k = -2
  hi_eq : S.hi = 2
  wave_good : S.Good wave
  outgoing_good : S.Good outgoing
  charge_good : S.Good charge
  value_good : S.Good value
  slope_good : S.Good slope
  outgoingSlope_good : S.Good outgoingSlope
  curvature_good : S.Good curvature
  mean_good : S.Good mean
  gap_prop : SeedTaperGap S.toSeedTaperWindow gap
  gap_global : S.Global gap
  charge_mean : ∀ k, ∀ q ∈ S.dom k, seedTaperMean charge k q = 0
  /-- The inward potential has the velocity `R = 1 + ε wave`. -/
  inward_smooth : ∀ k, ∀ q ∈ S.dom k, ContDiffAt ℝ ∞ (inward k)
    ((1 + S.eps (S.base k) * q.1.1, q.1.2), q.2)
  inward_eq : ∀ k, ∀ q ∈ S.dom k, 2 * fderiv ℝ (inward k)
    ((1 + S.eps (S.base k) * q.1.1, q.1.2), q.2) seedTaperNull = 1 + S.eps (S.base k) * wave k q
  /-- The outgoing and the inward velocity agree at `κ = 1` to leading order. -/
  value_eq : ∀ k, ∀ q ∈ S.dom k, seedTaperZero wave k q -
    seedTaperZero (seedTaperDir (seedTaperTimeDir S.time) outgoing) k q =
      S.eps (S.base k) * value k q
  /-- The slope of the inward velocity at `κ = 1` is `-1 + Z` to leading order. -/
  slope_eq : ∀ k, ∀ q ∈ S.dom k, seedTaperZero (seedTaperDir ((1, 0), 0) wave) k q =
    -1 + charge k q + S.eps (S.base k) * slope k q
  /-- The slope of the outgoing velocity at `κ = 1` is the charge to leading
  order. -/
  outgoingSlope_eq : ∀ k, ∀ q ∈ S.dom k,
    seedTaperZero (seedTaperDir ((1, 0), 0) (seedTaperDir (seedTaperTimeDir S.time) outgoing)) k q =
      charge k q + S.eps (S.base k) * outgoingSlope k q
  /-- `-1/4` of the angular Laplacian of the outgoing primitive at `κ = 1` is the
  charge to leading order. -/
  curvature_eq : ∀ k, ∀ q ∈ S.dom k,
    -(1 / 4) * (1 / 2 * ∑ a, seedTaperZero (S.rot a (S.rot a outgoing)) k q) =
      charge k q + S.eps (S.base k) * curvature k q
  /-- The mean of the normalized tilt at `κ = 1` is the gap `Γ` to leading order ((3.35), (3.34)).
-/
  mean_eq : ∀ k, ∀ q ∈ S.dom k, seedTaperMean (fun k q ↦ -value k q -
    (seedTaperZero outgoing k q + shift) * charge k q + seedTaperZero wave k q ^ 2 -
      1 / 4 * (1 / 2 * ∑ a, seedTaperZero (S.rot a outgoing) k q ^ 2)) k q =
        gap k q + S.eps (S.base k) * mean k q
  charge_zero : ∀ k, ∀ q ∈ S.dom k, charge k q = seedTaperZero charge k q
  gap_zero : ∀ k, ∀ q ∈ S.dom k, gap k q = seedTaperZero gap k q
  value_zero : ∀ k, ∀ q ∈ S.dom k, value k q = seedTaperZero value k q

namespace SeedTaperTraces

variable {S : SeedTaperAtlas ι K} (T : SeedTaperTraces S)

/-- The part of the normalized tilt at `κ = 1` without the correction `B₁`. -/
@[expose] def base (k : K) (q : Lift) : ℝ :=
  -T.value k q - (seedTaperZero T.outgoing k q + T.shift) * T.charge k q +
    seedTaperZero T.wave k q ^ 2 -
      1 / 4 * (1 / 2 * ∑ a, seedTaperZero (S.rot a T.outgoing) k q ^ 2)

theorem base_good : S.Good T.base := by
  have hc := SeedTaperAtlas.Good.const S
  have h1 : S.Good fun k q ↦ seedTaperZero T.wave k q ^ 2 :=
    (T.wave_good.zero_slice.mul T.wave_good.zero_slice).congr fun _ _ _ ↦ sq _
  have h2 (a : Plane) : S.Good fun k q ↦ seedTaperZero (S.rot a T.outgoing) k q ^ 2 :=
    ((T.outgoing_good.rot a).zero_slice.mul (T.outgoing_good.rot a).zero_slice).congr
      fun _ _ _ ↦ sq _
  exact ((T.value_good.neg.sub ((T.outgoing_good.zero_slice.add (hc T.shift)).mul
    T.charge_good)).add h1).sub ((hc (1 / 4)).mul ((hc (1 / 2)).mul
      (SeedTaperAtlas.Good.sum _ fun a _ ↦ h2 a)))

/-- The correction `B₁` of the graph (Lemma 3.10): it removes the part of the tilt with nonzero
angular frequency. -/
@[expose] def correction (k : K) (q : Lift) : ℝ := -seedTaperTimeInv S.time T.base k q

theorem correction_good : S.Good T.correction := T.base_good.timeInv.neg

theorem dir_correction {k : K} {q : Lift} (hq : q ∈ S.dom k) :
    seedTaperDir (seedTaperTimeDir S.time) T.correction k q =
      -(T.base k q - (T.gap k q + S.eps (S.base k) * T.mean k q)) := by
  have h1 := ((T.base_good.reg.timeInv S.time_pos).2 k q hq).1
  have h2 : seedTaperDir (seedTaperTimeDir S.time) T.correction k q =
      -seedTaperDir (seedTaperTimeDir S.time) (seedTaperTimeInv S.time T.base) k q :=
    DFunLike.congr_fun (fderiv_fun_neg (f := seedTaperTimeInv S.time T.base k) (x := q)) _
  have h3 : seedTaperMean T.base k q = T.gap k q + S.eps (S.base k) * T.mean k q :=
    T.mean_eq k q hq
  rw [h2, h1, h3]

/-- A common bound for the profiles of the graph. -/
theorem exists_profile_bound : ∃ X > 0, ∀ k, ∀ q ∈ S.dom k,
    |T.outgoing k q| ≤ X ∧ |T.correction k q| ≤ X ∧ |T.wave k q| ≤ X ∧
      |seedTaperDir ((1, 0), 0) T.outgoing k q| ≤ X := by
  have h1 {F : K → Lift → ℝ} (hF : S.Good F) : ∃ X ≥ 0, ∀ k, ∀ q ∈ S.dom k, |F k q| ≤ X := by
    obtain ⟨C, hC, b, hb⟩ := (hF.1 0).exists_abs_le
    refine ⟨C * 5 ^ b, by positivity, fun k q hq ↦ (hb k q hq).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (S.one_le_wt hq)) ?_ _) hC)⟩
    have h2 : S.lo k < q.1.1 := hq.1.1.1
    rw [T.lo_eq] at h2
    change 1 + S.hi - q.1.1 ≤ 5
    rw [T.hi_eq]
    linarith only [h2]
  obtain ⟨a, ha, h₁⟩ := h1 T.outgoing_good
  obtain ⟨b, hb, h₂⟩ := h1 T.correction_good
  obtain ⟨c, hc, h₃⟩ := h1 T.wave_good
  obtain ⟨d, hd, h₄⟩ := h1 T.outgoing_good.dirR
  refine ⟨a + b + c + d + 1, by positivity, fun k q hq ↦ ⟨?_, ?_, ?_, ?_⟩⟩
  · linarith only [h₁ k q hq, hb, hc, hd]
  · linarith only [h₂ k q hq, ha, hc, hd]
  · linarith only [h₃ k q hq, ha, hb, hd]
  · linarith only [h₄ k q hq, ha, hb, hc]

end SeedTaperTraces

/-- For small `ε` the logarithmic interval times `ε` is small. -/
theorem exists_seedTaper_eps_mul_log_le (M X : ℝ) :
    ∃ ε₀ > 0, ε₀ < 1 ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ε * (M * Real.log ε⁻¹ + X) ≤ 1 / 2 := by
  have h1 : Tendsto (fun ε : ℝ ↦ ε * (M * Real.log ε⁻¹ + X)) (𝓝[>] 0) (𝓝 0) := by
    have h2 : Tendsto (fun ε : ℝ ↦ -M * (ε * Real.log ε) + ε * X) (𝓝[>] 0) (𝓝 0) := by
      have h3 : Tendsto (fun ε : ℝ ↦ -M * (ε * Real.log ε) + ε * X) (𝓝 0)
          (𝓝 (-M * (0 * Real.log 0) + 0 * X)) :=
        ((continuous_const.mul Real.continuous_mul_log).add
          (continuous_id.mul continuous_const)).tendsto 0
      simp only [zero_mul, mul_zero, add_zero] at h3
      exact h3.mono_left nhdsWithin_le_nhds
    refine h2.congr fun ε ↦ ?_
    rw [Real.log_inv]
    ring
  obtain ⟨δ, hδ, h2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (h1.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  have hδ' : (0 : ℝ) < δ := hδ
  refine ⟨min (δ / 2) (1 / 2), by positivity, (min_le_right _ _).trans_lt (by norm_num),
    fun ε hε hle ↦ le_of_lt (h2 ⟨hε, ?_⟩)⟩
  exact (hle.trans (min_le_left _ _)).trans_lt (half_lt_self hδ')

end NLW
