module

public import NLW.Acoustic.VanishCloseBandSumIdentity
public import NLW.Acoustic.VanishCloseTransportRapid

import all NLW.Acoustic.GraphJoinSignedComposition
import all NLW.Acoustic.GraphJoinSignedMetric
import all NLW.Acoustic.GraphJoinSignedMixedRows
import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.VanishCloseBandSumRates
import all NLW.Acoustic.VanishCloseTransportCommutator
import all NLW.Acoustic.VanishCloseTransportRapid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The balance of the state against symbols of negative order

Section 8.9, proof of Lemma 8.14, and (8.23) on the face `k = ∞`: in the integrated derivative of
the pairing with `H Op_h(q)` the drift and the forcing gain a power of the scale, and the products
with the generator are replaced by pointwise products. Here the symbol `f` contains the factor `H`,
so it has negative order. The letters `H` and `λ` stand for the scale `h` and the root `λ_b` of the
metric in unscaled covectors, so that `H λ = k`.

* `GraphJoinFailureSequence.bandSumFrequency`: the symbol `λ + 𝒱 / (H² λ)`. The three balances of
the pairs of components of the state are proved in `VanishCloseBandSumState`
(`tendsto_state_balance`).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ComplexConjugate SchwartzMap Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "PT" => ℝ × Space × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "νs" => highSignedShiftMeasure
local notation "Pair" => vanishCloseBandSumPairing

/-- A factor depending on the time only may be moved from an amplitude to the symbol. -/
theorem vanishCloseBandSumPairing_time_factor (f : PT → ℝ) (c : ℝ → ℝ) (q : ℝ → Space → Space → ℂ)
    (u v : FT → ℂ) :
    Pair f (graphJoinPhysicalApplyRow (fun t z ξ ↦ (c t : ℂ) * q t z ξ) u) v =
      Pair (fun p ↦ c p.1 * f p) (graphJoinPhysicalApplyRow q u) v := by
  have h (t : ℝ) (z ξ : Space) : vanishCloseBandSumAmp (fun p ↦ c p.1 * f p) t z ξ =
      (c t : ℂ) * vanishCloseBandSumAmp f t z ξ := by
    unfold vanishCloseBandSumAmp
    rw [← rapid_amplitude_const_mul]
    simp only [Complex.ofReal_mul]
  unfold vanishCloseBandSumPairing graphJoinMidpointPairing
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  simp only [highPhysicalMidpointKernel, h, graphJoinPhysicalApplyRow, weylFourierOp, mul_assoc,
    integral_const_mul]
  ring

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)

/-- The root of the metric of the extracted member, in unscaled radian covectors. -/
@[expose] def bandSumRoot (m : ℕ) : PT → ℝ := vanishCloseRootSymbol (S.metric (S.σ m))

/-- The second-row symbol `λ + 𝒱 / (H² λ)` of the generator. -/
@[expose] def bandSumFrequency (m : ℕ) (p : PT) : ℝ :=
  S.bandSumRoot m p + S.rapidPotential (S.σ m) p.1 / (S.bandScale m p.1 ^ 2 * S.bandSumRoot m p)

/-- The leading part of the pairing of the rate of the `i`-th component of the state. -/
@[expose] def bandSumLeading (m : ℕ) (f : PT → ℝ) (i : Fin 2) (v : FT → ℂ) : ℂ :=
  ![Pair (fun p ↦ S.bandSumRoot m p * f p) (S.bandSumState m 1) v,
    -Pair (fun p ↦ S.bandSumFrequency m p * f p) (S.bandSumState m 0) v] i

variable {S}

namespace VanishCloseBandSumCoefficients

variable {K : Set Space} {D κ K₀ : ℝ} (hS : S.VanishCloseBandSumCoefficients K D κ K₀)

include hS

theorem root_pos (m : ℕ) (p : PT) : 0 < S.bandSumRoot m p :=
  Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg (sq_nonneg _) (hS.metric_nonneg m (p.1, p.2.1) _)))

theorem contDiff_root (m : ℕ) : ContDiff ℝ ∞ (S.bandSumRoot m) := by
  have h : ContDiff ℝ ∞ (vanishCloseRootSymbol (S.metric (S.σ m))) :=
    (graph_join_radian_root_joint_contDiff (S.metric (S.σ m)) (hS.metric_smooth m)
      (hS.metric_nonneg m)).comp ((contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).prodMk
        (contDiff_snd.comp contDiff_snd))
  exact h

theorem contDiff_frequency (m : ℕ) : ContDiff ℝ ∞ (S.bandSumFrequency m) := by
  have hH : ContDiff ℝ ∞ (S.bandScale m) :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  have hH₀ (t : ℝ) : 0 < S.bandScale m t := mul_pos (S.k_pos _) (Real.exp_pos _)
  exact (hS.contDiff_root m).add (((hS.rapid_smooth m).comp contDiff_fst).div
    (((hH.comp contDiff_fst).pow 2).mul (hS.contDiff_root m))
      fun p ↦ (mul_pos (pow_pos (hH₀ p.1) 2) (hS.root_pos m p)).ne')

/-- The amplitudes of the generators are those of their symbols. -/
theorem generator_symbols (m : ℕ) (t : ℝ) (y ξ : Space) :
    weylShiftSymbol νs (S.bandSumRootAmp m false t) y ξ = (S.bandSumRoot m (t, y, ξ) : ℂ) ∧
    weylShiftSymbol νs (S.bandSumRootAmp m true t) y ξ = ((S.bandSumRoot m (t, y, ξ))⁻¹ : ℝ) ∧
    weylShiftSymbol νs (S.bandSumDriftAmp m t) y ξ =
      (vanishCloseDriftSymbol (S.drift (S.σ m)) (t, y, ξ) : ℂ) := by
  have h (inv : Bool) := ((graph_join_metric_signed_symbol
    (fun i j x ↦ S.metric (S.σ m) i j (t, x)) hS.isCompact
    (fun i j ↦ (hS.metric_smooth m i j).comp (contDiff_const.prodMk contDiff_id))
    (fun i j y hy ↦ hS.metric_exterior m i j (t, y) hy) hS.elliptic_pos.le
    (fun y ξ ↦ hS.metric_elliptic m (t, y) ξ) y ξ).1 inv).2
  refine ⟨?_, ?_, weylShiftSymbol_common_drift (hS.drift_smooth m) hS.isCompact
    (hS.drift_exterior m) t y ξ⟩
  · have h' := h false
    simp only [Bool.false_eq_true, ite_false] at h'
    exact h'
  · have h' := h true
    simp only [ite_true] at h'
    exact h'.trans (Complex.ofReal_inv _).symm

/-- The rapid factor `𝒱 / (2 H²)` is at most `K₀ / (2 H²)`. -/
theorem abs_rapid_factor_le (m : ℕ) (t : ℝ) :
    |S.rapidPotential (S.σ m) t / (2 * S.bandScale m t ^ 2)| ≤ K₀ / (2 * S.bandScale m t ^ 2) := by
  have hp : 0 < 2 * S.bandScale m t ^ 2 :=
    mul_pos two_pos (pow_pos (mul_pos (S.k_pos _) (Real.exp_pos _)) 2)
  rw [abs_div, abs_of_pos hp]
  exact div_le_div_of_nonneg_right ((hS.energy _ (S.mem _).1).rapid_bound _) hp.le

section Limit

variable {f : ℕ → PT → ℝ} {s : ℝ} (hf : VanishCloseBandSumSymbol K s f) (hs : s ∈ Ico (-2 : ℝ) 0)
  {b₀ : ℝ} (hb₀ : 0 < b₀) (hfH : ∀ m t y ξ, S.bandScale m t * J ξ < b₀ → f m (t, y, ξ) = 0)
  {v : ℕ → FT → ℂ} (hvm : ∀ m, Measurable (v m)) (hv : ∀ m, MemLp (v m) 2 MFT)
  (hvb : ∃ B : ℝ, ∀ m, lpNorm (v m) 2 MFT ≤ B)

include hf hs hvm hv hvb

/-- The products with the root and with the drift. -/
private theorem tendsto_mode_products (plus : Bool) :
    Tendsto (fun m ↦
      Pair (f m) (graphJoinPhysicalApplyRow (S.bandSumRootAmp m false) (S.bandMode m plus)) (v m) -
        Pair (fun p ↦ S.bandSumRoot m p * f m p) (S.bandMode m plus) (v m)) atTop (𝓝 0) ∧
    Tendsto (fun m ↦
      Pair (f m) (graphJoinPhysicalApplyRow (S.bandSumDriftAmp m) (S.bandMode m plus)) (v m) -
        Pair (fun p ↦ vanishCloseDriftSymbol (S.drift (S.σ m)) p * f m p) (S.bandMode m plus)
          (v m)) atTop (𝓝 0) := by
  obtain ⟨A, -, hW⟩ := hS.exists_generator_bounds
  choose h₁ h₂ _ _ _ using hW
  choose W₁ w₁ using h₁
  choose W₂ w₂ using h₂
  have hs' : s ∈ Icc (-2 : ℝ) 3 := ⟨hs.1, hs.2.le.trans (by norm_num)⟩
  have h1 : (1 : ℝ) ∈ Icc (-2 : ℝ) 1 := by norm_num
  have hs₁ : s + 1 < 1 := by linarith only [hs.2]
  obtain ⟨hum, hu⟩ := hS.mode_free plus
  have hproj (i : Fin 3) := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).contDiff (n := (∞ : ℕ∞ω))
  exact ⟨tendsto_bandSumPairing_product hS.isCompact hf hS.contDiff_root hs' h1 hs₁ W₂ w₂
      (fun m ↦ (hS.measurable_generators m).1 false) (fun m t y ξ ↦ (hS.generator_symbols m t y ξ).1)
      hum hu hvm hv hvb,
    tendsto_bandSumPairing_product hS.isCompact hf (fun m ↦ ContDiff.sum fun i _ ↦
        ((hproj i).comp ((hS.drift_smooth m).comp (contDiff_fst.prodMk
          (contDiff_fst.comp contDiff_snd)))).mul ((hproj i).comp (contDiff_snd.comp contDiff_snd)))
      hs' h1 hs₁ W₁ w₁ (fun m ↦ (hS.measurable_generators m).2.1)
      (fun m t y ξ ↦ (hS.generator_symbols m t y ξ).2.2) hum hu hvm hv hvb⟩

include hb₀ hfH

/-- The product with the rapid potential. The factor `H⁻²` costs two orders on the support of the
test, and the reciprocal root gains one of them. -/
private theorem tendsto_rapid_product :
    Tendsto (fun m ↦
      Pair (f m) (graphJoinPhysicalApplyRow (S.bandSumRapidAmp m) (S.bandSumState m 0)) (v m) -
        Pair (fun p ↦ S.rapidPotential (S.σ m) p.1 / (2 * S.bandScale m p.1 ^ 2) *
          ((S.bandSumRoot m p)⁻¹ * f m p)) (S.bandSumState m 0) (v m)) atTop (𝓝 0) := by
  obtain ⟨A, -, hW⟩ := hS.exists_generator_bounds
  choose _ _ h₃ _ _ using hW
  choose W₃ w₃ using h₃
  obtain ⟨C, hC, hj⟩ := hf.jets
  have hK₀ := (hS.energy _ (S.mem 0).1).nonneg
  have hH (m : ℕ) (t : ℝ) : 0 < S.bandScale m t := mul_pos (S.k_pos _) (Real.exp_pos _)
  have hHs (m : ℕ) : ContDiff ℝ ∞ (S.bandScale m) :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  let c (m : ℕ) (t : ℝ) : ℝ := S.rapidPotential (S.σ m) t / (2 * S.bandScale m t ^ 2)
  have hcs (m : ℕ) : ContDiff ℝ ∞ (c m) := (hS.rapid_smooth m).div
    (contDiff_const.mul ((hHs m).pow 2)) fun t ↦ (mul_pos two_pos (pow_pos (hH m t) 2)).ne'
  have hf' : VanishCloseBandSumSymbol K (s + 2) (fun m p ↦ c m p.1 * f m p) := by
    refine ⟨fun m ↦ ((hcs m).comp contDiff_fst).mul (hf.smooth m), fun m ↦ (hf.compact m).mul_left,
      fun m t y ξ hy ↦ ?_, _, by positivity, fun m t r hr y ξ ↦ rapid_test_jets (P := K₀) hb₀ (hH m)
        hK₀ (hS.abs_rapid_factor_le m) hC (hfH m) (hf.smooth m) (hj m) t r hr y ξ⟩
    change c m t * f m (t, y, ξ) = 0
    rw [hf.exterior m t y ξ hy, mul_zero]
  have hlim := tendsto_bandSumPairing_product hS.isCompact hf'
    (F := fun m ↦ S.bandSumRootAmp m true) (R := fun m p ↦ (S.bandSumRoot m p)⁻¹)
    (fun m ↦ (hS.contDiff_root m).inv fun p ↦ (hS.root_pos m p).ne')
    ⟨by linarith only [hs.1], by linarith only [hs.2]⟩ (by norm_num : (-1 : ℝ) ∈ Icc (-2 : ℝ) 1)
    (by linarith only [hs.2]) W₃ w₃ (fun m ↦ (hS.measurable_generators m).1 true)
    (fun m t y ξ ↦ (hS.generator_symbols m t y ξ).2.1) (hS.state_free 0).1 (hS.state_free 0).2
    hvm hv hvb
  refine hlim.congr fun m ↦ ?_
  have h₁ := vanishCloseBandSumPairing_time_factor (f m) (c m) (S.bandSumRootAmp m true)
    (S.bandSumState m 0) (v m)
  have h₂ : (fun p ↦ (S.bandSumRoot m p)⁻¹ * (c m p.1 * f m p)) = fun p ↦
      S.rapidPotential (S.σ m) p.1 / (2 * S.bandScale m p.1 ^ 2) *
        ((S.bandSumRoot m p)⁻¹ * f m p) := by
    funext p
    exact mul_left_comm _ _ _
  rw [h₂, ← h₁]
  rfl

end Limit

end VanishCloseBandSumCoefficients
end GraphJoinFailureSequence
end NLW
