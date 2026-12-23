module

public import NLW.Acoustic.VanishCloseBandSumState
public import NLW.Acoustic.VanishCloseHighFaceEnergyProduct

import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.VanishCloseBandSumBalance
import all NLW.Acoustic.VanishCloseBandSumRates
import all NLW.Acoustic.VanishCloseTransportBand
import all NLW.Acoustic.VanishCloseTransportBounded
import all NLW.Acoustic.VanishCloseTransportRapid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The balances of the state for symbols of order zero

Section 8.8, Lemma 8.13: the test matrix is `Q P_± + Q (M_± - P_±)`, and the second part has order
zero with a gain. For symbols of order zero which vanish at small scaled frequencies, the balances
of the components of the state hold up to a bounded error, for large `m`. A gain which tends to zero
then removes the error (used in `VanishCloseHighFaceEnergyCorrection`).

* `VanishCloseBandSumCoefficients.principal_error`, `.drift_error`: the errors in terms of the modes.
* `VanishCloseBandSumCoefficients.exists_product_errors`: their bounds.
* `VanishCloseBandSumCoefficients.exists_state_balance_bound`: the balances with a bounded error.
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
local notation "Pair" => vanishCloseBandSumPairing

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)

/-- The error of the product with the root, for one signed mode. -/
@[expose] def highRootError (m : ℕ) (f : PT → ℝ) (plus : Bool) (v : FT → ℂ) : ℂ :=
  Pair f (graphJoinPhysicalApplyRow (S.bandSumRootAmp m false) (S.bandMode m plus)) v -
    Pair (fun p ↦ S.bandSumRoot m p * f p) (S.bandMode m plus) v

/-- The error of the product with the drift, for one signed mode. -/
@[expose] def highDriftError (m : ℕ) (f : PT → ℝ) (plus : Bool) (v : FT → ℂ) : ℂ :=
  Pair f (graphJoinPhysicalApplyRow (S.bandSumDriftAmp m) (S.bandMode m plus)) v -
    Pair (fun p ↦ vanishCloseDriftSymbol (S.drift (S.σ m)) p * f p) (S.bandMode m plus) v

/-- The error of the product with the rapid potential. -/
@[expose] def highRapidError (m : ℕ) (f : PT → ℝ) (v : FT → ℂ) : ℂ :=
  Pair f (graphJoinPhysicalApplyRow (S.bandSumRapidAmp m) (S.bandSumState m 0)) v -
    Pair (fun p ↦ S.rapidPotential (S.σ m) p.1 / (2 * S.bandScale m p.1 ^ 2) *
      ((S.bandSumRoot m p)⁻¹ * f p)) (S.bandSumState m 0) v

variable {S}

namespace VanishCloseBandSumCoefficients

variable {K : Set Space} {D κ K₀ : ℝ} (hS : S.VanishCloseBandSumCoefficients K D κ K₀)

include hS

theorem contDiff_driftSymbol (m : ℕ) :
    ContDiff ℝ ∞ (vanishCloseDriftSymbol (S.drift (S.σ m))) := by
  have hproj (i : Fin 3) := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).contDiff (n := (∞ : ℕ∞ω))
  exact ContDiff.sum fun i _ ↦ ((hproj i).comp ((hS.drift_smooth m).comp (contDiff_fst.prodMk
    (contDiff_fst.comp contDiff_snd)))).mul ((hproj i).comp (contDiff_snd.comp contDiff_snd))

section Errors

variable {m : ℕ} {f : PT → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) {v : FT → ℂ}
  (hvm : Measurable v) (hv : MemLp v 2 MFT)

include hf hfc hvm hv

/-- The errors of the drift part of the rate, in terms of the signed modes. -/
theorem drift_error :
    (Pair f (S.bandSumDrift m 0) v -
      Pair (fun p ↦ vanishCloseDriftSymbol (S.drift (S.σ m)) p * f p) (S.bandSumState m 0) v =
        S.highDriftError m f true v + S.highDriftError m f false v) ∧
    Pair f (S.bandSumDrift m 1) v -
      Pair (fun p ↦ vanishCloseDriftSymbol (S.drift (S.σ m)) p * f p) (S.bandSumState m 1) v =
        Complex.I * (S.highDriftError m f true v - S.highDriftError m f false v) := by
  obtain ⟨T, -, hT⟩ := exists_vanishCloseBandSum_time hfc
  have h₁ (t : ℝ) (ht : t ≥ T) (y ξ : Space) : f (t, y, ξ) = 0 := hT t (le_trans ht (le_abs_self t)) y ξ
  have h₂ (t : ℝ) (ht : t ≥ T) (y ξ : Space) :
      vanishCloseDriftSymbol (S.drift (S.σ m)) (t, y, ξ) * f (t, y, ξ) = 0 := by rw [h₁ t ht y ξ, mul_zero]
  have hd := hS.contDiff_driftSymbol m
  have hZ (plus : Bool) : VanishCloseBandSumSlab T (S.bandMode m plus) :=
    .of_memLp ((hS.mode_free plus).1 m) ((hS.mode_free plus).2.1 m)
  have hE := (hS.slab_rows m T).2.1
  have hV : VanishCloseBandSumSlab T v := .of_memLp hvm hv
  constructor
  · change Pair f (graphJoinPhysicalApplyRow (S.bandSumDriftAmp m) (S.bandMode m true) +
      graphJoinPhysicalApplyRow (S.bandSumDriftAmp m) (S.bandMode m false)) v -
        Pair (fun p ↦ vanishCloseDriftSymbol (S.drift (S.σ m)) p * f p)
          (S.bandMode m true + S.bandMode m false) v = _
    rw [vanishCloseBandSumPairing_add_left hf hfc h₁ (hE _) (hE _) hV,
      vanishCloseBandSumPairing_add_left (hd.mul hf) hfc.mul_left h₂ (hZ _) (hZ _) hV]
    unfold highDriftError
    ring
  · have hsub {f : PT → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
        (hfT : ∀ t ≥ T, ∀ y ξ, f (t, y, ξ) = 0) {u w : FT → ℂ} (hu : VanishCloseBandSumSlab T u)
        (hw : VanishCloseBandSumSlab T w) : Pair f (Complex.I • (u - w)) v =
          Complex.I * (Pair f u v - Pair f w v) := by
      rw [vanishCloseBandSumPairing_smul_left, sub_eq_add_neg, ← neg_one_smul ℂ w,
        vanishCloseBandSumPairing_add_left hf hfc hfT hu (hw.const_smul _) hV,
        vanishCloseBandSumPairing_smul_left]
      ring
    change Pair f (Complex.I • (graphJoinPhysicalApplyRow (S.bandSumDriftAmp m) (S.bandMode m true) -
      graphJoinPhysicalApplyRow (S.bandSumDriftAmp m) (S.bandMode m false))) v -
        Pair (fun p ↦ vanishCloseDriftSymbol (S.drift (S.σ m)) p * f p)
          (Complex.I • (S.bandMode m true - S.bandMode m false)) v = _
    rw [hsub hf hfc h₁ (hE _) (hE _), hsub (hd.mul hf) hfc.mul_left h₂ (hZ _) (hZ _)]
    unfold highDriftError
    ring

/-- The errors of the principal part of the rate, in terms of the signed modes. -/
theorem principal_error :
    (Pair f (S.bandSumPrincipal m 0) v - S.bandSumLeading m f 0 v =
      Complex.I * (S.highRootError m f true v - S.highRootError m f false v)) ∧
    Pair f (S.bandSumPrincipal m 1) v - S.bandSumLeading m f 1 v =
      -(S.highRootError m f true v + S.highRootError m f false v + 2 * S.highRapidError m f v) := by
  obtain ⟨T, -, hT⟩ := exists_vanishCloseBandSum_time hfc
  have h₁ (t : ℝ) (ht : t ≥ T) (y ξ : Space) : f (t, y, ξ) = 0 := hT t (le_trans ht (le_abs_self t)) y ξ
  have h₂ (t : ℝ) (ht : t ≥ T) (y ξ : Space) : S.bandSumRoot m (t, y, ξ) * f (t, y, ξ) = 0 := by
    rw [h₁ t ht y ξ, mul_zero]
  have hZ (plus : Bool) : VanishCloseBandSumSlab T (S.bandMode m plus) :=
    .of_memLp ((hS.mode_free plus).1 m) ((hS.mode_free plus).2.1 m)
  obtain ⟨hG, -, hP⟩ := hS.slab_rows m T
  have hV : VanishCloseBandSumSlab T v := .of_memLp hvm hv
  have hroot := (hS.contDiff_root m).mul hf
  have hrootc : HasCompactSupport (fun p ↦ S.bandSumRoot m p * f p) := hfc.mul_left
  constructor
  · have hsub {f : PT → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
        (hfT : ∀ t ≥ T, ∀ y ξ, f (t, y, ξ) = 0) {u w : FT → ℂ} (hu : VanishCloseBandSumSlab T u)
        (hw : VanishCloseBandSumSlab T w) : Pair f (Complex.I • (u - w)) v =
          Complex.I * (Pair f u v - Pair f w v) := by
      rw [vanishCloseBandSumPairing_smul_left, sub_eq_add_neg, ← neg_one_smul ℂ w,
        vanishCloseBandSumPairing_add_left hf hfc hfT hu (hw.const_smul _) hV,
        vanishCloseBandSumPairing_smul_left]
      ring
    change Pair f (Complex.I •
      (graphJoinPhysicalApplyRow (S.bandSumRootAmp m false) (S.bandMode m true) -
        graphJoinPhysicalApplyRow (S.bandSumRootAmp m false) (S.bandMode m false))) v -
        Pair (fun p ↦ S.bandSumRoot m p * f p)
          (Complex.I • (S.bandMode m true - S.bandMode m false)) v = _
    rw [hsub hf hfc h₁ (hG _) (hG _), hsub hroot hrootc h₂ (hZ _) (hZ _)]
    unfold highRootError
    ring
  · have hH (t : ℝ) : 0 < S.bandScale m t := mul_pos (S.k_pos _) (Real.exp_pos _)
    have hHs : ContDiff ℝ ∞ (S.bandScale m) :=
      contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
    let ρ (p : PT) : ℝ := S.rapidPotential (S.σ m) p.1 / (2 * S.bandScale m p.1 ^ 2) *
      ((S.bandSumRoot m p)⁻¹ * f p)
    have hρ : ContDiff ℝ ∞ ρ := (((hS.rapid_smooth m).comp contDiff_fst).div
      (contDiff_const.mul ((hHs.comp contDiff_fst).pow 2))
        fun p ↦ (mul_pos two_pos (pow_pos (hH p.1) 2)).ne').mul
      (((hS.contDiff_root m).inv fun p ↦ (hS.root_pos m p).ne').mul hf)
    have hρc : HasCompactSupport ρ := hfc.mul_left.mul_left
    have hμ : (fun p ↦ S.bandSumFrequency m p * f p) =
        fun p ↦ S.bandSumRoot m p * f p + 2 * ρ p := by
      funext p
      have h₁ := (hS.root_pos m p).ne'
      have h₂ := (hH p.1).ne'
      simp only [bandSumFrequency, ρ]
      field_simp
    change Pair f (-(graphJoinPhysicalApplyRow (S.bandSumRootAmp m false)
        (S.bandMode m true) + graphJoinPhysicalApplyRow (S.bandSumRootAmp m false)
          (S.bandMode m false)) - (2 : ℂ) •
            graphJoinPhysicalApplyRow (S.bandSumRapidAmp m) (S.bandSumState m 0)) v -
      -Pair (fun p ↦ S.bandSumFrequency m p * f p) (S.bandSumState m 0) v = _
    have hX := hS.state_free 0
    have hexp {x y z : FT → ℂ} (hx : VanishCloseBandSumSlab T x) (hy : VanishCloseBandSumSlab T y)
        (hz : VanishCloseBandSumSlab T z) : Pair f (-(x + y) - (2 : ℂ) • z) v =
          -(Pair f x v + Pair f y v) - 2 * Pair f z v := by
      have he : -(x + y) - (2 : ℂ) • z = (-1 : ℂ) • (x + y) + (-2 : ℂ) • z := by
        rw [neg_one_smul, neg_smul, sub_eq_add_neg]
      rw [he, vanishCloseBandSumPairing_add_left hf hfc h₁
          ((hx.add hy).const_smul _) (hz.const_smul _) hV, vanishCloseBandSumPairing_smul_left,
        vanishCloseBandSumPairing_smul_left,
        vanishCloseBandSumPairing_add_left hf hfc h₁ hx hy hV]
      ring
    rw [hexp (hG _) (hG _) hP, hμ, vanishCloseBandSumPairing_symbol_add hroot hrootc
      (contDiff_const.mul hρ) hρc.mul_left (hX.1 m) hvm (hX.2.1 m) hv,
      vanishCloseBandSumPairing_symbol_const_mul]
    have hsum : Pair (fun p ↦ S.bandSumRoot m p * f p) (S.bandSumState m 0) v =
        Pair (fun p ↦ S.bandSumRoot m p * f p) (S.bandMode m true) v +
          Pair (fun p ↦ S.bandSumRoot m p * f p) (S.bandMode m false) v :=
      vanishCloseBandSumPairing_add_left hroot hrootc h₂ (hZ _) (hZ _) hV
    rw [hsum, Complex.ofReal_ofNat]
    unfold highRootError highRapidError
    ring

end Errors

/-- The difference of the pairing with the drift and the pairing with its symbol. -/
@[expose] def _root_.NLW.GraphJoinFailureSequence.highDriftDefect
    (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g) (m : ℕ) (f : PT → ℝ)
    (i : Fin 2) (v : FT → ℂ) : ℂ :=
  Pair f (S.bandSumDrift m i) v -
    Pair (fun p ↦ vanishCloseDriftSymbol (S.drift (S.σ m)) p * f p) (S.bandSumState m i) v

/-- Section 8.8, Lemma 8.13: the integrated derivative of the pairing of a compact real symbol with
two components of the state, with the leading products separated from the errors. -/
theorem state_balance_eq {m : ℕ} {b₁ : ℝ → Fin 3 → Fin 3 → 𝓢(Space, ℂ)}
    (hd : ∀ i t x, DifferentiableAt ℝ (fun r ↦ S.bandSumState m i (r, x)) t)
    (hD : ∀ i t, ∀ᵐ x ∂(volume : Measure Space),
      HasDerivAt (fun r ↦ S.bandSumState m i (r, x)) (S.bandSumRate m b₁ i (t, x)) t)
    (hΛ : ∀ i, Measurable (S.bandSumForcing m b₁ i) ∧ MemLp (S.bandSumForcing m b₁ i) 2 MFT)
    {f : PT → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (i j : Fin 2) :
    let U := S.bandSumState m
    Pair (vanishCloseBandSumTime f) (U i) (U j) + S.bandSumLeading m f i (U j) +
        conj (S.bandSumLeading m f j (U i)) =
      -((Pair f (S.bandSumPrincipal m i) (U j) - S.bandSumLeading m f i (U j)) +
        conj (Pair f (S.bandSumPrincipal m j) (U i) - S.bandSumLeading m f j (U i)) +
        Complex.I * (conj (S.highDriftDefect m f j (U i)) - S.highDriftDefect m f i (U j)) +
        (Pair f (S.bandSumForcing m b₁ i) (U j) + conj (Pair f (S.bandSumForcing m b₁ j) (U i)))) := by
  intro U
  obtain ⟨T, -, hT⟩ := exists_vanishCloseBandSum_time hfc
  have hT' (t : ℝ) (ht : t ≥ T) (y ξ : Space) : f (t, y, ξ) = 0 :=
    hT t (le_trans ht (le_abs_self t)) y ξ
  have hU (i : Fin 2) := hS.state_free i
  have hUT (i : Fin 2) : VanishCloseBandSumSlab T (S.bandSumState m i) :=
    .of_memLp ((hU i).1 m) ((hU i).2.1 m)
  have key := hS.state_identity hd hD hΛ hf hfc i j
  have h₁ := vanishCloseBandSumPairing_conj_slab hf hfc hT' (hS.slab_rates m T j).1 (hUT i)
  have h₂ := vanishCloseBandSumPairing_conj_slab hf hfc hT' (hS.slab_rates m T j).2 (hUT i)
  have h₃ := conj_vanishCloseBandSumPairing ((hS.contDiff_driftSymbol m).mul hf) hfc.mul_left
    ((hU j).1 m) ((hU i).1 m) ((hU j).2.1 m) ((hU i).2.1 m)
  have h₄ := vanishCloseBandSumPairing_conj_slab hf hfc hT' (.of_memLp (hΛ j).1 (hΛ j).2) (hUT i)
  simp only [highDriftDefect, map_sub, U, h₁, h₂, h₃, h₄]
  dsimp only at key
  linear_combination key

section Bounds

variable {f : ℕ → PT → ℝ} (hf : VanishCloseBandSumSymbol K 0 f)
  {b₀ : ℝ} (hb₀ : 0 < b₀) (hfH : ∀ m t y ξ, S.bandScale m t * J ξ < b₀ → f m (t, y, ξ) = 0)

include hf hb₀ hfH

/-- For symbols of order zero which vanish at small scaled frequencies the errors of the products are
bounded. -/
theorem exists_product_errors : ∃ C ≥ (0 : ℝ), ∀ m (v : FT → ℂ), Measurable v → MemLp v 2 MFT →
    (∀ plus, ‖S.highRootError m (f m) plus v‖ ≤ C * lpNorm v 2 MFT ∧
      ‖S.highDriftError m (f m) plus v‖ ≤ C * lpNorm v 2 MFT) ∧
    ‖S.highRapidError m (f m) v‖ ≤ C * lpNorm v 2 MFT := by
  obtain ⟨A, hA₀, hW⟩ := hS.exists_generator_bounds
  choose h₁ h₂ h₃ _ _ using hW
  choose W₁ w₁ using h₁
  choose W₂ w₂ using h₂
  choose W₃ w₃ using h₃
  obtain ⟨C, hC, hj⟩ := hf.jets
  have hK₀ := (hS.energy _ (S.mem 0).1).nonneg
  have hH (m : ℕ) (t : ℝ) : 0 < S.bandScale m t := mul_pos (S.k_pos _) (Real.exp_pos _)
  have hHs (m : ℕ) : ContDiff ℝ ∞ (S.bandScale m) :=
    contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  let c (m : ℕ) (t : ℝ) : ℝ := S.rapidPotential (S.σ m) t / (2 * S.bandScale m t ^ 2)
  have hcs (m : ℕ) : ContDiff ℝ ∞ (c m) := (hS.rapid_smooth m).div
    (contDiff_const.mul ((hHs m).pow 2)) fun t ↦ (mul_pos two_pos (pow_pos (hH m t) 2)).ne'
  have hf' : VanishCloseBandSumSymbol K (0 + 2) (fun m p ↦ c m p.1 * f m p) := by
    refine ⟨fun m ↦ ((hcs m).comp contDiff_fst).mul (hf.smooth m), fun m ↦ (hf.compact m).mul_left,
      fun m t y ξ hy ↦ ?_, _, by positivity, fun m t r hr y ξ ↦ rapid_test_jets (P := K₀) hb₀ (hH m)
        hK₀ (hS.abs_rapid_factor_le m) hC (hfH m) (hf.smooth m) (hj m) t r hr y ξ⟩
    change c m t * f m (t, y, ξ) = 0
    rw [hf.exterior m t y ξ hy, mul_zero]
  have hz : (0 : ℝ) ∈ Icc (-2 : ℝ) 3 := by norm_num
  have h1 : (1 : ℝ) ∈ Icc (-2 : ℝ) 1 := by norm_num
  obtain ⟨B₁, hB₁, e₁⟩ := exists_bandSumPairing_product_bound (F := fun m ↦ S.bandSumRootAmp m false)
    hS.isCompact hS.contDiff_root hz h1 (by norm_num) W₂ hA₀ w₂
    (fun m ↦ (hS.measurable_generators m).1 false) (fun m t y ξ ↦ (hS.generator_symbols m t y ξ).1) hf
  obtain ⟨B₂, hB₂, e₂⟩ := exists_bandSumPairing_product_bound (F := fun m ↦ S.bandSumDriftAmp m)
    hS.isCompact hS.contDiff_driftSymbol hz h1 (by norm_num) W₁ hA₀ w₁
    (fun m ↦ (hS.measurable_generators m).2.1) (fun m t y ξ ↦ (hS.generator_symbols m t y ξ).2.2) hf
  obtain ⟨B₃, hB₃, e₃⟩ := exists_bandSumPairing_product_bound (F := fun m ↦ S.bandSumRootAmp m true)
    (R := fun m p ↦ (S.bandSumRoot m p)⁻¹) hS.isCompact
    (fun m ↦ (hS.contDiff_root m).inv fun p ↦ (hS.root_pos m p).ne') (by norm_num)
    (by norm_num : (-1 : ℝ) ∈ Icc (-2 : ℝ) 1) (by norm_num) W₃ hA₀ w₃
    (fun m ↦ (hS.measurable_generators m).1 true) (fun m t y ξ ↦ (hS.generator_symbols m t y ξ).2.1) hf'
  obtain ⟨N₁, hN₁⟩ := (hS.mode_free true).2.2.1
  obtain ⟨N₂, hN₂⟩ := (hS.mode_free false).2.2.1
  obtain ⟨N₃, hN₃⟩ := (hS.state_free 0).2.2.1
  let N := max N₁ (max N₂ N₃)
  have hN : 0 ≤ N := (lpNorm_nonneg.trans (hN₁ 0)).trans (le_max_left _ _)
  have hZN (m : ℕ) (plus : Bool) : lpNorm (S.bandMode m plus) 2 MFT ≤ N := by
    cases plus
    · exact (hN₂ m).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hN₁ m).trans (le_max_left _ _)
  have hXN (m : ℕ) : lpNorm (S.bandSumState m 0) 2 MFT ≤ N :=
    (hN₃ m).trans ((le_max_right _ _).trans (le_max_right _ _))
  let B := B₁ + B₂ + B₃
  have hle {b x y : ℝ} (hb : 0 ≤ b) (hbB : b ≤ B) (hx : x ≤ N) (hx₀ : 0 ≤ x) (hy : 0 ≤ y) :
      b * x * y ≤ B * N * y :=
    mul_le_mul_of_nonneg_right (mul_le_mul hbB hx hx₀ (hb.trans hbB)) hy
  refine ⟨B * N, by positivity, fun m v hvm hv ↦ ⟨fun plus ↦ ⟨?_, ?_⟩, ?_⟩⟩
  · exact (e₁ m m _ v ((hS.mode_free plus).1 m) hvm ((hS.mode_free plus).2.1 m) hv).trans
      (hle hB₁ (by dsimp only [B]; linarith only [hB₂, hB₃]) (hZN m plus) lpNorm_nonneg lpNorm_nonneg)
  · exact (e₂ m m _ v ((hS.mode_free plus).1 m) hvm ((hS.mode_free plus).2.1 m) hv).trans
      (hle hB₂ (by dsimp only [B]; linarith only [hB₁, hB₃]) (hZN m plus) lpNorm_nonneg lpNorm_nonneg)
  · have h := e₃ m m _ v ((hS.state_free 0).1 m) hvm ((hS.state_free 0).2.1 m) hv
    have he₁ := vanishCloseBandSumPairing_time_factor (f m) (c m) (S.bandSumRootAmp m true)
      (S.bandSumState m 0) v
    have he₂ : (fun p ↦ (S.bandSumRoot m p)⁻¹ * (c m p.1 * f m p)) = fun p ↦
        S.rapidPotential (S.σ m) p.1 / (2 * S.bandScale m p.1 ^ 2) *
          ((S.bandSumRoot m p)⁻¹ * f m p) := by
      funext p
      exact mul_left_comm _ _ _
    rw [he₂, ← he₁] at h
    exact h.trans
      (hle hB₃ (by dsimp only [B]; linarith only [hB₁, hB₂]) (hXN m) lpNorm_nonneg lpNorm_nonneg)

/-- Section 8.8, Lemma 8.13: for symbols of order zero which vanish at small scaled frequencies the
balances of the state hold up to a bounded error, for large `m`. -/
theorem exists_state_balance_bound : ∃ C ≥ (0 : ℝ), ∀ᶠ m in atTop, ∀ i j,
    ‖Pair (vanishCloseBandSumTime (f m)) (S.bandSumState m i) (S.bandSumState m j) +
        S.bandSumLeading m (f m) i (S.bandSumState m j) +
          conj (S.bandSumLeading m (f m) j (S.bandSumState m i))‖ ≤ C := by
  choose b₁ hb₁ hd hD using fun m ↦ hS.exists_state_rate m
  obtain ⟨C₁, hC₁⟩ := hS.exists_forcing_bound b₁ hb₁
  obtain ⟨C₂, hC₂, he⟩ := hS.exists_product_errors hf hb₀ hfH
  obtain ⟨C₃, hC₃, hb⟩ := exists_bandSumPairing_bound hS.isCompact hf le_rfl
  obtain ⟨N₁, hN₁⟩ := (hS.state_free 0).2.2.1
  obtain ⟨N₂, hN₂⟩ := (hS.state_free 1).2.2.1
  let N := max N₁ N₂
  have hN : 0 ≤ N := (lpNorm_nonneg.trans (hN₁ 0)).trans (le_max_left _ _)
  have hUN (m : ℕ) (i : Fin 2) : lpNorm (S.bandSumState m i) 2 MFT ≤ N := by
    fin_cases i
    · exact (hN₁ m).trans (le_max_left _ _)
    · exact (hN₂ m).trans (le_max_right _ _)
  let E := C₂ * N
  let G := C₃ * max C₁ 0 * N
  have hE : 0 ≤ E := by positivity
  have hG : 0 ≤ G := by positivity
  refine ⟨4 * E + 4 * E + (2 * E + 2 * E) + (G + G), by positivity, ?_⟩
  filter_upwards [hC₁] with m hm i j
  have hUm (i : Fin 2) := (hS.state_free i).1 m
  have hU₂ (i : Fin 2) := (hS.state_free i).2.1 m
  have hEb (j : Fin 2) : C₂ * lpNorm (S.bandSumState m j) 2 MFT ≤ E :=
    mul_le_mul_of_nonneg_left (hUN m j) hC₂
  have hp (i j : Fin 2) : ‖Pair (f m) (S.bandSumPrincipal m i) (S.bandSumState m j) -
      S.bandSumLeading m (f m) i (S.bandSumState m j)‖ ≤ 4 * E := by
    obtain ⟨h₁, h₂⟩ := hS.principal_error (hf.smooth m) (hf.compact m) (hUm j) (hU₂ j)
    obtain ⟨e, er⟩ := he m _ (hUm j) (hU₂ j)
    have a₁ := ((e true).1).trans (hEb j)
    have a₂ := ((e false).1).trans (hEb j)
    have a₃ := er.trans (hEb j)
    fin_cases i
    · refine (congrArg norm h₁).le.trans ?_
      rw [norm_mul, Complex.norm_I, one_mul]
      linarith only [norm_sub_le (S.highRootError m (f m) true (S.bandSumState m j))
        (S.highRootError m (f m) false (S.bandSumState m j)), a₁, a₂, hE]
    · refine (congrArg norm h₂).le.trans ?_
      rw [norm_neg]
      refine (norm_add₃_le ..).trans ?_
      rw [norm_mul, Complex.norm_ofNat]
      linarith only [a₁, a₂, a₃]
  have hr (i j : Fin 2) : ‖S.highDriftDefect m (f m) i (S.bandSumState m j)‖ ≤ 2 * E := by
    obtain ⟨h₁, h₂⟩ := hS.drift_error (hf.smooth m) (hf.compact m) (hUm j) (hU₂ j)
    obtain ⟨e, -⟩ := he m _ (hUm j) (hU₂ j)
    have a₁ := ((e true).2).trans (hEb j)
    have a₂ := ((e false).2).trans (hEb j)
    fin_cases i
    · refine (congrArg norm h₁).le.trans ((norm_add_le _ _).trans ?_)
      linarith only [a₁, a₂]
    · refine (congrArg norm h₂).le.trans ?_
      rw [norm_mul, Complex.norm_I, one_mul]
      refine (norm_sub_le _ _).trans ?_
      linarith only [a₁, a₂]
  have hl (i j : Fin 2) : ‖Pair (f m) (S.bandSumForcing m (b₁ m) i) (S.bandSumState m j)‖ ≤ G := by
    refine (hb m _ _ (hm i).1 (hUm j) (hm i).2.1 (hU₂ j)).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left ((hm i).2.2.trans (le_max_left _ _)) hC₃) (hUN m j)
      lpNorm_nonneg (by positivity)
  rw [hS.state_balance_eq (hd m) (hD m) (fun i ↦ ⟨(hm i).1, (hm i).2.1⟩) (hf.smooth m) (hf.compact m) i j,
    norm_neg]
  refine (norm_add₄_le ..).trans ?_
  have hc (z : ℂ) : ‖conj z‖ = ‖z‖ := Complex.norm_conj z
  refine add_le_add (add_le_add (add_le_add (hp i j) ((hc _).trans_le (hp j i))) ?_) ?_
  · rw [norm_mul, Complex.norm_I, one_mul]
    exact (norm_sub_le _ _).trans (add_le_add ((hc _).trans_le (hr j i)) (hr i j))
  · exact (norm_add_le _ _).trans (add_le_add (hl i j) ((hc _).trans_le (hl j i)))

end Bounds

end VanishCloseBandSumCoefficients
end GraphJoinFailureSequence
end NLW
