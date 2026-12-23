module

public import NLW.Acoustic.VanishCloseBandSumBalance

import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.VanishCloseBandSumBalance
import all NLW.Acoustic.VanishCloseBandSumRates
import all NLW.Acoustic.VanishCloseTransportBand
import all NLW.Acoustic.VanishCloseTransportBounded
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The three balances of the components of the state

Section 8.9, proof of Lemma 8.14: for a symbol `f` of negative order, which contains the factor `H`,
the integrated derivative of the pairings of the displacement `Z₀` and the velocity `Z₁` (the
components of `𝐰` in (8.18); `H` and `λ` stand for `h` and `λ_b`) gives, with vanishing errors, for
orders in `[-2, 0)` and symbols which vanish at small scaled frequencies,

* `⟨∂ₜf Z₀, Z₀⟩ + ⟨λ f Z₁, Z₀⟩ + ⟨λ f Z₀, Z₁⟩ → 0`,
* `⟨∂ₜf Z₀, Z₁⟩ + ⟨λ f Z₁, Z₁⟩ - ⟨μ f Z₀, Z₀⟩ → 0`,
* `⟨∂ₜf Z₁, Z₁⟩ - ⟨μ f Z₀, Z₁⟩ - ⟨μ f Z₁, Z₀⟩ → 0`,

where `λ` is the metric root and `μ = λ + 𝒱 / (H² λ)`. The drift drops out because it acts on both
sides of the pairing, and the forcing gains a power of the scale.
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

/-- Pairings are additive in the symbol. -/
theorem vanishCloseBandSumPairing_symbol_add {f₁ f₂ : PT → ℝ} (h₁ : ContDiff ℝ ∞ f₁)
    (hc₁ : HasCompactSupport f₁) (h₂ : ContDiff ℝ ∞ f₂) (hc₂ : HasCompactSupport f₂) {u v : FT → ℂ}
    (hum : Measurable u) (hvm : Measurable v) (hu : MemLp u 2 MFT) (hv : MemLp v 2 MFT) :
    Pair (fun p ↦ f₁ p + f₂ p) u v = Pair f₁ u v + Pair f₂ u v := by
  have ha : vanishCloseBandSumAmp (fun p ↦ f₁ p + f₂ p) =
      vanishCloseBandSumAmp f₁ + vanishCloseBandSumAmp f₂ := by
    have h := GraphJoinFailureSequence.symbolAmplitude_add (f₁ := fun p ↦ (f₁ p : ℂ))
      (f₂ := fun p ↦ (f₂ p : ℂ)) (Complex.ofRealCLM.contDiff.comp h₁)
      (hc₁.comp_left Complex.ofReal_zero) (Complex.ofRealCLM.contDiff.comp h₂)
      (hc₂.comp_left Complex.ofReal_zero)
    refine Eq.trans ?_ h
    unfold vanishCloseBandSumAmp GraphJoinFailureSequence.symbolAmplitude
    simp only [Pi.add_apply, Complex.ofReal_add]
  unfold vanishCloseBandSumPairing graphJoinMidpointPairing
  rw [ha, ← integral_add (integrable_vanishCloseBandSum h₁ hc₁ hum hvm hu hv)
    (integrable_vanishCloseBandSum h₂ hc₂ hum hvm hu hv)]
  refine integral_congr_ae (.of_forall fun p ↦ ?_)
  simp only [highPhysicalMidpointKernel, Pi.add_apply]
  ring

/-- Pairings are homogeneous in the symbol. -/
theorem vanishCloseBandSumPairing_symbol_const_mul (c : ℝ) (f : PT → ℝ) (u v : FT → ℂ) :
    Pair (fun p ↦ c * f p) u v = (c : ℂ) * Pair f u v :=
  midpoint_pairing_symbol_const_mul c f u v

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  {S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g}

namespace VanishCloseBandSumCoefficients

variable {K : Set Space} {D κ K₀ : ℝ} (hS : S.VanishCloseBandSumCoefficients K D κ K₀)
  {f : ℕ → PT → ℝ} {s : ℝ} (hf : VanishCloseBandSumSymbol K s f) (hs : s ∈ Ico (-2 : ℝ) 0)

include hS hf

/-- The drift part of the pairing of the rate. -/
private theorem tendsto_drift_part (hs : s ∈ Ico (-2 : ℝ) 0) {v : ℕ → FT → ℂ}
    (hvm : ∀ m, Measurable (v m)) (hv : ∀ m, MemLp (v m) 2 MFT)
    (hvb : ∃ B : ℝ, ∀ m, lpNorm (v m) 2 MFT ≤ B) (i : Fin 2) :
    Tendsto (fun m ↦ Pair (f m) (S.bandSumDrift m i) (v m) -
      Pair (fun p ↦ vanishCloseDriftSymbol (S.drift (S.σ m)) p * f m p) (S.bandSumState m i)
        (v m)) atTop (𝓝 0) := by
  have h (plus : Bool) := (hS.tendsto_mode_products hf hs hvm hv hvb plus).2
  have hproj (i : Fin 3) := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).contDiff (n := (∞ : ℕ∞ω))
  have hd (m : ℕ) : ContDiff ℝ ∞ (vanishCloseDriftSymbol (S.drift (S.σ m))) :=
    ContDiff.sum fun i _ ↦ ((hproj i).comp ((hS.drift_smooth m).comp (contDiff_fst.prodMk
      (contDiff_fst.comp contDiff_snd)))).mul ((hproj i).comp (contDiff_snd.comp contDiff_snd))
  have hZ (m : ℕ) (plus : Bool) {T : ℝ} : VanishCloseBandSumSlab T (S.bandMode m plus) :=
    .of_memLp ((hS.mode_free plus).1 m) ((hS.mode_free plus).2.1 m)
  have hsplit (m : ℕ) : ∃ T : ℝ, (∀ t ≥ T, ∀ y ξ, f m (t, y, ξ) = 0) ∧
      ∀ t ≥ T, ∀ y ξ, vanishCloseDriftSymbol (S.drift (S.σ m)) (t, y, ξ) * f m (t, y, ξ) = 0 := by
    obtain ⟨T, -, hT⟩ := exists_vanishCloseBandSum_time (hf.compact m)
    have h₁ (t : ℝ) (ht : t ≥ T) (y ξ : Space) : f m (t, y, ξ) = 0 :=
      hT t (le_trans ht (le_abs_self t)) y ξ
    exact ⟨T, h₁, fun t ht y ξ ↦ by rw [h₁ t ht y ξ, mul_zero]⟩
  fin_cases i
  · have hlim := (h true).add (h false)
    rw [add_zero] at hlim
    refine hlim.congr fun m ↦ ?_
    obtain ⟨T, h₁, h₂⟩ := hsplit m
    have hE := (hS.slab_rows m T).2.1
    have hV : VanishCloseBandSumSlab T (v m) := .of_memLp (hvm m) (hv m)
    change _ = Pair (f m) (graphJoinPhysicalApplyRow (S.bandSumDriftAmp m) (S.bandMode m true) +
      graphJoinPhysicalApplyRow (S.bandSumDriftAmp m) (S.bandMode m false)) (v m) -
        Pair (fun p ↦ vanishCloseDriftSymbol (S.drift (S.σ m)) p * f m p)
          (S.bandMode m true + S.bandMode m false) (v m)
    rw [vanishCloseBandSumPairing_add_left (hf.smooth m) (hf.compact m) h₁ (hE _) (hE _) hV,
      vanishCloseBandSumPairing_add_left ((hd m).mul (hf.smooth m)) (hf.compact m).mul_left h₂
        (hZ m _) (hZ m _) hV]
    ring
  · have hlim := ((h true).sub (h false)).const_mul Complex.I
    rw [sub_zero, mul_zero] at hlim
    refine hlim.congr fun m ↦ ?_
    obtain ⟨T, h₁, h₂⟩ := hsplit m
    have hE := (hS.slab_rows m T).2.1
    have hV : VanishCloseBandSumSlab T (v m) := .of_memLp (hvm m) (hv m)
    have hsub {f : PT → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
        (hfT : ∀ t ≥ T, ∀ y ξ, f (t, y, ξ) = 0) {u w : FT → ℂ} (hu : VanishCloseBandSumSlab T u)
        (hw : VanishCloseBandSumSlab T w) : Pair f (Complex.I • (u - w)) (v m) =
          Complex.I * (Pair f u (v m) - Pair f w (v m)) := by
      rw [vanishCloseBandSumPairing_smul_left, sub_eq_add_neg, ← neg_one_smul ℂ w,
        vanishCloseBandSumPairing_add_left hf hfc hfT hu (hw.const_smul _) hV,
        vanishCloseBandSumPairing_smul_left]
      ring
    change _ = Pair (f m) (Complex.I •
      (graphJoinPhysicalApplyRow (S.bandSumDriftAmp m) (S.bandMode m true) -
        graphJoinPhysicalApplyRow (S.bandSumDriftAmp m) (S.bandMode m false))) (v m) -
        Pair (fun p ↦ vanishCloseDriftSymbol (S.drift (S.σ m)) p * f m p)
          (Complex.I • (S.bandMode m true - S.bandMode m false)) (v m)
    rw [hsub (hf.smooth m) (hf.compact m) h₁ (hE _) (hE _),
      hsub ((hd m).mul (hf.smooth m)) (hf.compact m).mul_left h₂ (hZ m _) (hZ m _)]
    ring

/-- The principal part of the pairing of the rate. -/
private theorem tendsto_principal_part (hs : s ∈ Ico (-2 : ℝ) 0) {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hfH : ∀ m t y ξ, S.bandScale m t * J ξ < b₀ → f m (t, y, ξ) = 0) {v : ℕ → FT → ℂ}
    (hvm : ∀ m, Measurable (v m)) (hv : ∀ m, MemLp (v m) 2 MFT)
    (hvb : ∃ B : ℝ, ∀ m, lpNorm (v m) 2 MFT ≤ B) (i : Fin 2) :
    Tendsto (fun m ↦ Pair (f m) (S.bandSumPrincipal m i) (v m) -
      S.bandSumLeading m (f m) i (v m)) atTop (𝓝 0) := by
  have h (plus : Bool) := (hS.tendsto_mode_products hf hs hvm hv hvb plus).1
  have hr := hS.tendsto_rapid_product hf hs hb₀ hfH hvm hv hvb
  have hZ (m : ℕ) (plus : Bool) {T : ℝ} : VanishCloseBandSumSlab T (S.bandMode m plus) :=
    .of_memLp ((hS.mode_free plus).1 m) ((hS.mode_free plus).2.1 m)
  have hsplit (m : ℕ) : ∃ T : ℝ, (∀ t ≥ T, ∀ y ξ, f m (t, y, ξ) = 0) ∧
      ∀ t ≥ T, ∀ y ξ, S.bandSumRoot m (t, y, ξ) * f m (t, y, ξ) = 0 := by
    obtain ⟨T, -, hT⟩ := exists_vanishCloseBandSum_time (hf.compact m)
    have h₁ (t : ℝ) (ht : t ≥ T) (y ξ : Space) : f m (t, y, ξ) = 0 :=
      hT t (le_trans ht (le_abs_self t)) y ξ
    exact ⟨T, h₁, fun t ht y ξ ↦ by rw [h₁ t ht y ξ, mul_zero]⟩
  fin_cases i
  · have hlim := ((h true).sub (h false)).const_mul Complex.I
    rw [sub_zero, mul_zero] at hlim
    refine hlim.congr fun m ↦ ?_
    obtain ⟨T, h₁, h₂⟩ := hsplit m
    have hG := (hS.slab_rows m T).1
    have hV : VanishCloseBandSumSlab T (v m) := .of_memLp (hvm m) (hv m)
    have hsub {f : PT → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
        (hfT : ∀ t ≥ T, ∀ y ξ, f (t, y, ξ) = 0) {u w : FT → ℂ} (hu : VanishCloseBandSumSlab T u)
        (hw : VanishCloseBandSumSlab T w) : Pair f (Complex.I • (u - w)) (v m) =
          Complex.I * (Pair f u (v m) - Pair f w (v m)) := by
      rw [vanishCloseBandSumPairing_smul_left, sub_eq_add_neg, ← neg_one_smul ℂ w,
        vanishCloseBandSumPairing_add_left hf hfc hfT hu (hw.const_smul _) hV,
        vanishCloseBandSumPairing_smul_left]
      ring
    change _ = Pair (f m) (Complex.I •
      (graphJoinPhysicalApplyRow (S.bandSumRootAmp m false) (S.bandMode m true) -
        graphJoinPhysicalApplyRow (S.bandSumRootAmp m false) (S.bandMode m false))) (v m) -
        Pair (fun p ↦ S.bandSumRoot m p * f m p)
          (Complex.I • (S.bandMode m true - S.bandMode m false)) (v m)
    rw [hsub (hf.smooth m) (hf.compact m) h₁ (hG _) (hG _),
      hsub ((hS.contDiff_root m).mul (hf.smooth m)) (hf.compact m).mul_left h₂ (hZ m _) (hZ m _)]
    ring
  · have hlim := (((h true).add (h false)).add (hr.const_mul 2)).neg
    rw [add_zero, mul_zero, add_zero, neg_zero] at hlim
    refine hlim.congr fun m ↦ ?_
    obtain ⟨T, h₁, h₂⟩ := hsplit m
    obtain ⟨hG, -, hP⟩ := hS.slab_rows m T
    have hV : VanishCloseBandSumSlab T (v m) := .of_memLp (hvm m) (hv m)
    have hH (t : ℝ) : 0 < S.bandScale m t := mul_pos (S.k_pos _) (Real.exp_pos _)
    have hHs : ContDiff ℝ ∞ (S.bandScale m) :=
      contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
    let ρ (p : PT) : ℝ := S.rapidPotential (S.σ m) p.1 / (2 * S.bandScale m p.1 ^ 2) *
      ((S.bandSumRoot m p)⁻¹ * f m p)
    have hρ : ContDiff ℝ ∞ ρ := (((hS.rapid_smooth m).comp contDiff_fst).div
      (contDiff_const.mul ((hHs.comp contDiff_fst).pow 2))
        fun p ↦ (mul_pos two_pos (pow_pos (hH p.1) 2)).ne').mul
      (((hS.contDiff_root m).inv fun p ↦ (hS.root_pos m p).ne').mul (hf.smooth m))
    have hρc : HasCompactSupport ρ := (hf.compact m).mul_left.mul_left
    have hμ : (fun p ↦ S.bandSumFrequency m p * f m p) =
        fun p ↦ S.bandSumRoot m p * f m p + 2 * ρ p := by
      funext p
      have h₁ := (hS.root_pos m p).ne'
      have h₂ := (hH p.1).ne'
      simp only [bandSumFrequency, ρ]
      field_simp
    change _ = Pair (f m) (-(graphJoinPhysicalApplyRow (S.bandSumRootAmp m false)
        (S.bandMode m true) + graphJoinPhysicalApplyRow (S.bandSumRootAmp m false)
          (S.bandMode m false)) - (2 : ℂ) •
            graphJoinPhysicalApplyRow (S.bandSumRapidAmp m) (S.bandSumState m 0)) (v m) -
      -Pair (fun p ↦ S.bandSumFrequency m p * f m p) (S.bandSumState m 0) (v m)
    have hX := hS.state_free 0
    have hrootc : HasCompactSupport (fun p ↦ S.bandSumRoot m p * f m p) := (hf.compact m).mul_left
    have hroot := (hS.contDiff_root m).mul (hf.smooth m)
    have hexp {x y z : FT → ℂ} (hx : VanishCloseBandSumSlab T x) (hy : VanishCloseBandSumSlab T y)
        (hz : VanishCloseBandSumSlab T z) : Pair (f m) (-(x + y) - (2 : ℂ) • z) (v m) =
          -(Pair (f m) x (v m) + Pair (f m) y (v m)) - 2 * Pair (f m) z (v m) := by
      have he : -(x + y) - (2 : ℂ) • z = (-1 : ℂ) • (x + y) + (-2 : ℂ) • z := by
        rw [neg_one_smul, neg_smul, sub_eq_add_neg]
      rw [he, vanishCloseBandSumPairing_add_left (hf.smooth m) (hf.compact m) h₁
          ((hx.add hy).const_smul _) (hz.const_smul _) hV, vanishCloseBandSumPairing_smul_left,
        vanishCloseBandSumPairing_smul_left,
        vanishCloseBandSumPairing_add_left (hf.smooth m) (hf.compact m) h₁ hx hy hV]
      ring
    rw [hexp (hG _) (hG _) hP, hμ, vanishCloseBandSumPairing_symbol_add hroot hrootc
      (contDiff_const.mul hρ) hρc.mul_left (hX.1 m) (hvm m) (hX.2.1 m) (hv m),
      vanishCloseBandSumPairing_symbol_const_mul]
    have hsum : Pair (fun p ↦ S.bandSumRoot m p * f m p) (S.bandSumState m 0) (v m) =
        Pair (fun p ↦ S.bandSumRoot m p * f m p) (S.bandMode m true) (v m) +
          Pair (fun p ↦ S.bandSumRoot m p * f m p) (S.bandMode m false) (v m) :=
      vanishCloseBandSumPairing_add_left hroot hrootc h₂ (hZ m _) (hZ m _) hV
    rw [hsum, Complex.ofReal_ofNat]
    ring

/-- Section 8.9, proof of Lemma 8.14: the balance of two components of the state against symbols of
negative order which vanish at small scaled frequencies. The sum of the time derivative of the
symbol and the products with the generator tends to zero. -/
theorem tendsto_state_balance (hs : s ∈ Ico (-2 : ℝ) 0) {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hfH : ∀ m t y ξ, S.bandScale m t * J ξ < b₀ → f m (t, y, ξ) = 0) (i j : Fin 2) :
    Tendsto (fun m ↦
      Pair (vanishCloseBandSumTime (f m)) (S.bandSumState m i) (S.bandSumState m j) +
        S.bandSumLeading m (f m) i (S.bandSumState m j) +
          conj (S.bandSumLeading m (f m) j (S.bandSumState m i))) atTop (𝓝 0) := by
  classical
  choose b₁ hb₁ hd hD using fun m ↦ hS.exists_state_rate m
  obtain ⟨C, hC⟩ := hS.exists_forcing_bound b₁ hb₁
  let Good (m : ℕ) : Prop := ∀ i, Measurable (S.bandSumForcing m (b₁ m) i) ∧
    MemLp (S.bandSumForcing m (b₁ m) i) 2 MFT ∧ lpNorm (S.bandSumForcing m (b₁ m) i) 2 MFT ≤ C
  let Λ (i : Fin 2) (m : ℕ) : FT → ℂ := if Good m then S.bandSumForcing m (b₁ m) i else 0
  have hΛ (i : Fin 2) (m : ℕ) : Measurable (Λ i m) ∧ MemLp (Λ i m) 2 MFT ∧
      lpNorm (Λ i m) 2 MFT ≤ max C 0 := by
    by_cases h : Good m
    · simp only [Λ, h, ite_true]
      exact ⟨(h i).1, (h i).2.1, (h i).2.2.trans (le_max_left _ _)⟩
    · simp only [Λ, h, ite_false, lpNorm_zero]
      exact ⟨measurable_const, MemLp.zero, le_max_right _ _⟩
  have hU (i : Fin 2) := hS.state_free i
  have hforce (i j : Fin 2) := tendsto_bandSumPairing_of_neg hS.isCompact hf hs.2 (hU j).1 (hU j).2
    (fun m ↦ (hΛ i m).1) (fun m ↦ (hΛ i m).2.1) ⟨_, fun m ↦ (hΛ i m).2.2⟩
  have he (i j : Fin 2) := hS.tendsto_principal_part hf hs hb₀ hfH (hU j).1 (hU j).2.1 (hU j).2.2.1 i
  have hr (i j : Fin 2) := hS.tendsto_drift_part hf hs (hU j).1 (hU j).2.1 (hU j).2.2.1 i
  have hconj {z : ℕ → ℂ} (h : Tendsto z atTop (𝓝 0)) : Tendsto (fun m ↦ conj (z m)) atTop (𝓝 0) := by
    have h' := (Complex.continuous_conj.tendsto (0 : ℂ)).comp h
    rwa [map_zero] at h'
  have hlim := ((((he i j).add (hconj (he j i))).add
    (((hconj (hr j i)).sub (hr i j)).const_mul Complex.I)).add
      ((hforce i j).2.add (hforce j i).1)).neg
  simp only [add_zero, sub_zero, mul_zero, neg_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hC] with m hm
  have hG : Good m := hm
  have hproj (i : Fin 3) := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).contDiff (n := (∞ : ℕ∞ω))
  have hdr : ContDiff ℝ ∞ (vanishCloseDriftSymbol (S.drift (S.σ m))) :=
    ContDiff.sum fun i _ ↦ ((hproj i).comp ((hS.drift_smooth m).comp (contDiff_fst.prodMk
      (contDiff_fst.comp contDiff_snd)))).mul ((hproj i).comp (contDiff_snd.comp contDiff_snd))
  obtain ⟨T, -, hT⟩ := exists_vanishCloseBandSum_time (hf.compact m)
  have hT' (t : ℝ) (ht : t ≥ T) (y ξ : Space) : f m (t, y, ξ) = 0 :=
    hT t (le_trans ht (le_abs_self t)) y ξ
  have hUT (i : Fin 2) : VanishCloseBandSumSlab T (S.bandSumState m i) :=
    .of_memLp ((hU i).1 m) ((hU i).2.1 m)
  have key := hS.state_identity (hd m) (hD m) (fun i ↦ ⟨(hG i).1, (hG i).2.1⟩) (hf.smooth m)
    (hf.compact m) i j
  have h₁ := vanishCloseBandSumPairing_conj_slab (hf.smooth m) (hf.compact m) hT'
    (hS.slab_rates m T j).1 (hUT i)
  have h₂ := vanishCloseBandSumPairing_conj_slab (hf.smooth m) (hf.compact m) hT'
    (hS.slab_rates m T j).2 (hUT i)
  have h₃ := conj_vanishCloseBandSumPairing (hdr.mul (hf.smooth m)) (hf.compact m).mul_left
    ((hU j).1 m) ((hU i).1 m) ((hU j).2.1 m) ((hU i).2.1 m)
  simp only [Λ, hG, ite_true, map_sub, h₁, h₂, h₃]
  dsimp only at key
  linear_combination -key

end VanishCloseBandSumCoefficients
end GraphJoinFailureSequence
end NLW
