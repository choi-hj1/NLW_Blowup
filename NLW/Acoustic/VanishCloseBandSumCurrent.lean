module

public import NLW.Acoustic.VanishCloseBandSumDominate
public import NLW.Acoustic.VanishCloseBandSumEquipartition

import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.VanishCloseBandSumDominate
import all NLW.Acoustic.VanishCloseBandSumGapSymbol
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The current of the state on the narrow gaps

Section 8.9, (8.32): a real symbol which is at most a multiple of the sum `Q_*² = ∑ ϑ_j² w_j⁻⁴ χ_j²`
over the gaps, and has derivatives bounded by `H^(-1/100)`, pairs with the current of the state to a
quantity which tends to zero.

* `GraphJoinFailureSequence.VanishCloseBandSumFull`: cutoffs in frequency which are one on the
  logarithmic magnitudes.
* `VanishCloseBandSumCoefficients.tendsto_dominated`: the limit.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ComplexConjugate ComplexOrder ContDiff Matrix Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "PT" => ℝ × Space × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "νs" => highSignedShiftMeasure
local notation "Raw" => Space × (Fin 3 → ℝ)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "MatC" => Matrix (Fin 2) (Fin 2) ℂ
local notation "Pair" => vanishCloseBandSumPairing

/-- The entry of a symmetric matrix at a pair of indices, among its three entries. -/
private def slot (i j : Fin 2) : Fin 3 := if i = j then (if i = 0 then 0 else 1) else 2

/-- The coefficients of the current. -/
private def skew (τ : ℝ) (i j : Fin 2) : ℂ :=
  if i = j then 0 else if i = 0 then -((τ / 2 : ℝ) * Complex.I) else (τ / 2 : ℝ) * Complex.I

private theorem norm_skew_le {τ : ℝ} (hτ : |τ| = 1) (i j : Fin 2) : ‖skew τ i j‖ ≤ 1 := by
  have h : ‖((τ / 2 : ℝ) : ℂ) * Complex.I‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_div, hτ]
    norm_num
  unfold skew
  split_ifs
  · rw [norm_zero]
    exact zero_le_one
  · rwa [norm_neg]
  · exact h

private theorem currentMatrix_eq (a : Fin 3 → ℝ) (C e τ x : ℝ) :
    (Matrix.of fun i j ↦ ((x * C : ℝ) : ℂ) * (a (slot i j) : ℂ) + (x : ℂ) * skew τ i j * (e : ℂ)) =
      ((x : ℝ) : ℂ) • vanishCloseCurrentMatrix (C * a 0) (C * a 1) (C * a 2) (τ * e) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [slot, skew, vanishCloseCurrentMatrix] <;> ring

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}

/-- The condition that the cutoff in frequency is one at the magnitudes of the sums over gaps. -/
@[expose] def VanishCloseBandSumFull
    (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g) (α : ℝ)
    (χ : ℕ → ℝ → ℝ) (ζ : Space → ℝ) (ρ : ℕ → ℝ) : Prop :=
  ∀ m t, t ∈ tsupport (χ m) → S.bandScale m t < Real.exp (-1) → ∀ y ξ,
    S.bandSumMagnitude m (t, y, ξ) ≤ 3 * (2 * narrowWindowB * S.bandSumLength α m t + 1) →
      ζ (ρ m • ξ) = 1

variable {S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g}

namespace VanishCloseBandSumCoefficients

variable {K : Set Space} {D κ K₀ : ℝ} (hS : S.VanishCloseBandSumCoefficients K D κ K₀)
  {V : ℝ → ℝ} {n w : ℕ → ℝ} {A : ℕ → ℝ → ℝ → Mat} {α c : ℝ} {J₀ : ℕ} {c' C' : ℝ}
  (hA : VanishCloseBandSumForms V n w A α c J₀ c' C') {θ₀ : ℕ → ℝ}
  (hθ : ∀ m t, S.rapidPotential (S.σ m) t = V (S.bandSumAngle θ₀ m t)) {Φ cut : ℝ → ℝ} {η : Space → ℝ}
  (hP : VanishCloseBandSumProfile K Φ cut η)

include hA hP

/-- The rate of the simultaneous test is bounded below by the sum with the weights `w_j⁻⁴`. -/
theorem narrowRate_lower {m : ℕ} {t : ℝ} (x : Space × Space) (X Y : ℝ) :
    let G := fun i ↦ S.bandSumNarrowRate hA.tendsto hA.strip_pos J₀ w V A θ₀ Φ cut η i m (t, x)
    c' * S.bandSumGap hA.tendsto hA.strip_pos J₀ w Φ 0 4 cut (fun _ _ _ ↦ 1) θ₀
        (fun _ _ p ↦ η p.2.1) m (t, x) * (X ^ 2 + Y ^ 2) ≤
      G 0 * X ^ 2 + 2 * (G 2 * (X * Y)) + G 1 * Y ^ 2 := by
  intro G
  let k := S.bandSumMagnitude m (t, x)
  let θ := S.bandSumAngle θ₀ m t
  let R (j : ℕ) := hillFormCovariantDerivative V (A j k) k θ
  let N := S.bandSumLength α m t
  let s := scaledNarrowWindowActive n hA.tendsto hA.strip_pos J₀ (S.bandScale m t)
  have hl : c' * S.bandSumGap hA.tendsto hA.strip_pos J₀ w Φ 0 4 cut (fun _ _ _ ↦ 1) θ₀
      (fun _ _ p ↦ η p.2.1) m (t, x) * (X ^ 2 + Y ^ 2) =
        ∑ j ∈ s, Φ (n j / N) * N⁻¹ ^ 0 / w j ^ 5 * (cut ((k - n j) / w j) * η x.1) *
          (c' * w j * (X ^ 2 + Y ^ 2)) := by
    simp only [bandSumGap, vanishCloseGapSum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hw := (hA.width_pos j).ne'
    change c' * (Φ (n j / N) * N⁻¹ ^ 0 / w j ^ 4 * (cut ((k - n j) / w j) * (η x.1 * 1))) * _ = _
    field_simp
  have hr : G 0 * X ^ 2 + 2 * (G 2 * (X * Y)) + G 1 * Y ^ 2 =
        ∑ j ∈ s, Φ (n j / N) * N⁻¹ ^ 0 / w j ^ 5 * (cut ((k - n j) / w j) * η x.1) *
          (R j 0 0 * X ^ 2 + 2 * (R j 0 1 * (X * Y)) + R j 1 1 * Y ^ 2) := by
    simp only [G, bandSumNarrowRate, bandSumGap, vanishCloseGapSum, Finset.mul_sum, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change Φ (n j / N) * N⁻¹ ^ 0 / w j ^ 5 * (cut ((k - n j) / w j) * (η x.1 * R j 0 0)) * X ^ 2 +
      2 * (Φ (n j / N) * N⁻¹ ^ 0 / w j ^ 5 * (cut ((k - n j) / w j) * (η x.1 * R j 0 1)) * (X * Y)) +
      Φ (n j / N) * N⁻¹ ^ 0 / w j ^ 5 * (cut ((k - n j) / w j) * (η x.1 * R j 1 1)) * Y ^ 2 = _
    ring
  rw [hl, hr]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  have hw := hA.width_pos j
  have hweight : 0 ≤ Φ (n j / N) * N⁻¹ ^ 0 / w j ^ 5 := by
    rw [pow_zero, mul_one]
    exact div_nonneg (hP.weight_mem _).1 (pow_pos hw 5).le
  by_cases hx : |k - n j| < 3 * w j
  · obtain ⟨h₁, h₂⟩ := abs_lt.mp hx
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hweight
      (mul_nonneg (hP.cut_nonneg _) (hP.position_nonneg _)))
    exact hA.coercive_entries θ j (mem_scaledNarrowWindowActive.mp hj).1 k
      ⟨by linarith only [h₁, hw], by linarith only [h₂, hw]⟩ X Y
  · have hz : cut ((k - n j) / w j) = 0 := hP.cut_zero _ (by
      rw [abs_div, abs_of_pos hw, le_div_iff₀ hw]
      exact not_lt.mp hx)
    simp only [hz, zero_mul, mul_zero, le_refl]

include hS hθ

/-- Section 8.9, (8.32): let `e` be real symbols of the members with derivatives bounded by `L
H^(-1/100)` in the position and the rescaled covector, at most `M` times the sum over the gaps of
`ϑ_j² w_j⁻⁴ χ_j²` times the cutoff in the position, and vanishing outside `K`. Then the pairings of
their truncations in time and frequency with the current of the state tend to zero. -/
theorem tendsto_dominated {χ : ℕ → ℝ → ℝ} {ζ : Space → ℝ} {ρ : ℕ → ℝ}
    (hχ : S.VanishCloseBandSumCutoffs χ ζ ρ) (hfull : S.VanishCloseBandSumFull α χ ζ ρ)
    {e : ℕ → PT → ℝ} {s : ℝ} (he : S.VanishCloseBandSumRegular s e)
    (heK : ∀ m t y ξ, y ∉ K → e m (t, y, ξ) = 0) {L : ℝ} (hL : 0 ≤ L)
    (hraw : S.VanishCloseBandSumRaw 10 L e) {M : ℝ} (hM : 0 ≤ M)
    (hdom : ∀ m t, S.bandScale m t < Real.exp (-1) → ∀ x, |e m (t, x)| ≤
      M * S.bandSumGap hA.tendsto hA.strip_pos J₀ w Φ 0 4 cut (fun _ _ _ ↦ 1) θ₀
        (fun _ _ p ↦ η p.2.1) m (t, x)) :
    Tendsto (fun m ↦ (Pair (S.bandSumCut χ ζ ρ e m) (S.bandSumState m 0)
      (S.bandSumState m 1)).im) atTop (𝓝 0) := by
  classical
  have hα := hA.strip_pos
  have hδ := hS.damping_pos
  have hK := hS.isCompact
  let G := S.bandSumNarrowRate hA.tendsto hA.strip_pos J₀ w V A θ₀ Φ cut η
  obtain ⟨y₀, hy₀⟩ := hS.exists_exterior
  have hGK (i : Fin 3) (m : ℕ) (t : ℝ) (y ξ : Space) (hy : y ∉ K) : G i m (t, y, ξ) = 0 :=
    bandSumGap_eq_zero _ _ _ _ _ _ _ _ _ _ fun _ ↦ hP.position_zero y hy
  have hrawG (i : Fin 3) : ∃ L > (0 : ℝ), S.VanishCloseBandSumRaw 30 L (G i) :=
    hS.raw_gap hA.toVanishCloseBandSumWindows (CΦ := 1) (fun u _ ↦ by
      rw [abs_of_nonneg (hP.weight_mem u).1]
      exact (hP.weight_mem u).2) 0 (q := 5) (by norm_num) hP.cut_smooth hP.cut_zero hA.bound_pos
      (fun j hj θ _ hu ↦ hA.contDiffAt_rate j _ _ (hA.strip_pos' hj hu) θ)
      (fun θ j hj u hu r hr ↦ hA.rate_payload_jets _ _ θ j hj u hu r hr) θ₀
      (.position hα hP.position_smooth hP.position_compact)
  choose LG hLG hrawG using hrawG
  -- the two symbols on the slab
  let good (m : ℕ) : Prop := S.k (S.σ m) < Real.exp (-1)
  let T (m : ℕ) : Set ℝ := {t | good m ∧ t ∈ tsupport (χ m)}
  have hsmall {m : ℕ} {t : ℝ} (ht : t ∈ T m) : S.bandScale m t < Real.exp (-1) :=
    S.bandScale_lt_of_pos hδ ht.1 ((hχ.time m).2.2.1 ht.2)
  have hexG (i : Fin 3) (m : ℕ) (t : ℝ) : ∃ Q : Raw → ℝ, t ∈ T m → ContDiff ℝ ∞ Q ∧
      (∀ x, Q (vanishCloseBandSumScale (S.bandScale m t) x) = G i m (t, x)) ∧
      ∀ i' ≤ 30, ∀ x, ‖iteratedFDeriv ℝ i' Q x‖ ≤ LG i * S.bandScale m t ^ (-(1 / 100 : ℝ)) := by
    by_cases ht : t ∈ T m
    · obtain ⟨Q, h⟩ := hrawG i m t (hsmall ht)
      exact ⟨Q, fun _ ↦ h⟩
    · exact ⟨0, fun h ↦ absurd h ht⟩
  choose QG hQG using hexG
  have hexe (m : ℕ) (t : ℝ) : ∃ Q : Raw → ℝ, t ∈ T m → ContDiff ℝ ∞ Q ∧
      (∀ x, Q (vanishCloseBandSumScale (S.bandScale m t) x) = e m (t, x)) ∧
      ∀ i' ≤ 10, ∀ x, ‖iteratedFDeriv ℝ i' Q x‖ ≤ L * S.bandScale m t ^ (-(1 / 100 : ℝ)) := by
    by_cases ht : t ∈ T m
    · obtain ⟨Q, h⟩ := hraw m t (hsmall ht)
      exact ⟨Q, fun _ ↦ h⟩
    · exact ⟨0, fun h ↦ absurd h ht⟩
  choose Qe hQe using hexe
  let C := M / c'
  have hC : 0 ≤ C := div_nonneg hM hA.coercive_pos.le
  let q (τ : ℝ) (m : ℕ) (t : ℝ) (y z : Space) : MatC := if t ∈ T m then
    Matrix.of fun i j ↦ ((χ m t * C : ℝ) : ℂ) * (QG (slot i j) m t (y, WithLp.ofLp z) : ℂ) +
      (χ m t : ℂ) * skew τ i j * (Qe m t (y, WithLp.ofLp z) : ℂ) else 0
  have hχ₁ (m : ℕ) (t : ℝ) : χ m t ∈ Icc (0 : ℝ) 1 := (hχ.time m).2.2.2.1 ⟨t, rfl⟩
  -- the truncated symbols are the products with the cutoff in time
  have hcutG (f : ℕ → PT → ℝ) (hf : ∀ m t, S.bandScale m t < Real.exp (-1) → ∀ x, f m (t, x) ≠ 0 →
      S.bandSumMagnitude m (t, x) ≤ 3 * (2 * narrowWindowB * S.bandSumLength α m t + 1))
      (m : ℕ) (t : ℝ) (x : Space × Space) : S.bandSumCut χ ζ ρ f m (t, x) =
        if t ∈ T m then χ m t * f m (t, x) else 0 := by
    by_cases hm : good m
    · by_cases ht : t ∈ tsupport (χ m)
      · have ht' : t ∈ T m := ⟨hm, ht⟩
        have hm' : S.k (S.σ m) < Real.exp (-1) := hm
        simp only [bandSumCut, hm', ht', ite_true]
        by_cases h : f m (t, x) = 0
        · rw [h, mul_zero, mul_zero]
        · rw [hfull m t ht (hsmall ht') x.1 x.2 (hf m t (hsmall ht') x h), mul_one]
      · have ht' : t ∉ T m := fun h ↦ ht h.2
        have hz : χ m t = 0 := image_eq_zero_of_notMem_tsupport ht
        simp only [bandSumCut, ht', hz, zero_mul, ite_self]
    · have ht' : t ∉ T m := fun h ↦ hm h.1
      have hm' : ¬ S.k (S.σ m) < Real.exp (-1) := hm
      simp only [bandSumCut, hm', ht', ite_false]
  have hsupG (i : Fin 3) (m : ℕ) (t : ℝ) (ht : S.bandScale m t < Real.exp (-1))
      (x : Space × Space) (h : G i m (t, x) ≠ 0) :=
    (gap_support hA.toVanishCloseBandSumWindows Φ 0 5 hP.cut_zero _ θ₀ _ ht h).2
  have hsupe (m : ℕ) (t : ℝ) (ht : S.bandScale m t < Real.exp (-1)) (x : Space × Space)
      (h : e m (t, x) ≠ 0) :
      S.bandSumMagnitude m (t, x) ≤ 3 * (2 * narrowWindowB * S.bandSumLength α m t + 1) := by
    refine (gap_support hA.toVanishCloseBandSumWindows Φ 0 4 hP.cut_zero (fun _ _ _ ↦ 1) θ₀
      (fun _ _ p ↦ η p.2.1) ht (fun hz ↦ h ?_)).2
    have h' := hdom m t ht x
    rw [hz, mul_zero] at h'
    exact abs_nonpos_iff.mp h'
  have hGs (i : Fin 3) : VanishCloseBandSumSymbol K (1 / 50) (S.bandSumCut χ ζ ρ (G i)) :=
    (hS.regular_narrowRate hA (θ₀ := θ₀) hP i).symbol_cut hδ hK (hGK i) hχ
  have hes := he.symbol_cut hδ hK heK hχ
  obtain ⟨B, _, hBU⟩ := hS.exists_state_bound
  have hU (i : Fin 2) := hS.state_free i
  have hqs (τ : ℝ) (m : ℕ) (i j : Fin 2) : (fun t ↦ highSignedShiftAmplitude 0
      (fun y ξ ↦ q τ m t y (S.bandScale m t • ξ) i j)) = fun t ↦ highSignedShiftAmplitude 0
        (fun y ξ ↦ (C : ℂ) * (S.bandSumCut χ ζ ρ (G (slot i j)) m (t, y, ξ) : ℂ) +
          skew τ i j * (S.bandSumCut χ ζ ρ e m (t, y, ξ) : ℂ)) := by
    funext t
    refine congrArg (highSignedShiftAmplitude 0) (funext fun y ↦ funext fun ξ ↦ ?_)
    rw [hcutG _ (hsupG (slot i j)), hcutG _ hsupe]
    by_cases ht : t ∈ T m
    · have h₁ := (hQG (slot i j) m t ht).2.1 (y, ξ)
      have h₂ := (hQe m t ht).2.1 (y, ξ)
      simp only [vanishCloseBandSumScale] at h₁ h₂
      simp only [q, ht, ite_true, Matrix.of_apply, h₁, h₂, Complex.ofReal_mul]
      ring
    · simp only [q, ht, ite_false, Matrix.zero_apply, Complex.ofReal_zero, mul_zero, add_zero]
  have hcomb (τ : ℝ) (m : ℕ) (i j : Fin 2) := vanishCloseBandSumPairing_combination
    ((hGs (slot i j)).smooth m) ((hGs (slot i j)).compact m) (hes.smooth m) (hes.compact m)
    (C : ℂ) (skew τ i j) ((hU j).1 m) ((hU i).1 m) ((hU j).2.1 m) ((hU i).2.1 m)
  have hh : Tendsto (fun m ↦ S.k (S.σ m)) atTop (𝓝 0) :=
    S.tendsto_k.comp S.strictMono.tendsto_atTop
  let Λ := C * (LG 0 + LG 1 + LG 2) + L
  have hΛ : 0 ≤ Λ := by
    have := hLG 0; have := hLG 1; have := hLG 2
    positivity
  have hLGle (i : Fin 3) : LG i ≤ LG 0 + LG 1 + LG 2 := by
    have := hLG 0; have := hLG 1; have := hLG 2
    fin_cases i <;> simp <;> linarith
  -- the lower bounds for both signs
  have hlow (τ : ℝ) (hτ : |τ| = 1) {ε : ℝ} (hε : 0 < ε) := eventually_re_matrix_pairing_ge hK
    (y₀ := y₀) hΛ (T := T) (H := S.bandScale) (h := fun m ↦ S.k (S.σ m)) hh (fun m ↦ (S.k_pos _).le)
    (fun m t ht ↦ ⟨S.bandScale_pos m t, (carrierScale_mem_Icc (S.k_pos _).le hδ.le
      ((hχ.time m).2.2.1 ht.2).le).2⟩) (q := q τ)
    (fun m t ht y z ↦ by simp only [q, ht, ite_false])
    (fun m t z ↦ by
      by_cases ht : t ∈ T m
      · obtain ⟨x, hx⟩ := exists_scale_eq (S.bandScale_pos m t) (y₀, WithLp.ofLp z)
        have hx₁ : x.1 = y₀ := congrArg Prod.fst hx
        have h₁ (i : Fin 3) : QG i m t (y₀, WithLp.ofLp z) = 0 := by
          rw [← hx, (hQG i m t ht).2.1 x]
          exact hGK i m t x.1 x.2 (hx₁ ▸ hy₀)
        have h₂ : Qe m t (y₀, WithLp.ofLp z) = 0 := by
          rw [← hx, (hQe m t ht).2.1 x]
          exact heK m t x.1 x.2 (hx₁ ▸ hy₀)
        simp only [q, ht, ite_true, h₁, h₂, Complex.ofReal_zero, mul_zero, add_zero]
        rfl
      · simp only [q, ht, ite_false])
    (fun m t ht ↦ by
      have hH := S.bandScale_pos m t
      have hpow := Real.rpow_nonneg hH.le (-(1 / 100 : ℝ))
      have hent (i j : Fin 2) := combination_jets (hQG (slot i j) m t ht).1 (hQe m t ht).1
        (fun r hr x ↦ (hQG (slot i j) m t ht).2.2 r (hr.trans (by norm_num)) x)
        (fun r hr x ↦ (hQe m t ht).2.2 r hr x)
        ((χ m t * C : ℝ) : ℂ) ((χ m t : ℂ) * skew τ i j)
      have hq (i j : Fin 2) : (fun x : Space × Space ↦ q τ m t x.1 x.2 i j) =
          fun x : Space × Space ↦ ((χ m t * C : ℝ) : ℂ) *
            (QG (slot i j) m t (x.1, WithLp.ofLp x.2) : ℂ) +
              (χ m t : ℂ) * skew τ i j * (Qe m t (x.1, WithLp.ofLp x.2) : ℂ) := by
        funext x
        simp only [q, ht, ite_true, Matrix.of_apply]
      refine ⟨fun i j ↦ by rw [hq]; exact (hent i j).1, fun r hr x i j ↦ ?_, fun y hy z ↦ ?_⟩
      · rw [hq]
        refine ((hent i j).2 r hr x).trans ?_
        obtain ⟨h₀, h₁⟩ := hχ₁ m t
        have n₁ : ‖((χ m t * C : ℝ) : ℂ)‖ ≤ C := by
          rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg h₀ hC)]
          exact mul_le_of_le_one_left hC h₁
        have n₂ : ‖(χ m t : ℂ) * skew τ i j‖ ≤ 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h₀]
          exact (mul_le_of_le_one_left (norm_nonneg _) h₁).trans (norm_skew_le hτ i j)
        have b₁ := mul_le_mul n₁ (mul_le_mul_of_nonneg_right (hLGle (slot i j)) hpow)
          (mul_nonneg (hLG _).le hpow) hC
        have b₂ := mul_le_mul_of_nonneg_right n₂ (mul_nonneg hL hpow)
        refine (add_le_add b₁ b₂).trans_eq ?_
        simp only [Λ]
        ring
      · have hz (y : Space) (hy : y ∉ K) : q τ m t y z = 0 := by
          obtain ⟨x, hx⟩ := exists_scale_eq hH (y, WithLp.ofLp z)
          have hx₁ : x.1 = y := congrArg Prod.fst hx
          have h₁ (i : Fin 3) : QG i m t (y, WithLp.ofLp z) = 0 := by
            rw [← hx, (hQG i m t ht).2.1 x]
            exact hGK i m t x.1 x.2 (hx₁ ▸ hy)
          have h₂ : Qe m t (y, WithLp.ofLp z) = 0 := by
            rw [← hx, (hQe m t ht).2.1 x]
            exact heK m t x.1 x.2 (hx₁ ▸ hy)
          simp only [q, ht, ite_true, h₁, h₂, Complex.ofReal_zero, mul_zero, add_zero]
          rfl
        rw [hz y hy, hz y₀ hy₀])
    (fun m t y z ↦ by
      by_cases ht : t ∈ T m
      · obtain ⟨x, hx⟩ := exists_scale_eq (S.bandScale_pos m t) (y, WithLp.ofLp z)
        have h₁ (i : Fin 3) : QG i m t (y, WithLp.ofLp z) = G i m (t, x) := by
          rw [← hx, (hQG i m t ht).2.1 x]
        have h₂ : Qe m t (y, WithLp.ofLp z) = e m (t, x) := by rw [← hx, (hQe m t ht).2.1 x]
        have hm := currentMatrix_eq (fun i ↦ G i m (t, x)) C (e m (t, x)) τ (χ m t)
        simp only [q, ht, ite_true, h₁, h₂]
        rw [hm]
        refine Matrix.PosSemidef.smul ?_ (by exact_mod_cast (hχ₁ m t).1)
        have hd := hdom m t (hsmall ht) x
        refine vanishCloseBandSum_posSemidef (s := |e m (t, x)|) (fun X Y ↦ ?_) ?_
        · have hl := narrowRate_lower (S := S) hA (θ₀ := θ₀) hP (m := m) (t := t) x X Y
          have h₃ := mul_le_mul_of_nonneg_left hl hC
          have h₄ := mul_le_mul_of_nonneg_right hd (add_nonneg (sq_nonneg X) (sq_nonneg Y))
          have h₅ : C * c' = M := div_mul_cancel₀ M hA.coercive_pos.ne'
          refine h₄.trans (le_trans (le_of_eq ?_) (h₃.trans (le_of_eq ?_)))
          · rw [← h₅]
            ring
          · simp only [G]
            ring
        · rw [abs_mul, hτ, one_mul]
          linarith only [abs_nonneg (e m (t, x))]
      · simp only [q, ht, ite_false]
        exact Matrix.PosSemidef.zero)
    (u := fun i m ↦ S.bandSumState m i) (fun i m ↦ (hU i).1 m) (fun i m ↦ (hU i).2.1 m) hBU
    (fun m i j ↦ by
      rw [hqs]
      exact (hcomb τ m i j).1) hε
  -- the value of the sum
  have hval (τ : ℝ) (m : ℕ) : (∑ i : Fin 2, ∑ j : Fin 2, graphJoinMidpointPairing νs
      (fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦ q τ m t y (S.bandScale m t • ξ) i j))
        (S.bandSumState m j) (S.bandSumState m i)).re =
      C * S.bandSumForm m (S.bandSumCut χ ζ ρ (G 0) m) (S.bandSumCut χ ζ ρ (G 1) m)
        (S.bandSumCut χ ζ ρ (G 2) m) - τ * (Pair (S.bandSumCut χ ζ ρ e m) (S.bandSumState m 0)
          (S.bandSumState m 1)).im := by
    have hc₁ := conj_vanishCloseBandSumPairing ((hGs 2).smooth m) ((hGs 2).compact m) ((hU 0).1 m)
      ((hU 1).1 m) ((hU 0).2.1 m) ((hU 1).2.1 m)
    have hc₂ := conj_vanishCloseBandSumPairing (hes.smooth m) (hes.compact m) ((hU 0).1 m)
      ((hU 1).1 m) ((hU 0).2.1 m) ((hU 1).2.1 m)
    have hent (i j : Fin 2) : graphJoinMidpointPairing νs (fun t ↦ highSignedShiftAmplitude 0
        (fun y ξ ↦ q τ m t y (S.bandScale m t • ξ) i j)) (S.bandSumState m j) (S.bandSumState m i) =
          (C : ℂ) * Pair (S.bandSumCut χ ζ ρ (G (slot i j)) m) (S.bandSumState m j)
            (S.bandSumState m i) + skew τ i j * Pair (S.bandSumCut χ ζ ρ e m) (S.bandSumState m j)
              (S.bandSumState m i) := by
      rw [hqs]
      exact (hcomb τ m i j).2
    have s₀₀ : slot 0 0 = 0 := rfl
    have s₁₁ : slot 1 1 = 1 := rfl
    have s₀₁ : slot 0 1 = 2 := rfl
    have s₁₀ : slot 1 0 = 2 := rfl
    have k₀₀ : skew τ 0 0 = 0 := rfl
    have k₁₁ : skew τ 1 1 = 0 := rfl
    have k₀₁ : skew τ 0 1 = -((τ / 2 : ℝ) * Complex.I) := rfl
    have k₁₀ : skew τ 1 0 = (τ / 2 : ℝ) * Complex.I := rfl
    simp only [Fin.sum_univ_two, hent, s₀₀, s₁₁, s₀₁, s₁₀, k₀₀, k₁₁, k₀₁, k₁₀, ← hc₁, ← hc₂,
      bandSumForm, zero_mul, add_zero, Complex.add_re, Complex.re_ofReal_mul, Complex.conj_re,
      neg_mul, Complex.neg_re, mul_assoc, Complex.I_mul_re, Complex.conj_im]
    ring
  have hform : Tendsto (fun m ↦ C * S.bandSumForm m (S.bandSumCut χ ζ ρ (G 0) m)
      (S.bandSumCut χ ζ ρ (G 1) m) (S.bandSumCut χ ζ ρ (G 2) m)) atTop (𝓝 0) := by
    have h := (hS.tendsto_narrow_rate hA hθ hP hχ).const_mul C
    rw [mul_zero] at h
    exact h
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [hlow 1 abs_one (half_pos (half_pos hε)), hlow (-1) (by rw [abs_neg, abs_one])
    (half_pos (half_pos hε)), (Metric.tendsto_nhds.mp hform) (ε / 2) (half_pos hε)] with m h₁ h₂ h₃
  rw [hval] at h₁ h₂
  rw [Real.dist_eq, sub_zero, abs_lt] at h₃ ⊢
  constructor
  · linarith only [h₂, h₃.2, hε]
  · linarith only [h₁, h₃.2, hε]

end VanishCloseBandSumCoefficients
end GraphJoinFailureSequence
end NLW
