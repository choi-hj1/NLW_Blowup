module

public import NLW.Acoustic.TiltedLineOperator
import all NLW.Acoustic.TimeLineOutwardContForward
import all NLW.Acoustic.TimeLineOutwardContJetMul
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Bounds of the coefficients in straightened coordinates

The continuation in the proof of Theorem 3(ii): the derivatives of the coefficients through the
required order are bounded on the whole real time line, and this remains true after the change of
variables, with a constant depending only on the change of variables and on the bound of the old
coefficients.
-/

public section

noncomputable section

open Filter Function Set
open scoped ContDiff Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "∂" => spacetimeBasisPartial
local notation "Q" => TubeJetIndex (Fin 4)
local notation "Ω[" R "]" => SProd.sprod (Set.univ : Set ℝ) (Metric.ball (0 : Space) R)

/-- A function of class `C^n` on a set whose derivatives through order `n` are
bounded by `M` there. -/
@[expose] def TiltedLineJetBound (n : ℕ) (M : ℝ) (S : Set ST) (f : ST → ℝ) : Prop :=
  ContDiffOn ℝ (n : ℕ) f S ∧ ∀ j ≤ n, ∀ z ∈ S, ‖iteratedFDeriv ℝ j f z‖ ≤ M

namespace TiltedLineJetBound

variable {n : ℕ} {M N : ℝ} {S : Set ST} {f g : ST → ℝ}

theorem mono (hf : TiltedLineJetBound n M S f) (h : M ≤ N) : TiltedLineJetBound n N S f :=
  ⟨hf.1, fun j hj z hz ↦ (hf.2 j hj z hz).trans h⟩

theorem mul (hS : IsOpen S) (hf : TiltedLineJetBound n M S f) (hg : TiltedLineJetBound n N S g)
    (hM : 0 ≤ M) (hN : 0 ≤ N) : TiltedLineJetBound n (2 ^ n * (M * N)) S fun z ↦ f z * g z := by
  refine ⟨hf.1.mul hg.1, fun j hj z hz ↦ ?_⟩
  have h := norm_iteratedFDerivWithin_mul_le (𝕜 := ℝ) (A := ℝ) (n := j) hf.1 hg.1
    hS.uniqueDiffOn hz (by exact_mod_cast hj)
  rw [iteratedFDerivWithin_of_isOpen j hS hz] at h
  refine h.trans ?_
  have hterm : ∀ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
      ‖iteratedFDerivWithin ℝ i f S z‖ * ‖iteratedFDerivWithin ℝ (j - i) g S z‖ ≤
        (j.choose i : ℝ) * (M * N) := by
    intro i hi
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [iteratedFDerivWithin_of_isOpen i hS hz, iteratedFDerivWithin_of_isOpen (j - i) hS hz,
      mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (hf.2 i (hij.trans hj) z hz)
      (hg.2 (j - i) (by omega) z hz) (norm_nonneg _) hM) (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hM hN)
  have h2 : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) = 2 ^ j := by
    exact_mod_cast Nat.sum_range_choose j
  rw [h2]
  exact pow_le_pow_right₀ (by norm_num) hj

theorem add (hS : IsOpen S) (hf : TiltedLineJetBound n M S f) (hg : TiltedLineJetBound n N S g) :
    TiltedLineJetBound n (M + N) S fun z ↦ f z + g z := by
  refine ⟨hf.1.add hg.1, fun j hj z hz ↦ ?_⟩
  have h₁ : ContDiffAt ℝ j f z :=
    (hf.1.contDiffAt (hS.mem_nhds hz)).of_le (by exact_mod_cast hj)
  have h₂ : ContDiffAt ℝ j g z :=
    (hg.1.contDiffAt (hS.mem_nhds hz)).of_le (by exact_mod_cast hj)
  change ‖iteratedFDeriv ℝ j (f + g) z‖ ≤ _
  rw [iteratedFDeriv_add_apply h₁ h₂]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 j hj z hz) (hg.2 j hj z hz))

theorem sum (hS : IsOpen S) {F : Fin 4 → ST → ℝ} (hf : ∀ i, TiltedLineJetBound n M S (F i)) :
    TiltedLineJetBound n (4 * M) S fun z ↦ ∑ i, F i z := by
  simp only [Fin.sum_univ_four]
  exact ((((hf 0).add hS (hf 1)).add hS (hf 2)).add hS (hf 3)).mono (by linarith)

/-- Composition with a change of variables of the cylinder. -/
theorem comp {R B : ℝ} {Ψ : ST → ST} (hf : TiltedLineJetBound n M (Ω[R]) f)
    (hΨ : ContDiff ℝ ∞ Ψ) (hm : MapsTo Ψ (Ω[R]) (Ω[R])) (hM : 0 ≤ M) (hB : 1 ≤ B)
    (hb : ∀ j, 1 ≤ j → j ≤ n → ∀ z ∈ Ω[R], ‖iteratedFDeriv ℝ j Ψ z‖ ≤ B) :
    TiltedLineJetBound n (n.factorial * M * B ^ n) (Ω[R]) fun z ↦ f (Ψ z) := by
  have hS : IsOpen (Ω[R]) := isOpen_univ.prod Metric.isOpen_ball
  have hc : ContDiffOn ℝ (n : ℕ) Ψ (Ω[R]) :=
    (hΨ.of_le (by exact_mod_cast le_top)).contDiffOn
  refine ⟨hf.1.comp hc hm, fun j hj z hz ↦ ?_⟩
  have h := norm_iteratedFDerivWithin_comp_le (𝕜 := ℝ) (n := j) hf.1 hc (by exact_mod_cast hj)
    hS.uniqueDiffOn hS.uniqueDiffOn hm hz (C := M) (D := B)
    (fun i hi ↦ by
      rw [iteratedFDerivWithin_of_isOpen i hS (hm hz)]
      exact hf.2 i (hi.trans hj) _ (hm hz))
    (fun i hi hij ↦ by
      rw [iteratedFDerivWithin_of_isOpen i hS hz]
      exact (hb i hi (hij.trans hj) z hz).trans (le_self_pow₀ hB (by omega)))
  rw [iteratedFDerivWithin_of_isOpen j hS hz] at h
  refine h.trans (mul_le_mul (mul_le_mul_of_nonneg_right ?_ hM)
    (pow_le_pow_right₀ hB hj) (by positivity) (by positivity))
  exact_mod_cast Nat.factorial_le hj

end TiltedLineJetBound

/-- The components of a change of variables have bounded first and second
derivatives, to every order. -/
theorem TiltedLineStraightening.exists_coord_bound {R : ℝ} {Φ Ψ : ST → ST}
    (h : TiltedLineStraightening R Φ Ψ) (n : ℕ) :
    ∃ B ≥ (1 : ℝ), (∀ i k, TiltedLineJetBound n B (Ω[R]) (∂ i (tiltedLineCoord Φ k))) ∧
      ∀ i j k, TiltedLineJetBound n B (Ω[R]) (∂ i (∂ j (tiltedLineCoord Φ k))) := by
  obtain ⟨M, hM1, hM⟩ := h.exists_bound (n + 2)
  let L (k : Fin 4) : ST →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) k).comp
      (boxCoordinates : ST →L[ℝ] (Fin 4 → ℝ))
  have hM0 : 0 ≤ M := zero_le_one.trans hM1
  let B : ℝ := 1 + ∑ k, ‖L k‖ * M
  have hB (k : Fin 4) : ‖L k‖ * M ≤ B := by
    have h₁ := Finset.single_le_sum (f := fun k ↦ ‖L k‖ * M)
      (fun k _ ↦ mul_nonneg (norm_nonneg _) hM0) (Finset.mem_univ k)
    linarith
  have hc (k : Fin 4) (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n + 2) (z : ST) (hz : z ∈ Ω[R]) :
      ‖iteratedFDeriv ℝ j (tiltedLineCoord Φ k) z‖ ≤ B := by
    have h₁ := (L k).norm_iteratedFDeriv_comp_left (f := Φ) (x := z) (n := j) (N := (j : ℕ))
      ((h.smooth.of_le (by exact_mod_cast le_top)).contDiffAt) le_rfl
    exact h₁.trans ((mul_le_mul_of_nonneg_left (hM j hj hjn z hz) (norm_nonneg _)).trans (hB k))
  have hs (k : Fin 4) := contDiff_tiltedLineCoord h.smooth k
  refine ⟨B, le_add_of_nonneg_right (Finset.sum_nonneg fun k _ ↦
    mul_nonneg (norm_nonneg _) hM0), fun i k ↦ ⟨?_, fun j hj z hz ↦ ?_⟩,
    fun i l k ↦ ⟨?_, fun j hj z hz ↦ ?_⟩⟩
  · exact ((contDiff_partial (hs k) i).of_le (by exact_mod_cast le_top)).contDiffOn
  · exact (norm_iteratedFDeriv_partial_le (hs k) i j z).trans
      (hc k (j + 1) (by omega) (by omega) z hz)
  · exact ((contDiff_partial (contDiff_partial (hs k) l) i).of_le
      (by exact_mod_cast le_top)).contDiffOn
  · exact (norm_iteratedFDeriv_partial_le (contDiff_partial (hs k) l) i j z).trans
      ((norm_iteratedFDeriv_partial_le (hs k) l (j + 1) z).trans
        (hc k (j + 1 + 1) (by omega) (by omega) z hz))

/-- Theorem 3(ii): the coefficients in straightened coordinates have derivatives through order `n`
bounded on the cylinder, uniformly in the old coefficients with a given bound. -/
theorem TiltedLineStraightening.exists_coefficient_bound {R : ℝ} {Φ Ψ : ST → ST}
    (h : TiltedLineStraightening R Φ Ψ) (n : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ N ≥ (1 : ℝ), ∀ c : Q → ST → ℝ, (∀ q, TiltedLineJetBound n M (Ω[R]) (c q)) →
      ∀ q, TiltedLineJetBound n N (Ω[R]) (tiltedLineCoefficient Φ Ψ c q) := by
  obtain ⟨B, hB1, hB, hB'⟩ := h.exists_coord_bound n
  obtain ⟨K, hK1, hK⟩ := h.symm.exists_bound n
  have hS : IsOpen (Ω[R]) := isOpen_univ.prod Metric.isOpen_ball
  have hB0 : 0 ≤ B := zero_le_one.trans hB1
  let e : ℝ := 2 ^ n * (M * B)
  let e' : ℝ := 2 ^ n * (M * (2 ^ n * (B * B)))
  let E : ℝ := M + (4 * e + 4 * (4 * e)) + 4 * (4 * e')
  have he : 0 ≤ e := by positivity
  have he' : 0 ≤ e' := by positivity
  have hE : 0 ≤ E := by positivity
  have hat (c : Q → ST → ℝ) (hc : ∀ q, TiltedLineJetBound n M (Ω[R]) (c q)) (q : Q) :
      TiltedLineJetBound n E (Ω[R]) (tiltedLineCoefficientAt Φ c q) := by
    rcases q with _ | k | ⟨k, l⟩
    · exact (hc none).mono (by simp only [E]; linarith)
    · refine TiltedLineJetBound.mono (M := 4 * e + 4 * (4 * e))
        (TiltedLineJetBound.add hS (TiltedLineJetBound.sum hS fun i ↦ ?_)
          (TiltedLineJetBound.sum hS fun i ↦ TiltedLineJetBound.sum hS fun j ↦ ?_))
        (by simp only [E]; linarith)
      · exact (hc _).mul hS (hB i k) hM hB0
      · exact (hc _).mul hS (hB' i j k) hM hB0
    · refine TiltedLineJetBound.mono (M := 4 * (4 * e'))
        (TiltedLineJetBound.sum hS fun i ↦ TiltedLineJetBound.sum hS fun j ↦ ?_)
        (by simp only [E]; linarith)
      exact (hc _).mul hS ((hB i k).mul hS (hB j l) hB0 hB0) hM (by positivity)
  refine ⟨1 + n.factorial * E * K ^ n, le_add_of_nonneg_right (by positivity), fun c hc q ↦ ?_⟩
  exact ((hat c hc q).comp h.smooth_symm h.maps_symm hE hK1 hK).mono (by linarith)

end NLW
