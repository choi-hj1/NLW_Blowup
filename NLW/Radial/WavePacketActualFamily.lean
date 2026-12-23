module

public import NLW.Radial.WavePacketActualSymmetric
public import NLW.Radial.WavePacketActualPairing

import all NLW.Radial.JoinedWavePremise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The phase family of a wave packet and its derivative along the torus flow

Lemma 5.5, (5.31). The wave test at the torus phase `θ` is a finite sum over the directions of the
harmonic series with characters of the packet labels. Its derivative along the linear flow of the
angular frequencies weights the harmonic `l` of the direction `i` by `i l nᵢ`. It is symmetric
because opposite harmonics are adjoint.
-/

public section

open MeasureTheory Set
open scoped ComplexConjugate ContDiff InnerProductSpace SchwartzMap

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => L² →L[ℂ] L²
local notation "Harm" => {l : ℤ // l ≠ 0}
local notation "ω[" l "]" => (1 + |(l : ℝ)|)

/-- A sum over the integers of a family that vanishes at zero is a sum over the
nonzero harmonics. -/
theorem wavePacket_tsum_harmonics {H : Type*} [AddCommMonoid H] [TopologicalSpace H]
    (F : ℤ → H) (h : F 0 = 0) : ∑' l, F l = ∑' l : Harm, F l.1 := by
  refine (tsum_subtype_eq_of_support_subset (s := {l : ℤ | l ≠ 0}) fun l hl => ?_).symm
  intro hl₀
  exact hl (by rw [hl₀, h])

theorem wavePacket_summable_harmonics {F : ℤ → ℝ} (h : F 0 = 0)
    (hF : Summable fun l : Harm => F l.1) : Summable F := by
  refine (summable_subtype_iff_indicator (s := {l : ℤ | l ≠ 0})).1 hF |>.congr fun l => ?_
  by_cases hl : l = 0
  · rw [Set.indicator_of_notMem (by simpa using hl), hl, h]
  · exact Set.indicator_of_mem (s := {l : ℤ | l ≠ 0}) hl F

private theorem exists_wavePacketDirectionFamily {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] [CompleteSpace H] {N : ℕ} (i : AngularIndex N) (T : Harm → H)
    (hT : Summable fun l : Harm => ω[l.1] * ‖T l‖) :
    ∃ (E : ℤ → H) (h₁ : Summable fun l => ‖E l‖)
      (h₂ : Summable fun l => ‖(↑(angularTemporal N i * (l : ℝ)) * Complex.I) • E l‖),
      E 0 = 0 ∧ (∀ l : Harm, E l.1 = T l) ∧
      (∀ θ, joinedWaveIncidentFamily N i E h₁ θ =
        ∑' l : Harm, ballTimeCharacter (l.1 • angularLabel N i) θ • T l) ∧
      (∀ θ, joinedWaveIncidentFamily N i
          (fun l => (↑(angularTemporal N i * (l : ℝ)) * Complex.I) • E l) h₂ θ =
        ∑' l : Harm, ballTimeCharacter (l.1 • angularLabel N i) θ •
          ((↑(angularTemporal N i * (l.1 : ℝ)) * Complex.I) • T l)) ∧
      ∀ θ, ‖joinedWaveIncidentFamily N i E h₁ θ‖ ≤ ∑' l : Harm, ‖T l‖ := by
  let E (l : ℤ) : H := if h : l ≠ 0 then T ⟨l, h⟩ else 0
  have hE₀ : E 0 = 0 := dite_eq_right (by simp)
  have hE (l : Harm) : E l.1 = T l := dite_eq_left l.2
  have hs : Summable fun l : Harm => ‖T l‖ :=
    hT.of_nonneg_of_le (fun _ => norm_nonneg _) fun l =>
      le_mul_of_one_le_left (norm_nonneg _) (le_add_of_nonneg_right (abs_nonneg _))
  have h₁ : Summable fun l => ‖E l‖ :=
    wavePacket_summable_harmonics (by rw [hE₀, norm_zero]) (by simpa only [hE] using hs)
  have h₂ : Summable fun l => ‖(↑(angularTemporal N i * (l : ℝ)) * Complex.I) • E l‖ := by
    refine wavePacket_summable_harmonics (by rw [hE₀, smul_zero, norm_zero]) ?_
    refine (hT.mul_left |angularTemporal N i|).of_nonneg_of_le (fun _ => norm_nonneg _)
      fun l => ?_
    rw [hE, norm_smul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_left zero_le_one) (norm_nonneg _)) (abs_nonneg _)
  have h₃ (θ : OuterTorus) : joinedWaveIncidentFamily N i E h₁ θ =
      ∑' l : Harm, ballTimeCharacter (l.1 • angularLabel N i) θ • T l := by
    refine (wavePacket_tsum_harmonics _ (by rw [hE₀, smul_zero])).trans ?_
    exact tsum_congr fun l => by rw [hE]
  refine ⟨E, h₁, h₂, hE₀, hE, h₃, fun θ => ?_, fun θ => ?_⟩
  · refine (wavePacket_tsum_harmonics _ (by simp only [hE₀, smul_zero])).trans ?_
    exact tsum_congr fun l => by simp only [hE]
  · rw [h₃]
    refine tsum_of_norm_bounded hs.hasSum fun l => ?_
    rw [norm_smul, norm_joinedWave_character, one_mul]

/-- Lemma 5.5, (5.31): a family of bounded harmonics `T i l`, summable with one weight `|l|` and
with opposite harmonics adjoint, defines a continuous symmetric phase family and its derivative
along the flow with the angular frequencies. -/
theorem exists_wavePacketFamily {N : ℕ} (T : AngularIndex N → {l : ℤ // l ≠ 0} → Op)
    (hT : ∀ i, Summable fun l : Harm => ω[l.1] * ‖T i l‖)
    (hadj : ∀ i l u v, ⟪T i l u, v⟫_ℂ = ⟪u, T i (wavePacketOpposite l) v⟫_ℂ) :
    ∃ A D : C(OuterTorus, Op),
      (∀ θ, A θ = ∑ i, ∑' l : Harm, ballTimeCharacter (l.1 • angularLabel N i) θ • T i l) ∧
      (∀ θ, D θ = ∑ i, ∑' l : Harm, ballTimeCharacter (l.1 • angularLabel N i) θ •
        ((↑(angularTemporal N i * (l.1 : ℝ)) * Complex.I) • T i l)) ∧
      (∀ θ, ‖A θ‖ ≤ ∑ i, ∑' l : Harm, ‖T i l‖) ∧
      (∀ θ, HasDerivAt (fun t => A (θ + outerPhaseShift ((2 * Real.pi)⁻¹ • angularTime N) t))
        (D θ) 0) ∧
      ∀ θ u v, ⟪A θ u, v⟫_ℂ = ⟪u, A θ v⟫_ℂ := by
  choose E h₁ h₂ hE₀ hE hA hD hn using fun i => exists_wavePacketDirectionFamily i (T i) (hT i)
  have hstar (i : AngularIndex N) (l : ℤ) (u v : L²) : ⟪E i l u, v⟫_ℂ = ⟪u, E i (-l) v⟫_ℂ := by
    by_cases hl : l = 0
    · rw [hl, neg_zero, hE₀]
      exact (inner_zero_left v).trans (inner_zero_right u).symm
    · rw [show E i (-l) = T i (wavePacketOpposite ⟨l, hl⟩) from
        hE i (wavePacketOpposite ⟨l, hl⟩), show E i l = T i ⟨l, hl⟩ from hE i ⟨l, hl⟩]
      exact hadj i _ u v
  let A : C(OuterTorus, Op) := ∑ i, joinedWaveIncidentFamily N i (E i) (h₁ i)
  let D : C(OuterTorus, Op) := ∑ i, joinedWaveIncidentFamily N i
    (fun l => (↑(angularTemporal N i * (l : ℝ)) * Complex.I) • E i l) (h₂ i)
  have hA' (θ : OuterTorus) : A θ = ∑ i, joinedWaveIncidentFamily N i (E i) (h₁ i) θ :=
    sum_apply _ _ _
  have hD' (θ : OuterTorus) : D θ = ∑ i, joinedWaveIncidentFamily N i
      (fun l => (↑(angularTemporal N i * (l : ℝ)) * Complex.I) • E i l) (h₂ i) θ :=
    sum_apply _ _ _
  refine ⟨A, D, fun θ => (hA' θ).trans (Finset.sum_congr rfl fun i _ => hA i θ),
    fun θ => (hD' θ).trans (Finset.sum_congr rfl fun i _ => hD i θ), fun θ => ?_, fun θ => ?_,
    fun θ u v => ?_⟩
  · rw [hA']
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => hn i θ)
  · have h := HasDerivAt.fun_sum (u := Finset.univ) fun (i : AngularIndex N) _ =>
      hasDerivAt_joinedWaveIncidentFamily N i (E i) (h₁ i) (h₂ i) θ
    rw [hD']
    simpa only [hA'] using h
  · rw [hA']
    simp only [sum_apply, sum_inner, inner_sum]
    exact Finset.sum_congr rfl fun i _ =>
      inner_joinedWaveIncidentFamily N i (E i) (h₁ i) (hstar i) θ u v

end NLW
