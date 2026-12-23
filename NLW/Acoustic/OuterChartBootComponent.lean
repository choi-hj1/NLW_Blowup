module

public import NLW.Acoustic.OuterChartBootSolution

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The energy estimates for the differentiated outgoing fields

Section 4.4, (4.31) for the vectors of all words `(ε² ∂ₛ)^m ∂^l`, from the undifferentiated system
and the bounds (4.26). The supremum bounds needed for the time coefficient come from local
embedding.
-/

public section

namespace NLW

open MeasureTheory Set Multiset
open scoped Topology

namespace ChartSystem

variable {S : ChartSystem} {ε c κ C R₀ r s t : ℝ} {o : ℝ × ℝ} {k : Fin 2 → Fin 2 → ℝ} {j m l : ℕ}

theorem chartSize_eq_slab (C ε R₀ r t : ℝ) (o y : ℝ × ℝ) (u : ChartJet) (z : Multiset ChartMixed) :
    chartSize o (chartRadius C ε R₀ r t) t u y z =
      chartNorm (bootSlabDisk C ε R₀ r o t) y (u z t) := by
  rw [bootSlabDisk_eq]
  rfl

/-- The initial bounds for the words with `m` radial and `l` spatial letters. -/
@[expose] def IsInitialBound (S : ChartSystem) (ε C R₀ r : ℝ) (o : ℝ × ℝ) (m l : ℕ) (X : ℝ) : Prop :=
  ∀ y z, chartRadial z = m → chartSpatial z = l →
    √(ε ^ 2 * R₀) * chartSize o (chartRadius C ε R₀ r (ε ^ 2 * R₀)) (ε ^ 2 * R₀) S.w y z ≤ X ∧
      ∀ v, chartSize o (chartRadius C ε R₀ r (ε ^ 2 * R₀)) (ε ^ 2 * R₀) (S.p v) y z ≤ X

theorem radial_index (m : ℕ) (I : Fin l → BootLetter) :
    chartRadial (chartWord m (chartIndex I)) = m ∧ chartSpatial (chartWord m (chartIndex I)) = l :=
  ⟨chartRadial_word _ _, by rw [chartSpatial_word, card_chartIndex]⟩

theorem exists_index {z : Multiset ChartMixed} (hm : chartRadial z = m) (hl : chartSpatial z = l) :
    ∃ I : Fin l → BootLetter, chartWord m (chartIndex I) = z := by
  obtain ⟨σ, h₁, h₂⟩ := exists_eq_chartWord z
  obtain ⟨I, hI⟩ := exists_chartIndex_eq σ (h₂.trans hl)
  exact ⟨I, by rw [hI, h₁, hm]⟩

/-- The chart systems for all words solve (4.29). -/
theorem IsBootSolution.chart_solution (hS : S.IsBootSolution ε c κ C R₀ r s o k j) (hj : 1 ≤ j)
    (hml : m + l ≤ j) :
    (S.chart ε (bootLift ε k) m l).IsSolution bootCurve (bootLift ε k) ε m (ε ^ 2 * R₀) s
      (bootSlabDisk C ε R₀ r o) :=
  hS.system.isSolution hS.pos.ne' (by omega) (by omega)

/-- The constant for all coefficients and top order terms with words of length `l`. -/
@[expose] noncomputable def energyConstant (c : ℝ) (l : ℕ) : ℝ :=
  coefficientConstant c l + crossConstant c l

theorem le_energyConstant (hc : 0 ≤ c) (l : ℕ) :
    c ≤ energyConstant c l ∧ coefficientConstant c l ≤ energyConstant c l ∧
      crossConstant c l ≤ energyConstant c l := by
  have h₁ := le_coefficientConstant hc l
  have h₂ : 0 ≤ crossConstant c l := by unfold crossConstant; positivity
  unfold energyConstant
  exact ⟨by linarith only [h₁, h₂], by linarith only [h₂], by linarith only [h₁, hc]⟩

private theorem represents_mono {ι : Type*} [DecidableEq ι] {q : BootCoefficient BootPlane BootLetter ι}
    {D : BootChart BootPlane BootLetter ι} {N : ℕ} {B c c' : ℝ} {V : ℝ → Set BootPlane}
    (hε : 0 ≤ ε) (h : q.Represents D N B c ε R₀ s V) (hc : c ≤ c') :
    q.Represents D N B c' ε R₀ s V where
  time_eq := h.time_eq
  deriv_a₁ := h.deriv_a₁
  deriv_U := h.deriv_U
  deriv_w := h.deriv_w
  bound_a₁ t ht x hx := ⟨(h.bound_a₁ t ht x hx).1.trans hc, (h.bound_a₁ t ht x hx).2.trans hc⟩
  bound_U t ht x hx := ⟨(h.bound_U t ht x hx).1, (h.bound_U t ht x hx).2.1,
    (h.bound_U t ht x hx).2.2.trans hc⟩
  boot_w := h.boot_w
  matrix_eq := h.matrix_eq
  matrix_deriv_eq := h.matrix_deriv_eq
  bound_K t ht x hx i n := (h.bound_K t ht x hx i n).trans hc
  bound_DK t ht x hx j i n := (h.bound_DK t ht x hx j i n).trans hc
  bound_Ss t ht x hx i n := (h.bound_Ss t ht x hx i n).trans hc
  transport_eq := h.transport_eq
  bound_T₁ t ht x hx j := ⟨(h.bound_T₁ t ht x hx j).1.trans hc, (h.bound_T₁ t ht x hx j).2.trans hc⟩
  bound_d t ht x hx := ⟨(h.bound_d t ht x hx).1, fun j ↦ ((h.bound_d t ht x hx).2 j).trans hc⟩
  bound_R t ht x hx i n := (h.bound_R t ht x hx i n).trans hc
  primitive := h.primitive
  bound_mean t ht x hx i n := (h.bound_mean t ht x hx i n).trans (mul_le_mul_of_nonneg_right hc hε)

/-- The pointwise bounds on `w₁` and `∂ₛ w₁` from the bootstrap bounds. -/
theorem IsBootSolution.pointwise (hS : S.IsBootSolution ε c κ C R₀ r s o k j) (hj : 5 ≤ j)
    (ht : t ∈ Ioo (ε ^ 2 * R₀) s) (hboot : S.IsBootBound ε C R₀ r o j t) {x : BootPlane}
    (hx : x ∈ bootSlabDisk C ε R₀ r o t) :
    |S.w 0 t x| ≤ chartSup * (R₀ ^ (1 / 8 : ℝ) * ε ^ 2 *
        (1 + Real.log (t / (ε ^ 2 * R₀))) ^ (2 * (j + 3) ^ 2)) ∧
      |(ε ^ 2)⁻¹ * S.w {none} t x| ≤ chartSup * (R₀ ^ (1 / 8 : ℝ) * ε *
        (1 + Real.log (t / (ε ^ 2 * R₀))) ^ (2 * (j + 3) ^ 2) / √t) := by
  have hε := hS.pos
  have hfw : IsChartField t j S.w := IsChartField.mono (hS.system.jet_w.slice ht) (Nat.le_succ j)
  have hρ := hS.radius t ⟨ht.1.le, ht.2.le⟩
  rw [bootSlabDisk_eq] at hx
  constructor
  · refine (sup_le_of_size hfw hρ (z := 0) (i := 0)
      (B := ε ^ 2 * outgoingBootstrapCap j ε R₀ t) (by rw [card_zero]; omega) rfl
      (fun y z' h₁ h₂ ↦ (hboot y z' h₁).1.trans_eq (by rw [h₂]; exact ite_eq_left rfl))
      hx).trans_eq ?_
    unfold outgoingBootstrapCap outgoingBootstrapLog
    ring
  · have h := sup_le_of_size hfw hρ (z := {none}) (i := 1)
      (B := ε ^ 3 * outgoingBootstrapCap j ε R₀ t / √t)
      (by rw [Multiset.card_singleton]; omega) (chartRadial_none 0)
      (fun y z' h₁ h₂ ↦ (hboot y z' h₁).1.trans_eq (by
        rw [h₂]; exact ite_eq_right one_ne_zero)) hx
    rw [abs_mul, abs_of_pos (by positivity : 0 < (ε ^ 2)⁻¹)]
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
    unfold outgoingBootstrapCap outgoingBootstrapLog
    field_simp

/-- The energy estimates for the vectors of all words with `m` radial and `l`
spatial letters, for each cutoff and each center. -/
theorem exists_vector_estimates (j l : ℕ) (hj : 8 ≤ j) (hc : 1 ≤ c) (hC : 4 ≤ C)
    (hCκ : 3 * κ ≤ C) :
    ∃ Q ≥ (0 : ℝ), ∃ Rmin ≥ (1 : ℝ), ∃ ε₁ > (0 : ℝ), ∀ {ε R₀ r s : ℝ} {S : ChartSystem} {o : ℝ × ℝ}
      {k : Fin 2 → Fin 2 → ℝ}, ε ≤ ε₁ → Rmin ≤ R₀ → S.IsBootSolution ε c κ C R₀ r s o k j →
      (∀ t ∈ Ioo (ε ^ 2 * R₀) s, S.IsBootBound ε C R₀ r o j t) → ∀ {m : ℕ}, m + l ≤ j →
      ∀ (y : ℝ × ℝ) (n : ℕ),
      let D := S.chart ε (bootLift ε k) m l
      let w := fun t ↦ bootSlabNorm C ε R₀ r o y n t (D.W t)
      let p := fun t ↦ bootSlabNorm₂ C ε R₀ r o y n t (D.P t)
      let f := fun t ↦ bootSlabNorm C ε R₀ r o y n t (S.forceVelocity ε (bootLift ε k) m l t)
      let h := fun t ↦ bootSlabNorm₂ C ε R₀ r o y n t (S.forceGradient (bootLift ε k) m l t)
      (m = 0 → outgoingLowSize ε s (w s) (p s) ≤
        Q * outgoingLowSize ε (ε ^ 2 * R₀) (w (ε ^ 2 * R₀)) (p (ε ^ 2 * R₀)) +
          Q * ε⁻¹ ^ 2 * ∫ t in (ε ^ 2 * R₀)..s, f t / t + h t / √t) ∧
      (1 ≤ m → (ε ^ 3)⁻¹ * ((⨆ t : Icc (ε ^ 2 * R₀) s, √(t.val * w t ^ 2 + p t ^ 2)) +
          √(∫ t in (ε ^ 2 * R₀)..s, w t ^ 2)) ≤
        Q * ((ε ^ 3)⁻¹ * √(ε ^ 2 * R₀ * w (ε ^ 2 * R₀) ^ 2 + p (ε ^ 2 * R₀) ^ 2)) +
          Q * ((ε ^ 3)⁻¹ * √(∫ t in (ε ^ 2 * R₀)..s, f t ^ 2 + h t ^ 2))) := by
  have hc₀ : 0 ≤ c := zero_le_one.trans hc
  obtain ⟨hc₁, hc₂, hc₃⟩ := le_energyConstant hc₀ l
  obtain ⟨Q, hQ, Rmin, hRmin, ε₁, hε₁, h⟩ := exists_outgoing_slab_energy_estimates
    (Fin l → BootLetter) (2 * (j + 3) ^ 2) chartSup_nonneg (hc₀.trans hc₁) hC hCκ
  obtain ⟨_, _, ε₂, hε₂, hε₂', hframe⟩ := exists_isFrame j hj hc
  refine ⟨Q, hQ, Rmin, hRmin, min (min ε₁ ε₂) (1 / (4 * c)), by positivity, ?_⟩
  intro ε R₀ r s S o k hε hR hS hboot m hml y n
  have hεp := hS.pos
  have hε₁' := hε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε₂'' := hε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hεc : ε * c ≤ 1 / 4 := by
    have := (le_div_iff₀ (by positivity : 0 < 4 * c)).mp (hε.trans (min_le_right _ _))
    linarith only [this]
  have hε1 : ε ≤ 1 := hε₂''.trans hε₂'
  have hη (i : BootLetter) (v : Fin 2) : |bootLift ε k i v| ≤ c := by
    rcases i with i | i
    · exact hS.lift i v
    · change |if i = v then ε else 0| ≤ c
      split_ifs
      · rw [abs_of_pos hεp]
        exact hε1.trans hc
      · rw [abs_zero]
        exact hc₀
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hsys : S.IsSystem ε c (ε ^ 2 * R₀) s (j' + 2) (bootLift ε k)
      fun t ↦ {x | bootLevel C ε R₀ r t < -bootRadius o x.2} := hS.system
  have hrep := hsys.represents (m := m) (l := l) (B := chartSup) (N := 2 * (j' + 1 + 3) ^ 2) hεp hc₀
    hεc hS.level_cont (continuous_height o) fun t ht x hx ↦
      ⟨(hframe hε₂'' hS t ht (hboot t ht)).2.1 x hx, hS.pointwise (by omega) ht (hboot t ht) hx⟩
  have hsrc := hsys.isSource (m := m) (l := l) hεp.ne' hc₀ hη hS.level_cont (continuous_height o) hml
  have hsrc' : (S.chart ε (bootLift ε k) m l).IsSource (energyConstant c l) (ε ^ 2 * R₀) s
      (bootSlabDisk C ε R₀ r o) (S.forceVelocity ε (bootLift ε k) m l)
        (S.forceGradient (bootLift ε k) m l) :=
    ⟨hsrc.cont_velocity, hsrc.cont_gradient,
      fun t ht x hx ↦ (hsrc.velocity t ht x hx).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right hc₃ (bootLen₂_nonneg _))),
      fun t ht x hx ↦ (hsrc.gradient t ht x hx).trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right hc₃ (bootLen_nonneg _)))⟩
  exact h hεp hε₁' hR hS.start hS.stop o y r n (fun i v ↦ (hS.lift i v).trans hc₁)
    (hS.chart_solution (by omega) hml) (represents_mono hεp.le hrep hc₂) hS.slow hsrc'

end ChartSystem

end NLW
