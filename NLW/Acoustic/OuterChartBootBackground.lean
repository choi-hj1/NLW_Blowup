module

public import NLW.Acoustic.OuterChartBootContinue
public import NLW.Acoustic.OuterChartDataBridge

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The outgoing bounds for the actual profiles

Section 4.4, Proposition 4.6: the closed bootstrap applied to the difference system (4.19) of a
family of outgoing profiles with bounded scaled derivatives. The slow transport is bounded by the
slope of the height, which fixes the constant in (4.22).
-/

public section

namespace NLW

open Set Multiset
open scoped Topology ContDiff

theorem IsChartCoefficient.mono {ε c c' a b : ℝ} {K : ℕ} {V : ℝ → Set BootPlane} {u : ChartJet}
    (hu : IsChartCoefficient c ε a b K V u)
    (hε : 0 ≤ ε) (hc : c ≤ c') : IsChartCoefficient c' ε a b K V u :=
  ⟨hu.jet, fun z hz t ht x hx ↦ (hu.bound z hz t ht x hx).trans
    (mul_le_mul_of_nonneg_right hc (pow_nonneg hε _))⟩

namespace ChartSystem

variable {S : ChartSystem} {ε c a b : ℝ} {K : ℕ} {V : ℝ → Set BootPlane}

/-- Enlarging the constant of the coefficients. -/
theorem IsSystem.mono {η : BootLetter → Fin 2 → ℝ} (h : S.IsSystem ε c a b K η V) {c' : ℝ}
    (hε : 0 ≤ ε) (hc : c ≤ c') : S.IsSystem ε c' a b K η V :=
  ⟨h.jet_w, h.jet_q, h.jet_p, h.coef_a.mono hε hc, h.coef_u.mono hε hc, h.coef_d.mono hε hc,
    h.coef_c.mono hε hc, h.coef_g.mono hε hc, h.coef_f.mono hε hc,
    fun i ↦ (h.coef_T₁ i).mono hε hc, h.coef_kc.mono hε hc, h.coef_mc.mono hε hc,
    fun i ↦ (h.coef_kT i).mono hε hc, fun i ↦ (h.coef_mT i).mono hε hc, h.velocity, h.gradient,
    h.reciprocal, h.primitive_c, h.primitive_T⟩

end ChartSystem

namespace OuterProfileBounds

variable {P : Type*} {ε : P → ℝ} {Ω : P → Set OuterChartPoint} {O : P → OuterProfile}
  {F : P → OuterFrame}

/-- The coefficients of `𝒦` in the torus directions. -/
@[expose] noncomputable def fastLift (F : OuterFrame) (i v : Fin 2) : ℝ :=
  (if i = 0 then (F.fast v).1 else (F.fast v).2) / (2 * Real.pi)

/-- Section 4.4, (4.19): smooth periodic solutions of the difference system on the shrinking disks
are solutions in the sense of the bootstrap, with one constant for the whole family. No size of `w`,
`p` is assumed. -/
theorem exists_isBootSolution {J : ℕ} (hJ : 0 < J) (j : ℕ)
    (h : OuterProfileBounds (j + 1 + 1 + 2 * (j + 1 + 1 + 9)) ε Ω O F)
    (hm : OuterProfileSlow (j + 1 + 1 + 2 * (j + 1 + 1 + 9)) ε Ω O)
    (hF : ∀ i, (F i).time = (1 / (J : ℝ), √2 / (J : ℝ))) {κ C : ℝ} (hC : 4 ≤ C)
    (hκ : ∀ i v, ∀ z ∈ Ω i, |outerDir ((F i).Y (ε i) v) (O i).Q z| ≤ κ / 2) :
    ∃ c ≥ (1 : ℝ), ∃ ε₁ > (0 : ℝ), ∀ i, ε i ≤ ε₁ → ∀ {w : OuterChartPoint → ℝ}
      {p : Fin 2 → OuterChartPoint → ℝ}, ContDiff ℝ ∞ w → OuterChartPeriodic w →
      (∀ v, ContDiff ℝ ∞ (p v)) → (∀ v, OuterChartPeriodic (p v)) →
      (∀ z, (O i).speed (F i) (ε i) z + w z ≠ 0) →
      ∀ {Ω' : Set OuterChartPoint} {R₀ r s : ℝ} {o : ℝ × ℝ},
      ((O i).system (F i) (ε i) w p).Solves (ε i) (fun j v ↦ outerCoeff ((F i).Y (ε i) v) j) Ω' →
      1 ≤ R₀ → ε i ^ 2 * R₀ < s → s ≤ 3 / 2 →
      (∀ t ∈ Icc (ε i ^ 2 * R₀) s, 3 ≤ ChartSystem.chartRadius C (ε i) R₀ r t) →
      (∀ t ∈ Icc (ε i ^ 2 * R₀) s, ∀ x ∈ bootSlabDisk C (ε i) R₀ r o t,
        (t, outerChartSection x) ∈ Ω i) →
      (∀ t ∈ Ioo (ε i ^ 2 * R₀) s, ∀ x ∈ bootSlabDisk C (ε i) R₀ r o t,
        (t, outerChartSection x) ∈ Ω') →
      ((O i).jetSystem (F i) (ε i) J w p).IsBootSolution (ε i) c κ C R₀ r s o
        (fastLift (F i)) j := by
  obtain ⟨c, hc, hsys⟩ := h.exists_isSystem hJ (j + 1) hm hF
  obtain ⟨B, hB⟩ := h.frame
  obtain ⟨D, hD, hd⟩ := h.bounded_d₁.bound
  refine ⟨1 + c + |B|, by linarith only [hc, abs_nonneg B], 1 / (D + 1), by positivity, ?_⟩
  intro i hi w p hw hwp hp hpp hne Ω' R₀ r s o hsol hR hs hs' hrad hΩ hΩ'
  have hε := (h.small i).1
  have hη : (fun j v ↦ outerCoeff ((F i).Y (ε i) v) j) = bootLift (ε i) (fastLift (F i)) := by
    funext j v
    exact outerCoeff_Y (F i) (ε i) j v
  have hS := hsys i hw hwp hp hpp hne (V := bootSlabDisk C (ε i) R₀ r o) hsol hΩ hΩ'
  rw [hη] at hS
  refine ⟨hε, hR, hC, hs, hs', hrad, hS.mono hε.le (by linarith only [abs_nonneg B]), ?_, ?_⟩
  · intro a v
    have h₁ := (hB i (Sum.inl a)).2 v
    rw [outerCoeff_Y] at h₁
    exact (h₁.trans (le_abs_self B)).trans (by linarith only [hc])
  · intro t ht x hx a
    have hz := hΩ t ⟨ht.1.le, ht.2.le⟩ x hx
    change |outerCoeff (F i).D (Sum.inr a) / ε i +
      outerChartJet (ε i) ((O i).T₁ (F i) (ε i) (Sum.inr a)) 0 t x| ≤ _
    rw [outerChartJet_nil, outerCoeff_D_slow, zero_div, zero_add, OuterProfile.T₁_slow, abs_neg,
      abs_mul, abs_of_pos (half_pos hε), abs_mul]
    have hd₂ : |(O i).d (ε i) (t, outerChartSection x)| ≤ 2 := by
      have h₁ : ε i * D ≤ 1 := by
        have := (le_div_iff₀ (by positivity : 0 < D + 1)).mp hi
        linarith only [this, hε]
      have h₂ : |ε i * (O i).d₁ (ε i) (t, outerChartSection x)| ≤ 1 := by
        rw [abs_mul, abs_of_pos hε]
        exact (mul_le_mul_of_nonneg_left (hd i _ hz) hε.le).trans h₁
      exact (abs_add_le _ _).trans (by rw [abs_one]; linarith only [h₂])
    have h₃ := mul_le_mul_of_nonneg_left
      (mul_le_mul hd₂ (hκ i a _ hz) (abs_nonneg _) zero_le_two) (half_pos hε).le
    linarith only [h₃]

/-- Section 4.4, the bounds (4.23) of Proposition 4.6 for the difference system (4.19) of a family
of outgoing profiles. The hypotheses on `w`, `p` are smoothness, periodicity, `R ≠ 0`, the two
equations on the shrinking disks up to `s ≤ 3 / 2`, and the bounds (4.24) at `s₀ = ε² R₀`. The
constant `c₁` may depend on `R₀`. Existence of the solution up to `s` is assumed; see
`ChartSystem.exists_solution_three_halves`. -/
theorem exists_out_control {J : ℕ} (hJ : 0 < J) (j : ℕ) (hj : 8 ≤ j)
    (h : OuterProfileBounds (j + 1 + 1 + 2 * (j + 1 + 1 + 9)) ε Ω O F)
    (hm : OuterProfileSlow (j + 1 + 1 + 2 * (j + 1 + 1 + 9)) ε Ω O)
    (hF : ∀ i, (F i).time = (1 / (J : ℝ), √2 / (J : ℝ))) {κ C : ℝ} (hC : 4 ≤ C)
    (hCκ : 3 * κ ≤ C)
    (hκ : ∀ i v, ∀ z ∈ Ω i, |outerDir ((F i).Y (ε i) v) (O i).Q z| ≤ κ / 2) {c₀ : ℝ}
    (hc₀ : 0 ≤ c₀) :
    ∃ Q ≥ (0 : ℝ), ∃ Rmin ≥ (1 : ℝ), ∀ R₀ ≥ Rmin, ∀ c₁ ≥ (0 : ℝ), ∃ ε₁ > (0 : ℝ), ∀ i, ε i ≤ ε₁ →
      ∀ {w : OuterChartPoint → ℝ} {p : Fin 2 → OuterChartPoint → ℝ}, ContDiff ℝ ∞ w →
      OuterChartPeriodic w → (∀ v, ContDiff ℝ ∞ (p v)) → (∀ v, OuterChartPeriodic (p v)) →
      (∀ z, (O i).speed (F i) (ε i) z + w z ≠ 0) →
      ∀ {Ω' : Set OuterChartPoint} {r s : ℝ} {o : ℝ × ℝ},
      ((O i).system (F i) (ε i) w p).Solves (ε i) (fun j v ↦ outerCoeff ((F i).Y (ε i) v) j) Ω' →
      ε i ^ 2 * R₀ < s → s ≤ 3 / 2 →
      (∀ t ∈ Icc (ε i ^ 2 * R₀) s, 3 ≤ ChartSystem.chartRadius C (ε i) R₀ r t) →
      (∀ t ∈ Icc (ε i ^ 2 * R₀) s, ∀ x ∈ bootSlabDisk C (ε i) R₀ r o t,
        (t, outerChartSection x) ∈ Ω i) →
      (∀ t ∈ Ioo (ε i ^ 2 * R₀) s, ∀ x ∈ bootSlabDisk C (ε i) R₀ r o t,
        (t, outerChartSection x) ∈ Ω') →
      ((O i).jetSystem (F i) (ε i) J w p).IsInitialPointwise (ε i) C R₀ r o j c₀ c₁ →
      ∀ t ∈ Icc (ε i ^ 2 * R₀) s,
        ((O i).jetSystem (F i) (ε i) J w p).IsOutControl Q (ε i) C R₀ r o j t := by
  obtain ⟨c, hc, ε₀, hε₀, hsol⟩ := h.exists_isBootSolution hJ j hm hF hC hκ
  obtain ⟨Q, hQ, Rmin, hRmin, hcontrol⟩ := ChartSystem.exists_out_control j hj hc hC hCκ hc₀
  refine ⟨Q, hQ, Rmin, hRmin, fun R₀ hR c₁ hc₁ ↦ ?_⟩
  obtain ⟨ε₁, hε₁, hb⟩ := hcontrol R₀ hR c₁ hc₁
  refine ⟨min ε₀ ε₁, by positivity, ?_⟩
  intro i hi w p hw hwp hp hpp hne Ω' r s o hsys hs hs' hrad hΩ hΩ' hinit
  exact hb (hi.trans (min_le_right _ _)) (hsol i (hi.trans (min_le_left _ _)) hw hwp hp hpp hne
    hsys (hRmin.trans hR) hs hs' hrad hΩ hΩ') hinit

end OuterProfileBounds

end NLW
