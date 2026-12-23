module

public import NLW.Acoustic.VanishCloseBandSumGapJets
public import NLW.Acoustic.VanishCloseBandSumHill
public import NLW.Oscillator.InstabilityIntervals
public import NLW.Scalar.NarrowPositivity

import NLW.Oscillator.TransferLemma
import NLW.Oscillator.AngleExistence
import NLW.Oscillator.Existence
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The gap forms used in the simultaneous test

Theorem 4 and Lemma 8.14: for the centers `n_j` (`k_j` in the paper) of the instability intervals of
the Hill equation with the potential of the oscillator there is, for `j ≥ J₀` and on `|k - n_j| < 4
w_j`, a form `S_j(k, θ)` whose rate along the Hill flow is bounded below by a multiple of the width
`w_j`. The structure below records the properties used in Lemma 8.14, and the theorem supplies them
for every sufficiently large odd power.

* `VanishCloseBandSumForms`: the properties, for the intervals from an index `J₀` on.
* `exists_vanishCloseBandSumForms`: the forms of the oscillator.
-/

public section

noncomputable section

open Filter Function Set WithLp
open scoped ContDiff Matrix Matrix.Norms.Elementwise Topology

namespace NLW

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

/-- Theorem 4: centers `n`, widths `w ≥ c exp (-2 a n)` and forms `A j k θ` for the potential `V`.
The forms are smooth and symmetric; their derivatives in `k` of order at most thirty-one are
bounded, those of their rates of order at most thirty cost one power of the center, and the rate is
at least `c' w_j` as a form. -/
structure VanishCloseBandSumForms (V : ℝ → ℝ) (n w : ℕ → ℝ) (A : ℕ → ℝ → ℝ → Mat) (a c : ℝ)
    (J₀ : ℕ) (c' C' : ℝ) : Prop extends VanishCloseBandSumWindows n w a c J₀ where
  coercive_pos : 0 < c'
  bound_pos : 0 < C'
  width_center : ∀ j, w j * n j ≤ C'
  center_strictMono : StrictMono n
  center_ratio : Tendsto (fun j ↦ n (j + 1) / n j) atTop (𝓝 1)
  center_spacing : ∀ j, 2 / 3 ≤ n (j + 1) - n j
  potential_smooth : ContDiff ℝ ∞ V
  potential_bound : ∀ θ, |V θ| ≤ C'
  smooth : ∀ j i l, ContDiffOn ℝ ∞ (fun p : ℝ × ℝ ↦ A j p.1 p.2 i l) (Ioi 0 ×ˢ univ)
  symm : ∀ j k θ, A j k θ 1 0 = A j k θ 0 1
  form_jets : ∀ θ, ∀ j ≥ J₀, ∀ u ∈ Ioo (n j - 4 * w j) (n j + 4 * w j), ∀ i l, ∀ r ≤ 31,
    ‖iteratedDeriv r (fun v ↦ A j v θ i l) u‖ ≤ C'
  rate_jets : ∀ θ, ∀ j ≥ J₀, ∀ u ∈ Ioo (n j - 4 * w j) (n j + 4 * w j), ∀ i l,
    ContDiffAt ℝ 30 (fun v ↦ hillFormCovariantDerivative V (A j v) v θ i l) u ∧ ∀ r ≤ 30,
      ‖iteratedDeriv r (fun v ↦ hillFormCovariantDerivative V (A j v) v θ i l) u‖ ≤ C' * (1 + n j)
  coercive : ∀ θ, ∀ j ≥ J₀, ∀ u ∈ Ioo (n j - 4 * w j) (n j + 4 * w j), ∀ x : Fin 2 → ℝ,
    c' * w j * (x 0 ^ 2 + x 1 ^ 2) ≤ x ⬝ᵥ (hillFormCovariantDerivative V (A j u) u θ *ᵥ x)

private def entryCLM (i l : Fin 2) : (Fin 2 → Fin 2 → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) l).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ Fin 2 → ℝ) i)

private theorem norm_entryCLM_le (i l : Fin 2) : ‖entryCLM i l‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f ↦ by
    rw [one_mul]
    exact (norm_le_pi_norm (f i) l).trans (norm_le_pi_norm f i)

/-- Entries of the derivatives of a matrix-valued function. -/
private theorem norm_iteratedDeriv_entry_le {f : ℝ → Mat} {u : ℝ} {r : ℕ}
    (hf : ContDiffAt ℝ r f u) (i l : Fin 2) :
    ‖iteratedDeriv r (fun v ↦ f v i l) u‖ ≤ ‖iteratedDeriv r f u‖ := by
  let F : ℝ → Fin 2 → Fin 2 → ℝ := f
  have h := ContinuousLinearMap.norm_iteratedFDeriv_comp_left (entryCLM i l) (f := F) (x := u)
    (N := r) (n := r) hf le_rfl
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h
  exact h.trans (mul_le_of_le_one_left (norm_nonneg _) (norm_entryCLM_le i l))

private theorem contDiffAt_entry {f : ℝ → Mat} {u : ℝ} {r : ℕ∞ω} (hf : ContDiffAt ℝ r f u)
    (i l : Fin 2) : ContDiffAt ℝ r (fun v ↦ f v i l) u :=
  contDiffAt_pi.mp (contDiffAt_pi.mp hf i) l

/-- Theorem 4: for every sufficiently large odd power the potential `V = p P^(p - 1)` of the
oscillator of period `2 π` has forms with the properties used in Lemma 8.14. The exponent of the
widths is the half-width of the strip of the potential. -/
theorem exists_vanishCloseBandSumForms :
    ∃ p₀ : ℕ, 3 ≤ p₀ ∧ ∀ {p : ℕ} {P v : ℝ → ℝ}, Odd p → p₀ ≤ p →
      (∀ t, HasDerivAt P (v t) t) → (∀ t, HasDerivAt v (-(P t ^ p)) t) → 0 < P 0 → v 0 = 0 →
      IsLeast {r : ℝ | 0 < r ∧ Periodic P r} (2 * Real.pi) →
      let a := stripWidth (pulseExponent p) / √(((p : ℝ) + 1) / 2 * P 0 ^ (p - 1))
      0 < a ∧ ∃ (n w : ℕ → ℝ) (A : ℕ → ℝ → ℝ → Mat) (c : ℝ) (J₀ : ℕ) (c' C' : ℝ),
        VanishCloseBandSumForms (fun θ ↦ (p : ℝ) * P θ ^ (p - 1)) n w A a c J₀ c' C' := by
  obtain ⟨M₀, _, c₀, hc₀, N, hN₃, hgaps⟩ := exists_oscillator_instability_intervals
  obtain ⟨C, _, _, hC, _, _, htransfer⟩ := exists_pulse_hill_transfer_bounds
  obtain ⟨Nheight, hNheight⟩ := exists_nat_ge (10 * C)
  refine ⟨max N Nheight, hN₃.trans (le_max_left _ _), ?_⟩
  intro p P v hp hp₀ hP hv hP₀ hv₀ hleast a
  have hpN : N ≤ p := (le_max_left _ _).trans hp₀
  have hp₃ : 3 ≤ p := hN₃.trans hpN
  have hp₁ : 1 < p := (by decide : 1 < (3 : ℕ)).trans_le hp₃
  set η := √(((p : ℝ) + 1) / 2 * P 0 ^ (p - 1)) with hηdef
  have hη : 0 < η := Real.sqrt_pos_of_pos (by positivity)
  have hscale : η ^ 2 = ((p : ℝ) + 1) / 2 * P 0 ^ (p - 1) := Real.sq_sqrt (by positivity)
  have hends := oscillator_zero_at_quarter_period_endpoints hp hp₁ hη hscale hP hv hP₀ hv₀ hleast
  have hPc : Continuous P := continuous_iff_continuousAt.mpr fun t ↦ (hP t).continuousAt
  have hVs : ContDiff ℝ ∞ fun t ↦ (p : ℝ) * P t ^ (p - 1) :=
    contDiff_const.mul ((oscillator_contDiff hP hv).1.pow _)
  have hper : Periodic (fun t ↦ (p : ℝ) * P t ^ (p - 1)) Real.pi :=
    oscillator_hill_potential_periodic hp hP hv hv₀ hends.2
  obtain ⟨ha, _, _, k, w, σ, S, cₚ, Cₚ, Dₚ, hcₚ, hCₚ, hDₚ, _, hk, _, hk₀, htop, hratio, hspacing,
    hdisj, hgap⟩ := hgaps hp hpN hη hscale hP hv hP₀ hv₀ hleast
  refine ⟨ha, ?_⟩
  let V := fun t ↦ (p : ℝ) * P t ^ (p - 1)
  have hkpos (j : ℕ) : 0 < k j :=
    (by norm_num : (0 : ℝ) < 2 / 3).trans_le (hk₀.1.trans (hk.monotone (Nat.zero_le j)))
  have hwpos (j : ℕ) : 0 < w j := (hgap j).2.2.1
  have hwk (j : ℕ) : w j ≤ Cₚ / k j := (hgap j).2.2.2.2.1
  -- heights and signs of the forms
  obtain ⟨_, _, _, _, _, hreflection, _, _⟩ := htransfer hp hp₃ hη hscale hP hv hP₀ hv₀ hleast
  have hheight_const : C * pulseExponent p ≤ 1 / 10 := by
    have hden : 0 < (p : ℝ) + 1 := by positivity
    have hNheightp : (Nheight : ℝ) ≤ p := Nat.cast_le.mpr ((le_max_right N Nheight).trans hp₀)
    rw [pulseExponent, mul_one_div, div_le_iff₀ hden]
    linarith only [hNheight.trans hNheightp]
  have hform (j : ℕ) : ∃ h : ℝ, |σ j| = 1 ∧ 0 ≤ h ∧ h ≤ 1 / 10 ∧
      S j = fun q ↦ centeredPeriodicHillForm q (σ j) h hVs.continuous := by
    obtain ⟨_, _, _, _, _, _, hσ, _, hS, _⟩ := hgap j
    refine ⟨_, ?_, norm_nonneg _, ?_, hS⟩
    · rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs, hσ, one_pow]
    · have hu : 0 < k j / η := div_pos (hkpos j) hη
      have hmin : min (k j / η) (1 / (k j / η)) ≤ 1 := by
        by_cases hle : k j / η ≤ 1
        · exact (min_le_left _ _).trans hle
        · exact (min_le_right _ _).trans (div_le_self zero_le_one (le_of_not_ge hle))
      refine (hreflection _ hu).trans (le_trans ?_ hheight_const)
      refine (mul_le_mul_of_nonneg_left hmin (mul_nonneg hC.le ?_)).trans_eq (mul_one _)
      unfold pulseExponent
      positivity
  obtain ⟨J₀, hJ₀⟩ := exists_high_narrow_gap_tail htop hwk
  -- the uniform bounds on the tail
  let n' (j : ℕ) := k (j + J₀)
  let w' (j : ℕ) := w (j + J₀)
  let S' (j : ℕ) := S (j + J₀)
  have htail (j : ℕ) : w' j ≤ 1 ∧ 1 ≤ n' j - 4 * w' j := hJ₀ _ (Nat.le_add_left _ _)
  have hn' (j : ℕ) : 0 ≤ n' j := (hkpos _).le
  have hfast := narrow_gap_fast_form_data (n := n') (w := w') (S := S') hn'
    (fun j ↦ zero_le_one.trans (htail j).2) (fun j t ↦ (hgap (j + J₀)).2.2.2.2.2.2.2.2.2.1 t)
    (fun r j u hu ↦ by
      obtain ⟨h, h₁, h₂, h₃, h₄⟩ := hform (j + J₀)
      have hu₀ : 0 < u := by linarith only [hu.1, (htail j).2]
      simp only [S', h₄]
      exact contDiff_iteratedDeriv_centeredPeriodicHillForm hVs hper hu₀ h₁ h₂ h₃ r)
    (fun m r ↦ by
      obtain ⟨D, hD, hb⟩ := exists_norm_iteratedDeriv_iteratedDeriv_centeredPeriodicHillForm_le
        hVs hper zero_lt_one m r
      refine ⟨D * 2 ^ m, by positivity, fun j u hu θ ↦ ?_⟩
      obtain ⟨h, h₁, h₂, h₃, h₄⟩ := hform (j + J₀)
      have hu₁ : 1 ≤ u := by linarith only [hu.1, (htail j).2]
      simp only [S', h₄]
      refine (hb u (σ (j + J₀)) h θ hu₁ h₁ h₂ h₃).trans ?_
      rw [mul_assoc, ← mul_pow]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith only [hu₁]) ?_ m) hD.le
      linarith only [hu.2, (htail j).2, hn' j])
  obtain ⟨D₁, hD₁, hfast⟩ := hfast
  obtain ⟨M, hM⟩ : ∃ M, ∀ θ, |V θ| ≤ M := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hVs.continuous.continuousOn (s := Icc 0 Real.pi))
    refine ⟨M, fun θ ↦ ?_⟩
    obtain ⟨y, hy, he⟩ := hper.exists_mem_Ico₀ Real.pi_pos θ
    exact (congrArg abs he).trans_le (hM y ⟨hy.1, hy.2.le⟩)
  let D₂ := 1 + ∑ r ∈ Finset.range 32, Dₚ r
  have hD₂r {r : ℕ} (hr : r ≤ 31) : Dₚ r ≤ D₂ := by
    have h := Finset.single_le_sum (f := Dₚ) (fun i _ ↦ (hDₚ i).le)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
    exact h.trans (le_add_of_nonneg_left zero_le_one)
  have hD₂ : 0 < D₂ := (hDₚ 0).trans_le (hD₂r (by norm_num))
  have hstrip (j : ℕ) (u : ℝ) (hu : u ∈ Ioo (k j - 4 * w j) (k j + 4 * w j)) :
      1 / 2 ≤ u := ((hgap j).2.2.2.2.2.2.2.2.2.2.2 u (Ioo_subset_Icc_self hu)).1
  have hat (j : ℕ) (θ u : ℝ) (hu : 0 < u) : ContDiffAt ℝ ∞ (fun q ↦ S j q θ) u :=
    ((hgap j).2.2.2.2.2.2.2.2.2.1 θ).contDiffAt (Ioi_mem_nhds hu)
  obtain ⟨D₃, hD₃, hrate⟩ := narrow_gap_covariant_form_data (n := n') (w := w') (S := S') (V := V)
    hD₂ hD₁ ((abs_nonneg _).trans (hM 0)) hM (fun j ↦ (htail j).1) (fun j ↦ (htail j).2)
    (fun θ j u hu ↦ ⟨(hat _ θ u ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hstrip _ u hu))).of_le
      (by simp), fun r hr ↦ ((hgap (j + J₀)).2.2.2.2.2.2.2.2.2.2.1 r u θ (hstrip _ u hu)).trans
        (hD₂r (hr.trans (by norm_num)))⟩) hfast
  let C' := Cₚ + M + D₂ + D₃
  have hM₀ : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hshift {j : ℕ} (hj : J₀ ≤ j) : j - J₀ + J₀ = j := Nat.sub_add_cancel hj
  refine ⟨k, w, S, cₚ, J₀, cₚ, C', ?_⟩
  exact
    { tendsto := htop
      strip_pos := ha
      const_pos := hcₚ
      width := fun j ↦ by
        have h := (hgap j).2.2.2.1
        rwa [show -2 * (stripWidth (pulseExponent p) / η) * k j = -(2 * a * k j) by
          simp only [a]; ring] at h
      width_le := fun j hj ↦ (hJ₀ j hj).1
      high := fun j hj ↦ (hJ₀ j hj).2
      center_nonneg := fun j ↦ (hkpos j).le
      disjoint := hdisj
      coercive_pos := hcₚ
      bound_pos := by positivity
      width_center := fun j ↦ by
        have h := (le_div_iff₀ (hkpos j)).mp (hwk j)
        simp only [C']
        linarith only [h, hM₀, hD₂, hD₃]
      center_strictMono := hk
      center_ratio := hratio
      center_spacing := fun j ↦ (hspacing j).1
      potential_smooth := hVs
      potential_bound := fun θ ↦ (hM θ).trans (by
        simp only [C']
        linarith only [hCₚ, hD₂, hD₃])
      smooth := fun j i l ↦ by
        obtain ⟨h, _, _, _, h₄⟩ := hform j
        rw [h₄]
        exact contDiffOn_centeredPeriodicHillForm_joint hVs hper _ _ i l
      symm := fun j q θ ↦ by
        obtain ⟨h, _, _, _, h₄⟩ := hform j
        rw [h₄]
        exact (isSymm_centeredPeriodicHillForm q (σ j) h hVs.continuous θ).apply 0 1
      form_jets := fun θ j _ u hu i l r hr ↦ by
        have hu₀ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hstrip j u hu)
        refine (norm_iteratedDeriv_entry_le ((hat j θ u hu₀).of_le (by simp)) i l).trans ?_
        refine ((hgap j).2.2.2.2.2.2.2.2.2.2.1 r u θ (hstrip j u hu)).trans ((hD₂r hr).trans ?_)
        simp only [C']
        linarith only [hCₚ, hM₀, hD₃]
      rate_jets := fun θ j hj u hu i l ↦ by
        have h := hrate θ (j - J₀) u (by simpa only [n', w', hshift hj] using hu)
        simp only [S', n', hshift hj] at h
        refine ⟨contDiffAt_entry h.1 i l, fun r hr ↦ ?_⟩
        refine (norm_iteratedDeriv_entry_le (h.1.of_le (by exact_mod_cast hr)) i l).trans
          ((h.2 r hr).trans ?_)
        refine mul_le_mul_of_nonneg_right ?_ (add_nonneg zero_le_one (hkpos j).le)
        simp only [C']
        linarith only [hCₚ, hM₀, hD₂]
      coercive := fun θ j _ u hu x ↦ by
        obtain ⟨_, _, _, _, _, _, hb⟩ :=
          (hgap j).2.2.2.2.2.2.2.2.2.2.2 u (Ioo_subset_Icc_self hu)
        have h := hb θ x
        rwa [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two] at h }

end NLW
