module

public import NLW.Acoustic.VanishCloseBandSumForm
public import NLW.Acoustic.VanishCloseBandSumPayload

import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.VanishCloseBandSumBalance
import all NLW.Acoustic.VanishCloseBandSumGapSymbol
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The simultaneous test on the failure sequence

Section 8.9, proof of Lemma 8.14: the state is paired with `H Op_h(S_*)`, where `S_*` is the sum
over the gaps from `J₀` on with `n_j ≤ b_* N` of `ϑ_j² w_j⁻⁵ χ_j² S_j`, times a cutoff in the
position (`H` is the scale `h` of the paper, the `n_j` are its centers `k_j`, and `n_j ≤ b_* N` is
`a_p k_j ≤ 10 l₀ |log h|`). The form of the state with the rate `G_*` of `S_*` along the Hill flow
tends to zero, under the hypotheses of `tendsto_narrow_rate`.

* `VanishCloseBandSumProfile`: the cutoffs.
* `GraphJoinFailureSequence.bandSumNarrowRate`: the entries of `G_*`.
* `VanishCloseBandSumCoefficients.tendsto_narrow_rate`: the limit.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Matrix Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "PT" => ℝ × Space × Space
local notation "J" => japaneseBracket
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ

/-- The cutoffs of the simultaneous test: `Φ = ψ²` in `n_j / N`, `cut = χ²` in `(k - n_j) / w_j`, and
a cutoff in the position. -/
structure VanishCloseBandSumProfile (K : Set Space) (Φ cut : ℝ → ℝ) (η : Space → ℝ) : Prop where
  weight_smooth : ContDiff ℝ ∞ Φ
  weight_zero : ∀ u ≥ narrowWindowB, Φ u = 0
  weight_mem : ∀ u, Φ u ∈ Icc (0 : ℝ) 1
  cut_smooth : ContDiff ℝ ∞ cut
  cut_zero : ∀ u, 3 ≤ |u| → cut u = 0
  cut_nonneg : ∀ u, 0 ≤ cut u
  position_smooth : ContDiff ℝ ∞ η
  position_compact : HasCompactSupport η
  position_zero : ∀ y ∉ K, η y = 0
  position_nonneg : ∀ y, 0 ≤ η y

/-- The three entries of a symmetric matrix. -/
@[expose] def vanishCloseBandSumEntry : Fin 3 → Fin 2 × Fin 2 := ![(0, 0), (1, 1), (0, 1)]

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)

/-- The entries of the rate `G_*` of the simultaneous test along the Hill flow. -/
@[expose] def bandSumNarrowRate {n : ℕ → ℝ} (hn : Tendsto n atTop atTop) {α : ℝ} (hα : 0 < α) (J₀ : ℕ)
    (w : ℕ → ℝ) (V : ℝ → ℝ) (A : ℕ → ℝ → ℝ → Mat) (θ₀ : ℕ → ℝ) (Φ cut : ℝ → ℝ) (η : Space → ℝ)
    (i : Fin 3) : ℕ → PT → ℝ :=
  S.bandSumGap hn hα J₀ w Φ 0 5 cut (fun j u θ ↦ hillFormCovariantDerivative V (A j u) u θ
    (vanishCloseBandSumEntry i).1 (vanishCloseBandSumEntry i).2) θ₀ (fun _ _ p ↦ η p.2.1)

variable {S}

/-- Sums over gaps vanish where their factors vanish. -/
theorem bandSumGap_eq_zero {n : ℕ → ℝ} (hn : Tendsto n atTop atTop) {α : ℝ} (hα : 0 < α) (J₀ : ℕ)
    (w : ℕ → ℝ) (Φ : ℝ → ℝ) (r q : ℕ) (cut : ℝ → ℝ) (T : ℕ → ℝ → ℝ → ℝ) (θ₀ : ℕ → ℝ)
    {R : ℕ → ℕ → PT → ℝ} {m : ℕ} {p : PT} (h : ∀ j, R m j p = 0) :
    S.bandSumGap hn hα J₀ w Φ r q cut T θ₀ R m p = 0 :=
  Finset.sum_eq_zero fun j _ ↦ by
    change _ * (_ * (R m j p * _)) = 0
    rw [h j, zero_mul, mul_zero, mul_zero]

namespace VanishCloseBandSumCoefficients

variable {K : Set Space} {D κ K₀ : ℝ} (hS : S.VanishCloseBandSumCoefficients K D κ K₀)
  {V : ℝ → ℝ} {n w : ℕ → ℝ} {A : ℕ → ℝ → ℝ → Mat} {α c : ℝ} {J₀ : ℕ} {c' C' : ℝ}
  (hA : VanishCloseBandSumForms V n w A α c J₀ c' C') {θ₀ : ℕ → ℝ}
  (hθ : ∀ m t, S.rapidPotential (S.σ m) t = V (S.bandSumAngle θ₀ m t)) {Φ cut : ℝ → ℝ} {η : Space → ℝ}
  (hP : VanishCloseBandSumProfile K Φ cut η)

include hS

/-- A sum over gaps vanishes at low scaled frequencies, because its magnitudes are at least one. -/
theorem exists_gap_low : ∃ b₀ > (0 : ℝ), ∀ {n w : ℕ → ℝ} {α c : ℝ} {J₀ : ℕ}
    (hW : VanishCloseBandSumWindows n w α c J₀) (Φ : ℝ → ℝ) (r q : ℕ) (cut : ℝ → ℝ)
    (T : ℕ → ℝ → ℝ → ℝ) (θ₀ : ℕ → ℝ) (R : ℕ → ℕ → PT → ℝ), (∀ u, 3 ≤ |u| → cut u = 0) →
      ∀ m t y ξ, S.bandScale m t * J ξ < b₀ →
        S.bandSumGap hW.tendsto hW.strip_pos J₀ w Φ r q cut T θ₀ R m (t, y, ξ) = 0 := by
  obtain ⟨B, hB, hj⟩ := hS.exists_symbol_jets
  refine ⟨(B + 1)⁻¹, by positivity, fun {n w α c J₀} hW Φ r q cut T θ₀ R hcut m t y ξ h ↦ ?_⟩
  by_contra hne
  obtain ⟨j, hj', hx⟩ := exists_strip_of_vanishCloseGapSum_ne_zero hcut hW.width_pos hne
  have h₁ := hW.high j (mem_scaledNarrowWindowActive.mp hj').1
  have hw := hW.width_pos j
  have hk : 1 < S.bandSumMagnitude m (t, y, ξ) := by linarith only [(abs_lt.mp hx).1, h₁, hw]
  rw [bandSumMagnitude_eq] at hk
  have hr := (le_abs_self _).trans ((hj m t).1.abs_le y ξ)
  rw [Real.rpow_one] at hr
  have hH := S.bandScale_pos m t
  have hJ := japaneseBracket_pos ξ
  have h₂ : S.bandScale m t * S.bandSumRoot m (t, y, ξ) ≤ (B + 1) * (S.bandScale m t * J ξ) := by
    refine (mul_le_mul_of_nonneg_left hr hH.le).trans ?_
    have := mul_nonneg hH.le hJ.le
    linarith only [this]
  have h₃ : (B + 1) * (S.bandScale m t * J ξ) < 1 := by
    rw [lt_inv_comm₀ (mul_pos hH hJ) (by positivity)] at h
    rwa [← lt_div_iff₀ (mul_pos hH hJ), one_div]
  exact (hk.trans_le (h₂.trans h₃.le)).false

include hA hP

/-- The entries of the test with one factor `H`, and of its slow terms. -/
private theorem regular_test (i : Fin 3) :
    let T := fun j u θ ↦ A j u θ (vanishCloseBandSumEntry i).1 (vanishCloseBandSumEntry i).2
    S.VanishCloseBandSumRegular (-(24 / 25)) (fun m p ↦ S.bandScale m p.1 *
      S.bandSumGap hA.tendsto hA.strip_pos J₀ w Φ 0 5 cut T θ₀ (fun _ _ p ↦ η p.2.1) m p) ∧
    S.VanishCloseBandSumRegular (-(24 / 25)) (fun m p ↦ S.bandScale m p.1 *
      S.bandSumGapSlow hA.tendsto hA.strip_pos J₀ w Φ 5 cut T θ₀ η m p) := by
  intro T
  have hα := hA.strip_pos
  have hδ := hS.damping_pos
  have hW := hA.toVanishCloseBandSumWindows
  have hTs (j : ℕ) (hj : j ≥ J₀) (θ u : ℝ) (hu : u ∈ Ioo (n j - 4 * w j) (n j + 4 * w j)) :
      ContDiffAt ℝ ∞ (fun p : ℝ × ℝ ↦ T j p.1 p.2) (u, θ) :=
    hA.contDiffAt_entry j _ _ (hA.strip_pos' hj hu) θ
  have hTj (θ : ℝ) (j : ℕ) (hj : j ≥ J₀) (u : ℝ) (hu : u ∈ Ioo (n j - 4 * w j) (n j + 4 * w j))
      (r : ℕ) (hr : r ≤ 30) : ‖iteratedDeriv r (fun v ↦ T j v θ) u‖ ≤ C' * (1 + n j) ^ 0 :=
    hA.entry_jets _ _ θ j hj u hu r hr
  have hη : S.VanishCloseBandSumFactor α J₀ (fun _ _ p ↦ η p.2.1) :=
    .position hα hP.position_smooth hP.position_compact
  have hηr : S.VanishCloseBandSumFactor α J₀ (S.bandSumRateFactor η) :=
    hη.mul hα ((hS.factor_magnitude hα).mul hα (hS.factor_logRate hα))
  have hΦ (u : ℝ) (_ : u ≥ 0) : |Φ u| ≤ 1 := by
    rw [abs_of_nonneg (hP.weight_mem u).1]
    exact (hP.weight_mem u).2
  let Ψ (u : ℝ) : ℝ := -(δ / α) * (u * deriv Φ u)
  have hdΦ : ContDiff ℝ ∞ (deriv Φ) := (contDiff_infty_iff_deriv.mp hP.weight_smooth).2
  have hΨ : ContDiff ℝ ∞ Ψ := contDiff_const.mul (contDiff_id.mul hdΦ)
  have hΨ₀ (u : ℝ) (hu : u ≥ narrowWindowB) : Ψ u = 0 := by
    simp only [Ψ, deriv_eq_zero_of_eq_zero_Ici hP.weight_smooth hP.weight_zero hu, mul_zero]
  obtain ⟨CΨ, hCΨ⟩ : ∃ C, ∀ u ≥ 0, |Ψ u| ≤ C := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hΨ.continuous.continuousOn (s := Icc 0 narrowWindowB))
    refine ⟨max C 0, fun u hu ↦ ?_⟩
    by_cases h : u ≤ narrowWindowB
    · exact (hC u ⟨hu, h⟩).trans (le_max_left _ _)
    · rw [hΨ₀ u (not_le.mp h).le, abs_zero]
      exact le_max_right _ _
  have hcut' : ContDiff ℝ ∞ (deriv cut) := (contDiff_infty_iff_deriv.mp hP.cut_smooth).2
  have hcut₀ (u : ℝ) (hu : 3 ≤ |u|) : deriv cut u = 0 :=
    deriv_eq_zero_of_three_le_abs hP.cut_smooth hP.cut_zero hu
  have h₁ := (hS.regular_gap hδ hW hP.weight_smooth hP.weight_zero hΦ 0 (q := 5) (by norm_num)
    hP.cut_smooth hP.cut_zero hA.bound_pos hTs hTj θ₀ hη).2
  have h₂ := (hS.regular_gap hδ hW hΨ hΨ₀ hCΨ 1 (q := 5) (by norm_num)
    hP.cut_smooth hP.cut_zero hA.bound_pos hTs hTj θ₀ hη).2
  have h₃ := (hS.regular_gap hδ hW hP.weight_smooth hP.weight_zero hΦ 0 (q := 6) (by norm_num)
    hcut' hcut₀ hA.bound_pos hTs hTj θ₀ hηr).2
  have h₄ := (hS.regular_gap hδ hW hP.weight_smooth hP.weight_zero hΦ 0 (q := 5) (by norm_num)
    hP.cut_smooth hP.cut_zero hA.bound_pos
    (T := fun j u θ ↦ deriv (fun v ↦ T j v θ) u)
    (fun j hj θ u hu ↦ hA.contDiffAt_frequency j _ _ (hA.strip_pos' hj hu) θ)
    (fun θ j hj u hu r hr ↦ hA.frequency_jets _ _ θ j hj u hu r hr) θ₀ hηr).2
  refine ⟨h₁, (((h₁.const_mul (-δ)).add h₂).add (h₃.add h₄)).congr fun m t _ x ↦ ?_⟩
  simp only [bandSumGapSlow]
  ring

/-- The entries of the rate of the test are symbols of order `1 / 50`. -/
theorem regular_narrowRate (i : Fin 3) : S.VanishCloseBandSumRegular (1 / 50)
    (S.bandSumNarrowRate hA.tendsto hA.strip_pos J₀ w V A θ₀ Φ cut η i) :=
  (hS.regular_gap hS.damping_pos hA.toVanishCloseBandSumWindows hP.weight_smooth hP.weight_zero
    (CΦ := 1) (fun u _ ↦ by
      rw [abs_of_nonneg (hP.weight_mem u).1]
      exact (hP.weight_mem u).2) 0 (q := 5) (by norm_num) hP.cut_smooth hP.cut_zero hA.bound_pos
    (fun j hj θ _ hu ↦ hA.contDiffAt_rate j _ _ (hA.strip_pos' hj hu) θ)
    (fun θ j hj u hu r hr ↦ hA.rate_payload_jets _ _ θ j hj u hu r hr) θ₀
    (.position hA.strip_pos hP.position_smooth hP.position_compact)).1

include hθ

/-- Section 8.9, proof of Lemma 8.14: the form of the state of the failure sequence with the rate of
the simultaneous test tends to zero. The hypotheses are the bounds of the coefficients, the forms of
Theorem 4 for the potential `V`, the cutoffs, and that the rapid potential of the members is `V` at
the rapid phase, up to a constant depending on the member. -/
theorem tendsto_narrow_rate {χ : ℕ → ℝ → ℝ} {ζ : Space → ℝ} {ρ : ℕ → ℝ}
    (hχ : S.VanishCloseBandSumCutoffs χ ζ ρ) :
    let G := S.bandSumNarrowRate hA.tendsto hA.strip_pos J₀ w V A θ₀ Φ cut η
    Tendsto (fun m ↦ S.bandSumForm m (S.bandSumCut χ ζ ρ (G 0) m) (S.bandSumCut χ ζ ρ (G 1) m)
      (S.bandSumCut χ ζ ρ (G 2) m)) atTop (𝓝 0) := by
  intro G
  let T (i : Fin 3) (j : ℕ) (u θ : ℝ) : ℝ :=
    A j u θ (vanishCloseBandSumEntry i).1 (vanishCloseBandSumEntry i).2
  let gap (T : ℕ → ℝ → ℝ → ℝ) : ℕ → PT → ℝ :=
    S.bandSumGap hA.tendsto hA.strip_pos J₀ w Φ 0 5 cut T θ₀ (fun _ _ p ↦ η p.2.1)
  obtain ⟨b₀, hb₀, hlow⟩ := hS.exists_gap_low
  have hreg (i : Fin 3) := hS.regular_test hA (θ₀ := θ₀) hP i
  have hη₀ {y : Space} (hy : y ∉ K) : η y = 0 := hP.position_zero y hy
  have hgap₀ (T : ℕ → ℝ → ℝ → ℝ) (m : ℕ) (t : ℝ) (y ξ : Space) (hy : y ∉ K) :
      gap T m (t, y, ξ) = 0 := bandSumGap_eq_zero _ _ _ _ _ _ _ _ _ _ fun _ ↦ hη₀ hy
  -- one term of the generator against a sum over gaps
  have hmag (m : ℕ) (t : ℝ) (x : Space × Space) :
      S.bandSumFrequency m (t, x) * S.bandScale m t = S.bandSumMagnitude m (t, x) +
        V (S.bandSumAngle θ₀ m t) / S.bandSumMagnitude m (t, x) := by
    have h₁ := (hS.root_pos m (t, x)).ne'
    have h₂ := (S.bandScale_pos m t).ne'
    rw [bandSumFrequency, bandSumMagnitude_eq, ← hθ]
    field_simp
  have hsum (m : ℕ) (t : ℝ) (x : Space × Space) (T₁ T₂ T₃ T₄ : ℕ → ℝ → ℝ → ℝ) (r s : ℝ)
      (h : ∀ j, T₁ j (S.bandSumMagnitude m (t, x)) (S.bandSumAngle θ₀ m t) =
        T₂ j (S.bandSumMagnitude m (t, x)) (S.bandSumAngle θ₀ m t) +
          r * T₃ j (S.bandSumMagnitude m (t, x)) (S.bandSumAngle θ₀ m t) +
            s * T₄ j (S.bandSumMagnitude m (t, x)) (S.bandSumAngle θ₀ m t)) :
      gap T₁ m (t, x) = gap T₂ m (t, x) + r * gap T₃ m (t, x) + s * gap T₄ m (t, x) := by
    simp only [gap, bandSumGap, vanishCloseGapSum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [h j]
    ring
  have htime (i : Fin 3) (m : ℕ) (t : ℝ) (ht : S.bandScale m t < Real.exp (-1)) (x : Space × Space) :=
    hS.time_gap hA.toVanishCloseBandSumWindows hP.weight_smooth hP.weight_zero 5 hP.cut_smooth
      hP.cut_zero (T := T i) (fun j hj θ u hu ↦ hA.contDiffAt_entry j _ _ (hA.strip_pos' hj hu) θ)
      θ₀ η ht x ((hreg i).1.smooth m t ht x)
  have hrate (m : ℕ) (t : ℝ) (x : Space × Space) (j : ℕ) :=
    hA.rate_entries j (hS.magnitude_pos m (t, x)) (S.bandSumAngle θ₀ m t)
  refine hS.tendsto_form_of_rate (s := -(24 / 25)) (s' := 1 / 50) (r := -(24 / 25))
    ⟨by norm_num, by norm_num⟩ (by norm_num)
    (E := fun i m p ↦ S.bandScale m p.1 * gap (T i) m p) (R := G)
    (L := fun i m p ↦ S.bandScale m p.1 *
      S.bandSumGapSlow hA.tendsto hA.strip_pos J₀ w Φ 5 cut (T i) θ₀ η m p)
    (fun i ↦ (hreg i).1) (fun i ↦ hS.regular_narrowRate hA hP i) (fun i ↦ (hreg i).2)
    (fun i m t y ξ hy ↦ by rw [hgap₀ _ m t y ξ hy, mul_zero])
    (fun i m t y ξ hy ↦ hgap₀ _ m t y ξ hy) (fun i m t y ξ hy ↦ ?_) hb₀
    (fun i m t y ξ h ↦ ?_) (fun m t ht x ↦ ?_) (fun m t ht x ↦ ?_) (fun m t ht x ↦ ?_) hχ
  · have hr (j : ℕ) : S.bandSumRateFactor η m j (t, y, ξ) = 0 := by
      simp only [bandSumRateFactor, hη₀ hy, zero_mul]
    simp only [bandSumGapSlow]
    rw [bandSumGap_eq_zero _ _ _ _ _ _ _ _ _ _ fun _ ↦ hη₀ hy,
      bandSumGap_eq_zero _ _ _ _ _ _ _ _ _ _ fun _ ↦ hη₀ hy,
      bandSumGap_eq_zero _ _ _ _ _ _ _ _ _ _ hr, bandSumGap_eq_zero _ _ _ _ _ _ _ _ _ _ hr]
    ring
  · have h' := hlow hA.toVanishCloseBandSumWindows Φ 0 5 cut (T i) θ₀ (fun _ _ p ↦ η p.2.1)
      hP.cut_zero m t y ξ h
    change S.bandScale m t * _ = 0
    rw [show gap (T i) m (t, y, ξ) = 0 from h', mul_zero]
  · rw [htime 0 m t ht x]
    refine congrArg (· + _) ?_
    refine (hsum m t x _ (fun j u θ ↦ hillFormCovariantDerivative V (A j u) u θ 0 0) (T 2) (T 2)
      (2 * (S.bandSumFrequency m (t, x) * S.bandScale m t)) 0 fun j ↦ ?_).trans ?_
    · have h := (hrate m t x j).1
      rw [hmag]
      change deriv (fun s ↦ A j _ s 0 0) _ = _ + _ * A j _ _ 0 1 + 0 * A j _ _ 0 1
      rw [h]
      ring
    · change _ + _ + _ =
        gap (fun j u θ ↦ hillFormCovariantDerivative V (A j u) u θ 0 0) m (t, x) + _
      ring
  · rw [htime 1 m t ht x]
    refine congrArg (· + _) ?_
    refine (hsum m t x _ (fun j u θ ↦ hillFormCovariantDerivative V (A j u) u θ 1 1) (T 2) (T 2)
      (-2 * S.bandSumMagnitude m (t, x)) 0 fun j ↦ ?_).trans ?_
    · have h := (hrate m t x j).2.1
      change deriv (fun s ↦ A j _ s 1 1) _ = _ + _ * A j _ _ 0 1 + 0 * A j _ _ 0 1
      rw [h]
      ring
    · rw [bandSumMagnitude_eq]
      change _ + _ + _ =
        gap (fun j u θ ↦ hillFormCovariantDerivative V (A j u) u θ 1 1) m (t, x) + _
      ring
  · rw [htime 2 m t ht x]
    refine congrArg (· + _) ?_
    refine (hsum m t x _ (fun j u θ ↦ hillFormCovariantDerivative V (A j u) u θ 0 1) (T 0) (T 1)
      (-S.bandSumMagnitude m (t, x)) (S.bandSumFrequency m (t, x) * S.bandScale m t) fun j ↦ ?_).trans ?_
    · have h := (hrate m t x j).2.2.1
      rw [hmag]
      change deriv (fun s ↦ A j _ s 0 1) _ = _ + _ * A j _ _ 0 0 + _ * A j _ _ 1 1
      rw [h]
      ring
    · rw [bandSumMagnitude_eq]
      change _ + _ + _ =
        gap (fun j u θ ↦ hillFormCovariantDerivative V (A j u) u θ 0 1) m (t, x) + _
      ring

end VanishCloseBandSumCoefficients
end GraphJoinFailureSequence
end NLW
