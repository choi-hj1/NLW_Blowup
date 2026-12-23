module

public import NLW.Acoustic.VanishCloseBandSumFactors
public import NLW.Acoustic.GraphJoinActualProbes
public import NLW.Scalar.LogBandTransport

import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.VanishCloseBandSumGapSymbol
import all NLW.Scalar.NarrowGapSymbolJets
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The weights of the bands

Section 8.9, (8.33): the test function is a sum over the bands `j ≥ J` with the weights `χ₀ (n_j /
N) ω_j (k)`, `ω_j = χ_j⁺ - χ_(j+1)⁺`, where `χ_j⁺` is a step of width `w_j` at the gap `n_j`. The
weights are nonnegative with sum at most one, and have derivatives bounded by `H^(-1/100)`. Here the
`n_j` are the centers `k_j` of the paper, `H` is the scale `h`, and `N` stands for `|log h| / a_p`.

* `VanishCloseBandSumForms.weight_mem`, `VanishCloseBandSumForms.sum_weight_le`: the size.
* `VanishCloseBandSumForms.card_active_le`: the number of bands.
* `GraphJoinFailureSequence.bandSumWeight`: the weights on the members.
* `VanishCloseBandSumCoefficients.weight_raw`: their derivatives in the rescaled covector.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "PT" => ℝ × Space × Space
local notation "Raw" => Space × (Fin 3 → ℝ)
local notation "Mat" => Matrix (Fin 2) (Fin 2) ℝ
local notation "ω" => logBandWeight graphJoinBandStep

namespace VanishCloseBandSumForms

variable {V : ℝ → ℝ} {n w : ℕ → ℝ} {A : ℕ → ℝ → ℝ → Mat} {a c : ℝ} {J₀ : ℕ} {c' C' : ℝ}
  (hA : VanishCloseBandSumForms V n w A a c J₀ c' C')

include hA

/-- Consecutive intervals of radius `4 w` are ordered. -/
theorem gap_order (j : ℕ) : n j + 4 * w j < n (j + 1) - 4 * w (j + 1) := by
  have h₁ := hA.width_pos j
  have h₂ := hA.width_pos (j + 1)
  have hn := hA.center_strictMono (Nat.lt_succ_self j)
  by_contra! h
  let u := max (n j) (n (j + 1) - 4 * w (j + 1))
  have hu : u ∈ Icc (n j - 4 * w j) (n j + 4 * w j) := by
    refine ⟨(by linarith only [h₁] : n j - 4 * w j ≤ n j).trans (le_max_left _ _), max_le ?_ h⟩
    linarith only [h₁]
  have hu' : u ∈ Icc (n (j + 1) - 4 * w (j + 1)) (n (j + 1) + 4 * w (j + 1)) := by
    refine ⟨le_max_right _ _, max_le ?_ ?_⟩
    · change n j < n (j + 1) at hn
      linarith only [hn, h₂]
    · linarith only [h₂]
  exact Set.disjoint_left.mp (hA.disjoint (Nat.ne_of_lt (Nat.lt_succ_self j))) hu hu'

/-- The weights lie between zero and one, and vanish off the band. -/
theorem weight_mem (j : ℕ) (k : ℝ) : ω n w j k ∈ Icc (0 : ℝ) 1 ∧
    (ω n w j k ≠ 0 → n j - w j < k ∧ k < n (j + 1) + w (j + 1)) := by
  obtain ⟨-, hm, hl, hr, -⟩ := graph_join_band_step_spec
  have h₁ := hA.width_pos j
  have h₂ := hA.width_pos (j + 1)
  have ho := hA.gap_order j
  refine ⟨⟨?_, ?_⟩, fun h ↦ ⟨?_, ?_⟩⟩
  · rcases le_or_gt (n j + w j) k with hk | hk
    · have h : graphJoinBandStep ((k - n j) / w j) = 1 := hr _ ((le_div_iff₀ h₁).mpr
        (by linarith only [hk]))
      rw [logBandWeight, h]
      exact sub_nonneg.mpr (hm _).2
    · have h : graphJoinBandStep ((k - n (j + 1)) / w (j + 1)) = 0 := hl _ ((div_le_iff₀ h₂).mpr
        (by linarith only [hk, ho, h₁, h₂]))
      rw [logBandWeight, h, sub_zero]
      exact (hm _).1
  · exact (sub_le_self _ (hm _).1).trans (hm _).2
  · by_contra! hk
    refine h ?_
    have h₃ : graphJoinBandStep ((k - n j) / w j) = 0 := hl _ ((div_le_iff₀ h₁).mpr
      (by linarith only [hk]))
    have h₄ : graphJoinBandStep ((k - n (j + 1)) / w (j + 1)) = 0 := hl _ ((div_le_iff₀ h₂).mpr
      (by linarith only [hk, ho, h₁, h₂]))
    rw [logBandWeight, h₃, h₄, sub_zero]
  · by_contra! hk
    refine h ?_
    have h₃ : graphJoinBandStep ((k - n j) / w j) = 1 := hr _ ((le_div_iff₀ h₁).mpr
      (by linarith only [hk, ho, h₁, h₂]))
    have h₄ : graphJoinBandStep ((k - n (j + 1)) / w (j + 1)) = 1 := hr _ ((le_div_iff₀ h₂).mpr
      (by linarith only [hk]))
    rw [logBandWeight, h₃, h₄, sub_self]

/-- The sum of the weights over any finite set of bands is at most one. -/
theorem sum_weight_le (s : Finset ℕ) (k : ℝ) : ∑ j ∈ s, ω n w j k ≤ 1 := by
  obtain ⟨-, hm, -, -, -⟩ := graph_join_band_step_spec
  obtain ⟨M, hM⟩ := s.exists_nat_subset_range
  refine (Finset.sum_le_sum_of_subset_of_nonneg hM fun j _ _ ↦ (hA.weight_mem j k).1.1).trans ?_
  have h := Finset.sum_range_sub' (fun j ↦ graphJoinBandStep ((k - n j) / w j)) M
  refine (le_of_eq h).trans ((sub_le_self _ (hm _).1).trans (hm _).2)

/-- The centers grow at least linearly. -/
theorem center_ge (j : ℕ) : 2 / 3 * (j : ℝ) ≤ n j := by
  induction j with
  | zero => simpa using hA.center_nonneg 0
  | succ j ih =>
    have h := hA.center_spacing j
    push_cast
    linarith only [ih, h]

/-- The number of active bands is at most a multiple of the length of the window. -/
theorem card_active_le {H : ℝ} (hH : 0 < H) (hH₁ : H ≤ 1) (J : ℕ) :
    ((scaledNarrowWindowActive n hA.tendsto hA.strip_pos J H).card : ℝ) ≤
      2 * (1 + Real.log (1 / H) / a) := by
  let N := Real.log (1 / H) / a
  have hN : 0 ≤ N :=
    div_nonneg (Real.log_nonneg ((le_div_iff₀ hH).2 (by simpa))) hA.strip_pos.le
  have hsub : scaledNarrowWindowActive n hA.tendsto hA.strip_pos J H ⊆
      Finset.range (⌊2 * N⌋₊ + 1) := by
    intro j hj
    have hjN : n j ≤ narrowWindowB * N := (mem_scaledNarrowWindowActive.mp hj).2
    have h₁ := hA.center_ge j
    have hb : narrowWindowB * N ≤ N := mul_le_of_le_one_left hN (by norm_num [narrowWindowB])
    refine Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_))
    linarith only [hjN, h₁, hb, hN]
  have h := Finset.card_le_card hsub
  rw [Finset.card_range] at h
  have h₂ := Nat.floor_le (by positivity : 0 ≤ 2 * N)
  have h₃ : ((scaledNarrowWindowActive n hA.tendsto hA.strip_pos J H).card : ℝ) ≤ ⌊2 * N⌋₊ + 1 := by
    exact_mod_cast h
  change _ ≤ 2 * (1 + N)
  linarith only [h₂, h₃]

end VanishCloseBandSumForms

/-- A combination of a profile at two consecutive gaps. The weights `ω_j` are the case of the step with
coefficients one, and their derivatives are the case of the derivative of the step. -/
@[expose] def vanishCloseStepPair (n w a b : ℕ → ℝ) (G : ℝ → ℝ) (j : ℕ) (k : ℝ) : ℝ :=
  a j * G ((k - n j) / w j) - b j * G ((k - n (j + 1)) / w (j + 1))

/-- Admissible pairs of profiles: smooth with bounded derivatives, coefficients at most a multiple of
`(1 + n) / w` at each gap, and zero off the band, for the bands from `J` on. -/
structure VanishCloseBandSumPair (n w a b : ℕ → ℝ) (J : ℕ) (G : ℝ → ℝ) (E : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ G
  nonneg : 0 ≤ E
  jets : ∀ r ≤ 30, ∀ u, ‖iteratedDeriv r G u‖ ≤ E
  left : ∀ j ≥ J, |a j| ≤ E * ((1 + n j) * (w j)⁻¹)
  right : ∀ j ≥ J, |b j| ≤ E * ((1 + n (j + 1)) * (w (j + 1))⁻¹)
  support : ∀ j ≥ J, ∀ k, vanishCloseStepPair n w a b G j k ≠ 0 →
    n j - w j < k ∧ k < n (j + 1) + w (j + 1)

/-- The cutoffs `φ` in `n_j / N` for the band sums: zero from `b_* / 5` on. -/
structure VanishCloseBandSumTop (Φ : ℝ → ℝ) (C : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ Φ
  zero : ∀ u ≥ narrowWindowB / 5, Φ u = 0
  bound : ∀ u ≥ 0, |Φ u| ≤ C

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)

/-- The weight `Φ (n_j / N) N^(-r) ψ_j (k)` of the band `j` on a member. -/
@[expose] def bandSumWeight (n : ℕ → ℝ) (α : ℝ) (Φ : ℝ → ℝ) (r : ℕ) (ψ : ℕ → ℝ → ℝ) (j m : ℕ)
    (p : PT) : ℝ :=
  Φ (n j / S.bandSumLength α m p.1) * (S.bandSumLength α m p.1)⁻¹ ^ r * ψ j (S.bandSumMagnitude m p)

variable {S}

namespace VanishCloseBandSumCoefficients

variable {K : Set Space} {D κ K₀ : ℝ} (hS : S.VanishCloseBandSumCoefficients K D κ K₀)
  {V : ℝ → ℝ} {n w : ℕ → ℝ} {A : ℕ → ℝ → ℝ → Mat} {α c : ℝ} {J₀ : ℕ} {c' C' : ℝ}
  (hA : VanishCloseBandSumForms V n w A α c J₀ c' C')

include hS hA

/-- (8.33): the weights of the bands, multiplied by `1 + N`, are functions of the position and the
rescaled covector with derivatives of order at most thirty bounded by `L H^(-1/100)`, uniformly in
the band. They live at magnitudes between `1` and `6 b_* N + 3`, with `b_* = 10 l₀`. The statement
is for any admissible pair of profiles in place of the step. -/
theorem weight_raw {Φ : ℝ → ℝ} {CΦ : ℝ} (hΦ : VanishCloseBandSumTop Φ CΦ) (r : ℕ) {J : ℕ}
    (hJ : J₀ ≤ J) (hratio : ∀ j ≥ J, n (j + 1) ≤ 2 * n j) {a b : ℕ → ℝ} {G : ℝ → ℝ} {E : ℝ}
    (hP : VanishCloseBandSumPair n w a b J G E) :
    let ψ := vanishCloseStepPair n w a b G
    ∃ L > (0 : ℝ), ∀ j ≥ J, S.VanishCloseBandSumRaw 30 L
      (fun m p ↦ (1 + S.bandSumLength α m p.1) * S.bandSumWeight n α Φ r ψ j m p) ∧
      ∀ m t, S.bandScale m t < Real.exp (-1) → ∀ x, S.bandSumWeight n α Φ r ψ j m (t, x) ≠ 0 →
        1 ≤ S.bandSumMagnitude m (t, x) ∧
          S.bandSumMagnitude m (t, x) ≤ 3 * (2 * narrowWindowB * S.bandSumLength α m t + 1) := by
  intro ψ
  classical
  have hα := hA.strip_pos
  have hCΦ : 0 ≤ CΦ := (abs_nonneg _).trans (hΦ.bound 0 le_rfl)
  have hFs := hP.smooth
  have hE := hP.nonneg
  have hFj := hP.jets
  obtain ⟨D₁, hD₁, hfreq⟩ := narrowGapFrequency_jet_le
    (b := fun p : ℕ × ℝ ↦ S.bandMetric p.1 p.2) hS.const_pos hS.elliptic_pos
    (fun p i j ↦ (hS.contDiff_bandMetric p.1 p.2 i j).of_le (by simp))
    (fun p i j r hr y ↦ hS.metric_slice_jets p.1 p.2 i j r hr y)
    (fun p y z ↦ hS.bandMetric_elliptic p.1 p.2 y z)
  obtain ⟨C, hC, hbudget⟩ := narrow_log_pow_mul_inv_width_le (2 + 30) (1 + 30) (by norm_num)
    hA.tendsto hα hA.const_pos hA.width
  let D₂ := 3 * D₁
  have hD₂ : 1 ≤ D₂ := by simp only [D₂]; linarith only [hD₁]
  let Fc : ℝ := ((30 : ℕ).factorial : ℝ)
  have hFc : 0 < Fc := Nat.cast_pos.mpr (Nat.factorial_pos 30)
  let L := (CΦ + 1) * α ^ r * ((E + 1) * (Fc * (E + 1) * D₂ ^ 30) * (2 * C))
  have hb₀ : 0 ≤ narrowWindowB := by norm_num [narrowWindowB]
  have hb₁ : narrowWindowB ≤ 1 := by norm_num [narrowWindowB]
  -- the two gaps at a band with nonzero cutoff are active
  have hact {j : ℕ} (hj : J ≤ j) {m : ℕ} {t : ℝ} (ht : S.bandScale m t < Real.exp (-1))
      (h : Φ (n j / S.bandSumLength α m t) ≠ 0) :
      j ∈ scaledNarrowWindowActive n hA.tendsto hα J₀ (S.bandScale m t) ∧
        j + 1 ∈ scaledNarrowWindowActive n hA.tendsto hα J₀ (S.bandScale m t) := by
    have hN := (bandSumLength_inv_lt hα ht).1
    have h₁ : n j < narrowWindowB / 5 * S.bandSumLength α m t := by
      rw [← div_lt_iff₀ hN]
      exact lt_of_not_ge fun hu ↦ h (hΦ.zero _ hu)
    have h₂ := hratio j hj
    have h₃ : 0 ≤ narrowWindowB * S.bandSumLength α m t := mul_nonneg hb₀ hN.le
    refine ⟨mem_scaledNarrowWindowActive.mpr ⟨hJ.trans hj, ?_⟩,
      mem_scaledNarrowWindowActive.mpr ⟨(hJ.trans hj).trans (Nat.le_succ j), ?_⟩⟩
    · change n j ≤ narrowWindowB * S.bandSumLength α m t
      linarith only [h₁, h₃]
    · change n (j + 1) ≤ narrowWindowB * S.bandSumLength α m t
      linarith only [h₁, h₂, h₃]
  have hregion (j : ℕ) (hj : j ≥ J) (m : ℕ) (t : ℝ) (ht : S.bandScale m t < Real.exp (-1)) (k : ℝ)
      (hΦj : Φ (n j / S.bandSumLength α m t) ≠ 0) (hk : ψ j k ≠ 0) :
      1 < k ∧ k < 3 * (2 * narrowWindowB * S.bandSumLength α m t + 1) := by
    obtain ⟨h₁, h₂⟩ := hP.support j hj k hk
    obtain ⟨ha₁, ha₂⟩ := hact hj ht hΦj
    have hh := hA.high j (hJ.trans hj)
    have hw := hA.width_pos j
    have hw' := hA.width_le (j + 1) ((hJ.trans hj).trans (Nat.le_succ j))
    have h₃ : n (j + 1) ≤ narrowWindowB * S.bandSumLength α m t :=
      (mem_scaledNarrowWindowActive.mp ha₂).2
    have h₄ : 0 ≤ narrowWindowB * S.bandSumLength α m t :=
      mul_nonneg hb₀ (bandSumLength_inv_lt hα ht).1.le
    exact ⟨by linarith only [h₁, hh, hw], by linarith only [h₂, h₃, hw', h₄]⟩
  refine ⟨L, by positivity, fun j hj ↦ ⟨fun m t ht ↦ ?_, fun m t ht x hx ↦ ?_⟩⟩
  swap
  · have h₁ : Φ (n j / S.bandSumLength α m t) ≠ 0 := fun h ↦ hx (by
      change Φ (n j / S.bandSumLength α m t) * _ * _ = 0
      rw [h, zero_mul, zero_mul])
    obtain ⟨h₂, h₃⟩ := hregion j hj m t ht _ h₁ (right_ne_zero_of_mul hx)
    exact ⟨h₂.le, h₃.le⟩
  have hH := S.bandScale_pos m t
  have hexp : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hH₁ : S.bandScale m t ≤ 1 := ht.le.trans hexp
  obtain ⟨hN, hNi⟩ := bandSumLength_inv_lt hα ht
  let W := 1 + S.bandSumLength α m t
  have hW : 1 ≤ W := le_add_of_nonneg_right hN.le
  let k (x : Raw) := narrowGapFrequency (S.bandMetric m t) (S.bandScale m t) x.1 x.2
  have hk : ContDiff ℝ ∞ k := contDiff_narrowGapFrequency hH (fun i j ↦ hS.contDiff_bandMetric m t i j)
    (fun y z ↦ (mul_nonneg hS.elliptic_pos.le (sq_nonneg _)).trans (hS.bandMetric_elliptic m t y z))
  let c₀ := W * (Φ (n j / S.bandSumLength α m t) * (S.bandSumLength α m t)⁻¹ ^ r)
  let f (i : ℕ) (x : Raw) : ℝ := G ((k x - n i) / w i)
  have hf (i : ℕ) : ContDiff ℝ ∞ (f i) := hFs.comp ((hk.sub contDiff_const).div_const _)
  let Q (x : Raw) : ℝ := c₀ * (a j * f j x - b j * f (j + 1) x)
  refine ⟨Q, contDiff_const.mul ((contDiff_const.mul (hf j)).sub (contDiff_const.mul (hf (j + 1)))),
    fun x ↦ ?_, fun i hi x ↦ ?_⟩
  · change W * (Φ (n j / S.bandSumLength α m t) * (S.bandSumLength α m t)⁻¹ ^ r) * _ =
      W * (Φ (n j / S.bandSumLength α m t) * (S.bandSumLength α m t)⁻¹ ^ r * _)
    rw [mul_assoc W]
    rfl
  have hpow := Real.rpow_nonneg hH.le (-(1 / 100 : ℝ))
  by_cases hreg : c₀ ≠ 0 ∧ 1 ≤ k x ∧ k x ≤ 3 * (2 * narrowWindowB * S.bandSumLength α m t + 1)
  swap
  · -- the weight vanishes near the point
    have he : Q =ᶠ[𝓝 x] fun _ ↦ 0 := by
      by_cases hc₀ : c₀ = 0
      · exact .of_forall fun y ↦ by simp only [Q, hc₀, zero_mul]
      have hΦj : Φ (n j / S.bandSumLength α m t) ≠ 0 := fun h ↦ hc₀ (by
        simp only [c₀, h, zero_mul, mul_zero])
      have ho : IsOpen {y : Raw | k y < 1 ∨
          3 * (2 * narrowWindowB * S.bandSumLength α m t + 1) < k y} :=
        (isOpen_lt hk.continuous continuous_const).union (isOpen_lt continuous_const hk.continuous)
      have hx : x ∈ {y : Raw | k y < 1 ∨
          3 * (2 * narrowWindowB * S.bandSumLength α m t + 1) < k y} := by
        by_contra hn
        exact hreg ⟨hc₀, not_lt.mp fun h ↦ hn (Or.inl h), not_lt.mp fun h ↦ hn (Or.inr h)⟩
      filter_upwards [ho.mem_nhds hx] with y hy
      by_contra hne
      obtain ⟨h₁, h₂⟩ := hregion j hj m t ht (k y) hΦj (right_ne_zero_of_mul hne)
      rcases hy with hy | hy
      · exact h₁.not_gt hy
      · exact h₂.not_gt hy
    have hz : iteratedFDeriv ℝ i (fun _ : Raw ↦ (0 : ℝ)) x = 0 := by simp
    rw [(he.iteratedFDeriv ℝ i).eq_of_nhds, hz, norm_zero]
    positivity
  obtain ⟨hc₀, hk₁, hk₂⟩ := hreg
  have hΦj : Φ (n j / S.bandSumLength α m t) ≠ 0 := fun h ↦ hc₀ (by
    simp only [c₀, h, zero_mul, mul_zero])
  obtain ⟨ha₁, ha₂⟩ := hact hj ht hΦj
  have hkW : k x ≤ 3 * W := by
    have h₁ : 2 * narrowWindowB * S.bandSumLength α m t ≤ S.bandSumLength α m t :=
      mul_le_of_le_one_left hN.le (by norm_num [narrowWindowB])
    simp only [W]
    linarith only [hk₂, h₁]
  have hkj (l : ℕ) (hl : 1 ≤ l) (hl' : l ≤ 30) : ‖iteratedFDeriv ℝ l k x‖ ≤ (D₂ * W) ^ l := by
    refine (hfreq (m, t) _ hH x hk₁ l hl hl').trans ?_
    have h₁ : D₁ ^ l * k x ≤ D₁ ^ l * (3 * W) ^ l := mul_le_mul_of_nonneg_left
      (hkW.trans (le_self_pow₀ (by linarith only [hW]) (by omega))) (by positivity)
    refine h₁.trans_eq ?_
    simp only [D₂, mul_pow]
    ring
  have hstep (l : ℕ) (hl : l ∈ scaledNarrowWindowActive n hA.tendsto hα J₀ (S.bandScale m t))
      {q : ℝ} (hq : |q| ≤ E * ((1 + n l) * (w l)⁻¹)) :
      W * (|q| * ‖iteratedFDeriv ℝ i (f l) x‖) ≤
        (E + 1) * (Fc * (E + 1) * D₂ ^ 30) * (C * S.bandScale m t ^ (-(1 / 100 : ℝ))) := by
    have hwl := hA.width_pos l
    have hwl₁ := hA.width_le l (mem_scaledNarrowWindowActive.mp hl).1
    have h := norm_iteratedFDeriv_narrow_profile_le (k := k) (g := G) (x := x)
      (n := n l) (r := i) (D := D₂ * W) hwl hwl₁ (hk.contDiffAt.of_le (by simp))
      (hFs.contDiffAt.of_le (by simp)) (C := E + 1)
      (fun u hu ↦ (hFj u (hu.trans hi) _).trans (by linarith only))
      (fun u hu hui ↦ hkj u hu (hui.trans hi))
    have hbase : 1 ≤ D₂ * W / w l := (one_le_div hwl).2
      (hwl₁.trans (one_le_mul_of_one_le_of_one_le hD₂ hW))
    have hfac : (i.factorial : ℝ) ≤ Fc := Nat.cast_le.mpr (Nat.factorial_le hi)
    have h₂ : ‖iteratedFDeriv ℝ i (f l) x‖ ≤ Fc * (E + 1) * (D₂ * W / w l) ^ 30 :=
      h.trans (mul_le_mul (mul_le_mul_of_nonneg_right hfac (by positivity))
        (pow_le_pow_right₀ hbase hi) (by positivity) (by positivity))
    have h₃ := hbudget hH hH₁ hl
    have hq' : |q| ≤ (E + 1) * (W * (w l)⁻¹) := by
      have hnW : n l ≤ S.bandSumLength α m t := (mem_scaledNarrowWindowActive.mp hl).2.trans
        (mul_le_of_le_one_left hN.le hb₁)
      refine hq.trans (mul_le_mul (by linarith only) (mul_le_mul_of_nonneg_right
        (by simp only [W]; linarith only [hnW]) (inv_nonneg.mpr hwl.le)) ?_ (by positivity))
      exact mul_nonneg (add_nonneg zero_le_one (hA.center_nonneg l)) (inv_nonneg.mpr hwl.le)
    calc
      _ ≤ W * ((E + 1) * (W * (w l)⁻¹) * (Fc * (E + 1) * (D₂ * W / w l) ^ 30)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hq' h₂ (norm_nonneg _)
          (mul_nonneg (by positivity) (mul_nonneg (by positivity) (inv_nonneg.mpr hwl.le))))
            (by positivity)
      _ = (E + 1) * (Fc * (E + 1) * D₂ ^ 30) * (W ^ (2 + 30) * (w l)⁻¹ ^ (1 + 30)) := by
        rw [div_eq_mul_inv, mul_pow, mul_pow, pow_add, pow_add]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₃ (by positivity)
  have hd (l : ℕ) := (hf l).contDiffAt (x := x) |>.of_le (by simp : (i : ℕ∞ω) ≤ ∞)
  have he : iteratedFDeriv ℝ i Q x =
      c₀ • (a j • iteratedFDeriv ℝ i (f j) x - b j • iteratedFDeriv ℝ i (f (j + 1)) x) := by
    have e₁ := (hd j).const_smul (a j)
    have e₂ := (hd (j + 1)).const_smul (b j)
    have h₁ : iteratedFDeriv ℝ i (fun y ↦ c₀ • (a j • f j y - b j • f (j + 1) y)) x =
        c₀ • iteratedFDeriv ℝ i (fun y ↦ a j • f j y - b j • f (j + 1) y) x :=
      iteratedFDeriv_const_smul_apply' (a := c₀) (e₁.sub e₂)
    refine h₁.trans ?_
    rw [← iteratedFDeriv_const_smul_apply' (a := a j) (hd j),
      ← iteratedFDeriv_const_smul_apply' (a := b j) (hd (j + 1)), ← iteratedFDeriv_sub_apply e₁ e₂]
    rfl
  have hc₁ : |c₀| ≤ W * ((CΦ + 1) * α ^ r) := by
    rw [abs_mul, abs_of_nonneg (zero_le_one.trans hW), abs_mul,
      abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hN.le) r)]
    refine mul_le_mul_of_nonneg_left (mul_le_mul ((hΦ.bound _ (div_nonneg (hA.center_nonneg j)
      hN.le)).trans (by linarith only)) (pow_le_pow_left₀ (inv_nonneg.mpr hN.le) hNi r)
        (pow_nonneg (inv_nonneg.mpr hN.le) r) (by positivity)) (zero_le_one.trans hW)
  rw [he, norm_smul, Real.norm_eq_abs]
  have hsub : ‖a j • iteratedFDeriv ℝ i (f j) x - b j • iteratedFDeriv ℝ i (f (j + 1)) x‖ ≤
      |a j| * ‖iteratedFDeriv ℝ i (f j) x‖ + |b j| * ‖iteratedFDeriv ℝ i (f (j + 1)) x‖ :=
    (norm_sub_le _ _).trans_eq (by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs])
  calc
    _ ≤ W * ((CΦ + 1) * α ^ r) * (|a j| * ‖iteratedFDeriv ℝ i (f j) x‖ +
        |b j| * ‖iteratedFDeriv ℝ i (f (j + 1)) x‖) :=
      mul_le_mul hc₁ hsub (norm_nonneg _) (by positivity)
    _ = (CΦ + 1) * α ^ r * (W * (|a j| * ‖iteratedFDeriv ℝ i (f j) x‖) +
        W * (|b j| * ‖iteratedFDeriv ℝ i (f (j + 1)) x‖)) := by ring
    _ ≤ (CΦ + 1) * α ^ r * ((E + 1) * (Fc * (E + 1) * D₂ ^ 30) *
        (C * S.bandScale m t ^ (-(1 / 100 : ℝ))) + (E + 1) * (Fc * (E + 1) * D₂ ^ 30) *
          (C * S.bandScale m t ^ (-(1 / 100 : ℝ)))) :=
      mul_le_mul_of_nonneg_left (add_le_add (hstep j ha₁ (hP.left j hj)) (hstep (j + 1) ha₂ (hP.right j hj)))
        (by positivity)
    _ = _ := by
      simp only [L]
      ring

end VanishCloseBandSumCoefficients
end GraphJoinFailureSequence
end NLW
