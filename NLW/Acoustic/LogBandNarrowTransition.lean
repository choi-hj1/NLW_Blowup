module

public import NLW.Acoustic.GraphJoinActualProbes

import all NLW.Acoustic.GraphJoinLocalizedBalance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Narrow transitions in the logarithmic band balance

The differentiated band edges factor through the same narrow window as the
physical energy estimate. The two adjacent band coefficients are combined
before quantizing the quotient. The resulting real edge row converges to
zero on varying time slabs under the uniform energy and symbol bounds.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators InnerProductSpace Matrix Matrix.Norms.Elementwise Topology

namespace NLW

local notation "PairL²" => PiLp 2 (fun _ : Fin 2 ↦ Lp ℂ 2 (volume : Measure Space))
local notation "Op" => PairL² →L[ℂ] PairL²
local notation "μ[" a "," b "]" => volume.restrict (Ioc a b)

/-- The scalar transition part of the transported band test, with the active
set frozen on the time slab. The logarithmic top cutoff has its own row. -/
@[expose] def logBandNarrowEdge (s : Finset ℕ) (F : ℝ → ℝ) (n w : ℕ → ℝ)
    (α H k r : ℝ) (P : Space → Space → ℝ) (y z : Space) : ℝ :=
  let N := Real.log (1 / H) / α
  let d j := deriv F ((k - n j) / w j) * (k * r / w j)
  ∑ j ∈ s, graphJoinBandTopCutoff (n j / N) *
    ((d j - d (j + 1)) * P y ((n j)⁻¹ • z))

/-- The quotient obtained by multiplying each combined edge term by its
squared gap width. The prefix includes the final right edge. -/
@[expose] def logBandNarrowQuotient (s : Finset ℕ) (L : ℕ) (F : ℝ → ℝ)
    (n w : ℕ → ℝ) (α H k r : ℝ) (P : Space → Space → ℝ) (y z : Space) : ℝ :=
  let N := Real.log (1 / H) / α
  let A j := if j ∈ s then graphJoinBandTopCutoff (n j / N) * P y ((n j)⁻¹ • z) else 0
  let d j := deriv F ((k - n j) / w j) * (k * r / w j)
  ∑ j ∈ Finset.range (L + 1), w j ^ 2 *
    (((if j < L then A j else 0) - (if j = 0 then 0 else A (j - 1))) * d j)

/-- In Section 8.9, the differentiated band edges factor through the physical `narrowGapQ` at the
current scale, even though the differentiated band sum uses the active set at `Hmin`. -/
theorem logBandNarrowEdge_eq_mul_narrowGapQ
    {n w : ℕ → ℝ} (hn : Tendsto n atTop atTop) {α : ℝ} (hα : 0 < α)
    {J₀ J L : ℕ} (hJ : J₀ ≤ J) {F χ : ℝ → ℝ}
    {H Hmin k r C B D : ℝ} (hmin : 0 < Hmin) (hminH : Hmin ≤ H) (hH₁ : H < 1)
    (hL : scaledNarrowWindowActive n hn hα J₀ Hmin ⊆ Finset.range L)
    (hk : 0 ≤ k) (hC : 0 ≤ C) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hχ : ∀ u, 3 ≤ |u| → χ u = 0) (hχ₁ : ∀ u, |u| ≤ 2 → χ u = 1)
    (hl : ∀ u ≤ -1, F u = 0) (hr : ∀ u ≥ 1, F u = 1) (hd : ∀ u, |deriv F u| ≤ D)
    (hnratio : ∀ j, n (j + 1) ≤ 2 * n j)
    (hw : ∀ j ≤ L, 0 < n j ∧ 0 < w j ∧ w j ≤ 1 ∧ w j ≤ C / n j)
    (hdisj : (↑(Finset.range (L + 1)) : Set ℕ).Pairwise fun i j ↦
      Disjoint (Icc (n i - 4 * w i) (n i + 4 * w i)) (Icc (n j - 4 * w j) (n j + 4 * w j)))
    {P : Space → Space → ℝ} (hP : ∀ y z, |P y z| ≤ B) (y z : Space) :
    let s := scaledNarrowWindowActive n hn hα J Hmin
    logBandNarrowEdge s F n w α H k r P y z =
      logBandNarrowQuotient s L F n w α H k r P y z *
        narrowGapQ hn hα J₀ w χ graphJoinNarrowTopCutoff H k ∧
    |logBandNarrowQuotient s L F n w α H k r P y z| ≤ (2 * B * D * |r|) * (C + 1) := by
  intro s
  let N := Real.log (1 / H) / α
  let A (j : ℕ) := if j ∈ s then graphJoinBandTopCutoff (n j / N) * P y ((n j)⁻¹ • z) else 0
  let d (j : ℕ) := deriv F ((k - n j) / w j) * (k * r / w j)
  let ψ (j : ℕ) := if J₀ ≤ j then graphJoinNarrowTopCutoff (n j / N) else 0
  let u := scaledNarrowWindowActive n hn hα J₀ H
  have hH : 0 < H := hmin.trans_le hminH
  have hN : 0 < N := div_pos (Real.log_pos ((lt_div_iff₀ hH).2 (by simpa using hH₁))) hα
  have hβ : 0 < narrowWindowB := by norm_num [narrowWindowB]
  obtain ⟨_, _, hφ, _, _, hφ₀, hψ₁, hψ₀⟩ := graph_join_log_band_cutoff_spec
  have hs : s ⊆ Finset.range L := by
    intro j hj
    obtain ⟨hjJ, hjN⟩ := mem_scaledNarrowWindowActive.mp hj
    exact hL (mem_scaledNarrowWindowActive.mpr ⟨hJ.trans hjJ, hjN⟩)
  have hu : u ⊆ Finset.range (L + 1) :=
    (scaledNarrowWindowActive_subset_of_le hmin hminH).trans
      (hL.trans (Finset.range_mono (Nat.le_succ L)))
  have hAb (j : ℕ) (_ : j < L) : |A j| ≤ B := by
    by_cases hj : j ∈ s
    · simp only [A, ite_eq_left hj, abs_mul, abs_of_nonneg (hφ _).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hφ _).2).trans (hP _ _)
    · simpa only [A, ite_eq_right hj, abs_zero] using hB
  have hAz (j : ℕ) (hj : j < J₀) : A j = 0 := by
    apply ite_eq_right
    intro hjs
    exact (not_lt_of_ge (hJ.trans (mem_scaledNarrowWindowActive.mp hjs).1)) hj
  have hplateau (j : ℕ) (_ : j ≤ L) (_ : |k - n j| ≤ w j)
      (hj : (if j < L then A j else 0) - (if j = 0 then 0 else A (j - 1)) ≠ 0) :
      ψ j = 1 := by
    have hj₀ : J₀ ≤ j := by
      by_contra! hlt
      apply hj
      simp only [hAz j hlt, hAz (j - 1) (by omega), ite_self, sub_self]
    have hc := logBand_edge_center_le_of_adjacent_coeff hN
      (div_nonneg hβ.le (by norm_num : (0 : ℝ) ≤ 5)) hφ₀ hnratio s L j
      (fun p : Space × Space ↦ P p.1 p.2) y z hj
    have hc' : n j ≤ (narrowWindowB / 2) * N :=
      hc.trans (mul_le_mul_of_nonneg_right (by linarith only [hβ]) hN.le)
    simpa only [ψ, ite_eq_left hj₀] using hψ₁ _ ((div_le_iff₀ hN).mpr hc')
  have hweights : narrowGapQ hn hα J₀ w χ graphJoinNarrowTopCutoff H k =
      ∑ j ∈ Finset.range (L + 1), ψ j / w j ^ 2 * χ ((k - n j) / w j) := by
    calc
      _ = ∑ j ∈ u, ψ j / w j ^ 2 * χ ((k - n j) / w j) := by
        unfold narrowGapQ
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        simp only [narrowGapScalarWeight, ψ, N, ite_eq_left (mem_scaledNarrowWindowActive.mp hj).1]
      _ = _ := Finset.sum_subset hu (fun j _ hj ↦ by
        by_cases hj₀ : J₀ ≤ j
        · have hc : narrowWindowB * N < n j := lt_of_not_ge fun hle ↦
            hj (mem_scaledNarrowWindowActive.mpr ⟨hj₀, hle⟩)
          have hz := hψ₀ _ ((le_div_iff₀ hN).mpr hc.le)
          simp only [ψ, ite_eq_left hj₀, hz, zero_div, zero_mul]
        · simp only [ψ, ite_eq_right hj₀, zero_div, zero_mul])
  have he : logBandNarrowEdge s F n w α H k r P y z =
      ∑ j ∈ Finset.range L, A j * (d j - d (j + 1)) :=
    logBand_active_edges_eq hn hα J L F graphJoinBandTopCutoff w H Hmin k (k * r) y z
      (fun p : Space × Space ↦ P p.1 p.2) hs
  have hf := logBand_edges_factor_and_bound L (n := n) (w := w) (ψ := ψ) χ
    (F₀ := F) A (r := r) hk hC hB hD hχ hχ₁ hl hr hd hAb hw hdisj hplateau
  dsimp only at hf
  refine ⟨?_, hf.2⟩
  calc
    _ = ∑ j ∈ Finset.range L, A j * (d j - d (j + 1)) := he
    _ = (∑ j ∈ Finset.range (L + 1), ψ j / w j ^ 2 * χ ((k - n j) / w j)) *
        logBandNarrowQuotient s L F n w α H k r P y z := hf.1
    _ = _ := by rw [← hweights, mul_comm]

/-- Section 8.9, Lemma 8.14 and the transition terms (8.32). The narrow energy controls the actual
Weyl pairing of the transported edges. The composition error and the uniform quotient bound follow
from the pointwise factorization and the common jet budget. The conclusion is the real row used in
`logFace_weak_transport_of_band_balance` for a fixed test and band index. -/
theorem tendsto_integral_logBandNarrowEdge
    {K : Set Space} (hK : IsCompact K) {y₀ : Space}
    {n w : ℕ → ℝ} (hn : Tendsto n atTop atTop) {α : ℝ} (hα : 0 < α)
    {J₀ J : ℕ} (hJ : J₀ ≤ J) {F χ : ℝ → ℝ} {C B D U Λ : ℝ}
    (hC : 0 ≤ C) (hB : 0 ≤ B) (hD : 0 ≤ D) (hU : 0 ≤ U) (hΛ : 0 ≤ Λ)
    (hχ : ∀ u, 3 ≤ |u| → χ u = 0) (hχ₁ : ∀ u, |u| ≤ 2 → χ u = 1)
    (hl : ∀ u ≤ -1, F u = 0) (hr : ∀ u ≥ 1, F u = 1) (hd : ∀ u, |deriv F u| ≤ D)
    (hnratio : ∀ j, n (j + 1) ≤ 2 * n j)
    (hw : ∀ j, 0 < n j ∧ 0 < w j ∧ w j ≤ 1 ∧ w j ≤ C / n j)
    (hdisj : Pairwise fun i j ↦
      Disjoint (Icc (n i - 4 * w i) (n i + 4 * w i)) (Icc (n j - 4 * w j) (n j + 4 * w j)))
    {a b h Hmin : ℕ → ℝ} {H : ℕ → ℝ → ℝ} {L : ℕ → ℕ}
    (hab : ∀ i, a i ≤ b i) (hh₀ : ∀ i, 0 ≤ h i) (hh₁ : ∀ i, h i < 1)
    (hh : Tendsto h atTop (𝓝 0)) (hmin : ∀ i, 0 < Hmin i)
    (hH : ∀ i t, t ∈ Ioc (a i) (b i) → Hmin i ≤ H i t ∧ H i t ≤ h i)
    (hL : ∀ i, scaledNarrowWindowActive n hn hα J₀ (Hmin i) ⊆ Finset.range (L i))
    {g : ℕ → ℝ → Space → Matrix (Fin 3) (Fin 3) ℝ}
    (hg : ∀ i t, t ∈ Ioc (a i) (b i) → ∀ y ∉ K, g i t y = g i t y₀)
    {r P : ℕ → ℝ → Space → Space → ℝ}
    (hrU : ∀ i t y z, |r i t y z| ≤ U) (hPB : ∀ i t y z, |P i t y z| ≤ B)
    {Z : ℕ → ℝ → PairL²} {G Q Q₂ T : ℕ → ℝ → Op} {c A Cg M : ℝ}
    (hc : 0 < c) (hCg : 0 ≤ Cg)
    (hZ : ∀ i, MemLp (Z i) 2 (μ[a i,b i]))
    (hM : ∀ i, lpNorm (Z i) 2 (μ[a i,b i]) ≤ M)
    (hG : ∀ i, MemLp (fun t ↦ G i t (Z i t)) 2 (μ[a i,b i]))
    (hQm : ∀ i, AEStronglyMeasurable (fun t ↦ Q i t (Z i t)) (μ[a i,b i]))
    (hTm : ∀ i, AEStronglyMeasurable (fun t ↦ T i t (Z i t)) (μ[a i,b i]))
    (henergy : ∀ i, ‖∫ t in a i..b i, ⟪Z i t, G i t (Z i t)⟫_ℂ‖ ≤ A * h i ^ (1 / 2 : ℝ))
    (hgard : ∀ i t, t ∈ Ioc (a i) (b i) →
      -(Cg * H i t ^ (1 - 1 / 100 : ℝ) * ‖Z i t‖ ^ 2) ≤
        (⟪Z i t, (G i t - c • Q₂ i t) (Z i t)⟫_ℂ).re) :
    let m i t := narrowGapQ hn hα J₀ w χ graphJoinNarrowTopCutoff (H i t)
    let k i t (y z : Space) := narrowGapFrequency (g i t) (H i t) y (WithLp.ofLp z)
    let s i := scaledNarrowWindowActive n hn hα J (Hmin i)
    let q i t := narrowWindowMetricScalar (g i t) (H i t) (m i t)
    let e i t y z := (logBandNarrowEdge (s i) F n w α (H i t) (k i t y z)
      (r i t y z) (P i t) y z : ℂ) • hillCurrentMatrix
    let ρ i t y z := (logBandNarrowQuotient (s i) (L i) F n w α (H i t) (k i t y z)
      (r i t y z) (P i t) y z : ℂ) • hillCurrentMatrix
    (∀ i t, t ∈ Ioc (a i) (b i) →
      NarrowWindowSymbolJets K y₀ (Λ * H i t ^ (-(1 / 100 : ℝ))) (q i t)) →
    (∀ i t, t ∈ Ioc (a i) (b i) →
      NarrowWindowSymbolJets K y₀ (Λ * H i t ^ (-(1 / 100 : ℝ))) (ρ i t)) →
    (∀ i t, t ∈ Ioc (a i) (b i) → RepresentsNarrowWindowWeyl y₀ (H i t) (q i t) (Q i t)) →
    (∀ i t, t ∈ Ioc (a i) (b i) → RepresentsNarrowWindowWeyl y₀ (H i t)
      (narrowWindowMetricScalar (g i t) (H i t) (fun x ↦ m i t x ^ 2)) (Q₂ i t)) →
    (∀ i t, t ∈ Ioc (a i) (b i) → RepresentsNarrowWindowWeyl y₀ (H i t) (e i t) (T i t)) →
    Tendsto (fun i ↦ ∫ t in a i..b i, (⟪Z i t, T i t (Z i t)⟫_ℂ).re) atTop (𝓝 0) := by
  classical
  intro m k s q e ρ hq hρ hQrep hQ₂rep hTrep
  have hscale (i : ℕ) (t : ℝ) (ht : t ∈ Ioc (a i) (b i)) :
      0 < H i t ∧ H i t ≤ h i :=
    ⟨(hmin i).trans_le (hH i t ht).1, (hH i t ht).2⟩
  obtain ⟨Cs, hCs, hsquare⟩ := exists_narrowWindow_metric_weyl_square hK hΛ
  have hsq (i : ℕ) (t : ℝ) (ht : t ∈ Ioc (a i) (b i)) :
      (Q i t).adjoint = Q i t ∧
        ‖Q₂ i t - (Q i t).comp (Q i t)‖ ≤ Cs * H i t ^ (1 - 2 / 100 : ℝ) := by
    obtain ⟨Q', Q₂', hQ', hQ₂', hself, hbound⟩ := hsquare (F := m i t)
      (hscale i t ht).1 (hg i t ht) (hq i t ht).contDiff (hq i t ht).norm_iteratedFDeriv_le
    have h₁ : Q i t = Q' := (hQrep i t ht).unique hQ'
    have h₂ : Q₂ i t = Q₂' := (hQ₂rep i t ht).unique hQ₂'
    rw [h₁, h₂]
    exact ⟨ContinuousLinearMap.isSelfAdjoint_iff'.mp hself, hbound⟩
  obtain ⟨C₁, Ct, hC₁, hCt, hquant⟩ := exists_graph_join_logBand_edge_operator_bounds hK hΛ
  let Bq := (2 * B * D * U) * (C + 1)
  have hBq : 0 ≤ Bq := by dsimp only [Bq]; positivity
  have hop (i : ℕ) (t : ℝ) (ht : t ∈ Ioc (a i) (b i)) :
      ∃ R : Op, ‖R‖ ≤ 2 * Bq + C₁ ∧
        ‖T i t - R.comp (Q i t)‖ ≤ Ct * H i t ^ (1 - 2 / 100 : ℝ) := by
    obtain ⟨hpos, hle⟩ := hscale i t ht
    have hlt := hle.trans_lt (hh₁ i)
    have hk (y z : Space) : 0 ≤ k i t y z :=
      Real.sqrt_nonneg _
    have hf (y z : Space) := logBandNarrowEdge_eq_mul_narrowGapQ hn hα hJ
      (k := k i t y z) (r := r i t y z)
      (hmin i) (hH i t ht).1 hlt (hL i) (hk y z) hC hB hD
      hχ hχ₁ hl hr hd hnratio (fun j _ ↦ hw j)
      (hdisj.set_pairwise _) (hPB i t) y z
    have he (y z : Space) : e i t y z = ρ i t y z * q i t y z := by
      have hmul : ((logBandNarrowEdge (s i) F n w α (H i t) (k i t y z)
          (r i t y z) (P i t) y z : ℝ) : ℂ) =
          (logBandNarrowQuotient (s i) (L i) F n w α (H i t) (k i t y z)
            (r i t y z) (P i t) y z : ℂ) * (m i t (k i t y z) : ℂ) := by
        rw [← Complex.ofReal_mul]
        exact congrArg Complex.ofReal (hf y z).1
      change _ = _ * ((m i t (k i t y z) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
      simp only [e, ρ, smul_mul_smul_comm, mul_one, hmul]
    have hbq (y z : Space) (j l : Fin 2) : ‖ρ i t y z j l‖ ≤ Bq := by
      simp only [ρ, Matrix.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      refine (mul_le_of_le_one_right (abs_nonneg _)
        (norm_hillCurrentMatrix_entry_le_one j l)).trans ((hf y z).2.trans ?_)
      change (2 * B * D * |r i t y z|) * (C + 1) ≤ (2 * B * D * U) * (C + 1)
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hrU i t y z) (by positivity)) (by positivity)
    obtain ⟨R, _, hRn, hRT⟩ := hquant hpos hBq hbq he
      (hρ i t ht) (hq i t ht) (hQrep i t ht) (hTrep i t ht)
    have hp : H i t ^ (1 - 1 / 100 : ℝ) ≤ 1 := by
      simpa only [Real.one_rpow] using
        Real.rpow_le_rpow hpos.le hlt.le (show (0 : ℝ) ≤ 1 - 1 / 100 by norm_num)
    have herror : C₁ * H i t ^ (1 - 1 / 100 : ℝ) ≤ C₁ :=
      mul_le_of_le_one_right hC₁ hp
    exact ⟨R, hRn.trans (add_le_add (le_refl (2 * Bq)) herror), hRT⟩
  let R (i : ℕ) (t : ℝ) : Op :=
    if ht : t ∈ Ioc (a i) (b i) then (hop i t ht).choose else 0
  have hRn (i : ℕ) (t : ℝ) (ht : t ∈ Ioc (a i) (b i)) : ‖R i t‖ ≤ 2 * Bq + C₁ := by
    simpa only [R, dite_eq_left ht] using (hop i t ht).choose_spec.1
  have hRT (i : ℕ) (t : ℝ) (ht : t ∈ Ioc (a i) (b i)) :
      ‖T i t - (R i t).comp (Q i t)‖ ≤ Ct * H i t ^ (1 - 2 / 100 : ℝ) := by
    simpa only [R, dite_eq_left ht] using (hop i t ht).choose_spec.2
  have hpair (i : ℕ) :
      (∫ t in a i..b i, (⟪Z i t, G i t (Z i t)⟫_ℂ).re) ≤ A * h i ^ (1 / 2 : ℝ) :=
    (integral_re_inner_le_norm_integral_inner (hab i) (hZ i) (hG i)).trans (henergy i)
  have hlim := tendsto_graph_join_logBand_edge_pairing hab hh₀ (fun i ↦ (hh₁ i).le) hh
    hc hCg hCs hCt hscale hZ hM hG hQm hTm (fun i t ht ↦ (hsq i t ht).1) hpair
    hgard (fun i t ht ↦ (hsq i t ht).2) hRn hRT
  have hreal : Tendsto (fun i ↦ (∫ t in a i..b i, ⟪Z i t, T i t (Z i t)⟫_ℂ).re)
      atTop (𝓝 0) :=
    (Complex.continuous_re.tendsto (0 : ℂ)).comp hlim
  refine hreal.congr fun i ↦ ?_
  have hi := (norm_integral_logBand_edge_le (hab i) (hh₀ i) (hh₁ i).le hc hCg hCs hCt
    (hscale i) (hZ i) (hM i) (hG i) (hQm i) (hTm i) (fun t ht ↦ (hsq i t ht).1)
    (hpair i) (hgard i) (fun t ht ↦ (hsq i t ht).2) (hRn i) (hRT i)).1
  have hi' := (intervalIntegrable_iff_integrableOn_Ioc_of_le (hab i)).mp hi
  simp only [intervalIntegral.integral_of_le (hab i)]
  simpa only [RCLike.re_eq_complex_re] using (integral_re hi').symm

end NLW
