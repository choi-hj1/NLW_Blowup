module

public import NLW.Acoustic.OuterChartDataLift
public import NLW.Angular.OutgoingSelectedCauchyJets

import NLW.Acoustic.OuterChartDataJet
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Derivatives of the logarithmic defect of the layer on the chart

Section 4.3, (4.16) and (4.24): the defect `r - R̂₀(r)` of the layer, with a coefficient `Γ`
depending on the chart variables. For `r ≥ 1`, `0 < Γ ≤ Γmax` and bounded derivatives of `Γ`, its
words in the chart derivatives are at most `C (1 + log r)`, and those with a derivative in `r` at
most `C / r`.
-/

public section

namespace NLW

open Set
open scoped BigOperators Topology ContDiff

/-- The defect `r - R̂₀(r)` of the layer with a variable coefficient. -/
@[expose] noncomputable def outerLayerDefect (Γ : InwardTraceParameters → ℝ)
    (q : OuterChartPoint) : ℝ := q.1 - layerRoot (Γ q.2) q.1

theorem contDiff_outerLayerDefect {Γ : InwardTraceParameters → ℝ} (hΓ : ContDiff ℝ ∞ Γ)
    (hpos : ∀ x, 0 < Γ x) : ContDiff ℝ ∞ (outerLayerDefect Γ) := by
  refine contDiff_iff_contDiffAt.mpr fun q ↦ contDiffAt_fst.sub ?_
  exact ContDiffAt.fun_comp (g := fun p : ℝ × ℝ ↦ layerRoot p.1 p.2)
    (f := fun q : OuterChartPoint ↦ (Γ q.2, q.1)) q (contDiffAt_layer_root (hpos q.2))
    ((hΓ.comp contDiff_snd).prodMk contDiff_fst).contDiffAt

/-- A word is a permutation of its spatial letters followed by its radial ones. -/
theorem outerChart_letters_perm {κ : Type*} (w : List (Option κ)) :
    ∃ (u : List κ) (k : ℕ), w.Perm (u.map some ++ List.replicate k none) ∧
      u.length + k = w.length ∧ (none ∈ w ↔ k ≠ 0) := by
  induction w with
  | nil => exact ⟨[], 0, by simp, by simp, by simp⟩
  | cons c w ih =>
    obtain ⟨u, k, hp, hl, hk⟩ := ih
    rcases c with - | j
    · refine ⟨u, k + 1, ?_, by simp only [List.length_cons]; omega, by simp⟩
      rw [List.replicate_succ]
      exact (hp.cons none).trans List.perm_middle.symm
    · refine ⟨j :: u, k, hp.cons (some j), by simp only [List.length_cons]; omega, ?_⟩
      simpa using hk

/-- Chart words at `ε = 1` in the notation of the Cauchy jets. -/
theorem outerChartWord_eq_jetWord (w : List (Option BootLetter)) (f : OuterChartPoint → ℝ) :
    outerChartWord (outerChartLetter 1) w f =
      outgoingJetWord 1 (w.map (Option.map outerChartDirection)) f := by
  unfold outerChartWord outgoingJetWord
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun c _ ↦ ?_
  rcases c with - | j
  · simp [outerChartLetter]
  · rfl

/-- Spatial letters act on the ordinary radial derivative. -/
theorem outerChartWord_mixed {f : OuterChartPoint → ℝ} (hf : ContDiff ℝ ∞ f)
    (u : List BootLetter) (k : ℕ) (r : ℝ) (x : InwardTraceParameters) :
    outerChartWord (outerChartLetter 1) (u.map some ++ List.replicate k none) f (r, x) =
      outerChartWord outerChartDirection u (fun y ↦ iteratedDeriv k (fun t ↦ f (t, y)) r) x := by
  rw [outerChartWord_eq_jetWord]
  have h := outgoingJetWord_mixed_eq (u.map outerChartDirection) k hf r x
  simpa only [List.map_append, List.map_map, List.map_replicate, Option.map_none,
    Function.comp_def, Option.map_some, outerChartWord] using h

theorem norm_outerChartDirection_le (j : BootLetter) : ‖outerChartDirection j‖ ≤ 8 := by
  have h := norm_outerRescaledLetter_le (some j)
  refine max_le ?_ ?_
  · exact ((norm_snd_le ((0 : ℝ), (outerChartDirection j).1)).trans
      (norm_fst_le (outerRescaledLetter (some j)))).trans h
  · exact (norm_snd_le (outerRescaledLetter (some j))).trans h

private theorem abs_le_log {H H' : ℝ → ℝ} {K R : ℝ} (hR : 1 ≤ R) (h₁ : H 1 = 0)
    (hd : ∀ r, HasDerivAt H (H' r) r) (hb : ∀ r, 1 ≤ r → |H' r| ≤ K / r) :
    |H R| ≤ K * Real.log R := by
  have key {G G' : ℝ → ℝ} (h₁ : G 1 = 0) (hd : ∀ r, HasDerivAt G (G' r) r)
      (hb : ∀ r, 1 ≤ r → G' r ≤ K / r) : G R ≤ K * Real.log R := by
    have hder (r : ℝ) (hr : 1 ≤ r) :
        HasDerivAt (fun r ↦ K * Real.log r - G r) (K / r - G' r) r := by
      have h := ((Real.hasDerivAt_log (zero_lt_one.trans_le hr).ne').const_mul K).sub (hd r)
      rwa [← div_eq_mul_inv] at h
    have hmono : MonotoneOn (fun r ↦ K * Real.log r - G r) (Icc 1 R) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 1 R)
        (fun r hr ↦ (hder r hr.1).continuousAt.continuousWithinAt)
        (fun r hr ↦ ?_) fun r hr ↦ ?_
      · rw [interior_Icc] at hr
        exact (hder r hr.1.le).differentiableAt.differentiableWithinAt
      · rw [interior_Icc] at hr
        rw [(hder r hr.1.le).deriv]
        exact sub_nonneg.mpr (hb r hr.1.le)
    have h := hmono (left_mem_Icc.mpr hR) (right_mem_Icc.mpr hR) hR
    simp only [Real.log_one, mul_zero, h₁, sub_zero] at h
    exact sub_nonneg.mp h
  refine abs_le.mpr ⟨?_, key h₁ hd fun r hr ↦ (le_abs_self _).trans (hb r hr)⟩
  have h := key (G := fun r ↦ -H r) (G' := fun r ↦ -H' r) (by rw [h₁, neg_zero])
    (fun r ↦ (hd r).neg) fun r hr ↦ (neg_le_abs _).trans (hb r hr)
  linarith only [h]

/-- A radial derivative of the defect gains `1 / r`. -/
private theorem radial_words (n : ℕ) {Γmax D : ℝ} (hmax : 0 < Γmax) (hD : 0 ≤ D) :
    ∃ C, 0 ≤ C ∧ ∀ {Γ : InwardTraceParameters → ℝ}, ContDiff ℝ ∞ Γ → (∀ x, 0 < Γ x) →
      ∀ {x : InwardTraceParameters}, Γ x ≤ Γmax →
      (∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i Γ x‖ ≤ D ^ i) → ∀ {r : ℝ}, 1 ≤ r →
      ∀ (u : List BootLetter) (k : ℕ), u.length ≤ n → k + 1 ≤ n →
      |outerChartWord (outerChartLetter 1) (u.map some ++ List.replicate (k + 1) none)
        (outerLayerDefect Γ) (r, x)| ≤ C / r := by
  choose A hA hb using fun l k ↦ exists_norm_iteratedFDeriv_outgoing_layer_radial_defect_le
    (E := InwardTraceParameters) l (k + 1) (by omega) hmax
  set C := ∑ l ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
    (l.factorial : ℝ) * A l k * D ^ l * 8 ^ l with hC
  have hnn (l k : ℕ) : 0 ≤ (l.factorial : ℝ) * A l k * D ^ l * 8 ^ l := by
    have := (hA l k).le
    positivity
  refine ⟨C, Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun k _ ↦ hnn l k,
    fun {Γ} hΓ hpos {x} hx hj {r} hr u k hu hk ↦ ?_⟩
  have hs := contDiff_outerLayerDefect hΓ hpos
  have hg : ContDiff ℝ ∞ fun y ↦ iteratedDeriv (k + 1) (fun t ↦ outerLayerDefect Γ (t, y)) r := by
    have e : (fun y ↦ iteratedDeriv (k + 1) (fun t ↦ outerLayerDefect Γ (t, y)) r) = fun y ↦
        outerChartWord (outerChartLetter 1) (List.replicate (k + 1) none)
          (outerLayerDefect Γ) (r, y) :=
      funext fun y ↦ (outerChartWord_mixed hs [] (k + 1) r y).symm
    rw [e]
    exact (contDiff_outerChartWord hs _).comp (contDiff_const.prodMk contDiff_id)
  rw [outerChartWord_mixed hs]
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  refine (abs_outerChartWord_le_iteratedFDeriv hg u norm_outerChartDirection_le x).trans ?_
  have h := hb u.length k hΓ hpos hr x hx fun i h₁ hi ↦ hj i h₁ (hi.trans hu)
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans ?_
  have hle : (u.length.factorial : ℝ) * A u.length k * D ^ u.length * 8 ^ u.length ≤ C := by
    refine le_trans ?_ (Finset.single_le_sum (f := fun l ↦ ∑ k ∈ Finset.range (n + 1),
      (l.factorial : ℝ) * A l k * D ^ l * 8 ^ l) (fun l _ ↦ Finset.sum_nonneg fun k _ ↦ hnn l k)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hu)))
    exact Finset.single_le_sum (f := fun k ↦ (u.length.factorial : ℝ) * A u.length k *
      D ^ u.length * 8 ^ u.length) (fun k _ ↦ hnn u.length k)
      (Finset.mem_range.mpr (by omega))
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right hle hr₀.le)
  ring

/-- Section 4.4, the differentiated estimates for `r - R̂₀(r)` used in (4.24): words in `∂_r` and
the chart derivatives are bounded by `C / r` if they contain `∂_r`, and by `C (1 + log r)`
otherwise. The constant depends on the order, an upper bound of `Γ` and the bounds of its
derivatives. -/
theorem exists_abs_outerLayerDefect_word_le (n : ℕ) {Γmax D : ℝ} (hmax : 0 < Γmax)
    (hD : 0 ≤ D) :
    ∃ C, 0 ≤ C ∧ ∀ {Γ : InwardTraceParameters → ℝ}, ContDiff ℝ ∞ Γ → (∀ x, 0 < Γ x) →
      ∀ {x : InwardTraceParameters}, Γ x ≤ Γmax →
      (∀ i, 1 ≤ i → i ≤ n + 1 → ‖iteratedFDeriv ℝ i Γ x‖ ≤ D ^ i) → ∀ {r : ℝ}, 1 ≤ r →
      ∀ w : List (Option BootLetter), w.length ≤ n →
      (none ∈ w → |outerChartWord (outerChartLetter 1) w (outerLayerDefect Γ) (r, x)| ≤ C / r) ∧
      |outerChartWord (outerChartLetter 1) w (outerLayerDefect Γ) (r, x)| ≤
        C * (1 + Real.log r) := by
  obtain ⟨C, hC, hb⟩ := radial_words (n + 1) hmax hD
  refine ⟨C + Γmax, by positivity, fun {Γ} hΓ hpos {x} hx hj {r} hr w hw ↦ ?_⟩
  have hs := contDiff_outerLayerDefect hΓ hpos
  obtain ⟨u, k, hp, hl, hk⟩ := outerChart_letters_perm w
  rw [outerChartWord_perm hs hp]
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hlog : 0 ≤ Real.log r := Real.log_nonneg hr
  rcases k with - | k
  · refine ⟨fun h ↦ absurd rfl (hk.mp h), ?_⟩
    rcases eq_or_ne u [] with rfl | hu
    · have hd := layer_root_right_defect (hpos x) hr
      change |r - layerRoot (Γ x) r| ≤ _
      rw [abs_of_nonneg hd.1]
      calc
        _ ≤ Γ x * Real.log r := hd.2
        _ ≤ Γmax * Real.log r := mul_le_mul_of_nonneg_right hx hlog
        _ ≤ _ := by nlinarith only [hC, hmax, hlog]
    · have hzero : outerChartWord (outerChartLetter 1) (u.map some ++ List.replicate 0 none)
          (outerLayerDefect Γ) (1, x) = 0 := by
        rw [outerChartWord_mixed hs]
        have e : (fun y ↦ iteratedDeriv 0 (fun t ↦ outerLayerDefect Γ (t, y)) 1) =
            fun _ ↦ (0 : ℝ) := by
          funext y
          rw [iteratedDeriv_zero]
          change 1 - layerRoot (Γ y) 1 = 0
          rw [layer_root_eq_of_pos_of_eq (hpos y) one_pos (by rw [Real.log_one]; ring), sub_self]
        rw [e, outerChartWord_const 0 hu]
      have hder (t : ℝ) : HasDerivAt (fun t ↦ outerChartWord (outerChartLetter 1)
          (u.map some ++ List.replicate 0 none) (outerLayerDefect Γ) (t, x))
          (outerChartWord (outerChartLetter 1) (u.map some ++ List.replicate 1 none)
            (outerLayerDefect Γ) (t, x)) t := by
        have hsm := contDiff_outerChartWord (δ := outerChartLetter 1) hs
          (u.map some ++ List.replicate 0 none)
        have h := ((hsm.differentiable (by simp) (t, x)).hasFDerivAt).comp_hasDerivAt t
          ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
        refine h.congr_deriv ?_
        have hq : (none :: (u.map some ++ List.replicate 0 none) : List (Option BootLetter)).Perm
            (u.map some ++ List.replicate 1 none) := by
          simpa using List.perm_append_comm (l₁ := [none]) (l₂ := u.map some)
        rw [← outerChartWord_perm hs hq, outerChartWord_cons]
        have hn : outerChartLetter 1 none = ((1 : ℝ), (0 : InwardTraceParameters)) := by
          simp [outerChartLetter]
        rw [hn]
        rfl
      have h := abs_le_log hr hzero hder fun t ht ↦
        hb hΓ hpos hx (fun i h₁ hi ↦ hj i h₁ hi) ht u 0 (by omega) (by omega)
      refine h.trans ?_
      nlinarith only [hC, hmax, hlog]
  · have h := hb hΓ hpos hx (fun i h₁ hi ↦ hj i h₁ hi) hr u k (by omega) (by omega)
    have h' : C / r ≤ (C + Γmax) / r :=
      div_le_div_of_nonneg_right (le_add_of_nonneg_right hmax.le) hr₀.le
    refine ⟨fun _ ↦ h.trans h', (h.trans h').trans ?_⟩
    refine (div_le_self (by positivity) hr).trans ?_
    nlinarith only [hC, hmax, hlog]

end NLW
