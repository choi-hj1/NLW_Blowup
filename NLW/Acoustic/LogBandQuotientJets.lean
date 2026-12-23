module

public import NLW.Acoustic.GraphJoinActualProbes

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Cutoff and quotient jets in the logarithmic bands

The differentiated step is evaluated on the same disjoint strips as the
narrow-window test. Combining the two adjacent coefficients before estimating
the derivatives gives a jet budget independent of the frozen prefix.
-/

public section

noncomputable section

open Filter Set
open scoped BigOperators ContDiff Matrix Topology

namespace NLW

private theorem exists_plateau_iteratedDeriv_bound {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) {a b cl cr : ℝ} (hab : a ≤ b)
    (hl : ∀ u ≤ a, f u = cl) (hr : ∀ u ≥ b, f u = cr) (m : ℕ) :
    ∃ A > (0 : ℝ), ∀ r ≤ m, ∀ u, ‖iteratedDeriv r f u‖ ≤ A := by
  have hb (r : Fin (m + 1)) : ∃ B, ∀ u ∈ Icc a b,
      ‖iteratedDeriv (r : ℕ) f u‖ ≤ B := by
    obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image
      ((hf.of_le (show ((r : ℕ) : ℕ∞ω) ≤ ∞ by simp)).continuous_iteratedDeriv'
        (r : ℕ)).norm.continuousOn (K := Icc a b)
    exact ⟨B, fun u hu ↦ hB (mem_image_of_mem _ hu)⟩
  choose B hB using hb
  have hB₀ (r : Fin (m + 1)) : 0 ≤ B r :=
    (norm_nonneg _).trans (hB r a ⟨le_rfl, hab⟩)
  let S := ∑ r : Fin (m + 1), B r
  have hS : 0 ≤ S := Finset.sum_nonneg fun r _ ↦ hB₀ r
  let A := 1 + (‖cl‖ + ‖cr‖) + S
  have hA : 0 < A := by dsimp [A]; positivity
  have htail (c : ℝ) (hc : ‖c‖ ≤ ‖cl‖ + ‖cr‖) (r : ℕ) (u : ℝ) :
      ‖iteratedDeriv r (fun _ : ℝ ↦ c) u‖ ≤ A := by
    cases r with
    | zero =>
        rw [iteratedDeriv_zero]
        exact hc.trans (by dsimp [A]; linarith)
    | succ r =>
        simpa only [iteratedDeriv_const, Nat.succ_ne_zero, ite_false, norm_zero] using hA.le
  refine ⟨A, hA, fun r hrm u ↦ ?_⟩
  by_cases hu : u ∈ Icc a b
  · let i : Fin (m + 1) := ⟨r, Nat.lt_succ_of_le hrm⟩
    exact (hB i u hu).trans ((Finset.single_le_sum (fun j _ ↦ hB₀ j)
      (Finset.mem_univ i)).trans (le_add_of_nonneg_left (by positivity :
        0 ≤ 1 + (‖cl‖ + ‖cr‖))))
  · rcases lt_or_ge u a with h | h
    · have he : f =ᶠ[𝓝 u] fun _ ↦ cl :=
        (gt_mem_nhds h).mono fun v hv ↦ hl v hv.le
      rw [he.iteratedDeriv_eq r]
      exact htail cl (le_add_of_nonneg_right (norm_nonneg _)) r u
    · have hu' : b < u := lt_of_not_ge fun h' ↦ hu ⟨h, h'⟩
      have he : f =ᶠ[𝓝 u] fun _ ↦ cr :=
        (lt_mem_nhds hu').mono fun v hv ↦ hr v hv.le
      rw [he.iteratedDeriv_eq r]
      exact htail cr (le_add_of_nonneg_left (norm_nonneg _)) r u

/-- The fixed upper cutoffs in Section 8.9 have bounded normalized derivatives of every fixed finite
order. -/
theorem exists_graph_join_log_band_top_jet_bound (m : ℕ) :
    ∃ A > (0 : ℝ), ∀ r ≤ m, ∀ u,
      ‖iteratedDeriv r graphJoinBandTopCutoff u‖ ≤ A ∧
      ‖iteratedDeriv r graphJoinNarrowTopCutoff u‖ ≤ A := by
  obtain ⟨hφ, hψ, _, _, hφ₁, hφ₀, hψ₁, hψ₀⟩ := graph_join_log_band_cutoff_spec
  obtain ⟨A, hA, ha⟩ := exists_plateau_iteratedDeriv_bound hφ
    (by norm_num [narrowWindowB]) hφ₁ hφ₀ m
  obtain ⟨B, hB, hb⟩ := exists_plateau_iteratedDeriv_bound hψ
    (by norm_num [narrowWindowB]) hψ₁ hψ₀ m
  exact ⟨A + B, add_pos hA hB, fun r hr u ↦
    ⟨(ha r hr u).trans (le_add_of_nonneg_right hB.le),
      (hb r hr u).trans (le_add_of_nonneg_left hA.le)⟩⟩

/-- The differentiated step in Section 8.9 is a localized profile with bounded jets through order
thirty. -/
theorem graph_join_band_step_deriv_spec :
    ContDiff ℝ 30 (deriv graphJoinBandStep) ∧
    (∀ u, 3 ≤ |u| → deriv graphJoinBandStep u = 0) ∧
    ∃ A > (0 : ℝ), ∀ r ≤ 30, ∀ u, ‖iteratedDeriv r (deriv graphJoinBandStep) u‖ ≤ A := by
  obtain ⟨hF, _, hl, hr, _⟩ := graph_join_band_step_spec
  obtain ⟨A, hA, hjet⟩ := exists_plateau_iteratedDeriv_bound hF
    (by norm_num) hl hr 31
  refine ⟨((contDiff_infty_iff_deriv.mp hF).2).of_le (by simp), ?_, A, hA, ?_⟩
  · intro u hu
    have h : (1 : ℝ) < |u - 0| := by
      rw [sub_zero]
      linarith only [hu]
    simpa only [sub_zero, div_one] using logBand_edge_deriv_eq_zero hl hr zero_lt_one h
  · intro r hr u
    simpa only [iteratedDeriv_succ'] using hjet (r + 1) (by omega) u

local notation "Raw" => Space × (Fin 3 → ℝ)
local notation "Mat₂" => Matrix (Fin 2) (Fin 2) ℂ

private def bandJetCoordinates : Space × Space →L[ℝ] Raw :=
  (ContinuousLinearMap.id ℝ Space).prodMap
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap

private theorem norm_bandJetCoordinates_le_one : ‖bandJetCoordinates‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro p
  rw [one_mul]
  change ‖(p.1, WithLp.ofLp p.2)‖ ≤ ‖p‖
  exact norm_prod_le_iff.mpr ⟨norm_fst_le p, (pi_norm_le_iff_of_nonneg (norm_nonneg p)).2
    fun i ↦ (PiLp.norm_apply_le p.2 i).trans (norm_snd_le p)⟩

private theorem band_symbol_jets_of_scalar {f : Raw → ℝ}
    {K : Set Space} {y₀ : Space} {J : ℝ} {M : Mat₂}
    (hf : ContDiff ℝ 30 f)
    (hjet : ∀ x r, r ≤ 30 → ‖iteratedFDeriv ℝ r f x‖ ≤ J)
    (hM : ∀ i j, ‖M i j‖ ≤ 1)
    (hext : ∀ y ∉ K, ∀ z : Fin 3 → ℝ, f (y, z) = f (y₀, z)) :
    NarrowWindowSymbolJets K y₀ J
      (fun y z ↦ (f (y, WithLp.ofLp z) : ℂ) • M) := by
  let g := f ∘ bandJetCoordinates
  have hg : ContDiff ℝ 30 g := hf.comp_continuousLinearMap
  let T (i j : Fin 2) := M i j • Complex.ofRealCLM
  have hT (i j : Fin 2) : ‖T i j‖ ≤ 1 := by
    rw [show T i j = M i j • Complex.ofRealCLM from rfl, norm_smul,
      show ‖Complex.ofRealCLM‖ = 1 from Complex.ofRealLI.norm_toContinuousLinearMap, mul_one]
    exact hM i j
  have he (i j : Fin 2) :
      (fun p : Space × Space ↦ ((f (p.1, WithLp.ofLp p.2) : ℂ) • M) i j) = T i j ∘ g := by
    funext p
    change (f (p.1, WithLp.ofLp p.2) : ℂ) * M i j =
      M i j * (f (p.1, WithLp.ofLp p.2) : ℂ)
    exact mul_comm _ _
  refine ⟨fun i j ↦ ?_, fun r hr p i j ↦ ?_, fun y hy z ↦ by rw [hext y hy]⟩
  · rw [he]
    exact ((T i j).contDiff.comp hg).of_le (by norm_num)
  · have hr₃₀ : r ≤ 30 := by omega
    have hr' : (r : ℕ∞ω) ≤ 30 := by exact_mod_cast hr₃₀
    have hcomp : ‖iteratedFDeriv ℝ r g p‖ ≤ ‖iteratedFDeriv ℝ r f (bandJetCoordinates p)‖ := by
      change ‖iteratedFDeriv ℝ r (f ∘ bandJetCoordinates) p‖ ≤ _
      rw [bandJetCoordinates.iteratedFDeriv_comp_right hf p hr']
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) norm_bandJetCoordinates_le_one)
    rw [he]
    exact ((T i j).norm_iteratedFDeriv_comp_left hg.contDiffAt hr').trans
      ((mul_le_of_le_one_left (norm_nonneg _) (hT i j)).trans (hcomp.trans (hjet _ r hr₃₀)))

/-- A smooth radius-two plateau with support in the radius-three strip, as used for the functions
`χ_j` in Lemma 8.14. -/
theorem exists_logBand_narrow_profile :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ u, χ u ∈ Icc (0 : ℝ) 1) ∧
      (∀ u, 3 ≤ |u| → χ u = 0) ∧ (∀ u, |u| ≤ 2 → χ u = 1) := by
  let f (u : ℝ) := 1 - Real.smoothTransition (u - 2)
  have hf : ContDiff ℝ ∞ f :=
    contDiff_const.sub (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
  have hb (u : ℝ) : f u ∈ Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _), sub_le_self _ (Real.smoothTransition.nonneg _)⟩
  have hzero (u : ℝ) (hu : 3 ≤ u) : f u = 0 := by
    dsimp only [f]
    rw [Real.smoothTransition.one_of_one_le (by linarith only [hu]), sub_self]
  have hone (u : ℝ) (hu : u ≤ 2) : f u = 1 := by
    dsimp only [f]
    rw [Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr hu), sub_zero]
  refine ⟨fun u ↦ f u * f (-u), hf.mul (hf.comp contDiff_id.neg), fun u ↦ ?_, ?_, ?_⟩
  · exact ⟨mul_nonneg (hb u).1 (hb (-u)).1,
      (mul_le_of_le_one_left (hb (-u)).1 (hb u).2).trans (hb (-u)).2⟩
  · intro u hu
    change f u * f (-u) = 0
    rcases le_abs.mp hu with h | h
    · rw [hzero u h, zero_mul]
    · rw [hzero (-u) h, mul_zero]
  · intro u hu
    change f u * f (-u) = 1
    obtain ⟨hl, hr⟩ := abs_le.mp hu
    rw [hone u hr, hone (-u) (by linarith only [hl]), one_mul]

/-- The simultaneous narrow cutoff `Q_*` of Lemma 8.14 supplies the `q` jet hypothesis of the narrow
transition estimate. -/
theorem exists_logBand_narrow_cutoff_symbol_jets
    {ι : Type*} {b : ι → Space → Matrix (Fin 3) (Fin 3) ℝ}
    {K : Set Space} {y₀ : Space} {B κ : ℝ} (hB : 0 < B) (hκ : 0 < κ)
    (hb : ∀ t i j, ContDiff ℝ 30 (fun y ↦ b t y i j))
    (hbB : ∀ t i j r, r ≤ 30 → ∀ y, ‖iteratedFDeriv ℝ r (fun z ↦ b t z i j) y‖ ≤ B)
    (hell : ∀ t y (z : Fin 3 → ℝ), κ * ‖z‖ ^ 2 ≤ ∑ i, ∑ j, b t y i j * z i * z j)
    (hext : ∀ t y, y ∉ K → b t y = b t y₀)
    {n w : ℕ → ℝ} (hn : Tendsto n atTop atTop) {α c : ℝ} (hα : 0 < α) (hc : 0 < c)
    (J₀ : ℕ) (hw : ∀ j, c * Real.exp (-(2 * α * n j)) ≤ w j)
    (hw₁ : ∀ j ≥ J₀, w j ≤ 1) (hhigh : ∀ j ≥ J₀, 1 ≤ n j - 3 * w j)
    (hdisj : Pairwise fun i j ↦
      Disjoint (Icc (n i - 4 * w i) (n i + 4 * w i)) (Icc (n j - 4 * w j) (n j + 4 * w j)))
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ₀ : ∀ u, 3 ≤ |u| → χ u = 0) :
    ∃ Λ > (0 : ℝ), ∀ t H, 0 < H → H ≤ 1 →
      NarrowWindowSymbolJets K y₀ (Λ * H ^ (-(1 / 100 : ℝ)))
        (narrowWindowMetricScalar (b t) H
          (narrowGapQ hn hα J₀ w χ graphJoinNarrowTopCutoff H)) := by
  obtain ⟨A, hA, hχB⟩ := exists_plateau_iteratedDeriv_bound hχ
    (a := -3) (b := 3) (by norm_num)
    (fun u hu ↦ hχ₀ u (by rw [abs_of_nonpos (by linarith only [hu])]; linarith only [hu]))
    (fun u hu ↦ hχ₀ u (by rw [abs_of_nonneg (by linarith only [hu])]; exact hu)) 30
  obtain ⟨D, hD, hfreq⟩ := narrowGapFrequency_active_jet_le hB hκ hb hbB hell
    hn hα hw₁ hhigh
  have hψ (u : ℝ) : |graphJoinNarrowTopCutoff u| ≤ 1 := by
    have h := graph_join_log_band_cutoff_spec.2.2.2.1 u
    exact (abs_of_nonneg h.1).trans_le h.2
  let k (t : ι) (H : ℝ) (x : Raw) := narrowGapFrequency (b t) H x.1 x.2
  have hk (t : ι) (H : ℝ) (hH : 0 < H) : ContDiff ℝ 30 (k t H) :=
    contDiff_narrowGapFrequency hH (hb t)
      (fun y z ↦ (mul_nonneg hκ.le (sq_nonneg _)).trans (hell t y z))
  have hχ' : ContDiff ℝ 30 χ := hχ.of_le (by simp)
  -- Apply the common width budget before selecting a time slice.
  obtain ⟨C, hC, hwidth⟩ := narrow_log_pow_mul_inv_width_le
    30 32 (by decide) hn hα hc hw
  let Λ₀ := ((30 : ℕ).factorial : ℝ) * A * D ^ 30 * C
  have hΛ₀ : 0 < Λ₀ := by
    have hDp : 0 < D := zero_lt_one.trans_le hD
    dsimp [Λ₀]
    positivity
  refine ⟨Λ₀, hΛ₀, fun t H hH hH₁ ↦ ?_⟩
  let s := scaledNarrowWindowActive n hn hα J₀ H
  let W := 1 + Real.log (1 / H) / α
  have hW : 1 ≤ W := le_add_of_nonneg_right
    (div_nonneg (Real.log_nonneg ((le_div_iff₀ hH).2 (by simpa))) hα.le)
  have hwpos (j : ℕ) : 0 < w j := (mul_pos hc (Real.exp_pos _)).trans_le (hw j)
  let v (j : ℕ) := graphJoinNarrowTopCutoff (n j / (Real.log (1 / H) / α)) / w j ^ 2
  let g (j : ℕ) (x : Raw) := v j • χ ((k t H x - n j) / w j)
  let f (x : Raw) := ∑ j ∈ s, g j x
  have hg (j : ℕ) : ContDiff ℝ 30 (g j) :=
    (hχ'.comp (((hk t H hH).sub contDiff_const).div_const _)).const_smul _
  have hf : ContDiff ℝ 30 f := ContDiff.sum fun j _ ↦ hg j
  have hval (y : Space) (z : Fin 3 → ℝ) :
      f (y, z) = narrowGapQ hn hα J₀ w χ graphJoinNarrowTopCutoff H
        (narrowGapFrequency (b t) H y z) := rfl
  have hbound (x : Raw) (r : ℕ) (hr : r ≤ 30) :
      ‖iteratedFDeriv ℝ r f x‖ ≤ Λ₀ * H ^ (-(1 / 100 : ℝ)) := by
    have hzero (j : ℕ) (hj : 3 * w j < |k t H x - n j|) :
        iteratedFDeriv ℝ r (g j) x = 0 := by
      have habs : ContinuousAt (fun y ↦ |k t H y - n j|) x :=
        (((hk t H hH).continuous.continuousAt).sub continuousAt_const).abs
      have he : g j =ᶠ[𝓝 x] fun _ ↦ 0 := by
        filter_upwards [ContinuousAt.eventually_lt continuousAt_const habs hj] with y hy
        have hu : 3 ≤ |(k t H y - n j) / w j| := by
          rw [abs_div, abs_of_pos (hwpos j), le_div_iff₀ (hwpos j)]
          exact hy.le
        simp only [g, hχ₀ _ hu, smul_zero]
      rw [(he.iteratedFDeriv ℝ r).eq_of_nhds]
      simp
    have hins (j : ℕ) (hj : |k t H x - n j| ≤ 3 * w j) :
        k t H x ∈ Icc (n j - 4 * w j) (n j + 4 * w j) := by
      obtain ⟨hl, hu⟩ := abs_le.mp hj
      exact ⟨by linarith only [hl, hwpos j], by linarith only [hu, hwpos j]⟩
    unfold f
    rw [iteratedFDeriv_fun_sum_apply (fun j _ ↦ (hg j).contDiffAt.of_le (by exact_mod_cast hr))]
    by_cases hs : ∃ j ∈ s, |k t H x - n j| ≤ 3 * w j
    · obtain ⟨j, hj, hx⟩ := hs
      rw [Finset.sum_eq_single_of_mem j hj (fun i _ hij ↦ hzero i
        (lt_of_not_ge fun hi ↦ (Set.disjoint_left.mp (hdisj hij)) (hins i hi) (hins j hx)))]
      have hwj := hw₁ j (mem_scaledNarrowWindowActive.mp hj).1
      have hL : 1 ≤ D * W / w j := (one_le_div (hwpos j)).2
        (hwj.trans (one_le_mul_of_one_le_of_one_le hD hW))
      have hp := norm_iteratedFDeriv_narrow_profile_le (k := k t H) (g := χ)
        (x := x) (n := n j) (r := r) (D := D * W) (hwpos j) hwj
        ((hk t H hH).contDiffAt.of_le (by exact_mod_cast hr)) (hχ'.contDiffAt.of_le (by exact_mod_cast hr))
        (fun i hi ↦ hχB i (hi.trans hr) _) (fun i hi hir ↦ hfreq t H hH hH₁ j hj x hx i hi (hir.trans hr))
      have hv : |v j| ≤ (w j)⁻¹ ^ 2 := by
        dsimp only [v]
        rw [abs_div, abs_of_nonneg (sq_nonneg (w j)), inv_pow, ← one_div]
        exact div_le_div_of_nonneg_right (hψ _) (sq_nonneg _)
      unfold g
      have hprof : ContDiffAt ℝ r (fun y ↦ χ ((k t H y - n j) / w j)) x :=
        ((hχ'.comp (((hk t H hH).sub contDiff_const).div_const (w j))).contDiffAt).of_le
          (by exact_mod_cast hr)
      rw [iteratedFDeriv_const_smul_apply' hprof, norm_smul, Real.norm_eq_abs]
      calc
        _ ≤ (w j)⁻¹ ^ 2 * ((r.factorial : ℝ) * A * (D * W / w j) ^ r) :=
          mul_le_mul hv hp (norm_nonneg _) (by positivity)
        _ ≤ (w j)⁻¹ ^ 2 * (((30 : ℕ).factorial : ℝ) * A * (D * W / w j) ^ 30) := by
          have hfac : (r.factorial : ℝ) ≤ (30 : ℕ).factorial := by
            exact_mod_cast Nat.factorial_le hr
          gcongr
        _ = ((30 : ℕ).factorial : ℝ) * A * D ^ 30 * (W ^ 30 * (w j)⁻¹ ^ 32) := by
          rw [div_eq_mul_inv, mul_pow, mul_pow, show (32 : ℕ) = 2 + 30 by decide, pow_add]
          ring
        _ ≤ ((30 : ℕ).factorial : ℝ) * A * D ^ 30 * (C * H ^ (-(1 / 100 : ℝ))) :=
          mul_le_mul_of_nonneg_left (hwidth hH hH₁ hj) (by positivity)
        _ = _ := by unfold Λ₀; ring
    · rw [Finset.sum_eq_zero (fun j hj ↦ hzero j (lt_of_not_ge fun hx ↦ hs ⟨j, hj, hx⟩)), norm_zero]
      positivity
  change NarrowWindowSymbolJets K y₀ _ (fun y z ↦ (f (y, WithLp.ofLp z) : ℂ) • (1 : Mat₂))
  refine band_symbol_jets_of_scalar hf hbound (fun i j ↦ ?_) (fun y hy z ↦ ?_)
  · by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  · rw [hval, hval]
    simp only [narrowGapFrequency, hext t y hy]

private theorem band_mul_jet_le {f g : Raw → ℝ} {x : Raw} {r : ℕ}
    {A B L : ℝ} (hr : r ≤ 30) (hf : ContDiff ℝ 30 f) (hg : ContDiff ℝ 30 g)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (ha : ∀ i ≤ r, ‖iteratedFDeriv ℝ i f x‖ ≤ A * L ^ i)
    (hb : ∀ i ≤ r, ‖iteratedFDeriv ℝ i g x‖ ≤ B * L ^ i) :
    ‖iteratedFDeriv ℝ r (fun y ↦ f y * g y) x‖ ≤ 2 ^ (30 : ℕ) * A * B * L ^ r := by
  refine (norm_iteratedFDeriv_mul_le hf hg x (by exact_mod_cast hr)).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) * (A * B * L ^ r) := by
      apply Finset.sum_le_sum
      intro i hi
      have hir := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      calc
        _ ≤ (A * L ^ i) * (B * L ^ (r - i)) :=
          mul_le_mul (ha i hir) (hb _ (Nat.sub_le _ _)) (norm_nonneg _) (by positivity)
        _ = _ := by rw [mul_mul_mul_comm, ← pow_add, Nat.add_sub_of_le hir]
    _ = (2 : ℝ) ^ r * (A * B * L ^ r) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ 2 ^ (30 : ℕ) * (A * B * L ^ r) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hr) (by positivity)
    _ = _ := by ring

/-- The adjacent-edge sum, optionally weighted by the squared widths to
form the quotient used in the narrow transition module. -/
@[expose] def LogBandQuotientJets.edgeSum (divide : Bool) (s : Finset ℕ) (L : ℕ) (F : ℝ → ℝ)
    (n w : ℕ → ℝ) (α H k r : ℝ) (P : Space → Space → ℝ) (y z : Space) : ℝ :=
  let N := Real.log (1 / H) / α
  let A j := if j ∈ s then graphJoinBandTopCutoff (n j / N) * P y ((n j)⁻¹ • z) else 0
  let d j := deriv F ((k - n j) / w j) * (k * r / w j)
  ∑ j ∈ Finset.range (L + 1), (if divide then w j ^ 2 else 1) *
    (((if j < L then A j else 0) - (if j = 0 then 0 else A (j - 1))) * d j)

/-- The expanded formula for `logBandNarrowQuotient`. -/
@[expose] def LogBandQuotientJets.quotient := LogBandQuotientJets.edgeSum true

/-- The undivided sum recovers the differentiated band row when the prefix
contains the frozen bands. -/
theorem logBand_edgeSum_false_eq (s : Finset ℕ) (L : ℕ) (hs : s ⊆ Finset.range L)
    (F : ℝ → ℝ) (n w : ℕ → ℝ) (α H k r : ℝ) (P : Space → Space → ℝ) (y z : Space) :
    let N := Real.log (1 / H) / α
    let d j := deriv F ((k - n j) / w j) * (k * r / w j)
    LogBandQuotientJets.edgeSum false s L F n w α H k r P y z =
      ∑ j ∈ s, graphJoinBandTopCutoff (n j / N) *
        ((d j - d (j + 1)) * P y ((n j)⁻¹ • z)) := by
  intro N d
  let A j := if j ∈ s then graphJoinBandTopCutoff (n j / N) * P y ((n j)⁻¹ • z) else 0
  calc
    _ = ∑ j ∈ Finset.range L, A j * (d j - d (j + 1)) := by
      rw [logBand_sum_edges]
      simp only [LogBandQuotientJets.edgeSum, Bool.false_eq_true, ite_false, one_mul, A, N, d]
    _ = ∑ j ∈ s, A j * (d j - d (j + 1)) := by
      symm
      exact Finset.sum_subset hs (fun j _ hj ↦ by simp only [A, ite_eq_right hj, zero_mul])
    _ = _ := Finset.sum_congr rfl (fun j hj ↦ by simp only [A, ite_eq_left hj]; ring)

/-- The adjacent-edge row (8.32) and its quotient by the narrow cutoff have the jet budget used by
the narrow transition estimate. The input probe jets are for the sampled carrier alone, and the
input rate jets are for the logarithmic rate alone. -/
theorem exists_logBand_narrow_edge_symbol_jets
    {ι : Type*} {b : ι → Space → Matrix (Fin 3) (Fin 3) ℝ}
    {K : Set Space} {B κ U V : ℝ} (hB : 0 < B) (hκ : 0 < κ) (hU : 0 < U) (hV : 0 < V)
    (hb : ∀ t i j, ContDiff ℝ 30 (fun y ↦ b t y i j))
    (hbB : ∀ t i j r, r ≤ 30 → ∀ y, ‖iteratedFDeriv ℝ r (fun z ↦ b t z i j) y‖ ≤ B)
    (hell : ∀ t y (z : Fin 3 → ℝ), κ * ‖z‖ ^ 2 ≤ ∑ i, ∑ j, b t y i j * z i * z j)
    {n w : ℕ → ℝ} (hn : Tendsto n atTop atTop) {α c : ℝ} (hα : 0 < α) (hc : 0 < c)
    (J₀ : ℕ) (hw : ∀ j, c * Real.exp (-(2 * α * n j)) ≤ w j)
    (hw₁ : ∀ j ≥ J₀, w j ≤ 1) (hhigh : ∀ j ≥ J₀, 1 ≤ n j - 3 * w j)
    (hratio : ∀ j, n (j + 1) ≤ 2 * n j)
    (hdisj : Pairwise fun i j ↦
      Disjoint (Icc (n i - 4 * w i) (n i + 4 * w i)) (Icc (n j - 4 * w j) (n j + 4 * w j)))
    (s : ι → Finset ℕ) (L : ι → ℕ)
    (hs₀ : ∀ t j, j ∈ s t → J₀ ≤ j)
    (P : ι → Space → Space → ℝ) (R : ι → ℝ → Raw → ℝ)
    (hP : ∀ t j, ContDiff ℝ 30
      (fun x : Raw ↦ P t x.1 ((n j)⁻¹ • WithLp.toLp 2 x.2)))
    (hPB : ∀ t j i, i ≤ 30 → ∀ x, ‖iteratedFDeriv ℝ i
      (fun y : Raw ↦ P t y.1 ((n j)⁻¹ • WithLp.toLp 2 y.2)) x‖ ≤ U)
    (hP₀ : ∀ t y, y ∉ K → ∀ z, P t y z = 0)
    (hR : ∀ t H, 0 < H → H < 1 → ContDiff ℝ 30 (R t H))
    (hRB : ∀ t H, 0 < H → H < 1 → ∀ x : Raw,
      1 ≤ narrowGapFrequency (b t) H x.1 x.2 →
      ∀ i ≤ 30, ‖iteratedFDeriv ℝ i (R t H) x‖ ≤ V) :
    ∃ Λ > (0 : ℝ), ∀ divide t H y₀, 0 < H → H < 1 → y₀ ∉ K →
      NarrowWindowSymbolJets K y₀ (Λ * H ^ (-(1 / 100 : ℝ)))
        (fun y z ↦ (LogBandQuotientJets.edgeSum divide (s t) (L t) graphJoinBandStep n w α H
          (narrowGapFrequency (b t) H y (WithLp.ofLp z)) (R t H (y, WithLp.ofLp z))
          (P t) y z : ℂ) • hillCurrentMatrix) := by
  obtain ⟨hf, hf₀, A, hA, hfB⟩ := graph_join_band_step_deriv_spec
  obtain ⟨D, hD, hfreq⟩ := narrowGapFrequency_active_jet_le hB hκ hb hbB hell
    hn hα hw₁ hhigh
  obtain ⟨C, hC, hwidth⟩ := narrow_log_pow_mul_inv_width_le
    31 31 (by decide) hn hα hc hw
  let B₀ : ℝ := 2 ^ (30 : ℕ) * (2 * U) * (2 ^ (30 : ℕ) * 4 * V)
  let Λ := ((30 : ℕ).factorial : ℝ) * A * B₀ * (2 * D) ^ 30 * C
  have hDp : 0 < D := zero_lt_one.trans_le hD
  have hB₀ : 0 < B₀ := by dsimp [B₀]; positivity
  refine ⟨Λ, by dsimp [Λ]; positivity, ?_⟩
  intro divide t H y₀ hH hH₁ hy₀
  let N := Real.log (1 / H) / α
  let W := 1 + N
  have hN : 0 < N :=
    div_pos (Real.log_pos ((lt_div_iff₀ hH).2 (by simpa using hH₁))) hα
  have hW : 1 ≤ W := le_add_of_nonneg_right hN.le
  have hDW : 1 ≤ D * W := one_le_mul_of_one_le_of_one_le hD hW
  have hDW₀ : 0 ≤ D * W := zero_le_one.trans hDW
  let k (x : Raw) := narrowGapFrequency (b t) H x.1 x.2
  have hk : ContDiff ℝ 30 k := contDiff_narrowGapFrequency hH (hb t)
    (fun y z ↦ (mul_nonneg hκ.le (sq_nonneg _)).trans (hell t y z))
  have hwpos (j : ℕ) : 0 < w j := (mul_pos hc (Real.exp_pos _)).trans_le (hw j)
  obtain ⟨_, _, hφ, _, _, hφ₀, _, _⟩ := graph_join_log_band_cutoff_spec
  let p (j : ℕ) (x : Raw) := P t x.1 ((n j)⁻¹ • WithLp.toLp 2 x.2)
  let a (j : ℕ) (x : Raw) := if j ∈ s t then graphJoinBandTopCutoff (n j / N) * p j x else 0
  let d (j : ℕ) (x : Raw) :=
    (if j < L t then a j x else 0) - (if j = 0 then 0 else a (j - 1) x)
  have ha (j : ℕ) : ContDiff ℝ 30 (a j) ∧
      ∀ i ≤ 30, ∀ x, ‖iteratedFDeriv ℝ i (a j) x‖ ≤ U := by
    by_cases hj : j ∈ s t
    · have he : a j = fun x ↦ graphJoinBandTopCutoff (n j / N) • p j x := by
        funext x
        simp only [a, ite_eq_left hj, smul_eq_mul]
      rw [he]
      refine ⟨(hP t j).const_smul _, fun i hi x ↦ ?_⟩
      rw [iteratedFDeriv_const_smul_apply' ((hP t j).contDiffAt.of_le (by exact_mod_cast hi)),
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (hφ _).1]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hφ _).2).trans (hPB t j i hi x)
    · have he : a j = 0 := by funext x; simp [a, hj]
      rw [he]
      exact ⟨contDiff_const, fun i hi x ↦ by simpa only [iteratedFDeriv_zero, Pi.zero_apply, norm_zero] using hU.le⟩
  have hd (j : ℕ) : ContDiff ℝ 30 (d j) ∧
      ∀ i ≤ 30, ∀ x, ‖iteratedFDeriv ℝ i (d j) x‖ ≤ 2 * U := by
    let f : Raw → ℝ := if j < L t then a j else 0
    let g : Raw → ℝ := if j = 0 then 0 else a (j - 1)
    have hz : ContDiff ℝ 30 (0 : Raw → ℝ) ∧
        ∀ i ≤ 30, ∀ x : Raw, ‖iteratedFDeriv ℝ i (0 : Raw → ℝ) x‖ ≤ U :=
      ⟨contDiff_const, fun i hi x ↦ by simpa only [iteratedFDeriv_zero, Pi.zero_apply, norm_zero] using hU.le⟩
    have h₁ : ContDiff ℝ 30 f ∧ ∀ i ≤ 30, ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ U := by
      by_cases h : j < L t
      · simpa only [f, ite_eq_left h] using ha j
      · simpa only [f, ite_eq_right h] using hz
    have h₂ : ContDiff ℝ 30 g ∧ ∀ i ≤ 30, ∀ x, ‖iteratedFDeriv ℝ i g x‖ ≤ U := by
      by_cases h : j = 0
      · simpa only [g, ite_eq_left h] using hz
      · simpa only [g, ite_eq_right h] using ha (j - 1)
    have he : d j = f - g := by
      funext x
      dsimp only [d, f, g, Pi.sub_apply]
      rw [apply_ite (fun (u : Raw → ℝ) ↦ u x), apply_ite (fun (u : Raw → ℝ) ↦ u x)]
      rfl
    rw [he]
    refine ⟨h₁.1.sub h₂.1, fun i hi x ↦ ?_⟩
    have hi' : (i : ℕ∞ω) ≤ 30 := by exact_mod_cast hi
    rw [iteratedFDeriv_sub_apply (h₁.1.contDiffAt.of_le hi') (h₂.1.contDiffAt.of_le hi')]
    exact (norm_sub_le _ _).trans ((add_le_add (h₁.2 i hi x) (h₂.2 i hi x)).trans_eq (by ring))
  let u (j : ℕ) (x : Raw) := d j x * (k x * R t H x)
  have hu (j : ℕ) : ContDiff ℝ 30 (u j) := (hd j).1.mul (hk.mul (hR t H hH hH₁))
  let active := scaledNarrowWindowActive n hn hα J₀ H
  have hInactive (j : ℕ) (hj : j ∉ active) (x : Raw) : d j x = 0 := by
    by_contra hne
    have hj₀ : J₀ ≤ j := by
      by_contra! hlt
      have hz (i : ℕ) (hi : i < J₀) : a i x = 0 :=
        ite_eq_right fun hm ↦ (not_lt_of_ge (hs₀ t i hm)) hi
      apply hne
      simp only [d, hz j hlt, hz (j - 1) (by omega), ite_self, sub_self]
    have hcj := logBand_edge_center_le_of_adjacent_coeff hN
      (by norm_num [narrowWindowB]) hφ₀ hratio (s t) (L t) j
      (fun q : Space × Space ↦ P t q.1 q.2) x.1 (WithLp.toLp 2 x.2) hne
    apply hj
    exact mem_scaledNarrowWindowActive.mpr ⟨hj₀, hcj.trans
      (mul_le_mul_of_nonneg_right (by norm_num [narrowWindowB]) hN.le)⟩
  let v (j : ℕ) := (if divide then w j ^ 2 else 1) / w j
  let g (j : ℕ) (x : Raw) :=
    v j • (deriv graphJoinBandStep ((k x - n j) / w j) • u j x)
  have hg (j : ℕ) : ContDiff ℝ 30 (g j) :=
    ((hf.comp ((hk.sub contDiff_const).div_const _)).smul (hu j)).const_smul _
  let f (x : Raw) := ∑ j ∈ Finset.range (L t + 1), g j x
  have hfs : ContDiff ℝ 30 f := ContDiff.sum fun j _ ↦ hg j
  have hv (y : Space) (z : Fin 3 → ℝ) :
      f (y, z) = LogBandQuotientJets.edgeSum divide (s t) (L t) graphJoinBandStep n w α H
        (narrowGapFrequency (b t) H y z) (R t H (y, z)) (P t) y (WithLp.toLp 2 z) := by
    unfold f LogBandQuotientJets.edgeSum
    dsimp only
    apply Finset.sum_congr rfl
    intro j _
    simp only [g, v, smul_eq_mul, u, d, a, p, k, N]
    field_simp [(hwpos j).ne']
  have hjet (x : Raw) (r : ℕ) (hr : r ≤ 30) :
      ‖iteratedFDeriv ℝ r f x‖ ≤ Λ * H ^ (-(1 / 100 : ℝ)) := by
    have hzero (j : ℕ) (hj : 3 * w j < |k x - n j|) :
        iteratedFDeriv ℝ r (g j) x = 0 := by
      have hz := iteratedFDeriv_narrow_profile_smul_eq_zero (U := u j)
        (hwpos j) hk.continuous.continuousAt hf₀ hj r
      unfold g
      have hprof : ContDiffAt ℝ r
          (fun y ↦ deriv graphJoinBandStep ((k y - n j) / w j) • u j y) x :=
        (((hf.comp ((hk.sub contDiff_const).div_const (w j))).smul
          (hu j)).contDiffAt.of_le (by exact_mod_cast hr))
      rw [iteratedFDeriv_const_smul_apply' hprof, hz, smul_zero]
    have hnot (j : ℕ) (hj : j ∉ active) : iteratedFDeriv ℝ r (g j) x = 0 := by
      have he : g j = fun _ ↦ 0 := by
        funext y
        simp only [g, u, hInactive j hj y, zero_mul, smul_zero]
      rw [he]
      simp
    have hins (j : ℕ) (hj : |k x - n j| ≤ 3 * w j) :
        k x ∈ Icc (n j - 4 * w j) (n j + 4 * w j) := by
      obtain ⟨hl, hh⟩ := abs_le.mp hj
      exact ⟨by linarith only [hl, hwpos j], by linarith only [hh, hwpos j]⟩
    let S := Finset.range (L t + 1) ∩ active
    unfold f
    rw [iteratedFDeriv_fun_sum_apply (fun j _ ↦ (hg j).contDiffAt.of_le (by exact_mod_cast hr))]
    rw [← Finset.sum_subset (show S ⊆ Finset.range (L t + 1) from Finset.inter_subset_left)
      (fun j hj hjs ↦ hnot j (fun ha ↦ hjs (Finset.mem_inter.mpr ⟨hj, ha⟩)))]
    by_cases hex : ∃ j ∈ S, |k x - n j| ≤ 3 * w j
    · obtain ⟨j, hj, hx⟩ := hex
      have hja : j ∈ active := (Finset.mem_inter.mp hj).2
      rw [Finset.sum_eq_single_of_mem j hj (fun i _ hij ↦ hzero i
        (lt_of_not_ge fun hi ↦ (Set.disjoint_left.mp (hdisj hij)) (hins i hi) (hins j hx)))]
      obtain ⟨hj₀, hjN⟩ := mem_scaledNarrowWindowActive.mp hja
      have hwj := hw₁ j hj₀
      have hk₁ : 1 ≤ k x := (hhigh j hj₀).trans (by linarith only [(abs_le.mp hx).1])
      have hkW : k x ≤ 4 * W := by
        have hnN := hjN.trans (mul_le_of_le_one_left hN.le (by norm_num [narrowWindowB]))
        dsimp only [W]
        linarith only [hnN, hwj, (abs_le.mp hx).2, hN]
      have hkB (i : ℕ) (hi : i ≤ 30) : ‖iteratedFDeriv ℝ i k x‖ ≤ (4 * W) * (D * W) ^ i := by
        by_cases hi₀ : i = 0
        · subst i
          simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs,
            abs_of_nonneg (zero_le_one.trans hk₁), pow_zero, mul_one] using hkW
        · exact (hfreq t H hH hH₁.le j hja x hx i (by omega) hi).trans
            (le_mul_of_one_le_left (pow_nonneg hDW₀ _) (by linarith only [hW]))
      have hkr (i : ℕ) (hi : i ≤ 30) :
          ‖iteratedFDeriv ℝ i (fun y ↦ k y * R t H y) x‖ ≤
            2 ^ (30 : ℕ) * (4 * W) * V * (D * W) ^ i :=
        band_mul_jet_le hi hk (hR t H hH hH₁) (by positivity) hV.le hDW₀
          (fun l hl ↦ hkB l (hl.trans hi)) (fun l hl ↦
            (hRB t H hH hH₁ x hk₁ l (hl.trans hi)).trans
              (le_mul_of_one_le_right hV.le (one_le_pow₀ hDW)))
      have huB (i : ℕ) (hi : i ≤ 30) :
          ‖iteratedFDeriv ℝ i (u j) x‖ ≤ B₀ * W * (D * W) ^ i := by
        calc
          _ ≤ 2 ^ (30 : ℕ) * (2 * U) * (2 ^ (30 : ℕ) * (4 * W) * V) * (D * W) ^ i :=
            band_mul_jet_le hi (hd j).1 (hk.mul (hR t H hH hH₁)) (by positivity)
              (by positivity) hDW₀
              (fun l hl ↦ ((hd j).2 l (hl.trans hi) x).trans
                (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hDW)))
              (fun l hl ↦ hkr l (hl.trans hi))
          _ = _ := by unfold B₀; ring
      let F (y : Raw) := deriv graphJoinBandStep ((k y - n j) / w j)
      let M := D * W / w j
      have hM : 1 ≤ M := (one_le_div (hwpos j)).2 (hwj.trans hDW)
      have hM₀ : 0 ≤ M := zero_le_one.trans hM
      have hF : ContDiff ℝ 30 F := hf.comp ((hk.sub contDiff_const).div_const _)
      have hFB (i : ℕ) (hi : i ≤ r) :
          ‖iteratedFDeriv ℝ i F x‖ ≤ ((30 : ℕ).factorial : ℝ) * A * M ^ i := by
        have hi₃₀ := hi.trans hr
        have h := norm_iteratedFDeriv_narrow_profile_le (k := k) (g := deriv graphJoinBandStep)
          (x := x) (n := n j) (r := i) (D := D * W) (hwpos j) hwj
          (hk.contDiffAt.of_le (by exact_mod_cast hi₃₀)) (hf.contDiffAt.of_le (by exact_mod_cast hi₃₀))
          (fun l hl ↦ hfB l (hl.trans hi₃₀) _)
          (fun l hl hli ↦ hfreq t H hH hH₁.le j hja x hx l hl (hli.trans hi₃₀))
        exact h.trans (by
          have hfac : (i.factorial : ℝ) ≤ (30 : ℕ).factorial := by
            exact_mod_cast Nat.factorial_le hi₃₀
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfac hA.le)
            (pow_nonneg hM₀ _))
      have hprod := band_mul_jet_le hr hF (hu j)
        (by positivity : 0 ≤ ((30 : ℕ).factorial : ℝ) * A) (by positivity : 0 ≤ B₀ * W) hM₀
        hFB (fun i hi ↦ (huB i (hi.trans hr)).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hDW₀ (le_div_self hDW₀ (hwpos j) hwj) _) (by positivity)))
      have hFp : ContDiffAt ℝ r (fun y ↦ F y • u j y) x :=
        (hF.smul (hu j)).contDiffAt.of_le (by exact_mod_cast hr)
      have hvB : |v j| ≤ (w j)⁻¹ := by
        dsimp only [v]
        rw [abs_div, abs_of_pos (hwpos j), ← one_div]
        apply div_le_div_of_nonneg_right _ (hwpos j).le
        cases divide
        · simp
        · simpa only [Bool.true_eq, ite_true, abs_of_nonneg (sq_nonneg (w j)), one_pow] using
            pow_le_pow_left₀ (hwpos j).le hwj 2
      change ‖iteratedFDeriv ℝ r (fun y ↦ v j • (F y • u j y)) x‖ ≤ _
      rw [iteratedFDeriv_const_smul_apply' hFp, norm_smul, Real.norm_eq_abs]
      calc
        _ ≤ (w j)⁻¹ * (2 ^ (30 : ℕ) * (((30 : ℕ).factorial : ℝ) * A) * (B₀ * W) * M ^ r) :=
          mul_le_mul hvB (by simpa only [smul_eq_mul] using hprod) (norm_nonneg _)
            (inv_nonneg.mpr (hwpos j).le)
        _ ≤ (w j)⁻¹ * (2 ^ (30 : ℕ) * (((30 : ℕ).factorial : ℝ) * A) * (B₀ * W) * M ^ 30) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM hr)
            (by positivity)) (inv_nonneg.mpr (hwpos j).le)
        _ = ((30 : ℕ).factorial : ℝ) * A * B₀ * (2 * D) ^ 30 * (W ^ 31 * (w j)⁻¹ ^ 31) := by
          simp only [M, div_eq_mul_inv, mul_pow, show (31 : ℕ) = 30 + 1 by decide,
            pow_add, pow_one]
          ring
        _ ≤ ((30 : ℕ).factorial : ℝ) * A * B₀ * (2 * D) ^ 30 * (C * H ^ (-(1 / 100 : ℝ))) :=
          mul_le_mul_of_nonneg_left (hwidth hH hH₁.le hja) (by positivity)
        _ = _ := by unfold Λ; ring
    · rw [Finset.sum_eq_zero (fun j hj ↦ hzero j (lt_of_not_ge fun hx ↦ hex ⟨j, hj, hx⟩)), norm_zero]
      positivity
  have hM (i j : Fin 2) : ‖hillCurrentMatrix i j‖ ≤ 1 := by
    fin_cases i <;> fin_cases j <;> norm_num [hillCurrentMatrix, norm_div, norm_mul, Complex.norm_I]
  have hzero (y : Space) (hy : y ∉ K) (z : Fin 3 → ℝ) : f (y, z) = 0 := by
    rw [hv]
    simp [LogBandQuotientJets.edgeSum, hP₀ t y hy]
  have hjets := band_symbol_jets_of_scalar (M := hillCurrentMatrix) hfs hjet hM
    (fun y hy z ↦ (hzero y hy z).trans (hzero y₀ hy₀ z).symm)
  have heq : (fun y z ↦ (f (y, WithLp.ofLp z) : ℂ) • hillCurrentMatrix) =
      (fun y z ↦ (LogBandQuotientJets.edgeSum divide (s t) (L t) graphJoinBandStep n w α H
        (narrowGapFrequency (b t) H y (WithLp.ofLp z)) (R t H (y, WithLp.ofLp z))
        (P t) y z : ℂ) • hillCurrentMatrix) := by
    funext y z
    rw [hv]
  exact heq ▸ hjets

/-- For the actual carrier probe and quadratic material rate in Section 8.9, no separate carrier or
rate jet budget is needed. Only the spatial jets of the metric and its transported coefficient enter
the estimate. -/
theorem exists_graph_join_logBand_narrow_quotient_symbol_jets
    {ι : Type*} {b T : ι → Space → Matrix (Fin 3) (Fin 3) ℝ}
    {B κ : ℝ} (hB : 0 < B) (hκ : 0 < κ)
    (hb : ∀ t i j, ContDiff ℝ 30 (fun y ↦ b t y i j))
    (hT : ∀ t i j, ContDiff ℝ 30 (fun y ↦ T t y i j))
    (hbB : ∀ t i j r, r ≤ 30 → ∀ y, ‖iteratedFDeriv ℝ r (fun z ↦ b t z i j) y‖ ≤ B)
    (hTB : ∀ t i j r, r ≤ 30 → ∀ y, ‖iteratedFDeriv ℝ r (fun z ↦ T t z i j) y‖ ≤ B)
    (hell : ∀ t y (z : Fin 3 → ℝ), κ * ‖z‖ ^ 2 ≤ ∑ i, ∑ j, b t y i j * z i * z j)
    {n w : ℕ → ℝ} (hn : Tendsto n atTop atTop) {α c : ℝ} (hα : 0 < α) (hc : 0 < c)
    (J₀ : ℕ) (hw : ∀ j, c * Real.exp (-(2 * α * n j)) ≤ w j)
    (hw₁ : ∀ j ≥ J₀, w j ≤ 1) (hhigh : ∀ j ≥ J₀, 1 ≤ n j - 3 * w j)
    (hn₁ : ∀ j, 1 ≤ n j) (hratio : ∀ j, n (j + 1) ≤ 2 * n j)
    (hdisj : Pairwise fun i j ↦
      Disjoint (Icc (n i - 4 * w i) (n i + 4 * w i)) (Icc (n j - 4 * w j) (n j + 4 * w j)))
    (s : ι → Finset ℕ) (L : ι → ℕ) (hs₀ : ∀ t j, j ∈ s t → J₀ ≤ j)
    {K : Set Space} {q : WeylTestAmbient → ℝ} (hq : ContDiff ℝ ∞ q)
    (hqK : HasCompactSupport q)
    (hq₀ : ∀ (τ : WeylPhaseAmbient × (ℝ × ℝ)) y, y ∉ K → ∀ z, q (τ.1, y, z, τ.2) = 0)
    (τ : ι → WeylPhaseAmbient × (ℝ × ℝ)) (δ : ℝ) :
    ∃ Λ > (0 : ℝ), ∀ t H y₀, 0 < H → H < 1 → y₀ ∉ K →
      NarrowWindowSymbolJets K y₀ (Λ * H ^ (-(1 / 100 : ℝ)))
        (fun y z ↦ (LogBandQuotientJets.quotient (s t) (L t) graphJoinBandStep n w α H
          (narrowGapFrequency (b t) H y (WithLp.ofLp z))
          (narrowGapQuadraticLogRate (b t) (T t) δ H y (WithLp.ofLp z))
          (fun u v ↦ graphJoinCarrierProbe q (τ t) (u, v)) y z : ℂ) • hillCurrentMatrix) := by
  obtain ⟨U, hU, hprobe⟩ := exists_graph_join_carrier_probe_jet_bound hq hqK hn₁
  obtain ⟨V, hV, hrate⟩ := narrowGapQuadraticLogRate_jet_le hB hκ hb hT hbB hTB hell δ
  obtain ⟨Λ, hΛ, hjet⟩ := exists_logBand_narrow_edge_symbol_jets hB hκ
    (add_pos_of_nonneg_of_pos hU zero_lt_one)
    hV hb hbB hell hn hα hc J₀ hw hw₁ hhigh hratio hdisj s L hs₀
    (fun t y z ↦ graphJoinCarrierProbe q (τ t) (y, z))
    (fun t H x ↦ narrowGapQuadraticLogRate (b t) (T t) δ H x.1 x.2)
    (fun t j ↦ (hprobe (τ t) j).1)
    (fun t j r hr x ↦ ((hprobe (τ t) j).2 r hr x).trans
      (le_add_of_nonneg_right zero_le_one)) (fun t y hy z ↦ hq₀ (τ t) y hy z)
    (fun t H hH _ ↦ (hrate t H hH).1) (fun t H hH _ ↦ (hrate t H hH).2)
  exact ⟨Λ, hΛ, hjet true⟩

end NLW
