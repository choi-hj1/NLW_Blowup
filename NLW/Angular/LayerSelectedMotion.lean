module

public import NLW.Angular.LayerTraceAbsorption
public import NLW.Angular.LayerSphericalOutgoingPrimitive

import NLW.Angular.LayerRoundCoefficientJets
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Motion of the layer graph on a logarithmic slab -/

public section

open Filter Set
open scoped Topology ContDiff BigOperators

namespace NLW

/-- A fixed polynomial logarithmic loss tends to zero after multiplication by the layer scale. -/
theorem tendsto_layer_epsilon_mul_log_weight (b : ℕ) :
    Tendsto (fun ε : ℝ ↦ ε * (1 + |Real.log ε|) ^ b) (𝓝[>] 0) (𝓝 0) := by
  have hlog := Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have hshift : Tendsto (fun ε : ℝ ↦ 1 + Real.log ε⁻¹) (𝓝[>] 0) atTop :=
    tendsto_atTop_mono (fun _ ↦ le_add_of_nonneg_left zero_le_one) hlog
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero b).comp hshift).const_mul (Real.exp 1)
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with ε hε hε₁
  have hεpos : 0 < ε := hε
  have hlogε : Real.log ε ≤ 0 := Real.log_nonpos hεpos.le (show ε < 1 from hε₁).le
  simp only [Function.comp_apply, abs_of_nonpos hlogε, Real.log_inv]
  rw [show -(1 + -Real.log ε) = Real.log ε - 1 by ring, Real.exp_sub,
    Real.exp_log hεpos]
  field_simp

/-- Every fixed radial polynomial budget becomes small uniformly on a closed logarithmic slab. -/
theorem eventually_layer_epsilon_mul_radial_weight_lt
    {L R C δ : ℝ} (hL : 0 ≤ L) (hR : 0 ≤ R) (hC : 0 ≤ C) (hδ : 0 < δ) (b : ℕ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε ∧ ε ≤ 1 ∧
      ∀ r ∈ Icc (-L * Real.log ε⁻¹) R, ε * (C * (1 + |r|) ^ b) < δ := by
  have hh := (tendsto_layer_epsilon_mul_log_weight b).const_mul (C * (1 + L + R) ^ b)
  rw [mul_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds hδ), self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with ε hs hε hε₁
  have hεpos : 0 < ε := hε
  refine ⟨hεpos, (show ε < 1 from hε₁).le, fun r hr ↦ ?_⟩
  have hlog : Real.log ε⁻¹ = |Real.log ε| := by
    rw [Real.log_inv, abs_of_nonpos (Real.log_nonpos hεpos.le (show ε < 1 from hε₁).le)]
  have hr' : |r| ≤ L * |Real.log ε| + R := by
    have hl := hr.1
    rw [hlog, neg_mul] at hl
    have ht := hr.2
    exact abs_le.mpr ⟨by linarith, by linarith [mul_nonneg hL (abs_nonneg (Real.log ε))]⟩
  have hweight : 1 + |r| ≤ (1 + L + R) * (1 + |Real.log ε|) := by
    nlinarith only [hr', hL, abs_nonneg (Real.log ε), mul_nonneg hR (abs_nonneg (Real.log ε))]
  calc
    ε * (C * (1 + |r|) ^ b) ≤ ε * (C * ((1 + L + R) * (1 + |Real.log ε|)) ^ b) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hweight b) hC) hεpos.le
    _ = (C * (1 + L + R) ^ b) * (ε * (1 + |Real.log ε|) ^ b) := by rw [mul_pow]; ring
    _ < δ := hs

/-- The radial interpolation between two graph heights, including a segment
from radius one to any point of that interpolation, stays in the physical collar. -/
theorem layer_graph_segment_mem_scaled_collar {ε a b : ℝ} (hε : 0 < ε)
    (ha : ε * |a| ≤ 1) (hb : ε * |b| ≤ 1) {t u : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
    |1 + ε * (u * ((1 - t) * (ε * a) + t * (ε * b))) - 1| ≤ ε := by
  rw [add_sub_cancel_left, abs_mul, abs_of_pos hε, abs_mul, abs_of_nonneg hu.1]
  apply mul_le_of_le_one_right hε.le
  have hm : |(1 - t) * (ε * a) + t * (ε * b)| ≤ 1 := calc
    _ ≤ |(1 - t) * (ε * a)| + |t * (ε * b)| := abs_add_le _ _
    _ = (1 - t) * (ε * |a|) + t * (ε * |b|) := by
      rw [abs_mul (1 - t), abs_mul t, abs_mul ε, abs_mul ε,
        abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1, abs_of_pos hε]
    _ ≤ (1 - t) * 1 + t * 1 :=
      add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left hb ht.1)
    _ = 1 := by ring
  exact (mul_le_mul_of_nonneg_left hm hu.1).trans (by simpa only [mul_one] using hu.2)

/-- Polynomial height budgets place both Taylor segments and the fourth-order
correction segment in the same closed physical collar for all sufficiently small scales. -/
theorem eventually_layer_selected_motion_segments {L R C : ℝ}
    (hL : 0 ≤ L) (hR : 0 ≤ R) (hC : 0 ≤ C) (b : ℕ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ r ∈ Icc (-L * Real.log ε⁻¹) R,
      ∀ a₀ a₁ a₂ : ℝ,
        |r| ≤ C * (1 + |r|) ^ b →
        |a₀| ≤ C * (1 + |r|) ^ b →
        |a₁| ≤ C * (1 + |r|) ^ b →
        |a₂| ≤ C * (1 + |r|) ^ b →
        ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
          |1 - ε * (u * (t * (ε * r))) - 1| ≤ ε ∧
          |1 + ε * (u * ((1 - t) * (ε * a₀) + t * (ε * a₁))) - 1| ≤ ε ∧
          |1 + ε * ((1 - t) * (ε * a₁) + t * (ε * a₂)) - 1| ≤ ε := by
  filter_upwards [eventually_layer_epsilon_mul_radial_weight_lt hL hR hC
    (show (0 : ℝ) < 1 by norm_num) b] with ε hε r hr a₀ a₁ a₂ hr' ha₀ ha₁ ha₂ t ht u hu
  have hfit {a : ℝ} (ha : |a| ≤ C * (1 + |r|) ^ b) : ε * |a| ≤ 1 :=
    (mul_le_mul_of_nonneg_left ha hε.1.le).trans (hε.2.2 r hr).le
  refine ⟨?_, layer_graph_segment_mem_scaled_collar hε.1 (hfit ha₀) (hfit ha₁) ht hu, ?_⟩
  · have hm := layer_graph_segment_mem_scaled_collar (a := 0) (b := -r) hε.1
      (by simp) (by simpa only [abs_neg] using hfit hr') ht hu
    convert hm using 1
    congr 1
    ring
  · have hm := layer_graph_segment_mem_scaled_collar hε.1 (hfit ha₁) (hfit ha₂) ht
      (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
    simpa only [one_mul] using hm

section Reciprocal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A positive velocity margin and scaled jets of the velocity and its physical
radial derivative bound the first two scaled radial derivatives of the normalized reciprocal. -/
theorem exists_layer_scaled_reciprocal_collar_jets (n : ℕ) {m K : ℝ}
    (hm : 0 < m) (hK : 1 ≤ K) :
    ∃ C ≥ 0, ∀ {ε : ℝ}, ε ≠ 0 → ∀ {R : ℝ × E → ℝ}, ContDiff ℝ ∞ R →
      ∀ p : ℝ × E,
      let T := fun z : ℝ × E ↦ R (1 + ε * z.1, z.2)
      let D := fun z : ℝ × E ↦ inwardTraceDirectional (1, 0) R (1 + ε * z.1, z.2)
      let F := fun z ↦ (1 - 1 / T z) / ε
      m ≤ T p →
      LayerMovingJetLE (n + 1) p T K → LayerMovingJetLE (n + 1) p D K →
      LayerMovingJetLE (n + 1) p (inwardTraceDirectional (1, 0) F) C ∧
      LayerMovingJetLE n p (inwardTraceDirectional (1, 0)
        (inwardTraceDirectional (1, 0) F)) C := by
  let U := Ioi (0 : ℝ) ×ˢ (univ : Set ℝ)
  let S := Icc m K ×ˢ Icc (-K) K
  let H := fun z : ℝ × ℝ ↦ z.2 / z.1 ^ 2
  have hU : IsOpen U := isOpen_Ioi.prod isOpen_univ
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hSU : S ⊆ U := fun _ hz ↦ ⟨hm.trans_le hz.1.1, mem_univ _⟩
  have hH : ContDiffOn ℝ ∞ H U :=
    contDiff_snd.contDiffOn.div (contDiff_fst.pow 2).contDiffOn
      (fun _ hz ↦ pow_ne_zero _ (ne_of_gt hz.1))
  obtain ⟨G, hG, he, _⟩ := exists_contDiff_trace_extension hU hS.isClosed hSU hH 0
  have hjet (j : ℕ) := hS.exists_bound_of_continuousOn
    (hG.continuous_iteratedFDeriv (show (j : ℕ∞ω) ≤ ∞ by simp)).continuousOn
  choose B hB using hjet
  let M := ∑ j ∈ Finset.range (n + 2), max 0 (B j)
  have hM : 0 ≤ M := Finset.sum_nonneg (fun _ _ ↦ le_max_left _ _)
  refine ⟨((n + 1).factorial : ℝ) * M * K ^ (n + 1), by positivity, ?_⟩
  intro ε hε R hR p T D F hp hT hD
  let L := fun z ↦ (T z, D z)
  have hs : ContDiff ℝ ∞ (fun z : ℝ × E ↦ (1 + ε * z.1, z.2)) :=
    (contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd
  have hTs : ContDiff ℝ ∞ T := hR.comp hs
  have hDs : ContDiff ℝ ∞ D := (contDiff_inwardTraceDirectional hR _).comp hs
  have hLs : ContDiff ℝ ∞ L := hTs.prodMk hDs
  have hLp : L p ∈ S := by
    have h₁ := hT 0 (Nat.zero_le _)
    have h₂ := hD 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at h₁ h₂
    exact ⟨⟨hp, (le_abs_self _).trans h₁⟩, abs_le.mp h₂⟩
  have hagree : G ∘ L =ᶠ[𝓝 p] inwardTraceDirectional (1, 0) F := by
    filter_upwards [hLs.continuous.continuousAt (he _ hLp),
      hTs.continuous.continuousAt.tendsto
        (isOpen_Ioi.mem_nhds (show T p ∈ Ioi (0 : ℝ) from hm.trans_le hp))] with z hz hpos
    rcases z with ⟨x, y⟩
    exact hz.trans (layerMoving_scaled_reciprocal_slope hε
      (hR.differentiable (by simp) _) (ne_of_gt hpos)).symm
  have hcomp : LayerMovingJetLE (n + 1) p (G ∘ L)
      (((n + 1).factorial : ℝ) * M * K ^ (n + 1)) := by
    intro j hj
    refine (norm_iteratedFDeriv_comp_le hG hLs (by simp) p (C := M) (D := K)
      (fun i hi ↦ ?_) (fun i hi hij ↦ ?_)).trans ?_
    · exact (hB i _ hLp).trans ((le_max_right _ _).trans
        (Finset.single_le_sum (fun k _ ↦ le_max_left 0 (B k))
          (Finset.mem_range_succ_iff.mpr (hi.trans hj))))
    · change ‖iteratedFDeriv ℝ i (fun z ↦ (T z, D z)) p‖ ≤ K ^ i
      rw [iteratedFDeriv_prodMk hTs.contDiffAt hDs.contDiffAt (by simp),
        ContinuousMultilinearMap.opNorm_prod, max_le_iff]
      have hk : K ≤ K ^ i := by simpa only [pow_one] using pow_le_pow_right₀ hK hi
      exact ⟨(hT i (hij.trans hj)).trans hk, (hD i (hij.trans hj)).trans hk⟩
    · exact mul_le_mul
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.factorial_le hj) hM)
        (pow_le_pow_right₀ hK hj) (by positivity) (by positivity)
  constructor
  · intro j hj
    rw [← (hagree.iteratedFDeriv ℝ j).eq_of_nhds]
    exact hcomp j hj
  · intro j hj
    have hd : inwardTraceDirectional (1, 0) (G ∘ L) =ᶠ[𝓝 p]
        inwardTraceDirectional (1, 0) (inwardTraceDirectional (1, 0) F) :=
      (hagree.fderiv).mono (fun _ hz ↦ congrArg (fun f : (ℝ × E) →L[ℝ] ℝ ↦ f (1, 0)) hz)
    rw [← (hd.iteratedFDeriv ℝ j).eq_of_nhds]
    refine (norm_iteratedFDeriv_clm_apply_const
      (((hG.comp hLs).fderiv_right (m := ∞) (by simp)).contDiffAt) (by simp)).trans ?_
    rw [norm_iteratedFDeriv_fderiv]
    simpa only [Prod.norm_def, norm_one, norm_zero, max_eq_left zero_le_one, one_mul] using
      hcomp (j + 1) (Nat.succ_le_succ hj)

end Reciprocal

section Correction

local notation "Lift" => (ProfilePoint × (ℝ × ℝ))

/-- The unit transition from radius minus one to radius zero gives a smooth
cutoff with uniform mixed jets for both the retained and removed parts. -/
theorem exists_layer_selected_motion_cutoff :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ r ≤ -1, χ r = 1) ∧
      (∀ r ≥ 0, χ r = 0) ∧ ∀ n : ℕ, ∃ K ≥ 0, ∀ p : Lift,
        LayerMovingJetLE n p (fun z ↦ χ z.1.1) K ∧
        LayerMovingJetLE n p (fun z ↦ 1 - χ z.1.1) K := by
  let χ := fun r : ℝ ↦ Real.smoothTransition (-r)
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp contDiff_id.neg
  have hleft (r : ℝ) (hr : r ≤ -1) : χ r = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith only [hr])
  have hright (r : ℝ) (hr : 0 ≤ r) : χ r = 0 :=
    Real.smoothTransition.zero_of_nonpos (neg_nonpos.mpr hr)
  refine ⟨χ, hχ, hleft, hright, fun n ↦ ?_⟩
  have H {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
      (hl : ∀ r ≤ -1, f r = f (-1)) (hr : ∀ r ≥ 0, f r = f 0) :
      ∃ K ≥ 0, ∀ r : ℝ, LayerMovingJetLE n r f K := by
    have hb (j : ℕ) := (isCompact_Icc (a := (-1 : ℝ)) (b := 0)).exists_bound_of_continuousOn
      (hf.continuous_iteratedFDeriv (show (j : ℕ∞ω) ≤ ∞ by simp)).continuousOn
    choose B hB using hb
    let K := ∑ j ∈ Finset.range (n + 1), max 0 (B j)
    have hK : 0 ≤ K := Finset.sum_nonneg (fun _ _ ↦ le_max_left _ _)
    have hcompact (r : ℝ) (hr : r ∈ Icc (-1 : ℝ) 0) (j : ℕ) (hj : j ≤ n) :
        ‖iteratedFDeriv ℝ j f r‖ ≤ K :=
      (hB j r hr).trans ((le_max_right _ _).trans
        (Finset.single_le_sum (fun k _ ↦ le_max_left 0 (B k)) (Finset.mem_range_succ_iff.mpr hj)))
    refine ⟨K, hK, fun r j hj ↦ ?_⟩
    by_cases hmem : r ∈ Icc (-1 : ℝ) 0
    · exact hcompact r hmem j hj
    have hc (a : ℝ) (ha : a ∈ Icc (-1 : ℝ) 0) (he : f =ᶠ[𝓝 r] (fun _ ↦ f a)) :
        ‖iteratedFDeriv ℝ j f r‖ ≤ K := by
      rw [(he.iteratedFDeriv ℝ j).eq_of_nhds]
      cases j with
      | zero => simpa only [norm_iteratedFDeriv_zero] using hcompact a ha 0 (Nat.zero_le _)
      | succ j => simpa only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero] using hK
    rcases not_and_or.mp (show ¬ (-1 ≤ r ∧ r ≤ 0) from hmem) with h | h
    · refine hc (-1) ⟨le_rfl, by norm_num⟩ ?_
      exact (gt_mem_nhds (lt_of_not_ge h)).mono (fun s hs ↦ hl s (le_of_lt hs))
    · refine hc 0 ⟨by norm_num, le_rfl⟩ ?_
      exact (lt_mem_nhds (lt_of_not_ge h)).mono (fun s hs ↦ hr s (le_of_lt hs))
  obtain ⟨K, hK, hg⟩ := H hχ
    (fun r hr ↦ (hleft r hr).trans (hleft (-1) le_rfl).symm)
    (fun r hr ↦ (hright r hr).trans (hright 0 le_rfl).symm)
  obtain ⟨K', hK', hg'⟩ := H (f := fun r ↦ 1 - χ r) (contDiff_const.sub hχ)
    (fun r hr ↦ by rw [hleft r hr, hleft (-1) le_rfl])
    (fun r hr ↦ by rw [hright r hr, hright 0 le_rfl])
  let r := (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).comp (ContinuousLinearMap.fst ℝ ProfilePoint (ℝ × ℝ))
  have hr : ‖r‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun p ↦ ?_)
    exact ((norm_fst_le p.1).trans (norm_fst_le p)).trans_eq (one_mul _).symm
  have hcompose {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) {A : ℝ} (hA : ∀ x, LayerMovingJetLE n x f A)
      (p : Lift) : LayerMovingJetLE n p (f ∘ r) A := by
    intro j hj
    rw [r.iteratedFDeriv_comp_right hf p (by simp)]
    refine ((iteratedFDeriv ℝ j f (r p)).norm_compContinuousLinearMap_le (fun _ ↦ r)).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hr)).trans
      (hA (r p) j hj)
  exact ⟨max K K', hK.trans (le_max_left _ _), fun p ↦
    ⟨fun j hj ↦ (hcompose hχ hg p j hj).trans (le_max_left _ _),
      fun j hj ↦ (hcompose (contDiff_const.sub hχ) hg' p j hj).trans (le_max_right _ _)⟩⟩

/-- The cutoff primitive has polynomial mixed jets of the same radial degree as its defect.
The defect needs additional angular derivatives to make the differentiated Fourier sum absolute. -/
theorem exists_layer_motion_correction_polynomial_jets {P d n b : ℕ} {C K : ℝ}
    (hC : 0 ≤ C) (hK : 0 ≤ K) :
    ∃ D ≥ 0, ∀ {e : Lift → ℝ} {χ : ℝ → ℝ},
      ContDiff ℝ ∞ e →
      (∀ z t, Function.Periodic (fun s ↦ e (z, (s, t))) (2 * Real.pi)) →
      (∀ z s, Function.Periodic (fun t ↦ e (z, (s, t))) (2 * Real.pi)) →
      ContDiff ℝ ∞ χ → ∀ p : Lift,
      (∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) (2 * Real.pi),
        LayerMovingJetLE (n + 2 * (n + 9)) (p.1, θ) e (C * (1 + |p.1.1|) ^ b)) →
      LayerMovingJetLE n p (fun z ↦ χ z.1.1) K →
      LayerMovingJetLE n p (layerActualMotionCorrection P d χ e) (D * (1 + |p.1.1|) ^ b) := by
  let S := ∑' q : WaveLattice, (latticeWeight q)⁻¹ ^ 8
  have hS : 0 ≤ S := tsum_nonneg (fun q ↦ by
    exact pow_nonneg (inv_nonneg.mpr (zero_le_one.trans (one_le_lattice_weight q))) _)
  let D := (2 : ℝ) ^ n * (K * (3 ^ n * (((P : ℝ) *
    (2 ^ (n + 9) * (2 ^ (n + 9) * (2 ^ (n + 9) * C)))) * S)))
  refine ⟨D, by dsimp [D]; positivity, ?_⟩
  intro e χ he hp₁ hp₂ hχ p hj hk
  have h := layer_actual_motion_correction_jets (P := P) (d := d) he hp₁ hp₂ hχ p
    (show 0 ≤ C * (1 + |p.1.1|) ^ b by positivity) hK hj hk
  intro j hj'
  refine (h j hj').trans_eq ?_
  dsimp only [D, S]
  ring

/-- Subtracting the cutoff primitive from the moving height coefficient preserves
its polynomial jet budget, with a constant independent of the small scale. -/
theorem layer_corrected_coefficient_jet_le {n : ℕ} {ε B₀ G₀ : ℝ} {p : Lift}
    {B g : Lift → ℝ} (hB : ContDiff ℝ ∞ B) (hg : ContDiff ℝ ∞ g)
    (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hBj : LayerMovingJetLE n p B B₀) (hgj : LayerMovingJetLE n p g G₀) :
    LayerMovingJetLE n p (fun z ↦ B z - ε ^ 2 * g z) (B₀ + G₀) := by
  have hscale (j : ℕ) (hj : j ≤ n) : ‖iteratedFDeriv ℝ j (ε ^ 2 • g) p‖ ≤ G₀ := by
    rw [iteratedFDeriv_const_smul_apply (hg.of_le (by simp)).contDiffAt, norm_smul,
      Real.norm_of_nonneg (sq_nonneg ε)]
    exact (mul_le_mul_of_nonneg_left (hgj j hj) (sq_nonneg ε)).trans
      (mul_le_of_le_one_left ((norm_nonneg _).trans (hgj j hj))
        (pow_le_one₀ hε.le hε₁))
  intro j hj
  change ‖iteratedFDeriv ℝ j (B - (fun y ↦ ε ^ 2 • g y)) p‖ ≤ _
  rw [iteratedFDeriv_sub_apply (hB.of_le (by simp)).contDiffAt
    ((hg.const_smul (ε ^ 2)).of_le (by simp)).contDiffAt]
  exact (norm_sub_le _ _).trans (add_le_add (hBj j hj) (hscale j hj))

/-- The normalized speed is at least a half once the uniform speed defect
bound is smaller than a half. The height here uses the same temporal correction
as the fast tilt estimate. -/
theorem layer_actual_corrected_height_normalized_speed_ge_half {P d b : ℕ}
    {ε c₀ L R C K : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hL : 0 ≤ L) (hR : 0 ≤ R)
    {Q : Lift → ℝ} (hQ : ContDiff ℝ ∞ Q) (H : (ℝ × ℝ) × (ℝ × ℝ) → ℝ)
    (χ : ℝ → ℝ) (e : Lift → ℝ) (hg : ContDiff ℝ ∞ (layerActualMotionCorrection P d χ e))
    (p : Lift) (hr : |p.1.1| ≤ L * Real.log ε⁻¹ + R)
    (hQj : LayerMovingJetLE 1 ((-ε * p.1.1, p.1.2), p.2) Q K)
    (hgj : LayerMovingJetLE 1 p (layerActualMotionCorrection P d χ e)
      (C * (1 + |p.1.1|) ^ b))
    (hsmall : ε * (K + C * ((1 + L + R) ^ b * ((b.factorial : ℝ) * Real.exp 1))) ≤ 1 / 2) :
    1 / 2 ≤ -deriv (fun t ↦ layerActualCorrectedHeight ε c₀ Q H P d χ e
      ((t, p.1.2), p.2)) p.1.1 / ε ^ 2 := by
  have hs := (layer_actual_normalized_speed_sub_one_jets (n := 0) (c₀ := c₀) hε hε₁
    hL hR hQ H χ e hg p hr hQj hgj) 0 le_rfl
  rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hs
  have hlo := (abs_le.mp (hs.trans hsmall)).1
  linarith only [hlo]

end Correction

namespace InwardSequenceStage

local notation "Lift" => (ProfilePoint × (ℝ × ℝ))

/-- In the slow chart coordinates, the spherical time primitive supplies
the exact zero-section charge and the slow trace correction for the selected history. -/
theorem History.layer_spherical_outgoing_mixed_charge
    {ι : Type*} {a J D d D₁ : ι → ℝ} {aStar : ℝ} {N Λ M : ℕ}
    {hN : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ} {ℓ : ℝ}
    (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))
    {p : ∀ u k, InitialProfile (a u) (incidentLabels hN hΛ) ((P u).envelope k)}
    {S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count)}
    (hist : ∀ u, History (fun _ : Unit ↦ P u) (fun _ ↦ D₁ u) hN hΛ
      (fun _ ↦ p u) c ℓ M (S u))
    (hNlarge : 56033280 ≤ N) (u : ι) (ha₀ : 0 ≤ a u) (ha : a u < 1)
    (j : ℕ) (hj : j ≤ M) {ε : ℝ} (hε : ε ≠ 0)
    (v : (ℝ × ℝ) → Space) (z : Lift) {Q : ℝ × Lift → ℝ} {U : Set (ℝ × Lift)}
    (hU : IsOpen U) (hz : (0, z) ∈ U) (hQ : ContDiffOn ℝ ∞ Q U)
    (he : EqOn Q (fun w ↦ layerSphericalOutgoingPrimitive (P u) ε (-w.1) (v w.2.1.2) w.2.2) U) :
    let v₀ : Lift := (0, angularTime N)
    inwardTraceDirectional (1, 0) (inwardTraceDirectional (0, v₀) Q) (0, z) =
      ∑ k, radialCutoff (P u).taper_pos (P u).taper_lt (v z.1.2 - ((P u).centers k : Space)) *
        (let y := frameProjection ((P u).centers k) (J u • v z.1.2)
         let θ := z.2 + ((Λ : ℝ) / (10 * (N : ℝ)) / ε) • y
         show ℝ from -deriv (qIn N Λ ((P u).envelope k) 1 y θ) 0 -
           ε * qOutSlowTrace N Λ ((P u).envelope k) y θ) := by
  intro v₀
  have h := History.hasDerivAt_layerSphericalOutgoingPrimitive_distance_time_zero
    P hist hNlarge u ha₀ ha j hj (v z.1.2) z.2 hε
  have hcharge (k : Fin (P u).count) (y θ : ℝ × ℝ) :
      deriv (qIn N Λ ((P u).envelope k) 1 y θ) 0 =
        fderiv ℝ (inwardTraceFast (fun b : ℝ × ℝ ↦
          fastTrace P (incidentLabels hN hΛ).d (S u j) k 0 (b, y, θ))) (1, 0) (0, 1) :=
    (deriv_qIn_one_zero_eq_angular_charge hNlarge hΛ
      ((P u).envelope_smooth k) ((P u).envelope_range k) y θ).trans
        (History.fastTrace_incident_value_and_phase_of_varying_starts
          P hist hNlarge u ha₀ ha j hj k y θ).2.2.symm
  have hx : ∀ᶠ x : ℝ in 𝓝 0, (x, z) ∈ U :=
    (continuous_id.prodMk continuous_const).continuousAt (hU.mem_nhds hz)
  have hnear : (fun x ↦ deriv (fun t : ℝ ↦ layerSphericalOutgoingPrimitive (P u) ε
      (-x) (v z.1.2) (z.2 + t • angularTime N)) 0) =ᶠ[𝓝 0]
      fun x ↦ inwardTraceDirectional (0, v₀) Q (x, z) := by
    filter_upwards [hx] with x hx
    let line := fun t : ℝ ↦ (x, (z.1, z.2 + t • angularTime N))
    have hline : HasDerivAt line ((0, v₀) : ℝ × Lift) 0 := by
      simpa only [line, v₀, one_smul] using
        (hasDerivAt_const (0 : ℝ) x).prodMk
          ((hasDerivAt_const (0 : ℝ) z.1).prodMk
            (((hasDerivAt_id' (0 : ℝ)).smul_const (angularTime N)).const_add z.2))
    have hline₀ : line 0 = (x, z) := by simp [line]
    have hQl := ((hQ (x, z) hx).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have hs := hQl.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline hline₀.symm
    exact (hs.congr_of_eventuallyEq (by
      have hm : ∀ᶠ t in 𝓝 0, line t ∈ U :=
        hline.continuousAt (by simpa only [hline₀] using hU.mem_nhds hx)
      exact hm.mono (fun t ht ↦ (he ht).symm))).deriv
  have hleft := h.congr_of_eventuallyEq hnear.symm
  have hdiff : DifferentiableAt ℝ (inwardTraceDirectional (0, v₀) Q) (0, z) := by
    have hS := (hQ.fderiv_of_isOpen hU (m := ∞) (by simp)).clm_apply contDiffOn_const
      (g := fun _ : ℝ × Lift ↦ (0, v₀))
    exact ((hS (0, z) hz).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have hrad : HasDerivAt (fun x : ℝ ↦ (x, z)) (1, 0) 0 :=
    (hasDerivAt_id' (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) z)
  have hright := hdiff.hasFDerivAt.comp_hasDerivAt 0 hrad
  have heq := hright.unique hleft
  simpa only [inwardTraceDirectional, hcharge] using heq

end InwardSequenceStage

/-- Uniform outgoing primitive jets on the Taylor segment give a linear radial
budget for the divided displacement and for both uncorrected height coefficients. -/
theorem layer_selected_moving_coefficients_jets {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ} {ε C K : ℝ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (r : E →L[ℝ] ℝ) (hr : ‖r‖ ≤ 1)
    {Q : ℝ × E → ℝ} (hQ : ContDiff ℝ ∞ Q) {A : E → ℝ} (hA : ContDiff ℝ ∞ A)
    (p : E) (hC : 0 ≤ C) (hK : 0 ≤ K) (hAj : LayerMovingJetLE n p A C)
    (hrj : LayerMovingJetLE n p r (1 + |r p|))
    (hQj : ∀ t ∈ Icc (0 : ℝ) 1, LayerMovingJetLE (n + 1) (t * (ε * r p), p) Q K) :
    let Δ := layerMovingOutgoingChange ε r Q
    let B := fun z ↦ A z - r z + ε * Δ z
    let W := (C + 1 + 2 ^ n * K) * (1 + |r p|)
    LayerMovingJetLE n p Δ W ∧ LayerMovingJetLE n p A W ∧
      LayerMovingJetLE n p B W ∧ LayerMovingJetLE n p (fun z ↦ B z - A z) W := by
  intro Δ B W
  have hrow : ∀ j ≤ n, ‖iteratedFDeriv ℝ j (-r : E →L[ℝ] ℝ) p‖ ≤ 1 + |r p| := by
    intro j hj
    change ‖iteratedFDeriv ℝ j (-(r : E → ℝ)) p‖ ≤ _
    rw [iteratedFDeriv_neg_apply, norm_neg]
    exact hrj j hj
  have hneg_apply (z : E) : (-r) z = -r z := rfl
  have hΔj : LayerMovingJetLE n p Δ (2 ^ n * ((1 + |r p|) * K)) := by
    change LayerMovingJetLE n p (fun z ↦ (Q (ε * r z, z) - Q (0, z)) / ε)
      (2 ^ n * ((1 + |r p|) * K))
    simpa only [hneg_apply, neg_mul, mul_neg, neg_neg] using
      layer_outgoing_height_increment_jet_le hε hε₁ (-r)
        (by rwa [norm_neg]) hQ hrow
        (by simpa only [hneg_apply, neg_mul, mul_neg, neg_neg] using hQj)
  have hΔ : ContDiff ℝ ∞ Δ := ((hQ.comp ((contDiff_const.mul r.contDiff).prodMk contDiff_id)).sub
    (hQ.comp (contDiff_const.prodMk contDiff_id))).div_const ε
  have hεΔ (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDeriv ℝ i (fun z ↦ ε • Δ z) p‖ ≤ 2 ^ n * ((1 + |r p|) * K) := by
    change ‖iteratedFDeriv ℝ i (ε • Δ) p‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply (hΔ.of_le (by simp)).contDiffAt, norm_smul,
      Real.norm_of_nonneg hε.le]
    exact (mul_le_mul_of_nonneg_left (hΔj i hi) hε.le).trans
      (mul_le_of_le_one_left (by positivity) hε₁)
  have hD : LayerMovingJetLE n p (fun z ↦ B z - A z) (1 + |r p| + 2 ^ n * ((1 + |r p|) * K)) := by
    have hid : (fun z ↦ B z - A z) = -(r : E → ℝ) + (fun z ↦ ε • Δ z) := by
      funext z
      change A z - r z + ε * Δ z - A z = -r z + ε * Δ z
      ring
    intro j hj
    have hrn : ContDiffAt ℝ ∞ (-(r : E → ℝ)) p := r.contDiff.neg.contDiffAt
    have hΔn : ContDiffAt ℝ ∞ (fun z ↦ ε • Δ z) p := (hΔ.const_smul ε).contDiffAt
    rw [hid, iteratedFDeriv_add_apply (hrn.of_le (by simp)) (hΔn.of_le (by simp))]
    exact (norm_add_le _ _).trans (add_le_add (hrow j hj) (hεΔ j hj))
  have hneg : 0 ≤ 2 ^ n * ((1 + |r p|) * K) := by positivity
  have hW : C + (1 + |r p| + 2 ^ n * ((1 + |r p|) * K)) ≤ W := by
    dsimp only [W]
    nlinarith only [mul_nonneg hC (abs_nonneg (r p))]
  have hDsm : ContDiff ℝ ∞ (fun z ↦ B z - A z) := by
    exact (((hA.sub r.contDiff).add (contDiff_const.mul hΔ)).sub hA)
  refine ⟨fun j hj ↦ (hΔj j hj).trans (by linarith only [hW, hC, abs_nonneg (r p)]),
    fun j hj ↦ (hAj j hj).trans (by linarith only [hW, hneg, abs_nonneg (r p)]), ?_,
    fun j hj ↦ (hD j hj).trans (by linarith only [hW, hC])⟩
  intro j hj
  have hB : B = A + (fun z ↦ B z - A z) := by
    funext z
    change B z = A z + (B z - A z)
    ring
  rw [hB, iteratedFDeriv_add_apply (hA.of_le (by simp)).contDiffAt
    (hDsm.of_le (by simp)).contDiffAt]
  exact (norm_add_le _ _).trans ((add_le_add (hAj j hj) (hD j hj)).trans hW)

section MovingDefect

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The divided moving defect inherits a polynomial budget from the endpoint
tilt and the two physical Taylor segments. The inward segment jets follow
from the scaled velocity jets and the collar margin by reciprocal differentiation. -/
theorem exists_layer_moving_defect_polynomial_jet_le (n : ℕ) {m K KS I : ℝ}
    (hm : 0 < m) (hK : 1 ≤ K) (hKS : 0 ≤ KS) (hI : 0 ≤ I) :
    ∃ C ≥ 0, ∀ {ε J W : ℝ}, 0 < ε → ε ≤ 1 → 1 ≤ W →
      ∀ (r : E →L[ℝ] ℝ) (v₀ v₁ v₂ vᵣ p : E),
      r v₀ = 0 → r v₁ = 0 → r v₂ = 0 → r vᵣ = 0 →
      ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 + (J ^ 2)⁻¹ * ‖vᵣ‖ ^ 2 ≤ I →
      ∀ {A q Z s Γ : E → ℝ} {Q V : ℝ × E → ℝ},
      ContDiff ℝ ∞ A → ContDiff ℝ ∞ q → ContDiff ℝ ∞ Z →
      ContDiff ℝ ∞ Q → ContDiff ℝ ∞ V → ContDiff ℝ ∞ Γ →
      let Δ := layerMovingOutgoingChange ε r Q
      let B := fun z ↦ A z - r z + ε * Δ z
      let F := fun z : ℝ × E ↦ (1 - 1 / V (1 + ε * z.1, z.2)) / ε
      let T := layerMovingNegativeTilt ε J v₀ v₁ v₂ vᵣ F
      let w := fun z ↦ (V (1, z) - (1 + ε * q z)) / ε ^ 2
      let l := fun z ↦ (inwardTraceDirectional (1, 0) V (1, z) - (-1 + Z z)) / ε
      ε * |A p| ≤ 1 → ε * |B p| ≤ 1 →
      (∀ᶠ z in 𝓝 p, inwardTraceDirectional (1, 0) (inwardTraceDirectional (0, v₀) Q)
        (0, z) = -Z z + ε * s z) →
      LayerMovingJetLE (n + 1) p A W →
      LayerMovingJetLE (n + 1) p B W →
      LayerMovingJetLE (n + 1) p (fun z ↦ B z - A z) W →
      LayerMovingJetLE (n + 1) p Δ W →
      LayerMovingJetLE n p r W →
      LayerMovingJetLE n p q K → LayerMovingJetLE n p w K →
      LayerMovingJetLE n p Z K → LayerMovingJetLE n p l K →
      LayerMovingJetLE n p s KS →
      (∀ x : ℝ, |x| ≤ 1 → m ≤ V (1 + ε * x, p) ∧
        LayerMovingJetLE (n + 1) (x, p) (fun z : ℝ × E ↦ V (1 + ε * z.1, z.2)) K ∧
        LayerMovingJetLE (n + 1) (x, p)
          (fun z : ℝ × E ↦ inwardTraceDirectional (1, 0) V (1 + ε * z.1, z.2)) K) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1, ∀ j ≤ n,
        ‖iteratedFDeriv ℝ j (inwardTraceDirectional (1, 0) (inwardTraceDirectional (1, 0)
          (inwardTraceDirectional (0, v₀) Q))) (u * (t * (ε * r p)), p)‖ ≤ K) →
      LayerMovingJetLE n p (fun z ↦ T A z - Γ z) (ε * K) →
      LayerMovingJetLE n p (layerMovingDefect ε (T B) Γ) (C * W ^ (n + 2)) := by
  obtain ⟨M, hM, hrecip⟩ := exists_layer_scaled_reciprocal_collar_jets (E := E) n hm hK
  let KL := layerTraceSlopeBudget n (K + K) K K (max 1 m⁻¹)
  have hKL : 0 ≤ KL := by
    dsimp [KL, layerTraceSlopeBudget]
    positivity
  let C := K + ((2 : ℝ) ^ n * (2 ^ n * (n.factorial * K)) +
    2 ^ n * KS + 2 ^ n * K + 2 ^ n * KL +
    2 ^ n * (2 ^ n * (n.factorial * M)) + 4⁻¹ * (2 ^ n * 2) * I)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro ε J W hε hε₁ hW r v₀ v₁ v₂ vᵣ p hv₀ hv₁ hv₂ hvᵣ hI'
    A q Z s Γ Q V hA hq hZ hQ hV hΓ Δ B F T w l hfitA hfitB hcharge
    hAj hBj hDj hΔj hrj hqj hwj hZj hlj hsj hcollar hQj he
  let UR := {z : ℝ × E | 0 < V z}
  have hUR : IsOpen UR := isOpen_lt continuous_const hV.continuous
  have hseg (t u : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) :
      |u * ((1 - t) * (ε * A p) + t * (ε * B p))| ≤ 1 := by
    have h := layer_graph_segment_mem_scaled_collar hε hfitA hfitB ht hu
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hε] at h
    exact le_of_mul_le_mul_left (by simpa only [mul_one] using h) hε
  have hR₀ : ∀ᶠ z in 𝓝 p, V (1, z) = 1 + ε * q z + ε ^ 2 * w z := by
    apply Eventually.of_forall
    intro z
    dsimp only [w]
    field_simp [hε.ne']
    ring
  have hR₁ : ∀ᶠ z in 𝓝 p, inwardTraceDirectional (1, 0) V (1, z) = -1 + Z z + ε * l z := by
    apply Eventually.of_forall
    intro z
    dsimp only [l]
    field_simp [hε.ne']
    ring
  have hmargin := (hcollar 0 (by simp)).1
  rw [mul_zero, add_zero] at hmargin
  have hmove := layer_actual_moved_tilt_sub_trace_jets_local (J := J) (m := m) n p hε hε₁ r v₀ v₁ v₂ vᵣ
    hv₀ hv₁ hv₂ hvᵣ (U := univ) (UQ := univ) (UR := UR)
    isOpen_univ (mem_univ _) isOpen_univ hUR hA.contDiffOn hQ.contDiffOn hV.contDiffOn
    hq.contDiffOn hZ.contDiffOn (fun _ hz ↦ hz) hm
    (hmargin.trans (le_abs_self _)) hR₀ hR₁ hcharge
    (fun _ _ ↦ mem_univ _)
    (fun t ht u hu ↦ hm.trans_le (hcollar _ (hseg t u ht hu)).1)
    hAj hBj hDj hΔj hZj hqj hwj hlj hrj hsj hM (zero_le_one.trans hK)
    (fun t ht u hu j hj ↦ by
      obtain ⟨hp, hVj, hDj⟩ := hcollar _ (hseg t u ht hu)
      exact (hrecip hε.ne' hV (_, p) hp hVj hDj).2 j hj)
    hQj
  have hBs : ContDiff ℝ ∞ B := (hA.sub r.contDiff).add (contDiff_const.mul
    (((hQ.comp ((contDiff_const.mul r.contDiff).prodMk contDiff_id)).sub
      (hQ.comp (contDiff_const.prodMk contDiff_id))).div_const ε))
  have hTs (f : E → ℝ) (hf : ContDiff ℝ ∞ f) (hx : |ε * f p| ≤ 1) :
      ContDiffAt ℝ ∞ (T f) p := by
    have hC : ContDiff ℝ ∞ (fun z ↦ V (1 + ε * (ε * f z), z)) :=
      hV.comp ((contDiff_const.add (contDiff_const.mul
        (contDiff_const.mul hf))).prodMk contDiff_id)
    have hi : V (1 + ε * (ε * f p), p) ≠ 0 := (hm.trans_le (hcollar _ hx).1).ne'
    have hfs (v : E) := (contDiff_inwardTraceDirectional hf v).pow 2
    unfold T layerMovingNegativeTilt layerMovingSlope
    exact ((((contDiff_inwardTraceDirectional hf v₀).div_const ε).contDiffAt.sub
      hf.contDiffAt).sub ((contDiffAt_const.sub
        (contDiffAt_const.div hC.contDiffAt hi)).div_const ε |>.div_const ε)).sub
      ((((hfs v₁).add (hfs v₂)).sub (contDiff_const.mul (hfs vᵣ))).div_const 4).contDiffAt
  have hfit (f : E → ℝ) (hf : ε * |f p| ≤ 1) : |ε * f p| ≤ 1 := by
    rwa [abs_mul, abs_of_pos hε]
  have hTAs := hTs A hA (hfit _ hfitA)
  have hTBs := hTs B hBs (hfit _ hfitB)
  have hpow (k : ℕ) (hk : k ≤ n + 2) : W ^ k ≤ W ^ (n + 2) := pow_le_pow_right₀ hW hk
  have hW₁ : W ≤ W ^ (n + 2) := by simpa only [pow_one] using hpow 1 (by omega)
  have hW₂ := hpow 2 (by omega)
  have hW₀ : 1 ≤ W ^ (n + 2) := one_le_pow₀ hW
  intro j hj
  have hj' : (j : ℕ∞ω) ≤ ∞ := by simp
  have heq : layerMovingDefect ε (T B) Γ = ε⁻¹ • ((T B - T A) + (T A - Γ)) := by
    funext z
    change (T B z - Γ z) / ε = ε⁻¹ * ((T B z - T A z) + (T A z - Γ z))
    rw [div_eq_inv_mul]
    ring
  have hBA : ContDiffAt ℝ ∞ (T B - T A) p := hTBs.sub hTAs
  have hAΓ : ContDiffAt ℝ ∞ (T A - Γ) p := hTAs.sub hΓ.contDiffAt
  have hsum : ContDiffAt ℝ ∞ ((T B - T A) + (T A - Γ)) p := hBA.add hAΓ
  rw [heq, iteratedFDeriv_const_smul_apply (hsum.of_le hj'), norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hε.le), iteratedFDeriv_add_apply (hBA.of_le hj') (hAΓ.of_le hj')]
  refine (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add (hmove j hj) (he j hj)))
    (inv_nonneg.mpr hε.le)).trans ?_
  rw [← mul_add, ← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul, max_eq_right hW, max_self]
  have hp : W * (W * W ^ n) = W ^ (n + 2) := by rw [pow_add, pow_two]; ring
  have hI₀ : 0 ≤ ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 + (J ^ 2)⁻¹ * ‖vᵣ‖ ^ 2 := by positivity
  calc
    _ ≤ (2 : ℝ) ^ n * (2 ^ n * (n.factorial * K)) * W ^ (n + 2) +
        2 ^ n * KS * W ^ (n + 2) + 2 ^ n * K * W ^ (n + 2) +
        2 ^ n * KL * W ^ (n + 2) +
        2 ^ n * (2 ^ n * (n.factorial * M)) * W ^ (n + 2) +
        (4⁻¹ * (2 ^ n * 2) * I) * W ^ (n + 2) + K * W ^ (n + 2) := by
      dsimp only [KL] at hKL ⊢
      have hWK : 0 ≤ W := zero_le_one.trans hW
      have hKr : 0 ≤ K := zero_le_one.trans hK
      have h2n : 0 ≤ (2 : ℝ) ^ n := by positivity
      have hfac : 0 ≤ (n.factorial : ℝ) := Nat.cast_nonneg _
      have hinv : (0 : ℝ) ≤ 4⁻¹ := by positivity
      have h₁ := mul_le_mul_of_nonneg_left hW₁ (mul_nonneg h2n hKS)
      have h₂ := mul_le_mul_of_nonneg_left hW₁ (mul_nonneg h2n hKr)
      have h₃ := mul_le_mul_of_nonneg_left hW₁ (mul_nonneg h2n hKL)
      have h₄ := mul_le_mul_of_nonneg_left hW₀ hKr
      have h₅ := mul_le_mul hI' hW₂ (sq_nonneg W) hI
      have h₆ := mul_le_mul_of_nonneg_left h₅
        (show (0 : ℝ) ≤ 4⁻¹ * (2 ^ n * 2) from
          mul_nonneg hinv (mul_nonneg h2n (by norm_num)))
      linear_combination h₁ + h₂ + h₃ + h₄ + h₆ +
        ((2 : ℝ) ^ n * (2 ^ n * (n.factorial * K))) * hp +
        ((2 : ℝ) ^ n * (2 ^ n * (n.factorial * M))) * hp
    _ = _ := by dsimp [C]; ring

end MovingDefect

namespace InwardSequenceStage

local notation "Lift" => (ProfilePoint × (ℝ × ℝ))

/-- The selected spherical primitive supplies the cancellation in the divided
moving defect on a chart. The two charge terms use the same packet weights and angles. -/
theorem History.exists_layer_spherical_moving_defect_jet_le
    {ι : Type*} {a J D d D₁ : ι → ℝ} {aStar : ℝ} {N Λ M : ℕ}
    {hN : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ} {ℓ : ℝ}
    (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))
    {p : ∀ u k, InitialProfile (a u) (incidentLabels hN hΛ) ((P u).envelope k)}
    {S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count)}
    (hist : ∀ u, History (fun _ : Unit ↦ P u) (fun _ ↦ D₁ u) hN hΛ
      (fun _ ↦ p u) c ℓ M (S u))
    (hNlarge : 56033280 ≤ N) (n : ℕ) {m K KS I : ℝ}
    (hm : 0 < m) (hK : 1 ≤ K) (hKS : 0 ≤ KS) (hI : 0 ≤ I) :
    ∃ C ≥ 0, ∀ u : ι, 0 ≤ a u → a u < 1 → ∀ {ε W : ℝ}, 0 < ε → ε ≤ 1 → 1 ≤ W →
      ∀ (r : Lift →L[ℝ] ℝ) (v₁ v₂ vᵣ z : Lift) (v : (ℝ × ℝ) → Space),
      let v₀ : Lift := (0, angularTime N)
      r v₀ = 0 → r v₁ = 0 → r v₂ = 0 → r vᵣ = 0 →
      ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 + ((J u) ^ 2)⁻¹ * ‖vᵣ‖ ^ 2 ≤ I →
      ∀ {A q Γ : Lift → ℝ} {Q V : ℝ × Lift → ℝ} {U : Set (ℝ × Lift)},
      IsOpen U → (0, z) ∈ U →
      EqOn Q (fun w ↦ layerSphericalOutgoingPrimitive (P u) ε (-w.1) (v w.2.1.2) w.2.2) U →
      ContDiff ℝ ∞ A → ContDiff ℝ ∞ q →
      ContDiff ℝ ∞ Q → ContDiff ℝ ∞ V → ContDiff ℝ ∞ Γ →
      let weight := fun (y : Lift) (k : Fin (P u).count) ↦
        radialCutoff (P u).taper_pos (P u).taper_lt (v y.1.2 - ((P u).centers k : Space))
      let proj := fun (y : Lift) (k : Fin (P u).count) ↦
        frameProjection ((P u).centers k) (J u • v y.1.2)
      let phase := fun (y : Lift) k ↦ y.2 + ((Λ : ℝ) / (10 * (N : ℝ)) / ε) • proj y k
      let Z := fun y ↦ ∑ k, weight y k *
        deriv (qIn N Λ ((P u).envelope k) 1 (proj y k) (phase y k)) 0
      let s := fun y ↦ -(∑ k, weight y k *
        qOutSlowTrace N Λ ((P u).envelope k) (proj y k) (phase y k))
      let Δ := layerMovingOutgoingChange ε r Q
      let B := fun y ↦ A y - r y + ε * Δ y
      let F := fun y : ℝ × Lift ↦ (1 - 1 / V (1 + ε * y.1, y.2)) / ε
      let T := layerMovingNegativeTilt ε (J u) v₀ v₁ v₂ vᵣ F
      let w := fun y ↦ (V (1, y) - (1 + ε * q y)) / ε ^ 2
      let l := fun y ↦ (inwardTraceDirectional (1, 0) V (1, y) - (-1 + Z y)) / ε
      ContDiff ℝ ∞ Z →
      ε * |A z| ≤ 1 → ε * |B z| ≤ 1 →
      LayerMovingJetLE (n + 1) z A W →
      LayerMovingJetLE (n + 1) z B W →
      LayerMovingJetLE (n + 1) z (fun y ↦ B y - A y) W →
      LayerMovingJetLE (n + 1) z Δ W →
      LayerMovingJetLE n z r W →
      LayerMovingJetLE n z q K → LayerMovingJetLE n z w K →
      LayerMovingJetLE n z Z K → LayerMovingJetLE n z l K →
      LayerMovingJetLE n z s KS →
      (∀ x : ℝ, |x| ≤ 1 → m ≤ V (1 + ε * x, z) ∧
        LayerMovingJetLE (n + 1) (x, z) (fun y : ℝ × Lift ↦ V (1 + ε * y.1, y.2)) K ∧
        LayerMovingJetLE (n + 1) (x, z)
          (fun y : ℝ × Lift ↦ inwardTraceDirectional (1, 0) V (1 + ε * y.1, y.2)) K) →
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, ∀ j ≤ n,
        ‖iteratedFDeriv ℝ j (inwardTraceDirectional (1, 0) (inwardTraceDirectional (1, 0)
          (inwardTraceDirectional (0, v₀) Q))) (b * (t * (ε * r z)), z)‖ ≤ K) →
      LayerMovingJetLE n z (fun y ↦ T A y - Γ y) (ε * K) →
      LayerMovingJetLE n z (layerMovingDefect ε (T B) Γ) (C * W ^ (n + 2)) := by
  obtain ⟨C, hC, hb⟩ := exists_layer_moving_defect_polynomial_jet_le (E := Lift) n hm hK hKS hI
  refine ⟨C, hC, ?_⟩
  intro u ha₀ ha ε W hε hε₁ hW r v₁ v₂ vᵣ z v v₀ hv₀ hv₁ hv₂ hvᵣ hI'
    A q Γ Q V U hU hz hchart hA hq hQ hV hΓ weight proj phase Z s Δ B F T w l hZ
    hfitA hfitB hAj hBj hDj hΔj hrj hqj hwj hZj hlj hsj hcollar hQj he
  have hcharge : ∀ᶠ y in 𝓝 z, inwardTraceDirectional (1, 0)
      (inwardTraceDirectional (0, v₀) Q) (0, y) = -Z y + ε * s y := by
    have hy : ∀ᶠ y : Lift in 𝓝 z, (0, y) ∈ U :=
      (continuous_const.prodMk continuous_id).continuousAt (hU.mem_nhds hz)
    filter_upwards [hy] with y hy
    rw [History.layer_spherical_outgoing_mixed_charge P hist hNlarge u ha₀ ha M le_rfl
      hε.ne' v y hU hy hQ.contDiffOn hchart]
    dsimp only [Z, s, weight, proj, phase]
    simp_rw [mul_sub, mul_neg, ← mul_left_comm ε]
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, sub_eq_add_neg]
  exact hb hε hε₁ hW r v₀ v₁ v₂ vᵣ z hv₀ hv₁ hv₂ hvᵣ hI' hA hq hZ hQ hV hΓ
    hfitA hfitB hcharge hAj hBj hDj hΔj hrj hqj hwj hZj hlj hsj hcollar hQj he

end InwardSequenceStage

section ClosedSlab

local notation "Lift" => (ProfilePoint × (ℝ × ℝ))

/-- On a closed logarithmic slab the cutoff primitive produces a height with
uniform order-epsilon fast tilt jets and normalized radial speed at least a half. -/
theorem eventually_layer_selected_corrected_motion
    {P d n b : ℕ} (hP : 0 < P) {J c₀ L R C Kχ KQ KF : ℝ}
    (hL : 0 ≤ L) (hR : 0 ≤ R) (hC : 1 ≤ C) (hKχ : 0 ≤ Kχ)
    (hKQ : 0 ≤ KQ) (hKF : 0 ≤ KF)
    (v₁ v₂ vᵣ : Lift) (v : ℝ × ℝ) (Y : Set (ℝ × ℝ))
    {F : ℝ → ℝ × Lift → ℝ} {Q : ℝ → Lift → ℝ}
    {H : ℝ → (ℝ × ℝ) × (ℝ × ℝ) → ℝ} {Γ : ℝ → ProfilePoint → ℝ} {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hχ₁ : ∀ r < -1, χ r = 1)
    (hχj : ∀ p : Lift, LayerMovingJetLE (n + 2) p (fun z ↦ χ z.1.1) Kχ)
    (hχj' : ∀ p : Lift, LayerMovingJetLE (n + 1) p (fun z ↦ 1 - χ z.1.1) Kχ)
    (hF : ∀ ε, ContDiff ℝ ∞ (F ε)) (hQ : ∀ ε, ContDiff ℝ ∞ (Q ε))
    (hH : ∀ ε, ContDiff ℝ ∞ (H ε)) (hΓ : ∀ ε, ContDiff ℝ ∞ (Γ ε)) :
    let v₀ : Lift := (0, (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ)))
    let N := fun ε ↦ layerMovingNegativeTilt ε J v₀ v₁ v₂ vᵣ (F ε)
    let B := fun ε (z : Lift) ↦
      -z.1.1 + Q ε ((-ε * z.1.1, z.1.2), z.2) + c₀ + ε * H ε (z.1.2, z.2)
    let e := fun ε ↦ layerMovingDefect ε (N ε (B ε)) (Γ ε ∘ Prod.fst)
    let g := fun ε ↦ layerActualMotionCorrection P d χ (e ε)
    let A := fun ε z ↦ B ε z - ε ^ 2 * g ε z
    let slab := fun ε ↦ {p : Lift | p.1.1 ∈ Icc (-L * Real.log ε⁻¹) R ∧ p.1.2 ∈ Y}
    (∀ ε z t, Function.Periodic (fun s ↦ e ε (z, (s, t))) (2 * Real.pi)) →
    (∀ ε z s, Function.Periodic (fun t ↦ e ε (z, (s, t))) (2 * Real.pi)) →
    (∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p ∈ slab ε,
      LayerMovingJetLE (n + 2 + 2 * (n + 2 + 9)) p (e ε) (C * (1 + |p.1.1|) ^ b) ∧
      LayerMovingJetLE (n + 2) p (B ε) (C * (1 + |p.1.1|) ^ b) ∧
      LayerMovingJetLE 1 ((-ε * p.1.1, p.1.2), p.2) (Q ε) KQ ∧
      ∀ x : ℝ, |x| ≤ 1 →
        LayerMovingJetLE (n + 1) (x, p) (inwardTraceDirectional (1, 0) (F ε)) KF) →
    ∃ T ≥ 0, ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p ∈ slab ε,
      let height := layerActualCorrectedHeight ε c₀ (Q ε) (H ε) P d χ (e ε)
      height p = 1 + ε ^ 2 * A ε p ∧
      LayerMovingJetLE n p (inwardTraceDirectional (0, v) (N ε (A ε))) (ε * T * ‖v‖) ∧
      1 / 2 ≤ -deriv (fun t ↦ height ((t, p.1.2), p.2)) p.1.1 / ε ^ 2 := by
  intro v₀ N B e g A slab hp₁ hp₂ hjets
  have hBs (ε : ℝ) : ContDiff ℝ ∞ (B ε) := by
    have hQ' : ContDiff ℝ ∞ (fun z : Lift ↦ Q ε ((-ε * z.1.1, z.1.2), z.2)) :=
      (hQ ε).comp (((contDiff_const.mul contDiff_fst.fst).prodMk contDiff_fst.snd).prodMk contDiff_snd)
    have hH' : ContDiff ℝ ∞ (fun z : Lift ↦ H ε (z.1.2, z.2)) :=
      (hH ε).comp (contDiff_fst.snd.prodMk contDiff_snd)
    exact ((contDiff_fst.fst.neg.add hQ').add contDiff_const).add (contDiff_const.mul hH')
  have hes (ε : ℝ) : ContDiff ℝ ∞ (e ε) := by
    have hv (w : Lift) := (contDiff_inwardTraceDirectional (hBs ε) w).pow 2
    have hN : ContDiff ℝ ∞ (N ε (B ε)) := by
      unfold N layerMovingNegativeTilt layerMovingSlope
      exact ((((contDiff_inwardTraceDirectional (hBs ε) v₀).div_const ε).sub (hBs ε)).sub
        (((hF ε).comp ((contDiff_const.mul (hBs ε)).prodMk contDiff_id)).div_const ε)).sub
        ((((hv v₁).add (hv v₂)).sub (contDiff_const.mul (hv vᵣ))).div_const 4)
    exact (hN.sub ((hΓ ε).comp contDiff_fst)).div_const ε
  have hgs (ε : ℝ) : ContDiff ℝ ∞ (g ε) :=
    (hχ.comp contDiff_fst.fst).mul
      (contDiff_layerMovingDefectPrimitive_of_periodic (hes ε) (hp₁ ε) (hp₂ ε))
  obtain ⟨D, hD, hd⟩ := exists_layer_motion_correction_polynomial_jets
    (P := P) (d := d) (n := n + 2) (b := b) (zero_le_one.trans hC) hKχ
  let W := C + D + KF
  have hW : 1 ≤ W := by dsimp [W]; linarith
  let S := ‖v₁‖ ^ 2 + ‖v₂‖ ^ 2 + (J ^ 2)⁻¹ * ‖vᵣ‖ ^ 2
  have hS : 0 ≤ S := by dsimp [S]; positivity
  let k := b * (n + 3)
  let T := 2 ^ (n + 1) * (Kχ * (W * (1 + max 1 R) ^ b)) +
    (1 + 2 ^ (n + 1) * (↑(n + 1).factorial : ℝ) + 4⁻¹ * (2 ^ (n + 1) * 2) * S) *
      (W ^ (n + 3) * ((1 + L + R) ^ k * ((k.factorial : ℝ) * Real.exp 1)))
  let U := KQ + D * ((1 + L + R) ^ b * ((b.factorial : ℝ) * Real.exp 1))
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hsmall := eventually_layer_epsilon_mul_radial_weight_lt hL hR
    (zero_le_one.trans hW) (show (0 : ℝ) < 1 by norm_num) b
  have hδ : 0 < 1 / (2 * (1 + U)) := by positivity
  refine ⟨T, by dsimp [T]; positivity, ?_⟩
  filter_upwards [hjets, hsmall, nhdsWithin_le_nhds (Iio_mem_nhds hδ)] with ε he hs hεU
  rcases hs with ⟨hε, hε₁, hs⟩
  intro p hp
  obtain ⟨hej, hBj, hQj, hlocal⟩ := he p hp
  have hgj := hd (hes ε) (hp₁ ε) (hp₂ ε) hχ p
    (fun θ _ ↦ (he (p.1, θ) hp).1) (hχj p)
  have hAj := layer_corrected_coefficient_jet_le (hBs ε) (hgs ε) hε hε₁ hBj hgj
  rw [← add_mul] at hAj
  have hcoeff {a : ℝ} (ha : a ≤ W) :
      a * (1 + |p.1.1|) ^ b ≤ W * (1 + |p.1.1|) ^ b :=
    mul_le_mul_of_nonneg_right ha (by positivity)
  have hCW : C ≤ W := by dsimp [W]; linarith
  have hDW : D ≤ W := by dsimp [W]; linarith
  have hCDW : C + D ≤ W := le_add_of_nonneg_right hKF
  have hfit (a : Lift → ℝ) (h : LayerMovingJetLE (n + 2) p a (W * (1 + |p.1.1|) ^ b)) :
      ε * |a p| ≤ 1 := by
    have hzero := h 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs] at hzero
    exact (mul_le_mul_of_nonneg_left hzero hε.le).trans (hs _ hp.1).le
  have hB' : LayerMovingJetLE (n + 2) p (B ε) (W * (1 + |p.1.1|) ^ b) :=
    fun i hi ↦ (hBj i hi).trans (hcoeff hCW)
  have hA' : LayerMovingJetLE (n + 2) p (A ε) (W * (1 + |p.1.1|) ^ b) :=
    fun i hi ↦ (hAj i hi).trans (hcoeff hCDW)
  have hrad : |p.1.1| ≤ L * Real.log ε⁻¹ + R := by
    have hlog : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg ((one_le_inv₀ hε).mpr hε₁)
    have hlo := hp.1.1
    have hhi := hp.1.2
    rw [neg_mul] at hlo
    exact abs_le.mpr ⟨by linarith only [hlo, hR],
      by linarith only [hhi, mul_nonneg hL hlog]⟩
  have hseg (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      |(1 - t) * (ε * B ε p) + t * (ε * A ε p)| ≤ 1 := by
    have h := layer_graph_segment_mem_scaled_collar hε (hfit _ hB') (hfit _ hA') ht
      (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
    rw [add_sub_cancel_left, one_mul, abs_mul, abs_of_pos hε] at h
    exact le_of_mul_le_mul_left (by simpa only [mul_one] using h) hε
  have hfast := layer_actual_corrected_tilt_fast_jets_log (d := d) hP hε hε₁ hL hR hW hKχ
    v₁ v₂ vᵣ (hF ε) (hBs ε) (hΓ ε) hχ hχ₁ p v hp.1.2 hrad
    (hp₁ ε) (hp₂ ε) (hes ε)
    (fun i hi ↦ (hej i (by omega)).trans (hcoeff hCW))
    (hχj' p) hB' hA' (fun i hi ↦ (hgj i hi).trans (hcoeff hDW))
    (fun t ht i hi ↦ ((hlocal _ (hseg t ht)) i hi).trans
      (le_trans (by dsimp [W]; linarith)
        (le_mul_of_one_le_right (zero_le_one.trans hW)
          (one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))))))
  refine ⟨?_, hfast, ?_⟩
  · dsimp only [layerActualCorrectedHeight, A, B, g]
    ring
  · apply layer_actual_corrected_height_normalized_speed_ge_half hε hε₁ hL hR
      (hQ ε) (H ε) χ (e ε) (hgs ε) p hrad hQj
      (fun i hi ↦ hgj i (by omega))
    have hh : ε < 1 / (2 * (1 + U)) := hεU
    have hmul := (lt_div_iff₀ (show 0 < 2 * (1 + U) by positivity)).mp hh
    change ε * U ≤ 1 / 2
    nlinarith only [hmul, hε]

end ClosedSlab

end NLW
