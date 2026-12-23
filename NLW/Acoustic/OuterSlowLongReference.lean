module

public import NLW.Angular.OutgoingSlowComparison
import all NLW.Angular.OutgoingSlowComparison
import NLW.Angular.RoundSlowGlobalCutoff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The slow reference beyond the end of the slab

Lemma 4.7. The spatially constant reference velocity `R` solves `A R' = ε² Γ`, `A = 1 / R - 1 + s
- ε² c₀`, with the trace `outgoingSlowTrace` at `s = ε² R₀`. It exists through `s = 3 / 2 + δ` for
`0 < δ ≤ 1 / 16`, with the same logarithmic bounds up to the constants. The actual graphs reach the
end of the slab only up to a power of `ε`, so that the interval of the slow solution has to contain
`3 / 2` in its interior.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

/-- The continuation of a value `u ≥ 3 / 4` from the time `3 / 2` to `3 / 2 + δ`. -/
private theorem exists_continuation {ε Γ c₀ δ u : ℝ} (hε : 0 < ε) (hΓ : 0 < Γ) (hδ : 0 < δ)
    (hδ₁ : δ ≤ 1 / 16) (hu : 3 / 4 ≤ u) (hεΓ : ε ^ 2 * Γ ≤ 1 / 8)
    (hA : 3 / 4 ≤ outgoingSlowA ε c₀ (3 / 2) u) :
    ∃ R : ℝ → ℝ, R (3 / 2) = u ∧ ∀ s ∈ Icc (3 / 2 : ℝ) (3 / 2 + δ),
      HasDerivWithinAt R (ε ^ 2 * Γ / outgoingSlowA ε c₀ s (R s)) (Icc (3 / 2) (3 / 2 + δ)) s ∧
      u ≤ R s ∧ |R s - 1| + |outgoingSlowA ε c₀ s (R s) - s| ≤
        |u - 1| + |outgoingSlowA ε c₀ (3 / 2) u - 3 / 2| + 9 * (ε ^ 2 * Γ) * (s - 3 / 2) := by
  set k := ε ^ 2 * Γ with hk
  have hk₀ : 0 < k := by positivity
  have hab : (3 / 2 : ℝ) < 3 / 2 + δ := by linarith only [hδ]
  obtain ⟨R, hRu, hd⟩ := exists_clipped_slow_reference (c := ε ^ 2 * c₀) (u := u)
    (by norm_num : (0 : ℝ) < 3 / 2) hab hk₀.le
  set I := Icc (3 / 2 : ℝ) (3 / 2 + δ) with hI
  let v (s : ℝ) := k / max (3 / 2 / 4) (1 / max (1 / 2) (R s) - 1 + s - ε ^ 2 * c₀)
  have hv (s : ℝ) : 0 ≤ v s ∧ v s ≤ 3 * k := by
    have h₁ : (3 / 8 : ℝ) ≤ max (3 / 2 / 4) (1 / max (1 / 2) (R s) - 1 + s - ε ^ 2 * c₀) :=
      le_trans (by norm_num) (le_max_left _ _)
    refine ⟨div_nonneg hk₀.le (by linarith only [h₁]), ?_⟩
    calc _ ≤ k / (3 / 8) := div_le_div_of_nonneg_left hk₀.le (by norm_num) h₁
      _ = 8 / 3 * k := by ring
      _ ≤ _ := by linarith only [hk₀]
  have hRc : ContinuousOn R I := fun s hs ↦ (hd s hs).continuousWithinAt
  have hder {s : ℝ} (hs : s ∈ interior I) : HasDerivAt R (v s) s := by
    rw [hI, interior_Icc] at hs
    exact (hd s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)
  have hlow {s : ℝ} (hs : s ∈ I) : u ≤ R s := by
    have h := monotoneOn_of_deriv_nonneg (convex_Icc _ _) hRc
      (fun s hs ↦ (hder hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by rw [(hder hs).deriv]; exact (hv s).1)
    exact hRu ▸ h ⟨le_rfl, hab.le⟩ hs hs.1
  have hhigh {s : ℝ} (hs : s ∈ I) : R s - u ≤ 3 * k * (s - 3 / 2) := by
    have h := (convex_Icc (3 / 2 : ℝ) (3 / 2 + δ)).image_sub_le_mul_sub_of_deriv_le hRc
      (fun s hs ↦ (hder hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by rw [(hder hs).deriv]; exact (hv s).2) (3 / 2) ⟨le_rfl, hab.le⟩ s hs hs.1
    rwa [hRu] at h
  have hA₁ (s : ℝ) : outgoingSlowA ε c₀ s (R s) = outgoingSlowA ε c₀ (3 / 2) u + (s - 3 / 2) +
      (1 / R s - 1 / u) := by
    unfold outgoingSlowA
    ring
  have hrec {s : ℝ} (hs : s ∈ I) : |1 / R s - 1 / u| ≤ 6 * k * (s - 3 / 2) := by
    have h₂ : |1 / R s - 1 / u| ≤ |R s - u| / (3 / 4) ^ 2 :=
      abs_div_sub_div_le (by norm_num) (hu.trans (hlow hs)) hu
    rw [abs_of_nonneg (sub_nonneg.mpr (hlow hs))] at h₂
    have h₃ : 0 ≤ k * (s - 3 / 2) := mul_nonneg hk₀.le (sub_nonneg.mpr hs.1)
    refine h₂.trans ?_
    rw [div_le_iff₀ (by norm_num)]
    linarith only [hhigh hs, h₃]
  refine ⟨R, hRu, fun s hs ↦ ⟨?_, hlow hs, ?_⟩⟩
  · have h₁ : (1 / 2 : ℝ) ≤ R s := by linarith only [hlow hs, hu]
    have h₂ : (3 / 2 / 4 : ℝ) ≤ outgoingSlowA ε c₀ s (R s) := by
      have h₃ : 6 * k * (s - 3 / 2) ≤ 6 * (1 / 8) * (1 / 16) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hεΓ (by norm_num)) ?_ (sub_nonneg.mpr hs.1)
          (by norm_num)
        linarith only [hs.2, hδ₁]
      rw [hA₁ s]
      linarith only [(abs_le.mp ((hrec hs).trans h₃)).1, hs.1, hA]
    have h₃ := hd s hs
    rw [max_eq_right h₁] at h₃
    change HasDerivWithinAt R (k / max (3 / 2 / 4) (outgoingSlowA ε c₀ s (R s))) I s at h₃
    rwa [max_eq_right h₂] at h₃
  · have h₁ : |R s - 1| ≤ |u - 1| + 3 * k * (s - 3 / 2) := by
      have h : R s - 1 = (u - 1) + (R s - u) := by ring
      rw [h]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_of_nonneg (sub_nonneg.mpr (hlow hs))]
      exact hhigh hs
    have h₂ : |outgoingSlowA ε c₀ s (R s) - s| ≤ |outgoingSlowA ε c₀ (3 / 2) u - 3 / 2| +
        6 * k * (s - 3 / 2) := by
      have h : outgoingSlowA ε c₀ s (R s) - s = (outgoingSlowA ε c₀ (3 / 2) u - 3 / 2) +
          (1 / R s - 1 / u) := by rw [hA₁ s]; ring
      rw [h]
      exact (abs_add_le _ _).trans (add_le_add le_rfl (hrec hs))
    linarith only [h₁, h₂]

/-- The reference of `OutgoingSlowComparison` continued to `[ε² R₀, 3 / 2 + δ]`, as a solution of
the equation in the interval. -/
private theorem exists_long_solution {ε Γ c₀ R₀ δ : ℝ} (hε : 0 < ε) (hΓ : 0 < Γ)
    (hR₀ : 1 ≤ R₀) (hδ : 0 < δ) (hδ₁ : δ ≤ 1 / 16) (haS : ε ^ 2 * R₀ < 3 / 2) (hεΓ : ε ^ 2 * Γ ≤ 1 / 8)
    (hlarge : 8 * (|c₀| + Γ * (1 + Real.log R₀)) + 12 * Γ < R₀) :
    let a := ε ^ 2 * R₀
    let B := |c₀| + Γ * (1 + Real.log R₀)
    ∃ R : ℝ → ℝ, R a = outgoingSlowTrace ε Γ c₀ R₀ ∧ ∀ t ∈ Icc a (3 / 2 + δ),
      HasDerivWithinAt R (ε ^ 2 * Γ / outgoingSlowA ε c₀ t (R t)) (Icc a (3 / 2 + δ)) t ∧ 3 / 4 ≤ R t ∧
        |R t - 1| + |outgoingSlowA ε c₀ t (R t) - t| ≤
          ε ^ 2 * (4 * B + 9 * Γ + 6 * Γ * Real.log (t / a)) := by
  intro a B
  obtain ⟨R₁, htrace, h₁⟩ := exists_outgoing_slow_reference hε hΓ hR₀ le_rfl haS hlarge
  have hεs : 0 < ε ^ 2 := pow_pos hε 2
  have ha : 0 < a := mul_pos hεs (zero_lt_one.trans_le hR₀)
  have hkΓ : 0 < ε ^ 2 * Γ := mul_pos hεs hΓ
  have hm : (3 / 2 : ℝ) ∈ Icc a (3 / 2) := ⟨haS.le, le_rfl⟩
  obtain ⟨-, hu, hAl, -, hlog, -, -⟩ := h₁ _ hm
  obtain ⟨R₂, hR₂, h₂⟩ := exists_continuation (c₀ := c₀) hε hΓ hδ hδ₁ hu hεΓ
    (by linarith only [hAl])
  let R (s : ℝ) : ℝ := if s ≤ 3 / 2 then R₁ s else R₂ s
  have e₁ {s : ℝ} (hs : s ≤ 3 / 2) : R s = R₁ s := ite_eq_left hs
  have e₂ {s : ℝ} (hs : 3 / 2 ≤ s) : R s = R₂ s := by
    rcases hs.eq_or_lt with h | h
    · rw [← h, hR₂]
      exact e₁ le_rfl
    · exact ite_eq_right (not_le.mpr h)
  have hd₁ {s : ℝ} (hs : s ∈ Icc a (3 / 2)) :
      HasDerivWithinAt R (ε ^ 2 * Γ / outgoingSlowA ε c₀ s (R s)) (Icc a (3 / 2)) s := by
    rw [e₁ hs.2]
    exact (h₁ s hs).1.congr (fun x hx ↦ e₁ hx.2) (e₁ hs.2)
  have hd₂ {s : ℝ} (hs : s ∈ Icc (3 / 2 : ℝ) (3 / 2 + δ)) :
      HasDerivWithinAt R (ε ^ 2 * Γ / outgoingSlowA ε c₀ s (R s)) (Icc (3 / 2) (3 / 2 + δ)) s := by
    rw [e₂ hs.1]
    exact (h₂ s hs).1.congr (fun x hx ↦ e₂ hx.1) (e₂ hs.1)
  have hS : (3 / 2 : ℝ) ≤ 3 / 2 + δ := by linarith only [hδ]
  refine ⟨R, (e₁ haS.le).trans htrace, fun t ht ↦ ?_⟩
  rcases lt_trichotomy t (3 / 2) with hlt | rfl | hgt
  · have hs : t ∈ Icc a (3 / 2) := ⟨ht.1, hlt.le⟩
    refine ⟨(hd₁ hs).mono_of_mem_nhdsWithin ?_, ?_, ?_⟩
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with x hx hx'
      exact ⟨hx.1, le_of_lt hx'⟩
    · rw [e₁ hlt.le]
      exact (h₁ t hs).2.1
    · rw [e₁ hlt.le]
      refine (h₁ t hs).2.2.2.2.1.trans (mul_le_mul_of_nonneg_left ?_ hεs.le)
      change 4 * B + _ ≤ _
      linarith only [hΓ]
  · refine ⟨?_, by rw [e₁ le_rfl]; exact hu, ?_⟩
    · have h := (hd₁ hm).union (hd₂ ⟨le_rfl, hS⟩)
      rwa [Icc_union_Icc_eq_Icc haS.le hS] at h
    · rw [e₁ le_rfl]
      refine hlog.trans (mul_le_mul_of_nonneg_left ?_ hεs.le)
      change 4 * B + _ ≤ _
      linarith only [hΓ]
  · have hs : t ∈ Icc (3 / 2 : ℝ) (3 / 2 + δ) := ⟨hgt.le, ht.2⟩
    obtain ⟨-, h₃, h₄⟩ := h₂ t hs
    refine ⟨(hd₂ hs).mono_of_mem_nhdsWithin ?_, ?_, ?_⟩
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with x hx hx'
      exact ⟨le_of_lt hx', hx.2⟩
    · rw [e₂ hgt.le]
      exact hu.trans h₃
    · rw [e₂ hgt.le]
      have h₅ : Real.log (3 / 2 / a) ≤ Real.log (t / a) :=
        Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hgt.le ha.le)
      have h₆ := mul_le_mul_of_nonneg_left h₅ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 6) hkΓ.le)
      have h₇ : 9 * (ε ^ 2 * Γ) * (t - 3 / 2) ≤ 9 * (ε ^ 2 * Γ) * 1 :=
        mul_le_mul_of_nonneg_left (by linarith only [ht.2, hδ₁]) (by positivity)
      refine h₄.trans ?_
      change _ ≤ ε ^ 2 * (4 * B + 6 * Γ * Real.log (3 / 2 / a)) at hlog
      linarith only [hlog, h₆, h₇]

/-- The reference velocity of Lemma 4.7 on `[ε² R₀, 3 / 2 + δ]`, `0 < δ ≤ 1 / 16`, as a smooth
function on the line. The hypotheses on the parameters are those on `[ε² R₀, 3 / 2]` and `ε² Γ ≤ 1 /
8`. -/
theorem exists_contDiff_outerSlow_long_reference {ε Γ c₀ R₀ δ : ℝ} (hε : 0 < ε) (hΓ : 0 < Γ)
    (hR₀ : 1 ≤ R₀) (hδ : 0 < δ) (hδ₁ : δ ≤ 1 / 16) (haS : ε ^ 2 * R₀ < 3 / 2) (hεΓ : ε ^ 2 * Γ ≤ 1 / 8)
    (hlarge : 8 * (|c₀| + Γ * (1 + Real.log R₀)) + 12 * Γ < R₀)
    (hpos : ∀ t ≥ ε ^ 2 * R₀, ε ^ 2 * (4 * (|c₀| + Γ * (1 + Real.log R₀)) + 9 * Γ +
      6 * Γ * Real.log (t / (ε ^ 2 * R₀))) ≤ t / 4) :
    ∃ R : ℝ → ℝ, ContDiff ℝ ∞ R ∧ R (ε ^ 2 * R₀) = outgoingSlowTrace ε Γ c₀ R₀ ∧
      ∀ t ∈ Icc (ε ^ 2 * R₀) (3 / 2 + δ),
        3 / 4 ≤ R t ∧ deriv R t = ε ^ 2 * Γ / outgoingSlowA ε c₀ t (R t) ∧
        |R t - 1| + |outgoingSlowA ε c₀ t (R t) - t| ≤
          ε ^ 2 * (4 * (|c₀| + Γ * (1 + Real.log R₀)) + 9 * Γ +
            6 * Γ * Real.log (t / (ε ^ 2 * R₀))) := by
  obtain ⟨u, htrace, hu⟩ := exists_long_solution hε hΓ hR₀ hδ hδ₁ haS hεΓ hlarge
  set a := ε ^ 2 * R₀
  have ha : 0 < a := mul_pos (pow_pos hε 2) (zero_lt_one.trans_le hR₀)
  have hab : a < 3 / 2 + δ := by linarith only [haS, hδ]
  have hdiff := uniqueDiffOn_Icc hab
  have hApos {t : ℝ} (ht : t ∈ Icc a (3 / 2 + δ)) : 0 < outgoingSlowA ε c₀ t (u t) := by
    have h := (le_add_of_nonneg_left (abs_nonneg _)).trans ((hu t ht).2.2.trans (hpos t ht.1))
    linarith only [(abs_le.mp h).1, ha, ht.1]
  have hCd : ContDiffOn ℝ ∞ u (Icc a (3 / 2 + δ)) := by
    rw [contDiffOn_infty]
    intro n
    induction n with
    | zero => exact contDiffOn_zero.mpr fun t ht ↦ (hu t ht).1.continuousWithinAt
    | succ n ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin hdiff]
      refine ⟨fun t ht ↦ (hu t ht).1.differentiableWithinAt, by simp, ?_⟩
      have hA : ContDiffOn ℝ n (fun t ↦ outgoingSlowA ε c₀ t (u t)) (Icc a (3 / 2 + δ)) := by
        unfold outgoingSlowA
        exact (((contDiffOn_const.div ih
          (fun t ht ↦ ne_of_gt (by linarith only [(hu t ht).2.1]))).sub
            contDiffOn_const).add contDiffOn_id).sub contDiffOn_const
      have hconst : ContDiffOn ℝ n (fun _ : ℝ ↦ ε ^ 2 * Γ) (Icc a (3 / 2 + δ)) := contDiffOn_const
      refine (hconst.div hA fun t ht ↦ (hApos ht).ne').congr fun t ht ↦ ?_
      exact (hu t ht).1.derivWithin (hdiff t ht)
  obtain ⟨R, hR, heq⟩ := exists_contDiff_eqOn_roundSlow_Icc hab hCd
  refine ⟨R, hR, (heq ⟨le_rfl, hab.le⟩).trans htrace, fun t ht ↦ ?_⟩
  have hd : deriv R t = ε ^ 2 * Γ / outgoingSlowA ε c₀ t (u t) := by
    calc
      _ = derivWithin R (Icc a (3 / 2 + δ)) t :=
        ((hR.differentiable (by simp) t).hasDerivAt.hasDerivWithinAt.derivWithin (hdiff t ht)).symm
      _ = derivWithin u (Icc a (3 / 2 + δ)) t := derivWithin_congr heq (heq ht)
      _ = _ := (hu t ht).1.derivWithin (hdiff t ht)
  rw [heq ht, hd]
  exact ⟨(hu t ht).2.1, rfl, (hu t ht).2.2⟩

end NLW
