module

public import NLW.Angular.LayerRoot
public import NLW.Angular.OutgoingLowEnergy
public import NLW.Angular.OutgoingReach
public import NLW.Angular.SphericalGreen

import NLW.Acoustic.OuterPhysicalPhaseBounds
import NLW.Angular.LaplaceWordCommute
import NLW.Angular.MixedLaplacian
import NLW.Angular.SourceTime

import NLW.Angular.SymmetricLifespan
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The outgoing slow comparison

The scalar reference starts from the exterior layer trace. Its positive time
coefficient is controlled on the outgoing interval by a first-contact estimate.
-/

public section

open Set Filter MeasureTheory intervalIntegral
open scoped Topology ContDiff InnerProductSpace

namespace NLW

/-- The spatially constant part of the prescribed exterior velocity trace. -/
@[expose] noncomputable def outgoingSlowTrace (ε Γ c₀ R₀ : ℝ) : ℝ :=
  1 + ε ^ 2 * (R₀ - layerRoot Γ R₀ - c₀ - Γ)

/-- The coefficient of the outgoing slow time derivative on the simple graph. -/
@[expose] noncomputable def outgoingSlowA (ε c₀ s R : ℝ) : ℝ :=
  1 / R - 1 + s - ε ^ 2 * c₀

/-- The exterior trace differs from one by the logarithmic layer defect and
the two prescribed constant offsets. -/
theorem abs_outgoingSlowTrace_sub_one {ε Γ c₀ R₀ : ℝ} (hΓ : 0 < Γ) (hR : 1 ≤ R₀) :
    |outgoingSlowTrace ε Γ c₀ R₀ - 1| ≤
      ε ^ 2 * (|c₀| + Γ * (1 + Real.log R₀)) := by
  obtain ⟨hn, hh⟩ := layer_root_right_defect hΓ hR
  rw [outgoingSlowTrace, add_sub_cancel_left, abs_mul, abs_of_nonneg (sq_nonneg ε)]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg ε)
  rw [abs_le]
  constructor <;> nlinarith only [hn, hh, le_abs_self c₀, neg_abs_le c₀, hΓ]

private theorem abs_div_sub_div_le {d x y : ℝ} (hd : 0 < d) (hx : d ≤ x) (hy : d ≤ y) :
    |1 / x - 1 / y| ≤ |x - y| / d ^ 2 := by
  have hxp := hd.trans_le hx
  have hyp := hd.trans_le hy
  rw [show 1 / x - 1 / y = (y - x) / (x * y) by field_simp,
    abs_div, abs_sub_comm y x, abs_of_pos (mul_pos hxp hyp)]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (sq_pos_of_pos hd)
    (by simpa only [pow_two] using mul_le_mul hx hy hd.le hxp.le)

private theorem exists_clipped_slow_reference {a b u c k : ℝ}
    (ha : 0 < a) (hab : a < b) (hk : 0 ≤ k) :
    ∃ R : ℝ → ℝ, R a = u ∧ ∀ s ∈ Icc a b,
      HasDerivWithinAt R (k / max (a / 4) (1 / max (1 / 2) (R s) - 1 + s - c))
        (Icc a b) s := by
  let F (t r : ℝ) := k / max (a / 4) (1 / max (1 / 2) r - 1 + (a + t) - c)
  let M := Real.toNNReal (k / (a / 4))
  let L := Real.toNNReal (k * (1 / (1 / 2 : ℝ) ^ 2) / (a / 4) ^ 2)
  have hd : 0 < a / 4 := by positivity
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hM : (M : ℝ) = k / (a / 4) := by dsimp only [M]; rw [Real.coe_toNNReal', max_eq_left (by positivity)]
  have hL : (L : ℝ) = k * (1 / (1 / 2 : ℝ) ^ 2) / (a / 4) ^ 2 :=
    by dsimp only [L]; rw [Real.coe_toNNReal', max_eq_left (by positivity)]
  have hc : Continuous (Function.uncurry F) := by
    unfold Function.uncurry F
    have hr : Continuous (fun p : ℝ × ℝ ↦ max (1 / 2 : ℝ) p.2) :=
      continuous_const.max continuous_snd
    have hq : Continuous (fun p : ℝ × ℝ ↦
        1 / max (1 / 2 : ℝ) p.2 - 1 + (a + p.1) - c) :=
      (((continuous_const.div hr fun _ ↦ (hhalf.trans_le (le_max_left _ _)).ne').sub
        continuous_const).add (continuous_const.add continuous_fst)).sub continuous_const
    exact continuous_const.div (continuous_const.max hq)
      (fun _ ↦ (hd.trans_le (le_max_left _ _)).ne')
  have hl (t : ℝ) : LipschitzWith L (F t) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    let g (r : ℝ) := 1 / max (1 / 2) r - 1 + (a + t) - c
    have h₁ : |g x - g y| ≤ |x - y| / (1 / 2 : ℝ) ^ 2 := by
      rw [show g x - g y = 1 / max (1 / 2) x - 1 / max (1 / 2) y by dsimp [g]; ring]
      exact (abs_div_sub_div_le hhalf (le_max_left _ _) (le_max_left _ _)).trans
        (div_le_div_of_nonneg_right (by
          simpa only [max_comm] using abs_max_sub_max_le_abs x y (1 / 2 : ℝ)) (sq_nonneg _))
    rw [Real.dist_eq, Real.dist_eq, hL, show F t x - F t y =
      k * (1 / max (a / 4) (g x) - 1 / max (a / 4) (g y)) by dsimp [F, g]; ring,
      abs_mul, abs_of_nonneg hk]
    calc
      _ ≤ k * (|max (a / 4) (g x) - max (a / 4) (g y)| / (a / 4) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (abs_div_sub_div_le hd (le_max_left _ _) (le_max_left _ _)) hk
      _ ≤ k * ((|x - y| / (1 / 2 : ℝ) ^ 2) / (a / 4) ^ 2) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
          ((show |max (a / 4) (g x) - max (a / 4) (g y)| ≤ |g x - g y| by
            simpa only [max_comm] using abs_max_sub_max_le_abs (g x) (g y) (a / 4)).trans h₁)
          (sq_nonneg _)) hk
      _ = _ := by ring
  have hbound (t r : ℝ) : ‖F t r‖ ≤ M := by
    rw [hM, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hk (hd.le.trans (le_max_left _ _)))]
    exact div_le_div_of_nonneg_left hk hd (le_max_left _ _)
  obtain ⟨v, hv, _, hdv⟩ :=
    exists_interval_ode_of_closed_trapping (F := F) (Ω := univ) (K := univ)
      (M := M) (sub_pos.mpr hab) (mem_univ u) isClosed_univ (Subset.rfl)
      hc.continuousOn
      (fun t _ x _ ↦ ⟨1, by norm_num, subset_univ _, L, fun s _ ↦ (hl s).lipschitzOnWith⟩)
      (fun t _ r _ ↦ hbound t r) (fun _ _ _ _ _ _ _ _ ↦ mem_univ _)
  refine ⟨fun s ↦ v (s - a), by change v (a - a) = u; rw [sub_self, hv], ?_⟩
  intro s hs
  have hmap : MapsTo (fun s : ℝ ↦ s - a) (Icc a b) (Icc 0 (b - a)) :=
    fun x hx ↦ ⟨sub_nonneg.mpr hx.1, sub_le_sub_right hx.2 _⟩
  have hh := (hdv (s - a) (hmap hs)).scomp s
    ((hasDerivAt_id' s).sub_const a).hasDerivWithinAt hmap
  simpa only [Function.comp_def, smul_eq_mul, one_mul, mul_one, F, add_sub_cancel] using hh

private theorem hasDerivAt_log_ratio {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    HasDerivAt (fun t ↦ Real.log (t / a)) s⁻¹ s := by
  convert (Real.hasDerivAt_log (div_pos hs ha).ne').comp s
    ((hasDerivAt_id' s).div_const a) using 1
  · rfl
  · rw [inv_div]
    field_simp

/-- The exterior reference exists on the whole outgoing interval. The
explicit large-radius condition makes the first-contact estimate strict. -/
theorem exists_outgoing_slow_reference {ε Γ c₀ R₀ S : ℝ}
    (hε : 0 < ε) (hΓ : 0 < Γ) (hR : 1 ≤ R₀)
    (hS : S ≤ 3 / 2) (haS : ε ^ 2 * R₀ < S)
    (hlarge : 8 * (|c₀| + Γ * (1 + Real.log R₀)) + 12 * Γ < R₀) :
    let a := ε ^ 2 * R₀
    let B := |c₀| + Γ * (1 + Real.log R₀)
    ∃ R : ℝ → ℝ, R a = outgoingSlowTrace ε Γ c₀ R₀ ∧
      ∀ s ∈ Icc a S,
        HasDerivWithinAt R (ε ^ 2 * Γ / outgoingSlowA ε c₀ s (R s)) (Icc a S) s ∧
        3 / 4 ≤ R s ∧
        s / 2 < outgoingSlowA ε c₀ s (R s) ∧ outgoingSlowA ε c₀ s (R s) < 2 * s ∧
        |R s - 1| + |outgoingSlowA ε c₀ s (R s) - s| ≤
          ε ^ 2 * (4 * B + 6 * Γ * Real.log (s / a)) ∧
        ε ^ 2 * Γ / (2 * s) ≤ ε ^ 2 * Γ / outgoingSlowA ε c₀ s (R s) ∧
        ε ^ 2 * Γ / outgoingSlowA ε c₀ s (R s) ≤ 2 * (ε ^ 2 * Γ) / s := by
  let a := ε ^ 2 * R₀
  let B := |c₀| + Γ * (1 + Real.log R₀)
  let k := ε ^ 2 * Γ
  let u := outgoingSlowTrace ε Γ c₀ R₀
  change ∃ R : ℝ → ℝ, R a = u ∧ _
  have he : 0 < ε ^ 2 := sq_pos_of_pos hε
  have ha : 0 < a := mul_pos he (zero_lt_one.trans_le hR)
  have hk : 0 < k := mul_pos he hΓ
  have hB : |c₀| ≤ B := le_add_of_nonneg_right
    (mul_nonneg hΓ.le (by linarith only [Real.log_nonneg hR]))
  have hBn : 0 ≤ B := (abs_nonneg _).trans hB
  have hu : |u - 1| ≤ ε ^ 2 * B := abs_outgoingSlowTrace_sub_one hΓ hR
  have hlarge' : ε ^ 2 * (8 * B + 12 * Γ) < a :=
    mul_lt_mul_of_pos_left hlarge he
  have hquarter : ε ^ 2 * B < 1 / 4 := by
    have hh := mul_nonneg he.le hΓ.le
    nlinarith only [hlarge', hh, haS, hS]
  have hul : 3 / 4 ≤ u := by linarith only [(abs_le.mp hu).1, hquarter]
  obtain ⟨R, hRu, hd⟩ := exists_clipped_slow_reference (c := ε ^ 2 * c₀)
    (u := u) ha haS hk.le
  let A (s : ℝ) := outgoingSlowA ε c₀ s (R s)
  let v (s : ℝ) := k / max (a / 4) (1 / max (1 / 2) (R s) - 1 + s - ε ^ 2 * c₀)
  have hRc : ContinuousOn R (Icc a S) := fun s hs ↦ (hd s hs).continuousWithinAt
  have hmono : MonotoneOn R (Icc a S) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc a S) hRc
    · rw [interior_Icc]
      exact fun s hs ↦ ((hd s (Ioo_subset_Icc_self hs)).hasDerivAt
        (Icc_mem_nhds hs.1 hs.2)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro s hs
      rw [((hd s (Ioo_subset_Icc_self hs)).hasDerivAt (Icc_mem_nhds hs.1 hs.2)).deriv]
      exact div_nonneg hk.le ((show 0 ≤ a / 4 by positivity).trans (le_max_left _ _))
  have hRlow (s : ℝ) (hs : s ∈ Icc a S) : 3 / 4 ≤ R s :=
    hul.trans (hRu ▸ hmono ⟨le_rfl, haS.le⟩ hs hs.1)
  have hAc : ContinuousOn A (Icc a S) :=
    (((continuousOn_const.div hRc fun s hs ↦
      (by linarith only [hRlow s hs] : 0 < R s).ne').sub continuousOn_const).add
        continuousOn_id).sub continuousOn_const
  have hdefect (s : ℝ) (hs : s ∈ Icc a S) :
      |A s - s| ≤ 2 * |R s - 1| + ε ^ 2 * |c₀| := by
    have hpos : 0 < R s := by linarith only [hRlow s hs]
    have hrec : |1 / R s - 1| ≤ 2 * |R s - 1| := by
      rw [show 1 / R s - 1 = -(R s - 1) / R s by field_simp; ring,
        abs_div, abs_neg, abs_of_pos hpos]
      apply (div_le_iff₀ hpos).2
      have hh := mul_nonneg (abs_nonneg (R s - 1)) (show 0 ≤ 2 * R s - 1 by
        linarith only [hRlow s hs])
      linarith only [hh]
    rw [show A s - s = (1 / R s - 1) - ε ^ 2 * c₀ by dsimp [A, outgoingSlowA]; ring]
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_of_nonneg he.le]
    exact add_le_add hrec le_rfl
  have hstrict (s : ℝ) (hs : a ≤ s) :
      ε ^ 2 * (3 * B + 4 * Γ * Real.log (s / a)) < s / 2 := by
    have hp := ha.trans_le hs
    have hlog := Real.log_le_sub_one_of_pos (div_pos hp ha)
    have hs₁ : 1 ≤ s / a := (le_div_iff₀ ha).2 (by simpa using hs)
    have hmul := mul_le_mul_of_nonneg_left hlog (show 0 ≤ 4 * Γ by positivity)
    have hmul' := mul_le_mul_of_nonneg_right (show 3 * B + 4 * Γ ≤ 4 * B + 6 * Γ by
      linarith only [hBn, hΓ]) (show 0 ≤ s / a by positivity)
    have hh := mul_nonneg (show 0 ≤ 3 * B by positivity) (show 0 ≤ s / a - 1 by linarith)
    have hsmall : ε ^ 2 * (3 * B + 4 * Γ * Real.log (s / a)) ≤
        ε ^ 2 * ((4 * B + 6 * Γ) * (s / a)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hmul, hmul', hh, hΓ]) he.le
    apply hsmall.trans_lt
    have hhalf : ε ^ 2 * (4 * B + 6 * Γ) < a / 2 := by linarith only [hlarge']
    calc
      _ = (ε ^ 2 * (4 * B + 6 * Γ)) * (s / a) := by ring
      _ < (a / 2) * (s / a) := mul_lt_mul_of_pos_right hhalf (div_pos hp ha)
      _ = _ := by field_simp
  have hinitial : |A a - a| < a / 2 := by
    apply (hdefect a ⟨le_rfl, haS.le⟩).trans_lt
    rw [hRu]
    have hh := mul_le_mul_of_nonneg_left hB he.le
    have hh' := hstrict a le_rfl
    rw [div_self ha.ne', Real.log_one, mul_zero, add_zero] at hh'
    nlinarith only [hu, hh, hh']
  have hlogbound (s : ℝ) (hs : s ∈ Icc a S)
      (hbelow : ∀ t ∈ Ioo a s, |A t - t| < t / 2) :
      |R s - 1| ≤ ε ^ 2 * (B + 2 * Γ * Real.log (s / a)) := by
    let f (t : ℝ) := 2 * k * Real.log (t / a) - R t
    have hsub : Icc a s ⊆ Icc a S := Icc_subset_Icc_right hs.2
    have hfc : ContinuousOn f (Icc a s) :=
      ((Real.continuousOn_log.comp (continuousOn_id.div_const a)
        (fun t (ht : t ∈ Icc a s) ↦ (div_pos (ha.trans_le ht.1) ha).ne')).const_mul
          (2 * k)).sub (hRc.mono hsub)
    have hfmono : MonotoneOn f (Icc a s) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc a s) hfc
      · rw [interior_Icc]
        intro t ht
        have htd := (hd t (hsub (Ioo_subset_Icc_self ht))).hasDerivAt
          (Icc_mem_nhds ht.1 (ht.2.trans_le hs.2))
        exact (((hasDerivAt_log_ratio ha (ha.trans ht.1)).const_mul (2 * k)).sub
          htd).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]
        intro t ht
        have htm := hsub (Ioo_subset_Icc_self ht)
        have htd := (hd t htm).hasDerivAt (Icc_mem_nhds ht.1 (ht.2.trans_le hs.2))
        have hA : t / 2 ≤ A t := by linarith only [(abs_lt.mp (hbelow t ht)).1]
        have htpos := ha.trans ht.1
        have hhalf : 1 / 2 ≤ R t := by linarith only [hRlow t htm]
        have ha4 : a / 4 ≤ A t := by linarith only [hA, htpos, ht.1]
        change HasDerivAt R (v t) t at htd
        have hv : v t = k / A t := by
          dsimp only [v]
          rw [max_eq_right hhalf]
          change k / max (a / 4) (A t) = k / A t
          rw [max_eq_right ha4]
        have hfd : HasDerivAt f (2 * k * t⁻¹ - v t) t :=
          ((hasDerivAt_log_ratio ha htpos).const_mul (2 * k)).sub htd
        rw [hfd.deriv, hv]
        have hle := div_le_div_of_nonneg_left hk.le (half_pos htpos) hA
        rw [show k / (t / 2) = 2 * k * t⁻¹ by ring] at hle
        exact sub_nonneg.mpr hle
    have hf := hfmono ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
    change 2 * k * Real.log (a / a) - R a ≤ 2 * k * Real.log (s / a) - R s at hf
    rw [div_self ha.ne', Real.log_one, mul_zero, zero_sub, hRu] at hf
    have hm := hmono ⟨le_rfl, haS.le⟩ hs hs.1
    rw [hRu] at hm
    have hl := mul_nonneg hk.le (Real.log_nonneg ((le_div_iff₀ ha).2 (by simpa using hs.1)))
    rw [abs_le] at hu ⊢
    constructor <;> nlinarith only [hm, hf, hu.1, hu.2, hl]
  have hstay (s : ℝ) (hs : s ∈ Icc a S) : |A s - s| < s / 2 := by
    rcases hs.1.eq_or_lt with heq | _
    · rw [← heq]
      exact hinitial
    let exits := {t ∈ Icc a S | t / 2 ≤ |A t - t|}
    have hcompact : IsCompact exits := by
      let K := Icc a S
      let _ : CompactSpace K := isCompact_iff_compactSpace.mp isCompact_Icc
      let e : Set K := {t | (t : ℝ) / 2 ≤ |A t - t|}
      have hc' : IsClosed e := isClosed_le (continuous_subtypeVal.div_const 2)
        (((hAc.sub continuousOn_id).abs).domRestrict)
      have hce := hc'.isCompact.image (continuous_subtypeVal : Continuous (Subtype.val : K → ℝ))
      convert hce using 1
      ext t
      constructor
      · intro ht
        exact ⟨⟨t, ht.1⟩, ht.2, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.property, hx⟩
    by_contra! hexit
    obtain ⟨t, ht, hmin⟩ := hcompact.exists_isMinOn ⟨s, hs, hexit⟩ continuous_id.continuousOn
    have hbelow (r : ℝ) (hr : r ∈ Ioo a t) : |A r - r| < r / 2 := by
      by_contra! hbad
      exact (not_le_of_gt hr.2) (isMinOn_iff.mp hmin r ⟨⟨hr.1.le, hr.2.le.trans ht.1.2⟩, hbad⟩)
    have hh := hlogbound t ht.1 hbelow
    have hD := hdefect t ht.1
    have hB' := mul_le_mul_of_nonneg_left hB he.le
    have hbound := hstrict t ht.1.1
    linarith only [ht.2, hD, hB', hbound, show
      2 * |R t - 1| ≤ ε ^ 2 * (2 * B + 4 * Γ * Real.log (t / a)) by
        nlinarith only [hh]]
  refine ⟨R, hRu, fun s hs ↦ ?_⟩
  have hp := ha.trans_le hs.1
  have hstay' := abs_lt.mp (hstay s hs)
  have hlo : s / 2 < A s := by linarith only [hstay'.1]
  have hhi : A s < 2 * s := by linarith only [hstay'.2, hp]
  have hhalf : 1 / 2 ≤ R s := by linarith only [hRlow s hs]
  have ha4 : a / 4 ≤ A s := by linarith only [hlo, hp, hs.1]
  have hd' := hd s hs
  rw [max_eq_right hhalf] at hd'
  change HasDerivWithinAt R (k / max (a / 4) (A s)) (Icc a S) s at hd'
  rw [max_eq_right ha4] at hd'
  refine ⟨hd', hRlow s hs, hlo, hhi, ?_,
    div_le_div_of_nonneg_left hk.le (hlo.trans' (half_pos hp)) hhi.le, ?_⟩
  · have hW := hlogbound s hs (fun t ht ↦ hstay t ⟨ht.1.le, ht.2.le.trans hs.2⟩)
    have hD := hdefect s hs
    have hB' := mul_le_mul_of_nonneg_left hB he.le
    nlinarith only [hW, hD, hB']
  · calc
      k / A s ≤ k / (s / 2) := div_le_div_of_nonneg_left hk.le (half_pos hp) hlo.le
      _ = 2 * k / s := by rw [div_div_eq_mul_div]; ring

/-- Integrating the scalar velocity gives the reference potential with
exactly the prescribed initial potential. -/
theorem exists_outgoing_slow_reference_potential {X : Type*} {a b : ℝ}
    {R : ℝ → ℝ} (hR : ContinuousOn R (Icc a b)) (Gi : X → ℝ) :
    ∃ G : ℝ → X → ℝ, G a = Gi ∧
      (∀ s x, G s x - Gi x = -(∫ t in a..s, R t) / 2) ∧
      ∀ s ∈ Ioo a b, ∀ x, HasDerivAt (fun t ↦ G t x) (-(R s) / 2) s := by
  let G (s : ℝ) (x : X) := Gi x - (∫ t in a..s, R t) / 2
  refine ⟨G, funext fun x ↦ by simp only [G, integral_same, zero_div, sub_zero],
    fun s x ↦ by dsimp only [G]; ring, fun s hs x ↦ ?_⟩
  have hc : ContinuousAt R s :=
    (hR s (Ioo_subset_Icc_self hs)).continuousAt (Icc_mem_nhds hs.1 hs.2)
  have hi := integral_hasDerivAt_right
    ((hR.mono (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le)
    (ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioo
      (fun t ht ↦ (hR t (Ioo_subset_Icc_self ht)).continuousAt (Icc_mem_nhds ht.1 ht.2))
      s hs) hc
  simpa only [G, neg_div] using (hi.div_const 2).const_sub (Gi x)

/-- With zero momentum mismatch, bounded initial comparison derivatives
give a square-root energy bound proportional to the slow-data size.
The measure may be the physical area restricted to the initial disk. -/
theorem outgoing_slow_initial_energy_le {X ι : Type*}
    [MeasurableSpace X] [Fintype ι] {μ : Measure X} [IsFiniteMeasure μ]
    {a δ : ℝ} {A : X → ℝ} {W : ι → X → ℝ}
    (ha : 0 < a) (hδ : 0 ≤ δ)
    (hA : ∀ x, A x ≤ 2 * a) (hW : ∀ i x, |W i x| ≤ δ)
    (hI : ∀ i, Integrable (fun x ↦ A x * W i x ^ 2) μ) :
    √((∑ i, ∫ x, A x * W i x ^ 2 ∂μ) / a) ≤
      √(2 * (Fintype.card ι : ℝ) * μ.real univ) * δ := by
  have hbound (i : ι) : (∫ x, A x * W i x ^ 2 ∂μ) ≤ μ.real univ * (2 * a * δ ^ 2) := by
    rw [← smul_eq_mul, ← MeasureTheory.integral_const]
    apply integral_mono (hI i) (integrable_const _)
    intro x
    have hw := (sq_le_sq₀ (abs_nonneg (W i x)) hδ).2 (hW i x)
    rw [sq_abs] at hw
    exact (mul_le_mul_of_nonneg_right (hA x) (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hw (by positivity))
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset ι)) (fun i _ ↦ hbound i)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have hh : (∑ i, ∫ x, A x * W i x ^ 2 ∂μ) / a ≤
      (2 * (Fintype.card ι : ℝ) * μ.real univ) * δ ^ 2 := by
    apply (div_le_iff₀ ha).2
    convert hsum using 1
    ring
  exact (Real.sqrt_le_sqrt hh).trans_eq
    (by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hδ])

/-- The initial Laplacian error enters the slow difference equation with
one half of its size. -/
theorem abs_outgoing_slow_source_le {lapGi Astar ε δ : ℝ}
    (h : |lapGi - (-2 * Astar * ε ^ 2)| ≤ δ) :
    |-lapGi / 2 - Astar * ε ^ 2| ≤ δ / 2 := by
  rw [show -lapGi / 2 - Astar * ε ^ 2 = -(lapGi - (-2 * Astar * ε ^ 2)) / 2 by ring,
    abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact div_le_div_of_nonneg_right h (by norm_num)

private theorem integral_slow_log_weight_le {a b R₀ : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hR : 1 ≤ R₀) :
    (∫ t in a..b, (1 + Real.log R₀ + Real.log (t / a)) / t ^ 2) ≤
      (2 + Real.log R₀) / a := by
  let f (t : ℝ) := -(2 + Real.log R₀ + Real.log (t / a)) / t
  have hl : ContinuousOn (fun t ↦ Real.log (t / a)) (Icc a b) :=
    Real.continuousOn_log.comp (continuousOn_id.div_const a)
      (fun _ ht ↦ (div_pos (ha.trans_le ht.1) ha).ne')
  have hne (t : ℝ) (ht : t ∈ Icc a b) : t ≠ 0 := (ha.trans_le ht.1).ne'
  have hfc : ContinuousOn f (Icc a b) :=
    ((continuousOn_const.add hl).neg).div continuousOn_id hne
  have hik : IntervalIntegrable (fun t ↦ (1 + Real.log R₀ + Real.log (t / a)) / t ^ 2)
      volume a b :=
    ((continuousOn_const.add hl).div (continuousOn_id.pow 2)
      (fun t ht ↦ pow_ne_zero _ (hne t ht))).intervalIntegrable_of_Icc hab
  have hfd (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt f ((1 + Real.log R₀ + Real.log (t / a)) / t ^ 2) t := by
    have hp := ha.trans ht.1
    convert (((hasDerivAt_log_ratio ha hp).const_add (2 + Real.log R₀)).neg.div
      (hasDerivAt_id' t) hp.ne') using 1
    field_simp [hp.ne']
    simp only [Pi.neg_apply]
    ring
  rw [integral_eq_sub_of_hasDerivAt_of_le hab hfc hfd hik]
  have hfa : f a = -(2 + Real.log R₀) / a := by
    simp only [f, div_self ha.ne', Real.log_one, add_zero]
  have hfb : f b ≤ 0 := by
    have hlog := Real.log_nonneg ((le_div_iff₀ ha).2 (by simpa using hab))
    exact div_nonpos_of_nonpos_of_nonneg
      (by linarith only [hlog, Real.log_nonneg hR]) (ha.trans_le hab).le
  rw [hfa, neg_div]
  linarith only [hfb]

/-- Integrating the outgoing slow energy inequality for the normalized energy.
The input constants multiply the slow-data size in the initial energy and in
the forcing. The factor on the right is uniform for bounded final time. -/
theorem outgoing_slow_normalized_energy_le {ε R₀ b C N ν : ℝ}
    (hε : 0 < ε) (hR : 1 ≤ R₀) (hC : 0 ≤ C) (hN : 0 ≤ N)
    {E E' : ℝ → ℝ}
    (hab : ε ^ 2 * R₀ ≤ b)
    (hEc : ContinuousOn E (Icc (ε ^ 2 * R₀) b))
    (hEn : ∀ t ∈ Icc (ε ^ 2 * R₀) b, 0 ≤ E t)
    (hEd : ∀ t ∈ Ioo (ε ^ 2 * R₀) b, HasDerivAt E (E' t) t)
    (hinit : √(E (ε ^ 2 * R₀) / (ε ^ 2 * R₀)) ≤ N * ε ^ (2 + ν))
    (henergy : ∀ t ∈ Ioo (ε ^ 2 * R₀) b,
      E' t ≤ E t / t + 2 * (C * (1 + ε ^ 2 *
        ((1 + Real.log R₀ + Real.log (t / (ε ^ 2 * R₀))) / t ^ 2))) * E t +
        2 * (N * ε ^ (2 + ν)) * √(E t / t)) :
    √(E b / b) ≤ Real.exp (C * (b - ε ^ 2 * R₀ + (2 + Real.log R₀) / R₀)) *
      (N * ε ^ (2 + ν) * (1 + Real.log (b / (ε ^ 2 * R₀)))) := by
  let a := ε ^ 2 * R₀
  let n := N * ε ^ (2 + ν)
  let l (t : ℝ) := (1 + Real.log R₀ + Real.log (t / a)) / t ^ 2
  let k (t : ℝ) := C * (1 + ε ^ 2 * l t)
  let f (t : ℝ) := n / t
  let q (t : ℝ) := E t / t
  have ha : 0 < a := mul_pos (sq_pos_of_pos hε) (zero_lt_one.trans_le hR)
  have hn : 0 ≤ n := mul_nonneg hN (Real.rpow_nonneg hε.le _)
  have ht (t : ℝ) (ht : t ∈ Icc a b) : 0 < t := ha.trans_le ht.1
  have hl : ContinuousOn l (Icc a b) :=
    (continuousOn_const.add (Real.continuousOn_log.comp (continuousOn_id.div_const a)
      (fun t hm ↦ (div_pos (ht t hm) ha).ne'))).div (continuousOn_id.pow 2)
        (fun t hm ↦ pow_ne_zero _ (ht t hm).ne')
  have hk : ContinuousOn k (Icc a b) := ((hl.const_mul _).const_add _).const_mul _
  have hf : ContinuousOn f (Icc a b) :=
    continuousOn_const.div continuousOn_id (fun t hm ↦ (ht t hm).ne')
  have hq : ContinuousOn q (Icc a b) :=
    hEc.div continuousOn_id (fun t hm ↦ (ht t hm).ne')
  have hkn (t : ℝ) (hm : t ∈ Icc a b) : 0 ≤ k t := by
    have hlog := Real.log_nonneg ((le_div_iff₀ ha).2 (by simpa using hm.1))
    have hl₀ := Real.log_nonneg hR
    dsimp only [k, l]
    positivity
  have hdq (t : ℝ) (hm : t ∈ Ioo a b) :
      HasDerivAt q ((E' t - E t / t) / t) t := by
    convert (hEd t hm).div (hasDerivAt_id' t) (ha.trans hm.1).ne' using 1
    field_simp [(ha.trans hm.1).ne']
  have hineq (t : ℝ) (hm : t ∈ Ioo a b) :
      (E' t - E t / t) / t ≤ 2 * k t * q t + 2 * f t * √(q t) := by
    apply (div_le_iff₀ (ha.trans hm.1)).2
    have hh := henergy t hm
    change E' t ≤ E t / t + 2 * k t * E t + 2 * n * √(q t) at hh
    have heq : (2 * k t * q t + 2 * f t * √(q t)) * t =
        2 * k t * E t + 2 * n * √(q t) := by
      dsimp only [q, f]
      field_simp [(ha.trans hm.1).ne']
    rw [heq]
    linarith only [hh]
  have hgr := sqrt_le_exp_integral_mul_add_integral_of_energy hab hq hk hf
    (fun t hm ↦ div_nonneg (hEn t hm) (ht t hm).le) hkn
    (fun t hm ↦ div_nonneg hn (ht t hm).le) hdq hineq
  have hki : (∫ t in a..b, k t) ≤ C * (b - a + (2 + Real.log R₀) / R₀) := by
    change (∫ t in a..b, C * (1 + ε ^ 2 * l t)) ≤ _
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_add (intervalIntegrable_const (c := (1 : ℝ)))
        ((hl.const_mul _).intervalIntegrable_of_Icc hab),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul, mul_one]
    apply mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hC
    calc
      _ ≤ ε ^ 2 * ((2 + Real.log R₀) / a) :=
        mul_le_mul_of_nonneg_left (integral_slow_log_weight_le ha hab hR) (sq_nonneg ε)
      _ = _ := by dsimp only [a]; field_simp [hε.ne', (zero_lt_one.trans_le hR).ne']
  have hfi : (∫ t in a..b, f t) = n * Real.log (b / a) := by
    have hlg : ContinuousOn (fun t ↦ n * Real.log (t / a)) (Icc a b) :=
      (Real.continuousOn_log.comp (continuousOn_id.div_const a)
        (fun t hm ↦ (div_pos (ht t hm) ha).ne')).const_mul _
    have hfd (t : ℝ) (hm : t ∈ Ioo a b) :
        HasDerivAt (fun x ↦ n * Real.log (x / a)) (f t) t := by
      simpa only [f, div_eq_mul_inv] using
        (hasDerivAt_log_ratio ha (ha.trans hm.1)).const_mul n
    rw [integral_eq_sub_of_hasDerivAt_of_le hab hlg hfd (hf.intervalIntegrable_of_Icc hab),
      div_self ha.ne', Real.log_one, mul_zero, sub_zero]
  apply hgr.trans
  rw [hfi]
  have hlog := Real.log_nonneg ((le_div_iff₀ ha).2 (by simpa using hab))
  have hinit' : √(q a) ≤ n := hinit
  have hsum : √(q a) + n * Real.log (b / a) ≤ n * (1 + Real.log (b / a)) := by
    linarith only [hinit']
  exact mul_le_mul (Real.exp_le_exp.mpr hki) hsum
    (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hn hlog)) (Real.exp_pos _).le

/-- The slow difference equation recovers the time derivative from the
embedded velocity and divergence errors and the slow-data source. -/
theorem abs_outgoing_slow_derivative_error_le {s R Rref Rₛ Rrefₛ A w divP f M δ L : ℝ}
    (hs : 0 < s) (hA : s / 2 ≤ A)
    (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hL : 1 ≤ L)
    (hw : |Rrefₛ / (R * Rref) * w| ≤ M * δ * L)
    (hp : |divP| ≤ M * δ * L) (hf : |f| ≤ M * δ)
    (heq : A * (Rₛ - Rrefₛ) + divP / 2 - Rrefₛ / (R * Rref) * w = f) :
    |Rₛ - Rrefₛ| ≤ 5 * M * δ * L / s := by
  have hAp : 0 < A := (half_pos hs).trans_le hA
  have hh : |A * (Rₛ - Rrefₛ)| ≤ M * δ + M * δ * L / 2 + M * δ * L := by
    rw [show A * (Rₛ - Rrefₛ) = f - divP / 2 + Rrefₛ / (R * Rref) * w by
      linarith only [heq]]
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_sub _ _).trans (add_le_add hf
        (by rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            exact div_le_div_of_nonneg_right hp (by norm_num)))) hw)
  rw [abs_mul, abs_of_pos hAp] at hh
  have hML := mul_le_mul_of_nonneg_left hL (mul_nonneg hM hδ)
  have hprod := mul_le_mul_of_nonneg_right hA (abs_nonneg (Rₛ - Rrefₛ))
  apply (le_div_iff₀ hs).2
  nlinarith only [hh, hML, hprod]

/-- A derivative error smaller than half the reference margin preserves
a positive velocity slope on the outgoing interval. -/
theorem outgoing_slow_derivative_lower {s K δ L ε Γ Rₛ Rrefₛ : ℝ}
    (hs : 0 < s) (href : ε ^ 2 * Γ / (2 * s) ≤ Rrefₛ)
    (herr : |Rₛ - Rrefₛ| ≤ K * δ * L / s)
    (hsmall : K * δ * L ≤ ε ^ 2 * Γ / 4) :
    ε ^ 2 * Γ / (4 * s) ≤ Rₛ := by
  have hh := (abs_le.mp herr).1
  have h₁ := (div_le_iff₀ (show 0 < 2 * s by positivity)).1 href
  have h₂ := mul_le_mul_of_nonneg_right hh hs.le
  rw [neg_mul, div_mul_cancel₀ _ hs.ne'] at h₂
  apply (div_le_iff₀ (show 0 < 4 * s by positivity)).2
  nlinarith only [h₁, h₂, hsmall]

/-- Subtracting the scalar reference leaves the reaction and the initial
Laplacian source of the slow difference equation. -/
theorem outgoing_slow_difference_equation {ε Γ c₀ s R Rref Rₛ Rrefₛ lapG lapGi ℓ Astar : ℝ}
    (hR : R ≠ 0) (hRref : Rref ≠ 0) (hstar : Γ + 2 * ℓ = Astar)
    (href : outgoingSlowA ε c₀ s Rref * Rrefₛ = ε ^ 2 * Γ)
    (heq : outgoingSlowA ε c₀ s R * Rₛ + lapG / 2 = -(2 * ℓ * ε ^ 2)) :
    outgoingSlowA ε c₀ s R * (Rₛ - Rrefₛ) + (lapG - lapGi) / 2 -
      Rrefₛ / (R * Rref) * (R - Rref) = -lapGi / 2 - Astar * ε ^ 2 := by
  have hsub : outgoingSlowA ε c₀ s Rref - outgoingSlowA ε c₀ s R =
      (R - Rref) / (R * Rref) := by
    unfold outgoingSlowA
    field_simp [hR, hRref]
    ring
  rw [show Rrefₛ / (R * Rref) * (R - Rref) =
    Rrefₛ * ((R - Rref) / (R * Rref)) by ring, ← hsub]
  linear_combination heq - href - ε ^ 2 * hstar

/-- A scaled rotation word commutes with the round principal operator in
the slow difference equation. The two products retain their derivatives on
the coefficients. -/
theorem outgoing_slow_commuted_equation
    {w g : ℝ → Space → ℝ} {A Q f : Space → ℝ}
    (hw : ContDiff ℝ ∞ (Function.uncurry w)) (hg : ContDiff ℝ ∞ (Function.uncurry g))
    (hA : ContDiff ℝ ∞ A) (hQ : ContDiff ℝ ∞ Q) (hf : ContDiff ℝ ∞ f)
    (J s : ℝ) (v : List (Fin 3 × Fin 3))
    (heq : ∀ y : UnitSphere,
      A y * deriv (fun t ↦ w t y) s +
        ((J ^ 2)⁻¹ / 2) * sphericalLaplaceAt (g s) y = f y + Q y * w s y)
    (hgEq : ∀ y : UnitSphere, deriv (fun t ↦ g t y) s = -(w s y) / 2)
    (y : UnitSphere) :
    A y * deriv (fun t ↦ scaledAngularWord J v (w t) y) s +
        ((J ^ 2)⁻¹ / 2) * sphericalLaplaceAt (scaledAngularWord J v (g s)) y =
      scaledAngularWord J v f y + scaledAngularWord J v (fun z ↦ Q z * w s z) y -
        (scaledAngularWord J v (fun z ↦ A z * deriv (fun t ↦ w t z) s) y -
          A y * deriv (fun t ↦ scaledAngularWord J v (w t) y) s) ∧
    deriv (fun t ↦ scaledAngularWord J v (g t) y) s =
      -(scaledAngularWord J v (w s) y) / 2 := by
  have hw₀ : ContDiff ℝ ∞ (w s) := hw.comp (contDiff_const.prodMk contDiff_id)
  have hg₀ : ContDiff ℝ ∞ (g s) := hg.comp (contDiff_const.prodMk contDiff_id)
  have hw₁ : ContDiff ℝ ∞ (fun z ↦ deriv (fun t ↦ w t z) s) := by
    simpa only [iteratedDeriv_one, Function.comp_def, Function.uncurry, id_eq] using
      (contDiff_uncurry_iteratedDeriv_time hw 1).comp (contDiff_const.prodMk contDiff_id)
  have hg₁ : ContDiff ℝ ∞ (fun z ↦ deriv (fun t ↦ g t z) s) := by
    simpa only [iteratedDeriv_one, Function.comp_def, Function.uncurry, id_eq] using
      (contDiff_uncurry_iteratedDeriv_time hg 1).comp (contDiff_const.prodMk contDiff_id)
  have hL := contDiff_sphericalLaplaceAt hg₀
  have he : EqOn (fun z ↦ A z * deriv (fun t ↦ w t z) s +
        ((J ^ 2)⁻¹ / 2) * sphericalLaplaceAt (g s) z)
      (fun z ↦ f z + Q z * w s z) (Metric.sphere (0 : Space) 1) :=
    fun z hz ↦ heq ⟨z, hz⟩
  have hh := scaledAngularWord_eqOn_unitSphere J v
    ((hA.mul hw₁).add (contDiff_const.mul hL)) (hf.add (hQ.mul hw₀)) he y.property
  rw [scaledAngularWord_add_const_mul J _ v (hA.mul hw₁) hL,
    show scaledAngularWord J v (fun z ↦ f z + Q z * w s z) =
      (fun z ↦ scaledAngularWord J v f z + scaledAngularWord J v (fun x ↦ Q x * w s x) z) by
      simpa only [one_mul] using scaledAngularWord_add_const_mul J 1 v hf (hQ.mul hw₀)] at hh
  change _ + _ * scaledAngularWord J v (sphericalLaplaceAt (g s)) y = _ at hh
  rw [← sphericalLaplaceAt_scaledAngularWord J v hg₀ y] at hh
  constructor
  · linarith only [hh]
  · rw [deriv_scaledAngularWord hg]
    have he' : EqOn (fun z ↦ deriv (fun t ↦ g t z) s) (fun z ↦ (-1 / 2 : ℝ) * w s z)
        (Metric.sphere (0 : Space) 1) := by
      intro z hz
      change deriv (fun t ↦ g t z) s = (-1 / 2 : ℝ) * w s z
      rw [hgEq ⟨z, hz⟩]
      ring
    rw [scaledAngularWord_eqOn_unitSphere J v hg₁ (contDiff_const.mul hw₀) he' y.property,
      scaledAngularWord_const_mul J _ v hw₀]
    ring

/-- The two interior mixed terms for a single scaled rotation cancel after
integration by parts. A smooth localization retains the derivative on its
weight, which is the flux term in the localized energy. -/
theorem outgoing_slow_weighted_rotation_flux (J : ℝ) (i j : Fin 3)
    {χ W P : Space → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hW : ContDiff ℝ ∞ W) (hP : ContDiff ℝ ∞ P) :
    (∫ y : UnitSphere, χ y * W y * scaledAngularWord J [(i,j)] P y ∂sphereProb) +
      (∫ y : UnitSphere, χ y * scaledAngularWord J [(i,j)] W y * P y ∂sphereProb) =
      -(∫ y : UnitSphere, scaledAngularWord J [(i,j)] χ y * W y * P y ∂sphereProb) := by
  let D := angularDerivative i j
  have hDχ := contDiff_angular_derivative hχ i j
  have hDW := contDiff_angular_derivative hW i j
  have hInt {F : Space → ℝ} (hF : ContDiff ℝ ∞ F) :
      Integrable (fun y : UnitSphere ↦ F y) sphereProb := by
    let _ : CompactSpace UnitSphere :=
      isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)
    exact (hF.continuous.comp continuous_subtypeVal).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h := integral_mul_angularDerivative_eq_neg (hχ.mul hW) hP i j
  have hsplit (y : UnitSphere) :
      D (fun x ↦ χ x * W x) y * P y = (χ y * D W y * P y + D χ y * W y * P y) := by
    dsimp only [D]
    rw [angularDerivative_mul i j (hχ.differentiable (by simp) _)
      (hW.differentiable (by simp) _)]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hsplit),
    integral_add (hInt ((hχ.mul hDW).mul hP)) (hInt ((hDχ.mul hW).mul hP))] at h
  have h₁ : (∫ y : UnitSphere, χ y * W y * scaledAngularWord J [(i,j)] P y ∂sphereProb) =
      J⁻¹ * ∫ y : UnitSphere, χ y * W y * D P y ∂sphereProb := by
    rw [← MeasureTheory.integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only [scaledAngularWord, D]; ring)
  have h₂ : (∫ y : UnitSphere, χ y * scaledAngularWord J [(i,j)] W y * P y ∂sphereProb) =
      J⁻¹ * ∫ y : UnitSphere, χ y * D W y * P y ∂sphereProb := by
    rw [← MeasureTheory.integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only [scaledAngularWord, D]; ring)
  have h₃ : (∫ y : UnitSphere, scaledAngularWord J [(i,j)] χ y * W y * P y ∂sphereProb) =
      J⁻¹ * ∫ y : UnitSphere, D χ y * W y * P y ∂sphereProb := by
    rw [← MeasureTheory.integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by
      dsimp only [scaledAngularWord, D]; ring)
  rw [h₁, h₂, h₃, ← mul_add, h]
  ring

/-- For an outward unit normal, shrinking at least as fast as the
characteristic speed makes the full moving-boundary energy flux nonpositive. -/
theorem outgoing_slow_boundary_flux_nonpos
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {A v W : ℝ} {n P : V} (hA : 0 < A) (hn : ‖n‖ ≤ 1)
    (hv : 1 / (2 * √A) ≤ v) :
    -v * (A * W ^ 2 + ‖P‖ ^ 2) - W * ⟪n, P⟫_ℝ ≤ 0 := by
  have hs := Real.sqrt_pos.2 hA
  have hsq := Real.sq_sqrt hA.le
  have hbound : |⟪n, P⟫_ℝ| ≤ ‖P‖ := by
    exact (abs_real_inner_le_norm n P).trans
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hn (norm_nonneg P))
  have habs := mul_le_mul_of_nonneg_left hbound (abs_nonneg W)
  rw [← abs_mul] at habs
  have hh : |W * ⟪n, P⟫_ℝ| ≤ (A * W ^ 2 + ‖P‖ ^ 2) / (2 * √A) := by
    apply habs.trans
    apply (le_div_iff₀ (mul_pos (by norm_num) hs)).2
    have hy := sq_nonneg (√A * |W| - ‖P‖)
    rw [sub_sq, mul_pow, hsq, sq_abs] at hy
    linarith only [hy]
  have hf := mul_le_mul_of_nonneg_right hv (show 0 ≤ A * W ^ 2 + ‖P‖ ^ 2 by positivity)
  have hh' := (neg_le_abs (W * ⟪n, P⟫_ℝ)).trans hh
  rw [div_eq_mul_inv, mul_comm _ (_⁻¹), ← one_div] at hh'
  linarith only [hf, hh']

/-- The speed of the shrinking disks in (4.22) supplies the characteristic speed bound for the slow
comparison energy. -/
theorem outgoing_slow_reach_boundary_flux_nonpos
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ε C s A W : ℝ} {n P : V}
    (hε : 0 ≤ ε) (hC : 2 ≤ C) (hs : 0 < s) (hA : s / 2 ≤ A)
    (hn : ‖n‖ ≤ 1) :
    -outgoingReachSpeed C ε s * (A * W ^ 2 + ‖P‖ ^ 2) - W * ⟪n, P⟫_ℝ ≤ 0 := by
  have hAp := (half_pos hs).trans_le hA
  have hroot : √s ≤ 2 * √A := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt hs.le, Real.sq_sqrt hAp.le]
    linarith only [hA, hAp]
  have hspeed : 1 / (2 * √A) ≤ outgoingReachSpeed C ε s := by
    calc
      _ ≤ 1 / √s := div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.2 hs) hroot
      _ = 2 * (1 / (2 * √s)) := by ring
      _ ≤ C * (1 / (2 * √s) + ε / s) :=
        mul_le_mul hC (le_add_of_nonneg_right (div_nonneg hε hs.le))
          (by positivity) (by linarith only [hC])
      _ = _ := rfl
  exact outgoing_slow_boundary_flux_nonpos hAp hn hspeed

/-- In the derivative of the normalized energy, division by time turns the
large constant term in the time coefficient into a difference. -/
theorem outgoing_slow_normalized_coefficient {ε c₀ t v : ℝ} {R : ℝ → ℝ}
    (ht : t ≠ 0) (hRn : R t ≠ 0) (hR : HasDerivAt R v t) :
    deriv (fun s ↦ outgoingSlowA ε c₀ s (R s) / s) t =
      (-(v / R t ^ 2) - (outgoingSlowA ε c₀ t (R t) - t) / t) / t := by
  have hA : HasDerivAt (fun s ↦ outgoingSlowA ε c₀ s (R s)) (1 - v / R t ^ 2) t := by
    convert (((hR.inv hRn).sub_const 1).add (hasDerivAt_id' t)).sub_const
      (ε ^ 2 * c₀) using 1
    · simp only [outgoingSlowA, one_div, Pi.add_apply, Pi.inv_apply]
    · ring
  have hq : HasDerivAt (fun s ↦ outgoingSlowA ε c₀ s (R s) / s)
      (((1 - v / R t ^ 2) * t - outgoingSlowA ε c₀ t (R t) * 1) / t ^ 2) t := by
    exact hA.fun_div (hasDerivAt_id' t) ht
  rw [hq.deriv]
  field_simp [ht, hRn]
  ring

/-- A positive extra power of the small parameter absorbs the outgoing
logarithm uniformly on the comparison interval. -/
theorem eventually_outgoing_slow_log_small {ν C η R₀ : ℝ}
    (hν : 0 < ν) (hC : 0 ≤ C) (hη : 0 < η) (hR : 0 < R₀) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ s ∈ Icc (ε ^ 2 * R₀) (3 / 2 : ℝ),
      C * ε ^ (2 + ν) * (1 + Real.log (s / (ε ^ 2 * R₀))) ≤ η * ε ^ 2 := by
  let d := 1 + Real.log (3 / 2 : ℝ) - Real.log R₀
  have hp : Tendsto (fun ε : ℝ ↦ ε ^ ν) (𝓝[>] 0) (𝓝 0) := by
    have hh : Tendsto (fun ε : ℝ ↦ ε ^ ν) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ ν)) :=
      (Real.continuousAt_rpow_const 0 ν (Or.inr hν.le)).continuousWithinAt (s := Ioi 0)
    rwa [Real.zero_rpow hν.ne'] at hh
  have hlim : Tendsto (fun ε : ℝ ↦ C * (d * ε ^ ν - 2 * (Real.log ε * ε ^ ν)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero, sub_zero] using
      ((hp.const_mul d).sub ((tendsto_log_mul_rpow_nhdsGT_zero hν).const_mul 2)).const_mul C
  filter_upwards [eventually_mem_nhdsWithin, (tendsto_order.1 hlim).2 η hη] with ε hε hlimε
  intro s hs
  have hεp : 0 < ε := hε
  have ha : 0 < ε ^ 2 * R₀ := mul_pos (sq_pos_of_pos hεp) hR
  have hlog := Real.log_le_log (div_pos (ha.trans_le hs.1) ha)
    (div_le_div_of_nonneg_right hs.2 ha.le)
  have hlogeq : 1 + Real.log ((3 / 2 : ℝ) / (ε ^ 2 * R₀)) = d - 2 * Real.log ε := by
    rw [Real.log_div (by norm_num) ha.ne', Real.log_mul (pow_ne_zero _ hεp.ne') hR.ne',
      Real.log_pow]
    dsimp only [d]
    push_cast
    ring
  have hmajor : C * ε ^ ν * (1 + Real.log (s / (ε ^ 2 * R₀))) ≤ η := by
    apply le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hlog)
      (mul_nonneg hC (Real.rpow_nonneg hεp.le _)))
    rw [hlogeq]
    linarith only [hlimε]
  rw [Real.rpow_add hεp, Real.rpow_two]
  nlinarith only [mul_le_mul_of_nonneg_right hmajor (sq_nonneg ε)]

/-- At small parameter, the logarithmic comparison error preserves the
reference derivative margin uniformly throughout the outgoing interval. -/
theorem eventually_outgoing_slow_derivative_lower {ν K Γ R₀ : ℝ}
    (hν : 0 < ν) (hK : 0 ≤ K) (hΓ : 0 < Γ) (hR : 0 < R₀) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ s ∈ Icc (ε ^ 2 * R₀) (3 / 2 : ℝ),
      ∀ Rₛ Rrefₛ : ℝ, ε ^ 2 * Γ / (2 * s) ≤ Rrefₛ →
        |Rₛ - Rrefₛ| ≤ K * ε ^ (2 + ν) * (1 + Real.log (s / (ε ^ 2 * R₀))) / s →
        ε ^ 2 * Γ / (4 * s) ≤ Rₛ := by
  filter_upwards [eventually_mem_nhdsWithin,
    eventually_outgoing_slow_log_small hν hK (show 0 < Γ / 4 by positivity) hR]
    with ε hε hsmall
  intro s hs Rₛ Rrefₛ href herr
  have hεp : 0 < ε := hε
  have hs₀ := (mul_pos (sq_pos_of_pos hεp) hR).trans_le hs.1
  apply outgoing_slow_derivative_lower hs₀ href herr
  simpa only [div_mul_eq_mul_div, mul_comm Γ (ε ^ 2)] using hsmall s hs

section FixedHeight

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Inverting the simple exterior section converts the radial derivative
of the fourth-order potential correction to a second-order velocity term. -/
theorem outgoing_slow_simple_section_velocity {ε c₀ : ℝ} (hε : ε ≠ 0)
    {F : ℝ × V → ℝ} {G : ℝ → ℝ} (hF : Differentiable ℝ F)
    (hG : Differentiable ℝ G) (κ : ℝ) (y : V) :
    2 * deriv (fun k ↦ G k + ε ^ 4 * F ((1 + ε ^ 2 * c₀ - k) / ε ^ 2, y)) κ =
      2 * deriv G κ -
        ε ^ 2 * (2 * fderiv ℝ F ((1 + ε ^ 2 * c₀ - κ) / ε ^ 2, y) (1, 0)) := by
  let B (p : ℝ × V) := 1 + ε ^ 2 * c₀ - ε ^ 2 * p.1
  let ρ (q : ℝ × V) := (1 + ε ^ 2 * c₀ - q.1) / ε ^ 2
  let p := (ρ (κ, y), y)
  have hn : ε ^ 2 ≠ 0 := pow_ne_zero _ hε
  have hb (q : ℝ × V) : B (ρ q, q.2) = q.1 := by
    dsimp only [B, ρ]
    field_simp
    ring
  have hBκ : B p = κ := hb (κ, y)
  have hBder : HasFDerivAt B (-(ε ^ 2 • ContinuousLinearMap.fst ℝ ℝ V)) p := by
    simpa only [B, Pi.smul_apply, smul_eq_mul] using
      ((hasFDerivAt_fst (p := p)).const_smul (ε ^ 2)).const_sub (1 + ε ^ 2 * c₀)
  have hd : fderiv ℝ B p (1, 0) = -(ε ^ 2) * 1 := by
    simp only [hBder.fderiv, neg_apply, smul_apply, ContinuousLinearMap.coe_fst',
      smul_eq_mul, mul_one]
  have hr : Differentiable ℝ ρ := by
    unfold ρ
    fun_prop
  have hρp : ρ (B p, p.2) = p.1 := by
    rw [hBκ]
  have hinv : (fun q ↦ B (ρ q, q.2)) =ᶠ[𝓝 (B p, p.2)] Prod.fst :=
    Filter.Eventually.of_forall hb
  have h := layer_movingSection_velocity (B := B) (ρ := ρ) (p := p) (G := G) (F := F)
    hε one_ne_zero hBder.differentiableAt hd (hF p) (hG _) (hr _) hρp hinv
  simpa only [hBκ, p, ρ, div_one] using h

/-- The height derivative at fixed spatial labels keeps a quantitative
negative margin if the layer correction uses at most half the available
margin. Here the slow time along the simple section is (1+arepsilon^2 c_0-kappa). -/
theorem outgoing_slow_fixed_height_sign {ε Γ c₀ κ Rₛ eₛ : ℝ}
    (hε : ε ≠ 0) (hΓ : 0 < Γ) (y : V) {F : ℝ × V → ℝ} {G R : ℝ → ℝ}
    (hF : Differentiable ℝ F) (hG : Differentiable ℝ G)
    (hs₀ : 0 < 1 + ε ^ 2 * c₀ - κ) (hs₁ : 1 + ε ^ 2 * c₀ - κ ≤ 3 / 2)
    (hR : HasDerivAt R Rₛ (1 + ε ^ 2 * c₀ - κ))
    (hbase : (fun k ↦ R (1 + ε ^ 2 * c₀ - k)) =ᶠ[𝓝 κ] fun k ↦ 2 * deriv G k)
    (hm : ε ^ 2 * Γ / (4 * (1 + ε ^ 2 * c₀ - κ)) ≤ Rₛ)
    (hc : HasDerivAt
      (fun k ↦ ε ^ 2 * (2 * fderiv ℝ F ((1 + ε ^ 2 * c₀ - k) / ε ^ 2, y) (1, 0)))
      eₛ κ)
    (he : |eₛ| ≤ ε ^ 2 * Γ / 12) :
    deriv (fun k ↦ 2 * deriv
      (fun z ↦ G z + ε ^ 4 * F ((1 + ε ^ 2 * c₀ - z) / ε ^ 2, y)) k) κ ≤
        -(ε ^ 2 * Γ / 12) := by
  have hs : HasDerivAt (fun k : ℝ ↦ 1 + ε ^ 2 * c₀ - k) (-1) κ :=
    (hasDerivAt_id' κ).const_sub (1 + ε ^ 2 * c₀)
  have hK := (hR.comp κ hs).congr_of_eventuallyEq hbase.symm
  have hcorrected := (hK.sub hc).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun k ↦ outgoing_slow_simple_section_velocity hε hF hG k y)
  rw [hcorrected.deriv]
  have h₁ : ε ^ 2 * Γ / 6 ≤ Rₛ := by
    apply le_trans _ hm
    exact div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg ε) hΓ.le)
      (by positivity) (by linarith only [hs₁])
  have h₂ := (abs_le.mp he).1
  linarith only [h₁, h₂]

end FixedHeight

end NLW
