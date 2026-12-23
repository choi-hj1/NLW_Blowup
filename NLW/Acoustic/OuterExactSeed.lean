module

public import NLW.Acoustic.OuterExactWhole
import NLW.Acoustic.OuterExactLocal
import all NLW.Acoustic.OuterExactTime
import all NLW.Acoustic.OuterExactReadout
import all NLW.Acoustic.OuterExactGlue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Agreement with the interior phase, and the time coefficient of the one phase

Section 6.3, uniqueness near the initial surface. The solution through the transition starts at the
tilted graph `r = a₁` from the traces of the interior phase, which is exact on the graphs `r ≤ a₂`
with `a₁ < a₂`. The resulting phase continues the interior phase and is exact on the graphs `t₀ ≤ s
< 3 / 2`, where `t₀` is the start of the interior phase. Its time coefficient `𝒜(R)` is bounded
below by the margins of the two time matrices, for `s > ε² a₁`. This is the structure
`SeedTiltedTime`; it is proved for an exact phase which is read by the two solutions.

The results summarized here hold under the hypotheses of
`OuterExactPhaseOn.exists_seed_continuation` and `OuterExactPhaseOn.seedTiltedTime`.
-/

public section

open Filter Set
open scoped ContDiff Matrix Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Cover" => (ℝ × ℝ) × ℝ × Space
local notation "Chart" => ℝ × ℝ × Space

variable {ε α L J : ℝ} {Ω : Angles} {height ref₁ ref₂ : Phys → ℝ} {a₁ a₂ R₀ R₁ R₂ c₁ c₂ t₀ : ℝ}
  {k₁ k₂ n : ℕ} {G₁ G₂ : List Letter → ℝ → C(X, Vec)} {V₁ V₂ : ℝ → C(X, Vec)}

/-- Section 6.3, agreement with the interior phase near the start of the transition. The interior
phase `U₀` is exact on the graphs with parameter in `[t₀, ε² a₂]`, `t₀ ≤ ε² a₁` and `a₁ < a₂`, and
its array relative to the transition comparison is the initial state of the transition solution. The
solution stays inside the tube of the comparison. Then an exact phase `U` on the graphs `ε² a₁ < s <
3 / 2` which is read by the two solutions can be replaced by one which is also equal to `U₀` on the
graphs up to `ε² a₁`, and which is exact on all graphs `t₀ ≤ s < 3 / 2`. -/
theorem OuterExactPhaseOn.exists_seed_continuation {U U₀ : Phys → ℝ}
    (hU : OuterExactPhaseOn ε α L Ω height n (Ioo (ε ^ 2 * a₁) (3 / 2)) U)
    (hread₁ : OuterExactProfile .transition ε (outerExactTransitionHeight ε height) ref₁ a₁ R₂ G₁ U)
    (hread₂ : OuterExactProfile .outgoing ε height ref₂ (ε ^ 2 * R₀) (3 / 2) G₂ U)
    (h₁ : OuterExactSolution .transition ε α L 0 J Ω (outerExactTransitionHeight ε height) ref₁
      a₁ R₁ c₁ k₁ G₁ V₁)
    (h₂ : OuterExactSolution .outgoing ε α L 0 J Ω height ref₂ (ε ^ 2 * R₀) (3 / 2) c₂ k₂ G₂ V₂)
    (hU₀ : OuterExactPhaseOn ε α L Ω height n (Icc t₀ (ε ^ 2 * a₂)) U₀)
    (ht₀ : t₀ ≤ ε ^ 2 * a₁) (ha : a₁ < a₂) (haR : a₁ < R₀) (hR₀₂ : R₀ < R₂) (hR₂ : R₂ ≤ R₁)
    (hRD : ε ^ 2 * R₂ < 3 / 2) (hn : 2 ≤ n) (hε : 0 < ε) (hJ : J ≠ 0)
    (hR : nullSphereRadius (α * L) = ε * J) (hk₁ : 1 ≤ k₁) (hk₂ : 1 ≤ k₂) (hc₁ : 0 < c₁)
    (hc₂ : 0 < c₂)
    (hh : ContDiff ℝ ∞ height) (hhp : AcousticPhysicalPeriodic height)
    (hrate : ∀ x, fderiv ℝ height x (1, (0, 0), 0) < 0) (href₁ : ContDiff ℝ ∞ ref₁)
    (hrefp₁ : AcousticPhysicalPeriodic ref₁) (href₂ : ContDiff ℝ ∞ ref₂) {c r : ℝ} (hc : 0 < c)
    (htube : OuterExactPhaseTube .transition ε α L J Ω (outerExactTransitionHeight ε height) ref₁
      a₁ R₁ c r) (hsmall : ∀ t ∈ Icc a₁ R₁, ‖G₁ [] t‖ < r)
    (hinit : ∀ (θ : Angles) (y : UnitSphere),
      outerExactState .transition ε J Ω (outerExactTransitionHeight ε height) U₀ ref₁
        (a₁, θ, (y : Space)) = G₁ [] a₁ (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)) :
    ∃ U' : Phys → ℝ, OuterExactPhaseOn ε α L Ω height n (Ico t₀ (3 / 2)) U' ∧
      (∀ x : Phys, x.1 ≤ ε ^ 2 * a₁ → U' (height x, x.2) = U₀ (height x, x.2)) ∧
      OuterExactProfile .transition ε (outerExactTransitionHeight ε height) ref₁ a₁ R₂ G₁ U' ∧
      OuterExactProfile .outgoing ε height ref₂ (ε ^ 2 * R₀) (3 / 2) G₂ U' := by
  have hε₂ : 0 < ε ^ 2 := pow_pos hε 2
  have hh' := contDiff_outerExactTransitionHeight ε hh
  have hrate' := outerExact_transitionHeight_rate hε hh hrate
  -- The common graphs `a₁ ≤ r ≤ m`, with `m < R₀`.
  let m := min a₂ ((a₁ + R₀) / 2)
  have hm₁ : a₁ < m := lt_min ha (by linarith only [haR])
  have hm₂ : m ≤ a₂ := min_le_left _ _
  have hm₃ : m < R₀ := (min_le_right _ _).trans_lt (by linarith only [haR])
  have hhr (r : ℝ) (θ : Angles) (y : UnitSphere) :
      outerExactTransitionHeight ε height (r, θ, (y : Space)) =
        height (ε ^ 2 * r, θ, (y : Space)) := rfl
  have hin {r : ℝ} (hr : r ∈ Icc a₁ m) : ε ^ 2 * r ∈ Icc t₀ (ε ^ 2 * a₂) :=
    ⟨ht₀.trans (mul_le_mul_of_nonneg_left hr.1 hε₂.le),
      mul_le_mul_of_nonneg_left (hr.2.trans hm₂) hε₂.le⟩
  have hsub : Icc a₁ m ⊆ Icc a₁ R₁ := Icc_subset_Icc_right (hm₃.le.trans (hR₀₂.le.trans hR₂))
  have hstate := (h₁.mono le_rfl (hm₃.le.trans (hR₀₂.le.trans hR₂))).eq_state_of_phase (U := U₀)
    hε.ne' hJ hR hm₁.le hk₁ hh' (periodic_outerExactTransitionHeight hhp) href₁ hrefp₁
    (fun x ↦ (hrate' x).ne) hc (fun r hr ↦ htube r (hsub hr)) (fun r hr ↦ hsmall r (hsub hr))
    hU₀.periodic
    (fun r hr θ y ↦ by
      rw [hhr]
      exact (hU₀.smooth _ (hin hr) θ y).of_le (by exact_mod_cast hn))
    (fun r hr θ y ↦ by
      rw [hhr]
      exact hU₀.equation _ (hin hr) θ y) hinit
  have hprof₀ := outerExactProfile_of_state_eq hε.ne' hstate
  have hagree {t : ℝ} (ht : t ∈ Icc (ε ^ 2 * a₁) (ε ^ 2 * m)) (θ : Angles) (y : UnitSphere) :
      U₀ (height (t, θ, (y : Space)), θ, (y : Space)) =
        U (height (t, θ, (y : Space)), θ, (y : Space)) := by
    have hrt : ε ^ 2 * (t / ε ^ 2) = t := by field_simp
    have hr : t / ε ^ 2 ∈ Icc a₁ m := ⟨(le_div_iff₀' hε₂).mpr ht.1, (div_le_iff₀' hε₂).mpr ht.2⟩
    have h := (hprof₀ _ hr θ y).trans
      (hread₁ _ ⟨hr.1, hr.2.trans (hm₃.le.trans hR₀₂.le)⟩ θ y).symm
    rw [hhr, hrt] at h
    exact h
  -- Joining on two inner graphs.
  let e := ε ^ 2 * m - ε ^ 2 * a₁
  have he : 0 < e := sub_pos.mpr (mul_lt_mul_of_pos_left hm₁ hε₂)
  let s := ε ^ 2 * a₁ + e / 3
  let s' := ε ^ 2 * a₁ + 2 * e / 3
  have hsa : ε ^ 2 * a₁ < s := by simp only [s]; linarith only [he]
  have hss : s < s' := by simp only [s, s']; linarith only [he]
  have hsm : s' < ε ^ 2 * m := by simp only [s', e] at he ⊢; linarith only [he]
  have hmR : ε ^ 2 * m < ε ^ 2 * R₀ := mul_lt_mul_of_pos_left hm₃ hε₂
  have hma : ε ^ 2 * m ≤ ε ^ 2 * a₂ := mul_le_mul_of_nonneg_left hm₂ hε₂.le
  let U' := outerExactGlue height s s' U₀ U
  have hglue (t : ℝ) (θ : Angles) (y : UnitSphere) := outerExactGlue_height (U := U₀) (U' := U) hh
    hrate hss (t, θ, (y : Space)) fun ht ↦ hagree ⟨hsa.le.trans ht.1, ht.2.trans hsm.le⟩ θ y
  have hright (t : ℝ) (ht : ε ^ 2 * a₁ ≤ t) (θ : Angles) (y : UnitSphere) :
      U' (height (t, θ, (y : Space)), θ, (y : Space)) =
        U (height (t, θ, (y : Space)), θ, (y : Space)) := by
    rcases le_or_gt s t with h | h
    · exact (hglue t θ y).2 h
    · exact ((hglue t θ y).1 (h.le.trans hss.le)).trans
        (hagree ⟨ht, h.le.trans (hss.le.trans hsm.le)⟩ θ y)
  have hsmooth (t : ℝ) (ht : t ∈ Ico t₀ (3 / 2)) (θ : Angles) (y : UnitSphere) :
      ContDiffAt ℝ n U' (height (t, θ, (y : Space)), θ, (y : Space)) :=
    contDiffAt_outerExactGlue hh hrate hss (t, θ, (y : Space))
      (fun h ↦ hU₀.smooth t ⟨ht.1, (show t ≤ s' from h).trans (hsm.le.trans hma)⟩ θ y)
      (fun h ↦ hU.smooth t ⟨hsa.trans_le h, ht.2⟩ θ y)
  have hleft (x : Phys) (hx : x.1 < s) : U' =ᶠ[𝓝 ((height x, x.2) : Phys)] U₀ := by
    have hev : ∀ᶠ q in 𝓝 ((height x, x.2) : Phys), dampingTime height q < s :=
      (contDiffAt_dampingTime hh hrate x).1.continuousAt.eventually_lt_const
        (by rw [dampingTime_height hh hrate x]; exact hx)
    filter_upwards [hev] with q hq
    simp only [U', outerExactGlue, outerExactGlueCutoff]
    rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr hq.le) (sub_pos.mpr hss).le)]
    ring
  have hread₁' : OuterExactProfile .transition ε (outerExactTransitionHeight ε height) ref₁
      a₁ R₂ G₁ U' := fun r hr θ y ↦ by
    rw [← hread₁ r hr θ y]
    exact hright (ε ^ 2 * r) (mul_le_mul_of_nonneg_left hr.1 hε₂.le) θ y
  have hread₂' : OuterExactProfile .outgoing ε height ref₂ (ε ^ 2 * R₀) (3 / 2) G₂ U' :=
    fun t ht θ y ↦ (hright t (hmR.le.trans' (mul_le_mul_of_nonneg_left hm₁.le hε₂.le) |>.trans ht.1)
      θ y).trans (hread₂ t ht θ y)
  -- Where the joined phase is not equal to one of the two near the point, it is near the
  -- sphere of directions; there the equation is read from the phase on the graphs.
  refine ⟨U', ⟨periodic_outerExactGlue hh hrate hhp hU₀.periodic hU.periodic, hsmooth,
    fun t ht θ y ↦ ?_⟩, fun x hx ↦ (hleft x (hx.trans_lt hsa)).self_of_nhds, hread₁', hread₂'⟩
  have horb : ContinuousAt (dampingOrbit ε Ω θ) (0, height (t, θ, (y : Space)), (y : Space)) :=
    (contDiff_dampingOrbit ε Ω θ (n := 0)).continuous.continuousAt
  have horb₀ : dampingOrbit ε Ω θ (0, height (t, θ, (y : Space)), (y : Space)) =
      (height (t, θ, (y : Space)), θ, (y : Space)) := by simp [dampingOrbit]
  rcases lt_or_ge t s with h | h
  · have hev := hleft (t, θ, (y : Space)) h
    have h' : (fun q ↦ U' (dampingOrbit ε Ω θ q)) =ᶠ[𝓝 (0, height (t, θ, (y : Space)), (y : Space))]
        fun q ↦ U₀ (dampingOrbit ε Ω θ q) := by
      have ht := horb.tendsto
      rw [horb₀] at ht
      exact ht.eventually hev
    rw [outerExact_scaledAcousticGraphRhs_congr h']
    exact hU₀.equation t ⟨ht.1, (h.le.trans hss.le).trans (hsm.le.trans hma)⟩ θ y
  · have hta : ε ^ 2 * a₁ < t := hsa.trans_le h
    have hta₀ {u : ℝ} (hu : ε ^ 2 * a₁ < u) (hu' : u < 3 / 2) : u ∈ Ico t₀ (3 / 2) :=
      ⟨ht₀.trans hu.le, hu'⟩
    rcases lt_or_ge t (ε ^ 2 * R₂) with hlt | hge
    · have hrt : ε ^ 2 * (t / ε ^ 2) = t := by field_simp
      have hx := (h₁.mono le_rfl hR₂).scaledAcousticGraphRhs_eq_zero hε.ne' hJ hR hk₁ hc₁ hh' href₁
        (fun x ↦ (hrate' x).ne) hread₁' (fun r hr θ y ↦ by
          rw [hhr]
          refine (hsmooth _ (hta₀ (mul_lt_mul_of_pos_left hr.1 hε₂) ?_) θ y).of_le
            (by exact_mod_cast hn)
          exact (mul_lt_mul_of_pos_left hr.2 hε₂).trans hRD)
        (t := t / ε ^ 2) ⟨(lt_div_iff₀' hε₂).mpr hta, (div_lt_iff₀' hε₂).mpr hlt⟩ θ y
      rw [hhr, hrt] at hx
      exact hx
    · have haR' : ε ^ 2 * a₁ < ε ^ 2 * R₀ := mul_lt_mul_of_pos_left haR hε₂
      exact h₂.scaledAcousticGraphRhs_eq_zero hε.ne' hJ hR hk₂ hc₂ hh href₂ (fun x ↦ (hrate x).ne)
        hread₂' (fun u hu θ y ↦ (hsmooth u (hta₀ (haR'.trans hu.1) hu.2) θ y).of_le
          (by exact_mod_cast hn))
        ⟨(mul_lt_mul_of_pos_left hR₀₂ hε₂).trans_le hge, ht.2⟩ θ y

/-- Section 6.3: the data `SeedTiltedTime` of the one exact phase. The transition solution has time
matrix at least `c₁` and the outgoing solution has time matrix at least `c₂`; both read the phase.
On all graphs from `s₁ > ε² a₁` on, as long as the height is above `-1 / 4`, the time coefficient
`𝒜(R)` of the phase is at least `μ`, for every `μ ≤ min (ε² c₁) c₂`. The bound comes from the time
matrices directly, so that no separate bound of `𝒜(R)` and no comparison of `α` with `μ` is used.
The parameter `s₁` may be negative. -/
theorem OuterExactPhaseOn.seedTiltedTime {U : Phys → ℝ} {I : Set ℝ} {s₁ μ : ℝ}
    (hU : OuterExactPhaseOn ε α L Ω height n I U) (hI : Ico s₁ (3 / 2) ⊆ I)
    (hread₁ : OuterExactProfile .transition ε (outerExactTransitionHeight ε height) ref₁ a₁ R₂ G₁ U)
    (hread₂ : OuterExactProfile .outgoing ε height ref₂ (ε ^ 2 * R₀) (3 / 2) G₂ U)
    (h₁ : OuterExactSolution .transition ε α L 0 J Ω (outerExactTransitionHeight ε height) ref₁
      a₁ R₁ c₁ k₁ G₁ V₁)
    (h₂ : OuterExactSolution .outgoing ε α L 0 J Ω height ref₂ (ε ^ 2 * R₀) (3 / 2) c₂ k₂ G₂ V₂)
    (hn : 1 ≤ n) (hε : 0 < ε) (hJ : 0 < J) (hR : nullSphereRadius (α * L) = ε * J) (hk₁ : 1 ≤ k₁)
    (hk₂ : 1 ≤ k₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hh : ContDiff ℝ ∞ height)
    (hhp : AcousticPhysicalPeriodic height) (hrate : ∀ x, fderiv ℝ height x (1, (0, 0), 0) < 0)
    (hstop : ∀ (θ : Angles) (y : UnitSphere), height (3 / 2, θ, (y : Space)) < -(1 / 4 : ℝ))
    (href₁ : ContDiff ℝ ∞ ref₁) (href₂ : ContDiff ℝ ∞ ref₂) (hR₀₂ : R₀ < R₂) (hR₂ : R₂ ≤ R₁)
    (hs₁ : ε ^ 2 * a₁ < s₁) (hμ₁ : μ ≤ ε ^ 2 * c₁) (hμ₂ : μ ≤ c₂) :
    SeedTiltedTime ε α L J s₁ μ Ω height (fun z : Cover ↦ U (z.2.1, z.1, z.2.2)) := by
  refine seedTiltedTime_of_outerExactSolutions hε hJ hR hh hhp (fun t _ θ y ↦ hrate _) hstop
    (h₁.mono le_rfl hR₂) h₂ hk₁ hk₂ hc₁ hc₂ href₁ href₂ hread₁ hread₂ hs₁ hR₀₂ hμ₁ hμ₂
    fun t ht θ y hκ ↦ ?_
  have ht' : t < 3 / 2 := by
    refine lt_of_le_of_ne ht.2 fun h ↦ ?_
    rw [h] at hκ
    exact lt_asymm hκ (hstop θ y)
  have hd : DifferentiableAt ℝ U (height (t, θ, (y : Space)), θ, (y : Space)) :=
    (hU.smooth t (hI ⟨ht.1, ht'⟩) θ y).differentiableAt (by exact_mod_cast (by omega : n ≠ 0))
  exact DifferentiableAt.comp (g := U) (f := fun z : Cover ↦ ((z.2.1, z.1, z.2.2) : Phys))
    (θ, height (t, θ, (y : Space)), (y : Space)) hd
    (differentiableAt_snd.fst.prodMk (differentiableAt_fst.prodMk differentiableAt_snd.snd))

end NLW
