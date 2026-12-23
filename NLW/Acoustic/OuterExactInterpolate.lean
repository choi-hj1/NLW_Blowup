module

public import NLW.Acoustic.OuterDampingAmbient
public import NLW.Acoustic.FinitePhysicalFrames
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.OuterExactField
import all NLW.Acoustic.OuterExactWeight
import all NLW.Acoustic.FinitePhysicalMixedTame
import NLW.Acoustic.OuterExactWeight
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Interpolation of words between smallness and polynomial bounds

Section 6.3, the comparison on overlaps. A function on the slab which is at most a high power of `ε`
on a disk, and whose words of one order more than needed are at most `ε ^ (-q)` there, has all words
through the needed order at most a given power of `ε` on a slightly smaller disk. The evolution
parameter runs over a closed interval, and at its ends the one-sided intervals are used.

The results summarized here hold under the hypotheses of `exists_outerExact_interpolation`.
-/

public section

open Function Set
open scoped ContDiff InnerProductSpace

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "X" => OuterTorus × UnitSphere
local notation "MixedLetter" => AcousticMixedLetter
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "flow" => finiteAcousticTangentialFlow

/-- The derivative at the left end is controlled by the size of the function and of its second
derivative. -/
private theorem abs_deriv_le_of_small {g g₁ g₂ : ℝ → ℝ} {ℓ m B : ℝ} (hℓ : 0 < ℓ)
    (h₁ : ∀ r ∈ Icc 0 ℓ, HasDerivAt g (g₁ r) r) (h₂ : ∀ r ∈ Icc 0 ℓ, HasDerivAt g₁ (g₂ r) r)
    (hm : ∀ r ∈ Icc 0 ℓ, |g r| ≤ m) (hB : ∀ r ∈ Icc 0 ℓ, |g₂ r| ≤ B) : |g₁ 0| ≤ 2 * m / ℓ + B * ℓ := by
  obtain ⟨ξ, hξ, he⟩ := exists_hasDerivAt_eq_slope g g₁ hℓ
    (fun r hr ↦ (h₁ r hr).continuousAt.continuousWithinAt) fun r hr ↦ h₁ r (Ioo_subset_Icc_self hr)
  have hξ' : |g₁ ξ| ≤ 2 * m / ℓ := by
    rw [he, sub_zero, abs_div, abs_of_pos hℓ]
    refine div_le_div_of_nonneg_right ?_ hℓ.le
    calc |g ℓ - g 0| ≤ |g ℓ| + |g 0| := abs_sub _ _
      _ ≤ m + m := add_le_add (hm ℓ ⟨hℓ.le, le_rfl⟩) (hm 0 ⟨le_rfl, hℓ.le⟩)
      _ = 2 * m := by ring
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := ℓ) (C := B)
    (fun r hr ↦ (h₂ r hr).hasDerivWithinAt) (fun r hr ↦ hB r (Ico_subset_Icc_self hr)) ξ
      (Ioo_subset_Icc_self hξ)
  have hB₀ : 0 ≤ B := (abs_nonneg _).trans (hB 0 ⟨le_rfl, hℓ.le⟩)
  rw [Real.norm_eq_abs, sub_zero] at h
  have h' : |g₁ 0| ≤ |g₁ ξ| + |g₁ ξ - g₁ 0| := by
    have := abs_sub (g₁ ξ) (g₁ ξ - g₁ 0)
    rwa [sub_sub_cancel] at this
  exact h'.trans (add_le_add hξ' (h.trans (mul_le_mul_of_nonneg_left hξ.2.le hB₀)))

/-- The displacement of a point of the sphere by a flow. -/
theorem outerExact_flow_displacement {J : ℝ} (hJ : 0 < J) (j : Letter) {r : ℝ} (hr : 0 ≤ r) (x : X) :
    ‖((flow J j r x).2 : Space) - x.2‖ ≤ J⁻¹ * r := by
  let v : Space := ((flow J j r x).2 : Space) - x.2
  have h₀ : (flow J j 0 x).2 = x.2 := by rw [finiteAcousticTangentialFlow_zero]; rfl
  have h := norm_image_sub_le_of_norm_deriv_le_segment' (a := 0) (b := r) (C := J⁻¹ * ‖v‖)
    (fun s _ ↦ (hasDerivAt_inner_outerExactStep J j v s x).hasDerivWithinAt) (fun s _ ↦ by
      have hn : ‖((flow J j s x).2 : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp (flow J j s x).2.property
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [hn, one_mul]
      exact norm_outerExactStep_le hJ.le j v) r ⟨hr, le_rfl⟩
  rw [h₀, ← inner_sub_left, Real.norm_eq_abs, sub_zero] at h
  change |⟪v, v⟫_ℝ| ≤ _ at h
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at h
  rcases eq_or_lt_of_le (norm_nonneg v) with h' | h'
  · change ‖v‖ ≤ _
    rw [← h']
    positivity
  · exact le_of_mul_le_mul_right (by linarith only [h] : ‖v‖ * ‖v‖ ≤ J⁻¹ * r * ‖v‖) h'

private theorem exists_lift (x : X) :
    ∃ θ : Angles, ((((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), x.2) : X) = x := by
  obtain ⟨⟨x₁, x₂⟩, z⟩ := x
  obtain ⟨r₁, rfl⟩ := QuotientAddGroup.mk_surjective x₁
  obtain ⟨r₂, rfl⟩ := QuotientAddGroup.mk_surjective x₂
  exact ⟨(r₁, r₂), rfl⟩

/-- One step of the interpolation: one more letter. -/
private theorem word_step {J Q a b ℓ m B r s : ℝ} {n : ℕ} {F : Phys → ℝ} {p : UnitSphere} (hJ : 0 < J)
    (hQ : 0 ≤ Q) (hF : ContDiff ℝ n F) (hFp : DampingPeriodic F) (hℓ : 0 < ℓ) (hℓb : 2 * ℓ ≤ b - a)
    (hs : Q * (J⁻¹ * ℓ) ≤ s) {w : List MixedLetter} (hw : w.length + 2 ≤ n) (j : MixedLetter)
    (hm : ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere), Q * ‖(y : Space) - p‖ < r →
      |dampingAmbientWord J F w (t, (θ, (y : Space)))| ≤ m)
    (hB : ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere), Q * ‖(y : Space) - p‖ < r →
      |dampingAmbientWord J F (j :: j :: w) (t, (θ, (y : Space)))| ≤ B)
    {t : ℝ} (ht : t ∈ Icc a b) (θ : Angles) {y : UnitSphere} (hy : Q * ‖(y : Space) - p‖ < r - s) :
    |dampingAmbientWord J F (j :: w) (t, (θ, (y : Space)))| ≤ 2 * m / ℓ + B * ℓ := by
  let U (v : List MixedLetter) : ℝ → X → ℝ := dampingDescend (dampingAmbientWord J F v)
  have hread (v : List MixedLetter) (t : ℝ) (θ : Angles) (y : UnitSphere) :
      U v t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
        dampingAmbientWord J F v (t, (θ, (y : Space))) := (hFp.word v).descend_eq t θ y
  have hs₀ : 0 ≤ s := (by positivity : 0 ≤ Q * (J⁻¹ * ℓ)).trans hs
  have hjet (v : List MixedLetter) (hv : v.length < n) (j : MixedLetter) (t : ℝ) (x : X) :=
    hasMixedJets_dampingDescend J (t - 1) (t + 1) hF hFp v hv j t ⟨by linarith, by linarith⟩ x
  have hall (v : List MixedLetter) {c : ℝ} (h : ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere),
      Q * ‖(y : Space) - p‖ < r → |dampingAmbientWord J F v (t, (θ, (y : Space)))| ≤ c)
      (t : ℝ) (ht : t ∈ Icc a b) (x : X) (hx : Q * ‖(x.2 : Space) - p‖ < r) : |U v t x| ≤ c := by
    obtain ⟨θ, hθ⟩ := exists_lift x
    rw [← hθ, hread]
    exact h t ht θ x.2 hx
  let x : X := (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y)
  have hyr : Q * ‖(x.2 : Space) - p‖ < r := by
    change Q * ‖(y : Space) - p‖ < r
    linarith only [hy, hs₀]
  rw [← hread (j :: w)]
  cases j with
  | none =>
    have htime (v : List MixedLetter) (hv : v.length < n) (s : ℝ) :
        HasDerivAt (fun r ↦ U v r x) (U (none :: v) s x) s := by
      have h' := HasDerivAt.comp_sub_const s s (by rw [sub_self]; exact hjet v hv none s x)
      refine h'.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ ?_)
      simp [mixedCurve, U]
    by_cases hhalf : t + ℓ ≤ b
    · have hI (r : ℝ) (hr : r ∈ Icc 0 ℓ) : t + r ∈ Icc a b :=
        ⟨by linarith only [ht.1, hr.1], by linarith only [hr.2, hhalf]⟩
      have h := abs_deriv_le_of_small (g := fun r ↦ U w (t + r) x) (g₁ := fun r ↦ U (none :: w) (t + r) x)
        (g₂ := fun r ↦ U (none :: none :: w) (t + r) x) hℓ
        (fun r _ ↦ (htime w (by omega) (t + r)).comp_const_add t r)
        (fun r _ ↦ (htime (none :: w) (by simp; omega) (t + r)).comp_const_add t r)
        (fun r hr ↦ hall w hm _ (hI r hr) x hyr) (fun r hr ↦ hall _ hB _ (hI r hr) x hyr)
      simpa only [add_zero] using h
    · have hI (r : ℝ) (hr : r ∈ Icc 0 ℓ) : t - r ∈ Icc a b :=
        ⟨by linarith only [not_le.mp hhalf, hℓb, hr.2], by linarith only [ht.2, hr.1]⟩
      have h := abs_deriv_le_of_small (g := fun r ↦ U w (t - r) x) (g₁ := fun r ↦ -U (none :: w) (t - r) x)
        (g₂ := fun r ↦ U (none :: none :: w) (t - r) x) hℓ
        (fun r _ ↦ (htime w (by omega) (t - r)).comp_const_sub t r)
        (fun r _ ↦ (((htime (none :: w) (by simp; omega) (t - r)).comp_const_sub t r).neg).congr_deriv
          (neg_neg _)) (fun r hr ↦ hall w hm _ (hI r hr) x hyr) (fun r hr ↦ hall _ hB _ (hI r hr) x hyr)
      simpa only [sub_zero, abs_neg] using h
  | some l =>
    have hsp (v : List MixedLetter) (hv : v.length < n) (r : ℝ) :
        HasDerivAt (fun r ↦ U v t (flow J l r x)) (U (some l :: v) t (flow J l r x)) r :=
      outerExact_hasDerivAt_flow (f := U v t) (q := U (some l :: v) t) (fun x ↦ hjet v hv (some l) t x) r x
    have hin (r' : ℝ) (hr : r' ∈ Icc 0 ℓ) : Q * ‖((flow J l r' x).2 : Space) - p‖ < r := by
      have h₁ := outerExact_flow_displacement hJ l hr.1 x
      have h₂ : J⁻¹ * r' ≤ J⁻¹ * ℓ := mul_le_mul_of_nonneg_left hr.2 (inv_nonneg.mpr hJ.le)
      have h₃ := mul_le_mul_of_nonneg_left
        ((norm_sub_le_norm_sub_add_norm_sub ((flow J l r' x).2 : Space) x.2 p).trans
          (add_le_add_left (h₁.trans h₂) _)) hQ
      have h₄ : Q * ‖(x.2 : Space) - p‖ < r - s := hy
      linarith only [h₃, h₄, hs]
    have h := abs_deriv_le_of_small (g := fun r ↦ U w t (flow J l r x))
      (g₁ := fun r ↦ U (some l :: w) t (flow J l r x))
      (g₂ := fun r ↦ U (some l :: some l :: w) t (flow J l r x)) hℓ (fun r _ ↦ hsp w (by omega) r)
      (fun r _ ↦ hsp (some l :: w) (by simp; omega) r)
      (fun r hr ↦ hall w hm t ht _ (hin r hr)) (fun r hr ↦ hall _ hB t ht _ (hin r hr))
    simpa only [finiteAcousticTangentialFlow_zero, ContinuousMap.id_apply] using h

/-- Section 6.3, interpolation. For every exponent `A` wanted for the words through order `N` and
every exponent `q` of the bound of the words through order `N + 1` there is an exponent `A₀` as
follows. If the periodic function `F` of class `C ^ (N + 1)` is at most `ε ^ A₀` for `a ≤ t ≤ b` on
the disk of slow radius `r`, where `0 < ε ≤ 1 / 4`, `J > 0` and `b - a ≥ 2 ε`, and if its words
through order `N + 1` are at most `ε ^ (-q)` there, then its words through order `N` are at most `ε
^ A` on the disk of radius `r - N ε`. The rotations are divided by `J`, and the slow radius is `ε
J`. -/
theorem exists_outerExact_interpolation (N q : ℕ) (A : ℕ) :
    ∃ A₀ : ℕ, A ≤ A₀ ∧ ∀ {ε J a b r : ℝ} {F : Phys → ℝ} {p : UnitSphere}, 0 < ε → ε ≤ 1 / 4 → 0 < J →
      2 * ε ≤ b - a → ContDiff ℝ (N + 1 : ℕ) F → DampingPeriodic F →
      (∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere), ε * J * ‖(y : Space) - p‖ < r →
        |F (t, (θ, (y : Space)))| ≤ ε ^ A₀) →
      (∀ w : List MixedLetter, w.length ≤ N + 1 → ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere),
        ε * J * ‖(y : Space) - p‖ < r → |dampingAmbientWord J F w (t, (θ, (y : Space)))| ≤ (ε ^ q)⁻¹) →
      ∀ w : List MixedLetter, w.length ≤ N → ∀ t ∈ Icc a b, ∀ (θ : Angles) (y : UnitSphere),
        ε * J * ‖(y : Space) - p‖ < r - N * ε →
          |dampingAmbientWord J F w (t, (θ, (y : Space)))| ≤ ε ^ A := by
  induction N generalizing A with
  | zero =>
    refine ⟨A, le_rfl, fun {ε J a b r F p} _ _ _ _ _ _ hF _ w hw t ht θ y hy ↦ ?_⟩
    obtain rfl : w = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hw)
    exact hF t ht θ y (by simpa using hy)
  | succ N ih =>
    obtain ⟨A₀, hA₀, h⟩ := ih (2 * A + q + 2)
    refine ⟨A₀, by omega, ?_⟩
    intro ε J a b r F p hε hε₄ hJ hab hFs hFp hF hword w hw t ht θ y hy
    have hε₁ : ε ≤ 1 := hε₄.trans (by norm_num)
    have hlow := h hε hε₄ hJ hab (hFs.of_le (by exact_mod_cast Nat.le_succ (N + 1))) hFp hF
      fun w hw ↦ hword w (by omega)
    have hcast : ((N + 1 : ℕ) : ℝ) * ε = N * ε + ε := by push_cast; ring
    rw [hcast] at hy
    rcases Nat.lt_or_ge w.length (N + 1) with hlt | hge
    · exact (hlow w (by omega) t ht θ y (by linarith only [hy, hε])).trans
        (pow_le_pow_of_le_one hε.le hε₁ (by omega))
    · obtain ⟨j, w, rfl⟩ : ∃ j v, w = j :: v := by
        cases w with
        | nil => simp at hge
        | cons j v => exact ⟨j, v, rfl⟩
      have hwN : w.length = N := by simp only [List.length_cons] at hw hge; omega
      let ℓ := ε ^ (A + q + 1)
      have hℓ : 0 < ℓ := pow_pos hε _
      have hℓε : ℓ ≤ ε := pow_le_of_le_one hε.le hε₁ (by omega)
      have hstep := word_step (r := r - N * ε) (s := ε) (m := ε ^ (2 * A + q + 2)) (B := (ε ^ q)⁻¹) (ℓ := ℓ)
        (p := p) hJ (mul_nonneg hε.le hJ.le) hFs hFp hℓ (by linarith only [hab, hℓε])
        (by
          have : ε * J * (J⁻¹ * ℓ) = ε * ℓ := by field_simp
          rw [this]
          exact mul_le_of_le_one_right hε.le (hℓε.trans hε₁)) (w := w) (by omega) j
        (hlow w hwN.le) (fun t ht θ y hy' ↦ hword _ (by simp; omega) t ht θ y
          (by
            have : 0 ≤ (N : ℝ) * ε := by positivity
            linarith only [hy', this])) ht θ (by linarith only [hy])
      refine hstep.trans ?_
      have e₁ : 2 * ε ^ (2 * A + q + 2) / ℓ = 2 * ε * ε ^ A := by
        rw [div_eq_iff hℓ.ne']
        simp only [ℓ]
        ring
      have e₂ : (ε ^ q)⁻¹ * ℓ = ε * ε ^ A := by
        simp only [ℓ]
        field_simp
        ring
      rw [e₁, e₂]
      have hpow : 0 ≤ ε ^ A := by positivity
      calc 2 * ε * ε ^ A + ε * ε ^ A = 3 * ε * ε ^ A := by ring
        _ ≤ 1 * ε ^ A := mul_le_mul_of_nonneg_right (by linarith only [hε₄]) hpow
        _ = _ := one_mul _

end NLW
