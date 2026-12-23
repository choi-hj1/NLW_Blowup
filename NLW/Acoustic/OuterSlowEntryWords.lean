module

public import NLW.Acoustic.OuterSlowEntries
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.OuterSlowShift
import all NLW.Acoustic.BaseFamilyOuterPrefixSource
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The time and the reaction entry along an almost affine graph

(6.9) (Section 6.3) on the slow disks. Let the velocity `R` and its radial derivative `H` along the
graph `κ` be read from a function `v` of `1 + ε² c₀ - κ` and of the sphere with the mixed bounds of
Lemma 4.7. If `κ` differs from `1 + ε² c₀ - s` by a power of `ε` with its words, the weighted words
of `1 / R - κ` of positive order are `O(ε ^ (9 / 4))` and those of `H / R²` are bounded. This is for
small `ε`, with `v` in `[1 / 2, 2]` at the time of the point.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "MixedLetter" => AcousticMixedLetter
local notation "ω" => mixedWordWeight

private theorem time_coordinate_word (J : ℝ) {w : List MixedLetter} (hw : 0 < w.length)
    (q : ℝ × E) : dampingAmbientWord J (fun z : ℝ × E ↦ z.1) w q = if w = [none] then 1 else 0 := by
  rcases List.eq_nil_or_concat w with rfl | ⟨v, j, rfl⟩
  · exact absurd hw (lt_irrefl _)
  rw [List.concat_eq_append, word_append]
  have h₁ : dampingAmbientWord J (fun z : ℝ × E ↦ z.1) [j] =
      fun _ ↦ if j = none then (1 : ℝ) else 0 := by
    funext z
    change fderiv ℝ (fun z : ℝ × E ↦ z.1) z (dampingVelocity J j z) = _
    rw [fderiv_fst]
    cases j with
    | none => exact (ite_eq_left rfl).symm
    | some l => exact (ite_eq_right (by simp)).symm
  have h₂ := outerSlowWord_affine (J := J) (A := fun _ ↦ (0 : ℝ)) (q := q)
    (Eventually.of_forall fun _ ↦ contDiffAt_const) (if j = none then (1 : ℝ) else 0) (0 : ℝ) v
  simp only [smul_zero, add_zero] at h₂
  rw [h₁, h₂]
  rcases v with _ | ⟨i, v⟩
  · by_cases hj : j = none <;> simp [hj]
  · simp

/-- Weighted words of the time entry and of the reaction entry along a graph `κ` which is
affine up to `ε ^ N`. For every order `M` there is `N` such that for `C₀ ≥ 0` there are `C₁` and
`ε₀` as follows. Let `ε < ε₀`, let `v` and `κ` be smooth, and set `δ = 1 + ε² c₀ - s - κ`. Suppose that
near the point `(t, θ, y)` with `y` on the sphere `R = v (s + δ, ·)` and `H = -∂ₛ v (s + δ, ·)`, that the
words of `δ` through order `M` are at most `ε ^ N`, and that at the time `s₁ = t + δ` the function
`v` is in `[1 / 2, 2]` and has the weighted word bounds `OuterSlowWordsAt` with constant `C₀` through
order `M + 2`. Then the weighted words of `1 / R - κ` of orders between `1`
and `M` are at most `C₁ ε ^ (9 / 4)` and those of `H / R ^ 2` through order `M` at most `C₁`. -/
theorem exists_outerSlow_entry_words (M : ℕ) : ∃ N : ℕ, ∀ C₀ ≥ (0 : ℝ), ∃ C₁ ≥ (0 : ℝ), ∃ ε₀ > (0 : ℝ),
    ∀ {ε c₀ J t : ℝ} {v : ℝ × Space → ℝ} {R H κ : ℝ × E → ℝ} {θ : ℝ × ℝ} {y : UnitSphere},
    0 < ε → ε < ε₀ → ContDiff ℝ ∞ v → ContDiff ℝ ∞ κ →
    let e : ℝ × E := (t, (θ, (y : Space)))
    let δ := fun z : ℝ × E ↦ 1 + ε ^ 2 * c₀ - z.1 - κ z
    let lam := ε ^ (1 / 2 : ℝ)
    let tau := ε ^ (9 / 4 : ℝ)
    (∀ᶠ z in 𝓝 e, R z = v (z.1 + δ z, z.2.2)) →
    (∀ᶠ z in 𝓝 e, H z = -fderiv ℝ v (z.1 + δ z, z.2.2) (1, 0)) →
    (∀ w, w.length ≤ M → |dampingAmbientWord J δ w e| ≤ ε ^ N) →
    1 / 2 ≤ v (t + δ e, (y : Space)) → v (t + δ e, (y : Space)) ≤ 2 →
    OuterSlowWordsAt ε C₀ J (M + 2) v (t + δ e) y →
    (∀ w, 0 < w.length → w.length ≤ M →
      ω lam tau w * |dampingAmbientWord J (fun z ↦ 1 / R z - κ z) w e| ≤ C₁ * tau) ∧
    ∀ w, w.length ≤ M → ω lam tau w * |dampingAmbientWord J (fun z ↦ H z / R z ^ 2) w e| ≤ C₁ := by
  obtain ⟨Cs, hCs, hshift⟩ := exists_outerSlowWord_shift_sub M
  obtain ⟨Ci, hCi, hinv⟩ := exists_outerSlowWord_inv_le M
  have hCs₀ := zero_le_one.trans hCs
  have hCi₀ := zero_le_one.trans hCi
  let N := 3 * (M + 2) + 3
  refine ⟨N, fun C₀ hC₀ ↦ ?_⟩
  let CR := C₀ + Cs * (2 + C₀)
  have hCR : 0 ≤ CR := by positivity
  let Cb := 2 + Ci * CR
  have hCb : 0 ≤ Cb := by positivity
  let C₁ := 2 ^ M * (2 ^ M * (CR * Cb) * Cb) + (Ci * CR + 2)
  have hC₁ : 0 ≤ C₁ := by positivity
  refine ⟨C₁, hC₁, min 1 (1 / (CR + 1)), by positivity, ?_⟩
  intro ε c₀ J t v R H κ θ y hε hεm hv hκ e δ lam tau hR hH hδw hv₁ hv₂ hmix
  have hε₁ : ε ≤ 1 := (hεm.trans_le (min_le_left _ _)).le
  have hεC : ε * (CR + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp
    (hεm.trans_le (min_le_right _ _)).le
  have hl : 0 < lam := Real.rpow_pos_of_pos hε _
  have hτ : 0 < tau := Real.rpow_pos_of_pos hε _
  have hl₁ : lam ≤ 1 := Real.rpow_le_one hε.le hε₁ (by norm_num)
  have hτ₁ : tau ≤ 1 := Real.rpow_le_one hε.le hε₁ (by norm_num)
  have hτε : tau ≤ ε := by
    have h := Real.rpow_le_rpow_of_exponent_ge hε hε₁ (show (1 : ℝ) ≤ 9 / 4 by norm_num)
    rwa [Real.rpow_one] at h
  have hω (w : List MixedLetter) : 0 < ω lam tau w := mixedWordWeight_pos hl hτ w
  have hω₁ (w : List MixedLetter) : ω lam tau w ≤ 1 := mixedWordWeight_le_one hl hτ hl₁ hτ₁ w
  have hδ : ContDiff ℝ ∞ δ := (contDiff_const.sub contDiff_fst).sub hκ
  let G : ℝ × E → ℝ := fun z ↦ v (z.1, z.2.2)
  have hG : ContDiff ℝ ∞ G := hv.comp (contDiff_fst.prodMk contDiff_snd.snd)
  let e' := outerSlowShift δ e
  have he' : e' = (t + δ e, (θ, (y : Space))) := rfl
  let B := 2 + C₀ * (ε ^ (3 * (M + 2)))⁻¹
  have hB₀ : 0 ≤ B := by positivity
  have hGB (w : List MixedLetter) (hw : w.length ≤ M + 2) : |dampingAmbientWord J G w e'| ≤ B := by
    by_cases hw₀ : 0 < w.length
    · have h := hmix.word_le hε hε₁ hC₀ θ hw₀ hw
      exact h.trans (le_add_of_nonneg_left zero_le_two)
    · obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hw₀)
      change |v (t + δ e, (y : Space))| ≤ B
      rw [abs_of_nonneg (by linarith only [hv₁])]
      exact hv₂.trans (le_add_of_nonneg_right (by positivity))
  have hεN : ε ^ N ≤ 1 := pow_le_one₀ hε.le hε₁
  have hsmall : Cs * (B * ε ^ N) ≤ Cs * (2 + C₀) * tau := by
    have h₁ : ε ^ 3 ≤ tau := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
    have h₂ : B * ε ^ N ≤ (2 + C₀) * ε ^ 3 := by
      have h₃ : ε ^ N ≤ ε ^ 3 := pow_le_pow_of_le_one hε.le hε₁ (by omega)
      have h₄ : (ε ^ (3 * (M + 2)))⁻¹ * ε ^ N = ε ^ 3 := by
        rw [show N = 3 * (M + 2) + 3 from rfl, pow_add, inv_mul_cancel_left₀ (by positivity)]
      calc B * ε ^ N = 2 * ε ^ N + C₀ * ((ε ^ (3 * (M + 2)))⁻¹ * ε ^ N) := by ring
        _ ≤ 2 * ε ^ 3 + C₀ * ε ^ 3 := by
          rw [h₄]
          linarith only [h₃]
        _ = _ := by ring
    calc _ ≤ Cs * ((2 + C₀) * ε ^ 3) := mul_le_mul_of_nonneg_left h₂ hCs₀
      _ ≤ Cs * ((2 + C₀) * tau) := by gcongr
      _ = _ := by ring
  have hsmallω (w : List MixedLetter) : ω lam tau w * (Cs * (B * ε ^ N)) ≤ Cs * (2 + C₀) * tau :=
    (mul_le_of_le_one_left (by positivity) (hω₁ w)).trans hsmall
  have hδe : ContDiff ℝ ∞ (outerSlowShift δ) := contDiff_outerSlowShift hδ
  have hRs : ∀ᶠ z in 𝓝 e, ContDiffAt ℝ ∞ R z :=
    hR.eventually_nhds.mono fun z hz ↦ (hG.comp hδe).contDiffAt.congr_of_eventuallyEq hz
  -- The words of the velocity.
  have hRw (w : List MixedLetter) (hw₀ : 0 < w.length) (hw : w.length ≤ M) :
      ω lam tau w * |dampingAmbientWord J R w e| ≤ CR * tau := by
    have h₁ : dampingAmbientWord J R w e = dampingAmbientWord J (fun z ↦ G (outerSlowShift δ z)) w e :=
      (outerExactWord_congr hR w).eq_of_nhds
    have h₂ := hshift (J := J) (G := G) (δ := δ) (q := e) hG hδ hεN
      (fun w hw ↦ hGB w (hw.trans (Nat.le_succ _))) hδw w hw
    have h₃ := hmix θ w hw₀ (hw.trans (by omega))
    have h₄ := abs_sub_abs_le_abs_sub (dampingAmbientWord J (fun z ↦ G (outerSlowShift δ z)) w e)
      (dampingAmbientWord J G w e')
    rw [h₁]
    calc _ ≤ ω lam tau w * (|dampingAmbientWord J G w e'| + Cs * (B * ε ^ N)) :=
          mul_le_mul_of_nonneg_left (by linarith only [h₂, h₄]) (hω w).le
      _ ≤ C₀ * tau + Cs * (2 + C₀) * tau := by
          rw [mul_add]
          exact add_le_add h₃ (hsmallω w)
      _ = _ := by ring
  have hRe : R e = v (t + δ e, (y : Space)) := hR.self_of_nhds
  have hCRτ : CR * tau ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hτε hCR
    linarith only [this, hεC, hε]
  have hIw := hinv (J := J) (u := R) (q := e) hl hτ hCRτ hRs (hRe ▸ hv₁) hRw
  have hRne : ∀ᶠ z in 𝓝 e, R z ≠ 0 := hRs.self_of_nhds.continuousAt.eventually_ne
    (by rw [hRe]; exact ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hv₁).ne')
  have hIs : ∀ᶠ z in 𝓝 e, ContDiffAt ℝ ∞ (fun z ↦ (R z)⁻¹) z :=
    (hRs.and hRne).mono fun z hz ↦ hz.1.inv hz.2
  constructor
  · intro w hw₀ hw
    let L : ℝ × E → ℝ := fun z ↦ -(1 + ε ^ 2 * c₀) + z.1 • (1 : ℝ)
    have hL : ContDiff ℝ ∞ L := contDiff_const.add (contDiff_fst.smul contDiff_const)
    have h₁ : (fun z ↦ 1 / R z - κ z) = fun z ↦ (R z)⁻¹ + (L z + δ z) := by
      funext z
      simp only [L, δ, smul_eq_mul, mul_one, one_div]
      ring
    have h₂ : dampingAmbientWord J L w e = if w = [none] then 1 else 0 := by
      rw [outerSlowWord_affine (Eventually.of_forall fun _ ↦ contDiffAt_fst),
        time_coordinate_word J hw₀, ite_eq_right (List.ne_nil_of_length_pos hw₀), zero_add,
        smul_eq_mul, mul_one]
    rw [h₁, outerSlowWord_add (hIs.mono fun z hz ↦ ⟨hz, (hL.add hδ).contDiffAt⟩),
      outerSlowWord_add (Eventually.of_forall fun z ↦ ⟨hL.contDiffAt, hδ.contDiffAt⟩), h₂]
    have h₃ : ω lam tau w * |if w = [none] then (1 : ℝ) else 0| ≤ tau := by
      by_cases h : w = [none]
      · rw [h]
        simp [mixedWordWeight]
      · rw [ite_eq_right h, abs_zero, mul_zero]
        exact hτ.le
    have h₄ : ω lam tau w * |dampingAmbientWord J δ w e| ≤ tau := by
      refine (mul_le_mul (hω₁ w) (hδw w hw) (abs_nonneg _) zero_le_one).trans ?_
      rw [one_mul, ← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_ge hε hε₁ ?_
      have : (3 : ℝ) ≤ N := by exact_mod_cast (by omega : 3 ≤ N)
      linarith only [this]
    have h₅ := hIw w hw₀ hw
    have h₆ : Ci * (CR * tau) + tau + tau ≤ C₁ * tau := by
      have h₇ : Ci * CR + 2 ≤ C₁ := le_add_of_nonneg_left (by positivity)
      calc _ = (Ci * CR + 2) * tau := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h₇ hτ.le
    refine le_trans ?_ h₆
    calc _ ≤ ω lam tau w * (|dampingAmbientWord J (fun z ↦ (R z)⁻¹) w e| +
          (|if w = [none] then (1 : ℝ) else 0| + |dampingAmbientWord J δ w e|)) :=
          mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _))
            (hω w).le
      _ ≤ _ := by
          rw [mul_add, mul_add, add_assoc]
          exact add_le_add h₅ (add_le_add h₃ h₄)
  · -- The words of the radial derivative.
    let D : ℝ × E → ℝ := dampingAmbientWord J G [none]
    have hD : ContDiff ℝ ∞ D := contDiff_outerExactWord hG [none]
    have hHe : H =ᶠ[𝓝 e] fun z ↦ 0 + D (outerSlowShift δ z) • (-1 : ℝ) := by
      filter_upwards [hH] with z hz
      let P : ℝ × E →L[ℝ] ℝ × Space := (ContinuousLinearMap.fst ℝ ℝ E).prod
        ((ContinuousLinearMap.snd ℝ (ℝ × ℝ) Space).comp (ContinuousLinearMap.snd ℝ ℝ E))
      have h₁ := ((hv.differentiable (by simp) (P (outerSlowShift δ z))).hasFDerivAt.comp
        (outerSlowShift δ z) P.hasFDerivAt).fderiv
      have h₂ : D (outerSlowShift δ z) = fderiv ℝ v (z.1 + δ z, z.2.2) (1, 0) :=
        congrFun (congrArg DFunLike.coe h₁) (1, 0)
      rw [hz, h₂]
      simp
    have hHs : ∀ᶠ z in 𝓝 e, ContDiffAt ℝ ∞ H z := hHe.eventually_nhds.mono fun z hz ↦
      (contDiff_const.add ((hD.comp hδe).smul contDiff_const)).contDiffAt.congr_of_eventuallyEq hz
    have hHw (w : List MixedLetter) (hw : w.length ≤ M) :
        ω lam tau w * |dampingAmbientWord J H w e| ≤ CR := by
      rw [(outerExactWord_congr hHe w).eq_of_nhds, outerSlowWord_affine
        (A := fun z ↦ D (outerSlowShift δ z))
        (Eventually.of_forall fun z ↦ (hD.comp hδe).contDiffAt), ite_self, zero_add, smul_eq_mul,
        mul_neg_one, abs_neg]
      have h₂ := hshift (J := J) (G := D) (δ := δ) (q := e) hD hδ hεN (fun u hu ↦ by
          rw [← word_append]
          exact hGB _ (by simp only [List.length_append, List.length_singleton]; omega)) hδw w hw
      rw [← word_append] at h₂
      have h₃ := hmix θ (w ++ [none])
        (by simp only [List.length_append, List.length_singleton]; omega)
        (by simp only [List.length_append, List.length_singleton]; omega)
      rw [mixedWordWeight_append, show ω lam tau [none] = tau from mul_one tau, mul_right_comm] at h₃
      have h₃' := le_of_mul_le_mul_right h₃ hτ
      have h₄ := abs_sub_abs_le_abs_sub (dampingAmbientWord J (fun z ↦ D (outerSlowShift δ z)) w e)
        (dampingAmbientWord J G (w ++ [none]) e')
      calc _ ≤ ω lam tau w * (|dampingAmbientWord J G (w ++ [none]) e'| + Cs * (B * ε ^ N)) :=
            mul_le_mul_of_nonneg_left (by linarith only [h₂, h₄]) (hω w).le
        _ ≤ C₀ + Cs * (2 + C₀) * tau := by
            rw [mul_add]
            exact add_le_add h₃' (hsmallω w)
        _ ≤ C₀ + Cs * (2 + C₀) :=
            add_le_add_right (mul_le_of_le_one_right (by positivity) hτ₁) _
    have hIall (w : List MixedLetter) (hw : w.length ≤ M) :
        ω lam tau w * |dampingAmbientWord J (fun z ↦ (R z)⁻¹) w e| ≤ Cb := by
      by_cases hw₀ : 0 < w.length
      · refine (hIw w hw₀ hw).trans ?_
        have h₁ : Ci * (CR * tau) ≤ Ci * CR := by
          rw [← mul_assoc]
          exact mul_le_of_le_one_right (by positivity) hτ₁
        exact h₁.trans (le_add_of_nonneg_left zero_le_two)
      · obtain rfl := List.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hw₀)
        change 1 * |(R e)⁻¹| ≤ Cb
        have h₁ : 0 < R e := by
          rw [hRe]
          linarith only [hv₁]
        rw [one_mul, abs_of_pos (inv_pos.mpr h₁)]
        refine (le_trans ?_ (le_add_of_nonneg_right (by positivity)) : (R e)⁻¹ ≤ 2 + Ci * CR)
        rw [inv_le_comm₀ h₁ zero_lt_two, hRe]
        simpa using hv₁
    intro w hw
    have h₁ : (fun z ↦ H z / R z ^ 2) = fun z ↦ H z * (R z)⁻¹ * (R z)⁻¹ := by
      funext z
      rw [div_eq_mul_inv, pow_two, mul_inv, mul_assoc]
    rw [h₁]
    have h₂ := outerSlowWord_mul_le (J := J) (hHs.and hIs) hl hτ hHw hIall
    have h₃ := outerSlowWord_mul_le (J := J) (u := fun z ↦ H z * (R z)⁻¹) (v := fun z ↦ (R z)⁻¹)
      ((hHs.and hIs).mono fun z hz ↦ ⟨hz.1.mul hz.2, hz.2⟩) hl hτ h₂ hIall w hw
    exact h₃.trans (le_add_of_nonneg_right (by positivity))

end NLW
