module

public import NLW.Acoustic.OuterChartRefFlatGraph
import all NLW.Acoustic.OuterChartRefFlatGraph
import all NLW.Acoustic.OuterSlowRetract
import all NLW.Acoustic.OuterDampingAmbient
import NLW.Acoustic.OuterDampingPrefix
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The background of a height at one point

Section 4.5 and Section 6.3, for the proof of (6.9).

If the graph is the simple graph `κ = 1 - s + ε² c₀` up to a large power of `ε` at a point, in the
sense of `OuterChartRefFlatHeight`, then `OuterExactFlatGraph` holds there, under the hypotheses of
`exists_outerExactFlatGraph_of_flatHeight`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Angles" => ℝ × ℝ
local notation "MixedLetter" => AcousticMixedLetter
local notation "ω" => mixedWordWeight

private theorem word_zero (J : ℝ) (w : List MixedLetter) :
    dampingAmbientWord J (fun _ : Phys ↦ (0 : ℝ)) w = fun _ ↦ 0 := by
  induction w with
  | nil => rfl
  | cons j w ih =>
    funext z
    simp [dampingAmbientWord, ih]

private theorem word_real_const (J c : ℝ) {w : List MixedLetter} (hw : w ≠ []) :
    dampingAmbientWord J (fun _ : Phys ↦ c) w = fun _ ↦ 0 := by
  obtain ⟨v, l, rfl⟩ := (List.eq_nil_or_concat w).resolve_left hw
  rw [List.concat_eq_append, outerExactWord_append]
  have h : dampingAmbientWord J (fun _ : Phys ↦ c) [l] = fun _ ↦ 0 := by
    funext z
    simp [dampingAmbientWord]
  rw [h, word_zero]

/-- The words of the simple graph. -/
private theorem word_simple (J a : ℝ) {w : List MixedLetter} (hw : w ≠ []) (x : Phys) :
    dampingAmbientWord J (fun z : Phys ↦ a - z.1) w x = if w = [none] then -1 else 0 := by
  obtain ⟨v, l, rfl⟩ := (List.eq_nil_or_concat w).resolve_left hw
  rw [List.concat_eq_append, outerExactWord_append]
  have h : dampingAmbientWord J (fun z : Phys ↦ a - z.1) [l] = fun _ ↦ if l = none then -1 else 0 := by
    funext z
    change fderiv ℝ (fun z : Phys ↦ a - z.1) z (dampingVelocity J l z) = _
    have h₁ : HasFDerivAt (fun z : Phys ↦ a - z.1) (-(ContinuousLinearMap.fst ℝ ℝ E)) z :=
      (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.const_sub a
    rw [h₁.fderiv]
    rcases l with _ | (i | i) <;> simp [dampingVelocity]
  rw [h]
  rcases eq_or_ne v [] with rfl | hv
  · simp [dampingAmbientWord]
  · rw [word_real_const J _ hv]
    have : ¬(v ++ [l] = [none]) := fun h' ↦ hv (by
      have h₂ := congrArg List.length h'
      simp only [List.length_append, List.length_singleton] at h₂
      exact List.length_eq_zero_iff.mp (by omega))
    rw [ite_eq_right this]

/-- The words of a height from those of the difference to the simple graph. -/
private theorem word_height {J a : ℝ} {h : Phys → ℝ} (hh : ContDiff ℝ ∞ h) {w : List MixedLetter} (hw : w ≠ [])
    (x : Phys) : dampingAmbientWord J h w x =
      dampingAmbientWord J (fun z ↦ h z - (a - z.1)) w x + if w = [none] then -1 else 0 := by
  have hs : ContDiff ℝ ∞ (fun z : Phys ↦ a - z.1) := contDiff_const.sub contDiff_fst
  have h₁ := outerSlowWord_add (J := J) (F := fun z ↦ h z - (a - z.1)) (G := fun z : Phys ↦ a - z.1) (q := x)
    (Eventually.of_forall fun z ↦ ⟨(hh.sub hs).contDiffAt, hs.contDiffAt⟩) w
  rw [word_simple J a hw] at h₁
  rw [← h₁]
  exact congrFun (congrArg (fun f ↦ dampingAmbientWord J f w) (funext fun z ↦ (sub_add_cancel _ _).symm)) x

private theorem tame_of_words {J σ : ℝ} {n : ℕ} {f : Phys → ℝ} {x : Phys} (hf : ContDiff ℝ ∞ f)
    (h : ∀ w : List MixedLetter, w.length ≤ n → |dampingAmbientWord J f w x| ≤ σ) :
    OuterChartRefTame J 1 1 1 n σ f x := by
  refine ⟨Eventually.of_forall fun z ↦ hf.contDiffAt, h [] (Nat.zero_le _), fun w _ hw ↦ ?_⟩
  rw [mixedWordWeight_one_one, one_mul, mul_one]
  exact h w hw

/-- Section 4.5. For every order `M`, accuracy `N` and power `q ≥ 1` there are `N'` and `ε₀` as
follows. Let `ε < ε₀`, `(ε ^ N')⁻¹ ≤ J`, `|ε² c₀| ≤ 1`, `0 ≤ t ≤ 2`, and let the height be smooth
with nonzero rate. If the graph is the simple graph up to `ε ^ N'` through the order `M + 2` at the
point `(t, θ, ρ y)`, then `OuterExactFlatGraph` holds at `(t, θ, y)`. -/
theorem exists_outerExactFlatGraph_of_flatHeight {pole : UnitSphere} {ρ : Space → UnitSphere}
    (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space))) {r : ℝ}
    (hcap : ∀ y, (ρ y : Space) ∈ acousticSphericalCap pole r) (Ω : Angles) (M N : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    ∃ N' : ℕ, ∃ ε₀ > (0 : ℝ), ∀ {ε c₀ J t : ℝ} {h : Phys → ℝ} {θ : Angles} {y : UnitSphere}, 0 < ε → ε < ε₀ →
      (ε ^ N')⁻¹ ≤ J → |ε ^ 2 * c₀| ≤ 1 → 0 ≤ t → t ≤ 2 → ContDiff ℝ ∞ h →
      (∀ x, fderiv ℝ h x (1, (0, 0), 0) ≠ 0) →
      OuterChartRefFlatHeight ε c₀ J (M + 2) N' h t θ (ρ (y : Space)) →
      OuterExactFlatGraph ε J c₀ Ω h M N q pole ρ t θ y := by
  obtain ⟨K₁, hK₁, hdiff⟩ := exists_outerChartRef_flatPart_words hρ hcap Ω M
  obtain ⟨K₂, hK₂, hflat⟩ := exists_outerChartRef_flatWord_le hρ hcap Ω M
  obtain ⟨C, hC₁, hC⟩ := exists_outerSlowWord_retract hρ M
  refine ⟨N + 3, 1 / (9 * K₁ + 5 * K₂ + C + 2), by positivity, ?_⟩
  intro ε c₀ J t h θ y hε hε₀ hJN hc₀ ht₀ ht₂ hh hrate H
  have hsum : ε * (9 * K₁ + 5 * K₂ + C + 2) ≤ 1 := ((lt_div_iff₀ (by positivity)).mp hε₀).le
  have hK₁₀ := zero_le_one.trans hK₁
  have hK₂₀ := zero_le_one.trans hK₂
  have hC₀ := zero_le_one.trans hC₁
  have p₁ := mul_nonneg hε.le hK₁₀
  have p₂ := mul_nonneg hε.le hK₂₀
  have p₃ := mul_nonneg hε.le hC₀
  have hε₂ : ε ≤ 1 / 2 := by linarith only [hsum, p₁, p₂, p₃]
  have hε₁ : ε ≤ 1 := hε₂.trans (by norm_num)
  set σ := ε ^ (N + 3) with hσ
  have hσ₀ : 0 < σ := pow_pos hε _
  have hσ₁ : σ ≤ 1 / 2 := by
    calc σ ≤ ε ^ 1 := pow_le_pow_of_le_one hε.le hε₁ (by omega)
      _ = ε := pow_one ε
      _ ≤ 1 / 2 := hε₂
  have hJ : 1 ≤ J := (one_le_inv_iff₀.mpr ⟨hσ₀, hσ₁.trans (by norm_num)⟩).trans hJN
  have hJi : J⁻¹ ≤ σ := inv_le_of_inv_le₀ hσ₀ hJN
  have hεq : 1 / ε ≤ (ε ^ q)⁻¹ := by
    rw [one_div]
    exact inv_anti₀ (pow_pos hε q) ((pow_le_pow_of_le_one hε.le hε₁ hq).trans_eq (pow_one ε))
  set x₀ : Phys := (t, (θ, (ρ (y : Space) : Space))) with hx₀
  let a := 1 + ε ^ 2 * c₀
  let D : Phys → ℝ := fun z ↦ h z - (a - z.1)
  have hD : ContDiff ℝ ∞ D := hh.sub (contDiff_const.sub contDiff_fst)
  have hDw (w : List MixedLetter) (hw : w.length ≤ M + 2) : |dampingAmbientWord J D w x₀| ≤ σ := by
    have e : D = fun z : Phys ↦ h z - (1 - z.1 + ε ^ 2 * c₀) := funext fun z ↦ by
      change h z - (1 + ε ^ 2 * c₀ - z.1) = _
      ring
    rw [e]
    exact H w hw
  have hword {w : List MixedLetter} (hw : w ≠ []) (x : Phys) : dampingAmbientWord J h w x =
      dampingAmbientWord J D w x + if w = [none] then -1 else 0 := word_height hh hw x
  have hhw {w : List MixedLetter} (hw₀ : w ≠ []) (hw : w.length ≤ M + 2) : |dampingAmbientWord J h w x₀| ≤ 2 := by
    rw [hword hw₀]
    refine (abs_add_le _ _).trans ?_
    have h₁ : |(if w = [none] then -1 else 0 : ℝ)| ≤ 1 := by split_ifs <;> simp
    linarith only [hDw w hw, h₁, hσ₁]
  -- The derivatives of the height.
  have hletter (v : List MixedLetter) (hv₀ : v ≠ []) (hv : v ≠ [none]) :
      dampingAmbientWord J h v = dampingAmbientWord J D v := funext fun x ↦ by
    rw [hword hv₀, ite_eq_right hv, add_zero]
  have hsmall (v : List MixedLetter) (hv : v.length ≤ 2) :
      OuterChartRefTame J 1 1 1 M σ (dampingAmbientWord J D v) x₀ :=
    tame_of_words (contDiff_outerExactWord hD v) fun w hw ↦ by
      rw [← outerExactWord_append]
      exact hDw _ (by simp only [List.length_append]; omega)
  have hrate₁ : (fun z ↦ outerChartRefRate h z + 1) = dampingAmbientWord J D [none] := funext fun z ↦ by
    change dampingAmbientWord J h [none] z + 1 = _
    rw [hword (by simp), ite_eq_left rfl]
    ring
  have hrx : outerChartRefRate h x₀ = dampingAmbientWord J D [none] x₀ - 1 :=
    eq_sub_of_add_eq (congrFun hrate₁ x₀)
  have hDn := abs_le.mp (hDw [none] (by simp))
  have HW : OuterChartRefHeightWords J 1 σ M h x₀ := by
    refine ⟨?_, ?_, hrate₁ ▸ hsmall [none] (by simp), fun l ↦ ?_, fun l l' ↦ ?_⟩
    · rw [hrx, abs_of_nonpos (by linarith only [hDn.2, hσ₁])]
      linarith only [hDn.2, hσ₁]
    · refine tame_of_words (contDiff_outerChartRefRate hh) fun w hw ↦ ?_
      change |dampingAmbientWord J (dampingAmbientWord J h [none]) w x₀| ≤ 2
      rw [← outerExactWord_append]
      exact hhw (by simp) (by simp only [List.length_append, List.length_singleton]; omega)
    · rw [hletter [some l] (by simp) (by simp)]
      exact hsmall _ (by simp)
    · rw [hletter [l, l'] (by simp) (by simp)]
      exact hsmall _ (by simp)
  have hhT : OuterChartRefTame J 1 1 1 M 5 h x₀ := by
    refine tame_of_words hh fun w hw ↦ ?_
    by_cases hw₀ : w = []
    · subst hw₀
      have h₁ : h x₀ = D x₀ + (1 + ε ^ 2 * c₀ - t) := by
        change _ = h x₀ - (1 + ε ^ 2 * c₀ - t) + _
        ring
      have h₂ := abs_le.mp (hDw [] (Nat.zero_le _))
      have h₃ := abs_le.mp hc₀
      change |h x₀| ≤ 5
      change -σ ≤ D x₀ ∧ D x₀ ≤ σ at h₂
      rw [h₁]
      exact abs_le.mpr ⟨by linarith only [h₂.1, h₃.1, ht₂, hσ₁], by linarith only [h₂.2, h₃.2, ht₀, hσ₁]⟩
    · exact (hhw hw₀ (by omega)).trans (by norm_num)
  have hd (w : List MixedLetter) (hw : w.length ≤ M) := hdiff hε hε₁ hJ one_pos le_rfl hh hrate t θ y HW w hw
  have hf (w : List MixedLetter) (hw : w.length ≤ M) :=
    hflat hε.ne' hJ one_pos le_rfl (by norm_num : (1 : ℝ) ≤ 5) hh hrate t θ y hhT w hw
  simp only [mixedWordWeight_one_one, one_mul] at hd hf
  have hN₀ : 0 ≤ ε ^ N := (pow_pos hε N).le
  have hsize : K₁ * (ε⁻¹ ^ 2 * (σ * (1 + σ) ^ 3 + J⁻¹)) ≤ ε ^ N := by
    have h₁ : (1 + σ) ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith only [hσ₁]) 3
    calc K₁ * (ε⁻¹ ^ 2 * (σ * (1 + σ) ^ 3 + J⁻¹)) ≤ K₁ * (ε⁻¹ ^ 2 * (σ * 2 ^ 3 + σ)) := by gcongr
      _ = ε * (9 * K₁) * ε ^ N := by
        rw [hσ, pow_add]
        field_simp
        ring
      _ ≤ 1 * ε ^ N := mul_le_mul_of_nonneg_right (by linarith only [hsum, p₂, p₃, hε]) hN₀
      _ = ε ^ N := one_mul _
  refine ⟨fun w hw ↦ ?_, fun w hw ↦ (hd w hw).trans hsize, fun v hv₀ hv ↦ ?_, fun w hw ↦ ?_⟩
  · refine le_trans ?_ hεq
    have h₁ := norm_le_norm_add_norm_sub' (outerExactCapWord .outgoing ε J Ω h (fun _ ↦ 0) pole ρ
      (t, (θ, (y : Space))) w) (outerSlowFlatWord (outerExactCapWord .outgoing ε J Ω h (fun _ ↦ 0) pole ρ
        (t, (θ, (y : Space)))) w)
    rw [le_div_iff₀ hε]
    have h₂ : ε ^ N ≤ 1 := pow_le_one₀ hε.le hε₁
    have h₃ := h₁.trans (add_le_add (hf w hw) ((hd w hw).trans (hsize.trans h₂)))
    calc _ ≤ (K₂ * 5 + 1) * ε := mul_le_mul_of_nonneg_right h₃ hε.le
      _ ≤ 1 := by linarith only [hsum, p₁, p₃, hε]
  · rw [Real.norm_eq_abs]
    refine (hhw (List.ne_nil_of_length_pos hv₀) (by omega)).trans (le_trans ?_ hεq)
    rw [le_div_iff₀ hε]
    linarith only [hε₂]
  · have h₁ := hC (a := σ) hJ one_pos le_rfl one_pos le_rfl hD.neg t θ y (fun w hw ↦ ?_) w hw
    · rw [mixedWordWeight_one_one, one_mul] at h₁
      have e : (fun z : ℝ × E ↦ 1 + ε ^ 2 * c₀ - z.1 - h (z.1, z.2.1, (ρ z.2.2 : Space))) =
          fun z ↦ (-D) (outerSlowRetract ρ z) := funext fun z ↦ by
        change _ = -(h (z.1, z.2.1, (ρ z.2.2 : Space)) - (1 + ε ^ 2 * c₀ - z.1))
        ring
      rw [e]
      refine h₁.trans ?_
      calc C * σ = (ε * C) * (ε ^ 2 * ε ^ N) := by
            rw [hσ, pow_add]
            ring
        _ ≤ 1 * (1 * ε ^ N) := by
          have h₂ : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε₁
          have h₃ : ε * C ≤ 1 := by linarith only [hsum, p₁, p₂, hε]
          gcongr
        _ = ε ^ N := by ring
    · rw [mixedWordWeight_one_one, one_mul]
      have h₂ : dampingAmbientWord J (fun x ↦ -D x) w (outerSlowRetract ρ (t, (θ, (y : Space)))) =
          -dampingAmbientWord J D w x₀ := by
        have h₃ := congrFun (outerExactWord_clm (J := J) (-(ContinuousLinearMap.id ℝ ℝ)) hD w) x₀
        exact h₃
      rw [h₂, abs_neg]
      exact hDw w (by omega)

end NLW
