module

public import NLW.Acoustic.OuterSlowSolution
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Translation of the slow solution in time

Lemma 4.7. The time coefficient `1 / R - 1 + s - ε² c₀` of the slow equation is unchanged if `s` is
replaced by `s - ε²` and `c₀` by `c₀ - 1`. A solution on `[a, b]` for the constant `c₀ - 1` is
therefore a solution on `[a + ε², b + ε²]` for `c₀`. The bounds of the lemma are kept if the time
coefficient and the rate satisfy slightly better ones.
-/

public section

open Set
open scoped ContDiff Pointwise Topology

namespace NLW

local notation "Word" => List (Fin 3 × Fin 3)

/-- A function of the slow time and the direction, delayed by `τ`. -/
@[expose] def outerSlowDelay (τ : ℝ) (F : ℝ × Space → ℝ) (p : ℝ × Space) : ℝ := F (p.1 - τ, p.2)

theorem outgoingSlowA_delay (ε c₀ t v : ℝ) :
    outgoingSlowA ε c₀ t v = outgoingSlowA ε (c₀ - 1) (t - ε ^ 2) v := by
  unfold outgoingSlowA
  ring

variable {ε Γ c₀ ℓ J a b C R₀ : ℝ} {k n : ℕ} {D : Set UnitSphere} {Ri Gi : Space → ℝ} {V P : ℝ × Space → ℝ}

private theorem sub_mem {τ t : ℝ} (ht : t ∈ Icc (a + τ) (b + τ)) : t - τ ∈ Icc a b :=
  ⟨by linarith only [ht.1], by linarith only [ht.2]⟩

private theorem hasDerivWithinAt_delay {f : ℝ → ℝ} {τ t q : ℝ}
    (h : HasDerivWithinAt f q (Icc a b) (t - τ)) :
    HasDerivWithinAt (fun s ↦ f (s - τ)) q (Icc (a + τ) (b + τ)) t := by
  have h₁ := h.scomp t ((hasDerivAt_id' t).sub_const τ).hasDerivWithinAt
    (s := Icc (a + τ) (b + τ)) fun s hs ↦ sub_mem hs
  rwa [one_smul] at h₁

private theorem hasDerivWithinAt_advance {f : ℝ → ℝ} {τ t q : ℝ}
    (h : HasDerivWithinAt (fun s ↦ f (s - τ)) q (Icc (a + τ) (b + τ)) t) :
    HasDerivWithinAt f q (Icc a b) (t - τ) := by
  have h₀ : HasDerivWithinAt (fun s ↦ f (s - τ)) q (Icc (a + τ) (b + τ)) (t - τ + τ) := by
    rwa [sub_add_cancel]
  have hmap : MapsTo (fun s : ℝ ↦ s + τ) (Icc a b) (Icc (a + τ) (b + τ)) :=
    fun s hs ↦ ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
  have h₁ := h₀.scomp (t - τ) ((hasDerivAt_id' (t - τ)).add_const τ).hasDerivWithinAt hmap
  rw [one_smul] at h₁
  refine h₁.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_) ?_
  · change f s = f (s + τ - τ)
    rw [add_sub_cancel_right]
  · change f (t - τ) = f (t - τ + τ - τ)
    rw [add_sub_cancel_right]

private theorem iteratedDerivWithin_delay (f : ℝ → ℝ) (j : ℕ) (τ t : ℝ) :
    iteratedDerivWithin j (fun s ↦ f (s - τ)) (Icc (a + τ) (b + τ)) t =
      iteratedDerivWithin j f (Icc a b) (t - τ) := by
  have h := congrFun (iteratedDerivWithin_comp_sub_const (n := j) (f := f)
    (s := Icc (a + τ) (b + τ)) τ) t
  have hs : -τ +ᵥ Icc (a + τ) (b + τ) = Icc a b := by
    ext s
    rw [Set.mem_neg_vadd_set_iff, vadd_eq_add]
    constructor <;> intro hs
    · exact ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
    · exact ⟨by linarith only [hs.1], by linarith only [hs.2]⟩
  rw [h, hs]

/-- A slow solution for `c₀ - 1` on `[a, b]`, delayed by `ε²`, is a slow solution for `c₀` on
`[a + ε², b + ε²]`, if its time coefficient is at least `(t + ε²) / 2`. -/
theorem OuterSlowSolution.delay (h : OuterSlowSolution ε (c₀ - 1) ℓ J a b k D Ri Gi V P)
    (hlow : ∀ t ∈ Icc a b, ∀ y ∈ D,
      (t + ε ^ 2) / 2 ≤ outgoingSlowA ε (c₀ - 1) t (V (t, (y : Space)))) :
    OuterSlowSolution ε c₀ ℓ J (a + ε ^ 2) (b + ε ^ 2) k D Ri Gi (outerSlowDelay (ε ^ 2) V)
      (outerSlowDelay (ε ^ 2) P) := by
  have hmap : MapsTo (fun p : ℝ × Space ↦ (p.1 - ε ^ 2, p.2))
      (Icc (a + ε ^ 2) (b + ε ^ 2) ×ˢ outerSlowCone D) (Icc a b ×ˢ outerSlowCone D) :=
    fun p hp ↦ ⟨sub_mem hp.1, hp.2⟩
  have hsm {m : ℕ∞ω} : ContDiff ℝ m (fun p : ℝ × Space ↦ (p.1 - ε ^ 2, p.2)) :=
    (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
  refine
    { velocity_radial := fun t x ↦ h.velocity_radial (t - ε ^ 2) x
      potential_radial := fun t x ↦ h.potential_radial (t - ε ^ 2) x
      velocity_smooth := h.velocity_smooth.comp hsm.contDiffOn hmap
      potential_smooth := h.potential_smooth.comp hsm.contDiffOn hmap
      velocity_initial := fun y hy ↦ ?_
      potential_initial := fun y hy ↦ ?_
      velocity_lower := fun t ht y hy ↦ h.velocity_lower _ (sub_mem ht) y hy
      mass_lower := fun t ht y hy ↦ ?_
      mass_upper := fun t ht y hy ↦ ?_
      potential_rate := fun t ht y hy ↦ hasDerivWithinAt_delay (h.potential_rate _ (sub_mem ht) y hy)
      equation := fun t ht y hy ↦ ?_ }
  · change V (a + ε ^ 2 - ε ^ 2, (y : Space)) = _
    rw [add_sub_cancel_right]
    exact h.velocity_initial y hy
  · change P (a + ε ^ 2 - ε ^ 2, (y : Space)) = _
    rw [add_sub_cancel_right]
    exact h.potential_initial y hy
  · rw [outgoingSlowA_delay]
    have := hlow _ (sub_mem ht) y hy
    rwa [sub_add_cancel] at this
  · rw [outgoingSlowA_delay]
    refine (h.mass_upper _ (sub_mem ht) y hy).trans ?_
    linarith only [sq_nonneg ε]
  · obtain ⟨q, hq, he⟩ := h.equation _ (sub_mem ht) y hy
    refine ⟨q, hasDerivWithinAt_delay hq, ?_⟩
    rw [outgoingSlowA_delay]
    exact he

/-- The bounds of Lemma 4.7 for `c₀ - 1` on `[ε² (R₀ - 1), b]` give those for `c₀` on `[ε² R₀, b +
ε²]`, for `2 ≤ R₀` and with `C` replaced by `2ⁿ C`, if the rate is at most `(9 Γ / 4) ε² / (t +
ε²)`. -/
theorem OuterSlowBounds.delay
    (h : OuterSlowBounds ε Γ (c₀ - 1) C (R₀ - 1) J (ε ^ 2 * (R₀ - 1)) b n D V P) (hε : 0 < ε) (hC : 0 ≤ C)
    (hΓ : 0 ≤ Γ) (hR₀ : 2 ≤ R₀)
    (hrate : ∀ t ∈ Icc (ε ^ 2 * (R₀ - 1)) b, ∀ y ∈ D, ∀ q : ℝ,
      HasDerivWithinAt (fun s ↦ V (s, (y : Space))) q (Icc (ε ^ 2 * (R₀ - 1)) b) t →
        q ≤ 9 * Γ / 4 * ε ^ 2 / (t + ε ^ 2)) :
    OuterSlowBounds ε Γ c₀ (2 ^ n * C) R₀ J (ε ^ 2 * (R₀ - 1) + ε ^ 2) (b + ε ^ 2) n D
      (outerSlowDelay (ε ^ 2) V) (outerSlowDelay (ε ^ 2) P) := by
  have hε₂ : 0 < ε ^ 2 := pow_pos hε 2
  have hR₁ : 0 < R₀ - 1 := by linarith only [hR₀]
  have ha : 0 < ε ^ 2 * (R₀ - 1) := mul_pos hε₂ hR₁
  have h2 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ one_le_two
  have hC₁ : C ≤ 2 ^ n * C := le_mul_of_one_le_left hC h2
  have hpos {t : ℝ} (ht : t ∈ Icc (ε ^ 2 * (R₀ - 1) + ε ^ 2) (b + ε ^ 2)) :
      0 < t - ε ^ 2 ∧ t ≤ 2 * (t - ε ^ 2) := by
    have h₁ := mul_le_mul_of_nonneg_left (show 1 ≤ R₀ - 1 by linarith only [hR₀]) hε₂.le
    exact ⟨by linarith only [ht.1, ha], by linarith only [ht.1, h₁]⟩
  have hdiv {t : ℝ} (ht : t ∈ Icc (ε ^ 2 * (R₀ - 1) + ε ^ 2) (b + ε ^ 2)) {j : ℕ} (hj : j ≤ n) :
      C * ε ^ 2 / (t - ε ^ 2) ^ j ≤ 2 ^ n * C * ε ^ 2 / t ^ j := by
    obtain ⟨h₁, h₂⟩ := hpos ht
    have ht₀ : 0 < t := by linarith only [h₁, hε₂]
    rw [div_le_div_iff₀ (pow_pos h₁ j) (pow_pos ht₀ j)]
    have h₃ : t ^ j ≤ 2 ^ n * (t - ε ^ 2) ^ j := by
      calc t ^ j ≤ (2 * (t - ε ^ 2)) ^ j := pow_le_pow_left₀ ht₀.le h₂ j
        _ = 2 ^ j * (t - ε ^ 2) ^ j := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two hj) (pow_nonneg h₁.le j)
    calc C * ε ^ 2 * t ^ j ≤ C * ε ^ 2 * (2 ^ n * (t - ε ^ 2) ^ j) :=
          mul_le_mul_of_nonneg_left h₃ (by positivity)
      _ = _ := by ring
  refine
    { velocity_sub_one_le := fun t ht y hy ↦ ?_
      rate := fun t ht y hy q hq ↦ ?_
      velocity_word_le := fun w hw hwn t ht y hy ↦ ?_
      potential_word_le := fun w hw hwn t ht y hy ↦ ?_
      mixed_le := fun j w hj hw t ht y hy ↦ ?_
      mass_mixed_le := fun j w hj hw t ht y hy ↦ ?_ }
  · obtain ⟨h₁, h₂⟩ := hpos ht
    have ht₀ : 0 < t := by linarith only [h₁, hε₂]
    refine (h.velocity_sub_one_le _ (sub_mem ht) y hy).trans ?_
    have hR : 0 < R₀ := by linarith only [hR₀]
    have e₁ : 1 + Real.log (R₀ - 1) + Real.log ((t - ε ^ 2) / (ε ^ 2 * (R₀ - 1))) =
        1 + Real.log ((t - ε ^ 2) / ε ^ 2) := by
      rw [add_assoc, ← Real.log_mul hR₁.ne' (by positivity)]
      congr 2
      field_simp
    have e₂ : 1 + Real.log R₀ + Real.log (t / (ε ^ 2 * (R₀ - 1) + ε ^ 2)) =
        1 + Real.log (t / ε ^ 2) := by
      rw [show ε ^ 2 * (R₀ - 1) + ε ^ 2 = ε ^ 2 * R₀ by ring, add_assoc,
        ← Real.log_mul hR.ne' (by positivity)]
      congr 2
      field_simp
    have h₃ : 1 ≤ (t - ε ^ 2) / ε ^ 2 := by
      rw [one_le_div hε₂]
      have := mul_le_mul_of_nonneg_left (show 1 ≤ R₀ - 1 by linarith only [hR₀]) hε₂.le
      linarith only [this, ht.1]
    have h₄ : Real.log ((t - ε ^ 2) / ε ^ 2) ≤ Real.log (t / ε ^ 2) :=
      Real.log_le_log (by positivity) (div_le_div_of_nonneg_right (by linarith only [hε₂]) hε₂.le)
    rw [e₁, e₂]
    exact mul_le_mul (mul_le_mul_of_nonneg_right hC₁ hε₂.le) (add_le_add le_rfl h₄)
      (add_nonneg zero_le_one (Real.log_nonneg h₃)) (by positivity)
  · have hq' := hasDerivWithinAt_advance (f := fun s ↦ V (s, (y : Space))) hq
    refine ⟨le_trans ?_ (h.rate _ (sub_mem ht) y hy q hq').1, ?_⟩
    · exact div_le_div_of_nonneg_left (by positivity) (hpos ht).1 (by linarith only [hε₂])
    · have := hrate _ (sub_mem ht) y hy q hq'
      rwa [sub_add_cancel] at this
  · exact (h.velocity_word_le w hw hwn _ (sub_mem ht) y hy).trans
      (mul_le_mul_of_nonneg_right hC₁ (Real.rpow_nonneg hε.le _))
  · exact (h.potential_word_le w hw hwn _ (sub_mem ht) y hy).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₁ hε₂.le) (sq_nonneg _))
  · have h₁ := iteratedDerivWithin_delay (a := ε ^ 2 * (R₀ - 1)) (b := b)
      (fun s ↦ scaledSphereWord J w (fun z ↦ V (s, (z : Space))) y) j (ε ^ 2) t
    refine (congrArg abs h₁).le.trans ?_
    exact (h.mixed_le j w hj hw _ (sub_mem ht) y hy).trans (hdiv ht (by omega))
  · have h₁ := iteratedDerivWithin_delay (a := ε ^ 2 * (R₀ - 1)) (b := b)
      (fun s ↦ scaledSphereWord J w (fun z ↦ outgoingSlowA ε (c₀ - 1) s (V (s, (z : Space)))) y) j
        (ε ^ 2) t
    have h₂ : (fun s ↦ scaledSphereWord J w (fun z ↦ outgoingSlowA ε c₀ s
        (outerSlowDelay (ε ^ 2) V (s, (z : Space)))) y) = fun s ↦ scaledSphereWord J w
          (fun z ↦ outgoingSlowA ε (c₀ - 1) (s - ε ^ 2) (V (s - ε ^ 2, (z : Space)))) y := by
      funext s
      congr 1
      funext z
      exact outgoingSlowA_delay _ _ _ _
    rw [h₂, h₁]
    exact (h.mass_mixed_le j w hj hw _ (sub_mem ht) y hy).trans (hdiv ht (by omega))

end NLW
