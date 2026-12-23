module

public import NLW.Acoustic.OuterExactWords
import all NLW.Acoustic.OuterExactWords
import all NLW.Acoustic.OuterDampingAmbient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Words of finitely regular functions near a point, and restriction to a graph

Section 6.3, the initial differences. The exact interior phase has finitely many derivatives near
the initial graph only. The derivatives at fixed height (`∂_κ`, the two time angles, the rotations
divided by `J`) of a function near a point of the graph bound the tangential derivatives of its
restriction to the graph, with a constant which depends on the order and on the tangential
derivatives of the height only.

The results summarized here hold under the hypotheses of `exists_outerExactRestrict_word_le`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "MixedLetter" => AcousticMixedLetter
local notation "L" => ShiftedAcousticTangentialLetter

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {J : ℝ}

/-- The words of a function with `n` derivatives at a point have the remaining derivatives. -/
theorem contDiffAt_outerExactWord {F : ℝ × E → W} {n : ℕ} {q : ℝ × E} (hF : ContDiffAt ℝ n F q)
    (w : List MixedLetter) {m : ℕ} (hw : w.length + m ≤ n) :
    ContDiffAt ℝ m (dampingAmbientWord J F w) q := by
  induction w generalizing m with
  | nil => exact hF.of_le (by exact_mod_cast (by simpa using hw))
  | cons j w ih =>
    have h := ih (m := m + 1) (by simp only [List.length_cons] at hw; omega)
    exact (h.fderiv_right (by exact_mod_cast le_rfl)).clm_apply
      (contDiff_dampingVelocity J j).contDiffAt

/-- The first letter to act is the last one of the word. -/
theorem outerExactWord_append (F : ℝ × E → W) (w v : List MixedLetter) :
    dampingAmbientWord J F (w ++ v) = dampingAmbientWord J (dampingAmbientWord J F v) w := by
  induction w with
  | nil => rfl
  | cons j w ih => simp only [List.cons_append, dampingAmbientWord, ih]

private theorem eventually_differentiableAt_word {F : ℝ × E → W} {n : ℕ} {q : ℝ × E}
    (hF : ContDiffAt ℝ n F q) (w : List MixedLetter) (hw : w.length + 1 ≤ n) :
    ∀ᶠ z in 𝓝 q, DifferentiableAt ℝ (dampingAmbientWord J F w) z := by
  filter_upwards [hF.eventually (by simp)] with z hz
  exact (contDiffAt_outerExactWord hz w (m := 1) hw).differentiableAt (by simp)

theorem outerExactWord_add_germ {F G : ℝ × E → W} {n : ℕ} {q : ℝ × E} (hF : ContDiffAt ℝ n F q)
    (hG : ContDiffAt ℝ n G q) (w : List MixedLetter) (hw : w.length ≤ n) :
    dampingAmbientWord J (fun z ↦ F z + G z) w =ᶠ[𝓝 q]
      fun z ↦ dampingAmbientWord J F w z + dampingAmbientWord J G w z := by
  induction w with
  | nil => exact Eventually.of_forall fun _ ↦ rfl
  | cons j w ih =>
    have hw' : w.length + 1 ≤ n := by simpa only [List.length_cons] using hw
    filter_upwards [(ih (by omega)).fderiv (𝕜 := ℝ), eventually_differentiableAt_word hF w hw',
      eventually_differentiableAt_word hG w hw'] with z hz h₁ h₂
    simp only [dampingAmbientWord, hz]
    rw [fderiv_fun_add h₁ h₂]
    rfl

section Product

variable {W₁ W₂ W₃ : Type} [NormedAddCommGroup W₁] [NormedSpace ℝ W₁] [NormedAddCommGroup W₂]
  [NormedSpace ℝ W₂] [NormedAddCommGroup W₃] [NormedSpace ℝ W₃]

theorem outerExactWord_bilin_germ (T : W₁ →L[ℝ] W₂ →L[ℝ] W₃) {u : ℝ × E → W₁} {v : ℝ × E → W₂}
    {n : ℕ} {q : ℝ × E} (hu : ContDiffAt ℝ n u q) (hv : ContDiffAt ℝ n v q) (w : List MixedLetter)
    (hw : w.length ≤ n) :
    dampingAmbientWord J (fun z ↦ T (u z) (v z)) w =ᶠ[𝓝 q] fun z ↦ ((graphWordSplits w).map fun p ↦
      T (dampingAmbientWord J u p.1 z) (dampingAmbientWord J v p.2 z)).sum := by
  induction w with
  | nil => exact Eventually.of_forall fun z ↦ by simp [graphWordSplits, dampingAmbientWord]
  | cons j w ih =>
    have hw' : w.length + 1 ≤ n := by simpa only [List.length_cons] using hw
    filter_upwards [(ih (by omega)).fderiv (𝕜 := ℝ), hu.eventually (by simp), hv.eventually (by simp)]
      with z hz h₁ h₂
    simp only [dampingAmbientWord, hz]
    have hd (p : List MixedLetter × List MixedLetter) (hp : p ∈ graphWordSplits w) := by
      have hlen := graphWordSplits_length hp
      exact T.hasFDerivAt_of_bilinear
        ((contDiffAt_outerExactWord (J := J) h₁ p.1 (m := 1) (by omega)).differentiableAt
          (by simp)).hasFDerivAt
        ((contDiffAt_outerExactWord (J := J) h₂ p.2 (m := 1) (by omega)).differentiableAt
          (by simp)).hasFDerivAt
    rw [(hasFDerivAt_list_sum (graphWordSplits w) hd).fderiv, list_sum_apply]
    simp only [graphWordSplits, List.map_append, List.sum_append, List.map_map]
    rw [← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun p _ ↦ ?_)
    simp only [add_apply, Function.comp_apply, dampingAmbientWord]
    exact add_comm _ _

end Product

/-- A word of letters along the tangential flows, without the evolution parameter. -/
@[expose] def OuterExactTangential (w : List MixedLetter) : Prop := ∀ j ∈ w, ∃ l : L, j = some l

/-- The restriction to the graphs of a height. -/
@[expose] def outerExactRestrict (height : ℝ × E → ℝ) (f : ℝ × E → W) (e : ℝ × E) : W :=
  f (height e, e.2)

/-- The parts of a tangential word are tangential. -/
private theorem tangential_of_mem_splits {w : List MixedLetter} (hw : OuterExactTangential w)
    {p : List MixedLetter × List MixedLetter} (hp : p ∈ graphWordSplits w) :
    OuterExactTangential p.1 ∧ OuterExactTangential p.2 := by
  induction w generalizing p with
  | nil =>
    simp only [graphWordSplits, List.mem_singleton] at hp
    subst p
    exact ⟨hw, hw⟩
  | cons j w ih =>
    have hj := hw j List.mem_cons_self
    have hw' : OuterExactTangential w := fun k hk ↦ hw k (List.mem_cons_of_mem j hk)
    have hcons {v : List MixedLetter} (hv : OuterExactTangential v) : OuterExactTangential (j :: v) :=
      fun k hk ↦ by
        rcases List.mem_cons.mp hk with rfl | h
        · exact hj
        · exact hv k h
    simp only [graphWordSplits, List.mem_append, List.mem_map] at hp
    obtain ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩ := hp
    · exact ⟨hcons (ih hw' hq).1, (ih hw' hq).2⟩
    · exact ⟨(ih hw' hq).1, hcons (ih hw' hq).2⟩

/-- One tangential derivative of the restriction to a graph. -/
private theorem restrict_letter {height : ℝ × E → ℝ} (hh : ContDiff ℝ ∞ height) {f : ℝ × E → W}
    {n : ℕ} {e : ℝ × E} (hf : ContDiffAt ℝ (n + 1 : ℕ) f (height e, e.2)) (l : L) :
    dampingAmbientWord J (outerExactRestrict height f) [some l] =ᶠ[𝓝 e]
      fun z ↦ outerExactRestrict height (dampingAmbientWord J f [some l]) z +
        dampingAmbientWord J height [some l] z •
          outerExactRestrict height (dampingAmbientWord J f [none]) z := by
  have hc : ContinuousAt (fun z : ℝ × E ↦ ((height z, z.2) : ℝ × E)) e :=
    (hh.continuous.prodMk continuous_snd).continuousAt
  filter_upwards [hc.eventually (hf.eventually (by simp))] with z hz
  have h₁ := (hz.differentiableAt (by simp)).hasFDerivAt.comp z
    (((hh.differentiable (by simp) z).hasFDerivAt).prodMk hasFDerivAt_snd)
  have h₂ : fderiv ℝ (outerExactRestrict height f) z = _ := h₁.fderiv
  simp only [dampingAmbientWord, outerExactRestrict] at h₂ ⊢
  rw [h₂]
  simp only [dampingVelocity, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_snd']
  have he (r : ℝ) (v : E) : ((r, v) : ℝ × E) = (0, v) + r • (1, 0) := by
    ext <;> simp
  refine (congrArg (fderiv ℝ f (height z, z.2)) (he (fderiv ℝ height z (0, flowVelocity J z.2 l))
    (flowVelocity J z.2 l))).trans ?_
  rw [map_add, map_smul]

/-- Section 6.3, the initial differences: the tangential words of the restriction of a function to a
graph are bounded by its words at fixed height at the point of the graph. The constant depends on
the order `n` and on a bound `H` of the tangential words of the height only. -/
theorem exists_outerExactRestrict_word_le (n : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {J : ℝ} {height : ℝ × E → ℝ}, ContDiff ℝ ∞ height → ∀ {e : ℝ × E},
      (∀ p : List MixedLetter, OuterExactTangential p → 0 < p.length → p.length ≤ n →
        ‖dampingAmbientWord J height p e‖ ≤ H) →
      ∀ {f : ℝ × E → W} {B : ℝ}, ContDiffAt ℝ n f (height e, e.2) →
      (∀ p : List MixedLetter, p.length ≤ n → ‖dampingAmbientWord J f p (height e, e.2)‖ ≤ B) →
      ∀ q : List MixedLetter, OuterExactTangential q → q.length ≤ n →
        ‖dampingAmbientWord J (outerExactRestrict height f) q e‖ ≤ C * B := by
  induction n with
  | zero =>
    refine ⟨1, le_rfl, fun {J height} _ {e} _ {f B} _ hB q _ hq ↦ ?_⟩
    obtain rfl : q = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hq)
    rw [one_mul]
    exact hB [] le_rfl
  | succ n ih =>
    obtain ⟨C, hC, hrec⟩ := ih
    refine ⟨C * (1 + 2 ^ n * H), one_le_mul_of_one_le_of_one_le hC
      (le_add_of_nonneg_right (by positivity)), ?_⟩
    intro J height hh e hheight f B hf hB q hq hlen
    have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB [] (Nat.zero_le _))
    have hCB : C * B ≤ C * (1 + 2 ^ n * H) * B := by
      refine mul_le_mul_of_nonneg_right ?_ hB₀
      exact le_mul_of_one_le_right (zero_le_one.trans hC) (le_add_of_nonneg_right (by positivity))
    have hheight' : ∀ p : List MixedLetter, OuterExactTangential p → 0 < p.length → p.length ≤ n →
        ‖dampingAmbientWord J height p e‖ ≤ H := fun p hp h₀ h₁ ↦ hheight p hp h₀ (by omega)
    rcases q.eq_nil_or_concat with rfl | ⟨q, j, rfl⟩
    · exact (hrec hh hheight' (hf.of_le (by exact_mod_cast (Nat.le_succ n)))
        (fun p hp ↦ hB p (by omega)) [] hq (Nat.zero_le _)).trans hCB
    rw [List.concat_eq_append] at hq hlen ⊢
    have hlen' : q.length ≤ n := by
      rw [List.length_append, List.length_singleton] at hlen
      omega
    have hq' : OuterExactTangential q := fun k hk ↦ hq k (List.mem_append_left _ hk)
    obtain ⟨l, rfl⟩ := hq j (List.mem_append_right _ (List.mem_singleton_self j))
    -- The innermost letter.
    let f₁ := dampingAmbientWord J f [some l]
    let f₀ := dampingAmbientWord J f [none]
    let h₁ := dampingAmbientWord J height [some l]
    have hf₁ : ContDiffAt ℝ n f₁ (height e, e.2) :=
      contDiffAt_outerExactWord hf [some l] (by simp [Nat.add_comm])
    have hf₀ : ContDiffAt ℝ n f₀ (height e, e.2) :=
      contDiffAt_outerExactWord hf [none] (by simp [Nat.add_comm])
    have hΨ : ContDiffAt ℝ n (fun z : ℝ × E ↦ ((height z, z.2) : ℝ × E)) e :=
      ((hh.prodMk contDiff_snd).of_le (by exact_mod_cast le_top)).contDiffAt
    have hr₁ : ContDiffAt ℝ n (outerExactRestrict height f₁) e :=
      ContDiffAt.comp (g := f₁) (f := fun z : ℝ × E ↦ ((height z, z.2) : ℝ × E)) e hf₁ hΨ
    have hr₀ : ContDiffAt ℝ n (outerExactRestrict height f₀) e :=
      ContDiffAt.comp (g := f₀) (f := fun z : ℝ × E ↦ ((height z, z.2) : ℝ × E)) e hf₀ hΨ
    have hh₁ : ContDiffAt ℝ n h₁ e :=
      ((contDiff_outerExactWord hh [some l]).of_le (by exact_mod_cast le_top)).contDiffAt
    let T : ℝ →L[ℝ] W →L[ℝ] W := ContinuousLinearMap.lsmul ℝ ℝ
    have hTn : ‖T‖ ≤ 1 := ContinuousLinearMap.opNorm_lsmul_le
    have hprod : ContDiffAt ℝ n (fun z ↦ T (h₁ z) (outerExactRestrict height f₀ z)) e :=
      hh₁.smul hr₀
    have hsplit : dampingAmbientWord J (outerExactRestrict height f) (q ++ [some l]) e =
        dampingAmbientWord J (outerExactRestrict height f₁) q e +
          ((graphWordSplits q).map fun p ↦ T (dampingAmbientWord J h₁ p.1 e)
            (dampingAmbientWord J (outerExactRestrict height f₀) p.2 e)).sum := by
      rw [outerExactWord_append, (outerExactWord_congr (restrict_letter hh hf l) q).self_of_nhds]
      exact ((outerExactWord_add_germ (J := J) hr₁ hprod q hlen').self_of_nhds).trans
        (congrArg (dampingAmbientWord J (outerExactRestrict height f₁) q e + ·)
          (outerExactWord_bilin_germ (J := J) T hh₁ hr₀ q hlen').self_of_nhds)
    rw [hsplit]
    have b₁ := hrec hh hheight' hf₁ (B := B) (fun p hp ↦ by
      rw [← outerExactWord_append]
      exact hB _ (by simp; omega)) q hq' hlen'
    have b₀ (p : List MixedLetter) (hp : OuterExactTangential p) (hpl : p.length ≤ n) :=
      hrec hh hheight' hf₀ (B := B) (fun p hp ↦ by
        rw [← outerExactWord_append]
        exact hB _ (by simp; omega)) p hp hpl
    have hterm (p : List MixedLetter × List MixedLetter) (hp : p ∈ graphWordSplits q) :
        ‖T (dampingAmbientWord J h₁ p.1 e) (dampingAmbientWord J (outerExactRestrict height f₀) p.2 e)‖ ≤
          H * (C * B) := by
      have hl := graphWordSplits_length hp
      obtain ⟨t₁, t₂⟩ := tangential_of_mem_splits hq' hp
      have k₁ : ‖dampingAmbientWord J h₁ p.1 e‖ ≤ H := by
        rw [← outerExactWord_append]
        refine hheight _ (fun k hk ↦ ?_) (by simp) (by simp; omega)
        rcases List.mem_append.mp hk with h | h
        · exact t₁ k h
        · exact ⟨l, List.mem_singleton.mp h⟩
      calc _ ≤ ‖T‖ * ‖dampingAmbientWord J h₁ p.1 e‖ *
            ‖dampingAmbientWord J (outerExactRestrict height f₀) p.2 e‖ := T.le_opNorm₂ _ _
        _ ≤ 1 * H * (C * B) := mul_le_mul (mul_le_mul hTn k₁ (norm_nonneg _) zero_le_one)
            (b₀ p.2 t₂ (by omega)) (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have b₂ := outerExact_norm_sum_le (graphWordSplits q) _ hterm
    have hcard : ((graphWordSplits q).length : ℝ) ≤ 2 ^ n := by
      rw [outerExact_splits_card q]
      push_cast
      exact pow_le_pow_right₀ one_le_two hlen'
    have hHC : 0 ≤ H * (C * B) := by positivity
    refine (norm_add_le _ _).trans ((add_le_add b₁
      (b₂.trans (mul_le_mul_of_nonneg_right hcard hHC))).trans_eq ?_)
    ring

end NLW
