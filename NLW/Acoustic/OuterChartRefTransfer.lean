module

public import NLW.Acoustic.OuterChartRefMap
import all NLW.Acoustic.OuterChartRefMap
import all NLW.Acoustic.OuterDampingAmbient
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Weighted bounds pass from the chart to the section

Section 6.3, for the proof of (6.9). A function with weighted derivatives bounded on a chart gives a
function on the section with bounded weighted words. The constant depends on the order and on the
size of the fast directions, not on the radius. A small factor in the derivatives of positive order
is kept.
-/

public section

open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "Phys" => ℝ × ((ℝ × ℝ) × Space)
local notation "MixedLetter" => AcousticMixedLetter
local notation "ω" => mixedWordWeight

/-- A smooth function on the chart which is bounded by `C` at `ζ`, with weighted derivatives of
positive order through `M` at most `C η`. -/
structure OuterChartRefGain (lam tau η : ℝ) (M : ℕ) (C : ℝ) (f : OuterChartPoint → ℝ)
    (ζ : OuterChartPoint) : Prop where
  smooth : ContDiff ℝ ∞ f
  value : |f ζ| ≤ C
  word : ∀ u : List (Option BootLetter), 0 < u.length → u.length ≤ M →
    outerChartRefWeight lam tau u * |outerChartWord (outerScaledLetter 1) u f ζ| ≤ C * η

theorem OuterChartRefBounded.gain {lam tau B : ℝ} {M : ℕ} {f : OuterChartPoint → ℝ} {ζ : OuterChartPoint}
    (h : OuterChartRefBounded lam tau M B f ζ) : OuterChartRefGain lam tau 1 M B f ζ :=
  ⟨h.smooth, h.value, fun u _ hu ↦ (h.word u hu).trans_eq (mul_one B).symm⟩

theorem OuterChartRefGain.nonneg {lam tau η C : ℝ} {M : ℕ} {f : OuterChartPoint → ℝ} {ζ : OuterChartPoint}
    (h : OuterChartRefGain lam tau η M C f ζ) : 0 ≤ C := (abs_nonneg _).trans h.value

/-- One derivative of a function with small derivatives. -/
theorem OuterChartRefGain.letter {lam tau η C : ℝ} {M : ℕ} {f : OuterChartPoint → ℝ} {ζ : OuterChartPoint}
    (h : OuterChartRefGain lam tau η (M + 1) C f ζ) (hl : 0 < lam) (ht : 0 < tau) (l : Option BootLetter) :
    OuterChartRefBounded lam tau M (C * η) (fun z ↦
      outerChartRefWeight lam tau [l] * inwardTraceDirectional (outerScaledLetter 1 l) f z) ζ := by
  have hd : ContDiff ℝ ∞ (inwardTraceDirectional (outerScaledLetter 1 l) f) :=
    contDiff_inwardTraceDirectional h.smooth _
  refine ⟨contDiff_const.mul hd, fun u hu ↦ ?_⟩
  have h₁ := h.word (u ++ [l]) (by simp) (by simpa using hu)
  rw [outerChartRefWeight_append, outerChartWord_append] at h₁
  rw [outerChartWord_const_mul _ hd, abs_mul, abs_of_pos (outerChartRefWeight_pos hl ht [l]), ← mul_assoc]
  exact h₁

/-- A function on the section from its first derivatives. -/
theorem OuterChartRefTame.of_letters {J lam tau η C C' : ℝ} {M : ℕ} {f : Phys → ℝ} {q : Phys}
    (hl : 0 < lam) (ht : 0 < tau) (hf : ContDiff ℝ ∞ f) (h₀ : |f q| ≤ C)
    (h : ∀ l, OuterChartRefTame J lam tau 1 M C' (fun z ↦ ω lam tau [l] * dampingAmbientWord J f [l] z) q)
    (hC : C' ≤ C * η) : OuterChartRefTame J lam tau η (M + 1) C f q := by
  refine ⟨Eventually.of_forall fun z ↦ hf.contDiffAt, h₀, fun w hw₀ hw ↦ ?_⟩
  obtain ⟨v, l, rfl⟩ := List.eq_nil_or_concat w |>.resolve_left (List.ne_nil_of_length_pos hw₀)
  rw [List.concat_eq_append] at hw ⊢
  have hv : v.length ≤ M := by simpa using hw
  have h₁ := (h l).all le_rfl v hv
  have hg : ContDiff ℝ ∞ (dampingAmbientWord J f [l]) := contDiff_outerExactWord hf [l]
  have h₂ : dampingAmbientWord J (fun z ↦ ω lam tau [l] * dampingAmbientWord J f [l] z) v q =
      ω lam tau [l] * dampingAmbientWord J (dampingAmbientWord J f [l]) v q := by
    have h₃ := outerSlowWord_affine (J := J) (A := dampingAmbientWord J f [l]) (q := q)
      (Eventually.of_forall fun _ ↦ hg.contDiffAt) (0 : ℝ) (ω lam tau [l]) v
    have e : (fun z ↦ ω lam tau [l] * dampingAmbientWord J f [l] z) =
        fun z ↦ (0 : ℝ) + dampingAmbientWord J f [l] z • ω lam tau [l] := funext fun z ↦ by
      rw [zero_add, smul_eq_mul, mul_comm]
    rw [e, h₃, ite_self, zero_add, smul_eq_mul, mul_comm]
  rw [h₂, abs_mul, abs_of_pos (mixedWordWeight_pos hl ht [l]), ← mul_assoc, ← mixedWordWeight_append,
    ← outerExactWord_append] at h₁
  exact h₁.trans hC

/-- The coefficients of the rotations are bounded with all words. -/
theorem outerChartRefCoef_tame {J lam tau : ℝ} {M : ℕ} {e : Fin 2 → Space} {z : Phys} (hJ : 1 ≤ J)
    (hl : 0 < lam) (hl₁ : lam ≤ 1) (ht : 0 < tau) (ht₁ : tau ≤ 1) (he : ∀ v, ‖e v‖ ≤ 1) (hz : ‖z.2.2‖ ≤ 1)
    (j : Fin 3) (v : Fin 2) :
    OuterChartRefTame J lam tau 1 M 1 (fun z : Phys ↦ outerChartRefCoef e j v z.2.2) z := by
  let T : Space →L[ℝ] ℝ := (innerSL ℝ (e v)).comp (rotCLM j)
  have hT : ‖T‖ ≤ 1 := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have h₁ : ‖rotCLM j‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul, rotCLM_apply]
      exact norm_rotation_le j x
    rw [innerSL_apply_norm]
    exact (mul_le_mul (he v) h₁ (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hTz : ‖T‖ * ‖z.2.2‖ ≤ 1 := (mul_le_mul hT hz (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  refine ⟨Eventually.of_forall fun z ↦ (T.contDiff.comp contDiff_snd.snd).contDiffAt,
    (T.le_opNorm z.2.2).trans hTz, fun w hw₀ _ ↦ ?_⟩
  have h₁ := outerChartRef_linear_word hJ T w z
  rw [ite_eq_right (List.ne_nil_of_length_pos hw₀)] at h₁
  rw [one_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) (mixedWordWeight_le_one hl ht hl₁ ht₁ w)).trans (h₁.trans ?_)
  have hJ₀ : 0 < J := zero_lt_one.trans_le hJ
  exact (mul_le_of_le_one_left (by positivity) (inv_le_one_of_one_le₀ hJ)).trans hTz

/-- The first derivatives on the section, when bounds pass from the chart in one order less. -/
private theorem letters_map {M : ℕ} {C K : ℝ} (hK : 1 ≤ K) {ε J lam tau B : ℝ} {e : Fin 2 → Space}
    {F : OuterFrame} {f : OuterChartPoint → ℝ} {z : Phys} (hε : ε ≠ 0) (hJ : 1 ≤ J) (hl : 0 < lam)
    (hl₁ : lam ≤ 1) (ht : 0 < tau) (ht₁ : tau ≤ 1) (he : ∀ v, ‖e v‖ ≤ 1)
    (hF : ∀ v j, |outerCoeff (F.Y ε v) j| ≤ C) (hz : ‖z.2.2‖ ≤ 1)
    (hmap : ∀ {g : OuterChartPoint → ℝ} {B : ℝ}, OuterChartRefBounded lam tau M B g
      (outerChartRefMap ε (ε * J) e F z) → OuterChartRefTame J lam tau 1 M (K * B)
        (fun z ↦ g (outerChartRefMap ε (ε * J) e F z)) z)
    (hf : ContDiff ℝ ∞ f) (h : ∀ l, OuterChartRefBounded lam tau M B (fun z ↦
      outerChartRefWeight lam tau [l] * inwardTraceDirectional (outerScaledLetter 1 l) f z)
        (outerChartRefMap ε (ε * J) e F z)) (l : MixedLetter) :
    OuterChartRefTame J lam tau 1 M ((1 + 8 * (2 ^ M * |C|)) * (K * B)) (fun z ↦ ω lam tau [l] *
      dampingAmbientWord J (fun z ↦ f (outerChartRefMap ε (ε * J) e F z)) [l] z) z := by
  have hJ₀ : J ≠ 0 := (zero_lt_one.trans_le hJ).ne'
  have hB : 0 ≤ B := (h none).nonneg
  have hC : 0 ≤ C := (abs_nonneg _).trans (hF 0 (Sum.inl 0))
  have hKB : 0 ≤ K * B := mul_nonneg (zero_le_one.trans hK) hB
  have hbig : K * B ≤ (1 + 8 * (2 ^ M * |C|)) * (K * B) :=
    le_mul_of_one_le_left hKB (le_add_of_nonneg_right (by positivity))
  have hlet (z : Phys) := outerChartRef_letter (J := J) (e := e) (F := F) hε hJ₀ hf z
  have w₁ : ω lam tau [none] = outerChartRefWeight lam tau [none] := rfl
  rcases l with _ | (i | j)
  · refine ((hmap (h none)).mono zero_le_one hbig).congr (Eventually.of_forall fun z ↦ ?_)
    exact congrArg (ω lam tau [none] * ·) (hlet z).1
  · refine ((hmap (h (some (.inl i)))).mono zero_le_one hbig).congr (Eventually.of_forall fun z ↦ ?_)
    exact congrArg (lam * 1 * ·) ((hlet z).2.1 i)
  · -- The fields `ε ∇_ω` in the letters of the chart.
    have hdir (v : Fin 2) : OuterChartRefBounded lam tau M (4 * (C * B)) (fun z ↦ lam * outerDir (F.Y ε v) f z)
        (outerChartRefMap ε (ε * J) e F z) := by
      have h₁ := OuterChartRefBounded.sum Finset.univ hl ht fun j : BootLetter ↦
        ((h (some j)).const_mul (outerCoeff (F.Y ε v) j)).mono (mul_le_mul_of_nonneg_right (hF v j) hB)
      have h₂ : ((Finset.univ : Finset BootLetter).card : ℝ) = 4 := by
        rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
        norm_num
      rw [h₂] at h₁
      have e : (fun z ↦ lam * outerDir (F.Y ε v) f z) = fun z ↦ ∑ j, outerCoeff (F.Y ε v) j *
          (outerChartRefWeight lam tau [some j] * inwardTraceDirectional (outerScaledLetter 1 (some j)) f z) := by
        funext z
        rw [outerDir_eq_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change _ = outerCoeff (F.Y ε v) j * (lam * 1 * outerChartSpace j f z)
        ring
      rw [e]
      exact h₁
    have h₃ := OuterChartRefTame.sum Finset.univ zero_le_one hl ht fun (v : Fin 2) _ ↦
      (outerChartRefCoef_tame (M := M) hJ hl hl₁ ht ht₁ he hz j v).mul (hmap (hdir v)) hl ht zero_le_one le_rfl
    refine (h₃.mono zero_le_one ?_).congr (Eventually.of_forall fun z ↦ ?_)
    · rw [Finset.card_univ, Fintype.card_fin, abs_of_nonneg hC]
      push_cast
      linarith only [hKB]
    · change lam * 1 * dampingAmbientWord J _ [some (.inr j)] z = _
      rw [(hlet z).2.2 j, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      ring

/-- Section 6.3, for the proof of (6.9): weighted bounds pass from a chart to the section. The
constant depends on the order `M` and on the bound `C` of the fast directions only.
-/
theorem exists_outerChartRefTame_map (M : ℕ) (C : ℝ) : ∃ K ≥ (1 : ℝ), ∀ {ε J lam tau : ℝ} {e : Fin 2 → Space}
    {F : OuterFrame} {z : Phys}, ε ≠ 0 → 1 ≤ J → 0 < lam → lam ≤ 1 → 0 < tau → tau ≤ 1 → (∀ v, ‖e v‖ ≤ 1) →
    (∀ v j, |outerCoeff (F.Y ε v) j| ≤ C) → ‖z.2.2‖ ≤ 1 →
    (∀ {f : OuterChartPoint → ℝ} {B : ℝ}, OuterChartRefBounded lam tau M B f (outerChartRefMap ε (ε * J) e F z) →
      OuterChartRefTame J lam tau 1 M (K * B) (fun z ↦ f (outerChartRefMap ε (ε * J) e F z)) z) ∧
    ∀ {f : OuterChartPoint → ℝ} {B η : ℝ}, 0 ≤ η →
      OuterChartRefGain lam tau η M B f (outerChartRefMap ε (ε * J) e F z) →
      OuterChartRefTame J lam tau η M (K * B) (fun z ↦ f (outerChartRefMap ε (ε * J) e F z)) z := by
  induction M with
  | zero =>
    refine ⟨1, le_rfl, ?_⟩
    intro ε J lam tau e F z _ _ _ _ _ _ _ _ _
    refine ⟨fun h ↦ ?_, fun _ h ↦ ?_⟩
    · refine ⟨Eventually.of_forall fun z ↦ (h.smooth.comp (outerChartRefMap _ _ e F).contDiff).contDiffAt, ?_,
        fun w hw₀ hw ↦ absurd hw₀ (by omega)⟩
      rw [one_mul]
      exact h.value
    · refine ⟨Eventually.of_forall fun z ↦ (h.smooth.comp (outerChartRefMap _ _ e F).contDiff).contDiffAt, ?_,
        fun w hw₀ hw ↦ absurd hw₀ (by omega)⟩
      rw [one_mul]
      exact h.value
  | succ M ih =>
    obtain ⟨K, hK, ih⟩ := ih
    have hc : 1 ≤ 1 + 8 * (2 ^ M * |C|) := le_add_of_nonneg_right (by positivity)
    have hK' : 1 ≤ (1 + 8 * (2 ^ M * |C|)) * K := one_le_mul_of_one_le_of_one_le hc hK
    refine ⟨(1 + 8 * (2 ^ M * |C|)) * K, hK', ?_⟩
    intro ε J lam tau e F z hε hJ hl hl₁ ht ht₁ he hF hz
    have ih' {g : OuterChartPoint → ℝ} {B : ℝ} (h : OuterChartRefBounded lam tau M B g
        (outerChartRefMap ε (ε * J) e F z)) : OuterChartRefTame J lam tau 1 M (K * B)
          (fun z ↦ g (outerChartRefMap ε (ε * J) e F z)) z :=
      (ih (F := F) (e := e) (z := z) hε hJ hl hl₁ ht ht₁ he hF hz).1 h
    have main {f : OuterChartPoint → ℝ} {B η : ℝ} (hη : 0 ≤ η)
        (h : OuterChartRefGain lam tau η (M + 1) B f (outerChartRefMap ε (ε * J) e F z)) :
        OuterChartRefTame J lam tau η (M + 1) ((1 + 8 * (2 ^ M * |C|)) * K * B)
          (fun z ↦ f (outerChartRefMap ε (ε * J) e F z)) z := by
      refine OuterChartRefTame.of_letters hl ht (h.smooth.comp (outerChartRefMap _ _ e F).contDiff)
        (h.value.trans (le_mul_of_one_le_left h.nonneg hK'))
        (letters_map hK hε hJ hl hl₁ ht ht₁ he hF hz ih' h.smooth fun l ↦ h.letter hl ht l) (le_of_eq ?_)
      ring
    exact ⟨fun h ↦ main zero_le_one h.gain, fun hη h ↦ main hη h⟩

end NLW
