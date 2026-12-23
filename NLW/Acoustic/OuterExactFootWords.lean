module

public import NLW.Acoustic.OuterExactGerm
public import NLW.Acoustic.OuterExactTwoJet
public import NLW.Acoustic.OuterSlowRetract
import all NLW.Acoustic.OuterExactGerm
import all NLW.Acoustic.OuterExactWords
import all NLW.Acoustic.OuterDampingAmbient
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Words of functions read at the foot of a point of the section

Section 6.2. A function of the height, the angles and the direction is read on the moving graphs, at
the retraction of the direction to a cap. Its words of derivatives on the lifted slab, in the
evolution parameter, the angles and the rotations divided by `J`, are bounded by its words at fixed
height at the foot of the point. The constant is a power of the bound of the words of the height,
and does not depend on `J`.

The results summarized here hold under the hypotheses of `exists_outerExactRestrict_allWord_le`
and `exists_outerExactFoot_word_le`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "MixedLetter" => AcousticMixedLetter
local notation "L" => ShiftedAcousticTangentialLetter
local notation "Phys" => AcousticPhysicalSectionPoint

variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- One derivative in the evolution parameter of the restriction to the graphs. -/
private theorem restrict_time {J : ℝ} {height : ℝ × E → ℝ} (hh : ContDiff ℝ ∞ height)
    {f : ℝ × E → W} {n : ℕ} {e : ℝ × E} (hf : ContDiffAt ℝ (n + 1 : ℕ) f (height e, e.2)) :
    dampingAmbientWord J (outerExactRestrict height f) [none] =ᶠ[𝓝 e]
      fun z ↦ dampingAmbientWord J height [none] z •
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
  have he (r : ℝ) : ((r, 0) : ℝ × E) = r • (1, 0) := by
    ext <;> simp
  exact (congrArg (fderiv ℝ f (height z, z.2)) (he _)).trans (map_smul _ _ _)

/-- The words of a product of a scalar and a vector at a point. -/
private theorem norm_word_smul_le {J : ℝ} {u : ℝ × E → ℝ} {v : ℝ × E → W} {n : ℕ} {e : ℝ × E}
    (hu : ContDiffAt ℝ n u e) (hv : ContDiffAt ℝ n v e) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hua : ∀ p : List MixedLetter, p.length ≤ n → ‖dampingAmbientWord J u p e‖ ≤ a)
    (hvb : ∀ p : List MixedLetter, p.length ≤ n → ‖dampingAmbientWord J v p e‖ ≤ b)
    (w : List MixedLetter) (hw : w.length ≤ n) :
    ‖dampingAmbientWord J (fun z ↦ u z • v z) w e‖ ≤ 2 ^ n * (a * b) := by
  let T : ℝ →L[ℝ] W →L[ℝ] W := ContinuousLinearMap.lsmul ℝ ℝ
  have hTn : ‖T‖ ≤ 1 := ContinuousLinearMap.opNorm_lsmul_le
  have h : dampingAmbientWord J (fun z ↦ u z • v z) w e = _ :=
    (outerExactWord_bilin_germ (J := J) T hu hv w hw).self_of_nhds
  rw [h]
  have hcard : ((graphWordSplits w).length : ℝ) ≤ 2 ^ n := by
    rw [outerExact_splits_card w]
    push_cast
    exact pow_le_pow_right₀ one_le_two hw
  refine (outerExact_norm_sum_le (graphWordSplits w) _ (K := a * b) fun p hp ↦ ?_).trans
    (mul_le_mul_of_nonneg_right hcard (mul_nonneg ha hb))
  have hl := graphWordSplits_length hp
  calc _ ≤ ‖T‖ * ‖dampingAmbientWord J u p.1 e‖ * ‖dampingAmbientWord J v p.2 e‖ := T.le_opNorm₂ _ _
    _ ≤ 1 * a * b := mul_le_mul (mul_le_mul hTn (hua _ (by omega)) (norm_nonneg _) zero_le_one)
        (hvb _ (by omega)) (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- Section 6.2: the words of the restriction of a function to the graphs, in the evolution
parameter as well, are bounded by its words at fixed height at the point of the graph. The bound is
a power of the bound `H ≥ 1` of the words of the height. -/
theorem exists_outerExactRestrict_allWord_le (n : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {J H : ℝ} {height : ℝ × E → ℝ}, 1 ≤ H → ContDiff ℝ ∞ height →
      ∀ {e : ℝ × E}, (∀ p : List MixedLetter, 0 < p.length → p.length ≤ n →
        ‖dampingAmbientWord J height p e‖ ≤ H) →
      ∀ {f : ℝ × E → W} {B : ℝ}, ContDiffAt ℝ n f (height e, e.2) →
      (∀ p : List MixedLetter, p.length ≤ n → ‖dampingAmbientWord J f p (height e, e.2)‖ ≤ B) →
      ∀ q : List MixedLetter, q.length ≤ n →
        ‖dampingAmbientWord J (outerExactRestrict height f) q e‖ ≤ K * H ^ n * B := by
  induction n with
  | zero =>
    refine ⟨1, le_rfl, fun {J H height} _ _ {e} _ {f B} _ hB q hq ↦ ?_⟩
    obtain rfl : q = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hq)
    rw [pow_zero, one_mul, one_mul]
    exact hB [] le_rfl
  | succ n ih =>
    obtain ⟨K, hK, hrec⟩ := ih
    refine ⟨K * (1 + 2 ^ n), one_le_mul_of_one_le_of_one_le hK
      (le_add_of_nonneg_right (by positivity)), ?_⟩
    intro J H height hH hh e hheight f B hf hB q hlen
    have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB [] (Nat.zero_le _))
    have hK₀ : 0 ≤ K := zero_le_one.trans hK
    have hH₀ : 0 ≤ H := zero_le_one.trans hH
    let c := K * H ^ n * B
    have hc : 0 ≤ c := by positivity
    have hcH : c ≤ c * H := le_mul_of_one_le_right hc hH
    have hfin : c + 2 ^ n * (H * c) ≤ K * (1 + 2 ^ n) * H ^ (n + 1) * B := by
      have h : K * (1 + 2 ^ n) * H ^ (n + 1) * B = c * H + 2 ^ n * (H * c) := by
        simp only [c]
        ring
      rw [h]
      linarith only [hcH]
    have hpart : 0 ≤ 2 ^ n * (H * c) := by positivity
    have hheight' : ∀ p : List MixedLetter, 0 < p.length → p.length ≤ n →
        ‖dampingAmbientWord J height p e‖ ≤ H := fun p h₀ h₁ ↦ hheight p h₀ (by omega)
    rcases q.eq_nil_or_concat with rfl | ⟨q, j, rfl⟩
    · exact (hrec hH hh hheight' (hf.of_le (by exact_mod_cast (Nat.le_succ n)))
        (fun p hp ↦ hB p (by omega)) [] (Nat.zero_le _)).trans (by linarith only [hfin, hpart])
    rw [List.concat_eq_append] at hlen ⊢
    have hlen' : q.length ≤ n := by
      rw [List.length_append, List.length_singleton] at hlen
      omega
    have hΨ : ContDiffAt ℝ n (fun z : ℝ × E ↦ ((height z, z.2) : ℝ × E)) e :=
      ((hh.prodMk contDiff_snd).of_le (by exact_mod_cast le_top)).contDiffAt
    -- The part with the derivative in the height.
    let f₀ := dampingAmbientWord J f [none]
    let h₁ := dampingAmbientWord J height [j]
    have hf₀ : ContDiffAt ℝ n f₀ (height e, e.2) :=
      contDiffAt_outerExactWord hf [none] (by simp [Nat.add_comm])
    have hr₀ : ContDiffAt ℝ n (outerExactRestrict height f₀) e :=
      ContDiffAt.comp (g := f₀) (f := fun z : ℝ × E ↦ ((height z, z.2) : ℝ × E)) e hf₀ hΨ
    have hh₁ : ContDiffAt ℝ n h₁ e :=
      ((contDiff_outerExactWord hh [j]).of_le (by exact_mod_cast le_top)).contDiffAt
    have b₀ (p : List MixedLetter) (hpl : p.length ≤ n) :
        ‖dampingAmbientWord J (outerExactRestrict height f₀) p e‖ ≤ c :=
      hrec hH hh hheight' hf₀ (B := B) (fun p hp ↦ by
        rw [← outerExactWord_append]
        exact hB _ (by simp; omega)) p hpl
    have hprod := norm_word_smul_le hh₁ hr₀ hH₀ hc (fun p hp ↦ by
      rw [← outerExactWord_append]
      exact hheight _ (by simp) (by simp; omega)) b₀ q hlen'
    cases j with
    | none =>
      rw [outerExactWord_append, (outerExactWord_congr (restrict_time hh hf) q).self_of_nhds]
      exact hprod.trans (by linarith only [hfin, hc])
    | some l =>
      let f₁ := dampingAmbientWord J f [some l]
      have hf₁ : ContDiffAt ℝ n f₁ (height e, e.2) :=
        contDiffAt_outerExactWord hf [some l] (by simp [Nat.add_comm])
      have hr₁ : ContDiffAt ℝ n (outerExactRestrict height f₁) e :=
        ContDiffAt.comp (g := f₁) (f := fun z : ℝ × E ↦ ((height z, z.2) : ℝ × E)) e hf₁ hΨ
      have b₁ : ‖dampingAmbientWord J (outerExactRestrict height f₁) q e‖ ≤ c :=
        hrec hH hh hheight' hf₁ (B := B) (fun p hp ↦ by
          rw [← outerExactWord_append]
          exact hB _ (by simp; omega)) q hlen'
      rw [outerExactWord_append, (outerExactWord_congr (restrict_letter hh hf l) q).self_of_nhds]
      have hsum := (outerExactWord_add_germ (J := J) hr₁ (hh₁.smul hr₀) q hlen').self_of_nhds
      refine (congrArg norm hsum).trans_le ((norm_add_le _ _).trans ((add_le_add b₁ hprod).trans hfin))

/-- Section 6.2: the words of a smooth function of the height, the angles and the direction, read at
the foot of a point through a retraction to a cap, are bounded by its words at fixed height at the
foot. The constant depends on the retraction and the order. -/
theorem exists_outerExactFoot_word_le {ρ : Space → UnitSphere}
    (hρ : ContDiff ℝ ∞ (fun y ↦ (ρ y : Space))) (n : ℕ) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {J H B : ℝ} {height f : Phys → ℝ}, 1 ≤ J → 1 ≤ H → ContDiff ℝ ∞ height →
      ContDiff ℝ ∞ f → ∀ (t : ℝ) (θ : ℝ × ℝ) (y : UnitSphere),
      (∀ p : List MixedLetter, 0 < p.length → p.length ≤ n →
        ‖dampingAmbientWord J height p (t, (θ, (ρ (y : Space) : Space)))‖ ≤ H) →
      (∀ p : List MixedLetter, p.length ≤ n →
        ‖dampingAmbientWord J f p (outerExactFoot height ρ (t, (θ, (y : Space))))‖ ≤ B) →
      ∀ q : List MixedLetter, q.length ≤ n →
        ‖dampingAmbientWord J (fun e ↦ f (outerExactFoot height ρ e)) q (t, (θ, (y : Space)))‖ ≤
          K * H ^ n * B := by
  obtain ⟨K₁, hK₁, h₁⟩ := exists_outerExactRestrict_allWord_le (W := ℝ) n
  obtain ⟨K₂, hK₂, h₂⟩ := exists_outerSlowWord_retract hρ n
  refine ⟨K₂ * K₁, one_le_mul_of_one_le_of_one_le hK₂ hK₁, ?_⟩
  intro J H B height f hJ hH hh hf t θ y hheight hB q hq
  have hω (w : List MixedLetter) : mixedWordWeight 1 1 w = 1 := by
    induction w with
    | nil => rfl
    | cons j w ih => cases j <;> simp [mixedWordWeight, ih]
  have hg : ContDiff ℝ ∞ (outerExactRestrict height f) := hf.comp (hh.prodMk contDiff_snd)
  have h := h₂ (lam := 1) (tau := 1) (a := K₁ * H ^ n * B) hJ one_pos le_rfl one_pos le_rfl hg t θ y
    (fun w hw ↦ by
      rw [hω, one_mul]
      exact h₁ hH hh hheight ((hf.of_le (by exact_mod_cast le_top)).contDiffAt) hB w hw) q hq
  rw [hω, one_mul] at h
  exact h.trans_eq (by ring)

end NLW
