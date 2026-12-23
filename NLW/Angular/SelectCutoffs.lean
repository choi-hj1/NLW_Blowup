module

public import NLW.Angular.LocalCutoffs

import NLW.Angular.PacketBump
import NLW.Angular.Radii
import NLW.Angular.Thin
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # A finite family of cutoffs for selecting a thin transition region -/

public section

open MeasureTheory Set
open scoped BigOperators ContDiff

namespace NLW

private theorem hasCompactSupport_packet_template {f : Space → ℝ} {R : ℝ}
    (hf : ∀ x, R ≤ ‖x‖ → f x = 0) : HasCompactSupport f := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space) R)
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact le_of_not_gt fun h => hx (hf x h.le)

private theorem exists_packet_template_derivative_bound {M : ℕ}
    {lam χ η : Fin M → Space → ℝ}
    (hsmooth : ∀ i, ContDiff ℝ ∞ (lam i) ∧ ContDiff ℝ ∞ (χ i) ∧ ContDiff ℝ ∞ (η i))
    (hsupport : ∀ i, HasCompactSupport (lam i) ∧ HasCompactSupport (χ i) ∧ HasCompactSupport (η i))
    (m : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i k, k ≤ m → ∀ x : Space,
      ‖iteratedFDeriv ℝ k (lam i) x‖ ≤ B ∧
      ‖iteratedFDeriv ℝ k (χ i) x‖ ≤ B ∧ ‖iteratedFDeriv ℝ k (η i) x‖ ≤ B := by
  choose L hL hLam using fun i => (hsupport i).1.exists_bound_iteratedFDeriv (hsmooth i).1 m
  choose X hX hChi using fun i => (hsupport i).2.1.exists_bound_iteratedFDeriv (hsmooth i).2.1 m
  choose E hE hEta using fun i => (hsupport i).2.2.exists_bound_iteratedFDeriv (hsmooth i).2.2 m
  let B := ∑ i : Fin M, (L i + X i + E i)
  have hAdd (i : Fin M) : 0 ≤ L i + X i + E i := add_nonneg (add_nonneg (hL i) (hX i)) (hE i)
  refine ⟨B, Finset.sum_nonneg (fun i _ => hAdd i), fun i k hk x => ?_⟩
  have hBi : L i + X i + E i ≤ B :=
    Finset.single_le_sum (fun j _ => hAdd j) (Finset.mem_univ i)
  exact ⟨(hLam i k hk x).trans (by linarith only [hBi, hX i, hE i]),
    (hChi i k hk x).trans (by linarith only [hBi, hL i, hE i]),
    (hEta i k hk x).trans (by linarith only [hBi, hL i, hX i])⟩

private theorem integral_le_sphereProb_real_of_cutoff {f : UnitSphere → ℝ} {T : Set UnitSphere}
    (hf : Continuous f) (hT : MeasurableSet T) (hunit : ∀ x, f x ∈ Icc (0 : ℝ) 1)
    (hzero : ∀ x ∉ T, f x = 0) :
    (∫ x, f x ∂sphereProb) ≤ sphereProb.real T := by
  have hi : Integrable f sphereProb := (integrable_const (1 : ℝ)).mono'
    hf.aestronglyMeasurable (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hunit x).1]
      exact (hunit x).2)
  rw [← integral_indicator_one hT]
  apply integral_mono hi ((integrable_const (1 : ℝ)).indicator hT)
  intro x
  by_cases hx : x ∈ T
  · simpa only [indicator_of_mem hx] using (hunit x).2
  · simp only [indicator_of_notMem hx, hzero x hx, le_refl]

/-- A finite family of smooth compactly supported templates, fixed at unit
scale, gives a packet cutoff with thin transition at every center and radius.
All derivatives through any fixed order are uniformly bounded on the templates. -/
theorem exists_packet_cutoff_templates {M : ℕ} (hM : 0 < M) :
    ∃ lam χ η : Fin M → Space → ℝ,
      (∀ i, ContDiff ℝ ∞ (lam i) ∧ ContDiff ℝ ∞ (χ i) ∧ ContDiff ℝ ∞ (η i)) ∧
      (∀ i, HasCompactSupport (lam i) ∧ HasCompactSupport (χ i) ∧ HasCompactSupport (η i)) ∧
      (∀ m : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ i k, k ≤ m → ∀ x : Space,
        ‖iteratedFDeriv ℝ k (lam i) x‖ ≤ B ∧
        ‖iteratedFDeriv ℝ k (χ i) x‖ ≤ B ∧ ‖iteratedFDeriv ℝ k (η i) x‖ ≤ B) ∧
      ∀ r : ℝ, 0 < r → ∀ q : UnitSphere, ∃ i : Fin M,
        PacketCutoffs M r q (packetAt r q (lam i)) (packetAt r q (χ i)) (packetAt r q (η i)) := by
  obtain ⟨l, m, n, p, horder, hsep⟩ := exists_thin_annulus_radii M
  have hl (i : Fin M) : 0 < l i := (by norm_num : (0 : ℝ) < 1 / 20).trans (horder i).1
  choose lam χ η hsmooth hunit _ hlam₁ hlam₀ hchi₁ hchi₀ heta₁ heta₀ using
    fun i => exists_packet_cutoffs (hl i) (horder i).2.1 (horder i).2.2.1 (horder i).2.2.2.1
  have hsupport (i : Fin M) :
      HasCompactSupport (lam i) ∧ HasCompactSupport (χ i) ∧ HasCompactSupport (η i) :=
    ⟨hasCompactSupport_packet_template (hlam₀ i),
      hasCompactSupport_packet_template (fun x hx => hchi₀ i x (Or.inr hx)),
      hasCompactSupport_packet_template (heta₀ i)⟩
  refine ⟨lam, χ, η, hsmooth, hsupport, exists_packet_template_derivative_bound hsmooth hsupport, ?_⟩
  intro r hr q
  have hEnds (i : Fin M) : 0 < l i * r ∧ l i * r < p i * r ∧ p i * r < r :=
    ⟨mul_pos (hl i) hr,
      mul_lt_mul_of_pos_right ((horder i).2.1.trans
        ((horder i).2.2.1.trans (horder i).2.2.2.1)) hr,
      mul_lt_of_lt_one_left hr ((horder i).2.2.2.2.trans (by norm_num))⟩
  obtain ⟨i, hi⟩ := exists_mul_measureReal_annulus_le_ball sphereProb q hM hEnds
    (fun {i j} hij => mul_le_mul_of_nonneg_right (hsep i j hij) hr.le)
  let T : Set UnitSphere := {x | l i * r < dist x q ∧ dist x q < p i * r}
  have hdist : Continuous (fun x : UnitSphere => dist x q) := continuous_id.dist continuous_const
  have hT : MeasurableSet T :=
    ((isOpen_lt continuous_const hdist).inter (isOpen_lt hdist continuous_const)).measurableSet
  have hlocal := localPacketCutoffs_packetAt hr q (horder i).1 (horder i).2.1 (horder i).2.2.1
    (horder i).2.2.2.1 (horder i).2.2.2.2 (hsmooth i) (hunit i)
    (hlam₁ i) (hlam₀ i) (hchi₁ i) (hchi₀ i) (heta₁ i) (heta₀ i)
  let f := fun x : UnitSphere => packetAt r q (χ i) (x : Space)
  have hrescale : Continuous (fun x : UnitSphere => r⁻¹ • ((x : Space) - (q : Space))) := by
    exact (continuous_const (y := r⁻¹)).smul
      (continuous_subtypeVal.sub (continuous_const (y := (q : Space))))
  have hf : Continuous f := (hsmooth i).2.1.continuous.comp hrescale
  have hfunit (x : UnitSphere) : f x ∈ Icc (0 : ℝ) 1 := (hunit i _).2.1
  have hfzero (x : UnitSphere) (hx : x ∉ T) : f x = 0 := by
    have hnorm : ‖r⁻¹ • ((x : Space) - (q : Space))‖ = dist x q / r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hr.le), div_eq_inv_mul]
      rfl
    change χ i (r⁻¹ • ((x : Space) - (q : Space))) = 0
    apply hchi₀ i
    rw [hnorm]
    change ¬(l i * r < dist x q ∧ dist x q < p i * r) at hx
    by_cases hlx : l i * r < dist x q
    · exact Or.inr ((le_div_iff₀ hr).mpr (le_of_not_gt (fun hu => hx ⟨hlx, hu⟩)))
    · exact Or.inl ((div_le_iff₀ hr).mpr (le_of_not_gt hlx))
  refine ⟨i, ⟨hlocal, ?_⟩⟩
  exact (mul_le_mul_of_nonneg_left (integral_le_sphereProb_real_of_cutoff hf hT hfunit hfzero)
    (Nat.cast_nonneg M)).trans hi

end NLW
