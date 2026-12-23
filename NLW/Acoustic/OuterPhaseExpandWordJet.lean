module

public import NLW.Acoustic.OuterPhaseWords
public import NLW.Acoustic.OuterDampingAmbient
public import NLW.Acoustic.OuterDampingSecondJet
public import NLW.Acoustic.SeedTaperCoreResidual
import all NLW.Acoustic.FiniteFlowCharts
import all NLW.Acoustic.FiniteNonlinearTrace
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.OuterPhaseRotation
import NLW.Acoustic.OuterPhaseExpandTerm
import NLW.Acoustic.OuterPhaseExpandTwo
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Differences of profiles from their mixed words

Theorem 2 (Section 6.4). The differences of the exact phase and of its comparisons (Corollary 6.4)
are bounded by a high power of `ε` for the derivatives in the height, in the two angles and along
the three rotations divided by `J`. On an orbit of the clock two derivatives lose at most `ε⁻²`. -/

public section

noncomputable section

open Filter Set
open scoped BigOperators ContDiff InnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Profile" => ℝ × ℝ × Space
local notation "Phys" => ℝ × (ℝ × ℝ) × Space
local notation "MixedLetter" => AcousticMixedLetter

/-- The linear part of the velocity of a letter. -/
private def letterLinear (J : ℝ) : MixedLetter → Phys →L[ℝ] Phys
  | none => 0
  | some (.inl _) => 0
  | some (.inr i) => (0 : Phys →L[ℝ] ℝ).prod ((0 : Phys →L[ℝ] Angles).prod
      (J⁻¹ • (rot i).comp ((ContinuousLinearMap.snd ℝ Angles Space).comp
        (ContinuousLinearMap.snd ℝ ℝ (Angles × Space)))))

private theorem velocity_rot (J : ℝ) (i : Fin 3) (q : Phys) :
    dampingVelocity J (some (.inr i)) q = (0, (0, J⁻¹ • rot i q.2.2)) := rfl

private theorem hasFDerivAt_velocity (J : ℝ) (j : MixedLetter) (q : Phys) :
    HasFDerivAt (dampingVelocity J j) (letterLinear J j) q := by
  rcases j with _ | i | i
  · exact hasFDerivAt_const (𝕜 := ℝ) ((1, 0) : Phys) q
  · exact hasFDerivAt_const (𝕜 := ℝ) ((0, (tracePhaseVelocity i, 0)) : Phys) q
  · have h : dampingVelocity J (some (.inr i)) = letterLinear J (some (.inr i)) :=
      funext fun q ↦ velocity_rot J i q
    rw [h]
    exact (letterLinear J (some (.inr i))).hasFDerivAt

variable {J ε κ : ℝ} {E : Phys → ℝ} {p : Phys}

private theorem word_one (j : MixedLetter) :
    dampingAmbientWord J E [j] p = fderiv ℝ E p (dampingVelocity J j p) := rfl

private theorem word_two (hE : ContDiffAt ℝ 2 E p) (j j' : MixedLetter) :
    dampingAmbientWord J E [j, j'] p =
      fderiv ℝ (fderiv ℝ E) p (dampingVelocity J j p) (dampingVelocity J j' p) +
        fderiv ℝ E p (letterLinear J j' (dampingVelocity J j p)) := by
  have h := (OuterPhaseExpandTwo.diff_fderiv hE).hasFDerivAt.clm_apply (hasFDerivAt_velocity J j' p)
  change fderiv ℝ (fun q ↦ fderiv ℝ E q (dampingVelocity J j' q)) p (dampingVelocity J j p) = _
  rw [h.fderiv]
  exact add_comm _ _

private theorem slice_contDiffAt {m : ℕ∞ω} {H : Profile → ℝ} {x : Space} (hH : ContDiffAt ℝ m H (0, κ, x)) :
    ContDiffAt ℝ m (fun x ↦ H (0, κ, x)) x := by
  have h : ContDiffAt ℝ m (fun x : Space ↦ ((0, κ, x) : Profile)) x :=
    contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id)
  exact ContDiffAt.comp (g := H) (f := fun x : Space ↦ ((0, κ, x) : Profile)) x hH h

private theorem slice_differentiableAt {H : Profile → ℝ} {x : Space} (hH : DifferentiableAt ℝ H (0, κ, x)) :
    DifferentiableAt ℝ (fun x ↦ H (0, κ, x)) x := by
  have h : DifferentiableAt ℝ (fun x : Space ↦ ((0, κ, x) : Profile)) x := by fun_prop
  exact DifferentiableAt.comp (g := H) (f := fun x : Space ↦ ((0, κ, x) : Profile)) x hH h

/-- The linear part of the orbit chart. -/
private def orbitLinear (ε : ℝ) (Ω : Angles) : Profile →L[ℝ] Phys :=
  ((ContinuousLinearMap.fst ℝ ℝ Space).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))).prod
    (((ContinuousLinearMap.fst ℝ ℝ (ℝ × Space)).smulRight (ε⁻¹ • Ω)).prod
      ((ContinuousLinearMap.snd ℝ ℝ Space).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × Space))))

private theorem orbit_eq (ε : ℝ) (Ω θ : Angles) (q : Profile) :
    orbitLinear ε Ω q + (0, (θ, 0)) = dampingOrbit ε Ω θ q :=
  Prod.ext (add_zero _) (Prod.ext rfl (add_zero _))

/-- **Descriptions without waves from mixed words.** Let `E` be a function of the height, of the
angles and of the position which is twice differentiable at `(κ, θ, n)`, and let its mixed words of
the lengths one and two there, in the height, in the two angles and along the three rotations
divided by `J`, be at most `σ`. If `0 < ε ≤ 1`, the components of `Ω` are at most `ω₀` and
`12 (1 + ω₀)² σ ≤ ε² η`, then on the orbit of the clock through `θ` the function has at `(κ, n)` the
description without waves, with zero radial part and with the error `η`. -/
theorem outerPhaseLeading_of_mixed {ι : Type*} (w : ι → OuterPhaseWave) {Ω θ : Angles} {n : UnitSphere}
    {σ η ω₀ : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hΩ₁ : |Ω.1| ≤ ω₀) (hΩ₂ : |Ω.2| ≤ ω₀)
    (hE : ContDiffAt ℝ 2 E (κ, (θ, (n : Space))))
    (hw : ∀ q : List MixedLetter, 0 < q.length → q.length ≤ 2 →
      ‖dampingAmbientWord J E q (κ, (θ, (n : Space)))‖ ≤ σ)
    (hσ : 12 * (1 + ω₀) ^ 2 * σ ≤ ε ^ 2 * η) :
    OuterPhaseLeading J ε η 0 0 ∅ w (fun q ↦ E (dampingOrbit ε Ω θ q)) κ n := by
  set p : Phys := (κ, (θ, (n : Space))) with hp
  have hω : 0 ≤ ω₀ := (abs_nonneg _).trans hΩ₁
  have hσ₀ : 0 ≤ σ := (norm_nonneg _).trans (hw [none] (by simp) (by simp))
  set m := 1 + ω₀ with hm
  have hm₁ : 1 ≤ m := le_add_of_nonneg_right hω
  have hm₀ : 0 ≤ m := zero_le_one.trans hm₁
  have hωm : ω₀ ≤ m := by linarith only [hm]
  -- The sizes which occur: `σ`, `2 m σ / ε` and `4 m² σ / ε²`.
  have hmm : m ≤ m ^ 2 := by
    rw [sq]
    exact le_mul_of_one_le_left hm₀ hm₁
  have hη : 12 * m ^ 2 * (σ / ε ^ 2) ≤ η := by
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    exact hσ.trans_eq (mul_comm _ _)
  have hs₁ : σ / ε ≤ ε * (σ / ε ^ 2) := le_of_eq (by field_simp)
  have hs₂ : σ ≤ ε * (σ / ε) := le_of_eq (by field_simp)
  have hs₃ : ε * (σ / ε ^ 2) ≤ σ / ε ^ 2 := mul_le_of_le_one_left (by positivity) hε₁
  have hs₄ : σ ≤ σ / ε := by
    rw [le_div_iff₀ hε]
    exact mul_le_of_le_one_right hσ₀ hε₁
  have hτ : 0 ≤ σ / ε ^ 2 := by positivity
  have hm₂ : (1 : ℝ) ≤ m ^ 2 := hm₁.trans hmm
  have k₀ : 12 * (σ / ε ^ 2) ≤ η := by
    refine le_trans ?_ hη
    refine mul_le_mul_of_nonneg_right ?_ hτ
    linarith only [hm₂]
  have k₁ : 12 * m * (σ / ε ^ 2) ≤ η := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hτ) hη
    linarith only [hmm]
  -- The orbit chart.
  obtain ⟨hF, hF₁, hF₂⟩ := outerPhaseExpand_fderiv_affine (F := E) (orbitLinear ε Ω) (0, (θ, 0))
    (x := (0, κ, (n : Space))) (by
      have h : orbitLinear ε Ω (0, κ, (n : Space)) + (0, (θ, 0)) = p := by
        rw [orbit_eq]
        exact Prod.ext rfl (Prod.ext (by simp [dampingOrbit, hp]) rfl)
      rw [h]
      exact hE)
  have hpoint : orbitLinear ε Ω (0, κ, (n : Space)) + (0, (θ, 0)) = p := by
    rw [orbit_eq]
    exact Prod.ext rfl (Prod.ext (by simp [dampingOrbit, hp]) rfl)
  rw [hpoint] at hF₁ hF₂
  simp only [orbit_eq] at hF hF₁ hF₂
  set F : Profile → ℝ := fun q ↦ E (dampingOrbit ε Ω θ q)
  have e_r : orbitLinear ε Ω (0, 1, 0) = dampingVelocity J none p :=
    Prod.ext rfl (Prod.ext (zero_smul ℝ _) rfl)
  have e_a : orbitLinear ε Ω (1, 0, 0) = (ε⁻¹ * Ω.1) • dampingVelocity J (some (.inl 0)) p +
      (ε⁻¹ * Ω.2) • dampingVelocity J (some (.inl 1)) p := by
    change ((0 : ℝ), ((1 : ℝ) • (ε⁻¹ • Ω), (0 : Space))) =
      (ε⁻¹ * Ω.1) • ((0 : ℝ), (((1 : ℝ), (0 : ℝ)), (0 : Space))) +
        (ε⁻¹ * Ω.2) • ((0 : ℝ), (((0 : ℝ), (1 : ℝ)), (0 : Space)))
    refine Prod.ext (by simp) (Prod.ext (Prod.ext (by simp) (by simp)) (by simp))
  have e_y (i : Fin 3) : orbitLinear ε Ω (0, 0, J⁻¹ • rot i (n : Space)) =
      dampingVelocity J (some (.inr i)) p :=
    Prod.ext rfl (Prod.ext (zero_smul ℝ _) rfl)
  -- The bounds of the words.
  have b₁ (j : MixedLetter) : |fderiv ℝ E p (dampingVelocity J j p)| ≤ σ := by
    rw [← word_one, ← Real.norm_eq_abs]
    exact hw [j] (by simp) (by simp)
  have b₂ (j j' : MixedLetter) (hj : letterLinear J j' (dampingVelocity J j p) = 0) :
      |fderiv ℝ (fderiv ℝ E) p (dampingVelocity J j p) (dampingVelocity J j' p)| ≤ σ := by
    have h := hw [j, j'] (by simp) (by simp)
    rwa [word_two hE, hj, map_zero, add_zero, Real.norm_eq_abs] at h
  have hsum {x y X : ℝ} (hx : |x| ≤ X) (hy : |y| ≤ X) :
      |ε⁻¹ * Ω.1 * x + ε⁻¹ * Ω.2 * y| ≤ 2 * m * (X / ε) := by
    have hX : 0 ≤ X := (abs_nonneg _).trans hx
    have h (a : ℝ) (ha : |a| ≤ ω₀) {x : ℝ} (hx : |x| ≤ X) : |ε⁻¹ * a * x| ≤ m * (X / ε) := by
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hε)]
      calc _ ≤ ε⁻¹ * m * X := by
            gcongr
            exact ha.trans hωm
        _ = _ := by ring
    exact (abs_add_le _ _).trans ((add_le_add (h _ hΩ₁ hx) (h _ hΩ₂ hy)).trans_eq (by ring))
  have hmτ : 0 ≤ m * (σ / ε ^ 2) := mul_nonneg hm₀ hτ
  have hone : 2 * m * (σ / ε) ≤ η / 3 := by
    have h : m * (σ / ε) ≤ m * (σ / ε ^ 2) := mul_le_mul_of_nonneg_left (hs₁.trans hs₃) hm₀
    linarith only [h, k₁, hmτ]
  -- A second derivative with one direction along the clock.
  have hclock (j : MixedLetter) :
      |fderiv ℝ (fderiv ℝ E) p (dampingVelocity J j p) (orbitLinear ε Ω (1, 0, 0))| ≤ 2 * m * (σ / ε) := by
    rw [e_a, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact hsum (b₂ j _ rfl) (b₂ j _ rfl)
  have hslow (e : Profile) (i : Fin 3) (hd : DifferentiableAt ℝ (fun q ↦ fderiv ℝ F q e) (0, κ, (n : Space))) :
      scaledSphereWord J [(i, i + 1)] (fun z ↦ fderiv ℝ F (0, κ, (z : Space)) e) n =
        fderiv ℝ (fderiv ℝ E) p (dampingVelocity J (some (.inr i)) p) (orbitLinear ε Ω e) := by
    have hu : DifferentiableAt ℝ (fun x ↦ fderiv ℝ F (0, κ, x) e) (n : Space) :=
      slice_differentiableAt (H := fun q ↦ fderiv ℝ F q e) hd
    rw [word_one_eq (u := fun x ↦ fderiv ℝ F (0, κ, x) e) hu, slice_fderiv hd, ← smul_eq_mul, ← map_smul,
      fderiv_outerPhase_first hF, outerPhaseSecond, hF₂]
    have h : J⁻¹ • ((0, 0, rot i (n : Space)) : Profile) = (0, 0, J⁻¹ • rot i (n : Space)) := by simp
    rw [h, e_y]
  have hdiff (e : Profile) : DifferentiableAt ℝ (fun q ↦ fderiv ℝ F q e) (0, κ, (n : Space)) :=
    (OuterPhaseExpandTwo.diff_fderiv hF).clm_apply (differentiableAt_const _)
  refine outerPhaseLeading_of_words hF ?_ ?_ (fun i ↦ ?_) ?_ ?_ ?_ (fun i ↦ ?_) (fun i ↦ ?_) fun i j ↦ ?_
  · rw [sub_zero, hF₁, e_r]
    exact (b₁ none).trans (by linarith only [k₀, hs₁, hs₃, hs₄, hτ])
  · rw [hF₁, e_a, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    refine (hsum (b₁ _) (b₁ _)).trans ?_
    calc _ ≤ 2 * m * (ε * (σ / ε ^ 2)) := mul_le_mul_of_nonneg_left hs₁ (by positivity)
      _ = ε * (2 * m * (σ / ε ^ 2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [k₁, hmτ]) hε.le
  · have hd := hF.differentiableAt (by simp)
    have hu : DifferentiableAt ℝ (fun x ↦ F (0, κ, x)) (n : Space) :=
      slice_differentiableAt (H := F) hd
    have h : J⁻¹ • ((0, 0, rot i (n : Space)) : Profile) = (0, 0, J⁻¹ • rot i (n : Space)) := by simp
    rw [word_one_eq (u := fun x ↦ F (0, κ, x)) hu, slice_fderiv hd, ← smul_eq_mul, ← map_smul, h, hF₁, e_y]
    refine (b₁ _).trans ?_
    have h₁ : ε * (σ / ε) ≤ ε * (η / 3) :=
      mul_le_mul_of_nonneg_left (by linarith only [k₀, hs₁, hs₃, hτ]) hε.le
    linarith only [h₁, hs₂]
  · have h₁ : fderiv ℝ (fderiv ℝ E) p (orbitLinear ε Ω (1, 0, 0)) (orbitLinear ε Ω (1, 0, 0)) =
        ε⁻¹ * Ω.1 * fderiv ℝ (fderiv ℝ E) p (dampingVelocity J (some (.inl 0)) p)
          (orbitLinear ε Ω (1, 0, 0)) + ε⁻¹ * Ω.2 * fderiv ℝ (fderiv ℝ E) p
            (dampingVelocity J (some (.inl 1)) p) (orbitLinear ε Ω (1, 0, 0)) := by
      nth_rw 1 [e_a]
      rw [map_add, map_smul, map_smul]
      rfl
    rw [outerPhaseSecond, hF₂, h₁]
    refine (hsum (hclock _) (hclock _)).trans (le_trans (le_of_eq ?_) ((?_ : 4 * m ^ 2 * (σ / ε ^ 2) ≤ _).trans hη))
    · field_simp
      ring
    · refine mul_le_mul_of_nonneg_right ?_ hτ
      linarith only [hm₂]
  · have h₁ : fderiv ℝ (fderiv ℝ E) p (orbitLinear ε Ω (1, 0, 0)) (dampingVelocity J none p) =
        ε⁻¹ * Ω.1 * fderiv ℝ (fderiv ℝ E) p (dampingVelocity J (some (.inl 0)) p) (dampingVelocity J none p) +
          ε⁻¹ * Ω.2 * fderiv ℝ (fderiv ℝ E) p (dampingVelocity J (some (.inl 1)) p)
            (dampingVelocity J none p) := by
      rw [e_a, map_add, map_smul, map_smul]
      rfl
    rw [outerPhaseSecond, hF₂, e_r, h₁]
    refine (hsum (b₂ _ none rfl) (b₂ _ none rfl)).trans (hone.trans ?_)
    linarith only [k₀, hτ]
  · rw [sub_zero, outerPhaseSecond, hF₂, e_r]
    exact (b₂ none none rfl).trans (by linarith only [k₀, hs₁, hs₃, hs₄, hτ])
  · rw [hslow _ _ (hdiff _)]
    exact (hclock _).trans hone
  · rw [hslow _ _ (hdiff _), e_r]
    exact (b₂ _ none rfl).trans (by linarith only [k₀, hs₁, hs₃, hs₄, hτ])
  · -- Two rotations, with the derivative of the rotation field.
    have hu : ContDiffAt ℝ 2 (fun x ↦ F (0, κ, x)) (n : Space) :=
      slice_contDiffAt (H := F) hF
    have h₁ : scaledSphereWord J [(j, j + 1), (i, i + 1)] (fun z ↦ F (0, κ, (z : Space))) n =
        dampingAmbientWord J E [some (.inr j), some (.inr i)] p := by
      have h₂ : letterLinear J (some (.inr i)) (dampingVelocity J (some (.inr j)) p) =
          (J⁻¹ ^ 2) • orbitLinear ε Ω (0, 0, rot i (rot j (n : Space))) := by
        change ((0 : ℝ), ((0 : Angles), J⁻¹ • rot i (J⁻¹ • rot j (n : Space)))) =
          (J⁻¹ ^ 2) • ((0 : ℝ), ((0 : ℝ) • (ε⁻¹ • Ω), rot i (rot j (n : Space))))
        rw [map_smul, smul_smul, zero_smul, Prod.smul_mk, Prod.smul_mk, smul_zero, smul_zero, sq]
      have h₃ (k : Fin 3) : dampingVelocity J (some (.inr k)) p =
          J⁻¹ • orbitLinear ε Ω (0, 0, rot k (n : Space)) := by
        have h : ((0, 0, J⁻¹ • rot k (n : Space)) : Profile) = J⁻¹ • ((0, 0, rot k (n : Space)) : Profile) := by
          simp
        rw [← e_y, h, map_smul]
      rw [word_two_eq (u := fun x ↦ F (0, κ, x)) hu, word_two hE, h₂, h₃, h₃,
        slice_second hF, slice_fderiv (hF.differentiableAt (by simp)), hF₁, outerPhaseSecond, hF₂]
      simp only [map_smul, smul_apply, smul_eq_mul]
      ring
    rw [h₁, ← Real.norm_eq_abs]
    exact (hw _ (by simp) (by simp)).trans (by linarith only [k₀, hs₁, hs₃, hs₄, hτ])

/-- The restriction to the orbits of a profile with angles of the period `2 π`, which comes from a
function of the height, of angles of the period one and of the position. The velocity of the clock
is `Ω = (2 π)⁻¹ • seedTaperRates N` in the second unit. -/
theorem rayGeomSlice_outerPhaseExpand (N : ℕ) (ε : ℝ) (θ : Angles) (U : Phys → ℝ) :
    rayGeomSlice (ε⁻¹ • seedTaperRates N) θ
        (fun q : Angles × ℝ × Space ↦ U (q.2.1, ((2 * Real.pi)⁻¹ • q.1, q.2.2))) =
      fun q ↦ U (dampingOrbit ε ((2 * Real.pi)⁻¹ • seedTaperRates N) ((2 * Real.pi)⁻¹ • θ) q) := by
  funext q
  change U (q.2.1, ((2 * Real.pi)⁻¹ • (q.1 • (ε⁻¹ • seedTaperRates N) + θ), q.2.2)) =
    U (q.2.1, (q.1 • (ε⁻¹ • ((2 * Real.pi)⁻¹ • seedTaperRates N)) + (2 * Real.pi)⁻¹ • θ, q.2.2))
  rw [smul_add, smul_comm ((2 * Real.pi)⁻¹) q.1, smul_comm ((2 * Real.pi)⁻¹) ε⁻¹]

end NLW
