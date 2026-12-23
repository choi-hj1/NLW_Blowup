module

public import NLW.Acoustic.OuterExactSeedArray
public import NLW.Acoustic.OuterExactSphere
import NLW.Acoustic.OuterExactRetract
import NLW.Acoustic.OuterExactField
import all NLW.Acoustic.OuterExactSeedArray
import all NLW.Acoustic.OuterExactGerm
import all NLW.Acoustic.OuterExactSection
import all NLW.Acoustic.OuterExactPullback
import all NLW.Acoustic.OuterExactReadout
import all NLW.Acoustic.OuterExactHandover
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.FiniteFlowCharts
import all NLW.Acoustic.FiniteNonlinearTrace
import all NLW.Acoustic.FinitePhysicalTensorSolution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The Cauchy data of the transition from the bound of the interior phase

Section 6.1, Proposition 6.1: on the graph `r = a` the traces of the exact interior phase agree with
those of the transition comparison to `O(ε ^ A)`, through a prescribed order, in the variables `κ`,
the two time angles and the round metric of the sphere of radius `J`. Corollary 6.4, the proof up to
`s₀`: hence the normalized differences are small on this graph, with a loss of a fixed power of
`ε⁻¹` and of one derivative of the potential. This file derives the second statement from the first
one. The interior phase has finitely many derivatives at the points of the initial graph, and
nothing is assumed elsewhere.

The results summarized here hold under the hypotheses of `exists_outerExactCauchyData_of_seed`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Matrix Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ
local notation "MixedLetter" => AcousticMixedLetter
local notation "L" => ShiftedAcousticTangentialLetter
local notation "Phys" => AcousticPhysicalSectionPoint

local instance instCompactSpaceUnitSphereOuterExactSeedData : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

private theorem norm_seedVec₀_le {ε : ℝ} (hε : 0 < ε) : ‖seedVec₀ ε‖ ≤ (ε ^ 4)⁻¹ := by
  rw [seedVec₀, Pi.norm_single, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos hε 4))]

private theorem norm_seedVec₁_le {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    ‖seedVec₁ ε‖ ≤ 2 * (ε ^ 4)⁻¹ := by
  have h : (ε ^ 2)⁻¹ ≤ (ε ^ 4)⁻¹ :=
    inv_anti₀ (pow_pos hε 4) (pow_le_pow_of_le_one hε.le hε₁ (by norm_num))
  rw [seedVec₁, Pi.norm_single, norm_mul, norm_inv, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (pow_pos hε 2), abs_two, mul_comm]
  exact mul_le_mul_of_nonneg_left h zero_le_two

private theorem norm_seedVecL_le {ε ω₀ : ℝ} {Ω : Angles} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hω : 0 ≤ ω₀)
    (hΩ₁ : |Ω.1| ≤ ω₀) (hΩ₂ : |Ω.2| ≤ ω₀) (l : L) :
    ‖seedVecL ε Ω l‖ ≤ 2 * (1 + ω₀) * (ε ^ 4)⁻¹ := by
  have hi : 0 < (ε ^ 4)⁻¹ := inv_pos.mpr (pow_pos hε 4)
  have hp {i : ℕ} : ε ^ i ≤ 1 := pow_le_one₀ hε.le hε₁
  cases l with
  | inl i =>
    have hn (j : Fin 6) (m : ℕ) : ‖(Pi.single j (ε ^ m * (ε ^ 4)⁻¹) : Vec)‖ ≤ (ε ^ 4)⁻¹ := by
      rw [Pi.norm_single, Real.norm_eq_abs, abs_of_pos (mul_pos (pow_pos hε m) hi)]
      exact mul_le_of_le_one_left hi.le hp
    have hc : ‖(if i = 0 then Ω.1 else Ω.2 : ℝ)‖ ≤ ω₀ := by
      split_ifs
      · exact hΩ₁
      · exact hΩ₂
    simp only [seedVecL]
    rw [norm_smul]
    have hs := (norm_add_le (Pi.single 1 (ε ^ 5 * (ε ^ 4)⁻¹) : Vec)
      (Pi.single 2 (ε ^ 2 * (ε ^ 4)⁻¹))).trans (add_le_add (hn 1 5) (hn 2 2))
    refine (mul_le_mul hc hs (norm_nonneg _) hω).trans ?_
    nlinarith only [hi]
  | inr j =>
    simp only [seedVecL]
    rw [Pi.norm_single, Real.norm_eq_abs, abs_of_pos hi]
    nlinarith only [hi, mul_nonneg hω hi.le]

/-- The tangential words of the transition array at a point of the graph, from the derivatives
of the difference at fixed height. The constant depends on the order `k`, on the bound `H` of
the tangential words of the graph and on the bound `ω₀` of the frequencies only. -/
private theorem exists_seed_state_word_le (k : ℕ) {H ω₀ : ℝ} (hH : 0 ≤ H) (hω : 0 ≤ ω₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε J : ℝ} {Ω : Angles} {hgt ref U : Phys → ℝ} {e : Phys} {B : ℝ},
      0 < ε → ε ≤ 1 → |Ω.1| ≤ ω₀ → |Ω.2| ≤ ω₀ → ContDiff ℝ ∞ hgt → ContDiff ℝ ∞ ref →
      ContDiffAt ℝ (k + 1 : ℕ) U (hgt e, e.2) →
      (∀ p : List MixedLetter, OuterExactTangential p → 0 < p.length → p.length ≤ k + 1 →
        ‖dampingAmbientWord J hgt p e‖ ≤ H) →
      (∀ p : List MixedLetter, p.length ≤ k + 1 →
        ‖dampingAmbientWord J (fun z ↦ U z - ref z) p (hgt e, e.2)‖ ≤ B) →
      ∀ q : List MixedLetter, OuterExactTangential q → q.length ≤ k →
        ‖dampingAmbientWord J (outerExactState .transition ε J Ω hgt U ref) q e‖ ≤
          C * (ε ^ 4)⁻¹ * B := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_outerExactRestrict_word_le (W := ℝ) (k + 1) hH
  obtain ⟨C₂, hC₂, h₂⟩ := exists_outerExactRestrict_word_le (W := ℝ) k hH
  refine ⟨C₁ + (2 * C₂ + 5 * (2 * (1 + ω₀) * C₁)), by positivity, ?_⟩
  intro ε J Ω hgt ref U e B hε hε₁ hΩ₁ hΩ₂ hh href hU hheight hB q hq hqk
  have hB₀ : 0 ≤ B := (norm_nonneg _).trans (hB [] (Nat.zero_le _))
  have hi : 0 < (ε ^ 4)⁻¹ := inv_pos.mpr (pow_pos hε 4)
  let w : Phys → ℝ := fun z ↦ U z - ref z
  have hw : ContDiffAt ℝ (k + 1 : ℕ) w (hgt e, e.2) :=
    hU.sub (href.of_le (by exact_mod_cast le_top)).contDiffAt
  have hΨ : ContDiffAt ℝ (k + 1 : ℕ) (fun z : Phys ↦ ((hgt z, z.2) : Phys)) e :=
    ((hh.prodMk contDiff_snd).of_le (by exact_mod_cast le_top)).contDiffAt
  have hw₁ : ContDiffAt ℝ k (dampingAmbientWord J w [none]) (hgt e, e.2) :=
    contDiffAt_outerExactWord hw [none] (by simp [Nat.add_comm])
  let F₀ := outerExactRestrict hgt w
  let F₁ := outerExactRestrict hgt (dampingAmbientWord J w [none])
  have hF₀ : ContDiffAt ℝ (k + 1 : ℕ) F₀ e :=
    ContDiffAt.comp (g := w) (f := fun z : Phys ↦ ((hgt z, z.2) : Phys)) e hw hΨ
  have hF₁ : ContDiffAt ℝ k F₁ e :=
    ContDiffAt.comp (g := dampingAmbientWord J w [none])
      (f := fun z : Phys ↦ ((hgt z, z.2) : Phys)) e hw₁ (hΨ.of_le (by exact_mod_cast Nat.le_succ k))
  have hD (l : L) : ContDiffAt ℝ k (dampingAmbientWord J F₀ [some l]) e :=
    contDiffAt_outerExactWord hF₀ [some l] (by simp [Nat.add_comm])
  let T (v : Vec) : ℝ →L[ℝ] Vec := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hTa (v : Vec) (x : ℝ) : T v x = x • v := rfl
  have hTs {f : Phys → ℝ} (hf : ContDiffAt ℝ k f e) (v : Vec) :
      ContDiffAt ℝ k (fun z ↦ T v (f z)) e := (T v).contDiff.contDiffAt.comp e hf
  -- The array near the point, and its words.
  have hev : outerExactState .transition ε J Ω hgt U ref =ᶠ[𝓝 e] fun z ↦ T (seedVec₀ ε) (F₀ z) +
      (T (seedVec₁ ε) (F₁ z) +
        ∑ l : L, T (seedVecL ε Ω l) (dampingAmbientWord J F₀ [some l] z)) := by
    have hc : ContinuousAt (fun z : Phys ↦ ((hgt z, z.2) : Phys)) e :=
      (hh.continuous.prodMk continuous_snd).continuousAt
    filter_upwards [hc.eventually (hU.eventually (by simp))] with z hz
    exact seed_state_eq hh href (hz.of_le (by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le k))))
  have hsum : ContDiffAt ℝ k (fun z ↦ ∑ l : L, T (seedVecL ε Ω l)
      (dampingAmbientWord J F₀ [some l] z)) e := ContDiffAt.sum fun l _ ↦ hTs (hD l) _
  have hword : dampingAmbientWord J (outerExactState .transition ε J Ω hgt U ref) q e =
      dampingAmbientWord J F₀ q e • seedVec₀ ε + (dampingAmbientWord J F₁ q e • seedVec₁ ε +
        ∑ l : L, dampingAmbientWord J F₀ (q ++ [some l]) e • seedVecL ε Ω l) := by
    have hF₀' : ContDiffAt ℝ k F₀ e := hF₀.of_le (by exact_mod_cast Nat.le_succ k)
    let S : Phys → Vec := fun z ↦ ∑ l : L, T (seedVecL ε Ω l) (dampingAmbientWord J F₀ [some l] z)
    have a₁ : dampingAmbientWord J (fun z ↦ T (seedVec₀ ε) (F₀ z) + (T (seedVec₁ ε) (F₁ z) + S z)) q e =
        dampingAmbientWord J (fun z ↦ T (seedVec₀ ε) (F₀ z)) q e +
          dampingAmbientWord J (fun z ↦ T (seedVec₁ ε) (F₁ z) + S z) q e :=
      (outerExactWord_add_germ (hTs hF₀' _) ((hTs hF₁ _).add hsum) q hqk).self_of_nhds
    have a₂ : dampingAmbientWord J (fun z ↦ T (seedVec₁ ε) (F₁ z) + S z) q e =
        dampingAmbientWord J (fun z ↦ T (seedVec₁ ε) (F₁ z)) q e + dampingAmbientWord J S q e :=
      (outerExactWord_add_germ (hTs hF₁ _) hsum q hqk).self_of_nhds
    have a₃ : dampingAmbientWord J S q e = ∑ l : L, dampingAmbientWord J
        (fun z ↦ T (seedVecL ε Ω l) (dampingAmbientWord J F₀ [some l] z)) q e :=
      (outerExactWord_sum_germ Finset.univ (fun l ↦ hTs (hD l) _) q hqk).self_of_nhds
    have a₄ : dampingAmbientWord J (fun z ↦ T (seedVec₀ ε) (F₀ z)) q e =
        dampingAmbientWord J F₀ q e • seedVec₀ ε :=
      (outerExactWord_clm_germ (T (seedVec₀ ε)) hF₀' q hqk).self_of_nhds
    have a₅ : dampingAmbientWord J (fun z ↦ T (seedVec₁ ε) (F₁ z)) q e =
        dampingAmbientWord J F₁ q e • seedVec₁ ε :=
      (outerExactWord_clm_germ (T (seedVec₁ ε)) hF₁ q hqk).self_of_nhds
    have a₆ (l : L) : dampingAmbientWord J
        (fun z ↦ T (seedVecL ε Ω l) (dampingAmbientWord J F₀ [some l] z)) q e =
          dampingAmbientWord J F₀ (q ++ [some l]) e • seedVecL ε Ω l := by
      rw [outerExactWord_append]
      exact (outerExactWord_clm_germ (T (seedVecL ε Ω l)) (hD l) q hqk).self_of_nhds
    refine ((outerExactWord_congr hev q).self_of_nhds.trans a₁).trans ?_
    rw [a₂, a₃, a₄, a₅]
    simp only [a₆]
  have b₀ : ‖dampingAmbientWord J F₀ q e‖ ≤ C₁ * B := h₁ hh hheight hw hB q hq (by omega)
  have b₁ : ‖dampingAmbientWord J F₁ q e‖ ≤ C₂ * B :=
    h₂ hh (fun p hp h h' ↦ hheight p hp h (by omega)) hw₁ (fun p hp ↦ by
      rw [← outerExactWord_append]
      exact hB _ (by simp; omega)) q hq hqk
  have b₂ (l : L) : ‖dampingAmbientWord J F₀ (q ++ [some l]) e‖ ≤ C₁ * B :=
    h₁ hh hheight hw hB _ (fun j hj ↦ by
      rcases List.mem_append.mp hj with h | h
      · exact hq j h
      · exact ⟨l, List.mem_singleton.mp h⟩) (by simp; omega)
  have hCB₁ : 0 ≤ C₁ * B := mul_nonneg (zero_le_one.trans hC₁) hB₀
  have hCB₂ : 0 ≤ C₂ * B := mul_nonneg (zero_le_one.trans hC₂) hB₀
  have s₀ : ‖dampingAmbientWord J F₀ q e • seedVec₀ ε‖ ≤ C₁ * B * (ε ^ 4)⁻¹ := by
    rw [norm_smul]
    exact mul_le_mul b₀ (norm_seedVec₀_le hε) (norm_nonneg _) hCB₁
  have s₁ : ‖dampingAmbientWord J F₁ q e • seedVec₁ ε‖ ≤ C₂ * B * (2 * (ε ^ 4)⁻¹) := by
    rw [norm_smul]
    exact mul_le_mul b₁ (norm_seedVec₁_le hε hε₁) (norm_nonneg _) hCB₂
  have s₂ : ‖∑ l : L, dampingAmbientWord J F₀ (q ++ [some l]) e • seedVecL ε Ω l‖ ≤
      5 * (C₁ * B * (2 * (1 + ω₀) * (ε ^ 4)⁻¹)) := by
    have hcard : (Finset.univ : Finset L).card = 5 := by simp
    refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _
      (C₁ * B * (2 * (1 + ω₀) * (ε ^ 4)⁻¹)) fun l _ ↦ ?_).trans_eq
      (by rw [nsmul_eq_mul, hcard, Nat.cast_ofNat]))
    rw [norm_smul]
    exact mul_le_mul (b₂ l) (norm_seedVecL_le hε hε₁ hω hΩ₁ hΩ₂ l) (norm_nonneg _) hCB₁
  rw [hword]
  refine (norm_add_le _ _).trans ((add_le_add s₀ ((norm_add_le _ _).trans (add_le_add s₁ s₂))).trans_eq
    ?_)
  ring

/-- The array has one derivative less than the phase. -/
private theorem contDiffAt_seed_state {k : ℕ} {ε J : ℝ} {Ω : Angles} {hgt ref U : Phys → ℝ}
    {e : Phys} (hh : ContDiff ℝ ∞ hgt) (href : ContDiff ℝ ∞ ref)
    (hU : ContDiffAt ℝ (k + 1 : ℕ) U (hgt e, e.2)) :
    ContDiffAt ℝ k (outerExactState .transition ε J Ω hgt U ref) e := by
  let w : Phys → ℝ := fun z ↦ U z - ref z
  have hw : ContDiffAt ℝ (k + 1 : ℕ) w (hgt e, e.2) :=
    hU.sub (href.of_le (by exact_mod_cast le_top)).contDiffAt
  have hΨ : ContDiffAt ℝ (k + 1 : ℕ) (fun z : Phys ↦ ((hgt z, z.2) : Phys)) e :=
    ((hh.prodMk contDiff_snd).of_le (by exact_mod_cast le_top)).contDiffAt
  have hw₁ : ContDiffAt ℝ k (dampingAmbientWord J w [none]) (hgt e, e.2) :=
    contDiffAt_outerExactWord hw [none] (by simp [Nat.add_comm])
  have hF₀ : ContDiffAt ℝ (k + 1 : ℕ) (outerExactRestrict hgt w) e :=
    ContDiffAt.comp (g := w) (f := fun z : Phys ↦ ((hgt z, z.2) : Phys)) e hw hΨ
  have hF₁ : ContDiffAt ℝ k (outerExactRestrict hgt (dampingAmbientWord J w [none])) e :=
    ContDiffAt.comp (g := dampingAmbientWord J w [none])
      (f := fun z : Phys ↦ ((hgt z, z.2) : Phys)) e hw₁ (hΨ.of_le (by exact_mod_cast Nat.le_succ k))
  have hD (l : L) : ContDiffAt ℝ k (dampingAmbientWord J (outerExactRestrict hgt w) [some l]) e :=
    contDiffAt_outerExactWord hF₀ [some l] (by simp [Nat.add_comm])
  have hsum : ContDiffAt ℝ k (fun z ↦ outerExactRestrict hgt w z • seedVec₀ ε +
      (outerExactRestrict hgt (dampingAmbientWord J w [none]) z • seedVec₁ ε +
        ∑ l : L, dampingAmbientWord J (outerExactRestrict hgt w) [some l] z • seedVecL ε Ω l)) e :=
    ((hF₀.of_le (by exact_mod_cast Nat.le_succ k)).smul contDiffAt_const).add
      ((hF₁.smul contDiffAt_const).add (ContDiffAt.sum fun l _ ↦ (hD l).smul contDiffAt_const))
  refine hsum.congr_of_eventuallyEq ?_
  have hc : ContinuousAt (fun z : Phys ↦ ((hgt z, z.2) : Phys)) e :=
    (hh.continuous.prodMk continuous_snd).continuousAt
  filter_upwards [hc.eventually (hU.eventually (by simp))] with z hz
  exact seed_state_eq hh href (hz.of_le (by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le k))))

/-- Section 6.3, the differences on one graph. Two phases `U` and `ref`, the first one with `k + 1`
derivatives at the points of the graph `r = a`, differ there by at most `B`, with all derivatives
through order `k + 1` in the height, in the two time angles and along the rotations divided by `J`.
Then the array of `U` relative to `ref` in the transition normalization has tangential words of size
`C ε ^ (-4) B` through order `k`, as sections on the torus times the sphere. The constant depends on
`k`, on the bound `H` of the tangential derivatives of the graph and on the bound `ω₀` of the two
frequencies, and neither on `ε` nor on `J`, for `0 < ε ≤ 1` and smooth periodic height and
comparison. -/
theorem exists_outerExactData_of_difference (k : ℕ) {H ω₀ : ℝ} (hH : 0 ≤ H) (hω : 0 ≤ ω₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε J a B : ℝ} {Ω : Angles} {hgt ref U : Phys → ℝ},
      0 < ε → ε ≤ 1 → |Ω.1| ≤ ω₀ → |Ω.2| ≤ ω₀ → ContDiff ℝ ∞ hgt →
      AcousticPhysicalPeriodic hgt → ContDiff ℝ ∞ ref → AcousticPhysicalPeriodic ref →
      AcousticPhysicalPeriodic U →
      (∀ (θ : Angles) (y : UnitSphere),
        ContDiffAt ℝ (k + 1 : ℕ) U (hgt (a, θ, (y : Space)), θ, (y : Space))) →
      (∀ (θ : Angles) (y : UnitSphere) (p : List MixedLetter), OuterExactTangential p →
        0 < p.length → p.length ≤ k + 1 →
          ‖dampingAmbientWord J hgt p (a, (θ, (y : Space)))‖ ≤ H) →
      (∀ (θ : Angles) (y : UnitSphere) (p : List MixedLetter), p.length ≤ k + 1 →
        ‖dampingAmbientWord J (fun z ↦ U z - ref z) p
          (hgt (a, θ, (y : Space)), (θ, (y : Space)))‖ ≤ B) →
      ∃ g : List L → C(X, Vec), OuterExactData J (C * (ε ^ 4)⁻¹ * B) k (g []) g ∧
        ∀ (θ : Angles) (y : UnitSphere),
          g [] (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) =
            outerExactState .transition ε J Ω hgt U ref (a, θ, (y : Space)) := by
  obtain ⟨C, hC, hword⟩ := exists_seed_state_word_le k hH hω
  refine ⟨C, hC, ?_⟩
  intro ε J a B Ω hgt ref U hε hε₁ hΩ₁ hΩ₂ hh hhp href hrefp hUp hU hheight hB
  let A := outerExactState .transition ε J Ω hgt U ref
  have hAp : AcousticPhysicalPeriodic A := periodic_outerExactState hhp hUp hrefp
  have hAd : DampingPeriodic A := fun t θ y ↦
    ⟨acousticPhysicalPeriodic_firstAngle hAp t θ.2 y θ.1,
      acousticPhysicalPeriodic_secondAngle hAp t θ.1 y θ.2⟩
  -- The array has `k` derivatives at the points of the graph.
  have hAs (θ : Angles) (y : UnitSphere) : ContDiffAt ℝ k A (a, θ, (y : Space)) :=
    contDiffAt_seed_state hh href (hU θ y)
  have hne : 0 ≤ B := (norm_nonneg _).trans (hB (0, 0)
    ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.mpr (by simp)⟩ [] (Nat.zero_le _))
  have hσ : 0 ≤ C * (ε ^ 4)⁻¹ * B :=
    mul_nonneg (mul_nonneg hC (inv_pos.mpr (pow_pos hε 4)).le) hne
  let S (q : List L) (θy : Angles × UnitSphere) : Vec :=
    dampingAmbientWord J A (q.map some) (a, (θy.1, (θy.2 : Space)))
  have hlen (q : List L) : (q.map (some : L → MixedLetter)).length = q.length := List.length_map _
  have hSc (q : List L) (hq : q.length ≤ k) : Continuous (S q) := continuous_iff_continuousAt.mpr
    fun θy ↦ ContinuousAt.comp (g := dampingAmbientWord J A (q.map some))
      (f := fun θy : Angles × UnitSphere ↦ ((a, (θy.1, (θy.2 : Space))) : Phys))
      (contDiffAt_outerExactWord (hAs θy.1 θy.2) (q.map some) (m := 0) (by rw [hlen]; exact hq)).continuousAt
      (continuous_const.prodMk (continuous_fst.prodMk
        (continuous_subtypeVal.comp continuous_snd))).continuousAt
  have hpath (q : List L) : ∃ g : C(X, Vec), q.length ≤ k → ∀ θy : Angles × UnitSphere,
      g (traceCoverMap θy) = S q θy := by
    by_cases hq : q.length ≤ k
    · have hp := hAd.word (J := J) (q.map some)
      obtain ⟨g, -, hg⟩ := exists_path_of_cover (f := fun p : ℝ × (Angles × UnitSphere) ↦ S q p.2)
        ((hSc q hq).comp continuous_snd) (fun _ s y r ↦ (hp a (r, s) (y : Space)).1)
        (fun _ r y s ↦ (hp a (r, s) (y : Space)).2)
      exact ⟨g 0, fun _ θy ↦ hg 0 θy⟩
    · exact ⟨0, fun h ↦ (hq h).elim⟩
  choose g hg using hpath
  -- The words of the array on the torus times the sphere.
  refine ⟨g, ?_, fun θ y ↦ hg [] (Nat.zero_le _) (θ, y)⟩
  refine ⟨rfl, fun q hq j s ↦ ?_, fun q hq ↦ (ContinuousMap.norm_le _ hσ).mpr fun x ↦ ?_⟩
  · refine outerExact_hasDerivAt_comp_tangentialFlow (fun r x ↦ ?_) s
    refine outerExact_hasDerivAt_flow (f := g q) (fun x ↦ ?_) r x
    obtain ⟨θy, rfl⟩ := isOpenQuotientMap_traceCoverMap.surjective x
    have h₀ : traceAmbientFlow J j 0 (traceCoverAmbient θy) = traceCoverAmbient θy :=
      traceAmbientFlow_zero J j _
    have hFd : HasFDerivAt (dampingAmbientWord J A (q.map some))
        (fderiv ℝ (dampingAmbientWord J A (q.map some)) (a, traceCoverAmbient θy))
        (a, traceAmbientFlow J j 0 (traceCoverAmbient θy)) := by
      rw [h₀]
      exact ((contDiffAt_outerExactWord (hAs θy.1 θy.2) (q.map some) (m := 1)
        (by rw [hlen]; exact hq)).differentiableAt (by simp)).hasFDerivAt
    have hd := hFd.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) a).prodMk (hasDerivAt_ambientFlow J (traceCoverAmbient θy) j))
    rw [hg (j :: q) (by simpa using hq) θy]
    refine hd.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)
    change g q (traceFlow J j r (traceCoverMap θy)) = _
    rw [← traceCoverMap_flow]
    exact hg q hq.le _
  · obtain ⟨θy, rfl⟩ := isOpenQuotientMap_traceCoverMap.surjective x
    rw [hg q hq θy]
    exact hword hε hε₁ hΩ₁ hΩ₂ hh href (hU θy.1 θy.2) (hheight θy.1 θy.2) (hB θy.1 θy.2) _
      (fun i hi ↦ by
        obtain ⟨l, -, rfl⟩ := List.mem_map.mp hi
        exact ⟨l, rfl⟩) (by rw [hlen]; exact hq)
/-- Section 6.3, the initial differences, from Proposition 6.1. The interior phase `U` has `k + 1`
derivatives at the points of the initial graph `r = a`, and there its difference from the transition
comparison is at most `B`, with all derivatives through order `k + 1` in the height, in the two time
angles and along the rotations divided by `J`. Then the normalized differences of the potential and
of the velocity are Cauchy data of size `C ε ^ (-4) B` through order `k` in the caps of the net. The
constant depends on the net and on `k`, `H`, `ω₀` only, for `0 < ε ≤ 1`, `J ≥ 1` and smooth periodic
height and comparison. -/
theorem exists_outerExactCauchyData_of_seed {n : ℕ} {pole : Fin n → UnitSphere}
    {ρ : Fin n → Space → UnitSphere} (hnet : OuterExactNet pole ρ) (k : ℕ) {H ω₀ : ℝ} (hH : 0 ≤ H)
    (hω : 0 ≤ ω₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε J a B : ℝ} {Ω : Angles} {hgt ref U : Phys → ℝ},
      0 < ε → ε ≤ 1 → 1 ≤ J → |Ω.1| ≤ ω₀ → |Ω.2| ≤ ω₀ → ContDiff ℝ ∞ hgt →
      AcousticPhysicalPeriodic hgt → ContDiff ℝ ∞ ref → AcousticPhysicalPeriodic ref →
      AcousticPhysicalPeriodic U →
      (∀ (θ : Angles) (y : UnitSphere),
        ContDiffAt ℝ (k + 1 : ℕ) U (hgt (a, θ, (y : Space)), θ, (y : Space))) →
      (∀ (θ : Angles) (y : UnitSphere) (p : List MixedLetter), OuterExactTangential p →
        0 < p.length → p.length ≤ k + 1 →
          ‖dampingAmbientWord J hgt p (a, (θ, (y : Space)))‖ ≤ H) →
      (∀ (θ : Angles) (y : UnitSphere) (p : List MixedLetter), p.length ≤ k + 1 →
        ‖dampingAmbientWord J (fun z ↦ U z - ref z) p
          (hgt (a, θ, (y : Space)), (θ, (y : Space)))‖ ≤ B) →
      OuterExactCauchyData .transition ε J Ω a (outerExactPotential .transition ε hgt U ref)
        (outerExactVelocity .transition ε hgt U ref) (C * (ε ^ 4)⁻¹ * B) k ρ := by
  obtain ⟨C, hC, hglob⟩ := exists_outerExactData_of_difference k hH hω
  choose K hK hret using fun i ↦ exists_outerExactData_retract (hnet.smooth i) k
  refine ⟨(∑ i, K i) * C, mul_nonneg (Finset.sum_nonneg fun i _ ↦ hK i) hC, ?_⟩
  intro ε J a B Ω hgt ref U hε hε₁ hJ hΩ₁ hΩ₂ hh hhp href hrefp hUp hU hheight hB
  obtain ⟨g, hdata, hg⟩ := hglob hε hε₁ hΩ₁ hΩ₂ hh hhp href hrefp hUp hU hheight hB
  have hσ : 0 ≤ C * (ε ^ 4)⁻¹ * B := hdata.nonneg
  refine ⟨fun z hz ↦ ?_, fun i ↦ ?_⟩
  · have hd := (hU z.1 ⟨z.2, mem_sphere_zero_iff_norm.mpr hz⟩).differentiableAt (by simp)
    have h₂ : DifferentiableAt ℝ (fun s : Phys ↦ ((hgt s, s.2) : Phys)) (a, z) :=
      (hh.differentiable (by simp) (a, z)).prodMk differentiableAt_snd
    exact (DifferentiableAt.comp (g := U - ref) (f := fun s : Phys ↦ ((hgt s, s.2) : Phys)) (a, z)
      (hd.sub (href.differentiable (by simp) _)) h₂).const_mul _
  · obtain ⟨w, w₀, hw, hwd⟩ := hret i hJ hdata
    refine ⟨w, w₀, fun θ y ↦ ?_, hwd.mono ?_⟩
    · rw [hw]
      exact hg θ (ρ i y)
    · calc K i * (C * (ε ^ 4)⁻¹ * B) ≤ (∑ i, K i) * (C * (ε ^ 4)⁻¹ * B) :=
            mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun i _ ↦ hK i) (Finset.mem_univ i)) hσ
        _ = _ := by ring

end NLW
