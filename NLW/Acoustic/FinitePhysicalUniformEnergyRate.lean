module

public import NLW.Acoustic.FiniteNonlinearTame
public import NLW.Acoustic.FiniteNonlinearLifespan
import all NLW.Acoustic.FiniteNonlinearLifespan

public section

namespace NLW

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff InnerProductSpace Matrix NNReal Topology

theorem exists_finiteAcousticTrialEnergy_slope
    (N₀ m : ℕ) (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ J : ℝ) (Ω : ℝ × ℝ)
    (B : ℝ → C(OuterTorus × UnitSphere, FiniteAcousticBackground)) (a c : ℝ)
    (hTame : FiniteAcousticSpatialTameAtMargin N₀ m mode hε α ℓ δ γ J Ω B a c)
    (hB : ContDiff ℝ ∞ B) (R T : ℝ) (hR : 0 ≤ R)
    {K : Set FiniteAcousticPoint} (hK : IsCompact K)
    (hKU : K ⊆ finiteAcousticPointDomain mode ε α ℓ γ) :
    ∃ Cenergy : ℝ, ∀ N ≥ N₀, ∀ u : ℝ → shiftedAcousticTrial N,
      (∀ t ∈ Icc a (a + T),
        (∀ x, finiteAcousticTrialPoint N B (t, u t) x ∈ K) ∧
        (t, u t) ∈ finiteAcousticPositiveTube N mode hε α ℓ δ γ B ∧
        (∀ z : L2Array (Fin 6) outerTransverseMeasure,
          c * ‖z‖ ^ 2 ≤ inner ℝ z
            (finiteAcousticTrialMassOperator N mode hε α ℓ δ γ B (t, u t) z)) ∧
        shiftedProjectedWordNorm J m (u t) ≤ R ∧
        HasDerivAt u (finiteAcousticNonlinearField N mode hε α ℓ δ γ J Ω B (t, u t)) t) →
      ∀ t ∈ Icc a (a + T),
        finiteAcousticTrialEnergy N m mode hε α ℓ δ γ J B (t, u t) ≤
          finiteAcousticTrialEnergy N m mode hε α ℓ δ γ J B (a, u a) +
            Cenergy * (t - a) := by
  obtain ⟨C, hC, hmassDt⟩ :=
    exists_bound_finiteAcousticTrialMass_total mode hε α ℓ δ γ hK hKU
  obtain ⟨M, _, L, G, hL, hG, hsp⟩ := hTame R T K hK hKU
  have hBc : Continuous (fun t => ‖deriv B t‖) :=
    (hB.continuous_deriv (by simp)).norm
  obtain ⟨D₀, hD₀⟩ :=
    (isCompact_Icc (a := a) (b := a + T)).bddAbove_image hBc.continuousOn
  let D₁ := C * max (max D₀ 0) (M : ℝ)
  have hD₁ : 0 ≤ D₁ := mul_nonneg hC
    ((le_max_right _ _ : 0 ≤ max D₀ 0).trans (le_max_left _ _))
  let Cenergy : ℝ := (graphWordsThrough ShiftedAcousticTangentialLetter m).card *
    ((D₁ + 5 * L) * R ^ 2 + 2 * G * R)
  refine ⟨Cenergy, ?_⟩
  intro N hN u hsol
  have hRate (s : ℝ) (hs : s ∈ Icc a (a + T)) :
      ∃ d, HasDerivAt
        (fun r => finiteAcousticTrialEnergy N m mode hε α ℓ δ γ J B (r, u r)) d s ∧
        d ≤ Cenergy := by
    obtain ⟨hKs, hpos, hcoer, hword, hu⟩ := hsol s hs
    obtain ⟨hv₁, _, ⟨P', hP'⟩, hComm⟩ :=
      hsp N hN (s, u s) hs hKs hpos hcoer hword
    obtain ⟨A', hAd, hAb⟩ := hmassDt N hB hu hKs
    have hBds : ‖deriv B s‖ ≤ max D₀ 0 :=
      (hD₀ (mem_image_of_mem (fun r => ‖deriv B r‖) hs)).trans (le_max_left _ _)
    have hAb' : ‖A'‖ ≤ D₁ :=
      hAb.trans (mul_le_mul_of_nonneg_left (max_le_max hBds hv₁) hC)
    exact exists_hasDerivAt_finiteAcousticTrialEnergy_le N m mode hε α ℓ δ γ J Ω hu
      hpos.1 hAd hR hD₁ hL hG hAb' (fun j => (hP' j).1)
      hword (fun j => (hP' j).2)
      (finiteAcousticNonlinearField_projected N mode hε α ℓ δ γ J Ω hpos) hComm
  intro t ht
  have hDer (s : ℝ) (hs : s ∈ Icc a t) :=
    hRate s ⟨hs.1, hs.2.trans ht.2⟩
  choose d hd hdle using hDer
  let d' (s : ℝ) := if h : s ∈ Icc a t then d s h else 0
  have hd' (s : ℝ) (hs : s ∈ Icc a t) :
      HasDerivAt (fun r => finiteAcousticTrialEnergy N m mode hε α ℓ δ γ J B (r, u r))
        (d' s) s := by
    simpa only [d', dite_eq_left hs] using hd s hs
  have hdle' (s : ℝ) (hs : s ∈ Ico a t) : d' s ≤ Cenergy := by
    have hs' := Ico_subset_Icc_self hs
    simpa only [d', dite_eq_left hs'] using hdle s hs'
  let Γ (s : ℝ) :=
    finiteAcousticTrialEnergy N m mode hε α ℓ δ γ J B (a, u a) + Cenergy * (s - a)
  have hΓ (s : ℝ) : HasDerivAt Γ Cenergy s := by
    simpa only [Γ, id_eq, mul_one, zero_add] using
      (((hasDerivAt_id s).sub_const a).const_mul Cenergy).const_add
        (finiteAcousticTrialEnergy N m mode hε α ℓ δ γ J B (a, u a))
  change finiteAcousticTrialEnergy N m mode hε α ℓ δ γ J B (t, u t) ≤ Γ t
  exact image_le_of_deriv_right_le_deriv_boundary (HasDerivAt.continuousOn hd')
    (fun s hs => (hd' s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (by simp only [Γ, sub_self, mul_zero, add_zero, le_refl])
    (HasDerivAt.continuousOn fun s _ => hΓ s)
    (fun s _ => (hΓ s).hasDerivWithinAt) hdle' ⟨ht.1, le_rfl⟩

end NLW
