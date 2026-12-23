module

public import NLW.Angular.InwardFirstPhysical
public import NLW.Angular.InwardSequence

import Mathlib.Tactic.NormNum

/-! # The sharp first inward bound at varying starts

Uniform positive time jets of the first spherical heat solution control the
completed first fast coefficient of each canonical history on its short slab.
-/

public section

open Set
open scoped ContDiff

namespace NLW
namespace InwardSequenceStage

open SlowProfile

/-- For canonical singleton histories based at possibly different times, the
positive time jets of the first heat solution give uniform chart jets of
its time derivative. The completed first fast coefficient has uniform jets
through time two, including at each base time. Both bounds persist at every
stage of the history. -/
theorem exists_uniform_first_jets_of_varying_starts
    {ι : Type*} {a J D D₁ d : ι → ℝ} {aStar : ℝ} {N Λ M : ℕ}
    (hN : 0 < N) (hΛ : 4 ≤ Λ) (c : ℕ → ℝ) (ℓ : ℝ)
    (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))
    (ha : ∀ u, a u ∈ Icc (1 / 2 : ℝ) 1) (ha₀ : ∀ u, 0 ≤ a u)
    (hD : ∀ u, 1 ≤ D u) (hJ : ∀ u, 12 * D u ≤ J u)
    (p : ∀ u k, InitialProfile (a u) (incidentLabels hN hΛ) ((P u).envelope k))
    (H₀ : ∀ u, InwardSmoothBackground (a u))
    (S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count))
    (hist : ∀ u, History (fun _ : Unit ↦ P u) (fun _ ↦ D₁ u) hN hΛ
      (fun _ ↦ p u) c ℓ M (S u))
    (E : ℕ → ℝ) (hE : ∀ m, 0 ≤ E m)
    (henv : ∀ u k m y, ‖iteratedFDeriv ℝ m ((P u).envelope k) y‖ ≤ E m)
    (hquarter : ∀ u k (j : AngularIndex N), ∀ t ∈ Ici (a u), ∀ y,
      |angularTemporal N j * incidentAmplitude N Λ ((P u).envelope k) y *
        burgIntegral (angularDamping N Λ j) t| ≤ 1 / 4)
    (hinit : ∀ u,
      let A := incidentLabels hN hΛ
      let V := fun k (_ : ℕ) ↦ (H₀ u).chart ((P u).centers k)
        (P u).chart_pos (P u).chart_lt (P u).chart_inside
      let F := fun k ↦ (p u k).firstInwardInput
      let Gb := radialPotentialCoeff (a u) c ℓ
      let R := fun k ↦ inwardResonantKnownResidual A ℓ 2 (F k) (V k) Gb
      ∃ hR : ∀ k, RapidProfile (a u) univ (R k).representative,
        let G := fun k ↦ inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ 2
          (inwardAxialPotentialUpdate A.P A.d Λ 2 (F k) (V k) Gb) (V k) Gb
          (IncidentLabels.incidentTransportVelocity hN hΛ ((P u).envelope_smooth k)
            ((P u).envelope_compact k) (hquarter u k) (ha₀ u) (hR k))
        S u 0 = initial (fun _ : Unit ↦ P u) (fun _ ↦ p u)
          (fun _ k ↦ G k 1) (fun _ k ↦ G k 2) (fun _ ↦ H₀ u))
    (B : ℕ → ℕ → ℝ) (hB : ∀ n m, 0 ≤ B n m)
    (hheat : ∀ u n m (w : List (Fin 3 × Fin 3)), w.length ≤ n →
      ∀ t ≥ a u, ∀ y : UnitSphere,
        |scaledSphereWord (J u) w (fun x ↦ iteratedDerivWithin (m + 1)
          (fun s ↦ (H₀ u).value (s, x)) (Ici (a u)) t) y| ≤ B n m) :
    ∀ n j : ℕ, ∃ Cfast Cheat : ℝ, 0 ≤ Cfast ∧ 0 ≤ Cheat ∧
      ∀ u r, r ≤ M → ∀ k (z : profileDomain (a u)),
        (kappaDerivation (a u) (((S u r).slow () 0).chart ((P u).centers k)
          (P u).chart_pos (P u).chart_lt (P u).chart_inside)).jetSeminorm n j z ≤ Cheat ∧
        (z.val.1 ≤ 2 → ((S u r).fast () k 1).jetSeminorm n j z ≤ Cfast) := by
  let I := Σ u, Fin (P u).count
  let A := incidentLabels hN hΛ
  let base (i : I) := a i.1
  let lam (i : I) := (P i.1).envelope i.2
  let V (i : I) (_ : ℕ) := (H₀ i.1).chart ((P i.1).centers i.2)
    (P i.1).chart_pos (P i.1).chart_lt (P i.1).chart_inside
  let F (i : I) := (p i.1 i.2).firstInwardInput
  let amp : ℝ := 245760 / ((Λ : ℝ) ^ 2 * N)
  let Q (m : ℕ) := ‖amp‖ * E m
  have hQ₀ (m : ℕ) : 0 ≤ Q m := mul_nonneg (norm_nonneg _) (hE m)
  have hAmp (i : I) (m : ℕ) (y : ℝ × ℝ) :
      ‖iteratedFDeriv ℝ m (incidentAmplitude N Λ (lam i)) y‖ ≤ Q m := by
    have he : incidentAmplitude N Λ (lam i) = fun x ↦ amp • lam i x := by
      funext x
      simp only [incidentAmplitude, amp, smul_eq_mul, div_mul_eq_mul_div]
    rw [he, iteratedFDeriv_const_smul_apply'
      (((P i.1).envelope_smooth i.2).contDiffAt.of_le (by simp)), norm_smul]
    exact mul_le_mul_of_nonneg_left (henv i.1 i.2 m y) (norm_nonneg _)
  have hQ := exists_uniform_jetSeminorm_incident_qIn hN hΛ
    (fun i : I ↦ p i.1 i.2) (fun i ↦ (ha i.1).1)
    (fun i ↦ (P i.1).envelope_smooth i.2) Q hQ₀ hAmp (fun i ↦ hquarter i.1 i.2)
  have hV (n j : ℕ) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ i : I, ∀ z : profileDomain (base i),
        (kappaDerivation (base i) (V i 0)).jetSeminorm n j z ≤ C := by
    obtain ⟨C, hC, hchart⟩ :=
      exists_uniform_jetSeminorm_kappaDerivation_first_heat_chart B hB n j
    refine ⟨C, hC, fun i z ↦ ?_⟩
    exact hchart (a := base) (J := fun i : I ↦ J i.1) (D := fun i : I ↦ D i.1)
      (fun i ↦ (P i.1).centers i.2) (fun i ↦ hD i.1) (fun i ↦ hJ i.1)
      (fun i t y ↦ (H₀ i.1).value (t, y)) (fun i ↦ (H₀ i.1).value)
      (fun i ↦ (H₀ i.1).smooth) (fun _ _ _ _ ↦ rfl) (fun i ↦ hheat i.1) i z
  obtain ⟨hR, hfirst⟩ := exists_uniform_jetSeminorm_inward_first_order hN hΛ
    (a := base) (fun i : I ↦ p i.1 i.2) F V c ℓ (fun i ↦ ha i.1)
    (fun i ↦ (P i.1).envelope_smooth i.2) (fun i ↦ (P i.1).envelope_compact i.2)
    Q hAmp (fun i ↦ hquarter i.1 i.2)
    (fun i ↦ by simp [F, InitialProfile.firstInwardInput])
    (fun i ↦ by simp [F, InitialProfile.firstInwardInput])
    (fun i z _ hq ↦ inwardBackgroundProfile_apply_of_ne_zero ((P i.1).centers i.2)
      (P i.1).chart_pos (P i.1).chart_lt (P i.1).chart_inside (H₀ i.1).smooth z hq)
    hQ hV
  let G (i : I) := inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ 2
    (inwardAxialPotentialUpdate A.P A.d Λ 2 (F i) (V i) (radialPotentialCoeff (base i) c ℓ))
    (V i) (radialPotentialCoeff (base i) c ℓ)
    (IncidentLabels.incidentTransportVelocity hN hΛ ((P i.1).envelope_smooth i.2)
      ((P i.1).envelope_compact i.2) (hquarter i.1 i.2) (ha₀ i.1) (hR i))
  have hstage₀ (u : ι) : S u 0 = initial (fun _ : Unit ↦ P u) (fun _ ↦ p u)
      (fun _ k ↦ G ⟨u, k⟩ 1) (fun _ k ↦ G ⟨u, k⟩ 2) (fun _ ↦ H₀ u) := by
    obtain ⟨_, hs⟩ := hinit u
    exact hs
  intro n j
  obtain ⟨Cfast, hCfast, hfast⟩ := hfirst n j
  obtain ⟨Cheat, hCheat, hslow⟩ := hV n j
  refine ⟨Cfast, Cheat, hCfast, hCheat, fun u r hr k z ↦ ?_⟩
  obtain ⟨hf, hh⟩ :=
    (hist u).agree_completed (fun _ : Unit ↦ P u) (Nat.zero_le r) hr
  constructor
  · rw [hh () 0 le_rfl, hstage₀ u, initial_slow_zero]
    exact hslow ⟨u, k⟩ z
  · intro hz
    rw [hf () k 1 le_rfl, hstage₀ u, initial_fast_one]
    exact hfast ⟨u, k⟩ z hz

end InwardSequenceStage
end NLW
