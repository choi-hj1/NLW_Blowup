module

public import NLW.Angular.InwardSequence

import NLW.Angular.InwardOffSupportStep
import NLW.Angular.InwardResidualHeat
import NLW.Angular.OffIncidentSolution
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Distance weights for a common inward history

Polynomial distance weights on the seed fast potentials persist under the
exact axial, characteristic, and nonresonant updates of the history.
-/

public section

open Set
open scoped ContDiff

namespace NLW

open SlowProfile

namespace InwardSequenceStage

variable {ι : Type*} {a aStar : ℝ} {J D d D₁ : ι → ℝ} {N Λ : ℕ}
variable {hN₀ : 0 < N} {hΛ : 4 ≤ Λ}
variable (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))
variable {p : ∀ u k, InitialProfile a (incidentLabels hN₀ hΛ) ((P u).envelope k)}
variable {c : ℕ → ℝ} {ℓ : ℝ}
variable (K : ∀ u, Fin (P u).count → Set (ℝ × ℝ))

private theorem step_fast_distance {r : ℕ}
    {S T : InwardSequenceStage a (fun u ↦ (P u).count)}
    (ha : a ∈ Icc (1 / 2 : ℝ) 1) (hD : ∀ u, 1 ≤ D u) (hJ : ∀ u, 12 * D u ≤ J u)
    (hD₁ : ∀ u, 1 ≤ D₁ u)
    (B : ℕ → ℝ)
    (hB : ∀ u k n y, ‖iteratedFDeriv ℝ n ((P u).envelope k) y‖ ≤ B n)
    (prev : Bounds P D₁ (incidentLabels hN₀ hΛ) p r S)
    (next : Bounds P D₁ (incidentLabels hN₀ hΛ) p (r + 1) T)
    (step : Step P D₁ hN₀ hΛ c ℓ (r + 3) S T)
    (hprev : ∀ n j b s : ℕ, ∃ C ≥ (0 : ℝ), ∀ u k m, m ≤ r + 2 →
      ∀ l ≤ n, ∀ w ≤ j, ∀ z : profileDomain a, profileSlowWeight (K u k) b s z *
        (S.fast u k m).jetSeminorm l w z ≤ C * D₁ u ^ (8 * m)) :
    ∀ n j b s : ℕ, ∃ C ≥ (0 : ℝ), ∀ u k m, m ≤ (r + 1) + 2 →
      ∀ l ≤ n, ∀ w ≤ j, ∀ z : profileDomain a, profileSlowWeight (K u k) b s z *
        (T.fast u k m).jetSeminorm l w z ≤ C * D₁ u ^ (8 * m) := by
  classical
  let i := r + 3
  have hi : 2 ≤ i := by omega
  let A := incidentLabels hN₀ hΛ
  have ha₀ : 0 ≤ a := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans ha.1
  let I := Σ u : ι, Fin (P u).count
  let scale (x : I) := D₁ x.1
  let core (x : I) := K x.1 x.2
  let lam (x : I) := (P x.1).envelope x.2
  let F (x : I) := Function.update (S.fast x.1 x.2) i (0 : SlowProfile a)
  let H (x : I) (m : ℕ) := (T.slow x.1 m).chart ((P x.1).centers x.2)
    (P x.1).chart_pos (P x.1).chart_lt (P x.1).chart_inside
  let Gb := radialPotentialCoeff a c ℓ
  let Fa (x : I) := inwardAxialPotentialUpdate A.P A.d Λ i (F x) (H x) Gb
  let R (x : I) := inwardResonantKnownResidual A ℓ i (F x) (H x) Gb
  obtain ⟨haStep, hq, hR, hupdate, _⟩ := step.fast_update
  let U (x : I) := IncidentLabels.incidentTransportVelocity hN₀ hΛ
    ((P x.1).envelope_smooth x.2) ((P x.1).envelope_compact x.2) (hq x.1 x.2) haStep (hR x.1 x.2)
  let Fr (x : I) := inwardResonantPotentialUpdate A.d i (Fa x) (U x)
  have hprincipal (x : I) :
      T.fast x.1 x.2 = inwardPrincipalUpdate A.P A.d Λ A.P_pos A.d_pos ℓ i (Fr x) (H x) Gb :=
    hupdate x.1 x.2
  have hF₀ (x : I) : F x 0 = (p x.1 x.2).F0 :=
    (Function.update_of_ne (by omega : 0 ≠ i) _ _).trans (prev.leading x.1 x.2)
  have hAngular (x : I) (z : profileDomain a) (q : WaveLattice) (hq₀ : q.1 = 0) :
      F x 0 z q = 0 := by
    rw [hF₀]
    exact not_not.mp fun h ↦ ((p x.1 x.2).support_F0 z h).2.1 hq₀
  have hIncident (x : I) :
      profilePrincipal (inwardProfileOperators a A.P A.d Λ) (F x 0) = 0 :=
    hF₀ x ▸ (p x.1 x.2).profilePrincipal_F0_eq_zero
  have hH₀ (x : I) (m : ℕ) (z : profileDomain a) (q : WaveLattice) (hq₀ : q ≠ 0) :
      H x m z q = 0 :=
    inwardBackgroundProfile_apply_of_ne_zero _ _ _ _ (T.slow x.1 m).smooth z hq₀
  have hF (n j b s : ℕ) : ∃ C ≥ (0 : ℝ), ∀ x : I, ∀ z : profileDomain a,
      ∀ m < i, ∀ l ≤ n, ∀ w ≤ j, profileSlowWeight (core x) b s z *
        (F x m).jetSeminorm l w z ≤ C * scale x ^ (8 * m) := by
    obtain ⟨C, hC, hb⟩ := hprev n j b s
    refine ⟨C, hC, fun x z m hm l hl w hw ↦ ?_⟩
    have he : F x m = S.fast x.1 x.2 m := Function.update_of_ne hm.ne _ _
    rw [he]
    exact hb x.1 x.2 m (by omega) l hl w hw z
  obtain ⟨L, hL, hTransfer⟩ := exists_jetSeminorm_inwardChartSlowPotential_le
  have hH (n j b : ℕ) : ∃ C ≥ (0 : ℝ), ∀ x : I, ∀ z : profileDomain a,
      ∀ m ≤ i - 2, ∀ l ≤ n, ∀ w ≤ j,
        (H x m).jetSeminorm l w z ≤ C * scale x ^ (8 * m + 2) /
          (1 + z.val.1 / scale x ^ 2) ^ b := by
    choose C hC hb using fun l : ℕ ↦ next.slow_jets l b
    let total := ∑ l ∈ Finset.range (n + 1), L l * C l
    have hLC (l : ℕ) : 0 ≤ L l * C l := mul_nonneg (hL l) (hC l)
    refine ⟨total, Finset.sum_nonneg fun l _ ↦ hLC l, fun x z m hm l hl w _ ↦ ?_⟩
    let W (t : ℝ) := C l * scale x ^ (8 * m + 2) / (1 + t / scale x ^ 2) ^ b
    have hW (t : ℝ) (ht : a ≤ t) : 0 ≤ W t := by
      have ht₀ := ha₀.trans ht
      have hCl := hC l
      have hd₀ : 0 ≤ scale x := zero_le_one.trans (hD₁ x.1)
      dsimp only [W]
      positivity
    refine (hTransfer (hD x.1) (hJ x.1) ((P x.1).centers x.2) (T.slow x.1 m).smooth
      (fun _ _ _ ↦ rfl) W hW l w (hb l x.1 m (by omega)) z).trans ?_
    have ht₀ := ha₀.trans z.property.1
    have hd₀ : 0 ≤ scale x := zero_le_one.trans (hD₁ x.1)
    dsimp only [W]
    rw [← mul_div_assoc, ← mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun k _ ↦ hLC k) (Finset.mem_range.mpr (by omega))) (by positivity))
      (by positivity)
  let amp (n : ℕ) := |245760 / ((Λ : ℝ) ^ 2 * N)| * B n
  have hAmp (x : I) (n : ℕ) (y : ℝ × ℝ) :
      ‖iteratedFDeriv ℝ n (incidentAmplitude N Λ (lam x)) y‖ ≤ amp n := by
    have he : incidentAmplitude N Λ (lam x) =
        fun y ↦ (245760 / ((Λ : ℝ) ^ 2 * N)) • lam x y := by
      funext y
      simp only [incidentAmplitude, smul_eq_mul, div_mul_eq_mul_div]
    rw [he, iteratedFDeriv_const_smul_apply'
      (((P x.1).envelope_smooth x.2).contDiffAt.of_le (by simp)), norm_smul]
    exact mul_le_mul_of_nonneg_left (hB x.1 x.2 n y) (abs_nonneg _)
  obtain ⟨hRapid, hCorrections⟩ := exists_uniform_spatial_jetSeminorm_inward_fast_corrections
    (a := fun _ : I ↦ a) (D := scale) (S := core) (lam := lam) hN₀ hΛ hi
    (fun _ ↦ ha) (fun x ↦ hD₁ x.1)
    (fun x ↦ (P x.1).envelope_smooth x.2) (fun x ↦ (P x.1).envelope_compact x.2)
    amp hAmp (fun x ↦ hq x.1 x.2) ℓ c F H hAngular hIncident hH₀ hF hH
  let Uweighted (x : I) := IncidentLabels.incidentTransportVelocity hN₀ hΛ
    ((P x.1).envelope_smooth x.2) ((P x.1).envelope_compact x.2) (hq x.1 x.2) ha₀
    (show RapidProfile a (core x) (R x).representative from hRapid x)
  have hU (x : I) : U x = Uweighted x := by
    apply SlowProfile.ext
    intro z q
    dsimp only [U, Uweighted]
    rw [IncidentLabels.incident_transport_velocity_apply,
      IncidentLabels.incident_transport_velocity_apply, IncidentLabels.off_incident_velocity_apply,
      IncidentLabels.off_incident_velocity_apply]
  have hsuccessor (x : I) : T.fast x.1 x.2 =
      inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ i (Fa x) (H x) Gb (Uweighted x) := by
    rw [← hU x]
    exact hupdate x.1 x.2
  have hFr_eq (x : I) (m : ℕ) (hm : m ≠ i - 1) : Fr x m = F x m := by
    dsimp only [Fr, Fa, inwardResonantPotentialUpdate, inwardAxialPotentialUpdate]
    rw [Function.update_of_ne hm, Function.update_of_ne hm]
  have hFr_top (x : I) : Fr x i = 0 :=
    (hFr_eq x i (by omega)).trans (Function.update_self _ _ _)
  have hFr_pred (x : I) : Fr x (i - 1) = T.fast x.1 x.2 (i - 1) := by
    rw [hprincipal x, inwardPrincipalUpdate_of_ne A.P_pos A.d_pos ℓ (Fr x) (H x) Gb
      (by omega : i - 1 ≠ i)]
  have hsame (x : I) (n j b s : ℕ) (z : profileDomain a) :
      profileSlowWeight (core x) b s z * (Fr x (i - 1)).jetSeminorm n j z ≤
        profileSlowWeight (core x) b s z *
          (F x (i - 1)).jetSeminorm n j z +
        profileSlowWeight (core x) b s z *
          (Fa x (i - 1) - F x (i - 1)).jetSeminorm n j z +
        profileSlowWeight (core x) b s z *
          (T.fast x.1 x.2 (i - 1) - Fa x (i - 1)).jetSeminorm n j z := by
    have hw : 0 ≤ profileSlowWeight (core x) b s z :=
      zero_le_one.trans (one_le_profile_slow_weight _ _ _ _)
    calc
      _ ≤ profileSlowWeight (core x) b s z *
          ((F x (i - 1)).jetSeminorm n j z +
            (Fa x (i - 1) - F x (i - 1)).jetSeminorm n j z +
            (T.fast x.1 x.2 (i - 1) - Fa x (i - 1)).jetSeminorm n j z) := by
        apply mul_le_mul_of_nonneg_left _ hw
        rw [hFr_pred x]
        have hFa_le : (Fa x (i - 1)).jetSeminorm n j z ≤
            (F x (i - 1)).jetSeminorm n j z +
              (Fa x (i - 1) - F x (i - 1)).jetSeminorm n j z := by
          simpa only [add_sub_cancel] using
            jetSeminorm_add_le (F x (i - 1)) (Fa x (i - 1) - F x (i - 1)) n j z
        calc
          _ = (Fa x (i - 1) + (T.fast x.1 x.2 (i - 1) - Fa x (i - 1))).jetSeminorm n j z := by
            rw [add_sub_cancel]
          _ ≤ _ := (jetSeminorm_add_le (Fa x (i - 1)) _ n j z).trans (add_le_add hFa_le le_rfl)
      _ = _ := by rw [mul_add, mul_add]
  have hFr (n j b s : ℕ) : ∃ C ≥ (0 : ℝ), ∀ x : I, ∀ z : profileDomain a,
      ∀ m < i, ∀ l ≤ n, ∀ w ≤ j, profileSlowWeight (core x) b s z *
        (Fr x m).jetSeminorm l w z ≤ C * scale x ^ (8 * m) := by
    obtain ⟨C, hC, hOld⟩ := hF n j b s
    choose E hE hNew using fun l w : ℕ ↦ hCorrections l w b s
    let total := ∑ l ∈ Finset.range (n + 1), ∑ w ∈ Finset.range (j + 1), E l w
    have htotal : 0 ≤ total :=
      Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun w _ ↦ hE l w
    refine ⟨C + 2 * total, add_nonneg hC (mul_nonneg zero_le_two htotal), ?_⟩
    intro x z m hm l hl w hw
    have hd₀ : 0 ≤ scale x := zero_le_one.trans (hD₁ x.1)
    by_cases he : m = i - 1
    · subst m
      have hEtotal : E l w ≤ total :=
        (Finset.single_le_sum (fun v _ ↦ hE l v) (Finset.mem_range.mpr (Nat.lt_succ_of_le hw))).trans
          (Finset.single_le_sum (fun l _ ↦ Finset.sum_nonneg fun w _ ↦ hE l w)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hl)))
      have hnew : profileSlowWeight (core x) b s z *
            (Fa x (i - 1) - F x (i - 1)).jetSeminorm l w z ≤ E l w * scale x ^ (8 * (i - 1)) ∧
          profileSlowWeight (core x) b s z *
            (T.fast x.1 x.2 (i - 1) - Fa x (i - 1)).jetSeminorm l w z ≤ E l w * scale x ^ (8 * (i - 1)) := by
        rw [hsuccessor x]
        exact hNew l w x z
      have hbd := mul_le_mul_of_nonneg_right hEtotal (pow_nonneg hd₀ (8 * (i - 1)))
      exact (hsame x l w b s z).trans
        ((add_le_add (add_le_add (hOld x z _ hm l hl w hw) (hnew.1.trans hbd))
          (hnew.2.trans hbd)).trans_eq (by ring))
    · rw [hFr_eq x m he]
      exact (hOld x z m hm l hl w hw).trans (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right (mul_nonneg zero_le_two htotal)) (pow_nonneg hd₀ _))
  intro n j b s
  obtain ⟨C, hC, hOld⟩ := hFr n j b s
  choose E hE hTop using fun l w : ℕ ↦
    exists_uniform_spatial_jetSeminorm_inward_principal_update
      (a := fun _ : I ↦ a) (D := scale) (S := core) A.P_pos A.d_pos (Λ := Λ) hi
      (fun _ ↦ ha₀) (fun x ↦ hD₁ x.1) ℓ c Fr H hFr_top hH₀ hFr hH l w b s
  let total := ∑ l ∈ Finset.range (n + 1), ∑ w ∈ Finset.range (j + 1), E l w
  have htotal : 0 ≤ total :=
    Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun w _ ↦ hE l w
  refine ⟨C + total, add_nonneg hC htotal, ?_⟩
  intro u k m hm l hl w hw z
  let x : I := ⟨u, k⟩
  have hd₀ : 0 ≤ scale x := zero_le_one.trans (hD₁ u)
  change profileSlowWeight (core x) b s z * (T.fast x.1 x.2 m).jetSeminorm l w z ≤
    (C + total) * scale x ^ (8 * m)
  rw [hprincipal x]
  by_cases he : m = i
  · subst m
    have hEtotal : E l w ≤ total :=
      (Finset.single_le_sum (fun v _ ↦ hE l v) (Finset.mem_range.mpr (Nat.lt_succ_of_le hw))).trans
        (Finset.single_le_sum (fun l _ ↦ Finset.sum_nonneg fun w _ ↦ hE l w)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hl)))
    exact (hTop l w x z).trans (mul_le_mul (hEtotal.trans (le_add_of_nonneg_left hC))
      (pow_le_pow_right₀ (hD₁ u) (by omega)) (pow_nonneg hd₀ _) (add_nonneg hC htotal))
  · rw [inwardPrincipalUpdate_of_ne A.P_pos A.d_pos ℓ (Fr x) (H x) Gb he]
    exact (hOld x z m (by omega) l hl w hw).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right htotal) (pow_nonneg hd₀ _))

/-- The fast coefficients at every stage of the given history retain the
seed's polynomial distance weights, with all time and lattice weights.
The constants are uniform in the packet family. The heat charts use
the spatially uniform bounds at their own time scale from the history. -/
theorem History.exists_weighted_fast_jets_of_seed {M : ℕ}
    {S : ℕ → InwardSequenceStage a (fun u ↦ (P u).count)}
    (hist : History P D₁ hN₀ hΛ p c ℓ M S)
    (ha : a ∈ Icc (1 / 2 : ℝ) 1) (hD : ∀ u, 1 ≤ D u) (hJ : ∀ u, 12 * D u ≤ J u)
    (hD₁ : ∀ u, 1 ≤ D₁ u)
    (B : ℕ → ℝ)
    (hB : ∀ u k n y, ‖iteratedFDeriv ℝ n ((P u).envelope k) y‖ ≤ B n)
    (hseed : ∀ n j b s : ℕ, ∃ C ≥ (0 : ℝ), ∀ u k m, m ≤ 2 →
      ∀ l ≤ n, ∀ w ≤ j, ∀ z : profileDomain a, profileSlowWeight (K u k) b s z *
        ((S 0).fast u k m).jetSeminorm l w z ≤ C * D₁ u ^ (8 * m)) :
    ∀ r ≤ M, ∀ n j b s : ℕ, ∃ C ≥ (0 : ℝ), ∀ u k m, m ≤ r + 2 →
      ∀ l ≤ n, ∀ w ≤ j, ∀ z : profileDomain a, profileSlowWeight (K u k) b s z *
        ((S r).fast u k m).jetSeminorm l w z ≤ C * D₁ u ^ (8 * m) := by
  intro r
  induction r with
  | zero => exact fun _ ↦ hseed
  | succ r ih =>
    intro hr
    exact step_fast_distance P K ha hD hJ hD₁ B hB (hist.bounds r (by omega))
      (hist.bounds (r + 1) hr) (hist.step r (by omega)) (ih (by omega))

end InwardSequenceStage

end NLW
