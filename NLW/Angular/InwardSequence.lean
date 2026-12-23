module

public import NLW.Angular.InwardOneStep

import NLW.Angular.InwardUniformHeat
import NLW.Angular.InwardResonanceStep
import NLW.Angular.InwardResidualFast
import NLW.Angular.InwardResidualHeat
import NLW.Angular.FirstInwardCancellation
import NLW.Angular.LineRapid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Finite sequences of weighted inward packet coefficients

Stage zero has the completed incident potential and first correction, the
nonresonant part of the second correction, and the prescribed first background.
The transition from stage r to stage r+1 solves the equation of order r+3.
-/

public section

open Set
open scoped BigOperators ContDiff

namespace NLW

open SlowProfile

noncomputable section

/-- The fast chart potentials and slow spherical backgrounds at an inward stage. -/
structure InwardSequenceStage {ι : Type*} (a : ℝ) (packetCount : ι → ℕ) where
  /-- The fast potential coefficients in each packet chart. -/
  fast : ∀ u, Fin (packetCount u) → ℕ → SlowProfile a
  /-- The real ambient representatives of the slow coefficients. -/
  slow : ι → ℕ → InwardSmoothBackground a

private theorem radial_potential_succ_jet_le (c : ℕ → ℝ) (ℓ : ℝ) (m k w : ℕ)
    {a : ℝ} (z : profileDomain a) (hz : 0 ≤ z.val.1) :
    (radialPotentialCoeff a c ℓ m).jetSeminorm (k + 1) w z ≤
      (|c (m / 2 + 1) * ℓ ^ (m / 2 + 1) / 2| * ((m / 2).descFactorial k : ℝ)) *
        (1 + z.val.1) ^ m := by
  let f := radialProfilePotentialCoeff c ℓ m
  let pr := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  have hf := contDiff_radialProfilePotentialCoeff c ℓ m
  rw [radialPotentialCoeff, kappaZeroMode, jetSeminorm_zeroMode_eq_norm_iteratedFDerivWithin]
  change ‖iteratedFDerivWithin ℝ (k + 1) (Complex.ofRealLI ∘ (f ∘ pr)) _ z‖ ≤ _
  rw [Complex.ofRealLI.norm_iteratedFDerivWithin_comp_left
    ((hf.comp pr.contDiff).contDiffOn z z.property) (uniqueDiffOn_profile_domain a) z.property (by simp)]
  have hdom : pr ⁻¹' Ici a = profileDomain a := by
    ext x
    simp [profileDomain, pr]
  have hcomp := pr.iteratedFDerivWithin_comp_right (x := z.val) (i := k + 1)
    hf.contDiffOn (uniqueDiffOn_Ici a) (hdom.symm ▸ uniqueDiffOn_profile_domain a)
    z.property.1 (by simp)
  rw [hdom] at hcomp
  rw [hcomp]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hpr : ‖pr‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro y
    rw [one_mul]
    exact norm_fst_le y
  refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hpr)).trans ?_
  change ‖iteratedFDerivWithin ℝ (k + 1) f (Ici a) z.val.1‖ ≤ _
  rw [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin, iteratedDerivWithin_succ']
  have he (t : ℝ) (ht : t ∈ Ici a) : derivWithin f (Ici a) t =
      if m % 2 = 0 then (c (m / 2 + 1) * ℓ ^ (m / 2 + 1) / 2) * t ^ (m / 2) else 0 := by
    rw [(hasDerivAt_radialProfilePotentialCoeff c ℓ m t).hasDerivWithinAt.derivWithin
      ((uniqueDiffOn_Ici a) t ht)]
    split <;> ring
  rw [iteratedDerivWithin_congr he z.property.1]
  by_cases hm : m % 2 = 0
  · simp only [ite_eq_left hm]
    rw [iteratedDerivWithin_const_mul_field, iteratedDerivWithin_pow z.property.1
      (uniqueDiffOn_Ici a), Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤
        ((m / 2).descFactorial k : ℝ) * z.val.1 ^ (m / 2 - k)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ hz (by linarith) _).trans
        (pow_le_pow_right₀ (by linarith) (by omega))) (by positivity)
  · simp only [ite_eq_right hm]
    change ‖iteratedDerivWithin k (0 : ℝ → ℝ) (Ici a) z.val.1‖ ≤ _
    rw [iteratedDerivWithin_const_zero, norm_zero]
    positivity

private theorem exists_inward_radial_succ_jet_budget (c : ℕ → ℝ) (ℓ : ℝ) (i n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {a : ℝ} (z : profileDomain a), 0 ≤ z.val.1 →
      ∀ m ≤ i, ∀ k ≤ n, ∀ w,
        (radialPotentialCoeff a c ℓ m).jetSeminorm (k + 1) w z ≤ C * (1 + z.val.1) ^ m := by
  let B (m : ℕ) := |c (m / 2 + 1) * ℓ ^ (m / 2 + 1) / 2| * (1 + (m / 2 : ℕ) : ℝ) ^ n
  have hB (m : ℕ) : 0 ≤ B m := by dsimp only [B]; positivity
  refine ⟨∑ m ∈ Finset.range (i + 1), B m, Finset.sum_nonneg fun m _ ↦ hB m, ?_⟩
  intro a z hz m hm k hk w
  refine (radial_potential_succ_jet_le c ℓ m k w z hz).trans ?_
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  refine (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)).trans
    (Finset.single_le_sum (fun m _ ↦ hB m) (Finset.mem_range.mpr (by omega)))
  have hdesc : ((m / 2).descFactorial k : ℝ) ≤ ((m / 2 : ℕ) : ℝ) ^ k := by
    exact_mod_cast Nat.descFactorial_le_pow (m / 2) k
  exact hdesc.trans ((pow_le_pow_left₀ (by positivity) (by linarith) _).trans
    (pow_le_pow_right₀ (le_add_of_nonneg_right (by positivity)) hk))

-- The induction changes the jet constants at each step. Choose the transport
-- threshold from the frequency bounds before introducing those constants.
-- The exported one-step quantifiers allow a separate threshold for each jet
-- budget. Use its construction directly on the rest of the common slab.
private theorem weighted_packet_step_common_slab {ι : Type*} {N Λ : ℕ}
    (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) :
    ∃ δ > (0 : ℝ), ∀ {i : ℕ} (hi : 2 ≤ i) (c : ℕ → ℝ) (ℓ : ℝ)
      (CF : ℕ → ℕ → ℕ → ℝ) (CH : ℕ → ℕ → ℝ) (B : ℕ → ℝ)
      (hCF : ∀ n j b, 0 ≤ CF n j b) (hCH : ∀ n b, 0 ≤ CH n b), ∀ {a : ℝ} (ha : a ∈ Icc (1 / 2 : ℝ) 1) (hstart : 1 - δ ≤ a)
      {aStar : ℝ} {J D D₁ d : ι → ℝ}
      (hD : ∀ u, 1 ≤ D u) (hJ : ∀ u, 12 * D u ≤ J u) (hD₁ : ∀ u, 1 ≤ D₁ u)
      (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))
      (hB : ∀ u k m y, ‖iteratedFDeriv ℝ m ((P u).envelope k) y‖ ≤ B m),
      let hN₀ : 0 < N := (by decide : 0 < (56033280 : ℕ)).trans_le hN
      let A := incidentLabels hN₀ hΛ
      ∀ (p₀ : ∀ u k, InitialProfile a A ((P u).envelope k))
        (F : ∀ u, Fin (P u).count → ℕ → SlowProfile a)
        (H : ι → ℕ → InwardSmoothBackground a),
        (∀ u k, F u k 0 = (p₀ u k).F0) →
        (∀ u k, nonresonantModes A.P A.d Λ (F u k (i - 1)) = F u k (i - 1)) →
        (∀ n j b u k m, m < i → ∀ l ≤ n, ∀ w ≤ j, ∀ z : profileDomain a,
          (F u k m).jetSeminorm l w z ≤ CF n j b * D₁ u ^ (8 * m) / (1 + z.val.1) ^ b) →
        (∀ n b u m, m + 2 < i → ∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ n →
          ∀ t ≥ a, ∀ y : UnitSphere,
            |scaledSphereWord (J u) w (fun x ↦ iteratedDerivWithin l
              (fun s ↦ (H u m).value (s, x)) (Ici a) t) y| ≤
                CH n b * D₁ u ^ (8 * m + 2) / (1 + t / D₁ u ^ 2) ^ b) →
        let source := fun u ↦ inwardStepHeatSource (P u) A c ℓ i (F u) (H u)
        let heat := fun u ↦ angularHeatInverse (1 / (2 * J u)) (D₁ u ^ 2) a (source u)
        ∃ (G : ι → InwardSmoothBackground a),
          let H' := fun u ↦ Function.update (H u) (i - 2) (G u)
          let V := fun u k m ↦ (H' u m).chart ((P u).centers k)
            (P u).chart_pos (P u).chart_lt (P u).chart_inside
          let Gb := radialPotentialCoeff a c ℓ
          let Fz := fun u k ↦ Function.update (F u k) i 0
          let R := fun u k ↦ inwardResonantKnownResidual A ℓ i (Fz u k) (V u k) Gb
          let Fa := fun u k ↦ inwardAxialPotentialUpdate A.P A.d Λ i (Fz u k) (V u k) Gb
          (∀ u t, a ≤ t → ∀ y : UnitSphere,
            (G u).value (t, y) = heat u t y ∧
              HasDerivWithinAt (fun s ↦ (G u).value (s, y))
                (source u t y + (1 / (2 * J u)) ^ 2 *
                  sphereLaplacian (fun x ↦ (G u).value (t, x)) y) (Ici a) t) ∧
          (∀ n b, ∃ M ≥ (0 : ℝ), ∀ u l (w : List (Fin 3 × Fin 3)), l + w.length ≤ n →
            ∀ t ≥ a, ∀ y : UnitSphere,
              |scaledSphereWord (J u) w (fun x ↦ iteratedDerivWithin l
                (fun s ↦ (G u).value (s, x)) (Ici a) t) y| ≤
                M * D₁ u ^ (8 * (i - 2) + 2) / (1 + t / D₁ u ^ 2) ^ b) ∧
          (∀ n j b, ∃ Q ≥ (0 : ℝ), ∀ u k (z : profileDomain a),
            (V u k (i - 2)).jetSeminorm n j z ≤
              Q * D₁ u ^ (8 * (i - 2) + 2) / (1 + z.val.1 / D₁ u ^ 2) ^ b) ∧
          ∃ (hquarter : ∀ u k (r : AngularIndex N), ∀ t ∈ Ici a, ∀ y,
              |angularTemporal N r * incidentAmplitude N Λ ((P u).envelope k) y *
                burgIntegral (angularDamping N Λ r) t| ≤ 1 / 4)
            (hR : ∀ u k, RapidProfile a univ (R u k).representative),
          let F' := fun u k ↦ inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ i
            (Fa u k) (V u k) Gb (IncidentLabels.incidentTransportVelocity hN₀ hΛ
              ((P u).envelope_smooth k) ((P u).envelope_compact k) (hquarter u k)
              ((by norm_num : (0 : ℝ) ≤ 1 / 2).trans ha.1) (hR u k))
          (∀ u k m, m < i - 1 → F' u k m = F u k m) ∧
          (∀ u k y q, (F' u k (i - 1) - Fa u k (i - 1))
            ⟨(a, y), le_rfl, mem_univ _⟩ q = 0) ∧
          (∀ u k, nonresonantModes A.P A.d Λ (F' u k i) = F' u k i) ∧
          (∀ n j b, ∃ C ≥ (0 : ℝ), ∀ u k (z : profileDomain a),
            (F' u k (i - 1)).jetSeminorm n j z ≤ C * D₁ u ^ (8 * (i - 1)) / (1 + z.val.1) ^ b ∧
            (F' u k i).jetSeminorm n j z ≤ C * D₁ u ^ (8 * (i - 1)) / (1 + z.val.1) ^ b) := by
  obtain ⟨δ, hδ, hQuarter⟩ := exists_incident_line_quarter_slab hΛ hN
  refine ⟨δ, hδ, ?_⟩
  intro i hi c ℓ CF CH B hCF hCH a ha hstart aStar J D D₁ d hD hJ hD₁ P hB hN₀ A p₀ F H hF₀ hnonres hF hH
  obtain ⟨δ', _, atStepSlab⟩ :=
    exists_weighted_inward_packet_one_step hN hΛ hi c ℓ CF CH B hCF hCH
  by_cases hstart' : 1 - δ' ≤ a
  · exact atStepSlab ha hstart' hD hJ hD₁ P hB p₀ F H hF₀ hnonres hF hH
  intro source heat
  have ha₀ : 0 ≤ a := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans ha.1
  have hz₀ (z : profileDomain a) : 0 ≤ z.val.1 := ha₀.trans z.property.1
  obtain ⟨M, Q, hM, hQ, hHeat⟩ := exists_uniform_inward_residual_heat_step_of_packet_geometry
    i A.d hi c ℓ (fun n b ↦ CF n 1 b) CH (fun n b ↦ hCF n 1 b) hCH
  have hsolve (u : ι) :=
    hHeat ha₀ (hD u) (hJ u) (hD₁ u) A.P Λ (P u).centers (P u).packets (P u).geometry
      (F u) (fun m ↦ (H u m).value) (fun m ↦ (H u m).smooth)
      (fun n b k m hm l hl w hw z ↦ hF n 1 b u k m (by omega) l hl w hw z)
      (fun n b m hm ↦ hH n b u m hm)
  choose g hg hmatch hjets hchart using fun u ↦ (hsolve u).2
  let G (u : ι) : InwardSmoothBackground a := ⟨g u, hg u⟩
  refine ⟨G, ?_⟩
  dsimp only
  let H' := fun u ↦ Function.update (H u) (i - 2) (G u)
  let V := fun u k m ↦ (H' u m).chart ((P u).centers k)
    (P u).chart_pos (P u).chart_lt (P u).chart_inside
  let Gb := radialPotentialCoeff a c ℓ
  let Fz := fun u k ↦ Function.update (F u k) i (0 : SlowProfile a)
  have hnew (n b w : ℕ) (u : ι) (k : Fin (P u).count) (z : profileDomain a) :
      (V u k (i - 2)).jetSeminorm n w z ≤
        Q n b * D₁ u ^ (8 * (i - 2) + 2) / (1 + z.val.1 / D₁ u ^ 2) ^ b := by
    change ((H' u (i - 2)).chart _ _ _ _).jetSeminorm n w z ≤ _
    rw [show H' u (i - 2) = G u from Function.update_self _ _ _]
    exact hchart u n b w ((P u).centers k) z
  refine ⟨?_, fun n b ↦ ⟨M n b, hM n b, fun u ↦ hjets u n b⟩,
    fun n j b ↦ ⟨Q n b, hQ n b, fun u k z ↦ hnew n b j u k z⟩, ?_⟩
  · intro u t ht y
    have he : ∀ s ≥ a, ∀ x : UnitSphere, (G u).value (s, x) = heat u s x := hmatch u
    have hLap : sphereLaplacian (fun x : UnitSphere ↦ (G u).value (t, x)) =
        sphereLaplacian (heat u t) := congrArg sphereLaplacian (funext (he t ht))
    have hderiv : HasDerivWithinAt (fun s ↦ heat u s y)
        (source u t y + (1 / (2 * J u)) ^ 2 * sphereLaplacian (heat u t) y) (Ici a) t :=
      (hsolve u).1 t ht y
    exact ⟨he t ht y, hLap ▸ hderiv.congr (fun s hs ↦ he s hs y) (he t ht y)⟩
  have hq (u : ι) (k : Fin (P u).count) (r : AngularIndex N) (t : ℝ) (ht : t ∈ Ici a) (y : ℝ × ℝ) :
      |angularTemporal N r * incidentAmplitude N Λ ((P u).envelope k) y *
        burgIntegral (angularDamping N Λ r) t| ≤ 1 / 4 :=
    hQuarter a hstart _ ((P u).envelope_range k) r t ht y
  let I := Σ u : ι, Fin (P u).count
  let f (x : I) := Fz x.1 x.2
  let v (x : I) := V x.1 x.2
  have hv₀ (x : I) (m : ℕ) (z : profileDomain a) (q : WaveLattice) (hq₀ : q ≠ 0) :
      v x m z q = 0 :=
    inwardBackgroundProfile_apply_of_ne_zero _ _ _ _ (H' x.1 m).smooth z hq₀
  have hfEarlier (n j b : ℕ) (x : I) (z : profileDomain a) (m : ℕ) (hm : m < i)
      (l : ℕ) (hl : l ≤ n) (w : ℕ) (hw : w ≤ j) :
      (f x m).jetSeminorm l w z ≤ CF n j b * D₁ x.1 ^ (8 * m) / (1 + z.val.1) ^ b := by
    change (Function.update (F x.1 x.2) i 0 m).jetSeminorm l w z ≤ _
    rw [Function.update_of_ne hm.ne]
    exact hF n j b x.1 x.2 m hm l hl w hw z
  obtain ⟨L, hL, hTransfer⟩ := exists_jetSeminorm_inwardChartSlowPotential_le
  let CS (n b : ℕ) := ∑ k ∈ Finset.range (n + 1), (L k * CH k b + Q k b)
  have hCS (n b : ℕ) : 0 ≤ CS n b :=
    Finset.sum_nonneg fun k _ ↦ add_nonneg (mul_nonneg (hL k) (hCH k b)) (hQ k b)
  -- Bound every derivative order through n with one constant for the earlier
  -- ambient coefficients and the heat coefficient just inserted.
  have hvEarlier (n j b : ℕ) (x : I) (z : profileDomain a) (m : ℕ) (hm : m ≤ i - 2)
      (l : ℕ) (hl : l ≤ n) (w : ℕ) (_hw : w ≤ j) :
      (v x m).jetSeminorm l w z ≤ CS n b * D₁ x.1 ^ (8 * m + 2) /
        (1 + z.val.1 / D₁ x.1 ^ 2) ^ b := by
    have hscale := hD₁ x.1
    have ht := hz₀ z
    have hden : 0 ≤ (1 + z.val.1 / D₁ x.1 ^ 2) ^ b := by positivity
    by_cases he : m = i - 2
    · subst m
      refine (hnew l b w x.1 x.2 z).trans
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (by positivity)) hden)
      exact (le_add_of_nonneg_left (mul_nonneg (hL l) (hCH l b))).trans
        (Finset.single_le_sum (fun k _ ↦ add_nonneg (mul_nonneg (hL k) (hCH k b)) (hQ k b))
          (Finset.mem_range.mpr (by omega)))
    · let W (t : ℝ) := CH l b * D₁ x.1 ^ (8 * m + 2) / (1 + t / D₁ x.1 ^ 2) ^ b
      have hW (t : ℝ) (ht : a ≤ t) : 0 ≤ W t := by
        have := ha₀.trans ht
        have := hCH l b
        dsimp only [W]
        positivity
      change ((H' x.1 m).chart _ _ _ _).jetSeminorm l w z ≤ _
      rw [show H' x.1 m = H x.1 m from Function.update_of_ne he _ _]
      refine (hTransfer (hD x.1) (hJ x.1) ((P x.1).centers x.2) (H x.1 m).smooth
        (fun _ _ _ ↦ rfl) W hW l w (hH l b x.1 m (by omega)) z).trans ?_
      dsimp only [W, CS]
      rw [← mul_div_assoc, ← mul_assoc]
      apply div_le_div_of_nonneg_right _ hden
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact (le_add_of_nonneg_right (hQ l b)).trans
        (Finset.single_le_sum (fun k _ ↦ add_nonneg (mul_nonneg (hL k) (hCH k b)) (hQ k b))
          (Finset.mem_range.mpr (by omega)))
  have hf₀ (x : I) : f x 0 = (p₀ x.1 x.2).F0 := by
    change Function.update (F x.1 x.2) i 0 0 = _
    rw [Function.update_of_ne (by omega : 0 ≠ i), hF₀]
  have hAngular (x : I) (z : profileDomain a) (q : WaveLattice) (hq₀ : q.1 = 0) :
      f x 0 z q = 0 := by
    rw [hf₀]
    exact not_not.mp fun h ↦ ((p₀ x.1 x.2).support_F0 z h).2.1 hq₀
  have hIncident (x : I) :
      profilePrincipal (inwardProfileOperators a A.P A.d Λ) (f x 0) = 0 :=
    hf₀ x ▸ (p₀ x.1 x.2).profilePrincipal_F0_eq_zero
  have hnr (x : I) : nonresonantModes A.P A.d Λ (f x (i - 1)) = f x (i - 1) := by
    dsimp only [f, Fz]
    rw [Function.update_of_ne (by omega : i - 1 ≠ i)]
    exact hnonres x.1 x.2
  let Amp (m : ℕ) := |245760 / ((Λ : ℝ) ^ 2 * N)| * B m
  have hAmp (x : I) (m : ℕ) (y : ℝ × ℝ) :
      ‖iteratedFDeriv ℝ m (incidentAmplitude N Λ ((P x.1).envelope x.2)) y‖ ≤ Amp m := by
    have he : incidentAmplitude N Λ ((P x.1).envelope x.2) =
        fun y ↦ (245760 / ((Λ : ℝ) ^ 2 * N)) • (P x.1).envelope x.2 y := by
      funext y
      simp only [incidentAmplitude, smul_eq_mul, div_mul_eq_mul_div]
    rw [he, iteratedFDeriv_const_smul_apply'
      (((P x.1).envelope_smooth x.2).contDiffAt.of_le (by simp)), norm_smul]
    exact mul_le_mul_of_nonneg_left (hB x.1 x.2 m y) (abs_nonneg _)
  obtain ⟨hR, htrace, hPred⟩ :=
    exists_uniform_weighted_jetSeminorm_inward_resonant_successor_at_pred
      (a := fun _ : I ↦ a) (D₁ := fun x : I ↦ D₁ x.1) hN₀ hΛ (fun _ ↦ ha)
      (fun x ↦ hD₁ x.1) (fun x ↦ (P x.1).envelope_smooth x.2)
      (fun x ↦ (P x.1).envelope_compact x.2) Amp hAmp (fun x ↦ hq x.1 x.2)
      ℓ c hi f v hAngular hIncident hnr (fun x m _ ↦ hv₀ x m)
      (fun n j b ↦ ⟨CF n j b, hCF n j b, hfEarlier n j b⟩)
      (fun n j b ↦ ⟨CS n b, hCS n b, hvEarlier n j b⟩)
  refine ⟨hq, fun u k ↦ hR ⟨u, k⟩, ?_⟩
  let fa (x : I) := inwardAxialPotentialUpdate A.P A.d Λ i (f x) (v x) Gb
  let U (x : I) := IncidentLabels.incidentTransportVelocity hN₀ hΛ
    ((P x.1).envelope_smooth x.2) ((P x.1).envelope_compact x.2) (hq x.1 x.2) ha₀ (hR x)
  let fr (x : I) := inwardResonantPotentialUpdate A.d i (fa x) (U x)
  let fs (x : I) := inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ i (fa x) (v x) Gb (U x)
  have hfr_eq (x : I) (m : ℕ) (hm : m ≠ i - 1) : fr x m = f x m := by
    dsimp only [fr, fa, inwardResonantPotentialUpdate, inwardAxialPotentialUpdate]
    rw [Function.update_of_ne hm, Function.update_of_ne hm]
  have hfs_fr (x : I) (m : ℕ) (hm : m ≠ i) : fs x m = fr x m :=
    inwardPrincipalUpdate_of_ne A.P_pos A.d_pos ℓ (fr x) (v x) Gb hm
  have hfr_zero (x : I) : fr x i = 0 := by
    rw [hfr_eq x i (by omega)]
    exact Function.update_self _ _ _
  let O := inwardProfileOperators a A.P A.d Λ
  let E (x : I) := profileResidualCoeff O (kappa a) (ell a ℓ) i (fr x) (v x) Gb -
    profilePrincipal O (fr x i)
  have hprincipal_zero (x : I) : profilePrincipal O (fr x i) = 0 := by
    rw [hfr_zero]
    simp [profilePrincipal]
  have hfs_i (x : I) : fs x i = divInwardSymbol A.P A.d Λ A.P_pos A.d_pos (-E x) := by
    change inwardPrincipalUpdate A.P A.d Λ A.P_pos A.d_pos ℓ i (fr x) (v x) Gb i = _
    rw [inwardPrincipalUpdate_self, hfr_zero, zero_add, inwardPrincipalCorrection]
    dsimp only [E, O]
    rw [hprincipal_zero x, sub_zero]
  refine ⟨?_, fun u k ↦ htrace ⟨u, k⟩, ?_, ?_⟩
  · intro u k m hm
    change fs ⟨u, k⟩ m = _
    rw [hfs_fr _ _ (by omega), hfr_eq _ _ (by omega)]
    exact Function.update_of_ne (by omega) _ _
  · intro u k
    change nonresonantModes A.P A.d Λ (fs ⟨u, k⟩ i) = fs ⟨u, k⟩ i
    rw [hfs_i]
    apply SlowProfile.ext
    intro z q
    rw [nonresonantModes_apply]
    by_cases hr : latticeInwardSymbol A.P A.d Λ q = 0
    · rw [indicator_of_notMem (show q ∉ {q | latticeInwardSymbol A.P A.d Λ q ≠ 0} from
        not_not_intro hr), divInwardSymbol_apply_of_resonant _ _ _ _ _ _ z hr]
    · exact indicator_of_mem hr _
  have hPred' (n j b : ℕ) : ∃ C ≥ (0 : ℝ), ∀ x : I, ∀ z : profileDomain a,
      (fr x (i - 1)).jetSeminorm n j z ≤ C * D₁ x.1 ^ (8 * (i - 1)) / (1 + z.val.1) ^ b := by
    obtain ⟨C, hC, hbound⟩ := hPred n j b
    refine ⟨C, hC, fun x z ↦ ?_⟩
    have ht := hz₀ z
    apply (le_div_iff₀ (by positivity)).2
    rw [mul_comm, ← hfs_fr x (i - 1) (by omega)]
    exact hbound x z
  choose CP hCP hPB using hPred'
  intro n j b
  let e := 2 * (i + 1) + b
  let S := ∑ l ∈ Finset.range (n + 3), ∑ w ∈ Finset.range (j + 5), CP l w e
  have hS : 0 ≤ S := Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun w _ ↦ hCP l w e
  have hSP (l w : ℕ) (hl : l ≤ n + 2) (hw : w ≤ j + 4) : CP l w e ≤ S := by
    have hl' : l ∈ Finset.range (n + 3) := Finset.mem_range.mpr (by omega)
    have hw' : w ∈ Finset.range (j + 5) := Finset.mem_range.mpr (by omega)
    exact (Finset.single_le_sum (fun w _ ↦ hCP l w e) hw').trans
      (Finset.single_le_sum (fun l _ ↦ Finset.sum_nonneg fun w _ ↦ hCP l w e) hl')
  let C := CF (n + 2) (j + 4) e + S
  have hC : 0 ≤ C := add_nonneg (hCF _ _ _) hS
  obtain ⟨CG, hCG, hGjet⟩ := exists_inward_radial_succ_jet_budget c ℓ (i - 2) (n + 1)
  obtain ⟨K, hK, hDivide⟩ := jetSeminorm_inward_nonresonant_correction_le (a := a)
    A.P A.d Λ i n j b A.P_pos A.d_pos hi hC (hCS (n + 2) e) hCG
  refine ⟨CP n j b + K, add_nonneg (hCP n j b) hK, fun u k z ↦ ?_⟩
  let x : I := ⟨u, k⟩
  have hScale := hD₁ u
  have ht := hz₀ z
  have hDpow (b : ℕ) : 0 ≤ (1 + z.val.1) ^ b := by positivity
  have hscale (m : ℕ) : 0 ≤ D₁ u ^ (8 * m) := by positivity
  have hFr (m : ℕ) (hm : m < i) (l : ℕ) (hl : l ≤ n + 2) (w : ℕ) (hw : w ≤ j + 4) :
      (fr x m).jetSeminorm l w z ≤ C * D₁ u ^ (8 * m) / (1 + z.val.1) ^ e := by
    by_cases em : m = i - 1
    · subst m
      exact (hPB l w e x z).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((hSP l w hl hw).trans
          (le_add_of_nonneg_left (hCF _ _ _))) (hscale _)) (hDpow e))
    · rw [hfr_eq _ _ em]
      exact (hfEarlier _ _ _ x z m hm l hl w hw).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hS) (hscale _)) (hDpow e))
  have hnext := (hDivide ℓ (fr x) (v x) Gb z ht (D₁ u) hScale (hv₀ x)
    (fun m y q hq₀ ↦ by simp only [Gb, radialPotentialCoeff_apply, latticeDelta, ite_eq_right hq₀, mul_zero])
    hFr (hvEarlier (n + 2) (j + 3) e x z)
    (fun m hm l hl w _ ↦ hGjet z ht m hm l hl w)).2
  change (fs x (i - 1)).jetSeminorm n j z ≤ _ ∧ (fs x i).jetSeminorm n j z ≤ _
  rw [hfs_fr x (i - 1) (by omega), hfs_i]
  constructor
  · exact (hPB n j b x z).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK) (hscale _)) (hDpow b))
  · rw [mul_div_assoc]
    exact hnext.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (hCP n j b))
      (div_nonneg (hscale _) (hDpow b)))


namespace InwardSequenceStage

variable {ι : Type*} {a aStar : ℝ} {J D d D₁ : ι → ℝ} {N Λ : ℕ}
variable {A : IncidentLabels N Λ}
variable (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))

/-- The stage before the equation of order three, with the supplied first
correction, partial second correction, and first spherical background. -/
@[expose] def initial
    (p : ∀ u k, InitialProfile a A ((P u).envelope k))
    (F₁ F₂ : ∀ u, Fin (P u).count → SlowProfile a)
    (H₀ : ι → InwardSmoothBackground a) :
    InwardSequenceStage a (fun u ↦ (P u).count) where
  fast u k m := if m = 0 then (p u k).F0 else if m = 1 then F₁ u k else if m = 2 then F₂ u k else 0
  slow u m := if m = 0 then H₀ u else ⟨0, contDiffOn_const⟩

/-- At degree zero the initial fast profile is the incident potential. -/
@[simp] theorem initial_fast_zero
    (p : ∀ u k, InitialProfile a A ((P u).envelope k))
    (F₁ F₂ : ∀ u, Fin (P u).count → SlowProfile a)
    (H₀ : ι → InwardSmoothBackground a) (u : ι) (k : Fin (P u).count) :
    (initial P p F₁ F₂ H₀).fast u k 0 = (p u k).F0 := rfl

/-- At degree one the initial fast profile is the supplied completed correction. -/
@[simp] theorem initial_fast_one
    (p : ∀ u k, InitialProfile a A ((P u).envelope k))
    (F₁ F₂ : ∀ u, Fin (P u).count → SlowProfile a)
    (H₀ : ι → InwardSmoothBackground a) (u : ι) (k : Fin (P u).count) :
    (initial P p F₁ F₂ H₀).fast u k 1 = F₁ u k := rfl

/-- At degree two the initial fast profile is the supplied nonresonant correction. -/
@[simp] theorem initial_fast_two
    (p : ∀ u k, InitialProfile a A ((P u).envelope k))
    (F₁ F₂ : ∀ u, Fin (P u).count → SlowProfile a)
    (H₀ : ι → InwardSmoothBackground a) (u : ι) (k : Fin (P u).count) :
    (initial P p F₁ F₂ H₀).fast u k 2 = F₂ u k := rfl

/-- At degree zero the initial background is the supplied first heat solution. -/
@[simp] theorem initial_slow_zero
    (p : ∀ u k, InitialProfile a A ((P u).envelope k))
    (F₁ F₂ : ∀ u, Fin (P u).count → SlowProfile a)
    (H₀ : ι → InwardSmoothBackground a) (u : ι) :
    (initial P p F₁ F₂ H₀).slow u 0 = H₀ u := rfl

/-- The stage jet bounds are uniform in the packet family and the slow scales.
At stage r the fast bound includes the partial coefficient r+2, and the slow
bound includes the completed coefficient r. -/
structure Bounds (D₁ : ι → ℝ) (A : IncidentLabels N Λ)
    (p : ∀ u k, InitialProfile a A ((P u).envelope k))
    (r : ℕ) (S : InwardSequenceStage a (fun u ↦ (P u).count)) : Prop where
  /-- The incident potential is the original one. -/
  leading : ∀ u k, S.fast u k 0 = (p u k).F0
  /-- The last fast coefficient is the normalized nonresonant one. -/
  nonresonant : ∀ u k, nonresonantModes A.P A.d Λ (S.fast u k (r + 2)) = S.fast u k (r + 2)
  /-- All known fast coefficients have scale-one decay with weighted lattice jets. -/
  fast_jets : ∀ n j b, ∃ C ≥ (0 : ℝ), ∀ u k m, m ≤ r + 2 →
    ∀ l ≤ n, ∀ w ≤ j, ∀ z : profileDomain a,
      (S.fast u k m).jetSeminorm l w z ≤ C * D₁ u ^ (8 * m) / (1 + z.val.1) ^ b
  /-- All known spherical coefficients have decay on scale D₁². -/
  slow_jets : ∀ n b, ∃ C ≥ (0 : ℝ), ∀ u m, m ≤ r →
    ∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ n →
    ∀ t ≥ a, ∀ y : UnitSphere,
      |scaledSphereWord (J u) w (fun x ↦ iteratedDerivWithin l
        (fun s ↦ (S.slow u m).value (s, x)) (Ici a) t) y| ≤
        C * D₁ u ^ (8 * m + 2) / (1 + t / D₁ u ^ 2) ^ b

/-- Initialize the induction using jet estimates for the three supplied fast
coefficients and the first spherical background. -/
theorem initial_bounds (D₁ : ι → ℝ)
    (p : ∀ u k, InitialProfile a A ((P u).envelope k))
    (F₁ F₂ : ∀ u, Fin (P u).count → SlowProfile a) (H₀ : ι → InwardSmoothBackground a)
    (hnr : ∀ u k, nonresonantModes A.P A.d Λ (F₂ u k) = F₂ u k)
    (hf : ∀ n j b, ∃ C ≥ (0 : ℝ), ∀ u k, ∀ l ≤ n, ∀ w ≤ j, ∀ z : profileDomain a,
      (p u k).F0.jetSeminorm l w z ≤ C / (1 + z.val.1) ^ b ∧
      (F₁ u k).jetSeminorm l w z ≤ C * D₁ u ^ 8 / (1 + z.val.1) ^ b ∧
      (F₂ u k).jetSeminorm l w z ≤ C * D₁ u ^ 16 / (1 + z.val.1) ^ b)
    (hh : ∀ n b, ∃ C ≥ (0 : ℝ), ∀ u l (w : List (Fin 3 × Fin 3)), l + w.length ≤ n →
      ∀ t ≥ a, ∀ y : UnitSphere,
        |scaledSphereWord (J u) w (fun x ↦ iteratedDerivWithin l
          (fun s ↦ (H₀ u).value (s, x)) (Ici a) t) y| ≤
          C * D₁ u ^ 2 / (1 + t / D₁ u ^ 2) ^ b) :
    Bounds P D₁ A p 0 (initial P p F₁ F₂ H₀) := by
  refine ⟨initial_fast_zero P p F₁ F₂ H₀, hnr, ?_, ?_⟩
  · intro n j b
    obtain ⟨C, hC, hnew⟩ := hf n j b
    refine ⟨C, hC, fun u k m hm l hl w hw z ↦ ?_⟩
    have h := hnew u k l hl w hw z
    rcases (show m = 0 ∨ m = 1 ∨ m = 2 by omega) with rfl | rfl | rfl
    · simpa only [initial_fast_zero, Nat.mul_zero, pow_zero, mul_one] using h.1
    · simpa only [initial_fast_one, Nat.mul_one] using h.2.1
    · exact h.2.2
  · intro n b
    obtain ⟨C, hC, hnew⟩ := hh n b
    refine ⟨C, hC, fun u m hm l w hl t ht y ↦ ?_⟩
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
    exact hnew u l w hl t ht y

/-- The actual heat, axial, resonant and nonresonant updates between two
successive stages. The new spherical coefficient uses the unadjusted inverse. -/
structure Step (D₁ : ι → ℝ) (hN₀ : 0 < N) (hΛ : 4 ≤ Λ) (c : ℕ → ℝ) (ℓ : ℝ)
    (i : ℕ) (S T : InwardSequenceStage a (fun u ↦ (P u).count)) : Prop where
  /-- Earlier completed fast coefficients agree as entire profiles. -/
  fast_eq : ∀ u k m, m < i - 1 → T.fast u k m = S.fast u k m
  /-- Earlier completed slow coefficients agree as ambient representatives. -/
  slow_eq : ∀ u m, m < i - 2 → T.slow u m = S.slow u m
  /-- The unadjusted heat solution and its exact equation on the closed slab. -/
  heat : ∀ u t, a ≤ t → ∀ y : UnitSphere,
    let source := inwardStepHeatSource (P u) (incidentLabels hN₀ hΛ) c ℓ i (S.fast u) (S.slow u)
    (T.slow u (i - 2)).value (t, y) =
      angularHeatInverse (1 / (2 * J u)) (D₁ u ^ 2) a source t y ∧
    HasDerivWithinAt (fun s ↦ (T.slow u (i - 2)).value (s, y))
      (source t y + (1 / (2 * J u)) ^ 2 *
        sphereLaplacian (fun x ↦ (T.slow u (i - 2)).value (t, x)) y) (Ici a) t
  /-- The cutoff chart pullback of the new heat coefficient also has uniform jets. -/
  chart_jets : ∀ n j b, ∃ C ≥ (0 : ℝ), ∀ u k (z : profileDomain a),
    ((T.slow u (i - 2)).chart ((P u).centers k) (P u).chart_pos
      (P u).chart_lt (P u).chart_inside).jetSeminorm n j z ≤
      C * D₁ u ^ (8 * (i - 2) + 2) / (1 + z.val.1 / D₁ u ^ 2) ^ b
  /-- The fast update uses the zero-initial-trace characteristic solution
  and then divides the known nonresonant part of the residual. -/
  fast_update :
    let A := incidentLabels hN₀ hΛ
    let V := fun u k m ↦ (T.slow u m).chart ((P u).centers k)
      (P u).chart_pos (P u).chart_lt (P u).chart_inside
    let Gb := radialPotentialCoeff a c ℓ
    let Fz := fun u k ↦ Function.update (S.fast u k) i 0
    let R := fun u k ↦ inwardResonantKnownResidual A ℓ i (Fz u k) (V u k) Gb
    let Fa := fun u k ↦ inwardAxialPotentialUpdate A.P A.d Λ i (Fz u k) (V u k) Gb
    ∃ (ha₀ : 0 ≤ a)
      (hquarter : ∀ u k (r : AngularIndex N), ∀ t ∈ Ici a, ∀ y,
        |angularTemporal N r * incidentAmplitude N Λ ((P u).envelope k) y *
          burgIntegral (angularDamping N Λ r) t| ≤ 1 / 4)
      (hR : ∀ u k, RapidProfile a univ (R u k).representative),
      (∀ u k, T.fast u k = inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ i
        (Fa u k) (V u k) Gb (IncidentLabels.incidentTransportVelocity hN₀ hΛ
          ((P u).envelope_smooth k) ((P u).envelope_compact k) (hquarter u k) ha₀ (hR u k))) ∧
      (∀ u k y q, (T.fast u k (i - 1) - Fa u k (i - 1))
        ⟨(a, y), le_rfl, mem_univ _⟩ q = 0)

/-- Bounds and normalized updates for one coherent finite history. -/
structure History (D₁ : ι → ℝ) (hN₀ : 0 < N) (hΛ : 4 ≤ Λ)
    (p : ∀ u k, InitialProfile a (incidentLabels hN₀ hΛ) ((P u).envelope k))
    (c : ℕ → ℝ) (ℓ : ℝ) (M : ℕ)
    (S : ℕ → InwardSequenceStage a (fun u ↦ (P u).count)) : Prop where
  /-- Each stage is bounded using precisely the coefficients already produced. -/
  bounds : ∀ r ≤ M, Bounds P D₁ (incidentLabels hN₀ hΛ) p r (S r)
  /-- Each transition uses its predecessor's fast and slow coefficients. -/
  step : ∀ r < M, Step P D₁ hN₀ hΛ c ℓ (r + 3) (S r) (S (r + 1))

/-- Once a coefficient is complete, the entire representative is identical at
every later stage, so all of its lower jets are identical as well. -/
theorem History.agree_completed {hN₀ : 0 < N} {hΛ : 4 ≤ Λ}
    {p : ∀ u k, InitialProfile a (incidentLabels hN₀ hΛ) ((P u).envelope k)}
    {c : ℕ → ℝ} {ℓ : ℝ} {M : ℕ}
    {S : ℕ → InwardSequenceStage a (fun u ↦ (P u).count)}
    (hist : History P D₁ hN₀ hΛ p c ℓ M S) {r s : ℕ} (hrs : r ≤ s) (hs : s ≤ M) :
    (∀ u k m, m ≤ r + 1 → (S s).fast u k m = (S r).fast u k m) ∧
    (∀ u m, m ≤ r → (S s).slow u m = (S r).slow u m) := by
  induction s, hrs using Nat.le_induction with
  | base => exact ⟨fun _ _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
  | succ s hrs ih =>
    have step := hist.step s (by omega)
    obtain ⟨hf, hh⟩ := ih (by omega)
    refine ⟨fun u k m hm ↦ ?_, fun u m hm ↦ ?_⟩
    · exact (step.fast_eq u k m (by omega)).trans (hf u k m hm)
    · exact (step.slow_eq u m (by omega)).trans (hh u m hm)

/-- Completed velocities agree in all later stages. The two-index shift on the
slow potential and the one-index shift on the fast potential allow this
identity through the first stage's top velocity order. -/
theorem History.velocity_eq {hN₀ : 0 < N} {hΛ : 4 ≤ Λ}
    {p : ∀ u k, InitialProfile a (incidentLabels hN₀ hΛ) ((P u).envelope k)}
    {c : ℕ → ℝ} {ℓ : ℝ} {M : ℕ}
    {S : ℕ → InwardSequenceStage a (fun u ↦ (P u).count)}
    (hist : History P D₁ hN₀ hΛ p c ℓ M S) {r s m : ℕ}
    (hrs : r ≤ s) (hs : s ≤ M) (hm : m ≤ r + 2) (u : ι) (k : Fin (P u).count) :
    let A := incidentLabels hN₀ hΛ
    let O := inwardProfileOperators a A.P A.d Λ
    let Gb := radialPotentialCoeff a c ℓ
    let V := fun n j ↦ ((S n).slow u j).chart ((P u).centers k)
      (P u).chart_pos (P u).chart_lt (P u).chart_inside
    profileVelocity O ((S s).fast u k) (V s) Gb m =
      profileVelocity O ((S r).fast u k) (V r) Gb m := by
  intro A O Gb V
  obtain ⟨hf, hh⟩ := hist.agree_completed P hrs hs
  calc
    _ = profileVelocity O ((S r).fast u k) (V s) Gb m :=
      profileVelocity_eq_of_agree_below O (V s) Gb hm
        (fun j hj ↦ hf u k j (by omega))
    _ = _ := profileVelocity_eq_of_slow_agree_below O ((S r).fast u k) Gb
      (i := r + 3) (by omega) (fun j hj ↦ by
        dsimp only [V]
        rw [hh u j (by omega)])

/-- The residual at every completed order is independent of the later
extensions, as an identity of chart profiles. -/
theorem History.residual_eq {hN₀ : 0 < N} {hΛ : 4 ≤ Λ}
    {p : ∀ u k, InitialProfile a (incidentLabels hN₀ hΛ) ((P u).envelope k)}
    {c : ℕ → ℝ} {ℓ : ℝ} {M : ℕ}
    {S : ℕ → InwardSequenceStage a (fun u ↦ (P u).count)}
    (hist : History P D₁ hN₀ hΛ p c ℓ M S) {r s m : ℕ}
    (hrs : r ≤ s) (hs : s ≤ M) (hm : m ≤ r + 1) (u : ι) (k : Fin (P u).count) :
    let A := incidentLabels hN₀ hΛ
    let O := inwardProfileOperators a A.P A.d Λ
    let Gb := radialPotentialCoeff a c ℓ
    let V := fun n j ↦ ((S n).slow u j).chart ((P u).centers k)
      (P u).chart_pos (P u).chart_lt (P u).chart_inside
    profileResidualCoeff O (kappa a) (ell a ℓ) m ((S s).fast u k) (V s) Gb =
      profileResidualCoeff O (kappa a) (ell a ℓ) m ((S r).fast u k) (V r) Gb := by
  intro A O Gb V
  obtain ⟨hf, hh⟩ := hist.agree_completed P hrs hs
  rw [profileResidualCoeff_eq_add_of_agree_below O (kappa a) (ell a ℓ) (V s) Gb
    (fun j hj ↦ hf u k j (hj.le.trans hm)), hf u k m hm, sub_self, add_zero]
  exact profileResidualCoeff_eq_of_slow_agree_below O (kappa a) (ell a ℓ)
    ((S r).fast u k) Gb (i := r + 3) (by omega) (fun j hj ↦ by
      dsimp only [V]
      rw [hh u j (by omega)])

/-- Later stages give exactly the same spherical heat source on the slab.
Only already completed coefficients enter that source. -/
theorem History.heat_source_eq {hN₀ : 0 < N} {hΛ : 4 ≤ Λ}
    {p : ∀ u k, InitialProfile a (incidentLabels hN₀ hΛ) ((P u).envelope k)}
    {c : ℕ → ℝ} {ℓ : ℝ} {M : ℕ}
    {S : ℕ → InwardSequenceStage a (fun u ↦ (P u).count)}
    (hist : History P D₁ hN₀ hΛ p c ℓ M S) {r s : ℕ} (hrs : r ≤ s) (hs : s ≤ M)
    (u : ι) (t : Ici a) (y : UnitSphere) :
    let A := incidentLabels hN₀ hΛ
    inwardStepHeatSource (P u) A c ℓ (r + 3) ((S s).fast u) ((S s).slow u) t y =
      inwardStepHeatSource (P u) A c ℓ (r + 3) ((S r).fast u) ((S r).slow u) t y := by
  intro A
  obtain ⟨hf, hh⟩ := hist.agree_completed P hrs hs
  rw [inwardStepHeatSource_apply_sphere, inwardStepHeatSource_apply_sphere]
  exact congrArg Complex.re (InwardSmoothBackground.packetSource_eq_of_agree_below A.P A.d Λ c ℓ
    (P u).centers (P u).taper_pos (P u).taper_lt (P u).chart_pos (P u).chart_lt
    (P u).chart_inside t y (fun k m hm ↦ hf u k m (by omega)) (fun m hm ↦ hh u m (by omega)))

/-- In the last stage, every higher completed heat coefficient solves the
equation with the source evaluated on that same last stage. -/
theorem History.final_heat_equation {hN₀ : 0 < N} {hΛ : 4 ≤ Λ}
    {p : ∀ u k, InitialProfile a (incidentLabels hN₀ hΛ) ((P u).envelope k)}
    {c : ℕ → ℝ} {ℓ : ℝ} {M : ℕ}
    {S : ℕ → InwardSequenceStage a (fun u ↦ (P u).count)}
    (hist : History P D₁ hN₀ hΛ p c ℓ M S) {r : ℕ} (hr : r < M)
    (u : ι) (t : Ici a) (y : UnitSphere) :
    HasDerivWithinAt (fun s ↦ ((S M).slow u (r + 1)).value (s, y))
      (inwardStepHeatSource (P u) (incidentLabels hN₀ hΛ) c ℓ (r + 3)
        ((S M).fast u) ((S M).slow u) t y + (1 / (2 * J u)) ^ 2 *
        sphereLaplacian (fun x ↦ ((S M).slow u (r + 1)).value (t, x)) y) (Ici a) t := by
  have ht := (hist.step r hr).heat u t t.property y
  have he := (hist.agree_completed P (show r + 1 ≤ M by omega) le_rfl).2 u (r + 1) le_rfl
  have hs := hist.heat_source_eq P hr.le le_rfl u t y
  rw [he, hs]
  exact ht.2

/-- The final spherical coefficients also obey the unadjusted inverse formula
with the source computed from the final packet history. -/
theorem History.final_heat_inverse {hN₀ : 0 < N} {hΛ : 4 ≤ Λ}
    {p : ∀ u k, InitialProfile a (incidentLabels hN₀ hΛ) ((P u).envelope k)}
    {c : ℕ → ℝ} {ℓ : ℝ} {M : ℕ}
    {S : ℕ → InwardSequenceStage a (fun u ↦ (P u).count)}
    (hist : History P D₁ hN₀ hΛ p c ℓ M S) {r : ℕ} (hr : r < M)
    (u : ι) (t : Ici a) (y : UnitSphere) :
    ((S M).slow u (r + 1)).value (t, y) =
      angularHeatInverse (1 / (2 * J u)) (D₁ u ^ 2) a
        (inwardStepHeatSource (P u) (incidentLabels hN₀ hΛ) c ℓ (r + 3)
          ((S M).fast u) ((S M).slow u)) t y := by
  have he := (hist.agree_completed P (show r + 1 ≤ M by omega) le_rfl).2 u (r + 1) le_rfl
  rw [he]
  refine ((hist.step r hr).heat u t t.property y).1.trans ?_
  exact angularHeatInverse_congr_on_timeSlab
    (fun s hs x ↦ (hist.heat_source_eq P hr.le le_rfl u ⟨s, hs⟩ x).symm) t.property y

private theorem Bounds.next {hN₀ : 0 < N} {hΛ : 4 ≤ Λ}
    {p : ∀ u k, InitialProfile a (incidentLabels hN₀ hΛ) ((P u).envelope k)}
    {c : ℕ → ℝ} {ℓ : ℝ} {r : ℕ}
    {S T : InwardSequenceStage a (fun u ↦ (P u).count)}
    (ha : 0 ≤ a) (hD₁ : ∀ u, 1 ≤ D₁ u)
    (prev : Bounds P D₁ (incidentLabels hN₀ hΛ) p r S)
    (step : Step P D₁ hN₀ hΛ c ℓ (r + 3) S T)
    (hnr : ∀ u k, nonresonantModes (incidentLabels hN₀ hΛ).P (incidentLabels hN₀ hΛ).d Λ
      (T.fast u k (r + 3)) = T.fast u k (r + 3))
    (hf : ∀ n j b, ∃ C ≥ (0 : ℝ), ∀ u k (z : profileDomain a),
      (T.fast u k (r + 2)).jetSeminorm n j z ≤ C * D₁ u ^ (8 * (r + 2)) / (1 + z.val.1) ^ b ∧
      (T.fast u k (r + 3)).jetSeminorm n j z ≤ C * D₁ u ^ (8 * (r + 2)) / (1 + z.val.1) ^ b)
    (hh : ∀ n b, ∃ C ≥ (0 : ℝ), ∀ u l (w : List (Fin 3 × Fin 3)), l + w.length ≤ n →
      ∀ t ≥ a, ∀ y : UnitSphere,
        |scaledSphereWord (J u) w (fun x ↦ iteratedDerivWithin l
          (fun s ↦ (T.slow u (r + 1)).value (s, x)) (Ici a) t) y| ≤
          C * D₁ u ^ (8 * (r + 1) + 2) / (1 + t / D₁ u ^ 2) ^ b) :
    Bounds P D₁ (incidentLabels hN₀ hΛ) p (r + 1) T := by
  refine ⟨fun u k ↦ (step.fast_eq u k 0 (by omega)).trans (prev.leading u k), hnr, ?_, ?_⟩
  · intro n j b
    obtain ⟨A, hA, hOld⟩ := prev.fast_jets n j b
    choose C hC hNew using fun l w ↦ hf l w b
    let B := ∑ l ∈ Finset.range (n + 1), ∑ w ∈ Finset.range (j + 1), C l w
    have hB : 0 ≤ B := Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun w _ ↦ hC l w
    refine ⟨A + B, add_nonneg hA hB, ?_⟩
    intro u k m hm l hl w hw z
    have hD : 0 ≤ D₁ u := zero_le_one.trans (hD₁ u)
    have hz := ha.trans z.property.1
    have hmono {x e : ℝ} {m₁ m₂ : ℕ} (hx : 0 ≤ x) (hxe : x ≤ e) (he : m₁ ≤ m₂) :
        x * D₁ u ^ (8 * m₁) / (1 + z.val.1) ^ b ≤
          e * D₁ u ^ (8 * m₂) / (1 + z.val.1) ^ b := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul hxe (pow_le_pow_right₀ (hD₁ u) (by omega)) (pow_nonneg hD _) (hx.trans hxe))
        (by positivity)
    by_cases he : m < r + 2
    · rw [step.fast_eq u k m he]
      exact (hOld u k m he.le l hl w hw z).trans
        (hmono hA (le_add_of_nonneg_right hB) le_rfl)
    have hCB : C l w ≤ A + B := calc
      C l w ≤ ∑ v ∈ Finset.range (j + 1), C l v :=
        Finset.single_le_sum (fun v _ ↦ hC l v) (Finset.mem_range.mpr (by omega))
      _ ≤ B := Finset.single_le_sum (fun l' _ ↦ Finset.sum_nonneg fun v _ ↦ hC l' v)
        (Finset.mem_range.mpr (by omega))
      _ ≤ A + B := le_add_of_nonneg_left hA
    rcases show m = r + 2 ∨ m = r + 3 by omega with rfl | rfl
    · exact (hNew l w u k z).1.trans (hmono (hC l w) hCB le_rfl)
    · exact (hNew l w u k z).2.trans (hmono (hC l w) hCB (by omega))
  · intro n b
    obtain ⟨A, hA, hOld⟩ := prev.slow_jets n b
    obtain ⟨B, hB, hNew⟩ := hh n b
    refine ⟨A + B, add_nonneg hA hB, ?_⟩
    intro u m hm l w hl t ht y
    have hD : 0 ≤ D₁ u := zero_le_one.trans (hD₁ u)
    have ht₀ := ha.trans ht
    have hmono {x : ℝ} (hx : x ≤ A + B) :
        x * D₁ u ^ (8 * m + 2) / (1 + t / D₁ u ^ 2) ^ b ≤
          (A + B) * D₁ u ^ (8 * m + 2) / (1 + t / D₁ u ^ 2) ^ b :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hx (pow_nonneg hD _)) (by positivity)
    by_cases he : m ≤ r
    · rw [step.slow_eq u m (by omega)]
      exact (hOld u m he l w hl t ht y).trans (hmono (le_add_of_nonneg_right hB))
    · obtain rfl : m = r + 1 := by omega
      exact (hNew u l w hl t ht y).trans (hmono (le_add_of_nonneg_left hA))

/-- Starting from the already constructed first background and the first two
fast corrections, iterate the specified inward updates through order M+2.
The initial time lies in a common slab determined by the incident frequencies.
Only the initial coefficients need jet bounds as inputs. -/
theorem exists_weighted_inward_packet_sequence {aStar : ℝ} {N Λ : ℕ}
    (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) (c : ℕ → ℝ) (ℓ : ℝ) (M : ℕ)
    {J D D₁ d : ι → ℝ}
    (hD : ∀ u, 1 ≤ D u) (hJ : ∀ u, 12 * D u ≤ J u) (hD₁ : ∀ u, 1 ≤ D₁ u)
    (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))
    (B : ℕ → ℝ) (hB : ∀ u k m y, ‖iteratedFDeriv ℝ m ((P u).envelope k) y‖ ≤ B m) :
    let hN₀ : 0 < N := (by decide : 0 < (56033280 : ℕ)).trans_le hN
    let A := incidentLabels hN₀ hΛ
    ∃ δ > (0 : ℝ), ∀ {a : ℝ}, a ∈ Icc (1 / 2 : ℝ) 1 → 1 - δ ≤ a →
      ∀ (p : ∀ u k, InitialProfile a A ((P u).envelope k))
        (F₁ F₂ : ∀ u, Fin (P u).count → SlowProfile a) (H₀ : ι → InwardSmoothBackground a),
      Bounds P D₁ A p 0 (initial P p F₁ F₂ H₀) →
      ∃ S, S 0 = initial P p F₁ F₂ H₀ ∧ History P D₁ hN₀ hΛ p c ℓ M S := by
  intro hN₀ A
  obtain ⟨δ, hδ, advance⟩ := weighted_packet_step_common_slab (ι := ι) hN hΛ
  refine ⟨δ, hδ, ?_⟩
  intro a ha hstart p F₁ F₂ H₀ hinit
  have ha₀ : 0 ≤ a := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans ha.1
  induction M with
  | zero =>
    refine ⟨fun _ ↦ initial P p F₁ F₂ H₀, rfl,
      ⟨?_, fun r hr ↦ (Nat.not_lt_zero r hr).elim⟩⟩
    intro m hm
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
    exact hinit
  | succ r ih =>
    obtain ⟨S, hS, hist⟩ := ih
    have prev := hist.bounds r le_rfl
    choose CF hCF hfast using prev.fast_jets
    choose CH hCH hslow using prev.slow_jets
    obtain ⟨G, hheat, hG, hchart, hquarter, hR, hfast_eq, htrace, hnr, hnew⟩ :=
      advance (i := r + 3) (by omega) c ℓ CF CH B hCF hCH
        ha hstart hD hJ hD₁ P hB p (S r).fast (S r).slow
        prev.leading prev.nonresonant
        (fun n j b u k m hm ↦ hfast n j b u k m (by omega))
        (fun n b u m hm ↦ hslow n b u m (by omega))
    let H' := fun u ↦ Function.update ((S r).slow u) (r + 3 - 2) (G u)
    let V := fun u k m ↦ (H' u m).chart ((P u).centers k)
      (P u).chart_pos (P u).chart_lt (P u).chart_inside
    let Gb := radialPotentialCoeff a c ℓ
    let Fz := fun u k ↦ Function.update ((S r).fast u k) (r + 3) (0 : SlowProfile a)
    let Fa := fun u k ↦ inwardAxialPotentialUpdate A.P A.d Λ (r + 3) (Fz u k) (V u k) Gb
    let F' := fun u k ↦ inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ (r + 3)
      (Fa u k) (V u k) Gb (IncidentLabels.incidentTransportVelocity hN₀ hΛ
        ((P u).envelope_smooth k) ((P u).envelope_compact k) (hquarter u k) ha₀ (hR u k))
    let T : InwardSequenceStage a (fun u ↦ (P u).count) := ⟨F', H'⟩
    have hG' (u : ι) : T.slow u (r + 3 - 2) = G u := Function.update_self _ _ _
    have hstep : Step P D₁ hN₀ hΛ c ℓ (r + 3) (S r) T := by
      refine ⟨hfast_eq, ?_, ?_, hchart, ?_⟩
      · intro u m hm
        exact Function.update_of_ne hm.ne _ _
      · intro u t ht y
        rw [hG']
        exact hheat u t ht y
      · exact ⟨ha₀, hquarter, hR, fun _ _ ↦ rfl, htrace⟩
    have hG₁ (u : ι) : T.slow u (r + 1) = G u := hG' u
    have hshift : r + 3 - 2 = r + 1 := rfl
    have hnext := prev.next P ha₀ hD₁ hstep hnr hnew (by
      simpa only [hG₁, hshift] using hG)
    refine ⟨Function.update S (r + 1) T, ?_, ⟨?_, ?_⟩⟩
    · rw [Function.update_of_ne (by omega : 0 ≠ r + 1)]
      exact hS
    · intro m hm
      by_cases he : m = r + 1
      · subst m
        rw [Function.update_self]
        exact hnext
      · rw [Function.update_of_ne he]
        exact hist.bounds m (by omega)
    · intro m hm
      by_cases he : m = r
      · subst m
        rw [Function.update_of_ne (by omega : r ≠ r + 1), Function.update_self]
        exact hstep
      · rw [Function.update_of_ne (by omega : m ≠ r + 1),
          Function.update_of_ne (by omega : m + 1 ≠ r + 1)]
        exact hist.step m (by omega)

end InwardSequenceStage

end

end NLW
