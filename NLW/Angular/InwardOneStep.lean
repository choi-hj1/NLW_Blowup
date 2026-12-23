module

public import NLW.Angular.InwardRealization
public import NLW.Angular.InwardResonanceTransport
public import NLW.Angular.HeatIntrinsic

import NLW.Angular.InwardUniformHeat
import NLW.Angular.InwardResonanceStep

import NLW.Angular.InwardResidualFast
import NLW.Angular.InwardResidualHeat
import NLW.Angular.FirstInwardCancellation
import NLW.Angular.LineRapid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # One weighted inward step on the packet charts -/

public section

open Set
open scoped BigOperators ContDiff

namespace NLW

open SlowProfile

noncomputable section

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

/-- The spherical source of the physical packets, with the chord taper at
radii 3D/J and 4D/J and the planar slow cutoff at 5D and 6D. -/
@[expose] def inwardStepHeatSource {N Λ : ℕ} {a aStar J D d : ℝ}
    (P : InwardPacketData N Λ aStar J D d) (A : IncidentLabels N Λ)
    (c : ℕ → ℝ) (ℓ : ℝ) (i : ℕ) (F : Fin P.count → ℕ → SlowProfile a)
    (H : ℕ → InwardSmoothBackground a) : ℝ → Space → ℝ :=
  fun t x ↦ (inwardPacketHeatSourceAmbient A.P A.d Λ c ℓ
    (fun j ↦ Complex.ofRealCLM ∘ (H j).value)
    (fun j ↦ Complex.ofRealCLM.contDiff.comp_contDiffOn (H j).smooth)
    F P.centers P.taper_pos P.taper_lt P.chart_pos P.chart_lt P.chart_inside i t x).re

/-- The ambient real source restricts to the real part of the intrinsic
packet forcing on the closed time slab. -/
theorem inwardStepHeatSource_apply_sphere {N Λ : ℕ} {a aStar J D d : ℝ}
    (P : InwardPacketData N Λ aStar J D d) (A : IncidentLabels N Λ)
    (c : ℕ → ℝ) (ℓ : ℝ) (i : ℕ) (F : Fin P.count → ℕ → SlowProfile a)
    (H : ℕ → InwardSmoothBackground a) (t : Ici a) (y : UnitSphere) :
    inwardStepHeatSource P A c ℓ i F H t y =
      (InwardSmoothBackground.packetSource H A.P A.d Λ c ℓ F P.centers
        P.taper_pos P.taper_lt P.chart_pos P.chart_lt P.chart_inside i t y).re := by
  unfold inwardStepHeatSource
  exact congrArg Complex.re (inwardPacketHeatSourceAmbient_restrict A.P A.d Λ c ℓ
    (fun j ↦ Complex.ofRealCLM ∘ (H j).value)
    (fun j ↦ Complex.ofRealCLM.contDiff.comp_contDiffOn (H j).smooth)
    F P.centers P.taper_pos P.taper_lt P.chart_pos P.chart_lt P.chart_inside i t y)

/-- On physical packets the source tapers equal one on their own closed
cores, vanish on each other core, and leave the slow pullback unchanged on
the corresponding core. -/
theorem InwardPacketData.inward_step_taper_on_core {N Λ : ℕ} {aStar J D d : ℝ}
    (P : InwardPacketData N Λ aStar J D d) {k : Fin P.count} {y : UnitSphere}
    (hy : dist y (P.centers k) ≤ 3 * D / J) :
    inwardPacketTaper (P.centers k) P.taper_pos P.taper_lt y = 1 ∧
      (∀ l, l ≠ k → inwardPacketTaper (P.centers l) P.taper_pos P.taper_lt y = 0) ∧
      ∀ (H : ℝ × Space → ℂ) t,
        inwardChartSlowPotential (P.centers k) J P.chart_pos P.chart_lt H
          (t, frameProjection (P.centers k) (J • (y : Space))) = H (t, y) := by
  refine ⟨inward_packet_taper_eq_one _ _ _ hy, ?_, ?_⟩
  · intro l hl
    apply inward_packet_taper_eq_zero
    have hd := P.taper_separated hl.symm
    have ht := dist_triangle (P.centers k) y (P.centers l)
    rw [dist_comm (P.centers k) y] at ht
    linarith
  · intro H t
    have hJ := zero_lt_one.trans_le P.radius_ge_one
    apply inward_chart_slow_potential_eq _ _ hJ P.chart_pos P.chart_lt P.chart_inside H t
    exact ((mul_le_mul_of_nonneg_left hy hJ.le).trans P.taper_inside.le)

/-- A single general-order inward step on physical packets with a common
initial time. The spherical inverse supplies the heat coefficient at degree i-2
with scale-D₁² decay. Its cutoff chart restriction enters both the axial and
characteristic updates at degree i-1 and the division that sets degree i.
Both fast coefficients have scale-one decay and amplitude D₁^(8*(i-1)). -/
theorem exists_weighted_inward_packet_one_step {ι : Type*} {N Λ i : ℕ}
    (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) (hi : 2 ≤ i) (c : ℕ → ℝ) (ℓ : ℝ)
    (CF : ℕ → ℕ → ℕ → ℝ) (CH : ℕ → ℕ → ℝ) (B : ℕ → ℝ)
    (hCF : ∀ n j b, 0 ≤ CF n j b) (hCH : ∀ n b, 0 ≤ CH n b) :
    ∃ δ > (0 : ℝ), ∀ {a : ℝ} (ha : a ∈ Icc (1 / 2 : ℝ) 1) (hstart : 1 - δ ≤ a)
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
  intro a ha hstart aStar J D D₁ d hD hJ hD₁ P hB hN₀ A p₀ F H hF₀ hnonres hF hH source heat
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

end

end NLW
