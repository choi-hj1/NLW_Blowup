module

public import NLW.Angular.InwardExteriorSlab
public import NLW.Angular.InwardTaperHistory

import NLW.Angular.JetMultipliers
import Mathlib.Tactic.NormNum

/-! # Exterior taper errors for singleton inward histories with varying starts -/

public section

open Set Metric
open NLW.SlowProfile

namespace NLW

private theorem inwardSpatialWord_sub_apply {a : ℝ} (w : List (ℝ × ℝ)) (F G : SlowProfile a) :
    inwardSpatialWord w (F - G) = inwardSpatialWord w F - inwardSpatialWord w G := by
  induction w with
  | nil => rfl
  | cons v w ih =>
    simp only [inwardSpatialWord, List.foldr_cons] at ih ⊢
    rw [ih, map_sub]

private theorem inwardSpatialWord_jet_bound {a : ℝ} (w : List (ℝ × ℝ))
    (F : SlowProfile a) (n j : ℕ) (z : profileDomain a) :
    (inwardSpatialWord w F).jetSeminorm n j z ≤
      (w.map fun v ↦ ‖((0, v) : ProfilePoint)‖).prod * F.jetSeminorm (n + w.length) j z := by
  induction w generalizing n with
  | nil => simp [inwardSpatialWord]
  | cons v w ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    change (directionalDerivation (0, v) (inwardSpatialWord w F)).jetSeminorm n j z ≤ _
    refine (jetSeminorm_directionalDerivation_le (0, v) _ n j z).trans ?_
    rw [mul_assoc, show n + (w.length + 1) = n + 1 + w.length by omega]
    exact mul_le_mul_of_nonneg_left (ih (n + 1)) (norm_nonneg _)

/-- A spatial taper commutator is controlled pointwise by the input jets up
to the requested order plus the word length. The constant is uniform in
the start and in taper radii at least one. -/
theorem exists_jetSeminorm_inwardTaperCommutator_le (w : List (ℝ × ℝ)) (n : ℕ) :
    ∃ L ≥ (0 : ℝ), ∀ {a D H : ℝ}, 1 ≤ D → (F : SlowProfile a) →
      ∀ (j : ℕ) (z : profileDomain a),
        (∀ i ≤ n + w.length, F.jetSeminorm i j z ≤ H) →
        (inwardTaperCommutator D w F).jetSeminorm n j z ≤ L * H := by
  obtain ⟨B, hB, hb⟩ := exists_jetSeminorm_inwardTaperFast_sub_le (n + w.length)
  obtain ⟨C, hC, hc⟩ := exists_jetSeminorm_inwardTaperFast_sub_le n
  let P := (w.map fun v ↦ ‖((0, v) : ProfilePoint)‖).prod
  have hP : 0 ≤ P := List.prod_nonneg (by
    intro v hv
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv
    exact norm_nonneg _)
  refine ⟨P * B + C * P, add_nonneg (mul_nonneg hP hB) (mul_nonneg hC hP), ?_⟩
  intro a D H hD F j z hF
  let G := inwardSpatialWord w (inwardTaperFast D F - F)
  let U := inwardSpatialWord w F
  let Q := inwardTaperFast D U - U
  have he : inwardTaperCommutator D w F = G + -Q := by
    dsimp only [inwardTaperCommutator, G, Q, U]
    rw [inwardSpatialWord_sub_apply]
    abel
  have hG : G.jetSeminorm n j z ≤ (P * B) * H :=
    (inwardSpatialWord_jet_bound w _ n j z).trans
      ((mul_le_mul_of_nonneg_left (hb hD F j z hF) hP).trans_eq (mul_assoc _ _ _).symm)
  have hQ : Q.jetSeminorm n j z ≤ (C * P) * H := by
    rw [mul_assoc]
    exact hc hD U j z (fun i hi ↦
      (inwardSpatialWord_jet_bound w F i j z).trans
        (mul_le_mul_of_nonneg_left (hF _ (Nat.add_le_add_right hi _)) hP))
  have hneg : (-Q).jetSeminorm n j z = Q.jetSeminorm n j z := by
    rw [← neg_one_smul ℚ Q, jetSeminorm_rat_smul]
    simp
  rw [he, add_mul]
  exact (jetSeminorm_add_le _ _ _ _ _).trans (add_le_add hG (hneg.symm ▸ hQ))

namespace InwardSequenceStage

local notation "baseTime" => (fun e : ℝ ↦ 1 - e ^ (1 / 8 : ℝ))

/-- Canonical singleton histories have rapidly small taper differences and
spatial taper commutators on the entire shrinking slab. The jet budget is
the fast estimate from varying-start induction with the envelope supports
as distance sets and time weight zero. The threshold is common to every
jet order, weight, prescribed power, and fixed power loss. -/
theorem History.exists_uniform_exterior_taper_error_of_varying_starts
    {ι : Type*} {ε J D d D₁ : ι → ℝ} {aStar : ℝ} {N Λ M : ℕ}
    {hN : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ} {ℓ : ℝ}
    (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))
    {p : ∀ u k, InitialProfile (baseTime (ε u)) (incidentLabels hN hΛ) ((P u).envelope k)}
    {S : ∀ u, ℕ → InwardSequenceStage (baseTime (ε u)) (fun _ : Unit ↦ (P u).count)}
    (hist : ∀ u, History (fun _ : Unit ↦ P u) (fun _ ↦ D₁ u) hN hΛ
      (fun _ ↦ p u) c ℓ M (S u))
    (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1)
    (hD : ∀ u, D u = ε u ^ (-(1 / 256 : ℝ)))
    (hd : ∀ u, 0 < d u) (hdD : ∀ u, d u ≤ D u) (hJ : ∀ u, 12 * D u ≤ J u)
    (hc : c 0 = 1)
    (hrec : ∀ (n : ℕ), 0 < n →
      (n : ℝ) * radialStationaryLogCoeff c n = c n - (if n = 1 then 2 else 0))
    (hforcing : ∀ u k, let A := incidentLabels hN hΛ
      resonantModes A.P A.d Λ (firstInwardForcing A.P A.d Λ (p u k).F0 (p u k).qIn) = 0)
    (hquarter : ∀ u k (j : AngularIndex N), ∀ t ∈ Ici (baseTime (ε u)), ∀ y,
      |angularTemporal N j * incidentAmplitude N Λ ((P u).envelope k) y *
        burgIntegral (angularDamping N Λ j) t| ≤ 1 / 4)
    (H₀ : ∀ u, InwardSmoothBackground (baseTime (ε u)))
    (hinit : ∀ u (ha : 0 ≤ baseTime (ε u)),
      let a := baseTime (ε u)
      let A := incidentLabels hN hΛ
      let Gb := radialPotentialCoeff a c ℓ
      let V := fun k (_ : ℕ) ↦ (H₀ u).chart ((P u).centers k)
        (P u).chart_pos (P u).chart_lt (P u).chart_inside
      let F := fun k ↦ (p u k).firstInwardInput
      let R := fun k ↦ inwardResonantKnownResidual A ℓ 2 (F k) (V k) Gb
      ∃ hR : ∀ k, RapidProfile a univ (R k).representative,
        let G := fun k ↦ inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ 2
          (inwardAxialPotentialUpdate A.P A.d Λ 2 (F k) (V k) Gb) (V k) Gb
          (IncidentLabels.incidentTransportVelocity hN hΛ ((P u).envelope_smooth k)
            ((P u).envelope_compact k) (hquarter u k) ha (hR k))
        S u 0 = initial (fun _ : Unit ↦ P u) (fun _ ↦ p u)
          (fun _ k ↦ G k 1) (fun _ k ↦ G k 2) (fun _ ↦ H₀ u))
    (hD₁ : ∀ u, 1 ≤ D₁ u) (hscale : ∀ u, D₁ u ≤ ε u ^ (-(1 / 128 : ℝ)))
    (hbound : ∀ n j s : ℕ, ∃ B ≥ (0 : ℝ), ∀ r ≤ M, ∀ u k m, m ≤ r + 2 →
      ∀ i ≤ n, ∀ l ≤ j, ∀ z : profileDomain (baseTime (ε u)),
        profileSlowWeight (tsupport ((P u).envelope k)) 0 s z *
          ((S u r).fast () k m).jetSeminorm i l z ≤ B * D₁ u ^ (8 * m)) :
    ∃ ε₀ > (0 : ℝ), ∀ (w : List (ℝ × ℝ)) (n j b s : ℕ) (A loss : ℝ),
      ∃ C ≥ (0 : ℝ), ∀ u, ε u ≤ ε₀ → ∀ r ≤ M, ∀ k m,
        ∀ z : profileDomain (baseTime (ε u)), |z.val.1 - 1| ≤ ε u ^ (1 / 8 : ℝ) →
        let F := (S u r).fast () k m
        let W := profileSlowWeight (tsupport ((P u).envelope k)) b s z
        ε u ^ (-loss) * (W * (inwardTaperFast (D u) F - F).jetSeminorm n j z) ≤ C * ε u ^ A ∧
        ε u ^ (-loss) * (W * (inwardTaperCommutator (D u) w F).jetSeminorm n j z) ≤
          C * ε u ^ A := by
  classical
  have hDge (u : ι) : 1 ≤ D u := by
    rw [hD u, ← Real.rpow_zero (ε u)]
    exact Real.rpow_le_rpow_of_exponent_ge (hε u) (hε₁ u) (by norm_num)
  obtain ⟨δ, hδ, _, hrapid⟩ := History.exists_uniform_exterior_fast_jets_le_rpow
    hN hΛ (fun u (_ : Unit) ↦ P u) hist hε hε₁ (fun _ ↦ hc) (fun _ ↦ hrec)
    (fun u _ ↦ hforcing u) (fun u _ ↦ hquarter u) (fun u _ ↦ hDge u) (fun u _ ↦ hJ u)
    (fun u _ ↦ H₀ u) (fun u ha ↦ by
      obtain ⟨hR, he⟩ := hinit u ha
      exact ⟨fun _ k ↦ hR k, he⟩)
    (fun u _ ↦ hD₁ u) (fun u _ ↦ by simpa only [neg_div] using hscale u) (fun n j s ↦ by
      obtain ⟨B, hB, hb⟩ := hbound n j s
      exact ⟨B, hB, fun u r hr _ k m hm z _ _ ↦ hb r hr u k m hm n le_rfl j le_rfl z⟩)
  let η : ℝ := (2 : ℝ) ^ (-256 : ℝ)
  have hη : 0 < η := Real.rpow_pos_of_pos (by norm_num) _
  have hηpow : η ^ (-(1 / 256 : ℝ)) = 2 := by
    change ((2 : ℝ) ^ (-256 : ℝ)) ^ (-(1 / 256 : ℝ)) = 2
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  refine ⟨min δ η, lt_min hδ hη, ?_⟩
  intro w n j b s A loss
  choose B hB hb using fun i : Fin (n + w.length + 1) ↦ hrapid i.val j b s (A + loss)
  let Bsum := ∑ i, B i
  have hBsum : 0 ≤ Bsum := Finset.sum_nonneg fun i _ ↦ hB i
  obtain ⟨L, hL, hdiff⟩ := exists_jetSeminorm_inwardTaperFast_sub_le n
  obtain ⟨T, hT, hcomm⟩ := exists_jetSeminorm_inwardTaperCommutator_le w n
  let C := (L + T) * Bsum
  have hC : 0 ≤ C := mul_nonneg (add_nonneg hL hT) hBsum
  refine ⟨C, hC, ?_⟩
  intro u hu r hr k m z hz
  let F := (S u r).fast () k m
  let K := tsupport ((P u).envelope k)
  let W := profileSlowWeight K b s z
  let E := ε u ^ (-loss)
  have hW : 0 < W := zero_lt_one.trans_le (one_le_profile_slow_weight K b s z)
  have hE : 0 ≤ E := Real.rpow_nonneg (hε u).le _
  have hA : 0 ≤ ε u ^ A := Real.rpow_nonneg (hε u).le _
  change E * (W * (inwardTaperFast (D u) F - F).jetSeminorm n j z) ≤ C * ε u ^ A ∧
    E * (W * (inwardTaperCommutator (D u) w F).jetSeminorm n j z) ≤ C * ε u ^ A
  by_cases hy : frameChartPlanarNorm z.val.2 < 3 * D u
  · have hpos := zero_lt_one.trans_le (hDge u)
    rw [jetSeminorm_inwardTaperFast_sub_eq_zero hpos _ _ _ _ hy,
      jetSeminorm_inwardTaperCommutator_eq_zero hpos _ _ _ _ _ (Or.inl hy)]
    simpa only [mul_zero] using And.intro (mul_nonneg hC hA) (mul_nonneg hC hA)
  have hDtwo : 2 ≤ D u := by
    rw [← hηpow, hD u]
    exact Real.rpow_le_rpow_of_nonpos (hε u) (hu.trans (min_le_right _ _)) (by norm_num)
  have hK : K.Nonempty := by
    obtain ⟨q, hq⟩ := (P u).packets_nonempty (hd u) (hdD u) k
    have hq' : dist q q ≤ (d u / J u) / 20 := by
      rw [dist_self]
      exact div_nonneg (div_nonneg (hd u).le (zero_le_one.trans (P u).radius_ge_one))
        (by norm_num)
    have he := ((P u).envelope_on_core k q hq q hq').2
    exact ⟨_, subset_closure (Function.mem_support.mpr (he.trans_ne one_ne_zero))⟩
  have hout : 1 ≤ infDist z.val.2 K :=
    (by linarith only [hDtwo] : 1 ≤ D u / 2).trans
      (inward_taper_le_infDist hK ((P u).envelope_disk k) (le_of_not_gt hy))
  let H := Bsum * ε u ^ (A + loss) / W
  have hlocal (i : ℕ) (hi : i ≤ n + w.length) : F.jetSeminorm i j z ≤ H := by
    let ix : Fin (n + w.length + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
    have hle : B ix ≤ Bsum := Finset.single_le_sum (fun l _ ↦ hB l) (Finset.mem_univ ix)
    apply (le_div_iff₀ hW).2
    rw [mul_comm]
    exact (hb ix u (hu.trans (min_le_left _ _)) r hr () k m z hz hout).trans
      (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (hε u).le _))
  have htransfer {Y L' : ℝ} (hY : Y ≤ L' * H) (hL' : L' ≤ L + T) :
      E * (W * Y) ≤ C * ε u ^ A := by
    calc
      _ ≤ E * (W * (L' * H)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY hW.le) hE
      _ = (L' * Bsum) * (E * ε u ^ (A + loss)) := by
        dsimp only [H]
        rw [mul_left_comm W L', mul_div_cancel₀ _ hW.ne']
        ring
      _ = (L' * Bsum) * ε u ^ A := by
        dsimp only [E]
        rw [← Real.rpow_add (hε u), show -loss + (A + loss) = A by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL' hBsum) hA
  exact ⟨htransfer (hdiff (hDge u) F j z (fun i hi ↦
    hlocal i (hi.trans (Nat.le_add_right _ _)))) (le_add_of_nonneg_right hT),
    htransfer (hcomm (hDge u) F j z hlocal) (le_add_of_nonneg_left hL)⟩

end InwardSequenceStage
end NLW
