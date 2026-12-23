module

public import NLW.Angular.InwardPhysicalHistory
public import NLW.Angular.InwardTaper

import NLW.Angular.JetMultipliers
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Spatial taper estimates for physical inward histories -/

public section

open Set Filter Metric
open scoped ContDiff Topology

namespace NLW

open SlowProfile

/-- The physical chord cutoff in each chart of the packet cover is smooth on
the ambient space. -/
theorem InwardPacketData.contDiff_spatialCoverCutoff {N Λ : ℕ} {aStar J D d : ℝ}
    (P : InwardPacketData N Λ aStar J D d) (k : Fin P.count) :
    ContDiff ℝ ∞ (fun x : Space ↦
      radialCutoff P.taper_pos P.taper_lt (x - (P.centers k : Space))) :=
  (contDiff_radialCutoff _ _).comp (contDiff_id.sub contDiff_const)

/-- Multiplying a coefficient representative by the planar cutoff gives a
smooth representative on the entire slow slab. -/
theorem contDiffOn_inwardTaperFast_coeff {a : ℝ} (D : ℝ) (F : SlowProfile a)
    (q : WaveLattice) :
    ContDiffOn ℝ ∞ (fun z : ProfilePoint ↦
      (inwardSpatialTaper D z.2 : ℂ) * F.representative z q) (profileDomain a) :=
  (Complex.ofRealCLM.contDiff.comp
    ((contDiff_inwardSpatialTaper D).comp contDiff_snd)).contDiffOn.mul
      (F.locallyRapid_representative.contDiffOn q)

/-- Weighted jets of the planar tapered coefficient retain the original
time, distance, and lattice weights, uniformly for radii at least one. -/
theorem exists_weighted_jetSeminorm_inwardTaperFast_le (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {a D H : ℝ}, 1 ≤ D → (F : SlowProfile a) →
      ∀ (K : Set (ℝ × ℝ)) (j b s : ℕ) (z : profileDomain a),
      (∀ i ≤ n, profileSlowWeight K b s z * F.jetSeminorm i j z ≤ H) →
      profileSlowWeight K b s z * (inwardTaperFast D F).jetSeminorm n j z ≤ C * H := by
  obtain ⟨L, hL, hbound⟩ := exists_jetSeminorm_inwardTaperFast_sub_le n
  refine ⟨1 + L, by positivity, ?_⟩
  intro a D H hD F K j b s z hF
  let W := profileSlowWeight K b s z
  have hW : 0 < W := zero_lt_one.trans_le (one_le_profile_slow_weight K b s z)
  have hlocal (i : ℕ) (hi : i ≤ n) : F.jetSeminorm i j z ≤ H / W :=
    (le_div_iff₀ hW).mpr (by simpa only [mul_comm] using hF i hi)
  have hErr := mul_le_mul_of_nonneg_left (hbound hD F j z hlocal) hW.le
  change W * _ ≤ _ at hErr ⊢
  rw [show W * (L * (H / W)) = L * H by rw [mul_left_comm, mul_div_cancel₀ _ hW.ne']] at hErr
  have hadd := mul_le_mul_of_nonneg_left
    (jetSeminorm_add_le F (inwardTaperFast D F - F) n j z) hW.le
  rw [add_sub_cancel, mul_add] at hadd
  exact hadd.trans ((add_le_add (hF n le_rfl) hErr).trans_eq (by ring))

/-- A word of constant spatial derivatives in the planar chart, with the
head of the list acting last. -/
@[expose] noncomputable def inwardSpatialWord {a : ℝ} (w : List (ℝ × ℝ)) (F : SlowProfile a) :
    SlowProfile a :=
  w.foldr (fun v G ↦ directionalDerivation (0, v) G) F

/-- The commutator of a spatial derivative word with multiplication by the
planar taper. Singleton and two-letter words give the first and second
spatial derivatives, including mixed derivatives. -/
@[expose] noncomputable def inwardTaperCommutator {a : ℝ} (D : ℝ)
    (w : List (ℝ × ℝ)) (F : SlowProfile a) : SlowProfile a :=
  inwardSpatialWord w (inwardTaperFast D F) - inwardTaperFast D (inwardSpatialWord w F)

/-- The planar taper acts by multiplication by its joint zero-mode
profile, obtained by tapering the convolution unit. -/
theorem inwardTaperFast_eq_mul {a : ℝ} (D : ℝ) (F : SlowProfile a) :
    inwardTaperFast D F = inwardTaperFast D (1 : SlowProfile a) * F := by
  let f := Complex.ofRealCLM ∘ (fun z : ProfilePoint ↦ inwardSpatialTaper D z.2)
  have hf : ContDiff ℝ ∞ f :=
    Complex.ofRealCLM.contDiff.comp ((contDiff_inwardSpatialTaper D).comp contDiff_snd)
  have hunit : inwardTaperFast D (1 : SlowProfile a) = zeroMode f hf.contDiffOn := by
    apply SlowProfile.ext
    intro z q
    rw [inwardTaperFast_apply, one_apply, zeroMode_apply]
    rfl
  rw [hunit]
  apply SlowProfile.ext
  intro z q
  rw [inwardTaperFast_apply, zeroMode_mul_apply]
  rfl

/-- The first spatial commutator differentiates the taper once. -/
theorem inwardTaperCommutator_singleton {a : ℝ} (D : ℝ) (v : ℝ × ℝ) (F : SlowProfile a) :
    inwardTaperCommutator D [v] F =
      directionalDerivation (0, v) (inwardTaperFast D (1 : SlowProfile a)) * F := by
  change directionalDerivation (0, v) (inwardTaperFast D F) -
    inwardTaperFast D (directionalDerivation (0, v) F) = _
  rw [inwardTaperFast_eq_mul D F, inwardTaperFast_eq_mul D (directionalDerivation (0, v) F),
    Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

/-- The second spatial commutator contains the mixed derivative of the
taper and the two products with one derivative on each factor. -/
theorem inwardTaperCommutator_pair {a : ℝ} (D : ℝ) (v w : ℝ × ℝ) (F : SlowProfile a) :
    let T := inwardTaperFast D (1 : SlowProfile a)
    let dv := directionalDerivation (a := a) (0, v)
    let dw := directionalDerivation (a := a) (0, w)
    inwardTaperCommutator D [v, w] F =
      dv (dw T) * F + dv T * dw F + dw T * dv F := by
  intro T dv dw
  change dv (dw (inwardTaperFast D F)) - inwardTaperFast D (dv (dw F)) = _
  rw [inwardTaperFast_eq_mul D F, inwardTaperFast_eq_mul D (dv (dw F)),
    dw.leibniz, smul_eq_mul, smul_eq_mul, map_add, dv.leibniz, dv.leibniz]
  simp only [smul_eq_mul]
  change (T * dv (dw F) + dw F * dv T + (F * dv (dw T) + dw T * dv F)) -
    T * dv (dw F) = _
  ring

private theorem inwardSpatialWord_sub {a : ℝ} (w : List (ℝ × ℝ)) (F G : SlowProfile a) :
    inwardSpatialWord w (F - G) = inwardSpatialWord w F - inwardSpatialWord w G := by
  induction w with
  | nil => rfl
  | cons v w ih =>
    simp only [inwardSpatialWord, List.foldr_cons] at ih ⊢
    rw [ih, map_sub]

private theorem jetSeminorm_inwardSpatialWord_le {a : ℝ} (w : List (ℝ × ℝ))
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

private theorem inwardSpatialWord_eqOn {a : ℝ} (w : List (ℝ × ℝ))
    {F G : SlowProfile a} {U : Set ProfilePoint} (hU : IsOpen U)
    (h : ∀ z : profileDomain a, z.val ∈ U → ∀ q, F z q = G z q) :
    ∀ z : profileDomain a, z.val ∈ U → ∀ q,
      inwardSpatialWord w F z q = inwardSpatialWord w G z q := by
  induction w with
  | nil => exact h
  | cons v w ih =>
    intro z hz q
    change directionalDerivation (0, v) (inwardSpatialWord w F) z q =
      directionalDerivation (0, v) (inwardSpatialWord w G) z q
    rw [directionalDerivation_apply, directionalDerivation_apply]
    have he : (fun y ↦ (inwardSpatialWord w F).representative y q) =ᶠ[𝓝[profileDomain a] z.val]
        (fun y ↦ (inwardSpatialWord w G).representative y q) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hz), self_mem_nhdsWithin]
        with y hy hya
      rw [(inwardSpatialWord w F).representative_apply ⟨y, hya⟩ q,
        (inwardSpatialWord w G).representative_apply ⟨y, hya⟩ q]
      exact ih ⟨y, hya⟩ hy q
    change fderivWithin ℝ _ (profileDomain a) z.val (0, v) =
      fderivWithin ℝ _ (profileDomain a) z.val (0, v)
    rw [he.fderivWithin_eq_of_mem z.property]

private theorem continuous_taperHistory_planarNorm : Continuous frameChartPlanarNorm := by
  have he (y : ℝ × ℝ) : Real.sqrt (y.1 ^ 2 + y.2 ^ 2) = frameChartPlanarNorm y := by
    rw [← frameChart_pair_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [← funext he]
  exact ((continuous_fst.pow 2).add (continuous_snd.pow 2)).sqrt

private theorem jetSeminorm_inwardTaperCommutator_eq_zero_on {a D : ℝ}
    (w : List (ℝ × ℝ)) (F : SlowProfile a) (n j : ℕ)
    (z : profileDomain a) {U : Set ProfilePoint} (hU : IsOpen U) (hz : z.val ∈ U)
    {c : ℝ} (hc : c = 0 ∨ c = 1) (hcut : ∀ x ∈ U, inwardSpatialTaper D x.2 = c) :
    (inwardTaperCommutator D w F).jetSeminorm n j z = 0 := by
  let G := inwardTaperCommutator D w F
  have he : G.representative =ᶠ[𝓝[profileDomain a] z.val] 0 := by
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hz), self_mem_nhdsWithin]
      with y hy hya
    funext q
    rw [G.representative_apply ⟨y, hya⟩ q]
    change inwardSpatialWord w (inwardTaperFast D F) ⟨y, hya⟩ q -
      inwardTaperFast D (inwardSpatialWord w F) ⟨y, hya⟩ q = 0
    rw [inwardTaperFast_apply, hcut y hy]
    rcases hc with rfl | rfl
    · rw [Complex.ofReal_zero, zero_mul, sub_zero]
      have hw : inwardSpatialWord w (0 : SlowProfile a) = 0 := by
        induction w with
        | nil => rfl
        | cons v w ih =>
          change directionalDerivation (0, v) (inwardSpatialWord w 0) = 0
          rw [ih, map_zero]
      rw [inwardSpatialWord_eqOn w hU (G := 0) (fun x hx r ↦ by
        rw [inwardTaperFast_apply, hcut x.val hx, Complex.ofReal_zero, zero_mul, zero_apply])
        ⟨y, hya⟩ hy q, hw, zero_apply]
    · rw [Complex.ofReal_one, one_mul]
      exact sub_eq_zero.mpr (inwardSpatialWord_eqOn w hU (fun x hx r ↦ by
        rw [inwardTaperFast_apply, hcut x.val hx, Complex.ofReal_one, one_mul]) ⟨y, hya⟩ hy q)
  change G.jetSeminorm n j z = 0
  unfold jetSeminorm profileJetSeminorm
  rw [← tsum_zero]
  apply tsum_congr
  intro q
  rw [profile_jet_eq_of_eventuallyEq z.property he n q]
  change latticeWeight q ^ j * ‖iteratedFDerivWithin ℝ n (0 : ProfilePoint → ℂ)
    (profileDomain a) z.val‖ = 0
  rw [iteratedFDerivWithin_zero, Pi.zero_apply, norm_zero, mul_zero]

/-- All jets of the taper commutator vanish off the closed transition
annulus, including at points on the initial time boundary. -/
theorem jetSeminorm_inwardTaperCommutator_eq_zero {a D : ℝ} (hD : 0 < D)
    (w : List (ℝ × ℝ)) (F : SlowProfile a) (n j : ℕ) (z : profileDomain a)
    (hz : frameChartPlanarNorm z.val.2 < 3 * D ∨ 4 * D < frameChartPlanarNorm z.val.2) :
    (inwardTaperCommutator D w F).jetSeminorm n j z = 0 := by
  rcases hz with h | h
  · exact jetSeminorm_inwardTaperCommutator_eq_zero_on w F n j z
      (isOpen_lt (continuous_taperHistory_planarNorm.comp continuous_snd) continuous_const)
      h (Or.inr rfl) (fun _ hx ↦ inwardSpatialTaper_eq_one hD hx.le)
  · exact jetSeminorm_inwardTaperCommutator_eq_zero_on w F n j z
      (isOpen_lt continuous_const (continuous_taperHistory_planarNorm.comp continuous_snd))
      h (Or.inl rfl) (fun _ hx ↦ inwardSpatialTaper_eq_zero hD hx.le)


/-- Each commutator coefficient has topological support in the closed
transition annulus of the spatial taper. -/
theorem tsupport_inwardTaperCommutator_subset {a D : ℝ} (hD : 0 < D)
    (w : List (ℝ × ℝ)) (F : SlowProfile a) (q : WaveLattice) :
    tsupport (fun z : profileDomain a ↦ inwardTaperCommutator D w F z q) ⊆
      {z | 3 * D ≤ frameChartPlanarNorm z.val.2 ∧ frameChartPlanarNorm z.val.2 ≤ 4 * D} := by
  have hcont := continuous_taperHistory_planarNorm.comp
    (continuous_snd.comp (continuous_subtypeVal : Continuous (Subtype.val : profileDomain a → ProfilePoint)))
  apply closure_minimal _ ((isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const))
  intro z hz
  change 3 * D ≤ frameChartPlanarNorm z.val.2 ∧ frameChartPlanarNorm z.val.2 ≤ 4 * D
  by_contra! hz'
  have hout : frameChartPlanarNorm z.val.2 < 3 * D ∨ 4 * D < frameChartPlanarNorm z.val.2 :=
    (lt_or_ge (frameChartPlanarNorm z.val.2) (3 * D)).imp id hz'
  have he := jetSeminorm_inwardTaperCommutator_eq_zero hD w F 0 0 z hout
  rw [jetSeminorm_zero_order] at he
  have hnorm := RapidSeries.norm_apply_le_weightedMass 0 (inwardTaperCommutator D w F z) q
  rw [he, norm_le_zero_iff] at hnorm
  exact hz hnorm

private theorem inwardSpatialWord_weighted_jets {ι : Type*} {a : ℝ}
    {K : ι → Set (ℝ × ℝ)} {B : ι → ℝ} (F : ι → SlowProfile a)
    (hF : ∀ n j b s : ℕ, ∃ C ≥ (0 : ℝ), ∀ u, ∀ i ≤ n, ∀ z : profileDomain a,
      profileSlowWeight (K u) b s z * (F u).jetSeminorm i j z ≤ C * B u)
    (w : List (ℝ × ℝ)) (n j b s : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ u, ∀ i ≤ n, ∀ z : profileDomain a,
      profileSlowWeight (K u) b s z * (inwardSpatialWord w (F u)).jetSeminorm i j z ≤ C * B u := by
  obtain ⟨C, hC, hb⟩ := hF (n + w.length) j b s
  let L := (w.map fun v ↦ ‖((0, v) : ProfilePoint)‖).prod
  have hL : 0 ≤ L := List.prod_nonneg (by
    intro y hy
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
    exact norm_nonneg _)
  refine ⟨L * C, mul_nonneg hL hC, fun u i hi z ↦ ?_⟩
  let W := profileSlowWeight (K u) b s z
  have hW : 0 ≤ W := zero_le_one.trans (one_le_profile_slow_weight _ _ _ _)
  calc
    _ ≤ W * (L * (F u).jetSeminorm (i + w.length) j z) :=
      mul_le_mul_of_nonneg_left (jetSeminorm_inwardSpatialWord_le w (F u) i j z) hW
    _ = L * (W * (F u).jetSeminorm (i + w.length) j z) := mul_left_comm _ _ _
    _ ≤ L * (C * B u) := mul_le_mul_of_nonneg_left
      (hb u (i + w.length) (Nat.add_le_add_right hi _) z) hL
    _ = _ := (mul_assoc _ _ _).symm

private theorem inwardTaperHistory_scale {ε A loss : ℝ} {m t : ℕ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (ht : A + loss + (m : ℝ) / 16 ≤ (t : ℝ) / 256) :
    ε ^ (-loss) * ((ε ^ (-(1 / 128 : ℝ))) ^ (8 * m) /
        (ε ^ (-(1 / 256 : ℝ)) / 2) ^ t) ≤ (2 : ℝ) ^ t * ε ^ A := by
  have hm : (ε ^ (-(1 / 128 : ℝ))) ^ (8 * m) = ε ^ (-(m : ℝ) / 16) := by
    rw [← Real.rpow_mul_natCast hε.le, Nat.cast_mul, Nat.cast_ofNat]
    congr 1
    ring
  have hp : (ε ^ (-(1 / 256 : ℝ))) ^ t = ε ^ (-(t : ℝ) / 256) := by
    rw [← Real.rpow_mul_natCast hε.le]
    congr 1
    ring
  rw [div_pow, hm, hp, div_div_eq_mul_div]
  calc
    _ = (2 : ℝ) ^ t * ((ε ^ (-loss) * ε ^ (-(m : ℝ) / 16)) /
        ε ^ (-(t : ℝ) / 256)) := by ring
    _ = (2 : ℝ) ^ t * ε ^ (-loss + (-(m : ℝ) / 16) - (-(t : ℝ) / 256)) := by
      rw [← Real.rpow_add hε, ← Real.rpow_sub hε]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by linarith only [ht])) (by positivity)

/-- The actual taper difference is rapidly small with any fixed time,
distance, and lattice weights, even after a fixed power loss. The index
family can include chart, stage, and coefficient indices. -/
theorem exists_weighted_rapid_inwardTaperFast_sub
    {ι : Type*} {a : ℝ} {M : ℕ} {ε D D₁ : ι → ℝ}
    {K : ι → Set (ℝ × ℝ)} {m : ι → ℕ} (F : ι → SlowProfile a)
    (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1) (hm : ∀ u, m u ≤ M)
    (hD : ∀ u, D u = ε u ^ (-(1 / 256 : ℝ)))
    (hD₁ : ∀ u, D₁ u = ε u ^ (-(1 / 128 : ℝ)))
    (hK : ∀ u, (K u).Nonempty) (hcore : ∀ u, K u ⊆ frameChartDisk (2 * D u))
    (hF : ∀ n j b s : ℕ, ∃ C ≥ (0 : ℝ), ∀ u, ∀ i ≤ n, ∀ z : profileDomain a,
      profileSlowWeight (K u) b s z * (F u).jetSeminorm i j z ≤ C * D₁ u ^ (8 * m u))
    (n j b s : ℕ) (A loss : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ u, ∀ z : profileDomain a,
      ε u ^ (-loss) * (profileSlowWeight (K u) b s z *
        (inwardTaperFast (D u) (F u) - F u).jetSeminorm n j z) ≤ C * ε u ^ A := by
  obtain ⟨t, ht⟩ := exists_nat_ge (256 * (A + loss + (M : ℝ) / 16))
  obtain ⟨B, hB, hb⟩ := hF n j b (s + t)
  obtain ⟨L, hL, hLbound⟩ := exists_jetSeminorm_inwardTaperFast_sub_le n
  refine ⟨L * B * (2 : ℝ) ^ t, by positivity, ?_⟩
  intro u z
  have hDge : 1 ≤ D u := by
    rw [hD u, ← Real.rpow_zero (ε u)]
    exact Real.rpow_le_rpow_of_exponent_ge (hε u) (hε₁ u) (by norm_num)
  have hDpos := zero_lt_one.trans_le hDge
  by_cases hz : frameChartPlanarNorm z.val.2 < 3 * D u
  · rw [jetSeminorm_inwardTaperFast_sub_eq_zero hDpos _ _ _ _ hz, mul_zero, mul_zero]
    exact mul_nonneg (mul_nonneg (mul_nonneg hL hB) (by positivity))
      (Real.rpow_nonneg (hε u).le _)
  let d := (D u / 2) ^ t
  let W := profileSlowWeight (K u) b s z
  have hd : 0 < d := pow_pos (div_pos hDpos (by norm_num)) _
  have hW : 0 < W := zero_lt_one.trans_le (one_le_profile_slow_weight _ _ _ _)
  have hdist := inward_taper_le_infDist (hK u) (hcore u) (le_of_not_gt hz)
  have hweight : W * d ≤ profileSlowWeight (K u) b (s + t) z := by
    have hp : d ≤ (1 + infDist z.val.2 (K u)) ^ t :=
      pow_le_pow_left₀ (by positivity) (hdist.trans (le_add_of_nonneg_left zero_le_one)) t
    simpa only [W, profileSlowWeight, pow_add, mul_assoc] using mul_le_mul_of_nonneg_left hp hW.le
  have hlocal (i : ℕ) (hi : i ≤ n) :
      (F u).jetSeminorm i j z ≤ (B * D₁ u ^ (8 * m u)) / (W * d) := by
    apply (le_div_iff₀ (mul_pos hW hd)).2
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hweight ((F u).jetSeminorm_nonneg i j z)).trans (hb u i hi z)
  have hmt : A + loss + (m u : ℝ) / 16 ≤ (t : ℝ) / 256 := by
    have hm' : (m u : ℝ) ≤ M := by exact_mod_cast hm u
    linarith only [ht, hm']
  have hscale : ε u ^ (-loss) * (D₁ u ^ (8 * m u) / d) ≤ (2 : ℝ) ^ t * ε u ^ A := by
    dsimp only [d]
    rw [hD u, hD₁ u]
    exact inwardTaperHistory_scale (hε u) (hε₁ u) hmt
  calc
    _ ≤ ε u ^ (-loss) * (W * (L * ((B * D₁ u ^ (8 * m u)) / (W * d)))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hLbound hDge (F u) j z hlocal) hW.le)
        (Real.rpow_nonneg (hε u).le _)
    _ = (L * B) * (ε u ^ (-loss) * (D₁ u ^ (8 * m u) / d)) := by
      field_simp [hW.ne', hd.ne']
    _ ≤ (L * B) * ((2 : ℝ) ^ t * ε u ^ A) :=
      mul_le_mul_of_nonneg_left hscale (mul_nonneg hL hB)
    _ = _ := by ring

/-- Spatial commutators of the actual taper are rapidly small at every
fixed order with arbitrary time, distance, and lattice weights. -/
theorem exists_weighted_rapid_inwardTaperCommutator
    {ι : Type*} {a : ℝ} {M : ℕ} {ε D D₁ : ι → ℝ}
    {K : ι → Set (ℝ × ℝ)} {m : ι → ℕ} (F : ι → SlowProfile a)
    (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1) (hm : ∀ u, m u ≤ M)
    (hD : ∀ u, D u = ε u ^ (-(1 / 256 : ℝ)))
    (hD₁ : ∀ u, D₁ u = ε u ^ (-(1 / 128 : ℝ)))
    (hK : ∀ u, (K u).Nonempty) (hcore : ∀ u, K u ⊆ frameChartDisk (2 * D u))
    (hF : ∀ n j b s : ℕ, ∃ C ≥ (0 : ℝ), ∀ u, ∀ i ≤ n, ∀ z : profileDomain a,
      profileSlowWeight (K u) b s z * (F u).jetSeminorm i j z ≤ C * D₁ u ^ (8 * m u))
    (w : List (ℝ × ℝ)) (n j b s : ℕ) (A loss : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ u, ∀ z : profileDomain a,
      ε u ^ (-loss) * (profileSlowWeight (K u) b s z *
        (inwardTaperCommutator (D u) w (F u)).jetSeminorm n j z) ≤ C * ε u ^ A := by
  have hrapid := exists_weighted_rapid_inwardTaperFast_sub F hε hε₁ hm hD hD₁ hK hcore hF
  obtain ⟨B, hB, hb⟩ := hrapid (n + w.length) j b s A loss
  obtain ⟨C, hC, hc⟩ := exists_weighted_rapid_inwardTaperFast_sub
    (fun u ↦ inwardSpatialWord w (F u)) hε hε₁ hm hD hD₁ hK hcore
    (inwardSpatialWord_weighted_jets F hF w) n j b s A loss
  let L := (w.map fun v ↦ ‖((0, v) : ProfilePoint)‖).prod
  have hL : 0 ≤ L := List.prod_nonneg (by
    intro y hy
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
    exact norm_nonneg _)
  refine ⟨L * B + C, by positivity, fun u z ↦ ?_⟩
  let T := inwardTaperFast (a := a) (D u)
  let G := inwardSpatialWord w (T (F u) - F u)
  let H := T (inwardSpatialWord w (F u)) - inwardSpatialWord w (F u)
  have he : inwardTaperCommutator (D u) w (F u) = G + -H := by
    dsimp only [inwardTaperCommutator, G, H, T]
    rw [inwardSpatialWord_sub]
    abel
  let E := ε u ^ (-loss)
  let W := profileSlowWeight (K u) b s z
  have hE : 0 ≤ E := Real.rpow_nonneg (hε u).le _
  have hW : 0 ≤ W := zero_le_one.trans (one_le_profile_slow_weight _ _ _ _)
  have hG : E * (W * G.jetSeminorm n j z) ≤ L * (B * ε u ^ A) := by
    calc
      _ ≤ E * (W * (L * (T (F u) - F u).jetSeminorm (n + w.length) j z)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (jetSeminorm_inwardSpatialWord_le w _ n j z) hW) hE
      _ = L * (E * (W * (T (F u) - F u).jetSeminorm (n + w.length) j z)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hb u z) hL
  rw [he]
  change E * (W * _) ≤ _
  calc
    _ ≤ E * (W * (G.jetSeminorm n j z + (-H).jetSeminorm n j z)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (jetSeminorm_add_le _ _ _ _ _) hW) hE
    _ ≤ L * (B * ε u ^ A) + C * ε u ^ A := by
      have hneg : (-H).jetSeminorm n j z = H.jetSeminorm n j z := by
        rw [← neg_one_smul ℚ H, jetSeminorm_rat_smul]
        simp
      simp only [hneg, mul_add]
      exact add_le_add hG (hc u z)
    _ = _ := by ring

/-- The physical construction produces a single history on each eligible
slab. Its actual planar taper retains the weighted fast estimates, and its
taper difference and spatial commutators are rapidly small in every fixed
slow and lattice order. The physical heat, compatibility, and cancellation
properties are those of the same history. -/
theorem exists_tapered_inward_packet_history_physical {N Λ : ℕ}
    (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) (M : ℕ) :
    let hN₀ : 0 < N := (by decide : 0 < (56033280 : ℕ)).trans_le hN
    let A := incidentLabels hN₀ hΛ
    ∃ (aStar : ℝ) (c : ℕ → ℝ),
      let ℓ : ℝ := (aStar / 16) / ((Λ : ℝ) ^ 2 * N)
      0 < aStar ∧ aStar ≤ 1 ∧ 0 < ℓ ∧ c 0 = 1 ∧ c 1 = 2 ∧
      (∀ j : ℕ, 0 < j →
        (j : ℝ) * radialStationaryLogCoeff c j = c j - (if j = 1 then 2 else 0)) ∧
      ∀ (ι : Type*) (ε J D D₁ : ι → ℝ),
        (∀ u, 0 < ε u) → (∀ u, ε u ≤ 1) →
        (∀ u, D u = ε u ^ (-(1 / 256 : ℝ))) → (∀ u, D₁ u = ε u ^ (-(1 / 128 : ℝ))) →
        ∀ (d : ℝ) (hd : 1 ≤ d) (hdD : ∀ u, d ≤ D u),
        (∀ u, 120 * D u ≤ D₁ u) → (∀ u, D₁ u ≤ J u) →
        ∃ (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) d) (a₀ : ℝ),
          a₀ ∈ Ico (1 / 2 : ℝ) 1 ∧ ∀ a ∈ Ico a₀ 1,
          ∃ (p : ∀ u k, InitialProfile a A ((P u).envelope k))
            (H₀ : ι → InwardSmoothBackground a)
            (S : ℕ → InwardSequenceStage a (fun u => (P u).count)),
            let source := fun u => globalFirstHeatSource N Λ (P u).centers (P u).envelope
              (P u).radius_ge_one (hd.trans (hdD u))
            let V := fun r u k m => ((S r).slow u m).chart ((P u).centers k)
              (P u).chart_pos (P u).chart_lt (P u).chart_inside
            let T := fun r u k m => inwardTaperFast (D u) ((S r).fast u k m)
            InwardSequenceStage.History P D₁ hN₀ hΛ p c ℓ M S ∧
            (∀ r ≤ M, ∀ u, (S r).slow u 0 = H₀ u) ∧
            (∀ u, inward_adjusted_heat_rule (J u) (D₁ u) (P u).correction 0 (source u) (H₀ u) ∧
              SolvesInwardSphericalHeat (J u) (source u) (H₀ u)) ∧
            (∀ (u : ι) {L : ℕ} {Fphys : Fin (P u).count → ℕ → SlowProfile a}
              {Hphys : ℕ → InwardSmoothBackground a}, 0 < L →
              InwardPacketStage (P u) (p u) c L Fphys Hphys (D₁ u) →
              (∀ t ≥ a, ∀ y : UnitSphere, (Hphys 0).value (t, y) = (H₀ u).value (t, y)) ∧
              ∀ k, (Hphys 0).chart ((P u).centers k) (P u).chart_pos
                (P u).chart_lt (P u).chart_inside = V 0 u k 0) ∧
            (∀ r ≤ M, ∀ u k, InwardDefectStage (p u k) ℓ ((S r).fast u k)
              (V r u k) (radialPotentialCoeff a c ℓ) (r + 2)) ∧
            (∀ r ≤ M, ∀ u k j, j ≤ r + 2 → ∀ (z : profileDomain a) (q : WaveLattice), q ≠ 0 →
              profileResidualCoeff (inwardProfileOperators a A.P A.d Λ) (kappa a) (ell a ℓ)
                j ((S r).fast u k) (V r u k) (radialPotentialCoeff a c ℓ) z q = 0) ∧
            (∀ n j b s : ℕ, ∃ C ≥ (0 : ℝ), ∀ r ≤ M, ∀ u k m, m ≤ r + 2 →
              ∀ l ≤ n, ∀ w ≤ j, ∀ z : profileDomain a,
                profileSlowWeight (tsupport ((P u).envelope k)) b s z *
                  ((S r).fast u k m).jetSeminorm l w z ≤ C * D₁ u ^ (8 * m)) ∧
            (∀ n j b s : ℕ, ∃ C ≥ (0 : ℝ), ∀ r ≤ M, ∀ u k m, m ≤ r + 2 →
              ∀ z : profileDomain a, profileSlowWeight (tsupport ((P u).envelope k)) b s z *
                (T r u k m).jetSeminorm n j z ≤ C * D₁ u ^ (8 * m)) ∧
            (∀ n j b s : ℕ, ∀ A loss : ℝ, ∃ C ≥ (0 : ℝ), ∀ r ≤ M, ∀ u k m, m ≤ r + 2 →
              ∀ z : profileDomain a, ε u ^ (-loss) *
                (profileSlowWeight (tsupport ((P u).envelope k)) b s z *
                  (T r u k m - (S r).fast u k m).jetSeminorm n j z) ≤ C * ε u ^ A) ∧
            (∀ (w : List (ℝ × ℝ)) (n j b s : ℕ) (A loss : ℝ), ∃ C ≥ (0 : ℝ),
              ∀ r ≤ M, ∀ u k m, m ≤ r + 2 → ∀ z : profileDomain a, ε u ^ (-loss) *
                (profileSlowWeight (tsupport ((P u).envelope k)) b s z *
                  (inwardTaperCommutator (D u) w ((S r).fast u k m)).jetSeminorm n j z) ≤
                    C * ε u ^ A) := by
  intro hN₀ A
  obtain ⟨aStar, c, hStar, hStar₁, hℓ, hc₀, hc₁, hrec, hphys⟩ :=
    exists_weighted_inward_packet_history_physical hN hΛ M
  refine ⟨aStar, c, hStar, hStar₁, hℓ, hc₀, hc₁, hrec, ?_⟩
  intro ι ε J D D₁ hε hε₁ hD hD₁ d hd hdD hDD₁ hD₁J
  obtain ⟨P, a₀, ha₀, hslab⟩ := hphys ι J D D₁ d hd hdD hDD₁ hD₁J
  refine ⟨P, a₀, ha₀, fun a ha ↦ ?_⟩
  obtain ⟨p, H₀, S, hist, hzero, hheat, hagree, hdefect, hcancel, hweighted⟩ := hslab a ha
  refine ⟨p, H₀, S, hist, hzero, hheat, hagree, hdefect, hcancel, hweighted, ?_, ?_⟩
  · intro n j b s
    obtain ⟨B, hB, hb⟩ := hweighted n j b s
    obtain ⟨L, hL, hl⟩ := exists_weighted_jetSeminorm_inwardTaperFast_le n
    refine ⟨L * B, mul_nonneg hL hB, fun r hr u k m hm z ↦ ?_⟩
    rw [mul_assoc]
    exact hl (hd.trans (hdD u)) ((S r).fast u k m) _ j b s z
      (fun i hi ↦ hb r hr u k m hm i hi j le_rfl z)
  let I := Σ u : ι, Fin (P u).count × { rm : ℕ × ℕ // rm.1 ≤ M ∧ rm.2 ≤ rm.1 + 2 }
  let order (x : I) := x.2.2.val.2
  let K (x : I) := tsupport ((P x.1).envelope x.2.1)
  let F (x : I) := (S x.2.2.val.1).fast x.1 x.2.1 (order x)
  have horder (x : I) : order x ≤ M + 2 :=
    x.2.2.property.2.trans (Nat.add_le_add_right x.2.2.property.1 2)
  have hK (x : I) : (K x).Nonempty := by
    obtain ⟨q, hq⟩ := (P x.1).packets_nonempty (zero_lt_one.trans_le hd) (hdD x.1) x.2.1
    have hJ : 0 ≤ J x.1 := zero_le_one.trans (P x.1).radius_ge_one
    have hcore : dist q q ≤ (d / J x.1) / 20 := by
      rw [dist_self]
      exact div_nonneg (div_nonneg (zero_le_one.trans hd) hJ) (by norm_num)
    have he := ((P x.1).envelope_on_core x.2.1 q hq q hcore).2
    exact ⟨_, subset_closure (Function.mem_support.mpr (he.trans_ne one_ne_zero))⟩
  have hF (n j b s : ℕ) : ∃ C ≥ (0 : ℝ), ∀ x : I, ∀ i ≤ n, ∀ z : profileDomain a,
      profileSlowWeight (K x) b s z * (F x).jetSeminorm i j z ≤ C * D₁ x.1 ^ (8 * order x) := by
    obtain ⟨C, hC, hb⟩ := hweighted n j b s
    exact ⟨C, hC, fun x i hi z ↦ hb _ x.2.2.property.1 _ _ _ x.2.2.property.2 i hi j le_rfl z⟩
  have hrapid := exists_weighted_rapid_inwardTaperFast_sub F
    (fun x ↦ hε x.1) (fun x ↦ hε₁ x.1) horder (fun x ↦ hD x.1) (fun x ↦ hD₁ x.1)
    hK (fun x ↦ (P x.1).envelope_disk x.2.1) hF
  have hcomm := exists_weighted_rapid_inwardTaperCommutator F
    (fun x ↦ hε x.1) (fun x ↦ hε₁ x.1) horder (fun x ↦ hD x.1) (fun x ↦ hD₁ x.1)
    hK (fun x ↦ (P x.1).envelope_disk x.2.1) hF
  constructor
  · intro n j b s A loss
    obtain ⟨C, hC, hb⟩ := hrapid n j b s A loss
    exact ⟨C, hC, fun r hr u k m hm z ↦ hb (⟨u, k, ⟨(r, m), hr, hm⟩⟩ : I) z⟩
  · intro w n j b s A loss
    obtain ⟨C, hC, hb⟩ := hcomm w n j b s A loss
    exact ⟨C, hC, fun r hr u k m hm z ↦ hb (⟨u, k, ⟨(r, m), hr, hm⟩⟩ : I) z⟩

end NLW
