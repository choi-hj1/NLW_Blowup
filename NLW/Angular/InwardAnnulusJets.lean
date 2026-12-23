module

public import NLW.Angular.InwardVaryExterior
public import NLW.Angular.InwardSpherePatch

import all NLW.Angular.InwardSpherePatch
import all NLW.Angular.InwardTaper
import NLW.Angular.FrameSupport
import NLW.Angular.TaperJets

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Annular jets for inward histories with moving starts

The distance to the envelope pays for arbitrary powers of the small parameter on
the spatial taper annulus, uniformly on the full radial half-space.
-/

public section

open Set Metric
open scoped ContDiff

namespace NLW

open SlowProfile

private theorem inward_annulus_scale_le {ε A c : ℝ} {M t : ℕ}
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (hc : 0 < c)
    (ht : A + (M : ℝ) / 16 ≤ (t : ℝ) / 256) :
    (ε ^ (-(1 / 128 : ℝ))) ^ (8 * M) /
        (c * ε ^ (-(1 / 256 : ℝ))) ^ t ≤ c⁻¹ ^ t * ε ^ A := by
  have hm : (ε ^ (-(1 / 128 : ℝ))) ^ (8 * M) = ε ^ (-(M : ℝ) / 16) := by
    rw [← Real.rpow_mul_natCast hε.le, Nat.cast_mul, Nat.cast_ofNat]
    congr 1
    ring
  have hp : (ε ^ (-(1 / 256 : ℝ))) ^ t = ε ^ (-(t : ℝ) / 256) := by
    rw [← Real.rpow_mul_natCast hε.le]
    congr 1
    ring
  rw [mul_pow, hm, hp]
  calc
    _ = c⁻¹ ^ t * (ε ^ (-(M : ℝ) / 16) / ε ^ (-(t : ℝ) / 256)) := by
      rw [div_mul_eq_div_div, div_eq_mul_inv (ε ^ (-(M : ℝ) / 16)) (c ^ t),
        ← inv_pow, mul_comm (ε ^ (-(M : ℝ) / 16)), mul_div_assoc]
    _ = c⁻¹ ^ t * ε ^ (-(M : ℝ) / 16 - -(t : ℝ) / 256) := by rw [Real.rpow_sub hε]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by linarith only [ht])) (by positivity)

/-- An envelope distance bounded below by a fixed multiple of the taper radius
turns the weighted coefficient bounds into arbitrary powers of epsilon. The
remaining time and envelope weights may be prescribed independently. -/
theorem exists_weighted_inward_annulus_jets_le_rpow
    {ι : Type*} {a ε D D₁ : ι → ℝ} {M : ℕ}
    {S : ι → Set (ℝ × ℝ)} {m : ι → ℕ} (F : ∀ u, SlowProfile (a u))
    (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1)
    (hD : ∀ u, D u = ε u ^ (-(1 / 256 : ℝ)))
    (hD₁ : ∀ u, D₁ u ≤ ε u ^ (-(1 / 128 : ℝ)))
    (hone : ∀ u, 1 ≤ D₁ u) (hm : ∀ u, m u ≤ M)
    (hF : ∀ n j b s : ℕ, ∃ B ≥ (0 : ℝ), ∀ u, ∀ i ≤ n, ∀ z : profileDomain (a u),
      profileSlowWeight (S u) b s z * (F u).jetSeminorm i j z ≤ B * D₁ u ^ (8 * m u))
    {c : ℝ} (hc : 0 < c) (n j b s : ℕ) (A : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ u, ∀ i ≤ n, ∀ z : profileDomain (a u),
      c * D u ≤ infDist z.val.2 (S u) →
      profileSlowWeight (S u) b s z * (F u).jetSeminorm i j z ≤ C * ε u ^ A := by
  obtain ⟨t, ht⟩ := exists_nat_ge (256 * (A + (M : ℝ) / 16))
  obtain ⟨B, hB, hb⟩ := hF n j b (s + t)
  refine ⟨B * c⁻¹ ^ t, by positivity, fun u i hi z hz ↦ ?_⟩
  let d := (c * D u) ^ t
  let W := profileSlowWeight (S u) b s z
  have hDpos : 0 < D u := hD u ▸ Real.rpow_pos_of_pos (hε u) _
  have hd : 0 < d := pow_pos (mul_pos hc hDpos) _
  have hW : 0 ≤ W := zero_le_one.trans (one_le_profile_slow_weight _ _ _ _)
  have hweight : W * d ≤ profileSlowWeight (S u) b (s + t) z := by
    have hp : d ≤ (1 + infDist z.val.2 (S u)) ^ t :=
      pow_le_pow_left₀ (mul_nonneg hc.le hDpos.le)
        (hz.trans (le_add_of_nonneg_left zero_le_one)) _
    simpa only [W, profileSlowWeight, pow_add, mul_assoc] using
      mul_le_mul_of_nonneg_left hp hW
  have hg : D₁ u ^ (8 * m u) ≤ (ε u ^ (-(1 / 128 : ℝ))) ^ (8 * M) :=
    (pow_le_pow_right₀ (hone u) (Nat.mul_le_mul_left 8 (hm u))).trans
      (pow_le_pow_left₀ (zero_le_one.trans (hone u)) (hD₁ u) _)
  have hloc : (W * (F u).jetSeminorm i j z) * d ≤ B * D₁ u ^ (8 * m u) := by
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right hweight ((F u).jetSeminorm_nonneg i j z)).trans (hb u i hi z)
  calc
    _ ≤ (B * D₁ u ^ (8 * m u)) / d := (le_div_iff₀ hd).mpr hloc
    _ ≤ B * ((ε u ^ (-(1 / 128 : ℝ))) ^ (8 * M) / d) := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hg hd.le) hB
    _ ≤ _ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hB
      dsimp [d]
      rw [hD u]
      exact inward_annulus_scale_le (hε u) (hε₁ u) hc (by linarith only [ht])

/-- On the full radial half-space the planar taper error and its commutator
are rapidly small, including at the varying initial endpoints. In particular
this bound holds on the entire interval from the individual start to `2K`. -/
theorem exists_weighted_inward_annulus_taper_jets_le_rpow
    {ι : Type*} {a ε D D₁ : ι → ℝ} {M : ℕ}
    {S : ι → Set (ℝ × ℝ)} {m : ι → ℕ} (F : ∀ u, SlowProfile (a u))
    (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1)
    (hD : ∀ u, D u = ε u ^ (-(1 / 256 : ℝ)))
    (hD₁ : ∀ u, D₁ u ≤ ε u ^ (-(1 / 128 : ℝ)))
    (hone : ∀ u, 1 ≤ D₁ u) (hm : ∀ u, m u ≤ M)
    (hS : ∀ u, (S u).Nonempty) (hcore : ∀ u, S u ⊆ frameChartDisk (2 * D u))
    (hF : ∀ n j b s : ℕ, ∃ B ≥ (0 : ℝ), ∀ u, ∀ i ≤ n, ∀ z : profileDomain (a u),
      profileSlowWeight (S u) b s z * (F u).jetSeminorm i j z ≤ B * D₁ u ^ (8 * m u))
    (w : List (ℝ × ℝ)) (n j b s : ℕ) (A loss : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ u, ∀ z : profileDomain (a u),
      let W := profileSlowWeight (S u) b s z
      ε u ^ (-loss) * (W * (inwardTaperFast (D u) (F u) - F u).jetSeminorm n j z) ≤ C * ε u ^ A ∧
      ε u ^ (-loss) * (W * (inwardTaperCommutator (D u) w (F u)).jetSeminorm n j z) ≤
        C * ε u ^ A := by
  obtain ⟨B, hB, hb⟩ := exists_weighted_inward_annulus_jets_le_rpow F hε hε₁ hD hD₁
    hone hm hF (by norm_num : (0 : ℝ) < 1 / 2) (n + w.length) j b s (A + loss)
  obtain ⟨L, hL, hdiff⟩ := exists_jetSeminorm_inwardTaperFast_sub_le n
  obtain ⟨T, hT, hcomm⟩ := exists_jetSeminorm_inwardTaperCommutator_le w n
  refine ⟨(L + T) * B, by positivity, fun u z ↦ ?_⟩
  have hDu : 1 ≤ D u := by
    rw [hD u, ← Real.rpow_zero (ε u)]
    exact Real.rpow_le_rpow_of_exponent_ge (hε u) (hε₁ u) (by norm_num)
  let W := profileSlowWeight (S u) b s z
  have hW : 0 < W := zero_lt_one.trans_le (one_le_profile_slow_weight _ _ _ _)
  change ε u ^ (-loss) * (W * _) ≤ _ ∧ ε u ^ (-loss) * (W * _) ≤ _
  by_cases hz : frameChartPlanarNorm z.val.2 < 3 * D u
  · have hd := zero_lt_one.trans_le hDu
    rw [jetSeminorm_inwardTaperFast_sub_eq_zero hd _ _ _ _ hz,
      jetSeminorm_inwardTaperCommutator_eq_zero hd _ _ _ _ _ (Or.inl hz)]
    simp only [mul_zero]
    have hp := Real.rpow_nonneg (hε u).le A
    exact ⟨by positivity, by positivity⟩
  have hdist : 1 / 2 * D u ≤ infDist z.val.2 (S u) := by
    rw [one_div, inv_mul_eq_div]
    exact inward_taper_le_infDist (hS u) (hcore u) (le_of_not_gt hz)
  let H := B * ε u ^ (A + loss) / W
  have hlocal (i : ℕ) (hi : i ≤ n + w.length) : (F u).jetSeminorm i j z ≤ H :=
    (le_div_iff₀ hW).mpr (by rw [mul_comm]; exact hb u i hi z hdist)
  have htransfer {Y Q : ℝ} (hY : Y ≤ Q * H) (hQ : Q ≤ L + T) :
      ε u ^ (-loss) * (W * Y) ≤ ((L + T) * B) * ε u ^ A := by
    calc
      _ ≤ ε u ^ (-loss) * (W * (Q * H)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hY hW.le)
          (Real.rpow_nonneg (hε u).le _)
      _ = (Q * B) * (ε u ^ (-loss) * ε u ^ (A + loss)) := by
        dsimp only [H]
        rw [mul_left_comm W Q, mul_div_cancel₀ _ hW.ne']
        ring
      _ = (Q * B) * ε u ^ A := by
        rw [← Real.rpow_add (hε u), show -loss + (A + loss) = A by ring]
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hQ hB)
        (Real.rpow_nonneg (hε u).le _)
  exact ⟨htransfer (hdiff hDu _ j z (fun i hi ↦
    hlocal i (hi.trans (Nat.le_add_right _ _)))) (le_add_of_nonneg_right hT),
    htransfer (hcomm hDu _ j z hlocal) (le_add_of_nonneg_left hL)⟩

private theorem inward_annulus_phase_cost_le {ε μ : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) :
    inwardSpherePhaseCost 1 (μ / ε) ε ≤ (1 + |μ|) * ε⁻¹ := by
  have hi := (one_le_inv₀ hε).mpr hε₁
  have hn := inv_nonneg.mpr hε.le
  simp only [inwardSpherePhaseCost, abs_one, mul_one, abs_div, abs_of_pos hε, abs_of_nonneg hn]
  rw [add_mul, one_mul, div_eq_mul_inv]
  have hb := le_add_of_nonneg_right (a := ε⁻¹) (mul_nonneg (abs_nonneg μ) hn)
  exact max_le (max_le (hi.trans hb) hb) (max_le (hi.trans hb) (add_le_add_left hi _))

private theorem inward_annulus_rapid_of_weighted_jets {a : ℝ} (F : SlowProfile a)
    (S : Set (ℝ × ℝ))
    (hF : ∀ i j b s : ℕ, ∃ B : ℝ, ∀ z : profileDomain a,
      profileSlowWeight S b s z * F.jetSeminorm i j z ≤ B) :
    RapidProfile a S F.representative := by
  refine ⟨F.locallyRapid_representative.contDiffOn, fun i j b' s' ↦ ?_⟩
  obtain ⟨B, hB⟩ := hF i j b' s'
  refine ⟨B, fun z hz q ↦ ?_⟩
  let y : profileDomain a := ⟨z, hz⟩
  have hterm := F.summable_jetSeminorm i j y |>.le_tsum q
    (fun l _ ↦ mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_lattice_weight l)) _)
      (norm_nonneg _))
  calc
    _ = profileSlowWeight S b' s' y *
        (latticeWeight q ^ j *
          ‖iteratedFDerivWithin ℝ i (fun z ↦ F.representative z q)
            (profileDomain a) y‖) := by ring
    _ ≤ profileSlowWeight S b' s' y * F.jetSeminorm i j y :=
      mul_le_mul_of_nonneg_left hterm (zero_le_one.trans (one_le_profile_slow_weight _ _ _ _))
    _ ≤ B := hB y

/-- Lattice reconstruction preserves uniform rapid bounds on the varying
half-spaces in spatial coordinates of physical length. The reconstruction
includes the axial phase and the spatial translation of the torus angles.
The jet hypotheses apply on the projected estimating set. -/
theorem exists_norm_iteratedFDerivWithin_inward_annulus_reconstruct_le_on
    {ι : Type*} {a ε : ι → ℝ} (F : ∀ u, SlowProfile (a u))
    (x : ι → UnitSphere) (S : ι → Set (ℝ × ℝ))
    (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1)
    (E : ι → ProfilePoint → Prop)
    (hrapid : ∀ u, RapidProfile (a u) (S u) (F u).representative)
    (hF : ∀ n j b s : ℕ, ∀ A : ℝ, ∃ B ≥ (0 : ℝ), ∀ u, ∀ z : profileDomain (a u),
      E u z → profileSlowWeight (S u) b s z * (F u).jetSeminorm n j z ≤ B * ε u ^ A)
    (d n b s : ℕ) (μ A : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ u, ∀ z ∈ inwardSphereDomain (a u),
      E u (z.1, frameProjection (x u) z.2.1) →
      profileSlowWeight (S u) b s (z.1, frameProjection (x u) z.2.1) *
        ‖iteratedFDerivWithin ℝ n (inwardSphereFastCoefficient (F u) d (x u) 1 (μ / ε u) (ε u))
          (inwardSphereDomain (a u)) z‖ ≤ C * ε u ^ A := by
  classical
  choose B hB hb using fun i : ℕ ↦ hF i (n - i) b s (A + n)
  let k (i : ℕ) : ℝ := (n.choose i : ℝ) * 3 ^ (n - i)
  have hk (i : ℕ) : 0 ≤ k i := by dsimp [k]; positivity
  let T := ∑ i ∈ Finset.range (n + 1), k i * B i
  have hT : 0 ≤ T := Finset.sum_nonneg fun i _ ↦ mul_nonneg (hk i) (hB i)
  refine ⟨(1 + |μ|) ^ n * T, by positivity, fun u z hz hout ↦ ?_⟩
  let y : profileDomain (a u) :=
    ⟨(z.1, frameProjection (x u) z.2.1),
      (show z ∈ Ici (a u) ×ˢ (univ : Set (Space × (ℝ × ℝ))) from hz).1, mem_univ _⟩
  let W := profileSlowWeight (S u) b s y
  have hW := zero_le_one.trans (one_le_profile_slow_weight (S u) b s y)
  let L := inwardSpherePhaseLinear (x u) 1 (μ / ε u) (ε u)
  have hL : ‖L‖ ≤ (1 + |μ|) * (ε u)⁻¹ :=
    (norm_inwardSpherePhaseLinear_le _ _ _ _).trans (inward_annulus_phase_cost_le (hε u) (hε₁ u))
  have hsum : W * (∑ i ∈ Finset.range (n + 1), k i * (F u).jetSeminorm i (n - i) y) ≤
      T * ε u ^ (A + n) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ ↦ by
      change W * (k i * (F u).jetSeminorm i (n - i) y) ≤ k i * B i * ε u ^ (A + n)
      rw [mul_left_comm W (k i), mul_assoc (k i)]
      exact mul_le_mul_of_nonneg_left (hb i u y hout) (hk i)
  have h := (contDiffOn_and_norm_iteratedFDerivWithin_inwardSphereFastCoefficient
    (F u) (hrapid u) d (x u) 1 (μ / ε u) (ε u)).2 n z hz
  simp only [one_smul] at h
  change _ ≤ ‖L‖ ^ n * ∑ i ∈ Finset.range (n + 1), k i * (F u).jetSeminorm i (n - i) y at h
  change W * _ ≤ _
  refine (mul_le_mul_of_nonneg_left h hW).trans ?_
  rw [mul_left_comm W]
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hL n) hsum
    (mul_nonneg hW (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (hk i) ((F u).jetSeminorm_nonneg i (n - i) y)))
      (pow_nonneg (mul_nonneg (by positivity) (inv_nonneg.mpr (hε u).le)) _)).trans_eq ?_
  rw [mul_pow, inv_pow, ← Real.rpow_natCast (ε u) n, ← Real.rpow_neg (hε u).le]
  calc
    _ = ((1 + |μ|) ^ n * T) * (ε u ^ (-(n : ℝ)) * ε u ^ (A + n)) := by ring
    _ = _ := by rw [← Real.rpow_add (hε u), show -(n : ℝ) + (A + n) = A by ring]

/-- If weighted jets are rapidly small throughout the profile half-space,
their lattice reconstruction is rapidly small throughout the evaluated
half-space, in coordinates of physical length. -/
theorem exists_norm_iteratedFDerivWithin_inward_annulus_reconstruct_le
    {ι : Type*} {a ε : ι → ℝ} (F : ∀ u, SlowProfile (a u))
    (x : ι → UnitSphere) (S : ι → Set (ℝ × ℝ))
    (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1)
    (hF : ∀ n j b s : ℕ, ∀ A : ℝ, ∃ B ≥ (0 : ℝ), ∀ u, ∀ z : profileDomain (a u),
      profileSlowWeight (S u) b s z * (F u).jetSeminorm n j z ≤ B * ε u ^ A)
    (d n b s : ℕ) (μ A : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ u, ∀ z ∈ inwardSphereDomain (a u),
      profileSlowWeight (S u) b s (z.1, frameProjection (x u) z.2.1) *
        ‖iteratedFDerivWithin ℝ n (inwardSphereFastCoefficient (F u) d (x u) 1 (μ / ε u) (ε u))
          (inwardSphereDomain (a u)) z‖ ≤ C * ε u ^ A := by
  have hrapid (u : ι) : RapidProfile (a u) (S u) (F u).representative :=
    inward_annulus_rapid_of_weighted_jets (F u) (S u) (fun i j b s ↦ by
      obtain ⟨B, _, hB⟩ := hF i j b s 0
      exact ⟨B, fun z ↦ by simpa only [Real.rpow_zero, mul_one] using hB u z⟩)
  obtain ⟨C, hC, hc⟩ := exists_norm_iteratedFDerivWithin_inward_annulus_reconstruct_le_on
    F x S hε hε₁ (fun _ _ ↦ True) hrapid (fun n j b s A ↦ by
      obtain ⟨B, hB, hb⟩ := hF n j b s A
      exact ⟨B, hB, fun u z _ ↦ hb u z⟩) d n b s μ A
  exact ⟨C, hC, fun u z hz ↦ hc u z hz trivial⟩

/-- The actual planar taper difference and spatial commutator remain rapidly
small after lattice evaluation, at all mixed orders through the individual
initial endpoints and on the rest of the inward slab. -/
theorem exists_norm_iteratedFDerivWithin_inward_annulus_taper_le_rpow
    {ι : Type*} {a ε D D₁ : ι → ℝ} {M : ℕ}
    {S : ι → Set (ℝ × ℝ)} {m : ι → ℕ} (F : ∀ u, SlowProfile (a u))
    (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1)
    (hD : ∀ u, D u = ε u ^ (-(1 / 256 : ℝ)))
    (hD₁ : ∀ u, D₁ u ≤ ε u ^ (-(1 / 128 : ℝ)))
    (hone : ∀ u, 1 ≤ D₁ u) (hm : ∀ u, m u ≤ M)
    (hS : ∀ u, (S u).Nonempty) (hcore : ∀ u, S u ⊆ frameChartDisk (2 * D u))
    (hF : ∀ n j b s : ℕ, ∃ B ≥ (0 : ℝ), ∀ u, ∀ i ≤ n, ∀ z : profileDomain (a u),
      profileSlowWeight (S u) b s z * (F u).jetSeminorm i j z ≤ B * D₁ u ^ (8 * m u))
    (x : ι → UnitSphere) (w : List (ℝ × ℝ)) (d n b s : ℕ) (μ A : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ u, ∀ z ∈ inwardSphereDomain (a u),
      let W := profileSlowWeight (S u) b s (z.1, frameProjection (x u) z.2.1)
      let eval := fun f ↦ inwardSphereFastCoefficient f d (x u) 1 (μ / ε u) (ε u)
      W * ‖iteratedFDerivWithin ℝ n (eval (inwardTaperFast (D u) (F u) - F u))
        (inwardSphereDomain (a u)) z‖ ≤ C * ε u ^ A ∧
      W * ‖iteratedFDerivWithin ℝ n (eval (inwardTaperCommutator (D u) w (F u)))
        (inwardSphereDomain (a u)) z‖ ≤ C * ε u ^ A := by
  have h := exists_weighted_inward_annulus_taper_jets_le_rpow F hε hε₁ hD hD₁ hone hm hS hcore hF w
  obtain ⟨C, hC, hc⟩ := exists_norm_iteratedFDerivWithin_inward_annulus_reconstruct_le
    (fun u ↦ inwardTaperFast (D u) (F u) - F u) x S hε hε₁ (fun n j b s A ↦ by
      obtain ⟨B, hB, hb⟩ := h n j b s A 0
      exact ⟨B, hB, fun u z ↦ by simpa only [neg_zero, Real.rpow_zero, one_mul]
        using (hb u z).1⟩) d n b s μ A
  obtain ⟨B, hB, hb⟩ := exists_norm_iteratedFDerivWithin_inward_annulus_reconstruct_le
    (fun u ↦ inwardTaperCommutator (D u) w (F u)) x S hε hε₁ (fun n j b s A ↦ by
      obtain ⟨B, hB, hb⟩ := h n j b s A 0
      exact ⟨B, hB, fun u z ↦ by simpa only [neg_zero, Real.rpow_zero, one_mul]
        using (hb u z).2⟩) d n b s μ A
  exact ⟨C + B, add_nonneg hC hB, fun u z hz ↦
    ⟨(hc u z hz).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB)
      (Real.rpow_nonneg (hε u).le _)),
      (hb u z hz).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC)
        (Real.rpow_nonneg (hε u).le _))⟩⟩

section Nonlinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem inward_annulus_mul_le {s : Set E} (hs : UniqueDiffOn ℝ s)
    {x : E} (hx : x ∈ s) {f g : E → ℝ} (hf : ContDiffOn ℝ ∞ f s)
    (hg : ContDiffOn ℝ ∞ g s) {n : ℕ} {B C T : ℝ}
    (hB : 0 ≤ B) (hT : 0 ≤ T)
    (hfj : ∀ k ≤ n, ‖iteratedFDerivWithin ℝ k f s x‖ ≤ B * T ^ k)
    (hgj : ∀ k ≤ n, ‖iteratedFDerivWithin ℝ k g s x‖ ≤ C * T ^ k) :
    ‖iteratedFDerivWithin ℝ n (fun z ↦ f z * g z) s x‖ ≤ (2 ^ n * B * C) * T ^ n := by
  refine (norm_iteratedFDerivWithin_mul_le hf hg hs hx (by simp)).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (B * C * T ^ n) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hin := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      refine (mul_le_mul (hfj i hin) (hgj (n - i) (Nat.sub_le _ _)) (norm_nonneg _)
        (mul_nonneg hB (pow_nonneg hT _))).trans_eq ?_
      calc
        _ = B * C * (T ^ i * T ^ (n - i)) := by ring
        _ = _ := by rw [← pow_add, Nat.add_sub_of_le hin]
    _ = _ := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
      ring

private theorem exists_inward_annulus_real_inverse_bound (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ i ≤ n, ∀ y ∈ Icc (1 / 2 : ℝ) 2,
      ‖iteratedFDeriv ℝ i (Inv.inv : ℝ → ℝ) y‖ ≤ C := by
  let U : Set ℝ := Ioi 0
  have hu : UniqueDiffOn ℝ U := isOpen_Ioi.uniqueDiffOn
  have hInv : ContDiffOn ℝ ∞ (Inv.inv : ℝ → ℝ) U :=
    (contDiffOn_inv ℝ).mono (fun _ hy ↦ ne_of_gt (show 0 < _ from hy))
  have hsub : Icc (1 / 2 : ℝ) 2 ⊆ U := fun _ hy ↦ (by norm_num : (0 : ℝ) < 1 / 2).trans_le hy.1
  have hb (i : ℕ) : ∃ B : ℝ, ∀ y ∈ Icc (1 / 2 : ℝ) 2,
      ‖iteratedFDeriv ℝ i (Inv.inv : ℝ → ℝ) y‖ ≤ B := by
    have hcont := (hInv.continuousOn_iteratedFDerivWithin (by simp : (i : ℕ∞ω) ≤ ∞) hu).norm
    obtain ⟨B, hB⟩ := isCompact_Icc.bddAbove_image (hcont.mono hsub)
    refine ⟨B, fun y hy ↦ ?_⟩
    rw [← iteratedFDerivWithin_of_isOpen _ isOpen_Ioi (hsub hy)]
    exact hB (mem_image_of_mem _ hy)
  choose B hB using hb
  refine ⟨∑ i ∈ Finset.range (n + 1), max 0 (B i),
    Finset.sum_nonneg fun _ _ ↦ le_max_left _ _, fun i hi y hy ↦ ?_⟩
  exact (hB i y hy).trans ((le_max_right _ _).trans
    (Finset.single_le_sum (fun k _ ↦ le_max_left 0 (B k))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))))

/-- The rational radial drift at normalized velocities in `[1/2, 2]`
preserves the small jet size of the velocity and radial-derivative
differences. The common radial coordinate can have its own polynomial
cost. Applied to `U = κR` and `V = κS`, the expression is the difference
of the two drifts in the graph model. -/
theorem exists_norm_iteratedFDerivWithin_inward_annulus_drift_sub_le (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {s : Set E}, UniqueDiffOn ℝ s → ∀ {x : E}, x ∈ s →
      ∀ {κ U V P Q : E → ℝ}, ContDiffOn ℝ ∞ κ s → ContDiffOn ℝ ∞ U s →
        ContDiffOn ℝ ∞ V s → ContDiffOn ℝ ∞ P s → ContDiffOn ℝ ∞ Q s →
        MapsTo U s (Ioi 0) → MapsTo V s (Ioi 0) →
        U x ∈ Icc (1 / 2 : ℝ) 2 → V x ∈ Icc (1 / 2 : ℝ) 2 →
        ∀ {B H T : ℝ}, 0 ≤ B → 1 ≤ H → 0 ≤ T →
        (∀ i ≤ n, ‖iteratedFDerivWithin ℝ i κ s x‖ ≤ H * T ^ i) →
        (∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDerivWithin ℝ i U s x‖ ≤ T ^ i) →
        (∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDerivWithin ℝ i V s x‖ ≤ T ^ i) →
        (∀ i ≤ n, ‖iteratedFDerivWithin ℝ i Q s x‖ ≤ H * T ^ i) →
        (∀ i ≤ n, ‖iteratedFDerivWithin ℝ i (fun z ↦ U z - V z) s x‖ ≤ B * T ^ i) →
        (∀ i ≤ n, ‖iteratedFDerivWithin ℝ i (fun z ↦ P z - Q z) s x‖ ≤ B * T ^ i) →
        ‖iteratedFDerivWithin ℝ n (fun z ↦
          (κ z - κ z / U z) * P z - (κ z - κ z / V z) * Q z) s x‖ ≤ C * H ^ 2 * B * T ^ n := by
  obtain ⟨A, hA, ha⟩ := exists_inward_annulus_real_inverse_bound n
  let L : ℝ := (n.factorial : ℝ) * A
  let D : ℝ := 2 ^ n
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨D * (D * (1 + L) + D ^ 3 * L ^ 2), by positivity, ?_⟩
  intro s hs x hx κ U V P Q hκ hU hV hP hQ hUp hVp hUx hVx B H T hB hH hT
    hκj hUj hVj hQj hUV hPQ
  have hH₀ := zero_le_one.trans hH
  have hInv : ContDiffOn ℝ ∞ (Inv.inv : ℝ → ℝ) (Ioi 0) :=
    (contDiffOn_inv ℝ).mono (fun _ hy ↦ ne_of_gt (show 0 < _ from hy))
  have hinv {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f s) (hp : MapsTo f s (Ioi 0))
      (hfx : f x ∈ Icc (1 / 2 : ℝ) 2)
      (hj : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDerivWithin ℝ i f s x‖ ≤ T ^ i)
      (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i (fun z ↦ (f z)⁻¹) s x‖ ≤ L * T ^ i := by
    refine (norm_iteratedFDerivWithin_comp_le hInv hf (by simp) isOpen_Ioi.uniqueDiffOn hs hp hx (C := A)
      (fun j hj ↦ ?_) (fun j hj' hj'' ↦ hj j hj' (hj''.trans hi))).trans ?_
    · rw [iteratedFDerivWithin_of_isOpen _ isOpen_Ioi (hp hx)]
      exact ha j (hj.trans hi) _ hfx
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.factorial_le hi)) hA) (pow_nonneg hT _)
  let u := fun z ↦ (U z)⁻¹
  let v := fun z ↦ (V z)⁻¹
  let f := fun z ↦ P z - Q z
  let g := fun z ↦ U z - V z
  let a := fun z ↦ (1 - u z) * f z
  let b := fun z ↦ ((u z * v z) * g z) * Q z
  have hu : ContDiffOn ℝ ∞ u s := hInv.comp hU hUp
  have hv : ContDiffOn ℝ ∞ v s := hInv.comp hV hVp
  have hf : ContDiffOn ℝ ∞ f s := hP.sub hQ
  have hg : ContDiffOn ℝ ∞ g s := hU.sub hV
  have hc : ContDiffOn ℝ ∞ (fun z ↦ 1 - u z) s := contDiffOn_const.sub hu
  have ha' : ContDiffOn ℝ ∞ a s := hc.mul hf
  have hb' : ContDiffOn ℝ ∞ b s := ((hu.mul hv).mul hg).mul hQ
  have huj := hinv hU hUp hUx hUj
  have hvj := hinv hV hVp hVx hVj
  have hfactor (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i (fun z ↦ 1 - u z) s x‖ ≤ (1 + L) * T ^ i := by
    rw [fun_iteratedFDerivWithin_sub_apply (contDiffWithinAt_const (c := (1 : ℝ)))
      ((hu x hx).of_le (by simp)) hs hx]
    refine (norm_sub_le _ _).trans ?_
    rw [add_mul, one_mul]
    apply add_le_add _ (huj i hi)
    cases i with
    | zero => simp
    | succ i =>
      simp only [iteratedFDerivWithin_succ_const, Pi.zero_apply, norm_zero]
      exact pow_nonneg hT _
  have hmul {f g : E → ℝ} (hf : ContDiffOn ℝ ∞ f s) (hg : ContDiffOn ℝ ∞ g s)
      {F G : ℝ} (hF : 0 ≤ F) (hG : 0 ≤ G)
      (hfj : ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i f s x‖ ≤ F * T ^ i)
      (hgj : ∀ i ≤ n, ‖iteratedFDerivWithin ℝ i g s x‖ ≤ G * T ^ i)
      (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i (fun z ↦ f z * g z) s x‖ ≤ D * F * G * T ^ i :=
    (inward_annulus_mul_le hs hx hf hg hF hT
      (fun j hj ↦ hfj j (hj.trans hi)) (fun j hj ↦ hgj j (hj.trans hi))).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) hi) hF) hG) (pow_nonneg hT _))
  have haj := hmul hc hf (by positivity : 0 ≤ 1 + L) hB hfactor hPQ
  have hb₁ := hmul hu hv hL hL huj hvj
  have hb₂ := hmul (hu.mul hv) hg (by positivity : 0 ≤ D * L * L) hB hb₁ hUV
  have hbj := hmul ((hu.mul hv).mul hg) hQ (by positivity : 0 ≤ D * (D * L * L) * B)
    hH₀ hb₂ hQj
  have hab (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i (fun z ↦ a z + b z) s x‖ ≤
        ((D * (1 + L) + D ^ 3 * L ^ 2) * H * B) * T ^ i := by
    rw [fun_iteratedFDerivWithin_add_apply ((ha' x hx).of_le (by simp))
      ((hb' x hx).of_le (by simp)) hs hx]
    have hA' : D * (1 + L) * B * T ^ i ≤ D * (1 + L) * H * B * T ^ i := by
      apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right _ hB) (pow_nonneg hT _)
      exact le_mul_of_one_le_right (by positivity) hH
    exact (norm_add_le _ _).trans
      ((add_le_add ((haj i hi).trans hA') (hbj i hi)).trans_eq (by ring))
  have heq : EqOn (fun z ↦ (κ z - κ z / U z) * P z - (κ z - κ z / V z) * Q z)
      (fun z ↦ κ z * (a z + b z)) s := by
    intro z hz
    dsimp only [a, b, u, v, f, g]
    have hu₀ : U z ≠ 0 := ne_of_gt (hUp hz)
    have hv₀ : V z ≠ 0 := ne_of_gt (hVp hz)
    field_simp
    ring
  rw [iteratedFDerivWithin_congr heq hx n]
  exact (hmul hκ (ha'.add hb') hH₀ (by positivity) hκj hab n le_rfl).trans_eq (by ring)

end Nonlinear

/-- Multiplication by the physical chord cutoff preserves every annular
jet budget. Here the ambient position has been dilated by `J`, so the
cutoff radii are `3D` and `4D` and there is no positive power of `J` in
the derivative bounds. -/
theorem exists_norm_iteratedFDerivWithin_inward_chord_cutoff_mul_le (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {a D : ℝ}, 1 ≤ D →
      ∀ (h₁ : 0 < 3 * D / 1) (h₂ : 3 * D / 1 < 4 * D / 1) (p : Space)
        (f : InwardSpherePoint → ℝ), ContDiffOn ℝ ∞ f (inwardSphereDomain a) →
      ∀ z ∈ inwardSphereDomain a, ∀ {B : ℝ}, 0 ≤ B →
      (∀ i ≤ n, ‖iteratedFDerivWithin ℝ i f (inwardSphereDomain a) z‖ ≤ B) →
      ‖iteratedFDerivWithin ℝ n (fun w ↦ radialCutoff h₁ h₂ (w.2.1 - p) * f w)
        (inwardSphereDomain a) z‖ ≤ C * B := by
  obtain ⟨A, hA, ha⟩ := exists_bound_iteratedFDeriv_radialCutoff_three_four n
  refine ⟨2 ^ n * A, by positivity, ?_⟩
  intro a D hD h₁ h₂ p f hf z hz B hB hjet
  let L := (ContinuousLinearMap.fst ℝ Space (ℝ × ℝ)).comp
    (ContinuousLinearMap.snd ℝ ℝ (Space × (ℝ × ℝ)))
  have hL : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun w ↦ by
    change ‖w.2.1‖ ≤ 1 * ‖w‖
    rw [one_mul]
    exact (norm_fst_le w.2).trans (norm_snd_le w))
  let g := fun v : Space ↦ radialCutoff h₁ h₂ (v - p)
  let χ := g ∘ L
  have hg : ContDiff ℝ ∞ g := (contDiff_radialCutoff _ _).comp (contDiff_id.sub contDiff_const)
  have hχ : ContDiff ℝ ∞ χ := hg.comp L.contDiff
  have hχj (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i χ (inwardSphereDomain a) z‖ ≤ A := by
    rw [iteratedFDerivWithin_eq_iteratedFDeriv (uniqueDiffOn_inwardSphereDomain a)
      (hχ.contDiffAt.of_le (by simp)) hz]
    change ‖iteratedFDeriv ℝ i (g ∘ L) z‖ ≤ _
    rw [L.iteratedFDeriv_comp_right hg z (by simp)]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    refine (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) hL)).trans ?_
    have hDj : (1 / D : ℝ) ^ i ≤ 1 := pow_le_one₀ (by positivity)
      ((div_le_one (zero_lt_one.trans_le hD)).mpr hD)
    exact (ha zero_lt_one (zero_lt_one.trans_le hD) h₁ h₂ p i hi (L z)).trans
      (mul_le_of_le_one_right hA hDj)
  change ‖iteratedFDerivWithin ℝ n (fun w ↦ χ w * f w) (inwardSphereDomain a) z‖ ≤ _
  exact (inward_annulus_mul_le (uniqueDiffOn_inwardSphereDomain a) hz hχ.contDiffOn
    hf hA zero_le_one
    (fun i hi ↦ by simpa only [one_pow, mul_one] using hχj i hi)
    (fun i hi ↦ by simpa only [one_pow, mul_one] using hjet i hi)).trans_eq (by simp)

/-- Projecting the closed spherical chord annulus into its chart preserves
a definite gap from every envelope contained in the planar disk of radius
`2D`. The distance on the right is measured in the product norm. -/
theorem inward_chord_annulus_le_infDist {D J : ℝ} (hD : 0 < D) (hJ : 12 * D ≤ J)
    {p y : UnitSphere} {S : Set (ℝ × ℝ)} (hS : S.Nonempty) (hcore : S ⊆ frameChartDisk (2 * D))
    (hlo : 3 * D ≤ dist (J • (y : Space)) (J • (p : Space)))
    (hhi : dist (J • (y : Space)) (J • (p : Space)) ≤ 4 * D) :
    (1 / 20 : ℝ) * D ≤ infDist (frameProjection p (J • (y : Space))) S := by
  have hJpos : 0 < J := (by positivity : 0 < 12 * D).trans_le hJ
  have hh : ((sphereDilation hJpos y : PhysicalSphere J) : Space) ∈ frameChartHemisphere p J :=
    mem_frameChartHemisphere_of_dist_lt hJpos p _ (hhi.trans_lt (by linarith))
  let w := frameProjection p (J • (y : Space))
  have hchart : frameChart p J w = J • (y : Space) := frameChart_frameProjection hh
  have hwJ : frameChartPlanarNorm w ≤ J := (frameProjection_mem_disk hh).le
  have hchord : 3 * D ≤ Real.sqrt 2 * frameChartPlanarNorm w := by
    rw [dist_eq_norm, ← hchart] at hlo
    exact hlo.trans (norm_frameChart_sub_center_le p hwJ)
  have hsqrt : Real.sqrt 2 ≤ 10 / 7 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hwn : 21 / 10 * D ≤ frameChartPlanarNorm w := by
    have h := hchord.trans (mul_le_mul_of_nonneg_right hsqrt (norm_nonneg _))
    linarith only [h]
  apply (le_infDist hS).mpr
  intro v hv
  have hvn : frameChartPlanarNorm v < 2 * D := hcore hv
  rw [dist_eq_norm]
  linarith only [hwn, hvn, frameChartPlanarNorm_sub_le w v,
    frameChartPlanarNorm_le_two_mul_norm (w - v)]

/-- A reconstructed fast coefficient has arbitrarily small mixed annular jets
at the physical chord radii `3D` to `4D`, for the entire half-space above
each start. The hypothesis is the weighted coefficient budget of varying-start
induction and is uniform in every index of the family. -/
theorem exists_norm_iteratedFDerivWithin_inward_chord_annulus_le_rpow
    {ι : Type*} {a ε D D₁ J : ι → ℝ} {M : ℕ}
    {S : ι → Set (ℝ × ℝ)} {m : ι → ℕ} (F : ∀ u, SlowProfile (a u))
    (p : ι → UnitSphere)
    (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1)
    (hD : ∀ u, D u = ε u ^ (-(1 / 256 : ℝ)))
    (hD₁ : ∀ u, D₁ u ≤ ε u ^ (-(1 / 128 : ℝ)))
    (hone : ∀ u, 1 ≤ D₁ u) (hm : ∀ u, m u ≤ M)
    (hJ : ∀ u, 12 * D u ≤ J u)
    (hS : ∀ u, (S u).Nonempty) (hcore : ∀ u, S u ⊆ frameChartDisk (2 * D u))
    (hF : ∀ n j b s : ℕ, ∃ B ≥ (0 : ℝ), ∀ u, ∀ i ≤ n, ∀ z : profileDomain (a u),
      profileSlowWeight (S u) b s z * (F u).jetSeminorm i j z ≤ B * D₁ u ^ (8 * m u))
    (d n b s : ℕ) (μ A : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ u (t : Ici (a u)) (y : UnitSphere) (θ : ℝ × ℝ),
      3 * D u ≤ dist (J u • (y : Space)) (J u • (p u : Space)) →
      dist (J u • (y : Space)) (J u • (p u : Space)) ≤ 4 * D u →
      let z : InwardSpherePoint := (t, J u • (y : Space), θ)
      profileSlowWeight (S u) b s (z.1, frameProjection (p u) z.2.1) *
        ‖iteratedFDerivWithin ℝ n (inwardSphereFastCoefficient (F u) d (p u) 1 (μ / ε u) (ε u))
          (inwardSphereDomain (a u)) z‖ ≤ C * ε u ^ A := by
  have hrapid (u : ι) : RapidProfile (a u) (S u) (F u).representative :=
    inward_annulus_rapid_of_weighted_jets (F u) (S u) (fun i j b s ↦ by
      obtain ⟨B, _, hb⟩ := hF i j b s
      exact ⟨B * D₁ u ^ (8 * m u), fun z ↦ hb u i le_rfl z⟩)
  obtain ⟨C, hC, hc⟩ := exists_norm_iteratedFDerivWithin_inward_annulus_reconstruct_le_on
    F p S hε hε₁ (fun u z ↦ (1 / 20 : ℝ) * D u ≤ infDist z.2 (S u)) hrapid
    (fun i j b s A ↦ by
      obtain ⟨B, hB, hb⟩ := exists_weighted_inward_annulus_jets_le_rpow
        F hε hε₁ hD hD₁ hone hm hF (by norm_num : (0 : ℝ) < 1 / 20) i j b s A
      exact ⟨B, hB, fun u z hz ↦ hb u i le_rfl z hz⟩) d n b s μ A
  refine ⟨C, hC, fun u t y θ hlo hhi ↦ ?_⟩
  have hd : 0 < D u := by rw [hD u]; exact Real.rpow_pos_of_pos (hε u) _
  exact hc u (t, J u • (y : Space), θ) ⟨t.property, mem_univ _⟩
    (inward_chord_annulus_le_infDist hd (hJ u) (hS u) (hcore u) hlo hhi)

/-- A word of constant spatial derivatives in the evaluated, dilated
position. All derivatives are taken within the half-space of the start. -/
@[expose] noncomputable def inwardEvaluatedSpatialWord (a : ℝ) (w : List Space)
    (f : InwardSpherePoint → ℝ) : InwardSpherePoint → ℝ :=
  w.foldr (fun v g z ↦ fderivWithin ℝ g (inwardSphereDomain a) z (0, v, 0)) f

private theorem inward_evaluated_spatial_word_jets {a : ℝ} (w : List Space)
    {f : InwardSpherePoint → ℝ} (hf : ContDiffOn ℝ ∞ f (inwardSphereDomain a)) :
    ContDiffOn ℝ ∞ (inwardEvaluatedSpatialWord a w f) (inwardSphereDomain a) ∧
      ∀ n z, z ∈ inwardSphereDomain a →
        ‖iteratedFDerivWithin ℝ n (inwardEvaluatedSpatialWord a w f) (inwardSphereDomain a) z‖ ≤
          (w.map fun v ↦ ‖v‖).prod *
            ‖iteratedFDerivWithin ℝ (n + w.length) f (inwardSphereDomain a) z‖ := by
  let s := inwardSphereDomain a
  have hs := uniqueDiffOn_inwardSphereDomain a
  induction w with
  | nil => exact ⟨hf, fun _ _ _ ↦ by simp [inwardEvaluatedSpatialWord]⟩
  | cons v w ih =>
    let g := inwardEvaluatedSpatialWord a w f
    let e : InwardSpherePoint := (0, v, 0)
    have hg := ih.1.fderivWithin hs (m := ∞) (by simp)
    refine ⟨(ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp_contDiffOn hg, fun n z hz ↦ ?_⟩
    change ‖iteratedFDerivWithin ℝ n (fun z ↦ fderivWithin ℝ g s z e) s z‖ ≤ _
    have h := norm_iteratedFDerivWithin_clm_apply_const (c := e) (hg z hz) hs hz
      (n := n) (by simp)
    rw [norm_iteratedFDerivWithin_fderivWithin hs hz] at h
    have he : ‖e‖ = ‖v‖ := by simp [e, Prod.norm_def, norm_nonneg]
    rw [he] at h
    let jet (i : ℕ) : ℝ := ‖iteratedFDerivWithin ℝ i f s z‖
    change _ ≤ (‖v‖ * (w.map fun v ↦ ‖v‖).prod) * jet (n + (w.length + 1))
    rw [mul_assoc, show n + (w.length + 1) = n + 1 + w.length by omega]
    exact h.trans (mul_le_mul_of_nonneg_left (ih.2 (n + 1) z hz) (norm_nonneg _))

/-- The evaluated chord-cutoff commutator of any spatial word inherits the
local jet bound of the raw field. Only input jets through the requested
order plus the word length are used. -/
theorem exists_norm_iteratedFDerivWithin_inward_chord_commutator_le
    (n : ℕ) (w : List Space) :
    ∃ C ≥ (0 : ℝ), ∀ {a D : ℝ}, 1 ≤ D →
      ∀ (h₁ : 0 < 3 * D / 1) (h₂ : 3 * D / 1 < 4 * D / 1) (p : Space)
        (f : InwardSpherePoint → ℝ), ContDiffOn ℝ ∞ f (inwardSphereDomain a) →
      ∀ z ∈ inwardSphereDomain a, ∀ {B : ℝ}, 0 ≤ B →
      (∀ i ≤ n + w.length, ‖iteratedFDerivWithin ℝ i f (inwardSphereDomain a) z‖ ≤ B) →
      let χ := fun q : InwardSpherePoint ↦ radialCutoff h₁ h₂ (q.2.1 - p)
      ‖iteratedFDerivWithin ℝ n (fun q ↦
          inwardEvaluatedSpatialWord a w (fun q ↦ χ q * f q) q -
            χ q * inwardEvaluatedSpatialWord a w f q) (inwardSphereDomain a) z‖ ≤ C * B := by
  obtain ⟨A, hA, ha⟩ := exists_norm_iteratedFDerivWithin_inward_chord_cutoff_mul_le (n + w.length)
  obtain ⟨L, hL, hl⟩ := exists_norm_iteratedFDerivWithin_inward_chord_cutoff_mul_le n
  let P := (w.map fun v ↦ ‖v‖).prod
  have hP : 0 ≤ P := List.prod_nonneg (fun _ hx ↦ by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    exact norm_nonneg _)
  refine ⟨P * A + L * P, by positivity, ?_⟩
  intro a D hD h₁ h₂ p f hf z hz B hB hj χ
  have hc : ContDiffOn ℝ ∞ χ (inwardSphereDomain a) :=
    ((contDiff_radialCutoff _ _).comp ((contDiff_fst.comp contDiff_snd).sub contDiff_const)).contDiffOn
  have hk := inward_evaluated_spatial_word_jets w (hc.mul hf)
  have hg := inward_evaluated_spatial_word_jets w hf
  rw [fun_iteratedFDerivWithin_sub_apply ((hk.1 z hz).of_le (by simp))
    (((hc.mul hg.1) z hz).of_le (by simp)) (uniqueDiffOn_inwardSphereDomain a) hz]
  refine (norm_sub_le _ _).trans ?_
  rw [add_mul, mul_assoc, mul_assoc]
  exact add_le_add ((hk.2 n z hz).trans
    (mul_le_mul_of_nonneg_left (ha hD h₁ h₂ p f hf z hz hB hj) hP))
    (hl hD h₁ h₂ p _ hg.1 z hz (mul_nonneg hP hB) (fun i hi ↦ (hg.2 i z hz).trans
      (mul_le_mul_of_nonneg_left (hj _ (Nat.add_le_add_right hi _)) hP)))

/-- The chord-cutoff commutator of a reconstructed coefficient gains every
power of epsilon throughout the full moving radial slab. Its spatial word
acts after the rapid axial and translated torus phases have been evaluated. -/
theorem exists_norm_iteratedFDerivWithin_inward_chord_annulus_commutator_le_rpow
    {ι : Type*} {a ε D D₁ J : ι → ℝ} {M : ℕ}
    {S : ι → Set (ℝ × ℝ)} {m : ι → ℕ} (F : ∀ u, SlowProfile (a u))
    (p : ι → UnitSphere)
    (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1)
    (hD : ∀ u, D u = ε u ^ (-(1 / 256 : ℝ)))
    (hD₁ : ∀ u, D₁ u ≤ ε u ^ (-(1 / 128 : ℝ)))
    (hone : ∀ u, 1 ≤ D₁ u) (hm : ∀ u, m u ≤ M)
    (hJ : ∀ u, 12 * D u ≤ J u)
    (hS : ∀ u, (S u).Nonempty) (hcore : ∀ u, S u ⊆ frameChartDisk (2 * D u))
    (hF : ∀ n j b s : ℕ, ∃ B ≥ (0 : ℝ), ∀ u, ∀ i ≤ n, ∀ z : profileDomain (a u),
      profileSlowWeight (S u) b s z * (F u).jetSeminorm i j z ≤ B * D₁ u ^ (8 * m u))
    (d n : ℕ) (w : List Space) (μ A : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ u (t : Ici (a u)) (y : UnitSphere) (θ : ℝ × ℝ)
      (h₁ : 0 < 3 * D u / 1) (h₂ : 3 * D u / 1 < 4 * D u / 1),
      3 * D u ≤ dist (J u • (y : Space)) (J u • (p u : Space)) →
      dist (J u • (y : Space)) (J u • (p u : Space)) ≤ 4 * D u →
      let z : InwardSpherePoint := (t, J u • (y : Space), θ)
      let f := inwardSphereFastCoefficient (F u) d (p u) 1 (μ / ε u) (ε u)
      let χ := fun q : InwardSpherePoint ↦ radialCutoff h₁ h₂ (q.2.1 - J u • (p u : Space))
      ‖iteratedFDerivWithin ℝ n (fun q ↦
          inwardEvaluatedSpatialWord (a u) w (fun q ↦ χ q * f q) q -
            χ q * inwardEvaluatedSpatialWord (a u) w f q) (inwardSphereDomain (a u)) z‖ ≤
          C * ε u ^ A := by
  classical
  obtain ⟨L, hL, hl⟩ := exists_norm_iteratedFDerivWithin_inward_chord_commutator_le n w
  choose B hB hb using fun i : ℕ ↦ exists_norm_iteratedFDerivWithin_inward_chord_annulus_le_rpow
    F p hε hε₁ hD hD₁ hone hm hJ hS hcore hF d i 0 0 μ A
  let T := ∑ i ∈ Finset.range (n + w.length + 1), B i
  have hT : 0 ≤ T := Finset.sum_nonneg fun i _ ↦ hB i
  refine ⟨L * T, mul_nonneg hL hT, fun u t y θ h₁ h₂ hlo hhi ↦ ?_⟩
  let z : InwardSpherePoint := (t, J u • (y : Space), θ)
  let f := inwardSphereFastCoefficient (F u) d (p u) 1 (μ / ε u) (ε u)
  have hDu : 1 ≤ D u := by
    rw [hD u, ← Real.rpow_zero (ε u)]
    exact Real.rpow_le_rpow_of_exponent_ge (hε u) (hε₁ u) (by norm_num)
  have hrapid : RapidProfile (a u) (S u) (F u).representative :=
    inward_annulus_rapid_of_weighted_jets (F u) (S u) (fun i j b s ↦ by
      obtain ⟨B, _, hb⟩ := hF i j b s
      exact ⟨B * D₁ u ^ (8 * m u), fun z ↦ hb u i le_rfl z⟩)
  have hf : ContDiffOn ℝ ∞ f (inwardSphereDomain (a u)) :=
    (contDiffOn_and_norm_iteratedFDerivWithin_inwardSphereFastCoefficient
      (F u) hrapid d (p u) 1 (μ / ε u) (ε u)).1
  have hpower := Real.rpow_nonneg (hε u).le A
  have hz : z ∈ inwardSphereDomain (a u) := ⟨t.property, mem_univ _⟩
  rw [mul_assoc]
  apply hl hDu h₁ h₂ (J u • (p u : Space)) f hf z hz (mul_nonneg hT hpower)
  intro i hi
  have hbT : B i ≤ T := Finset.single_le_sum (fun k _ ↦ hB k)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  exact (by
    simpa only [profileSlowWeight, pow_zero, mul_one, one_mul] using hb i u t y θ hlo hhi :
    ‖iteratedFDerivWithin ℝ i f (inwardSphereDomain (a u)) z‖ ≤ B i * ε u ^ A).trans
      (mul_le_mul_of_nonneg_right hbT hpower)

private theorem inward_annulus_radial_direction_jets {s : Set InwardSpherePoint}
    (hs : UniqueDiffOn ℝ s) {f : InwardSpherePoint → ℝ} (hf : ContDiffOn ℝ ∞ f s) :
    ContDiffOn ℝ ∞ (fun z ↦ fderivWithin ℝ f s z (1, 0)) s ∧
      ∀ n z, z ∈ s →
        ‖iteratedFDerivWithin ℝ n (fun z ↦ fderivWithin ℝ f s z (1, 0)) s z‖ ≤
          ‖iteratedFDerivWithin ℝ (n + 1) f s z‖ := by
  let e : InwardSpherePoint := (1, 0)
  have he : ‖e‖ = 1 := by simp [e, Prod.norm_def]
  have h := hf.fderivWithin hs (m := ∞) (by simp)
  refine ⟨(ContinuousLinearMap.apply ℝ ℝ e).contDiff.comp_contDiffOn h, fun n z hz ↦ ?_⟩
  have hb := norm_iteratedFDerivWithin_clm_apply_const (c := e) (h z hz) hs hz
    (n := n) (by simp)
  simpa only [he, one_mul, norm_iteratedFDerivWithin_fderivWithin hs hz] using hb

/-- For the actual one-sided graph velocities, the nonlinear radial drift
difference is controlled by the perturbing potential through two extra
orders. This estimate is pointwise on the estimating set, so bounds for
the perturbing potential need only hold in the annulus. -/
theorem exists_norm_iteratedFDerivWithin_inward_annulus_graph_drift_le (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {a : ℝ} {s : Set InwardSpherePoint},
      s ⊆ inwardSphereDomain a → UniqueDiffOn ℝ s → ∀ {x : InwardSpherePoint}, x ∈ s →
      ∀ {F G : InwardSpherePoint → ℝ},
        ContDiffOn ℝ ∞ F (inwardSphereDomain a) →
        ContDiffOn ℝ ∞ G (inwardSphereDomain a) →
        let κ := fun z : InwardSpherePoint ↦ z.1
        let R := inwardSphereVelocity a (fun z ↦ G z + F z)
        let S := inwardSphereVelocity a G
        let U := fun z ↦ κ z * R z
        let V := fun z ↦ κ z * S z
        let P := fun z ↦ fderivWithin ℝ R (inwardSphereDomain a) z (1, 0)
        let Q := fun z ↦ fderivWithin ℝ S (inwardSphereDomain a) z (1, 0)
        MapsTo U s (Ioi 0) → MapsTo V s (Ioi 0) →
        U x ∈ Icc (1 / 2 : ℝ) 2 → V x ∈ Icc (1 / 2 : ℝ) 2 →
        ∀ {B H T : ℝ}, 0 ≤ B → 1 ≤ H → 1 ≤ T →
        (∀ i ≤ n, ‖iteratedFDerivWithin ℝ i κ s x‖ ≤ H * T ^ i) →
        (∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDerivWithin ℝ i U s x‖ ≤ T ^ i) →
        (∀ i, 1 ≤ i → i ≤ n → ‖iteratedFDerivWithin ℝ i V s x‖ ≤ T ^ i) →
        (∀ i ≤ n, ‖iteratedFDerivWithin ℝ i Q s x‖ ≤ H * T ^ i) →
        (∀ i ≤ n + 2, ‖iteratedFDerivWithin ℝ i F s x‖ ≤ B * T ^ i) →
        ‖iteratedFDerivWithin ℝ n (fun z ↦
          (κ z - 1 / R z) * P z - (κ z - 1 / S z) * Q z) s x‖ ≤
          C * H ^ 3 * B * T ^ (n + 2) := by
  obtain ⟨C, hC, hc⟩ := exists_norm_iteratedFDerivWithin_inward_annulus_drift_sub_le
    (E := InwardSpherePoint) n
  refine ⟨C * (2 ^ n * 2), by positivity, ?_⟩
  intro a s hsub hs x hx F G hF hG κ R S U V P Q hUp hVp hUx hVx B H T hB hH hT
    hκj hUj hVj hQj hFj
  let t := inwardSphereDomain a
  have ht := uniqueDiffOn_inwardSphereDomain a
  let d := fun z ↦ fderivWithin ℝ F s z (1, 0)
  let dd := fun z ↦ fderivWithin ℝ d s z (1, 0)
  have hκ : ContDiffOn ℝ ∞ κ s := contDiff_fst.contDiffOn
  have hRt : ContDiffOn ℝ ∞ R t := contDiffOn_const.mul
    (inward_annulus_radial_direction_jets ht (hG.add hF)).1
  have hSt : ContDiffOn ℝ ∞ S t := contDiffOn_const.mul
    (inward_annulus_radial_direction_jets ht hG).1
  have hR := hRt.mono hsub
  have hS := hSt.mono hsub
  have hP := (inward_annulus_radial_direction_jets ht hRt).1.mono hsub
  have hQ := (inward_annulus_radial_direction_jets ht hSt).1.mono hsub
  have hd := inward_annulus_radial_direction_jets hs (hF.mono hsub)
  have hdd := inward_annulus_radial_direction_jets hs hd.1
  have he (f : InwardSpherePoint → ℝ) (hf : ContDiffOn ℝ ∞ f t) {z} (hz : z ∈ s) :
      fderivWithin ℝ f t z = fderivWithin ℝ f s z :=
    (fderivWithin_subset hsub (hs z hz) (hf.differentiableOn (by simp) z (hsub hz))).symm
  have hRS : EqOn (fun z ↦ R z - S z) (fun z ↦ 2 * d z) s := by
    intro z hz
    change 2 * fderivWithin ℝ (G + F) t z (1, 0) -
      2 * fderivWithin ℝ G t z (1, 0) = 2 * fderivWithin ℝ F s z (1, 0)
    rw [fderivWithin_add (ht z (hsub hz)) (hG.differentiableOn (by simp) z (hsub hz))
      (hF.differentiableOn (by simp) z (hsub hz)), he F hF hz]
    change 2 * (fderivWithin ℝ G t z (1, 0) + fderivWithin ℝ F s z (1, 0)) -
      2 * fderivWithin ℝ G t z (1, 0) = 2 * fderivWithin ℝ F s z (1, 0)
    ring
  have hPQ : EqOn (fun z ↦ P z - Q z) (fun z ↦ 2 * dd z) s := by
    intro z hz
    dsimp only [P, Q, dd]
    rw [he R hRt hz, he S hSt hz]
    change (fderivWithin ℝ R s z - fderivWithin ℝ S s z) (1, 0) =
      2 * fderivWithin ℝ d s z (1, 0)
    have he' := fderivWithin_congr' (𝕜 := ℝ) (show EqOn (R - S) (fun z ↦ 2 * d z) s from hRS) hz
    rw [← fderivWithin_sub (hs z hz) (hR.differentiableOn (by simp) z hz)
      (hS.differentiableOn (by simp) z hz), he',
      fderivWithin_const_mul (hs z hz) (hd.1.differentiableOn (by simp) z hz)]
    rfl
  have hUV : EqOn (fun z ↦ U z - V z) (fun z ↦ κ z * (2 * d z)) s := by
    intro z hz
    change κ z * R z - κ z * S z = κ z * (2 * d z)
    rw [← mul_sub]
    exact congrArg (κ z * ·) (hRS hz)
  have hT₀ := zero_le_one.trans hT
  let E := (2 ^ n * 2) * H * B * T ^ 2
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hsmul (j : ℕ) {f : InwardSpherePoint → ℝ} (hf : ContDiffOn ℝ ∞ f s) :
      ‖iteratedFDerivWithin ℝ j (fun z ↦ 2 * f z) s x‖ =
        2 * ‖iteratedFDerivWithin ℝ j f s x‖ := by
    change ‖iteratedFDerivWithin ℝ j ((2 : ℝ) • f) s x‖ = _
    rw [iteratedFDerivWithin_const_smul_apply ((hf x hx).of_le (by simp)) hs hx, norm_smul,
      Real.norm_of_nonneg (by norm_num)]
  have hsmallU (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i (fun z ↦ U z - V z) s x‖ ≤ E * T ^ i := by
    rw [iteratedFDerivWithin_congr hUV hx i]
    have hdj (j : ℕ) (hj : j ≤ i) :
        ‖iteratedFDerivWithin ℝ j (fun z ↦ 2 * d z) s x‖ ≤ (2 * B * T) * T ^ j := by
      rw [hsmul j hd.1]
      exact (mul_le_mul_of_nonneg_left ((hd.2 j x hx).trans (hFj (j + 1) (by omega)))
        (by norm_num)).trans_eq (by rw [pow_succ]; ring)
    refine (inward_annulus_mul_le hs hx hκ (contDiffOn_const.mul hd.1) (zero_le_one.trans hH) hT₀
      (fun j hj ↦ hκj j (hj.trans hi)) hdj).trans ?_
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hT₀ _)
    calc
      _ ≤ 2 ^ n * H * (2 * B * T) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) hi) (zero_le_one.trans hH)) (by positivity)
      _ ≤ E := by
        dsimp only [E]
        rw [show (2 : ℝ) ^ n * H * (2 * B * T) = (2 ^ n * 2 * H * B) * T by ring]
        exact mul_le_mul_of_nonneg_left (by simpa only [pow_one] using
          (pow_le_pow_right₀ hT (by decide : 1 ≤ (2 : ℕ)))) (by positivity)
  have hsmallP (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i (fun z ↦ P z - Q z) s x‖ ≤ E * T ^ i := by
    rw [iteratedFDerivWithin_congr hPQ hx i, hsmul i hdd.1]
    refine (mul_le_mul_of_nonneg_left ((hdd.2 i x hx).trans
      ((hd.2 (i + 1) x hx).trans (hFj (i + 2) (by omega)))) (by norm_num)).trans ?_
    rw [pow_add, show 2 * (B * (T ^ i * T ^ 2)) = 2 * (B * T ^ 2) * T ^ i by ring]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hT₀ _)
    dsimp only [E]
    rw [show (2 : ℝ) ^ n * 2 * H * B * T ^ 2 = (2 ^ n * H) * (2 * (B * T ^ 2)) by ring]
    exact le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by norm_num)) hH)
  have heq : EqOn (fun z ↦ (κ z - 1 / R z) * P z - (κ z - 1 / S z) * Q z)
      (fun z ↦ (κ z - κ z / U z) * P z - (κ z - κ z / V z) * Q z) s := by
    intro z hz
    have hU := ne_of_gt (hUp hz)
    have hV := ne_of_gt (hVp hz)
    change κ z * R z ≠ 0 at hU
    change κ z * S z ≠ 0 at hV
    have hκ₀ := left_ne_zero_of_mul hU
    simp only [U, V, div_mul_eq_div_div, div_self hκ₀]
  rw [iteratedFDerivWithin_congr heq hx n]
  exact (hc hs hx hκ (hκ.mul hR) (hκ.mul hS) hP hQ hUp hVp hUx hVx
    hE hH hT₀ hκj hUj hVj hQj hsmallU hsmallP).trans_eq (by
      dsimp [E]
      rw [pow_add]
      ring)

/-- Uniform graph drift estimates on moving slabs, including closed slabs
ending at `2K`. Polynomial costs of the radius and of the normalized
velocity jets are paid by increasing the required accuracy of the potential
jets on the annulus. -/
theorem exists_norm_iteratedFDerivWithin_inward_annulus_graph_drift_le_rpow
    {ι : Type*} {a ε : ι → ℝ} (s : ι → Set InwardSpherePoint)
    (E : ι → Set InwardSpherePoint)
    (hs : ∀ u, s u ⊆ inwardSphereDomain (a u)) (hu : ∀ u, UniqueDiffOn ℝ (s u))
    (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1)
    (F G : ι → InwardSpherePoint → ℝ)
    (hF : ∀ u, ContDiffOn ℝ ∞ (F u) (inwardSphereDomain (a u)))
    (hG : ∀ u, ContDiffOn ℝ ∞ (G u) (inwardSphereDomain (a u)))
    (n : ℕ) {loss : ℝ} (hloss : 0 ≤ loss) (A : ℝ) :
    let κ := fun z : InwardSpherePoint ↦ z.1
    let R := fun u ↦ inwardSphereVelocity (a u) (fun z ↦ G u z + F u z)
    let S := fun u ↦ inwardSphereVelocity (a u) (G u)
    let U := fun u z ↦ κ z * R u z
    let V := fun u z ↦ κ z * S u z
    let P := fun u z ↦ fderivWithin ℝ (R u) (inwardSphereDomain (a u)) z (1, 0)
    let Q := fun u z ↦ fderivWithin ℝ (S u) (inwardSphereDomain (a u)) z (1, 0)
    let T := fun u ↦ ε u ^ (-loss)
    (∀ u, MapsTo (U u) (s u) (Ioi 0)) →
    (∀ u, MapsTo (V u) (s u) (Ioi 0)) →
    (∀ u z, z ∈ s u → z ∈ E u → U u z ∈ Icc (1 / 2 : ℝ) 2 ∧ V u z ∈ Icc (1 / 2 : ℝ) 2) →
    (∀ u z, z ∈ s u → z ∈ E u → ∀ i ≤ n,
      ‖iteratedFDerivWithin ℝ i κ (s u) z‖ ≤ T u * T u ^ i ∧
      ‖iteratedFDerivWithin ℝ i (Q u) (s u) z‖ ≤ T u * T u ^ i) →
    (∀ u z, z ∈ s u → z ∈ E u → ∀ i, 1 ≤ i → i ≤ n →
      ‖iteratedFDerivWithin ℝ i (U u) (s u) z‖ ≤ T u ^ i ∧
      ‖iteratedFDerivWithin ℝ i (V u) (s u) z‖ ≤ T u ^ i) →
    (∀ A' : ℝ, ∃ B ≥ (0 : ℝ), ∀ u z, z ∈ s u → z ∈ E u → ∀ i ≤ n + 2,
      ‖iteratedFDerivWithin ℝ i (F u) (s u) z‖ ≤ B * ε u ^ A') →
    ∃ C ≥ (0 : ℝ), ∀ u z, z ∈ s u → z ∈ E u →
      ‖iteratedFDerivWithin ℝ n (fun z ↦
        (κ z - 1 / R u z) * P u z - (κ z - 1 / S u z) * Q u z) (s u) z‖ ≤ C * ε u ^ A := by
  intro κ R S U V P Q T hUp hVp hdom hj hv hf
  obtain ⟨C, hC, hc⟩ := exists_norm_iteratedFDerivWithin_inward_annulus_graph_drift_le n
  obtain ⟨B, hB, hb⟩ := hf (A + ((n : ℝ) + 5) * loss)
  refine ⟨C * B, mul_nonneg hC hB, fun u z hz he ↦ ?_⟩
  have ht : 1 ≤ T u := Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hε u) (hε₁ u) (neg_nonpos.mpr hloss)
  have hsmall (i : ℕ) (hi : i ≤ n + 2) :
      ‖iteratedFDerivWithin ℝ i (F u) (s u) z‖ ≤
        (B * ε u ^ (A + ((n : ℝ) + 5) * loss)) * T u ^ i :=
    (hb u z hz he i hi).trans (le_mul_of_one_le_right
      (mul_nonneg hB (Real.rpow_nonneg (hε u).le _)) (one_le_pow₀ ht))
  refine (hc (hs u) (hu u) hz (hF u) (hG u) (hUp u) (hVp u) (hdom u z hz he).1
    (hdom u z hz he).2 (mul_nonneg hB (Real.rpow_nonneg (hε u).le _)) ht ht
    (fun i hi ↦ (hj u z hz he i hi).1) (fun i hi hn ↦ (hv u z hz he i hi hn).1)
    (fun i hi hn ↦ (hv u z hz he i hi hn).2) (fun i hi ↦ (hj u z hz he i hi).2) hsmall).trans_eq ?_
  change C * (ε u ^ (-loss : ℝ)) ^ 3 * (B * ε u ^ (A + ((n : ℝ) + 5) * loss)) *
    (ε u ^ (-loss : ℝ)) ^ (n + 2) = _
  rw [← Real.rpow_mul_natCast (hε u).le, ← Real.rpow_mul_natCast (hε u).le]
  calc
    _ = (C * B) * (ε u ^ ((-loss) * (3 : ℕ)) *
      (ε u ^ (A + ((n : ℝ) + 5) * loss) * ε u ^ ((-loss) * ((n + 2 : ℕ) : ℝ)))) := by ring
    _ = _ := by
      rw [← Real.rpow_add (hε u), ← Real.rpow_add (hε u)]
      congr 2
      push_cast
      ring

/-- In the physical chord annulus, adding an evaluated fast coefficient to
a graph changes its nonlinear radial drift by an arbitrarily small power
of epsilon. The only bounds on the perturbing potential come from the
weighted varying-start coefficient estimates. -/
theorem exists_norm_iteratedFDerivWithin_inward_chord_annulus_drift_le_rpow
    {ι : Type*} {a ε D D₁ J : ι → ℝ} {M : ℕ}
    {S : ι → Set (ℝ × ℝ)} {m : ι → ℕ} (F : ∀ u, SlowProfile (a u))
    (p : ι → UnitSphere)
    (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1)
    (hD : ∀ u, D u = ε u ^ (-(1 / 256 : ℝ)))
    (hD₁ : ∀ u, D₁ u ≤ ε u ^ (-(1 / 128 : ℝ)))
    (hone : ∀ u, 1 ≤ D₁ u) (hm : ∀ u, m u ≤ M)
    (hJ : ∀ u, 12 * D u ≤ J u)
    (hS : ∀ u, (S u).Nonempty) (hcore : ∀ u, S u ⊆ frameChartDisk (2 * D u))
    (hF : ∀ n j b s : ℕ, ∃ B ≥ (0 : ℝ), ∀ u, ∀ i ≤ n, ∀ z : profileDomain (a u),
      profileSlowWeight (S u) b s z * (F u).jetSeminorm i j z ≤ B * D₁ u ^ (8 * m u))
    (d n : ℕ) (μ A : ℝ) {loss : ℝ} (hloss : 0 ≤ loss)
    (s : ι → Set InwardSpherePoint) (hs : ∀ u, s u ⊆ inwardSphereDomain (a u))
    (hu : ∀ u, UniqueDiffOn ℝ (s u))
    (G : ι → InwardSpherePoint → ℝ)
    (hG : ∀ u, ContDiffOn ℝ ∞ (G u) (inwardSphereDomain (a u))) :
    let κ := fun z : InwardSpherePoint ↦ z.1
    let f := fun u ↦ inwardSphereFastCoefficient (F u) d (p u) 1 (μ / ε u) (ε u)
    let R := fun u ↦ inwardSphereVelocity (a u) (fun z ↦ G u z + f u z)
    let V₀ := fun u ↦ inwardSphereVelocity (a u) (G u)
    let U := fun u z ↦ κ z * R u z
    let V := fun u z ↦ κ z * V₀ u z
    let P := fun u z ↦ fderivWithin ℝ (R u) (inwardSphereDomain (a u)) z (1, 0)
    let Q := fun u z ↦ fderivWithin ℝ (V₀ u) (inwardSphereDomain (a u)) z (1, 0)
    let T := fun u ↦ ε u ^ (-loss)
    let E := fun u ↦ {z : InwardSpherePoint | ∃ y : UnitSphere, z.2.1 = J u • (y : Space) ∧
      3 * D u ≤ dist z.2.1 (J u • (p u : Space)) ∧
      dist z.2.1 (J u • (p u : Space)) ≤ 4 * D u}
    (∀ u, MapsTo (U u) (s u) (Ioi 0)) →
    (∀ u, MapsTo (V u) (s u) (Ioi 0)) →
    (∀ u z, z ∈ s u → z ∈ E u → U u z ∈ Icc (1 / 2 : ℝ) 2 ∧ V u z ∈ Icc (1 / 2 : ℝ) 2) →
    (∀ u z, z ∈ s u → z ∈ E u → ∀ i ≤ n,
      ‖iteratedFDerivWithin ℝ i κ (s u) z‖ ≤ T u * T u ^ i ∧
      ‖iteratedFDerivWithin ℝ i (Q u) (s u) z‖ ≤ T u * T u ^ i) →
    (∀ u z, z ∈ s u → z ∈ E u → ∀ i, 1 ≤ i → i ≤ n →
      ‖iteratedFDerivWithin ℝ i (U u) (s u) z‖ ≤ T u ^ i ∧
      ‖iteratedFDerivWithin ℝ i (V u) (s u) z‖ ≤ T u ^ i) →
    ∃ C ≥ (0 : ℝ), ∀ u z, z ∈ s u → z ∈ E u →
      ‖iteratedFDerivWithin ℝ n (fun z ↦
        (κ z - 1 / R u z) * P u z - (κ z - 1 / V₀ u z) * Q u z) (s u) z‖ ≤ C * ε u ^ A := by
  classical
  intro κ f R V₀ U V P Q T E hUp hVp hdom hj hv
  have hf (u : ι) : ContDiffOn ℝ ∞ (f u) (inwardSphereDomain (a u)) := by
    have hrapid : RapidProfile (a u) (S u) (F u).representative :=
      inward_annulus_rapid_of_weighted_jets (F u) (S u) (fun i j b s ↦ by
        obtain ⟨B, _, hb⟩ := hF i j b s
        exact ⟨B * D₁ u ^ (8 * m u), fun z ↦ hb u i le_rfl z⟩)
    exact (contDiffOn_and_norm_iteratedFDerivWithin_inwardSphereFastCoefficient
      (F u) hrapid d (p u) 1 (μ / ε u) (ε u)).1
  apply exists_norm_iteratedFDerivWithin_inward_annulus_graph_drift_le_rpow
    s E hs hu hε hε₁ f G hf hG n hloss A hUp hVp hdom hj hv
  intro A'
  choose B hB hb using fun i : ℕ ↦ exists_norm_iteratedFDerivWithin_inward_chord_annulus_le_rpow
    F p hε hε₁ hD hD₁ hone hm hJ hS hcore hF d i 0 0 μ A'
  let C := ∑ i ∈ Finset.range (n + 3), B i
  refine ⟨C, Finset.sum_nonneg (fun i _ ↦ hB i), fun u z hz he i hi ↦ ?_⟩
  rw [iteratedFDerivWithin_subset (hs u) (hu u) (uniqueDiffOn_inwardSphereDomain _)
    ((hf u).of_le (by simp)) hz]
  obtain ⟨y, hy, hlo, hhi⟩ := he
  let t : Ici (a u) := ⟨z.1, (hs u hz).1⟩
  have hz' : z = ((t : ℝ), J u • (y : Space), z.2.2) := Prod.ext rfl (Prod.ext hy rfl)
  have hBi : B i ≤ C := Finset.single_le_sum (fun j _ ↦ hB j)
    (Finset.mem_range.mpr (by omega))
  calc
    _ ≤ B i * ε u ^ A' := by
      rw [hz']
      simpa only [profileSlowWeight, pow_zero, mul_one, one_mul] using
        hb i u t y z.2.2 (by rw [← hy]; exact hlo) (by rw [← hy]; exact hhi)
    _ ≤ _ := mul_le_mul_of_nonneg_right hBi (Real.rpow_nonneg (hε u).le _)

end NLW
