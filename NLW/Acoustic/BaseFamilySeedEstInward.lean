module

public import NLW.Acoustic.BaseFamilySeedEstRadial
public import NLW.Angular.InwardVaryPhysical
public import NLW.Angular.InwardGraphJetBudget
import all NLW.Acoustic.OddExponentParameter
import all NLW.Angular.InwardSpherePatch
import NLW.Angular.InwardEnvelopes
import NLW.Angular.InwardPhysicalScale
import NLW.Angular.InwardVelocityMargin
import NLW.Radial.ScaleLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The inward part of the approximation under the seed

Proposition 3.9. The inward correction of the radial background, read on the cover of the outer
chart, has value and radial derivative `O(ε)` and polynomial derivatives along the clock and along
the sphere. The canonical histories exist, with uniform budgets, for every odd exponent in the
rounding interval and not only for one chosen exponent.
-/

public section

noncomputable section

open Filter Function Set
open scoped ContDiff Topology RealInnerProductSpace

namespace NLW

open InwardSequenceStage

local notation "Angles" => ℝ × ℝ
local notation "Cover" => Angles × ℝ × Space

/-- The change from the cover of the outer chart, with the label on the unit
sphere, to the physical position of the inward correction. -/
@[expose] def seedInwardCoordinates (J : ℝ) (q : Cover) : InwardSpherePoint :=
  (q.2.1, J • q.2.2, q.1)

/-- The inward correction of an accepted stage on the cover of the outer chart (the function `G^in`
of (3.31) without the radial background). -/
@[expose] def seedInwardCorrection {a aStar J D d : ℝ} {N Λ : ℕ}
    (P : InwardPacketData N Λ aStar J D d)
    (S : InwardSequenceStage a (fun _ : Unit ↦ P.count)) (A : IncidentLabels N Λ)
    (r : ℕ) (ε : ℝ) (q : Cover) : ℝ :=
  S.physicalCorrection P A r ε (seedInwardCoordinates J q)

private theorem hasFDerivAt_seedInwardCoordinates (J : ℝ) (q : Cover) :
    HasFDerivAt (seedInwardCoordinates J)
      (((ContinuousLinearMap.fst ℝ ℝ Space).comp (ContinuousLinearMap.snd ℝ Angles _)).prod
        ((J • (ContinuousLinearMap.snd ℝ ℝ Space).comp (ContinuousLinearMap.snd ℝ Angles _)).prod
          (ContinuousLinearMap.fst ℝ Angles (ℝ × Space)))) q :=
  ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := Cover) (F := InwardSpherePoint)
    (((ContinuousLinearMap.fst ℝ ℝ Space).comp (ContinuousLinearMap.snd ℝ Angles _)).prod
      ((J • (ContinuousLinearMap.snd ℝ ℝ Space).comp (ContinuousLinearMap.snd ℝ Angles _)).prod
        (ContinuousLinearMap.fst ℝ Angles (ℝ × Space))))

/-- Proposition 3.9: the first-order bounds of the inward correction from the coefficient budgets of
one stage. The constant depends only on the labels and on the largest stage. -/
theorem exists_seedInwardCorrection_bounds {N Λ : ℕ} (A : IncidentLabels N Λ) (M : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {a aStar J D d ε B : ℝ}
      (P : InwardPacketData N Λ aStar J D d)
      (S : InwardSequenceStage a (fun _ : Unit ↦ P.count)) {r : ℕ},
      r ≤ M → 0 < ε → ε ≤ 1 → 0 ≤ a → 1 ≤ D → 0 ≤ B →
      (∀ k j, j ≤ r + 2 → RapidProfile a univ (S.fast () k j).representative) →
      (∀ k j, j ≤ r + 2 → ∀ l ≤ 2, ∀ w ≤ 2, ∀ z : profileDomain a,
        profileSlowWeight (tsupport (P.envelope k)) 1 0 z *
          (S.fast () k j).jetSeminorm l w z ≤ B * (ε ^ (-1 / 128 : ℝ)) ^ (8 * j)) →
      (∀ j ≤ r, ∀ m (w : List (Fin 3 × Fin 3)), m + w.length ≤ 2 →
        ∀ t ≥ a, ∀ y : UnitSphere, |scaledSphereWord J w
          (fun x ↦ iteratedDerivWithin m (fun s ↦ (S.slow () j).value (s, x)) (Ici a) t) y| ≤
            B * (ε ^ (-1 / 128 : ℝ)) ^ (8 * j + 2) /
              (1 + t / (ε ^ (-1 / 128 : ℝ)) ^ 2) ^ 1) →
      ∀ Ω : Angles, SeedCorrectionBounds (C * B * ε)
        (C * B * (1 + ‖Ω‖) / ε ^ (8 * M + 19)) ε (radialCut ε) J a Ω
          (seedInwardCorrection P S A r ε) := by
  obtain ⟨T, hT, hjet⟩ := exists_physical_graph_jet_budget A 1 M 0
  let C₁ : ℝ := (M + 1 : ℝ) + 8 * (M + 3 : ℝ)
  have hC₁ : 0 ≤ C₁ := by positivity
  refine ⟨C₁ + 2 * T, by positivity, ?_⟩
  intro a aStar J D d ε B P S r hr hε hε₁ ha hD hB hF hf hs Ω
  have hT₀ : 0 ≤ T := zero_le_one.trans hT
  have hJ : 0 < J := zero_lt_one.trans_le P.radius_ge_one
  let K := radialCut ε
  let D₁ := ε ^ (-1 / 128 : ℝ)
  let U := S.physicalCorrection P A r ε
  have hK₁ : 1 ≤ K := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε₁ (by norm_num)
  have hK : 0 < K := zero_lt_one.trans_le hK₁
  have hD₁ : 1 ≤ D₁ := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hε hε₁ (by norm_num)
  have hD₁ε : D₁ ≤ ε⁻¹ := by
    rw [← Real.rpow_neg_one ε]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num)
  have hU : ContDiffOn ℝ ∞ U (inwardSphereDomain a) := S.contDiffOn_physicalCorrection P A r ε hF
  have hW (t : ℝ) (ht : a ≤ t) : 1 ≤ 1 + t / D₁ ^ 2 :=
    le_add_of_nonneg_right (div_nonneg (ha.trans ht) (sq_nonneg _))
  -- Regularity at interior radii.
  have hUat (κ : ℝ) (hκ : a < κ) (y : Space) (θ : Angles) : ContDiffAt ℝ ∞ U (κ, y, θ) :=
    hU.contDiffAt (prod_mem_nhds (Ici_mem_nhds hκ) univ_mem)
  have hdom (κ : ℝ) (hκ : a ≤ κ) (y : Space) (θ : Angles) :
      ((κ, y, θ) : InwardSpherePoint) ∈ inwardSphereDomain a := ⟨hκ, mem_univ _⟩
  have hform (θ : Angles) (κ : ℝ) (hκ : a < κ) (y : Space) :
      HasFDerivAt (seedInwardCorrection P S A r ε) _ (θ, κ, y) :=
    ((hUat κ hκ (J • y) θ).differentiableAt (by simp)).hasFDerivAt.comp (θ, κ, y)
      (hasFDerivAt_seedInwardCoordinates J (θ, κ, y))
  have happ (θ : Angles) (κ : ℝ) (hκ : a < κ) (y : Space) (v : Cover) :
      fderiv ℝ (seedInwardCorrection P S A r ε) (θ, κ, y) v =
        fderiv ℝ U (κ, J • y, θ) (v.2.1, J • v.2.2, v.1) := by
    rw [(hform θ κ hκ y).fderiv]
    rfl
  -- The full first derivative is polynomial.
  have hnorm (θ : Angles) (κ : ℝ) (hκ : κ ∈ Ioc a (K / 2)) (y : UnitSphere) :
      ‖fderiv ℝ U (κ, J • (y : Space), θ)‖ ≤ T * (B + B + 0) * ε⁻¹ ^ (8 * M + 18) := by
    have h := (hjet P S (K := 4 * K) (Bf := B) (Bs := B) (Bb := 0) (D₁ := D₁) (fun _ ↦ 0) hr hε hε₁
      hD hD₁ hD₁ε (by linarith only [hK₁]) hB hB le_rfl hF
      (fun k j hj l hl w hw z ↦ (le_mul_of_one_le_left ((S.fast () k j).jetSeminorm_nonneg l w z)
        (one_le_profile_slow_weight _ _ _ _)).trans (hf k j hj l hl w hw z))
      (fun j hj m w hw t ht x ↦ (hs j hj m w hw t ht x).trans
        (div_le_self (by positivity) (one_le_pow₀ (hW t ht))))
      contDiffOn_const (fun t _ k _ ↦ by
        change |iteratedDerivWithin k (0 : ℝ → ℝ) (Ici a) t| ≤ _
        rw [iteratedDerivWithin, iteratedFDerivWithin_zero, Pi.zero_apply]
        simp) 1 le_rfl κ ⟨hκ.1.le, by linarith only [hκ.2, hK]⟩ y θ).1
    have hz := hdom κ hκ.1.le (J • (y : Space)) θ
    have hnear : inwardSphereDomain a ∈ 𝓝 ((κ, J • (y : Space), θ) : InwardSpherePoint) :=
      prod_mem_nhds (Ici_mem_nhds hκ.1) univ_mem
    have he : S.physicalPotential P A r ε (4 * K) (fun _ ↦ 0) =ᶠ[𝓝 (κ, J • (y : Space), θ)] U := by
      have hc : ContinuousAt (fun z : InwardSpherePoint ↦ z.1) (κ, J • (y : Space), θ) :=
        continuousAt_fst
      filter_upwards [hc.eventually (Iio_mem_nhds
        (show κ < K by linarith only [hκ.2, hK]))] with z hz
      have hz' : z.1 < K := hz
      have h1 : z.1 / (4 * K) ≤ 1 / 4 := by
        rw [div_le_iff₀ (by positivity)]
        linarith only [hz']
      simp only [physicalPotential, inwardTaperedGraph, inwardRadialCutoff_eq_one h1, one_mul,
        zero_add]
      rfl
    rw [norm_iteratedFDerivWithin_one _ (uniqueDiffOn_inwardSphereDomain a _ hz),
      fderivWithin_of_mem_nhds hnear, he.fderiv_eq] at h
    rwa [show max 0 (1 + 1 + 8 * (M + 2)) = 8 * M + 18 by omega] at h
  have hX : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).2 hε₁
  have hX₀ : 0 ≤ ε⁻¹ := zero_le_one.trans hX
  have hbound (θ : Angles) (κ : ℝ) (hκ : κ ∈ Ioc a (K / 2)) (y : UnitSphere) (X : ℝ)
      (hX' : X ≤ ε⁻¹ * (1 + ‖Ω‖)) (v : InwardSpherePoint) (hv : ‖v‖ ≤ X) :
      |fderiv ℝ U (κ, J • (y : Space), θ) v| ≤
        (C₁ + 2 * T) * B * (1 + ‖Ω‖) / ε ^ (8 * M + 19) := by
    have h1 := (fderiv ℝ U (κ, J • (y : Space), θ)).le_opNorm v
    rw [Real.norm_eq_abs] at h1
    refine h1.trans ((mul_le_mul (hnorm θ κ hκ y) (hv.trans hX') (norm_nonneg _)
      (by positivity)).trans ?_)
    have h3 : ε⁻¹ ^ (8 * M + 19) = ε⁻¹ ^ (8 * M + 18) * ε⁻¹ := pow_succ _ _
    rw [div_eq_mul_inv, ← inv_pow, h3]
    have h2 : 0 ≤ C₁ * (B * (1 + ‖Ω‖) * (ε⁻¹ ^ (8 * M + 18) * ε⁻¹)) := by positivity
    linarith only [h2]
  -- Value and radial derivative with the decay of the first coefficients.
  have hsmall (κ : ℝ) (hκ : a ≤ κ) (y : UnitSphere) (θ : Angles) :
      |S.sphereCorrection P A r ε (κ, (y : Space), θ)| ≤ (C₁ + 2 * T) * B * ε ∧
      |derivWithin (fun s ↦ S.sphereCorrection P A r ε (s, (y : Space), θ)) (Ici a) κ| ≤
        (C₁ + 2 * T) * B * ε := by
    have h := S.abs_sphereCorrection_and_radial_deriv_le P A r hε hε₁ ha hB hB hF
      (fun k j hj l hl w hw z ↦ hf k j hj l (hl.trans one_le_two) w (hw.trans one_le_two) z)
      (fun j hj m hm t ht x ↦ by
        simpa only [scaledSphereWord, pow_one] using
          hs j hj m [] (by simpa only [List.length_nil, add_zero] using hm.trans one_le_two)
            t ht x) hκ y θ
    have hr' : (r : ℝ) ≤ M := Nat.cast_le.mpr hr
    have hle : ((r + 1 : ℝ) * B + 8 * (r + 3 : ℝ) * B) * ε / (1 + κ / D₁ ^ 2) ≤
        (C₁ + 2 * T) * B * ε := by
      refine (div_le_self (by positivity) (hW κ hκ)).trans
        (mul_le_mul_of_nonneg_right ?_ hε.le)
      rw [← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ hB
      change _ ≤ (M + 1 : ℝ) + 8 * (M + 3 : ℝ) + 2 * T
      linarith only [hr', hT₀]
    exact ⟨h.1.trans hle, h.2.trans hle⟩
  have hsphere (θ : Angles) (y : UnitSphere) (t : ℝ) :
      seedInwardCorrection P S A r ε (θ, t, (y : Space)) =
        S.sphereCorrection P A r ε (t, (y : Space), θ) := S.physicalCorrection_smul P A r ε t y θ
  refine ⟨fun θ κ hκ y ↦ ?_, fun θ κ hκ y ↦ ?_, fun θ κ hκ y ↦ ?_, fun θ κ hκ y ↦ ?_,
    fun θ κ hκ y w hw _ ↦ ?_⟩
  · have hc : ContDiff ℝ ∞ (seedInwardCoordinates J) := by
      unfold seedInwardCoordinates
      fun_prop
    exact ((hUat κ hκ.1 (J • (y : Space)) θ).comp (θ, κ, (y : Space))
      hc.contDiffAt).of_le (by simp)
  · rw [hsphere]
    exact (hsmall κ hκ.1.le y θ).1
  · have hline : HasDerivAt (fun s : ℝ ↦ ((θ, s, (y : Space)) : Cover)) (0, 1, 0) κ :=
      (hasDerivAt_const κ θ).prodMk ((hasDerivAt_id' κ).prodMk (hasDerivAt_const κ (y : Space)))
    have h1 := ((hform θ κ hκ.1 y).differentiableAt.hasFDerivAt.comp_hasDerivAt κ hline)
    have h2 := (h1.hasDerivWithinAt (s := Ici a)).derivWithin (uniqueDiffOn_Ici a κ hκ.1.le)
    have h3 : (seedInwardCorrection P S A r ε ∘ fun s : ℝ ↦ ((θ, s, (y : Space)) : Cover)) =
        fun s ↦ S.sphereCorrection P A r ε (s, (y : Space), θ) := funext fun s ↦ hsphere θ y s
    rw [h3] at h2
    rw [← h2]
    exact (hsmall κ hκ.1.le y θ).2
  · rw [happ θ κ hκ.1]
    refine hbound θ κ hκ y (ε⁻¹ * ‖Ω‖) (mul_le_mul_of_nonneg_left (by linarith only) hX₀) _ ?_
    change ‖((0 : ℝ), J • (0 : Space), ε⁻¹ • Ω)‖ ≤ _
    simp only [smul_zero, Prod.norm_def, norm_zero, norm_smul, Real.norm_of_nonneg hX₀]
    exact max_le (by positivity) (max_le (by positivity) le_rfl)
  · rw [happ θ κ hκ.1, ← smul_eq_mul, ← map_smul]
    refine hbound θ κ hκ y 1 (one_le_mul_of_one_le_of_one_le hX
      (le_add_of_nonneg_right (norm_nonneg _))) _ ?_
    change ‖(J⁻¹ • (0 : ℝ), J⁻¹ • (J • w), J⁻¹ • (0 : Angles))‖ ≤ 1
    simp only [smul_zero, smul_smul, inv_mul_cancel₀ hJ.ne', one_smul, Prod.norm_def, norm_zero, hw]
    norm_num

/-- Proposition 3.9, and Section 2.1, (2.5): the canonical inward histories for every odd exponent
in the rounding interval. For all small `ε` and every odd `p` within one of the exponent parameter
there are packet data at the scales `D = ε^{-1/256}` and `D₁ = ε^{-1/128}` and a history of stages
on `κ ≥ 1 - ε^{1/8}`. The coefficient budgets of all orders and the first-order bounds of the
correction are uniform in `ε` and `p`. The value of `ℓ` is fixed after `N` and `Λ`, like the
constant `L₀` of the paper, which is chosen together with `A_*` after `d₀`, `Λ` and `N` (Lemma 3.7,
Table 1). -/
theorem exists_inward_histories_of_odd {N Λ : ℕ} (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) (M : ℕ) : (by
  exact
    let hN₀ : 0 < N := (by decide : 0 < (56033280 : ℕ)).trans_le hN
    let A := incidentLabels hN₀ hΛ
    ∃ (aStar : ℝ) (c : ℕ → ℝ),
      let ℓ : ℝ := (aStar / 16) / ((Λ : ℝ) ^ 2 * N)
      0 < aStar ∧ aStar ≤ 1 ∧ 0 < ℓ ∧ c 0 = 1 ∧ c 1 = 2 ∧
      (∀ j : ℕ, 0 < j →
        (j : ℝ) * radialStationaryLogCoeff c j = c j - (if j = 1 then 2 else 0)) ∧
      ∀ d : ℝ, 1 ≤ d → ∃ (Bd : ℕ → ℕ → ℕ → ℕ → ℝ) (C : ℝ), (∀ n j b s, 0 ≤ Bd n j b s) ∧ 0 ≤ C ∧
        ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
          let α : ℝ := 2 / ((p : ℝ) - 1)
          let J := nullSphereRadius (α * (ε ^ 2 * ℓ))
          let D := ε ^ (-1 / 256 : ℝ)
          let D₁ := ε ^ (-1 / 128 : ℝ)
          let a := 1 - ε ^ (1 / 8 : ℝ)
          1 / 2 ≤ a ∧ a < 1 ∧
          ∃ (P : InwardPacketData N Λ aStar J D d)
            (q : ∀ k, InitialProfile a A (P.envelope k))
            (S : ℕ → InwardSequenceStage a (fun _ : Unit ↦ P.count)),
            InwardSequenceStage.History (fun _ : Unit ↦ P) (fun _ ↦ D₁) hN₀ hΛ (fun _ ↦ q)
              c ℓ M S ∧
            (∀ n j b s : ℕ,
              (∀ r ≤ M, ∀ k m, m ≤ r + 2 → ∀ l ≤ n, ∀ w ≤ j, ∀ z : profileDomain a,
                profileSlowWeight (tsupport (P.envelope k)) b s z *
                  ((S r).fast () k m).jetSeminorm l w z ≤ Bd n j b s * D₁ ^ (8 * m)) ∧
              (∀ r ≤ M, ∀ m ≤ r, ∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ n →
                ∀ t ≥ a, ∀ y : UnitSphere,
                  |scaledSphereWord J w (fun v ↦ iteratedDerivWithin l
                    (fun t' ↦ ((S r).slow () m).value (t', v)) (Ici a) t) y| ≤
                    Bd n j b s * D₁ ^ (8 * m + 2) / (1 + t / D₁ ^ 2) ^ b)) ∧
            ∀ r ≤ M, ∀ Ω : Angles, SeedCorrectionBounds (C * ε)
              (C * (1 + ‖Ω‖) / ε ^ (8 * M + 19)) ε (radialCut ε) J a Ω
                (seedInwardCorrection P (S r) A r ε)) := by
  classical
  intro hN₀ A
  obtain ⟨aStar, c, hStar, hStar₁, hℓ, hc₀, hc₁, hrec, hfamily⟩ :=
    exists_uniform_weighted_inward_singleton_histories_varying_start hN hΛ M
  let ℓ : ℝ := (aStar / 16) / ((Λ : ℝ) ^ 2 * N)
  refine ⟨aStar, c, hStar, hStar₁, hℓ, hc₀, hc₁, hrec, fun d hd ↦ ?_⟩
  obtain ⟨δ, hδ, hscales⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((eventually_inward_envelope_scales hℓ hd).and (eventually_three_lt_radial_scale hℓ))
  -- The index of the family is the pair of the parameter and the exponent.
  let ι : Type := {x : ℝ × ℕ // x.1 ∈ Ioo 0 δ ∧ Odd x.2 ∧
    |(x.2 : ℝ) - oddExponentParameter ℓ x.1| ≤ 1}
  let αι (u : ι) : ℝ := 2 / ((u.val.2 : ℝ) - 1)
  let Jι (u : ι) : ℝ := nullSphereRadius (αι u * (u.val.1 ^ 2 * ℓ))
  let Dι (u : ι) : ℝ := u.val.1 ^ (-1 / 256 : ℝ)
  let D₁ι (u : ι) : ℝ := u.val.1 ^ (-1 / 128 : ℝ)
  have hdata (u : ι) := (hscales u.property.1).1
  have hJ (u : ι) : D₁ι u ≤ Jι u := by
    have hlarge := (hscales u.property.1).2
    have hround := u.property.2.2
    unfold oddExponentParameter at hround
    have hp0 : (0 : ℝ) < (u.val.2 : ℝ) - 1 := by
      linarith only [(abs_le.mp hround).1, hlarge]
    refine (hdata u).2.2.2.2.2.2 (αι u) (div_pos two_pos hp0) ?_
    have h1 : 1 / αι u = ((u.val.2 : ℝ) - 1) / 2 := one_div_div _ _
    rw [h1]
    obtain ⟨h2, h3⟩ := abs_le.mp hround
    exact abs_le.mpr ⟨by linarith only [h2], by linarith only [h3]⟩
  obtain ⟨P, a₀, ha₀, hgeom, q, H₀, S, hnonneg, hquarter, hprop, hbounds, -⟩ :=
    hfamily ι Jι Dι D₁ι d hd (fun u ↦ (hdata u).2.2.2.1) (fun u ↦ (hdata u).2.2.2.2.2.1) hJ
  choose Bd hBd hfast hslow using hbounds
  obtain ⟨C, hC, hcorr⟩ := exists_seedInwardCorrection_bounds A M
  refine ⟨Bd, C * Bd 2 2 1 0, hBd, mul_nonneg hC (hBd _ _ _ _), ?_⟩
  filter_upwards [Ioo_mem_nhdsGT hδ, eventually_inward_physical_start_and_radial_scale ha₀.2]
    with ε hε hstart
  intro p hp hround α J D D₁ a
  let u : ι := ⟨(ε, p), hε, hp, hround⟩
  let x : ι × {t : ℝ // t ∈ Ico a₀ 1} := (u, ⟨a, hstart.1⟩)
  refine ⟨ha₀.1.trans hstart.1.1, hstart.1.2, P u, q x, S x, (hprop x).1, fun n j b s ↦
    ⟨fun r hr k m hm l hl w hw z ↦ hfast n j b s r hr x k m hm l hl w hw z,
      fun r hr m hm l w hw t ht y ↦ hslow n j b s r hr x m hm l w hw t ht y⟩, fun r hr Ω ↦ ?_⟩
  exact hcorr (P u) (S x r) hr hε.1 (hdata u).2.1 (hnonneg x) (hgeom u).1 (hBd 2 2 1 0)
    (fun k j hj ↦ ((hprop x).1.bounds r hr).rapid_sphere_fast (P u) (S x r) (hnonneg x) k hj)
    (fun k j hj l hl w hw z ↦ hfast 2 2 1 0 r hr x k j hj l hl w hw z)
    (fun j hj m w hw t ht y ↦ hslow 2 2 1 0 r hr x j hj m w hw t ht y) Ω

end NLW
