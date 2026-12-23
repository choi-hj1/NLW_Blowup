module

public import NLW.Acoustic.VanishCloseRayGeomNullGeometry
public import NLW.Acoustic.VanishCloseRayGeomFrozen
public import NLW.Acoustic.VanishCloseRayGeomProfile

import NLW.Acoustic.VanishCloseHighFaceLight
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Lemma 7.3 for the frozen symbols of the glued seed

Lemma 7.3: complete paths of class (i) over `κ ≥ -1/8` satisfy `k ≤ C_* M` where `κ ≤ A`, with `C_*`
depending only on the constant `C` of Theorem 2. The statement assumes bounded magnitude at least
one, a fixed control sign above `M`, `0 ≤ δ ≤ 1` and `2 ≤ A < K - 1`.

* `glued_nullExcursionGeometry`: (7.8) for the torus phase of the glued seed.
* `rayGeom_light`: the lemma.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "RayT" => TorusRayPhase Space
local notation "Angles" => ℝ × ℝ
local notation "Seed" => Angles × ℝ × Space

/-- The constant `C_*` of Lemma 7.3, in terms of the constant of Theorem 2. -/
@[expose] def rayGeomLightConst (C : ℝ) : ℝ := 12 * (1100 * C) ^ 2 * Real.exp (2 * 20 + 1)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
  (eG : E ≃L[ℝ] (ℝ × ℝ) × Space) (rate : Angles) {L₁ L₂ : ℝ} (δ : ℝ)
  {margin q r : ℝ} {base : E → ℝ} {corr : ℕ → E → ℝ} (hq : 0 < q) (hqr : q < r)
  (hL₁ : L₁ ≠ 0) (hL₂ : L₂ ≠ 0) {η w₀ : ℝ} (hmar : 0 < margin) (hη : 0 < η)
  (hmη : margin ≤ η ^ 2) (hw₀ : 0 < w₀)
  (hf : ∀ i ∈ insert 0 (Finset.Icc 2 199),
    ContDiff ℝ (2 + 1 : ℕ) (trialGraphCoefficient base corr i))
  (h₁ : ∀ i ∈ insert 0 (Finset.Icc 2 199),
    Periodic (trialGraphCoefficient base corr i) (eG.symm ((L₁, 0), 0)))
  (h₂ : ∀ i ∈ insert 0 (Finset.Icc 2 199),
    Periodic (trialGraphCoefficient base corr i) (eG.symm ((0, L₂), 0)))
  (hgeom : ∀ θ y, y ∈ Metric.ball (0 : Space) r →
    (let g := gradient (fun x ↦ (base ∘ eG.symm) (θ, x)) y
     ‖g‖ + η ≤ 1 - ⟪g, y⟫_ℝ) ∧
    w₀ ≤ phaseGraphSlope 1 (graphTrialBallSlowSlice rate θ (base ∘ eG.symm)) (0, y))
  {ι : Type*} {n : ℕ} {α L K ε Λ d C c B : ℝ}
  {center : ι → Metric.sphere (0 : Space) (nullSphereRadius (α * L))} {g : ℝ → ℝ}
  {fb : Angles × Space → ℝ} {Gc : Seed → ℝ}
  (hs : RayGeomSeed n α L K ε Λ d C c rate center g fb Gc)
  (hbase : base ∘ eG.symm = graphTrialGluedBase α L K ε (hyperboloidReferenceHeight g) fb Gc)
  (hnorm : g (radialXi α L 1) = radialXi α L 1)
  (hb : RayGeomNullBudget α L K ε B C) (hΛ : 1 ≤ Λ) (hB : ε ^ n ≤ B) (hBr : ε ^ n * ‖rate‖ ≤ B)
  (hcone : q ≤ fullConeSimilarityRadius α L)

include hqr hL₁ hL₂ hη hmη hw₀ hf h₁ h₂ hgeom hs hbase hnorm hb hΛ hB hBr hcone in
/-- (7.8), for the torus phase of the glued seed: the phase is bounded by `20` for `κ ≥ -1/8`, and
the comparison constant is `1100 C`. -/
theorem glued_nullExcursionGeometry :
    GraphNullExcursionGeometry (graphJoinTorusPhase eG L₁ L₂ base corr)
      (graphJoinTorusRate rate L₁ L₂) q α L K 20 (1100 * C) := by
  have hC₀ : 0 < C := one_pos.trans_le hb.one_le_C
  have hαL := hb.αL_lt
  have hαL₀ := mul_pos hb.α_pos hb.L_pos
  have hq₂ : q ≤ 2 := by
    refine hcone.trans ?_
    rw [fullConeSimilarityRadius, div_le_iff₀ (by linarith only [hαL])]
    linarith only [hαL]
  have hy₂ {y : Space} (hy : y ∈ Metric.ball (0 : Space) q) : ‖y‖ ≤ 2 :=
    (mem_ball_zero_iff.mp hy).le.trans hq₂
  have hjet {p : TorusPhase} (hp : p ∈ torusPhaseSet) :=
    frozen_nullArc_jet eG rate (0 : ℝ) hqr hL₁ hL₂ hη.le hmη hf h₁ h₂ hgeom hp
  refine graphNullExcursionGeometry_of_jets (δ := 0)
    (contDiff_three_graphJoinTorusPhase eG hf h₁ h₂) ?_ ?_ ?_ ?_
  · intro p hp y hy
    obtain ⟨θ, hθ⟩ := hjet hp
    exact hw₀.trans_le (hθ y (ball_subset_closedBall hy)).2.2.2.1
  · intro p hp y hy hκ
    obtain ⟨θ, hθ⟩ := pathFrozenPhase_orbit eG rate hL₁ hL₂ h₁ h₂ hp
    have h := hθ (0, y)
    have hz : graphSignedTorusOrbit (graphJoinTorusRate rate L₁ L₂) p 0 = p :=
      graph_signed_torus_orbit_zero _ _
    rw [hz, hbase] at h
    change graphJoinTorusPhase eG L₁ L₂ base corr (0, p, y) =
      graphTrialGluedBase α L K ε (hyperboloidReferenceHeight g) fb Gc ((0 : ℝ) • rate + θ, y) at h
    rw [zero_smul, zero_add] at h
    rw [h]
    exact hs.abs_base_le hb.α_pos hb.L_pos hb.K_pos hb.scale (hb.α_le.trans_lt (by norm_num))
      hb.one_le_C hΛ hb.one_le_K hb.ε_nonneg hb.ε_le hnorm hb.height hb.profile θ (hy₂ hy)
      (by linarith only [hκ])
  · intro p hp y hy e he
    obtain ⟨θ, hθ⟩ := hjet hp
    obtain ⟨hg, hw, -⟩ := hθ y (ball_subset_closedBall hy)
    intro κ w p' Q q' hκ hκK
    have h := glued_outer_null_quotient hs eG hbase hb hΛ θ he (hy₂ hy) hκ hκK
    rw [← hg, ← hw] at h
    have hQ : 0 ≤ Q := by
      have h₃ : ⟪e, radialDirection y⟫_ℝ ≤ 1 := by
        refine (real_inner_le_norm _ _).trans ?_
        rw [he, one_mul, radialDirection, norm_smul, norm_inv, norm_norm]
        exact inv_mul_le_one
      exact add_nonneg (sub_nonneg.mpr h₃)
        (mul_nonneg hb.L_pos.le (add_nonneg zero_le_one (le_max_right _ _)))
    have hq' : 0 ≤ q' := by
      by_contra! hneg
      have h₄ : 72 * C * q' < 0 := mul_neg_of_pos_of_neg (by positivity) hneg
      exact (hQ.trans h.1).not_gt h₄
    exact ⟨h.1.trans (mul_le_mul_of_nonneg_right (by linarith only [hC₀]) hq'),
      h.2.trans (mul_le_mul_of_nonneg_right (by linarith only [hC₀]) hQ)⟩
  · intro p hp y hy
    obtain ⟨θ, hθ⟩ := hjet hp
    obtain ⟨hg, hw, -⟩ := hθ y (ball_subset_closedBall hy)
    intro w p' hκ
    have h := glued_core_null_bound hs hb.α_pos hb.L_pos hb.K_pos hb.scale eG hf hbase hb.α_le
      hb.LK_le hb.ε_nonneg hB hBr hb.correction θ hκ
    rw [← hg, ← hw] at h
    refine h.trans (div_le_div_of_nonneg_right ?_ (mul_pos hb.L_pos hb.K_pos).le)
    linarith only [hb.one_le_C]

include hs hbase hnorm hb hΛ hB hBr hcone in
/-- Lemma 7.3, for the frozen symbols of the glued seed: a complete path of (7.2) with bounded
magnitude at least one, over the closed ball with `κ ≥ -1/8`, whose control is one fixed sign on
every interval with magnitude above `M`, satisfies `k ≤ C_* M` where `κ ≤ A`. The bound `C₀` of the
control does not enter the constant. -/
theorem rayGeom_light {R C₀ A M Cp : ℝ} (hRq : R < q)
    (hwall : ∀ y ∈ closedBall (0 : Space) R, -(1 / 8) ≤ rayGeomKappa α L y)
    (hδ : 0 ≤ δ) (hδ₁ : δ ≤ 1) (hA : 2 ≤ A) (hAK : 1 + A < K) (hM : 0 < M) :
    let Ls := graphJoinFrozenSymbols eG rate δ hq hqr hL₁ hL₂ hmar hη.le hmη hw₀ hf h₁ h₂ hgeom R
    ∀ (y : ℝ → RayT) (v : ℝ → ℝ),
      single_band_admissible_path (vanishCloseTorusRegion R) Ls.k Cp C₀
        (torusRayVelocity Ls.k Ls.mom Ls.Ω δ) y v →
      rayFixedSignAbove (Ls.k ∘ y) v M →
      ∀ t, rayGeomKappa α L (y t).2.1 ≤ A → Ls.k (y t) ≤ rayGeomLightConst C * M := by
  intro Ls
  rintro y v ⟨hy, hk, -, hac, hd, -⟩ hsign
  obtain ⟨w₁, hw₁, hgeo⟩ := frozen_nullArc_geometry eG rate δ hqr hL₁ hL₂ hη.le hmη hf h₁ h₂ hgeom
  have hχ := graph_source_cutoff_spec hq hqr
  have geo := glued_nullExcursionGeometry eG rate hqr hL₁ hL₂ hη hmη hw₀ hf h₁ h₂ hgeom hs hbase
    hnorm hb hΛ hB hBr hcone
  let S : Set RayT := {x | x.1 ∈ torusPhaseSet ∧ x.2.1 ∈ closedBall (0 : Space) R ∧ x.2.2 ≠ 0}
  refine nullExcursion_magnitude_le (S := S) (contDiff_three_graphJoinTorusPhase eG hf h₁ h₂)
    (hχ.1.of_le (by simp)) hη hw₀ hw₁ hmar
    (fun x hx ↦ hχ.2.2.2.2 x (ball_subset_closedBall hx))
    (fun x hx ↦ ⟨hx.1, closedBall_subset_ball hRq hx.2.1, hx.2.2⟩) hgeo hb.α_pos
    (hb.α_le.trans (by norm_num)) hb.L_pos hb.αL_lt hδ hδ₁ (by norm_num)
    (by linarith only [hb.one_le_C]) hM hA hAK (by linarith only [hb.scale]) geo y ?_ hac ?_ ?_ ?_
  · intro u
    have hu := hy (mem_univ u)
    refine ⟨hu.1, hu.2, fun hz ↦ ?_⟩
    have h₃ : (0 : ℝ) < ⟪Ls.b (Ls.p₀, (y u).1, (y u).2.1) (y u).2.2, (y u).2.2⟫_ℝ :=
      Real.sqrt_pos.mp (one_pos.trans_le (hk u).1)
    rw [hz, inner_zero_right] at h₃
    exact h₃.false
  · exact fun u ↦ hwall _ (hy (mem_univ u)).2
  · refine ⟨Cp, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact (hk u).2
  · intro s hs
    let I := connectedComponentIn {u | M < Ls.k (y u)} s
    have hI : MeasurableSet I := by
      have hyc : Continuous y := continuous_iff_continuousAt.mpr fun u ↦ by
        have hJ : uIcc (u - 1) (u + 1) ∈ 𝓝 u := by
          rw [uIcc_of_le (by linarith only)]
          exact Icc_mem_nhds (by linarith only) (by linarith only)
        exact (hac (u - 1) (u + 1)).continuousOn.continuousAt hJ
      exact (isOpen_lt continuous_const
        (Ls.continuous_k.comp hyc)).connectedComponentIn.measurableSet
    rcases hsign I isPreconnected_connectedComponentIn
      (fun t ht ↦ connectedComponentIn_subset _ _ ht) with h | h
    · refine ⟨1, .inl rfl, ?_⟩
      filter_upwards [h, ae_restrict_of_ae hd] with u hu hdu
      rw [hu] at hdu
      exact hdu
    · refine ⟨-1, .inr rfl, ?_⟩
      filter_upwards [h, ae_restrict_of_ae hd] with u hu hdu
      rw [hu] at hdu
      exact hdu

end NLW
