module

public import NLW.Angular.InwardJointRecursion

import NLW.Angular.InwardResidualHeat
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Smallness of the round correction in the inward packet charts

The orthogonal projection lift gives an exact inverse-square radius factor.
The coefficients of its differential operator have degree at most two in
the projected spatial coordinates. The estimates use within derivatives on
the closed time slab.
-/

public section

open Filter Set
open scoped ContDiff Pointwise Topology

namespace NLW

noncomputable section

/-- Twice the round heat correction as a differential operator on the
closed time slab, with the radial direction acting only in space. -/
@[expose] def inwardChartRoundResidual (a J : ℝ) (V : ProfilePoint → ℂ)
    (z : ProfilePoint) : ℂ :=
  let s := profileDomain a
  let e : ProfilePoint := (0, z.2)
  (2 / (4 * J ^ 2) : ℝ) •
    (fderivWithin ℝ (fderivWithin ℝ V s) s z e e +
      (2 : ℝ) • fderivWithin ℝ V s z e)

private theorem norm_iteratedFDerivWithin_apply_linear_le
    {a R B : ℝ} {z : ProfilePoint} (hz : z ∈ profileDomain a)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : ProfilePoint → ProfilePoint →L[ℝ] F}
    {L : ProfilePoint →L[ℝ] ProfilePoint} {n : ℕ}
    (hA : ContDiffOn ℝ ∞ A (profileDomain a)) (hR : 0 ≤ R)
    (hL : ‖L‖ ≤ R) (hLz : ‖L z‖ ≤ R)
    (hB : ∀ j ≤ n, ‖iteratedFDerivWithin ℝ j A (profileDomain a) z‖ ≤ B) :
    ‖iteratedFDerivWithin ℝ n (fun x ↦ A x (L x)) (profileDomain a) z‖ ≤
      (2 : ℝ) ^ n * B * R := by
  let s := profileDomain a
  have hs := uniqueDiffOn_profile_domain a
  have hjet (j : ℕ) : ‖iteratedFDerivWithin ℝ j L s z‖ ≤ R := by
    have he := iteratedFDerivWithin_subset (n := j) (subset_univ s) hs uniqueDiffOn_univ
      (L.contDiff.contDiffOn) hz
    rw [he, iteratedFDerivWithin_univ]
    cases j with
    | zero => simpa only [norm_iteratedFDeriv_zero] using hLz
    | succ j =>
      rw [← norm_iteratedFDeriv_fderiv, show fderiv ℝ L = fun _ ↦ L from funext fun _ ↦ L.fderiv]
      cases j with
      | zero => simpa only [norm_iteratedFDeriv_zero] using hL
      | succ j => simpa only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero] using hR
  have hB₀ := (norm_nonneg _).trans (hB 0 (Nat.zero_le n))
  refine (norm_iteratedFDerivWithin_clm_apply hA L.contDiff.contDiffOn hs hz
    (by simp)).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * B * R := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      exact mul_le_mul (mul_le_mul_of_nonneg_left
        (hB j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) (Nat.cast_nonneg _))
        (hjet _) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hB₀)
    _ = _ := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow]
      rfl

/-- A joint slow jet of the doubled round correction on the closed slab
costs two extra derivatives of the pulled-back potential. -/
theorem norm_iteratedFDerivWithin_inwardChartRoundResidual_le {a J D B : ℝ}
    {V : ProfilePoint → ℂ} {z : ProfilePoint} {n : ℕ}
    (hz : z ∈ profileDomain a) (hV : ContDiffOn ℝ ∞ V (profileDomain a))
    (hD : 1 ≤ D) (hw : ‖z.2‖ ≤ 3 * D)
    (hB : ∀ i ≤ n + 2, ‖iteratedFDerivWithin ℝ i V (profileDomain a) z‖ ≤ B) :
    ‖iteratedFDerivWithin ℝ n (inwardChartRoundResidual a J V) (profileDomain a) z‖ ≤
      (2 * (2 : ℝ) ^ n * (9 * 2 ^ n + 6)) * B * D ^ 2 / (4 * J ^ 2) := by
  let s := profileDomain a
  let L := (ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))
  let R := 3 * D
  let A := fderivWithin ℝ V s
  let H := fderivWithin ℝ A s
  let g : ProfilePoint → ℂ := fun x ↦ A x (L x)
  let f : ProfilePoint → ProfilePoint →L[ℝ] ℂ := fun x ↦ H x (L x)
  let h : ProfilePoint → ℂ := fun x ↦ f x (L x)
  have hs := uniqueDiffOn_profile_domain a
  have hR : 1 ≤ R := by dsimp only [R]; linarith
  have hL : ‖L‖ ≤ R := by
    refine (ContinuousLinearMap.opNorm_le_bound L zero_le_one fun x ↦ ?_).trans hR
    change ‖((0 : ℝ), x.2)‖ ≤ 1 * ‖x‖
    rw [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg x.2), one_mul]
    exact le_max_right ‖x.1‖ ‖x.2‖
  have hLz : ‖L z‖ ≤ R := by
    change ‖((0 : ℝ), z.2)‖ ≤ R
    rwa [Prod.norm_def, norm_zero, max_eq_right (norm_nonneg z.2)]
  have hA : ContDiffOn ℝ ∞ A s := (contDiffOn_infty_iff_fderivWithin hs).mp hV |>.2
  have hH : ContDiffOn ℝ ∞ H s := (contDiffOn_infty_iff_fderivWithin hs).mp hA |>.2
  have hg : ContDiffOn ℝ ∞ g s := hA.clm_apply L.contDiff.contDiffOn
  have hf : ContDiffOn ℝ ∞ f s := hH.clm_apply L.contDiff.contDiffOn
  have hh : ContDiffOn ℝ ∞ h s := hf.clm_apply L.contDiff.contDiffOn
  have hB₀ := (norm_nonneg _).trans (hB 0 (Nat.zero_le _))
  have hg' := norm_iteratedFDerivWithin_apply_linear_le hz hA (zero_le_one.trans hR) hL hLz
    (n := n) (B := B) (fun j hj ↦ by
      dsimp only [A]
      rw [norm_iteratedFDerivWithin_fderivWithin hs hz]
      exact hB _ (by omega))
  have hf' (i : ℕ) (hi : i ≤ n) :
      ‖iteratedFDerivWithin ℝ i f s z‖ ≤ (2 : ℝ) ^ n * B * R := by
    refine (norm_iteratedFDerivWithin_apply_linear_le hz hH (zero_le_one.trans hR) hL hLz
      (B := B) (fun j hj ↦ ?_)).trans ?_
    · dsimp only [H, A]
      rw [norm_iteratedFDerivWithin_fderivWithin hs hz, norm_iteratedFDerivWithin_fderivWithin hs hz]
      exact hB _ (by omega)
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) hB₀)
        (zero_le_one.trans hR)
  have hh' := norm_iteratedFDerivWithin_apply_linear_le hz hf (zero_le_one.trans hR) hL hLz hf'
  have hgₙ : ContDiffWithinAt ℝ (n : ℕ∞ω) g s z := (hg z hz).of_le (by simp)
  have hhₙ : ContDiffWithinAt ℝ (n : ℕ∞ω) h s z := (hh z hz).of_le (by simp)
  change ‖iteratedFDerivWithin ℝ n ((2 / (4 * J ^ 2) : ℝ) • (h + (2 : ℝ) • g)) s z‖ ≤ _
  have hsum : ContDiffWithinAt ℝ (n : ℕ∞ω) (h + (2 : ℝ) • g) s z :=
    hhₙ.add (hgₙ.const_smul (2 : ℝ))
  have hg₂ : ContDiffWithinAt ℝ (n : ℕ∞ω) ((2 : ℝ) • g) s z := hgₙ.const_smul (2 : ℝ)
  rw [iteratedFDerivWithin_const_smul_apply hsum hs hz,
    iteratedFDerivWithin_add_apply hhₙ hg₂ hs hz,
    iteratedFDerivWithin_const_smul_apply hgₙ hs hz, norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ (2 / (4 * J ^ 2) : ℝ))]
  calc
    _ ≤ (2 / (4 * J ^ 2)) * ((2 : ℝ) ^ n * ((2 : ℝ) ^ n * B * R) * R +
        2 * ((2 : ℝ) ^ n * B * R)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (norm_add_le _ _).trans (add_le_add hh' (by
        simpa only [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] using
          mul_le_mul_of_nonneg_left hg' (by norm_num : (0 : ℝ) ≤ 2)))
    _ = (2 * (2 : ℝ) ^ n * (9 * 2 ^ n) * B * D ^ 2 +
          2 * (2 : ℝ) ^ n * 6 * B * D) / (4 * J ^ 2) := by
      dsimp only [R]
      ring
    _ ≤ _ := by
      have hDsq : D ≤ D ^ 2 := by nlinarith only [hD, sq_nonneg (D - 1)]
      apply div_le_div_of_nonneg_right _ (by positivity)
      calc
        _ ≤ (2 * (2 : ℝ) ^ n * (9 * 2 ^ n) * B * D ^ 2 +
              2 * (2 : ℝ) ^ n * 6 * B * D ^ 2) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hDsq (by positivity))
        _ = _ := by ring

private theorem iteratedFDeriv_spatial_slice {a : ℝ} {V : ProfilePoint → ℂ}
    (hV : ContDiffOn ℝ ∞ V (profileDomain a)) {t : ℝ} (ht : a ≤ t)
    (w : ℝ × ℝ) (j : ℕ) (v : Fin j → ℝ × ℝ) :
    iteratedFDeriv ℝ j (fun q ↦ V (t, q)) w v =
      iteratedFDerivWithin ℝ j V (profileDomain a) (t, w) (fun i ↦ (0, v i)) := by
  let L := ContinuousLinearMap.inr ℝ ℝ (ℝ × ℝ)
  let T : ProfilePoint → ProfilePoint := fun z ↦ z + (t, 0)
  let s := T ⁻¹' profileDomain a
  have hT : ContDiff ℝ ∞ T := contDiff_id.add contDiff_const
  have hG : ContDiffOn ℝ ∞ (V ∘ T) s := hV.comp hT.contDiffOn (mapsTo_preimage _ _)
  have hsEq : s = profileDomain (a - t) := by
    ext z
    change (a ≤ z.1 + t ∧ z.2 + 0 ∈ univ) ↔ (a - t ≤ z.1 ∧ z.2 ∈ univ)
    simp only [mem_univ, and_true, sub_le_iff_le_add]
  have hpre : L ⁻¹' s = univ := by
    ext q
    change (a ≤ 0 + t ∧ (q + 0) ∈ univ) ↔ q ∈ univ
    simp only [zero_add, ht, mem_univ, and_self]
  have hLw : L w ∈ s := by
    change w ∈ L ⁻¹' s
    rw [hpre]
    exact mem_univ _
  have hcomp := L.iteratedFDerivWithin_comp_right hG
    (hsEq ▸ uniqueDiffOn_profile_domain (a - t))
    (hpre ▸ uniqueDiffOn_univ) hLw (show (j : ℕ∞ω) ≤ ∞ by simp)
  have hfun : (V ∘ T) ∘ L = fun q ↦ V (t, q) := by
    funext q
    change V (0 + t, q + 0) = _
    rw [zero_add, add_zero]
  rw [hpre, iteratedFDerivWithin_univ, hfun] at hcomp
  rw [hcomp, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  change iteratedFDerivWithin ℝ j (fun z ↦ V (z + (t, 0))) s (L w) _ = _
  rw [iteratedFDerivWithin_comp_add_right]
  have hshift : ((t, 0) : ProfilePoint) +ᵥ s = profileDomain a := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      change x + (t, 0) ∈ profileDomain a at hx
      simpa only [vadd_eq_add, add_comm] using hx
    · intro hz
      refine ⟨z - (t, 0), ?_, ?_⟩
      · change z - (t, 0) + (t, 0) ∈ profileDomain a
        rwa [sub_add_cancel]
      · exact add_sub_cancel _ _
  rw [hshift]
  change iteratedFDerivWithin ℝ j V (profileDomain a) (0 + t, w + 0) _ = _
  rw [zero_add, add_zero]
  rfl

/-- The within-slab formula is the same correction as in the packet
recursion, including on the initial time slice. -/
theorem inwardChartRoundResidual_eq_spatial {a J : ℝ} {V : ProfilePoint → ℂ}
    (hV : ContDiffOn ℝ ∞ V (profileDomain a)) {t : ℝ} (ht : a ≤ t) (w : ℝ × ℝ) :
    inwardChartRoundResidual a J V (t, w) =
      (2 : ℝ) • roundHeatDefect J (ContinuousLinearMap.id ℝ (ℝ × ℝ))
        (fun q ↦ V (t, q)) w := by
  have hz : (t, w) ∈ profileDomain a := ⟨ht, mem_univ _⟩
  have hs := uniqueDiffOn_profile_domain a
  have h₁ := iteratedFDeriv_spatial_slice hV ht w 1 (fun _ ↦ w)
  rw [iteratedFDeriv_one_apply, iteratedFDerivWithin_one_apply (hs _ hz)] at h₁
  have h₂ := iteratedFDeriv_spatial_slice hV ht w 2 ![w, w]
  rw [iteratedFDerivWithin_two_apply _ hs hz] at h₂
  change _ = fderivWithin ℝ (fderivWithin ℝ V (profileDomain a)) (profileDomain a)
    (t, w) (0, w) (0, w) at h₂
  dsimp only [inwardChartRoundResidual]
  rw [roundHeatDefect, ContinuousLinearMap.id_apply, smul_smul, ← h₁, ← h₂, mul_one_div]

private theorem continuous_inward_frameChartPlanarNorm : Continuous frameChartPlanarNorm := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm
  have hp : Continuous (fun w : ℝ × ℝ ↦ (!₂[w.1, w.2] : EuclideanSpace ℝ (Fin 2))) :=
    e.continuous.comp (continuous_pi fun i ↦ by
      fin_cases i
      · exact continuous_fst
      · exact continuous_snd)
  exact hp.norm

private theorem uniqueDiffOn_inward_planar_closedDisk {r : ℝ} (hr : 0 < r) :
    UniqueDiffOn ℝ {w : ℝ × ℝ | frameChartPlanarNorm w ≤ r} := by
  let e := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm
  have he (w : ℝ × ℝ) : e w = !₂[w.1, w.2] := by
    ext i
    fin_cases i <;> rfl
  have hset : {w : ℝ × ℝ | frameChartPlanarNorm w ≤ r} =
      e ⁻¹' Metric.closedBall 0 r := by
    ext w
    change frameChartPlanarNorm w ≤ r ↔ e w ∈ Metric.closedBall 0 r
    rw [Metric.mem_closedBall, dist_zero_right, he]
  rw [hset, e.uniqueDiffOn_preimage_iff]
  apply uniqueDiffOn_convex (convex_closedBall _ _)
  rw [interior_closedBall _ hr.ne']
  exact Metric.nonempty_ball.mpr hr

private theorem inward_chart_chord_mono (p : UnitSphere) {J : ℝ} (hJ : 0 < J)
    {v w : ℝ × ℝ} (hv : frameChartPlanarNorm v ≤ frameChartPlanarNorm w)
    (hw : frameChartPlanarNorm w ≤ J) :
    ‖frameChart p J v - J • (p : Space)‖ ≤ ‖frameChart p J w - J • (p : Space)‖ := by
  have hheight : projectionChartHeight J !₂[w.1, w.2] ≤ projectionChartHeight J !₂[v.1, v.2] := by
    apply Real.sqrt_le_sqrt
    exact sub_le_sub_left (pow_le_pow_left₀ (norm_nonneg _) hv 2) _
  have hsq (u : ℝ × ℝ) (hu : frameChartPlanarNorm u ≤ J) :
      ‖frameChart p J u - J • (p : Space)‖ ^ 2 =
        2 * J * (J - projectionChartHeight J !₂[u.1, u.2]) := by
    rw [norm_frameChart_sub_center_sq]
    nlinarith only [projection_chart_sphere_identity hu]
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
  rw [hsq v (hv.trans hw), hsq w hw]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hheight J) (by positivity)

private theorem inward_planar_norm_le (w : ℝ × ℝ) : ‖w‖ ≤ frameChartPlanarNorm w := by
  rw [Prod.norm_def]
  exact max_le (PiLp.norm_apply_le (!₂[w.1, w.2] : EuclideanSpace ℝ (Fin 2)) 0)
    (PiLp.norm_apply_le (!₂[w.1, w.2] : EuclideanSpace ℝ (Fin 2)) 1)

private theorem inward_frame_core {J r : ℝ} (hJ : 0 < J) (hr : r < J)
    (p y : UnitSphere) (hy : dist y p ≤ r / J) :
    let w := frameProjection p (J • (y : Space))
    frameChart p J w = J • (y : Space) ∧ frameChartPlanarNorm w ≤ r := by
  intro w
  have hd := dist_sphereDilation hJ y p
  have hshort : J * dist y p ≤ r := by
    rw [mul_comm]
    exact (le_div_iff₀ hJ).mp hy
  have hhem := mem_frameChartHemisphere_of_dist_lt hJ p (sphereDilation hJ y)
    (hd ▸ hshort.trans_lt hr)
  have hframe : frameChart p J w = J • (y : Space) := frameChart_frameProjection hhem
  refine ⟨hframe, ?_⟩
  have h := frameChart_planarNorm_le_chord p J w
  rw [hframe, ← dist_eq_norm] at h
  exact h.trans (hd.trans_le hshort)

private theorem inward_chart_round_eq_at_core {a J B C : ℝ}
    (G : InwardSmoothBackground a) (p : UnitSphere)
    (hB : 0 < B) (hBC : B < C) (hCJ : C < J) (t : Ici a) (w : ℝ × ℝ)
    (hw : frameChartPlanarNorm w < B) :
    let V := inwardChartSlowPotential p J hB hBC (fun x ↦ (G.value x : ℂ))
    inwardChartRoundResidual a J V (t, w) =
      (2 : ℝ) • roundHeatDefect J (ContinuousLinearMap.id ℝ (ℝ × ℝ))
        (fun q ↦ (G.value (t, J⁻¹ • frameChart p J q) : ℂ)) w := by
  intro V
  have hV := contDiffOn_inwardChartSlowPotential p hB hBC hCJ
    (Complex.ofRealCLM.contDiff.comp_contDiffOn G.smooth)
  rw [inwardChartRoundResidual_eq_spatial (V := V) hV t.property]
  have he : (fun q ↦ V (t, q)) =ᶠ[𝓝 w] fun q ↦
      (G.value (t, J⁻¹ • frameChart p J q) : ℂ) := by
    filter_upwards [(isOpen_lt continuous_inward_frameChartPlanarNorm continuous_const).mem_nhds hw]
      with q hq
    have hb : inwardPlanarBump hB hBC !₂[q.1, q.2] = 1 :=
      (inwardPlanarBump hB hBC).one_of_mem_closedBall (by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (show frameChartPlanarNorm q < B from hq).le)
    simp only [V, inwardChartSlowPotential, hb, Complex.ofReal_one, one_mul]
  rw [roundHeatDefect, roundHeatDefect, he.fderiv_eq,
    (he.iteratedFDeriv (𝕜 := ℝ) 2).eq_of_nhds]

private theorem inward_round_jet_le_on_core {a J D r : ℝ} {R V : ProfilePoint → ℂ}
    (p y : UnitSphere) (hJ : 0 < J) (hr₀ : 0 < r) (hr : r < J)
    (hD : 1 ≤ D) (hrD : r ≤ 3 * D) (t : Ici a)
    (hy : dist y p ≤ r / J) (j : ℕ)
    (hR : ContDiffOn ℝ ∞ R (profileDomain a))
    (hV : ContDiffOn ℝ ∞ V (profileDomain a))
    (he : ∀ (u : Ici a) (x : UnitSphere), dist x p ≤ r / J →
      let q := frameProjection p (J • (x : Space))
      R (u, q) = inwardChartRoundResidual a J V (u, q))
    {B : ℝ}
    (hB : ∀ i ≤ j + 2, ‖iteratedFDerivWithin ℝ i V (profileDomain a)
      (t, frameProjection p (J • (y : Space)))‖ ≤ B) :
    ‖iteratedFDerivWithin ℝ j R (profileDomain a)
      (t, frameProjection p (J • (y : Space)))‖ ≤
      (2 * (2 : ℝ) ^ j * (9 * 2 ^ j + 6)) * B * D ^ 2 / (4 * J ^ 2) := by
  let w := frameProjection p (J • (y : Space))
  let z : ProfilePoint := (t, w)
  have hz : z ∈ profileDomain a := ⟨t.property, mem_univ _⟩
  obtain ⟨hlift, hw⟩ := inward_frame_core hJ hr p y hy
  let ρ := max (frameChartPlanarNorm w) (r / 2)
  have hρ₀ : 0 < ρ := (half_pos hr₀).trans_le (le_max_right _ _)
  have hρ : ρ ≤ r := max_le hw (by linarith only [hr₀])
  let U := Ici a ×ˢ {q : ℝ × ℝ | frameChartPlanarNorm q ≤ ρ}
  have hUsub : U ⊆ profileDomain a := fun _ h ↦ ⟨h.1, mem_univ _⟩
  have hU : UniqueDiffOn ℝ U :=
    UniqueDiffOn.prod (uniqueDiffOn_Ici a) (uniqueDiffOn_inward_planar_closedDisk hρ₀)
  have hzU : z ∈ U := by
    refine ⟨t.property, ?_⟩
    change frameChartPlanarNorm w ≤ ρ
    exact le_max_left _ _
  have hQ : ContDiffOn ℝ ∞ (inwardChartRoundResidual a J V) (profileDomain a) := by
    let s := profileDomain a
    have hs := uniqueDiffOn_profile_domain a
    have hA := (contDiffOn_infty_iff_fderivWithin hs).mp hV |>.2
    have hH := (contDiffOn_infty_iff_fderivWithin hs).mp hA |>.2
    have hL : ContDiffOn ℝ ∞ (fun x : ProfilePoint ↦ ((0 : ℝ), x.2)) s :=
      (contDiff_const.prodMk contDiff_snd).contDiffOn
    exact (((hH.clm_apply hL).clm_apply hL).add
      ((hA.clm_apply hL).const_smul (2 : ℝ))).const_smul _
  have heq : EqOn R (inwardChartRoundResidual a J V) U := by
    intro q hq
    have hqρ : frameChartPlanarNorm q.2 ≤ ρ := hq.2
    have hqJ := (hqρ.trans hρ).trans hr.le
    have hchord : ‖frameChart p J q.2 - J • (p : Space)‖ ≤ r := by
      rcases le_max_iff.mp hqρ with hqw | hqr
      · refine (inward_chart_chord_mono p hJ hqw (hw.trans hr.le)).trans ?_
        rw [hlift, ← smul_sub, norm_smul, Real.norm_of_nonneg hJ.le, ← dist_eq_norm, mul_comm]
        exact (le_div_iff₀ hJ).mp hy
      · have hsqrt : Real.sqrt 2 ≤ 2 := by
          rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num
        calc
          _ ≤ Real.sqrt 2 * frameChartPlanarNorm q.2 := norm_frameChart_sub_center_le p hqJ
          _ ≤ 2 * (r / 2) :=
            mul_le_mul hsqrt hqr (norm_nonneg _) (by norm_num)
          _ = r := by ring
    let x := sphereNormalize (frameChart p J q.2)
    have hx := coe_sphereNormalize_frameChart p hJ hqJ
    have hxlift : J • (x : Space) = frameChart p J q.2 := by
      rw [hx, smul_inv_smul₀ hJ.ne']
    have hxdist : dist x p ≤ r / J := by
      apply (le_div_iff₀ hJ).mpr
      change dist (x : Space) (p : Space) * J ≤ r
      rw [mul_comm, dist_eq_norm, ← Real.norm_of_nonneg hJ.le, ← norm_smul, smul_sub, hxlift]
      exact hchord
    have h := he ⟨q.1, hq.1⟩ x hxdist
    rw [hxlift, frameProjection_frameChart] at h
    exact h
  have hjet : iteratedFDerivWithin ℝ j R (profileDomain a) z =
      iteratedFDerivWithin ℝ j (inwardChartRoundResidual a J V) (profileDomain a) z := by
    calc
      _ = iteratedFDerivWithin ℝ j R U z :=
        (iteratedFDerivWithin_subset hUsub hU (uniqueDiffOn_profile_domain a)
          (hR.of_le (by simp)) hzU).symm
      _ = iteratedFDerivWithin ℝ j (inwardChartRoundResidual a J V) U z :=
        iteratedFDerivWithin_congr heq hzU j
      _ = _ := iteratedFDerivWithin_subset hUsub hU (uniqueDiffOn_profile_domain a)
        (hQ.of_le (by simp)) hzU
  change ‖iteratedFDerivWithin ℝ j R (profileDomain a) z‖ ≤ _
  rw [hjet]
  exact norm_iteratedFDerivWithin_inwardChartRoundResidual_le hz hV hD
    ((inward_planar_norm_le w).trans (hw.trans hrD)) hB

namespace InwardSequenceStage

open SlowProfile

variable {ι : Type*} {a aStar : ℝ} {J D d D₁ : ι → ℝ} {N Λ : ℕ}
variable (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))
variable {hN₀ : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ} {ℓ : ℝ}
variable {p : ∀ u k, InitialProfile a (incidentLabels hN₀ hΛ) ((P u).envelope k)}
variable {M : ℕ} {S : ℕ → InwardSequenceStage a (fun u ↦ (P u).count)}

local notation "A" => incidentLabels hN₀ hΛ
local notation "O" => inwardProfileOperators a (IncidentLabels.P A) (IncidentLabels.d A) Λ
local notation "Gb" => radialPotentialCoeff a c ℓ

/-- The actual joint residual at every completed coefficient has the
inverse-square metric factor, with a quadratic loss in chart radius.
All fixed slow derivatives are controlled on the closed chart core.
Time derivatives are taken within the slab down to its initial slice. -/
theorem History.exists_norm_joint_residual_jet_le_round_scale
    (hist : History P D₁ hN₀ hΛ p c ℓ M S)
    (ha : 0 ≤ a) (hc : c 0 = 1)
    (hrec : ∀ j : ℕ, 0 < j →
      (j : ℝ) * radialStationaryLogCoeff c j = c j - (if j = 1 then 2 else 0))
    (hforcing : ∀ u k,
      resonantModes (IncidentLabels.P A) (IncidentLabels.d A) Λ
        (firstInwardForcing (IncidentLabels.P A) (IncidentLabels.d A) Λ (p u k).F0 (p u k).qIn) = 0)
    (hquarter : ∀ u k (j : AngularIndex N), ∀ t ∈ Ici a, ∀ y,
      |angularTemporal N j * incidentAmplitude N Λ ((P u).envelope k) y *
        burgIntegral (angularDamping N Λ j) t| ≤ 1 / 4)
    (hD : ∀ u, 1 ≤ D u) (hJ : ∀ u, 12 * D u ≤ J u)
    (H₀ : ι → InwardSmoothBackground a)
    (hinit :
      let V := fun u k (_ : ℕ) ↦ (H₀ u).chart ((P u).centers k)
        (P u).chart_pos (P u).chart_lt (P u).chart_inside
      let F := fun u k ↦ (p u k).firstInwardInput
      let R := fun u k ↦ inwardResonantKnownResidual A ℓ 2 (F u k) (V u k) Gb
      ∃ hR : ∀ u k, RapidProfile a univ (R u k).representative,
        let G := fun u k ↦ inwardResonantSuccessor (IncidentLabels.P A) (IncidentLabels.d A) Λ
          (IncidentLabels.P_pos A) (IncidentLabels.d_pos A) ℓ 2
          (inwardAxialPotentialUpdate (IncidentLabels.P A) (IncidentLabels.d A) Λ 2
            (F u k) (V u k) Gb) (V u k) Gb
          (IncidentLabels.incidentTransportVelocity hN₀ hΛ ((P u).envelope_smooth k)
            ((P u).envelope_compact k) (hquarter u k) ha (hR u k))
        S 0 = initial P p (fun u k ↦ G u k 1) (fun u k ↦ G u k 2) H₀)
    (hfirst : ∀ u, SolvesInwardSphericalHeat (J u)
      (globalFirstHeatSource N Λ (P u).centers (P u).envelope (P u).radius_ge_one (hD u)) (H₀ u))
    (hdiag : ∀ u k (s : ℝ), a < s → ∀ w,
      incidentHeatSource N Λ ((P u).envelope k) s w 0 =
        slowIncidentSource Finset.univ (fun _ ↦ incidentAmplitude N Λ ((P u).envelope k))
          (incidentVelocity N Λ) (angularDamping N Λ) s w)
    {s : ℕ} (hs : s ≤ M) (j : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ n ≤ s, ∀ (u : ι) (k : Fin (P u).count)
      (t : Ici a) (y : UnitSphere), dist y ((P u).centers k) ≤ 3 * D u / J u →
      let V := fun m ↦ ((S s).slow u m).chart ((P u).centers k)
        (P u).chart_pos (P u).chart_lt (P u).chart_inside
      let R := profileResidualCoeff O (kappa a) (ell a ℓ) (n + 2) ((S s).fast u k) V Gb
      ‖iteratedFDerivWithin ℝ j (fun z ↦ R.representative z 0) (profileDomain a)
        (t, frameProjection ((P u).centers k) (J u • (y : Space)))‖ ≤
        C * (D₁ u ^ (8 * n + 2) * D u ^ 2) / (4 * J u ^ 2) := by
  obtain ⟨B, hB₀, hB⟩ := (hist.bounds s hs).slow_jets (j + 2) 0
  obtain ⟨E, hE, htransfer⟩ := exists_jetSeminorm_inwardChartSlowPotential_le
  let C := ∑ i ∈ Finset.range (j + 3), E i
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ hE i
  let K : ℝ := 2 * 2 ^ j * (9 * 2 ^ j + 6)
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨K * (C * B), by positivity, ?_⟩
  intro n hn u k t y hy V R
  let G := (S s).slow u n
  let q := (P u).centers k
  let V₀ := inwardChartSlowPotential q (J u) (P u).chart_pos (P u).chart_lt
    (fun x ↦ (G.value x : ℂ))
  have hV₀ : ContDiffOn ℝ ∞ V₀ (profileDomain a) := contDiffOn_inwardChartSlowPotential q (P u).chart_pos (P u).chart_lt
    (P u).chart_inside (Complex.ofRealCLM.contDiff.comp_contDiffOn G.smooth)
  have hJ₀ : 0 < J u := zero_lt_one.trans_le (P u).radius_ge_one
  have hcoreJ : 3 * D u < J u := by linarith only [hD u, hJ u]
  have he (v : Ici a) (x : UnitSphere) (hx : dist x q ≤ 3 * D u / J u) :
      let w := frameProjection q (J u • (x : Space))
      R.representative (v, w) 0 = inwardChartRoundResidual a (J u) V₀ (v, w) := by
    intro w
    have hw := (inward_frame_core hJ₀ hcoreJ q x hx).2
    rw [inward_chart_round_eq_at_core G q (P u).chart_pos (P u).chart_lt (P u).chart_inside v w
      (hw.trans_lt (by linarith only [hD u]))]
    rw [R.representative_apply ⟨(v, w), v.property, mem_univ _⟩ 0]
    exact hist.residual_joint_eq_round_correction P ha hc hrec hforcing hquarter hD hJ
      H₀ hinit hfirst hdiag hn hs u k v x hx
  have hjets (i : ℕ) (hi : i ≤ j + 2) :
      ‖iteratedFDerivWithin ℝ i V₀ (profileDomain a)
        (t, frameProjection q (J u • (y : Space)))‖ ≤ C * (B * D₁ u ^ (8 * n + 2)) := by
    let z : profileDomain a := ⟨(t, frameProjection q (J u • (y : Space))), t.property, mem_univ _⟩
    have hd₁ : 0 ≤ D₁ u ^ (8 * n + 2) := by
      rw [show 8 * n + 2 = 2 * (4 * n + 1) by omega, pow_mul]
      exact pow_nonneg (sq_nonneg _) _
    have h := htransfer (hD u) (hJ u) q G.smooth (fun _ _ _ ↦ rfl)
      (fun _ ↦ B * D₁ u ^ (8 * n + 2)) (fun _ _ ↦ mul_nonneg hB₀ hd₁) i 0
      (fun m w hm t ht x ↦ by
        simpa only [pow_zero, div_one] using hB u n hn m w (hm.trans hi) t ht x) z
    change (zeroMode V₀ hV₀).jetSeminorm i 0 z ≤ _ at h
    rw [jetSeminorm_zeroMode_eq_norm_iteratedFDerivWithin] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun i _ ↦ hE i) (Finset.mem_range.mpr (by omega)))
      (mul_nonneg hB₀ hd₁))
  exact (inward_round_jet_le_on_core q y hJ₀ (by positivity [hD u]) hcoreJ (hD u) le_rfl
    t hy j (R.locallyRapid_representative.contDiffOn 0) hV₀ he hjets).trans_eq
    (by dsimp only [K]; ring)

/-- The polynomial loss from the order-`n` heat coefficient and the
square of the packet radius is absorbed by the rounded inverse-square
sphere radius, uniformly for `n ≤ s`. -/
theorem exists_inward_round_scale_le_pow {ℓ : ℝ} (hℓ : 0 < ℓ) (s m : ℕ) :
    ∃ η > (0 : ℝ), ∀ ε ∈ Ioo (0 : ℝ) η, ∀ α : ℝ, 0 < α →
      |1 / α - ε ^ 2 * ℓ * Real.exp (1 / ε)| ≤ 1 / 2 → ∀ n ≤ s,
      (ε ^ (-(1 / 128 : ℝ))) ^ (8 * n + 2) * (ε ^ (-(1 / 256 : ℝ))) ^ (2 : ℕ) /
        (4 * nullSphereRadius (α * (ε ^ 2 * ℓ)) ^ 2) ≤ ε ^ m := by
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ε < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  have hscale := eventually_inv_four_mul_nullSphereRadius_sq_le_pow hℓ (m + s + 1)
  obtain ⟨η, hη, hbound⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp (hsmall.and hscale)
  refine ⟨η, hη, ?_⟩
  intro ε hε α hα hround n hn
  have h := hbound hε
  have hε₀ : 0 < ε := hε.1
  have hcost : ((n : ℝ) / 16 + 3 / 128) ≤ (s : ℝ) + 1 := by
    have hns : (n : ℝ) ≤ (s : ℝ) := by exact_mod_cast hn
    linarith only [hns, Nat.cast_nonneg (α := ℝ) s]
  let J := nullSphereRadius (α * (ε ^ 2 * ℓ))
  let W := (ε ^ (-(1 / 128 : ℝ))) ^ (8 * n + 2) * (ε ^ (-(1 / 256 : ℝ))) ^ (2 : ℕ)
  have hW : W = ε ^ (-((n : ℝ) / 16 + 3 / 128)) := by
    dsimp only [W]
    rw [← Real.rpow_natCast _ (8 * n + 2), ← Real.rpow_mul hε₀.le,
      ← Real.rpow_natCast _ 2, ← Real.rpow_mul hε₀.le, ← Real.rpow_add hε₀]
    congr 1
    push_cast
    ring
  change W / (4 * J ^ 2) ≤ ε ^ m
  calc
    _ = W * (1 / (4 * J ^ 2)) := by rw [mul_one_div]
    _ ≤ ε ^ (-((n : ℝ) / 16 + 3 / 128)) * ε ^ (m + s + 1) := by
      rw [hW]
      exact mul_le_mul_of_nonneg_left (h.2 α hα hround) (Real.rpow_nonneg hε₀.le _)
    _ ≤ ε ^ m := by
      rw [← Real.rpow_natCast _ (m + s + 1), ← Real.rpow_add hε₀, ← Real.rpow_natCast _ m]
      apply Real.rpow_le_rpow_of_exponent_ge hε₀ h.1.le
      push_cast
      linarith only [hcost]

/-- For every prescribed power of epsilon and every fixed joint slow jet, the actual inward joint
residual on the packet cores has that bound at the rounded radius and paper chart and heat scales.
The constant and smallness threshold are uniform over the family and completed orders. The estimate
includes the initial time with within derivatives. -/
theorem History.exists_norm_joint_residual_jet_le_pow
    (hist : History P D₁ hN₀ hΛ p c ℓ M S)
    (ha : 0 ≤ a) (hc : c 0 = 1)
    (hrec : ∀ j : ℕ, 0 < j →
      (j : ℝ) * radialStationaryLogCoeff c j = c j - (if j = 1 then 2 else 0))
    (hforcing : ∀ u k,
      resonantModes (IncidentLabels.P A) (IncidentLabels.d A) Λ
        (firstInwardForcing (IncidentLabels.P A) (IncidentLabels.d A) Λ (p u k).F0 (p u k).qIn) = 0)
    (hquarter : ∀ u k (j : AngularIndex N), ∀ t ∈ Ici a, ∀ y,
      |angularTemporal N j * incidentAmplitude N Λ ((P u).envelope k) y *
        burgIntegral (angularDamping N Λ j) t| ≤ 1 / 4)
    (hD : ∀ u, 1 ≤ D u) (hJ : ∀ u, 12 * D u ≤ J u)
    (H₀ : ι → InwardSmoothBackground a)
    (hinit :
      let V := fun u k (_ : ℕ) ↦ (H₀ u).chart ((P u).centers k)
        (P u).chart_pos (P u).chart_lt (P u).chart_inside
      let F := fun u k ↦ (p u k).firstInwardInput
      let R := fun u k ↦ inwardResonantKnownResidual A ℓ 2 (F u k) (V u k) Gb
      ∃ hR : ∀ u k, RapidProfile a univ (R u k).representative,
        let G := fun u k ↦ inwardResonantSuccessor (IncidentLabels.P A) (IncidentLabels.d A) Λ
          (IncidentLabels.P_pos A) (IncidentLabels.d_pos A) ℓ 2
          (inwardAxialPotentialUpdate (IncidentLabels.P A) (IncidentLabels.d A) Λ 2
            (F u k) (V u k) Gb) (V u k) Gb
          (IncidentLabels.incidentTransportVelocity hN₀ hΛ ((P u).envelope_smooth k)
            ((P u).envelope_compact k) (hquarter u k) ha (hR u k))
        S 0 = initial P p (fun u k ↦ G u k 1) (fun u k ↦ G u k 2) H₀)
    (hfirst : ∀ u, SolvesInwardSphericalHeat (J u)
      (globalFirstHeatSource N Λ (P u).centers (P u).envelope (P u).radius_ge_one (hD u)) (H₀ u))
    (hdiag : ∀ u k (s : ℝ), a < s → ∀ w,
      incidentHeatSource N Λ ((P u).envelope k) s w 0 =
        slowIncidentSource Finset.univ (fun _ ↦ incidentAmplitude N Λ ((P u).envelope k))
          (incidentVelocity N Λ) (angularDamping N Λ) s w)
    {ε α : ι → ℝ} (hℓ : 0 < ℓ)
    (hsmallChart : ∀ u, D u = ε u ^ (-(1 / 256 : ℝ)))
    (hheatScale : ∀ u, D₁ u = ε u ^ (-(1 / 128 : ℝ)))
    (hradius : ∀ u, J u = nullSphereRadius (α u * (ε u ^ 2 * ℓ)))
    {s : ℕ} (hs : s ≤ M) (j m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∃ η > (0 : ℝ), ∀ n ≤ s, ∀ (u : ι),
      ε u ∈ Ioo 0 η → 0 < α u →
      |1 / α u - ε u ^ 2 * ℓ * Real.exp (1 / ε u)| ≤ 1 / 2 →
      ∀ (k : Fin (P u).count) (t : Ici a) (y : UnitSphere),
        dist y ((P u).centers k) ≤ 3 * D u / J u →
      let V := fun l ↦ ((S s).slow u l).chart ((P u).centers k)
        (P u).chart_pos (P u).chart_lt (P u).chart_inside
      let R := profileResidualCoeff O (kappa a) (ell a ℓ) (n + 2) ((S s).fast u k) V Gb
      ‖iteratedFDerivWithin ℝ j (fun z ↦ R.representative z 0) (profileDomain a)
        (t, frameProjection ((P u).centers k) (J u • (y : Space)))‖ ≤ C * ε u ^ m := by
  obtain ⟨C, hC, hbound⟩ := hist.exists_norm_joint_residual_jet_le_round_scale P
    ha hc hrec hforcing hquarter hD hJ H₀ hinit hfirst hdiag hs j
  obtain ⟨η, hη, hscale⟩ := exists_inward_round_scale_le_pow hℓ s m
  refine ⟨C, hC, η, hη, fun n hn u hε hα hround k t y hy ↦ ?_⟩
  refine (hbound n hn u k t y hy).trans ?_
  rw [mul_div_assoc, hsmallChart u, hheatScale u, hradius u]
  exact mul_le_mul_of_nonneg_left (hscale (ε u) hε (α u) hα hround n hn) hC

end InwardSequenceStage

end

end NLW
