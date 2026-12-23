module

public import NLW.Acoustic.ScaledModelEstimate
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The scaled equation reads a graph on the unit sphere only

Section 3.1, (3.5), and Section 6.2, (6.3). The graph is a function of the phase variable, the null
height and a direction. In the formalization the direction is a point of the ambient space, and the
equation is evaluated at unit vectors with tangential derivatives. Two extensions with two
derivatives of the same graph off the unit sphere have the same jet. Where the denominators of the
equation do not vanish, they give the same value of it.

The results summarized here hold under the hypotheses of `scaledAcousticGraphRhs_congr_sphere`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff InnerProductSpace Topology

namespace NLW

local notation "Chart" => ℝ × ℝ × Space

/-- First and second derivatives along the cylinder over the unit sphere of a
function which vanishes there. -/
private theorem damping_cylinder_derivatives {W : Chart → ℝ} {a κ : ℝ} {y : UnitSphere}
    (hW : ContDiffAt ℝ 2 W (a, κ, (y : Space)))
    (h0 : ∀ᶠ q : Chart in 𝓝 (a, κ, (y : Space)), ‖q.2.2‖ = 1 → W q = 0) {e : Space}
    (he : ‖e‖ = 1) (hye : ⟪(y : Space), e⟫_ℝ = 0) (s k l : ℝ) :
    let p : Chart := (a, κ, (y : Space))
    let u : Chart := (s, k, l • e)
    fderiv ℝ W p u = 0 ∧
      fderiv ℝ (fderiv ℝ W) p u u = l ^ 2 * fderiv ℝ W p (0, 0, (y : Space)) := by
  intro p u
  let c (r : ℝ) : Chart := (a + r * s, κ + r * k,
    Real.cos (l * r) • (y : Space) + Real.sin (l * r) • e)
  let c' (r : ℝ) : Chart := (s, k, (-(Real.sin (l * r) * l)) • (y : Space) +
    (Real.cos (l * r) * l) • e)
  have hc0 : c 0 = p := by simp [c, p]
  have hc'0 : c' 0 = u := by simp [c', u]
  have hy : ‖(y : Space)‖ = 1 := mem_sphere_zero_iff_norm.mp y.property
  have hlin (r : ℝ) : HasDerivAt (fun r : ℝ ↦ l * r) l r := by
    simpa using (hasDerivAt_id r).const_mul l
  have hc (r : ℝ) : HasDerivAt c (c' r) r := by
    have h₁ : HasDerivAt (fun r : ℝ ↦ a + r * s) s r := by
      simpa using ((hasDerivAt_id r).mul_const s).const_add a
    have h₂ : HasDerivAt (fun r : ℝ ↦ κ + r * k) k r := by
      simpa using ((hasDerivAt_id r).mul_const k).const_add κ
    have h₃ := ((hlin r).cos.smul_const (y : Space)).add ((hlin r).sin.smul_const e)
    rw [neg_mul] at h₃
    exact h₁.prodMk (h₂.prodMk h₃)
  have hc₂ : HasDerivAt c' ((0, 0, (-(l ^ 2)) • (y : Space)) : Chart) 0 := by
    have h₃ := ((((hlin 0).sin.mul_const l).neg).smul_const (y : Space)).add
      (((hlin 0).cos.mul_const l).smul_const e)
    have he : -(Real.cos (l * 0) * l * l) • (y : Space) + (-Real.sin (l * 0) * l * l) • e =
        (-(l ^ 2)) • (y : Space) := by
      simp [pow_two]
    rw [he] at h₃
    exact (hasDerivAt_const (0 : ℝ) s).prodMk ((hasDerivAt_const (0 : ℝ) k).prodMk h₃)
  have hn (r : ℝ) : ‖(c r).2.2‖ = 1 := by
    have h := norm_add_sq_real (Real.cos (l * r) • (y : Space)) (Real.sin (l * r) • e)
    rw [real_inner_smul_left, real_inner_smul_right, hye, norm_smul, norm_smul, hy, he] at h
    have h₁ : ‖(c r).2.2‖ ^ 2 = 1 := by
      change ‖Real.cos (l * r) • (y : Space) + Real.sin (l * r) • e‖ ^ 2 = 1
      rw [h]
      simp only [mul_zero, add_zero, mul_one, Real.norm_eq_abs, sq_abs]
      exact Real.cos_sq_add_sin_sq _
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h₁
  have hct : Tendsto c (𝓝 0) (𝓝 p) := hc0 ▸ (hc 0).continuousAt
  have hW₁ : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ W q :=
    ((hW.eventually (by simp)).mono fun q hq ↦ hq.differentiableAt (by simp))
  have hz : (fun r ↦ W (c r)) =ᶠ[𝓝 0] fun _ ↦ 0 := by
    filter_upwards [hct.eventually h0] with r hr
    exact hr (hn r)
  have hd : ∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt (fun r ↦ W (c r)) (fderiv ℝ W (c r) (c' r)) r := by
    filter_upwards [hct.eventually hW₁] with r hr
    exact hr.hasFDerivAt.comp_hasDerivAt r (hc r)
  have hd0 : (fun r ↦ fderiv ℝ W (c r) (c' r)) =ᶠ[𝓝 0] fun _ ↦ 0 := by
    filter_upwards [hd, hz.eventually_nhds] with r hr hr'
    have hr'' : (fun r ↦ W (c r)) =ᶠ[𝓝 r] fun _ ↦ 0 := hr'
    exact hr.unique ((hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq hr'')
  refine ⟨by simpa only [hc0, hc'0] using hd0.self_of_nhds, ?_⟩
  have hK : HasFDerivAt (fderiv ℝ W) (fderiv ℝ (fderiv ℝ W) p) (c 0) := by
    rw [hc0]
    exact (hW.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp) |>.hasFDerivAt
  have h₂ := (hK.comp_hasDerivAt 0 (hc 0)).clm_apply hc₂
  have h₃ := h₂.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hd0)
  simp only [Function.comp_apply, hc0, hc'0] at h₃
  have h₄ : ((0, 0, (-(l ^ 2)) • (y : Space)) : Chart) = (-(l ^ 2)) • (0, 0, (y : Space)) := by
    simp
  rw [h₄, map_smul, smul_eq_mul] at h₃
  linarith only [h₃]

/-- Two graphs which agree on the cylinder over the unit sphere have the same
jet there. -/
theorem scaledAcousticGraphJet_congr_sphere {J a κ : ℝ} {y : UnitSphere} {G₁ G₂ : Chart → ℝ}
    (h₁ : ContDiffAt ℝ 2 G₁ (a, κ, (y : Space))) (h₂ : ContDiffAt ℝ 2 G₂ (a, κ, (y : Space)))
    (h : ∀ᶠ q : Chart in 𝓝 (a, κ, (y : Space)), ‖q.2.2‖ = 1 → G₁ q = G₂ q)
    (e : OrthonormalBasis (Fin 3) ℝ Space) (he : e 0 = (y : Space)) :
    scaledAcousticGraphJet J G₁ a κ y e = scaledAcousticGraphJet J G₂ a κ y e := by
  let p : Chart := (a, κ, (y : Space))
  let W : Chart → ℝ := fun q ↦ G₁ q - G₂ q
  have hW : ContDiffAt ℝ 2 W p := h₁.sub h₂
  have h0 : ∀ᶠ q : Chart in 𝓝 p, ‖q.2.2‖ = 1 → W q = 0 := by
    filter_upwards [h] with q hq hn
    exact sub_eq_zero.mpr (hq hn)
  let D := fderiv ℝ W p
  let K := fderiv ℝ (fderiv ℝ W) p
  have hD : fderiv ℝ G₁ p = fderiv ℝ G₂ p + D := by
    have := fderiv_sub (h₁.differentiableAt (by simp)) (h₂.differentiableAt (by simp))
    change fderiv ℝ W p = _ at this
    rw [show D = _ from this, add_sub_cancel]
  have hK : fderiv ℝ (fderiv ℝ G₁) p = fderiv ℝ (fderiv ℝ G₂) p + K := by
    have d₁ := (h₁.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    have d₂ := (h₂.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    have hev : fderiv ℝ W =ᶠ[𝓝 p] fun q ↦ fderiv ℝ G₁ q - fderiv ℝ G₂ q := by
      filter_upwards [h₁.eventually (by simp), h₂.eventually (by simp)] with q q₁ q₂
      exact fderiv_sub (q₁.differentiableAt (by simp)) (q₂.differentiableAt (by simp))
    have h₃ : K = fderiv ℝ (fderiv ℝ G₁) p - fderiv ℝ (fderiv ℝ G₂) p :=
      hev.fderiv_eq.trans (fderiv_sub d₁ d₂)
    rw [h₃]
    abel
  have hs (u v : Chart) : K u v = K v u :=
    (hW.isSymmSndFDerivAt (by simp)).eq u v
  have hperp {i : Fin 3} (hi : i ≠ 0) : ⟪(y : Space), e i⟫_ℝ = 0 := by
    rw [← he]
    exact e.orthonormal.inner_eq_zero hi.symm
  have hunit (i : Fin 3) : ‖e i‖ = 1 := e.orthonormal.norm_eq_one i
  have key {i : Fin 3} (hi : i ≠ 0) (s k l : ℝ) : D (s, k, l • e i) = 0 ∧
      K (s, k, l • e i) (s, k, l • e i) = l ^ 2 * D (0, 0, (y : Space)) :=
    damping_cylinder_derivatives hW h0 (hunit i) (hperp hi) s k l
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have d₁ : D (0, 1, 0) = 0 := by simpa using (key h10 0 1 0).1
  have d₂ : D (1, 0, 0) = 0 := by simpa using (key h10 1 0 0).1
  have dv {i : Fin 3} (hi : i ≠ 0) : D (0, 0, e i) = 0 := by simpa using (key hi 0 0 1).1
  have kκ : K (0, 1, 0) (0, 1, 0) = 0 := by simpa using (key h10 0 1 0).2
  have ka : K (1, 0, 0) (1, 0, 0) = 0 := by simpa using (key h10 1 0 0).2
  have kv {i : Fin 3} (hi : i ≠ 0) : K (0, 0, e i) (0, 0, e i) = D (0, 0, (y : Space)) := by
    simpa using (key hi 0 0 1).2
  have polar {u v w : Chart} (hw : w = u + v) : K w w = K u u + 2 * K u v + K v v := by
    have h₁ : K (u + v) (u + v) = K u u + K u v + (K v u + K v v) := by
      rw [map_add K u v]
      change K u (u + v) + K v (u + v) = _
      rw [map_add, map_add]
    rw [hw, h₁, hs v u]
    ring
  have kaκ : K (1, 0, 0) (0, 1, 0) = 0 := by
    have h := polar (u := (1, 0, 0)) (v := (0, 1, 0)) (w := (1, 1, 0)) (by simp)
    have h' : K (1, 1, 0) (1, 1, 0) = 0 := by simpa using (key h10 1 1 0).2
    linarith only [h, h', ka, kκ]
  have kκv {i : Fin 3} (hi : i ≠ 0) : K (0, 1, 0) (0, 0, e i) = 0 := by
    have h := polar (u := (0, 1, 0)) (v := (0, 0, e i)) (w := (0, 1, e i)) (by simp)
    have h' : K (0, 1, e i) (0, 1, e i) = D (0, 0, (y : Space)) := by simpa using (key hi 0 1 1).2
    linarith only [h, h', kκ, kv hi]
  have kav {i : Fin 3} (hi : i ≠ 0) : K (1, 0, 0) (0, 0, e i) = 0 := by
    have h := polar (u := (1, 0, 0)) (v := (0, 0, e i)) (w := (1, 0, e i)) (by simp)
    have h' : K (1, 0, e i) (1, 0, e i) = D (0, 0, (y : Space)) := by simpa using (key hi 1 0 1).2
    linarith only [h, h', ka, kv hi]
  have k12 : K (0, 0, e 1) (0, 0, e 2) = 0 := by
    have h := polar (u := (0, 0, e 1)) (v := (0, 0, e 2)) (w := (0, 0, e 1 + e 2)) (by simp)
    have h12 : ⟪e 1, e 2⟫_ℝ = 0 := e.orthonormal.inner_eq_zero (by decide)
    let f : Space := (√2)⁻¹ • (e 1 + e 2)
    have hs2 : √2 ≠ 0 := by simp
    have hn : ‖e 1 + e 2‖ = √2 := by
      have hh := norm_add_sq_real (e 1) (e 2)
      rw [h12, hunit, hunit] at hh
      rw [← Real.sqrt_sq (norm_nonneg (e 1 + e 2)), hh]
      norm_num
    have hf : ‖f‖ = 1 := by
      rw [norm_smul, hn, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hs2]
    have hyf : ⟪(y : Space), f⟫_ℝ = 0 := by
      rw [real_inner_smul_right, inner_add_right, hperp h10, hperp h20, add_zero, mul_zero]
    have hh := (damping_cylinder_derivatives hW h0 hf hyf 0 0 (√2)).2
    have hsf : √2 • f = e 1 + e 2 := smul_inv_smul₀ hs2 _
    rw [hsf, Real.sq_sqrt (by norm_num)] at hh
    have hh' : K (0, 0, e 1 + e 2) (0, 0, e 1 + e 2) = 2 * D (0, 0, (y : Space)) := hh
    linarith only [h, hh', kv h10, kv h20]
  have h11 : ⟪e 1, e 1⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hunit, one_pow]
  have h22 : ⟪e 2, e 2⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hunit, one_pow]
  have h12 : ⟪e 1, e 2⟫_ℝ = 0 := e.orthonormal.inner_eq_zero (by decide)
  have hv10 := dv h10
  have hv20 := dv h20
  have kv1 := kv h10
  have kv2 := kv h20
  have kκ1 := kκv h10
  have kκ2 := kκv h20
  have ka1 := kav h10
  have ka2 := kav h20
  simp only [scaledAcousticGraphJet, phaseGraphRadial]
  change ScaledAcousticJet.mk (2 * fderiv ℝ G₁ p (0, 1, 0)) _ _ _ _ _ _ _ _ _ _ _ _ _ = _
  simp only [← show p = (a, κ, (y : Space)) from rfl, hD, hK, add_apply, d₁, d₂, hv10, hv20, kκ,
    ka, kaκ, kκ1, kκ2, ka1, ka2, kv1, kv2, k12, h11, h22, h12, add_zero, zero_mul, one_mul,
    sub_zero, add_sub_add_right_eq_sub]

/-- Two graphs which agree on the cylinder over the unit sphere give the same
value of the scaled equation there, if `chartDenom` and `phaseGraphSlope` do not
vanish. -/
theorem scaledAcousticGraphRhs_congr_sphere {α L δ a κ : ℝ} {y : UnitSphere} {G₁ G₂ : Chart → ℝ}
    (h₁ : ContDiffAt ℝ 2 G₁ (a, κ, (y : Space))) (h₂ : ContDiffAt ℝ 2 G₂ (a, κ, (y : Space)))
    (h : ∀ᶠ q : Chart in 𝓝 (a, κ, (y : Space)), ‖q.2.2‖ = 1 → G₁ q = G₂ q)
    (e : OrthonormalBasis (Fin 3) ℝ Space) (he : e 0 = (y : Space))
    (hd : ScaledAcousticJet.chartDenom α L κ ≠ 0)
    (hw : phaseGraphSlope α G₁ (a, κ, (y : Space)) ≠ 0) :
    scaledAcousticGraphRhs α L δ G₁ a κ y = scaledAcousticGraphRhs α L δ G₂ a κ y := by
  have hj := scaledAcousticGraphJet_congr_sphere (J := nullSphereRadius (α * L)) h₁ h₂ h e he
  have hw₂ : phaseGraphSlope α G₂ (a, κ, (y : Space)) ≠ 0 := by
    have hGa := congrArg ScaledAcousticJet.Ga hj
    change fderiv ℝ G₁ (a, κ, (y : Space)) (1, 0, 0) =
      fderiv ℝ G₂ (a, κ, (y : Space)) (1, 0, 0) at hGa
    change 1 + α * fderiv ℝ G₁ (a, κ, (y : Space)) (1, 0) ≠ 0 at hw
    change 1 + α * fderiv ℝ G₂ (a, κ, (y : Space)) (1, 0) ≠ 0
    rw [show ((1, 0) : Chart) = (1, 0, 0) from rfl] at hw ⊢
    rwa [← hGa]
  rw [← scaledAcousticGraphJet_scaledRhs_eq he h₁ hd hw,
    ← scaledAcousticGraphJet_scaledRhs_eq he h₂ hd hw₂, hj]

end NLW
