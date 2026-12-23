module

public import NLW.Acoustic.PhaseGraphMetric
public import NLW.Acoustic.GraphHamiltonian
public import NLW.Scalar.RayMomentum
public import NLW.Scalar.RayRate
public import NLW.Scalar.RayTangency
public import NLW.Scalar.ResolvedGrowth
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Controlled rays in the outer null chart

The graph is written in the spatial coordinate `r = 2(a - σ₀) = -2αG`.
Angular covectors are raised in the round metric and are represented in a
parallel frame. The physical angular momentum is `√α • η`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology RealInnerProductSpace BigOperators

namespace NLW

/-- The outer coefficients `(b,U,C)` at a point of the phase graph. -/
@[expose] noncomputable def outerGraphCoefficients (α L : ℝ)
    (G : ℝ × ℝ × Space → ℝ) (a κ : ℝ) (ang : UnitSphere) : ℝ × Space × ℝ :=
  let p := (a, κ, (ang : Space))
  let w := phaseGraphSlope α G p
  let R := phaseGraphRadial G p
  let H := phaseGraphMetricNumerator α L G a κ ang
  let bJ := nullAngularCoefficient (α * L) κ
  (2 - 2 * w * R / H,
    (w * bJ / H) • phaseGraphAngularGradient (nullSphereRadius (α * L)) G a κ ang,
    bJ * w ^ 2 / H)

/-- The null radial coordinate on a phase graph is `-2αG`. -/
theorem outer_graph_radial_eq {α a σ G : ℝ} (hgraph : a + α * G = σ) :
    2 * (a - σ) = -2 * α * G := by linarith only [hgraph]

/-- The differential change from `(a,κ,y)` to `(a,r,y)` along a lifted ray.
The angular component uses the round gradient, at the physical sphere scale. -/
theorem outer_graph_radial_chain_rule {α Ga R a' κ' : ℝ} {g y' : Space}
    {r κ : ℝ → ℝ} {s : ℝ} {gAlong : ℝ → ℝ}
    (hgraph : r = fun t ↦ -2 * α * gAlong t)
    (hG : HasDerivAt gAlong (Ga * a' + R / 2 * κ' + ⟪g, y'⟫) s)
    (hκ : HasDerivAt κ κ' s) :
    deriv r s + α * R * deriv κ s = -2 * α * (Ga * a' + ⟪g, y'⟫) := by
  rw [hgraph, (hG.const_mul (-2 * α)).deriv, hκ.deriv]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The quadratic form obtained by subtracting the normalized spatial Lorentz
pairing from the drift square is the outer ray magnitude squared. -/
theorem outer_graph_spatial_symbol {α b C : ℝ} (U : E) (p : ℝ × E)
    (hα : 0 < α) (hC : 0 ≤ C) :
    let P := √α • p.2
    rayFiberK α b C U p ^ 2 =
      rayFiberDrift α b U p ^ 2 -
        (4 * (b - 1) * p.1 ^ 2 + 4 * p.1 * ⟪U, P⟫ - C / α * ‖P‖ ^ 2) ∧
    rayFiberDrift α b U p = 2 * p.1 - rayFiberRho α b U p := by
  dsimp only
  have hs := Real.sq_sqrt hα.le
  have hsq : 0 ≤ rayFiberRho α b U p ^ 2 + C * ‖p.2‖ ^ 2 :=
    add_nonneg (sq_nonneg _) (mul_nonneg hC (sq_nonneg _))
  constructor
  · rw [rayFiberK, Real.sq_sqrt hsq, rayFiberRho_apply, rayFiberDrift_apply,
      real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg α), mul_pow, hs]
    field_simp
    ring
  · rw [rayFiberRho_apply, rayFiberDrift_apply]
    ring

/-- Differential of the magnitude under a base variation at fixed physical
momenta in a parallel angular frame. -/
theorem hasDerivAt_outer_ray_k_fixed_momentum {α : ℝ} {b C : ℝ → ℝ} {U : ℝ → E}
    {s b' C' : ℝ} {U' : E} {p : ℝ × E}
    (hb : HasDerivAt b b' s) (hC : HasDerivAt C C' s) (hU : HasDerivAt U U' s)
    (hk : 0 < rayFiberK α (b s) (C s) (U s) p) :
    let k := rayFiberK α (b s) (C s) (U s) p
    let n := rayFiberRho α (b s) (U s) p / k
    HasDerivAt (fun t ↦ rayFiberK α (b t) (C t) (U t) p)
      (-n * (b' * p.1 + √α * ⟪U', p.2⟫) + C' * ‖p.2‖ ^ 2 / (2 * k)) s := by
  dsimp only
  have hρ : HasDerivAt (fun t ↦ rayFiberRho α (b t) (U t) p)
      (-(b' * p.1 + √α * ⟪U', p.2⟫)) s := by
    simp only [rayFiberRho_apply]
    have hi := hU.inner ℝ (hasDerivAt_const s p.2)
    simp only [inner_zero_right, zero_add] at hi
    refine ((((hasDerivAt_const s (2 : ℝ)).sub hb).mul_const p.1).sub
      (hi.const_mul (√α))).congr_deriv ?_
    ring
  have hsq : 0 < rayFiberRho α (b s) (U s) p ^ 2 + C s * ‖p.2‖ ^ 2 :=
    Real.sqrt_pos.mp hk
  have hd := ((hρ.pow 2).add (hC.mul_const (‖p.2‖ ^ 2))).sqrt hsq.ne'
  apply hd.congr_deriv
  simp only [rayFiberK, Nat.reduceSub, pow_one, Pi.pow_apply, Pi.add_apply]
  ring

/-- The Hamiltonian base differential gives the radial covariant force and
the scaled angular covariant force. A base variation `(dr,dy)` is evaluated
in a parallel round frame. The term `δv` is the fiber dilation. -/
theorem outer_ray_covariant_force {α δ v dr : ℝ} {dy : E}
    {b C : ℝ → ℝ} {U : ℝ → E} {s b' C' : ℝ} {U' : E} {p : ℝ × E}
    (hb : HasDerivAt b b' s) (hC : HasDerivAt C C' s) (hU : HasDerivAt U U' s)
    (hk : 0 < rayFiberK α (b s) (C s) (U s) p) :
    let k := rayFiberK α (b s) (C s) (U s) p
    let n := rayFiberRho α (b s) (U s) p / k
    (-deriv (fun t ↦ rayFiberHamiltonian α (b t) (C t) v (U t) p) s +
        δ * v * (p.1 * dr + √α * ⟪p.2, dy⟫) =
      -C' * ‖p.2‖ ^ 2 / (2 * k) +
        (n + v) * (b' * p.1 + √α * ⟪U', p.2⟫) +
        δ * v * (p.1 * dr + √α * ⟪p.2, dy⟫)) := by
  dsimp only
  have hm : HasDerivAt (fun t ↦ rayFiberDrift α (b t) (U t) p)
      (b' * p.1 + √α * ⟪U', p.2⟫) s := by
    simp only [rayFiberDrift_apply]
    have hi := hU.inner ℝ (hasDerivAt_const s p.2)
    simp only [inner_zero_right, zero_add] at hi
    exact (hb.mul_const p.1).add (hi.const_mul (√α))
  rw [show (fun t ↦ rayFiberHamiltonian α (b t) (C t) v (U t) p) =
      (fun t ↦ rayFiberK α (b t) (C t) (U t) p - v * rayFiberDrift α (b t) (U t) p)
      from rfl, ((hasDerivAt_outer_ray_k_fixed_momentum hb hC hU hk).fun_sub
        (hm.const_mul v)).deriv]
  ring


/-- The inverse phase paired with the original null covector `dσ₀` has
normalized pairing `w R / H`. -/
theorem outer_graph_pair_phase_null {α L T : ℝ} {x : Space} {G a : ℝ × ℝ × Space → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hlam : α * L < 1) (hq : 0 < T + ‖x‖) (hx : x ≠ 0)
    (ha : let z := nullPlaneCoords (α * L) T ‖x‖
      ContDiffAt ℝ 1 a (z.1, z.2, (sphereNormalize x : Space)))
    (hG : let z := nullPlaneCoords (α * L) T ‖x‖
      let y := (z.1, z.2, (sphereNormalize x : Space))
      ContDiffAt ℝ 1 G (a y, y.2))
    (hw : let z := nullPlaneCoords (α * L) T ‖x‖
      let y := (z.1, z.2, (sphereNormalize x : Space))
      phaseGraphSlope α G (a y, y.2) ≠ 0)
    (hgraph : let z := nullPlaneCoords (α * L) T ‖x‖
      ∀ᶠ y in 𝓝 (z.1, z.2, (sphereNormalize x : Space)), a y + α * G (a y, y.2) = y.1)
    :
    let z := nullPlaneCoords (α * L) T ‖x‖
    let ang := sphereNormalize x
    let p := (a (z.1, z.2, (ang : Space)), z.2, (ang : Space))
    let A := nullPullback (α * L) (phaseGraphChartProfile a Prod.fst)
    let S := nullPullback (α * L) (fun q ↦ q.1.1)
    lorentzPair A S (-T) x / phaseLorentzSquare A (-T) x =
      phaseGraphSlope α G p * phaseGraphRadial G p /
        phaseGraphMetricNumerator α L G p.1 p.2.1 ang := by
  let z := nullPlaneCoords (α * L) T ‖x‖
  let ang := sphereNormalize x
  let y : ℝ × ℝ × Space := (z.1, z.2, (ang : Space))
  let p : ℝ × ℝ × Space := (a y, y.2)
  let w := phaseGraphSlope α G p
  let R := phaseGraphRadial G p
  let H := phaseGraphMetricNumerator α L G p.1 z.2 ang
  let A := phaseGraphChartProfile a Prod.fst
  let S : (ℝ × ℝ) × Space → ℝ := fun q ↦ q.1.1
  have hd : fderiv ℝ (fun q ↦ A (q, (ang : Space))) z (0, 1) = -α * (R / 2) / w := by
    rw [fderiv_phaseGraphChartProfile_scalar_apply ha.differentiableAt_one
      (differentiableAt_fst (𝕜 := ℝ)) 0 1, fderiv_fst]
    change fderiv ℝ a y (0, 1, 0) * 1 + 1 * 0 = _
    rw [mul_one, mul_zero, add_zero,
      fderiv_phase_graph_inverse_apply ha.differentiableAt_one hG.differentiableAt_one hw hgraph]
    change (0 - α * fderiv ℝ G p (0, 1, 0)) / w = _
    unfold R phaseGraphRadial
    ring
  have hS : ContDiffAt ℝ 1 S (z, (ang : Space)) := contDiffAt_fst.comp _ contDiffAt_fst
  have hp := scaled_nullPullback_lorentzPair (F := A) (K := S) (mul_pos hα hL) hlam
    hq hx (contDiffAt_phaseGraphChartProfile ha contDiffAt_fst) hS
  have hS₁ : fderiv ℝ (fun q ↦ S (q, (ang : Space))) z (1, 0) = 1 := by
    rw [show (fun q ↦ S (q, (ang : Space))) = Prod.fst from rfl, fderiv_fst]
    rfl
  have hS₂ : fderiv ℝ (fun q ↦ S (q, (ang : Space))) z (0, 1) = 0 := by
    rw [show (fun q ↦ S (q, (ang : Space))) = Prod.fst from rfl, fderiv_fst]
    rfl
  have hSang : sphericalGradientAtRadius (nullSphereRadius (α * L))
      (fun u ↦ S (z, u)) ang = 0 := by
    unfold sphericalGradientAtRadius
    have hzero : sphericalGradientAt (fun _ : Space ↦ z.1) ang = 0 := by
      apply ext_inner_right ℝ
      intro v
      rw [inner_sphericalGradientAt, fderiv_const_apply, inner_zero_left]
      rfl
    rw [show (fun u ↦ S (z, u)) = (fun _ : Space ↦ z.1) from rfl, hzero, smul_zero]
  dsimp only at hp
  rw [hS₁, hS₂, hd, hSang, inner_zero_right, mul_zero, mul_zero, mul_zero,
    zero_add, mul_one, sub_zero, sub_zero] at hp
  have hm := (phaseGraph_lorentzSquare hα hL hlam hq hx ha
    hG.differentiableAt_one hw hgraph).1
  change phaseLorentzSquare (nullPullback (α * L) A) (-T) x =
    H / (L * (T + ‖x‖) ^ 2 * w ^ 2) at hm
  change lorentzPair (nullPullback (α * L) A) (nullPullback (α * L) S) (-T) x /
    phaseLorentzSquare (nullPullback (α * L) A) (-T) x = w * R / H
  rw [hm]
  have hw' : w ≠ 0 := hw
  field_simp [hw'] at hp
  rw [div_div_eq_mul_div]
  have hnum :
      lorentzPair (nullPullback (α * L) A) (nullPullback (α * L) S) (-T) x *
        (L * (T + ‖x‖) ^ 2 * w ^ 2) = w * R := by
    rw [← hp]
    ring
  rw [hnum]

/-- The derivative of `k + m` on the controlled field. The potentially large
spatial bracket is multiplied by `1 + v` on the negative control branch. -/
theorem outer_ray_fderiv_sum {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] {k m : RayPhase X → ℝ} {q : RayPhase X}
    (δ v : ℝ) (hk : ray_pos_homogeneous k) (hm : ray_pos_homogeneous m)
    (hkd : DifferentiableAt ℝ k q) (hmd : DifferentiableAt ℝ m q) (hpos : 0 < k q) :
    fderiv ℝ (fun p ↦ k p + m p) q (rayVelocity k m δ v q) =
      (1 + v) * rayBracket k m q - v * (rayTimeDeriv k q + rayTimeDeriv m q) +
        δ * v * (k q + m q) := by
  rw [fderiv_fun_add hkd hmd, add_apply,
    ray_fderiv_magnitude m δ v q hk hkd hpos, ray_fderiv_apply m]
  simp only [rayVelocity, inner_sub_right, inner_add_right, inner_neg_right,
    real_inner_smul_right, ray_inner_fiberGrad m q q.2.2,
    ray_fderiv_apply_fiber_eq hm hmd, rayError, rayBracket]
  rw [real_inner_comm (rayBaseGrad m q) (rayFiberGrad m q)]
  field_simp [hpos.ne']
  ring

private theorem outer_abs_increment {f : ℝ → ℝ} {s D : ℝ} (hs : 0 ≤ s)
    (hf : AbsolutelyContinuousOnInterval f 0 s)
    (hd : ∀ᵐ t ∂volume.restrict (Icc 0 s), |deriv f t| ≤ D) :
    |f s - f 0| ≤ D * s := by
  have h₁ := sub_ge_mul_of_ae_deriv_ge hs hf (hd.mono fun _ h ↦ (abs_le.mp h).1)
  have h₂ := sub_le_mul_of_ae_deriv_le hs hf (hd.mono fun _ h ↦ (abs_le.mp h).2)
  rw [sub_zero] at h₁ h₂
  exact abs_le.mpr ⟨by linarith only [h₁], h₂⟩

private theorem outer_small_ray_pointwise {k k₀ ρ m C η K Y CMax : ℝ}
    (hk : 0 < k) (hk₀ : 0 < k₀) (hK : 4 ≤ K) (hC : 0 ≤ C)
    (hCMax : C ≤ CMax) (hY : 0 ≤ Y) (hη : 0 ≤ η) (hηMax : η ≤ Y * k₀)
    (hconst : 4 * CMax * Y ^ 2 ≤ K - 4)
    (hsq : k ^ 2 = ρ ^ 2 + C * η ^ 2) (hkMax : k ≤ K * k₀)
    (hm : |m - ρ| ≤ k / (4 * K)) (hQ₁ : k₀ / 2 ≤ k + m) (hQ₂ : k + m ≤ 2 * k₀) :
    k < K * k₀ ∧ |ρ / k| ≤ 1 ∧ -1 + 1 / (4 * K) ≤ ρ / k := by
  have hKpos : 0 < K := by linarith only [hK]
  have hdiff : |m - ρ| ≤ k₀ / 4 := by
    apply hm.trans
    apply (div_le_iff₀ (by positivity : 0 < 4 * K)).2
    nlinarith only [hkMax]
  have hlo : k₀ / 4 ≤ k + ρ := by linarith only [(abs_le.mp hdiff).2, hQ₁]
  have hhi : k + ρ ≤ 3 * k₀ := by linarith only [(abs_le.mp hdiff).1, hQ₂, hk₀]
  have hρ : |ρ| ≤ k := by
    apply (sq_le_sq₀ (abs_nonneg _) hk.le).mp
    rw [sq_abs, hsq]
    exact le_add_of_nonneg_right (mul_nonneg hC (sq_nonneg _))
  have hη₂ : η ^ 2 ≤ (Y * k₀) ^ 2 :=
    (sq_le_sq₀ hη (mul_nonneg hY hk₀.le)).2 hηMax
  have hang : C * η ^ 2 ≤ (K - 4) * k₀ ^ 2 / 4 := by
    calc
      C * η ^ 2 ≤ CMax * (Y * k₀) ^ 2 :=
        mul_le_mul hCMax hη₂ (sq_nonneg _) (hC.trans hCMax)
      _ = (4 * CMax * Y ^ 2) * k₀ ^ 2 / 4 := by ring
      _ ≤ (K - 4) * k₀ ^ 2 / 4 := by gcongr
  have hminus : k - ρ ≤ (K - 4) * k₀ := by
    have ht := mul_le_mul_of_nonneg_right hlo (sub_nonneg.mpr (abs_le.mp hρ).2)
    have he : (k + ρ) * (k - ρ) = C * η ^ 2 := by nlinarith only [hsq]
    rw [he] at ht
    apply le_of_mul_le_mul_left (a := k₀ / 4) _ (by positivity)
    nlinarith only [ht, hang]
  refine ⟨by nlinarith only [hhi, hminus, hk₀, mul_nonneg (sub_nonneg.mpr hK) hk₀.le], ?_, ?_⟩
  · rw [abs_div, abs_of_pos hk, div_le_one hk]
    exact hρ
  · apply (le_div_iff₀ hk).2
    have hb : k / (4 * K) ≤ k₀ / 4 := by
      apply (div_le_iff₀ (by positivity : 0 < 4 * K)).2
      nlinarith only [hkMax]
    rw [add_mul, neg_one_mul, div_mul_eq_mul_div, one_mul]
    linarith only [hb, hlo]

/-- A positive auxiliary magnitude on a direction copy, obtained by integrating
the resolved magnitude equation with any positive initial value. -/
theorem outer_ray_positive_auxiliary {f : ℝ → ℝ} (hf : LocallyIntegrable f volume)
    {k₀ : ℝ} (hk₀ : 0 < k₀) :
    let k := fun t ↦ k₀ * Real.exp (∫ s in 0..t, f s)
    k 0 = k₀ ∧ (∀ t, 0 < k t) ∧
      (∀ a b, AbsolutelyContinuousOnInterval k a b) ∧
      ∀ᵐ t, HasDerivAt k (f t * k t) t := by
  dsimp only
  have hfi (a b : ℝ) : IntervalIntegrable f volume a b :=
    intervalIntegrable_iff.mpr ((hf.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)
  have hlocal (a b : ℝ) : IntervalIntegrable f volume (min 0 (min a b)) (max 0 (max a b)) :=
    hfi _ _
  have hdiff : ∀ᵐ t, HasDerivAt (fun u ↦ ∫ s in 0..u, f s) (f t) t := by
    exact (LocallyIntegrable.ae_hasDerivAt_integral hf).mono fun _ h ↦ h 0
  refine ⟨by simp, fun t ↦ mul_pos hk₀ (Real.exp_pos _), ?_, ?_⟩
  · intro a b
    let F : ℝ → ℝ := fun t ↦ ∫ s in 0..t, f s
    have hF : AbsolutelyContinuousOnInterval F a b := by
      let L := min 0 (min a b)
      let R := max 0 (max a b)
      have hLR : L ≤ R := (min_le_left _ _).trans (le_max_left _ _)
      have hzero : 0 ∈ uIcc L R := by
        rw [uIcc_of_le hLR]
        exact ⟨min_le_left _ _, le_max_left _ _⟩
      apply ((hlocal a b).absolutelyContinuousOnInterval_intervalIntegral hzero).mono
      rw [uIcc_of_le hLR]
      exact fun t ht ↦ ⟨(min_le_right _ _).trans ht.1, ht.2.trans (le_max_right _ _)⟩
    obtain ⟨B, hB⟩ := hF.exists_bound
    have hlip : LipschitzOnWith ⟨Real.exp B, (Real.exp_pos B).le⟩ Real.exp (Iic B) := by
      refine (convex_Iic B).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
        (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt) ?_
      intro x hx
      change ‖Real.exp x‖ ≤ Real.exp B
      rw [Real.norm_of_nonneg (Real.exp_pos x).le]
      exact Real.exp_le_exp.mpr hx
    exact (hlip.comp_absolutelyContinuousOnInterval
      (fun x hx ↦ (le_abs_self (F x)).trans (by simpa only [Real.norm_eq_abs] using hB x hx))
      hF).const_mul k₀
  · filter_upwards [hdiff] with t ht
    exact (ht.exp.const_mul k₀).congr_deriv (by ring)


/-- The small-ray stopping argument in the outer slab. `Q` is `k + m` and
`eta` is the round norm of the scaled angular momentum. The derivative bounds
are used only while inside the coefficient slab and below the low-frequency
threshold. The intermediate endpoint is the outer edge `κ = -1/8`. -/
theorem outer_small_ray_exit
    {κ r k ρ Q eta C b v R : ℝ → ℝ}
    {α A K Y CMax BQ BY D V P RMax : ℝ}
    (hα : 0 < α) (hA : 0 < A) (hK : 4 ≤ K) (hY : 0 ≤ Y) (hRMax : 0 < RMax)
    (hBQ : 0 ≤ BQ) (hBY : 0 ≤ BY)
    (hCMax : 4 * CMax * Y ^ 2 ≤ K - 4)
    (hQsmall : BQ * K * (A * α) ≤ 1 / 4)
    (hYsmall : BY * K * (A * α) / √α ≤ Y / 2)
    (hD : D ≤ 1) (hV : 2 * D + 2 * V ≤ (1 / (4 * K)) / 2)
    (hP : P * √α ≤ (1 / (4 * K)) / 4)
    (hT : 17 * (α * RMax) < 2 * (1 / (4 * K)) * (A * α))
    (hκ : Continuous κ) (hk : Continuous k)
    (hκac : ∀ s, AbsolutelyContinuousOnInterval κ 0 s)
    (hQac : ∀ s, AbsolutelyContinuousOnInterval Q 0 s)
    (hηac : ∀ s, AbsolutelyContinuousOnInterval eta 0 s)
    (hkpos : ∀ s, 0 < k s)
    (hstart : -(1 / 8) ≤ κ 0 ∧ κ 0 ≤ 2)
    (hinit : 3 / 4 * k 0 ≤ Q 0 ∧ Q 0 ≤ 3 / 2 * k 0 ∧ eta 0 ≤ Y / 2 * k 0)
    (hsmall : K * k 0 < 1 / 8)
    (hcoeff : ∀ s, κ s ∈ Icc (-(1 / 8)) 3 →
      0 ≤ C s ∧ C s ≤ CMax ∧ 0 ≤ eta s ∧
      k s ^ 2 = ρ s ^ 2 + C s * eta s ^ 2 ∧ |Q s - k s - ρ s| ≤ k s / (4 * K))
    (hODE : ∀ᵐ s, κ s ∈ Icc (-(1 / 8)) 3 → k s < 1 / 8 →
      |deriv Q s| ≤ BQ * k s ∧ |deriv eta s| ≤ BY * k s / √α ∧
      HasDerivAt r ((2 - b s) * (ρ s / k s) - v s * b s) s ∧
      |b s - 1| ≤ D ∧ |v s + 1| ≤ V ∧ 0 < R s ∧ R s ≤ RMax ∧
      |deriv r s + α * R s * deriv κ s| ≤ P * √α) :
    ∃ s ∈ Icc 0 (A * α), κ s < -(1 / 8) ∧
      ∃ t ∈ Icc 0 s, κ t = -(1 / 8) := by
  suffices hcross : ∃ s ∈ Icc 0 (A * α), κ s < -(1 / 8) by
    obtain ⟨s, hs, hbelow⟩ := hcross
    obtain ⟨t, ht, heq⟩ := intermediate_value_Icc' hs.1 hκ.continuousOn
      (show -(1 / 8 : ℝ) ∈ Icc (κ s) (κ 0) from ⟨hbelow.le, hstart.1⟩)
    exact ⟨s, hs, hbelow, t, ht, heq⟩
  let T := A * α
  let gap : ℝ := 1 / (4 * K)
  have hTpos : 0 < T := mul_pos hA hα
  have hKpos : 0 < K := by linarith only [hK]
  have hg : 0 < gap := by dsimp [gap]; positivity
  have hsqrt : 0 < √α := Real.sqrt_pos.2 hα
  have hsegment (s : ℝ) (hs : s ∈ Icc 0 T)
      (hslab : ∀ t ∈ Icc 0 s, κ t ∈ Icc (-(1 / 8)) 3)
      (hcap : ∀ t ∈ Icc 0 s, k t ≤ K * k 0) :
      k s < K * k 0 ∧ κ s ≤ κ 0 ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 s),
          HasDerivAt r ((2 - b t) * (ρ t / k t) - v t * b t) t ∧
          |ρ t / k t| ≤ 1 ∧ -1 + gap ≤ ρ t / k t ∧
          |b t - 1| ≤ D ∧ |v t + 1| ≤ V ∧ 0 < R t ∧ R t ≤ RMax ∧
          |deriv r t + α * R t * deriv κ t| ≤ P * √α) := by
    have hbounds : ∀ᵐ t ∂volume.restrict (Icc 0 s),
        |deriv Q t| ≤ BQ * (K * k 0) ∧ |deriv eta t| ≤ BY * (K * k 0) / √α := by
      filter_upwards [ae_restrict_of_ae (s := Icc 0 s) hODE,
        ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := s))] with t ht hm
      obtain ⟨hQt, hηt, _⟩ := ht (hslab t hm) ((hcap t hm).trans_lt hsmall)
      exact ⟨hQt.trans (mul_le_mul_of_nonneg_left (hcap t hm) hBQ),
        hηt.trans (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hcap t hm) hBY) hsqrt.le)⟩
    have hpoint (t : ℝ) (ht : t ∈ Icc 0 s) :
        k t < K * k 0 ∧ |ρ t / k t| ≤ 1 ∧ -1 + gap ≤ ρ t / k t := by
      have hsub : Icc 0 t ⊆ Icc 0 s := fun _ hu ↦ ⟨hu.1, hu.2.trans ht.2⟩
      have hbt := ae_restrict_of_ae_restrict_of_subset hsub hbounds
      have hQt := outer_abs_increment ht.1 (hQac t) (hbt.mono fun _ h ↦ h.1)
      have hηt := outer_abs_increment ht.1 (hηac t) (hbt.mono fun _ h ↦ h.2)
      have htT := ht.2.trans hs.2
      have hQt' : |Q t - Q 0| ≤ k 0 / 4 := by
        have hm := mul_le_mul_of_nonneg_left htT (mul_nonneg hBQ (mul_nonneg hKpos.le (hkpos 0).le))
        have htail := mul_le_mul_of_nonneg_right hQsmall (hkpos 0).le
        nlinarith only [hQt, hm, htail]
      have hηt' : |eta t - eta 0| ≤ Y / 2 * k 0 := by
        have hm := mul_le_mul_of_nonneg_left htT
          (div_nonneg (mul_nonneg hBY (mul_nonneg hKpos.le (hkpos 0).le)) hsqrt.le)
        have htail := mul_le_mul_of_nonneg_right hYsmall (hkpos 0).le
        rw [div_mul_eq_mul_div] at hm htail hηt
        exact hηt.trans (hm.trans (by convert htail using 1; ring))
      obtain ⟨hC, hC', hη, hsq, hclose⟩ := hcoeff t (hslab t ht)
      exact outer_small_ray_pointwise (m := Q t - k t) (hkpos t) (hkpos 0) hK hC hC' hY hη
        (by linarith only [(abs_le.mp hηt').2, hinit.2.2]) hCMax hsq (hcap t ht)
        hclose
        (by linarith only [(abs_le.mp hQt').1, hinit.1])
        (by linarith only [(abs_le.mp hQt').2, hinit.2.1, hkpos 0])
    have hray : ∀ᵐ t ∂volume.restrict (Icc 0 s),
        HasDerivAt r ((2 - b t) * (ρ t / k t) - v t * b t) t ∧
        |ρ t / k t| ≤ 1 ∧ -1 + gap ≤ ρ t / k t ∧
        |b t - 1| ≤ D ∧ |v t + 1| ≤ V ∧ 0 < R t ∧ R t ≤ RMax ∧
        |deriv r t + α * R t * deriv κ t| ≤ P * √α := by
      filter_upwards [ae_restrict_of_ae (s := Icc 0 s) hODE,
        ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := s))] with t ht hm
      obtain ⟨_, _, hr, hb, hv, hR, hR', hp⟩ :=
        ht (hslab t hm) ((hcap t hm).trans_lt hsmall)
      exact ⟨hr, (hpoint t hm).2.1, (hpoint t hm).2.2, hb, hv, hR, hR', hp⟩
    have hdecr : ∀ᵐ t ∂volume.restrict (Icc 0 s), deriv κ t ≤ 0 := by
      filter_upwards [hray] with t ht
      obtain ⟨hr, hn, hng, hb, hv, hR, _, hp⟩ := ht
      have hn' := abs_le.mp hn
      have hb' := abs_le.mp hb
      have hdrift : -(2 * D) ≤ (b t - 1) * (1 - ρ t / k t) := by
        have h := mul_le_mul_of_nonneg_right hb'.1 (sub_nonneg.mpr hn'.2)
        have h' := mul_le_mul_of_nonneg_left
          (show 1 - ρ t / k t ≤ 2 by linarith only [hn'.1]) ((abs_nonneg _).trans hb)
        linarith only [h, h']
      have hcontrol : b t * (v t + 1) ≤ 2 * V :=
        (mul_le_mul_of_nonneg_left (abs_le.mp hv).2 (by linarith only [hb'.1, hD])).trans
          (mul_le_mul_of_nonneg_right (by linarith only [hb'.2, hD]) ((abs_nonneg _).trans hv))
      have hvel : gap / 2 ≤ deriv r t := by
        rw [hr.deriv]
        nlinarith only [hng, hdrift, hcontrol, hV]
      have hprod : deriv κ t * (α * R t) ≤ 0 := by
        nlinarith only [(abs_le.mp hp).2, hvel, hP, hg]
      exact nonpos_of_mul_nonpos_left (mul_comm (deriv κ t) (α * R t) ▸ hprod) (mul_pos hα hR)
    have hsdecr := sub_le_mul_of_ae_deriv_le hs.1 (hκac s) hdecr
    exact ⟨(hpoint s ⟨hs.1, le_rfl⟩).1, by linarith only [hsdecr], hray⟩
  by_contra! he
  have hlower (s : ℝ) (hs : s ∈ Icc 0 T) : -(1 / 8 : ℝ) ≤ κ s := he s hs
  let bad := Icc 0 T ∩ ({t | 3 ≤ κ t} ∪ {t | K * k 0 ≤ k t})
  have hbadClosed : IsClosed bad :=
    isClosed_Icc.inter ((isClosed_le continuous_const hκ).union (isClosed_le continuous_const hk))
  have hbadCompact : IsCompact bad := isCompact_Icc.of_isClosed_subset hbadClosed inter_subset_left
  have hnobad : ¬ bad.Nonempty := by
    intro hne
    obtain ⟨s, hs, hmin⟩ := hbadCompact.exists_isMinOn hne continuous_id.continuousOn
    have hspos : 0 < s := by
      have hs0 : s ≠ 0 := by
        rintro rfl
        rcases hs.2 with h | h
        · change 3 ≤ κ 0 at h
          linarith only [hstart.2, h]
        · change K * k 0 ≤ k 0 at h
          have hh := mul_le_mul_of_nonneg_right hK (hkpos 0).le
          linarith only [h, hh, hkpos 0]
      exact lt_of_le_of_ne hs.1.1 (Ne.symm hs0)
    have hbefore (t : ℝ) (ht : t ∈ Ico 0 s) : κ t < 3 ∧ k t < K * k 0 := by
      have hn : t ∉ bad := fun hb ↦ (not_le_of_gt ht.2) (hmin hb)
      exact ⟨lt_of_not_ge fun h ↦ hn ⟨⟨ht.1, ht.2.le.trans hs.1.2⟩, Or.inl h⟩,
        lt_of_not_ge fun h ↦ hn ⟨⟨ht.1, ht.2.le.trans hs.1.2⟩, Or.inr h⟩⟩
    have hκs : κ s ≤ 3 :=
      (isClosed_le hκ continuous_const).closure_subset_iff.mpr
        (fun t ht ↦ (hbefore t ht).1.le)
        (by rw [closure_Ico hspos.ne]; exact ⟨hspos.le, le_rfl⟩)
    have hks : k s ≤ K * k 0 :=
      (isClosed_le hk continuous_const).closure_subset_iff.mpr
        (fun t ht ↦ (hbefore t ht).2.le)
        (by rw [closure_Ico hspos.ne]; exact ⟨hspos.le, le_rfl⟩)
    have hout := hsegment s hs.1
      (fun t ht ↦ ⟨hlower t ⟨ht.1, ht.2.trans hs.1.2⟩,
        ht.2.eq_or_lt.elim (fun h ↦ h ▸ hκs) (fun h ↦ (hbefore t ⟨ht.1, h⟩).1.le)⟩)
      (fun t ht ↦ ht.2.eq_or_lt.elim (fun h ↦ h ▸ hks) (fun h ↦ (hbefore t ⟨ht.1, h⟩).2.le))
    rcases hs.2 with h | h
    · have har : 3 ≤ κ s := h
      linarith only [har, hout.2.1, hstart.2]
    · exact (not_le_of_gt hout.1) h
  have hall (s : ℝ) (hs : s ∈ Icc 0 T) : κ s ∈ Icc (-(1 / 8)) 3 ∧ k s ≤ K * k 0 := by
    refine ⟨⟨hlower s hs, le_of_not_gt fun h ↦ hnobad ⟨s, hs, Or.inl h.le⟩⟩,
      le_of_not_gt fun h ↦ hnobad ⟨s, hs, Or.inr h.le⟩⟩
  have hRays := (hsegment T ⟨hTpos.le, le_rfl⟩
    (fun t ht ↦ (hall t ht).1) (fun t ht ↦ (hall t ht).2)).2.2
  have hexit := ray_tangency_radial_exit hTpos.le (hκac T) hα hg hRMax hD hV hP hstart.2
    (by rwa [sub_zero]) hRays
  exact (not_lt_of_ge (hlower T ⟨hTpos.le, le_rfl⟩)) hexit


/-- In a two-dimensional parallel round frame, the expansion identity follows
by differentiating the graph magnitude at fixed momentum in each base
direction. The curves indexed by `Option (Option (Fin 2))` represent time,
radial, and the two angular derivatives, respectively. -/
theorem outer_ray_expansion_in_frame
    {α b₀ C₀ : ℝ} {U₀ : EuclideanSpace ℝ (Fin 2)}
    {p : ℝ × EuclideanSpace ℝ (Fin 2)}
    (b C : Option (Option (Fin 2)) → ℝ → ℝ)
    (U : Option (Option (Fin 2)) → ℝ → EuclideanSpace ℝ (Fin 2))
    (b' C' : Option (Option (Fin 2)) → ℝ) (U' : Option (Option (Fin 2)) → EuclideanSpace ℝ (Fin 2))
    (hα : 0 < α) (hC₀ : 0 < C₀) (hk : 0 < rayFiberK α b₀ C₀ U₀ p)
    (hbase : ∀ j, b j 0 = b₀ ∧ C j 0 = C₀ ∧ U j 0 = U₀)
    (hb : ∀ j, HasDerivAt (b j) (b' j) 0)
    (hC : ∀ j, HasDerivAt (C j) (C' j) 0)
    (hU : ∀ j, HasDerivAt (U j) (U' j) 0) :
    let k := rayFiberK α b₀ C₀ U₀ p
    let n := rayFiberRho α b₀ U₀ p / k
    let m' := fun j ↦ b' j * p.1 + √α * ⟪U' j, p.2⟫
    let k' := fun j ↦ deriv (fun t ↦ rayFiberK α (b j t) (C j t) (U j t) p) 0
    (((2 - b₀) * n * m' (some none) +
      (∑ j, (C₀ * p.2 j / (√α * k) - n * U₀ j) * m' (some (some j))) -
      k' (some none) * b₀ - (∑ j, k' (some (some j)) * U₀ j) - k' none) / k =
    n * (2 * m' (some none) + m' none) / k +
      C₀ * (∑ j, p.2 j * m' (some (some j))) / (√α * k ^ 2) -
      (1 - n ^ 2) / 2 * ((C' none + b₀ * C' (some none) +
        ∑ j, U₀ j * C' (some (some j))) / C₀)) := by
  dsimp only
  let k := rayFiberK α b₀ C₀ U₀ p
  let n := rayFiberRho α b₀ U₀ p / k
  have hsq : k ^ 2 = rayFiberRho α b₀ U₀ p ^ 2 + C₀ * ‖p.2‖ ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (mul_nonneg hC₀.le (sq_nonneg _)))
  have hn : 1 - n ^ 2 = C₀ * (∑ j, p.2 j ^ 2) / k ^ 2 := by
    rw [← EuclideanSpace.real_norm_sq_eq]
    dsimp only [n]
    have hk' : k ≠ 0 := hk.ne'
    rw [div_pow, ← div_self (pow_ne_zero 2 hk'), ← sub_div, hsq, add_sub_cancel_left]
  have hpart j :
      deriv (fun t ↦ rayFiberK α (b j t) (C j t) (U j t) p) 0 =
        -n * (b' j * p.1 + √α * ⟪U' j, p.2⟫) + C' j * (∑ i, p.2 i ^ 2) / (2 * k) := by
    obtain ⟨hb₀, hCj, hU₀⟩ := hbase j
    have hpos : 0 < rayFiberK α (b j 0) (C j 0) (U j 0) p := by
      rwa [hb₀, hCj, hU₀]
    have h := (hasDerivAt_outer_ray_k_fixed_momentum (hb j) (hC j) (hU j) hpos).deriv
    rw [hb₀, hCj, hU₀, EuclideanSpace.real_norm_sq_eq] at h
    exact h
  exact ray_rate_outer n b₀ _ _ _ _ _ _ p.2 U₀ _ _ _ hk (Real.sqrt_pos.2 hα) hC₀
    hn (hpart (some none)) (hpart none) (fun j ↦ hpart (some (some j)))


/-- For an angular test function, the actual normalized Lorentz pairing
with the inverse phase is contraction with the drift `U`. -/
theorem outer_graph_pair_phase_angular {α L T : ℝ} {x : Space}
    {G a : ℝ × ℝ × Space → ℝ} {F : Space → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hlam : α * L < 1) (hq : 0 < T + ‖x‖) (hx : x ≠ 0)
    (ha : let z := nullPlaneCoords (α * L) T ‖x‖
      ContDiffAt ℝ 1 a (z.1, z.2, (sphereNormalize x : Space)))
    (hG : let z := nullPlaneCoords (α * L) T ‖x‖
      let y := (z.1, z.2, (sphereNormalize x : Space))
      DifferentiableAt ℝ G (a y, y.2))
    (hw : let z := nullPlaneCoords (α * L) T ‖x‖
      let y := (z.1, z.2, (sphereNormalize x : Space))
      phaseGraphSlope α G (a y, y.2) ≠ 0)
    (hgraph : let z := nullPlaneCoords (α * L) T ‖x‖
      ∀ᶠ y in 𝓝 (z.1, z.2, (sphereNormalize x : Space)), a y + α * G (a y, y.2) = y.1)

    (hF : ContDiffAt ℝ 1 F (sphereNormalize x : Space)) :
    let z := nullPlaneCoords (α * L) T ‖x‖
    let ang := sphereNormalize x
    let A := nullPullback (α * L) (phaseGraphChartProfile a Prod.fst)
    let Y := nullPullback (α * L) (fun q ↦ F q.2)
    let U := (outerGraphCoefficients α L G (a (z.1, z.2, (ang : Space))) z.2 ang).2.1
    lorentzPair A Y (-T) x / phaseLorentzSquare A (-T) x =
      ⟪U, sphericalGradientAtRadius (nullSphereRadius (α * L)) F ang⟫ := by
  let z := nullPlaneCoords (α * L) T ‖x‖
  let ang := sphereNormalize x
  let p : ℝ × ℝ × Space := (a (z.1, z.2, (ang : Space)), z.2, (ang : Space))
  let w := phaseGraphSlope α G p
  let H := phaseGraphMetricNumerator α L G p.1 z.2 ang
  let A := nullPullback (α * L) (phaseGraphChartProfile a Prod.fst)
  let Y := nullPullback (α * L) (fun q ↦ F q.2)
  let J := nullSphereRadius (α * L)
  let S := ⟪phaseGraphAngularGradient J G p.1 z.2 ang, sphericalGradientAtRadius J F ang⟫
  let B := nullAngularCoefficient (α * L) z.2
  let F' : ℝ × ℝ × Space → ℝ := fun q ↦ F q.2.2
  have hF₀ : ContDiffAt ℝ 1 F p.2.2 := hF
  have hproj : ContDiffAt ℝ 1 (fun q : ℝ × ℝ × Space ↦ q.2.2) p := contDiffAt_snd.snd
  have hF' : ContDiffAt ℝ 1 F' p := hF₀.comp p hproj
  have hpair := scaled_phaseGraph_lorentzPair (F := F') (mul_pos hα hL)
    hlam hq hx ha hG hw hgraph hF'
  have hf₁ : fderiv ℝ F' p (1, 0, 0) = 0 := by
    change (fderiv ℝ (F ∘ fun q : ℝ × ℝ × Space ↦ q.2.2) p) _ = _
    rw [fderiv_comp p hF₀.differentiableAt_one hproj.differentiableAt_one]
    rw [show (fun q : ℝ × ℝ × Space ↦ q.2.2) = Prod.snd ∘ Prod.snd from rfl,
      fderiv_comp p differentiableAt_snd differentiableAt_snd, fderiv_snd, fderiv_snd]
    change fderiv ℝ F p.2.2 (0 : Space) = 0
    exact map_zero (fderiv ℝ F p.2.2)
  have hf₂ : fderiv ℝ F' p (0, 1, 0) = 0 := by
    change (fderiv ℝ (F ∘ fun q : ℝ × ℝ × Space ↦ q.2.2) p) _ = _
    rw [fderiv_comp p hF₀.differentiableAt_one hproj.differentiableAt_one]
    rw [show (fun q : ℝ × ℝ × Space ↦ q.2.2) = Prod.snd ∘ Prod.snd from rfl,
      fderiv_comp p differentiableAt_snd differentiableAt_snd, fderiv_snd, fderiv_snd]
    change fderiv ℝ F p.2.2 (0 : Space) = 0
    exact map_zero (fderiv ℝ F p.2.2)
  change (α * L) * (T + ‖x‖) ^ 2 * lorentzPair A Y (-T) x =
    (α * H / w ^ 2) * fderiv ℝ F' p (1, 0, 0) -
      _ * fderiv ℝ F' p (0, 1, 0) + (α * B / w) * S at hpair
  rw [hf₁, hf₂, mul_zero, mul_zero, sub_zero, zero_add] at hpair
  have hpair' : L * (T + ‖x‖) ^ 2 * lorentzPair A Y (-T) x * w = B * S := by
    have hw' : w ≠ 0 := hw
    field_simp [hw'] at hpair
    exact hpair
  have hm := (phaseGraph_lorentzSquare hα hL hlam hq hx ha hG hw hgraph).1
  change phaseLorentzSquare A (-T) x = H / (L * (T + ‖x‖) ^ 2 * w ^ 2) at hm
  change lorentzPair A Y (-T) x / phaseLorentzSquare A (-T) x =
    ⟪(w * B / H) • phaseGraphAngularGradient J G p.1 z.2 ang,
      sphericalGradientAtRadius J F ang⟫
  rw [hm, real_inner_smul_left, div_div_eq_mul_div]
  change lorentzPair A Y (-T) x * (L * (T + ‖x‖) ^ 2 * w ^ 2) / H =
    w * B / H * S
  have hnum : lorentzPair A Y (-T) x * (L * (T + ‖x‖) ^ 2 * w ^ 2) = w * (B * S) := by
    rw [← hpair']
    ring
  rw [hnum]
  ring


/-- A direction ray on the zero face lifts to a positive-radius ray with
unchanged base, direction, and control. The auxiliary radius solves the radial
component of the same resolved Hamiltonian field. -/
theorem outer_resolved_positive_radius_lift [FiniteDimensional ℝ E]
    {k m : TorusRayPhase E → ℝ} {x : ℝ → ResolvedRayPhase E} {v : ℝ → ℝ}
    {Ω : ℝ × ℝ} {δ l₀ : ℝ} (hl₀ : 0 < l₀)
    (hx : ∀ a b, AbsolutelyContinuousOnInterval x a b)
    (hd : ∀ᵐ t, HasDerivAt x (resolvedRayVelocity k m Ω δ (x t) (v t)) t)
    (hf : LocallyIntegrable (fun t ↦
      ⟪(x t).2.2.2, (torusRayVelocity k m Ω δ (resolvedRayUnit (x t)) (v t)).2.2⟫) volume) :
    ∃ y : ℝ → ResolvedRayPhase E,
      (y 0).2.2.1 = l₀ ∧
      (∀ t, 0 < (y t).2.2.1 ∧ resolvedRayUnit (y t) = resolvedRayUnit (x t)) ∧
      (∀ a b, AbsolutelyContinuousOnInterval y a b) ∧
      ∀ᵐ t, HasDerivAt y (resolvedRayVelocity k m Ω δ (y t) (v t)) t := by
  let f : ℝ → ℝ := fun t ↦
    ⟪(x t).2.2.2, (torusRayVelocity k m Ω δ (resolvedRayUnit (x t)) (v t)).2.2⟫
  let l : ℝ → ℝ := fun t ↦ l₀ * Real.exp (∫ u in 0..t, f u)
  have hl : l 0 = l₀ ∧ (∀ t, 0 < l t) ∧
      (∀ a b, AbsolutelyContinuousOnInterval l a b) ∧
      ∀ᵐ t, HasDerivAt l (f t * l t) t :=
    outer_ray_positive_auxiliary hf hl₀
  let S := ContinuousLinearMap.snd ℝ TorusPhase (E × ℝ × E)
  let Z := (ContinuousLinearMap.snd ℝ E (ℝ × E)).comp S
  let L : ResolvedRayPhase E →L[ℝ] ResolvedRayPhase E :=
    (ContinuousLinearMap.fst ℝ TorusPhase (E × ℝ × E)).prod
      (((ContinuousLinearMap.fst ℝ E (ℝ × E)).comp S).prod
        ((0 : ResolvedRayPhase E →L[ℝ] ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ E).comp Z)))
  let I : ℝ →L[ℝ] ResolvedRayPhase E :=
    (0 : ℝ →L[ℝ] TorusPhase).prod ((0 : ℝ →L[ℝ] E).prod
      ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] E)))
  let y : ℝ → ResolvedRayPhase E := fun t ↦ L (x t) + I (l t)
  have hcoord (q : ResolvedRayPhase E) (u : ℝ) :
      L q + I u = (q.1, q.2.1, u, q.2.2.2) := by simp [L, I, S, Z]
  refine ⟨y, ?_, ?_, ?_, ?_⟩
  · change (L (x 0) + I (l 0)).2.2.1 = _
    rw [hcoord]
    exact hl.1
  · intro t
    change 0 < (L (x t) + I (l t)).2.2.1 ∧
      resolvedRayUnit (L (x t) + I (l t)) = resolvedRayUnit (x t)
    rw [hcoord]
    exact ⟨hl.2.1 t, rfl⟩
  · intro a b
    exact (L.lipschitzWith.comp_absolutelyContinuousOnInterval (hx a b)).add
      (I.lipschitzWith.comp_absolutelyContinuousOnInterval (hl.2.2.1 a b))
  · filter_upwards [hd, hl.2.2.2] with t hxt hlt
    have hy := (L.hasFDerivAt.comp_hasDerivAt t hxt).add
      (I.hasFDerivAt.comp_hasDerivAt t hlt)
    apply hy.congr_deriv
    rw [hcoord, show y t = ( (x t).1, (x t).2.1, l t, (x t).2.2.2) from hcoord _ _]
    simp only [resolved_rayVelocity_apply, resolved_raySplit_apply, f]
    change (_, _, f t * l t, _) = (_, _, l t * f t, _)
    rw [mul_comm (f t) (l t)]
    rfl

/-- The negative copy of an identically zero-magnitude class (ii) ray has
exactly the negative control center almost everywhere. -/
theorem outer_resolved_zero_negative_control [FiniteDimensional ℝ E]
    {S : Set (ResolvedRayPhase E)} {k m : TorusRayPhase E → ℝ}
    {x : ℝ → ResolvedRayPhase E} {v : ℝ → ℝ} {Ω : ℝ × ℝ}
    {δ c M C w B : ℝ}
    (hpath : is_classTwoPath S (resolvedRayAmbientMagnitude k) M C w B
      (resolvedRayActionField k m Ω δ c) x v)
    (hS : S ⊆ resolvedRayPhaseSet)
    (hzero : ∀ t, resolvedRayMagnitude k (x t) = 0)
    (hneg : ∃ᵐ t ∂volume, v t < 0) (hw : 0 ≤ w) :
    ∀ᵐ t, v t = -w := by
  rcases resolved_classTwo_control_eq_of_zero_magnitude hpath hS hzero with hp | hn
  · obtain ⟨t, ht, heq⟩ := (hneg.and_eventually hp).exists
    exact False.elim ((not_lt_of_ge (heq.symm ▸ hw)) ht)
  · exact hn


/-- The spatial inverse metric in the physical momentum fiber of a parallel
round frame. Its quadratic form is the rank-one radial term plus the angular
block with weight `C/α`. -/
@[expose] noncomputable def outerGraphInverseMetric (α b C : ℝ) (U : E) :
    WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E) :=
  let P := WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E
  let S := ContinuousLinearMap.snd ℝ ℝ E
  let T := (0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)
  ((rayFiberRho 1 b U).comp P.toContinuousLinearMap).smulRight
      (WithLp.toLp 2 (2 - b, -U)) +
    (C / α) • (P.symm.toContinuousLinearMap.comp (T.comp (S.comp P.toContinuousLinearMap)))

/-- The magnitude and drift in `GraphHamiltonian` reduce to the outer symbols
from `RayMomentum` when the angular covector is written as `√α • η`. -/
theorem outer_graph_hamiltonian_symbols
    (α : ℝ) (hα : 0 < α)
    (b C : TorusPhase × WithLp 2 (ℝ × E) → ℝ)
    (U : TorusPhase × WithLp 2 (ℝ × E) → E)
    (q : TorusPhase × WithLp 2 (ℝ × E)) (p : ℝ × E) :
    let z : TorusRayPhase (WithLp 2 (ℝ × E)) := (q.1, q.2, WithLp.toLp 2 (p.1, √α • p.2))
    graphHamiltonianK (fun q' ↦ outerGraphInverseMetric α (b q') (C q') (U q')) z =
        rayFiberK α (b q) (C q) (U q) p ∧
      graphHamiltonianM (fun q' ↦ WithLp.toLp 2 (b q', U q')) z =
        rayFiberDrift α (b q) (U q) p := by
  dsimp only
  have hρ : rayFiberRho 1 (b q) (U q) (p.1, √α • p.2) =
      rayFiberRho α (b q) (U q) p := by
    rw [rayFiberRho_apply, rayFiberRho_apply, Real.sqrt_one, real_inner_smul_right]
    simp only [one_mul]
  constructor
  · rw [graphHamiltonianK, rayFiberK]
    congr 1
    have hr :
        outerGraphInverseMetric α (b q) (C q) (U q) (WithLp.toLp 2 (p.1, √α • p.2)) =
          (rayFiberRho α (b q) (U q) p : ℝ) • WithLp.toLp 2 (2 - b q, -U q) +
            (C q / α) • WithLp.toLp 2 ((0 : ℝ), √α • p.2) := by
      rw [outerGraphInverseMetric]
      simp only [add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
        smul_apply, ContinuousLinearEquiv.coe_coe, WithLp.prodContinuousLinearEquiv_apply,
        hρ, ContinuousLinearMap.coe_snd', ContinuousLinearMap.prod_apply,
        zero_apply, ContinuousLinearMap.id_apply,
        WithLp.prodContinuousLinearEquiv_symm_apply]
    change ⟪outerGraphInverseMetric α (b q) (C q) (U q)
      (WithLp.toLp 2 (p.1, √α • p.2)), WithLp.toLp 2 (p.1, √α • p.2)⟫ = _
    rw [hr, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      WithLp.prod_inner_apply, WithLp.prod_inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, inner_neg_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, mul_zero, zero_add]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt hα.le, rayFiberRho_apply]
    field_simp [hα.ne']
    ring
  · rw [graphHamiltonianM, WithLp.prod_inner_apply, rayFiberDrift_apply]
    change ⟪b q, p.1⟫ + ⟪U q, √α • p.2⟫ = _
    rw [real_inner_smul_right, RCLike.inner_apply, conj_trivial, mul_comm p.1]


/-- The normalized angular block in the original null coordinates is
`-C/α` times the round inverse metric. Both test functions depend only on
the angular label, so their null and radial differentials vanish. -/
theorem outer_graph_pair_angular_block {α L T : ℝ} {x : Space}
    {G a : ℝ × ℝ × Space → ℝ} {F K : Space → ℝ}
    (hα : 0 < α) (hL : 0 < L) (hlam : α * L < 1) (hq : 0 < T + ‖x‖) (hx : x ≠ 0)
    (ha : let z := nullPlaneCoords (α * L) T ‖x‖
      ContDiffAt ℝ 1 a (z.1, z.2, (sphereNormalize x : Space)))
    (hG : let z := nullPlaneCoords (α * L) T ‖x‖
      let y := (z.1, z.2, (sphereNormalize x : Space))
      DifferentiableAt ℝ G (a y, y.2))
    (hw : let z := nullPlaneCoords (α * L) T ‖x‖
      let y := (z.1, z.2, (sphereNormalize x : Space))
      phaseGraphSlope α G (a y, y.2) ≠ 0)
    (hgraph : let z := nullPlaneCoords (α * L) T ‖x‖
      ∀ᶠ y in 𝓝 (z.1, z.2, (sphereNormalize x : Space)), a y + α * G (a y, y.2) = y.1)
    (hF : ContDiffAt ℝ 1 F (sphereNormalize x : Space))
    (hK : ContDiffAt ℝ 1 K (sphereNormalize x : Space)) :
    let z := nullPlaneCoords (α * L) T ‖x‖
    let ang := sphereNormalize x
    let J := nullSphereRadius (α * L)
    let A := nullPullback (α * L) (phaseGraphChartProfile a Prod.fst)
    let C := (outerGraphCoefficients α L G (a (z.1, z.2, (ang : Space))) z.2 ang).2.2
    lorentzPair (nullPullback (α * L) (fun q ↦ F q.2))
      (nullPullback (α * L) (fun q ↦ K q.2)) (-T) x / phaseLorentzSquare A (-T) x =
      -(C / α) * ⟪sphericalGradientAtRadius J F ang, sphericalGradientAtRadius J K ang⟫ := by
  let z := nullPlaneCoords (α * L) T ‖x‖
  let ang := sphereNormalize x
  let y : (ℝ × ℝ) × Space := (z, (ang : Space))
  let p : ℝ × ℝ × Space := (a (z.1, z.2, (ang : Space)), z.2, (ang : Space))
  let w := phaseGraphSlope α G p
  let H := phaseGraphMetricNumerator α L G p.1 z.2 ang
  let B := nullAngularCoefficient (α * L) z.2
  let J := nullSphereRadius (α * L)
  let A := nullPullback (α * L) (phaseGraphChartProfile a Prod.fst)
  let Y := nullPullback (α * L) (fun q ↦ F q.2)
  let Z := nullPullback (α * L) (fun q ↦ K q.2)
  let S := ⟪sphericalGradientAtRadius J F ang, sphericalGradientAtRadius J K ang⟫
  have hFc : ContDiffAt ℝ 1 (fun q : (ℝ × ℝ) × Space ↦ F q.2) y :=
    (show ContDiffAt ℝ 1 F y.2 from hF).comp y contDiffAt_snd
  have hKc : ContDiffAt ℝ 1 (fun q : (ℝ × ℝ) × Space ↦ K q.2) y :=
    (show ContDiffAt ℝ 1 K y.2 from hK).comp y contDiffAt_snd
  have hp := scaled_nullPullback_lorentzPair (mul_pos hα hL) hlam hq hx hFc hKc
  have hscaled : (α * L) * (T + ‖x‖) ^ 2 * lorentzPair Y Z (-T) x = -B * S := by
    simpa only [fderiv_const_apply, zero_apply, zero_mul, mul_zero, add_zero, sub_zero, neg_zero, zero_sub, neg_mul]
      using hp
  have hm := (phaseGraph_lorentzSquare hα hL hlam hq hx ha hG hw hgraph).1
  change phaseLorentzSquare A (-T) x = H / (L * (T + ‖x‖) ^ 2 * w ^ 2) at hm
  change lorentzPair Y Z (-T) x / phaseLorentzSquare A (-T) x = -(B * w ^ 2 / H / α) * S
  rw [hm, div_div_eq_mul_div]
  have hnum : lorentzPair Y Z (-T) x * (L * (T + ‖x‖) ^ 2 * w ^ 2) =
      (-B * S) * (w ^ 2 / α) := by
    rw [← hscaled]
    field_simp [hα.ne']
  rw [hnum]
  ring


/-- A lower angular metric bound and the initial tangency condition give the
initial bounds on the sum symbol and angular norm used in the stopping argument. -/
theorem outer_small_ray_initial {k ρ m η C Y : ℝ}
    (hk : 0 < k) (hY : 0 ≤ Y) (hη : 0 ≤ η) (hC : 4 ≤ C * Y ^ 2) (hCpos : 0 < C)
    (hsq : k ^ 2 = ρ ^ 2 + C * η ^ 2) (hn : |ρ / k| ≤ 1 / 8)
    (hm : |m - ρ| ≤ k / 8) :
    3 / 4 * k ≤ k + m ∧ k + m ≤ 3 / 2 * k ∧ η ≤ Y / 2 * k := by
  have hρ : |ρ| ≤ k / 8 := by
    rw [abs_div, abs_of_pos hk, div_le_iff₀ hk] at hn
    simpa only [div_mul_eq_mul_div, one_mul] using hn
  have hupper : C * η ^ 2 ≤ k ^ 2 := by nlinarith only [hsq, sq_nonneg ρ]
  have hlower := mul_le_mul_of_nonneg_right hC (sq_nonneg k)
  have hs : C * η ^ 2 ≤ C * (Y / 2 * k) ^ 2 := by nlinarith only [hupper, hlower]
  exact ⟨by linarith only [(abs_le.mp hm).1, (abs_le.mp hρ).1],
    by linarith only [(abs_le.mp hm).2, (abs_le.mp hρ).2, hk],
    (sq_le_sq₀ hη (mul_nonneg (div_nonneg hY (by norm_num)) hk.le)).mp
      (le_of_mul_le_mul_left hs hCpos)⟩

/-- Bounds for the sum derivative on the negative branch, using the spatial
bracket estimate at scale `1/α` and the bounded explicit time derivatives. -/
theorem outer_ray_sum_deriv_bound {α k m δ v Hkm ka ma BV BH BT BM : ℝ}
    (hα : 0 < α) (hk : 0 ≤ k)
    (hv₁ : |v + 1| ≤ BV * α) (hv₂ : |v| ≤ 2)
    (hH : |Hkm| ≤ BH * k / α) (ht : |ka| + |ma| ≤ BT * k)
    (hm : |m| ≤ BM * k) (hδ : |δ| ≤ 1) :
    |(1 + v) * Hkm - v * (ka + ma) + δ * v * (k + m)| ≤
      (BV * BH + 2 * BT + 2 * (1 + BM)) * k := by
  have h₁ : |(1 + v) * Hkm| ≤ BV * BH * k := by
    rw [abs_mul, add_comm 1 v]
    calc
      |v + 1| * |Hkm| ≤ (BV * α) * (BH * k / α) :=
        mul_le_mul hv₁ hH (abs_nonneg _) ((abs_nonneg _).trans hv₁)
      _ = BV * BH * k := by field_simp [hα.ne']
  have h₂ : |v * (ka + ma)| ≤ 2 * (BT * k) := by
    rw [abs_mul]
    exact mul_le_mul hv₂ ((abs_add_le _ _).trans ht) (abs_nonneg _) (by norm_num)
  have h₃ : |δ * v * (k + m)| ≤ 2 * ((1 + BM) * k) := by
    rw [abs_mul, abs_mul]
    have hkm : |k + m| ≤ (1 + BM) * k := by
      have h := abs_add_le k m
      rw [abs_of_nonneg hk] at h
      linarith only [h, hm]
    have hb : |δ| * |v| ≤ 2 := by
      simpa only [one_mul] using mul_le_mul hδ hv₂ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
    exact mul_le_mul hb hkm (abs_nonneg _) (by norm_num)
  have hs : |(1 + v) * Hkm - v * (ka + ma)| ≤
      |(1 + v) * Hkm| + |v * (ka + ma)| := by
    simpa only [sub_eq_add_neg, abs_neg] using abs_add_le ((1 + v) * Hkm) (-(v * (ka + ma)))
  calc
    _ ≤ |(1 + v) * Hkm| + |v * (ka + ma)| + |δ * v * (k + m)| :=
      (abs_add_le _ _).trans (add_le_add hs le_rfl)
    _ ≤ _ := by linarith only [h₁, h₂, h₃]


/-- The prescribed negative control is within `(C₀+1)α` of `-1`. -/
theorem outer_negative_control_close {α v C₀ : ℝ} (hα : 0 ≤ α)
    (hv : |v + √(1 + 2 * α)| ≤ C₀ * α) :
    |v + 1| ≤ (C₀ + 1) * α := by
  have hrootLower : 1 ≤ √(1 + 2 * α) := by
    calc
      1 = √(1 : ℝ) := Real.sqrt_one.symm
      _ ≤ _ := Real.sqrt_le_sqrt (by linarith only [hα])
  have hrootUpper : √(1 + 2 * α) ≤ 1 + α := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by linarith only [hα])).mp
    rw [Real.sq_sqrt (by linarith only [hα])]
    nlinarith only [sq_nonneg α]
  calc
    |v + 1| = |(v + √(1 + 2 * α)) + (1 - √(1 + 2 * α))| := by ring_nf
    _ ≤ |v + √(1 + 2 * α)| + |1 - √(1 + 2 * α)| := abs_add_le _ _
    _ ≤ (C₀ + 1) * α := by
      rw [abs_of_nonpos (sub_nonpos.mpr hrootLower)]
      linarith only [hv, hrootUpper]

/-- The angular norm derivative bound follows from the angular covariant
momentum equation tested on the unit direction. The constants bound
`C_y`, `b_y`, the contraction `U_y · η`, and the normalized momenta. -/
theorem outer_ray_angular_norm_deriv_bound {α k n v τ η Cy byη Uyη δ Z Y B₁ B₂ B₃ : ℝ}
    (hα : 0 < α) (hα₁ : α ≤ 1) (hk : 0 < k)
    (hY : 0 ≤ Y)
    (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hB₃ : 0 ≤ B₃)
    (hn : |n| ≤ 1) (hv : |v| ≤ 2) (hδ : |δ| ≤ 1)
    (hτ : |τ| ≤ Z * k) (hη : |η| ≤ Y * k)
    (hCy : |Cy| ≤ B₁) (hby : |byη| ≤ B₂) (hUy : |Uyη| ≤ B₃ * k) :
    |-Cy * η ^ 2 / (2 * √α * k) + (n + v) * (byη * τ / √α + Uyη) + δ * v * η| ≤
      (B₁ * Y ^ 2 / 2 + 3 * (B₂ * Z + B₃) + 2 * Y) * k / √α := by
  let a := √α
  have ha : 0 < a := Real.sqrt_pos.2 hα
  have ha₁ : a ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hα₁
  have hη₂ : η ^ 2 ≤ (Y * k) ^ 2 := by
    rw [← sq_abs η]
    exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hY hk.le)).2 hη
  have h₁ : |-Cy * η ^ 2 / (2 * a * k)| ≤ (B₁ * Y ^ 2 / 2) * k / a := by
    have hden : 0 < 2 * a * k := by positivity
    rw [abs_div, abs_of_pos hden, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg η)]
    calc
      |Cy| * η ^ 2 / (2 * a * k) ≤ B₁ * (Y * k) ^ 2 / (2 * a * k) :=
        div_le_div_of_nonneg_right (mul_le_mul hCy hη₂ (sq_nonneg _) hB₁) (by positivity)
      _ = _ := by field_simp [ha.ne', hk.ne']
  have hdiv (B : ℝ) (hB : 0 ≤ B) : B * k ≤ B * k / a := by
    exact (le_div_iff₀ ha).2 (mul_le_of_le_one_right (mul_nonneg hB hk.le) ha₁)
  have h₂ : |(n + v) * (byη * τ / a + Uyη)| ≤ 3 * (B₂ * Z + B₃) * k / a := by
    rw [abs_mul]
    have hcontrol : |n + v| ≤ 3 := (abs_add_le _ _).trans (by linarith only [hn, hv])
    have hinner : |byη * τ / a + Uyη| ≤ (B₂ * Z + B₃) * k / a := by
      calc
        _ ≤ |byη * τ / a| + |Uyη| := abs_add_le _ _
        _ ≤ (B₂ * (Z * k)) / a + B₃ * k / a := by
          rw [abs_div, abs_mul, abs_of_pos ha]
          exact add_le_add
            (div_le_div_of_nonneg_right (mul_le_mul hby hτ (abs_nonneg _) hB₂) ha.le)
            (hUy.trans (hdiv B₃ hB₃))
        _ = _ := by ring
    calc
      _ ≤ 3 * ((B₂ * Z + B₃) * k / a) :=
        mul_le_mul hcontrol hinner (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have h₃ : |δ * v * η| ≤ (2 * Y) * k / a := by
    rw [abs_mul, abs_mul]
    have hb : |δ| * |v| ≤ 2 := by
      simpa only [one_mul] using mul_le_mul hδ hv (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    exact (mul_le_mul hb hη (abs_nonneg _) (by norm_num)).trans
      (by simpa only [mul_assoc] using hdiv (2 * Y) (by positivity))
  change |((-Cy * η ^ 2 / (2 * a * k)) + (n + v) * (byη * τ / a + Uyη)) + δ * v * η| ≤ _
  calc
    _ ≤ |-Cy * η ^ 2 / (2 * a * k)| + |(n + v) * (byη * τ / a + Uyη)| + |δ * v * η| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ _ := by
      have h := add_le_add (add_le_add h₁ h₂) h₃
      change _ ≤ _ / a
      convert h using 1; ring


/-- The actual differential of the outer radial coordinate. The ambient
increment for a physical round tangent vector `Y` is `J⁻¹ • Y`. -/
theorem fderiv_outer_graph_radial {α J a κ : ℝ} {G : ℝ × ℝ × Space → ℝ} {ang : UnitSphere}
    (hG : DifferentiableAt ℝ G (a, κ, (ang : Space)))
    (u v : ℝ) (Y : Space) (hY : ⟪(ang : Space), Y⟫ = 0) :
    let p := (a, κ, (ang : Space))
    fderiv ℝ (fun q ↦ -2 * α * G q) p (u, v, J⁻¹ • Y) =
      -2 * α * (u * fderiv ℝ G p (1, 0, 0) +
        v * phaseGraphRadial G p / 2 + ⟪phaseGraphAngularGradient J G a κ ang, Y⟫) := by
  dsimp only
  rw [fderiv_const_mul hG (-2 * α)]
  have hsplit : (u, v, J⁻¹ • Y) =
      u • ((1, 0, 0) : ℝ × ℝ × Space) + v • ((0, 1, 0) : ℝ × ℝ × Space) +
        J⁻¹ • ((0, 0, Y) : ℝ × ℝ × Space) := by simp
  rw [hsplit, smul_apply, map_add, map_add, map_smul, map_smul, map_smul,
    inner_phaseGraphAngularGradient J hG, hY, zero_smul, sub_zero,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, phaseGraphRadial]
  ring


/-- The original logarithmic null covector is null and pairs to zero with
each angular test covector. -/
theorem outer_null_angular_orthogonal {lam T : ℝ} {x : Space} {F : Space → ℝ}
    (hlam : 0 < lam) (hlam₁ : lam < 1) (hq : 0 < T + ‖x‖) (hx : x ≠ 0)
    (hF : ContDiffAt ℝ 1 F (sphereNormalize x : Space)) :
    let S := nullPullback lam (fun q ↦ q.1.1)
    let Y := nullPullback lam (fun q ↦ F q.2)
    lorentzPair S S (-T) x = 0 ∧ lorentzPair S Y (-T) x = 0 := by
  let z := nullPlaneCoords lam T ‖x‖
  let ang := sphereNormalize x
  let S : (ℝ × ℝ) × Space → ℝ := fun q ↦ q.1.1
  let Y : (ℝ × ℝ) × Space → ℝ := fun q ↦ F q.2
  have hs : ContDiffAt ℝ 1 S (z, (ang : Space)) := contDiffAt_fst.comp _ contDiffAt_fst
  have hy : ContDiffAt ℝ 1 Y (z, (ang : Space)) := hF.comp (z, (ang : Space)) contDiffAt_snd
  have h₀ : fderiv ℝ (fun q ↦ S (q, (ang : Space))) z (0, 1) = 0 := by
    change fderiv ℝ (Prod.fst : ℝ × ℝ → ℝ) z (0, 1) = 0
    rw [fderiv_fst]
    rfl
  have hang : sphericalGradientAtRadius (nullSphereRadius lam) (fun y ↦ S (z, y)) ang = 0 := by
    unfold sphericalGradientAtRadius
    have hz : sphericalGradientAt (fun _ : Space ↦ z.1) ang = 0 := by
      apply ext_inner_right ℝ
      intro v
      rw [inner_sphericalGradientAt, fderiv_const_apply, inner_zero_left]
      rfl
    rw [show (fun y ↦ S (z, y)) = (fun _ : Space ↦ z.1) from rfl, hz, smul_zero]
  have hss := scaled_nullPullback_lorentzPair hlam hlam₁ hq hx hs hs
  have hsy := scaled_nullPullback_lorentzPair hlam hlam₁ hq hx hs hy
  dsimp only at hss hsy
  rw [h₀, hang] at hss hsy
  have hY₀ : fderiv ℝ (fun q ↦ Y (q, (ang : Space))) z (0, 1) = 0 := by
    change fderiv ℝ (fun _ : ℝ × ℝ ↦ F (ang : Space)) z (0, 1) = 0
    rw [fderiv_const_apply]
    rfl
  rw [hY₀] at hsy
  have hcancel : lam * (T + ‖x‖) ^ 2 ≠ 0 := mul_ne_zero hlam.ne' (pow_ne_zero 2 hq.ne')
  constructor
  · apply (mul_eq_zero.mp _).resolve_left hcancel
    simpa only [mul_zero, zero_mul, add_zero, sub_zero, inner_zero_left] using hss
  · apply (mul_eq_zero.mp _).resolve_left hcancel
    simpa only [mul_zero, zero_mul, add_zero, sub_zero, inner_zero_left] using hsy

/-- Passing from the null covector `dσ₀` to `dr = 2(da - dσ₀)` yields the
entries `[a,r] = b`, `[r,r] = 4(b-1)`, and `[r,y] = 2[a,y]` of the
normalized Lorentz pairing. -/
theorem outer_null_radial_gram {V : Type*} [AddCommGroup V] [Module ℝ V]
    (P : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (A S Y : V) (b : ℝ)
    (hAA : P A A = 1) (hAS : P A S = 1 - b / 2) (hSA : P S A = P A S)
    (hSS : P S S = 0) (hSY : P S Y = 0) :
    P A ((2 : ℝ) • (A - S)) = b ∧
    P ((2 : ℝ) • (A - S)) ((2 : ℝ) • (A - S)) = 4 * (b - 1) ∧
    P ((2 : ℝ) • (A - S)) Y = 2 * P A Y := by
  simp only [map_smul, map_sub, LinearMap.smul_apply, LinearMap.sub_apply,
    hAA, hAS, hSA, hSS, hSY, smul_eq_mul, sub_zero]
  constructor
  · ring
  · exact ⟨by ring, trivial⟩


/-- The outer symbol controls both components of the scaled momentum, and the
drift differs from the radial linear form by the small coefficient errors. -/
theorem outer_ray_momentum_bounds {α b C D UMax Y : ℝ} (U : E) (p : ℝ × E)
    (hC : 0 < C) (hb : b < 2) (hD : |b - 1| ≤ D)
    (hU : ‖U‖ ≤ UMax) (hY : 0 ≤ Y) (hCY : 1 ≤ C * Y ^ 2) :
    let k := rayFiberK α b C U p
    let Z := (1 + √α * UMax * Y) / (2 - b)
    ‖p.2‖ ≤ Y * k ∧ |p.1| ≤ Z * k ∧
    |rayFiberDrift α b U p - rayFiberRho α b U p| ≤ 2 * (D * Z + √α * UMax * Y) * k := by
  dsimp only
  let k := rayFiberK α b C U p
  let ρ := rayFiberRho α b U p
  let Z := (1 + √α * UMax * Y) / (2 - b)
  have hU₀ : 0 ≤ UMax := (norm_nonneg _).trans hU
  have hsqrt := Real.sqrt_nonneg α
  have hk : 0 ≤ k := Real.sqrt_nonneg _
  have hsq : k ^ 2 = ρ ^ 2 + C * ‖p.2‖ ^ 2 :=
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (mul_nonneg hC.le (sq_nonneg _)))
  have hρ : |ρ| ≤ k := by
    apply (sq_le_sq₀ (abs_nonneg _) hk).mp
    rw [sq_abs, hsq]
    exact le_add_of_nonneg_right (mul_nonneg hC.le (sq_nonneg _))
  have hη : ‖p.2‖ ≤ Y * k := by
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hY hk)).mp
    have hc := mul_le_mul_of_nonneg_right hCY (sq_nonneg k)
    apply le_of_mul_le_mul_left _ hC
    nlinarith only [hc, hsq, sq_nonneg ρ]
  have hi : |⟪U, p.2⟫| ≤ UMax * (Y * k) :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul hU hη (norm_nonneg _) hU₀)
  have hτ : |p.1| ≤ Z * k := by
    have he : (2 - b) * p.1 = ρ + √α * ⟪U, p.2⟫ := by
      rw [show ρ = (2 - b) * p.1 - √α * ⟪U, p.2⟫ from rayFiberRho_apply α b U p]
      ring
    have h := abs_add_le ρ (√α * ⟪U, p.2⟫)
    rw [← he, abs_mul, abs_of_pos (sub_pos.mpr hb), abs_mul, abs_of_nonneg hsqrt] at h
    have hu := mul_le_mul_of_nonneg_left hi hsqrt
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hb)
    calc
      (2 - b) * |p.1| ≤ k + √α * (UMax * (Y * k)) := by linarith only [h, hρ, hu]
      _ = (2 - b) * (Z * k) := by dsimp [Z]; field_simp [sub_ne_zero.mpr hb.ne']
  refine ⟨hη, hτ, ?_⟩
  have he : rayFiberDrift α b U p - rayFiberRho α b U p =
      2 * ((b - 1) * p.1 + √α * ⟪U, p.2⟫) := by
    rw [rayFiberDrift_apply, rayFiberRho_apply]
    ring
  rw [he, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  rw [mul_assoc (2 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc
    _ ≤ |(b - 1) * p.1| + |√α * ⟪U, p.2⟫| := abs_add_le _ _
    _ ≤ D * (Z * k) + √α * (UMax * (Y * k)) := by
      rw [abs_mul, abs_mul, abs_of_nonneg hsqrt]
      exact add_le_add
        (mul_le_mul hD hτ (abs_nonneg _) ((abs_nonneg _).trans hD))
        (mul_le_mul_of_nonneg_left hi hsqrt)
    _ = _ := by ring


/-- The spatial bracket in a parallel round frame has size `O(k/α)` on
a bounded outer slab. The inputs are the coefficient bounds on the two
radial derivatives, the angular derivatives, and the drift. -/
theorem outer_ray_spatial_bracket_bound
    {α k C n b mr Cr etaUmy UCy D M W : ℝ}
    (hα : 0 < α) (hα₁ : α ≤ 1) (hk : 0 < k) (hC : 0 < C)
    (hn : |n| ≤ 1)
    (hmr : |mr| ≤ M * k / α)
    (hmy : |C * etaUmy| ≤ W * k ^ 2)
    (hCsum : |b * Cr + UCy| ≤ D * C / α) :
    |2 * n * mr + C * etaUmy / (√α * k) -
      (1 - n ^ 2) * k / 2 * ((b * Cr + UCy) / C)| ≤
      (2 * M + W + D / 2) * k / α := by
  have hs := Real.sqrt_pos.2 hα
  have hs₁ : √α ≤ 1 := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hα₁
  have hscale : α ≤ √α := by
    calc
      α = √α * √α := (Real.mul_self_sqrt hα.le).symm
      _ ≤ √α := mul_le_of_le_one_right hs.le hs₁
  have hn₂ : 0 ≤ 1 - n ^ 2 := by
    have h := (sq_le_sq₀ (abs_nonneg n) (show (0 : ℝ) ≤ 1 by norm_num)).2 hn
    rw [sq_abs] at h
    linarith only [h]
  have h₁ : |2 * n * mr| ≤ 2 * M * k / α := by
    rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    calc
      2 * |n| * |mr| ≤ (2 * 1) * (M * k / α) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hn (by norm_num)) hmr (abs_nonneg _) (by norm_num)
      _ = _ := by ring
  have h₂ : |C * etaUmy / (√α * k)| ≤ W * k / α := by
    rw [abs_div, abs_of_pos (mul_pos hs hk)]
    have hW : 0 ≤ W * k ^ 2 := (abs_nonneg _).trans hmy
    calc
      _ ≤ (W * k ^ 2) / (√α * k) := div_le_div_of_nonneg_right hmy (by positivity)
      _ ≤ (W * k ^ 2) / (α * k) :=
        div_le_div_of_nonneg_left hW (mul_pos hα hk) (mul_le_mul_of_nonneg_right hscale hk.le)
      _ = _ := by field_simp [hk.ne']
  have h₃ : |(1 - n ^ 2) * k / 2 * ((b * Cr + UCy) / C)| ≤ (D / 2) * k / α := by
    have hA : 0 ≤ (1 - n ^ 2) * k / 2 := by positivity
    rw [abs_mul, abs_of_nonneg hA, abs_div, abs_of_pos hC]
    calc
      _ ≤ (k / 2) * ((D * C / α) / C) :=
        mul_le_mul (by nlinarith only [mul_nonneg (sq_nonneg n) hk.le])
          (div_le_div_of_nonneg_right hCsum hC.le) (by positivity) (by positivity)
      _ = _ := by field_simp [hC.ne']
  have hs' : |(2 * n * mr + C * etaUmy / (√α * k)) -
      (1 - n ^ 2) * k / 2 * ((b * Cr + UCy) / C)| ≤
      |2 * n * mr + C * etaUmy / (√α * k)| +
      |(1 - n ^ 2) * k / 2 * ((b * Cr + UCy) / C)| := by
    rw [sub_eq_add_neg (2 * n * mr + C * etaUmy / (√α * k)), ← abs_neg
      ((1 - n ^ 2) * k / 2 * ((b * Cr + UCy) / C))]
    exact abs_add_le _ _
  calc
    _ ≤ (|2 * n * mr| + |C * etaUmy / (√α * k)|) +
      |(1 - n ^ 2) * k / 2 * ((b * Cr + UCy) / C)| :=
      hs'.trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ 2 * M * k / α + W * k / α + (D / 2) * k / α := add_le_add (add_le_add h₁ h₂) h₃
    _ = _ := by ring


/-- In the negative control branch, the small almost-tangent ray crosses the
outer edge in time at most `A * α`. The sum and angular norm estimates are
deduced here from their equations and the outer coefficient bounds. -/
theorem outer_almost_tangent_crossing
    {κ r k ρ Q eta C b v R τ bracket ka ma Cy byη Uyη : ℝ → ℝ}
    {α δ A K Y CMax D V P RMax BV BH BT BM Z BY₁ BY₂ BY₃ : ℝ}
    (hα : 0 < α) (hα₁ : α ≤ 1) (hA : 0 < A)
    (hK : 4 ≤ K) (hY : 0 ≤ Y) (hRMax : 0 < RMax)
    (hBY₁ : 0 ≤ BY₁) (hBY₂ : 0 ≤ BY₂) (hBY₃ : 0 ≤ BY₃)
    (hBQ : 0 ≤ BV * BH + 2 * BT + 2 * (1 + BM))
    (hBY : 0 ≤ BY₁ * Y ^ 2 / 2 + 3 * (BY₂ * Z + BY₃) + 2 * Y)
    (hCMax : 4 * CMax * Y ^ 2 ≤ K - 4)
    (hQsmall : (BV * BH + 2 * BT + 2 * (1 + BM)) * K * (A * α) ≤ 1 / 4)
    (hYsmall : (BY₁ * Y ^ 2 / 2 + 3 * (BY₂ * Z + BY₃) + 2 * Y) * K * (A * α) / √α ≤ Y / 2)
    (hD : D ≤ 1) (hV : 2 * D + 2 * V ≤ (1 / (4 * K)) / 2)
    (hP : P * √α ≤ (1 / (4 * K)) / 4)
    (hT : 17 * (α * RMax) < 2 * (1 / (4 * K)) * (A * α))
    (hκ : Continuous κ) (hk : Continuous k)
    (hκac : ∀ s, AbsolutelyContinuousOnInterval κ 0 s)
    (hQac : ∀ s, AbsolutelyContinuousOnInterval Q 0 s)
    (hηac : ∀ s, AbsolutelyContinuousOnInterval eta 0 s)
    (hkpos : ∀ s, 0 < k s)
    (hstart : -(1 / 8) ≤ κ 0 ∧ κ 0 ≤ 2)
    (htangent : |ρ 0 / k 0| ≤ 1 / 8)
    (hC₀ : 4 ≤ C 0 * Y ^ 2)
    (hsmall : K * k 0 < 1 / 8)
    (hδ : |δ| ≤ 1)
    (hcoeff : ∀ s, κ s ∈ Icc (-(1 / 8)) 3 →
      0 < C s ∧ C s ≤ CMax ∧ 0 ≤ eta s ∧
      k s ^ 2 = ρ s ^ 2 + C s * eta s ^ 2 ∧ |Q s - k s - ρ s| ≤ k s / (4 * K))
    (hODE : ∀ᵐ s, κ s ∈ Icc (-(1 / 8)) 3 → k s < 1 / 8 →
      deriv Q s = (1 + v s) * bracket s - v s * (ka s + ma s) + δ * v s * Q s ∧
      deriv eta s = -Cy s * eta s ^ 2 / (2 * √α * k s) +
        (ρ s / k s + v s) * (byη s * τ s / √α + Uyη s) + δ * v s * eta s ∧
      HasDerivAt r ((2 - b s) * (ρ s / k s) - v s * b s) s ∧
      |b s - 1| ≤ D ∧ |v s + 1| ≤ V ∧ 0 < R s ∧ R s ≤ RMax ∧
      |deriv r s + α * R s * deriv κ s| ≤ P * √α)
    (hderivCoeff : ∀ᵐ s, κ s ∈ Icc (-(1 / 8)) 3 → k s < 1 / 8 →
      |v s + 1| ≤ BV * α ∧ |v s| ≤ 2 ∧ |bracket s| ≤ BH * k s / α ∧
      |ka s| + |ma s| ≤ BT * k s ∧ |Q s - k s| ≤ BM * k s ∧
      |τ s| ≤ Z * k s ∧ |eta s| ≤ Y * k s ∧
      |Cy s| ≤ BY₁ ∧ |byη s| ≤ BY₂ ∧ |Uyη s| ≤ BY₃ * k s) :
    ∃ s ∈ Icc 0 (A * α), κ s < -(1 / 8) ∧ ∃ t ∈ Icc 0 s, κ t = -(1 / 8) := by
  have hκ₀ : κ 0 ∈ Icc (-(1 / 8)) 3 := ⟨hstart.1, hstart.2.trans (by norm_num)⟩
  obtain ⟨hCpos, _, hη₀, hk₀, hm₀⟩ := hcoeff 0 hκ₀
  have hm₀' : |Q 0 - k 0 - ρ 0| ≤ k 0 / 8 := hm₀.trans
    (div_le_div_of_nonneg_left (hkpos 0).le (by norm_num) (by linarith only [hK]))
  have hinit₀ := outer_small_ray_initial (m := Q 0 - k 0)
    (hkpos 0) hY hη₀ hC₀ hCpos hk₀ htangent hm₀'
  have hinit : 3 / 4 * k 0 ≤ Q 0 ∧ Q 0 ≤ 3 / 2 * k 0 ∧ eta 0 ≤ Y / 2 * k 0 := by
    simpa only [add_sub_cancel] using hinit₀
  apply outer_small_ray_exit (r := r) (b := b) (v := v) (R := R) hα hA hK hY hRMax hBQ hBY hCMax hQsmall hYsmall hD hV hP hT
    hκ hk hκac hQac hηac hkpos hstart hinit hsmall
  · intro s hs
    obtain ⟨hCpos, hCup, hη, hsq, hm⟩ := hcoeff s hs
    exact ⟨hCpos.le, hCup, hη, hsq, hm⟩
  · filter_upwards [hODE, hderivCoeff] with s hRay hLocal hs ht
    obtain ⟨hQ, hη, hrest⟩ := hRay hs ht
    obtain ⟨hvc, hv, hbr, htder, hm, hτ, heta, hcY, hbY, huY⟩ := hLocal hs ht
    have hn : |ρ s / k s| ≤ 1 := by
      obtain ⟨hCpos, _, _, hsq, _⟩ := hcoeff s hs
      rw [abs_div, abs_of_pos (hkpos s), div_le_one (hkpos s)]
      apply (sq_le_sq₀ (abs_nonneg _) (hkpos s).le).mp
      rw [sq_abs, hsq]
      exact le_add_of_nonneg_right (mul_nonneg hCpos.le (sq_nonneg _))
    have hQest := outer_ray_sum_deriv_bound hα (hkpos s).le hvc hv hbr htder hm hδ
    have hηest := outer_ray_angular_norm_deriv_bound hα hα₁ (hkpos s) hY
      hBY₁ hBY₂ hBY₃ hn hv hδ hτ heta hcY hbY huY
    rw [hQ, hη]
    exact ⟨by simpa only [add_sub_cancel] using hQest, hηest, hrest⟩

end NLW
