module

public import NLW.Angular.RoundSlowCauchy
public import NLW.Angular.InverseWords
public import NLW.Angular.RoundDiskSobolev
import NLW.Angular.SymmetricCompact
import NLW.Angular.HeatRegularity
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Compact limits for the round slow polynomial scheme -/

public section

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

namespace NLW

local instance : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

local instance : sphereProb.IsOpenPosMeasure := by
  unfold sphereProb
  apply Measure.isOpenPosMeasure_smul
  exact ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)

/-- The time primitive for the round slow mass, with the constant graph shift
absorbed into `c`. -/
@[expose] noncomputable def roundSlowMassPrimitive (c t r w : ℝ) : ℝ :=
  Real.log ((r + w) / r) + (t - 1 - c) * w

/-- The explicit time dependence of the primitive cancels the reaction and
adds the velocity perturbation to the right-hand side. -/
theorem hasDerivWithinAt_roundSlowMassPrimitive {I : Set ℝ} {c t r' w' : ℝ}
    {r w : ℝ → ℝ} (hr : HasDerivWithinAt r r' I t)
    (hw : HasDerivWithinAt w w' I t) (hr₀ : r t ≠ 0) (hR : r t + w t ≠ 0) :
    HasDerivWithinAt (fun s => roundSlowMassPrimitive c s (r s) (w s))
      ((1 / (r t + w t) - 1 + t - c) * w' -
        r' / ((r t + w t) * r t) * w t + w t) I t := by
  have hlog := (((hr.add hw).div hr hr₀).log (div_ne_zero hR hr₀))
  have htime : HasDerivWithinAt (fun s : ℝ => s - 1 - c) 1 I t :=
    (((hasDerivAt_id t).sub_const 1).sub_const c).hasDerivWithinAt
  convert hlog.add (htime.mul hw) using 1
  · funext s
    change Real.log ((r s + w s) / r s) + (s - 1 - c) * w s =
      Real.log ((r s + w s) / r s) + (s - 1 - c) * w s
    rfl
  · change _ = ((r' + w') * r t - (r t + w t) * r') / r t ^ 2 /
        ((r t + w t) / r t) + (1 * w t + (t - 1 - c) * w')
    field_simp
    ring

private theorem tendsto_slice_continuousMap {T : Type*} {u : ℕ → T → C(UnitSphere, ℝ)}
    {v : T → C(UnitSphere, ℝ)}
    (h : TendstoUniformly (fun n (q : T × UnitSphere) => u n q.1 q.2)
      (fun q => v q.1 q.2) atTop) (t : T) :
    Tendsto (fun n => u n t) atTop (𝓝 (v t)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hh := (Metric.tendstoUniformly_iff.mp h) (ε / 2) (half_pos hε)
  filter_upwards [hh] with n hn
  apply lt_of_le_of_lt ((ContinuousMap.dist_le (half_pos hε).le).mpr fun x => ?_)
    (half_lt_self hε)
  rw [dist_comm]
  exact (hn (t, x)).le

/-- Uniform limits of polynomial projections recover the original continuous
trace pointwise, including on the boundary of any disk. -/
theorem roundPolynomialTrial_initial_trace {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (u : ℕ → C(UnitSphere, ℝ)) (u₀ v : C(UnitSphere, ℝ))
    (hproj : ∀ n, ContinuousMap.toLp (E := ℝ) 2 sphereProb ℝ (u n) =
      (roundPolynomialTrial n).starProjection (ContinuousMap.toLp (E := ℝ) 2 sphereProb ℝ u₀))
    (hconv : TendstoUniformly (fun n x => u (φ n) x) v atTop) :
    v = u₀ := by
  let L := ContinuousMap.toLp (E := ℝ) 2 sphereProb ℝ
  have hc : Tendsto (fun n => u (φ n)) atTop (𝓝 v) := by
    exact tendsto_slice_continuousMap (u := fun n (_ : Unit) => u (φ n))
      (v := fun _ => v) (hconv.comp Prod.snd) ()
  have h₁ := (L.continuous.tendsto v).comp hc
  have h₂ := (tendsto_roundPolynomialTrial_starProjection (L u₀)).comp hφ.tendsto_atTop
  have he : L v = L u₀ := by
    apply tendsto_nhds_unique h₁
    exact h₂.congr (fun n => (hproj (φ n)).symm)
  exact ContinuousMap.toLp_injective (E := ℝ) sphereProb he

/-- Continuous spherical fields are determined by pairings with the fixed
polynomial test functions of every degree. -/
theorem roundPolynomialTrial_eq_of_inner_eq (u v : C(UnitSphere, ℝ))
    (h : ∀ m (p : Lp ℝ 2 sphereProb), p ∈ roundPolynomialTrial m →
      inner ℝ (ContinuousMap.toLp (E := ℝ) 2 sphereProb ℝ u) p =
        inner ℝ (ContinuousMap.toLp (E := ℝ) 2 sphereProb ℝ v) p) :
    u = v := by
  let L := ContinuousMap.toLp (E := ℝ) 2 sphereProb ℝ
  let d := L u - L v
  have hc : IsClosed {p : Lp ℝ 2 sphereProb | inner ℝ d p = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have hmem : (⋃ m : ℕ, (roundPolynomialTrial m : Set (Lp ℝ 2 sphereProb))) ⊆
      {p | inner ℝ d p = 0} := by
    intro p hp
    obtain ⟨m, hm⟩ := mem_iUnion.mp hp
    exact (inner_sub_left _ _ _).trans (sub_eq_zero.mpr (h m p hm))
  have hd : inner ℝ d d = 0 :=
    closure_minimal hmem hc (dense_iUnion_roundPolynomialTrial d)
  exact ContinuousMap.toLp_injective (E := ℝ) sphereProb (sub_eq_zero.mp (inner_self_eq_zero.mp hd))

/-- Tests in a fixed trial space become available along any strictly
increasing sequence of degrees. Uniform convergence thus upgrades the
projected equality to equality of continuous spherical fields. -/
theorem roundPolynomialTrial_eq_of_tendstoUniformly_projection {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (u v : ℕ → C(UnitSphere, ℝ)) (U V : C(UnitSphere, ℝ))
    (hu : TendstoUniformly (fun n x => u n x) U atTop)
    (hv : TendstoUniformly (fun n x => v n x) V atTop)
    (h : ∀ n, (roundPolynomialTrial (φ n)).starProjection
        (ContinuousMap.toLp (E := ℝ) 2 sphereProb ℝ (u n)) =
      (roundPolynomialTrial (φ n)).starProjection (ContinuousMap.toLp (E := ℝ) 2 sphereProb ℝ (v n))) :
    U = V := by
  let L := ContinuousMap.toLp (E := ℝ) 2 sphereProb ℝ
  have hc (g : ℕ → C(UnitSphere, ℝ)) (G : C(UnitSphere, ℝ))
      (hg : TendstoUniformly (fun n x => g n x) G atTop) :
      Tendsto (fun n => L (g n)) atTop (𝓝 (L G)) :=
    (L.continuous.tendsto G).comp
      (tendsto_slice_continuousMap (u := fun n (_ : Unit) => g n)
        (v := fun _ => G) (hg.comp Prod.snd) ())
  apply roundPolynomialTrial_eq_of_inner_eq
  intro m p hp
  apply tendsto_nhds_unique ((hc u U hu).inner tendsto_const_nhds)
  apply ((hc v V hv).inner tendsto_const_nhds).congr'
  filter_upwards [hφ.tendsto_atTop.eventually_ge_atTop m] with n hn
  have hp' := monotone_roundPolynomialTrial hn hp
  have he (a : Lp ℝ 2 sphereProb) :
      inner ℝ a p = inner ℝ ((roundPolynomialTrial (φ n)).starProjection a) p :=
    sub_eq_zero.mp ((inner_sub_left _ _ _).symm.trans
      ((roundPolynomialTrial (φ n)).starProjection_inner_eq_zero a p hp'))
  change inner ℝ (L (v n)) p = inner ℝ (L (u n)) p
  rw [he (L (v n)), he (L (u n)), h n]

private theorem continuous_roundSlow_rotPlane (i j : Fin 3) (hij : i ≠ j) (x : UnitSphere) :
    Continuous (fun s : ℝ => sphereMap (rotPlane i j hij s) x) :=
  ((continuous_rot_plane i j hij).comp (continuous_id.prodMk continuous_const)).subtype_mk _

/-- A uniformly convergent smooth restriction and its uniformly convergent
rotation derivative satisfy the same flow derivative identity in the limit. -/
theorem hasDerivAt_rotPlane_of_tendstoUniformly {u : ℕ → Space → ℝ}
    (hs : ∀ n, ContDiff ℝ ∞ (u n)) {U V : UnitSphere → ℝ} (hV : Continuous V)
    (i j : Fin 3) (hij : i ≠ j)
    (hu : TendstoUniformly (fun n (x : UnitSphere) => u n x) U atTop)
    (hv : TendstoUniformly (fun n (x : UnitSphere) => angularDerivative i j (u n) x) V atTop)
    (x : UnitSphere) (s : ℝ) :
    HasDerivAt (fun t => U (sphereMap (rotPlane i j hij t) x))
      (V (sphereMap (rotPlane i j hij s) x)) s := by
  let γ (t : ℝ) := sphereMap (rotPlane i j hij t) x
  have hγ : Continuous γ := continuous_roundSlow_rotPlane i j hij x
  have hVγ : Continuous (fun t => V (γ t)) := hV.comp hγ
  have he (t : ℝ) : U (γ t) = U (γ 0) + ∫ a in 0..t, V (γ a) := by
    have hl : TendstoUniformlyOn (fun n a => angularDerivative i j (u n) (γ a))
        (fun a => V (γ a)) atTop (uIcc 0 t) := (hv.comp γ).tendstoUniformlyOn
    have hlim := hl.tendsto_intervalIntegral_of_continuousOn (μ := volume)
      (Eventually.of_forall fun n =>
        ((contDiff_angular_derivative (hs n) i j).continuous.comp
          (continuous_subtypeVal.comp hγ)).continuousOn)
    have hFTC (n : ℕ) :
        (∫ a in 0..t, angularDerivative i j (u n) (γ a)) = u n (γ t) - u n (γ 0) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun a _ => hasDerivAt_restrict_rotPlane (hs n) i j hij x a)
        (((contDiff_angular_derivative (hs n) i j).continuous.comp
          (continuous_subtypeVal.comp hγ)).intervalIntegrable 0 t)
    have heq := tendsto_nhds_unique (hlim.congr fun n => hFTC n)
      ((hu.tendsto_at (γ t)).sub (hu.tendsto_at (γ 0)))
    linarith only [heq]
  change HasDerivAt (fun t => U (γ t)) (V (γ s)) s
  have hf : (fun t => U (γ t)) = (fun t => U (γ 0) + ∫ a in 0..t, V (γ a)) := funext he
  rw [hf]
  exact (intervalIntegral.integral_hasDerivAt_right (hVγ.intervalIntegrable 0 s)
    hVγ.stronglyMeasurable.stronglyMeasurableAtFilter hVγ.continuousAt).const_add _

/-- Uniform bounds and separate Lipschitz bounds on the compact time–sphere
product give one subsequence for every retained rotation coefficient. -/
theorem exists_subseq_roundSlow_rotation_jets {ι : Type*} [Countable ι] {a b : ℝ}
    (u : ℕ → ↥(Icc a b) × UnitSphere → ι → ℝ) (B : ι → ℝ) (L M : ι → ℝ≥0)
    (hb : ∀ n q k, ‖u n q k‖ ≤ B k)
    (ht : ∀ n x k, LipschitzWith (L k) (fun t => u n (t, x) k))
    (hx : ∀ n t k, LipschitzWith (M k) (fun x => u n (t, x) k)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ v : ↥(Icc a b) × UnitSphere → ι → ℝ,
      (∀ k, Continuous (fun q => v q k)) ∧
      ∀ k, TendstoUniformly (fun n q => u (φ n) q k) (fun q => v q k) atTop := by
  let : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  apply exists_subseq_tendstoUniformly_coefficients u B hb
  intro k
  apply Metric.uniformEquicontinuous_iff.mpr
  intro ε hε
  let C : ℝ := (L k : ℝ) + M k
  have hC : 0 ≤ C := add_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
  have hC1 : 0 < C + 1 := by linarith
  refine ⟨ε / (C + 1), div_pos hε hC1, fun q r hqr n => ?_⟩
  have hδ : dist q r * (C + 1) < ε := (lt_div_iff₀ hC1).mp hqr
  apply lt_of_le_of_lt _ hδ
  calc
    dist (u n q k) (u n r k) ≤
        dist (u n q k) (u n (r.1, q.2) k) + dist (u n (r.1, q.2) k) (u n r k) :=
      dist_triangle _ _ _
    _ ≤ (L k : ℝ) * dist q.1 r.1 + (M k : ℝ) * dist q.2 r.2 :=
      add_le_add ((ht n q.2 k).dist_le_mul _ _) ((hx n r.1 k).dist_le_mul _ _)
    _ ≤ C * dist q r := by
      dsimp only [C]
      rw [add_mul, Prod.dist_eq]
      exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (NNReal.coe_nonneg _))
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (NNReal.coe_nonneg _))
    _ ≤ dist q r * (C + 1) := by nlinarith only [dist_nonneg (x := q) (y := r)]

private theorem lipschitz_roundSlow_of_rotation_bound {F : Space → ℝ}
    (hF : ContDiff ℝ ∞ F) {J : ℝ} (hJ : 0 < J) (w : List (Fin 3 × Fin 3))
    {B : ℝ≥0} (hb : ∀ x : UnitSphere, ‖scaledAngularWord J w F x‖ ≤ B)
    (hd : ∀ ij (x : UnitSphere), ‖scaledAngularWord J (ij :: w) F x‖ ≤ B) :
    LipschitzWith (18 * ⟨J, hJ.le⟩ * B + 4 * B)
      (fun x : UnitSphere => scaledAngularWord J w F x) := by
  let f : Space → ℝ := normalizedSphereWord J (fun _ (y : UnitSphere) => F y) w 0
  have hf (x : UnitSphere) : f x = scaledAngularWord J w F x := by
    simp only [f, normalizedSphereWord, sphereNormalize_coe, scaledSphereWord_restrict J w hF]
  have hdiff (z : Space) (hz : 1 / 2 < ‖z‖) :=
    hasFDerivAt_normalizedSphereWord_space (u := fun _ (y : UnitSphere) => F y) (t := 0)
      hJ hF (fun _ => rfl) w (norm_ne_zero_iff.mp (by linarith only [hz]))
  have hD (z : Space) (hz : 1 / 2 < ‖z‖) : ‖fderiv ℝ f z‖ ≤ 18 * J * B := by
    rw [(hdiff z hz).fderiv]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin 3 × Fin 3, (B : ℝ) * (2 * J) := by
        apply Finset.sum_le_sum
        intro ij _
        rw [norm_smul, normalizedSphereWord, scaledSphereWord_restrict J _ hF]
        apply mul_le_mul (hd ij (sphereNormalize z)) _ (norm_nonneg _) B.coe_nonneg
        let e : Space →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) ij.2
        have hE : ‖e‖ ≤ 1 := e.opNorm_le_bound zero_le_one fun v => by
          simpa only [e, PiLp.proj_apply, one_mul] using PiLp.norm_apply_le v ij.2
        have hi : ‖z‖⁻¹ ≤ 2 := by
          simpa using inv_anti₀ (show (0 : ℝ) < 1 / 2 by norm_num) hz.le
        have hc : |(sphereNormalize z : Space) ij.1| ≤ 1 := by
          simpa only [Real.norm_eq_abs, norm_sphereNormalize] using
            PiLp.norm_apply_le (sphereNormalize z : Space) ij.1
        change ‖(J * ‖z‖⁻¹ * (sphereNormalize z : Space) ij.1) • e‖ ≤ _
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hJ.le (by positivity))]
        calc
          _ ≤ (J * 2 * 1) * 1 := by gcongr
          _ = _ := by ring
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, nsmul_eq_mul]; push_cast; ring
  apply LipschitzWith.of_dist_le_mul
  intro x y
  change dist (scaledAngularWord J w F x) (scaledAngularWord J w F y) ≤
    (18 * J * (B : ℝ) + 4 * B) * dist (x : Space) (y : Space)
  by_cases h : dist (x : Space) (y : Space) < 1 / 2
  · have hn (z : Space) (hz : z ∈ ball (x : Space) (1 / 2)) : 1 / 2 < ‖z‖ := by
      have hh := norm_sub_norm_le (x : Space) z
      rw [mem_sphere_zero_iff_norm.mp x.property, ← dist_eq_norm] at hh
      rw [mem_ball, dist_comm] at hz
      linarith only [hh, hz]
    have hm := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z hz => (hdiff z (hn z hz)).differentiableAt)
      (fun z hz => hD z (hn z hz)) (convex_ball (x : Space) (1 / 2))
      (mem_ball_self (by norm_num)) (show (y : Space) ∈ ball (x : Space) (1 / 2) by
        rwa [mem_ball, dist_comm])
    change ‖f y - f x‖ ≤ _ at hm
    rw [hf x, hf y, ← dist_eq_norm, ← dist_eq_norm, dist_comm (y : Space)] at hm
    rw [dist_comm (scaledAngularWord J w F x)]
    exact hm.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) dist_nonneg)
  · calc
      _ ≤ 2 * (B : ℝ) := by
        rw [dist_eq_norm, two_mul]
        exact (norm_sub_le _ _).trans (add_le_add (hb x) (hb y))
      _ ≤ (18 * J * (B : ℝ) + 4 * B) * dist (x : Space) (y : Space) := by
        calc
          _ = (4 * (B : ℝ)) * (1 / 2) := by ring
          _ ≤ _ := mul_le_mul (le_add_of_nonneg_left (by positivity))
            (le_of_not_gt h) (by positivity) (by positivity)

/-- Spare spatial rotation words and lower-order time derivative bounds give
joint compactness of any fixed finite order of retained spherical words. -/
theorem exists_subseq_roundSlow_scaledAngularWord {a b J : ℝ} (hJ : 0 < J) (m : ℕ)
    (u : ℕ → ℝ → Space → ℝ) (B D : ℝ≥0)
    (hs : ∀ n t, ContDiff ℝ ∞ (u n t))
    (hb : ∀ n t, t ∈ Icc a b → ∀ w : List (Fin 3 × Fin 3), w.length ≤ m + 1 →
      ∀ x : UnitSphere, ‖scaledAngularWord J w (u n t) x‖ ≤ B)
    (ht : ∀ n (x : UnitSphere) (w : List (Fin 3 × Fin 3)), w.length ≤ m →
      ∀ t ∈ Icc a b, ∃ d : ℝ, ‖d‖ ≤ D ∧
        HasDerivWithinAt (fun s => scaledAngularWord J w (u n s) x) d (Icc a b) t) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ v : ↥(Icc a b) × UnitSphere → {w : List (Fin 3 × Fin 3) // w.length ≤ m} → ℝ,
        (∀ w, Continuous (fun q => v q w)) ∧
        ∀ w, TendstoUniformly (fun n (q : ↥(Icc a b) × UnitSphere) =>
          scaledAngularWord J w.val (u (φ n) q.1) q.2) (fun q => v q w) atTop := by
  apply exists_subseq_roundSlow_rotation_jets
    (fun n (q : ↥(Icc a b) × UnitSphere) (w : {w : List (Fin 3 × Fin 3) // w.length ≤ m}) =>
      scaledAngularWord J w (u n q.1) q.2) (fun _ => (B : ℝ)) (fun _ => D)
    (fun _ => 18 * ⟨J, hJ.le⟩ * B + 4 * B)
  · exact fun n q w => hb n q.1 q.1.property w (by omega) q.2
  · intro n x w
    choose d hd hder using ht n x w w.property
    let v (t : ℝ) := if h : t ∈ Icc a b then d t h else 0
    have hh := (convex_Icc a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (C := D) (f' := v) (fun t ht => by simpa only [v, dite_eq_left ht] using hder t ht)
      (fun t ht => by exact_mod_cast (show ‖v t‖ ≤ (D : ℝ) by
        simpa only [v, dite_eq_left ht] using hd t ht))
    exact fun s t => hh s.property t.property
  · intro n t w
    refine lipschitz_roundSlow_of_rotation_bound (hs n t) hJ w
      (hb n t t.property w (by omega)) (fun ij => hb n t t.property (ij :: w) ?_)
    simpa only [List.length_cons] using Nat.add_le_add_right w.property 1

/-- A projected pointwise derivative identity can be integrated in the common
spherical energy space. The time derivative itself need not converge. -/
theorem roundPolynomialTrial_projected_integral {a b : ℝ} (n : ℕ)
    (P G F : ℝ → C(UnitSphere, ℝ))
    (hG : ContinuousOn G (Icc a b)) (hF : ContinuousOn F (Icc a b))
    (hd : ∀ t ∈ Icc a b, ∀ x,
      HasDerivWithinAt (fun s => P s x) (G t x) (Icc a b) t)
    (hproj : ∀ t ∈ Icc a b, (roundPolynomialTrial n).starProjection
      (ContinuousMap.toLp (E := ℝ) 2 sphereProb ℝ (G t)) =
      (roundPolynomialTrial n).starProjection (ContinuousMap.toLp (E := ℝ) 2 sphereProb ℝ (F t)))
    {t : ℝ} (ht : t ∈ Icc a b) :
    (roundPolynomialTrial n).starProjection (ContinuousMap.toLp (E := ℝ) 2 sphereProb ℝ
      (P t - P a)) = (roundPolynomialTrial n).starProjection
      (ContinuousMap.toLp (E := ℝ) 2 sphereProb ℝ (∫ s in a..t, F s)) := by
  have hsub : uIcc a t ⊆ Icc a b := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2
  have hGi : IntervalIntegrable G volume a t := (hG.mono hsub).intervalIntegrable
  have hFi : IntervalIntegrable F volume a t := (hF.mono hsub).intervalIntegrable
  have he : P t - P a = ∫ s in a..t, G s := by
    ext x
    change P t x - P a x = ContinuousMap.evalCLM ℝ x (∫ s in a..t, G s)
    rw [← (ContinuousMap.evalCLM ℝ x).intervalIntegral_comp_comm hGi]
    apply Eq.symm
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    · exact fun s hs => (hd s (Icc_subset_Icc_right ht.2 hs) x).continuousWithinAt.mono
        (Icc_subset_Icc_right ht.2)
    · intro s hs
      have hs' : s ∈ Icc a b := ⟨hs.1.le, hs.2.le.trans ht.2⟩
      exact (hd s hs' x).hasDerivAt (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))
    · exact (((ContinuousMap.evalCLM ℝ x).continuous.comp_continuousOn hG).mono hsub).intervalIntegrable
  let L := (roundPolynomialTrial n).starProjection.comp (ContinuousMap.toLp (E := ℝ) 2 sphereProb ℝ)
  change L (P t - P a) = L (∫ s in a..t, F s)
  rw [he, ← L.intervalIntegral_comp_comm hGi, ← L.intervalIntegral_comp_comm hFi]
  exact intervalIntegral.integral_congr fun s hs => hproj s (hsub hs)

/-- Density of fixed polynomial tests recovers the pointwise time integral
identity for a uniformly convergent sequence of primitives and sources. -/
theorem roundPolynomialTrial_integral_limit {a b : ℝ} {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (P F : ℕ → ℝ → C(UnitSphere, ℝ)) (U V : ℝ → C(UnitSphere, ℝ))
    (hF : ∀ n, ContinuousOn (F n) (Icc a b)) (hV : ContinuousOn V (Icc a b))
    (hPconv : TendstoUniformlyOn P U atTop (Icc a b))
    (hFconv : TendstoUniformlyOn F V atTop (Icc a b))
    (hproj : ∀ n t, t ∈ Icc a b →
      (roundPolynomialTrial (φ n)).starProjection (ContinuousMap.toLp (E := ℝ) 2 sphereProb ℝ
        (P n t - P n a)) = (roundPolynomialTrial (φ n)).starProjection
        (ContinuousMap.toLp (E := ℝ) 2 sphereProb ℝ (∫ s in a..t, F n s))) :
    ∀ t ∈ Icc a b, ∀ x : UnitSphere, U t x - U a x = ∫ s in a..t, V s x := by
  intro t ht x
  have ha : a ∈ Icc a b := left_mem_Icc.mpr (ht.1.trans ht.2)
  have hs : uIcc a t ⊆ Icc a b := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2
  have h₁ := (hPconv.tendsto_at ht).sub (hPconv.tendsto_at ha)
  have h₂ := (hFconv.mono hs).tendsto_intervalIntegral_of_continuousOn (μ := volume)
    (Eventually.of_forall fun n => (hF n).mono hs)
  have huniform {Z : ℕ → C(UnitSphere, ℝ)} {z : C(UnitSphere, ℝ)}
      (hz : Tendsto Z atTop (𝓝 z)) : TendstoUniformly (fun n x => Z n x) z atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hz ε hε] with n hn y
    rw [dist_comm]
    exact ((ContinuousMap.dist_le dist_nonneg).mp le_rfl y).trans_lt hn
  have he := roundPolynomialTrial_eq_of_tendstoUniformly_projection hφ _ _ _ _
    (huniform h₁) (huniform h₂) (fun n => hproj n t ht)
  have hi := ((ContinuousMap.evalCLM ℝ x).intervalIntegral_comp_comm (μ := volume)
    ((hV.mono hs).intervalIntegrable)).symm
  exact (congrArg (fun F : C(UnitSphere, ℝ) => F x) he).trans hi

/-- Nonzero mass lets a continuous velocity be recovered differentiably from
its time primitive. The derivative identity is valid within the time slab. -/
theorem hasDerivWithinAt_of_roundSlowMassPrimitive {I : Set ℝ}
    {c t k : ℝ} {r w P : ℝ → ℝ} (ht : t ∈ I) (hu : UniqueDiffWithinAt ℝ I t)
    (hr : ContDiffAt ℝ 1 r t) (hw : ContinuousWithinAt w I t)
    (hr₀ : r t ≠ 0) (hR : r t + w t ≠ 0)
    (hA : 0 < 1 / (r t + w t) - 1 + t - c)
    (hP : HasDerivWithinAt P k I t)
    (he : EqOn P (fun s => roundSlowMassPrimitive c s (r s) (w s)) I) :
    HasDerivWithinAt w
      ((k + deriv r t / ((r t + w t) * r t) * w t - w t) /
        (1 / (r t + w t) - 1 + t - c)) I t := by
  let A := 1 / (r t + w t) - 1 + t - c
  let z := ((t, P t), w t)
  let F (q : (ℝ × ℝ) × ℝ) := roundSlowMassPrimitive c q.1.1 (r q.1.1) q.2 - q.1.2
  have hrF : ContDiffAt ℝ 1 (fun q : (ℝ × ℝ) × ℝ => r q.1.1) z :=
    hr.comp z (contDiff_fst.contDiffAt.comp z contDiff_fst.contDiffAt)
  have hF : ContDiffAt ℝ 1 F z := by
    have hdiv := (hrF.add contDiff_snd.contDiffAt).div hrF hr₀
    have hl := hdiv.log (div_ne_zero hR hr₀)
    have htime : ContDiffAt ℝ 1 (fun q : (ℝ × ℝ) × ℝ => q.1.1 - 1 - c) z :=
      ((contDiff_fst.contDiffAt.comp z contDiff_fst.contDiffAt).sub contDiffAt_const).sub
        contDiffAt_const
    exact (hl.add (htime.mul contDiff_snd.contDiffAt)).sub
      (contDiff_snd.contDiffAt.comp z contDiff_fst.contDiffAt)
  have hstrict := hF.hasStrictFDerivAt_fderiv one_ne_zero
  have hpartial : (fderiv ℝ F z ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ) =
      A • ContinuousLinearMap.id ℝ ℝ := by
    have hcurve : HasDerivAt (fun y : ℝ => ((t, P t), y))
        ((0, 0), 1) (w t) := (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
    have hp : HasDerivAt (fun y => F ((t, P t), y)) A (w t) := by
      have hlog := (((hasDerivAt_const (w t) (r t)).add (hasDerivAt_id (w t))).div_const
        (r t)).log (div_ne_zero hR hr₀)
      convert (hlog.add ((hasDerivAt_id (w t)).const_mul (t - 1 - c))).sub_const (P t) using 1
      · rfl
      · change A = (0 + 1) / r t / ((r t + w t) / r t) + (t - 1 - c) * 1
        dsimp [A]
        field_simp
        ring
    have hone := (hstrict.hasFDerivAt.comp_hasDerivAt (w t) hcurve).unique hp
    apply ContinuousLinearMap.ext
    intro y
    change fderiv ℝ F z ((0, 0), y) = A * y
    rw [show ((0, 0), y) = y • (((0, 0), 1) : (ℝ × ℝ) × ℝ) by simp, map_smul, hone]
    exact mul_comm _ _
  have hInv : (fderiv ℝ F z ∘L ContinuousLinearMap.inr ℝ (ℝ × ℝ) ℝ).IsInvertible := by
    rw [hpartial]
    apply ContinuousLinearMap.IsInvertible.of_inverse (g := A⁻¹ • ContinuousLinearMap.id ℝ ℝ)
    · ext
      change A * (A⁻¹ * 1) = 1
      rw [mul_one, mul_inv_cancel₀ hA.ne']
    · ext
      change A⁻¹ * (A * 1) = 1
      rw [mul_one, inv_mul_cancel₀ hA.ne']
  have hnear := hstrict.eventually_apply_eq_iff_implicitFunctionOfProdDomain hInv
  have hcv : Tendsto (fun s => ((s, P s), w s)) (𝓝[I] t) (𝓝 z) :=
    (continuousWithinAt_id.prodMk hP.continuousWithinAt).prodMk hw
  have hEq : (fun s => hstrict.implicitFunctionOfProdDomain hInv (s, P s)) =ᶠ[𝓝[I] t] w := by
    filter_upwards [hcv.eventually hnear, self_mem_nhdsWithin] with s hs hsI
    exact hs.mp (by simp only [F, z, he hsI, he ht, sub_self])
  have hI := (hstrict.hasStrictFDerivAt_implicitFunctionOfProdDomain hInv).hasFDerivAt
  have hd := (hI.comp_hasDerivWithinAt t ((hasDerivAt_id t).hasDerivWithinAt.prodMk hP))
    |>.congr_of_eventuallyEq_of_mem hEq.symm ht
  have hchain := hasDerivWithinAt_roundSlowMassPrimitive (c := c)
    ((hr.differentiableAt one_ne_zero).hasDerivAt.hasDerivWithinAt) hd hr₀ hR
  have hP' := hP.congr_of_mem (fun s hs => (he hs).symm) ht
  have hvalue := (hchain.derivWithin hu).symm.trans (hP'.derivWithin hu)
  apply hd.congr_deriv
  apply (eq_div_iff hA.ne').mpr
  linarith only [hvalue]

private theorem roundSlow_integral_eq_sub {a b t : ℝ} {u g : ℝ → ℝ}
    (ht : t ∈ Icc a b) (hg : ContinuousOn g (Icc a b))
    (hd : ∀ s ∈ Icc a b, HasDerivWithinAt u (g s) (Icc a b) s) :
    (∫ s in a..t, g s) = u t - u a := by
  have hs : uIcc a t ⊆ Icc a b := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 ?_ ?_
    ((hg.mono hs).intervalIntegrable)
  · exact (fun s hs => (hd s (Icc_subset_Icc_right ht.2 hs)).continuousWithinAt.mono
      (Icc_subset_Icc_right ht.2))
  · intro s hs
    exact (hd s ⟨hs.1.le, hs.2.le.trans ht.2⟩).hasDerivAt
      (Icc_mem_nhds hs.1 (hs.2.trans_le ht.2))

private theorem roundSlow_hasDerivWithinAt_integral {a b t : ℝ} {g : ℝ → ℝ}
    (ht : t ∈ Icc a b) (hg : ContinuousOn g (Icc a b)) :
    HasDerivWithinAt (fun t => ∫ s in a..t, g s) (g t) (Icc a b) t := by
  let : Fact (t ∈ Icc a b) := ⟨ht⟩
  have hs : uIcc a t ⊆ Icc a b := by
    rw [uIcc_of_le ht.1]
    exact Icc_subset_Icc_right ht.2
  exact intervalIntegral.integral_hasDerivWithinAt_right ((hg.mono hs).intervalIntegrable)
    (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t) (hg t ht)

/-- The pointwise primitive identity yields the classical round slow mass
equation, with one-sided derivatives at the ends of the time interval. -/
theorem hasDerivWithinAt_roundSlow_of_integral_identity {a b c : ℝ} (hab : a < b)
    {r w f : ℝ → ℝ} (hr : ContDiff ℝ 1 r) (hw : ContinuousOn w (Icc a b))
    (hf : ContinuousOn f (Icc a b))
    (hpos : ∀ t ∈ Icc a b, r t ≠ 0 ∧ r t + w t ≠ 0 ∧
      0 < 1 / (r t + w t) - 1 + t - c)
    (he : ∀ t ∈ Icc a b, roundSlowMassPrimitive c t (r t) (w t) -
      roundSlowMassPrimitive c a (r a) (w a) = ∫ s in a..t, f s + w s)
    {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt w
      ((f t + deriv r t / ((r t + w t) * r t) * w t) /
        (1 / (r t + w t) - 1 + t - c)) (Icc a b) t := by
  obtain ⟨hr₀, hR, hA⟩ := hpos t ht
  have hI := (roundSlow_hasDerivWithinAt_integral ht (hf.add hw)).const_add
    (roundSlowMassPrimitive c a (r a) (w a))
  have hd := hasDerivWithinAt_of_roundSlowMassPrimitive ht (uniqueDiffOn_Icc hab t ht)
    hr.contDiffAt (hw t ht) hr₀ hR hA hI (fun s hs => by
      change roundSlowMassPrimitive c a (r a) (w a) + (∫ z in a..s, f z + w z) =
        roundSlowMassPrimitive c s (r s) (w s)
      rw [← he s hs]
      ring)
  apply hd.congr_deriv
  congr 1
  change f t + w t + _ - w t = _
  ring

/-- Uniform limits of a time-dependent component and its right-hand side
satisfy the same time derivative equation on the closed slab. -/
theorem hasDerivWithinAt_roundSlow_momentum_limit {a b : ℝ}
    {u g : ℕ → ℝ → ℝ} {U G : ℝ → ℝ}
    (hg : ∀ n, ContinuousOn (g n) (Icc a b)) (hG : ContinuousOn G (Icc a b))
    (hu : TendstoUniformlyOn u U atTop (Icc a b))
    (hconv : TendstoUniformlyOn g G atTop (Icc a b))
    (hd : ∀ n t, t ∈ Icc a b → HasDerivWithinAt (u n) (g n t) (Icc a b) t)
    {t : ℝ} (ht : t ∈ Icc a b) :
    HasDerivWithinAt U (G t) (Icc a b) t := by
  have ha : a ∈ Icc a b := left_mem_Icc.mpr (ht.1.trans ht.2)
  have hI := (roundSlow_hasDerivWithinAt_integral ht hG).const_add (U a)
  apply hI.congr_of_mem _ ht
  intro s hs
  have hsub : uIcc a s ⊆ Icc a b := by
    rw [uIcc_of_le hs.1]
    exact Icc_subset_Icc_right hs.2
  have hl := (hconv.mono hsub).tendsto_intervalIntegral_of_continuousOn (μ := volume)
    (Eventually.of_forall fun n => (hg n).mono hsub)
  have he := tendsto_nhds_unique (hl.congr fun n => roundSlow_integral_eq_sub hs (hg n) (hd n))
    ((hu.tendsto_at hs).sub (hu.tendsto_at ha))
  linarith only [he]

/-- Adjacent retained words are related by the intrinsic scaled rotation in
the uniform limit. This includes the zero generator for repeated indices. -/
theorem scaled_sphereAngularDerivative_of_tendstoUniformly {u : ℕ → Space → ℝ}
    (hs : ∀ n, ContDiff ℝ ∞ (u n)) {J : ℝ} (hJ : J ≠ 0)
    (w : List (Fin 3 × Fin 3)) (ij : Fin 3 × Fin 3) {U V : UnitSphere → ℝ}
    (hV : Continuous V)
    (hu : TendstoUniformly (fun n (x : UnitSphere) => scaledAngularWord J w (u n) x) U atTop)
    (hv : TendstoUniformly (fun n (x : UnitSphere) => scaledAngularWord J (ij :: w) (u n) x)
      V atTop) (x : UnitSphere) :
    J⁻¹ * sphereAngularDerivative ij.1 ij.2 U x = V x := by
  by_cases hij : ij.1 ≠ ij.2
  · have hv' := (@Real.uniformContinuous_const_mul J).comp_tendstoUniformly hv
    have he (n : ℕ) (x : UnitSphere) : J * scaledAngularWord J (ij :: w) (u n) x =
        angularDerivative ij.1 ij.2 (scaledAngularWord J w (u n)) x := by
      rw [scaledAngularWord, ← mul_assoc, mul_inv_cancel₀ hJ, one_mul]
    have hv'' : TendstoUniformly (fun n (x : UnitSphere) =>
        angularDerivative ij.1 ij.2 (scaledAngularWord J w (u n)) x)
        (fun x => J * V x) atTop := by
      change TendstoUniformly (fun n (x : UnitSphere) => J * scaledAngularWord J (ij :: w) (u n) x)
        (fun x => J * V x) atTop at hv'
      simp_rw [he] at hv'
      exact hv'
    have hd := hasDerivAt_rotPlane_of_tendstoUniformly
      (fun n => contDiff_scaledAngularWord J w (hs n)) (continuous_const.mul hV)
      ij.1 ij.2 hij hu hv'' x 0
    have hz : sphereMap (rotPlane ij.1 ij.2 hij 0) x = x :=
      Subtype.ext (rot_plane_zero_apply _ _ hij x)
    rw [sphereAngularDerivative, dite_eq_left hij, hd.deriv, hz]
    change J⁻¹ * (J * V x) = V x
    rw [← mul_assoc, inv_mul_cancel₀ hJ, one_mul]
  · have he (n : ℕ) : scaledAngularWord J (ij :: w) (u n) x = 0 := by
      simp only [scaledAngularWord, angularDerivative, (not_ne_iff.mp hij), sub_self, map_zero, mul_zero]
    have h := tendsto_nhds_unique (hv.tendsto_at x)
      (tendsto_const_nhds.congr fun n => (he n).symm)
    simp only [sphereAngularDerivative, dite_eq_right hij, mul_zero, h]

/-- A global spherical limit with projected initial data gives the prescribed
initial trace and time equation on every prescribed moving round disk. -/
theorem roundSlow_restrict_physicalRoundDisk {a b J : ℝ} {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (p : UnitSphere) (radius : ℝ → ℝ)
    (u : ℕ → C(UnitSphere, ℝ)) (u₀ U₀ : C(UnitSphere, ℝ))
    (w g : ℝ → UnitSphere → ℝ) (data : UnitSphere → ℝ)
    (hproj : ∀ n, ContinuousMap.toLp (E := ℝ) 2 sphereProb ℝ (u n) =
      (roundPolynomialTrial n).starProjection (ContinuousMap.toLp (E := ℝ) 2 sphereProb ℝ u₀))
    (hconv : TendstoUniformly (fun n x => u (φ n) x) U₀ atTop)
    (htrace : ∀ x, w a x = U₀ x) (hdata : EqOn u₀ data (physicalRoundDisk p J (radius a)))
    (hd : ∀ t ∈ Icc a b, ∀ x, HasDerivWithinAt (fun s => w s x) (g t x) (Icc a b) t) :
    EqOn (w a) data (physicalRoundDisk p J (radius a)) ∧
      ∀ t ∈ Icc a b, ∀ x ∈ physicalRoundDisk p J (radius t),
        HasDerivWithinAt (fun s => w s x) (g t x)
          {s ∈ Icc a b | x ∈ physicalRoundDisk p J (radius s)} t := by
  have he := roundPolynomialTrial_initial_trace hφ u u₀ U₀ hproj hconv
  refine ⟨fun x hx => (htrace x).trans ((congrArg (fun v : C(UnitSphere, ℝ) => v x) he).trans
    (hdata hx)), fun t ht x _ => (hd t ht x).mono fun _ hs => hs.1⟩

private theorem roundSlow_uniformOn_continuousMap_iff {a b : ℝ}
    {F : ℕ → ℝ → C(UnitSphere, ℝ)} {G : ℝ → C(UnitSphere, ℝ)} :
    TendstoUniformlyOn F G atTop (Icc a b) ↔
      TendstoUniformly (fun n (q : ↥(Icc a b) × UnitSphere) => F n q.1 q.2)
        (fun q => G q.1 q.2) atTop := by
  rw [Metric.tendstoUniformlyOn_iff, Metric.tendstoUniformly_iff]
  constructor
  · intro h ε hε
    filter_upwards [h ε hε] with n hn q
    exact ((ContinuousMap.dist_le dist_nonneg).mp le_rfl q.2).trans_lt (hn q.1 q.1.property)
  · intro h ε hε
    filter_upwards [h (ε / 2) (half_pos hε)] with n hn t ht
    exact ((ContinuousMap.dist_le (half_pos hε).le).mpr fun x =>
      (hn (⟨t, ht⟩, x)).le).trans_lt (half_lt_self hε)

private noncomputable def roundSlowPrimitiveField {a b : ℝ} (hab : a ≤ b)
    (c : ℝ) (r : ℝ → ℝ) (w : ℝ → C(UnitSphere, ℝ))
    (hr : ∀ t ∈ Icc a b, r t ≠ 0)
    (hR : ∀ t ∈ Icc a b, ∀ x, r t + w t x ≠ 0) (t : ℝ) :
    C(UnitSphere, ℝ) := by
  let s := projIcc a b hab t
  refine ⟨fun x => roundSlowMassPrimitive c s (r s) (w s x), ?_⟩
  have hl := ((continuous_const.add (w s).continuous).div_const (r s)).log
    (fun x => div_ne_zero (hR s s.property x) (hr s s.property))
  exact hl.add (continuous_const.mul (w s).continuous)

private theorem roundSlowPrimitiveField_apply {a b : ℝ} (hab : a ≤ b)
    (c : ℝ) (r : ℝ → ℝ) (w : ℝ → C(UnitSphere, ℝ))
    (hr : ∀ t ∈ Icc a b, r t ≠ 0) (hR : ∀ t ∈ Icc a b, ∀ x, r t + w t x ≠ 0)
    {t : ℝ} (ht : t ∈ Icc a b) (x : UnitSphere) :
    roundSlowPrimitiveField hab c r w hr hR t x = roundSlowMassPrimitive c t (r t) (w t x) := by
  change roundSlowMassPrimitive c (projIcc a b hab t) (r (projIcc a b hab t))
    (w (projIcc a b hab t) x) = _
  rw [projIcc_of_mem hab ht]

/-- The finite projected mass equations pass to the classical mass equation
under uniform convergence of the velocities and of the right-hand sides.
The sequence of velocity time derivatives enters only through the finite
equations. A positive lower bound on the velocity and mass is preserved. -/
theorem roundPolynomialTrial_classical_mass_limit {a b c d : ℝ} (hab : a < b) (hd : 0 < d)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (r : ℝ → ℝ) (hr : ContDiff ℝ 1 r)
    (w wt f H : ℕ → ℝ → C(UnitSphere, ℝ)) (W F : ℝ → C(UnitSphere, ℝ))
    (hW : ContinuousOn W (Icc a b)) (hF : ContinuousOn F (Icc a b))
    (hwconv : TendstoUniformlyOn w W atTop (Icc a b))
    (hfconv : TendstoUniformlyOn f F atTop (Icc a b))
    (hwc : ∀ n, ContinuousOn (w n) (Icc a b))
    (hf : ∀ n, ContinuousOn (f n) (Icc a b))
    (hH : ∀ n, ContinuousOn (H n) (Icc a b))
    (hwb : ∃ B : ℝ, ∀ n t, t ∈ Icc a b → ‖w n t‖ ≤ B)
    (hrb : ∀ t ∈ Icc a b, d ≤ r t)
    (hpos : ∀ n t, t ∈ Icc a b → ∀ x,
      d ≤ r t + w n t x ∧ d ≤ 1 / (r t + w n t x) - 1 + t - c)
    (hw : ∀ n t, t ∈ Icc a b → ∀ x,
      HasDerivWithinAt (fun s => w n s x) (wt n t x) (Icc a b) t)
    (hres : ∀ n t, t ∈ Icc a b → ∀ x,
      H n t x = (1 / (r t + w n t x) - 1 + t - c) * wt n t x -
        deriv r t / ((r t + w n t x) * r t) * w n t x)
    (hproj : ∀ n t, t ∈ Icc a b →
      (roundPolynomialTrial (φ n)).starProjection (ContinuousMap.toLp (E := ℝ) 2 sphereProb ℝ
        (H n t)) = (roundPolynomialTrial (φ n)).starProjection
        (ContinuousMap.toLp (E := ℝ) 2 sphereProb ℝ (f n t))) :
    ∀ t ∈ Icc a b, ∀ x,
      d ≤ r t + W t x ∧ d ≤ 1 / (r t + W t x) - 1 + t - c ∧
      HasDerivWithinAt (fun s => W s x)
        ((F t x + deriv r t / ((r t + W t x) * r t) * W t x) /
          (1 / (r t + W t x) - 1 + t - c)) (Icc a b) t := by
  obtain ⟨B, hb⟩ := hwb
  have hwl := roundSlow_uniformOn_continuousMap_iff.mp hwconv
  have hl (t : ℝ) (ht : t ∈ Icc a b) (x : UnitSphere) :
      Tendsto (fun n => w n t x) atTop (𝓝 (W t x)) :=
    hwl.tendsto_at (⟨t, ht⟩, x)
  have hR (t : ℝ) (ht : t ∈ Icc a b) (x : UnitSphere) : d ≤ r t + W t x :=
    ge_of_tendsto (f := fun n => r t + w n t x)
      ((tendsto_const_nhds (x := r t)).add (hl t ht x))
      (Eventually.of_forall fun n => (hpos n t ht x).1)
  have hA (t : ℝ) (ht : t ∈ Icc a b) (x : UnitSphere) :
      d ≤ 1 / (r t + W t x) - 1 + t - c := by
    have h : Tendsto (fun n => 1 / (r t + w n t x)) atTop (𝓝 (1 / (r t + W t x))) :=
      tendsto_const_nhds.div (tendsto_const_nhds.add (hl t ht x)) (hd.trans_le (hR t ht x)).ne'
    exact ge_of_tendsto (((h.sub tendsto_const_nhds).add tendsto_const_nhds).sub tendsto_const_nhds)
      (Eventually.of_forall fun n => (hpos n t ht x).2)
  let P (n : ℕ) := roundSlowPrimitiveField hab.le c r (w n)
    (fun t ht => (hd.trans_le (hrb t ht)).ne')
    (fun t ht x => (hd.trans_le (hpos n t ht x).1).ne')
  let Q := roundSlowPrimitiveField hab.le c r W (fun t ht => (hd.trans_le (hrb t ht)).ne')
    (fun t ht x => (hd.trans_le (hR t ht x)).ne')
  have hP (n : ℕ) (t : ℝ) (ht : t ∈ Icc a b) (x : UnitSphere) :
      P n t x = roundSlowMassPrimitive c t (r t) (w n t x) :=
    roundSlowPrimitiveField_apply _ _ _ _ _ _ ht x
  have hQ (t : ℝ) (ht : t ∈ Icc a b) (x : UnitSphere) :
      Q t x = roundSlowMassPrimitive c t (r t) (W t x) :=
    roundSlowPrimitiveField_apply _ _ _ _ _ _ ht x
  have hcP : TendstoUniformlyOn P Q atTop (Icc a b) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image hr.continuous.continuousOn
      (K := Icc a b)
    let K : Set (ℝ × ℝ × ℝ) := (Icc a b ×ˢ Icc d M ×ˢ Icc (-B) B) ∩
      {z : ℝ × ℝ × ℝ | d ≤ z.2.1 + z.2.2}
    have hK : IsCompact K := (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).inter_right
      (isClosed_le continuous_const ((continuous_fst.comp continuous_snd).add
        (continuous_snd.comp continuous_snd)))
    let Ψ (z : ℝ × ℝ × ℝ) := roundSlowMassPrimitive c z.1 z.2.1 z.2.2
    have hΨ : ContinuousOn Ψ K := by
      have h₁ : ContinuousOn (fun z : ℝ × ℝ × ℝ => z.2.1) K :=
        (continuous_fst.comp continuous_snd).continuousOn
      have h₂ : ContinuousOn (fun z : ℝ × ℝ × ℝ => z.2.2) K :=
        (continuous_snd.comp continuous_snd).continuousOn
      have hdiv := (h₁.add h₂).div h₁ fun z (hz : z ∈ K) => (hd.trans_le hz.1.2.1.1).ne'
      exact (hdiv.log fun z hz => div_ne_zero (hd.trans_le hz.2).ne'
        (hd.trans_le hz.1.2.1.1).ne').add
        (((continuous_fst.sub continuous_const).sub continuous_const).continuousOn.mul h₂)
    let tval (q : ↥(Icc a b) × UnitSphere) : ℝ := q.1
    have hmem (q : ↥(Icc a b) × UnitSphere) (y : ℝ) (hy : ‖y‖ ≤ B)
        (hy' : d ≤ r q.1 + y) : (tval q, r q.1, y) ∈ K := by
      refine ⟨⟨q.1.property, ⟨hrb q.1 q.1.property, hM (mem_image_of_mem r q.1.property)⟩, ?_⟩, hy'⟩
      exact abs_le.mp (Real.norm_eq_abs y ▸ hy)
    have hwb' (n : ℕ) (q : ↥(Icc a b) × UnitSphere) : ‖w n q.1 q.2‖ ≤ B :=
      (ContinuousMap.norm_coe_le_norm _ _).trans (hb n q.1 q.1.property)
    have hWB (q : ↥(Icc a b) × UnitSphere) : ‖W q.1 q.2‖ ≤ B :=
      le_of_tendsto (hwl.tendsto_at q).norm (Eventually.of_forall fun n => hwb' n q)
    have htuple : TendstoUniformly
        (fun n (q : ↥(Icc a b) × UnitSphere) => (tval q, r q.1, w n q.1 q.2))
        (fun q => (tval q, r q.1, W q.1 q.2)) atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      filter_upwards [Metric.tendstoUniformly_iff.mp hwl ε hε] with n hn q
      simpa only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using hn q
    have hlim := (hK.uniformContinuousOn_of_continuous hΨ).comp_tendstoUniformly
      (fun n q => hmem q _ (hwb' n q) (hpos n q.1 q.1.property q.2).1)
      (fun q => hmem q _ (hWB q) (hR q.1 q.1.property q.2))
      htuple
    apply roundSlow_uniformOn_continuousMap_iff.mpr
    rw [Metric.tendstoUniformly_iff] at hlim ⊢
    intro ε hε
    filter_upwards [hlim ε hε] with n hn q
    rw [hP n q.1 q.1.property q.2, hQ q.1 q.1.property q.2]
    exact hn q
  have hsum : TendstoUniformlyOn (fun n t => f n t + w n t) (fun t => F t + W t)
      atTop (Icc a b) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hfconv (ε / 2) (half_pos hε),
      Metric.tendstoUniformlyOn_iff.mp hwconv (ε / 2) (half_pos hε)] with n hn hm t ht
    exact (dist_add_add_le _ _ _ _).trans_lt (by linarith only [hn t ht, hm t ht])
  have hI := roundPolynomialTrial_integral_limit hφ P (fun n t => f n t + w n t) Q
    (fun t => F t + W t) (fun n => (hf n).add (hwc n)) (hF.add hW) hcP hsum
    (fun n t ht => by
      apply roundPolynomialTrial_projected_integral (φ n) (P n) (fun t => H n t + w n t)
        (fun t => f n t + w n t) ((hH n).add (hwc n)) ((hf n).add (hwc n)) _ _ ht
      · intro s hs x
        have h := hasDerivWithinAt_roundSlowMassPrimitive (c := c)
          ((hr.differentiable one_ne_zero s).hasDerivAt.hasDerivWithinAt) (hw n s hs x)
          (hd.trans_le (hrb s hs)).ne' (hd.trans_le (hpos n s hs x).1).ne'
        rw [add_apply, hres n s hs x]
        exact h.congr_of_mem (fun _ hu => hP n _ hu x) hs
      · intro s hs
        simp only [map_add, hproj n s hs])
  intro t ht x
  refine ⟨hR t ht x, hA t ht x, ?_⟩
  apply hasDerivWithinAt_roundSlow_of_integral_identity (w := fun s => W s x)
    (f := fun s => F s x) hab hr
    ((continuous_eval_const x).comp_continuousOn hW)
    ((continuous_eval_const x).comp_continuousOn hF) _ _ ht
  · exact fun s hs => ⟨(hd.trans_le (hrb s hs)).ne', (hd.trans_le (hR s hs x)).ne',
      hd.trans_le (hA s hs x)⟩
  · intro s hs
    simpa only [hQ s hs, hQ a (left_mem_Icc.mpr hab.le), add_apply] using hI s hs x

/-- The entire retained family is the intrinsic rotation jet of the zero-word
limit, with all words realized along one subsequence. -/
theorem roundSlow_scaledSphereWord_eq_limit {a b J : ℝ} (hJ : J ≠ 0) {m : ℕ}
    {u : ℕ → ℝ → Space → ℝ} (hs : ∀ n t, ContDiff ℝ ∞ (u n t))
    {φ : ℕ → ℕ}
    (v : ↥(Icc a b) × UnitSphere → {w : List (Fin 3 × Fin 3) // w.length ≤ m} → ℝ)
    (hc : ∀ w, Continuous (fun q => v q w))
    (hl : ∀ w, TendstoUniformly (fun n (q : ↥(Icc a b) × UnitSphere) =>
      scaledAngularWord J w.val (u (φ n) q.1) q.2) (fun q => v q w) atTop) :
    ∀ (t : Icc a b) (w : List (Fin 3 × Fin 3)) (hw : w.length ≤ m) (x : UnitSphere),
      scaledSphereWord J w (fun y => v (t, y) ⟨[], Nat.zero_le _⟩) x = v (t, x) ⟨w, hw⟩ := by
  intro t w
  induction w with
  | nil => exact fun _ _ => rfl
  | cons ij w ih =>
    intro hw x
    have hw' : w.length ≤ m := by simpa only [List.length_cons] using Nat.le_of_succ_le hw
    have he := funext (ih hw')
    change J⁻¹ * sphereAngularDerivative ij.1 ij.2
      (scaledSphereWord J w (fun y => v (t, y) ⟨[], Nat.zero_le _⟩)) x = _
    rw [he]
    exact scaled_sphereAngularDerivative_of_tendstoUniformly (fun n => hs (φ n) t) hJ w ij
      ((hc ⟨ij :: w, hw⟩).comp (continuous_const.prodMk continuous_id))
      ((hl ⟨w, hw'⟩).comp fun y => (t, y))
      ((hl ⟨ij :: w, hw⟩).comp fun y => (t, y)) x

/-- Compactness with identification of every retained derivative. One spare
spatial word and a lower-order time derivative bound are sufficient. -/
theorem exists_subseq_tendstoUniformly_roundSlow_scaledSphereWord {a b J : ℝ}
    (hJ : 0 < J) (m : ℕ) (u : ℕ → ℝ → Space → ℝ) (B D : ℝ≥0)
    (hs : ∀ n t, ContDiff ℝ ∞ (u n t))
    (hb : ∀ n t, t ∈ Icc a b → ∀ w : List (Fin 3 × Fin 3), w.length ≤ m + 1 →
      ∀ x : UnitSphere, ‖scaledAngularWord J w (u n t) x‖ ≤ B)
    (ht : ∀ n (x : UnitSphere) (w : List (Fin 3 × Fin 3)), w.length ≤ m →
      ∀ t ∈ Icc a b, ∃ d : ℝ, ‖d‖ ≤ D ∧
        HasDerivWithinAt (fun s => scaledAngularWord J w (u n s) x) d (Icc a b) t) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ V : ↥(Icc a b) → UnitSphere → ℝ,
      ∀ (w : List (Fin 3 × Fin 3)), w.length ≤ m →
        (Continuous (fun q : ↥(Icc a b) × UnitSphere => scaledSphereWord J w (V q.1) q.2)) ∧
        TendstoUniformly (fun n (q : ↥(Icc a b) × UnitSphere) =>
          scaledAngularWord J w (u (φ n) q.1) q.2)
          (fun q => scaledSphereWord J w (V q.1) q.2) atTop := by
  obtain ⟨φ, hφ, v, hc, hl⟩ := exists_subseq_roundSlow_scaledAngularWord hJ m u B D hs hb ht
  refine ⟨φ, hφ, fun t x => v (t, x) ⟨[], Nat.zero_le _⟩, fun w hw => ?_⟩
  have he := funext fun q : ↥(Icc a b) × UnitSphere =>
    roundSlow_scaledSphereWord_eq_limit hJ.ne' hs v hc hl q.1 w hw q.2
  rw [he]
  exact ⟨hc ⟨w, hw⟩, hl ⟨w, hw⟩⟩

end NLW
