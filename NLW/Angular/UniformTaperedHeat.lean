module

public import NLW.Angular.UniformHeatJets
public import NLW.Angular.UniformJointSource

import NLW.Angular.EnvelopeWords
import NLW.Angular.HeatIntrinsic
import NLW.Angular.MixedLaplacian
import NLW.Angular.NormalExtension
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! # Uniform heat inverse bounds for tapered joint sources

A finite sum of projected joint means with chart tapers supplies the scaled
rotation and time jets for the spherical heat inverse on the closed time slab.
-/

public section

open Function Set
open scoped BigOperators ContDiff

namespace NLW

/-- Positivity of the inner chart taper radius. -/
theorem chart_taper_inner_pos {J D : ℝ} (hJ : 1 ≤ J) (hD : 1 ≤ D) :
    0 < 3 * D / J :=
  div_pos (mul_pos (by norm_num) (zero_lt_one.trans_le hD)) (zero_lt_one.trans_le hJ)

/-- The inner chart taper radius is strictly within the outer radius. -/
theorem chart_taper_inner_lt_outer {J D : ℝ} (hJ : 1 ≤ J) (hD : 1 ≤ D) :
    3 * D / J < 4 * D / J :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by norm_num) (zero_lt_one.trans_le hD))
    (zero_lt_one.trans_le hJ)

/-- The finite real source obtained by projecting the joint lattice mean in
each chart and tapering it between the chord radii 3D/J and 4D/J. -/
@[expose] noncomputable def sumChartTaperedJointMean {ι : Type*} {a J D : ℝ}
    (hJ : 1 ≤ J) (hD : 1 ≤ D) (s : Finset ι) (p : ι → UnitSphere)
    (R : ι → SlowProfile a) (t : ℝ) (x : Space) : ℝ :=
  ∑ i ∈ s, chartTaperedSource (p i) (chart_taper_inner_pos hJ hD) (chart_taper_inner_lt_outer hJ hD)
    ((R i).projectedJointMean (p i) J) t x

/-- The finite tapered source is smooth on the closed ambient time slab. -/
theorem contDiffOn_sumChartTaperedJointMean {ι : Type*} {a J D : ℝ}
    (hJ : 1 ≤ J) (hD : 1 ≤ D) (s : Finset ι) (p : ι → UnitSphere)
    (R : ι → SlowProfile a) :
    ContDiffOn ℝ ∞ (uncurry (sumChartTaperedJointMean hJ hD s p R))
      (Ici a ×ˢ (univ : Set Space)) := by
  exact ContDiffOn.sum (s := s) fun i _ ↦
    (R i).contDiffOn_chartTapered_projectedJointMean (p i) J
      (chart_taper_inner_pos hJ hD) (chart_taper_inner_lt_outer hJ hD)

/-- Uniform weighted slow-profile seminorms through total order m + L give
a bound for the time jet of order m and all scaled sphere words through
length L. The constant depends only on L, with a separate chart count. -/
theorem exists_bound_iteratedDerivWithin_scaledSphereWord_sumChartTaperedJointMean (L : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {ι : Type*} {a J D : ℝ} (hJ : 1 ≤ J) (hD : 1 ≤ D)
        (s : Finset ι) (p : ι → UnitSphere) (R : ι → SlowProfile a)
        (W : ℝ → ℝ) (_hW : ∀ t ≥ a, 0 < W t) (m q : ℕ),
        (∀ i ∈ s, ∀ n ≤ m + L, ∀ z : profileDomain a,
          (R i).jetSeminorm n q z ≤ W z.val.1) →
        ∀ w : List (Fin 3 × Fin 3), w.length ≤ L → ∀ t ≥ a, ∀ y : UnitSphere,
          |iteratedDerivWithin m (fun u ↦ scaledSphereWord J w
            (fun z ↦ sumChartTaperedJointMean hJ hD s p R u z) y) (Ici a) t| ≤
            C * (s.card : ℝ) * W t := by
  obtain ⟨B, _, hcut⟩ := exists_bound_mixed_chartTapered_jointMean
  obtain ⟨C, hC, hword⟩ := exists_bound_scaledSphereWord_of_iteratedFDeriv B L
  refine ⟨C, hC, ?_⟩
  intro ι a J D hJ hD s p R W hW m q hjet w hw t ht y
  let f (i : ι) := chartTaperedSource (p i) (chart_taper_inner_pos hJ hD) (chart_taper_inner_lt_outer hJ hD)
    ((R i).projectedJointMean (p i) J)
  let g (i : ι) (x : Space) := iteratedDerivWithin m (fun u ↦ f i u x) (Ici a) t
  have hf (i : ι) : ContDiffOn ℝ ∞ (uncurry (f i)) (Ici a ×ˢ (univ : Set Space)) :=
    (R i).contDiffOn_chartTapered_projectedJointMean (p i) J
      (chart_taper_inner_pos hJ hD) (chart_taper_inner_lt_outer hJ hD)
  have hg (i : ι) : ContDiff ℝ ∞ (g i) := by
    have hraw := ((R i).contDiff_and_norm_mixed_projectedJointMean_le (p i)
      (zero_le_one.trans hJ) ht m q).1
    have he : g i = fun x ↦ radialCutoff (chart_taper_inner_pos hJ hD) (chart_taper_inner_lt_outer hJ hD)
        (x - (p i : Space)) *
        iteratedDerivWithin m (fun u ↦ (R i).projectedJointMean (p i) J u x) (Ici a) t := by
      funext x
      exact iteratedDerivWithin_const_mul_field _ _
    rw [he]
    exact ((contDiff_radialCutoff (chart_taper_inner_pos hJ hD) (chart_taper_inner_lt_outer hJ hD)).comp
      (contDiff_id.sub contDiff_const)).mul hraw
  have hterm (i : ι) (hi : i ∈ s) :
      |scaledSphereWord J w (fun z ↦ g i z) y| ≤ C * W t := by
    have hWt := hW t ht
    have hnorm (n : ℕ) (hn : n ≤ L) (z : UnitSphere) :
        ‖iteratedFDeriv ℝ n (fun x ↦ (W t)⁻¹ * g i x) (z : Space)‖ ≤ B n * J ^ n := by
      have hb : ‖iteratedFDeriv ℝ n (g i) (z : Space)‖ ≤ B n * W t * J ^ n := by
        simpa only [one_mul] using hcut (a := fun _ ↦ a) (J := fun _ ↦ J)
          (D := fun _ ↦ D) (L := fun _ ↦ 1) R p (fun _ ↦ hJ) (fun _ ↦ hD) (fun _ ↦ le_rfl)
          (fun _ ↦ chart_taper_inner_pos hJ hD) (fun _ ↦ chart_taper_inner_lt_outer hJ hD)
          (fun _ ↦ W) (fun _ u hu ↦ (hW u hu).le) (M := 1) zero_le_one q m n i
          (fun l hl v ↦ by
            simpa only [one_mul] using hjet i hi (l + m) (by omega) v) t ht (z : Space)
      change ‖iteratedFDeriv ℝ n (fun x ↦ (W t)⁻¹ • g i x) (z : Space)‖ ≤ _
      rw [iteratedFDeriv_const_smul_apply' ((hg i).contDiffAt.of_le (by simp)), norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hWt.le)]
      calc
        _ ≤ (W t)⁻¹ * (B n * W t * J ^ n) :=
          mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hWt.le)
        _ = ((W t)⁻¹ * W t) * (B n * J ^ n) := by ac_rfl
        _ = _ := by rw [inv_mul_cancel₀ hWt.ne', one_mul]
    have hscaled := hword (d := 1) hJ le_rfl (contDiff_const.mul (hg i))
      (by simpa only [one_div, inv_inv] using hnorm) w hw y
    rw [scaledSphereWord_const_mul, abs_mul, abs_of_pos (inv_pos.mpr hWt)] at hscaled
    simpa only [mul_comm (W t) C] using (inv_mul_le_iff₀ hWt).mp hscaled
  have hsum : (fun x : Space ↦ iteratedDerivWithin m
      (fun u ↦ sumChartTaperedJointMean hJ hD s p R u x) (Ici a) t) =
      (fun x ↦ ∑ i ∈ s, g i x) := by
    funext x
    change iteratedDerivWithin m (fun u ↦ ∑ i ∈ s, f i u x) (Ici a) t = _
    exact iteratedDerivWithin_fun_sum (I := s) ht (uniqueDiffOn_Ici a) fun i _ ↦
      ((hf i).comp (contDiff_id.prodMk contDiff_const).contDiffOn
        (fun _ hu ↦ ⟨hu, mem_univ x⟩) t ht).of_le (by simp)
  have hcomm := scaledSphereWord_iteratedDerivWithin_comm (J := J)
    (u := fun t z ↦ sumChartTaperedJointMean hJ hD s p R t z)
    (contDiffOn_sumChartTaperedJointMean hJ hD s p R) (fun _ _ _ ↦ rfl) m w ht y
  rw [← hcomm]
  have heSum : (fun z : UnitSphere ↦ iteratedDerivWithin m
      (fun u ↦ sumChartTaperedJointMean hJ hD s p R u z) (Ici a) t) =
      (fun z : UnitSphere ↦ ∑ i ∈ s, g i z) :=
    congrArg (fun v : Space → ℝ ↦ fun z : UnitSphere ↦ v z) hsum
  rw [heSum, scaledSphereWord_restrict J w (ContDiff.sum fun i _ ↦ hg i),
    scaledAngularWord_finset_sum s J w (fun i _ ↦ hg i)]
  calc
    _ ≤ ∑ i ∈ s, |scaledAngularWord J w (g i) (y : Space)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ s, C * W t := Finset.sum_le_sum fun i hi ↦ by
      simpa only [scaledSphereWord_restrict J w (hg i)] using hterm i hi
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ac_rfl

/-- The sum specializes to the real radially subtracted oscillatory forcing,
with the chart taper multiplying each actual joint coefficient. -/
theorem sumChartTaperedJointMean_inwardOscillatoryHeatProfile_eq
    {ι : Type*} {a J D : ℝ} (hJ : 1 ≤ J) (hD : 1 ≤ D)
    (s : Finset ι) (p : ι → UnitSphere) (P d Λ : ℕ) (c : ℕ → ℝ) (ℓ : ℝ)
    (F : ι → ℕ → SlowProfile a) (H : ι → ℕ → ProfilePoint → ℂ)
    (hH : ∀ i j, ContDiffOn ℝ ∞ (H i j) (profileDomain a)) (k : ℕ)
    {t : ℝ} (ht : a ≤ t) (x : Space) :
    sumChartTaperedJointMean hJ hD s p
        (fun i ↦ inwardOscillatoryHeatProfile P d Λ c ℓ (F i) (H i) (hH i) k) t x =
      ∑ i ∈ s, radialCutoff (chart_taper_inner_pos hJ hD) (chart_taper_inner_lt_outer hJ hD)
        (x - (p i : Space)) *
        (inwardOscillatoryHeatSource P d Λ c ℓ (F i) (H i) (hH i) k
          ⟨(t, frameProjection (p i) (J • x)), ht, mem_univ _⟩).re := by
  unfold sumChartTaperedJointMean
  apply Finset.sum_congr rfl
  intro i _
  rw [chartTaperedSource, inwardOscillatoryHeatProfile_projectedJointMean_eq
    P d Λ c ℓ (F i) (H i) (hH i) k (p i) J ht x]

/-- Uniform rapid seminorms of the chart profiles at amplitude D₁^(8*j)
give a single smooth ambient representative of the actual heat inverse.
All scaled angular and within-time jets have amplitude D₁^(8*j+2) and
retain rapid decay at scale D₁². Order m in time and length L in rotations
use input total order L + 3*m and decay exponent h + 2. The chart count is
explicit, so the constants also apply uniformly to varying finite sums. -/
theorem exists_uniform_angularHeatInverse_sumChartTaperedJointMean_jets :
    ∃ C : ℕ → ℕ → ℕ → ℝ, (∀ m L h, 0 ≤ C m L h) ∧
      ∀ {ι : Type*} {a J D D₁ : ℝ} (_ha : 0 ≤ a) (hJ : 1 ≤ J) (hD : 1 ≤ D)
        (_hD₁ : 1 ≤ D₁) (s : Finset ι) (p : ι → UnitSphere) (R : ι → SlowProfile a)
        (j : ℕ) (M : ℕ → ℕ → ℝ) (_hM : ∀ N h, 0 < M N h),
        (∀ N h, ∀ i ∈ s, ∀ n ≤ N, ∀ z : profileDomain a,
          (R i).jetSeminorm n 0 z ≤
            M N h * D₁ ^ (8 * j) * ((1 + z.val.1 / D₁ ^ 2) ^ h)⁻¹) →
        let U := angularHeatInverse (1 / (2 * J)) (D₁ ^ 2) a
          (sumChartTaperedJointMean hJ hD s p R)
        ∃ G : ℝ × Space → ℝ, ContDiffOn ℝ ∞ G (Ici a ×ˢ (univ : Set Space)) ∧
          (∀ t ≥ a, ∀ y : UnitSphere, G (t, y) = U t y) ∧
          ∀ (m L h : ℕ) (w : List (Fin 3 × Fin 3)), w.length ≤ L → ∀ t ≥ a, ∀ y : UnitSphere,
            |scaledSphereWord J w
              (fun z ↦ iteratedDerivWithin m (fun u ↦ U u z) (Ici a) t) y| ≤
              C m L h * (s.card : ℝ) * M (L + 3 * m) (h + 2) *
                D₁ ^ (8 * j + 2) * ((1 + t / D₁ ^ 2) ^ h)⁻¹ := by
  choose B hB hsource using exists_bound_iteratedDerivWithin_scaledSphereWord_sumChartTaperedJointMean
  choose K hK hinverse using exists_uniform_angularHeatInverse_jets
  refine ⟨fun m L h ↦ K m h * B (L + 2 * m), fun m L h ↦ mul_nonneg (hK m h) (hB _), ?_⟩
  intro ι a J D D₁ ha hJ hD hD₁ s p R j M hM hrapid
  let A := sumChartTaperedJointMean hJ hD s p R
  let r := 1 / (2 * J)
  let b := D₁ ^ 2
  have hJ₀ := zero_lt_one.trans_le hJ
  have hD₁₀ := zero_lt_one.trans_le hD₁
  have hb : 1 ≤ b := one_le_pow₀ hD₁
  have hb₀ := zero_lt_one.trans_le hb
  have hA : ContDiffOn ℝ ∞ (uncurry A) (Ici a ×ˢ (univ : Set Space)) :=
    contDiffOn_sumChartTaperedJointMean hJ hD s p R
  obtain ⟨F, hF, htrace⟩ := exists_contDiff_eqOn_timeSlab_unitSphere
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hA)
  let f (t : ℝ) (x : Space) := (F (t, x)).re
  have hf : ContDiff ℝ ∞ (uncurry f) := Complex.reCLM.contDiff.comp hF
  have he (t : ℝ) (ht : a ≤ t) (y : UnitSphere) : f t y = A t y := by
    have h := htrace ⟨t, ht⟩ y
    change F (t, (y : Space)) = (A t (y : Space) : ℂ) at h
    exact (congrArg Complex.re h).trans (Complex.ofReal_re _)
  have hjet (N L h : ℕ) (k : ℕ) (hk : k + L ≤ N)
      (v : List (Fin 3 × Fin 3)) (hv : v.length ≤ L) (t : ℝ) (ht : a ≤ t) (y : UnitSphere) :
      |iteratedDerivWithin k
        (fun u ↦ scaledSphereWord J v (fun z ↦ f u (z : Space)) y) (Ici a) t| ≤
          (B L * (s.card : ℝ) * M N h) * D₁ ^ (8 * j) * ((1 + t / b) ^ h)⁻¹ := by
    let W (u : ℝ) := M N h * D₁ ^ (8 * j) * ((1 + u / b) ^ h)⁻¹
    have hW (u : ℝ) (hu : a ≤ u) : 0 < W u :=
      mul_pos (mul_pos (hM N h) (pow_pos hD₁₀ _))
        (inv_pos.mpr (pow_pos (add_pos_of_pos_of_nonneg zero_lt_one
          (div_nonneg (ha.trans hu) hb₀.le)) _))
    have heq : EqOn (fun u ↦ scaledSphereWord J v (fun z ↦ f u (z : Space)) y)
        (fun u ↦ scaledSphereWord J v (fun z ↦ A u (z : Space)) y) (Ici a) :=
      fun u hu ↦ congrFun (congrArg (scaledSphereWord J v) (funext (he u hu))) y
    rw [iteratedDerivWithin_congr heq ht]
    exact (hsource L hJ hD s p R W hW k 0
      (fun i hi n hn z ↦ hrapid N h i hi n (hn.trans hk) z) v hv t ht y).trans_eq
      (by dsimp only [W]; ac_rfl)
  have hdec : HasScaledSphereSourceDecay J a b f := by
    intro w h
    let M₀ := B w.length * (s.card : ℝ) * M w.length h * D₁ ^ (8 * j)
    refine ⟨M₀, mul_nonneg (mul_nonneg (mul_nonneg (hB _) (Nat.cast_nonneg _))
      (hM _ _).le) (pow_nonneg hD₁₀.le _), ?_⟩
    intro t ht y
    simpa only [iteratedDerivWithin_zero] using
      hjet w.length w.length h 0 (by rw [zero_add]) w le_rfl t ht y
  have hU (t : ℝ) (ht : a ≤ t) (y : UnitSphere) :
      angularHeatInverse r b a f t y = angularHeatInverse r b a A t y :=
    angularHeatInverse_congr_on_timeSlab he ht y
  obtain ⟨G, hG, hGtrace⟩ :=
    exists_contDiffOn_angularHeatInverse_joint_extension hf hJ₀ ha hb hb₀ le_rfl hdec
  refine ⟨G, hG, fun t ht y ↦ (hGtrace t ht y).trans (hU t ht y), ?_⟩
  intro m L h w hw t ht y
  let L₀ := L + 2 * m
  let N := L + 3 * m
  have hbudget (k : ℕ) (hk : k ≤ m) : k + L₀ ≤ N := by dsimp [L₀, N]; omega
  obtain ⟨_, _, _, hbound⟩ := hinverse m h j L (B L₀ * (s.card : ℝ) * M N (h + 2))
    hJ hD₁ ha hf hdec (fun k hk ↦ hjet N L₀ (h + 2) k (hbudget k hk))
  have hEq : (fun z : UnitSphere ↦ iteratedDerivWithin m
      (fun u ↦ angularHeatInverse r b a A u z) (Ici a) t) =
      (fun z : UnitSphere ↦ iteratedDerivWithin m
      (fun u ↦ angularHeatInverse r b a f u z) (Ici a) t) :=
    funext fun z ↦ iteratedDerivWithin_congr (fun u hu ↦ (hU u hu z).symm) ht
  change |scaledSphereWord J w (fun z ↦ iteratedDerivWithin m
    (fun u ↦ angularHeatInverse r b a A u z) (Ici a) t) y| ≤ _
  rw [hEq]
  exact (hbound w hw t ht y).trans_eq (by dsimp only [L₀, N]; ac_rfl)

end NLW
