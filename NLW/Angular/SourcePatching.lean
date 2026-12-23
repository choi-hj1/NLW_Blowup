module

public import NLW.Angular.ChordAngle
public import NLW.Angular.HeatTheorem
public import NLW.Angular.PacketBump

import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

/-! # Patching smooth angular sources on disjoint charts

Scaled angular words depend only on the spatial germ. A finite sum with pairwise
disjoint closed supports therefore retains the word bound of an individual summand.
-/

public section

open Function Set
open scoped BigOperators ContDiff Topology

namespace NLW

/-- Scaled angular words preserve equality on a spatial neighborhood. -/
theorem eventuallyEq_scaledAngularWord (J : ℝ) (w : List (Fin 3 × Fin 3))
    {f g : Space → ℝ} {x : Space} (h : f =ᶠ[𝓝 x] g) :
    scaledAngularWord J w f =ᶠ[𝓝 x] scaledAngularWord J w g := by
  induction w with
  | nil => exact h
  | cons ij w ih =>
    filter_upwards [ih.fderiv (𝕜 := ℝ)] with y hy
    simp only [scaledAngularWord, angularDerivative, hy]

/-- Every scaled angular word vanishes on the zero field. -/
private theorem scaledAngularWord_zero_fun (J : ℝ) (w : List (Fin 3 × Fin 3)) :
    scaledAngularWord J w (fun _ => 0) = fun _ => 0 := by
  induction w with
  | nil => rfl
  | cons ij w ih =>
    simp only [scaledAngularWord, ih, angularDerivative, fderiv_const_apply,
      zero_apply, mul_zero]

variable {ι : Type*} {s : Finset ι} {K : ι → Set Space} {f : ι → ℝ → Space → ℝ}

/-- A finite pointwise sum of sources is jointly smooth in time and space. -/
theorem contDiff_sum_spacetime (hf : ∀ i ∈ s, ContDiff ℝ ∞ (uncurry (f i))) :
    ContDiff ℝ ∞ (uncurry (fun t x => ∑ i ∈ s, f i t x)) := by
  change ContDiff ℝ ∞ (fun p : ℝ × Space => ∑ i ∈ s, uncurry (f i) p)
  exact ContDiff.sum hf

/-- On any open set missing the other supports, the sum agrees with the selected
source for all times and all scaled angular words, including the empty word. -/
theorem eqOn_scaledAngularWord_sum_of_disjoint {i : ι} (hi : i ∈ s) {U : Set Space}
    (hU : IsOpen U) (havoid : ∀ k ∈ s, k ≠ i → Disjoint U (K k))
    (hzero : ∀ k ∈ s, ∀ t x, x ∉ K k → f k t x = 0)
    (J t : ℝ) (w : List (Fin 3 × Fin 3)) :
    EqOn (scaledAngularWord J w (fun x => ∑ k ∈ s, f k t x))
      (scaledAngularWord J w (f i t)) U := by
  intro x hx
  have heq : (fun y => ∑ k ∈ s, f k t y) =ᶠ[𝓝 x] f i t := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact Finset.sum_eq_single_of_mem i hi fun k hk hki =>
      hzero k hk t y (fun hyk => Set.disjoint_left.mp (havoid k hk hki) hy hyk)
  exact (eventuallyEq_scaledAngularWord J w heq).eq_of_nhds

/-- Each support has an open neighborhood disjoint from every other support. On
that neighborhood one source gives the sum and all its scaled angular words. -/
theorem exists_isOpen_eqOn_scaledAngularWord_sum {i : ι} (hi : i ∈ s)
    (hclosed : ∀ k ∈ s, IsClosed (K k))
    (hdisj : (s : Set ι).Pairwise (fun k l => Disjoint (K k) (K l)))
    (hzero : ∀ k ∈ s, ∀ t x, x ∉ K k → f k t x = 0) :
    ∃ U : Set Space, IsOpen U ∧ K i ⊆ U ∧
      (∀ k ∈ s, k ≠ i → Disjoint U (K k)) ∧
      ∀ J t w, EqOn (scaledAngularWord J w (fun x => ∑ k ∈ s, f k t x))
        (scaledAngularWord J w (f i t)) U := by
  classical
  let U := (⋃ k ∈ s.erase i, K k)ᶜ
  have hU : IsOpen U := (isClosed_biUnion_finset (fun k hk =>
    hclosed k (Finset.mem_of_mem_erase hk))).isOpen_compl
  have havoid (k : ι) (hk : k ∈ s) (hki : k ≠ i) : Disjoint U (K k) := by
    refine Set.disjoint_left.mpr fun x hx hxk => hx ?_
    exact mem_iUnion₂.mpr ⟨k, Finset.mem_erase.mpr ⟨hki, hk⟩, hxk⟩
  refine ⟨U, hU, ?_, havoid, eqOn_scaledAngularWord_sum_of_disjoint hi hU havoid hzero⟩
  intro x hx hxu
  obtain ⟨k, hk, hxk⟩ := mem_iUnion₂.mp hxu
  have ⟨hki, hks⟩ := Finset.mem_erase.mp hk
  exact Set.disjoint_left.mp (hdisj hi hks hki.symm) hx hxk

/-- Off the finite union of closed supports, all words of the sum vanish locally. -/
theorem eventuallyEq_zero_scaledAngularWord_sum
    (hclosed : ∀ i ∈ s, IsClosed (K i))
    (hzero : ∀ i ∈ s, ∀ t x, x ∉ K i → f i t x = 0)
    {x : Space} (hx : ∀ i ∈ s, x ∉ K i) (J t : ℝ) (w : List (Fin 3 × Fin 3)) :
    scaledAngularWord J w (fun y => ∑ i ∈ s, f i t y) =ᶠ[𝓝 x] (fun _ => 0) := by
  have hU : IsOpen (⋃ i ∈ s, K i)ᶜ := (isClosed_biUnion_finset hclosed).isOpen_compl
  have hxU : x ∈ (⋃ i ∈ s, K i)ᶜ := fun hx' => by
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx'
    exact hx i hi hxi
  have heq : (fun y => ∑ i ∈ s, f i t y) =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [hU.mem_nhds hxU] with y hy
    exact Finset.sum_eq_zero (fun i hi => hzero i hi t y
      (fun hyi => hy (mem_iUnion₂.mpr ⟨i, hi, hyi⟩)))
  simpa only [scaledAngularWord_zero_fun] using eventuallyEq_scaledAngularWord J w heq

/-- A common pointwise bound is inherited with exactly the same constant, at any
time and ambient point. No smoothness is needed for this locality statement. -/
theorem abs_scaledAngularWord_sum_le_of_disjoint
    (hclosed : ∀ i ∈ s, IsClosed (K i))
    (hdisj : (s : Set ι).Pairwise (fun i k => Disjoint (K i) (K k)))
    (hzero : ∀ i ∈ s, ∀ t x, x ∉ K i → f i t x = 0)
    (J t : ℝ) (w : List (Fin 3 × Fin 3)) (x : Space) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ i ∈ s, |scaledAngularWord J w (f i t) x| ≤ B) :
    |scaledAngularWord J w (fun y => ∑ i ∈ s, f i t y) x| ≤ B := by
  by_cases hx : ∃ i ∈ s, x ∈ K i
  · obtain ⟨i, hi, hxi⟩ := hx
    obtain ⟨U, _, hKU, _, heq⟩ :=
      exists_isOpen_eqOn_scaledAngularWord_sum hi hclosed hdisj hzero
    rw [heq J t w (hKU hxi)]
    exact hbound i hi
  · rw [(eventuallyEq_zero_scaledAngularWord_sum hclosed hzero
        (fun i hi hxi => hx ⟨i, hi, hxi⟩) J t w).eq_of_nhds, abs_zero]
    exact hB

/-- At every unit center, the patched source has the same weighted bound as its
pieces whenever the common bound is nonnegative at the given time. -/
theorem abs_scaledAngularWord_sum_le_weight_of_disjoint
    (hclosed : ∀ i ∈ s, IsClosed (K i))
    (hdisj : (s : Set ι).Pairwise (fun i k => Disjoint (K i) (K k)))
    (hzero : ∀ i ∈ s, ∀ t x, x ∉ K i → f i t x = 0)
    (J a c M : ℝ) (w : List (Fin 3 × Fin 3)) (j : ℕ)
    (hM : ∀ t ≥ a, 0 ≤ M * ((1 + t / c) ^ j)⁻¹)
    (hbound : ∀ i ∈ s, ∀ t ≥ a, ∀ y : UnitSphere,
      |scaledAngularWord J w (f i t) (y : Space)| ≤ M * ((1 + t / c) ^ j)⁻¹) :
    ∀ t ≥ a, ∀ y : UnitSphere,
      |scaledAngularWord J w (fun x => ∑ i ∈ s, f i t x) (y : Space)| ≤
        M * ((1 + t / c) ^ j)⁻¹ := by
  intro t ht y
  exact abs_scaledAngularWord_sum_le_of_disjoint hclosed hdisj hzero J t w y
    (hM t ht) (fun i hi => hbound i hi t ht y)

/-- Disjoint patching preserves intrinsic source decay. For each order, one may
take the maximum of the individual decay constants, with zero for an empty family. -/
theorem HasScaledSphereSourceDecay.sum_of_disjoint {J a c : ℝ}
    (hclosed : ∀ i ∈ s, IsClosed (K i))
    (hdisj : (s : Set ι).Pairwise (fun i k => Disjoint (K i) (K k)))
    (hzero : ∀ i ∈ s, ∀ t x, x ∉ K i → f i t x = 0)
    (hf : ∀ i ∈ s, ContDiff ℝ ∞ (uncurry (f i)))
    (hdec : ∀ i ∈ s, HasScaledSphereSourceDecay J a c (f i)) :
    HasScaledSphereSourceDecay J a c (fun t x => ∑ i ∈ s, f i t x) := by
  classical
  intro w j
  by_cases hs : s.Nonempty
  · have hconst (i : ι) : ∃ M : ℝ, 0 ≤ M ∧ (i ∈ s → ∀ t ≥ a, ∀ y : UnitSphere,
        |scaledAngularWord J w (f i t) (y : Space)| ≤ M * ((1 + t / c) ^ j)⁻¹) := by
      by_cases hi : i ∈ s
      · obtain ⟨M, hM, hb⟩ := hdec i hi w j
        refine ⟨M, hM, fun _ t ht y => ?_⟩
        have hslice : ContDiff ℝ ∞ (f i t) :=
          (hf i hi).comp (contDiff_const.prodMk contDiff_id)
        simpa only [scaledSphereWord_restrict J w hslice] using hb t ht y
      · exact ⟨0, le_rfl, fun h => (hi h).elim⟩
    choose M hM hb using hconst
    refine ⟨s.sup' hs M, ?_, ?_⟩
    · obtain ⟨i, hi⟩ := hs
      exact (hM i).trans (Finset.le_sup' M hi)
    · intro t ht y
      have hslice : ContDiff ℝ ∞ (fun x => ∑ i ∈ s, f i t x) :=
        (contDiff_sum_spacetime hf).comp (contDiff_const.prodMk contDiff_id)
      rw [scaledSphereWord_restrict J w hslice]
      let W : ℝ := ((1 + t / c) ^ j)⁻¹
      have hMW (i : ι) (hi : i ∈ s) : 0 ≤ M i * W :=
        (abs_nonneg _).trans (hb i hi t ht y)
      have hle (i : ι) (hi : i ∈ s) : M i * W ≤ s.sup' hs M * W := by
        by_cases hW : 0 ≤ W
        · exact mul_le_mul_of_nonneg_right (Finset.le_sup' M hi) hW
        · have hzeroM (k : ι) (hk : k ∈ s) : M k = 0 :=
            (nonpos_of_mul_nonneg_left (hMW k hk) (lt_of_not_ge hW)).antisymm (hM k)
          have hsup : s.sup' hs M = 0 :=
            (Finset.sup'_le hs M (fun k hk => (hzeroM k hk).le)).antisymm
              ((hM i).trans (Finset.le_sup' M hi))
          rw [hzeroM i hi, hsup]
      have hnonneg : 0 ≤ s.sup' hs M * W := by
        obtain ⟨i, hi⟩ := hs
        exact (hMW i hi).trans (hle i hi)
      exact abs_scaledAngularWord_sum_le_of_disjoint hclosed hdisj hzero J t w y hnonneg
        (fun i hi => (hb i hi t ht y).trans (hle i hi))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    refine ⟨0, le_rfl, fun t ht y => ?_⟩
    simp only [Finset.sum_empty, zero_mul, scaledSphereWord_restrict J w contDiff_const,
      scaledAngularWord_zero_fun, abs_zero, le_refl]

section ChartTapers

open Metric

/-- Multiply a chart source by a translated radial cutoff. Radii are
measured in ambient chord distance on the unit scale. -/
@[expose] noncomputable def chartTaperedSource (q : UnitSphere) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (g : ℝ → Space → ℝ) (t : ℝ) (x : Space) : ℝ :=
  radialCutoff hr hrR (x - (q : Space)) * g t x

/-- The taper preserves the original field on the closed inner ball. -/
theorem chartTaperedSource_eq_of_dist_le (q : UnitSphere) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (g : ℝ → Space → ℝ) (t : ℝ) {x : Space}
    (hx : dist x (q : Space) ≤ r) :
    chartTaperedSource q hr hrR g t x = g t x := by
  rw [dist_eq_norm] at hx
  rw [chartTaperedSource, radialCutoff_eq_one hr hrR hx, one_mul]

/-- The tapered source vanishes at and beyond the outer radius. -/
theorem chartTaperedSource_eq_zero (q : UnitSphere) {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (g : ℝ → Space → ℝ) (t : ℝ) {x : Space}
    (hx : R ≤ dist x (q : Space)) :
    chartTaperedSource q hr hrR g t x = 0 := by
  rw [dist_eq_norm] at hx
  rw [chartTaperedSource, radialCutoff_eq_zero hr hrR hx, zero_mul]

/-- Smoothness on a chart larger than the cutoff support suffices for global
joint smoothness of the tapered source. -/
theorem contDiff_chartTaperedSource (q : UnitSphere) {r R B : ℝ}
    (hr : 0 < r) (hrR : r < R) (hRB : R < B) {g : ℝ → Space → ℝ}
    (hg : ContDiffOn ℝ ∞ (uncurry g) (Prod.snd ⁻¹' ball (q : Space) B)) :
    ContDiff ℝ ∞ (uncurry (chartTaperedSource q hr hrR g)) := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hp : p.2 ∈ ball (q : Space) B
  · have hball : Prod.snd ⁻¹' ball (q : Space) B ∈ 𝓝 p :=
      (isOpen_ball.preimage continuous_snd).mem_nhds hp
    have hcut : ContDiff ℝ ∞ (fun y : ℝ × Space =>
        radialCutoff hr hrR (y.2 - (q : Space))) :=
      (contDiff_radialCutoff hr hrR).comp (contDiff_snd.sub contDiff_const)
    exact hcut.contDiffAt.mul (hg.contDiffAt hball)
  · have hp' : p.2 ∈ (closedBall (q : Space) R)ᶜ :=
      fun hp' => hp (mem_ball.mpr ((mem_closedBall.mp hp').trans_lt hRB))
    apply (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    have hU : Prod.snd ⁻¹' (closedBall (q : Space) R)ᶜ ∈ 𝓝 p :=
      (isClosed_closedBall.isOpen_compl.preimage continuous_snd).mem_nhds hp'
    filter_upwards [hU] with y hy
    exact chartTaperedSource_eq_zero q hr hrR g y.1
      (le_of_not_ge (fun h => hy (mem_closedBall.mpr h)))

/-- The ambient chord distance is bounded by the chord radius for an arc
threshold precisely when the spherical arc is bounded by that threshold. -/
theorem dist_le_chordRadius_iff_sphericalArc_le (y q : UnitSphere) {θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθπ : θ ≤ Real.pi) :
    dist (y : Space) (q : Space) ≤ 2 * Real.sin (θ / 2) ↔ sphericalArc y q ≤ θ := by
  change dist y q ≤ _ ↔ _
  rw [dist_eq_two_mul_sin_sphericalArc, mul_le_mul_iff_right₀ zero_lt_two,
    Real.strictMonoOn_sin.le_iff_le
      ⟨by linarith only [sphericalArc_nonneg y q, Real.pi_pos],
        by linarith only [sphericalArc_le_pi y q]⟩
      ⟨by linarith only [hθ₀, Real.pi_pos], by linarith only [hθπ]⟩]
  exact div_le_div_iff_of_pos_right zero_lt_two

/-- The chord-ball core on the unit sphere is the exact open arc-ball core. -/
theorem mem_ball_chordRadius_iff_sphericalArc_lt (y q : UnitSphere) {θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθπ : θ ≤ Real.pi) :
    (y : Space) ∈ ball (q : Space) (2 * Real.sin (θ / 2)) ↔ sphericalArc y q < θ := by
  rw [mem_ball]
  change dist y q < _ ↔ _
  rw [dist_eq_two_mul_sin_sphericalArc, mul_lt_mul_iff_right₀ zero_lt_two,
    Real.strictMonoOn_sin.lt_iff_lt
      ⟨by linarith only [sphericalArc_nonneg y q, Real.pi_pos],
        by linarith only [sphericalArc_le_pi y q]⟩
      ⟨by linarith only [hθ₀, Real.pi_pos], by linarith only [hθπ]⟩]
  exact div_lt_div_iff_of_pos_right zero_lt_two

/-- The chord radii for the geodesic taper thresholds 3D and 4D are positive
and ordered, and the outer chord radius fits within the 4D ambient ball.
Here D is measured on the unit scale. -/
theorem chordRadii_three_four {D : ℝ} (hD : 0 < D) (hπ : 4 * D ≤ Real.pi) :
    0 < 2 * Real.sin (3 * D / 2) ∧
      2 * Real.sin (3 * D / 2) < 2 * Real.sin (4 * D / 2) ∧
      2 * Real.sin (4 * D / 2) ≤ 4 * D := by
  refine ⟨mul_pos zero_lt_two (Real.sin_pos_of_pos_of_lt_pi
    (by linarith only [hD]) (by linarith only [hD, hπ])), ?_, ?_⟩
  · exact mul_lt_mul_of_pos_left
      (Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith only [hD, Real.pi_pos])
        (by linarith only [hπ]) (by linarith only [hD])) zero_lt_two
  · linarith only [Real.sin_le (show 0 ≤ 4 * D / 2 by linarith only [hD])]

/-- The cutoff preserves the field up to its inner spherical arc threshold. -/
theorem chartTaperedSource_eq_of_sphericalArc_le (y q : UnitSphere) {θ R : ℝ}
    (hθ₀ : 0 ≤ θ) (hθπ : θ ≤ Real.pi) (hr : 0 < 2 * Real.sin (θ / 2))
    (hrR : 2 * Real.sin (θ / 2) < R) (g : ℝ → Space → ℝ) (t : ℝ)
    (hy : sphericalArc y q ≤ θ) :
    chartTaperedSource q hr hrR g t (y : Space) = g t (y : Space) :=
  chartTaperedSource_eq_of_dist_le q hr hrR g t
    ((dist_le_chordRadius_iff_sphericalArc_le y q hθ₀ hθπ).mpr hy)

/-- The cutoff is zero starting at its outer spherical arc threshold. -/
theorem chartTaperedSource_eq_zero_of_le_sphericalArc (y q : UnitSphere) {r θ : ℝ}
    (hθ₀ : 0 ≤ θ) (hθπ : θ ≤ Real.pi) (hr : 0 < r) (hrR : r < 2 * Real.sin (θ / 2))
    (g : ℝ → Space → ℝ) (t : ℝ) (hy : θ ≤ sphericalArc y q) :
    chartTaperedSource q hr hrR g t (y : Space) = 0 :=
  chartTaperedSource_eq_zero q hr hrR g t
    (le_of_not_gt fun h => hy.not_gt
      ((mem_ball_chordRadius_iff_sphericalArc_lt y q hθ₀ hθπ).mp (mem_ball.mpr h)))

/-- A geodesic separation of 20D implies the chord separation needed for
disjoint tapered supports. -/
theorem ten_mul_le_dist_of_twenty_mul_le_sphericalArc {D : ℝ} {y q : UnitSphere}
    (h : 20 * D ≤ sphericalArc y q) : 10 * D ≤ dist y q := by
  have hcoeff : Real.pi / 2 ≤ 2 := by linarith only [Real.pi_le_four]
  have hdist : sphericalArc y q ≤ 2 * dist y q :=
    (sphericalArc_le_pi_div_two_mul_dist y q).trans
      (mul_le_mul_of_nonneg_right hcoeff dist_nonneg)
  linarith only [h, hdist]

variable {q : ι → UnitSphere} {g : ι → ℝ → Space → ℝ} {D r R : ℝ}

private theorem chartTaperedSource_disjoint (hD : 0 < D)
    (hsep : (s : Set ι).Pairwise (fun i k => 10 * D ≤ dist (q i) (q k))) :
    (s : Set ι).Pairwise (fun i k =>
      Disjoint (closedBall (q i : Space) (4 * D)) (closedBall (q k : Space) (4 * D))) := by
  intro i hi k hk hik
  apply closedBall_disjoint_closedBall
  change 4 * D + 4 * D < dist (q i) (q k)
  linarith only [hD, hsep hi hk hik]

private theorem chartTaperedSource_zero_off_chart (hr : 0 < r) (hrR : r < R)
    (hR : R ≤ 4 * D) (i : ι) (t : ℝ) {x : Space}
    (hx : x ∉ closedBall (q i : Space) (4 * D)) :
    chartTaperedSource (q i) hr hrR (g i) t x = 0 := by
  apply chartTaperedSource_eq_zero
  exact hR.trans (le_of_not_ge (fun h => hx (mem_closedBall.mpr h)))

/-- Patching smooth tapers on charts with chord separation at least 10D retains
their common angular word bound. This covers 20D geodesic separation and the
exact geodesic taper thresholds 3D and 4D. -/
theorem abs_scaledAngularWord_sum_chartTaperedSource_le (hD : 0 < D)
    (hr : 0 < r) (hrR : r < R) (hR : R ≤ 4 * D)
    (hsep : (s : Set ι).Pairwise (fun i k => 10 * D ≤ dist (q i) (q k)))
    (J t : ℝ) (w : List (Fin 3 × Fin 3)) (y : UnitSphere) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ i ∈ s, |scaledAngularWord J w
      (chartTaperedSource (q i) hr hrR (g i) t) (y : Space)| ≤ B) :
    |scaledAngularWord J w (fun x => ∑ i ∈ s, chartTaperedSource (q i) hr hrR (g i) t x)
      (y : Space)| ≤ B :=
  abs_scaledAngularWord_sum_le_of_disjoint (fun _ _ => isClosed_closedBall)
    (chartTaperedSource_disjoint hD hsep)
    (fun i _ t _ hx => chartTaperedSource_zero_off_chart hr hrR hR i t hx)
    J t w y hB hbound

/-- The patched chart source is globally smooth and has intrinsic source decay
if each tapered piece does. Raw data need only be smooth on charts extending
past the outer cutoff radius. -/
theorem contDiff_and_hasScaledSphereSourceDecay_sum_chartTaperedSource
    {J a c B : ℝ} (hD : 0 < D) (hr : 0 < r) (hrR : r < R) (hR : R ≤ 4 * D) (hRB : R < B)
    (hsep : (s : Set ι).Pairwise (fun i k => 10 * D ≤ dist (q i) (q k)))
    (hg : ∀ i ∈ s, ContDiffOn ℝ ∞ (uncurry (g i))
      (Prod.snd ⁻¹' ball (q i : Space) B))
    (hdec : ∀ i ∈ s, HasScaledSphereSourceDecay J a c (chartTaperedSource (q i) hr hrR (g i))) :
    let F := fun t x => ∑ i ∈ s, chartTaperedSource (q i) hr hrR (g i) t x
    ContDiff ℝ ∞ (uncurry F) ∧ HasScaledSphereSourceDecay J a c F := by
  have hf (i : ι) (hi : i ∈ s) :
      ContDiff ℝ ∞ (uncurry (chartTaperedSource (q i) hr hrR (g i))) :=
    contDiff_chartTaperedSource _ hr hrR hRB (hg i hi)
  exact ⟨contDiff_sum_spacetime hf,
    HasScaledSphereSourceDecay.sum_of_disjoint (fun _ _ => isClosed_closedBall)
      (chartTaperedSource_disjoint hD hsep)
      (fun i _ t _ hx => chartTaperedSource_zero_off_chart hr hrR hR i t hx) hf hdec⟩

/-- On a chart's open core the patched source agrees with the raw local data,
for all times and scaled angular words. -/
theorem eqOn_scaledAngularWord_sum_chartTaperedSource
    (hD : 0 < D) (hr : 0 < r) (hrR : r < R) (hR : R ≤ 4 * D)
    (hsep : (s : Set ι).Pairwise (fun i k => 10 * D ≤ dist (q i) (q k)))
    {i : ι} (hi : i ∈ s) (J t : ℝ) (w : List (Fin 3 × Fin 3)) :
    EqOn (scaledAngularWord J w (fun x => ∑ k ∈ s, chartTaperedSource (q k) hr hrR (g k) t x))
      (scaledAngularWord J w (g i t)) (ball (q i : Space) r) := by
  have havoid (k : ι) (hk : k ∈ s) (hki : k ≠ i) :
      Disjoint (ball (q i : Space) r) (closedBall (q k : Space) (4 * D)) :=
    (chartTaperedSource_disjoint hD hsep hi hk hki.symm).mono_left
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (hrR.le.trans hR)))
  refine (eqOn_scaledAngularWord_sum_of_disjoint hi isOpen_ball havoid
    (fun k _ t _ hx => chartTaperedSource_zero_off_chart hr hrR hR k t hx) J t w).trans ?_
  intro x hx
  apply (eventuallyEq_scaledAngularWord J w ?_).eq_of_nhds
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  exact chartTaperedSource_eq_of_dist_le _ hr hrR _ _ (mem_ball.mp hy).le

end ChartTapers

end NLW
