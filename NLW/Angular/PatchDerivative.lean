module

public import NLW.Angular.Packets
public import NLW.Angular.SourcePatching
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import NLW.Angular.TaperJets
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.Linarith

/-! # Mixed time and angular derivative bounds for disjoint chart sources -/

public section

open Filter Metric
open scoped BigOperators ContDiff Topology

namespace NLW

open Function Set

/-- A time derivative of a scaled sphere word applied to the restricted source. -/
@[expose] noncomputable def mixedScaledSphereWord (J : ℝ) (w : List (Fin 3 × Fin 3))
    (m : ℕ) (f : ℝ → Space → ℝ) (t : ℝ) (y : UnitSphere) : ℝ :=
  iteratedDeriv m (fun u => scaledSphereWord J w (fun z => f u (z : Space)) y) t

/-- Intrinsic sphere words depend only on the germ on the sphere. -/
theorem eventuallyEq_scaledSphereWord (J : ℝ) (w : List (Fin 3 × Fin 3))
    {u v : UnitSphere → ℝ} {y : UnitSphere} (h : u =ᶠ[𝓝 y] v) :
    scaledSphereWord J w u =ᶠ[𝓝 y] scaledSphereWord J w v := by
  induction w with
  | nil => exact h
  | cons ij w ih =>
    filter_upwards [ih.eventuallyEq_nhds] with z hz
    by_cases hij : ij.1 = ij.2
    · simp only [scaledSphereWord, sphereAngularDerivative, dite_eq_right (not_not.mpr hij)]
    · have hzero : sphereMap (rotPlane ij.1 ij.2 hij 0) z = z :=
        Subtype.ext (rot_plane_zero_apply ij.1 ij.2 hij (z : Space))
      have hc : ContinuousAt (fun r => sphereMap (rotPlane ij.1 ij.2 hij r) z) 0 :=
        ((hasDerivAt_rot_plane ij.1 ij.2 hij 0 (z : Space)).continuousAt).codRestrict _
      have ht := hc.tendsto
      rw [hzero] at ht
      have heq := hz.comp_tendsto ht
      change (fun r => scaledSphereWord J w u (sphereMap (rotPlane ij.1 ij.2 hij r) z))
        =ᶠ[𝓝 0] (fun r => scaledSphereWord J w v (sphereMap (rotPlane ij.1 ij.2 hij r) z)) at heq
      rw [scaledSphereWord, scaledSphereWord]
      simp only [sphereAngularDerivative, dite_eq_left hij, heq.deriv_eq]

/-- Spatial germ agreement at every time preserves every mixed derivative at
the given sphere point. -/
theorem mixedScaledSphereWord_congr {f g : ℝ → Space → ℝ} {y : UnitSphere}
    (h : ∀ t, f t =ᶠ[𝓝 (y : Space)] g t) (J : ℝ) (w : List (Fin 3 × Fin 3))
    (m : ℕ) (t : ℝ) :
    mixedScaledSphereWord J w m f t y = mixedScaledSphereWord J w m g t y := by
  have heq : (fun u => scaledSphereWord J w (fun z => f u (z : Space)) y) =
      fun u => scaledSphereWord J w (fun z => g u (z : Space)) y :=
    funext fun u => (eventuallyEq_scaledSphereWord J w
      ((h u).comp_tendsto continuous_subtypeVal.continuousAt.tendsto)).eq_of_nhds
  simp only [mixedScaledSphereWord, heq]

private theorem mixedScaledSphereWord_zero (J : ℝ) (w : List (Fin 3 × Fin 3))
    (m : ℕ) (t : ℝ) (y : UnitSphere) :
    mixedScaledSphereWord J w m (fun _ _ => 0) t y = 0 := by
  have hz : scaledSphereWord J w (fun _ => 0) = fun _ => 0 := by
    simpa only [zero_mul] using scaledSphereWord_const_mul J w 0 (fun _ => 0)
  change iteratedDeriv m (fun _ : ℝ => scaledSphereWord J w (fun _ => 0) y) t = 0
  rw [hz]
  exact iteratedDeriv_const_zero

variable {ι : Type*} {s : Finset ι} {K : ι → Set Space} {f : ι → ℝ → Space → ℝ}

/-- On an open region missing every other support, every mixed word of the sum
agrees with the selected source. -/
theorem eqOn_mixedScaledSphereWord_sum_of_disjoint {i : ι} (hi : i ∈ s)
    {U : Set Space} (hU : IsOpen U) (havoid : ∀ k ∈ s, k ≠ i → Disjoint U (K k))
    (hzero : ∀ k ∈ s, ∀ t x, x ∉ K k → f k t x = 0)
    (J : ℝ) (w : List (Fin 3 × Fin 3)) (m : ℕ) (t : ℝ) :
    EqOn (mixedScaledSphereWord J w m (fun u x => ∑ k ∈ s, f k u x) t)
      (mixedScaledSphereWord J w m (f i) t) (Subtype.val ⁻¹' U) := by
  intro y hy
  apply mixedScaledSphereWord_congr _ J w m t
  intro u
  filter_upwards [hU.mem_nhds hy] with x hx
  exact eqOn_scaledAngularWord_sum_of_disjoint hi hU havoid hzero J u [] hx

/-- Off the finite union of closed supports every mixed word vanishes. -/
theorem mixedScaledSphereWord_sum_eq_zero_of_forall_notMem
    (hclosed : ∀ i ∈ s, IsClosed (K i))
    (hzero : ∀ i ∈ s, ∀ t x, x ∉ K i → f i t x = 0)
    {y : UnitSphere} (hy : ∀ i ∈ s, (y : Space) ∉ K i)
    (J : ℝ) (w : List (Fin 3 × Fin 3)) (m : ℕ) (t : ℝ) :
    mixedScaledSphereWord J w m (fun u x => ∑ k ∈ s, f k u x) t y = 0 := by
  have heq (u : ℝ) : (fun x => ∑ k ∈ s, f k u x) =ᶠ[𝓝 (y : Space)] (fun _ => 0) :=
    eventuallyEq_zero_scaledAngularWord_sum hclosed hzero hy J u []
  exact (mixedScaledSphereWord_congr heq J w m t).trans (mixedScaledSphereWord_zero J w m t y)

/-- Finite disjoint patching retains the common mixed-word bound at every
sphere point, including points on the boundary of a support. -/
theorem abs_mixedScaledSphereWord_sum_le_of_disjoint
    (hclosed : ∀ i ∈ s, IsClosed (K i))
    (hdisj : (s : Set ι).Pairwise (fun i k => Disjoint (K i) (K k)))
    (hzero : ∀ i ∈ s, ∀ t x, x ∉ K i → f i t x = 0)
    (J : ℝ) (w : List (Fin 3 × Fin 3)) (m : ℕ) (t : ℝ) (y : UnitSphere)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ i ∈ s, |mixedScaledSphereWord J w m (f i) t y| ≤ B) :
    |mixedScaledSphereWord J w m (fun u x => ∑ i ∈ s, f i u x) t y| ≤ B := by
  by_cases hy : ∃ i ∈ s, (y : Space) ∈ K i
  · obtain ⟨i, hi, hyi⟩ := hy
    obtain ⟨U, hU, hKU, havoid, _⟩ :=
      exists_isOpen_eqOn_scaledAngularWord_sum hi hclosed hdisj hzero
    rw [eqOn_mixedScaledSphereWord_sum_of_disjoint hi hU havoid hzero J w m t (hKU hyi)]
    exact hb i hi
  · rw [mixedScaledSphereWord_sum_eq_zero_of_forall_notMem hclosed hzero
      (fun i hi hyi => hy ⟨i, hi, hyi⟩) J w m t, abs_zero]
    exact hB

/-- At any time order, angular word and decay exponent, the maximum of the
individual constants suffices for the sum. An empty sum has constant zero. -/
theorem exists_abs_mixedScaledSphereWord_sum_le_weight_of_disjoint
    (hclosed : ∀ i ∈ s, IsClosed (K i))
    (hdisj : (s : Set ι).Pairwise (fun i k => Disjoint (K i) (K k)))
    (hzero : ∀ i ∈ s, ∀ t x, x ∉ K i → f i t x = 0)
    (J a c : ℝ) (w : List (Fin 3 × Fin 3)) (m j : ℕ)
    (hb : ∀ i ∈ s, ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ a, ∀ y : UnitSphere,
      |mixedScaledSphereWord J w m (f i) t y| ≤ M * ((1 + t / c) ^ j)⁻¹) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ a, ∀ y : UnitSphere,
      |mixedScaledSphereWord J w m (fun u x => ∑ i ∈ s, f i u x) t y| ≤
        M * ((1 + t / c) ^ j)⁻¹ := by
  classical
  by_cases hs : s.Nonempty
  · have hconst (i : ι) : ∃ M : ℝ, 0 ≤ M ∧ (i ∈ s → ∀ t ≥ a, ∀ y : UnitSphere,
        |mixedScaledSphereWord J w m (f i) t y| ≤ M * ((1 + t / c) ^ j)⁻¹) := by
      by_cases hi : i ∈ s
      · obtain ⟨M, hM, hbound⟩ := hb i hi
        exact ⟨M, hM, fun _ => hbound⟩
      · exact ⟨0, le_rfl, fun h => (hi h).elim⟩
    choose M hM hbound using hconst
    have ⟨i₀, hi₀⟩ := hs
    have hsup : 0 ≤ s.sup' hs M := (hM i₀).trans (Finset.le_sup' M hi₀)
    refine ⟨s.sup' hs M, hsup, fun t ht y => ?_⟩
    let W : ℝ := ((1 + t / c) ^ j)⁻¹
    have hMW (i : ι) (hi : i ∈ s) : 0 ≤ M i * W :=
      (abs_nonneg _).trans (hbound i hi t ht y)
    have hle (i : ι) (hi : i ∈ s) : M i * W ≤ s.sup' hs M * W := by
      by_cases hW : 0 ≤ W
      · exact mul_le_mul_of_nonneg_right (Finset.le_sup' M hi) hW
      · have hz (k : ι) (hk : k ∈ s) : M k = 0 :=
          (nonpos_of_mul_nonneg_left (hMW k hk) (lt_of_not_ge hW)).antisymm (hM k)
        have hsup_zero : s.sup' hs M = 0 :=
          (Finset.sup'_le hs M (fun k hk => (hz k hk).le)).antisymm hsup
        rw [hz i hi, hsup_zero]
    exact abs_mixedScaledSphereWord_sum_le_of_disjoint hclosed hdisj hzero J w m t y
      ((hMW i₀ hi₀).trans (hle i₀ hi₀))
      (fun i hi => (hbound i hi t ht y).trans (hle i hi))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    exact ⟨0, le_rfl, fun t _ y => by
      simp only [Finset.sum_empty, mixedScaledSphereWord_zero, abs_zero, zero_mul, le_refl]⟩

section ChartTapers

variable {q : ι → UnitSphere} {g : ι → ℝ → Space → ℝ} {δ r R : ℝ}

private theorem chart_closedBalls_disjoint (hδ : 0 < δ) (hR : R ≤ 4 * δ)
    (hsep : (s : Set ι).Pairwise (fun i k => 10 * δ ≤ dist (q i) (q k))) :
    (s : Set ι).Pairwise (fun i k =>
      Disjoint (closedBall (q i : Space) R) (closedBall (q k : Space) R)) := by
  intro i hi k hk hik
  apply closedBall_disjoint_closedBall
  change R + R < dist (q i) (q k)
  linarith only [hδ, hR, hsep hi hk hik]

private theorem chartTaperedSource_zero_off_closedBall (hr : 0 < r) (hrR : r < R)
    (i : ι) (t : ℝ) (x : Space) (hx : x ∉ closedBall (q i : Space) R) :
    chartTaperedSource (q i) hr hrR (g i) t x = 0 :=
  chartTaperedSource_eq_zero _ hr hrR _ t (le_of_not_ge fun h => hx (mem_closedBall.mpr h))

/-- All mixed derivatives of the patched taper agree with the raw data on its
open chord-ball core. -/
theorem eqOn_mixedScaledSphereWord_sum_chartTaperedSource
    (hδ : 0 < δ) (hr : 0 < r) (hrR : r < R) (hR : R ≤ 4 * δ)
    (hsep : (s : Set ι).Pairwise (fun i k => 10 * δ ≤ dist (q i) (q k)))
    {i : ι} (hi : i ∈ s) (J : ℝ) (w : List (Fin 3 × Fin 3)) (m : ℕ) (t : ℝ) :
    EqOn (mixedScaledSphereWord J w m
        (fun u x => ∑ k ∈ s, chartTaperedSource (q k) hr hrR (g k) u x) t)
      (mixedScaledSphereWord J w m (g i) t) (Subtype.val ⁻¹' ball (q i : Space) r) := by
  intro y hy
  apply mixedScaledSphereWord_congr _ J w m t
  intro u
  filter_upwards [isOpen_ball.mem_nhds hy] with x hx
  exact eqOn_scaledAngularWord_sum_chartTaperedSource hδ hr hrR hR hsep hi J u [] hx

/-- Disjoint chart tapers retain the common mixed-word bound across the entire
sphere, with the same constant even at the support boundaries. -/
theorem abs_mixedScaledSphereWord_sum_chartTaperedSource_le
    (hδ : 0 < δ) (hr : 0 < r) (hrR : r < R) (hR : R ≤ 4 * δ)
    (hsep : (s : Set ι).Pairwise (fun i k => 10 * δ ≤ dist (q i) (q k)))
    (J : ℝ) (w : List (Fin 3 × Fin 3)) (m : ℕ) (t : ℝ) (y : UnitSphere)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ i ∈ s,
      |mixedScaledSphereWord J w m (chartTaperedSource (q i) hr hrR (g i)) t y| ≤ B) :
    |mixedScaledSphereWord J w m
      (fun u x => ∑ i ∈ s, chartTaperedSource (q i) hr hrR (g i) u x) t y| ≤ B :=
  abs_mixedScaledSphereWord_sum_le_of_disjoint (fun _ _ => isClosed_closedBall)
    (chart_closedBalls_disjoint hδ hR hsep)
    (fun i _ => chartTaperedSource_zero_off_closedBall hr hrR i) J w m t y hB hb

/-- The patched source is jointly smooth for data smooth on larger charts.
For every mixed order it inherits the individual polynomial decay constants
by taking their maximum. -/
theorem contDiff_and_exists_abs_mixedScaledSphereWord_sum_chartTaperedSource_le_weight
    {J a c B : ℝ} (hδ : 0 < δ) (hr : 0 < r) (hrR : r < R) (hR : R ≤ 4 * δ) (hRB : R < B)
    (hsep : (s : Set ι).Pairwise (fun i k => 10 * δ ≤ dist (q i) (q k)))
    (hg : ∀ i ∈ s, ContDiffOn ℝ ∞ (uncurry (g i)) (Prod.snd ⁻¹' ball (q i : Space) B))
    (hb : ∀ i ∈ s, ∀ w m j, ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ a, ∀ y : UnitSphere,
      |mixedScaledSphereWord J w m (chartTaperedSource (q i) hr hrR (g i)) t y| ≤
        M * ((1 + t / c) ^ j)⁻¹) :
    let F := fun u x => ∑ i ∈ s, chartTaperedSource (q i) hr hrR (g i) u x
    ContDiff ℝ ∞ (uncurry F) ∧ ∀ w m j, ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ a, ∀ y : UnitSphere,
      |mixedScaledSphereWord J w m F t y| ≤ M * ((1 + t / c) ^ j)⁻¹ := by
  refine ⟨contDiff_sum_spacetime fun i hi => contDiff_chartTaperedSource _ hr hrR hRB (hg i hi),
    fun w m j => ?_⟩
  exact exists_abs_mixedScaledSphereWord_sum_le_weight_of_disjoint
    (fun _ _ => isClosed_closedBall) (chart_closedBalls_disjoint hδ hR hsep)
    (fun i _ => chartTaperedSource_zero_off_closedBall hr hrR i) J a c w m j
    (fun i hi => hb i hi w m j)

end ChartTapers

section PacketCharts

variable {J D r : ℝ} {n : ℕ} {p : Fin n → UnitSphere} {S : Fin n → Finset UnitSphere}
  {g : Fin n → ℝ → Space → ℝ}

private theorem packet_chart_separated (hδ : 0 < D / J)
    (hgeom : AngularPacketGeometry (D / J) r p S) :
    (↑(Finset.univ : Finset (Fin n)) : Set (Fin n)).Pairwise
      (fun i k => 10 * (D / J) ≤ dist (p i) (p k)) := by
  intro i _ k _ hik
  linarith only [hδ, hgeom.outer_separated hik]

/-- At the packet scale, tapers with chord radii (3D/J) and (4D/J) yield
a jointly smooth source, agree with the local data on each open core at every
mixed order, and preserve polynomial decay over the whole sphere. -/
theorem AngularPacketGeometry.patch_chartTaperedSource_mixed {a c B : ℝ}
    (hgeom : AngularPacketGeometry (D / J) r p S) (hJ : 0 < J) (hD : 0 < D)
    (hr : 0 < 3 * D / J) (hrR : 3 * D / J < 4 * D / J) (hRB : 4 * D / J < B)
    (hg : ∀ i, ContDiffOn ℝ ∞ (uncurry (g i)) (Prod.snd ⁻¹' ball (p i : Space) B))
    (hb : ∀ i w m j, ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ a, ∀ y : UnitSphere,
      |mixedScaledSphereWord J w m (chartTaperedSource (p i) hr hrR (g i)) t y| ≤
        M * ((1 + t / c) ^ j)⁻¹) :
    let F := fun u x => ∑ i, chartTaperedSource (p i) hr hrR (g i) u x
    ContDiff ℝ ∞ (uncurry F) ∧
      (∀ i w m t, EqOn (mixedScaledSphereWord J w m F t) (mixedScaledSphereWord J w m (g i) t)
        (Subtype.val ⁻¹' ball (p i : Space) (3 * D / J))) ∧
      ∀ w m j, ∃ M : ℝ, 0 ≤ M ∧ ∀ t ≥ a, ∀ y : UnitSphere,
        |mixedScaledSphereWord J w m F t y| ≤ M * ((1 + t / c) ^ j)⁻¹ := by
  have hδ := div_pos hD hJ
  have hR : 4 * D / J ≤ 4 * (D / J) := by rw [mul_div_assoc]
  have hsep := packet_chart_separated hδ hgeom
  obtain ⟨hsmooth, hdec⟩ :=
    contDiff_and_exists_abs_mixedScaledSphereWord_sum_chartTaperedSource_le_weight
      hδ hr hrR hR hRB hsep (fun i _ => hg i) (fun i _ => hb i)
  exact ⟨hsmooth, fun i w m t =>
    eqOn_mixedScaledSphereWord_sum_chartTaperedSource hδ hr hrR hR hsep
      (Finset.mem_univ i) J w m t, hdec⟩

/-- A uniform bound on mixed ambient jets of the raw chart data gives a bound
on the patched intrinsic word. The constant is the single-taper constant
depending only on the maximum word length. -/
theorem exists_bound_mixedScaledSphereWord_sum_packet_chartTaperedSource (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {J D r : ℝ} {n : ℕ} {p : Fin n → UnitSphere}
      {S : Fin n → Finset UnitSphere}, AngularPacketGeometry (D / J) r p S →
      1 ≤ J → 1 ≤ D →
      ∀ (hr : 0 < 3 * D / J) (hrR : 3 * D / J < 4 * D / J)
        {g : Fin n → ℝ → Space → ℝ}, (∀ i, ContDiff ℝ ∞ (uncurry (g i))) →
      ∀ (m : ℕ) (t : ℝ) {W : ℝ}, 0 < W →
        (∀ i k, k ≤ N → ∀ y : UnitSphere,
          ‖iteratedFDeriv ℝ k (fun z => iteratedDeriv m (fun u => g i u z) t) (y : Space)‖ ≤
            W * J ^ k) →
      ∀ (w : List (Fin 3 × Fin 3)), w.length ≤ N → ∀ y : UnitSphere,
        |mixedScaledSphereWord J w m
          (fun u x => ∑ i, chartTaperedSource (p i) hr hrR (g i) u x) t y| ≤ C * W := by
  obtain ⟨C, hC, hword⟩ := exists_bound_iteratedDeriv_scaledSphereWord_chartTaperedSource N
  refine ⟨C, hC, ?_⟩
  intro J D r n p S hgeom hJ hD hr hrR g hg m t W hW hb w hw y
  have hδ : 0 < D / J := div_pos (zero_lt_one.trans_le hD) (zero_lt_one.trans_le hJ)
  have hR : 4 * D / J ≤ 4 * (D / J) := by rw [mul_div_assoc]
  exact abs_mixedScaledSphereWord_sum_chartTaperedSource_le hδ hr hrR hR
    (packet_chart_separated hδ hgeom) J w m t y (mul_nonneg hC hW.le)
    (fun i _ => hword hJ hD hr hrR (p i) (hg i) m t hW (hb i) w hw y)

end PacketCharts

end NLW
