module

public import NLW.Scalar.RiccatiMap
public import NLW.Scalar.StripFourier
import NLW.Scalar.WienerFixed
import Mathlib.Tactic.Linarith

/-! # The cutoff Riccati fixed point (Section 8.8, Lemma 8.12)

The closed Wiener unit ball gives a common domain for the contraction at
large scales. The inverse multiplier bounds the support of the resulting
Fourier coefficients uniformly on bounded scale intervals.
-/

public section

open Filter Set
open scoped Topology

namespace NLW

/-- The regime in which the cutoff Riccati map preserves the Wiener unit ball
and contracts there by a factor at most one half. -/
@[expose] def riccatiSolutionValid (a : ℝ) (V : ℤ → ℂ) (k : ℝ) : Prop :=
  0 ≤ a ∧ WienerSummable a V ∧ 0 < k ∧ 8 * wienerNorm a V ≤ k ^ 2

variable {a k : ℝ} {V : ℤ → ℂ}

/-- Every scale beyond the explicit linear threshold lies in the contraction regime. -/
theorem riccatiSolutionValid_of_large (ha : 0 ≤ a) (hV : WienerSummable a V)
    (hk : 1 + 8 * wienerNorm a V ≤ k) : riccatiSolutionValid a V k :=
  ⟨ha, hV, (riccatiMap_scale_bounds hk).1, (riccatiMap_scale_bounds hk).2.2⟩

/-- The cutoff Riccati map has exactly one fixed point in the weighted Wiener unit ball. -/
theorem existsUnique_riccatiMap_fixedPoint (h : riccatiSolutionValid a V k) :
    ∃! g, WienerSummable a g ∧ wienerNorm a g ≤ 1 ∧ riccatiMap V k g = g := by
  obtain ⟨ha, hV, hk, hlarge⟩ := h
  have hball : 4 * wienerNorm a V ≤ k ^ 2 := by
    linarith only [hlarge, wienerNorm_nonneg a V]
  refine existsUnique_wiener_fixedPoint a (riccatiMap V k) (fun g hg hn => ?_) ?_
  · exact mapsTo_riccatiMap_unitBall ha hk hV hball ⟨hg, hn⟩
  · intro g f hg hgn hf hfn
    exact wienerNorm_riccatiMap_sub_le_half ha hk hV hg hf hgn hfn hlarge

/-- The unique cutoff Riccati fixed point in the weighted Wiener unit ball,
extended by zero outside the contraction regime. -/
noncomputable def riccatiSolution (a : ℝ) (V : ℤ → ℂ) (k : ℝ) : ℤ → ℂ := by
  classical
  exact if h : riccatiSolutionValid a V k then
    (existsUnique_riccatiMap_fixedPoint h).exists.choose else 0

/-- Outside the contraction regime the extended family is zero. -/
theorem riccatiSolution_eq_zero_of_not_valid (h : ¬riccatiSolutionValid a V k) :
    riccatiSolution a V k = 0 := by
  classical
  rw [riccatiSolution, dite_eq_right h]

/-- The selected solution is in the weighted Wiener unit ball and satisfies the fixed identity. -/
theorem riccatiSolution_spec (h : riccatiSolutionValid a V k) :
    WienerSummable a (riccatiSolution a V k) ∧ wienerNorm a (riccatiSolution a V k) ≤ 1 ∧
      riccatiMap V k (riccatiSolution a V k) = riccatiSolution a V k := by
  classical
  rw [riccatiSolution, dite_eq_left h]
  exact (existsUnique_riccatiMap_fixedPoint h).exists.choose_spec

/-- The total scale family is weighted summable for every scale. -/
theorem wienerSummable_riccatiSolution (a : ℝ) (V : ℤ → ℂ) (k : ℝ) :
    WienerSummable a (riccatiSolution a V k) := by
  by_cases h : riccatiSolutionValid a V k
  · exact (riccatiSolution_spec h).1
  · rw [riccatiSolution_eq_zero_of_not_valid h]
    exact wienerSummable_zero a

/-- The Riccati solution is fixed by the cutoff map throughout the contraction regime. -/
theorem riccatiMap_riccatiSolution (h : riccatiSolutionValid a V k) :
    riccatiMap V k (riccatiSolution a V k) = riccatiSolution a V k :=
  (riccatiSolution_spec h).2.2

/-- Any fixed point in the weighted Wiener unit ball equals the selected solution. -/
theorem eq_riccatiSolution_of_fixedPoint (h : riccatiSolutionValid a V k) {g : ℤ → ℂ}
    (hg : WienerSummable a g) (hgn : wienerNorm a g ≤ 1) (hfix : riccatiMap V k g = g) :
    g = riccatiSolution a V k :=
  (existsUnique_riccatiMap_fixedPoint h).unique ⟨hg, hgn, hfix⟩ (riccatiSolution_spec h)

/-- The solution gains two inverse powers of scale with constant `4 * wienerNorm a V`. -/
theorem wienerNorm_riccatiSolution_le (a : ℝ) (V : ℤ → ℂ) (k : ℝ) :
    wienerNorm a (riccatiSolution a V k) ≤ 4 * wienerNorm a V / k ^ 2 := by
  by_cases h : riccatiSolutionValid a V k
  · have hs := riccatiSolution_spec h
    calc
      _ = wienerNorm a (riccatiMap V k (riccatiSolution a V k)) :=
        congrArg (wienerNorm a) hs.2.2.symm
      _ ≤ _ := wienerNorm_riccatiMap_le_of_le_one h.1 h.2.2.1 h.2.1 hs.1 hs.2.1
  · rw [riccatiSolution_eq_zero_of_not_valid h, wienerNorm_zero]
    exact div_nonneg (mul_nonneg (by norm_num) (wienerNorm_nonneg _ _)) (sq_nonneg _)

/-- The solution vanishes at the cutoff edge and at every larger frequency. -/
theorem riccatiSolution_eq_zero_of_le_abs (a : ℝ) (V : ℤ → ℂ) {k : ℝ} {j : ℤ}
    (hj : 3 * k / 4 ≤ |(j : ℝ)|) : riccatiSolution a V k j = 0 := by
  by_cases h : riccatiSolutionValid a V k
  · exact (congrFun (riccatiMap_riccatiSolution h) j).symm.trans
      (riccatiMap_eq_zero V _ h.2.2.1 hj)
  · rw [riccatiSolution_eq_zero_of_not_valid h]
    rfl

/-- Every nonzero coefficient has index strictly inside the cutoff band. -/
theorem support_riccatiSolution_subset (a : ℝ) (V : ℤ → ℂ) (k : ℝ) :
    Function.support (riccatiSolution a V k) ⊆ {j | |(j : ℝ)| < 3 * k / 4} := by
  intro j hj
  exact lt_of_not_ge fun hj' => hj (riccatiSolution_eq_zero_of_le_abs a V hj')

private theorem mem_Icc_of_abs_cast_lt {j N : ℤ} (hj : |(j : ℝ)| < (N : ℝ)) :
    j ∈ Icc (-N) N := by
  obtain ⟨hl, hu⟩ := abs_lt.mp hj
  exact ⟨Int.cast_le.mp (by simpa only [Int.cast_neg] using hl.le), Int.cast_le.mp hu.le⟩

/-- A single finite set contains the solution supports for all scales bounded by `K`. -/
theorem exists_finset_support_riccatiSolution (a : ℝ) (V : ℤ → ℂ) (K : ℝ) :
    ∃ s : Finset ℤ, ∀ k ≤ K, Function.support (riccatiSolution a V k) ⊆ (s : Set ℤ) := by
  obtain ⟨N, hN⟩ := exists_int_gt (3 * K / 4)
  let s := Set.finite_Icc (-N) N
  refine ⟨s.toFinset, fun k hk j hj => s.mem_toFinset.mpr ?_⟩
  have hj' := support_riccatiSolution_subset a V k hj
  change |(j : ℝ)| < 3 * k / 4 at hj'
  exact mem_Icc_of_abs_cast_lt (hj'.trans (by linarith only [hk, hN]))

/-- Near any scale the Fourier supports are contained in a common finite set. -/
theorem eventually_support_riccatiSolution_subset_finset (a : ℝ) (V : ℤ → ℂ) (k : ℝ) :
    ∃ s : Finset ℤ, ∀ᶠ l in 𝓝 k, Function.support (riccatiSolution a V l) ⊆ (s : Set ℤ) := by
  obtain ⟨s, hs⟩ := exists_finset_support_riccatiSolution a V (k + 1)
  exact ⟨s, (gt_mem_nhds (lt_add_of_pos_right k zero_lt_one)).mono fun l hl => hs l hl.le⟩

/-- A holomorphic pi-periodic potential on a strip supplies the required Wiener input. -/
theorem riccatiSolutionValid_stripFourierCoeff {U : ℂ → ℂ} (ha : 0 < a)
    (hU : DifferentiableOn ℂ U (horizontalStrip a))
    (hper : EqOn (fun z : ℂ => U (z + (Real.pi : ℂ))) U (horizontalStrip a))
    (hk : 1 + 8 * wienerNorm a (stripFourierCoeff U) ≤ k) :
    riccatiSolutionValid a (stripFourierCoeff U) k :=
  riccatiSolutionValid_of_large ha.le (summable_weighted_stripFourierCoeff ha hU hper) hk

/-- The analytic potential's Fourier coefficients give a unique Wiener unit-ball solution. -/
theorem existsUnique_riccatiMap_stripFourierCoeff_fixedPoint {U : ℂ → ℂ} (ha : 0 < a)
    (hU : DifferentiableOn ℂ U (horizontalStrip a))
    (hper : EqOn (fun z : ℂ => U (z + (Real.pi : ℂ))) U (horizontalStrip a))
    (hk : 1 + 8 * wienerNorm a (stripFourierCoeff U) ≤ k) :
    ∃! g, WienerSummable a g ∧ wienerNorm a g ≤ 1 ∧
      riccatiMap (stripFourierCoeff U) k g = g :=
  existsUnique_riccatiMap_fixedPoint (riccatiSolutionValid_stripFourierCoeff ha hU hper hk)

/-- The distance between two solutions is at most twice the change of the
cutoff map with the input held at the second solution. -/
theorem wienerNorm_riccatiSolution_sub_le {l : ℝ}
    (hk : riccatiSolutionValid a V k) (hl : riccatiSolutionValid a V l) :
    wienerNorm a (riccatiSolution a V k - riccatiSolution a V l) ≤
      2 * wienerNorm a (riccatiMap V k (riccatiSolution a V l) -
        riccatiMap V l (riccatiSolution a V l)) := by
  let f := riccatiSolution a V k
  let g := riccatiSolution a V l
  have hf := riccatiSolution_spec hk
  have hg := riccatiSolution_spec hl
  have htriangle :
      wienerNorm a (riccatiMap V k f - riccatiMap V l g) ≤
        wienerNorm a (riccatiMap V k f - riccatiMap V k g) +
        wienerNorm a (riccatiMap V k g - riccatiMap V l g) := by
    have h := wienerNorm_add_le
      ((wienerSummable_riccatiMap a V f hk.2.2.1).sub
        (wienerSummable_riccatiMap a V g hk.2.2.1))
      ((wienerSummable_riccatiMap a V g hk.2.2.1).sub
        (wienerSummable_riccatiMap a V g hl.2.2.1))
    rwa [sub_add_sub_cancel] at h
  have hLip := wienerNorm_riccatiMap_sub_le_half hk.1 hk.2.2.1 hk.2.1
    hf.1 hg.1 hf.2.1 hg.2.1 hk.2.2.2
  change wienerNorm a (riccatiMap V k f - riccatiMap V k g) ≤
    (1 / 2) * wienerNorm a (f - g) at hLip
  have hfixed : riccatiMap V k f - riccatiMap V l g = f - g :=
    congrArg₂ (· - ·) hf.2.2 hg.2.2
  rw [hfixed] at htriangle
  change wienerNorm a (f - g) ≤
    2 * wienerNorm a (riccatiMap V k g - riccatiMap V l g)
  linarith only [htriangle, hLip]

private theorem continuousAt_riccatiMap_apply {g : ℤ → ℂ} {j : ℤ} (hk : 0 < k) :
    ContinuousAt (fun x => riccatiMap V x g j) k := by
  have hm : ContinuousAt (riccatiMultiplier (2 * (j : ℝ))) k :=
    (contDiffOn_riccatiMultiplier _).continuousOn.continuousAt (Ioi_mem_nhds hk)
  have hd : ContinuousAt (fun x : ℝ => 2 * (x : ℂ)) k :=
    (continuous_const.mul Complex.continuous_ofReal).continuousAt
  have hn : 2 * (k : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hk.ne')
  have hi : ContinuousAt (fun x : ℝ => Complex.I / (2 * (x : ℂ))) k :=
    continuousAt_const.div hd hn
  simp only [riccatiMap, riccatiInput, Pi.smul_apply, smul_eq_mul]
  exact hm.mul (hi.mul continuousAt_const)

private theorem tendsto_wienerNorm_riccatiMap_sub (a : ℝ) (V g : ℤ → ℂ) (hk : 0 < k) :
    Tendsto (fun x => wienerNorm a (riccatiMap V x g - riccatiMap V k g)) (𝓝 k) (𝓝 0) := by
  obtain ⟨N, hN⟩ := exists_int_gt (3 * (k + 1) / 4)
  let s := (Set.finite_Icc (-N) N).toFinset
  have hzero {x : ℝ} (hx : 0 < x) (hx' : x < k + 1) {j : ℤ} (hj : j ∉ s) :
      riccatiMap V x g j = 0 := by
    apply riccatiMap_eq_zero V g hx
    apply le_of_not_gt
    intro hj'
    exact hj ((Set.finite_Icc (-N) N).mem_toFinset.mpr
      (mem_Icc_of_abs_cast_lt (hj'.trans (by linarith only [hx', hN]))))
  have hterm (j : ℤ) : ContinuousAt (fun x =>
      wienerWeight a j * ‖riccatiMap V x g j - riccatiMap V k g j‖) k :=
    ((continuousAt_riccatiMap_apply hk).sub
      (continuousAt_const (y := riccatiMap V k g j))).norm.const_mul (wienerWeight a j)
  have hsum : Tendsto (fun x => ∑ j ∈ s,
      wienerWeight a j * ‖riccatiMap V x g j - riccatiMap V k g j‖) (𝓝 k) (𝓝 0) := by
    simpa only [sub_self, norm_zero, mul_zero, Finset.sum_const_zero] using
      (tendsto_finsetSum s fun j _ => (hterm j).tendsto)
  apply hsum.congr'
  have hupper : k < k + 1 := lt_add_of_pos_right k zero_lt_one
  filter_upwards [eventually_gt_nhds hk, gt_mem_nhds hupper] with x hx hx'
  change (∑ j ∈ s, wienerWeight a j * ‖riccatiMap V x g j - riccatiMap V k g j‖) =
    (∑' j, wienerWeight a j * ‖riccatiMap V x g j - riccatiMap V k g j‖)
  symm
  exact tsum_eq_sum fun j hj => by rw [hzero hx hx' hj, hzero hk hupper hj,
    sub_zero, norm_zero, mul_zero]

/-- The scale family is continuous in weighted Wiener norm within the contraction regime,
including at a positive endpoint of that regime. -/
theorem tendsto_wienerNorm_riccatiSolution_sub (h : riccatiSolutionValid a V k) :
    Tendsto (fun l => wienerNorm a (riccatiSolution a V l - riccatiSolution a V k))
      (𝓝[{l | riccatiSolutionValid a V l}] k) (𝓝 0) := by
  have hmap := (tendsto_wienerNorm_riccatiMap_sub a V (riccatiSolution a V k) h.2.2.1).const_mul 2
  have hlim := hmap.mono_left (nhdsWithin_le_nhds
    (s := {l | riccatiSolutionValid a V l}) (a := k))
  rw [mul_zero] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ => wienerNorm_nonneg _ _) ?_ hlim
  exact eventually_mem_nhdsWithin.mono fun _ hl => wienerNorm_riccatiSolution_sub_le hl h

/-- In particular, the Fourier coefficient family is continuous on the contraction regime. -/
theorem continuousOn_riccatiSolution (a : ℝ) (V : ℤ → ℂ) :
    ContinuousOn (riccatiSolution a V) {k | riccatiSolutionValid a V k} := by
  intro k hk
  apply continuousWithinAt_pi.mpr
  intro j
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hlim := tendsto_wienerNorm_riccatiSolution_sub hk
  refine squeeze_zero (fun _ => dist_nonneg) (fun l => ?_) hlim
  have hs := (wienerSummable_riccatiSolution a V l).sub (wienerSummable_riccatiSolution a V k)
  rw [dist_eq_norm]
  calc
    _ ≤ wienerWeight a j * ‖riccatiSolution a V l j - riccatiSolution a V k j‖ :=
      le_mul_of_one_le_left (norm_nonneg _) (one_le_wienerWeight hk.1 j)
    _ ≤ _ := hs.le_tsum j (fun i _ => mul_nonneg (wienerWeight_pos a i).le (norm_nonneg _))

end NLW
