module

public import NLW.Scalar.LevelScheduleBadOutput

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Frequency support for the growing level cutoffs

The support radius in the scaled covector is fixed for each cutoff. Subtracting
the spatially constant exterior symbol isolates the part with spatial variation.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "KS" => ST × Space

/-- The scaled-frequency ball for cutoff (i), with upper metric radius
`levelTransitionHi K width i` and ellipticity constant `c`. -/
@[expose] def levelScaledFrequencySet (K width : ℕ → ℝ) (c : ℝ) (i : ℕ) : Set Space :=
  Metric.closedBall 0 (levelTransitionHi K width i / Real.sqrt c)

/-- Each scaled-frequency ball is compact. -/
theorem isCompact_levelScaledFrequencySet (K width : ℕ → ℝ) (c : ℝ) (i : ℕ) :
    IsCompact (levelScaledFrequencySet K width c i) :=
  isCompact_closedBall _ _

/-- For centers tending to infinity, every bounded covector ball is eventually
inside the scaled-frequency balls. -/
theorem eventually_closedBall_subset_levelScaledFrequencySet
    {K width : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hK : Tendsto K atTop atTop)
    (hw : ∀ i, 0 < width i) (R : ℝ) :
    ∀ᶠ i in atTop, Metric.closedBall (0 : Space) R ⊆ levelScaledFrequencySet K width c i := by
  have hs := Real.sqrt_pos.mpr hc
  filter_upwards [hK.eventually_ge_atTop (max 1 (R * Real.sqrt c))] with i hi
  have hi' : 0 < K i := zero_lt_one.trans_le ((le_max_left _ _).trans hi)
  have hu := (levelTransition_bounds hi' (hw i)).2.2.1
  exact Metric.closedBall_subset_closedBall ((le_div_iff₀ hs).mpr
    (((le_max_right _ _).trans hi).trans hu.le))

/-- A fixed-physical-covector time derivative of the actual metric complement,
evaluated at the scaled covector for the observation time. -/
@[expose] def levelScaledTimeJet (H : ℝ → ℝ) (g : Fin 3 → Fin 3 → ST → ℝ)
    (lo hi a : ℝ) (j : ℕ) (q : Space × Space) : ℂ :=
  (iteratedDeriv j
    (fun t ↦ physicalLevelMetricComplement H g lo hi ((t, q.1), (H a)⁻¹ • q.2)) a : ℝ)

private theorem continuous_cutoff_quadratic {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ}
    (hH : Continuous H) (hg : ∀ i j, Continuous (g i j)) (x ξ : Space) :
    Continuous (fun t ↦ H t ^ 2 * ∑ i, ∑ j, g i j (t, x) * ξ i * ξ j) :=
  (hH.pow _).mul (continuous_finsetSum _ fun i _ ↦
    continuous_finsetSum _ fun j _ ↦
      (((hg i j).comp (continuous_id.prodMk continuous_const)).mul continuous_const).mul
        continuous_const)

private theorem scaled_cutoff_quadratic {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ}
    {a : ℝ} (hHa : 0 < H a) (x z : Space) :
    H a ^ 2 * (∑ i, ∑ j, g i j (a, x) * ((H a)⁻¹ • z) i * ((H a)⁻¹ • z) j) =
      levelMetricSq (levelScheduleMetric g a x) z := by
  simp only [levelScheduleMetric_sq, Finset.mul_sum, PiLp.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  calc
    _ = (H a * (H a)⁻¹) ^ 2 * (g i j (a, x) * z i * z j) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hHa.ne', one_pow, one_mul]

private theorem levelScaledTimeJet_eq_zero_of_lt
    {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {lo hi a : ℝ}
    (hH : Continuous H) (hg : ∀ i j, Continuous (g i j)) (hHa : 0 < H a)
    (hlo : 0 ≤ lo) (hhi : lo < hi) (j : ℕ) (x z : Space)
    (h : hi ^ 2 < levelMetricSq (levelScheduleMetric g a x) z) :
    levelScaledTimeJet H g lo hi a j (x, z) = 0 := by
  let ξ := (H a)⁻¹ • z
  have ha : hi ^ 2 < H a ^ 2 * ∑ i, ∑ k, g i k (a, x) * ξ i * ξ k :=
    (scaled_cutoff_quadratic (g := g) hHa x z).symm ▸ h
  have he : (fun t ↦ physicalLevelMetricComplement H g lo hi ((t, x), ξ)) =ᶠ[𝓝 a]
      (fun _ ↦ (0 : ℝ)) :=
    ((continuous_cutoff_quadratic hH hg x ξ).tendsto a).eventually
      (lt_mem_nhds ha) |>.mono fun t ht ↦
        physicalLevelMetricComplement_eq_zero (z := (t, x)) hlo hhi ht.le
  unfold levelScaledTimeJet
  rw [he.iteratedDeriv_eq j]
  cases j <;> simp

private theorem levelScaledTimeJet_eq_inner_of_lt
    {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {lo hi a : ℝ}
    (hH : Continuous H) (hg : ∀ i j, Continuous (g i j)) (hHa : 0 < H a)
    (hlo : 0 ≤ lo) (hhi : lo < hi) (j : ℕ) (x z : Space)
    (h : levelMetricSq (levelScheduleMetric g a x) z < lo ^ 2) :
    levelScaledTimeJet H g lo hi a j (x, z) = if j = 0 then 1 else 0 := by
  let ξ := (H a)⁻¹ • z
  have ha : H a ^ 2 * (∑ i, ∑ k, g i k (a, x) * ξ i * ξ k) < lo ^ 2 :=
    (scaled_cutoff_quadratic (g := g) hHa x z).symm ▸ h
  have he : (fun t ↦ physicalLevelMetricComplement H g lo hi ((t, x), ξ)) =ᶠ[𝓝 a]
      (fun _ ↦ (1 : ℝ)) :=
    ((continuous_cutoff_quadratic hH hg x ξ).tendsto a).eventually
      (gt_mem_nhds ha) |>.mono fun t ht ↦
        physicalLevelMetricComplement_eq_one (z := (t, x)) hlo hhi ht.le
  unfold levelScaledTimeJet
  rw [he.iteratedDeriv_eq j]
  cases j <;> simp [iteratedDeriv_const]

/-- The complement and every fixed-physical-covector time derivative have
joint support in the indicated scaled-frequency ball. -/
theorem tsupport_levelScaledTimeJet_subset
    {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {lo hi a c : ℝ}
    (hH : Continuous H) (hg : ∀ i j, Continuous (g i j)) (hHa : 0 < H a)
    (hlo : 0 ≤ lo) (hhi : lo < hi) (hc : 0 < c)
    (hell : ∀ x z, c * ‖z‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) z) (j : ℕ) :
    tsupport (levelScaledTimeJet H g lo hi a j) ⊆
      univ ×ˢ Metric.closedBall 0 (hi / Real.sqrt c) := by
  apply closure_minimal _ (isClosed_univ.prod Metric.isClosed_closedBall)
  intro q hq
  refine ⟨mem_univ _, ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! hz
  have hs := Real.sqrt_pos.mpr hc
  have hlt := (div_lt_iff₀ hs).mp hz
  have hsquare := pow_lt_pow_left₀ hlt (hlo.trans hhi.le) (by decide : (2 : ℕ) ≠ 0)
  rw [mul_pow, Real.sq_sqrt hc.le, mul_comm] at hsquare
  exact hq (levelScaledTimeJet_eq_zero_of_lt hH hg hHa hlo hhi j q.1 q.2
    (hsquare.trans_le (hell q.1 q.2)))

/-- At a scheduled level, all mixed spatial and scaled-frequency derivatives
of each time jet have the same scaled-frequency support bound. -/
theorem tsupport_iteratedFDeriv_levelScaledTimeJet_subset
    {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {K width : ℕ → ℝ} {i : ℕ} {a c : ℝ}
    (hH : Continuous H) (hg : ∀ i j, Continuous (g i j)) (hHa : 0 < H a)
    (hK : 0 < K i) (hw : 0 < width i) (hc : 0 < c)
    (hell : ∀ x z, c * ‖z‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) z)
    (j m : ℕ) :
    tsupport (iteratedFDeriv ℝ m
      (levelScaledTimeJet H g (levelTransitionLo K width i) (levelTransitionHi K width i) a j))
      ⊆ univ ×ˢ levelScaledFrequencySet K width c i := by
  obtain ⟨hlo, hmid, hhi, _⟩ := levelTransition_bounds hK hw
  exact (tsupport_iteratedFDeriv_subset m).trans
    (tsupport_levelScaledTimeJet_subset hH hg hHa ((half_pos hK).le.trans hlo.le)
      (hmid.trans hhi) hc hell j)


/-- At level `i`, the physical-covector support radius is the scaled
radius divided by the current scale. This also bounds the frequency support
of every covector derivative of each fixed-covector time jet. -/
theorem tsupport_iteratedFDeriv_physicalLevelMetricComplement_time_slice_subset
    {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {K width : ℕ → ℝ} {i : ℕ} {a c : ℝ}
    (hH : Continuous H) (hg : ∀ i j, Continuous (g i j)) (hHa : 0 < H a)
    (hK : 0 < K i) (hw : 0 < width i) (hc : 0 < c)
    (hell : ∀ x z, c * ‖z‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) z)
    (x : Space) (j m : ℕ) :
    tsupport (iteratedFDeriv ℝ m (fun ξ ↦ (iteratedDeriv j
      (fun t ↦ physicalLevelMetricComplement H g (levelTransitionLo K width i)
        (levelTransitionHi K width i) ((t, x), ξ)) a : ℝ))) ⊆
      Metric.closedBall 0 ((levelTransitionHi K width i / Real.sqrt c) / H a) := by
  apply (tsupport_iteratedFDeriv_subset m).trans
  apply closure_minimal _ Metric.isClosed_closedBall
  intro ξ hξ
  obtain ⟨hlo, hleft, hright, _⟩ := levelTransition_bounds hK hw
  have hs := tsupport_levelScaledTimeJet_subset hH hg hHa ((half_pos hK).le.trans hlo.le)
    (hleft.trans hright) hc hell j
  have hnz : (x, H a • ξ) ∈ Function.support
      (levelScaledTimeJet H g (levelTransitionLo K width i) (levelTransitionHi K width i) a j) := by
    intro hz
    apply hξ
    simpa only [levelScaledTimeJet, smul_smul, inv_mul_cancel₀ hHa.ne', one_smul,
      Complex.ofReal_re, Complex.zero_re] using congrArg Complex.re hz
  have hmem : H a • ξ ∈ levelScaledFrequencySet K width c i :=
    (hs (subset_tsupport _ hnz)).2
  simp only [levelScaledFrequencySet, Metric.mem_closedBall, dist_zero_right,
    norm_smul, Real.norm_of_nonneg hHa.le] at hmem ⊢
  exact (le_div_iff₀ hHa).mpr (by simpa only [mul_comm] using hmem)

/-- The exterior evaluated at a reference point agrees with the full time jet
where the metric coefficients agree with that reference for every time. -/
theorem levelScaledTimeJet_eq_exterior
    {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {lo hi a : ℝ} {x xExterior z : Space}
    (hext : ∀ t i k, g i k (t, x) = g i k (t, xExterior)) (j : ℕ) :
    levelScaledTimeJet H g lo hi a j (x, z) =
      levelScaledTimeJet H g lo hi a j (xExterior, z) := by
  have h : (fun t ↦ physicalLevelMetricComplement H g lo hi ((t, x), (H a)⁻¹ • z)) =
      fun t ↦ physicalLevelMetricComplement H g lo hi ((t, xExterior), (H a)⁻¹ • z) :=
    funext fun t ↦ by simp only [physicalLevelMetricComplement, hext t]
  unfold levelScaledTimeJet
  rw [h]

/-- The exterior slice has compact frequency support, including after any
number of scaled-frequency derivatives. Its Fourier action is a multiplier. -/
theorem tsupport_iteratedFDeriv_levelScaledTimeJet_exterior_subset
    {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {lo hi a c : ℝ}
    (hH : Continuous H) (hg : ∀ i j, Continuous (g i j)) (hHa : 0 < H a)
    (hlo : 0 ≤ lo) (hhi : lo < hi) (hc : 0 < c)
    (hell : ∀ x z, c * ‖z‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) z)
    (xExterior : Space) (j m : ℕ) :
    tsupport (iteratedFDeriv ℝ m (fun z ↦ levelScaledTimeJet H g lo hi a j (xExterior, z)))
      ⊆ Metric.closedBall 0 (hi / Real.sqrt c) := by
  apply (tsupport_iteratedFDeriv_subset m).trans
  apply closure_minimal _ Metric.isClosed_closedBall
  intro z hz
  exact (tsupport_levelScaledTimeJet_subset hH hg hHa hlo hhi hc hell j
    (subset_tsupport _ hz)).2

/-- The exterior-subtracted symbol and its mixed derivatives are supported
in the spatial extension set and in a closed frequency annulus. The inner
radius follows from the upper metric bound and cancellation of the plateau. -/
theorem tsupport_iteratedFDeriv_levelScaledTimeJet_sub_exterior_subset
    {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {lo hi a c M : ℝ}
    {S : Set Space} {xExterior : Space}
    (hH : Continuous H) (hg : ∀ i j, Continuous (g i j)) (hHa : 0 < H a)
    (hlo : 0 ≤ lo) (hhi : lo < hi) (hc : 0 < c) (hM : 0 < M)
    (hell : ∀ x z, c * ‖z‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) z)
    (hupp : ∀ x z, levelMetricSq (levelScheduleMetric g a x) z ≤ M ^ 2 * ‖z‖ ^ 2)
    (hS : IsClosed S)
    (hext : ∀ t x, x ∉ S → ∀ i k, g i k (t, x) = g i k (t, xExterior))
    (j m : ℕ) :
    tsupport (iteratedFDeriv ℝ m (fun q : Space × Space ↦
      levelScaledTimeJet H g lo hi a j q - levelScaledTimeJet H g lo hi a j (xExterior, q.2)))
      ⊆ S ×ˢ (Metric.closedBall 0 (hi / Real.sqrt c) \ Metric.ball 0 (lo / M)) := by
  apply (tsupport_iteratedFDeriv_subset m).trans
  apply closure_minimal _ (hS.prod (Metric.isClosed_closedBall.sdiff Metric.isOpen_ball))
  intro q hq
  have hS' : q.1 ∈ S := by
    by_contra hx
    exact hq (sub_eq_zero.mpr (levelScaledTimeJet_eq_exterior
      (fun t ↦ hext t q.1 hx) j))
  have hhigh (x : Space) (hz : q.2 ∉ Metric.closedBall 0 (hi / Real.sqrt c)) :
      levelScaledTimeJet H g lo hi a j (x, q.2) = 0 :=
    image_eq_zero_of_notMem_tsupport
      (fun h ↦ hz (tsupport_levelScaledTimeJet_subset hH hg hHa hlo hhi hc hell j h).2)
  refine ⟨hS', ?_, ?_⟩
  · by_contra hz
    exact hq (sub_eq_zero.mpr ((hhigh q.1 hz).trans (hhigh xExterior hz).symm))
  · intro hz
    have hn : ‖q.2‖ < lo / M := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    have hn' := pow_lt_pow_left₀ ((lt_div_iff₀ hM).mp hn) (mul_nonneg (norm_nonneg _) hM.le)
      (by decide : (2 : ℕ) ≠ 0)
    rw [mul_pow, mul_comm] at hn'
    have hlow (x : Space) :
        levelScaledTimeJet H g lo hi a j (x, q.2) = if j = 0 then 1 else 0 :=
      levelScaledTimeJet_eq_inner_of_lt hH hg hHa hlo hhi j x q.2 ((hupp x q.2).trans_lt hn')
    exact hq (sub_eq_zero.mpr ((hlow q.1).trans (hlow xExterior).symm))

/-- Raw symbol seminorms of the first `n` cutoffs with one stage constant.
The derivative order is the order required by the integrated low-output
estimate, and the support set remains specific to each cutoff. -/
theorem exists_stage_levelScaledFrequencyBounds
    {K width D : ℕ → ℝ} {c : ℝ} (hc : 0 < c) (hK : ∀ i, 0 < K i)
    (hw : ∀ i, 0 < width i) (hD : ∀ n, 1 ≤ D n) (δ : ℝ) :
    ∃ E : ℕ → ℝ, (∀ n, 0 ≤ E n) ∧
      ∀ (n : ℕ) (g : Fin 3 → Fin 3 → ST → ℝ) (_hg : ∀ i j, ContDiff ℝ ∞ (g i j))
        (h a : ℝ) (_hh : 0 < h) (_hsmall : sourceScheduleScale h δ a ≤ 1),
      let H := sourceScheduleScale h δ
      let B := levelScheduleMetric g
      let b := fun x (j : Fin 3) ↦ iteratedDeriv (j : ℕ) (fun t ↦ B t x) a
      (∀ x, ContDiff ℝ 2 (fun t ↦ B t x)) →
      (∀ x z, c * ‖z‖ ^ 2 ≤ levelMetricSq (B a x) z) →
      ContDiff ℝ ∞ b →
      (∀ k ≤ 2 * (n + 11), ∀ x,
        ‖iteratedFDeriv ℝ k b x‖ ≤ D n ^ k * D n / Real.sqrt (H a) ^ k) →
      ∀ i < n, ∀ v : Bool,
        let p := scheduleSymbolJet (physicalLevelMetricComplement H g
          (levelTransitionLo K width i) (levelTransitionHi K width i)) v
        LevelScaledFrequencyBounds (levelScaledFrequencySet K width c i) (H a) (E n) a (n + 11) p ∧
          ∀ k ≤ 2 * (n + 11), ∀ x ξ,
            ‖iteratedFDeriv ℝ k (fun y ↦ (p ((a, y), ξ) : ℂ)) x‖ ≤
              E n * H a ^ (-(↑(n + 11) : ℤ)) := by
  let lo := levelTransitionLo K width
  let hi := levelTransitionHi K width
  have hlo (i : ℕ) : 0 ≤ lo i :=
    (half_pos (hK i)).le.trans (levelTransition_bounds (hK i) (hw i)).1.le
  have hhi (i : ℕ) : lo i < hi i :=
    let b := levelTransition_bounds (hK i) (hw i)
    b.2.1.trans b.2.2.1
  let R := fun i ↦ hi i / Real.sqrt c
  have hR (i : ℕ) : 0 ≤ R i := div_nonneg ((hlo i).trans (hhi i).le) (Real.sqrt_nonneg _)
  have hRad (i : ℕ) : hi i ^ 2 ≤ c * R i ^ 2 := by
    dsimp only [R]
    rw [div_pow, Real.sq_sqrt hc.le, mul_div_cancel₀ _ hc.ne']
  choose J hJ hjet using fun (n i : ℕ) ↦ exists_physical_level_schedule_jet_bounds
    (hlo i) (hhi i) hc (hR i) (hRad i) (hD n) δ (n + 11)
  let E := fun n ↦ ∑ i ∈ Finset.range n, J n i
  refine ⟨E, fun n ↦ Finset.sum_nonneg fun i _ ↦ hJ n i, ?_⟩
  intro n g hg h a hh hsmall H B b htime hell hb hmetric i hi' v p
  obtain ⟨hs, hx⟩ := hjet n i g hg h a hh hsmall htime hell hb hmetric v
  have hJE : J n i ≤ E n :=
    Finset.single_le_sum (fun k _ ↦ hJ n k) (Finset.mem_range.mpr hi')
  exact ⟨⟨hs.support, fun k hk x z ↦ (hs.jet k hk x z).trans hJE⟩,
    fun k hk x z ↦ (hx k hk x z).trans (mul_le_mul_of_nonneg_right hJE
      (zpow_nonneg (mul_pos hh (Real.exp_pos _)).le _))⟩


/-- Rescale a frequency-support bound from the covector `H • ξ` to the
physical covector `ξ`. -/
theorem tsupport_physical_level_slice_subset
    {p : KS → ℝ} {H R B a : ℝ} {d : ℕ} (hH : 0 < H)
    (hp : LevelScaledFrequencyBounds (Metric.closedBall 0 R) H B a d p) (x : Space) :
    tsupport (fun ξ ↦ (p ((a, x), ξ) : ℂ)) ⊆ Metric.closedBall 0 (R / H) := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro ξ hξ
  have hmem : H • ξ ∈ Metric.closedBall (0 : Space) R := by
    apply hp.support x
    apply subset_tsupport
    simpa only [Function.mem_support, smul_smul, inv_mul_cancel₀ hH.ne', one_smul] using hξ
  simp only [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hH.le] at hmem ⊢
  exact (le_div_iff₀ hH).mpr (by simpa only [mul_comm] using hmem)

/-- Compact frequency support, frequency seminorms and spatial localization give Fourier data
for the zero-shift exterior and the spatially varying remainder. The latter
has physical-frequency derivative bound `2 * B * H ^ k` at order `k`. -/
theorem levelMidpointFourierData_of_levelScaledFrequencyBounds
    {S : Set Space} (hS : IsCompact S) {H R B a : ℝ} {d : ℕ} (hd : 4 ≤ 2 * d)
    (hH : 0 < H) (hH₁ : H ≤ 1) (hB : 0 ≤ B) {p : KS → ℝ} (hp : ContDiff ℝ ∞ p)
    (hjet : LevelScaledFrequencyBounds (Metric.closedBall 0 R) H B a d p)
    (xExterior : Space) (hext : ∀ x ∉ S, ∀ ξ, p ((a, x), ξ) = p ((a, xExterior), ξ)) :
    let ext := fun ξ ↦ (p ((a, xExterior), ξ) : ℂ)
    let rem := fun x ξ ↦ (p ((a, x), ξ) : ℂ) - ext ξ
    LevelMidpointFourierData ext rem ∧
      (∀ k ≤ 2 * d, ∀ x ξ, ‖iteratedFDeriv ℝ k (rem x) ξ‖ ≤ 2 * B * H ^ k) := by
  intro ext rem
  let F := Metric.closedBall (0 : Space) (R / H)
  let P := fun x ξ ↦ (p ((a, x), ξ) : ℂ)
  have hP : ContDiff ℝ ∞ (Function.uncurry P) :=
    Complex.ofRealCLM.contDiff.comp
      (hp.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd))
  have hPx (x : Space) : ContDiff ℝ ∞ (P x) :=
    hP.comp (contDiff_const.prodMk contDiff_id)
  have hrem : ContDiff ℝ ∞ (Function.uncurry rem) :=
    hP.sub ((hPx xExterior).comp contDiff_snd)
  have hs (x : Space) : tsupport (P x) ⊆ F :=
    tsupport_physical_level_slice_subset hH hjet x
  have hrs (x : Space) : tsupport (rem x) ⊆ F := by
    apply closure_minimal _ Metric.isClosed_closedBall
    intro ξ hξ
    by_contra hn
    have hz (y : Space) : P y ξ = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hm ↦ hn (hs y hm))
    exact hξ (sub_eq_zero.mpr ((hz x).trans (hz xExterior).symm))
  have hbound (k : ℕ) (hk : k ≤ 2 * d) (x ξ : Space) :
      ‖iteratedFDeriv ℝ k (P x) ξ‖ ≤ B * H ^ k := by
    let f := fun η ↦ P x (H⁻¹ • η)
    have hf : ContDiff ℝ ∞ f := (hPx x).comp (contDiff_id.const_smul _)
    have he : P x = fun η ↦ f (H • η) := by
      funext η
      simp only [f, smul_smul, inv_mul_cancel₀ hH.ne', one_smul]
    rw [he, iteratedFDeriv_comp_const_smul H (hf.of_le (by simp)), norm_smul,
      Real.norm_of_nonneg (pow_nonneg hH.le _), mul_comm B]
    exact mul_le_mul_of_nonneg_left (hjet.jet k hk x (H • ξ)) (pow_nonneg hH.le _)
  have hj (k : ℕ) (hk : k ≤ 2 * d) (x ξ : Space) :
      ‖iteratedFDeriv ℝ k (rem x) ξ‖ ≤ 2 * B * H ^ k := by
    change ‖iteratedFDeriv ℝ k (P x - P xExterior) ξ‖ ≤ _
    rw [iteratedFDeriv_sub ((hPx x).of_le (by simp)) ((hPx xExterior).of_le (by simp))]
    exact (norm_sub_le _ _).trans ((add_le_add (hbound k hk x ξ)
      (hbound k hk xExterior ξ)).trans_eq (by ring))
  refine ⟨levelMidpointFourierData_of_compact_symbols hS (isCompact_closedBall _ _)
    (hPx xExterior) (hs xExterior) hrem hrs ?_ (mul_nonneg zero_le_two hB) ?_, hj⟩
  · intro x hx ξ
    exact sub_eq_zero.mpr (congrArg Complex.ofReal (hext x hx ξ))
  · intro k hk x ξ
    exact (hj k (hk.trans hd) x ξ).trans (mul_le_of_le_one_right
      (mul_nonneg zero_le_two hB) (pow_le_one₀ hH.le hH₁))

/-- Ellipticity and the upper metric bound place the plateaus on the two
sides of the ordinary Fourier annulus for each scheduled cutoff. -/
theorem physicalLevelMetricComplement_level_plateaus
    {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {K width : ℕ → ℝ} {i : ℕ}
    {a c M C : ℝ}
    (hHa : 0 < H a) (hH₁ : H a ≤ 1) (hc : 0 < c) (hM : 1 ≤ M)
    (hcM : 1 ≤ M * Real.sqrt c) (hC : 100 * M ≤ C) (hK : 1 ≤ K i) (hw : 0 < width i)
    (hell : ∀ x z, c * ‖z‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) z)
    (hupp : ∀ x z, levelMetricSq (levelScheduleMetric g a x) z ≤ M ^ 2 * ‖z‖ ^ 2) :
    let p := physicalLevelMetricComplement H g (levelTransitionLo K width i)
      (levelTransitionHi K width i)
    (∀ x ξ, H a * japaneseBracket ξ < K i / (C / 2) → p ((a, x), ξ) = 1) ∧
      (∀ x ξ, (C / 2) * K i < H a * japaneseBracket ξ → p ((a, x), ξ) = 0) := by
  intro p
  let lo := levelTransitionLo K width i
  let hi := levelTransitionHi K width i
  have hK₀ := zero_lt_one.trans_le hK
  obtain ⟨hloK, hKmid, hmidhi, hhiK, _⟩ := levelTransition_bounds hK₀ hw
  have hlo : 0 ≤ lo := (half_pos hK₀).le.trans hloK.le
  have hhi : lo < hi := hKmid.trans hmidhi
  have hM₀ := zero_lt_one.trans_le hM
  have hC₀ : 0 < C := by linarith only [hC, hM]
  have hMlo : M * (K i / (C / 2)) ≤ lo := by
    apply (le_trans _ hloK.le)
    rw [← mul_div_assoc, div_le_iff₀ (half_pos hC₀)]
    nlinarith only [mul_nonneg (show 0 ≤ C - 4 * M by linarith only [hC, hM]) hK₀.le]
  have hChi : 1 + hi / Real.sqrt c ≤ (C / 2) * K i := by
    have hhi₀ := hlo.trans hhi.le
    have hrad : hi / Real.sqrt c ≤ M * hi := by
      apply (div_le_iff₀ (Real.sqrt_pos.mpr hc)).mpr
      rw [mul_right_comm]
      exact le_mul_of_one_le_left hhi₀ hcM
    have hMK := one_le_mul_of_one_le_of_one_le hM hK
    have hMC := mul_nonneg (show 0 ≤ C - 6 * M by linarith only [hC, hM]) hK₀.le
    nlinarith only [hrad, hMK, hMC, mul_le_mul_of_nonneg_left hhiK.le hM₀.le]
  constructor
  · intro x ξ hξ
    have hn : ‖H a • ξ‖ ≤ H a * japaneseBracket ξ := by
      rw [norm_smul, Real.norm_of_nonneg hHa.le]
      exact mul_le_mul_of_nonneg_left (norm_le_japaneseBracket ξ) hHa.le
    have hn' := (mul_le_mul_of_nonneg_left (hn.trans hξ.le) hM₀.le).trans hMlo
    have hq : levelMetricSq (levelScheduleMetric g a x) (H a • ξ) ≤ lo ^ 2 :=
      (hupp x (H a • ξ)).trans (by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (mul_nonneg hM₀.le (norm_nonneg _)) hn' _)
    have hz := scaled_cutoff_quadratic (g := g) hHa x (H a • ξ)
    rw [smul_smul, inv_mul_cancel₀ hHa.ne', one_smul] at hz
    exact physicalLevelMetricComplement_eq_one (H := H) (g := g)
      (z := (a, x)) (ξ := ξ) hlo hhi (hz ▸ hq)
  · intro x ξ hξ
    have hn : H a * japaneseBracket ξ ≤ 1 + ‖H a • ξ‖ := by
      rw [norm_smul, Real.norm_of_nonneg hHa.le]
      exact (mul_le_mul_of_nonneg_left (sqrt_one_add_norm_sq_le ξ) hHa.le).trans
        (by rw [mul_add, mul_one]; exact add_le_add_left hH₁ _)
    have hn' : hi / Real.sqrt c < ‖H a • ξ‖ :=
      lt_of_not_ge fun h ↦ (not_lt_of_ge ((hn.trans (add_le_add_right h 1)).trans hChi)) hξ
    have hh := pow_lt_pow_left₀ ((div_lt_iff₀ (Real.sqrt_pos.mpr hc)).mp hn')
      (hlo.trans hhi.le) (by decide : (2 : ℕ) ≠ 0)
    rw [mul_pow, Real.sq_sqrt hc.le, mul_comm] at hh
    have hz := scaled_cutoff_quadratic (g := g) hHa x (H a • ξ)
    rw [smul_smul, inv_mul_cancel₀ hHa.ne', one_smul] at hz
    exact physicalLevelMetricComplement_eq_zero (H := H) (g := g)
      (z := (a, x)) (ξ := ξ) hlo hhi (hz ▸ hh.le.trans (hell x (H a • ξ)))

private theorem levelWeylSymbolBounds_of_slice_plateaus
    {S : Set Space} (hS : IsClosed S) {H K C B a : ℝ} {d : ℕ}
    (hH : 0 < H) (hK : 0 ≤ K) (hC : 0 < C) (hB : 0 ≤ B)
    {p : KS → ℝ} (hp : ContDiff ℝ ∞ p) (xExterior : Space)
    (hext : ∀ x ∉ S, ∀ ξ, p ((a, x), ξ) = p ((a, xExterior), ξ))
    (hlo : ∀ x ξ, H * japaneseBracket ξ < K / (C / 2) → p ((a, x), ξ) = 1)
    (hhi : ∀ x ξ, (C / 2) * K < H * japaneseBracket ξ → p ((a, x), ξ) = 0)
    (hjet : ∀ k ≤ 2 * d, ∀ x ξ, ‖iteratedFDeriv ℝ k (fun y ↦ (p ((a, y), ξ) : ℂ)) x‖ ≤
      B * H ^ (-(d : ℤ))) :
    let ext := fun ξ ↦ (p ((a, xExterior), ξ) : ℂ)
    LevelWeylSymbolBounds S H K C (2 * B) d
      (fun ξ ↦ 1 - ext ξ) (fun x ξ ↦ -((p ((a, x), ξ) : ℂ) - ext ξ)) := by
  intro ext
  let P := fun x ξ ↦ (p ((a, x), ξ) : ℂ)
  have hP : ContDiff ℝ ∞ (Function.uncurry P) :=
    Complex.ofRealCLM.contDiff.comp (hp.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd))
  have he : ContDiff ℝ ∞ ext := hP.comp (contDiff_const.prodMk contDiff_id)
  have hout (x : Space) (hx : x ∉ S) (ξ : Space) : P x ξ = ext ξ := by
    exact congrArg Complex.ofReal (hext x hx ξ)
  have hlow (x ξ : Space) (hξ : H * japaneseBracket ξ < K / (C / 2)) : P x ξ = 1 := by
    simpa only [Complex.ofReal_one] using congrArg Complex.ofReal (hlo x ξ hξ)
  have hhigh (x ξ : Space) (hξ : (C / 2) * K < H * japaneseBracket ξ) : P x ξ = 0 := by
    simpa only [Complex.ofReal_zero] using congrArg Complex.ofReal (hhi x ξ hξ)
  have hrem : ContDiff ℝ ∞ (fun q : Space × Space ↦ -(P q.1 q.2 - ext q.2)) :=
    (hP.sub (he.comp contDiff_snd)).neg
  refine ⟨?_, hrem.continuous.measurable, ?_, ?_, ?_, ?_⟩
  · intro ξ hξ
    have hratio : K / C ≤ K / (C / 2) :=
      div_le_div_of_nonneg_left hK (half_pos hC) (half_le_self hC.le)
    exact sub_eq_zero.mpr (hlow xExterior ξ (hξ.trans_le hratio)).symm
  · intro ξ
    have horder (k : ℕ) : (k : ℕ∞ω) ≤ ∞ := by simp
    exact (hrem.comp (contDiff_id.prodMk contDiff_const)).of_le (horder (2 * d))
  · intro ξ
    apply closure_minimal _ hS
    intro x hx
    by_contra hn
    exact hx (by change -(P x ξ - ext ξ) = 0; rw [hout x hn ξ, sub_self, neg_zero])
  · intro x ξ hξ
    change ¬ (K / (C / 2) ≤ H * japaneseBracket ξ ∧
      H * japaneseBracket ξ ≤ (C / 2) * K) at hξ
    change -(P x ξ - ext ξ) = 0
    rcases not_and_or.mp hξ with hl | hu
    · rw [hlow x ξ (lt_of_not_ge hl), show ext ξ = 1 from hlow xExterior ξ (lt_of_not_ge hl),
        sub_self, neg_zero]
    · rw [hhigh x ξ (lt_of_not_ge hu), show ext ξ = 0 from hhigh xExterior ξ (lt_of_not_ge hu),
        sub_self, neg_zero]
  · intro k hk x ξ
    have hPc : ContDiff ℝ ∞ (fun y ↦ P y ξ) := hP.comp (contDiff_id.prodMk contDiff_const)
    have hbound : 0 ≤ B * H ^ (-(d : ℤ)) :=
      mul_nonneg hB (zpow_nonneg hH.le _)
    have hextjet : ‖iteratedFDeriv ℝ k (fun _ : Space ↦ ext ξ) x‖ ≤ B * H ^ (-(d : ℤ)) := by
      by_cases hk₀ : k = 0
      · subst k
        simpa only [norm_iteratedFDeriv_zero] using hjet 0 (Nat.zero_le _) xExterior ξ
      · rw [iteratedFDeriv_const_of_ne hk₀ (ext ξ), Pi.zero_apply, norm_zero]
        exact hbound
    change ‖iteratedFDeriv ℝ k (-((fun y ↦ P y ξ) - fun _ : Space ↦ ext ξ)) x‖ ≤ _
    have hEc : ContDiff ℝ ∞ (fun _ : Space ↦ ext ξ) := contDiff_const
    have horder : (k : ℕ∞ω) ≤ ∞ := by simp
    rw [iteratedFDeriv_neg_apply, norm_neg, iteratedFDeriv_sub (hPc.of_le horder) (hEc.of_le horder)]
    exact (norm_sub_le _ _).trans
      ((add_le_add (hjet k hk x ξ) hextjet).trans_eq (by ring))

/-- The high cutoff's exterior multiplier vanishes on the low side, and its
spatial remainder satisfies the Weyl bounds used by the low-output estimate.
The spatial seminorm input is supplied by the stage jet theorem. -/
theorem levelWeylSymbolBounds_physicalLevelMetricComplement
    {S : Set Space} {xExterior : Space} (hS : IsClosed S)
    {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {K width : ℕ → ℝ} {i d : ℕ}
    {a c M C B : ℝ}
    (hH : ContDiff ℝ ∞ H) (hg : ∀ i j, ContDiff ℝ ∞ (g i j))
    (hHa : 0 < H a) (hH₁ : H a ≤ 1) (hc : 0 < c) (hM : 1 ≤ M)
    (hcM : 1 ≤ M * Real.sqrt c) (hC : 100 * M ≤ C) (hK : 1 ≤ K i)
    (hw : 0 < width i) (hB : 0 ≤ B)
    (hell : ∀ x z, c * ‖z‖ ^ 2 ≤ levelMetricSq (levelScheduleMetric g a x) z)
    (hupp : ∀ x z, levelMetricSq (levelScheduleMetric g a x) z ≤ M ^ 2 * ‖z‖ ^ 2)
    (hext : ∀ x, x ∉ S → ∀ j k, g j k (a, x) = g j k (a, xExterior)) :
    let p := physicalLevelMetricComplement H g (levelTransitionLo K width i)
      (levelTransitionHi K width i)
    let ext := fun ξ ↦ (p ((a, xExterior), ξ) : ℂ)
    (∀ k ≤ 2 * d, ∀ x ξ, ‖iteratedFDeriv ℝ k (fun y ↦ (p ((a, y), ξ) : ℂ)) x‖ ≤
      B * H a ^ (-(d : ℤ))) →
    LevelWeylSymbolBounds S (H a) (K i) C (2 * B) d
      (fun ξ ↦ 1 - ext ξ) (fun x ξ ↦ -((p ((a, x), ξ) : ℂ) - ext ξ)) := by
  intro p ext hjet
  have hp : ContDiff ℝ ∞ p := contDiff_physicalLevelMetricComplement hH hg _ _
  have hK₀ := zero_lt_one.trans_le hK
  have hC₀ : 0 < C := by linarith only [hC, hM]
  obtain ⟨hlo, hhi⟩ := physicalLevelMetricComplement_level_plateaus
    hHa hH₁ hc hM hcM hC hK hw hell hupp
  exact levelWeylSymbolBounds_of_slice_plateaus hS hHa hK₀.le hC₀ hB hp xExterior
    (fun x hx ξ ↦ by simp only [p, physicalLevelMetricComplement, hext x hx]) hlo hhi hjet

end NLW
