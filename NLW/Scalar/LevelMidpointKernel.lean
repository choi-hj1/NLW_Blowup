module

public import NLW.Scalar.LevelPhysicalTests

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Properly supported midpoint cutoffs for the level schedule -/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "K" => ST × Space

/-- A smooth even diagonal factor, equal to one on the ball of radius (r/2)
and supported in the closed ball of radius (r) when (r>0). -/
@[expose] def levelMidpointDiagonal (r : ℝ) (d : Space) : ℝ :=
  1 - Real.smoothTransition ((‖d‖ ^ 2 - (r / 2) ^ 2) / (r ^ 2 - (r / 2) ^ 2))

/-- The diagonal factor is smooth, including at the origin. -/
theorem contDiff_levelMidpointDiagonal (r : ℝ) :
    ContDiff ℝ ∞ (levelMidpointDiagonal r) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _))

/-- The diagonal factor is even. -/
theorem levelMidpointDiagonal_even (r : ℝ) : Function.Even (levelMidpointDiagonal r) := by
  intro d
  rw [levelMidpointDiagonal, levelMidpointDiagonal, norm_neg]

private theorem levelMidpointDiagonal_den_pos {r : ℝ} (hr : 0 < r) :
    0 < r ^ 2 - (r / 2) ^ 2 := by
  nlinarith only [sq_pos_of_pos hr]

/-- The diagonal factor is identically one in the inner ball. -/
theorem levelMidpointDiagonal_eq_one {r : ℝ} (hr : 0 < r) {d : Space}
    (hd : ‖d‖ ≤ r / 2) : levelMidpointDiagonal r d = 1 := by
  rw [levelMidpointDiagonal, Real.smoothTransition.zero_of_nonpos, sub_zero]
  exact div_nonpos_of_nonpos_of_nonneg
    (sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) hd 2))
    (levelMidpointDiagonal_den_pos hr).le

/-- The diagonal factor vanishes at and beyond the prescribed radius. -/
theorem levelMidpointDiagonal_eq_zero {r : ℝ} (hr : 0 < r) {d : Space}
    (hd : r ≤ ‖d‖) : levelMidpointDiagonal r d = 0 := by
  rw [levelMidpointDiagonal, Real.smoothTransition.one_of_one_le, sub_self]
  rw [le_div_iff₀ (levelMidpointDiagonal_den_pos hr), one_mul]
  exact sub_le_sub_right (pow_le_pow_left₀ hr.le hd 2) _

/-- The closed ball controls the topological support of the diagonal factor. -/
theorem tsupport_levelMidpointDiagonal_subset {r : ℝ} (hr : 0 < r) :
    tsupport (levelMidpointDiagonal r) ⊆ Metric.closedBall 0 r := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro d hd
  by_contra hn
  exact hd (levelMidpointDiagonal_eq_zero hr
    (le_of_not_ge fun h ↦ hn (Metric.mem_closedBall.mpr (by rwa [dist_zero_right]))))

/-- The physical kernel for the compact low part of the level cutoff. -/
@[expose] def levelMidpointLowKernel (r : ℝ) (H : ℝ → ℝ)
    (g : Fin 3 → Fin 3 → ST → ℝ) (lo hi : ℝ) : K → ℝ :=
  physicalLevelWeylKernel (levelMidpointDiagonal r) (physicalLevelMetricComplement H g lo hi)

/-- The level cutoff acts by the identity minus the real low kernel at each time. -/
@[expose] def levelMidpointHighCutoff (r : ℝ) (H : ℝ → ℝ)
    (g : Fin 3 → Fin 3 → ST → ℝ) (lo hi : ℝ) (w : ST → ℝ) (z : ST) : ℝ :=
  w z - physicalLevelKernelTest (levelMidpointLowKernel r H g lo hi) w z

/-- The unactivated level family takes the identity at zero and uses the
metric transitions at successor levels. -/
@[expose] def levelMidpointCutoffs (r : ℝ) (H : ℝ → ℝ)
    (g : Fin 3 → Fin 3 → ST → ℝ) (lo hi : ℕ → ℝ) (w : ST → ℝ) : ℕ → ST → ℝ
  | 0 => w
  | i + 1 => levelMidpointHighCutoff r H g (lo i) (hi i) w

/-- The cutoff fixes the input minus the integral of the real cosine kernel
of the compact complement against the test at that time. -/
theorem levelMidpointHighCutoff_apply (r : ℝ) (H : ℝ → ℝ)
    (g : Fin 3 → Fin 3 → ST → ℝ) (lo hi : ℝ) (w : ST → ℝ) (a : ℝ) (x : Space) :
    levelMidpointHighCutoff r H g lo hi w (a, x) = w (a, x) -
      ∫ y, (levelMidpointDiagonal r (x - y) * ∫ ξ,
        Real.cos (2 * Real.pi * inner ℝ (x - y) ξ) *
          physicalLevelMetricComplement H g lo hi ((a, (1 / 2 : ℝ) • (x + y)), ξ)) * w (a, y) := by
  simp only [levelMidpointHighCutoff, levelMidpointLowKernel, physicalLevelKernelTest,
    physicalLevelWeylKernel, physicalLevelMidpointKernel, setIntegral_univ]

/-- At fixed time the real low kernel is symmetric in the two positions. -/
theorem levelMidpointLowKernel_swap (r : ℝ) (H : ℝ → ℝ)
    (g : Fin 3 → Fin 3 → ST → ℝ) (lo hi a : ℝ) (x y : Space) :
    levelMidpointLowKernel r H g lo hi ((a, y), x) =
      levelMidpointLowKernel r H g lo hi ((a, x), y) := by
  simp only [levelMidpointLowKernel, physicalLevelWeylKernel, physicalLevelMidpointKernel]
  rw [show y - x = -(x - y) from (neg_sub x y).symm, levelMidpointDiagonal_even]
  simp only [inner_neg_left, mul_neg, Real.cos_neg, add_comm y x]

/-- The low kernel is the inverse Fourier transform in frequency at the
spatial midpoint, with the diagonal cutoff in physical space. -/
theorem levelMidpointLowKernel_eq_inverse_fourier {r : ℝ} {H : ℝ → ℝ}
    {g : Fin 3 → Fin 3 → ST → ℝ} {lo hi c : ℝ} (hH : ContDiff ℝ ∞ H)
    (hHp : ∀ a, 0 < H a) (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hc : 0 < c)
    (hEll : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j)
    (hlo : 0 ≤ lo) (hhi : lo < hi) (a : ℝ) (x y : Space) :
    (levelMidpointLowKernel r H g lo hi ((a, x), y) : ℂ) =
      (levelMidpointDiagonal r (x - y) : ℂ) *
        𝓕⁻ (fun ξ ↦ (physicalLevelMetricComplement H g lo hi
          ((a, (1 / 2 : ℝ) • (x + y)), ξ) : ℂ)) (x - y) :=
  physicalLevelMetricWeylKernel_eq_inverse_fourier hH hHp hg hc hEll hlo hhi _

/-- The compact frequency complement gives a jointly smooth low kernel. -/
theorem contDiff_levelMidpointLowKernel {r : ℝ} {H : ℝ → ℝ}
    {g : Fin 3 → Fin 3 → ST → ℝ} {lo hi c : ℝ} (hH : ContDiff ℝ ∞ H)
    (hHp : ∀ a, 0 < H a) (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hc : 0 < c)
    (hEll : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j)
    (hlo : 0 ≤ lo) (hhi : lo < hi) :
    ContDiff ℝ ∞ (levelMidpointLowKernel r H g lo hi) :=
  contDiff_physicalLevelMetricWeylKernel
    (contDiff_levelMidpointDiagonal r) hH hHp hg hc hEll hlo hhi

/-- The low kernel vanishes outside the spatial distance (r) from the diagonal. -/
theorem levelMidpointLowKernel_eq_zero_of_lt_dist {r : ℝ} (hr : 0 < r)
    (H : ℝ → ℝ) (g : Fin 3 → Fin 3 → ST → ℝ) (lo hi : ℝ)
    (z : ST) (y : Space) (hy : r < dist z.2 y) :
    levelMidpointLowKernel r H g lo hi (z, y) = 0 :=
  physicalLevelWeylKernel_eq_zero_of_lt_dist (tsupport_levelMidpointDiagonal_subset hr) z y hy

/-- The high cutoff preserves smoothness and time support, and enlarges the
spatial ball by at most the radius of the diagonal factor. -/
theorem levelMidpointHighCutoff_test {r R : ℝ} {x₀ : Space} {T : Set ℝ}
    {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {lo hi c : ℝ} {w : ST → ℝ}
    (hr : 0 < r) (hT : IsClosed T) (hH : ContDiff ℝ ∞ H) (hHp : ∀ a, 0 < H a)
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hc : 0 < c)
    (hEll : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j)
    (hlo : 0 ≤ lo) (hhi : lo < hi) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hws : tsupport w ⊆ T ×ˢ Metric.closedBall x₀ R) :
    ContDiff ℝ ∞ (levelMidpointHighCutoff r H g lo hi w) ∧
      tsupport (levelMidpointHighCutoff r H g lo hi w) ⊆ T ×ˢ Metric.closedBall x₀ (R + r) := by
  refine ⟨hw.sub (contDiff_physicalLevelKernelTest
    (contDiff_levelMidpointLowKernel hH hHp hg hc hEll hlo hhi) hw hwc), ?_⟩
  exact (tsupport_sub w _).trans (union_subset
    (hws.trans (prod_mono_right (Metric.closedBall_subset_closedBall (le_add_of_nonneg_right hr.le))))
    (tsupport_physicalLevelKernelTest_subset hT
      (levelMidpointLowKernel_eq_zero_of_lt_dist hr H g lo hi) hws))

/-- The high cutoff has compact support if the prescribed time window is compact. -/
theorem hasCompactSupport_levelMidpointHighCutoff {r R : ℝ} {x₀ : Space} {T : Set ℝ}
    {H : ℝ → ℝ} {g : Fin 3 → Fin 3 → ST → ℝ} {lo hi : ℝ} {w : ST → ℝ}
    (hr : 0 < r) (hT : IsCompact T) (hws : tsupport w ⊆ T ×ˢ Metric.closedBall x₀ R) :
    HasCompactSupport (levelMidpointHighCutoff r H g lo hi w) :=
  (hT.prod (isCompact_closedBall _ _)).of_isClosed_subset (isClosed_tsupport _)
    ((tsupport_sub w _).trans (union_subset
      (hws.trans (prod_mono_right
        (Metric.closedBall_subset_closedBall (le_add_of_nonneg_right hr.le))))
      (tsupport_physicalLevelKernelTest_subset hT.isClosed
        (levelMidpointLowKernel_eq_zero_of_lt_dist hr H g lo hi) hws)))

/-- Physical test encoding uses the same high cutoff with the schedule's
activation ramp in front. -/
theorem physicalLevelLocalizedTest_levelMidpointLowKernel (r : ℝ) (H : ℝ → ℝ)
    (g : Fin 3 → Fin 3 → ST → ℝ) (lo hi A : ℝ) (w : ST → ℝ) (z : ST) :
    physicalLevelLocalizedTest A (levelMidpointLowKernel r H g lo hi) w z =
      Real.smoothTransition ((z.1 - (A - Real.sqrt A)) / Real.sqrt A) *
        levelMidpointHighCutoff r H g lo hi w z := rfl

/-- Time differentiation at fixed spatial and frequency coordinates, or at
fixed output and input positions for a physical kernel. -/
@[expose] def levelMidpointTimeDerivative (p : K → ℝ) (q : K) : ℝ :=
  deriv (fun b ↦ p ((b, q.1.2), q.2)) q.1.1

private theorem hasDerivAt_physicalLevelTimeSlice {w : ST → ℝ}
    (hw : ContDiff ℝ ∞ w) (a : ℝ) (x : Space) :
    HasDerivAt (fun b ↦ w (b, x)) (physicalLevelTimeDerivative w (a, x)) a := by
  have he : HasDerivAt (fun b : ℝ ↦ (b, x)) ((1 : ℝ), (0 : Space)) a :=
    (hasDerivAt_id a).prodMk (hasDerivAt_const a x)
  exact (hw.differentiable (by simp) (a, x)).hasFDerivAt.comp_hasDerivAt a he

/-- The time derivative at fixed spatial coordinates is jointly smooth. -/
theorem contDiff_levelMidpointTimeDerivative {p : K → ℝ} (hp : ContDiff ℝ ∞ p) :
    ContDiff ℝ ∞ (levelMidpointTimeDerivative p) := by
  have he (q : K) :
      levelMidpointTimeDerivative p q = fderiv ℝ p q ((1, 0), 0) := by
    have h₁ : HasDerivAt (fun b : ℝ ↦ (b, q.1.2)) ((1 : ℝ), (0 : Space)) q.1.1 :=
      (hasDerivAt_id q.1.1).prodMk (hasDerivAt_const _ _)
    have he' : HasDerivAt (fun b : ℝ ↦ ((b, q.1.2), q.2))
        (((1 : ℝ), (0 : Space)), (0 : Space)) q.1.1 :=
      h₁.prodMk (hasDerivAt_const _ _)
    exact ((hp.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt q.1.1 he').deriv
  rw [funext he]
  exact (hp.fderiv_right (by simp)).clm_apply contDiff_const

/-- Time differentiation of the symbol preserves each common local frequency
support. This applies again to the differentiated symbol. -/
theorem levelMidpointTimeDerivative_local_support {p : K → ℝ} {a : ℝ} {F : Set Space}
    (hF : ∀ᶠ b in 𝓝 a, ∀ x ξ : Space, ξ ∉ F → p ((b, x), ξ) = 0) :
    ∀ᶠ b in 𝓝 a, ∀ x ξ : Space, ξ ∉ F → levelMidpointTimeDerivative p ((b, x), ξ) = 0 := by
  obtain ⟨U, hU, hUo, ha⟩ := mem_nhds_iff.mp hF
  filter_upwards [hUo.mem_nhds ha] with b hb
  intro x ξ hξ
  have hUb : ∀ᶠ t in 𝓝 b, t ∈ U := hUo.mem_nhds hb
  have he : (fun t ↦ p ((t, x), ξ)) =ᶠ[𝓝 b] fun _ ↦ 0 :=
    hUb.mono fun _ ht ↦ hU ht x ξ hξ
  exact he.deriv_eq.trans (deriv_const b 0)

private theorem hasDerivAt_integral_of_eventually_compact
    {f : ℝ → Space → ℝ} {f' : Space → ℝ} {a : ℝ} {S : Set Space}
    (hS : IsCompact S) (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (hs : ∀ᶠ b in 𝓝 a, ∀ y ∉ S, f b y = 0)
    (hd : ∀ y, HasDerivAt (fun b ↦ f b y) (f' y) a) :
    HasDerivAt (fun b ↦ ∫ y, f b y) (∫ y, f' y) a := by
  have hInt := (hasFDerivAt_integral_of_contDiffOn (μ := volume) (f := f) (x₀ := a)
    univ_mem hS hS.measure_ne_top Subset.rfl
    (hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn).hasDerivAt
  let j (y : Space) (b : ℝ) := f b y
  have hswap : ContDiff ℝ ∞ (Function.uncurry j) :=
    hf.comp (contDiff_snd.prodMk contDiff_fst)
  have hcont := hswap.fderiv (contDiff_const (c := a)) (by simp : (0 : ℕ∞ω) + 1 ≤ ∞)
  have hI : IntegrableOn (fun y ↦ fderiv ℝ (fun b ↦ f b y) a) S :=
    hcont.continuous.continuousOn.integrableOn_compact hS
  rw [ContinuousLinearMap.integral_apply hI] at hInt
  have hval (y : Space) : fderiv ℝ (fun b ↦ f b y) a 1 = f' y :=
    (fderiv_apply_one_eq_deriv).trans (hd y).deriv
  simp only [hval] at hInt
  have heq : (fun b ↦ ∫ y, f b y) =ᶠ[𝓝 a] fun b ↦ ∫ y in S, f b y :=
    hs.mono fun _ hb ↦ (setIntegral_eq_integral_of_forall_compl_eq_zero hb).symm
  have hz (y : Space) (hy : y ∉ S) : f' y = 0 := by
    have he : (fun b ↦ f b y) =ᶠ[𝓝 a] fun _ ↦ 0 := hs.mono fun _ hb ↦ hb y hy
    exact (hd y).deriv.symm.trans (he.deriv_eq.trans (deriv_const a 0))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  exact hInt.congr_of_eventuallyEq heq

/-- The midpoint and Fourier phase remain fixed during time differentiation.
The derivative of the physical kernel is the kernel of the time derivative
of its symbol. -/
theorem hasDerivAt_physicalLevelWeylKernel_time {χ : Space → ℝ} {p : K → ℝ} {a : ℝ}
    (hp : ContDiff ℝ ∞ p)
    (hs : ∃ F : Set Space, IsCompact F ∧
      ∀ᶠ b in 𝓝 a, ∀ x ξ : Space, ξ ∉ F → p ((b, x), ξ) = 0)
    (x y : Space) :
    HasDerivAt (fun b ↦ physicalLevelWeylKernel χ p ((b, x), y))
      (physicalLevelWeylKernel χ (levelMidpointTimeDerivative p) ((a, x), y)) a := by
  obtain ⟨F, hF, hs⟩ := hs
  let m : Space := (1 / 2 : ℝ) • (x + y)
  let c (ξ : Space) : ℝ := Real.cos (2 * Real.pi * inner ℝ (x - y) ξ)
  have hc : ContDiff ℝ ∞ c :=
    (contDiff_const.mul (contDiff_const.inner ℝ contDiff_id)).cos
  let f (b : ℝ) (ξ : Space) : ℝ := c ξ * p ((b, m), ξ)
  have hf : ContDiff ℝ ∞ (Function.uncurry f) :=
    (hc.comp contDiff_snd).mul
      (hp.comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd))
  have hd (ξ : Space) : HasDerivAt (fun b ↦ f b ξ)
      (c ξ * levelMidpointTimeDerivative p ((a, m), ξ)) a := by
    apply HasDerivAt.const_mul
    exact ((hp.comp ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const)).differentiable
      (by simp) a).hasDerivAt
  have hI := hasDerivAt_integral_of_eventually_compact hF hf
    (hs.mono fun _ hb ξ hξ ↦ mul_eq_zero_of_right _ (hb m ξ hξ)) hd
  simpa only [physicalLevelWeylKernel, physicalLevelMidpointKernel, setIntegral_univ, f, m, c]
    using hI.const_mul (χ (x - y))

/-- The twice differentiated kernel is obtained by inserting the second
time derivative of the symbol in the same midpoint integral. -/
theorem hasDerivAt_deriv_physicalLevelWeylKernel_time {χ : Space → ℝ} {p : K → ℝ}
    (hp : ContDiff ℝ ∞ p)
    (hs : ∀ a : ℝ, ∃ F : Set Space, IsCompact F ∧
      ∀ᶠ b in 𝓝 a, ∀ x ξ : Space, ξ ∉ F → p ((b, x), ξ) = 0)
    (a : ℝ) (x y : Space) :
    HasDerivAt (fun b ↦ deriv (fun t ↦ physicalLevelWeylKernel χ p ((t, x), y)) b)
      (physicalLevelWeylKernel χ
        (levelMidpointTimeDerivative (levelMidpointTimeDerivative p)) ((a, x), y)) a := by
  have hd : ∀ b, deriv (fun t ↦ physicalLevelWeylKernel χ p ((t, x), y)) b =
      physicalLevelWeylKernel χ (levelMidpointTimeDerivative p) ((b, x), y) :=
    fun b ↦ (hasDerivAt_physicalLevelWeylKernel_time hp (hs b) x y).deriv
  obtain ⟨F, hF, hFa⟩ := hs a
  rw [funext hd]
  exact hasDerivAt_physicalLevelWeylKernel_time (contDiff_levelMidpointTimeDerivative hp)
    ⟨F, hF, levelMidpointTimeDerivative_local_support hFa⟩ x y

/-- The time derivative of the real metric low kernel is computed at fixed
frequency. Its symbol is the derivative of the original metric complement. -/
theorem levelMidpointTimeDerivative_levelMidpointLowKernel {r : ℝ} {H : ℝ → ℝ}
    {g : Fin 3 → Fin 3 → ST → ℝ} {lo hi c : ℝ} (hH : ContDiff ℝ ∞ H)
    (hHp : ∀ a, 0 < H a) (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hc : 0 < c)
    (hEll : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j)
    (hlo : 0 ≤ lo) (hhi : lo < hi) :
    levelMidpointTimeDerivative (levelMidpointLowKernel r H g lo hi) =
      physicalLevelWeylKernel (levelMidpointDiagonal r)
        (levelMidpointTimeDerivative (physicalLevelMetricComplement H g lo hi)) := by
  funext q
  rcases q with ⟨⟨a, x⟩, y⟩
  exact (hasDerivAt_physicalLevelWeylKernel_time
    (contDiff_physicalLevelMetricComplement hH hg lo hi)
    (physicalLevelMetricComplement_local_support hH.continuous hHp hc hEll hlo hhi a) x y).deriv

private theorem integrable_physicalLevelKernelTest_integrand {k : K → ℝ} {w : ST → ℝ}
    (hk : Continuous k) (hw : Continuous w) (hwc : HasCompactSupport w) (z : ST) :
    Integrable (fun y ↦ k (z, y) * w (z.1, y)) := by
  apply ((hk.comp (continuous_const.prodMk continuous_id)).mul
    (hw.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (hwc.image continuous_snd)
  intro y hy
  by_contra hn
  have hz : (z.1, y) ∉ tsupport w := fun h ↦ hn ⟨(z.1, y), h, rfl⟩
  have hzero : w (z.1, y) = 0 := image_eq_zero_of_notMem_tsupport hz
  exact hy (mul_eq_zero_of_right _ hzero)

/-- Differentiating a kernel acting on a compact test gives the sum of the
actions with the kernel differentiated and with the test differentiated. -/
theorem hasDerivAt_physicalLevelKernelTest_time {k : K → ℝ} {w : ST → ℝ}
    (hk : ContDiff ℝ ∞ k) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (a : ℝ) (x : Space) :
    HasDerivAt (fun b ↦ physicalLevelKernelTest k w (b, x))
      (physicalLevelKernelTest (levelMidpointTimeDerivative k) w (a, x) +
        physicalLevelKernelTest k (physicalLevelTimeDerivative w) (a, x)) a := by
  let f (b : ℝ) (y : Space) : ℝ := k ((b, x), y) * w (b, y)
  have hf : ContDiff ℝ ∞ (Function.uncurry f) :=
    (hk.comp ((contDiff_fst.prodMk contDiff_const).prodMk contDiff_snd)).mul hw
  have hs : ∀ᶠ b in 𝓝 a, ∀ y ∉ Prod.snd '' tsupport w, f b y = 0 :=
    Eventually.of_forall fun b y hy ↦ mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport
      fun h ↦ hy ⟨(b, y), h, rfl⟩)
  have hd (y : Space) : HasDerivAt (fun b ↦ f b y)
      (levelMidpointTimeDerivative k ((a, x), y) * w (a, y) +
        k ((a, x), y) * physicalLevelTimeDerivative w (a, y)) a := by
    have hk' : HasDerivAt (fun b ↦ k ((b, x), y)) (levelMidpointTimeDerivative k ((a, x), y)) a :=
      ((hk.comp ((contDiff_id.prodMk contDiff_const).prodMk contDiff_const)).differentiable
        (by simp) a).hasDerivAt
    exact hk'.mul (hasDerivAt_physicalLevelTimeSlice hw a y)
  have hint := hasDerivAt_integral_of_eventually_compact (hwc.image continuous_snd) hf hs hd
  have hwd := physicalLevelTimeDerivative_test hw
  have hwdc : HasCompactSupport (physicalLevelTimeDerivative w) :=
    hwc.of_isClosed_subset (isClosed_tsupport _) hwd.2
  rw [integral_add
    (integrable_physicalLevelKernelTest_integrand (contDiff_levelMidpointTimeDerivative hk).continuous
      hw.continuous hwc (a, x))
    (integrable_physicalLevelKernelTest_integrand hk.continuous hwd.1.continuous hwdc (a, x))] at hint
  exact hint

/-- The second time derivative of a kernel action has one term for each
second derivative and twice the term with one derivative on each factor. -/
theorem hasDerivAt_deriv_physicalLevelKernelTest_time {k : K → ℝ} {w : ST → ℝ}
    (hk : ContDiff ℝ ∞ k) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (a : ℝ) (x : Space) :
    HasDerivAt (fun b ↦ deriv (fun t ↦ physicalLevelKernelTest k w (t, x)) b)
      (physicalLevelKernelTest (levelMidpointTimeDerivative (levelMidpointTimeDerivative k)) w (a, x) +
        2 * physicalLevelKernelTest (levelMidpointTimeDerivative k) (physicalLevelTimeDerivative w)
          (a, x) +
        physicalLevelKernelTest k (physicalLevelTimeDerivative (physicalLevelTimeDerivative w))
          (a, x)) a := by
  have hd (b : ℝ) := (hasDerivAt_physicalLevelKernelTest_time hk hw hwc b x).deriv
  have hwd := physicalLevelTimeDerivative_test hw
  have hwdc : HasCompactSupport (physicalLevelTimeDerivative w) :=
    hwc.of_isClosed_subset (isClosed_tsupport _) hwd.2
  have h₁ := hasDerivAt_physicalLevelKernelTest_time (contDiff_levelMidpointTimeDerivative hk)
    hw hwc a x
  have h₂ := hasDerivAt_physicalLevelKernelTest_time hk hwd.1 hwdc a x
  rw [funext hd]
  exact (h₁.add h₂).congr_deriv (by ring)

/-- The first time derivative of the high cutoff has the ordinary product
rule with the differentiated low kernel. -/
theorem hasDerivAt_levelMidpointHighCutoff_time {r : ℝ} {H : ℝ → ℝ}
    {g : Fin 3 → Fin 3 → ST → ℝ} {lo hi c : ℝ} {w : ST → ℝ}
    (hH : ContDiff ℝ ∞ H) (hHp : ∀ a, 0 < H a)
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hc : 0 < c)
    (hEll : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j)
    (hlo : 0 ≤ lo) (hhi : lo < hi) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (a : ℝ) (x : Space) :
    HasDerivAt (fun b ↦ levelMidpointHighCutoff r H g lo hi w (b, x))
      (levelMidpointHighCutoff r H g lo hi (physicalLevelTimeDerivative w) (a, x) -
        physicalLevelKernelTest
          (physicalLevelWeylKernel (levelMidpointDiagonal r)
            (levelMidpointTimeDerivative (physicalLevelMetricComplement H g lo hi))) w (a, x)) a := by
  have hd := hasDerivAt_physicalLevelKernelTest_time
    (contDiff_levelMidpointLowKernel (r := r) hH hHp hg hc hEll hlo hhi) hw hwc a x
  rw [levelMidpointTimeDerivative_levelMidpointLowKernel hH hHp hg hc hEll hlo hhi] at hd
  convert (hasDerivAt_physicalLevelTimeSlice hw a x).sub hd using 1
  · rfl
  · simp only [levelMidpointHighCutoff]
    ring

/-- The second time derivative of the high cutoff is the cutoff applied to
the second test derivative, with the two differentiated low-kernel terms
subtracted. -/
theorem hasDerivAt_deriv_levelMidpointHighCutoff_time {r : ℝ} {H : ℝ → ℝ}
    {g : Fin 3 → Fin 3 → ST → ℝ} {lo hi c : ℝ} {w : ST → ℝ}
    (hH : ContDiff ℝ ∞ H) (hHp : ∀ a, 0 < H a)
    (hg : ∀ i j, ContDiff ℝ ∞ (g i j)) (hc : 0 < c)
    (hEll : ∀ (z : ST) (ξ : Space), c * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, g i j z * ξ i * ξ j)
    (hlo : 0 ≤ lo) (hhi : lo < hi) (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (a : ℝ) (x : Space) :
    let k := levelMidpointLowKernel r H g lo hi
    HasDerivAt (fun b ↦ deriv (fun t ↦ levelMidpointHighCutoff r H g lo hi w (t, x)) b)
      (levelMidpointHighCutoff r H g lo hi
        (physicalLevelTimeDerivative (physicalLevelTimeDerivative w)) (a, x) -
        (physicalLevelKernelTest (levelMidpointTimeDerivative (levelMidpointTimeDerivative k))
          w (a, x) +
          2 * physicalLevelKernelTest (levelMidpointTimeDerivative k)
            (physicalLevelTimeDerivative w) (a, x))) a := by
  let k := levelMidpointLowKernel r H g lo hi
  have hk : ContDiff ℝ ∞ k := contDiff_levelMidpointLowKernel hH hHp hg hc hEll hlo hhi
  have he (b : ℝ) : deriv (fun t ↦ levelMidpointHighCutoff r H g lo hi w (t, x)) b =
      physicalLevelTimeDerivative w (b, x) -
        deriv (fun t ↦ physicalLevelKernelTest k w (t, x)) b := by
    exact ((hasDerivAt_physicalLevelTimeSlice hw b x).sub
      (hasDerivAt_physicalLevelKernelTest_time hk hw hwc b x)).deriv.trans
        (congrArg (physicalLevelTimeDerivative w (b, x) - ·)
          (hasDerivAt_physicalLevelKernelTest_time hk hw hwc b x).deriv.symm)
  dsimp only
  rw [funext he]
  refine ((hasDerivAt_physicalLevelTimeSlice (physicalLevelTimeDerivative_test hw).1 a x).sub
    (hasDerivAt_deriv_physicalLevelKernelTest_time hk hw hwc a x)).congr_deriv ?_
  simp only [levelMidpointHighCutoff, k]
  ring

end NLW
