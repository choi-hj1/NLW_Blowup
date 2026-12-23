module

public import NLW.Radial.WavePacketActualDrift
public import NLW.Radial.WavePacketActualAtlas

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The test of the sphere along the flows

Lemma 5.5, the bound of the commutators `[Y, S₀]` (`S₀` is `𝒬` in the lemma). The test of the sphere
is the sum of the tests of the charts. Its commutators with a phase shift, with a translation of the
line and with a scaled rotation are at most a constant times the time. The constant does not depend
on the radius of the sphere or on the number of charts.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace SchwartzMap Topology

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "Op" => L² →L[ℂ] L²
local notation "μ[" J "]" => Measure.prod (physicalSphereArea J) (volume : Measure ℝ)
local notation "Shell[" J "]" => Lp ℂ 2 μ[J]

/-- Composition with the flow of translations and rotations on complex shell fields. -/
@[expose] noncomputable def wavePacketShellMove (R a : ℝ) (v : Space) (t : ℝ) :
    Shell[R] →ₗᵢ[ℂ] Shell[R] :=
  Lp.compMeasurePreservingₗᵢ ℂ ((wavePacketShellFlow R a v).map t)
    ((wavePacketShellFlow R a v).measurePreserving t)

theorem wavePacketShellMove_ae {R a : ℝ} {v : Space} (t : ℝ) (u : Shell[R]) :
    wavePacketShellMove R a v t u =ᵐ[μ[R]] fun z => u ((wavePacketShellFlow R a v).map t z) :=
  Lp.coeFn_compMeasurePreserving u ((wavePacketShellFlow R a v).measurePreserving t)

variable {ι : Type*} [Fintype ι] {N : ℕ} {Λ σ D cW G η d R CA κ a : ℝ} {O : Set ℝ} {v : Space}
  (X : WavePacketAtlas ι N Λ D cW G η d R O) {A D' : ι → C(OuterTorus, Op)}

namespace WavePacketAtlas

theorem sum_norm_mul_le (hR : 0 < R) (w u : Shell[R]) :
    ∑ i, ‖wavePacketChart hR (X.center i) (6 * d) w‖ * ‖wavePacketChart hR (X.center i) (6 * d) u‖ ≤
      ‖w‖ * ‖u‖ := by
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _)
    (norm_nonneg _))
  · exact (Real.sqrt_le_sqrt (X.sum_norm_sq_le hR w)).trans_eq (Real.sqrt_sq (norm_nonneg _))
  · exact (Real.sqrt_le_sqrt (X.sum_norm_sq_le hR u)).trans_eq (Real.sqrt_sq (norm_nonneg _))

/-- The pairing with the test of the sphere is the sum of the pairings with the charts. -/
theorem inner_shellTest (hR : 0 < R) (θ : OuterTorus) (w u : Shell[R]) :
    ⟪w, wavePacketShellTest hR d X.center A θ u⟫_ℂ =
      ∑ i, ⟪wavePacketChart hR (X.center i) (6 * d) w,
        A i θ (wavePacketChart hR (X.center i) (6 * d) u)⟫_ℂ := by
  rw [← inner_conj_symm, inner_wavePacketShellTest, map_sum]
  exact Finset.sum_congr rfl fun i _ => inner_conj_symm _ _

/-- The test of the sphere at two phases. -/
theorem norm_inner_shellTest_shift_le (hR : 0 < R) (hCA : 0 ≤ CA)
    (hr : ∀ i, IsWavePacketRegular CA (A i)) (θ : OuterTorus) (Ω : ℝ × ℝ) (t : ℝ)
    (w u : Shell[R]) :
    ‖⟪w, wavePacketShellTest hR d X.center A (θ + outerPhaseShift Ω t) u⟫_ℂ -
        ⟪w, wavePacketShellTest hR d X.center A θ u⟫_ℂ‖ ≤
      CA * (|Ω.1| + |Ω.2|) * |t| * (‖w‖ * ‖u‖) := by
  rw [X.inner_shellTest hR, X.inner_shellTest hR, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum
    (g := fun i => CA * (|Ω.1| + |Ω.2|) * |t| * (‖wavePacketChart hR (X.center i) (6 * d) w‖ *
      ‖wavePacketChart hR (X.center i) (6 * d) u‖)) fun i _ => ?_) ?_)
  · rw [← inner_sub_right, ← sub_apply]
    refine (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left
      (((A i _ - A i _).le_of_opNorm_le ((hr i).shift θ Ω t) _)) (norm_nonneg _)).trans_eq ?_)
    ring
  · rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (X.sum_norm_mul_le hR w u) (by positivity)

/-- The pairing of two smooth fields with the test of the sphere has a derivative along the
flow, bounded by the norms of the fields. -/
private theorem exists_hasDerivAt_move {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (hCA : 0 ≤ CA) (hR : 0 < R)
    (θ : OuterTorus)
    (hdrift : ∀ i, ∀ {Φ Ψ : ℝ × Space → ℝ}, ContDiff ℝ ∞ Φ → ContDiff ℝ ∞ Ψ →
      ∀ {u w : ℝ → Shell[R]},
      (∀ s, u s =ᵐ[μ[R]] fun z => (Φ (wavePacketMove R a v s (z.2, z.1)) : ℂ)) →
      (∀ s, w s =ᵐ[μ[R]] fun z => (Ψ (wavePacketMove R a v s (z.2, z.1)) : ℂ)) →
      ∃ L : ℂ, HasDerivAt (fun s => ⟪wavePacketChart hR (X.center i) (6 * d) (w s),
          A i θ (wavePacketChart hR (X.center i) (6 * d) (u s))⟫_ℂ) L 0 ∧
        ‖L‖ ≤ C₀ * CA * (‖wavePacketChart hR (X.center i) (6 * d) (w 0)‖ *
          ‖wavePacketChart hR (X.center i) (6 * d) (u 0)‖))
    {Φ Ψ : ℝ × Space → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hΨ : ContDiff ℝ ∞ Ψ) {u w : Shell[R]}
    (hu : u =ᵐ[μ[R]] fun z => (Φ (z.2, z.1) : ℂ)) (hw : w =ᵐ[μ[R]] fun z => (Ψ (z.2, z.1) : ℂ))
    (t : ℝ) :
    ∃ L : ℂ, HasDerivAt (fun s => ⟪wavePacketShellMove R a v s w,
        wavePacketShellTest hR d X.center A θ (wavePacketShellMove R a v s u)⟫_ℂ) L t ∧
      ‖L‖ ≤ C₀ * CA * (‖w‖ * ‖u‖) := by
  have hmove {Φ : ℝ × Space → ℝ} {u : Shell[R]} (hu : u =ᵐ[μ[R]] fun z => (Φ (z.2, z.1) : ℂ))
      (s : ℝ) : wavePacketShellMove R a v (t + s) u =ᵐ[μ[R]] fun z =>
        ((fun z => Φ (wavePacketMove R a v t z)) (wavePacketMove R a v s (z.2, z.1)) : ℂ) := by
    filter_upwards [wavePacketShellMove_ae (a := a) (v := v) (t + s) u,
      ((wavePacketShellFlow R a v).measurePreserving (t + s)).quasiMeasurePreserving.ae_eq_comp hu]
      with z h₁ h₂
    refine h₁.trans (h₂.trans ?_)
    change (Φ (wavePacketMove R a v (t + s) (z.2, z.1)) : ℂ) = _
    rw [add_comm, wavePacketMove_add]
  choose L hL hLb using fun i => hdrift i (hΦ.comp (contDiff_wavePacketMove R a v t))
    (hΨ.comp (contDiff_wavePacketMove R a v t)) (hmove hu) (hmove hw)
  refine ⟨∑ i, L i, ?_, ?_⟩
  · have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hL i
    have h₁ := HasDerivAt.comp_sub_const (f := fun s => ∑ i,
      ⟪wavePacketChart hR (X.center i) (6 * d) (wavePacketShellMove R a v (t + s) w),
        A i θ (wavePacketChart hR (X.center i) (6 * d) (wavePacketShellMove R a v (t + s) u))⟫_ℂ)
      t t (by rwa [sub_self])
    refine h₁.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
    dsimp only
    rw [X.inner_shellTest hR, add_sub_cancel]
  · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hLb i).trans ?_)
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (X.sum_norm_mul_le hR _ _) (by positivity)).trans_eq ?_
    rw [LinearIsometry.norm_map, LinearIsometry.norm_map]

end WavePacketAtlas

/-- The complex shell field of a real one. -/
noncomputable def wavePacketComplexify (R : ℝ) : Lp ℝ 2 μ[R] →L[ℝ] Shell[R] :=
  Complex.ofRealCLM.compLpL 2 μ[R]

local notation "complexify" => wavePacketComplexify

theorem wavePacketComplexify_ae {R : ℝ} (u : Lp ℝ 2 μ[R]) :
    complexify R u =ᵐ[μ[R]] fun z => (u z : ℂ) :=
  Complex.ofRealCLM.coeFn_compLpL u

theorem norm_wavePacketComplexify {R : ℝ} (u : Lp ℝ 2 μ[R]) : ‖complexify R u‖ = ‖u‖ := by
  refine le_antisymm (Lp.norm_le_norm_of_ae_le ?_) (Lp.norm_le_norm_of_ae_le ?_) <;>
    filter_upwards [wavePacketComplexify_ae u] with z hz <;> rw [hz, Complex.norm_real]

theorem exists_wavePacketComplexify {R : ℝ} {u : Shell[R]} (hu : ∀ᵐ z ∂μ[R], u z = ((u z).re : ℂ)) :
    ∃ u₀ : Lp ℝ 2 μ[R], complexify R u₀ = u := by
  refine ⟨Complex.reCLM.compLpL 2 μ[R] u, Lp.ext ?_⟩
  filter_upwards [hu, wavePacketComplexify_ae (Complex.reCLM.compLpL 2 μ[R] u),
    Complex.reCLM.coeFn_compLpL (p := 2) u] with z h₁ h₂ h₃
  rw [h₂, h₃]
  exact h₁.symm

/-- Lemma 5.5, the bound of the commutators `[Y, S₀]`: the commutator of the test of the sphere with
the flow of a translation of the line with speed at most one and a scaled rotation with vector of
length at most one, on real fields. The constant `C₀` is numerical. -/
theorem exists_wavePacketShell_move : ∃ C₀ ≥ (0 : ℝ), ∀ {ι : Type*} [Fintype ι] {N : ℕ}
    {Λ σ D cW G η d R CA κ a : ℝ} {O : Set ℝ} {v : Space}
    (X : WavePacketAtlas ι N Λ D cW G η d R O) {A D' : ι → C(OuterTorus, Op)},
    (∀ i, IsWavePacketTest N Λ σ (X.amplitude i) R d (X.cutoff i) CA κ (A i) (D' i)) →
    (∀ i, IsWavePacketRegular CA (A i)) → 0 ≤ CA → 1 ≤ d → 12 * d ≤ R → |a| ≤ 1 → ‖v‖ ≤ 1 →
    ∀ (hR : 0 < R) (θ : OuterTorus) (t : ℝ) {w u : Shell[R]},
    (∀ᵐ z ∂μ[R], w z = ((w z).re : ℂ)) → (∀ᵐ z ∂μ[R], u z = ((u z).re : ℂ)) →
    ‖⟪wavePacketShellMove R a v t w,
        wavePacketShellTest hR d X.center A θ (wavePacketShellMove R a v t u)⟫_ℂ -
      ⟪w, wavePacketShellTest hR d X.center A θ u⟫_ℂ‖ ≤ C₀ * CA * |t| * (‖w‖ * ‖u‖) := by
  obtain ⟨C₀, hC₀, hdrift⟩ := exists_wavePacketChart_drift
  refine ⟨C₀, hC₀, ?_⟩
  intro ι _ N Λ σ D cW G η d R CA κ a O v X A D' hA hr hCA hd hdR ha hv hR θ t w u hw hu
  let B (t : ℝ) (w u : Shell[R]) : ℂ := ⟪wavePacketShellMove R a v t w,
    wavePacketShellTest hR d X.center A θ (wavePacketShellMove R a v t u)⟫_ℂ
  have h₀ (u : Shell[R]) : wavePacketShellMove R a v 0 u = u := by
    refine Lp.ext ((wavePacketShellMove_ae 0 u).trans (Eventually.of_forall fun z => ?_))
    exact congrArg u ((wavePacketShellFlow R a v).map_zero z)
  have hsmooth {w u : Shell[R]} {Φ Ψ : ℝ × Space → ℝ} (hΦ : ContDiff ℝ ∞ Φ)
      (hΨ : ContDiff ℝ ∞ Ψ) (hu : u =ᵐ[μ[R]] fun z => (Φ (z.2, z.1) : ℂ))
      (hw : w =ᵐ[μ[R]] fun z => (Ψ (z.2, z.1) : ℂ)) :
      ‖B t w u - B 0 w u‖ ≤ C₀ * CA * |t| * (‖w‖ * ‖u‖) := by
    choose L hL hLb using X.exists_hasDerivAt_move (a := a) (v := v) hC₀ hCA hR θ
      (fun i => fun hΦ hΨ _ _ hu hw => hdrift (hA i) (hr i) (X.isCutoff i) hd hdR ha hv hR _ θ hΦ
        hΨ hu hw) hΦ hΨ hu hw
    have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (𝕜 := ℝ)
      (f := fun s => B s w u) (f' := L) (C := C₀ * CA * (‖w‖ * ‖u‖))
      (fun s _ => (hL s).hasDerivWithinAt) (fun s _ => hLb s) (mem_univ 0) (mem_univ t)
    rw [sub_zero, Real.norm_eq_abs] at h
    exact h.trans_eq (by ring)
  have hdense (q : Lp ℝ 2 μ[R] × Lp ℝ 2 μ[R]) :
      ‖B t (complexify R q.1) (complexify R q.2) - B 0 (complexify R q.1) (complexify R q.2)‖ ≤
        C₀ * CA * |t| * (‖complexify R q.1‖ * ‖complexify R q.2‖) := by
    have hB (t : ℝ) : Continuous fun q : Lp ℝ 2 μ[R] × Lp ℝ 2 μ[R] =>
        B t (complexify R q.1) (complexify R q.2) :=
      ((wavePacketShellMove R a v t).continuous.comp
        ((complexify R).continuous.comp continuous_fst)).inner
          ((wavePacketShellTest hR d X.center A θ).continuous.comp
            ((wavePacketShellMove R a v t).continuous.comp
              ((complexify R).continuous.comp continuous_snd)))
    have hn : Continuous fun q : Lp ℝ 2 μ[R] × Lp ℝ 2 μ[R] =>
        C₀ * CA * |t| * (‖complexify R q.1‖ * ‖complexify R q.2‖) :=
      continuous_const.mul (((complexify R).continuous.comp continuous_fst).norm.mul
        ((complexify R).continuous.comp continuous_snd).norm)
    have hclosed := isClosed_le ((hB t).sub (hB 0)).norm hn
    refine hclosed.closure_subset_iff.2 ?_
      ((dense_wavePacket_smooth R).prod (dense_wavePacket_smooth R) q)
    rintro ⟨g, f⟩ ⟨⟨Ψ, hΨ, _, hΨs⟩, ⟨Φ, hΦ, _, hΦs⟩⟩
    refine hsmooth hΦs hΨs ?_ ?_
    · filter_upwards [wavePacketComplexify_ae f, hΦ] with z h₁ h₂
      rw [h₁, h₂]
    · filter_upwards [wavePacketComplexify_ae g, hΨ] with z h₁ h₂
      rw [h₁, h₂]
  obtain ⟨w₀, rfl⟩ := exists_wavePacketComplexify hw
  obtain ⟨u₀, rfl⟩ := exists_wavePacketComplexify hu
  have h := hdense (w₀, u₀)
  simp only [B, h₀] at h
  exact h

end NLW
