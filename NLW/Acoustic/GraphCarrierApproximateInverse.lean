module

public import NLW.Acoustic.GraphCarrierEvaluatedPairing
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! # Physical carrier pairing from approximate shifted inverse tests -/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff ENNReal FourierTransform InnerProductSpace Topology

namespace NLW

noncomputable section

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "chart" => graphTrialProductChart.symm
local notation "E₀" => WithLp 2 ST
local notation "L²₀" => Lp ℂ 2 (volume : Measure E₀)
local notation "cart" => (graphTrialProductChart ∘ (@WithLp.ofLp 2 ST))

/-- A uniform forward-field bound and a localized first-order remainder give
the compact carrier pairing bound when the shifted equation residual vanishes in L². -/
theorem norm_integral_graph_carrier_le_of_approximate_forward_tests
    {t₀ r R h δ γ C U K : ℝ} (hr : 0 < r) (hrR : r < R) (hh : 0 < h)
    (hδ : 0 ≤ δ) (hC : 0 ≤ C) (p : ℕ) (P g θ : ℝ → ℝ)
    {ψ V : ST → ℝ} {w F : CT → ℂ}
    (hψ : ContDiffOn ℝ ∞ ψ (Ioi t₀ ×ˢ Metric.ball (0 : Space) r))
    (hV : ContDiffOn ℝ ∞ V (Ioi t₀ ×ˢ Metric.ball (0 : Space) r))
    (hs : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) r, 0 < phaseGraphSlope 1 ψ z)
    (hm : ∀ z ∈ Ioi t₀ ×ˢ Metric.ball (0 : Space) r, 0 < physicalGraphRadicand ψ z)
    (hw : ContDiff ℝ ∞ w) (hwc : HasCompactSupport w)
    (hws : tsupport w ⊆ chart ⁻¹' (Ioi t₀ ×ˢ Metric.ball (0 : Space) r))
    (ht : ∀ x ∈ tsupport w, 0 ≤ x.1)
    (u : ℕ → ST → ℂ) (f : ℕ → CT → ℂ) (J : ℕ → CT → ℝ) :
    let A := graphBasicPhysicalOperator t₀ hr hrR p ψ V
      (acousticScale h δ) P (graphTrialDensityRate p δ + γ) w
    let S (x : CT) := g (θ x.1) • F x
    let Rₙ (n : ℕ) := (tsupport w).indicator (fun x : CT ↦ g (θ x.1) • (f n x - F x))
    let e (n : ℕ) := graphTrialComplexShiftedSlowConjugated p ψ V h δ γ (u n) ∘ chart -
      (fun x : CT ↦ g (θ x.1) • f n x)
    MemLp A 2 volume → MemLp S 2 volume →
    (∀ n, ContDiff ℝ ∞ (u n) ∧ MemLp (u n ∘ chart) 2 volume ∧
      lpNorm (u n ∘ chart) 2 volume ≤ U ∧ MemLp (J n) 2 volume ∧
      lpNorm (J n) 2 volume ≤ K ∧
      AEStronglyMeasurable ((tsupport w).indicator (e n)) volume ∧
      ∀ x ∈ tsupport w, ‖e n x‖ ≤ C * acousticScale h δ x.1 * ‖J n x‖) →
    (∀ n, MemLp (Rₙ n) 2 volume) →
    Tendsto (fun n ↦ lpNorm (Rₙ n) 2 volume) atTop (𝓝 0) →
    ‖∫ x, S x * conj (w x)‖ ≤
      U * lpNorm A 2 volume + C * h * K * lpNorm w 2 volume := by
  intro A S Rₙ e hA hS hu hRₙ hlim
  have hbound (n : ℕ) :
      ‖∫ x, S x * conj (w x)‖ ≤
        U * lpNorm A 2 volume + (C * h * K + lpNorm (Rₙ n) 2 volume) * lpNorm w 2 volume := by
    obtain ⟨hun, huLp, huNorm, hJ, hJnorm, heMeas, he⟩ := hu n
    obtain ⟨heLp, heNorm⟩ :=
      memLp_indicator_graph_carrier_error_le ht hh.le hδ hC heMeas hJ he
    have hsplit : (tsupport w).indicator
        (graphTrialComplexShiftedSlowConjugated p ψ V h δ γ (u n) ∘ chart - S) =
          (tsupport w).indicator (e n) + Rₙ n := by
      funext x
      by_cases hx : x ∈ tsupport w
      · simp only [indicator_of_mem hx, e, Rₙ, S, Pi.add_apply, Pi.sub_apply,
          Function.comp_apply, smul_sub, sub_add_sub_cancel]
      · simp only [indicator_of_notMem hx, Rₙ, Pi.add_apply, zero_add]
    have htotal := heLp.add (hRₙ n)
    have hpair := norm_integral_graph_carrier_le_forward_error hr hrR hh p P g θ hψ hV hs hm
      hun hw hwc hws huLp hA hS (hsplit.symm ▸ htotal)
    change _ ≤ _ + lpNorm ((tsupport w).indicator
      (graphTrialComplexShiftedSlowConjugated p ψ V h δ γ (u n) ∘ chart - S)) 2 volume *
        lpNorm w 2 volume at hpair
    rw [hsplit] at hpair
    have hresidual := (lpNorm_add_le heLp (by norm_num)).trans
      (add_le_add (heNorm.trans (mul_le_mul_of_nonneg_left hJnorm
        (mul_nonneg hC hh.le))) (le_refl (lpNorm (Rₙ n) 2 volume)))
    exact hpair.trans (add_le_add (mul_le_mul_of_nonneg_right huNorm lpNorm_nonneg)
      (mul_le_mul_of_nonneg_right hresidual lpNorm_nonneg))
  have hconv : Tendsto (fun n ↦ U * lpNorm A 2 volume +
      (C * h * K + lpNorm (Rₙ n) 2 volume) * lpNorm w 2 volume) atTop
      (𝓝 (U * lpNorm A 2 volume + C * h * K * lpNorm w 2 volume)) := by
    simpa only [add_zero] using ((hlim.const_add (C * h * K)).mul_const
      (lpNorm w 2 volume)).const_add (U * lpNorm A 2 volume)
  exact ge_of_tendsto hconv (Eventually.of_forall hbound)


private theorem localized_carrier_residual_tendsto
    {K : Set CT} (hK : IsCompact K) {g : CT → ℝ} (hg : Continuous g)
    {e : ℕ → CT → ℂ} (he : ∀ n, MemLp (K.indicator (e n)) 2 volume)
    (hlim : Tendsto (fun n ↦ lpNorm (K.indicator (e n)) 2 volume) atTop (𝓝 0)) :
    let R (n : ℕ) := K.indicator (fun x ↦ g x • e n x)
    (∀ n, MemLp (R n) 2 volume) ∧
      Tendsto (fun n ↦ lpNorm (R n) 2 volume) atTop (𝓝 0) := by
  intro R
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  have heq (n : ℕ) : R n = fun x ↦ g x • K.indicator (e n) x := by
    funext x
    by_cases hx : x ∈ K
    · simp only [R, indicator_of_mem hx]
    · simp only [R, indicator_of_notMem hx, smul_zero]
  have hdom (n : ℕ) (x : CT) : ‖R n x‖ ≤ max B 0 * ‖K.indicator (e n) x‖ := by
    rw [heq, norm_smul]
    by_cases hx : x ∈ K
    · exact mul_le_mul_of_nonneg_right ((hB x hx).trans (le_max_left _ _)) (norm_nonneg _)
    · simp only [indicator_of_notMem hx, norm_zero, mul_zero, le_refl]
  have hmajor (n : ℕ) : MemLp (fun x ↦ max B 0 * ‖K.indicator (e n) x‖) 2 volume := by
    change MemLp (max B 0 • fun x ↦ ‖K.indicator (e n) x‖) 2 volume
    exact (he n).norm.const_smul (max B 0)
  constructor
  · intro n
    have hmeas : AEStronglyMeasurable (R n) volume := by
      rw [heq]
      exact hg.aestronglyMeasurable.smul (he n).aestronglyMeasurable
    exact (hmajor n).mono' hmeas (Eventually.of_forall (hdom n))
  · have hnorm (n : ℕ) : lpNorm (R n) 2 volume ≤
        max B 0 * lpNorm (K.indicator (e n)) 2 volume := by
      apply (lpNorm_mono_real (hmajor n) (hdom n)).trans_eq
      change lpNorm (max B 0 • fun x ↦ ‖K.indicator (e n) x‖) 2 volume = _
      rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg (le_max_right _ _),
        lpNorm_norm (he n).aestronglyMeasurable]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [mul_zero] using hlim.const_mul (max B 0))
      (fun _ ↦ lpNorm_nonneg) hnorm

local notation "Clock" E => (E × ℝ × ℝ) × ST

section

variable {E G W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasureSpace W] [BorelSpace W] [Measure.IsAddHaarMeasure (volume : Measure W)]

/-- The evaluated moving-surface tests yield the order-forty carrier bound
from smooth approximate shifted inverse outputs with uniformly bounded
spacetime jets through order forty-one. The equation residual is measured
in L² on the support of the adjoint test. -/
theorem exists_norm_physical_carrier_pairing_le_of_approximate_shifted_inverse
    {p : ℕ} (hp : 1 < p) (rate : E) (γ : ℝ) {δ t₀ R b w m : ℝ}
    (hδ : 0 ≤ δ) (hR : 0 ≤ R) (hb : b ≤ 1) (hw : 0 < w) (hm : 0 < m)
    (L : E × ST →L[ℝ] G) (Q : (E × ℝ) × ST →L[ℝ] W)
    {base : G → ℝ} {corr : ℕ → G → ℝ} {P : W → ℝ} {P₀ : ℝ → ℝ} {wave : ℕ → W → ℝ}
    (hbase : ContDiff ℝ (3 : ℕ) base)
    (hbaseBd : ∀ k ≤ 3, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k base y‖ ≤ B)
    (hcorr : ∀ i ∈ Finset.Icc 2 199, ContDiff ℝ (3 : ℕ) (corr i))
    (hcorrBd : ∀ i ∈ Finset.Icc 2 199, ∀ k ≤ 3, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k (corr i) y‖ ≤ B)
    (hP : ContDiff ℝ ∞ P)
    (hPBd : ∀ k : ℕ, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k P y‖ ≤ B)
    (hP₀ : Differentiable ℝ P₀)
    (hPchart : ∀ q, P (Q q) = P₀ q.1.2)
    (hwave : ∀ i ∈ Finset.Icc 2 200, ContDiff ℝ (2 : ℕ) (wave i))
    (hwaveBd : ∀ i ∈ Finset.Icc 2 200, ∀ k ≤ 2, ∃ B : ℝ, ∀ y, ‖iteratedFDeriv ℝ k (wave i) y‖ ≤ B) :
    let Ψ := graphTrialIndependentSmoothedGraph L base corr
    let V := graphTrialSmoothedProfile Q P wave
    let Ω := {q : Clock E | t₀ < q.2.1 ∧ q.1.2.1 ∈ Ioc 0 b ∧ q.2.2 ∈ Metric.ball 0 R}
    (∀ q ∈ Ω, w ≤ phaseGraphSlope 1 (graphTrialAnchoredGraph rate δ Ψ q) q.2) →
    (∀ q ∈ Ω, m ≤ physicalGraphRadicand (graphTrialAnchoredGraph rate δ Ψ q) q.2) →
    (∃ C ≥ (0 : ℝ), ∀ q ∈ Ω, 0 ≤ q.2.1 →
      ‖graphTrialIndependentResidual p rate 1 δ Ψ V q‖ ≤ C * q.1.2.1 ^ 201) →
    ∃ C ≥ (0 : ℝ), ∀ {r h D B M : ℝ}, ∀ (hr : 0 < r) (hrR : r < R),
      0 < h → 0 ≤ D → 0 ≤ B → 0 ≤ M →
      let ψ (q : ST) := Ψ ((q.1 • rate, acousticScale h δ q.1), q)
      let Qv := V ∘ graphTrialClock rate h δ
      let θ := acousticFastPhase h δ
      let g := deriv P₀
      let s (q : ST) := Real.sqrt (physicalGraphSigma p ψ q)
      let L := graphTrialShiftedPhaseLinearization (2 / ((p : ℝ) - 1)) δ (δ + γ) ψ
      let Ωr := Ioi t₀ ×ˢ Metric.ball (0 : Space) r
      ContDiffOn ℝ ∞ ψ Ωr → ContDiffOn ℝ ∞ Qv Ωr →
      (∀ z ∈ Ωr, 0 < phaseGraphSlope 1 ψ z) →
      (∀ z ∈ Ωr, 0 < physicalGraphRadicand ψ z) →
      ∀ (w : CT → ℂ), ContDiff ℝ ∞ w → HasCompactSupport w →
      tsupport w ⊆ chart ⁻¹' Ωr →
      (∀ x ∈ tsupport w, 0 ≤ x.1 ∧ acousticScale h δ x.1 ≤ b ∧ s (chart x) ≤ M) →
      lpNorm w 2 volume ≤ B →
      ∀ (W : L²₀) (G : L²₀ →L[ℂ] L²₀),
      (W : E₀ → ℂ) =ᵐ[volume] w ∘ cart →
      (∀ v : L²₀, (G v : E₀ → ℂ) =ᵐ[volume]
        fun x ↦ g (θ (WithLp.ofLp x).1) • v x) →
      let A := graphBasicPhysicalOperator t₀ hr hrR p ψ Qv
        (acousticScale h δ) (P₀ ∘ θ) (graphTrialDensityRate p δ + γ) w
      MemLp A 2 volume →
      (∀ F : SchwartzMap E₀ ℂ, HasCompactSupport (F : E₀ → ℂ) →
        let f (x : CT) := F (WithLp.toLp 2 (chart x))
        let S (x : CT) := g (θ x.1) • f x
        let N := ‖carrierSchwartzWeightedFourier F‖
        MemLp S 2 volume ∧ ∃ (φ₁ φ₂ J₁ J₂ : ℕ → ST → ℝ),
          let fₙ (n : ℕ) (x : CT) : ℂ :=
            ⟨s (chart x) * L (φ₁ n) (chart x), s (chart x) * L (φ₂ n) (chart x)⟩
          let Rₙ (n : ℕ) :=
            (tsupport w).indicator (fₙ n - f)
          (∀ n, MemLp (Rₙ n) 2 volume) ∧
          Tendsto (fun n ↦ lpNorm (Rₙ n) 2 volume) atTop (𝓝 0) ∧
          ∀ n,
            let Z (q : ST) : ℂ := ⟨Real.exp (γ * q.1) * s q * J₁ n q,
              Real.exp (γ * q.1) * s q * J₂ n q⟩
            let T (x : CT) := ∑ k ∈ Finset.range 42,
              (‖iteratedFDeriv ℝ k (φ₁ n) (chart x)‖ + ‖iteratedFDeriv ℝ k (φ₂ n) (chart x)‖)
            ContDiff ℝ ∞ (φ₁ n) ∧ ContDiff ℝ ∞ (φ₂ n) ∧ ContDiff ℝ ∞ Z ∧
            MemLp T 2 volume ∧ lpNorm T 2 volume ≤ D * N ∧
            (∀ x, ‖Z (chart x)‖ ≤ M * T x) ∧
            AEStronglyMeasurable ((tsupport w).indicator
              (graphTrialComplexShiftedSlowConjugated p ψ Qv h δ γ Z ∘ chart -
                (fun x : CT ↦ g (θ x.1) • fₙ n x))) volume ∧
            (∀ x ∈ tsupport w,
              Nonempty (GraphCarrierInverseVariation p rate h δ ψ
                (fun q ↦ Real.exp (-γ * q.1) * φ₁ n q) V (chart x) (J₁ n)) ∧
              Nonempty (GraphCarrierInverseVariation p rate h δ ψ
                (fun q ↦ Real.exp (-γ * q.1) * φ₂ n q) V (chart x) (J₂ n)))) →
      ∀ v : L²₀, MemLp (carrierWeightedFourier 40 v) 2 volume →
        ‖∫ x : E₀, inner ℂ (w (cart x)) (g (θ (WithLp.ofLp x).1) • v x)‖ ≤
          ((1 + M) * D * (1 + C * B) * (scalarL2Norm A + h)) *
            lpNorm (carrierWeightedFourier 40 v) 2 volume := by
  intro Ψ V Ω hs hmarg hcancel
  obtain ⟨C, hC, hrem⟩ := exists_graph_trial_smoothed_shifted_forward_remainder
    hp rate γ hδ hR hb hw hm L Q hbase hbaseBd hcorr hcorrBd hP hPBd hP₀ hPchart hwave hwaveBd
    hs hmarg hcancel
  use C
  constructor
  · exact hC
  · intro r h D B M hr hrR hh hD hB hM ψ Qv θ g s AShift Ωr hψ hQv hslope hmass
      w hwsmooth hwcomp hsupport htime hwB W G hW hG A hA htests
    rw [scalarL2Norm_eq_lpNorm hA.aestronglyMeasurable]
    apply norm_physical_carrier_pairing_le_of_compact_schwartz W G hW hG
    intro F hF
    obtain ⟨hSLp, φ₁, φ₂, J₁, J₂, hRLp, hlim, htests⟩ := htests F hF
    let f (x : CT) := F (WithLp.toLp 2 (chart x))
    let fₙ (n : ℕ) (x : CT) : ℂ :=
      ⟨s (chart x) * AShift (φ₁ n) (chart x), s (chart x) * AShift (φ₂ n) (chart x)⟩
    let Z (n : ℕ) (q : ST) : ℂ := ⟨Real.exp (γ * q.1) * s q * J₁ n q,
      Real.exp (γ * q.1) * s q * J₂ n q⟩
    let jet (n : ℕ) (x : CT) := ∑ k ∈ Finset.range 4,
      (‖iteratedFDeriv ℝ k (φ₁ n) (chart x)‖ + ‖iteratedFDeriv ℝ k (φ₂ n) (chart x)‖)
    let J (n : ℕ) := (tsupport w).indicator (fun x : CT ↦ s (chart x) * jet n x)
    let N := ‖carrierSchwartzWeightedFourier F‖
    have hPSmooth : ContDiff ℝ ∞ P₀ := by
      have hslice : ContDiff ℝ ∞ (fun t : ℝ ↦ (((0 : E), t), (0 : ST))) :=
        (contDiff_const.prodMk contDiff_id).prodMk contDiff_const
      have hEq : (fun t : ℝ ↦ P (Q ((0, t), 0))) = P₀ :=
        funext (fun t ↦ hPchart ((0, t), 0))
      rw [← hEq]
      exact hP.comp (Q.contDiff.comp hslice)
    have hg : Continuous (fun x : CT ↦ g (θ x.1)) := by
      have hg₀ : Continuous g := hPSmooth.continuous_deriv (by simp)
      have hθ : Continuous θ :=
        continuous_iff_continuousAt.mpr (fun x ↦ (hasDerivAt_acoustic_fast_phase hh x).continuousAt)
      exact hg₀.comp (hθ.comp continuous_fst)
    obtain ⟨hCarrierRLp, hCarrierLim⟩ := localized_carrier_residual_tendsto
      hwcomp hg (e := fun n ↦ fₙ n - f) hRLp hlim
    have hpair := norm_integral_graph_carrier_le_of_approximate_forward_tests
      (γ := γ) (F := f) (U := M * (D * N)) (K := M * (D * N))
      hr hrR hh hδ hC p (P₀ ∘ θ) g θ hψ hQv hslope hmass hwsmooth hwcomp hsupport
      (fun x hx ↦ (htime x hx).1) Z fₙ J hA hSLp (by
      intro n
      obtain ⟨hφ₁, hφ₂, hZ, hT, hTn, hZpoint, hmeas, hgeom⟩ := htests n
      let T (x : CT) := ∑ k ∈ Finset.range 42,
        (‖iteratedFDeriv ℝ k (φ₁ n) (chart x)‖ + ‖iteratedFDeriv ℝ k (φ₂ n) (chart x)‖)
      have hJm : AEStronglyMeasurable (J n) volume := by
        apply (aestronglyMeasurable_indicator_iff isClosed_closure.measurableSet).2
        have hjs : ContinuousOn (fun x : CT ↦ s (chart x)) (tsupport w) := by
          intro x hx
          have hloc : chart x ∈ Ωr := hsupport hx
          have hopen : IsOpen Ωr := isOpen_Ioi.prod Metric.isOpen_ball
          have hψz := hψ.contDiffAt (hopen.mem_nhds hloc)
          have hc := (contDiffAt_physicalGraphMass_sigma p hψz (hmass _ hloc)
            (hslope _ hloc)).2.continuousAt.sqrt
          exact (hc.comp (chart).continuous.continuousAt).continuousWithinAt
        have hj : Continuous (jet n) := by
          unfold jet
          exact continuous_finsetSum _ fun k _ ↦
            (((hφ₁.continuous_iteratedFDeriv (by simp)).comp (chart).continuous).norm).add
              (((hφ₂.continuous_iteratedFDeriv (by simp)).comp (chart).continuous).norm)
        exact (hjs.mul hj.continuousOn).aestronglyMeasurable isClosed_closure.measurableSet
      have hdom (x : CT) : ‖J n x‖ ≤ M * T x := by
        have hT₀ : 0 ≤ T x := Finset.sum_nonneg fun k _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
        by_cases hx : x ∈ tsupport w
        · have hj₀ : 0 ≤ jet n x := Finset.sum_nonneg fun k _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)
          rw [show J n x = _ from indicator_of_mem hx _,
            Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) hj₀)]
          exact mul_le_mul (htime x hx).2.2
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by decide))
              (fun k _ _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _))) hj₀ hM
        · rw [show J n x = _ from indicator_of_notMem hx _, norm_zero]
          exact mul_nonneg hM hT₀
      have hMT : MemLp (fun x ↦ M * T x) 2 volume := hT.const_smul M
      have hnorm : lpNorm (M • T) 2 volume ≤ M * (D * N) := by
        rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hM]
        exact mul_le_mul_of_nonneg_left hTn hM
      have hJbound : lpNorm (J n) 2 volume ≤ M * (D * N) :=
        (lpNorm_mono_real hMT hdom).trans hnorm
      have hZnorm : lpNorm (Z n ∘ chart) 2 volume ≤ M * (D * N) :=
        (lpNorm_mono_real hMT hZpoint).trans hnorm
      refine ⟨hZ, hMT.mono' ((hZ.continuous.comp (chart).continuous).aestronglyMeasurable)
        (Eventually.of_forall hZpoint), hZnorm, hMT.mono' hJm (Eventually.of_forall hdom),
        hJbound, hmeas, by
        intro x hx
        obtain ⟨K₁, K₂⟩ := hgeom x hx
        have hloc := hsupport hx
        have hy : (chart x).2 ∈ Metric.ball (0 : Space) R :=
          Metric.ball_subset_ball hrR.le hloc.2
        have h₁ := hrem h hh (chart x).1 hloc.1 (htime x hx).1 (chart x).2 hy (htime x hx).2.1
          (φ₁ n) hφ₁ (J₁ n) K₁.some
        have h₂ := hrem h hh (chart x).1 hloc.1 (htime x hx).1 (chart x).2 hy (htime x hx).2.1
          (φ₂ n) hφ₂ (J₂ n) K₂.some
        let e := (graphTrialComplexShiftedSlowConjugated p ψ Qv h δ γ (Z n) ∘ chart -
          (fun x : CT ↦ g (θ x.1) • fₙ n x)) x
        have hxTime : (chart x).1 = x.1 := rfl
        have he₁ : ‖e.re‖ ≤ C * acousticScale h δ x.1 *
            (s (chart x) * ∑ k ∈ Finset.range 4, ‖iteratedFDeriv ℝ k (φ₁ n) (chart x)‖) := by
          simpa only [e, fₙ, Z, Function.comp_apply, Pi.sub_apply, Complex.sub_re,
            graphTrialComplexShiftedSlowConjugated, Complex.real_smul, Complex.mul_re,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← hxTime] using h₁
        have he₂ : ‖e.im‖ ≤ C * acousticScale h δ x.1 *
            (s (chart x) * ∑ k ∈ Finset.range 4, ‖iteratedFDeriv ℝ k (φ₂ n) (chart x)‖) := by
          simpa only [e, fₙ, Z, Function.comp_apply, Pi.sub_apply, Complex.sub_im,
            graphTrialComplexShiftedSlowConjugated, Complex.real_smul, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, ← hxTime] using h₂
        change ‖e‖ ≤ C * acousticScale h δ x.1 * ‖J n x‖
        apply ((Complex.norm_le_abs_re_add_abs_im e).trans (add_le_add he₁ he₂)).trans_eq
        rw [show J n x = _ from indicator_of_mem hx _,
          Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _)
            (Finset.sum_nonneg fun k _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _)))]
        simp only [Finset.sum_add_distrib]
        ring⟩) hCarrierRLp hCarrierLim
    have hCN : 0 ≤ C * h * (M * (D * N)) := by positivity
    have hN : 0 ≤ N := norm_nonneg _
    apply hpair.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hwB hCN)).trans _)
    change M * (D * N) * lpNorm A 2 volume + C * h * (M * (D * N)) * B ≤
      (1 + M) * D * (1 + C * B) * (lpNorm A 2 volume + h) * N
    calc
      _ = (M * (D * N)) * (lpNorm A 2 volume + C * B * h) := by ring
      _ ≤ ((1 + M) * (D * N)) * ((1 + C * B) * (lpNorm A 2 volume + h)) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (mul_nonneg hD hN)
        · nlinarith only [hh.le, mul_nonneg (mul_nonneg hC hB)
            (lpNorm_nonneg (f := A) (p := 2) (μ := volume))]
        · exact add_nonneg lpNorm_nonneg (mul_nonneg (mul_nonneg hC hB) hh.le)
        · positivity
      _ = _ := by ring

end

section FourierApproximation

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]

local notation "LX" => Lp ℂ 2 (volume : Measure X)
local notation "SX" => SchwartzMap X ℂ

private def schwartzRpowWeight (a : ℝ) : SX →L[ℂ] SX :=
  SchwartzMap.smulLeftCLM ℂ (fun x : X ↦ ((1 + ‖x‖ ^ 2) ^ a : ℝ))

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
private theorem schwartzRpowWeight_apply (a : ℝ) (f : SX) (x : X) :
    schwartzRpowWeight a f x = (1 + ‖x‖ ^ 2) ^ a • f x := by
  unfold schwartzRpowWeight
  rw [show (fun x : X ↦ (↑((1 + ‖x‖ ^ 2) ^ a : ℝ) : ℂ)) =
    (fun x : X ↦ RCLike.ofReal (K := ℂ) ((1 + ‖x‖ ^ 2) ^ a)) from rfl,
    SchwartzMap.smulLeftCLM_ofReal ℂ (Function.hasTemperateGrowth_one_add_norm_sq_rpow X a)]
  exact SchwartzMap.smulLeftCLM_apply_apply
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow X a) f x

private def schwartzSobolevFourier (k : ℕ) (f : SX) : LX :=
  (schwartzRpowWeight ((k : ℝ) / 2) (𝓕 f)).toLp 2 volume

private theorem schwartzSobolevFourier_ae (k : ℕ) (f : SX) :
    (schwartzSobolevFourier k f : X → ℂ) =ᵐ[volume]
      carrierWeightedFourier k (f.toLp 2 volume) := by
  filter_upwards [(schwartzRpowWeight ((k : ℝ) / 2) (𝓕 f)).coeFn_toLp two_ne_zero volume,
    (𝓕 f).coeFn_toLp two_ne_zero volume] with x hx hfx
  have hpow : japaneseBracket x ^ k = (1 + ‖x‖ ^ 2) ^ ((k : ℝ) / 2) := by
    rw [japaneseBracket, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast (by positivity)]
    congr 1
    ring
  rw [schwartzSobolevFourier, carrierWeightedFourier, SchwartzMap.toLp_fourier_eq, hx, hfx,
    schwartzRpowWeight_apply, hpow]

private theorem norm_sub_le_norm_weighted_fourier_sub (k : ℕ) {u v a b : LX}
    (ha : (a : X → ℂ) =ᵐ[volume] carrierWeightedFourier k u)
    (hb : (b : X → ℂ) =ᵐ[volume] carrierWeightedFourier k v) :
    ‖u - v‖ ≤ ‖a - b‖ := by
  rw [← Lp.norm_fourier_eq (u - v), Lp.norm_def, Lp.norm_def]
  apply ENNReal.toReal_mono (Lp.eLpNorm_ne_top _)
  apply eLpNorm_mono_ae (Lp.memLp _).aestronglyMeasurable
  rw [show 𝓕 (u - v) = (𝓕 u : LX) - 𝓕 v from (Lp.fourierTransformₗᵢ X ℂ).map_sub _ _]
  filter_upwards [ha, hb, Lp.coeFn_sub a b, Lp.coeFn_sub (𝓕 u) (𝓕 v)] with x hax hbx hab huv
  rw [hab, huv, Pi.sub_apply, Pi.sub_apply, hax, hbx]
  simp only [carrierWeightedFourier, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg (japaneseBracket_pos x).le _)]
  exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (one_le_japaneseBracket x))

/-- Smooth compact tests approximate the Sobolev Fourier graph at any natural order.
Inverse Fourier smoothing gives Schwartz approximants and Schwartz density then
gives compact support. Both L² errors are controlled by the same tolerance. -/
theorem exists_compact_schwartz_approximation_weighted_fourier (k : ℕ) (u : LX)
    (hu : MemLp (carrierWeightedFourier k u) 2 volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ f : SX, HasCompactSupport (f : X → ℂ) ∧
      ∃ hf : MemLp (carrierWeightedFourier k (f.toLp 2 volume)) 2 volume,
        ‖f.toLp 2 volume - u‖ < ε ∧ ‖hf.toLp _ - hu.toLp _‖ < ε := by
  let a := (k : ℝ) / 2
  have hcont : Continuous (schwartzSobolevFourier k : SX → LX) :=
    SchwartzMap.continuous_toLp.comp ((schwartzRpowWeight a).continuous.comp
      (SchwartzMap.fourierTransformCLM ℂ).continuous)
  have hdense : DenseRange (schwartzSobolevFourier k : SX → LX) := by
    apply (SchwartzMap.denseRange_toLpCLM
      (μ := (volume : Measure X)) (F := ℂ) (p := 2) (by norm_num)).mono
    rintro _ ⟨g, rfl⟩
    refine Exists.intro (𝓕⁻ (schwartzRpowWeight (-a) g)) (by
      unfold schwartzSobolevFourier
      rw [FourierInvPair.fourier_fourierInv_eq]
      have hcancel : schwartzRpowWeight a (schwartzRpowWeight (-a) g) = g := by
        ext x
        simp only [schwartzRpowWeight_apply, smul_smul]
        rw [← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero, one_smul]
      exact congrArg (fun f : SX ↦ f.toLp 2 volume) hcancel)
  have hc : Dense ((schwartzSobolevFourier k : SX → LX) ''
      {f : SX | HasCompactSupport (f : X → ℂ)}) :=
    hdense.dense_image hcont SchwartzMap.dense_hasCompactSupport
  obtain ⟨_, ⟨f, hfcomp, rfl⟩, hclose⟩ :=
    Metric.mem_closure_iff.mp (hc (hu.toLp _)) ε hε
  rw [dist_comm, dist_eq_norm] at hclose
  have hrep := schwartzSobolevFourier_ae k f
  have hf := (Lp.memLp (schwartzSobolevFourier k f)).ae_eq hrep
  have heq : hf.toLp _ = schwartzSobolevFourier k f :=
    Lp.ext (hf.coeFn_toLp.trans hrep.symm)
  exact ⟨f, hfcomp, hf,
    (norm_sub_le_norm_weighted_fourier_sub k hrep hu.coeFn_toLp).trans_lt hclose, heq.symm ▸ hclose⟩

/-- Compact smooth approximants can be chosen with a single Sobolev bound
arbitrarily close to the norm of the given Sobolev function. -/
theorem exists_compact_schwartz_sequence_weighted_fourier (k : ℕ) (u : LX)
    (hu : MemLp (carrierWeightedFourier k u) 2 volume) {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : ℕ → SX) (hf : ∀ n, MemLp (carrierWeightedFourier k ((f n).toLp 2 volume)) 2 volume),
      (∀ n, HasCompactSupport (f n : X → ℂ)) ∧
      (∀ n, ‖(hf n).toLp _‖ ≤ ‖hu.toLp _‖ + ε) ∧
      Tendsto (fun n ↦ (f n).toLp 2 volume) atTop (𝓝 u) ∧
      Tendsto (fun n ↦ (hf n).toLp _) atTop (𝓝 (hu.toLp _)) := by
  let d (n : ℕ) := ε * (1 / ((n : ℝ) + 1))
  have hd (n : ℕ) : 0 < d n := by dsimp [d]; positivity
  have hdn (n : ℕ) : d n ≤ ε := by
    exact mul_le_of_le_one_right hε.le
      ((div_le_one (by positivity)).2 (le_add_of_nonneg_left (Nat.cast_nonneg n)))
  have hdlim : Tendsto d atTop (𝓝 0) := by
    simpa only [d, mul_zero] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul ε
  choose f hfcomp hf hfu hfw using
    fun n : ℕ ↦ exists_compact_schwartz_approximation_weighted_fourier k u hu (hd n)
  have hbound (n : ℕ) : ‖(hf n).toLp _‖ ≤ ‖hu.toLp _‖ + ε := by
    calc
      ‖(hf n).toLp _‖ ≤ ‖(hf n).toLp _ - hu.toLp _‖ + ‖hu.toLp _‖ := norm_le_norm_sub_add _ _
      _ ≤ ‖hu.toLp _‖ + ε := by
        rw [add_comm ‖hu.toLp _‖ ε]
        exact add_le_add ((hfw n).le.trans (hdn n)) le_rfl
  use f, hf, hfcomp, hbound
  constructor
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdlim
      (fun _ ↦ norm_nonneg _) (fun n ↦ (hfu n).le)
  · apply tendsto_iff_norm_sub_tendsto_zero.mpr
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdlim
      (fun _ ↦ norm_nonneg _) (fun n ↦ (hfw n).le)

end FourierApproximation

end

end NLW
