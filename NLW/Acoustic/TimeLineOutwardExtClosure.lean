module

public import NLW.Acoustic.TimeLineOutwardExtTransport

import all NLW.Acoustic.TimeLineOutwardExtTorusJet
import NLW.Radial.WeakPairing
import Mathlib.MeasureTheory.Function.Holder

/-! # Weak passage from regularized solves to the directional solve

Theorem 3(ii), the limit of vanishing width of the averages (Section 5.6). Uniformly bounded
directional Dirichlet jets which satisfy the equation in the weak limit have a limit which solves
it, with the same bound. The coefficients only have to be continuous. No bound on the transverse
derivatives of the fields is used.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

namespace NLW

local notation "Q" => TubeJetIndex (Fin 4)
local notation "Circle₂" => AddCircle (2 * Real.pi) × AddCircle (2 * Real.pi)

local instance timeLineOutwardExtClosure_factPos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

attribute [local instance] timeLineOutwardExtMeasure_secondCountable

local notation "τ[" B "]" =>
  Measure.prod (volume : Measure Circle₂) (Measure.restrict (volume : Measure Space) B)

section Pairing

variable {ι : Type*} {l : Filter ι} {k : ℕ} {B : Set Space}

private theorem tendsto_entry_pairing {W : ι → TimeLineOutwardExtTorusJet k B}
    {X : TimeLineOutwardExtTorusJet k B}
    (hW : Tendsto (fun j ↦ toWeakSpace ℝ _ (W j)) l (𝓝 (toWeakSpace ℝ _ X)))
    (a : AcousticMultiIndex k) {f : Circle₂ × Space → ℝ} (hf : MemLp f 2 (τ[B])) :
    Tendsto (fun j ↦ ∫ p, W j a p * f p ∂τ[B]) l (𝓝 (∫ p, X a p * f p ∂τ[B])) := by
  have hpair (u : Lp ℝ 2 (τ[B])) : ⟪hf.toLp f, u⟫_ℝ = ∫ p, u p * f p ∂τ[B] := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with p hp
    simp only [hp, RCLike.inner_apply, conj_trivial]
  have h := tendsto_weakSpace_iff_inner.mp
    (tendsto_weakSpace_apply (PiLp.proj (𝕜 := ℝ) 2 _ a) hW) (hf.toLp f)
  simpa only [PiLp.proj_apply, hpair] using h

/-- Weak limits keep the weak directional derivatives, also for tests which
cross the spatial boundary. -/
private theorem hasPartialOn_of_tendsto_weak [IsFiniteMeasureOnCompacts (τ[B])] [l.NeBot]
    {W : ι → TimeLineOutwardExtTorusJet k B} {X : TimeLineOutwardExtTorusJet k B}
    (hW : Tendsto (fun j ↦ toWeakSpace ℝ _ (W j)) l (𝓝 (toWeakSpace ℝ _ X)))
    {v : ℝ × ℝ} {O : Set Space} {i : Fin 4} {a c : AcousticMultiIndex k}
    (h : ∀ j, HasTimeLineOutwardExtPartialOn v O i (W j a) (W j c)) :
    HasTimeLineOutwardExtPartialOn v O i (X a) (X c) := by
  intro ψ hψ hψc hψs
  have hd := continuous_timeLineOutwardExtPartial hψ v i
  have hdc : HasCompactSupport (timeLineOutwardExtPartial v i ψ) := by
    refine HasCompactSupport.intro
      ((isCompact_univ (X := Circle₂)).prod (hψc.isCompact.image continuous_snd)) fun p hp ↦ ?_
    have hp₂ : p.2 ∉ Prod.snd '' tsupport ψ := fun h' ↦ hp ⟨mem_univ _, h'⟩
    have ho : IsOpen (Prod.snd '' tsupport ψ)ᶜ :=
      (hψc.isCompact.image continuous_snd).isClosed.isOpen_compl
    have hcont : ContinuousAt
        (fun s : ℝ ↦ p.2 + s • (spacetimeBasisDirection i).2) 0 := by fun_prop
    have hz : (fun s ↦ ψ (timeLineOutwardExtShift v (spacetimeBasisDirection i) s p))
        =ᶠ[𝓝 0] fun _ ↦ 0 := by
      filter_upwards [hcont.eventually (ho.mem_nhds (by simpa using hp₂))] with s hs
      exact image_eq_zero_of_notMem_tsupport fun h' ↦ hs ⟨_, h', rfl⟩
    change deriv _ 0 = 0
    rw [hz.deriv_eq, deriv_const]
  have h₁ := tendsto_entry_pairing hW a (hd.memLp_of_hasCompactSupport hdc)
  have h₂ := (tendsto_entry_pairing hW c
    ((continuous_of_cover hψ).memLp_of_hasCompactSupport hψc)).neg
  exact tendsto_nhds_unique (h₁.congr fun j ↦ h j ψ hψ hψc hψs) h₂

end Pairing

/-- Theorem 3(ii), the limit of vanishing width of the averages: the directional solve follows from
approximate ones. For every directional source it is enough to have Dirichlet jets with the uniform
bound for which the equation holds in the weak `L²` limit. For the regularized operators of the
paper this is the convergence of the averages on fixed tests. -/
theorem timeLineOutwardExtTorusSolve_of_weak_approximation {v : ℝ × ℝ} {b C : ℝ}
    {c : Q → Circle₂ × Space → ℝ} (hc : ∀ q, Continuous (c q))
    (happrox : ∀ S : TimeLineOutwardExtTorusJet 40 (Metric.ball (0 : Space) b),
      (∀ (α β : AcousticMultiIndex 40) (i : Fin 4), α.IsSuccessor β i →
        HasTimeLineOutwardExtPartialOn v (Metric.ball (0 : Space) b) i (S α) (S β)) →
      ∃ W : ℕ → TimeLineOutwardExtTorusJet 41 (Metric.ball (0 : Space) b),
        (∀ j, IsTimeLineOutwardExtDirichletJet v (W j)) ∧ (∀ j, ‖W j‖ ≤ C * ‖S‖) ∧
        ∀ f : Circle₂ × Space → ℝ, MemLp f 2 (τ[Metric.ball (0 : Space) b]) →
          Tendsto (fun j ↦ ∫ p, (∑ q, c q p *
              W j (acousticTubeJetMultiIndex (by decide : 2 ≤ 41) q) p) * f p
                ∂τ[Metric.ball (0 : Space) b]) atTop
            (𝓝 (∫ p, S (AcousticMultiIndex.zero 40) p * f p ∂τ[Metric.ball (0 : Space) b]))) :
    TimeLineOutwardExtTorusSolve v b c C := by
  intro S hS
  let B : Set Space := Metric.ball 0 b
  let ix : Q → AcousticMultiIndex 41 := acousticTubeJetMultiIndex (by decide : 2 ≤ 41)
  obtain ⟨W, hW, hWn, hWeq⟩ := happrox S hS
  obtain ⟨l, X, hl, hla, hXn, hX⟩ := exists_weak_limit_of_eventually_norm_le
    (Eventually.of_forall hWn : ∀ᶠ j in atTop, ‖W j‖ ≤ C * ‖S‖)
  refine ⟨X, ⟨fun α β i h ↦ hasPartialOn_of_tendsto_weak hX fun j ↦ (hW j).1 α β i h,
    fun β i hi h ↦ hasPartialOn_of_tendsto_weak hX fun j ↦ (hW j).2 β i hi h⟩, ?_, hXn⟩
  -- the coefficients are bounded on the domain
  have hcb (q : Q) : MemLp (c q) ⊤ (τ[B]) := by
    obtain ⟨N, hN⟩ := ((isCompact_univ (X := Circle₂)).prod
      (isCompact_closedBall (0 : Space) b)).exists_bound_of_continuousOn (hc q).continuousOn
    refine memLp_top_of_bound (hc q).aestronglyMeasurable N ?_
    have hm : ∀ᵐ p ∂τ[B], p.2 ∈ B :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem Metric.isOpen_ball.measurableSet)
    filter_upwards [hm] with p hp
    exact hN p ⟨mem_univ _, Metric.ball_subset_closedBall hp⟩
  have hprod (Y : TimeLineOutwardExtTorusJet 41 B) (q : Q) :
      MemLp (fun p ↦ c q p * Y (ix q) p) 2 (τ[B]) :=
    (hcb q).mul (r := 2) (Lp.memLp (Y (ix q)))
  have hsum (Y : TimeLineOutwardExtTorusJet 41 B) :
      MemLp (fun p ↦ ∑ q, c q p * Y (ix q) p) 2 (τ[B]) :=
    memLp_finsetSum _ fun q _ ↦ hprod Y q
  have hsplit (Y : TimeLineOutwardExtTorusJet 41 B) {f : Circle₂ × Space → ℝ}
      (hf : MemLp f 2 (τ[B])) :
      (∫ p, (∑ q, c q p * Y (ix q) p) * f p ∂τ[B]) =
        ∑ q, ∫ p, Y (ix q) p * (c q p * f p) ∂τ[B] := by
    have hi (q : Q) : Integrable (fun p ↦ Y (ix q) p * (c q p * f p)) (τ[B]) := by
      have h := (hprod Y q).integrable_mul hf
      refine h.congr (Eventually.of_forall fun p ↦ ?_)
      change c q p * Y (ix q) p * f p = Y (ix q) p * (c q p * f p)
      ring
    rw [← integral_finsetSum _ fun q _ ↦ hi q]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    change (∑ q, c q p * Y (ix q) p) * f p = ∑ q, Y (ix q) p * (c q p * f p)
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  have hlim {f : Circle₂ × Space → ℝ} (hf : MemLp f 2 (τ[B])) :
      (∫ p, (∑ q, c q p * X (ix q) p) * f p ∂τ[B]) =
        ∫ p, S (AcousticMultiIndex.zero 40) p * f p ∂τ[B] := by
    refine tendsto_nhds_unique ?_ ((hWeq f hf).mono_left hla)
    change Tendsto (fun j ↦ ∫ p, (∑ q, c q p * W j (ix q) p) * f p ∂τ[B]) l _
    simp_rw [hsplit _ hf]
    exact tendsto_finsetSum _ fun q _ ↦
      tendsto_entry_pairing hX (ix q) ((hcb q).mul (r := 2) hf)
  -- a square integrable function orthogonal to itself vanishes
  let D : Circle₂ × Space → ℝ := fun p ↦
    (∑ q, c q p * X (ix q) p) - S (AcousticMultiIndex.zero 40) p
  have hD : MemLp D 2 (τ[B]) := (hsum X).sub (Lp.memLp _)
  have hi₁ : Integrable (fun p ↦ (∑ q, c q p * X (ix q) p) * D p) (τ[B]) :=
    (hsum X).integrable_mul hD
  have hi₂ : Integrable (fun p ↦ S (AcousticMultiIndex.zero 40) p * D p) (τ[B]) :=
    (Lp.memLp (S (AcousticMultiIndex.zero 40))).integrable_mul hD
  have hzero : (∫ p, D p * D p ∂τ[B]) = 0 := by
    have he : (fun p ↦ D p * D p) = fun p ↦ (∑ q, c q p * X (ix q) p) * D p -
        S (AcousticMultiIndex.zero 40) p * D p := by
      funext p
      exact sub_mul _ _ _
    rw [he, integral_sub hi₁ hi₂, hlim hD, sub_self]
  have hDD : Integrable (fun p ↦ D p * D p) (τ[B]) := hD.integrable_mul hD
  have h₀ := (integral_eq_zero_iff_of_nonneg (fun p ↦ mul_self_nonneg (D p)) hDD).mp hzero
  filter_upwards [h₀] with p hp
  exact sub_eq_zero.mp (mul_self_eq_zero.mp hp)

end NLW
