module

public import NLW.Angular.InwardPacketCollarJets
public import NLW.Angular.InwardSignHistory

import all NLW.Angular.InwardPacketCollarJets
import all NLW.Angular.InwardActualTrace
import NLW.Angular.InwardExteriorTiltJets
import NLW.Angular.InwardPacketExteriorSign
import NLW.Angular.Periodic
import NLW.Radial.AxisUnique
import NLW.Radial.Continuation
import NLW.Radial.Center
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Initial traces in the selected inward packet collar -/

public section

open Set Filter Metric
open scoped ContDiff Topology

namespace NLW

local notation "Plane" => ℝ × ℝ
local notation "Phase" => Plane × Plane
local notation "Chart" => ℝ × Phase

/-- A locally vanishing quadratic primitive contributes no angular jet to
the canceled trace. The slow, fast and radial contributions retain their
separate bounds after the normalization. -/
theorem norm_iteratedFDeriv_inward_exterior_canceled_trace_le
    {R U : Chart → ℝ} {Q : Phase → ℝ} {g : ℝ → ℝ}
    {ε Bf Bs Bb : ℝ} (hε : 0 < ε)
    (hR : ContDiff ℝ ∞ R) (hU : ContDiff ℝ ∞ U)
    (n : ℕ) (z : Phase) (N : ℕ)
    (hQ : Q =ᶠ[𝓝 z] 0)
    (hf : ‖iteratedFDeriv ℝ n (fun y : Phase => R (1, y) - U (1, y)) z‖ ≤ Bf * ε ^ 2)
    (hs : ‖iteratedFDeriv ℝ n (fun y : Phase => U (1, y) - 2 * deriv g 1) z‖ ≤ Bs * ε ^ 2)
    (hb : |2 * deriv g 1 - 1| ≤ Bb * ε ^ 2) :
    ‖iteratedFDeriv ℝ n (fun y : Phase =>
      (R (1, y) - (1 + ε * fderiv ℝ Q y (angularTime N, 0))) / ε ^ 2) z‖ ≤ Bf + Bs + Bb := by
  let F := fun y : Phase => R (1, y) - U (1, y)
  let S := fun y : Phase => U (1, y) - 2 * deriv g 1
  let b := 2 * deriv g 1 - 1
  have hFs : ContDiff ℝ ∞ F := (hR.sub hU).comp (contDiff_const.prodMk contDiff_id)
  have hSs : ContDiff ℝ ∞ S :=
    (hU.comp (contDiff_const.prodMk contDiff_id)).sub contDiff_const
  have hsum : ContDiff ℝ ∞ (fun y => F y + S y + b) :=
    (hFs.add hSs).add contDiff_const
  have he : (fun y : Phase =>
      (R (1, y) - (1 + ε * fderiv ℝ Q y (angularTime N, 0))) / ε ^ 2) =ᶠ[𝓝 z]
      (fun y => (ε ^ 2)⁻¹ * (F y + S y + b)) := by
    filter_upwards [hQ.fderiv (𝕜 := ℝ)] with y hy
    change fderiv ℝ Q y = fderiv ℝ (fun _ : Phase => (0 : ℝ)) y at hy
    rw [hy]
    rw [fderiv_fun_const]
    change (R (1, y) - (1 + ε * 0)) / ε ^ 2 = _
    dsimp only [F, S, b]
    ring
  rw [(he.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds, collar_norm_const_mul _ hsum,
    abs_of_nonneg (inv_nonneg.mpr (sq_nonneg ε)),
    fun_iteratedFDeriv_add ((hFs.add hSs).of_le (by simp)) contDiff_const,
    fun_iteratedFDeriv_add (hFs.of_le (by simp)) (hSs.of_le (by simp))]
  have hbj : ‖iteratedFDeriv ℝ n (fun _ : Phase => b) z‖ ≤ Bb * ε ^ 2 := by
    cases n with
    | zero => simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hb
    | succ n =>
      rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
      exact (abs_nonneg _).trans hb
  refine (mul_le_mul_of_nonneg_left
    ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hf hs)) hbj))
    (inv_nonneg.mpr (sq_nonneg ε))).trans_eq ?_
  field_simp [hε.ne']

/-- Subtracting the radial background from the scaled derivative of the
outer velocity splits the estimate into its slow and fast parts. -/
theorem norm_iteratedFDeriv_inward_exterior_scaled_radial_le
    {R U : Chart → ℝ} {g : ℝ → ℝ} {ε Bf Bs : ℝ}
    (hR : ContDiff ℝ ∞ R) (hU : ContDiff ℝ ∞ U) (hg : ContDiff ℝ ∞ g)
    (n : ℕ) (z : Chart)
    (hf : ‖iteratedFDeriv ℝ n (fun y : Chart =>
      fderiv ℝ (fun x => R x - U x) (1 + ε * y.1, y.2) (1, 0)) z‖ ≤ Bf)
    (hs : ‖iteratedFDeriv ℝ n (fun y : Chart =>
      fderiv ℝ U (1 + ε * y.1, y.2) (1, 0) - 2 * iteratedDeriv 2 g (1 + ε * y.1)) z‖ ≤ Bs) :
    ‖iteratedFDeriv ℝ n (fun y : Chart =>
      fderiv ℝ R (1 + ε * y.1, y.2) (1, 0) - 2 * iteratedDeriv 2 g (1 + ε * y.1)) z‖ ≤ Bf + Bs := by
  let T := fun y : Chart => (1 + ε * y.1, y.2)
  let F := fun y : Chart => fderiv ℝ (fun x => R x - U x) (T y) (1, 0)
  let S := fun y : Chart => fderiv ℝ U (T y) (1, 0) - 2 * iteratedDeriv 2 g (T y).1
  have hT : ContDiff ℝ ∞ T :=
    (contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd
  have hFs : ContDiff ℝ ∞ F := (contDiff_inwardTraceDirectional (hR.sub hU) _).comp hT
  have hg₂ : ContDiff ℝ ∞ (iteratedDeriv 2 g) := by
    simp only [iteratedDeriv_succ, iteratedDeriv_zero]
    exact (((hg.of_le (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)).deriv').of_le
      (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)).deriv'
  have hSs : ContDiff ℝ ∞ S :=
    ((contDiff_inwardTraceDirectional hU _).comp hT).sub
      (contDiff_const.mul (hg₂.comp (contDiff_fst.comp hT)))
  have he : (fun y : Chart =>
      fderiv ℝ R (1 + ε * y.1, y.2) (1, 0) - 2 * iteratedDeriv 2 g (1 + ε * y.1)) =
      fun y => F y + S y := by
    funext y
    dsimp only [F, S, T]
    rw [fderiv_fun_sub (hR.differentiable (by simp) _) (hU.differentiable (by simp) _)]
    change _ = (fderiv ℝ R (1 + ε * y.1, y.2) (1, 0) -
      fderiv ℝ U (1 + ε * y.1, y.2) (1, 0)) +
      (fderiv ℝ U (1 + ε * y.1, y.2) (1, 0) - 2 * iteratedDeriv 2 g (1 + ε * y.1))
    ring
  rw [he, fun_iteratedFDeriv_add (hFs.of_le (by simp)) (hSs.of_le (by simp))]
  exact (norm_add_le _ _).trans (add_le_add hf hs)

/-- The incident quadratic primitive has a zero germ wherever the chart lies
in the packet exterior. -/
theorem InwardPacketData.eventually_incident_quadratic_eq_zero
    {N Λ : ℕ} {aStar J D d : ℝ} (P : InwardPacketData N Λ aStar J D d)
    (k : Fin P.count) (z : Phase) (hz : z.2 ∈ frameChartDisk J)
    (hfar : ∀ i q, q ∈ P.packets i →
      (d / 10 + 1) / J ≤ dist (frameChartDirection (P.centers k) J z.2) q) :
    (fun y : Phase => angularPotential N (incidentAmplitude N Λ (P.envelope k) y.2) y.1)
      =ᶠ[𝓝 z] 0 := by
  have hJ := zero_lt_one.trans_le P.radius_ge_one
  have hnot : z.2 ∉ tsupport (P.envelope k) := by
    intro hmem
    have h := P.one_le_dist_frameChart_of_packet_exterior _ hfar k hmem
    rw [smul_frameChartDirection hJ _ hz, dist_self] at h
    exact (not_le_of_gt zero_lt_one) h
  have hp : ContinuousAt (Prod.snd : Phase → Plane) z := continuous_snd.continuousAt
  have he : ∀ᶠ x in 𝓝 z.2, x ∉ tsupport (P.envelope k) :=
    isClosed_closure.isOpen_compl.mem_nhds hnot
  filter_upwards [hp.eventually he] with y hy
  have hy' : P.envelope k y.2 = 0 := by
    by_contra hn
    exact hy (subset_closure (Function.mem_support.mpr hn))
  simp only [incidentAmplitude, hy', mul_zero, zero_div, angularPotential, zero_mul, Finset.sum_const_zero, Pi.zero_apply]

private theorem exists_uniform_lower_order_jet_bound {ι X : Type*}
    {P : ℕ → ι → X → Prop} {F : ℕ → ι → X → ℝ}
    (h : ∀ n, ∃ C ≥ 0, ∀ i x, P n i x → F n i x ≤ C)
    (hmono : ∀ i x j n, j ≤ n → P n i x → P j i x) :
    ∀ n, ∃ C ≥ 0, ∀ i x, P n i x → ∀ j ≤ n, F j i x ≤ C := by
  classical
  choose B hB hb using h
  intro n
  refine ⟨∑ j ∈ Finset.range (n + 1), B j, Finset.sum_nonneg (fun j _ => hB j), ?_⟩
  intro i x hx j hj
  exact (hb j i x (hmono i x j n hj hx)).trans (Finset.single_le_sum
    (fun k _ => hB k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))

/-- The corrector for the tapered packet follows from its core and exterior
collar bounds. Both estimates use the same outer velocity and the primitive
before multiplication by the inner spatial taper. -/
theorem exists_uniform_inward_packet_initial_corrector_of_collar
    {ι : Type*} {aStar : ℝ} {N Λ : ℕ} (A : IncidentLabels N Λ) (hN : 0 < N)
    {J D d ε c : ι → ℝ} (P : ∀ i, InwardPacketData N Λ aStar (J i) (D i) (d i))
    (k : ∀ i, Fin (P i).count) (g : ι → ℝ → ℝ) (V : ι → Plane × ℝ × Space → ℝ)
    (Q₀ : ι → Phase → ℝ)
    (hD : ∀ i, 1 ≤ D i) (hdD : ∀ i, d i ≤ D i) (hDJ : ∀ i, 8 * D i < J i)
    (hε : ∀ i, 0 < ε i) (hε₁ : ∀ i, ε i ≤ 1)
    (hg : ∀ i, ContDiff ℝ ∞ (g i)) (hV : ∀ i, ContDiff ℝ ∞ (V i))
    (hQ₀ : ∀ i, ContDiff ℝ ∞ (Q₀ i))
    (hQ₀p : ∀ i, InwardPhasePeriodic (Q₀ i))
    (hQ₀m : ∀ i y, angularMean (fun θ => Q₀ i (θ, y)) = 0)
    (hV₁ : ∀ i t x θ₂, Function.Periodic (fun θ₁ => V i ((θ₁, θ₂), t, x)) (2 * Real.pi))
    (hV₂ : ∀ i t x θ₁, Function.Periodic (fun θ₂ => V i ((θ₁, θ₂), t, x)) (2 * Real.pi))
    (hc : ∃ C ≥ 0, ∀ i, |c i| ≤ C)
    (hbg₀ : ∃ C ≥ 0, ∀ i, |2 * deriv (g i) 1 - 1| ≤ C * ε i ^ 2)
    (hbg₁ : ∀ n, ∃ C ≥ 0, ∀ i r, |r| ≤ 1 →
      |iteratedDeriv n (fun t => 2 * iteratedDeriv 2 (g i) (1 + ε i * t)) r| ≤ C) :
    let ρ := fun i => (Λ : ℝ) / (A.P : ℝ) / ε i
    let Q := fun i => inwardPacketInitialQuadratic (D i) (Q₀ i)
    let R := fun i => inwardPacketInitialVelocity ((P i).centers (k i)) (J i) (D i) (ρ i) (g i) (V i)
    let R₀ := fun i => inwardPacketInitialVelocity ((P i).centers (k i)) (J i) (2 * D i) (ρ i) (g i) (V i)
    let W := fun i (y : Phase) => (R₀ i (1, y) - (1 + ε i *
      fderiv ℝ (Q₀ i) y (angularTime N, 0))) / ε i ^ 2
    let T := fun i (y : Chart) => fderiv ℝ (R₀ i) (1 + ε i * y.1, y.2) (1, 0) -
      2 * iteratedDeriv 2 (g i) (1 + ε i * y.1)
    (∀ n, ∃ C ≥ 1, ∀ i z, ∀ j ≤ n, ‖iteratedFDeriv ℝ j (Q i) z‖ ≤ C) →
    (∀ i z, ε i * |Q i z + c i| ≤ 1) →
    ∀ {b : ℝ}, 0 < b → (∀ i r, |r| ≤ 1 → ∀ z, b ≤ R i (1 + ε i * r, z)) →
    (∀ n, ∃ C ≥ 0, ∀ i z, frameChartPlanarNorm z.2 ≤ 4 * D i →
      dist (frameChartDirection ((P i).centers (k i)) (J i) z.2) ((P i).centers (k i)) <
        3 * D i / J i → ‖iteratedFDeriv ℝ n (W i) z‖ ≤ C) →
    (∀ n, ∃ C ≥ 0, ∀ i (z : Chart), |z.1| ≤ 1 → frameChartPlanarNorm z.2.2 ≤ 4 * D i →
      dist (frameChartDirection ((P i).centers (k i)) (J i) z.2.2) ((P i).centers (k i)) <
        3 * D i / J i → ‖iteratedFDeriv ℝ n (T i) z‖ ≤ C) →
    (∀ n, ∃ C ≥ 0, ∀ i (z : Chart), |z.1| ≤ 1 → frameChartPlanarNorm z.2.2 ≤ 4 * D i →
      (∀ j q, q ∈ (P i).packets j → (d i / 10 + 1) / J i ≤
        dist (frameChartDirection ((P i).centers (k i)) (J i) z.2.2) q) →
      ‖iteratedFDeriv ℝ n (W i) z.2‖ ≤ C ∧ ‖iteratedFDeriv ℝ n (T i) z‖ ≤ C) →
    let H := fun i => inwardInitialCorrector (ε i) (c i) N Λ (R i) (Q i)
    (∀ i, ContDiff ℝ ∞ (H i) ∧ InwardPhasePeriodic (H i) ∧ ∀ y,
      angularMean (fun θ => H i (θ, y)) = 0 ∧
      ∀ θ, HasDerivAt (fun t : ℝ => H i (θ + t • angularTime N, y))
        (inwardQuadraticNormalizedTilt (ε i) (c i) (10 * N) Λ
          (fun p => R i (p.1, (p.2.2, p.2.1))) (fun p => Q i (p.2, p.1)) (y, θ) -
          angularMean (fun α => inwardQuadraticNormalizedTilt (ε i) (c i) (10 * N) Λ
            (fun p => R i (p.1, (p.2.2, p.2.1))) (fun p => Q i (p.2, p.1)) (y, α))) 0) ∧
    ∀ n, ∃ C ≥ 0, ∀ i z, ‖iteratedFDeriv ℝ n (H i) z‖ ≤ C := by
  classical
  intro ρ Q R R₀ W T hQj hfit b hb hmargin hcore₀ hcore₁ hext H
  have hJ₄ i : 4 * D i < J i := by linarith only [hD i, hDJ i]
  have hR i : ContDiff ℝ ∞ (R i) := contDiff_inwardPacketInitialVelocity
    (zero_lt_one.trans_le (hD i)) (hJ₄ i) _ _ (hg i) (hV i)
  have hQ i : ContDiff ℝ ∞ (Q i) := contDiff_inwardPacketInitialQuadratic (D i) (hQ₀ i)
  have hQp i : InwardPhasePeriodic (Q i) :=
    (inwardPacketInitialQuadratic_periodic_mean (D i) (hQ₀p i) (hQ₀m i)).1
  have hRp i := inwardPacketInitialVelocity_periodic ((P i).centers (k i))
    (zero_lt_one.trans_le (hD i)) (hJ₄ i) (ρ i) (hg i) (hV i) (hV₁ i) (hV₂ i)
  obtain ⟨Cb, hCb, hback₀⟩ := hbg₀
  have hback i : |(2 * deriv (g i) 1 - 1) / ε i ^ 2| ≤ Cb := by
    rw [abs_div, abs_of_nonneg (sq_nonneg (ε i))]
    exact (div_le_iff₀ (pow_pos (hε i) _)).2 (hback₀ i)
  choose Cc hc' hc₀ using hcore₀
  choose Ce he' he₀ using hext
  choose Dc hd' hc₁ using hcore₁
  have htaper n := exists_norm_iteratedFDeriv_inwardSpatialTaper_le n
  apply exists_uniform_inward_packet_initial_corrector ε c hN R Q hε hε₁ hR hQ hQp hRp
    hc hQj hfit hb hmargin
  · have hexact : ∀ n, ∃ C ≥ 0, ∀ i z, True → ‖iteratedFDeriv ℝ n (fun y =>
        (R i (1, y) - (1 + ε i * fderiv ℝ (Q i) y (angularTime N, 0))) / ε i ^ 2) z‖ ≤ C := by
      intro n
      obtain ⟨B, hB, hτ⟩ := htaper n
      refine ⟨Cb + ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * B * (max (Cc (n - j)) (Ce (n - j)) + Cb), ?_, ?_⟩
      · exact add_nonneg hCb (Finset.sum_nonneg fun j _ =>
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hB)
            (add_nonneg ((hc' _).trans (le_max_left _ _)) hCb))
      intro i z _
      refine (InwardSequenceStage.norm_iteratedFDeriv_inward_packet_canceled_trace_le
        (P i) A (k i) (hD i) (hdD i) (hDJ i) (hε i) (hg i) (hV i) (hQ₀ i)
        n z hB hCb Cc Ce hc' (hback i) (fun j hj => hτ (zero_lt_one.trans_le (hD i)) j hj z.2)
        (fun hz hx j _ => hc₀ j i z hz hx) (fun hz hx j _ => (he₀ j i (0, z) (by simp) hz hx).1)).trans ?_
      apply add_le_add_right
      apply Finset.sum_le_sum
      intro j _
      have hh := pow_le_one₀ (inv_nonneg.mpr (zero_le_one.trans (hD i))) (inv_le_one_of_one_le₀ (hD i)) (n := j)
      have hj := mul_le_of_le_one_right hB hh
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj (by positivity))
        (add_nonneg ((hc' _).trans (le_max_left _ _)) hCb)).trans_eq (by ring)
    intro n
    obtain ⟨C, hC, h⟩ := exists_uniform_lower_order_jet_bound hexact (fun _ _ _ _ _ h => h) n
    exact ⟨C, hC, fun i z => h i z trivial⟩
  · have hrad : ∀ n, ∃ C ≥ 0, ∀ i (z : Chart), |z.1| ≤ 1 →
        ∀ j ≤ n, ‖iteratedFDeriv ℝ j (fun y : Chart =>
          fderiv ℝ (R i) (1 + ε i * y.1, y.2) (1, 0)) z‖ ≤ C := by
      apply exists_uniform_lower_order_jet_bound (P := fun _ _ (z : Chart) => |z.1| ≤ 1)
        _ (fun _ _ _ _ _ h => h)
      intro n
      obtain ⟨B, hB, hτ⟩ := htaper n
      obtain ⟨C, hC, hback'⟩ := hbg₁ n
      refine ⟨C + ∑ j ∈ Finset.range (n + 1),
        (n.choose j : ℝ) * B * max (Dc (n - j)) (Ce (n - j)), ?_, ?_⟩
      · exact add_nonneg hC (Finset.sum_nonneg fun j _ =>
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hB) ((hd' _).trans (le_max_left _ _)))
      intro i z hz
      refine (InwardSequenceStage.norm_iteratedFDeriv_inward_packet_scaled_radial_le
        (P i) A (k i) (hD i) (hdD i) (hDJ i) (hg i) (hV i) n z hB Dc Ce hd'
        (hback' i z.1 hz) (fun j hj => hτ (zero_lt_one.trans_le (hD i)) j hj z.2.2)
        (fun hx hcx j _ => hc₁ j i z hz hx hcx) (fun hx he j _ => (he₀ j i z hz hx he).2)).trans ?_
      apply add_le_add_right
      apply Finset.sum_le_sum
      intro j _
      have hh := pow_le_one₀ (inv_nonneg.mpr (zero_le_one.trans (hD i))) (inv_le_one_of_one_le₀ (hD i)) (n := j)
      have hj := mul_le_of_le_one_right hB hh
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj (by positivity))
        ((hd' _).trans (le_max_left _ _))).trans_eq (by ring)
    intro n
    obtain ⟨C, hC, hjet⟩ := hrad n
    exact ⟨C, hC, fun i r hr z => hjet i (r, z) hr⟩

namespace InwardSequenceStage

open SlowProfile

local notation "baseTime" => (fun e : ℝ => 1 - e ^ (1 / 8 : ℝ))

/-- The retained slow potential gives an order-two correction to the radial
velocity throughout the collar below the radial taper. -/
theorem norm_iteratedFDeriv_inward_collar_slow_sub_background_le
    {a aStar J D d ε K C : ℝ} {N Λ : ℕ}
    (P : InwardPacketData N Λ aStar J D d)
    (S : InwardSequenceStage a (fun _ : Unit => P.count)) (r : ℕ) (k : Fin P.count)
    {g Gb : ℝ → ℝ} {U : Chart → ℝ} (ρ : ℝ)
    (hg : ContDiff ℝ ∞ g) (hGb : ContDiffOn ℝ ∞ Gb (Ici a)) (hU : ContDiff ℝ ∞ U)
    (hgb : EqOn g Gb (Ici a)) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hrep : EqOn U (fun y : Chart =>
      inwardGraphRadial a (inwardTaperedGraph K Gb (S.physicalSlow P r ε))
        (y.1, frameChart (P.centers k) J y.2.2, y.2.1 - ρ • y.2.2))
      (Ici a ×ˢ {y : Phase | frameChartPlanarNorm y.2 < 5 * D}))
    (n : ℕ) (z : Chart) (ht : a ≤ z.1) (htK : z.1 / K < 1 / 4)
    (hz : frameChartPlanarNorm z.2.2 < 5 * D)
    (hcoeff : ∀ i j : ℕ, i + j = n → ∀ m ≤ r,
      let G := inwardChartSlowPotential (P.centers k) J P.chart_pos P.chart_lt
        (fun q => ((S.slow () m).value q : ℂ))
      ε ^ (m + 2) * ‖iteratedFDeriv ℝ i (fun x => iteratedDerivWithin (j + 1)
        (fun t => G (t, x)) (Ici a) z.1) z.2.2‖ ≤ C * ε ^ 2) :
    ‖iteratedFDeriv ℝ n (fun y : Chart => U y - 2 * deriv g y.1) z‖ ≤
      (2 : ℝ) ^ n * (2 * ((r + 1 : ℕ) : ℝ) * C * ε ^ 2) := by
  let E : Chart ≃ₗᵢ[ℝ] Chart :=
    ⟨(LinearEquiv.refl ℝ ℝ).prodCongr (LinearEquiv.prodComm ℝ Plane Plane),
      fun y => by change max ‖y.1‖ (max ‖y.2.2‖ ‖y.2.1‖) = _; rw [max_comm ‖y.2.2‖ ‖y.2.1‖]; rfl⟩
  let W := fun y : Chart => U (E y) - 2 * deriv g y.1
  let H := fun y : ℝ × InwardTraceParameters =>
    ∑ m ∈ Finset.range (r + 1), ε ^ (m + 2) *
      (inwardChartSlowPotential (P.centers k) J P.chart_pos P.chart_lt
        (fun q => ((S.slow () m).value q : ℂ)) (y.1, y.2.1)).re
  let s : Set (ℝ × InwardTraceParameters) := Ici a ×ˢ univ
  let x := E z
  have hx : x ∈ s := ⟨ht, mem_univ _⟩
  have hs : UniqueDiffOn ℝ s := (uniqueDiffOn_Ici a).prod uniqueDiffOn_univ
  have hW : ContDiff ℝ ∞ W := (hU.comp E.contDiff).sub
    (contDiff_const.mul (((hg.of_le (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)).deriv').comp contDiff_fst))
  have hH : ContDiffOn ℝ ∞ H s := by
    apply ContDiffOn.sum
    intro m _
    refine contDiffOn_const.mul (Complex.reCLM.contDiff.comp_contDiffOn ?_)
    exact (contDiffOn_inwardChartSlowPotential (P.centers k) P.chart_pos P.chart_lt
      P.chart_inside (Complex.ofRealCLM.contDiff.comp_contDiffOn (S.slow () m).smooth)).comp
      (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffOn
      (fun _ hw => ⟨hw.1, mem_univ _⟩)
  have hpoint (y : ℝ × InwardTraceParameters) (hy : y ∈ s)
      (hyD : frameChartPlanarNorm y.2.1 < 5 * D) (hyK : y.1 / K < 1 / 4) :
      W y = inwardGraphRadial a H y := by
    let p := P.centers k
    let f := frameChart p J y.2.1
    let b := y.2.2 - ρ • y.2.1
    have hJ := zero_lt_one.trans_le P.radius_ge_one
    have hyJ : y.2.1 ∈ frameChartDisk J := hyD.trans (P.chart_lt.trans P.chart_inside)
    let v := frameChartDirection p J y.2.1
    have hv : J • (v : Space) = f := smul_frameChartDirection hJ _ hyJ
    have hinv : J⁻¹ • f = (v : Space) := by rw [← hv, inv_smul_smul₀ hJ.ne']
    have hslow := S.contDiffOn_physicalSlow P r ε
    have hrad : derivWithin Gb (Ici a) y.1 = deriv g y.1 := by
      rw [← derivWithin_congr hgb (hgb hy.1),
        (hg.differentiable (by simp) _).derivWithin (uniqueDiffOn_Ici a _ hy.1)]
    have hcut' : deriv inwardRadialCutoff (y.1 / K) = 0 := by
      have he : inwardRadialCutoff =ᶠ[𝓝 (y.1 / K)] (fun _ => 1) := by
        filter_upwards [Iio_mem_nhds hyK] with t ht
        exact inwardRadialCutoff_eq_one ht.le
      rw [he.deriv_eq, deriv_const]
    have he : (fun t => S.physicalSlow P r ε (t, f, b)) = fun t => H (t, y.2) := by
      funext t
      unfold physicalSlow
      change _ = ∑ m ∈ Finset.range (r + 1), ε ^ (m + 2) * _
      apply Finset.sum_congr rfl
      intro m _
      rw [inwardChartSlowPotential]
      have hcut : inwardPlanarBump P.chart_pos P.chart_lt !₂[y.2.1.1, y.2.1.2] = 1 :=
        (inwardPlanarBump P.chart_pos P.chart_lt).one_of_mem_closedBall
          (by simpa only [Metric.mem_closedBall, dist_zero_right, inwardPlanarBump] using hyD.le)
      change ε ^ (m + 2) * sphereJointNormalExtension _ (t, J⁻¹ • f) = _
      rw [hcut, Complex.ofReal_one, one_mul, Complex.ofReal_re]
      change _ = ε ^ (m + 2) * (S.slow () m).value (t, J⁻¹ • f)
      rw [hinv, sphereJointNormalExtension_coe]
    change U (E y) - 2 * deriv g y.1 = _
    rw [hrep (show E y ∈ (Ici a ×ˢ {z : Phase | frameChartPlanarNorm z.2 < 5 * D}) from ⟨hy.1, hyD⟩)]
    change inwardGraphRadial a (inwardTaperedGraph K Gb (S.physicalSlow P r ε))
      (y.1, f, b) - 2 * deriv g y.1 = _
    rw [inwardGraphRadial_tapered hGb hslow hy.1, hrad,
      inwardRadialCutoff_eq_one hyK.le, hcut', zero_div, mul_zero, zero_mul, add_zero, one_mul,
      add_sub_cancel_left, inwardGraphRadial_eq_derivWithin hslow hy.1,
      inwardGraphRadial_eq_derivWithin hH hy.1, he]
  have hloc : W =ᶠ[𝓝[s] x] inwardGraphRadial a H := by
    have hd : Continuous (fun y : ℝ × InwardTraceParameters => frameChartPlanarNorm y.2.1) :=
      collar_continuous_planarNorm.comp (continuous_fst.comp continuous_snd)
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (hd.continuousAt.eventually_lt continuousAt_const hz),
      mem_nhdsWithin_of_mem_nhds ((continuous_fst.div_const K).continuousAt.eventually_lt
        continuousAt_const htK)] with y hy hD hK
    exact hpoint y hy hD hK
  have hmain : ‖iteratedFDerivWithin ℝ n W s x‖ ≤
      (2 : ℝ) ^ n * (2 * ((r + 1 : ℕ) : ℝ) * C * ε ^ 2) := by
    apply norm_iteratedFDerivWithin_slab_le_of_mixed isOpen_univ ht (mem_univ x.2)
      n hW.contDiffOn (by positivity)
    intro j i hij
    apply norm_iteratedFDeriv_inward_actual_trace_slice_le hW.contDiffOn ht x.2 i j (by positivity)
    intro w hw
    change |iteratedFDerivWithin ℝ (i + j) W s x
      (Fin.append (fun l => (0, w l)) (fun _ : Fin j => (1, 0)))| ≤ _
    rw [hloc.iteratedFDerivWithin_eq (hpoint x hx hz htK) (i + j)]
    exact abs_chartSlow_velocity_jet_le P S r k i j (z := x) ht w hw
      (hcoeff i j (by omega)) hε
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hs (hW.contDiffAt.of_le (by simp)) hx] at hmain
  change ‖iteratedFDeriv ℝ n (W ∘ E) z‖ ≤ _
  rw [E.norm_iteratedFDeriv_comp_right]
  exact hmain

/-- A physical exterior jet bound descends to the radius-one slice of the
actual outer blend after subtraction of the slow representative. -/
theorem exists_norm_iteratedFDeriv_inward_packet_exterior_fast_trace_le
    {N Λ : ℕ} (A : IncidentLabels N Λ) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {a aStar J D d ε K q B : ℝ}
      (P : InwardPacketData N Λ aStar J D d)
      (S : InwardSequenceStage a (fun _ : Unit => P.count)) (r : ℕ) (k : Fin P.count),
      0 < D → 8 * D < J → 0 < ε → ε ≤ 1 → a ≤ 1 →
      ∀ {Gb g : ℝ → ℝ} {V : Plane × ℝ × Space → ℝ} {U : Chart → ℝ},
        ContDiffOn ℝ ∞ Gb (Ici a) → ContDiff ℝ ∞ g → ContDiff ℝ ∞ V → ContDiff ℝ ∞ U →
        EqOn V (fun z => S.physicalPotential P A r ε K Gb (z.2.1, J • z.2.2, z.1))
          (univ ×ˢ (Ici a ×ˢ univ)) →
        (∀ k j, j ≤ r + 2 → RapidProfile a univ (S.fast () k j).representative) →
        ∀ z : Phase, frameChartPlanarNorm z.2 ≤ 4 * D →
        let ρ := (Λ : ℝ) / (A.P : ℝ) / ε
        let Rslow := inwardGraphRadial a (inwardTaperedGraph K Gb (S.physicalSlow P r ε))
        let F := fun y => S.physicalVelocity P A r ε K Gb y - Rslow y
        EqOn U (fun y : Chart => Rslow
          (y.1, frameChart (P.centers k) J y.2.2, y.2.1 - ρ • y.2.2))
          (Ici a ×ˢ {y : Phase | frameChartPlanarNorm y.2 < 5 * D}) →
        (∀ j ≤ n, ‖iteratedFDerivWithin ℝ j F (inwardSphereDomain a)
          (1, frameChart (P.centers k) J z.2, z.1 - ρ • z.2)‖ ≤ B * ε ^ (q + (n : ℕ))) →
        ‖iteratedFDeriv ℝ n (fun y : Phase =>
          inwardPacketInitialVelocity (P.centers k) J (2 * D) ρ g V (1, y) - U (1, y)) z‖ ≤
            C * B * ε ^ q := by
  classical
  choose C hC hchart using fun j : ℕ =>
    exists_norm_iteratedFDeriv_inward_packet_velocity_chart_le (j + 1) (Nat.succ_pos j)
      ((Λ : ℝ) / (A.P : ℝ))
  let A₀ := 1 + ∑ j ∈ Finset.range n, C j
  have hA₀ : 1 ≤ A₀ := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hC j)
  refine ⟨(n.factorial : ℝ) * A₀ ^ n, by positivity, ?_⟩
  intro a aStar J D d ε K q B P S r k hD hDJ hε hε₁ ha Gb g V U hGb hg hV hU hext hfast z hz
    ρ Rslow F hrep hjet
  let O : Set Phase := {y | frameChartPlanarNorm y.2 < 5 * D}
  let T := fun y : Chart => (y.1, frameChart (P.centers k) J y.2.2, y.2.1 - ρ • y.2.2)
  let I := ContinuousLinearMap.inr ℝ ℝ Phase
  let G := fun y : Phase => T ((1, 0) + I y)
  let W := fun y : Phase => inwardPacketInitialVelocity (P.centers k) J (2 * D) ρ g V (1, y) - U (1, y)
  have hO : IsOpen O := isOpen_lt (collar_continuous_planarNorm.comp continuous_snd) continuous_const
  have hzO : z ∈ O := hz.trans_lt (by linarith only [hD])
  have hW : ContDiff ℝ ∞ W := ((contDiff_inwardPacketInitialVelocity
    (show 0 < 2 * D by positivity) (by linarith only [hDJ]) _ _ hg hV).sub hU).comp
      (contDiff_const.prodMk contDiff_id)
  have hT (y : Chart) (hy : frameChartPlanarNorm y.2.2 < 5 * D) :
      ContDiffAt ℝ ∞ T y := by
    have hmem : y.2.2 ∈ frameChartDisk J := hy.trans (by linarith only [hDJ, hD])
    have hf : ContDiffAt ℝ ∞ (frameChart (P.centers k) J) y.2.2 :=
      contDiffAt_frameChart (P.centers k) hmem
    have hpr : ContDiffAt ℝ ∞ (fun x : Chart => x.2.2) y := contDiff_snd.snd.contDiffAt
    have hcomp : ContDiffAt ℝ ∞ (fun x : Chart => frameChart (P.centers k) J x.2.2) y := by
      change ContDiffAt ℝ ∞ (frameChart (P.centers k) J ∘ fun x : Chart => x.2.2) y
      exact hf.comp y hpr
    exact contDiff_fst.contDiffAt.prodMk
      (hcomp.prodMk ((contDiff_snd.fst.sub (contDiff_snd.snd.const_smul ρ)).contDiffAt))
  have hG : ContDiffOn ℝ ∞ G O := by
    intro y hy
    have he : (1, 0) + I y = (1, y) := by simp [I]
    have hTy : ContDiffAt ℝ ∞ T ((1, 0) + I y) := by rw [he]; exact hT (1, y) hy
    exact (hTy.comp y (contDiff_const.add I.contDiff).contDiffAt).contDiffWithinAt
  have hS : ContDiffOn ℝ ∞ Rslow (inwardSphereDomain a) := by
    have h := contDiffOn_inwardTaperedGraph (K := K) hGb (S.contDiffOn_physicalSlow P r ε)
    exact contDiffOn_const.mul ((h.fderivWithin (uniqueDiffOn_inwardSphereDomain a) (m := ∞)
      (by simp)).clm_apply contDiffOn_const)
  have hF := (S.contDiffOn_physicalVelocity P A r ε K hGb hfast).sub hS
  have hmap : MapsTo G O (inwardSphereDomain a) := by
    intro y _
    change (G y).1 ∈ Ici a ∧ (G y).2 ∈ univ
    have he : (1, 0) + I y = (1, y) := by simp [I]
    simp only [G, he, T]
    exact ⟨ha, mem_univ _⟩
  have heq : EqOn W (F ∘ G) O := by
    intro y hy
    have hY : (1, y) ∈ (Ici a ×ˢ {y : Phase | frameChartPlanarNorm y.2 < 5 * D}) := ⟨ha, hy⟩
    have hh := inwardPacketInitialVelocity_outer_eq_physicalVelocity P A S r k hD hDJ
      hGb hg hV hext hfast (z := (1, y)) ha (show frameChartPlanarNorm y.2 < 5 * D from hy).le
    change inwardPacketInitialVelocity (P.centers k) J (2 * D) ρ g V (1, y) - U (1, y) =
      F (T ((1, 0) + I y))
    rw [show (1, 0) + I y = (1, y) by simp [I], hh, hrep hY]
  have hgval : G z = (1, frameChart (P.centers k) J z.2, z.1 - ρ • z.2) := by simp [G, T, I]
  rw [← iteratedFDerivWithin_of_isOpen _ hO hzO, iteratedFDerivWithin_congr heq hzO]
  have hBε : 1 ≤ A₀ * ε⁻¹ :=
    one_le_mul_of_one_le_of_one_le hA₀ ((one_le_inv₀ hε).2 hε₁)
  have hcc := norm_iteratedFDerivWithin_comp_le (n := n) hF hG (by simp)
    (uniqueDiffOn_inwardSphereDomain a) hO.uniqueDiffOn hmap hzO
    (fun j hj => by rw [hgval]; exact hjet j hj) (D := A₀ * ε⁻¹) (fun j hj hj₀ => by
      rw [iteratedFDerivWithin_of_isOpen _ hO hzO]
      obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
      let T' := fun x : Chart => T ((1, 0) + x)
      let U' : Set Chart := {x | frameChartPlanarNorm x.2.2 < 5 * D}
      have ho : IsOpen U' :=
        isOpen_lt (collar_continuous_planarNorm.comp (continuous_snd.comp continuous_snd)) continuous_const
      have hIz : I z ∈ U' := by
        change frameChartPlanarNorm (I z).2.2 < 5 * D
        change frameChartPlanarNorm z.2 < 5 * D
        exact hzO
      have hTo : ContDiffOn ℝ ∞ T' U' := by
        intro x hx
        have he : ContDiffAt ℝ ∞ T ((1, 0) + x) := by
          apply hT
          change frameChartPlanarNorm x.2.2 < 5 * D at hx
          change frameChartPlanarNorm ((0 : Plane) + x.2.2) < 5 * D
          simpa only [zero_add] using hx
        exact (he.comp x (contDiff_const.add contDiff_id).contDiffAt).contDiffWithinAt
      change ‖iteratedFDeriv ℝ (l + 1) (T' ∘ I) z‖ ≤ _
      have hp := ho.preimage I.continuous
      have he := I.iteratedFDerivWithin_comp_right hTo ho.uniqueDiffOn hp.uniqueDiffOn hIz
        (show ((l + 1 : ℕ) : ℕ∞ω) ≤ ∞ by simp)
      rw [iteratedFDerivWithin_of_isOpen _ hp hIz,
        iteratedFDerivWithin_of_isOpen _ ho hIz] at he
      rw [he]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      refine (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _)
        (ContinuousLinearMap.norm_inr_le_one ℝ ℝ Phase))).trans ?_
      rw [iteratedFDeriv_comp_add_left, show (1, 0) + I z = (1, z) by simp [I]]
      refine (hchart l (P.centers k) P.radius_ge_one hε hε₁ (1, z)
        (hz.trans (by linarith only [hDJ]))).trans ?_
      have hle : C l ≤ A₀ :=
        (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_range.mpr (by omega))).trans
          (le_add_of_nonneg_left zero_le_one)
      exact (mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hε.le)).trans
        (by simpa only [pow_one] using pow_le_pow_right₀ hBε hj))
  refine hcc.trans_eq ?_
  rw [Real.rpow_add hε, Real.rpow_natCast, mul_pow]
  calc
    _ = ((n.factorial : ℝ) * A₀ ^ n * B * ε ^ q) * (ε ^ n * ε⁻¹ ^ n) := by ring
    _ = _ := by rw [← mul_pow, mul_inv_cancel₀ hε.ne', one_pow, mul_one]

/-- The sharp heat estimate and the weighted slow history bounds control all
retained slow velocity jets on the original stage. The extension is chosen
on the same radial half-line as the physical history. -/
theorem exists_uniform_inward_collar_slow_velocity_jets
    {ι : Type*} {a J D ε K : ι → ℝ} {aStar d : ℝ} {N Λ r : ℕ}
    (A : IncidentLabels N Λ)
    (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) d)
    (S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit => (P u).count))
    (hD : ∀ u, 1 ≤ D u) (hJ : ∀ u, 12 * D u ≤ J u)
    (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1)
    (hsharp : ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ u s, s ≤ r →
      ∀ k (z : profileDomain (a u)),
        (SlowProfile.kappaDerivation (a u) (((S u s).slow () 0).chart ((P u).centers k)
          (P u).chart_pos (P u).chart_lt (P u).chart_inside)).jetSeminorm n 0 z ≤ C)
    (hslow : ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ s ≤ r, ∀ u m, m ≤ s →
      ∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ n →
        ∀ t ≥ a u, ∀ y : UnitSphere, |scaledSphereWord (J u) w
          (fun x => iteratedDerivWithin l (fun t' => ((S u s).slow () m).value (t', x))
            (Ici (a u)) t) y| ≤ C * (ε u ^ (-1 / 128 : ℝ)) ^ (8 * m + 2))
    (g Gb : ι → ℝ → ℝ) (hg : ∀ u, ContDiff ℝ ∞ (g u))
    (hGb : ∀ u, ContDiffOn ℝ ∞ (Gb u) (Ici (a u)))
    (hgb : ∀ u, EqOn (g u) (Gb u) (Ici (a u))) :
    let ρ := fun u => (Λ : ℝ) / (A.P : ℝ) / ε u
    ∃ U : ∀ u, Fin (P u).count → Chart → ℝ,
      (∀ u k, ContDiff ℝ ∞ (U u k) ∧ EqOn (U u k) (fun y : Chart =>
        inwardGraphRadial (a u) (inwardTaperedGraph (K u) (Gb u)
          ((S u r).physicalSlow (P u) r (ε u)))
          (y.1, frameChart ((P u).centers k) (J u) y.2.2, y.2.1 - ρ u • y.2.2))
        (Ici (a u) ×ˢ {y : Phase | frameChartPlanarNorm y.2 < 5 * D u})) ∧
      ∀ n, ∃ C ≥ 0, ∀ u k (z : Chart), a u ≤ z.1 → z.1 / K u < 1 / 4 →
        frameChartPlanarNorm z.2.2 ≤ 4 * D u →
        ‖iteratedFDeriv ℝ n (fun y : Chart => U u k y - 2 * deriv (g u) y.1) z‖ ≤ C * ε u ^ 2 := by
  classical
  intro ρ
  have hd u := zero_lt_one.trans_le (hD u)
  have hex (u : ι) (k : Fin (P u).count) := by
    let F := inwardGraphRadial (a u) (inwardTaperedGraph (K u) (Gb u)
      ((S u r).physicalSlow (P u) r (ε u)))
    have hF : ContDiffOn ℝ ∞ F (inwardSphereDomain (a u)) := by
      have hs := contDiffOn_inwardTaperedGraph (K := K u) (hGb u)
        ((S u r).contDiffOn_physicalSlow (P u) r (ε u))
      exact contDiffOn_const.mul ((hs.fderivWithin (uniqueDiffOn_inwardSphereDomain (a u))
        (m := ∞) (by simp)).clm_apply contDiffOn_const)
    exact exists_contDiff_inward_packet_collar_representative (hd u)
      (show 6 * D u < J u by linarith only [hd u, hJ u]) ((P u).centers k) (ρ u) hF
  choose U hU hrep using hex
  refine ⟨U, fun u k => ⟨hU u k, hrep u k⟩, ?_⟩
  choose B hB hcoeff using exists_uniform_chartSlow_velocity_coefficient_bounds
    (P := P) (S := S) hD hJ hε hε₁ hsharp hslow
  intro n
  let C := ∑ j ∈ Finset.range (n + 1), B (n - j) j
  have hC : 0 ≤ C := Finset.sum_nonneg fun j _ => hB _ _
  refine ⟨(2 : ℝ) ^ n * (2 * ((r + 1 : ℕ) : ℝ) * C), by positivity, ?_⟩
  intro u k z ht htK hz
  refine (norm_iteratedFDeriv_inward_collar_slow_sub_background_le
    (P u) (S u r) r k (ρ u) (hg u) (hGb u) (hU u k) (hgb u) (hε u).le hC
    (hrep u k) n z ht htK (hz.trans_lt (by linarith only [hd u])) ?_).trans_eq (by ring)
  intro i j hij m hm
  have hj : j ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
  have hi : n - j = i := by omega
  have hle : B i j ≤ C := by
    rw [← hi]
    exact Finset.single_le_sum (f := fun l => B (n - l) l) (fun l _ => hB _ _) hj
  exact (hcoeff i j r le_rfl u k m hm z.1 ht z.2.2).trans
    (mul_le_mul_of_nonneg_right hle (sq_nonneg _))

/-- On the exterior of the actual packet, rapidly small physical fast jets
and the sharp slow estimate give both inputs to the collar blend. -/
theorem exists_inward_packet_exterior_collar_trace_bounds
    {N Λ : ℕ} (A : IncidentLabels N Λ) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {a aStar J D d ε K B Cs Ct Cb : ℝ}
      (P : InwardPacketData N Λ aStar J D d)
      (S : InwardSequenceStage a (fun _ : Unit => P.count)) (r : ℕ) (k : Fin P.count),
      0 < D → 8 * D < J → 0 < ε → ε ≤ 1 → a ≤ 1 →
      ∀ {Gb g : ℝ → ℝ} {V : Plane × ℝ × Space → ℝ} {U : Chart → ℝ},
        ContDiffOn ℝ ∞ Gb (Ici a) → ContDiff ℝ ∞ g → ContDiff ℝ ∞ V → ContDiff ℝ ∞ U →
        EqOn V (fun z => S.physicalPotential P A r ε K Gb (z.2.1, J • z.2.2, z.1))
          (univ ×ˢ (Ici a ×ˢ univ)) →
        (∀ k j, j ≤ r + 2 → RapidProfile a univ (S.fast () k j).representative) →
        let ρ := (Λ : ℝ) / (A.P : ℝ) / ε
        let Rslow := inwardGraphRadial a (inwardTaperedGraph K Gb (S.physicalSlow P r ε))
        let F := fun y => S.physicalVelocity P A r ε K Gb y - Rslow y
        let R := inwardPacketInitialVelocity (P.centers k) J (2 * D) ρ g V
        let Q := fun y : Phase => angularPotential N (incidentAmplitude N Λ (P.envelope k) y.2) y.1
        EqOn U (fun y : Chart => Rslow
          (y.1, frameChart (P.centers k) J y.2.2, y.2.1 - ρ • y.2.2))
          (Ici a ×ˢ {y : Phase | frameChartPlanarNorm y.2 < 5 * D}) →
        0 ≤ B → 0 ≤ Ct → |2 * deriv g 1 - 1| ≤ Cb * ε ^ 2 →
        ∀ z : Chart, a ≤ 1 + ε * z.1 → frameChartPlanarNorm z.2.2 ≤ 4 * D →
        (∀ i q, q ∈ P.packets i → (d / 10 + 1) / J ≤
          dist (frameChartDirection (P.centers k) J z.2.2) q) →
        (∀ j ≤ n + 1, ‖iteratedFDerivWithin ℝ j F (inwardSphereDomain a)
          (1, frameChart (P.centers k) J z.2.2, z.2.1 - ρ • z.2.2)‖ ≤
          B * ε ^ ((2 : ℝ) + (n + 1 : ℕ))) →
        (∀ j ≤ n + 1, ‖iteratedFDerivWithin ℝ j F (inwardSphereDomain a)
          (1 + ε * z.1, frameChart (P.centers k) J z.2.2, z.2.1 - ρ • z.2.2)‖ ≤
          B * ε ^ ((2 : ℝ) + (n + 1 : ℕ))) →
        ‖iteratedFDeriv ℝ n (fun y : Chart => U y - 2 * deriv g y.1) (1, z.2)‖ ≤ Cs * ε ^ 2 →
        ‖iteratedFDeriv ℝ (n + 1) (fun y : Chart => U y - 2 * deriv g y.1)
          (1 + ε * z.1, z.2)‖ ≤ Ct * ε ^ 2 →
        ‖iteratedFDeriv ℝ n (fun y : Phase =>
          (R (1, y) - (1 + ε * fderiv ℝ Q y (angularTime N, 0))) / ε ^ 2) z.2‖ ≤
          C * B + Cs + Cb ∧
        ‖iteratedFDeriv ℝ n (fun y : Chart =>
          fderiv ℝ R (1 + ε * y.1, y.2) (1, 0) - 2 * iteratedDeriv 2 g (1 + ε * y.1)) z‖ ≤
          C * B + Ct := by
  obtain ⟨Cf, hCf, hf⟩ := exists_norm_iteratedFDeriv_inward_packet_exterior_fast_trace_le A n
  obtain ⟨Cr, hCr, hr⟩ := exists_norm_iteratedFDeriv_inward_packet_exterior_fast_scaled_le A n
  refine ⟨Cf + Cr, add_nonneg hCf hCr, ?_⟩
  intro a aStar J D d ε K B Cs Ct Cb P S r k hD hDJ hε hε₁ ha Gb g V U hGb hg hV hU hVeq
    hfast ρ Rslow F R Q hrep hB hCt hbg z hz₁ hz₂ hfar hphys₀ hphys₁ hslow₀ hslow₁
  have hR : ContDiff ℝ ∞ R := contDiff_inwardPacketInitialVelocity
    (show 0 < 2 * D by positivity) (by linarith only [hDJ]) _ _ hg hV
  have hsmall : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε₁
  have hQ : Q =ᶠ[𝓝 z.2] 0 :=
    P.eventually_incident_quadratic_eq_zero k z.2
      (hz₂.trans_lt (by linarith only [hD, hDJ])) hfar
  constructor
  · apply norm_iteratedFDeriv_inward_exterior_canceled_trace_le hε hR hU n z.2 N hQ _ _ hbg
    · refine (hf (q := 2) (B := B) P S r k hD hDJ hε hε₁ ha hGb hg hV hU hVeq hfast z.2 hz₂ hrep
        (fun j hj => (hphys₀ j (Nat.le_succ_of_le hj)).trans ?_)).trans ?_
      · apply mul_le_mul_of_nonneg_left _ hB
        apply Real.rpow_le_rpow_of_exponent_ge hε hε₁
        push_cast
        linarith
      · rw [Real.rpow_two]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCr) hB) (sq_nonneg _)
    · let I := ContinuousLinearMap.inr ℝ ℝ Phase
      let W := fun x : Chart => U x - 2 * deriv g x.1
      let W' := fun x : Chart => W ((1, 0) + x)
      have hW : ContDiff ℝ ∞ W := hU.sub
        (contDiff_const.mul (((hg.of_le (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)).deriv').comp contDiff_fst))
      have hW' : ContDiff ℝ ∞ W' := hW.comp (contDiff_const.add contDiff_id)
      have he : (fun y : Phase => U (1, y) - 2 * deriv g 1) = W' ∘ I := by
        funext y
        change W (1, y) = W ((1, 0) + I y)
        rw [show (1, 0) + I y = (1, y) by simp [I]]
      rw [he]
      refine (collar_norm_iteratedFDeriv_comp_le I
        (ContinuousLinearMap.norm_inr_le_one ℝ ℝ Phase) hW' n z.2).trans ?_
      rw [show W' = fun x => W ((1, 0) + x) from rfl, iteratedFDeriv_comp_add_left,
        show (1, 0) + I z.2 = (1, z.2) by simp [I]]
      exact hslow₀
  · apply norm_iteratedFDeriv_inward_exterior_scaled_radial_le hR hU hg n z
    · refine (hr (q := 2) (B := B) P S r k hD hDJ hε hε₁ hGb hg hV hU hVeq hfast z hz₁ hz₂ hrep
        hphys₁).trans ?_
      rw [Real.rpow_two]
      exact (mul_le_of_le_one_right (mul_nonneg hCr hB) hsmall).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCf) hB)
    · let W := fun x : Chart => U x - 2 * deriv g x.1
      have hg' : ContDiff ℝ ∞ (deriv g) :=
        (hg.of_le (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)).deriv'
      have hW : ContDiff ℝ ∞ W := hU.sub (contDiff_const.mul (hg'.comp contDiff_fst))
      have he : (fun y : Chart =>
          fderiv ℝ U (1 + ε * y.1, y.2) (1, 0) -
            2 * iteratedDeriv 2 g (1 + ε * y.1)) =
          fun y : Chart => fderiv ℝ W (1 + ε * y.1, y.2) (1, 0) := by
        funext y
        rw [← collar_deriv_radial_slice hU, ← collar_deriv_radial_slice hW]
        change _ = deriv (fun t => U (t, y.2) - 2 * deriv g t) (1 + ε * y.1)
        have hslice : DifferentiableAt ℝ (fun t => U (t, y.2)) (1 + ε * y.1) :=
          (hU.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) _
        have hder : DifferentiableAt ℝ (fun t => 2 * deriv g t) (1 + ε * y.1) :=
          (contDiff_const.mul hg').differentiable (by simp) _
        rw [deriv_fun_sub hslice hder, deriv_const_mul_field]
        simp only [iteratedDeriv_succ, iteratedDeriv_zero]
      rw [he]
      exact ((norm_iteratedFDeriv_scaled_radial_of_joint_le
        ((abs_of_pos hε).trans_le hε₁) hW n z).trans hslow₁).trans
          (mul_le_of_le_one_right hCt hsmall)

/-- On a fixed inward history, the same physical extension supplies both
exterior inputs for blending the initial velocity. The small-parameter
range is common to every finite jet order. -/
theorem History.exists_uniform_inward_exterior_collar_trace_bounds
    {ι : Type*} {ε J D D₁ : ι → ℝ} {aStar d : ℝ} {N Λ M : ℕ}
    {hN : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ} {ℓ : ℝ}
    (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) d)
    {p : ∀ u k, InitialProfile (baseTime (ε u)) (incidentLabels hN hΛ) ((P u).envelope k)}
    {S : ∀ u, ℕ → InwardSequenceStage (baseTime (ε u)) (fun _ : Unit => (P u).count)}
    (hist : ∀ u, History (fun _ : Unit => P u) (fun _ => D₁ u) hN hΛ
      (fun _ => p u) c ℓ M (S u))
    (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1)
    (hd : 0 < d) (hdD : ∀ u, d ≤ D u) (hDge : ∀ u, 1 ≤ D u)
    (hJ : ∀ u, 12 * D u ≤ J u)
    (hc : c 0 = 1)
    (hrec : ∀ (n : ℕ), 0 < n →
      (n : ℝ) * radialStationaryLogCoeff c n = c n - (if n = 1 then 2 else 0))
    (hforcing : ∀ u k, let A := incidentLabels hN hΛ
      resonantModes A.P A.d Λ (firstInwardForcing A.P A.d Λ (p u k).F0 (p u k).qIn) = 0)
    (hquarter : ∀ u k (j : AngularIndex N), ∀ t ∈ Ici (baseTime (ε u)), ∀ y,
      |angularTemporal N j * incidentAmplitude N Λ ((P u).envelope k) y *
        burgIntegral (angularDamping N Λ j) t| ≤ 1 / 4)
    (H₀ : ∀ u, InwardSmoothBackground (baseTime (ε u)))
    (hinit : ∀ u (ha : 0 ≤ baseTime (ε u)),
      let a := baseTime (ε u)
      let A := incidentLabels hN hΛ
      let Gb := radialPotentialCoeff a c ℓ
      let V := fun k (_ : ℕ) => (H₀ u).chart ((P u).centers k)
        (P u).chart_pos (P u).chart_lt (P u).chart_inside
      let F := fun k => (p u k).firstInwardInput
      let R := fun k => inwardResonantKnownResidual A ℓ 2 (F k) (V k) Gb
      ∃ hR : ∀ k, RapidProfile a univ (R k).representative,
        let G := fun k => inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ 2
          (inwardAxialPotentialUpdate A.P A.d Λ 2 (F k) (V k) Gb) (V k) Gb
          (IncidentLabels.incidentTransportVelocity hN hΛ ((P u).envelope_smooth k)
            ((P u).envelope_compact k) (hquarter u k) ha (hR k))
        S u 0 = initial (fun _ : Unit => P u) (fun _ => p u)
          (fun _ k => G k 1) (fun _ k => G k 2) (fun _ => H₀ u))
    (hD₁ : ∀ u, 1 ≤ D₁ u) (hscale : ∀ u, D₁ u ≤ ε u ^ (-(1 / 128 : ℝ)))
    (hbound : ∀ n j s : ℕ, ∃ B ≥ (0 : ℝ), ∀ r ≤ M, ∀ u k m, m ≤ r + 2 →
      ∀ i ≤ n, ∀ l ≤ j, ∀ z : profileDomain (baseTime (ε u)),
        profileSlowWeight (tsupport ((P u).envelope k)) 0 s z *
          ((S u r).fast () k m).jetSeminorm i l z ≤ B * D₁ u ^ (8 * m))
    (hℓ : 0 < ℓ) (α : ι → ℝ) (v : ι → ℝ → ℝ)
    (hα : ∀ u, 0 < α u) (hαhalf : ∀ u, α u < 1 / 2)
    (hround : ∀ u, |1 / α u - ε u ^ 2 * ℓ * Real.exp (1 / ε u)| ≤ 1 / 2)
    (hv : ∀ u, ContDiff ℝ ∞ (v u))
    (hode : ∀ u t, 0 < t →
      DifferentiableAt ℝ (v u) t ∧ 0 < v u t ∧ v u t < 1 - α u ∧ 0 < deriv (v u) t ∧
        ((1 - (1 + 2 * α u) * (v u t) ^ 2) / (1 - (v u t) ^ 2)) * deriv (v u) t =
          2 * (1 - α u) - 2 * v u t * (Real.cosh t / Real.sinh t))
    (hcmp : ∀ u t, 0 < t →
      (1 - α u) * radialReference t ≤ v u t ∧ v u t ≤ radialReference t)
    (ha : ∀ u, 0 < baseTime (ε u))
    (hsharp : ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ u s, s ≤ M →
      ∀ k (z : profileDomain (baseTime (ε u))),
        (SlowProfile.kappaDerivation (baseTime (ε u)) (((S u s).slow () 0).chart ((P u).centers k)
          (P u).chart_pos (P u).chart_lt (P u).chart_inside)).jetSeminorm n 0 z ≤ C)
    (hslow : ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ s ≤ M, ∀ u m, m ≤ s →
      ∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ n →
        ∀ t ≥ baseTime (ε u), ∀ y : UnitSphere, |scaledSphereWord (J u) w
          (fun x => iteratedDerivWithin l (fun t' => ((S u s).slow () m).value (t', x))
            (Ici (baseTime (ε u))) t) y| ≤ C * (ε u ^ (-1 / 128 : ℝ)) ^ (8 * m + 2)) :
    let a := fun u => baseTime (ε u)
    let A := incidentLabels hN hΛ
    let K := fun u => radialCut (ε u)
    let Gb := fun u => inwardRadialPotential (α u) (ε u ^ 2 * ℓ) (v u)
    ∀ (g : ι → ℝ → ℝ) (V : ι → Plane × ℝ × Space → ℝ),
      (∀ u, ContDiff ℝ ∞ (g u) ∧ EqOn (g u) (Gb u) (Ici (a u))) →
      (∀ u, ContDiff ℝ ∞ (V u) ∧ EqOn (V u)
        (fun z => (S u M).physicalPotential (P u) A M (ε u) (K u) (Gb u)
          (z.2.1, J u • z.2.2, z.1)) (univ ×ˢ (Ici (a u) ×ˢ univ))) →
      ∃ η > (0 : ℝ),
        (∀ u, ε u < η → |2 * deriv (g u) 1 - 1| ≤ (9 * ℓ) * ε u ^ 2) ∧
        ∀ n, ∃ C ≥ (0 : ℝ), ∀ u, ε u < η → ∀ k (z : Chart), |z.1| ≤ 1 →
          frameChartPlanarNorm z.2.2 ≤ 4 * D u →
          (∀ i q, q ∈ (P u).packets i → (d / 10 + 1) / J u ≤
            dist (frameChartDirection ((P u).centers k) (J u) z.2.2) q) →
          let ρ := (Λ : ℝ) / (A.P : ℝ) / ε u
          let R := inwardPacketInitialVelocity ((P u).centers k) (J u) (2 * D u) ρ (g u) (V u)
          let Q := fun y : Phase => angularPotential N (incidentAmplitude N Λ ((P u).envelope k) y.2) y.1
          ‖iteratedFDeriv ℝ n (fun y : Phase =>
            (R (1, y) - (1 + ε u * fderiv ℝ Q y (angularTime N, 0))) / ε u ^ 2) z.2‖ ≤ C ∧
          ‖iteratedFDeriv ℝ n (fun y : Chart =>
            fderiv ℝ R (1 + ε u * y.1, y.2) (1, 0) - 2 * iteratedDeriv 2 (g u)
              (1 + ε u * y.1)) z‖ ≤ C := by
  classical
  intro a A K Gb g V hg hV
  have hL u : 0 < ε u ^ 2 * ℓ := mul_pos (pow_pos (hε u) _) hℓ
  have hGb u : ContDiffOn ℝ ∞ (Gb u) (Ici (a u)) :=
    (contDiffOn_inwardRadialPotential (hα u) (hL u) (hv u)).mono
      (fun _ ht => (ha u).trans_le ht)
  obtain ⟨δ, hδ, hphys⟩ := History.exists_uniform_physicalVelocity_sub_taperedSlow_exterior_jets
    P hist hε hε₁ hd hdD hDge hJ hc hrec hforcing hquarter H₀ hinit hD₁ hscale hbound K Gb hGb
  obtain ⟨η, hη, htail⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((eventually_abs_inward_radial_ratio_one_sub_one_le hℓ).and
      (tendsto_radialCut_atTop.eventually (eventually_gt_atTop 8)))
  obtain ⟨U, hU, hslow'⟩ := exists_uniform_inward_collar_slow_velocity_jets A P S hDge hJ
    hε hε₁ hsharp hslow g Gb (fun u => (hg u).1) hGb (fun u => (hg u).2)
  have ha₁ u : a u ≤ 1 := sub_le_self _ (Real.rpow_nonneg (hε u).le _)
  have hbg (u : ι) (hu : ε u < min δ η) : |2 * deriv (g u) 1 - 1| ≤ 9 * ℓ * ε u ^ 2 := by
    have h := (htail ⟨hε u, hu.trans_le (min_le_right _ _)⟩).1
      (α u) (hα u) (hαhalf u) (hround u) (v u) (hode u) (hcmp u)
    have hEq : 2 * deriv (g u) 1 =
        radialRatio (α u) (ε u ^ 2 * ℓ) (v u) (radialXi (α u) (ε u ^ 2 * ℓ) 1) := by
      have huniq := uniqueDiffOn_Ici (a u) 1 (ha₁ u)
      have hgd : HasDerivWithinAt (g u) (deriv (g u) 1) (Ici (a u)) 1 :=
        ((hg u).1.differentiable (by simp) 1).hasDerivAt.hasDerivWithinAt
      rw [← hgd.derivWithin huniq, derivWithin_congr (hg u).2 ((hg u).2 (ha₁ u)),
        (hasDerivAt_inwardRadialPotential (hα u) (hL u) (hv u)
          zero_lt_one).hasDerivWithinAt.derivWithin huniq]
      ring
    rwa [hEq]
  refine ⟨min δ η, lt_min hδ hη, hbg, ?_⟩
  intro n
  let q : ℝ := 2 + (n + 1 : ℕ)
  choose B hB hphys' using fun j => hphys j q
  let B₀ := ∑ j ∈ Finset.range (n + 2), B j
  have hB₀ : 0 ≤ B₀ := Finset.sum_nonneg fun j _ => hB j
  obtain ⟨Cs, hCs, hs⟩ := hslow' n
  obtain ⟨Ct, hCt, ht⟩ := hslow' (n + 1)
  obtain ⟨C, hC, hcombine⟩ := exists_inward_packet_exterior_collar_trace_bounds A n
  refine ⟨C * B₀ + Cs + Ct + 9 * ℓ, by positivity, ?_⟩
  intro u hu k z hz hzD hfar ρ R Q
  let t := 1 + ε u * z.1
  let x := frameChartDirection ((P u).centers k) (J u) z.2.2
  have hJ₀ := zero_lt_one.trans_le (P u).radius_ge_one
  have hD₀ := zero_lt_one.trans_le (hDge u)
  have hDJ : 8 * D u < J u := by linarith only [hD₀, hJ u]
  have hx : J u • (x : Space) = frameChart ((P u).centers k) (J u) z.2.2 :=
    smul_frameChartDirection hJ₀ _ (hzD.trans_lt (by linarith only [hD₀, hJ u]))
  have hnear : |t - 1| ≤ ε u ^ (1 / 8 : ℝ) := by
    dsimp only [t]
    rw [add_sub_cancel_left, abs_mul, abs_of_pos (hε u)]
    refine (mul_le_of_le_one_right (hε u).le hz).trans ?_
    calc
      ε u = ε u ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge (hε u) (hε₁ u) (by norm_num)
  have hta : a u ≤ t := by linarith only [(abs_le.mp hnear).1]
  have ht₂ : t ≤ 2 := by
    have hh := Real.rpow_le_one (hε u).le (hε₁ u) (show (0 : ℝ) ≤ 1 / 8 by norm_num)
    linarith only [(abs_le.mp hnear).2, hh]
  have hK : 8 < K u := (htail ⟨hε u, hu.trans_le (min_le_right _ _)⟩).2
  have hflat (s : ℝ) (hs : s ≤ 2) : s / K u < 1 / 4 :=
    (div_lt_iff₀ (show 0 < K u by linarith only [hK])).2 (by linarith only [hK, hs])
  have hfast j (hj : j ≤ M + 2) (k' : Fin (P u).count) :=
    ((hist u).bounds M le_rfl).rapid_sphere_fast (P u) (S u M) (ha u).le k' hj
  have hjet (s : ℝ) (ha' : a u ≤ s) (hs' : |s - 1| ≤ ε u ^ (1 / 8 : ℝ)) (hs₂ : s ≤ 2) :
      ∀ j ≤ n + 1, ‖iteratedFDerivWithin ℝ j (fun y =>
        (S u M).physicalVelocity (P u) A M (ε u) (K u) (Gb u) y -
          inwardGraphRadial (a u) (inwardTaperedGraph (K u) (Gb u)
            ((S u M).physicalSlow (P u) M (ε u))) y)
        (inwardSphereDomain (a u)) (s, frameChart ((P u).centers k) (J u) z.2.2,
          z.2.1 - ρ • z.2.2)‖ ≤ B₀ * ε u ^ q := by
    intro j hj
    rw [← hx]
    exact (hphys' j u (hu.le.trans (min_le_left _ _)) M le_rfl x s _ ha' hs' (hflat s hs₂)
      hfar).trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (f := B) (fun l _ => hB l) (Finset.mem_range.mpr (by omega)))
        (Real.rpow_nonneg (hε u).le _))
  obtain ⟨h₀, h₁⟩ := hcombine (P u) (S u M) M k hD₀ hDJ (hε u) (hε₁ u) (ha₁ u)
    (hGb u) (hg u).1 (hV u).1 (hU u k).1 (hV u).2
    (fun j m hm => hfast m hm j) (hU u k).2 hB₀ hCt (hbg u hu) z hta hzD hfar
    (hjet 1 (ha₁ u) (by simp [Real.rpow_nonneg (hε u).le]) (by norm_num))
    (hjet t hta hnear ht₂)
    (hs u k (1, z.2) (ha₁ u) (hflat 1 (by norm_num)) hzD)
    (ht u k (t, z.2) hta (hflat t ht₂) hzD)
  exact ⟨h₀.trans (by linarith only [hCt]), h₁.trans (by linarith only [hCs, hℓ])⟩

end InwardSequenceStage

/-- The regular radial slope in the selected history inherits the positive
half-line estimates of the regular trajectory with the same equation. -/
theorem radial_comparison_of_smooth_axis_solution {α : ℝ} {v : ℝ → ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hv : ContDiff ℝ ∞ v) (hv₀ : v 0 = 0)
    (hfield : ∀ t, t ≠ 0 → HasDerivAt v (radialField α t (v t)) t) :
    ∀ t > 0, (DifferentiableAt ℝ v t ∧ 0 < v t ∧ v t < 1 - α ∧ 0 < deriv v t ∧
      ((1 - (1 + 2 * α) * (v t) ^ 2) / (1 - (v t) ^ 2)) * deriv v t =
        2 * (1 - α) - 2 * v t * (Real.cosh t / Real.sinh t)) ∧
      ((1 - α) * radialReference t ≤ v t ∧ v t ≤ radialReference t) := by
  obtain ⟨w, hw, _, hw₀, _, hwfield, hwbound⟩ := exists_regular_radial_slope hα hα₁
  have hnear : ∀ᶠ x in 𝓝 (0 : ℝ), |v x| < 1 / 2 ∧ |w x| < 1 / 2 := by
    have hvn : |v 0| < 1 / 2 := by rw [hv₀, abs_zero]; norm_num
    have hwn : |w 0| < 1 / 2 := by rw [hw₀, abs_zero]; norm_num
    exact (hv.continuous.continuousAt.abs.eventually_lt continuousAt_const hvn).and
      (hw.continuous.continuousAt.abs.eventually_lt continuousAt_const hwn)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnear
  let s := δ / 2
  have hs : 0 < s := half_pos hδ
  have hsmall (x : ℝ) (hx : x ∈ Icc 0 s) : |v x| < 1 / 2 ∧ |w x| < 1 / 2 := by
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
    exact hx.2.trans_lt (half_lt_self hδ)
  have hveq (x : ℝ) (hx : 0 < x) (hb : |v x| ≤ 1 / 2) :
      ((1 - (1 + 2 * α) * (v x) ^ 2) / (1 - (v x) ^ 2)) * deriv v x =
        2 * (1 - α) - 2 * v x * (Real.cosh x / Real.sinh x) := by
    have hsq := (sq_le_sq₀ (abs_nonneg (v x)) (show 0 ≤ (1 / 2 : ℝ) by norm_num)).2 hb
    rw [sq_abs] at hsq
    have h1 : 1 - (v x) ^ 2 ≠ 0 := by nlinarith only [hsq]
    have h2 : 1 - (1 + 2 * α) * (v x) ^ 2 ≠ 0 := by
      have hh := mul_le_mul_of_nonneg_left hsq (show 0 ≤ 1 + 2 * α by linarith only [hα])
      nlinarith only [hh, hα₁]
    rw [(hfield x hx.ne').deriv, radialField]
    field_simp
  have he₀ : EqOn v w (Icc 0 s) :=
    eqOn_of_regular_radial_ode ⟨hα, hα₁⟩ hs.le hv.continuous.continuousOn hw.continuous.continuousOn
      hv₀ hw₀ (fun x hx => (hsmall x hx).1.le) (fun x hx => (hsmall x hx).2.le)
      (fun x _ => hv.differentiable (by simp) x) (fun x _ => hw.differentiable (by simp) x)
      (fun x hx => hveq x hx.1 (hsmall x (Ioo_subset_Icc_self hx)).1.le)
      (fun x hx => (hwbound x hx.1).2.2.1)
  have he : EqOn v w (Ioi 0) := by
    intro t ht
    by_cases hts : t ≤ s
    · exact he₀ ⟨ht.le, hts⟩
    let E := {b | b ∈ Icc s t ∧ EqOn v w (Icc s b)}
    let b := sSup E
    have hEs : s ∈ E := ⟨⟨le_rfl, le_of_not_ge hts⟩,
      fun x hx => he₀ ⟨hs.le.trans hx.1, hx.2⟩⟩
    have hne : E.Nonempty := ⟨s, hEs⟩
    have hupper : BddAbove E := ⟨t, fun x hx => hx.1.2⟩
    have hsb : s ≤ b := le_csSup hupper hEs
    have hbt : b ≤ t := csSup_le hne (fun x hx => hx.1.2)
    have hEq : EqOn v w (Icc s b) := by
      rcases hsb.eq_or_lt with hh | hh
      · rw [← hh]
        exact hEs.2
      have hI : EqOn v w (Ico s b) := by
        intro x hx
        obtain ⟨y, hy, hxy⟩ := exists_lt_of_lt_csSup hne hx.2
        exact hy.2 ⟨hx.1, hxy.le⟩
      simpa only [closure_Ico hh.ne] using hI.closure hv.continuous hw.continuous
    have hp : 0 < b := hs.trans_le hsb
    have hbv : v b ∈ Ioo 0 (1 - α) := by
      rw [hEq ⟨hsb, le_rfl⟩]
      exact ⟨(hwbound b hp).1, (hwbound b hp).2.1⟩
    obtain ⟨e, he, hsub⟩ := Metric.mem_nhds_iff.mp
      ((isOpen_Ioo.preimage hv.continuous).mem_nhds hbv)
    have hb : b = t := by
      by_contra hne'
      have hlt : b < t := lt_of_le_of_ne hbt hne'
      let c := min t (b + e / 2)
      have hbc : b < c := lt_min hlt (by linarith only [he])
      have hext : EqOn v w (Icc b c) :=
        radial_trajectory_eqOn hα hα₁ hp hv.continuous.continuousOn (fun x hx => by
          have hm : x ∈ Metric.ball b e := by
            rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
            have hh := hx.2.trans_le (min_le_right t (b + e / 2))
            linarith only [hh, he]
          exact ⟨hsub hm, (hfield x (hp.trans_le hx.1).ne').hasDerivWithinAt⟩)
          hw.continuous.continuousOn
          (fun x hx => by
            have hx₀ := hp.trans_le hx.1
            exact ⟨⟨(hwbound x hx₀).1, (hwbound x hx₀).2.1⟩,
              (hwfield x hx₀.ne').hasDerivWithinAt⟩) (hEq ⟨hsb, le_rfl⟩)
      have hc : c ∈ E := by
        refine ⟨⟨hsb.trans hbc.le, min_le_left _ _⟩, ?_⟩
        intro x hx
        exact (le_total x b).elim (fun h => hEq ⟨hx.1, h⟩) (fun h => hext ⟨h, hx.2⟩)
      exact (not_le_of_gt hbc) (le_csSup hupper hc)
    exact hEq ⟨le_of_not_ge hts, hb.ge⟩
  intro t ht
  have het : v t = w t := he ht
  have he' : deriv v t = deriv w t := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [Ioi_mem_nhds ht] with x hx
    exact he hx
  obtain ⟨hp, hlt, heq, hdp, _, hlo, hhi⟩ := hwbound t ht
  exact ⟨⟨hv.differentiable (by simp) t, by rwa [het], by rwa [het], by rwa [he'],
    by rw [het, he']; exact heq⟩, by rw [het]; exact ⟨hlo, hhi⟩⟩


open SlowProfile InwardSequenceStage

private theorem exists_selected_inward_incident_corrector
    {ι : Type*} {aStar d ℓ η : ℝ} {N Λ : ℕ} (A : IncidentLabels N Λ) (hN₀ : 0 < N)
    {J D ε : ι → ℝ} (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) d)
    (g : ι → ℝ → ℝ) (V : ι → Plane × ℝ × Space → ℝ)
    (hD : ∀ u, 1 ≤ D u) (hdD : ∀ u, d ≤ D u) (hJ : ∀ u, 12 * D u ≤ J u)
    (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1) (hℓ : 0 < ℓ)
    (hg : ∀ u, ContDiff ℝ ∞ (g u)) (hVs : ∀ u, ContDiff ℝ ∞ (V u))
    (hV₁ : ∀ u t x θ₂, Function.Periodic (fun θ₁ => V u ((θ₁, θ₂), t, x)) (2 * Real.pi))
    (hV₂ : ∀ u t x θ₁, Function.Periodic (fun θ₂ => V u ((θ₁, θ₂), t, x)) (2 * Real.pi))
    (hbg : ∀ u, ε u < η → |2 * deriv (g u) 1 - 1| ≤ (9 * ℓ) * ε u ^ 2)
    (hjet : ∀ n, ∃ C ≥ (0 : ℝ), ∀ u, ε u < η → ∀ k (z : Chart), |z.1| ≤ 1 →
      frameChartPlanarNorm z.2.2 ≤ 4 * D u →
      (∀ i q, q ∈ (P u).packets i → (d / 10 + 1) / J u ≤
        dist (frameChartDirection ((P u).centers k) (J u) z.2.2) q) →
      let ρ := (Λ : ℝ) / (A.P : ℝ) / ε u
      let R := inwardPacketInitialVelocity ((P u).centers k) (J u) (2 * D u) ρ (g u) (V u)
      let Q := fun y : Phase => angularPotential N (incidentAmplitude N Λ ((P u).envelope k) y.2) y.1
      ‖iteratedFDeriv ℝ n (fun y : Phase =>
        (R (1, y) - (1 + ε u * fderiv ℝ Q y (angularTime N, 0))) / ε u ^ 2) z.2‖ ≤ C ∧
      ‖iteratedFDeriv ℝ n (fun y : Chart =>
        fderiv ℝ R (1 + ε u * y.1, y.2) (1, 0) -
          2 * iteratedDeriv 2 (g u) (1 + ε u * y.1)) z‖ ≤ C) :
    let Ind := Σ u : {u : ι // ε u < η}, Fin (P u.val).count
    let e := fun i : Ind => ε i.1.val
    let ρ := fun i : Ind => (Λ : ℝ) / (A.P : ℝ) / e i
    let R := fun i : Ind =>
      inwardPacketInitialVelocity ((P i.1.val).centers i.2)
        (J i.1.val) (D i.1.val) (ρ i) (g i.1.val) (V i.1.val)
    let R₀ := fun i : Ind =>
      inwardPacketInitialVelocity ((P i.1.val).centers i.2)
        (J i.1.val) (2 * D i.1.val) (ρ i) (g i.1.val) (V i.1.val)
    let Q₀ := fun i : Ind => fun y : Phase =>
      angularPotential N (incidentAmplitude N Λ ((P i.1.val).envelope i.2) y.2) y.1
    let Q := fun i : Ind => inwardPacketInitialQuadratic (D i.1.val) (Q₀ i)
    ∀ c₀ : ℝ,
      (∀ n, ∃ C ≥ (0 : ℝ), ∀ i r, |r| ≤ 1 →
        |iteratedDeriv n (fun t => 2 * iteratedDeriv 2 (g i.1.val) (1 + e i * t)) r| ≤ C) →
      (∀ n, ∃ C ≥ (1 : ℝ), ∀ i z, ∀ j ≤ n, ‖iteratedFDeriv ℝ j (Q i) z‖ ≤ C) →
      (∀ i z, e i * |Q i z + c₀| ≤ 1) →
      ∀ {b : ℝ}, 0 < b → (∀ i r, |r| ≤ 1 → ∀ z, b ≤ R i (1 + e i * r, z)) →
      (∀ n, ∃ C ≥ (0 : ℝ), ∀ i (z : Phase), frameChartPlanarNorm z.2 ≤ 4 * D i.1.val →
        dist (frameChartDirection ((P i.1.val).centers i.2) (J i.1.val) z.2)
          ((P i.1.val).centers i.2) < 3 * D i.1.val / J i.1.val →
        ‖iteratedFDeriv ℝ n (fun y : Phase =>
          (R₀ i (1, y) - (1 + e i * fderiv ℝ (Q₀ i) y (angularTime N, 0))) / e i ^ 2) z‖ ≤ C) →
      (∀ n, ∃ C ≥ (0 : ℝ), ∀ i (z : Chart), |z.1| ≤ 1 →
        frameChartPlanarNorm z.2.2 ≤ 4 * D i.1.val →
        dist (frameChartDirection ((P i.1.val).centers i.2) (J i.1.val) z.2.2)
          ((P i.1.val).centers i.2) < 3 * D i.1.val / J i.1.val →
        ‖iteratedFDeriv ℝ n (fun y : Chart =>
          fderiv ℝ (R₀ i) (1 + e i * y.1, y.2) (1, 0) -
            2 * iteratedDeriv 2 (g i.1.val) (1 + e i * y.1)) z‖ ≤ C) →
      let H := fun i => inwardInitialCorrector (e i) c₀ N Λ (R i) (Q i)
      (∀ i, ContDiff ℝ ∞ (H i) ∧ InwardPhasePeriodic (H i) ∧ ∀ y,
        angularMean (fun θ => H i (θ, y)) = 0 ∧
        ∀ θ, HasDerivAt (fun t : ℝ => H i (θ + t • angularTime N, y))
          (inwardQuadraticNormalizedTilt (e i) c₀ (10 * N) Λ
            (fun p => R i (p.1, (p.2.2, p.2.1))) (fun p => Q i (p.2, p.1)) (y, θ) -
            angularMean (fun α => inwardQuadraticNormalizedTilt (e i) c₀ (10 * N) Λ
              (fun p => R i (p.1, (p.2.2, p.2.1))) (fun p => Q i (p.2, p.1)) (y, α))) 0) ∧
      ∀ n, ∃ C ≥ 0, ∀ i z, ‖iteratedFDeriv ℝ n (H i) z‖ ≤ C := by
  intro Ind e ρ R R₀ Q₀ Q c₀ hbg₁ hQj hfit b hb hmargin hcore₀ hcore₁ H
  have hQ₀ (i : Ind) : ContDiff ℝ ∞ (Q₀ i) := by
    have hamp : ContDiff ℝ ∞ (incidentAmplitude N Λ ((P i.1.val).envelope i.2)) :=
      (contDiff_const.mul ((P i.1.val).envelope_smooth i.2)).div_const _
    change ContDiff ℝ ∞ (fun y : Phase =>
      angularPotential N (incidentAmplitude N Λ ((P i.1.val).envelope i.2) y.2) y.1)
    unfold angularPotential
    exact ContDiff.sum fun j _ => ((hamp.comp contDiff_snd).div_const _).mul
      ((contDiff_angularSin N j).comp contDiff_fst)
  have hQp (i : Ind) : InwardPhasePeriodic (Q₀ i) := by
    constructor
    · intro z
      change angularPotential N (incidentAmplitude N Λ ((P i.1.val).envelope i.2) (z.2 + 0))
        (z.1 + (2 * Real.pi, 0)) = _
      rw [add_zero]
      simpa only [Int.cast_one, Int.cast_zero, mul_one, mul_zero] using
        angularPotential_add_two_pi_mul_int N
          (incidentAmplitude N Λ ((P i.1.val).envelope i.2) z.2) z.1 (1, 0)
    · intro z
      change angularPotential N (incidentAmplitude N Λ ((P i.1.val).envelope i.2) (z.2 + 0))
        (z.1 + (0, 2 * Real.pi)) = _
      rw [add_zero]
      simpa only [Int.cast_one, Int.cast_zero, mul_one, mul_zero] using
        angularPotential_add_two_pi_mul_int N
          (incidentAmplitude N Λ ((P i.1.val).envelope i.2) z.2) z.1 (0, 1)
  have hQm (i : Ind) (y : Plane) : angularMean (fun θ => Q₀ i (θ, y)) = 0 :=
    angularMean_angularPotential (Nat.one_le_of_lt hN₀) (incidentAmplitude N Λ ((P i.1.val).envelope i.2) y)
  have hDJ (i : Ind) : 8 * D i.1.val < J i.1.val := by
    have hp : 0 < D i.1.val := zero_lt_one.trans_le (hD i.1.val)
    exact (mul_lt_mul_of_pos_right (by norm_num : (8 : ℝ) < 12) hp).trans_le (hJ i.1.val)
  apply exists_uniform_inward_packet_initial_corrector_of_collar A hN₀
    (d := fun _ : Ind => d) (ε := e) (c := fun _ => c₀)
    (fun i : Ind => P i.1.val) (fun i => i.2) (fun i => g i.1.val) (fun i => V i.1.val)
    Q₀ (fun i => hD i.1.val) (fun i => hdD i.1.val) hDJ (fun i => hε i.1.val)
    (fun i => hε₁ i.1.val) (fun i => hg i.1.val) (fun i => hVs i.1.val) hQ₀ hQp hQm
    (fun i => hV₁ i.1.val) (fun i => hV₂ i.1.val) (⟨|c₀|, abs_nonneg _, fun _ => le_rfl⟩)
    (⟨9 * ℓ, by positivity, fun i => hbg i.1.val i.1.property⟩)
    hbg₁ hQj hfit hb hmargin hcore₀ hcore₁
  intro j
  obtain ⟨C, hC, hh⟩ := hjet j
  exact ⟨C, hC, fun i => hh i.1.val i.1.property i.2⟩


/-- The original selected history and its physical extension supply the
uniform exterior collar jets for the initial graph and its corrector once
the core and graph bounds are supplied. -/
theorem exists_inward_sign_history_with_exterior_collar_trace (n : ℕ) (accuracy : ℝ) :
    ∃ (aStar : ℝ) (Λ₀ : ℕ), 0 < aStar ∧ aStar ≤ 1 ∧ 4 ≤ Λ₀ ∧
      ∀ {N Λ : ℕ} (hN : 56033280 ≤ N), Λ₀ ≤ Λ →
      ∃ hΛ : 4 ≤ Λ, ∀ (d : ℝ), 1 ≤ d →
        let hN₀ : 0 < N := (by decide : 0 < (56033280 : ℕ)).trans_le hN
        let A := incidentLabels hN₀ hΛ
        let ℓ := (aStar / 16) / ((Λ : ℝ) ^ 2 * N)
        ∃ (m : ℕ) (c : ℕ → ℝ) (ε₀ : ℝ), 0 < ε₀ ∧ 0 < ℓ ∧
          let r := 2 * m - 2
          inwardCoreResidualStage n accuracy ≤ r ∧ 1 ≤ m ∧ accuracy + 1 ≤ (m : ℝ) ∧
          c 0 = 1 ∧ c 1 = 2 ∧
          (∀ j : ℕ, 0 < j →
            (j : ℝ) * radialStationaryLogCoeff c j = c j - (if j = 1 then 2 else 0)) ∧
          let I := Ioo (0 : ℝ) ε₀
          let ε : I → ℝ := Subtype.val
          let a := fun u => 1 - ε u ^ (1 / 8 : ℝ)
          let D := fun u => ε u ^ (-1 / 256 : ℝ)
          let D₁ := fun u => ε u ^ (-1 / 128 : ℝ)
          let K := fun u => radialCut (ε u)
          let L := fun u => ε u ^ 2 * ℓ
          ∃ exponent : I → ℕ,
            let α := fun u => 2 / ((exponent u : ℝ) - 1)
            let J := fun u => nullSphereRadius (α u * L u)
            (∀ u, Odd (exponent u) ∧ 5 < exponent u ∧
              |(exponent u : ℝ) - (1 + 2 * L u * Real.exp (1 / ε u))| ≤ 1 ∧
              0 < α u ∧ |1 / α u - L u * Real.exp (1 / ε u)| ≤ 1 / 2 ∧
              ε u ≤ 1 ∧ d ≤ D u ∧ 120 * D u ≤ D₁ u ∧ D₁ u ≤ J u ∧
              a u ∈ Ico (1 / 2 : ℝ) 1 ∧ 4 ≤ K u) ∧
            ∃ (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) d)
              (p : ∀ u k, InitialProfile (a u) A ((P u).envelope k))
              (H₀ : ∀ u, InwardSmoothBackground (a u))
              (S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit => (P u).count))
              (v : I → ℝ → ℝ)
              (hD : ∀ u, 1 ≤ D u)
              (ha₀ : ∀ u, 0 ≤ a u)
              (hquarter : ∀ u k (j : AngularIndex N), ∀ t ∈ Ici (a u), ∀ y,
                |angularTemporal N j * incidentAmplitude N Λ ((P u).envelope k) y *
                  burgIntegral (angularDamping N Λ j) t| ≤ 1 / 4),
              (∀ u, History (fun _ : Unit => P u) (fun _ => D₁ u)
                hN₀ hΛ (fun _ => p u) c ℓ r (S u)) ∧
              (∀ u,
                let V := fun k (_ : ℕ) => (H₀ u).chart ((P u).centers k)
                  (P u).chart_pos (P u).chart_lt (P u).chart_inside
                let F := fun k => (p u k).firstInwardInput
                let Gb := radialPotentialCoeff (a u) c ℓ
                let R := fun k => inwardResonantKnownResidual A ℓ 2 (F k) (V k) Gb
                ∃ hR : ∀ k, RapidProfile (a u) univ (R k).representative,
                  let G := fun k => inwardResonantSuccessor A.P A.d Λ A.P_pos A.d_pos ℓ 2
                    (inwardAxialPotentialUpdate A.P A.d Λ 2 (F k) (V k) Gb) (V k) Gb
                    (IncidentLabels.incidentTransportVelocity hN₀ hΛ ((P u).envelope_smooth k)
                      ((P u).envelope_compact k) (hquarter u k) (ha₀ u) (hR k))
                  S u 0 = initial (fun _ : Unit => P u) (fun _ => p u)
                    (fun _ k => G k 1) (fun _ k => G k 2) (fun _ => H₀ u)) ∧
              (∀ u k, resonantModes A.P A.d Λ
                (firstInwardForcing A.P A.d Λ (p u k).F0 (p u k).qIn) = 0) ∧
              (∀ u s, s ≤ r → (S u s).slow () 0 = H₀ u) ∧
              (∀ u,
                let source := globalFirstHeatSource N Λ (P u).centers (P u).envelope
                  (P u).radius_ge_one (hD u)
                inward_adjusted_heat_rule (J u) (D₁ u) (P u).correction 0 source (H₀ u) ∧
                  SolvesInwardSphericalHeat (J u) source (H₀ u)) ∧
              (∀ u s, s ≤ r → SolvesInwardSphericalHeat (J u)
                (inwardStepHeatSource (P u) A c ℓ 2 ((S u s).fast ()) ((S u s).slow ()))
                ((S u s).slow () 0)) ∧
              (∀ n j b s : ℕ, ∃ C ≥ (0 : ℝ),
                (∀ q ≤ r, ∀ u k i, i ≤ q + 2 → ∀ l ≤ n, ∀ w ≤ j, ∀ z : profileDomain (a u),
                  profileSlowWeight (tsupport ((P u).envelope k)) b s z *
                    ((S u q).fast () k i).jetSeminorm l w z ≤ C * D₁ u ^ (8 * i)) ∧
                (∀ q ≤ r, ∀ u i, i ≤ q → ∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ n →
                  ∀ t ≥ a u, ∀ y : UnitSphere,
                    |scaledSphereWord (J u) w (fun x => iteratedDerivWithin l
                      (fun t' => ((S u q).slow () i).value (t', x)) (Ici (a u)) t) y| ≤
                      C * D₁ u ^ (8 * i + 2) / (1 + t / D₁ u ^ 2) ^ b)) ∧
              (∀ n j : ℕ, ∃ Cfast Cheat : ℝ, 0 ≤ Cfast ∧ 0 ≤ Cheat ∧
                ∀ u q, q ≤ r → ∀ k (z : profileDomain (a u)),
                  (kappaDerivation (a u) (((S u q).slow () 0).chart ((P u).centers k)
                    (P u).chart_pos (P u).chart_lt (P u).chart_inside)).jetSeminorm n j z ≤ Cheat ∧
                  (z.val.1 ≤ 2 → ((S u q).fast () k 1).jetSeminorm n j z ≤ Cfast)) ∧
              (∀ j, ∃ C ≥ (0 : ℝ), ∀ u s, s ≤ r →
                ∀ (w : List (Fin 3 × Fin 3)), w.length ≤ j → ∀ y : UnitSphere,
                  |scaledSphereWord (J u) w (fun z : UnitSphere =>
                    (P u).correction z - (J u ^ 2)⁻¹ * sphereLaplacian (fun x : UnitSphere =>
                      ((S u s).slow () 0).value (1, x)) z) y| ≤ C * ε u ^ (1 / 256 : ℝ)) ∧
              (∀ u k (y : UnitSphere), dist y ((P u).centers k) ≤ 3 * D u / J u →
                let x := frameProjection ((P u).centers k) (J u • (y : Space))
                let lam := (P u).envelope k
                2 * ℓ + angularEnvelopeFunctional N Λ (lam x) + (P u).correction y / 2 -
                  (fderiv ℝ (angularFluxX N Λ lam) x (1, 0) +
                    fderiv ℝ (angularFluxY N Λ lam) x (0, 1)) / 4 ≤
                  -(aStar / ((Λ : ℝ) ^ 2 * N)) / 2) ∧
              (∀ u, ContDiff ℝ ∞ (v u) ∧ Function.Odd (v u) ∧ v u 0 = 0 ∧
                deriv (v u) 0 = 2 * (1 - α u) / 3 ∧
                ∀ t, t ≠ 0 → HasDerivAt (v u) (radialField (α u) t (v u t)) t) ∧
              (∀ u,
                let Gb := inwardRadialPotential (α u) (L u) (v u)
                let s : Set ((ℝ × ℝ) × ℝ × Space) := univ ×ˢ (Ici (a u) ×ˢ univ)
                let f := fun z : (ℝ × ℝ) × ℝ × Space => (S u r).physicalPotential (P u) A r
                  (ε u) (K u) Gb (z.2.1, J u • z.2.2, z.1)
                ∃ V : (ℝ × ℝ) × ℝ × Space → ℝ, ContDiff ℝ ∞ V ∧ EqOn V f s ∧
                  (∀ j : ℕ, EqOn (iteratedFDeriv ℝ j V) (iteratedFDerivWithin ℝ j f s) s) ∧
                  (∀ t x θ₂, Function.Periodic (fun θ₁ => V ((θ₁, θ₂), t, x)) (2 * Real.pi)) ∧
                  (∀ t x θ₁, Function.Periodic (fun θ₂ => V ((θ₁, θ₂), t, x)) (2 * Real.pi)) ∧
                  ∀ (Ω : ℝ × ℝ) (τ t : ℝ), a u ≤ t → ∀ x : UnitSphere,
                    phaseGraphRadial (inwardPhaseGraph Ω (ε u) V) (τ, t, (x : Space)) =
                      (S u r).physicalVelocity (P u) A r (ε u) (K u) Gb
                        (t, J u • (x : Space), (τ / ε u) • Ω)) ∧
              (∃ C ≥ (0 : ℝ), ∃ η > (0 : ℝ), η ≤ ε₀ ∧ ∀ u, ε u < η →
                ∀ k ≤ n, ∀ t ∈ Icc (a u) (2 * K u), ∀ y : UnitSphere,
                  (∀ j, 4 * D u / J u < dist y ((P u).centers j)) →
                  let Gb := inwardRadialPotential (α u) (L u) (v u)
                  ‖iteratedFDerivWithin ℝ k (fun z : ℝ × Space =>
                    exteriorSlowModelRhsWithin (P u) (S u r) c ℓ r (ε u) (K u) Gb
                      z.1 (sphereNormalize ((J u)⁻¹ • z.2)))
                    (Icc (a u) (2 * K u) ×ˢ univ) (t, J u • (y : Space))‖ ≤ C * ε u ^ accuracy) ∧
              let Gb := fun u => inwardRadialPotential (α u) (L u) (v u)
              ∃ (g : I → ℝ → ℝ) (V : I → Plane × ℝ × Space → ℝ),
                (∀ u, ContDiff ℝ ∞ (g u) ∧ EqOn (g u) (Gb u) (Ici (a u))) ∧
                (∀ u, ContDiff ℝ ∞ (V u) ∧ EqOn (V u)
                  (fun z => (S u r).physicalPotential (P u) A r (ε u) (K u) (Gb u)
                    (z.2.1, J u • z.2.2, z.1)) (univ ×ˢ (Ici (a u) ×ˢ univ)) ∧
                  (∀ j : ℕ, EqOn (iteratedFDeriv ℝ j (V u)) (iteratedFDerivWithin ℝ j
                    (fun z => (S u r).physicalPotential (P u) A r (ε u) (K u) (Gb u)
                      (z.2.1, J u • z.2.2, z.1)) (univ ×ˢ (Ici (a u) ×ˢ univ)))
                    (univ ×ˢ (Ici (a u) ×ˢ univ))) ∧
                  (∀ t x θ₂, Function.Periodic (fun θ₁ => V u ((θ₁, θ₂), t, x)) (2 * Real.pi)) ∧
                  (∀ t x θ₁, Function.Periodic (fun θ₂ => V u ((θ₁, θ₂), t, x)) (2 * Real.pi)) ∧
                  ∀ (Ω : Plane) (τ t : ℝ), a u ≤ t → ∀ x : UnitSphere,
                    phaseGraphRadial (inwardPhaseGraph Ω (ε u) (V u)) (τ, t, (x : Space)) =
                      (S u r).physicalVelocity (P u) A r (ε u) (K u) (Gb u)
                        (t, J u • (x : Space), (τ / ε u) • Ω)) ∧
                ∃ η > (0 : ℝ), η ≤ ε₀ ∧
                  (∀ u, ε u < η → |2 * deriv (g u) 1 - 1| ≤ (9 * ℓ) * ε u ^ 2) ∧
                  (∀ n, ∃ C ≥ (0 : ℝ), ∀ u, ε u < η → ∀ k (z : Chart), |z.1| ≤ 1 →
                    frameChartPlanarNorm z.2.2 ≤ 4 * D u →
                    (∀ i q, q ∈ (P u).packets i → (d / 10 + 1) / J u ≤
                      dist (frameChartDirection ((P u).centers k) (J u) z.2.2) q) →
                    let ρ := (Λ : ℝ) / (A.P : ℝ) / ε u
                    let R := inwardPacketInitialVelocity ((P u).centers k) (J u) (2 * D u) ρ (g u) (V u)
                    let Q := fun y : Phase =>
                      angularPotential N (incidentAmplitude N Λ ((P u).envelope k) y.2) y.1
                    ‖iteratedFDeriv ℝ n (fun y : Phase =>
                      (R (1, y) - (1 + ε u * fderiv ℝ Q y (angularTime N, 0))) / ε u ^ 2) z.2‖ ≤ C ∧
                    ‖iteratedFDeriv ℝ n (fun y : Chart =>
                      fderiv ℝ R (1 + ε u * y.1, y.2) (1, 0) - 2 * iteratedDeriv 2 (g u)
                        (1 + ε u * y.1)) z‖ ≤ C) ∧
                  let Ind := Σ u : {u : I // ε u < η}, Fin (P u.val).count
                  let e := fun i : Ind => ε i.1.val
                  let ρ := fun i : Ind => (Λ : ℝ) / (A.P : ℝ) / e i
                  let R := fun i : Ind =>
                    inwardPacketInitialVelocity ((P i.1.val).centers i.2)
                      (J i.1.val) (D i.1.val) (ρ i) (g i.1.val) (V i.1.val)
                  let R₀ := fun i : Ind =>
                    inwardPacketInitialVelocity ((P i.1.val).centers i.2)
                      (J i.1.val) (2 * D i.1.val) (ρ i) (g i.1.val) (V i.1.val)
                  let Q₀ := fun i : Ind => fun y : Phase =>
                    angularPotential N (incidentAmplitude N Λ ((P i.1.val).envelope i.2) y.2) y.1
                  let Q := fun i : Ind => inwardPacketInitialQuadratic (D i.1.val) (Q₀ i)
                  ∀ c₀ : ℝ,
                    (∀ n, ∃ C ≥ (0 : ℝ), ∀ i r, |r| ≤ 1 →
                      |iteratedDeriv n (fun t => 2 * iteratedDeriv 2 (g i.1.val) (1 + e i * t)) r| ≤ C) →
                    (∀ n, ∃ C ≥ (1 : ℝ), ∀ i z, ∀ j ≤ n, ‖iteratedFDeriv ℝ j (Q i) z‖ ≤ C) →
                    (∀ i z, e i * |Q i z + c₀| ≤ 1) →
                    ∀ {b : ℝ}, 0 < b → (∀ i r, |r| ≤ 1 → ∀ z, b ≤ R i (1 + e i * r, z)) →
                    (∀ n, ∃ C ≥ (0 : ℝ), ∀ i (z : Phase), frameChartPlanarNorm z.2 ≤ 4 * D i.1.val →
                      dist (frameChartDirection ((P i.1.val).centers i.2) (J i.1.val) z.2)
                        ((P i.1.val).centers i.2) < 3 * D i.1.val / J i.1.val →
                      ‖iteratedFDeriv ℝ n (fun y : Phase =>
                        (R₀ i (1, y) - (1 + e i * fderiv ℝ (Q₀ i) y (angularTime N, 0))) / e i ^ 2) z‖ ≤ C) →
                    (∀ n, ∃ C ≥ (0 : ℝ), ∀ i (z : Chart), |z.1| ≤ 1 →
                      frameChartPlanarNorm z.2.2 ≤ 4 * D i.1.val →
                      dist (frameChartDirection ((P i.1.val).centers i.2) (J i.1.val) z.2.2)
                        ((P i.1.val).centers i.2) < 3 * D i.1.val / J i.1.val →
                      ‖iteratedFDeriv ℝ n (fun y : Chart =>
                        fderiv ℝ (R₀ i) (1 + e i * y.1, y.2) (1, 0) -
                          2 * iteratedDeriv 2 (g i.1.val) (1 + e i * y.1)) z‖ ≤ C) →
                    let H := fun i => inwardInitialCorrector (e i) c₀ N Λ (R i) (Q i)
                    (∀ i, ContDiff ℝ ∞ (H i) ∧ InwardPhasePeriodic (H i) ∧ ∀ y,
                      angularMean (fun θ => H i (θ, y)) = 0 ∧
                      ∀ θ, HasDerivAt (fun t : ℝ => H i (θ + t • angularTime N, y))
                        (inwardQuadraticNormalizedTilt (e i) c₀ (10 * N) Λ
                          (fun p => R i (p.1, (p.2.2, p.2.1))) (fun p => Q i (p.2, p.1)) (y, θ) -
                          angularMean (fun α => inwardQuadraticNormalizedTilt (e i) c₀ (10 * N) Λ
                            (fun p => R i (p.1, (p.2.2, p.2.1))) (fun p => Q i (p.2, p.1)) (y, α))) 0) ∧
                    ∀ n, ∃ C ≥ 0, ∀ i z, ‖iteratedFDeriv ℝ n (H i) z‖ ≤ C := by
  classical
  obtain ⟨aStar, Λ₀, hStar, hStar₁, hΛ₀, hex⟩ := exists_inward_sign_history n accuracy
  refine ⟨aStar, Λ₀, hStar, hStar₁, hΛ₀, ?_⟩
  intro N Λ hN hlarge
  obtain ⟨hΛ, hh⟩ := hex hN hlarge
  refine ⟨hΛ, ?_⟩
  intro d hd hN₀ A ℓ
  obtain ⟨m, c, ε₀, hε₀, hℓ, hstage, hm, hacc, hc, hc₁, hrec, exponent, hscale,
    P, p, H₀, S, v, hD, ha₀, hquarter, hist, hinit, hforcing, hslow₀, hheat, hstepHeat,
    hweighted, hsharp, hword, hlead, hv, hV, hres⟩ := hh d hd
  refine ⟨m, c, ε₀, hε₀, hℓ, hstage, hm, hacc, hc, hc₁, hrec, exponent, hscale,
    P, p, H₀, S, v, hD, ha₀, hquarter, hist, hinit, hforcing, hslow₀, hheat, hstepHeat,
    hweighted, hsharp, hword, hlead, hv, hV, hres, ?_⟩
  let I := Ioo (0 : ℝ) ε₀
  let ε : I → ℝ := Subtype.val
  let a := fun u : I => 1 - ε u ^ (1 / 8 : ℝ)
  let D := fun u : I => ε u ^ (-1 / 256 : ℝ)
  let D₁ := fun u : I => ε u ^ (-1 / 128 : ℝ)
  let L := fun u : I => ε u ^ 2 * ℓ
  let α := fun u : I => 2 / ((exponent u : ℝ) - 1)
  let J := fun u : I => nullSphereRadius (α u * L u)
  let Gb := fun u : I => inwardRadialPotential (α u) (L u) (v u)
  have hε (u : I) : 0 < ε u := u.property.1
  have hε₁ (u : I) : ε u ≤ 1 := (hscale u).2.2.2.2.2.1
  have ha (u : I) : 0 < a u :=
    (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hscale u).2.2.2.2.2.2.2.2.2.1.1
  have hα (u : I) : 0 < α u := (hscale u).2.2.2.1
  have hround (u : I) : |1 / α u - L u * Real.exp (1 / ε u)| ≤ 1 / 2 :=
    (hscale u).2.2.2.2.1
  have hdD (u : I) : d ≤ D u := (hscale u).2.2.2.2.2.2.1
  have hD₁ (u : I) : 1 ≤ D₁ u := by
    have h : 120 * D u ≤ D₁ u := (hscale u).2.2.2.2.2.2.2.1
    calc
      1 ≤ D u := hD u
      _ ≤ 120 * D u := le_mul_of_one_le_left ((zero_le_one.trans (hD u)) : 0 ≤ D u) (by norm_num)
      _ ≤ D₁ u := h
  have hJ (u : I) : 12 * D u ≤ J u := by
    have h : 120 * D u ≤ D₁ u := (hscale u).2.2.2.2.2.2.2.1
    have hh : D₁ u ≤ J u := (hscale u).2.2.2.2.2.2.2.2.1
    exact (mul_le_mul_of_nonneg_right (by norm_num : (12 : ℝ) ≤ 120)
      (zero_le_one.trans (hD u))).trans (h.trans hh)
  have hαhalf (u : I) : α u < 1 / 2 := by
    have hfive : (5 : ℝ) < (exponent u : ℝ) := Nat.cast_lt.mpr (hscale u).2.1
    exact (div_lt_iff₀ (by linarith only [hfive])).2 (by linarith only [hfive])
  have hRad (u : I) := radial_comparison_of_smooth_axis_solution (hα u)
    ((hαhalf u).trans (by norm_num)) (hv u).1 (hv u).2.2.1 (hv u).2.2.2.2
  have hGb (u : I) : ContDiffOn ℝ ∞ (Gb u) (Ici (a u)) :=
    (contDiffOn_inwardRadialPotential (hα u) (mul_pos (pow_pos (hε u) _) hℓ) (hv u).1).mono
      (fun _ ht => (ha u).trans_le ht)
  choose g hg hgEq _ using fun u => exists_contDiff_inward_packet_radial_background (hGb u)
  choose V hVs hVEq hVj hV₁ hV₂ hVphys using hV
  have hbound (i j s : ℕ) : ∃ C ≥ (0 : ℝ), ∀ q ≤ 2 * m - 2,
      ∀ u k l, l ≤ q + 2 → ∀ i' ≤ i, ∀ j' ≤ j, ∀ z : profileDomain (a u),
        profileSlowWeight (tsupport ((P u).envelope k)) 0 s z *
          ((S u q).fast () k l).jetSeminorm i' j' z ≤ C * D₁ u ^ (8 * l) := by
    obtain ⟨C, hC, hb, _⟩ := hweighted i j 0 s
    exact ⟨C, hC, hb⟩
  have hsharp' (i : ℕ) : ∃ C ≥ (0 : ℝ), ∀ u s, s ≤ 2 * m - 2 →
      ∀ k (z : profileDomain (a u)),
        (kappaDerivation (a u) (((S u s).slow () 0).chart ((P u).centers k)
          (P u).chart_pos (P u).chart_lt (P u).chart_inside)).jetSeminorm i 0 z ≤ C := by
    obtain ⟨_, C, _, hC, hb⟩ := hsharp i 0
    exact ⟨C, hC, fun u s hs k z => (hb u s hs k z).1⟩
  have hslow (i : ℕ) : ∃ C ≥ (0 : ℝ), ∀ s ≤ 2 * m - 2, ∀ u j, j ≤ s →
      ∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ i →
        ∀ t ≥ a u, ∀ y : UnitSphere, |scaledSphereWord (J u) w
          (fun x => iteratedDerivWithin l (fun t' => ((S u s).slow () j).value (t', x))
            (Ici (a u)) t) y| ≤ C * D₁ u ^ (8 * j + 2) := by
    obtain ⟨C, hC, _, hb⟩ := hweighted i 0 0 0
    exact ⟨C, hC, fun s hs u j hj l w hw t ht y => by
      simpa only [pow_zero, div_one] using hb s hs u j hj l w hw t ht y⟩
  obtain ⟨η, hη, hbg, hjet⟩ :=
    InwardSequenceStage.History.exists_uniform_inward_exterior_collar_trace_bounds
      P hist hε hε₁ (zero_lt_one.trans_le hd) hdD hD hJ hc hrec hforcing hquarter H₀
      (fun u _ => hinit u) hD₁ (fun _ => by rw [neg_div]) hbound hℓ α v hα hαhalf hround
      (fun u => (hv u).1) (fun u t ht => (hRad u t ht).1) (fun u t ht => (hRad u t ht).2)
      ha hsharp' hslow g V (fun u => ⟨hg u, hgEq u⟩) (fun u => ⟨hVs u, hVEq u⟩)
  refine ⟨g, V, fun u => ⟨hg u, hgEq u⟩,
    fun u => ⟨hVs u, hVEq u, hVj u, hV₁ u, hV₂ u, hVphys u⟩,
    min ε₀ η, lt_min hε₀ hη, min_le_left _ _,
    (fun u hu => hbg u (hu.trans_le (min_le_right _ _))), ?_, ?_⟩
  · intro j
    obtain ⟨C, hC, hh⟩ := hjet j
    exact ⟨C, hC, fun u hu => hh u (hu.trans_le (min_le_right _ _))⟩
  · exact exists_selected_inward_incident_corrector A hN₀ (η := min ε₀ η)
      P g V hD hdD hJ hε hε₁ hℓ hg hVs
      hV₁ hV₂ (fun u hu => hbg u (hu.trans_le (min_le_right _ _))) (fun j => by
        obtain ⟨C, hC, hh⟩ := hjet j
        exact ⟨C, hC, fun u hu => hh u (hu.trans_le (min_le_right _ _))⟩)

end NLW
