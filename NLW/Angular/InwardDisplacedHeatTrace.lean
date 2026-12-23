module

public import NLW.Angular.InwardCommonHistory
public import NLW.Angular.InwardInitialRoundDefect
public import NLW.Angular.InwardVaryTrace
public import NLW.Angular.ChartDilation
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.TangentCone.Prod
import NLW.Angular.UniformPullback
import all NLW.Angular.InwardSpherePatch
import NLW.Angular.InwardMeanError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Displaced potential on the initial inward graph -/

public section

open Set Filter
open scoped ContDiff Topology Pointwise

namespace NLW

local notation "Plane" => ℝ × ℝ
local notation "Phase" => Plane × Plane

private theorem matching_weight_le {ε : ℝ} (he : 0 < ε) (he₁ : ε ≤ 1)
    {m s : ℕ} (hm : 1 ≤ m) (hs : s ≤ 2) :
    ε ^ (m + 2) * (ε ^ (-1 / 128 : ℝ)) ^ (8 * m + s) ≤
      ε ^ (3 : ℕ) * (ε ^ (-1 / 128 : ℝ)) ^ (10 : ℕ) := by
  rw [inward_trace_power_mul_scale_eq he, inward_trace_power_mul_scale_eq he]
  apply Real.rpow_le_rpow_of_exponent_ge he he₁
  push_cast
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hs' : (s : ℝ) ≤ 2 := by exact_mod_cast hs
  linarith only [hm', hs']

private theorem norm_iteratedFDeriv_weighted_matching_sum_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {ε C : ℝ}
    (he : 0 < ε) (he₁ : ε ≤ 1) (hs : s ≤ 2)
    (mmax n : ℕ) (x : E) (f : ℕ → E → ℝ)
    (hf : ∀ m, 1 ≤ m → m ≤ mmax → ContDiff ℝ ∞ (f m))
    (hb : ∀ m, 1 ≤ m → m ≤ mmax →
      ‖iteratedFDeriv ℝ n (f m) x‖ ≤ C * (ε ^ (-1 / 128 : ℝ)) ^ (8 * m + s)) :
    ‖iteratedFDeriv ℝ n (fun y => ∑ j ∈ Finset.range mmax, ε ^ (j + 1 + 2) * f (j + 1) y) x‖ ≤
      (mmax : ℝ) * C * (ε ^ 3 * (ε ^ (-1 / 128 : ℝ)) ^ (10 : ℕ)) := by
  have hfd (j : ℕ) (hj : j ∈ Finset.range mmax) :
      ContDiff ℝ n (fun y => ε ^ (j + 1 + 2) * f (j + 1) y) :=
    (contDiff_const.mul (hf _ (by omega) (Nat.succ_le_of_lt (Finset.mem_range.mp hj)))).of_le
      (by simp)
  rw [iteratedFDeriv_fun_sum_apply (fun j hj => (hfd j hj).contDiffAt)]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j ∈ Finset.range mmax, C * (ε ^ 3 * (ε ^ (-1 / 128 : ℝ)) ^ (10 : ℕ)) := by
      apply Finset.sum_le_sum
      intro j hj
      have hm : j + 1 ≤ mmax := Nat.succ_le_of_lt (Finset.mem_range.mp hj)
      change ‖iteratedFDeriv ℝ n (fun y => (ε ^ (j + 1 + 2)) • f (j + 1) y) x‖ ≤ _
      rw [iteratedFDeriv_const_smul_apply' ((hf _ (by omega) hm).contDiffAt.of_le (by simp)),
        norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg he.le _)]
      have hC : 0 ≤ C := by
        have hh := (norm_nonneg _).trans (hb (j + 1) (by omega) hm)
        exact nonneg_of_mul_nonneg_left hh (pow_pos (Real.rpow_pos_of_pos he _) _)
      calc
        _ ≤ ε ^ (j + 1 + 2) * (C * (ε ^ (-1 / 128 : ℝ)) ^ (8 * (j + 1) + s)) :=
          mul_le_mul_of_nonneg_left (hb _ (by omega) hm) (pow_nonneg he.le _)
        _ = C * (ε ^ (j + 1 + 2) * (ε ^ (-1 / 128 : ℝ)) ^ (8 * (j + 1) + s)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (matching_weight_le he he₁ (m := j + 1) (by omega) hs) hC
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]


/-- Pull the common smooth phase extension into a projection chart, using
the planar cutoff to extend the spatial coordinate past the chart disk. -/
@[expose] noncomputable def inwardPacketPhasePotential
    {D : ℝ} (hD : 0 < D) (p : UnitSphere) (J ρ : ℝ)
    (V : Plane × ℝ × Space → ℝ) (z : ℝ × Phase) : ℝ :=
  let y := z.2.2
  V (z.2.1 - ρ • y, z.1, inwardPlanarCutoffFiveSix hD y • (J⁻¹ • frameChart p J y))

/-- The chart pullback preserves global smoothness of the phase extension. -/
theorem contDiff_inwardPacketPhasePotential {D J : ℝ} (hD : 0 < D) (hJ : 6 * D < J)
    (p : UnitSphere) (ρ : ℝ) {V : Plane × ℝ × Space → ℝ} (hV : ContDiff ℝ ∞ V) :
    ContDiff ℝ ∞ (inwardPacketPhasePotential hD p J ρ V) := by
  let lift := fun y : Plane => inwardPlanarCutoffFiveSix hD y • (J⁻¹ • frameChart p J y)
  have hlift : ContDiff ℝ ∞ lift := by
    rw [contDiff_iff_contDiffAt]
    intro y
    by_cases hy : y ∈ frameChartDisk J
    · exact (contDiff_inwardPlanarCutoffFiveSix hD).contDiffAt.smul
        ((contDiffAt_frameChart p hy).const_smul _)
    · have hs : Continuous frameChartPlanarNorm := by
        unfold frameChartPlanarNorm
        fun_prop
      have hy' : 6 * D < frameChartPlanarNorm y := hJ.trans_le (le_of_not_gt hy)
      apply contDiffAt_const (c := (0 : Space)) |>.congr_of_eventuallyEq
      filter_upwards [(isOpen_lt continuous_const hs).mem_nhds hy'] with z hz
      change inwardPlanarCutoffFiveSix hD z • (J⁻¹ • frameChart p J z) = 0
      rw [inwardPlanarCutoffFiveSix_eq_zero hD hz.le, zero_smul]
  exact hV.comp (((contDiff_fst.comp contDiff_snd).sub
    ((contDiff_snd.comp contDiff_snd).const_smul ρ)).prodMk
      (contDiff_fst.prodMk (hlift.comp (contDiff_snd.comp contDiff_snd))))


namespace InwardSequenceStage

open SlowProfile

variable {ι : Type*} {a J D d D₁ ε : ι → ℝ} {aStar : ℝ} {N Λ M : ℕ}
variable {hN : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ} {ℓ : ℝ}
variable (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))
variable {p : ∀ u k, InitialProfile (a u) (incidentLabels hN hΛ) ((P u).envelope k)}
variable {S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count)}

private theorem matchingFast_slice {a : ℝ} (ha : a ≤ 1)
    {f : InwardTracePoint → ℝ}
    (hf : ContDiffOn ℝ ∞ f ((Ici a ×ˢ (univ : Set ℝ)) ×ˢ univ))
    (n : ℕ) (y θ : Plane) :
    ContDiff ℝ ∞ (fun x => f ((1, 0), (x, θ))) ∧
    ‖iteratedFDeriv ℝ n (fun x => f ((1, 0), (x, θ))) y‖ ≤
      ‖iteratedFDerivWithin ℝ n f ((Ici a ×ˢ (univ : Set ℝ)) ×ˢ univ)
        ((1, 0), (y, θ))‖ := by
  let t : Set InwardTracePoint := (Ici a ×ˢ univ) ×ˢ univ
  let L : Plane →L[ℝ] InwardTracePoint :=
    (ContinuousLinearMap.inr ℝ (ℝ × ℝ) _).comp (ContinuousLinearMap.inl ℝ Plane Plane)
  let b : InwardTracePoint := ((1, 0), (0, θ))
  let g := fun w : InwardTracePoint => f (w + b)
  let s := (fun w : InwardTracePoint => w + b) ⁻¹' t
  have hs : s = (Ici (a - 1) ×ˢ (univ : Set ℝ)) ×ˢ univ := by
    ext w
    change (((w.1.1 + 1, w.1.2 + 0), w.2 + (0, θ)) ∈ t) ↔
      w ∈ (Ici (a - 1) ×ˢ (univ : Set ℝ)) ×ˢ univ
    simp [t]
  have hpre : L ⁻¹' s = univ := by
    rw [hs]
    ext x
    change ((0 : ℝ) ∈ Ici (a - 1) ∧ (0 : ℝ) ∈ univ) ∧
      (x, (0 : Plane)) ∈ univ ↔ x ∈ univ
    simp [sub_nonpos.mpr ha]
  have hg : ContDiffOn ℝ ∞ g s :=
    hf.comp (contDiff_id.add contDiff_const).contDiffOn (mapsTo_preimage _ _)
  have hL (x : Plane) : L x + b = ((1, 0), (x, θ)) := by
    change ((0 + 1, 0 + 0), (x + 0, 0 + θ)) = _
    simp only [zero_add, add_zero]
  have hslice : g ∘ L = fun x => f ((1, 0), (x, θ)) :=
    funext fun x => congrArg f (hL x)
  refine ⟨by rw [← hslice, ← contDiffOn_univ, ← hpre]; exact hg.comp_continuousLinearMap L, ?_⟩
  have hd := L.iteratedFDerivWithin_comp_right hg
    (hs ▸ (show UniqueDiffOn ℝ ((Ici (a - 1) ×ˢ (univ : Set ℝ)) ×ˢ
      (univ : Set InwardTraceParameters)) from
      ((uniqueDiffOn_Ici _).prod uniqueDiffOn_univ).prod uniqueDiffOn_univ))
    (hpre ▸ uniqueDiffOn_univ) (show y ∈ L ⁻¹' s by rw [hpre]; trivial)
    (show (n : ℕ∞ω) ≤ ∞ by simp)
  have hshift : b +ᵥ s = t := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      change b + z ∈ t
      rwa [add_comm]
    · intro hw
      exact ⟨w - b, show (w - b) + b ∈ t by rwa [sub_add_cancel], by
        change b + (w - b) = w
        abel⟩
  rw [hpre, iteratedFDerivWithin_univ, hslice, show g = (fun w => f (w + b)) from rfl,
    iteratedFDerivWithin_comp_add_right, hshift, hL] at hd
  rw [hd]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hn : ‖L‖ ≤ 1 := by
    unfold L
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_inr_le_one ℝ (ℝ × ℝ) _)
        (norm_nonneg _)).trans (by simpa only [one_mul] using
          ContinuousLinearMap.norm_inl_le_one ℝ Plane Plane))
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hn)

/-- The leading fast potential of the common history has zero torus mean at
the matching radius and axial coordinate zero. -/
theorem History.angularMean_fastTrace_zero_at_one
    (hist : ∀ u, History (fun _ : Unit ↦ P u) (fun _ ↦ D₁ u) hN hΛ
      (fun _ ↦ p u) c ℓ M (S u))
    (u : ι) (ha : a u ≤ 1) (k : Fin (P u).count) (y : Plane) :
    angularMean (fun θ => fastTrace P (incidentLabels hN hΛ).d (S u M) k 0
      ((1, 0), (y, θ))) = 0 := by
  have hc := ((hist u).bounds M le_rfl).leading () k
  let z : profileDomain (a u) := ⟨(1, y), ha, mem_univ _⟩
  have hrep : ((S u M).fast () k 0).representative (1, y) = ((p u k).F0 z : WaveLattice → ℂ) := by
    rw [hc]
    exact funext ((p u k).F0.representative_apply z)
  apply Complex.ofReal_injective
  rw [← angular_mean_complex_ofReal]
  simp only [fastTrace, hrep, Complex.ofReal_zero]
  have he (θ : Plane) :
      ((latticeReconstruct (incidentLabels hN hΛ).d ((p u k).F0 z) θ 0).re : ℂ) =
        latticeReconstruct (incidentLabels hN hΛ).d ((p u k).F0 z) θ 0 := by
    apply Complex.ext
    · rfl
    · simpa only [Complex.ofReal_im] using ((p u k).im_reconstruct_F0 z θ 0).symm
  simp_rw [he]
  exact (p u k).angular_mean_reconstruct_F0 z 0

/-- The real, slowly varying coefficient at the matching slice of a packet. -/
@[expose] noncomputable def chartMatchingSlow {u : ι}
    (T : InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count))
    (k : Fin (P u).count) (m : ℕ) (y : Plane) : ℝ :=
  (inwardChartSlowPotential ((P u).centers k) (J u) (P u).chart_pos (P u).chart_lt
    (fun z ↦ (((T.slow () m).value z) : ℂ)) (1, y)).re

private theorem contDiff_chartMatchingSlow {u : ι}
    (T : InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count))
    (ha : a u ≤ 1) (k : Fin (P u).count) (m : ℕ) :
    ContDiff ℝ ∞ (chartMatchingSlow P T k m) := by
  have h := contDiffOn_inwardChartSlowPotential ((P u).centers k)
    (P u).chart_pos (P u).chart_lt (P u).chart_inside
    (Complex.ofRealCLM.contDiff.comp_contDiffOn (T.slow () m).smooth)
  exact Complex.reCLM.contDiff.comp
    (h.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun x => ⟨ha, mem_univ x⟩))

private theorem History.contDiff_fastTrace_matching
    (hist : ∀ u, History (fun _ : Unit ↦ P u) (fun _ ↦ D₁ u) hN hΛ
      (fun _ ↦ p u) c ℓ M (S u))
    (u : ι) (ha₀ : 0 ≤ a u) (ha : a u ≤ 1) (k : Fin (P u).count)
    (m : ℕ) (hm : m ≤ M + 2) :
    ContDiff ℝ ∞ (fun z : Phase =>
      fastTrace P (incidentLabels hN hΛ).d (S u M) k m ((1, 0), (z.2, z.1))) := by
  have hF := ((hist u).bounds M le_rfl).rapid_sphere_fast (P u) (S u M) ha₀ k hm
  have h := RapidProfile.contDiffOn_and_norm_iteratedFDerivWithin_inward_reconstruct hF
    (incidentLabels hN hΛ).d
  exact h.1.comp_contDiff (contDiff_const.prodMk (contDiff_snd.prodMk contDiff_fst))
    (fun _ => ⟨⟨ha, mem_univ _⟩, mem_univ _⟩)

private theorem chartMatchingSlow_eq_value {u : ι}
    (T : InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count))
    (k : Fin (P u).count) (m : ℕ) (y : Plane)
    (hy : y ∈ frameChartDisk (J u)) (hy₅ : frameChartPlanarNorm y ≤ 5 * D u) :
    chartMatchingSlow P T k m y =
      (T.slow () m).value (1, (frameChartDirection ((P u).centers k) (J u) y : Space)) := by
  have hJ : 0 < J u := zero_lt_one.trans_le (P u).radius_ge_one
  have hD : 0 < D u := by linarith only [(P u).chart_pos]
  have hw : (frameChartDirection ((P u).centers k) (J u) y : Space) =
      (J u)⁻¹ • frameChart ((P u).centers k) (J u) y :=
    coe_sphereNormalize_frameChart _ hJ hy.le
  rw [hw]
  change ((inwardPlanarCutoffFiveSix hD y : ℂ) *
    ((T.slow () m).value (1, (J u)⁻¹ • frameChart ((P u).centers k) (J u) y) : ℂ)).re = _
  rw [inwardPlanarCutoffFiveSix_eq_one hD hy₅, Complex.ofReal_one, one_mul, Complex.ofReal_re]

private theorem sphereChartFast_at_one {u : ι}
    (T : InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count))
    (A : IncidentLabels N Λ) (r : ℕ) (e : ℝ)
    (k : Fin (P u).count) (y θ : Plane) (hy : y ∈ frameChartDisk (J u)) :
    T.sphereChartFast (P u) A r e k
      (1, (frameChartDirection ((P u).centers k) (J u) y : Space),
        θ - ((Λ : ℝ) / (A.P : ℝ) / e) • y) =
      ∑ m ∈ Finset.range (r + 3), e ^ (m + 2) * fastTrace P A.d T k m ((1, 0), (y, θ)) := by
  have hJ : 0 < J u := zero_lt_one.trans_le (P u).radius_ge_one
  have hv : frameProjection ((P u).centers k)
      (J u • (frameChartDirection ((P u).centers k) (J u) y : Space)) = y := by
    rw [smul_frameChartDirection hJ _ hy, frameProjection_frameChart]
  simp only [sphereChartFast, hv, sub_add_cancel, sub_self, zero_div, fastTrace]

/-- On the chord core, in independent angular coordinates, the matching slice
of the physical potential is the radial value plus the slow and fast sums.
The angular argument passed to the spherical patch removes its chart shift. -/
theorem physicalPotential_at_one_eq_chartMatching {u : ι}
    (T : InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count))
    (A : IncidentLabels N Λ) (r : ℕ) (e K : ℝ) (Gb : ℝ → ℝ)
    (k : Fin (P u).count) (y θ : Plane) (hK : 4 ≤ K)
    (hy : y ∈ frameChartDisk (J u)) (hy₅ : frameChartPlanarNorm y ≤ 5 * D u)
    (hcore : dist (frameChartDirection ((P u).centers k) (J u) y) ((P u).centers k) ≤
      3 * D u / J u) :
    let v := frameChartDirection ((P u).centers k) (J u) y
    let ψ := θ - ((Λ : ℝ) / (A.P : ℝ) / e) • y
    T.physicalPotential (P u) A r e K Gb (1, J u • (v : Space), ψ) =
      Gb 1 + ((∑ m ∈ Finset.range (r + 1), e ^ (m + 2) * chartMatchingSlow P T k m y) +
        ∑ m ∈ Finset.range (r + 3), e ^ (m + 2) * fastTrace P A.d T k m ((1, 0), (y, θ))) := by
  intro v ψ
  have hK₀ : 0 < K := by linarith only [hK]
  have hcut : inwardRadialCutoff (1 / K) = 1 :=
    inwardRadialCutoff_eq_one ((div_le_iff₀ hK₀).2 (by linarith only [hK]))
  have hp := T.physicalPotential_smul (P u) A r e K Gb 1 v ψ
  change _ = Gb 1 + inwardRadialCutoff (1 / K) *
    T.sphereCorrection (P u) A r e (1, (v : Space), ψ) at hp
  rw [hcut, one_mul] at hp
  have hc := T.sphereCorrection_eq_add_chartFast (P u) A r e k (1, (v : Space), ψ) hcore
  have hs : T.sphereSlow (P u) r e (1, (v : Space), ψ) =
      ∑ m ∈ Finset.range (r + 1), e ^ (m + 2) * chartMatchingSlow P T k m y := by
    rw [sphereSlow]
    exact Finset.sum_congr rfl fun m _ => congrArg (fun z => e ^ (m + 2) * z)
      (chartMatchingSlow_eq_value P T k m y hy hy₅).symm
  exact hp.trans (congrArg (Gb 1 + ·) (hc.trans (congrArg₂ (· + ·) hs
    (sphereChartFast_at_one P T A r e k y θ hy))))

/-- On the inner projection disk the pullback of the smooth common
phase extension equals the physical potential throughout the closed slab. -/
theorem inwardPacketPhasePotential_eq_physicalPotential {u : ι}
    (T : InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count))
    (A : IncidentLabels N Λ) (r : ℕ) (e K : ℝ) (Gb : ℝ → ℝ) (k : Fin (P u).count)
    {V : Plane × ℝ × Space → ℝ}
    (hV : EqOn V (fun z => T.physicalPotential (P u) A r e K Gb (z.2.1, J u • z.2.2, z.1))
      ((univ : Set Plane) ×ˢ (Ici (a u) ×ˢ (univ : Set Space))))
    (hD : 0 < D u) {t : ℝ} (ht : a u ≤ t) {y : Plane}
    (hy : y ∈ frameChartDisk (J u)) (hy₅ : frameChartPlanarNorm y ≤ 5 * D u) (θ : Plane) :
    let ρ := ((Λ : ℝ) / (A.P : ℝ) / e)
    inwardPacketPhasePotential hD ((P u).centers k) (J u) ρ V (t, (θ, y)) =
      T.physicalPotential (P u) A r e K Gb
        (t, J u • (frameChartDirection ((P u).centers k) (J u) y : Space), θ - ρ • y) := by
  intro ρ
  have hJ : 0 < J u := zero_lt_one.trans_le (P u).radius_ge_one
  have he : (frameChartDirection ((P u).centers k) (J u) y : Space) =
      (J u)⁻¹ • frameChart ((P u).centers k) (J u) y :=
    coe_sphereNormalize_frameChart _ hJ hy.le
  unfold inwardPacketPhasePotential
  dsimp only
  rw [inwardPlanarCutoffFiveSix_eq_one hD hy₅, one_smul, ← he]
  exact hV ⟨mem_univ _, ht, mem_univ _⟩

/-- Differentiating the packet phase potential at fixed angular and slow
coordinates gives the physical history velocity, including at the start
of the closed radial slab. -/
theorem two_mul_fderiv_inwardPacketPhasePotential_eq_physicalVelocity {u : ι}
    (T : InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count))
    (A : IncidentLabels N Λ) (r : ℕ) (e K : ℝ) (Gb : ℝ → ℝ) (k : Fin (P u).count)
    {V : Plane × ℝ × Space → ℝ} (hVs : ContDiff ℝ ∞ V)
    (hV : EqOn V (fun z => T.physicalPotential (P u) A r e K Gb (z.2.1, J u • z.2.2, z.1))
      ((univ : Set Plane) ×ˢ (Ici (a u) ×ˢ (univ : Set Space))))
    (hGb : ContDiffOn ℝ ∞ Gb (Ici (a u)))
    (hfast : ∀ k j, j ≤ r + 2 → RapidProfile (a u) univ (T.fast () k j).representative)
    (hD : 0 < D u) {t : ℝ} (ht : a u ≤ t) {y : Plane}
    (hy : y ∈ frameChartDisk (J u)) (hy₅ : frameChartPlanarNorm y ≤ 5 * D u) (θ : Plane) :
    let ρ := ((Λ : ℝ) / (A.P : ℝ) / e)
    let G := inwardPacketPhasePotential hD ((P u).centers k) (J u) ρ V
    2 * fderiv ℝ G (t, (θ, y)) (1, 0) =
      T.physicalVelocity (P u) A r e K Gb
        (t, J u • (frameChartDirection ((P u).centers k) (J u) y : Space), θ - ρ • y) := by
  intro ρ G
  have hG : ContDiff ℝ ∞ G :=
    contDiff_inwardPacketPhasePotential hD (P u).chart_inside _ ρ hVs
  have hslice : HasDerivAt (fun s : ℝ => (s, (θ, y))) ((1 : ℝ), (0 : Phase)) t :=
    (hasDerivAt_id t).prodMk (hasDerivAt_const t (θ, y))
  have hd := ((hG.differentiable (by simp) (t, (θ, y))).hasFDerivAt.comp_hasDerivAt t
    hslice).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici (a u) t ht)
  let z := (J u • (frameChartDirection ((P u).centers k) (J u) y : Space), θ - ρ • y)
  change _ = inwardGraphRadial (a u) (T.physicalPotential (P u) A r e K Gb) (t, z)
  rw [inwardGraphRadial_eq_derivWithin (T.contDiffOn_physicalPotential (P u) A r e K hGb hfast) ht,
    ← hd]
  apply congrArg (2 * ·)
  symm
  apply derivWithin_congr
  · exact fun s hs =>
      (inwardPacketPhasePotential_eq_physicalPotential P T A r e K Gb k hV hD hs hy hy₅ θ).symm
  · exact (inwardPacketPhasePotential_eq_physicalPotential P T A r e K Gb k hV hD ht hy hy₅ θ).symm

/-- The retained slow potential at radius one has the sharp tail scale
after removal of the first heat coefficient. -/
theorem exists_norm_iteratedFDeriv_chartMatchingSlow_tail_le
    (ha : ∀ u, a u ≤ 1) (hD : ∀ u, 1 ≤ D u) (hJ : ∀ u, 12 * D u ≤ J u)
    (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1)
    (hscale : ∀ u, D₁ u = ε u ^ (-1 / 128 : ℝ))
    (hjet : ∀ n, ∃ C ≥ (0 : ℝ), ∀ u m, m ≤ M →
      ∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ n → ∀ t ≥ a u, ∀ x : UnitSphere,
        |scaledSphereWord (J u) w (fun z ↦ iteratedDerivWithin l
          (fun s ↦ ((S u M).slow () m).value (s, z)) (Ici (a u)) t) x| ≤
          C * D₁ u ^ (8 * m + 2))
    (hheat : ∀ n, ∃ C ≥ (0 : ℝ), ∀ u l, 1 ≤ l →
      ∀ (w : List (Fin 3 × Fin 3)), l + w.length ≤ n → ∀ t ≥ a u, ∀ x : UnitSphere,
        |scaledSphereWord (J u) w (fun z ↦ iteratedDerivWithin l
          (fun s ↦ ((S u M).slow () 0).value (s, z)) (Ici (a u)) t) x| ≤ C)
    (n : ℕ) :
    ∃ C ≥ 0, ∀ u k y,
      ‖iteratedFDeriv ℝ n (fun x => ∑ j ∈ Finset.range M,
        ε u ^ (j + 1 + 2) * chartMatchingSlow P (S u M) k (j + 1) x) y‖ ≤
        C * (ε u ^ 3 * D₁ u ^ 10) := by
  have hD₁ (u : ι) : 1 ≤ D₁ u := by
    rw [hscale]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hε u) (hε₁ u) (by norm_num)
  obtain ⟨C, hC, hbound⟩ :=
    exists_uniform_mixed_chartSlowTrace_jets P (S := S) hD hJ hD₁ hjet hheat n 0
  refine ⟨M * (‖Complex.reCLM‖ * C), by positivity, fun u k y => ?_⟩
  let f (m : ℕ) := fun x : Plane => inwardChartSlowPotential ((P u).centers k) (J u)
    (P u).chart_pos (P u).chart_lt (fun z ↦ ((((S u M).slow () m).value z : ℝ) : ℂ)) (1, x)
  have hf (m : ℕ) : ContDiff ℝ ∞ (f m) := by
    have hV := contDiffOn_inwardChartSlowPotential ((P u).centers k)
      (P u).chart_pos (P u).chart_lt (P u).chart_inside
      (Complex.ofRealCLM.contDiff.comp_contDiffOn ((S u M).slow () m).smooth)
    exact hV.comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun x => ⟨ha u, mem_univ x⟩)
  rw [hscale]
  apply norm_iteratedFDeriv_weighted_matching_sum_le (s := 2) (hε u) (hε₁ u) le_rfl
  · exact fun m _ _ => Complex.reCLM.contDiff.comp (hf m)
  · intro m _ hm
    change ‖iteratedFDeriv ℝ n (Complex.reCLM ∘ f m) y‖ ≤ _
    refine (Complex.reCLM.norm_iteratedFDeriv_comp_left (hf m).contDiffAt (by simp)).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have h := (hbound u k m hm 1 (ha u) y).1
    simpa only [iteratedDerivWithin_zero, show ¬ (1 : ℕ) ≤ 0 by omega, and_false, ite_false, hscale, f] using h

private theorem History.exists_matchingFast_slice_jets
    (hist : ∀ u, History (fun _ : Unit ↦ P u) (fun _ ↦ D₁ u) hN hΛ
      (fun _ ↦ p u) c ℓ M (S u))
    (ha₀ : ∀ u, 0 ≤ a u) (ha : ∀ u, a u ≤ 1)
    (hjet : ∀ n, ∃ C ≥ (0 : ℝ), ∀ u k m, m ≤ M + 2 →
      ∀ l ≤ n, ∀ j ≤ n, ∀ z : profileDomain (a u),
        ((S u M).fast () k m).jetSeminorm l j z ≤ C * D₁ u ^ (8 * m))
    (n : ℕ) :
    ∃ C ≥ 0, ∀ u k m, m ≤ M + 2 → ∀ θ y,
      ‖iteratedFDeriv ℝ n (fun x => fastTrace P (incidentLabels hN hΛ).d (S u M) k
        m ((1, 0), (x, θ))) y‖ ≤ C * D₁ u ^ (8 * m) := by
  obtain ⟨C, hC, hbound⟩ := hjet n
  let W : ℝ := ∑ i ∈ Finset.range (n + 1), ((n.choose i : ℝ) * 3 ^ (n - i))
  have hW : 0 ≤ W := Finset.sum_nonneg (fun _ _ => by positivity)
  refine ⟨W * C, mul_nonneg hW hC, ?_⟩
  intro u k m hm θ y
  let f := fastTrace P (incidentLabels hN hΛ).d (S u M) k m
  have hrapid := ((hist u).bounds M le_rfl).rapid_sphere_fast (P u) (S u M) (ha₀ u) k hm
  have hrec := RapidProfile.contDiffOn_and_norm_iteratedFDerivWithin_inward_reconstruct
    hrapid (incidentLabels hN hΛ).d
  let s : Set InwardTracePoint := (Ici (a u) ×ˢ univ) ×ˢ univ
  let w : InwardTracePoint := ((1, 0), (y, θ))
  have hw : w ∈ s := ⟨⟨ha u, mem_univ _⟩, mem_univ _⟩
  have hfs : ContDiffOn ℝ ∞ f s := hrec.1
  let z : profileDomain (a u) := ⟨(1, y), ha u, mem_univ _⟩
  have ht : (∑ i ∈ Finset.range (n + 1), ((n.choose i : ℝ) * 3 ^ (n - i)) *
      ((S u M).fast () k m).jetSeminorm i (n - i) z) ≤ W * C * D₁ u ^ (8 * m) := by
    rw [mul_assoc, show W = _ from rfl, Finset.sum_mul]
    exact Finset.sum_le_sum fun j hj =>
      mul_le_mul_of_nonneg_left
        (hbound u k m hm j (Finset.mem_range_succ_iff.mp hj) (n - j) (Nat.sub_le _ _) z)
        (by positivity)
  exact (matchingFast_slice (ha u) hfs n y θ).2.trans ((hrec.2 n w hw).trans ht)

/-- Weighted reconstruction on the independent torus coordinates bounds
the retained fast tail on the matching slice, including the partial top term. -/
theorem History.exists_norm_iteratedFDeriv_fastTrace_matching_tail_le
    (hist : ∀ u, History (fun _ : Unit ↦ P u) (fun _ ↦ D₁ u) hN hΛ
      (fun _ ↦ p u) c ℓ M (S u))
    (ha₀ : ∀ u, 0 ≤ a u) (ha : ∀ u, a u ≤ 1)
    (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1)
    (hscale : ∀ u, D₁ u = ε u ^ (-1 / 128 : ℝ))
    (hjet : ∀ n, ∃ C ≥ (0 : ℝ), ∀ u k m, m ≤ M + 2 →
      ∀ l ≤ n, ∀ j ≤ n, ∀ z : profileDomain (a u),
        ((S u M).fast () k m).jetSeminorm l j z ≤ C * D₁ u ^ (8 * m))
    (n : ℕ) :
    ∃ C ≥ 0, ∀ u k θ y,
      ‖iteratedFDeriv ℝ n (fun x => ∑ j ∈ Finset.range (M + 2),
        ε u ^ (j + 1 + 2) * fastTrace P (incidentLabels hN hΛ).d (S u M) k
          (j + 1) ((1, 0), (x, θ))) y‖ ≤ C * (ε u ^ 3 * D₁ u ^ 10) := by
  obtain ⟨C, hC, hbound⟩ := History.exists_matchingFast_slice_jets P hist ha₀ ha hjet n
  refine ⟨(M + 2 : ℕ) * C, mul_nonneg (Nat.cast_nonneg _) hC, ?_⟩
  intro u k θ y
  let f (m : ℕ) := fun x : Plane => fastTrace P (incidentLabels hN hΛ).d (S u M) k m
    ((1, 0), (x, θ))
  have hf (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ M + 2) : ContDiff ℝ ∞ (f m) :=
    (History.contDiff_fastTrace_matching P hist u (ha₀ u) (ha u) k m hm').comp
      (contDiff_const.prodMk contDiff_id)
  have hb (m : ℕ) (hm : 1 ≤ m) (hm' : m ≤ M + 2) :
      ‖iteratedFDeriv ℝ n (f m) y‖ ≤ C * (ε u ^ (-1 / 128 : ℝ)) ^ (8 * m + 0) := by
    rw [add_zero, ← hscale u]
    exact hbound u k m hm' θ y
  have h := norm_iteratedFDeriv_weighted_matching_sum_le (s := 0) (hε u) (hε₁ u)
    (by omega) (M + 2) n y f hf hb
  rw [← hscale u] at h
  exact h

/-- If the phase potential is pulled back from the common physical history
on a neighborhood of the chart point, its exact matching remainder has
the sum of the slow and weighted fast tail bounds. -/
theorem norm_iteratedFDeriv_matching_remainder_le
    {u : ι} {e K : ℝ} {Gb : ℝ → ℝ} {G : ℝ × Phase → ℝ}
    (T : InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count))
    (A : IncidentLabels N Λ) (r : ℕ) (k : Fin (P u).count)
    (hK : 4 ≤ K) (n : ℕ) (x θ : Plane) {Cs Cf : ℝ}
    (hchart : ∀ᶠ y in 𝓝 x,
      y ∈ frameChartDisk (J u) ∧ frameChartPlanarNorm y ≤ 5 * D u ∧
      dist (frameChartDirection ((P u).centers k) (J u) y) ((P u).centers k) ≤ 3 * D u / J u)
    (hG : ∀ᶠ y in 𝓝 x, G (1, (θ, y)) = T.physicalPotential (P u) A r e K Gb
      (1, J u • (frameChartDirection ((P u).centers k) (J u) y : Space),
        θ - ((Λ : ℝ) / (A.P : ℝ) / e) • y)) :
    let F := fun m (y : Plane) => fastTrace P A.d T k m ((1, 0), (y, θ))
    let H := chartMatchingSlow P T k
    let Ts := fun y => ∑ j ∈ Finset.range r, e ^ (j + 1 + 2) * H (j + 1) y
    let Tf := fun y => ∑ j ∈ Finset.range (r + 2), e ^ (j + 1 + 2) * F (j + 1) y
    ContDiff ℝ ∞ Ts → ContDiff ℝ ∞ Tf →
    ‖iteratedFDeriv ℝ n Ts x‖ ≤ Cs → ‖iteratedFDeriv ℝ n Tf x‖ ≤ Cf →
    ‖iteratedFDeriv ℝ n
      (fun y => G (1, (θ, y)) - (Gb 1 + e ^ 2 * (H 0 y + F 0 y))) x‖ ≤ Cs + Cf := by
  intro F H Ts Tf hTs hTf hs hf
  have heq : (fun y => G (1, (θ, y)) - (Gb 1 + e ^ 2 * (H 0 y + F 0 y))) =ᶠ[𝓝 x]
      fun y => Ts y + Tf y := by
    filter_upwards [hchart, hG] with y hy hGy
    rw [hGy, physicalPotential_at_one_eq_chartMatching P T A r e K Gb k y θ hK hy.1 hy.2.1 hy.2.2,
      Finset.sum_range_succ', show r + 3 = (r + 2) + 1 by omega, Finset.sum_range_succ']
    change Gb 1 + (Ts y + e ^ 2 * H 0 y + (Tf y + e ^ 2 * F 0 y)) -
      (Gb 1 + e ^ 2 * (H 0 y + F 0 y)) = Ts y + Tf y
    ring
  rw [(heq.iteratedFDeriv (𝕜 := ℝ) n).eq_of_nhds,
    fun_iteratedFDeriv_add (hTs.of_le (by simp)) (hTf.of_le (by simp))]
  exact (norm_add_le _ _).trans (add_le_add hs hf)



/-- The common history's radius-one expansion has a smooth exact remainder.
At each point where the potential agrees locally with the physical chart,
the slow jets of the remainder have the sharp scale. -/
theorem History.exists_inward_matching_remainder
    (hist : ∀ u, History (fun _ : Unit ↦ P u) (fun _ ↦ D₁ u) hN hΛ
      (fun _ ↦ p u) c ℓ M (S u))
    (ha₀ : ∀ u, 0 ≤ a u) (ha : ∀ u, a u ≤ 1)
    (hD : ∀ u, 1 ≤ D u) (hJ : ∀ u, 12 * D u ≤ J u)
    (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1)
    (hscale : ∀ u, D₁ u = ε u ^ (-1 / 128 : ℝ))
    (hslow : ∀ n, ∃ C ≥ (0 : ℝ), ∀ u m, m ≤ M →
      ∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ n → ∀ t ≥ a u, ∀ x : UnitSphere,
        |scaledSphereWord (J u) w (fun z ↦ iteratedDerivWithin l
          (fun s ↦ ((S u M).slow () m).value (s, z)) (Ici (a u)) t) x| ≤ C * D₁ u ^ (8 * m + 2))
    (hheat : ∀ n, ∃ C ≥ (0 : ℝ), ∀ u l, 1 ≤ l →
      ∀ (w : List (Fin 3 × Fin 3)), l + w.length ≤ n → ∀ t ≥ a u, ∀ x : UnitSphere,
        |scaledSphereWord (J u) w (fun z ↦ iteratedDerivWithin l
          (fun s ↦ ((S u M).slow () 0).value (s, z)) (Ici (a u)) t) x| ≤ C)
    (hfast : ∀ n, ∃ C ≥ (0 : ℝ), ∀ u k m, m ≤ M + 2 →
      ∀ l ≤ n, ∀ j ≤ n, ∀ z : profileDomain (a u),
        ((S u M).fast () k m).jetSeminorm l j z ≤ C * D₁ u ^ (8 * m))
    (n : ℕ) :
    ∃ C ≥ 0, ∀ u (k : Fin (P u).count) (K : ℝ) (Gb : ℝ → ℝ)
      (G : ℝ × Phase → ℝ), 4 ≤ K → ContDiff ℝ ∞ G →
      let A := incidentLabels hN hΛ
      let H₀ := chartMatchingSlow P (S u M) k 0
      let F₀ := fun z : Phase => fastTrace P A.d (S u M) k 0 ((1, 0), (z.2, z.1))
      let T := fun z : Phase => G (1, z) - (Gb 1 + ε u ^ 2 * (H₀ z.2 + F₀ z))
      ContDiff ℝ ∞ H₀ ∧ ContDiff ℝ ∞ F₀ ∧ ContDiff ℝ ∞ T ∧
      (∀ y, angularMean (fun θ => F₀ (θ, y)) = 0) ∧
      (∀ z, G (1, z) = Gb 1 + ε u ^ 2 * (H₀ z.2 + F₀ z) + T z) ∧
      ∀ x θ : Plane,
        (∀ᶠ y in 𝓝 x, y ∈ frameChartDisk (J u) ∧ frameChartPlanarNorm y ≤ 5 * D u ∧
          dist (frameChartDirection ((P u).centers k) (J u) y) ((P u).centers k) ≤ 3 * D u / J u) →
        (∀ᶠ y in 𝓝 x, G (1, (θ, y)) = (S u M).physicalPotential (P u) A M (ε u) K Gb
          (1, J u • (frameChartDirection ((P u).centers k) (J u) y : Space),
            θ - ((Λ : ℝ) / (A.P : ℝ) / ε u) • y)) →
        ∀ j ≤ n, ‖iteratedFDeriv ℝ j (fun y => T (θ, y)) x‖ ≤ C * (ε u ^ 3 * D₁ u ^ 10) := by
  choose Cs hCs hs using fun j => exists_norm_iteratedFDeriv_chartMatchingSlow_tail_le P
    ha hD hJ hε hε₁ hscale hslow hheat j
  choose Cf hCf hf using fun j => History.exists_norm_iteratedFDeriv_fastTrace_matching_tail_le P
    hist ha₀ ha hε hε₁ hscale hfast j
  let C := ∑ j ∈ Finset.range (n + 1), (Cs j + Cf j)
  have hC (j : ℕ) (hj : j ≤ n) : Cs j + Cf j ≤ C :=
    Finset.single_le_sum (fun i _ => add_nonneg (hCs i) (hCf i))
      (Finset.mem_range_succ_iff.mpr hj)
  refine ⟨C, Finset.sum_nonneg (fun j _ => add_nonneg (hCs j) (hCf j)), ?_⟩
  intro u k K Gb G hK hG A H₀ F₀ T
  have hH (j : ℕ) := contDiff_chartMatchingSlow P (S u M) (ha u) k j
  have hF (j : ℕ) (hj : j ≤ M + 2) :=
    History.contDiff_fastTrace_matching P hist u (ha₀ u) (ha u) k j hj
  have hT : ContDiff ℝ ∞ T :=
    (hG.comp (contDiff_const.prodMk contDiff_id)).sub
      (contDiff_const.add (contDiff_const.mul (((hH 0).comp contDiff_snd).add (hF 0 (by omega)))))
  refine ⟨hH 0, hF 0 (by omega), hT, History.angularMean_fastTrace_zero_at_one P hist u (ha u) k,
    fun z => by dsimp only [T]; ring, ?_⟩
  intro x θ hchart hphys j hj
  have ht := norm_iteratedFDeriv_matching_remainder_le P (S u M) A M k hK j x θ hchart hphys
    (ContDiff.sum fun i _ => contDiff_const.mul (hH (i + 1)))
    (ContDiff.sum fun i hi => contDiff_const.mul
      ((hF (i + 1) (Nat.succ_le_of_lt (Finset.mem_range.mp hi))).comp
        (contDiff_const.prodMk contDiff_id)))
    (hs j u k x) (hf j u k θ x)
  refine ht.trans ?_
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (hC j hj)
    (mul_nonneg (pow_nonneg (hε u).le _) (by positivity))


end InwardSequenceStage


private theorem norm_iteratedFDeriv_matching_product_le {f g : Plane → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) {U V : ℝ}
    (hU : 0 ≤ U) (n : ℕ) (x : Plane)
    (hb : ∀ k ≤ n, ‖iteratedFDeriv ℝ k f x‖ ≤ U)
    (hc : ∀ k ≤ n, ‖iteratedFDeriv ℝ k g x‖ ≤ V) :
    ‖iteratedFDeriv ℝ n (fun y => f y * g y) x‖ ≤ (2 : ℝ) ^ n * (U * V) := by
  refine (norm_iteratedFDeriv_mul_le hf hg x (by simp)).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (U * V) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' := Finset.mem_range_succ_iff.mp hj
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hb j hj') (hc (n - j) (Nat.sub_le _ _)) (norm_nonneg _) hU)
        (Nat.cast_nonneg _)
    _ = _ := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]

private theorem norm_iteratedFDeriv_matching_prodMk_le
    {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f : E → F} {g : E → G} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (n : ℕ) (x : E) {C : ℝ} (hC : 0 ≤ C)
    (hb : ‖iteratedFDeriv ℝ n f x‖ ≤ C) (hc : ‖iteratedFDeriv ℝ n g x‖ ≤ C) :
    ‖iteratedFDeriv ℝ n (fun y => (f y, g y)) x‖ ≤ C := by
  rw [iteratedFDeriv_prodMk hf.contDiffAt hg.contDiffAt (by simp)]
  apply ContinuousMultilinearMap.opNorm_le_bound hC
  intro v
  rw [ContinuousMultilinearMap.prod_apply, Prod.norm_def, max_le_iff]
  exact ⟨((iteratedFDeriv ℝ n f x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hb (Finset.prod_nonneg fun _ _ => norm_nonneg _)),
    ((iteratedFDeriv ℝ n g x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hc (Finset.prod_nonneg fun _ _ => norm_nonneg _))⟩

/-- Mixed jets of the actual velocity in the radial coordinate
`(κ - 1) / ε` control the slow jets along a height segment. The radial part
of the composition is multiplied by `t * ε`. -/
theorem norm_iteratedFDeriv_inward_segment_velocity_of_scaled_jets_le
    {R : ℝ × Phase → ℝ} {A : Phase → ℝ} {ε t U V : ℝ}
    (hR : ContDiff ℝ ∞ R) (hA : ContDiff ℝ ∞ A)
    (hε : 0 < ε) (hε₁ : ε ≤ 1) (ht : t ∈ Icc (0 : ℝ) 1) (hU : 1 ≤ U)
    (n : ℕ) (x θ : Plane)
    (ha : ∀ j ≤ n, ‖iteratedFDeriv ℝ j (fun y => A (θ, y)) x‖ ≤ U)
    (hvel : ∀ j ≤ n, ‖iteratedFDeriv ℝ j (fun z : ℝ × Phase =>
      R (1 + ε * z.1, z.2) - 1) (t * ε * A (θ, x), (θ, x))‖ ≤ V * ε) :
    ‖iteratedFDeriv ℝ n (fun y =>
      R (1 + t * (ε ^ 2 * A (θ, y)), (θ, y)) - 1) x‖ ≤
      (n.factorial : ℝ) * (V * ε) * U ^ n := by
  let a := fun y : Plane => A (θ, y)
  let b := fun y : Plane => t * ε * a y
  let f := fun y : Plane => (b y, (θ, y))
  let g := fun z : ℝ × Phase => R (1 + ε * z.1, z.2) - 1
  have hasm : ContDiff ℝ ∞ a := hA.comp (contDiff_const.prodMk contDiff_id)
  have hbsm : ContDiff ℝ ∞ b := contDiff_const.mul hasm
  have hpsm : ContDiff ℝ ∞ (fun y : Plane => (θ, y)) := contDiff_const.prodMk contDiff_id
  have hf : ContDiff ℝ ∞ f := hbsm.prodMk hpsm
  have hg : ContDiff ℝ ∞ g :=
    (hR.comp ((contDiff_const.add (contDiff_const.mul contDiff_fst)).prodMk contDiff_snd)).sub
      contDiff_const
  have hfn (j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) :
      ‖iteratedFDeriv ℝ j f x‖ ≤ U ^ j := by
    have hUj : U ≤ U ^ j := by
      simpa only [pow_one] using pow_le_pow_right₀ hU hj
    have hb : ‖iteratedFDeriv ℝ j b x‖ ≤ U := by
      change ‖iteratedFDeriv ℝ j (fun y => (t * ε) • a y) x‖ ≤ U
      rw [iteratedFDeriv_const_smul_apply' (hasm.contDiffAt.of_le (by simp)), norm_smul,
        Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ht.1 hε.le)]
      exact (mul_le_mul_of_nonneg_left (ha j hjn) (mul_nonneg ht.1 hε.le)).trans
        (mul_le_of_le_one_left (zero_le_one.trans hU)
          ((mul_le_of_le_one_left hε.le ht.2).trans hε₁))
    have hid : ‖iteratedFDeriv ℝ j (id : Plane → Plane) x‖ ≤ 1 := by
      cases j with
      | zero => omega
      | succ j =>
        cases j with
        | zero => simp [fderiv_id, ContinuousLinearMap.norm_id]
        | succ j =>
          have he : fderiv ℝ (id : Plane → Plane) = fun _ => ContinuousLinearMap.id ℝ Plane :=
            funext fun _ => fderiv_id
          rw [← norm_iteratedFDeriv_fderiv, he, iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
          exact zero_le_one
    have hpair := norm_iteratedFDeriv_matching_prodMk_le
      (contDiff_const (c := θ)) contDiff_id j x zero_le_one (by
        obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
        simp only [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero, zero_le_one]) hid
    exact norm_iteratedFDeriv_matching_prodMk_le hbsm hpsm j x (by positivity)
      (hb.trans hUj) (hpair.trans (hU.trans hUj))
  have h := norm_iteratedFDeriv_comp_le hg hf (by simp : (n : ℕ∞ω) ≤ ∞) x hvel hfn
  have he : g ∘ f = fun y => R (1 + t * (ε ^ 2 * A (θ, y)), (θ, y)) - 1 := by
    funext y
    dsimp only [Function.comp_apply, g, f, b, a]
    apply congrArg (fun r : ℝ => R (r, (θ, y)) - 1)
    ring
  rwa [he] at h

/-- The centered radial derivative in the height-segment integrand is exactly
half the centered actual velocity. Slow derivative bounds survive
multiplication by the height coefficient. -/
theorem norm_iteratedFDeriv_inward_initial_segment_integrand_le
    {G R : ℝ × Phase → ℝ} {A : Phase → ℝ} {ε U V : ℝ}
    (hR : ContDiff ℝ ∞ R) (hG : ContDiff ℝ ∞ G)
    (hGR : ∀ z, R z = 2 * fderiv ℝ G z (1, 0))
    (hA : ContDiff ℝ ∞ A) (hU : 0 ≤ U) (n : ℕ) (x θ : Plane) (t : ℝ)
    (ha : ∀ k ≤ n, ‖iteratedFDeriv ℝ k (fun y => A (θ, y)) x‖ ≤ U)
    (hv : ∀ k ≤ n, ‖iteratedFDeriv ℝ k (fun y =>
      R (1 + t * (ε ^ 2 * A (θ, y)), (θ, y)) - 1) x‖ ≤ V) :
    ‖iteratedFDeriv ℝ n (fun y => A (θ, y) *
      (deriv (fun r => G (r, (θ, y))) (1 + t * (ε ^ 2 * A (θ, y))) - 1 / 2)) x‖ ≤
      (2 : ℝ) ^ n * (U * (V / 2)) := by
  let a := fun y : Plane => A (θ, y)
  let f := fun y : Plane => R (1 + t * (ε ^ 2 * A (θ, y)), (θ, y)) - 1
  have ha' : ContDiff ℝ ∞ a := hA.comp (contDiff_const.prodMk contDiff_id)
  have hf : ContDiff ℝ ∞ f := by
    unfold f
    exact (hR.comp ((contDiff_const.add
      (contDiff_const.mul (contDiff_const.mul ha'))).prodMk
        (contDiff_const.prodMk contDiff_id))).sub contDiff_const
  have hd (y : Plane) (r : ℝ) :
      deriv (fun s => G (s, (θ, y))) r = fderiv ℝ G (r, (θ, y)) (1, 0) := by
    have hl : HasDerivAt (fun s : ℝ => (s, (θ, y))) ((1 : ℝ), (0 : Phase)) r :=
      (hasDerivAt_id r).prodMk (hasDerivAt_const r (θ, y))
    exact ((hG.differentiable (by simp) (r, (θ, y))).hasFDerivAt.comp_hasDerivAt r hl).deriv
  have he : (fun y => deriv (fun r => G (r, (θ, y))) (1 + t * (ε ^ 2 * A (θ, y))) - 1 / 2) =
      fun y => (1 / 2 : ℝ) • f y := by
    funext y
    rw [hd, smul_eq_mul]
    dsimp only [f]
    rw [hGR]
    ring
  rw [show (fun y => A (θ, y) *
      (deriv (fun r => G (r, (θ, y))) (1 + t * (ε ^ 2 * A (θ, y))) - 1 / 2)) =
      (fun y => a y * ((1 / 2 : ℝ) • f y)) from funext fun y =>
        congrArg (fun z => a y * z) (congrFun he y)]
  apply norm_iteratedFDeriv_matching_product_le ha' (contDiff_const.mul hf) hU n x ha
  intro k hk
  change ‖iteratedFDeriv ℝ k (fun y => (1 / 2 : ℝ) • f y) x‖ ≤ V / 2
  rw [iteratedFDeriv_const_smul_apply' (hf.contDiffAt.of_le (by simp)), norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  exact (mul_le_mul_of_nonneg_left (hv k hk) (by norm_num)).trans_eq (by ring)

/-- Integrating the actual radial velocity from the matching radius to the
cubic height transfers a bound on its segment product to the displaced
potential, with the exact factor of epsilon squared. -/
theorem norm_iteratedFDeriv_inward_initial_displacement_le
    {G R : ℝ × Phase → ℝ} {Q : Phase → ℝ} {ε c : ℝ} {N Λ : ℕ}
    (hG : ContDiff ℝ ∞ G) (hQ : ContDiff ℝ ∞ Q)
    (hH : ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q))
    (hGR : ∀ z, R z = 2 * fderiv ℝ G z (1, 0))
    (n : ℕ) (x θ : Plane) {C : ℝ} :
    let A := fun z => Q z + c + ε * inwardInitialCorrector ε c N Λ R Q z
    (∀ t ∈ Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ n (fun y =>
        A (θ, y) * (R (1 + t * (ε ^ 2 * A (θ, y)), (θ, y)) / 2)) x‖ ≤ C) →
    ‖iteratedFDeriv ℝ n (fun y =>
      G (inwardInitialHeight ε c N Λ R Q (θ, y), (θ, y)) - G (1, (θ, y))) x‖ ≤ ε ^ 2 * C := by
  intro A hseg
  let g := fun z : ℝ × Plane => G (z.1, (θ, z.2))
  have hg : ContDiff ℝ ∞ g :=
    hG.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
  have hA : ContDiff ℝ ∞ (fun y => A (θ, y)) :=
    ((hQ.add contDiff_const).add (contDiff_const.mul hH)).comp
      (contDiff_const.prodMk contDiff_id)
  have hd (z : ℝ × Plane) : fderiv ℝ g z (1, 0) = R (z.1, (θ, z.2)) / 2 := by
    have hmap : HasFDerivAt (fun z : ℝ × Plane => (z.1, (θ, z.2)))
        ((ContinuousLinearMap.fst ℝ ℝ Plane).prod
          ((0 : (ℝ × Plane) →L[ℝ] Plane).prod (ContinuousLinearMap.snd ℝ ℝ Plane))) z :=
      (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).prodMk
        ((hasFDerivAt_const θ z).prodMk (hasFDerivAt_snd (𝕜 := ℝ) (p := z)))
    have h := ((hG.differentiable (by simp) (z.1, (θ, z.2))).hasFDerivAt.comp z hmap).fderiv
    change fderiv ℝ g z = _ at h
    rw [h, ContinuousLinearMap.comp_apply, hGR]
    change fderiv ℝ G (z.1, (θ, z.2)) (1, 0) = _ / 2
    ring
  have he (y : Plane) : inwardInitialHeight ε c N Λ R Q (θ, y) = 1 + ε ^ 2 * A (θ, y) := by
    unfold A inwardInitialHeight
    ring
  let a := fun y : Plane => A (θ, y)
  have hseg' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖iteratedFDeriv ℝ n (fun y => a y * fderiv ℝ g (1 + t * (ε ^ 2 * a y), y) (1, 0)) x‖ ≤ C := by
    simp only [hd]
    exact hseg t ht
  have hb := norm_iteratedFDeriv_inward_segment_sub_le (δ := ε ^ 2) (b := fun _ : Plane => 1)
    hg hA contDiff_const n x hseg'
  rw [abs_of_nonneg (sq_nonneg ε)] at hb
  have hfun : (fun y => G (inwardInitialHeight ε c N Λ R Q (θ, y), (θ, y)) - G (1, (θ, y))) =
      fun y => g (1 + ε ^ 2 * a y, y) - g (1, y) := funext fun y =>
        congrArg (fun r => G (r, (θ, y)) - G (1, (θ, y))) (he y)
  rw [hfun]
  exact hb



/-- A radius-one potential bound and a bound on the actual velocity along
the height segment give the slow jets of the displaced potential. -/
theorem norm_iteratedFDeriv_inward_initial_displaced_of_trace_le
    {G R : ℝ × Phase → ℝ} {Q : Phase → ℝ} {ε c : ℝ} {N Λ : ℕ}
    (hG : ContDiff ℝ ∞ G) (hR : ContDiff ℝ ∞ R) (hQ : ContDiff ℝ ∞ Q)
    (hH : ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q))
    (hGR : ∀ z, R z = 2 * fderiv ℝ G z (1, 0))
    (n : ℕ) (x θ : Plane) {U V B : ℝ} (hU : 0 ≤ U) :
    let A := fun z => Q z + c + ε * inwardInitialCorrector ε c N Λ R Q z
    (∀ k ≤ n, ‖iteratedFDeriv ℝ k (fun y => A (θ, y)) x‖ ≤ U) →
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ k ≤ n, ‖iteratedFDeriv ℝ k (fun y =>
      R (1 + t * (ε ^ 2 * A (θ, y)), (θ, y))) x‖ ≤ V) →
    ‖iteratedFDeriv ℝ n (fun y => G (1, (θ, y))) x‖ ≤ B →
    ‖iteratedFDeriv ℝ n (fun y =>
      G (inwardInitialHeight ε c N Λ R Q (θ, y), (θ, y))) x‖ ≤
      B + ε ^ 2 * ((2 : ℝ) ^ n * (U * (V / 2))) := by
  intro A ha hv hb
  let F := fun y : Plane => G (inwardInitialHeight ε c N Λ R Q (θ, y), (θ, y))
  let F₁ := fun y : Plane => G (1, (θ, y))
  have hBs : ContDiff ℝ ∞ (inwardInitialHeight ε c N Λ R Q) :=
    (contDiff_const.add (contDiff_const.mul (hQ.add contDiff_const))).add
      (contDiff_const.mul hH)
  let L := fun y : Plane => (θ, y)
  have hL : ContDiff ℝ ∞ L := contDiff_const.prodMk contDiff_id
  have hF : ContDiff ℝ ∞ F := hG.comp ((hBs.comp hL).prodMk hL)
  have hF₁ : ContDiff ℝ ∞ F₁ := hG.comp (contDiff_const.prodMk hL)
  have hd : ‖iteratedFDeriv ℝ n (fun y => F y - F₁ y) x‖ ≤
      ε ^ 2 * ((2 : ℝ) ^ n * (U * (V / 2))) := by
    apply norm_iteratedFDeriv_inward_initial_displacement_le hG hQ hH hGR n x θ
    intro t ht
    let v := fun y : Plane => R (1 + t * (ε ^ 2 * A (θ, y)), (θ, y))
    have hA : ContDiff ℝ ∞ (fun y => A (θ, y)) :=
      ((hQ.add contDiff_const).add (contDiff_const.mul hH)).comp hL
    have hs : ContDiff ℝ ∞ v := hR.comp
      ((contDiff_const.add (contDiff_const.mul (contDiff_const.mul hA))).prodMk hL)
    apply norm_iteratedFDeriv_matching_product_le hA (hs.div_const _) hU n x ha
    intro k hk
    change ‖iteratedFDeriv ℝ k (fun y => v y / 2) x‖ ≤ _
    simp_rw [div_eq_mul_inv, mul_comm _ ((2 : ℝ)⁻¹), ← smul_eq_mul]
    rw [iteratedFDeriv_const_smul_apply' (hs.contDiffAt.of_le (by simp)), norm_smul,
      Real.norm_eq_abs, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ)⁻¹)]
    exact (mul_le_mul_of_nonneg_left (hv t ht k hk) (by norm_num)).trans_eq (by ring)
  change ‖iteratedFDeriv ℝ n F x‖ ≤ _
  rw [show F = fun y => F₁ y + (F y - F₁ y) by funext y; ring,
    fun_iteratedFDeriv_add (hF₁.of_le (by simp)) ((hF.sub hF₁).of_le (by simp))]
  exact (norm_add_le _ _).trans (add_le_add hb hd)

/-- The sharp Laplacian estimate uses the matching remainder and the actual
velocity along the segment, through two orders above the requested jet. -/
theorem exists_norm_iteratedFDeriv_inward_initial_heatTrace_laplacian_le
    (n : ℕ) (x : Plane) :
    ∃ C ≥ 0, ∀ {G R : ℝ × Phase → ℝ} {Q F₀ T : Phase → ℝ} {H₀ : Plane → ℝ}
      {J ε c Gb U V K L : ℝ} {N Λ : ℕ},
      1 ≤ J → 0 < ε → ε ≤ 1 → 0 ≤ U → 0 ≤ V → 0 ≤ K → 0 ≤ L →
      ContDiff ℝ ∞ G → ContDiff ℝ ∞ R → ContDiff ℝ ∞ Q →
      ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q) →
      ContDiff ℝ ∞ F₀ → ContDiff ℝ ∞ H₀ → ContDiff ℝ ∞ T →
      (∀ z, R z = 2 * fderiv ℝ G z (1, 0)) →
      (∀ y, angularMean (fun θ => Q (θ, y)) = 0) →
      (∀ y, angularMean (fun θ => F₀ (θ, y)) = 0) →
      (∀ z, G (1, z) = Gb + ε ^ 2 * (H₀ z.2 + F₀ z) + T z) →
      let H := inwardInitialCorrector ε c N Λ R Q
      let A := fun z => Q z + c + ε * H z
      let P := fun y => angularMean (fun θ => G (inwardInitialHeight ε c N Λ R Q (θ, y), (θ, y))) -
        (Gb + ε ^ 2 * (H₀ y + c / 2))
      (∀ k ≤ n + 2, ∀ θ : Plane, ‖iteratedFDeriv ℝ k (fun y => A (θ, y)) x‖ ≤ U) →
      (∀ k ≤ n + 2, ∀ θ : Plane, ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ k (fun y =>
        R (1 + t * (ε ^ 2 * A (θ, y)), (θ, y)) - 1) x‖ ≤ V * ε) →
      (∀ k ≤ n + 2, ∀ θ : Plane, ‖iteratedFDeriv ℝ k (fun y => H (θ, y)) x‖ ≤ K) →
      (∀ k ≤ n + 2, ∀ θ : Plane, ‖iteratedFDeriv ℝ k (fun y => T (θ, y)) x‖ ≤
        L * (ε ^ 3 * (ε ^ (-1 / 128 : ℝ)) ^ 10)) →
      ‖iteratedFDeriv ℝ n (fun y =>
        inwardRoundLaplacian J 1 P y (1, 0) (0, 1) y / (2 * ε ^ 2)) x‖ ≤
        C * ((2 : ℝ) ^ (n + 2) * (U * (V / 2)) + K / 2 + L) * ε ^ (1 / 256 : ℝ) := by
  obtain ⟨C, hC, h⟩ := exists_norm_iteratedFDeriv_inward_initial_displaced_laplacian_le n x
  refine ⟨C, hC, ?_⟩
  intro G R Q F₀ T H₀ J ε c Gb U V K L N Λ hJ hε he₁ hU hV hK hL
    hG hR hQ hH hF₀ hH₀ hT hGR hQm hFm htrace H A P hA hvel hHj hTj
  have hAs : ContDiff ℝ ∞ A := (hQ.add contDiff_const).add (contDiff_const.mul hH)
  have hBs : ContDiff ℝ ∞ (inwardInitialHeight ε c N Λ R Q) :=
    (contDiff_const.add (contDiff_const.mul (hQ.add contDiff_const))).add
      (contDiff_const.mul hH)
  have hP : ContDiff ℝ ∞ P :=
    (contDiff_inward_angularMean (hG.comp (hBs.prodMk contDiff_id))).sub
      (contDiff_const.add (contDiff_const.mul (hH₀.add contDiff_const)))
  refine h hJ hε he₁ (by positivity) hK hL hG hQ hH hT hQm hFm hF₀.continuous
    htrace hP (fun k hk θ t ht => ?_) hHj hTj
  calc
    _ ≤ (2 : ℝ) ^ k * (U * ((V * ε) / 2)) :=
      norm_iteratedFDeriv_inward_initial_segment_integrand_le hR hG hGR hAs hU k x θ t
        (fun i hi => hA i (hi.trans hk) θ) (fun i hi => hvel i (hi.trans hk) θ t ht)
    _ ≤ (2 : ℝ) ^ (n + 2) * (U * ((V * ε) / 2)) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (by positivity)
    _ = _ := by ring



/-- Uniform radius-one and segment velocity jets supply the potential
budget in the arbitrary-power curvature estimate. The segment needs two
additional slow derivatives. -/
theorem eventually_inward_initial_curvature_le_pow_of_trace_velocity
    {ℓ U V B : ℝ} (hℓ : 0 < ℓ) (hU : 0 ≤ U) (hV : 0 ≤ V) (hB : 0 ≤ B)
    (N Λ n loss q : ℕ) :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), ∀ α : ℝ, 0 < α →
      |1 / α - ε ^ 2 * ℓ * Real.exp (1 / ε)| ≤ 1 / 2 →
    ∀ (c : ℝ) (G R : ℝ × Phase → ℝ) (Q : Phase → ℝ) (x : Plane),
    let J := nullSphereRadius (α * (ε ^ 2 * ℓ))
    let M := (ε ^ (loss + 1))⁻¹
    let H := inwardInitialCorrector ε c N Λ R Q
    let A := fun z => Q z + c + ε * H z
    ContDiff ℝ ∞ G → ContDiff ℝ ∞ R → ContDiff ℝ ∞ Q → ContDiff ℝ ∞ H →
    (∀ z, R z = 2 * fderiv ℝ G z (1, 0)) → InwardPhasePeriodic Q →
    (∀ κ, InwardPhasePeriodic (fun z => R (κ, z))) →
    (∀ κ, InwardPhasePeriodic (fun z => G (κ, z))) →
    (∀ z, R (inwardInitialHeight ε c N Λ R Q z, z) ≠ 0) →
    frameChartPlanarNorm x ≤ (ε ^ loss)⁻¹ →
    (∀ θ : Plane, ∀ k ≤ n + 1, ‖iteratedFDeriv ℝ k Q (θ, x)‖ ≤ M) →
    (∀ θ : Plane, ∀ k ≤ n + 1, ‖iteratedFDeriv ℝ k H (θ, x)‖ ≤ M) →
    (∀ θ : Plane, ∀ k ≤ n + 2, ‖iteratedFDeriv ℝ k (fun y => A (θ, y)) x‖ ≤ U) →
    (∀ θ : Plane, ∀ k ≤ n + 2, ‖iteratedFDeriv ℝ k (fun y => G (1, (θ, y))) x‖ ≤ B) →
    (∀ θ : Plane, ∀ t ∈ Icc (0 : ℝ) 1, ∀ k ≤ n + 2,
      ‖iteratedFDeriv ℝ k (fun y => R (1 + t * (ε ^ 2 * A (θ, y)), (θ, y))) x‖ ≤ V) →
    (∀ θ : Plane, ‖iteratedFDeriv ℝ n (fun y =>
      (inwardInitialRoundTilt J ε c N Λ R Q (θ, y) / ε ^ 2 +
        inwardInitialGamma J ε c N Λ R Q y) -
      (inwardInitialRoundTilt 0 ε c N Λ R Q (θ, y) / ε ^ 2 +
        inwardInitialGamma 0 ε c N Λ R Q y)) x‖ ≤ ε ^ q) ∧
    ‖iteratedFDeriv ℝ n (fun y => inwardInitialGraphMeanError J ε c ℓ N Λ G R Q y -
      inwardInitialGraphMeanError 0 ε c ℓ N Λ G R Q y) x‖ ≤ ε ^ q := by
  let C := B + (2 : ℝ) ^ (n + 2) * (U * (V / 2))
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hr : 0 < (C + 1)⁻¹ := inv_pos.mpr (by positivity)
  filter_upwards [eventually_inward_initial_curvature_le_pow hℓ N Λ n loss q,
    self_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0),
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one),
    nhdsWithin_le_nhds (Iio_mem_nhds hr)] with ε hcur he he₁ hsmall
  intro α hα hround c G R Q x J M H A hG hR hQ hH hGR hQp hRp hGp hU₀ hx hQj hHj ha htrace hv
  have he₀ : 0 < ε := he
  have he₁' : ε ≤ 1 := he₁.le
  have hM : C ≤ M := by
    have hsmall' : ε < (C + 1)⁻¹ := hsmall
    have hpow : ε ^ (loss + 1) ≤ ε := by
      simpa only [pow_one] using
        pow_le_pow_of_le_one he₀.le he₁' (show 1 ≤ loss + 1 by omega)
    have hi := (inv_le_inv₀ he₀ (pow_pos he₀ (loss + 1))).2 hpow
    have hd := (inv_lt_inv₀ hr he₀).2 hsmall'
    rw [inv_inv] at hd
    exact (le_add_of_nonneg_right (show 0 ≤ (1 : ℝ) by norm_num)).trans (hd.le.trans hi)
  refine hcur α hα hround c G R Q x hG (hR.of_le (by simp)) hQ hH hGR hQp hRp hGp hU₀ hx
    hQj hHj fun θ k hk => ?_
  refine (norm_iteratedFDeriv_inward_initial_displaced_of_trace_le hG hR hQ hH hGR k x θ hU
    (fun i hi => ha θ i (hi.trans hk)) (fun t ht i hi => hv θ t ht i (hi.trans hk))
    (htrace θ k hk)).trans ?_
  refine le_trans ?_ hM
  have hs : ε ^ (2 : ℕ) ≤ 1 := pow_le_one₀ he₀.le he₁'
  change B + ε ^ 2 * ((2 : ℝ) ^ k * (U * (V / 2))) ≤
    B + (2 : ℝ) ^ (n + 2) * (U * (V / 2))
  have hUV : 0 ≤ U * (V / 2) := by positivity
  have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (n + 2) :=
    pow_le_pow_right₀ (by norm_num) hk
  have hmul : ε ^ 2 * ((2 : ℝ) ^ k * (U * (V / 2))) ≤ (2 : ℝ) ^ k * (U * (V / 2)) :=
    mul_le_of_le_one_left (mul_nonneg (by positivity) hUV) hs
  exact add_le_add (le_refl B) (hmul.trans (mul_le_mul_of_nonneg_right hpow hUV))



namespace InwardSequenceStage

variable {ι : Type*} {a J D d D₁ ε : ι → ℝ} {aStar : ℝ} {N Λ M : ℕ}
variable {hN : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ} {ℓ : ℝ}
variable (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) (d u))
variable {p : ∀ u k, InitialProfile (a u) (incidentLabels hN hΛ) ((P u).envelope k)}
variable {S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count)}

/-- At a core chart point the actual mean on the cubic graph has the first
heat profile as its normalized slow Laplacian, up to the heat-trace scale.
The segment input bounds the centered actual velocity before multiplication
by the height coefficient or integration. -/
theorem History.exists_inward_displaced_heatTrace_laplacian_le
    (hist : ∀ u, History (fun _ : Unit ↦ P u) (fun _ ↦ D₁ u) hN hΛ
      (fun _ ↦ p u) c ℓ M (S u))
    (ha₀ : ∀ u, 0 ≤ a u) (ha : ∀ u, a u ≤ 1)
    (hD : ∀ u, 1 ≤ D u) (hJ : ∀ u, 12 * D u ≤ J u)
    (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1)
    (hscale : ∀ u, D₁ u = ε u ^ (-1 / 128 : ℝ))
    (hslow : ∀ n, ∃ C ≥ (0 : ℝ), ∀ u m, m ≤ M →
      ∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ n → ∀ t ≥ a u, ∀ x : UnitSphere,
        |scaledSphereWord (J u) w (fun z ↦ iteratedDerivWithin l
          (fun s ↦ ((S u M).slow () m).value (s, z)) (Ici (a u)) t) x| ≤ C * D₁ u ^ (8 * m + 2))
    (hheat : ∀ n, ∃ C ≥ (0 : ℝ), ∀ u l, 1 ≤ l →
      ∀ (w : List (Fin 3 × Fin 3)), l + w.length ≤ n → ∀ t ≥ a u, ∀ x : UnitSphere,
        |scaledSphereWord (J u) w (fun z ↦ iteratedDerivWithin l
          (fun s ↦ ((S u M).slow () 0).value (s, z)) (Ici (a u)) t) x| ≤ C)
    (hfast : ∀ n, ∃ C ≥ (0 : ℝ), ∀ u k m, m ≤ M + 2 →
      ∀ l ≤ n, ∀ j ≤ n, ∀ z : profileDomain (a u),
        ((S u M).fast () k m).jetSeminorm l j z ≤ C * D₁ u ^ (8 * m))
    (n : ℕ) (x : Plane) {U V Hbound : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) (hHbound : 0 ≤ Hbound) :
    ∃ C ≥ 0, ∀ u (k : Fin (P u).count) {K c₀ : ℝ} (Gb : ℝ → ℝ)
      {G R : ℝ × Phase → ℝ} {Q : Phase → ℝ}, 4 ≤ K →
      ContDiff ℝ ∞ G → ContDiff ℝ ∞ R → ContDiff ℝ ∞ Q →
      (∀ z, R z = 2 * fderiv ℝ G z (1, 0)) →
      (∀ y, angularMean (fun θ => Q (θ, y)) = 0) →
      let A := incidentLabels hN hΛ
      let H := inwardInitialCorrector (ε u) c₀ N Λ R Q
      let B := inwardInitialHeight (ε u) c₀ N Λ R Q
      let Z := fun z => Q z + c₀ + ε u * H z
      let F := fun y => angularMean (fun θ => G (B (θ, y), (θ, y))) -
        (Gb 1 + ε u ^ 2 * (chartMatchingSlow P (S u M) k 0 y + c₀ / 2))
      ContDiff ℝ ∞ H →
      (∀ᶠ y in 𝓝 x, y ∈ frameChartDisk (J u) ∧ frameChartPlanarNorm y ≤ 5 * D u ∧
        dist (frameChartDirection ((P u).centers k) (J u) y) ((P u).centers k) ≤ 3 * D u / J u) →
      (∀ θ : Plane, ∀ᶠ y in 𝓝 x, G (1, (θ, y)) =
        (S u M).physicalPotential (P u) A M (ε u) K Gb
          (1, J u • (frameChartDirection ((P u).centers k) (J u) y : Space),
            θ - ((Λ : ℝ) / (A.P : ℝ) / ε u) • y)) →
      (∀ j ≤ n + 2, ∀ θ : Plane, ‖iteratedFDeriv ℝ j (fun y => Z (θ, y)) x‖ ≤ U) →
      (∀ j ≤ n + 2, ∀ θ : Plane, ∀ t ∈ Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ j (fun y =>
        R (1 + t * (ε u ^ 2 * Z (θ, y)), (θ, y)) - 1) x‖ ≤ V * ε u) →
      (∀ j ≤ n + 2, ∀ θ : Plane, ‖iteratedFDeriv ℝ j (fun y => H (θ, y)) x‖ ≤ Hbound) →
      ‖iteratedFDeriv ℝ n (fun y =>
        inwardRoundLaplacian (J u) 1 F y (1, 0) (0, 1) y / (2 * ε u ^ 2)) x‖ ≤
        C * ε u ^ (1 / 256 : ℝ) := by
  obtain ⟨L, hL, hmatch⟩ := History.exists_inward_matching_remainder P hist ha₀ ha
    hD hJ hε hε₁ hscale hslow hheat hfast (n + 2)
  obtain ⟨C, hC, hLap⟩ := exists_norm_iteratedFDeriv_inward_initial_heatTrace_laplacian_le n x
  refine ⟨C * ((2 : ℝ) ^ (n + 2) * (U * (V / 2)) + Hbound / 2 + L), by positivity, ?_⟩
  intro u k K c₀ Gb G R Q hK hG hR hQ hGR hQm A H B Z F hH hchart hphys hZj hVj hHj
  obtain ⟨h₀, hf₀, hT, hmean, hsplit, htail⟩ := hmatch u k K Gb G hK hG
  exact hLap (P u).radius_ge_one (hε u) (hε₁ u) hU hV hHbound hL hG hR hQ hH
    hf₀ h₀ hT hGR hQm hmean hsplit hZj hVj hHj (fun j hj θ => by
      rw [← hscale u]
      exact htail x θ hchart (hphys θ) j hj)

end InwardSequenceStage


end NLW
