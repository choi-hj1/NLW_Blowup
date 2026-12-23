module

public import NLW.Angular.InwardPhysicalScale
public import NLW.Angular.InwardModelResidual

import NLW.Angular.FirstOrderUniform
import NLW.Angular.InverseEquation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Exterior slow heat cancellation for inward histories -/

public section

open Set Filter
open scoped BigOperators ContDiff Topology

namespace NLW

noncomputable section

variable {a aStar J D d : ℝ} {N Λ : ℕ}

/-- Off the open outer packet balls the forcing of the physical heat step
is the radial-subtracted scalar logarithmic source of the global slow coefficients. -/
theorem inwardStepHeatSource_eq_slow_of_outer_le
    (P : InwardPacketData N Λ aStar J D d) (A : IncidentLabels N Λ)
    (c : ℕ → ℝ) (ℓ : ℝ) (i : ℕ) (F : Fin P.count → ℕ → SlowProfile a)
    (H : ℕ → InwardSmoothBackground a) (t : Ici a) (y : UnitSphere)
    (hy : ∀ k, 4 * D / J ≤ dist y (P.centers k)) :
    inwardStepHeatSource P A c ℓ i F H t y =
      (inwardSlowHeatSource a c ℓ (fun j (w : ℝ × Space) ↦ ((H j).value w : ℂ)) i t y).re := by
  rw [inwardStepHeatSource_apply_sphere, InwardSmoothBackground.packetSource]
  unfold inwardPacketHeatSource
  rw [global_inward_heat_source_eq_slow_of_tapers_eq_zero]
  · exact congrArg Complex.re
      (inward_slow_heat_source_comp_chart a c ℓ
        (fun j (w : ℝ × Space) ↦ ((H j).value w : ℂ))
        (fun x : UnitSphere ↦ (x : Space)) i t y)
  · exact fun k ↦ inward_packet_taper_eq_zero _ _ _ (hy k)

/-- The exterior logarithmic source starts at degree four, because both
velocity perturbations in its logarithms have zero coefficients at degrees zero and one. -/
theorem inwardSlowHeatSource_eq_zero_of_lt_four {Y : Type*}
    (c : ℕ → ℝ) (ℓ : ℝ) (H : ℕ → ℝ × Y → ℂ) {i : ℕ} (hi : i < 4) (t : ℝ) (y : Y) :
    inwardSlowHeatSource a c ℓ H i t y = 0 := by
  have hlog (u : ℝ) (R : ℕ → ℂ) (h0 : R 0 = 0) (h1 : R 1 = 0) :
      logCoeff (u : ℂ) R i = 0 := by
    by_cases h : i < 2
    · exact logCoeff_eq_zero_of_lt_two _ _ h
    · rcases (show i = 2 ∨ i = 3 by omega) with rfl | rfl
      · rw [logCoeff_two _ _ h0, h1, mul_zero, zero_pow (by decide), mul_zero]
      · rw [logCoeff_three _ _ h0, h1]
        ring
  have hV (u : ℝ) (j : ℕ) (hj : j < 2) : inwardScalarSlowVelocity a c ℓ H j u y = 0 := by
    rw [inwardScalarSlowVelocity, ite_eq_right (Nat.not_le.mpr hj),
      radialProfileVelocity_eq_zero_of_lt_two _ _ _ hj, Complex.ofReal_zero, add_zero]
  have ht (R : ℕ → ℂ) (j : ℕ) (hj : R j = 0) : truncateProfile i R j = 0 := by
    simp only [truncateProfile, hj, ite_self]
  unfold inwardSlowHeatSource
  rw [show (fun u : ℝ ↦
      logCoeff (u : ℂ) (truncateProfile i (fun j ↦ inwardScalarSlowVelocity a c ℓ H j u y)) i -
      logCoeff (u : ℂ) (truncateProfile i (fun j ↦ (radialProfileVelocity c ℓ u j : ℂ))) i) =
      (0 : ℝ → ℂ) by
    funext u
    rw [hlog u _ (ht _ 0 (hV u 0 (by decide))) (ht _ 1 (hV u 1 (by decide))),
      hlog u _ (ht _ 0 (by rw [radialProfileVelocity_eq_zero_of_lt_two _ _ _ (by decide : 0 < 2),
        Complex.ofReal_zero])) (ht _ 1 (by rw [
        radialProfileVelocity_eq_zero_of_lt_two _ _ _ (by decide : 1 < 2), Complex.ofReal_zero])),
      sub_zero]
    rfl, derivWithin_zero, Pi.zero_apply, zero_div]

namespace InwardSequenceStage

variable (P : InwardPacketData N Λ aStar J D d)
variable {D₁ : Unit → ℝ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {c : ℕ → ℝ} {ℓ : ℝ} {M : ℕ}
variable {p : ∀ _ : Unit, ∀ k, InitialProfile a (incidentLabels hN hΛ) (P.envelope k)}
variable {S : ℕ → InwardSequenceStage a (fun _ : Unit ↦ P.count)}

/-- Every completed slow coefficient of a full inward history satisfies its
global scalar heat equation off the fast supports. The adjusted first heat
equation supplies degree two, and the exact successor equations supply every
higher degree with the source evaluated on the same stage. -/
theorem History.exterior_slow_heat_equation
    (hist : History (fun _ : Unit ↦ P) D₁ hN hΛ p c ℓ M S) {r : ℕ} (hr : r ≤ M)
    (hfirst : SolvesInwardSphericalHeat J
      (inwardStepHeatSource P (incidentLabels hN hΛ) c ℓ 2 ((S r).fast ()) ((S r).slow ()))
      ((S r).slow () 0))
    {j : ℕ} (hj : j ≤ r) (t : Ici a) (y : UnitSphere)
    (hy : ∀ k, 4 * D / J ≤ dist y (P.centers k)) :
    let H := (S r).slow ()
    HasDerivWithinAt (fun s ↦ (H j).value (s, y))
      ((inwardSlowHeatSource a c ℓ (fun n (w : ℝ × Space) ↦ ((H n).value w : ℂ))
        (j + 2) t y).re + (1 / (2 * J)) ^ 2 *
        sphereLaplacian (fun x ↦ (H j).value (t, x)) y) (Ici a) t := by
  intro H
  rw [← inwardStepHeatSource_eq_slow_of_outer_le P (incidentLabels hN hΛ) c ℓ _
    ((S r).fast ()) H t y hy]
  cases j with
  | zero => exact hfirst t y
  | succ j =>
    have ht := (hist.step j (by omega)).heat () t t.property y
    have he := (hist.agree_completed (fun _ : Unit ↦ P)
      (show j + 1 ≤ r by omega) hr).2 () (j + 1) le_rfl
    have hs := hist.heat_source_eq (fun _ : Unit ↦ P) (show j ≤ r by omega) hr () t y
    dsimp only [H]
    rw [he, hs]
    exact ht.2

/-- The exterior linear radial transport and angular Laplacian cancel the
logarithmic forcing coefficient, using the round metric at every degree. -/
theorem History.exterior_slow_residual_coeff_eq_zero
    (hist : History (fun _ : Unit ↦ P) D₁ hN hΛ p c ℓ M S) {r : ℕ} (hr : r ≤ M)
    (hfirst : SolvesInwardSphericalHeat J
      (inwardStepHeatSource P (incidentLabels hN hΛ) c ℓ 2 ((S r).fast ()) ((S r).slow ()))
      ((S r).slow () 0))
    {j : ℕ} (hj : j ≤ r) (t : Ici a) (y : UnitSphere)
    (hy : ∀ k, 4 * D / J ≤ dist y (P.centers k)) :
    let H := (S r).slow ()
    (-2) * derivWithin (fun s ↦ (H j).value (s, y)) (Ici a) t +
      (J ^ 2)⁻¹ * sphereLaplacian (fun x ↦ (H j).value (t, x)) y / 2 +
      2 * (inwardSlowHeatSource a c ℓ (fun n (w : ℝ × Space) ↦ ((H n).value w : ℂ))
        (j + 2) t y).re = 0 := by
  intro H
  rw [(hist.exterior_slow_heat_equation P hr hfirst hj t y hy).derivWithin
    (uniqueDiffOn_Ici a t t.property)]
  have hJ : J ≠ 0 := (zero_lt_one.trans_le P.radius_ge_one).ne'
  field_simp [hJ]; ring


/-- The first two completed exterior slow profiles solve homogeneous heat
equations, including at the initial radius. -/
theorem History.exterior_slow_heat_equation_of_le_one
    (hist : History (fun _ : Unit ↦ P) D₁ hN hΛ p c ℓ M S) {r : ℕ} (hr : r ≤ M)
    (hfirst : SolvesInwardSphericalHeat J
      (inwardStepHeatSource P (incidentLabels hN hΛ) c ℓ 2 ((S r).fast ()) ((S r).slow ()))
      ((S r).slow () 0))
    {j : ℕ} (hj : j ≤ r) (hj₁ : j ≤ 1) (t : Ici a) (y : UnitSphere)
    (hy : ∀ k, 4 * D / J ≤ dist y (P.centers k)) :
    HasDerivWithinAt (fun s ↦ ((S r).slow () j).value (s, y))
      ((1 / (2 * J)) ^ 2 * sphereLaplacian (fun x ↦ ((S r).slow () j).value (t, x)) y)
      (Ici a) t := by
  have h := hist.exterior_slow_heat_equation P hr hfirst hj t y hy
  dsimp only at h
  rw [inwardSlowHeatSource_eq_zero_of_lt_four _ _ _ (by omega), Complex.zero_re, zero_add] at h
  exact h

private theorem sphericalLaplaceAt_const_add (b : ℝ) {F : Space → ℝ} {x : Space}
    (hF : ContDiffAt ℝ 2 F x) :
    sphericalLaplaceAt (fun y ↦ b + F y) x = sphericalLaplaceAt F x := by
  have he : (fun y ↦ b + F y) = (fun _ : Space ↦ b) + F := rfl
  have hL := (contDiffAt_const (c := b)).laplacian_add hF
  have hd : fderiv ℝ (fun y ↦ b + F y) = fderiv ℝ F :=
    funext fun y ↦ fderiv_const_add b
  rw [sphericalLaplaceAt, hd, sphericalLaplaceAt, he, hL, InnerProductSpace.laplacian_const,
    Pi.zero_apply, zero_add]

private theorem fderiv_comp_snd_apply (F : ℝ × Space → ℝ) (w v : ℝ × ℝ × Space) :
    fderiv ℝ (fun z : ℝ × ℝ × Space ↦ F z.2) w v = fderiv ℝ F w.2 v.2 := by
  let π := ContinuousLinearMap.snd ℝ ℝ (ℝ × Space)
  change fderiv ℝ (F ∘ π) w v = _
  by_cases hF : DifferentiableAt ℝ F w.2
  · have hF' : DifferentiableAt ℝ F (π w) := hF
    rw [fderiv_comp w hF' π.differentiableAt, ContinuousLinearMap.fderiv]
    rfl
  · have hn : ¬ DifferentiableAt ℝ (F ∘ π) w := by
      intro hf
      have hι : DifferentiableAt ℝ (fun v : ℝ × Space ↦ (w.1, v)) w.2 :=
        (differentiableAt_const w.1).prodMk differentiableAt_id
      have hh := hf.comp w.2 hι
      exact hF hh
    rw [fderiv_zero_of_not_differentiableAt hn, fderiv_zero_of_not_differentiableAt hF]
    rfl

private theorem phaseGraphRadial_comp_snd (F : ℝ × Space → ℝ) :
    phaseGraphRadial (fun w : ℝ × ℝ × Space ↦ F w.2) =
      fun w ↦ 2 * fderiv ℝ F w.2 (1, 0) := by
  funext w
  rw [phaseGraphRadial, fderiv_comp_snd_apply]

/-- The exterior value of the scaled model after substituting the global
heat equations. Each summand uses the radial derivative of the slow
coefficient and its scalar logarithmic forcing. -/
@[expose] def exteriorSlowModelRhs (T : InwardSequenceStage a (fun _ : Unit ↦ P.count))
    (c : ℕ → ℝ) (ℓ : ℝ) (r : ℕ) (ε K L δ : ℝ) (Gb : ℝ → ℝ)
    (κ : ℝ) (y : UnitSphere) : ℝ :=
  let G : ℝ × ℝ × Space → ℝ := fun z ↦
    Gb z.2.1 + inwardRadialCutoff (z.2.1 / K) * T.sphereSlow P r ε (z.2.1, z.2.2, 0)
  let R := phaseGraphRadial G
  let v := (0, κ, (y : Space))
  let H := T.slow ()
  (κ - 1 / R v) * fderiv ℝ R v (0, 1, 0) + δ * R v + 2 * L +
    inwardRadialCutoff (κ / K) *
      (∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) *
        (2 * derivWithin (fun s ↦ (H j).value (s, y)) (Ici a) κ -
          2 * (inwardSlowHeatSource a c ℓ (fun n (w : ℝ × Space) ↦ ((H n).value w : ℂ))
            (j + 2) κ y).re))

/-- In the exterior model the degree-two and degree-three forcing terms vanish
identically. This expression applies to the whole finite sum, so the lower
forcing terms also disappear in every differentiated identity. -/
theorem exteriorSlowModelRhs_eq_sum_Ico
    (T : InwardSequenceStage a (fun _ : Unit ↦ P.count))
    (c : ℕ → ℝ) (ℓ : ℝ) (r : ℕ) (ε K L δ : ℝ) (Gb : ℝ → ℝ)
    (κ : ℝ) (y : UnitSphere) :
    let G : ℝ × ℝ × Space → ℝ := fun z ↦
      Gb z.2.1 + inwardRadialCutoff (z.2.1 / K) * T.sphereSlow P r ε (z.2.1, z.2.2, 0)
    let R := phaseGraphRadial G
    let v := (0, κ, (y : Space))
    let H := T.slow ()
    exteriorSlowModelRhs P T c ℓ r ε K L δ Gb κ y =
      (κ - 1 / R v) * fderiv ℝ R v (0, 1, 0) + δ * R v + 2 * L +
        inwardRadialCutoff (κ / K) *
          ((∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) *
            (2 * derivWithin (fun s ↦ (H j).value (s, y)) (Ici a) κ)) -
          ∑ j ∈ Finset.Ico 2 (r + 1), ε ^ (j + 2) *
            (2 * (inwardSlowHeatSource a c ℓ (fun n (w : ℝ × Space) ↦ ((H n).value w : ℂ))
              (j + 2) κ y).re)) := by
  intro G R v H
  let f (j : ℕ) := ε ^ (j + 2) *
    (2 * (inwardSlowHeatSource a c ℓ (fun n (w : ℝ × Space) ↦ ((H n).value w : ℂ))
      (j + 2) κ y).re)
  have hsum : ∑ j ∈ Finset.Ico 2 (r + 1), f j = ∑ j ∈ Finset.range (r + 1), f j := by
    apply Finset.sum_subset (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
    intro j hj hnot
    have hlt : j + 2 < 4 := by
      have hmem := Finset.mem_range.mp hj
      by_contra! h
      exact hnot (Finset.mem_Ico.mpr ⟨by omega, hmem⟩)
    dsimp only [f]
    rw [inwardSlowHeatSource_eq_zero_of_lt_four _ _ _ hlt, Complex.zero_re, mul_zero, mul_zero]
  simpa only [exteriorSlowModelRhs, mul_sub, Finset.sum_sub_distrib, f] using
    congrArg (fun q ↦ (κ - 1 / R v) * fderiv ℝ R v (0, 1, 0) + δ * R v + 2 * L +
      inwardRadialCutoff (κ / K) * ((∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) *
        (2 * derivWithin (fun s ↦ (H j).value (s, y)) (Ici a) κ)) - q)) hsum.symm

/-- In the model applied to the global slow graph, the entire scaled angular
Laplacian is replaced by the radial heat transport and scalar logarithmic source.
The radial taper is retained exactly. -/
theorem History.acousticModelGraphRhs_sphereSlow_eq_exteriorSlowModelRhs
    (hist : History (fun _ : Unit ↦ P) D₁ hN hΛ p c ℓ M S) {r : ℕ} (hr : r ≤ M)
    (hfirst : SolvesInwardSphericalHeat J
      (inwardStepHeatSource P (incidentLabels hN hΛ) c ℓ 2 ((S r).fast ()) ((S r).slow ()))
      ((S r).slow () 0))
    (ε K L δ : ℝ) (Ω : ℝ × ℝ) (Gb : ℝ → ℝ) (t : ℝ) (κ : Ici a) (y : UnitSphere)
    (hy : ∀ k, 4 * D / J ≤ dist y (P.centers k)) :
    acousticModelGraphRhs J L δ
      (inwardPhysicalTaperedGraph K ε Ω Gb ((S r).sphereSlow P r ε)) t κ y =
      exteriorSlowModelRhs P (S r) c ℓ r ε K L δ Gb κ y := by
  let U (x : Space) := ∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) * ((S r).slow () j).value (κ, x)
  let χ := inwardRadialCutoff ((κ : ℝ) / K)
  have hH (j : ℕ) : ContDiff ℝ ∞ (fun x : Space ↦ ((S r).slow () j).value (κ, x)) :=
    ((S r).slow () j).smooth.comp_contDiff (contDiff_const.prodMk contDiff_id)
      (fun x ↦ ⟨κ.property, mem_univ x⟩)
  have hU : ContDiff ℝ ∞ U :=
    ContDiff.sum fun j _ ↦ contDiff_const.mul (hH j)
  have hLap : sphericalLaplaceAtRadius J (fun x ↦ Gb κ + χ * U x) y / 2 =
      χ * (∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) *
        (2 * derivWithin (fun s ↦ ((S r).slow () j).value (s, y)) (Ici a) κ -
          2 * (inwardSlowHeatSource a c ℓ
            (fun n (w : ℝ × Space) ↦ (((S r).slow () n).value w : ℂ)) (j + 2) κ y).re)) := by
    rw [sphericalLaplaceAtRadius,
      sphericalLaplaceAt_const_add _ ((contDiff_const.mul hU).contDiffAt.of_le (by simp)),
      sphericalLaplaceAt_const_mul _ (hU.contDiffAt.of_le (by simp))]
    dsimp only [U]
    rw [sphericalLaplaceAt_finset_sum (Finset.range (r + 1))
      (fun j _ ↦ ((contDiff_const.mul (hH j)).contDiffAt.of_le (by simp)))]
    simp_rw [sphericalLaplaceAt_const_mul _ ((hH _).contDiffAt.of_le (by simp)),
      ← sphereLaplacian_restrict (hH _) y]
    calc
      _ = χ * (((J ^ 2)⁻¹ / 2) * ∑ j ∈ Finset.range (r + 1),
          ε ^ (j + 2) * sphereLaplacian (fun x ↦ ((S r).slow () j).value (κ, x)) y) := by ring
      _ = _ := by
        rw [Finset.mul_sum]
        refine congrArg (χ * ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
        have he := hist.exterior_slow_residual_coeff_eq_zero P hr hfirst
          (Finset.mem_range_succ_iff.mp hj) κ y hy
        dsimp only at he
        rw [mul_left_comm]
        refine congrArg (ε ^ (j + 2) * ·) ?_
        linarith only [he]
  let F (w : ℝ × Space) := Gb w.1 + inwardRadialCutoff (w.1 / K) *
    (S r).sphereSlow P r ε (w.1, w.2, 0)
  have hG : inwardPhysicalTaperedGraph K ε Ω Gb ((S r).sphereSlow P r ε) =
      fun z : ℝ × ℝ × Space ↦ F z.2 := rfl
  let V (w : ℝ × Space) := 2 * fderiv ℝ F w (1, 0)
  have hR : phaseGraphRadial (fun z : ℝ × ℝ × Space ↦ F z.2) = fun z ↦ V z.2 :=
    phaseGraphRadial_comp_snd F
  rw [hG, acousticModelGraphRhs, exteriorSlowModelRhs]
  change _ =
    (κ - 1 / phaseGraphRadial (fun z ↦ F z.2) (0, κ, (y : Space))) *
      fderiv ℝ (phaseGraphRadial (fun z ↦ F z.2)) (0, κ, (y : Space)) (0, 1, 0) +
      δ * phaseGraphRadial (fun z ↦ F z.2) (0, κ, (y : Space)) + 2 * L + _
  rw [show (fun x ↦ F (κ, x)) = (fun x ↦ Gb κ + χ * U x) from rfl, hLap]
  dsimp only
  rw [hR, fderiv_comp_snd_apply V (t, κ, (y : Space)) (1, 0, 0),
    fderiv_comp_snd_apply V (t, κ, (y : Space)) (0, 1, 0),
    fderiv_comp_snd_apply V (0, κ, (y : Space)) (0, 1, 0)]
  rw [show ((1, 0, 0) : ℝ × ℝ × Space).2 = 0 from rfl, map_zero, zero_add]
  change _ + χ * _ + _ + _ = _ + _ + _ + χ * _
  ring

/-- All within derivatives of the actual patched model on the exterior coincide
with the derivatives of the exterior operator after the heat substitution.
The radial coordinate may attain the closed initial endpoint. -/
theorem History.iteratedFDerivWithin_acousticModelGraphRhs_eq_exteriorSlowModelRhs
    (hist : History (fun _ : Unit ↦ P) D₁ hN hΛ p c ℓ M S) {r : ℕ} (hr : r ≤ M)
    (hfirst : SolvesInwardSphericalHeat J
      (inwardStepHeatSource P (incidentLabels hN hΛ) c ℓ 2 ((S r).fast ()) ((S r).slow ()))
      ((S r).slow () 0))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E} {x : E}
    (ε K L δ : ℝ) (Ω : ℝ × ℝ) (Gb : ℝ → ℝ)
    (t κ : E → ℝ) (y : E → UnitSphere)
    (hc : ContinuousWithinAt (fun z ↦ (t z, κ z, (y z : Space))) s x)
    (hx : x ∈ s) (hκ : MapsTo κ s (Ici a))
    (hy : ∀ k, 4 * D / J < dist (y x : Space) (P.centers k : Space)) (n : ℕ) :
    iteratedFDerivWithin ℝ n (fun z ↦ acousticModelGraphRhs J L δ
      (inwardPhysicalTaperedGraph K ε Ω Gb ((S r).sphereCorrection P (incidentLabels hN hΛ) r ε))
      (t z) (κ z) (y z)) s x =
    iteratedFDerivWithin ℝ n
      (fun z ↦ exteriorSlowModelRhs P (S r) c ℓ r ε K L δ Gb (κ z) (y z)) s x := by
  refine (((S r).iteratedFDerivWithin_acousticModelGraphRhs_sphereCorrection_local P
    (incidentLabels hN hΛ) r n ε K L δ Ω Gb t κ y hc).2.2 hy).trans ?_
  have hyc : ContinuousWithinAt (fun z ↦ (y z : Space)) s x := hc.snd.snd
  have he : ∀ᶠ z in 𝓝[s] x, ∀ k, 4 * D / J < dist (y z : Space) (P.centers k : Space) := by
    rw [Filter.eventually_all]
    intro k
    exact (hyc.dist continuousWithinAt_const).eventually (Ioi_mem_nhds (hy k))
  have hlocal (z : E) (hz : z ∈ s)
      (hyz : ∀ k, 4 * D / J ≤ dist (y z : Space) (P.centers k : Space)) :=
    hist.acousticModelGraphRhs_sphereSlow_eq_exteriorSlowModelRhs P hr hfirst ε K L δ Ω Gb
      (t z) ⟨κ z, hκ hz⟩ (y z) hyz
  have heq : (fun z ↦ acousticModelGraphRhs J L δ
      (inwardPhysicalTaperedGraph K ε Ω Gb ((S r).sphereSlow P r ε)) (t z) (κ z) (y z)) =ᶠ[𝓝[s] x]
      fun z ↦ exteriorSlowModelRhs P (S r) c ℓ r ε K L δ Gb (κ z) (y z) := by
    filter_upwards [eventually_mem_nhdsWithin, he] with z hz hyz
    exact hlocal z hz (fun k ↦ (hyz k).le)
  exact heq.iteratedFDerivWithin_eq (hlocal x hx (fun k ↦ (hy k).le)) n

end InwardSequenceStage

/-- The physical-scale construction gives one family of full histories on which
every completed exterior slow residual coefficient vanishes. The scale and
initial radius are those of the construction for each positive parameter. -/
theorem exists_physical_scale_histories_exterior_slow_cancellation
    {N Λ : ℕ} (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) (M : ℕ) {d : ℝ} (hd : 1 ≤ d) : (by
  exact
    let hN₀ : 0 < N := (by decide : 0 < (56033280 : ℕ)).trans_le hN
    ∃ (aStar : ℝ) (c : ℕ → ℝ) (ε₀ : ℝ), 0 < ε₀ ∧
      let ℓ := (aStar / 16) / ((Λ : ℝ) ^ 2 * N)
      let I := Ioo (0 : ℝ) ε₀
      let ε : I → ℝ := Subtype.val
      let a := fun u => 1 - ε u ^ (1 / 8 : ℝ)
      let D := fun u => ε u ^ (-1 / 256 : ℝ)
      let D₁ := fun u => ε u ^ (-1 / 128 : ℝ)
      ∃ exponent : I → ℕ,
        let J := fun u => nullSphereRadius ((2 / ((exponent u : ℝ) - 1)) * (ε u ^ 2 * ℓ))
        ∃ (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) d)
          (p : ∀ u k, InitialProfile (a u) (incidentLabels hN₀ hΛ) ((P u).envelope k))
          (S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit => (P u).count)),
          (∀ u, InwardSequenceStage.History (fun _ : Unit => P u) (fun _ => D₁ u)
            hN₀ hΛ (fun _ => p u) c ℓ M (S u)) ∧
          ∀ u r, r ≤ M → ∀ j ≤ r, ∀ (t : Ici (a u)) (y : UnitSphere),
            (∀ k, 4 * D u / J u ≤ dist y ((P u).centers k)) →
            let H := (S u r).slow ()
            (-2) * derivWithin (fun s ↦ (H j).value (s, y)) (Ici (a u)) t +
              ((J u) ^ 2)⁻¹ * sphereLaplacian (fun x ↦ (H j).value (t, x)) y / 2 +
              2 * (inwardSlowHeatSource (a u) c ℓ
                (fun n (w : ℝ × Space) ↦ ((H n).value w : ℂ)) (j + 2) t y).re = 0) := by
  intro hN₀
  obtain ⟨aStar, c, ε₀, hε₀, _, _, _, _, _, _, exponent, _, _,
    P, p, _, S, _, _, _, _, hist, hproperties, _⟩ :=
    exists_uniform_inward_singleton_histories_physical_scale hN hΛ M d hd
  refine ⟨aStar, c, ε₀, hε₀, exponent, P, p, S, hist, ?_⟩
  intro u r hr j hj t y hy
  exact (hist u).exterior_slow_residual_coeff_eq_zero (P u) hr
    ((hproperties u).2.2.2.2.2.1 r hr) hj t y hy

end

end NLW
