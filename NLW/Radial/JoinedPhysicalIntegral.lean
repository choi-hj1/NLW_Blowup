module

public import NLW.Radial.JoinedPhysicalInverse

import all NLW.Radial.BallParts
import all NLW.Radial.OuterParts
import all NLW.Radial.OuterAverage
import NLW.Angular.InverseWords
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! # Integration of the physical joined multiplier fields -/

public section

open Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Interval Topology

namespace NLW

local notation "Z" => OuterTorus × UnitSphere
local notation "E" => EuclideanSpace ℝ (Fin 3 × Fin 3)

private instance : CompactSpace UnitSphere :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space) 1)

local macro "joined_continuity" : tactic =>
  `(tactic| repeat' first
    | assumption
    | exact continuousOn_const
    | exact continuous_fst.continuousOn
    | apply Continuous.continuousOn <;> assumption
    | apply ContinuousOn.inner (𝕜 := ℝ)
    | apply ContinuousOn.norm
    | apply ContinuousOn.smul
    | apply ContinuousOn.add
    | apply ContinuousOn.sub
    | apply ContinuousOn.mul
    | apply ContinuousOn.neg
    | apply ContinuousOn.pow
    | apply ContinuousOn.div_const)

private theorem joined_phase_zero (Ω : ℝ × ℝ) (θ : OuterTorus) :
    θ + outerPhaseShift Ω 0 = θ := by simp [outerPhaseShift]

private theorem joined_radial_slice {a b : ℝ} {f : ℝ × Z → ℝ}
    (hf : ContinuousOn f (Icc a b ×ˢ univ)) (z : Z) :
    ContinuousOn (fun x => f (x, z)) (Icc a b) :=
  hf.comp (continuous_id.prodMk continuous_const).continuousOn
    (fun _ hx => ⟨hx, mem_univ _⟩)

private theorem joined_transverse_slice {A : Type*} [TopologicalSpace A]
    {S : Set ℝ} {f : ℝ × Z → A}
    (hf : ContinuousOn f (S ×ˢ univ)) {r : ℝ} (hr : r ∈ S) :
    Continuous (fun z => f (r, z)) :=
  hf.comp_continuous (continuous_const.prodMk continuous_id) (fun _ => ⟨hr, mem_univ _⟩)

private theorem joined_compact_strip_integrable {a b : ℝ} {f : ℝ × Z → ℝ}
    (hf : ContinuousOn f (Icc a b ×ˢ univ)) :
    Integrable f ((volume.restrict (Ioc a b)).prod outerTransverseMeasure) := by
  rw [Measure.restrict_prod_eq_prod_univ]
  exact (hf.integrableOn_compact (isCompact_Icc.prod isCompact_univ)).mono_set
    (prod_mono Ioc_subset_Icc_self Subset.rfl)

private theorem joined_rotation_continuous {w : ℝ → Space → ℝ}
    (hw : ContDiff ℝ ∞ (uncurry w)) (R : ℝ) :
    Continuous (fun q : ℝ × Z => outerRotationGradient R (w q.1) q.2.2) := by
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro ij
  let f := fun q : ℝ × Z => (q.1, (q.2.2 : Space))
  have hf : Continuous f :=
    continuous_fst.prodMk (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd))
  exact ((contDiff_uncurry_scaledAngularWord R [ij] hw).continuous.comp hf).const_mul _

private theorem joined_contDiff_radial_jet {w : ℝ → Space → ℝ}
    (hw : ContDiff ℝ ∞ (uncurry w)) :
    ContDiff ℝ ∞ (uncurry fun r y => deriv (fun t => w t y) r) := by
  have he (q : ℝ × Space) :
      deriv (fun t => w t q.2) q.1 = fderiv ℝ (uncurry w) q (1, 0) := by
    have hd : HasDerivAt (fun t : ℝ => (t, q.2)) (1, 0) q.1 :=
      HasDerivAt.prodMk (hasDerivAt_id' q.1) (hasDerivAt_const q.1 q.2)
    exact ((hw.differentiable (by simp) q).hasFDerivAt.comp_hasDerivAt q.1 hd).deriv
  simp_rw [uncurry_def, he]
  exact (hw.fderiv_right (by simp)).clm_apply contDiff_const

private theorem joined_radial_continuous {w : ℝ → Space → ℝ}
    (hw : Continuous (uncurry w)) :
    Continuous (fun q : ℝ × Z => w q.1 q.2.2) :=
  hw.comp (continuous_fst.prodMk (continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)))

private theorem joined_modal_sum_continuous {ι : Type*} (s : Finset ι)
    {S : Set ℝ} {m : ι → ℤ × ℤ} {Y : ι → Space → ℝ} {u : ι → ℝ → ℂ}
    (hu : ∀ i ∈ s, ContinuousOn (u i) S) (hY : ∀ i ∈ s, Continuous (Y i)) :
    ContinuousOn (fun z : ℝ × Z => ∑ i ∈ s, matchedTorusPair (m i) z.2.1 (Y i z.2.2) (u i z.1))
      (S ×ˢ univ) :=
  continuousOn_finsetSum s fun i hi => continuousOn_matchedTorusPair_transverse (hu i hi) _ (hY i hi)

private theorem joined_modal_sum_gradient_continuous {ι : Type*} (s : Finset ι)
    (R : ℝ) {S : Set ℝ} {m : ι → ℤ × ℤ} {Y : ι → Space → ℝ} {u : ι → ℝ → ℂ}
    (hu : ∀ i ∈ s, ContinuousOn (u i) S) (hY : ∀ i ∈ s, ContDiff ℝ ∞ (Y i)) :
    ContinuousOn (fun z : ℝ × Z => outerRotationGradient R
      (fun y => ∑ i ∈ s, matchedTorusPair (m i) z.2.1 (Y i y) (u i z.1)) z.2.2)
      (S ×ˢ univ) := by
  apply (continuousOn_finsetSum s fun i hi =>
    continuousOn_outerRotationGradient_matchedTorusPair_transverse (hu i hi) R (m i) (hY i hi)).congr
  intro z _
  exact outerRotationGradient_finset_sum s R (fun i hi => (hY i hi).mul contDiff_const) _

private theorem joined_modal_sum_lap_continuous {ι : Type*} (s : Finset ι)
    {S : Set ℝ} {m : ι → ℤ × ℤ} {Y : ι → Space → ℝ} {u : ι → ℝ → ℂ} {l : ι → ℕ}
    (hu : ∀ i ∈ s, ContinuousOn (u i) S) (hY : ∀ i ∈ s, IsSolidHarmonic (l i) (Y i)) :
    ContinuousOn (fun z : ℝ × Z => sphereLaplacian
      (fun y : UnitSphere => ∑ i ∈ s, matchedTorusPair (m i) z.2.1 (Y i y) (u i z.1)) z.2.2)
      (S ×ˢ univ) := by
  apply (continuousOn_finsetSum s fun i hi =>
    (continuousOn_matchedTorusPair_transverse (hu i hi) (m i)
      (hY i hi).contDiff.continuous).const_mul (-(l i : ℝ) * (l i + 1))).congr
  intro z _
  dsimp only
  rw [sphereLaplacian_restrict_finset_sum s
    (F := fun i y => matchedTorusPair (m i) z.2.1 (Y i y) (u i z.1))
    (fun i hi => (hY i hi).contDiff.mul contDiff_const)]
  exact Finset.sum_congr rfl fun i hi =>
    (hY i hi).sphereLaplacian_matchedTorusPair (m i) z.2.1 (u i z.1) z.2.2

private theorem joined_continuousOn_phase_jet {ι : Type*} (s : Finset ι)
    {S : Set ℝ} {m : ι → ℤ × ℤ} {Y : ι → Space → ℝ} {u : ι → ℝ → ℂ}
    {Ω : ℝ × ℝ} {ε : ℝ} (hε : ε ≠ 0) (slow : Bool)
    (hu : ∀ i ∈ s, ContinuousOn (u i) S) (hY : ∀ i ∈ s, Continuous (Y i)) :
    let velocity := if slow then ε • ballPhysicalTorusVelocity Ω ε else ballPhysicalTorusVelocity Ω ε
    ContinuousOn (fun z : ℝ × Z => deriv (fun t =>
      ∑ i ∈ s, matchedTorusPair (m i) (z.2.1 + outerPhaseShift velocity t) (Y i z.2.2) (u i z.1)) 0)
      (S ×ˢ univ) := by
  intro velocity
  let freq := fun i => if slow then ε * matchedBallFrequency (m i) Ω ε
    else matchedBallFrequency (m i) Ω ε
  apply (joined_modal_sum_continuous s (m := m) (Y := Y)
    (u := fun i r => Complex.I * (freq i : ℂ) * u i r)
    (fun i hi => (hu i hi).const_mul _) hY).congr
  intro z _
  have hd (i : ι) : HasDerivAt
      (fun t => matchedTorusPair (m i) (z.2.1 + outerPhaseShift velocity t) (Y i z.2.2) (u i z.1))
      (matchedTorusPair (m i) z.2.1 (Y i z.2.2) (Complex.I * (freq i : ℂ) * u i z.1)) 0 := by
    cases slow
    · simpa only [velocity, freq, Bool.false_eq_true, ite_false, joined_phase_zero] using
        hasDerivAt_matchedTorusPair_physicalFlow (m i) Ω hε z.2.1 (Y i z.2.2) (u i z.1) 0
    · simpa only [velocity, freq, ite_true, joined_phase_zero] using
        hasDerivAt_matchedTorusPair_shellFlow (m i) Ω hε z.2.1 (Y i z.2.2) (u i z.1) 0
  exact (HasDerivAt.fun_sum fun i _ => hd i).deriv

private theorem joined_continuousOn_coefficients {a b : ℝ} {F : ℝ → ℝ} (hab : a < b)
    (hF : ∀ x ∈ Icc a b, ContDiffAt ℝ 1 F x) :
    ContinuousOn F (Icc a b) ∧ ContinuousOn (deriv F) (Icc a b) := by
  have h : ContDiffOn ℝ 1 F (Icc a b) := fun x hx => (hF x hx).contDiffWithinAt
  refine ⟨h.continuousOn, (h.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).congr ?_⟩
  intro x hx
  exact (((hF x hx).differentiableAt_one.hasDerivAt).hasDerivWithinAt.derivWithin
    (uniqueDiffOn_Icc hab x hx)).symm

private theorem joined_shell_multiplier_integrability
    {c : OuterCoefficients} {a : ℝ} (ha : a < c.xc)
    (hcP : ∀ x ∈ Icc a c.xc, ContDiffAt ℝ 1 c.P x)
    (hcb : ∀ x ∈ Icc a c.xc, ContDiffAt ℝ 1 c.b x)
    (hcq : ∀ x ∈ Icc a c.xc, ContDiffAt ℝ 1 c.q x)
    (j : Z → OuterFields E) (ρ : Space → ℝ) {R : ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ y, ρ y ≠ 0)
    (hderiv : ∀ q ∈ Icc a c.xc ×ˢ (univ : Set Z), OuterHasDerivatives c (j q.2) q.1 0)
    (hF : ContinuousOn (fun q : ℝ × Z => (j q.2).F q.1 0) (Icc a c.xc ×ˢ univ))
    (hU : ContinuousOn (fun q : ℝ × Z => (j q.2).U q.1 0) (Icc a c.xc ×ˢ univ))
    (hV : ContinuousOn (fun q : ℝ × Z => (j q.2).V q.1 0) (Icc a c.xc ×ˢ univ))
    (hG : ContinuousOn (fun q : ℝ × Z => (j q.2).G q.1 0) (Icc a c.xc ×ˢ univ))
    (hGU : ContinuousOn (fun q : ℝ × Z => (j q.2).GU q.1 0) (Icc a c.xc ×ˢ univ))
    (hGV : ContinuousOn (fun q : ℝ × Z => (j q.2).GV q.1 0) (Icc a c.xc ×ˢ univ))
    (hLap : ContinuousOn (fun q : ℝ × Z => (j q.2).lap q.1 0) (Icc a c.xc ×ˢ univ))
    (hUr : ContinuousOn (fun q : ℝ × Z => deriv (fun x => (j q.2).U x 0) q.1) (Icc a c.xc ×ˢ univ))
    (hUt : ContinuousOn (fun q : ℝ × Z => deriv ((j q.2).U q.1) 0) (Icc a c.xc ×ˢ univ)) :
    (∀ z, IntervalIntegrable (fun x => deriv (fun t => c.radialFlux (j z) (ρ z.2) t 0) x)
      volume a c.xc) ∧
    ContinuousOn (fun q : ℝ × Z => deriv (c.timeFlux (j q.2) (ρ q.2.2) q.1) 0)
      (Icc a c.xc ×ˢ univ) ∧
    ContinuousOn (fun q : ℝ × Z =>
      c.angularFluxDiv (j q.2) (ρ q.2.2) (outerLogWeightGradient R ρ q.2.2) q.1 0)
      (Icc a c.xc ×ˢ univ) ∧
    ContinuousOn (fun q : ℝ × Z =>
      c.bulk (j q.2) (ρ q.2.2) (outerLogWeightGradient R ρ q.2.2) q.1 0)
      (Icc a c.xc ×ˢ univ) := by
  let S := Icc a c.xc ×ˢ (univ : Set Z)
  have hlift {F : ℝ → ℝ} (hF : ContinuousOn F (Icc a c.xc)) :
      ContinuousOn (fun q : ℝ × Z => F q.1) S :=
    hF.comp continuous_fst.continuousOn (fun _ hz => hz.1)
  obtain ⟨hP₀, hP₁⟩ := joined_continuousOn_coefficients ha hcP
  obtain ⟨hb₀, hb₁⟩ := joined_continuousOn_coefficients ha hcb
  obtain ⟨hq₀, hq₁⟩ := joined_continuousOn_coefficients ha hcq
  have hP := hlift hP₀
  have hb := hlift hb₀
  have hq := hlift hq₀
  have hP' := hlift hP₁
  have hb' := hlift hb₁
  have hq' := hlift hq₁
  have hangle : Continuous (fun q : ℝ × Z => (q.2.2 : Space)) :=
    continuous_subtypeVal.comp (continuous_snd.comp continuous_snd)
  have hρc : ContinuousOn (fun q : ℝ × Z => ρ q.2.2) S :=
    (hρ.continuous.comp hangle).continuousOn
  have hW : ContinuousOn (fun q : ℝ × Z => outerLogWeightGradient R ρ q.2.2) S := by
    unfold outerLogWeightGradient
    exact (hρc.inv₀ (fun q _ => hρ₀ q.2.2)).smul
      ((continuous_outerRotationGradient R hρ).comp hangle).continuousOn
  have heta : ContinuousOn (fun q : ℝ × Z => c.eta q.1) S :=
    ((show Differentiable ℝ c.eta from fun x =>
      (c.hasDerivAt_eta x).differentiableAt).continuous.comp continuous_fst).continuousOn
  refine ⟨fun z => (joined_radial_slice (f := fun q =>
    deriv (fun t => c.radialFlux (j q.2) (ρ q.2.2) t 0) q.1) ?_ z).intervalIntegrable_of_Icc ha.le,
    ?_, ?_, ?_⟩
  · refine ContinuousOn.congr (f := fun z : ℝ × Z => (ρ z.2.2 * (deriv c.P z.1 / 2 * (j z.2).U z.1 0 ^ 2 + c.P z.1 * (j z.2).U z.1 0 * deriv (fun y => (j z.2).U y 0) z.1
        - deriv c.b z.1 / 8 * ‖(j z.2).G z.1 0‖ ^ 2 - c.b z.1 / 4 * ⟪(j z.2).G z.1 0, (j z.2).GU z.1 0⟫_ℝ
        - deriv c.q z.1 / 2 * (j z.2).F z.1 0 ^ 2 - c.q z.1 * (j z.2).F z.1 0 * (j z.2).U z.1 0)
      + ρ z.2.2 * (c.eps * c.lam / c.K) * (c.k / 2 * (j z.2).V z.1 0 ^ 2 +
          c.P z.1 * (j z.2).U z.1 0 * (j z.2).V z.1 0)
      + ρ z.2.2 * c.eta z.1 * (c.k * (j z.2).V z.1 0 * deriv ((j z.2).U z.1) 0 +
          (deriv c.P z.1 * (j z.2).U z.1 0 + c.P z.1 * deriv (fun y => (j z.2).U y 0) z.1) * (j z.2).V z.1 0 +
          c.P z.1 * (j z.2).U z.1 0 * deriv ((j z.2).U z.1) 0)
      + ρ z.2.2 * (c.eps * c.lam) * ((deriv c.P z.1 * (j z.2).U z.1 0 +
          c.P z.1 * deriv (fun y => (j z.2).U y 0) z.1) * (j z.2).F z.1 0 + c.P z.1 * (j z.2).U z.1 0 ^ 2 -
          c.eps * c.B * (j z.2).F z.1 0 * (j z.2).U z.1 0))) ?_ ?_
    · simp only [div_eq_mul_inv]
      joined_continuity
    · intro q h
      exact ((hderiv q h).radialFlux_hasDerivAt (ρ q.2.2)).deriv
  · refine ContinuousOn.congr (f := fun q : ℝ × Z =>
      ρ q.2.2 * ((c.k - c.eta q.1 * c.P q.1) * (j q.2).U q.1 0 * deriv ((j q.2).U q.1) 0 +
        c.k * (c.eps * c.lam) * ((j q.2).V q.1 0 * (j q.2).U q.1 0 +
          (j q.2).F q.1 0 * deriv ((j q.2).U q.1) 0) -
        c.eta q.1 * c.b q.1 / 4 * ⟪(j q.2).G q.1 0, (j q.2).GV q.1 0⟫_ℝ -
        c.eta q.1 * c.q q.1 * (j q.2).F q.1 0 * (j q.2).V q.1 0)) ?_ ?_
    · simp only [div_eq_mul_inv]
      joined_continuity
    · intro q h
      exact (hderiv q h).timeFlux_deriv (ρ q.2.2)
  · have hM := (hU.add (heta.mul hV)).add (hF.const_mul (c.eps * c.lam))
    have hcoef : ContinuousOn (fun _ : ℝ × Z => c.eps * c.lam) S := continuousOn_const
    have hMG := (hGU.add (heta.smul hGV)).add (hcoef.smul hG)
    unfold OuterCoefficients.angularFluxDiv outerAngularProductDiv OuterCoefficients.multiplier
    exact (hb.div_const _).mul (((hρc.mul hM).mul hLap).add
      (((hρc.smul hMG).add (hM.smul (hρc.smul hW))).inner hG))
  · unfold OuterCoefficients.bulk outerQuadratic
    simp only [div_eq_mul_inv]
    joined_continuity

private theorem joined_cosh_sinh_smooth {ξ A : ℝ → ℝ} {α : ℝ}
    (hξ : ContDiff ℝ ∞ ξ) (hA : ContDiff ℝ ∞ A) :
    let b := localizedBallCoefficients α ξ A
    ContDiffOn ℝ ∞ b.C {r | 0 < ξ r} ∧ ContDiffOn ℝ ∞ b.Q {r | 0 < ξ r} := by
  intro b
  have hn (r : ℝ) (hr : r ∈ {r | 0 < ξ r}) : Real.sinh (ξ r) ^ 2 ≠ 0 :=
    pow_ne_zero _ (Real.sinh_pos_iff.mpr hr).ne'
  have hd : ContDiffOn ℝ ∞ (fun r => Real.sinh (ξ r) ^ 2) {r | 0 < ξ r} :=
    ((Real.contDiff_sinh.comp hξ).pow 2).contDiffOn
  exact ⟨hA.contDiffOn.div hd hn, ((contDiff_const.sub hA).contDiffOn.div hd hn).add
    contDiffOn_const⟩

private theorem joined_ball_axis_integral
    {α δ rc m NA M : ℝ} {ξ A v : ℝ → ℝ}
    (hAeq : A = fun r => radialA α (v r))
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hδc : δ ≤ rc) (hm : 0 < m) (hM : 0 ≤ M)
    (hclock : ∀ r ∈ Ioc 0 δ, m * r ≤ ξ r)
    (hAbound : ∀ r ∈ Ioc 0 δ, ‖A r‖ ≤ NA)
    (f : Z → BallFields E) (p : UnitSphere → BallWeights E)
    (haxis : ∀ r ∈ Ioc 0 δ, ∀ z, ‖(f z).F r 0‖ ≤ M * r ∧ ‖(f z).V r 0‖ ≤ M * r ∧
      ‖(f z).G r 0‖ ≤ M * r ∧ ‖(f z).lap r 0‖ ≤ M * r)
    (hU : ContinuousOn (fun q : ℝ × Z => (f q.2).U q.1 0) (Icc 0 rc ×ˢ univ))
    (hUr : ContinuousOn (fun q : ℝ × Z => deriv (fun x => (f q.2).U x 0) q.1) (Icc 0 rc ×ˢ univ))
    (hUt : ContinuousOn (fun q : ℝ × Z => deriv ((f q.2).U q.1) 0) (Icc 0 rc ×ˢ univ))
    (hW : Continuous (fun q : ℝ × Z => (p q.2.2).w q.1))
    (hW₁ : Continuous (fun q : ℝ × Z => deriv (p q.2.2).w q.1))
    (hW₂ : Continuous (fun q : ℝ × Z => deriv (deriv (p q.2.2).w) q.1))
    (hloc : ∀ r ∈ Ioc 0 δ, ∀ z : Z,
      (p z.2).a =ᶠ[𝓝 r] (fun _ => 0) ∧ (p z.2).Ga r = 0 ∧ (p z.2).Gw r = 0) :
    let b := localizedBallCoefficients α ξ A
    let pair := fun q : ℝ × Z => b.multiplierPairing (f q.2) (p q.2.2) q.1 0
    let bulk := fun q : ℝ × Z => b.multiplierBulk (f q.2) (p q.2.2) q.1 0
    let μ := (volume.restrict (Ioc 0 rc)).prod outerTransverseMeasure
    ContinuousOn pair (Ioc 0 rc ×ˢ univ) → ContinuousOn bulk (Ioc 0 rc ×ˢ univ) →
      Integrable pair μ ∧ Integrable bulk μ := by
  intro b pair bulk μ hPair hBulk
  have hCompact : IsCompact (Icc (0 : ℝ) rc ×ˢ (univ : Set Z)) :=
    isCompact_Icc.prod isCompact_univ
  have hbound {F : ℝ × Z → ℝ} (hF : ContinuousOn F (Icc 0 rc ×ˢ univ)) :
      ∃ L, ∀ q ∈ Icc 0 rc ×ˢ univ, ‖F q‖ ≤ L :=
    hCompact.exists_bound_of_continuousOn hF
  let J := fun q : ℝ × Z => ‖(f q.2).U q.1 0‖ + ‖deriv (fun x => (f q.2).U x 0) q.1‖ +
    ‖deriv ((f q.2).U q.1) 0‖ + ‖(p q.2.2).w q.1‖ + ‖deriv (p q.2.2).w q.1‖ +
    ‖deriv (deriv (p q.2.2).w) q.1‖
  obtain ⟨L, hLbound⟩ := hbound (F := J)
    (((((hU.norm.add hUr.norm).add hUt.norm).add hW.continuousOn.norm).add
      hW₁.continuousOn.norm).add hW₂.continuousOn.norm)
  let B := max M L
  have hj (r : ℝ) (hr : r ∈ Ioc 0 δ) (z : Z) : J (r, z) ≤ B := by
    have he : J (r, z) ≤ ‖J (r, z)‖ := Real.norm_eq_abs _ ▸ le_abs_self _
    exact he.trans ((hLbound (r, z) ⟨⟨hr.1.le, hr.2.trans hδc⟩, mem_univ _⟩).trans
      (le_max_right _ _))
  have haxis' (r : ℝ) (hr : r ∈ Ioc 0 δ) (z : Z) :=
    mul_le_mul_of_nonneg_right (le_max_left M L) hr.1.le
  have hAb (r : ℝ) (hr : r ∈ Ioc 0 δ) : ‖radialA α (v r)‖ ≤ NA := by
    simpa only [hAeq] using hAbound r hr
  have hPB := integrable_localizedBall_pairing_and_bulk_of_axis_jets (μ := outerTransverseMeasure)
    (α := α) (v := v) f (fun z => p z.2) hδ hδ₁ hδc hm (hM.trans (le_max_left _ _)) hclock hAb
    (fun r hr z => (haxis r hr z).1.trans (haxis' r hr z))
    (fun r hr z => (haxis r hr z).2.1.trans (haxis' r hr z))
    (fun r hr z => (haxis r hr z).2.2.1.trans (haxis' r hr z))
    (fun r hr z => (haxis r hr z).2.2.2.trans (haxis' r hr z))
    (fun r hr z => by have h := hj r hr z; dsimp only [J] at h; linarith only [h, norm_nonneg (deriv (fun x => (f z).U x 0) r), norm_nonneg (deriv ((f z).U r) 0), norm_nonneg ((p z.2).w r), norm_nonneg (deriv (p z.2).w r), norm_nonneg (deriv (deriv (p z.2).w) r)])
    (fun r hr z => by have h := hj r hr z; dsimp only [J] at h; linarith only [h, norm_nonneg ((f z).U r 0), norm_nonneg (deriv ((f z).U r) 0), norm_nonneg ((p z.2).w r), norm_nonneg (deriv (p z.2).w r), norm_nonneg (deriv (deriv (p z.2).w) r)])
    (fun r hr z => by have h := hj r hr z; dsimp only [J] at h; linarith only [h, norm_nonneg ((f z).U r 0), norm_nonneg (deriv (fun x => (f z).U x 0) r), norm_nonneg ((p z.2).w r), norm_nonneg (deriv (p z.2).w r), norm_nonneg (deriv (deriv (p z.2).w) r)])
    (fun r hr z => by have h := hj r hr z; dsimp only [J] at h; linarith only [h, norm_nonneg ((f z).U r 0), norm_nonneg (deriv (fun x => (f z).U x 0) r), norm_nonneg (deriv ((f z).U r) 0), norm_nonneg (deriv (p z.2).w r), norm_nonneg (deriv (deriv (p z.2).w) r)])
    (fun r hr z => by have h := hj r hr z; dsimp only [J] at h; linarith only [h, norm_nonneg ((f z).U r 0), norm_nonneg (deriv (fun x => (f z).U x 0) r), norm_nonneg (deriv ((f z).U r) 0), norm_nonneg ((p z.2).w r), norm_nonneg (deriv (deriv (p z.2).w) r)])
    (fun r hr z => by have h := hj r hr z; dsimp only [J] at h; linarith only [h, norm_nonneg ((f z).U r 0), norm_nonneg (deriv (fun x => (f z).U x 0) r), norm_nonneg (deriv ((f z).U r) 0), norm_nonneg ((p z.2).w r), norm_nonneg (deriv (p z.2).w r)])
    (fun r hr z => (hloc r hr z).1) (fun r hr z => (hloc r hr z).2.1)
    (fun r hr z => (hloc r hr z).2.2)
  simpa only [pair, bulk, b, hAeq] using
    hPB (by simpa only [pair, b, hAeq] using hPair)
      (by simpa only [bulk, b, hAeq] using hBulk)

private theorem joined_localized_ball_integrability
    {α ε P rc : ℝ} {ψ ξ γ A v : ℝ → ℝ} (N : ℕ) (ystar : UnitSphere)
    (hψ : ContDiff ℝ ∞ ψ) (hξ : ContDiff ℝ ∞ ξ)
    (hγ : ContDiff ℝ ∞ γ) (hA : ContDiff ℝ ∞ A)
    (hAeq : A = fun r => radialA α (v r))
    (hpos : ∀ r ∈ Ioc 0 rc, 0 < ξ r)
    (hψ₀ : ∀ r, 0 ≤ ψ r) (hψzero : ∀ r ≤ 1, ψ r = 0)
    {δ m NA M : ℝ} (hδ : 0 < δ) (hδ₁ : δ ≤ 1) (hδc : δ ≤ rc)
    (hm : 0 < m) (hM : 0 ≤ M)
    (hclock : ∀ r ∈ Ioc 0 δ, m * r ≤ ξ r)
    (hAbound : ∀ r ∈ Ioc 0 δ, ‖A r‖ ≤ NA)
    (hlog : 0 < Real.log ε⁻¹ ^ 2)
    (hstrip : ∀ r ∈ Ioc 0 δ, ξ r ≤ 1 ∧ r - rc < -2 * Real.log ε⁻¹ ^ 2)
    (f : Z → BallFields E)
    (hd : ∀ r ∈ Ioc 0 rc, ∀ z, BallHasDerivatives (f z) r 0)
    (haxis : ∀ r ∈ Ioc 0 δ, ∀ z, ‖(f z).F r 0‖ ≤ M * r ∧ ‖(f z).V r 0‖ ≤ M * r ∧
      ‖(f z).G r 0‖ ≤ M * r ∧ ‖(f z).lap r 0‖ ≤ M * r)
    (hF : ContinuousOn (fun q : ℝ × Z => (f q.2).F q.1 0) (Icc 0 rc ×ˢ univ))
    (hU : ContinuousOn (fun q : ℝ × Z => (f q.2).U q.1 0) (Icc 0 rc ×ˢ univ))
    (hV : ContinuousOn (fun q : ℝ × Z => (f q.2).V q.1 0) (Icc 0 rc ×ˢ univ))
    (hG : ContinuousOn (fun q : ℝ × Z => (f q.2).G q.1 0) (Icc 0 rc ×ˢ univ))
    (hGU : ContinuousOn (fun q : ℝ × Z => (f q.2).GU q.1 0) (Icc 0 rc ×ˢ univ))
    (hGV : ContinuousOn (fun q : ℝ × Z => (f q.2).GV q.1 0) (Icc 0 rc ×ˢ univ))
    (hL : ContinuousOn (fun q : ℝ × Z => (f q.2).lap q.1 0) (Icc 0 rc ×ˢ univ))
    (hUr : ContinuousOn (fun q : ℝ × Z => deriv (fun x => (f q.2).U x 0) q.1) (Icc 0 rc ×ˢ univ))
    (hUt : ContinuousOn (fun q : ℝ × Z => deriv ((f q.2).U q.1) 0) (Icc 0 rc ×ˢ univ)) :
    let b := localizedBallCoefficients α ξ A
    let w := localizedBallWeight ε rc N ψ ξ γ ystar
    let a := localizedBallRadialWeight ε P rc (ξ rc) N ystar
    let p := fun y : UnitSphere => ballAngularWeights w a y
    let μ := (volume.restrict (Ioc 0 rc)).prod outerTransverseMeasure
    (∀ r ∈ Ioc 0 rc, Continuous (fun z : Z => b.radialTimeFlux (f z) (p z.2).a r 0 +
      b.temporalTimeFlux (f z) (p z.2).w r 0)) ∧
    (∀ r ∈ Ioc 0 rc, Continuous (fun z : Z => deriv (b.radialTimeFlux (f z) (p z.2).a r) 0 +
      deriv (b.temporalTimeFlux (f z) (p z.2).w r) 0)) ∧
    (∀ r ∈ Ioc 0 rc, Integrable (fun z : Z => b.radialAngularFluxDiv (f z) (p z.2) r 0)
      outerTransverseMeasure) ∧
    (∀ r ∈ Ioc 0 rc, Integrable (fun z : Z => b.temporalAngularFluxDiv (f z) (p z.2) r 0)
      outerTransverseMeasure) ∧
    (∀ r ∈ Ioc 0 rc, Integrable (fun z : Z => b.multiplierRadialFlux (f z) (p z.2) r 0)
      outerTransverseMeasure) ∧
    (∀ l ∈ Ioo 0 rc, Integrable (fun q : ℝ × Z =>
      deriv (fun r => b.radialRadialFlux (f q.2) (p q.2.2).a r 0) q.1 +
      deriv (fun r => b.temporalRadialFlux (f q.2) (p q.2.2).w r 0) q.1)
      ((volume.restrict (Ioc l rc)).prod outerTransverseMeasure)) ∧
    Integrable (fun q : ℝ × Z => b.multiplierPairing (f q.2) (p q.2.2) q.1 0) μ ∧
    Integrable (fun q : ℝ × Z => b.multiplierBulk (f q.2) (p q.2.2) q.1 0) μ ∧
    ContinuousOn (fun q : ℝ × Z => (p q.2.2).w q.1) (Icc 0 rc ×ˢ univ) ∧
    ContinuousOn (fun q : ℝ × Z => deriv (p q.2.2).w q.1) (Icc 0 rc ×ˢ univ) ∧
    ContinuousOn (fun q : ℝ × Z => ballMultiplier (f q.2) (p q.2.2) q.1 0) (Icc 0 rc ×ˢ univ) := by
  intro b w a p μ
  let S := Ioc 0 rc ×ˢ (univ : Set Z)
  have hsub : S ⊆ Icc 0 rc ×ˢ (univ : Set Z) := prod_mono Ioc_subset_Icc_self Subset.rfl
  have hF' := hF.mono hsub
  have hU' := hU.mono hsub
  have hV' := hV.mono hsub
  have hG' := hG.mono hsub
  have hGU' := hGU.mono hsub
  have hGV' := hGV.mono hsub
  have hL' := hL.mono hsub
  have hUr' := hUr.mono hsub
  have hUt' := hUt.mono hsub
  have hw : ContDiff ℝ ∞ (uncurry w) :=
    contDiff_localizedBallWeight_joint (ε := ε) (rc := rc) (N := N) (ystar : Space) hψ hξ hγ hψ₀
  have ha : ContDiff ℝ ∞ (uncurry a) :=
    contDiff_localizedBallRadialWeight_joint ε P rc (ξ rc) N (ystar : Space)
  let w₁ := fun r y => deriv (fun t => w t y) r
  let w₂ := fun r y => deriv (fun t => w₁ t y) r
  let a₁ := fun r y => deriv (fun t => a t y) r
  have hw₁ : ContDiff ℝ ∞ (uncurry w₁) := joined_contDiff_radial_jet (w := w) hw
  have hw₂ : ContDiff ℝ ∞ (uncurry w₂) := joined_contDiff_radial_jet (w := w₁) hw₁
  have ha₁ : ContDiff ℝ ∞ (uncurry a₁) := joined_contDiff_radial_jet (w := a) ha
  have hW := joined_radial_continuous (w := w) hw.continuous
  have hW₁ := joined_radial_continuous (w := w₁) hw₁.continuous
  have hW₂ := joined_radial_continuous (w := w₂) hw₂.continuous
  have hWa := joined_radial_continuous (w := a) ha.continuous
  have hWa₁ := joined_radial_continuous (w := a₁) ha₁.continuous
  have hGw := joined_rotation_continuous (w := w) hw 1
  have hGa := joined_rotation_continuous (w := a) ha 1
  have hwS (y : UnitSphere) := hw.comp (f := fun r : ℝ => (r, (y : Space)))
    (contDiff_id.prodMk (contDiff_const (c := (y : Space))))
  have hdwS (y : UnitSphere) := hw₁.comp (f := fun r : ℝ => (r, (y : Space)))
    (contDiff_id.prodMk (contDiff_const (c := (y : Space))))
  have haS (y : UnitSphere) := ha.comp (f := fun r : ℝ => (r, (y : Space)))
    (contDiff_id.prodMk (contDiff_const (c := (y : Space))))
  have hOpen : IsOpen {r | 0 < ξ r} := isOpen_lt continuous_const hξ.continuous
  obtain ⟨hC, hQ⟩ := joined_cosh_sinh_smooth (α := α) hξ hA
  have hlift {k : ℝ → ℝ} (hk : ContinuousOn k {r | 0 < ξ r}) :
      ContinuousOn (fun q : ℝ × Z => k q.1) S :=
    hk.comp continuous_fst.continuousOn (fun q h => hpos q.1 h.1)
  have hC' := hlift hC.continuousOn
  have hQ' := hlift hQ.continuousOn
  have hdC := hlift (hC.deriv_of_isOpen hOpen (m := ∞) (by simp)).continuousOn
  have hdQ := hlift (hQ.deriv_of_isOpen hOpen (m := ∞) (by simp)).continuousOn
  have hCd (r : ℝ) (hr : r ∈ Ioc 0 rc) : DifferentiableAt ℝ b.C r :=
    (hC.differentiableOn (by simp) r (hpos r hr)).differentiableAt (hOpen.mem_nhds (hpos r hr))
  have hQd (r : ℝ) (hr : r ∈ Ioc 0 rc) : DifferentiableAt ℝ b.Q r :=
    (hQ.differentiableOn (by simp) r (hpos r hr)).differentiableAt (hOpen.mem_nhds (hpos r hr))
  have haC : ContinuousOn (fun q : ℝ × Z => deriv (fun r => (p q.2.2).a r * b.C r) q.1) S := by
    refine ((hWa₁.continuousOn.mul hC').add (hWa.continuousOn.mul hdC)).congr ?_
    intro q h
    exact (((haS q.2.2).differentiable (by simp) q.1).hasDerivAt.mul
      (hCd q.1 h.1).hasDerivAt).deriv
  have haQ : ContinuousOn (fun q : ℝ × Z => deriv (fun r => (p q.2.2).a r * b.Q r) q.1) S := by
    refine ((hWa₁.continuousOn.mul hQ').add (hWa.continuousOn.mul hdQ)).congr ?_
    intro q h
    exact (((haS q.2.2).differentiable (by simp) q.1).hasDerivAt.mul
      (hQd q.1 h.1).hasDerivAt).deriv
  obtain ⟨hPair, hBulk⟩ := b.continuousOn_multiplier_pairing_and_bulk f (fun z => p z.2)
    0 S hC' hQ' hF' hU' hV' hG' hL' hUr' hUt' hW.continuousOn hW₁.continuousOn hW₂.continuousOn
    hWa.continuousOn hWa₁.continuousOn haC haQ hGw.continuousOn hGa.continuousOn
  have hTime : ContinuousOn (fun q : ℝ × Z => b.radialTimeFlux (f q.2) (p q.2.2).a q.1 0 +
      b.temporalTimeFlux (f q.2) (p q.2.2).w q.1 0) S := by
    unfold BallCoefficients.radialTimeFlux BallCoefficients.temporalTimeFlux
    simp only [div_eq_mul_inv]
    joined_continuity
  have hTimeD : ContinuousOn (fun q : ℝ × Z => deriv (b.radialTimeFlux (f q.2) (p q.2.2).a q.1) 0 +
      deriv (b.temporalTimeFlux (f q.2) (p q.2.2).w q.1) 0) S := by
    refine ContinuousOn.congr (f := fun q : ℝ × Z =>
      -(2 * b.s * (p q.2.2).a q.1 * (f q.2).U q.1 0 * deriv ((f q.2).U q.1) 0) +
      (p q.2.2).w q.1 * (-((f q.2).U q.1 0 * deriv ((f q.2).U q.1) 0) +
        2 * b.s * ((f q.2).V q.1 0 * (f q.2).U q.1 0 + (f q.2).F q.1 0 * deriv ((f q.2).U q.1) 0) -
        b.C q.1 * ⟪(f q.2).G q.1 0, (f q.2).GV q.1 0⟫_ℝ -
        b.Q q.1 * (f q.2).F q.1 0 * (f q.2).V q.1 0)) ?_ ?_
    · joined_continuity
    · intro q h
      simp only [radialTimeFlux_deriv (hd q.1 h.1 q.2), temporalTimeFlux_deriv (hd q.1 h.1 q.2)]
  have hAngR : ContinuousOn (fun q : ℝ × Z => b.radialAngularFluxDiv (f q.2) (p q.2.2) q.1 0) S := by
    unfold BallCoefficients.radialAngularFluxDiv outerAngularProductDiv
    exact hC'.mul (((hWa.continuousOn.mul hU').mul hL').add
      (((hWa.continuousOn.smul hGU').add (hU'.smul hGa.continuousOn)).inner hG'))
  have hAngT : ContinuousOn (fun q : ℝ × Z => b.temporalAngularFluxDiv (f q.2) (p q.2.2) q.1 0) S := by
    unfold BallCoefficients.temporalAngularFluxDiv outerAngularProductDiv
    exact hC'.mul (((hW.continuousOn.mul (hV'.sub hF')).mul hL').add
      (((hW.continuousOn.smul (hGV'.sub hG')).add ((hV'.sub hF').smul hGw.continuousOn)).inner hG'))
  have hFlux : ContinuousOn (fun q : ℝ × Z => b.multiplierRadialFlux (f q.2) (p q.2.2) q.1 0) S := by
    unfold BallCoefficients.multiplierRadialFlux BallCoefficients.radialRadialFlux
      ballInterfacePrincipal BallCoefficients.temporalRadialFlux
    simp only [div_eq_mul_inv]
    joined_continuity
  have hRadial : ContinuousOn (fun q : ℝ × Z =>
      deriv (fun r => b.radialRadialFlux (f q.2) (p q.2.2).a r 0) q.1 +
      deriv (fun r => b.temporalRadialFlux (f q.2) (p q.2.2).w r 0) q.1) S := by
    refine ((((hPair.sub hTimeD).sub hAngR).sub hAngT).sub hBulk).congr ?_
    intro q h
    have hr := ball_radial_multiplier_divergence (c := b) (p := p q.2.2) (hd q.1 h.1 q.2)
      ((haS q.2.2).differentiable (by simp) q.1) (hCd q.1 h.1) (hQd q.1 h.1)
    have ht := ball_temporal_multiplier_divergence (c := b) (p := p q.2.2) (hd q.1 h.1 q.2)
      ((hwS q.2.2).differentiable (by simp) q.1) ((hdwS q.2.2).differentiable (by simp) q.1)
    simp only [Pi.sub_apply, BallCoefficients.multiplierPairing, BallCoefficients.multiplierBulk]
    linear_combination -hr - ht
  have hPB' := joined_ball_axis_integral (α := α) (v := v) hAeq hδ hδ₁ hδc hm hM
    hclock hAbound f p haxis hU hUr hUt hW hW₁ hW₂
    (fun r hr z => localizedBallAngularWeights_at_axis
      (ε := ε) (P := P) (ξc := ξ rc) (N := N) (γ := γ) ystar z.2
      hψzero (hstrip r hr).1 hlog (hstrip r hr).2) hPair hBulk
  refine ⟨fun r hr => joined_transverse_slice hTime hr, fun r hr => joined_transverse_slice hTimeD hr,
    fun r hr => (joined_transverse_slice hAngR hr).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    fun r hr => (joined_transverse_slice hAngT hr).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    fun r hr => (joined_transverse_slice hFlux hr).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    fun l hl => joined_compact_strip_integrable (hRadial.mono
      (prod_mono (fun _ h => ⟨hl.1.trans_le h.1, h.2⟩) Subset.rfl)),
    ?_, ?_, hW.continuousOn, hW₁.continuousOn, ?_⟩
  · simpa only [b, hAeq] using hPB'.1
  · simpa only [b, hAeq] using hPB'.2
  · exact (hWa.continuousOn.mul hU).add (hW.continuousOn.mul (hV.sub hF))

private theorem joined_ae_radius {rc : ℝ} (μ : Measure Z) [SFinite μ] :
    ∀ᵐ z ∂((volume.restrict (Ioc 0 rc)).prod μ), z.1 ∈ Ioc 0 rc := by
  rw [Measure.restrict_prod_eq_prod_univ]
  filter_upwards [ae_restrict_mem (μ := volume.prod μ)
    (measurableSet_Ioc.prod (MeasurableSet.univ : MeasurableSet (univ : Set Z)))] with z hz
  exact hz.1

private theorem joined_positive_strip_integrable {rc : ℝ} {μ : Measure Z} [IsFiniteMeasure μ]
    {g : ℝ × Z → ℝ} {M : ℝ}
    (hg : ContinuousOn g (Ioc 0 rc ×ˢ univ))
    (hM : ∀ r ∈ Ioc 0 rc, ∀ z, ‖g (r, z)‖ ≤ M) :
    Integrable g ((volume.restrict (Ioc 0 rc)).prod μ) := by
  let ν := (volume.restrict (Ioc 0 rc)).prod μ
  have hae : ∀ᵐ z ∂ν, ‖g z‖ ≤ M :=
    (joined_ae_radius (rc := rc) μ).mono (fun z hz => hM z.1 hz z.2)
  have hmeas : AEStronglyMeasurable g ν := by
    dsimp only [ν]
    rw [Measure.restrict_prod_eq_prod_univ]
    exact hg.aestronglyMeasurable (measurableSet_Ioc.prod MeasurableSet.univ)
  exact (integrable_const M).mono' hmeas hae

private theorem joined_physical_energy_integrable
    {rc R α : ℝ} {ξ A q v : ℝ → ℝ} (μ : Measure Z) [IsFiniteMeasure μ]
    (hξ : Continuous ξ) (hA : Continuous A) (hq : Continuous q) (hv : Continuous v)
    (hpos : ∀ r ∈ Ioc 0 rc, 0 < ξ r) (hξc : 0 < ξ rc)
    (hA₀ : ∀ r ∈ Icc 0 rc, A r ≠ 0)
    {m M : ℝ} (hm : 0 < m) (hclock : ∀ r ∈ Ioc 0 rc, m * r ≤ ξ r)
    (f : Z → BallFields E)
    (hF : ContinuousOn (fun z : ℝ × Z => (f z.2).F z.1 0) (Icc 0 rc ×ˢ univ))
    (hU : ContinuousOn (fun z : ℝ × Z => (f z.2).U z.1 0) (Icc 0 rc ×ˢ univ))
    (hV : ContinuousOn (fun z : ℝ × Z => (f z.2).V z.1 0) (Icc 0 rc ×ˢ univ))
    (hG : ContinuousOn (fun z : ℝ × Z => (f z.2).G z.1 0) (Icc 0 rc ×ˢ univ))
    (hlinear : ∀ r ∈ Ioc 0 rc, ∀ z, ‖(f z).F r 0‖ ≤ M * r ∧ ‖(f z).G r 0‖ ≤ M * r) :
    let b := localizedBallCoefficients α ξ A
    let d := joinedRegularAmplitude rc ξ q
    let base := fun z : ℝ × Z => ballPhysicalDensity R 1 (ξ z.1) (A z.1)
    let u := fun z : ℝ × Z => (f z.2).F z.1 0 / d z.1
    let Df := fun z : ℝ × Z => (f z.2).V z.1 0 / d z.1
    let fξ := fun z : ℝ × Z => ((f z.2).U z.1 0 / d z.1 - (b.s - b.s ^ 2 * v z.1) * Df z -
      (Real.coth (ξ z.1) - b.B) * u z) / A z.1
    let G := fun z : ℝ × Z => ‖(f z.2).G z.1 0‖ / (|d z.1| * Real.sinh (ξ z.1))
    Integrable (fun z => base z * (fξ z ^ 2 + Df z ^ 2 + u z ^ 2 + G z ^ 2))
      ((volume.restrict (Ioc 0 rc)).prod μ) := by
  intro b d base u Df fξ G
  let S := Ioc 0 rc ×ˢ (univ : Set Z)
  let σ := fun r => Real.sinh (ξ r)
  let κ := fun r => Real.exp (ξ rc - ξ r - (∫ t in r..rc, q t)) / Real.sinh (ξ rc)
  have hσ : Continuous σ := Real.continuous_sinh.comp hξ
  have hint : Continuous (fun r => ∫ t in r..rc, q t) := by
    rw [show (fun r => ∫ t in r..rc, q t) = fun r => -(∫ t in rc..r, q t) from
      funext fun r => intervalIntegral.integral_symm rc r]
    exact (intervalIntegral.continuous_primitive (fun a b => hq.intervalIntegrable a b) rc).neg
  have hκ : Continuous κ :=
    (Real.continuous_exp.comp ((continuous_const.sub hξ).sub hint)).div_const _
  have hκ₀ (r : ℝ) : 0 < κ r :=
    div_pos (Real.exp_pos _) (Real.sinh_pos_iff.mpr hξc)
  have hσ₀ (r : ℝ) (hr : r ∈ Ioc 0 rc) : 0 < σ r := Real.sinh_pos_iff.mpr (hpos r hr)
  have hσlower (r : ℝ) (hr : r ∈ Ioc 0 rc) : m * r ≤ σ r :=
    (hclock r hr).trans (Real.self_le_sinh_iff.mpr (hpos r hr).le)
  let u' := fun z : ℝ × Z => (f z.2).F z.1 0 / κ z.1
  let V' := fun z : ℝ × Z => (f z.2).V z.1 0 / κ z.1
  let U' := fun z : ℝ × Z => ((f z.2).U z.1 0 / κ z.1 - (b.s - b.s ^ 2 * v z.1) * V' z -
    (Real.cosh (ξ z.1) / σ z.1 - b.B) * u' z) / A z.1
  let G' := fun z : ℝ × Z => ‖(f z.2).G z.1 0‖ / (κ z.1 * σ z.1)
  have hs : S ⊆ Icc 0 rc ×ˢ (univ : Set Z) := prod_mono Ioc_subset_Icc_self Subset.rfl
  have hkc : Continuous (fun z : ℝ × Z => (κ z.1)⁻¹) :=
    (hκ.comp continuous_fst).inv₀ (fun z => (hκ₀ z.1).ne')
  have hv' : ContinuousOn V' S :=
    (hV.mono hs).div (hκ.comp continuous_fst).continuousOn (fun z _ => (hκ₀ z.1).ne')
  have hu' : ContinuousOn u' S :=
    (hF.mono hs).div (hκ.comp continuous_fst).continuousOn (fun z _ => (hκ₀ z.1).ne')
  have hσc : ContinuousOn (fun z : ℝ × Z => (σ z.1)⁻¹) S :=
    (hσ.comp continuous_fst).continuousOn.inv₀ (fun z hz => (hσ₀ z.1 hz.1).ne')
  have hAc : ContinuousOn (fun z : ℝ × Z => (A z.1)⁻¹) S :=
    (hA.comp continuous_fst).continuousOn.inv₀ (fun z hz => hA₀ z.1 (Ioc_subset_Icc_self hz.1))
  have hhv : ContinuousOn (fun z : ℝ × Z => v z.1) S := (hv.comp continuous_fst).continuousOn
  have hcosh : ContinuousOn (fun z : ℝ × Z => Real.cosh (ξ z.1)) S :=
    (Real.continuous_cosh.comp (hξ.comp continuous_fst)).continuousOn
  have hU₀ := hU.mono hs
  have hU' : ContinuousOn U' S := by
    dsimp only [U']
    simp only [div_eq_mul_inv]
    joined_continuity
  have hG' : ContinuousOn G' S := by
    dsimp only [G']
    exact (hG.mono hs).norm.div
      ((hκ.comp continuous_fst).mul (hσ.comp continuous_fst)).continuousOn
      (fun z hz => mul_ne_zero (hκ₀ z.1).ne' (hσ₀ z.1 hz.1).ne')
  let W := fun z : ℝ × Z => A z.1 / R ^ 2 * (U' z ^ 2 + V' z ^ 2 + u' z ^ 2 + G' z ^ 2)
  have hW : ContinuousOn W S :=
    ((hA.comp continuous_fst).continuousOn.div_const _).mul
      ((((hU'.pow _).add (hv'.pow _)).add (hu'.pow _)).add (hG'.pow _))
  have hnorm (r : ℝ) (hr : r ∈ Ioc 0 rc) {x : ℝ} (hx : ‖x‖ ≤ M * r) :
      ‖x / σ r‖ ≤ M / m := by
    have hM : 0 ≤ M := nonneg_of_mul_nonneg_left ((norm_nonneg x).trans hx) hr.1
    rw [norm_div, Real.norm_of_nonneg (hσ₀ r hr).le]
    apply (div_le_iff₀ (hσ₀ r hr)).2
    exact hx.trans (calc
      M * r = (M / m) * (m * r) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (hσlower r hr) (div_nonneg hM hm.le))
  let W₀ := fun r s t x y z : ℝ =>
    A r / R ^ 2 * ((((s / κ r - (b.s - b.s ^ 2 * v r) * (t / κ r) -
      Real.cosh (ξ r) * x / κ r + b.B * y / κ r) / A r) ^ 2) +
      (t / κ r) ^ 2 + (y / κ r) ^ 2 + (z / κ r) ^ 2)
  let P := Icc (0 : ℝ) rc ×ˢ (univ : Set Z)
  have hb (F : ℝ × Z → ℝ) (hF : ContinuousOn F P) :
      ∃ L, ∀ z ∈ P, ‖F z‖ ≤ L :=
    (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hF
  obtain ⟨LU, hLU⟩ := hb _ hU
  obtain ⟨LV, hLV⟩ := hb _ hV
  obtain ⟨LF, hLF⟩ := hb _ hF
  let Q := Icc (0 : ℝ) rc ×ˢ (Metric.closedBall (0 : ℝ) LU ×ˢ
    (Metric.closedBall (0 : ℝ) LV ×ˢ (Metric.closedBall (0 : ℝ) (M / m) ×ˢ
      (Metric.closedBall (0 : ℝ) LF ×ˢ Metric.closedBall (0 : ℝ) (M / m)))))
  have hQ : IsCompact Q := isCompact_Icc.prod
    ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
      ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)))))
  let Wr := fun z : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ =>
    W₀ z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2
  have hAQ₀ : ContinuousOn (fun z : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => A z.1) Q :=
    (hA.comp continuous_fst).continuousOn
  have hvQ : ContinuousOn (fun z : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => v z.1) Q :=
    (hv.comp continuous_fst).continuousOn
  have hcoshQ : ContinuousOn (fun z : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => Real.cosh (ξ z.1)) Q :=
    (Real.continuous_cosh.comp (hξ.comp continuous_fst)).continuousOn
  have hκQ : ContinuousOn (fun z : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => (κ z.1)⁻¹) Q :=
    ((hκ.comp continuous_fst).inv₀ (fun z => (hκ₀ z.1).ne')).continuousOn
  have hAQ : ContinuousOn (fun z : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ => (A z.1)⁻¹) Q :=
    (hA.comp continuous_fst).continuousOn.inv₀ (fun z hz => hA₀ z.1 hz.1)
  have hWr : ContinuousOn Wr Q := by
    dsimp only [Wr, W₀]
    simp only [div_eq_mul_inv]
    fun_prop (disch := assumption)
  obtain ⟨B, hB⟩ := hQ.exists_bound_of_continuousOn hWr
  have hWbound (r : ℝ) (hr : r ∈ Ioc 0 rc) (z : Z) : ‖W (r, z)‖ ≤ B := by
    have hp : (r, z) ∈ P := ⟨Ioc_subset_Icc_self hr, mem_univ _⟩
    have hnormG : ‖‖(f z).G r 0‖ / σ r‖ ≤ M / m :=
      hnorm r hr (by simpa only [norm_norm] using (hlinear r hr z).2)
    have hmem : (r, (f z).U r 0, (f z).V r 0, (f z).F r 0 / σ r, (f z).F r 0,
        ‖(f z).G r 0‖ / σ r) ∈ Q := by
      simpa only [Q, mem_prod, Metric.mem_closedBall, dist_zero_right] using
        And.intro hp.1 ⟨hLU _ hp, hLV _ hp, hnorm r hr (hlinear r hr z).1, hLF _ hp, hnormG⟩
    refine (hB _ hmem).trans_eq' ?_
    congr 1
    dsimp only [Wr, W₀, W, U', V', u', G']
    ring
  refine (joined_positive_strip_integrable hW hWbound).congr ?_
  filter_upwards [joined_ae_radius (rc := rc) μ] with z hz
  have hsz := (hσ₀ z.1 hz).ne'
  have hkz := (hκ₀ z.1).ne'
  have haz := hA₀ z.1 (Ioc_subset_Icc_self hz)
  have hd : d z.1 = σ z.1 * κ z.1 := rfl
  have hdz : 0 < d z.1 := hd ▸ mul_pos (hσ₀ z.1 hz) (hκ₀ z.1)
  have hsinh : Real.sinh (ξ z.1) = σ z.1 := rfl
  have hUeq : σ z.1 * fξ z = U' z := by
    dsimp only [fξ, Df, u, U', V', u']
    rw [hd, Real.coth_eq_cosh_div_sinh, hsinh]
    field_simp [hsz, hkz, haz]
  have hVeq : σ z.1 * Df z = V' z := by
    dsimp only [Df, V']
    rw [hd]
    field_simp [hsz, hkz]
  have hFeq : σ z.1 * u z = u' z := by
    dsimp only [u, u']
    rw [hd]
    field_simp [hsz, hkz]
  have hGeq : σ z.1 * G z = G' z := by
    dsimp only [G, G']
    rw [abs_of_pos hdz, hd, hsinh]
    field_simp [hsz, hkz]
  dsimp only [W, base, ballPhysicalDensity]
  rw [← hUeq, ← hVeq, ← hFeq, ← hGeq, hsinh]
  ring

/-- Finite matched modes obey the unweighted joined energy estimate. The radial
amplitudes retain their exact values on the closed strips, and the source equations
hold along the two clock flows from every initial torus phase. -/
theorem exists_physicalJoinedMultiplierFields_finset_energy_le {ι : Type*} :
    ∃ D : ℝ, 0 ≤ D ∧
    ∀ (s : Finset ι)
    {α a R Rstar rc T : ℝ} {v ξ q : ℝ → ℝ} {c : OuterCoefficients}
    {m : ι → ℤ × ℤ} {Ω : ℝ × ℝ} {l : ι → ℕ} {Y : ι → Space → ℝ} {h g : ι → ℝ → ℂ}
    (f : ∀ i, PhysicalJoinedDirichletMode c.eps α a R c.K Rstar v c (m i) Ω (l i) (Y i) (h i) (g i))
    (_hε : 0 < c.eps) (_hY : ∀ i, IsSolidHarmonic (l i) (Y i))
    (_hh : ∀ i, ContDiffOn ℝ ∞ (h i) (Icc (-R) R))
    (_hα : 0 < α) (_hR : 0 < R) (_hc : rc ∈ Ioo 0 T)
    (_hv : ContDiff ℝ ∞ v) (_ho : Function.Odd v)
    (_hξ : ContDiff ℝ ∞ ξ) (_hξ₀ : ξ 0 = 0) (_hξc : ξ rc = R)
    (_hξpos : MapsTo ξ (Ioo 0 T) (Ioi 0)) (_hmono : StrictMonoOn ξ (Icc 0 rc))
    (_hmap : MapsTo ξ (Icc 0 rc) (Icc (-R) R))
    (_hden : ∀ x ∈ Icc (-R) R, 1 - v x ^ 2 ≠ 0)
    (_hA : ∀ x ∈ Icc (-R) R, radialA α (v x) ≠ 0)
    (_hdenClock : ∀ r ∈ Icc 0 T, 1 - v (ξ r) ^ 2 ≠ 0)
    (_hclock : ∀ r ∈ Ioo 0 T, HasDerivAt ξ (radialA α (v (ξ r))) r)
    (_hode : ∀ r ∈ Ioo 0 T, radialA α (v (ξ r)) * deriv v (ξ r) =
      2 * (1 - α) - 2 * v (ξ r) * Real.coth (ξ r))
    (_hqs : ContDiff ℝ ∞ q)
    (_hq : ∀ u ∈ Ioc 0 rc,
      q u = (1 - radialA α (v (ξ u))) * Real.coth (ξ u) +
        radialA α (v (ξ u)) - radialConjugationB α)
    (_ha : a < c.xc)
    (_hP₀ : ∀ x ∈ Icc a c.xc, c.P x ≠ 0)
    (_hPs : ∀ x ∈ Icc a c.xc, ContDiffAt ℝ 1 c.P x)
    (_hbs : ∀ x ∈ Icc a c.xc, ContDiffAt ℝ 1 c.b x)
    (_hcs : ∀ x ∈ Icc a c.xc, ContDiffAt ℝ 1 c.q x)
    (_hgS : ∀ i, ContinuousOn (g i) (Icc a c.xc))
    (_hPclock : c.P c.xc = c.K * radialA α (v R))
    (_hRstar : 0 < Rstar)
    (_ystar : UnitSphere) {gap c₀ a₀ Cρ Lψ : ℝ} {ψ γ₀ : ℝ → ℝ}
    (_hψs : ContDiff ℝ ∞ ψ) (_hγs : ContDiff ℝ ∞ γ₀),
    let ε := c.eps
    let A := fun r => radialA α (v (ξ r))
    let b := localizedBallCoefficients α ξ A
    let Ωb := ballPhysicalTorusVelocity Ω ε
    let Ωx := ε • Ωb
    let ν := fun i => matchedBallFrequency (m i) Ω ε
    let d := joinedRegularAmplitude rc ξ q
    c.eps ≤ 1 / 2 → 4 ≤ Real.log c.eps⁻¹ →
    c.lam = c.eps ^ (3 / 64 : ℝ) → c.K = c.eps ^ (-1 / 32 : ℝ) →
    c.lam * c.K ≤ 1 / 250 → c.xc - a ≤ 4 * c.K / c.eps →
    (9 / 10 ≤ c.k ∧ c.k ≤ 11 / 10) → (9 / 10 ≤ c.B ∧ c.B ≤ 11 / 10) →
    (∀ x ∈ Icc a c.xc, 9 / 10 ≤ c.b x ∧ c.b x ≤ 11 / 10) →
    (∀ x ∈ Icc a c.xc, 0 ≤ c.P x ∧ c.P x ≤ c.K / 10) →
    (∀ x ∈ Icc a c.xc, |deriv c.P x| ≤ c.eps / 10) →
    (∀ x ∈ Icc a c.xc, |deriv c.b x| ≤ c.eps * c.lam / 10) →
    0 < gap → gap ≤ c.eps * c.lam / (20 * c.K) →
    (∀ x ∈ Icc a c.xc,
      |deriv c.q x| / 2 + c.eps * c.lam * |c.q x| + c.eps * c.lam * gap / 6 ≤
        c.eps ^ 3 / (160 * c.K ^ 2)) →
    b.s = c.k → b.B = c.B →
    (b.C rc * Rstar ^ 2 * c.eps ^ 2 / c.P c.xc = c.b c.xc) →
    (c.q c.xc = c.eps ^ 2 * b.Q rc / (4 * c.P c.xc)) →
    α ≤ ε ^ 5 / 100 → 0 < c₀ → c₀ * ε ^ 2 ≤ c.P c.xc →
    2 ≤ ξ rc →
    (∀ r, HasDerivAt ξ (A r) r) → (∀ r, 0 < A r) →
    (∀ r ∈ Ioc 0 rc, A r ≤ 1 ∧ deriv A r ≤ 0 ∧ |deriv A r| ≤ Lψ) →
    (∀ r ∈ Ioc 0 rc, ξ r ≤ 1 / 2 → 1 / 2 ≤ A r) →
    0 < a₀ → (∀ r ∈ Ioc 0 rc, a₀ * ε ^ 2 ≤ A r) →
    Monotone ψ → (∀ x, ψ x ∈ Icc (0 : ℝ) 1) →
    (∀ x ≤ 1, ψ x = 0) → (∀ x ≥ 2, ψ x = 1) →
    1 ≤ Lψ → (∀ x, |deriv ψ x| ≤ Lψ) →
    (∀ x, |deriv (deriv ψ) x| ≤ Lψ) →
    Antitone γ₀ → γ₀ 0 = 2 * b.B →
    (∀ x, 1 / 2 ≤ ξ x → γ₀ x = (2 - ε ^ 3) * A x + ε ^ 5) →
    (∀ r ∈ Ioc 0 rc, -2 * Real.log ε⁻¹ ^ 2 ≤ r - rc →
      1 ≤ ξ r ∧ ξ rc - ξ r ≤ 1 ∧
      -3 ≤ deriv A r / A r - 2 * A r * (Real.cosh (ξ r) / Real.sinh (ξ r)) ∧
      2 * A r * (Real.cosh (ξ r) / Real.sinh (ξ r)) ≤ 3) →
    0 < Cρ →
    (∀ r ∈ Ioc 0 rc,
      let W := Rstar ^ 2 * radialWeight (ε ^ (3 / 64 : ℝ) * ε ^ 2 / 2) rc
        (fun _ => 0) γ₀ r * d r ^ 2 / Real.sinh (ξ r) ^ 2
      |v (ξ r)| ≤ 1 ∧ 1 ≤ Cρ / (c.lam * c.K) * W ∧ W ≤ Cρ * (c.lam * c.K)) →
    4 * (24 * Real.exp 1) ^ 2 * ε ^ 2 ≤ 1 / 32 →
    (24 * Real.exp 1) * (2 * c₀)⁻¹ * ε ^ 2 ≤ 1 / 5 →
    D * (2 * c₀)⁻¹ * ε ≤ 1 / 20 →
    ∃ (B U X J : ι → ℝ → ℂ),
      (∀ i, EqOn (B i) ((f i).ballClockAmplitude rc ξ q
        (radialConjugationShift α rc (v ∘ ξ))) (Icc 0 rc)) ∧
      (∀ i, EqOn (U i) (derivWithin ((f i).ballClockAmplitude rc ξ q
        (radialConjugationShift α rc (v ∘ ξ))) (Icc 0 rc)) (Icc 0 rc)) ∧
      (∀ i, EqOn (X i) (f i).shellAmplitude (Icc a c.xc)) ∧
      (∀ i, EqOn (J i) (fun x => (f i).shellFlux x / (c.P x : ℂ)) (Icc a c.xc)) ∧
      let modal := fun (u : ι → ℝ → ℂ) r θ (y : Space) =>
        ∑ i ∈ s, matchedTorusPair (m i) θ (Y i y) (u i r)
      let Fb := modal B
      let Ub := modal U
      let Vb := modal (fun i r => Complex.I * (ν i : ℂ) * B i r)
      let Fx := modal X
      let Ux := modal J
      let Vx := modal (fun i x => Complex.I * ((ε * ν i : ℝ) : ℂ) * X i x)
      (∀ θ y, Fb 0 θ y = 0 ∧ Vb 0 θ y = 0 ∧ Fx a θ y = 0) ∧
      (∀ r ∈ Icc 0 rc, ∀ θ y t,
        let j := ballOrbitFields Ωb Fb Ub Vb θ y
        BallHasDerivatives j r t ∧ (r ∈ Ioo 0 rc →
          b.operator j r t =
            ∑ i ∈ s, matchedTorusPair (m i) (θ + outerPhaseShift Ωb t) (Y i y)
              (normalizedBallModeFactor α (ν i) rc v ξ r *
                ((A r : ℂ) ^ 2 * (ξ r : ℂ) ^ l i * h i (ξ r))))) ∧
      (∀ x ∈ Icc a c.xc, ∀ θ y t,
        let j := outerOrbitFields Rstar Ωx Fx Ux Vx θ y
        OuterHasDerivatives c j x t ∧ c.operator j x t =
          ∑ i ∈ s, matchedTorusPair (m i) (θ + outerPhaseShift Ωx t) (Y i y) (g i x)) ∧
      (∀ θ y,
        Fb rc θ = Fx c.xc θ ∧
        Ub rc θ y = -(2 * c.P c.xc / ε) * Ux c.xc θ y ∧
        Vb rc θ y = Vx c.xc θ y / ε ∧
        ‖outerRotationGradient 1 (Fb rc θ) y‖ = Rstar * ‖outerRotationGradient Rstar (Fx c.xc θ) y‖) ∧
      let F := fun z : Z => ballOrbitFields Ωb Fb Ub Vb z.1 z.2
      let J := fun z : Z => outerOrbitFields Rstar Ωx Fx Ux Vx z.1 z.2
      let μb := (volume.restrict (Ioc 0 rc)).prod (joinedAngularArea Rstar • outerTransverseMeasure)
      let base := fun z : ℝ × Z => ballPhysicalDensity Rstar 1 (ξ z.1) (A z.1)
      let u := fun z : ℝ × Z => (F z.2).F z.1 0 / d z.1
      let Df := fun z : ℝ × Z => (F z.2).V z.1 0 / d z.1
      let fξ := fun z : ℝ × Z =>
        ((F z.2).U z.1 0 / d z.1 - (b.s - b.s ^ 2 * v (ξ z.1)) * Df z -
          (Real.coth (ξ z.1) - b.B) * u z) / A z.1
      let G := fun z : ℝ × Z => ‖(F z.2).G z.1 0‖ / (|d z.1| * Real.sinh (ξ z.1))
      let e := fun z => fξ z ^ 2 + Df z ^ 2 + u z ^ 2 + G z ^ 2
      let sourceBall := fun z : ℝ × Z => b.operator (F z.2) z.1 0 / (d z.1 * A z.1)
      let sourceOuter := fun z : ℝ × Z => c.operator (J z.2) z.1 0
      let C := 32 + Real.exp 2 + a₀⁻¹ + Cρ
      let L := 32 * Cρ * √3 * (9 * (2 * c₀)⁻¹ + 1) * C ^ 3
      let N₀ := √(∫ z, base z * e z ∂μb) +
        (joinedShellL2Norm a c.xc Rstar (fun z => (J z.2).F z.1 0) +
          joinedShellL2Norm a c.xc Rstar (fun z => (J z.2).U z.1 0) +
          joinedShellL2Norm a c.xc Rstar (fun z => (J z.2).V z.1 0) +
          joinedShellL2Norm a c.xc Rstar (fun z => ‖(J z.2).G z.1 0‖))
      let H₀ := √(∫ z, base z * sourceBall z ^ 2 ∂μb) + joinedShellL2Norm a c.xc Rstar sourceOuter
      N₀ ≤ (64 * C ^ 3 + 14) * (8 * (L + 2)) * ε ^ (-51 : ℝ) * H₀ := by
  classical
  obtain ⟨D, hD, hEstimate⟩ := exists_unweighted_joined_field_energy_le
  refine ⟨D, hD, ?_⟩
  rintro s α a R Rstar rc T v ξ q c m Ω l Y h g f hε hY hh hα hR hc hv ho hξ hξ₀ hξc hξpos
    hmono hmap hden hA hdenClock hclock hode hqs hq ha hP₀ hPs hbs hcs hgS hPclock hRstar
    ystar gap c₀ a₀ Cρ Lψ ψ γ₀ hψs hγs ε A b Ωb Ωx ν d
    hε₂ hlog hlam hK hsmall hlength hk hBmatch hbb hPP hP' hb' hgap hgap' hqbulk
    hsk hBc hCb hQc hαsmall hc₀ hPc hξtwo hclockAll hApos hAb hcenter ha₀ hAlow
    hψmono hψrange hψzero hψone hLψ hψL hψ₂L hγmono hγzero hγtail hstrip hCρ hweight
    hsmallPot hsmallZ hsmallD
  have hP (x : ℝ) (hx : x ∈ Icc a c.xc) : DifferentiableAt ℝ c.P x ∧ c.P x ≠ 0 :=
    ⟨(hPs x hx).differentiableAt_one, hP₀ x hx⟩
  have hb (x : ℝ) (hx : x ∈ Icc a c.xc) : DifferentiableAt ℝ c.b x :=
    (hbs x hx).differentiableAt_one
  have hqc (x : ℝ) (hx : x ∈ Icc a c.xc) : DifferentiableAt ℝ c.q x :=
    (hcs x hx).differentiableAt_one
  have hK₀ : c.K ≠ 0 := by rw [hK]; exact (Real.rpow_pos_of_pos hε _).ne'
  have hAs : ContDiff ℝ ∞ A := by
    rw [show A = deriv ξ from funext fun r => (hclockAll r).deriv.symm]
    exact ContDiff.deriv' (by simpa using hξ)
  choose B U hB hU hB₀ hball using fun i =>
    (f i).exists_ballMultiplierSolution hε.ne' (hY i) (hh i) hα hR hc hv ho hξ hξ₀ hξc
      hξpos hmono hmap hden hA hdenClock hclock hode hqs hq
  choose X J hX hJ hX₀ hshell using fun i =>
    (f i).exists_shellMultiplierSolution hε.ne' ha (hY i) hP hb hqc
  let Φ := fun i (u : ℝ → ℂ) r θ (z : Space) => matchedTorusPair (m i) θ (Y i z) (u r)
  let vb := fun i r => Complex.I * (ν i : ℂ) * B i r
  let vx := fun i r => Complex.I * ((ε * ν i : ℝ) : ℂ) * X i r
  let total := fun (u : ι → ℝ → ℂ) r θ y => ∑ i ∈ s, Φ i (u i) r θ y
  have hΦ (i : ι) (u : ℝ → ℂ) (r : ℝ) (θ : OuterTorus) :
      ContDiff ℝ ∞ (Φ i u r θ) :=
    (hY i).contDiff.mul contDiff_const
  have hData :
      (∀ θ y, (total B) 0 θ y = 0 ∧ (total vb) 0 θ y = 0 ∧ (total X) a θ y = 0) ∧
      (∀ r ∈ Icc 0 rc, ∀ θ y t,
        let j := ballOrbitFields Ωb (total B) (total U) (total vb) θ y
        BallHasDerivatives j r t ∧ (r ∈ Ioo 0 rc →
          b.operator j r t =
            ∑ i ∈ s, matchedTorusPair (m i) (θ + outerPhaseShift Ωb t) (Y i y)
              (normalizedBallModeFactor α (ν i) rc v ξ r *
                ((A r : ℂ) ^ 2 * (ξ r : ℂ) ^ l i * h i (ξ r))))) ∧
      (∀ x ∈ Icc a c.xc, ∀ θ y t,
        let j := outerOrbitFields Rstar Ωx (total X) (total J) (total vx) θ y
        OuterHasDerivatives c j x t ∧ c.operator j x t =
          ∑ i ∈ s, matchedTorusPair (m i) (θ + outerPhaseShift Ωx t) (Y i y) (g i x)) ∧
      (∀ θ y,
        (total B) rc θ = (total X) c.xc θ ∧
        (total U) rc θ y = -(2 * c.P c.xc / ε) * (total J) c.xc θ y ∧
        (total vb) rc θ y = (total vx) c.xc θ y / ε ∧
        ‖outerRotationGradient 1 ((total B) rc θ) y‖ = Rstar * ‖outerRotationGradient Rstar ((total X) c.xc θ) y‖) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro θ y
      refine ⟨Finset.sum_eq_zero (fun i _ => ?_), Finset.sum_eq_zero (fun i _ => ?_),
        Finset.sum_eq_zero (fun i _ => hX₀ i θ y)⟩
      · simp only [Φ, hB₀, matchedTorusPair, mul_zero, Complex.zero_re]
      · simp only [Φ, vb, hB₀, matchedTorusPair, mul_zero, Complex.zero_re]
    · intro r hr θ y t j
      obtain ⟨hj, he⟩ := ballOrbitFields_finset_sum_derivatives_operator s b Ωb θ y r t
        (fun i _ r ψ => hΦ i (B i) r ψ) (fun i _ r ψ => hΦ i (U i) r ψ)
        (fun i _ r ψ => hΦ i (vb i) r ψ) (fun i _ => (hball i r hr θ y t).1)
      refine ⟨hj, fun hri => ?_⟩
      refine he.trans (Finset.sum_congr rfl fun i _ => ?_)
      exact (hball i r hr θ y t).2 hri
    · intro x hx θ y t j
      obtain ⟨hj, he⟩ := outerOrbitFields_finset_sum_derivatives_operator s c Rstar Ωx θ y x t
        (fun i _ r ψ => hΦ i (X i) r ψ) (fun i _ r ψ => hΦ i (J i) r ψ)
        (fun i _ r ψ => hΦ i (vx i) r ψ) (hP x hx).1 (hb x hx) (hqc x hx)
        (fun i _ => (hshell i x hx θ y t).1)
      refine ⟨hj, he.trans (Finset.sum_congr rfl fun i _ => ?_)⟩
      exact (hshell i x hx θ y t).2
    · intro θ y
      let H := radialConjugationShift α rc (v ∘ ξ)
      have hrc : rc ∈ Icc 0 rc := ⟨hc.1.le, le_rfl⟩
      have hxc : c.xc ∈ Icc a c.xc := ⟨ha.le, le_rfl⟩
      have hHa : HasDerivAt H (radialConjugationShiftRate α (v (ξ rc))) rc :=
        hasDerivAt_radialConjugationShift (hv.continuous.comp hξ.continuous).continuousOn hc hc
      have htrace (i : ι) (z : Space) :
          Φ i (B i) rc θ z = Φ i (X i) c.xc θ z ∧
          Φ i (U i) rc θ z = -(2 * c.P c.xc / ε) * Φ i (J i) c.xc θ z ∧
          Φ i (vb i) rc θ z = Φ i (vx i) c.xc θ z / ε := by
        obtain ⟨hF, hD⟩ := (f i).ballClockAmplitude_interface hc.1 hξc hR.ne' hmap hqs.continuous
          (hclock rc hc) (hq rc ⟨hc.1, le_rfl⟩) hHa (radialConjugationShift_base α rc (v ∘ ξ))
          (hA R ⟨neg_le_self hR.le, le_rfl⟩)
        obtain ⟨hM, hN, hV⟩ := (f i).multiplier_interface_amplitudes hε.ne' hK₀ (hP c.xc hxc).2 hPclock
        dsimp only [Φ, vb, vx]
        rw [hB i hrc, hU i hrc, hX i hxc, hJ i hxc, hD, hF, hN]
        refine ⟨congrArg (matchedTorusPair (m i) θ (Y i z)) hM, matchedTorusPair_real_mul _ _ _ _ _, ?_⟩
        rw [hV, div_eq_inv_mul, ← Complex.ofReal_inv, matchedTorusPair_real_mul, div_eq_inv_mul]
      have hmatch : total B rc θ = total X c.xc θ :=
        funext fun z => Finset.sum_congr rfl fun i _ => (htrace i z).1
      refine ⟨hmatch, ?_, ?_, ?_⟩
      · dsimp only [total]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => (htrace i y).2.1
      · dsimp only [total]
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => (htrace i y).2.2
      · rw [hmatch, outerRotationGradient_one_eq_smul_radius hRstar.ne', norm_smul,
          Real.norm_of_nonneg hRstar.le]

  refine ⟨B, U, X, J, hB, hU, hX, hJ, hData.1, hData.2.1, hData.2.2.1, hData.2.2.2, ?_⟩
  let F := fun z : Z => ballOrbitFields Ωb (total B) (total U) (total vb) z.1 z.2
  let j := fun z : Z => outerOrbitFields Rstar Ωx (total X) (total J) (total vx) z.1 z.2
  let H := radialConjugationShift α rc (v ∘ ξ)
  let μ := joinedAngularArea Rstar • outerTransverseMeasure
  let μb := (volume.restrict (Ioc 0 rc)).prod μ
  let Sb := fun z : ℝ × Z => b.operator (F z.2) z.1 0 / (d z.1 * A z.1)
  let Sx := fun z : ℝ × Z => c.operator (j z.2) z.1 0
  let S := Icc 0 rc ×ˢ (univ : Set Z)
  let Sxset := Icc a c.xc ×ˢ (univ : Set Z)
  have hsmoothB (i : ι) : ContDiffOn ℝ ∞ ((f i).ballClockAmplitude rc ξ q H) (Icc 0 rc) :=
    (f i).contDiffOn_ballClockAmplitude hR hv hden hA (hh i) hξ hqs
      (contDiff_radialConjugationShift (hv.comp hξ)) hmap
  have hsmoothU (i : ι) : ContDiffOn ℝ ∞
      (derivWithin ((f i).ballClockAmplitude rc ξ q H) (Icc 0 rc)) (Icc 0 rc) :=
    ((contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc hc.1)).mp (hsmoothB i)).2
  have hBc' (i : ι) : ContinuousOn (B i) (Icc 0 rc) :=
    (hsmoothB i).continuousOn.congr (hB i)
  have hUc' (i : ι) : ContinuousOn (U i) (Icc 0 rc) :=
    (hsmoothU i).continuousOn.congr (hU i)
  have hXc' (i : ι) : ContinuousOn (X i) (Icc a c.xc) := by
    have hposition : ContinuousOn (f i).shellAmplitude (Icc a c.xc) :=
      fun x hx => ((f i).matched.shell.hasDerivWithinAt_position x hx).continuousWithinAt
    exact hposition.congr (hX i)
  obtain ⟨hPcont, hPderiv⟩ := joined_continuousOn_coefficients ha hPs
  have hJc' (i : ι) : ContinuousOn (J i) (Icc a c.xc) := by
    have hflux : ContinuousOn (f i).shellFlux (Icc a c.xc) :=
      fun x hx => ((f i).matched.shell.hasDerivWithinAt_flux x hx).continuousWithinAt
    refine (hflux.div (Complex.continuous_ofReal.comp_continuousOn hPcont)
      (fun x hx => Complex.ofReal_ne_zero.mpr (hP₀ x hx))).congr (hJ i)
  have hvbc (i : ι) : ContinuousOn (vb i) (Icc 0 rc) := (hBc' i).const_mul _
  have hvxc (i : ι) : ContinuousOn (vx i) (Icc a c.xc) := (hXc' i).const_mul _
  have hYc (i : ι) : Continuous (Y i) := (hY i).contDiff.continuous
  have hYd (i : ι) : ContDiff ℝ ∞ (Y i) := (hY i).contDiff
  have hFB : ContinuousOn (fun z : ℝ × Z => (F z.2).F z.1 0) S := by
    simpa only [F, ballOrbitFields, joined_phase_zero, total, Φ] using
      (joined_modal_sum_continuous s (m := m) (u := B) (fun i _ => hBc' i) (fun i _ => hYc i))
  have hUB : ContinuousOn (fun z : ℝ × Z => (F z.2).U z.1 0) S := by
    simpa only [F, ballOrbitFields, joined_phase_zero, total, Φ] using
      (joined_modal_sum_continuous s (m := m) (u := U) (fun i _ => hUc' i) (fun i _ => hYc i))
  have hVB : ContinuousOn (fun z : ℝ × Z => (F z.2).V z.1 0) S := by
    simpa only [F, ballOrbitFields, joined_phase_zero, total, Φ] using
      (joined_modal_sum_continuous s (m := m) (u := vb) (fun i _ => hvbc i) (fun i _ => hYc i))
  have hGB : ContinuousOn (fun z : ℝ × Z => (F z.2).G z.1 0) S := by
    simpa only [F, ballOrbitFields, joined_phase_zero, total, Φ] using
      (joined_modal_sum_gradient_continuous s 1 (m := m) (u := B) (fun i _ => hBc' i) (fun i _ => hYd i))
  have hGUB : ContinuousOn (fun z : ℝ × Z => (F z.2).GU z.1 0) S := by
    simpa only [F, ballOrbitFields, joined_phase_zero, total, Φ] using
      (joined_modal_sum_gradient_continuous s 1 (m := m) (u := U) (fun i _ => hUc' i) (fun i _ => hYd i))
  have hGVB : ContinuousOn (fun z : ℝ × Z => (F z.2).GV z.1 0) S := by
    simpa only [F, ballOrbitFields, joined_phase_zero, total, Φ] using
      (joined_modal_sum_gradient_continuous s 1 (m := m) (u := vb) (fun i _ => hvbc i) (fun i _ => hYd i))
  have hLB : ContinuousOn (fun z : ℝ × Z => (F z.2).lap z.1 0) S := by
    simpa only [F, ballOrbitFields, joined_phase_zero, total, Φ] using
      (joined_modal_sum_lap_continuous s (m := m) (u := B) (fun i _ => hBc' i) (fun i _ => hY i))
  have hFX : ContinuousOn (fun z : ℝ × Z => (j z.2).F z.1 0) Sxset := by
    simpa only [j, outerOrbitFields, joined_phase_zero, total, Φ] using
      (joined_modal_sum_continuous s (m := m) (u := X) (fun i _ => hXc' i) (fun i _ => hYc i))
  have hUX : ContinuousOn (fun z : ℝ × Z => (j z.2).U z.1 0) Sxset := by
    simpa only [j, outerOrbitFields, joined_phase_zero, total, Φ] using
      (joined_modal_sum_continuous s (m := m) (u := J) (fun i _ => hJc' i) (fun i _ => hYc i))
  have hVX : ContinuousOn (fun z : ℝ × Z => (j z.2).V z.1 0) Sxset := by
    simpa only [j, outerOrbitFields, joined_phase_zero, total, Φ] using
      (joined_modal_sum_continuous s (m := m) (u := vx) (fun i _ => hvxc i) (fun i _ => hYc i))
  have hGX : ContinuousOn (fun z : ℝ × Z => (j z.2).G z.1 0) Sxset := by
    simpa only [j, outerOrbitFields, joined_phase_zero, total, Φ] using
      (joined_modal_sum_gradient_continuous s Rstar (m := m) (u := X) (fun i _ => hXc' i) (fun i _ => hYd i))
  have hGUX : ContinuousOn (fun z : ℝ × Z => (j z.2).GU z.1 0) Sxset := by
    simpa only [j, outerOrbitFields, joined_phase_zero, total, Φ] using
      (joined_modal_sum_gradient_continuous s Rstar (m := m) (u := J) (fun i _ => hJc' i) (fun i _ => hYd i))
  have hGVX : ContinuousOn (fun z : ℝ × Z => (j z.2).GV z.1 0) Sxset := by
    simpa only [j, outerOrbitFields, joined_phase_zero, total, Φ] using
      (joined_modal_sum_gradient_continuous s Rstar (m := m) (u := vx) (fun i _ => hvxc i) (fun i _ => hYd i))
  have hLX : ContinuousOn (fun z : ℝ × Z => (j z.2).lap z.1 0) Sxset := by
    simpa only [j, outerOrbitFields, joined_phase_zero, total, Φ, div_eq_mul_inv] using
      ((joined_modal_sum_lap_continuous s (m := m) (u := X) (fun i _ => hXc' i) (fun i _ => hY i)).const_mul ((Rstar ^ 2)⁻¹))

  have hUtB : ContinuousOn (fun z : ℝ × Z => deriv ((F z.2).U z.1) 0) S :=
    joined_continuousOn_phase_jet s (m := m) (Ω := Ω) hε.ne' false
      (fun i _ => hUc' i) (fun i _ => hYc i)
  have hUtX : ContinuousOn (fun z : ℝ × Z => deriv ((j z.2).U z.1) 0) Sxset :=
    joined_continuousOn_phase_jet s (m := m) (Ω := Ω) hε.ne' true
      (fun i _ => hJc' i) (fun i _ => hYc i)
  have hUrB : ContinuousOn (fun z : ℝ × Z => deriv (fun r => (F z.2).U r 0) z.1) S := by
    let U' := fun i => derivWithin (derivWithin ((f i).ballClockAmplitude rc ξ q H) (Icc 0 rc))
      (Icc 0 rc)
    have hU' (i : ι) : ContinuousOn (U' i) (Icc 0 rc) :=
      ((contDiffOn_infty_iff_derivWithin (uniqueDiffOn_Icc hc.1)).mp (hsmoothU i)).2.continuousOn
    refine (joined_modal_sum_continuous s (m := m) (u := U') (fun i _ => hU' i)
      (fun i _ => hYc i)).congr ?_
    intro z hz
    have hr := (hData.2.1 z.1 hz.1 z.2.1 z.2.2 0).1.Ur.hasDerivAt
    have hsign (i : ι) : HasDerivWithinAt (fun r => Φ i (U i) r z.2.1 z.2.2)
        (Φ i (U' i) z.1 z.2.1 z.2.2) (Icc 0 rc) z.1 :=
      (HasDerivWithinAt.matchedTorusPair ((hsmoothU i).differentiableOn (by simp) z.1 hz.1).hasDerivWithinAt
        (m i) z.2.1 (Y i z.2.2)).congr
        (fun r h => congrArg (matchedTorusPair (m i) z.2.1 (Y i z.2.2)) (hU i h))
        (congrArg (matchedTorusPair (m i) z.2.1 (Y i z.2.2)) (hU i hz.1))
    have hdS := HasDerivWithinAt.fun_sum (u := s) (fun i _ => hsign i)
    simp only [ballOrbitFields, joined_phase_zero] at hr
    have he := (hr.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hc.1 z.1 hz.1)).symm.trans
      (hdS.derivWithin (uniqueDiffOn_Icc hc.1 z.1 hz.1))
    simpa only [F, ballOrbitFields, joined_phase_zero, Φ] using he
  have hSx : ContinuousOn Sx Sxset := by
    refine (joined_modal_sum_continuous s (m := m) (u := g)
      (fun i _ => hgS i) (fun i _ => hYc i)).congr ?_
    intro z hz
    simpa only [Sx, j, joined_phase_zero] using (hData.2.2.1 z.1 hz.1 z.2.1 z.2.2 0).2
  have hUrX : ContinuousOn (fun z : ℝ × Z => deriv (fun x => (j z.2).U x 0) z.1) Sxset := by
    have hP'c : ContinuousOn (fun z : ℝ × Z => deriv c.P z.1) Sxset :=
      hPderiv.comp continuous_fst.continuousOn (fun _ hz => hz.1)
    have hPc' : ContinuousOn (fun z : ℝ × Z => c.P z.1) Sxset :=
      hPcont.comp continuous_fst.continuousOn (fun _ hz => hz.1)
    have hPinv : ContinuousOn (fun z : ℝ × Z => (c.P z.1)⁻¹) Sxset :=
      hPc'.inv₀ (fun z hz => hP₀ z.1 hz.1)
    have hbc : ContinuousOn (fun z : ℝ × Z => c.b z.1) Sxset :=
      (joined_continuousOn_coefficients ha hbs).1.comp continuous_fst.continuousOn (fun _ hz => hz.1)
    have hqc' : ContinuousOn (fun z : ℝ × Z => c.q z.1) Sxset :=
      (joined_continuousOn_coefficients ha hcs).1.comp continuous_fst.continuousOn (fun _ hz => hz.1)
    refine ContinuousOn.congr (f := fun z : ℝ × Z =>
      (Sx z - deriv c.P z.1 * (j z.2).U z.1 0 - c.k * deriv ((j z.2).U z.1) 0
        + c.eps * c.B * (j z.2).U z.1 0 - c.b z.1 / 4 * (j z.2).lap z.1 0
        + c.q z.1 * (j z.2).F z.1 0) / c.P z.1) ?_ ?_
    · simp only [div_eq_mul_inv]
      joined_continuity
    · intro z hz
      have hj := (hData.2.2.1 z.1 hz.1 z.2.1 z.2.2 0).1
      apply (eq_div_iff (hP₀ z.1 hz.1)).2
      unfold Sx OuterCoefficients.operator
      rw [(hj.P.hasDerivAt.fun_mul hj.Ur.hasDerivAt).deriv]
      ring
  have hbDiff (r : ℝ) (hr : r ∈ Ioc 0 rc) (z : Z) :
      BallHasDerivatives (F z) r 0 :=
    (hData.2.1 r (Ioc_subset_Icc_self hr) z.1 z.2 0).1
  have hxDiff (z : ℝ × Z) (hz : z ∈ Sxset) :
      OuterHasDerivatives c (j z.2) z.1 0 :=
    (hData.2.2.1 z.1 hz.1 z.2.1 z.2.2 0).1
  have hξpositive (r : ℝ) (hr : r ∈ Ioc 0 rc) : 0 < ξ r :=
    hξpos ⟨hr.1, hr.2.trans_lt hc.2⟩
  have hlower : ∀ r ∈ Icc 0 rc, (a₀ * ε ^ 2) * r ≤ ξ r :=
    mul_le_ball_clock_of_hasDerivAt (v := v ∘ ξ) (α := α) hξ₀ hξ.continuous.continuousOn
      (fun r _ => hclockAll r) (fun r hr => hAlow r ⟨hr.1, hr.2.le⟩)
  have hlower₀ : 0 < a₀ * ε ^ 2 := mul_pos ha₀ (sq_pos_of_pos hε)
  choose M hM₀ hM using fun i => exists_uniform_norm_ballModal_jets_le (m := m i) (Ω := Ω)
    (ε := ε) hc.1 (hY i) ((hsmoothB i).congr (hB i)) (hB₀ i)
  have hlinear (r : ℝ) (hr : r ∈ Ioc 0 rc) (z : Z) :
      ‖(F z).F r 0‖ ≤ (∑ i ∈ s, M i) * r ∧ ‖(F z).V r 0‖ ≤ (∑ i ∈ s, M i) * r ∧
      ‖(F z).G r 0‖ ≤ (∑ i ∈ s, M i) * r ∧ ‖(F z).lap r 0‖ ≤ (∑ i ∈ s, M i) * r := by
    have hb := fun i => hM i r (Ioc_subset_Icc_self hr) z.1 z.2
    have sum_bound {D : Type} [SeminormedAddCommGroup D] {u : ι → D}
        (hu : ∀ i ∈ s, ‖u i‖ ≤ M i * r) :
        ‖∑ i ∈ s, u i‖ ≤ (∑ i ∈ s, M i) * r := by
      rw [Finset.sum_mul]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum hu)
    simp only [F, ballOrbitFields, joined_phase_zero, total, Φ, vb]
    refine ⟨sum_bound (D := ℝ) (fun i _ => (hb i).1), ?_, ?_, ?_⟩
    · exact sum_bound (D := ℝ) (u := fun i => matchedTorusPair (m i) z.1 (Y i z.2)
        (Complex.I * (ν i : ℂ) * B i r)) (fun i _ => (hb i).2.1)
    · rw [outerRotationGradient_finset_sum s 1 (fun i _ => hΦ i (B i) r z.1)]
      exact sum_bound (fun i _ => (hb i).2.2.1)
    · rw [sphereLaplacian_restrict_finset_sum s (fun i _ => hΦ i (B i) r z.1)]
      exact sum_bound (fun i _ => (hb i).2.2.2)
  have hcenterF (z : Z) : ContDiffOn ℝ 1 (fun r => (F z).F r 0) {r ∈ Icc 0 rc | ξ r ≤ 1 / 2} := by
    simp only [F, ballOrbitFields, joined_phase_zero, total, Φ, matchedTorusPair]
    have hs (i : ι) : ContDiffOn ℝ ∞ (fun r => (Y i z.2) *
        (2 * (ballTimeCharacter (m i) z.1 * B i r).re)) (Icc 0 rc) :=
      contDiffOn_const.mul (contDiffOn_const.mul
        (Complex.reCLM.contDiff.comp_contDiffOn
          (contDiffOn_const.mul ((hsmoothB i).congr (hB i)))))
    exact ((ContDiffOn.sum (s := s) fun i _ => hs i).of_le (by simp)).mono (fun r hr => hr.1)
  have hnear : ∀ᶠ r in 𝓝 (0 : ℝ), ξ r < 1 := by
    exact hξ.continuous.continuousAt.eventually (gt_mem_nhds (show ξ 0 < 1 by rw [hξ₀]; norm_num))
  obtain ⟨u, hu, hu'⟩ := Metric.mem_nhds_iff.mp hnear
  let δ := min 1 (min rc (u / 2))
  have hδ : 0 < δ := lt_min zero_lt_one (lt_min hc.1 (by positivity))
  have hδ₁ : δ ≤ 1 := min_le_left _ _
  have hδc : δ ≤ rc := (min_le_right _ _).trans (min_le_left _ _)
  have hδu : δ < u := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (by linarith)
  have hδstrip (r : ℝ) (hr : r ∈ Ioc 0 δ) :
      ξ r ≤ 1 ∧ r - rc < -2 * Real.log ε⁻¹ ^ 2 := by
    have hlt : ξ r < 1 := hu' (by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hr.1] using hr.2.trans_lt hδu)
    refine ⟨hlt.le, ?_⟩
    by_contra! h
    exact (not_le_of_gt hlt) (hstrip r ⟨hr.1, hr.2.trans hδc⟩ h).1
  have hNregular (N : ℕ) :=
    joined_localized_ball_integrability (α := α) (ε := ε) (P := c.P c.xc) (v := v ∘ ξ) N ystar
      hψs hξ hγs hAs rfl hξpositive (fun r => (hψrange r).1) hψzero
      hδ hδ₁ hδc hlower₀ (Finset.sum_nonneg fun i _ => hM₀ i)
      (fun r hr => hlower r ⟨hr.1.le, hr.2.trans hδc⟩)
      (fun r hr => by rw [Real.norm_of_nonneg (hApos r).le]; exact (hAb r ⟨hr.1, hr.2.trans hδc⟩).1)
      (sq_pos_of_pos (by linarith only [hlog])) hδstrip F hbDiff
      (fun r hr => hlinear r ⟨hr.1, hr.2.trans hδc⟩)
      hFB hUB hVB hGB hGUB hGVB hLB hUrB hUtB
  have hE := joined_physical_energy_integrable (R := Rstar) (α := α) μ
    hξ.continuous hAs.continuous hqs.continuous (hv.continuous.comp hξ.continuous)
    hξpositive (by linarith only [hξtwo]) (fun r _ => (hApos r).ne') hlower₀
    (fun r hr => hlower r (Ioc_subset_Icc_self hr)) F hFB hUB hVB hGB
    (fun r hr z => ⟨(hlinear r hr z).1, (hlinear r hr z).2.2.1⟩)

  let phase := fun z : ℝ × Z => (z.1, z.2.1 + outerPhaseShift Ωb (-H z.1), z.2.2)
  have hphase : Continuous phase :=
    continuous_fst.prodMk (((continuous_fst.comp continuous_snd).add
      ((continuous_outerPhaseShift Ωb).comp
        (((contDiff_radialConjugationShift (hv.comp hξ) (rc := rc) (α := α)).continuous.comp
          continuous_fst).neg))).prodMk (continuous_snd.comp continuous_snd))
  let source := fun z : ℝ × Z => ∑ i ∈ s, matchedTorusPair (m i) (phase z).2.1 (Y i z.2.2)
    ((A z.1 : ℂ) * ((ξ z.1 : ℂ) ^ l i * h i (ξ z.1)))
  have hSource : ContinuousOn source S := by
    refine (joined_modal_sum_continuous s (m := m) (Y := Y)
      (u := fun i r => (A r : ℂ) * ((ξ r : ℂ) ^ l i * h i (ξ r)))
      (S := Icc 0 rc) (fun i _ => ?_) (fun i _ => hYc i)).comp hphase.continuousOn
        (fun z hz => ⟨hz.1, mem_univ _⟩)
    exact (Complex.continuous_ofReal.comp hAs.continuous).continuousOn.mul
      (((Complex.continuous_ofReal.comp hξ.continuous).continuousOn.pow _).mul
        ((hh i).continuousOn.comp hξ.continuous.continuousOn hmap))
  have hEqSource : ∀ᵐ z ∂μb, source z = Sb z := by
    have hae : ∀ᵐ z ∂μb, z.1 ∈ Ioo 0 rc := by
      dsimp only [μb]
      rw [← restrict_Ioo_eq_restrict_Ioc]
      rw [Measure.restrict_prod_eq_prod_univ]
      filter_upwards [ae_restrict_mem (μ := volume.prod μ)
        (measurableSet_Ioo.prod (MeasurableSet.univ : MeasurableSet (univ : Set Z)))] with z hz
      exact hz.1
    filter_upwards [hae] with z hz
    have hd : d z.1 = radialConjugationAmplitude α rc ξ z.1 :=
      joinedRegularAmplitude_eq_radialConjugationAmplitude hz.2.le
        (fun r hr => hξpositive r ⟨hz.1.trans_le hr.1, hr.2⟩)
        hAs.continuous.continuousOn (fun r _ => hclockAll r)
        (fun r hr => hq r ⟨hz.1.trans_le hr.1, hr.2⟩)
    dsimp only [Sb]
    rw [show b.operator (F z.2) z.1 0 = _ from
      (hData.2.1 z.1 (Ioo_subset_Icc_self hz) z.2.1 z.2.2 0).2 hz, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [joined_phase_zero, mul_assoc ((A z.1 : ℂ) ^ 2)]
    exact (matchedTorusPair_normalizedBallModeSource_div (m := m i) (Ω := Ω)
      hε.ne' (hApos z.1).ne' hd z.2.1 (Y i z.2.2) ((ξ z.1 : ℂ) ^ l i * h i (ξ z.1))).symm
  have hSbBase : Integrable (fun z => ballPhysicalDensity Rstar 1 (ξ z.1) (A z.1) * Sb z ^ 2) μb := by
    have hbase : Continuous (fun z : ℝ × Z => ballPhysicalDensity Rstar 1 (ξ z.1) (A z.1)) := by
      unfold ballPhysicalDensity
      exact ((continuous_const.mul ((Real.continuous_sinh.comp
        (hξ.continuous.comp continuous_fst)).pow 2)).mul
          (hAs.continuous.comp continuous_fst)).div_const _
    have hi : Integrable (fun z => ballPhysicalDensity Rstar 1 (ξ z.1) (A z.1) * source z ^ 2) μb := by
      dsimp only [μb]
      rw [Measure.restrict_prod_eq_prod_univ]
      exact ((hbase.continuousOn.mul (hSource.pow 2)).integrableOn_compact
        (isCompact_Icc.prod isCompact_univ)).mono_set (prod_mono Ioc_subset_Icc_self Subset.rfl)
    exact hi.congr (hEqSource.mono (fun z hz => by dsimp only; rw [hz]))
  have hSbMeas : AEMeasurable Sb μb := by
    apply AEMeasurable.congr _ hEqSource
    dsimp only [μb]
    rw [Measure.restrict_prod_eq_prod_univ]
    exact (hSource.mono (prod_mono Ioc_subset_Icc_self Subset.rfl)).aemeasurable
      (measurableSet_Ioc.prod MeasurableSet.univ)
  have hdMeas : AEMeasurable (fun z : ℝ × Z => d z.1) μb :=
    (((contDiff_joinedRegularAmplitude hξ hqs).continuous.comp continuous_fst).measurable).aemeasurable
  have hweightAE := (joined_ae_radius (rc := rc) μ).mono (fun z hz => hweight z.1 hz)
  have hΩ : ε⁻¹ • Ωx = Ωb := by rw [show Ωx = ε • Ωb from rfl, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
  have hN (N : ℕ) :
      let ρ := fun y : Space => ballInterfaceRho ε N (ξ rc) y ystar
      (∀ z, IntervalIntegrable (fun x => deriv (fun t => c.radialFlux (j z) (ρ z.2) t 0) x)
        volume a c.xc) ∧
      ContinuousOn (uncurry fun x z => deriv (c.timeFlux (j z) (ρ z.2) x) 0) Sxset ∧
      ContinuousOn (uncurry fun x z =>
        c.angularFluxDiv (j z) (ρ z.2) (outerLogWeightGradient Rstar ρ z.2) x 0) Sxset ∧
      ContinuousOn (uncurry fun x z =>
        c.bulk (j z) (ρ z.2) (outerLogWeightGradient Rstar ρ z.2) x 0) Sxset := by
    intro ρ
    have hdenρ (y : Space) :
        1 + (ε ^ N * Real.exp ((1 - ε ^ 3) * ξ rc)) ^ 2 * ‖y - ystar‖ ^ 2 ≠ 0 :=
      (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (sq_nonneg _) (sq_nonneg _))).ne'
    have hρ : ContDiff ℝ ∞ ρ := by
      unfold ρ ballInterfaceRho
      exact (contDiff_const.add (contDiff_const.mul
        ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)))).inv hdenρ
    have hρ₀ : ∀ y, ρ y ≠ 0 := fun y => inv_ne_zero (hdenρ y)
    exact joined_shell_multiplier_integrability ha hPs hbs hcs j ρ hρ hρ₀ hxDiff
      hFX hUX hVX hGX hGUX hGVX hLX hUrX hUtX
  have htraceF (z : Z) : (F z).F rc 0 = (j z).F c.xc 0 := by
    simpa only [F, j, ballOrbitFields, outerOrbitFields, joined_phase_zero] using
      congrFun (hData.2.2.2 z.1 z.2).1 (z.2 : Space)
  have htraceU (z : Z) : (F z).U rc 0 = -(2 * c.P c.xc / c.eps) * (j z).U c.xc 0 := by
    simpa only [F, j, ballOrbitFields, outerOrbitFields, joined_phase_zero] using (hData.2.2.2 z.1 z.2).2.1
  have htraceV (z : Z) : (F z).V rc 0 = (j z).V c.xc 0 / c.eps := by
    simpa only [F, j, ballOrbitFields, outerOrbitFields, joined_phase_zero] using (hData.2.2.2 z.1 z.2).2.2.1
  have htraceG (z : Z) : ‖(F z).G rc 0‖ = Rstar * ‖(j z).G c.xc 0‖ := by
    simpa only [F, j, ballOrbitFields, outerOrbitFields, joined_phase_zero] using (hData.2.2.2 z.1 z.2).2.2.2
  have hTotal (u : ι → ℝ → ℂ) (r : ℝ) (θ : OuterTorus) : ContDiff ℝ ∞ (total u r θ) :=
    ContDiff.sum fun i _ => hΦ i (u i) r θ
  have hJzero (θ : OuterTorus) (y : UnitSphere) : total X a θ y = 0 := (hData.1 θ y).2.2
  have hFzero (z : Z) : (F z).F 0 0 = 0 := by
    simpa only [F, ballOrbitFields, joined_phase_zero] using (hData.1 z.1 z.2).1
  have hVzero (z : Z) : (F z).V 0 0 = 0 := by
    simpa only [F, ballOrbitFields, joined_phase_zero] using (hData.1 z.1 z.2).2.1
  have hballD (r : ℝ) (hr : r ∈ Ioc 0 rc) (θ : OuterTorus) (y : UnitSphere) :
      BallHasDerivatives (ballOrbitFields (c.eps⁻¹ • Ωx) (total B) (total U) (total vb) θ y) r 0 := by
    rw [show c.eps⁻¹ • Ωx = Ωb from hΩ]
    exact hbDiff r hr (θ, y)
  have hApplied := hEstimate c Rstar rc Ωx ystar
    (Fb := total B) (Ub := total U) (Vb := total vb) (Fx := total X) (Ux := total J) (Vx := total vx)
    (a := a) (g := gap) (α := α) (c₀ := c₀) (a₀ := a₀) (Cρ := Cρ) (Lψ := Lψ)
    (ψ := ψ) (ξ := ξ) (A := A) (γ₀ := γ₀) (d := fun z => d z.1) (v := fun z => v (ξ z.1))
    hc.1 ha.le hε hε₂ hlog hlam hK hsmall hlength hk hBmatch hbb hPP hP' hb' hgap hgap' hqbulk
    (fun x _ => hTotal X x) (fun x _ => hTotal J x) (fun x _ => hTotal vx x)
    hJzero (fun x hx θ y => hxDiff (x, θ, y) ⟨hx, mem_univ _⟩)
    (fun r _ => hTotal B r) (fun r _ => hTotal U r) (fun r _ => hTotal vb r) hballD
    hsk hBc hCb hQc hα.le hαsmall hc₀ hPc hξ₀ hξtwo hclockAll hApos
    (hAs.differentiable (by simp)) hAb hcenter ha₀ hAlow
    (hψs.differentiable (by simp)) ((ContDiff.deriv' (n := ∞) (by simpa using hψs)).differentiable (by simp))
    hψmono hψrange hψzero hψone hLψ hψL hψ₂L (hγs.differentiable (by simp))
    hγmono hγzero hγtail hstrip hsmallPot hsmallZ hsmallD
  rw [show c.eps⁻¹ • Ωx = Ωb from hΩ] at hApplied
  refine hApplied htraceF htraceU htraceV htraceG hFX hUX hVX hGX hFB hUB hVB hFzero hVzero
    hcenterF hRstar hCρ hweightAE hdMeas hSbMeas hSbBase hE hSx ?_
  filter_upwards with N
  obtain ⟨h1, h2, h3, h4⟩ := hN N
  obtain ⟨h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hNregular N
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, ?_⟩
  dsimp only [μb]
  rw [Measure.restrict_prod_eq_prod_univ]
  exact (h15.mono (prod_mono Ioc_subset_Icc_self Subset.rfl)).aemeasurable
    (measurableSet_Ioc.prod MeasurableSet.univ)

end NLW
