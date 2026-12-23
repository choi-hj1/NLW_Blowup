module

public import NLW.Acoustic.GraphTrialAdjoint
public import NLW.Acoustic.GraphTestRealization
public import NLW.Acoustic.GraphRegularSelection

import all NLW.Scalar.AdjointPair
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # The compact-test transpose of the physical graph linearization -/

public section

noncomputable section

namespace NLW

open Filter Function MeasureTheory Metric Set FourierTransform ContinuousLinearMap
open scoped BigOperators ContDiff InnerProductSpace Topology

local notation "ST" => ℝ × Space
local notation "∂ᵢ" => spacetimeBasisPartial

private theorem partial_smooth {f : ST → ℝ} (hf : ContDiff ℝ ∞ f) (i : Fin 4) :
    ContDiff ℝ ∞ (∂ᵢ i f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

private theorem mul_test {D : Set ST} (hD : IsOpen D) {c φ : ST → ℝ}
    (hc : ContDiffOn ℝ ∞ c D) (hφ : ContDiff ℝ ∞ φ) (hs : tsupport φ ⊆ D) :
    ContDiff ℝ ∞ (fun z ↦ c z * φ z) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  by_cases hz : z ∈ tsupport φ
  · exact (hc.contDiffAt (hD.mem_nhds (hs hz))).mul hφ.contDiffAt
  · have he : (fun z ↦ c z * φ z) =ᶠ[𝓝 z] fun _ ↦ 0 :=
      (show ∀ᶠ w in 𝓝 z, w ∉ tsupport φ from
        (isClosed_tsupport φ).isOpen_compl.mem_nhds hz).mono fun w hw ↦
        mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport hw)
    exact contDiffAt_const.congr_of_eventuallyEq he

private theorem pair_partial {u v : ST → ℝ} (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) (i : Fin 4) :
    (∫ x, u x * ∂ᵢ i v x) = -(∫ x, ∂ᵢ i u x * v x) := by
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := (volume : Measure ℝ).prod (volume : Measure Space))
    (((partial_smooth hu i).continuous.mul hv.continuous).integrable_of_hasCompactSupport
      hvc.mul_left)
    ((hu.continuous.mul (partial_smooth hv i).continuous).integrable_of_hasCompactSupport
      (hvc.fderiv_apply ℝ (spacetimeBasisDirection i)).mul_left)
    ((hu.continuous.mul hv.continuous).integrable_of_hasCompactSupport hvc.mul_left)
    (fun x _ ↦ hu.differentiable (by simp) x)
    (fun x _ ↦ hv.differentiable (by simp) x)

private theorem pair_partial₂ {u v : ST → ℝ} (hu : ContDiff ℝ ∞ u)
    (hv : ContDiff ℝ ∞ v) (hvc : HasCompactSupport v) (i j : Fin 4) :
    (∫ x, u x * ∂ᵢ j (∂ᵢ i v) x) = ∫ x, ∂ᵢ i (∂ᵢ j u) x * v x := by
  rw [pair_partial hu (partial_smooth hv i) (hvc.fderiv_apply ℝ (spacetimeBasisDirection i)) j,
    pair_partial (partial_smooth hu j) hv hvc i, neg_neg]

private theorem chart_measurePreserving :
    MeasurePreserving graphTrialProductChart.symm
      (volume : Measure (ScalarCoordinates 3)) (volume : Measure ST) := by
  exact (MeasurePreserving.id (volume : Measure ℝ)).prod
    (PiLp.volume_preserving_toLp (Fin 3))

private theorem forward_trial_eq_basis {D : Set ST} (hD : IsOpen D)
    {p : ℕ} (hp : 1 < p) {ψ V u : ST → ℝ} {h δ ε : ℝ}
    (hh : 0 < h) (hε : 0 < ε) (hψ : ContDiffOn ℝ ∞ ψ D) (hu : ContDiff ℝ ∞ u)
    (hgap : ∀ z ∈ D, let g := gradient (fun y ↦ ψ (z.1, y)) z.2
      ‖g‖ + ε ≤ 1 - inner ℝ g z.2)
    (hw : ∀ z ∈ D, 0 < phaseGraphSlope 1 ψ z) {z : ST} (hz : z ∈ D) :
    graphTrialSlowConjugated p ψ V h δ u z =
      ∂ᵢ 0 (∂ᵢ 0 u) z -
      (∑ i : Fin 3, ∑ j : Fin 3, graphScalarSpatial ψ i j z * ∂ᵢ i.succ (∂ᵢ j.succ u) z) -
      (∑ i : Fin 3, graphScalarMixed ψ i z * ∂ᵢ i.succ (∂ᵢ 0 u) z) -
      (∑ i : Fin 3, graphScalarSpatialFirst ψ (graphCorrectionWeight p ψ h δ) i z * ∂ᵢ i.succ u z) -
      graphScalarTimeFirst ψ (graphCorrectionWeight p ψ h δ) z * ∂ᵢ 0 u z -
      graphLinearWaveZero p ψ h δ V z * u z := by
  let W := graphCorrectionWeight p ψ h δ
  have hrad (x : ST) (hx : x ∈ D) :=
    (pow_pos hε 2).trans_le (sq_le_physicalGraphRadicand_of_timelike_gap hε.le (hgap x hx))
  have hW : ContDiffOn ℝ ∞ W D := by
    intro x hx
    have hψx := hψ.contDiffAt (hD.mem_nhds hx)
    obtain ⟨hm, hσ⟩ := contDiffAt_physicalGraphMass_sigma p hψx (hrad x hx) (hw x hx)
    have hratio := div_pos (Real.sqrt_pos.2 (hrad x hx)) (hw x hx)
    have hσpos : 0 < physicalGraphSigma p ψ x :=
      mul_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hratio _)) (hw x hx)
    have hH : ContDiffAt ℝ ∞ (fun r : ST ↦ acousticScale h δ r.1) x :=
      contDiffAt_const.mul ((contDiffAt_const.mul contDiffAt_fst).exp)
    have hHpos : 0 < acousticScale h δ x.1 := mul_pos hh (Real.exp_pos _)
    have hmpos := (graph_correction_denominator_pos (p := p) (δ := δ)
      hh hε (hgap x hx) (hw x hx)).1
    exact (((hm.div hH hHpos.ne').rpow_const_of_ne (div_pos hmpos hHpos).ne').mul
      (hσ.rpow_const_of_ne hσpos.ne')).contDiffWithinAt
  have hd := (hψ.contDiffAt (hD.mem_nhds hz)).differentiableAt (by simp)
  have hne := (graph_correction_denominator_pos (p := p) (δ := δ)
    hh hε (hgap z hz) (hw z hz)).2.1.ne'
  have hprin (i j : Fin 4) :
      graphWaveJetPrincipal ψ W i j z / graphCorrectionDenominator ψ W z =
        graphPrincipalCoefficient ψ i j z / physicalGraphMass ψ z ^ 2 := by
    rw [graph_wave_jet_principal_eq_weight_mul, graphCorrectionDenominator,
      mul_comm (W z), mul_div_mul_right _ _ hne]
  have hmass := (graph_correction_denominator_pos (p := p) (δ := δ)
    hh hε (hgap z hz) (hw z hz)).1
  have htime : graphPrincipalCoefficient ψ 0 0 z / physicalGraphMass ψ z ^ 2 = 1 := by
    rw [graph_principal_coefficient_time_time_eq_mass_sq hd (hrad z hz).le,
      div_self (pow_ne_zero _ hmass.ne')]
  dsimp only [W] at hW hprin
  rw [graph_trial_slow_conjugated_eq_physical hp V u hh hd (hw z hz) (hrad z hz),
    graphWaveOperator_mul_eq_basis_jets hD hψ hW hu.contDiffOn hz (hw z hz).ne']
  simp only [add_div, Finset.sum_div, mul_div_right_comm, hprin, graphScalarSpatial,
    graphScalarMixed, graphScalarSpatialFirst, graphScalarTimeFirst, graphLinearWaveZero,
    neg_div, neg_mul, sub_neg_eq_add, Finset.sum_neg_distrib]
  rw [Fin.sum_univ_succ (n := 3), Fin.sum_univ_succ (n := 3)]
  simp_rw [Fin.sum_univ_succ (n := 3), Finset.sum_add_distrib]
  have hm (i : Fin 3) : graphPrincipalCoefficient ψ 0 i.succ z =
      graphPrincipalCoefficient ψ i.succ 0 z := graph_principal_coefficient_comm ψ _ _ _
  have hswap (i : Fin 3) : ∂ᵢ 0 (∂ᵢ i.succ u) z = ∂ᵢ i.succ (∂ᵢ 0 u) z := by
    have he (i j : Fin 4) : ∂ᵢ i (∂ᵢ j u) z =
        fderiv ℝ (fderiv ℝ u) z (spacetimeBasisDirection i) (spacetimeBasisDirection j) := by
      unfold spacetimeBasisPartial
      rw [fderiv_clm_apply ((hu.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z)
        (differentiableAt_const (c := spacetimeBasisDirection j))]
      simp
    rw [he, he]
    exact (hu.contDiffAt.isSymmSndFDerivAt (by simp)) _ _
  simp only [hm, hswap, htime, one_mul]
  have hdouble :
      (∑ i : Fin 3, 2 / physicalGraphMass ψ z ^ 2 * graphPrincipalCoefficient ψ i.succ 0 z *
        ∂ᵢ i.succ (∂ᵢ 0 u) z) =
      (∑ i : Fin 3, (graphPrincipalCoefficient ψ i.succ 0 z /
        physicalGraphMass ψ z ^ 2) * ∂ᵢ i.succ (∂ᵢ 0 u) z) +
      (∑ i : Fin 3, (graphPrincipalCoefficient ψ i.succ 0 z /
        physicalGraphMass ψ z ^ 2) * ∂ᵢ i.succ (∂ᵢ 0 u) z) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hdouble]
  ring

private theorem integral_trial_eq_transpose {D : Set ST} (hD : IsOpen D)
    {p : ℕ} (hp : 1 < p) {ψ V u φ : ST → ℝ} {h δ ε : ℝ}
    (hh : 0 < h) (hε : 0 < ε) (hψ : ContDiffOn ℝ ∞ ψ D) (hV : ContDiffOn ℝ ∞ V D)
    (hgap : ∀ z ∈ D, let g := gradient (fun y ↦ ψ (z.1, y)) z.2
      ‖g‖ + ε ≤ 1 - inner ℝ g z.2)
    (hw : ∀ z ∈ D, 0 < phaseGraphSlope 1 ψ z)
    (hu : ContDiff ℝ ∞ u) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ D) :
    (∫ x, graphTrialSlowConjugated p ψ V h δ u x * φ x) =
      ∫ x, u x * graphLinearWaveTranspose p ψ h δ V φ x := by
  obtain ⟨hS, hM, hB, hT, hpow⟩ := contDiffOn_graph_scalar_coefficients (δ := δ)
    hD hp hψ hV hh hε hgap hw
  let l : Fin (p + 1) := ⟨1, Nat.lt_succ_of_le (Nat.one_le_of_lt hp)⟩
  have hZ : ContDiffOn ℝ ∞ (graphLinearWaveZero p ψ h δ V) D := by
    have hl : graphScalarPower p ψ h δ V l = graphLinearWaveZero p ψ h δ V := by
      funext x
      simp only [graphScalarPower, graphLinearWaveZero, l, one_ne_zero, ite_false, ite_true,
        neg_div]
    exact hl ▸ hpow l
  let S i j := fun x ↦ graphScalarSpatial ψ i j x * φ x
  let M i := fun x ↦ graphScalarMixed ψ i x * φ x
  let B i := fun x ↦ graphScalarSpatialFirst ψ (graphCorrectionWeight p ψ h δ) i x * φ x
  let T := fun x ↦ graphScalarTimeFirst ψ (graphCorrectionWeight p ψ h δ) x * φ x
  let Z := fun x ↦ graphLinearWaveZero p ψ h δ V x * φ x
  have hsS i j : ContDiff ℝ ∞ (S i j) := mul_test hD (hS i j) hφ hs
  have hsM i : ContDiff ℝ ∞ (M i) := mul_test hD (hM i) hφ hs
  have hsB i : ContDiff ℝ ∞ (B i) := mul_test hD (hB i) hφ hs
  have hsT : ContDiff ℝ ∞ T := mul_test hD hT hφ hs
  have hsZ : ContDiff ℝ ∞ Z := mul_test hD hZ hφ hs
  have hI {f v : ST → ℝ} (hf : ContDiff ℝ ∞ f) (hv : ContDiff ℝ ∞ v)
      (hvc : HasCompactSupport v) : Integrable (fun x ↦ f x * v x) :=
    (hf.continuous.mul hv.continuous).integrable_of_hasCompactSupport hvc.mul_left
  have hIc {f v : ST → ℝ} (hf : ContDiff ℝ ∞ f) (hv : ContDiff ℝ ∞ v)
      (hvc : HasCompactSupport v) := fun i ↦ hI hf (partial_smooth hv i)
        (hvc.fderiv_apply ℝ (spacetimeBasisDirection i))
  have hIc₂ {f v : ST → ℝ} (hf : ContDiff ℝ ∞ f) (hv : ContDiff ℝ ∞ v)
      (hvc : HasCompactSupport v) := fun i ↦ hIc hf (partial_smooth hv i)
        (hvc.fderiv_apply ℝ (spacetimeBasisDirection i))
  have hleft : (fun x ↦ graphTrialSlowConjugated p ψ V h δ u x * φ x) =
      fun x ↦ ∂ᵢ 0 (∂ᵢ 0 u) x * φ x -
        (∑ i : Fin 3, ∑ j : Fin 3, ∂ᵢ i.succ (∂ᵢ j.succ u) x * S i j x) -
        (∑ i : Fin 3, ∂ᵢ i.succ (∂ᵢ 0 u) x * M i x) -
        (∑ i : Fin 3, ∂ᵢ i.succ u x * B i x) -
        ∂ᵢ 0 u x * T x - u x * Z x := by
    funext x
    by_cases hx : x ∈ D
    · rw [forward_trial_eq_basis hD hp hh hε hψ hu hgap hw hx]
      simp only [S, M, B, T, Z, sub_mul, Finset.sum_mul]
      simp only [mul_left_comm, mul_assoc]
    · have hx0 := image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hs h))
      simp [S, M, B, T, Z, hx0]
  rw [hleft]
  change (∫ x, _) = ∫ x, u x * (∂ᵢ 0 (∂ᵢ 0 φ) x -
    (∑ i : Fin 3, ∑ j : Fin 3, ∂ᵢ j.succ (∂ᵢ i.succ (S i j)) x) -
    (∑ i : Fin 3, ∂ᵢ 0 (∂ᵢ i.succ (M i)) x) +
    (∑ i : Fin 3, ∂ᵢ i.succ (B i) x) + ∂ᵢ 0 T x - Z x)
  simp only [mul_sub, mul_add, Finset.mul_sum]
  have hLS (i j : Fin 3) := hI (partial_smooth (partial_smooth hu j.succ) i.succ) (hsS i j) hc.mul_left
  have hLM (i : Fin 3) := hI (partial_smooth (partial_smooth hu 0) i.succ) (hsM i) hc.mul_left
  have hLB (i : Fin 3) := hI (partial_smooth hu i.succ) (hsB i) hc.mul_left
  have hLT := hI (partial_smooth hu 0) hsT hc.mul_left
  have hLZ := hI hu hsZ hc.mul_left
  have hRS (i j : Fin 3) := hIc₂ hu (hsS i j) hc.mul_left i.succ j.succ
  have hRM (i : Fin 3) := hIc₂ hu (hsM i) hc.mul_left i.succ 0
  have hRB (i : Fin 3) := hIc hu (hsB i) hc.mul_left i.succ
  have hRT := hIc hu hsT hc.mul_left 0
  have hL0 := hI (partial_smooth (partial_smooth hu 0) 0) hφ hc
  have hR0 := hIc₂ hu hφ hc 0 0
  have hLS' := integrable_finsetSum Finset.univ (fun i _ ↦
    integrable_finsetSum Finset.univ (fun j _ ↦ hLS i j))
  have hRS' := integrable_finsetSum Finset.univ (fun i _ ↦
    integrable_finsetSum Finset.univ (fun j _ ↦ hRS i j))
  have hLM' := integrable_finsetSum Finset.univ (fun i _ ↦ hLM i)
  have hRM' := integrable_finsetSum Finset.univ (fun i _ ↦ hRM i)
  have hLB' := integrable_finsetSum Finset.univ (fun i _ ↦ hLB i)
  have hRB' := integrable_finsetSum Finset.univ (fun i _ ↦ hRB i)
  have l₅ := integral_sub ((((hL0.sub hLS').sub hLM').sub hLB').sub hLT) hLZ
  have l₄ := integral_sub (((hL0.sub hLS').sub hLM').sub hLB') hLT
  have l₃ := integral_sub ((hL0.sub hLS').sub hLM') hLB'
  have l₂ := integral_sub (hL0.sub hLS') hLM'
  have r₅ := integral_sub ((((hR0.sub hRS').sub hRM').add hRB').add hRT) hLZ
  have r₄ := integral_add (((hR0.sub hRS').sub hRM').add hRB') hRT
  have r₃ := integral_add ((hR0.sub hRS').sub hRM') hRB'
  have r₂ := integral_sub (hR0.sub hRS') hRM'
  simp only [Pi.add_apply, Pi.sub_apply] at l₅ l₄ l₃ l₂ r₅ r₄ r₃ r₂
  rw [l₅, l₄, l₃, l₂, integral_sub hL0 hLS',
    r₅, r₄, r₃, r₂, integral_sub hR0 hRS',
    integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hLS i j)),
    integral_finsetSum _ (fun i _ ↦ integrable_finsetSum _ (fun j _ ↦ hRS i j)),
    integral_finsetSum _ (fun i _ ↦ hLM i), integral_finsetSum _ (fun i _ ↦ hRM i),
    integral_finsetSum _ (fun i _ ↦ hLB i), integral_finsetSum _ (fun i _ ↦ hRB i)]
  simp_rw [integral_finsetSum _ (fun j _ ↦ hLS _ j), integral_finsetSum _ (fun j _ ↦ hRS _ j),
    pair_partial₂ hu hφ hc 0 0, pair_partial₂ hu (hsS _ _) hc.mul_left,
    pair_partial₂ hu (hsM _) hc.mul_left, pair_partial hu (hsB _) hc.mul_left,
    pair_partial hu hsT hc.mul_left, Finset.sum_neg_distrib]
  ring

private theorem chart_fderiv {u : ST → ℝ} {z : ST} (hu : DifferentiableAt ℝ u z)
    (v : ScalarCoordinates 3) :
    fderiv ℝ (u ∘ graphTrialProductChart.symm) (graphTrialProductChart z) v =
      fderiv ℝ u z (graphTrialProductChart.symm v) := by
  have he := (hu.hasFDerivAt.comp (graphTrialProductChart z)
    (by simpa only [ContinuousLinearEquiv.symm_apply_apply] using
      (graphTrialProductChart.symm.hasFDerivAt (x := graphTrialProductChart z)))).fderiv
  exact congrArg (fun L : ScalarCoordinates 3 →L[ℝ] ℝ ↦ L v) he

private theorem cast_fderiv {u : ST → ℝ} {z : ST} (hu : DifferentiableAt ℝ u z) (v : ST) :
    fderiv ℝ (fun x ↦ (u x : ℂ)) z v = (fderiv ℝ u z v : ℂ) := by
  exact congrArg (fun L : ST →L[ℝ] ℂ ↦ L v)
    (Complex.ofRealCLM.hasFDerivAt.comp z hu.hasFDerivAt).fderiv

private theorem chart_space (i : Fin 3) : graphTrialProductChart.symm (scalarSpatialDirection i) =
    (0, EuclideanSpace.single i 1) := by
  rw [scalarSpatialDirection]
  rfl

private theorem canonical_transport_eq {D : Set ST} (hD : IsOpen D)
    {ψ u : ST → ℝ} {B : ST → Space} (hB : ContDiff ℝ ∞ B)
    (hDrift : ∀ i : Fin 3, EqOn (fun z ↦ B z i) (graphTrialDrift ψ i) D)
    (hu : ContDiff ℝ ∞ u) (c : ℝ) :
    EqOn (graphTrialShiftedTransport ψ c u)
      (fun z ↦ fderiv ℝ u z (1, B z) + backwardHalfDivergenceShift B (-c) z * u z) D := by
  intro z hz
  have hcomp (i : Fin 3) : DifferentiableAt ℝ (fun x ↦ B x i) z :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp z (hB.differentiable (by simp) z)
  have he i : (fun x ↦ B x i) =ᶠ[𝓝 z] graphTrialDrift ψ i :=
    (show ∀ᶠ x in 𝓝 z, x ∈ D from hD.mem_nhds hz).mono fun _ hx ↦ hDrift i hx
  have hd i := (hcomp i).congr_of_eventuallyEq (he i).symm
  have hc {f : ST → ℝ} (hf : DifferentiableAt ℝ f z) :
      DifferentiableAt ℝ (f ∘ graphTrialProductChart.symm) (graphTrialProductChart z) := by
    apply DifferentiableAt.comp _ _ graphTrialProductChart.symm.differentiableAt
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using hf
  have htime : graphTrialProductChart.symm (1, 0) = (1, 0) := by
    apply graphTrialProductChart.injective
    rw [ContinuousLinearEquiv.apply_symm_apply]
    simp [graphTrialProductChart]
  have hbasis : ∑ i : Fin 3, (B z i) • ((0, EuclideanSpace.single i 1) : ST) = (0, B z) := by
    apply Prod.ext
    · simp only [Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero]
    · simpa only [Prod.snd_sum, Prod.smul_snd, EuclideanSpace.basisFun_repr,
        EuclideanSpace.basisFun_apply] using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (B z)
  have hsum :
      fderiv ℝ u z (1, B z) =
        fderiv ℝ u z (1, 0) + ∑ i : Fin 3,
          B z i * fderiv ℝ u z (0, EuclideanSpace.single i 1) := by
    nth_rw 1 [show ((1, B z) : ST) = (1, 0) + (0, B z) by simp, map_add, ← hbasis]
    simp only [map_sum, map_smul, smul_eq_mul]
  have hzD (i : Fin 3) : fderiv ℝ (graphTrialDrift ψ i) z (0, EuclideanSpace.single i 1) =
      (fderiv ℝ B z (0, EuclideanSpace.single i 1)) i := by
    rw [← (he i).fderiv_eq]
    exact congrArg (fun L : ST →L[ℝ] ℝ ↦ L (0, EuclideanSpace.single i 1))
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp z
        (hB.differentiable (by simp) z).hasFDerivAt).fderiv
  have hud := hu.differentiable (by simp) z
  rw [graphTrialShiftedTransport, graphTrialTransport, scalarTransport_apply (fun i ↦ hc (hd i)) (hc hud)]
  simp_rw [chart_fderiv hud, chart_fderiv (hd _), htime, chart_space, hzD]
  simp only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply, smul_eq_mul,
    ← hDrift _ hz, hsum, backwardHalfDivergenceShift]
  ring

/-- Branch coefficients that agree with the physical coefficients on an open set
give the physical trial adjoint with the same constant shift on that set. -/
theorem joinWaveSelectionAdjoint_eq_graphTrialAdjoint_on {D : Set ST} (hD : IsOpen D)
    {p : ℕ} {ψ V : ST → ℝ} {H P V₀ : ℝ → ℝ} {W₀ : ST → ℝ}
    {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ}
    (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (hDrift : ∀ i : Fin 3, EqOn (fun z ↦ B z i) (graphTrialDrift ψ i) D)
    (hMatrix : ∀ i j, EqOn (d i j) (graphTrialSpatialMatrix ψ i j) D)
    (hV₀ : ∀ t, V₀ t = (p : ℝ) * P t ^ (p - 1))
    (hW₀ : EqOn W₀ (graphTrialPotential p ψ V H P) D)
    (b : ℝ) {φ : ST → ℝ} (hφ : ContDiff ℝ ∞ φ) :
    EqOn (joinWaveSelectionAdjoint B b d H V₀ W₀ (fun z ↦ (φ z : ℂ)))
      (fun z ↦ (graphTrialAdjoint p ψ V H P b φ z : ℂ)) D := by
  let c := backwardHalfDivergenceShift B (-b)
  let T := fun u : ST → ℝ ↦ fun z ↦ fderiv ℝ u z (1, B z) + c z * u z
  have hT : ContDiff ℝ ∞ (T φ) := by
    have hv : ContDiff ℝ ∞ (fun z : ST ↦ ((1 : ℝ), B z)) := contDiff_const.prodMk hB
    exact (((hφ.fderiv_right (by simp)).clm_apply hv).add
      ((contDiff_backwardHalfDivergenceShift hB (-b)).mul hφ))
  have hcast (u : ST → ℝ) (hu : ContDiff ℝ ∞ u) :
      backwardShiftedTransport B c (fun z ↦ (u z : ℂ)) = fun z ↦ (T u z : ℂ) := by
    funext z
    simp only [backwardShiftedTransport, cast_fderiv (hu.differentiable (by simp) z),
      T, Complex.ofReal_add, Complex.ofReal_mul, Complex.real_smul]
  intro z hz
  have htr := canonical_transport_eq hD hB hDrift hφ b
  have hloc : graphTrialShiftedTransport ψ b φ =ᶠ[𝓝 z] T φ :=
    (show ∀ᶠ x in 𝓝 z, x ∈ D from hD.mem_nhds hz).mono fun _ hx ↦ htr hx
  have hsq : graphTrialShiftedTransport ψ b (graphTrialShiftedTransport ψ b φ) z =
      T (T φ) z := by
    have hcomp : Tendsto graphTrialProductChart.symm (𝓝 (graphTrialProductChart z)) (𝓝 z) := by
      have ht := graphTrialProductChart.symm.continuous.continuousAt (x := graphTrialProductChart z)
      change Tendsto _ _ (𝓝 (graphTrialProductChart.symm (graphTrialProductChart z))) at ht
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using ht
    have he := hloc.comp_tendsto hcomp
    have he' (i : Fin 3) :
        ((graphTrialDrift ψ i ∘ graphTrialProductChart.symm) *
          (graphTrialShiftedTransport ψ b φ ∘ graphTrialProductChart.symm)) =ᶠ[
          𝓝 (graphTrialProductChart z)]
        (graphTrialDrift ψ i ∘ graphTrialProductChart.symm) * (T φ ∘ graphTrialProductChart.symm) :=
      he.mono fun _ hx ↦ by simp only [Pi.mul_apply, hx]
    calc
      _ = graphTrialShiftedTransport ψ b (T φ) z := by
        change graphTrialTransport ψ (graphTrialShiftedTransport ψ b φ) z +
          b * graphTrialShiftedTransport ψ b φ z = graphTrialTransport ψ (T φ) z + b * T φ z
        simp only [hloc.eq_of_nhds, graphTrialTransport, scalarTransport, scalarSkewDirection,
          Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply,
          he.fderiv_eq, (he' _).fderiv_eq]
      _ = _ := canonical_transport_eq hD hB hDrift hT b hz
  let J (i : Fin 3) := fun x : ST ↦ ∑ j : Fin 3,
    d i j x * fderiv ℝ φ x (0, EuclideanSpace.single j 1)
  have hJ (i : Fin 3) : ContDiff ℝ ∞ (J i) :=
    ContDiff.sum fun j _ ↦ (hd i j).mul ((hφ.fderiv_right (by simp)).clm_apply contDiff_const)
  have hJc (i : Fin 3) : (fun x : ST ↦ ∑ j : Fin 3, d i j x •
      fderiv ℝ (fun y ↦ (φ y : ℂ)) x (0, EuclideanSpace.single j 1)) =
        fun x ↦ (J i x : ℂ) := by
    funext x
    simp only [J, cast_fderiv (hφ.differentiable (by simp) x), Complex.real_smul,
      Complex.ofReal_sum, Complex.ofReal_mul]
  have hDivergence : graphTrialDivergence ψ φ z =
      -(∑ i : Fin 3, fderiv ℝ (J i) z (0, EuclideanSpace.single i 1)) := by
    have he (i : Fin 3) :
        (∑ j : Fin 3, (graphTrialSpatialMatrix ψ i j ∘ graphTrialProductChart.symm) •
          fun y ↦ fderiv ℝ (φ ∘ graphTrialProductChart.symm) y (scalarSpatialDirection j)) =ᶠ[
          𝓝 (graphTrialProductChart z)] J i ∘ graphTrialProductChart.symm := by
      have hpre : ∀ᶠ y in 𝓝 (graphTrialProductChart z), graphTrialProductChart.symm y ∈ D :=
        (hD.preimage graphTrialProductChart.symm.continuous).mem_nhds
          (by simpa only [mem_preimage, ContinuousLinearEquiv.symm_apply_apply] using hz)
      filter_upwards [hpre] with y hy
      have hf (j : Fin 3) :
          fderiv ℝ (φ ∘ graphTrialProductChart.symm) y (scalarSpatialDirection j) =
            fderiv ℝ φ (graphTrialProductChart.symm y) (0, EuclideanSpace.single j 1) := by
        simpa only [ContinuousLinearEquiv.apply_symm_apply, chart_space] using
          chart_fderiv (hφ.differentiable (by simp) (graphTrialProductChart.symm y))
            (scalarSpatialDirection j)
      simp only [Finset.sum_apply, smul_eq_mul, Pi.mul_apply, Function.comp_apply,
        hf, ← hMatrix _ _ hy, J]
    simp only [graphTrialDivergence, scalarDivergenceOperator, Pi.neg_apply, Finset.sum_apply]
    simp_rw [(he _).fderiv_eq, chart_fderiv ((hJ _).differentiable (by simp) z), chart_space]
  have hpot : H z.1 ^ (-2 : ℤ) * V₀ z.1 = graphTrialOscillatorPotential p H P z := by
    rw [hV₀, graphTrialOscillatorPotential, zpow_neg, div_eq_mul_inv, mul_comm]
    rfl
  change backwardTestWave B c d (fun x ↦ (φ x : ℂ)) z + _ = _
  simp only [backwardTestWave, hcast φ hφ, hcast (T φ) hT, hJc,
    cast_fderiv ((hJ _).differentiable (by simp) z), graphTrialAdjoint, hsq, hDivergence,
    hpot, hW₀ hz, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_sum,
    sub_eq_add_neg]

/-- On an open timelike graph domain, the branch adjoint of a real compact test
is the complex embedding of the Lebesgue transpose of the physical graph wave.
The branch coefficients agree with the physical drift, spatial matrix, and
potential on the test domain. The unweighted equation uses the density rate. -/
theorem joinWaveSelectionAdjoint_eq_graphLinearWaveTranspose
    {D : Set ST} (hD : IsOpen D) {p : ℕ} (hp : 1 < p)
    {ψ V φ : ST → ℝ} {h δ ε : ℝ} (hh : 0 < h) (hε : 0 < ε)
    (hψ : ContDiffOn ℝ ∞ ψ D) (hV : ContDiffOn ℝ ∞ V D)
    (hgap : ∀ z ∈ D, let g := gradient (fun y ↦ ψ (z.1, y)) z.2
      ‖g‖ + ε ≤ 1 - inner ℝ g z.2)
    (hw : ∀ z ∈ D, 0 < phaseGraphSlope 1 ψ z)
    {P V₀ : ℝ → ℝ} {W₀ : ST → ℝ}
    {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ}
    (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (hDrift : ∀ i : Fin 3, EqOn (fun z ↦ B z i) (graphTrialDrift ψ i) D)
    (hMatrix : ∀ i j, EqOn (d i j) (graphTrialSpatialMatrix ψ i j) D)
    (hV₀ : ∀ t, V₀ t = (p : ℝ) * P t ^ (p - 1))
    (hW₀ : EqOn W₀ (graphTrialPotential p ψ V (acousticScale h δ) P) D)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ D) :
    joinWaveSelectionAdjoint B (graphTrialDensityRate p δ) d (acousticScale h δ) V₀ W₀
        (fun z ↦ (φ z : ℂ)) =
      fun z ↦ (graphLinearWaveTranspose p ψ h δ V φ z : ℂ) := by
  let b := graphTrialDensityRate p δ
  let H := acousticScale h δ
  let Q := fun z : ST ↦ H z.1 ^ (-2 : ℤ) * V₀ z.1 + W₀ z
  let A := joinWaveSelectionAdjoint B b d H V₀ W₀ (fun z ↦ (φ z : ℂ))
  let L := graphLinearWaveTranspose p ψ h δ V φ
  have hm {u : ST → ℝ} (hu : ContDiff ℝ ∞ u) (c : ℝ) :=
    joinWaveSelectionAdjoint_eq_graphTrialAdjoint_on hD hB hd hDrift hMatrix hV₀ hW₀ c hu
  have hrad z hz := (pow_pos hε 2).trans_le
    (sq_le_physicalGraphRadicand_of_timelike_gap hε.le (hgap z hz))
  have hshift {u : ST → ℝ} (hu : ContDiff ℝ ∞ u) {z : ST} (hz : z ∈ D) :
      graphTrialSlowConjugated p ψ V h δ u z = graphTrialAdjoint p ψ V H P (-b) u z := by
    simpa only [zero_mul, neg_zero, Real.exp_zero, one_mul, add_zero] using
      graph_trial_shifted_slow_conjugated_eq hD V P hh 0 hψ hu.contDiffOn hw hrad hz
  obtain ⟨hS, hM, hF, hT, hpow⟩ :=
    contDiffOn_graph_scalar_coefficients (δ := δ) hD hp hψ hV hh hε hgap hw
  let l : Fin (p + 1) := ⟨1, Nat.lt_succ_of_le (Nat.one_le_of_lt hp)⟩
  have hZ : ContDiffOn ℝ ∞ (graphLinearWaveZero p ψ h δ V) D := by
    have hl : graphScalarPower p ψ h δ V l = graphLinearWaveZero p ψ h δ V := by
      funext x
      simp only [graphScalarPower, graphLinearWaveZero, l, one_ne_zero, ite_false, ite_true,
        neg_div]
    exact hl ▸ hpow l
  obtain ⟨hL, _⟩ := graphLinearWaveTranspose_test_regular hD p ψ h δ V hS hM hF hT hZ hφ hc hs
  have hLs : tsupport L ⊆ tsupport φ := tsupport_graphLinearWaveTranspose_subset p ψ h δ V φ
  have hAs : tsupport A ⊆ tsupport φ := by
    refine (tsupport_joinWaveSelectionAdjoint_subset B b d H V₀ W₀ _).trans ?_
    apply closure_mono
    intro z hz
    exact fun h ↦ hz (by simp [h])
  have hW (c : ℝ) {v : ST → ℂ} (hv : ContDiff ℝ ∞ v) :=
    contDiff_backwardTestWave hB (contDiff_backwardHalfDivergenceShift hB c) hd hv
  have hQ : ContDiffOn ℝ ∞ Q D := by
    let U := backwardTestWave B (backwardHalfDivergenceShift B b) d (fun _ : ST ↦ (1 : ℂ))
    have hU : ContDiff ℝ ∞ (fun z ↦ (U z).re) :=
      Complex.reCLM.contDiff.comp (hW b contDiff_const)
    refine (hZ.neg.sub hU.contDiffOn).congr ?_
    intro z hz
    have he := congrArg Complex.re (hm (u := fun _ ↦ 1) contDiff_const (-b) hz)
    have hf := forward_trial_eq_basis hD hp (V := V) (δ := δ) hh hε hψ (u := fun _ ↦ 1) contDiff_const hgap hw hz
    rw [hshift contDiff_const hz] at hf
    have hconst (i : Fin 4) : ∂ᵢ i (fun _ : ST ↦ (1 : ℝ)) = 0 := by
      funext x
      simp [spacetimeBasisPartial]
    simp only [hconst] at hf
    simp [spacetimeBasisPartial] at hf
    simp only [joinWaveSelectionAdjoint, neg_neg, Complex.ofReal_one, mul_one, Complex.add_re,
      Complex.ofReal_re] at he
    change (U z).re + Q z = graphTrialAdjoint p ψ V H P (-b) (fun _ ↦ 1) z at he
    rw [hf] at he
    change Q z = -graphLinearWaveZero p ψ h δ V z - (U z).re
    linarith only [he]
  have hA : ContDiff ℝ ∞ (fun z ↦ (A z).re) := by
    have hwave := Complex.reCLM.contDiff.comp (hW (-b) (Complex.ofRealCLM.contDiff.comp hφ))
    have he : (fun z ↦ (A z).re) =
        fun z ↦ (backwardTestWave B (backwardHalfDivergenceShift B (-b)) d
          (fun w ↦ (φ w : ℂ)) z).re + Q z * φ z := by
      funext z
      simp only [A, Q, joinWaveSelectionAdjoint, Complex.add_re, ← Complex.ofReal_mul,
        Complex.ofReal_re]
    rw [he]
    exact hwave.add (mul_test hD hQ hφ hs)
  let e := fun z ↦ (A z).re - L z
  have he : ContDiff ℝ ∞ e := hA.sub hL
  have hes : tsupport e ⊆ tsupport φ := by
    apply closure_minimal _ (isClosed_tsupport φ)
    intro z hz
    by_contra hn
    exact hz (by
      rw [show e z = (A z).re - L z from rfl,
        image_eq_zero_of_notMem_tsupport (fun ha ↦ hn (hAs ha)),
        image_eq_zero_of_notMem_tsupport (fun hl ↦ hn (hLs hl)), Complex.zero_re, sub_zero])
  have hec : HasCompactSupport e := hc.of_isClosed_subset (isClosed_tsupport e) hes
  have hpairs := integral_graph_trial_shifted_slow_conjugated_eq_adjoint hD (p := p) (δ := δ) P hh 0
    hψ hV hw hrad he hφ hec hc (hes.trans hs) hs
  simp only [zero_mul, neg_zero, Real.exp_zero, one_mul, add_zero] at hpairs
  have hchart (u : ST → ℝ) := chart_measurePreserving.integral_comp'
    (f := graphTrialProductChart.symm.toHomeomorph.toMeasurableEquiv) u
  have hpair :
      (∫ z, graphTrialSlowConjugated p ψ V h δ e z * φ z) =
        ∫ z, e z * graphTrialAdjoint p ψ V H P b φ z := by
    rw [← hchart (fun z ↦ graphTrialSlowConjugated p ψ V h δ e z * φ z),
      ← hchart (fun z ↦ e z * graphTrialAdjoint p ψ V H P b φ z)]
    exact hpairs
  rw [integral_trial_eq_transpose hD hp hh hε hψ hV hgap hw he hφ hc hs] at hpair
  have hright : (fun z ↦ e z * graphTrialAdjoint p ψ V H P b φ z) =
      fun z ↦ e z * (A z).re := by
    funext z
    by_cases hz : z ∈ D
    · rw [show (A z).re = graphTrialAdjoint p ψ V H P b φ z from
        congrArg Complex.re (hm hφ b hz)]
    · rw [image_eq_zero_of_notMem_tsupport (fun h ↦ hz (hs (hes h))), zero_mul, zero_mul]
  rw [hright] at hpair
  change (∫ z, e z * L z) = (∫ z, e z * (A z).re) at hpair
  have hiA : Integrable (fun z ↦ e z * (A z).re) :=
    (he.continuous.mul hA.continuous).integrable_of_hasCompactSupport hec.mul_right
  have hiL : Integrable (fun z ↦ e z * L z) :=
    (he.continuous.mul hL.continuous).integrable_of_hasCompactSupport hec.mul_right
  have hsq : (∫ z, e z * e z) = 0 := by
    change (∫ z, e z * ((A z).re - L z)) = 0
    simp only [mul_sub]
    rw [integral_sub hiA hiL, hpair, sub_self]
  have hz : (fun z ↦ e z * e z) = 0 :=
    ((he.continuous.mul he.continuous).ae_eq_iff_eq volume continuous_zero).mp
      ((integral_eq_zero_iff_of_nonneg (fun z ↦ mul_self_nonneg (e z))
        ((he.continuous.mul he.continuous).integrable_of_hasCompactSupport hec.mul_right)).mp hsq)
  funext z
  have hez : e z = 0 := mul_self_eq_zero.mp (congrFun hz z)
  change A z = (L z : ℂ)
  by_cases hzD : z ∈ D
  · have hval : A z = (graphTrialAdjoint p ψ V H P b φ z : ℂ) := hm hφ b hzD
    rw [hval]
    exact congrArg Complex.ofReal (by
      have hr : (A z).re = graphTrialAdjoint p ψ V H P b φ z := congrArg Complex.re hval
      rwa [show e z = (A z).re - L z from rfl, hr, sub_eq_zero] at hez)
  · rw [image_eq_zero_of_notMem_tsupport (fun hz ↦ hzD (hs (hAs hz))),
      image_eq_zero_of_notMem_tsupport (fun hz ↦ hzD (hs (hLs hz))), Complex.ofReal_zero]

/-- The branch Fourier equation for each compact real test gives the weak graph
equation for the selected displacement and velocity with the original forcing.
Both the branch test and the field localization use the same exterior cutoff. -/
theorem GraphJoinCutoffGeometry.weak_graph_equation_of_joinWaveSelectionPairing
    {R a r : ℝ} (g : GraphJoinCutoffGeometry R) (hr : r ≤ g.r₁)
    {p : ℕ} (hp : 1 < p) {h δ ε : ℝ} (hh : 0 < h) (hε : 0 < ε)
    {ψ V : ST → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (Ioi a ×ˢ ball (0 : Space) r))
    (hV : ContDiffOn ℝ ∞ V (Ioi a ×ˢ ball (0 : Space) r))
    (hgap : ∀ x ∈ Ioi a ×ˢ ball (0 : Space) r,
      let d := gradient (fun y ↦ ψ (x.1, y)) x.2
      ‖d‖ + ε ≤ 1 - inner ℝ d x.2)
    (hw : ∀ x ∈ Ioi a ×ˢ ball (0 : Space) r, 0 < phaseGraphSlope 1 ψ x)
    {P V₀ : ℝ → ℝ} {W₀ : ST → ℝ} {B : ST → Space}
    {d : Fin 3 → Fin 3 → ST → ℝ}
    (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (hDrift : ∀ i : Fin 3, EqOn (fun z ↦ B z i) (graphTrialDrift ψ i)
      (Ioi a ×ˢ ball (0 : Space) r))
    (hMatrix : ∀ i j, EqOn (d i j) (graphTrialSpatialMatrix ψ i j)
      (Ioi a ×ˢ ball (0 : Space) r))
    (hV₀ : ∀ t, V₀ t = (p : ℝ) * P t ^ (p - 1))
    (hW₀ : EqOn W₀ (graphTrialPotential p ψ V (acousticScale h δ) P)
      (Ioi a ×ˢ ball (0 : Space) r))
    {v : ST → ℂ} {q dq f : ℝ → Space → ℂ} (hv : Measurable v)
    (hvneg : MemLp (fun x ↦ (japaneseBracket x.2)⁻¹ • v x) 2 (backwardSourceMeasure a))
    (hq : uncurry q =ᵐ[backwardSourceMeasure a] joinRegularCutoff g.ψ v)
    (hqm : Measurable (uncurry q)) (hfm : Measurable (uncurry f))
    (hq₂ : MemLp (uncurry q) 2 (backwardSourceMeasure a))
    (hf₂ : MemLp (uncurry f) 2 (backwardSourceMeasure a))
    (hq₁ : ∀ᵐ s ∂volume.restrict (Ioi a), Integrable (q s))
    (hf₁ : ∀ᵐ s ∂volume.restrict (Ioi a), Integrable (f s))
    (ht : HasWeakSpacetimePartialOn (Ioi a ×ˢ ball (0 : Space) r) 0
      (realSpatialJet q []) (realSpatialJet dq []))
    (hqs : ∀ i w, HasWeakSpacetimePartialOn (Ioi a ×ˢ ball (0 : Space) r) (Fin.succ i)
      (realSpatialJet q w) (realSpatialJet q (i :: w)))
    (hdqs : ∀ i, HasWeakSpacetimePartialOn (Ioi a ×ˢ ball (0 : Space) r) (Fin.succ i)
      (realSpatialJet dq []) (realSpatialJet dq [i]))
    (hpair : ∀ φ : ST → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioi a ×ˢ ball (0 : Space) r →
      joinWaveSelectionPairing a (fun x ↦ g.ψ x.2 *
        joinWaveSelectionAdjoint B (graphTrialDensityRate p δ) d (sourceScheduleScale h δ)
          V₀ W₀ (fun y ↦ (φ y : ℂ)) x) v =
        joinWaveSelectionPairing a (fun x ↦ (φ x : ℂ)) (uncurry f)) :
    ∀ φ : ST → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioi a ×ˢ ball (0 : Space) r →
      (∫ x, realSpatialJet dq [] x * ∂ᵢ 0 φ x) =
        -∫ x, (graphLinearWaveSource p ψ h δ V (realSpatialJet q) (realSpatialJet dq) x +
          (𝓕⁻ (f x.1) x.2).re) * φ x := by
  intro φ hφ hc hs
  have hmatch := joinWaveSelectionAdjoint_eq_graphLinearWaveTranspose (isOpen_Ioi.prod isOpen_ball)
    hp hh hε hψ hV hgap hw hB hd hDrift hMatrix hV₀ hW₀ hφ hc hs
  have hcut : (fun x ↦ g.ψ x.2 * (graphLinearWaveTranspose p ψ h δ V φ x : ℂ)) =
      fun x ↦ (graphLinearWaveTranspose p ψ h δ V φ x : ℂ) := by
    funext x
    by_cases hx : x ∈ tsupport φ
    · rw [show g.ψ x.2 = 1 from interior_subset (g.outer_plateau
        (ball_subset_closedBall (ball_subset_ball hr (hs hx).2))), one_mul]
    · rw [image_eq_zero_of_notMem_tsupport
        (fun hz ↦ hx (tsupport_graphLinearWaveTranspose_subset p ψ h δ V φ hz)),
        Complex.ofReal_zero, mul_zero]
  have hpφ := hpair φ hφ hc hs
  change joinWaveSelectionPairing a (fun x ↦ g.ψ x.2 *
    joinWaveSelectionAdjoint B (graphTrialDensityRate p δ) d (acousticScale h δ)
      V₀ W₀ (fun y ↦ (φ y : ℂ)) x) v = _ at hpφ
  rw [hmatch, hcut] at hpφ
  have he := g.graphLinearWave_test_residual hr hp (δ := δ) hh hε hψ hV hgap hw
    hv hvneg hq hqm hfm hq₂ hf₂ hq₁ hf₁ ht hqs hdqs hφ hc hs
  rw [hpφ, sub_self, Complex.zero_re] at he
  exact eq_neg_of_add_eq_zero_left he


section RegularGraph

variable {p : ℕ} {h δ C t₀ : ℝ} {levels : ℝ → Finset ℕ} {K : ℕ → ℝ}
  {Δ : ℕ → ℝ → ℝ}

local notation "H" => sourceScheduleScale h δ
local notation "f₀" => (fun s : ℝ ↦ 100 * δ * s)
local notation "decode" => sourceDecode H (sourceFullExponent levels Δ f₀)
  (sourcePlusWeight levels K Δ f₀ H C)

/-- The compact-test implication for the `RegularGraphJoin.weak_graph_equation`
field, using the selected fields and the decoded original source on the
graph's entire ball. -/
theorem RegularGraphTrial.weak_graph_equation_of_joinWaveSelectionPairing
    (graph : RegularGraphTrial h δ t₀)
    (sel : GraphRegularSelection h δ C t₀ levels K Δ) {a R : ℝ} (ha : t₀ ≤ a)
    (F : Lp ℂ 2 (sourceTailMeasure a)) (g : GraphJoinCutoffGeometry R)
    (hr : graph.r ≤ g.r₁) (hp : 1 < p) (hh : 0 < h)
    {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ}
    {V₀ : ℝ → ℝ} {W₀ : ST → ℝ}
    (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (hDrift : ∀ i : Fin 3, EqOn (fun z ↦ B z i) (graphTrialDrift graph.ψ i)
      (Ioi a ×ˢ ball (0 : Space) graph.r))
    (hMatrix : ∀ i j, EqOn (d i j) (graphTrialSpatialMatrix graph.ψ i j)
      (Ioi a ×ˢ ball (0 : Space) graph.r))
    (hV₀ : ∀ t, V₀ t = (p : ℝ) * graph.P (1 / (δ * H t)) ^ (p - 1))
    (hW₀ : EqOn W₀ (graphTrialPotential p graph.ψ graph.V H (fun t ↦ graph.P (1 / (δ * H t))))
      (Ioi a ×ˢ ball (0 : Space) graph.r))
    {v : ST → ℂ} (hv : Measurable v)
    (hvneg : MemLp (fun x ↦ (japaneseBracket x.2)⁻¹ • v x) 2 (backwardSourceMeasure a))
    (hq : uncurry (sel.q a F) =ᵐ[backwardSourceMeasure a] joinRegularCutoff g.ψ v)
    (hfm : Measurable (decode F))
    (hq₂ : MemLp (uncurry (sel.q a F)) 2 (backwardSourceMeasure a))
    (hf₂ : MemLp (decode F) 2 (backwardSourceMeasure a))
    (hq₁ : ∀ᵐ s ∂volume.restrict (Ioi a), Integrable (sel.q a F s))
    (hf₁ : ∀ᵐ s ∂volume.restrict (Ioi a), Integrable (fun ξ ↦ decode F (s, ξ)))
    (ht : HasWeakSpacetimePartialOn (Ioi a ×ˢ ball (0 : Space) graph.r) 0
      (realSpatialJet (sel.q a F) []) (realSpatialJet (sel.q' a F) []))
    (hqs : ∀ i w, HasWeakSpacetimePartialOn (Ioi a ×ˢ ball (0 : Space) graph.r) (Fin.succ i)
      (realSpatialJet (sel.q a F) w) (realSpatialJet (sel.q a F) (i :: w)))
    (hdqs : ∀ i, HasWeakSpacetimePartialOn (Ioi a ×ˢ ball (0 : Space) graph.r) (Fin.succ i)
      (realSpatialJet (sel.q' a F) []) (realSpatialJet (sel.q' a F) [i]))
    (hpair : ∀ φ : ST → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioi a ×ˢ ball (0 : Space) graph.r →
      joinWaveSelectionPairing a (fun x ↦ g.ψ x.2 *
        joinWaveSelectionAdjoint B (graphTrialDensityRate p δ) d H
          V₀ W₀ (fun y ↦ (φ y : ℂ)) x) v =
        joinWaveSelectionPairing a (fun x ↦ (φ x : ℂ)) (decode F)) :
    ∀ φ : ST → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioi a ×ˢ ball (0 : Space) graph.r →
      (∫ x, realSpatialJet (sel.q' a F) [] x * ∂ᵢ 0 φ x) =
        -∫ x, (graphLinearWaveSource p graph.ψ h δ graph.V
          (realSpatialJet (sel.q a F)) (realSpatialJet (sel.q' a F)) x +
          (𝓕⁻ (fun ξ ↦ decode F (x.1, ξ)) x.2).re) * φ x := by
  have hdom : Ioi a ×ˢ ball (0 : Space) graph.r ⊆ Ioi t₀ ×ˢ ball (0 : Space) graph.r :=
    prod_mono (Ioi_subset_Ioi ha) Subset.rfl
  exact g.weak_graph_equation_of_joinWaveSelectionPairing hr hp hh graph.gap_pos
    (graph.phase_smooth.mono hdom) (graph.trial_smooth.mono hdom)
    (fun _ hz ↦ graph.spacelike_gap _ (hdom hz))
    (fun _ hz ↦ graph.min_slope_pos.trans_le (graph.slope_bounds _ (hdom hz)).1)
    hB hd hDrift hMatrix hV₀ hW₀ hv hvneg hq (sel.measurable_q a ha F)
    (f := curry (decode F)) hfm hq₂ hf₂ hq₁ hf₁ ht hqs hdqs hpair

end RegularGraph

end NLW
