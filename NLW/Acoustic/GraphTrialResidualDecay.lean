module

public import NLW.Acoustic.GraphTrialCoefficientMatch
public import NLW.Acoustic.TrialSmoothDifference
public import NLW.Acoustic.GraphTrialClockPullback

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.Ring

/-! # Decay of the smoothed graph trial residual

Taylor cancellation is performed at independent scale and angle. The angle
derivative identities are required for the profile coefficients through degree
200 and their first angle derivatives. Centering
the graph time gives uniform bounds for the Taylor remainder and for the
change under smoothing. The clock evaluation then fixes both scales in
each spatial slice.
-/

public section

namespace NLW

open Set Filter Finset Metric
open scoped ContDiff Topology

local notation "ST" => ℝ × Space
local notation "Point" => ST × ℝ
local notation "AP" => (ℝ × ST) × ℝ

section Taylor

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem iteratedFDeriv_trialAffine {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {F : Y → ℝ} {m : ℕ} {x : X} (L : X →L[ℝ] Y) (c : Y)
    (h : ContDiffAt ℝ m F (L x + c)) :
    iteratedFDeriv ℝ m (fun y => F (L y + c)) x =
      (iteratedFDeriv ℝ m F (L x + c)).compContinuousLinearMap (fun _ => L) := by
  let g := fun q : Y => F (q + c)
  have hg : ContDiffAt ℝ m g (L x) :=
    h.comp (L x) (contDiffAt_id.add contDiffAt_const)
  obtain ⟨U, ho, hx, hU⟩ := hg.contDiffOn' le_rfl (by simp)
  have hU' : ContDiffOn ℝ m g U := by simpa using hU
  have hp : IsOpen (L ⁻¹' U) := ho.preimage L.continuous
  have hd := L.iteratedFDerivWithin_comp_right hU' ho.uniqueDiffOn hp.uniqueDiffOn hx
    (le_rfl : (m : ℕ∞ω) ≤ m)
  simp only [iteratedFDerivWithin_of_isOpen _ ho hx,
    iteratedFDerivWithin_of_isOpen _ hp (show x ∈ L ⁻¹' U from hx)] at hd
  exact hd.trans (congrArg (fun D : Y [×m]→L[ℝ] ℝ => D.compContinuousLinearMap (fun _ => L))
    (iteratedFDeriv_comp_add_right (f := F) m c (L x)))

private theorem norm_iteratedFDeriv_trialAffine_le {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {F : Y → ℝ} {m : ℕ} {x : X} (L : X →L[ℝ] Y) (c : Y)
    (hL : ‖L‖ ≤ 1) (h : ContDiffAt ℝ m F (L x + c)) :
    ‖iteratedFDeriv ℝ m (fun y => F (L y + c)) x‖ ≤
      ‖iteratedFDeriv ℝ m F (L x + c)‖ := by
  rw [iteratedFDeriv_trialAffine L c h]
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (by
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_one₀ (norm_nonneg _) hL))

private theorem slowSlice_eq {F : X × ℝ → ℝ} {m : ℕ} {x : X} {t : ℝ}
    (h : ContDiffAt ℝ m F (x, t)) :
    iteratedFDeriv ℝ m (fun y => F (y, t)) x =
      (iteratedFDeriv ℝ m F (x, t)).compContinuousLinearMap
        (fun _ => ContinuousLinearMap.inl ℝ X ℝ) := by
  let L := ContinuousLinearMap.inl ℝ X ℝ
  simpa [L] using iteratedFDeriv_trialAffine (F := F) (m := m) (x := x) L (0, t)
    (by simpa [L] using h)

private theorem slowSlice_contDiffAt {F : X × ℝ → ℝ} {m j : ℕ} {x : X} {t : ℝ}
    (h : ContDiffAt ℝ (m + j : ℕ) F (x, t)) :
    ContDiffAt ℝ j (fun s => iteratedFDeriv ℝ m (fun y => F (y, s)) x) t := by
  let A := ContinuousMultilinearMap.compContinuousLinearMapL (F := ℝ)
    (fun _ : Fin m => ContinuousLinearMap.inl ℝ X ℝ)
  have hJ : ContDiffAt ℝ j (iteratedFDeriv ℝ m F) (x, t) :=
    h.iteratedFDeriv_right (by rw [← Nat.cast_add, Nat.add_comm])
  refine (A.contDiff.contDiffAt.comp t
    (hJ.comp t (contDiffAt_const.prodMk contDiffAt_id))).congr_of_eventuallyEq ?_
  have hc : ContinuousAt (fun s : ℝ => (x, s)) t :=
    continuousAt_const.prodMk continuousAt_id
  filter_upwards [hc.eventually
    ((h.of_le (Nat.cast_le.mpr (Nat.le_add_right m j))).eventually (by simp))] with s hs
  exact slowSlice_eq hs

private def residualMixedDirections {m : ℕ} (v : Fin m → X) :
    (j : ℕ) → Fin (m + j) → X × ℝ
  | 0 => fun i => (v i, 0)
  | j + 1 => Fin.cons (0, 1) (residualMixedDirections v j)

private theorem iteratedDeriv_slowSlice_apply {F : X × ℝ → ℝ} {m j : ℕ} {x : X} {t : ℝ}
    (h : ContDiffAt ℝ (m + j : ℕ) F (x, t)) (v : Fin m → X) :
    iteratedDeriv j (fun s => iteratedFDeriv ℝ m (fun y => F (y, s)) x) t v =
      iteratedFDeriv ℝ (m + j) F (x, t) (residualMixedDirections v j) := by
  induction j generalizing t with
  | zero => rw [iteratedDeriv_zero, slowSlice_eq (m := m) h]; rfl
  | succ j ih =>
    let J := iteratedFDeriv ℝ (m + j) F
    have hd : DifferentiableAt ℝ J (x, t) :=
      (h.iteratedFDeriv_right (m := 1) (by
        rw [← Nat.cast_one, ← Nat.cast_add]
        exact_mod_cast (show 1 + (m + j) ≤ m + (j + 1) by omega))).differentiableAt_one
    have hl : HasDerivAt (fun s : ℝ => (x, s)) ((0, 1) : X × ℝ) t :=
      (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    let D := ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => X) ℝ v
    have hc := slowSlice_contDiffAt h
    have hv₀ : ContDiffAt ℝ 1 (iteratedFDeriv ℝ j
        (fun s => iteratedFDeriv ℝ m (fun y => F (y, s)) x)) t :=
      hc.iteratedFDeriv_right (by rw [← Nat.cast_one, ← Nat.cast_add, Nat.add_comm])
    have hv : DifferentiableAt ℝ (iteratedDeriv j
        (fun s => iteratedFDeriv ℝ m (fun y => F (y, s)) x)) t := by
      rw [show iteratedDeriv j (fun s => iteratedFDeriv ℝ m (fun y => F (y, s)) x) =
        (ContinuousMultilinearMap.apply ℝ _ _ (fun _ : Fin j => (1 : ℝ))) ∘
          iteratedFDeriv ℝ j (fun s => iteratedFDeriv ℝ m (fun y => F (y, s)) x) from
        funext fun _ => iteratedDeriv_eq_iteratedFDeriv]
      let M := ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => ℝ)
        (X [×m]→L[ℝ] ℝ) (fun _ => 1)
      exact (M.contDiff.contDiffAt.comp t hv₀).differentiableAt_one
    have he := (D.hasFDerivAt.comp_hasDerivAt t hv.hasDerivAt).deriv
    have heq : (fun s => iteratedDeriv j
        (fun r => iteratedFDeriv ℝ m (fun y => F (y, r)) x) s v) =ᶠ[𝓝 t]
          fun s => J (x, s) (residualMixedDirections v j) := by
      have hmap : ContinuousAt (fun s : ℝ => (x, s)) t :=
        continuousAt_const.prodMk continuousAt_id
      filter_upwards [hmap.eventually
        ((h.of_le (Nat.cast_le.mpr (Nat.le_succ (m + j)))).eventually (show ((↑(m + j) : ℕ∞) : ℕ∞ω) ≠ ((⊤ : ℕ∞) : ℕ∞ω) from
          fun he => ENat.natCast_ne_top _ (WithTop.coe_injective he)))] with s hs
      exact ih hs
    rw [iteratedDeriv_succ]
    change _ = iteratedFDeriv ℝ (m + j + 1) F (x, t) _
    rw [iteratedFDeriv_succ_apply_left]
    change D (deriv _ t) = _
    rw [← he]
    change deriv (fun s => iteratedDeriv j
      (fun r => iteratedFDeriv ℝ m (fun y => F (y, r)) x) s v) t = _
    rw [heq.deriv_eq]
    let L := ContinuousMultilinearMap.apply ℝ (fun _ : Fin (m + j) => X × ℝ) ℝ
      (residualMixedDirections v j)
    exact (L.hasFDerivAt.comp_hasDerivAt t (hd.hasFDerivAt.comp_hasDerivAt t hl)).deriv

private theorem norm_residualMixed_le {F : X × ℝ → ℝ} {m j : ℕ} {x : X} {t : ℝ}
    (h : ContDiffAt ℝ (m + j : ℕ) F (x, t)) :
    ‖iteratedDeriv j (fun s => iteratedFDeriv ℝ m (fun y => F (y, s)) x) t‖ ≤
      ‖iteratedFDeriv ℝ (m + j) F (x, t)‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _)
  intro v
  rw [iteratedDeriv_slowSlice_apply h]
  have hprod (k : ℕ) : (∏ i, ‖residualMixedDirections v k i‖) = ∏ i, ‖v i‖ := by
    induction k with
    | zero => simp [residualMixedDirections]
    | succ k ih =>
      have hcons : (fun i : Fin (m + k + 1) => ‖residualMixedDirections v (k + 1) i‖) =
          Fin.cons (α := fun _ => ℝ) ‖((0, 1) : X × ℝ)‖
            (fun i => ‖residualMixedDirections v k i‖) := by
        funext i
        refine Fin.cases ?_ (fun j => ?_) i <;>
          simp only [residualMixedDirections, Fin.cons_zero, Fin.cons_succ]
      change (∏ i : Fin (m + k + 1), (fun i => ‖residualMixedDirections v (k + 1) i‖) i) = _
      rw [hcons, Fin.prod_cons, ih, show ‖((0, 1) : X × ℝ)‖ = 1 by simp [Prod.norm_def], one_mul]
  exact (ContinuousMultilinearMap.le_opNorm _ _).trans_eq (by rw [hprod])

private theorem exists_contDiff_germ {F : ST × ℝ → ℝ} {q : Point} {n : ℕ}
    (h : ContDiffAt ℝ n F q) :
    ∃ G : Point → ℝ, ContDiff ℝ n G ∧ G =ᶠ[𝓝 q] F := by
  obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.mp (h.eventually (by simp))
  let B : ContDiffBump q := ⟨r / 4, r / 2, by linarith, by linarith⟩
  refine ⟨fun z => B z * F z, contDiff_iff_contDiffAt.mpr fun z => ?_, ?_⟩
  · by_cases hz : z ∈ Metric.closedBall q B.rOut
    · exact B.contDiffAt.mul (hrB (Metric.mem_ball.mpr
        ((Metric.mem_closedBall.mp hz).trans_lt (by dsimp [B]; linarith))))
    · have he : (fun z => B z * F z) =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        filter_upwards [(isClosed_closedBall.isOpen_compl.mem_nhds hz : ∀ᶠ y in 𝓝 z, y ∉ closedBall q B.rOut)] with y hy
        have hy' : y ∉ Function.support B := by
          rw [B.support_eq]
          exact fun hm => hy (Metric.ball_subset_closedBall hm)
        rw [Function.notMem_support.mp hy', zero_mul]
      exact contDiffAt_const.congr_of_eventuallyEq he
  · filter_upwards [Metric.ball_mem_nhds q B.rIn_pos] with z hz
    rw [B.one_of_mem_closedBall (Metric.ball_subset_closedBall hz), one_mul]

/-- A joint finite jet bound gives a uniform Taylor estimate on spatial or
slow-time slices. The smoothness is only required locally along the scale
segment, even at its endpoints. -/
theorem norm_iteratedFDeriv_trialSlice_le_of_taylor_coeff_eq_zero
    {F : Point → ℝ} {s : Set ST} (hs : IsOpen s) {b H D : ℝ}
    (hb : 0 < b) (hH : H ∈ Icc 0 b) {x : ST} (hx : x ∈ s) {m : ℕ}
    (hF : ∀ y ∈ s, ∀ t ∈ Icc 0 b, ContDiffAt ℝ (m + 201 : ℕ) F (y, t))
    (hD : ∀ t ∈ Icc 0 b, ‖iteratedFDeriv ℝ (m + 201) F (x, t)‖ ≤ D)
    (hz : ∀ y ∈ s, ∀ j ≤ 200, trialTaylorCoeff (fun t => F (y, t)) j = 0) :
    ‖iteratedFDeriv ℝ m (fun y => F (y, H)) x‖ ≤ D / ((Nat.factorial 200 : ℕ) : ℝ) * H ^ (201 : ℕ) := by
  let A := fun t => iteratedFDeriv ℝ m (fun y => F (y, t)) x
  have hA t ht : ContDiffAt ℝ 201 A t := slowSlice_contDiffAt (hF x hx t ht)
  have hzA j (hj : j ≤ 200) : iteratedDeriv j A 0 = 0 := by
    obtain ⟨G, hG, hGF⟩ := exists_contDiff_germ (hF x hx 0 ⟨le_rfl, hb.le⟩)
    obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.mp hGF
    let s' := s ∩ Metric.ball x (r / 2)
    have ho : IsOpen s' := hs.inter isOpen_ball
    have hx' : x ∈ s' := ⟨hx, Metric.mem_ball_self (by linarith)⟩
    have he y (hy : y ∈ Metric.ball x (r / 2)) (t : ℝ) (ht : t ∈ Metric.ball 0 (r / 2)) :
        G (y, t) = F (y, t) :=
      hrB (Metric.mem_ball.mpr (by
        change max (dist y x) (dist t 0) < r
        exact max_lt ((Metric.mem_ball.mp hy).trans (by linarith))
          ((Metric.mem_ball.mp ht).trans (by linarith))))
    have hd y (hy : y ∈ s') : iteratedDeriv j (fun t => G (y, t)) 0 = 0 := by
      have heq : (fun t => G (y, t)) =ᶠ[𝓝 0] fun t => F (y, t) :=
        Filter.Eventually.mono (Metric.ball_mem_nhds (0 : ℝ) (by linarith)) (he y hy.2)
      rw [heq.iteratedDeriv_eq j]
      exact (div_eq_zero_iff.mp (hz y hy.1 j hj)).resolve_right
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j))
    have hAG : (fun t => iteratedFDeriv ℝ m (fun y => G (y, t)) x) =ᶠ[𝓝 0] A := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < r / 2 by linarith)] with t ht
      have hslice : (fun y => G (y, t)) =ᶠ[𝓝 x] fun y => F (y, t) :=
        Filter.Eventually.mono (Metric.ball_mem_nhds x (show 0 < r / 2 by linarith))
          (fun y hy => he y hy t ht)
      exact (hslice.iteratedFDeriv ℝ m).eq_of_nhds
    rw [← hAG.iteratedDeriv_eq j]
    exact iteratedDeriv_iteratedFDeriv_trial_zero ho
      (hG.of_le (by exact_mod_cast (show m + j ≤ m + 201 by omega))) hd hx'
  have hc : ContDiffOn ℝ (200 + 1 : ℕ) A (Icc 0 b) :=
    fun t ht => (hA t ht).contDiffWithinAt
  have hp : taylorWithinEval A 200 (Icc 0 b) 0 H = 0 := by
    rw [taylor_within_apply]
    apply Finset.sum_eq_zero
    intro j hj
    have hj' := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hb)
      ((hA 0 ⟨le_rfl, hb.le⟩).of_le (by exact_mod_cast hj'.trans (by decide : 200 ≤ 201)))
      ⟨le_rfl, hb.le⟩, hzA j hj', smul_zero]
  have hd t (ht : t ∈ Icc 0 b) : ‖iteratedDerivWithin 201 A (Icc 0 b) t‖ ≤ D := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hb) (hA t ht) ht]
    exact (norm_residualMixed_le (hF x hx t ht)).trans (hD t ht)
  have h := taylor_mean_remainder_bound hc hH hd
  rw [hp, sub_zero, sub_zero] at h
  exact h.trans_eq (div_mul_eq_mul_div _ _ _).symm

end Taylor

section Formal

variable {A J : Type*} [CommRing A] [Algebra ℚ A] [AddCommGroup J] [Module ℚ J]
local notation "Jet" => ℝ × (Fin 4 → ℝ) × (Fin 4 → Fin 4 → ℝ)

/-- Realization of the formal acoustic, drift and slow-wave components at one
independent angle and one centered spacetime point. -/
structure TrialResidualComponents (T : TrialFormalData A J)
    (ev : ℝ → ST → A →ₐ[ℚ] ℝ) (p : ℕ) (δ : ℝ) (f U : ℕ → A)
    (ψ : Point → ℝ) (u : ℕ → ST → ℝ) (θ : ℝ) (z : ST) (jet : J →+ Jet) : Prop where
  hBase : graphTrialAcoustic (2 / ((p : ℝ) - 1)) δ ψ (z, 0) = 0
  hJet : ∀ m, 0 < m → m ≤ 200 →
      trialDegreeJet δ (fun i ↦ (spacetimeBasisDirection i).1) trialChartDirection m (u m) z =
        jet (T.acousticJet (trialShiftedTime T.slowTime T.decay m) (f m))
  hLinear : ∀ j : J,
      graphTrialAcousticTaylorSeries (2 / ((p : ℝ) - 1)) δ (u 0) z 1 (fun _ ↦ jet j) =
        ev θ z (T.acousticLinear j)
  hTaylor : ∀ k, 2 ≤ k → k ≤ 200 → ∀ d : Fin k → J,
      graphTrialAcousticTaylorSeries (2 / ((p : ℝ) - 1)) δ (u 0) z k (fun i ↦ jet (d i)) =
        ev θ z (T.acousticTaylor k d)
  hDrift : ∀ k m, k + m < 200 →
      ev θ z (T.drift k m (fun i ↦ f (i.val + 1)) (T.angle (U m))) =
        ∑ i : Fin 4, trialTaylorCoeff (fun H ↦ graphTrialLiftedDriftCoeff δ
          (fun w ↦ ∑ m ∈ range (k + 1), w.2 ^ m * u m w.1) i (z, H)) k *
          trialDegreeField δ (spacetimeBasisDirection i).1 (trialChartDirection i)
            m (fun x ↦ ev θ x (T.angle (U m))) z
  hWave : ∀ k m, k + m + 2 ≤ 200 →
      let C := trialTaylorOperatorCoeff (graphTrialSlowWaveCoeffs (2 / ((p : ℝ) - 1)) δ ψ) k
      let D := fun i ↦ trialDegreeField δ (spacetimeBasisDirection i).1 (trialChartDirection i) m
      let u := fun x ↦ ev θ x (U m)
      ev θ z (T.slowWave k m (fun i ↦ f (i.val + 1)) (U m)) =
        (∑ i, ∑ j, C.principal z i j * D i (D j u) z) +
          (∑ i, C.first z i * D i u z) + C.zeroth z * u z


/-- Bounded centered polynomial jets yield the order-201 Taylor remainder
through 100 slow derivatives, using the formal correction equations. -/
theorem exists_centered_graphTrialResidual_taylor_bound
    {I : Type*} (T : TrialFormalData A J)
    (ev : I → ℝ → ST → A →ₐ[ℚ] ℝ) (p : ℕ) (δ : ℝ) (f U : ℕ → A)
    (ψ : I → Point → ℝ) (u : I → ℕ → ST → ℝ) (V : I → ℝ → Point → ℝ)
    (θ : I → ℝ) (jet : J →+ Jet)
    {s : Set ST} (hs : IsOpen s) {b R ε μ : ℝ}
    (hb : 0 < b) (hR : 0 ≤ R) (hε : 0 < ε) (hμ : 0 < μ)
    (hx : ∀ z ∈ s, ∀ H ∈ Icc 0 b, ‖(z, H)‖ ≤ R)
    (hG : ∀ i, ψ i = fun w => ∑ m ∈ range (200 + 1), w.2 ^ m * u i m w.1)
    (hV : ∀ i, V i = trialProfilePolynomial 200 (fun m t x => ev i t x (U m)))
    (hangle : ∀ i, ∀ m ≤ 200, ∀ t x,
      HasDerivAt (fun η => ev i η x (U m)) (ev i t x (T.angle (U m))) t ∧
      HasDerivAt (fun η => ev i η x (T.angle (U m))) (ev i t x (T.angle (T.angle (U m)))) t)
    (hu : ∀ i m, m ≤ 200 → ∀ z ∈ s, ContDiffAt ℝ 2 (u i m) z)
    (hUm : ∀ i m, m ≤ 200 → ∀ z ∈ s,
      ContDiffAt ℝ 202 (fun x => ev i (θ i) x (U m)) z)
    (hUθ : ∀ i m, m ≤ 200 → ∀ z ∈ s,
      ContDiffAt ℝ 201 (fun x => ev i (θ i) x (T.angle (U m))) z)
    (hgraph : ∃ C ≥ (0 : ℝ), ∀ i z, z ∈ s → ∀ H ∈ Icc 0 b,
      ContDiffAt ℝ 304 (ψ i) (z, H) ∧
        ∀ k ≤ 304, ‖iteratedFDeriv ℝ k (ψ i) (z, H)‖ ≤ C)
    (hprofile : ∃ C ≥ (0 : ℝ), ∀ i z, z ∈ s → ∀ H ∈ Icc 0 b,
      ContDiffAt ℝ 303 (fun q : AP => V i q.1.1 (q.1.2, q.2)) ((θ i, z), H) ∧
        ∀ k ≤ 303, ‖iteratedFDeriv ℝ k (fun q : AP => V i q.1.1 (q.1.2, q.2))
          ((θ i, z), H)‖ ≤ C)
    (hslope : ∀ i z, z ∈ s → ∀ H ∈ Icc 0 b, ε ≤ graphTrialSlope δ (ψ i) (z, H))
    (hmass : ∀ i z, z ∈ s → ∀ H ∈ Icc 0 b, μ ≤ graphTrialMassSq δ (ψ i) (z, H))
    (hreal : ∀ i z, z ∈ s → TrialResidualComponents T (ev i) p δ f U (ψ i) (u i) (θ i) z jet)
    (hOsc : T.angle (T.angle (U 0)) + U 0 ^ p = 0)
    (hFirst : U 1 = 0)
    (hLeadingDrift : ∀ k (c : Fin k → A), T.drift k 0 c (T.angle (U 0)) = 0)
    (hCorrection : ∀ m, 2 ≤ m → m ≤ 200 →
      T.angleLinearization p (U 0) (U m) =
        -(T.angle (U 0) * T.shiftedAcoustic (m - 1) (f (m - 1)) +
          T.lowerResidualCoeff p f U m)) :
    ∃ C ≥ (0 : ℝ), ∀ i z, z ∈ s → ∀ H ∈ Icc 0 b, ∀ m ≤ 100,
      ‖iteratedFDeriv ℝ m (fun y => graphTrialResidual p δ (ψ i) (V i) (θ i) (y, H)) z‖ ≤
        C * H ^ (201 : ℕ) := by
  let K := I × s × Icc (0 : ℝ) b
  let x (i : K) : Point := (i.2.1, i.2.2)
  let t (i : K) := θ i.1
  let g (i : K) := ψ i.1
  let v (i : K) := V i.1
  let W (i : K) (q : AP) := v i q.1.1 (q.1.2, q.2)
  let w : K → ℝ := fun _ => 0
  have hw : ∀ i, 0 ≤ w i := fun _ => le_rfl
  obtain ⟨C, hC, hCg⟩ := hgraph
  obtain ⟨D, hD, hDv⟩ := hprofile
  have hg : TrialJetComparison x w (301 + 3) g g := by
    refine ⟨fun i => (hCg i.1 _ i.2.1.property _ i.2.2.property).1,
      fun i => (hCg i.1 _ i.2.1.property _ i.2.2.property).1, ⟨C, hC, ?_⟩⟩
    intro i k hk
    have he := (hCg i.1 _ i.2.1.property _ i.2.2.property).2 k hk
    exact ⟨he, he, by simp [sub_self, w]⟩
  have hW : TrialJetComparison (fun i => ((t i, (x i).1), (x i).2)) w (301 + 2) W W := by
    refine ⟨fun i => (hDv i.1 _ i.2.1.property _ i.2.2.property).1,
      fun i => (hDv i.1 _ i.2.1.property _ i.2.2.property).1, ⟨D, hD, ?_⟩⟩
    intro i k hk
    have he := (hDv i.1 _ i.2.1.property _ i.2.2.property).2 k hk
    exact ⟨he, he, by simp [sub_self, w]⟩
  obtain ⟨hV₀, hV₁, hV₂⟩ := trialJetComparison_profileAngleSlices x t hw hW
  have hE := trialJetComparison_graphTrialResidual p δ hg hw hR
    (fun i => hx _ i.2.1.property _ i.2.2.property) hε hμ
    (fun i => ⟨hslope i.1 _ i.2.1.property _ i.2.2.property, hslope i.1 _ i.2.1.property _ i.2.2.property⟩)
    (fun i => ⟨hmass i.1 _ i.2.1.property _ i.2.2.property, hmass i.1 _ i.2.1.property _ i.2.2.property⟩)
    t hV₀ hV₁ hV₂
  obtain ⟨B, hB, hBb⟩ := hE.bounds
  refine ⟨B / ((Nat.factorial 200 : ℕ) : ℝ), div_nonneg hB (Nat.cast_nonneg _), ?_⟩
  intro i z hz H hH m hm
  apply norm_iteratedFDeriv_trialSlice_le_of_taylor_coeff_eq_zero hs hb hH hz
  · intro y hy r hr
    exact (hE.smooth_left (i, ⟨y, hy⟩, ⟨r, hr⟩)).of_le
      (Nat.cast_le.mpr (by omega : m + 201 ≤ 301))
  · intro r hr
    exact (hBb (i, ⟨z, hz⟩, ⟨r, hr⟩) (m + 201) (by omega)).1
  · intro y hy
    rw [hV i]
    have h₀ : ContDiffAt ℝ 304 (ψ i) (y, 0) := (hCg i y hy 0 ⟨le_rfl, hb.le⟩).1
    have hSlope : ContinuousAt (graphTrialSlope δ (ψ i)) (y, 0) := by
      apply (contDiffAt_const.add ((h₀.fderiv_right (m := 0) (by norm_num)).clm_apply
        (show ContDiffAt ℝ 0 (trialClockField δ 1 (fun _ : ST => (1, 0))) (y, 0) by
          unfold trialClockField
          fun_prop))).continuousAt
    have hS₀ : 0 < graphTrialSlope δ (ψ i) (y, 0) :=
      hε.trans_le (hslope i y hy 0 ⟨le_rfl, hb.le⟩)
    have hMass := (contDiffAt_graphTrialMassSq_finite (n := 0) (δ := δ)
      (contDiffAt_graphTrialVector_finite (h₀.of_le (by norm_num)) hS₀.ne')).continuousAt
    have hmap : ContinuousAt (fun r : ℝ => (y, r)) 0 :=
      continuousAt_const.prodMk continuousAt_id
    have hNear : ∀ᶠ H : ℝ in 𝓝 0,
        ContDiffAt ℝ (200 + 1 + 1 + 1 : ℕ∞ω) (ψ i) (y, H) ∧
        1 + acousticFieldDeriv (trialClockField δ 1 (fun _ => (1, 0))) (ψ i) (y, H) ≠ 0 ∧
        0 < graphTrialMassSq δ (ψ i) (y, H) := by
      filter_upwards [hmap.eventually ((h₀.of_le (show (200 + 1 + 1 + 1 : ℕ∞ω) ≤ 304 by norm_num)).eventually (by norm_num)),
        hmap.eventually (hSlope (isOpen_Ioi.mem_nhds hS₀)),
        hmap.eventually (hMass (isOpen_Ioi.mem_nhds
          (hμ.trans_le (hmass i y hy 0 ⟨le_rfl, hb.le⟩))))] with r hr hsr hmr
      exact ⟨hr, ne_of_gt hsr, hmr⟩
    let Q := hreal i y hy
    exact trialTaylorCoeff_graphTrialResidual_polynomial_eq_zero_of_corrections_of_profile_angles
      T (ev i) p δ f U (ψ i) (θ i) y 200 hNear (hangle i)
      (fun m hm => hUm i m hm y hy) (fun m hm => hUθ i m hm y hy)
      (u i) (hG i) (fun m hm => hu i m hm y hy) jet
      Q.hBase Q.hJet Q.hLinear Q.hTaylor Q.hDrift Q.hWave hOsc hFirst hLeadingDrift hCorrection

end Formal


section Smoothing

open MeasureTheory

variable {G W : Type*}
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasureSpace G] [BorelSpace G] [Measure.IsAddHaarMeasure (volume : Measure G)]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [MeasureSpace W] [BorelSpace W] [Measure.IsAddHaarMeasure (volume : Measure W)]

private theorem singleton_trialJetComparison {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x : X} {F : X → ℝ} {n : ℕ} (h : ContDiffAt ℝ n F x) :
    TrialJetComparison (fun _ : Unit => x) (fun _ => 0) n (fun _ => F) (fun _ => F) := by
  let C := ∑ k ∈ range (n + 1), ‖iteratedFDeriv ℝ k F x‖
  refine ⟨fun _ => h, fun _ => h, ⟨C, Finset.sum_nonneg (fun _ _ => norm_nonneg _), ?_⟩⟩
  intro i k hk
  have hC : ‖iteratedFDeriv ℝ k F x‖ ≤ C :=
    Finset.single_le_sum (f := fun l => ‖iteratedFDeriv ℝ l F x‖) (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  exact ⟨hC, hC, by simp⟩

private theorem contDiffAt_graphTrialResidual_of_joint {p : ℕ} {δ θ : ℝ} {q : Point}
    {g : Point → ℝ} {V : ℝ → Point → ℝ} {n : ℕ}
    (hg : ContDiffAt ℝ (n + 3 : ℕ) g q)
    (hv : ContDiffAt ℝ (n + 2 : ℕ) (fun r : AP => V r.1.1 (r.1.2, r.2)) ((θ, q.1), q.2))
    (hs : 0 < graphTrialSlope δ g q) (hm : 0 < graphTrialMassSq δ g q) :
    ContDiffAt ℝ n (graphTrialResidual p δ g V θ) q := by
  have hw : ∀ _ : Unit, (0 : ℝ) ≤ 0 := fun _ => le_rfl
  obtain ⟨h₀, h₁, h₂⟩ := trialJetComparison_profileAngleSlices
    (fun _ : Unit => q) (fun _ => θ) hw (singleton_trialJetComparison hv)
  exact (trialJetComparison_graphTrialResidual p δ (singleton_trialJetComparison hg) hw
    (norm_nonneg q) (fun _ => le_rfl) hs hm (fun _ => ⟨le_rfl, le_rfl⟩)
    (fun _ => ⟨le_rfl, le_rfl⟩) (fun _ => θ) h₀ h₁ h₂).smooth_left ()

private theorem contDiffAt_residualSmoothedGraph {base : G → ℝ} {f : ℕ → G → ℝ}
    (hb : Continuous base) (hf : ∀ l ∈ Finset.Icc 2 199, Continuous (f l))
    (L : ST →L[ℝ] G) (c : G) {q : Point} (hq : 0 < q.2) :
    ContDiffAt ℝ ∞ (trialGraphCoefficientOrbit L c (trialSmoothedGraph base f)) q := by
  have h := contDiffOn_trialSmoothedSum (insert 0 (Finset.Icc 2 199)) id
    (trialGraphCoefficient base f) (by
      intro l hl
      rcases Finset.mem_insert.mp hl with rfl | hl
      · simpa [trialGraphCoefficient] using hb
      · have hne : l ≠ 0 := by have := (Finset.mem_Icc.mp hl).1; omega
        simpa [trialGraphCoefficient, hne] using hf l hl)
  have ha : ContDiff ℝ ∞ (fun w : Point => (w.2, L w.1 + c)) := by fun_prop
  have hmem : (q.2, L q.1 + c) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set G) := ⟨hq, mem_univ _⟩
  have hh := (h.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hmem)).comp q ha.contDiffAt
  exact hh

private theorem contDiffAt_residualSmoothedWave {P : W → ℝ} {v : ℕ → W → ℝ}
    (hP : ContDiff ℝ ∞ P) (hv : ∀ l ∈ Finset.Icc 2 200, Continuous (v l))
    (L : ℝ × ST →L[ℝ] W) (c : W) {q : AP} (hq : 0 < q.2) :
    ContDiffAt ℝ ∞ (fun r : AP =>
      trialProfileCoefficientOrbit L c (trialSmoothedWave P v) r.1.1 (r.1.2, r.2)) q := by
  have h := contDiffOn_trialSmoothedSum (Finset.Icc 2 200) id v hv
  have ha : ContDiff ℝ ∞ (fun w : AP => L w.1 + c) := by fun_prop
  have hb := contDiff_snd.prodMk ha
  have hmem : (q.2, L q.1 + c) ∈ Ioi (0 : ℝ) ×ˢ (univ : Set W) := ⟨hq, mem_univ _⟩
  have hh := (h.contDiffAt ((isOpen_Ioi.prod isOpen_univ).mem_nhds hmem)).comp q hb.contDiffAt
  exact (hP.comp ha).contDiffAt.add hh

private def trialSpatialInclusion : Space →L[ℝ] Point :=
  (ContinuousLinearMap.inl ℝ ST ℝ).comp (ContinuousLinearMap.inr ℝ ℝ Space)

private theorem norm_trialSpatialInclusion : ‖trialSpatialInclusion‖ ≤ 1 :=
  (ContinuousLinearMap.opNorm_comp_le _ _).trans
    ((mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_inl_le_one ℝ ST ℝ)
      (norm_nonneg _)).trans (by simpa using ContinuousLinearMap.norm_inr_le_one ℝ ℝ Space))

private theorem norm_iteratedFDeriv_trialSpatial_le {F : Point → ℝ}
    {x : Space} {a H : ℝ} {m : ℕ} (h : ContDiffAt ℝ m F ((a, x), H)) :
    ‖iteratedFDeriv ℝ m (fun y => F ((a, y), H)) x‖ ≤
      ‖iteratedFDeriv ℝ m F ((a, x), H)‖ := by
  simpa [trialSpatialInclusion] using norm_iteratedFDeriv_trialAffine_le (F := F)
    (x := x) trialSpatialInclusion ((a, 0), H) norm_trialSpatialInclusion
    (by simpa [trialSpatialInclusion] using h)


variable {A J : Type*} [CommRing A] [Algebra ℚ A] [AddCommGroup J] [Module ℚ J]
local notation "Jet" => ℝ × (Fin 4 → ℝ) × (Fin 4 → Fin 4 → ℝ)

/-- Taylor cancellation for the unsmoothed polynomial and the order-400
smoothing theorem give order 201 for the actual independently clocked
smoothed residual through 100 spatial derivatives. -/
theorem exists_centered_graphTrialSmoothedResidual_spatial_decay
    {I : Type*} (T : TrialFormalData A J)
    (ev : I → ℝ → ST → A →ₐ[ℚ] ℝ) (p : ℕ) (δ : ℝ) (f U : ℕ → A)
    (θ : I → ℝ) (jet : J →+ Jet)
    (Lg : ST →L[ℝ] G) (Lv : ℝ × ST →L[ℝ] W) (cg : I → G) (cv : I → W)
    (base : G → ℝ) (corr : ℕ → G → ℝ) (P : W → ℝ) (wave : ℕ → W → ℝ)
    (hbC : ContDiff ℝ (1101 : ℕ) base)
    (hbB : ∀ k ≤ 1101, ∃ B : ℝ, ∀ r, ‖iteratedFDeriv ℝ k base r‖ ≤ B)
    (hfC : ∀ l ∈ Finset.Icc 2 199, ContDiff ℝ (1101 : ℕ) (corr l))
    (hfB : ∀ l ∈ Finset.Icc 2 199, ∀ k ≤ 1101, ∃ B : ℝ,
      ∀ r, ‖iteratedFDeriv ℝ k (corr l) r‖ ≤ B)
    (hPC : ContDiff ℝ ∞ P)
    (hvC : ∀ l ∈ Finset.Icc 2 200, ContDiff ℝ (1101 : ℕ) (wave l))
    (hvB : ∀ l ∈ Finset.Icc 2 200, ∀ k ≤ 1101, ∃ B : ℝ,
      ∀ r, ‖iteratedFDeriv ℝ k (wave l) r‖ ≤ B)
    {s : Set ST} (hs : IsOpen s) {b R ε μ : ℝ}
    (hb : 0 < b) (hb₁ : b ≤ 1) (hR : 0 ≤ R) (hε : 0 < ε) (hμ : 0 < μ)
    (hx : ∀ z ∈ s, ∀ H ∈ Icc 0 b, ‖(z, H)‖ ≤ R)
    (u : I → ℕ → ST → ℝ)
    (hangle : ∀ i, ∀ m ≤ 200, ∀ t x,
      HasDerivAt (fun η => ev i η x (U m)) (ev i t x (T.angle (U m))) t ∧
      HasDerivAt (fun η => ev i η x (T.angle (U m))) (ev i t x (T.angle (T.angle (U m)))) t)
    (hu : ∀ i m, m ≤ 200 → ∀ z ∈ s, ContDiffAt ℝ 2 (u i m) z) :
    let Χ := trialUnsmoothedSum (insert 0 (Finset.Icc 2 199)) id (trialGraphCoefficient base corr)
    let Z := fun H r => P r + trialUnsmoothedSum (Finset.Icc 2 200) id wave H r
    let ψ i := trialGraphCoefficientOrbit Lg (cg i) Χ
    let V i := trialProfileCoefficientOrbit Lv (cv i) Z
    let gs i := trialGraphCoefficientOrbit Lg (cg i) (trialSmoothedGraph base corr)
    let vs i := trialProfileCoefficientOrbit Lv (cv i) (trialSmoothedWave P wave)
    (∀ i, ψ i = fun w => ∑ m ∈ range (200 + 1), w.2 ^ m * u i m w.1) →
    (∀ i, V i = trialProfilePolynomial 200 (fun m t x => ev i t x (U m))) →
    (hUm : ∀ i m, m ≤ 200 → ∀ z ∈ s,
      ContDiffAt ℝ 202 (fun x => ev i (θ i) x (U m)) z) →
    (hUθ : ∀ i m, m ≤ 200 → ∀ z ∈ s,
      ContDiffAt ℝ 201 (fun x => ev i (θ i) x (T.angle (U m))) z) →
    (hgraph : ∃ C ≥ (0 : ℝ), ∀ i z, z ∈ s → ∀ H ∈ Icc 0 b,
      ContDiffAt ℝ 304 (ψ i) (z, H) ∧
        ∀ k ≤ 304, ‖iteratedFDeriv ℝ k (ψ i) (z, H)‖ ≤ C) →
    (hprofile : ∃ C ≥ (0 : ℝ), ∀ i z, z ∈ s → ∀ H ∈ Icc 0 b,
      ContDiffAt ℝ 303 (fun q : AP => V i q.1.1 (q.1.2, q.2)) ((θ i, z), H) ∧
        ∀ k ≤ 303, ‖iteratedFDeriv ℝ k (fun q : AP => V i q.1.1 (q.1.2, q.2))
          ((θ i, z), H)‖ ≤ C) →
    (hslope : ∀ i z, z ∈ s → ∀ H ∈ Icc 0 b, ε ≤ graphTrialSlope δ (ψ i) (z, H)) →
    (hmass : ∀ i z, z ∈ s → ∀ H ∈ Icc 0 b, μ ≤ graphTrialMassSq δ (ψ i) (z, H)) →
    (hreal : ∀ i z, z ∈ s → TrialResidualComponents T (ev i) p δ f U (ψ i) (u i) (θ i) z jet) →
    (hOsc : T.angle (T.angle (U 0)) + U 0 ^ p = 0) →
    (hFirst : U 1 = 0) →
    (hLeadingDrift : ∀ k (c : Fin k → A), T.drift k 0 c (T.angle (U 0)) = 0) →
    (hCorrection : ∀ m, 2 ≤ m → m ≤ 200 →
      T.angleLinearization p (U 0) (U m) =
        -(T.angle (U 0) * T.shiftedAcoustic (m - 1) (f (m - 1)) +
          T.lowerResidualCoeff p f U m)) →
    ∀ Ag Av : ℝ, 0 ≤ Ag → 0 ≤ Av →
    (∀ i y, (0, y) ∈ s → ∀ H ∈ Ioc 0 b, ∀ j m, j + m ≤ 103 →
      ‖iteratedFDeriv ℝ m (fun r => trialLogDerivative^[j] (fun h => Χ h r) H)
        (Lg (0, y) + cg i)‖ ≤ Ag) →
    (∀ i y, (0, y) ∈ s → ∀ H ∈ Ioc 0 b, ∀ j m, j + m ≤ 102 →
      ‖iteratedFDeriv ℝ m (fun r => trialLogDerivative^[j] (fun h => Z h r) H)
        (Lv (θ i, (0, y)) + cv i)‖ ≤ Av) →
    (∀ i y, (0, y) ∈ s → ∀ H ∈ Ioc 0 b, ε ≤ graphTrialSlope δ (gs i) ((0, y), H)) →
    (∀ i y, (0, y) ∈ s → ∀ H ∈ Ioc 0 b,
      ∀ᶠ q : Point in 𝓝 ((0, y), H), μ ≤ graphTrialMassSq δ (gs i) q ∧
        μ ≤ graphTrialMassSq δ (ψ i) q) →
    ∃ C ≥ (0 : ℝ), ∀ i y, (0, y) ∈ s → ∀ H ∈ Ioc 0 b, ∀ m ≤ 100,
      ‖iteratedFDeriv ℝ m (fun x => graphTrialResidual p δ (gs i) (vs i) (θ i) ((0, x), H)) y‖ ≤
        C * H ^ (201 : ℕ) := by
  dsimp only
  intro hG hV hUm hUθ hgraph hprofile hslope hmass hreal hOsc hFirst hLeadingDrift hCorrection
    Ag Av hAg hAv hglog hvlog hss hms
  let Χ := trialUnsmoothedSum (insert 0 (Finset.Icc 2 199)) id (trialGraphCoefficient base corr)
  let Z := fun H r => P r + trialUnsmoothedSum (Finset.Icc 2 200) id wave H r
  let ψ i := trialGraphCoefficientOrbit Lg (cg i) Χ
  let V i := trialProfileCoefficientOrbit Lv (cv i) Z
  let gs i := trialGraphCoefficientOrbit Lg (cg i) (trialSmoothedGraph base corr)
  let vs i := trialProfileCoefficientOrbit Lv (cv i) (trialSmoothedWave P wave)
  obtain ⟨B, hB, hBt⟩ := exists_centered_graphTrialResidual_taylor_bound
    T ev p δ f U ψ u V θ jet hs hb hR hε hμ hx hG hV hangle hu hUm hUθ hgraph hprofile
    hslope hmass hreal hOsc hFirst hLeadingDrift hCorrection
  let K := I × {y : Space // (0, y) ∈ s} × Ioc (0 : ℝ) b
  let kH (i : K) : ℝˣ := Units.mk0 i.2.2.val i.2.2.property.1.ne'
  let ky (i : K) : Space := i.2.1
  have hK (i : K) : (kH i : ℝ) ∈ Ioc 0 b := i.2.2.property
  have hK₀ (i : K) : (kH i : ℝ) ∈ Icc 0 b := ⟨(hK i).1.le, (hK i).2⟩
  obtain ⟨D, hD, hDt⟩ := exists_graphTrialResidual_trialSmoothed_error_bound p δ
    kH (fun _ => 0) ky (fun i => θ i.1) 100 (by decide)
    (fun i => ⟨(hK i).1, (hK i).2.trans hb₁⟩) hR
    (fun i => ((norm_snd_le ((0 : ℝ), ky i)).trans
      (norm_fst_le ((0, ky i), (kH i : ℝ)))).trans (hx _ i.2.1.property _ (hK₀ i)))
    hε hμ Lg Lv (fun i => cg i.1) (fun i => cv i.1)
    base corr P wave hbC hbB hfC hfB (hPC.of_le (by simp)) hvC hvB
    Ag Av hAg hAv (fun i j m hm => hglog i.1 _ i.2.1.property _ (hK i) j m hm)
    (fun i j m hm => hvlog i.1 _ i.2.1.property _ (hK i) j m hm)
    (fun i => ⟨hss i.1 _ i.2.1.property _ (hK i), hslope i.1 _ i.2.1.property _ (hK₀ i)⟩)
    (fun i => hms i.1 _ i.2.1.property _ (hK i))
  refine ⟨B + D, add_nonneg hB hD, ?_⟩
  intro i y hy H hH m hm
  let E := graphTrialResidual p δ (ψ i) (V i) (θ i)
  let Es := graphTrialResidual p δ (gs i) (vs i) (θ i)
  let i₀ : K := (i, ⟨y, hy⟩, ⟨H, hH⟩)
  have hD₀ : ‖iteratedFDeriv ℝ m (fun q : Point => Es (q.1, H * q.2) -
      E (q.1, H * q.2)) ((0, y), 1)‖ ≤ D * H ^ (400 : ℕ) := by
    have hzero : trialGraphTimeShift 0 = id := by
      funext q
      change q + (0 : Point) = q
      exact add_zero q
    simpa [i₀, kH, ky, Es, E, gs, vs, ψ, V, Χ, Z, hzero, Function.comp_def]
      using hDt i₀ m hm
  obtain ⟨Bg, _, hBg⟩ := hgraph
  obtain ⟨Bv, _, hBv⟩ := hprofile
  have hH₀ : H ∈ Icc 0 b := ⟨hH.1.le, hH.2⟩
  have hE : ContDiffAt ℝ 100 E ((0, y), H) :=
    contDiffAt_graphTrialResidual_of_joint
      ((hBg i _ hy _ hH₀).1.of_le (by norm_num)) ((hBv i _ hy _ hH₀).1.of_le (by norm_num))
      (hε.trans_le (hslope i _ hy _ hH₀)) (hμ.trans_le (hmass i _ hy _ hH₀))
  have hEs : ContDiffAt ℝ 100 Es ((0, y), H) := contDiffAt_graphTrialResidual_of_joint
    ((contDiffAt_residualSmoothedGraph hbC.continuous
      (fun l hl => (hfC l hl).continuous) Lg (cg i) hH.1).of_le (by simp))
    ((contDiffAt_residualSmoothedWave hPC (fun l hl => (hvC l hl).continuous)
      Lv (cv i) (q := ((θ i, (0, y)), H)) hH.1).of_le (by simp))
    (hε.trans_le (hss i y hy H hH)) (hμ.trans_le ((hms i y hy H hH).self_of_nhds.1))
  have hmap : ContDiffAt ℝ m (fun q : Point => (q.1, H * q.2)) ((0, y), 1) :=
    contDiffAt_fst.prodMk (contDiffAt_const.mul contDiffAt_snd)
  have heval : (fun q : Point => (q.1, H * q.2)) ((0, y), 1) = ((0, y), H) := by simp
  have hdiff₀ : ContDiffAt ℝ m (Es - E) ((fun q : Point => (q.1, H * q.2)) ((0, y), 1)) :=
    heval.symm ▸ (hEs.sub hE).of_le (Nat.cast_le.mpr hm)
  have hdiff := hdiff₀.comp ((0, y), 1) hmap
  have hsp : ‖iteratedFDeriv ℝ m (fun x : Space => Es ((0, x), H) - E ((0, x), H)) y‖ ≤
      D * H ^ (400 : ℕ) := by
    simpa only [Function.comp_apply, Pi.sub_apply, mul_one] using
      (norm_iteratedFDeriv_trialSpatial_le (a := 0) (H := 1) hdiff).trans hD₀
  let L := ContinuousLinearMap.inr ℝ ℝ Space
  have hEx : ContDiffAt ℝ m (fun z : ST => E (z, H)) (L y + 0) := by
    simpa [L, Function.comp_def] using (hE.of_le (Nat.cast_le.mpr hm)).comp (0, y)
      (contDiffAt_id.prodMk (contDiffAt_const (c := H)))
  have hsmall : ‖iteratedFDeriv ℝ m (fun x : Space => E ((0, x), H)) y‖ ≤
      B * H ^ (201 : ℕ) := by
    have ha := norm_iteratedFDeriv_trialAffine_le L 0 (ContinuousLinearMap.norm_inr_le_one ℝ ℝ Space) hEx
    exact (by simpa [L] using ha :
      ‖iteratedFDeriv ℝ m (fun x : Space => E ((0, x), H)) y‖ ≤
        ‖iteratedFDeriv ℝ m (fun z : ST => E (z, H)) (0, y)‖).trans
      (hBt i (0, y) hy H hH₀ m hm)
  have hEslice : ContDiffAt ℝ m (fun x : Space => Es ((0, x), H)) y :=
    (hEs.of_le (Nat.cast_le.mpr hm)).comp y
      ((contDiffAt_const.prodMk contDiffAt_id).prodMk contDiffAt_const)
  have hEslice₀ : ContDiffAt ℝ m (fun x : Space => E ((0, x), H)) y :=
    (hE.of_le (Nat.cast_le.mpr hm)).comp y
      ((contDiffAt_const.prodMk contDiffAt_id).prodMk contDiffAt_const)
  have hsimp : iteratedFDeriv ℝ m (fun x : Space => Es ((0, x), H) - E ((0, x), H)) y =
      iteratedFDeriv ℝ m (fun x : Space => Es ((0, x), H)) y -
      iteratedFDeriv ℝ m (fun x : Space => E ((0, x), H)) y :=
    iteratedFDeriv_sub_apply hEslice hEslice₀
  rw [hsimp] at hsp
  exact norm_le_pow_201_of_smoothing hH.1.le (hH.2.trans hb₁) hD hsmall hsp


/-- Evaluate the mollified wave polynomial in the lifted fast angle, with
the slow orbit included in the coefficient chart. -/
@[expose] noncomputable def graphTrialSpatialClockProfile (L : ℝ × ST →L[ℝ] W)
    (P : W → ℝ) (wave : ℕ → W → ℝ) (q : (ℝ × ℝ × ℝ) × ST) : ℝ :=
  trialSmoothedWave P wave q.1.2.1 (L (q.1.2.2, q.2))

private theorem norm_iteratedFDeriv_signed_residual_mul_le
    {S E : Space → ℝ} {D : Set Space} (ho : IsOpen D) {y : Space} (hy : y ∈ D)
    {H B M : ℝ} (hH : 0 < H) {m : ℕ}
    (hS : ContDiffOn ℝ 100 S D) (hE : ContDiffOn ℝ 100 E D) (hm : m ≤ 100)
    (hs : ∀ k ≤ 100, ‖iteratedFDeriv ℝ k S y‖ ≤ M)
    (he : ∀ k ≤ 100, ‖iteratedFDeriv ℝ k E y‖ ≤ B * H ^ (201 : ℕ)) :
    ‖iteratedFDeriv ℝ m (fun x => -(H ^ 2)⁻¹ * (S x * E x)) y‖ ≤
      (∑ i ∈ range (m + 1), (m.choose i : ℝ) * M * B) * H ^ (199 : ℕ) := by
  have hmul := norm_iteratedFDerivWithin_mul_le hS hE ho.uniqueDiffOn hy (Nat.cast_le.mpr hm)
  simp only [iteratedFDerivWithin_of_isOpen _ ho hy] at hmul
  have hprod : ContDiffAt ℝ m (fun x => S x * E x) y :=
    ((hS.mul hE).contDiffAt (ho.mem_nhds hy)).of_le (Nat.cast_le.mpr hm)
  rw [show (fun x => -(H ^ 2)⁻¹ * (S x * E x)) =
    (fun x => -(H ^ 2)⁻¹ • (S x * E x)) from rfl,
    iteratedFDeriv_const_smul_apply' hprod, norm_smul, norm_neg,
    Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg H))]
  refine (mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr (sq_nonneg H))).trans ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  have hjm := (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hm
  have ht := mul_le_mul (mul_le_mul_of_nonneg_left (hs j hjm) (Nat.cast_nonneg (m.choose j)))
    (he (m - j) ((Nat.sub_le _ _).trans hm)) (norm_nonneg _)
    (mul_nonneg (Nat.cast_nonneg (m.choose j)) ((norm_nonneg _).trans (hs j hjm)))
  have hpow : (H ^ 2)⁻¹ * H ^ (201 : ℕ) = H ^ (199 : ℕ) := by
    rw [show (201 : ℕ) = 2 + 199 by decide, pow_add, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ hH.ne'), one_mul]
  calc
    _ ≤ (H ^ 2)⁻¹ * ((m.choose j : ℝ) * M * (B * H ^ (201 : ℕ))) :=
      mul_le_mul_of_nonneg_left ht (inv_nonneg.mpr (sq_nonneg H))
    _ = _ := by rw [← hpow]; ring

private theorem exists_graphTrialPhysicalDecay_of_centered
    {p : ℕ} (hp : 1 < p) {h δ t₀ b : ℝ} (hh : 0 < h) (ht₀ : 0 ≤ t₀)
    {D : Set Space} (ho : IsOpen D)
    (Lg : ST →L[ℝ] G) (Lv : ℝ × ST →L[ℝ] W)
    (base : G → ℝ) (corr : ℕ → G → ℝ) (P : W → ℝ) (wave : ℕ → W → ℝ)
    (ref : ST → ℝ) (href : ContDiff ℝ ∞ ref)
    (hb : Continuous base) (hc : ∀ l ∈ Finset.Icc 2 199, Continuous (corr l))
    (hP : ContDiff ℝ ∞ P) (hv : ∀ l ∈ Finset.Icc 2 200, Continuous (wave l))
    (hH : ∀ a > t₀, acousticScale h δ a ∈ Ioc 0 b)
    {B : ℝ} (hB : 0 ≤ B) :
    let g := graphTrialSmoothedOrbit Lg base corr
    let ψ := graphTrialPatched h δ ref g
    let S := fun a y => physicalGraphSigma p ψ (a, y) ^ (1 / 2 : ℝ)
    let V := graphTrialSpatialClockProfile Lv P wave
    (∀ z ∈ Ioi t₀ ×ˢ D, 0 < phaseGraphSlope 1 ψ z ∧ 0 < physicalGraphRadicand ψ z) →
    (∀ a > t₀, ∀ y ∈ D, 0 < graphTrialSlope δ
      (trialGraphCoefficientOrbit Lg (Lg (a, 0)) (trialSmoothedGraph base corr))
      ((0, y), acousticScale h δ a)) →
    (∃ M ≥ (0 : ℝ), ∀ a > t₀, ∀ y ∈ D, ∀ m ≤ 100,
      ‖iteratedFDeriv ℝ m (S a) y‖ ≤ M) →
    (∀ a > t₀, ∀ y ∈ D,
      ∀ᶠ q : Point in 𝓝 ((0, y), acousticScale h δ a),
        0 < graphTrialMassSq δ
          (trialGraphCoefficientOrbit Lg (Lg (a, 0)) (trialSmoothedGraph base corr)) q) →
    (∀ a > t₀, ∀ y ∈ D, ∀ m ≤ 100,
      ‖iteratedFDeriv ℝ m (fun x => graphTrialResidual p δ
        (trialGraphCoefficientOrbit Lg (Lg (a, 0)) (trialSmoothedGraph base corr))
        (trialProfileCoefficientOrbit Lv (Lv (0, (a, 0))) (trialSmoothedWave P wave))
        (acousticFastPhase h δ a) ((0, x), acousticScale h δ a)) y‖ ≤
          B * acousticScale h δ a ^ (201 : ℕ)) →
    ∃ C : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧ ∀ a > t₀, ∀ y ∈ D, ∀ m ≤ 100,
      ‖iteratedFDeriv ℝ m (fun x =>
        graphCorrectionTrialSource p ψ h δ (V ∘ graphTrialClock (0 : ℝ) h δ) (a, x)) y‖ ≤
          C m * acousticScale h δ a ^ (199 : ℕ) := by
  dsimp only
  intro hgeo hslope hSb hmass hsmall
  obtain ⟨M, hM, hMb⟩ := hSb
  let g := graphTrialSmoothedOrbit Lg base corr
  let ψ := graphTrialPatched h δ ref g
  let Q := graphTrialSpatialClockProfile Lv P wave
  let H := acousticScale h δ
  let θ := acousticFastPhase h δ
  have hpos a : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hg := contDiffOn_graphTrialSmoothedOrbit Lg hb hc
  have hclock : ContDiff ℝ ∞ (graphTrialClockRestriction h δ) := by
    exact contDiff_id.prodMk (contDiff_const.mul ((contDiff_const.mul contDiff_fst).exp))
  have hg₀ : ContDiff ℝ ∞ (g ∘ graphTrialClockRestriction h δ) := by
    apply contDiff_iff_contDiffAt.mpr
    intro z
    have hz : graphTrialClockRestriction h δ z ∈ univ ×ˢ Ioi (0 : ℝ) :=
      ⟨mem_univ _, hpos z.1⟩
    exact (hg.contDiffAt ((isOpen_univ.prod isOpen_Ioi).mem_nhds hz)).comp z hclock.contDiffAt
  have hψ : ContDiff ℝ ∞ ψ := href.add
    (contDiff_trialGraphPerturbation (n := (⊤ : ℕ∞)) (hg₀.sub href).contDiffOn)
  have hQ : ContDiffOn ℝ ∞ Q {q | 0 < q.1.2.1} := by
    intro q hq
    let L := fun r : (ℝ × ℝ × ℝ) × ST => ((r.1.2.2, r.2), r.1.2.1)
    have hL : ContDiff ℝ ∞ L := by unfold L; fun_prop
    have he := contDiffAt_residualSmoothedWave hP hv Lv 0 (q := L q) hq
    change ContDiffWithinAt ℝ ∞ (fun r : (ℝ × ℝ × ℝ) × ST =>
      trialSmoothedWave P wave r.1.2.1 (Lv (r.1.2.2, r.2))) _ q
    simpa [trialProfileCoefficientOrbit, L, Function.comp_def] using
      ((he.comp q hL.contDiffAt).contDiffWithinAt :
        ContDiffWithinAt ℝ ∞ _ {q | 0 < q.1.2.1} q)
  have hQat z : ContDiffAt ℝ ∞ Q (graphTrialClock (0 : ℝ) h δ z) := by
    have hopen : IsOpen ({q | 0 < q.1.2.1} : Set ((ℝ × ℝ × ℝ) × ST)) :=
      isOpen_Ioi.preimage (continuous_fst.snd.fst)
    exact hQ.contDiffAt (hopen.mem_nhds (hpos z.1))
  let gs a := trialGraphCoefficientOrbit Lg (Lg (a, 0)) (trialSmoothedGraph base corr)
  let vs a := trialProfileCoefficientOrbit Lv (Lv (0, (a, 0))) (trialSmoothedWave P wave)
  let F a x := graphTrialResidual p δ (gs a) (vs a) (θ a) ((0, x), H a)
  have hshiftG (a : ℝ) : g ∘ trialGraphTimeShift a = gs a := by
    funext q
    simp [g, gs, graphTrialSmoothedOrbit, trialGraphCoefficientOrbit, trialGraphTimeShift]
  let V := fun η q => Q (graphTrialProfileOrbit (0 : ℝ) η q)
  have hshiftV (a η : ℝ) : V η ∘ trialGraphTimeShift a = vs a η := by
    funext q
    simp only [V, Q, vs, Function.comp_apply, graphTrialProfileOrbit,
      graphTrialSpatialClockProfile, trialProfileCoefficientOrbit, trialGraphTimeShift, Prod.fst_add,
      Prod.snd_add, add_zero]
    rw [← map_add]
    simp
  have hF (a : ℝ) (ha : a > t₀) (x : Space) (hx : x ∈ D) :
      graphTrialClockResidual p (0 : ℝ) h δ ψ Q (graphTrialClock (0 : ℝ) h δ (a, x)) =
        F a x := by
    have hgeom := hgeo (a, x) ⟨ha, hx⟩
    rw [← graphTrialResidual_eq_clockResidual (0 : ℝ) hh href hg
      (ht₀.trans ha.le) hQ hgeom.1 hgeom.2]
    change graphTrialResidual p δ g V (θ a) ((a, x), H a) = _
    have ht : trialGraphTimeShift a ((0, x), H a) = ((a, x), H a) := by
      simp [trialGraphTimeShift]
    rw [← ht, graphTrialResidual_timeShift p a δ g V (θ a) _
      (by rw [hshiftG]; exact hmass a ha x hx), hshiftG]
    simp only [hshiftV, F]
  let S a x := physicalGraphSigma p ψ (a, x) ^ (1 / 2 : ℝ)
  have hsource (a : ℝ) (ha : a > t₀) (x : Space) (hx : x ∈ D) :
      graphCorrectionTrialSource p ψ h δ (Q ∘ graphTrialClock (0 : ℝ) h δ) (a, x) =
        -(H a ^ 2)⁻¹ * (S a x * F a x) := by
    rw [graphCorrectionTrialSource_eq_clockResidual hp (0 : ℝ) hh (isOpen_Ioi.prod ho)
      hψ.contDiffOn (fun z hz => (hgeo z hz).2) (fun z hz => (hgeo z hz).1)
      (fun z _ => hQat z) (show (a, x) ∈ Ioi t₀ ×ˢ D from ⟨ha, hx⟩), hF a ha x hx]
  have hS : ∀ a > t₀, ContDiffOn ℝ 100 (S a) D := by
    intro a ha x hx
    have hz := hgeo (a, x) ⟨ha, hx⟩
    have hσ := (contDiffAt_physicalGraphMass_sigma p (hψ.contDiffAt (x := (a, x))) hz.2 hz.1).2
    have hposσ : 0 < physicalGraphSigma p ψ (a, x) :=
      mul_pos (mul_pos (Real.exp_pos _)
        (Real.rpow_pos_of_pos (div_pos (Real.sqrt_pos.2 hz.2) hz.1) _)) hz.1
    have hd : ContDiffAt ℝ ∞ (fun z => physicalGraphSigma p ψ z ^ (1 / 2 : ℝ)) (a, x) :=
      hσ.rpow_const_of_ne hposσ.ne'
    exact ((hd.comp x (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)).contDiffWithinAt
  let C m := ∑ j ∈ range (m + 1), (m.choose j : ℝ) * M * B
  refine ⟨C, fun m => Finset.sum_nonneg (fun _ _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hM) hB), ?_⟩
  intro a ha x hx m hm
  have heq : (fun y => graphCorrectionTrialSource p ψ h δ
      (Q ∘ graphTrialClock (0 : ℝ) h δ) (a, y)) =ᶠ[𝓝 x]
      fun y => -(H a ^ 2)⁻¹ * (S a y * F a y) :=
    Filter.Eventually.mono (ho.mem_nhds hx) (fun y hy => hsource a ha y hy)
  rw [(heq.iteratedFDeriv ℝ m).eq_of_nhds]
  apply norm_iteratedFDeriv_signed_residual_mul_le ho hx (hpos a) (hS a ha) ?_ hm
    (hMb a ha x hx) (hsmall a ha x hx)
  intro y hy
  have hq : 0 < H a := (hH a ha).1
  have hgs := contDiffAt_residualSmoothedGraph hb hc Lg (Lg (a, 0))
    (q := ((0, y), H a)) hq
  have hvs := contDiffAt_residualSmoothedWave hP hv Lv (Lv (0, (a, 0)))
    (q := ((θ a, (0, y)), H a)) hq
  have hm' := (hmass a ha y hy).self_of_nhds
  exact ((contDiffAt_graphTrialResidual_of_joint (n := 100)
    (hgs.of_le (by simp)) (hvs.of_le (by simp)) (hslope a ha y hy) hm').comp y
      ((contDiffAt_const.prodMk contDiffAt_id).prodMk contDiffAt_const)).contDiffWithinAt



/-- The actual signed graph correction source for the smoothed trial decays
as the 199th power of the physical scale through 100 spatial derivatives.
Both clocks are held fixed in each spatial slice. The formal correction
equations are used before convolution and before the clock evaluation. -/
theorem exists_graphTrialSmoothedCorrectionSource_spatial_decay
    (T : TrialFormalData A J) {p : ℕ} (hp : 1 < p)
    {h δ t₀ : ℝ} (hh : 0 < h) (ht₀ : 0 ≤ t₀)
    (ev : Ioi t₀ → ℝ → ST → A →ₐ[ℚ] ℝ) (f U : ℕ → A)
    (jet : J →+ Jet)
    (Lg : ST →L[ℝ] G) (Lv : ℝ × ST →L[ℝ] W)
    (base : G → ℝ) (corr : ℕ → G → ℝ) (P : W → ℝ) (wave : ℕ → W → ℝ)
    (ref : ST → ℝ) (href : ContDiff ℝ ∞ ref)
    (hbC : ContDiff ℝ (1101 : ℕ) base)
    (hbB : ∀ k ≤ 1101, ∃ B : ℝ, ∀ r, ‖iteratedFDeriv ℝ k base r‖ ≤ B)
    (hfC : ∀ l ∈ Finset.Icc 2 199, ContDiff ℝ (1101 : ℕ) (corr l))
    (hfB : ∀ l ∈ Finset.Icc 2 199, ∀ k ≤ 1101, ∃ B : ℝ,
      ∀ r, ‖iteratedFDeriv ℝ k (corr l) r‖ ≤ B)
    (hPC : ContDiff ℝ ∞ P)
    (hvC : ∀ l ∈ Finset.Icc 2 200, ContDiff ℝ (1101 : ℕ) (wave l))
    (hvB : ∀ l ∈ Finset.Icc 2 200, ∀ k ≤ 1101, ∃ B : ℝ,
      ∀ r, ‖iteratedFDeriv ℝ k (wave l) r‖ ≤ B)
    {s : Set ST} (hs : IsOpen s) {b R ε μ : ℝ}
    (hb : 0 < b) (hb₁ : b ≤ 1) (hR : 0 ≤ R) (hε : 0 < ε) (hμ : 0 < μ)
    (hx : ∀ z ∈ s, ∀ H ∈ Icc 0 b, ‖(z, H)‖ ≤ R)
    {D : Set Space} (ho : IsOpen D) (hD : ∀ y ∈ D, (0, y) ∈ s)
    (hH : ∀ a > t₀, acousticScale h δ a ∈ Ioc 0 b)
    (u : Ioi t₀ → ℕ → ST → ℝ)
    (hangle : ∀ i, ∀ m ≤ 200, ∀ t x,
      HasDerivAt (fun η => ev i η x (U m)) (ev i t x (T.angle (U m))) t ∧
      HasDerivAt (fun η => ev i η x (T.angle (U m))) (ev i t x (T.angle (T.angle (U m)))) t)
    (hu : ∀ i m, m ≤ 200 → ∀ z ∈ s, ContDiffAt ℝ 2 (u i m) z) :
    let θ := fun a : Ioi t₀ => acousticFastPhase h δ a
    let cg := fun a : Ioi t₀ => Lg (a, 0)
    let cv := fun a : Ioi t₀ => Lv (0, (a, 0))
    let Χ := trialUnsmoothedSum (insert 0 (Finset.Icc 2 199)) id (trialGraphCoefficient base corr)
    let Z := fun H r => P r + trialUnsmoothedSum (Finset.Icc 2 200) id wave H r
    let ψ i := trialGraphCoefficientOrbit Lg (cg i) Χ
    let V i := trialProfileCoefficientOrbit Lv (cv i) Z
    let gs i := trialGraphCoefficientOrbit Lg (cg i) (trialSmoothedGraph base corr)
    (∀ i, ψ i = fun w => ∑ m ∈ range (200 + 1), w.2 ^ m * u i m w.1) →
    (∀ i, V i = trialProfilePolynomial 200 (fun m t x => ev i t x (U m))) →
    (hUm : ∀ i m, m ≤ 200 → ∀ z ∈ s,
      ContDiffAt ℝ 202 (fun x => ev i (θ i) x (U m)) z) →
    (hUθ : ∀ i m, m ≤ 200 → ∀ z ∈ s,
      ContDiffAt ℝ 201 (fun x => ev i (θ i) x (T.angle (U m))) z) →
    (hgraph : ∃ C ≥ (0 : ℝ), ∀ i z, z ∈ s → ∀ H ∈ Icc 0 b,
      ContDiffAt ℝ 304 (ψ i) (z, H) ∧
        ∀ k ≤ 304, ‖iteratedFDeriv ℝ k (ψ i) (z, H)‖ ≤ C) →
    (hprofile : ∃ C ≥ (0 : ℝ), ∀ i z, z ∈ s → ∀ H ∈ Icc 0 b,
      ContDiffAt ℝ 303 (fun q : AP => V i q.1.1 (q.1.2, q.2)) ((θ i, z), H) ∧
        ∀ k ≤ 303, ‖iteratedFDeriv ℝ k (fun q : AP => V i q.1.1 (q.1.2, q.2))
          ((θ i, z), H)‖ ≤ C) →
    (hslope : ∀ i z, z ∈ s → ∀ H ∈ Icc 0 b, ε ≤ graphTrialSlope δ (ψ i) (z, H)) →
    (hmass : ∀ i z, z ∈ s → ∀ H ∈ Icc 0 b, μ ≤ graphTrialMassSq δ (ψ i) (z, H)) →
    (hreal : ∀ i z, z ∈ s → TrialResidualComponents T (ev i) p δ f U (ψ i) (u i) (θ i) z jet) →
    (hOsc : T.angle (T.angle (U 0)) + U 0 ^ p = 0) →
    (hFirst : U 1 = 0) →
    (hLeadingDrift : ∀ k (c : Fin k → A), T.drift k 0 c (T.angle (U 0)) = 0) →
    (hCorrection : ∀ m, 2 ≤ m → m ≤ 200 →
      T.angleLinearization p (U 0) (U m) =
        -(T.angle (U 0) * T.shiftedAcoustic (m - 1) (f (m - 1)) +
          T.lowerResidualCoeff p f U m)) →
    ∀ Ag Av : ℝ, 0 ≤ Ag → 0 ≤ Av →
    (∀ i y, (0, y) ∈ s → ∀ H ∈ Ioc 0 b, ∀ j m, j + m ≤ 103 →
      ‖iteratedFDeriv ℝ m (fun r => trialLogDerivative^[j] (fun h => Χ h r) H)
        (Lg (0, y) + cg i)‖ ≤ Ag) →
    (∀ i y, (0, y) ∈ s → ∀ H ∈ Ioc 0 b, ∀ j m, j + m ≤ 102 →
      ‖iteratedFDeriv ℝ m (fun r => trialLogDerivative^[j] (fun h => Z h r) H)
        (Lv (θ i, (0, y)) + cv i)‖ ≤ Av) →
    (∀ i y, (0, y) ∈ s → ∀ H ∈ Ioc 0 b, ε ≤ graphTrialSlope δ (gs i) ((0, y), H)) →
    (∀ i y, (0, y) ∈ s → ∀ H ∈ Ioc 0 b,
      ∀ᶠ q : Point in 𝓝 ((0, y), H), μ ≤ graphTrialMassSq δ (gs i) q ∧
        μ ≤ graphTrialMassSq δ (ψ i) q) →
    let g := graphTrialSmoothedOrbit Lg base corr
    let graph := graphTrialPatched h δ ref g
    let S := fun a y => physicalGraphSigma p graph (a, y) ^ (1 / 2 : ℝ)
    let W := graphTrialSpatialClockProfile Lv P wave
    (∀ z ∈ Ioi t₀ ×ˢ D, 0 < phaseGraphSlope 1 graph z ∧ 0 < physicalGraphRadicand graph z) →
    (∃ M ≥ (0 : ℝ), ∀ a > t₀, ∀ y ∈ D, ∀ m ≤ 100, ‖iteratedFDeriv ℝ m (S a) y‖ ≤ M) →
    ∃ C : ℕ → ℝ, (∀ m, 0 ≤ C m) ∧ ∀ a > t₀, ∀ y ∈ D, ∀ m ≤ 100,
      ‖iteratedFDeriv ℝ m (fun x =>
        graphCorrectionTrialSource p graph h δ (W ∘ graphTrialClock (0 : ℝ) h δ) (a, x)) y‖ ≤
          C m * acousticScale h δ a ^ (199 : ℕ) := by
  dsimp only
  intro hG hV hUm hUθ hgraph hprofile hslope hmass hreal hOsc hFirst hLeadingDrift hCorrection
    Ag Av hAg hAv hglog hvlog hss hms hgeo hSb
  obtain ⟨B, hB, hBt⟩ := exists_centered_graphTrialSmoothedResidual_spatial_decay
    T ev p δ f U (fun a => acousticFastPhase h δ a) jet
    Lg Lv (fun a => Lg (a, 0)) (fun a => Lv (0, (a, 0))) base corr P wave
    hbC hbB hfC hfB hPC hvC hvB hs hb hb₁ hR hε hμ hx u hangle hu
    hG hV hUm hUθ hgraph hprofile hslope hmass hreal hOsc hFirst hLeadingDrift hCorrection
    Ag Av hAg hAv hglog hvlog hss hms
  exact exists_graphTrialPhysicalDecay_of_centered hp hh ht₀ ho Lg Lv base corr P wave ref href
    hbC.continuous (fun l hl => (hfC l hl).continuous) hPC (fun l hl => (hvC l hl).continuous)
    hH hB hgeo
    (fun a ha y hy => hε.trans_le (hss ⟨a, ha⟩ y (hD y hy) _ (hH a ha)))
    hSb
    (fun a ha y hy => (hms ⟨a, ha⟩ y (hD y hy) _ (hH a ha)).mono
      (fun _ hq => hμ.trans_le hq.1))
    (fun a ha y hy m hm => hBt ⟨a, ha⟩ y (hD y hy) _ (hH a ha) m hm)

end Smoothing

end NLW
