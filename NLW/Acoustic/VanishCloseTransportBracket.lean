module

public import NLW.Acoustic.VanishCloseTransportCommutator

import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.VanishCloseTransportCommutator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The Hamilton brackets of the band tests

Section 8.9, (8.14): at a fixed scale the bracket of a Hamiltonian with the band test (8.33) splits
into the bracket with the carrier readouts, with the band weights held fixed, and the derivative of
the band weights. The band frequency is the scale times the root Hamiltonian, so the root
contributes no derivative of the weights. For the drift that derivative is the difference of the
material and the partial edge.

* `GraphJoinFailureSequence.bracket_root_bandTest`
* `GraphJoinFailureSequence.bracket_drift_bandTest`
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "PT" => ℝ × Space × Space
local notation "𝐞" => EuclideanSpace.basisFun (Fin 3) ℝ

/-- The Hamilton bracket against a covector `D` of phase space, for a Hamiltonian with
differential `P`. -/
private def bracketForm (P D : Space × Space →L[ℝ] ℝ) : ℝ :=
  ∑ i : Fin 3, (P (0, 𝐞 i) * D (𝐞 i, 0) - P (𝐞 i, 0) * D (0, 𝐞 i))

private theorem bracketForm_self (P : Space × Space →L[ℝ] ℝ) : bracketForm P P = 0 :=
  Finset.sum_eq_zero fun i _ ↦ by ring

private theorem bracketForm_add (P D E : Space × Space →L[ℝ] ℝ) :
    bracketForm P (D + E) = bracketForm P D + bracketForm P E := by
  simp only [bracketForm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change P (0, 𝐞 i) * (D (𝐞 i, 0) + E (𝐞 i, 0)) - P (𝐞 i, 0) * (D (0, 𝐞 i) + E (0, 𝐞 i)) = _
  ring

private theorem bracketForm_smul (P D : Space × Space →L[ℝ] ℝ) (c : ℝ) :
    bracketForm P (c • D) = c * bracketForm P D := by
  simp only [bracketForm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change P (0, 𝐞 i) * (c * D (𝐞 i, 0)) - P (𝐞 i, 0) * (c * D (0, 𝐞 i)) = _
  ring

private theorem bracketForm_smul_left (P D : Space × Space →L[ℝ] ℝ) (c : ℝ) :
    bracketForm (c • P) D = c * bracketForm P D := by
  simp only [bracketForm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change c * P (0, 𝐞 i) * D (𝐞 i, 0) - c * P (𝐞 i, 0) * D (0, 𝐞 i) = _
  ring

private theorem bracketForm_sum (P: Space × Space →L[ℝ] ℝ) (s : Finset ℕ)
    (D : ℕ → Space × Space →L[ℝ] ℝ) :
    bracketForm P (∑ j ∈ s, D j) = ∑ j ∈ s, bracketForm P (D j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [bracketForm]
  | insert j s hj ih => rw [Finset.sum_insert hj, Finset.sum_insert hj, bracketForm_add, ih]

/-- The complex bracket of two real symbols is the real bracket of their differentials. -/
private theorem transportBracket_eq {H f : PT → ℝ} {t : ℝ} {x : Space × Space}
    {P D : Space × Space →L[ℝ] ℝ} (hH : HasFDerivAt (fun w ↦ H (t, w)) P x)
    (hf : HasFDerivAt (fun w ↦ f (t, w)) D x) :
    vanishCloseTransportBracket H f (t, x) = (bracketForm P D : ℂ) := by
  have h₁ := (Complex.ofRealCLM.hasFDerivAt.comp x hH).fderiv
  have h₂ := (Complex.ofRealCLM.hasFDerivAt.comp x hf).fderiv
  change fderiv ℝ (fun w ↦ (H (t, w) : ℂ)) x = _ at h₁
  change fderiv ℝ (fun w ↦ (f (t, w) : ℂ)) x = _ at h₂
  unfold vanishCloseTransportBracket highSignedHamilton bracketForm
  simp only [h₁, h₂, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, Complex.ofReal_sum,
    Complex.ofReal_sub, Complex.ofReal_mul]

/-- A linear form on phase space through the coordinate covectors. -/
private theorem linear_eq_sum (D : Space × Space →L[ℝ] ℝ) (y ξ : Space) :
    D (y, ξ) = ∑ i : Fin 3, (y i * D (𝐞 i, 0) + ξ i * D (0, 𝐞 i)) := by
  have hy : D (y, 0) = ∑ i : Fin 3, y i * D (𝐞 i, 0) := by
    have h := congrArg (D ∘L ContinuousLinearMap.inl ℝ Space Space) ((𝐞).sum_repr y)
    rw [map_sum] at h
    exact h.symm.trans (Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, smul_eq_mul, EuclideanSpace.basisFun_repr]; rfl)
  have hξ : D (0, ξ) = ∑ i : Fin 3, ξ i * D (0, 𝐞 i) := by
    have h := congrArg (D ∘L ContinuousLinearMap.inr ℝ Space Space) ((𝐞).sum_repr ξ)
    rw [map_sum] at h
    exact h.symm.trans (Finset.sum_congr rfl fun i _ ↦ by
      rw [map_smul, smul_eq_mul, EuclideanSpace.basisFun_repr]; rfl)
  rw [show ((y, ξ) : Space × Space) = (y, 0) + (0, ξ) by simp, map_add, hy, hξ,
    ← Finset.sum_add_distrib]

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)
  {n : ℕ → ℝ} (hn : Tendsto n atTop atTop) {α : ℝ} (hα : 0 < α)
  (j₀ : ℕ) (w : ℕ → ℝ) (Q : WeylTestAmbient → ℝ) (m : ℕ)

/-- The band test on a slice, as a sum over the enlarged prefix. -/
private theorem bandTest_eq_prefix {t : ℝ} (ht : S.bandScale m t < 1) (y ξ : Space) :
    S.bandTest hn hα j₀ w Q m t y ξ = ∑ j ∈ S.bandPrefix hn hα j₀ m t,
      graphJoinBandTopCutoff (n j / (Real.log (1 / S.bandScale m t) / α)) *
        (logBandWeight graphJoinBandStep n w j (S.bandFrequency m t y ξ) *
          graphJoinCarrierProbe Q (S.bandPhase m t) (y, (n j)⁻¹ • (S.bandScale m t • ξ))) := by
  have hH : 0 < S.bandScale m t := mul_pos (S.k_pos _) (Real.exp_pos _)
  have hN : 0 < Real.log (1 / S.bandScale m t) / α :=
    div_pos (Real.log_pos ((lt_div_iff₀ hH).2 (by simpa using ht))) hα
  unfold bandTest logBandSymbol bandPrefix
  refine Finset.sum_subset
    (scaledNarrowWindowActive_subset_of_le (half_pos hH) (half_le_self hH.le)) fun j hj hj' ↦ ?_
  have hj₀ := (mem_scaledNarrowWindowActive.mp hj).1
  have hlt : narrowWindowB * (Real.log (1 / S.bandScale m t) / α) < n j := by
    by_contra h
    exact hj' (mem_scaledNarrowWindowActive.mpr ⟨hj₀, not_lt.mp h⟩)
  have hB : 0 ≤ narrowWindowB := by norm_num [narrowWindowB]
  rw [graph_join_log_band_cutoff_spec.2.2.2.2.2.1 _
    ((div_le_self hB (by norm_num : (1 : ℝ) ≤ 5)).trans ((le_div_iff₀ hN).2 hlt.le)), zero_mul]

/-- The derivative of a band weight in the band frequency. -/
private def weightSlope (n w : ℕ → ℝ) (j : ℕ) (k : ℝ) : ℝ :=
  deriv graphJoinBandStep ((k - n j) / w j) / w j -
    deriv graphJoinBandStep ((k - n (j + 1)) / w (j + 1)) / w (j + 1)

private theorem hasDerivAt_weight (n w : ℕ → ℝ) (j : ℕ) (k : ℝ) :
    HasDerivAt (logBandWeight graphJoinBandStep n w j) (weightSlope n w j k) k := by
  have h (i : ℕ) : HasDerivAt (fun k ↦ graphJoinBandStep ((k - n i) / w i))
      (deriv graphJoinBandStep ((k - n i) / w i) / w i) k := by
    have h₁ := ((hasDerivAt_id k).sub_const (n i)).div_const (w i)
    have h₂ := (graph_join_band_step_spec.1.differentiable (by simp)
      ((k - n i) / w i)).hasDerivAt.comp k h₁
    exact h₂.congr_deriv (by rw [mul_one_div])
  exact (h j).sub (h (j + 1))

private theorem bandEdge_eq_slope (r t : ℝ) (y ξ : Space) :
    S.bandEdge hn hα j₀ w Q m r t y ξ = ∑ j ∈ S.bandPrefix hn hα j₀ m t,
      graphJoinBandTopCutoff (n j / (Real.log (1 / S.bandScale m t) / α)) *
        (weightSlope n w j (S.bandFrequency m t y ξ) * (S.bandFrequency m t y ξ * r) *
          graphJoinCarrierProbe Q (S.bandPhase m t) (y, (n j)⁻¹ • (S.bandScale m t • ξ))) := by
  unfold bandEdge weightSlope
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The real symbol whose synthesis is `bandBracketAmplitude`. -/
@[expose] def bandBracketSymbol (χ : ℝ → ℝ) (p : ℝ → Space × Space → ℝ) (t : ℝ) (y ξ : Space) : ℝ :=
  χ t * ∑ j ∈ S.bandPrefix hn hα j₀ m t,
    graphJoinBandTopCutoff (n j / (Real.log (1 / S.bandScale m t) / α)) *
      (logBandWeight graphJoinBandStep n w j (S.bandFrequency m t y ξ) * ∑ i : Fin 3,
        let e := EuclideanSpace.basisFun (Fin 3) ℝ i
        let dQ := fderiv ℝ (Function.uncurry (fun x z ↦ graphJoinCarrierProbe Q (S.bandPhase m t) (x, z)))
          (y, (n j)⁻¹ • (S.bandScale m t • ξ))
        fderiv ℝ (p t) (y, ξ) (0, e) * dQ (e, 0) -
          fderiv ℝ (p t) (y, ξ) (e, 0) * dQ (0, (n j)⁻¹ • (S.bandScale m t • e)))

theorem bandBracketAmplitude_eq (χ : ℝ → ℝ) (p : ℝ → Space × Space → ℝ) :
    S.bandBracketAmplitude hn hα j₀ w Q m χ p = fun t ↦ highSignedShiftAmplitude 0
      (fun y ξ ↦ (S.bandBracketSymbol hn hα j₀ w Q m χ p t y ξ : ℂ)) := rfl

/-- The real band test, localized in time. -/
@[expose] def bandRealTest (χ : ℝ → ℝ) (p : PT) : ℝ :=
  χ p.1 * S.bandTest hn hα j₀ w Q m p.1 p.2.1 p.2.2

/-- The bracket of a Hamiltonian with the band test splits into the bracket with the readouts and
the derivative of the band weights along the Hamiltonian flow of the band frequency. -/
private theorem bracket_bandTest (hQ : ContDiff ℝ ∞ Q) (χ : ℝ → ℝ) {t : ℝ}
    (ht : χ t ≠ 0 → S.bandScale m t < 1) {H : PT → ℝ} {y ξ : Space}
    {P K : Space × Space →L[ℝ] ℝ} (hH : HasFDerivAt (fun x ↦ H (t, x)) P (y, ξ))
    (hK : HasFDerivAt (fun x : Space × Space ↦ S.bandFrequency m t x.1 x.2) K (y, ξ)) {r : ℝ}
    (hr : bracketForm P K = S.bandFrequency m t y ξ * r) :
    vanishCloseTransportBracket H (S.bandRealTest hn hα j₀ w Q m χ) (t, y, ξ) =
      ((S.bandBracketSymbol hn hα j₀ w Q m χ (fun t x ↦ H (t, x)) t y ξ +
        χ t * S.bandEdge hn hα j₀ w Q m r t y ξ : ℝ) : ℂ) := by
  by_cases hχ : χ t = 0
  · have hz : (fun x : Space × Space ↦ S.bandRealTest hn hα j₀ w Q m χ (t, x)) = fun _ ↦ 0 :=
      funext fun x ↦ by simp only [bandRealTest, hχ, zero_mul]
    have hf : HasFDerivAt (fun x : Space × Space ↦ S.bandRealTest hn hα j₀ w Q m χ (t, x))
        (0 : Space × Space →L[ℝ] ℝ) (y, ξ) := hz ▸ hasFDerivAt_const 0 _
    have h₀ : bracketForm P 0 = 0 := by simp [bracketForm]
    rw [transportBracket_eq hH hf, h₀]
    simp only [bandBracketSymbol, hχ, zero_mul, add_zero]
  have hH₁ := ht hχ
  let h := S.bandScale m t
  let k := S.bandFrequency m t y ξ
  let G := Function.uncurry (fun x z ↦ graphJoinCarrierProbe Q (S.bandPhase m t) (x, z))
  have hG : ContDiff ℝ ∞ G :=
    hQ.comp (contDiff_const.prodMk (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)))
  let T (j : ℕ) : Space × Space →L[ℝ] Space × Space :=
    (ContinuousLinearMap.fst ℝ Space Space).prod
      ((n j)⁻¹ • (h • ContinuousLinearMap.snd ℝ Space Space))
  let φ (j : ℕ) := graphJoinBandTopCutoff (n j / (Real.log (1 / h) / α))
  let D (j : ℕ) : Space × Space →L[ℝ] ℝ := (fderiv ℝ G (y, (n j)⁻¹ • (h • ξ))).comp (T j)
  have hP (j : ℕ) : HasFDerivAt (fun x : Space × Space ↦ graphJoinCarrierProbe Q (S.bandPhase m t)
      (x.1, (n j)⁻¹ • (h • x.2))) (D j) (y, ξ) :=
    (hG.differentiable (by simp) _).hasFDerivAt.comp (y, ξ) (T j).hasFDerivAt
  have hW (j : ℕ) : HasFDerivAt (fun x : Space × Space ↦
      logBandWeight graphJoinBandStep n w j (S.bandFrequency m t x.1 x.2))
      (weightSlope n w j k • K) (y, ξ) := by
    have h₁ := HasDerivAt.comp_hasFDerivAt (h₂ := logBandWeight graphJoinBandStep n w j)
      (f := fun x : Space × Space ↦ S.bandFrequency m t x.1 x.2) (y, ξ)
      (hasDerivAt_weight n w j k) hK
    exact h₁
  have hf : HasFDerivAt (fun x : Space × Space ↦ S.bandRealTest hn hα j₀ w Q m χ (t, x))
      (χ t • ∑ j ∈ S.bandPrefix hn hα j₀ m t, φ j •
        (logBandWeight graphJoinBandStep n w j k • D j +
          graphJoinCarrierProbe Q (S.bandPhase m t) (y, (n j)⁻¹ • (h • ξ)) •
            (weightSlope n w j k • K))) (y, ξ) := by
    have he : (fun x : Space × Space ↦ S.bandRealTest hn hα j₀ w Q m χ (t, x)) = fun x ↦
        χ t * ∑ j ∈ S.bandPrefix hn hα j₀ m t, φ j *
          (logBandWeight graphJoinBandStep n w j (S.bandFrequency m t x.1 x.2) *
            graphJoinCarrierProbe Q (S.bandPhase m t) (x.1, (n j)⁻¹ • (h • x.2))) :=
      funext fun x ↦ congrArg (χ t * ·) (S.bandTest_eq_prefix hn hα j₀ w Q m hH₁ x.1 x.2)
    rw [he]
    exact (HasFDerivAt.fun_sum fun j _ ↦ ((hW j).mul (hP j)).const_mul (φ j)).const_mul (χ t)
  rw [transportBracket_eq hH hf, bracketForm_smul, bracketForm_sum]
  congr 1
  rw [S.bandEdge_eq_slope hn hα j₀ w Q m, bandBracketSymbol, ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [bracketForm_smul, bracketForm_add, bracketForm_smul, bracketForm_smul, bracketForm_smul, hr]
  have hD : bracketForm P (D j) = ∑ i : Fin 3,
      (fderiv ℝ (fun x ↦ H (t, x)) (y, ξ) (0, 𝐞 i) * fderiv ℝ G (y, (n j)⁻¹ • (h • ξ)) (𝐞 i, 0) -
        fderiv ℝ (fun x ↦ H (t, x)) (y, ξ) (𝐞 i, 0) *
          fderiv ℝ G (y, (n j)⁻¹ • (h • ξ)) (0, (n j)⁻¹ • (h • 𝐞 i))) := by
    rw [hH.fderiv]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h₁ : T j (𝐞 i, 0) = (𝐞 i, 0) := by
      change (𝐞 i, (n j)⁻¹ • (h • (0 : Space))) = _
      rw [smul_zero, smul_zero]
    change P (0, 𝐞 i) * fderiv ℝ G _ (T j (𝐞 i, 0)) - P (𝐞 i, 0) * fderiv ℝ G _ (T j (0, 𝐞 i)) = _
    rw [h₁]
    rfl
  rw [hD]
  change φ j * (logBandWeight graphJoinBandStep n w j k * _ + _) =
    φ j * (logBandWeight graphJoinBandStep n w j k * _) + φ j * _
  ring

variable (hb : ∀ i j, ContDiff ℝ ∞ (S.metric (S.σ m) i j))
  (he : ∀ p (ξ : Space), 0 ≤ ∑ i, ∑ j, S.metric (S.σ m) i j p * (ξ i * ξ j))

include hb he

private theorem hasFDerivAt_bandFrequency_slice (t : ℝ) (x : Space × Space) :
    HasFDerivAt (fun x : Space × Space ↦ S.bandFrequency m t x.1 x.2)
      ((fderiv ℝ (fun p : PT ↦ S.bandFrequency m p.1 p.2.1 p.2.2) (t, x)).comp
        (ContinuousLinearMap.inr ℝ ℝ (Space × Space))) x :=
  ((S.contDiff_bandFrequency_joint m hb he).differentiable (by simp) (t, x)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right t x)

/-- Section 8.9: the root commutes with the band weights, so its bracket with the band test only
differentiates the carrier readouts. -/
theorem bracket_root_bandTest (hQ : ContDiff ℝ ∞ Q) (χ : ℝ → ℝ) (t : ℝ)
    (ht : χ t ≠ 0 → S.bandScale m t < 1) (y ξ : Space) :
    vanishCloseTransportBracket (vanishCloseRootSymbol (S.metric (S.σ m)))
      (S.bandRealTest hn hα j₀ w Q m χ) (t, y, ξ) =
        (S.bandBracketSymbol hn hα j₀ w Q m χ (S.bandRootHamiltonian m) t y ξ : ℂ) := by
  have hH : 0 < S.bandScale m t := mul_pos (S.k_pos _) (Real.exp_pos _)
  have hK := S.hasFDerivAt_bandFrequency_slice m hb he t (y, ξ)
  have hk (x : Space × Space) : S.bandFrequency m t x.1 x.2 =
      S.bandScale m t * vanishCloseRootSymbol (S.metric (S.σ m)) (t, x) :=
    narrowGapFrequency_radian_eq_graphMetricRoot _ hH.le _ _
  have hP : HasFDerivAt (fun x ↦ vanishCloseRootSymbol (S.metric (S.σ m)) (t, x))
      ((S.bandScale m t)⁻¹ • ((fderiv ℝ (fun p : PT ↦ S.bandFrequency m p.1 p.2.1 p.2.2)
        (t, y, ξ)).comp (ContinuousLinearMap.inr ℝ ℝ (Space × Space)))) (y, ξ) := by
    refine (hK.const_mul (S.bandScale m t)⁻¹).congr_of_eventuallyEq (.of_forall fun x ↦ ?_)
    change _ = (S.bandScale m t)⁻¹ * S.bandFrequency m t x.1 x.2
    rw [hk, inv_mul_cancel_left₀ hH.ne']
  have h := S.bracket_bandTest hn hα j₀ w Q m hQ χ ht hP hK (r := 0) (by
    rw [bracketForm_smul_left, bracketForm_self, mul_zero, mul_zero])
  rw [h]
  have hz : S.bandEdge hn hα j₀ w Q m 0 t y ξ = 0 := by
    rw [S.bandEdge_eq_slope hn hα j₀ w Q m]
    exact Finset.sum_eq_zero fun j _ ↦ by ring
  rw [hz, mul_zero, add_zero]
  rfl

/-- The derivative of the band frequency along the drift flow is the difference of its material
and partial logarithmic rates. -/
private theorem bracket_drift_frequency (hB : ContDiff ℝ ∞ (S.drift (S.σ m)))
    (hsym : ∀ p i j, S.metric (S.σ m) i j p = S.metric (S.σ m) j i p) (t : ℝ) (y ξ : Space)
    {P : Space × Space →L[ℝ] ℝ}
    (hP : HasFDerivAt (fun x ↦ vanishCloseDriftSymbol (S.drift (S.σ m)) (t, x)) P (y, ξ)) :
    bracketForm P ((fderiv ℝ (fun p : PT ↦ S.bandFrequency m p.1 p.2.1 p.2.2) (t, y, ξ)).comp
        (ContinuousLinearMap.inr ℝ ℝ (Space × Space))) =
      S.bandFrequency m t y ξ * (S.bandMaterialRate m t y ξ - S.bandPartialRate m t y ξ) := by
  let k := fun p : PT ↦ S.bandFrequency m p.1 p.2.1 p.2.2
  let A := fderiv ℝ k (t, y, ξ)
  let K : Space × Space →L[ℝ] ℝ := A.comp (ContinuousLinearMap.inr ℝ ℝ (Space × Space))
  let B := S.drift (S.σ m)
  have hk := (S.contDiff_bandFrequency_joint m hb he).differentiable (by simp) (t, y, ξ)
  have hpos : 0 < S.bandFrequency m t y ξ := S.bandFrequency_pos m he t y ξ
  let dB (i : Fin 3) : Space := fderiv ℝ B (t, y) (0, 𝐞 i)
  let η : Space := WithLp.toLp 2 fun i ↦ -∑ j, dB i j * ξ j
  have hη (i : Fin 3) : η i = -∑ j, dB i j * ξ j := rfl
  let x (s : ℝ) : Space := y + (s - t) • B (t, y)
  let ζ (s : ℝ) : Space := ξ + (s - t) • η
  have hs : HasDerivAt (fun s : ℝ ↦ s - t) 1 t := (hasDerivAt_id t).sub_const t
  have hxt : x t = y := by simp only [x, sub_self, zero_smul, add_zero]
  have hζt : ζ t = ξ := by simp only [ζ, sub_self, zero_smul, add_zero]
  have hx : HasDerivAt x (B (t, y)) t := by
    simpa only [one_smul] using (hs.smul_const (B (t, y))).const_add y
  have hζ : HasDerivAt ζ η t := by
    simpa only [one_smul] using (hs.smul_const η).const_add ξ
  have hmat := S.hasDerivAt_log_bandFrequency_material m (fun i j ↦ (hb i j).of_le (by simp)) hsym
    he (x := x) (ξ := ζ) (t := t) (by rw [hxt]; exact hx) (fun i ↦ by
      rw [hxt, hζt]
      exact (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).hasFDerivAt.comp_hasDerivAt t hζ)
  rw [hxt, hζt] at hmat
  have hcurve : HasDerivAt (fun s ↦ S.bandFrequency m s (x s) (ζ s)) (A (1, B (t, y), η)) t := by
    have hk' : HasFDerivAt k A (t, x t, ζ t) := by rw [hxt, hζt]; exact hk.hasFDerivAt
    exact hk'.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hx.prodMk hζ))
  have hpart : HasDerivAt (fun s ↦ S.bandFrequency m s y ξ) (A (1, 0, 0)) t := by
    have hk' : HasFDerivAt k A ((fun s : ℝ ↦ ((s, y, ξ) : PT)) t) := hk.hasFDerivAt
    exact hk'.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t ((y, ξ) : Space × Space)))
  have hlog := hcurve.log (by rw [hxt, hζt]; exact hpos.ne')
  rw [hxt, hζt] at hlog
  have h₁ : A (1, B (t, y), η) = S.bandFrequency m t y ξ * S.bandMaterialRate m t y ξ := by
    rw [hmat.unique hlog]
    field_simp
  have h₂ : A (1, 0, 0) = S.bandFrequency m t y ξ * S.bandPartialRate m t y ξ := by
    rw [bandPartialRate, hpart.deriv]
    field_simp
  have h₃ : K (B (t, y), η) =
      S.bandFrequency m t y ξ * (S.bandMaterialRate m t y ξ - S.bandPartialRate m t y ξ) := by
    change A (0, B (t, y), η) = _
    rw [mul_sub, ← h₁, ← h₂, ← map_sub]
    congr 1
    simp
  change bracketForm P K = _
  rw [← h₃, linear_eq_sum K]
  let hproj (i : Fin 3) : Space →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i
  have hBs : HasFDerivAt (fun z : Space × Space ↦ B (t, z.1))
      ((fderiv ℝ B (t, y)).comp ((0 : Space × Space →L[ℝ] ℝ).prod
        (ContinuousLinearMap.fst ℝ Space Space))) (y, ξ) := by
    have h₀ : HasFDerivAt (fun z : Space × Space ↦ ((t, z.1) : ℝ × Space))
        ((0 : Space × Space →L[ℝ] ℝ).prod (ContinuousLinearMap.fst ℝ Space Space)) (y, ξ) :=
      (hasFDerivAt_const t _).prodMk hasFDerivAt_fst
    have hB' : HasFDerivAt B (fderiv ℝ B (t, y)) ((fun z : Space × Space ↦ (t, z.1)) (y, ξ)) :=
      (hB.differentiable (by simp) (t, y)).hasFDerivAt
    exact hB'.comp (y, ξ) h₀
  have hterm (i : Fin 3) : HasFDerivAt (fun z : Space × Space ↦ B (t, z.1) i * z.2 i)
      (B (t, y) i • (hproj i).comp (ContinuousLinearMap.snd ℝ Space Space) +
        ξ i • (hproj i).comp ((fderiv ℝ B (t, y)).comp ((0 : Space × Space →L[ℝ] ℝ).prod
          (ContinuousLinearMap.fst ℝ Space Space)))) (y, ξ) := by
    have h₁ : HasFDerivAt (fun z : Space × Space ↦ B (t, z.1) i) _ (y, ξ) :=
      (hproj i).hasFDerivAt.comp (y, ξ) hBs
    have h₂ : HasFDerivAt (fun z : Space × Space ↦ z.2 i)
        ((hproj i).comp (ContinuousLinearMap.snd ℝ Space Space)) (y, ξ) :=
      ((hproj i).comp (ContinuousLinearMap.snd ℝ Space Space)).hasFDerivAt
    exact h₁.mul h₂
  have hsum : HasFDerivAt (fun x ↦ vanishCloseDriftSymbol (S.drift (S.σ m)) (t, x)) _ (y, ξ) :=
    HasFDerivAt.fun_sum (u := Finset.univ) fun (i : Fin 3) _ ↦ hterm i
  have hPe (v : Space × Space) : P v = ∑ j : Fin 3,
      (B (t, y) j * v.2 j + ξ j * (fderiv ℝ B (t, y) (0, v.1)) j) := by
    rw [hP.unique hsum]
    simp only [Fin.sum_univ_three]
    rfl
  have hB₀ : fderiv ℝ B (t, y) ((0 : ℝ), (0 : Space)) = 0 := map_zero _
  have hy (i : Fin 3) : P (0, 𝐞 i) = B (t, y) i := by
    rw [hPe, Finset.sum_eq_single i]
    · simp [EuclideanSpace.basisFun_apply, hB₀]
    · intro j _ hj
      simp [EuclideanSpace.basisFun_apply, hj, hB₀]
    · simp
  have hξ (i : Fin 3) : P (𝐞 i, 0) = ∑ j, dB i j * ξ j := by
    rw [hPe]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change B (t, y) j * (0 : Space) j + ξ j * dB i j = _
    rw [PiLp.zero_apply, mul_zero, zero_add, mul_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hy, hξ, hη]
  ring

/-- Section 8.9, (8.14): the bracket of the drift with the band test is the bracket with the carrier
readouts plus the difference of the material and partial edges. -/
theorem bracket_drift_bandTest (hQ : ContDiff ℝ ∞ Q) (hB : ContDiff ℝ ∞ (S.drift (S.σ m)))
    (hsym : ∀ p i j, S.metric (S.σ m) i j p = S.metric (S.σ m) j i p) (χ : ℝ → ℝ) (t : ℝ)
    (ht : χ t ≠ 0 → S.bandScale m t < 1) (y ξ : Space) :
    vanishCloseTransportBracket (vanishCloseDriftSymbol (S.drift (S.σ m)))
      (S.bandRealTest hn hα j₀ w Q m χ) (t, y, ξ) +
        (χ t * S.bandEdge hn hα j₀ w Q m (S.bandPartialRate m t y ξ) t y ξ : ℝ) =
      (S.bandBracketSymbol hn hα j₀ w Q m χ (S.bandDriftHamiltonian m) t y ξ : ℂ) +
        (χ t * S.bandEdge hn hα j₀ w Q m (S.bandMaterialRate m t y ξ) t y ξ : ℝ) := by
  have hproj (i : Fin 3) := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).contDiff (n := (∞ : ℕ∞ω))
  have hd : ContDiff ℝ ∞ (fun x : Space × Space ↦ vanishCloseDriftSymbol (S.drift (S.σ m)) (t, x)) :=
    ContDiff.sum fun i _ ↦ ((hproj i).comp (hB.comp (contDiff_const.prodMk contDiff_fst))).mul
      ((hproj i).comp contDiff_snd)
  have hP := (hd.differentiable (by simp) (y, ξ)).hasFDerivAt
  have h := S.bracket_bandTest hn hα j₀ w Q m hQ χ ht hP
    (S.hasFDerivAt_bandFrequency_slice m hb he t (y, ξ))
    (S.bracket_drift_frequency m hb he hB hsym t y ξ hP)
  have hE : S.bandEdge hn hα j₀ w Q m (S.bandMaterialRate m t y ξ - S.bandPartialRate m t y ξ) t y ξ =
      S.bandEdge hn hα j₀ w Q m (S.bandMaterialRate m t y ξ) t y ξ -
        S.bandEdge hn hα j₀ w Q m (S.bandPartialRate m t y ξ) t y ξ := by
    simp only [S.bandEdge_eq_slope hn hα j₀ w Q m, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h, hE, ← Complex.ofReal_add, ← Complex.ofReal_add]
  congr 1
  change S.bandBracketSymbol hn hα j₀ w Q m χ (S.bandDriftHamiltonian m) t y ξ + _ + _ = _
  ring

end GraphJoinFailureSequence

end NLW
