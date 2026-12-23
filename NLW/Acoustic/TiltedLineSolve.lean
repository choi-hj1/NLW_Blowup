module

public import NLW.Acoustic.OutwardFoliationWeak
public import NLW.Acoustic.TiltedLineCoefficient
public import NLW.Acoustic.TiltedLineCoercive
public import NLW.Acoustic.TiltedLinePullback
import all NLW.Acoustic.TimeLineOutwardContJetMul
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The outward Cauchy problem on tilted levels, on the ball

The continuation in the proof of Theorem 3(ii); Section 6.2, (6.6). The levels of the time function
`τ` above the initial level are brought to spheres by a change of variables of the cylinder. The
outward problem is solved there with the transported coefficients, and the solution is carried back.
Source and solution are weak jets; both changes of variables are the pullback of
`TiltedLinePullback`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "∂" => spacetimeBasisPartial
local notation "D" => timeLineOutwardContWordDeriv
local notation "Q" => TubeJetIndex (Fin 4)
local notation "Ω[" R "]" => SProd.sprod (Set.univ : Set ℝ) (Metric.ball (0 : Space) R)
local notation "μ[" R "]" =>
  volume.restrict (SProd.sprod (Set.univ : Set ℝ) (Metric.ball (0 : Space) R))

/-- The relation between a change of variables `Φ` of the cylinder over the ball
of radius `R` and a time function `τ` at the level `a`: the region `τ < a` is
carried to the ball of radius `√a`, and beyond it the square norm of the image
point is `τ`, also in a neighbourhood. -/
structure TiltedLineLevels (R a : ℝ) (Φ : ST → ST) (τ : ST → ℝ) : Prop where
  below : ∀ z ∈ Ω[R], τ z < a ↔ ‖(Φ z).2‖ < √a
  above : ∀ z ∈ Ω[R], a ≤ τ z → (fun z ↦ ‖(Φ z).2‖ ^ 2) =ᶠ[𝓝 z] τ

/-- The two conditions of the outward problem for the covector `dτ`: the
principal part is at most `-μ₀` and the energy form is at least `μ`. -/
@[expose] def TiltedLineCoerciveAt (c : Q → ST → ℝ) (τ : ST → ℝ) (μ₀ μ : ℝ) (z : ST) : Prop :=
  (∑ i, ∑ j, outwardFoliationSymmetrized c i j z * ∂ i τ z * ∂ j τ z ≤ -μ₀) ∧
  ∀ p : Fin 4 → ℝ, μ * ∑ i, p i ^ 2 ≤
    2 * (∑ i, ∑ j, outwardFoliationSymmetrized c i j z * ∂ i τ z * p j) ^ 2 -
      (∑ i, ∑ j, outwardFoliationSymmetrized c i j z * ∂ i τ z * ∂ j τ z) *
        ∑ i, ∑ j, outwardFoliationSymmetrized c i j z * p i * p j

/-- The source in the new variables: a weak jet composed with a change of
variables, with the zeroth entry identified. -/
private theorem exists_tiltedLine_source_pullback {k : ℕ} (hk : 2 ≤ k) {R : ℝ} {Φ Ψ : ST → ST}
    (h : TiltedLineStraightening R Φ Ψ) :
    ∃ C ≥ (0 : ℝ), ∀ t₀ : ℝ, 0 < t₀ → t₀ < R →
      ∀ U : AcousticSegmentJet k univ (Metric.ball (0 : Space) R),
      (∀ (a b : AcousticMultiIndex k) (i : Fin 4), a.IsSuccessor b i →
        AcousticSegmentIBP (Ω[R]) i (U a) (U b)) →
      (∀ᵐ z ∂μ[R], ‖z.2‖ < t₀ → U (AcousticMultiIndex.zero k) z = 0) →
      ∃ V : AcousticSegmentJet k univ (Metric.ball (0 : Space) R),
        (∀ (a b : AcousticMultiIndex k) (i : Fin 4), a.IsSuccessor b i →
          AcousticSegmentIBP (Ω[R]) i (V a) (V b)) ∧
        (∀ᵐ z ∂μ[R], V (AcousticMultiIndex.zero k) z = U (AcousticMultiIndex.zero k) (Φ z)) ∧
        ‖V‖ ≤ C * ‖U‖ := by
  obtain ⟨C, hC, hp⟩ := exists_tiltedLine_pullback hk h
  refine ⟨C, hC, fun t₀ ht₀ htR U hU h0 ↦ ?_⟩
  let c : Q → ST → ℝ := fun q _ ↦ if q = none then 1 else 0
  have hc (q : Q) (z : ST) : |c q z| ≤ 1 := by
    by_cases hq : q = none
    · simp [c, hq]
    · simp [c, hq]
  have hs (F : Q → ℝ) (z : ST) : ∑ q, c q z * F q = F none := by
    simp only [c, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  obtain ⟨V, hV, hVe, -, hVn⟩ := hp t₀ ht₀ htR U hU h0 c c 1 (fun q ↦ continuousOn_const)
    (fun q z _ ↦ hc q z) (fun q ↦ continuousOn_const) (fun q z _ ↦ hc q z) fun f _ z _ ↦
      (hs (fun q ↦ D (acousticTubeWord q) (f ∘ Φ) z) z).trans
        (hs (fun q ↦ D (acousticTubeWord q) f (Φ z)) (Φ z)).symm
  refine ⟨V, hV, ?_, hVn⟩
  filter_upwards [hVe] with z hz
  exact (hs (fun q ↦ V (acousticTubeJetMultiIndex hk q) z) z).symm.trans
    (hz.trans (hs (fun q ↦ U (acousticTubeJetMultiIndex hk q) (Φ z)) (Φ z)))

/-- The hypotheses of the outward problem on spheres for the transported
coefficients. -/
private theorem tiltedLine_transported {R a : ℝ} {Φ Ψ : ST → ST} {τ : ST → ℝ}
    (h : TiltedLineStraightening R Φ Ψ) (hl : TiltedLineLevels R a Φ τ) {M μ₀ μ : ℝ} (hM : 0 ≤ M)
    (hμ₀ : 0 < μ₀) (hμ : 0 < μ) :
    ∃ N ≥ (1 : ℝ), ∃ μ' > (0 : ℝ), ∀ c : Q → ST → ℝ, (∀ q, TiltedLineJetBound 40 M (Ω[R]) (c q)) →
      (∀ z ∈ Ω[R], a ≤ τ z → TiltedLineCoerciveAt c τ μ₀ μ z) →
      let c' := tiltedLineCoefficient Φ Ψ c
      (∀ q, TiltedLineJetBound 40 N (Ω[R]) (c' q)) ∧
      ∀ w ∈ Ω[R], √a ≤ ‖w.2‖ →
        (∑ i, ∑ j, outwardFoliationSymmetrized c' i j w * outwardFoliationCovector i w *
          outwardFoliationCovector j w ≤ -μ') ∧
        ∀ p : Fin 4 → ℝ, μ' * ∑ i, p i ^ 2 ≤
          2 * (∑ i, ∑ j, outwardFoliationSymmetrized c' i j w * outwardFoliationCovector i w *
            p j) ^ 2 -
          (∑ i, ∑ j, outwardFoliationSymmetrized c' i j w * outwardFoliationCovector i w *
            outwardFoliationCovector j w) *
              ∑ i, ∑ j, outwardFoliationSymmetrized c' i j w * p i * p j := by
  obtain ⟨N, hN1, hN⟩ := h.exists_coefficient_bound 40 hM
  obtain ⟨b, hb1, hb, -⟩ := h.symm.exists_coord_bound 0
  have hb0 : 0 < b := zero_lt_one.trans_le hb1
  refine ⟨N, hN1, min μ₀ (μ / (16 * b ^ 2)), lt_min hμ₀ (by positivity), fun c hc hco ↦
    ⟨hN c hc, fun w hw hwa ↦ ?_⟩⟩
  have hz := h.maps_symm hw
  have haz : a ≤ τ (Ψ w) := by
    refine not_lt.mp fun hlt ↦ ?_
    have h₁ := (hl.below _ hz).mp hlt
    rw [h.right_inv] at h₁
    linarith
  have hco' := hco _ hz haz
  have key := tiltedLine_coercive h.smooth h.smooth_symm h.left_inv h.right_inv (c := c) hb0 hμ.le
    (hl.above _ hz haz) (fun k i ↦ by
      rw [h.right_inv]
      have h₁ := (hb k i).2 0 le_rfl w hw
      rwa [norm_iteratedFDeriv_zero] at h₁) hco'.1 hco'.2
  rw [h.right_inv] at key
  refine ⟨key.1.trans (neg_le_neg (min_le_left _ _)), fun p ↦ ?_⟩
  exact (mul_le_mul_of_nonneg_right (min_le_right _ _)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans (key.2 p)

/-- Theorem 3(ii), and Section 6.2, (6.6): the forward Cauchy problem with vanishing data on the
levels of `τ`, on the cylinder over the ball. The coefficients have derivatives through order 40
bounded by `M`, and above the level `a` the covector `dτ` is spacelike with the constant `μ₀` and
has energy form at least `μ`. The source has order 40 and vanishes for `τ < a` and for `‖y‖ < ρ₀`;
the solution has order 41 and vanishes for `τ < a`. The constant depends only on `M`, `μ₀`, `μ` and
on the change of variables. -/
theorem exists_tiltedLine_ball_solution {R a ρ₀ : ℝ} {Φ Ψ : ST → ST} {τ : ST → ℝ}
    (h : TiltedLineStraightening R Φ Ψ) (hl : TiltedLineLevels R a Φ τ) (hρ₀ : 0 < ρ₀)
    (hρR : ρ₀ < R) (ha : 0 < a) (haR : a < R ^ 2) {M μ₀ μ : ℝ} (hM : 0 ≤ M) (hμ₀ : 0 < μ₀)
    (hμ : 0 < μ) :
    ∃ C ≥ (0 : ℝ), ∀ c : Q → ST → ℝ, (∀ q, TiltedLineJetBound 40 M (Ω[R]) (c q)) →
      (∀ z ∈ Ω[R], a ≤ τ z → TiltedLineCoerciveAt c τ μ₀ μ z) →
      ∀ G : AcousticSegmentJet 40 univ (Metric.ball (0 : Space) R),
        (∀ (a b : AcousticMultiIndex 40) (i : Fin 4), a.IsSuccessor b i →
          AcousticSegmentIBP (Ω[R]) i (G a) (G b)) →
        (∀ᵐ z ∂μ[R], ‖z.2‖ < ρ₀ → G (AcousticMultiIndex.zero 40) z = 0) →
        (∀ᵐ z ∂μ[R], τ z < a → G (AcousticMultiIndex.zero 40) z = 0) →
        ∃ V : AcousticSegmentJet 41 univ (Metric.ball (0 : Space) R),
          (∀ (a b : AcousticMultiIndex 41) (i : Fin 4), a.IsSuccessor b i →
            AcousticSegmentIBP (Ω[R]) i (V a) (V b)) ∧
          (∀ᵐ z ∂μ[R], ∑ q, c q z * V (acousticTubeJetMultiIndex (k := 41) (by decide) q) z =
            G (AcousticMultiIndex.zero 40) z) ∧
          (∀ b, ∀ᵐ z ∂μ[R], τ z < a → V b z = 0) ∧ ‖V‖ ≤ C * ‖G‖ := by
  have hR : 0 < R := hρ₀.trans hρR
  have hΩ : IsOpen (Ω[R]) := isOpen_univ.prod Metric.isOpen_ball
  have ht₀ : 0 < √a := Real.sqrt_pos.mpr ha
  have htR : √a < R := (Real.sqrt_lt' hR).mpr haR
  obtain ⟨N, hN1, μ', hμ', htr⟩ := tiltedLine_transported h hl hM hμ₀ hμ
  obtain ⟨C₁, hC₁, hsrc⟩ := exists_tiltedLine_source_pullback (k := 40) (by norm_num) h.symm
  obtain ⟨C₂, hC₂, hsol⟩ := exists_outwardFoliation_weak_solution (m := 40) (by norm_num)
    (by norm_num) hN1 hR hμ'
  obtain ⟨C₃, hC₃, hback⟩ := exists_tiltedLine_pullback (k := 41) (by norm_num) h
  obtain ⟨-, -, hqΦ, -⟩ := h.exists_eLpNorm_comp_le
  obtain ⟨-, -, hqΨ, -⟩ := h.symm.exists_eLpNorm_comp_le
  refine ⟨C₃ * (C₂ * C₁), by positivity, fun c hc hco G hG hG₀ hGa ↦ ?_⟩
  obtain ⟨hc', hpos⟩ := htr c hc hco
  set c' := tiltedLineCoefficient Φ Ψ c with hc'def
  -- the source in the new variables
  obtain ⟨H, hH, hHe, hHn⟩ := hsrc ρ₀ hρ₀ hρR G hG hG₀
  have hH₀ : ∀ᵐ w ∂μ[R], ‖w.2‖ < √a → H (AcousticMultiIndex.zero 40) w = 0 := by
    filter_upwards [hHe, hqΨ.ae hGa, ae_restrict_mem hΩ.measurableSet] with w h₁ h₂ hw hwa
    rw [h₁]
    refine h₂ ((hl.below _ (h.maps_symm hw)).mpr ?_)
    rwa [h.right_inv]
  -- the solution in the new variables
  obtain ⟨W, hW, hWe, hW₀, hWn⟩ := hsol (√a) ht₀ htR c' (fun q ↦ (hc' q).1)
    (fun q v hv z hz ↦ by
      rw [← Real.norm_eq_abs]
      exact (norm_timeLineOutwardContWordDeriv_le hΩ (hc' q).1 v hv hz).trans ((hc' q).2 _ hv z hz))
    (fun q z hz ↦ by
      rw [← norm_iteratedFDeriv_one]
      exact (hc' q).2 1 (by norm_num) z hz) hpos H hH hH₀
  -- the solution in the old variables
  have hbd {K : ℝ} {f : ST → ℝ} (hf : TiltedLineJetBound 40 K (Ω[R]) f) (z : ST) (hz : z ∈ Ω[R]) :
      |f z| ≤ K := by
    have h₁ := hf.2 0 (Nat.zero_le _) z hz
    rwa [norm_iteratedFDeriv_zero] at h₁
  obtain ⟨V, hV, hVe, hV₀, hVn⟩ := hback (√a) ht₀ htR W hW
    (hW₀ (AcousticMultiIndex.zero 41)) c c' (max M N) (fun q ↦ (hc q).1.continuousOn)
    (fun q z hz ↦ (hbd (hc q) z hz).trans (le_max_left _ _)) (fun q ↦ (hc' q).1.continuousOn)
    (fun q z hz ↦ (hbd (hc' q) z hz).trans (le_max_right _ _)) fun f hf z _ ↦ by
      rw [tiltedLine_operator_comp h.smooth c hf z]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [hc'def, tiltedLineCoefficient, h.left_inv]
  refine ⟨V, hV, ?_, fun b ↦ ?_, ?_⟩
  · filter_upwards [hVe, hqΦ.ae hWe, hqΦ.ae hHe] with z h₁ h₂ h₃
    rw [h₁, h₂, h₃, h.left_inv]
  · filter_upwards [hV₀ b, ae_restrict_mem hΩ.measurableSet] with z h₁ hz hza
    exact h₁ ((hl.below z hz).mp hza)
  · calc ‖V‖ ≤ C₃ * ‖W‖ := hVn
      _ ≤ C₃ * (C₂ * (C₁ * ‖G‖)) := mul_le_mul_of_nonneg_left
          (hWn.trans (mul_le_mul_of_nonneg_left hHn hC₂)) hC₃
      _ = _ := by ring

end NLW
