module

public import NLW.Acoustic.SeedTaperMoveGraph
public import NLW.Acoustic.SeedTaperSource
public import NLW.Acoustic.SeedTaperCorrection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The interior approximation from the traces at `κ = 1`

Proposition 4.3 and Corollary 4.4, in the order of the parameters of the paper: the number `m` of
derivatives and the smallness exponent `l`, then the position `M₁` of the taper, then the accuracy
`a` and the length `M'` of the logarithmic interval (`M₂` in the paper), then `ε`.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Cover" => Angles × ℝ × Space

namespace SeedTaperTraces

variable {ι K : Type*} {S : SeedTaperAtlas ι K} (T : SeedTaperTraces S)

/-- Corollary 4.4: the interior approximation. Assume the structure of the traces at `κ = 1`
(`SeedTaperTraces`), `3 < hi`, `0 < D` and `gap ≤ D`. For all `m` and `0 ≤ l` there is `M₁` with `m
+ l + 10 < M₁/D`, where `D` bounds the gap. For every accuracy `a` there are a logarithmic interval
of length `M' > M₁ + 1`, a bound for `ε`, the moving graphs, and an expansion `w` of the layer such
that, with `r₁ = -M₁ log(1/ε)`, for all smaller `ε`:

* the layer potential tapered between `r₁ + 1` and `r₁ + 3` is `O(ε^(4 + l))`
  with all derivatives through order `m` in the scaled null coordinate, the
  chart position and the angles;
* the source cutoff (one through `r₁ + 1/4`, zero from `r₁ + 1`) times the
  change of the model residual by the layer is `O(ε^a)` with all derivatives
  through order `m`;
* on the graphs this product is the difference of the cut residuals of the
  inward potential and of the approximation;
* there is a function on the angles, the null height and the sphere which is
  the layer potential in every chart and satisfies the bounds of a seed
  correction with the size `O(ε^(2 + l))`, with the factor `1 + ‖Ω‖` for the
  derivative along the clock. -/
theorem exists_interior_approximation {hi D : ℝ} (hhi : 3 < hi) (hD : 0 < D)
    (hΓ : ∀ k, ∀ q ∈ S.dom k, T.gap k q ≤ D) (m : ℕ) {l : ℝ} (hl : 0 ≤ l) :
    ∃ M₁ > 0, m + l + 10 < M₁ / D ∧ ∀ a : ℝ, 0 ≤ a → ∃ (M' : ℝ) (hM : 0 < M') (ε₀ : ℝ)
      (hε₀ : ε₀ < 1) (h : T.Small M' hi ε₀ hM (three_pos.trans hhi) hε₀), M₁ + 1 < M' ∧ 0 < ε₀ ∧
      let A := S.layer M' hi ε₀ hM (three_pos.trans hhi) hε₀
      let r₁ := fun i ↦ -M₁ * Real.log (A.eps i)⁻¹
      ∃ w, A.Good w ∧ ∃ ε₁ > 0,
        (∃ c ≥ (0 : ℝ), ∀ k, ∀ p : Lift, p.1.2 ∈ A.disk k →
          ContDiffAt ℝ ∞ (A.scaledLift h.graph.height
            (SeedTaperGraph.trace (C := h.coeff) 4 (h.coeff.seedPot w r₁)) k) p ∧
          LayerMovingJetLE m p (A.scaledLift h.graph.height
            (SeedTaperGraph.trace (C := h.coeff) 4 (h.coeff.seedPot w r₁)) k)
              (c * A.eps (A.base k) ^ (4 + l))) ∧
        (∃ c ≥ (0 : ℝ), ∀ k, A.eps (A.base k) ≤ ε₁ → ∀ z : Lift, z.1.2 ∈ A.disk k →
          ContDiffAt ℝ ∞ (A.scaledLift h.graph.height (h.coeff.cutErr w r₁) k) z ∧
          LayerMovingJetLE m z (A.scaledLift h.graph.height (h.coeff.cutErr w r₁) k)
              (c * A.eps (A.base k) ^ a)) ∧
        (∀ k, A.eps (A.base k) ≤ ε₁ → ∀ q ∈ A.dom k, ∀ L : {i // S.eps i ≤ ε₀} → ℝ,
          seedSourceCutoff (r₁ (A.base k)) q.1.1 * A.model L (fun k p ↦ h.graph.inward k p +
              A.chartLift h.graph.height (SeedTaperGraph.trace (C := h.coeff) 4
                (h.coeff.seedPot w r₁)) k p) k (h.graph.map k q) =
            seedSourceCutoff (r₁ (A.base k)) q.1.1 *
              A.model L h.graph.inward k (h.graph.map k q) - h.coeff.cutErr w r₁ k q) ∧
        ∃ Q : {i // S.eps i ≤ ε₀} → Cover → ℝ,
          (∃ c ≥ (0 : ℝ), ∀ i (Ω : Angles) (R low : ℝ),
            SeedCorrectionBounds (c * A.eps i ^ (2 + l)) (c * A.eps i ^ (2 + l) * (1 + ‖Ω‖))
              (A.eps i) R (A.radius i) low Ω (Q i)) ∧
          ∀ k (θ : Angles) (κ : ℝ) (v : UnitSphere),
            A.radius (A.base k) • (v : Space) ∈
              frameChartHemisphere (A.center k) (A.radius (A.base k)) →
            frameProjection (A.center k) (A.radius (A.base k) • (v : Space)) ∈ A.disk k →
            Q (A.base k) =ᶠ[𝓝 (θ, κ, (v : Space))] A.scaledLift h.graph.height
              (SeedTaperGraph.trace (C := h.coeff) 4 (h.coeff.seedPot w r₁)) k ∘
                A.coverChart k := by
  have hhi0 : 0 < hi := three_pos.trans hhi
  refine ⟨(m + l + 11) * D, by positivity, ?_, fun a ha ↦ ?_⟩
  · rw [mul_div_cancel_right₀ _ hD.ne']
    linarith only
  have hM₁ : 0 < (m + l + 11) * D := by positivity
  let M' := max ((m + l + 11) * D + 2) ((m + a + 1) * D)
  have hM : 0 < M' := lt_max_of_lt_left (by linarith only [hM₁])
  have hMa : m + a < M' / D := by
    rw [lt_div_iff₀ hD]
    refine lt_of_lt_of_le ?_ (le_max_right _ _)
    nlinarith only [hD]
  obtain ⟨ε₀, hε₀, hpos, h⟩ := T.exists_small M' hi hM hhi0
  refine ⟨M', hM, ε₀, hε₀, h, lt_of_lt_of_le (by linarith only) (le_max_left _ _), hpos, ?_⟩
  intro A r₁
  have hd : ∀ k, ∀ q ∈ A.dom k, 1 / 2 ≤ 1 + A.eps (A.base k) * h.coeff.speed k q := h.speed_le
  have hV : ∀ k, ∀ q ∈ A.dom k, 1 / 2 ≤ 1 + A.eps (A.base k) * h.coeff.velocity k q :=
    h.velocity_le
  have hgap : ∀ k, ∀ q ∈ A.dom k, h.coeff.gap k q ≤ D := fun k q hq ↦
    hΓ k.1 _ (trace_mem_dom T hq)
  have hr₁ (i) : r₁ i ≤ 0 := by
    change -((m + l + 11) * D) * Real.log (A.eps i)⁻¹ ≤ 0
    rw [neg_mul, neg_nonpos]
    exact mul_nonneg hM₁.le (Real.log_nonneg ((one_le_inv₀ (A.eps_pos i)).2 (A.eps_le_one i)))
  have hhi' : 3 < A.hi := hhi
  have hdiv : (m + l + 11) * D / D = m + l + 11 := mul_div_cancel_right₀ _ hD.ne'
  obtain ⟨w, hw, ε₁, hε₁, hdens, hsource⟩ := SeedTaperGraph.exists_cutErr_jet_le (g := h.graph)
    hD hM hd hV (fun _ ↦ rfl) hgap ha m hMa
  obtain ⟨b, hb⟩ := h.graph.height_good.2
  obtain ⟨s, hs⟩ := (SeedTaperGraph.trace_good (C := h.coeff) 4
    (SeedTaperCoeff.seedPot_good (C := h.coeff) hw r₁)).2
  obtain ⟨c, hc, hcorr⟩ := SeedTaperGraph.exists_seedCorrectionBounds (g := h.graph) hd hw
    (r₁ := r₁) hD hM₁ hl hgap (fun _ ↦ rfl) hhi' (by
      rw [hdiv]
      linarith only [Nat.cast_nonneg (α := ℝ) m])
  refine ⟨w, hw, ε₁, hε₁, SeedTaperGraph.exists_seedPot_jet_le (g := h.graph) hd hw hD hM₁ hl hgap
    (fun _ ↦ rfl) hhi' m (by rw [hdiv]; linarith only), hsource r₁ (fun i ↦ by
      linarith only [hr₁ i, hhi']), fun k hk q hq L ↦ ?_, fun i ↦ A.coverLift b s i,
      ⟨c, hc, fun i Ω R low ↦ hcorr b s hb hs i Ω R low⟩, fun k θ κ v hv hvd ↦ ?_⟩
  · exact SeedTaperGraph.cut_model_eq (g := h.graph) hd hw (fun i ↦ by
      linarith only [hr₁ i, hhi']) L hq ((by norm_num : (0 : ℝ) < 1 / 2).trans_le (hV k q hq)).ne'
        ((by norm_num : (0 : ℝ) < 1 / 4).trans_le (hdens k hk q hq)).ne'
  · exact SeedTaperAtlas.coverLift_eventuallyEq hb hs h.graph.height_good.reg
      (SeedTaperGraph.height_neg (g := h.graph) hd) θ κ hv hvd

end SeedTaperTraces

end NLW
