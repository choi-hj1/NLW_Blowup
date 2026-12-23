module

public import NLW.Scalar.Decay
public import NLW.Scalar.EncodedResidual
import Mathlib.Tactic.NormNum

/-! # Contraction in the source norm

The weighted coordinates provide a complete space. A bound on the image in
the coordinate half ball and a coordinate Lipschitz constant of at most
one quarter transfer the iteration to the source unit ball.
-/

public section

open Filter Function MeasureTheory Set
open scoped BigOperators Topology

namespace NLW

private theorem norm_multilinear_diagonal_sub_le {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {l : ℕ}
    (B : ContinuousMultilinearMap ℝ (fun _ : Fin l ↦ E) E) {x y : E}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖B (fun _ ↦ x) - B (fun _ ↦ y)‖ ≤ (l : ℝ) * ‖B‖ * ‖x - y‖ := by
  let X : Fin l → E := fun _ ↦ x
  let Y : Fin l → E := fun _ ↦ y
  have hmax : max ‖X‖ ‖Y‖ ≤ 1 :=
    max_le ((pi_norm_const_le x).trans hx) ((pi_norm_const_le y).trans hy)
  have hpow : max ‖X‖ ‖Y‖ ^ (l - 1) ≤ 1 :=
    pow_le_one₀ (le_max_of_le_left (norm_nonneg X)) hmax
  have hsub : ‖X - Y‖ ≤ ‖x - y‖ := pi_norm_const_le (x - y)
  calc
    ‖B X - B Y‖ ≤ ‖B‖ * (l : ℝ) * max ‖X‖ ‖Y‖ ^ (l - 1) * ‖X - Y‖ := by
      simpa only [Fintype.card_fin] using B.norm_image_sub_le X Y
    _ ≤ ‖B‖ * (l : ℝ) * 1 * ‖X - Y‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow
        (mul_nonneg (norm_nonneg B) (Nat.cast_nonneg l))) (norm_nonneg _)
    _ ≤ (l : ℝ) * ‖B‖ * ‖x - y‖ := by
      rw [mul_one, mul_comm ‖B‖ (l : ℝ)]
      exact mul_le_mul_of_nonneg_left hsub (mul_nonneg (Nat.cast_nonneg l) (norm_nonneg B))

/-- Half-unit size and quarter-unit difference bounds give a self-map and a
one-half difference estimate in the unit sublevel set of any function between
the coordinate norm and twice that norm. The fixed point has coordinate norm
at most one half and is unique in the given sublevel set. -/
theorem multilinear_contraction_on_unit_sublevel
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {p : ℕ}
    (N : E → ℝ) (R : E) (B : ∀ l : ℕ, ContinuousMultilinearMap ℝ (fun _ : Fin l ↦ E) E)
    (hN : ∀ u, ‖u‖ ≤ N u ∧ N u ≤ 2 * ‖u‖)
    (hsize : ‖R‖ + ∑ l ∈ Finset.Icc 2 p, ‖B l‖ ≤ 1 / 2)
    (hsmall : ∑ l ∈ Finset.Icc 2 p, (l : ℝ) * ‖B l‖ ≤ 1 / 4) :
    let Φ := fun x : E ↦ R - ∑ l ∈ Finset.Icc 2 p, B l (fun _ ↦ x)
    MapsTo Φ {x | N x ≤ 1} {x | N x ≤ 1} ∧
      (∀ x y, N x ≤ 1 → N y ≤ 1 → N (Φ x - Φ y) ≤ (1 / 2) * N (x - y)) ∧
      ∃ F, N F ≤ 1 ∧ ‖F‖ ≤ 1 / 2 ∧ IsFixedPt Φ F ∧
        ∀ G, N G ≤ 1 → IsFixedPt Φ G → G = F := by
  let s := Finset.Icc 2 p
  let P : E → E := fun x ↦ ∑ l ∈ s, B l (fun _ ↦ x)
  let Φ : E → E := fun x ↦ R - P x
  change MapsTo Φ {x | N x ≤ 1} {x | N x ≤ 1} ∧ _
  have himage {x : E} (hx : ‖x‖ ≤ 1) : ‖Φ x‖ ≤ 1 / 2 := by
    have hterm (l : ℕ) : ‖B l (fun _ ↦ x)‖ ≤ ‖B l‖ := by
      simpa only [Finset.prod_const_one, mul_one] using
        (B l).le_opNorm_mul_prod_of_le (b := fun _ ↦ 1) (fun _ ↦ hx)
    calc
      ‖Φ x‖ ≤ ‖R‖ + ‖P x‖ := norm_sub_le _ _
      _ ≤ ‖R‖ + ∑ l ∈ s, ‖B l‖ :=
        add_le_add_right (norm_sum_le_of_le _ fun l _ ↦ hterm l) _
      _ ≤ 1 / 2 := hsize
  have hmem {x : E} (hx : ‖x‖ ≤ 1 / 2) : N x ≤ 1 := by
    calc
      N x ≤ 2 * ‖x‖ := (hN x).2
      _ ≤ 2 * (1 / 2) := mul_le_mul_of_nonneg_left hx (by norm_num)
      _ = 1 := by norm_num
  have hlip {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
      ‖Φ x - Φ y‖ ≤ (1 / 4) * ‖x - y‖ := by
    have hsum : ‖P x - P y‖ ≤ (∑ l ∈ s, (l : ℝ) * ‖B l‖) * ‖x - y‖ := by
      dsimp only [P]
      rw [← Finset.sum_sub_distrib, Finset.sum_mul]
      exact norm_sum_le_of_le _ fun l _ ↦ norm_multilinear_diagonal_sub_le (B l) hx hy
    change ‖(R - P x) - (R - P y)‖ ≤ _
    rw [sub_sub_sub_cancel_left, norm_sub_rev]
    exact hsum.trans (mul_le_mul_of_nonneg_right hsmall (norm_nonneg _))
  refine ⟨fun {x} hx ↦ hmem (himage ((hN x).1.trans hx)), ?_, ?_⟩
  · intro x y hx hy
    change N (Φ x - Φ y) ≤ (1 / 2) * N (x - y)
    calc
      N (Φ x - Φ y) ≤ 2 * ‖Φ x - Φ y‖ := (hN _).2
      _ ≤ 2 * ((1 / 4) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (hlip ((hN x).1.trans hx) ((hN y).1.trans hy)) (by norm_num)
      _ = (1 / 2) * ‖x - y‖ := by rw [← mul_assoc]; norm_num
      _ ≤ (1 / 2) * N (x - y) := mul_le_mul_of_nonneg_left (hN _).1 (by norm_num)
  · obtain ⟨F, ⟨hF, heq⟩, huniq⟩ := existsUnique_multilinear_fixedPoint R B
      (hsize.trans (by norm_num)) (hsmall.trans_lt (by norm_num))
    have hfix : Φ F = F := heq.symm
    have hhalf : ‖F‖ ≤ 1 / 2 := hfix ▸ himage hF
    exact ⟨F, hmem hhalf, hhalf, hfix, fun G hG hfixG ↦
      huniq G ⟨(hN G).1.trans hG, hfixG.symm⟩⟩

/-- Vanishing residual and multilinear operator norms give the unit-sublevel
contraction and its unique fixed point for all sufficiently late parameters. -/
theorem eventually_multilinear_contraction_on_unit_sublevel
    {E : ℝ → Type*} [∀ t, NormedAddCommGroup (E t)] [∀ t, NormedSpace ℝ (E t)]
    [∀ t, CompleteSpace (E t)] {p : ℕ}
    (N : ∀ t, E t → ℝ) (R : ∀ t, E t)
    (B : ∀ t, ∀ l : ℕ, ContinuousMultilinearMap ℝ (fun _ : Fin l ↦ E t) (E t))
    (hN : ∀ᶠ t in atTop, ∀ u, ‖u‖ ≤ N t u ∧ N t u ≤ 2 * ‖u‖)
    (hR : Tendsto (fun t ↦ ‖R t‖) atTop (𝓝 0))
    (hB : ∀ l ∈ Finset.Icc 2 p, Tendsto (fun t ↦ ‖B t l‖) atTop (𝓝 0)) :
    ∀ᶠ t in atTop,
      let Φ := fun x : E t ↦ R t - ∑ l ∈ Finset.Icc 2 p, B t l (fun _ ↦ x)
      MapsTo Φ {x | N t x ≤ 1} {x | N t x ≤ 1} ∧
        (∀ x y, N t x ≤ 1 → N t y ≤ 1 → N t (Φ x - Φ y) ≤ (1 / 2) * N t (x - y)) ∧
        ∃ F, N t F ≤ 1 ∧ ‖F‖ ≤ 1 / 2 ∧ IsFixedPt Φ F ∧
          ∀ G, N t G ≤ 1 → IsFixedPt Φ G → G = F := by
  have hsum : Tendsto (fun t ↦ ∑ l ∈ Finset.Icc 2 p, ‖B t l‖) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.Icc 2 p) hB
  have hsize : Tendsto (fun t ↦ ‖R t‖ + ∑ l ∈ Finset.Icc 2 p, ‖B t l‖) atTop (𝓝 0) := by
    simpa only [zero_add] using hR.add hsum
  have hweighted (l : ℕ) (hl : l ∈ Finset.Icc 2 p) :
      Tendsto (fun t ↦ (l : ℝ) * ‖B t l‖) atTop (𝓝 0) := by
    simpa only [mul_zero] using (hB l hl).const_mul (l : ℝ)
  have hsmall : Tendsto (fun t ↦ ∑ l ∈ Finset.Icc 2 p, (l : ℝ) * ‖B t l‖) atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum (Finset.Icc 2 p) hweighted
  filter_upwards [hN, hsize.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num),
    hsmall.eventually_lt_const (show (0 : ℝ) < 1 / 4 by norm_num)] with t hNt hs hk
  exact multilinear_contraction_on_unit_sublevel (N t) (R t) (B t) hNt hs.le hk.le

/-- The nonlinear tail bounds of the late-space argument imply the same
contraction and fixed-point conclusions in the given unit sublevel sets. -/
theorem eventually_multilinear_contraction_on_unit_sublevel_of_nonproduct_bound
    {E : ℝ → Type*} [∀ t, NormedAddCommGroup (E t)] [∀ t, NormedSpace ℝ (E t)]
    [∀ t, CompleteSpace (E t)] {p : ℕ} {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ)
    (N : ∀ t, E t → ℝ) (R : ∀ t, E t)
    (B : ∀ t, ∀ l : ℕ, ContinuousMultilinearMap ℝ (fun _ : Fin l ↦ E t) (E t))
    (hN : ∀ᶠ t in atTop, ∀ u, ‖u‖ ≤ N t u ∧ N t u ≤ 2 * ‖u‖)
    (hR : Tendsto (fun t ↦ ‖R t‖) atTop (𝓝 0))
    (hB : ∀ l ∈ Finset.Icc 2 p, ∃ C : ℝ, ∀ᶠ t in atTop,
      ‖B t l‖ ≤ C * (⨆ a : Ioi t, nonproductWeight h δ l a)) :
    ∀ᶠ t in atTop,
      let Φ := fun x : E t ↦ R t - ∑ l ∈ Finset.Icc 2 p, B t l (fun _ ↦ x)
      MapsTo Φ {x | N t x ≤ 1} {x | N t x ≤ 1} ∧
        (∀ x y, N t x ≤ 1 → N t y ≤ 1 → N t (Φ x - Φ y) ≤ (1 / 2) * N t (x - y)) ∧
        ∃ F, N t F ≤ 1 ∧ ‖F‖ ≤ 1 / 2 ∧ IsFixedPt Φ F ∧
          ∀ G, N t G ≤ 1 → IsFixedPt Φ G → G = F := by
  refine eventually_multilinear_contraction_on_unit_sublevel N R B hN hR fun l hl ↦ ?_
  obtain ⟨C, hC⟩ := hB l hl
  have htail := tendsto_nonproduct_tail hh hδ (Finset.mem_Icc.mp hl).1
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hC
    (by simpa only [mul_zero] using htail.const_mul C)

/-- The source norm of a decoded coordinate lies between the coordinate norm
and twice that norm, using both source profiles on their common domain. -/
theorem sourceDecode_norm_bounds
    {μ : Measure (ℝ × Space)} {H f : ℝ → ℝ} {W : ℝ × Space → ℝ}
    (hH : Measurable H) (hf : Measurable f) (hW : Measurable W)
    (hpos : ∀ᵐ z ∂μ, 0 < H z.1 ∧ H z.1 < 1 ∧ 0 < W z) (u : Lp ℂ 2 μ) :
    ‖u‖ ≤ sourceX μ H f W (sourceDecode H f W u) ∧
      sourceX μ H f W (sourceDecode H f W u) ≤ 2 * ‖u‖ := by
  obtain ⟨⟨h0, hh⟩, hu, heq⟩ := sourceDecode_lp_rep hH hf hW hpos u
  have hnorm := (congrArg norm heq).symm.trans (norm_toLp_sourceEncode hu)
  rw [hnorm]
  exact sourceEncode_norm_bounds hpos h0 hh

/-- With the nonproduct tail estimates, the coordinate polynomial is a
self-map and a one-half contraction in the actual decoded source unit ball.
Its fixed point is unique in this ball and has coordinate norm at most one half. -/
theorem eventually_multilinear_contraction_on_source_unit_ball_of_nonproduct_bound
    {p : ℕ} {h δ : ℝ} {H f : ℝ → ℝ} {W : ℝ × Space → ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hH : Measurable H) (hf : Measurable f) (hW : Measurable W)
    (R : ∀ t, Lp ℂ 2 (sourceTailMeasure t))
    (B : ∀ t, ∀ l : ℕ, ContinuousMultilinearMap ℝ
      (fun _ : Fin l ↦ Lp ℂ 2 (sourceTailMeasure t)) (Lp ℂ 2 (sourceTailMeasure t)))
    (hpos : ∀ᶠ t in atTop, ∀ᵐ z ∂sourceTailMeasure t, 0 < H z.1 ∧ H z.1 < 1 ∧ 0 < W z)
    (hR : Tendsto (fun t ↦ ‖R t‖) atTop (𝓝 0))
    (hB : ∀ l ∈ Finset.Icc 2 p, ∃ C : ℝ, ∀ᶠ t in atTop,
      ‖B t l‖ ≤ C * (⨆ a : Ioi t, nonproductWeight h δ l a)) :
    ∀ᶠ t in atTop,
      let N := fun x : Lp ℂ 2 (sourceTailMeasure t) ↦
        sourceX (sourceTailMeasure t) H f W (sourceDecode H f W x)
      let Φ := fun x : Lp ℂ 2 (sourceTailMeasure t) ↦
        R t - ∑ l ∈ Finset.Icc 2 p, B t l (fun _ ↦ x)
      MapsTo Φ {x | N x ≤ 1} {x | N x ≤ 1} ∧
        (∀ x y, N x ≤ 1 → N y ≤ 1 → N (Φ x - Φ y) ≤ (1 / 2) * N (x - y)) ∧
        ∃ F, N F ≤ 1 ∧ ‖F‖ ≤ 1 / 2 ∧ IsFixedPt Φ F ∧
          ∀ G, N G ≤ 1 → IsFixedPt Φ G → G = F := by
  exact eventually_multilinear_contraction_on_unit_sublevel_of_nonproduct_bound hh hδ
    (fun t (x : Lp ℂ 2 (sourceTailMeasure t)) ↦
      sourceX (sourceTailMeasure t) H f W (sourceDecode H f W x)) R B
    (hpos.mono fun _ ht u ↦ sourceDecode_norm_bounds hH hf hW ht u) hR hB

end NLW
