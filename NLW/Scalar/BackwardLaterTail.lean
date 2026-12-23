module

public import NLW.Scalar.BackwardWaveInverse

import all NLW.Scalar.BackwardPhysicalInverse

/-! # Restriction of the backward wave graph to later tails

The compact test graph restricts continuously with the same weights. The four
weighted estimates on the later tail therefore control restricted outputs of
the original inverse, including for sources that vanish on the later tail.
-/

public section

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff ENNReal

namespace NLW

local notation "ST" => ℝ × Space
local notation "TailLp" => fun a : ℝ ↦ Lp ℂ 2 (backwardSourceMeasure a)

private theorem le_of_mem_closure_joint_graph
    {X E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L Z D : X → E} (P Q : E →L[ℝ] E) (C : ℝ)
    (hbound : ∀ z, ‖P (Z z)‖ + ‖Q (D z)‖ ≤ C * ‖Q (L z)‖)
    {y u v : E} (h : (y, (u, v)) ∈ closure (range (fun z ↦ (L z, (Z z, D z))))) :
    ‖P u‖ + ‖Q v‖ ≤ C * ‖Q y‖ := by
  let S : Set (E × (E × E)) := {q | ‖P q.2.1‖ + ‖Q q.2.2‖ ≤ C * ‖Q q.1‖}
  have hS : IsClosed S := isClosed_le
    ((P.continuous.comp (continuous_fst.comp continuous_snd)).norm.add
      (Q.continuous.comp (continuous_snd.comp continuous_snd)).norm)
    (continuous_const.mul (Q.continuous.comp continuous_fst).norm)
  have htest : range (fun z ↦ (L z, (Z z, D z))) ⊆ S := by
    rintro _ ⟨z, rfl⟩
    exact hbound z
  exact closure_minimal htest hS h

private theorem exists_joint_graph_of_denseRange
    {X : Type*} [AddCommGroup X] [Module ℝ X]
    {μ : Measure ST} {U : ℤ → ℝ → ℝ}
    (hU : ∀ p ∈ backwardWavePairs, Measurable (U p.2))
    (hpos : ∀ᵐ q ∂μ, ∀ p ∈ backwardWavePairs, 0 < U p.2 q.1)
    (L Z D : X →ₗ[ℝ] Lp ℂ 2 μ) (hL : DenseRange L)
    (C : ↥backwardWavePairs → ℝ) (hC : ∀ p, 0 ≤ C p)
    (hbound : ∀ (p : ↥backwardWavePairs) (z : X),
      ‖backwardCoordinate hU hpos (loss := 0) p (Z z)‖ +
        ‖backwardCoordinate hU hpos (loss := 1) p (D z)‖ ≤
        C p * ‖backwardCoordinate hU hpos (loss := 1) p (L z)‖) :
    ∃ G : Lp ℂ 2 μ →L[ℝ] (Lp ℂ 2 μ × Lp ℂ 2 μ),
      closure (range (fun z : X ↦ (L z, (Z z, D z)))) = (fun y ↦ G y).graph ∧
      ∀ (p : ↥backwardWavePairs) (y : Lp ℂ 2 μ),
        ‖backwardCoordinate hU hpos (loss := 0) p (G y).1‖ +
          ‖backwardCoordinate hU hpos (loss := 1) p (G y).2‖ ≤
          C p * ‖backwardCoordinate hU hpos (loss := 1) p y‖ := by
  obtain ⟨f, hf, _⟩ := existsUnique_backward_range_factor hU hpos L Z D C hbound
  obtain ⟨G, ⟨hG, hest, hclosed, _⟩, _⟩ :=
    existsUnique_backward_joint_extension hU hpos (D := L.range) hL f C hC (by
      intro p y
      obtain ⟨z, rfl⟩ := L.surjective_rangeRestrict y
      rw [hf z]
      exact hbound p z)
  refine ⟨G, le_antisymm ?_ ?_, hest⟩
  · apply closure_minimal _ G.continuous.isClosed_graph
    rintro _ ⟨z, rfl⟩
    exact (hG (L.rangeRestrict z)).trans (hf z)
  · rintro ⟨y, v⟩ (hy : G y = v)
    subst v
    apply hclosed _ isClosed_closure _ y
    intro u
    obtain ⟨z, rfl⟩ := L.surjective_rangeRestrict u
    rw [hf z]
    exact subset_closure ⟨z, rfl⟩

section NestedTails

variable {h δ γ a a' : ℝ} {A t : ℕ → ℝ}
variable (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
variable (ha : Real.log h / δ < a) (haa : a ≤ a')
variable {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ}
variable (b : ℝ) (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))

local notation "Ra" => backwardWaveTailRestriction haa
local notation "La" => backwardWaveEncodedRealLinear (γ := γ) b hB hd hh hδ ht hA ha
local notation "Za" => backwardWaveEncodedField (γ := γ) hh hδ ht hA ha
local notation "Da" => backwardWaveEncodedTimeDerivative (γ := γ) hh hδ ht hA ha
local notation "La'" => backwardWaveEncodedRealLinear (γ := γ) b hB hd hh hδ ht hA (ha.trans_le haa)
local notation "Za'" => backwardWaveEncodedField (γ := γ) hh hδ ht hA (ha.trans_le haa)
local notation "Da'" => backwardWaveEncodedTimeDerivative (γ := γ) hh hδ ht hA (ha.trans_le haa)
local notation "W" => backwardWaveWeight h δ γ A t
local notation "hW" => (fun p (_ : p ∈ backwardWavePairs) ↦
  measurable_backwardWaveWeight (h := h) (δ := δ) (γ := γ) ht hA (Prod.snd p))
local notation "hpos'" => ae_backwardWaveWeight_pos_backwardSourceMeasure
  (γ := γ) (A := A) (t := t) hh hδ (ha.trans_le haa)

variable {G : TailLp a →L[ℝ] (TailLp a × TailLp a)}
local notation "Core" => range (fun z : backwardWaveTestSpace ↦ (La z, (Za z, Da z)))
local notation "CoreLater" => range (fun z : backwardWaveTestSpace ↦ (La' z, (Za' z, Da' z)))

/-- The restriction of a point of the original inverse graph belongs to the
closure of the compact test graph on the later tail, with the same baseline. -/
theorem backwardWaveInverse_restrict_mem_closure
    (hgraph : closure Core = (fun y ↦ G y).graph) (y : TailLp a) :
    (Ra y, (Ra (G y).1, Ra (G y).2)) ∈
      closure CoreLater := by
  let restrictGraph : TailLp a × (TailLp a × TailLp a) → TailLp a' × (TailLp a' × TailLp a') :=
    fun q ↦ (Ra q.1, (Ra q.2.1, Ra q.2.2))
  have hcontinuous : Continuous restrictGraph :=
    ((Ra).continuous.comp continuous_fst).prodMk
      (((Ra).continuous.comp (continuous_fst.comp continuous_snd)).prodMk
        ((Ra).continuous.comp (continuous_snd.comp continuous_snd)))
  have hmaps : MapsTo restrictGraph Core CoreLater := by
    rintro _ ⟨z, rfl⟩
    obtain ⟨hL, hZ, hD⟩ := backwardWaveTailRestriction_test (γ := γ) hh hδ ht hA ha
      (ha.trans_le haa) haa b hB hd z
    exact ⟨z, (Prod.ext hL (Prod.ext hZ hD)).symm⟩
  have hy : (y, G y) ∈ closure Core := by
    rw [hgraph]
    rfl
  exact hmaps.closure hcontinuous hy

/-- Each weighted estimate on later compact tests persists for the restricted
inverse outputs and uses only the restricted source. -/
theorem backwardWaveInverse_restrict_bound
    (hgraph : closure Core = (fun y ↦ G y).graph)
    (C : ↥backwardWavePairs → ℝ)
    (hbound : ∀ (p : ↥backwardWavePairs) (z : backwardWaveTestSpace),
      ‖backwardCoordinate hW hpos' (loss := 0) p (Za' z)‖ +
        ‖backwardCoordinate hW hpos' (loss := 1) p (Da' z)‖ ≤
        C p * ‖backwardCoordinate hW hpos' (loss := 1) p (La' z)‖)
    (y : TailLp a) (p : ↥backwardWavePairs) :
    ‖backwardCoordinate hW hpos' (loss := 0) p (Ra (G y).1)‖ +
      ‖backwardCoordinate hW hpos' (loss := 1) p (Ra (G y).2)‖ ≤
      C p * ‖backwardCoordinate hW hpos' (loss := 1) p (Ra y)‖ := by
  have hmem := backwardWaveInverse_restrict_mem_closure (γ := γ) hh hδ ht hA ha haa b hB hd hgraph y
  exact le_of_mem_closure_joint_graph (L := (La' : backwardWaveTestSpace → TailLp a'))
    (Z := (Za' : backwardWaveTestSpace → TailLp a')) (D := (Da' : backwardWaveTestSpace → TailLp a'))
    (backwardCoordinate hW hpos' (loss := 0) p) (backwardCoordinate hW hpos' (loss := 1) p)
    (C p) (hbound p) hmem

private theorem restrict_outputs_eq_zero
    (hgraph : closure Core = (fun y ↦ G y).graph)
    (C : ↥backwardWavePairs → ℝ)
    (hbound : ∀ (p : ↥backwardWavePairs) (z : backwardWaveTestSpace),
      ‖backwardCoordinate hW hpos' (loss := 0) p (Za' z)‖ +
        ‖backwardCoordinate hW hpos' (loss := 1) p (Da' z)‖ ≤
        C p * ‖backwardCoordinate hW hpos' (loss := 1) p (La' z)‖)
    (y : TailLp a) (hzero : Ra y = 0) : Ra (G y).1 = 0 ∧ Ra (G y).2 = 0 := by
  have hp (p : ↥backwardWavePairs) :
      ‖backwardCoordinate hW hpos' (loss := 0) p (Ra (G y).1)‖ +
        ‖backwardCoordinate hW hpos' (loss := 1) p (Ra (G y).2)‖ ≤ 0 := by
    have hp := backwardWaveInverse_restrict_bound (γ := γ) hh hδ ht hA ha haa b hB hd
      hgraph C hbound y p
    simpa only [hzero, map_zero, norm_zero, mul_zero] using hp
  have hn := (backward_joint_norm_bounds hW hpos' (Ra (G y).1, Ra (G y).2)).1
  have hs : ‖Ra (G y).1‖ + ‖Ra (G y).2‖ ≤ 0 :=
    hn.trans (Finset.sum_nonpos fun p _ ↦ hp p)
  exact ⟨norm_le_zero_iff.mp ((le_add_of_nonneg_right (norm_nonneg _)).trans hs),
    norm_le_zero_iff.mp ((le_add_of_nonneg_left (norm_nonneg _)).trans hs)⟩

/-- The restricted outputs depend only on the restricted source. The four
estimates on later compact tests suffice for this statement. -/
theorem backwardWaveInverse_restrict_eq_of_restrict_eq
    (hgraph : closure Core = (fun y ↦ G y).graph)
    (C : ↥backwardWavePairs → ℝ)
    (hbound : ∀ (p : ↥backwardWavePairs) (z : backwardWaveTestSpace),
      ‖backwardCoordinate hW hpos' (loss := 0) p (Za' z)‖ +
        ‖backwardCoordinate hW hpos' (loss := 1) p (Da' z)‖ ≤
        C p * ‖backwardCoordinate hW hpos' (loss := 1) p (La' z)‖)
    {y₁ y₂ : TailLp a} (hy : Ra y₁ = Ra y₂) :
    (Ra (G y₁).1, Ra (G y₁).2) = (Ra (G y₂).1, Ra (G y₂).2) := by
  have hzero : Ra (y₁ - y₂) = 0 := by rw [map_sub, hy, sub_self]
  obtain ⟨hz, hd₀⟩ := restrict_outputs_eq_zero (γ := γ) hh hδ ht hA ha haa b hB hd
    hgraph C hbound (y₁ - y₂) hzero
  rw [map_sub, Prod.fst_sub, map_sub, sub_eq_zero] at hz
  rw [map_sub, Prod.snd_sub, map_sub, sub_eq_zero] at hd₀
  exact Prod.ext hz hd₀

/-- A source vanishing almost everywhere on the later tail has both decoded
outputs zero there. The proof uses the later test bounds and graph closure. -/
theorem backwardWaveInverse_zero_future_of_later_test_bounds
    (hgraph : closure Core = (fun y ↦ G y).graph)
    (C : ↥backwardWavePairs → ℝ)
    (hbound : ∀ (p : ↥backwardWavePairs) (z : backwardWaveTestSpace),
      ‖backwardCoordinate hW hpos' (loss := 0) p (Za' z)‖ +
        ‖backwardCoordinate hW hpos' (loss := 1) p (Da' z)‖ ≤
        C p * ‖backwardCoordinate hW hpos' (loss := 1) p (La' z)‖)
    (y : TailLp a) (hy : (y : ST → ℂ) =ᵐ[backwardSourceMeasure a'] 0) :
    backwardDecode W 0 (G y).1 =ᵐ[backwardSourceMeasure a'] 0 ∧
      backwardDecode W 1 (G y).2 =ᵐ[backwardSourceMeasure a'] 0 := by
  have hzero : Ra y = 0 := Lp.ext ((backwardWaveTailRestriction_ae haa y).trans
    (hy.trans (Lp.coeFn_zero ℂ 2 (backwardSourceMeasure a')).symm))
  obtain ⟨hz, hd₀⟩ := restrict_outputs_eq_zero (γ := γ) hh hδ ht hA ha haa b hB hd
    hgraph C hbound y hzero
  have decode_zero {f : TailLp a} (hf : Ra f = 0) (k : ℤ) :
      backwardDecode W k f =ᵐ[backwardSourceMeasure a'] 0 := by
    have hz := (backwardWaveTailRestriction_ae haa f).symm
    rw [hf] at hz
    filter_upwards [hz.trans (Lp.coeFn_zero ℂ 2 (backwardSourceMeasure a'))] with q hq
    simp only [backwardDecode, hq, Pi.zero_apply, smul_zero]
  exact ⟨decode_zero hz 0, decode_zero hd₀ 1⟩

/-- Density and the four estimates on later compact tests construct the real-linear
later inverse. It has the same baseline, agrees with restriction of the earlier
inverse, and takes Hermitian sources to Hermitian decoded outputs. -/
theorem exists_backwardWaveInverse_later_of_denseRange
    (hgraph : closure Core = (fun y ↦ G y).graph)
    (hdense : DenseRange La')
    (C : ↥backwardWavePairs → ℝ) (hC : ∀ p, 0 ≤ C p)
    (hbound : ∀ (p : ↥backwardWavePairs) (z : backwardWaveTestSpace),
      ‖backwardCoordinate hW hpos' (loss := 0) p (Za' z)‖ +
        ‖backwardCoordinate hW hpos' (loss := 1) p (Da' z)‖ ≤
        C p * ‖backwardCoordinate hW hpos' (loss := 1) p (La' z)‖) :
    ∃ G' : TailLp a' →L[ℝ] (TailLp a' × TailLp a'),
      closure CoreLater = (fun y ↦ G' y).graph ∧
      (∀ y : TailLp a, (Ra (G y).1, Ra (G y).2) = G' (Ra y)) ∧
      (∀ (p : ↥backwardWavePairs) (y : TailLp a'),
        ‖backwardCoordinate hW hpos' (loss := 0) p (G' y).1‖ +
          ‖backwardCoordinate hW hpos' (loss := 1) p (G' y).2‖ ≤
          C p * ‖backwardCoordinate hW hpos' (loss := 1) p y‖) ∧
      ∀ y : TailLp a', joint_hermitian_ae (backwardSourceMeasure a') y →
        joint_hermitian_ae (backwardSourceMeasure a') (backwardDecode W 0 (G' y).1) ∧
          joint_hermitian_ae (backwardSourceMeasure a') (backwardDecode W 1 (G' y).2) := by
  obtain ⟨G', hgraph', hest⟩ := exists_joint_graph_of_denseRange hW hpos' La' Za' Da' hdense
    C hC hbound
  refine ⟨G', hgraph', ?_, hest, ?_⟩
  · intro y
    have hy := backwardWaveInverse_restrict_mem_closure (γ := γ) hh hδ ht hA ha haa b hB hd hgraph y
    rw [hgraph'] at hy
    exact (show G' (Ra y) = (Ra (G y).1, Ra (G y).2) from hy).symm
  · intro y hy
    exact hermitian_backward_wave_graph (backwardSourceMeasure_eq_sourceTailMeasure a')
      W B (backwardHalfDivergenceShift B b) d La' Za' Da'
      (backwardWaveEncodedRealLinear_ae hh hδ ht hA (ha.trans_le haa) b hB hd)
      (backwardWaveEncodedField_ae hh hδ ht hA (ha.trans_le haa))
      (backwardWaveEncodedTimeDerivative_ae hh hδ ht hA (ha.trans_le haa)) hgraph' hy

end NestedTails

end NLW
