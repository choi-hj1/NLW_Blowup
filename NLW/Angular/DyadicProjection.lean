module

public import NLW.Angular.LowConeSum

import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Sharp Fourier projections and strong convergence of frequency partitions -/

public section

open Filter MeasureTheory
open scoped BigOperators InnerProductSpace Topology

namespace NLW

variable {X F : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

local notation "L²" => Lp F 2 (volume : Measure X)
local notation "𝓕₂" => Lp.fourierTransformₗᵢ X F
local notation "P[" h "]" => Submodule.starProjection (l2FourierBand (F := F) _ h)

/-- The Fourier transform of the orthogonal projection is the sharp indicator restriction. -/
theorem fourierTransform_starProjection_l2FourierBand_ae {B : Set X}
    (hB : MeasurableSet B) (U : L²) :
    (𝓕₂ (P[hB] U) : X → F) =ᵐ[volume] B.indicator (𝓕₂ U : X → F) := by
  classical
  rw [starProjection_l2FourierBand_apply]
  filter_upwards [fourierTransform_l2FourierProjection_ae B hB U] with x hx
  rw [hx]
  by_cases h : x ∈ B
  · simp only [Set.indicator_of_mem h, Complex.ofReal_one, one_smul]
  · simp only [Set.indicator_of_notMem h, Complex.ofReal_zero, zero_smul]

/-- The squared norm of a sharp projection is the squared Fourier mass in its band. -/
theorem norm_starProjection_l2FourierBand_sq_eq_integral {B : Set X}
    (hB : MeasurableSet B) (U : L²) :
    ‖P[hB] U‖ ^ 2 = ∫ x in B, ‖𝓕₂ U x‖ ^ 2 := by
  let V := 𝓕₂ (P[hB] U)
  rw [← LinearIsometryEquiv.norm_map 𝓕₂ (P[hB] U)]
  change ‖V‖ ^ 2 = _
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, ← integral_re (L2.integrable_inner V V),
    ← integral_indicator hB]
  apply integral_congr_ae
  filter_upwards [fourierTransform_starProjection_l2FourierBand_ae hB U] with x hx
  change RCLike.re ⟪V x, V x⟫_ℂ = B.indicator (fun x => ‖𝓕₂ U x‖ ^ 2) x
  rw [← norm_sq_eq_re_inner (𝕜 := ℂ)]
  change V x = _ at hx
  rw [hx]
  by_cases h : x ∈ B
  · simp only [Set.indicator_of_mem h]
  · simp only [Set.indicator_of_notMem h, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]

/-- Applying two sharp projections restricts to the intersection of their frequency sets. -/
theorem starProjection_l2FourierBand_comp {B C : Set X}
    (hB : MeasurableSet B) (hC : MeasurableSet C) :
    (P[hB] : L² →L[ℂ] L²).comp P[hC] = P[hB.inter hC] := by
  classical
  apply ContinuousLinearMap.ext
  intro U
  apply LinearIsometryEquiv.injective 𝓕₂
  apply Lp.ext
  filter_upwards [fourierTransform_starProjection_l2FourierBand_ae hB (P[hC] U),
    fourierTransform_starProjection_l2FourierBand_ae hC U,
    fourierTransform_starProjection_l2FourierBand_ae (hB.inter hC) U] with x h₁ h₂ h₃
  change 𝓕₂ (P[hB] (P[hC] U)) x = 𝓕₂ (P[hB.inter hC] U) x
  rw [h₁, h₃]
  by_cases hxB : x ∈ B <;> by_cases hxC : x ∈ C <;>
    simp [Set.mem_inter_iff, hxB, hxC, h₂]

/-- The projection onto the empty Fourier band vanishes. -/
theorem starProjection_l2FourierBand_empty :
    (P[MeasurableSet.empty] : L² →L[ℂ] L²) = 0 := by
  apply ContinuousLinearMap.ext
  intro U
  apply LinearIsometryEquiv.injective 𝓕₂
  apply Lp.ext
  filter_upwards [fourierTransform_starProjection_l2FourierBand_ae MeasurableSet.empty U,
    Lp.coeFn_zero (E := F) (p := 2) (μ := (volume : Measure X))] with x h₁ h₂
  change 𝓕₂ (P[MeasurableSet.empty] U) x = 𝓕₂ (0 : L²) x
  simp only [h₁, map_zero, h₂, Set.indicator_empty, Pi.zero_apply]

variable {ι : Type*} {B : ι → Set X} (hB : ∀ i, MeasurableSet (B i))
  (hdisj : Pairwise fun i j => Disjoint (B i) (B j))

include hdisj in
/-- The sharp projections of distinct cells in a disjoint partition compose to zero. -/
theorem starProjection_l2FourierBand_comp_eq_zero {i j : ι} (hij : i ≠ j) :
    (P[hB i] : L² →L[ℂ] L²).comp P[hB j] = 0 := by
  rw [starProjection_l2FourierBand_comp]
  have he := Set.disjoint_iff_inter_eq_empty.mp (hdisj hij)
  exact (congrArg (fun A : {A : Set X // MeasurableSet A} => P[A.property])
    (Subtype.ext he : (⟨_, (hB i).inter (hB j)⟩ : {A : Set X // MeasurableSet A}) =
      ⟨∅, MeasurableSet.empty⟩)).trans starProjection_l2FourierBand_empty

include hdisj in
/-- A finite sum of the projections onto disjoint cells is the projection onto their union. -/
theorem sum_starProjection_l2FourierBand_apply (s : Finset ι) (U : L²) :
    ∑ i ∈ s, P[hB i] U = P[MeasurableSet.biUnion s.countable_toSet (fun i _ => hB i)] U := by
  classical
  apply LinearIsometryEquiv.injective 𝓕₂
  rw [map_sum]
  apply Lp.ext
  filter_upwards [Lp.coeFn_fun_finsetSum s (fun i => 𝓕₂ (P[hB i] U)),
    (Filter.eventually_all_finset s).mpr
      (fun i (_ : i ∈ s) => fourierTransform_starProjection_l2FourierBand_ae (hB i) U),
    fourierTransform_starProjection_l2FourierBand_ae
      (MeasurableSet.biUnion s.countable_toSet (fun i _ => hB i)) U] with x hs hi hu
  rw [hs, hu]
  change (∑ i ∈ s, 𝓕₂ (P[hB i] U) x) = (⋃ i ∈ (↑s : Set ι), B i).indicator _ x
  rw [Finset.sum_congr rfl (fun i hmem => hi i hmem)]
  by_cases hx : x ∈ (⋃ i ∈ (↑s : Set ι), B i)
  · obtain ⟨i, his, hxi⟩ := Set.mem_iUnion₂.mp hx
    rw [Set.indicator_of_mem hx, Finset.sum_eq_single_of_mem i his]
    · exact Set.indicator_of_mem hxi _
    · intro j _ hji
      exact Set.indicator_of_notMem (fun hxj => Set.disjoint_left.mp (hdisj hji) hxj hxi) _
  · rw [Set.indicator_of_notMem hx]
    apply Finset.sum_eq_zero
    intro i his
    exact Set.indicator_of_notMem (fun hxi => hx (Set.mem_iUnion₂.mpr ⟨i, his, hxi⟩)) _

include hdisj in
private theorem orthogonalFamily_l2FourierBand :
    OrthogonalFamily ℂ (fun i => l2FourierBand (F := F) (B i) (hB i))
      (fun i => (l2FourierBand (F := F) (B i) (hB i)).subtypeₗᵢ) := by
  intro i j hij u v
  change ⟪(u : L²), (v : L²)⟫_ℂ = 0
  rw [← Submodule.starProjection_eq_self_iff.mpr u.property,
    Submodule.inner_starProjection_left_eq_right,
    ← Submodule.starProjection_eq_self_iff.mpr v.property]
  change ⟪(u : L²), ((P[hB i] : L² →L[ℂ] L²).comp P[hB j]) v⟫_ℂ = 0
  rw [starProjection_l2FourierBand_comp_eq_zero hB hdisj hij]
  exact inner_zero_right _

include hdisj in
/-- Finite sums of disjoint sharp projections satisfy the Pythagorean identity. -/
theorem norm_sum_starProjection_l2FourierBand_sq (s : Finset ι) (U : L²) :
    ‖∑ i ∈ s, P[hB i] U‖ ^ 2 = ∑ i ∈ s, ‖P[hB i] U‖ ^ 2 := by
  exact (orthogonalFamily_l2FourierBand (F := F) hB hdisj).norm_sum
    (fun i => ⟨P[hB i] U, Submodule.starProjection_apply_mem _ _⟩) s

include hdisj in
/-- Finite spectral mass is bounded by the squared norm of the input. -/
theorem sum_norm_starProjection_l2FourierBand_sq_le (s : Finset ι) (U : L²) :
    ∑ i ∈ s, ‖P[hB i] U‖ ^ 2 ≤ ‖U‖ ^ 2 := by
  rw [← norm_sum_starProjection_l2FourierBand_sq hB hdisj,
    sum_starProjection_l2FourierBand_apply hB hdisj]
  exact pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_apply_le _ _) 2

include hdisj in
/-- Finite sums of sharp projections over a countable disjoint frequency cover converge
unconditionally in L². A cover up to a Lebesgue-null set suffices. -/
theorem hasSum_starProjection_l2FourierBand [Countable ι]
    (hcover : ∀ᵐ x ∂(volume : Measure X), x ∈ ⋃ i, B i) (U : L²) :
    HasSum (fun i => P[hB i] U) U := by
  let f : ∀ i, l2FourierBand (F := F) (B i) (hB i) :=
    fun i => ⟨P[hB i] U, Submodule.starProjection_apply_mem _ _⟩
  have hsq : Summable (fun i => ‖f i‖ ^ 2) :=
    summable_of_sum_le (fun _ => sq_nonneg _) (fun s =>
      sum_norm_starProjection_l2FourierBand_sq_le hB hdisj s U)
  have hs : Summable (fun i => P[hB i] U) :=
    ((orthogonalFamily_l2FourierBand (F := F) hB hdisj).summable_iff_norm_sq_summable f).2 hsq
  let V : L² := ∑' i, P[hB i] U
  have hV (i : ι) : P[hB i] V = P[hB i] U := by
    change P[hB i] (∑' j, P[hB j] U) = _
    rw [ContinuousLinearMap.map_tsum _ hs, tsum_eq_single i]
    · exact Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ _)
    · intro j hji
      change ((P[hB i] : L² →L[ℂ] L²).comp P[hB j]) U = 0
      rw [starProjection_l2FourierBand_comp_eq_zero hB hdisj hji.symm]
      rfl
  have hEq : V = U := by
    apply LinearIsometryEquiv.injective 𝓕₂
    apply Lp.ext
    have hcell (i : ι) :
        (B i).indicator (𝓕₂ V : X → F) =ᵐ[volume] (B i).indicator (𝓕₂ U : X → F) := by
      refine (fourierTransform_starProjection_l2FourierBand_ae (hB i) V).symm.trans ?_
      rw [hV]
      exact fourierTransform_starProjection_l2FourierBand_ae (hB i) U
    filter_upwards [ae_all_iff.mpr hcell, hcover] with x hx hc
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hc
    simpa only [Set.indicator_of_mem hi] using hx i
  have hsum : HasSum (fun i => P[hB i] U) V := hs.hasSum
  rw [hEq] at hsum
  exact hsum

include hdisj in
/-- Parseval's identity for a countable disjoint frequency cover, including null exceptions. -/
theorem hasSum_norm_starProjection_l2FourierBand_sq [Countable ι]
    (hcover : ∀ᵐ x ∂(volume : Measure X), x ∈ ⋃ i, B i) (U : L²) :
    HasSum (fun i => ‖P[hB i] U‖ ^ 2) (‖U‖ ^ 2) := by
  have hc : Continuous (fun V : L² => ‖V‖ ^ 2) := continuous_norm.pow 2
  have h := (hc.tendsto U).comp (hasSum_starProjection_l2FourierBand hB hdisj hcover U)
  change Tendsto (fun s : Finset ι => ‖∑ i ∈ s, P[hB i] U‖ ^ 2) _ _ at h
  unfold HasSum
  simpa only [norm_sum_starProjection_l2FourierBand_sq hB hdisj] using h

include hB hdisj in
/-- The restricted squared Fourier masses sum to the squared norm of the original vector. -/
theorem hasSum_integral_norm_fourierTransform_sq [Countable ι]
    (hcover : ∀ᵐ x ∂(volume : Measure X), x ∈ ⋃ i, B i) (U : L²) :
    HasSum (fun i => ∫ x in B i, ‖𝓕₂ U x‖ ^ 2) (‖U‖ ^ 2) := by
  simpa only [norm_starProjection_l2FourierBand_sq_eq_integral] using
    (hasSum_norm_starProjection_l2FourierBand_sq hB hdisj hcover U)

include hdisj in
/-- A bounded linear operator carries the finite frequency sums to the image of the input. -/
theorem hasSum_map_starProjection_l2FourierBand [Countable ι]
    (hcover : ∀ᵐ x ∂(volume : Measure X), x ∈ ⋃ i, B i)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℂ G]
    (T : L² →L[ℂ] G) (U : L²) :
    HasSum (fun i => T (P[hB i] U)) (T U) :=
  T.hasSum (hasSum_starProjection_l2FourierBand hB hdisj hcover U)

private theorem tendsto_compress_of_tendsto {α E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {l : Filter α} (Q : α → E →L[ℂ] E)
    (hcontract : ∀ i V, ‖Q i V‖ ≤ ‖V‖)
    (hQ : ∀ V, Tendsto (fun i => Q i V) l (𝓝 V))
    (T : E →L[ℂ] E) (U : E) :
    Tendsto (fun i => Q i (T (Q i U))) l (𝓝 (T U)) := by
  have hT : Tendsto (fun i => T (Q i U)) l (𝓝 (T U)) :=
    (T.continuous.tendsto U).comp (hQ U)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have herr := (tendsto_iff_norm_sub_tendsto_zero.mp hT).add
    (tendsto_iff_norm_sub_tendsto_zero.mp (hQ (T U)))
  rw [zero_add] at herr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun i => ?_) herr
  let V := T (Q i U)
  change ‖Q i V - T U‖ ≤ ‖V - T U‖ + ‖Q i (T U) - T U‖
  calc
    ‖Q i V - T U‖ = ‖Q i (V - T U) + (Q i (T U) - T U)‖ := by
      rw [map_sub, sub_add_sub_cancel]
    _ ≤ ‖Q i (V - T U)‖ + ‖Q i (T U) - T U‖ := norm_add_le _ _
    _ ≤ ‖V - T U‖ + ‖Q i (T U) - T U‖ := add_le_add (hcontract i _) le_rfl

include hdisj in
/-- The orthogonal projections onto finite unions of the partition converge strongly to
the identity. -/
theorem tendsto_starProjection_l2FourierBand_biUnion [Countable ι]
    (hcover : ∀ᵐ x ∂(volume : Measure X), x ∈ ⋃ i, B i) (U : L²) :
    Tendsto (fun s : Finset ι =>
      P[MeasurableSet.biUnion s.countable_toSet (fun i _ => hB i)] U) atTop (𝓝 U) := by
  have h := hasSum_starProjection_l2FourierBand hB hdisj hcover U
  unfold HasSum at h
  simpa only [SummationFilter.unconditional_filter,
    ← sum_starProjection_l2FourierBand_apply hB hdisj] using h

include hdisj in
/-- Compressing an arbitrary bounded linear operator to the finite unions of the partition
converges strongly to that operator. -/
theorem tendsto_compress_l2FourierBand [Countable ι]
    (hcover : ∀ᵐ x ∂(volume : Measure X), x ∈ ⋃ i, B i)
    (T : L² →L[ℂ] L²) (U : L²) :
    Tendsto (fun s : Finset ι =>
      let Q : L² →L[ℂ] L² := P[MeasurableSet.biUnion s.countable_toSet (fun i _ => hB i)]
      Q (T (Q U))) atTop (𝓝 (T U)) := by
  apply tendsto_compress_of_tendsto (E := L²)
  · intro s V
    rw [starProjection_l2FourierBand_apply]
    exact norm_l2FourierProjection_le _ _ V
  · exact tendsto_starProjection_l2FourierBand_biUnion hB hdisj hcover

end NLW
