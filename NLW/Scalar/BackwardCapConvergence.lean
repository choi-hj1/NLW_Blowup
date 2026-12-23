module

public import NLW.Scalar.BackwardWaveOutput

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Simultaneous approximation of the physical backward inverse graph -/

public section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace NLW

local notation "ST" => ℝ × Space

/-- A property that holds almost everywhere on the source tail holds at almost
every spatial point of almost every time slice of the tail. -/
theorem ae_ae_of_ae_backwardSourceMeasure {a : ℝ} {P : ST → Prop}
    (hP : ∀ᵐ q ∂backwardSourceMeasure a, P q) :
    ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioi a), ∀ᵐ ξ ∂(volume : Measure Space), P (s, ξ) := by
  have hμ : backwardSourceMeasure a =
      (volume.restrict (Ioi a)).prod (volume : Measure Space) := by
    change volume.restrict (Ioi a ×ˢ univ) = _
    rw [Measure.volume_eq_prod, ← Measure.restrict_prod_eq_prod_univ]
  rw [hμ] at hP
  exact Measure.ae_ae_of_ae_prod hP

section Decoding

variable {μ : Measure ST} {U : ℤ → ℝ → ℝ} {loss : ℤ}

/-- On the positive tail, decoding any representative of an encoded profile recovers
that profile almost everywhere. -/
theorem backwardDecode_ae_of_backwardEncode
    (hpos : ∀ᵐ q ∂μ, ∀ p ∈ backwardWavePairs, 0 < U p.2 q.1)
    {u F : ST → ℂ} (hu : u =ᵐ[μ] backwardEncode U loss F) :
    backwardDecode U loss u =ᵐ[μ] F := by
  filter_upwards [hu, backwardDecode_encode_ae hpos (loss := loss) (F := F)] with q hq hd
  change (backwardTotalWeight U loss q)⁻¹ • u q = F q
  rw [hq]
  exact hd

/-- The norm of an encoded error is the total-weighted L² norm of the physical
profile error against the decoded limit. -/
theorem memLp_backwardEncode_sub_and_lpNorm
    (hpos : ∀ᵐ q ∂μ, ∀ p ∈ backwardWavePairs, 0 < U p.2 q.1)
    {u v : Lp ℂ 2 μ} {F : ST → ℂ} (hu : u =ᵐ[μ] backwardEncode U loss F) :
    MemLp (backwardEncode U loss (F - backwardDecode U loss v)) 2 μ ∧
      lpNorm (backwardEncode U loss (F - backwardDecode U loss v)) 2 μ = ‖u - v‖ := by
  have he : (u - v : Lp ℂ 2 μ) =ᵐ[μ]
      backwardEncode U loss (F - backwardDecode U loss v) := by
    filter_upwards [Lp.coeFn_sub u v, hu,
      backwardEncode_decode_ae hpos (loss := loss) (u := v)] with q hsub huq hvq
    rw [hsub, Pi.sub_apply, huq, ← hvq]
    exact (smul_sub _ _ _).symm
  exact ⟨MemLp.ae_eq he (Lp.memLp _), by
    rw [Lp.norm_def, eLpNorm_congr_ae he, toReal_eLpNorm]⟩

private theorem ae_tendsto_backwardDecode_of_ae_tendsto
    (hpos : ∀ᵐ q ∂μ, ∀ p ∈ backwardWavePairs, 0 < U p.2 q.1)
    {u : ℕ → Lp ℂ 2 μ} {v : Lp ℂ 2 μ} {F : ℕ → ST → ℂ}
    (hF : ∀ n, u n =ᵐ[μ] backwardEncode U loss (F n))
    {σ : ℕ → ℕ}
    (hlim : ∀ᵐ q ∂μ, Tendsto (fun n ↦ u (σ n) q) atTop (𝓝 (v q))) :
    ∀ᵐ q ∂μ, Tendsto (fun n ↦ F (σ n) q) atTop (𝓝 (backwardDecode U loss v q)) := by
  have he := ae_all_iff.2 (fun n ↦ backwardDecode_ae_of_backwardEncode hpos (hF n))
  filter_upwards [he, hlim] with q hq hlimq
  exact (hlimq.const_smul ((backwardTotalWeight U loss q)⁻¹)).congr
    (fun n ↦ hq (σ n))

end Decoding

section Wave

variable {h δ γ a : ℝ} {A t : ℕ → ℝ}
variable (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
variable (ha : Real.log h / δ < a)
variable {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ}
variable (b : ℝ) (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))

local notation "μ" => backwardSourceMeasure a
local notation "L²" => Lp ℂ 2 μ
local notation "W" => backwardWaveWeight h δ γ A t
local notation "hpos" => ae_backwardWaveWeight_pos_backwardSourceMeasure (γ := γ) (A := A)
  (t := t) hh hδ ha
local notation "hW" => (fun p (_ : p ∈ backwardWavePairs) ↦
  measurable_backwardWaveWeight (h := h) (δ := δ) (γ := γ) ht hA (Prod.snd p))
local notation "Ltest" => backwardWaveEncodedRealLinear (γ := γ) b hB hd hh hδ ht hA ha
local notation "Ztest" => backwardWaveEncodedField (γ := γ) hh hδ ht hA ha
local notation "DtTest" => backwardWaveEncodedTimeDerivative (γ := γ) hh hδ ht hA ha
local notation "wave" => backwardTestWave B (backwardHalfDivergenceShift B b) d
local notation "testGraph" =>
  (fun z : backwardWaveTestSpace ↦ (Ltest z, (Ztest z, DtTest z)))

/-- Every point of the physical inverse graph is the joint encoded norm limit of one
sequence of smooth compact spacetime tests. Along a common subsequence the spatial
Fourier profiles of the wave, field and physical time derivative converge to the
decoded input and outputs, both jointly almost everywhere and on almost every time slice.
The graph equality is supplied by `existsUnique_backwardWavePhysicalOutputs`. -/
theorem exists_backwardWavePhysicalOutputs_approximation
    (G : L² →L[ℝ] (L² × L²))
    (hgraph : closure (range testGraph) = (fun y ↦ G y).graph) (y : L²) :
    ∃ (z : ℕ → backwardWaveTestSpace) (σ : ℕ → ℕ), StrictMono σ ∧
      Tendsto (fun n ↦ testGraph (z n)) atTop (𝓝 (y, G y)) ∧
      let P (q : ST) :=
        Tendsto (fun n ↦ backwardWaveSpatialFourier (wave (z (σ n))) q) atTop
          (𝓝 (backwardDecode W 1 y q)) ∧
        Tendsto (fun n ↦ backwardWaveSpatialFourier (z (σ n)) q) atTop
          (𝓝 (backwardDecode W 0 (G y).1 q)) ∧
        Tendsto (fun n ↦ backwardWaveSpatialFourier
          (backwardWavePhysicalTimeDerivative (z (σ n))) q) atTop
          (𝓝 (backwardDecode W 1 (G y).2 q))
      (∀ᵐ q ∂μ, P q) ∧
        ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioi a), ∀ᵐ ξ ∂(volume : Measure Space), P (s, ξ) := by
  have hy : (y, G y) ∈ closure (range testGraph) := by
    rw [hgraph]
    exact rfl
  obtain ⟨v, hv, hvlim⟩ := mem_closure_iff_seq_limit.mp hy
  choose z hz using hv
  have hzlim : Tendsto (fun n ↦ testGraph (z n)) atTop (𝓝 (y, G y)) :=
    hvlim.congr (fun n ↦ (hz n).symm)
  have hL := (continuous_fst.tendsto (y, G y)).comp hzlim
  have houtputs := (continuous_snd.tendsto (y, G y)).comp hzlim
  have hZ := (continuous_fst.tendsto (G y)).comp houtputs
  have hDt := (continuous_snd.tendsto (G y)).comp houtputs
  obtain ⟨σ₁, hσ₁, hσL⟩ := (tendstoInMeasure_of_tendsto_Lp hL).exists_seq_tendsto_ae
  obtain ⟨σ₂, hσ₂, hσZ⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (hZ.comp hσ₁.tendsto_atTop)).exists_seq_tendsto_ae
  obtain ⟨σ₃, hσ₃, hσDt⟩ :=
    (tendstoInMeasure_of_tendsto_Lp
      (hDt.comp (hσ₁.comp hσ₂).tendsto_atTop)).exists_seq_tendsto_ae
  let σ := σ₁ ∘ σ₂ ∘ σ₃
  have hL' : ∀ᵐ q ∂μ, Tendsto (fun n ↦ Ltest (z (σ n)) q) atTop (𝓝 (y q)) :=
    hσL.mono fun q hq ↦ hq.comp (hσ₂.comp hσ₃).tendsto_atTop
  have hZ' : ∀ᵐ q ∂μ, Tendsto (fun n ↦ Ztest (z (σ n)) q) atTop (𝓝 ((G y).1 q)) :=
    hσZ.mono fun q hq ↦ hq.comp hσ₃.tendsto_atTop
  have hLphys := ae_tendsto_backwardDecode_of_ae_tendsto hpos
    (fun n ↦ backwardWaveEncodedRealLinear_ae hh hδ ht hA ha b hB hd (z n)) hL'
  have hZphys := ae_tendsto_backwardDecode_of_ae_tendsto hpos
    (fun n ↦ backwardWaveEncodedField_ae hh hδ ht hA ha (z n)) hZ'
  have hDtphys := ae_tendsto_backwardDecode_of_ae_tendsto hpos
    (fun n ↦ backwardWaveEncodedTimeDerivative_ae hh hδ ht hA ha (z n)) hσDt
  have hphys := hLphys.and (hZphys.and hDtphys)
  exact ⟨z, σ, hσ₁.comp (hσ₂.comp hσ₃), hzlim, hphys, ae_ae_of_ae_backwardSourceMeasure hphys⟩

/-- The inverse's coordinate estimate is exactly the weighted physical estimate
for the decoded field, time derivative and arbitrary source. -/
theorem lpNorm_backwardWavePhysicalOutputs_coordinate_bound
    (G : L² →L[ℝ] (L² × L²)) (C : ↥backwardWavePairs → ℝ)
    (hbound : ∀ (p : ↥backwardWavePairs) (y : L²),
      ‖backwardCoordinate hW hpos (loss := 0) p (G y).1‖ +
        ‖backwardCoordinate hW hpos (loss := 1) p (G y).2‖ ≤
      C p * ‖backwardCoordinate hW hpos (loss := 1) p y‖)
    (p : ↥backwardWavePairs) (y : L²) :
    lpNorm (fun q ↦ backwardCoordinateWeight W 0 p q • backwardDecode W 0 (G y).1 q) 2 μ +
      lpNorm (fun q ↦ backwardCoordinateWeight W 1 p q • backwardDecode W 1 (G y).2 q) 2 μ ≤
    C p * lpNorm (fun q ↦ backwardCoordinateWeight W 1 p q • backwardDecode W 1 y q) 2 μ := by
  simpa only [norm_backwardCoordinate_eq_lpNorm] using hbound p y

end Wave

end NLW
