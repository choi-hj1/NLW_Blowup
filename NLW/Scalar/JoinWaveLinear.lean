module

public import NLW.Scalar.JoinWavePhysicalPotential
public import NLW.Scalar.JoinedError

/-! # The localized potential as a real-linear terminal error -/

public section

open Filter MeasureTheory Set FourierTransform
open scoped ENNReal Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "μ[" a "]" => backwardSourceMeasure a
local notation "ν[" a "]" => Measure.restrict (volume : Measure ℝ) (Ioi a)
local notation "L[" a "]" => Lp ℂ 2 (μ[a])

private theorem potential_tail_measure (a : ℝ) :
    μ[a] = (ν[a]).prod (volume : Measure Space) := by
  rw [backwardSourceMeasure_eq_sourceTailMeasure, sourceTailMeasure]

private theorem potential_ae_prod_iff {a : ℝ} {f g : ST → ℂ} :
    (f =ᵐ[μ[a]] g) ↔ (f =ᵐ[(ν[a]).prod volume] g) := by
  rw [potential_tail_measure]

private theorem potential_hermitian_congr {a : ℝ} {f g : ST → ℂ}
    (hf : joint_hermitian_ae μ[a] f) (hfg : f =ᵐ[μ[a]] g) :
    joint_hermitian_ae μ[a] g := by
  rw [potential_tail_measure] at hf hfg ⊢
  exact hf.congr hfg

private theorem potentialField_add {a : ℝ} (U : ℤ → ℝ → ℝ)
    (Q : L[a] →L[ℝ] L[a]) (G : L[a] →L[ℝ] (L[a] × L[a])) (u v : L[a]) :
    backwardDecode U 0 (G (Q (u + v))).1 =ᵐ[μ[a]]
      backwardDecode U 0 (G (Q u)).1 + backwardDecode U 0 (G (Q v)).1 := by
  rw [map_add, map_add]
  filter_upwards [Lp.coeFn_add (G (Q u)).1 (G (Q v)).1] with q hq
  simp only [Prod.fst_add, backwardDecode, hq, Pi.add_apply, smul_add]

private theorem potentialField_smul {a : ℝ} (U : ℤ → ℝ → ℝ)
    (Q : L[a] →L[ℝ] L[a]) (G : L[a] →L[ℝ] (L[a] × L[a])) (r : ℝ) (u : L[a]) :
    backwardDecode U 0 (G (Q (r • u))).1 =ᵐ[μ[a]]
      r • backwardDecode U 0 (G (Q u)).1 := by
  rw [map_smul, map_smul]
  filter_upwards [Lp.coeFn_smul r (G (Q u)).1] with q hq
  simp only [Prod.smul_fst, backwardDecode, hq, Pi.smul_apply, smul_comm _ r]

/-- The physical localized potential composed with the encoded complementary
source and backward inverse is a continuous real-linear error. The regular
field estimate gives the spatial integrability needed to prove additivity
of the actual convolution on almost every slice. -/
theorem exists_joinWavePhysicalPotential_errorOperator
    {a h δ γ : ℝ} {A t : ℕ → ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (ht : ∀ i, 0 < t i) (hA : Tendsto A atTop atTop)
    (ha : Real.log h / δ < a)
    {χ : Space → ℝ} (hχc : HasCompactSupport χ) {V₀ : ℝ → ℝ} {W₀ : ST → ℝ}
    {D₀ D₁ C : ℝ} (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁) (hC : 0 ≤ C)
    (hcoeff : JoinWavePotentialBounds (tsupport χ) a D₀ D₁ (fun x ↦ (χ x : ℂ))
      (fun s _ ↦ (V₀ s : ℂ)) (fun s x ↦ (W₀ (s, x) : ℂ)))
    (Q : L[a] →L[ℝ] L[a]) (G : L[a] →L[ℝ] (L[a] × L[a]))
    {W : ST → ℝ} (hW : Measurable W) (hWpos : ∀ᵐ q ∂μ[a], 0 < W q)
    (hWeven : ∀ᵐ q ∂μ[a], W (q.1, -q.2) = W q) :
    let H := sourceScheduleScale h δ
    let expo := smoothLevelLimit γ (δ / 32) A t
    let U := backwardWaveWeight h δ γ A t
    let z := fun u : L[a] ↦ backwardDecode U 0 (G (Q u)).1
    let E := fun u : L[a] ↦ joinWavePotential H (fun x ↦ (χ x : ℂ))
      (fun s _ ↦ (V₀ s : ℂ)) (fun s x ↦ (W₀ (s, x) : ℂ)) (z u)
    (∀ u, MemLp (fun q : ST ↦ (U 0 q.1 * d4 (H q.1) (japaneseBracket q.2)) • z u q) 2 μ[a]) →
    (∀ u, Measurable (E u) ∧ MemLp (sourceX0Profile H W (E u)) 2 μ[a] ∧
      MemLp (sourceHighProfile H expo (E u)) 2 μ[a] ∧
      sourceX μ[a] H expo W (E u) ≤ C * H a ^ 2 * sourceXNorm μ[a] H expo W u) →
    (∀ u : L[a], joint_hermitian_ae μ[a] u → joint_hermitian_ae μ[a] (z u)) →
    ∃ T : L[a] →L[ℝ] L[a],
      (∀ u, sourceDecode H expo W (T u) =ᵐ[μ[a]] E u) ∧
      (∀ u, sourceXNorm μ[a] H expo W (T u) ≤ C * H a ^ 2 * sourceXNorm μ[a] H expo W u) ∧
      ‖T‖ ≤ 2 * (C * H a ^ 2) ∧
      (∀ u : L[a], joint_hermitian_ae μ[a] u → joint_hermitian_ae μ[a] (T u)) := by
  intro H expo U z E hreg hE hreal
  have hH : Measurable H :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).measurable
  have hf : Measurable expo := (contDiff_smoothLevelLimit γ (δ / 32) ht hA).continuous.measurable
  have hHpos (s : ℝ) : 0 < H s := mul_pos hh (Real.exp_pos _)
  have hHsmall {s : ℝ} (hs : s ∈ Ioi a) : H s < 1 := by
    have hlog := (log_inv_sourceScheduleScale_pos_iff hh hδ).mpr (ha.trans hs)
    rw [Real.log_inv, Left.neg_pos_iff] at hlog
    exact (Real.log_neg_iff (hHpos s)).mp hlog
  have hpos : ∀ᵐ q ∂μ[a], 0 < H q.1 ∧ H q.1 < 1 ∧ 0 < W q := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ), hWpos] with q hq hWq
    exact ⟨hHpos q.1, hHsmall hq.1, hWq⟩
  have hU (p : ℤ × ℤ) (_ : p ∈ backwardWavePairs) : Measurable (U p.2) :=
    measurable_backwardWaveWeight ht hA _
  have hz (u : L[a]) : Measurable (z u) :=
    (measurable_backwardTotalWeight hU).inv.smul (Lp.stronglyMeasurable (G (Q u)).1).measurable
  have hU₀ : Measurable (U 0) := measurable_backwardWaveWeight ht hA _
  have hU₀pos : ∀ᵐ s ∂ν[a], 0 < U 0 s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    exact backwardWaveWeight_pos hh hδ (ha.trans hs)
  let k := joinWavePhysicalCoefficient H χ V₀ W₀
  have hFourier (u : L[a]) : ∀ᵐ s ∂ν[a],
      (∀ᵐ ξ : Space, Integrable (fun η ↦ 𝓕 (k s) η * z u (s, ξ - η))) ∧
        ∀ ξ, E u (s, ξ) = ∫ η, 𝓕 (k s) η * z u (s, ξ - η) := by
    obtain ⟨_, _, hslice⟩ := exists_joinWavePhysicalPotential_fourier hχc hD₀ hD₁ hcoeff
      (hU₀.mul (hH.pow_const (20 : ℕ)))
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
        exact ⟨hHpos s, (hHsmall hs).le⟩)
      (hU₀pos.mono fun s hs ↦ mul_pos hs (pow_pos (hHpos s) _))
      (hz u) (memLp_joinWavePhysicalPotential_order_three_of_d4 hH hU₀ (hz u) (hreg u))
    exact hslice.mono fun s hs ↦ ⟨hs.2.2.2.2.1, hs.2.2.2.2.2.1⟩
  have hadd (u v : L[a]) : E (u + v) =ᵐ[μ[a]] E u + E v := by
    have hfield := potential_ae_prod_iff.mp (potentialField_add U Q G u v)
    apply potential_ae_prod_iff.mpr
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun (hE (u + v)).1 ((hE u).1.add (hE v).1))).mpr
    filter_upwards [Measure.ae_ae_of_ae_prod hfield, hFourier (u + v), hFourier u, hFourier v]
      with s hs hsum hu hv
    filter_upwards [hu.1, hv.1] with ξ hξu hξv
    change E (u + v) (s, ξ) = E u (s, ξ) + E v (s, ξ)
    rw [hsum.2 ξ, hu.2 ξ, hv.2 ξ, ← integral_add hξu hξv]
    apply integral_congr_ae
    filter_upwards [(volume.measurePreserving_sub_left ξ).quasiMeasurePreserving.ae hs] with η hη
    change z (u + v) (s, ξ - η) = z u (s, ξ - η) + z v (s, ξ - η) at hη
    rw [hη, mul_add]
  have hsmul (r : ℝ) (u : L[a]) : E (r • u) =ᵐ[μ[a]] r • E u := by
    have hfield := potential_ae_prod_iff.mp (potentialField_smul U Q G r u)
    apply potential_ae_prod_iff.mpr
    apply (Measure.ae_prod_iff_ae_ae
      (measurableSet_eq_fun (hE (r • u)).1 ((hE u).1.const_smul r))).mpr
    filter_upwards [Measure.ae_ae_of_ae_prod hfield, hFourier (r • u), hFourier u]
      with s hs hscale hu
    apply Eventually.of_forall
    intro ξ
    change E (r • u) (s, ξ) = r • E u (s, ξ)
    rw [hscale.2 ξ, hu.2 ξ, ← integral_smul]
    apply integral_congr_ae
    filter_upwards [(volume.measurePreserving_sub_left ξ).quasiMeasurePreserving.ae hs] with η hη
    change z (r • u) (s, ξ - η) = r • z u (s, ξ - η) at hη
    rw [hη, mul_smul_comm]
  have hC' : 0 ≤ C * H a ^ 2 := mul_nonneg hC (sq_nonneg _)
  obtain ⟨T, hrep, _, _⟩ := exists_sourceEncodedError hH hf hW hpos E
    (fun u ↦ sourceX0Profile H W (E u)) (fun u ↦ sourceHighProfile H expo (E u)) hC'
    (fun u ↦ (hE u).1.aestronglyMeasurable) hadd hsmul
    (fun u ↦ (hE u).2.1) (fun u ↦ (hE u).2.2.1) (fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl)
    (fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl)
    (fun u ↦ (le_add_of_nonneg_right lpNorm_nonneg).trans (hE u).2.2.2)
    (fun u ↦ (le_add_of_nonneg_left lpNorm_nonneg).trans (hE u).2.2.2)
  have hTX (u : L[a]) : sourceXNorm μ[a] H expo W (T u) ≤
      C * H a ^ 2 * sourceXNorm μ[a] H expo W u := by
    rw [sourceXNorm, sourceX_congr_ae (hrep u)]
    exact (hE u).2.2.2
  refine ⟨T, hrep, hTX, T.opNorm_le_bound (mul_nonneg zero_le_two hC') ?_, ?_⟩
  · intro u
    calc
      ‖T u‖ ≤ sourceXNorm μ[a] H expo W (T u) := (sourceXNorm_bounds hH hf hW hpos _).1
      _ ≤ (C * H a ^ 2) * sourceXNorm μ[a] H expo W u := hTX u
      _ ≤ (C * H a ^ 2) * (2 * ‖u‖) :=
        mul_le_mul_of_nonneg_left (sourceXNorm_bounds hH hf hW hpos _).2 hC'
      _ = (2 * (C * H a ^ 2)) * ‖u‖ := by rw [← mul_assoc, mul_comm (C * H a ^ 2) 2]
  · intro u hu
    have hEreal := joinWavePotential_joint_hermitian_of_real (hreal u hu) (hE u).1
    have hout := hEreal.sourceEncode (H := H) (f := expo) hWeven
    have heq : sourceEncode H expo W (E u) =ᵐ[μ[a]] T u := by
      refine EventuallyEq.trans ?_ (sourceEncode_decode_ae (f := expo) hpos)
      filter_upwards [hrep u] with q hq
      simp only [sourceEncode, hq]
    exact potential_hermitian_congr hout heq

/-- The operator bound tends to zero as the left endpoint moves to infinity. -/
theorem eventually_joinWavePhysicalPotential_errorNorm_le {h δ : ℝ} (hδ : 0 < δ) (C : ℝ)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ a in atTop, 2 * (C * sourceScheduleScale h δ a ^ 2) < ε := by
  have hH : Tendsto (sourceScheduleScale h δ) atTop (𝓝 0) := by
    change Tendsto (fun a : ℝ ↦ h * Real.exp (-δ * a)) atTop (𝓝 0)
    simpa only [Function.comp_apply, id_eq, neg_mul, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hδ)).const_mul h
  have hlim : Tendsto (fun a ↦ 2 * (C * sourceScheduleScale h δ a ^ 2)) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using ((hH.pow 2).const_mul C).const_mul 2
  exact hlim.eventually (gt_mem_nhds hε)

end NLW
