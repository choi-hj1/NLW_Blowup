module

public import NLW.Acoustic.GraphSelectionByCorrection
public import NLW.Acoustic.GraphJoinSignedBranchBounds

import NLW.Scalar.TemporalBranchLinearity
import NLW.Scalar.TemporalProjection

/-! # Regular graph selection with the signed temporal and backward branches -/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff ENNReal SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "ν[" a "]" => (volume.restrict (Ioi a) : Measure ℝ)
local notation "μs[" a "]" => Measure.prod (ν[a]) (volume : Measure Space)
local notation "E[" a "]" => Lp ℂ 2 μs[a]
local notation "J[" a "]" => jointConjReflection (ν[a])
local notation "μ[" a "]" => backwardSourceMeasure a
local notation "L[" a "]" => Lp ℂ 2 μ[a]

/-- The real-linear projection onto the reflection-fixed source coordinates. -/
@[expose] def graphJoinRealProjection (a : ℝ) : E[a] →L[ℝ] E[a] :=
  (1 / 2 : ℝ) •
    (ContinuousLinearMap.id ℝ (Lp ℂ 2 ((ν[a]).prod (volume : Measure Space))) +
      (J[a]).toContinuousLinearMap)

/-- Evaluate the real projection as the mean of a source and its reflection. -/
theorem graphJoinRealProjection_apply {a : ℝ} (F : E[a]) :
    graphJoinRealProjection a F = (1 / 2 : ℝ) • (F + J[a] F) := rfl

/-- The real projection is contractive. -/
theorem norm_graphJoinRealProjection_le (a : ℝ) : ‖graphJoinRealProjection a‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro F
  rw [one_mul, graphJoinRealProjection_apply, norm_smul, Real.norm_of_nonneg (by norm_num)]
  calc
    (1 / 2 : ℝ) * ‖F + J[a] F‖ ≤ (1 / 2 : ℝ) * (‖F‖ + ‖J[a] F‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ = ‖F‖ := by rw [(J[a]).norm_map]; ring

/-- Reflecting before or after the real projection gives the projected source. -/
theorem graphJoinRealProjection_reflection {a : ℝ} (F : E[a]) :
    graphJoinRealProjection a (J[a] F) = graphJoinRealProjection a F ∧
      J[a] (graphJoinRealProjection a F) = graphJoinRealProjection a F := by
  have hi := jointConjReflection_involutive (ν[a]) F
  simp only [graphJoinRealProjection_apply, map_smul, map_add, hi, add_comm, and_self]

/-- The real projection vanishes on the negative reflection eigenspace. -/
theorem graphJoinRealProjection_eq_zero_of_reflection_neg {a : ℝ} {F : E[a]}
    (hF : J[a] F = -F) : graphJoinRealProjection a F = 0 := by
  rw [graphJoinRealProjection_apply, hF, add_neg_cancel, smul_zero]

/-- Taking the real projection preserves the real part of an integrable
Fourier pairing with a Hermitian test and an even real multiplier. -/
theorem graphJoinRealProjection_integral_re {a : ℝ} {m : ST → ℝ} {w : ST → ℂ}
    (hm : ∀ᵐ z ∂μs[a], m (z.1, -z.2) = m z)
    (hw : joint_hermitian_ae (μs[a]) w) (F : E[a])
    (hF : Integrable (fun z ↦ (m z • F z) * conj (w z)) (μs[a]))
    (hJF : Integrable (fun z ↦ (m z • (J[a] F) z) * conj (w z)) (μs[a])) :
    (∫ z, ((m z • graphJoinRealProjection a F z) * conj (w z)).re ∂μs[a]) =
      ∫ z, ((m z • F z) * conj (w z)).re ∂μs[a] := by
  let q (U : E[a]) (z : ST) := ((m z • U z) * conj (w z)).re
  have hN : MeasurableEmbedding (fun z : ST ↦ (z.1, -z.2)) :=
    MeasurableEmbedding.prodMap MeasurableEmbedding.id measurableEmbedding_neg
  have hJ : (∫ z, q (J[a] F) z ∂μs[a]) = ∫ z, q F z ∂μs[a] := by
    rw [← (measurePreserving_joint_frequency_neg (ν[a])).integral_comp hN (q F)]
    apply integral_congr_ae
    filter_upwards [coeFn_jointConjReflection_ae F, hm, hw] with z h₁ h₂ h₃
    change ((m z • (J[a] F) z) * conj (w z)).re =
      ((m (z.1, -z.2) • F (z.1, -z.2)) * conj (w (z.1, -z.2))).re
    rw [h₁, h₂, h₃, Complex.real_smul, Complex.real_smul, Complex.conj_conj]
    rw [← Complex.conj_ofReal (m z), ← map_mul, ← map_mul, Complex.conj_re,
      Complex.conj_ofReal]
  have he : q (graphJoinRealProjection a F) =ᵐ[μs[a]]
      fun z ↦ (1 / 2 : ℝ) * (q F z + q (J[a] F) z) := by
    rw [graphJoinRealProjection_apply]
    filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (F + J[a] F), Lp.coeFn_add F (J[a] F)]
      with z h₁ h₂
    change ((m z • ((1 / 2 : ℝ) • (F + J[a] F)) z) * conj (w z)).re = _
    rw [h₁, Pi.smul_apply, h₂, Pi.add_apply]
    simp only [q, smul_add, add_mul, Complex.real_smul, mul_assoc, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re, mul_add]
    ring
  change (∫ z, q (graphJoinRealProjection a F) z ∂μs[a]) = ∫ z, q F z ∂μs[a]
  have hqF : Integrable (q F) μs[a] := hF.re
  have hqJF : Integrable (q (J[a] F)) μs[a] := hJF.re
  rw [integral_congr_ae he, integral_const_mul, integral_add hqF hqJF, hJ]
  ring

/-- Positive decoding weights and a strict operator norm bound give uniqueness
of solutions of the decoded Neumann equation. -/
theorem eq_of_sourceDecode_neumann_eq {a : ℝ} {H f : ℝ → ℝ} {W : ST → ℝ}
    (hpos : ∀ᵐ z ∂μ[a], 0 < H z.1 ∧ H z.1 < 1 ∧ 0 < W z)
    (J P : L[a] →L[ℝ] L[a]) (hsmall : ‖J + P‖ < 1)
    (E₁ E₂ : L[a] → ST → ℂ)
    (hJ : ∀ u, sourceDecode H f W (J u) =ᵐ[μ[a]] E₁ u)
    (hP : ∀ u, sourceDecode H f W (P u) =ᵐ[μ[a]] E₂ u)
    {F u v : L[a]}
    (hu : sourceDecode H f W u =ᵐ[μ[a]] sourceDecode H f W F - (E₁ u + E₂ u))
    (hv : sourceDecode H f W v =ᵐ[μ[a]] sourceDecode H f W F - (E₁ v + E₂ v)) :
    u = v := by
  have hfix (w : L[a])
      (hw : sourceDecode H f W w =ᵐ[μ[a]] sourceDecode H f W F - (E₁ w + E₂ w)) :
      w = F - (J + P) w := by
    have hadd : sourceDecode H f W ((J + P) w) =ᵐ[μ[a]] E₁ w + E₂ w := by
      filter_upwards [Lp.coeFn_add (J w) (P w), hJ w, hP w] with z hz hj hp
      rw [show (J + P) w = J w + P w from rfl]
      simp only [Pi.add_apply]
      rw [← hj, ← hp]
      simp only [sourceDecode, hz, Pi.add_apply, smul_add]
    have hsub := (sourceDecode_sub_ae F ((J + P) w)).trans
      (hadd.mono fun z hz ↦ congrArg (sourceDecode H f W F z - ·) hz)
    have he := hw.trans hsub.symm
    apply Lp.ext
    filter_upwards [he, hpos] with z hz hp
    exact (smul_right_injective ℂ
      (inv_ne_zero (sourceTotalWeight_pos (f := f) hp.1 hp.2.1 hp.2.2).ne')) hz
  have hd : u - v = -(J + P) (u - v) := by
    calc
      u - v = (F - (J + P) u) - (F - (J + P) v) := congrArg₂ (· - ·) (hfix u hu) (hfix v hv)
      _ = -(J + P) (u - v) := by rw [map_sub]; abel
  have hle : ‖u - v‖ ≤ ‖J + P‖ * ‖u - v‖ := by
    calc
      ‖u - v‖ = ‖(J + P) (u - v)‖ := by
        simpa only [norm_neg] using congrArg norm hd
      _ ≤ _ := (J + P).le_opNorm _
  by_contra hne
  have hnorm : 0 < ‖u - v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  exact (not_lt_of_ge hle) (mul_lt_of_lt_one_left hnorm hsmall)

private theorem neumann_error_commutes_of_eigenspaces {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (D E R : X →L[ℝ] X) (hD : ∀ x, D (D x) = x)
    (hpos : ∀ x, D x = x → D (R x) = R x)
    (hneg : ∀ x, D x = -x → D (E x) = -E x)
    (hR : ∀ x, R x = x - E (R x))
    (huniq : ∀ x y, y = x - E y → y = R x)
    (hsum : HasSum (fun n : ℕ ↦ (-E) ^ n) R) (x : X) :
    E (D x) = D (E x) := by
  have hRneg (y : X) (hy : D y = -y) : D (R y) = -(R y) := by
    have hp (n : ℕ) : D (((-E) ^ n) y) = -(((-E) ^ n) y) := by
      induction n with
      | zero => simpa only [pow_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply] using hy
      | succ n ih =>
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
        change D (-(E (((-E) ^ n) y))) = -(-(E (((-E) ^ n) y)))
        rw [map_neg, hneg _ ih]
    have hySum : HasSum (fun n : ℕ ↦ ((-E) ^ n) y) (R y) :=
      hsum.map ((ContinuousLinearMap.apply ℝ X) y) ((ContinuousLinearMap.apply ℝ X) y).continuous
    exact (hySum.map D D.continuous).unique (hySum.neg.congr_fun hp)
  have hcomm (y : X) : R (D y) = D (R y) := by
    have hp : D (y + D y) = y + D y := by rw [map_add, hD]; exact add_comm _ _
    have hm : D (y - D y) = -(y - D y) := by rw [map_sub, hD, neg_sub]
    have h₁ := hpos _ hp
    have h₂ := hRneg _ hm
    simp only [map_add, map_sub, neg_sub] at h₁ h₂
    have he : (2 : ℝ) • R (D y) = (2 : ℝ) • D (R y) := by
      rw [two_smul, two_smul]
      calc
        R (D y) + R (D y) = (R y + R (D y)) + (R (D y) - R y) := by abel
        _ = (D (R y) + D (R (D y))) + (D (R y) - D (R (D y))) :=
          congrArg₂ (· + ·) h₁.symm h₂.symm
        _ = D (R y) + D (R y) := by abel
    exact (smul_right_injective X (by norm_num : (2 : ℝ) ≠ 0)) he
  have he : R (x + E x) = x := (huniq _ _ (by abel)).symm
  have hd : R (D (x + E x)) = D x := by rw [hcomm, he]
  have hv := hR (D (x + E x))
  rw [hd, map_add] at hv
  calc
    E (D x) = (D x + D (E x)) - ((D x + D (E x)) - E (D x)) := by abel
    _ = D (E x) := by rw [← hv]; abel

private theorem sourceDecode_injective_ae {a : ℝ} {H f : ℝ → ℝ} {W : ST → ℝ}
    (hpos : ∀ᵐ z ∂μ[a], 0 < H z.1 ∧ H z.1 < 1 ∧ 0 < W z)
    {u v : L[a]} (he : sourceDecode H f W u =ᵐ[μ[a]] sourceDecode H f W v) : u = v := by
  apply Lp.ext
  filter_upwards [he, hpos] with z hz hp
  exact (smul_right_injective ℂ
    (inv_ne_zero (sourceTotalWeight_pos (f := f) hp.1 hp.2.1 hp.2.2).ne')) hz

private theorem ae_backward_iff {a : ℝ} {p : ST → Prop} :
    (∀ᵐ x ∂μ[a], p x) ↔ ∀ᵐ x ∂sourceTailMeasure a, p x := by
  rw [backwardSourceMeasure_eq_sourceTailMeasure]

private theorem reflect_congr {a : ℝ} {f g : ST → ℂ}
    (he : f =ᵐ[sourceTailMeasure a] g) :
    jointHermitianReflect f =ᵐ[sourceTailMeasure a] jointHermitianReflect g :=
  ((measurePreserving_joint_frequency_neg ν[a]).quasiMeasurePreserving.ae he).mono
    fun _ hx ↦ congrArg conj hx

private theorem backward_fixed_iff {a : ℝ} (u : L[a]) :
    graphJoinBackwardReflection a u = u ↔ joint_hermitian_ae μ[a] u := by
  constructor
  · intro h
    have he := graphJoinBackwardReflection_ae u
    rw [h] at he
    filter_upwards [he] with x hx
    rw [hx, jointHermitianReflect, Complex.conj_conj]
  · intro h
    apply Lp.ext
    filter_upwards [graphJoinBackwardReflection_ae u, h] with x hx hh
    change u (x.1, -x.2) = conj (u x) at hh
    rw [hx, jointHermitianReflect, hh, Complex.conj_conj]

private theorem signed_sourceDecode_reflection {a : ℝ} {H f : ℝ → ℝ} {W : ST → ℝ}
    (hW : ∀ x : ST, W (x.1, -x.2) = W x) (u : L[a]) :
    sourceDecode H f W (graphJoinBackwardReflection a u) =ᵐ[μ[a]]
      jointHermitianReflect (sourceDecode H f W u) := by
  filter_upwards [graphJoinBackwardReflection_ae u] with x hx
  simp only [sourceDecode, hx, jointHermitianReflect, sourceTotalWeight_frequency_neg x (hW x),
    Complex.real_smul, map_mul, Complex.conj_ofReal]

private theorem projected_inverse_pairing {a : ℝ} {m n : ST → ℝ} {P w : ST → ℂ}
    {S : E[a] →L[ℝ] E[a]}
    (hn : ∀ᵐ z ∂sourceTailMeasure a, n (z.1, -z.2) = n z)
    (hw : joint_hermitian_ae (sourceTailMeasure a) w)
    (hPair : ∀ F : E[a],
      Integrable (fun z ↦ (m z • S F z) * conj (P z)) (sourceTailMeasure a) ∧
      Integrable (fun z ↦ (n z • F z) * conj (w z)) (sourceTailMeasure a) ∧
      (∫ z, ((m z • S F z) * conj (P z)).re ∂sourceTailMeasure a) =
        ∫ z, ((n z • F z) * conj (w z)).re ∂sourceTailMeasure a) (F : E[a]) :
    Integrable (fun z ↦ (m z • S (graphJoinRealProjection a F) z) * conj (P z))
      (sourceTailMeasure a) ∧
    Integrable (fun z ↦ (n z • F z) * conj (w z)) (sourceTailMeasure a) ∧
    (∫ z, ((m z • S (graphJoinRealProjection a F) z) * conj (P z)).re ∂sourceTailMeasure a) =
      ∫ z, ((n z • F z) * conj (w z)).re ∂sourceTailMeasure a :=
  ⟨(hPair (graphJoinRealProjection a F)).1, (hPair F).2.1,
    (hPair (graphJoinRealProjection a F)).2.2.trans
      (graphJoinRealProjection_integral_re hn hw F (hPair F).2.1 (hPair (J[a] F)).2.1)⟩

local notation "L²" => Lp ℂ 2 (volume : Measure Space)

private theorem integral_smul_congr_on_tail {a : ℝ} {φ : ℝ → ℝ} {f g : ℝ → L²}
    (hφ : tsupport φ ⊆ Ioi a) (he : f =ᵐ[ν[a]] g) :
    (∫ s, φ s • f s) = ∫ s, φ s • g s := by
  have hz (s : ℝ) (hs : s ∉ Ioi a) : φ s = 0 :=
    image_eq_zero_of_notMem_tsupport (fun h ↦ hs (hφ h))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun s hs ↦ show φ s • f s = 0 by rw [hz s hs, zero_smul]),
    ← setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun s hs ↦ show φ s • g s = 0 by rw [hz s hs, zero_smul])]
  exact integral_congr_ae (he.mono fun s hs ↦ congrArg (φ s • ·) hs)

private theorem signed_temporal_branch_linearity {A t K : ℕ → ℝ} {h δ C a : ℝ}
    (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop) (ht : ∀ i, 0 < t i)
    (hA : ∀ i, 0 ≤ A i) (hδ : 0 ≤ δ) (ha : 0 ≤ a)
    (χ : 𝓢(Space, ℂ)) (hχ : ∀ x, conj (χ x) = χ x)
    (S : E[a] →L[ℝ] E[a]) (hS : ∀ F, S (J[a] F) = J[a] (S F))
    (hzero : ∀ F, J[a] F = -F → S F = 0) (V : E[a] → ST → ℂ) :
    let m := fun z ↦ (weightedLevelFrequencyWeight hs t K (100 * δ) h δ C z)⁻¹
    let wF := fun (F : E[a]) z ↦ m z • S F z
    let w := fun F ↦ jointSpatialSlice (wF F)
    let g := fun F ↦ (temporalPhysicalCutoffCoefficient χ).applyCutoff (wF F)
    (∀ F, Measurable (V F)) →
    (∀ F, ∀ᵐ s ∂ν[a], temporalPDECutoff 0 χ (w F s) =ᵐ[volume]
      fun ξ ↦ g F (s, ξ)) →
    (∀ F, Nonempty (TemporalBranchRepresentative a (g F) (V F))) →
    (∀ F (φ : ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ioi a →
      (∫ s, deriv φ s • backwardBesselLower 2 (jointSpatialSlice (g F) s)) =
        -(∫ s, φ s • jointSpatialSlice (temporalHnegTwoProfile (V F)) s)) →
    (∀ (r s : ℝ) F G, g (r • F + s • G) =ᵐ[sourceTailMeasure a] r • g F + s • g G) ∧
    (∀ (r s : ℝ) F G, V (r • F + s • G) =ᵐ[sourceTailMeasure a] r • V F + s • V G) ∧
    (∀ F, g (J[a] F) =ᵐ[sourceTailMeasure a] jointHermitianReflect (g F) ∧
      V (J[a] F) =ᵐ[sourceTailMeasure a] jointHermitianReflect (V F)) ∧
    (∀ F, J[a] F = -F → g F =ᵐ[sourceTailMeasure a] 0 ∧ V F =ᵐ[sourceTailMeasure a] 0) := by
  classical
  intro m wF w g hVm hq hrep hweak
  let rep := fun F ↦ Classical.choice (hrep F)
  have hwm (F : E[a]) := memLp_jointSpatialSlice (ν := ν[a])
    (memLp_sourceMinusWeight_decode (K := K) (h := h) (C := C)
      ht hA hs (mul_nonneg (by norm_num : (0 : ℝ) ≤ 100) hδ) hδ ha (S F)).1
  have hqeq (F : E[a]) :
      (fun s ↦ temporalPDECutoff 0 χ (w F s)) =ᵐ[ν[a]] jointSpatialSlice (g F) := by
    filter_upwards [hq F, (memLp_jointSpatialSlice (ν := ν[a]) (rep F).field_profile_memLp).2.1]
      with s h₁ h₂
    exact Lp.ext (h₁.trans h₂.symm)
  have hderiv (F : E[a]) :
      (rep F).derivative =ᵐ[ν[a]] jointSpatialSlice (temporalHnegTwoProfile (V F)) := by
    filter_upwards [(rep F).derivative_slice] with s h₁
    exact Lp.ext (h₁.trans (jointSpatialSlice_ae ((Lp.memLp _).ae_eq h₁)).symm)
  have hw' (F : E[a]) (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ)
      (hφc : HasCompactSupport φ) (hφs : tsupport φ ⊆ Ioi a) :
      (∫ s, deriv φ s • backwardBesselLower 2 (temporalPDECutoff 0 χ (w F s))) =
        -(∫ s, φ s • (rep F).derivative s) := by
    rw [integral_smul_congr_on_tail (tsupport_deriv_subset.trans hφs)
      ((hqeq F).mono fun _ h ↦ congrArg (backwardBesselLower 2) h),
      integral_smul_congr_on_tail hφs (hderiv F)]
    exact hweak F φ hφ hφc hφs
  obtain ⟨hg, hv, hgr, hvr⟩ := temporal_branch_linearity χ hχ S hS m
    (fun z ↦ congrArg Inv.inv (weightedLevelFrequencyWeight_even hs t K (100 * δ) h δ C z))
    w (fun F ↦ (rep F).derivative) (fun F ↦ TemporalBranchRepresentative.velocity (V F)) g V
    (fun F ↦ (hwm F).1.locallyIntegrable (by norm_num)) (fun F ↦ (hwm F).2.1)
    hq (fun F ↦ (rep F).field_profile_memLp.aestronglyMeasurable) hVm
    (fun F r _ ↦ (rep F).derivative_memLp_on r)
    (fun F ↦ (rep F).velocity_slice) (fun F ↦ (rep F).lower_velocity) hw'
  refine ⟨hg, hv, fun F ↦ ⟨hgr F, hvr F⟩, ?_⟩
  intro F hF
  have he : S F = S 0 := by rw [hzero F hF, map_zero]
  have hwEq : w F = w 0 := by simp only [w, wF, he]
  have hgEq : g F = g 0 := by simp only [g, wF, he]
  have huEq : (rep F).derivative =ᵐ[ν[a]] (rep 0).derivative := by
    apply ae_eq_of_weak_time_deriv_Ioi
      (locallyIntegrableOn_of_locallyIntegrable_restrict ((rep F).derivative_memLp.locallyIntegrable (by norm_num)))
      (locallyIntegrableOn_of_locallyIntegrable_restrict ((rep 0).derivative_memLp.locallyIntegrable (by norm_num)))
      (hw' F)
    simpa only [hwEq] using hw' 0
  have hvEq : V F =ᵐ[sourceTailMeasure a] V 0 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hVm F) (hVm 0))).mpr
    filter_upwards [huEq, (rep F).derivative_slice, (rep 0).derivative_slice] with s hs h₁ h₂
    rw [hs] at h₁
    filter_upwards [h₁.symm.trans h₂] with ξ hξ
    change (japaneseBracket ξ ^ (2 : ℕ))⁻¹ • V F (s, ξ) =
      (japaneseBracket ξ ^ (2 : ℕ))⁻¹ • V 0 (s, ξ) at hξ
    exact (smul_right_injective ℂ
      (inv_ne_zero (pow_ne_zero _ (japaneseBracket_pos ξ).ne'))) hξ
  have hg0 := hg 0 0 F F
  have hv0 := hv 0 0 F F
  simp only [zero_smul, add_zero] at hg0 hv0
  exact ⟨(EventuallyEq.of_eq hgEq).trans hg0, hvEq.trans hv0⟩

section Selection

variable {h δ C_b a₀ t₀ : ℝ}
variable {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ}
variable {β βt : Fin 3 → ℝ → ℝ} {dInf : Fin 3 → Fin 3 → ℝ → ℝ} {WInf : ℝ → ℝ}

local notation "H" => sourceScheduleScale h δ
local notation "bδ[" p "]" => graphTrialDensityRate p δ
local notation "JB[" a "]" => graphJoinBackwardReflection a
local notation "ref" => jointHermitianReflect

/-- The signed correction and the regular selection share the same low, high,
and Neumann maps. With the real-test inverse supplied on the tail, both cutoff
identities hold for every source using the maps chosen on that tail. -/
theorem RegularGraphTrial.exists_joinGeometry_signed_selection
    (graph : RegularGraphTrial h δ t₀) (p : ℕ) (b₀ : ℕ → ℝ)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (hCb : 1 ≤ C_b)
    (ha₀ : 0 ≤ a₀)
    {K₀ : Set Space} (hK₀ : IsCompact K₀)
    (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    {V₀ : ℝ → ℝ} {W₀ : ST → ℝ} (hW₀ : ContDiff ℝ ∞ W₀)
    (hβ : ∀ i, Measurable (β i)) (hβt : ∀ i, Measurable (βt i))
    (hdInf : ∀ i j, Measurable (dInf i j)) (hWInf : Measurable WInf)
    (hBj : ∀ i, JoinCoefficientJetBounds K₀ (Ioi a₀) H 2 (fun s x ↦ B (s, x) i) (β i))
    (hBtj : ∀ i, JoinCoefficientJetBounds K₀ (Ioi a₀) H 1
      (fun s x ↦ (fderiv ℝ B (s, x) (1, 0)) i) (βt i))
    (hdj : ∀ i j, JoinCoefficientJetBounds K₀ (Ioi a₀) H 1
      (fun s x ↦ d i j (s, x)) (dInf i j))
    (hWj : JoinCoefficientJetBounds K₀ (Ioi a₀) H 0 (curry W₀) WInf)
    (Bbase : ℝ → Space) (dbase : Fin 3 → Fin 3 → ℝ → ℝ)
    (hBbase : ContDiff ℝ ∞ Bbase) (hdbase : ∀ i j, ContDiff ℝ ∞ (dbase i j))
    (hB_out : ∀ s x, x ∉ K₀ → B (s, x) = Bbase s)
    (hd_out : ∀ i j s x, x ∉ K₀ → d i j (s, x) = dbase i j s)
    {M ell : ℝ} (hM : 0 ≤ M) (hell : 0 < ell)
    (hβc : ∀ s ∈ Ioi a₀, ∀ i, ‖Bbase s i‖ ≤ M)
    (hgc : ∀ s ∈ Ioi a₀, ∀ i j, ‖dbase i j s‖ ≤ M ∧ ‖deriv (dbase i j) s‖ ≤ M)
    (hβjet : ∀ s ∈ Ioi a₀, ∀ i n, n ≤ 7 → ∀ x,
      ‖iteratedFDeriv ℝ n (fun y ↦ B (s, y) i - Bbase s i) x‖ ≤ M)
    (hgjet : ∀ s ∈ Ioi a₀, ∀ i j n, n ≤ 6 → ∀ x,
      ‖iteratedFDeriv ℝ n (fun y ↦ d i j (s, y) - dbase i j s) x‖ ≤ M)
    (hgdjet : ∀ s ∈ Ioi a₀, ∀ i j n, n ≤ 2 → ∀ x,
      ‖iteratedFDeriv ℝ n (fun y ↦ fderiv ℝ (d i j) (s, y) (1, 0) - deriv (dbase i j) s) x‖ ≤ M)
    (hsymm : ∀ s x i j, d i j (s, x) = d j i (s, x))
    (helliptic : ∀ s ∈ Ioi a₀, ∀ x (η : Fin 3 → ℝ),
      ell * (∑ i, η i ^ 2) ≤ ∑ i, ∑ j, d i j (s, x) * (η i * η j))
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hVboundTail : ∀ s ∈ Ioi a₀, ‖V₀ s‖ ≤ M₀)
    (hWtail : ∀ s ∈ Ioi a₀, ContDiff ℝ 8 (fun x ↦ W₀ (s, x)) ∧
      ∀ n : ℕ, n ≤ 8 → ∀ x, ‖iteratedFDeriv ℝ n (fun y ↦ W₀ (s, y)) x‖ ≤ M₁)
    {B₀ : ℝ}
    (v : Fin 3 → BackwardBesselCoefficientFamily)
    (m : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily)
    {Wconst : ℝ → ℂ} {Vprofile : ℝ → 𝓢(Space, ℂ)}
    (hWconst : Continuous Wconst) (hVprofile : Continuous Vprofile)
    (hV₀ : Continuous V₀) (hB₀ : 0 ≤ B₀) (hVbound : ∀ x, |V₀ x| ≤ B₀)
    (hV : ContDiff ℝ ∞ (fun z : ST ↦ W₀ z +
      (sourceScheduleScale h δ z.1 ^ (2 : ℕ))⁻¹ * V₀ z.1))
    (hmatch : ∀ t i x,
      backwardBesselPhysicalCoefficient ((v i).constant t) ((v i).profile t) x = (B (t, x) i : ℂ))
    (hmatchDeriv : ∀ t i x,
      backwardBesselPhysicalCoefficient ((v i).constantDeriv t) ((v i).profileDeriv t) x =
        ((fderiv ℝ B (t, x) (1, 0)) i : ℂ))
    (hmetric : ∀ t i j x,
      backwardBesselPhysicalCoefficient ((m j i).constant t) ((m j i).profile t) x =
        (d i j (t, x) : ℂ))
    (hW : ∀ t x, backwardBesselPhysicalCoefficient (Wconst t) (Vprofile t) x = (W₀ (t, x) : ℂ)) :
    let geom := graph.joinGeometry
    let Ω := ball (0 : Space) graph.joinCoefficientRadius
    let hc := contDiff_backwardHalfDivergenceShift hB (-bδ[p])
    ∃ (ε : ℕ → ℝ) (aMoment : ℝ) (delay : ℕ → ℝ),
      (∀ i, ε i ∈ Ioc (0 : ℝ) 1) ∧ a₀ ≤ aMoment ∧ (∀ i, b₀ i ≤ delay i) ∧
    ∀ {A t K : ℕ → ℝ}
      (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
      (ht : ∀ i, 0 < t i),
      (∀ i, 0 ≤ A i) →
      (∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) →
      1 ≤ K 0 → (∀ i, 2 * K i ≤ K (i + 1)) →
      (∀ i x, A i - Real.sqrt (A i) ≤ x →
        K i ≤ Real.log (H x)⁻¹ ^ (1 / 16 : ℝ)) →
      (∀ x > aMoment,
        0 < (sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hs x).card →
        H x ≤ ε (sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hs x).card) →
      Monotone (fun i ↦ A i - Real.sqrt (A i)) →
      (∀ i, delay i ≤ A i - Real.sqrt (A i)) →
      (∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ A i - Real.sqrt (A i)) →
      (∀ᶠ a in atTop,
        let plus := weightedLevelFrequencyWeight hs t K (100 * δ) h δ C_b⁻¹
        let minus := weightedLevelFrequencyWeight hs t K (100 * δ) h δ C_b
        let Vpot := fun z : ST ↦ W₀ z + H z.1 ^ (-2 : ℤ) * V₀ z.1
        let adjoint := weightedLevelWaveAdjoint (Ioi a ×ˢ Ω) (V := Vpot) hB hc hd
        ∃ S : E[a] →L[ℝ] E[a], ‖S‖ ≤ 1 ∧
          (∀ F, S (J[a] F) = J[a] (S F)) ∧
          ∀ F (test : weightedLevelCompactTests (Ioi a ×ˢ Ω)),
            let l := fun z ↦ ((minus z)⁻¹ • S F z) * conj (weightedLevelTestFourier (adjoint test) z)
            let r := fun z ↦ (weightedFourierSourceReciprocal (levelDelayLog h δ) plus z • F z) *
              conj (weightedLevelTestFourier (test : ST → ℝ) z)
            Integrable l (sourceTailMeasure a) ∧ Integrable r (sourceTailMeasure a) ∧
              (∫ z, (l z).re ∂sourceTailMeasure a) = ∫ z, (r z).re ∂sourceTailMeasure a) →
      ∃ a₂ ≥ a₀, ∃ ha₂ : 0 ≤ a₂,
        ∃ (sel : GraphRegularSelection h δ C_b a₂ (sourceActiveLevels _ hs) K
            (smoothStageIncrement A t δ)) (Vreg : ∀ a, E[a] →L[ℝ] E[a])
          (S : ∀ a, E[a] →L[ℝ] E[a])
          (V : ∀ a, E[a] → ST → ℂ)
          (R Q : ∀ a, L[a] →L[ℝ] L[a])
          (G : ∀ a, L[a] →L[ℝ] (L[a] × L[a])),
        ∀ a (ha : a₂ ≤ a),
          let U := backwardWaveWeight h δ (100 * δ) A t
          let enc := weightedTemporalJoinSourceEncode (K := K) (C_b := C_b)
            hs ht hh hh₁ hδ (ha₂.trans ha)
          let low := fun F ↦ (temporalPhysicalCutoffCoefficient geom.χ₁).applyCutoff
            (fun z ↦ (weightedLevelFrequencyWeight hs t K (100 * δ) h δ C_b z)⁻¹ • S a F z)
          let corr := fun F : E[a] ↦ R a ((graphJoinSourceEquiv a).symm F)
          let pre := fun F : E[a] ↦
            let c := corr F
            let u := G a (Q a c)
            let f := enc (graphJoinSourceEquiv a c)
            graphJoinUncutPair geom.ρ h δ (low f) (V a f)
              (backwardDecode U 0 u.1) (backwardDecode U 1 u.2)
          ∀ F : E[a],
            graphJoinSourceEquiv a (corr (J[a] F)) = J[a] (graphJoinSourceEquiv a (corr F)) ∧
            sel.Q a (J[a] F) = J[a] (sel.Q a F) ∧ Vreg a (J[a] F) = J[a] (Vreg a F) ∧
            uncurry (sel.q a F) =ᵐ[sourceTailMeasure a] joinRegularCutoff geom.ψ (pre F).1 ∧
            uncurry (sel.q' a F) =ᵐ[sourceTailMeasure a] joinRegularCutoff geom.ψ (pre F).2 := by
  classical
  intro geom Ω hc
  let χ := fun x : Space ↦ (geom.ψ x).re
  have hχ : ContDiff ℝ ∞ χ := Complex.reCLM.contDiff.comp geom.ψ.smooth'
  have hχc : HasCompactSupport χ := geom.outer_compact.comp_left Complex.zero_re
  obtain ⟨_, _, _, D₀, D₁, hD₀, hD₁, hcoeff⟩ :=
    exists_joinWavePhysicalPotential_bounds hχ hχc hV₀.measurable hW₀.continuous.measurable
      hM₀ hM₁ hVboundTail hWtail
  obtain ⟨ε, aMoment, Ttemporal, Ctemporal, delay, D, Derror, Cpot, Creg,
    hε, hMoment, _, hCt, hDelay, _, _, _, hCr, _, _, hCorrection⟩ :=
    graph.exists_joinGeometry_signed_correction_with_branch_bounds p b₀ hh hh₁ hδ hCb ha₀
      hK₀ hB hd hW₀ hβ hβt hdInf hWInf hBj hBtj hdj hWj Bbase dbase hBbase hdbase hB_out
      hd_out hM hell hβc hgc hβjet hgjet hgdjet hsymm helliptic hM₀ hM₁ hVboundTail hWtail
      v m hWconst hVprofile hV₀ hB₀ hVbound hV hmatch hmatchDeriv hmetric hW
  have hCb' : 0 < C_b := zero_lt_one.trans_le hCb
  obtain ⟨aCut, C₁, C₂, dCut, haCut, _, _, hSelect⟩ :=
    exists_graphRegularSelection_of_wave_correction geom.ρ geom.ψ geom.kernel_plateau
      geom.kernel_compact geom.kernel_even geom.kernel_real geom.outer_real hh hh₁ hδ hCb'
      bδ[p] hB hd hsymm hχc (V₀ := V₀) (W₀ := W₀) hD₀ hD₁
  refine ⟨ε, aMoment, fun i ↦ max (delay i) (dCut i), hε, hMoment,
    fun i ↦ (hDelay i).trans (le_max_left _ _), ?_⟩
  intro A t K hs ht hA hgaps hK₀' hKdouble hcap hbudget hmono hactivation hdelayK hInv
  have hK (i : ℕ) : 1 ≤ K i := by
    induction i with
    | zero => exact hK₀'
    | succ i hi => exact (show 1 ≤ 2 * K i by linarith only [hi]).trans (hKdouble i)
  have hlim : Tendsto A atTop atTop :=
    tendsto_atTop_mono (fun i ↦ sub_le_self _ (Real.sqrt_nonneg (A i))) hs
  obtain ⟨aBranch, haBranch, haBranch₀, hBLog, hBranch⟩ :=
    hCorrection hs ht hA hgaps hK₀' hKdouble hcap hbudget hmono
      (fun i ↦ (le_max_left _ _).trans (hactivation i)) hdelayK
  obtain ⟨aInv, hInvTail⟩ := eventually_atTop.mp hInv
  let a₁ := max aBranch (max aInv (max aCut ((Real.log h + 1) / δ)))
  have haB : aBranch ≤ a₁ := le_max_left _ _
  have haI : aInv ≤ a₁ := (le_max_left _ _).trans (le_max_right _ _)
  have haC : aCut ≤ a₁ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have haL : (Real.log h + 1) / δ ≤ a₁ :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have ha₁ (a : ℝ) (ha : a₁ ≤ a) : 0 ≤ a := haBranch₀.trans (haB.trans ha)
  have hlog (a : ℝ) (ha : a₁ ≤ a) : Real.log h / δ < a := hBLog.trans_le (haB.trans ha)
  have hlate (a : ℝ) (ha : a₁ ≤ a) (s : ℝ) (hs' : s ∈ Ioi a) : 1 < Real.log (H s)⁻¹ := by
    have h := (div_lt_iff₀ hδ).mp ((haL.trans ha).trans_lt hs')
    rw [log_inv_sourceScheduleScale hh, Real.log_inv]
    linarith only [h]
  let plus := weightedLevelFrequencyWeight hs t K (100 * δ) h δ C_b⁻¹
  have hplusEq : sourcePlusWeight (sourceActiveLevels _ hs) K (smoothStageIncrement A t δ)
      (fun s ↦ (100 * δ) * s) H C_b = plus := rfl
  let minus := weightedLevelFrequencyWeight hs t K (100 * δ) h δ C_b
  let f := smoothLevelLimit (100 * δ) (δ / 32) A t
  let U := backwardWaveWeight h δ (100 * δ) A t
  have hplus (x : ST) : plus (x.1, -x.2) = plus x :=
    weightedLevelFrequencyWeight_even hs t K (100 * δ) h δ C_b⁻¹ x
  choose S₀ hS₀ hS₀r hPair₀ using fun a (ha : a₁ ≤ a) ↦ hInvTail a (haI.trans ha)
  let S (a : ℝ) : E[a] →L[ℝ] E[a] :=
    if ha : a₁ ≤ a then (S₀ a ha).comp (graphJoinRealProjection a) else 0
  have hS (a : ℝ) (ha : a₁ ≤ a) : ‖S a‖ ≤ 1 := by
    rw [show S a = (S₀ a ha).comp (graphJoinRealProjection a) by simp only [S, dite_eq_left ha]]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (hS₀ a ha) (norm_graphJoinRealProjection_le a) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul _))
  have hSr (a : ℝ) (ha : a₁ ≤ a) (F : E[a]) : S a (J[a] F) = J[a] (S a F) := by
    have he := graphJoinRealProjection_reflection F
    simp only [S, dite_eq_left ha, ContinuousLinearMap.comp_apply, he.1, ← hS₀r a ha, he.2]
  have hSn (a : ℝ) (ha : a₁ ≤ a) (F : E[a]) (hF : J[a] F = -F) : S a F = 0 := by
    simp only [S, dite_eq_left ha, ContinuousLinearMap.comp_apply,
      graphJoinRealProjection_eq_zero_of_reflection_neg hF, map_zero]
  have hTail (a : ℝ) (ha : a₁ ≤ a) :=
    hBranch a (haB.trans ha) (S a) (hS a ha) (hSr a ha) (hSn a ha) (by
      intro F test l r
      have he := weightedFourierSourceReciprocal_even (t := a) (levelDelayLog h δ) (ae_of_all _ hplus)
      have hhTest := joint_hermitian_ae_weightedLevelTestFourier (test : ST → ℝ) ν[a]
      simp only [l, r, S, dite_eq_left ha]
      exact projected_inverse_pairing he hhTest (fun F ↦ hPair₀ a ha F test) F)
  choose _ V₀' comm E₀ Q₀ G₀ J₀ P₀ R₀ hgraph hQ hVrep hRep hWeak _ hComm hE₀ _
    _ hJ hP _ _ hSmall hFix hSum hUnique hX hHigh _ hReal _ _ _
    using hTail
  let g (a : ℝ) (F : E[a]) := (temporalPhysicalCutoffCoefficient geom.χ₁).applyCutoff
    (fun z ↦ (minus z)⁻¹ • S a F z)
  let V (a : ℝ) (F : E[a]) := if ha : a₁ ≤ a then V₀' a ha F else 0
  let Q (a : ℝ) : L[a] →L[ℝ] L[a] := if ha : a₁ ≤ a then Q₀ a ha else 0
  let G (a : ℝ) : L[a] →L[ℝ] (L[a] × L[a]) := if ha : a₁ ≤ a then G₀ a ha else 0
  let R (a : ℝ) : L[a] →L[ℝ] L[a] := if ha : a₁ ≤ a then R₀ a ha else 0
  let E₁ (a : ℝ) (u : L[a]) := if ha : a₁ ≤ a then E₀ a ha (graphJoinSourceEquiv a u) else 0
  have hlin (a : ℝ) (ha : a₁ ≤ a) :=
    signed_temporal_branch_linearity hs ht hA hδ.le (ha₁ a ha) geom.χ₁
      (fun x ↦ Complex.ext (Complex.conj_re _) (by rw [Complex.conj_im, geom.input_real, neg_zero]))
      (S a) (hSr a ha) (hSn a ha) (V₀' a ha)
      (fun F ↦ (hVrep a ha F).1) (fun F ↦ (hVrep a ha F).2.1) (hRep a ha) (hWeak a ha)
  have hpos (a : ℝ) (ha : a₁ ≤ a) :
      ∀ᵐ x ∂μ[a], 0 < H x.1 ∧ H x.1 < 1 ∧ 0 < plus x := by
    rw [backwardSourceMeasure_eq_sourceTailMeasure]
    exact ae_weighted_join_source_pos (t := t) (K := K) (C_b := C_b) hs hh hh₁ hδ (ha₁ a ha)
  let decode (a : ℝ) (u : L[a]) := sourceDecode H f plus u
  let z (a : ℝ) (u : L[a]) := backwardDecode U 0 (G a (Q a u)).1
  let E₂ (a : ℝ) (u : L[a]) := joinWavePotential H (fun x ↦ (χ x : ℂ))
    (fun s _ ↦ (V₀ s : ℂ)) (fun s x ↦ (W₀ (s, x) : ℂ)) (z a u)
  have hDecodeJ (a : ℝ) (ha : a₁ ≤ a) (u : L[a]) :
      decode a (J₀ a ha u) =ᵐ[μ[a]] E₁ a u := by
    simpa only [E₁, dite_eq_left ha, decode, f, hplusEq] using hJ a ha u
  have hDecodeP (a : ℝ) (ha : a₁ ≤ a) (u : L[a]) :
      decode a (P₀ a ha u) =ᵐ[μ[a]] E₂ a u := by
    simpa only [E₂, z, Q, G, dite_eq_left ha, decode, f, hplusEq, U, χ, geom] using hP a ha u
  have hQrep (a : ℝ) (ha : a₁ ≤ a) (u : L[a]) :
      Q a u =ᵐ[μ[a]] backwardEncode U 1 (joinBackwardSource geom.ρ h δ (decode a u)) := by
    simpa only [Q, dite_eq_left ha, decode, f, hplusEq, U, geom] using hQ a ha u
  have hRealE₁ (a : ℝ) (ha : a₁ ≤ a) (w : L[a]) :
      E₁ a (JB[a] w) =ᵐ[μ[a]] ref (E₁ a w) := by
    have hGraph := hgraph a ha
    have hcoeffa := hcoeff a ((le_max_left _ _).trans (haBranch.trans (haB.trans ha)))
    have hQcomm := graphJoin_complement_reflection hplus geom.kernel_even geom.kernel_real U (Q a)
      (hQrep a ha)
    have hPcomm (u : L[a]) : P₀ a ha (JB[a] u) = JB[a] (P₀ a ha u) := by
      have hz : z a (JB[a] u) =ᵐ[μ[a]] ref (z a u) := by
        dsimp only [z]
        rw [hQcomm u]
        simpa only [G, dite_eq_left ha, U] using
          (backwardWaveGraph_reflection hh hδ ht hlim (hlog a ha) bδ[p] hB hd hGraph (Q a u)).1
      have hp := graphJoin_potential_reflection hh hδ ht hlim (hlog a ha) hχc hD₀ hD₁ hcoeffa
        (G a (Q a u)).1 (G a (Q a (JB[a] u))).1 hz
      apply sourceDecode_injective_ae (f := f) (hpos a ha)
      have hpr : ref (E₂ a u) =ᵐ[μ[a]] ref (decode a (P₀ a ha u)) :=
        ae_backward_iff.mpr (reflect_congr (ae_backward_iff.mp (hDecodeP a ha u).symm))
      have hd : decode a (JB[a] (P₀ a ha u)) =ᵐ[μ[a]] ref (decode a (P₀ a ha u)) :=
        signed_sourceDecode_reflection hplus (P₀ a ha u)
      exact (hDecodeP a ha _).trans (hp.trans (hpr.trans hd.symm))
    have hJneg (u : L[a]) (hu : JB[a] u = -u) : J₀ a ha u = 0 := by
      let e := graphJoinSourceEquiv a u
      let enc := weightedTemporalJoinSourceEncode (K := K) (C_b := C_b) hs ht hh hh₁ hδ (ha₁ a ha)
      have he : J[a] e = -e := (graphJoinSourceEquiv_reflection_neg_iff u).mpr hu
      have hencNeg : J[a] (enc e) = -(enc e) := by
        rw [← weightedTemporalJoinSourceEncode_reflection hs ht hh hh₁ hδ (ha₁ a ha) e, he]
        have hn := weightedTemporalJoinSourceEncode_smul_add (C := C_b) (K := K) hs ht hh hh₁ hδ
          (ha₁ a ha) (-1) 0 e e
        simp only [neg_one_smul, zero_smul, add_zero] at hn
        exact hn
      obtain ⟨hg, hv⟩ := (hlin a ha).2.2.2 (enc e) hencNeg
      have hz : joinGraphLowError geom.ψ geom.ρ h δ (-bδ[p]) B d
          (curry W₀) β βt dInf WInf (g a (enc e)) (V₀' a ha (enc e)) =ᵐ[μ[a]] 0 :=
        graphJoin_low_error_eq_zero geom.ψ geom.ρ _ _ _ _
          (ae_backward_iff.mpr hg) (ae_backward_iff.mpr hv)
      have herr := ((hE₀ a ha e).2.symm.trans (hComm a ha e).2)
      have hz' : E₁ a u =ᵐ[μ[a]] 0 := by
        rw [show E₁ a u = E₀ a ha e by simp only [E₁, dite_eq_left ha, e]]
        exact ae_backward_iff.mpr (herr.trans (ae_backward_iff.mp hz))
      apply sourceDecode_injective_ae (f := f) (hpos a ha)
      exact (hDecodeJ a ha u).trans (hz'.trans (by
        filter_upwards [Lp.coeFn_zero ℂ 2 μ[a]] with x hx
        simp only [sourceDecode, hx, Pi.zero_apply, smul_zero]))
    have hEcomm := neumann_error_commutes_of_eigenspaces (JB[a]) (J₀ a ha + P₀ a ha) (R₀ a ha)
      (fun x ↦ by
        apply (graphJoinSourceEquiv a).injective
        rw [graphJoinSourceEquiv_backwardReflection, graphJoinSourceEquiv_backwardReflection]
        exact jointConjReflection_involutive ν[a] (graphJoinSourceEquiv a x))
      (fun x hx ↦ (backward_fixed_iff _).mpr
        (hReal a ha x ((backward_fixed_iff x).mp hx)).1)
      (fun x hx ↦ by
        change JB[a] (J₀ a ha x + P₀ a ha x) = -(J₀ a ha x + P₀ a ha x)
        rw [hJneg x hx, zero_add, ← hPcomm, hx, map_neg])
      (hFix a ha) (hUnique a ha) (hSum a ha) w
    have hJcomm : J₀ a ha (JB[a] w) = JB[a] (J₀ a ha w) := by
      change J₀ a ha (JB[a] w) + P₀ a ha (JB[a] w) =
        JB[a] (J₀ a ha w + P₀ a ha w) at hEcomm
      rw [map_add, hPcomm] at hEcomm
      exact add_right_cancel hEcomm
    have hd : decode a (JB[a] (J₀ a ha w)) =ᵐ[μ[a]] ref (decode a (J₀ a ha w)) :=
      signed_sourceDecode_reflection hplus (J₀ a ha w)
    rw [← hJcomm] at hd
    exact (hDecodeJ a ha _).symm.trans (hd.trans
      (ae_backward_iff.mpr (reflect_congr (ae_backward_iff.mp (hDecodeJ a ha w)))))
  have hEq (a : ℝ) (ha : a₁ ≤ a) (F : L[a]) :
      decode a (R a F) =ᵐ[μ[a]] decode a F - (E₁ a (R a F) + E₂ a (R a F)) := by
    have hr : R a F = F - (J₀ a ha + P₀ a ha) (R a F) := by
      simpa only [R, dite_eq_left ha] using hFix a ha F
    have hsub : decode a (R a F) =ᵐ[μ[a]]
        decode a F - decode a ((J₀ a ha + P₀ a ha) (R a F)) := by
      conv_lhs => rw [hr]
      exact sourceDecode_sub_ae _ _
    refine hsub.trans ?_
    let w := R a F
    filter_upwards [Lp.coeFn_add (J₀ a ha w) (P₀ a ha w), hDecodeJ a ha w, hDecodeP a ha w]
      with x hx h₁ h₂
    change decode a F x - decode a ((J₀ a ha + P₀ a ha) w) x =
      decode a F x - (E₁ a w x + E₂ a w x)
    rw [show (J₀ a ha + P₀ a ha) w = J₀ a ha w + P₀ a ha w from rfl, ← h₁, ← h₂]
    simp only [decode, sourceDecode, hx, Pi.add_apply, smul_add]
  have hUniq (a : ℝ) (ha : a₁ ≤ a) (F w : L[a])
      (hw : decode a w =ᵐ[μ[a]] decode a F - (E₁ a w + E₂ a w)) : w = R a F :=
    eq_of_sourceDecode_neumann_eq (hpos a ha) (J₀ a ha) (P₀ a ha)
      ((hSmall a ha).trans (by norm_num)) (E₁ a) (E₂ a) (hDecodeJ a ha) (hDecodeP a ha) hw (hEq a ha F)
  obtain ⟨a₂, ha₂, sel, Vreg, hSel⟩ :=
    hSelect hs ht hA hK hmono (fun i ↦ (le_max_right _ _).trans (hactivation i))
      a₁ haC Ctemporal Creg hCt hCr g V R Q G E₁ hlim hlog hlate
      (fun a ha ↦ by simpa only [G, dite_eq_left ha] using hgraph a ha)
      (fun a ha ↦ hcoeff a ((le_max_left _ _).trans (haBranch.trans (haB.trans ha))))
      hQrep hRealE₁ hEq hUniq (fun a ha ↦ (hlin a ha).1)
      (fun a ha r s F F' ↦ by simp only [V, dite_eq_left ha]; exact (hlin a ha).2.1 r s F F')
      (fun a ha F ↦ by simp only [V, dite_eq_left ha]; exact (hlin a ha).2.2.1 F)
      (fun a ha F ↦ by simp only [V, dite_eq_left ha]; exact hRep a ha F)
      (fun a ha F ↦ by simp only [V, dite_eq_left ha]; exact (hVrep a ha F).2.2.2.2)
      (fun a ha F ↦ by simp only [R, dite_eq_left ha]; exact hX a ha F)
      (fun a ha F ↦ by simp only [R, Q, G, dite_eq_left ha]; exact hHigh a ha F)
  refine ⟨a₂, (le_max_left _ _).trans (haBranch.trans (haB.trans ha₂)), ha₁ a₂ ha₂,
    sel, Vreg, S, V, R, Q, G, ?_⟩
  intro a ha U' enc' low corr pre F
  obtain ⟨href, hsel, hv, _, hq, hq', _, _, _⟩ := hSel a ha F
  have ha' := ha₂.trans ha
  exact ⟨href, hsel, hv,
    by simpa only [pre, g, dite_eq_left (ha₁ a ha')] using hq,
    by simpa only [pre, g, dite_eq_left (ha₁ a ha')] using hq'⟩

end Selection

end NLW
