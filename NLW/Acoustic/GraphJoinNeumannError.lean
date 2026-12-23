module

public import NLW.Acoustic.GraphJoinBranches
public import NLW.Scalar.JoinGraphErrorBounds
public import NLW.Scalar.WeightedTemporalJoinError

import NLW.Scalar.JoinWaveLinear
import NLW.Scalar.JoinWaveSolution
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # The error correction on the scheduled graph tail -/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal FourierTransform SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "E[" a "]" => Lp ℂ 2 (sourceTailMeasure a)
local notation "L[" a "]" => Lp ℂ 2 (backwardSourceMeasure a)
local notation "μ[" a "]" => backwardSourceMeasure a
local notation "λ₀" => japaneseBracket

/-- Both error rates tend to zero on the same tail. The factors four and two
give the bound in the weighted L² coordinates, including both source profiles. -/
theorem exists_graphJoin_neumann_start {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ)
    (T Ccomm Cpot : ℝ) :
    ∃ a₁ ≥ T, 0 ≤ a₁ ∧ Real.log h / δ < a₁ ∧
      ∀ a ≥ a₁,
        4 * (Ccomm * Real.log (sourceScheduleScale h δ a)⁻¹ ^ (-(3 / 4) : ℝ)) +
          2 * (Cpot * sourceScheduleScale h δ a ^ 2) < 1 / 2 := by
  obtain ⟨b, hb⟩ := eventually_atTop.mp
    (eventually_sourceNeumann_small_exp_scale hh hδ (4 * Ccomm) (2 * Cpot))
  let a₁ := max T (max 0 (max (Real.log h / δ + 1) b))
  have h₀ : 0 ≤ a₁ := (le_max_left _ _).trans (le_max_right _ _)
  have hlog : Real.log h / δ < a₁ :=
    (lt_add_one _).trans_le ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hb₁ : b ≤ a₁ := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨a₁, le_max_left _ _, h₀, hlog, fun a ha ↦ ?_⟩
  simpa only [sourceScheduleScale, one_div, mul_assoc] using hb a (hb₁.trans ha)

private theorem graphJoin_hasSum_neumann {a : ℝ} {E R : L[a] →L[ℝ] L[a]}
    (hE : ‖E‖ < 1) (hR : ∀ F, R F = F - E (R F)) :
    HasSum (fun n : ℕ ↦ (-E) ^ n) R := by
  have hn : ‖-E‖ < 1 := by rwa [norm_neg]
  let S := ∑' n : ℕ, (-E) ^ n
  have hleft : S * (1 + E) = 1 := by
    simpa only [S, sub_neg_eq_add] using geom_series_mul_neg (-E) hn
  have hright : (1 + E) * R = 1 := by
    apply ContinuousLinearMap.ext
    intro F
    change R F + E (R F) = F
    exact eq_sub_iff_add_eq.mp (hR F)
  have hSR : S = R := calc
    S = S * ((1 + E) * R) := by rw [hright, mul_one]
    _ = R := by rw [← mul_assoc, hleft, one_mul]
  exact hSR ▸ (summable_geometric_of_norm_lt_one hn).hasSum

private theorem graphJoin_neumann_hermitian
    {μ : Measure ST} {ν : Measure ℝ} (hμ : μ = ν.prod (volume : Measure Space))
    {H f : ℝ → ℝ} {W : ST → ℝ}
    (hH : Measurable H) (hf : Measurable f) (hW : Measurable W)
    (hpos : ∀ᵐ q ∂μ, 0 < H q.1 ∧ H q.1 < 1 ∧ 0 < W q)
    (J P : Lp ℂ 2 μ →ₗ[ℝ] Lp ℂ 2 μ) {εj εp : ℝ}
    (hJ : ∀ u, sourceXNorm μ H f W (J u) ≤ εj * sourceXNorm μ H f W u)
    (hP : ∀ u, sourceXNorm μ H f W (P u) ≤ εp * sourceXNorm μ H f W u)
    (hε : εj + εp ≤ 1 / 2)
    (hj : ∀ u : Lp ℂ 2 μ, joint_hermitian_ae μ u → joint_hermitian_ae μ (J u))
    (hp : ∀ u : Lp ℂ 2 μ, joint_hermitian_ae μ u → joint_hermitian_ae μ (P u))
    (F : Lp ℂ 2 μ) (hF : joint_hermitian_ae μ F) :
    joint_hermitian_ae μ (sourceNeumann hH hf hW hpos J P hJ hP hε F) := by
  subst μ
  have hmaps := sourceNeumann_mapsTo_jointHermitianSubspace hH hf hW hpos J P hJ hP hε
    (fun {_} hu ↦ (mem_jointHermitianSubspace_iff _).mpr (hj _ ((mem_jointHermitianSubspace_iff _).mp hu)))
    (fun {_} hu ↦ (mem_jointHermitianSubspace_iff _).mpr (hp _ ((mem_jointHermitianSubspace_iff _).mp hu)))
  exact (mem_jointHermitianSubspace_iff _).mp (hmaps ((mem_jointHermitianSubspace_iff _).mpr hF))

section Correction

variable {a h δ C_b : ℝ} {A t K : ℕ → ℝ}
variable (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)

local notation "H" => sourceScheduleScale h δ
local notation "f" => smoothLevelLimit (100 * δ) (δ / 32) A t
local notation "Wplus" => sourcePlusWeight
  (sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hs) K (smoothStageIncrement A t δ)
  (fun s ↦ (100 * δ) * s) H C_b
local notation "U" => backwardWaveWeight h δ (100 * δ) A t

/-- Realize both errors on the same source coordinates and correct the forcing.
The operator bounds retain the constants of the commutator comparison and of
the physical terminal estimate. The decoded potential is its spatial Fourier
convolution at the corrected backward displacement. -/
private theorem exists_graphJoin_neumann_of_error_estimates
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (ha : 0 ≤ a)
    (halog : Real.log h / δ < a) (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i)
    {χ : Space → ℝ} (hχc : HasCompactSupport χ)
    {V₀ : ℝ → ℝ} {W₀ : ST → ℝ} {D₀ D₁ Ccomm Cpot : ℝ}
    (hD₀ : 0 ≤ D₀) (hD₁ : 0 ≤ D₁) (hCcomm : 0 ≤ Ccomm) (hCpot : 0 ≤ Cpot)
    (hcoeff : JoinWavePotentialBounds (tsupport χ) a D₀ D₁ (fun x ↦ (χ x : ℂ))
      (fun s _ ↦ (V₀ s : ℂ)) (fun s x ↦ (W₀ (s, x) : ℂ)))
    (Q : L[a] →L[ℝ] L[a]) (G : L[a] →L[ℝ] (L[a] × L[a]))
    (comm : E[a] → ST → ℂ) :
    let decode := sourceDecode H f Wplus
    let z := fun u : L[a] ↦ backwardDecode U 0 (G (Q u)).1
    let Epot := fun u : L[a] ↦ joinWavePotential H (fun x ↦ (χ x : ℂ))
      (fun s _ ↦ (V₀ s : ℂ)) (fun s x ↦ (W₀ (s, x) : ℂ)) (z u)
    let εcomm := Ccomm * Real.log (H a)⁻¹ ^ (-(3 / 4) : ℝ)
    let εpot := Cpot * H a ^ 2
    (∀ u, Measurable (comm u)) →
    (∀ u v, comm (u + v) =ᵐ[sourceTailMeasure a] comm u + comm v) →
    (∀ (r : ℝ) u, comm (r • u) =ᵐ[sourceTailMeasure a] r • comm u) →
    (∀ u, MemLp (joinedErrorProfile H f (comm u)) 2 (sourceTailMeasure a)) →
    (∀ u : E[a], lpNorm (joinedErrorProfile H f (comm u)) 2 (sourceTailMeasure a) ≤
      εcomm * sourceX0 (sourceTailMeasure a) H Wplus (decode u)) →
    (∀ u : E[a], joint_hermitian_ae (sourceTailMeasure a) (decode u) →
      joint_hermitian_ae (sourceTailMeasure a) (comm u)) →
    (∀ u, MemLp (fun q : ST ↦ (U 0 q.1 * d4 (H q.1) (λ₀ q.2)) • z u q) 2 μ[a]) →
    (∀ u, Measurable (Epot u) ∧ MemLp (sourceX0Profile H Wplus (Epot u)) 2 μ[a] ∧
      MemLp (sourceHighProfile H f (Epot u)) 2 μ[a] ∧
      sourceX μ[a] H f Wplus (Epot u) ≤ εpot * sourceXNorm μ[a] H f Wplus u) →
    (∀ u : L[a], joint_hermitian_ae μ[a] u → joint_hermitian_ae μ[a] (z u)) →
    4 * εcomm + 2 * εpot < 1 / 2 →
    ∃ J P R : L[a] →L[ℝ] L[a],
      (∀ u, decode (J u) =ᵐ[μ[a]] comm (graphJoinSourceEquiv a u)) ∧
      (∀ u, decode (P u) =ᵐ[μ[a]] Epot u) ∧
      ‖J‖ ≤ 4 * εcomm ∧ ‖P‖ ≤ 2 * εpot ∧ ‖J + P‖ < 1 / 2 ∧
      (∀ F, R F = F - (J + P) (R F)) ∧
      HasSum (fun n : ℕ ↦ (-(J + P)) ^ n) R ∧
      (∀ F u, u = F - (J + P) u → u = R F) ∧
      (∀ F, sourceXNorm μ[a] H f Wplus (R F) ≤ 2 * sourceXNorm μ[a] H f Wplus F) ∧
      ‖R‖ ≤ 2 ∧
      (∀ F : L[a], joint_hermitian_ae μ[a] F →
        joint_hermitian_ae μ[a] (R F) ∧ joint_hermitian_ae μ[a] (decode (R F))) ∧
      ∀ F : E[a],
        let u := R ((graphJoinSourceEquiv a).symm F)
        decode (graphJoinSourceEquiv a u) =ᵐ[sourceTailMeasure a]
          fun x ↦ decode F x - comm (graphJoinSourceEquiv a u) x -
            complexConvolution (𝓕 (joinWavePhysicalCoefficient H χ V₀ W₀ x.1))
              (fun ξ ↦ z u (x.1, ξ)) x.2 := by
  intro decode z Epot εcomm εpot hm hadd hsmul hmem hbound hreal hreg hpot hzreal hsmall
  have hlim : Tendsto A atTop atTop :=
    tendsto_atTop_mono (fun i ↦ sub_le_self _ (Real.sqrt_nonneg (A i))) hs
  have hH : Measurable H :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).measurable
  have hf : Measurable f := (contDiff_smoothLevelLimit _ _ ht hlim).continuous.measurable
  have hplus : Measurable Wplus :=
    (measurable_pos_smooth_schedule_thresholdWeight ht hs K (100 * δ) h δ C_b⁻¹).1
  have hpplus : ∀ q, 0 < Wplus q :=
    (measurable_pos_smooth_schedule_thresholdWeight ht hs K (100 * δ) h δ C_b⁻¹).2
  have hμ := backwardSourceMeasure_eq_sourceTailMeasure a
  have hpos : ∀ᵐ q ∂μ[a], 0 < H q.1 ∧ H q.1 < 1 ∧ 0 < Wplus q := by
    rw [hμ]
    exact ae_weighted_join_source_pos (t := t) (K := K) (C_b := C_b) hs hh hh₁ hδ ha
  have hHpos : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hHle : H a ≤ 1 := by
    refine (mul_le_of_le_one_right hh.le (Real.exp_le_one_iff.mpr ?_)).trans hh₁
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) ha
  have hWle : ∀ᵐ q ∂μ[a], Wplus q ≤ Real.exp (f q.1) := by
    rw [hμ]
    exact (ae_time_gt_on_late_product volume volume a).mono fun q hq ↦
      sourcePlusWeight_smooth_le_exp ht hA hs hδ.le q (ha.trans hq.le)
  have heven : ∀ᵐ q ∂μ[a], Wplus (q.1, -q.2) = Wplus q :=
    Eventually.of_forall fun q ↦ sourcePlusWeight_frequency_neg _ _ _ _ _ _ q
  let c := fun u : L[a] ↦ comm (graphJoinSourceEquiv a u)
  have hc (u : L[a]) :
      decode (graphJoinSourceEquiv a u) =ᵐ[sourceTailMeasure a] decode u := by
    filter_upwards [graphJoinSourceEquiv_apply_ae u] with x hx
    exact congrArg ((sourceTotalWeight H f Wplus x)⁻¹ • ·) hx
  have hb (u : L[a]) : lpNorm (joinedErrorProfile H f (c u)) 2 μ[a] ≤
      εcomm * sourceX0 μ[a] H Wplus (decode u) := by
    have hchange (g : ST → ℂ) :
        sourceX0 μ[a] H Wplus g = sourceX0 (sourceTailMeasure a) H Wplus g :=
      congrArg (fun ν ↦ sourceX0 ν H Wplus g) hμ
    rw [hchange, congrArg (lpNorm (joinedErrorProfile H f (c u)) 2) hμ]
    refine (hbound (graphJoinSourceEquiv a u)).trans_eq ?_
    unfold sourceX0 sourceX0Profile
    rw [← toReal_eLpNorm, ← toReal_eLpNorm, eLpNorm_congr_ae ((hc u).mono fun x hx ↦ by rw [hx])]
  obtain ⟨J, hJrep, hJ, hJnorm⟩ :=
    exists_sourceJoinedError hH hf hplus hpos hWle c hCcomm ⟨hHpos, hHle⟩
      (fun u ↦ (hm _).aestronglyMeasurable)
      (fun u v ↦ by
        have heq : c (u + v) =ᵐ[sourceTailMeasure a] c u + c v := by
          simpa only [c, map_add] using hadd (graphJoinSourceEquiv a u) _
        exact Eq.mp (congrArg (fun ν ↦ c (u + v) =ᵐ[ν] c u + c v) hμ.symm) heq)
      (fun r u ↦ by
        have heq : c (r • u) =ᵐ[sourceTailMeasure a] r • c u := by
          simpa only [c, map_smul] using hsmul r (graphJoinSourceEquiv a u)
        exact Eq.mp (congrArg (fun ν ↦ c (r • u) =ᵐ[ν] r • c u) hμ.symm) heq)
      (fun u ↦ hμ.symm ▸ hmem (graphJoinSourceEquiv a u)) hb
  obtain ⟨P, hPrep, hP, hPnorm, hPreal⟩ :=
    exists_joinWavePhysicalPotential_errorOperator hh hδ ht hlim halog hχc hD₀ hD₁ hCpot
      hcoeff Q G hplus (Eventually.of_forall hpplus) heven hreg hpot hzreal
  have hεc : 0 ≤ εcomm := mul_nonneg hCcomm (Real.rpow_nonneg (Real.log_nonneg
    ((one_le_inv₀ hHpos).mpr hHle)) _)
  have hεp : 0 ≤ εpot := mul_nonneg hCpot (sq_nonneg _)
  have hsmall' : 2 * εcomm + εpot ≤ 1 / 2 := by linarith only [hsmall, hεc, hεp]
  let R := sourceNeumann hH hf hplus hpos J.toLinearMap P.toLinearMap hJ hP hsmall'
  have hR (F : L[a]) : R F = F - (J + P) (R F) :=
    sourceNeumann_apply_eq_sub hH hf hplus hpos _ _ hJ hP hsmall' F
  have hdecode (F : L[a]) : decode (R F) =ᵐ[μ[a]] decode F - (c (R F) + Epot (R F)) := by
    conv_lhs => rw [hR F]
    refine (sourceDecode_sub_ae F (J (R F) + P (R F))).trans ?_
    filter_upwards [Lp.coeFn_add (J (R F)) (P (R F)), hJrep (R F), hPrep (R F)]
      with x hs' hj hp
    simp only [decode, sourceDecode, Pi.add_apply, Pi.sub_apply, hs', smul_add] at hj hp ⊢
    rw [hj, hp]
  have hJP : ‖J + P‖ < 1 / 2 :=
    (norm_add_le J P).trans_lt ((add_le_add hJnorm hPnorm).trans_lt hsmall)
  have hRnorm : ‖R‖ ≤ 2 := R.opNorm_le_bound zero_le_two fun F ↦ by
    have hErr := ((J + P).le_opNorm (R F)).trans
      (mul_le_mul_of_nonneg_right hJP.le (norm_nonneg _))
    have hSub := norm_sub_le F ((J + P) (R F))
    have hBound : ‖R F‖ ≤ ‖F‖ + (1 / 2) * ‖R F‖ :=
      (congrArg norm (hR F)).le.trans (hSub.trans (add_le_add le_rfl hErr))
    linarith only [hBound]
  refine ⟨J, P, R, hJrep, hPrep, hJnorm, hPnorm, hJP, hR,
    graphJoin_hasSum_neumann (hJP.trans (by norm_num)) hR,
    fun F u hu ↦ eq_sourceNeumann_of_eq_sub hH hf hplus hpos _ _ hJ hP hsmall' hu,
    sourceXNorm_sourceNeumann_le hH hf hplus hpos _ _ hJ hP hsmall', hRnorm, ?_, ?_⟩
  · let ν := (volume : Measure ℝ).restrict (Ioi a)
    have hprod : μ[a] = ν.prod volume := hμ
    have hMaps : ∀ u : L[a], joint_hermitian_ae μ[a] u → joint_hermitian_ae μ[a] (J u) := by
      intro u hu
      have hin : joint_hermitian_ae (ν.prod volume) (decode u) :=
        hprod ▸ (show joint_hermitian_ae μ[a] (decode u) from hu.sourceDecode heven)
      have hout := hreal (graphJoinSourceEquiv a u) (hin.congr (hc u).symm)
      have hj : decode (J u) =ᵐ[ν.prod volume] c u := hprod ▸ hJrep u
      have heq : sourceEncode H f Wplus (decode (J u)) =ᵐ[ν.prod volume] ⇑(J u) :=
        hprod ▸ sourceEncode_decode_ae («U» := ⇑(J u)) hpos
      have heven' : ∀ᵐ q ∂ν.prod (volume : Measure Space), Wplus (q.1, -q.2) = Wplus q :=
        hprod ▸ heven
      have hr : joint_hermitian_ae (ν.prod volume) (⇑(J u) : ST → ℂ) :=
        ((hout.congr hj.symm).sourceEncode heven').congr heq
      exact Eq.mp (congrArg (fun m ↦ joint_hermitian_ae m (⇑(J u) : ST → ℂ)) hprod.symm) hr
    intro F hF
    have hRF : joint_hermitian_ae μ[a] (R F) :=
      graphJoin_neumann_hermitian hprod hH hf hplus hpos _ _ hJ hP hsmall' hMaps hPreal F hF
    exact ⟨hRF, hRF.sourceDecode heven⟩
  · intro F u
    have hz : Measurable (z u) :=
      (measurable_backwardTotalWeight (fun p _ ↦ measurable_backwardWaveWeight ht hlim p.2)).inv.smul
        (Lp.stronglyMeasurable (G (Q u)).1).measurable
    have heq := graphJoin_corrected_forcing_ae (C := C_b) (K := K) hs hh hδ ht hlim
      halog hχc hD₀ hD₁ hcoeff F u hz (hreg u) (hdecode _)
    simpa only [decode, funext (sourceFullExponent_eq_smoothLevelLimit ht hs (100 * δ) δ)] using heq

end Correction

section CommonTail

variable {h δ C_b a₀ : ℝ}
variable {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ}
variable {β βt : Fin 3 → ℝ → ℝ} {dInf : Fin 3 → Fin 3 → ℝ → ℝ} {WInf : ℝ → ℝ}

local notation "H" => sourceScheduleScale h δ

/-- One stage delay works for the graph commutator and the physical backward
graph. For every compatible schedule, a further common start makes the two
realized errors small simultaneously. The low inputs are the temporal
displacement and velocity in the level inverse's source coordinates. -/
theorem exists_graphJoin_neumann_common_tail
    {Ctemporal : ℝ} (hCtemporal : 0 ≤ Ctemporal) (Ttemporal : ℝ)
    (ρ : 𝓢(Space, ℂ)) (hρ : (ρ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ ↦ 1)
    (hρeven : Function.Even ρ) (hρreal : ∀ x, (ρ x).im = 0)
    {χ : Space → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (b₀ : ℕ → ℝ) (b : ℝ)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (hCb : 1 ≤ C_b)
    (ha₀ : 0 ≤ a₀)
    {K₀ : Set Space} (hK₀ : IsCompact K₀)
    (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    {V₀ : ℝ → ℝ} {W₀ : ST → ℝ} (hV₀ : Measurable V₀) (hW₀ : ContDiff ℝ ∞ W₀)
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
    (hV : ∀ s ∈ Ioi a₀, ‖V₀ s‖ ≤ M₀)
    (hW : ∀ s ∈ Ioi a₀, ContDiff ℝ 8 (fun x ↦ W₀ (s, x)) ∧
      ∀ n : ℕ, n ≤ 8 → ∀ x, ‖iteratedFDeriv ℝ n (fun y ↦ W₀ (s, y)) x‖ ≤ M₁) :
    let χC : 𝓢(Space, ℂ) := (hχc.comp_left Complex.ofReal_zero).toSchwartzMap
      (Complex.ofRealCLM.contDiff.comp hχ)
    ∃ (delay : ℕ → ℝ) (D Cpot : ℝ), (∀ i, b₀ i ≤ delay i) ∧ 0 ≤ D ∧ 0 ≤ Cpot ∧
      let Ccomm := joinUniformCommConstant χC D Ctemporal
      0 ≤ Ccomm ∧
      ∀ (A t K : ℕ → ℝ) (ht : ∀ i, 0 < t i) (_hA : ∀ i, 0 ≤ A i)
        (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop),
      Monotone (fun i ↦ A i - Real.sqrt (A i)) →
      (∀ i, delay i ≤ A i - Real.sqrt (A i)) →
      (∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ A i - Real.sqrt (A i)) →
      ∃ a₁ ≥ max a₀ Ttemporal, ∃ ha₁ : 0 ≤ a₁,
      ∃ hLate : Real.log h / δ < a₁, ∀ a (ha : a₁ ≤ a),
        let f := smoothLevelLimit (100 * δ) (δ / 32) A t
        let plus := sourcePlusWeight (sourceActiveLevels _ hs) K
          (smoothStageIncrement A t δ) (fun s ↦ (100 * δ) * s) H C_b
        let U := backwardWaveWeight h δ (100 * δ) A t
        let W := sourceTemporalWeightedProfile hs t K (100 * δ) h δ (2 * C_b)
        let enc := weightedTemporalJoinSourceEncode (K := K) (C_b := C_b)
          hs ht hh hh₁ hδ (ha₁.trans ha)
        let decode := sourceDecode H f plus
        let Ltest := backwardWaveEncodedRealLinear (γ := 100 * δ) b hB hd hh hδ ht
          (tendsto_atTop_mono (fun i ↦ sub_le_self _ (Real.sqrt_nonneg (A i))) hs) (hLate.trans_le ha)
        let Ztest := backwardWaveEncodedField (γ := 100 * δ) hh hδ ht
          (tendsto_atTop_mono (fun i ↦ sub_le_self _ (Real.sqrt_nonneg (A i))) hs) (hLate.trans_le ha)
        let DtTest := backwardWaveEncodedTimeDerivative (γ := 100 * δ) hh hδ ht
          (tendsto_atTop_mono (fun i ↦ sub_le_self _ (Real.sqrt_nonneg (A i))) hs) (hLate.trans_le ha)
        ∃ (Q : L[a] →L[ℝ] L[a]) (G : L[a] →L[ℝ] (L[a] × L[a])),
          closure (range (fun w : backwardWaveTestSpace ↦ (Ltest w, (Ztest w, DtTest w)))) =
            (fun y ↦ G y).graph ∧
          (∀ u : L[a], Q u =ᵐ[μ[a]] backwardEncode U 1 (joinBackwardSource ρ h δ (decode u))) ∧
          ∀ (g v : E[a] → ST → ℂ), (∀ u, Measurable (g u) ∧ Measurable (v u)) →
          (∀ (r s : ℝ) u w, g (r • u + s • w) =ᵐ[sourceTailMeasure a] r • g u + s • g w) →
          (∀ (r s : ℝ) u w, v (r • u + s • w) =ᵐ[sourceTailMeasure a] r • v u + s • v w) →
          (∀ u : E[a], g (jointConjReflection (volume.restrict (Ioi a)) u) =ᵐ[sourceTailMeasure a]
            temporalReflect (g u)) →
          (∀ u : E[a], v (jointConjReflection (volume.restrict (Ioi a)) u) =ᵐ[sourceTailMeasure a]
            temporalReflect (v u)) →
          (∀ u, MemLp (W 0 (g u)) 2 (sourceTailMeasure a) ∧
            MemLp (W 1 (v u)) 2 (sourceTailMeasure a) ∧
            lpNorm (W 0 (g u)) 2 (sourceTailMeasure a) + lpNorm (W 1 (v u)) 2 (sourceTailMeasure a) ≤
              Ctemporal * ‖u‖) →
          let z := fun u : L[a] ↦ backwardDecode U 0 (G (Q u)).1
          let Epot := fun u : L[a] ↦ joinWavePotential H (fun x ↦ (χ x : ℂ))
            (fun s _ ↦ (V₀ s : ℂ)) (fun s x ↦ (W₀ (s, x) : ℂ)) (z u)
          ∃ (comm : E[a] → ST → ℂ) (J P R : L[a] →L[ℝ] L[a]),
            (∀ u, Measurable (comm u) ∧ comm u =ᵐ[sourceTailMeasure a]
              joinGraphLowError χC ρ h δ (-b) B d (curry W₀) β βt dInf WInf (g (enc u)) (v (enc u))) ∧
            (∀ u n, scalarTailDecay H λ₀ n a volume (comm u)) ∧
            (∀ u, decode (J u) =ᵐ[μ[a]] comm (graphJoinSourceEquiv a u)) ∧
            (∀ u, decode (P u) =ᵐ[μ[a]] Epot u) ∧
            ‖J‖ ≤ 4 * (Ccomm * Real.log (H a)⁻¹ ^ (-(3 / 4) : ℝ)) ∧
            ‖P‖ ≤ 2 * (Cpot * H a ^ 2) ∧ ‖J + P‖ < 1 / 2 ∧
            (∀ F, R F = F - (J + P) (R F)) ∧
            HasSum (fun n : ℕ ↦ (-(J + P)) ^ n) R ∧
            (∀ F u, u = F - (J + P) u → u = R F) ∧
            (∀ F, sourceXNorm μ[a] H f plus (R F) ≤ 2 * sourceXNorm μ[a] H f plus F) ∧
            ‖R‖ ≤ 2 ∧
            (∀ F : L[a], joint_hermitian_ae μ[a] F →
              joint_hermitian_ae μ[a] (R F) ∧ joint_hermitian_ae μ[a] (decode (R F))) ∧
            ∀ F : E[a],
              let u := R ((graphJoinSourceEquiv a).symm F)
              decode (graphJoinSourceEquiv a u) =ᵐ[sourceTailMeasure a]
                fun x ↦ decode F x - comm (graphJoinSourceEquiv a u) x -
                  complexConvolution (𝓕 (joinWavePhysicalCoefficient H χ V₀ W₀ x.1))
                    (fun ξ ↦ z u (x.1, ξ)) x.2 := by
  intro χC
  have hscale (s : ℝ) (hs : s ∈ Ioi a₀) : H s ∈ Ioc (0 : ℝ) 1 :=
    ⟨mul_pos hh (Real.exp_pos _), (mul_le_of_le_one_right hh.le (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hδ.le) (ha₀.trans hs.le)))).trans hh₁⟩
  have hχCr (x : Space) : (χC x).im = 0 := Complex.ofReal_im _
  have hχCc : HasCompactSupport (χC : Space → ℂ) := hχc.comp_left Complex.ofReal_zero
  have hWs : ContDiff ℝ ∞ (uncurry (curry W₀)) := by simpa only [uncurry_curry] using hW₀
  obtain ⟨hχm, hVm, hWm, D₀, D₁, hD₀, hD₁, hcoeff⟩ :=
    exists_joinWavePhysicalPotential_bounds hχ hχc hV₀ hW₀.continuous.measurable hM₀ hM₁ hV hW
  -- The graph bound uses the temporal term lists only through their constant.
  let terms : Empty → TemporalFourierTerm := Empty.elim
  let Btemporal := Ctemporal / ((1 + Real.sqrt 117936) * 2)
  have hBtemporal : 0 ≤ Btemporal := div_nonneg hCtemporal (by positivity)
  have hConst : joinTemporalConstant ∅ ∅ ∅ terms terms terms Btemporal 0 0 0 = Ctemporal := by
    have hp : (0 : ℝ) < 1 + Real.sqrt 117936 := by positivity
    simp only [joinTemporalConstant, temporalEquationProductsConstant, add_zero,
      mul_zero, Finset.sum_empty, mul_one, Btemporal]
    field_simp
  obtain ⟨delayComm, T, D, hb₀, _, haT, _, _, hD, hCcomm, hError⟩ :=
    exists_joinGraphLowError_bounds ∅ ∅ ∅ terms terms terms hBtemporal le_rfl le_rfl le_rfl
      Ttemporal χC ρ hρ hχCr hρeven hρreal hχCc b₀ hh hh₁ hδ hCb hscale hK₀
      (b := -b) hB hd hWs hβ hβt hdInf hWInf hBj hBtj hdj hWj
  simp only [hConst] at hCcomm hError
  obtain ⟨aStar, delay, Creg, Cpot, haStar, _, hdelay, _, hCpot, hWave⟩ :=
    exists_joinWaveSolution_terminal_delays b hB hd Bbase dbase hBbase hdbase hK₀ hB_out hd_out
      hM hell hsymm hh hh₁ hδ ρ hρ hρeven hρreal a₀ delayComm hχc.isCompact hD₀ hD₁
  refine ⟨delay, D, Cpot, fun i ↦ (hb₀ i).trans (hdelay i), hD, hCpot, hCcomm, ?_⟩
  intro A t K ht hA hs hmono hstage hcap
  have hlim : Tendsto A atTop atTop :=
    tendsto_atTop_mono (fun i ↦ sub_le_self _ (Real.sqrt_nonneg (A i))) hs
  obtain ⟨aWave, hWaveStar, _, hsol⟩ := hWave A t K C_b ht hA hlim hs hmono hstage hCb hcap
    hβc hgc hβjet hgjet hgdjet helliptic
  obtain ⟨a₁, h₁, ha₁, hLate, hsmall⟩ :=
    exists_graphJoin_neumann_start hh hδ (max (max T Ttemporal) aWave)
      (joinUniformCommConstant χC D Ctemporal) Cpot
  have h₁comm : max T Ttemporal ≤ a₁ := (le_max_left _ _).trans h₁
  have h₁wave : aWave ≤ a₁ := (le_max_right _ _).trans h₁
  refine ⟨a₁, max_le (haT.trans ((le_max_left _ _).trans h₁comm))
    ((le_max_right _ _).trans h₁comm), ha₁, hLate, ?_⟩
  intro a ha f plus U W enc decode Ltest Ztest DtTest
  have hcoeffa := hcoeff a (haStar.trans (hWaveStar.trans (h₁wave.trans ha)))
  obtain ⟨Q, G, hGraph, hQ, hTerminal⟩ :=
    hsol a (h₁wave.trans ha) _ hχm _ _ hVm hWm hcoeffa
  refine ⟨Q, G, hGraph, hQ, ?_⟩
  intro g v hmeas hg hv hgr hvr hbound z Epot
  have hH : Measurable H :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).measurable
  obtain ⟨hg', hv', hreal', _, _, _, hweighted⟩ :=
    temporal_branch_join_inputs hH (measurable_weighted_join_exponent (δ := δ) hs ht)
      (measurable_weightedLevelFrequencyWeight ht hs K (100 * δ) h δ C_b⁻¹)
      (weightedLevelFrequencyWeight_even hs t K (100 * δ) h δ C_b⁻¹)
      (ae_weighted_join_source_pos (t := t) (K := K) (C_b := C_b) hs hh hh₁ hδ (ha₁.trans ha))
      W g v hg hv hgr hvr hbound
  have he : sourceFullExponent (sourceActiveLevels _ hs) (smoothStageIncrement A t δ)
      (fun s ↦ (100 * δ) * s) = f :=
    funext (sourceFullExponent_eq_smoothLevelLimit ht hs (100 * δ) δ)
  let f₀ := sourceFullExponent (sourceActiveLevels _ hs) (smoothStageIncrement A t δ)
    (fun s ↦ (100 * δ) * s)
  change ∀ u : E[a], joint_hermitian_ae (sourceTailMeasure a) (sourceDecode H f₀ plus u) →
    joint_hermitian_ae (sourceTailMeasure a) (g (enc u)) ∧
      joint_hermitian_ae (sourceTailMeasure a) (v (enc u)) at hreal'
  change ∀ u : E[a], MemLp (W 0 (g (enc u))) 2 (sourceTailMeasure a) ∧
    MemLp (W 1 (v (enc u))) 2 (sourceTailMeasure a) ∧
    lpNorm (W 0 (g (enc u))) 2 (sourceTailMeasure a) +
      lpNorm (W 1 (v (enc u))) 2 (sourceTailMeasure a) ≤
      Ctemporal * sourceX0 (sourceTailMeasure a) H plus (sourceDecode H f₀ plus u) at hweighted
  change f₀ = f at he
  rw [he] at hreal' hweighted
  obtain ⟨comm, hrep, hadd, hsmul, hmem, hnorm, hreal, hdecay⟩ :=
    hError A t K ht hA hs hmono (fun i ↦ (hdelay i).trans (hstage i)) hcap a
      (h₁comm.trans ha) (g ∘ enc) (v ∘ enc) (fun u ↦ hmeas (enc u)) hg' hv' hreal' hweighted
  obtain ⟨J, P, R, hJ, hP, hJnorm, hPnorm, hsmallJP, hR, hsum, huniq, hX, hRnorm, hRreal, hdecode⟩ :=
    exists_graphJoin_neumann_of_error_estimates (K := K) (C_b := C_b) hs hh hh₁ hδ
      (ha₁.trans ha) (hLate.trans_le ha) ht hA hχc hD₀ hD₁ hCcomm hCpot hcoeffa Q G comm
      (fun u ↦ (hrep u).1) hadd hsmul hmem hnorm hreal
      (fun u ↦ (hTerminal u).1.1) (fun u ↦ (hTerminal u).2.1)
      (fun u hu ↦ ((hTerminal u).2.2.1 hu).1) (hsmall a ha)
  exact ⟨comm, J, P, R, hrep, hdecay, hJ, hP, hJnorm, hPnorm, hsmallJP, hR, hsum, huniq,
    hX, hRnorm, hRreal, hdecode⟩

end CommonTail

/-- Two stagewise delay requirements can be met by one smooth schedule,
retaining the gap cap, the scale budget at each positive active count and
the stage curvature bound. -/
theorem exists_graphJoin_common_schedule {h δ : ℝ} (hh : 0 < h) (hδ : 0 < δ)
    (K delay₁ delay₂ threshold τ : ℕ → ℝ) (hK : ∀ i, 0 ≤ K i)
    (hthreshold : ∀ i, 0 < threshold i) (hτ : ∀ i, 0 < τ i) :
    ∃ (A t : ℕ → ℝ) (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop),
      (∀ i, 0 < t i) ∧ (∀ i, 0 < A i) ∧ Tendsto A atTop atTop ∧
      Monotone (fun i ↦ A i - Real.sqrt (A i)) ∧
      (∀ i, A i + t i + 10 ≤ A (i + 1) - Real.sqrt (A (i + 1))) ∧
      (∀ i, delay₁ i ≤ A i - Real.sqrt (A i) ∧ delay₂ i ≤ A i - Real.sqrt (A i)) ∧
      (∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ A i - Real.sqrt (A i)) ∧
      (∀ i x, (δ / 32) * |deriv (deriv (levelActivation (t i))) x| < τ i) ∧
      (∀ i a, A i - Real.sqrt (A i) ≤ a →
        K i ≤ Real.log (sourceScheduleScale h δ a)⁻¹ ^ (1 / 16 : ℝ) ∧
        sourceScheduleScale h δ a < threshold (i + 1) ∧
        |deriv (deriv (smoothLevel (100 * δ) (δ / 32) A t (i + 1))) a| < τ i) ∧
      ∀ a, let n := (sourceActiveLevels _ hs a).card
        0 < n → sourceScheduleScale h δ a < threshold n := by
  obtain ⟨t, A, ht, hA, _, hlim, hs, hgap, hdel, hcap, hact, hstage⟩ :=
    exists_smooth_schedule_delays (100 * δ) K (fun i ↦ threshold (i + 1))
      (fun i ↦ max (delay₁ i) (delay₂ i)) τ hh hδ hK (fun i ↦ hthreshold (i + 1)) hτ
  have hmono := monotone_smoothStageStart ht hgap
  refine ⟨A, t, hs, ht, hA, hlim, hmono, hgap,
    fun i ↦ ⟨(le_max_left _ _).trans (hdel i), (le_max_right _ _).trans (hdel i)⟩, hcap, hact, hstage, ?_⟩
  intro a
  dsimp only
  generalize hn : (sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hs a).card = n
  intro hnpos
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hnpos.ne'
  have hi : i ∈ sourceActiveLevels (fun j ↦ A j - Real.sqrt (A j)) hs a := by
    rw [sourceActiveLevels_eq_range hs hmono a, Finset.mem_range, hn]
    exact Nat.lt_succ_self i
  exact (hstage i a (mem_sourceActiveLevels.mp hi)).2.1

end NLW
