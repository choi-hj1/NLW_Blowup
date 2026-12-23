module

public import NLW.Acoustic.GraphJoinBranches
public import NLW.Acoustic.GraphJoinCutoffGeometry
public import NLW.Scalar.WeightedTemporalJoinError

import NLW.Scalar.JoinWaveTestPair
import NLW.Scalar.TemporalFreeze
import NLW.Scalar.JoinedErrorWeights

/-! # Uncut displacement bounds for the corrected graph join

The scheduled low and terminal profiles control the uncut displacement in
the spatial negative-order norm used by the finite transpose. The low
displacement also has its own unweighted estimate for compact adjoint tests.
-/

public section

noncomputable section

namespace NLW

open Filter MeasureTheory Set
open scoped ENNReal SchwartzMap Topology

local notation "ST" => ℝ × Space
local notation "E[" a "]" => Lp ℂ 2 (sourceTailMeasure a)
local notation "L[" a "]" => Lp ℂ 2 (backwardSourceMeasure a)
local notation "μ[" a "]" => backwardSourceMeasure a
local notation "H[" h "," δ "]" => sourceScheduleScale h δ
local notation "U[" h "," δ "," A "," t "]" => backwardWaveWeight h δ (100 * δ) A t
local notation "W[" hs "," t "," K "," h "," δ "," Cb "]" =>
  sourceTemporalWeightedProfile hs t K (100 * δ) h δ (2 * Cb)
local notation "Z[" h "," δ "," A "," t "]" => fun (z : ST → ℂ) (x : ST) ↦
  (U[h,δ,A,t] 0 (Prod.fst x) * d4 (H[h,δ] (Prod.fst x)) (japaneseBracket (Prod.snd x))) • z x

private theorem uncut_lpNorm_le {μ : Measure ST} {f g : ST → ℂ}
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (hle : ∀ᵐ x ∂μ, ‖f x‖ ≤ ‖g x‖) :
    lpNorm f 2 μ ≤ lpNorm g 2 μ := by
  rw [← toReal_eLpNorm, ← toReal_eLpNorm]
  exact ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_ae hf.aestronglyMeasurable hle)

private theorem uncut_one_le_d4 (scale freq : ℝ) : 1 ≤ d4 scale freq :=
  le_add_of_nonneg_right (by positivity)

/-- On a late tail the scheduled low regular estimate and the fourth-order
terminal profile control the uncut displacement. The separate low estimate
is in unweighted spacetime (L^2) for the compact adjoint pairing. -/
theorem exists_graphJoin_uncut_displacement_bounds (ρ : 𝓢(Space, ℂ))
    (hρ : (ρ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ ↦ 1) (δ : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {a h Cb : ℝ} {A t K : ℕ → ℝ}
        (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop),
        Tendsto A atTop atTop → (∀ i, 0 < t i) → (∀ i, 0 ≤ A i) →
        0 < h → 0 ≤ δ → 0 ≤ a → (∀ s ∈ Ioi a, 1 < Real.log (H[h,δ] s)⁻¹) →
        ∀ {w dw z dz : ST → ℂ}, Measurable w → Measurable z →
          MemLp (W[hs,t,K,h,δ,Cb] 0 w) 2 (sourceTailMeasure a) → MemLp (W[hs,t,K,h,δ,Cb] 1 dw) 2 (sourceTailMeasure a) →
          MemLp (Z[h,δ,A,t] z) 2 μ[a] →
          let low := fun x ↦ joinLowSymbol ρ h δ x * w x
          let pre := (graphJoinUncutPair ρ h δ w dw z dz).1
          let budget := C * (lpNorm (W[hs,t,K,h,δ,Cb] 0 w) 2 (sourceTailMeasure a) +
            lpNorm (W[hs,t,K,h,δ,Cb] 1 dw) 2 (sourceTailMeasure a))
          Measurable pre ∧ MemLp (sourceHnegOneProfile pre) 2 μ[a] ∧
            lpNorm (sourceHnegOneProfile pre) 2 μ[a] ≤ budget + lpNorm (Z[h,δ,A,t] z) 2 μ[a] ∧
            MemLp low 2 μ[a] ∧ lpNorm low 2 μ[a] ≤ budget := by
  obtain ⟨C, hC, hregular⟩ := exists_join_low_field_regular_bound ρ hρ δ
  refine ⟨C, hC, ?_⟩
  intro a h Cb A t K hs hlim ht hA hh hδ ha hlate w dw z dz hwm hzm hw hdw hZ low pre budget
  have htime : ∀ᵐ x ∂μ[a], a < x.1 := by
    rw [backwardSourceMeasure_eq_sourceTailMeasure]
    exact ae_time_gt_on_late_product volume volume a
  have hlog := htime.mono fun x hx ↦ hlate x.1 hx
  have hw' : MemLp (W[hs,t,K,h,δ,Cb] 0 w) 2 μ[a] := by rwa [backwardSourceMeasure_eq_sourceTailMeasure]
  have hdw' : MemLp (W[hs,t,K,h,δ,Cb] 1 dw) 2 μ[a] := by rwa [backwardSourceMeasure_eq_sourceTailMeasure]
  have hγ : 0 ≤ 100 * δ := mul_nonneg (by norm_num) hδ
  let regular := joinRegularProfile hs t K (100 * δ) h δ (2 * Cb)
  obtain ⟨hreg, _, hregNorm⟩ := hregular hh hlog hs t K (100 * δ) Cb w dw hw' hdw'
  have hreg' : MemLp (regular 0 low) 2 μ[a] := hreg
  have hlow := joinWaveSelection_memLp_low_displacement hs ht hA hδ hγ ha hreg'
  have htimeLog : ∀ s ∈ Ioi a, 1 ≤ Real.log (H[h,δ] s)⁻¹ := fun s hx ↦ (hlate s hx).le
  have hz := joinWaveSelection_memLp_terminal_displacement hs hlim ht hA hδ hγ ha htimeLog hZ
  have hlowNorm : lpNorm low 2 μ[a] ≤ budget := by
    calc
      _ ≤ lpNorm (regular 0 low) 2 μ[a] := by
        refine uncut_lpNorm_le hlow hreg' (htime.mono fun x hx ↦ ?_)
        have hweight : 1 ≤ smoothScheduleWeight hs t K (100 * δ) h δ (2 * Cb)
            x.1 (japaneseBracket x.2) :=
          (smoothScheduleWeight_mem_Icc hs ht hγ hδ (ha.trans hx.le)).1
        dsimp only [regular]
        rw [joinRegularProfile, sourceTemporalWeightedProfile, pow_zero, mul_one,
          smul_smul, norm_smul, Real.norm_of_nonneg
            (mul_nonneg (zero_le_one.trans (uncut_one_le_d4 _ _)) (zero_le_one.trans hweight))]
        exact le_mul_of_one_le_left (norm_nonneg _)
          (one_le_mul_of_one_le_of_one_le (uncut_one_le_d4 _ _) hweight)
      _ ≤ budget := by
        dsimp only [budget]
        rw [← backwardSourceMeasure_eq_sourceTailMeasure]
        exact (le_add_of_nonneg_right lpNorm_nonneg).trans hregNorm
  have hzNorm : lpNorm z 2 μ[a] ≤ lpNorm (Z[h,δ,A,t] z) 2 μ[a] := by
    refine uncut_lpNorm_le hz hZ ?_
    filter_upwards [joinWaveSelection_one_le_backwardWaveWeight_zero hs ht hA hδ hγ ha htimeLog]
      with x hx
    have hweight := one_le_mul_of_one_le_of_one_le hx
      (uncut_one_le_d4 (H[h,δ] x.1) (japaneseBracket x.2))
    change ‖z x‖ ≤ ‖(U[h,δ,A,t] 0 x.1 * d4 (H[h,δ] x.1) (japaneseBracket x.2)) • z x‖
    rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans hweight)]
    exact le_mul_of_one_le_left (norm_nonneg _) hweight
  have hlowM : Measurable low :=
    ((Complex.continuous_ofReal.measurable.comp (measurable_joinSymbol h δ)).add
      (measurable_joinError ρ h δ)).mul hwm
  have hpreM : Measurable pre := hlowM.add hzm
  have hpre : MemLp pre 2 μ[a] := hlow.add hz
  have hnegM : Measurable (sourceHnegOneProfile pre) :=
    ((lipschitzWith_japaneseBracket.continuous.measurable.comp measurable_snd).inv).smul hpreM
  have hdom : ∀ x, ‖sourceHnegOneProfile pre x‖ ≤ ‖pre x‖ := by
    intro x
    rw [sourceHnegOneProfile, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (japaneseBracket_pos x.2).le)]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (inv_le_one_of_one_le₀ (one_le_japaneseBracket x.2))
  have hneg := hpre.of_le hnegM.aestronglyMeasurable (ae_of_all _ hdom)
  refine ⟨hpreM, hneg, ?_, hlow, hlowNorm⟩
  calc
    _ ≤ lpNorm pre 2 μ[a] := uncut_lpNorm_le hneg hpre (ae_of_all _ hdom)
    _ ≤ lpNorm low 2 μ[a] + lpNorm z 2 μ[a] := lpNorm_add_le hlow (by norm_num)
    _ ≤ _ := add_le_add hlowNorm hzNorm

/-- The uncut bounds at the exact Neumann-corrected coordinate. The low
inverse uses the re-encoded corrected source and the inner spatial cutoff.
The terminal profile is obtained directly from the closed backward map at
the complementary coordinate of the same source. -/
theorem GraphJoinCutoffGeometry.exists_uncut_displacement_bounds_of_wave_correction
    {R δ : ℝ} (g : GraphJoinCutoffGeometry R) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {a h Cb : ℝ} {A t K : ℕ → ℝ}
        (hs : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
        (ht : ∀ i, 0 < t i) (hh : 0 < h) (hh₁ : h ≤ 1) (ha : 0 ≤ a),
        Tendsto A atTop atTop → (∀ i, 0 ≤ A i) →
        Real.log h / δ < a → (∀ s ∈ Ioi a, 1 < Real.log (H[h,δ] s)⁻¹) →
        ∀ (S : E[a] →L[ℝ] E[a]) (Rcorr Qhigh : L[a] →L[ℝ] L[a])
          (Ghigh : L[a] →L[ℝ] (L[a] × L[a])) (F : E[a]) (dw : ST → ℂ),
          let u := Rcorr ((graphJoinSourceEquiv a).symm F)
          let F' := graphJoinSourceEquiv a u
          let enc := weightedTemporalJoinSourceEncode (K := K) (C_b := Cb) hs ht hh hh₁ hδ ha
          let w := (temporalPhysicalCutoffCoefficient g.χ₁).applyCutoff
            (fun x ↦ (weightedLevelFrequencyWeight hs t K (100 * δ) h δ Cb x)⁻¹ • S (enc F') x)
          let z := backwardDecode U[h,δ,A,t] 0 (Ghigh (Qhigh u)).1
          let dz := backwardDecode U[h,δ,A,t] 1 (Ghigh (Qhigh u)).2
          MemLp (W[hs,t,K,h,δ,Cb] 0 w) 2 (sourceTailMeasure a) → MemLp (W[hs,t,K,h,δ,Cb] 1 dw) 2 (sourceTailMeasure a) →
          let low := fun x ↦ joinLowSymbol g.ρ h δ x * w x
          let pre := (graphJoinUncutPair g.ρ h δ w dw z dz).1
          let budget := C * (lpNorm (W[hs,t,K,h,δ,Cb] 0 w) 2 (sourceTailMeasure a) +
            lpNorm (W[hs,t,K,h,δ,Cb] 1 dw) 2 (sourceTailMeasure a))
          Measurable pre ∧ MemLp (sourceHnegOneProfile pre) 2 μ[a] ∧
            lpNorm (sourceHnegOneProfile pre) 2 μ[a] ≤ budget + lpNorm (Z[h,δ,A,t] z) 2 μ[a] ∧
            MemLp low 2 μ[a] ∧ lpNorm low 2 μ[a] ≤ budget := by
  obtain ⟨C, hC, hbounds⟩ := exists_graphJoin_uncut_displacement_bounds g.ρ g.kernel_plateau δ
  refine ⟨C, hC, ?_⟩
  intro a h Cb A t K hs ht hh hh₁ ha hlim hA hlog hlate S Rcorr Qhigh Ghigh F dw
    u F' enc w z dz hw hdw
  have hinv : Measurable (fun x ↦
      (weightedLevelFrequencyWeight hs t K (100 * δ) h δ Cb x)⁻¹ • S (enc F') x) :=
    (measurable_weightedLevelFrequencyWeight ht hs K (100 * δ) h δ Cb).inv.smul
      (Lp.stronglyMeasurable (S (enc F'))).measurable
  have hwm : Measurable w := by
    let c := temporalPhysicalCutoffCoefficient g.χ₁
    let v (x : ST) := (weightedLevelFrequencyWeight hs t K (100 * δ) h δ Cb x)⁻¹ • S (enc F') x
    have hk : Measurable (fun q : ST × Space ↦ c.kernel (q.1.1, q.2) *
        (1 * v (q.1.1, q.1.2 - q.2))) :=
      (c.measurable_kernel.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
        (measurable_const.mul (hinv.comp ((measurable_fst.comp measurable_fst).prodMk
          ((measurable_snd.comp measurable_fst).sub measurable_snd))))
    exact ((c.measurable_constant.comp measurable_fst).mul (measurable_const.mul hinv)).add
      hk.stronglyMeasurable.integral_prod_right'.measurable
  have hU (j : ℤ) : Measurable (U[h,δ,A,t] j) := measurable_backwardWaveWeight ht hlim j
  have hzm : Measurable z :=
    (measurable_backwardTotalWeight (loss := 0) fun p _ ↦ hU p.2).inv.smul
      (Lp.stronglyMeasurable (Ghigh (Qhigh u)).1).measurable
  have hpos := ae_backwardWaveWeight_pos_backwardSourceMeasure
    (γ := 100 * δ) (A := A) (t := t) hh hδ hlog
  have hZ : MemLp (Z[h,δ,A,t] z) 2 μ[a] :=
    (backwardDecode_d4_memLp_and_lpNorm_le (fun p _ ↦ hU p.2) hpos (Ghigh (Qhigh u))).1
  exact hbounds hs hlim ht hA hh hδ.le ha hlate (dz := dz) hwm hzm hw hdw hZ

end NLW
