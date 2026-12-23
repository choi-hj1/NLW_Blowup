module

public import NLW.Acoustic.GraphJoinBranches
public import NLW.Acoustic.GraphJoinCutoffGeometry
public import NLW.Acoustic.GraphTrialAdjoint
public import NLW.Scalar.JoinPhysicalError
public import NLW.Scalar.WeightedTemporalJoinError

import NLW.Scalar.JoinFullMoments
import NLW.Scalar.RegularSchedule

/-! # Joining error bounds for the low inverse tests -/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "I₁" => Option (Fin 3)
local notation "I₂" => Option (Fin 3 ⊕ (Fin 3 × Fin 3))
local notation "E[" a "]" => Lp ℂ 2 (sourceTailMeasure a)
local notation "L[" a "]" => Lp ℂ 2 (backwardSourceMeasure a)
local notation "ν[" a "]" => (volume.restrict (Ioi a) : Measure ℝ)

/-- Where the logarithmic and exponential time weights are at least one,
the full joining comparison controls the spatial inverse-order profile. -/
theorem memLp_sourceHnegOneProfile_of_joinedErrorProfile
    {ν : Measure ℝ} [SFinite ν] {H f : ℝ → ℝ}
    (hH : Measurable H) (hf : Measurable f)
    (hL : ∀ᵐ s ∂ν, 1 ≤ Real.log (H s)⁻¹) (hf₀ : ∀ᵐ s ∂ν, 0 ≤ f s)
    {e : ST → ℂ} (he : MemLp (joinedErrorProfile H f e) 2 (ν.prod volume)) :
    MemLp (sourceHnegOneProfile e) 2 (ν.prod volume) := by
  let m (q : ST) := sourceTimeWeight H q.1 * Real.exp (f q.1) *
    d4 (H q.1) (japaneseBracket q.2)
  have hHt := hH.comp (measurable_fst : Measurable (Prod.fst : ST → ℝ))
  have hbr := (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.comp
    (measurable_snd : Measurable (Prod.snd : ST → Space))
  have hm : Measurable m :=
    ((hHt.inv.log.pow_const _).mul (Real.measurable_exp.comp (hf.comp measurable_fst))).mul
      ((((hHt.pow_const (5 : ℕ)).mul hbr).pow_const (4 : ℕ)).const_add 1)
  have hm₁ : ∀ᵐ q ∂ν.prod (volume : Measure Space), 1 ≤ m q := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae hL,
      Measure.quasiMeasurePreserving_fst.ae hf₀] with q hq hfq
    have htime : 1 ≤ sourceTimeWeight H q.1 :=
      Real.one_le_rpow hq (by norm_num)
    have hd : 1 ≤ d4 (H q.1) (japaneseBracket q.2) :=
      le_add_of_nonneg_right (Even.pow_nonneg (by decide : Even (4 : ℕ)) _)
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le htime (Real.one_le_exp hfq)) hd
  have heq (q : ST) : joinedErrorProfile H f e q = m q • sourceHnegOneProfile e q := by
    simp only [joinedErrorProfile, sourceHnegOneProfile, smul_smul, m]
    congr 1
    ring
  have hae : (fun q ↦ (m q)⁻¹ • joinedErrorProfile H f e q) =ᵐ[ν.prod volume]
      sourceHnegOneProfile e :=
    hm₁.mono fun q hq ↦ by
      change (m q)⁻¹ • joinedErrorProfile H f e q = sourceHnegOneProfile e q
      rw [heq, inv_smul_smul₀ (zero_lt_one.trans_le hq).ne']
  refine he.of_le ((hm.inv.aestronglyMeasurable.smul he.aestronglyMeasurable).congr hae) ?_
  filter_upwards [hm₁] with q hq
  rw [heq, norm_smul, Real.norm_of_nonneg (zero_le_one.trans hq)]
  exact le_mul_of_one_le_left (norm_nonneg _) hq

/-- A comparison estimate for the exact pre-cutoff sum gives both low test
profiles, with the second evaluated at any representative of the cutoff error
on the correction measure. -/
theorem memLp_joinLowError_test_profiles
    {a h δ : ℝ} {f : ℝ → ℝ} (hh : 0 < h)
    (hf : Measurable f) (hf₀ : ∀ᵐ s ∂ν[a], 0 ≤ f s)
    (hL : ∀ᵐ s ∂ν[a], 1 ≤ Real.log (sourceScheduleScale h δ s)⁻¹)
    (χ ρ : 𝓢(Space, ℂ)) (U₁ : I₁ → ST → ℝ) (U₂ : I₂ → ST → ℝ)
    (b₁ : I₁ → ℝ → ℝ) (b₂ : I₂ → ℝ → ℝ) (w dw : ST → ℂ)
    {comm : ST → ℂ}
    (hcomm : comm =ᵐ[sourceTailMeasure a] joinLowError χ ρ h δ U₁ U₂ b₁ b₂ w dw)
    (hpre : MemLp (joinedErrorProfile (sourceScheduleScale h δ) f
      (joinLowPreCutoffError ρ h δ U₁ U₂ b₁ b₂ w dw)) 2 (ν[a].prod volume)) :
    MemLp (sourceHnegOneProfile (joinLowPreCutoffError ρ h δ U₁ U₂ b₁ b₂ w dw))
        2 (backwardSourceMeasure a) ∧
      MemLp (sourceHnegOneProfile comm) 2 (backwardSourceMeasure a) := by
  have hH : Measurable (sourceScheduleScale h δ) :=
    (show Continuous (sourceScheduleScale h δ) by unfold sourceScheduleScale; fun_prop).measurable
  have hscale : ∀ᵐ s ∂ν[a], 0 < sourceScheduleScale h δ s ∧ sourceScheduleScale h δ s < 1 :=
    hL.mono fun s hs ↦ by
      have hp : 0 < sourceScheduleScale h δ s := mul_pos hh (Real.exp_pos _)
      exact ⟨hp, (one_lt_inv₀ hp).mp
        ((Real.log_pos_iff (inv_pos.mpr hp).le).mp (zero_lt_one.trans_le hs))⟩
  have hpost :=
    (joinOuterCutoff_joinedErrorProfile_bound_of_memLp hH hf hscale χ hpre).2.1
  rw [backwardSourceMeasure_eq_sourceTailMeasure, sourceTailMeasure]
  refine ⟨memLp_sourceHnegOneProfile_of_joinedErrorProfile hH hf hL hf₀ hpre, ?_⟩
  have hm := memLp_sourceHnegOneProfile_of_joinedErrorProfile hH hf hL hf₀ hpost
  rw [joinLowError_eq_joinOuterCutoff] at hcomm
  exact hm.ae_eq (hcomm.symm.mono fun q hq ↦ congrArg ((japaneseBracket q.2)⁻¹ • ·) hq)

private theorem measurable_join_test_displacement (χ : 𝓢(Space, ℂ)) {u : ST → ℂ}
    (hu : Measurable u) :
    Measurable ((temporalPhysicalCutoffCoefficient χ).applyCutoff u) := by
  let c := temporalPhysicalCutoffCoefficient χ
  have hk : Measurable (fun z : ST × Space ↦ c.kernel (z.1.1, z.2) *
      (1 * u (z.1.1, z.1.2 - z.2))) :=
    (c.measurable_kernel.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul
      (measurable_const.mul (hu.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).sub measurable_snd))))
  exact ((c.measurable_constant.comp measurable_fst).mul (measurable_const.mul hu)).add
    hk.stronglyMeasurable.integral_prod_right'.measurable

section Graph

variable {h δ Cb a₀ R : ℝ} {p : ℕ}
variable {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ} {W₀ : ST → ℝ}
variable {β βt : Fin 3 → ℝ → ℝ} {dInf : Fin 3 → Fin 3 → ℝ → ℝ} {WInf : ℝ → ℝ}

local notation "H" => sourceScheduleScale h δ
local notation "b" => (-graphTrialDensityRate p δ)
local notation "U₁" => (fun i (q : ST) ↦ JoinTemporalCoefficient.coefficient (joinT1JetIndex i) b B d
  (Function.curry W₀) (Prod.fst q) (Prod.snd q))
local notation "U₂" => (fun i (q : ST) ↦ joinT2JetSlot
  (fun j ↦ JoinTemporalCoefficient.coefficient j b B d (Function.curry W₀) (Prod.fst q) (Prod.snd q)) i)
local notation "b₁" => (fun i ↦
  JoinTemporalCoefficient.exteriorConstant (joinT1JetIndex i) b β βt dInf WInf)
local notation "b₂" => (fun i s ↦ joinT2JetSlot
  (fun j ↦ JoinTemporalCoefficient.exteriorConstant j b β βt dInf WInf s) i)

/-- The low inverse tests have their two spatial inverse-order bounds on the
Neumann tail. The displacement and the temporal velocity are evaluated at
the same order-zero encoding of the corrected source. The time threshold
and stage delays depend on the coefficients and cutoffs. -/
theorem exists_graphJoin_test_error_bounds
    (g : GraphJoinCutoffGeometry R) (b₀ : ℕ → ℝ)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (hCb : 1 ≤ Cb)
    {Q : Set Space} (hQ : IsCompact Q) (hH : ∀ s ∈ Ioi a₀, H s ∈ Ioc (0 : ℝ) 1)
    (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j)) (hW₀ : ContDiff ℝ ∞ W₀)
    (hβ : ∀ i, Measurable (β i)) (hβt : ∀ i, Measurable (βt i))
    (hdInf : ∀ i j, Measurable (dInf i j)) (hWInf : Measurable WInf)
    (hBj : ∀ i, JoinCoefficientJetBounds Q (Ioi a₀) H 2 (fun s x ↦ B (s, x) i) (β i))
    (hBtj : ∀ i, JoinCoefficientJetBounds Q (Ioi a₀) H 1
      (fun s x ↦ (fderiv ℝ B (s, x) (1, 0)) i) (βt i))
    (hdj : ∀ i j, JoinCoefficientJetBounds Q (Ioi a₀) H 1
      (fun s x ↦ d i j (s, x)) (dInf i j))
    (hWj : JoinCoefficientJetBounds Q (Ioi a₀) H 0 (Function.curry W₀) WInf) :
    ∃ (delay : ℕ → ℝ) (T : ℝ), (∀ i, b₀ i ≤ delay i) ∧ 0 ≤ T ∧ a₀ ≤ T ∧
      1 ≤ Real.log (H T)⁻¹ ∧
      ∀ (A t K : ℕ → ℝ) (ht : ∀ i, 0 < t i) (_hA : ∀ i, 0 ≤ A i)
        (hstarts : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop),
      Monotone (fun i ↦ A i - Real.sqrt (A i)) →
      (∀ i, delay i ≤ A i - Real.sqrt (A i)) →
      (∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ A i - Real.sqrt (A i)) →
      ∀ {a : ℝ}, T ≤ a → ∀ (ha : 0 ≤ a)
        (S : E[a] →L[ℝ] E[a]) (Rcorr : L[a] →L[ℝ] L[a]) (F : E[a])
        (velocity : E[a] → ST → ℂ),
        let F' := graphJoinSourceEquiv a (Rcorr ((graphJoinSourceEquiv a).symm F))
        let f' := weightedTemporalJoinSourceEncode (K := K) (C_b := Cb) hstarts ht hh hh₁ hδ ha F'
        let minus := weightedLevelFrequencyWeight hstarts t K (100 * δ) h δ Cb
        let w := (temporalPhysicalCutoffCoefficient g.χ₁).applyCutoff
          (fun q ↦ (minus q)⁻¹ • S f' q)
        let dw := velocity f'
        let weighted := sourceTemporalWeightedProfile hstarts t K (100 * δ) h δ (2 * Cb)
        Measurable dw →
        MemLp (weighted 0 w) 2 (sourceTailMeasure a) →
        MemLp (weighted 1 dw) 2 (sourceTailMeasure a) →
        ∀ {comm : ST → ℂ},
        comm =ᵐ[sourceTailMeasure a]
          joinGraphLowError g.ψ g.ρ h δ b B d (Function.curry W₀) β βt dInf WInf w dw →
        MemLp (sourceHnegOneProfile (joinLowPreCutoffError g.ρ h δ U₁ U₂ b₁ b₂ w dw))
          2 (backwardSourceMeasure a) ∧
        MemLp (sourceHnegOneProfile comm) 2 (backwardSourceMeasure a) := by
  have hW : ContDiff ℝ ∞ (Function.uncurry (Function.curry W₀)) := by
    simpa only [Function.uncurry_curry] using hW₀
  obtain ⟨_, _, hm₁, hm₂, hma⟩ :=
    measurable_joinGraphLowError_coefficients b hB hd hW hβ hβt hdInf hWInf
  obtain ⟨M, N, C, envelope, hM, hN, hC, hfirst, hfull, hatom, hi, hE, _⟩ :=
    exists_joinGraphLowError_tail_moments hQ hH b hBj hBtj hdj hWj
  let c₁ (i : I₁) := joinRealCycleDensity (i.elim 0 (fun _ ↦ 1)) (U₁ i) (b₁ i)
  let c₂ (i : I₂) := joinRealCycleDensity
    (i.elim 0 (fun j ↦ j.elim (fun _ ↦ 1) (fun _ ↦ 2))) (U₂ i) (b₂ i)
  let atom (i : I₁) s := joinTransportCoefficientScale i * b₁ i s
  obtain ⟨delay₀, ε, hdelay₀, hε, D, _, hmain⟩ :=
    exists_join_main_and_truncation_comparison_bound g.ρ g.kernel_plateau b₀ hh hh₁ hδ
      (mul_pos zero_lt_two (zero_lt_one.trans_le hCb)) hM hN c₁ c₂ atom hm₁ hm₂ hma
      C hC (fun i ↦ hfirst (Sum.inl i)) (fun i ↦ hfirst (Sum.inr i))
      (fun i ↦ hfull (Sum.inl i)) (fun i ↦ hfull (Sum.inr i)) envelope hatom hi hE
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp hmain
  let Tε (i : ℕ) := -Real.log (ε i / h) / δ
  let delay (i : ℕ) := max (delay₀ i) (Tε (i + 1))
  let Tlog := (1 - Real.log h⁻¹) / δ
  let T := max (max T₀ (max 0 a₀)) (max Tlog (Tε 0))
  have hlog {s : ℝ} (hs : T ≤ s) : 1 ≤ Real.log (H s)⁻¹ := by
    have htlog : Tlog ≤ s :=
      (le_max_left Tlog (Tε 0)).trans ((le_max_right _ _).trans hs)
    have hbound := (div_le_iff₀ hδ).mp htlog
    rw [log_inv_sourceScheduleScale hh]
    linarith only [hbound]
  refine ⟨delay, T, fun i ↦ (hdelay₀ i).trans (le_max_left _ _),
    (le_max_left 0 a₀).trans ((le_max_right _ _).trans (le_max_left _ _)),
    (le_max_right 0 a₀).trans ((le_max_right _ _).trans (le_max_left _ _)),
    hlog le_rfl, ?_⟩
  intro A t K ht hA hstarts hmono hdelay hK a ha ha₀ S Rcorr F v F' f' minus w dw weighted
    hdwm hw hdw comm hcomm
  have hwm : Measurable w := measurable_join_test_displacement g.χ₁
    ((measurable_weightedLevelFrequencyWeight ht hstarts K _ _ _ _).inv.smul
      (Lp.stronglyMeasurable (S f')).measurable)
  have htime : ∀ᵐ s ∂ν[a], s ∈ Ioi a := ae_restrict_mem measurableSet_Ioi
  have hsmall : ∀ᵐ s ∂ν[a], H s ≤ ε ((sourceActiveLevels _ hstarts s).card) := by
    filter_upwards [htime] with s hs
    apply sourceScheduleScale_le_of_time_ge hh hδ (hε _).1
    change Tε _ ≤ s
    generalize hn : (sourceActiveLevels _ hstarts s).card = n
    cases n with
    | zero =>
      exact (le_max_right Tlog (Tε 0)).trans ((le_max_right _ _).trans (ha.trans hs.le))
    | succ i =>
      have hi : i ∈ sourceActiveLevels _ hstarts s := by
        rw [sourceActiveLevels_eq_range hstarts hmono s, Finset.mem_range, hn]
        exact Nat.lt_succ_self i
      exact (le_max_right (delay₀ i) (Tε (i + 1))).trans
        ((hdelay i).trans (mem_sourceActiveLevels.mp hi))
  let f := smoothLevelLimit (100 * δ) (δ / 32) A t
  have hf₀ : ∀ᵐ s ∂ν[a], 0 ≤ f s := htime.mono fun s hs ↦ by
    rw [show f s = smoothLevelLimit (100 * δ) (δ / 32) A t s from rfl,
      ← sourceFullExponent_eq_smoothLevelLimit ht hstarts, sourceFullExponent]
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hδ.le) (ha₀.trans hs.le))
      (Finset.sum_nonneg fun i _ ↦ (smoothStageIncrement_nonneg_le (ht i) (hA i)
        hδ.le (ha₀.trans hs.le)).1)
  have hlim : Tendsto A atTop atTop :=
    tendsto_atTop_mono (fun i ↦ sub_le_self _ (Real.sqrt_nonneg _)) hstarts
  have hf : Measurable f :=
    (contDiff_smoothLevelLimit (100 * δ) (δ / 32) ht hlim).continuous.measurable
  let W := sourcePlusWeight (sourceActiveLevels _ hstarts) K (smoothStageIncrement A t δ)
    (fun s ↦ (100 * δ) * s) H (2 * Cb)⁻¹
  have hwe : weighted 0 w = fun q ↦ W q • w q := by
    funext q
    simp only [weighted, sourceTemporalWeightedProfile, pow_zero, mul_one, W, sourcePlusWeight,
      thresholdWeightPlus, inv_inv, smoothScheduleWeight]
  have hdwe : weighted 1 dw =
      fun q ↦ (W q * (japaneseBracket q.2 + (H q.1)⁻¹)⁻¹) • dw q := by
    funext q
    simp only [weighted, sourceTemporalWeightedProfile, pow_one, sourceTemporalMultiplier, W,
      sourcePlusWeight, thresholdWeightPlus, inv_inv, smoothScheduleWeight]
  rw [hwe, sourceTailMeasure] at hw
  rw [hdwe, sourceTailMeasure] at hdw
  have haT₀ : T₀ ≤ a :=
    (le_max_left T₀ (max 0 a₀)).trans ((le_max_left _ _).trans ha)
  obtain ⟨hpre, _⟩ := hT₀ a haT₀ A t K (100 * δ) ht hA hstarts hmono
    (fun i ↦ (le_max_left (delay₀ i) (Tε (i + 1))).trans (hdelay i))
    hK hsmall hwm hdwm hw hdw
  have hord₁ (i : I₁) : (joinT1Monomial i).order = i.elim 0 (fun _ ↦ 1) := by
    cases i <;> rfl
  have hord₂ (i : I₂) : (joinT2Monomial i).order =
      i.elim 0 (fun j ↦ j.elim (fun _ ↦ 1) (fun _ ↦ 2)) := by
    rcases i with _ | (i | ⟨i, j⟩) <;> rfl
  have hsum : joinLowPreCutoffError g.ρ h δ U₁ U₂ b₁ b₂ w dw =
      joinMainCommutator h δ c₁ c₂ (fun i s ↦ (atom i s : ℂ)) w dw +
        joinTruncationCommutator g.ρ h δ c₁ c₂ atom w dw := by
    simp only [joinLowPreCutoffError, hord₁, hord₂, c₁, c₂, atom]
  exact memLp_joinLowError_test_profiles hh hf hf₀
    (htime.mono fun s hs ↦ hlog (ha.trans hs.le))
    g.ψ g.ρ U₁ U₂ b₁ b₂ w dw hcomm (hsum ▸ hpre)

end Graph

end NLW
