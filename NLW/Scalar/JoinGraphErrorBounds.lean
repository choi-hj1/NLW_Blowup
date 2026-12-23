module

public import NLW.Scalar.JoinFullMoments
public import NLW.Scalar.JoinLocalizedDecay
public import NLW.Scalar.JoinUniformTemporal

import NLW.Scalar.JoinFullDecay
import NLW.Scalar.JoinPhysicalError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! # Tail bounds for the scheduled graph joining error -/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff FourierTransform SchwartzMap Topology

namespace NLW

local notation "ST" => ℝ × Space
local notation "I₁" => Option (Fin 3)
local notation "I₂" => Option (Fin 3 ⊕ (Fin 3 × Fin 3))
local notation "λ₀" => japaneseBracket
variable {h δ : ℝ}

local notation "H" => sourceScheduleScale h δ
local notation "L" => (fun a : ℝ ↦ Real.log (H a)⁻¹)

section Saturation

variable {C_b a : ℝ} {A t K : ℕ → ℝ}

/-- The cap on active thresholds saturates the temporal weight at threshold (2C_b)
on the frequencies of the joining commutator. -/
theorem smoothScheduleWeight_two_mul_eq_exp_on_join_high
    (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (ht : ∀ i, 0 < t i) (hh : 0 < h) (hCb : 0 ≤ C_b)
    (hL : 1 ≤ L a) (hLC : 8 * C_b ≤ L a)
    (hcap : ∀ i, A i - Real.sqrt (A i) ≤ a → K i ≤ L a ^ (1 / 16 : ℝ))
    {ξ : Space} (hξ : (H a ^ 4)⁻¹ / 2 ≤ λ₀ ξ) :
    smoothScheduleWeight hB t K (100 * δ) h δ (2 * C_b) a (λ₀ ξ) =
      Real.exp (smoothLevelLimit (100 * δ) (δ / 32) A t a) := by
  have hH : 0 < H a := mul_pos hh (Real.exp_pos _)
  have hInv : 1 ≤ (H a)⁻¹ := Real.log_nonneg_iff (inv_pos.mpr hH) |>.mp
    (zero_le_one.trans hL)
  have hhigh : (H a ^ 2)⁻¹ / 2 ≤ λ₀ ξ := by
    apply le_trans _ hξ
    rw [← inv_pow, ← inv_pow]
    exact div_le_div_of_nonneg_right (pow_le_pow_right₀ hInv (by norm_num)) zero_le_two
  have hfreq : (H a)⁻¹ / 2 ≤ H a * λ₀ ξ := by
    calc
      _ = H a * ((H a ^ 2)⁻¹ / 2) := by
        rw [← mul_div_assoc, ← inv_pow, pow_two, ← mul_assoc, mul_inv_cancel₀ hH.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hhigh hH.le
  have he : (2 * C_b) * L a ≤ (H a)⁻¹ / 2 := by
    have hx := mul_nonneg (sub_nonneg.mpr hLC) (zero_le_one.trans hL)
    have hquad := Real.quadratic_le_exp_of_nonneg (zero_le_one.trans hL)
    change 1 + L a + L a ^ 2 / 2 ≤ Real.exp (Real.log (H a)⁻¹) at hquad
    rw [Real.exp_log (inv_pos.mpr hH)] at hquad
    nlinarith only [hx, hquad, hL]
  let S := sourceActiveLevels (fun i ↦ A i - Real.sqrt (A i)) hB a
  have hlevels : thresholdLevels S K (2 * C_b) (H a * λ₀ ξ) = S := by
    ext i
    rw [mem_thresholdLevels]
    refine ⟨And.left, fun hi ↦ ⟨hi, ?_⟩⟩
    exact (mul_le_mul_of_nonneg_left
      ((hcap i (mem_sourceActiveLevels.mp hi)).trans
        (Real.rpow_le_self_of_one_le hL (by norm_num)))
      (mul_nonneg zero_le_two hCb)).trans (he.trans hfreq)
  rw [← sourceFullExponent_eq_smoothLevelLimit ht hB]
  change Real.exp (100 * δ * a + ∑ i ∈ thresholdLevels S K (2 * C_b) (H a * λ₀ ξ),
      smoothStageIncrement A t δ i a) =
    Real.exp (100 * δ * a + ∑ i ∈ S, smoothStageIncrement A t δ i a)
  rw [hlevels]

end Saturation

private theorem join_coefficient_remainder_bounds {K : Set Space} (hK : IsCompact K)
    {a₀ a : ℝ} (ha : a₀ ≤ a)
    (hH : ∀ s ∈ Ioi a₀, H s ∈ Ioc (0 : ℝ) 1)
    {U : ST → ℝ} {c : ℝ → ℝ}
    (hj : JoinCoefficientJetBounds K (Ioi a₀) H 0 (fun s x ↦ U (s, x)) c) :
    let f := fun s x ↦ (U (s, x) : ℂ) - (c s : ℂ)
    (∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ s ∂volume.restrict (Ioi a), ‖c s‖ ≤ M) ∧
    (∀ᵐ s ∂volume.restrict (Ioi a), ContDiff ℝ ∞ (f s) ∧ tsupport (f s) ⊆ K) ∧
    (∀ j : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ s ∂volume.restrict (Ioi a), ∀ x,
      ‖iteratedFDeriv ℝ j (f s) x‖ ≤ M * H s ^ (-((j : ℝ) / 2))) := by
  intro f
  obtain ⟨hs, he, M, J, hM, hJ, hlo, hhi⟩ := hj.cycle_jets hH
  obtain ⟨y, hy⟩ : ∃ y, y ∉ K := by
    by_contra! hevery
    exact hK.ne_univ (eq_univ_of_forall hevery)
  have hae : ∀ᵐ s ∂volume.restrict (Ioi a), s ∈ Ioi a₀ :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ hs' ↦ ha.trans_lt hs'
  have hc (s : ℝ) (hs' : s ∈ Ioi a₀) : ‖(c s : ℂ)‖ ≤ M := by
    rw [← he s hs' y hy]
    simpa only [norm_iteratedFDeriv_zero] using hlo s hs' 0 (by norm_num) y
  refine ⟨⟨M, hM, hae.mono fun s hs' ↦ by simpa only [Complex.norm_real] using hc s hs'⟩,
    hae.mono fun s hs' ↦ ⟨(hs s hs').sub contDiff_const, ?_⟩, ?_⟩
  · exact closure_minimal (fun x hx ↦ by
      by_contra hout
      exact hx (sub_eq_zero.mpr (he s hs' x hout))) hK.isClosed
  · intro j
    cases j with
    | zero =>
      refine ⟨2 * M, mul_nonneg zero_le_two hM, hae.mono fun s hs' x ↦ ?_⟩
      simp only [norm_iteratedFDeriv_zero, Nat.cast_zero, zero_div, neg_zero, Real.rpow_zero, mul_one]
      rw [two_mul]
      exact (norm_sub_le _ _).trans (add_le_add
        (by simpa only [norm_iteratedFDeriv_zero] using hlo s hs' 0 (by norm_num) x) (hc s hs'))
    | succ j =>
      refine ⟨J (j + 1), hJ _, hae.mono fun s hs' x ↦ ?_⟩
      change ‖iteratedFDeriv ℝ (j + 1) (fun x ↦ (U (s, x) : ℂ) - (c s : ℂ)) x‖ ≤ _
      rw [iteratedFDeriv_sub_const_apply (Nat.succ_le_succ (Nat.zero_le j)) (c s : ℂ)]
      exact hhi s hs' (j + 1) x

private theorem joinRealCycleDensity_eq_density_cyclesPhysical
    (j : ℕ) (U : ST → ℝ) (c : ℝ → ℝ) :
    joinRealCycleDensity j U c =
      joinFullDensity (joinFullCyclesPhysical j (fun a x ↦ (U (a, x) : ℂ) - (c a : ℂ))) := by
  funext q
  rw [joinFullDensity_cyclesPhysical]
  rfl


/-- The exact low error of the scheduled displacement and velocity has rapid
time decay with every spatial Sobolev order on its starting tail. -/
theorem joinLowError_tail_decay {C_b a₀ a : ℝ} {A t K : ℕ → ℝ}
    (hh : 0 < h) (hδ : 0 < δ) (hCb : 0 ≤ C_b) (ha : 0 ≤ a) (haa₀ : a₀ ≤ a)
    (hlog : 1 ≤ L a) (hlogC : 8 * C_b ≤ L a)
    (hH : ∀ s ∈ Ioi a₀, H s ∈ Ioc (0 : ℝ) 1)
    (hB : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop) (ht : ∀ i, 0 < t i)
    (hcap : ∀ i s, a ≤ s → A i - Real.sqrt (A i) ≤ s → K i ≤ L s ^ (1 / 16 : ℝ))
    (χ ρ : 𝓢(Space, ℂ)) (hρ : (ρ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ ↦ 1)
    (hρe : Function.Even ρ) (hρr : ∀ x, (ρ x).im = 0)
    (hχ : HasCompactSupport (χ : Space → ℂ))
    {Q : Set Space} (hQ : IsCompact Q)
    (U₁ : I₁ → ST → ℝ) (U₂ : I₂ → ST → ℝ) (c₁ : I₁ → ℝ → ℝ) (c₂ : I₂ → ℝ → ℝ)
    (hU₁ : ∀ i, Measurable (U₁ i)) (hU₂ : ∀ i, Measurable (U₂ i))
    (hc₁ : ∀ i, Measurable (c₁ i)) (hc₂ : ∀ i, Measurable (c₂ i))
    (hj₁ : ∀ i, JoinCoefficientJetBounds Q (Ioi a₀) H 0 (fun s x ↦ U₁ i (s, x)) (c₁ i))
    (hj₂ : ∀ i, JoinCoefficientJetBounds Q (Ioi a₀) H 0 (fun s x ↦ U₂ i (s, x)) (c₂ i))
    {w dw : ST → ℂ} (hw : Measurable w) (hdw : Measurable dw)
    (hwL : MemLp (sourceTemporalWeightedProfile hB t K (100 * δ) h δ (2 * C_b) 0 w)
      2 (sourceTailMeasure a))
    (hdwL : MemLp (sourceTemporalWeightedProfile hB t K (100 * δ) h δ (2 * C_b) 1 dw)
      2 (sourceTailMeasure a)) :
    ∀ n : ℕ, scalarTailDecay H λ₀ n a volume (joinLowError χ ρ h δ U₁ U₂ c₁ c₂ w dw) := by
  let W (q : ST) := smoothScheduleWeight hB t K (100 * δ) h δ (2 * C_b) q.1 (λ₀ q.2)
  have htime : ∀ᵐ q ∂sourceTailMeasure a, a < q.1 :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioi)
  have hweight : ∀ᵐ q ∂sourceTailMeasure a, (H q.1 ^ 4)⁻¹ / 2 ≤ λ₀ q.2 →
      Real.exp (smoothLevelLimit (100 * δ) (δ / 32) A t q.1) ≤ W q := by
    filter_upwards [htime] with q hq
    have hLmono : L a ≤ L q.1 := by
      dsimp only
      rw [log_inv_sourceScheduleScale hh, log_inv_sourceScheduleScale hh]
      exact add_le_add (mul_le_mul_of_nonneg_left hq.le hδ.le) le_rfl
    exact fun hξ ↦ (smoothScheduleWeight_two_mul_eq_exp_on_join_high hB ht hh hCb
      (hlog.trans hLmono) (hlogC.trans hLmono) (fun i hi ↦ hcap i q.1 hq.le hi) hξ).ge
  have hA : Tendsto A atTop atTop :=
    tendsto_atTop_mono (fun i ↦ sub_le_self _ (Real.sqrt_nonneg (A i))) hB
  have hbr : Measurable (fun q : ST ↦ λ₀ q.2) :=
    (lipschitzWith_japaneseBracket (E := Space)).continuous.measurable.comp measurable_snd
  have hscale : Measurable H :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).measurable
  have hM : Measurable (fun q : ST ↦ λ₀ q.2 + (H q.1)⁻¹) :=
    hbr.add (hscale.comp measurable_fst).inv
  have hw₂ : MemLp (fun q : ST ↦ (λ₀ q.2)⁻¹ • w q) 2 (sourceTailMeasure a) := by
    refine (memLp_join_localized_field hB ht hδ.le ha hw hwL).of_le
      (hbr.inv.smul hw).aestronglyMeasurable (.of_forall fun q ↦ ?_)
    change ‖(λ₀ q.2)⁻¹ • w q‖ ≤ ‖w q‖
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (japaneseBracket_pos q.2).le)]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ (one_le_japaneseBracket _))
  have hwT : MemLp (fun q : ST ↦ (W q * (λ₀ q.2 + (H q.1)⁻¹)⁻¹) • w q)
      2 (sourceTailMeasure a) := by
    have hp : MemLp (fun q : ST ↦ W q • w q) 2 (sourceTailMeasure a) := by
      change MemLp (fun q : ST ↦ (W q * (λ₀ q.2 + (H q.1)⁻¹)⁻¹ ^ (0 : ℕ)) • w q)
        2 (sourceTailMeasure a) at hwL
      simpa only [pow_zero, mul_one] using hwL
    refine hp.of_le ((hM.inv.aestronglyMeasurable.smul hp.aestronglyMeasurable).congr
      (.of_forall fun q ↦ ?_)) (.of_forall fun q ↦ ?_)
    · change (λ₀ q.2 + (H q.1)⁻¹)⁻¹ • (W q • w q) =
        (W q * (λ₀ q.2 + (H q.1)⁻¹)⁻¹) • w q
      rw [smul_smul, mul_comm]
    · have hμ : 1 ≤ λ₀ q.2 + (H q.1)⁻¹ := (one_le_japaneseBracket q.2).trans
        (le_add_of_nonneg_right (inv_nonneg.mpr (show 0 ≤ H q.1 from (mul_pos hh (Real.exp_pos _)).le)))
      rw [mul_comm, ← smul_smul, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr (zero_le_one.trans hμ))]
      exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hμ)
  have hdwT : MemLp (fun q : ST ↦ (W q * (λ₀ q.2 + (H q.1)⁻¹)⁻¹) • dw q)
      2 (sourceTailMeasure a) := by
    change MemLp (fun q : ST ↦ (W q * (λ₀ q.2 + (H q.1)⁻¹)⁻¹ ^ (1 : ℕ)) • dw q)
      2 (sourceTailMeasure a) at hdwL
    simpa only [pow_one] using hdwL
  let f₁ (i : I₁) := joinFullCyclesPhysical (i.elim 0 (fun _ ↦ 1))
    (fun s x ↦ (U₁ i (s, x) : ℂ) - (c₁ i s : ℂ))
  let f₂ (i : I₂) := joinFullCyclesPhysical (i.elim 0 (fun j ↦ j.elim (fun _ ↦ 1) (fun _ ↦ 2)))
    (fun s x ↦ (U₂ i (s, x) : ℂ) - (c₂ i s : ℂ))
  let atom (i : I₁) (s : ℝ) := joinTransportCoefficientScale i * c₁ i s
  have prep {U : ST → ℝ} {c : ℝ → ℝ} (hU : Measurable U) (hc : Measurable c)
      (hj : JoinCoefficientJetBounds Q (Ioi a₀) H 0 (fun s x ↦ U (s, x)) c) (j : ℕ) :
      let f := joinFullCyclesPhysical j (fun s x ↦ (U (s, x) : ℂ) - (c s : ℂ))
      Measurable (Function.uncurry f) ∧
      (∀ᵐ s ∂volume.restrict (Ioi a), ContDiff ℝ ∞ (f s) ∧ tsupport (f s) ⊆ Q) ∧
      ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ s ∂volume.restrict (Ioi a), ∀ x,
        ‖iteratedFDeriv ℝ k (f s) x‖ ≤ M * H s ^ (-((k : ℝ) / 2)) := by
    obtain ⟨_, hsp, hjet⟩ := join_coefficient_remainder_bounds hQ haa₀ hH hj
    refine ⟨?_, joinFullCyclesPhysical_jet_bound j hsp hjet⟩
    exact ((Complex.continuous_ofReal.measurable.comp hU).sub
      (Complex.continuous_ofReal.measurable.comp (hc.comp measurable_fst))).const_smul
        ((2 * Real.pi) ^ j : ℝ)
  have hf (i : JoinFullSlot) :
      Measurable (Function.uncurry (joinFullPhysical f₁ f₂ i)) ∧
      (∀ᵐ s ∂volume.restrict (Ioi a), ContDiff ℝ ∞ (joinFullPhysical f₁ f₂ i s) ∧
        tsupport (joinFullPhysical f₁ f₂ i s) ⊆ Q) ∧
      ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ᵐ s ∂volume.restrict (Ioi a), ∀ x,
        ‖iteratedFDeriv ℝ k (joinFullPhysical f₁ f₂ i s) x‖ ≤ M * H s ^ (-((k : ℝ) / 2)) := by
    rcases i with i | (i | i)
    · exact prep (hU₁ i) (hc₁ i) (hj₁ i) _
    · exact prep (hU₁ i) (hc₁ i) (hj₁ i) _
    · exact prep (hU₂ i) (hc₂ i) (hj₂ i) _
  have hAtomSlot (i : I₁) : ∃ M : ℝ, 0 ≤ M ∧
      ∀ᵐ s ∂volume.restrict (Ioi a), ‖atom i s‖ ≤ M := by
    obtain ⟨M, hM, hbound⟩ := (join_coefficient_remainder_bounds hQ haa₀ hH (hj₁ i)).1
    refine ⟨‖joinTransportCoefficientScale i‖ * M, mul_nonneg (norm_nonneg _) hM,
      hbound.mono fun s hs ↦ ?_⟩
    exact (norm_mul _ _).le.trans (mul_le_mul_of_nonneg_left hs (norm_nonneg _))
  choose M hM hbound using hAtomSlot
  have hAtom : ∀ᵐ s ∂volume.restrict (Ioi a), ∀ i, ‖atom i s‖ ≤ ∑ i, M i :=
    (ae_all_iff.2 hbound).mono fun s hs i ↦
      (hs i).trans (Finset.single_le_sum (fun i _ ↦ hM i) (Finset.mem_univ i))
  have hd₁ (i : I₁) :
      joinRealCycleDensity (joinT1Monomial i).order (U₁ i) (c₁ i) = joinFullDensity (f₁ i) := by
    rw [joinRealCycleDensity_eq_density_cyclesPhysical]
    cases i <;> rfl
  have hd₂ (i : I₂) :
      joinRealCycleDensity (joinT2Monomial i).order (U₂ i) (c₂ i) = joinFullDensity (f₂ i) := by
    rw [joinRealCycleDensity_eq_density_cyclesPhysical]
    rcases i with _ | (i | ⟨i, j⟩) <;> rfl
  rw [joinLowError_eq_joinOuterCutoff, joinLowPreCutoffError]
  simp_rw [hd₁, hd₂]
  exact joinFullCommutator_decay hh hδ ht hA hlog hweight ρ χ hρ hρe hρr hχ
    f₁ f₂ atom (fun i ↦ (hc₁ i).const_mul _) hAtom hQ
    (fun i ↦ (hf i).1) (fun i ↦ (hf i).2.1) (fun i ↦ (hf i).2.2)
    hw hdw hw₂ (memLp_join_localized_velocity hB ht hh hδ.le ha hdw hdwL) hwT hdwT


section Graph

variable {Q : Set Space} {a₀ b : ℝ}
  {B : ST → Space} {d : Fin 3 → Fin 3 → ST → ℝ} {V : ℝ → Space → ℝ}
  {β βt : Fin 3 → ℝ → ℝ} {dInf : Fin 3 → Fin 3 → ℝ → ℝ} {VInf : ℝ → ℝ}

local notation "U₁" => (fun i (q : ST) ↦ JoinTemporalCoefficient.coefficient (joinT1JetIndex i) b B d V (Prod.fst q) (Prod.snd q))
local notation "U₂" => (fun i (q : ST) ↦ joinT2JetSlot (fun j ↦ JoinTemporalCoefficient.coefficient j b B d V (Prod.fst q) (Prod.snd q)) i)
local notation "c₁" => (fun i ↦ JoinTemporalCoefficient.exteriorConstant (joinT1JetIndex i) b β βt dInf VInf)
local notation "c₂" => (fun i s ↦ joinT2JetSlot (fun j ↦ JoinTemporalCoefficient.exteriorConstant j b β βt dInf VInf s) i)

/-- Any representative of the exact graph low error has decay at every
spatial order on the starting tail. Applied to the Neumann-corrected input
this supplies the commutator decay in the regular graph join. -/
theorem joinGraphLowError_representative_tail_decay
    {C_b a : ℝ} {A t K : ℕ → ℝ}
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (hCb : 0 ≤ C_b)
    (ha : 0 ≤ a) (haa₀ : a₀ ≤ a) (hlog : 1 ≤ L a) (hlogC : 8 * C_b ≤ L a)
    (hH : ∀ s ∈ Ioi a₀, H s ∈ Ioc (0 : ℝ) 1)
    (hstarts : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop)
    (ht : ∀ i, 0 < t i) (hA : ∀ i, 0 ≤ A i)
    (hdelay : ∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ A i - Real.sqrt (A i))
    (χ ρ : 𝓢(Space, ℂ)) (hρ : (ρ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ ↦ 1)
    (hρe : Function.Even ρ) (hρr : ∀ x, (ρ x).im = 0) (hχ : HasCompactSupport (χ : Space → ℂ))
    (hQ : IsCompact Q)
    (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (hV : ContDiff ℝ ∞ (Function.uncurry V))
    (hβ : ∀ i, Measurable (β i)) (hβt : ∀ i, Measurable (βt i))
    (hdInf : ∀ i j, Measurable (dInf i j)) (hVInf : Measurable VInf)
    (hBj : ∀ i, JoinCoefficientJetBounds Q (Ioi a₀) H 2 (fun s x ↦ B (s, x) i) (β i))
    (hBtj : ∀ i, JoinCoefficientJetBounds Q (Ioi a₀) H 1
      (fun s x ↦ (fderiv ℝ B (s, x) (1, 0)) i) (βt i))
    (hdj : ∀ i j, JoinCoefficientJetBounds Q (Ioi a₀) H 1
      (fun s x ↦ d i j (s, x)) (dInf i j))
    (hVj : JoinCoefficientJetBounds Q (Ioi a₀) H 0 V VInf)
    {w dw comm : ST → ℂ} (hw : Measurable w) (hdw : Measurable dw)
    (hwL : MemLp (sourceTemporalWeightedProfile hstarts t K (100 * δ) h δ (2 * C_b) 0 w)
      2 (sourceTailMeasure a))
    (hdwL : MemLp (sourceTemporalWeightedProfile hstarts t K (100 * δ) h δ (2 * C_b) 1 dw)
      2 (sourceTailMeasure a))
    (hcomm : comm =ᵐ[sourceTailMeasure a] joinGraphLowError χ ρ h δ b B d V β βt dInf VInf w dw) :
    ∀ n : ℕ, scalarTailDecay H λ₀ n a volume comm := by
  obtain ⟨hm₁, hm₂, _, _, _⟩ :=
    measurable_joinGraphLowError_coefficients b hB hd hV hβ hβt hdInf hVInf
  have hj := join_temporal_coefficient_jets hQ.isClosed hH b hBj hBtj hdj hVj
  have hcap i s (hs : a ≤ s) (hi : A i - Real.sqrt (A i) ≤ s) :=
    (smooth_schedule_active_bounds ht hA hstarts hh hh₁ hδ (ha.trans hs)
      hdelay i (mem_sourceActiveLevels.mpr hi)).2.2.2
  have hdec := joinLowError_tail_decay hh hδ hCb ha haa₀ hlog hlogC hH hstarts ht hcap
    χ ρ hρ hρe hρr hχ hQ U₁ U₂ c₁ c₂ (fun i ↦ (hm₁ i).1) (fun i ↦ (hm₂ i).1)
    (fun i ↦ (hm₁ i).2) (fun i ↦ (hm₂ i).2) (fun i ↦ hj (joinT1JetIndex i))
    (fun i ↦ joinT2JetSlot_bounds hH hj i) hw hdw hwL hdwL
  intro n m hm
  apply (hdec n m hm).ae_eq
  exact hcomm.symm.mono fun q hq ↦ congrArg (fun v : ℂ ↦ (H q.1 ^ (-m) * λ₀ q.2 ^ n) • v) hq

/-- The quantitative bound and the all-order bounds hold for the same
measurable commutator. The comparison constant, stage delays and lower
bound on the starting time are fixed before the schedule. -/
theorem exists_joinGraphLowError_bounds {C_b : ℝ}
    {ι₁ ιd ι₂ : Type*} (J₁ : Finset ι₁) (Jd : Finset ιd) (J₂ : Finset ι₂)
    (T₁ : ι₁ → TemporalFourierTerm) (dtT₁ : ιd → TemporalFourierTerm)
    (T₂ : ι₂ → TemporalFourierTerm) {Btemporal Mtemporal Rtemporal B₀ : ℝ}
    (hBtemporal : 0 ≤ Btemporal) (hMtemporal : 0 ≤ Mtemporal)
    (hRtemporal : 0 ≤ Rtemporal) (hB₀ : 0 ≤ B₀) (Ttemporal : ℝ)
    (χ ρ : 𝓢(Space, ℂ)) (hρ : (ρ : Space → ℂ) =ᶠ[𝓝 (0 : Space)] fun _ ↦ 1)
    (hχreal : ∀ x, (χ x).im = 0) (hρeven : Function.Even ρ) (hρreal : ∀ x, (ρ x).im = 0)
    (hχ : HasCompactSupport (χ : Space → ℂ))
    (b₀ : ℕ → ℝ)
    (hh : 0 < h) (hh₁ : h ≤ 1) (hδ : 0 < δ) (hCb : 1 ≤ C_b)
    (hH : ∀ s ∈ Ioi a₀, H s ∈ Ioc (0 : ℝ) 1)
    (hQ : IsCompact Q)
    (hB : ContDiff ℝ ∞ B) (hd : ∀ i j, ContDiff ℝ ∞ (d i j))
    (hV : ContDiff ℝ ∞ (Function.uncurry V))
    (hβ : ∀ i, Measurable (β i)) (hβt : ∀ i, Measurable (βt i))
    (hdInf : ∀ i j, Measurable (dInf i j)) (hVInf : Measurable VInf)
    (hBj : ∀ i, JoinCoefficientJetBounds Q (Ioi a₀) H 2 (fun s x ↦ B (s, x) i) (β i))
    (hBtj : ∀ i, JoinCoefficientJetBounds Q (Ioi a₀) H 1
      (fun s x ↦ (fderiv ℝ B (s, x) (1, 0)) i) (βt i))
    (hdj : ∀ i j, JoinCoefficientJetBounds Q (Ioi a₀) H 1
      (fun s x ↦ d i j (s, x)) (dInf i j))
    (hVj : JoinCoefficientJetBounds Q (Ioi a₀) H 0 V VInf) :
    let Ctemporal := joinTemporalConstant J₁ Jd J₂ T₁ dtT₁ T₂ Btemporal Mtemporal Rtemporal B₀
    ∃ (delay : ℕ → ℝ) (T D : ℝ), (∀ i, b₀ i ≤ delay i) ∧ 0 ≤ T ∧ a₀ ≤ T ∧
      1 ≤ L T ∧ 8 * C_b ≤ L T ∧ 0 ≤ D ∧
      let Ccomm := joinUniformCommConstant χ D Ctemporal
      0 ≤ Ccomm ∧
      ∀ (A t K : ℕ → ℝ) (_ht : ∀ i, 0 < t i) (_hA : ∀ i, 0 ≤ A i)
        (hstarts : Tendsto (fun i ↦ A i - Real.sqrt (A i)) atTop atTop),
      Monotone (fun i ↦ A i - Real.sqrt (A i)) →
      (∀ i, delay i ≤ A i - Real.sqrt (A i)) →
      (∀ i, (K i ^ 16 - Real.log h⁻¹) / δ ≤ A i - Real.sqrt (A i)) →
      ∀ a ≥ max T Ttemporal,
        let f := smoothLevelLimit (100 * δ) (δ / 32) A t
        let plus := sourcePlusWeight (sourceActiveLevels _ hstarts) K
          (smoothStageIncrement A t δ) (fun s ↦ (100 * δ) * s) H C_b
        let decode := fun u : Lp ℂ 2 (sourceTailMeasure a) ↦ sourceDecode H f plus u
        let W := sourceTemporalWeightedProfile hstarts t K (100 * δ) h δ (2 * C_b)
        ∀ (g v : Lp ℂ 2 (sourceTailMeasure a) → ST → ℂ),
        (∀ u, Measurable (g u) ∧ Measurable (v u)) →
        (∀ (r s : ℝ) u w, g (r • u + s • w) =ᵐ[sourceTailMeasure a] r • g u + s • g w) →
        (∀ (r s : ℝ) u w, v (r • u + s • w) =ᵐ[sourceTailMeasure a] r • v u + s • v w) →
        (∀ u, joint_hermitian_ae (sourceTailMeasure a) (decode u) →
          joint_hermitian_ae (sourceTailMeasure a) (g u) ∧ joint_hermitian_ae (sourceTailMeasure a) (v u)) →
        (∀ u, MemLp (W 0 (g u)) 2 (sourceTailMeasure a) ∧ MemLp (W 1 (v u)) 2 (sourceTailMeasure a) ∧
          lpNorm (W 0 (g u)) 2 (sourceTailMeasure a) + lpNorm (W 1 (v u)) 2 (sourceTailMeasure a) ≤
            Ctemporal * sourceX0 (sourceTailMeasure a) H plus (decode u)) →
        ∃ E₁ : Lp ℂ 2 (sourceTailMeasure a) → ST → ℂ,
          (∀ u, Measurable (E₁ u) ∧
            E₁ u =ᵐ[sourceTailMeasure a] joinGraphLowError χ ρ h δ b B d V β βt dInf VInf (g u) (v u)) ∧
          (∀ u w, E₁ (u + w) =ᵐ[sourceTailMeasure a] E₁ u + E₁ w) ∧
          (∀ (r : ℝ) u, E₁ (r • u) =ᵐ[sourceTailMeasure a] r • E₁ u) ∧
          (∀ u, MemLp (joinedErrorProfile H f (E₁ u)) 2 (sourceTailMeasure a)) ∧
          (∀ u, lpNorm (joinedErrorProfile H f (E₁ u)) 2 (sourceTailMeasure a) ≤
            (Ccomm * Real.log (H a)⁻¹ ^ (-(3 / 4) : ℝ)) *
              sourceX0 (sourceTailMeasure a) H plus (decode u)) ∧
          (∀ u, joint_hermitian_ae (sourceTailMeasure a) (decode u) →
            joint_hermitian_ae (sourceTailMeasure a) (E₁ u)) ∧
          (∀ u n, scalarTailDecay H λ₀ n a volume (E₁ u)) := by
  intro Ctemporal
  obtain ⟨hm₁, hm₂, _, _, _⟩ :=
    measurable_joinGraphLowError_coefficients b hB hd hV hβ hβt hdInf hVInf
  obtain ⟨M, N, C, E, hM, hN, hC, hfirst, hfull, hatom, hi, hE, _⟩ :=
    exists_joinGraphLowError_tail_moments hQ hH b hBj hBtj hdj hVj
  obtain ⟨delay, T₀, D, hdelay, hT₀, ha₀, hlog, hD, hCcomm, hError⟩ :=
    exists_joinLowError_operator_uniform J₁ Jd J₂ T₁ dtT₁ T₂ hBtemporal hMtemporal hRtemporal
      hB₀ Ttemporal χ ρ hρ hχreal hρeven hρreal b₀ hh hh₁ hδ hCb hM hN U₁ U₂ c₁ c₂
      (fun i ↦ (hm₁ i).1) (fun i ↦ (hm₂ i).1) (fun i ↦ (hm₁ i).2) (fun i ↦ (hm₂ i).2)
      C hC (fun i ↦ hfirst (Sum.inl i)) (fun i ↦ hfirst (Sum.inr i))
      (fun i ↦ hfull (Sum.inl i)) (fun i ↦ hfull (Sum.inr i)) E hatom hi hE
  let T := max T₀ ((8 * C_b - Real.log h⁻¹) / δ)
  have hlate : T₀ ≤ T := le_max_left _ _
  have hlogMono {s r : ℝ} (hsr : s ≤ r) : L s ≤ L r := by
    dsimp only
    rw [log_inv_sourceScheduleScale hh, log_inv_sourceScheduleScale hh]
    exact add_le_add (mul_le_mul_of_nonneg_left hsr hδ.le) le_rfl
  have hlogC : 8 * C_b ≤ L T := by
    have hbound := (div_le_iff₀ hδ).mp (le_max_right T₀ ((8 * C_b - Real.log h⁻¹) / δ))
    change 8 * C_b ≤ Real.log (H T)⁻¹
    rw [log_inv_sourceScheduleScale hh]
    linarith only [hbound]
  refine ⟨delay, T, D, hdelay, hT₀.trans hlate, ha₀.trans hlate, hlog.trans (hlogMono hlate),
    hlogC, hD, hCcomm, ?_⟩
  intro A t K ht hA hstarts hmono hst hcap a ha f plus decode W g v hmeas hg hv hreal hbound
  have haT : T ≤ a := (le_max_left _ _).trans ha
  have ha' : max T₀ Ttemporal ≤ a :=
    max_le ((le_max_left T₀ _).trans haT) ((le_max_right _ _).trans ha)
  have hcompare := hError A t K ht hA hstarts hmono hst hcap a ha'
  rw [backwardSourceMeasure_eq_sourceTailMeasure a] at hcompare
  obtain ⟨E₁, hrep, hadd, hsmul, hmem, hnorm, hreality⟩ := hcompare g v hg hv hreal hbound
  refine ⟨E₁, hrep, hadd, hsmul, hmem, hnorm, hreality, fun u ↦ ?_⟩
  exact joinGraphLowError_representative_tail_decay hh hh₁ hδ (zero_le_one.trans hCb)
    (hT₀.trans (hlate.trans haT)) (ha₀.trans (hlate.trans haT))
    (hlog.trans (hlogMono (hlate.trans haT))) (hlogC.trans (hlogMono haT))
    hH hstarts ht hA hcap χ ρ hρ hρeven hρreal hχ hQ hB hd hV hβ hβt hdInf hVInf
    hBj hBtj hdj hVj (hmeas u).1 (hmeas u).2 (hbound u).1 (hbound u).2.1 (hrep u).2

end Graph

end NLW
