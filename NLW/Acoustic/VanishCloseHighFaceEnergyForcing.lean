module

public import NLW.Acoustic.VanishCloseHighFaceEnergySmall
public import NLW.Acoustic.VanishCloseHighFaceSupply

import all NLW.Acoustic.GraphJoinFailureSequence
import all NLW.Acoustic.GraphJoinSignedComposition
import all NLW.Acoustic.GraphJoinSignedDiagonalBalance
import all NLW.Acoustic.GraphJoinSignedMaterialRate
import all NLW.Acoustic.GraphJoinSignedMixedDecay
import all NLW.Acoustic.GraphJoinSignedMixedForcing
import all NLW.Acoustic.GraphJoinSignedMixedSynthesis
import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.LogFaceLowFrequency
import all NLW.Acoustic.LogFacePlateauRows
import all NLW.Acoustic.VanishCloseBandSumRates
import all NLW.Acoustic.VanishCloseTransportBand
import all NLW.Acoustic.VanishCloseTransportBounded
import all NLW.Acoustic.VanishCloseTransportCommutator
import all NLW.Acoustic.VanishCloseTransportCutoff
import all NLW.Acoustic.VanishCloseTransportForcing
import all NLW.Acoustic.VanishCloseTransportLower
import all NLW.Acoustic.VanishCloseTransportProduct
import all NLW.Acoustic.VanishCloseTransportRows
import all NLW.Acoustic.VanishCloseTransportWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The lower order terms of the energy identity

Section 8.8, Lemma 8.13: in the lower matrix the material rate acts on the displacement and the
shift on the velocity, and the pairing with the forcing `F` tends to zero for tests at high scaled
frequencies.

* `GraphJoinFailureSequence.bandSumForcing_eq`: the forcing of the two rows of the state.
* `VanishCloseBandSumCoefficients.tendsto_energy_forcing`: the limit of the pairings with it.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ComplexConjugate SchwartzMap Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "PT" => ℝ × Space × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "J" => japaneseBracket
local notation "νs" => highSignedShiftMeasure
local notation "Pair" => vanishCloseBandSumPairing

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)

/-- The symbol of the material rate. -/
@[expose] def highMaterialRate (m : ℕ) (p : PT) : ℝ :=
  graphJoinMaterialRate (fun i j x ↦ S.metric (S.σ m) i j (p.1, x))
    (fun i j x ↦ graphJoinMaterialMatrix (S.metric (S.σ m)) (S.drift (S.σ m)) i j (p.1, x)) p.2.1 p.2.2

/-- The material rate acting on the displacement. -/
@[expose] def highRateRow (m : ℕ) : FT → ℂ :=
  graphJoinPhysicalApplyRow (graphJoinMaterialRateAmplitude (S.metric (S.σ m)) (S.drift (S.σ m)))
    (S.bandSumState m 0)

/-- Section 8.8, Lemma 8.13: the lower terms of the two rows are the material rate of the
displacement, the shift of the velocity, and the components of the forcing. -/
theorem bandSumForcing_eq (m : ℕ) (b₁ : ℝ → Fin 3 → Fin 3 → 𝓢(Space, ℂ)) :
    S.bandSumForcing m b₁ 0 = S.highRateRow m + (S.bandForcing m b₁).1 ∧
      S.bandSumForcing m b₁ 1 = (-(2 * S.cStar : ℝ) : ℂ) • S.bandSumState m 1 + (S.bandForcing m b₁).2 := by
  have h (plus : Bool) := mixedLower_eq (S.metric (S.σ m)) (S.drift (S.σ m)) (S.v (S.σ m))
    (S.rapidPotential (S.σ m)) (S.slowPotential (S.σ m)) (S.k (S.σ m)) δ S.cStar b₁ plus
  let E := S.bandForcing m b₁
  have h₁ : S.bandLower m b₁ true = ((1 / 2 : ℂ) • S.highRateRow m +
      (-(S.cStar : ℂ)) • (S.bandMode m true - S.bandMode m false)) +
        fun p ↦ highSignPlus (E.1 p) (E.2 p) := h true
  have h₂ : S.bandLower m b₁ false = ((1 / 2 : ℂ) • S.highRateRow m +
      (-(S.cStar : ℂ)) • (S.bandMode m false - S.bandMode m true)) +
        fun p ↦ highSignMinus (E.1 p) (E.2 p) := h false
  constructor
  · change S.bandLower m b₁ true + S.bandLower m b₁ false = _
    rw [h₁, h₂]
    funext p
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, highSignPlus, highSignMinus, E]
    ring
  · change Complex.I • (S.bandLower m b₁ true - S.bandLower m b₁ false) = _
    rw [h₁, h₂]
    funext p
    change _ = (-(2 * S.cStar : ℝ) : ℂ) * (Complex.I * (S.bandMode m true p - S.bandMode m false p)) + _
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, highSignPlus, highSignMinus, E]
    push_cast
    linear_combination (-(S.bandForcing m b₁).2 p) * Complex.I_mul_I

variable {S}

namespace VanishCloseBandSumCoefficients

variable {K : Set Space} {D κ K₀ : ℝ} (hS : S.VanishCloseBandSumCoefficients K D κ K₀)

include hS

theorem contDiff_materialRate (m : ℕ) : ContDiff ℝ ∞ (S.highMaterialRate m) :=
  contDiff_materialRate_joint (hS.metric_smooth m) (hS.drift_smooth m) (hS.metric_nonneg m)

/-- The row with the material rate is square integrable. -/
theorem rateRow_memLp (m : ℕ) : Measurable (S.highRateRow m) ∧ MemLp (S.highRateRow m) 2 MFT := by
  obtain ⟨A, hA₀, hW⟩ := hS.exists_generator_bounds
  obtain ⟨_, -, h⟩ := uniform_mixed_weyl (j := 0) (A := A)
    (u := fun _ : ℕ ↦ S.bandSumState m 0)
    (q := fun _ ↦ graphJoinMaterialRateAmplitude (S.metric (S.σ m)) (S.drift (S.σ m)))
    (fun _ ↦ measurable_graph_join_material_rate_amplitude _ _ (hS.metric_smooth m) (hS.drift_smooth m))
    hA₀ (fun _ t z ξ ↦ by
      obtain ⟨-, -, -, ⟨W, h₀, -, -⟩, -⟩ := hW m t
      exact (W.norm_le z ξ).trans (mul_le_mul_of_nonneg_right h₀
        (Real.rpow_nonneg (japaneseBracket_pos ξ).le _)))
    (by simpa only [abs_zero, Real.rpow_zero] using (integrable_const (1 : ℝ) (μ := νs)))
    (fun _ ↦ (hS.state_free 0).1 m)
    (by
      simp only [spatialFourierWeight_zero]
      exact ⟨_, lpNorm_nonneg, fun _ ↦ ⟨(hS.state_free 0).1 m, (hS.state_free 0).2.1 m, le_rfl⟩⟩)
  exact ⟨(h 0).1, (h 0).2.1⟩

/-- Section 8.8, Lemma 8.13: the lower terms and the forcing for a bounded test of order zero which
vanishes for `h ⟨ξ⟩ < 3`. The material rate acts on the displacement and the shift on the velocity;
the forcing disappears in the limit. -/
theorem tendsto_energy_forcing (hKo : Metric.closedBall (0 : Space) (outer + 1) ⊆ K)
    {f : ℕ → PT → ℝ} (hf : VanishCloseBandSumSymbol K 0 f) {A : ℝ} (hfA : ∀ m p, |f m p| ≤ A)
    (hfH : ∀ m t y ξ, S.bandScale m t * J ξ < 3 → f m (t, y, ξ) = 0)
    (b₁ : ℕ → ℝ → Fin 3 → Fin 3 → 𝓢(Space, ℂ)) (hb₁ : ∀ m t i j y,
      ↑(if i = j then (1 : ℝ) else 0) + b₁ m t i j y = (S.metric (S.σ m) i j (t, y) : ℂ)) :
    Tendsto (fun m ↦
      (Pair (f m) (S.bandSumForcing m (b₁ m) 0) (S.bandSumState m 0)).re +
        (Pair (f m) (S.bandSumForcing m (b₁ m) 1) (S.bandSumState m 1)).re -
      ((Pair (fun p ↦ S.highMaterialRate m p * f m p) (S.bandSumState m 0) (S.bandSumState m 0)).re -
        2 * S.cStar * (Pair (f m) (S.bandSumState m 1) (S.bandSumState m 1)).re)) atTop (𝓝 0) := by
  obtain ⟨y₀, hy₀⟩ := hS.exists_exterior
  obtain ⟨Dr, hrate⟩ := (hS.highBackground hKo).rate
  have hBj : ∀ m i t r, r ≤ 12 → ∀ y : Space,
      ‖iteratedFDeriv ℝ r (fun x : Space ↦ S.drift (S.σ m) (t, x) i) y‖ ≤ D :=
    fun m i t r hr y ↦ hS.drift_slice_jets m i t r (hr.trans (by norm_num)) y
  obtain ⟨h₁, h₂⟩ := S.tendsZero_bandForcing hS.isCompact hS.shift_nonneg hS.energy hS.metric_smooth
    hS.metric_exterior hS.const_pos hS.elliptic_pos hS.metric_slice_jets hS.metric_elliptic
    hS.drift_smooth hS.drift_exterior hS.const_pos.le hBj hrate hS.rapid_smooth hS.slow_smooth b₁ hb₁
  obtain ⟨⟨A₁, hA₁, hdA⟩, hamp⟩ := S.exists_coefficient_amplitude_bounds hS.isCompact hS.metric_smooth
    hS.metric_exterior hS.const_pos hS.elliptic_pos hS.metric_slice_jets hS.metric_elliptic
    hS.drift_smooth hS.drift_exterior hS.const_pos.le hBj
  obtain ⟨Cw, hCw, hwC⟩ := S.exists_carrier_bound hS.damping_pos hS.shift_nonneg hS.energy
  have hk₀ (m : ℕ) : 0 < S.k (S.σ m) := S.k_pos _
  have hk : Tendsto (fun m ↦ S.k (S.σ m)) atTop (𝓝 0) := S.tendsto_k.comp S.strictMono.tendsto_atTop
  have hHm (m : ℕ) : Measurable (carrierScale (S.k (S.σ m)) δ) :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).measurable
  have hH₀ (m : ℕ) (t : ℝ) : 0 < carrierScale (S.k (S.σ m)) δ t := mul_pos (hk₀ m) (Real.exp_pos _)
  have hHk (m : ℕ) (t : ℝ) (ht : 0 < t) : carrierScale (S.k (S.σ m)) δ t ≤ S.k (S.σ m) :=
    (carrierScale_mem_Icc (hk₀ m).le hS.damping_pos.le ht.le).2
  obtain ⟨⟨hE₁, hE₂⟩, hE₀⟩ := vanishCloseCutoffForcing_below (outer := outer)
    (fun m ↦ S.metric (S.σ m)) (fun m ↦ S.drift (S.σ m)) (fun m ↦ S.v (S.σ m)) hS.isCompact
    hS.metric_smooth hS.drift_smooth hS.metric_exterior
    (fun m ↦ S.v_isAdjointTest _) hk₀ hk hS.damping_pos b₁ hb₁ hS.const_pos.le hA₁
    (fun m t i j r hr y ↦ hS.metric_slice_jets m t i j r (hr.trans (by norm_num)) y) hdA (hamp false)
    hCw hwC
  obtain ⟨C, hC, hj⟩ := hf.jets
  have hU (i : Fin 2) := hS.state_free i
  -- the forcing disappears
  have c₁ := tendsto_symbol_pairing_of_below hk₀ hk hHm hH₀ hHk hS.isCompact hy₀ hf.smooth hf.compact
    hf.exterior le_rfl hC hj (hU 0).1 (hU 0).2 (by norm_num) hfA hfH hE₁ (fun m t x ht ↦ (hE₀ m t x ht).1)
  have c₂ := tendsto_symbol_pairing_of_below hk₀ hk hHm hH₀ hHk hS.isCompact hy₀ hf.smooth hf.compact
    hf.exterior le_rfl hC hj (hU 1).1 (hU 1).2 (by norm_num) hfA hfH hE₂ (fun m t x ht ↦ (hE₀ m t x ht).2)
  have d₁ := tendsto_symbol_pairing_of_tendsto_zero hS.isCompact hy₀ hf.smooth hf.compact hf.exterior
    le_rfl hC hj (hU 0).1 (hU 0).2 (by norm_num) hfA (fun m ↦ (h₁.1 m).1) (fun m ↦ (h₁.1 m).2) h₁.2
  have d₂ := tendsto_symbol_pairing_of_tendsto_zero hS.isCompact hy₀ hf.smooth hf.compact hf.exterior
    le_rfl hC hj (hU 1).1 (hU 1).2 (by norm_num) hfA (fun m ↦ (h₂.1 m).1) (fun m ↦ (h₂.1 m).2) h₂.2
  -- the material rate
  choose hP hPD using hrate
  have hprod := tendsto_symbol_product (R := S.highMaterialRate) (f := f)
    (u := fun m ↦ S.bandSumState m 0) (v := fun m ↦ S.bandSumState m 0) hS.isCompact hy₀
    hS.contDiff_materialRate hf.smooth hf.compact hf.exterior le_rfl le_rfl (by norm_num)
    hC hj hP (fun m t ↦ ⟨(hPD m t).1.le, (hPD m t).2.1.le, (hPD m t).2.2.le⟩)
    (fun m ↦ measurable_graph_join_material_rate_amplitude _ _ (hS.metric_smooth m) (hS.drift_smooth m))
    (fun m t y ξ ↦ (graph_join_material_rate_symbol _ _ hS.isCompact (hS.metric_smooth m)
      (hS.drift_smooth m) (hS.metric_exterior m) (hS.drift_exterior m) (hS.metric_nonneg m) t y ξ).2)
    (hU 0).1 (hU 0).2 (hU 0).1 (hU 0).2.1 (hU 0).2.2.1
  have hre := (Complex.continuous_re.tendsto 0).comp hprod
  rw [Complex.zero_re] at hre
  have hlim := hre.add ((d₁.add c₁).add (d₂.add c₂))
  simp only [add_zero] at hlim
  refine hlim.congr' ?_
  obtain ⟨Cf, hCf⟩ := hS.exists_forcing_bound b₁ hb₁
  filter_upwards [hCf] with m hm
  obtain ⟨e₁, e₂⟩ := S.bandSumForcing_eq m (b₁ m)
  obtain ⟨hXm, hX⟩ := hS.rateRow_memLp m
  let E := S.bandForcing m (b₁ m)
  let E' := S.bandCutoffForcing m (b₁ m)
  have hEm₁ : Measurable E.1 ∧ MemLp E.1 2 MFT := by
    have h : E.1 = S.bandSumForcing m (b₁ m) 0 - S.highRateRow m := by rw [e₁, add_sub_cancel_left]
    rw [h]
    exact ⟨(hm 0).1.sub hXm, (hm 0).2.1.sub hX⟩
  have hEm₂ : Measurable E.2 ∧ MemLp E.2 2 MFT := by
    have h : E.2 = S.bandSumForcing m (b₁ m) 1 - (-(2 * S.cStar : ℝ) : ℂ) • S.bandSumState m 1 := by
      rw [e₂, add_sub_cancel_left]
    rw [h]
    exact ⟨(hm 1).1.sub (((hU 1).1 m).const_smul _), (hm 1).2.1.sub (((hU 1).2.1 m).const_smul _)⟩
  have hE'₁ : Measurable E'.1 ∧ MemLp E'.1 2 MFT := by
    have h : E'.1 = E.1 - (E.1 - E'.1) := (sub_sub_cancel _ _).symm
    rw [h]
    exact ⟨hEm₁.1.sub (h₁.1 m).1, hEm₁.2.sub (h₁.1 m).2⟩
  have hE'₂ : Measurable E'.2 ∧ MemLp E'.2 2 MFT := by
    have h : E'.2 = E.2 - (E.2 - E'.2) := (sub_sub_cancel _ _).symm
    rw [h]
    exact ⟨hEm₂.1.sub (h₂.1 m).1, hEm₂.2.sub (h₂.1 m).2⟩
  have hI {u v : FT → ℂ} (hu : Measurable u ∧ MemLp u 2 MFT) (hv : Measurable v ∧ MemLp v 2 MFT) :=
    integrable_vanishCloseBandSum (hf.smooth m) (hf.compact m) hu.1 hv.1 hu.2 hv.2
  have hUm (i : Fin 2) : Measurable (S.bandSumState m i) ∧ MemLp (S.bandSumState m i) 2 MFT :=
    ⟨(hU i).1 m, (hU i).2.1 m⟩
  have s₁ : Pair (f m) (E.1 - E'.1) (S.bandSumState m 0) = Pair (f m) E.1 (S.bandSumState m 0) -
      Pair (f m) E'.1 (S.bandSumState m 0) :=
    graph_join_midpoint_pairing_sub_left (hI hEm₁ (hUm 0)) (hI hE'₁ (hUm 0))
  have s₂ : Pair (f m) (E.2 - E'.2) (S.bandSumState m 1) = Pair (f m) E.2 (S.bandSumState m 1) -
      Pair (f m) E'.2 (S.bandSumState m 1) :=
    graph_join_midpoint_pairing_sub_left (hI hEm₂ (hUm 1)) (hI hE'₂ (hUm 1))
  have s₃ : Pair (f m) (S.bandSumForcing m (b₁ m) 0) (S.bandSumState m 0) =
      Pair (f m) (S.highRateRow m) (S.bandSumState m 0) + Pair (f m) E.1 (S.bandSumState m 0) := by
    rw [e₁]
    exact graph_join_midpoint_pairing_add_left (hI ⟨hXm, hX⟩ (hUm 0)) (hI hEm₁ (hUm 0))
  have s₄ : Pair (f m) (S.bandSumForcing m (b₁ m) 1) (S.bandSumState m 1) =
      (-(2 * S.cStar : ℝ) : ℂ) * Pair (f m) (S.bandSumState m 1) (S.bandSumState m 1) +
        Pair (f m) E.2 (S.bandSumState m 1) := by
    rw [e₂, ← vanishCloseBandSumPairing_smul_left]
    exact graph_join_midpoint_pairing_add_left
      (hI ⟨(hUm 1).1.const_smul _, (hUm 1).2.const_smul _⟩ (hUm 1)) (hI hEm₂ (hUm 1))
  change (Pair (f m) (S.highRateRow m) (S.bandSumState m 0) -
      Pair (fun p ↦ S.highMaterialRate m p * f m p) (S.bandSumState m 0) (S.bandSumState m 0)).re +
    (((Pair (f m) (E.1 - E'.1) (S.bandSumState m 0)).re + (Pair (f m) E'.1 (S.bandSumState m 0)).re) +
      ((Pair (f m) (E.2 - E'.2) (S.bandSumState m 1)).re +
        (Pair (f m) E'.2 (S.bandSumState m 1)).re)) = _
  rw [s₁, s₂, s₃, s₄, ← Complex.ofReal_neg]
  simp only [Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul]
  ring

end VanishCloseBandSumCoefficients
end GraphJoinFailureSequence
end NLW
