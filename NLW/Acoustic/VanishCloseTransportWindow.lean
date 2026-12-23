module

public import NLW.Acoustic.VanishCloseTransportCutoff
public import NLW.Acoustic.VanishCloseTransportRapid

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
import all NLW.Acoustic.VanishCloseTransportBand
import all NLW.Acoustic.VanishCloseTransportBounded
import all NLW.Acoustic.VanishCloseTransportCommutator
import all NLW.Acoustic.VanishCloseTransportCutoff
import all NLW.Acoustic.VanishCloseTransportForcing
import all NLW.Acoustic.VanishCloseTransportLower
import all NLW.Acoustic.VanishCloseTransportProduct
import all NLW.Acoustic.VanishCloseTransportRapid
import all NLW.Acoustic.VanishCloseTransportRows
import all NLW.Scalar.HighSignedReconstruction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The finite-scale transport identity on frequency windows

Lemmas 8.9 and 8.10: the integrated derivative of the pairing of the signed modes with a test on a
window of scaled frequencies above the cutoff. The ordered products are replaced by the Hamilton
brackets of the symbols, and all errors tend to zero.

* `GraphJoinFailureSequence.tendsto_lowerRow`: the lower row is the pairing with the material rate
  and the shift.
* `GraphJoinFailureSequence.tendsto_windowBalance`: the finite-scale transport identity of the
  actual failure sequence.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ComplexConjugate SchwartzMap Topology

namespace NLW

local notation "FT" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "PT" => ℝ × Space × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "Jb" => japaneseBracket
local notation "νs" => highSignedShiftMeasure
local notation "Slice" => ℝ → Space → Space → ℂ

/-- The symbol of the material rate and the shift. -/
@[expose] def vanishCloseDampingSymbol (b : Fin 3 → Fin 3 → FT → ℝ) (B : FT → Space) (c : ℝ)
    (p : PT) : ℝ :=
  graphJoinMaterialRate (fun i j x ↦ b i j (p.1, x))
    (fun i j x ↦ graphJoinMaterialMatrix b B i j (p.1, x)) p.2.1 p.2.2 - 2 * c

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)
  {K : Set Space} (hK : IsCompact K) {y₀ : Space} (hy₀ : y₀ ∉ K)
  (hδ : 0 < δ) (hc₀ : 0 ≤ c₀) {K₀ : ℝ}
  (hF : ∀ h ∈ Ioo (0 : ℝ) h₀, (F h).EnergyBounds δ 0 1 K₀)
  (hb : ∀ m i j, ContDiff ℝ ∞ (S.metric (S.σ m) i j))
  (hbE : ∀ m i j p, p.2 ∉ K → S.metric (S.σ m) i j p = if i = j then 1 else 0)
  {M κ : ℝ} (hM : 0 < M) (hκ : 0 < κ)
  (hbj : ∀ m t i j r, r ≤ 30 → ∀ y,
    ‖iteratedFDeriv ℝ r (fun x ↦ S.metric (S.σ m) i j (t, x)) y‖ ≤ M)
  (hell : ∀ m p (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, S.metric (S.σ m) i j p * (ξ i * ξ j))
  (hB : ∀ m, ContDiff ℝ ∞ (S.drift (S.σ m))) (hBE : ∀ m p, p.2 ∉ K → S.drift (S.σ m) p = 0)
  {M₁ : ℝ} (hM₁ : 0 ≤ M₁) (hBj : ∀ m i t r, r ≤ 12 → ∀ y : Space,
    ‖iteratedFDeriv ℝ r (fun x : Space ↦ S.drift (S.σ m) (t, x) i) y‖ ≤ M₁)
  {D : ℝ} (hrate : ∀ m t, ∃ P : WeylAmplitudeBounds
    (graphJoinMaterialRateAmplitude (S.metric (S.σ m)) (S.drift (S.σ m)) t) 0,
      P.C₀ = D ∧ P.C₁ = D ∧ P.C₂ = D)
  (hV : ∀ m, ContDiff ℝ ∞ (S.rapidPotential (S.σ m)))
  (hW : ∀ m, ContDiff ℝ ∞ (S.slowPotential (S.σ m)))
  (b₁ : ℕ → ℝ → Fin 3 → Fin 3 → 𝓢(Space, ℂ))
  (hb₁ : ∀ m t i j y,
    ↑(if i = j then (1 : ℝ) else 0) + b₁ m t i j y = (S.metric (S.σ m) i j (t, y) : ℂ))
  {f : ℕ → PT → ℝ} (hf : ∀ m, ContDiff ℝ ∞ (f m)) (hfc : ∀ m, HasCompactSupport (f m))
  (hfK : ∀ m t y ξ, y ∉ K → f m (t, y, ξ) = 0)
  {s C : ℝ} (hs : 0 ≤ s) (hs₁ : 28 * s < 1) (hC : 0 ≤ C)
  (hj : ∀ m t r, r ≤ 14 → ∀ y ξ, ‖iteratedFDeriv ℝ r
    (fun x : Space × Space ↦ f m (t, x.1, Jb ξ • x.2)) (y, (Jb ξ)⁻¹ • ξ)‖ ≤ C * Jb ξ ^ s)
  {A : ℝ} (hfA : ∀ m p, |f m p| ≤ A)
  (hfH : ∀ m t y ξ, S.bandScale m t * Jb ξ < 3 → f m (t, y, ξ) = 0)

include hK hy₀ hδ hc₀ hF hb hbE hM hκ hbj hell hB hBE hM₁ hBj hrate hV hW hb₁ hf hfc hfK hs hs₁ hC
  hj hfA hfH

/-- Pairings of a window test with the forcing of the two signed rows tend to zero. -/
private theorem tendsto_forcingRow :
    Tendsto (fun m ↦ S.bandForcingRow m (b₁ m) (symbolAmplitude (fun p ↦ (f m p : ℂ))))
      atTop (𝓝 0) := by
  have hmode (plus : Bool) := S.bandMode_free_of_metric hK hy₀ hδ hc₀ hF hb hbE hM hκ hbj hell plus
  obtain ⟨h₁, h₂⟩ := S.tendsZero_bandForcing hK hc₀ hF hb hbE hM hκ hbj hell hB hBE hM₁ hBj hrate
    hV hW b₁ hb₁
  have hL := S.eventually_bandLower_memLp hK hδ hc₀ hF hb hbE hM hκ hbj hell hB hBE hM₁ hBj hrate
    hV hW b₁ hb₁
  obtain ⟨⟨A₁, hA₁, hdA⟩, hamp⟩ := S.exists_coefficient_amplitude_bounds hK hb hbE hM hκ hbj
    hell hB hBE hM₁ hBj
  obtain ⟨Cw, hCw, hwC⟩ := S.exists_carrier_bound hδ hc₀ hF
  have hk₀ (m : ℕ) : 0 < S.k (S.σ m) := S.k_pos _
  have hk : Tendsto (fun m ↦ S.k (S.σ m)) atTop (𝓝 0) := S.tendsto_k.comp S.strictMono.tendsto_atTop
  have hHm (m : ℕ) : Measurable (carrierScale (S.k (S.σ m)) δ) :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).measurable
  have hH₀ (m : ℕ) (t : ℝ) : 0 < carrierScale (S.k (S.σ m)) δ t := mul_pos (hk₀ m) (Real.exp_pos _)
  have hHk (m : ℕ) (t : ℝ) (ht : 0 < t) : carrierScale (S.k (S.σ m)) δ t ≤ S.k (S.σ m) :=
    (carrierScale_mem_Icc (hk₀ m).le hδ.le ht.le).2
  obtain ⟨⟨hE₁, hE₂⟩, hE₀⟩ := vanishCloseCutoffForcing_below (outer := outer)
    (fun m ↦ S.metric (S.σ m)) (fun m ↦ S.drift (S.σ m)) (fun m ↦ S.v (S.σ m)) hK hb hB hbE
    (fun m ↦ S.v_isAdjointTest _) hk₀ hk hδ b₁ hb₁ hM.le hA₁
    (fun m t i j r hr y ↦ hbj m t i j r (hr.trans (by norm_num)) y) hdA (hamp false) hCw hwC
  let sgn (plus : Bool) (E : (FT → ℂ) × (FT → ℂ)) (p : FT) : ℂ :=
    (if plus then highSignPlus else highSignMinus) (E.1 p) (E.2 p)
  have hsgn (plus : Bool) : Below (fun m ↦ carrierScale (S.k (S.σ m)) δ) (11 / 4)
      (fun m ↦ sgn plus (S.bandCutoffForcing m (b₁ m))) := by
    cases plus
    · exact ((hE₁.add (hE₂.const_smul Complex.I)).const_smul (1 / 2 : ℂ)).congr fun m p ↦ rfl
    · refine ((hE₁.add (hE₂.const_smul (-Complex.I))).const_smul (1 / 2 : ℂ)).congr fun m p ↦ ?_
      simp only [sgn, ite_true, highSignPlus, bandCutoffForcing, Pi.smul_apply, Pi.add_apply,
        smul_eq_mul]
      ring
  have hsgn₀ (plus : Bool) (m : ℕ) (t : ℝ) (x : Space) (ht : t ≤ 0) :
      sgn plus (S.bandCutoffForcing m (b₁ m)) (t, x) = 0 := by
    have h₁ : (S.bandCutoffForcing m (b₁ m)).1 (t, x) = 0 := (hE₀ m t x ht).1
    have h₂ : (S.bandCutoffForcing m (b₁ m)).2 (t, x) = 0 := (hE₀ m t x ht).2
    cases plus <;> simp only [sgn, h₁, h₂, Bool.false_eq_true, ite_false, ite_true, highSignPlus,
      highSignMinus, smul_zero, add_zero, sub_zero]
  have hcut (plus : Bool) := tendsto_symbol_pairing_of_below hk₀ hk hHm hH₀ hHk hK hy₀ hf hfc hfK
    hs hC hj (hmode plus).1 (hmode plus).2 hs₁ hfA hfH (hsgn plus) (hsgn₀ plus)
  let Df (plus : Bool) (m : ℕ) : FT → ℂ :=
    sgn plus (S.bandForcing m (b₁ m)) - sgn plus (S.bandCutoffForcing m (b₁ m))
  have hDf (plus : Bool) : TendsZeroL2 (Df plus) := by
    cases plus
    · refine ((h₁.add (h₂.const_smul Complex.I)).const_smul (1 / 2 : ℂ)).congr fun m p ↦ ?_
      simp only [Df, sgn, Bool.false_eq_true, ite_false, highSignMinus, Pi.smul_apply, Pi.add_apply,
        Pi.sub_apply, smul_eq_mul]
      ring
    · refine ((h₁.sub (h₂.const_smul Complex.I)).const_smul (1 / 2 : ℂ)).congr fun m p ↦ ?_
      simp only [Df, sgn, ite_true, highSignPlus, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
  have hpair (plus : Bool) := tendsto_symbol_pairing_of_tendsto_zero hK hy₀ hf hfc hfK hs hC hj
    (hmode plus).1 (hmode plus).2 hs₁ hfA
    (fun m ↦ ((hDf plus).1 m).1) (fun m ↦ ((hDf plus).1 m).2) (hDf plus).2
  have hlim := (((hpair true).add (hcut true)).sub ((hpair false).add (hcut false))).const_mul 2
  rw [add_zero, sub_zero, mul_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hL] with m hL
  let q : Slice := symbolAmplitude (fun p ↦ (f m p : ℂ))
  have hZm (plus : Bool) := (hmode plus).1 m
  have hZ₂ (plus : Bool) := (hmode plus).2.1 m
  let X := graphJoinPhysicalApplyRow
    (graphJoinMaterialRateAmplitude (S.metric (S.σ m)) (S.drift (S.σ m)))
      (S.bandMode m true + S.bandMode m false)
  have hXm : Measurable X ∧ MemLp X 2 MFT := by
    choose hP hPD using hrate
    have hD : 0 ≤ D := (nonneg_of_le_bracket ((hP m 0).norm_le 0 0) (norm_nonneg _)).trans_eq
      (hPD m 0).1
    obtain ⟨_, -, h⟩ := uniform_mixed_weyl (j := 0) (A := D)
      (u := fun _ : ℕ ↦ S.bandMode m true + S.bandMode m false)
      (q := fun _ ↦ graphJoinMaterialRateAmplitude (S.metric (S.σ m)) (S.drift (S.σ m)))
      (fun _ ↦ measurable_graph_join_material_rate_amplitude _ _ (hb m) (hB m)) hD
      (fun _ t z ξ ↦ by
        have h := (hP m t).norm_le z ξ
        rwa [(hPD m t).1] at h)
      (by simpa only [abs_zero, Real.rpow_zero] using (integrable_const (1 : ℝ) (μ := νs)))
      (fun _ ↦ (hZm true).add (hZm false))
      (by
        simp only [spatialFourierWeight_zero]
        exact ⟨_, lpNorm_nonneg, fun _ ↦ ⟨(hZm true).add (hZm false), (hZ₂ true).add (hZ₂ false),
          le_rfl⟩⟩)
    exact ⟨(h 0).1, (h 0).2.1⟩
  have hE (plus : Bool) : Measurable (sgn plus (S.bandForcing m (b₁ m))) ∧
      MemLp (sgn plus (S.bandForcing m (b₁ m))) 2 MFT := by
    have h := mixedLower_eq (S.metric (S.σ m)) (S.drift (S.σ m)) (S.v (S.σ m))
      (S.rapidPotential (S.σ m)) (S.slowPotential (S.σ m)) (S.k (S.σ m)) δ S.cStar (b₁ m) plus
    have h' : sgn plus (S.bandForcing m (b₁ m)) = S.bandLower m (b₁ m) plus -
        ((1 / 2 : ℂ) • X + (-(S.cStar : ℂ)) • (S.bandMode m plus - S.bandMode m (!plus))) :=
      eq_sub_of_add_eq' h.symm
    rw [h']
    exact ⟨(hL plus).1.sub ((hXm.1.const_smul _).add (((hZm _).sub (hZm _)).const_smul _)),
      (hL plus).2.sub ((hXm.2.const_smul _).add (((hZ₂ _).sub (hZ₂ _)).const_smul _))⟩
  have hC' (plus : Bool) : Measurable (sgn plus (S.bandCutoffForcing m (b₁ m))) ∧
      MemLp (sgn plus (S.bandCutoffForcing m (b₁ m))) 2 MFT := by
    have h : sgn plus (S.bandCutoffForcing m (b₁ m)) =
        sgn plus (S.bandForcing m (b₁ m)) - Df plus m := (sub_sub_cancel _ _).symm
    rw [h]
    exact ⟨(hE plus).1.sub ((hDf plus).1 m).1, (hE plus).2.sub ((hDf plus).1 m).2⟩
  have hsub (plus : Bool) : graphJoinMidpointPairing νs q (Df plus m) (S.bandMode m plus) =
      graphJoinMidpointPairing νs q (sgn plus (S.bandForcing m (b₁ m))) (S.bandMode m plus) -
        graphJoinMidpointPairing νs q (sgn plus (S.bandCutoffForcing m (b₁ m)))
          (S.bandMode m plus) :=
    graph_join_midpoint_pairing_sub_left
      ((compact_symbol_apply_memLp (hf m) (hfc m) (hZm plus) (hZ₂ plus)).2.2 _ (hE plus).1
        (hE plus).2).2
      ((compact_symbol_apply_memLp (hf m) (hfc m) (hZm plus) (hZ₂ plus)).2.2 _ (hC' plus).1
        (hC' plus).2).2
  change 2 * (((graphJoinMidpointPairing νs q (Df true m) (S.bandMode m true)).re +
      (graphJoinMidpointPairing νs q (sgn true (S.bandCutoffForcing m (b₁ m)))
        (S.bandMode m true)).re) -
    ((graphJoinMidpointPairing νs q (Df false m) (S.bandMode m false)).re +
      (graphJoinMidpointPairing νs q (sgn false (S.bandCutoffForcing m (b₁ m)))
        (S.bandMode m false)).re)) =
    2 * ((graphJoinMidpointPairing νs q (sgn true (S.bandForcing m (b₁ m)))
      (S.bandMode m true)).re - (graphJoinMidpointPairing νs q (sgn false (S.bandForcing m (b₁ m)))
      (S.bandMode m false)).re)
  rw [hsub, hsub, Complex.sub_re, Complex.sub_re]
  ring

/-- Lemmas 8.9 and 8.10: for a test on a window of scaled frequencies above the cutoff, the lower
row of the failure sequence is the signed pairing with the material rate and the shift, up to an
error tending to zero. -/
theorem tendsto_lowerRow :
    Tendsto (fun m ↦
      graphJoinPhysicalLowerRow (S.metric (S.σ m)) (S.drift (S.σ m)) (S.v (S.σ m))
        (S.rapidPotential (S.σ m)) (S.slowPotential (S.σ m)) (S.k (S.σ m)) δ S.cStar (b₁ m)
        (fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦ (f m (t, y, ξ) : ℂ))) -
      S.bandPair m (fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦
        ((vanishCloseDampingSymbol (S.metric (S.σ m)) (S.drift (S.σ m)) S.cStar (t, y, ξ) *
          f m (t, y, ξ) : ℝ) : ℂ)))) atTop (𝓝 0) := by
  have hforce := S.tendsto_forcingRow hK hy₀ hδ hc₀ hF hb hbE hM hκ hbj hell hB hBE hM₁ hBj hrate
    hV hW b₁ hb₁ hf hfc hfK hs hs₁ hC hj hfA hfH
  have hL := S.eventually_bandLower_memLp hK hδ hc₀ hF hb hbE hM hκ hbj hell hB hBE hM₁ hBj hrate
    hV hW b₁ hb₁
  have hmode (plus : Bool) := S.bandMode_free_of_metric hK hy₀ hδ hc₀ hF hb hbE hM hκ hbj hell plus
  obtain ⟨A₀, hA₀, hAW⟩ := (S.exists_coefficient_amplitude_bounds hK hb hbE hM hκ hbj
    hell hB hBE hM₁ hBj).2 false
  obtain ⟨hXm, hXf⟩ := S.bandDisplacement_measurable_and_free_of_bounded_frequencies hA₀
    (fun m i j ↦ (hb m i j).continuous.measurable) (fun m t z ξ ↦ by
      obtain ⟨W, h₀, -, -⟩ := hAW m t
      have h := W.norm_le z ξ
      rw [h₀] at h
      simpa only [Bool.false_eq_true, ite_false, Real.rpow_one] using h)
  have hnonneg (m : ℕ) (p : FT) (ξ : Space) :
      0 ≤ ∑ i, ∑ j, S.metric (S.σ m) i j p * (ξ i * ξ j) :=
    (mul_nonneg hκ.le (sq_nonneg _)).trans (hell m p ξ)
  choose hP hPD using hrate
  let Rt (m : ℕ) (p : PT) : ℝ := graphJoinMaterialRate (fun i j x ↦ S.metric (S.σ m) i j (p.1, x))
    (fun i j x ↦ graphJoinMaterialMatrix (S.metric (S.σ m)) (S.drift (S.σ m)) i j (p.1, x)) p.2.1 p.2.2
  have hRt (m : ℕ) : ContDiff ℝ ∞ (Rt m) := contDiff_materialRate_joint (hb m) (hB m) (hnonneg m)
  have hprod (plus : Bool) := tendsto_symbol_product (R := Rt) (f := f) (u := S.bandDisplacement)
    (v := fun m ↦ S.bandMode m plus) hK hy₀ hRt hf hfc hfK hs le_rfl (by linarith only [hs, hs₁])
    hC hj hP (fun m t ↦ ⟨(hPD m t).1.le, (hPD m t).2.1.le, (hPD m t).2.2.le⟩)
    (fun m ↦ measurable_graph_join_material_rate_amplitude _ _ (hb m) (hB m))
    (fun m t y ξ ↦ (graph_join_material_rate_symbol _ _ hK (hb m) (hB m) (hbE m) (hBE m)
      (hnonneg m) t y ξ).2)
    hXm hXf (hmode plus).1 (hmode plus).2.1 (hmode plus).2.2.1
  have hre (plus : Bool) := (Complex.continuous_re.tendsto 0).comp (hprod plus)
  have hlim := ((hre true).sub (hre false)).add hforce
  rw [Complex.zero_re, sub_zero, add_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [hL] with m hL
  have hfs : ContDiff ℝ ∞ (f m) := hf m
  have hfc : HasCompactSupport (f m) := hfc m
  let q : Slice := symbolAmplitude (fun p ↦ (f m p : ℂ))
  let G (p : PT) : ℝ := Rt m p * f m p
  have hGs : ContDiff ℝ ∞ G := (hRt m).mul hfs
  have hGc : HasCompactSupport G := hfc.mul_left
  let g' : Slice := symbolAmplitude (fun p ↦ (G p : ℂ))
  have hZm (plus : Bool) := (hmode plus).1 m
  have hZ₂ (plus : Bool) := (hmode plus).2.1 m
  have hherm (φ : PT → ℝ) (t : ℝ) (z ξ : Space) :
      conj (symbolAmplitude (fun p ↦ (φ p : ℂ)) t (-z) ξ) =
        symbolAmplitude (fun p ↦ (φ p : ℂ)) t z ξ := by
    have h := graph_join_real_symbol_hermitian (fun _ ↦ 0) (fun y ξ ↦ φ (t, y, ξ)) z ξ
    rwa [show (fun _ : Space ↦ ((0 : ℝ) : ℂ)) = 0 from funext fun _ ↦ Complex.ofReal_zero] at h
  obtain ⟨hqm, M₂, hM₂, hqb⟩ := exists_envelope_of_compact_symbol
    (Complex.ofRealCLM.contDiff.comp hfs) (hfc.comp_left Complex.ofReal_zero)
  obtain ⟨hgm, M₃, hM₃, hgb⟩ := exists_envelope_of_compact_symbol
    (Complex.ofRealCLM.contDiff.comp hGs) (hGc.comp_left Complex.ofReal_zero)
  have hIq {u v : FT → ℂ} (hu : Measurable u) (hv : Measurable v) (hu₂ : MemLp u 2 MFT)
      (hv₂ : MemLp v 2 MFT) :
      Integrable (highPhysicalMidpointKernel id q u v) (Measure.prod νs MFT) :=
    integrable_high_separated_shift_kernel measurable_id hqm hM₂ hqb hu hv hu₂ hv₂
  have hIg {u v : FT → ℂ} (hu : Measurable u) (hv : Measurable v) (hu₂ : MemLp u 2 MFT)
      (hv₂ : MemLp v 2 MFT) :
      Integrable (highPhysicalMidpointKernel id g' u v) (Measure.prod νs MFT) :=
    integrable_high_separated_shift_kernel measurable_id hgm hM₃ hgb hu hv hu₂ hv₂
  let X := graphJoinPhysicalApplyRow
    (graphJoinMaterialRateAmplitude (S.metric (S.σ m)) (S.drift (S.σ m))) (S.bandDisplacement m)
  have hIX (plus : Bool) :
      Integrable (highPhysicalMidpointKernel id q X (S.bandMode m plus)) (Measure.prod νs MFT) := by
    obtain ⟨hqm', ⟨Cq, hCq, hqC⟩, -⟩ := transport_compact_amplitude
      (Complex.ofRealCLM.contDiff.comp hfs) (hfc.comp_left Complex.ofReal_zero)
    have hD : 0 ≤ D := (nonneg_of_le_bracket ((hP m 0).norm_le 0 0) (norm_nonneg _)).trans_eq
      (hPD m 0).1
    exact (integrable_graph_join_signed_ordered_test hqm'
      (measurable_graph_join_material_rate_amplitude _ _ (hb m) (hB m))
      MeasurableSet.univ (fun t ht ↦ (ht (mem_univ t)).elim) hCq hD hqC
      (fun t _ z ξ ↦ by
        have h := (hP m t).norm_le z ξ
        rw [(hPD m t).1, Real.rpow_zero, mul_one] at h
        exact h.trans (le_mul_of_one_le_right hD (one_le_japaneseBracket ξ)))
      (hXm m) (hZm plus) (hXf.1 m) (hZ₂ plus)).1
  have hsplit := lower_pairing_split (q := q) (u := S.bandMode m true) (v := S.bandMode m false)
    (A := X) S.cStar (hherm (f m))
    (mixedLower_eq (S.metric (S.σ m)) (S.drift (S.σ m)) (S.v (S.σ m)) (S.rapidPotential (S.σ m))
      (S.slowPotential (S.σ m)) (S.k (S.σ m)) δ S.cStar (b₁ m) true)
    (mixedLower_eq (S.metric (S.σ m)) (S.drift (S.σ m)) (S.v (S.σ m)) (S.rapidPotential (S.σ m))
      (S.slowPotential (S.σ m)) (S.k (S.σ m)) δ S.cStar (b₁ m) false)
    (hIq (hZm _) (hZm _) (hZ₂ _) (hZ₂ _)) (hIq (hZm _) (hZm _) (hZ₂ _) (hZ₂ _))
    (hIq (hZm _) (hZm _) (hZ₂ _) (hZ₂ _)) (hIq (hZm _) (hZm _) (hZ₂ _) (hZ₂ _))
    (hIX true) (hIX false)
    (hIq (hL true).1 (hZm _) (hL true).2 (hZ₂ _))
    (hIq (hL false).1 (hZm _) (hL false).2 (hZ₂ _))
  have hsum := sum_pairing_sub (g := g') (u := S.bandMode m true) (v := S.bandMode m false) (hherm G)
    (hIg (hZm _) (hZm _) (hZ₂ _) (hZ₂ _)) (hIg (hZm _) (hZm _) (hZ₂ _) (hZ₂ _))
    (hIg (hZm _) (hZm _) (hZ₂ _) (hZ₂ _)) (hIg (hZm _) (hZm _) (hZ₂ _) (hZ₂ _))
  let T (p : PT) : ℝ := (Rt m p - 2 * S.cStar) * f m p
  let N (p : PT) : ℝ := 2 * S.cStar * f m p
  have hTs : ContDiff ℝ ∞ T := ((hRt m).sub contDiff_const).mul hfs
  have hNs : ContDiff ℝ ∞ N := contDiff_const.mul hfs
  have hTc : HasCompactSupport T := hfc.mul_left
  have hNc : HasCompactSupport N := hfc.mul_left
  have hpair := S.bandPair_symbol_add (m := m) (fun plus ↦ ⟨hZm plus, hZ₂ plus⟩)
    (f₁ := fun p ↦ (T p : ℂ)) (f₂ := fun p ↦ (N p : ℂ))
    (Complex.ofRealCLM.contDiff.comp hTs) (hTc.comp_left Complex.ofReal_zero)
    (Complex.ofRealCLM.contDiff.comp hNs) (hNc.comp_left Complex.ofReal_zero)
  have hTN : (fun p ↦ (T p : ℂ)) + (fun p ↦ (N p : ℂ)) = fun p ↦ (G p : ℂ) := by
    funext p
    simp only [Pi.add_apply, T, N, G, ← Complex.ofReal_add]
    congr 1
    ring
  have hN := S.bandPair_symbol_const_mul m (2 * S.cStar) (f m)
  rw [hTN] at hpair
  change S.bandPair m g' = _ + S.bandPair m (symbolAmplitude
    (fun p ↦ ((2 * S.cStar * f m p : ℝ) : ℂ))) at hpair
  rw [hN] at hpair
  have hlow : graphJoinPhysicalLowerRow (S.metric (S.σ m)) (S.drift (S.σ m)) (S.v (S.σ m))
        (S.rapidPotential (S.σ m)) (S.slowPotential (S.σ m)) (S.k (S.σ m)) δ S.cStar (b₁ m) q =
      ((graphJoinMidpointPairing νs q X (S.bandMode m true)).re -
        (graphJoinMidpointPairing νs q X (S.bandMode m false)).re) -
          2 * S.cStar * S.bandPair m q + S.bandForcingRow m (b₁ m) q := hsplit
  have hsum' : (graphJoinMidpointPairing νs g' (S.bandDisplacement m) (S.bandMode m true)).re -
      (graphJoinMidpointPairing νs g' (S.bandDisplacement m) (S.bandMode m false)).re =
        S.bandPair m g' := hsum
  change (graphJoinMidpointPairing νs q X (S.bandMode m true) -
      graphJoinMidpointPairing νs g' (S.bandDisplacement m) (S.bandMode m true)).re -
    (graphJoinMidpointPairing νs q X (S.bandMode m false) -
      graphJoinMidpointPairing νs g' (S.bandDisplacement m) (S.bandMode m false)).re +
      S.bandForcingRow m (b₁ m) q =
    graphJoinPhysicalLowerRow (S.metric (S.σ m)) (S.drift (S.σ m)) (S.v (S.σ m))
        (S.rapidPotential (S.σ m)) (S.slowPotential (S.σ m)) (S.k (S.σ m)) δ S.cStar (b₁ m) q -
      S.bandPair m (symbolAmplitude (fun p ↦ (T p : ℂ)))
  rw [hlow, Complex.sub_re, Complex.sub_re]
  change S.bandPair m g' = _ + 2 * S.cStar * S.bandPair m q at hpair
  linarith only [hsum', hpair]

/-- Lemmas 8.9 and 8.10: the finite-scale transport identity of the failure sequence. For a test on
a window of scaled frequencies above the cutoff the signed pairings with its time derivative, with
the bracket of the drift, and with the material rate and the shift, minus the unsigned pairings with
the brackets of the metric root and of the rapid symbol, tend to zero. The joint jets of the metric
are used at each scale only. -/
theorem tendsto_windowBalance
    (hsym : ∀ m p i j, S.metric (S.σ m) i j p = S.metric (S.σ m) j i p)
    (hbJ : ∀ m, ∃ D > (0 : ℝ), ∀ i j r, r ≤ 30 → ∀ z,
      ‖iteratedFDeriv ℝ r (S.metric (S.σ m) i j) z‖ ≤ D) :
    Tendsto (fun m ↦
      S.bandPair m (fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦
        graphJoinFixedCovectorTimeDerivative (fun p ↦ (f m p : ℂ)) (t, y, ξ))) +
      S.bandPair m (fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦
        vanishCloseTransportBracket (vanishCloseDriftSymbol (S.drift (S.σ m))) (f m) (t, y, ξ))) -
      S.bandSumPair m (fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦
        vanishCloseTransportBracket (vanishCloseRootSymbol (S.metric (S.σ m))) (f m) (t, y, ξ))) -
      (graphJoinMidpointPairing νs (fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦
        vanishCloseTransportBracket (vanishCloseRapidSymbol (S.metric (S.σ m)) (S.bandScale m)
          (S.rapidPotential (S.σ m))) (f m) (t, y, ξ)))
        (S.bandDisplacement m) (S.bandDisplacement m)).re +
      S.bandPair m (fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦
        ((vanishCloseDampingSymbol (S.metric (S.σ m)) (S.drift (S.σ m)) S.cStar (t, y, ξ) *
          f m (t, y, ξ) : ℝ) : ℂ)))) atTop (𝓝 0) := by
  have hs' : s < 1 := by linarith only [hs, hs₁]
  have h₁ := S.tendsto_driftRow hK hy₀ hδ hc₀ hF hb hbE hM hκ hbj hell hf hfc hfK hs hs' hC hj hB hBE
    hM₁ hBj
  have h₂ := S.tendsto_rootRow hK hy₀ hδ hc₀ hF hb hbE hM hκ hbj hell hf hfc hfK hs hs' hC hj
  have h₃ := S.tendsto_rapidRow hK hy₀ hF hb hbE hM hκ hbj hell hV hf hfc hfK (by norm_num) hfH hs hs'
    hC hj
  have h₄ := S.tendsto_lowerRow hK hy₀ hδ hc₀ hF hb hbE hM hκ hbj hell hB hBE hM₁ hBj hrate hV hW b₁
    hb₁ hf hfc hfK hs hs₁ hC hj hfA hfH
  have hlim := (((h₁.add h₂).add h₃).add h₄).neg
  simp only [add_zero, neg_zero] at hlim
  refine hlim.congr' ?_
  have hL := S.eventually_bandLower_memLp hK hδ hc₀ hF hb hbE hM hκ hbj hell hB hBE hM₁ hBj hrate
    hV hW b₁ hb₁
  have hmode (plus : Bool) := S.bandMode_free_of_metric hK hy₀ hδ hc₀ hF hb hbE hM hκ hbj hell plus
  obtain ⟨⟨A₁, hA₁, hdA⟩, hamp⟩ := S.exists_coefficient_amplitude_bounds hK hb hbE hM hκ hbj
    hell hB hBE hM₁ hBj
  filter_upwards [hL] with m hL
  let fc (p : PT) : ℂ := (f m p : ℂ)
  have hfC : ContDiff ℝ ∞ fc := Complex.ofRealCLM.contDiff.comp (hf m)
  have hfcC : HasCompactSupport fc := (hfc m).comp_left Complex.ofReal_zero
  -- the time slab of the test
  obtain ⟨R, hR⟩ := ((hfc m).image continuous_fst).isBounded.subset_closedBall (0 : ℝ)
  have hslab (t : ℝ) (y ξ : Space) (ht : t ∉ Metric.closedBall (0 : ℝ) R) : fc (t, y, ξ) = 0 := by
    have hz : f m (t, y, ξ) = 0 := image_eq_zero_of_notMem_tsupport fun h ↦
      ht (hR ⟨(t, y, ξ), h, rfl⟩)
    change ((f m (t, y, ξ) : ℝ) : ℂ) = 0
    rw [hz, Complex.ofReal_zero]
  let T := |R| + 1
  have hT : 0 < T := by positivity
  have hball : Metric.closedBall (0 : ℝ) R ⊆ Ioo (-T) T := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at ht
    have h := (ht.trans (le_abs_self R)).trans_lt (lt_add_one |R|)
    exact abs_lt.mp h
  let q : Slice := fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦ fc (t, y, ξ))
  let d := graphJoinFixedCovectorTimeDerivative
  let qt : Slice := fun t ↦ highSignedShiftAmplitude 0 (fun y ξ ↦ d fc (t, y, ξ))
  obtain ⟨Op₀, hO, hOs, hOq, hOqt, hzero, M₂, hM₂, hbd⟩ :=
    exists_graph_join_compact_symbol_test_quantization hfC hK
      (fun t y ξ hy ↦ by
        change ((f m (t, y, ξ) : ℝ) : ℂ) = 0
        rw [hfK m t y ξ hy, Complex.ofReal_zero])
      Metric.isClosed_closedBall hslab (exists_bandTest_quantization_jet hfC hfcC)
  have hdC : ContDiff ℝ ∞ (d fc) := (hfC.fderiv_right (by simp)).clm_apply contDiff_const
  have hle (ξ : Space) : M₂ * (Jb ξ)⁻¹ ≤ M₂ :=
    mul_le_of_le_one_right hM₂ (inv_le_one_of_one_le₀ (one_le_japaneseBracket ξ))
  have hherm (t : ℝ) (z ξ : Space) : conj (q t (-z) ξ) = q t z ξ := by
    have h := graph_join_real_symbol_hermitian (fun _ ↦ 0) (fun y ξ ↦ f m (t, y, ξ)) z ξ
    rwa [show (fun _ : Space ↦ ((0 : ℝ) : ℂ)) = 0 from funext fun _ ↦ Complex.ofReal_zero] at h
  choose hd hd₀ _ _ using hdA m
  obtain ⟨D₀, hD₀, hroot⟩ := hamp false
  obtain ⟨D₁, hD₁, hrec⟩ := hamp true
  choose hr hr₀ _ _ using hroot m
  choose hi hi₀ _ _ using hrec m
  obtain ⟨Dj, hDj, hjets⟩ := hbJ m
  obtain ⟨D₂, hD₂, htime⟩ := exists_graph_join_metric_time_amplitude_bounds
    (fun _ : Unit ↦ S.metric (S.σ m)) hK hy₀ hDj hκ (fun _ ↦ hb m) (fun _ ↦ hsym m)
    (fun _ i j r hr z ↦ hjets i j r hr z) (fun _ ↦ hbE m) (fun _ ↦ hell m)
  choose ht ht₀ _ _ using htime ()
  choose hP _ using hrate m
  have hrootle (t : ℝ) (z ξ : Space) : ‖graphJoinMetricSignedAmplitude
      (fun i j y ↦ S.metric (S.σ m) i j (t, y)) false z ξ‖ ≤ D₀ * Jb ξ := by
    have h := (hr t).norm_le z ξ
    rw [hr₀ t] at h
    simpa only [Bool.false_eq_true, ite_false, Real.rpow_one] using h
  have hK₀ := (hF _ (S.mem (S.σ m)).1).nonneg
  let e := S.k (S.σ m) * Real.exp (-δ * (T + 1))
  have he : 0 < e := mul_pos (S.k_pos _) (Real.exp_pos _)
  have hrapid (t : ℝ) (htT : t < T + 1) (z ξ : Space) :
      ‖graphJoinRapidReciprocalAmplitude (fun i j y ↦ S.metric (S.σ m) i j (t, y))
        (carrierScale (S.k (S.σ m)) δ t) (S.rapidPotential (S.σ m) t) z ξ‖ ≤
          (K₀ / (2 * e ^ 2) * D₁) * Jb ξ := by
    have hHe : e ≤ carrierScale (S.k (S.σ m)) δ t :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left htT.le (neg_nonpos.mpr hδ.le))) (S.k_pos _).le
    have hHp : 0 < carrierScale (S.k (S.σ m)) δ t := he.trans_le hHe
    have h₁ : |S.rapidPotential (S.σ m) t / (2 * carrierScale (S.k (S.σ m)) δ t ^ 2)| ≤
        K₀ / (2 * e ^ 2) := by
      rw [abs_div, abs_of_pos (mul_pos two_pos (pow_pos hHp 2))]
      exact div_le_div₀ hK₀ ((hF _ (S.mem _).1).rapid_bound _) (mul_pos two_pos (pow_pos he 2))
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ he.le hHe 2) two_pos.le)
    have h₂ := (hi t).norm_le z ξ
    rw [hi₀ t] at h₂
    have h₃ : Jb ξ ^ (if true then (-1 : ℝ) else 1) ≤ Jb ξ := by
      simp only [ite_true]
      calc
        _ ≤ Jb ξ ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (one_le_japaneseBracket ξ) (by norm_num)
        _ = _ := Real.rpow_one _
    unfold graphJoinRapidReciprocalAmplitude
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul h₁ (h₂.trans (mul_le_mul_of_nonneg_left h₃ hD₁)) (norm_nonneg _) (by positivity)
  have hdM : Measurable (fun p : PT ↦ graphJoinCommonDriftAmplitude
      (fun i p ↦ S.drift (S.σ m) (levelPhysicalCoordinates p) i) p.1 p.2.1 p.2.2) :=
    measurable_graph_join_common_drift_family
      (fun (_ : ℕ) i p ↦ S.drift (S.σ m) (levelPhysicalCoordinates p) i) (fun _ i ↦
      ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).continuous.comp (hB m).continuous).measurable) 0
  have hbal := S.row_balance (S.σ m) hK (hb m) (hB m) (hsym m) (hbE m) (hBE m) hκ.le (hell m)
    (hV m).continuous (hW m).continuous (b₁ m) (hb₁ m)
    (a₀ := -T - 1) (a₁ := -T) (a₂ := T) (a₃ := T + 1)
    (by linarith only) (by linarith only [hT]) (by linarith only)
    (q := q) (qt := qt) hO (hOs.trans hball) hOq hOqt
    (fun t ht ↦ (hzero t fun h ↦ ht (hball h)).1) (fun t ht ↦ (hzero t fun h ↦ ht (hball h)).2)
    (measurable_band_synthesis (f := fun t y ξ ↦ fc (t, y, ξ)) hfC.continuous.measurable)
    (measurable_band_synthesis (f := fun t y ξ ↦ d fc (t, y, ξ)) hdC.continuous.measurable)
    (M := fun _ ↦ M₂) (Mt := fun _ ↦ M₂) (integrable_const _) (integrable_const _)
    (fun t z ξ ↦ (hbd t z ξ).1.trans (hle ξ)) (fun t z ξ ↦ (hbd t z ξ).2.trans (hle ξ)) hherm
    hd hP (fun t ↦ by simpa only [Bool.false_eq_true, ite_false] using hr t)
    (fun t ↦ by simpa only [ite_true] using hi t) ht
    ⟨max D₀ D₂, hD₀.le.trans (le_max_left _ _), fun t z ξ ↦
      ⟨(hrootle t z ξ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (japaneseBracket_pos ξ).le),
        by
          have h := (ht t).norm_le z ξ
          rw [ht₀ t, Real.rpow_one] at h
          exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (japaneseBracket_pos ξ).le)⟩⟩
    ⟨max D₀ (max A₁ (K₀ / (2 * e ^ 2) * D₁)), hD₀.le.trans (le_max_left _ _), fun t htI z ξ ↦
      ⟨(hrootle t z ξ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (japaneseBracket_pos ξ).le),
        by
          have h := (hd t).norm_le z ξ
          rw [Real.rpow_one] at h
          exact h.trans (mul_le_mul_of_nonneg_right ((hd₀ t).trans
            ((le_max_left _ _).trans (le_max_right _ _))) (japaneseBracket_pos ξ).le),
        (hrapid t htI.2 z ξ).trans (mul_le_mul_of_nonneg_right
          ((le_max_right _ _).trans (le_max_right _ _)) (japaneseBracket_pos ξ).le)⟩⟩
    hdM (fun plus ↦ ⟨(hmode plus).1 m, (hmode plus).2.1 m⟩) hL
  change S.bandPair m qt + _ + _ + _ + _ = 0 at hbal
  change _ = S.bandPair m qt + _ - _ - _ + _
  linarith only [hbal]

end GraphJoinFailureSequence
end NLW
