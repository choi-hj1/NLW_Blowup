module

public import NLW.Acoustic.VanishCloseTransportBounded

import all NLW.Acoustic.GraphJoinFailureSequence
import all NLW.Acoustic.GraphJoinSignedDiagonalBalance
import all NLW.Acoustic.GraphJoinSignedMixedSynthesis
import all NLW.Acoustic.LogFaceActualBalance
import all NLW.Acoustic.LogFaceLowFrequency
import all NLW.Acoustic.LogFacePlateauRows
import all NLW.Acoustic.VanishCloseTransportBand
import all NLW.Acoustic.VanishCloseTransportBounded
import all NLW.Acoustic.VanishCloseTransportCommutator
import all NLW.Scalar.HighSignedReconstruction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The lower row of the band balance

Section 8.9, proof of (8.14), with (8.20): the lower row of the finite-scale identity consists of
the material factor, the shift, and the forcing. The off-diagonal shift terms cancel by symmetry,
and the material factor gives the product symbol, so that only the forcing remains.

* `vanishCloseForcing`: the two components of the forcing.
* `GraphJoinFailureSequence.tendsto_bandLowerDefect`: the lower row equals the damping pairing plus
  the forcing pairing, up to an error tending to zero.
* `GraphJoinFailureSequence.tendsto_bandRemainderRow_iff_forcing`: the remainder of the band balance
  tends to zero exactly when the forcing pairing does.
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

/-- The displacement and velocity components of the forcing in the physical signed rows: the cutoff
terms, the second Weyl remainders of the metric root, and the shifted residual. -/
@[expose] def vanishCloseForcing
    (b : Fin 3 → Fin 3 → FT → ℝ) (B : FT → Space) (u : CT → ℂ)
    (V : ℝ → ℝ) (W : CT → ℝ) (k δ c : ℝ)
    (b₁ : ℝ → Fin 3 → Fin 3 → 𝓢(Space, ℂ)) : (FT → ℂ) × (FT → ℂ) :=
  let χ := fun s ↦ Real.smoothTransition (s - 1)
  let H := carrierScale k δ
  let B₁ (i : Fin 3) (p : CT) : ℝ := B (levelPhysicalCoordinates p) i
  let β (t : ℝ) (i j : Fin 3) (y : Space) := b i j (t, y)
  let m (i j : Fin 3) (p : CT) := b i j (levelPhysicalCoordinates p)
  let d := graphJoinCommonDriftAmplitude B₁
  let q t := graphJoinMetricSignedAmplitude (β t) false
  let p t := graphJoinMetricSignedAmplitude (β t) true
  let r := graphJoinMaterialRateAmplitude b B
  let w (t : ℝ) (x : Space) := physicalCarrierAngularProfile u (t, x)
  let v (t : ℝ) (x : Space) := physicalCarrierAngularProfile (scalarTransport B₁ u) (t, x)
  let U₁ (t : ℝ) (x : Space) := carrierP χ (H t) x • w t x
  let Vfull (z : CT) := V z.1 / H z.1 ^ 2 + W z
  let F (t : ℝ) (x : Space) := carrierP χ (H t) x •
    physicalCarrierAngularProfile (scalarShiftedOperator B₁ m Vfull c u) (t, x)
  let G (t : ℝ) (x : Space) := carrierP χ (H t) x •
    physicalCarrierAngularProfile (fun z ↦ (W z + c ^ 2) • u z) (t, x)
  (fun z ↦ (weylFourierOp νs (q z.1) (positiveCutoffDrift νs (H z.1) δ χ (d z.1) (w z.1)) +
      metricDriftFactorRemainder νs νs νs (d z.1) (r z.1) (q z.1) (U₁ z.1)) z.2,
    fun z ↦ (weylPairIntegral νs νs (weylSquareRemainderAmplitude (q z.1)) (U₁ z.1) z.2 -
        positiveMetricFourierCorrection (b₁ z.1) (U₁ z.1) z.2) +
      (V z.1 : ℂ) • ((H z.1 ^ 2)⁻¹ •
        weylPairIntegral νs νs (weylPairRemainderAmplitude (p z.1) (q z.1)) (U₁ z.1) z.2) +
      F z.1 z.2 - G z.1 z.2 + positiveCutoffDrift νs (H z.1) δ χ (d z.1) (v z.1) z.2 +
      ∑ i, ∑ j, lowCarrierCommutator volume (H z.1) χ
        (lowCarrierMetricAmplitude (b₁ z.1 i j) i j) (w z.1) z.2)

/-- The lower term of either signed row: the material factor on the displacement, the shift, and
the forcing. -/
private theorem mixedLower_eq
    (b : Fin 3 → Fin 3 → FT → ℝ) (B : FT → Space) (u : CT → ℂ)
    (V : ℝ → ℝ) (W : CT → ℝ) (k δ c : ℝ) (b₁ : ℝ → Fin 3 → Fin 3 → 𝓢(Space, ℂ)) (plus : Bool) :
    let Z := graphJoinPhysicalMixedMode b B u k δ
    let E := vanishCloseForcing b B u V W k δ c b₁
    (fun p : FT ↦ graphJoinPhysicalMixedLower b B u V W k δ c b₁ plus p.1 p.2) =
      ((1 / 2 : ℂ) • graphJoinPhysicalApplyRow (graphJoinMaterialRateAmplitude b B)
          (Z true + Z false) + (-(c : ℂ)) • (Z plus - Z (!plus))) +
        fun p ↦ (if plus then highSignPlus else highSignMinus) (E.1 p) (E.2 p) := by
  intro Z E
  funext p
  have hX : (fun x ↦ (Z true + Z false) (p.1, x)) =
      weylFourierOp νs (graphJoinMetricSignedAmplitude (fun i j x ↦ b i j (p.1, x)) false)
        (fun ξ ↦ carrierP (fun r ↦ Real.smoothTransition (r - 1)) (carrierScale k δ p.1) ξ •
          physicalCarrierAngularProfile u (p.1, ξ)) := by
    funext x
    simp only [Z, Pi.add_apply, graphJoinPhysicalMixedMode, ite_true, Bool.false_eq_true, ite_false,
      highSignPlus, highSignMinus, positiveFrequencyState, smul_eq_mul]
    ring
  have hA : graphJoinPhysicalApplyRow (graphJoinMaterialRateAmplitude b B) (Z true + Z false) p =
      weylFourierOp νs (graphJoinMaterialRateAmplitude b B p.1)
        (weylFourierOp νs (graphJoinMetricSignedAmplitude (fun i j x ↦ b i j (p.1, x)) false)
        (fun ξ ↦ carrierP (fun r ↦ Real.smoothTransition (r - 1)) (carrierScale k δ p.1) ξ •
          physicalCarrierAngularProfile u (p.1, ξ))) p.2 := by
    unfold graphJoinPhysicalApplyRow
    rw [hX]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hA ⊢
  rw [hA, neg_mul, ← sub_eq_add_neg]
  rfl

private theorem lower_pairing_split {q : Slice} {u v A L₁ L₂ E₁ E₂ : FT → ℂ} (c : ℝ)
    (hq : ∀ t z ξ, conj (q t (-z) ξ) = q t z ξ)
    (h₁ : L₁ = ((1 / 2 : ℂ) • A + (-(c : ℂ)) • (u - v)) + E₁)
    (h₂ : L₂ = ((1 / 2 : ℂ) • A + (-(c : ℂ)) • (v - u)) + E₂) :
    let Int (a b : FT → ℂ) := Integrable (highPhysicalMidpointKernel id q a b) (Measure.prod νs MFT)
    let I := graphJoinMidpointPairing νs q
    Int u u → Int v u → Int u v → Int v v → Int A u → Int A v → Int L₁ u → Int L₂ v →
    2 * ((I L₁ u).re - (I L₂ v).re) =
      ((I A u).re - (I A v).re) - 2 * c * ((I u u).re - (I v v).re) +
        2 * ((I E₁ u).re - (I E₂ v).re) := by
  intro Int I huu hvu huv hvv hAu hAv hL₁ hL₂
  have hsub {a b w : FT → ℂ} (ha : Int a w) (hb : Int b w) : Int (a - b) w := by
    refine (ha.sub hb).congr (.of_forall fun x ↦ ?_)
    simp only [highPhysicalMidpointKernel, Pi.sub_apply, sub_mul, mul_sub]
  have hadd {a b w : FT → ℂ} (ha : Int a w) (hb : Int b w) : Int (a + b) w := by
    refine (ha.add hb).congr (.of_forall fun x ↦ ?_)
    simp only [highPhysicalMidpointKernel, Pi.add_apply, add_mul, mul_add]
  have hsplit {L E g w : FT → ℂ} (h : L = ((1 / 2 : ℂ) • A + (-(c : ℂ)) • g) + E)
      (hL : Int L w) (hA : Int A w) (hg : Int g w) :
      (I L w).re = (I A w).re / 2 + (I ((-(c : ℂ)) • g) w).re + (I E w).re := by
    have hA' : Int ((1 / 2 : ℂ) • A) w := integrable_graph_join_midpoint_smul_left hA _
    have hg' : Int ((-(c : ℂ)) • g) w := integrable_graph_join_midpoint_smul_left hg _
    have hE : E = L - ((1 / 2 : ℂ) • A + (-(c : ℂ)) • g) := by rw [h, add_sub_cancel_left]
    have hE' : Int E w := by
      rw [hE]
      exact hsub hL (hadd hA' hg')
    have he : I L w = I ((1 / 2 : ℂ) • A) w + I ((-(c : ℂ)) • g) w + I E w := by
      rw [h]
      change graphJoinMidpointPairing νs q _ w = _
      rw [graph_join_midpoint_pairing_add_left (hadd hA' hg') hE',
        graph_join_midpoint_pairing_add_left hA' hg']
    have hh : I ((1 / 2 : ℂ) • A) w = (1 / 2 : ℂ) * I A w :=
      graph_join_midpoint_pairing_smul_left νs q A w _
    have hr : ((1 / 2 : ℂ) * I A w).re = (I A w).re / 2 := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
      ring
    rw [he, hh, Complex.add_re, Complex.add_re, hr]
  have hd := graph_join_diagonal_difference_damping (ν := νs) q u v c
    high_signed_shift_measure_map_neg hq huu hvu huv hvv
  rw [hsplit h₁ hL₁ hAu (hsub huu hvu), hsplit h₂ hL₂ hAv (hsub hvv huv)]
  change 2 * ((I ((-(c : ℂ)) • (u - v)) u).re - (I ((-(c : ℂ)) • (v - u)) v).re) =
    -(2 * c) * ((I u u).re - (I v v).re) at hd
  linarith only [hd]

/-- For a Hermitian amplitude the difference of the two pairings with the sum of the states is the
signed diagonal difference. -/
private theorem sum_pairing_sub {g : Slice} {u v : FT → ℂ}
    (hg : ∀ t z ξ, conj (g t (-z) ξ) = g t z ξ) :
    let Int (a b : FT → ℂ) := Integrable (highPhysicalMidpointKernel id g a b) (Measure.prod νs MFT)
    let I := graphJoinMidpointPairing νs g
    Int u u → Int v u → Int u v → Int v v →
    (I (u + v) u).re - (I (u + v) v).re = (I u u).re - (I v v).re := by
  intro Int I huu hvu huv hvv
  have h := integral_high_physical_midpoint_conj_swap high_signed_shift_measure_map_neg hg huv hvu
  have hr : (I u v).re = (I v u).re := by
    have h' := congrArg Complex.re h
    rw [Complex.conj_re] at h'
    exact h'
  change (graphJoinMidpointPairing νs g (u + v) u).re -
    (graphJoinMidpointPairing νs g (u + v) v).re = _
  rw [graph_join_midpoint_pairing_add_left huu hvu, graph_join_midpoint_pairing_add_left huv hvv,
    Complex.add_re, Complex.add_re]
  change (I u u).re + (I v u).re - ((I u v).re + (I v v).re) = _
  linarith only [hr]

namespace GraphJoinFailureSequence

variable {δ h₀ c₀ c₁ a outer : ℝ} {houter : 0 < outer} {rate : ℝ × ℝ} {L₁ L₂ : ℝ}
  {Bcomp : WeylPhaseAmbient × Space → Space →L[ℝ] Space}
  {F : ℝ → AdjointProfiles 3 (2 * Real.pi)}
  {g : ℝ → ℝ → ℝ → Fin 3 → Fin 3 → Space → ℝ}
  (S : GraphJoinFailureSequence δ h₀ c₀ c₁ a outer houter rate L₁ L₂ Bcomp F g)

/-- The lower term of either signed row of the extracted member. -/
@[expose] def bandLower (m : ℕ) (b₁ : ℝ → Fin 3 → Fin 3 → 𝓢(Space, ℂ)) (plus : Bool) (p : FT) : ℂ :=
  graphJoinPhysicalMixedLower (S.metric (S.σ m)) (S.drift (S.σ m)) (S.v (S.σ m))
    (S.rapidPotential (S.σ m)) (S.slowPotential (S.σ m)) (S.k (S.σ m)) δ S.cStar b₁ plus p.1 p.2

/-- The forcing of the extracted member. -/
@[expose] def bandForcing (m : ℕ) (b₁ : ℝ → Fin 3 → Fin 3 → 𝓢(Space, ℂ)) : (FT → ℂ) × (FT → ℂ) :=
  vanishCloseForcing (S.metric (S.σ m)) (S.drift (S.σ m)) (S.v (S.σ m))
    (S.rapidPotential (S.σ m)) (S.slowPotential (S.σ m)) (S.k (S.σ m)) δ S.cStar b₁

/-- The pairing of a test with the forcing of the two signed rows. -/
@[expose] def bandForcingRow (m : ℕ) (b₁ : ℝ → Fin 3 → Fin 3 → 𝓢(Space, ℂ)) (q : Slice) : ℝ :=
  let E := S.bandForcing m b₁
  2 * ((graphJoinMidpointPairing νs q (fun p ↦ highSignPlus (E.1 p) (E.2 p))
      (S.bandMode m true)).re -
    (graphJoinMidpointPairing νs q (fun p ↦ highSignMinus (E.1 p) (E.2 p))
      (S.bandMode m false)).re)

private theorem bandPair_symbol_const_mul (m : ℕ) (c : ℝ) (f : PT → ℝ) :
    S.bandPair m (symbolAmplitude (fun p ↦ ((c * f p : ℝ) : ℂ))) =
      c * S.bandPair m (symbolAmplitude (fun p ↦ (f p : ℂ))) := by
  simp only [bandPair, graphJoinPhysicalPrincipalRow, midpoint_pairing_symbol_const_mul,
    Complex.re_ofReal_mul]
  ring

variable {n : ℕ → ℝ} (hn : Tendsto n atTop atTop) {α : ℝ} (hα : 0 < α)
  (j₀ : ℕ) (w : ℕ → ℝ) (Q : WeylTestAmbient → ℝ)
  {K : Set Space} (hK : IsCompact K)
  (hδ : 0 < δ) (hc₀ : 0 ≤ c₀) {K₀ : ℝ}
  (hF : ∀ h ∈ Ioo (0 : ℝ) h₀, (F h).EnergyBounds δ 0 1 K₀)
  (hb : ∀ m i j, ContDiff ℝ ∞ (S.metric (S.σ m) i j))
  (hbE : ∀ m i j p, p.2 ∉ K → S.metric (S.σ m) i j p = if i = j then 1 else 0)
  {M κ : ℝ} (hM : 0 < M) (hκ : 0 < κ)
  (hbj : ∀ m t i j r, r ≤ 30 → ∀ y,
    ‖iteratedFDeriv ℝ r (fun x ↦ S.metric (S.σ m) i j (t, x)) y‖ ≤ M)
  (hell : ∀ m p (ξ : Space), κ * ‖ξ‖ ^ 2 ≤ ∑ i, ∑ j, S.metric (S.σ m) i j p * (ξ i * ξ j))
  (hQ : ContDiff ℝ ∞ Q) (hQc : HasCompactSupport Q)
  {χ : ℕ → ℝ → ℝ} (hχ : ∀ m, ContDiff ℝ ∞ (χ m)) (hχc : ∀ m, HasCompactSupport (χ m))
  (hχ₀ : ∀ m, tsupport (χ m) ⊆ Ici (0 : ℝ)) (hχ₁ : ∀ m t, |χ m t| ≤ 1)
  {c cs : ℝ} (hc : 0 < c) (hcs : 0 < cs) (hn₁ : ∀ j, 1 ≤ n j)
  (hw : ∀ j, c * Real.exp (-(2 * α * n j)) ≤ w j) (hw₁ : ∀ j ≥ j₀, w j ≤ 1)
  (hhigh : ∀ j ≥ j₀, 1 ≤ n j - 3 * w j) (hgap : ∀ j ≥ j₀, n (j + 1) ≤ 2 * n j)
  (hsep : ∀ j ≥ j₀, cs ≤ n (j + 1) - n j)
  (hB : ∀ m, ContDiff ℝ ∞ (S.drift (S.σ m))) (hBE : ∀ m p, p.2 ∉ K → S.drift (S.σ m) p = 0)

include hK hδ hc₀ hF hb hbE hM hκ hbj hell hQ hQc hχ hχc hχ₀ hχ₁ hc hcs hn₁ hw hw₁ hhigh hgap hsep
  hB hBE

/-- Section 8.9, (8.14): the lower row of the actual band test is the pairing with the material and
damping symbol plus the pairing with the forcing, up to an error tending to zero. The uniform bounds
of the material factor are those of `exists_graph_join_realized_material_rate_amplitude_bounds`;
square integrability of the lower terms is used at each scale only, as in
`exists_graph_join_physical_mixed_lower_budget`. -/
theorem tendsto_bandLowerDefect {D : ℝ}
    (hrate : ∀ m t, ∃ P : WeylAmplitudeBounds
      (graphJoinMaterialRateAmplitude (S.metric (S.σ m)) (S.drift (S.σ m)) t) 0,
        P.C₀ = D ∧ P.C₁ = D ∧ P.C₂ = D)
    (b₁ : ℕ → ℝ → Fin 3 → Fin 3 → 𝓢(Space, ℂ))
    (hL : ∀ᶠ m in atTop, ∀ plus, Measurable (S.bandLower m (b₁ m) plus) ∧
      MemLp (S.bandLower m (b₁ m) plus) 2 MFT) :
    Tendsto (fun m ↦
      graphJoinPhysicalLowerRow (S.metric (S.σ m)) (S.drift (S.σ m)) (S.v (S.σ m))
        (S.rapidPotential (S.σ m)) (S.slowPotential (S.σ m)) (S.k (S.σ m)) δ S.cStar (b₁ m)
        (S.bandAmplitude hn hα j₀ w Q m (χ m)) -
      S.bandPair m (S.bandDampingAmplitude hn hα j₀ w Q m (χ m)) -
      S.bandForcingRow m (b₁ m) (S.bandAmplitude hn hα j₀ w Q m (χ m))) atTop (𝓝 0) := by
  obtain ⟨K', hK', hKK, hQK, y₀, hy₀⟩ := exists_band_exterior Q hK hQc
  obtain ⟨C, hC, hj⟩ := S.exists_cutBandTest_jets hn hα j₀ w Q hδ hb hM hκ hbj hell hQ hQc hχ hχc
    hχ₀ hχ₁ hc hcs hn₁ hw hw₁ hhigh hgap hsep
  have hs := S.cutBandTest_smooth hn hα j₀ w Q hδ hb hκ hell hQ hQc hχ hχc hχ₀ hc hw hw₁ hgap
  have hbE' : ∀ m i j p, p.2 ∉ K' → S.metric (S.σ m) i j p = if i = j then 1 else 0 :=
    fun m i j p hp ↦ hbE m i j p fun h ↦ hp (hKK h)
  have hmode (plus : Bool) := S.bandMode_free_of_metric hK' hy₀ hδ hc₀ hF hb hbE' hM hκ hbj hell plus
  obtain ⟨A₀, hA₀, hAW⟩ := exists_graph_join_metric_angular_amplitude_bounds
    (fun (a : ℕ × ℝ) i j x ↦ S.metric (S.σ a.1) i j (a.2, x)) hK' hy₀ hM hκ
    (fun a i j ↦ (hb a.1 i j).comp (contDiff_const.prodMk contDiff_id))
    (fun a i j y hy ↦ hbE' a.1 i j (a.2, y) hy) (fun a ↦ hbj a.1 a.2)
    (fun a y ξ ↦ hell a.1 (a.2, y) ξ) false
  obtain ⟨hXm, hXf⟩ := S.bandDisplacement_measurable_and_free_of_bounded_frequencies hA₀
    (fun m i j ↦ (hb m i j).continuous.measurable) (fun m t z ξ ↦ by
      obtain ⟨W, h₀, -, -⟩ := hAW (m, t)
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
  let f := S.cutBandTest hn hα j₀ w Q χ
  have hprod (plus : Bool) := tendsto_symbol_product (R := Rt) (f := f) (u := S.bandDisplacement)
    (v := fun m ↦ S.bandMode m plus) hK' hy₀ hRt (fun m ↦ (hs m).1) (fun m ↦ (hs m).2)
    (fun m t y ξ hy ↦ S.cutBandTest_eq_zero hn hα j₀ w Q m t y ξ fun h ↦ hy (hQK h))
    (by norm_num : (0 : ℝ) ≤ 1 / 50) le_rfl (by norm_num) hC hj hP
    (fun m t ↦ ⟨(hPD m t).1.le, (hPD m t).2.1.le, (hPD m t).2.2.le⟩)
    (fun m ↦ measurable_graph_join_material_rate_amplitude _ _ (hb m) (hB m))
    (fun m t y ξ ↦ (graph_join_material_rate_symbol _ _ hK (hb m) (hB m) (hbE m) (hBE m)
      (hnonneg m) t y ξ).2)
    hXm hXf (hmode plus).1 (hmode plus).2.1 (hmode plus).2.2.1
  have hre (plus : Bool) := (Complex.continuous_re.tendsto 0).comp (hprod plus)
  have hlim := (hre true).sub (hre false)
  rw [Complex.zero_re, sub_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [S.eventually_small, hL] with m hk hL
  have he : f m = S.bandRealTest hn hα j₀ w Q m (χ m) := funext fun p ↦ ite_eq_left hk
  let fc (p : PT) : ℂ := (f m p : ℂ)
  have hfs : ContDiff ℝ ∞ (f m) := (hs m).1
  have hfc : HasCompactSupport (f m) := (hs m).2
  let q := symbolAmplitude fc
  let G (p : PT) : ℝ := Rt m p * f m p
  have hGs : ContDiff ℝ ∞ G := (hRt m).mul hfs
  have hGc : HasCompactSupport G := hfc.mul_left
  let g' := symbolAmplitude (fun p ↦ (G p : ℂ))
  have hq : q = S.bandAmplitude hn hα j₀ w Q m (χ m) := by
    change symbolAmplitude (fun p ↦ (f m p : ℂ)) = _
    rw [he]
    rfl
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
  let A := graphJoinPhysicalApplyRow
    (graphJoinMaterialRateAmplitude (S.metric (S.σ m)) (S.drift (S.σ m))) (S.bandDisplacement m)
  have hIA (plus : Bool) :
      Integrable (highPhysicalMidpointKernel id q A (S.bandMode m plus)) (Measure.prod νs MFT) := by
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
    (A := A) S.cStar (hherm (f m))
    (mixedLower_eq (S.metric (S.σ m)) (S.drift (S.σ m)) (S.v (S.σ m)) (S.rapidPotential (S.σ m))
      (S.slowPotential (S.σ m)) (S.k (S.σ m)) δ S.cStar (b₁ m) true)
    (mixedLower_eq (S.metric (S.σ m)) (S.drift (S.σ m)) (S.v (S.σ m)) (S.rapidPotential (S.σ m))
      (S.slowPotential (S.σ m)) (S.k (S.σ m)) δ S.cStar (b₁ m) false)
    (hIq (hZm _) (hZm _) (hZ₂ _) (hZ₂ _)) (hIq (hZm _) (hZm _) (hZ₂ _) (hZ₂ _))
    (hIq (hZm _) (hZm _) (hZ₂ _) (hZ₂ _)) (hIq (hZm _) (hZm _) (hZ₂ _) (hZ₂ _))
    (hIA true) (hIA false)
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
  have hdamp : S.bandPair m (S.bandDampingAmplitude hn hα j₀ w Q m (χ m)) =
      S.bandPair m (symbolAmplitude (fun p ↦ (T p : ℂ))) := by
    congr 1
    unfold bandDampingAmplitude symbolAmplitude
    funext t
    refine congrArg (highSignedShiftAmplitude 0) (funext fun y ↦ funext fun ξ ↦ ?_)
    have hx : f m (t, y, ξ) = χ m t * S.bandTest hn hα j₀ w Q m t y ξ := congrFun he (t, y, ξ)
    simp only [T, hx, bandMaterialRate, Rt]
    congr 1
    ring
  rw [hTN] at hpair
  change S.bandPair m g' = _ + S.bandPair m (symbolAmplitude
    (fun p ↦ ((2 * S.cStar * f m p : ℝ) : ℂ))) at hpair
  rw [hN] at hpair
  rw [hdamp, ← hq]
  have hlow : graphJoinPhysicalLowerRow (S.metric (S.σ m)) (S.drift (S.σ m)) (S.v (S.σ m))
        (S.rapidPotential (S.σ m)) (S.slowPotential (S.σ m)) (S.k (S.σ m)) δ S.cStar (b₁ m) q =
      ((graphJoinMidpointPairing νs q A (S.bandMode m true)).re -
        (graphJoinMidpointPairing νs q A (S.bandMode m false)).re) -
          2 * S.cStar * S.bandPair m q + S.bandForcingRow m (b₁ m) q := hsplit
  have hsum' : (graphJoinMidpointPairing νs g' (S.bandDisplacement m) (S.bandMode m true)).re -
      (graphJoinMidpointPairing νs g' (S.bandDisplacement m) (S.bandMode m false)).re =
        S.bandPair m g' := hsum
  change (graphJoinMidpointPairing νs q A (S.bandMode m true) -
      graphJoinMidpointPairing νs g' (S.bandDisplacement m) (S.bandMode m true)).re -
    (graphJoinMidpointPairing νs q A (S.bandMode m false) -
      graphJoinMidpointPairing νs g' (S.bandDisplacement m) (S.bandMode m false)).re = _
  rw [hlow, Complex.sub_re, Complex.sub_re]
  change S.bandPair m g' = _ + 2 * S.cStar * S.bandPair m q at hpair
  linarith only [hsum', hpair]

/-- Section 8.9, (8.14): when the slab cutoff has zero derivative pairing, as in
`exists_bandSlabCutoff`, the remainder of the band balance tends to zero exactly when the pairing of
the band test with the forcing does. -/
theorem tendsto_bandRemainderRow_iff_forcing
    {M₁ : ℝ} (hM₁ : 0 ≤ M₁) (hBj : ∀ m i t r, r ≤ 12 → ∀ y : Space,
      ‖iteratedFDeriv ℝ r (fun x : Space ↦ S.drift (S.σ m) (t, x) i) y‖ ≤ M₁)
    (hsym : ∀ m p i j, S.metric (S.σ m) i j p = S.metric (S.σ m) j i p)
    (hslab : ∀ m, S.bandPair m (S.bandSlabAmplitude hn hα j₀ w Q m (χ m)) = 0) {D : ℝ}
    (hrate : ∀ m t, ∃ P : WeylAmplitudeBounds
      (graphJoinMaterialRateAmplitude (S.metric (S.σ m)) (S.drift (S.σ m)) t) 0,
        P.C₀ = D ∧ P.C₁ = D ∧ P.C₂ = D)
    (b₁ : ℕ → ℝ → Fin 3 → Fin 3 → 𝓢(Space, ℂ))
    (hL : ∀ᶠ m in atTop, ∀ plus, Measurable (S.bandLower m (b₁ m) plus) ∧
      MemLp (S.bandLower m (b₁ m) plus) 2 MFT) :
    Tendsto (fun m ↦ S.bandRemainderRow hn hα j₀ w Q m (χ m) (b₁ m)) atTop (𝓝 0) ↔
      Tendsto (fun m ↦ S.bandForcingRow m (b₁ m) (S.bandAmplitude hn hα j₀ w Q m (χ m)))
        atTop (𝓝 0) := by
  have h₁ := S.tendsto_bandLowerDefect hn hα j₀ w Q hK hδ hc₀ hF hb hbE hM hκ hbj hell hQ hQc hχ hχc
    hχ₀ hχ₁ hc hcs hn₁ hw hw₁ hhigh hgap hsep hB hBE hrate b₁ hL
  rw [S.tendsto_bandRemainderRow_iff hn hα j₀ w Q hK hδ hc₀ hF hb hbE hM hκ hbj hell hQ hQc hχ hχc
    hχ₀ hχ₁ hc hcs hn₁ hw hw₁ hhigh hgap hsep hB hBE hM₁ hBj hsym hslab b₁]
  constructor <;> intro h
  · have h' := h.sub h₁
    rw [sub_zero] at h'
    exact h'.congr fun m ↦ by ring
  · have h' := h₁.add h
    rw [add_zero] at h'
    exact h'.congr fun m ↦ by ring

end GraphJoinFailureSequence
end NLW
