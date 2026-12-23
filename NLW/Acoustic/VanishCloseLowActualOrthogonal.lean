module

public import NLW.Acoustic.VanishCloseLowActualSmall
public import NLW.Acoustic.VanishCloseLowActualFinite
public import NLW.Acoustic.VanishCloseLowPreMetricFast
public import NLW.Acoustic.VanishCloseLowPreRadian

import NLW.Oscillator.RegularBand
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The low fast-angle limits of the signed rows in the frozen metric

Step 1 of the proof of Lemma 8.11. The signed rows in the actual metrics give the orthogonality of
the two low fields in the frozen metric, which has only eight derivatives. With the gram and
evolution pairings they give the fast-angle limits.

* `vanishCloseLowPrelimit_orthogonal_of_actual_rows`: the two orthogonality groups.
* `exists_nonempty_vanishCloseLowFast_of_actual_rows`: the fast-angle limits.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ComplexConjugate ContDiff FourierTransform InnerProductSpace SchwartzMap Topology

namespace NLW

local notation "Ray" => (Fin 11 → ℝ)
local notation "FT" => ℝ × Space
local notation "MFT" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))
local notation "Metric₃" => (WeylPhaseAmbient × Space → Space →L[ℝ] Space)
local notation "Carrier" o => weylPolynomialTestSet (o + 1) (Metric.closedBall (0 : Space) 1)

variable {outer c D δ E : ℝ} {ho : 0 < outer} {B : Metric₃} {phase : ℕ → ℝ → WeylPhaseAmbient}
  {H : ℕ → ℝ → ℝ} {θ : ℕ → ℝ → Circle} {A : ℕ → ℝ → Space → Space →L[ℝ] Space} {ζ : ℝ → ℝ}
  {G : Bool → ℕ → ℝ → Space → Space → ℂ} {y L : Bool → ℕ → FT → ℂ} {R : ℕ → ℝ}

/-- Step 1 of the proof of Lemma 8.11: the diagonal pairings of the two signed fields average the
fast angle, and their cross pairings vanish. The rows hold in the actual smooth metrics, which
converge in eight jets to the frozen metric `B`; `B` has eight derivatives and is constant outside a
ball, and `ζ` is a smooth function with the bounds of the divided Bloch phase on the low window. -/
theorem vanishCloseLowPrelimit_orthogonal_of_actual_rows {B₀ : Space →L[ℝ] Space} {Rb : ℝ}
    (hc : 0 < c) (hE : 0 ≤ E) (hB : ContDiff ℝ 8 B) (hExt : ∀ p y, Rb ≤ ‖y‖ → B (p, y) = B₀)
    (hEll : ∀ p ∈ weylPhaseTorus, ∀ y v, 2 * c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ)
    (hS : VanishCloseLowScales δ phase H θ) (hA : VanishCloseLowActualMetric outer c D B phase A)
    (hζ : ContDiff ℝ ∞ ζ) (hζ₁ : ∀ κ ∈ Icc (0 : ℝ) (1 / 8), 0 < ζ κ ∧ |2 * (κ * ζ κ)| < 1 / 2)
    (Q : VanishCloseLowActualRows ho c B phase H θ A ζ G y L E R) {X : ℕ → FT → ℂ} {f : Ray → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (hfs : tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold}) :
    let Y := fun (j : Bool) (k : ℕ) ↦ vanishCloseLowTwoPi (y j k)
    (∀ (s : Bool) (n : ℤ), n ≠ 0 → ∀ z : ℂ,
      VanishCloseLowPrelimit ho B phase H θ X (Y true) (Y false)
        (vanishCloseLowHarmonicReadout (Pi.single (if s then 0 else 1) z) n f) 0) ∧
    ∀ (n : ℤ) (z : ℂ), VanishCloseLowPrelimit ho B phase H θ X (Y true) (Y false)
      (vanishCloseLowHarmonicReadout (z • vanishCloseLowCross) n f) 0 := by
  intro Y
  obtain ⟨B', hB', hEll', hclose⟩ :=
    exists_vanishCloseLow_smooth_metrics hc hB hExt hEll (outer + 1)
  have hEll₁ : ∀ p ∈ weylPhaseTorus, ∀ y v, c * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ := fun p hp y v ↦
    (mul_le_mul_of_nonneg_right (by linarith only [hc] : c ≤ 2 * c) (sq_nonneg _)).trans
      (hEll p hp y v)
  have hYm (j : Bool) (k : ℕ) : Measurable (Y j k) :=
    measurable_vanishCloseLowTwoPi (Q.measurable_field j k)
  have hY₂ (j : Bool) (k : ℕ) : MemLp (Y j k) 2 MFT :=
    (memLp_vanishCloseLowTwoPi ((Q.escape j).1 k)).1
  obtain ⟨M₁, hM₁⟩ := (Q.escape true).2.1
  obtain ⟨M₂, hM₂⟩ := (Q.escape false).2.1
  have hN₁ (k : ℕ) : lpNorm (Y true k) 2 MFT ≤ max M₁ M₂ := by
    rw [(memLp_vanishCloseLowTwoPi ((Q.escape true).1 k)).2]
    exact (hM₁ k).trans (le_max_left _ _)
  have hN₂ (k : ℕ) : lpNorm (Y false k) 2 MFT ≤ max M₁ M₂ := by
    rw [(memLp_vanishCloseLowTwoPi ((Q.escape false).1 k)).2]
    exact (hM₂ k).trans (le_max_right _ _)
  have hθc (k : ℕ) : Continuous (θ k) :=
    Topology.IsInducing.subtypeVal.continuous_iff.mpr (hS.angle_smooth k).continuous
  have hθm (k : ℕ) : Measurable (θ k) := (hθc k).measurable
  have hpm (k : ℕ) := (hS.phase_smooth k).continuous.measurable
  have hHm (k : ℕ) := (hS.scale_smooth k).continuous.measurable
  have hH₀ (k : ℕ) (a : ℝ) := (hS.scale_pos k a).le
  have hall (n : ℤ) (i j : Bool) (hij : n ≠ 0 ∨ i ≠ j) (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
      ∀ᶠ l in atTop, ∀ᶠ k in atTop, ‖z * vanishCloseLowSesquilinear ho (B' l) phase H θ
        (vanishCloseLowTest f) n (Y i) (Y j) k‖ ≤ ε := by
    have hz : 0 < 1 + ‖z‖ := by positivity
    filter_upwards [eventually_norm_vanishCloseLowSesquilinear_le hc hE hB hS hA hζ hζ₁ Q hB' hEll'
      hclose (α := (((Real.sqrt (((2 * Real.pi) ^ (3 : ℕ))⁻¹))⁻¹ : ℝ) : ℂ)) hYm hY₂
      (fun j k ↦ .of_forall fun x ↦ Complex.real_smul) hf hfc hfs n i j hij
      (div_pos hε hz)] with l hl
    filter_upwards [hl] with k hk
    rw [norm_mul]
    refine (mul_le_mul (le_add_of_nonneg_left zero_le_one) hk (norm_nonneg _) hz.le).trans_eq ?_
    exact mul_div_cancel₀ _ hz.ne'
  have hre {a b : ℂ} {ε : ℝ} (ha : ‖a‖ ≤ ε) (hb : ‖b‖ ≤ ε) :
      |1 / 2 * a.re + 1 / 2 * b.re| ≤ ε := by
    have h₁ := abs_le.1 ((Complex.abs_re_le_norm a).trans ha)
    have h₂ := abs_le.1 ((Complex.abs_re_le_norm b).trans hb)
    exact abs_le.2 ⟨by linarith only [h₁.1, h₂.1], by linarith only [h₁.2, h₂.2]⟩
  have hlimit (w : Fin 4 → ℂ) (n : ℤ) := vanishCloseLowPrelimit_harmonic_of_smooth (ho := ho)
    (X := X) hc hB hEll₁ hB' hEll' hclose hθm hpm hS.phase_mem hHm hH₀ (hYm true) (hYm false)
    (hY₂ true) (hY₂ false) hN₁ hN₂ w n hf hfs
  refine ⟨fun s n hn z ↦ hlimit _ n fun ε hε ↦ ?_, fun n z ↦ hlimit _ n fun ε hε ↦ ?_⟩
  · filter_upwards [hall n s s (.inl hn) z hε, hall (-n) s s (.inl (neg_ne_zero.mpr hn)) (conj z) hε]
      with l h₁ h₂
    filter_upwards [h₁, h₂] with k hk₁ hk₂
    have hs : (if s then Y true else Y false) = Y s := by cases s <;> rfl
    rw [sum_vanishCloseLowFastPairing_diagonal s n z hc (hEll' l) (hB' l) hθm hpm hS.phase_mem hHm
      hH₀ (by rw [hs]; exact hYm s) (by rw [hs]; exact hY₂ s) hf k, hs]
    have hhalf (Z : ℂ) : (1 / 2 * Z).re = 1 / 2 * Z.re := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
    rw [Complex.add_re, hhalf, hhalf]
    exact hre hk₁ hk₂
  · filter_upwards [hall n true false (.inr (by decide)) z hε,
      hall (-n) false true (.inr (by decide)) (conj z) hε] with l h₁ h₂
    filter_upwards [h₁, h₂] with k hk₁ hk₂
    rw [sum_vanishCloseLowFastPairing_cross n z hc (hEll' l) (hB' l) hθm hpm hS.phase_mem hHm
      hH₀ (hYm true) (hYm false) (hY₂ true) (hY₂ false) hf k]
    exact hre hk₁ hk₂

/-- (8.17) and step 1 of the proof of Lemma 8.11, for the field `low` of
`GraphJoinPlateauLowCopyFaceData`. For exponents above a numerical bound the fast-angle limits of
the two low fields exist in the frozen metric with eight derivatives, if the fields satisfy the
signed rows in the actual metrics with the divided Bloch phase on the low window. The localization
of the fields, the slow pairings of the position field, and the pairings of the readouts of `gram`
and `evolution` are assumed. -/
theorem exists_nonempty_vanishCloseLowFast_of_actual_rows :
    ∃ p₀ : ℕ, ∀ {p : ℕ} {P g : ℝ → ℝ}, p₀ ≤ p → Odd p →
      (hP : ∀ θ, HasDerivAt P (g θ) θ) → (hg : ∀ θ, HasDerivAt g (-(P θ ^ p)) θ) →
      0 < P 0 → Function.Even P → Function.Antiperiodic P Real.pi →
      let hPc : Continuous P := continuous_iff_continuousAt.mpr fun θ ↦ (hP θ).continuousAt
      let hgc : Continuous g := continuous_iff_continuousAt.mpr fun θ ↦ (hg θ).continuousAt
      let b := smallBlochPhaseDivided (smallHillPeriodMatrix p hPc hgc)
      ∀ {outer : ℝ} {ho : 0 < outer} {B Bc : Metric₃} {B₀ : Space →L[ℝ] Space}
        {phase : ℕ → ℝ → WeylPhaseAmbient} {h : ℕ → ℝ} {θ : ℕ → ℝ → Circle}
        {A : ℕ → ℝ → Space → Space →L[ℝ] Space} {ζ : ℝ → ℝ}
        {G : Bool → ℕ → ℝ → Space → Space → ℂ} {y F : Bool → ℕ → FT → ℂ} {X : ℕ → FT → ℂ}
        {position : Measure (Carrier outer)} (L : GraphJoinPlateauLimitSymbols outer)
        (δ c N : ℝ) {Rb κ κ' D E : ℝ} {R : ℕ → ℝ},
        classTwoThreshold ≤ 2 * Real.pi * N → IsFiniteMeasure position →
        0 < κ → ContDiff ℝ 8 B → (∀ p y, Rb ≤ ‖y‖ → B (p, y) = B₀) →
        (∀ p ∈ weylPhaseTorus, ∀ y v, 2 * κ * ‖v‖ ^ 2 ≤ ⟪v, B (p, y) v⟫_ℝ) →
        0 < κ' → ContDiff ℝ ∞ Bc →
        (∀ p ∈ weylPhaseTorus, ∀ y v, κ' * ‖v‖ ^ 2 ≤ ⟪v, Bc (p, y) v⟫_ℝ) →
        (∀ k, 0 < h k) → Tendsto h atTop (𝓝 0) → 0 ≤ δ → 0 ≤ E →
        let H := fun k ↦ carrierScale (h k) δ
        VanishCloseLowScales δ phase H θ → VanishCloseLowActualMetric outer κ D B phase A →
        ContDiff ℝ ∞ ζ → (∀ x ∈ Icc (0 : ℝ) (1 / 8), ζ x = b x) →
        VanishCloseLowActualRows ho κ B phase H θ A ζ G y F E R →
        (∀ k, Measurable (X k)) → (∀ k t, t < 0 → ∀ ξ, X k (t, ξ) = 0) →
        free_of_bounded_frequencies MFT X →
        let Y := fun (j : Bool) (k : ℕ) ↦ vanishCloseLowTwoPi (y j k)
        (∀ j, ∀ χ : 𝓢(Space, ℂ), (∀ x ∈ Metric.ball (0 : Space) outer, χ x = 1) →
          Tendsto (fun k ↦ lpNorm (timeWeylShiftIntegral volume
            (fun w : ℝ × Space × Space ↦ 𝓕 (χ : Space → ℂ) w.2.1) (Y j k) - Y j k) 2 MFT)
              atTop (𝓝 0)) →
        (∀ q : WeylTestAmbient → ℝ, ContDiff ℝ ∞ q →
          Tendsto (vanishCloseLowSlowPairing ho Bc phase H X q) atTop
            (𝓝 (∫ x : Carrier outer, q x ∂position))) →
        (∀ f : Ray → ℝ, ContDiff ℝ ∞ f →
          HasCompactSupport f → tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold} →
          VanishCloseLowPrelimit ho B phase H θ X (Y true) (Y false)
            (vanishCloseLowGramReadout p hPc hgc f) f) →
        (∀ (s : Bool) (f : Ray → ℝ), ContDiff ℝ ∞ f →
          HasCompactSupport f → tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold} →
          VanishCloseLowPrelimit ho B phase H θ X (Y true) (Y false)
            (vanishCloseLowEvolutionReadout L p hPc hgc δ c s f) 0) →
        ∃ (μ : Fin 4 → Measure (Carrier outer))
          (F : VanishCloseGapFastExtraction ho B phase H θ (Y true) (Y false) μ)
          (D : VanishCloseLowFast L p hPc hgc δ c N
            (vanishCloseFiniteMeasure outer (position.map (lowPreCarrierMap B Bc)) fun _ ↦ 1)),
          ∀ j, D.η j = vanishCloseLowLimitMeasure N (F.ν j) := by
  obtain ⟨p₁, _, _, hband⟩ := exists_small_oscillator_regular_band
  obtain ⟨p₂, hfast⟩ := exists_nonempty_vanishCloseLowFast_of_forward_metric
  refine ⟨max p₁ p₂, ?_⟩
  intro p P g hp hodd hP hg h₀ heven hanti hPc hgc b outer ho B Bc B₀ phase h θ A ζ G y F X position
    L δ c N Rb κ κ' D E R hN hfin hκ hB hExt hEll hκ' hBc hEllc hh hh₀ hδ hE H hS hA hζ hζb Q hXm
    hX₀ hXe Y hloc hpos hgram hevol
  obtain ⟨_, _, _, hβ, ⟨l, r, hl, hr, _, _, hbb⟩, _⟩ :=
    hband ((le_max_left _ _).trans hp) hodd hP hg h₀.ne' heven hanti
  have hζ₁ : ∀ x ∈ Icc (0 : ℝ) (1 / 8), 0 < ζ x ∧ |2 * (x * ζ x)| < 1 / 2 := fun x hx ↦ by
    have hx' : x ∈ Ioo l r := ⟨hl.trans_le hx.1, hx.2.trans_lt hr⟩
    rw [hζb x hx]
    refine ⟨(by norm_num : (0 : ℝ) < 3 / 4).trans (hbb x hx').2.2.1, ?_⟩
    have h := (hbb x hx').1
    rwa [hβ x] at h
  have horth {f : Ray → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
      (hfs : tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold}) :=
    vanishCloseLowPrelimit_orthogonal_of_actual_rows (X := X) hκ hE hB hExt hEll hS hA hζ hζ₁ Q hf
      hfc hfs
  have hθc (k : ℕ) : Continuous (θ k) :=
    Topology.IsInducing.subtypeVal.continuous_iff.mpr (hS.angle_smooth k).continuous
  have hθm (k : ℕ) : Measurable (θ k) := (hθc k).measurable
  exact hfast ((le_max_right _ _).trans hp) hodd hP hg h₀ heven hanti L δ c N hN hfin
    (by positivity : 0 < 2 * κ) hB hExt hEll hκ' hBc hEllc
    (fun k ↦ (hS.phase_smooth k).continuous.measurable) hS.phase_mem hh hh₀ hδ hθm hXm
    (fun k ↦ measurable_vanishCloseLowTwoPi (Q.measurable_field true k))
    (fun k ↦ measurable_vanishCloseLowTwoPi (Q.measurable_field false k)) hX₀
    (fun k t ht ξ ↦ (congrArg (_ • ·) (Q.forward true k t ht _)).trans (smul_zero _))
    (fun k t ht ξ ↦ (congrArg (_ • ·) (Q.forward false k t ht _)).trans (smul_zero _)) hXe
    (free_of_bounded_frequencies_vanishCloseLowTwoPi (Q.escape true))
    (free_of_bounded_frequencies_vanishCloseLowTwoPi (Q.escape false))
    (fun χ hχ ↦ ⟨hloc true χ hχ, hloc false χ hχ⟩) hpos
    (fun s n hn z f hf hfc hfs ↦ (horth hf hfc hfs).1 s n hn z)
    (fun n z f hf hfc hfs ↦ (horth hf hfc hfs).2 n z) hgram hevol

end NLW
