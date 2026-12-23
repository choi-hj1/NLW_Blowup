module

public import NLW.Acoustic.VanishCloseLowCopyLaw
public import NLW.Acoustic.VanishCloseLowCopyWindow

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The two low copies for the frozen ray field

(8.17), Lemma 8.11. The limits of the two low fields are kept with the fast angle. The magnitude
slot is the graph length of `ξ`, so the frozen frequency is `2 π` times the slot.

* `VanishCloseLowFast`: the fast-angle limits. Its fields are the limits of the time integrations
  against harmonics, of the reconstruction of the position component, and of the evolution of
  `|Y_±|²` with the full lower matrix of the low system. The laws of the slow marginals are not
  fields.
* `exists_vanishCloseLowFast_laws`: the mass identity and the two transport laws of the slow
  marginals, with the actual Bloch phase, up to and including zero magnitude.
-/

public section

noncomputable section

open Function MeasureTheory Metric Set
open scoped ComplexConjugate ContDiff InnerProductSpace Topology

namespace NLW

local notation "𝕋" => AddCircle (2 * Real.pi)
local notation "Ray" => (Fin 11 → ℝ)

/-- (8.17) in the limit: the squares of `Y₊`, `Y₋`, `Y₊ + Y₋`, `Y₊ - i Y₋` on ray states times the
fast circle, over a box of magnitudes `[0, N]`. The position measure is `ν`. -/
structure VanishCloseLowFast {R : ℝ} (L : GraphJoinPlateauLimitSymbols R) (p : ℕ) {P g : ℝ → ℝ}
    (hP : Continuous P) (hg : Continuous g) (δ c N : ℝ) (ν : Measure Ray) where
  η : Fin 4 → Measure (Ray × 𝕋)
  finite : ∀ j, IsFiniteMeasure (η j)
  mem : ∀ j, ∀ᵐ x ∂η j, x.1 ∈ vanishCloseRayBox R 0 N
  /-- Limits of the time integrations against weighted harmonics. -/
  orthogonal : VanishCloseLowOrthogonal (fun x : Ray ↦ 2 * Real.pi * x 10) η
  /-- The position component is the regular row `(g, k ℓ) R₀` applied to the two low fields. -/
  gram : ∀ f : Ray → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
    tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold} →
    ((∫ x, f x ∂ν : ℝ) : ℂ) =
      (∫ x, (f x.1 : ℂ) * (‖oscillatorLowDisplacementRow p hP hg
        (vanishCloseLowAngle x.2, 2 * Real.pi * x.1 10) 0‖ ^ 2 : ℝ) ∂η 0) +
      (∫ x, (f x.1 : ℂ) * (‖oscillatorLowDisplacementRow p hP hg
        (vanishCloseLowAngle x.2, 2 * Real.pi * x.1 10) 1‖ ^ 2 : ℝ) ∂η 1) +
      (2 * (∑ j, vanishCloseLowCross j * ∫ x, (f x.1 : ℂ) *
        (oscillatorLowDisplacementRow p hP hg (vanishCloseLowAngle x.2, 2 * Real.pi * x.1 10) 0 *
          conj (oscillatorLowDisplacementRow p hP hg
            (vanishCloseLowAngle x.2, 2 * Real.pi * x.1 10) 1)) ∂η j).re : ℝ)
  /-- Evolution of `|Y_s|²`: the Hamilton field of the diagonal generator, and the lower matrix. -/
  evolution : ∀ (s : Bool) (f : Ray → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
    tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold} →
    (∫ x, (fderiv ℝ f x.1 ((L.field δ c x.1 0).1 - (L.field δ c x.1 1).1 -
        (lowSheetSign s * deriv (smallBlochPhase (smallHillPeriodMatrix p hP hg))
          (2 * Real.pi * x.1 10)) • (L.field δ c x.1 0).1) +
        f x.1 * (2 * (vanishCloseLowDrift p hP hg c δ
          (resolvedRayError L.k L.mom L.Ω (logFaceRayToResolved x.1))
          (vanishCloseLowAngle x.2, 2 * Real.pi * x.1 10)
          (vanishCloseLowSlot s) (vanishCloseLowSlot s)).re)) ∂vanishCloseLowSquare η s) +
      2 * (∑ j, vanishCloseLowCross j * ∫ x, (f x.1 : ℂ) *
        vanishCloseLowCrossRate (vanishCloseLowDrift p hP hg c δ
          (resolvedRayError L.k L.mom L.Ω (logFaceRayToResolved x.1))
          (vanishCloseLowAngle x.2, 2 * Real.pi * x.1 10)) s ∂η j).re = 0

/-- Lemma 8.11 for the slow marginals of the two low fields: the position measure is `β'(k) (μ^Y₊ +
μ^Y₋)` below the threshold (`β` is the exponent `ν` of Lemma A.7), and each copy has its own
transport law. The phase is the actual Bloch phase, and the slice `k = 0` is included in both
statements. -/
theorem exists_vanishCloseLowFast_laws :
    ∃ p₀ : ℕ, ∀ {p : ℕ} {P g : ℝ → ℝ}, p₀ ≤ p → Odd p →
      (hP : ∀ θ, HasDerivAt P (g θ) θ) → (hg : ∀ θ, HasDerivAt g (-(P θ ^ p)) θ) →
      0 < P 0 → Function.Even P → Function.Antiperiodic P Real.pi →
      let hPc : Continuous P := continuous_iff_continuousAt.mpr fun θ ↦ (hP θ).continuousAt
      let hgc : Continuous g := continuous_iff_continuousAt.mpr fun θ ↦ (hg θ).continuousAt
      let β := smallBlochPhase (smallHillPeriodMatrix p hPc hgc)
      let k : Ray → ℝ := fun x ↦ 2 * Real.pi * x 10
      ∀ {R : ℝ} {L : GraphJoinPlateauLimitSymbols R} {δ c N : ℝ} {ν : Measure Ray},
        IsFiniteMeasure ν → ∀ F : VanishCloseLowFast L p hPc hgc δ c N ν,
        lowTransportMeasure (lowSheetDiagonal k (vanishCloseLowCopies F.η) true) (deriv β ∘ k) +
          lowTransportMeasure (lowSheetDiagonal k (vanishCloseLowCopies F.η) false) (deriv β ∘ k) =
            ν.restrict {x | 2 * Real.pi * x 10 < classTwoThreshold} ∧
        ∀ (s : Bool) (f : Ray → ℝ), ContDiff ℝ ∞ f → HasCompactSupport f →
          tsupport f ⊆ {x | 2 * Real.pi * x 10 < classTwoThreshold} →
          (∫ x, (vanishCloseTransport (L.field δ c) f x 1 - vanishCloseTransport (L.field δ c) f x 0 +
            lowSheetSign s * deriv β (2 * Real.pi * x 10) * vanishCloseTransport (L.field δ c) f x 0)
              ∂lowSheetDiagonal k (vanishCloseLowCopies F.η) s) = 0 := by
  obtain ⟨n₁, hmass⟩ := exists_vanishCloseLowCopies_mass (E := Ray)
  obtain ⟨n₂, hlaw⟩ := exists_vanishCloseLowCopies_law (E := Ray)
  obtain ⟨n₃, _, _, hband⟩ := exists_small_oscillator_regular_band
  refine ⟨max n₁ (max n₂ n₃), ?_⟩
  intro p P g hp ho hP hg h₀ heven hanti hPc hgc β k R L δ c N ν hν F
  have hp₁ := (le_max_left _ _).trans hp
  have hp₂ := ((le_max_left n₂ n₃).trans (le_max_right _ _)).trans hp
  have hp₃ := ((le_max_right n₂ n₃).trans (le_max_right _ _)).trans hp
  obtain ⟨_, _, _, _, ⟨a, u, ha, hu, hβs, _, _⟩, _⟩ := hband hp₃ ho hP hg h₀.ne' heven hanti
  let K := vanishCloseRayBox R 0 N
  have hK : IsClosed K := (isCompact_vanishCloseRayBox R 0 N).isClosed
  have hk : Continuous k := by fun_prop
  have hk₀ (x : Ray) (hx : x ∈ K) : 0 ≤ k x :=
    mul_nonneg Real.two_pi_pos.le (vanishCloseRayBox_magnitude hx).1
  refine ⟨hmass hp₁ ho hP hg h₀ heven hanti hk F.finite hν
    (fun j ↦ (F.mem j).mono fun x hx ↦ hk₀ _ hx) F.orthogonal F.gram, ?_⟩
  intro s f hf hfc hfs
  have hcont (v : ℝ) : ContinuousOn (fun x ↦ L.field δ c x v) K := fun x hx ↦
    (continuousAt_logFaceRayField_graphJoin L.p₀ L.Ω δ c v L.smooth_metric L.smooth_drift
      (L.metric_pos_box hx)).continuousWithinAt
  let e (x : Ray) : ℝ := resolvedRayError L.k L.mom L.Ω (logFaceRayToResolved x)
  have hz (x : Ray) : (L.field δ c x 0).2 = 0 := logFaceRayField_action_zero L.k L.mom L.Ω δ c x
  have ho₁ (x : Ray) : (L.field δ c x 1).2 = 2 * c + e x :=
    (logFaceRayField_action L.k L.mom L.Ω δ c x 1).trans (mul_one _)
  have he : ContinuousOn e K := by
    refine ((hcont 1).snd.sub (continuousOn_const (c := 2 * c))).congr fun x _ ↦ ?_
    change e x = (L.field δ c x 1).2 - 2 * c
    rw [ho₁, add_sub_cancel_left]
  let S (x : Ray) : ℝ := fderiv ℝ f x ((L.field δ c x 0).1 - (L.field δ c x 1).1 -
    (lowSheetSign s * deriv β (k x)) • (L.field δ c x 0).1)
  have hS₀ (x : Ray) (hx : x ∉ tsupport f) : S x = 0 := by
    have h : fderiv ℝ f x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hx (tsupport_fderiv_subset ℝ h)
    simp only [S, h, zero_apply]
  have hS : ContinuousOn S K := by
    intro x hx
    by_cases hxf : x ∈ tsupport f
    · have hkx : k x ∈ Ioo a u :=
        ⟨ha.trans_le (hk₀ x hx), (show k x < 1 / 8 from hfs hxf).trans hu⟩
      have hd : ContinuousWithinAt (fun y ↦ deriv β (k y)) K x :=
        (ContinuousAt.comp (f := k) ((hβs.continuousOn_deriv_of_isOpen isOpen_Ioo
          (by simp)).continuousAt (isOpen_Ioo.mem_nhds hkx)) hk.continuousAt).continuousWithinAt
      have hf' : ContinuousWithinAt (fderiv ℝ f) K x :=
        (hf.continuous_fderiv (by simp)).continuousWithinAt
      exact hf'.clm_apply (((hcont 0 x hx).fst.sub (hcont 1 x hx).fst).sub
        ((continuousWithinAt_const.mul hd).smul (hcont 0 x hx).fst))
    · refine (ContinuousAt.congr (f := fun _ ↦ (0 : ℝ)) continuousAt_const ?_).continuousWithinAt
      filter_upwards [(isClosed_tsupport f).isOpen_compl.mem_nhds hxf] with y hy
      exact (hS₀ y hy).symm
  have h := hlaw hp₂ ho hP hg h₀ heven hanti c δ hk hK he F.finite F.mem hk₀ F.orthogonal s hf hfc
    hfs hS hS₀ (F.evolution s f hf hfc hfs)
  rw [← neg_eq_zero, ← integral_neg]
  refine Eq.trans ?_ h
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [vanishCloseTransport, hz, ho₁, S, map_sub, map_smul, smul_eq_mul, k]
  ring

end NLW
