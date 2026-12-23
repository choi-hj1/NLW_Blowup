module

public import NLW.Acoustic.VanishCloseBasicNullEnergy

import all NLW.Acoustic.VanishCloseBasicNullExpand
import all NLW.Scalar.AdjointLowSpacetime
import all NLW.Acoustic.VanishCloseBasicNullNorms
import NLW.Acoustic.VanishCloseRowsEvolution
import NLW.Scalar.AdjointCarrierCycles
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The transport of the cut test

Lemma 8.8: `D P v = P D v + [D, P] v`, and the commutator has order zero. Its norm is at most a
constant, depending on `δ` and the drift, times `ε` times the gradient norm and the truncated
velocity norm. The transports of the test and of its cut are bounded by the same norms.

* `BasicNullDrift`: a drift with bounded coefficients which vanishes off a compact set.
* `BasicNullPair.norm_transport_sub_le`, `lpNorm_transport_sub_le`: the commutator.
* `BasicNullPair.scalarL2Norm_transport_le`, `lpNorm_saturated_transport_le`: the transports.
-/

public section

noncomputable section

open Function MeasureTheory Metric Set
open scoped ContDiff FourierTransform

namespace NLW

local notation "ST" => ℝ × Space
local notation "CT" => ScalarCoordinates 3
local notation "Fo" => scalarSpatialFourier
local notation "MST" => (Measure.prod (volume : Measure ℝ) (volume : Measure Space))

/-- A smooth drift which vanishes off `K`, with the bound `L` for its components and its half-divergence, and the
bound `A` for their spatial Fourier transforms. -/
structure BasicNullDrift (B : Fin 3 → CT → ℝ) (K : Set Space) (A L : ℝ) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (B i)
  isCompact : IsCompact K
  exterior : ∀ i t, ∀ y ∉ K, B i (scalarSliceMap t y) = 0
  exterior_divergence : ∀ t, ∀ y ∉ K, basicNullDivergence B (scalarSliceMap t y) = 0
  nonneg : 0 ≤ A
  decay : ∀ i t ξ, ‖𝓕 (fun y : Space ↦ ((B i (scalarSliceMap t y) : ℝ) : ℂ)) ξ‖ ≤
    A * japaneseBracket ξ ^ (-12 : ℤ)
  decay_divergence : ∀ t ξ, ‖𝓕 (fun y : Space ↦ ((basicNullDivergence B (scalarSliceMap t y) : ℝ) : ℂ)) ξ‖ ≤
    A * japaneseBracket ξ ^ (-12 : ℤ)
  bound : ∀ i x, |B i x| ≤ L
  bound_divergence : ∀ x, |basicNullDivergence B x| ≤ L

variable {B : Fin 3 → CT → ℝ} {K : Set Space} {A L : ℝ}

/-- The drift part of the transport. -/
@[expose] def basicNullDriftPart (B : Fin 3 → CT → ℝ) (u : CT → ℂ) (x : CT) : ℂ :=
  ∑ i, (B i x : ℂ) * scalarSpatialDeriv i u x + (basicNullDivergence B x : ℂ) * u x

private theorem driftPart_facts (hB : BasicNullDrift B K A L) {u : CT → ℂ} (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) :
    Continuous (basicNullDriftPart B u) ∧ HasCompactSupport (basicNullDriftPart B u) ∧
      (∀ p, Fo (basicNullDriftPart B u) p = ∑ i, Fo (fun x ↦ (B i x : ℂ) * scalarSpatialDeriv i u x) p +
        Fo (fun x ↦ (basicNullDivergence B x : ℂ) * u x) p) ∧
      ∀ p, Fo (scalarTransport B u) p = Fo (scalarTimeDeriv u) p + Fo (basicNullDriftPart B u) p := by
  have hof {a : CT → ℝ} (ha : Continuous a) : Continuous fun x ↦ (a x : ℂ) := Complex.continuous_ofReal.comp ha
  have h₁ (i : Fin 3) : Continuous fun x ↦ (B i x : ℂ) * scalarSpatialDeriv i u x :=
    (hof (hB.smooth i).continuous).mul (basicNull_smooth_spatial hu i).continuous
  have h₁c (i : Fin 3) : HasCompactSupport fun x ↦ (B i x : ℂ) * scalarSpatialDeriv i u x :=
    (basicNull_compact_spatial hc i).mul_left
  have h₂ : Continuous fun x ↦ (basicNullDivergence B x : ℂ) * u x :=
    (hof (contDiff_basicNullDivergence hB.smooth).continuous).mul hu.continuous
  have h₂c : HasCompactSupport fun x ↦ (basicNullDivergence B x : ℂ) * u x := hc.mul_left
  have h₃ : Continuous fun x ↦ ∑ i, (B i x : ℂ) * scalarSpatialDeriv i u x :=
    continuous_finsetSum Finset.univ fun i _ ↦ h₁ i
  have h₃c : HasCompactSupport fun x ↦ ∑ i, (B i x : ℂ) * scalarSpatialDeriv i u x := by
    refine HasCompactSupport.intro (isCompact_iUnion fun i ↦ (h₁c i)) fun x hx ↦ ?_
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_contra h
    exact hx (mem_iUnion.mpr ⟨i, subset_tsupport _ h⟩)
  have hd : Continuous (basicNullDriftPart B u) := h₃.add h₂
  have hdc : HasCompactSupport (basicNullDriftPart B u) := h₃c.add h₂c
  have ht := (basicNull_smooth_time hu).continuous
  have htc := basicNull_compact_time hc
  refine ⟨hd, hdc, fun p ↦ ?_, fun p ↦ ?_⟩
  · have h₄ := congrFun (spatial_fourier_add h₃ h₃c h₂ h₂c) p
    refine h₄.trans ?_
    rw [Pi.add_apply]
    congr 1
    simp only [scalarSpatialFourier, Real.fourier_eq', comp_apply, Finset.smul_sum]
    exact integral_finsetSum _ fun i _ ↦ integrable_spatial_fourier_kernel (h₁ i) (h₁c i) p
  · have h₅ : scalarTransport B u = scalarTimeDeriv u + basicNullDriftPart B u := by
      rw [transport_eq hB.smooth hu]
      funext x
      simp only [Pi.add_apply, basicNullDriftPart, add_assoc]
    rw [h₅]
    exact congrFun (spatial_fourier_add ht htc hd hdc) p

/-- The drift part is bounded by the gradient norm. -/
private theorem scalarL2Norm_driftPart_le (hB : BasicNullDrift B K A L) {u : CT → ℂ} (hu : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) : scalarL2Norm (basicNullDriftPart B u) ≤ 4 * L * adjointBracketNorm u := by
  have hL : 0 ≤ L := (abs_nonneg _).trans (hB.bound 0 0)
  obtain ⟨hd, hdc, hF, -⟩ := driftPart_facts hB hu hc
  let f (p : ST) : ℂ := scalarBracketFrequency p.2 • Fo u p
  have hf₂ : MemLp f 2 MST := by
    rw [← Measure.volume_eq_prod]
    exact (scalarBracketFrequency_plancherel hu hc).1
  have hfn : lpNorm f 2 MST = adjointBracketNorm u := (basicNull_scalarL2Norm_eq hf₂.aestronglyMeasurable).symm
  have hterm {a : CT → ℝ} (ha : Continuous a) (hab : ∀ x, |a x| ≤ L) {w : CT → ℂ} (hw : Continuous w)
      (hwc : HasCompactSupport w) (hwf : ∀ p, ‖Fo w p‖ ≤ ‖f p‖) :
      MemLp (Fo fun x ↦ (a x : ℂ) * w x) 2 MST ∧
        lpNorm (Fo fun x ↦ (a x : ℂ) * w x) 2 MST ≤ L * adjointBracketNorm u := by
    have hac : Continuous fun x ↦ (a x : ℂ) * w x := (Complex.continuous_ofReal.comp ha).mul hw
    obtain ⟨-, -, h₂, hn⟩ := memLp_scalarSpatialFourier_of_continuous hac hwc.mul_left
    obtain ⟨hm, -, -, hn'⟩ := memLp_scalarSpatialFourier_of_continuous hw hwc
    refine ⟨h₂, hn.le.trans ((BasicNullPair.scalarL2Norm_mul_le ha hab hw hwc).trans (mul_le_mul_of_nonneg_left ?_ hL))⟩
    rw [← hn', ← hfn, ← lpNorm_norm hf₂.aestronglyMeasurable]
    exact (basicNull_lpNorm_le hm.aestronglyMeasurable hf₂.norm hwf).2
  have hJ (p : ST) : ‖f p‖ = scalarBracketFrequency p.2 * ‖Fo u p‖ := by
    rw [norm_smul, Real.norm_of_nonneg (zero_le_one.trans (one_le_bracketFrequency p.2))]
  have h₁ (i : Fin 3) := hterm (hB.smooth i).continuous (hB.bound i)
    (basicNull_smooth_spatial hu i).continuous (basicNull_compact_spatial hc i) fun p ↦ by
      rw [hJ, basicNull_fourier_spatialDeriv hu hc, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_mul, abs_of_pos Real.two_pi_pos]
      exact mul_le_mul_of_nonneg_right (coordinate_le_bracketFrequency p.2 i) (norm_nonneg _)
  have h₂ := hterm (contDiff_basicNullDivergence hB.smooth).continuous hB.bound_divergence hu.continuous hc
    fun p ↦ by
      rw [hJ]
      exact le_mul_of_one_le_left (norm_nonneg _) (one_le_bracketFrequency p.2)
  have hn := (memLp_scalarSpatialFourier_of_continuous hd hdc).2.2.2
  rw [← hn, funext hF]
  have h₃ : MemLp (fun p ↦ ∑ i, Fo (fun x ↦ (B i x : ℂ) * scalarSpatialDeriv i u x) p) 2 MST :=
    memLp_finsetSum _ fun i _ ↦ (h₁ i).1
  refine (lpNorm_add_le h₃ (by norm_num)).trans ?_
  have h₄ : lpNorm (fun p ↦ ∑ i, Fo (fun x ↦ (B i x : ℂ) * scalarSpatialDeriv i u x) p) 2 MST ≤
      3 * (L * adjointBracketNorm u) := by
    simp only [Fin.sum_univ_three]
    refine (lpNorm_add_le ((h₁ 0).1.add (h₁ 1).1) (by norm_num)).trans ?_
    refine (add_le_add (lpNorm_add_le (h₁ 0).1 (by norm_num)) le_rfl).trans ?_
    linarith only [(h₁ 0).2, (h₁ 1).2, (h₁ 2).2]
  linarith only [h₄, h₂.2]

namespace BasicNullPair

variable {m : Space → ℂ} {ε h δ : ℝ} {v v' : CT → ℂ}

/-- The transport of the cut test is bounded by its large-shift norm. -/
theorem scalarL2Norm_transport_le (S : BasicNullPair m ε h δ v v') (hB : BasicNullDrift B K A L) :
    scalarL2Norm (scalarTransport B v') ≤ (1 + 4 * L) * adjointLargeNorm (carrierScale h δ) v' := by
  have hL : 0 ≤ L := (abs_nonneg _).trans (hB.bound 0 0)
  obtain ⟨hd, hdc, -, hF⟩ := driftPart_facts hB S.smooth' S.compact'
  have ht := (basicNull_smooth_time S.smooth').continuous
  have htc := basicNull_compact_time S.compact'
  obtain ⟨-, -, ht₂, htn⟩ := memLp_scalarSpatialFourier_of_continuous ht htc
  obtain ⟨-, -, hd₂, hdn⟩ := memLp_scalarSpatialFourier_of_continuous hd hdc
  have he : scalarTransport B v' = fun x ↦ scalarTimeDeriv v' x + basicNullDriftPart B v' x := by
    rw [transport_eq hB.smooth S.smooth']
    funext x
    simp only [basicNullDriftPart, add_assoc]
  have hn : scalarL2Norm (scalarTransport B v') = lpNorm (Fo (scalarTransport B v')) 2 MST := by
    refine (memLp_scalarSpatialFourier_of_continuous ?_ ?_).2.2.2.symm
    · rw [he]
      exact ht.add hd
    · rw [he]
      exact htc.add hdc
  rw [hn, funext hF]
  refine (lpNorm_add_le ht₂ (by norm_num)).trans ?_
  rw [htn, hdn]
  have h₁ := scalarL2Norm_driftPart_le hB S.smooth' S.compact'
  have h₂ : 0 ≤ adjointBracketNorm v' := Real.sqrt_nonneg _
  have h₃ : 0 ≤ scalarL2Norm (scalarTimeDeriv v') := Real.sqrt_nonneg _
  have h₄ : 0 ≤ adjointInverseScaleNorm (carrierScale h δ) v' := Real.sqrt_nonneg _
  have h₅ : 0 ≤ L * scalarL2Norm (scalarTimeDeriv v') := mul_nonneg hL h₃
  have h₆ : 0 ≤ L * adjointInverseScaleNorm (carrierScale h δ) v' := mul_nonneg hL h₄
  unfold adjointLargeNorm
  linarith only [h₁, h₂, h₃, h₄, h₅, h₆]

/-- The truncated transport of the test. -/
theorem lpNorm_saturated_transport_le (S : BasicNullPair m ε h δ v v') (hB : BasicNullDrift B K A L) :
    MemLp (fun p : ST ↦ min 1 (carrierScale h δ p.1 * scalarBracketFrequency p.2) •
        Fo (scalarTransport B v) p) 2 MST ∧
      lpNorm (fun p : ST ↦ min 1 (carrierScale h δ p.1 * scalarBracketFrequency p.2) •
        Fo (scalarTransport B v) p) 2 MST ≤ (1 + 4 * L) * basicNullEnergy h δ v := by
  have hL : 0 ≤ L := (abs_nonneg _).trans (hB.bound 0 0)
  have hHc : Continuous (carrierScale h δ) := by unfold carrierScale; fun_prop
  obtain ⟨hd, hdc, -, hF⟩ := driftPart_facts hB S.smooth S.compact
  obtain ⟨htm, -, -, -⟩ := memLp_scalarSpatialFourier_of_continuous (basicNull_smooth_time S.smooth).continuous
    (basicNull_compact_time S.compact)
  obtain ⟨hdm, -, hd₂, hdn⟩ := memLp_scalarSpatialFourier_of_continuous hd hdc
  obtain ⟨hQ₂, hQn⟩ := memLp_basicNullDensity hHc (fun s ↦ (S.carrier_pos s).le) S.smooth S.compact
  have hJm : Measurable fun p : ST ↦ min 1 (carrierScale h δ p.1 * scalarBracketFrequency p.2) := by
    unfold scalarBracketFrequency carrierScale
    fun_prop
  have hmeas : Measurable fun p : ST ↦ min 1 (carrierScale h δ p.1 * scalarBracketFrequency p.2) •
      Fo (scalarTransport B v) p := by
    simp only [hF]
    exact hJm.smul (htm.add hdm)
  have hdom (p : ST) : ‖min 1 (carrierScale h δ p.1 * scalarBracketFrequency p.2) • Fo (scalarTransport B v) p‖ ≤
      basicNullDensity (carrierScale h δ) v p + ‖Fo (basicNullDriftPart B v) p‖ := by
    have hH := S.carrier_pos p.1
    have hJ := one_le_bracketFrequency p.2
    have h₀ : 0 ≤ min 1 (carrierScale h δ p.1 * scalarBracketFrequency p.2) := by positivity
    rw [hF, smul_add]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_of_nonneg h₀]
      exact le_add_of_nonneg_left (by positivity)
    · rw [norm_smul, Real.norm_of_nonneg h₀]
      exact mul_le_of_le_one_left (norm_nonneg _) (min_le_left _ _)
  obtain ⟨h₁, h₂⟩ := basicNull_lpNorm_le hmeas.aestronglyMeasurable (hQ₂.add hd₂.norm) hdom
  refine ⟨h₁, h₂.trans ((lpNorm_add_le hQ₂ (by norm_num)).trans ?_)⟩
  rw [lpNorm_norm hd₂.aestronglyMeasurable, hdn]
  have h₃ := scalarL2Norm_driftPart_le hB S.smooth S.compact
  have h₄ : 0 ≤ adjointTruncatedTimeNorm (carrierScale h δ) v := Real.sqrt_nonneg _
  have h₅ := mul_nonneg hL h₄
  unfold basicNullEnergy
  linarith only [hQn, h₃, h₅]

/-- The commutator of the transport and the cutoff. -/
theorem norm_transport_sub_le (S : BasicNullPair m ε h δ v v') (hB : BasicNullDrift B K A L) (t : ℝ) (ξ : Space) :
    ‖Fo (scalarTransport B v') (t, ξ) - m (carrierScale h δ t • ξ) * Fo (scalarTransport B v) (t, ξ)‖ ≤
      (8 + δ) * (1 + 12 * A) * (ε * (basicNullDensity (carrierScale h δ) v (t, ξ) +
        basicNullConvolution (basicNullDensity (carrierScale h δ) v) (t, ξ))) := by
  have hδ := S.damping
  have hε := S.const_nonneg
  have hA := hB.nonneg
  have hH (s : ℝ) : 0 < carrierScale h δ s := S.carrier_pos s
  have hHc : Continuous (carrierScale h δ) := by unfold carrierScale; fun_prop
  let Q := basicNullDensity (carrierScale h δ) v
  have hQ₀ : ∀ p, 0 ≤ Q p := S.density_nonneg
  let q := Q (t, ξ)
  let z := basicNullConvolution Q (t, ξ)
  have hq : 0 ≤ q := hQ₀ _
  have hz : 0 ≤ z := integral_nonneg fun ζ ↦ mul_nonneg (zpow_nonneg (japaneseBracket_pos ζ).le _) (hQ₀ _)
  let μ := m (carrierScale h δ t • ξ)
  obtain ⟨-, -, hF₁, hF₂⟩ := driftPart_facts hB S.smooth S.compact
  obtain ⟨-, -, hF₁', hF₂'⟩ := driftPart_facts hB S.smooth' S.compact'
  have hint := integrable_basicNullConvolution hHc (fun s ↦ (hH s).le) S.smooth S.compact
  have h₀ := (S.word_time).near t ξ
  have h₁ (i : Fin 3) := (S.word_spatial i).norm_coefficient_sub_le S.symbol hε (by positivity) hH hQ₀ hint
    (hB.smooth i) hB.isCompact (hB.exterior i) hA (hB.decay i) t ξ
  have h₂ := S.word_self.norm_coefficient_sub_le S.symbol hε (by positivity) hH hQ₀ hint
    (contDiff_basicNullDivergence hB.smooth) hB.isCompact hB.exterior_divergence hA hB.decay_divergence t ξ
  have he : Fo (scalarTransport B v') (t, ξ) - μ * Fo (scalarTransport B v) (t, ξ) =
      (Fo (scalarTimeDeriv v') (t, ξ) - μ * Fo (scalarTimeDeriv v) (t, ξ)) +
        (∑ i, (Fo (fun x ↦ (B i x : ℂ) * scalarSpatialDeriv i v' x) (t, ξ) -
          μ * Fo (fun x ↦ (B i x : ℂ) * scalarSpatialDeriv i v x) (t, ξ)) +
        (Fo (fun x ↦ (basicNullDivergence B x : ℂ) * v' x) (t, ξ) -
          μ * Fo (fun x ↦ (basicNullDivergence B x : ℂ) * v x) (t, ξ))) := by
    rw [hF₂, hF₂', hF₁, hF₁', Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [he]
  have h₃ : ‖∑ i, (Fo (fun x ↦ (B i x : ℂ) * scalarSpatialDeriv i v' x) (t, ξ) -
      μ * Fo (fun x ↦ (B i x : ℂ) * scalarSpatialDeriv i v x) (t, ξ))‖ ≤ 3 * (3 * (A * (8 + δ)) * (ε * z)) :=
    (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ h₁ i).trans_eq (by simp [z, Q]))
  refine (norm_add_le _ _).trans ((add_le_add h₀ ((norm_add_le _ _).trans (add_le_add h₃ h₂))).trans ?_)
  change (8 + δ) * (ε * q) + (3 * (3 * (A * (8 + δ)) * (ε * z)) + 3 * (A * (8 + δ)) * (ε * z)) ≤
    (8 + δ) * (1 + 12 * A) * (ε * (q + z))
  have h₄ : 0 ≤ A * (8 + δ) * (ε * q) := by positivity
  have h₅ : 0 ≤ (8 + δ) * (ε * z) := by positivity
  linarith only [h₄, h₅]

/-- The `L²` norm of the commutator of the transport and the cutoff. -/
theorem lpNorm_transport_sub_le (S : BasicNullPair m ε h δ v v') (hB : BasicNullDrift B K A L) :
    MemLp (fun p : ST ↦ Fo (scalarTransport B v') p - m (carrierScale h δ p.1 • p.2) * Fo (scalarTransport B v) p)
        2 MST ∧
      lpNorm (fun p : ST ↦ Fo (scalarTransport B v') p -
        m (carrierScale h δ p.1 • p.2) * Fo (scalarTransport B v) p) 2 MST ≤
          (8 + δ) * (1 + 12 * A) * (ε * ((1 + basicNullMass) * basicNullEnergy h δ v)) := by
  have hδ := S.damping
  have hε := S.const_nonneg
  have hA := hB.nonneg
  have hHc : Continuous (carrierScale h δ) := by unfold carrierScale; fun_prop
  have hH₀ (s : ℝ) : 0 ≤ carrierScale h δ s := (S.carrier_pos s).le
  obtain ⟨hQ₂, hQn⟩ := memLp_basicNullDensity hHc hH₀ S.smooth S.compact
  obtain ⟨hq₂, hqn⟩ := memLp_basicNullConvolution hHc hH₀ S.smooth S.compact
  have hm {u : CT → ℂ} (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) : Measurable (Fo (scalarTransport B u)) := by
    obtain ⟨hd, hdc, -, hF⟩ := driftPart_facts hB hu hc
    rw [funext hF]
    exact (memLp_scalarSpatialFourier_of_continuous (basicNull_smooth_time hu).continuous
      (basicNull_compact_time hc)).1.add (memLp_scalarSpatialFourier_of_continuous hd hdc).1
  have hmm : Measurable fun p : ST ↦ m (carrierScale h δ p.1 • p.2) :=
    (S.symbol.smooth.continuous.comp ((hHc.comp continuous_fst).smul continuous_snd)).measurable
  have hC : 0 ≤ (8 + δ) * (1 + 12 * A) * ε := by positivity
  obtain ⟨h₁, h₂⟩ := basicNull_lpNorm_le ((hm S.smooth' S.compact').sub
    (hmm.mul (hm S.smooth S.compact))).aestronglyMeasurable
      ((hQ₂.add hq₂).const_mul ((8 + δ) * (1 + 12 * A) * ε)) fun p ↦
        (S.norm_transport_sub_le hB p.1 p.2).trans_eq (by rw [← mul_assoc]; rfl)
  refine ⟨h₁, h₂.trans ?_⟩
  rw [basicNull_lpNorm_const_mul hC]
  refine (mul_le_mul_of_nonneg_left ((lpNorm_add_le hQ₂ (by norm_num)).trans (add_le_add hQn hqn)) hC).trans_eq ?_
  unfold basicNullEnergy
  ring

end BasicNullPair

end NLW
