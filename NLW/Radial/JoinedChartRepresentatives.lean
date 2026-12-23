module

public import NLW.Radial.JoinedPacketCoreData

import all NLW.Radial.JoinedPacketCoreData
import all NLW.Radial.JoinedWavePremise

/-! # Smooth chart representatives for the joined packet test

Section 5.3, Lemma 5.5, (5.37), (5.40). For an angular cutoff which is the trace of a smooth ambient
function and whose support projects into a disk strictly inside the chart disk, the physical chart
representative of a smooth field with compact radial support is smooth and compactly supported on
the plane. Hence it is a Schwartz function. For a separated modal field with smooth radial amplitude
vanishing off the shell interval this gives the chart representative of the value field and of a
compactly supported radial primitive, with the primitive relation on the open interval.
-/

public section

open MeasureTheory Set Filter
open scoped ContDiff InnerProductSpace SchwartzMap Topology

namespace NLW

local notation "SW" => 𝓢(Space, ℂ)
local notation "jw" => shellWaveEmbedding

section Planar

variable {S : ℝ}

/-- The chart disk in squared planar coordinates. -/
theorem mem_frameChartDisk_iff_joinedChart (hS : 0 < S) (p : ℝ × ℝ) :
    p ∈ frameChartDisk S ↔ p.1 ^ 2 + p.2 ^ 2 < S ^ 2 := by
  change ‖(!₂[p.1, p.2] : EuclideanSpace ℝ (Fin 2))‖ < S ↔ _
  rw [← frameChart_pair_norm_sq, sq_lt_sq₀ (norm_nonneg _) hS.le]

theorem isOpen_frameChartDisk_joinedChart (hS : 0 < S) : IsOpen (frameChartDisk S) := by
  have h : frameChartDisk S = {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < S ^ 2} :=
    Set.ext fun p => mem_frameChartDisk_iff_joinedChart hS p
  rw [h]
  exact isOpen_lt (by fun_prop) continuous_const

/-- The chart direction is the normalized chart lift. -/
theorem joinedChart_direction_eq (hS : 0 < S) (y : UnitSphere) {p : ℝ × ℝ}
    (hp : p ∈ frameChartDisk S) :
    (frameChartDirection y S p : Space) = S⁻¹ • frameChart y S p :=
  ((inv_smul_eq_iff₀ hS.ne').2 (smul_frameChartDirection hS y hp).symm).symm

theorem joinedChart_frameProjection_direction (hS : 0 < S) (y : UnitSphere) {p : ℝ × ℝ}
    (hp : p ∈ frameChartDisk S) :
    frameProjection y (frameChartDirection y S p : Space) = (S⁻¹ * p.1, S⁻¹ * p.2) := by
  have h := frameProjection_frameChart y S p
  have h1 : sphereFrame y (frameChart y S p) 0 = p.1 := congrArg Prod.fst h
  have h2 : sphereFrame y (frameChart y S p) 1 = p.2 := congrArg Prod.snd h
  rw [joinedChart_direction_eq hS y hp]
  simp only [frameProjection, map_smul, PiLp.smul_apply, smul_eq_mul, h1, h2]

/-- A projection bound on the unit direction bounds the planar chart point. -/
theorem joinedChart_sq_le_of_projection (hS : 0 < S) (y : UnitSphere) {r : ℝ}
    {p : ℝ × ℝ} (hp : p ∈ frameChartDisk S)
    (h : (frameProjection y (frameChartDirection y S p : Space)).1 ^ 2 +
      (frameProjection y (frameChartDirection y S p : Space)).2 ^ 2 ≤ r ^ 2) :
    p.1 ^ 2 + p.2 ^ 2 ≤ (S * r) ^ 2 := by
  rw [joinedChart_frameProjection_direction hS y hp] at h
  have hS2 : 0 < S ^ 2 := by positivity
  have he : p.1 ^ 2 + p.2 ^ 2 = S ^ 2 * ((S⁻¹ * p.1) ^ 2 + (S⁻¹ * p.2) ^ 2) := by
    rw [mul_pow, mul_pow, ← mul_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hS.ne',
      one_pow, one_mul]
  rw [he]
  calc S ^ 2 * ((S⁻¹ * p.1) ^ 2 + (S⁻¹ * p.2) ^ 2) ≤ S ^ 2 * r ^ 2 :=
        mul_le_mul_of_nonneg_left h hS2.le
    _ = (S * r) ^ 2 := (mul_pow S r 2).symm

/-- The chart representative in planar-radial coordinates. -/
@[expose] noncomputable def joinedChartPlanar (S : ℝ) (y : UnitSphere)
    (E : UnitSphere × ℝ → ℂ) : (ℝ × ℝ) × ℝ → ℂ :=
  (frameChartDisk S ×ˢ (univ : Set ℝ)).indicator
    (fun z => (Real.sqrt (frameChartAreaDensity S z.1 : ℝ) : ℂ) *
      E (frameChartDirection y S z.1, z.2))

theorem joinedChartPlanar_eq_zero (hS : 0 < S) (y : UnitSphere) {E : UnitSphere × ℝ → ℂ}
    {r : ℝ} (hsupp : ∀ w t, E (w, t) ≠ 0 →
      (frameProjection y (w : Space)).1 ^ 2 + (frameProjection y (w : Space)).2 ^ 2 ≤ r ^ 2)
    {z : (ℝ × ℝ) × ℝ} (hz : (S * r) ^ 2 < z.1.1 ^ 2 + z.1.2 ^ 2) :
    joinedChartPlanar S y E z = 0 := by
  by_cases hw : z ∈ frameChartDisk S ×ˢ (univ : Set ℝ)
  · rw [joinedChartPlanar, indicator_of_mem hw]
    by_contra hne
    have hE0 : E (frameChartDirection y S z.1, z.2) ≠ 0 := right_ne_zero_of_mul hne
    have := joinedChart_sq_le_of_projection hS y hw.1 (hsupp _ _ hE0)
    linarith
  · rw [joinedChartPlanar, indicator_of_notMem hw]

private theorem contDiffAt_joinedChartPlanar_formula (hS : 0 < S) (y : UnitSphere)
    {Φ : Space × ℝ → ℂ} (hΦ : ContDiff ℝ ∞ Φ) {z : (ℝ × ℝ) × ℝ}
    (hz : z.1 ∈ frameChartDisk S) :
    ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × ℝ =>
      ((Real.sqrt (S / Real.sqrt (S ^ 2 - (z.1.1 ^ 2 + z.1.2 ^ 2))) : ℝ) : ℂ) *
        Φ (S⁻¹ • frameChart y S z.1, z.2)) z := by
  have hσ : ContDiff ℝ ∞ (fun z : (ℝ × ℝ) × ℝ => S ^ 2 - (z.1.1 ^ 2 + z.1.2 ^ 2)) := by
    fun_prop
  have hpos : 0 < S ^ 2 - (z.1.1 ^ 2 + z.1.2 ^ 2) :=
    sub_pos.2 ((mem_frameChartDisk_iff_joinedChart hS _).1 hz)
  have hsq : 0 < Real.sqrt (S ^ 2 - (z.1.1 ^ 2 + z.1.2 ^ 2)) := Real.sqrt_pos.2 hpos
  have h1 := (hσ.contDiffAt (x := z)).sqrt hpos.ne'
  have h2 := (contDiffAt_const (c := S)).div h1 hsq.ne'
  have h3 := h2.sqrt (div_pos hS hsq).ne'
  have h4 : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × ℝ =>
      ((Real.sqrt (S / Real.sqrt (S ^ 2 - (z.1.1 ^ 2 + z.1.2 ^ 2))) : ℝ) : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z h3
  have h5 : ContDiffAt ℝ ∞ (fun z : (ℝ × ℝ) × ℝ => Φ (S⁻¹ • frameChart y S z.1, z.2)) z :=
    hΦ.contDiffAt.comp z ((((contDiffAt_frameChart y hz).comp z contDiffAt_fst).const_smul
      S⁻¹).prodMk contDiffAt_snd)
  exact h4.mul h5

/-- Section 5.3, Lemma 5.5: the planar chart representative is smooth when the cut field is the
trace of a smooth ambient field and its angular support projects into a disk of radius `r < 1`. -/
theorem contDiff_joinedChartPlanar (hS : 0 < S) (y : UnitSphere) {E : UnitSphere × ℝ → ℂ}
    {Φ : Space × ℝ → ℂ} (hΦ : ContDiff ℝ ∞ Φ) (hE : ∀ w t, E (w, t) = Φ ((w : Space), t))
    {r : ℝ} (hr₀ : 0 ≤ r) (hr : r < 1)
    (hsupp : ∀ w t, E (w, t) ≠ 0 →
      (frameProjection y (w : Space)).1 ^ 2 + (frameProjection y (w : Space)).2 ^ 2 ≤ r ^ 2) :
    ContDiff ℝ ∞ (joinedChartPlanar S y E) := by
  have hSr : (S * r) ^ 2 < S ^ 2 :=
    (sq_lt_sq₀ (mul_nonneg hS.le hr₀) hS.le).2 (mul_lt_of_lt_one_right hS hr)
  have hD : IsOpen (frameChartDisk S ×ˢ (univ : Set ℝ)) :=
    (isOpen_frameChartDisk_joinedChart hS).prod isOpen_univ
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : z ∈ frameChartDisk S ×ˢ (univ : Set ℝ)
  · refine (contDiffAt_joinedChartPlanar_formula hS y hΦ hz.1).congr_of_eventuallyEq ?_
    filter_upwards [hD.mem_nhds hz] with w hw
    rw [joinedChartPlanar, indicator_of_mem hw, coe_frameChartAreaDensity hS, hE,
      joinedChart_direction_eq hS y hw.1]
  · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
    have ho : IsOpen {w : (ℝ × ℝ) × ℝ | (S * r) ^ 2 < w.1.1 ^ 2 + w.1.2 ^ 2} :=
      isOpen_lt continuous_const (by fun_prop)
    have hzm : z ∈ {w : (ℝ × ℝ) × ℝ | (S * r) ^ 2 < w.1.1 ^ 2 + w.1.2 ^ 2} := by
      have hn : ¬ (z.1.1 ^ 2 + z.1.2 ^ 2 < S ^ 2) := fun h =>
        hz ⟨(mem_frameChartDisk_iff_joinedChart hS _).2 h, mem_univ _⟩
      show (S * r) ^ 2 < z.1.1 ^ 2 + z.1.2 ^ 2
      linarith [not_lt.1 hn]
    filter_upwards [ho.mem_nhds hzm] with w hw
    exact joinedChartPlanar_eq_zero hS y hsupp hw

/-- Section 5.3, Lemma 5.5: the planar chart representative has compact support when the cut field
has compact radial support. -/
theorem hasCompactSupport_joinedChartPlanar (hS : 0 < S) (y : UnitSphere)
    {E : UnitSphere × ℝ → ℂ} {r : ℝ} (hr₀ : 0 ≤ r) {K : Set ℝ} (hK : IsCompact K)
    (hsupp : ∀ w t, E (w, t) ≠ 0 →
      (frameProjection y (w : Space)).1 ^ 2 + (frameProjection y (w : Space)).2 ^ 2 ≤ r ^ 2 ∧
        t ∈ K) :
    HasCompactSupport (joinedChartPlanar S y E) := by
  have hR : 0 ≤ S * r := mul_nonneg hS.le hr₀
  have hK₁ : IsCompact {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 ≤ (S * r) ^ 2} := by
    refine ((isCompact_Icc (a := -(S * r)) (b := S * r)).prod
      (isCompact_Icc (a := -(S * r)) (b := S * r))).of_isClosed_subset
      (isClosed_le (by fun_prop) continuous_const) ?_
    intro p hp
    have hp' : p.1 ^ 2 + p.2 ^ 2 ≤ (S * r) ^ 2 := hp
    have h1 : |p.1| ≤ S * r :=
      (sq_le_sq₀ (abs_nonneg _) hR).1 (by rw [sq_abs]; linarith [sq_nonneg p.2])
    have h2 : |p.2| ≤ S * r :=
      (sq_le_sq₀ (abs_nonneg _) hR).1 (by rw [sq_abs]; linarith [sq_nonneg p.1])
    exact ⟨abs_le.1 h1, abs_le.1 h2⟩
  refine HasCompactSupport.intro (hK₁.prod hK) ?_
  intro z hz
  by_contra hne
  have hD : z ∈ frameChartDisk S ×ˢ (univ : Set ℝ) := by
    by_contra h
    exact hne (by rw [joinedChartPlanar, indicator_of_notMem h])
  rw [joinedChartPlanar, indicator_of_mem hD] at hne
  obtain ⟨h1, h2⟩ := hsupp _ _ (right_ne_zero_of_mul hne)
  exact hz ⟨joinedChart_sq_le_of_projection hS y hD.1 h1, h2⟩

end Planar

/-- The planar-radial coordinates used by the chart representative. -/
@[expose] noncomputable def joinedChartCoordinates : Space →L[ℝ] (ℝ × ℝ) × ℝ :=
  ((EuclideanSpace.proj (1 : Fin 3)).prod (EuclideanSpace.proj (2 : Fin 3))).prod
    (EuclideanSpace.proj (0 : Fin 3))

theorem joinedChartCoordinates_apply (v : Space) :
    joinedChartCoordinates v = ((v 1, v 2), v 0) := rfl

theorem isClosedEmbedding_joinedChartCoordinates :
    Topology.IsClosedEmbedding joinedChartCoordinates := by
  apply LinearMap.isClosedEmbedding_of_injective
    (f := (joinedChartCoordinates : Space →ₗ[ℝ] (ℝ × ℝ) × ℝ))
  rw [LinearMap.ker_eq_bot']
  intro v hv
  have h0 : v 0 = 0 := congrArg Prod.snd hv
  have h1 : v 1 = 0 := congrArg (fun p : (ℝ × ℝ) × ℝ => p.1.1) hv
  have h2 : v 2 = 0 := congrArg (fun p : (ℝ × ℝ) × ℝ => p.1.2) hv
  apply PiLp.ext
  intro i
  fin_cases i
  · simpa using h0
  · simpa using h1
  · simpa using h2

private theorem joinedPacketChartFunction_eq_planar (S : ℝ) (y : UnitSphere)
    (χ : UnitSphere × ℝ → ℝ) (F : UnitSphere × ℝ → ℂ) :
    joinedPacketChartFunction S y χ F =
      joinedChartPlanar S y (fun z => (χ z : ℂ) * F z) ∘ joinedChartCoordinates := rfl

/-- Section 5.3, Lemma 5.5: a cut field which is the trace of a smooth ambient field, with angular
support projecting strictly inside the chart disk and compact radial support, has a Schwartz chart
representative. -/
theorem exists_schwartz_eq_joinedPacketChartFunction {S : ℝ} (hS : 0 < S) (y : UnitSphere)
    (χ : UnitSphere × ℝ → ℝ) (F : UnitSphere × ℝ → ℂ)
    {Φ : Space × ℝ → ℂ} (hΦ : ContDiff ℝ ∞ Φ)
    (hE : ∀ w t, (χ (w, t) : ℂ) * F (w, t) = Φ ((w : Space), t))
    {r : ℝ} (hr₀ : 0 ≤ r) (hr : r < 1) {K : Set ℝ} (hK : IsCompact K)
    (hsupp : ∀ w t, (χ (w, t) : ℂ) * F (w, t) ≠ 0 →
      (frameProjection y (w : Space)).1 ^ 2 + (frameProjection y (w : Space)).2 ^ 2 ≤ r ^ 2 ∧
        t ∈ K) :
    HasCompactSupport (joinedPacketChartFunction S y χ F) ∧
      ContDiff ℝ ∞ (joinedPacketChartFunction S y χ F) := by
  rw [joinedPacketChartFunction_eq_planar]
  exact ⟨(hasCompactSupport_joinedChartPlanar hS y hr₀ hK hsupp).comp_isClosedEmbedding
      isClosedEmbedding_joinedChartCoordinates,
    (contDiff_joinedChartPlanar hS y hΦ hE hr₀ hr fun w t h => (hsupp w t h).1).comp
      joinedChartCoordinates.contDiff⟩

section Modal

/-- A real separated modal field with angular profile `Y`, phase value `c`
and radial amplitude `G`. -/
@[expose] noncomputable def joinedChartModalField (Y : Space → ℝ) (c : ℂ) (G : ℝ → ℂ) :
    UnitSphere × ℝ → ℂ :=
  fun z => ((Y z.1 * (2 * (c * G z.2).re) : ℝ) : ℂ)

/-- The radial derivative of a modal field is the modal field of the
derivative of its amplitude. -/
theorem hasDerivAt_joinedChartModalField (Y : Space → ℝ) (c : ℂ) {P : ℝ → ℂ} {q : ℂ} {t : ℝ}
    (hP : HasDerivAt P q t) (w : UnitSphere) :
    HasDerivAt (fun s => joinedChartModalField Y c P (w, s))
      (joinedChartModalField Y c (fun _ => q) (w, t)) t := by
  have h1 : HasDerivAt (fun s => (c * P s).re) ((c * q).re) t := by
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hP.const_mul c)
    simpa [Function.comp_def] using h
  exact ((h1.const_mul 2).const_mul (Y w)).ofReal_comp

/-- Section 5.3, Lemma 5.5: a modal field with smooth compactly supported amplitude, cut by a smooth
angular profile supported strictly inside the chart, has a Schwartz chart representative. -/
theorem exists_schwartz_joinedChartModal {S : ℝ} (hS : 0 < S) (y : UnitSphere)
    (χ : UnitSphere → ℝ) {χ' : Space → ℝ} (hχ' : ContDiff ℝ ∞ χ')
    (hχe : ∀ w, χ w = χ' w) {r : ℝ} (hr₀ : 0 ≤ r) (hr : r < 1)
    (hχs : ∀ w, χ w ≠ 0 →
      (frameProjection y (w : Space)).1 ^ 2 + (frameProjection y (w : Space)).2 ^ 2 ≤ r ^ 2)
    {Y : Space → ℝ} (hY : ContDiff ℝ ∞ Y) (c : ℂ) {G : ℝ → ℂ} (hG : ContDiff ℝ ∞ G)
    {K : Set ℝ} (hK : IsCompact K) (hGK : ∀ t, G t ≠ 0 → t ∈ K) :
    HasCompactSupport
        (joinedPacketChartFunction S y (fun z => χ z.1) (joinedChartModalField Y c G)) ∧
      ContDiff ℝ ∞
        (joinedPacketChartFunction S y (fun z => χ z.1) (joinedChartModalField Y c G)) := by
  have hre : ContDiff ℝ ∞ (fun t => (c * G t).re) :=
    Complex.reCLM.contDiff.comp (contDiff_const.mul hG)
  have hΦ : ContDiff ℝ ∞ (fun x : Space × ℝ =>
      ((χ' x.1 : ℝ) : ℂ) * ((Y x.1 * (2 * (c * G x.2).re) : ℝ) : ℂ)) :=
    (Complex.ofRealCLM.contDiff.comp (hχ'.comp contDiff_fst)).mul
      (Complex.ofRealCLM.contDiff.comp ((hY.comp contDiff_fst).mul
        (contDiff_const.mul (hre.comp contDiff_snd))))
  refine exists_schwartz_eq_joinedPacketChartFunction hS y _ _ hΦ ?_ hr₀ hr hK ?_
  · intro w t
    simp only [joinedChartModalField, hχe w]
  · intro w t h
    refine ⟨hχs w fun h0 => h (by simp [h0]), hGK t fun h0 => h ?_⟩
    simp [joinedChartModalField, h0]

/-- A smooth amplitude has a smooth compactly supported primitive on the
open shell interval. -/
theorem exists_joinedChart_primitive {a b : ℝ} (hab : a < b) {Q : ℝ → ℂ}
    (hQ : ContDiff ℝ ∞ Q) :
    ∃ P : ℝ → ℂ, ContDiff ℝ ∞ P ∧ HasCompactSupport P ∧
      ∀ t ∈ Ioo a b, HasDerivAt P (Q t) t := by
  let ψ : ContDiffBump ((a + b) / 2) := ⟨(b - a) / 2, b - a, by linarith, by linarith⟩
  let I : ℝ → ℂ := fun t => ∫ x in a..t, Q x
  have hI : ∀ t, HasDerivAt I (Q t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right (hQ.continuous.intervalIntegrable _ _)
      (hQ.continuous.stronglyMeasurableAtFilter _ _) hQ.continuous.continuousAt
  have hIs : ContDiff ℝ ∞ I := by
    refine contDiff_infty_iff_deriv.2 ⟨fun t => (hI t).differentiableAt, ?_⟩
    rw [show deriv I = Q from funext fun t => (hI t).deriv]
    exact hQ
  have hψ : HasCompactSupport (fun t => ((ψ t : ℝ) : ℂ)) :=
    ψ.hasCompactSupport.comp_left (g := fun x : ℝ => (x : ℂ)) Complex.ofReal_zero
  refine ⟨fun t => ((ψ t : ℝ) : ℂ) * I t,
    (Complex.ofRealCLM.contDiff.comp ψ.contDiff).mul hIs, hψ.mul_right (f' := I), ?_⟩
  intro t ht
  refine (hI t).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  have hb : s ∈ Metric.closedBall ((a + b) / 2) ψ.rIn := by
    rw [Metric.mem_closedBall, Real.dist_eq]
    show |s - (a + b) / 2| ≤ (b - a) / 2
    rw [abs_le]
    constructor <;> linarith [hs.1, hs.2]
  rw [ψ.one_of_mem_closedBall hb, Complex.ofReal_one, one_mul]

variable {a b S : ℝ}
local notation "Amp" => Lp ℂ 2 (shellIntervalMeasure a b)

/-- Section 5.4, (5.37): the full-line modal family of an amplitude with a representative vanishing
off the shell interval is the modal field of that representative. -/
theorem joinedWaveModalFamily_ae_eq_modalField (m : ℤ × ℤ) {Y : Space → ℝ}
    (hY : Continuous Y) (q : Amp) {Q : ℝ → ℂ}
    (hq : q =ᵐ[shellIntervalMeasure a b] Q) (hQ0 : ∀ t ∉ Icc a b, Q t = 0)
    (θ : OuterTorus) :
    joinedWaveModalFamily (J := S) m ⟨fun w => Y w, hY.comp continuous_subtypeVal⟩ q θ
      =ᵐ[(physicalSphereArea S).prod (volume : Measure ℝ)]
        joinedChartModalField Y (ballTimeCharacter m θ) Q := by
  have h0 : ∀ᵐ t ∂(volume.restrict (Icc a b)), q t = Q t := by
    rw [← restrict_Ioc_eq_restrict_Icc]
    exact hq
  have h1 := (ae_restrict_iff' measurableSet_Icc).1 h0
  have hind : (Icc a b).indicator q =ᵐ[volume] Q := by
    filter_upwards [h1] with t ht
    by_cases hmem : t ∈ Icc a b
    · rw [indicator_of_mem hmem, ht hmem]
    · rw [indicator_of_notMem hmem, hQ0 t hmem]
  have hs : QuasiMeasurePreserving (Prod.snd : UnitSphere × ℝ → ℝ)
      ((physicalSphereArea S).prod (volume : Measure ℝ)) volume :=
    Measure.quasiMeasurePreserving_snd
  filter_upwards [joinedWaveModalRead_ae (J := S) ⟨fun w => Y w, hY.comp continuous_subtypeVal⟩
    q (ballTimeCharacter m θ), hs.ae_eq_comp hind] with z h₁ h₂
  refine h₁.trans ?_
  have h₃ : (Icc a b).indicator q z.2 = Q z.2 := h₂
  simp only [joinedChartModalField, ContinuousMap.coe_mk, h₃]

/-- Section 5.3, Lemma 5.5, (5.37): for a modal value amplitude with a smooth representative
vanishing off the shell interval, the chart of the full-line modal field and a compactly supported
radial primitive have Schwartz representatives, and the primitive relation holds on the open
interval. -/
theorem exists_joinedChartModalRepresentatives (hab : a < b) (hS : 0 < S) (y : UnitSphere)
    (χ : UnitSphere → ℝ) (hχm : Measurable χ) (hχb : ∀ w, |χ w| ≤ 1)
    {χ' : Space → ℝ} (hχ' : ContDiff ℝ ∞ χ') (hχe : ∀ w, χ w = χ' w)
    {r : ℝ} (hr₀ : 0 ≤ r) (hr : r < 1)
    (hχs : ∀ w, χ w ≠ 0 →
      (frameProjection y (w : Space)).1 ^ 2 + (frameProjection y (w : Space)).2 ^ 2 ≤ r ^ 2)
    (m : ℤ × ℤ) {Y : Space → ℝ} (hY : ContDiff ℝ ∞ Y)
    (q : Amp) {Q : ℝ → ℂ} (hQ : ContDiff ℝ ∞ Q) (hQ0 : ∀ t ∉ Icc a b, Q t = 0)
    (hq : q =ᵐ[shellIntervalMeasure a b] Q) (θ : OuterTorus) :
    ∃ (f z : SW) (Frep Urep : UnitSphere × ℝ → ℂ),
      (∀ w, ∀ t ∈ Ioo a b, HasDerivAt (fun s => Frep (w, s)) (Urep (w, t)) t) ∧
      (∀ v, f v = joinedPacketChartFunction S y (fun z => χ z.1) Frep v) ∧
      (∀ v, z v = joinedPacketChartFunction S y (fun z => χ z.1) Urep v) ∧
      l2ChartMap (l2ShellWaveChart hS y) (fun z => χ z.1) (hχm.comp measurable_fst)
          (fun z => hχb z.1)
        (joinedWaveModalFamily (J := S) m ⟨fun w => Y w, hY.continuous.comp continuous_subtypeVal⟩
          q θ) = jw z := by
  let c := ballTimeCharacter m θ
  obtain ⟨P, hP, hPc, hPd⟩ := exists_joinedChart_primitive hab hQ
  obtain ⟨hFc, hFs⟩ := exists_schwartz_joinedChartModal hS y χ hχ' hχe hr₀ hr hχs hY c hP
    hPc.isCompact fun t ht => subset_tsupport P ht
  obtain ⟨z, hz, hB⟩ := exists_joinedPacketChartSchwartz hS y (fun z => χ z.1)
    (hχm.comp measurable_fst) (fun z => hχb z.1) _
    (joinedWaveModalFamily_ae_eq_modalField m hY.continuous q hq hQ0 θ)
    ((exists_schwartz_joinedChartModal hS y χ hχ' hχe hr₀ hr hχs hY c hQ
      isCompact_Icc fun t ht => by_contra fun h => ht (hQ0 t h)).1)
    ((exists_schwartz_joinedChartModal hS y χ hχ' hχe hr₀ hr hχs hY c hQ
      isCompact_Icc fun t ht => by_contra fun h => ht (hQ0 t h)).2)
  refine ⟨hFc.toSchwartzMap hFs, z, joinedChartModalField Y c P, joinedChartModalField Y c Q,
    fun w t ht => hasDerivAt_joinedChartModalField Y c (hPd t ht) w, fun _ => rfl, hz, hB⟩

/-- Section 5.4, (5.40), (5.37), Lemma 5.5: chart representatives of the averaged native value field
of one smooth compatible jet. The hypothesis `hq` asks that the averaged value amplitude has a
smooth representative vanishing off the shell interval. If the zero-extended averaged field has a
boundary jump that survives the phase and chart cutoff, it cannot have a Schwartz representative. -/
theorem JoinedSmoothJetMode.ae_exists_joinedChartRepresentatives_average_value
    {R ε τ : ℝ} {Ω : ℝ × ℝ} (mode : JoinedSmoothJetMode R a b) (hR : 0 < R) (hab : a < b)
    (hS : 0 < S) (y : UnitSphere)
    (χ : UnitSphere → ℝ) (hχm : Measurable χ) (hχb : ∀ w, |χ w| ≤ 1)
    {χ' : Space → ℝ} (hχ' : ContDiff ℝ ∞ χ') (hχe : ∀ w, χ w = χ' w)
    {r : ℝ} (hr₀ : 0 ≤ r) (hr : r < 1)
    (hχs : ∀ w, χ w ≠ 0 →
      (frameProjection y (w : Space)).1 ^ 2 + (frameProjection y (w : Space)).2 ^ 2 ≤ r ^ 2)
    {Q : ℝ → ℂ} (hQ : ContDiff ℝ ∞ Q) (hQ0 : ∀ t ∉ Icc a b, Q t = 0)
    (hq : shellRestrictedKernel (V := ℂ) (Ioc a b) measurableSet_Ioc joinedShellKernel
      integrable_joinedShellKernel τ mode.joinedWaveValueAmplitudeLp
        =ᵐ[shellIntervalMeasure a b] Q) :
    ∀ᵐ θ ∂outerTorusMeasure, ∃ (f z : SW) (Frep Urep : UnitSphere × ℝ → ℂ),
      (∀ w, ∀ t ∈ Ioo a b, HasDerivAt (fun s => Frep (w, s)) (Urep (w, t)) t) ∧
      (∀ v, f v = joinedPacketChartFunction S y (fun z => χ z.1) Frep v) ∧
      (∀ v, z v = joinedPacketChartFunction S y (fun z => χ z.1) Urep v) ∧
      l2ChartMap (l2ShellWaveChart hS y) (fun z => χ z.1) (hχm.comp measurable_fst)
          (fun z => hχb z.1)
        (joinedNativePhaseSliceLine a b S
          (joinedShellAverage a b S τ ((mode.jet ε Ω S hR hab).snd.fst 0)) θ) = jw z := by
  filter_upwards [mode.joinedNativePhaseSliceLine_average_value (ε := ε) (τ := τ) (Ω := Ω)
    (S := S) hR hab] with θ hθ
  rw [hθ]
  exact exists_joinedChartModalRepresentatives hab hS y χ hχm hχb hχ' hχe hr₀ hr hχs
    mode.frequency mode.solid.contDiff _ hQ hQ0 hq θ

end Modal

end NLW
