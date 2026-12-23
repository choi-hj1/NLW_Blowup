module

public import NLW.Acoustic.OuterSlowStartTorus
public import NLW.Acoustic.OuterSlowStartGap
import NLW.Acoustic.OuterSlowStartOne
import NLW.Acoustic.OuterSlowStartSlice
import all NLW.Acoustic.OuterExactQuietCubic
import NLW.Acoustic.SeedTaperExpansion
import all NLW.Angular.RoundSlowSelectedTrace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The traces of the actual layer near a direction between the packets

Section 4.2, (4.13) and Lemma 4.7(i). At the directions with chord distance at least `(d / 10 + 3) /
radius` from all packets, the traces of the comparison potential of the transition on the graph `s =
ε² r` are explicit functions of the first slow coefficient `Ḡ₀` at `κ = 1`, up to smooth functions
with bounded rotation words which are multiplied by a positive power of `ε`. The bounds of these
functions depend on the history and on the layer.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

open SeedTaperPacketFamily

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Word" => List (Fin 3 × Fin 3)

namespace SeedTaperHistory

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d : ℝ} {r₀ : ℕ}

/-- The first slow coefficient and its radial derivative at `κ = 1` in a chart. -/
theorem outerSlowStart_first (H : SeedTaperHistory hN hΛ aStar d r₀) (k : H.family.ChartIndex) (y : ℝ × ℝ) (θ : Angles) :
    H.slowPart 0 k ((0, y), θ) = (H.heat k.1).value (1, (H.family.atlas.point k y : Space)) ∧
      H.slowRate 0 k ((0, y), θ) = fderiv ℝ (H.heat k.1).value (1, (H.family.atlas.point k y : Space)) (1, 0) := by
  unfold slowPart slowRate
  rw [H.slow_zero k.1 r₀ le_rfl, mul_zero, add_zero]
  refine ⟨rfl, ?_⟩
  have hs := (H.start_mem k.1).2
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds hs)]
  have h₁ := ((contDiff_background_at_one hs (H.heat k.1) (H.family.atlas.point k y : Space)).differentiableAt
    (by simp)).hasFDerivAt
  exact (h₁.comp_hasDerivAt (1 : ℝ) ((hasDerivAt_id' (1 : ℝ)).prodMk
    (hasDerivAt_const (1 : ℝ) (H.family.atlas.point k y : Space)))).deriv

/-- Section 4.2, (4.13), and Lemma 4.7(i), for a history with traces `T` which have its potentials,
its velocity and its charge, for a transition approximation with relative velocity `w`, an order `n`
and `0 < r < hi - 5 / 2`. There are a constant `C` and a bound for `ε`, which depend on all of
these. Below it, near every direction `y` with chord distance at least `(d / 10 + 3) / radius` from
all packets, the traces on the graph `s = ε² r` have the stated form, with `γ` a value of the
coefficient `Γ` of `T` and with four smooth functions `ψ j` whose words through order `n` at `y` are
at most `C`. The height is, over the sphere and for `0 < r < hi - 5 / 2`, the graph height with some
correction `e`. -/
theorem exists_outerSlowStart_local (H : SeedTaperHistory hN hΛ aStar d r₀) (hd : 0 < d) (hℓ : 0 < seedTaperEll N Λ aStar)
    {T : SeedTaperTraces H.family.atlas} (hT : T.inward = H.potential) (hTr : H.OuterExactQuietTraces T 0) {M hi ε₀ : ℝ}
    {hM : 0 < M} {hhi : 0 < hi} {hε₀ : ε₀ < 1} (hs : T.Small M hi ε₀ hM hhi hε₀)
    {w : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ ε₀} → Lift → ℝ}
    (hw : (H.family.atlas.layer M hi ε₀ hM hhi hε₀).Good w) {η : ℝ} (hη : 0 < η) (n : ℕ) {r : ℝ}
    (hr : r ∈ Ioo 0 (hi - 5 / 2)) : ∃ C ≥ (0 : ℝ), ∃ ε₁ > (0 : ℝ),
    ∀ i : {u : H.Index // H.family.atlas.eps u ≤ ε₀}, i.1.eps ≤ ε₁ →
      ∀ {Hs : Angles × Space → ℝ}, OuterExactQuietLink T i.1 Hs → ∀ {height e : Phys → ℝ}, ContDiff ℝ ∞ height →
      AcousticPhysicalPeriodic height →
      (∀ r ∈ Ioo 0 (hi - 5 / 2), ∀ (θ : Angles) (y : UnitSphere), height (i.1.eps ^ 2 * r, θ, (y : Space)) =
        outerExactGraphHeight i.1.eps T.shift (outerGlobalPrimitive (H.packet i.1) i.1.eps η hη) Hs e
          (i.1.eps ^ 2 * r, θ, (y : Space))) →
      ∀ y : UnitSphere, (∀ c q, q ∈ (H.packet i.1).packets c → (d / 10 + 3) / i.1.radius ≤ dist y q) →
      ∃ ψ : Fin 4 → Space → ℝ, (∀ j, ContDiff ℝ ∞ (ψ j)) ∧
        (∀ j, ∀ v : Word, v.length ≤ n → |scaledAngularWord i.1.radius v (ψ j) y| ≤ C) ∧
        ∀ᶠ z : UnitSphere in 𝓝 y, ∃ γ : ℝ, (∃ k, ∃ q ∈ H.family.atlas.dom k, γ = T.gap k q) ∧
          γ = -(2 * seedTaperEll N Λ aStar) - 2 * fderiv ℝ (H.heat i.1).value (1, (z : Space)) (1, 0) +
            i.1.eps ^ (1 / 2 : ℝ) * ψ 0 z ∧
          outerSlowStartVelocity (i.1.eps ^ 2 * r) height (H.seedInnerReference hs hw i) z =
            1 + i.1.eps ^ 2 * (r - T.shift - γ - layerRoot γ r) + i.1.eps ^ 3 * ψ 1 z ∧
          outerSlowStartPotential (i.1.eps ^ 2 * r) height (H.seedInnerReference hs hw i) z =
            i.1.eps ^ 2 / 2 * (T.shift - r) + i.1.eps ^ 2 * ((H.heat i.1).value (1, (z : Space)) +
              i.1.eps ^ (1 / 2 : ℝ) * ψ 2 z) + i.1.eps ^ 3 * ψ 3 z := by
  let 𝔸 := H.family.atlas.layer M hi ε₀ hM hhi hε₀
  obtain ⟨δ₁, hδ₁, hgap⟩ := H.exists_outerSlowStart_gap hd hℓ
  obtain ⟨hout, Φ₁, hΦ₁, hgap⟩ := hgap T hTr
  obtain ⟨δ₂, hδ₂, Φ₂, hΦ₂, hone⟩ := H.exists_outerSlowStart_one hd
  obtain ⟨ε₁, hε₁, htorus⟩ := H.exists_outerSlowStart_torus hℓ hT hTr.outgoing_eq hs hw hη
  let R₁ := seedTaperMean (SeedTaperTraces.outerSlowStartVelRest hs w)
  let R₂ := seedTaperMean (SeedTaperTraces.outerSlowStartPotRest hs w)
  have hR₁ : 𝔸.Good R₁ := (SeedTaperTraces.outerSlowStartVelRest_good hs hw).mean
  have hR₂ : 𝔸.Good R₂ := (SeedTaperTraces.outerSlowStartPotRest_good hs hw).mean
  obtain ⟨C₁, hC₁, hw₁⟩ := hΦ₁.exists_outerSlowStart_word n 0
  obtain ⟨C₂, hC₂, hw₂⟩ := hΦ₂.exists_outerSlowStart_word n 0
  obtain ⟨C₃, hC₃, hw₃⟩ := hR₁.1.exists_outerSlowStart_word n r
  obtain ⟨C₄, hC₄, hw₄⟩ := hR₂.1.exists_outerSlowStart_word n r
  refine ⟨C₁ + C₂ + C₃ + C₄, by positivity, min ε₁ (min δ₁ δ₂), by positivity, ?_⟩
  intro i hi' Hs hlink height e hh hhp heq y hfar
  have hi₁ := hi'.trans (min_le_left _ _)
  have hi₂ := hi'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hi₃ := hi'.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hrad : 1 ≤ i.1.radius := (H.packet i.1).radius_ge_one
  have htor := htorus i hi₁ hlink hh hhp heq
  have hc : T.charge = seedTaperCharge H.family.atlas T.outgoing := by rw [hTr.charge_eq, hTr.outgoing_eq]
  -- A chart.
  obtain ⟨⟨u, κ⟩, hk₀, hhem, hdisk⟩ := H.family.atlas.cover i.1 y
  have hu : u = i.1 := hk₀
  subst hu
  let k₀ : H.family.ChartIndex := ⟨i.1, κ⟩
  let k : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ ε₀} := ⟨k₀, i.2⟩
  let p := H.family.atlas.center k₀
  let Z (z : UnitSphere) : ℝ × ℝ := frameProjection p (i.1.radius • (z : Space))
  obtain ⟨k₁, hk₁, hwin₁⟩ := exists_window (H := H) (k := k₀) hi₂ hhem hdisk hfar
  obtain ⟨k₂, hk₂, hwin₂⟩ := exists_window (H := H) (k := k₀) hi₃ hhem hdisk hfar
  obtain ⟨ψ₁, hψ₁, he₁, hb₁⟩ := hw₁ k₁ (hwin₁ 0).1.1 (p := p) hrad y (hwin₁ 0).1.2
  obtain ⟨ψ₂, hψ₂, he₂, hb₂⟩ := hw₂ k₂ (hwin₂ 0).1.1 (p := p) hrad y (hwin₂ 0).1.2
  have hrdom : r ∈ Ioo (𝔸.lo k) 𝔸.hi := (htor k rfl y hhem hdisk r hr).1.1.1
  obtain ⟨ψ₃, hψ₃, he₃, hb₃⟩ := hw₃ k hrdom (p := p) hrad y hdisk
  obtain ⟨ψ₄, hψ₄, he₄, hb₄⟩ := hw₄ k hrdom (p := p) hrad y hdisk
  refine ⟨![ψ₁, ψ₃, ψ₂, ψ₄], fun j ↦ ?_, fun j v hv ↦ ?_, ?_⟩
  · fin_cases j
    · exact hψ₁
    · exact hψ₃
    · exact hψ₂
    · exact hψ₄
  · fin_cases j
    · exact (hb₁ v hv).trans (by linarith only [hC₁, hC₂, hC₃, hC₄])
    · exact (hb₃ v hv).trans (by linarith only [hC₁, hC₂, hC₃, hC₄])
    · exact (hb₂ v hv).trans (by linarith only [hC₁, hC₂, hC₃, hC₄])
    · exact (hb₄ v hv).trans (by linarith only [hC₁, hC₂, hC₃, hC₄])
  have hZ : Continuous Z := (contDiff_frameProjection (n := 0) p).continuous.comp
    (continuous_subtypeVal.const_smul i.1.radius)
  have hhem' : ∀ᶠ z : UnitSphere in 𝓝 y, i.1.radius • (z : Space) ∈ frameChartHemisphere p i.1.radius := by
    have h₁ : Continuous fun z : UnitSphere ↦ sphereFrame p (i.1.radius • (z : Space)) 2 := by fun_prop
    filter_upwards [h₁.continuousAt.eventually_mem (Ioi_mem_nhds hhem.2)] with z hz
    refine ⟨?_, hz⟩
    rw [norm_smul, mem_sphere_zero_iff_norm.mp z.2, mul_one, Real.norm_of_nonneg (zero_le_one.trans hrad)]
  filter_upwards [he₁, he₂, he₃, he₄, hhem', hZ.continuousAt.eventually_mem ((H.family.atlas.disk_open k₀).mem_nhds hdisk),
    hZ.continuousAt.eventually_mem (((H.family.outerExactQuietWindow δ₁).disk_open k₁).mem_nhds (hwin₁ 0).1.2),
    hZ.continuousAt.eventually_mem (((H.family.outerExactQuietWindow δ₂).disk_open k₂).mem_nhds (hwin₂ 0).1.2)]
    with z h₁ h₂ h₃ h₄ hz hzd hz₁ hz₂
  have hdom₁ : (((0, Z z), 0) : Lift) ∈ (H.family.outerExactQuietWindow δ₁).dom k₁ :=
    ⟨⟨(hwin₁ 0).1.1, hz₁⟩, mem_univ _⟩
  have hdom₂ : (((0, Z z), 0) : Lift) ∈ (H.family.outerExactQuietWindow δ₂).dom k₂ :=
    ⟨⟨(hwin₂ 0).1.1, hz₂⟩, mem_univ _⟩
  have hpt : H.family.atlas.point k₀ (Z z) = z := H.family.atlas.point_projection hz
  obtain ⟨hf₁, hf₂⟩ := H.outerSlowStart_first k₀ (Z z) 0
  rw [hpt] at hf₁ hf₂
  have hquiet : T.OuterSlowStartQuiet k₀ (Z z) := by
    filter_upwards [((H.family.outerExactQuietWindow δ₁).disk_open k₁).mem_nhds hz₁] with y' hy' x hx θ
    have h := hout k₁ ((x, y'), θ) ⟨⟨hx, hy'⟩, mem_univ _⟩
    rwa [hk₁] at h
  obtain ⟨hq, hpot, hvel⟩ := htor k rfl z hz hzd r hr
  have hV := SeedTaperTraces.outerSlowStart_mean_velocity hs hw hc hq hquiet
  have hP := SeedTaperTraces.outerSlowStart_mean_potential hs hw hq hquiet
  have hg := hgap k₁ _ hdom₁
  have ho := hone k₂ _ hdom₂
  rw [hk₁, hf₂, ← h₁] at hg
  rw [hk₂, hf₁, ← h₂, ← hT] at ho
  refine ⟨T.gap k₀ ((0, Z z), 0), ⟨k₀, _, SeedTaperTraces.trace_mem_dom T hq, rfl⟩, hg, ?_, ?_⟩
  · rw [hvel, hV]
    exact congrArg (_ + i.1.eps ^ 3 * ·) h₃.symm
  · rw [hpot, hP]
    exact congrArg₂ (fun a b ↦ i.1.eps ^ 2 / 2 * (T.shift - r) + a + i.1.eps ^ 3 * b) ho h₄.symm

end SeedTaperHistory

end NLW
