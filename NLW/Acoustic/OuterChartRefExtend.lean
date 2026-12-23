module

public import NLW.Acoustic.OuterFlatCauchyExact
import all NLW.Acoustic.OuterChartDataExact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A chart potential on the whole chart

Section 4.4 and Section 6.3. An exact solution on a chart is smooth near the graphs over a cylinder
of evolution times and slow positions. There is a smooth periodic function on the whole chart which
is equal to it near the graphs over a smaller closed cylinder. The cutoff depends on the height and
the slow position only, so that the periods are kept.
-/

public section

open Set Filter
open scoped Topology ContDiff

namespace NLW

/-- A smooth periodic function on the whole chart which agrees with a potential `G` near the graphs
over the times in `[s₀, T]` and the slow disk of radius `r'`. The height differs from `1 - s` by at
most `ε² q` over the cylinder where `G` is given, and the room at both ends is more than `2 ε² q`.
-/
theorem exists_outerChartRef_extension {O : OuterProfile} {ε q : ℝ} {o : ℝ × ℝ} {r r' a a' b b' s₀ T : ℝ}
    {W : Set OuterChartPoint} {G : OuterChartPoint → ℝ} (hO : O.Smooth) (hW : IsOpen W)
    (hG : ContDiffOn ℝ ∞ G W) (hGp : OuterChartPeriodic G)
    (hmem : ∀ z, outerChartSlowPoint z ∈ slowCylinder o r a b → O.graphPoint ε z ∈ W)
    (hQ : ∀ z, outerChartSlowPoint z ∈ slowCylinder o r a b → |O.Q z| ≤ q) (ha : a < a') (hab : a' ≤ b')
    (hb : b' < b) (hr : r' < r) (hq : 0 ≤ ε ^ 2 * q) (hs₀ : 2 * (ε ^ 2 * q) < s₀ - a') (hT : 2 * (ε ^ 2 * q) < b' - T) :
    ∃ g : OuterChartPoint → ℝ, ContDiff ℝ ∞ g ∧ OuterChartPeriodic g ∧ ∀ ζ : OuterChartPoint, ζ.1 ∈ Icc s₀ T →
      bootRadius o ζ.2.1 ≤ r' → g =ᶠ[𝓝 (O.graphPoint ε ζ)] G := by
  let U : Set (ℝ × (ℝ × ℝ)) := {x | x.1 ∈ Ioo (1 - b' + ε ^ 2 * q) (1 - a' - ε ^ 2 * q) ∧ bootRadius o x.2 < r}
  let K : Set (ℝ × (ℝ × ℝ)) := {x | x.1 ∈ Icc (1 - T - ε ^ 2 * q) (1 - s₀ + ε ^ 2 * q) ∧ bootRadius o x.2 ≤ r'}
  have hrc : Continuous fun x : ℝ × (ℝ × ℝ) ↦ bootRadius o x.2 := (continuous_bootRadius o).comp continuous_snd
  have hU : IsOpen U := (isOpen_Ioo.preimage continuous_fst).inter (isOpen_lt hrc continuous_const)
  have hK : IsClosed K := (isClosed_Icc.preimage continuous_fst).inter (isClosed_le hrc continuous_const)
  have hKU : K ⊆ U := fun x hx ↦ ⟨⟨by linarith only [hx.1.1, hT], by linarith only [hx.1.2, hs₀]⟩, hx.2.trans_lt hr⟩
  -- Every point over `U` is on a graph.
  have hheight {z : OuterChartPoint} (hz : outerChartSlowPoint z ∈ slowCylinder o r a b) :
      1 - z.1 - ε ^ 2 * q ≤ O.height ε z ∧ O.height ε z ≤ 1 - z.1 + ε ^ 2 * q := by
    have h₁ := abs_le.mp (hQ z hz)
    have h₂ := mul_le_mul_of_nonneg_left h₁.1 (sq_nonneg ε)
    have h₃ := mul_le_mul_of_nonneg_left h₁.2 (sq_nonneg ε)
    change _ ≤ 1 - z.1 + ε ^ 2 * O.Q z ∧ 1 - z.1 + ε ^ 2 * O.Q z ≤ _
    exact ⟨by linarith only [h₂], by linarith only [h₃]⟩
  have hUW (z : OuterChartPoint) (hz : outerChartSlowPoint z ∈ U) : z ∈ W := by
    have hc : ContinuousOn (fun s : ℝ ↦ O.height ε (s, z.2)) (Icc a' b') :=
      ((OuterProfile.contDiff_height hO.Q).continuous.comp (Continuous.prodMk_left z.2)).continuousOn
    have h₁ : outerChartSlowPoint ((a', z.2) : OuterChartPoint) ∈ slowCylinder o r a b :=
      ⟨⟨ha, hab.trans_lt hb⟩, hz.2⟩
    have h₂ : outerChartSlowPoint ((b', z.2) : OuterChartPoint) ∈ slowCylinder o r a b :=
      ⟨⟨ha.trans_le hab, hb⟩, hz.2⟩
    have h₃ : z.1 ∈ Icc (O.height ε (b', z.2)) (O.height ε (a', z.2)) :=
      ⟨(hheight h₂).2.trans hz.1.1.le, hz.1.2.le.trans (hheight h₁).1⟩
    obtain ⟨s, hs, hsz⟩ := intermediate_value_Icc' hab hc h₃
    have h₄ := hmem (s, z.2) ⟨⟨ha.trans_le hs.1, hs.2.trans_lt hb⟩, hz.2⟩
    have h₅ : O.graphPoint ε (s, z.2) = z := Prod.ext hsz rfl
    rwa [h₅] at h₄
  obtain ⟨φ, V, hφ, -, h₀, hV, hKV, -, h₁⟩ := exists_outerChartCutoff hU hK hKU
  refine ⟨fun z ↦ φ (outerChartSlowPoint z) * G z,
    contDiff_cutoff hφ h₀ fun z hz ↦ hG.contDiffAt (hW.mem_nhds (hUW z hz)),
    periodic_cutoff h₀ fun z _ k ↦ outerChartPeriodic_iff_turn.mp hGp z k, fun ζ hζ hr' ↦ ?_⟩
  have hcyl : outerChartSlowPoint ζ ∈ slowCylinder o r a b := by
    have h₂ : a < ζ.1 := by linarith only [ha, hs₀, hζ.1, hq]
    have h₃ : ζ.1 < b := by linarith only [hb, hT, hζ.2, hq]
    exact ⟨⟨h₂, h₃⟩, hr'.trans_lt hr⟩
  have hmemK : outerChartSlowPoint (O.graphPoint ε ζ) ∈ K := by
    have h₂ := hheight hcyl
    have h₃ : 1 - T - ε ^ 2 * q ≤ O.height ε ζ := by linarith only [h₂.1, hζ.2]
    have h₄ : O.height ε ζ ≤ 1 - s₀ + ε ^ 2 * q := by linarith only [h₂.2, hζ.1]
    exact ⟨⟨h₃, h₄⟩, hr'⟩
  have hVn : V ∈ 𝓝 (outerChartSlowPoint (O.graphPoint ε ζ)) := hV.mem_nhds (hKV hmemK)
  filter_upwards [contDiff_outerChartSlowPoint.continuous.continuousAt.preimage_mem_nhds hVn] with z hz
  rw [h₁ _ hz, one_mul]

end NLW
