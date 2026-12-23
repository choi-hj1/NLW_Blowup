module

public import NLW.Acoustic.TiltedTimeSpacelike
public import NLW.Acoustic.GraphTrialGluedBase
public import NLW.Acoustic.BaseFamilyOuterGraphBackground
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The tilted foliation for the glued base and the graphs of Section 4.1

Section 4.1, (4.8), and Lemma 6.5. The graphs `B(s) = 1 - s + ε² (Q^out(s) + c₀) + ε³ B₁` differ
from the constants `1 - s + ε² c₀` by at most `ε² m`, with `m` slightly larger than `sup |Q^out|`.
Two graphs whose parameters differ by more than `2 ε² m` are therefore separated by a round sphere.
For the glued base the outer representation holds off the axis, inside the light cone, at null
heights between zero and the initial graph, when this graph lies below `K` and the outer profile is
twice differentiable there. The endpoint places the closed ball of radius `S` above the graph with
parameter `tₑ`. It does not prove that the interior solution is exact there: that exactness must
come from the interior solver.
-/

public section

noncomputable section

open Function Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Cover" => Angles × ℝ × Space
local notation "Phys" => AcousticPhysicalSectionPoint

/-- The graph with parameter `t` lies within `ε² m` of the constant height
`1 - t + ε² c₀`. -/
@[expose] def TiltedGraphBound (height : Phys → ℝ) (ε c₀ m t : ℝ) : Prop :=
  ∀ (θ : Angles) (y : UnitSphere),
    |height (t, θ, (y : Space)) - (1 - t + ε ^ 2 * c₀)| ≤ ε ^ 2 * m

/-- Section 4.1, (4.8): the bound for the graph without the correction on `r < 0`, with `m = sup
|Q^out| + ε sup |B₁|`. -/
theorem tiltedGraphBound_baseFamilyOuterHeight {ε c₀ q M t : ℝ} (hε : 0 ≤ ε) {Q : Phys → ℝ}
    {H : Angles × Space → ℝ}
    (hQ : ∀ (θ : Angles) (y : UnitSphere), |Q (t, θ, (y : Space))| ≤ q)
    (hH : ∀ (θ : Angles) (y : UnitSphere), |H (θ, (y : Space))| ≤ M) :
    TiltedGraphBound (baseFamilyOuterHeight ε c₀ Q H) ε c₀ (q + ε * M) t := by
  intro θ y
  have he : baseFamilyOuterHeight ε c₀ Q H (t, θ, (y : Space)) - (1 - t + ε ^ 2 * c₀) =
      ε ^ 2 * Q (t, θ, (y : Space)) + ε ^ 3 * H (θ, (y : Space)) := by
    unfold baseFamilyOuterHeight
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ε ^ 2),
    abs_of_nonneg (by positivity : 0 ≤ ε ^ 3)]
  have h₁ := mul_le_mul_of_nonneg_left (hQ θ y) (by positivity : 0 ≤ ε ^ 2)
  have h₂ := mul_le_mul_of_nonneg_left (hH θ y) (by positivity : 0 ≤ ε ^ 3)
  calc _ ≤ ε ^ 2 * q + ε ^ 3 * M := add_le_add h₁ h₂
    _ = _ := by ring

/-- Section 4.1, (4.8): graphs whose parameters differ by more than `2 ε² m` are separated by a
round sphere inside the light cone. -/
theorem exists_radius_between_graphs {height : Phys → ℝ} {ε c₀ m l t₂ tₑ : ℝ} (hl : 0 < l)
    (h₂ : TiltedGraphBound height ε c₀ m t₂) (hₑ : TiltedGraphBound height ε c₀ m tₑ)
    (hsep : 2 * (ε ^ 2 * m) < tₑ - t₂) (hpos : 0 < 1 - tₑ + ε ^ 2 * (c₀ + m))
    (hlt : l * (1 - tₑ + ε ^ 2 * (c₀ + m)) < 1) :
    ∃ Sx ∈ Ioo (0 : ℝ) 1,
      (∀ (θ : Angles) (y : UnitSphere), height (tₑ, θ, (y : Space)) ≤ (nullPlaneCoords l 1 Sx).2) ∧
      ∀ (θ : Angles) (y : UnitSphere), (nullPlaneCoords l 1 Sx).2 < height (t₂, θ, (y : Space)) := by
  set k := 1 - tₑ + ε ^ 2 * (c₀ + m) with hk
  have hlk : 0 < l * k := mul_pos hl hpos
  have hval : (nullPlaneCoords l 1 ((1 - l * k) / (1 + l * k))).2 = k := by
    change (1 - (1 - l * k) / (1 + l * k)) / (l * (1 + (1 - l * k) / (1 + l * k))) = k
    have h₁ : 1 + l * k ≠ 0 := by positivity
    field_simp
    ring
  refine ⟨(1 - l * k) / (1 + l * k), ⟨div_pos (by linarith) (by positivity), ?_⟩, ?_, ?_⟩
  · rw [div_lt_one (by positivity)]
    linarith
  · intro θ y
    rw [hval]
    linarith [(abs_le.1 (hₑ θ y)).2]
  · intro θ y
    rw [hval]
    linarith [(abs_le.1 (h₂ θ y)).1]

/-- Section 6.1: at points off the axis, inside the light cone, with null height below the graph
with parameter `s₁`, when this graph lies below `K` and the outer profile is twice differentiable at
null heights in `(0, K)`, the glued base is the outer similarity graph of its outer profile. -/
theorem tiltedTimeBaseGraph_glued {α L K ε s₁ : ℝ} (hl : 0 < α * L) (hK : 0 < K)
    {height : Phys → ℝ} {gb : Space → ℝ} {fb : Slow → ℝ} {G : Cover → ℝ}
    (hcut : ∀ (θ : Angles) (y : UnitSphere), height (s₁, θ, (y : Space)) ≤ K)
    (hreg : ∀ (θ : Angles) (κ : ℝ) (y : UnitSphere), 0 < κ → κ < K →
      ContDiffAt ℝ 2 G (θ, κ, (y : Space))) :
    TiltedTimeBaseGraph α L s₁ height G (graphTrialGluedBase α L K ε gb fb G) where
  regular θ κ y h₀ h₁ := hreg θ κ y h₀ (h₁.trans_le (hcut θ y))
  graph z hz _ hN := by
    have hKz : tiltedNullHeight (α * L) z.2 < K := hN.trans_le (hcut _ _)
    have hout : ¬‖z.2‖ ≤ interiorSimilarityRadius α L K := by
      intro hle
      have hn := norm_nonneg z.2
      have h₁ : 0 < 1 + α * L * K := by positivity
      have h₂ := (le_div_iff₀ h₁).1 hle
      rw [tiltedNullHeight_eq, div_lt_iff₀ (by positivity)] at hKz
      linarith
    unfold graphTrialGluedBase seedSimilarityGraph
    rw [ite_eq_right hout]
    rfl

/-- Theorem 3, with the graphs of Section 4.1: the crossing of the height one for the base family.

In addition to the hypotheses of `exists_tiltedTime_spacelike`, the graphs with
the parameters `s₁ < t₂ < tₑ` lie within `ε² m` of the constant heights, and
`tₑ - t₂ > 2 ε² m`. If the interior solution is exact above the graph with
parameter `tₑ`, then it is exact on the closed ball of radius `S`, and the
initial levels of the time function lie strictly inside this ball. -/
theorem exists_tiltedTime_spacelike_of_graphBound {p : ℕ} (hp : 1 < p)
    {ε α L J s₁ μ R εb c₀ m : ℝ} {Ω rate : Angles} {height : Phys → ℝ} {G : Cover → ℝ}
    {base : ℝ → Slow → ℝ}
    (hα : α = 2 / ((p : ℝ) - 1)) (hε : 0 < ε) (hL : 0 < L) (hlam : α * L < 1)
    (hJ : nullSphereRadius (α * L) = ε * J) (hrate : rate = ε⁻¹ • Ω) (hrate₁ : rate.1 ≠ 0)
    (hirr : Irrational (rate.2 / rate.1)) (hR : 1 < R)
    (H : SeedTiltedTime ε α L J s₁ μ Ω height G) (hμ : 0 < μ)
    (hgr : TiltedTimeBaseGraph α L s₁ height G (base 0))
    (hlim : GraphJoinBaseFamilyC48Limit rate (conditionalBlowupRadius R) base)
    (hbase : ∃ δ₁ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₁, GraphJoinBaseInputs p rate 1 1 δ R εb (base δ))
    (hp₁ : Periodic (base 0) ((1, 0), 0)) (hp₂ : Periodic (base 0) ((0, 1), 0))
    {t₂ tₑ : ℝ} (ht₂ : t₂ ∈ Ioo s₁ (3 / 2)) (hb₁ : TiltedGraphBound height ε c₀ m s₁)
    (hb₂ : TiltedGraphBound height ε c₀ m t₂) (hbₑ : TiltedGraphBound height ε c₀ m tₑ)
    (hsep : 2 * (ε ^ 2 * m) < tₑ - t₂) (hpos : 0 < 1 - tₑ + ε ^ 2 * (c₀ + m))
    (hlt : α * L * (1 - s₁ + ε ^ 2 * (c₀ + m)) < 1) :
    ∃ (τ : Slow → ℝ) (r₀ ρ₀ S' S σ a a' : ℝ), TiltedRadii τ r₀ ρ₀ S' S σ a a' ∧
      (∀ z : Slow, ‖z.2‖ ≤ S →
        height (tₑ, z.1, (sphereNormalize z.2 : Space)) < tiltedNullHeight (α * L) z.2) ∧
      (∃ δ₁ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₁, ∃ μ₀ > (0 : ℝ),
        ShiftedCloseGraphSpacelike α δ rate (base δ) τ r₀ a R μ₀) ∧
      ∃ μ₀ > (0 : ℝ), TimeLineOutwardContSpacelike α a (conditionalBlowupRadius R) μ₀
        (fun z ↦ τ (z.1 • rate, z.2)) (fun _ z ↦ base 0 (z.1 • rate, z.2)) := by
  have hl : 0 < α * L := by
    refine mul_pos ?_ hL
    rw [hα]
    exact div_pos two_pos (sub_pos.2 (by exact_mod_cast hp))
  have hm : 0 ≤ ε ^ 2 * m :=
    (abs_nonneg _).trans (hb₁ (0, 0) (sphereNormalize 0))
  have hltₑ : α * L * (1 - tₑ + ε ^ 2 * (c₀ + m)) < 1 := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hl.le) hlt
    linarith [ht₂.1]
  obtain ⟨Sx, hSx, hSe, hS₂⟩ := exists_radius_between_graphs hl hb₂ hbₑ hsep hpos hltₑ
  have hcenter (θ : Angles) (y : UnitSphere) : height (s₁, θ, (y : Space)) < 1 / (α * L) := by
    rw [lt_div_iff₀ hl, mul_comm]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hl.le) hlt
    linarith [(abs_le.1 (hb₁ θ y)).2]
  obtain ⟨τ, r₀, ρ₀, S', S, σ, a, a', hS, hgeom, hA, hB⟩ := exists_tiltedTime_spacelike hp hα hε
    hL hlam hJ hrate hrate₁ hirr hR H hμ hgr hlim hbase hp₁ hp₂ ht₂ hSx hcenter hS₂
  refine ⟨τ, r₀, ρ₀, S', S, σ, a, a', hgeom, fun z hz ↦ ?_, hA, hB⟩
  refine (hSe z.1 (sphereNormalize z.2)).trans_lt ?_
  have hn : ‖Sx • (sphereNormalize z.2 : Space)‖ = Sx := by
    rw [norm_smul, norm_sphereNormalize, mul_one, Real.norm_of_nonneg hSx.1.le]
  have h := tiltedNullHeight_lt hl (hz.trans_lt (hS.trans_eq hn.symm))
  rwa [tiltedNullHeight, hn] at h

end NLW
