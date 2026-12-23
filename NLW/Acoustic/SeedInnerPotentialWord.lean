module

public import NLW.Acoustic.SeedInnerActual
import NLW.Acoustic.OuterExactWords
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The words of the comparison potential on the graphs

Sections 4.2, 6.2 and 6.3. The words of the comparison potential of an actual history at the points
of the moving graphs are of polynomial size in `ε⁻¹`. The words of the inward part through order `n`
are at most a constant times `ε⁻ⁿ` near `κ = 1`, by `SeedInnerInward`. The layer part is bounded by
its restriction to the graphs, where each derivative at fixed height costs at most `ε⁻²`. -/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "MixedLetter" => AcousticMixedLetter

namespace SeedTaperHistory

open SeedTaperAtlas

variable {N Λ : ℕ} {hN : 0 < N} {hΛ : 4 ≤ Λ} {aStar d₀ : ℝ} {r₀ : ℕ} (H : SeedTaperHistory hN hΛ aStar d₀ r₀)
  {T : SeedTaperTraces H.family.atlas} {M hi ε₀ : ℝ} {hM : 0 < M} {hhi : 0 < hi} {hε₀ : ε₀ < 1}
  (hs : T.Small M hi ε₀ hM hhi hε₀) {w : {k // H.family.atlas.eps (H.family.atlas.base k) ≤ ε₀} → Lift → ℝ}
  (hw : (H.family.atlas.layer M hi ε₀ hM hhi hε₀).Good w)

local notation "𝔸" => H.family.atlas.layer M hi ε₀ hM hhi hε₀

/-- The words of the layer potential at the points of the graphs. -/
private theorem exists_layer_word_le (n : ℕ) : ∃ ε₁ > (0 : ℝ), ∀ i, (𝔸).eps i ≤ ε₁ → ∀ J : ℝ,
    (𝔸).eps i * J = (𝔸).radius i → ∀ k, (𝔸).base k = i → ∀ Q ∈ (𝔸).dom k, ∀ z ∈ (𝔸).seedInnerDom k univ, ‖z.2.2‖ = 1 →
      (𝔸).seedInnerChart k z = hs.graph.map k Q → ∀ v : List MixedLetter, v.length ≤ n →
        |dampingAmbientWord J (hs.graph.seedInnerLayer hs.speed_le hw i) v z| ≤ ((𝔸).eps i ^ (2 * n + 1))⁻¹ := by
  have hΦ : (𝔸).Good (hs.graph.seedInnerTrace w) := SeedTaperGraph.seedInnerTrace_good hw
  have hgw (v : List MixedLetter) := ((seedInnerGraphWord_good hs.rise_good hs.coeff.speed_good hs.speed_le hΦ v).1 0).exists_abs_le
  choose B hB b hb using hgw
  have hfin : {v : List MixedLetter | v.length ≤ n}.Finite := List.finite_length_le MixedLetter n
  let s := hfin.toFinset
  have hBs : 0 ≤ ∑ v ∈ s, B v := Finset.sum_nonneg fun v _ ↦ hB v
  obtain ⟨ε₃, hε₃, hsmall⟩ := exists_seedInner_eps_wt_le H.family.atlas M hi ε₀ hM hhi hε₀ (∑ v ∈ s, B v) (∑ v ∈ s, b v)
  refine ⟨ε₃, hε₃, ?_⟩
  intro i hi' J hJ k hk Q hQ z hz hz₁ hch v hv
  have hε := (𝔸).eps_pos i
  have hε₁ := (𝔸).eps_le_one i
  have hspec := hs.graph.seedInnerLayer_spec hs.speed_le hw i
  have h₅ := seedInner_word_of_sphere (k := k) hspec.1 hspec.2.1 isOpen_univ
    (fun z hz ↦ SeedTaperGraph.contDiffAt_seedInnerExt (g := hs.graph) hs.speed_le hw hz.2.2.2)
    (fun z hz hz₁ ↦ hspec.2.2 k hk z hz hz₁) (hk.symm ▸ hJ) v z hz hz₁
  have h₆ := seedInner_word_on_graph (F := hs.graph.seedInnerExt w) (Φ := hs.graph.seedInnerTrace w) hs.rise_good
    hs.coeff.speed_good hs.graph.speed_eq hs.speed_le ((𝔸).isOpen_dom k) subset_rfl
    (fun q hq ↦ SeedTaperGraph.contDiffAt_seedInnerExt (g := hs.graph) hs.speed_le hw hq.1.2)
    (fun q hq ↦ SeedTaperGraph.seedInnerExt_graph (g := hs.graph) hs.speed_le hw hq) v Q hQ
  let W := (𝔸).seedInnerWord (hs.graph.seedInnerExt w) v k (seedTaperGraphMap ((𝔸).seedInnerHeight (T.rise ε₀) k) Q)
  have h₇ : (𝔸).seedInnerWord (hs.graph.seedInnerExt w) v k ((𝔸).seedInnerChart k z) = W := congrArg _ hch
  rw [h₅, h₇]
  rw [hk] at h₆
  have h₈ : (𝔸).eps i * |(𝔸).seedInnerGraphWord (T.rise ε₀) hs.coeff.speed (hs.graph.seedInnerTrace w) v k Q| ≤ 1 := by
    have hvs : v ∈ s := hfin.mem_toFinset.mpr hv
    have hwt := (𝔸).one_le_wt hQ
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hε.le) (hsmall i hi' Q.1.1 (by rw [← hk, ← (𝔸).lo_eq]; exact hQ.1.1.1) hQ.1.1.2)
    refine (hb v k Q hQ).trans ?_
    exact mul_le_mul (Finset.single_le_sum (fun v _ ↦ hB v) hvs)
      (pow_le_pow_right₀ hwt (Finset.single_le_sum (fun v _ ↦ Nat.zero_le (b v)) hvs)) (pow_nonneg (zero_le_one.trans hwt) _) hBs
  have hp : 0 < ((𝔸).eps i ^ 2) ^ v.length := by positivity
  have h₉ : ((𝔸).eps i ^ 2) ^ n ≤ ((𝔸).eps i ^ 2) ^ v.length :=
    pow_le_pow_of_le_one (by positivity) (pow_le_one₀ hε.le hε₁) hv
  have h₁₀ : (𝔸).eps i ^ (2 * n + 1) * |W| ≤ 1 := by
    calc _ ≤ (𝔸).eps i * (((𝔸).eps i ^ 2) ^ v.length * |W|) := by
          rw [pow_succ', pow_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₉ (abs_nonneg _)) hε.le
      _ = (𝔸).eps i * |((𝔸).eps i ^ 2) ^ v.length * W| := by rw [abs_mul, abs_of_pos hp]
      _ ≤ 1 := by
          rw [h₆]
          exact h₈
  rw [← one_div, le_div_iff₀' (by positivity)]
  exact h₁₀

/-- Sections 4.2, 6.2 and 6.3: the words of the comparison potential at the points of the graphs are
of polynomial size, for all small `ε`, uniformly in the exponent. The point `z` over the sphere lies
on the moving graph over the point `Q` of the chart. The power of `ε⁻¹` depends on the order `n`
alone. -/
theorem exists_seedInnerReference_word_le (hℓ : 0 < seedTaperEll N Λ aStar) (n : ℕ) :
    ∃ ε₁ > (0 : ℝ), ∀ i, (𝔸).eps i ≤ ε₁ → ∀ J : ℝ, (𝔸).eps i * J = (𝔸).radius i →
      ∀ k, (𝔸).base k = i → ∀ Q ∈ (𝔸).dom k, ∀ z ∈ (𝔸).seedInnerDom k univ, ‖z.2.2‖ = 1 →
        (𝔸).seedInnerChart k z = hs.graph.map k Q → ∀ v : List MixedLetter, v.length ≤ n →
          |dampingAmbientWord J (H.seedInnerReference hs hw i) v z| ≤ ((𝔸).eps i ^ (2 * n + 2))⁻¹ := by
  obtain ⟨C, hC, η, hη, hin⟩ := H.exists_seedInnerInward_word_le hℓ n
  obtain ⟨ε₃, hε₃, hlay⟩ := H.exists_layer_word_le hs hw n
  refine ⟨min η (min ε₃ (1 / (C + 1))), by positivity, ?_⟩
  intro i hi' J hJ k hk Q hQ z hz hz₁ hch v hv
  have hε := (𝔸).eps_pos i
  have hε₁ := (𝔸).eps_le_one i
  have h₁ := hi'.trans (min_le_left _ _)
  have h₃ := hi'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have h₄ := hi'.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hκ : z.1 = hs.graph.height k Q := congrArg (fun p : Lift ↦ p.1.1) hch
  have hκ₁ : |z.1 - 1| ≤ i.1.eps := by
    rw [hκ]
    have := H.abs_seedInner_height_sub_one_le hs hQ
    rwa [hk] at this
  have hspec := hs.graph.seedInnerLayer_spec hs.speed_le hw i
  have hsum : dampingAmbientWord J (H.seedInnerReference hs hw i) v z = dampingAmbientWord J (H.seedInnerInward i.1) v z +
      dampingAmbientWord J (hs.graph.seedInnerLayer hs.speed_le hw i) v z :=
    congrFun (outerExactWord_add (J := J) (H.contDiff_seedInnerInward hℓ i.1) hspec.1 v) z
  have hi₁ : |dampingAmbientWord J (H.seedInnerInward i.1) v z| ≤ C * ((𝔸).eps i ^ n)⁻¹ :=
    hin i.1 J h₁ hJ v hv z.1 hκ₁ z.2.1 ⟨z.2.2, mem_sphere_zero_iff_norm.mpr hz₁⟩
  have hl₁ := hlay i h₃ J hJ k hk Q hQ z hz hz₁ hch v hv
  rw [hsum]
  refine (abs_add_le _ _).trans ((add_le_add hi₁ hl₁).trans ?_)
  have hCε : (𝔸).eps i * (C + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp h₄
  have h₆ : ((𝔸).eps i ^ n)⁻¹ ≤ ((𝔸).eps i ^ (2 * n + 1))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_of_le_one hε.le hε₁ (by omega))
  calc _ ≤ (C + 1) * ((𝔸).eps i ^ (2 * n + 1))⁻¹ := by
        rw [add_mul, one_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left h₆ hC) le_rfl
    _ = ((𝔸).eps i * (C + 1)) * ((𝔸).eps i ^ (2 * n + 2))⁻¹ := by
        have hne := hε.ne'
        field_simp
        ring
    _ ≤ 1 * ((𝔸).eps i ^ (2 * n + 2))⁻¹ := mul_le_mul_of_nonneg_right hCε (by positivity)
    _ = _ := one_mul _

end SeedTaperHistory

end NLW
