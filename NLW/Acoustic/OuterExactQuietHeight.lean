module

public import NLW.Acoustic.OuterExactQuietCubic
public import NLW.Acoustic.OuterExactQuietPrimitive
public import NLW.Acoustic.OuterExactQuietSet
public import NLW.Acoustic.OuterExactGraph
public import NLW.Acoustic.OuterChartRefFlatHeight
import all NLW.Acoustic.OuterExactGraph
import NLW.Acoustic.OuterChartRefWords
import NLW.Acoustic.OuterExactOutgoing
import NLW.Acoustic.OuterExactWords
import NLW.Acoustic.OuterSlowChain
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The graphs are simple between the packets

Lemma 4.2(iii): between the packets the graph is `1 - s + ε² c₀` up to `O(ε^∞)` with derivatives.
The graphs used here are those of (4.8) with an additional small correction for `r < 0`, `r = s /
ε²`. The difference is `ε² Q^out(s) + ε³ B₁` minus this correction. The first term vanishes
identically near the points away from the packets, because the characteristics move the position by
at most two, the second one is smaller than every power of `ε`, and the correction has the cutoff
zero for `s ≥ 0`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "MixedLetter" => AcousticMixedLetter
local notation "Phys" => AcousticPhysicalSectionPoint

/-- The condition depends on the height near the point only. -/
theorem OuterChartRefFlatHeight.outerExactQuiet_congr {ε c₀ J : ℝ} {n N : ℕ} {height height' : Phys → ℝ}
    {t : ℝ} {θ : Angles} {y : UnitSphere} (h : OuterChartRefFlatHeight ε c₀ J n N height t θ y)
    (he : height' =ᶠ[𝓝 (t, (θ, (y : Space)))] height) :
    OuterChartRefFlatHeight ε c₀ J n N height' t θ y := fun w hw ↦ by
  have h₁ : (fun z : Phys ↦ height' z - (1 - z.1 + ε ^ 2 * c₀)) =ᶠ[𝓝 (t, (θ, (y : Space)))]
      fun z ↦ height z - (1 - z.1 + ε ^ 2 * c₀) := by
    filter_upwards [he] with z hz
    rw [hz]
  rw [(outerExactWord_congr h₁ w).self_of_nhds]
  exact h w hw

/-- The words of a multiple. -/
private theorem word_const_mul {J c : ℝ} {F : Phys → ℝ} (hF : ContDiff ℝ ∞ F) (w : List MixedLetter)
    (z : Phys) : dampingAmbientWord J (fun z ↦ c * F z) w z = c * dampingAmbientWord J F w z :=
  outerChartRefWord_clm (c • ContinuousLinearMap.id ℝ ℝ) (Eventually.of_forall fun _ ↦ hF.contDiffAt) w

/-- The graph of (4.8), with the additional correction for `r < 0`, at a point near which `Q^out`
vanishes: it is simple up to `ε ^ N` if the words of `B₁` and of the correction are small. For `s >
0` nothing is assumed about the correction. -/
theorem outerExactQuiet_flatHeight {ε c₀ J b b' : ℝ} {n N : ℕ} {Q : Phys → ℝ} {Hs : Angles × Space → ℝ}
    {e : Phys → ℝ} (hs : ContDiff ℝ ∞ Hs) (he : ContDiff ℝ ∞ e) {t : ℝ} {θ : Angles} {y : UnitSphere}
    (hQ : ∀ᶠ x : Phys in 𝓝 (t, (θ, (y : Space))), Q x = 0)
    (hH : ∀ w : List MixedLetter, w.length ≤ n →
      |dampingAmbientWord J (fun z : Phys ↦ Hs z.2) w (t, (θ, (y : Space)))| ≤ b)
    (hb' : 0 ≤ b') (hcut : 0 < t ∨ ∀ w : List MixedLetter, w.length ≤ n →
      |dampingAmbientWord J (fun z : Phys ↦ outerExactGraphCutoff ε z.1 * e z) w (t, (θ, (y : Space)))| ≤ b')
    (hε : 0 ≤ ε) (hb : ε ^ 3 * b + ε ^ 4 * b' ≤ ε ^ N) :
    OuterChartRefFlatHeight ε c₀ J n N (outerExactGraphHeight ε c₀ Q Hs e) t θ y := by
  intro w hw
  have hF₁ : ContDiff ℝ ∞ fun z : Phys ↦ Hs z.2 := hs.comp contDiff_snd
  have hF₂ : ContDiff ℝ ∞ fun z : Phys ↦ outerExactGraphCutoff ε z.1 * e z :=
    ((contDiff_outerExactGraphCutoff ε).comp contDiff_fst).mul he
  have h₁ : (fun z : Phys ↦ outerExactGraphHeight ε c₀ Q Hs e z - (1 - z.1 + ε ^ 2 * c₀)) =ᶠ[
      𝓝 (t, (θ, (y : Space)))] fun z ↦ ε ^ 3 * Hs z.2 +
        -ε ^ 4 * (outerExactGraphCutoff ε z.1 * e z) := by
    filter_upwards [hQ] with z hz
    unfold outerExactGraphHeight baseFamilyOuterHeight
    rw [hz]
    ring
  rw [(outerExactWord_congr h₁ w).self_of_nhds, outerSlowWord_add (Eventually.of_forall fun z ↦
    ⟨(contDiff_const.mul hF₁).contDiffAt, (contDiff_const.mul hF₂).contDiffAt⟩),
    word_const_mul hF₁, word_const_mul hF₂]
  have h₂ : |dampingAmbientWord J (fun z : Phys ↦ outerExactGraphCutoff ε z.1 * e z) w
      (t, (θ, (y : Space)))| ≤ b' := by
    rcases hcut with ht | h
    · have hc : ContinuousAt (fun z : Phys ↦ z.1) (t, (θ, (y : Space))) := continuousAt_fst
      have h₃ : (fun z : Phys ↦ outerExactGraphCutoff ε z.1 * e z) =ᶠ[𝓝 (t, (θ, (y : Space)))]
          fun z ↦ (0 : ℝ →L[ℝ] ℝ) (Hs z.2) := by
        filter_upwards [hc.eventually (lt_mem_nhds ht)] with z hz
        rw [outerExactGraphCutoff_eq_zero (le_of_lt hz), zero_mul]
        rfl
      rw [(outerExactWord_congr h₃ w).self_of_nhds,
        outerChartRefWord_clm (0 : ℝ →L[ℝ] ℝ) (Eventually.of_forall fun _ ↦ hF₁.contDiffAt), zero_apply,
        abs_zero]
      exact hb'
    · exact h w hw
  refine (abs_add_le _ _).trans (le_trans (add_le_add ?_ ?_) hb)
  · rw [abs_mul, abs_of_nonneg (pow_nonneg hε 3)]
    exact mul_le_mul_of_nonneg_left (hH w hw) (pow_nonneg hε 3)
  · rw [abs_mul, abs_neg, abs_of_nonneg (pow_nonneg hε 4)]
    exact mul_le_mul_of_nonneg_left h₂ (pow_nonneg hε 4)

variable {N Λ : ℕ}

/-- Section 4.5 for the graphs of (4.8) of a history: away from the packets the graph is `1 - s + ε²
c₀` up to `ε ^ A` in all words through order `n`.

Order of the choices: the extension `η₀` of the outgoing profile beyond the transition depends on `N` and
`Λ`; then the history `H` and its traces `T`, the order `n` and the power `A` are given; the bound `ε₀`
comes last and it is uniform in the exponent, in the shift `c₀`, in the evolution parameter `t` and in the
angles.

The height is the one of the exact graph construction with `Q^out` of the packets of `H` and with
the correction `B₁` of `T`, on the sphere of radius `ε J`. The point `v` has distance at least `d /
10 + 3` from all packets. For `t > 0` nothing is assumed about the correction `e`; for `t ≤ 0` the
words of the correction with its cutoff have to be at most `ε ^ A`. -/
theorem exists_outerExactQuiet_flatHeight (hN : 0 < N) (hΛ : 4 ≤ Λ) : ∃ η₀ > (0 : ℝ),
    ∀ {aStar d : ℝ} {r : ℕ} (H : SeedTaperHistory hN hΛ aStar d r), 0 < d →
      ∀ (κ₀ : ℝ) (T : SeedTaperTraces H.family.atlas), H.OuterExactQuietTraces T κ₀ → ∀ n A : ℕ,
        ∃ ε₀ > (0 : ℝ), ∀ (u : H.Index) (J : ℝ), u.eps ≤ ε₀ → u.eps * J = u.radius →
          ∀ {η : ℝ} (hη : 0 < η), η ≤ η₀ → ∀ {Hs : Angles × Space → ℝ} {e : Phys → ℝ} (c₀ : ℝ),
            ContDiff ℝ ∞ Hs → AcousticPhysicalPeriodic (fun z : Phys ↦ Hs z.2) →
            SeedTaperHistory.OuterExactQuietLink T u Hs → ContDiff ℝ ∞ e → ∀ v : UnitSphere,
              (∀ i q, q ∈ (H.packet u).packets i → (d / 10 + 3) / u.radius ≤ dist v q) →
                ∀ (t : ℝ) (θ : Angles), (0 < t ∨ ∀ w : List MixedLetter, w.length ≤ n →
                  |dampingAmbientWord J (fun z : Phys ↦ outerExactGraphCutoff u.eps z.1 * e z) w
                    (t, (θ, (v : Space)))| ≤ u.eps ^ A) →
                  OuterChartRefFlatHeight u.eps c₀ J n A
                    (outerExactGraphHeight u.eps c₀ (outerGlobalPrimitive (H.packet u) u.eps η hη) Hs e)
                      t θ v := by
  obtain ⟨η₀, hη₀, hprim⟩ := exists_outerExactQuiet_outerGlobalPrimitive_eq_zero (N := N) (Λ := Λ) hN (by omega)
  refine ⟨η₀, hη₀, fun {aStar d r} H hd κ₀ T hT n A ↦ ?_⟩
  obtain ⟨δ, hδ, hcub⟩ := SeedTaperHistory.exists_outerExactQuiet_cubic_word_le H hd
  obtain ⟨C, hC, hword⟩ := hcub κ₀ T hT n A
  refine ⟨min δ (1 / (C + 1)), by positivity, ?_⟩
  intro u J hu hJ η hη hηη₀ Hs e c₀ hs hp hlink he v hfar t θ hcut
  have hε := u.eps_pos
  have hε₁ := (H.scales u).eps_le_one
  refine outerExactQuiet_flatHeight hs he (hprim hη hηη₀ (H.packet u) u.eps t θ v hfar)
    (fun w hw ↦ hword u J (hu.trans (min_le_left _ _)) hJ Hs hs (outerExact_dampingPeriodic hp) hlink v hfar w
      hw t θ) (pow_nonneg hε.le A) hcut hε.le ?_
  have h₁ : u.eps * (C + 1) ≤ 1 := by
    have h := hu.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by positivity)] at h
  have h₂ : 0 ≤ u.eps ^ A := pow_nonneg hε.le A
  have h₃ : u.eps ^ 3 ≤ u.eps := pow_le_of_le_one hε.le hε₁ (by norm_num)
  have h₄ : u.eps ^ 4 ≤ u.eps := pow_le_of_le_one hε.le hε₁ (by norm_num)
  calc _ = (u.eps ^ 3 * C + u.eps ^ 4) * u.eps ^ A := by ring
    _ ≤ (u.eps * C + u.eps) * u.eps ^ A := by gcongr
    _ = u.eps * (C + 1) * u.eps ^ A := by ring
    _ ≤ 1 * u.eps ^ A := mul_le_mul_of_nonneg_right h₁ h₂
    _ = _ := one_mul _

/-- Section 4.5, the graph over the slow set. The disks of scale `R` about the points `cen k`
contain the packets in the sense of `OuterExactQuietDisks`. Then the graph is simple over the slow
set up to `ε ^ A` in all words through order `n`, for all graph parameters `t > 0`, and for `t ≤ 0`
if the words of the correction for `r < 0` are at most `ε ^ A`. The bound `ε₀` does not depend on
the disks. -/
theorem exists_outerExactQuiet_flatHeight_slowSet (hN : 0 < N) (hΛ : 4 ≤ Λ) : ∃ η₀ > (0 : ℝ),
    ∀ {aStar d : ℝ} {r : ℕ} (H : SeedTaperHistory hN hΛ aStar d r), 0 < d →
      ∀ (κ₀ : ℝ) (T : SeedTaperTraces H.family.atlas), H.OuterExactQuietTraces T κ₀ → ∀ n A : ℕ,
        ∃ ε₀ > (0 : ℝ), ∀ (u : H.Index) (J : ℝ), u.eps ≤ ε₀ → u.eps * J = u.radius →
          ∀ {κ : Type} [Fintype κ] {R : ℝ} {cen : κ → UnitSphere}, (H.packet u).OuterExactQuietDisks R cen →
          ∀ {η : ℝ} (hη : 0 < η), η ≤ η₀ → ∀ {Hs : Angles × Space → ℝ} {e : Phys → ℝ} (c₀ : ℝ),
            ContDiff ℝ ∞ Hs → AcousticPhysicalPeriodic (fun z : Phys ↦ Hs z.2) →
            SeedTaperHistory.OuterExactQuietLink T u Hs → ContDiff ℝ ∞ e →
              ∀ v ∈ outerExactSlowSet (u.eps * J) R cen,
                ∀ (t : ℝ) (θ : Angles), (0 < t ∨ ∀ w : List MixedLetter, w.length ≤ n →
                  |dampingAmbientWord J (fun z : Phys ↦ outerExactGraphCutoff u.eps z.1 * e z) w
                    (t, (θ, (v : Space)))| ≤ u.eps ^ A) →
                  OuterChartRefFlatHeight u.eps c₀ J n A
                    (outerExactGraphHeight u.eps c₀ (outerGlobalPrimitive (H.packet u) u.eps η hη) Hs e)
                      t θ v := by
  obtain ⟨η₀, hη₀, h⟩ := exists_outerExactQuiet_flatHeight hN hΛ
  refine ⟨η₀, hη₀, fun {aStar d r} H hd κ₀ T hT n A ↦ ?_⟩
  obtain ⟨ε₀, hε₀, h'⟩ := h H hd κ₀ T hT n A
  refine ⟨ε₀, hε₀, fun u J hu hJ κ _ R cen hdisks η hη hηη₀ Hs e c₀ hs hp hlink he v hv t θ hcut ↦ ?_⟩
  rw [hJ] at hv
  exact h' u J hu hJ hη hηη₀ c₀ hs hp hlink he v (hdisks.far hv) t θ hcut

end NLW
