module

public import NLW.Acoustic.OuterSlowCoefWords
public import NLW.Acoustic.OuterSlowCoefBall
public import NLW.Acoustic.OuterExactCaps
import NLW.Acoustic.ShiftedPhysicalCompletion
import NLW.Acoustic.ShiftedCompletedMass
import all NLW.Acoustic.OuterDampingAmbient
import all NLW.Acoustic.FinitePhysicalFrames
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # The coefficient estimates at a point of the slow region

(6.9) (Section 6.3) on the slow disks, in the form `OuterExactPointBounds .outgoing` which
`outerExactComparison_of_pointBounds` consumes at every point of the slab. The hypotheses concern
the words of the background at the point: the geometric entries agree with those of the graph `κ = 1
- s + ε² c₀` up to a power of `ε`, and the time entry, the reaction entry and the model residual
have weighted word estimates. There are also pointwise bounds of the height speed, the velocity and
the time entry.
-/

public section

open Set
open scoped ContDiff Matrix Topology

namespace NLW

local notation "E" => (ℝ × ℝ) × Space
local notation "Phys" => AcousticPhysicalSectionPoint
local notation "Bg" => FiniteAcousticBackground
local notation "MixedLetter" => AcousticMixedLetter
local notation "ω" => mixedWordWeight

/-- The frame of a cap at a point of the cap completes the kernel row to an orthonormal frame. -/
theorem outerSlowFrame_capBackground (pole y : UnitSphere) {r : ℝ}
    (hy : (y : Space) ∈ acousticSphericalCap pole r) (B : AcousticPhysicalBackgroundPoint) :
    OuterSlowFrame (acousticCapBackground pole (y : Space) B) := by
  let b := acousticCapBasis pole y hy
  have hb : b 0 = (y : Space) := acousticCapBasis_apply pole y hy 0
  have hX : acousticCapRotationCoordinates pole (y : Space) =
      acousticOuterRotationCoordinates (y : Space) b := by
    ext i j
    simp only [acousticCapRotationCoordinates, acousticOuterRotationCoordinates, Matrix.of_apply, b,
      acousticCapBasis_apply, Fin.cases_succ]
  have hn : shiftedRotationKernel (y : Space) ⬝ᵥ shiftedRotationKernel (y : Space) = 1 := by
    have h : ‖(y : Space)‖ ^ 2 = 1 := by
      rw [show ‖(y : Space)‖ = 1 from mem_sphere_zero_iff_norm.mp y.2, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
    simp only [Real.norm_eq_abs, sq_abs] at h
    rw [dotProduct, Fin.sum_univ_three]
    change (y : Space) 2 * (y : Space) 2 + (y : Space) 0 * (y : Space) 0 +
      (y : Space) 1 * (y : Space) 1 = 1
    linarith only [h]
  change (acousticCapRotationCoordinates pole (y : Space)).transpose *
    acousticCapRotationCoordinates pole (y : Space) + _ = 1
  rw [hX]
  exact finite_graph_tangent_gram_add_kernel _ _ (acoustic_outer_rotation_coordinates_row_gram hb) hn
    (acoustic_outer_rotation_coordinates_kernel _ _)

private theorem principal_mono {ε α L C s s₀ : ℝ} {p : FiniteAcousticPoint} (hs : s₀ ≤ s)
    (h : FiniteAcousticOutgoingSlowPrincipalBounds .outgoing ε α L 0 C s p) :
    FiniteAcousticOutgoingSlowPrincipalBounds .outgoing ε α L 0 C s₀ p :=
  ⟨(by linarith only [hs] : s₀ / 3 ≤ s / 3).trans h.1, h.2⟩

/-- (6.9) at a point of the slow region, in the form `OuterExactPointBounds`. For every order `M`
and power `q` there is `p₀` such that, for `p ≥ p₀` and `a ≥ 4`, there are `N` and `ε₀` as follows.
Let `ε < ε₀`, `|α| ≤ ε ^ N`, `|L| ≤ 1`, `ε⁻¹ ≤ J`, `ε ^ 2 ≤ s ≤ 2` and `s₀ ≤ s`. Let `F` be a smooth
background with orthonormal rotation frame. At the point `e` its words through order `M` are at most
`ε ^ (-q)` and within `ε ^ N` of those of its flat part, the height speed is in `[1 / 2, 4]`, the
velocity is at least `3 / 4`, and the time entry `A` is in `[s / 2, 4]`. If the weighted words of
`A` of positive order are at most `C₁ ε ^ (9 / 4)`, those of the reaction entry at most `C₁`, and
the words of the model residual at most `ε ^ (a + 1)`, then the bounds hold at `e` with a constant
depending on `C₁` and `Ω` only, the lower bound `s / 4` of the time matrix, the radius `ε ^ p` and
the forcing bound `ε ^ a`. -/
theorem exists_outerSlow_pointBounds (Ω : ℝ × ℝ) (M q : ℕ) :
    ∃ p₀ : ℕ, ∀ p ≥ p₀, ∀ a ≥ 4, ∃ (N : ℕ) (ε₀ : ℝ), 0 < ε₀ ∧ ε₀ ≤ 1 / 5 ∧
      ∀ {ε α L J C₁ s s₀ : ℝ} {F : ℝ × E → Bg} {e : ℝ × E},
      0 < ε → ε < ε₀ → |α| ≤ ε ^ N → |L| ≤ 1 → ε⁻¹ ≤ J → 0 ≤ C₁ → ε ^ 2 ≤ s → s ≤ 2 → s₀ ≤ s →
      ContDiff ℝ ∞ F → (∀ z, OuterSlowFrame (F z)) →
      let b := fun p ↦ dampingAmbientWord J F p e
      let lam := ε ^ (1 / 2 : ℝ)
      let tau := ε ^ (9 / 4 : ℝ)
      (∀ w, w.length ≤ M → ‖b w‖ ≤ (ε ^ q)⁻¹) →
      1 / 2 ≤ (F e).1.1.1.1 → (F e).1.1.1.1 ≤ 4 → 3 / 4 ≤ (F e).2.1.1.1 →
      s / 2 ≤ outerSlowTimeEntry (F e) → outerSlowTimeEntry (F e) ≤ 4 →
      (∀ w, w.length ≤ M → ‖b w - outerSlowFlatWord b w‖ ≤ ε ^ N) →
      (∀ w, 0 < w.length → w.length ≤ M →
        ω lam tau w * |dampingAmbientWord J (fun z ↦ outerSlowTimeEntry (F z)) w e| ≤ C₁ * tau) →
      (∀ w, w.length ≤ M →
        ω lam tau w * |dampingAmbientWord J (fun z ↦ outerSlowReactionEntry (F z)) w e| ≤ C₁) →
      (∀ w, w.length ≤ M →
        |dampingAmbientWord J (fun z ↦ outerSlowModelEntry L (F z)) w e| ≤ ε ^ (a + 1)) →
      OuterExactPointBounds .outgoing M ((1 + ‖Ω‖) * (C₁ + 2)) (s / 4) (ε ^ p)⁻¹ lam tau ε (ε ^ p)
        (ε ^ a) s₀ 1 ε α L J Ω b := by
  obtain ⟨K, ε₁, hε₁₀, hε₁₄, hball⟩ := exists_outerSlow_ball Ω (M + 1) q
  refine ⟨K + 5 + q, fun p hp a ha ↦ ?_⟩
  obtain ⟨N, ε₂, hε₂₀, -, hwords⟩ := exists_outerSlow_words Ω M q ha
  refine ⟨N + (K + 5), min ε₁ (min ε₂ (1 / 5)), by positivity, (min_le_right _ _).trans
    (min_le_right _ _), ?_⟩
  intro ε α L J C₁ s s₀ F e hε hεm hα hL hJ hC₁ hs hs₂ hs₀ hF hX b lam tau hbq hd hd₄ hR hA hA₄ hnear hAw
    hcw hrw
  have hεm₁ := hεm.trans_le (min_le_left _ _)
  have hεm₂ := hεm.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hε₅ : ε ≤ 1 / 5 := (hεm.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
  have hε₁ : ε ≤ 1 := hε₅.trans (by norm_num)
  have hpow {m n : ℕ} (h : m ≤ n) : ε ^ n ≤ ε ^ m := pow_le_pow_of_le_one hε.le hε₁ h
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hwords (J := J) (F := F) (e := e) hε hεm₂
    (hα.trans (hpow (Nat.le_add_right _ _))) hL hJ hC₁ hF hX hbq hd (by linarith only [hR])
    (fun w hw ↦ (hnear w hw).trans (hpow (Nat.le_add_right _ _))) hAw hcw hrw
  have hnear₀ : ‖F e - outerSlowFlatten (F e)‖ ≤ ε ^ (K + 5) := by
    have h := hnear [] (Nat.zero_le _)
    rw [outerSlowFlatWord_nil] at h
    exact h.trans (hpow (Nat.le_add_left _ _))
  have hb₀ := hball (β := F e) hε hεm₁ (hα.trans (hpow (Nat.le_add_left _ _))) hL
    (hbq [] (Nat.zero_le _)) hd hR hnear₀
  have hr : ε ^ p ≤ ε ^ (K + 5) := hpow (by omega)
  have hΛ {n : ℕ} (hn : n ≤ p) : (ε ^ n)⁻¹ ≤ (ε ^ p)⁻¹ := inv_anti₀ (pow_pos hε p) (hpow hn)
  have hRne : (F e).2.1.1.1 ≠ 0 := ((by norm_num : (0 : ℝ) < 3 / 4).trans_le hR).ne'
  have hmp (v : AcousticOuterFirstJet × AcousticOuterSecondJet) (u : Fin 6 → ℝ) (hv : ‖v‖ ≤ ε ^ p)
      (hu : ‖u‖ ≤ ε ^ p) := outerSlow_mass_principal (α := α) (Ω := Ω)
    (p := (F e + outerExactShift v, u)) hε hε₅ hs hs₂ (hX e) hRne hA hA₄ (by
      change |(F e).1.1.1.1 + 0| ≤ 4
      rw [add_zero, abs_le]
      constructor <;> linarith only [hd, hd₄]) (hb₀ v u (hv.trans hr) (hu.trans hr)).2.2
  exact ⟨fun w hw ↦ (hbq w hw).trans (hΛ (by omega)), h₁, h₂, h₃, h₄, h₅, h₆,
    fun v u hv hu ↦ (hb₀ v u (hv.trans hr) (hu.trans hr)).1,
    fun v u hv hu i hi ↦ ((hb₀ v u (hv.trans hr) (hu.trans hr)).2.1 i hi).trans (hΛ (by omega)),
    fun v u hv hu ↦ (hmp v u hv hu).1, fun v u hv hu ↦ principal_mono hs₀ (hmp v u hv hu).2⟩

end NLW
