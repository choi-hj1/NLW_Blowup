module

public import NLW.Radial.DirectionalBasicBall
public import NLW.Radial.DirectionalBasicTangential
public import NLW.Radial.SmallProductBoundOuterEstimate

import all NLW.Radial.SmallProductBoundOuter
import all NLW.Radial.SmallProductBoundOuterEstimate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The outer half of the small operator with the directional averages

Proposition 5.3(ii). The part `Π_τ χ E Π_τ` of the small operator with the directional averages
vanishes for `κ ≥ 1.4 K` when `|τ| ≤ 1`. Its derivatives of order at most `m - 1`, and its
commutators with `θ ^ l ∂_x ^ l Y ^ b`, `l + |b| ≤ m`, in the norm over `x_- ≤ x`, `κ ≤ 1.4 K`, are
bounded by the size of the coefficients times the outer norm of order `m` of the field plus the
square root of its energy of order `m` on the ball, with a polynomial loss, for `|τ| ≤ 1/100` and
under the product estimates for the coefficients.
-/

public section

open Finset MeasureTheory Set
open scoped ContDiff ENNReal

namespace NLW

local notation "Cell" => (ℝ × ℝ) × Space
local notation "Outer" => ℝ × Cell
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Ball" => joinedSmoothAlgebra Cell
local notation "Letters" => Fin 2 ⊕ Fin 3
local notation "Frame" => Option (Option (Fin 3))

namespace JoinedParams

variable {q : JoinedParams}

/-- The outer half of the small operator with the directional averages in terms of the calculus. -/
theorem directionalBasic_outerPart_eq {d : JoinedOuterCalculus Letters Smooth}
    (hd : ∀ k, d.frame k = (q.outerField k).toLinearMap) (E : JoinedSmallOperator) (τ : ℝ) (F :
        Smooth) :
    q.directionalOuterPart E τ F = smallOuterAverage (directionalTangentialAverage q.S q.Ω τ) τ
      (d.smallOperator (fun k n => q.innerCutoff * E.outer₂ k n) (fun k => q.innerCutoff * E.outer₁
          k)
        (q.innerCutoff * E.outer₀)
          (smallOuterAverage (directionalTangentialAverage q.S q.Ω τ) τ F)) := by
  have h : q.smallOuter E = d.smallOperator E.outer₂ E.outer₁ E.outer₀ := by
    simp only [smallOuter, JoinedOuterCalculus.smallOperator, hd]
  rw [← JoinedOuterCalculus.mul_smallOperator, ← h]
  rfl

/-- For `|τ| ≤ 1` the outer half vanishes for `κ ≥ 1.4 K`. -/
theorem directionalBasic_outerPart_eq_zero (hq : JoinedLinearOrderRange q) (E :
    JoinedSmallOperator) {τ : ℝ}
    (hτ : |τ| ≤ 1) (F : Smooth) {z : Outer} (hz : q.smallEnd ≤ z.1) :
    (q.directionalOuterPart E τ F : Outer → ℝ) z = 0 := by
  have hT := hq.directionalAverage none τ
  refine (smallOuterAverage_congr hT hτ (x₁ := z.1) (x₂ := z.1) (u := q.innerCutoff *
    q.smallOuter E (directionalOuterAverage q.S q.Ω τ F)) (u' := 0) (fun w hw => ?_)
      ⟨le_rfl, le_rfl⟩).trans (by rw [map_zero]; rfl)
  have h₁ : q.ε * (q.smallEnd - 1) ≤ q.ε * w.1 :=
    mul_le_mul_of_nonneg_left (by linarith only [hz, hw.1]) q.eps_pos.le
  rw [mul_sub, q.eps_mul_smallEnd] at h₁
  have h₂ : (q.innerCutoff : Outer → ℝ) w = 0 :=
    joinedShellErrorCutoff_eq_zero q.K_pos (by linarith only [h₁, hq.four_le_K, hq.eps_le])
  change (q.innerCutoff : Outer → ℝ) w * _ = 0
  rw [h₂, zero_mul]

/-- For `|τ| ≤ 1/100` the outer half of the small operator on a field which vanishes for
`κ ≥ 0.8 K` vanishes for `κ ≥ K`. -/
theorem directionalBasic_outerPart_theta_eq_zero (hq : JoinedLinearOrderRange q) (E :
    JoinedSmallOperator) {τ : ℝ}
    (hτ : |τ| ≤ 1 / 100) {F : Smooth}
    (hF : ∀ z : Outer, 4 / 5 * q.K ≤ 1 + q.ε * z.1 → (F : Outer → ℝ) z = 0) {z : Outer}
    (hz : q.right ≤ z.1) : (q.directionalOuterPart E τ F : Outer → ℝ) z = 0 := by
  have hT := hq.directionalAverage none τ
  have hτ₁ : |τ| ≤ 1 := hτ.trans (by norm_num)
  have hK := hq.four_le_K
  have hε := hq.eps_le
  have hε₀ := q.eps_pos
  -- the average of the field vanishes for `x ≥ x_c - 2`
  have h₁ : JoinedRadialSupport (Iic (q.right - 2)) (directionalOuterAverage q.S q.Ω τ F) := by
    intro w hw
    have hw' : q.right - 2 < w.1 := not_le.1 hw
    refine (smallOuterAverage_congr hT hτ₁ (x₁ := w.1) (x₂ := w.1) (u := F) (u' := 0)
      (fun v hv => ?_) ⟨le_rfl, le_rfl⟩).trans (by rw [map_zero]; rfl)
    have h₂ : q.ε * (q.right - 3) ≤ q.ε * v.1 :=
      mul_le_mul_of_nonneg_left (by linarith only [hw', hv.1]) hε₀.le
    rw [mul_sub, show q.ε * q.right = q.K - 1 from mul_div_cancel₀ _ hε₀.ne'] at h₂
    exact hF v (by linarith only [h₂, hK, hε])
  have hfield (k : Frame) {u : Smooth} (hu : JoinedRadialSupport (Iic (q.right - 2)) u) :
      JoinedRadialSupport (Iic (q.right - 2)) (q.outerField k u) := by
    rcases k with - | - | r
    · exact hu.radial isClosed_Iic
    · intro w hw
      change q.Ω.1 * (joinedSmoothLetter q.S (Sum.inl 0) u : Outer → ℝ) w +
        q.Ω.2 * (joinedSmoothLetter q.S (Sum.inl 1) u : Outer → ℝ) w = 0
      rw [hu.letter isClosed_Iic q.S _ w hw, hu.letter isClosed_Iic q.S _ w hw, mul_zero, mul_zero,
        add_zero]
    · exact hu.letter isClosed_Iic q.S _
  have h₂ : JoinedRadialSupport (Iic (q.right - 2))
      (q.smallOuter E (directionalOuterAverage q.S q.Ω τ F)) := by
    have hmem (u : Smooth) (e : Smooth) (hu : JoinedRadialSupport (Iic (q.right - 2)) u) :
        JoinedRadialSupport (Iic (q.right - 2)) (e * u) := fun w hw => by
      change (e : Outer → ℝ) w * (u : Outer → ℝ) w = 0
      rw [hu w hw, mul_zero]
    intro w hw
    have h : q.smallOuter E (directionalOuterAverage q.S q.Ω τ F) =
        ∑ k, ∑ n, E.outer₂ k n * q.outerField k (q.outerField n (directionalOuterAverage q.S q.Ω τ
            F)) +
          ∑ k, E.outer₁ k * q.outerField k (directionalOuterAverage q.S q.Ω τ F) +
            E.outer₀ * directionalOuterAverage q.S q.Ω τ F := by
      simp [smallOuter]
    rw [h]
    change ((∑ k, ∑ n, E.outer₂ k n * q.outerField k (q.outerField n
      (directionalOuterAverage q.S q.Ω τ F)) : Smooth) : Outer → ℝ) w + ((∑ k, E.outer₁ k *
        q.outerField k (directionalOuterAverage q.S q.Ω τ F) : Smooth) : Outer → ℝ) w + _ = 0
    rw [AddSubmonoidClass.coe_finsetSum, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply,
      Finset.sum_apply, Finset.sum_eq_zero fun k _ => ?_, Finset.sum_eq_zero fun k _ => ?_,
      hmem _ _ h₁ w hw, add_zero, add_zero]
    · exact hmem _ _ (hfield k h₁) w hw
    · rw [AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
      exact Finset.sum_eq_zero fun n _ => hmem _ _ (hfield k (hfield n h₁)) w hw
  refine (smallOuterAverage_congr hT hτ₁ (x₁ := z.1) (x₂ := z.1) (u := q.innerCutoff *
    q.smallOuter E (directionalOuterAverage q.S q.Ω τ F)) (u' := 0) (fun w hw => ?_)
      ⟨le_rfl, le_rfl⟩).trans (by rw [map_zero]; rfl)
  change _ * (q.smallOuter E (directionalOuterAverage q.S q.Ω τ F) : Outer → ℝ) w = 0
  rw [h₂ w fun h => ?_, mul_zero]
  have h₃ : w.1 ≤ q.right - 2 := h
  linarith only [h₃, hw.1, hz]

end JoinedParams

/-- The bound of the outer half of the small operator with the directional averages on a joined
field `(g, F)`, for `|τ| ≤ 1/100` and coefficients with the product estimates with bound `η`: its
derivatives and commutators are at most `C ε⁻¹ ^ c η` times the sum of the norm of order `m` of `F`
on the outer interval and the bound `X` of the square root of the energy of order `m` of `g` on the
ball. The numbers `c, C` depend on `m`, the number of directions and `Ω₀`. -/
theorem exists_directionalBasic_outerPart_le (T : Type*) [Fintype T] (m : ℕ) {Ω₀ : ℝ} (hΩ₀ : 0 ≤
    Ω₀) :
    ∃ (c : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ {q : JoinedParams}, SmallTransferRange m q →
      JoinedLinearOrderRange q → ∀ {t : T → ℝ × ℝ} {d : JoinedOuterCalculus (T ⊕ Fin 3) Smooth}
      {d' : JoinedOuterCalculus Letters Smooth} {ι : T ⊕ Fin 3 → Letters},
      SmallJoinedCalculus q Ω₀ t d d' ι → ∀ (i : Option UnitSphere) {η τ : ℝ}, 0 ≤ η →
      |τ| ≤ 1 / 100 → ∀ {E : JoinedSmallOperator},
      E.OuterForall (fun e => ∀ b, SmallOuterCoefficient d' q.S (q.continuous_outerWeight i) m η
        q.left b e) →
      ∀ {g : Ball} {F : Smooth}, g ∈ smallBallPeriodic → F ∈ smallPeriodic →
      (∀ z ∈ joinedLinearOrderLocus q.overlap, (F : Outer → ℝ) z = (q.transition g : Outer → ℝ) z) →
      ∀ {X : ℝ}, 0 ≤ X →
        smallBallEnergy t q.Ω (q.ballWeight i) q.xiCut m g ≤ ENNReal.ofReal (X ^ 2) →
      (∀ n (w : List (T ⊕ Fin 3)), n + w.length < m →
        smallSeminorm q.S q.left q.smallEnd (q.continuous_outerWeight i)
          (d.D n (d.W w (q.directionalOuterPart E τ F))) ≤
            C * q.ε⁻¹ ^ c * η * (d.orderNorm (q.orderOuter i) m F + X)) ∧
      ∀ l (w : List (T ⊕ Fin 3)), l + w.length ≤ m →
        smallSeminorm q.S q.left q.smallEnd (q.continuous_outerWeight i)
          (d.θ ^ l * d.D l (d.W w (q.directionalOuterPart E τ F)) -
            q.directionalOuterPart E τ (d.θ ^ l * d.D l (d.W w F))) ≤
              C * q.ε⁻¹ ^ c * η * (d.orderNorm (q.orderOuter i) m F + X) := by
  obtain ⟨C₁, hC₁, h₁⟩ := exists_smallOuter_averaged_estimate m (C_T := 3) (by norm_num) hΩ₀
  obtain ⟨C₂, hC₂, h₂⟩ := exists_smallOuterCoefficient_cut m
  obtain ⟨c, C₃, hC₃, h₃⟩ := exists_orderNorm_window_le T m hΩ₀
  refine ⟨c, C₁ * C₂ * (1 + C₃), by positivity, ?_⟩
  intro q hq hrange t d d' ι hd i η τ hη hτ E hE g F hg hF hgF X hX hen
  have ht : 1 ≤ q.ε⁻¹ := (one_le_inv₀ q.eps_pos).2 q.eps_lt_one.le
  have hp : 1 ≤ q.ε⁻¹ ^ c := one_le_pow₀ ht
  have hcut {e : Smooth} (he : ∀ b, SmallOuterCoefficient d' q.S (q.continuous_outerWeight i) m η
      q.left b e) (b : ℝ) : SmallOuterCoefficient d' q.S (q.continuous_outerWeight i) m (C₂ * η)
        q.left b (q.innerCutoff * e) := h₂ q hd.outer (he b)
  obtain ⟨hA, hB⟩ := h₁ hd.outer q.eps_pos q.eps_lt_one.le (q.continuous_outerWeight i)
    (hrange.directionalAverage i τ) (δ := 1 / 100) (by norm_num) hτ (a := q.left) (b := q.smallEnd)
    (η := C₂ * η) (by positivity) (e₂ := fun k n => q.innerCutoff * E.outer₂ k n)
    (e₁ := fun k => q.innerCutoff * E.outer₁ k) (e₀ := q.innerCutoff * E.outer₀)
    (fun k n => hcut (hE.1 k n) _) (fun k => hcut (hE.2.1 k) _) (hcut hE.2.2 _) hF
  -- the norm on the longer interval
  set Y := d.orderNorm (q.orderOuter i) m F with hY
  have hY₀ : 0 ≤ Y := JoinedOuterCalculus.orderNorm_nonneg _ _ _ _
  have hnorm : d'.orderNorm (smallSeminorm q.S q.left (q.smallEnd + 2 * (1 / 100))
      (q.continuous_outerWeight i)) m F ≤ (1 + C₃) * q.ε⁻¹ ^ c * (Y + X) := by
    rw [hd.widening.orderNorm]
    refine (d.orderNorm_le_add (N₁ := q.orderOuter i) (N₂ := smallSeminorm q.S q.right
      (q.smallEnd + 2 * (1 / 100)) (q.continuous_outerWeight i))
        (fun f => smallSeminorm_le_add _ f) m F).trans ?_
    have h₄ := h₃ hq hd.directions hd.letters isOpen_Ioo q.overlap_subset_clampInterval
      (q.right_le_smallEnd.trans (by norm_num)) (JoinedParams.Icc_smallEnd_subset hrange) i hg hgF
        hX hen
    refine (add_le_add le_rfl h₄).trans ?_
    have h₅ : 0 ≤ q.ε⁻¹ ^ c := zero_le_one.trans hp
    have h₆ : Y ≤ q.ε⁻¹ ^ c * Y := le_mul_of_one_le_left hY₀ hp
    have h₇ : 0 ≤ C₃ * q.ε⁻¹ ^ c * Y := by positivity
    have h₈ : 0 ≤ q.ε⁻¹ ^ c * X := mul_nonneg h₅ hX
    linarith only [h₆, h₇, h₈, show (1 + C₃) * q.ε⁻¹ ^ c * (Y + X) = q.ε⁻¹ ^ c * Y +
      q.ε⁻¹ ^ c * X + C₃ * q.ε⁻¹ ^ c * Y + C₃ * q.ε⁻¹ ^ c * X by ring]
  have hfin {Z : ℝ} (hZ : Z ≤ (1 + C₃) * q.ε⁻¹ ^ c * (Y + X)) : C₁ * (C₂ * η * Z) ≤
      C₁ * C₂ * (1 + C₃) * q.ε⁻¹ ^ c * η * (Y + X) := by
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hZ (by positivity)) hC₁).trans
      (le_of_eq ?_)
    ring
  refine ⟨fun n w hw => ?_, fun l w hw => ?_⟩
  · have h := hA n (w.map ι) (by rwa [List.length_map])
    rw [← JoinedParams.directionalBasic_outerPart_eq hd.frame, hd.widening.W, hd.widening.D] at h
    exact h.trans (hfin hnorm)
  · have h := hB l (w.map ι) (by rwa [List.length_map])
    rw [← JoinedParams.directionalBasic_outerPart_eq hd.frame, ←
        JoinedParams.directionalBasic_outerPart_eq hd.frame,
      hd.widening.W, hd.widening.W, hd.widening.D, hd.widening.theta] at h
    exact h.trans (hfin hnorm)

end NLW
