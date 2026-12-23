module

public import NLW.Radial.PrincipalSmallFullAverage
public import NLW.Radial.PrincipalSmallJoinedTest

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The small operator paired with the joined local multiplier

Lemma 5.6, (5.38), for the local multipliers. In the outer variable the joined multiplier is `F_x +
η ∂_Ω F + ε λ F` on the outer interval and the ball test, divided by `ρ_c`, beyond the interface.
Its pairing with `Π_τ (s E) Π_τ F` in the weight `ρ_c` is at most `C δ P N ^ 2`, where `δ` bounds
the coefficients of `E` and their derivatives along `∂ₓ`, `∂_Ω` and the rotations, `P` is a power of
`1 / ε`, and `N` bounds the weighted norms of `F` and its first derivatives. The constant `C`
depends on the profile of the average only. The estimate is uniform in `s ∈ [0, 1]` and in the width
`|τ| ≤ 1`, with zero included.

The theorems allow the weight `ρ` of the representation to be independent of the density `ρ_c`
in the multiplier: `ρ` is smooth, positive, with logarithmic gradient at most `1 / 3`. The pairing
in the weight `ρ_c` is the specialization `ρ = ρ_c`. They assume `SmallBallData`, that `ρ_c` is
smooth with logarithmic gradient at most one, a bound `D` of the derivative of the radial cutoff
and a rotation invariant law of the rotation vectors. Here `P = smallTestBound a₀ D ε`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff InnerProductSpace

namespace NLW

/-- The end `κ = 2 K` of the collar on which the coefficients are extended. The overlap
`JoinedParams.overlap` of the two representations ends at `κ = 3 K / 2`. -/
@[expose] noncomputable def smallCollarEnd (ε : ℝ) : ℝ := (2 * radialCut ε - 1) / ε

/-- The coefficients of the first derivatives in the joined local multiplier. -/
@[expose] noncomputable def smallJoinedCoefficient (ε ℓ α rc : ℝ) (v ξ ψ : ℝ → ℝ) (N : ℕ)
    (ystar : UnitSphere) : SmallDirection → SmallLine → ℝ
  | none => smallSeam (-3 * radialCut ε / ε) (radialOuterCoefficients ε ℓ α v).xc
      (smallCollarEnd ε) (fun _ => 1) fun x y =>
        smallBallRadial ε ℓ α rc v (ballInterfaceRho (E := Space) ε N (ξ rc) y ystar) x
  | some none => smallSeam (-3 * radialCut ε / ε) (radialOuterCoefficients ε ℓ α v).xc
      (smallCollarEnd ε) (radialOuterCoefficients ε ℓ α v).eta fun x y =>
        -(2 / ε ^ 2 * smallBallWeight ε ℓ α rc v ξ ψ N ystar x y)
  | some (some _) => fun _ => 0

/-- The coefficient of the field in the joined local multiplier. -/
@[expose] noncomputable def smallJoinedValue (ε ℓ α rc : ℝ) (v ξ ψ : ℝ → ℝ) (N : ℕ)
    (ystar : UnitSphere) : SmallLine → ℝ :=
  smallSeam (-3 * radialCut ε / ε) (radialOuterCoefficients ε ℓ α v).xc (smallCollarEnd ε)
    (fun _ => ε * (radialOuterCoefficients ε ℓ α v).lam) fun x y =>
      2 / ε * smallBallWeight ε ℓ α rc v ξ ψ N ystar x y

/-- The joined local multiplier applied to a field with derivatives `u`. -/
@[expose] noncomputable def smallJoinedTest (ε ℓ α rc : ℝ) (v ξ ψ : ℝ → ℝ) (N : ℕ)
    (ystar : UnitSphere) (f : SmallLine → ℝ) (u : SmallDirection → SmallLine → ℝ)
    (z : SmallLine) : ℝ :=
  smallJoinedCoefficient ε ℓ α rc v ξ ψ N ystar none z * u none z +
    smallJoinedCoefficient ε ℓ α rc v ξ ψ N ystar (some none) z * u (some none) z +
      smallJoinedValue ε ℓ α rc v ξ ψ N ystar z * f z

section Seam

variable {ε ℓ α a₀ Cρ rc : ℝ} {v ξ q ψ : ℝ → ℝ} {N : ℕ} {ystar : UnitSphere}
  {f : SmallLine → ℝ} {u : SmallDirection → SmallLine → ℝ}

local notation "c" => radialOuterCoefficients ε ℓ α v

private theorem SmallBallData.ends (h : SmallBallData ε ℓ α a₀ Cρ rc v ξ q ψ) :
    -3 * radialCut ε / ε ≤ (c).xc ∧ (c).xc ≤ smallCollarEnd ε :=
  ⟨div_le_div_of_nonneg_right (by linarith only [h.one_le_cut]) h.eps_pos.le,
    div_le_div_of_nonneg_right (by linarith only [h.one_le_cut]) h.eps_pos.le⟩

/-- On the outer interval the joined multiplier is `F_x + η ∂_Ω F + ε λ F`. -/
theorem SmallBallData.joinedTest_outer (h : SmallBallData ε ℓ α a₀ Cρ rc v ξ q ψ)
    {z : SmallLine} (hz : z.1 ∈ Icc (-3 * radialCut ε / ε) (c).xc) :
    smallJoinedTest ε ℓ α rc v ξ ψ N ystar f u z =
      u none z + (c).eta z.1 * u (some none) z + ε * (c).lam * f z := by
  have hb := h.ends.2
  simp only [smallJoinedTest, smallJoinedCoefficient, smallJoinedValue]
  rw [smallSeam_of_le hz hb, smallSeam_of_le hz hb, smallSeam_of_le hz hb, one_mul]

/-- Beyond the interface the joined multiplier is the ball test in the outer variable
divided by the interface density. -/
theorem SmallBallData.joinedTest_ball (h : SmallBallData ε ℓ α a₀ Cρ rc v ξ q ψ)
    {z : SmallLine} (hz : z.1 ∈ Ioc (c).xc (smallCollarEnd ε)) :
    smallJoinedTest ε ℓ α rc v ξ ψ N ystar f u z =
      joinedBallLocalTest ε ((c).P z.1) ((c).P (c).xc)
        (ballInterfaceRho (E := Space) ε N (ξ rc) z.2.2 ystar) rc
        (physicalJoinedClockOfShell ε ℓ α v z.1)
        (localizedBallWeight ε rc N ψ ξ (joinedClockRate ε (radialConjugationB α) ξ
          (fun s => radialA α (v (ξ s)))) ystar (physicalJoinedClockOfShell ε ℓ α v z.1) z.2.2)
        (u none z) (u (some none) z) (f z) := by
  have ha := h.ends.1
  simp only [smallJoinedTest, smallJoinedCoefficient, smallJoinedValue]
  rw [smallSeam_of_lt ha hz, smallSeam_of_lt ha hz, smallSeam_of_lt ha hz, joinedBallLocalTest,
    smallBallRadial, smallBallWeight]
  ring

end Seam

variable {ε ℓ α a₀ Cρ rc : ℝ} {v ξ q ψ : ℝ → ℝ} {N : ℕ} {ystar : UnitSphere} {S : ℝ}
  {Ω Ω' : ℝ × ℝ} {ρ : Space → ℝ} {hρ : ContDiff ℝ ∞ ρ} {hpos : ∀ y, 0 < ρ y}
  {hΛ : ∀ y : UnitSphere, ‖outerLogWeightGradient S ρ y‖ ≤ 1 / 3}

private theorem inner_test_eq {ι X : Type*} [MeasurableSpace X] {μ : Measure X}
    (A : Lp ℝ 2 μ) {K : Finset ι} {C : ℝ} {m : ι → X → ℝ} {m₀ r f : X → ℝ} {u : ι → X → ℝ}
    (hm : ∀ k, SmallBounded (m k) C) (hm₀ : SmallBounded m₀ C)
    (hf : MemLp (fun x => r x * f x) 2 μ) (hu : ∀ k, MemLp (fun x => r x * u k x) 2 μ) :
    ⟪A, (∑ k ∈ K, smallMul μ (hm k) ((hu k).toLp _)) + smallMul μ hm₀ (hf.toLp _)⟫_ℝ =
      ∫ x, A x * (r x * ((∑ k ∈ K, m k x * u k x) + m₀ x * f x)) ∂μ := by
  classical
  have hs : ∀ᵐ x ∂μ, (∑ k ∈ K, smallMul μ (hm k) ((hu k).toLp _) : Lp ℝ 2 μ) x =
      ∑ k ∈ K, r x * (m k x * u k x) := by
    induction K using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Lp.coeFn_zero ℝ 2 μ
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (smallMul μ (hm a) ((hu a).toLp _))
        (∑ k ∈ s, smallMul μ (hm k) ((hu k).toLp _)), ih, smallMul_ae (hm a) ((hu a).toLp _),
        (hu a).coeFn_toLp] with x h₁ h₂ h₃ h₄
      rw [h₁, Pi.add_apply, h₂, h₃, h₄, Finset.sum_insert ha, mul_left_comm]
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hs, Lp.coeFn_add (∑ k ∈ K, smallMul μ (hm k) ((hu k).toLp _))
    (smallMul μ hm₀ (hf.toLp _)), smallMul_ae hm₀ (hf.toLp _), hf.coeFn_toLp] with x h₁ h₂ h₃ h₄
  rw [h₂, Pi.add_apply, h₁, h₃, h₄, ← Finset.mul_sum]
  change (r x * (∑ k ∈ K, m k x * u k x) + m₀ x * (r x * f x)) * A x = _
  ring

/-- The constant of the pairing with the joined local multiplier. -/
@[expose] noncomputable def smallJoinedConstant (k : AcousticAverageProfile) : ℝ :=
  3 * smallRegularConstant (Fintype.card SmallDirection) (1 / 3) 0 (smallFullConstant k) 0

/-- Lemma 5.6, (5.38), for a local multiplier `m₁ F_x + m₂ ∂_Ω F + m₃ F` whose three coefficients
are glued at the interface `s` from two one-sided coefficients. Each of them is bounded by `P` and
Lipschitz with the constant `P`. The operator has averages on its two sides, in the representation
multiplied by `√ρ`. The averages are described by the properties of a regularizer, whose additional
flows are translations of the torus and rotations. The estimate depends on them through the constant
`M` only. -/
theorem small_abs_integral_seam_le {a s b P : ℝ} (ha : a ≤ s) (hb : s ≤ b) (hP : 0 ≤ P)
    {l₁ l₂ l₃ : ℝ → ℝ} {r₁ r₂ r₃ : ℝ → UnitSphere → ℝ} (s₁ : SmallSeamBound S a s b P l₁ r₁)
    (s₂ : SmallSeamBound S a s b P l₂ r₂) (s₃ : SmallSeamBound S a s b P l₃ r₃)
    {κ : Type*} {Z : κ → SmallPointFlow SmallLine (smallLineMeasure S)}
    (hZ : ∀ j, ∃ Ω' o, Z j = smallAuxFlow S Ω' o) {M : ℝ} (hM : 1 ≤ M)
    {Q Q' : Lp ℝ 2 (smallLineMeasure S) →L[ℝ] Lp ℝ 2 (smallLineMeasure S)}
    (hQ : SmallRegularizer (smallOuterGeometry S Ω hρ hpos hΛ).frame (fun j => (Z j).lpFlow)
      {none, some none} M Q Q')
    {e : SmallDirection → SmallDirection → SmallLine → ℝ} {d : SmallDirection → SmallLine → ℝ}
    {c₀ : SmallLine → ℝ} {δ : ℝ}
    (he : SmallCoefficientField (smallOuterGeometry S Ω hρ hpos hΛ) e d c₀ δ) (hδ : 0 ≤ δ)
    {f : SmallLine → ℝ} {u : SmallDirection → SmallLine → ℝ}
    {w : SmallDirection → SmallDirection → SmallLine → ℝ}
    (hf : SmallField (smallOuterGeometry S Ω hρ hpos hΛ) f u w) {N₁ : ℝ}
    (hF : ‖hf.memLp.toLp _‖ ≤ N₁) (hu : ∀ i, ‖(hf.memLp_first i).toLp _‖ ≤ N₁) :
    |∫ z, he.averaged Q hf z *
        (Real.sqrt (ρ z.2.2) * (smallSeam a s b l₁ r₁ z * u none z +
          smallSeam a s b l₂ r₂ z * u (some none) z + smallSeam a s b l₃ r₃ z * f z))
          ∂smallLineMeasure S| ≤
      3 * smallRegularConstant (Fintype.card SmallDirection) (1 / 3) 0 M 0 * (δ * P * N₁ ^ 2) := by
  let m : SmallDirection → SmallLine → ℝ
    | none => smallSeam a s b l₁ r₁
    | some none => smallSeam a s b l₂ r₂
    | some (some _) => fun _ => 0
  let m₀ := smallSeam a s b l₃ r₃
  have hm : ∀ i, SmallBounded (m i) P := by
    rintro (_ | _ | l)
    · exact s₁.smallBounded ha hb
    · exact s₂.smallBounded ha hb
    · exact ⟨measurable_const, fun _ => abs_zero.trans_le hP⟩
  have hzero (t : ℝ) : |(0 : ℝ) - 0| ≤ P * |t| := by
    rw [sub_self, abs_zero]
    positivity
  have hml : ∀ i j t z, |m i ((smallOuterFlow S Ω j).map t z) - m i z| ≤ P * |t| := by
    rintro (_ | _ | l) j t z
    · exact s₁.lip ha hb hP Ω j t z
    · exact s₂.lip ha hb hP Ω j t z
    · exact hzero t
  have hmZ : ∀ i j t z, |m i ((Z j).map t z) - m i z| ≤ P * |t| := by
    intro i j t z
    obtain ⟨Ω', o, hj⟩ := hZ j
    rw [hj]
    rcases i with _ | _ | l
    · exact s₁.lip_aux ha hb hP Ω' o t z
    · exact s₂.lip_aux ha hb hP Ω' o t z
    · exact hzero t
  have hmZ₀ : ∀ j t z, |m₀ ((Z j).map t z) - m₀ z| ≤ P * |t| := by
    intro j t z
    obtain ⟨Ω', o, hj⟩ := hZ j
    rw [hj]
    exact s₃.lip_aux ha hb hP Ω' o t z
  have hDc : ∀ i ∈ ({none, some none} : Set SmallDirection),
      (smallOuterGeometry S Ω hρ hpos hΛ).Central i := by
    rintro i (rfl | rfl)
    · exact smallOuterGeometry_central_radial
    · exact smallOuterGeometry_central_phase
  have hK : ∀ i ∈ ({none, some none} : Finset SmallDirection),
      i ∈ ({none, some none} : Set SmallDirection) := fun i hi => by
    simpa only [Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] using hi
  have hmain := he.abs_inner_local_le hDc (by change (0 : ℝ) ≤ 1 / 3; norm_num)
    hQ hM hδ hf hK hP hm hml hmZ (s₃.smallBounded ha hb) (s₃.lip ha hb hP Ω) hmZ₀ hF hu
  rw [inner_test_eq] at hmain
  have hcard : (({none, some none} : Finset SmallDirection).card : ℝ) + 1 = 3 := by
    rw [Finset.card_pair (by decide)]
    norm_num
  rw [hcard, ← mul_assoc] at hmain
  refine le_trans (le_of_eq ?_) hmain
  congr 1
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have hsum : ∑ i ∈ ({none, some none} : Finset SmallDirection), m i z * u i z =
      m none z * u none z + m (some none) z * u (some none) z := Finset.sum_pair (by decide)
  change _ = _ * (Real.sqrt (ρ z.2.2) *
    (∑ i ∈ ({none, some none} : Finset SmallDirection), m i z * u i z + m₀ z * f z))
  rw [hsum]

/-- Lemma 5.6, (5.38), for the joined local multiplier with the localized weight. The field is
continued beyond the interface in the outer variable, where the multiplier is the ball test divided
by the interface density. The averages are described as in `small_abs_integral_seam_le`. The weight
`ρ` of the representation is independent of the interface density `ρ_c`; `ρ = ρ_c` is a
specialization. -/
theorem SmallBallData.abs_integral_regularized_le (h : SmallBallData ε ℓ α a₀ Cρ rc v ξ q ψ)
    {D : ℝ} (hD : ∀ s, |deriv (ballRadialCutoff ε) s| ≤ D)
    (hΛ' : ∀ y : UnitSphere, ‖outerLogWeightGradient S
      (fun z => ballInterfaceRho (E := Space) ε N (ξ rc) z ystar) y‖ ≤ 1)
    (hsmooth : ContDiff ℝ ∞ fun z : Space => ballInterfaceRho (E := Space) ε N (ξ rc) z ystar)
    {κ : Type*} {Z : κ → SmallPointFlow SmallLine (smallLineMeasure S)}
    (hZ : ∀ j, ∃ Ω' o, Z j = smallAuxFlow S Ω' o) {M : ℝ} (hM : 1 ≤ M)
    {Q Q' : Lp ℝ 2 (smallLineMeasure S) →L[ℝ] Lp ℝ 2 (smallLineMeasure S)}
    (hQ : SmallRegularizer (smallOuterGeometry S Ω hρ hpos hΛ).frame (fun j => (Z j).lpFlow)
      {none, some none} M Q Q')
    {e : SmallDirection → SmallDirection → SmallLine → ℝ} {b : SmallDirection → SmallLine → ℝ}
    {c₀ : SmallLine → ℝ} {δ : ℝ}
    (he : SmallCoefficientField (smallOuterGeometry S Ω hρ hpos hΛ) e b c₀ δ) (hδ : 0 ≤ δ)
    {f : SmallLine → ℝ} {u : SmallDirection → SmallLine → ℝ}
    {w : SmallDirection → SmallDirection → SmallLine → ℝ}
    (hf : SmallField (smallOuterGeometry S Ω hρ hpos hΛ) f u w) {N₁ : ℝ}
    (hF : ‖hf.memLp.toLp _‖ ≤ N₁) (hu : ∀ i, ‖(hf.memLp_first i).toLp _‖ ≤ N₁) :
    |∫ z, he.averaged Q hf z *
        (Real.sqrt (ρ z.2.2) * smallJoinedTest ε ℓ α rc v ξ ψ N ystar f u z)
          ∂smallLineMeasure S| ≤
      3 * smallRegularConstant (Fintype.card SmallDirection) (1 / 3) 0 M 0 *
        (δ * smallTestBound a₀ D ε * N₁ ^ 2) :=
  small_abs_integral_seam_le h.ends.1 h.ends.2
    (smallTestBound_nonneg h.eps_pos h.lower_pos ((abs_nonneg _).trans (hD 0)))
    (h.seam_radial (S := S) (N := N) (ystar := ystar) hD)
    (h.seam_phase (N := N) (ystar := ystar) hD hΛ' le_rfl hsmooth)
    (h.seam_value (N := N) (ystar := ystar) hD hΛ' le_rfl hsmooth) hZ hM hQ he hδ hf hF hu

/-- Lemma 5.6, (5.38), for the joined local multiplier and the operator `s E` with the average along
`∂ₓ`, `∂_Ω`, a second velocity `Ω'` of the torus and the rotations on its two sides, in the
representation multiplied by `√ρ`. The weight `ρ` is independent of the interface density `ρ_c` in
the multiplier; `ρ = ρ_c` is a specialization. No derivative of the coefficients of `E` along the
second direction of the torus enters. -/
theorem SmallBallData.abs_integral_joined_le (h : SmallBallData ε ℓ α a₀ Cρ rc v ξ q ψ) {D : ℝ}
    (hD : ∀ s, |deriv (ballRadialCutoff ε) s| ≤ D)
    (hΛ' : ∀ y : UnitSphere, ‖outerLogWeightGradient S
      (fun z => ballInterfaceRho (E := Space) ε N (ξ rc) z ystar) y‖ ≤ 1)
    (hsmooth : ContDiff ℝ ∞ fun z : Space => ballInterfaceRho (E := Space) ε N (ξ rc) z ystar)
    (k : AcousticAverageProfile) {ν : Measure SmallVector} [IsProbabilityMeasure ν]
    (hν : SmallRotationLaw ν) {τ : ℝ} (hτ : |τ| ≤ 1)
    {e : SmallDirection → SmallDirection → SmallLine → ℝ} {b : SmallDirection → SmallLine → ℝ}
    {c₀ : SmallLine → ℝ} {δ : ℝ}
    (he : SmallCoefficientField (smallOuterGeometry S Ω hρ hpos hΛ) e b c₀ δ) (hδ : 0 ≤ δ)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) {f : SmallLine → ℝ} {u : SmallDirection → SmallLine → ℝ}
    {w : SmallDirection → SmallDirection → SmallLine → ℝ}
    (hf : SmallField (smallOuterGeometry S Ω hρ hpos hΛ) f u w) {N₁ : ℝ}
    (hF : ‖hf.memLp.toLp _‖ ≤ N₁) (hu : ∀ i, ‖(hf.memLp_first i).toLp _‖ ≤ N₁) :
    |∫ z, (he.smul hs).averaged (smallWeightedAverage k S Ω Ω' τ ν hρ.continuous hpos) hf z *
        (Real.sqrt (ρ z.2.2) * smallJoinedTest ε ℓ α rc v ξ ψ N ystar f u z)
          ∂smallLineMeasure S| ≤
      smallJoinedConstant k * (δ * smallTestBound a₀ D ε * N₁ ^ 2) :=
  h.abs_integral_regularized_le hD hΛ' hsmooth (Z := smallAuxFlow S Ω') (fun j => ⟨Ω', j, rfl⟩)
    (one_le_smallFullConstant k)
    (smallRegularizer_weightedAverage k Ω' hρ.continuous hpos hρ hΛ hν hτ) (he.smul hs) hδ hf hF hu

end NLW
