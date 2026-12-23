module

public import NLW.Acoustic.OuterPhaseExpandTwo
public import NLW.Acoustic.OuterPhaseExpandReal
import NLW.Angular.IncidentDamping
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The slow derivatives of the leading inward waves

Section 3.5. The first two derivatives of the potential of an incident wave in `κ`, in the chart
position and in the phase are bounded, uniformly in `κ ≥ a ≥ 0` and in all envelopes with given
bounds of their derivatives, as long as the displacement of the characteristics is at most `1 / 4`.
The constant depends on the frequencies.
-/

public section

noncomputable section

open Set
open scoped BigOperators ContDiff Topology

namespace NLW

variable {N Λ : ℕ} {lam : ℝ × ℝ → ℝ} {a : ℝ}

/-- A power times the decaying exponential of the waves is bounded on `κ ≥ 0`. -/
theorem outerPhaseExpand_pow_mul_exp_le {b κ : ℝ} (hb : 0 < b) (hκ : 0 ≤ κ) (k : ℕ) :
    κ ^ k * Real.exp (-b * (κ - 1)) ≤ Real.exp b * (k.factorial / b ^ k) := by
  have h₁ := Real.pow_div_factorial_le_exp (x := b * κ) (mul_nonneg hb.le hκ) k
  have h₂ : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr k.factorial_pos
  have h₃ : κ ^ k ≤ k.factorial / b ^ k * Real.exp (b * κ) := by
    rw [div_le_iff₀ h₂, mul_pow] at h₁
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hb k)]
    linarith only [h₁]
  have h₄ : Real.exp (-b * (κ - 1)) = Real.exp b * (Real.exp (b * κ))⁻¹ := by
    rw [← Real.exp_neg, ← Real.exp_add]
    congr 1
    ring
  rw [h₄]
  calc _ ≤ k.factorial / b ^ k * Real.exp (b * κ) * (Real.exp b * (Real.exp (b * κ))⁻¹) := by gcongr
    _ = _ := by
      have := (Real.exp_pos (b * κ)).ne'
      field_simp

private theorem two_of_deriv {g g' g'' : ℝ → ℝ} {B κ : ℝ} (hg : ContDiff ℝ ∞ g)
    (h₁ : ∀ t, HasDerivAt g (g' t) t) (h₂ : ∀ t, HasDerivAt g' (g'' t) t) (b₁ : |g' κ| ≤ B)
    (b₂ : |g'' κ| ≤ B) : OuterPhaseExpandTwo B g κ := by
  have e₁ : deriv g = g' := funext fun t ↦ (h₁ t).deriv
  have e₂ : deriv g' = g'' := funext fun t ↦ (h₂ t).deriv
  refine .of_iterated ((abs_nonneg _).trans b₁) (hg.contDiffAt.of_le (by simp)) ?_ ?_
  · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one, e₁]
    exact b₁
  · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_succ, iteratedDeriv_one, e₁, e₂]
    exact b₂

/-- The exponential factor of a wave and the displacement integral on `κ ≥ 0`: values and first two
derivatives. -/
private theorem exists_radial_two {b : ℝ} (hb : 0 < b) : ∃ B ≥ (1 : ℝ), ∀ κ ≥ (0 : ℝ),
    |Real.exp (-b * (κ - 1))| ≤ B ∧ |burgIntegral b κ| ≤ B ∧
      OuterPhaseExpandTwo B (fun t ↦ Real.exp (-b * (t - 1))) κ ∧
        OuterPhaseExpandTwo B (burgIntegral b) κ := by
  let e := Real.exp b
  let M (k : ℕ) := e * ((k.factorial : ℝ) / b ^ k)
  have hM (k : ℕ) : 0 ≤ M k := by positivity
  let B := 1 + (1 + b + b ^ 2) * M 0 + (b + 2 + 2 / b + (b * M 2 + 2 * M 1 + 2 / b * M 0)) +
    b ^ 2 * M 2 + (2 * b ^ 2 * M 1 + b ^ 3 * M 2)
  have hpos : 0 ≤ (1 + b + b ^ 2) * M 0 := by have := hM 0; positivity
  have hpos₂ : 0 ≤ b + 2 + 2 / b + (b * M 2 + 2 * M 1 + 2 / b * M 0) := by
    have h₀ := hM 0
    have h₁ := hM 1
    have h₂ := hM 2
    positivity
  have hpos₃ : 0 ≤ b ^ 2 * M 2 := by have := hM 2; positivity
  have hpos₄ : 0 ≤ 2 * b ^ 2 * M 1 + b ^ 3 * M 2 := by
    have h₁ := hM 1
    have h₂ := hM 2
    positivity
  refine ⟨B, by linarith only [hpos, hpos₂, hpos₃, hpos₄], fun κ hκ ↦ ?_⟩
  set E := Real.exp (-b * (κ - 1)) with hE
  have hE₀ : 0 < E := Real.exp_pos _
  have m₀ : E ≤ M 0 := by
    have h := outerPhaseExpand_pow_mul_exp_le hb hκ 0
    rwa [pow_zero, one_mul] at h
  have m₁ : κ * E ≤ M 1 := by
    have h := outerPhaseExpand_pow_mul_exp_le hb hκ 1
    rwa [pow_one] at h
  have m₂ : κ ^ 2 * E ≤ M 2 := outerPhaseExpand_pow_mul_exp_le hb hκ 2
  have hexp (t : ℝ) : HasDerivAt (fun t ↦ Real.exp (-b * (t - 1))) (-b * Real.exp (-b * (t - 1))) t := by
    refine ((((hasDerivAt_id' t).sub_const 1).const_mul (-b)).exp).congr_deriv ?_
    ring
  have s₀ : 0 ≤ M 0 := hM 0
  have b₀ : (1 + b + b ^ 2) * M 0 = M 0 + b * M 0 + b ^ 2 * M 0 := by ring
  have p₁ : 0 ≤ b * M 0 := by positivity
  have p₂ : 0 ≤ b ^ 2 * M 0 := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_of_pos hE₀]
    linarith only [m₀, b₀, p₁, p₂, hpos₂, hpos₃, hpos₄]
  · rw [burgIntegral]
    have h₁ : (b * κ ^ 2 + 2 * κ + 2 / b) * E ≤ b * M 2 + 2 * M 1 + 2 / b * M 0 := by
      calc _ = b * (κ ^ 2 * E) + 2 * (κ * E) + 2 / b * E := by ring
        _ ≤ _ := by gcongr
    have h₂ : 0 ≤ (b * κ ^ 2 + 2 * κ + 2 / b) * E := by positivity
    have h₃ : 0 ≤ b + 2 + 2 / b := by positivity
    rw [abs_le]
    constructor <;> linarith only [h₁, h₂, h₃, hpos, hpos₃, hpos₄]
  · refine two_of_deriv (g' := fun t ↦ -b * Real.exp (-b * (t - 1)))
      (g'' := fun t ↦ -b * (-b * Real.exp (-b * (t - 1)))) (by fun_prop) hexp
      (fun t ↦ (hexp t).const_mul (-b)) ?_ ?_
    · change |-b * E| ≤ _
      rw [abs_mul, abs_neg, abs_of_pos hb, abs_of_pos hE₀]
      have := mul_le_mul_of_nonneg_left m₀ hb.le
      linarith only [this, b₀, s₀, p₂, hpos₂, hpos₃, hpos₄]
    · change |-b * (-b * E)| ≤ _
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos hb, abs_of_pos hE₀]
      have := mul_le_mul_of_nonneg_left m₀ (sq_nonneg b)
      linarith only [this, b₀, s₀, p₁, hpos₂, hpos₃, hpos₄]
  · refine two_of_deriv (g' := fun t ↦ b ^ 2 * t ^ 2 * Real.exp (-b * (t - 1)))
      (g'' := fun t ↦ (2 * b ^ 2 * t - b ^ 3 * t ^ 2) * Real.exp (-b * (t - 1)))
      (contDiff_burgIntegral b) (hasDerivAt_burgIntegral hb) (fun t ↦ ?_) ?_ ?_
    · refine ((((hasDerivAt_id' t).fun_pow 2).const_mul (b ^ 2)).mul (hexp t)).congr_deriv ?_
      ring
    · change |b ^ 2 * κ ^ 2 * E| ≤ _
      rw [abs_of_nonneg (by positivity), mul_assoc]
      have := mul_le_mul_of_nonneg_left m₂ (sq_nonneg b)
      linarith only [this, hpos, hpos₂, hpos₄]
    · change |(2 * b ^ 2 * κ - b ^ 3 * κ ^ 2) * E| ≤ _
      have h₁ : (2 * b ^ 2 * κ - b ^ 3 * κ ^ 2) * E =
          2 * b ^ 2 * (κ * E) - b ^ 3 * (κ ^ 2 * E) := by ring
      rw [h₁]
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
      have k₁ := mul_le_mul_of_nonneg_left m₁ (by positivity : 0 ≤ 2 * b ^ 2)
      have k₂ := mul_le_mul_of_nonneg_left m₂ (by positivity : 0 ≤ b ^ 3)
      linarith only [k₁, k₂, hpos, hpos₂, hpos₃]

/-- The primitive of the cosine profile is at most two. -/
theorem abs_outerPhaseExpandSine_le {t z : ℝ} (ht : |t| ≤ 1 / 4) :
    |outerPhaseExpandSine (t, z)| ≤ 2 := by
  have h₁ := Real.abs_sin_le_one (burgInverse (t, z))
  have h₂ : |t / 2 * Real.sin (burgInverse (t, z)) ^ 2| ≤ 1 / 8 := by
    rw [abs_mul, abs_div, abs_two, abs_pow]
    have h₃ := pow_le_one₀ (n := 2) (abs_nonneg _) h₁
    have h₄ : |t| / 2 ≤ 1 / 8 := by linarith only [ht]
    exact (mul_le_mul h₄ h₃ (sq_nonneg _) (by norm_num)).trans_eq (mul_one _)
  have h₃ : |3 * t / 4| ≤ 3 / 16 := by
    rw [abs_div, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
    linarith only [ht]
  rw [outerPhaseExpandSine]
  refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) le_rfl).trans ?_)
  linarith only [h₁, h₂, h₃]

/-- The potentials of the incident waves and their first two derivatives are bounded on `κ ≥ a ≥ 0`, with
a constant depending only on `N`, `Λ` and the bounds `B` of the derivatives of the envelope. -/
theorem exists_outerPhaseExpandPotential_two (N Λ : ℕ) (hN : 1 ≤ N) (hΛ : 4 ≤ Λ) (B : ℕ → ℝ) :
    ∃ K ≥ (0 : ℝ), ∀ (lam : ℝ × ℝ → ℝ) (a : ℝ), ContDiff ℝ ∞ lam → (∀ y, lam y ∈ Icc (0 : ℝ) 1) →
      (∀ j x, ‖iteratedFDeriv ℝ j lam x‖ ≤ B j) → 0 ≤ a → OuterPhaseExpandQuarter N Λ lam a →
        ∀ (i : AngularIndex N), ∀ κ ≥ a, ∀ (y : ℝ × ℝ) (z : ℝ),
          |outerPhaseExpandPotential N Λ lam i (κ, y, z)| ≤ K ∧
            OuterPhaseExpandTwo K (outerPhaseExpandPotential N Λ lam i) (κ, y, z) := by
  have hΛpos : (0 : ℝ) < Λ := Nat.cast_pos.mpr ((by decide : 0 < 4).trans_le hΛ)
  have hd (i : AngularIndex N) : 0 < angularDamping N Λ i :=
    (by positivity : (0 : ℝ) < (Λ : ℝ) ^ 2 / 256).trans_le (angular_damping_bounds hN (Λ : ℝ) i).1
  choose R hR₁ hR using fun i ↦ exists_radial_two (hd i)
  obtain ⟨Bs, hBs, hsine⟩ := exists_bound_iteratedFDeriv_outerPhaseExpandSine
  let c₀ : ℝ := 245760 / ((Λ : ℝ) ^ 2 * N)
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hc₀ : 0 ≤ c₀ := by positivity
  let b₀ := |B 1| + |B 2|
  -- The constants of the factors of the wave `i`.
  let v (i : AngularIndex N) := incidentVelocity N Λ i
  let A (i : AngularIndex N) := c₀ * (1 + b₀ * (1 + (1 + ‖v i‖)) ^ 2)
  let T (i : AngularIndex N) := |angularTemporal N i| * (4 * (A i * (R i * (1 + 1) ^ 2)))
  let S (i : AngularIndex N) := (2 + Bs 1 + Bs 2) * (1 + (T i + 1)) ^ 2
  let K (i : AngularIndex N) := |-(1 / (2 * angularRadial N Λ i))| *
    (4 * (4 * (A i * (R i * (1 + 1) ^ 2)) * S i))
  have hb₀ : 0 ≤ b₀ := by positivity
  have hA (i) : 0 ≤ A i := by positivity
  have hR₀ (i) : 0 ≤ R i := zero_le_one.trans (hR₁ i)
  have hT (i) : 0 ≤ T i := by have := hA i; have := hR₀ i; positivity
  have hS (i) : 0 ≤ S i := by have := hT i; have := hBs 1; have := hBs 2; positivity
  have hK (i) : 0 ≤ K i := by have := hA i; have := hR₀ i; have := hS i; positivity
  refine ⟨∑ i, K i, Finset.sum_nonneg fun i _ ↦ hK i, ?_⟩
  intro lam a hlam hr hB ha hq i κ hκ y z
  have hKi : K i ≤ ∑ i, K i :=
    Finset.single_le_sum (f := K) (fun j _ ↦ hK j) (Finset.mem_univ i)
  suffices h : |outerPhaseExpandPotential N Λ lam i (κ, y, z)| ≤ K i ∧
      OuterPhaseExpandTwo (K i) (outerPhaseExpandPotential N Λ lam i) (κ, y, z) from
    ⟨h.1.trans hKi, h.2.mono hKi⟩
  have hκ₀ : 0 ≤ κ := ha.trans hκ
  have hsh := hq.shift i hκ y
  let P := ℝ × (ℝ × ℝ) × ℝ
  let p : P := (κ, y, z)
  let L₁ : P →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ _
  let L₂ : P →L[ℝ] ℝ × ℝ := (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).comp (ContinuousLinearMap.snd ℝ ℝ _)
  let L₃ : P →L[ℝ] ℝ := (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).comp (ContinuousLinearMap.snd ℝ ℝ _)
  have l₁ (w : P) : ‖L₁ w‖ ≤ 1 * ‖w‖ := (norm_fst_le w).trans_eq (one_mul _).symm
  have l₂ (w : P) : ‖L₂ w‖ ≤ 1 * ‖w‖ :=
    ((norm_fst_le w.2).trans (norm_snd_le w)).trans_eq (one_mul _).symm
  have l₃ (w : P) : ‖L₃ w‖ ≤ 1 * ‖w‖ :=
    ((norm_snd_le w.2).trans (norm_snd_le w)).trans_eq (one_mul _).symm
  let Lf : P →L[ℝ] ℝ × ℝ := L₂ - L₁.smulRight (v i)
  have lf (w : P) : ‖Lf w‖ ≤ (1 + ‖v i‖) * ‖w‖ := by
    change ‖L₂ w - L₁ w • v i‖ ≤ _
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, add_mul]
    refine add_le_add (l₂ w) ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left ((l₁ w).trans_eq (one_mul _)) (norm_nonneg _)
  -- The amplitude.
  let fA : P → ℝ := fun p ↦ outerPhaseExpandAmplitude N Λ lam i p.1 p.2.1
  have hfA : fA = fun p ↦ c₀ * lam (Lf p + v i) := by
    funext p
    change 245760 * lam (p.2.1 - (p.1 - 1) • v i) / _ = c₀ * lam (p.2.1 - p.1 • v i + v i)
    have h₁ : p.2.1 - (p.1 - 1) • v i = p.2.1 - p.1 • v i + v i := by
      rw [sub_smul, one_smul]
      abel
    rw [h₁]
    ring
  have hlam₂ (x : ℝ × ℝ) : OuterPhaseExpandTwo b₀ lam x :=
    .of_iterated hb₀ (hlam.contDiffAt.of_le (by simp))
      ((hB 1 x).trans ((le_abs_self _).trans (le_add_of_nonneg_right (abs_nonneg _))))
      ((hB 2 x).trans ((le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))))
  have tA : OuterPhaseExpandTwo (A i) fA p := by
    have h₁ := ((hlam₂ (Lf p + v i)).comp (F := fun p ↦ Lf p + v i)
      (OuterPhaseExpandTwo.affine (by positivity) lf (v i) p)).const_mul c₀
    rw [hfA]
    refine h₁.mono ?_
    rw [abs_of_nonneg hc₀]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hc₀
  have vA : |fA p| ≤ A i := by
    rw [hfA]
    have h₁ := hr (Lf p + v i)
    change |c₀ * lam (Lf p + v i)| ≤ _
    rw [abs_mul, abs_of_nonneg hc₀, abs_of_nonneg h₁.1]
    refine mul_le_mul_of_nonneg_left (h₁.2.trans ?_) hc₀
    exact le_add_of_nonneg_right (by positivity)
  -- The radial factors.
  obtain ⟨e₁, e₂, e₃, e₄⟩ := hR i κ hκ₀
  have h4 : R i ≤ R i * (1 + 1) ^ 2 := by
    have := hR₀ i
    linarith only [this]
  have hrad {g : ℝ → ℝ} (hg : OuterPhaseExpandTwo (R i) g κ) :
      OuterPhaseExpandTwo (R i * (1 + 1) ^ 2) (fun p : P ↦ g p.1) p := by
    have h₁ := OuterPhaseExpandTwo.affine (L := L₁) zero_le_one l₁ 0 p
    have h₂ : (fun q ↦ L₁ q + 0) = fun q : P ↦ q.1 := funext fun q ↦ add_zero _
    rw [h₂] at h₁
    exact OuterPhaseExpandTwo.comp (F := fun q : P ↦ q.1) hg h₁
  have tE := hrad e₃
  have tI := hrad e₄
  -- The displacement.
  let fT : P → ℝ := fun p ↦ outerPhaseExpandShift N Λ lam i p.1 p.2.1
  have tT : OuterPhaseExpandTwo (T i) fT p := by
    have h₁ := (tA.mul (tI.mono (le_refl _)) vA (e₂.trans h4)).const_mul (angularTemporal N i)
    refine (h₁.congr (Filter.Eventually.of_forall fun q ↦ ?_))
    exact mul_assoc _ _ _
  -- The profile in the phase.
  let fS : P → ℝ := fun p ↦ outerPhaseExpandSine (fT p, p.2.2)
  have tS : OuterPhaseExpandTwo (S i) fS p := by
    have h₁ := OuterPhaseExpandTwo.affine (L := L₃) zero_le_one l₃ 0 p
    have h₂ : (fun q ↦ L₃ q + 0) = fun q : P ↦ q.2.2 := funext fun q ↦ add_zero _
    rw [h₂] at h₁
    have h₃ : OuterPhaseExpandTwo (2 + Bs 1 + Bs 2) outerPhaseExpandSine (fT p, z) :=
      .of_iterated (by have := hBs 1; have := hBs 2; positivity)
        ((contDiffAt_outerPhaseExpandSine (p := (fT p, z)) (hsh.trans_lt (by norm_num))).of_le
          (by simp)) ((hsine 1 _ z hsh).trans (by linarith only [hBs 2]))
        ((hsine 2 _ z hsh).trans (by linarith only [hBs 1]))
    exact OuterPhaseExpandTwo.comp (F := fun q : P ↦ (fT q, q.2.2)) h₃ (tT.prodMk h₁)
  have vS : |fS p| ≤ S i := by
    refine (abs_outerPhaseExpandSine_le hsh).trans ?_
    have h₁ : 1 ≤ (1 + (T i + 1)) ^ 2 := one_le_pow₀ (by linarith only [hT i])
    calc (2 : ℝ) ≤ (2 + Bs 1 + Bs 2) * 1 := by linarith only [hBs 1, hBs 2]
      _ ≤ _ := mul_le_mul_of_nonneg_left h₁ (by linarith only [hBs 1, hBs 2])
  -- The product.
  have h₁ := tA.mul tE vA (e₁.trans h4)
  have h₁v : |fA p * Real.exp (-angularDamping N Λ i * (p.1 - 1))| ≤ 4 * (A i * (R i * (1 + 1) ^ 2)) := by
    rw [abs_mul]
    have h₂ := mul_le_mul vA (e₁.trans h4) (abs_nonneg _) (hA i)
    have h₃ : 0 ≤ A i * (R i * (1 + 1) ^ 2) := by
      have := hA i
      have := hR₀ i
      positivity
    linarith only [h₂, h₃]
  have h₂ := (h₁.mul tS h₁v vS).const_mul (-(1 / (2 * angularRadial N Λ i)))
  have hform (q : P) : outerPhaseExpandPotential N Λ lam i q = -(1 / (2 * angularRadial N Λ i)) *
      (fA q * Real.exp (-angularDamping N Λ i * (q.1 - 1)) * fS q) := by
    change -(_ * _ * _) / _ = _ * (_ * _ * _)
    ring
  refine ⟨?_, h₂.congr (Filter.Eventually.of_forall hform)⟩
  rw [hform p, abs_mul, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have h₃ := mul_le_mul h₁v vS (abs_nonneg _) h₁.nonneg
  have h₄ := mul_nonneg h₁.nonneg (hS i)
  linarith only [h₃, h₄]

end NLW
