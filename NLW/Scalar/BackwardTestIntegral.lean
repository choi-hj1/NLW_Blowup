module

public import NLW.Scalar.BackwardTestSystem
public import NLW.Scalar.BackwardEnergyUniform
public import NLW.Scalar.WaveFormForced

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform backward integral estimates for test coordinates

The forced wave estimate applies after lowering the displacement and shifted
velocity. Low coefficient moments bound every remainder, including recovery
of the unshifted time derivative in the source chart.
-/

public section

open MeasureTheory Set
open scoped ENNReal SchwartzMap

namespace NLW

local notation "L²" => Lp ℂ 2 (volume : Measure Space)
local notation "S" => 𝓢(Space, ℂ)
local notation "κ" => (2 * Real.pi)
local notation "i₀" => (ContinuousLinearMap.restrictScalars ℝ (backwardBesselLower 1))

private theorem test_moment_le (f : S) {s r : ℤ} (h : s.natAbs ≤ r.natAbs) :
    backwardBesselMoment s f ≤ backwardBesselMoment r f :=
  integral_mono (integrable_backwardBesselMoment_schwartz s f)
    (integrable_backwardBesselMoment_schwartz r f)
    (fun ξ ↦ mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_japaneseBracket ξ) h)
      (norm_nonneg _))

private theorem test_sum_three_le {f : Fin 3 → ℝ} {R : ℝ} (h : ∀ i, f i ≤ R) :
    (∑ i, f i) ≤ 3 * R := by
  calc
    _ ≤ ∑ _ : Fin 3, R := Finset.sum_le_sum fun i _ ↦ h i
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

/-- Uniform bound for the two conjugation remainders and the constant shift. -/
@[expose] noncomputable def backwardTestUniformRemainder (b R : ℝ) : ℝ :=
  |b| + (κ * 192) * (3 * R) + (κ * 96) * (3 * R) + (κ ^ 2 * 48) * (9 * R)

private theorem test_remainderBound_le {R : ℝ} (b : ℝ)
    {a : Fin 3 → S} {f : Fin 3 → Fin 3 → S}
    (ha : ∀ i, backwardBesselMoment 5 (a i) ≤ R)
    (hf : ∀ i k, backwardBesselMoment 4 (f i k) ≤ R) :
    backwardTestEnergyRemainderBound b a f ≤ backwardTestUniformRemainder b R := by
  have h₄ := test_sum_three_le (fun i ↦ (test_moment_le (a i) (s := 4) (r := 5) (by decide)).trans (ha i))
  have h₅ := test_sum_three_le ha
  have hM := test_sum_three_le (fun i ↦ test_sum_three_le (hf i))
  rw [show 3 * (3 * R) = 9 * R by ring] at hM
  exact add_le_add (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left h₅ (by positivity))) (mul_le_mul_of_nonneg_left h₄ (by positivity)))
    (mul_le_mul_of_nonneg_left hM (by positivity))

private theorem test_coeff_norm_le {s : ℤ} (hs : s.natAbs ≤ 5)
    {R : ℝ} {c : ℂ} {f : S} (hc : ‖c‖ ≤ R) (hf : backwardBesselMoment 5 f ≤ R) :
    ‖backwardBesselCoefficient s c f‖ ≤ 33 * R := by
  have hm := (test_moment_le f (s := s) (r := 5) hs).trans hf
  have htwo : (2 : ℝ) ^ s.natAbs ≤ 32 := by
    calc
      _ ≤ (2 : ℝ) ^ 5 := pow_le_pow_right₀ (by norm_num) hs
      _ = _ := by norm_num
  have h := (norm_backwardBesselCoefficient_le_moment s c f).trans
    (add_le_add hc (mul_le_mul htwo hm (by
      exact integral_nonneg fun x ↦ mul_nonneg (pow_nonneg (japaneseBracket_pos x).le _) (norm_nonneg _))
      (by norm_num)))
  linarith only [h]

private theorem test_drift_norm_le (j : ℤ) (hj₀ : -1 ≤ j) (hj₁ : j ≤ 4)
    {R : ℝ} (hR : 0 ≤ R) {c : Fin 3 → ℂ} {a : Fin 3 → S}
    (hc : ∀ i, ‖c i‖ ≤ R) (ha : ∀ i, backwardBesselMoment 5 (a i) ≤ R) :
    ‖backwardBesselDrift j c a‖ ≤ 99 * κ * R := by
  have h₀ : (j - 1).natAbs ≤ 5 := by omega
  have h₁ : j.natAbs ≤ 5 := by omega
  unfold backwardBesselDrift
  rw [norm_smul, norm_div, norm_one, Complex.norm_two]
  have hterm (i : Fin 3) :
      ‖(backwardBesselCoefficient (j - 1) (c i) (a i)).comp (backwardBesselDeriv i) +
        (backwardBesselDeriv i).comp (backwardBesselCoefficient j (c i) (a i))‖ ≤
        66 * κ * R := by
    have hd := norm_backwardBesselDeriv_le i
    have hleft := (ContinuousLinearMap.opNorm_comp_le
      (backwardBesselCoefficient (j - 1) (c i) (a i)) (backwardBesselDeriv i)).trans
        (mul_le_mul (test_coeff_norm_le h₀ (hc i) (ha i)) hd (norm_nonneg _) (by positivity))
    have hright := (ContinuousLinearMap.opNorm_comp_le
      (backwardBesselDeriv i) (backwardBesselCoefficient j (c i) (a i))).trans
        (mul_le_mul hd (test_coeff_norm_le h₁ (hc i) (ha i)) (norm_nonneg _) (by positivity))
    refine (norm_add_le _ _).trans ((add_le_add hleft hright).trans ?_)
    ring_nf
    rfl
  calc
    _ ≤ (1 / 2 : ℝ) * (3 * (66 * κ * R)) :=
      mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (test_sum_three_le hterm)) (by norm_num)
    _ = _ := by ring

private theorem test_shift_norm_le (j : ℤ) (hj₀ : -1 ≤ j) (hj₁ : j ≤ 4) (b : ℝ)
    (β : Fin 3 → BackwardBesselCoefficientFamily) (t : ℝ) {R : ℝ} (hR : 0 ≤ R)
    (hβ : ∀ i, ‖(β i).constant t‖ ≤ R ∧ backwardBesselMoment 5 ((β i).profile t) ≤ R) :
    ‖backwardBesselDriftShift j (-b) β t‖ ≤ 99 * κ * R + |b| := by
  unfold backwardBesselDriftShift
  refine (norm_add_le _ _).trans (add_le_add
    (test_drift_norm_le j hj₀ hj₁ hR (fun i ↦ (hβ i).1) (fun i ↦ (hβ i).2)) ?_)
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (norm_backwardBesselLower_le 1) (abs_nonneg b)

/-- A single constant controls both the prefactor and the exponential kernel
in the forward test estimate, uniformly over the permitted spatial orders. -/
@[expose] noncomputable def backwardTestIntegralConstant (b c R : ℝ) : ℝ :=
  max (1 + c * (1 + (99 * κ * R + |b|)))
    (waveFormGrowthRate i₀ c (18 * κ ^ 2 * R) (18 * κ ^ 2 * R)
      (135 * κ ^ 3 * R ^ 2) (backwardTestUniformRemainder b R) / 2)

/-- The integral estimate constant is positive for nonnegative input bounds. -/
theorem backwardTestIntegralConstant_pos {b c R : ℝ} (hc : 0 ≤ c) (hR : 0 ≤ R) :
    0 < backwardTestIntegralConstant b c R := by
  unfold backwardTestIntegralConstant
  exact (show 0 < 1 + c * (1 + (99 * κ * R + |b|)) by positivity).trans_le (le_max_left _ _)

noncomputable local instance testRealInner : InnerProductSpace ℝ L² :=
  InnerProductSpace.rclikeToReal ℂ L²

private theorem test_energy_components {A : L² →L[ℝ] L² →L[ℝ] ℝ}
    {x v : L²} {c : ℝ} (hc : 0 ≤ c) (hA : 0 ≤ A x x)
    (hell : ‖x‖ ^ 2 ≤ c ^ 2 * (‖i₀ x‖ ^ 2 + A x x)) :
    ‖x‖ ≤ c * waveFormEnergy i₀ A x v ∧ ‖v‖ ≤ waveFormEnergy i₀ A x v := by
  have hE : 0 ≤ waveFormEnergy i₀ A x v := Real.sqrt_nonneg _
  have hs := waveFormEnergy_sq (i := i₀) (v := v) hA
  refine ⟨(sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc hE)).mp ?_,
    (sq_le_sq₀ (norm_nonneg _) hE).mp ?_⟩
  · rw [mul_pow, hs, waveFormSquaredEnergy]
    exact hell.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _))
  · rw [hs, waveFormSquaredEnergy]
    exact le_add_of_nonneg_left (add_nonneg (sq_nonneg _) hA)

private theorem test_recovery (j : ℤ) (b : ℝ) (β : Fin 3 → BackwardBesselCoefficientFamily)
    (Z Zt : ℝ → L²) (t : ℝ) :
    backwardBesselLower 1 (Zt t) =
      backwardBesselLower 1 (backwardTestVelocityLift j b β Z Zt t) -
        backwardBesselDriftShift j (-b) β t (backwardBesselLower 1 (Z t)) := by
  have hs : backwardBesselLower 1 (backwardBesselDriftShift (j + 1) (-b) β t (Z t)) =
    backwardBesselDriftShift j (-b) β t (backwardBesselLower 1 (Z t)) := by
      simp only [backwardBesselDriftShift, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
        Pi.smul_apply, map_add, map_smul, backwardBesselLower_drift, Nat.cast_one, add_sub_cancel_right]
  rw [backwardTestVelocityLift, map_add, hs, add_sub_cancel_right]

private theorem test_compact_right_end {Z Zt F : ℝ → L²}
    (hZ : HasCompactSupport Z) (hZt : HasCompactSupport Zt) (hF : HasCompactSupport F) (t : ℝ) :
    ∃ τ > t, ∀ s ≥ τ, Z s = 0 ∧ Zt s = 0 ∧ F s = 0 := by
  have hK : IsCompact (tsupport Z ∪ tsupport Zt ∪ tsupport F) := (hZ.union hZt).union hF
  obtain ⟨M, hM⟩ := hK.bddAbove
  refine ⟨max t M + 1, by linarith only [le_max_left t M], fun s hs ↦ ?_⟩
  have hn : s ∉ tsupport Z ∪ tsupport Zt ∪ tsupport F := by
    intro hm
    have hb := hM hm
    linarith only [hb, hs, le_max_right t M]
  exact ⟨image_eq_zero_of_notMem_tsupport (fun h ↦ hn (Or.inl (Or.inl h))),
    image_eq_zero_of_notMem_tsupport (fun h ↦ hn (Or.inl (Or.inr h))),
    image_eq_zero_of_notMem_tsupport (fun h ↦ hn (Or.inr h))⟩

/-- Terminal-time independent backward estimate in the order-j displacement and
order-(j-1) time-derivative coordinates. The source is already in order j-1.
The coefficient bounds use at most fifth spatial Fourier moments. -/
theorem backwardTest_norm_le_integral
    (j : ℤ) (hj₀ : -1 ≤ j) (hj₁ : j ≤ 4) (b : ℝ)
    (β : Fin 3 → BackwardBesselCoefficientFamily) (g : Fin 3 → Fin 3 → BackwardBesselCoefficientFamily)
    {a c R ell : ℝ} (hc : 0 ≤ c) (hR : 0 ≤ R) (hell : 0 < ell)
    (hcoerc : 1 ≤ c ^ 2 * min 1 (ell * κ ^ 2))
    (hβ : ∀ t ∈ Ioi a, ∀ i, ‖(β i).constant t‖ ≤ R ∧ backwardBesselMoment 5 ((β i).profile t) ≤ R)
    (hg : ∀ t ∈ Ioi a, ∀ i k, ‖(g i k).constant t‖ ≤ R ∧ backwardBesselMoment 4 ((g i k).profile t) ≤ R)
    (hgt : ∀ t ∈ Ioi a, ∀ i k, ‖(g i k).constantDeriv t‖ ≤ R ∧
      backwardBesselMoment 0 ((g i k).profileDeriv t) ≤ R)
    (hreal : ∀ t ∈ Ioi a, ∀ i x,
      (backwardBesselPhysicalCoefficient ((β i).constant t) ((β i).profile t) x).im = 0)
    (hconst : ∀ t ∈ Ioi a, ∀ i k, ((g i k).constant t).im = 0)
    {B : ℝ → Space → Fin 3 → Fin 3 → ℝ}
    (hB : ∀ t ∈ Ioi a, ∀ x i k, (B t x i k : ℂ) =
      backwardBesselPhysicalCoefficient ((g i k).constant t) ((g i k).profile t) x)
    (hsymm : ∀ t ∈ Ioi a, ∀ x i k, B t x i k = B t x k i)
    (helliptic : ∀ t ∈ Ioi a, ∀ x (z : Fin 3 → ℝ),
      ell * (∑ i, z i ^ 2) ≤ ∑ i, ∑ k, B t x i k * (z i * z k))
    {Z Zt Ztt F : ℝ → L²}
    (hZc : Continuous Z) (hZtc : Continuous Zt) (hFc : Continuous F)
    (hZs : HasCompactSupport Z) (hZts : HasCompactSupport Zt) (hFs : HasCompactSupport F)
    (hZ : ∀ t ∈ Ioi a, HasDerivAt (fun s ↦ backwardBesselLower 1 (Z s)) (Zt t) t)
    (hZt : ∀ t ∈ Ioi a, HasDerivAt (fun s ↦ backwardBesselLower 1 (Zt s)) (Ztt t) t)
    (hsource : ∀ t ∈ Ioi a, backwardTestSource j b β g Z Zt (Ztt t) t = F t)
    {t : ℝ} (ht : t ∈ Ioi a) :
    ‖backwardBesselLower 1 (Z t)‖ + ‖backwardBesselLower 1 (Zt t)‖ ≤
      backwardTestIntegralConstant b c R *
        ∫ s in Ioi t, Real.exp (backwardTestIntegralConstant b c R * (s - t)) * ‖F s‖ := by
  let W := backwardTestVelocityLift j b β Z Zt
  let u (s : ℝ) := backwardBesselLower 1 (Z s)
  let v (s : ℝ) := backwardBesselLower 1 (W s)
  let A := backwardBesselEnergyForm g
  let T (s : ℝ) := ((backwardBesselDrift 1 (fun i ↦ (β i).constant s)
    (fun i ↦ (β i).profile s)).restrictScalars ℝ).toLinearMap
  let Tu (s : ℝ) := backwardBesselDrift 2 (fun i ↦ (β i).constant s) (fun i ↦ (β i).profile s) (Z s)
  let M (s : ℝ) := backwardBesselDivergence 2 (fun i k ↦ (g i k).constant s)
    (fun i k ↦ (g i k).profile s) (Z s)
  let r (s : ℝ) := backwardTestDisplacementRemainder j b (fun i ↦ (β i).constant s)
    (fun i ↦ (β i).profile s) (Z s)
  let r₂ (s : ℝ) := backwardTestVelocityRemainder j b (fun i ↦ (β i).constant s)
    (fun i ↦ (β i).profile s) (fun i k ↦ (g i k).constant s) (fun i k ↦ (g i k).profile s) (Z s) (W s)
  let Λ := 18 * κ ^ 2 * R
  let K := 135 * κ ^ 3 * R ^ 2
  let R₀ := backwardTestUniformRemainder b R
  let C := backwardTestIntegralConstant b c R
  let rate := waveFormGrowthRate i₀ c Λ Λ K R₀ / 2
  have hconst' (s : ℝ) (hs : s ∈ Ioi a) (i k : Fin 3) :
      (((g i k).constant s).re : ℂ) = (g i k).constant s := by
    apply Complex.ext
    · exact Complex.ofReal_re _
    · rw [Complex.ofReal_im, hconst s hs i k]
  have hB' (s : ℝ) (hs : s ∈ Ioi a) (x : Space) (i k : Fin 3) :
      (B s x i k : ℂ) = backwardBesselPhysicalCoefficient (((g i k).constant s).re : ℂ)
        ((g i k).profile s) x := by rw [hconst' s hs i k, hB s hs x i k]
  have hung := backwardBesselEnergy_uniform_on_tail β g hR
    (fun s hs i ↦ ⟨(hβ s hs i).1, (test_moment_le ((β i).profile s) (s := 2) (r := 5)
      (by decide)).trans (hβ s hs i).2⟩)
    (fun s hs i k ↦ ⟨(hg s hs i k).1, (test_moment_le ((g i k).profile s) (s := 1) (r := 4)
      (by decide)).trans (hg s hs i k).2⟩) hgt hreal hB' hsymm
  have hnonneg (s : ℝ) (hs : s ∈ Ioi a) : 0 ≤ A s (u s) (u s) := by
    rw [backwardBesselEnergyForm_apply]
    exact backwardBesselForm_nonneg (hB' s hs)
      (fun x z ↦ (mul_nonneg hell.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).trans
        (helliptic s hs x z)) _
  have hEll (s : ℝ) (hs : s ∈ Ioi a) :
      ‖u s‖ ^ 2 ≤ c ^ 2 * (‖i₀ (u s)‖ ^ 2 + A s (u s) (u s)) := by
    have h := backwardBesselForm_coercive (hB' s hs) (helliptic s hs) (u s)
    rw [← backwardBesselEnergyForm_apply] at h
    calc
      _ ≤ (c ^ 2 * min 1 (ell * κ ^ 2)) * ‖u s‖ ^ 2 := by
        exact (one_mul _).symm.trans_le (mul_le_mul_of_nonneg_right hcoerc (sq_nonneg _))
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
  have hsys (s : ℝ) (hs : s ∈ Ioi a) :
      HasDerivAt u (W s - Tu s + r s) s ∧
        HasDerivAt v (-T s (W s) - M s + r₂ s + F s) s :=
    hasDerivAt_backwardTestEnergy_system j b β g
      (hasDerivAt_backwardTestDisplacement j b β (hZ s hs))
      (hasDerivAt_backwardTestVelocityLift j b β g (hZ s hs) (hZt s hs) (hsource s hs))
  have hrem (s : ℝ) (hs : s ∈ Ioi a) :
      ‖r s‖ ≤ R₀ * (‖u s‖ + ‖v s‖) ∧ ‖r₂ s‖ ≤ R₀ * (‖u s‖ + ‖v s‖) := by
    obtain ⟨_, hr, hr₂, _⟩ := norm_backwardTestEnergy_remainders j b hj₀ hj₁
      (fun i ↦ (β i).constant s) (fun i ↦ (β i).profile s) (fun i k ↦ (g i k).constant s)
      (fun i k ↦ (g i k).profile s) (Z s) (W s) (F s)
    have hbound := test_remainderBound_le b (fun i ↦ (hβ s hs i).2) (fun i k ↦ (hg s hs i k).2)
    have he := mul_le_mul_of_nonneg_right hbound (add_nonneg (norm_nonneg (u s)) (norm_nonneg (v s)))
    exact ⟨hr.trans he, hr₂.trans he⟩
  have hWc : Continuous W := hZtc.add
    ((continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_backwardBesselDriftShift (j + 1) (-b) β s).continuousAt).clm_apply hZc)
  obtain ⟨τ, hτ, hzero⟩ := test_compact_right_end hZs hZts hFs t
  have huτ : u τ = 0 := by simp only [u, (hzero τ le_rfl).1, map_zero]
  have hvτ : v τ = 0 := by
    simp only [v, W, backwardTestVelocityLift, (hzero τ le_rfl).1, (hzero τ le_rfl).2.1, map_zero, add_zero]
  have hε := waveFormEnergy_le_backward_integral_zero_extension (i := i₀) (A := A)
    (u := u) (v := v) (a := t) (b := τ) (T := T) (Tu := Tu) (w := W) (m := M)
    (r := r) (r₂ := r₂) (g := F) (d := fun s ↦ backwardBesselEnergyFormDeriv g s (u s) (u s))
    (c := c) (Λ := Λ) (L := Λ) (K := K) (R := R₀)
    hc (by dsimp [Λ]; positivity) (by dsimp [K]; positivity)
    (by dsimp [R₀, backwardTestUniformRemainder]; positivity)
    (continuous_backwardBesselEnergyForm g).continuousOn
    ((backwardBesselLower 1).continuous.comp hZc).continuousOn
    ((backwardBesselLower 1).continuous.comp hWc).continuousOn
    (fun s hs ↦ hnonneg s (ht.trans_le hs.1)) (fun s hs ↦ hEll s (ht.trans_le hs.1))
    (fun s hs ↦ (hung s (ht.trans hs.1)).1)
    (fun s _ ↦ hasDerivAt_backwardBesselEnergyForm_apply g s (u s) (u s))
    (fun s hs ↦ (hung s (ht.trans hs.1)).2.1 (u s))
    (fun s hs ↦ (hung s (ht.trans hs.1)).2.2 (Z s))
    (fun s hs x y ↦ by
      show A s x y = A s y x
      simp only [A, backwardBesselEnergyForm_apply]
      exact backwardBesselForm_symm (hB' s (ht.trans hs.1)) (hsymm s (ht.trans hs.1)) x y)
    (fun s hs x y ↦ backwardBesselDrift_order_one_skew _ _ (hreal s (ht.trans hs.1)) x y)
    (fun s _ ↦ rfl)
    (fun s _ ↦ backwardBesselDrift_order_two_lift _ _ (Z s))
    (fun s hs y ↦ by
      show _ = backwardBesselEnergyForm g s (u s) y
      rw [backwardBesselEnergyForm_apply]
      have heq : (fun i k ↦ (((g i k).constant s).re : ℂ)) = fun i k ↦ (g i k).constant s := by
        funext i k
        exact hconst' s (ht.trans hs.1) i k
      rw [← backwardBesselDivergence_order_two_pair (hB' s (ht.trans hs.1))
        (hsymm s (ht.trans hs.1)), heq]
      rfl)
    (fun s hs ↦ (hrem s (ht.trans hs.1)).1)
    (fun s hs ↦ (hrem s (ht.trans hs.1)).2)
    (fun s hs ↦ (hsys s (ht.trans hs.1)).1)
    (fun s hs ↦ (hsys s (ht.trans hs.1)).2)
    le_rfl (hFc.norm.intervalIntegrable _ _) huτ hvτ
  rw [indicator_of_mem (mem_Iic.mpr hτ.le)] at hε
  have hsourceInd : (Iic τ).indicator (fun s ↦ ‖F s‖) = fun s ↦ ‖F s‖ := by
    funext s
    by_cases hs : s ≤ τ
    · exact indicator_of_mem hs _
    · rw [indicator_of_notMem hs, (hzero s (le_of_not_ge hs)).2.2, norm_zero]
  rw [hsourceInd] at hε
  have hE : 0 ≤ waveFormEnergy i₀ (A t) (u t) (v t) := Real.sqrt_nonneg _
  obtain ⟨hx, hv⟩ := test_energy_components hc (hnonneg t ht) (hEll t ht)
  have hztn : ‖backwardBesselLower 1 (Zt t)‖ ≤ ‖v t‖ + (99 * κ * R + |b|) * ‖u t‖ := by
    rw [test_recovery j b β Z Zt t]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl
      (((backwardBesselDriftShift j (-b) β t).le_opNorm (u t)).trans
        (mul_le_mul_of_nonneg_right (test_shift_norm_le j hj₀ hj₁ b β t hR (hβ t ht)) (norm_nonneg _))))
  have hsum : ‖u t‖ + ‖backwardBesselLower 1 (Zt t)‖ ≤ C * waveFormEnergy i₀ (A t) (u t) (v t) := by
    calc
      _ ≤ c * waveFormEnergy i₀ (A t) (u t) (v t) +
          (waveFormEnergy i₀ (A t) (u t) (v t) +
            (99 * κ * R + |b|) * (c * waveFormEnergy i₀ (A t) (u t) (v t))) :=
        add_le_add hx (hztn.trans (add_le_add hv (mul_le_mul_of_nonneg_left hx (by positivity))))
      _ = (1 + c * (1 + (99 * κ * R + |b|))) * waveFormEnergy i₀ (A t) (u t) (v t) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hE
  have hInt (k : ℝ) : Integrable (fun s ↦ Real.exp (k * (s - t)) * ‖F s‖) :=
    ((Real.continuous_exp.comp ((continuous_id.sub continuous_const).const_mul k)).mul hFc.norm).integrable_of_hasCompactSupport
      (hFs.norm.mul_left (f := fun s ↦ Real.exp (k * (s - t))))
  have hRate : rate ≤ C := le_max_right _ _
  refine hsum.trans (mul_le_mul_of_nonneg_left (hε.trans ?_) (backwardTestIntegralConstant_pos hc hR).le)
  apply integral_mono_ae (hInt rate).integrableOn (hInt C).integrableOn
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right hRate (sub_nonneg.mpr hs.le))) (norm_nonneg _)

/-- A chart norm equals the spatial Fourier slice norm of its almost-everywhere
representative. -/
theorem backwardTest_norm_eq_lpNorm_of_ae {u : L²} {F : Space → ℂ}
    (h : (u : Space → ℂ) =ᵐ[volume] F) :
    ‖u‖ = lpNorm F 2 volume := by
  rw [Lp.norm_def, eLpNorm_congr_ae h, toReal_eLpNorm]

/-- Lowering the coordinate representative from order j+1 to order j gives the
spatial slice norm appearing in the weighted test estimate. -/
theorem backwardTest_norm_lower_eq_lpNorm {u : L²} {F : Space → ℂ} (j : ℤ)
    (h : (u : Space → ℂ) =ᵐ[volume] fun ξ ↦ japaneseBracket ξ ^ (j + 1) • F ξ) :
    ‖backwardBesselLower 1 u‖ = lpNorm (fun ξ ↦ japaneseBracket ξ ^ j • F ξ) 2 volume := by
  apply backwardTest_norm_eq_lpNorm_of_ae
  filter_upwards [backwardBesselLower_ae 1 u, h] with ξ hlow hξ
  rw [hlow, hξ, smul_smul, ← zpow_add₀ (japaneseBracket_pos ξ).ne']
  rw [show -(↑(1 : ℕ) : ℤ) + (j + 1) = j by omega]

end NLW
