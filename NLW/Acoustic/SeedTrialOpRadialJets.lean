module

public import NLW.Acoustic.SeedTrialOpPair
public import NLW.Radial.Asymptotic
public import NLW.Radial.Field
public import NLW.Radial.CutScale
public import NLW.Acoustic.OddExponentParameter
import all NLW.Acoustic.OddExponentParameter
import all NLW.Radial.Asymptotic
import NLW.Radial.HyperbolicBallCoefficientBounds
import NLW.Radial.InteriorEstimate
import NLW.Radial.Reference
import NLW.Radial.ScaleLimit
import NLW.Angular.InwardSelectedCollarTrace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Radial functions of the background with polynomial derivatives

Lemma 3.5 and the proof of Lemma 6.2 in the ball. The reciprocal of `W_b = 1 - v²` can be
exponentially large. The bounds of the trial operator use it in the ratio `α / W_b` and in `v² v_ρ /
W_b`, the contraction of the Hessian of the background with its gradient divided by `W_b`. For all
small `ε` and all admissible exponents both functions, and the background up to a constant, have
derivatives of any fixed order bounded by a power of `1 / ε` on the interval `0 ≤ ρ ≤ ρ_+ + 1`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

/-- Polynomial bounds, with `Λ = 1 / ε`, for the radial functions that enter the
trial operator: the background potential up to a constant, the ratio `α / W_b`
and the normalized contraction `v² v_ξ / W_b`. -/
structure SeedTrialOpRadialBounds (n N : ℕ) (ε α X : ℝ) (g : ℝ → ℝ) : Prop where
  potential : ∀ j ≤ n, ∀ s ∈ Icc 0 X, |iteratedDeriv j (fun t => g t - g 0) s| ≤ ε⁻¹ ^ N
  ratio : ∀ j ≤ n, ∀ s ∈ Icc 0 X, |iteratedDeriv j (fun t => α / (1 - deriv g t ^ 2)) s| ≤ ε⁻¹ ^ N
  contraction : ∀ j ≤ n, ∀ s ∈ Icc 0 X,
    |iteratedDeriv j (fun t => deriv g t ^ 2 * deriv (deriv g) t / (1 - deriv g t ^ 2)) s| ≤
      ε⁻¹ ^ N

private theorem const_div_pow_le {C ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1) (hC : C ≤ ε⁻¹) {j n : ℕ}
    (hj : j ≤ n) : C / ε ^ (4 * j) ≤ ε⁻¹ ^ (4 * n + 1) := by
  have h1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hε₁
  have h0 : 0 ≤ ε⁻¹ := zero_le_one.trans h1
  rw [div_eq_mul_inv, ← inv_pow, pow_succ']
  exact mul_le_mul hC (pow_le_pow_right₀ h1 (by omega)) (pow_nonneg h0 _) h0

/-- A jet on the line from ordinary iterated derivatives. -/
theorem seedTrialOpJet_of_iteratedDeriv {m : ℕ} {f : ℝ → ℝ} {r A : ℝ} (hf : ContDiff ℝ ∞ f)
    (h : ∀ j ≤ m, |iteratedDeriv j f r| ≤ A) : SeedTrialOpJet m f r A :=
  .of_forall_le (hf.contDiffAt.of_le (by exact_mod_cast le_top)) fun i hi => by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact h i hi

theorem SeedTrialOpJet.abs_iteratedDeriv_le {m : ℕ} {f : ℝ → ℝ} {r A : ℝ}
    (h : SeedTrialOpJet m f r A) {j : ℕ} (hj : j ≤ m) : |iteratedDeriv j f r| ≤ A := by
  have := h.le j hj
  rwa [norm_iteratedFDeriv_eq_norm_iteratedDeriv] at this

/-- The normalized contraction from the slope bounds relative to the deficit
`1 - v`. The deficit cancels between the numerator and the denominator. -/
private theorem exists_contraction_jet (n M : ℕ) : ∃ N : ℕ, ∀ {Λ r : ℝ} {v : ℝ → ℝ},
    seedTrialOpThreshold n ≤ Λ → ContDiff ℝ ∞ v → 0 ≤ v r → v r < 1 →
    (∀ j ≤ n + 1, |iteratedDeriv j v r| ≤ Λ ^ M) →
    (∀ j, 1 ≤ j → j ≤ n + 1 → |iteratedDeriv j v r| ≤ (1 - v r) * Λ ^ M) →
    SeedTrialOpJet n (fun t => v t ^ 2 * deriv v t / (1 - v t ^ 2)) r (Λ ^ N) := by
  apply Exists.intro
  intro Λ r v hΛ hv h0 h1 hb hrel
  have h2 : (2 : ℝ) ≤ Λ := (two_le_seedTrialOpThreshold n).trans hΛ
  have hΛ₁ : (1 : ℝ) ≤ Λ := one_le_two.trans h2
  have hΛ₀ : (0 : ℝ) ≤ Λ := zero_le_one.trans hΛ₁
  have hd : 0 < 1 - v r := sub_pos.mpr h1
  have hdv : ContDiff ℝ ∞ (deriv v) := (contDiff_infty_iff_deriv.mp hv).2
  have hMpos : (1 : ℝ) ≤ Λ ^ M := one_le_pow₀ hΛ₁
  have same {f : ℝ → ℝ} {k : ℕ} (h : SeedTrialOpJet n f r (Λ ^ k)) :
      SeedTrialOpPair n Λ 0 k f f r := SeedTrialOpPair.same h hΛ₀ le_rfl
  have jv := same (seedTrialOpJet_of_iteratedDeriv hv fun j hj => hb j (by omega))
  have jd : SeedTrialOpPair n Λ 0 M (fun t => (1 - v r)⁻¹ * deriv v t)
      (fun t => (1 - v r)⁻¹ * deriv v t) r := by
    refine same (seedTrialOpJet_of_iteratedDeriv (contDiff_const.mul hdv) fun j hj => ?_)
    rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_pos (inv_pos.mpr hd),
      inv_mul_le_iff₀ hd, ← iteratedDeriv_succ']
    exact hrel (j + 1) (by omega) (by omega)
  have jw : SeedTrialOpPair n Λ 0 M (fun t => (1 - v r)⁻¹ * (1 - v t))
      (fun t => (1 - v r)⁻¹ * (1 - v t)) r := by
    refine same (seedTrialOpJet_of_iteratedDeriv
      (contDiff_const.mul (contDiff_const.sub hv)) fun j hj => ?_)
    rw [iteratedDeriv_const_mul_field, abs_mul, abs_of_pos (inv_pos.mpr hd),
      inv_mul_le_iff₀ hd]
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [iteratedDeriv_zero, abs_of_pos hd]
      exact le_mul_of_one_le_right hd.le hMpos
    · rw [iteratedDeriv_const_sub hj0, iteratedDeriv_neg, abs_neg]
      exact hrel j hj0 (by omega)
  have one : SeedTrialOpPair n Λ 0 0 (fun _ : ℝ => (1 : ℝ)) (fun _ => 1) r :=
    SeedTrialOpPair.const (by simp) hΛ₀ le_rfl
  have h3 := (((jv.mul jv hΛ le_rfl).mul jd hΛ le_rfl).mul
    (jw.inv hΛ le_rfl (by rw [inv_mul_cancel₀ hd.ne']; norm_num)
      (by rw [inv_mul_cancel₀ hd.ne']; norm_num)) hΛ le_rfl).mul
    ((one.add jv h2 le_rfl).inv hΛ le_rfl (by rw [abs_of_nonneg (by linarith)]; linarith)
      (by rw [abs_of_nonneg (by linarith)]; linarith)) hΛ le_rfl
  refine h3.left.congr (Eventually.of_forall fun t => ?_)
  change _ = v t * v t * ((1 - v r)⁻¹ * deriv v t) * ((1 - v r)⁻¹ * (1 - v t))⁻¹ * (1 + v t)⁻¹
  dsimp only
  rw [mul_inv, inv_inv, div_eq_mul_inv, show 1 - v t ^ 2 = (1 - v t) * (1 + v t) by ring, mul_inv]
  field_simp

/-- The slope at a radius in the unit interval has a deficit bounded below. -/
private theorem exp_le_deficit {v : ℝ → ℝ} {r : ℝ} (hr : r ∈ Icc 0 1) (h : v r ≤ radialReference r) :
    1 / 2 * Real.exp (-2) ≤ 1 - v r := by
  have h1 := (one_sub_radialReference_bounds hr.1).1
  have h2 : Real.exp (-2) ≤ Real.exp (-2 * r) := Real.exp_le_exp.mpr (by linarith [hr.2])
  have h3 : 1 / 2 * Real.exp (-2) ≤ 1 / 2 * (1 + r) * Real.exp (-2 * r) :=
    mul_le_mul (by linarith [hr.1]) h2 (Real.exp_nonneg _) (by linarith [hr.1])
  linarith

/-- Lemma 3.5 and the proof of Lemma 6.2 in the ball: for all small `ε`, every admissible exponent
and every regular radial background, the three radial functions of the trial operator have
derivatives through order `n` of polynomial size up to `ρ_+ + 1`. The exponent `N` depends only on
`n`; it is bound before the scale `ℓ`. -/
theorem eventually_seedTrialOpRadialBounds (n : ℕ) : ∃ N : ℕ, ∀ ℓ : ℝ, 0 < ℓ →
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ p : ℕ, Odd p → |(p : ℝ) - oddExponentParameter ℓ ε| ≤ 1 →
      let α : ℝ := 2 / ((p : ℝ) - 1)
      let L := ε ^ 2 * ℓ
      ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → Function.Even g →
        (∀ x ≠ 0, HasDerivAt (deriv g) (radialField α x (deriv g x)) x) →
        1 ≤ radialXi α L (radialCut ε) + 1 ∧ radialXi α L (radialCut ε) + 1 ≤ ε⁻¹ ^ 2 ∧
        SeedTrialOpRadialBounds n N ε α (radialXi α L (radialCut ε) + 1) g := by
  obtain ⟨N, hN⟩ := exists_contraction_jet n (4 * (n + 2) + 3)
  refine ⟨N + 4 * (n + 2) + 3, fun ℓ hℓ => ?_⟩
  choose A hA₀ hA using fun j : ℕ => eventually_abs_iteratedDeriv_acoustic_ratio_le_on_ball j hℓ
  choose B hB₀ hB using fun j : ℕ => eventually_abs_iteratedDeriv_radial_slope_le_on_ball j hℓ
  choose D hD₀ hD using fun j : ℕ =>
    eventually_radial_interior_iteratedDeriv_le (j + 1) j.succ_pos hℓ
  let R := Finset.range (n + 2)
  have hinf : Tendsto (fun ε : ℝ => ε⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  filter_upwards [self_mem_nhdsWithin, eventually_three_lt_radial_scale hℓ,
    nhdsWithin_le_nhds (Iio_mem_nhds (one_pos : (0 : ℝ) < 1)),
    (Finset.eventually_all R).mpr fun j _ => hA j,
    (Finset.eventually_all R).mpr fun j _ => hB j,
    (Finset.eventually_all R).mpr fun j _ => hD j,
    (Finset.eventually_all R).mpr fun j _ => hinf.eventually_ge_atTop (A j),
    (Finset.eventually_all R).mpr fun j _ => hinf.eventually_ge_atTop (B j),
    (Finset.eventually_all R).mpr fun j _ => hinf.eventually_ge_atTop (D j),
    hinf.eventually_ge_atTop (seedTrialOpThreshold n),
    hinf.eventually_ge_atTop (2 * Real.exp 2 + 4),
    tendsto_radialCut_atTop.eventually_ge_atTop 1,
    (tendsto_sq_mul_radialCut_zero ℓ).eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
    with ε hε hlarge hε₁ hAε hBε hDε hCA hCB hCD hthr hbig hK₁ hLK
  intro p _ hround α L g hg hge hode
  have hε' : 0 < ε := hε
  have hε₁' : ε ≤ 1 := le_of_lt hε₁
  have hK₁' : 1 ≤ radialCut ε := hK₁
  have hLK' : ε ^ 2 * ℓ * radialCut ε < 1 / 2 := hLK
  unfold oddExponentParameter at hround
  have hp5 : (5 : ℝ) < p := by linarith only [(abs_le.mp hround).1, hlarge]
  have hp0 : (0 : ℝ) < (p : ℝ) - 1 := by linarith only [hp5]
  have hα : 0 < α := div_pos two_pos hp0
  have hαhalf : α < 1 / 2 := (div_lt_iff₀ hp0).2 (by linarith only [hp5])
  have hL : 0 < L := mul_pos (pow_pos hε' 2) hℓ
  have hinv : |1 / α - L * Real.exp (1 / ε)| ≤ 1 / 2 := by
    have h1 : 1 / α = ((p : ℝ) - 1) / 2 := one_div_div _ _
    rw [h1]
    obtain ⟨h2, h3⟩ := abs_le.mp hround
    exact abs_le.mpr ⟨by linarith only [h2], by linarith only [h3]⟩
  have hlog := abs_log_rounded_radial_scale_sub_inv_le hα hαhalf hL hinv
  have hv : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hg).2
  have hvo : Function.Odd (deriv g) := fun x => by
    have h1 := deriv_comp_neg g x
    have h2 : (fun x ↦ g (-x)) = g := funext hge
    rw [h2] at h1
    linarith only [h1]
  have hv0 : deriv g 0 = 0 := hvo.map_zero
  have hcomp := radial_comparison_of_smooth_axis_solution hα (hαhalf.trans (by norm_num)) hv hv0
    hode
  have h1 : 1 ≤ ε⁻¹ := (one_le_inv₀ hε').mpr hε₁'
  have h0 : 0 ≤ ε⁻¹ := zero_le_one.trans h1
  have hαL : 0 < α * L := mul_pos hα hL
  have hαLK : α * L * radialCut ε ≤ 1 := by
    have h2 : α * (L * radialCut ε) ≤ 1 * (1 / 2) :=
      mul_le_mul (by linarith) hLK'.le (mul_nonneg hL.le (zero_le_one.trans hK₁')) zero_le_one
    rw [mul_assoc]
    linarith
  have hK₀ : 0 < radialCut ε := zero_lt_one.trans_le hK₁'
  have hprod : 0 < α * L * radialCut ε := mul_pos hαL hK₀
  have hξ : 0 ≤ radialXi α L (radialCut ε) := by
    unfold radialXi
    exact div_nonneg (Real.log_nonneg ((one_le_div hprod).mpr hαLK)) zero_le_two
  have hξ' : radialXi α L (radialCut ε) ≤ ε⁻¹ := by
    have h2 : Real.log (1 / (α * L * radialCut ε)) ≤ Real.log (1 / (α * L)) :=
      Real.log_le_log (one_div_pos.mpr hprod)
        (one_div_le_one_div_of_le hαL (le_mul_of_one_le_right hαL.le hK₁'))
    have h3 := (abs_le.mp hlog).2
    rw [one_div ε] at h3
    unfold radialXi
    linarith
  have hbig' : 2 * Real.exp 2 + 4 ≤ ε⁻¹ := hbig
  have hexp : 0 < Real.exp 2 := Real.exp_pos 2
  have hX : radialXi α L (radialCut ε) + 1 ≤ ε⁻¹ ^ 2 := by nlinarith
  have hodes := fun t ht => (hcomp t ht).1
  have hrefs := fun t ht => (hcomp t ht).2
  have hrange {s : ℝ} (hs : 0 ≤ s) : 0 ≤ deriv g s ∧ deriv g s < 1 ∧
      deriv g s ≤ radialReference s := by
    rcases hs.eq_or_lt with rfl | hs0
    · rw [hv0, radialReference_zero]
      exact ⟨le_rfl, zero_lt_one, le_rfl⟩
    · obtain ⟨-, h2, h3, -⟩ := hodes s hs0
      exact ⟨h2.le, by linarith, (hrefs s hs0).2⟩
  have mem {j : ℕ} (hj : j ≤ n + 1) : j ∈ R := Finset.mem_range.mpr (by omega)
  have hbase {s : ℝ} (hs : s ∈ Icc 0 (radialXi α L (radialCut ε) + 1)) {j : ℕ} (hj : j ≤ n + 1) :
      |iteratedDeriv j (deriv g) s| ≤ ε⁻¹ ^ (4 * (n + 1) + 1) :=
    (hBε j (mem hj) α hα hαhalf hinv hlog (deriv g) hvo hv hodes hrefs s hs).trans
      (const_div_pow_le hε' hε₁' (hCB j (mem hj)) hj)
  have hpow {a b : ℕ} (hab : a ≤ b) : ε⁻¹ ^ a ≤ ε⁻¹ ^ b := pow_le_pow_right₀ h1 hab
  refine ⟨by linarith, hX, ?_, ?_, ?_⟩
  · intro j hj s hs
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · rw [iteratedDeriv_zero]
      have h2 := (convex_Icc (0 : ℝ) s).norm_image_sub_le_of_norm_deriv_le (f := g) (C := 1)
        (fun x _ => hg.differentiable (by simp) x) (fun x hx => by
          obtain ⟨h3, h4, -⟩ := hrange hx.1
          rw [Real.norm_eq_abs, abs_of_nonneg h3]
          exact h4.le) (left_mem_Icc.mpr hs.1) (right_mem_Icc.mpr hs.1)
      rw [one_mul, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hs.1] at h2
      exact h2.trans ((hs.2.trans hX).trans (hpow (by omega)))
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have h2 : deriv (fun t => g t - g 0) = deriv g := by
        funext t
        exact deriv_sub_const _
      rw [iteratedDeriv_succ', h2]
      exact (hbase hs (by omega)).trans (hpow (by omega))
  · intro j hj s hs
    exact ((hAε j (mem (by omega)) α hα hαhalf hinv hlog (deriv g) hvo hv hodes hrefs s hs).trans
      (const_div_pow_le hε' hε₁' (hCA j (mem (by omega))) hj)).trans (hpow (by omega))
  · intro j hj s hs
    obtain ⟨h2, h3, h4⟩ := hrange hs.1
    have hd : 0 < 1 - deriv g s := sub_pos.mpr h3
    have h5 := hN hthr hv h2 h3 (fun i hi => (hbase hs hi).trans (hpow (by omega)))
      (fun i hi hi' => by
        rcases le_total 1 s with hs1 | hs1
        · obtain ⟨l, rfl⟩ : ∃ l, i = l + 1 := ⟨i - 1, by omega⟩
          have h6 := hDε l (mem (by omega)) α hα hαhalf hinv hlog (deriv g) hv0 hv hodes hrefs s
            ⟨hs1, hs.2⟩
          refine h6.trans ?_
          rw [mul_comm (D l), mul_div_assoc]
          exact mul_le_mul_of_nonneg_left ((const_div_pow_le hε' hε₁' (hCD l (mem (by omega)))
            hi').trans (hpow (by omega))) hd.le
        · have h6 := exp_le_deficit ⟨hs.1, hs1⟩ h4
          have h7 : 1 ≤ (1 - deriv g s) * ε⁻¹ := by
            have h8 : 1 / 2 * Real.exp (-2) * (2 * Real.exp 2) = 1 := by
              rw [Real.exp_neg]
              field_simp
            exact h8.symm.trans_le (mul_le_mul h6 (by linarith) (by positivity) hd.le)
          calc _ ≤ ε⁻¹ ^ (4 * (n + 1) + 1) := hbase hs hi'
            _ ≤ ((1 - deriv g s) * ε⁻¹) * ε⁻¹ ^ (4 * (n + 1) + 1) :=
              le_mul_of_one_le_left (pow_nonneg h0 _) h7
            _ = (1 - deriv g s) * ε⁻¹ ^ (4 * (n + 1) + 2) := by rw [pow_succ' _ (4 * (n + 1) + 1)]; ring
            _ ≤ _ := mul_le_mul_of_nonneg_left (hpow (by omega)) hd.le)
    exact (h5.abs_iteratedDeriv_le hj).trans (hpow (by omega))

end NLW
