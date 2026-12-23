module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Radial core orientation

The radial reference symbols in Section 7.5 have norm `k = √(π² + ‖l‖²)` and drift `v_b π`. Angular
momentum is expressed in a parallel frame. All equations are pointwise away from zero momentum.
-/

public section

namespace NLW

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E]

/-- The radial reference norm symbol in frame momenta. -/
@[expose] noncomputable def rayCoreK (p : ℝ) (l : E) : ℝ :=
  Real.sqrt (p ^ 2 + ‖l‖ ^ 2)

/-- The radial direction cosine of the reference frame momenta. -/
@[expose] noncomputable def rayCoreCosine (p : ℝ) (l : E) : ℝ :=
  p / rayCoreK p l

/-- The square of the radial norm symbol. -/
theorem rayCoreK_sq (p : ℝ) (l : E) : rayCoreK p l ^ 2 = p ^ 2 + ‖l‖ ^ 2 :=
  Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))

variable [InnerProductSpace ℝ E]

/-- Differentiating the radial reference norm along a momentum curve. -/
theorem hasDerivAt_rayCoreK {p : ℝ → ℝ} {l : ℝ → E} {t dp : ℝ} {dl : E}
    (hp : HasDerivAt p dp t) (hl : HasDerivAt l dl t) (hk : 0 < rayCoreK (p t) (l t)) :
    HasDerivAt (fun s => rayCoreK (p s) (l s))
      ((p t * dp + ⟪l t, dl⟫) / rayCoreK (p t) (l t)) t := by
  have hne : p t ^ 2 + ‖l t‖ ^ 2 ≠ 0 := by
    rw [← rayCoreK_sq]
    exact pow_ne_zero _ hk.ne'
  have hd := HasDerivAt.sqrt (HasDerivAt.add (hp.pow 2) hl.norm_sq) hne
  refine hd.congr_deriv ?_
  change (_ / (2 * rayCoreK (p t) (l t))) = _
  simp only [Nat.reduceSub, pow_one]
  field_simp [hk.ne']
  ring

/-- The radial fiber derivative of the reference Hamiltonian gives the radial velocity `n_c - v v_b`
in (7.25). -/
theorem hasDerivAt_rayCoreHamiltonian_radial {p v vb : ℝ} {l : E}
    (hk : 0 < rayCoreK p l) :
    HasDerivAt (fun q => rayCoreK q l - v * (vb * q)) (rayCoreCosine p l - v * vb) p := by
  have hnorm := hasDerivAt_rayCoreK (hasDerivAt_id p) (hasDerivAt_const p l) hk
  have hdrift := HasDerivAt.const_mul v (HasDerivAt.const_mul vb (hasDerivAt_id p))
  simpa only [id_eq, mul_one, inner_zero_right, add_zero, rayCoreCosine] using
    HasDerivAt.fun_sub hnorm hdrift

/-- The cosine equation with additive errors `ep` and `el` in the evaluated frame
momentum equations. Here `a = A_c′/A_c`. The opposite contributions from the
norm part of the Hamiltonian cancel in the norm derivative, and the common
dilation `δ v` cancels in the quotient. The control enters by its value at the
given time and requires no derivative. -/
theorem hasDerivAt_rayCoreCosine_add_errors
    {p : ℝ → ℝ} {l : ℝ → E} {t a v vb dvb δ ep : ℝ} {el : E}
    (hk : 0 < rayCoreK (p t) (l t))
    (hp : HasDerivAt p
      (v * dvb * p t + a * (‖l t‖ ^ 2 / rayCoreK (p t) (l t)) + δ * v * p t + ep) t)
    (hl : HasDerivAt l
      ((-a * (rayCoreCosine (p t) (l t) - v * vb) + δ * v) • l t + el) t) :
    let k := rayCoreK (p t) (l t)
    let n := rayCoreCosine (p t) (l t)
    HasDerivAt (fun s => rayCoreCosine (p s) (l s))
      ((1 - n ^ 2) * ((1 - v * vb * n) * a + v * dvb * n) +
        ((1 - n ^ 2) * ep - n * (⟪l t, el⟫ / k)) / k) t := by
  dsimp only
  have hder := HasDerivAt.div hp (hasDerivAt_rayCoreK hp hl hk) hk.ne'
  unfold rayCoreCosine at hder ⊢
  refine hder.congr_deriv ?_
  simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  have hl_sq : ‖l t‖ ^ 2 = rayCoreK (p t) (l t) ^ 2 - p t ^ 2 := by
    linarith only [rayCoreK_sq (p t) (l t)]
  rw [hl_sq]
  field_simp [hk.ne']
  ring

/-- The radial direction-cosine equation of (7.25) from the unperturbed frame momentum equations. -/
theorem hasDerivAt_rayCoreCosine
    {p : ℝ → ℝ} {l : ℝ → E} {t a v vb dvb δ : ℝ}
    (hk : 0 < rayCoreK (p t) (l t))
    (hp : HasDerivAt p
      (v * dvb * p t + a * (‖l t‖ ^ 2 / rayCoreK (p t) (l t)) + δ * v * p t) t)
    (hl : HasDerivAt l
      ((-a * (rayCoreCosine (p t) (l t) - v * vb) + δ * v) • l t) t) :
    let n := rayCoreCosine (p t) (l t)
    HasDerivAt (fun s => rayCoreCosine (p s) (l s))
      ((1 - n ^ 2) * ((1 - v * vb * n) * a + v * dvb * n)) t := by
  simpa only [add_zero, mul_zero, inner_zero_right, zero_div, sub_zero] using
    hasDerivAt_rayCoreCosine_add_errors (ep := 0) (el := (0 : E)) hk
      (by simpa only [add_zero] using hp) (by simpa only [add_zero] using hl)

/-- The cosine derivative changes by at most `2 η a` when the absolute
radial error and the angular error norm are each at most `η k a`. -/
theorem abs_deriv_rayCoreCosine_sub_le
    {p : ℝ → ℝ} {l : ℝ → E} {t a v vb dvb δ ep η : ℝ} {el : E}
    (hk : 0 < rayCoreK (p t) (l t))
    (hp : HasDerivAt p
      (v * dvb * p t + a * (‖l t‖ ^ 2 / rayCoreK (p t) (l t)) + δ * v * p t + ep) t)
    (hl : HasDerivAt l
      ((-a * (rayCoreCosine (p t) (l t) - v * vb) + δ * v) • l t + el) t)
    (hep : |ep| ≤ η * rayCoreK (p t) (l t) * a)
    (hel : ‖el‖ ≤ η * rayCoreK (p t) (l t) * a) :
    let n := rayCoreCosine (p t) (l t)
    |deriv (fun s => rayCoreCosine (p s) (l s)) t -
      (1 - n ^ 2) * ((1 - v * vb * n) * a + v * dvb * n)| ≤ 2 * η * a := by
  dsimp only
  let k := rayCoreK (p t) (l t)
  let n := rayCoreCosine (p t) (l t)
  have hk_sq : k ^ 2 = p t ^ 2 + ‖l t‖ ^ 2 := rayCoreK_sq _ _
  have hp_le : |p t| ≤ k := by
    nlinarith only [hk_sq, sq_nonneg ‖l t‖, sq_abs (p t), abs_nonneg (p t), hk.le]
  have hl_le : ‖l t‖ ≤ k := by
    nlinarith only [hk_sq, sq_nonneg (p t), norm_nonneg (l t), hk.le]
  have hn : |n| ≤ 1 := by
    change |p t / k| ≤ 1
    rw [abs_div, abs_of_pos hk, div_le_one₀ hk]
    exact hp_le
  have hn_sq : n ^ 2 ≤ 1 := by
    nlinarith only [hn, sq_abs n, abs_nonneg n]
  have hrad : |(1 - n ^ 2) * ep| ≤ |ep| := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hn_sq)]
    exact mul_le_of_le_one_left (abs_nonneg ep) (sub_le_self _ (sq_nonneg n))
  have hang : |n * (⟪l t, el⟫ / k)| ≤ ‖el‖ := by
    rw [abs_mul, abs_div, abs_of_pos hk]
    calc
      |n| * (|⟪l t, el⟫| / k) ≤ |⟪l t, el⟫| / k :=
        mul_le_of_le_one_left (div_nonneg (abs_nonneg _) hk.le) hn
      _ ≤ ‖el‖ := (div_le_iff₀ hk).2 <| calc
        |⟪l t, el⟫| ≤ ‖l t‖ * ‖el‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖el‖ * k := by
          rw [mul_comm ‖el‖ k]
          exact mul_le_mul_of_nonneg_right hl_le (norm_nonneg el)
  rw [(hasDerivAt_rayCoreCosine_add_errors hk hp hl).deriv, add_sub_cancel_left]
  change |((1 - n ^ 2) * ep - n * (⟪l t, el⟫ / k)) / k| ≤ 2 * η * a
  rw [abs_div, abs_of_pos hk, div_le_iff₀ hk]
  calc
    |(1 - n ^ 2) * ep - n * (⟪l t, el⟫ / k)| ≤
        |(1 - n ^ 2) * ep| + |n * (⟪l t, el⟫ / k)| := abs_sub _ _
    _ ≤ η * k * a + η * k * a := add_le_add (hrad.trans hep) (hang.trans hel)
    _ = 2 * η * a * k := by ring

/-- The radial cosine rate is at least `3 a/8` on the band `|n| ≤ 2 n₀`,
with an explicit choice of band width for controls bounded by `C₀`. -/
theorem ray_core_rate_ge
    {a v vb dvb n n₀ C₀ : ℝ}
    (ha : 0 ≤ a) (hdvb : 0 ≤ dvb) (hdvb_upper : dvb ≤ 4 * a)
    (hv : |v| ≤ C₀) (hvb : |vb| ≤ 1) (hn : |n| ≤ 2 * n₀)
    (hn₀ : 4 * n₀ ≤ 1) (hwidth : 20 * C₀ * n₀ ≤ 1) :
    3 * a / 8 ≤ (1 - n ^ 2) * ((1 - v * vb * n) * a + v * dvb * n) := by
  have hC₀ := (abs_nonneg v).trans hv
  have hn_half : |n| ≤ 1 / 2 := by linarith only [hn, hn₀]
  have hfactor : 3 / 4 ≤ 1 - n ^ 2 := by
    nlinarith only [hn_half, abs_nonneg n, sq_abs n]
  have hvn : |v| * |n| ≤ 1 / 10 := calc
    _ ≤ C₀ * (2 * n₀) := mul_le_mul hv hn (abs_nonneg _) hC₀
    _ ≤ _ := by linarith only [hwidth]
  have hdrift : |v * vb * n| ≤ 1 / 10 := by
    rw [abs_mul, abs_mul, mul_right_comm |v| |vb| |n|]
    exact (mul_le_of_le_one_right (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hvb).trans hvn
  have hvelocity : |v * dvb * n| ≤ 2 * a / 5 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hdvb, mul_right_comm |v| dvb |n|]
    calc
      _ ≤ (1 / 10) * (4 * a) :=
        mul_le_mul hvn hdvb_upper hdvb (by norm_num)
      _ = _ := by ring
  have hbracket : a / 2 ≤ (1 - v * vb * n) * a + v * dvb * n := by
    have h1 := mul_le_mul_of_nonneg_right ((le_abs_self (v * vb * n)).trans hdrift) ha
    have h2 := (abs_le.mp hvelocity).1
    linarith only [h1, h2]
  calc
    3 * a / 8 = (3 / 4) * (a / 2) := by ring
    _ ≤ _ := mul_le_mul hfactor hbracket
      (by linarith only [ha]) (by linarith only [hfactor])

/-- In the orientation band, errors of size `η k a` in each momentum equation
leave the cosine derivative at least `a/8`. In particular, when `a ≥ 1/4`
the derivative is at least `1/32`. -/
theorem deriv_rayCoreCosine_ge_of_add_errors
    {p : ℝ → ℝ} {l : ℝ → E} {t a v vb dvb δ ep η n₀ C₀ : ℝ} {el : E}
    (hk : 0 < rayCoreK (p t) (l t))
    (hp : HasDerivAt p
      (v * dvb * p t + a * (‖l t‖ ^ 2 / rayCoreK (p t) (l t)) + δ * v * p t + ep) t)
    (hl : HasDerivAt l
      ((-a * (rayCoreCosine (p t) (l t) - v * vb) + δ * v) • l t + el) t)
    (hep : |ep| ≤ η * rayCoreK (p t) (l t) * a)
    (hel : ‖el‖ ≤ η * rayCoreK (p t) (l t) * a)
    (hη : η ≤ 1 / 8) (ha : 1 / 4 ≤ a) (hdvb : 0 ≤ dvb) (hdvb_upper : dvb ≤ 4 * a)
    (hv : |v| ≤ C₀) (hvb : |vb| ≤ 1) (hn : |rayCoreCosine (p t) (l t)| ≤ 2 * n₀)
    (hn₀ : 4 * n₀ ≤ 1) (hwidth : 20 * C₀ * n₀ ≤ 1) :
    1 / 32 ≤ a / 8 ∧ a / 8 ≤ deriv (fun s => rayCoreCosine (p s) (l s)) t := by
  have ha_nonneg : 0 ≤ a := by linarith only [ha]
  have herror := (abs_le.mp (abs_deriv_rayCoreCosine_sub_le hk hp hl hep hel)).1
  have hrate := ray_core_rate_ge ha_nonneg hdvb hdvb_upper hv hvb hn hn₀ hwidth
  have hsmall := mul_le_mul_of_nonneg_right hη ha_nonneg
  exact ⟨by linarith only [ha], by linarith only [herror, hrate, hsmall]⟩

end NLW
