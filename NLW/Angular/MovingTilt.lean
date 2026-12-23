module

public import NLW.Angular.Tilt
public import NLW.Angular.OutgoingTrace
import NLW.Angular.SignTrace
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The scalar moving-graph tilt in Section 4.1

The outgoing phase supplies the first variation of the time term. Clearing
the velocity denominators exposes its cancellation against the charge in
the radial displacement.
-/

public section

open scoped ContDiff

namespace NLW

/-- At zero displacement, the derivative of the outgoing wave in the scaled coordinate `κ = 1 - ε²
r` is the incoming charge times `-ε`, plus an explicit slow term of order `ε²`. For the moving graph
this is the jet of `D₀ Qᵒᵘᵗ` (`D₀` is the derivative `∂_Ω`), the quantity that enters the tilt. -/
theorem hasDerivAt_qOut_scaled_zero {N Λ : ℕ} {lam : ℝ × ℝ → ℝ}
    (hN : 1 ≤ N) (hΛ : 0 < Λ) (hlam : ContDiff ℝ ∞ lam)
    (hrange : ∀ y, lam y ∈ Set.Icc (0 : ℝ) 1) {ε : ℝ} (hε : ε ≠ 0)
    (y θ : ℝ × ℝ) :
    HasDerivAt (fun r : ℝ => qOut N Λ lam ε (1 - ε ^ 2 * r) y θ)
      (-ε * deriv (qIn N Λ lam 1 y θ) 0 - ε ^ 2 * qOutSlowTrace N Λ lam y θ) 0 := by
  have hcoord : HasDerivAt (fun r : ℝ => 1 - ε ^ 2 * r) (-(ε ^ 2)) 0 := by
    simpa only [id_eq, mul_one] using
      ((hasDerivAt_id (0 : ℝ)).const_mul (ε ^ 2)).const_sub 1
  have hpoint : 1 - ε ^ 2 * (0 : ℝ) = 1 := by rw [mul_zero, sub_zero]
  have hout : HasDerivAt (fun t => qOut N Λ lam ε t y θ)
      ((1 / ε) * deriv (qIn N Λ lam 1 y θ) 0 + qOutSlowTrace N Λ lam y θ)
      (1 - ε ^ 2 * 0) := by
    rw [hpoint]
    exact hasDerivAt_qOut_one hN hΛ hlam hrange ε y θ
  have hjet : ((1 / ε) * deriv (qIn N Λ lam 1 y θ) 0 + qOutSlowTrace N Λ lam y θ) *
      (-(ε ^ 2)) =
      -ε * deriv (qIn N Λ lam 1 y θ) 0 - ε ^ 2 * qOutSlowTrace N Λ lam y θ := by
    field_simp [hε]
    ring
  simpa only [Function.comp_def, hjet] using hout.comp 0 hcoord

/-- The incoming axial derivative appearing in the phase jet equals the function `q_z` of (3.33),
minus one quarter of the planar angular Laplacian of the prescribed potential. -/
theorem deriv_qIn_one_zero_eq_angular_charge {N Λ : ℕ} {lam : ℝ × ℝ → ℝ}
    (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) (hlam : ContDiff ℝ ∞ lam)
    (hrange : ∀ y, lam y ∈ Set.Icc (0 : ℝ) 1) (y θ : ℝ × ℝ) :
    let Q := angularPotential N (incidentAmplitude N Λ lam y)
    deriv (qIn N Λ lam 1 y θ) 0 =
      -(angularSecond Q (angularX N Λ) θ + angularSecond Q (angularY N Λ) θ) / 4 := by
  obtain ⟨_, _, htrace⟩ := exists_incident_trace hN hΛ
  exact ((htrace lam hlam hrange).2 y θ).2.deriv

/-- A second-derivative bound gives a quadratic remainder on either side
of zero. This form uses ordinary derivatives on the closed segment. -/
theorem abs_sub_sub_deriv_mul_le_of_abs_deriv_deriv_le {f : ℝ → ℝ} {r M : ℝ}
    (hf : ∀ t ∈ Set.uIcc 0 r, ContDiffAt ℝ 2 f t)
    (hM : ∀ t ∈ Set.uIcc 0 r, |deriv (deriv f) t| ≤ M) :
    |f r - f 0 - deriv f 0 * r| ≤ M * |r| ^ 2 := by
  have hconv := convex_uIcc (𝕜 := ℝ) (0 : ℝ) r
  have hM₀ := (abs_nonneg _).trans (hM 0 Set.left_mem_uIcc)
  have hdiff (t : ℝ) (ht : t ∈ Set.uIcc 0 r) : DifferentiableAt ℝ (deriv f) t :=
    ((hf t ht).derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hfirst (t : ℝ) (ht : t ∈ Set.uIcc 0 r) : |deriv f t - deriv f 0| ≤ M * |r| := by
    have h := hconv.norm_image_sub_le_of_norm_deriv_le hdiff
      (fun t ht => by simpa only [Real.norm_eq_abs] using hM t ht) Set.left_mem_uIcc ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero] at h
    have ht' : |t| ≤ |r| := by
      rcases Set.mem_uIcc.mp ht with ⟨h₀, htr⟩ | ⟨hrt, h₀⟩
      · rwa [abs_of_nonneg h₀, abs_of_nonneg (h₀.trans htr)]
      · rw [abs_of_nonpos h₀, abs_of_nonpos (hrt.trans h₀)]
        exact neg_le_neg hrt
    exact h.trans (mul_le_mul_of_nonneg_left ht' hM₀)
  have hlin (t : ℝ) (ht : t ∈ Set.uIcc 0 r) :
      HasDerivWithinAt (fun x => f x - deriv f 0 * x) (deriv f t - deriv f 0)
        (Set.uIcc 0 r) t := by
    have ht' := ((hf t ht).differentiableAt (by norm_num : (2 : ℕ∞ω) ≠ 0)).hasDerivAt
    simpa only [id_eq, mul_one] using
      (ht'.fun_sub ((hasDerivAt_id t).const_mul (deriv f 0))).hasDerivWithinAt
  have h := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hlin
    (fun t ht => by simpa only [Real.norm_eq_abs] using hfirst t ht)
    Set.left_mem_uIcc Set.right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, mul_zero, sub_zero] at h
  calc
    _ = |f r - deriv f 0 * r - f 0| := by congr 1; ring
    _ ≤ M * |r| * |r| := h
    _ = _ := by ring

/-- The outgoing right extension supplies smoothness across zero. Given a
bound `ε² M` on the second derivative in the scaled coordinate, the
phase jet gives the primitive `D₀B` variation with an explicit order-four
remainder. The slow trace is independent of epsilon. -/
theorem exists_abs_qOut_scaled_time_variation_le {N Λ : ℕ}
    (hN : 2457600 ≤ N) (hΛ : 0 < Λ) :
    ∃ δ > (0 : ℝ), ∀ {lam : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ lam →
      (∀ y, lam y ∈ Set.Icc (0 : ℝ) 1) →
      ∀ {ε r M : ℝ}, ε ≠ 0 → -(ε ^ 2 * r) ≤ δ → ∀ y θ : ℝ × ℝ,
      let f := fun t : ℝ => qOut N Λ lam ε (1 - ε ^ 2 * t) y θ
      (∀ t ∈ Set.uIcc 0 r, |deriv (deriv f) t| ≤ ε ^ 2 * M) →
      |ε ^ 2 * f r - ε ^ 2 * f 0 + ε ^ 3 * r * deriv (qIn N Λ lam 1 y θ) 0| ≤
        ε ^ 4 * (M * |r| ^ 2 + |r| * |qOutSlowTrace N Λ lam y θ|) := by
  obtain ⟨δ, hδ, hext⟩ := exists_qOut_right_extension hN hΛ
  refine ⟨δ, hδ, ?_⟩
  intro lam hlam hrange ε r M hε hr y θ f hM
  have hsmooth (t : ℝ) (ht : t ∈ Set.uIcc 0 r) : ContDiffAt ℝ 2 f t := by
    have hd : 1 - ε ^ 2 * t ≤ 1 + δ := by
      rcases Set.mem_uIcc.mp ht with ⟨ht₀, _⟩ | ⟨hrt, _⟩
      · have h := mul_nonneg (sq_nonneg ε) ht₀
        linarith only [h, hδ]
      · have h := mul_le_mul_of_nonneg_left hrt (sq_nonneg ε)
        linarith only [h, hr]
    have houter := (hext lam hlam hrange).2 ε (1 - ε ^ 2 * t) hd y θ
    have hinner : ContDiffAt ℝ 2 (fun u : ℝ => (1 - ε ^ 2 * u, y, θ)) t := by fun_prop
    have hcomp := (houter.of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)).comp t hinner
    simpa only [Function.comp_def, f] using hcomp
  have hN₁ : 1 ≤ N := (by decide : 1 ≤ (2457600 : ℕ)).trans hN
  have hjet : deriv f 0 =
      -ε * deriv (qIn N Λ lam 1 y θ) 0 - ε ^ 2 * qOutSlowTrace N Λ lam y θ :=
    (hasDerivAt_qOut_scaled_zero hN₁ hΛ hlam hrange hε y θ).deriv
  have hrem := abs_sub_sub_deriv_mul_le_of_abs_deriv_deriv_le hsmooth hM
  have hshift : |ε ^ 2 * qOutSlowTrace N Λ lam y θ * r| =
      ε ^ 2 * (|r| * |qOutSlowTrace N Λ lam y θ|) := by
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ε)]
    ring
  calc
    _ = |ε ^ 2 * ((f r - f 0 - deriv f 0 * r) -
          ε ^ 2 * qOutSlowTrace N Λ lam y θ * r)| := by congr 1; rw [hjet]; ring
    _ ≤ ε ^ 2 * (|f r - f 0 - deriv f 0 * r| + |ε ^ 2 * qOutSlowTrace N Λ lam y θ * r|) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg ε), sub_eq_add_neg]
      exact mul_le_mul_of_nonneg_left
        ((abs_add_le _ _).trans_eq (by rw [abs_neg])) (sq_nonneg ε)
    _ ≤ ε ^ 2 * (ε ^ 2 * M * |r| ^ 2 + ε ^ 2 * (|r| * |qOutSlowTrace N Λ lam y θ|)) :=
      mul_le_mul_of_nonneg_left (add_le_add hrem hshift.le) (sq_nonneg ε)
    _ = _ := by ring

/-- Exact cleared-denominator tilt difference. The input differences are
measured from the radial shifts `-ε² r`, `ε² r (1 - Z)`, and `-ε³ r Z` of
the graph, velocity, and time derivative, respectively. The order-two
charge cancels, leaving a product with `1 - U U₀`. -/
theorem graph_tilt_sub_mul_eq_moving {ε U U₀ : ℝ}
    (hε : ε ≠ 0) (hU : U ≠ 0) (hU₀ : U₀ ≠ 0)
    (r Z B B₀ d d₀ : ℝ) (y y₀ : ℝ × ℝ) :
    (graphTilt ε B U d y - graphTilt ε B₀ U₀ d₀ y₀) * (U * U₀) =
      (U * U₀) * ((B - B₀ + ε ^ 2 * r) - (d - d₀ + ε ^ 3 * r * Z) / ε +
        (planarNormSq y - planarNormSq y₀) / (4 * ε ^ 2)) +
      (U - U₀ - ε ^ 2 * r * (1 - Z)) + ε ^ 2 * r * (1 - Z) * (1 - U * U₀) := by
  have hrecip : (1 / U₀ - 1 / U) * (U * U₀) = U - U₀ := by
    field_simp [hU, hU₀]
  have htime : ε ^ 3 * r * Z / ε = ε ^ 2 * r * Z := by
    apply (div_eq_iff hε).2
    ring
  unfold graphTilt
  calc
    _ = (U * U₀) * ((B - B₀) - (d - d₀) / ε +
        (planarNormSq y - planarNormSq y₀) / (4 * ε ^ 2)) +
        (1 / U₀ - 1 / U) * (U * U₀) := by ring
    _ = _ := by rw [hrecip, add_div, htime]; ring

/-- Pointwise moving-tilt estimate from the primitive variations and endpoint
velocity bounds. The same budget `K` can be chosen as a polynomial in
`1 + |r|`. Both the cleared estimate and the normalized estimate retain
the charge dependence. -/
theorem abs_graph_tilt_sub_le_moving
    {ε r Z B B₀ U U₀ d d₀ K : ℝ} {y y₀ : ℝ × ℝ}
    (hε : 0 < ε) (hsmall : ε * K ≤ 1 / 2)
    (hU : |U - 1| ≤ ε * K) (hU₀ : |U₀ - 1| ≤ ε * K)
    (hB : |B - B₀ + ε ^ 2 * r| ≤ ε ^ 3 * K)
    (hR : |U - U₀ - ε ^ 2 * r * (1 - Z)| ≤ ε ^ 3 * K)
    (hd : |d - d₀ + ε ^ 3 * r * Z| ≤ ε ^ 4 * K)
    (hy : |planarNormSq y - planarNormSq y₀| ≤ ε ^ 5 * K) :
    |(graphTilt ε B U d y - graphTilt ε B₀ U₀ d₀ y₀) * (U * U₀)| ≤
      ε ^ 3 * K * (7 + 3 * |r| * |1 - Z|) ∧
    |graphTilt ε B U d y / ε ^ 2 - graphTilt ε B₀ U₀ d₀ y₀ / ε ^ 2| ≤
      4 * ε * K * (7 + 3 * |r| * |1 - Z|) := by
  have hK : 0 ≤ K := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hU) hε
  have hUlo : (1 / 2 : ℝ) ≤ U := by linarith only [hsmall, (abs_le.mp hU).1]
  have hUhi : U ≤ (3 / 2 : ℝ) := by linarith only [hsmall, (abs_le.mp hU).2]
  have hU₀lo : (1 / 2 : ℝ) ≤ U₀ := by linarith only [hsmall, (abs_le.mp hU₀).1]
  have hU₀hi : U₀ ≤ (3 / 2 : ℝ) := by linarith only [hsmall, (abs_le.mp hU₀).2]
  have hUpos : 0 < U := by linarith only [hUlo]
  have hU₀pos : 0 < U₀ := by linarith only [hU₀lo]
  have hprodlo : (1 / 4 : ℝ) ≤ U * U₀ := by
    calc
      _ = (1 / 2 : ℝ) * (1 / 2) := by norm_num
      _ ≤ _ := mul_le_mul hUlo hU₀lo (by norm_num) hUpos.le
  have hprodhi : U * U₀ ≤ (9 / 4 : ℝ) := by
    calc
      _ ≤ (3 / 2 : ℝ) * (3 / 2) := mul_le_mul hUhi hU₀hi hU₀pos.le (by norm_num)
      _ = _ := by norm_num
  have hprod : |1 - U * U₀| ≤ 3 * (ε * K) := by
    have hcross : |U * (U₀ - 1)| ≤ (3 / 2) * (ε * K) := by
      rw [abs_mul, abs_of_nonneg hUpos.le]
      exact mul_le_mul hUhi hU₀ (abs_nonneg _) (by norm_num)
    rw [abs_sub_comm]
    calc
      _ = |U * (U₀ - 1) + (U - 1)| := by congr 1; ring
      _ ≤ |U * (U₀ - 1)| + |U - 1| := abs_add_le _ _
      _ ≤ _ := by linarith only [hcross, hU, mul_nonneg hε.le hK]
  have ht : |(d - d₀ + ε ^ 3 * r * Z) / ε| ≤ ε ^ 3 * K := by
    rw [abs_div, abs_of_pos hε]
    apply (div_le_iff₀ hε).2
    convert hd using 1
    ring
  have ha : |(planarNormSq y - planarNormSq y₀) / (4 * ε ^ 2)| ≤ ε ^ 3 * K / 4 := by
    have hden : 0 < 4 * ε ^ 2 := by positivity
    rw [abs_div, abs_of_pos hden]
    apply (div_le_iff₀ hden).2
    convert hy using 1
    ring
  have hsum : |(B - B₀ + ε ^ 2 * r) - (d - d₀ + ε ^ 3 * r * Z) / ε +
        (planarNormSq y - planarNormSq y₀) / (4 * ε ^ 2)| ≤ (9 / 4) * (ε ^ 3 * K) := by
    rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl) |>.trans ?_
    rw [abs_neg]
    exact (add_le_add (add_le_add hB ht) ha).trans_eq (by ring)
  have hweighted :
      |(U * U₀) * ((B - B₀ + ε ^ 2 * r) - (d - d₀ + ε ^ 3 * r * Z) / ε +
        (planarNormSq y - planarNormSq y₀) / (4 * ε ^ 2))| ≤ (6 : ℝ) * (ε ^ 3 * K) := by
    rw [abs_mul, abs_of_pos (mul_pos hUpos hU₀pos)]
    calc
      _ ≤ (9 / 4 : ℝ) * ((9 / 4) * (ε ^ 3 * K)) :=
        mul_le_mul hprodhi hsum (abs_nonneg _) (by norm_num)
      _ = ((9 / 4 : ℝ) * (9 / 4)) * (ε ^ 3 * K) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have hcharge : |ε ^ 2 * r * (1 - Z) * (1 - U * U₀)| ≤
      ε ^ 3 * K * (3 * |r| * |1 - Z|) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ε)]
    calc
      _ ≤ ε ^ 2 * |r| * |1 - Z| * (3 * (ε * K)) :=
        mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = _ := by ring
  have hcleared : |(graphTilt ε B U d y - graphTilt ε B₀ U₀ d₀ y₀) * (U * U₀)| ≤
      ε ^ 3 * K * (7 + 3 * |r| * |1 - Z|) := by
    rw [graph_tilt_sub_mul_eq_moving hε.ne' hUpos.ne' hU₀pos.ne']
    exact (((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans
      (add_le_add (add_le_add hweighted hR) hcharge)).trans_eq (by ring)
  refine ⟨hcleared, ?_⟩
  rw [abs_mul, abs_of_pos (mul_pos hUpos hU₀pos)] at hcleared
  rw [← sub_div, abs_div, abs_of_pos (pow_pos hε 2)]
  apply (div_le_iff₀ (pow_pos hε 2)).2
  have hquarter :=
    (mul_le_mul_of_nonneg_left hprodlo (abs_nonneg
      (graphTilt ε B U d y - graphTilt ε B₀ U₀ d₀ y₀))).trans hcleared
  calc
    _ = |graphTilt ε B U d y - graphTilt ε B₀ U₀ d₀ y₀| * (1 / 4) * 4 := by ring
    _ ≤ (ε ^ 3 * K * (7 + 3 * |r| * |1 - Z|)) * 4 :=
      mul_le_mul_of_nonneg_right hquarter (by norm_num)
    _ = _ := by ring

/-- Transport the frozen scalar sign calculation to the moving graph and
replace the endpoint heat Laplacian by its target. The absolute error is
the sum of the moving-graph budget, the frozen error, and half the heat
trace error. -/
theorem abs_moving_graph_tilt_sub_heat_mean_le
    {ε r Z B B₀ U U₀ d d₀ K m T F divFlux R E : ℝ} {y y₀ : ℝ × ℝ}
    (hε : 0 < ε) (hsmall : ε * K ≤ 1 / 2)
    (hU : |U - 1| ≤ ε * K) (hU₀ : |U₀ - 1| ≤ ε * K)
    (hB : |B - B₀ + ε ^ 2 * r| ≤ ε ^ 3 * K)
    (hR : |U - U₀ - ε ^ 2 * r * (1 - Z)| ≤ ε ^ 3 * K)
    (hd : |d - d₀ + ε ^ 3 * r * Z| ≤ ε ^ 4 * K)
    (hy : |planarNormSq y - planarNormSq y₀| ≤ ε ^ 5 * K)
    (hfrozen : graphTilt ε B₀ U₀ d₀ y₀ / ε ^ 2 = m + T / 2 - divFlux / 4 + R)
    (htrace : |F - T| ≤ E) :
    |graphTilt ε B U d y / ε ^ 2 - (m + F / 2 - divFlux / 4)| ≤
      4 * ε * K * (7 + 3 * |r| * |1 - Z|) + (|R| + E / 2) := by
  have hmove := (abs_graph_tilt_sub_le_moving hε hsmall hU hU₀ hB hR hd hy).2
  have hheat : |graphTilt ε B₀ U₀ d₀ y₀ / ε ^ 2 - (m + F / 2 - divFlux / 4)| ≤
      |R| + E / 2 := by
    simpa only [neg_neg] using abs_angular_mean_error_le_of_heat_trace
      (Γ := -(graphTilt ε B₀ U₀ d₀ y₀ / ε ^ 2))
      (by simpa only [neg_neg] using hfrozen) htrace
  have htriangle := dist_triangle (graphTilt ε B U d y / ε ^ 2)
    (graphTilt ε B₀ U₀ d₀ y₀ / ε ^ 2) (m + F / 2 - divFlux / 4)
  exact (by simpa only [Real.dist_eq] using htriangle :
    |graphTilt ε B U d y / ε ^ 2 - (m + F / 2 - divFlux / 4)| ≤
      |graphTilt ε B U d y / ε ^ 2 - graphTilt ε B₀ U₀ d₀ y₀ / ε ^ 2| +
      |graphTilt ε B₀ U₀ d₀ y₀ / ε ^ 2 - (m + F / 2 - divFlux / 4)|).trans
    (add_le_add hmove hheat)

end NLW
