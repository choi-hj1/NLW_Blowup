module

public import NLW.Radial.BasicBCloseConnectBall
public import NLW.Radial.JoinedHighOrderActualBounds
import all NLW.Radial.JoinedHighOrderActualCoefficients
import NLW.Radial.CutScale
import NLW.Radial.JoinedKernelSupports
import NLW.Radial.PhysicalJoinedCollar
import NLW.Radial.RatioExpansion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The parameters of the joined linear problem

Section 5.1. The parameters are `ε, ℓ, α`, the regular radial slope `v`, the phase velocity `Ω` and
the exponent `N₀` of the angular localization. The condition `cap` says that the ball reaches the
scaled coordinate `κ = 3 K` with a positive hyperbolic radius; it holds for all small `ε`. From
these data the file constructs the hyperbolic radius `ξ(x)`, the phase `-H_b / ε` and the amplitude
`d_b` of the change of representation as smooth functions on the whole line, constant outside a
neighborhood of the interface, and proves that the coefficients of the outer operator are smooth.
The files on this problem use the following letters. The number `K` is `κ₊` in the paper, the radius
`ξ` is `ρ`, the variable `x` with the endpoints `x_-` and `x_c` is `z` with `z₋` and `z₊`, the clock
`r` of the ball is `ρ_*` up to a constant, the scale `ℓ` is `L₀`, the number `k = 1 + 2 α` is `ℓ`,
the weights `ρ` and `ρ_c` are `ϖ` and `ϖ₊`, the numbers `λ` and `η` of the multiplier are `ε₁` and
`ϑ`, the functions `t` and `a₁` are `φ` and `φ₁`, the operator `L_x` is `L_z`, the coefficients
`P_b` and `P₁` are `Υ_b` and `Υ₁`, `q_b` is `ε² Q_b / (4 Υ_b)`, the width `τ` of the averages is
`ς`, the operator `S₀` is `𝒬`, the cutoff `θ` and the words `Y^b` in the commuted equations are `χ`
and `Z^b`, the order `m` is `n`, and the energy `𝔅` is `𝓔`. The number `S` is the radius `J / ε`.
Where the letters `D₀`, `D_a` (the derivative in the slow time) and `ℋ_j` occur, they stand for `∂_Ω
= Ω · ∂_Θ`, `∂_τ = ε⁻¹ ∂_Ω` and `𝒴_j`.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace NLW

section Cutoff

/-- A smooth function which is one on `[a + 1/10, b - 1/10]` and zero outside `(a, b)`. -/
@[expose] noncomputable def joinedLinearBand (a b t : ℝ) : ℝ :=
  Real.smoothTransition (10 * (t - a)) * Real.smoothTransition (10 * (b - t))

theorem contDiff_joinedLinearBand (a b : ℝ) : ContDiff ℝ ∞ (joinedLinearBand a b) :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul (contDiff_const.sub contDiff_id)))

theorem joinedLinearBand_mem_Icc (a b t : ℝ) : joinedLinearBand a b t ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
    (mul_le_of_le_one_left (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)⟩

theorem joinedLinearBand_eq_one {a b t : ℝ} (h₁ : a + 1 / 10 ≤ t) (h₂ : t ≤ b - 1 / 10) :
    joinedLinearBand a b t = 1 := by
  rw [joinedLinearBand, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

theorem joinedLinearBand_eq_zero {a b t : ℝ} (h : t ≤ a ∨ b ≤ t) : joinedLinearBand a b t = 0 := by
  rcases h with h | h
  · rw [joinedLinearBand, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  · rw [joinedLinearBand, Real.smoothTransition.zero_of_nonpos (x := 10 * (b - t)) (by linarith),
      mul_zero]

/-- The scaled coordinate near the interface. For `K > 0` it is `κ` on `[0.8 K, 1.7 K]` and `K`
outside `(0.7 K, 1.8 K)`. -/
@[expose] noncomputable def joinedLinearClamp (K κ : ℝ) : ℝ :=
  K + joinedLinearBand (7 / 10) (9 / 5) (κ / K) * (κ - K)

theorem contDiff_joinedLinearClamp (K : ℝ) : ContDiff ℝ ∞ (joinedLinearClamp K) :=
  contDiff_const.add (((contDiff_joinedLinearBand _ _).comp (contDiff_id.div_const K)).mul
    (contDiff_id.sub contDiff_const))

theorem joinedLinearClamp_eq {K κ : ℝ} (hK : 0 < K) (h₁ : 4 / 5 * K ≤ κ) (h₂ : κ ≤ 17 / 10 * K) :
    joinedLinearClamp K κ = κ := by
  rw [joinedLinearClamp, joinedLinearBand_eq_one, one_mul, add_sub_cancel]
  · rw [le_div_iff₀ hK]
    linarith
  · rw [div_le_iff₀ hK]
    linarith

theorem joinedLinearClamp_mem_Icc {K : ℝ} (hK : 0 < K) (κ : ℝ) :
    joinedLinearClamp K κ ∈ Icc (7 / 10 * K) (9 / 5 * K) := by
  have hb := joinedLinearBand_mem_Icc (7 / 10) (9 / 5) (κ / K)
  by_cases h : κ / K ≤ 7 / 10 ∨ 9 / 5 ≤ κ / K
  · rw [joinedLinearClamp, joinedLinearBand_eq_zero h, zero_mul, add_zero]
    constructor <;> linarith
  · obtain ⟨h₁, h₂⟩ := not_or.mp h
    rw [not_le, lt_div_iff₀ hK] at h₁
    rw [not_le, div_lt_iff₀ hK] at h₂
    rw [joinedLinearClamp]
    set b := joinedLinearBand (7 / 10) (9 / 5) (κ / K)
    constructor
    · nlinarith [mul_nonneg hb.1 (sub_nonneg.2 h₁.le), mul_nonneg (sub_nonneg.2 hb.2) hK.le]
    · nlinarith [mul_nonneg hb.1 (sub_nonneg.2 h₂.le), mul_nonneg (sub_nonneg.2 hb.2) hK.le]

end Cutoff

/-- The parameters of the joined linear problem of Section 5.1. -/
structure JoinedParams where
  /-- The small parameter. -/
  ε : ℝ
  /-- The scale `ℓ` of the exponent. -/
  ℓ : ℝ
  /-- The exponent parameter `α = 2 / (p - 1)`. -/
  α : ℝ
  /-- The regular radial slope. -/
  v : ℝ → ℝ
  /-- The velocity of the phase. -/
  Ω : ℝ × ℝ
  /-- The exponent of the angular localization. -/
  N₀ : ℕ
  eps_pos : 0 < ε
  eps_lt_one : ε < 1
  ell_pos : 0 < ℓ
  alpha_pos : 0 < α
  alpha_lt : α < 1 / 2
  slope : IsActualRadialSlope α v
  cap : α * (ε ^ 2 * ℓ) * (3 * radialCut ε) < 1

/-- The fixed angular cutoff of the weights `ρ`. It does not depend on any parameter. -/
@[expose] noncomputable def joinedBallCutoff : ℝ → ℝ := exists_isControlledBallCutoff.choose

theorem isControlledBallCutoff_joinedBallCutoff : ∃ L, IsControlledBallCutoff joinedBallCutoff L :=
  exists_isControlledBallCutoff.choose_spec

namespace JoinedParams

variable (q : JoinedParams)

/-- The scaled coordinate `K` of the interface. -/
@[expose] noncomputable def K : ℝ := radialCut q.ε

/-- The scale `L = ε² ℓ`. -/
@[expose] noncomputable def L : ℝ := q.ε ^ 2 * q.ℓ

/-- The radius `J / ε` of the sphere of the outer representation. -/
@[expose] noncomputable def S : ℝ := radialOuterRadius q.ε q.ℓ q.α

/-- The left endpoint `x_- = -3 K / ε`. -/
@[expose] noncomputable def left : ℝ := -3 * q.K / q.ε

/-- The interface `x_c = (K - 1) / ε`. -/
@[expose] noncomputable def right : ℝ := (q.K - 1) / q.ε

/-- The scaled coordinate `κ(x) = 1 + ε x` near the interface. -/
@[expose] noncomputable def kappa (x : ℝ) : ℝ := joinedLinearClamp q.K (1 + q.ε * x)

/-- The hyperbolic radius `ξ(x)` near the interface. -/
@[expose] noncomputable def xi (x : ℝ) : ℝ := radialXi q.α q.L (q.kappa x)

/-- The hyperbolic radius of the interface. -/
@[expose] noncomputable def xiCut : ℝ := radialXi q.α q.L q.K

/-- The phase `-H_b / ε`. The function `H_b` vanishes at the interface, and its derivative in the
clock `r`, `dξ/dr = A_b`, is `(H_b)_r = k v - √k`. -/
@[expose] noncomputable def phase (x : ℝ) : ℝ :=
  -(1 / q.ε) * ∫ u in q.xiCut..q.xi x,
    ((1 + 2 * q.α) * q.v u - Real.sqrt (1 + 2 * q.α)) / radialA q.α (q.v u)

/-- The amplitude `d_b`, where `(log d_b)_r = coth ξ - B_b` and `d_b = 1` at the interface. -/
@[expose] noncomputable def amplitude (x : ℝ) : ℝ :=
  Real.exp (∫ u in q.xiCut..q.xi x,
    (Real.cosh u / Real.sinh u - radialConjugationB q.α) / radialA q.α (q.v u))

/-- The radius `sinh ξ(x)` in the coordinates of the ball. -/
@[expose] noncomputable def radius (x : ℝ) : ℝ := Real.sinh (q.xi x)

/-- The factor `d_b ε² / (4 κ)` of the change of representation of the sources. -/
@[expose] noncomputable def sourceFactor (x : ℝ) : ℝ :=
  q.amplitude x * (q.ε ^ 2 / (4 * q.kappa x))

theorem one_le_K : 1 ≤ q.K := by
  rw [K, radialCut]
  exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos q.eps_pos q.eps_lt_one.le (by norm_num)

theorem K_pos : 0 < q.K := zero_lt_one.trans_le q.one_le_K

theorem L_pos : 0 < q.L := mul_pos (pow_pos q.eps_pos 2) q.ell_pos

theorem mul_L_mul_lt {κ : ℝ} (h : κ ≤ 3 * q.K) : q.α * q.L * κ < 1 :=
  (mul_le_mul_of_nonneg_left h (mul_pos q.alpha_pos q.L_pos).le).trans_lt q.cap

theorem radialXi_pos {κ : ℝ} (h₀ : 0 < κ) (h : κ ≤ 3 * q.K) : 0 < radialXi q.α q.L κ :=
  radialXi_pos_of_mul_lt_one q.alpha_pos q.L_pos h₀ (q.mul_L_mul_lt h)

theorem xiCut_pos : 0 < q.xiCut := q.radialXi_pos q.K_pos (by linarith [q.K_pos])

theorem S_pos : 0 < q.S :=
  div_pos (Real.sinh_pos_iff.2 (q.radialXi_pos one_pos (by linarith [q.one_le_K]))) q.eps_pos

theorem left_lt_right : q.left < q.right := by
  rw [left, right]
  exact div_lt_div_of_pos_right (by linarith [q.one_le_K]) q.eps_pos

theorem coefficient_bounds (y : ℝ) : 0 < 1 - q.v y ^ 2 ∧ 0 < radialA q.α (q.v y) ∧
    radialA q.α (q.v y) ≤ 1 :=
  physical_clock_coefficient_bounds q.alpha_pos (q.alpha_lt.trans (by norm_num)) q.slope.odd
    (fun y hy => q.slope.bounds y hy) y

theorem kappa_mem (x : ℝ) : q.kappa x ∈ Icc (7 / 10 * q.K) (9 / 5 * q.K) :=
  joinedLinearClamp_mem_Icc q.K_pos _

theorem kappa_pos (x : ℝ) : 0 < q.kappa x :=
  (mul_pos (by norm_num) q.K_pos).trans_le (q.kappa_mem x).1

theorem kappa_eq {x : ℝ} (h₁ : 4 / 5 * q.K ≤ 1 + q.ε * x) (h₂ : 1 + q.ε * x ≤ 17 / 10 * q.K) :
    q.kappa x = 1 + q.ε * x := joinedLinearClamp_eq q.K_pos h₁ h₂

theorem xi_pos (x : ℝ) : 0 < q.xi x :=
  q.radialXi_pos (q.kappa_pos x) (by linarith [(q.kappa_mem x).2, q.K_pos])

theorem amplitude_pos (x : ℝ) : 0 < q.amplitude x := Real.exp_pos _

theorem sourceFactor_pos (x : ℝ) : 0 < q.sourceFactor x :=
  mul_pos (q.amplitude_pos x) (div_pos (pow_pos q.eps_pos 2) (mul_pos four_pos (q.kappa_pos x)))

theorem radius_pos (x : ℝ) : 0 < q.radius x := Real.sinh_pos_iff.2 (q.xi_pos x)

theorem contDiff_kappa : ContDiff ℝ ∞ q.kappa :=
  (contDiff_joinedLinearClamp q.K).comp (contDiff_const.add (contDiff_const.mul contDiff_id))

theorem contDiff_xi : ContDiff ℝ ∞ q.xi := contDiff_iff_contDiffAt.2 fun x =>
  (contDiffAt_radial_xi q.alpha_pos q.L_pos (q.kappa_pos x)).comp x q.contDiff_kappa.contDiffAt

theorem contDiff_radius : ContDiff ℝ ∞ q.radius := Real.contDiff_sinh.comp q.contDiff_xi

theorem contDiff_radialA : ContDiff ℝ ∞ fun u => radialA q.α (q.v u) := by
  unfold radialA
  exact (contDiff_const.sub (contDiff_const.mul (q.slope.smooth.pow 2))).div
    (contDiff_const.sub (q.slope.smooth.pow 2)) fun u => (q.coefficient_bounds u).1.ne'

/-- The integral of a smooth function on the positive half line is smooth. -/
private theorem contDiffOn_primitive {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (Ioi 0)) {a : ℝ}
    (ha : 0 < a) : ContDiffOn ℝ ∞ (fun t => ∫ u in a..t, g u) (Ioi 0) := by
  have hd (t : ℝ) (ht : t ∈ Ioi (0 : ℝ)) : HasDerivAt (fun t => ∫ u in a..t, g u) (g t) t := by
    have hc : ContinuousOn g (uIcc a t) := hg.continuousOn.mono fun u hu =>
      (lt_min ha ht).trans_le hu.1
    exact intervalIntegral.integral_hasDerivAt_right hc.intervalIntegrable
      (hg.continuousOn.stronglyMeasurableAtFilter isOpen_Ioi t ht)
      (hg.continuousOn.continuousAt (Ioi_mem_nhds ht))
  refine (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).2
    ⟨fun t ht => (hd t ht).differentiableAt.differentiableWithinAt, ?_⟩
  exact hg.congr fun t ht => (hd t ht).deriv

private theorem contDiff_primitive_xi {g : ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (Ioi 0)) :
    ContDiff ℝ ∞ fun x => ∫ u in q.xiCut..q.xi x, g u :=
  (contDiffOn_primitive hg q.xiCut_pos).comp_contDiff q.contDiff_xi q.xi_pos

theorem contDiff_phase : ContDiff ℝ ∞ q.phase := by
  refine contDiff_const.mul (q.contDiff_primitive_xi (ContDiff.contDiffOn ?_))
  exact ((contDiff_const.mul q.slope.smooth).sub contDiff_const).div q.contDiff_radialA
    fun u => (q.coefficient_bounds u).2.1.ne'

theorem contDiff_amplitude : ContDiff ℝ ∞ q.amplitude := by
  refine Real.contDiff_exp.comp (q.contDiff_primitive_xi ?_)
  refine ContDiffOn.div (ContDiffOn.sub (ContDiffOn.div Real.contDiff_cosh.contDiffOn
    Real.contDiff_sinh.contDiffOn fun u hu => (Real.sinh_pos_iff.2 hu).ne') contDiffOn_const)
      q.contDiff_radialA.contDiffOn fun u _ => (q.coefficient_bounds u).2.1.ne'

theorem contDiff_sourceFactor : ContDiff ℝ ∞ q.sourceFactor :=
  q.contDiff_amplitude.mul (contDiff_const.div (contDiff_const.mul q.contDiff_kappa)
    fun x => (mul_pos four_pos (q.kappa_pos x)).ne')

section Coefficients

private theorem contDiff_blend {a : ℝ} {f : ℝ → ℝ}
    (hf : ∀ κ, 0 < κ → κ ≤ 3 * q.K → ContDiffAt ℝ ∞ f κ) :
    ContDiff ℝ ∞ fun x => joinedOuterBlend q.K a f (q.ε * x + 1) := by
  have h : ContDiff ℝ ∞ (joinedOuterBlend q.K a f) := contDiff_iff_contDiffAt.2 fun κ => by
    have hcut : ContDiff ℝ ∞ (joinedOuterCutoff q.K) :=
      (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub
        contDiff_const)).mul (Real.smoothTransition.contDiff.comp
          (contDiff_const.sub (contDiff_id.div_const _)))
    by_cases hκ : 0 < κ ∧ κ ≤ 3 * q.K
    · exact contDiffAt_const.add (hcut.contDiffAt.mul ((hf κ hκ.1 hκ.2).sub contDiffAt_const))
    have h₁ : ∀ᶠ t in 𝓝 κ, t ≤ 1 / 4 ∨ 3 * q.K ≤ t := by
      rcases not_and_or.1 hκ with h | h
      · exact (gt_mem_nhds ((not_lt.1 h).trans_lt (by norm_num : (0 : ℝ) < 1 / 4))).mono
          fun t ht => Or.inl (le_of_lt ht)
      · exact (lt_mem_nhds (not_le.1 h)).mono fun t ht => Or.inr (le_of_lt ht)
    refine (contDiffAt_const (c := a)).congr_of_eventuallyEq ?_
    filter_upwards [h₁] with t ht
    rw [joinedOuterBlend, joinedOuterCutoff_eq_zero q.K_pos ht, zero_mul, add_zero]
  exact h.comp ((contDiff_const.mul contDiff_id).add contDiff_const)

private theorem principal_at {κ : ℝ} (h₀ : 0 < κ) (h : κ ≤ 3 * q.K) :
    ContDiffAt ℝ ∞ (outerPrincipal q.α q.L q.v) κ ∧ outerPrincipal q.α q.L q.v κ ≠ 0 := by
  have hξ := q.radialXi_pos h₀ h
  have hv := q.slope.bounds _ hξ
  refine ⟨contDiffAt_outerPrincipal q.alpha_pos q.L_pos h₀ hξ q.slope, ?_⟩
  rw [outerPrincipal_eq_mul_radialA q.alpha_pos q.L_pos h₀ hv.1
    (hv.2.trans (sub_lt_self _ q.alpha_pos))]
  exact (mul_pos h₀ (q.coefficient_bounds _).2.1).ne'

private theorem denominator_ne {κ : ℝ} (h : κ ≤ 3 * q.K) : (1 - q.α * q.L * κ) ^ 2 ≠ 0 :=
  pow_ne_zero 2 (sub_pos.2 (q.mul_L_mul_lt h)).ne'

private theorem contDiffAt_denominator (κ : ℝ) :
    ContDiffAt ℝ ∞ (fun κ => (1 - q.α * q.L * κ) ^ 2) κ :=
  (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)).pow 2

/-- The coefficient `P_b` of the outer operator is smooth. -/
theorem contDiff_outerP : ContDiff ℝ ∞ (joinedOuterP q.ε q.ℓ q.α q.v) :=
  q.contDiff_blend fun _ h₀ h => (q.principal_at h₀ h).1

/-- The coefficient `b_J` of the outer operator is smooth. -/
theorem contDiff_outerB : ContDiff ℝ ∞ (joinedOuterB q.ε q.ℓ q.α) :=
  q.contDiff_blend fun κ _ h => contDiffAt_const.div (q.contDiffAt_denominator κ) (q.denominator_ne h)

/-- The coefficient `q_b` of the outer operator is smooth. -/
theorem contDiff_outerQ : ContDiff ℝ ∞ (joinedOuterQ q.ε q.ℓ q.α q.v) :=
  q.contDiff_blend fun κ h₀ h => by
    obtain ⟨h₁, h₂⟩ := q.principal_at h₀ h
    exact contDiffAt_const.mul ((((contDiffAt_const.mul (contDiffAt_id.sub h₁)).div
      (q.contDiffAt_denominator κ) (q.denominator_ne h)).add contDiffAt_const).div h₁ h₂)

end Coefficients

end JoinedParams

end NLW
