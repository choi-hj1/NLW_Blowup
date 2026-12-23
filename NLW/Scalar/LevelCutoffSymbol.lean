module

public import NLW.Statement
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-! # The compact part of the Section 9.2 level cutoff

The low symbol is the complement of the radial high transition in the
unregularized metric magnitude. Using the squared magnitude gives a smooth
formula on the entire covector space, including zero.
-/

public section

open Set Filter InnerProductSpace
open scoped BigOperators ContDiff Topology RealInnerProductSpace

namespace NLW

/-- The spatial phase metric as a linear endomorphism of the Euclidean covectors. -/
abbrev LevelMetric := Space →L[ℝ] Space

/-- The squared magnitude in the phase metric. -/
@[expose] noncomputable def levelMetricSq (B : LevelMetric) (z : Space) : ℝ :=
  ⟪z, B z⟫

/-- The decreasing transition with inner and outer squared radii `l` and `u`. -/
@[expose] noncomputable def levelLowProfile (l u s : ℝ) : ℝ :=
  1 - Real.smoothTransition ((s - l) / (u - l))

/-- The low-cutoff symbol on the scaled covector `z = H ξ`. -/
@[expose] noncomputable def levelLowCutoffSymbol (l u : ℝ) (B : LevelMetric) (z : Space) : ℝ :=
  levelLowProfile l u (levelMetricSq B z)

/-- The radial transition is smooth on the full squared-magnitude axis. -/
theorem contDiff_levelLowProfile (l u : ℝ) : ContDiff ℝ ∞ (levelLowProfile l u) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _))

/-- The squared magnitude is jointly smooth in the metric and covector. -/
theorem contDiff_levelMetricSq : ContDiff ℝ ∞ (fun p : LevelMetric × Space ↦
    levelMetricSq p.1 p.2) :=
  contDiff_snd.inner ℝ (contDiff_fst.clm_apply contDiff_snd)

/-- The low symbol is smooth jointly in the metric and scaled covector. -/
theorem contDiff_levelLowCutoffSymbol (l u : ℝ) :
    ContDiff ℝ ∞ (fun p : LevelMetric × Space ↦ levelLowCutoffSymbol l u p.1 p.2) :=
  (contDiff_levelLowProfile l u).comp contDiff_levelMetricSq

/-- The low symbol is one below its inner edge. -/
theorem levelLowCutoffSymbol_eq_one {l u : ℝ} {B : LevelMetric} {z : Space}
    (h : l < u) (hz : levelMetricSq B z ≤ l) :
    levelLowCutoffSymbol l u B z = 1 := by
  simp only [levelLowCutoffSymbol, levelLowProfile,
    Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hz) (sub_nonneg.mpr h.le)), sub_zero]

/-- The low symbol is zero from its outer edge onwards. -/
theorem levelLowCutoffSymbol_eq_zero {l u : ℝ} {B : LevelMetric} {z : Space}
    (h : l < u) (hz : u ≤ levelMetricSq B z) :
    levelLowCutoffSymbol l u B z = 0 := by
  rw [levelLowCutoffSymbol, levelLowProfile, Real.smoothTransition.one_of_one_le, sub_self]
  exact (le_div_iff₀ (sub_pos.mpr h)).2 (by linarith only [hz])

/-- Choosing squared edges `L²,U²` gives the radial transition in the actual
metric magnitude, with its active interval between `L` and `U`. -/
theorem levelLowCutoffSymbol_eq_radial {B : LevelMetric} {z : Space} {L U : ℝ}
    (hz : 0 ≤ levelMetricSq B z) :
    levelLowCutoffSymbol (L ^ 2) (U ^ 2) B z =
      1 - Real.smoothTransition ((Real.sqrt (levelMetricSq B z) ^ 2 - L ^ 2) /
        (U ^ 2 - L ^ 2)) := by
  rw [Real.sq_sqrt hz]
  rfl

/-- The exponential scale in the physical-frequency formula. -/
@[expose] noncomputable def levelSymbolScale (h δ a : ℝ) : ℝ :=
  h * Real.exp (-δ * a)

/-- The same symbol evaluated at fixed physical covector. -/
@[expose] noncomputable def levelLowPhysicalSymbol (l u h δ : ℝ)
    (B : ℝ → Space → LevelMetric) (a : ℝ) (y ξ : Space) : ℝ :=
  levelLowCutoffSymbol l u (B a y) (levelSymbolScale h δ a • ξ)

/-- The first two time jets use the metric derivatives shifted by the logarithmic
derivative of the squared exponential scale. -/
@[expose] noncomputable def levelMetricTimeJet (δ : ℝ) (B : ℝ → LevelMetric)
    (j : Fin 3) (a : ℝ) : LevelMetric :=
  if j = 0 then B a else if j = 1 then deriv B a - (2 * δ) • B a
    else deriv (deriv B) a - (4 * δ) • deriv B a + (4 * δ ^ 2) • B a

/-- Evaluating the first two fixed-physical-frequency derivatives as smooth
functions of the three effective metric coefficients and the scaled covector. -/
@[expose] noncomputable def levelLowSymbolTimeJet (l u : ℝ)
    (B : Fin 3 → LevelMetric) (j : Fin 3) (z : Space) : ℝ :=
  if j = 0 then levelLowCutoffSymbol l u (B 0) z
  else if j = 1 then
    deriv (levelLowProfile l u) (levelMetricSq (B 0) z) * levelMetricSq (B 1) z
  else
    deriv (deriv (levelLowProfile l u)) (levelMetricSq (B 0) z) * levelMetricSq (B 1) z ^ 2 +
      deriv (levelLowProfile l u) (levelMetricSq (B 0) z) * levelMetricSq (B 2) z

private theorem contDiff_deriv_levelLowProfile (l u : ℝ) :
    ContDiff ℝ ∞ (deriv (levelLowProfile l u)) :=
  (contDiff_infty_iff_deriv.mp (contDiff_levelLowProfile l u)).2

/-- Each time jet is a smooth function of its metric arguments and scaled covector. -/
theorem contDiff_levelLowSymbolTimeJet (l u : ℝ) (j : Fin 3) :
    ContDiff ℝ ∞ (fun p : (Fin 3 → LevelMetric) × Space ↦
      levelLowSymbolTimeJet l u p.1 j p.2) := by
  have h (i : Fin 3) : ContDiff ℝ ∞ (fun p : (Fin 3 → LevelMetric) × Space ↦
      levelMetricSq (p.1 i) p.2) :=
    contDiff_levelMetricSq.comp (((contDiff_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 ↦ LevelMetric) i).comp contDiff_fst).prodMk
      contDiff_snd)
  by_cases h0 : j = 0
  · simpa only [levelLowSymbolTimeJet, h0, ite_true, levelLowCutoffSymbol, Function.comp_def] using
      (contDiff_levelLowProfile l u).comp (h 0)
  by_cases h1 : j = 1
  · have hn : (1 : Fin 3) ≠ 0 := by decide
    simpa only [levelLowSymbolTimeJet, h1, hn, ite_false, ite_true, Function.comp_def] using
      ((contDiff_deriv_levelLowProfile l u).comp (h 0)).mul (h 1)
  simpa only [levelLowSymbolTimeJet, h0, h1, ite_false, Function.comp_def] using
    ((((contDiff_infty_iff_deriv.mp (contDiff_deriv_levelLowProfile l u)).2).comp (h 0)).mul
      ((h 1).pow 2)).add (((contDiff_deriv_levelLowProfile l u).comp (h 0)).mul (h 2))


private theorem levelMetricSq_smul (B : LevelMetric) (s : ℝ) (z : Space) :
    levelMetricSq B (s • z) = s ^ 2 * levelMetricSq B z := by
  simp only [levelMetricSq, map_smul, real_inner_smul_left, real_inner_smul_right, pow_two,
    mul_assoc]

private theorem hasDerivAt_levelMetricSq_time {B : ℝ → LevelMetric} {B' : LevelMetric} {a : ℝ}
    (hB : HasDerivAt B B' a) (h δ : ℝ) (ξ : Space) :
    HasDerivAt (fun t ↦ levelMetricSq (B t) (levelSymbolScale h δ t • ξ))
      (levelMetricSq (B' - (2 * δ) • B a) (levelSymbolScale h δ a • ξ)) a := by
  have hs : HasDerivAt (levelSymbolScale h δ) ((-δ) * levelSymbolScale h δ a) a := by
    change HasDerivAt (fun t ↦ h * Real.exp (-δ * t)) _ a
    convert (((hasDerivAt_id a).const_mul (-δ)).exp.const_mul h) using 1
    · simp only [id_eq]
    · change -δ * (h * Real.exp (-δ * a)) = _
      simp only [id_eq]
      ring
  have hq : HasDerivAt (fun t ↦ levelMetricSq (B t) ξ) (levelMetricSq (B') ξ) a := by
    simpa only [levelMetricSq, inner_zero_left, inner_zero_right, zero_add,
      map_zero, add_zero] using
      (hasDerivAt_const a ξ).inner ℝ (hB.clm_apply (hasDerivAt_const a ξ))
  simp only [levelMetricSq_smul]
  convert (hs.pow 2).mul hq using 1
  change levelSymbolScale h δ a ^ 2 * ⟪ξ, B' ξ - (2 * δ) • B a ξ⟫ =
    (2 : ℕ) * levelSymbolScale h δ a ^ (2 - 1) *
      (-δ * levelSymbolScale h δ a) * levelMetricSq (B a) ξ +
      levelSymbolScale h δ a ^ 2 * levelMetricSq B' ξ
  simp only [inner_sub_right, real_inner_smul_right, levelMetricSq]
  norm_num
  ring

private theorem levelMetricTimeJet_zero (δ : ℝ) (B : ℝ → LevelMetric) (a : ℝ) :
    levelMetricTimeJet δ B 0 a = B a := by simp [levelMetricTimeJet]

private theorem levelMetricTimeJet_one (δ : ℝ) (B : ℝ → LevelMetric) (a : ℝ) :
    levelMetricTimeJet δ B 1 a = deriv B a - (2 * δ) • B a := by
  simp [levelMetricTimeJet]

private theorem levelMetricTimeJet_two (δ : ℝ) (B : ℝ → LevelMetric) (a : ℝ) :
    levelMetricTimeJet δ B 2 a =
      deriv (deriv B) a - (4 * δ) • deriv B a + (4 * δ ^ 2) • B a := by
  simp [levelMetricTimeJet]

/-- The first two derivatives at fixed physical frequency are exactly the time
jets evaluated at the current scaled covector. -/
theorem iteratedDeriv_levelLowPhysicalSymbol (l u h δ : ℝ)
    (B : ℝ → Space → LevelMetric) (y ξ : Space)
    (hB : ContDiff ℝ 2 (fun t ↦ B t y)) (j : Fin 3) (a : ℝ) :
    iteratedDeriv (j : ℕ) (fun t ↦ levelLowPhysicalSymbol l u h δ B t y ξ) a =
      levelLowSymbolTimeJet l u (fun i ↦ levelMetricTimeJet δ (fun t ↦ B t y) i a)
        j (levelSymbolScale h δ a • ξ) := by
  let b : ℝ → LevelMetric := fun t ↦ B t y
  let z := fun t ↦ levelSymbolScale h δ t • ξ
  let q := fun t ↦ levelMetricSq (b t) (z t)
  let q₁ := fun t ↦ levelMetricSq (deriv b t - (2 * δ) • b t) (z t)
  let f := levelLowProfile l u
  have hb (t : ℝ) : HasDerivAt b (deriv b t) t :=
    (hB.differentiable (by simp) t).hasDerivAt
  have hbd (t : ℝ) : HasDerivAt (deriv b) (deriv (deriv b) t) t := by
    have hd : ContDiff ℝ 1 (deriv b) :=
      (contDiff_succ_iff_deriv (n := 1)).mp hB |>.2.2
    exact (hd.differentiable (by simp) t).hasDerivAt
  have hq (t : ℝ) : HasDerivAt q (q₁ t) t := hasDerivAt_levelMetricSq_time (hb t) h δ ξ
  have hq₁ (t : ℝ) : HasDerivAt q₁
      (levelMetricSq (levelMetricTimeJet δ b 2 t) (z t)) t := by
    have he : deriv (deriv b) t - (2 * δ) • deriv b t -
        (2 * δ) • (deriv b t - (2 * δ) • b t) = levelMetricTimeJet δ b 2 t := by
      rw [levelMetricTimeJet_two, smul_sub, smul_smul]
      module
    have hd := hasDerivAt_levelMetricSq_time ((hbd t).sub ((hb t).const_smul (2 * δ))) h δ ξ
    change HasDerivAt q₁ (levelMetricSq
      (deriv (deriv b) t - (2 * δ) • deriv b t -
        (2 * δ) • (deriv b t - (2 * δ) • b t)) (z t)) t at hd
    simpa only [he] using hd
  have hf (s : ℝ) : HasDerivAt f (deriv f s) s :=
    ((contDiff_levelLowProfile l u).differentiable (by simp) s).hasDerivAt
  have hfd (s : ℝ) : HasDerivAt (deriv f) (deriv (deriv f) s) s :=
    ((contDiff_deriv_levelLowProfile l u).differentiable (by simp) s).hasDerivAt
  have hfirst : deriv (fun t ↦ f (q t)) = fun t ↦ deriv f (q t) * q₁ t :=
    funext fun t ↦ ((hf (q t)).comp t (hq t)).deriv
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hj with rfl | rfl | rfl
  · simp [iteratedDeriv_zero, levelLowPhysicalSymbol, levelLowSymbolTimeJet,
      levelMetricTimeJet_zero]
  · change iteratedDeriv 1 (fun t ↦ f (q t)) a = _
    rw [iteratedDeriv_one, hfirst]
    simp [levelLowSymbolTimeJet, levelMetricTimeJet_zero, levelMetricTimeJet_one, q, q₁, f, z, b]
  · change iteratedDeriv (1 + 1) (fun t ↦ f (q t)) a = _
    have hsecond : HasDerivAt (fun t ↦ deriv f (q t) * q₁ t)
        (deriv (deriv f) (q a) * q₁ a * q₁ a +
          deriv f (q a) * levelMetricSq (levelMetricTimeJet δ b 2 a) (z a)) a :=
      ((hfd (q a)).comp a (hq a)).mul (hq₁ a)
    rw [iteratedDeriv_succ, iteratedDeriv_one, hfirst, hsecond.deriv]
    simp only [levelLowSymbolTimeJet, show (2 : Fin 3) ≠ 0 by decide, ite_false,
      show (2 : Fin 3) ≠ 1 by decide, levelMetricTimeJet_zero, levelMetricTimeJet_one]
    change deriv (deriv f) (q a) * q₁ a * q₁ a +
        deriv f (q a) * levelMetricSq (levelMetricTimeJet δ b 2 a) (z a) =
      deriv (deriv f) (q a) * q₁ a ^ 2 +
        deriv f (q a) * levelMetricSq (levelMetricTimeJet δ b 2 a) (z a)
    ring


/-- The low symbol and its two time jets vanish above the radial transition. -/
theorem levelLowSymbolTimeJet_eq_zero {l u : ℝ} (hlu : l < u)
    (B : Fin 3 → LevelMetric) (j : Fin 3) {z : Space} (hz : u < levelMetricSq (B 0) z) :
    levelLowSymbolTimeJet l u B j z = 0 := by
  have he : levelLowProfile l u =ᶠ[𝓝 (levelMetricSq (B 0) z)] (fun _ ↦ 0) := by
    filter_upwards [lt_mem_nhds hz] with s hs
    rw [levelLowProfile, Real.smoothTransition.one_of_one_le, sub_self]
    exact (le_div_iff₀ (sub_pos.mpr hlu)).2 (by linarith only [hs])
  have hd := he.deriv
  have hd₁ : deriv (levelLowProfile l u) (levelMetricSq (B 0) z) = 0 :=
    hd.eq_of_nhds.trans (deriv_const _ _)
  have hd₂ : deriv (deriv (levelLowProfile l u)) (levelMetricSq (B 0) z) = 0 :=
    hd.deriv.eq_of_nhds.trans (by simp)
  simp only [levelLowSymbolTimeJet, levelLowCutoffSymbol, he.eq_of_nhds, hd₁, hd₂,
    zero_mul, add_zero, ite_self]

/-- Every scaled-frequency slice of a time jet has compact support, with a
common support radius for all metrics with the same ellipticity lower bound. -/
theorem tsupport_levelLowSymbolTimeJet_subset {l u c R : ℝ} (hlu : l < u)
    (hc : 0 < c) (hR : 0 ≤ R) (hu : u ≤ c * R ^ 2)
    (B : Fin 3 → LevelMetric) (hB : ∀ z, c * ‖z‖ ^ 2 ≤ levelMetricSq (B 0) z) (j : Fin 3) :
    tsupport (levelLowSymbolTimeJet l u B j) ⊆ Metric.closedBall 0 R := by
  apply closure_minimal _ Metric.isClosed_closedBall
  intro z hz
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! h
  have hq : u < levelMetricSq (B 0) z :=
    hu.trans_lt ((mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ h hR (by decide : (2 : ℕ) ≠ 0)) hc).trans_le (hB z))
  exact hz (levelLowSymbolTimeJet_eq_zero hlu B j hq)

private theorem exists_iteratedFDeriv_bound_on_closedBall
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {g : E → ℝ} (hg : ContDiff ℝ ∞ g) (n : ℕ) (R : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i ≤ n, ∀ p ∈ Metric.closedBall (0 : E) R,
      ‖iteratedFDeriv ℝ i g p‖ ≤ C := by
  induction n with
  | zero =>
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : E) R).bddAbove_image
      (hg.continuous_iteratedFDeriv (show (↑(0 : ℕ) : ℕ∞ω) ≤ ∞ by simp)).norm.continuousOn
    refine ⟨max 0 C, le_max_left _ _, fun i hi p hp ↦ ?_⟩
    obtain rfl : i = 0 := Nat.eq_zero_of_le_zero hi
    exact (hC (mem_image_of_mem _ hp)).trans (le_max_right _ _)
  | succ n ih =>
    obtain ⟨C, hC, hb⟩ := ih
    obtain ⟨D, hD⟩ := (isCompact_closedBall (0 : E) R).bddAbove_image
      (hg.continuous_iteratedFDeriv (show ((n + 1 : ℕ) : ℕ∞ω) ≤ ∞ by simp)).norm.continuousOn
    refine ⟨max C D, hC.trans (le_max_left _ _), fun i hi p hp ↦ ?_⟩
    rcases Nat.eq_or_lt_of_le hi with rfl | hi
    · exact (hD (mem_image_of_mem _ hp)).trans (le_max_right _ _)
    · exact (hb i (Nat.le_of_lt_succ hi) p hp).trans (le_max_left _ _)

private theorem norm_iteratedFDeriv_snd_le (i : ℕ) (hi : 1 ≤ i) (p : Space × Space) :
    ‖iteratedFDeriv ℝ i Prod.snd p‖ ≤ (1 : ℝ) := by
  let S := ContinuousLinearMap.snd ℝ Space Space
  change ‖iteratedFDeriv ℝ i S p‖ ≤ 1
  have h₁ : iteratedFDeriv ℝ 1 S = Function.const _ (iteratedFDeriv ℝ 1 S 0) := by
    funext x
    apply ContinuousMultilinearMap.ext
    intro m
    rw [Function.const_apply, iteratedFDeriv_one_apply, iteratedFDeriv_one_apply, S.fderiv, S.fderiv]
  have he (k : ℕ) : iteratedFDeriv ℝ (k + 2) S = 0 := by
    induction k with
    | zero =>
      change iteratedFDeriv ℝ (1 + 1) S = 0
      rw [iteratedFDeriv_succ_eq_comp_left, h₁]
      funext x
      simp only [Function.comp_apply, fderiv_const, Pi.zero_apply]
      exact (continuousMultilinearCurryLeftEquiv ℝ _ Space).symm.map_zero
    | succ k ih =>
      change iteratedFDeriv ℝ ((k + 2) + 1) S = 0
      rw [iteratedFDeriv_succ_eq_comp_left, ih]
      funext x
      simp only [Function.comp_apply, fderiv_zero, Pi.zero_apply]
      exact (continuousMultilinearCurryLeftEquiv ℝ _ Space).symm.map_zero
  cases i with
  | zero => omega
  | succ k =>
    cases k with
    | zero =>
      rw [Nat.zero_add, norm_iteratedFDeriv_one, S.fderiv]
      exact ContinuousLinearMap.opNorm_le_bound S zero_le_one (fun w ↦ by
        change ‖w.2‖ ≤ 1 * ‖w‖
        rw [one_mul, Prod.norm_def]
        exact le_max_right _ _)
    | succ k =>
      rw [he k, Pi.zero_apply, norm_zero]
      exact zero_le_one

/-- Rescale the spatial tangent component while preserving the scaled covector. -/
@[expose] noncomputable def levelJetStretch (r : ℝ) : Space × Space →L[ℝ] Space × Space :=
  (r • ContinuousLinearMap.fst ℝ Space Space).prod (ContinuousLinearMap.snd ℝ Space Space)

/-- Uniform joint jet bounds in the variables `(y/r,z)`, where `z` is the scaled covector. The
metric jet bounds cost `r⁻ⁱ` at spatial order `i`; each differentiated cutoff has the same uniform
bound in the stretched variables. In Section 9.2 one takes `r = √H`. The constant is independent of
the time, the scale and the metrics in the family. -/
theorem exists_norm_iteratedFDeriv_levelLowSymbolTimeJet_stretched_le
    {l u c R D : ℝ} (hlu : l < u) (hc : 0 < c) (hR : 0 ≤ R)
    (hu : u ≤ c * R ^ 2) (hD : 1 ≤ D) (n : ℕ) (j : Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : Space → Fin 3 → LevelMetric) (r : ℝ), 0 < r →
      ContDiff ℝ ∞ B →
      (∀ y z, c * ‖z‖ ^ 2 ≤ levelMetricSq (B y 0) z) →
      (∀ i ≤ n, ∀ y, ‖iteratedFDeriv ℝ i B y‖ ≤ D ^ i * D / r ^ i) →
      ∀ p : Space × Space,
        ‖iteratedFDeriv ℝ n
          ((fun w ↦ levelLowSymbolTimeJet l u (B w.1) j w.2) ∘ levelJetStretch r) p‖ ≤ C := by
  let g := fun w : (Fin 3 → LevelMetric) × Space ↦ levelLowSymbolTimeJet l u w.1 j w.2
  have hg : ContDiff ℝ ∞ g := contDiff_levelLowSymbolTimeJet l u j
  obtain ⟨M, hM, hb⟩ := exists_iteratedFDeriv_bound_on_closedBall hg n (max D R)
  let L := D * D
  have hL : 1 ≤ L := one_le_mul_of_one_le_of_one_le hD hD
  refine ⟨n.factorial * M * L ^ n, by positivity, fun B r hr hB hell hBj p ↦ ?_⟩
  let A : Space × Space →L[ℝ] Space := r • ContinuousLinearMap.fst ℝ Space Space
  let F := fun w : Space × Space ↦ (B (A w), w.2)
  have hA (w : Space × Space) : A w = r • w.1 := rfl
  have hF : ContDiff ℝ ∞ F := (hB.comp A.contDiff).prodMk contDiff_snd
  change ‖iteratedFDeriv ℝ n (g ∘ F) p‖ ≤ _
  by_cases hz : ‖p.2‖ ≤ R
  · have hp : F p ∈ Metric.closedBall 0 (max D R) := by
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
      refine ⟨?_, hz.trans (le_max_right _ _)⟩
      have h0 := hBj 0 (Nat.zero_le _) (A p)
      simp only [norm_iteratedFDeriv_zero, pow_zero, one_mul, div_one] at h0
      exact h0.trans (le_max_left _ _)
    apply norm_iteratedFDeriv_comp_le hg hF (by simp) p (fun i hi ↦ hb i hi _ hp)
    intro i hi hin
    have hAr : ‖A‖ ≤ r := by
      rw [norm_smul, Real.norm_of_nonneg hr.le]
      apply mul_le_of_le_one_right hr.le
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun w : Space × Space ↦ by
        change ‖w.1‖ ≤ 1 * ‖w‖
        rw [one_mul, Prod.norm_def]
        exact le_max_left _ _)
    change ‖iteratedFDeriv ℝ i (fun w ↦ ((B ∘ A) w, w.2)) p‖ ≤ _
    rw [
      iteratedFDeriv_prodMk (hB.comp A.contDiff).contDiffAt contDiff_snd.contDiffAt
        (show (i : ℕ∞ω) ≤ ∞ by simp),
      ContinuousMultilinearMap.opNorm_prod, max_le_iff]
    refine ⟨?_, (norm_iteratedFDeriv_snd_le i hi p).trans (one_le_pow₀ hL)⟩
    change ‖iteratedFDeriv ℝ i (B ∘ A) p‖ ≤ _
    rw [A.iteratedFDeriv_comp_right hB p (show (i : ℕ∞ω) ≤ ∞ by simp)]
    calc
      _ ≤ ‖iteratedFDeriv ℝ i B (A p)‖ * ‖A‖ ^ i := by
        simpa using ContinuousMultilinearMap.norm_compContinuousLinearMap_le
          (iteratedFDeriv ℝ i B (A p)) (fun _ ↦ A)
      _ ≤ (D ^ i * D / r ^ i) * r ^ i :=
        mul_le_mul (hBj i hin (A p)) (pow_le_pow_left₀ (norm_nonneg _) hAr _)
          (pow_nonneg (norm_nonneg _) _) (by positivity)
      _ = D ^ i * D := div_mul_cancel₀ _ (pow_pos hr i).ne'
      _ ≤ L ^ i := by
        rw [show L ^ i = D ^ i * D ^ i by exact mul_pow D D i]
        exact mul_le_mul_of_nonneg_left (le_self_pow₀ hD (by omega)) (by positivity)
  · have he : g ∘ F =ᶠ[𝓝 p] (fun _ ↦ 0) := by
      have ho : IsOpen {w : Space × Space | R < ‖w.2‖} :=
        isOpen_lt continuous_const continuous_snd.norm
      filter_upwards [ho.mem_nhds (lt_of_not_ge hz)] with w hw
      have hq : u < levelMetricSq (B (A w) 0) w.2 :=
        hu.trans_lt ((mul_lt_mul_of_pos_left
          (pow_lt_pow_left₀ hw hR (by decide : (2 : ℕ) ≠ 0)) hc).trans_le (hell (A w) w.2))
      exact levelLowSymbolTimeJet_eq_zero hlu (B (A w)) j hq
    rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
    simpa only [iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero] using
      (show 0 ≤ n.factorial * M * L ^ n by positivity)


/-- The joint Fréchet derivative evaluated in prescribed spatial or
scaled-frequency directions. A true flag selects a spatial direction. -/
@[expose] noncomputable def levelSymbolMixedJet (g : Space × Space → ℝ) (n : ℕ)
    (y z : Space) (spatial : Fin n → Bool) (v : Fin n → Space) : ℝ :=
  iteratedFDeriv ℝ n g (y, z) (fun i ↦ if spatial i then (v i, 0) else (0, v i))

private theorem norm_mixed_le_of_stretched {g : Space × Space → ℝ} (hg : ContDiff ℝ ∞ g)
    {r C : ℝ} (hr : 0 < r) (n : ℕ)
    (hbound : ∀ p, ‖iteratedFDeriv ℝ n (g ∘ levelJetStretch r) p‖ ≤ C)
    (y z : Space) (spatial : Fin n → Bool) (v : Fin n → Space) (hv : ∀ i, ‖v i‖ ≤ 1) :
    ‖levelSymbolMixedJet g n y z spatial v‖ ≤
      C / r ^ (Finset.univ.filter (fun i ↦ spatial i = true)).card := by
  let S := levelJetStretch r
  let p := (r⁻¹ • y, z)
  let V : Fin n → Space × Space := fun i ↦ if spatial i then (v i, 0) else (0, v i)
  let a : Fin n → ℝ := fun i ↦ if spatial i then r else 1
  have hS (w : Space × Space) : S w = (r • w.1, w.2) := rfl
  have hSp : S p = (y, z) := by
    rw [hS]
    simp only [p, smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  have hSV (i : Fin n) : S (V i) = a i • V i := by
    rw [hS]
    cases hi : spatial i <;> simp [a, V, hi, Prod.smul_mk]
  have ha : ∏ i, a i = r ^ (Finset.univ.filter (fun i ↦ spatial i = true)).card := by
    simp only [a, ← Finset.prod_filter, Finset.prod_const]
  have hnorm : ‖V‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ by
    cases hi : spatial i <;> simpa [V, hi, Prod.norm_def] using hv i
  have hb : ‖iteratedFDeriv ℝ n (g ∘ S) p V‖ ≤ C :=
    ((iteratedFDeriv ℝ n (g ∘ S) p).unit_le_opNorm hnorm).trans (hbound p)
  rw [S.iteratedFDeriv_comp_right hg p (show (n : ℕ∞ω) ≤ ∞ by simp),
    ContinuousMultilinearMap.compContinuousLinearMap_apply, hSp] at hb
  have he : (fun i ↦ S (V i)) = fun i ↦ a i • V i := funext hSV
  rw [he, ContinuousMultilinearMap.map_smul_univ, ha, norm_smul,
    Real.norm_of_nonneg (pow_nonneg hr.le _)] at hb
  unfold levelSymbolMixedJet
  exact (le_div_iff₀ (pow_pos hr _)).2 (by simpa only [mul_comm] using hb)


/-- Every mixed derivative of order `n` costs `r⁻ᵐ`, where `m` is the
number of spatial directions in the derivative. The other directions are
taken in the scaled covector. The directions can appear in any order. -/
theorem exists_norm_mixed_levelLowSymbolTimeJet_le
    {l u c R D : ℝ} (hlu : l < u) (hc : 0 < c) (hR : 0 ≤ R)
    (hu : u ≤ c * R ^ 2) (hD : 1 ≤ D) (n : ℕ) (j : Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : Space → Fin 3 → LevelMetric) (r : ℝ), 0 < r →
      ContDiff ℝ ∞ B →
      (∀ y z, c * ‖z‖ ^ 2 ≤ levelMetricSq (B y 0) z) →
      (∀ i ≤ n, ∀ y, ‖iteratedFDeriv ℝ i B y‖ ≤ D ^ i * D / r ^ i) →
      ∀ y z : Space, ∀ (spatial : Fin n → Bool) (v : Fin n → Space), (∀ i, ‖v i‖ ≤ 1) →
        ‖levelSymbolMixedJet (fun p ↦ levelLowSymbolTimeJet l u (B p.1) j p.2)
          n y z spatial v‖ ≤
          C / r ^ (Finset.univ.filter (fun i ↦ spatial i = true)).card := by
  obtain ⟨C, hC, hjet⟩ :=
    exists_norm_iteratedFDeriv_levelLowSymbolTimeJet_stretched_le hlu hc hR hu hD n j
  refine ⟨C, hC, ?_⟩
  intro B r hr hB hell hBj y z spatial v hv
  let g := fun w : Space × Space ↦ levelLowSymbolTimeJet l u (B w.1) j w.2
  have hy : ContDiff ℝ ∞ (Prod.fst : Space × Space → Space) := contDiff_fst
  have hz : ContDiff ℝ ∞ (Prod.snd : Space × Space → Space) := contDiff_snd
  have hBy : ContDiff ℝ ∞ (B ∘ Prod.fst : Space × Space → Fin 3 → LevelMetric) := hB.comp hy
  have hmap : ContDiff ℝ ∞ (fun w : Space × Space ↦ (B w.1, w.2)) := hBy.prodMk hz
  have hg : ContDiff ℝ ∞ g := by
    have hcomp := (contDiff_levelLowSymbolTimeJet l u j).comp hmap
    simpa only [g, Function.comp_def] using hcomp
  have hbound : ∀ p, ‖iteratedFDeriv ℝ n (g ∘ levelJetStretch r) p‖ ≤ C :=
    hjet B r hr hB hell hBj
  exact norm_mixed_le_of_stretched (g := g) hg hr n hbound y z spatial v hv


private noncomputable def levelMetricTimeJetMap (δ : ℝ) :
    (Fin 3 → LevelMetric) →L[ℝ] (Fin 3 → LevelMetric) :=
  let P : Fin 3 → (Fin 3 → LevelMetric) →L[ℝ] LevelMetric := ContinuousLinearMap.proj
  ContinuousLinearMap.pi fun j ↦
    if j = 0 then P 0 else if j = 1 then P 1 - (2 * δ) • P 0
      else P 2 - (4 * δ) • P 1 + (4 * δ ^ 2) • P 0

private theorem levelMetricTimeJetMap_apply (δ : ℝ) (B : ℝ → LevelMetric) (a : ℝ) :
    levelMetricTimeJetMap δ (fun i : Fin 3 ↦ iteratedDeriv (i : ℕ) B a) =
      fun i ↦ levelMetricTimeJet δ B i a := by
  funext i
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases hi with rfl | rfl | rfl
  · change iteratedDeriv 0 B a = _
    rw [iteratedDeriv_zero, levelMetricTimeJet_zero]
  · change iteratedDeriv 1 B a - (2 * δ) • iteratedDeriv 0 B a = _
    rw [iteratedDeriv_one, iteratedDeriv_zero, levelMetricTimeJet_one]
  · change iteratedDeriv (1 + 1) B a - (4 * δ) • iteratedDeriv 1 B a +
      (4 * δ ^ 2) • iteratedDeriv 0 B a = _
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero, levelMetricTimeJet_two]

/-- The Section 9.2 mixed jet bound for the actual symbol. Time derivatives through order two are
taken at fixed physical frequency, then evaluated at `ξ = z/H`. Spatial derivatives of the metric
time jets of order `i` cost `(√H)⁻ⁱ`, and the cutoff costs the same power for each spatial
direction, with no additional cost for differentiation in `z`. -/
theorem exists_norm_mixed_levelLowPhysicalSymbol_le
    {l u c R D : ℝ} (hlu : l < u) (hc : 0 < c) (hR : 0 ≤ R)
    (hu : u ≤ c * R ^ 2) (hD : 1 ≤ D) (δ : ℝ) (n : ℕ) (j : Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (B : ℝ → Space → LevelMetric) (h a : ℝ), 0 < h →
      (∀ y, ContDiff ℝ 2 (fun t ↦ B t y)) →
      (∀ y z, c * ‖z‖ ^ 2 ≤ levelMetricSq (B a y) z) →
      let H := levelSymbolScale h δ a
      let b := fun (y : Space) (i : Fin 3) ↦ iteratedDeriv (i : ℕ) (fun t ↦ B t y) a
      ContDiff ℝ ∞ b →
      (∀ i ≤ n, ∀ y, ‖iteratedFDeriv ℝ i b y‖ ≤ D ^ i * D / Real.sqrt H ^ i) →
      ∀ y z : Space, ∀ (spatial : Fin n → Bool) (v : Fin n → Space), (∀ i, ‖v i‖ ≤ 1) →
        ‖levelSymbolMixedJet (fun p ↦
          iteratedDeriv (j : ℕ) (fun t ↦ levelLowPhysicalSymbol l u h δ B t p.1 (H⁻¹ • p.2)) a)
          n y z spatial v‖ ≤
          C / Real.sqrt H ^ (Finset.univ.filter (fun i ↦ spatial i = true)).card := by
  let T := levelMetricTimeJetMap δ
  let E := max D (‖T‖ * D)
  have hDE : D ≤ E := le_max_left _ _
  obtain ⟨C, hC, hb⟩ :=
    exists_norm_mixed_levelLowSymbolTimeJet_le hlu hc hR hu (hD.trans hDE) n j
  refine ⟨C, hC, ?_⟩
  intro B h a hh hB hell H b hbsm hbjet y z spatial v hv
  have hH : 0 < H := mul_pos hh (Real.exp_pos _)
  have hTb (x : Space) : T (b x) = fun i ↦ levelMetricTimeJet δ (fun t ↦ B t x) i a :=
    levelMetricTimeJetMap_apply δ (fun t ↦ B t x) a
  have he : (fun p : Space × Space ↦ iteratedDeriv (j : ℕ)
      (fun t ↦ levelLowPhysicalSymbol l u h δ B t p.1 (H⁻¹ • p.2)) a) =
      fun p ↦ levelLowSymbolTimeJet l u ((T ∘ b) p.1) j p.2 := by
    funext p
    rw [iteratedDeriv_levelLowPhysicalSymbol _ _ _ _ _ _ _ (hB p.1) j a]
    change levelLowSymbolTimeJet l u _ j (H • (H⁻¹ • p.2)) = _
    rw [smul_smul, mul_inv_cancel₀ hH.ne', one_smul, Function.comp_apply, hTb]
  rw [he]
  refine hb (T ∘ b) (Real.sqrt H) (Real.sqrt_pos.mpr hH) (T.contDiff.comp hbsm)
    (fun y z ↦ ?_) (fun i hi x ↦ ?_) y z spatial v hv
  · simpa only [Function.comp_apply, hTb, levelMetricTimeJet_zero] using hell y z
  · calc
      _ ≤ ‖T‖ * ‖iteratedFDeriv ℝ i b x‖ :=
        T.norm_iteratedFDeriv_comp_left hbsm.contDiffAt (by simp)
      _ ≤ ‖T‖ * (D ^ i * D / Real.sqrt H ^ i) :=
        mul_le_mul_of_nonneg_left (hbjet i hi x) T.opNorm_nonneg
      _ = D ^ i * (‖T‖ * D) / Real.sqrt H ^ i := by ring
      _ ≤ E ^ i * E / Real.sqrt H ^ i :=
        div_le_div_of_nonneg_right
          (mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans hD) hDE _)
            (le_max_right _ _) (mul_nonneg T.opNorm_nonneg (zero_le_one.trans hD))
            (by positivity)) (by positivity)


/-- Below the inner edge the symbol is one and its two time derivatives
vanish. This is the low-frequency plateau used in the annular localization. -/
theorem levelLowSymbolTimeJet_eq_of_lt_inner {l u : ℝ} (hlu : l < u)
    (B : Fin 3 → LevelMetric) (j : Fin 3) {z : Space} (hz : levelMetricSq (B 0) z < l) :
    levelLowSymbolTimeJet l u B j z = if j = 0 then 1 else 0 := by
  have he : levelLowProfile l u =ᶠ[𝓝 (levelMetricSq (B 0) z)] (fun _ ↦ 1) := by
    filter_upwards [gt_mem_nhds hz] with s hs
    rw [levelLowProfile, Real.smoothTransition.zero_of_nonpos, sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs.le) (sub_nonneg.mpr hlu.le)
  have hd := he.deriv
  have hd₁ : deriv (levelLowProfile l u) (levelMetricSq (B 0) z) = 0 :=
    hd.eq_of_nhds.trans (deriv_const _ _)
  have hd₂ : deriv (deriv (levelLowProfile l u)) (levelMetricSq (B 0) z) = 0 :=
    hd.deriv.eq_of_nhds.trans (by simp)
  simp only [levelLowSymbolTimeJet, levelLowCutoffSymbol, he.eq_of_nhds, hd₁, hd₂,
    zero_mul, add_zero, ite_self]

/-- Removing the exterior constant metric symbol leaves a remainder supported
in the spatial extension set and the common scaled-frequency ball. -/
theorem tsupport_levelLowSymbolTimeJet_sub_exterior_subset
    {l u c R : ℝ} (hlu : l < u) (hc : 0 < c) (hR : 0 ≤ R) (hu : u ≤ c * R ^ 2)
    (B : Space → Fin 3 → LevelMetric) (Bext : Fin 3 → LevelMetric)
    (hB : ∀ y z, c * ‖z‖ ^ 2 ≤ levelMetricSq (B y 0) z)
    (hBext : ∀ z, c * ‖z‖ ^ 2 ≤ levelMetricSq (Bext 0) z)
    {K : Set Space} (hK : IsClosed K) (hExt : ∀ y ∉ K, B y = Bext) (j : Fin 3) :
    tsupport (fun p : Space × Space ↦
      levelLowSymbolTimeJet l u (B p.1) j p.2 - levelLowSymbolTimeJet l u Bext j p.2) ⊆
      K ×ˢ Metric.closedBall 0 R := by
  apply closure_minimal _ (hK.prod Metric.isClosed_closedBall)
  intro p hp
  refine ⟨?_, ?_⟩
  · by_contra hy
    exact hp (by dsimp only; rw [hExt p.1 hy, sub_self])
  · by_contra hz
    have hv (M : Fin 3 → LevelMetric) (hM : ∀ z, c * ‖z‖ ^ 2 ≤ levelMetricSq (M 0) z) :
        levelLowSymbolTimeJet l u M j p.2 = 0 := by
      by_contra hn
      exact hz (tsupport_levelLowSymbolTimeJet_subset hlu hc hR hu M hM j (subset_closure hn))
    exact hp (by dsimp only; rw [hv (B p.1) (hB p.1), hv Bext hBext, sub_self])


/-- The low symbol has values in the unit interval. -/
theorem levelLowCutoffSymbol_mem_Icc (l u : ℝ) (B : LevelMetric) (z : Space) :
    levelLowCutoffSymbol l u B z ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _), sub_le_self _ (Real.smoothTransition.nonneg _)⟩

/-- The low symbol is even in the covector. -/
theorem levelLowCutoffSymbol_even (l u : ℝ) (B : LevelMetric) :
    Function.Even (levelLowCutoffSymbol l u B) := by
  intro z
  simp only [levelLowCutoffSymbol, levelMetricSq, map_neg, inner_neg_left, inner_neg_right, neg_neg]


/-- A jointly smooth phase metric gives a jointly smooth physical symbol. -/
theorem contDiff_levelLowPhysicalSymbol (l u h δ : ℝ)
    {B : ℝ → Space → LevelMetric}
    (hB : ContDiff ℝ ∞ (fun p : ℝ × Space ↦ B p.1 p.2)) :
    ContDiff ℝ ∞ (fun p : (ℝ × Space) × Space ↦
      levelLowPhysicalSymbol l u h δ B p.1.1 p.1.2 p.2) := by
  have hLin : ContDiff ℝ ∞ (fun a : ℝ ↦ -δ * a) := contDiff_const.mul contDiff_id
  have hExp : ContDiff ℝ ∞ (fun a : ℝ ↦ Real.exp (-δ * a)) := Real.contDiff_exp.comp hLin
  have hH : ContDiff ℝ ∞ (levelSymbolScale h δ) := by
    unfold levelSymbolScale
    exact contDiff_const.mul hExp
  have htime : ContDiff ℝ ∞ (fun p : (ℝ × Space) × Space ↦ p.1.1) :=
    contDiff_fst.comp contDiff_fst
  have hz : ContDiff ℝ ∞ (fun p : (ℝ × Space) × Space ↦ levelSymbolScale h δ p.1.1 • p.2) :=
    (hH.comp htime).smul contDiff_snd
  have hm : ContDiff ℝ ∞ (fun p : (ℝ × Space) × Space ↦ B p.1.1 p.1.2) :=
    hB.comp contDiff_fst
  have hcomp := (contDiff_levelLowCutoffSymbol l u).comp (hm.prodMk hz)
  simpa only [Function.comp_def, levelLowPhysicalSymbol] using hcomp

end NLW
