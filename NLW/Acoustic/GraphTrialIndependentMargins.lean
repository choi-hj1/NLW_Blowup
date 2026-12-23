module

public import NLW.Acoustic.GraphTrialClockPullback
public import NLW.Acoustic.TrialSmoothDifference
import NLW.Acoustic.GraphTrialFiniteTaylor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Uniform margins for independently clocked trial graphs -/

public section

namespace NLW

open Set Filter ContinuousLinearMap
open scoped ContDiff RealInnerProductSpace Topology

local notation "ST" => ℝ × Space
local notation "Point" => ST × ℝ

/-- The polynomial graph in coefficient coordinates before smoothing. -/
@[expose] def trialGraphOrbitPolynomial {G : Type*} (base : G → ℝ) (corr : ℕ → G → ℝ) :
    ℝ → G → ℝ :=
  trialUnsmoothedSum (insert 0 (Finset.Icc 2 199)) id (trialGraphCoefficient base corr)

private theorem trialGraphOrbitPolynomial_zero {G : Type*} (base : G → ℝ) (corr : ℕ → G → ℝ)
    (r : G) : trialGraphOrbitPolynomial base corr 0 r = base r := by
  rw [trialGraphOrbitPolynomial, trialUnsmoothedSum, Finset.sum_insert (by simp)]
  rw [Finset.sum_eq_zero (fun i hi => ?_)]
  · simp [trialGraphCoefficient]
  · have hi₀ : i ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
    simp [zero_pow hi₀]

private theorem contDiff_trialGraphOrbitPolynomial {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {base : G → ℝ} {corr : ℕ → G → ℝ} {n : ℕ∞ω}
    (hb : ContDiff ℝ n base) (hc : ∀ i ∈ Finset.Icc 2 199, ContDiff ℝ n (corr i)) :
    ContDiff ℝ n (fun r : ℝ × G => trialGraphOrbitPolynomial base corr r.1 r.2) := by
  unfold trialGraphOrbitPolynomial trialUnsmoothedSum
  apply ContDiff.sum
  intro i hi
  apply (contDiff_fst.pow i).mul
  apply ContDiff.comp _ contDiff_snd
  rcases Finset.mem_insert.mp hi with rfl | hi
  · simpa only [trialGraphCoefficient, ite_true] using hb
  · have hi₀ : i ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
    simpa only [trialGraphCoefficient, ite_eq_right hi₀] using hc i hi

private theorem clockRestriction_at (δ H : ℝ) (z : ST) :
    graphTrialClockRestriction (H * Real.exp (δ * z.1)) δ z = (z, H) := by
  unfold graphTrialClockRestriction
  rw [mul_assoc, ← Real.exp_add, show δ * z.1 + -δ * z.1 = 0 by ring,
    Real.exp_zero, mul_one]

private theorem slope_clockRestriction_at {δ H : ℝ} {ψ : Point → ℝ} {z : ST}
    (hψ : DifferentiableAt ℝ ψ (z, H)) :
    phaseGraphSlope 1 (ψ ∘ graphTrialClockRestriction (H * Real.exp (δ * z.1)) δ) z =
      graphTrialSlope δ ψ (z, H) := by
  let h := H * Real.exp (δ * z.1)
  have hK : graphTrialClockRestriction h δ z = (z, H) := clockRestriction_at δ H z
  have hd := (hasFDerivAt_id z).prodMk
    (((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).const_mul (-δ)).exp.const_mul h)
  change HasFDerivAt (graphTrialClockRestriction h δ) _ z at hd
  have hψ' : DifferentiableAt ℝ ψ (graphTrialClockRestriction h δ z) := by rwa [hK]
  rw [phaseGraphSlope, graphTrialSlope, acousticFieldDeriv, fderiv_comp z hψ' hd.differentiableAt,
    hd.fderiv, hK, one_mul]
  congr 1
  change fderiv ℝ ψ (z, H) ((1, 0), h * (Real.exp (-δ * z.1) * (-δ * 1))) =
    fderiv ℝ ψ (z, H) (trialClockField δ 1 (fun _ => (1, 0)) (z, H))
  have hscale := congrArg Prod.snd hK
  change h * Real.exp (-δ * z.1) = H at hscale
  simp only [trialClockField, mul_one]
  rw [← mul_assoc, hscale]
  congr 2
  ring

private theorem grad_sub_le_of_fderiv_sub_le {g ref : ST → ℝ} {z : ST} {b : ℝ}
    (hg : DifferentiableAt ℝ g z) (hr : DifferentiableAt ℝ ref z)
    (hb : ‖fderiv ℝ (g - ref) z‖ ≤ b) :
    ‖gradient (fun x => g (z.1, x)) z.2 - gradient (fun x => ref (z.1, x)) z.2‖ ≤ b := by
  let L := ContinuousLinearMap.inr ℝ ℝ Space
  have hs (f : ST → ℝ) (hf : DifferentiableAt ℝ f z) :
      fderiv ℝ (fun x => f (z.1, x)) z.2 = (fderiv ℝ f z).comp L :=
    (hf.hasFDerivAt.comp z.2 ((hasFDerivAt_const z.1 z.2).prodMk
      (hasFDerivAt_id z.2))).fderiv
  rw [← (InnerProductSpace.toDual ℝ Space).norm_map, map_sub, toDual_gradient, toDual_gradient,
    hs g hg, hs ref hr, ← sub_comp, ← fderiv_sub hg hr]
  have hL : ‖L‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖((0 : ℝ), x)‖ ≤ 1 * ‖x‖
    simp
  calc
    _ ≤ ‖fderiv ℝ (g - ref) z‖ * ‖L‖ := opNorm_comp_le _ _
    _ ≤ b * 1 := mul_le_mul hb hL (norm_nonneg _) ((norm_nonneg _).trans hb)
    _ = b := mul_one _

private theorem transferred_graph_margins {g ref : ST → ℝ} {z : ST} {R b ε w M : ℝ}
    (hg : DifferentiableAt ℝ g z) (hr : DifferentiableAt ℝ ref z)
    (hx : ‖z.2‖ ≤ R) (hε : 0 < ε)
    (hgap : let v := gradient (fun x => ref (z.1, x)) z.2
      ‖v‖ + ε ≤ 1 - ⟪v, z.2⟫)
    (hlo : w ≤ phaseGraphSlope 1 ref z) (hhi : phaseGraphSlope 1 ref z ≤ M)
    (hb : ‖fderiv ℝ (g - ref) z‖ ≤ b)
    (hbw : b ≤ w / 2) (hb₁ : b ≤ 1) (hbε : b * (1 + R) ≤ ε / 2) :
    w / 2 ≤ phaseGraphSlope 1 g z ∧ phaseGraphSlope 1 g z ≤ M + 1 ∧
      (ε / 2) ^ 2 ≤ physicalGraphRadicand g z := by
  have hs := (le_opNorm (fderiv ℝ (g - ref) z) ((1, 0) : ST))
  have hsn : ‖((1, 0) : ST)‖ = 1 := by simp [Prod.norm_def]
  rw [hsn, mul_one] at hs
  have hs' := hs.trans hb
  rw [fderiv_sub hg hr] at hs'
  change ‖fderiv ℝ g z (1, 0) - fderiv ℝ ref z (1, 0)‖ ≤ _ at hs'
  have hsl : |phaseGraphSlope 1 g z - phaseGraphSlope 1 ref z| ≤ b := by
    rw [phaseGraphSlope, phaseGraphSlope, one_mul, one_mul, add_sub_add_left_eq_sub,
      ← Real.norm_eq_abs]
    exact hs'
  obtain ⟨hsl₁, hsl₂⟩ := abs_le.mp hsl
  refine ⟨by linarith only [hlo, hsl₁, hbw], by linarith only [hhi, hsl₂, hb₁], ?_⟩
  let v := gradient (fun x => ref (z.1, x)) z.2
  let u := gradient (fun x => g (z.1, x)) z.2
  have huv : ‖u - v‖ ≤ b := grad_sub_le_of_fderiv_sub_le hg hr hb
  have hnorm : ‖u‖ ≤ ‖v‖ + b := by
    calc
      ‖u‖ = ‖v + (u - v)‖ := by rw [add_comm, sub_add_cancel]
      _ ≤ ‖v‖ + ‖u - v‖ := norm_add_le _ _
      _ ≤ ‖v‖ + b := add_le_add_right huv _
  have hinner : ⟪u, z.2⟫ - ⟪v, z.2⟫ ≤ b * R := by
    rw [← inner_sub_left]
    exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
      (mul_le_mul huv hx (norm_nonneg _) ((norm_nonneg _).trans huv)))
  apply sq_le_physicalGraphRadicand_of_timelike_gap (by positivity : 0 ≤ ε / 2)
  change ‖u‖ + ε / 2 ≤ 1 - ⟪u, z.2⟫
  change ‖v‖ + ε ≤ 1 - ⟪v, z.2⟫ at hgap
  linarith only [hgap, hnorm, hinner, hbε, show b * (1 + R) = b + b * R by ring]


section Coefficients

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem orbit_clock_perturbation {F : ℝ → G → ℝ}
    (L : ST →L[ℝ] G) (c : G) (δ H : ℝ) (z : ST) {B : ℝ}
    (hd : DifferentiableAt ℝ (fun r : ℝ × G => F r.1 r.2) (H, L z + c))
    (hx : ‖fderiv ℝ (F H) (L z + c)‖ ≤ B)
    (hH : |trialLogDerivative (fun t => F t (L z + c)) H| ≤ B) :
    ‖fderiv ℝ (trialGraphCoefficientOrbit L c F ∘
      graphTrialClockRestriction (H * Real.exp (δ * z.1)) δ) z‖ ≤ (‖L‖ + |δ|) * B := by
  let h := H * Real.exp (δ * z.1)
  let d := fderiv ℝ (fun r : ℝ × G => F r.1 r.2) (H, L z + c)
  have hh : h * Real.exp (-δ * z.1) = H := congrArg Prod.snd (clockRestriction_at δ H z)
  have hr := (L.hasFDerivAt (x := z)).add_const c
  have hs := ((hasFDerivAt_fst (𝕜 := ℝ) (p := z)).const_mul (-δ)).exp.const_mul h
  have hA : (h * Real.exp (-δ * z.1), L z + c) = (H, L z + c) := by rw [hh]
  have hF := (hA.symm ▸ hd.hasFDerivAt :
    HasFDerivAt (fun r : ℝ × G => F r.1 r.2) d (h * Real.exp (-δ * z.1), L z + c))
  have he := (hF.comp z (hs.prodMk hr)).fderiv
  change fderiv ℝ (trialGraphCoefficientOrbit L c F ∘
    graphTrialClockRestriction h δ) z = _ at he
  have hx' (v : G) : d (0, v) = fderiv ℝ (F H) (L z + c) v := by
    have hk := (hd.hasFDerivAt.comp (L z + c) ((hasFDerivAt_const H (L z + c)).prodMk
      (hasFDerivAt_id (L z + c)))).fderiv
    exact (DFunLike.congr_fun hk v).symm
  have hH' : trialLogDerivative (fun t => F t (L z + c)) H = H * d (1, 0) := by
    unfold trialLogDerivative
    have hd' : HasDerivAt (fun t => F t (L z + c)) (d (1, 0)) H :=
      by
        have hcomp := hd.hasFDerivAt.comp H ((hasFDerivAt_id H).prodMk
          (hasFDerivAt_const (L z + c) H))
        exact hcomp.hasDerivAt
    rw [hd'.deriv]
  apply opNorm_le_bound _ (mul_nonneg (add_nonneg (norm_nonneg _) (abs_nonneg _))
    ((norm_nonneg _).trans hx))
  intro v
  rw [he]
  change ‖d (h * (Real.exp (-δ * z.1) * (-δ * v.1)), L v)‖ ≤ _
  rw [← mul_assoc, hh]
  have hv : (H * (-δ * v.1), L v) = (0, L v) + (-δ * v.1) • ((H, 0) : ℝ × G) := by
    ext <;> simp [mul_comm]
  have hdH : d (H, 0) = H * d (1, 0) := by
    rw [show ((H, 0) : ℝ × G) = H • ((1, 0) : ℝ × G) by simp, map_smul]
    rfl
  rw [hv, map_add, map_smul, hx', hdH, ← hH']
  have hv₁ : |v.1| ≤ ‖v‖ := by rw [← Real.norm_eq_abs]; exact norm_fst_le _
  calc
    _ ≤ ‖fderiv ℝ (F H) (L z + c) (L v)‖ +
        ‖(-δ * v.1) • trialLogDerivative (fun t => F t (L z + c)) H‖ := norm_add_le _ _
    _ ≤ B * (‖L‖ * ‖v‖) + (|δ| * ‖v‖) * B := by
      apply add_le_add
      · exact (le_opNorm _ _).trans (mul_le_mul hx (le_opNorm L v) (norm_nonneg _)
          ((norm_nonneg _).trans hx))
      · rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_neg]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hv₁ (abs_nonneg _)) hH (abs_nonneg _)
          (mul_nonneg (abs_nonneg _) (norm_nonneg _))
    _ = _ := by ring

omit [NormedAddCommGroup G] [NormedSpace ℝ G] in
private theorem trialLogDerivative_sub_at {F K : ℝ → G → ℝ} {H : ℝ} {x : G}
    (hF : DifferentiableAt ℝ (fun t => F t x) H)
    (hK : DifferentiableAt ℝ (fun t => K t x) H) :
    trialLogDerivative (fun t => F t x - K t x) H =
      trialLogDerivative (fun t => F t x) H - trialLogDerivative (fun t => K t x) H := by
  change H * deriv ((fun t => F t x) - (fun t => K t x)) H =
    H * deriv (fun t => F t x) H - H * deriv (fun t => K t x) H
  rw [deriv_sub hF hK, mul_sub]

end Coefficients

section Smoothing

open MeasureTheory

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [FiniteDimensional ℝ G] [MeasureSpace G] [BorelSpace G]
  [Measure.IsAddHaarMeasure (volume : Measure G)]

private theorem first_coefficient_jets
    {base : G → ℝ} {corr : ℕ → G → ℝ}
    (hb : ContDiff ℝ (1101 : ℕ) base)
    (hbB : ∀ k ≤ 1101, ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ k base x‖ ≤ B)
    (hc : ∀ i ∈ Finset.Icc 2 199, ContDiff ℝ (1101 : ℕ) (corr i))
    (hcB : ∀ i ∈ Finset.Icc 2 199, ∀ k ≤ 1101, ∃ B : ℝ,
      ∀ x, ‖iteratedFDeriv ℝ k (corr i) x‖ ≤ B) :
    ∃ C : ℝ, 1 ≤ C ∧
      ∀ (F : ℝ → G → ℝ), (F = trialGraphOrbitPolynomial base corr ∨ F = trialSmoothedGraph base corr) →
        ∀ H ∈ Ioc (0 : ℝ) 1, ∀ x,
          ContDiffAt ℝ 1 (fun r : ℝ × G => F r.1 r.2) (H, x) ∧
          ‖F H x - base x‖ ≤ C * H ^ 2 ∧
          ‖fderiv ℝ (fun y => F H y - base y) x‖ ≤ C * H ^ 2 ∧
          |trialLogDerivative (fun t => F t x - base x) H| ≤ C * H ^ 2 := by
  obtain ⟨C, hC, hS⟩ := exists_trialSmoothedGraph_perturbation_bound_300 base corr hb hbB
    (fun i hi => (hc i hi).of_le (by norm_num)) (fun i hi k hk => hcB i hi k (by omega))
  obtain ⟨D, hD, hE⟩ := exists_trialSmoothedSum_error_bound_300
    (insert 0 (Finset.Icc 2 199)) id (trialGraphCoefficient base corr)
    (fun i hi => by
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simpa only [trialGraphCoefficient, ite_true] using hb
      · have hi₀ : i ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
        simpa only [trialGraphCoefficient, ite_eq_right hi₀] using hc i hi)
    (fun i hi => by
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simpa only [trialGraphCoefficient, ite_true] using hbB
      · have hi₀ : i ≠ 0 := by have := (Finset.mem_Icc.mp hi).1; omega
        simpa only [trialGraphCoefficient, ite_eq_right hi₀] using hcB i hi)
  refine ⟨1 + C + D, by linarith only [hC, hD], ?_⟩
  intro F hF H hH x
  let S := trialSmoothedGraph base corr
  let P := trialGraphOrbitPolynomial base corr
  have hs : ContDiffAt ℝ 1 (fun r : ℝ × G => S r.1 r.2) (H, x) :=
    ((contDiffOn_trialSmoothedGraph base corr hb.continuous
      (fun i hi => (hc i hi).continuous)).contDiffAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds
        (show (H, x) ∈ Ioi (0 : ℝ) ×ˢ univ from ⟨hH.1, mem_univ x⟩))).of_le (by simp)
  have hp : ContDiffAt ℝ 1 (fun r : ℝ × G => P r.1 r.2) (H, x) :=
    (contDiff_trialGraphOrbitPolynomial (hb.of_le (by norm_num))
      (fun i hi => (hc i hi).of_le (by norm_num))).contDiffAt
  have hB := (hb.of_le (by norm_num : (1 : ℕ∞ω) ≤ 1101)).contDiffAt (x := x)
  have hS₀ : ‖S H x - base x‖ ≤ C * H ^ 2 := by
    simpa only [Function.iterate_zero, id_eq, norm_iteratedFDeriv_zero] using
      hS 0 0 (by omega) (by omega) H hH x
  have hS₁ : ‖fderiv ℝ (fun x => S H x - base x) x‖ ≤ C * H ^ 2 := by
    simpa only [Function.iterate_zero, id_eq, norm_iteratedFDeriv_one] using
      hS 0 1 (by omega) (by omega) H hH x
  have hSH : |trialLogDerivative (fun t => S t x - base x) H| ≤ C * H ^ 2 := by
    simpa only [Function.iterate_one, norm_iteratedFDeriv_zero, Real.norm_eq_abs] using
      hS 1 0 (by omega) (by omega) H hH x
  have hpow : H ^ (400 : ℕ) ≤ H ^ 2 := pow_le_pow_of_le_one hH.1.le hH.2 (by omega)
  have hE₀ : ‖S H x - P H x‖ ≤ D * H ^ 2 := by
    have he : ‖S H x - P H x‖ ≤ D * H ^ (400 : ℕ) := by
      simpa only [Function.iterate_zero, id_eq, norm_iteratedFDeriv_zero, S, P, trialGraphOrbitPolynomial, trialSmoothedGraph] using
        hE 0 0 (by omega) (by omega) H hH x
    exact he.trans (mul_le_mul_of_nonneg_left hpow hD)
  have hE₁ : ‖fderiv ℝ (fun x => S H x - P H x) x‖ ≤ D * H ^ 2 := by
    have he : ‖fderiv ℝ (fun x => S H x - P H x) x‖ ≤ D * H ^ (400 : ℕ) := by
      simpa only [Function.iterate_zero, id_eq, norm_iteratedFDeriv_one, S, P, trialGraphOrbitPolynomial, trialSmoothedGraph] using
        hE 0 1 (by omega) (by omega) H hH x
    exact he.trans (mul_le_mul_of_nonneg_left hpow hD)
  have hEH : |trialLogDerivative (fun t => S t x - P t x) H| ≤ D * H ^ 2 := by
    have he : |trialLogDerivative (fun t => S t x - P t x) H| ≤ D * H ^ (400 : ℕ) := by
      simpa only [Function.iterate_one, norm_iteratedFDeriv_zero, Real.norm_eq_abs, S, P,
        trialGraphOrbitPolynomial, trialSmoothedGraph] using
        hE 1 0 (by omega) (by omega) H hH x
    exact he.trans (mul_le_mul_of_nonneg_left hpow hD)
  have hsum : C * H ^ 2 + D * H ^ 2 ≤ (1 + C + D) * H ^ 2 := by
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg H)
  rcases hF with rfl | rfl
  · have e : (fun t => P t x - base x) =
        (fun t => (S t x - base x) - (S t x - P t x)) := by funext t; ring
    have es : (fun y => P H y - base y) =
        (fun y => (S H y - base y) - (S H y - P H y)) := by funext y; ring
    have hsx : DifferentiableAt ℝ (S H) x := (hs.comp x (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt_one
    have hpx : DifferentiableAt ℝ (P H) x := (hp.comp x (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt_one
    have hst : DifferentiableAt ℝ (fun t => S t x) H := (hs.comp H (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt_one
    have hpt : DifferentiableAt ℝ (fun t => P t x) H := (hp.comp H (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt_one
    refine ⟨hp, ?_, ?_, ?_⟩
    · rw [congrFun es x]
      exact ((norm_sub_le _ _).trans (add_le_add hS₀ hE₀)).trans hsum
    · rw [es]
      change ‖fderiv ℝ ((S H - base) - (S H - P H)) x‖ ≤ _
      rw [fderiv_sub (hsx.sub hB.differentiableAt_one) (hsx.sub hpx)]
      exact ((norm_sub_le _ _).trans (add_le_add hS₁ hE₁)).trans hsum
    · rw [e, trialLogDerivative_sub_at
        (F := fun t _ => S t x - base x) (K := fun t _ => S t x - P t x) (x := x)
        (hst.sub (differentiableAt_const _)) (hst.sub hpt)]
      rw [← Real.norm_eq_abs] at hSH hEH ⊢
      exact ((norm_sub_le _ _).trans (add_le_add hSH hEH)).trans hsum
  · have hC' : C * H ^ 2 ≤ (1 + C + D) * H ^ 2 :=
      (le_add_of_nonneg_right (mul_nonneg hD (sq_nonneg H))).trans hsum
    exact ⟨hs, hS₀.trans hC', hS₁.trans hC', hSH.trans hC'⟩

end Smoothing


private theorem massSq_lower_of_clock_margins {ψ : Point → ℝ} {z : ST}
    {δ H A B ε w M : ℝ}
    (hψ : DifferentiableAt ℝ ψ (z, H))
    (ha : -A ≤ z.1) (hval : -B ≤ ψ (z, H)) (hε : 0 < ε) (hw : 0 < w)
    (hs : w ≤ graphTrialSlope δ ψ (z, H)) (hM : graphTrialSlope δ ψ (z, H) ≤ M)
    (hr : (ε / 2) ^ 2 ≤ physicalGraphRadicand
      (ψ ∘ graphTrialClockRestriction (H * Real.exp (δ * z.1)) δ) z) :
    (Real.exp (-(A + B)) * (ε / 2) / M) ^ 2 ≤ graphTrialMassSq δ ψ (z, H) := by
  let K := graphTrialClockRestriction (H * Real.exp (δ * z.1)) δ
  have hK : K z = (z, H) := clockRestriction_at δ H z
  have hψK : DifferentiableAt ℝ ψ (K z) := by rwa [hK]
  have hr₀ : 0 ≤ physicalGraphRadicand (ψ ∘ K) z := (sq_nonneg _).trans hr
  have hm := graphTrialMassSq_clockRestriction hψK hr₀
  change graphTrialMassSq δ ψ (K z) = physicalGraphMass (ψ ∘ K) z ^ 2 at hm
  rw [hK] at hm
  rw [hm, physicalGraphMass, Function.comp_apply, hK, slope_clockRestriction_at hψ]
  have hMs : 0 < graphTrialSlope δ ψ (z, H) := hw.trans_le hs
  have hM₀ : 0 < M := hMs.trans_le hM
  have hroot : ε / 2 ≤ Real.sqrt (physicalGraphRadicand (ψ ∘ K) z) := by
    simpa only [Real.sqrt_sq (by positivity : 0 ≤ ε / 2)] using Real.sqrt_le_sqrt hr
  have he := Real.exp_le_exp.mpr (show -(A + B) ≤ z.1 + ψ (z, H) by linarith only [ha, hval])
  apply pow_le_pow_left₀ (by positivity) _ 2
  rw [mul_div_assoc]
  apply mul_le_mul he _ (by positivity) (Real.exp_pos _).le
  exact (div_le_div_of_nonneg_left (by positivity) hMs hM).trans
    (div_le_div_of_nonneg_right hroot hMs.le)

private theorem eventually_graphTrialMassSq_ge {ψ : Point → ℝ} {δ μ : ℝ} {q : Point}
    (hψ : ContDiffAt ℝ 1 ψ q) (hs : 0 < graphTrialSlope δ ψ q)
    (hm : μ < graphTrialMassSq δ ψ q) :
    ∀ᶠ r in 𝓝 q, μ ≤ graphTrialMassSq δ ψ r := by
  have hd : ContDiffAt ℝ (0 + 1) ψ q := by simpa only [zero_add] using hψ
  have hv (v : ST) : ContDiffAt ℝ 0 (graphTrialVector δ ψ v) q :=
    contDiffAt_graphTrialVector_finite hd hs.ne' v
  exact (continuousAt_const.eventually_lt (contDiffAt_graphTrialMassSq_finite hv).continuousAt hm).mono
    (fun _ h => h.le)

section Uniform

open MeasureTheory

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [FiniteDimensional ℝ G] [MeasureSpace G] [BorelSpace G]
  [Measure.IsAddHaarMeasure (volume : Measure G)]

/-- One positive scale threshold works for the polynomial and smoothed graphs on
the entire centered cylinder. The coefficient offsets are arbitrary within the
family on which the base margins hold. The polynomial includes scale zero.
The mass lower bound also holds on a neighborhood of each allowed point. -/
theorem exists_trialGraphCoefficientOrbit_uniform_margins
    {I : Type*} (L : ST →L[ℝ] G) (c : I → G)
    {base : G → ℝ} {corr : ℕ → G → ℝ}
    (hb : ContDiff ℝ (1101 : ℕ) base)
    (hbB : ∀ k ≤ 1101, ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ k base x‖ ≤ B)
    (hc : ∀ i ∈ Finset.Icc 2 199, ContDiff ℝ (1101 : ℕ) (corr i))
    (hcB : ∀ i ∈ Finset.Icc 2 199, ∀ k ≤ 1101, ∃ B : ℝ,
      ∀ x, ‖iteratedFDeriv ℝ k (corr i) x‖ ≤ B)
    {s : Set ST} {A R δ ε w M : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) (hw : 0 < w)
    (hs : ∀ z ∈ s, -A ≤ z.1 ∧ ‖z.2‖ ≤ R)
    (hgap : ∀ i z, z ∈ s →
      let v := gradient (fun x => base (L (z.1, x) + c i)) z.2
      ‖v‖ + ε ≤ 1 - ⟪v, z.2⟫)
    (hlo : ∀ i z, z ∈ s → w ≤ phaseGraphSlope 1 (fun r => base (L r + c i)) z)
    (hhi : ∀ i z, z ∈ s → phaseGraphSlope 1 (fun r => base (L r + c i)) z ≤ M) :
    ∃ b μ : ℝ, 0 < b ∧ b ≤ 1 ∧ 0 < μ ∧
      ∀ i z, z ∈ s → ∀ H ∈ Icc 0 b, ∀ F : ℝ → G → ℝ,
        (F = trialGraphOrbitPolynomial base corr ∨ 0 < H ∧ F = trialSmoothedGraph base corr) →
        let ψ := trialGraphCoefficientOrbit L (c i) F
        let g := ψ ∘ graphTrialClockRestriction (H * Real.exp (δ * z.1)) δ
        (w / 2 ≤ graphTrialSlope δ ψ (z, H) ∧ graphTrialSlope δ ψ (z, H) ≤ M + 1) ∧
        (ε / 2) ^ 2 ≤ physicalGraphRadicand g z ∧
        μ ≤ graphTrialMassSq δ ψ (z, H) ∧
        (∀ᶠ q in 𝓝 (z, H), μ ≤ graphTrialMassSq δ ψ q) := by
  obtain ⟨C, hC, hjet⟩ := first_coefficient_jets hb hbB hc hcB
  obtain ⟨B, hB⟩ := hbB 0 (by omega)
  let D := C * (1 + ‖L‖ + |δ|)
  have hD : 0 < D := mul_pos (by linarith only [hC]) (by positivity)
  let b := min 1 (min (1 / D) (min (w / (2 * D)) (ε / (2 * D * (1 + R)))))
  have hb₀ : 0 < b := lt_min zero_lt_one (lt_min (by positivity) (lt_min (by positivity)
    (by positivity)))
  have hb₁ : b ≤ 1 := min_le_left _ _
  let U := max w M + 1
  let m := (Real.exp (-(A + (B + 1))) * (ε / 2) / U) ^ 2
  have hU : 0 < U := by
    dsimp only [U]
    linarith only [le_max_left w M, hw]
  have hm : 0 < m := by dsimp only [m]; positivity
  refine ⟨b, m / 2, hb₀, hb₁, by positivity, ?_⟩
  intro i z hz H hH F hF
  dsimp only
  let K := graphTrialClockRestriction (H * Real.exp (δ * z.1)) δ
  let ψ := trialGraphCoefficientOrbit L (c i) F
  let g := ψ ∘ K
  let ref := fun r : ST => base (L r + c i)
  have hK : K z = (z, H) := clockRestriction_at δ H z
  have hKc : ContDiff ℝ 1 K :=
    contDiff_id.prodMk (contDiff_const.mul (contDiff_const.mul contDiff_fst).exp)
  have href : ContDiff ℝ 1 ref :=
    (hb.of_le (by norm_num)).comp (L.contDiff.add contDiff_const)
  have hDH : D * H ^ 2 ≤ D * b := by
    calc
      _ ≤ D * H := mul_le_mul_of_nonneg_left
        (by nlinarith only [mul_nonneg hH.1 (sub_nonneg.mpr (hH.2.trans hb₁))]) hD.le
      _ ≤ _ := mul_le_mul_of_nonneg_left hH.2 hD.le
  have hbD : D * b ≤ 1 := by
    have h' : b ≤ 1 / D := (min_le_right (1 : ℝ) _).trans (min_le_left _ _)
    linarith only [(le_div_iff₀ hD).mp h']
  have hbw : D * b ≤ w / 2 := by
    have h : b ≤ w / (2 * D) := (min_le_right (1 : ℝ) _).trans
      ((min_le_right (1 / D) _).trans (min_le_left _ _))
    linarith only [(le_div_iff₀ (by positivity : 0 < 2 * D)).mp h]
  have hbε : D * b * (1 + R) ≤ ε / 2 := by
    have h : b ≤ ε / (2 * D * (1 + R)) := (min_le_right (1 : ℝ) _).trans
      ((min_le_right (1 / D) _).trans (min_le_right _ _))
    nlinarith only [(le_div_iff₀ (by positivity : 0 < 2 * D * (1 + R))).mp h]
  have hpert : ContDiffAt ℝ 1 ψ (z, H) ∧
      - (B + 1) ≤ ψ (z, H) ∧ ‖fderiv ℝ (g - ref) z‖ ≤ D * H ^ 2 := by
    have hA : ContDiff ℝ 1 (fun q : Point => (q.2, L q.1 + c i)) :=
      contDiff_snd.prodMk ((L.contDiff.comp contDiff_fst).add contDiff_const)
    by_cases hpos : 0 < H
    · obtain ⟨hFc, hv, hx, ht⟩ := hjet F (hF.imp id And.right) H
        ⟨hpos, hH.2.trans hb₁⟩ (L z + c i)
      have hd := (hFc.sub ((hb.of_le (by norm_num : (1 : ℕ∞ω) ≤ 1101)).comp
        contDiff_snd).contDiffAt).differentiableAt_one
      have hp := orbit_clock_perturbation (F := fun t x => F t x - base x)
        L (c i) δ H z hd hx ht
      have hDr : (‖L‖ + |δ|) * (C * H ^ 2) ≤ D * H ^ 2 := by
        dsimp only [D]
        nlinarith only [mul_nonneg (by linarith only [hC] : 0 ≤ C) (sq_nonneg H)]
      have hCv : C * H ^ 2 ≤ D * H ^ 2 := by
        dsimp only [D]
        have h : C ≤ C * (1 + ‖L‖ + |δ|) :=
          le_mul_of_one_le_right (by linarith only [hC])
            (by linarith only [norm_nonneg L, abs_nonneg δ])
        exact mul_le_mul_of_nonneg_right h (sq_nonneg H)
      have hva : |F H (L z + c i) - base (L z + c i)| ≤ C * H ^ 2 := by
        simpa only [Real.norm_eq_abs] using hv
      have hv' := (abs_le.mp hva).1
      have hBa : |base (L z + c i)| ≤ B := by
        simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hB (L z + c i)
      have hbase := (abs_le.mp hBa).1
      have heq : g - ref = trialGraphCoefficientOrbit L (c i) (fun t x => F t x - base x) ∘ K :=
        rfl
      have hψc := hFc.comp (z, H) hA.contDiffAt
      refine ⟨hψc, ?_, heq ▸ hp.trans hDr⟩
      change -(B + 1) ≤ F H (L z + c i)
      linarith only [hv', hbase, hCv.trans (hDH.trans hbD)]
    · have hzero : H = 0 := le_antisymm (le_of_not_gt hpos) hH.1
      subst H
      have hFp := hF.resolve_right (fun h => (lt_irrefl _ h.1))
      subst F
      have h0 : g = ref := by
        funext r
        change trialGraphOrbitPolynomial base corr (0 * Real.exp (δ * z.1) *
          Real.exp (-δ * r.1)) (L r + c i) = _
        rw [zero_mul, zero_mul, trialGraphOrbitPolynomial_zero]
      refine ⟨(contDiff_trialGraphOrbitPolynomial (hb.of_le (by norm_num))
        (fun i hi => (hc i hi).of_le (by norm_num))).contDiffAt.comp (z, 0) hA.contDiffAt,
        ?_, ?_⟩
      · change -(B + 1) ≤ trialGraphOrbitPolynomial base corr 0 (L z + c i)
        rw [trialGraphOrbitPolynomial_zero]
        have hBa : |base (L z + c i)| ≤ B := by
          simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hB (L z + c i)
        have hbase := (abs_le.mp hBa).1
        linarith only [hbase]
      · simp only [h0, sub_self, fderiv_zero, Pi.zero_apply, norm_zero,
          zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, le_refl]
  have hψK : DifferentiableAt ℝ ψ (K z) := by rw [hK]; exact hpert.1.differentiableAt_one
  have hg : DifferentiableAt ℝ g z := hψK.comp z (hKc.differentiable (by simp) z)
  have hgeom := transferred_graph_margins hg href.contDiffAt.differentiableAt_one
    (hs z hz).2 hε (hgap i z hz) (hlo i z hz) (hhi i z hz)
    (hpert.2.2.trans hDH) hbw hbD hbε
  rw [show phaseGraphSlope 1 g z = graphTrialSlope δ ψ (z, H) from
    slope_clockRestriction_at hpert.1.differentiableAt_one] at hgeom
  have hm' := massSq_lower_of_clock_margins hpert.1.differentiableAt_one (hs z hz).1
    hpert.2.1 hε (show 0 < w / 2 by positivity) hgeom.1
    (hgeom.2.1.trans (add_le_add_left (le_max_right w M) 1)) hgeom.2.2
  have hm'' : m / 2 < graphTrialMassSq δ ψ (z, H) :=
    (show m / 2 < m by linarith only [hm]).trans_le hm'
  exact ⟨⟨hgeom.1, hgeom.2.1⟩, hgeom.2.2, hm''.le,
    eventually_graphTrialMassSq_ge hpert.1
      ((show 0 < w / 2 by positivity).trans_le hgeom.1) hm''⟩

end Uniform


section Anchors

open MeasureTheory

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem anchored_eq_centered (rate : E) (L : E × ST →L[ℝ] G)
    (F : ℝ → G → ℝ) (δ H a θ : ℝ) (η : E) (x : Space) :
    (fun r : ST =>
      graphTrialAnchoredGraph rate δ (fun u : (E × ℝ) × ST => F u.1.2 (L (u.1.1, u.2)))
        ((η, H, θ), (a, x)) ((a, 0) + r)) =
      trialGraphCoefficientOrbit (L.comp (graphTrialSlowArgument rate)) (L (η, (a, 0))) F ∘
        graphTrialClockRestriction H δ := by
  funext r
  have ht : a + r.1 - a = r.1 := by ring
  change F (H * Real.exp (-δ * (a + r.1 - a)))
      (L (η + (a + r.1 - a) • rate, (a, 0) + r)) =
    F (H * Real.exp (-δ * r.1)) (L (r.1 • rate, r) + L (η, (a, 0)))
  rw [ht, ← map_add, add_comm ((r.1 • rate), r)]
  rfl

/-- Centering at the anchor preserves the anchored slope and radicand. The
scale derivative in the centered slope is the derivative along the
exponential clock, including its value at scale zero for a polynomial. -/
theorem graphTrialAnchoredGraph_margins_eq_centered (rate : E) (L : E × ST →L[ℝ] G)
    (F : ℝ → G → ℝ) (δ H a θ : ℝ) (η : E) (x : Space)
    (hF : DifferentiableAt ℝ (fun u : ℝ × G => F u.1 u.2) (H, L (η, (a, x)))) :
    let g := graphTrialAnchoredGraph rate δ
      (fun u : (E × ℝ) × ST => F u.1.2 (L (u.1.1, u.2))) ((η, H, θ), (a, x))
    let ψ := trialGraphCoefficientOrbit (L.comp (graphTrialSlowArgument rate)) (L (η, (a, 0))) F
    phaseGraphSlope 1 g (a, x) = graphTrialSlope δ ψ ((0, x), H) ∧
      physicalGraphRadicand g (a, x) =
        physicalGraphRadicand (ψ ∘ graphTrialClockRestriction (H * Real.exp (δ * 0)) δ) (0, x) := by
  dsimp only
  let g := graphTrialAnchoredGraph rate δ
    (fun u : (E × ℝ) × ST => F u.1.2 (L (u.1.1, u.2))) ((η, H, θ), (a, x))
  let ψ := trialGraphCoefficientOrbit (L.comp (graphTrialSlowArgument rate)) (L (η, (a, 0))) F
  let K := graphTrialClockRestriction (H * Real.exp (δ * 0)) δ
  have hK : K = graphTrialClockRestriction H δ := by simp only [K, mul_zero, Real.exp_zero, mul_one]
  have he : (fun r : ST => g ((a, 0) + r)) = ψ ∘ K := by
    rw [hK]
    exact anchored_eq_centered rate L F δ H a θ η x
  let Q : Point → ℝ × G :=
    fun q => (q.2, (L.comp (graphTrialSlowArgument rate)) q.1 + L (η, (a, 0)))
  have hQ : Q ((0, x), H) = (H, L (η, (a, x))) := by
    change (H, L (graphTrialSlowArgument rate (0, x)) + L (η, (a, 0))) = _
    rw [← map_add]
    simp [graphTrialSlowArgument]
  have hQc : Differentiable ℝ Q :=
    differentiable_snd.prodMk (((L.comp (graphTrialSlowArgument rate)).differentiable.comp
      differentiable_fst).add (differentiable_const _))
  have hψ : DifferentiableAt ℝ ψ ((0, x), H) :=
    (hQ.symm ▸ hF).comp ((0, x), H) (hQc _)
  change phaseGraphSlope 1 g (a, x) = _ ∧ physicalGraphRadicand g (a, x) = _
  constructor
  · rw [← slope_clockRestriction_at hψ, ← he, phaseGraphSlope, phaseGraphSlope,
      fderiv_comp_add_left]
    simp only [Prod.mk_add_mk, add_zero, zero_add]
  · rw [← he, physicalGraphRadicand, physicalGraphRadicand]
    simp only [Prod.mk_add_mk, add_zero, zero_add]

end Anchors

section IndependentMargins

open MeasureTheory

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [FiniteDimensional ℝ G] [MeasureSpace G] [BorelSpace G]
  [Measure.IsAddHaarMeasure (volume : Measure G)]

/-- The centered residual and the anchored independent residual use the same
scale threshold. Centered polynomial slope and mass bounds hold down to zero.
At positive scale both graphs have the same lower mass bound on a neighborhood
of the centered slice. The anchored lower bounds apply on the larger ball
for every slow and fast angle. These give the margin premises of
`exists_centered_graphTrialSmoothedResidual_spatial_decay` and
`exists_graphTrialIndependentSmoothedResidual_spatial_bounds`. -/
theorem exists_graphTrialIndependent_uniform_margins
    (rate : E) (L : E × ST →L[ℝ] G)
    {base : G → ℝ} {corr : ℕ → G → ℝ}
    (hb : ContDiff ℝ (1101 : ℕ) base)
    (hbB : ∀ k ≤ 1101, ∃ B : ℝ, ∀ x, ‖iteratedFDeriv ℝ k base x‖ ≤ B)
    (hc : ∀ i ∈ Finset.Icc 2 199, ContDiff ℝ (1101 : ℕ) (corr i))
    (hcB : ∀ i ∈ Finset.Icc 2 199, ∀ k ≤ 1101, ∃ B : ℝ,
      ∀ x, ‖iteratedFDeriv ℝ k (corr i) x‖ ≤ B)
    {s : Set ST} {J : Set ℝ} {A R δ ε w M : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) (hw : 0 < w)
    (hs : ∀ z ∈ s, -A ≤ z.1 ∧ ‖z.2‖ ≤ R)
    (hball : ∀ x ∈ Metric.ball (0 : Space) R, (0, x) ∈ s)
    (hgap : ∀ (η : E) (a : J) z, z ∈ s →
      let v := gradient (fun x => base (L (η + z.1 • rate, (a + z.1, x)))) z.2
      ‖v‖ + ε ≤ 1 - ⟪v, z.2⟫)
    (hlo : ∀ (η : E) (a : J) z, z ∈ s →
      w ≤ phaseGraphSlope 1 (fun r => base (L (η + r.1 • rate, (a + r.1, r.2)))) z)
    (hhi : ∀ (η : E) (a : J) z, z ∈ s →
      phaseGraphSlope 1 (fun r => base (L (η + r.1 • rate, (a + r.1, r.2)))) z ≤ M) :
    let Lg := L.comp (graphTrialSlowArgument rate)
    let ψ η (a : J) := trialGraphCoefficientOrbit Lg (L (η, (a, 0))) (trialGraphOrbitPolynomial base corr)
    let gs η (a : J) := trialGraphCoefficientOrbit Lg (L (η, (a, 0))) (trialSmoothedGraph base corr)
    ∃ b μ : ℝ, 0 < b ∧ b ≤ 1 ∧ 0 < μ ∧
      (∀ η (a : J) z, z ∈ s → ∀ H ∈ Icc 0 b,
        w / 2 ≤ graphTrialSlope δ (ψ η a) (z, H) ∧ μ ≤ graphTrialMassSq δ (ψ η a) (z, H)) ∧
      (∀ η (a : J) y, (0, y) ∈ s → ∀ H ∈ Ioc 0 b,
        w / 2 ≤ graphTrialSlope δ (gs η a) ((0, y), H) ∧
        (∀ᶠ q in 𝓝 ((0, y), H),
          μ ≤ graphTrialMassSq δ (gs η a) q ∧ μ ≤ graphTrialMassSq δ (ψ η a) q)) ∧
      (∀ η (a : J) θ, ∀ x ∈ Metric.ball (0 : Space) R, ∀ H ∈ Icc 0 b,
        ∀ F : ℝ → G → ℝ,
          (F = trialGraphOrbitPolynomial base corr ∨ 0 < H ∧ F = trialSmoothedGraph base corr) →
          let g := graphTrialAnchoredGraph rate δ
            (fun u : (E × ℝ) × ST => F u.1.2 (L (u.1.1, u.2))) ((η, H, θ), (a, x))
          (w / 2 ≤ phaseGraphSlope 1 g (a, x) ∧ phaseGraphSlope 1 g (a, x) ≤ M + 1) ∧
          (ε / 2) ^ 2 ≤ physicalGraphRadicand g (a, x)) := by
  dsimp only
  let Lg := L.comp (graphTrialSlowArgument rate)
  let c : E × J → G := fun i => L (i.1, (i.2, 0))
  have he (i : E × J) (z : ST) :
      Lg z + c i = L (i.1 + z.1 • rate, ((i.2 : ℝ) + z.1, z.2)) := by
    rcases z with ⟨t, x⟩
    change L (t • rate, (t, x)) + L (i.1, ((i.2 : ℝ), 0)) = _
    rw [add_comm, ← map_add]
    simp only [Prod.mk_add_mk, zero_add]
  obtain ⟨b, μ, hb₀, hb₁, hμ, hm⟩ :=
    exists_trialGraphCoefficientOrbit_uniform_margins Lg c hb hbB hc hcB
      (δ := δ) hR hε hw hs
      (fun i z hz => by simpa only [he] using hgap i.1 i.2 z hz)
      (fun i z hz => by simpa only [he] using hlo i.1 i.2 z hz)
      (fun i z hz => by simpa only [he] using hhi i.1 i.2 z hz)
  refine ⟨b, μ, hb₀, hb₁, hμ, ?_, ?_, ?_⟩
  · intro η a z hz H hH
    have hp := hm (η, a) z hz H hH (trialGraphOrbitPolynomial base corr) (Or.inl rfl)
    exact ⟨hp.1.1, hp.2.2.1⟩
  · intro η a y hy H hH
    have hHp : H ∈ Icc 0 b := ⟨hH.1.le, hH.2⟩
    have hp := hm (η, a) (0, y) hy H hHp (trialGraphOrbitPolynomial base corr) (Or.inl rfl)
    have hsm := hm (η, a) (0, y) hy H hHp (trialSmoothedGraph base corr) (Or.inr ⟨hH.1, rfl⟩)
    exact ⟨hsm.1.1, hsm.2.2.2.and hp.2.2.2⟩
  · intro η a θ x hx H hH F hF
    have hp := hm (η, a) (0, x) (hball x hx) H hH F hF
    have hd : DifferentiableAt ℝ (fun u : ℝ × G => F u.1 u.2) (H, L (η, (a, x))) := by
      rcases hF with rfl | ⟨hH₀, rfl⟩
      · exact (contDiff_trialGraphOrbitPolynomial (hb.of_le (by norm_num : (1 : ℕ∞ω) ≤ 1101))
          (fun i hi => (hc i hi).of_le (by norm_num))).differentiable (by simp) _
      · exact ((contDiffOn_trialSmoothedGraph base corr hb.continuous
          (fun i hi => (hc i hi).continuous)).contDiffAt
          ((isOpen_Ioi.prod isOpen_univ).mem_nhds (show (H, L (η, (a, x))) ∈ Ioi (0 : ℝ) ×ˢ univ
            from ⟨hH₀, mem_univ _⟩))).differentiableAt (by simp)
    obtain ⟨hsl, hrad⟩ := graphTrialAnchoredGraph_margins_eq_centered rate L F δ H a θ η x hd
    rw [hsl, hrad]
    exact ⟨hp.1, hp.2.1⟩

end IndependentMargins

end NLW
