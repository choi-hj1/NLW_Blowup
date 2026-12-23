module

public import NLW.Angular.LineWithinRapid
public import NLW.Angular.ProfileSeminorm

import NLW.Angular.CircleDecay
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Pointwise weighted Fourier estimates for periodic line waves

The frequency sum at a fixed slow point costs two angle derivatives. Bounds over a
single angle period suffice, including at the boundary of the slow domain.
-/

public section

open Set ContinuousMultilinearMap
open scoped ContDiff BigOperators

namespace NLW

/-- The angle derivative of an evaluated slow within jet of a periodic wave. -/
@[expose] noncomputable def lineMixedJet {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (a : ℝ) (g : ProfilePoint × ℝ → G) (n m : ℕ) (z : ProfilePoint)
    (v : Fin n → ProfilePoint) : ℝ → G :=
  iteratedDeriv m (fun t ↦ iteratedFDerivWithin ℝ n (fun y ↦ g (y, t)) (profileDomain a) z v)

/-- The summation constant for the loss of two angle derivatives along one line. -/
@[expose] noncomputable def lineFourierSummationConstant : ℝ :=
  ∑' k : ℤ, ((1 + |(k : ℝ)|) ^ (2 : ℕ))⁻¹

private theorem summable_line_fourier_kernel :
    Summable (fun k : ℤ ↦ ((1 + |(k : ℝ)|) ^ (2 : ℕ))⁻¹) := by
  have hs := Real.summable_abs_int_rpow (by norm_num : 1 < (2 : ℝ))
  apply hs.of_norm_bounded_eventually
  filter_upwards [Filter.eventually_cofinite_ne (0 : ℤ)] with k _
  rw [Real.rpow_neg (abs_nonneg _), Real.rpow_two, Real.norm_of_nonneg (by positivity)]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (abs_nonneg _) (by linarith) _)

private theorem line_slow_jet_eq_joint {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {a : ℝ} {g : ProfilePoint × ℝ → G}
    (hg : ContDiffOn ℝ ∞ g (profileDomain a ×ˢ univ))
    (n : ℕ) {z : ProfilePoint} (hz : z ∈ profileDomain a) (v : Fin n → ProfilePoint) :
    lineMixedJet a g n 0 z v = fun t ↦
      iteratedFDerivWithin ℝ n g (profileDomain a ×ˢ univ) (z, t) (fun i ↦ (v i, 0)) := by
  let D := profileDomain a ×ˢ (univ : Set ℝ)
  let w : Fin n → ProfilePoint × ℝ := fun i ↦ (v i, 0)
  have hD : UniqueDiffOn ℝ D := (uniqueDiffOn_profile_domain a).prod uniqueDiffOn_univ
  have hslice (t : ℝ) : lineMixedJet a g n 0 z v t =
      iteratedFDerivWithin ℝ n g D (z, t) w := by
    let A : ProfilePoint →ᴬ[ℝ] ProfilePoint × ℝ :=
      { toFun := fun y ↦ (y, t)
        linear := LinearMap.inl ℝ ProfilePoint ℝ
        map_vadd' _ _ := by simp
        cont := continuous_id.prodMk continuous_const }
    have hTaylor := ((hg.ftaylorSeriesWithin hD).comp_continuousAffineMap A).mono
      (show profileDomain a ⊆ A ⁻¹' D from fun y hy ↦ ⟨hy, mem_univ t⟩)
    unfold lineMixedJet
    rw [iteratedDeriv_zero]
    exact (congrArg (fun B : ProfilePoint [×n]→L[ℝ] G ↦ B v)
      (hTaylor.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := n) (by simp)
        (uniqueDiffOn_profile_domain a) hz)).symm
  exact funext hslice

private theorem contDiff_line_slow_jet {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {a : ℝ} {g : ProfilePoint × ℝ → G}
    (hg : ContDiffOn ℝ ∞ g (profileDomain a ×ˢ univ))
    (n : ℕ) {z : ProfilePoint} (hz : z ∈ profileDomain a) (v : Fin n → ProfilePoint) :
    ContDiff ℝ ∞ (lineMixedJet a g n 0 z v) := by
  let D := profileDomain a ×ˢ (univ : Set ℝ)
  let w : Fin n → ProfilePoint × ℝ := fun i ↦ (v i, 0)
  have hD : UniqueDiffOn ℝ D := (uniqueDiffOn_profile_domain a).prod uniqueDiffOn_univ
  rw [line_slow_jet_eq_joint hg n hz v]
  rw [← contDiffOn_univ]
  have hjet : ContDiffOn ℝ ∞ (iteratedFDerivWithin ℝ n g D) D := fun p hp ↦
    (hg p hp).iteratedFDerivWithin_right hD (by simp) hp
  exact (ContinuousMultilinearMap.apply ℝ _ G w).contDiff.comp_contDiffOn
    (hjet.comp (contDiff_prodMk_right z).contDiffOn (fun t _ ↦ ⟨hz, mem_univ t⟩))

/-- A mixed evaluated jet is bounded by the joint within jet of the same total
order. This transfers one-period joint bounds to the mixed Fourier estimates. -/
theorem norm_lineMixedJet_le_joint {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {a : ℝ} {g : ProfilePoint × ℝ → G}
    (hg : ContDiffOn ℝ ∞ g (profileDomain a ×ˢ univ)) (n m : ℕ)
    {z : ProfilePoint} (hz : z ∈ profileDomain a) (v : Fin n → ProfilePoint) (t : ℝ) :
    ‖lineMixedJet a g n m z v t‖ ≤
      ‖iteratedFDerivWithin ℝ (n + m) g (profileDomain a ×ˢ univ) (z, t)‖ * ∏ i, ‖v i‖ := by
  let D := profileDomain a ×ˢ (univ : Set ℝ)
  have hD : UniqueDiffOn ℝ D := (uniqueDiffOn_profile_domain a).prod uniqueDiffOn_univ
  have hargs : ∃ w : Fin (n + m) → ProfilePoint × ℝ,
      (∏ i, ‖w i‖) = (∏ i, ‖v i‖) ∧
      lineMixedJet a g n m z v = fun s ↦ iteratedFDerivWithin ℝ (n + m) g D (z, s) w := by
    induction m with
    | zero =>
      exact ⟨fun i ↦ (v i, 0), by simp, line_slow_jet_eq_joint hg n hz v⟩
    | succ m ih =>
      obtain ⟨w, hw, hjet⟩ := ih
      refine ⟨Fin.cons (0, 1) w, ?_, ?_⟩
      · change (∏ i : Fin ((n + m) + 1),
          ‖(Fin.cons ((0, 1) : ProfilePoint × ℝ) w : Fin ((n + m) + 1) → _) i‖) = _
        rw [Fin.prod_univ_succ]
        simp [hw]
      · rw [show lineMixedJet a g n (m + 1) z v = deriv (lineMixedJet a g n m z v) from
          iteratedDeriv_succ, hjet]
        funext s
        have hd := hg.differentiableOn_iteratedFDerivWithin (m := n + m)
          (by exact_mod_cast (ENat.natCast_lt_top (n + m))) hD (z, s) ⟨hz, mem_univ _⟩
        have hcomp := (hd.hasFDerivWithinAt.continuousMultilinear_apply_const w).comp s
          (hasFDerivAt_prodMk_right z s).hasFDerivWithinAt
          (show MapsTo (fun u : ℝ ↦ (z, u)) univ D from fun u _ ↦ ⟨hz, mem_univ u⟩)
        rw [show deriv (fun u ↦ iteratedFDerivWithin ℝ (n + m) g D (z, u) w) s = _ from
          hcomp.hasFDerivAt_of_univ.hasDerivAt.deriv]
        change _ = iteratedFDerivWithin ℝ ((n + m) + 1) g D (z, s) (Fin.cons (0, 1) w)
        rw [iteratedFDerivWithin_succ_apply_left]
        rfl
  obtain ⟨w, hw, hjet⟩ := hargs
  rw [hjet, ← hw]
  exact (iteratedFDerivWithin ℝ (n + m) g D (z, t)).le_opNorm w

private theorem periodic_line_slow_jet {a T : ℝ} {g : ProfilePoint × ℝ → ℂ}
    (hper : ∀ y ∈ profileDomain a, Function.Periodic (fun t ↦ g (y, t)) T)
    (n : ℕ) {z : ProfilePoint} (hz : z ∈ profileDomain a) (v : Fin n → ProfilePoint) :
    Function.Periodic (lineMixedJet a g n 0 z v) T := by
  intro t
  unfold lineMixedJet
  rw [iteratedDeriv_zero]
  exact congrArg (fun A : ProfilePoint [×n]→L[ℝ] ℂ ↦ A v)
    (iteratedFDerivWithin_congr (fun y hy ↦ hper y hy t) hz n)

/-- At a fixed slow point, mixed angle orders zero and `j + 2` control the
absolute Fourier sum with `j` lattice weights. The positive weight and the bounds
can depend on the slow point and on external parameters. -/
theorem profileJetSeminorm_line_wave_le_of_mixed_bounds
    {a : ℝ} {p : WaveLattice} (hp : p.1 ≠ 0)
    {g : ProfilePoint × ℝ → ℂ} (hg : ContDiffOn ℝ ∞ g (profileDomain a ×ˢ univ))
    (hper : ∀ y ∈ profileDomain a, Function.Periodic (fun t ↦ g (y, t)) (2 * Real.pi))
    (n j : ℕ) {z : ProfilePoint} (hz : z ∈ profileDomain a)
    {W B₀ Bₘ : ℝ} (hW : 0 < W) (hB₀ : 0 ≤ B₀)
    (h₀ : ∀ t ∈ Icc 0 (2 * Real.pi), ∀ v : Fin n → ProfilePoint,
      W * ‖lineMixedJet a g n 0 z v t‖ ≤ B₀ * ∏ i, ‖v i‖)
    (hₘ : ∀ t ∈ Icc 0 (2 * Real.pi), ∀ v : Fin n → ProfilePoint,
      W * ‖lineMixedJet a g n (j + 2) z v t‖ ≤ Bₘ * ∏ i, ‖v i‖) :
    let f := fun y ↦ lineWaveCoefficients p (fun t ↦ g (y, t))
    Summable (fun q ↦ latticeWeight q ^ j *
      ‖iteratedFDerivWithin ℝ n (fun y ↦ f y q) (profileDomain a) z‖) ∧
    W * profileJetSeminorm a f n j z ≤
      latticeWeight p ^ j * max B₀ (2 ^ (j + 2) * Bₘ) * lineFourierSummationConstant := by
  let C := max B₀ (2 ^ (j + 2) * Bₘ)
  let F : WaveLattice → ℝ := fun q ↦ latticeWeight q ^ j *
    ‖iteratedFDerivWithin ℝ n (fun y ↦ lineWaveCoefficients p (fun t ↦ g (y, t)) q)
      (profileDomain a) z‖
  have hC : 0 ≤ C := hB₀.trans (le_max_left _ _)
  have hpw : 0 ≤ latticeWeight p := zero_le_one.trans (one_le_lattice_weight p)
  have hpoint (k : ℤ) : W * F (k • p) ≤
      (latticeWeight p ^ j * C) * ((1 + |(k : ℝ)|) ^ (2 : ℕ))⁻¹ := by
    let K := 1 + |(k : ℝ)|
    let A := iteratedFDerivWithin ℝ n
      (fun y ↦ AddCircle.fourierCoeffOn Real.two_pi_pos (fun t ↦ g (y, t)) k)
      (profileDomain a) z
    have hK : 0 < K := by dsimp [K]; positivity
    have hA : ‖A‖ ≤ C / (K ^ (j + 2) * W) := by
      apply opNorm_le_bound (div_nonneg hC (mul_nonneg (pow_nonneg hK.le _) hW.le))
      intro v
      let V := ∏ i, ‖v i‖
      have hV : 0 ≤ V := by dsimp [V]; positivity
      let H := lineMixedJet a g n 0 z v
      have hdecay := one_add_abs_pow_mul_norm_fourierCoeffOn_le Real.two_pi_pos
        (periodic_line_slow_jet hper n hz v) (j + 2)
        ((contDiff_line_slow_jet hg n hz v).of_le (by simp))
        (M₀ := B₀ * V / W) (Mₙ := Bₘ * V / W)
        (fun t ht ↦ (le_div_iff₀ hW).2 (by rw [mul_comm]; exact h₀ t ht v))
        (fun t ht ↦ (le_div_iff₀ hW).2 (by
          rw [mul_comm]
          simpa only [H, lineMixedJet, iteratedDeriv_zero] using hₘ t ht v)) k
      rw [mul_div_cancel_right₀ _ Real.pi_ne_zero] at hdecay
      have hdecay' : K ^ (j + 2) * ‖AddCircle.fourierCoeffOn Real.two_pi_pos H k‖ ≤
          C * V / W := by
        refine hdecay.trans (max_le ?_ ?_)
        · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hV) hW.le
        · rw [← mul_div_assoc, ← mul_assoc]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hV) hW.le
      have hcoeff : A v = AddCircle.fourierCoeffOn Real.two_pi_pos H k := by
        simpa only [A, H, lineMixedJet, iteratedDeriv_zero] using
          iteratedFDerivWithin_line_fourier_coeff hg n k hz v
      rw [hcoeff, div_mul_eq_mul_div]
      apply (le_div_iff₀ (mul_pos (pow_pos hK _) hW)).2
      calc
        _ = (K ^ (j + 2) * ‖AddCircle.fourierCoeffOn Real.two_pi_pos H k‖) * W := by ring
        _ ≤ C * V := (le_div_iff₀ hW).1 hdecay'
    have hw := lattice_weight_le_of_nsmul_eq_zsmul (M := 1) Nat.one_pos (one_nsmul (k • p))
    simp only [F, line_wave_coefficients_apply_zsmul hp]
    change W * (latticeWeight (k • p) ^ j * ‖A‖) ≤ _
    calc
      _ ≤ W * ((latticeWeight p * K) ^ j * ‖A‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (zero_le_one.trans (one_le_lattice_weight _)) hw _) (norm_nonneg _)) hW.le
      _ ≤ W * ((latticeWeight p * K) ^ j * (C / (K ^ (j + 2) * W))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hA
          (pow_nonneg (mul_nonneg hpw hK.le) _)) hW.le
      _ = _ := by
        change _ = _ * (K ^ (2 : ℕ))⁻¹
        rw [mul_pow, pow_add]
        field_simp [hK.ne', hW.ne']
  have he : Function.Injective (fun k : ℤ ↦ k • p) :=
    IsAddTorsionFree.zsmul_left_injective (fun h ↦ hp (congrArg Prod.fst h))
  have hsupport : Function.support F ⊆ range (fun k : ℤ ↦ k • p) := by
    intro q hq
    by_contra h
    apply hq
    have hoff : (fun y ↦ lineWaveCoefficients p (fun t ↦ g (y, t)) q) = fun _ ↦ 0 :=
      funext fun y ↦ line_embedding_apply_of_not_mem_range _ h
    simp only [F, hoff, iteratedFDerivWithin_fun_zero, norm_zero, mul_zero]
  have hmajor := summable_line_fourier_kernel.mul_left (latticeWeight p ^ j * C)
  have hnonneg (q : WaveLattice) : 0 ≤ F q :=
    mul_nonneg (pow_nonneg (zero_le_one.trans (one_le_lattice_weight q)) _) (norm_nonneg _)
  have hs := hmajor.of_nonneg_of_le (fun k ↦ mul_nonneg hW.le (hnonneg (k • p))) hpoint
  have hs' : Summable (fun k : ℤ ↦ F (k • p)) := by
    simpa only [← mul_assoc, inv_mul_cancel₀ hW.ne', one_mul] using hs.mul_left W⁻¹
  have hoff (q) (hq : q ∉ range (fun k : ℤ ↦ k • p)) : F q = 0 := by
    by_contra h
    exact hq (hsupport h)
  have hsF : Summable F := (he.summable_iff hoff).1 hs'
  refine ⟨hsF, ?_⟩
  change W * (∑' q, F q) ≤ _
  rw [← he.tsum_eq hsupport, ← hs'.tsum_mul_left]
  exact (hs.tsum_le_tsum hpoint hmajor).trans_eq
    (summable_line_fourier_kernel.tsum_mul_left _)

private theorem lineMixedJet_rescale_angle {a : ℝ} {g : ProfilePoint × ℝ → ℂ}
    (hg : ContDiffOn ℝ ∞ g (profileDomain a ×ˢ univ))
    {z : ProfilePoint} (hz : z ∈ profileDomain a)
    (n m : ℕ) (v : Fin n → ProfilePoint) (M φ t : ℝ) :
    lineMixedJet a (fun x ↦ g (x.1, M * x.2 + φ)) n m z v t =
      M ^ m • lineMixedJet a g n m z v (M * t + φ) := by
  let H := lineMixedJet a g n 0 z v
  have hH : ContDiff ℝ m (fun u ↦ H (u + φ)) :=
    ((contDiff_line_slow_jet hg n hz v).comp (contDiff_id.add contDiff_const)).of_le (by simp)
  change iteratedDeriv m (fun t ↦ H (M * t + φ)) t = _
  rw [iteratedDeriv_comp_const_smul hH M, iteratedDeriv_comp_add_const]
  rfl

private theorem periodic_lineMixedJet {a T : ℝ} {g : ProfilePoint × ℝ → ℂ}
    (hper : ∀ y ∈ profileDomain a, Function.Periodic (fun t ↦ g (y, t)) T)
    (n m : ℕ) {z : ProfilePoint} (hz : z ∈ profileDomain a) (v : Fin n → ProfilePoint) :
    Function.Periodic (lineMixedJet a g n m z v) T := by
  let H := lineMixedJet a g n 0 z v
  have hH : (fun t ↦ H (t + T)) = H := funext (periodic_line_slow_jet hper n hz v)
  intro t
  change iteratedDeriv m H (t + T) = iteratedDeriv m H t
  rw [← show iteratedDeriv m (fun t ↦ H (t + T)) t = _ from
    congrFun (iteratedDeriv_comp_add_const m H T) t, hH]

/-- Rescaling the angle to a full cover costs `M ^ (j + 2)` on the top angle
jet. The bounds are taken over one original period and are independent of the phase. -/
theorem profileJetSeminorm_rescaled_line_wave_le_of_mixed_bounds
    {a T : ℝ} {p : WaveLattice} (hp : p.1 ≠ 0) {M N : ℕ}
    (hT : 0 < T) (hcover : (M : ℝ) * (2 * Real.pi) = N • T) (φ : ℝ)
    {g : ProfilePoint × ℝ → ℂ} (hg : ContDiffOn ℝ ∞ g (profileDomain a ×ˢ univ))
    (hper : ∀ y ∈ profileDomain a, Function.Periodic (fun t ↦ g (y, t)) T)
    (n j : ℕ) {z : ProfilePoint} (hz : z ∈ profileDomain a)
    {W B₀ Bₘ : ℝ} (hW : 0 < W) (hB₀ : 0 ≤ B₀)
    (h₀ : ∀ t ∈ Icc 0 T, ∀ v : Fin n → ProfilePoint,
      W * ‖lineMixedJet a g n 0 z v t‖ ≤ B₀ * ∏ i, ‖v i‖)
    (hₘ : ∀ t ∈ Icc 0 T, ∀ v : Fin n → ProfilePoint,
      W * ‖lineMixedJet a g n (j + 2) z v t‖ ≤ Bₘ * ∏ i, ‖v i‖) :
    let f := fun y ↦ lineWaveCoefficients p (fun t ↦ g (y, (M : ℝ) * t + φ))
    Summable (fun q ↦ latticeWeight q ^ j *
      ‖iteratedFDerivWithin ℝ n (fun y ↦ f y q) (profileDomain a) z‖) ∧
    W * profileJetSeminorm a f n j z ≤
      latticeWeight p ^ j * max B₀ (2 ^ (j + 2) * ((M : ℝ) ^ (j + 2) * Bₘ)) *
        lineFourierSummationConstant := by
  have hscale : ContDiff ℝ ∞ (fun x : ProfilePoint × ℝ ↦ (x.1, (M : ℝ) * x.2 + φ)) :=
    contDiff_fst.prodMk ((contDiff_const.mul contDiff_snd).add contDiff_const)
  have hG : ContDiffOn ℝ ∞ (fun x ↦ g (x.1, (M : ℝ) * x.2 + φ))
      (profileDomain a ×ˢ univ) := hg.comp hscale.contDiffOn
    (show MapsTo (fun x : ProfilePoint × ℝ ↦ (x.1, (M : ℝ) * x.2 + φ))
      (profileDomain a ×ˢ univ) (profileDomain a ×ˢ univ) from
      fun _ hx ↦ ⟨hx.1, mem_univ _⟩)
  have hpG (y) (hy : y ∈ profileDomain a) :
      Function.Periodic (fun t ↦ g (y, (M : ℝ) * t + φ)) (2 * Real.pi) := by
    intro t
    change g (y, (M : ℝ) * (t + 2 * Real.pi) + φ) = g (y, (M : ℝ) * t + φ)
    rw [mul_add, add_right_comm ((M : ℝ) * t), hcover]
    exact (hper y hy).nsmul N _
  have hscaled (m : ℕ) (B : ℝ) (hB : ∀ t ∈ Icc 0 T, ∀ v : Fin n → ProfilePoint,
      W * ‖lineMixedJet a g n m z v t‖ ≤ B * ∏ i, ‖v i‖)
      (t : ℝ) (v : Fin n → ProfilePoint) :
      W * ‖lineMixedJet a (fun x ↦ g (x.1, (M : ℝ) * x.2 + φ)) n m z v t‖ ≤
        ((M : ℝ) ^ m * B) * ∏ i, ‖v i‖ := by
    let θ := (M : ℝ) * t + φ
    let u := toIcoMod hT 0 θ
    have hu : u ∈ Icc 0 T := Ico_subset_Icc_self (toIcoMod_mem_Ico' hT θ)
    have hshift := (periodic_lineMixedJet hper n m hz v).zsmul (toIcoDiv hT 0 θ) u
    change lineMixedJet a g n m z v (u + toIcoDiv hT 0 θ • T) = _ at hshift
    rw [show u + toIcoDiv hT 0 θ • T = θ from toIcoMod_add_toIcoDiv_zsmul hT 0 θ] at hshift
    rw [lineMixedJet_rescale_angle hg hz, show (M : ℝ) * t + φ = θ from rfl, hshift,
      norm_smul, Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _), mul_left_comm W]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hB u hu v) (pow_nonneg (Nat.cast_nonneg _) _)
  exact profileJetSeminorm_line_wave_le_of_mixed_bounds hp hG hpG n j hz hW hB₀
    (fun t _ v ↦ by simpa only [pow_zero, one_mul] using hscaled 0 B₀ h₀ t v)
    (fun t _ v ↦ hscaled (j + 2) Bₘ hₘ t v)

private theorem lineMixedJet_ofReal {a : ℝ} {g : ProfilePoint × ℝ → ℝ}
    (hg : ContDiffOn ℝ ∞ g (profileDomain a ×ˢ univ))
    {z : ProfilePoint} (hz : z ∈ profileDomain a)
    (n m : ℕ) (v : Fin n → ProfilePoint) (t : ℝ) :
    lineMixedJet a (Complex.ofReal ∘ g) n m z v t =
      Complex.ofReal (lineMixedJet a g n m z v t) := by
  let L := Complex.ofRealCLM
  let H := lineMixedJet a g n 0 z v
  have hs (u : ℝ) : ContDiffOn ℝ ∞ (fun y ↦ g (y, u)) (profileDomain a) :=
    hg.comp (contDiff_prodMk_left u).contDiffOn (fun y hy ↦ ⟨hy, mem_univ _⟩)
  have hslow : (fun u ↦ iteratedFDerivWithin ℝ n (fun y ↦ (g (y, u) : ℂ))
      (profileDomain a) z v) = L ∘ H := by
    funext u
    exact congrArg (fun A : ProfilePoint [×n]→L[ℝ] ℂ ↦ A v)
      (L.iteratedFDerivWithin_comp_left ((hs u z hz).of_le (by simp))
        (uniqueDiffOn_profile_domain a) hz le_rfl)
  unfold lineMixedJet
  simp only [Function.comp_apply]
  rw [hslow]
  change iteratedDeriv m (L ∘ H) t = L (iteratedDeriv m H t)
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv,
    L.iteratedFDeriv_comp_left ((contDiff_line_slow_jet hg n hz v).contDiffAt.of_le (by simp)) le_rfl]
  rfl

/-- The mixed-jet bound for the real wave used by `coveredLineCoefficients`.
Only the real jet bounds from one period of the original angle are required. -/
theorem profileJetSeminorm_covered_line_le_of_mixed_bounds
    {a T : ℝ} {p : WaveLattice} (hp : p.1 ≠ 0) {M N : ℕ}
    (hT : 0 < T) (hcover : (M : ℝ) * (2 * Real.pi) = N • T) (φ : ℝ)
    {g : ProfilePoint × ℝ → ℝ} (hg : ContDiffOn ℝ ∞ g (profileDomain a ×ˢ univ))
    (hper : ∀ y ∈ profileDomain a, Function.Periodic (fun t ↦ g (y, t)) T)
    (n j : ℕ) {z : ProfilePoint} (hz : z ∈ profileDomain a)
    {W B₀ Bₘ : ℝ} (hW : 0 < W) (hB₀ : 0 ≤ B₀)
    (h₀ : ∀ t ∈ Icc 0 T, ∀ v : Fin n → ProfilePoint,
      W * ‖lineMixedJet a g n 0 z v t‖ ≤ B₀ * ∏ i, ‖v i‖)
    (hₘ : ∀ t ∈ Icc 0 T, ∀ v : Fin n → ProfilePoint,
      W * ‖lineMixedJet a g n (j + 2) z v t‖ ≤ Bₘ * ∏ i, ‖v i‖) :
    let f := coveredLineCoefficients p M φ (fun x ↦ g ((x.1, x.2.1), x.2.2))
    Summable (fun q ↦ latticeWeight q ^ j *
      ‖iteratedFDerivWithin ℝ n (fun y ↦ f y q) (profileDomain a) z‖) ∧
    W * profileJetSeminorm a f n j z ≤
      latticeWeight p ^ j * max B₀ (2 ^ (j + 2) * ((M : ℝ) ^ (j + 2) * Bₘ)) *
        lineFourierSummationConstant := by
  exact profileJetSeminorm_rescaled_line_wave_le_of_mixed_bounds hp hT hcover φ
    (g := Complex.ofReal ∘ g) (Complex.ofRealCLM.contDiff.comp_contDiffOn hg)
    (fun y hy t ↦ congrArg Complex.ofReal (hper y hy t)) n j hz hW hB₀
    (fun t ht v ↦ by rw [lineMixedJet_ofReal hg hz, Complex.norm_real]; exact h₀ t ht v)
    (fun t ht v ↦ by rw [lineMixedJet_ofReal hg hz, Complex.norm_real]; exact hₘ t ht v)

end NLW
