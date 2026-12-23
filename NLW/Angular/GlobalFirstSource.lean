module

public import NLW.Angular.FirstHeatSource
public import NLW.Angular.PatchDerivative

import NLW.Angular.TransportDecay
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The first heat source for a family of packet charts -/

public section

open Finset Function Metric Set
open scoped ContDiff

namespace NLW

variable {N Λ n : ℕ} {J D r : ℝ} {p : Fin n → UnitSphere}
  {S : Fin n → Finset UnitSphere} {lam : Fin n → ℝ × ℝ → ℝ}

/-- The single ambient source obtained by summing the tapered sources at
the outer centers of the packet geometry. Its restriction is the spherical source. -/
@[expose] noncomputable def globalFirstHeatSource (N Λ : ℕ) {n : ℕ}
    (p : Fin n → UnitSphere) (lam : Fin n → ℝ × ℝ → ℝ)
    {J D : ℝ} (hJ : 1 ≤ J) (hD : 1 ≤ D) (t : ℝ) (x : Space) : ℝ :=
  ∑ i, firstHeatSource N Λ (lam i) (p i) hJ hD t x

/-- Smooth plane envelopes give a jointly smooth global source. -/
theorem contDiff_globalFirstHeatSource (hlam : ∀ i, ContDiff ℝ ∞ (lam i))
    (hJ : 1 ≤ J) (hD : 1 ≤ D) :
    ContDiff ℝ ∞ (uncurry (globalFirstHeatSource N Λ p lam hJ hD)) :=
  contDiff_sum_spacetime fun i _ => contDiff_firstHeatSource (hlam i) (p i) hJ hD

private theorem first_source_supports_disjoint (hgeom : AngularPacketGeometry (D / J) r p S)
    (hJ : 1 ≤ J) (hD : 1 ≤ D) :
    (↑(univ : Finset (Fin n)) : Set (Fin n)).Pairwise (fun i k =>
      Disjoint (closedBall (p i : Space) (4 * D / J)) (closedBall (p k : Space) (4 * D / J))) := by
  intro i _ k _ hik
  apply closedBall_disjoint_closedBall
  change _ < dist (p i) (p k)
  have hδ := div_pos (zero_lt_one.trans_le hD) (zero_lt_one.trans_le hJ)
  rw [mul_div_assoc]
  linarith only [hδ, hgeom.outer_separated hik]

/-- On a closed inner chord ball, the global source equals the chart source
at every time. -/
theorem globalFirstHeatSource_eq_on_core (hgeom : AngularPacketGeometry (D / J) r p S)
    (hJ : 1 ≤ J) (hD : 1 ≤ D) (i : Fin n) (t : ℝ) {x : Space}
    (hx : dist x (p i : Space) ≤ 3 * D / J) :
    globalFirstHeatSource N Λ p lam hJ hD t x = firstHeatSource N Λ (lam i) (p i) hJ hD t x := by
  unfold globalFirstHeatSource
  apply Fintype.sum_eq_single i
  intro k hki
  apply firstHeatSource_eq_zero
  have hi : x ∈ closedBall (p i : Space) (4 * D / J) :=
    mem_closedBall.mpr (hx.trans (first_heat_radii_lt hJ hD).le)
  exact le_of_not_ge fun hk => Set.disjoint_left.mp
    (first_source_supports_disjoint hgeom hJ hD (mem_univ i) (mem_univ k) hki.symm)
      hi (mem_closedBall.mpr hk)

/-- On a common closed initial slab the global source equals one quarter of
the derivative of the time-squared angular mean of the squared incident wave
throughout each inner core, for every fixed radial phase. -/
theorem exists_globalFirstHeatSource_eq_incident_mean_common_slab
    (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) :
    ∃ a : ℝ, 0 ≤ a ∧ a < 1 ∧
      ∀ {J D r : ℝ} {n : ℕ} {p : Fin n → UnitSphere} {S : Fin n → Finset UnitSphere},
        AngularPacketGeometry (D / J) r p S → ∀ (hJ : 1 ≤ J) (hD : 1 ≤ D)
          {lam : Fin n → ℝ × ℝ → ℝ}, (∀ i, ContDiff ℝ ∞ (lam i)) →
          (∀ i y, lam i y ∈ Icc (0 : ℝ) 1) →
          ∀ (i : Fin n) (t : ℝ), a ≤ t → ∀ (x : Space), dist x (p i : Space) ≤ 3 * D / J →
          ∀ phase : ℝ, globalFirstHeatSource N Λ p lam hJ hD t x =
            (1 / 4) * deriv (fun u : ℝ => u ^ 2 * angularMean
              (fun θ => qIn N Λ (lam i) u (frameProjection (p i) (J • x)) θ phase ^ 2)) t := by
  obtain ⟨a, ha, ha₁, heq⟩ := exists_firstHeatSource_eq_incident_mean_common_slab hN hΛ
  refine ⟨a, ha, ha₁, ?_⟩
  intro J D r n p S hgeom hJ hD lam hlam hrange i t ht x hx phase
  rw [globalFirstHeatSource_eq_on_core hgeom hJ hD i t hx]
  exact heq (lam i) (hlam i) (hrange i) (p i) hJ hD t ht x hx phase

private theorem iteratedDerivWithin_eq_mixedScaledSphereWord {f : ℝ → Space → ℝ}
    (hf : ContDiff ℝ ∞ (uncurry f)) (J : ℝ) (w : List (Fin 3 × Fin 3)) (m : ℕ)
    {a t : ℝ} (ht : a ≤ t) (y : UnitSphere) :
    iteratedDerivWithin m (fun u => scaledSphereWord J w (fun z => f u (z : Space)) y)
      (Ici a) t = mixedScaledSphereWord J w m f t y := by
  unfold mixedScaledSphereWord
  have heq : (fun u => scaledSphereWord J w (fun z => f u (z : Space)) y) =
      (fun u => scaledAngularWord J w (f u) (y : Space)) := by
    funext u
    have hs : ContDiff ℝ ∞ (f u) := hf.comp (contDiff_const.prodMk contDiff_id)
    exact congrFun (scaledSphereWord_restrict J w hs) y
  rw [heq]
  have htime : ContDiff ℝ ∞ (fun u => scaledAngularWord J w (f u) (y : Space)) :=
    (contDiff_uncurry_scaledAngularWord J w hf).comp
      (contDiff_id.prodMk (contDiff_const (c := (y : Space))))
  exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Ici a)
    ((htime.of_le (show (m : ℕ∞ω) ≤ ∞ by simp)).contDiffAt) ht

private theorem norm_iteratedFDeriv_affine_le {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : F → ℝ} (hg : ContDiff ℝ ∞ g) (L : E →L[ℝ] F) (c : F) (n : ℕ) (p : E) :
    ‖iteratedFDeriv ℝ n (fun q => g (L q + c)) p‖ ≤
      ‖iteratedFDeriv ℝ n g (L p + c)‖ * ‖L‖ ^ n := by
  have hc : ContDiff ℝ ∞ (fun q => g (q + c)) :=
    hg.comp (contDiff_id.add contDiff_const)
  rw [show (fun q => g (L q + c)) = (fun q => g (q + c)) ∘ L from rfl,
    L.iteratedFDeriv_comp_right hc p (by simp),
    iteratedFDeriv_comp_add_right]
  simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
    (iteratedFDeriv ℝ n g (L p + c)).norm_compContinuousLinearMap_le (fun _ => L)

private theorem norm_iteratedFDeriv_mul_le_bounds {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {g h : E → ℝ}
    (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) {x : E} {n N : ℕ} {A B : ℝ} (hn : n ≤ N)
    (hA : ∀ j ≤ N, ‖iteratedFDeriv ℝ j g x‖ ≤ A)
    (hB : ∀ j ≤ N, ‖iteratedFDeriv ℝ j h x‖ ≤ B) :
    ‖iteratedFDeriv ℝ n (fun p => g p * h p) x‖ ≤
      (2 : ℝ) ^ N * (A * B) := by
  have hA₀ := (norm_nonneg _).trans (hA 0 (Nat.zero_le N))
  have hB₀ := (norm_nonneg _).trans (hB 0 (Nat.zero_le N))
  have hchoose : (∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ)) = (2 : ℝ) ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  refine (norm_iteratedFDeriv_mul_le hg hh x (by simp)).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) hn) (mul_nonneg hA₀ hB₀)))
  rw [← hchoose, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro j hj
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (hA j ((Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans hn))
      (hB (n - j) ((Nat.sub_le ..).trans hn)) (norm_nonneg _) hA₀) (Nat.cast_nonneg _)

private theorem norm_iteratedFDeriv_exp (n : ℕ) (t : ℝ) :
    ‖iteratedFDeriv ℝ n Real.exp t‖ = Real.exp t := by
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have h := congr_fun (iteratedDeriv_exp_const_mul n (1 : ℝ)) t
  simp only [one_mul, one_pow] at h
  rw [h, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]

private noncomputable def incidentModeEnergy (a : ℝ × ℝ → ℝ) (v : ℝ × ℝ) (b : ℝ)
    (p : ℝ × (ℝ × ℝ)) : ℝ :=
  (p.1 * p.1) * ((a (p.2 - (p.1 - 1) • v) * a (p.2 - (p.1 - 1) • v)) *
    Real.exp (-2 * b * (p.1 - 1)))

private theorem contDiff_incidentModeEnergy {a : ℝ × ℝ → ℝ} (ha : ContDiff ℝ ∞ a)
    (v : ℝ × ℝ) (b : ℝ) : ContDiff ℝ ∞ (incidentModeEnergy a v b) := by
  unfold incidentModeEnergy
  have hshift : ContDiff ℝ ∞ (fun p : ℝ × (ℝ × ℝ) => p.2 - (p.1 - 1) • v) :=
    contDiff_snd.sub ((contDiff_fst.sub contDiff_const).smul contDiff_const)
  have hA := ha.comp hshift
  exact (contDiff_fst.mul contDiff_fst).mul
    ((hA.mul hA).mul ((contDiff_const.mul (contDiff_fst.sub contDiff_const)).exp))

private theorem exists_bound_incidentModeEnergy_uniform
    (v : ℝ × ℝ) {b : ℝ} (hb : 0 < b) (n k : ℕ) {M : ℝ} (hM₀ : 0 ≤ M) :
    ∃ C ≥ 0, ∀ {a : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ a →
      (∀ j ≤ n, ∀ y, ‖iteratedFDeriv ℝ j a y‖ ≤ M) →
      ∀ p : ℝ × (ℝ × ℝ), 0 ≤ p.1 →
        (1 + p.1) ^ k * ‖iteratedFDeriv ℝ n (incidentModeEnergy a v b) p‖ ≤ C := by
  let T := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)
  let L := ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ) - T.smulRight v
  let S : ℝ × (ℝ × ℝ) →L[ℝ] ℝ := (-2 * b) • T
  let P := (2 : ℝ) ^ n
  let U := M * (1 + ‖L‖) ^ n
  let V := (1 + ‖S‖) ^ n
  let K := P * (P * (P * (P * (U * U) * V)))
  obtain ⟨W, hW, hdec⟩ := exists_nonneg_exp_neg_half_mul_add_pow_le
    (mul_pos (by norm_num : (0 : ℝ) < 4) hb) (k + 2)
  refine ⟨K * Real.exp (2 * b) * W, by dsimp [K, U, P, V]; positivity, ?_⟩
  intro a ha hM p hp
  let A := fun p => a (L p + v)
  let E := fun p => Real.exp (S p + 2 * b)
  have hA : ContDiff ℝ ∞ A := ha.comp (L.contDiff.add contDiff_const)
  have hE : ContDiff ℝ ∞ E := (S.contDiff.add contDiff_const).exp
  have hS (p : ℝ × (ℝ × ℝ)) : S p + 2 * b = -2 * b * (p.1 - 1) := by
    change (-2 * b) * p.1 + 2 * b = _
    ring
  have hMode : incidentModeEnergy a v b = fun p => (T p * T p) * ((A p * A p) * E p) := by
    funext p
    have hL : L p + v = p.2 - (p.1 - 1) • v := by
      change p.2 - p.1 • v + v = _
      rw [sub_smul, one_smul, sub_sub_eq_add_sub, sub_add_eq_add_sub]
    simp only [incidentModeEnergy, A, E, hL, hS]
    rfl
  have hTnorm : ‖T‖ ≤ 1 := by
    refine T.opNorm_le_bound zero_le_one fun q => ?_
    change ‖q.1‖ ≤ 1 * max ‖q.1‖ ‖q.2‖
    rw [one_mul]
    exact le_max_left _ _
  have hT' (j : ℕ) (_ : j ≤ n) : ‖iteratedFDeriv ℝ j (fun q => T q) p‖ ≤ 1 + p.1 := by
    have h := norm_iteratedFDeriv_affine_le
      (g := id) contDiff_id T 0 j p
    simp only [id_eq, add_zero, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDeriv_id] at h
    refine h.trans ?_
    cases j with
    | zero => simp [T, Real.norm_eq_abs, abs_of_nonneg hp]
    | succ j =>
      cases j with
      | zero =>
        simpa using hTnorm.trans (le_add_of_nonneg_right hp)
      | succ j => simpa using (show 0 ≤ 1 + p.1 by positivity)
  have hA' (j : ℕ) (hj : j ≤ n) : ‖iteratedFDeriv ℝ j A p‖ ≤ U := by
    refine (norm_iteratedFDeriv_affine_le ha L v j p).trans ?_
    refine mul_le_mul (hM j hj _) ?_ (pow_nonneg (norm_nonneg _) _) hM₀
    exact (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) j).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) hj)
  have hE' (j : ℕ) (hj : j ≤ n) : ‖iteratedFDeriv ℝ j E p‖ ≤
      V * Real.exp (-2 * b * (p.1 - 1)) := by
    refine (norm_iteratedFDeriv_affine_le Real.contDiff_exp S (2 * b) j p).trans ?_
    rw [norm_iteratedFDeriv_exp, mul_comm (Real.exp _)]
    rw [hS]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) j).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) hj))
      (Real.exp_pos _).le
  have hfT : ContDiff ℝ ∞ (fun q => T q) := T.contDiff
  have hTT (j) (hj : j ≤ n) := norm_iteratedFDeriv_mul_le_bounds hfT hfT hj hT' hT'
  have hAA (j) (hj : j ≤ n) := norm_iteratedFDeriv_mul_le_bounds hA hA hj hA' hA'
  have hAAE (j) (hj : j ≤ n) :=
    norm_iteratedFDeriv_mul_le_bounds (hA.mul hA) hE hj hAA hE'
  have hbound : ‖iteratedFDeriv ℝ n (incidentModeEnergy a v b) p‖ ≤
      K * ((1 + p.1) ^ 2 * Real.exp (-2 * b * (p.1 - 1))) := by
    rw [hMode]
    refine (norm_iteratedFDeriv_mul_le_bounds (hfT.mul hfT) ((hA.mul hA).mul hE)
      (le_refl n) hTT hAAE).trans_eq ?_
    dsimp only [K, P]
    ring
  calc
    _ ≤ (1 + p.1) ^ k * (K * ((1 + p.1) ^ 2 * Real.exp (-2 * b * (p.1 - 1)))) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = (K * Real.exp (2 * b)) *
        (Real.exp (-(4 * b / 2) * p.1) * (1 + p.1) ^ (k + 2)) := by
      rw [show -2 * b * (p.1 - 1) = 2 * b + (-(4 * b / 2) * p.1) by ring,
        Real.exp_add, pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hdec le_rfl hp) (by dsimp [K, U, P, V]; positivity)

private theorem exists_bound_iteratedFDeriv_slowIncidentSource_uniform
    {ι : Type*} (s : Finset ι) (v : ι → ℝ × ℝ) (b : ι → ℝ)
    (hb : ∀ i ∈ s, 0 < b i) (n k : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C ≥ 0, ∀ {a : ι → ℝ × ℝ → ℝ}, (∀ i ∈ s, ContDiff ℝ ∞ (a i)) →
      (∀ i ∈ s, ∀ j ≤ n + 1, ∀ y, ‖iteratedFDeriv ℝ j (a i) y‖ ≤ M) →
      ∀ p : ℝ × (ℝ × ℝ), 0 ≤ p.1 →
        (1 + p.1) ^ k *
          ‖iteratedFDeriv ℝ n (fun q : ℝ × (ℝ × ℝ) =>
            slowIncidentSource s a v b q.1 q.2) p‖ ≤ C := by
  classical
  choose C hC₀ hC using fun i hi =>
    exists_bound_incidentModeEnergy_uniform (v i) (hb i hi) (n + 1) k hM
  refine ⟨∑ i ∈ s.attach, C i i.property, Finset.sum_nonneg (fun i _ => hC₀ i i.property), ?_⟩
  intro a ha hjet p hp
  let G := fun p => ∑ i ∈ s, incidentModeEnergy (a i) (v i) (b i) p
  have hmode (i : ι) (hi : i ∈ s) := contDiff_incidentModeEnergy (ha i hi) (v i) (b i)
  have hG : ContDiff ℝ ∞ G := ContDiff.sum hmode
  let u : ℝ × (ℝ × ℝ) := (1, 0)
  let D := fun p => fderiv ℝ G p u
  have hDG : ContDiff ℝ ∞ (fderiv ℝ G) := hG.fderiv_right (by simp)
  have hD : ContDiff ℝ ∞ D := hDG.clm_apply contDiff_const
  have hsrc : (fun q : ℝ × (ℝ × ℝ) => slowIncidentSource s a v b q.1 q.2) =
      fun q => (1 / 8 : ℝ) • D q := by
    funext p
    have hs : (fun r : ℝ => (r ^ 2 *
        (∑ i ∈ s, (a i (p.2 - (r - 1) • v i) * Real.exp (-b i * (r - 1))) ^ 2)) / 2) =
        fun r => (1 / 2) * G (r, p.2) := by
      funext r
      dsimp only [G]
      rw [Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [incidentModeEnergy, show -2 * b i * ((r, p.2).1 - 1) =
        -b i * (r - 1) + -b i * (r - 1) by dsimp; ring, Real.exp_add]
      dsimp
      ring
    have hp : HasDerivAt (fun r : ℝ => (r, p.2)) u p.1 :=
      (hasDerivAt_id' _).prodMk (hasDerivAt_const _ _)
    have hGp := (hG.differentiable (by simp) (p.1, p.2)).hasFDerivAt
    have hline : HasDerivAt (fun r : ℝ => G (r, p.2)) (D p) p.1 := by
      simpa only [D, Function.comp_def, Prod.eta] using hGp.comp_hasDerivAt p.1 hp
    rw [slowIncidentSource, hs, deriv_const_mul_field, hline.deriv, smul_eq_mul]
    ring
  have hDle : ‖iteratedFDeriv ℝ n D p‖ ≤ ‖iteratedFDeriv ℝ (n + 1) G p‖ := by
    have hu : ‖u‖ = 1 := by
      simp only [u, Prod.norm_def, norm_one, norm_zero, max_eq_left zero_le_one]
    simpa only [hu, one_mul, norm_iteratedFDeriv_fderiv] using
      norm_iteratedFDeriv_clm_apply_const (c := u) (x := p)
        hDG.contDiffAt (show (n : ℕ∞ω) ≤ ∞ by simp)
  have hsrcle : ‖iteratedFDeriv ℝ n (fun q : ℝ × (ℝ × ℝ) =>
      slowIncidentSource s a v b q.1 q.2) p‖ ≤ ‖iteratedFDeriv ℝ (n + 1) G p‖ := by
    rw [hsrc, iteratedFDeriv_const_smul_apply' (hD.of_le (by simp)).contDiffAt, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans hDle
  have hsum : ‖iteratedFDeriv ℝ (n + 1) G p‖ ≤
      ∑ i ∈ s.attach, ‖iteratedFDeriv ℝ (n + 1) (incidentModeEnergy (a i) (v i) (b i)) p‖ := by
    unfold G
    rw [iteratedFDeriv_fun_sum_apply (fun i hi => ((hmode i hi).of_le (by simp)).contDiffAt),
      Finset.sum_attach s (fun i =>
        ‖iteratedFDeriv ℝ (n + 1) (incidentModeEnergy (a i) (v i) (b i)) p‖)]
    exact norm_sum_le _ _
  calc
    _ ≤ (1 + p.1) ^ k *
        (∑ i ∈ s.attach, ‖iteratedFDeriv ℝ (n + 1) (incidentModeEnergy (a i) (v i) (b i)) p‖) :=
      mul_le_mul_of_nonneg_left (hsrcle.trans hsum) (by positivity)
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ =>
        hC i i.property (ha i i.property) (hjet i i.property) p hp

private theorem exists_projectedIncidentSource_uniform_jets
    (hN : 1 ≤ N) (hΛ : 0 < Λ) (m k j : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C ≥ 0, ∀ {lam : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ lam →
      (∀ l ≤ k + m + 1, ∀ y, ‖iteratedFDeriv ℝ l lam y‖ ≤ M) →
      ∀ (p : UnitSphere) {J t : ℝ}, 0 ≤ J → 0 ≤ t → ∀ x : Space,
        ‖iteratedFDeriv ℝ k (fun z => iteratedDeriv m
          (fun u => projectedIncidentSource N Λ lam p J u z) t) x‖ ≤
          (C * ((1 + t) ^ j)⁻¹) * J ^ k := by
  let c : ℝ := 245760 / ((Λ : ℝ) ^ 2 * (N : ℝ))
  have hb (i : AngularIndex N) (_ : i ∈ Finset.univ) : 0 < angularDamping N Λ i := by
    have hΛpos : 0 < (Λ : ℝ) := Nat.cast_pos.mpr hΛ
    linarith only [(angular_damping_bounds hN (Λ : ℝ) i).1, sq_pos_of_pos hΛpos]
  obtain ⟨C, hC, hjet⟩ := exists_bound_iteratedFDeriv_slowIncidentSource_uniform
    Finset.univ (incidentVelocity N Λ) (angularDamping N Λ) hb (k + m) j
    (M := ‖c‖ * M) (mul_nonneg (norm_nonneg _) hM)
  refine ⟨C, hC, ?_⟩
  intro lam hlam hlamjet p J t hJ ht x
  have hamp_eq : incidentAmplitude N Λ lam = fun y => c • lam y := by
    funext y
    rw [incidentAmplitude, smul_eq_mul, div_mul_eq_mul_div]
  have hamp : ContDiff ℝ ∞ (incidentAmplitude N Λ lam) := by
    rw [hamp_eq]
    exact (contDiff_const (c := c)).smul hlam
  have hampjet (l : ℕ) (hl : l ≤ k + m + 1) (y : ℝ × ℝ) :
      ‖iteratedFDeriv ℝ l (incidentAmplitude N Λ lam) y‖ ≤ ‖c‖ * M := by
    rw [hamp_eq, iteratedFDeriv_const_smul_apply' (hlam.of_le (by simp)).contDiffAt, norm_smul]
    exact mul_le_mul_of_nonneg_left (hlamjet l hl y) (norm_nonneg _)
  let g := slowIncidentSource Finset.univ (fun _ => incidentAmplitude N Λ lam)
    (incidentVelocity N Λ) (angularDamping N Λ)
  have hg : ContDiff ℝ ∞ (fun q : ℝ × (ℝ × ℝ) => g q.1 q.2) :=
    contDiff_slowIncidentSource (fun _ _ => hamp) _ _
  unfold projectedIncidentSource
  refine (norm_iteratedFDeriv_iteratedDeriv_frameProjection_le hg p hJ k m t x).trans ?_
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hJ _)
  rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos (add_pos_of_pos_of_nonneg zero_lt_one ht) _),
    mul_comm]
  exact hjet (fun _ _ => hamp) (fun _ _ => hampjet) (t, frameProjection p (J • x)) ht

/-- Mixed derivatives of the global source have rapid decay at unit time scale.
A common envelope jet bound through order `L + m + 1` suffices. The constant
is chosen before the geometry, the scales, and the family of envelopes. -/
theorem exists_bound_mixedScaledSphereWord_globalFirstHeatSource
    (hN : 1 ≤ N) (hΛ : 0 < Λ) (L m j : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C ≥ 0, ∀ {J D r : ℝ} {n : ℕ} {p : Fin n → UnitSphere} {S : Fin n → Finset UnitSphere},
      AngularPacketGeometry (D / J) r p S → ∀ (hJ : 1 ≤ J) (hD : 1 ≤ D)
        {lam : Fin n → ℝ × ℝ → ℝ}, (∀ i, ContDiff ℝ ∞ (lam i)) →
        (∀ i k, k ≤ L + m + 1 → ∀ y, ‖iteratedFDeriv ℝ k (lam i) y‖ ≤ M) →
        ∀ t ≥ 0, ∀ (w : List (Fin 3 × Fin 3)), w.length ≤ L → ∀ y : UnitSphere,
          |mixedScaledSphereWord J w m (globalFirstHeatSource N Λ p lam hJ hD) t y| ≤
            C * ((1 + t) ^ j)⁻¹ := by
  choose A hA hjet using fun k => exists_projectedIncidentSource_uniform_jets hN hΛ m k j hM
  obtain ⟨B, hB, hbound⟩ := exists_bound_mixedScaledSphereWord_sum_packet_chartTaperedSource L
  let K : ℝ := 1 + ∑ k ∈ Finset.range (L + 1), A k
  have hK : 0 < K := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun k _ => hA k)
  refine ⟨B * K, mul_nonneg hB hK.le, ?_⟩
  intro J D r n p S hgeom hJ hD lam hlam henv t ht w hw y
  let W := ((1 + t) ^ j)⁻¹
  have hW : 0 < W := inv_pos.mpr (pow_pos (add_pos_of_pos_of_nonneg zero_lt_one ht) _)
  have hraw (i : Fin n) (k : ℕ) (hk : k ≤ L) (z : UnitSphere) :
      ‖iteratedFDeriv ℝ k (fun x => iteratedDeriv m
        (fun u => projectedIncidentSource N Λ (lam i) (p i) J u x) t) (z : Space)‖ ≤
        (K * W) * J ^ k := by
    have hAK : A k ≤ K :=
      (Finset.single_le_sum (fun l _ => hA l) (Finset.mem_range_succ_iff.mpr hk)).trans
        (le_add_of_nonneg_left zero_le_one)
    refine (hjet k (hlam i) (fun l hl => henv i l (hl.trans (by omega)))
      (p i) (zero_le_one.trans hJ) ht (z : Space)).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAK hW.le)
      (pow_nonneg (zero_le_one.trans hJ) _)
  rw [mul_assoc]
  exact hbound hgeom hJ hD (first_heat_inner_pos hJ hD) (first_heat_radii_lt hJ hD)
    (fun i => contDiff_projectedIncidentSource (hlam i) (p i) J) m t
    (mul_pos hK hW) hraw w hw y

/-- Bounded plane-envelope jets at every order give the source-decay predicate
used by the spherical heat estimates, starting at any nonnegative time. -/
theorem hasScaledSphereSourceDecay_globalFirstHeatSource (hN : 1 ≤ N) (hΛ : 0 < Λ)
    (hgeom : AngularPacketGeometry (D / J) r p S) (hJ : 1 ≤ J) (hD : 1 ≤ D)
    (hlam : ∀ i, ContDiff ℝ ∞ (lam i))
    (hjet : ∀ L : ℕ, ∃ M ≥ 0, ∀ i k, k ≤ L → ∀ y,
      ‖iteratedFDeriv ℝ k (lam i) y‖ ≤ M) {a : ℝ} (ha : 0 ≤ a) :
    HasScaledSphereSourceDecay J a 1 (globalFirstHeatSource N Λ p lam hJ hD) := by
  intro w j
  obtain ⟨M, hM, henv⟩ := hjet (w.length + 1)
  obtain ⟨C, hC, hb⟩ := exists_bound_mixedScaledSphereWord_globalFirstHeatSource hN hΛ
    w.length 0 j hM
  refine ⟨C, hC, fun t ht y => ?_⟩
  simpa only [mixedScaledSphereWord, iteratedDeriv_zero, div_one] using
    hb hgeom hJ hD hlam (fun i k hk => henv i k (by simpa only [Nat.add_zero] using hk))
      t (ha.trans ht) w le_rfl y

/-- A single constant bounds all mixed derivatives through word length `L`
and time order `T` within the closed forward slab, including at its left
endpoint. This is the form used by the higher-time heat estimates. -/
theorem exists_bound_iteratedDerivWithin_scaledSphereWord_globalFirstHeatSource
    (hN : 1 ≤ N) (hΛ : 0 < Λ) (L T j : ℕ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C ≥ 0, ∀ {J D r : ℝ} {n : ℕ} {p : Fin n → UnitSphere} {S : Fin n → Finset UnitSphere},
      AngularPacketGeometry (D / J) r p S → ∀ (hJ : 1 ≤ J) (hD : 1 ≤ D)
        {lam : Fin n → ℝ × ℝ → ℝ}, (∀ i, ContDiff ℝ ∞ (lam i)) →
        (∀ i k, k ≤ L + T + 1 → ∀ y, ‖iteratedFDeriv ℝ k (lam i) y‖ ≤ M) →
        ∀ a ≥ 0, ∀ t ≥ a, ∀ m ≤ T, ∀ (w : List (Fin 3 × Fin 3)),
          w.length ≤ L → ∀ y : UnitSphere,
            |iteratedDerivWithin m (fun u => scaledSphereWord J w
              (fun z => globalFirstHeatSource N Λ p lam hJ hD u (z : Space)) y) (Ici a) t| ≤
                C * ((1 + t) ^ j)⁻¹ := by
  choose C hC hb using fun m =>
    exists_bound_mixedScaledSphereWord_globalFirstHeatSource hN hΛ L m j hM
  let A : ℝ := ∑ m ∈ Finset.range (T + 1), C m
  refine ⟨A, Finset.sum_nonneg (fun m _ => hC m), ?_⟩
  intro J D r n p S hgeom hJ hD lam hlam henv a ha t ht m hm w hw y
  have hf := contDiff_globalFirstHeatSource (N := N) (Λ := Λ) (p := p) hlam hJ hD
  rw [iteratedDerivWithin_eq_mixedScaledSphereWord hf J w m ht y]
  refine (hb m hgeom hJ hD hlam (fun i k hk => henv i k (hk.trans (by omega)))
    t (ha.trans ht) w hw y).trans ?_
  exact mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (fun l _ => hC l) (Finset.mem_range_succ_iff.mpr hm))
    (inv_nonneg.mpr (pow_nonneg (add_nonneg zero_le_one (ha.trans ht)) _))

end NLW
