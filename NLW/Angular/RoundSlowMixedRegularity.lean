module

public import NLW.Angular.RoundSlowGlobalCutoff
public import NLW.Angular.TracePropagation
import all NLW.Angular.RoundSlowProjectedLifespan
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Time differentiation of the classical slow comparison

The uniform Galerkin limit propagates the mixed potential derivatives.
Differentiating the scalar quotient then controls the next velocity derivative.
-/

public section

open Filter MeasureTheory Set intervalIntegral
open scoped ContDiff Topology

namespace NLW

/-- The time integral equation for the potential survives Galerkin convergence
after every retained rotation word. -/
theorem hasDerivWithinAt_roundSlow_potential_word_of_trials
    {a b J c : ℝ} {r : ℝ → ℝ} {source : ℝ → C(UnitSphere, ℝ)}
    {z : (n : ℕ) → ℝ → roundPolynomialTrial n × roundPolynomialTrial n}
    {φ : ℕ → ℕ} {W G : ℝ → C(UnitSphere, ℝ)}
    (hz : ∀ n, IsIntervalODESolution (roundSlowTrialField n J c r source) (z n) a b)
    (w : List (Fin 3 × Fin 3))
    (hw : TendstoUniformly (fun n (q : Icc a b × UnitSphere) =>
      roundPolynomialTrialWord (φ n) J w (z (φ n) q.1).1 q.2)
      (fun q => scaledSphereWord J w (W q.1) q.2) atTop)
    (hg : TendstoUniformly (fun n (q : Icc a b × UnitSphere) =>
      roundPolynomialTrialWord (φ n) J w (z (φ n) q.1).2 q.2)
      (fun q => scaledSphereWord J w (G q.1) q.2) atTop)
    {t : ℝ} (ht : t ∈ Icc a b) (x : UnitSphere) :
    HasDerivWithinAt (fun s => scaledSphereWord J w (G s) x)
      (-(1 / 2 : ℝ) * scaledSphereWord J w (W t) x) (Icc a b) t := by
  let E (n : ℕ) := (ContinuousMap.evalCLM ℝ x).comp (roundPolynomialTrialWord n J w)
  let u (n : ℕ) (s : ℝ) := E (φ n) (z (φ n) s).2
  let g (n : ℕ) (s : ℝ) := -(1 / 2 : ℝ) * E (φ n) (z (φ n) s).1
  let U (s : ℝ) := scaledSphereWord J w (G s) x
  let H (s : ℝ) := -(1 / 2 : ℝ) * scaledSphereWord J w (W s) x
  have hzc (n : ℕ) : ContinuousOn (z n) (Icc a b) :=
    HasDerivWithinAt.continuousOn (hz n)
  have hgc (n : ℕ) : ContinuousOn (g n) (Icc a b) :=
    ((E (φ n)).continuous.comp_continuousOn (hzc (φ n)).fst).const_mul _
  have hG : TendstoUniformlyOn g H atTop (Icc a b) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    have hhalf : 0 < δ / 2 := half_pos hδ
    filter_upwards [(Metric.tendstoUniformly_iff.mp hw) (δ / 2) hhalf] with n hn s hs
    have hd := hn (⟨s, hs⟩, x)
    rw [dist_comm] at hd ⊢
    change dist (E (φ n) (z (φ n) s).1) (scaledSphereWord J w (W s) x) < δ / 2 at hd
    rw [Real.dist_eq] at hd ⊢
    change |-(1 / 2 : ℝ) * E (φ n) (z (φ n) s).1 -
      (-(1 / 2 : ℝ) * scaledSphereWord J w (W s) x)| < δ
    rw [← mul_sub, abs_mul, show |-(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    linarith only [hd, hδ]
  have hU : TendstoUniformlyOn u U atTop (Icc a b) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    filter_upwards [(Metric.tendstoUniformly_iff.mp hg) δ hδ] with n hn s hs
    exact hn (⟨s, hs⟩, x)
  have hder (n : ℕ) (s : ℝ) (hs : s ∈ Icc a b) :
      HasDerivWithinAt (u n) (g n s) (Icc a b) s := by
    let L := (E (φ n)).comp (ContinuousLinearMap.snd ℝ (roundPolynomialTrial (φ n))
      (roundPolynomialTrial (φ n)))
    have hd := L.hasFDerivAt.comp_hasDerivWithinAt s (hz (φ n) s hs)
    change HasDerivWithinAt (u n) (E (φ n) ((roundSlowTrialField (φ n) J c r source s
      (z (φ n) s)).2)) (Icc a b) s at hd
    simpa only [roundSlowTrialField, map_smul, smul_eq_mul, g] using hd
  exact hasDerivWithinAt_roundSlow_momentum_limit hgc
    (hG.continuousOn (Eventually.of_forall hgc).frequently) hU hG hder ht

/-- The commuting time derivative of the physically scaled potential Laplacian
uses only rotation words of length two in the velocity. -/
theorem hasDerivWithinAt_roundSlow_potential_laplacian {I : Set ℝ}
    {J t : ℝ} {W G : ℝ → C(UnitSphere, ℝ)} {x : UnitSphere}
    (h : ∀ ij : Fin 3 × Fin 3,
      HasDerivWithinAt (fun s => scaledSphereWord J [ij, ij] (G s) x)
        (-(1 / 2 : ℝ) * scaledSphereWord J [ij, ij] (W t) x) I t) :
    HasDerivWithinAt (fun s => (J ^ 2)⁻¹ * sphereLaplacian (G s) x)
      (-(1 / 2 : ℝ) * ((J ^ 2)⁻¹ * sphereLaplacian (W t) x)) I t := by
  have he (s : ℝ) (F : ℝ → C(UnitSphere, ℝ)) :
      (J ^ 2)⁻¹ * sphereLaplacian (F s) x =
        (1 / 2 : ℝ) * ∑ ij : Fin 3 × Fin 3, scaledSphereWord J [ij, ij] (F s) x :=
    congrFun (inv_sq_mul_sphereLaplacian_eq_sum_scaledSphereWord J (F s)) x
  simp_rw [he]
  have hd := (HasDerivWithinAt.fun_sum (u := Finset.univ)
    (fun ij _ => h ij)).const_mul (1 / 2 : ℝ)
  rw [← Finset.mul_sum] at hd
  convert hd using 1
  ring

/-- The split scalar and perturbation velocity equations add to the full
quotient. This cancels the reaction term before time differentiation. -/
theorem roundSlow_velocity_rate_add {ε c₀ Γ t r w r' F : ℝ}
    (hr : r ≠ 0) (hrw : r + w ≠ 0)
    (hA : outgoingSlowA ε c₀ t r ≠ 0) (hAw : outgoingSlowA ε c₀ t (r + w) ≠ 0)
    (hd : r' = ε ^ 2 * Γ / outgoingSlowA ε c₀ t r) :
    r' + (F + r' / ((r + w) * r) * w) / outgoingSlowA ε c₀ t (r + w) =
      (F + ε ^ 2 * Γ) / outgoingSlowA ε c₀ t (r + w) := by
  have hmass : outgoingSlowA ε c₀ t (r + w) + w / ((r + w) * r) =
      outgoingSlowA ε c₀ t r := by
    unfold outgoingSlowA
    field_simp [hr, hrw]
    ring
  apply (eq_div_iff hAw).2
  rw [add_mul, div_mul_cancel₀ _ hAw]
  calc
    _ = F + r' * (outgoingSlowA ε c₀ t (r + w) + w / ((r + w) * r)) := by ring
    _ = _ := by rw [hmass, hd, div_mul_cancel₀ _ hA]

/-- A second velocity derivative follows from the full quotient and the two
potential-word time derivatives. The expression uses no derivative of the
stationary source. -/
theorem hasDerivWithinAt_roundSlow_velocity_rate {I : Set ℝ}
    {J ε c₀ t F : ℝ} {V Q : ℝ → ℝ} {W G : ℝ → C(UnitSphere, ℝ)} {x : UnitSphere}
    (ht : t ∈ I) (hV : V t ≠ 0) (hA : outgoingSlowA ε c₀ t (V t) ≠ 0)
    (hder : HasDerivWithinAt V (Q t) I t)
    (hword : ∀ ij : Fin 3 × Fin 3,
      HasDerivWithinAt (fun s => scaledSphereWord J [ij, ij] (G s) x)
        (-(1 / 2 : ℝ) * scaledSphereWord J [ij, ij] (W t) x) I t)
    (hQ : ∀ s ∈ I, Q s = (F - ((J ^ 2)⁻¹ / 2) * sphereLaplacian (G s) x) /
      outgoingSlowA ε c₀ s (V s)) :
    HasDerivWithinAt Q
      ((((J ^ 2)⁻¹ / 4) * sphereLaplacian (W t) x -
        (1 - Q t / (V t) ^ 2) * Q t) / outgoingSlowA ε c₀ t (V t)) I t := by
  have hmass : HasDerivWithinAt (fun s => outgoingSlowA ε c₀ s (V s))
      (1 - Q t / (V t) ^ 2) I t := by
    have hd := (((hder.inv hV).sub_const 1).add (hasDerivWithinAt_id t I)).sub_const (ε ^ 2 * c₀)
    convert hd using 1
    · ext s
      simp only [outgoingSlowA, one_div, Pi.add_apply, Pi.inv_apply, id]
    · ring
  have hforce : HasDerivWithinAt (fun s => F - ((J ^ 2)⁻¹ / 2) * sphereLaplacian (G s) x)
      (((J ^ 2)⁻¹ / 4) * sphereLaplacian (W t) x) I t := by
    have hd := ((hasDerivWithinAt_roundSlow_potential_laplacian hword).div_const 2).const_sub F
    convert hd using 1
    · ext s
      ring
    · ring
  have hd := hforce.div hmass hA
  have he := hd.congr_of_mem (fun s hs => hQ s hs) ht
  convert he using 1
  rw [hQ t ht]
  field_simp [hA]

/-- The second derivative has the expected inverse-square time weight. The
constant depends only on the velocity rate, the spatial word budget, and the
upper endpoint of the time interval. -/
theorem abs_roundSlow_second_velocity_rate_le
    {J ε c₀ t v q B D T : ℝ} {W : UnitSphere → ℝ} {x : UnitSphere}
    (ht : 0 < t) (htε : ε ^ 2 ≤ t) (htT : t ≤ T) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hv : 1 / 2 ≤ v) (hA : t / 2 ≤ outgoingSlowA ε c₀ t v)
    (hq : |q| ≤ D * ε ^ 2 / t)
    (hword : ∀ ij : Fin 3 × Fin 3, |scaledSphereWord J [ij, ij] W x| ≤ B * ε ^ 2) :
    |(((J ^ 2)⁻¹ / 4) * sphereLaplacian W x - (1 - q / v ^ 2) * q) /
      outgoingSlowA ε c₀ t v| ≤
      ((9 / 4) * B * T + 2 * (1 + 4 * D) * D) * ε ^ 2 / t ^ 2 := by
  have hApos := (half_pos ht).trans_le hA
  have hvsq : (1 / 4 : ℝ) ≤ v ^ 2 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hv 2
    norm_num at h ⊢
    exact h
  have hvsqpos : 0 < v ^ 2 := (by norm_num : (0 : ℝ) < 1 / 4).trans_le hvsq
  have hqD : |q| ≤ D := hq.trans ((div_le_iff₀ ht).2
    (mul_le_mul_of_nonneg_left htε hD))
  have hcoef : |1 - q / v ^ 2| ≤ 1 + 4 * D := by
    calc
      _ ≤ |(1 : ℝ)| + |q / v ^ 2| := abs_sub _ _
      _ = 1 + |q| / v ^ 2 := by rw [abs_one, abs_div, abs_of_pos hvsqpos]
      _ ≤ 1 + D / (1 / 4) := add_le_add le_rfl (div_le_div₀ hD hqD (by norm_num) hvsq)
      _ = _ := by ring
  have hlap : |((J ^ 2)⁻¹ / 4) * sphereLaplacian W x| ≤ (9 / 8) * B * ε ^ 2 := by
    have he : ((J ^ 2)⁻¹ / 4) * sphereLaplacian W x =
        (1 / 8 : ℝ) * ∑ ij : Fin 3 × Fin 3, scaledSphereWord J [ij, ij] W x := by
      calc
        _ = (1 / 4 : ℝ) * ((J ^ 2)⁻¹ * sphereLaplacian W x) := by ring
        _ = _ := by
          rw [congrFun (inv_sq_mul_sphereLaplacian_eq_sum_scaledSphereWord J W) x]
          ring
    rw [he, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8)]
    calc
      _ ≤ (1 / 8 : ℝ) * ∑ ij : Fin 3 × Fin 3, |scaledSphereWord J [ij, ij] W x| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
      _ ≤ (1 / 8 : ℝ) * ∑ _ : Fin 3 × Fin 3, B * ε ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ij _ => hword ij) (by norm_num)
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul]
        ring
  have hnum : |((J ^ 2)⁻¹ / 4) * sphereLaplacian W x - (1 - q / v ^ 2) * q| ≤
      (9 / 8) * B * ε ^ 2 + (1 + 4 * D) * (D * ε ^ 2 / t) := by
    refine (abs_sub _ _).trans (add_le_add hlap ?_)
    rw [abs_mul]
    exact mul_le_mul hcoef hq (abs_nonneg _) (by linarith only [hD])
  rw [abs_div, abs_of_pos hApos]
  calc
    _ ≤ ((9 / 8) * B * ε ^ 2 + (1 + 4 * D) * (D * ε ^ 2 / t)) / (t / 2) :=
      div_le_div₀ ((abs_nonneg _).trans hnum) hnum (half_pos ht) hA
    _ = ((9 / 4) * B * t + 2 * (1 + 4 * D) * D) * ε ^ 2 / t ^ 2 := by
      field_simp [ht.ne']
      ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left htT
        (mul_nonneg (by norm_num) hB)) le_rfl) (sq_nonneg _)) (sq_nonneg _)

/-- The actual Galerkin limits have the mixed potential estimates and the
second total-velocity estimate on each moving disk. The interval-relative
derivatives also apply when a time slice is an endpoint. -/
theorem roundSlow_mixed_potential_and_second_velocity_of_trials
    {a b J ε c₀ Γ D B : ℝ} {k : ℕ} (hk : 2 ≤ k)
    (hε : 0 < ε) (ha : ε ^ 2 ≤ a) (hB : 0 ≤ B) (hD : 0 ≤ D) (hb : b ≤ 3 / 2)
    {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r)
    {S : UnitSphere → ℝ} {source : ℝ → C(UnitSphere, ℝ)}
    {z : (n : ℕ) → ℝ → roundPolynomialTrial n × roundPolynomialTrial n}
    {φ : ℕ → ℕ} {W G : ℝ → C(UnitSphere, ℝ)}
    (p : UnitSphere) (radius : ℝ → ℝ)
    (hz : ∀ n, IsIntervalODESolution (roundSlowTrialField n J (ε ^ 2 * c₀) r source) (z n) a b)
    (hconv : ∀ w : List (Fin 3 × Fin 3), w.length ≤ k →
      TendstoUniformly (fun n (q : Icc a b × UnitSphere) =>
        roundPolynomialTrialWord (φ n) J w (z (φ n) q.1).1 q.2)
        (fun q => scaledSphereWord J w (W q.1) q.2) atTop ∧
      TendstoUniformly (fun n (q : Icc a b × UnitSphere) =>
        roundPolynomialTrialWord (φ n) J w (z (φ n) q.1).2 q.2)
        (fun q => scaledSphereWord J w (G q.1) q.2) atTop)
    (hwords : ∀ w : List (Fin 3 × Fin 3), w.length ≤ k → ∀ t ∈ Icc a b, ∀ x : UnitSphere,
      |scaledSphereWord J w (W t) x| ≤ B * ε ^ 2)
    (href : ∀ t ∈ Icc a b, 0 < r t ∧ 0 < outgoingSlowA ε c₀ t (r t) ∧
      deriv r t = ε ^ 2 * Γ / outgoingSlowA ε c₀ t (r t))
    (hclass : ∀ t ∈ Icc a b, ∀ x ∈ physicalRoundDisk p J (radius t),
      1 / 2 ≤ r t + W t x ∧ t / 2 ≤ outgoingSlowA ε c₀ t (r t + W t x) ∧
      let q := (S x - ((J ^ 2)⁻¹ / 2) * sphereLaplacian (G t) x +
        deriv r t / ((r t + W t x) * r t) * W t x) /
        outgoingSlowA ε c₀ t (r t + W t x)
      HasDerivWithinAt (fun s => W s x) q
        {s ∈ Icc a b | x ∈ physicalRoundDisk p J (radius s)} t ∧
      |deriv r t + q| ≤ D * ε ^ 2 / t) :
    (∀ w : List (Fin 3 × Fin 3), w.length ≤ k → ∀ t ∈ Icc a b, ∀ x : UnitSphere,
      HasDerivWithinAt (fun s => scaledSphereWord J w (G s) x)
        (-(1 / 2 : ℝ) * scaledSphereWord J w (W t) x) (Icc a b) t ∧
      |-(1 / 2 : ℝ) * scaledSphereWord J w (W t) x| ≤ B / 2 * ε ^ 2) ∧
    ∀ t ∈ Icc a b, ∀ x ∈ physicalRoundDisk p J (radius t),
      let V (s : ℝ) := r s + W s x
      let A (s : ℝ) := outgoingSlowA ε c₀ s (V s)
      let Q (s : ℝ) := (S x + ε ^ 2 * Γ - ((J ^ 2)⁻¹ / 2) * sphereLaplacian (G s) x) / A s
      let Q₂ := (((J ^ 2)⁻¹ / 4) * sphereLaplacian (W t) x -
        (1 - Q t / (V t) ^ 2) * Q t) / A t
      let I := {s ∈ Icc a b | x ∈ physicalRoundDisk p J (radius s)}
      HasDerivWithinAt V (Q t) I t ∧ HasDerivWithinAt Q Q₂ I t ∧
        |Q₂| ≤ ((9 / 4) * B * (3 / 2) + 2 * (1 + 4 * D) * D) * ε ^ 2 / t ^ 2 := by
  have htime (w : List (Fin 3 × Fin 3)) (hw : w.length ≤ k)
      (t : ℝ) (ht : t ∈ Icc a b) (x : UnitSphere) :=
    hasDerivWithinAt_roundSlow_potential_word_of_trials hz w (hconv w hw).1 (hconv w hw).2 ht x
  refine ⟨fun w hw t ht x => ⟨htime w hw t ht x, ?_⟩, ?_⟩
  · rw [abs_mul, show |-(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    exact (mul_le_mul_of_nonneg_left (hwords w hw t ht x) (by norm_num)).trans_eq (by ring)
  intro t ht x hx V A Q Q₂ I
  have hI (s : ℝ) (hs : s ∈ I) : s ∈ Icc a b ∧ x ∈ physicalRoundDisk p J (radius s) := hs
  have htε : ε ^ 2 ≤ t := ha.trans ht.1
  have htpos : 0 < t := (sq_pos_of_pos hε).trans_le htε
  obtain ⟨hV, hA, _, _⟩ := hclass t ht x hx
  have hVne : V t ≠ 0 := ne_of_gt ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hV)
  have hAne : A t ≠ 0 := ne_of_gt ((half_pos htpos).trans_le hA)
  have hder (s : ℝ) (hs : s ∈ I) :
      HasDerivWithinAt V (Q s) I s ∧ |Q s| ≤ D * ε ^ 2 / s := by
    obtain ⟨hR, hRmass, hRef⟩ := href s (hI s hs).1
    obtain ⟨hVs, hAs, hds, hbs⟩ := hclass s (hI s hs).1 x (hI s hs).2
    have hspos : 0 < s := (sq_pos_of_pos hε).trans_le (ha.trans (hI s hs).1.1)
    have heq := roundSlow_velocity_rate_add hR.ne'
      (ne_of_gt ((by norm_num : (0 : ℝ) < 1 / 2).trans_le hVs)) hRmass.ne'
      (ne_of_gt ((half_pos hspos).trans_le hAs)) hRef
      (F := S x - ((J ^ 2)⁻¹ / 2) * sphereLaplacian (G s) x)
    have hd := (hr.differentiable (by simp) s).hasDerivAt.hasDerivWithinAt.add hds
    rw [heq] at hd hbs
    have hEq : Q s = ((S x - ((J ^ 2)⁻¹ / 2) * sphereLaplacian (G s) x) + ε ^ 2 * Γ) /
        outgoingSlowA ε c₀ s (r s + W s x) := by
      dsimp only [Q, A, V]
      congr 1
      ring
    rw [hEq]
    exact ⟨hd, hbs⟩
  have hmem : t ∈ I := ⟨ht, hx⟩
  refine ⟨(hder t hmem).1, ?_, ?_⟩
  · exact hasDerivWithinAt_roundSlow_velocity_rate hmem hVne hAne (hder t hmem).1
      (fun ij => (htime [ij, ij] hk t ht x).mono (fun s hs => (hI s hs).1)) (fun _ _ => rfl)
  · exact abs_roundSlow_second_velocity_rate_le htpos htε (ht.2.trans hb) hB hD hV hA
      (hder t hmem).2 (fun ij => hwords [ij, ij] hk t ht x)

/-- The collar data produce an actual slow solution with all retained
potential word derivatives and a bounded second time derivative of velocity.
Disks are parametrized by physical arc radius. -/
theorem eventually_exists_roundSlow_second_velocity_of_local_data
    {m : ℕ} (hm : 8 ≤ m) {R₀ Γ c₀ M Rcap : ℝ}
    (hR₀ : 1 ≤ R₀) (hΓ : 0 < Γ) (hM : 0 ≤ M) (hcap₀ : 0 ≤ Rcap)
    (hlarge : 8 * (|c₀| + Γ * (1 + Real.log R₀)) + 12 * Γ < R₀)
    (hmass : 4 * (4 * (|c₀| + Γ * (1 + Real.log R₀)) + 6 * Γ) *
      (1 + Real.log R₀) ≤ R₀) :
    ∃ C₂ > (0 : ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {J b : ℝ}, 4 ≤ J →
      Rcap + 2 ≤ J / 2 → (Real.pi / 2) ^ 3 / 24 * (Rcap + 1) ^ 3 ≤ J ^ 2 / 2 →
      ∀ (p : UnitSphere) (radius : ℝ → ℝ) {U : Set Space}, IsOpen U →
      (∀ y : UnitSphere, J * sphericalArc y p < Rcap + 2 → (y : Space) ∈ U) →
      ∀ (Ri Gi : Space → ℝ) (Astar : ℝ), ContDiffOn ℝ ∞ Ri U → ContDiffOn ℝ ∞ Gi U →
      let a := ε ^ 2 * R₀
      let Rstar := outgoingSlowTrace ε Γ c₀ R₀
      let S := fun x : UnitSphere =>
        -(J ^ 2)⁻¹ * sphericalLaplaceAt Gi (x : Space) / 2 - Astar * ε ^ 2
      a < b → b ≤ 3 / 2 →
      (∀ t ∈ Icc a b, 0 ≤ radius t ∧ radius t ≤ Rcap) →
      (∀ (x : UnitSphere) (w : List (Fin 3 × Fin 3)), J * sphericalArc x p < Rcap + 2 →
        w.length ≤ m →
        |scaledAngularWord J w (fun y => Ri y - Rstar) (x : Space)| ≤
          M * ε ^ (2 + 1 / 256 : ℝ) ∧
        |scaledAngularWord J w (fun y =>
          -(J ^ 2)⁻¹ * sphericalLaplaceAt Gi y / 2 - Astar * ε ^ 2) (x : Space)| ≤
          M * ε ^ (2 + 1 / 256 : ℝ)) →
      ∃ (r : ℝ → ℝ) (W G : ℝ → C(UnitSphere, ℝ)),
        ContDiff ℝ ∞ r ∧ r a = Rstar ∧ G a = 0 ∧
        EqOn (fun x => r a + W a x) (fun x : UnitSphere => Ri x)
          {x | J * sphericalArc x p < radius a} ∧
        (∀ w : List (Fin 3 × Fin 3), w.length ≤ m - 3 → ∀ t ∈ Icc a b, ∀ x : UnitSphere,
          HasDerivWithinAt (fun s => scaledSphereWord J w (G s) x)
            (-(1 / 2 : ℝ) * scaledSphereWord J w (W t) x) (Icc a b) t ∧
          |-(1 / 2 : ℝ) * scaledSphereWord J w (W t) x| ≤ 134 * ε ^ (2 + (1 / 256 : ℝ) / 2)) ∧
        ∀ t ∈ Icc a b, ∀ x : UnitSphere, J * sphericalArc x p < radius t →
          let V (s : ℝ) := r s + W s x
          let A (s : ℝ) := outgoingSlowA ε c₀ s (V s)
          let Q (s : ℝ) := (S x + ε ^ 2 * Γ - ((J ^ 2)⁻¹ / 2) * sphereLaplacian (G s) x) / A s
          let Q₂ := (((J ^ 2)⁻¹ / 4) * sphereLaplacian (W t) x -
            (1 - Q t / (V t) ^ 2) * Q t) / A t
          let I := {s ∈ Icc a b | J * sphericalArc x p < radius s}
          let P (s : ℝ) := Gi x - (∫ u in a..s, r u) / 2 + G s x
          HasDerivWithinAt V (Q t) I t ∧ HasDerivWithinAt Q Q₂ I t ∧
          |Q₂| ≤ C₂ * ε ^ 2 / t ^ 2 ∧
          HasDerivWithinAt P (-(1 / 2 : ℝ) * V t) I t ∧
          HasDerivWithinAt (fun s => -(1 / 2 : ℝ) * V s) (-(1 / 2 : ℝ) * Q t) I t ∧
          HasDerivWithinAt (fun s => -(1 / 2 : ℝ) * Q s) (-(1 / 2 : ℝ) * Q₂) I t := by
  let B := |c₀| + Γ * (1 + Real.log R₀)
  let K := 4 * B + 6 * Γ
  let D := 9 * Γ / 4
  have hB : 0 ≤ B := add_nonneg (abs_nonneg _)
    (mul_nonneg hΓ.le (by linarith only [Real.log_nonneg hR₀]))
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  obtain ⟨N, hN, hcut⟩ := exists_round_slow_data_cutoff Rcap hcap₀ m
  obtain ⟨C, hC, hsolve⟩ := eventually_exists_roundSlow_classical_on_disks
    hm hR₀ (by norm_num : (0 : ℝ) < 1 / 256) hK (show 0 ≤ 2 * Γ by positivity)
    (mul_nonneg hN hM)
  refine ⟨(9 / 4) * 268 * (3 / 2) + 2 * (1 + 4 * D) * D, by positivity, ?_⟩
  let ν : ℝ := (1 / 256 : ℝ) / 2
  have hν : 0 < ν := by norm_num [ν]
  have htend : Tendsto (fun ε : ℝ => ε ^ ν) (𝓝[>] 0) (𝓝 0) := by
    have h : Tendsto (fun ε : ℝ => ε ^ ν) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ ν)) :=
      (Real.continuousAt_rpow_const 0 ν (Or.inr hν.le)).continuousWithinAt (s := Ioi 0)
    rwa [Real.zero_rpow hν.ne'] at h
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ^ ν < Γ / (4 * C) :=
    htend.eventually (gt_mem_nhds (div_pos hΓ (by positivity)))
  filter_upwards [eventually_mem_nhdsWithin, hsolve, hsmall,
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with ε hε hsolve hsmall hε₁
  intro J b hJ harea hscale p radius U hU hUcollar Ri Gi Astar hRi hGi a Rstar S hab hb hrad hdata
  have hεpos : 0 < ε := hε
  have hJpos : 0 < J := by linarith only [hJ]
  have haε : ε ^ 2 ≤ a := le_mul_of_one_le_right (sq_nonneg _) hR₀
  have ha : 0 < a := (sq_pos_of_pos hεpos).trans_le haε
  obtain ⟨f, S₀, _, hf, hS₀, _, _, heq, hnorm⟩ :=
    hcut (by linarith only [hJ]) hεpos hM harea hscale p hU hUcollar Ri Gi Rstar Astar hRi hGi hdata
  obtain ⟨r, hr, hra, href⟩ := exists_contDiff_outgoing_slow_reference hεpos hΓ hR₀ hb hab hlarge
  have href' (t : ℝ) (ht : t ∈ Icc a b) :
      3 / 4 ≤ r t ∧ |deriv r t| ≤ (2 * Γ) * ε ^ 2 / t ∧
        |outgoingSlowA ε c₀ t (r t) - t| ≤ K * ε ^ 2 * (1 + Real.log R₀ + Real.log (t / a)) := by
    obtain ⟨hlo, _, hdlo, hdhi, hlog⟩ := href t ht
    have htpos := ha.trans_le ht.1
    have hratio : 1 ≤ t / a := (le_div_iff₀ ha).2 (by simpa only [one_mul] using ht.1)
    have hL := Real.log_nonneg hratio
    have hL₀ := Real.log_nonneg hR₀
    have hderivpos : 0 ≤ deriv r t := (div_nonneg (by positivity) (by positivity)).trans hdlo
    refine ⟨hlo, by rwa [abs_of_nonneg hderivpos], ?_⟩
    calc
      _ ≤ ε ^ 2 * (4 * B + 6 * Γ * Real.log (t / a)) :=
        (le_add_of_nonneg_left (abs_nonneg (r t - 1))).trans hlog
      _ ≤ ε ^ 2 * (K * (1 + Real.log R₀ + Real.log (t / a))) := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        calc
          _ ≤ K + K * Real.log (t / a) :=
            add_le_add (le_add_of_nonneg_right (by positivity))
              (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hL)
          _ = K * (1 + Real.log (t / a)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith only [hL₀]) hK
      _ = _ := by ring
  have hquarter (t : ℝ) (ht : t ∈ Icc a b) :=
    outgoingSlow_reference_quarter_of_log_bound hεpos hR₀ hK hmass ht.1 (href' t ht).2.2
  let ρ (t : ℝ) := J * Real.sin (radius t / J)
  have hcap (t : ℝ) (ht : t ∈ Icc a b) :
      physicalRoundDisk p J (ρ t) = {x | J * sphericalArc x p < radius t} := by
    have hθ : 0 ≤ radius t / J := div_nonneg (hrad t ht).1 hJpos.le
    have hle : radius t / J ≤ 1 / 2 := (div_le_iff₀ hJpos).2 (by
      linarith only [harea, (hrad t ht).2])
    rw [physicalRoundDisk_eq_arcBall hJpos hθ (hle.trans_lt (by
      linarith only [Real.one_le_pi_div_two])) p]
    ext x
    change sphericalArc x p < radius t / J ↔ J * sphericalArc x p < radius t
    rw [lt_div_iff₀ hJpos, mul_comm J]
  obtain ⟨z, φ, W, G, _, hz, hconv, hinit, hG, hclass, hwords, _⟩ :=
    hsolve hJ hf hS₀ r hr hab hb href' hquarter
      (fun w hw => (hnorm w hw).1) (fun w hw => (hnorm w hw).2) p ρ
  have hεle : ε ≤ 1 := le_of_lt hε₁
  have hpow : ε ^ (2 + ν) ≤ ε ^ 2 := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_ge hεpos hεle (by linarith only [hν])
  have hCpow : C * ε ^ (2 + ν) ≤ Γ / 4 * ε ^ 2 := by
    have hh := (lt_div_iff₀ (show 0 < 4 * C by positivity)).1 hsmall
    have hc : C * ε ^ ν ≤ Γ / 4 := (le_div_iff₀ (by norm_num)).2
      (show C * ε ^ ν * 4 ≤ Γ from (by calc
        _ = ε ^ ν * (4 * C) := by ring
        _ ≤ Γ := hh.le))
    rw [Real.rpow_add hεpos, Real.rpow_two]
    calc
      _ = (C * ε ^ ν) * ε ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hc (sq_nonneg _)
  have hclass' (t : ℝ) (ht : t ∈ Icc a b) (x : UnitSphere)
      (hx : x ∈ physicalRoundDisk p J (ρ t)) :
      1 / 2 ≤ r t + W t x ∧ t / 2 ≤ outgoingSlowA ε c₀ t (r t + W t x) ∧
      let q := (S x - ((J ^ 2)⁻¹ / 2) * sphereLaplacian (G t) x +
        deriv r t / ((r t + W t x) * r t) * W t x) /
        outgoingSlowA ε c₀ t (r t + W t x)
      HasDerivWithinAt (fun s => W s x) q
        {s ∈ Icc a b | x ∈ physicalRoundDisk p J (ρ s)} t ∧
      |deriv r t + q| ≤ D * ε ^ 2 / t := by
    have hx' : J * sphericalArc x p < radius t := by rwa [hcap t ht] at hx
    have hS : S₀ x = S x := (heq x (hx'.le.trans (hrad t ht).2)).2
    have hh := hclass t ht x hx
    rw [hS] at hh
    obtain ⟨hV, hA, _, _, hder, hbd⟩ := hh
    refine ⟨hV, hA, hder, ?_⟩
    rw [Real.norm_eq_abs] at hbd
    calc
      _ ≤ |deriv r t| + _ := abs_add_le _ _
      _ ≤ 2 * Γ * ε ^ 2 / t + Γ / 4 * ε ^ 2 / t := add_le_add (href' t ht).2.1
        (hbd.trans
          (div_le_div_of_nonneg_right hCpow (ha.trans_le ht.1).le))
      _ = _ := by dsimp only [D]; ring
  have hh := roundSlow_mixed_potential_and_second_velocity_of_trials (k := m - 3)
    (by omega) hεpos haε (by norm_num : (0 : ℝ) ≤ 268) hD hb hr p ρ
    (fun n => (hz n).2.2.2.1) hconv
    (fun w hw t ht x => by
      rw [← Real.norm_eq_abs]
      exact ((hwords w hw t ht x).1).trans (mul_le_mul_of_nonneg_left hpow (by norm_num)))
    (fun t ht => by
      refine ⟨by linarith only [(href' t ht).1], ?_, (href t ht).2.1⟩
      have hh := (abs_le.mp (hquarter t ht)).1
      linarith only [hh, ha.trans_le ht.1]) hclass'
  refine ⟨r, W, G, hr, hra, hG, ?_, ?_, ?_⟩
  · intro x hx
    have hat : a ∈ Icc a b := ⟨le_rfl, hab.le⟩
    have hx' : x ∈ physicalRoundDisk p J (ρ a) := by rwa [hcap a hat]
    change r a + W a x = Ri x
    rw [hra, hinit hx']
    change Rstar + f x = Ri x
    rw [(heq x ((show J * sphericalArc x p < radius a from hx).le.trans (hrad a hat).2)).1]
    ring
  · intro w hw t ht x
    refine ⟨(hh.1 w hw t ht x).1, ?_⟩
    rw [abs_mul, show |-(1 / 2 : ℝ)| = 1 / 2 by norm_num, ← Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hwords w hw t ht x).1 (by norm_num)).trans_eq (by ring)
  · intro t ht x hx
    have hx' : x ∈ physicalRoundDisk p J (ρ t) := by rwa [hcap t ht]
    have hs : {s ∈ Icc a b | x ∈ physicalRoundDisk p J (ρ s)} =
        {s ∈ Icc a b | J * sphericalArc x p < radius s} := by
      ext s
      constructor
      · rintro ⟨hst, hxs⟩
        exact ⟨hst, by rwa [hcap s hst] at hxs⟩
      · rintro ⟨hst, hxs⟩
        exact ⟨hst, by rwa [hcap s hst]⟩
    have hresult := hh.2 t ht x hx'
    dsimp only at hresult ⊢
    rw [hs] at hresult
    refine ⟨hresult.1, hresult.2.1, hresult.2.2, ?_, hresult.1.const_mul _,
      hresult.2.1.const_mul _⟩
    have hP := integral_hasDerivAt_right (hr.continuous.intervalIntegrable a t)
      hr.continuous.stronglyMeasurable.stronglyMeasurableAtFilter
      (hr.continuous.continuousAt : ContinuousAt r t)
    have hsub : {s ∈ Icc a b | J * sphericalArc x p < radius s} ⊆ Icc a b :=
      fun _ hs => hs.1
    have hG' := ((hh.1 [] (Nat.zero_le _) t ht x).1).mono hsub
    have hP' := ((hP.div_const 2).const_sub (Gi x)).hasDerivWithinAt.add hG'
    convert hP' using 1
    · ext s
      rfl
    · change -(1 / 2 : ℝ) * (r t + W t x) = -(r t / 2) + -(1 / 2 : ℝ) * W t x
      ring

end NLW
