module

public import NLW.Angular.InwardSlowVelocityJets
public import NLW.Angular.InwardVelocityMargin
import NLW.Angular.InwardAnnulusHeatDefect
import NLW.Angular.MixedLaplacian
import NLW.Radial.Center
import all NLW.Angular.InwardSpherePatch
import all NLW.Angular.InwardRadialTaper
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Tactic.Positivity

/-! # Evaluated slow remainder on the closed inward slab

The exterior heat equations cancel the retained logarithm coefficients.
The geometric tail, radial replacement, and radial taper yield a uniform
bound after arbitrarily many fixed mixed derivatives.
-/

public section

open Set Filter Polynomial
open scoped ContDiff Topology

namespace NLW

noncomputable section

private abbrev slowSlab (a : ℝ) : Set (ℝ × Space) := Ici a ×ˢ univ

private theorem uniqueDiffOn_slowSlab (a : ℝ) : UniqueDiffOn ℝ (slowSlab a) :=
  (uniqueDiffOn_Ici a).prod uniqueDiffOn_univ

private theorem slow_slice {a : ℝ} {G : ℝ × Space → ℝ}
    (hG : ContDiffOn ℝ ∞ G (slowSlab a)) (y : Space) :
    ContDiffOn ℝ ∞ (fun t ↦ G (t, y)) (Ici a) :=
  hG.comp (contDiff_id.prodMk contDiff_const).contDiffOn (fun _ ht ↦ ⟨ht, mem_univ _⟩)

private theorem contDiffOn_slow_radial {a : ℝ} {G : ℝ × Space → ℝ}
    (hG : ContDiffOn ℝ ∞ G (slowSlab a)) :
    ContDiffOn ℝ ∞ (inwardGraphRadial a G) (slowSlab a) :=
  contDiffOn_const.mul
    ((hG.fderivWithin (uniqueDiffOn_slowSlab a) (m := ∞) (by simp)).clm_apply contDiffOn_const)

private theorem contDiffOn_slow_velocity {a : ℝ} (c : ℕ → ℝ) (ℓ : ℝ)
    (H : ℕ → InwardSmoothBackground a) (j : ℕ) :
    ContDiffOn ℝ ∞ (fun z : ℝ × Space ↦
      z.1 * inwardRealSlowVelocity a c ℓ (fun i ↦ (H i).value) j z.1 z.2) (slowSlab a) := by
  apply contDiff_fst.contDiffOn.mul
  by_cases hj : 2 ≤ j
  · let G := (H (j - 2)).value
    have hG := (H (j - 2)).smooth
    have he : EqOn (fun z : ℝ × Space ↦ radialProfileVelocity c ℓ z.1 j +
        inwardGraphRadial a G z)
        (fun z ↦ inwardRealSlowVelocity a c ℓ (fun i ↦ (H i).value) j z.1 z.2) (slowSlab a) := by
      intro z hz
      change radialProfileVelocity c ℓ z.1 j + inwardGraphRadial a G z =
        inwardRealSlowVelocity a c ℓ (fun i ↦ (H i).value) j z.1 z.2
      rw [inwardRealSlowVelocity, ite_eq_left hj]
      exact congrArg (radialProfileVelocity c ℓ z.1 j + ·)
        (inwardGraphRadial_eq_derivWithin hG hz.1 z.2)
    exact (((contDiff_radialProfileVelocity c ℓ j).comp contDiff_fst).contDiffOn.add
      (contDiffOn_slow_radial hG)).congr he.symm
  · simp only [inwardRealSlowVelocity, ite_eq_right hj, add_zero]
    exact ((contDiff_radialProfileVelocity c ℓ j).comp contDiff_fst).contDiffOn

private theorem contDiffOn_logCoeff_slow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} {V : ℕ → E → ℝ} (hV : ∀ j, ContDiffOn ℝ ∞ (V j) s) (i : ℕ) :
    ContDiffOn ℝ ∞ (fun z ↦ logCoeff (1 : ℝ) (fun j ↦ V j z) i) s := by
  have hp (l k : ℕ) :
      ContDiffOn ℝ ∞ (fun z ↦ cauchyPowCoeff (fun j ↦ V j z) l k) s := by
    induction l generalizing k with
    | zero =>
      simp only [cauchyPowCoeff_zero]
      exact contDiffOn_const
    | succ l ih =>
      simp only [cauchyPowCoeff_succ]
      exact ContDiffOn.sum fun j _ ↦ (hV j).mul (ih _)
  simp only [logCoeff, one_mul]
  exact ContDiffOn.sum fun l _ ↦ contDiffOn_const.mul (hp l i)

section AnalyticRemainder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem contDiffOn_directional {s : Set E} (hs : UniqueDiffOn ℝ s)
    {F : E → ℝ} (hF : ContDiffOn ℝ ∞ F s) (v : E) :
    ContDiffOn ℝ ∞ (fun x ↦ fderivWithin ℝ F s x v) s :=
  (hF.fderivWithin hs (m := ∞) (by simp)).clm_apply contDiffOn_const

private theorem norm_directional_sub_le {s : Set E} (hs : UniqueDiffOn ℝ s)
    {x : E} (hx : x ∈ s) {F G : E → ℝ} (hF : ContDiffOn ℝ ∞ F s)
    (hG : ContDiffOn ℝ ∞ G s) {v : E} (hv : ‖v‖ ≤ 1) (k : ℕ) :
    ‖iteratedFDerivWithin ℝ k
      ((fun z ↦ fderivWithin ℝ F s z v) - (fun z ↦ fderivWithin ℝ G s z v)) s x‖ ≤
      ‖iteratedFDerivWithin ℝ (k + 1) (F - G) s x‖ := by
  have he : EqOn ((fun z ↦ fderivWithin ℝ F s z v) - (fun z ↦ fderivWithin ℝ G s z v))
      (fun z ↦ fderivWithin ℝ (F - G) s z v) s := by
    intro z hz
    change fderivWithin ℝ F s z v - fderivWithin ℝ G s z v = fderivWithin ℝ (F - G) s z v
    rw [fderivWithin_sub (hs z hz) ((hF z hz).differentiableWithinAt (by simp))
      ((hG z hz).differentiableWithinAt (by simp))]
    rfl
  rw [iteratedFDerivWithin_congr he hx]
  exact norm_iteratedFDerivWithin_directional_le hs hx ((hF.sub hG).of_le (by simp)) hv

/-- Evaluating the differentiated logarithm after subtracting the retained
polynomial has two errors. One is controlled by the difference between the
actual and evaluated arguments. The other begins in degree `m + 1`. -/
theorem exists_bound_evaluated_slow_log_remainder (m n : ℕ) (B : ℝ) (hB : 1 ≤ B) :
    ∃ C ≥ (0 : ℝ), ∀ {s : Set E}, UniqueDiffOn ℝ s → ∀ {x : E}, x ∈ s →
      ∀ {U W : E → ℝ} {F : ℕ → E → ℝ}, ContDiffOn ℝ ∞ U s → ContDiffOn ℝ ∞ W s →
      (∀ j, ContDiffOn ℝ ∞ (F j) s) →
      (∀ z ∈ s, |U z| ≤ 1 / 2) → (∀ z ∈ s, |W z| ≤ 1 / 2) →
      ∀ {η τ ε Q : ℝ}, 0 ≤ η → 0 ≤ τ → τ ≤ 1 → 0 ≤ ε → 0 ≤ Q → ε * Q ≤ 1 →
      (∀ k ≤ n + 1, ‖iteratedFDerivWithin ℝ k U s x‖ ≤ B ∧
        ‖iteratedFDerivWithin ℝ k W s x‖ ≤ B * τ ∧
        ‖iteratedFDerivWithin ℝ k (U - W) s x‖ ≤ η) →
      (∀ j ≤ m * m, ∀ k ≤ n + 1, ‖iteratedFDerivWithin ℝ k (F j) s x‖ ≤ B * Q ^ j) →
      ∀ {v : E}, ‖v‖ ≤ 1 → ∀ k ≤ n,
        ‖iteratedFDerivWithin ℝ k (fun z ↦
          U z * fderivWithin ℝ U s z v / (1 + U z) -
            W z * fderivWithin ℝ W s z v / (1 + W z) +
          W z * (-W z) ^ (m - 1) / (1 + W z) * fderivWithin ℝ W s z v +
          fderivWithin ℝ (fun y ↦ ∑ i ∈ Finset.Ico (m + 1) (m * m + 1), ε ^ i *
            (profileLogPolynomial m (profilePolynomial (m + 1) (fun j ↦ F j y))).coeff i)
            s z v) s x‖ ≤ C * (η + τ ^ (m - 1 + 1) + (ε * Q) ^ (m + 1)) := by
  obtain ⟨C₁, hC₁, hsub⟩ := exists_bound_inwardStationaryLog_derivative_sub (E := E) n B hB
  obtain ⟨C₂, hC₂, hgeo⟩ :=
    exists_bound_inwardStationaryLog_derivative_tail (E := E) (m - 1) n B hB
  obtain ⟨C₃, hC₃, htail⟩ :=
    exists_bound_profileLogPolynomial_tail_directional (E := E) m n B (zero_le_one.trans hB)
  refine ⟨C₁ + C₂ + C₃, by positivity, ?_⟩
  intro s hs x hx U W F hU hW hF hU₀ hW₀ η τ ε Q hη hτ hτ₁ hε hQ hεQ hj hFj v hv k hk
  let du (z : E) := fderivWithin ℝ U s z v
  let dw (z : E) := fderivWithin ℝ W s z v
  let f (z : E) := U z * du z / (1 + U z) - W z * dw z / (1 + W z)
  let g (z : E) := W z * (-W z) ^ (m - 1) / (1 + W z) * dw z
  let K (z : E) := ∑ i ∈ Finset.Ico (m + 1) (m * m + 1), ε ^ i *
    (profileLogPolynomial m (profilePolynomial (m + 1) (fun j ↦ F j z))).coeff i
  let e (z : E) := fderivWithin ℝ K s z v
  have hB₀ := zero_le_one.trans hB
  have hdu : ContDiffOn ℝ ∞ du s := contDiffOn_directional hs hU v
  have hdw : ContDiffOn ℝ ∞ dw s := contDiffOn_directional hs hW v
  have hduj (i : ℕ) (hi : i ≤ n) : ‖iteratedFDerivWithin ℝ i du s x‖ ≤ B :=
    (norm_iteratedFDerivWithin_directional_le hs hx (hU.of_le (by simp)) hv).trans
      (hj (i + 1) (by omega)).1
  have hdwj (i : ℕ) (hi : i ≤ n) : ‖iteratedFDerivWithin ℝ i dw s x‖ ≤ B :=
    (norm_iteratedFDerivWithin_directional_le hs hx (hW.of_le (by simp)) hv).trans
      ((hj (i + 1) (by omega)).2.1.trans (mul_le_of_le_one_right hB₀ hτ₁))
  have hf := hsub hs hx (hU.of_le (by simp)) (hW.of_le (by simp))
    (hdu.of_le (by simp)) (hdw.of_le (by simp)) hU₀ hW₀
    (fun i hi ↦ ⟨(hj i (by omega)).1,
      (hj i (by omega)).2.1.trans (mul_le_of_le_one_right hB₀ hτ₁), hduj i hi⟩)
    hη (fun i hi ↦ ⟨(hj i (by omega)).2.2,
      (norm_directional_sub_le hs hx hU hW hv i).trans (hj (i + 1) (by omega)).2.2⟩) k hk
  have hg := hgeo hs hx (hW.of_le (by simp)) (hdw.of_le (by simp)) hW₀
    hτ hτ₁ (fun i hi ↦ (hj i (by omega)).2.1) hdwj k hk
  have he := htail hs hx (fun j ↦ (hF j).of_le (by simp)) hQ hε hεQ hFj hv k hk
  have hU₁ : ∀ z ∈ s, 1 + U z ≠ 0 := fun z hz ↦
    ne_of_gt (by have := (abs_le.mp (hU₀ z hz)).1; linarith)
  have hW₁ : ∀ z ∈ s, 1 + W z ≠ 0 := fun z hz ↦
    ne_of_gt (by have := (abs_le.mp (hW₀ z hz)).1; linarith)
  have hfS : ContDiffOn ℝ ∞ f s :=
    ((hU.mul hdu).div (contDiffOn_const.add hU) hU₁).sub
      ((hW.mul hdw).div (contDiffOn_const.add hW) hW₁)
  have hgS : ContDiffOn ℝ ∞ g s :=
    (((hW.mul (hW.neg.pow _)).div (contDiffOn_const.add hW) hW₁).mul hdw)
  have hKS : ContDiffOn ℝ ∞ K s := by
    let V (j : ℕ) : E → ℝ := if j < m + 1 then F j else fun _ ↦ 0
    have hV (j : ℕ) : ContDiffOn ℝ ∞ (V j) s := by
      by_cases h : j < m + 1
      · simpa only [V, ite_eq_left h] using hF j
      · simpa only [V, ite_eq_right h] using (contDiffOn_const (c := (0 : ℝ)))
    have hcoeff (z : E) : (profilePolynomial (m + 1) (fun j ↦ F j z)).coeff =
        fun j ↦ V j z := by
      funext j
      rw [coeff_profilePolynomial]
      by_cases hj' : j < m + 1 <;> simp only [V, hj', ite_true, ite_false]
    have hp (l i : ℕ) :
        ContDiffOn ℝ ∞ (fun z ↦ cauchyPowCoeff (fun j ↦ V j z) l i) s := by
      induction l generalizing i with
      | zero =>
        simp only [cauchyPowCoeff_zero]
        exact contDiffOn_const
      | succ l ih =>
        simp only [cauchyPowCoeff_succ]
        exact ContDiffOn.sum fun j _ ↦ (hV j).mul (ih _)
    unfold K
    simp only [profileLogPolynomial, finsetSum_coeff, coeff_C_mul, coeff_profile_pow, hcoeff]
    exact ContDiffOn.sum fun i _ ↦ contDiffOn_const.mul
      (ContDiffOn.sum fun l _ ↦ contDiffOn_const.mul (hp l i))
  have heS : ContDiffOn ℝ ∞ e s := contDiffOn_directional hs hKS v
  change ‖iteratedFDerivWithin ℝ k (fun z ↦ (f z + g z) + e z) s x‖ ≤ _
  rw [fun_iteratedFDerivWithin_add_apply (((hfS.add hgS) x hx).of_le (by simp))
    ((heS x hx).of_le (by simp)) hs hx,
    fun_iteratedFDerivWithin_add_apply ((hfS x hx).of_le (by simp))
      ((hgS x hx).of_le (by simp)) hs hx]
  exact ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add hf hg)) he)).trans (by
      have hτp := pow_nonneg hτ (m - 1 + 1)
      have hQp := pow_nonneg (mul_nonneg hε hQ) (m + 1)
      nlinarith only [mul_nonneg hC₁ hτp, mul_nonneg hC₁ hQp, mul_nonneg hC₂ hη,
        mul_nonneg hC₂ hQp, mul_nonneg hC₃ hη, mul_nonneg hC₃ hτp])

end AnalyticRemainder


private def slowNormal (J : ℝ) (u : ℝ → UnitSphere → ℝ) (z : ℝ × Space) : ℝ :=
  sphereJointNormalExtension u (z.1, J⁻¹ • z.2)

private theorem slowNormal_contDiffOn {a J : ℝ}
    {u : ℝ → UnitSphere → ℝ} {F : ℝ × Space → ℝ}
    (hF : ContDiffOn ℝ ∞ F (slowSlab a))
    (he : ∀ t ≥ a, ∀ y : UnitSphere, F (t, y) = u t y) :
    ContDiffOn ℝ ∞ (slowNormal J u) (slowSlab a) :=
  (contDiffOn_sphereJointNormalExtension hF he).comp
    (contDiff_fst.prodMk ((contDiff_const (c := J⁻¹)).smul contDiff_snd)).contDiffOn
    (fun _ hz ↦ ⟨hz.1, mem_univ _⟩)

private theorem slowNormal_eq {J : ℝ} {u : ℝ → UnitSphere → ℝ} {z : ℝ × Space}
    (hz : 3 / 4 ≤ ‖J⁻¹ • z.2‖) :
    slowNormal J u z = u z.1 (sphereNormalize (J⁻¹ • z.2)) := by
  unfold slowNormal sphereJointNormalExtension
  rw [radialCutoff_eq_zero _ _ hz, sub_zero, one_mul]

private theorem slowNormal_abs_le {J : ℝ} {u : ℝ → UnitSphere → ℝ} {z : ℝ × Space}
    {B : ℝ} (hB : ∀ y, |u z.1 y| ≤ B) : |slowNormal J u z| ≤ B := by
  unfold slowNormal sphereJointNormalExtension
  have hcut := radialCutoff_mem_Icc (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (1 : ℝ) / 2 < 3 / 4 by norm_num) (J⁻¹ • z.2)
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hcut.2)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hcut.1)).trans (hB _)

private theorem contDiffOn_half_spherical_laplace {a J : ℝ} {G : ℝ × Space → ℝ}
    (hG : ContDiffOn ℝ ∞ G (slowSlab a)) :
    ∃ F : ℝ × Space → ℝ, ContDiffOn ℝ ∞ F (slowSlab a) ∧
      ∀ t ≥ a, ∀ y : UnitSphere,
        F (t, y) = (J ^ 2)⁻¹ * sphereLaplacian (fun x ↦ G (t, (x : Space))) y / 2 := by
  choose V hV he using fun ij : Fin 3 × Fin 3 ↦ exists_ambient_scaledAngularWord hG J [ij, ij]
  refine ⟨fun z ↦ (1 / 4 : ℝ) * ∑ ij, V ij z,
    contDiffOn_const.mul (ContDiffOn.sum fun ij _ ↦ hV ij), ?_⟩
  intro t ht y
  rw [congrFun (inv_sq_mul_sphereLaplacian_eq_sum_scaledSphereWord J
    (fun x ↦ G (t, (x : Space)))) y]
  have hslice : ContDiff ℝ ∞ (fun x : Space ↦ G (t, x)) :=
    hG.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ ↦ ⟨ht, mem_univ _⟩)
  simp_rw [scaledSphereWord_restrict J _ hslice, ← he _ t ht]
  ring

private theorem radial_slowMixedJet {a J : ℝ} (f : ℝ → ℝ) (l : ℕ)
    (w : List (Fin 3 × Fin 3)) (t : ℝ) (y : UnitSphere) :
    |inwardSlowMixedJet a J l w (fun k _ ↦ f k) t y| ≤ |iteratedDerivWithin l f (Ici a) t| := by
  have hconst (b : ℝ) (v : List (Fin 3 × Fin 3)) :
      scaledSphereWord J v (fun _ ↦ b) = fun _ ↦ if v.isEmpty then b else 0 := by
    induction v with
    | nil => rfl
    | cons ij v ih =>
      funext x
      by_cases hij : ij.1 = ij.2
      · simp [scaledSphereWord, sphereAngularDerivative, hij]
      · simp [scaledSphereWord, ih, sphereAngularDerivative, hij]
  cases w <;> simp [inwardSlowMixedJet, hconst]

private theorem slowNormal_add_jet_bound (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {a J : ℝ}, 1 ≤ J →
      ∀ {u : ℝ → UnitSphere → ℝ} {F : ℝ × Space → ℝ},
      ContDiffOn ℝ ∞ F (slowSlab a) → (∀ t ≥ a, ∀ y : UnitSphere, F (t, y) = u t y) →
      ∀ {t : ℝ}, a ≤ t → ∀ (y : UnitSphere) {B : ℝ}, 0 ≤ B →
      (∀ l (w : List (Fin 3 × Fin 3)), l + w.length ≤ n →
        |inwardSlowMixedJet a J l w u t y| ≤ B) →
      ∀ k ≤ n, ‖iteratedFDerivWithin ℝ k (slowNormal J u) (slowSlab a) (t, J • (y : Space))‖ ≤
        C * B :=
  exists_bound_scaled_normalExtension_mixed_jets n


private theorem eval_retained_velocity_poly (m : ℕ) (ε : ℝ) (F : ℕ → ℝ) :
    (profilePolynomial (m + 1) F).eval ε = ∑ i ∈ Finset.range (m + 1), ε ^ i * F i := by
  simp only [profilePolynomial, Polynomial.eval_finsetSum, Polynomial.eval_monomial, mul_comm]

private theorem slow_tail_eq_taylor_sub {m : ℕ} (hm : 1 ≤ m) (ε : ℝ) (F : ℕ → ℝ) (hF₀ : F 0 = 0) :
    inwardStationaryLogTaylor (m - 1) (∑ i ∈ Finset.range (m + 1), ε ^ i * F i) -
      (∑ i ∈ Finset.range (m + 1), ε ^ i * logCoeff (1 : ℝ) F i) =
      ∑ i ∈ Finset.Ico (m + 1) (m * m + 1), ε ^ i *
        (profileLogPolynomial m (profilePolynomial (m + 1) F)).coeff i := by
  let q := profilePolynomial (m + 1) F
  let p := profileLogPolynomial m q
  have hq : q.natDegree ≤ m := by
    unfold q profilePolynomial
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦
      (Polynomial.natDegree_monomial_le _).trans (Finset.mem_range_succ_iff.mp hj)
  have hp := natDegree_inwardSlowLogPolynomial_le m q hq
  have hc (i : ℕ) (hi : i ∈ Finset.range (m + 1)) (hF₀ : F 0 = 0) :
      p.coeff i = logCoeff (1 : ℝ) F i := by
    apply coeff_profileLogPolynomial (Finset.mem_range_succ_iff.mp hi) 1 F
    · simpa only [one_mul] using hF₀
    · intro j hj
      have hi' := Finset.mem_range_succ_iff.mp hi
      rw [coeff_profilePolynomial, ite_eq_left (by omega : j < m + 1), one_mul]
  have he : inwardStationaryLogTaylor (m - 1) (∑ i ∈ Finset.range (m + 1), ε ^ i * F i) =
      p.eval ε := by
    rw [← eval_retained_velocity_poly, ← eval_profileLogPolynomial_eq_inwardStationaryLogTaylor,
      Nat.sub_add_cancel hm]
  rw [he, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp)]
  simp_rw [mul_comm (_ : ℝ) (ε ^ _)]
  rw [show (∑ i ∈ Finset.range (m + 1), ε ^ i * logCoeff (1 : ℝ) F i) =
    ∑ i ∈ Finset.range (m + 1), ε ^ i * p.coeff i from
    Finset.sum_congr rfl fun i hi ↦ congrArg (ε ^ i * ·) (hc i hi hF₀).symm]
  rw [Finset.sum_Ico_eq_sub _ (Nat.succ_le_succ (Nat.le_mul_self m))]

private theorem hasDerivAt_stationaryLog_of_ne {x : ℝ} (hx : 1 + x ≠ 0) :
    HasDerivAt inwardStationaryLog (x / (1 + x)) x := by
  have h := (hasDerivAt_id' x).sub
    ((Real.hasDerivAt_log hx).comp x ((hasDerivAt_id' x).const_add 1))
  apply h.congr_deriv
  change 1 - (1 + x)⁻¹ * 1 = x / (1 + x)
  field_simp
  ring

private theorem evaluated_log_directional_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : UniqueDiffOn ℝ s) {x : E} (hx : x ∈ s)
    {U W F Q : E → ℝ} (hU : DifferentiableWithinAt ℝ U s x)
    (hW : DifferentiableWithinAt ℝ W s x) (hF : DifferentiableWithinAt ℝ F s x)
    (hU₀ : 1 + U x ≠ 0) (hW₀ : 1 + W x ≠ 0) (m : ℕ)
    (he : EqOn Q (fun z ↦ inwardStationaryLogTaylor m (W z) - F z) s) (v : E) :
    fderivWithin ℝ (fun z ↦ inwardStationaryLog (U z) - F z) s x v =
      U x * fderivWithin ℝ U s x v / (1 + U x) -
        W x * fderivWithin ℝ W s x v / (1 + W x) +
      W x * (-W x) ^ m / (1 + W x) * fderivWithin ℝ W s x v +
      fderivWithin ℝ Q s x v := by
  have h1 := (hasDerivAt_stationaryLog_of_ne hU₀).hasFDerivAt.comp_hasFDerivWithinAt
    x hU.hasFDerivWithinAt
  have h2 := (hasDerivAt_stationaryLog_of_ne hW₀).hasFDerivAt.comp_hasFDerivWithinAt
    x hW.hasFDerivWithinAt
  have h3 := (hasDerivAt_inwardStationaryLog_sub_taylor m hW₀).hasFDerivAt.comp_hasFDerivWithinAt
    x hW.hasFDerivWithinAt
  have h4 := ((h2.sub h3).sub hF.hasFDerivWithinAt).congr
    (fun z hz ↦ (he hz).trans (congrArg (· - F z)
      (sub_sub_cancel (inwardStationaryLog (W z)) (inwardStationaryLogTaylor m (W z))).symm))
    ((he hx).trans (congrArg (· - F x)
      (sub_sub_cancel (inwardStationaryLog (W x)) (inwardStationaryLogTaylor m (W x))).symm))
  change fderivWithin ℝ (inwardStationaryLog ∘ U - F) s x v = _
  rw [(h1.sub hF.hasFDerivWithinAt).fderivWithin (hs x hx), h4.fderivWithin (hs x hx)]
  simp only [FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  ring


private theorem sum_range_shift_two {f : ℕ → ℝ} (h₀ : f 0 = 0) (h₁ : f 1 = 0) (r : ℕ) :
    (∑ i ∈ Finset.range (r + 2 + 1), f i) = ∑ j ∈ Finset.range (r + 1), f (j + 2) := by
  rw [show r + 2 + 1 = (r + 1) + 1 + 1 by omega, Finset.sum_range_succ',
    Finset.sum_range_succ', h₀, h₁]
  simp only [add_zero, Nat.add_assoc]

private theorem norm_slow_jet_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Set E} (hs : UniqueDiffOn ℝ s) {x : E} (hx : x ∈ s) {F G : E → ℝ}
    (hF : ContDiffOn ℝ ∞ F s) (hG : ContDiffOn ℝ ∞ G s)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) {n : ℕ}
    (hf : ∀ k ≤ n, ‖iteratedFDerivWithin ℝ k F s x‖ ≤ B)
    (hg : ∀ k ≤ n, ‖iteratedFDerivWithin ℝ k G s x‖ ≤ C) {k : ℕ} (hk : k ≤ n) :
    ‖iteratedFDerivWithin ℝ k (fun z ↦ F z * G z) s x‖ ≤ (2 : ℝ) ^ n * (B * C) := by
  refine (norm_iteratedFDerivWithin_mul_le hF hG hs hx (n := k) (by simp)).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * B * C := by
      apply Finset.sum_le_sum
      intro i hi
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left (hf i (by have := Finset.mem_range.mp hi; omega))
          (Nat.cast_nonneg _)
      · exact hg _ ((Nat.sub_le _ _).trans hk)
      · exact norm_nonneg _
      · exact mul_nonneg (Nat.cast_nonneg _) hB
    _ = (2 : ℝ) ^ k * (B * C) := by
      simp_rw [mul_assoc, ← Finset.sum_mul]
      congr 1
      exact_mod_cast Nat.sum_range_choose k
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (mul_nonneg hB hC)

private theorem slow_fst_jet_le {s : Set (ℝ × Space)} (hs : UniqueDiffOn ℝ s)
    {x : ℝ × Space} (hx : x ∈ s) {B : ℝ} (hB : 1 ≤ B) (hxB : |x.1| ≤ B) (k : ℕ) :
    ‖iteratedFDerivWithin ℝ k (fun z : ℝ × Space ↦ z.1) s x‖ ≤ B := by
  rw [iteratedFDerivWithin_subset (subset_univ _) hs uniqueDiffOn_univ
    (contDiff_fst.contDiffOn) hx, iteratedFDerivWithin_univ]
  cases k with
  | zero => simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hxB
  | succ k =>
    rw [← norm_iteratedFDeriv_fderiv,
      show fderiv ℝ (Prod.fst : ℝ × Space → ℝ) =
        fun _ ↦ ContinuousLinearMap.fst ℝ ℝ Space from funext fun _ ↦ fderiv_fst]
    cases k with
    | zero => rw [norm_iteratedFDeriv_zero]; exact (ContinuousLinearMap.norm_fst_le ℝ ℝ Space).trans hB
    | succ k =>
      rw [iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]
      exact zero_le_one.trans hB

private theorem small_at_zero_rpow (C : ℝ) {p b : ℝ} (hp : 0 < p) (hb : 0 < b) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, C * ε ^ p ≤ b := by
  have h := (continuous_const (y := C)).mul (Real.continuous_rpow_const hp.le)
  have ht := h.continuousAt (x := (0 : ℝ))
  change Tendsto (fun e : ℝ ↦ C * e ^ p) (𝓝 0) (𝓝 (C * (0 : ℝ) ^ p)) at ht
  rw [Real.zero_rpow hp.ne', mul_zero] at ht
  exact (ht.mono_left nhdsWithin_le_nhds).eventually (Iic_mem_nhds hb)

private theorem derivative_of_radial_slice {a b : ℝ} (hab : a < b)
    {V : ℝ × Space → ℝ} {f : ℝ → ℝ} {z : ℝ × Space} (hz : z.1 ∈ Icc a b)
    (hV : DifferentiableWithinAt ℝ V (Icc a b ×ˢ univ) z)
    (hf : DifferentiableWithinAt ℝ f (Ici a) z.1)
    (he : EqOn (fun t ↦ V (t, z.2)) f (Icc a b)) :
    fderivWithin ℝ V (Icc a b ×ˢ univ) z (1, 0) = derivWithin f (Ici a) z.1 := by
  have hline : HasDerivWithinAt (fun t : ℝ ↦ (t, z.2)) (1, 0) (Icc a b) z.1 :=
    ((hasDerivAt_id' z.1).hasDerivWithinAt).prodMk (hasDerivWithinAt_const z.1 (Icc a b) z.2)
  have hd := hV.hasFDerivWithinAt.comp_hasDerivWithinAt z.1 hline
    (fun _ ht ↦ show _ ∈ Icc a b ×ˢ univ from ⟨ht, mem_univ _⟩)
  have hu := uniqueDiffOn_Icc hab z.1 hz
  rw [← hd.derivWithin hu]
  change derivWithin (fun t ↦ V (t, z.2)) (Icc a b) z.1 = _
  rw [derivWithin_congr he (he hz)]
  exact derivWithin_subset Icc_subset_Ici_self hu hf


namespace InwardSequenceStage

variable {a aStar J D d : ℝ} {N Λ : ℕ}
variable (P : InwardPacketData N Λ aStar J D d)
variable (T : InwardSequenceStage a (fun _ : Unit ↦ P.count))

/-- The slow exterior model with radial derivatives taken on the closed slab. -/
@[expose] def exteriorSlowModelRhsWithin (c : ℕ → ℝ) (ℓ : ℝ) (r : ℕ)
    (ε K : ℝ) (Gb : ℝ → ℝ) (t : ℝ) (y : UnitSphere) : ℝ :=
  let G := inwardTaperedGraph K Gb (fun z : ℝ × Space ↦ T.sphereSlow P r ε (z.1, z.2, 0))
  let R (k : ℝ) := inwardGraphRadial a G (k, (y : Space))
  let H := T.slow ()
  (t - 1 / R t) * derivWithin R (Ici a) t + 2 * (ε ^ 2 * ℓ) +
    inwardRadialCutoff (t / K) *
      (∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) *
        (2 * derivWithin (fun s ↦ (H j).value (s, y)) (Ici a) t -
          2 * (inwardSlowHeatSource a c ℓ (fun n (w : ℝ × Space) ↦ ((H n).value w : ℂ))
            (j + 2) t y).re))

private theorem smooth_slow_tapered {Gb : ℝ → ℝ} (hGb : ContDiffOn ℝ ∞ Gb (Ici a))
    (r : ℕ) (ε K : ℝ) :
    ContDiffOn ℝ ∞
      (inwardTaperedGraph K Gb (fun z : ℝ × Space ↦ T.sphereSlow P r ε (z.1, z.2, 0)))
      (slowSlab a) :=
  contDiffOn_inwardTaperedGraph hGb ((T.contDiffOn_sphereSlow P r ε).comp
    (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
    (fun _ hz ↦ show _ ∈ Ici a ×ˢ univ from ⟨hz.1, mem_univ _⟩))

/-- The closed-slab formula agrees with the ambient model above the starting slice. -/
theorem exteriorSlowModelRhsWithin_eq_of_lt {Gb : ℝ → ℝ} (hGb : ContDiffOn ℝ ∞ Gb (Ici a))
    (c : ℕ → ℝ) (ℓ : ℝ) (r : ℕ) (ε K : ℝ) {t : ℝ} (ht : a < t) (y : UnitSphere) :
    exteriorSlowModelRhsWithin P T c ℓ r ε K Gb t y =
      exteriorSlowModelRhs P T c ℓ r ε K (ε ^ 2 * ℓ) 0 Gb t y := by
  let G := inwardTaperedGraph K Gb (fun z : ℝ × Space ↦ T.sphereSlow P r ε (z.1, z.2, 0))
  let R := phaseGraphRadial (fun z : ℝ × ℝ × Space ↦ G z.2)
  have hG : ContDiffOn ℝ ∞ G (slowSlab a) := smooth_slow_tapered P T hGb r ε K
  have hi {k : ℝ} (hk : a < k) : slowSlab a ∈ 𝓝 (k, (y : Space)) :=
    mem_of_superset (prod_mem_nhds (Ioi_mem_nhds hk) univ_mem) (fun _ hz ↦ ⟨hz.1.le, hz.2⟩)
  have he (k : ℝ) (hk : a < k) : inwardGraphRadial a G (k, (y : Space)) = R (0, k, y) := by
    unfold inwardGraphRadial R phaseGraphRadial
    change 2 * fderivWithin ℝ G (slowSlab a) (k, (y : Space)) (1, 0) =
      2 * fderiv ℝ (G ∘ (Prod.snd : ℝ × ℝ × Space → ℝ × Space))
        ((0 : ℝ), k, (y : Space)) (0, 1, 0)
    rw [fderivWithin_of_mem_nhds (hi hk),
      fderiv_comp ((0 : ℝ), k, (y : Space)) (((hG (k, (y : Space)) ⟨hk.le, mem_univ _⟩).contDiffAt (hi hk)).differentiableAt (by simp))
        differentiableAt_snd, ContinuousLinearMap.comp_apply, fderiv_snd]
    rfl
  have hR : DifferentiableAt ℝ R (0, t, (y : Space)) := by
    have hs : ContDiffAt ℝ ∞ (fun z : ℝ × ℝ × Space ↦ G z.2) (0, t, (y : Space)) :=
      ((hG (t, (y : Space)) ⟨ht.le, mem_univ _⟩).contDiffAt (hi ht)).comp (0, t, (y : Space)) contDiff_snd.contDiffAt
    exact ((contDiffAt_const.mul ((hs.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const)).differentiableAt
      (by simp) : DifferentiableAt ℝ R (0, t, (y : Space)))
  have hline : HasDerivAt (fun k : ℝ ↦ ((0 : ℝ), k, (y : Space))) (0, 1, 0) t :=
    (hasDerivAt_const t (0 : ℝ)).prodMk ((hasDerivAt_id' t).prodMk (hasDerivAt_const t (y : Space)))
  have hder : derivWithin (fun k ↦ inwardGraphRadial a G (k, (y : Space))) (Ici a) t =
      fderiv ℝ R (0, t, (y : Space)) (0, 1, 0) := by
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht)]
    have hh : (fun k ↦ inwardGraphRadial a G (k, (y : Space))) =ᶠ[𝓝 t]
        (fun k ↦ R (0, k, (y : Space))) := mem_of_superset (Ioi_mem_nhds ht) he
    rw [hh.deriv_eq]
    exact (hR.hasFDerivAt.comp_hasDerivAt t hline).deriv
  unfold exteriorSlowModelRhsWithin exteriorSlowModelRhs
  change (t - 1 / inwardGraphRadial a G (t, (y : Space))) *
    derivWithin (fun k ↦ inwardGraphRadial a G (k, (y : Space))) (Ici a) t + _ + _ =
    (t - 1 / R (0, t, y)) * fderiv ℝ R (0, t, (y : Space)) (0, 1, 0) + 0 * _ + _ + _
  rw [he t ht, hder, zero_mul, add_zero]

/-- At any radius strictly above the starting slice, the normal pullbacks of
the ambient and the closed-slab residual have identical mixed jets. -/
theorem iteratedFDerivWithin_exteriorSlowModelRhs_eq_within_of_lt
    {Gb : ℝ → ℝ} (hGb : ContDiffOn ℝ ∞ Gb (Ici a))
    (c : ℕ → ℝ) (ℓ : ℝ) (r : ℕ) (ε K : ℝ) {x : ℝ × Space}
    (hx : a < x.1) (s : Set (ℝ × Space)) (n : ℕ) :
    iteratedFDerivWithin ℝ n (fun z : ℝ × Space ↦
      exteriorSlowModelRhs P T c ℓ r ε K (ε ^ 2 * ℓ) 0 Gb
        z.1 (sphereNormalize (J⁻¹ • z.2))) s x =
    iteratedFDerivWithin ℝ n (fun z : ℝ × Space ↦
      exteriorSlowModelRhsWithin P T c ℓ r ε K Gb
        z.1 (sphereNormalize (J⁻¹ • z.2))) s x := by
  have he (z : ℝ × Space) (hz : a < z.1) :=
    (exteriorSlowModelRhsWithin_eq_of_lt P T hGb c ℓ r ε K hz
      (sphereNormalize (J⁻¹ • z.2))).symm
  have hlocal : ∀ᶠ z : ℝ × Space in 𝓝[s] x, a < z.1 :=
    nhdsWithin_le_nhds ((continuous_fst.continuousAt (x := x)).eventually (Ioi_mem_nhds hx))
  have he' : (fun z : ℝ × Space ↦ exteriorSlowModelRhs P T c ℓ r ε K (ε ^ 2 * ℓ) 0 Gb
        z.1 (sphereNormalize (J⁻¹ • z.2))) =ᶠ[𝓝[s] x]
      (fun z : ℝ × Space ↦ exteriorSlowModelRhsWithin P T c ℓ r ε K Gb
        z.1 (sphereNormalize (J⁻¹ • z.2))) := hlocal.mono he
  exact he'.iteratedFDerivWithin_eq (he x hx) n

/-- The logarithmic remainder written with the velocity on the closed slab. -/
@[expose] def exteriorSlowLogTailWithin (c : ℕ → ℝ) (ℓ : ℝ) (r : ℕ)
    (ε K : ℝ) (Gb : ℝ → ℝ) (t : ℝ) (y : UnitSphere) : ℝ :=
  let G := inwardTaperedGraph K Gb (fun z : ℝ × Space ↦ T.sphereSlow P r ε (z.1, z.2, 0))
  let R (k : ℝ) := inwardGraphRadial a G (k, (y : Space))
  let H := fun i ↦ (T.slow () i).value
  let V := fun i k ↦ inwardRealSlowVelocity a c ℓ H i k (y : Space)
  let F (k : ℝ) := ∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) *
    logCoeff k (fun i ↦ V i k) (j + 2)
  derivWithin (fun k ↦ inwardStationaryLog (k * R k - 1) - F k) (Ici a) t -
    (R t - t⁻¹ - ∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) * V (j + 2) t) +
    (inwardRadialCutoff (t / K) - 1) *
      (∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) *
        ((J ^ 2)⁻¹ * sphereLaplacian (fun x ↦ H j (t, x)) y / 2))

/-- Completed heat equations cancel the retained logarithmic terms at every
point of the closed slab, including the starting slice. -/
theorem History.exteriorSlowModelRhsWithin_eq_log_tail
    {D₁ : Unit → ℝ} {hN : 0 < N} {hΛ : 4 ≤ Λ}
    {p : Unit → ∀ k, InitialProfile a (incidentLabels hN hΛ) (P.envelope k)}
    {c : ℕ → ℝ} {ℓ : ℝ} {M : ℕ}
    {S : ℕ → InwardSequenceStage a (fun _ : Unit ↦ P.count)}
    (hist : History (fun _ : Unit ↦ P) D₁ hN hΛ p c ℓ M S)
    {r : ℕ} (hr : r ≤ M)
    (hfirst : SolvesInwardSphericalHeat J
      (inwardStepHeatSource P (incidentLabels hN hΛ) c ℓ 2 ((S r).fast ()) ((S r).slow ()))
      ((S r).slow () 0))
    (hc : c 0 = 1)
    (hrec : ∀ n : ℕ, 0 < n →
      (n : ℝ) * radialStationaryLogCoeff c n = c n - (if n = 1 then 2 else 0))
    (ε K : ℝ) {Gb : ℝ → ℝ} (hGb : ContDiffOn ℝ ∞ Gb (Ici a))
    (t : Ici a) (y : UnitSphere)
    (hy : ∀ k, 4 * D / J ≤ dist y (P.centers k)) (ht : (t : ℝ) ≠ 0)
    (hR₀ : 1 + inwardTaperedSlowArgument P (S r) r ε K Gb t y ≠ 0) :
    exteriorSlowModelRhsWithin P (S r) c ℓ r ε K Gb t y =
      exteriorSlowLogTailWithin P (S r) c ℓ r ε K Gb t y := by
  let G := inwardTaperedGraph K Gb (fun z : ℝ × Space ↦ (S r).sphereSlow P r ε (z.1, z.2, 0))
  let R (k : ℝ) := inwardGraphRadial a G (k, (y : Space))
  let H := fun j ↦ ((S r).slow () j).value
  let V := fun i k ↦ inwardRealSlowVelocity a c ℓ H i k (y : Space)
  let F (k : ℝ) := ∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) *
    logCoeff k (fun i ↦ V i k) (j + 2)
  let Δ (j : ℕ) := (J ^ 2)⁻¹ * sphereLaplacian (fun x ↦ H j (t, x)) y / 2
  let Dχ := inwardRadialCutoff ((t : ℝ) / K)
  have hG : ContDiffOn ℝ ∞ G (slowSlab a) := smooth_slow_tapered P (S r) hGb r ε K
  have hU := ((slow_slice (contDiffOn_slow_radial hG) (y : Space)).differentiableOn
    (by simp) t t.property).hasDerivWithinAt
  have hne : 1 + ((t : ℝ) * R t - 1) ≠ 0 := hR₀
  have hmul : 1 + ((t : ℝ) * R t - 1) = (t : ℝ) * R t := by ring
  have hRt : R t ≠ 0 := (mul_ne_zero_iff.mp (hmul ▸ hne)).2
  have hlog := derivWithin_inwardStationaryLog_velocity
    (uniqueDiffOn_Ici a t t.property) hU ht hRt
  have hV : ∀ i, ContDiffOn ℝ ∞ (fun k ↦ k * V i k) (Ici a) := fun i ↦
    slow_slice (contDiffOn_slow_velocity c ℓ ((S r).slow ()) i) (y : Space)
  have hcoeff (j : ℕ) : ContDiffOn ℝ ∞ (fun k ↦ logCoeff k (fun i ↦ V i k) (j + 2)) (Ici a) := by
    simpa only [logCoeff, one_mul] using contDiffOn_logCoeff_slow hV (j + 2)
  have hF : HasDerivWithinAt F (∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) *
      derivWithin (fun k ↦ logCoeff k (fun i ↦ V i k) (j + 2)) (Ici a) t) (Ici a) t :=
    HasDerivWithinAt.fun_sum fun j _ ↦
      (((hcoeff j).differentiableOn (by simp) t t.property).hasDerivWithinAt.const_mul _)
  have hlogDiff : DifferentiableWithinAt ℝ
      (fun k ↦ inwardStationaryLog (k * R k - 1)) (Ici a) (t : ℝ) := by
    have hw := (((hasDerivAt_id' (t : ℝ)).hasDerivWithinAt (s := Ici a)).mul hU).sub_const 1
    exact (hw.sub ((Real.hasDerivAt_log hne).comp_hasDerivWithinAt (t : ℝ)
      (hw.const_add 1))).differentiableWithinAt
  have hb : ∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) *
      (2 * derivWithin (fun k ↦ H j (k, (y : Space))) (Ici a) t -
        2 * (inwardSlowHeatSource a c ℓ (fun j z ↦ (H j z : ℂ)) (j + 2) t y).re) =
      ∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) * Δ j := by
    refine Finset.sum_congr rfl fun j hj ↦ congrArg (ε ^ (j + 2) * ·) ?_
    have hh := hist.exterior_slow_residual_coeff_eq_zero P hr hfirst
      (Finset.mem_range_succ_iff.mp hj) t y hy
    change (-2) * derivWithin (fun k ↦ H j (k, (y : Space))) (Ici a) t + Δ j +
      2 * (inwardSlowHeatSource a c ℓ (fun i z ↦ (H i z : ℂ))
        (j + 2) t (y : Space)).re = 0 at hh
    linarith only [hh]
  have hsub : (∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) *
      derivWithin (fun k ↦ logCoeff k (fun i ↦ V i k) (j + 2)) (Ici a) t) -
      (∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) * V (j + 2) t) +
      2 * (ε ^ 2 * ℓ) + ∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) * Δ j = 0 := by
    have hz : ∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) *
        (2 * ℓ * (if j = 0 then 1 else 0)) = 2 * (ε ^ 2 * ℓ) := by
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.zero_lt_succ r))]
      · simp only [ite_true, mul_one, Nat.zero_add]; ring
      · intro j _ hj
        rw [ite_eq_right hj, mul_zero, mul_zero]
    rw [← hz, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro j hj
    have he := hist.exterior_slow_full_log_coeff_eq_zero P hr hfirst hc hrec
      (Finset.mem_range_succ_iff.mp hj) t y hy
    change derivWithin (fun k ↦ logCoeff k (fun i ↦ V i k) (j + 2)) (Ici a) t -
      V (j + 2) t + 2 * ℓ * (if j = 0 then 1 else 0) + Δ j = 0 at he
    rw [← mul_sub, ← mul_add, ← mul_add, he, mul_zero]
  unfold exteriorSlowModelRhsWithin exteriorSlowLogTailWithin
  change ((t : ℝ) - 1 / R t) * derivWithin R (Ici a) t + 2 * (ε ^ 2 * ℓ) + Dχ * _ =
    derivWithin (fun k ↦ inwardStationaryLog (k * R k - 1) - F k) (Ici a) t -
      (R t - (t : ℝ)⁻¹ - _) + (Dχ - 1) * _
  rw [hb, hlog, derivWithin_fun_sub hlogDiff hF.differentiableWithinAt,
    hF.derivWithin (uniqueDiffOn_Ici a t t.property)]
  change derivWithin (fun k ↦ inwardStationaryLog (k * R k - 1)) (Ici a) t -
      R t + 1 / (t : ℝ) + 2 * (ε ^ 2 * ℓ) + Dχ * (∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) * Δ j) =
    derivWithin (fun k ↦ inwardStationaryLog (k * R k - 1)) (Ici a) t -
      (∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) *
        derivWithin (fun k ↦ logCoeff k (fun i ↦ V i k) (j + 2)) (Ici a) t) -
      (R t - (t : ℝ)⁻¹ - (∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) * V (j + 2) t)) +
      (Dχ - 1) * (∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) * Δ j)
  rw [one_div]
  linarith only [hsub]

/-- On the strict packet exterior, the evaluated model with within derivatives
is given by the derivative of the stationary logarithm after subtraction of
the completed coefficients, plus the linear velocity and Laplacian errors. -/
private theorem History.exteriorSlowModelRhsWithin_normal_eq
    {D₁ : Unit → ℝ} {hN : 0 < N} {hΛ : 4 ≤ Λ}
    {p : Unit → ∀ k, InitialProfile a (incidentLabels hN hΛ) (P.envelope k)}
    {c : ℕ → ℝ} {ℓ : ℝ} {M : ℕ}
    {S : ℕ → InwardSequenceStage a (fun _ : Unit ↦ P.count)}
    (hist : History (fun _ : Unit ↦ P) D₁ hN hΛ p c ℓ M S)
    {r : ℕ} (hr : r ≤ M)
    (hfirst : SolvesInwardSphericalHeat J
      (inwardStepHeatSource P (incidentLabels hN hΛ) c ℓ 2 ((S r).fast ()) ((S r).slow ()))
      ((S r).slow () 0))
    (hc : c 0 = 1)
    (hrec : ∀ n : ℕ, 0 < n →
      (n : ℝ) * radialStationaryLogCoeff c n = c n - (if n = 1 then 2 else 0))
    (ε K : ℝ) {Gb : ℝ → ℝ} (hGb : ContDiffOn ℝ ∞ Gb (Ici a))
    {b : ℝ} (hab : a < b) (ha : 0 < a) {z : ℝ × Space} (hz : z.1 ∈ Icc a b)
    (hn : 3 / 4 ≤ ‖J⁻¹ • z.2‖)
    (hy : ∀ k, 4 * D / J ≤ dist (sphereNormalize (J⁻¹ • z.2)) (P.centers k)) :
    let H := fun j ↦ ((S r).slow () j).value
    let U := slowNormal J (inwardTaperedSlowArgument P (S r) r ε K Gb)
    let F := fun i ↦ slowNormal J (fun t y ↦ t * inwardRealSlowVelocity a c ℓ H i t y)
    let W (x : ℝ × Space) := ∑ i ∈ Finset.range (r + 2 + 1), ε ^ i * F i x
    let L (x : ℝ × Space) := ∑ i ∈ Finset.range (r + 2 + 1),
      ε ^ i * logCoeff (1 : ℝ) (fun j ↦ F j x) i
    let Δ := slowNormal J (fun t y ↦ (inwardRadialCutoff (t / K) - 1) *
      (∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) *
        ((J ^ 2)⁻¹ * sphereLaplacian (fun x ↦ H j (t, x)) y / 2)))
    1 + U z ≠ 0 →
    exteriorSlowModelRhsWithin P (S r) c ℓ r ε K Gb z.1 (sphereNormalize (J⁻¹ • z.2)) =
      fderivWithin ℝ (fun x ↦ inwardStationaryLog (U x) - L x) (Icc a b ×ˢ univ) z (1, 0) -
        (U z - W z) / z.1 + Δ z := by
  intro H U F W L Δ hU₀
  let y := sphereNormalize (J⁻¹ • z.2)
  let G := inwardTaperedGraph K Gb (fun q : ℝ × Space ↦ (S r).sphereSlow P r ε (q.1, q.2, 0))
  let R (t : ℝ) := inwardGraphRadial a G (t, (y : Space))
  let V (i : ℕ) (t : ℝ) := inwardRealSlowVelocity a c ℓ H i t (y : Space)
  let L₀ (t : ℝ) := ∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) *
    logCoeff t (fun i ↦ V i t) (j + 2)
  have hG : ContDiffOn ℝ ∞ G (slowSlab a) := smooth_slow_tapered P (S r) hGb r ε K
  have hUs : ContDiffOn ℝ ∞ U (slowSlab a) :=
    slowNormal_contDiffOn (contDiff_fst.contDiffOn.mul (contDiffOn_slow_radial hG) |>.sub
      contDiffOn_const) (fun _ _ _ ↦ rfl)
  have hFs (i : ℕ) : ContDiffOn ℝ ∞ (F i) (slowSlab a) :=
    slowNormal_contDiffOn (contDiffOn_slow_velocity c ℓ ((S r).slow ()) i) (fun _ _ _ ↦ rfl)
  have hLs : ContDiffOn ℝ ∞ L (slowSlab a) :=
    ContDiffOn.sum fun _ _ ↦ contDiffOn_const.mul (contDiffOn_logCoeff_slow hFs _)
  have hUz (t : ℝ) : U (t, z.2) = t * R t - 1 := slowNormal_eq hn
  have hFz (i : ℕ) (t : ℝ) : F i (t, z.2) = t * V i t := slowNormal_eq hn
  have hLz (t : ℝ) : L (t, z.2) = L₀ t := by
    unfold L L₀
    simp_rw [hFz]
    change (∑ i ∈ Finset.range (r + 2 + 1), ε ^ i * logCoeff (1 : ℝ)
      (fun j ↦ t * V j t) i) = _
    rw [sum_range_shift_two (r := r)]
    · simp only [logCoeff, one_mul]
    · rw [logCoeff_eq_zero_of_lt_two _ _ (by decide : 0 < 2), mul_zero]
    · rw [logCoeff_eq_zero_of_lt_two _ _ (by decide : 1 < 2), mul_zero]
  have hWz : W z = ∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) * (z.1 * V (j + 2) z.1) := by
    change W (z.1, z.2) = _
    unfold W
    simp_rw [hFz]
    apply sum_range_shift_two _ _ r
    · rw [show V 0 z.1 = 0 from inwardRealSlowVelocity_eq_zero_of_lt_two _ _ _ _ (by decide : 0 < 2) _ _, mul_zero, mul_zero]
    · rw [show V 1 z.1 = 0 from inwardRealSlowVelocity_eq_zero_of_lt_two _ _ _ _ (by decide : 1 < 2) _ _, mul_zero, mul_zero]
  have heU : 1 + (z.1 * R z.1 - 1) ≠ 0 := by
    change 1 + U (z.1, z.2) ≠ 0 at hU₀
    rwa [hUz] at hU₀
  have hL₀ : ContDiffOn ℝ ∞ L₀ (Ici a) :=
    (slow_slice hLs z.2).congr fun t _ ↦ (hLz t).symm
  have hRs := slow_slice (contDiffOn_slow_radial hG) (y : Space)
  have hU' : DifferentiableWithinAt ℝ (fun t ↦ t * R t - 1) (Ici a) z.1 :=
    ((contDiffOn_id.mul hRs).sub (contDiffOn_const (c := (1 : ℝ)))).differentiableOn (by simp) z.1 hz.1
  have hD := (((hasDerivAt_stationaryLog_of_ne heU).comp_hasDerivWithinAt
    z.1 hU'.hasDerivWithinAt).sub ((hL₀.differentiableOn (by simp) z.1 hz.1).hasDerivWithinAt))
  have hsub : Icc a b ×ˢ (univ : Set Space) ⊆ slowSlab a := fun _ h ↦ ⟨h.1.1, h.2⟩
  have hz' : z ∈ slowSlab a := ⟨hz.1, mem_univ _⟩
  have hS : DifferentiableWithinAt ℝ (fun x ↦ inwardStationaryLog (U x) - L x)
      (Icc a b ×ˢ univ) z :=
    ((((hasDerivAt_stationaryLog_of_ne hU₀).hasFDerivAt.comp_hasFDerivWithinAt z
      ((hUs z hz').differentiableWithinAt (by simp)).hasFDerivWithinAt).differentiableWithinAt).sub
      ((hLs z hz').differentiableWithinAt (by simp))).mono hsub
  have hd := derivative_of_radial_slice hab hz hS hD.differentiableWithinAt
    (fun t _ ↦ by simp only [hUz, hLz, Pi.sub_apply, Function.comp_apply])
  have ht : z.1 ≠ 0 := (ha.trans_le hz.1).ne'
  have harg : 1 + inwardTaperedSlowArgument P (S r) r ε K Gb z.1 y ≠ 0 := heU
  rw [hist.exteriorSlowModelRhsWithin_eq_log_tail P hr hfirst hc hrec ε K hGb
    ⟨z.1, hz.1⟩ y hy ht harg, hd]
  change _ = _ - (U (z.1, z.2) - W z) / z.1 + Δ (z.1, z.2)
  rw [hUz, hWz]
  dsimp only [Δ]
  rw [slowNormal_eq (z := (z.1, z.2)) hn]
  let ld := derivWithin (fun k ↦ inwardStationaryLog (k * R k - 1) - L₀ k) (Ici a) z.1
  let lap := (inwardRadialCutoff (z.1 / K) - 1) *
    (∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) *
      ((J ^ 2)⁻¹ * sphereLaplacian (fun q ↦ H j (z.1, q)) y / 2))
  let retained := ∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) * V (j + 2) z.1
  change ld - (R z.1 - z.1⁻¹ - retained) + lap =
    ld - (z.1 * R z.1 - 1 -
      (∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) * (z.1 * V (j + 2) z.1))) / z.1 + lap
  have hsum : (∑ j ∈ Finset.range (r + 1), ε ^ (j + 2) * (z.1 * V (j + 2) z.1)) =
      z.1 * retained := by
    unfold retained
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]
  have he : (z.1 * R z.1 - 1 - z.1 * retained) / z.1 = R z.1 - z.1⁻¹ - retained := by
    field_simp
  rw [he]


/-- Sufficiently many completed orders make the evaluated slow residual small
in physical mixed jets. The assumptions are the weighted slow coefficient
estimates and the radial ODE along the physical family. -/
theorem exists_exteriorSlowModelRhsWithin_mixedJet_le
    {ι : Type*} {a J D ε α : ι → ℝ} {aStar d ℓ : ℝ} {N Λ m : ℕ}
    {c : ℕ → ℝ} (hc : c 0 = 1)
    (hrec : ∀ j : ℕ, 0 < j →
      (j : ℝ) * radialStationaryLogCoeff c j = c j - (if j = 1 then 2 else 0))
    (hℓ : 0 < ℓ) (hm : 1 ≤ m) (n : ℕ) (A : ℝ) (hA : A + 1 ≤ (m : ℝ))
    (P : ∀ u, InwardPacketData N Λ aStar (J u) (D u) d)
    (hN : 0 < N) (hΛ : 4 ≤ Λ)
    (p : ∀ u k, InitialProfile (a u) (incidentLabels hN hΛ) ((P u).envelope k))
    (S : ∀ u, ℕ → InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count))
    (v : ι → ℝ → ℝ)
    (ha : ∀ u, a u ∈ Icc (1 / 2 : ℝ) 1)
    (hJ : ∀ u, 1 ≤ J u) (hε : ∀ u, 0 < ε u) (hε₁ : ∀ u, ε u ≤ 1)
    (hα : ∀ u, 0 < α u) (hα₁ : ∀ u, α u < 1 / 2)
    (hround : ∀ u, |1 / α u - ε u ^ 2 * ℓ * Real.exp (1 / ε u)| ≤ 1 / 2)
    (hv : ∀ u, ContDiff ℝ ∞ (v u))
    (hode : ∀ u t, 0 < t →
      DifferentiableAt ℝ (v u) t ∧ 0 < v u t ∧ v u t < 1 - α u ∧ 0 < deriv (v u) t ∧
        ((1 - (1 + 2 * α u) * (v u t) ^ 2) / (1 - (v u t) ^ 2)) * deriv (v u) t =
          2 * (1 - α u) - 2 * v u t * (Real.cosh t / Real.sinh t))
    (hcmp : ∀ u t, 0 < t → (1 - α u) * radialReference t ≤ v u t ∧ v u t ≤ radialReference t) :
    let r := 2 * m - 2
    (∀ u, History (fun _ : Unit ↦ P u) (fun _ ↦ ε u ^ (-1 / 128 : ℝ)) hN hΛ
      (fun _ ↦ p u) c ℓ r (S u)) →
    (∀ u, SolvesInwardSphericalHeat (J u)
      (inwardStepHeatSource (P u) (incidentLabels hN hΛ) c ℓ 2 ((S u r).fast ()) ((S u r).slow ()))
      ((S u r).slow () 0)) →
    (∀ q b : ℕ, ∃ B ≥ (0 : ℝ), ∀ u j, j ≤ r → ∀ l (w : List (Fin 3 × Fin 3)),
      l + w.length ≤ q → ∀ t ≥ a u, ∀ y : UnitSphere,
        |scaledSphereWord (J u) w (fun x ↦ iteratedDerivWithin l
          (fun k ↦ ((S u r).slow () j).value (k, x)) (Ici (a u)) t) y| ≤
          B * (ε u ^ (-1 / 128 : ℝ)) ^ (8 * j + 2) /
            (1 + t / (ε u ^ (-1 / 128 : ℝ)) ^ 2) ^ b) →
    ∃ C ≥ (0 : ℝ), ∃ δ > (0 : ℝ), ∀ u, ε u < δ →
      ∀ k ≤ n, ∀ t ∈ Icc (a u) (2 * radialCut (ε u)), ∀ y : UnitSphere,
        (∀ j, 4 * D u / J u < dist y ((P u).centers j)) →
        let Gb := inwardRadialPotential (α u) (ε u ^ 2 * ℓ) (v u)
        ‖iteratedFDerivWithin ℝ k (fun z : ℝ × Space ↦
          exteriorSlowModelRhsWithin (P u) (S u r) c ℓ r (ε u) (radialCut (ε u)) Gb
            z.1 (sphereNormalize ((J u)⁻¹ • z.2)))
          (Icc (a u) (2 * radialCut (ε u)) ×ˢ univ) (t, J u • (y : Space))‖ ≤ C * ε u ^ A := by
  intro r hist hfirst hb
  have hr : 2 * m = r + 2 := by dsimp only [r]; omega
  have hapos (u : ι) : 0 < a u := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (ha u).1
  obtain ⟨C₀, hC₀, hnorm⟩ := slowNormal_add_jet_bound (n + 1)
  obtain ⟨B₀, hB₀, hb₀⟩ := hb (n + 2) 0
  have hzero (u : ι) (j : ℕ) (hj : j ≤ r) (l : ℕ) (w : List (Fin 3 × Fin 3))
      (hw : l + w.length ≤ n + 2) (t : ℝ) (ht : a u ≤ t) (y : UnitSphere) :
      |scaledSphereWord (J u) w (fun x ↦ iteratedDerivWithin l
        (fun k ↦ ((S u r).slow () j).value (k, x)) (Ici (a u)) t) y| ≤
        B₀ * (ε u ^ (-1 / 128 : ℝ)) ^ (8 * j + 2) := by
    simpa only [pow_zero, div_one] using hb₀ u j hj l w hw t ht y
  obtain ⟨Cw, hCw, hw⟩ := exists_inwardRealSlowVelocity_sum_mixedJet_bound c ℓ r (n + 1) hB₀
  obtain ⟨bu, hu⟩ := exists_eventually_inwardTaperedSlowArgument_mixedJet_bound hc hrec hℓ hr n
  obtain ⟨Bu, hBu, hbu⟩ := hb (2 * (n + 1) + 1) bu
  obtain ⟨Cu, hCu, hu⟩ := hu Bu hBu
  obtain ⟨br, Cr, hCr, htr⟩ := exists_inwardSlow_radial_taper_error_le r (n + 1) (A + 1)
  obtain ⟨Br, hBr, hbr⟩ := hb (2 * (n + 1) + 1) br
  obtain ⟨Cl, hCl, hrad⟩ := eventually_inwardRadialVelocityReplacement_le hc hrec hℓ (n + 1) m hA
  obtain ⟨bd, Cd, hCd, htd⟩ := exists_inwardSlow_radial_taper_laplacian_le r (n + 1) A
  obtain ⟨Bd, hBd, hbd⟩ := hb (2 * (n + 1 + 2) + 1) bd
  choose Cj hCj hj using fun j : Fin (r + 1) ↦
    exists_inwardRealSlowVelocity_mixedJet_bound c ℓ (j.val + 2) (n + 1) (by omega) hB₀
  have hsum : 0 ≤ ∑ j, Cj j := Finset.sum_nonneg fun j _ ↦ hCj j
  let B := 1 + C₀ * Cu + C₀ * Cw + C₀ * ∑ j, Cj j
  have hB : 1 ≤ B := by
    dsimp only [B]
    have := mul_nonneg hC₀ hsum
    linarith only [mul_nonneg hC₀ hCu, mul_nonneg hC₀ hCw, this]
  obtain ⟨C, hC, hlog⟩ := exists_bound_evaluated_slow_log_remainder (E := ℝ × Space) (r + 2) n B hB
  let E₀ := C₀ * Cl + C₀ * (Cr * Br)
  let E₁ := (2 : ℝ) ^ (n + 1) * 2 * E₀
  obtain ⟨δ, hδ, htail⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hu.and (hrad.and ((small_at_zero_rpow Cu (by norm_num : (0 : ℝ) < 3 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2)).and
      (small_at_zero_rpow Cw (by norm_num : (0 : ℝ) < 3 / 2) (by norm_num : (0 : ℝ) < 1 / 2)))))
  refine ⟨C * (E₁ + 2) + E₀ + C₀ * (Cd * Bd), by dsimp [E₁, E₀]; positivity,
    δ, hδ, ?_⟩
  intro u hu k hk t ht y hy Gb
  let e := ε u
  let K := radialCut e
  let a₀ := a u
  let J₀ := J u
  let b := 2 * K
  let s : Set (ℝ × Space) := Icc a₀ b ×ˢ univ
  let x : ℝ × Space := (t, J₀ • (y : Space))
  have he₀ : 0 < e := hε u
  have he : e ∈ Ioo 0 δ := ⟨he₀, hu⟩
  have hK : 1 ≤ K := Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hε u) (hε₁ u) (by norm_num)
  have hab : a₀ < b := by dsimp only [b, a₀]; linarith only [(ha u).2, hK]
  have hs : UniqueDiffOn ℝ s := (uniqueDiffOn_Icc hab).prod uniqueDiffOn_univ
  have hx : x ∈ s := ⟨ht, mem_univ _⟩
  have hsub : s ⊆ slowSlab a₀ := fun _ hz ↦ ⟨hz.1.1, hz.2⟩
  have hGb₀ := contDiffOn_inwardRadialPotential (hα u) (mul_pos (sq_pos_of_pos (hε u)) hℓ) (hv u)
  have hGb : ContDiffOn ℝ ∞ Gb (Ici a₀) := hGb₀.mono (fun _ ht ↦ (hapos u).trans_le ht)
  let H := fun j ↦ ((S u r).slow () j).value
  let F₀ (i : ℕ) (t : ℝ) (y : UnitSphere) :=
    t * inwardRealSlowVelocity a₀ c ℓ H i t (y : Space)
  let F (i : ℕ) := slowNormal J₀ (F₀ i)
  let W₀ (t : ℝ) (y : UnitSphere) :=
    ∑ j ∈ Finset.range (r + 1), e ^ (j + 2) *
      (t * inwardRealSlowVelocity a₀ c ℓ H (j + 2) t (y : Space))
  let W (z : ℝ × Space) := ∑ i ∈ Finset.range (r + 2 + 1), e ^ i * F i z
  let U₀ := inwardTaperedSlowArgument (P u) (S u r) r e K Gb
  let U := slowNormal J₀ U₀
  let G₀ := fun q : ℝ × Space ↦ (S u r).sphereSlow (P u) r e (q.1, q.2, 0)
  let G := inwardTaperedGraph K Gb G₀
  let Taper (q : ℝ × Space) := (inwardRadialCutoff (q.1 / K) - 1) * G₀ q
  let R (t : ℝ) := 2 * deriv Gb t - 2 * deriv (inwardRadialTaylorPotential c ℓ e m) t
  let E (z : ℝ × Space) := slowNormal J₀ (fun t _ ↦ R t) z +
    slowNormal J₀ (fun t y ↦ inwardGraphRadial a₀ Taper (t, (y : Space))) z
  let Δ₀ (t : ℝ) (y : UnitSphere) := (inwardRadialCutoff (t / K) - 1) *
    (∑ j ∈ Finset.range (r + 1), e ^ (j + 2) *
      ((J₀ ^ 2)⁻¹ * sphereLaplacian (fun z ↦ H j (t, z)) y / 2))
  let Δ := slowNormal J₀ Δ₀
  have hG : ContDiffOn ℝ ∞ G (slowSlab a₀) := smooth_slow_tapered (P u) (S u r) hGb r e K
  have hG₀ : ContDiffOn ℝ ∞ G₀ (slowSlab a₀) :=
    ((S u r).contDiffOn_sphereSlow (P u) r e).comp
      (contDiff_fst.prodMk (contDiff_snd.prodMk contDiff_const)).contDiffOn
      (fun _ hz ↦ show _ ∈ Ici (a u) ×ˢ univ from ⟨hz.1, mem_univ _⟩)
  have hχ : ContDiffOn ℝ ∞ (fun z : ℝ × Space ↦ inwardRadialCutoff (z.1 / K) - 1) (slowSlab a₀) :=
    ((contDiff_inwardRadialCutoff.comp (contDiff_fst.div_const K)).sub contDiff_const).contDiffOn
  have hTaper : ContDiffOn ℝ ∞ Taper (slowSlab a₀) := hχ.mul hG₀
  have hUrepr : ContDiffOn ℝ ∞ (fun z : ℝ × Space ↦ z.1 * inwardGraphRadial a₀ G z - 1)
      (slowSlab a₀) := (contDiff_fst.contDiffOn.mul (contDiffOn_slow_radial hG)).sub contDiffOn_const
  have hUs := slowNormal_contDiffOn (J := J₀) hUrepr
    (u := U₀) (fun _ _ _ ↦ rfl)
  have hFs (i : ℕ) : ContDiffOn ℝ ∞ (F i) (slowSlab a₀) :=
    slowNormal_contDiffOn (contDiffOn_slow_velocity c ℓ ((S u r).slow ()) i) (fun _ _ _ ↦ rfl)
  have hWrepr : ContDiffOn ℝ ∞ (fun z : ℝ × Space ↦ ∑ j ∈ Finset.range (r + 1),
      e ^ (j + 2) * (z.1 * inwardRealSlowVelocity a₀ c ℓ H (j + 2) z.1 z.2)) (slowSlab a₀) :=
    ContDiffOn.sum fun j _ ↦ contDiffOn_const.mul (contDiffOn_slow_velocity c ℓ ((S u r).slow ()) (j + 2))
  have hW_eq : W = slowNormal J₀ W₀ := by
    funext z
    unfold W F F₀ slowNormal W₀ sphereJointNormalExtension
    rw [Finset.mul_sum, sum_range_shift_two (r := r)]
    · exact Finset.sum_congr rfl fun j _ ↦ by ring
    · simp only [inwardRealSlowVelocity_eq_zero_of_lt_two _ _ _ _ (by decide : 0 < 2), mul_zero]
    · simp only [inwardRealSlowVelocity_eq_zero_of_lt_two _ _ _ _ (by decide : 1 < 2), mul_zero]
  have hWs : ContDiffOn ℝ ∞ W (slowSlab a₀) := by
    rw [hW_eq]
    exact slowNormal_contDiffOn hWrepr (fun _ _ _ ↦ rfl)
  have hR : ContDiffOn ℝ ∞ R (Ici a₀) := by
    have hpoly : ContDiffOn ℝ ∞ (inwardRadialTaylorPotential c ℓ e m) (Ioi 0) :=
      fun k hk ↦ (contDiffAt_inwardRadialTaylorPotential c ℓ e m hk).contDiffWithinAt
    exact ((contDiffOn_const.mul (hGb₀.deriv_of_isOpen isOpen_Ioi (by simp))).sub
      (contDiffOn_const.mul (hpoly.deriv_of_isOpen isOpen_Ioi (by simp)))).mono
      (fun _ ht ↦ (hapos u).trans_le ht)
  have hEr : ContDiffOn ℝ ∞ (slowNormal J₀ (fun t _ ↦ R t)) (slowSlab a₀) :=
    slowNormal_contDiffOn (hR.comp contDiff_fst.contDiffOn (fun _ hz ↦ hz.1)) (fun _ _ _ ↦ rfl)
  have hEt : ContDiffOn ℝ ∞ (slowNormal J₀ (fun t y ↦ inwardGraphRadial a₀ Taper (t, (y : Space))))
      (slowSlab a₀) :=
    slowNormal_contDiffOn (contDiffOn_slow_radial hTaper) (fun _ _ _ ↦ rfl)
  have hEs : ContDiffOn ℝ ∞ E (slowSlab a₀) := hEr.add hEt
  have hdiff : EqOn (U - W) (fun z ↦ z.1 * E z) (slowSlab a₀) := by
    intro z hz
    let y' := sphereNormalize (J₀⁻¹ • z.2)
    have harg : U₀ z.1 y' = W₀ z.1 y' +
        z.1 * (R z.1 + inwardGraphRadial a₀ Taper (z.1, (y' : Space))) :=
      congrFun (inwardTaperedSlowArgument_eq_retained_add_errors (P u) (S u r)
        hc ℓ e K hr hGb₀ (hapos u) hz.1) y'
    rw [Pi.sub_apply, hW_eq]
    unfold U E slowNormal sphereJointNormalExtension
    simp only []
    rw [harg]
    ring
  choose Dj hDj heDj using fun j : ℕ ↦
    contDiffOn_half_spherical_laplace (J := J₀) ((S u r).slow () j).smooth
  have hΔrepr : ContDiffOn ℝ ∞ (fun z ↦ (inwardRadialCutoff (z.1 / K) - 1) *
      ∑ j ∈ Finset.range (r + 1), e ^ (j + 2) * Dj j z) (slowSlab a₀) :=
    hχ.mul (ContDiffOn.sum fun j _ ↦ contDiffOn_const.mul (hDj j))
  have hΔeq (t : ℝ) (ht : a₀ ≤ t) (y : UnitSphere) :
      (inwardRadialCutoff (t / K) - 1) *
        (∑ j ∈ Finset.range (r + 1), e ^ (j + 2) * Dj j (t, y)) = Δ₀ t y := by
    unfold Δ₀
    simp_rw [heDj _ t ht, H]
  have hΔs : ContDiffOn ℝ ∞ Δ (slowSlab a₀) := slowNormal_contDiffOn hΔrepr hΔeq
  have htransfer {X : ℝ × Space → ℝ} (hX : ContDiffOn ℝ ∞ X (slowSlab a₀)) (i : ℕ) :
      iteratedFDerivWithin ℝ i X s x = iteratedFDerivWithin ℝ i X (slowSlab a₀) x :=
    iteratedFDerivWithin_subset hsub hs (uniqueDiffOn_slowSlab a₀) (hX.of_le (by simp)) hx
  have huS (t' : ℝ) (ht' : t' ∈ Icc a₀ b) (y' : UnitSphere) (l : ℕ)
      (w : List (Fin 3 × Fin 3)) (hl : l + w.length ≤ n + 1) :
      |inwardSlowMixedJet a₀ J₀ l w U₀ t' y'| ≤ Cu * e ^ (3 / 2 : ℝ) :=
    (htail he).1 (α u) (hα u) (hα₁ u) (hround u) (v u) (hv u) (hode u) (hcmp u)
      (P u) (S u r) (ha u).1 (hbu u) l w hl t' ht' y'
  have hwS (t' : ℝ) (ht' : t' ∈ Icc a₀ b) (y' : UnitSphere) (l : ℕ)
      (w : List (Fin 3 × Fin 3)) (hl : l + w.length ≤ n + 1) :
      |inwardSlowMixedJet a₀ J₀ l w W₀ t' y'| ≤ Cw * e ^ (3 / 2 : ℝ) :=
    hw (hε u) (hε₁ u) (hapos u).le H (fun j ↦ ((S u r).slow () j).smooth)
      (hzero u) l w hl t' ht' y'
  have huSmall (z : ℝ × Space) (hz : z ∈ s) : |U z| ≤ 1 / 2 := by
    apply slowNormal_abs_le
    intro y'
    have hh : |U₀ z.1 y'| ≤ Cu * e ^ (3 / 2 : ℝ) := by
      simpa [inwardSlowMixedJet, scaledSphereWord] using huS z.1 hz.1 y' 0 [] (by simp)
    exact hh.trans (htail he).2.2.1
  have hwSmall (z : ℝ × Space) (hz : z ∈ s) : |W z| ≤ 1 / 2 := by
    rw [hW_eq]
    apply slowNormal_abs_le
    intro y'
    have hh : |W₀ z.1 y'| ≤ Cw * e ^ (3 / 2 : ℝ) := by
      simpa [inwardSlowMixedJet, scaledSphereWord] using hwS z.1 hz.1 y' 0 [] (by simp)
    exact hh.trans (htail he).2.2.2
  have hEj (i : ℕ) (hi : i ≤ n + 1) :
      ‖iteratedFDerivWithin ℝ i E s x‖ ≤ E₀ * e ^ (A + 1) := by
    rw [htransfer hEs, show E = _ + _ from rfl,
      iteratedFDerivWithin_add_apply ((hEr x (hsub hx)).of_le (by simp))
        ((hEt x (hsub hx)).of_le (by simp)) (uniqueDiffOn_slowSlab a₀) (hsub hx)]
    refine ((norm_add_le _ _).trans (add_le_add
      (hnorm (hJ u) (hR.comp contDiff_fst.contDiffOn (fun _ hz ↦ hz.1)) (fun _ _ _ ↦ rfl)
        ht.1 y (by positivity) (fun l w hl ↦ (radial_slowMixedJet R l w t y).trans
          ((htail he).2.1 (α u) (hα u) (hα₁ u) (hround u) (v u) (hv u) (hode u) (hcmp u)
            a₀ (ha u).1 t ht l (by omega))) i hi)
      (hnorm (hJ u) (contDiffOn_slow_radial hTaper) (fun _ _ _ ↦ rfl)
        ht.1 y (by positivity) (fun l w hl ↦
          (htr (P u) (S u r) (hε u) (hε₁ u) hBr (hapos u).le (hbr u) w l hl t ht.1 y).2) i hi))).trans_eq ?_
    dsimp only [E₀]
    ring
  have hUminusW (i : ℕ) (hi : i ≤ n + 1) :
      ‖iteratedFDerivWithin ℝ i (U - W) s x‖ ≤ E₁ * e ^ A := by
    rw [iteratedFDerivWithin_congr (hdiff.mono hsub) hx]
    refine (norm_slow_jet_mul hs hx contDiff_fst.contDiffOn (hEs.mono hsub)
      (show 0 ≤ b from by dsimp only [b]; linarith only [hK]) (by dsimp [E₀]; positivity)
      (fun j _ ↦ slow_fst_jet_le hs hx (by dsimp only [b]; linarith only [hK])
        (by simpa only [x, abs_of_pos ((hapos u).trans_le ht.1)] using ht.2) j)
      hEj hi).trans ?_
    have hpow : K * e ^ (A + 1) ≤ e ^ A := by
      change e ^ (-1 / 32 : ℝ) * e ^ (A + 1) ≤ e ^ A
      rw [← Real.rpow_add (hε u)]
      exact Real.rpow_le_rpow_of_exponent_ge (hε u) (hε₁ u) (by linarith)
    dsimp only [E₁, b]
    calc
      _ = ((2 : ℝ) ^ (n + 1) * 2 * E₀) * (K * e ^ (A + 1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by dsimp [E₀]; positivity)
  let τ := e ^ (3 / 2 : ℝ)
  let Q := e ^ (-1 / 4 : ℝ)
  let F' (i : ℕ) : ℝ × Space → ℝ := if i ≤ r + 2 then F i else 0
  have hF's (i : ℕ) : ContDiffOn ℝ ∞ (F' i) s := by
    by_cases hi : i ≤ r + 2
    · simpa only [F', ite_eq_left hi] using (hFs i).mono hsub
    · simp only [F', ite_eq_right hi]
      change ContDiffOn ℝ ∞ (fun _ : ℝ × Space ↦ (0 : ℝ)) s
      exact contDiffOn_const
  have hτ : 0 ≤ τ := Real.rpow_nonneg (hε u).le _
  have hτ₁ : τ ≤ 1 := Real.rpow_le_one (hε u).le (hε₁ u) (by norm_num)
  have hQ : 0 ≤ Q := Real.rpow_nonneg (hε u).le _
  have heQ : e * Q = e ^ (3 / 4 : ℝ) := by
    dsimp only [Q]
    calc
      _ = e ^ (1 : ℝ) * e ^ (-1 / 4 : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add he₀]; norm_num
  have hQ₁ : e * Q ≤ 1 := heQ ▸ Real.rpow_le_one (hε u).le (hε₁ u) (by norm_num)
  have hUB : C₀ * Cu ≤ B := by
    have := mul_nonneg hC₀ hsum
    dsimp only [B]
    linarith only [mul_nonneg hC₀ hCw, this]
  have hWB : C₀ * Cw ≤ B := by
    have := mul_nonneg hC₀ hsum
    dsimp only [B]
    linarith only [mul_nonneg hC₀ hCu, this]
  have hFB : C₀ * (∑ j, Cj j) ≤ B := by
    dsimp only [B]
    linarith only [mul_nonneg hC₀ hCu, mul_nonneg hC₀ hCw]
  have huj (i : ℕ) (hi : i ≤ n + 1) : ‖iteratedFDerivWithin ℝ i U s x‖ ≤ B := by
    rw [htransfer hUs]
    refine (hnorm (hJ u) hUrepr (fun _ _ _ ↦ rfl) ht.1 y
      (mul_nonneg hCu hτ) (fun l w hl ↦ huS t ht y l w hl) i hi).trans ?_
    rw [← mul_assoc]
    exact (mul_le_of_le_one_right (mul_nonneg hC₀ hCu) hτ₁).trans hUB
  have hwj (i : ℕ) (hi : i ≤ n + 1) : ‖iteratedFDerivWithin ℝ i W s x‖ ≤ B * τ := by
    rw [htransfer hWs, hW_eq]
    refine (hnorm (hJ u) hWrepr (fun _ _ _ ↦ rfl) ht.1 y
      (mul_nonneg hCw hτ) (fun l w hl ↦ hwS t ht y l w hl) i hi).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hWB hτ
  have hFj (j i : ℕ) (hi : i ≤ n + 1) :
      ‖iteratedFDerivWithin ℝ i (F' j) s x‖ ≤ B * Q ^ j := by
    by_cases hj' : j ≤ r + 2
    · simp only [F', ite_eq_left hj', htransfer (hFs j)]
      by_cases hj₀ : j < 2
      · have heq : F j = 0 := by
          funext z
          simp only [F, F₀, slowNormal, sphereJointNormalExtension,
            inwardRealSlowVelocity_eq_zero_of_lt_two _ _ _ _ hj₀, mul_zero, Pi.zero_apply]
        rw [heq, iteratedFDerivWithin_zero, Pi.zero_apply, norm_zero]
        positivity
      · let j₀ : Fin (r + 1) := ⟨j - 2, by omega⟩
        have hji : j₀.val + 2 = j := by dsimp [j₀]; omega
        have hscale : Q ^ j = e ^ (-(j : ℝ) / 4) := by
          change (e ^ (-1 / 4 : ℝ)) ^ j = _
          rw [← Real.rpow_natCast, ← Real.rpow_mul he₀.le]
          congr 1
          ring
        refine (hnorm (hJ u) (contDiffOn_slow_velocity c ℓ ((S u r).slow ()) j)
          (fun _ _ _ ↦ rfl) ht.1 y (mul_nonneg (hCj j₀) (pow_nonneg hQ j))
          (fun l w hl ↦ ?_) i hi).trans ?_
        · rw [hscale, ← hji]
          exact hj j₀ (hε u) (hε₁ u) (hapos u).le H ((S u r).slow () j₀).smooth
            (fun l w hl ↦ hzero u j₀ (by omega) l w (by omega)) l w hl t ht y
        · rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right
            ((mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ ↦ hCj j)
              (Finset.mem_univ j₀)) hC₀).trans hFB) (pow_nonneg hQ _)
    · simp only [F', ite_eq_right hj', iteratedFDerivWithin_zero, Pi.zero_apply, norm_zero]
      positivity
  let L (z : ℝ × Space) := ∑ i ∈ Finset.range (r + 2 + 1),
    e ^ i * logCoeff (1 : ℝ) (fun j ↦ F j z) i
  let tail (z : ℝ × Space) := ∑ i ∈ Finset.Ico (r + 2 + 1) ((r + 2) * (r + 2) + 1),
    e ^ i * (profileLogPolynomial (r + 2) (profilePolynomial (r + 2 + 1) (fun j ↦ F' j z))).coeff i
  have hLs : ContDiffOn ℝ ∞ L s :=
    ContDiffOn.sum fun i _ ↦ contDiffOn_const.mul (contDiffOn_logCoeff_slow (fun j ↦ (hFs j).mono hsub) i)
  have htailEq : EqOn tail (fun z ↦ inwardStationaryLogTaylor (r + 2 - 1) (W z) - L z) s := by
    intro z _
    have hp : profilePolynomial (r + 2 + 1) (fun j ↦ F' j z) =
        profilePolynomial (r + 2 + 1) (fun j ↦ F j z) := by
      unfold profilePolynomial
      exact Finset.sum_congr rfl fun j hj ↦ by simp only [F', ite_eq_left (Finset.mem_range_succ_iff.mp hj)]
    have hFzero : F 0 z = 0 := by
      simp only [F, F₀, slowNormal, sphereJointNormalExtension,
        inwardRealSlowVelocity_eq_zero_of_lt_two _ _ _ _ (by decide : 0 < 2), mul_zero]
    change tail z = _
    unfold tail
    rw [hp]
    exact (slow_tail_eq_taylor_sub (by omega) e (fun j ↦ F j z) hFzero).symm
  have hη : 0 ≤ E₁ * e ^ A := by dsimp [E₁, E₀]; positivity
  have hdir : ‖((1, 0) : ℝ × Space)‖ ≤ 1 := by simp [Prod.norm_def]
  have hlogj := hlog hs hx (hUs.mono hsub) (hWs.mono hsub) hF's huSmall hwSmall hη hτ hτ₁
    (hε u).le hQ hQ₁ (fun i hi ↦ ⟨huj i hi, hwj i hi, hUminusW i hi⟩)
    (fun j _ i hi ↦ hFj j i hi) hdir k hk
  let f := fun z ↦ fderivWithin ℝ (fun q ↦ inwardStationaryLog (U q) - L q) s z (1, 0)
  have hne (z : ℝ × Space) (hz : z ∈ s) : 1 + U z ≠ 0 :=
    ne_of_gt (by have := (abs_le.mp (huSmall z hz)).1; linarith)
  have hnw (z : ℝ × Space) (hz : z ∈ s) : 1 + W z ≠ 0 :=
    ne_of_gt (by have := (abs_le.mp (hwSmall z hz)).1; linarith)
  have hlogSmooth : ContDiffOn ℝ ∞ (fun q ↦ inwardStationaryLog (U q) - L q) s :=
    (((hUs.mono hsub).sub ((contDiffOn_const.add (hUs.mono hsub)).log hne)).sub hLs)
  have hfj : ‖iteratedFDerivWithin ℝ k f s x‖ ≤ C * (E₁ + 2) * e ^ A := by
    refine (le_of_eq ?_).trans (hlogj.trans ?_)
    · apply congrArg norm
      apply iteratedFDerivWithin_congr _ hx
      intro z hz
      exact evaluated_log_directional_eq hs hz
        (((hUs.mono hsub) z hz).differentiableWithinAt (by simp))
        (((hWs.mono hsub) z hz).differentiableWithinAt (by simp))
        ((hLs z hz).differentiableWithinAt (by simp)) (hne z hz) (hnw z hz) _ htailEq _
    · have hm₁ : A ≤ (3 / 2 : ℝ) * ((r + 2 - 1 + 1 : ℕ) : ℝ) := by
        rw [Nat.sub_add_cancel (by omega : 1 ≤ r + 2), ← hr, Nat.cast_mul]
        norm_num
        linarith only [hA, Nat.cast_nonneg (α := ℝ) m]
      have hm₂ : A ≤ (3 / 4 : ℝ) * ((r + 2 + 1 : ℕ) : ℝ) := by
        rw [Nat.cast_add, ← hr, Nat.cast_mul]
        norm_num
        linarith only [hA, Nat.cast_nonneg (α := ℝ) m]
      have hτp : τ ^ (r + 2 - 1 + 1) ≤ e ^ A := by
        change (e ^ (3 / 2 : ℝ)) ^ (r + 2 - 1 + 1) ≤ e ^ A
        rw [← Real.rpow_natCast, ← Real.rpow_mul he₀.le]
        exact Real.rpow_le_rpow_of_exponent_ge (hε u) (hε₁ u) hm₁
      have hQp : (e * Q) ^ (r + 2 + 1) ≤ e ^ A := by
        rw [heQ, ← Real.rpow_natCast, ← Real.rpow_mul (hε u).le]
        exact Real.rpow_le_rpow_of_exponent_ge (hε u) (hε₁ u) hm₂
      exact (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hτp) hQp) hC).trans_eq (by ring)
  have hΔj : ‖iteratedFDerivWithin ℝ k Δ s x‖ ≤ C₀ * (Cd * Bd) * e ^ A := by
    rw [htransfer hΔs]
    exact (hnorm (hJ u) hΔrepr hΔeq ht.1 y (by positivity)
      (fun l w hl ↦ htd (P u) (S u r) (hε u) (hε₁ u) hBd (hapos u).le
        (hbd u) w l hl t ht.1 y) k (by omega)).trans_eq (by ring)
  have hEn := hEj k (by omega)
  have hEA : ‖iteratedFDerivWithin ℝ k E s x‖ ≤ E₀ * e ^ A :=
    hEn.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge (hε u) (hε₁ u) (by linarith))
      (by dsimp [E₀]; positivity))
  let model (z : ℝ × Space) := exteriorSlowModelRhsWithin (P u) (S u r) c ℓ r e K Gb
    z.1 (sphereNormalize (J₀⁻¹ • z.2))
  have hxang : J₀⁻¹ • x.2 = (y : Space) := by
    dsimp only [x]
    rw [smul_smul, inv_mul_cancel₀ (zero_lt_one.trans_le (hJ u)).ne', one_smul]
  have hypos : ‖J₀⁻¹ • x.2‖ = 1 := by rw [hxang, mem_sphere_zero_iff_norm.mp y.property]
  have hnear : ∀ᶠ z in 𝓝 x, 3 / 4 < ‖J₀⁻¹ • z.2‖ ∧
      ∀ j, 4 * D u / J₀ < dist (sphereNormalize (J₀⁻¹ • z.2)) ((P u).centers j) := by
    have hlin : Continuous (fun z : ℝ × Space ↦ J₀⁻¹ • z.2) := (continuous_const (y := J₀⁻¹)).smul continuous_snd
    have hne' : J₀⁻¹ • x.2 ≠ 0 := by rw [← norm_ne_zero_iff, hypos]; norm_num
    have hcont : ContinuousAt (fun z : ℝ × Space ↦ (sphereNormalize (J₀⁻¹ • z.2) : Space)) x :=
      ContinuousAt.comp (f := fun z : ℝ × Space ↦ J₀⁻¹ • z.2)
        (contDiffAt_sphereNormalize hne').continuousAt hlin.continuousAt
    refine ((hlin.norm.continuousAt.eventually (Ioi_mem_nhds (by change 3 / 4 < ‖J₀⁻¹ • x.2‖; rw [hypos]; norm_num))).and ?_)
    rw [Filter.eventually_all]
    intro j
    have hy' : 4 * D u / J₀ < dist (sphereNormalize (J₀⁻¹ • x.2) : Space) ((P u).centers j : Space) := by
      rw [hxang, sphereNormalize_coe]
      simpa only [Subtype.dist_eq] using hy j
    have hclose := (hcont.dist (continuousAt_const (y := ((P u).centers j : Space)))).eventually
      (Ioi_mem_nhds hy')
    filter_upwards [hclose] with z hz
    simpa only [Subtype.dist_eq] using hz
  have heq (z : ℝ × Space) (hz : z ∈ s) (hnorm' : 3 / 4 ≤ ‖J₀⁻¹ • z.2‖)
      (hsep : ∀ j, 4 * D u / J₀ ≤ dist (sphereNormalize (J₀⁻¹ • z.2)) ((P u).centers j)) :
      model z = f z - E z + Δ z := by
    have hmodel := (hist u).exteriorSlowModelRhsWithin_normal_eq (P u) le_rfl
      (hfirst u) hc hrec e K hGb hab (hapos u) hz.1 hnorm' hsep (hne z hz)
    change model z = f z - (U z - W z) / z.1 + Δ z at hmodel
    rw [hmodel, ← Pi.sub_apply, hdiff (hsub hz)]
    have htz : z.1 ≠ 0 := ((hapos u).trans_le hz.1.1).ne'
    change f z - z.1 * E z / z.1 + Δ z = _
    rw [mul_comm z.1, mul_div_cancel_right₀ _ htz]
  have heq' : model =ᶠ[𝓝[s] x] (fun z ↦ f z - E z + Δ z) := by
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hn hz
    exact heq z hz hn.1.le (fun j ↦ (hn.2 j).le)
  change ‖iteratedFDerivWithin ℝ k model s x‖ ≤ _
  rw [heq'.iteratedFDerivWithin_eq (heq x hx (by rw [hypos]; norm_num)
    (fun j ↦ by simpa only [hxang, sphereNormalize_coe] using (hy j).le)) k]
  have hfs := contDiffOn_directional hs hlogSmooth ((1, 0) : ℝ × Space)
  have hEsm := hEs.mono hsub
  rw [fun_iteratedFDerivWithin_add_apply (((hfs.sub hEsm) x hx).of_le (by simp))
    (((hΔs.mono hsub) x hx).of_le (by simp)) hs hx,
    fun_iteratedFDerivWithin_sub_apply ((hfs x hx).of_le (by simp))
      ((hEsm x hx).of_le (by simp)) hs hx]
  exact ((norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add hfj hEA)) hΔj)).trans_eq (by ring)

end InwardSequenceStage

/-- At the physical scales, a sufficiently long common history gives the
prescribed power of the slow exterior residual on the full closed slab.
The same history gives the annular heat defect and the physical velocity
comparison with the radial background. -/
theorem exists_physical_scale_exteriorSlowModelRhsWithin_mixedJet_le
    {N Λ : ℕ} (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) {d : ℝ} (hd : 1 ≤ d)
    (n : ℕ) (A : ℝ) : (by
  exact
    let hN₀ : 0 < N := (Nat.zero_lt_succ 56033279).trans_le hN
    ∃ (r : ℕ) (aStar : ℝ) (c : ℕ → ℝ) (ε₀ : ℝ), 0 < ε₀ ∧
      let ℓ := (aStar / 16) / ((Λ : ℝ) ^ 2 * N)
      0 < ℓ ∧ c 0 = 1 ∧
      let I := Ioo (0 : ℝ) ε₀
      let ε : I → ℝ := Subtype.val
      let a := fun u : I ↦ 1 - ε u ^ (1 / 8 : ℝ)
      let D := fun u : I ↦ ε u ^ (-1 / 256 : ℝ)
      ∃ exponent : I → ℕ,
        let α := fun u : I ↦ 2 / ((exponent u : ℝ) - 1)
        let J := fun u : I ↦ nullSphereRadius (α u * (ε u ^ 2 * ℓ))
        ∃ (P : ∀ u : I, InwardPacketData N Λ aStar (J u) (D u) d)
          (p : ∀ u k, InitialProfile (a u) (incidentLabels hN₀ hΛ) ((P u).envelope k))
          (S : ∀ u : I, ℕ → InwardSequenceStage (a u) (fun _ : Unit ↦ (P u).count))
          (v : I → ℝ → ℝ),
          (∀ u, Odd (exponent u) ∧ 5 < exponent u ∧
            |1 / α u - ε u ^ 2 * ℓ * Real.exp (1 / ε u)| ≤ 1 / 2) ∧
          (∀ u, InwardSequenceStage.History (fun _ : Unit ↦ P u)
            (fun _ ↦ ε u ^ (-1 / 128 : ℝ)) hN₀ hΛ (fun _ ↦ p u) c ℓ r (S u)) ∧
          (∀ u, ContDiff ℝ ∞ (v u) ∧ Function.Odd (v u) ∧ v u 0 = 0 ∧
            deriv (v u) 0 = 2 * (1 - α u) / 3 ∧
            ∀ t : ℝ, 0 < t → HasDerivAt (v u) (radialField (α u) t (v u t)) t) ∧
          (∀ l q : ℕ, ∃ C ≥ (0 : ℝ), ∀ i, 2 ≤ i → i ≤ r + 3 →
            ∀ u k (t : Ici (a u)) (y : UnitSphere),
              3 * D u ≤ dist (J u • (y : Space)) (J u • ((P u).centers k : Space)) →
              dist (J u • (y : Space)) (J u • ((P u).centers k : Space)) ≤ 4 * D u →
              ∀ w : List (Fin 3 × Fin 3), w.length ≤ q →
                |inwardSlowMixedJet (a u) (J u) l w (fun s z ↦
                  inwardStepHeatSource (P u) (incidentLabels hN₀ hΛ) c ℓ i
                    ((S u r).fast ()) ((S u r).slow ()) s z -
                    (inwardSlowHeatSource (a u) c ℓ
                      (fun j ↦ Complex.ofRealCLM ∘ ((S u r).slow () j).value)
                      i s (z : Space)).re) t y| ≤ C * ε u ^ A) ∧
          (∃ Cvel ≥ (0 : ℝ), ∀ u, ∀ t ∈ Icc (a u) (2 * radialCut (ε u)),
            ∀ (y : UnitSphere) (θ : ℝ × ℝ),
              let Gb := inwardRadialPotential (α u) (ε u ^ 2 * ℓ) (v u)
              |t * ((S u r).physicalVelocity (P u) (incidentLabels hN₀ hΛ) r
                (ε u) (radialCut (ε u)) Gb (t, J u • (y : Space), θ) -
                2 * derivWithin Gb (Ici (a u)) t)| ≤ Cvel * ε u ^ (3 / 4 : ℝ)) ∧
          ∃ C ≥ (0 : ℝ), ∃ δ > (0 : ℝ), ∀ u, ε u < δ →
            ∀ k ≤ n, ∀ t ∈ Icc (a u) (2 * radialCut (ε u)), ∀ y : UnitSphere,
              (∀ j, 4 * D u / J u < dist y ((P u).centers j)) →
              let Gb := inwardRadialPotential (α u) (ε u ^ 2 * ℓ) (v u)
              ‖iteratedFDerivWithin ℝ k (fun z : ℝ × Space ↦
                InwardSequenceStage.exteriorSlowModelRhsWithin (P u) (S u r) c ℓ r (ε u) (radialCut (ε u)) Gb
                  z.1 (sphereNormalize ((J u)⁻¹ • z.2)))
                (Icc (a u) (2 * radialCut (ε u)) ×ˢ univ) (t, J u • (y : Space))‖ ≤ C * ε u ^ A) := by
  intro hN₀
  obtain ⟨m, hmA⟩ := exists_nat_ge (max (1 : ℝ) (A + 1))
  have hm : 1 ≤ m := by exact_mod_cast (le_max_left (1 : ℝ) (A + 1)).trans hmA
  let r := 2 * m - 2
  obtain ⟨aStar, c, ε₀, hε₀, _, _, hℓ, hc, _, hrec, exponent, _, hscales,
    P, p, _, S, hD, ha₀, _, hpackets, hist, hproperties, hbounds, _⟩ :=
    exists_uniform_inward_singleton_histories_physical_scale hN hΛ r d hd
  let I := Ioo (0 : ℝ) ε₀
  let ε : I → ℝ := Subtype.val
  let ℓ := (aStar / 16) / ((Λ : ℝ) ^ 2 * N)
  let α := fun u : I ↦ 2 / ((exponent u : ℝ) - 1)
  let J := fun u : I ↦ nullSphereRadius (α u * (ε u ^ 2 * ℓ))
  let a := fun u : I ↦ 1 - ε u ^ (1 / 8 : ℝ)
  have hα (u : I) : 0 < α u := (hscales u).2.2.2.1
  have hαhalf (u : I) : α u < 1 / 2 := by
    have hfive : (5 : ℝ) < (exponent u : ℝ) := Nat.cast_lt.mpr (hscales u).2.1
    have hden : 0 < (exponent u : ℝ) - 1 := by linarith only [hfive]
    exact (div_lt_iff₀ hden).2 (by linarith only [hfive])
  choose v hv ho hz hd₀ hf hvb using fun u : I ↦
    exists_regular_radial_slope (hα u) ((hαhalf u).trans (by norm_num))
  have hε (u : I) : 0 < ε u := u.property.1
  have hε₁ (u : I) : ε u ≤ 1 := (hscales u).2.2.2.2.2.1
  have hD₁ (u : I) : 1 ≤ ε u ^ (-1 / 128 : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (hε u) (hε₁ u) (by norm_num)
  have hJ (u : I) : 1 ≤ J u :=
    (hD₁ u).trans (hscales u).2.2.2.2.2.2.2.2.1
  have hround (u : I) : |1 / α u - ε u ^ 2 * ℓ * Real.exp (1 / ε u)| ≤ 1 / 2 :=
    (hscales u).2.2.2.2.1
  refine ⟨r, aStar, c, ε₀, hε₀, hℓ, hc, exponent, P, p, S, v,
    (fun u ↦ ⟨(hscales u).1, (hscales u).2.1, hround u⟩), hist,
    (fun u ↦ ⟨hv u, ho u, hz u, hd₀ u, fun t ht ↦ hf u t ht.ne'⟩), ?_, ?_, ?_⟩
  · intro l q
    have hsupport (u : I) (k : Fin (P u).count) : (tsupport ((P u).envelope k)).Nonempty := by
      obtain ⟨x, hx⟩ := hpackets u k
      have hx' : dist x x ≤ (d / J u) / 20 := by
        rw [dist_self]
        exact div_nonneg (div_nonneg (zero_le_one.trans hd)
          (zero_le_one.trans (P u).radius_ge_one)) (by norm_num)
      have he := ((P u).envelope_on_core k x hx x hx').2
      exact ⟨_, subset_closure (Function.mem_support.mpr (he.trans_ne one_ne_zero))⟩
    have hJd (u : I) : 12 * ε u ^ (-1 / 256 : ℝ) ≤ J u := by
      have hscale := (hscales u).2.2.2.2.2.2.2
      exact (mul_le_mul_of_nonneg_right (by norm_num : (12 : ℝ) ≤ 120)
        (zero_le_one.trans (hD u))).trans (hscale.1.trans hscale.2.1)
    obtain ⟨C, hC, hB⟩ := InwardSequenceStage.exists_inward_heat_defect_annulus_le_rpow
      (ε := ε) P (incidentLabels hN₀ hΛ) c ℓ S ha₀ hε hε₁
      (fun u ↦ by change ε u ^ (-1 / 256 : ℝ) = ε u ^ (-(1 / 256 : ℝ)); rw [neg_div])
      hD₁ (fun u ↦ by rw [neg_div]) hJd hsupport hbounds l q A
    exact ⟨C, hC, hB r le_rfl⟩
  · obtain ⟨C, hC, hmarg⟩ := InwardSequenceStage.exists_abs_mul_physicalVelocity_sub_radial_le r
    obtain ⟨B, hB, hfB, hsB⟩ := hbounds 1 1 1 0
    refine ⟨C * (B + B), by positivity, fun u t ht y θ ↦ ?_⟩
    let Gb := inwardRadialPotential (α u) (ε u ^ 2 * ℓ) (v u)
    have hGb : ContDiffOn ℝ ∞ Gb (Ici (a u)) :=
      (contDiffOn_inwardRadialPotential (hα u) (mul_pos (sq_pos_of_pos (hε u)) hℓ) (hv u)).mono
        (fun _ hs ↦ (by norm_num : (0 : ℝ) < 1 / 2).trans_le
          ((hscales u).2.2.2.2.2.2.2.2.2.1.1.trans hs))
    refine hmarg (P u) (S u r) (incidentLabels hN₀ hΛ) Gb le_rfl (hε u) (hε₁ u)
      (ha₀ u) hB hB hGb (fun k j hj ↦ ((hist u).bounds r le_rfl).rapid_sphere_fast
        (P u) (S u r) (ha₀ u) k hj) (hfB r le_rfl u) ?_ t ht y θ
    intro j hj m hm t ht y
    simpa only [scaledSphereWord, pow_one] using
      hsB r le_rfl u j hj m [] (by simpa only [List.length_nil, add_zero] using hm) t ht y
  refine InwardSequenceStage.exists_exteriorSlowModelRhsWithin_mixedJet_le hc hrec hℓ hm n A
    ((le_max_right (1 : ℝ) (A + 1)).trans hmA) P hN₀ hΛ p S v
    (fun u ↦ ⟨(hscales u).2.2.2.2.2.2.2.2.2.1.1,
      (hscales u).2.2.2.2.2.2.2.2.2.1.2.le⟩)
    hJ hε hε₁ hα hαhalf hround hv (fun u t ht ↦ ?_)
    (fun u t ht ↦ (hvb u t ht).2.2.2.2.2) hist
    (fun u ↦ (hproperties u).2.2.2.2.2.1 r le_rfl) (fun q b ↦ ?_)
  · obtain ⟨hpos, hlt, heq, hder, _, _⟩ := hvb u t ht
    exact ⟨(hv u).differentiable (by simp) t, hpos, hlt, hder, heq⟩
  · obtain ⟨B, hB, _, hslow⟩ := hbounds q 0 b 0
    exact ⟨B, hB, fun u j hj ↦ hslow r le_rfl u j hj⟩



end

end NLW
