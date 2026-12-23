module

public import NLW.Angular.InwardSignedTilt

public import NLW.Angular.InwardPhysicalTrace
import NLW.Angular.WithinIntegration
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Slow derivatives of the initial inward graph errors -/

public section

open scoped ContDiff Interval

namespace NLW

local notation "Plane" => ℝ × ℝ
local notation "Phase" => Plane × Plane

private def jets {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (n : ℕ) (x : X) (f : X → ℝ) (C : ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ k ≤ n, ‖iteratedFDeriv ℝ k f x‖ ≤ C

private theorem jets.add {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {x : X} {f g : X → ℝ} {C D : ℝ}
    (hf : jets n x f C) (hg : jets n x g D) :
    jets n x (fun y => f y + g y) (C + D) := by
  refine ⟨hf.1.add hg.1, fun k hk => ?_⟩
  rw [fun_iteratedFDeriv_add (hf.1.of_le (by simp)) (hg.1.of_le (by simp))]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 k hk) (hg.2 k hk))

private theorem jets.sub {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {x : X} {f g : X → ℝ} {C D : ℝ}
    (hf : jets n x f C) (hg : jets n x g D) :
    jets n x (fun y => f y - g y) (C + D) := by
  refine ⟨hf.1.sub hg.1, fun k hk => ?_⟩
  rw [fun_iteratedFDeriv_sub (hf.1.of_le (by simp)) (hg.1.of_le (by simp))]
  exact (norm_sub_le _ _).trans (add_le_add (hf.2 k hk) (hg.2 k hk))

private theorem jets.const_mul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {x : X} {f : X → ℝ} {C : ℝ} (hf : jets n x f C) (a : ℝ) :
    jets n x (fun y => a * f y) (|a| * C) := by
  refine ⟨contDiff_const.mul hf.1, fun k hk => ?_⟩
  change ‖iteratedFDeriv ℝ k (fun y => a • f y) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (hf.1.contDiffAt.of_le (by simp)), norm_smul,
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hf.2 k hk) (abs_nonneg _)

private theorem jets.mul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {x : X} {f g : X → ℝ} {C D : ℝ}
    (hf : jets n x f C) (hg : jets n x g D) :
    jets n x (fun y => f y * g y) ((2 : ℝ) ^ n * (C * D)) := by
  have hC := (norm_nonneg _).trans (hf.2 0 (Nat.zero_le n))
  have hD := (norm_nonneg _).trans (hg.2 0 (Nat.zero_le n))
  refine ⟨hf.1.mul hg.1, fun k hk => ?_⟩
  refine (norm_iteratedFDeriv_mul_le hf.1 hg.1 x (by simp)).trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (C * D) := by
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hf.2 i (hi'.trans hk)) (hg.2 (k - i) ((Nat.sub_le _ _).trans hk))
          (norm_nonneg _) hC) (Nat.cast_nonneg _)
    _ = 2 ^ k * (C * D) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk) (mul_nonneg hC hD)

private theorem jets.mean {n : ℕ} {x : Plane} {f : Phase → ℝ} {C : ℝ}
    (hf : ContDiff ℝ ∞ f) (hb : ∀ θ : Plane, jets n x (fun y => f (θ, y)) C) :
    jets n x (fun y => angularMean (fun θ => f (θ, y))) C :=
  ⟨contDiff_inward_angularMean hf, fun k hk =>
    norm_iteratedFDeriv_angularMean_slices_le hf k x (fun a b _ _ => (hb (a, b)).2 k hk)⟩

private theorem slice_smooth {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f) (θ : Plane) :
    ContDiff ℝ ∞ (fun y => f (θ, y)) :=
  hf.comp (contDiff_const.prodMk contDiff_id)

private theorem phase_slow_smooth {f : Plane → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun z : Phase => f z.2) := hf.comp contDiff_snd

/-- Angular centering costs at most a factor of two in the uniform slow jet bound. -/
theorem norm_iteratedFDeriv_inward_centered_le {f : Phase → ℝ}
    (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : Plane) {C : ℝ}
    (hb : ∀ θ : Plane, ‖iteratedFDeriv ℝ n (fun y => f (θ, y)) x‖ ≤ C)
    (θ : Plane) :
    ‖iteratedFDeriv ℝ n (fun y => f (θ, y) - angularMean (fun α => f (α, y))) x‖ ≤ 2 * C := by
  rw [fun_iteratedFDeriv_sub ((slice_smooth hf θ).of_le (by simp))
    ((contDiff_inward_angularMean hf).of_le (by simp))]
  exact (norm_sub_le _ _).trans ((add_le_add (hb θ)
    (norm_iteratedFDeriv_angularMean_slices_le hf n x (fun a b _ _ => hb (a, b)))).trans_eq
      (by ring))

/-- The normal product error is the sum of a centered tilt product and
the signed mean times the mean error in the normal velocity. -/
theorem angularMean_inward_normal_error_eq {A U₁ Z : Plane → ℝ}
    (hA : Continuous A) (hU₁ : Continuous U₁) (hZ : Continuous Z)
    (hZm : angularMean Z = 0) :
    angularMean (fun θ => A θ * U₁ θ) + angularMean A =
      angularMean (fun θ => (A θ - angularMean A) * U₁ θ) +
        angularMean A * angularMean (fun θ => U₁ θ - (-1 + Z θ)) := by
  have heq : (fun θ => (A θ - angularMean A) * U₁ θ) =
      fun θ => A θ * U₁ θ - angularMean A * U₁ θ := by
    funext θ
    exact sub_mul _ _ _
  rw [heq, angularMean_sub (f := fun θ => A θ * U₁ θ) (g := fun θ => angularMean A * U₁ θ) (hA.mul hU₁) (continuous_const.mul hU₁), angularMean_const_mul,
    angularMean_sub (g := fun θ => -1 + Z θ) hU₁ (continuous_const.add hZ), angularMean_add (f := fun _ => -1) continuous_const hZ,
    angularMean_const, hZm]
  ring

/-- Pointwise trace information with one small factor in each normal-product term
gives the same gain at every fixed slow derivative order. -/
theorem norm_iteratedFDeriv_inward_normal_error_le
    {A U₁ Z : Phase → ℝ} (hA : ContDiff ℝ ∞ A) (hU₁ : ContDiff ℝ ∞ U₁)
    (hZ : ContDiff ℝ ∞ Z) (hZm : ∀ y, angularMean (fun θ => Z (θ, y)) = 0)
    (n : ℕ) (x : Plane) {C D L M : ℝ}
    (hbound : ∀ k ≤ n, ∀ θ : Plane,
      ‖iteratedFDeriv ℝ k (fun y => A (θ, y)) x‖ ≤ C)
    (hvel : ∀ k ≤ n, ∀ θ : Plane,
      ‖iteratedFDeriv ℝ k (fun y => U₁ (θ, y)) x‖ ≤ D)
    (hosc : ∀ k ≤ n, ∀ θ : Plane,
      ‖iteratedFDeriv ℝ k (fun y => A (θ, y) - angularMean (fun α => A (α, y))) x‖ ≤ L)
    (htrace : ∀ k ≤ n, ∀ θ : Plane,
      ‖iteratedFDeriv ℝ k (fun y => U₁ (θ, y) - (-1 + Z (θ, y))) x‖ ≤ M) :
    ‖iteratedFDeriv ℝ n (fun y =>
      angularMean (fun θ => A (θ, y) * U₁ (θ, y)) + angularMean (fun θ => A (θ, y))) x‖ ≤
      (2 : ℝ) ^ n * (L * D + C * M) := by
  let m := fun y => angularMean (fun θ => A (θ, y))
  let a := fun z : Phase => A z - m z.2
  let r := fun z : Phase => U₁ z - (-1 + Z z)
  have hm : jets n x m C := jets.mean hA
    (fun θ => ⟨slice_smooth hA θ, fun k hk => hbound k hk θ⟩)
  have ha : ContDiff ℝ ∞ a := hA.sub (phase_slow_smooth hm.1)
  have hr : ContDiff ℝ ∞ r := hU₁.sub (contDiff_const.add hZ)
  have hp := jets.mean (ha.mul hU₁) (fun θ => jets.mul
    (show jets n x (fun y => a (θ, y)) L from
      ⟨slice_smooth ha θ, fun k hk => hosc k hk θ⟩)
    (show jets n x (fun y => U₁ (θ, y)) D from
      ⟨slice_smooth hU₁ θ, fun k hk => hvel k hk θ⟩))
  have hmr := jets.mean hr
    (fun θ => ⟨slice_smooth hr θ, fun k hk => htrace k hk θ⟩)
  have heq : (fun y => angularMean (fun θ => A (θ, y) * U₁ (θ, y)) + m y) =
      fun y => angularMean (fun θ => a (θ, y) * U₁ (θ, y)) +
        m y * angularMean (fun θ => r (θ, y)) := by
    funext y
    exact angularMean_inward_normal_error_eq
      (hA.continuous.comp (continuous_id.prodMk continuous_const))
      (hU₁.continuous.comp (continuous_id.prodMk continuous_const))
      (hZ.continuous.comp (continuous_id.prodMk continuous_const)) (hZm y)
  change ‖iteratedFDeriv ℝ n (fun y =>
    angularMean (fun θ => A (θ, y) * U₁ (θ, y)) + m y) x‖ ≤ _
  rw [heq]
  exact ((hp.add (hm.mul hmr)).2 n le_rfl).trans_eq (by ring)

/-- A centered normalized tilt with an explicit first-order remainder has
small slow jets, regardless of the size or sign of its constant phase. -/
theorem norm_iteratedFDeriv_inward_centered_tilt_le
    {A S : Phase → ℝ} {m : Plane → ℝ} {ε : ℝ}
    (hS : ContDiff ℝ ∞ S)
    (hA : ∀ z, A z = m z.2 + ε * S z)
    (n : ℕ) (x : Plane) {C : ℝ}
    (hSbound : ∀ θ : Plane, ‖iteratedFDeriv ℝ n (fun y => S (θ, y)) x‖ ≤ C)
    (θ : Plane) :
    ‖iteratedFDeriv ℝ n (fun y => A (θ, y) - angularMean (fun α => A (α, y))) x‖ ≤
      |ε| * (2 * C) := by
  have heq : (fun y => A (θ, y) - angularMean (fun α => A (α, y))) =
      fun y => ε * (S (θ, y) - angularMean (fun α => S (α, y))) := by
    funext y
    simp_rw [hA]
    rw [angularMean_add (f := fun _ => m y) (g := fun α => ε * S (α, y)) continuous_const
      (continuous_const.mul (hS.continuous.comp (continuous_id.prodMk continuous_const))),
      angularMean_const, angularMean_const_mul]
    ring
  rw [heq]
  change ‖iteratedFDeriv ℝ n (fun y =>
    ε • (S (θ, y) - angularMean (fun α => S (α, y)))) x‖ ≤ _
  have hs := (slice_smooth hS θ).sub (contDiff_inward_angularMean hS)
  rw [iteratedFDeriv_const_smul_apply' (hs.contDiffAt.of_le (by simp)), norm_smul,
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left
    (norm_iteratedFDeriv_inward_centered_le hS n x hSbound θ) (abs_nonneg _)


/-- The heat-trace interval is stable under an explicit error smaller than
one quarter of the lower envelope margin. -/
theorem inward_initial_gamma_bounds_of_error_le
    {G R : ℝ × Phase → ℝ} {Q : Phase → ℝ} {H₀ lam : Plane → ℝ}
    {J ε c ℓ Gb M cmin cmax E : ℝ} {N Λ : ℕ} {y : Plane}
    (hN : 1 ≤ N) (hΛ : (4 : ℝ) ≤ Λ) (hcmin : 0 < cmin)
    (hlarge : 40 * (245760 : ℝ) ^ 2 * M / cmin ≤ Λ)
    (hlam : ContDiff ℝ ∞ lam) (hval : |lam y| ≤ 1)
    (hx : |fderiv ℝ lam y (1, 0)| ≤ M) (hy : |fderiv ℝ lam y (0, 1)| ≤ M)
    (hε : ε ≠ 0)
    (hG : ContDiff ℝ 2 G) (hR : ContDiff ℝ 1 R) (hQ : ContDiff ℝ 2 Q)
    (hH : ContDiff ℝ 2 (inwardInitialCorrector ε c N Λ R Q))
    (hGR : ∀ z, R z = 2 * fderiv ℝ G z (1, 0))
    (hQp : InwardPhasePeriodic Q)
    (hRp : ∀ κ, InwardPhasePeriodic (fun z => R (κ, z)))
    (hGp : ∀ κ, InwardPhasePeriodic (fun z => G (κ, z)))
    (hU : ∀ θ, R (inwardInitialHeight ε c N Λ R Q (θ, y), (θ, y)) ≠ 0)
    (hH₀ : ContDiff ℝ 2 H₀)
    (hP : ContDiff ℝ 2 (fun x => angularMean (fun θ =>
      G (inwardInitialHeight ε c N Λ R Q (θ, x), (θ, x)))))
    (hQform : ∀ x, (fun θ => Q (θ, x)) =
      angularPotential N (245760 * lam x / ((Λ : ℝ) ^ 2 * (N : ℝ))))
    {H : ℝ → UnitSphere → ℝ} {F : Space → ℝ} {z : UnitSphere}
    (hchart : inwardRoundLaplacian J 1 H₀ y (1, 0) (0, 1) y =
      (J ^ 2)⁻¹ * sphereLaplacian (H 1) z)
    (hbase : -(cmax / ((Λ : ℝ) ^ 2 * (N : ℝ))) ≤
      2 * ℓ + angularEnvelopeFunctional N Λ (lam y) + F (z : Space) / 2)
    (hsign : 2 * ℓ + angularEnvelopeFunctional N Λ (lam y) + F (z : Space) / 2 ≤
      -(cmin / ((Λ : ℝ) ^ 2 * (N : ℝ))))
    (htrace : |F (z : Space) - (J ^ 2)⁻¹ * sphereLaplacian (H 1) z| ≤ E)
    (hsmall : E / 2 ≤ cmin / (4 * (Λ : ℝ) ^ 2 * (N : ℝ))) :
    let P := fun x => angularMean (fun θ => G (inwardInitialHeight ε c N Λ R Q (θ, x), (θ, x))) -
      (Gb + ε ^ 2 * (H₀ x + c / 2))
    let δ := inwardInitialGraphMeanError J ε c ℓ N Λ G R Q y +
      inwardRoundLaplacian J 1 P y (1, 0) (0, 1) y / (2 * ε ^ 2)
    |δ| ≤ cmin / (4 * (Λ : ℝ) ^ 2 * (N : ℝ)) →
    cmin / (4 * (Λ : ℝ) ^ 2 * (N : ℝ)) ≤ inwardInitialGamma J ε c N Λ R Q y ∧
      inwardInitialGamma J ε c N Λ R Q y ≤
        (cmax + 3 * cmin / 4) / ((Λ : ℝ) ^ 2 * (N : ℝ)) := by
  intro P δ hδ
  have h := inward_initial_gamma_add_error_bounds_of_heat_trace (Gb := Gb)
    hN hΛ hcmin hlarge hlam hval hx hy hε hG hR hQ hH hGR hQp
    (inwardInitialCorrector_periodic ε c N Λ R Q) hRp hGp hU hH₀ hP
    hQform hchart hbase hsign htrace hsmall
  change _ ≤ inwardInitialGamma J ε c N Λ R Q y + δ ∧
    inwardInitialGamma J ε c N Λ R Q y + δ ≤ _ at h
  obtain ⟨hl, hu⟩ := abs_le.mp hδ
  have h₁ : cmin / (2 * (Λ : ℝ) ^ 2 * (N : ℝ)) =
      2 * (cmin / (4 * (Λ : ℝ) ^ 2 * (N : ℝ))) := by ring
  have h₂ : (cmax + 3 * cmin / 4) / ((Λ : ℝ) ^ 2 * (N : ℝ)) =
      (cmax + cmin / 2) / ((Λ : ℝ) ^ 2 * (N : ℝ)) +
        cmin / (4 * (Λ : ℝ) ^ 2 * (N : ℝ)) := by ring
  rw [h₁] at h
  rw [h₂]
  exact ⟨by linarith only [h.1, hu], by linarith only [h.2, hl]⟩


/-- After the cubic correction, the normal product error uses the centered
normalized tilt and the radius trace of the normal velocity. -/
theorem norm_iteratedFDeriv_inward_initial_normal_error_le
    {R : ℝ × Phase → ℝ} {Q Z S L : Phase → ℝ} {m : Plane → ℝ}
    {J ε c : ℝ} {N Λ : ℕ} (hε : 0 < ε)
    (hm : ContDiff ℝ ∞ m) (hS : ContDiff ℝ ∞ S) (hL : ContDiff ℝ ∞ L)
    (hR : ContDiff ℝ ∞ R) (hQ : ContDiff ℝ ∞ Q)
    (hH : ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q))
    (hZ : ContDiff ℝ ∞ Z) (hZm : ∀ y, angularMean (fun θ => Z (θ, y)) = 0)
    (n : ℕ) (x : Plane) {C₀ C₁ C₂ D M : ℝ} :
    let B := inwardInitialHeight ε c N Λ R Q
    let U₁ := fun z => fderiv ℝ R (B z, z) (1, 0)
    let A := fun z => inwardInitialRoundTilt J ε c N Λ R Q z / ε ^ 2
    (∀ z, A z = m z.2 + ε * S z - (J ^ 2)⁻¹ * L z) →
    (∀ k ≤ n, ‖iteratedFDeriv ℝ k m x‖ ≤ C₀) →
    (∀ k ≤ n, ∀ θ : Plane, ‖iteratedFDeriv ℝ k (fun y => S (θ, y)) x‖ ≤ C₁) →
    (∀ k ≤ n, ∀ θ : Plane, ‖iteratedFDeriv ℝ k (fun y => L (θ, y)) x‖ ≤ C₂) →
    (∀ k ≤ n, ∀ θ : Plane, ‖iteratedFDeriv ℝ k (fun y => U₁ (θ, y)) x‖ ≤ D) →
    (∀ k ≤ n, ∀ θ : Plane, ‖iteratedFDeriv ℝ k (fun y =>
      U₁ (θ, y) - (-1 + Z (θ, y))) x‖ ≤ M * ε) →
    ‖iteratedFDeriv ℝ n (fun y =>
      angularMean (fun θ => inwardInitialRoundTilt J ε c N Λ R Q (θ, y) * U₁ (θ, y)) /
        ε ^ 2 - inwardInitialGamma J ε c N Λ R Q y) x‖ ≤
      (2 : ℝ) ^ n *
        (2 * (ε * C₁ + (J ^ 2)⁻¹ * C₂) * D +
        (C₀ + (ε * C₁ + (J ^ 2)⁻¹ * C₂)) * (M * ε)) := by
  intro B U₁ A hA hb₀ hb₁ hb₂ hb₃ hb₄
  let P : Phase → ℝ := fun z => ε * S z - (J ^ 2)⁻¹ * L z
  have hP : ContDiff ℝ ∞ P := (contDiff_const.mul hS).sub (contDiff_const.mul hL)
  have hU₁ : ContDiff ℝ ∞ U₁ := by
    have hB : ContDiff ℝ ∞ B :=
      (contDiff_const.add (contDiff_const.mul (hQ.add contDiff_const))).add
        (contDiff_const.mul hH)
    exact ((hR.fderiv_right (by simp)).comp (hB.prodMk contDiff_id)).clm_apply contDiff_const
  have hAeq : A = fun z => m z.2 + P z := funext fun z => by simpa only [P, add_sub_assoc] using hA z
  have hAs : ContDiff ℝ ∞ A := hAeq.symm ▸ ((phase_slow_smooth hm).add hP)
  have hj : 0 ≤ (J ^ 2)⁻¹ := by positivity
  have hPj (θ : Plane) : jets n x (fun y => P (θ, y))
      (ε * C₁ + (J ^ 2)⁻¹ * C₂) := by
    have h₁ : jets n x (fun y => S (θ, y)) C₁ :=
      ⟨slice_smooth hS θ, fun i hi => hb₁ i hi θ⟩
    have h₂ : jets n x (fun y => L (θ, y)) C₂ :=
      ⟨slice_smooth hL θ, fun i hi => hb₂ i hi θ⟩
    have h := (h₁.const_mul ε).sub (h₂.const_mul ((J ^ 2 : ℝ)⁻¹))
    rw [abs_of_pos hε, abs_of_nonneg hj] at h
    exact h
  have hAj (θ : Plane) : jets n x (fun y => A (θ, y))
      (C₀ + (ε * C₁ + (J ^ 2)⁻¹ * C₂)) := by
    rw [hAeq]
    exact (show jets n x m C₀ from ⟨hm, hb₀⟩).add (hPj θ)
  have hcent (k : ℕ) (hk : k ≤ n) (θ : Plane) :
      ‖iteratedFDeriv ℝ k (fun y => A (θ, y) - angularMean (fun α => A (α, y))) x‖ ≤
        2 * (ε * C₁ + (J ^ 2)⁻¹ * C₂) := by
    simpa only [abs_one, one_mul] using
      norm_iteratedFDeriv_inward_centered_tilt_le (ε := 1) (m := m) hP
        (fun z => by rw [hAeq]; simp only [one_mul]) k x (fun α => (hPj α).2 k hk) θ
  have heq : (fun y =>
      angularMean (fun θ => inwardInitialRoundTilt J ε c N Λ R Q (θ, y) * U₁ (θ, y)) /
        ε ^ 2 - inwardInitialGamma J ε c N Λ R Q y) =
      fun y => angularMean (fun θ => A (θ, y) * U₁ (θ, y)) +
        angularMean (fun θ => A (θ, y)) := by
    funext y
    unfold inwardInitialGamma
    simp only [A, div_eq_mul_inv]
    simp_rw [show ∀ a b : ℝ, a * (ε ^ 2)⁻¹ * b = (ε ^ 2)⁻¹ * (a * b) from
      fun a b => by ring, mul_comm _ ((ε ^ 2)⁻¹), angularMean_const_mul, sub_neg_eq_add]
  rw [heq]
  exact norm_iteratedFDeriv_inward_normal_error_le hAs hU₁ hZ hZm n x
    (fun k hk θ => (hAj θ).2 k hk) hb₃ hcent hb₄

/-- The order-four tail of the angular flux on the actual cubic graph. -/
@[expose] noncomputable def inwardInitialFluxTail
    (ε c : ℝ) (N Λ : ℕ) (R : ℝ × Phase → ℝ) (Q : Phase → ℝ)
    (v w : Plane) (z : Phase) : ℝ :=
  let H := inwardInitialCorrector ε c N Λ R Q
  let B := inwardInitialHeight ε c N Λ R Q
  let q := fderiv ℝ Q z (angularTime N, 0)
  let W := (R (B z, z) - 1 - ε * q) / ε ^ 2
  let K := fderiv ℝ Q z (v, 0)
  let S := fderiv ℝ Q z (0, w) + fderiv ℝ H z (v, ε • w)
  q * S + W * (K + ε * S)

/-- The normalized directional divergence of the actual flux has an explicit
first-order remainder obtained by differentiating the order-four tail. -/
theorem inward_initial_flux_derivative_sub_leading_eq
    {ε c : ℝ} {N Λ : ℕ} (hε : ε ≠ 0)
    {Q : Phase → ℝ} {R : ℝ × Phase → ℝ}
    (hR : ContDiff ℝ ∞ R) (hQ : ContDiff ℝ ∞ Q)
    (hH : ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q))
    (hQp : InwardPhasePeriodic Q)
    (hQm : ∀ y, angularMean (fun θ => Q (θ, y)) = 0)
    (hHm : ∀ y, angularMean (fun θ => inwardInitialCorrector ε c N Λ R Q (θ, y)) = 0)
    (y v w a : Plane) :
    let B := inwardInitialHeight ε c N Λ R Q
    let U := fun z => R (B z, z)
    let V := fun x => angularMean (fun θ => U (θ, x) * fderiv ℝ B (θ, x) (v, ε • w))
    let V₀ := fun x => angularMean (fun θ => fderiv ℝ Q (θ, x) (angularTime N, 0) *
      fderiv ℝ Q (θ, x) (v, 0))
    let V₁ := fun x => angularMean (fun θ => inwardInitialFluxTail ε c N Λ R Q v w (θ, x))
    fderiv ℝ V y a / ε ^ 3 - fderiv ℝ V₀ y a = ε * fderiv ℝ V₁ y a := by
  intro B U V V₀ V₁
  have heq : V = fun x => ε ^ 3 * V₀ x + ε ^ 4 * V₁ x :=
    funext fun x => angularMean_inward_initial_flux_eq hε hR.continuous
      (hQ.of_le (by simp)) (hH.of_le (by simp)) hQp
      (inwardInitialCorrector_periodic ε c N Λ R Q) hQm hHm x v w
  have hQ' (b : Phase) := contDiff_inwardTraceDirectional hQ b
  have hH' (b : Phase) := contDiff_inwardTraceDirectional hH b
  have hB : ContDiff ℝ ∞ B :=
    (contDiff_const.add (contDiff_const.mul (hQ.add contDiff_const))).add
      (contDiff_const.mul hH)
  have hU : ContDiff ℝ ∞ U := hR.comp (hB.prodMk contDiff_id)
  have hW : ContDiff ℝ ∞ (fun z => (U z - 1 -
      ε * inwardTraceDirectional (angularTime N, 0) Q z) / ε ^ 2) :=
    ((hU.sub contDiff_const).sub (contDiff_const.mul (hQ' _))).div_const _
  have hS := (hQ' (0, w)).add (hH' (v, ε • w))
  have h₀ : ContDiff ℝ ∞ V₀ := contDiff_inward_angularMean ((hQ' _).mul (hQ' _))
  have h₁ : ContDiff ℝ ∞ V₁ := contDiff_inward_angularMean
    (((hQ' _).mul hS).add (hW.mul ((hQ' _).add (contDiff_const.mul hS))))
  have hd₀ := (h₀.differentiable (by simp) y).hasFDerivAt
  have hd₁ := (h₁.differentiable (by simp) y).hasFDerivAt
  have hd := (hd₀.const_mul (ε ^ 3)).add (hd₁.const_mul (ε ^ 4))
  change HasFDerivAt (fun x => ε ^ 3 * V₀ x + ε ^ 4 * V₁ x) _ y at hd
  rw [heq, hd.fderiv]
  change (ε ^ 3 * fderiv ℝ V₀ y a + ε ^ 4 * fderiv ℝ V₁ y a) / ε ^ 3 -
    fderiv ℝ V₀ y a = _
  field_simp [hε]
  ring


/-- A displaced graph inherits the slow jet bounds of the radial segment,
with the exact factor used in the displacement. -/
theorem norm_iteratedFDeriv_inward_segment_sub_le {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] {R : ℝ × X → ℝ} {a b : X → ℝ}
    {δ : ℝ} (hR : ContDiff ℝ ∞ R) (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    (n : ℕ) (x : X) {C : ℝ}
    (hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ n (fun y => a y * fderiv ℝ R (b y + t * (δ * a y), y) (1, 0)) x‖ ≤ C) :
    ‖iteratedFDeriv ℝ n (fun y => R (b y + δ * a y, y) - R (b y, y)) x‖ ≤ |δ| * C := by
  by_cases hδ : δ = 0
  · simp only [hδ, zero_mul, add_zero, sub_self, abs_zero]
    change ‖iteratedFDeriv ℝ n (0 : X → ℝ) x‖ ≤ 0
    rw [iteratedFDeriv_zero, Pi.zero_apply, norm_zero]
  let F := fun (p : X × ℝ) =>
    a p.1 * fderiv ℝ R (b p.1 + p.2 * (δ * a p.1), p.1) (1, 0)
  have hpath : ContDiff ℝ ∞ (fun p : X × ℝ => (b p.1 + p.2 * (δ * a p.1), p.1)) :=
    ((hb.comp contDiff_fst).add (contDiff_snd.mul (contDiff_const.mul
      (ha.comp contDiff_fst)))).prodMk contDiff_fst
  have hF : ContDiff ℝ ∞ F := (ha.comp contDiff_fst).mul
    (((hR.fderiv_right (by simp)).comp hpath).clm_apply contDiff_const)
  let I := fun y => ∫ t in (0 : ℝ)..1, F (y, t)
  have hI : ContDiff ℝ ∞ I := by
    rw [← contDiffOn_univ]
    exact contDiffOn_unit_intervalIntegral (F := fun y t => F (y, t))
      convex_univ uniqueDiffOn_univ hF.contDiffOn
  have hIbound : ‖iteratedFDeriv ℝ n I x‖ ≤ C := by
    have hi := iteratedFDerivWithin_unit_intervalIntegral (F := fun y t => F (y, t))
      convex_univ uniqueDiffOn_univ hF.contDiffOn n (Set.mem_univ x)
    simp only [iteratedFDerivWithin_univ] at hi
    rw [show I = (fun y => ∫ t in (0 : ℝ)..1, F (y, t)) from rfl, hi]
    simpa only [sub_zero, abs_one, mul_one] using
      (intervalIntegral.norm_integral_le_of_norm_le_const
        (f := fun t => iteratedFDeriv ℝ n (fun y => F (y, t)) x) (C := C)
        (a := 0) (b := 1) (fun t ht => hseg t
          (Set.Ioc_subset_Icc_self (by simpa only [Set.uIoc_of_le zero_le_one] using ht))))
  have heq : (fun y => R (b y + δ * a y, y) - R (b y, y)) = fun y => δ * I y := by
    funext y
    have hslice : ContDiff ℝ ∞ (fun r => R (r, y)) :=
      hR.comp (contDiff_id.prodMk contDiff_const)
    have hder (r : ℝ) : deriv (fun s => R (s, y)) r = fderiv ℝ R (r, y) (1, 0) := by
      have hl : HasDerivAt (fun s : ℝ => (s, y)) ((1 : ℝ), (0 : X)) r :=
        (hasDerivAt_id r).prodMk (hasDerivAt_const r y)
      exact ((hR.differentiable (by simp) (r, y)).hasFDerivAt.comp_hasDerivAt r hl).deriv
    have hi := inward_trace_sub_div_eq_integral (b := b y) (A := a y) hδ hslice
    simp_rw [hder] at hi
    exact ((div_eq_iff hδ).mp hi).trans (mul_comm _ _)
  rw [heq]
  change ‖iteratedFDeriv ℝ n (fun y => δ • I y) x‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (hI.contDiffAt.of_le (by simp)), norm_smul,
    Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left hIbound (abs_nonneg _)

/-- The physical mixed jet of the within velocity at an interior point is
the mixed jet of its smooth continuation, with the same normalization. -/
theorem inwardPhysicalJet_velocity_eq_iteratedFDeriv
    {a ε : ℝ} {G R : ℝ × Phase → ℝ} (hG : ContDiff ℝ ∞ G)
    (hGR : ∀ z, R z = 2 * fderiv ℝ G z (1, 0))
    {z : ℝ × Phase} (hz : a < z.1) (r n : ℕ) (v : Fin n → Phase) :
    ε ^ (r + 1) * iteratedFDeriv ℝ (n + r) R z
        (Fin.append (fun i => (0, v i)) (fun _ : Fin r => (1, 0))) =
      2 * inwardPhysicalJet a ε (r + 1) G z v := by
  have hdom : ∀ {p : ℝ × Phase}, a < p.1 →
      Set.Ici a ×ˢ (Set.univ : Set Phase) ∈ nhds p :=
    fun hp => prod_mem_nhds (Ici_mem_nhds hp) Filter.univ_mem
  have hopen : IsOpen {p : ℝ × Phase | a < p.1} := isOpen_lt continuous_const continuous_fst
  have he : inwardGraphRadial a G =ᶠ[nhds z] R := by
    filter_upwards [hopen.mem_nhds hz] with p hp
    rw [inwardGraphRadial, hGR, fderivWithin_of_mem_nhds (hdom hp)]
  have h := mul_inwardPhysicalJet_velocity (a := a) (ε := ε) hG.contDiffOn hz.le r v
  unfold inwardPhysicalJet at h
  have hset := Filter.eventuallyEqSet_univ.mpr (hdom hz)
  rw [iteratedFDerivWithin_congr_set hset, iteratedFDerivWithin_univ,
    (he.iteratedFDeriv (𝕜 := ℝ) (n + r)).eq_of_nhds] at h
  rw [pow_succ, mul_comm (ε ^ r) ε, mul_assoc]
  have hs := inwardPhysicalJet_eq_pow_mul (a := a) (ε := ε) R z r v
  unfold inwardPhysicalJet at hs
  rw [iteratedFDerivWithin_congr_set hset, iteratedFDerivWithin_univ] at hs
  rw [← hs]
  exact h

/-- The actual normal velocity trace on the cubic graph differs from its
radius-one leading coefficient by order epsilon in each slow derivative. -/
theorem norm_iteratedFDeriv_inward_initial_normal_trace_le
    {R : ℝ × Phase → ℝ} {Q Z : Phase → ℝ} {ε c : ℝ} {N Λ : ℕ}
    (hε : 0 < ε) (hR : ContDiff ℝ ∞ R) (hQ : ContDiff ℝ ∞ Q)
    (hH : ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q))
    (hZ : ContDiff ℝ ∞ Z) (n : ℕ) (x θ : Plane) {C M : ℝ} :
    let A := fun z => Q z + c + ε * inwardInitialCorrector ε c N Λ R Q z
    let R₁ := fun p : ℝ × Phase => fderiv ℝ R p (1, 0)
    (‖iteratedFDeriv ℝ n (fun y => R₁ (1, (θ, y)) - (-1 + Z (θ, y))) x‖ ≤ C * ε) →
    (∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ n (fun y => A (θ, y) *
        fderiv ℝ R₁ (1 + t * (ε ^ 2 * A (θ, y)), (θ, y)) (1, 0)) x‖ ≤ M / ε) →
    ‖iteratedFDeriv ℝ n (fun y =>
      R₁ (inwardInitialHeight ε c N Λ R Q (θ, y), (θ, y)) - (-1 + Z (θ, y))) x‖ ≤
      (C + M) * ε := by
  intro A R₁ ht hs
  let Rθ : ℝ × Plane → ℝ := fun p => R₁ (p.1, (θ, p.2))
  have hR₁ : ContDiff ℝ ∞ R₁ := contDiff_inwardTraceDirectional hR (1, 0)
  have hRθ : ContDiff ℝ ∞ Rθ :=
    hR₁.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
  have hA : ContDiff ℝ ∞ A := (hQ.add contDiff_const).add (contDiff_const.mul hH)
  have hd (p : ℝ × Plane) : fderiv ℝ Rθ p (1, 0) =
      fderiv ℝ R₁ (p.1, (θ, p.2)) (1, 0) := by
    let L : ℝ × Plane →L[ℝ] ℝ × Phase := (ContinuousLinearMap.fst ℝ ℝ Plane).prod
      ((0 : ℝ × Plane →L[ℝ] Plane).prod (ContinuousLinearMap.snd ℝ ℝ Plane))
    have hp : HasFDerivAt (fun a : ℝ × Plane => (a.1, (θ, a.2))) L p :=
      hasFDerivAt_fst.prodMk ((hasFDerivAt_const θ p).prodMk hasFDerivAt_snd)
    have hd' : HasFDerivAt Rθ ((fderiv ℝ R₁ (p.1, (θ, p.2))).comp L) p := by
      change HasFDerivAt (R₁ ∘ fun a : ℝ × Plane => (a.1, (θ, a.2))) _ p
      exact (hR₁.differentiable (by simp) (p.1, (θ, p.2))).hasFDerivAt.comp p hp
    rw [hd'.fderiv]
    change fderiv ℝ R₁ (p.1, (θ, p.2)) (L (1, 0)) = _
    have hL : L (1, 0) = (1, 0) := by simp [L]
    rw [hL]
  have hg := norm_iteratedFDeriv_inward_segment_sub_le (δ := ε ^ 2) hRθ
    (slice_smooth hA θ) (b := fun _ => 1) contDiff_const n x
    (fun t ht => by simpa only [hd] using hs t ht)
  have h₁ : ContDiff ℝ ∞ (fun y => Rθ (1 + ε ^ 2 * A (θ, y), y) - Rθ (1, y)) :=
    (hRθ.comp ((contDiff_const.add (contDiff_const.mul (slice_smooth hA θ))).prodMk
      contDiff_id)).sub (hRθ.comp (contDiff_const.prodMk contDiff_id))
  have h₂ : ContDiff ℝ ∞ (fun y => Rθ (1, y) - (-1 + Z (θ, y))) :=
    (hRθ.comp (contDiff_const.prodMk contDiff_id)).sub
      (contDiff_const.add (slice_smooth hZ θ))
  have hsplit : (fun y => R₁ (inwardInitialHeight ε c N Λ R Q (θ, y), (θ, y)) -
      (-1 + Z (θ, y))) =
      fun y => (Rθ (1 + ε ^ 2 * A (θ, y), y) - Rθ (1, y)) +
        (Rθ (1, y) - (-1 + Z (θ, y))) := by
    funext y
    have hb : inwardInitialHeight ε c N Λ R Q (θ, y) = 1 + ε ^ 2 * A (θ, y) := by
      unfold inwardInitialHeight A
      ring
    rw [hb]
    dsimp only [Rθ]
    ring
  rw [hsplit, fun_iteratedFDeriv_add (h₁.of_le (by simp)) (h₂.of_le (by simp))]
  refine (norm_add_le _ _).trans ((add_le_add hg ht).trans_eq ?_)
  rw [abs_of_pos (pow_pos hε _)]
  field_simp [hε.ne']
  ring


/-- The difference between the actual second velocity coefficient and the
one used in the leading Hessian term. Its only centered term is the
normalized round tilt plus the signed angular mean. -/
theorem inward_initial_velocity_quadratic_error_eq
    {J ε c : ℝ} {N Λ : ℕ} (hε : ε ≠ 0)
    {Q : Phase → ℝ} {R : ℝ × Phase → ℝ}
    (hQ : ContDiff ℝ 2 Q) (hH : ContDiff ℝ 2 (inwardInitialCorrector ε c N Λ R Q))
    (z : Phase) (hU : R (inwardInitialHeight ε c N Λ R Q z, z) ≠ 0) :
    let H := inwardInitialCorrector ε c N Λ R Q
    let U := R (inwardInitialHeight ε c N Λ R Q z, z)
    let q := fderiv ℝ Q z (angularTime N, 0)
    let v₁ := angularX N Λ
    let v₂ := angularY N Λ
    let Y₁ : Phase := (v₁, ε • (1, 0))
    let Y₂ : Phase := (v₂, ε • (0, 1))
    let Yᵣ : Phase := (z.2.1 • v₁ + z.2.2 • v₂, ε • z.2)
    let S (v : Phase) := fderiv ℝ Q z v + ε * fderiv ℝ H z v
    let A := inwardInitialRoundTilt J ε c N Λ R Q z / ε ^ 2
    let Γ := inwardInitialGamma J ε c N Λ R Q z.2
    let g₁ := fderiv ℝ Q z (v₁, 0)
    let g₂ := fderiv ℝ Q z (v₂, 0)
    let k₁ := fderiv ℝ Q z (0, (1, 0)) + fderiv ℝ H z Y₁
    let k₂ := fderiv ℝ Q z (0, (0, 1)) + fderiv ℝ H z Y₂
    let a := Q z + c + ε * H z - fderiv ℝ H z (angularTime N, 0) +
      (S Y₁ ^ 2 + S Y₂ ^ 2 - (J ^ 2)⁻¹ * S Yᵣ ^ 2) / 4 - A
    (U - 1 - ε * q) / ε ^ 2 -
      (q ^ 2 - Q z + fderiv ℝ H z (angularTime N, 0) -
        (g₁ ^ 2 + g₂ ^ 2) / 4 - (c + Γ)) =
      A + Γ + ε * (-H z - (k₁ * (S Y₁ + g₁) + k₂ * (S Y₂ + g₂)) / 4 +
        U * (q ^ 3 - 2 * q * a - ε * (q ^ 2 - a) * a)) + (J ^ 2)⁻¹ * S Yᵣ ^ 2 / 4 := by
  intro H U q v₁ v₂ Y₁ Y₂ Yᵣ S A Γ g₁ g₂ k₁ k₂ a
  have hd (v w : Plane) :
      fderiv ℝ Q z (v, ε • w) = fderiv ℝ Q z (v, 0) + ε * fderiv ℝ Q z (0, w) := by
    rw [show ((v, ε • w) : Phase) = (v, 0) + ε • (0, w) by simp, map_add, map_smul, smul_eq_mul]
  have h₁ : S Y₁ = g₁ + ε * k₁ := by
    dsimp only [S, Y₁, g₁, k₁]
    rw [hd]
    ring
  have h₂ : S Y₂ = g₂ + ε * k₂ := by
    dsimp only [S, Y₂, g₂, k₂]
    rw [hd]
    ring
  have h := inward_initial_velocity_eq (J := J) hε hQ hH z hU
  change U = 1 + ε * q + ε ^ 2 * (q ^ 2 - a) +
    ε ^ 3 * U * (q ^ 3 - 2 * q * a - ε * (q ^ 2 - a) * a) at h
  have hW : (U - 1 - ε * q) / ε ^ 2 =
      q ^ 2 - a + ε * (U * (q ^ 3 - 2 * q * a - ε * (q ^ 2 - a) * a)) := by
    apply (div_eq_iff (pow_ne_zero 2 hε)).2
    linear_combination h
  rw [hW]
  have ha : a = Q z + c + ε * H z - fderiv ℝ H z (angularTime N, 0) +
      ((g₁ + ε * k₁) ^ 2 + (g₂ + ε * k₂) ^ 2 - (J ^ 2)⁻¹ * S Yᵣ ^ 2) / 4 - A := by
    dsimp only [a]
    rw [h₁, h₂]
  rw [h₁, h₂, ha]
  ring


/-- The corrected tilt with the cubic displacement written as an exact velocity
difference. Keeping the displacement quotient explicit isolates its radial data. -/
theorem inward_initial_round_tilt_div_sq_eq_velocity_difference
    {ε c J : ℝ} {N Λ : ℕ} (hε : ε ≠ 0) (hN : 0 < N)
    {R : ℝ × Phase → ℝ} {Q : Phase → ℝ}
    (hR : ContDiff ℝ ∞ R) (hQ : ContDiff ℝ ∞ Q)
    (hH : Differentiable ℝ (inwardInitialCorrector ε c N Λ R Q))
    (hU₀ : ∀ z, R (1 + ε ^ 2 * (Q z + c), z) ≠ 0)
    (z : Phase) (hU : R (inwardInitialHeight ε c N Λ R Q z, z) ≠ 0) :
    let T := inwardQuadraticNormalizedTilt ε c (10 * N) Λ
      (fun p => R (p.1, (p.2.2, p.2.1))) (fun p => Q (p.2, p.1))
    (∀ t, Function.Periodic (fun s => T (z.2, s, t)) (2 * Real.pi)) →
    (∀ s, Function.Periodic (fun t => T (z.2, s, t)) (2 * Real.pi)) →
    let H := inwardInitialCorrector ε c N Λ R Q
    let b := 1 + ε ^ 2 * (Q z + c)
    let U₀ := R (b, z)
    let U := R (inwardInitialHeight ε c N Λ R Q z, z)
    let v₁ : Phase := (angularX N Λ, ε • (1, 0))
    let v₂ : Phase := (angularY N Λ, ε • (0, 1))
    let vᵣ : Phase := (z.2.1 • angularX N Λ + z.2.2 • angularY N Λ, ε • z.2)
    let g := (fderiv ℝ Q z v₁, fderiv ℝ Q z v₂)
    let k := (fderiv ℝ H z v₁, fderiv ℝ H z v₂)
    inwardInitialRoundTilt J ε c N Λ R Q z / ε ^ 2 =
      angularMean (fun θ => T (z.2, θ)) +
      ε * (H z + planarDot g k / 2 + ε * planarNormSq k / 4 + ((U - U₀) / ε ^ 3) / (U₀ * U)) -
      (J ^ 2)⁻¹ * (fderiv ℝ Q z vᵣ + ε * fderiv ℝ H z vᵣ) ^ 2 / 4 := by
  intro T hp₁ hp₂ H b U₀ U v₁ v₂ vᵣ g k
  have h := inward_initial_round_tilt_div_sq_eq (J := J) hε hN hR hQ hH hU₀ z hU hp₁ hp₂
  dsimp only at h
  have hr : ContDiff ℝ ∞ (fun r : ℝ => R (r, z)) :=
    hR.comp (contDiff_id.prodMk contDiff_const)
  have hshift := inward_trace_sub_div_eq_integral (b := b) (A := H z) (pow_ne_zero 3 hε) hr
  change (U - U₀) / ε ^ 3 = _ at hshift
  rw [hshift]
  exact h

/-- Slow derivatives of the tail of the initial flux are bounded by the jets
of the incident derivatives, corrected slopes, and actual velocity coefficient. -/
theorem norm_iteratedFDeriv_inward_initial_flux_tail_le
    {ε c : ℝ} {N Λ : ℕ} {Q : Phase → ℝ} {R : ℝ × Phase → ℝ}
    (hR : ContDiff ℝ ∞ R) (hQ : ContDiff ℝ ∞ Q)
    (hH : ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q))
    (n : ℕ) (x v w : Plane) {Cq CK CS CW : ℝ} :
    let H := inwardInitialCorrector ε c N Λ R Q
    let B := inwardInitialHeight ε c N Λ R Q
    let q := fun z => fderiv ℝ Q z (angularTime N, 0)
    let K := fun z => fderiv ℝ Q z (v, 0)
    let S := fun z => fderiv ℝ Q z (0, w) + fderiv ℝ H z (v, ε • w)
    let W := fun z => (R (B z, z) - 1 - ε * q z) / ε ^ 2
    (∀ i ≤ n, ∀ θ : Plane, ‖iteratedFDeriv ℝ i (fun y => q (θ, y)) x‖ ≤ Cq) →
    (∀ i ≤ n, ∀ θ : Plane, ‖iteratedFDeriv ℝ i (fun y => K (θ, y)) x‖ ≤ CK) →
    (∀ i ≤ n, ∀ θ : Plane, ‖iteratedFDeriv ℝ i (fun y => S (θ, y)) x‖ ≤ CS) →
    (∀ i ≤ n, ∀ θ : Plane, ‖iteratedFDeriv ℝ i (fun y => W (θ, y)) x‖ ≤ CW) →
    ‖iteratedFDeriv ℝ n (fun y =>
      angularMean (fun θ => inwardInitialFluxTail ε c N Λ R Q v w (θ, y))) x‖ ≤
      (2 : ℝ) ^ n * (Cq * CS + CW * (CK + |ε| * CS)) := by
  intro H B q K S W hq hK hS hW
  have hqs : ContDiff ℝ ∞ q := contDiff_inwardTraceDirectional hQ _
  have hKs : ContDiff ℝ ∞ K := contDiff_inwardTraceDirectional hQ _
  have hSs : ContDiff ℝ ∞ S := (contDiff_inwardTraceDirectional hQ _).add
    (contDiff_inwardTraceDirectional hH _)
  have hBs : ContDiff ℝ ∞ B :=
    (contDiff_const.add (contDiff_const.mul (hQ.add contDiff_const))).add
      (contDiff_const.mul hH)
  have hWs : ContDiff ℝ ∞ W :=
    ((((hR.comp (hBs.prodMk contDiff_id)).sub contDiff_const).sub
      (contDiff_const.mul hqs))).div_const _
  have hT : ContDiff ℝ ∞ (inwardInitialFluxTail ε c N Λ R Q v w) :=
    (hqs.mul hSs).add (hWs.mul (hKs.add (contDiff_const.mul hSs)))
  have hbound (θ : Plane) : jets n x (fun y => inwardInitialFluxTail ε c N Λ R Q v w (θ, y))
      ((2 : ℝ) ^ n * (Cq * CS + CW * (CK + |ε| * CS))) := by
    have hqj : jets n x (fun y => q (θ, y)) Cq := ⟨slice_smooth hqs θ, fun i hi => hq i hi θ⟩
    have hKj : jets n x (fun y => K (θ, y)) CK := ⟨slice_smooth hKs θ, fun i hi => hK i hi θ⟩
    have hSj : jets n x (fun y => S (θ, y)) CS := ⟨slice_smooth hSs θ, fun i hi => hS i hi θ⟩
    have hWj : jets n x (fun y => W (θ, y)) CW := ⟨slice_smooth hWs θ, fun i hi => hW i hi θ⟩
    rw [mul_add]
    exact (hqj.mul hSj).add (hWj.mul (hKj.add (hSj.const_mul ε)))
  exact (jets.mean hT hbound).2 n le_rfl


/-- The two factors of the normalized Hessian error can be read off before
taking slow derivatives. The first factor uses the difference of second
velocity coefficients. The other terms have an explicit extra epsilon. -/
theorem inward_initial_graphSecond_sub_leading_eq
    {ε c : ℝ} {N Λ : ℕ} (hε : ε ≠ 0)
    {Q W₀ : Phase → ℝ} {R : ℝ × Phase → ℝ}
    (hR : ContDiff ℝ ∞ R) (hQ : ContDiff ℝ ∞ Q)
    (hH : ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q))
    (hW₀ : Continuous W₀) (hQp : InwardPhasePeriodic Q)
    (hQm : ∀ y, angularMean (fun θ => Q (θ, y)) = 0)
    (hHm : ∀ y, angularMean (fun θ => inwardInitialCorrector ε c N Λ R Q (θ, y)) = 0)
    (y v w : Plane) :
    let B := inwardInitialHeight ε c N Λ R Q
    let U := fun z => R (B z, z)
    let H := inwardInitialCorrector ε c N Λ R Q
    let q := fun z => fderiv ℝ Q z (angularTime N, 0)
    let W := fun z => (U z - 1 - ε * q z) / ε ^ 2
    let Y : Phase := (v, ε • w)
    let K := fun z => graphSecond Q z (v, 0)
    let T := fun z => 2 * fderiv ℝ (fun a => fderiv ℝ Q a (0, w)) z (v, 0) + graphSecond H z Y
    let S := fun z => graphSecond Q z (0, w)
    let D := fun z => 2 * fderiv ℝ (fun a => fderiv ℝ Q a (0, w)) z (v, 0) +
      ε * S z + graphSecond H z Y
    angularMean (fun θ => U (θ, y) * graphSecond B (θ, y) Y) / ε ^ 4 -
      angularMean (fun θ => W₀ (θ, y) * K (θ, y) + q (θ, y) * T (θ, y)) =
      angularMean (fun θ => (W (θ, y) - W₀ (θ, y)) * K (θ, y)) +
        ε * angularMean (fun θ => q (θ, y) * S (θ, y) + W (θ, y) * D (θ, y)) := by
  intro B U H q W Y K T S D
  have h := angularMean_inward_initial_graphSecond_eq hε hR.continuous
    (hQ.of_le (by simp)) (hH.of_le (by simp)) hQp
    (inwardInitialCorrector_periodic ε c N Λ R Q) hQm hHm y v w
  change angularMean (fun θ => U (θ, y) * graphSecond B (θ, y) Y) / ε ^ 4 =
    angularMean (fun θ => W (θ, y) * K (θ, y) + q (θ, y) * D (θ, y)) +
      ε * angularMean (fun θ => W (θ, y) * D (θ, y)) at h
  have hB : ContDiff ℝ ∞ B :=
    (contDiff_const.add (contDiff_const.mul (hQ.add contDiff_const))).add
      (contDiff_const.mul hH)
  have hq : ContDiff ℝ ∞ q := contDiff_inwardTraceDirectional hQ _
  have hW : ContDiff ℝ ∞ W :=
    ((((hR.comp (hB.prodMk contDiff_id)).sub contDiff_const).sub
      (contDiff_const.mul hq))).div_const _
  have hQ₂ (a b : Phase) : ContDiff ℝ ∞
      (fun z => fderiv ℝ (fun p => fderiv ℝ Q p a) z b) :=
    contDiff_inwardTraceDirectional (contDiff_inwardTraceDirectional hQ a) b
  have hT : ContDiff ℝ ∞ T :=
    (contDiff_const.mul (hQ₂ _ _)).add
      (contDiff_inwardTraceDirectional (contDiff_inwardTraceDirectional hH _) _)
  have hDc : ContDiff ℝ ∞ D :=
    ((contDiff_const.mul (hQ₂ _ _)).add (contDiff_const.mul (hQ₂ _ _))).add
      (contDiff_inwardTraceDirectional (contDiff_inwardTraceDirectional hH _) _)
  have hslice {f : Phase → ℝ} (hf : Continuous f) : Continuous (fun θ => f (θ, y)) :=
    hf.comp (continuous_id.prodMk continuous_const)
  let wK := fun θ => W (θ, y) * K (θ, y)
  let w₀K := fun θ => W₀ (θ, y) * K (θ, y)
  let qD := fun θ => q (θ, y) * D (θ, y)
  let qT := fun θ => q (θ, y) * T (θ, y)
  let qS := fun θ => q (θ, y) * S (θ, y)
  let wD := fun θ => W (θ, y) * D (θ, y)
  change angularMean (fun θ => U (θ, y) * graphSecond B (θ, y) Y) / ε ^ 4 -
    angularMean (fun θ => w₀K θ + qT θ) =
    angularMean (fun θ => (W (θ, y) - W₀ (θ, y)) * K (θ, y)) +
      ε * angularMean (fun θ => qS θ + wD θ)
  change _ = angularMean (fun θ => wK θ + qD θ) + ε * angularMean wD at h
  have hK : Continuous (fun θ => K (θ, y)) := hslice (hQ₂ _ _).continuous
  have hwK : Continuous wK := (hslice hW.continuous).mul hK
  have hw₀K : Continuous w₀K := (hslice hW₀).mul hK
  have hqD : Continuous qD := (hslice hq.continuous).mul (hslice hDc.continuous)
  have hqT : Continuous qT := (hslice hq.continuous).mul (hslice hT.continuous)
  have hqS : Continuous qS := (hslice hq.continuous).mul (hslice (hQ₂ _ _).continuous)
  have hwD : Continuous wD := (hslice hW.continuous).mul (hslice hDc.continuous)
  have hsplit : qD = fun θ => qT θ + ε * qS θ := by
    funext θ
    dsimp only [qD, qT, qS, D, T]
    ring
  have hsplit' := congrArg angularMean hsplit
  rw [angularMean_add (g := fun θ => ε * qS θ) hqT (continuous_const.mul hqS),
    angularMean_const_mul] at hsplit'
  rw [h, angularMean_add hwK hqD, angularMean_add hw₀K hqT, angularMean_add hqS hwD,
    show (fun θ => (W (θ, y) - W₀ (θ, y)) * K (θ, y)) =
      (fun θ => wK θ - w₀K θ) from funext fun θ => sub_mul _ _ _,
    angularMean_sub hwK hw₀K, hsplit']
  ring


/-- Slow jets of the actual second velocity coefficient on the corrected
graph follow from the radius-one trace and the radial segment. -/
theorem norm_iteratedFDeriv_inward_initial_velocity_coefficient_le
    {R : ℝ × Phase → ℝ} {Q : Phase → ℝ} {ε c : ℝ} {N Λ : ℕ}
    (hε : ε ≠ 0) (hR : ContDiff ℝ ∞ R) (hQ : ContDiff ℝ ∞ Q)
    (hH : ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q))
    (n : ℕ) (x θ : Plane) {K M : ℝ} :
    let q := fun z => fderiv ℝ Q z (angularTime N, 0)
    let A := fun z => Q z + c + ε * inwardInitialCorrector ε c N Λ R Q z
    (‖iteratedFDeriv ℝ n (fun y => (R (1, (θ, y)) - 1 - ε * q (θ, y)) / ε ^ 2) x‖ ≤ K) →
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ n (fun y => A (θ, y) *
      deriv (fun r => R (r, (θ, y))) (1 + t * (ε ^ 2 * A (θ, y)))) x‖ ≤ M) →
    ‖iteratedFDeriv ℝ n (fun y =>
      (R (inwardInitialHeight ε c N Λ R Q (θ, y), (θ, y)) - 1 - ε * q (θ, y)) / ε ^ 2) x‖ ≤
      K + M := by
  intro q A hK hM
  let Rθ : ℝ × Plane → ℝ := fun p => R (p.1, (θ, p.2))
  have hRθ : ContDiff ℝ ∞ Rθ :=
    hR.comp (contDiff_fst.prodMk (contDiff_const.prodMk contDiff_snd))
  have hq : ContDiff ℝ ∞ q := contDiff_inwardTraceDirectional hQ _
  have hA : ContDiff ℝ ∞ A := (hQ.add contDiff_const).add (contDiff_const.mul hH)
  have hB (y : Plane) : inwardInitialHeight ε c N Λ R Q (θ, y) = 1 + ε ^ 2 * A (θ, y) := by
    unfold inwardInitialHeight A
    ring
  have hK' : ‖iteratedFDeriv ℝ n
      (fun y => (Rθ (1, y) - (1 + ε * q (θ, y))) / ε ^ 2) x‖ ≤ K := by
    simpa only [Rθ, ← sub_sub] using hK
  simp_rw [hB, sub_sub]
  exact norm_iteratedFDeriv_inward_trace_remainder_le hε
    (fun y => A (θ, y)) (fun y => q (θ, y)) Rθ hRθ
    (slice_smooth hA θ) (slice_smooth hq θ) n x hK' hM

/-- The radial graph Hessian and its round drift retain two angular
cancellations. Even with a slow-position-dependent radial direction,
their sum divided by epsilon to the fourth has an explicit finite form. -/
theorem inward_initial_radial_hessian_div_four_eq
    {ε c : ℝ} {N Λ : ℕ} (hε : ε ≠ 0)
    {Q : Phase → ℝ} {R : ℝ × Phase → ℝ}
    (hR : Continuous R) (hQ : ContDiff ℝ 2 Q)
    (hH : ContDiff ℝ 2 (inwardInitialCorrector ε c N Λ R Q))
    (hQp : InwardPhasePeriodic Q)
    (hQm : ∀ y, angularMean (fun θ => Q (θ, y)) = 0)
    (hHm : ∀ y, angularMean (fun θ => inwardInitialCorrector ε c N Λ R Q (θ, y)) = 0)
    (y v w : Plane) :
    let B := inwardInitialHeight ε c N Λ R Q
    let U := fun z => R (B z, z)
    let H := inwardInitialCorrector ε c N Λ R Q
    let q := fun z => fderiv ℝ Q z (angularTime N, 0)
    let W := fun z => (U z - 1 - ε * q z) / ε ^ 2
    let Y : Phase := (v, ε • w)
    let K := fun z => graphSecond Q z (v, 0)
    let D := fun z => 2 * fderiv ℝ (fun a => fderiv ℝ Q a (0, w)) z (v, 0) +
      ε * graphSecond Q z (0, w) + graphSecond H z Y
    (angularMean (fun θ => U (θ, y) * graphSecond B (θ, y) Y) +
      2 * ε * angularMean (fun θ => U (θ, y) * fderiv ℝ B (θ, y) Y)) / ε ^ 4 =
      angularMean (fun θ => W (θ, y) * K (θ, y) + q (θ, y) * D (θ, y)) +
      ε * angularMean (fun θ => W (θ, y) * D (θ, y)) +
      2 * angularMean (fun θ => q (θ, y) * fderiv ℝ Q (θ, y) (v, 0)) +
      2 * ε * angularMean (fun θ => inwardInitialFluxTail ε c N Λ R Q v w (θ, y)) := by
  intro B U H q W Y K D
  have hHp := inwardInitialCorrector_periodic ε c N Λ R Q
  have hh := angularMean_inward_initial_graphSecond_eq hε hR hQ hH hQp hHp hQm hHm y v w
  have hf := angularMean_inward_initial_flux_eq hε hR hQ hH hQp hHp hQm hHm y v w
  change angularMean (fun θ => U (θ, y) * graphSecond B (θ, y) Y) / ε ^ 4 =
    angularMean (fun θ => W (θ, y) * K (θ, y) + q (θ, y) * D (θ, y)) +
    ε * angularMean (fun θ => W (θ, y) * D (θ, y)) at hh
  change angularMean (fun θ => U (θ, y) * fderiv ℝ B (θ, y) Y) =
    ε ^ 3 * angularMean (fun θ => q (θ, y) * fderiv ℝ Q (θ, y) (v, 0)) +
    ε ^ 4 * angularMean (fun θ => inwardInitialFluxTail ε c N Λ R Q v w (θ, y)) at hf
  rw [hf, add_div, hh]
  field_simp [hε]
  ring


/-- One more slow derivative of the flux tail controls the normalized
directional divergence error. -/
theorem norm_iteratedFDeriv_inward_initial_flux_derivative_error_le
    {ε c : ℝ} {N Λ : ℕ} (hε : ε ≠ 0)
    {Q : Phase → ℝ} {R : ℝ × Phase → ℝ}
    (hR : ContDiff ℝ ∞ R) (hQ : ContDiff ℝ ∞ Q)
    (hH : ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q))
    (hQp : InwardPhasePeriodic Q)
    (hQm : ∀ y, angularMean (fun θ => Q (θ, y)) = 0)
    (hHm : ∀ y, angularMean (fun θ => inwardInitialCorrector ε c N Λ R Q (θ, y)) = 0)
    (n : ℕ) (x v w a : Plane) {Cq CK CS CW : ℝ} :
    let B := inwardInitialHeight ε c N Λ R Q
    let H := inwardInitialCorrector ε c N Λ R Q
    let U := fun z => R (B z, z)
    let q := fun z => fderiv ℝ Q z (angularTime N, 0)
    let K := fun z => fderiv ℝ Q z (v, 0)
    let S := fun z => fderiv ℝ Q z (0, w) + fderiv ℝ H z (v, ε • w)
    let W := fun z => (U z - 1 - ε * q z) / ε ^ 2
    let V := fun y => angularMean (fun θ => U (θ, y) * fderiv ℝ B (θ, y) (v, ε • w))
    let V₀ := fun y => angularMean (fun θ => q (θ, y) * K (θ, y))
    (∀ i ≤ n + 1, ∀ θ : Plane, ‖iteratedFDeriv ℝ i (fun y => q (θ, y)) x‖ ≤ Cq) →
    (∀ i ≤ n + 1, ∀ θ : Plane, ‖iteratedFDeriv ℝ i (fun y => K (θ, y)) x‖ ≤ CK) →
    (∀ i ≤ n + 1, ∀ θ : Plane, ‖iteratedFDeriv ℝ i (fun y => S (θ, y)) x‖ ≤ CS) →
    (∀ i ≤ n + 1, ∀ θ : Plane, ‖iteratedFDeriv ℝ i (fun y => W (θ, y)) x‖ ≤ CW) →
    ‖iteratedFDeriv ℝ n (fun y => fderiv ℝ V y a / ε ^ 3 - fderiv ℝ V₀ y a) x‖ ≤
      |ε| * (‖a‖ * ((2 : ℝ) ^ (n + 1) * (Cq * CS + CW * (CK + |ε| * CS)))) := by
  intro B H U q K S W V V₀ hq hK hS hW
  let F := fun y => angularMean (fun θ => inwardInitialFluxTail ε c N Λ R Q v w (θ, y))
  have hqs : ContDiff ℝ ∞ q := contDiff_inwardTraceDirectional hQ _
  have hKs : ContDiff ℝ ∞ K := contDiff_inwardTraceDirectional hQ _
  have hSs : ContDiff ℝ ∞ S :=
    (contDiff_inwardTraceDirectional hQ _).add (contDiff_inwardTraceDirectional hH _)
  have hBs : ContDiff ℝ ∞ B :=
    (contDiff_const.add (contDiff_const.mul (hQ.add contDiff_const))).add
      (contDiff_const.mul hH)
  have hWs : ContDiff ℝ ∞ W :=
    (((hR.comp (hBs.prodMk contDiff_id)).sub contDiff_const).sub
      (contDiff_const.mul hqs)).div_const _
  have hF : ContDiff ℝ ∞ F :=
    contDiff_inward_angularMean ((hqs.mul hSs).add (hWs.mul (hKs.add (contDiff_const.mul hSs))))
  have heq : (fun y => fderiv ℝ V y a / ε ^ 3 - fderiv ℝ V₀ y a) =
      fun y => ε • fderiv ℝ F y a := by
    funext y
    exact inward_initial_flux_derivative_sub_leading_eq hε hR hQ hH hQp hQm hHm y v w a
  have hs : ContDiff ℝ ∞ (fun y => fderiv ℝ F y a) := contDiff_inwardTraceDirectional hF a
  rw [heq, iteratedFDeriv_const_smul_apply' (hs.contDiffAt.of_le (by simp)), norm_smul,
    Real.norm_eq_abs]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (norm_iteratedFDeriv_clm_apply_const
    (hF.fderiv_right (m := ∞) (by simp)).contDiffAt (by simp)).trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  exact mul_le_mul_of_nonneg_left
    (norm_iteratedFDeriv_inward_initial_flux_tail_le hR hQ hH (n + 1) x v w hq hK hS hW)
    (norm_nonneg _)


/-- The normalized round flux in a frozen radial direction is a derivative
and a drift of two nonsingular means. Substituting the radial direction of
the chart point can be done after the derivative has been taken. -/
theorem inward_initial_radial_flux_div_three_eq
    {ε c : ℝ} {N Λ : ℕ} (hε : ε ≠ 0)
    {Q : Phase → ℝ} {R : ℝ × Phase → ℝ}
    (hR : ContDiff ℝ ∞ R) (hQ : ContDiff ℝ ∞ Q)
    (hH : ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q))
    (hQp : InwardPhasePeriodic Q)
    (hQm : ∀ y, angularMean (fun θ => Q (θ, y)) = 0)
    (hHm : ∀ y, angularMean (fun θ => inwardInitialCorrector ε c N Λ R Q (θ, y)) = 0)
    (y v w a : Plane) :
    let B := inwardInitialHeight ε c N Λ R Q
    let U := fun z => R (B z, z)
    let V := fun x => angularMean (fun θ => U (θ, x) * fderiv ℝ B (θ, x) (v, ε • w))
    let V₀ := fun x => angularMean (fun θ => fderiv ℝ Q (θ, x) (angularTime N, 0) *
      fderiv ℝ Q (θ, x) (v, 0))
    let V₁ := fun x => angularMean (fun θ => inwardInitialFluxTail ε c N Λ R Q v w (θ, x))
    (fderiv ℝ V y a + 2 * V y) / ε ^ 3 =
      fderiv ℝ V₀ y a + 2 * V₀ y + ε * (fderiv ℝ V₁ y a + 2 * V₁ y) := by
  intro B U V V₀ V₁
  have hh := inward_initial_flux_derivative_sub_leading_eq
    hε hR hQ hH hQp hQm hHm y v w a
  change fderiv ℝ V y a / ε ^ 3 - fderiv ℝ V₀ y a = ε * fderiv ℝ V₁ y a at hh
  have hf : V y = ε ^ 3 * V₀ y + ε ^ 4 * V₁ y :=
    angularMean_inward_initial_flux_eq hε hR.continuous (hQ.of_le (by simp))
      (hH.of_le (by simp)) hQp (inwardInitialCorrector_periodic ε c N Λ R Q) hQm hHm y v w
  rw [add_div, hf]
  linear_combination (norm := (field_simp [hε]; ring)) hh


private theorem initial_phase_fderiv {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f)
    (θ y v : Plane) :
    fderiv ℝ (fun α => f (α, y)) θ v = fderiv ℝ f (θ, y) (v, 0) :=
  congrArg (fun L : Plane →L[ℝ] ℝ => L v)
    (((hf.differentiable (by simp) (θ, y)).hasFDerivAt.comp θ
      (hasFDerivAt_prodMk_left θ y)).fderiv)

private theorem initial_phase_graphSecond {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f)
    (θ y v : Plane) :
    graphSecond (fun α => f (α, y)) θ v = graphSecond f (θ, y) (v, 0) := by
  unfold graphSecond
  rw [funext fun α => initial_phase_fderiv hf α y v]
  exact initial_phase_fderiv (contDiff_inwardTraceDirectional hf (v, 0)) θ y v

private theorem initial_graphSecond_shift {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f)
    (z a b : Phase) (ε : ℝ) :
    graphSecond f z (a + ε • b) = graphSecond f z a +
      ε * (fderiv ℝ (fun p => fderiv ℝ f p a) z b +
        fderiv ℝ (fun p => fderiv ℝ f p b) z a + ε * graphSecond f z b) := by
  have h₁ : ContDiff ℝ ∞ (fun p => fderiv ℝ f p a) := contDiff_inwardTraceDirectional hf a
  have h₂ : ContDiff ℝ ∞ (fun p => fderiv ℝ f p b) := contDiff_inwardTraceDirectional hf b
  have hl : (fun p => fderiv ℝ f p (a + ε • b)) =
      fun p => fderiv ℝ f p a + ε * fderiv ℝ f p b := by
    funext p
    rw [map_add, map_smul, smul_eq_mul]
  unfold graphSecond
  rw [hl, fderiv_fun_add (h₁.differentiable (by simp) z)
    ((contDiff_const.mul h₂).differentiable (by simp) z), fderiv_const_mul (h₂.differentiable (by simp) z)]
  change fderiv ℝ (fun p => fderiv ℝ f p a) z (a + ε • b) +
      ε * fderiv ℝ (fun p => fderiv ℝ f p b) z (a + ε • b) = _
  rw [map_add, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- Expansion of the tangential Hessian term in the exact mean identity.
It retains the actual second velocity coefficient, the frozen coefficient
from the reciprocal calculation, and the slow and cubic derivatives. -/
theorem inward_initial_tangential_hessian_error_eq
    {J ε c : ℝ} {N Λ : ℕ} (hε : ε ≠ 0)
    {Q : Phase → ℝ} {R : ℝ × Phase → ℝ}
    (hR : ContDiff ℝ ∞ R) (hQ : ContDiff ℝ ∞ Q)
    (hH : ContDiff ℝ ∞ (inwardInitialCorrector ε c N Λ R Q))
    (hQp : InwardPhasePeriodic Q)
    (hQm : ∀ y, angularMean (fun θ => Q (θ, y)) = 0)
    (hHm : ∀ y, angularMean (fun θ => inwardInitialCorrector ε c N Λ R Q (θ, y)) = 0)
    (y : Plane) :
    let B := inwardInitialHeight ε c N Λ R Q
    let U := fun z => R (B z, z)
    let H := inwardInitialCorrector ε c N Λ R Q
    let d := angularTime N
    let v₁ := angularX N Λ
    let v₂ := angularY N Λ
    let w₁ : Plane := (1, 0)
    let w₂ : Plane := (0, 1)
    let Y₁ : Phase := (v₁, ε • w₁)
    let Y₂ : Phase := (v₂, ε • w₂)
    let q := fun z => fderiv ℝ Q z (d, 0)
    let W := fun z => (U z - 1 - ε * q z) / ε ^ 2
    let W₀ := fun z => q z ^ 2 - Q z + fderiv ℝ H z (d, 0) -
      planarNormSq (fderiv ℝ Q z (v₁, 0), fderiv ℝ Q z (v₂, 0)) / 4 -
      (c + inwardInitialGamma J ε c N Λ R Q y)
    let K (f : Plane → ℝ) θ := graphSecond f θ v₁ + graphSecond f θ v₂
    let M (v w : Plane) z := fderiv ℝ (fun a => fderiv ℝ Q a (0, w)) z (v, 0)
    let D (v w : Plane) z := 2 * M v w z + ε * graphSecond Q z (0, w) +
      graphSecond H z (v, ε • w)
    let flat := fun θ => U (θ, y) * (graphSecond B (θ, y) Y₁ + graphSecond B (θ, y) Y₂)
    let lead := fun θ => W₀ (θ, y) * K (fun α => Q (α, y)) θ +
      fderiv ℝ (fun α => Q (α, y)) θ d * K (fun α => H (α, y)) θ
    let mixed (v w : Plane) := angularMean (fun θ => q (θ, y) * M v w (θ, y))
    let P (v w : Plane) z := fderiv ℝ (fun a => fderiv ℝ H a (v, 0)) z (0, w) +
      fderiv ℝ (fun a => fderiv ℝ H a (0, w)) z (v, 0) + ε * graphSecond H z (0, w)
    let err (v w : Plane) := angularMean (fun θ =>
      (W (θ, y) - W₀ (θ, y)) * graphSecond Q (θ, y) (v, 0)) +
        ε * angularMean (fun θ => q (θ, y) * graphSecond Q (θ, y) (0, w) +
          W (θ, y) * D v w (θ, y)) +
      ε * angularMean (fun θ => q (θ, y) * P v w (θ, y))
    angularMean flat / ε ^ 4 - (angularMean lead + 2 * (mixed v₁ w₁ + mixed v₂ w₂)) =
      err v₁ w₁ + err v₂ w₂ := by
  intro B U H d v₁ v₂ w₁ w₂ Y₁ Y₂ q W W₀ K M D flat lead mixed P err
  have hB : ContDiff ℝ ∞ B :=
    (contDiff_const.add (contDiff_const.mul (hQ.add contDiff_const))).add
      (contDiff_const.mul hH)
  have hDs {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f) (a : Phase) :
      ContDiff ℝ ∞ (fun z => fderiv ℝ f z a) := contDiff_inwardTraceDirectional hf a
  have hD₂ {f : Phase → ℝ} (hf : ContDiff ℝ ∞ f) (a : Phase) :
      ContDiff ℝ ∞ (fun z => graphSecond f z a) := hDs (hDs hf a) a
  have hU : Continuous U := hR.continuous.comp (hB.continuous.prodMk continuous_id)
  have hn : Continuous (fun z : Phase =>
      planarNormSq (fderiv ℝ Q z (v₁, 0), fderiv ℝ Q z (v₂, 0)) / 4) :=
    (((hDs hQ (v₁, 0)).continuous.pow 2).add ((hDs hQ (v₂, 0)).continuous.pow 2)).div_const 4
  have hW₀ : Continuous W₀ :=
    (((((hDs hQ (d, 0)).continuous.pow 2).sub hQ.continuous).add
      (hDs hH (d, 0)).continuous).sub hn).sub continuous_const
  have hs {f : Phase → ℝ} (hf : Continuous f) : Continuous (fun θ => f (θ, y)) :=
    hf.comp (continuous_id.prodMk continuous_const)
  let b (Y : Phase) (θ : Plane) := U (θ, y) * graphSecond B (θ, y) Y
  let l (v : Plane) (θ : Plane) := W₀ (θ, y) * graphSecond Q (θ, y) (v, 0) +
    q (θ, y) * graphSecond H (θ, y) (v, 0)
  let m (v w : Plane) (θ : Plane) := q (θ, y) * M v w (θ, y)
  have hb (Y : Phase) : Continuous (b Y) := (hs hU).mul (hs (hD₂ hB Y).continuous)
  have hl (v : Plane) : Continuous (l v) :=
    ((hs hW₀).mul (hs (hD₂ hQ _).continuous)).add
      ((hs (hDs hQ _).continuous).mul (hs (hD₂ hH _).continuous))
  have hm (v w : Plane) : Continuous (m v w) :=
    (hs (hDs hQ _).continuous).mul (hs (hDs (hDs hQ _) _).continuous)
  have hflat : flat = fun θ => b Y₁ θ + b Y₂ θ := funext fun θ => mul_add _ _ _
  have hlead : lead = fun θ => l v₁ θ + l v₂ θ := by
    funext θ
    dsimp only [lead, K, l, q]
    rw [initial_phase_fderiv hQ, initial_phase_graphSecond hQ, initial_phase_graphSecond hQ,
      initial_phase_graphSecond hH, initial_phase_graphSecond hH]
    ring
  have herr (v w : Plane) :
      angularMean (b (v, ε • w)) / ε ^ 4 - (angularMean (l v) + 2 * mixed v w) = err v w := by
    have h := inward_initial_graphSecond_sub_leading_eq hε hR hQ hH hW₀ hQp hQm hHm y v w
    change angularMean (b (v, ε • w)) / ε ^ 4 -
      angularMean (fun θ => W₀ (θ, y) * graphSecond Q (θ, y) (v, 0) +
        q (θ, y) * (2 * M v w (θ, y) + graphSecond H (θ, y) (v, ε • w))) =
        angularMean (fun θ => (W (θ, y) - W₀ (θ, y)) * graphSecond Q (θ, y) (v, 0)) +
          ε * angularMean (fun θ => q (θ, y) * graphSecond Q (θ, y) (0, w) +
            W (θ, y) * D v w (θ, y)) at h
    let p := fun θ => q (θ, y) * P v w (θ, y)
    have hp : Continuous p := (hs (hDs hQ _).continuous).mul
      (hs (((hDs (hDs hH _) _).add (hDs (hDs hH _) _)).add
        (contDiff_const.mul (hD₂ hH _))).continuous)
    have hi : (fun θ => W₀ (θ, y) * graphSecond Q (θ, y) (v, 0) +
        q (θ, y) * (2 * M v w (θ, y) + graphSecond H (θ, y) (v, ε • w))) =
        fun θ => (l v θ + 2 * m v w θ) + ε * p θ := by
      funext θ
      have hv : ((v, ε • w) : Phase) = (v, 0) + ε • (0, w) := by simp
      rw [hv, initial_graphSecond_shift hH]
      dsimp only [l, m, p, P]
      ring
    rw [hi, angularMean_add (f := fun θ => l v θ + 2 * m v w θ) (g := fun θ => ε * p θ)
      ((hl v).add (continuous_const.mul (hm v w))) (continuous_const.mul hp),
      angularMean_add (g := fun θ => 2 * m v w θ) (hl v) (continuous_const.mul (hm v w)),
      angularMean_const_mul, angularMean_const_mul] at h
    dsimp only [err, mixed, p, m] at h ⊢
    linear_combination h
  rw [hflat, hlead, angularMean_add (hb _) (hb _), add_div, angularMean_add (hl _) (hl _)]
  linear_combination herr v₁ w₁ + herr v₂ w₂

end NLW
