module

public import NLW.Angular.InwardLogHeat

import NLW.Angular.InwardFactorBounds
import NLW.Angular.HeatTheorem
import NLW.Angular.ResonantDefect
import NLW.Angular.JointJetBound
import NLW.Angular.UniformPullback
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Coefficient bounds for the inward joint heat step

The earlier slow potentials are pulled back from the sphere with the
physical cutoff. The differentiated radial potential is a scalar monomial
in the joint mode. These estimates supply the velocity factors of the
radial-subtracted logarithm.
-/

public section

open Function Set
open scoped BigOperators ContDiff

namespace NLW

open SlowProfile

variable {a : ℝ}

/-- The joint jet of a single zero mode is the norm of the corresponding
scalar jet, at every lattice weight. -/
theorem jetSeminorm_zeroMode_eq_norm_iteratedFDerivWithin
    (f : ProfilePoint → ℂ) (hf : ContDiffOn ℝ ∞ f (profileDomain a))
    (n q : ℕ) (z : profileDomain a) :
    (zeroMode f hf).jetSeminorm n q z =
      ‖iteratedFDerivWithin ℝ n f (profileDomain a) z‖ := by
  rw [jetSeminorm_eq_of_representative _ (fun w r ↦ f w * latticeDelta r)
    (fun w r ↦ (zeroMode_apply f hf w r).symm)]
  unfold profileJetSeminorm
  rw [tsum_eq_single (0 : WaveLattice)]
  · have hweight : latticeWeight (0 : WaveLattice) = 1 := by
      norm_num [latticeWeight, quadHeight]
    simp only [hweight, latticeDelta, ite_true, mul_one, one_pow, one_mul]
  · intro r hr
    simp only [latticeDelta, ite_eq_right hr, mul_zero]
    change latticeWeight r ^ q * ‖iteratedFDerivWithin ℝ n (0 : ProfilePoint → ℂ) _ _‖ = 0
    rw [iteratedFDerivWithin_zero, Pi.zero_apply, norm_zero, mul_zero]

private theorem norm_iteratedFDerivWithin_radial_monomial_le (b : ℝ) (r n : ℕ)
    (z : profileDomain a) (hz : 0 ≤ z.val.1) :
    ‖iteratedFDerivWithin ℝ n (fun w : ProfilePoint ↦ ((b * w.1 ^ r : ℝ) : ℂ))
      (profileDomain a) z‖ ≤
      (2 : ℝ) ^ n * (|b| * (r.descFactorial n : ℝ)) * (1 + z.val.1) ^ r := by
  let f : ProfilePoint → ℝ := fun w ↦ b * w.1 ^ r
  have hf : ContDiff ℝ ∞ f := contDiff_const.mul (contDiff_fst.pow _)
  have hfd : ContDiffOn ℝ ∞ f (profileDomain a) := hf.contDiffOn
  change ‖iteratedFDerivWithin ℝ n (Complex.ofRealLI ∘ f) (profileDomain a) z‖ ≤ _
  rw [Complex.ofRealLI.norm_iteratedFDerivWithin_comp_left (hfd z z.property)
    (uniqueDiffOn_profile_domain a) z.property (by simp), mul_assoc]
  apply norm_iteratedFDerivWithin_slab_le_of_mixed isOpen_univ z.property.1 (mem_univ _) n hfd
    (by positivity)
  intro m k hmk
  by_cases hk : k = 0
  · subst k
    simp only [add_zero] at hmk
    subst m
    rw [norm_iteratedFDeriv_zero]
    change |iteratedDerivWithin n (fun t : ℝ ↦ b * t ^ r) (Ici a) z.val.1| ≤ _
    rw [iteratedDerivWithin_const_mul_field, iteratedDerivWithin_pow z.property.1
      (uniqueDiffOn_Ici a), abs_mul, abs_of_nonneg (by positivity : 0 ≤
        (r.descFactorial n : ℝ) * z.val.1 ^ (r - n)), ← mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ hz (by linarith) _).trans (pow_le_pow_right₀ (by linarith) (by omega)))
      (by positivity)
  · change ‖iteratedFDeriv ℝ k (fun _ : ℝ × ℝ ↦
        iteratedDerivWithin m (fun t : ℝ ↦ b * t ^ r) (Ici a) z.val.1) _‖ ≤ _
    rw [iteratedFDeriv_const_of_ne hk, Pi.zero_apply, norm_zero]
    positivity

/-- Differentiating the normalized radial potential gives a velocity with
polynomial growth of degree at most its potential index. Odd indices vanish. -/
theorem jetSeminorm_radialVelocityCoeff_le (c : ℕ → ℝ) (ℓ : ℝ) (j n q : ℕ)
    (z : profileDomain a) (hz : 0 ≤ z.val.1) :
    (radialVelocityCoeff a c ℓ j).jetSeminorm n q z ≤
      (2 : ℝ) ^ n * (|c (j / 2 + 1) * ℓ ^ (j / 2 + 1)| * ((j / 2).descFactorial n : ℝ)) *
        (1 + z.val.1) ^ j := by
  rw [radialVelocityCoeff, kappaZeroMode, jetSeminorm_zeroMode_eq_norm_iteratedFDerivWithin]
  by_cases he : j % 2 = 0
  · simp only [Function.comp_apply, ite_eq_left he]
    exact (norm_iteratedFDerivWithin_radial_monomial_le _ _ _ z hz).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (Nat.div_le_self j 2))
        (by positivity))
  · simp only [Function.comp_apply, ite_eq_right he]
    change ‖iteratedFDerivWithin ℝ n (0 : ProfilePoint → ℂ) _ _‖ ≤ _
    rw [iteratedFDerivWithin_zero, Pi.zero_apply, norm_zero]
    positivity

/-- Uniform spherical rotation and time jets control the joint jets of the
cutoff slow chart potential. The same time weight is retained on the closed
slab and the bound is uniform in the chart center and lattice weight. -/
theorem exists_jetSeminorm_inwardChartSlowPotential_le :
    ∃ A : ℕ → ℝ, (∀ n, 0 ≤ A n) ∧
      ∀ {a J D : ℝ} (hD : 1 ≤ D) (hJ : 12 * D ≤ J) (p : UnitSphere)
        {u : ℝ → UnitSphere → ℝ} {G : ℝ × Space → ℝ}
        (hG : ContDiffOn ℝ ∞ G (Ici a ×ˢ (univ : Set Space)))
        (_he : ∀ t ≥ a, ∀ y : UnitSphere, G (t, y) = u t y)
        (W : ℝ → ℝ) (_hW : ∀ t ≥ a, 0 ≤ W t) (n q : ℕ)
        (_hu : ∀ m (w : List (Fin 3 × Fin 3)), m + w.length ≤ n →
          ∀ t ≥ a, ∀ y : UnitSphere,
            |scaledSphereWord J w (fun x ↦ iteratedDerivWithin m
              (fun s ↦ u s x) (Ici a) t) y| ≤ W t),
        let f := inwardChartSlowPotential p J (B := 5 * D) (C := 6 * D)
          (by positivity) (by linarith) (Complex.ofRealCLM ∘ G)
        let hf := contDiffOn_inwardChartSlowPotential p
          (by positivity : 0 < 5 * D) (by linarith : 5 * D < 6 * D)
          (by linarith : 6 * D < J) (Complex.ofRealCLM.contDiff.comp_contDiffOn hG)
        ∀ z : profileDomain a, (zeroMode f hf).jetSeminorm n q z ≤ A n * W z.val.1 := by
  choose C hC hchart using exists_norm_iteratedFDeriv_iteratedDerivWithin_inwardChartSlowPotential_le
  refine ⟨fun n ↦ (2 : ℝ) ^ n * ∑ k ∈ Finset.range (n + 1), C k,
    fun n ↦ mul_nonneg (pow_nonneg (by norm_num) _) (Finset.sum_nonneg fun k _ ↦ hC k), ?_⟩
  intro a J D hD hJ p u G hG he W hW n q hu f hf z
  rw [jetSeminorm_zeroMode_eq_norm_iteratedFDerivWithin, mul_assoc]
  apply norm_iteratedFDerivWithin_slab_le_of_mixed isOpen_univ z.property.1 (mem_univ _) n hf
    (mul_nonneg (Finset.sum_nonneg fun k _ ↦ hC k) (hW _ z.property.1))
  intro m k hmk
  have hsup : scaledSphereWordSup J k (fun x ↦ iteratedDerivWithin m
      (fun s ↦ u s x) (Ici a) z.val.1) (sphereNormalize (frameChart p J z.val.2)) ≤ W z.val.1 := by
    apply csSup_le
    · exact ⟨_, [], Nat.zero_le _, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      change w.length ≤ k at hw
      exact hu m w (by omega) _ z.property.1 _
  refine (hchart k p hD hJ hG he m _ z.property.1 z.val.2).trans ?_
  exact (mul_le_mul_of_nonneg_left hsup (hC k)).trans
    (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun r _ ↦ hC r) (Finset.mem_range.mpr (by omega)))
      (hW _ z.property.1))

private noncomputable def radialJetConstant (c : ℕ → ℝ) (ℓ : ℝ) (j n : ℕ) : ℝ :=
  (2 : ℝ) ^ n * (|c (j / 2 + 1) * ℓ ^ (j / 2 + 1)| * ((j / 2).descFactorial n : ℝ))

private theorem radialJetConstant_nonneg (c : ℕ → ℝ) (ℓ : ℝ) (j n : ℕ) :
    0 ≤ radialJetConstant c ℓ j n := by
  unfold radialJetConstant
  positivity

private theorem inwardVelocityFactor_radial_eq (P d Λ : ℕ) (F H : ℕ → SlowProfile a)
    (c : ℕ → ℝ) (ℓ : ℝ) {j : ℕ} (hj : 2 ≤ j) :
    inwardVelocityFactor (inwardProfileOperators a P d Λ) F H (radialPotentialCoeff a c ℓ)
      j .radial = radialVelocityCoeff a c ℓ (j - 2) := by
  simp only [inwardVelocityFactor, profileVelocity, Pi.zero_apply, map_zero, mul_zero,
    ite_self, zero_add, ite_eq_left hj, profilePotential, add_zero,
    inwardProfileOperators, Derivation.coeFn_coe, two_mul_kappaDerivation_radialPotentialCoeff]

/-- The potential estimates of the inward induction give the three velocity
factor bounds for the patched heat source. The radial constant comes from
the actual Taylor coefficients. Only oscillatory indices below `i - 1`
and slow indices below `i - 2` enter the estimate. -/
theorem exists_uniform_inward_packet_velocity_factor_bounds (i d : ℕ) (c : ℕ → ℝ) (ℓ : ℝ)
    (CF CH : ℕ → ℕ → ℝ) (hCF : ∀ n h, 0 ≤ CF n h) (hCH : ∀ n h, 0 ≤ CH n h) :
    ∃ C : ℕ → ℕ → ℝ, (∀ n h, 0 ≤ C n h) ∧
      ∀ {ι : Type*} {a J D D₁ : ℝ} (ha : 0 ≤ a) (hD : 1 ≤ D) (hJ : 12 * D ≤ J)
        (hD₁ : 1 ≤ D₁) (P Λ : ℕ) (p : ι → UnitSphere) (F : ι → ℕ → SlowProfile a)
        (H : ℕ → ℝ × Space → ℝ)
        (hH : ∀ j, ContDiffOn ℝ ∞ (H j) (Ici a ×ˢ (univ : Set Space))),
        (∀ N h k j, j + 1 < i → ∀ n ≤ N, ∀ q ≤ 1, ∀ z : profileDomain a,
          (F k j).jetSeminorm n q z ≤ CF N h * D₁ ^ (8 * j) / (1 + z.val.1) ^ h) →
        (∀ N h j, j + 2 < i → ∀ m (w : List (Fin 3 × Fin 3)), m + w.length ≤ N →
          ∀ t ≥ a, ∀ y : UnitSphere,
            |scaledSphereWord J w (fun x ↦ iteratedDerivWithin m
              (fun s ↦ H j (s, x)) (Ici a) t) y| ≤
              CH N h * D₁ ^ (8 * j + 2) / (1 + t / D₁ ^ 2) ^ h) →
        let O := inwardProfileOperators a P d Λ
        let Gb := radialPotentialCoeff a c ℓ
        let V := fun (y : UnitSphere) j ↦ zeroMode
          (inwardChartSlowPotential y J (B := 5 * D) (C := 6 * D)
            (by positivity) (by linarith) (Complex.ofRealCLM ∘ H j))
          (contDiffOn_inwardChartSlowPotential y (by positivity) (by linarith) (by linarith)
            (Complex.ofRealCLM.contDiff.comp_contDiffOn (hH j)))
        ∀ N h (k : ι ⊕ UnitSphere) j, j < i → ∀ n ≤ N + 1, ∀ z : profileDomain a,
          ∀ v : InwardFactor,
          (inwardVelocityFactor O (k.elim F (fun _ ↦ 0)) (V (k.elim p id)) Gb j v).jetSeminorm n 0 z ≤
            match v with
            | .fast => C N h * D₁ ^ (8 * (j - 1)) / (1 + z.val.1) ^ (2 * i + h)
            | .slow => C N h * D₁ ^ (8 * (j - 2) + 2) / (1 + z.val.1 / D₁ ^ 2) ^ (2 * i + h)
            | .radial => C N h * (1 + z.val.1) ^ (j - 2) := by
  obtain ⟨A, hA, hchart⟩ := exists_jetSeminorm_inwardChartSlowPotential_le
  let S (N : ℕ) := ∑ n ∈ Finset.range (N + 3), A n
  let G (N : ℕ) := ∑ j ∈ Finset.range i, ∑ n ∈ Finset.range (N + 2), radialJetConstant c ℓ j n
  have hS (N : ℕ) : 0 ≤ S N := Finset.sum_nonneg fun n _ ↦ hA n
  have hG (N : ℕ) : 0 ≤ G N := Finset.sum_nonneg fun j _ ↦
    Finset.sum_nonneg fun n _ ↦ radialJetConstant_nonneg c ℓ j n
  let C (N h : ℕ) := 2 * (|(d : ℝ)⁻¹| + 1) * CF (N + 2) (2 * i + h) +
    2 * (S N * CH (N + 2) (2 * i + h)) + G N
  have hC (N h : ℕ) : 0 ≤ C N h := by
    dsimp only [C]
    have := hS N
    have := hG N
    have := hCF (N + 2) (2 * i + h)
    have := hCH (N + 2) (2 * i + h)
    positivity
  refine ⟨C, hC, ?_⟩
  intro ι a J D D₁ ha hD hJ hD₁ P Λ p F H hH hF hHs O Gb V N h k j hj n hn z v
  have hz : 0 ≤ z.val.1 := ha.trans z.property.1
  let Fk : ℕ → SlowProfile a := k.elim F (fun _ ↦ 0)
  let Vk := V (k.elim p id)
  let e := 2 * i + h
  have hFjet (r : ℕ) (hr : r + 1 < i) (l : ℕ) (hl : l ≤ N + 2) (q : ℕ) (hq : q ≤ 1) :
      (Fk r).jetSeminorm l q z ≤ CF (N + 2) e * D₁ ^ (8 * r) / (1 + z.val.1) ^ e := by
    cases k with
    | inl k => exact hF (N + 2) e k r hr l hl q hq z
    | inr y =>
      change (0 : SlowProfile a).jetSeminorm l q z ≤ _
      rw [jetSeminorm_zero]
      have := hCF (N + 2) e
      positivity
  have hHjet (r : ℕ) (hr : r + 2 < i) (l : ℕ) (hl : l ≤ N + 2) :
      (Vk r).jetSeminorm l 0 z ≤
        (S N * CH (N + 2) e) * D₁ ^ (8 * r + 2) / (1 + z.val.1 / D₁ ^ 2) ^ e := by
    let W (t : ℝ) := CH (N + 2) e * D₁ ^ (8 * r + 2) / (1 + t / D₁ ^ 2) ^ e
    have hW (t : ℝ) (ht : a ≤ t) : 0 ≤ W t := by
      have ht₀ := ha.trans ht
      dsimp only [W]
      have := hCH (N + 2) e
      positivity
    have hh := hchart hD hJ (k.elim p id) (hH r) (fun _ _ _ ↦ rfl) W hW l 0
      (fun m w hw ↦ hHs (N + 2) e r hr m w (hw.trans hl)) z
    have hAl : A l ≤ S N :=
      Finset.single_le_sum (fun l _ ↦ hA l) (Finset.mem_range.mpr (by omega))
    exact hh.trans ((mul_le_mul_of_nonneg_right hAl (hW _ z.property.1)).trans_eq
      (by dsimp only [W]; rw [← mul_div_assoc, ← mul_assoc]))
  obtain ⟨hf, hs, _⟩ := inwardVelocityFactor_bounds_of_potential_jets P d Λ Fk Vk 0
    i (N + 1) 0 h z hz hD₁ (hCF (N + 2) e) (mul_nonneg (hS N) (hCH (N + 2) e))
    (le_refl 0) hFjet hHjet (fun _ _ _ _ ↦ by rw [Pi.zero_apply, jetSeminorm_zero, zero_mul])
  cases v with
  | fast =>
    refine (hf j hj n hn).trans ?_
    apply div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
    dsimp only [C, e]
    rw [mul_zero, add_zero]
    exact le_add_of_nonneg_right (hG N)
  | slow =>
    refine (hs j hj n hn).trans ?_
    apply div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right ?_ (by positivity)) (by positivity)
    dsimp only [C, e]
    rw [mul_zero, add_zero]
    exact le_add_of_nonneg_right (hG N)
  | radial =>
    by_cases hj₂ : 2 ≤ j
    · rw [inwardVelocityFactor_radial_eq P d Λ _ _ c ℓ hj₂]
      refine (jetSeminorm_radialVelocityCoeff_le c ℓ (j - 2) n 0 z hz).trans ?_
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hg : radialJetConstant c ℓ (j - 2) n ≤ G N := by
        apply (Finset.single_le_sum (fun n _ ↦ radialJetConstant_nonneg c ℓ (j - 2) n)
          (Finset.mem_range.mpr (by omega : n < N + 2))).trans
        exact Finset.single_le_sum (fun j _ ↦ Finset.sum_nonneg fun n _ ↦
          radialJetConstant_nonneg c ℓ j n) (Finset.mem_range.mpr (by omega))
      exact hg.trans (le_add_of_nonneg_left (by
        have := hS N
        have := hCF (N + 2) (2 * i + h)
        have := hCH (N + 2) (2 * i + h)
        positivity : 0 ≤ 2 * (|(d : ℝ)⁻¹| + 1) * CF (N + 2) (2 * i + h) +
          2 * (S N * CH (N + 2) (2 * i + h))))
    · rw [inwardVelocityFactor_eq_zero_of_lt _ _ _ _ j .radial (Nat.lt_of_not_ge hj₂),
        jetSeminorm_zero]
      exact mul_nonneg (hC N h) (by positivity)

/-- At any order `i ≥ 2`, the earlier fast potential jets and earlier
spherical slow jets yield a smooth realization of the actual inward heat
inverse. It solves the spherical joint equation and has scale-`D₁²` decay
with amplitude `D₁^(8*(i-2)+2)` in every mixed jet. The cutoff chart
potential has the same amplitude and decay, uniformly in its center.
The displayed packet count is independent of the jet constants. -/
theorem exists_uniform_inward_residual_heat_step (i d : ℕ) (hi : 2 ≤ i)
    (c : ℕ → ℝ) (ℓ : ℝ) (CF CH : ℕ → ℕ → ℝ)
    (hCF : ∀ n h, 0 ≤ CF n h) (hCH : ∀ n h, 0 ≤ CH n h) :
    ∃ M Q : ℕ → ℕ → ℝ, (∀ n h, 0 ≤ M n h) ∧ (∀ n h, 0 ≤ Q n h) ∧
      ∀ {ι : Type*} [Fintype ι] {a J D D₁ : ℝ}
        (ha : 0 ≤ a) (hD : 1 ≤ D) (hJ : 12 * D ≤ J) (hD₁ : 1 ≤ D₁)
        (P Λ : ℕ) (p : ι → UnitSphere) (F : ι → ℕ → SlowProfile a)
        (H : ℕ → ℝ × Space → ℝ)
        (hH : ∀ j, ContDiffOn ℝ ∞ (H j) (Ici a ×ˢ (univ : Set Space))),
        (∀ N h k j, j + 1 < i → ∀ n ≤ N, ∀ q ≤ 1, ∀ z : profileDomain a,
          (F k j).jetSeminorm n q z ≤ CF N h * D₁ ^ (8 * j) / (1 + z.val.1) ^ h) →
        (∀ N h j, j + 2 < i → ∀ m (w : List (Fin 3 × Fin 3)), m + w.length ≤ N →
          ∀ t ≥ a, ∀ y : UnitSphere,
            |scaledSphereWord J w (fun x ↦ iteratedDerivWithin m
              (fun s ↦ H j (s, x)) (Ici a) t) y| ≤
              CH N h * D₁ ^ (8 * j + 2) / (1 + t / D₁ ^ 2) ^ h) →
        let hJ₁ : 1 ≤ J := by linarith
        let hb : 0 < 5 * D := by positivity
        let hbe : 5 * D < 6 * D := by linarith
        let heJ : 6 * D < J := by linarith
        let A := fun t x ↦ (inwardPacketHeatSourceAmbient P d Λ c ℓ (fun j ↦ Complex.ofRealCLM ∘ H j)
          (fun j ↦ Complex.ofRealCLM.contDiff.comp_contDiffOn (hH j)) F p
          (chart_taper_inner_pos hJ₁ hD) (chart_taper_inner_lt_outer hJ₁ hD)
          hb hbe heJ i t x).re
        let U := angularHeatInverse (1 / (2 * J)) (D₁ ^ 2) a A
        (∀ t ≥ a, ∀ y : UnitSphere,
          HasDerivWithinAt (fun s ↦ U s y)
            (A t y + (1 / (2 * J)) ^ 2 * sphereLaplacian (U t) y) (Ici a) t) ∧
        ∃ (G : ℝ × Space → ℝ) (hG : ContDiffOn ℝ ∞ G (Ici a ×ˢ (univ : Set Space))),
          (∀ t ≥ a, ∀ y : UnitSphere, G (t, y) = U t y) ∧
          (∀ N h m (w : List (Fin 3 × Fin 3)), m + w.length ≤ N → ∀ t ≥ a, ∀ y : UnitSphere,
            |scaledSphereWord J w (fun x ↦ iteratedDerivWithin m (fun s ↦ G (s, x)) (Ici a) t) y| ≤
              M N h * (Fintype.card ι + 1 : ℝ) * D₁ ^ (8 * (i - 2) + 2) /
                (1 + t / D₁ ^ 2) ^ h) ∧
          ∀ n h q (y : UnitSphere) (z : profileDomain a),
            (zeroMode (inwardChartSlowPotential y J hb hbe (Complex.ofRealCLM ∘ G))
              (contDiffOn_inwardChartSlowPotential y hb hbe heJ
                (Complex.ofRealCLM.contDiff.comp_contDiffOn hG))).jetSeminorm n q z ≤
              Q n h * (Fintype.card ι + 1 : ℝ) * D₁ ^ (8 * (i - 2) + 2) /
                (1 + z.val.1 / D₁ ^ 2) ^ h := by
  obtain ⟨C, hC, hfactor⟩ := exists_uniform_inward_packet_velocity_factor_bounds i d c ℓ CF CH hCF hCH
  obtain ⟨B, hB, K, hK, hheat⟩ := exists_uniform_inwardPacketHeatSource_and_inverse_jets
  obtain ⟨Achart, hAchart, hchart⟩ := exists_jetSeminorm_inwardChartSlowPotential_le
  let E (m L h : ℕ) := K m L h * inwardLogHeatBudget i (L + 3 * m) (C (L + 3 * m) (h + 2))
  have hE (m L h : ℕ) : 0 ≤ E m L h := by
    have hbudget (n : ℕ) : 0 ≤ inwardLogBudget i (n + 1) (C (L + 3 * m) (h + 2)) := by
      unfold inwardLogBudget
      have := hC (L + 3 * m) (h + 2)
      positivity
    exact mul_nonneg (hK m L h)
      (add_nonneg zero_le_one (Finset.sum_nonneg fun n _ ↦ hbudget n))
  let M (N h : ℕ) := ∑ m ∈ Finset.range (N + 1), E m (N - m) h
  have hM (N h : ℕ) : 0 ≤ M N h := Finset.sum_nonneg fun m _ ↦ hE m (N - m) h
  refine ⟨M, fun n h ↦ Achart n * M n h, hM, fun n h ↦ mul_nonneg (hAchart n) (hM n h), ?_⟩
  intro ι _ a J D D₁ ha hD hJ hD₁ P Λ p F H hH hF hHs hJ₁ hb hbe heJ A U
  let Hc (j : ℕ) := Complex.ofRealCLM ∘ H j
  have hHc (j : ℕ) : ContDiffOn ℝ ∞ (Hc j) (Ici a ×ˢ (univ : Set Space)) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn (hH j)
  obtain ⟨hsource, G, hG, he, hU⟩ := hheat ha hJ₁ hD hD₁ hb hbe heJ P d Λ c ℓ Hc hHc F p i hi
    C hC (hfactor ha hD hJ hD₁ P Λ p F H hH hF hHs)
  have hAs : ContDiffOn ℝ ∞ (uncurry A) (Ici a ×ˢ (univ : Set Space)) :=
    Complex.reCLM.contDiff.comp_contDiffOn
      (contDiffOn_inwardPacketHeatSourceAmbient P d Λ c ℓ Hc hHc F p
        (chart_taper_inner_pos hJ₁ hD) (chart_taper_inner_lt_outer hJ₁ hD) hb hbe heJ i)
  have hAdec : HasScaledSphereSourceDecay J a (D₁ ^ 2) A := by
    intro w h
    let L := w.length
    let T := B L * (Fintype.card ι + 1 : ℝ) * inwardLogHeatBudget i L (C L h) * D₁ ^ (8 * (i - 2))
    refine ⟨|T|, abs_nonneg _, ?_⟩
    intro t ht y
    have ht₀ := ha.trans ht
    have hbound := hsource 0 L h w le_rfl t ht y
    simp only [iteratedDerivWithin_zero, zero_add] at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_right (le_abs_self T) (by positivity))
  obtain ⟨f₀, hf₀, hf₀A⟩ := exists_contDiff_eqOn_timeSlab_unitSphere
    (Complex.ofRealCLM.contDiff.comp_contDiffOn hAs)
  let f (t : ℝ) (x : Space) := (f₀ (t, x)).re
  have hf : ContDiff ℝ ∞ (uncurry f) := Complex.reCLM.contDiff.comp hf₀
  have hfA (t : ℝ) (ht : a ≤ t) (y : UnitSphere) : f t y = A t y :=
    (congrArg Complex.re (hf₀A ⟨t, ht⟩ y)).trans (Complex.ofReal_re _)
  have hdf := hAdec.congr (g := f) (fun t ht y ↦ (hfA t ht y).symm)
  have hb₁ : 1 ≤ D₁ ^ 2 := one_le_pow₀ hD₁
  have hEq := (angularHeatInverse_spec_of_scaledSphereSourceDecay hf (zero_lt_one.trans_le hJ₁)
    ha hb₁ (zero_lt_one.trans_le hb₁) le_rfl hdf).1
  have hUf (t : ℝ) (ht : a ≤ t) (y : UnitSphere) :
      angularHeatInverse (1 / (2 * J)) (D₁ ^ 2) a f t y = U t y :=
    angularHeatInverse_congr_on_timeSlab hfA ht y
  have hJets (N h m : ℕ) (w : List (Fin 3 × Fin 3)) (hw : m + w.length ≤ N)
      (t : ℝ) (ht : a ≤ t) (y : UnitSphere) :
      |scaledSphereWord J w (fun x ↦ iteratedDerivWithin m (fun s ↦ G (s, x)) (Ici a) t) y| ≤
        M N h * (Fintype.card ι + 1 : ℝ) * D₁ ^ (8 * (i - 2) + 2) /
          (1 + t / D₁ ^ 2) ^ h := by
    have htime : (fun x : UnitSphere ↦ iteratedDerivWithin m (fun s ↦ G (s, x)) (Ici a) t) =
        fun x : UnitSphere ↦ iteratedDerivWithin m (fun s ↦ U s x) (Ici a) t :=
      funext fun x ↦ iteratedDerivWithin_congr (fun s hs ↦ he s hs x) ht
    rw [htime]
    have hBnd := hU m (N - m) h w (by omega) t ht y
    have hEM : E m (N - m) h ≤ M N h :=
      Finset.single_le_sum (fun l _ ↦ hE l (N - l) h) (Finset.mem_range.mpr (by omega))
    have heq : K m (N - m) h * (Fintype.card ι + 1 : ℝ) *
        inwardLogHeatBudget i (N - m + 3 * m) (C (N - m + 3 * m) (h + 2)) =
        E m (N - m) h * (Fintype.card ι + 1 : ℝ) := by dsimp only [E]; ac_rfl
    rw [heq, ← div_eq_mul_inv] at hBnd
    have ht₀ := ha.trans ht
    exact hBnd.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hEM (by positivity)) (by positivity)) (by positivity))
  refine ⟨?_, G, hG, he, hJets, ?_⟩
  · intro t ht y
    have hLap := congrArg sphereLaplacian (funext (hUf t ht))
    have hd := (hEq t ht y).congr (fun s hs ↦ (hUf s hs y).symm) (hUf t ht y).symm
    rwa [hfA t ht y, hLap] at hd
  · intro n h q y z
    let W (t : ℝ) := M n h * (Fintype.card ι + 1 : ℝ) * D₁ ^ (8 * (i - 2) + 2) /
      (1 + t / D₁ ^ 2) ^ h
    have hW (t : ℝ) (ht : a ≤ t) : 0 ≤ W t := by
      have := ha.trans ht
      have := hM n h
      dsimp only [W]
      positivity
    have hc := hchart hD hJ y hG (fun _ _ _ ↦ rfl) W hW n q (hJets n h) z
    exact hc.trans_eq (by dsimp only [W]; rw [← mul_div_assoc, ← mul_assoc, ← mul_assoc])

/-- The flat joint residual, including its linear terms, is twice the
difference between the logarithmic forcing profile and the chart heat
operator on the current slow coefficient. Installing that coefficient
leaves the forcing equal to its value from the previous stage. -/
theorem inward_residual_joint_eq_log_heat_sub_chart (P d Λ : ℕ) (ℓ : ℝ)
    {c : ℕ → ℝ} (hc : c 0 = 1)
    (hrec : ∀ n : ℕ, 0 < n →
      (n : ℝ) * radialStationaryLogCoeff c n = c n - (if n = 1 then 2 else 0))
    (F H : ℕ → SlowProfile a) {i : ℕ} (hi : 2 ≤ i)
    (hF : ∀ j < i - 1, ∀ z : profileDomain a, F j z 0 = 0)
    (G : SlowProfile a) (z : profileDomain a) :
    let Gb := radialPotentialCoeff a c ℓ
    let H' := Function.update H (i - 2) G
    profileResidualCoeff (inwardProfileOperators a P d Λ) (kappa a) (ell a ℓ) i F H' Gb z 0 =
      2 * (inwardLogHeatProfile P d Λ F H Gb i z 0 -
        inwardChartHeatOperator (fun w ↦ G.representative w 0) z) := by
  intro Gb H'
  rw [inward_residual_joint_eq_heat_defect P d Λ ℓ hc hrec F H' hi hF z]
  have hsrc := inward_joint_heat_source_eq_of_earlier_potentials P d Λ
    (F := F) (F' := F) (H := H') (H' := H) Gb (fun _ _ ↦ rfl)
    (fun j hj ↦ Function.update_of_ne hj.ne _ _) z
  dsimp only at hsrc
  rw [hsrc, ← inwardLogHeatProfile_apply_zero]
  rw [show H' (i - 2) = G from Function.update_self _ _ _]

end NLW
