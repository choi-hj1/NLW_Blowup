module

public import NLW.Acoustic.SeedTrialOpBall
public import NLW.Acoustic.SeedTrialOpCovariance
public import NLW.Acoustic.SeedTrialOpRadialJets
public import NLW.Radial.HyperboloidCartesian
import NLW.Acoustic.SeedTrialOpChart
import NLW.Acoustic.SeedTrialOpRadialFrame
import NLW.Radial.BallEllipticEven
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The radial background satisfies the base bounds of the trial operator

Proof of Lemma 6.2 in the ball. In the hyperbolic chart recentered at any point of the ball, given
the radial bounds `SeedTrialOpRadialBounds`, the first and second jets of the radial background, the
ratio `α / W_b` and the normalized contraction of its Hessian with its gradient have derivatives of
polynomial size in `1 / ε`.
-/

public section

open Filter Set
open scoped BigOperators ContDiff RealInnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "ST" => ℝ × Space
local notation "Slow" => Angles × Space

/-- The radial background in the chart recentered at `x`. -/
@[expose] noncomputable def seedTrialOpChartBase (g : ℝ → ℝ) (x : Space) (q : ST) : ℝ :=
  hyperboloidReferenceHeight g (joinedHyperboloidBoost q.2 (-x))

variable {g : ℝ → ℝ}

theorem contDiff_seedTrialOpChartBase (hg : ContDiff ℝ ∞ g) (hge : Function.Even g) (x : Space) :
    ContDiff ℝ ∞ (seedTrialOpChartBase g x) :=
  (contDiff_hyperboloidReferenceHeight hg hge).comp
    ((contDiff_joinedHyperboloidBoost_fixed (-x)).comp contDiff_snd)

private theorem contDiff_reference_snd (hg : ContDiff ℝ ∞ g) (hge : Function.Even g) :
    ContDiff ℝ ∞ (fun q : ST => hyperboloidReferenceHeight g q.2) :=
  (contDiff_hyperboloidReferenceHeight hg hge).comp contDiff_snd

/-- The spacelike factor of the background in the recentered chart. -/
theorem seedSpacelike_seedTrialOpChartBase (b : OrthonormalBasis (Fin 3) ℝ Space)
    (hg : ContDiff ℝ ∞ g) (hge : Function.Even g) (x : Space) (z : ST) :
    seedSpacelike (acousticInteriorCartesianFirst b (seedTrialOpChartBase g x) z) =
      1 - deriv g (acousticChartRadius (-x) z.2) ^ 2 := by
  have hG := contDiff_reference_snd hg hge
  have h := seedSpacelike_comp_boost b b (c := -x) (z := z) (hG.differentiable (by simp) _)
  change seedSpacelike (acousticInteriorCartesianFirst b (seedTrialOpChartBase g x) z) = _ at h
  rw [h, seedSpacelike_acousticInteriorCartesianFirst_eq_dual b (hG.differentiable (by simp) _)]
  change 1 - ‖hyperboloidDualVector _ (gradient (hyperboloidReferenceHeight g) _)‖ ^ 2 = _
  rw [norm_hyperboloidDualVector_gradient_reference_sq (hg.of_le (by simp)) hge]
  rfl

/-- The contraction of the Hessian with the gradient in the recentered chart. -/
theorem seedTrialOpChartBase_contraction (b : OrthonormalBasis (Fin 3) ℝ Space)
    (hg : ContDiff ℝ ∞ g) (hge : Function.Even g) (x : Space) (z : ST) :
    let p := acousticInteriorCartesianFirst b (seedTrialOpChartBase g x) z
    let H := acousticInteriorCartesianSecond b (seedTrialOpChartBase g x) z
    ∑ i, ∑ j, H.1 i j * (p.2 i * p.2 j) =
      deriv g (acousticChartRadius (-x) z.2) ^ 2 *
        deriv (deriv g) (acousticChartRadius (-x) z.2) := by
  have hG := contDiff_reference_snd hg hge
  obtain ⟨e', he⟩ := exists_basis_boost b z.2 (-x)
  have h1 := acousticInteriorCartesianFirst_comp_boost he (hG.differentiable (by simp) _)
  have h2 := acousticInteriorCartesianSecond_comp_boost he (hG.contDiffAt.of_le (by simp))
  change acousticInteriorCartesianFirst b (seedTrialOpChartBase g x) z = _ at h1
  change acousticInteriorCartesianSecond b (seedTrialOpChartBase g x) z = _ at h2
  intro p H
  have h3 := seedTrialOp_radial_contraction e' hg hge z.1 (joinedHyperboloidBoost z.2 (-x))
  simp only [p, H, h1, h2]
  exact h3

private theorem jet_of_radial {m : ℕ} {A : ℝ} {h : ℝ → ℝ} (x : Space) (θ : Angles)
    (hs : ContDiff ℝ ∞ (fun z => h (acousticChartRadius (-x) z)))
    (hA : ∀ i ≤ m, ‖iteratedFDeriv ℝ i (fun z => h (acousticChartRadius (-x) z)) 0‖ ≤ A) :
    SeedTrialOpJet m (fun w : Slow => h (acousticChartRadius (-x) w.2)) (θ, 0) A :=
  SeedTrialOpJet.comp_clm (L := ContinuousLinearMap.snd ℝ Angles Space) (y := (θ, 0))
    (ContinuousLinearMap.norm_snd_le ℝ Angles Space)
    (.of_forall_le (hs.contDiffAt.of_le (by exact_mod_cast le_top)) hA)

private theorem contDiff_radial {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) (he : Function.Even h)
    (x : Space) : ContDiff ℝ ∞ (fun z => h (acousticChartRadius (-x) z)) :=
  (contDiff_hyperboloidReferenceHeight hh he).comp (contDiff_joinedHyperboloidBoost_fixed (-x))

/-- The jets of the background are those of its difference from the axis value. -/
private theorem chartBase_jets (b : OrthonormalBasis (Fin 3) ℝ Space) (g : ℝ → ℝ) (x : Space)
    (w : Slow) :
    let V : Slow → ℝ := fun w => g (acousticChartRadius (-x) w.2) - g 0
    acousticInteriorCartesianFirst b (seedInputsOrbit 1 0 V w.1) (0, w.2) =
        acousticInteriorCartesianFirst b (seedTrialOpChartBase g x) (0, w.2) ∧
      acousticInteriorCartesianSecond b (seedInputsOrbit 1 0 V w.1) (0, w.2) =
        acousticInteriorCartesianSecond b (seedTrialOpChartBase g x) (0, w.2) := by
  intro V
  have h : fderiv ℝ (seedInputsOrbit 1 0 V w.1) = fderiv ℝ (seedTrialOpChartBase g x) := by
    funext q
    change fderiv ℝ (fun q => seedTrialOpChartBase g x q - g 0) q = _
    exact fderiv_sub_const _
  constructor
  · simp only [acousticInteriorCartesianFirst, h]
  · simp only [acousticInteriorCartesianSecond, h]

private theorem contDiff_ratios {v w : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) (hw : ContDiff ℝ ∞ w)
    (hne : ∀ t, 1 - v t ^ 2 ≠ 0) (α : ℝ) : ContDiff ℝ ∞ (fun t => α / (1 - v t ^ 2)) ∧
      ContDiff ℝ ∞ (fun t => v t ^ 2 * w t / (1 - v t ^ 2)) := by
  have h2 : ContDiff ℝ ∞ (fun t => v t ^ 2) := hv.pow 2
  have hden : ContDiff ℝ ∞ (fun t => 1 - v t ^ 2) := contDiff_const.sub h2
  have hnum : ContDiff ℝ ∞ (fun t => v t ^ 2 * w t) := h2.mul hw
  exact ⟨contDiff_const.div hden hne, hnum.div hden hne⟩

private theorem gap_jet {m : ℕ} {α A B : ℝ} (b : OrthonormalBasis (Fin 3) ℝ Space)
    (hg : ContDiff ℝ ∞ g) (hge : Function.Even g)
    (hs : ContDiff ℝ ∞ (fun t => α / (1 - deriv g t ^ 2)))
    (he : Function.Even (fun t => α / (1 - deriv g t ^ 2))) (x : Space) (θ : Angles) (hAB : A ≤ B)
    (h : ∀ i ≤ m + 2, ‖iteratedFDeriv ℝ i
      (fun z => (fun t => α / (1 - deriv g t ^ 2)) (acousticChartRadius (-x) z)) 0‖ ≤ A) :
    SeedTrialOpJet m (fun w : Slow => α / seedSpacelike
      (acousticInteriorCartesianFirst b (seedTrialOpChartBase g x) (0, w.2))) (θ, 0) B := by
  have h1 := (jet_of_radial (h := fun t => α / (1 - deriv g t ^ 2)) x θ (contDiff_radial hs he x)
    fun i hi => h i (hi.trans (Nat.le_add_right m 2))).mono hAB
  refine h1.congr (Eventually.of_forall fun w => ?_)
  change α / seedSpacelike _ = α / (1 - deriv g (acousticChartRadius (-x) w.2) ^ 2)
  rw [seedSpacelike_seedTrialOpChartBase b hg hge x (0, w.2)]

private theorem contraction_jet {m : ℕ} {A B : ℝ} (b : OrthonormalBasis (Fin 3) ℝ Space)
    (hg : ContDiff ℝ ∞ g) (hge : Function.Even g)
    (hs : ContDiff ℝ ∞ (fun t => deriv g t ^ 2 * deriv (deriv g) t / (1 - deriv g t ^ 2)))
    (he : Function.Even (fun t => deriv g t ^ 2 * deriv (deriv g) t / (1 - deriv g t ^ 2)))
    (x : Space) (θ : Angles) (hAB : A ≤ B)
    (h : ∀ i ≤ m + 2, ‖iteratedFDeriv ℝ i (fun z =>
      (fun t => deriv g t ^ 2 * deriv (deriv g) t / (1 - deriv g t ^ 2))
        (acousticChartRadius (-x) z)) 0‖ ≤ A) :
    SeedTrialOpJet m (fun w : Slow => (∑ i, ∑ j,
      (acousticInteriorCartesianSecond b (seedTrialOpChartBase g x) (0, w.2)).1 i j *
        ((acousticInteriorCartesianFirst b (seedTrialOpChartBase g x) (0, w.2)).2 i *
          (acousticInteriorCartesianFirst b (seedTrialOpChartBase g x) (0, w.2)).2 j)) /
      seedSpacelike (acousticInteriorCartesianFirst b (seedTrialOpChartBase g x) (0, w.2)))
        (θ, 0) B := by
  have h1 := (jet_of_radial
    (h := fun t => deriv g t ^ 2 * deriv (deriv g) t / (1 - deriv g t ^ 2)) x θ
    (contDiff_radial hs he x) fun i hi => h i (hi.trans (Nat.le_add_right m 2))).mono hAB
  refine h1.congr (Eventually.of_forall fun w => ?_)
  have h2 := seedTrialOpChartBase_contraction b hg hge x (0, w.2)
  exact congrArg₂ (· / ·) h2 (seedSpacelike_seedTrialOpChartBase b hg hge x (0, w.2))

/-- The first and the second jet of the background from the derivatives of its potential. -/
private theorem exists_chartBase_jets_le (m : ℕ) : ∃ C ≥ (1 : ℝ), ∀ (b : OrthonormalBasis (Fin 3) ℝ Space)
    {g : ℝ → ℝ} (_ : ContDiff ℝ ∞ g) (_ : Function.Even g) (x : Space) (θ : Angles) {A B : ℝ},
      C * A ≤ B →
      (∀ i ≤ m + 2, ‖iteratedFDeriv ℝ i (fun z => g (acousticChartRadius (-x) z) - g 0) 0‖ ≤ A) →
      ∀ (P : Slow → SeedFirstJet 3) (Q : Slow → SeedHessianJet 3),
      (∀ w, P w = acousticInteriorCartesianFirst b (seedTrialOpChartBase g x) (0, w.2)) →
      (∀ w, Q w = acousticInteriorCartesianSecond b (seedTrialOpChartBase g x) (0, w.2)) →
      (SeedTrialOpJet m (fun w => (P w).1) (θ, 0) B ∧
        ∀ i, SeedTrialOpJet m (fun w => (P w).2 i) (θ, 0) B) ∧
      (∀ i j, SeedTrialOpJet m (fun w => (Q w).1 i j) (θ, 0) B) ∧
        (∀ i, SeedTrialOpJet m (fun w => (Q w).2.1 i) (θ, 0) B) ∧
          SeedTrialOpJet m (fun w => (Q w).2.2) (θ, 0) B := by
  obtain ⟨C₁, hC₁, hfirst⟩ := exists_iteratedFDeriv_orbitFirst_le m
  obtain ⟨C₂, hC₂, hsecond⟩ := exists_iteratedFDeriv_orbitSecond_le m
  refine ⟨C₁ + C₂, by linarith, ?_⟩
  intro b g hg hge x θ A B hAB hA P Q hP hQ
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 (Nat.zero_le _))
  let V : Slow → ℝ := fun w => g (acousticChartRadius (-x) w.2) - g 0
  have hge0 : Function.Even (fun t => g t - g 0) := fun t => by simp only [hge t]
  have hrad := contDiff_radial (hg.sub contDiff_const) hge0 x
  have hVs : ContDiff ℝ ∞ V := hrad.comp contDiff_snd
  have hVn (n : ℕ) : ContDiff ℝ n V := hVs.of_le (by exact_mod_cast le_top)
  have hV : ∀ i ≤ m + 2, ‖iteratedFDeriv ℝ i V (θ, 0)‖ ≤ A :=
    (jet_of_radial (h := fun t => g t - g 0) x θ hrad hA).le
  have hΩ : ‖(1 : ℝ)⁻¹ • (0 : Angles)‖ ≤ 1 := by
    rw [smul_zero, norm_zero]
    exact zero_le_one
  obtain ⟨⟨hp1, hp2⟩, hp⟩ := hfirst b 1 0 θ (hVn _) le_rfl hΩ fun i hi => hV i (by omega)
  obtain ⟨⟨hH1, hH2, hH3⟩, hH⟩ := hsecond b 1 0 θ (hVn _) le_rfl hΩ hV
  have hle₁ : C₁ * 1 * A ≤ B := le_trans (by nlinarith) hAB
  have hle₂ : C₂ * 1 ^ 2 * A ≤ B := le_trans (by nlinarith) hAB
  have hfst (w : Slow) : acousticInteriorCartesianFirst b (seedInputsOrbit 1 0 V w.1) (0, w.2) =
      P w := (chartBase_jets b g x w).1.trans (hP w).symm
  have hsnd (w : Slow) : acousticInteriorCartesianSecond b (seedInputsOrbit 1 0 V w.1) (0, w.2) =
      Q w := (chartBase_jets b g x w).2.trans (hQ w).symm
  simp only [hfst] at hp1 hp2 hp
  simp only [hsnd] at hH1 hH2 hH3 hH
  exact ⟨⟨.of_forall_le hp1.contDiffAt fun i hi => (hp i hi).1.trans hle₁,
    fun j => .of_forall_le (hp2 j).contDiffAt fun i hi => ((hp i hi).2 j).trans hle₁⟩,
    fun j l => .of_forall_le (hH1 j l).contDiffAt fun i hi => ((hH i hi).1 j l).trans hle₂,
    fun j => .of_forall_le (hH2 j).contDiffAt fun i hi => ((hH i hi).2.1 j).trans hle₂,
    .of_forall_le hH3.contDiffAt fun i hi => (hH i hi).2.2.trans hle₂⟩

private theorem odd_deriv (hge : Function.Even g) (t : ℝ) : deriv g (-t) = -deriv g t := by
  have h' := deriv_comp_neg g t
  rw [show (fun x => g (-x)) = g from funext hge] at h'
  rw [h', neg_neg]

private theorem even_deriv_deriv (hge : Function.Even g) (t : ℝ) :
    deriv (deriv g) (-t) = deriv (deriv g) t := by
  have h' := deriv_comp_neg (deriv g) t
  rw [show (fun x => deriv g (-x)) = -deriv g from funext (odd_deriv hge), deriv.neg] at h'
  linarith

/-- Proof of Lemma 6.2 in the ball: from the radial bounds on `0 ≤ ρ ≤ X`, the radial background
satisfies the base bounds in the chart recentered at every point of the ball of radius `X`,
uniformly in the point. -/
theorem exists_seedTrialOpBase_background (m N : ℕ) : ∃ k : ℕ, ∀ᶠ ε : ℝ in 𝓝[>] 0,
    ∀ {α X : ℝ} {g : ℝ → ℝ}, ContDiff ℝ ∞ g → Function.Even g → (∀ t, deriv g t ^ 2 < 1) →
      1 ≤ X → SeedTrialOpRadialBounds (2 * (m + 2)) N ε α X g →
      ∀ (b : OrthonormalBasis (Fin 3) ℝ Space) (θ : Angles) (x : Space), Real.arsinh ‖x‖ ≤ X →
        SeedTrialOpBase m k ε⁻¹ α
          (fun w : Slow => acousticInteriorCartesianFirst b (seedTrialOpChartBase g x) (0, w.2))
          (fun w : Slow => acousticInteriorCartesianSecond b (seedTrialOpChartBase g x) (0, w.2))
          (θ, 0) := by
  obtain ⟨C, hC, hrad⟩ := exists_iteratedFDeriv_even_chartRadius_le (m + 2)
  obtain ⟨C₁, hC₁, hjets⟩ := exists_chartBase_jets_le m
  refine ⟨N + 2, ?_⟩
  have hinf : Tendsto (fun ε : ℝ => ε⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
  filter_upwards [hinf.eventually_ge_atTop (C + C₁ + 1)] with ε hε
  intro α X g hg hge hv hX hB b θ x hx
  have h0 : 0 ≤ ε⁻¹ := by linarith
  have h1 : 1 ≤ ε⁻¹ := by linarith
  have hradius : max 1 (acousticChartRadius (-x) 0) ≤ X := by
    refine max_le hX (le_of_eq_of_le ?_ hx)
    rw [acousticChartRadius, seedLocal_boost_pole]
  have key (h : ℝ → ℝ) (hh : ContDiff ℝ ∞ h) (he : Function.Even h)
      (hb : ∀ j ≤ 2 * (m + 2), ∀ s ∈ Icc 0 X, |iteratedDeriv j h s| ≤ ε⁻¹ ^ N) :
      ∀ i ≤ m + 2, ‖iteratedFDeriv ℝ i (fun z => h (acousticChartRadius (-x) z)) 0‖ ≤
        ε⁻¹ ^ (N + 1) := fun i hi =>
    (hrad h hh he 0 (-x) _ (by rw [norm_zero]; exact zero_le_one)
      (fun j hj s hs hs' => hb j hj s ⟨hs, hs'.trans hradius⟩) i hi).trans (by
        rw [pow_succ']
        exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg h0 N))
  have hpow1 : ε⁻¹ ^ (N + 1) ≤ ε⁻¹ ^ (N + 2) := pow_le_pow_right₀ h1 (by omega)
  have hle : C₁ * ε⁻¹ ^ (N + 1) ≤ ε⁻¹ ^ (N + 2) := by
    rw [pow_succ' _ (N + 1)]
    exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg h0 _)
  have hne (t : ℝ) : 1 - deriv g t ^ 2 ≠ 0 := (sub_pos.mpr (hv t)).ne'
  have hv' : ContDiff ℝ ∞ (deriv g) := (contDiff_infty_iff_deriv.mp hg).2
  obtain ⟨hs₁, hs₂⟩ := contDiff_ratios hv' (contDiff_infty_iff_deriv.mp hv').2 hne α
  have hge0 : Function.Even (fun t => g t - g 0) := fun t => by simp only [hge t]
  have hj := hjets b hg hge x θ hle
    (key (fun t => g t - g 0) (hg.sub contDiff_const) hge0 hB.potential) _ _ (fun _ => rfl)
      (fun _ => rfl)
  have he₁ : Function.Even (fun t => α / (1 - deriv g t ^ 2)) := fun t => by
    simp only [odd_deriv hge, neg_sq]
  have he₂ : Function.Even (fun t => deriv g t ^ 2 * deriv (deriv g) t / (1 - deriv g t ^ 2)) :=
    fun t => by simp only [odd_deriv hge, even_deriv_deriv hge, neg_sq]
  have hk₁ := key (fun t => α / (1 - deriv g t ^ 2)) hs₁ he₁ hB.ratio
  have hk₂ := key (fun t => deriv g t ^ 2 * deriv (deriv g) t / (1 - deriv g t ^ 2)) hs₂ he₂
    hB.contraction
  have hgap := gap_jet b hg hge hs₁ he₁ x θ hpow1 hk₁
  have hcon := contraction_jet b hg hge hs₂ he₂ x θ hpow1 hk₂
  have hz : seedSpacelike
      (acousticInteriorCartesianFirst b (seedTrialOpChartBase g x) (0, (0 : Space))) ≠ 0 := by
    rw [seedSpacelike_seedTrialOpChartBase b hg hge x]
    exact hne _
  exact ⟨hj.1.1, hj.1.2, hj.2.1, hj.2.2.1, hj.2.2.2, hgap, hcon, hz⟩

end NLW
