module

public import NLW.Acoustic.SeedTaperDeriv
public import NLW.Angular.LayerActualMotionJets
import NLW.Angular.InwardSelectedCoreMean
import NLW.Angular.MeanDerivative
import NLW.Angular.WithinIntegration
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The angular mean and the time inverse in the class of the layer

Section 4.2: the recursion splits each source into its mean over the two angles and the rest, and
inverts the time derivative `∂_Ω = (∂₁ + √2 ∂₂)/P` on the rest. Both operations act at a fixed
radius and a fixed chart position, and both preserve the class.
-/

public section

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => ℝ × (ℝ × ℝ)
local notation "Lift" => (ℝ × (ℝ × ℝ)) × (ℝ × ℝ)

variable {K : Type*} {W : SeedTaperWindow K} {f g : K → Lift → ℝ} {n : ℕ}

/-- The mean over the two angles at fixed radius and chart position. -/
@[expose] def seedTaperMean (f : K → Lift → ℝ) (k : K) (q : Lift) : ℝ :=
  angularMean fun α ↦ f k (q.1, α)

/-- The inverse of the time derivative on the part without angular mean. -/
@[expose] def seedTaperTimeInv (P : ℕ) (f : K → Lift → ℝ) (k : K) (q : Lift) : ℝ :=
  layerMovingDefectPrimitive P 0 (f k) q

/-- The direction of the time derivative on the two angles. -/
@[expose] def seedTaperTimeDir (P : ℕ) : Lift := (0, (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ)))

/-- A smooth periodic family (`SeedTaperReg`) agrees near each slow point with a
globally smooth periodic function. -/
theorem SeedTaperReg.exists_global (h : SeedTaperReg W f) (k : K) {z₀ : Slow}
    (hz : z₀ ∈ W.slab k) :
    ∃ F : Lift → ℝ, ContDiff ℝ ∞ F ∧
      (∀ z t, Function.Periodic (fun s ↦ F (z, (s, t))) (2 * Real.pi)) ∧
      (∀ z s, Function.Periodic (fun t ↦ F (z, (s, t))) (2 * Real.pi)) ∧
      ∀ᶠ z in 𝓝 z₀, ∀ α : Angles, F (z, α) = f k (z, α) := by
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp (W.isOpen_slab k) z₀ hz
  let χ : ContDiffBump z₀ := ⟨R / 4, R / 2, by positivity, by linarith only [hR]⟩
  have hzero : ∀ z, z ∉ W.slab k → χ z = 0 := fun z hz' ↦ by
    apply χ.zero_of_le_dist
    by_contra! hlt
    exact hz' (hball (Metric.mem_ball.mpr (hlt.trans (half_lt_self hR))))
  refine ⟨fun q ↦ χ q.1 * f k q, ?_, fun z t s ↦ ?_, fun z s t ↦ ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro q
    by_cases hq : q.1 ∈ W.slab k
    · exact (χ.contDiff.contDiffAt.comp q contDiffAt_fst).mul (h.contDiffAt ⟨hq, mem_univ _⟩)
    · have hfar : ∀ᶠ p : Lift in 𝓝 q, R / 2 < dist p.1 z₀ := by
        have h1 : R / 2 < dist q.1 z₀ := by
          by_contra! hle
          exact hq (hball (Metric.mem_ball.mpr (hle.trans_lt (half_lt_self hR))))
        exact (continuous_fst.dist continuous_const).continuousAt.eventually (lt_mem_nhds h1)
      refine contDiffAt_const (c := (0 : ℝ)) |>.congr_of_eventuallyEq ?_
      filter_upwards [hfar] with p hp
      rw [χ.zero_of_le_dist hp.le, zero_mul]
  · by_cases hz' : z ∈ W.slab k
    · exact congrArg (χ z * ·) (h.per₁ k z hz' t s)
    · change χ z * _ = χ z * _
      rw [hzero z hz', zero_mul, zero_mul]
  · by_cases hz' : z ∈ W.slab k
    · exact congrArg (χ z * ·) (h.per₂ k z hz' s t)
    · change χ z * _ = χ z * _
      rw [hzero z hz', zero_mul, zero_mul]
  · filter_upwards [χ.eventuallyEq_one] with z hz' α
    rw [hz', Pi.one_apply, one_mul]

private theorem eventually_lift {z₀ : Slow} {p : Slow → Prop} (h : ∀ᶠ z in 𝓝 z₀, p z)
    (α : Angles) : ∀ᶠ q : Lift in 𝓝 (z₀, α), p q.1 :=
  (continuous_fst.tendsto (z₀, α)).eventually h

private theorem jet_global {F : Lift → ℝ} {k : K} {z₀ : Slow}
    (he : ∀ᶠ z in 𝓝 z₀, ∀ α : Angles, F (z, α) = f k (z, α)) (α : Angles) (j : ℕ) :
    iteratedFDeriv ℝ j F (z₀, α) = iteratedFDeriv ℝ j (f k) (z₀, α) :=
  (Filter.EventuallyEq.iteratedFDeriv ℝ (f₁ := F) (f₂ := f k)
    ((eventually_lift he α).mono fun q hq ↦ hq q.2) j).eq_of_nhds

private theorem contDiff_mean {F : Lift → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (fun q : Lift ↦ angularMean fun α ↦ F (q.1, α)) := by
  have h1 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : E × ℝ → ℝ}
      (hG : ContDiff ℝ ∞ G) : ContDiff ℝ ∞ (fun p ↦ ∫ t in (0 : ℝ)..(2 * Real.pi), G (p, t)) := by
    have h2 : (fun p ↦ ∫ t in (0 : ℝ)..(2 * Real.pi), G (p, t)) =
        fun p ↦ (2 * Real.pi) * ∫ t in (0 : ℝ)..1, G (p, t * (2 * Real.pi)) := by
      funext p
      have h := intervalIntegral.integral_comp_mul_right (fun t ↦ G (p, t)) (a := 0) (b := 1)
        Real.two_pi_pos.ne'
      rw [h, zero_mul, one_mul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne',
        one_mul]
    rw [h2]
    refine contDiff_const.mul ?_
    rw [← contDiffOn_univ]
    exact contDiffOn_unit_intervalIntegral (F := fun p t ↦ G (p, t * (2 * Real.pi)))
      convex_univ uniqueDiffOn_univ
        ((hG.comp (by fun_prop :
          ContDiff ℝ ∞ fun p : E × ℝ ↦ (p.1, p.2 * (2 * Real.pi)))).contDiffOn)
  have h3 : ContDiff ℝ ∞ (fun p : Lift × ℝ ↦ ∫ t in (0 : ℝ)..(2 * Real.pi),
      F (p.1.1, (p.2, t))) :=
    h1 (G := fun p : (Lift × ℝ) × ℝ ↦ F (p.1.1.1, (p.1.2, p.2))) (hF.comp (by fun_prop))
  exact (h1 (G := fun p : Lift × ℝ ↦ ∫ t in (0 : ℝ)..(2 * Real.pi), F (p.1.1, (p.2, t)))
    h3).div_const _

theorem SeedTaperReg.mean (h : SeedTaperReg W f) : SeedTaperReg W (seedTaperMean f) := by
  refine ⟨fun k q hq ↦ ?_, fun k z _ t s ↦ rfl, fun k z _ s t ↦ rfl⟩
  obtain ⟨F, hF, -, -, he⟩ := h.exists_global k hq.1
  refine ((contDiff_mean hF).contDiffAt.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [eventually_lift he q.2] with p hp
  exact congrArg angularMean (funext fun α ↦ (hp α).symm)

/-- The angular mean preserves the class. -/
theorem SeedTaperClass.mean (h : SeedTaperClass W f) : SeedTaperClass W (seedTaperMean f) := by
  intro n
  obtain ⟨hr, C, hC, b, hb⟩ := h n
  refine ⟨hr.mean, C + (C + C), by positivity, b, fun k q hq j hj ↦ ?_⟩
  obtain ⟨F, hF, -, -, he⟩ := hr.exists_global k hq.1
  have h1 (α : Angles) : LayerMovingJetLE n (q.1, α) F (C * W.wt q ^ b) := fun j hj ↦ by
    rw [jet_global he α j]
    exact hb k (q.1, α) ⟨hq.1, mem_univ _⟩ j hj
  have h2 := layerMoving_centered_jet_le hF q.1 q.2 h1 j hj
  have hm := contDiff_mean hF
  have h3 : (fun p : Lift ↦ angularMean fun α ↦ F (p.1, α)) =
      F - fun p : Lift ↦ F p - angularMean fun α ↦ F (p.1, α) := by
    funext p
    simp only [Pi.sub_apply, sub_sub_cancel]
  have h4 : seedTaperMean f k =ᶠ[𝓝 q] fun p : Lift ↦ angularMean fun α ↦ F (p.1, α) := by
    filter_upwards [eventually_lift he q.2] with p hp
    exact congrArg angularMean (funext fun α ↦ (hp α).symm)
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ h4 j).eq_of_nhds, h3,
    iteratedFDeriv_sub_apply (hF.contDiffAt.of_le (by simp))
      ((hF.sub hm).contDiffAt.of_le (by simp)), add_mul]
  refine (norm_sub_le _ _).trans (add_le_add (h1 q.2 j hj) ?_)
  rw [add_mul]
  exact h2

/-- The time inverse of a smooth periodic family: it is regular, its time
derivative is the part without mean, and it has mean zero. -/
theorem SeedTaperReg.timeInv (h : SeedTaperReg W f) {P : ℕ} (hP : 0 < P) :
    SeedTaperReg W (seedTaperTimeInv P f) ∧ ∀ k, ∀ q ∈ W.dom k,
      seedTaperDir (seedTaperTimeDir P) (seedTaperTimeInv P f) k q =
        f k q - seedTaperMean f k q ∧ seedTaperMean (seedTaperTimeInv P f) k q = 0 := by
  have hloc {k : K} {q : Lift} (hq : q ∈ W.dom k) {F : Lift → ℝ}
      (he : ∀ᶠ z in 𝓝 q.1, ∀ α : Angles, F (z, α) = f k (z, α)) :
      ∀ᶠ z in 𝓝 q.1, ∀ α : Angles,
        layerMovingDefectPrimitive P 0 F (z, α) = seedTaperTimeInv P f k (z, α) := by
    filter_upwards [he] with z hz α
    have h1 : (fun θ ↦ (F (z, θ) : ℂ)) = fun θ ↦ (f k (z, θ) : ℂ) :=
      funext fun θ ↦ congrArg Complex.ofReal (hz θ)
    simp only [seedTaperTimeInv, layerMovingDefectPrimitive, inwardTemporalCorrector,
      layerFastInverse, h1]
  have hsm {k : K} {q : Lift} (hq : q ∈ W.dom k) :
      ContDiffAt ℝ ∞ (seedTaperTimeInv P f k) q := by
    obtain ⟨F, hF, hF₁, hF₂, he⟩ := h.exists_global k hq.1
    refine (contDiff_layerMovingDefectPrimitive_of_periodic (P := P) (d := 0) hF hF₁
      hF₂).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [eventually_lift (hloc hq he) q.2] with p hp
    exact (hp p.2).symm
  have hper (z : Slow) (k : K) (α : Angles) :
      seedTaperTimeInv P f k (z, α) = (layerFastInverse P 0
        (fun y ↦ torusTiltLatticeCoeff fun θ ↦ (f k (y, θ) : ℂ)) z α 0).re := rfl
  refine ⟨⟨fun k q hq ↦ (hsm hq).contDiffWithinAt, fun k z _ t s ↦ ?_, fun k z _ s t ↦ ?_⟩,
    fun k q hq ↦ ?_⟩
  · exact congrArg Complex.re ((layer_fast_inverse_periodic P 0
      (fun y ↦ torusTiltLatticeCoeff fun θ ↦ (f k (y, θ) : ℂ)) z (0, t) 0).1 s)
  · exact congrArg Complex.re ((layer_fast_inverse_periodic P 0
      (fun y ↦ torusTiltLatticeCoeff fun θ ↦ (f k (y, θ) : ℂ)) z (s, 0) 0).2 t)
  · obtain ⟨F, hF, hF₁, hF₂, he⟩ := h.exists_global k hq.1
    have h0 := he.self_of_nhds
    have h1 := (hloc hq he).self_of_nhds
    obtain ⟨hm, hd⟩ := layerMovingDefectPrimitive_spec hP 0 hF hF₁ hF₂ q.1
    constructor
    · have h2 := hd q.2
      simp only [h0, h1] at h2
      have h3 : HasDerivAt (fun t : ℝ ↦ q + t • seedTaperTimeDir P) (seedTaperTimeDir P) 0 := by
        have h8 := ((hasDerivAt_id' (0 : ℝ)).smul_const (seedTaperTimeDir P)).const_add q
        rwa [one_smul] at h8
      have h4 := ((hsm hq).differentiableAt (by simp)).hasFDerivAt
      have h5 : q = q + (0 : ℝ) • seedTaperTimeDir P := by rw [zero_smul, add_zero]
      have h6 := (h5 ▸ h4 : HasFDerivAt (seedTaperTimeInv P f k)
        (fderiv ℝ (seedTaperTimeInv P f k) q) (q + (0 : ℝ) • seedTaperTimeDir P)).comp_hasDerivAt
          0 h3
      have h7 : (seedTaperTimeInv P f k ∘ fun t : ℝ ↦ q + t • seedTaperTimeDir P) =
          fun t ↦ seedTaperTimeInv P f k
            (q.1, q.2 + t • (1 / (P : ℝ), Real.sqrt 2 / (P : ℝ))) := by
        funext t
        refine congrArg (seedTaperTimeInv P f k) (Prod.ext ?_ rfl)
        change q.1 + t • (0 : Slow) = q.1
        rw [smul_zero, add_zero]
      rw [h7] at h6
      exact h6.unique h2
    · simp only [h1] at hm
      exact hm

/-- The time inverse preserves the class (Section 4.1: the torus inversion loses finitely many
derivatives). -/
theorem SeedTaperClass.timeInv (h : SeedTaperClass W f) {P : ℕ} (hP : 0 < P) :
    SeedTaperClass W (seedTaperTimeInv P f) := by
  intro n
  obtain ⟨hr, C, hC, b, hb⟩ := h (n + 2 * (n + 9))
  let D := 2 ^ n * (1 * (3 ^ n * (((P : ℝ) * (2 ^ (n + 9) * (2 ^ (n + 9) * (2 ^ (n + 9) * C)))) *
    ∑' q : WaveLattice, (latticeWeight q)⁻¹ ^ 8)))
  have hS : 0 ≤ ∑' q : WaveLattice, (latticeWeight q)⁻¹ ^ 8 := tsum_nonneg fun q ↦
    (by decide : Even 8).pow_nonneg _
  refine ⟨(hr.timeInv hP).1, D, by positivity, b, fun k q hq j hj ↦ ?_⟩
  obtain ⟨F, hF, hF₁, hF₂, he⟩ := hr.exists_global k hq.1
  have hw : 0 ≤ W.wt q ^ b := pow_nonneg (zero_le_one.trans (W.one_le_wt hq)) _
  have h1 := layer_actual_motion_correction_jets (P := P) (d := 0) (n := n) hF hF₁ hF₂
    (χ := fun _ ↦ 1) contDiff_const q (B := C * W.wt q ^ b) (K := 1) (by positivity) zero_le_one
    (fun θ _ j hj ↦ by
      rw [jet_global he θ j]
      exact hb k (q.1, θ) ⟨hq.1, mem_univ _⟩ j hj)
    (fun j _ ↦ by
      cases j with
      | zero => simp
      | succ j => simp [iteratedFDeriv_succ_const]) j hj
  have h2 : seedTaperTimeInv P f k =ᶠ[𝓝 q] layerActualMotionCorrection P 0 (fun _ ↦ 1) F := by
    filter_upwards [eventually_lift he q.2] with p hp
    have h3 : (fun θ ↦ (F (p.1, θ) : ℂ)) = fun θ ↦ (f k (p.1, θ) : ℂ) :=
      funext fun θ ↦ congrArg Complex.ofReal (hp θ)
    simp only [seedTaperTimeInv, layerActualMotionCorrection, layerMovingDefectPrimitive,
      inwardTemporalCorrector, layerFastInverse, h3, one_mul]
  rw [(Filter.EventuallyEq.iteratedFDeriv ℝ h2 j).eq_of_nhds]
  refine h1.trans (le_of_eq ?_)
  simp only [D]
  ring

end NLW
