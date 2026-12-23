module

public import NLW.Acoustic.OutwardFoliationRadial
public import NLW.Acoustic.OutwardFoliationCoefficients
import all NLW.Acoustic.OutwardFoliationRadial
import all NLW.Acoustic.TimeLineClosePerturbed
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The undamped base at all angles

Theorem 3(i) and Theorem 2, (P1). The convergence of the base family is stated along the orbit of
the clock through the origin. The clock direction has irrational slope, so its orbit is dense modulo
the periods. Hence the clock derivative and the three spatial derivatives converge, and the strict
graph condition of the undamped base holds, at all angles. Periodicity of the undamped base is a
hypothesis: the convergence along one orbit does not determine it off the orbit.
-/

public section

noncomputable section

open Filter Function Metric Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "ST" => ℝ × Space

/-- A closed set of angles, invariant under the periods and containing the
orbit of an irrational direction, contains all angles. -/
theorem mem_of_closed_of_irrational_orbit {rate : Angles} (h₁ : rate.1 ≠ 0)
    (hirr : Irrational (rate.2 / rate.1)) {S : Set Angles} (hS : IsClosed S)
    (hper : ∀ θ ∈ S, ∀ m n : ℤ, θ + ((m : ℝ), (n : ℝ)) ∈ S) (horb : ∀ t : ℝ, t • rate ∈ S)
    (θ : Angles) : θ ∈ S := by
  obtain ⟨θ₁, θ₂⟩ := θ
  have hd : Dense (AddSubgroup.closure {rate.2 / rate.1, 1} : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.2 (by simpa using hirr)
  rw [← hS.closure_eq, Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨x, hx, hdist⟩ := Metric.mem_closure_iff.1 (hd (θ₂ - θ₁ * (rate.2 / rate.1))) ε hε
  obtain ⟨m, n, rfl⟩ := AddSubgroup.mem_closure_pair.1 hx
  refine ⟨((θ₁ + m) / rate.1) • rate + (((-m : ℤ) : ℝ), (n : ℝ)), hper _ (horb _) _ _, ?_⟩
  have he : ((θ₁ + m) / rate.1) • rate + (((-m : ℤ) : ℝ), (n : ℝ)) =
      (θ₁, θ₁ * (rate.2 / rate.1) + (m * (rate.2 / rate.1) + n)) := by
    refine Prod.ext ?_ ?_
    · change (θ₁ + m) / rate.1 * rate.1 + ((-m : ℤ) : ℝ) = θ₁
      rw [div_mul_cancel₀ _ h₁]
      push_cast
      ring
    · change (θ₁ + m) / rate.1 * rate.2 + (n : ℝ) = _
      ring
  rw [he, Prod.dist_eq, dist_self, max_lt_iff]
  refine ⟨hε, ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  simp only [zsmul_eq_mul, mul_one] at hdist
  rwa [show θ₂ - (θ₁ * (rate.2 / rate.1) + (m * (rate.2 / rate.1) + n)) =
    θ₂ - θ₁ * (rate.2 / rate.1) - (m * (rate.2 / rate.1) + n) by ring]

/-- An upper bound of a continuous periodic function along the irrational orbit
holds at all angles. -/
theorem le_of_irrational_orbit {rate : Angles} (h₁ : rate.1 ≠ 0)
    (hirr : Irrational (rate.2 / rate.1)) {F : Slow → ℝ} (hF : Continuous F)
    (hp₁ : Periodic F ((1, 0), 0)) (hp₂ : Periodic F ((0, 1), 0)) {c : ℝ} {y : Space}
    (h : ∀ t : ℝ, F (t • rate, y) ≤ c) (θ : Angles) : F (θ, y) ≤ c := by
  refine mem_of_closed_of_irrational_orbit h₁ hirr (S := {θ | F (θ, y) ≤ c})
    (isClosed_le (hF.comp (continuous_id.prodMk continuous_const)) continuous_const)
    (fun θ hθ m n ↦ ?_) h θ
  have hm := hp₁.zsmul m (θ, y)
  have hn := hp₂.zsmul n ((θ, y) + (m : ℤ) • (((1, 0), 0) : Slow))
  have he : ((θ + ((m : ℝ), (n : ℝ)), y) : Slow) =
      (θ, y) + (m : ℤ) • (((1, 0), 0) : Slow) + (n : ℤ) • (((0, 1), 0) : Slow) := by
    refine Prod.ext (Prod.ext ?_ ?_) ?_ <;> simp
  change F (θ + ((m : ℝ), (n : ℝ)), y) ≤ c
  rw [he, hn, hm]
  exact hθ

/-- The differential along the orbit in the four directions. -/
theorem fderiv_orbit_eq_gradient {rate : Angles} {f : Slow → ℝ} (hf : Differentiable ℝ f)
    (z : ST) (v : ST) : fderiv ℝ (fun z : ST ↦ f (z.1 • rate, z.2)) z v =
      fderiv ℝ f (z.1 • rate, z.2) (v.1 • rate, v.2) := by
  have h : HasFDerivAt (fun z : ST ↦ f (z.1 • rate, z.2)) _ z :=
    (hf _).hasFDerivAt.comp z (((ContinuousLinearMap.fst ℝ ℝ Space).smulRight rate).prod
      (ContinuousLinearMap.snd ℝ ℝ Space)).hasFDerivAt
  rw [h.fderiv]
  rfl

theorem continuous_outwardFoliationGradient {rate : Angles} {f : Slow → ℝ}
    (hf : ContDiff ℝ 1 f) : Continuous (outwardFoliationGradient rate f) :=
  continuous_pi fun _ ↦ (hf.continuous_fderiv (by simp)).clm_apply continuous_const

/-- The convergence in Theorem 2, (P1): the clock derivative and the three spatial derivatives of
the base family converge uniformly at all angles, on the ball where the convergence along the orbit
is known. -/
theorem exists_gradient_close_of_limit {rate : Angles} (h₁ : rate.1 ≠ 0)
    (hirr : Irrational (rate.2 / rate.1)) {r : ℝ} {base : ℝ → Slow → ℝ}
    (hlim : GraphJoinBaseFamilyC48Limit rate r base)
    (hp₁ : Periodic (base 0) ((1, 0), 0)) (hp₂ : Periodic (base 0) ((0, 1), 0))
    (hper : ∃ δ₁ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₁, Periodic (base δ) ((1, 0), 0) ∧
      Periodic (base δ) ((0, 1), 0)) {t : ℝ} (ht : 0 < t) :
    ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₀, ∀ z : Slow, ‖z.2‖ < r →
      ‖outwardFoliationGradient rate (base δ) z - outwardFoliationGradient rate (base 0) z‖ ≤ t := by
  obtain ⟨hb0, hconv⟩ := hlim
  obtain ⟨δ₀, hδ₀, hcl⟩ := hconv t ht
  obtain ⟨δ₁, hδ₁, hper⟩ := hper
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, fun δ hδ z hz ↦ ?_⟩
  obtain ⟨hbδ, hclose⟩ := hcl δ ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩
  obtain ⟨hpδ₁, hpδ₂⟩ := hper δ ⟨hδ.1, hδ.2.trans (min_le_right _ _)⟩
  let F : Slow → ℝ := fun z ↦
    ‖outwardFoliationGradient rate (base δ) z - outwardFoliationGradient rate (base 0) z‖
  have hF : Continuous F := ((continuous_outwardFoliationGradient (hbδ.of_le (by norm_num))).sub
    (continuous_outwardFoliationGradient (hb0.of_le (by norm_num)))).norm
  have hpF {c : Slow} (hc : Periodic (base δ) c) (hc₀ : Periodic (base 0) c) : Periodic F c :=
    fun x ↦ by simp only [F, periodic_outwardFoliationGradient hc x,
      periodic_outwardFoliationGradient hc₀ x]
  refine le_of_irrational_orbit h₁ hirr hF (hpF hpδ₁ hp₁) (hpF hpδ₂ hp₂) (y := z.2)
    (fun a ↦ ?_) z.1
  have hd := norm_fderiv_sub_le_of_iteratedFDerivWithin (R := r)
    (contDiff_graphJoinBaseFamily_reference (rate := rate) hbδ).contDiffOn
    ((contDiff_graphJoinBaseFamily_reference (rate := rate) hb0).of_le (by norm_num)).contDiffOn
      hclose (z := (a, z.2)) (by simpa using hz)
  refine (pi_norm_le_iff_of_nonneg ht.le).2 fun i ↦ ?_
  have he := ((fderiv ℝ (fun z : ST ↦ base δ (z.1 • rate, z.2)) (a, z.2) -
    fderiv ℝ (fun z : ST ↦ base 0 (z.1 • rate, z.2)) (a, z.2)).le_opNorm
      (spacetimeBasisDirection i)).trans (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  rw [norm_spacetimeBasisDirection, mul_one, sub_apply,
    fderiv_orbit_eq_gradient (hbδ.differentiable (by norm_num)),
    fderiv_orbit_eq_gradient (hb0.differentiable (by norm_num))] at he
  exact he

/-- Theorem 2, (P1): the strict graph condition of the undamped base at all angles and on the closed
ball. -/
theorem outwardFoliationCone_baseZero_all {p : ℕ} {rate : Angles} (h₁ : rate.1 ≠ 0)
    (hirr : Irrational (rate.2 / rate.1)) {L₁ L₂ R ε : ℝ} {base : ℝ → Slow → ℝ} (hR : 1 < R)
    (hlim : GraphJoinBaseFamilyC48Limit rate (conditionalBlowupRadius R) base)
    (hbase : ∃ δ₁ > (0 : ℝ), ∀ δ ∈ Ioc 0 δ₁, GraphJoinBaseInputs p rate L₁ L₂ δ R ε (base δ))
    (hp₁ : Periodic (base 0) ((1, 0), 0)) (hp₂ : Periodic (base 0) ((0, 1), 0))
    (z : Slow) (hz : ‖z.2‖ ≤ conditionalBlowupRadius R) :
    OutwardFoliationCone ((fderiv ℝ (base 0) z).comp
      (((ContinuousLinearMap.fst ℝ ℝ Space).smulRight rate).prod
        (ContinuousLinearMap.snd ℝ ℝ Space))) z.2 (1 / 2) ε := by
  have hb0 : ContDiff ℝ 1 (base 0) := hlim.1.of_le (by norm_num)
  have hc : Continuous (fderiv ℝ (base 0)) := hb0.continuous_fderiv (by simp)
  have hfper {c : Slow} (hc : Periodic (base 0) c) : Periodic (fderiv ℝ (base 0)) c := fun x ↦ by
    rw [← fderiv_comp_add_right]
    exact congrArg (fun f ↦ fderiv ℝ f x) (funext hc)
  have hr0 : conditionalBlowupRadius R ≠ 0 :=
    (zero_lt_one.trans (one_lt_conditionalBlowupRadius hR)).ne'
  have hy : z.2 ∈ closure (ball (0 : Space) (conditionalBlowupRadius R)) := by
    rw [closure_ball _ hr0]
    simpa using hz
  have horb (a : ℝ) (y : Space) (hy : y ∈ ball (0 : Space) (conditionalBlowupRadius R)) :=
    outwardFoliationCone_baseZero hR hlim hbase (z := (a, y)) ⟨mem_univ _, hy⟩
  have key (F : Slow → ℝ) (hF : Continuous F) (hF₁ : Periodic F ((1, 0), 0))
      (hF₂ : Periodic F ((0, 1), 0)) (c : ℝ)
      (h : ∀ a : ℝ, ∀ y ∈ ball (0 : Space) (conditionalBlowupRadius R), F (a • rate, y) ≤ c) :
      F z ≤ c :=
    closure_minimal (s := ball (0 : Space) (conditionalBlowupRadius R))
      (t := {y | F (z.1, y) ≤ c})
      (fun y hy ↦ le_of_irrational_orbit h₁ hirr hF hF₁ hF₂ (fun a ↦ h a y hy) z.1)
      (isClosed_le (hF.comp (continuous_const.prodMk continuous_id)) continuous_const) hy
  constructor
  · have h := key (fun x ↦ -fderiv ℝ (base 0) x (rate, 0)) (hc.clm_apply continuous_const).neg
      (fun x ↦ by simp only [hfper hp₁ x]) (fun x ↦ by simp only [hfper hp₂ x]) (1 / 2)
      fun a y hy ↦ by
        have h₂ := (horb a y hy).1
        rw [fderiv_orbit_eq_gradient (hb0.differentiable (by simp))] at h₂
        simp only [one_smul] at h₂
        linarith
    have h₂ : ((fderiv ℝ (base 0) z).comp (((ContinuousLinearMap.fst ℝ ℝ Space).smulRight
        rate).prod (ContinuousLinearMap.snd ℝ ℝ Space))) (1, 0) =
          fderiv ℝ (base 0) z (rate, 0) := by simp
    rw [h₂]
    linarith
  · intro w hw
    have h := key (fun x ↦ fderiv ℝ (base 0) x (0, w) + fderiv ℝ (base 0) x (0, x.2) + ε)
      (((hc.clm_apply continuous_const).add (hc.clm_apply (by fun_prop))).add continuous_const)
      (fun x ↦ by simp only [hfper hp₁ x, Prod.snd_add, add_zero])
      (fun x ↦ by simp only [hfper hp₂ x, Prod.snd_add, add_zero]) 1
      fun a y hy ↦ by
        have h₂ := (horb a y hy).2 w hw
        rw [fderiv_orbit_eq_gradient (hb0.differentiable (by simp)),
          fderiv_orbit_eq_gradient (hb0.differentiable (by simp))] at h₂
        simpa only [zero_smul] using h₂
    simpa using h

/-- The strict graph condition gives an admissible point of the foliation. -/
theorem OutwardFoliationCone.mem_admissible {rate : Angles} {f : Slow → ℝ} {z : Slow} {s e : ℝ}
    (hc : OutwardFoliationCone ((fderiv ℝ f z).comp
      (((ContinuousLinearMap.fst ℝ ℝ Space).smulRight rate).prod
        (ContinuousLinearMap.snd ℝ ℝ Space))) z.2 s e) (hs₀ : 0 < s) (he : 0 < e) :
    z ∈ outwardFoliationAdmissible rate f := by
  have hr := hc.radicand_pos he
  set ℓ : ST →L[ℝ] ℝ := (fderiv ℝ f z).comp
    (((ContinuousLinearMap.fst ℝ ℝ Space).smulRight rate).prod
      (ContinuousLinearMap.snd ℝ ℝ Space)) with hℓ
  have hp (i : Fin 4) : outwardFoliationGradient rate f z i =
      ℓ (spacetimeBasisDirection i) := rfl
  have hs : 0 < 1 + outwardFoliationGradient rate f z 0 := by
    rw [hp, spacetimeBasisDirection_zero]
    linarith [hc.1]
  refine ⟨hs, ?_⟩
  rw [outwardFoliationMass_eq]
  refine div_pos ?_ (pow_pos hs 2)
  simp only [hp, outwardFoliation_sum_apply]
  exact hr.2

end NLW
