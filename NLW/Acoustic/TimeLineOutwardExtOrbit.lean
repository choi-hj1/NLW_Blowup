module

public import NLW.Acoustic.TorusTube
public import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! # Continuous torus functions determined along the time line

Theorem 3(ii). The coefficients of the reference operator are functions of the two time angles,
evaluated on the orbit `Θ = Ω τ / ε`. The components of `Ω` have irrational ratio, so the orbit is
dense in the torus. A family of continuous torus functions which converges uniformly along the orbit
therefore converges uniformly on the torus, and the limit is a continuous torus function with the
given values along the orbit. This is needed for the undamped reference profile: the convergence of
the base family is known only along the time line.
-/

public section

open Filter Set
open scoped Topology

namespace NLW

/-- Theorem 3(ii): the time line is dense in the torus of the two time angles when its direction has
irrational slope. -/
theorem denseRange_torusTube_timeLine {v : ℝ × ℝ} (hv : v.1 ≠ 0)
    (hirr : Irrational (v.2 / v.1)) (e : ℝ × ℝ) :
    DenseRange fun a : ℝ ↦ torusTube v e (a, 0) := by
  have hp : (2 * Real.pi) ≠ 0 := by positivity
  have hdense : DenseRange
      (fun m : ℤ ↦ m • ((2 * Real.pi * (v.2 / v.1) : ℝ) : AddCircle (2 * Real.pi))) := by
    rw [AddCircle.denseRange_zsmul_coe_iff]
    rwa [mul_div_cancel_left₀ _ hp]
  rw [DenseRange, dense_iff_inter_open]
  rintro U hU ⟨⟨θ₁, θ₂⟩, hθ⟩
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective θ₁
  let c : AddCircle (2 * Real.pi) := ((t * (v.2 / v.1) : ℝ) : AddCircle (2 * Real.pi))
  have hcont : Continuous fun w : AddCircle (2 * Real.pi) ↦
      ((t : AddCircle (2 * Real.pi)), c + w) :=
    continuous_const.prodMk (by fun_prop)
  obtain ⟨m, hm⟩ := hdense.exists_mem_open (hU.preimage hcont)
    ⟨θ₂ - c, by simpa only [mem_preimage, add_sub_cancel] using hθ⟩
  refine ⟨_, hm, (t + m * (2 * Real.pi)) / v.1, ?_⟩
  have h₁ : (t + m * (2 * Real.pi)) / v.1 * v.1 = t + m • (2 * Real.pi) := by
    rw [div_mul_cancel₀ _ hv, zsmul_eq_mul]
  have h₂ : (t + m * (2 * Real.pi)) / v.1 * v.2 =
      t * (v.2 / v.1) + m • (2 * Real.pi * (v.2 / v.1)) := by
    rw [zsmul_eq_mul]
    field_simp
  refine Prod.ext ?_ ?_
  · change (((torusTubeLift v e ((t + m * (2 * Real.pi)) / v.1, 0)).1 : ℝ) :
      AddCircle (2 * Real.pi)) = (t : AddCircle (2 * Real.pi))
    rw [torus_tube_lift_apply, zero_smul, add_zero, Prod.smul_fst, smul_eq_mul, h₁,
      AddCircle.coe_add, AddCircle.coe_zsmul, AddCircle.coe_period, smul_zero, add_zero]
  · change (((torusTubeLift v e ((t + m * (2 * Real.pi)) / v.1, 0)).2 : ℝ) :
      AddCircle (2 * Real.pi)) =
        c + m • ((2 * Real.pi * (v.2 / v.1) : ℝ) : AddCircle (2 * Real.pi))
    rw [torus_tube_lift_apply, zero_smul, add_zero, Prod.smul_snd, smul_eq_mul, h₂,
      AddCircle.coe_add, AddCircle.coe_zsmul]

/-- Uniform convergence along a dense orbit, with parameters, gives a
continuous limit on the whole product, with the same error bounds and with
the prescribed values along the orbit. -/
theorem exists_continuous_limit_of_dense_orbit {T Y : Type*} [TopologicalSpace T]
    [TopologicalSpace Y] {o : ℝ → T} (ho : DenseRange o) {g : ℕ → T × Y → ℝ}
    (hg : ∀ n, Continuous (g n)) {c : ℝ × Y → ℝ} {τ : ℕ → ℝ}
    (hτ : Tendsto τ atTop (𝓝 0))
    (hclose : ∀ n a y, |g n (o a, y) - c (a, y)| ≤ τ n) :
    ∃ f : T × Y → ℝ, Continuous f ∧ (∀ a y, f (o a, y) = c (a, y)) ∧
      ∀ n x, |g n x - f x| ≤ τ n := by
  have hpair (n m : ℕ) (x : T × Y) : |g n x - g m x| ≤ τ n + τ m := by
    obtain ⟨θ, y⟩ := x
    have hcl : IsClosed {θ : T | |g n (θ, y) - g m (θ, y)| ≤ τ n + τ m} :=
      isClosed_le (((hg n).comp (continuous_id.prodMk continuous_const)).sub
        ((hg m).comp (continuous_id.prodMk continuous_const))).abs continuous_const
    refine hcl.closure_subset_iff.mpr ?_ (ho θ)
    rintro _ ⟨a, rfl⟩
    have h₁ := hclose n a y
    have h₂ := hclose m a y
    rw [abs_sub_comm] at h₂
    exact (abs_sub_le _ (c (a, y)) _).trans (add_le_add h₁ h₂)
  have hcauchy (x : T × Y) : CauchySeq fun n ↦ g n x := by
    rw [Metric.cauchySeq_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := (hτ.eventually (gt_mem_nhds (half_pos hε))).exists_forall_of_atTop
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    exact (hpair n N x).trans_lt (by linarith [hN n hn, hN N le_rfl])
  choose f hf using fun x ↦ cauchySeq_tendsto_of_complete (hcauchy x)
  have hbound (n : ℕ) (x : T × Y) : |g n x - f x| ≤ τ n := by
    have hl : Tendsto (fun m ↦ |g n x - g m x|) atTop (𝓝 |g n x - f x|) :=
      (tendsto_const_nhds.sub (hf x)).abs
    have hr : Tendsto (fun m ↦ τ n + τ m) atTop (𝓝 (τ n)) := by
      simpa only [add_zero] using tendsto_const_nhds.add hτ
    exact le_of_tendsto_of_tendsto' hl hr fun m ↦ hpair n m x
  have hunif : TendstoUniformly g f atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [hτ.eventually (gt_mem_nhds hε)] with n hn x
    rw [dist_comm, Real.dist_eq]
    exact (hbound n x).trans_lt hn
  refine ⟨f, hunif.continuous (Frequently.of_forall hg), fun a y ↦ ?_, hbound⟩
  refine tendsto_nhds_unique (hf (o a, y)) ?_
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ by
    rw [Real.dist_eq]; exact hclose n a y) hτ

end NLW
