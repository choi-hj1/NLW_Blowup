module

public import NLW.Acoustic.JoinedLinearSeedSolver
public import NLW.Acoustic.SeedLinearizedIdentity
import NLW.Acoustic.BaseFamilySeedInputsAssembly
import NLW.Acoustic.SeedTrialOpLimit
import Mathlib.Tactic.Linarith

/-! # The trial fields of the solver as limits of smooth fields

Section 6.1 and Section 6.5. The fields which are read from the trial ball of the solver of the seed
are limits of smooth joined fields in the sense of `SeedLinearizedApprox`, the form in which the
linearizations of Section 6.5 use them. The localized norms of a lower order are at most those of a
higher order, with constant one, so the radius does not lose powers of `ε`.
-/

public section

open Filter Set
open scoped ContDiff Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "Slow" => Angles × Space
local notation "Outer" => ℝ × Slow
local notation "Smooth" => joinedSmoothAlgebra Outer
local notation "Torus" => (AddCircle (1 : ℝ) × AddCircle (1 : ℝ))

/-- The lift of the words of length at most `j` to those of length at most `j'` is injective. -/
theorem finalAssembly_word_lift_injective {J : Type*} {j j' : ℕ} (h : j ≤ j') :
    Function.Injective (JoinedLinearWord.lift (J := J) h) := by
  rintro ⟨n, w⟩ ⟨n', w'⟩ he
  obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.1 he
  obtain rfl := Fin.castLE_injective _ h₁
  exact Sigma.ext rfl h₂

private theorem sum_comp_le {A A' : Type*} [Fintype A] [Fintype A'] {e : A' → A}
    (he : Function.Injective e) {f : A → ℝ} (hf : ∀ a, 0 ≤ f a) : ∑ a, f (e a) ≤ ∑ a, f a := by
  classical
  rw [← Finset.sum_image (f := f) (s := Finset.univ) (g := e) he.injOn]
  exact Finset.sum_le_univ_sum_of_nonneg hf

/-- The localized norms `𝒳_k` of the slots of a lower order are at most those of the higher order.
-/
theorem finalAssembly_fieldNorm_lower_le (q : JoinedParams) {k m : ℕ} (hk : k ≤ m)
    (i₀ i : Option UnitSphere) (u : q.FieldSlots m i₀) :
    q.fieldNorm i (q.lowerFieldSlots hk i₀ u) ≤ q.fieldNorm i u := by
  have hinj {J T : Type} : Function.Injective fun a : JoinedLinearWord J k × T ↦ (a.1.lift hk, a.2) :=
    fun a b hab ↦ by
      have h₁ : a.1.lift hk = b.1.lift hk := congrArg (fun x : JoinedLinearWord J m × T ↦ x.1) hab
      have h₂ : a.2 = b.2 := congrArg (fun x : JoinedLinearWord J m × T ↦ x.2) hab
      exact Prod.ext (finalAssembly_word_lift_injective hk h₁) h₂
  change ∑ j, ‖q.reweight i₀ i j (q.lowerFieldSlots hk i₀ u j)‖ ≤ ∑ j, ‖q.reweight i₀ i j (u j)‖
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  exact add_le_add
    (sum_comp_le hinj (f := fun a ↦ ‖q.reweight i₀ i (Sum.inl a) (u (Sum.inl a))‖) fun _ ↦ norm_nonneg _)
    (sum_comp_le hinj (f := fun b ↦ ‖q.reweight i₀ i (Sum.inr b) (u (Sum.inr b))‖) fun _ ↦ norm_nonneg _)

/-- Section 6.1 and Section 6.5: a field which is read from the trial ball of radius `r` of the
solver is, above the null height `low`, the limit of the functions of smooth joined fields with
localized norms of order `k ≤ m` at most `2 r`, which form a Cauchy sequence of order `k`. The
readout `rd` has the values of the smooth fields above the height `low`, and it is bounded by the
intermediate slots. -/
theorem JoinedParams.SeedTheory.exists_seedLinearizedApprox {q : JoinedParams} {P₁ : Smooth}
    {m mid c : ℕ} {y₀ : UnitSphere}
    {Ev Ed : q.FieldSlots m (some y₀) → q.Field 32 (some y₀) →L[ℝ] q.SourceSlots 0 (some y₀)}
    {src chirp : q.SupSource m y₀} {r cap t t' d b : ℝ}
    (h : JoinedParams.SeedTheory q P₁ m mid c y₀ Ev Ed src chirp r cap t t' d b) {k : ℕ}
    (hk : k ≤ m) {low : ℝ} (hlow : 0 < low)
    {rd : q.FieldSlots mid (some y₀) →ₗ[ℝ] (Torus × Space → ℝ)}
    (hval : ∀ v : q.fieldSpace, ∀ z : Slow, ‖z.2‖ ≤ Real.sinh (radialXi q.α q.L low) →
      graphTrialSeedLift (rd (h.solver.mid (q.fieldJet m (some y₀) v))) z =
        (q.readBall v.1 : Slow → ℝ) z)
    (hbound : ∃ C : ℝ, ∀ u, ∀ i ≤ 2, ∀ z : Slow,
      ‖iteratedFDeriv ℝ i (graphTrialSeedLift (rd u)) z‖ ≤ C * ‖u‖)
    {v : q.FieldSlots m (some y₀)} (hv : v ∈ h.solver.ball) :
    ∃ z : ℕ → q.fieldSpace, SeedLinearizedApprox q k (some y₀) low (2 * r) z
      (graphTrialSeedLift (rd (h.solver.mid v))) := by
  obtain ⟨z, hz⟩ := exists_seedTrialOpApprox h.radius_pos (show v ∈ q.seedBall m y₀ r from hv)
  obtain ⟨C, hC⟩ := hbound
  refine ⟨z, fun n y ↦ ?_, ?_, fun y hy ↦ ?_⟩
  · rw [← q.lowerFieldSlots_jet hk (some y₀) (z n)]
    exact (finalAssembly_fieldNorm_lower_le q hk _ _ _).trans (hz.ball n y)
  · have h₁ := ((q.lowerFieldSlots hk (some y₀)).continuous.tendsto v).comp hz.tendsto
    exact (h₁.congr fun n ↦ q.lowerFieldSlots_jet hk (some y₀) (z n)).cauchySeq
  · have hy' : ‖y.2‖ ≤ Real.sinh (radialXi q.α q.L low) :=
      norm_le_sinh_of_le_seedInputsHeight q.alpha_pos q.L_pos hlow (le_of_lt hy)
    have hmid := (h.solver.mid.continuous.tendsto v).comp hz.tendsto
    have hlim : Tendsto (fun n ↦ C * ‖h.solver.mid (q.fieldJet m (some y₀) (z n)) -
        h.solver.mid v‖) atTop (𝓝 0) := by
      have h₁ := (hmid.sub_const (h.solver.mid v)).norm.const_mul C
      rwa [sub_self, norm_zero, mul_zero] at h₁
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hlim)
    rw [← hval (z n) y hy']
    have h₂ := hC (h.solver.mid (q.fieldJet m (some y₀) (z n)) - h.solver.mid v) 0 (Nat.zero_le _) y
    rw [norm_iteratedFDeriv_zero, map_sub] at h₂
    exact h₂

end NLW
