module

public import NLW.Radial.JoinedPhysicalModalEquation
public import NLW.Acoustic.AcousticTubeLimit
public import NLW.Radial.WeakPairing

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! # Paired energy estimates for the smoothed joined collar equation

Section 5.6. A second-order perturbation with small coefficients is not bounded from the first-order
energy into the weighted source space, so the Neumann series of `JoinedPerturbedInverse` cannot be
applied uniformly as the smoothing is removed. Instead the equation is paired with the energy
multiplier:

* the unperturbed problem satisfies a coercive paired energy inequality
  `c ‖u‖² ≤ pair g u` whenever `u` solves it with source `g`;
* each smoothed perturbation `B τ` costs at most `δ ‖u‖²` in that pairing,
  with `δ < c` independent of `τ` (this is where integration by parts moves
  the extra derivative, so `‖B τ‖` itself may blow up as `τ → 0`).

From these we prove the a priori estimate `‖u‖ ≤ K / (c - δ) * ‖f‖` for the
smoothed problems, uniformly in the smoothing, then existence at each fixed
smoothing by the method of continuity (each short step is the Neumann
correction of `JoinedPerturbedInverse`, and the paired estimate prevents the
bounds from growing), and finally a weak limit solving the unsmoothed weak
equation with the same bound.
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace NLW

/-- Section 5.6, paired energy estimate: if the unperturbed tested equation gives the coercive
paired energy inequality and the perturbation costs at most `δ < c` in the same pairing, then every
solution of the equation with perturbation scaled by `σ ∈ [0, 1]` obeys a bound independent of `B`.
-/
theorem norm_le_of_pairedEnergy {E F Q : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (V : Set E)
    (lhs : Q → E →L[ℝ] ℝ) (rhs : Q → F →L[ℝ] ℝ) (pair : F →L[ℝ] E →L[ℝ] ℝ) (B : E →L[ℝ] F)
    {c δ K σ : ℝ}
    (hcoer : ∀ u ∈ V, ∀ g, (∀ q, lhs q u = rhs q g) → c * ‖u‖ ^ 2 ≤ pair g u)
    (hK : ‖pair‖ ≤ K) (hB : ∀ u ∈ V, -(δ * ‖u‖ ^ 2) ≤ pair (B u) u)
    (hδ : 0 ≤ δ) (hδc : δ < c) (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1)
    {u : E} (hu : u ∈ V) {f : F} (heq : ∀ q, lhs q u + σ * rhs q (B u) = rhs q f) :
    ‖u‖ ≤ K / (c - δ) * ‖f‖ := by
  have hg := hcoer u hu (f - σ • B u) fun q ↦ by
    rw [map_sub, map_smul, smul_eq_mul]
    linarith [heq q]
  rw [map_sub, map_smul] at hg
  replace hg : c * ‖u‖ ^ 2 ≤ pair f u - σ * pair (B u) u := hg
  have hf : pair f u ≤ K * ‖f‖ * ‖u‖ := by
    have h1 := pair.le_opNorm₂ f u
    rw [Real.norm_eq_abs] at h1
    have h2 : ‖pair‖ * ‖f‖ * ‖u‖ ≤ K * ‖f‖ * ‖u‖ := by gcongr
    exact (le_abs_self _).trans (h1.trans h2)
  have hs : -(δ * ‖u‖ ^ 2) ≤ σ * pair (B u) u := by
    have h3 : σ * (-(δ * ‖u‖ ^ 2)) ≤ σ * pair (B u) u := mul_le_mul_of_nonneg_left (hB u hu) hσ₀
    have h4 : 0 ≤ (1 - σ) * (δ * ‖u‖ ^ 2) := mul_nonneg (by linarith) (by positivity)
    linarith
  have hmain : (c - δ) * ‖u‖ * ‖u‖ ≤ K * ‖f‖ * ‖u‖ := by
    have he : (c - δ) * ‖u‖ * ‖u‖ = c * ‖u‖ ^ 2 - δ * ‖u‖ ^ 2 := by ring
    rw [he]
    linarith
  have hcd : 0 < c - δ := sub_pos.mpr hδc
  rw [div_mul_eq_mul_div, le_div_iff₀ hcd]
  rcases (norm_nonneg u).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]
    exact mul_nonneg ((norm_nonneg pair).trans hK) (norm_nonneg f)
  · rw [mul_comm]
    exact le_of_mul_le_mul_right hmain hpos

private theorem tendsto_apply_of_tendsto_weak {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {l : Filter ι} {u : ι → E} {x : E}
    (hu : Tendsto (fun i ↦ toWeakSpace ℝ E (u i)) l (𝓝 (toWeakSpace ℝ E x)))
    (φ : E →L[ℝ] ℝ) : Tendsto (fun i ↦ φ (u i)) l (𝓝 (φ x)) := by
  simpa using (tendsto_weakSpace_iff_inner.mp (tendsto_weakSpace_apply φ hu) (1 : ℝ))

/-- One Neumann step of the method of continuity in an abstract tested
equation, with solutions in a submodule `V` and a complete source space. -/
private theorem exists_continuationStep {E F Q : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (V : Submodule ℝ E) (lhs : Q → E →L[ℝ] ℝ) (rhs : Q → F →L[ℝ] ℝ)
    (B : E →L[ℝ] F) {M σ₀ σ : ℝ} (hM : 0 ≤ M) (hσ : σ₀ ≤ σ)
    (hstep : (σ - σ₀) * ‖B‖ * M ≤ 1 / 2) (H₀ : F →L[ℝ] V) (hH₀ : ‖H₀‖ ≤ M)
    (heq₀ : ∀ f q, lhs q (H₀ f : E) + σ₀ * rhs q (B (H₀ f)) = rhs q f) :
    ∃ H : F →L[ℝ] V, ∀ f q, lhs q (H f : E) + σ * rhs q (B (H f)) = rhs q f := by
  obtain ⟨D, hDn, hD⟩ : ∃ D : V →L[ℝ] F, ‖D‖ ≤ (σ - σ₀) * ‖B‖ ∧
      ∀ v : V, D v = (σ - σ₀) • B (v : E) := by
    refine ⟨((σ - σ₀) • B).comp V.subtypeL, ?_, fun v ↦ rfl⟩
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hσ)]
    exact mul_le_of_le_one_right (by positivity) (Submodule.norm_subtypeL_le _)
  have hT : ‖-(D.comp H₀)‖ < 1 := by
    rw [norm_neg]
    calc ‖D.comp H₀‖ ≤ ‖D‖ * ‖H₀‖ := D.opNorm_comp_le H₀
      _ ≤ ‖D‖ * M := mul_le_mul_of_nonneg_left hH₀ (norm_nonneg D)
      _ ≤ (σ - σ₀) * ‖B‖ * M := mul_le_mul_of_nonneg_right hDn hM
      _ < 1 := hstep.trans_lt (by norm_num)
  have hleft := mul_neg_geom_series _ hT
  generalize (∑' n : ℕ, (-(D.comp H₀)) ^ n) = N at hleft
  refine ⟨H₀.comp N, fun f q ↦ ?_⟩
  have he : N f + D (H₀ (N f)) = f := by
    have hh := DFunLike.congr_fun hleft f
    rw [mul_apply_eq_comp, sub_apply, one_apply_eq_self, one_apply_eq_self, neg_apply,
      ContinuousLinearMap.comp_apply, sub_neg_eq_add] at hh
    exact hh
  have h1 := heq₀ (N f) q
  have h2 : rhs q (N f) + rhs q (D (H₀ (N f))) = rhs q f := by rw [← map_add, he]
  have h3 : rhs q (D (H₀ (N f))) = (σ - σ₀) * rhs q (B (H₀ (N f))) := by
    rw [hD, map_smul, smul_eq_mul]
  rw [ContinuousLinearMap.comp_apply]
  linear_combination h1 + h2 - h3

section Joined

variable {R a b S ε s t : ℝ} {Ω : ℝ × ℝ} {J : Type*}
variable {ρb : C(BallForcingDomain R, ℝ)} {ρx : C(UnitSphere, ℝ)}

local notation "Src" => JoinedL2Source R a b S ρb ρx
local notation "Energy" => JoinedPhysicalModalL2 R a b S
local notation "Q" => JoinedCollarEquationTest ε Ω s t

/-- One step of the method of continuity: a solver at parameter `σ₀` with
the paired bound extends by a Neumann correction to every `σ` with
`(σ - σ₀) * ‖B‖ * M ≤ 1 / 2`. -/
private theorem exists_joinedContinuationStep (hab : a < b)
    (test : J → Energy →L[ℝ] ℝ) (lhs : Q → Energy →L[ℝ] ℝ) (rhs : Q → Src →L[ℝ] ℝ)
    (B : Energy →L[ℝ] Src) {M σ₀ σ : ℝ} (hM : 0 ≤ M) (hσ : σ₀ ≤ σ)
    (hstep : (σ - σ₀) * ‖B‖ * M ≤ 1 / 2)
    (H₀ : Src →L[ℝ] joinedDirichletEnergy test (joinedPhysicalModalTrace hab))
    (hH₀ : ‖H₀‖ ≤ M)
    (heq₀ : ∀ f q, lhs q (H₀ f : Energy) + σ₀ * rhs q (B (H₀ f)) = rhs q f) :
    ∃ H : Src →L[ℝ] joinedDirichletEnergy test (joinedPhysicalModalTrace hab),
      ∀ f q, lhs q (H f : Energy) + σ * rhs q (B (H f)) = rhs q f :=
  exists_continuationStep _ lhs rhs B hM hσ hstep H₀ hH₀ heq₀

/-- Section 5.6, existence for the smoothed problem: at a fixed smoothing the perturbation `B` is
bounded, and the paired energy estimate, uniform along the segment `σ ↦ lhs + σ B`, lets the Neumann
correction be continued from the unperturbed solver `G` to `σ = 1` in finitely many steps. The
resulting solver has the paired bound `K / (c - δ)`, which does not depend on `‖B‖`.
-/
theorem exists_joinedSmoothedSolution_of_pairedEnergy (hab : a < b)
    (test : J → Energy →L[ℝ] ℝ) (lhs : Q → Energy →L[ℝ] ℝ) (rhs : Q → Src →L[ℝ] ℝ)
    (pair : Src →L[ℝ] Energy →L[ℝ] ℝ)
    (G : Src →L[ℝ] joinedDirichletEnergy test (joinedPhysicalModalTrace hab))
    (h₀ : ∀ f q, lhs q (G f : Energy) = rhs q f) (B : Energy →L[ℝ] Src) {c δ K : ℝ}
    (hcoer : ∀ u ∈ joinedDirichletEnergy test (joinedPhysicalModalTrace hab), ∀ g,
      (∀ q, lhs q u = rhs q g) → c * ‖u‖ ^ 2 ≤ pair g u)
    (hK : ‖pair‖ ≤ K)
    (hB : ∀ u ∈ joinedDirichletEnergy test (joinedPhysicalModalTrace hab),
      -(δ * ‖u‖ ^ 2) ≤ pair (B u) u)
    (hδ : 0 ≤ δ) (hδc : δ < c) {σ : ℝ} (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) :
    ∃ H : Src →L[ℝ] joinedDirichletEnergy test (joinedPhysicalModalTrace hab),
      ‖H‖ ≤ K / (c - δ) ∧ ∀ f q, lhs q (H f : Energy) + σ * rhs q (B (H f)) = rhs q f := by
  set C := K / (c - δ) with hCdef
  have hC : 0 ≤ C := div_nonneg ((norm_nonneg pair).trans hK) (sub_pos.mpr hδc).le
  -- every solver along the segment obeys the paired bound
  have hbound : ∀ τ, 0 ≤ τ → τ ≤ 1 →
      ∀ H : Src →L[ℝ] joinedDirichletEnergy test (joinedPhysicalModalTrace hab),
      (∀ f q, lhs q (H f : Energy) + τ * rhs q (B (H f)) = rhs q f) → ‖H‖ ≤ C := by
    intro τ hτ₀ hτ₁ H hH
    refine ContinuousLinearMap.opNorm_le_bound _ hC fun f ↦ ?_
    exact norm_le_of_pairedEnergy
      (joinedDirichletEnergy test (joinedPhysicalModalTrace hab) : Set Energy)
      lhs rhs pair B hcoer hK hB hδ hδc hτ₀ hτ₁ (H f).2 (hH f)
  set β := ‖B‖
  have hP : 0 < (β + 1) * (C + 1) := by positivity
  set h := 1 / (2 * ((β + 1) * (C + 1))) with hhdef
  have hh : 0 < h := by positivity
  have hstep : ∀ d, 0 ≤ d → d ≤ h → d * β * C ≤ 1 / 2 := by
    intro d hd₀ hd
    have hhP : h * ((β + 1) * (C + 1)) = 1 / 2 := by
      rw [hhdef, div_mul_eq_mul_div, one_mul, div_eq_iff (by positivity)]
      ring
    have hP' : (β + 1) * (C + 1) = β * C + (β + C + 1) := by ring
    have hβC : β * C ≤ (β + 1) * (C + 1) := by
      have : 0 ≤ β := norm_nonneg B
      linarith
    calc d * β * C = d * (β * C) := by ring
      _ ≤ h * ((β + 1) * (C + 1)) :=
        mul_le_mul hd hβC (mul_nonneg (norm_nonneg B) hC) hh.le
      _ = 1 / 2 := hhP
  have hind : ∀ n : ℕ, ∀ τ, 0 ≤ τ → τ ≤ 1 → τ ≤ n * h →
      ∃ H : Src →L[ℝ] joinedDirichletEnergy test (joinedPhysicalModalTrace hab),
        ∀ f q, lhs q (H f : Energy) + τ * rhs q (B (H f)) = rhs q f := by
    intro n
    induction n with
    | zero =>
      intro τ hτ₀ _ hτ
      have hz : τ = 0 := le_antisymm (by simpa using hτ) hτ₀
      subst hz
      exact ⟨G, fun f q ↦ by rw [zero_mul, add_zero, h₀]⟩
    | succ n ih =>
      intro τ hτ₀ hτ₁ hτ
      by_cases hle : τ ≤ n * h
      · exact ih τ hτ₀ hτ₁ hle
      · push_cast at hτ
        have hnh : 0 ≤ (n : ℝ) * h := mul_nonneg (Nat.cast_nonneg n) hh.le
        set τ₀ := max (τ - h) 0
        have hτ₀₀ : 0 ≤ τ₀ := le_max_right _ _
        have hτ₀₁ : τ₀ ≤ 1 := max_le (by linarith) zero_le_one
        have hτ₀n : τ₀ ≤ n * h := max_le (by linarith) hnh
        have hτ₀τ : τ₀ ≤ τ := max_le (by linarith) hτ₀
        have hτh : τ - τ₀ ≤ h := by linarith [le_max_left (τ - h) 0]
        obtain ⟨H₀, hH₀⟩ := ih τ₀ hτ₀₀ hτ₀₁ hτ₀n
        exact exists_joinedContinuationStep hab test lhs rhs B hC hτ₀τ
          (hstep _ (sub_nonneg.mpr hτ₀τ) hτh) H₀ (hbound τ₀ hτ₀₀ hτ₀₁ H₀ hH₀) hH₀
  obtain ⟨n, hn⟩ := exists_nat_ge (1 / h)
  have hσn : σ ≤ n * h := hσ₁.trans ((div_le_iff₀ hh).mp hn)
  obtain ⟨H, hH⟩ := hind n σ hσ₀ hσ₁ hσn
  exact ⟨H, hbound σ hσ₀ hσ₁ H hH, hH⟩

/-- Section 5.6 (removal of the smoothing). Let `B τ` be the smoothed perturbations of the joined
collar equation, bounded at each fixed `τ` but not uniformly, whose tested forms `rhs q ∘ B τ`
converge in norm along `l` to the tested form `P₀ q` of the unsmoothed perturbation (the adjoints
converge strongly on each fixed test). If the unperturbed problem has the coercive paired energy
inequality and every `B τ` costs at most `δ < c` in it, then the unsmoothed perturbed problem has a
weak Dirichlet solution with the paired bound `K / (c - δ) * ‖f‖`. -/
theorem exists_joinedPerturbedSolution_of_pairedEnergy {ι : Type*} {l : Filter ι} [l.NeBot]
    (hab : a < b)
    (test : J → Energy →L[ℝ] ℝ) (lhs : Q → Energy →L[ℝ] ℝ) (rhs : Q → Src →L[ℝ] ℝ)
    (pair : Src →L[ℝ] Energy →L[ℝ] ℝ)
    (G : Src →L[ℝ] joinedDirichletEnergy test (joinedPhysicalModalTrace hab))
    (h₀ : ∀ f q, lhs q (G f : Energy) = rhs q f)
    (B : ι → Energy →L[ℝ] Src) (P₀ : Q → Energy →L[ℝ] ℝ) {c δ K : ℝ}
    (hcoer : ∀ u ∈ joinedDirichletEnergy test (joinedPhysicalModalTrace hab), ∀ g,
      (∀ q, lhs q u = rhs q g) → c * ‖u‖ ^ 2 ≤ pair g u)
    (hK : ‖pair‖ ≤ K)
    (hB : ∀ i, ∀ u ∈ joinedDirichletEnergy test (joinedPhysicalModalTrace hab),
      -(δ * ‖u‖ ^ 2) ≤ pair (B i u) u)
    (hδ : 0 ≤ δ) (hδc : δ < c)
    (hlim : ∀ q, Tendsto (fun i ↦ (rhs q).comp (B i)) l (𝓝 (P₀ q))) (f : Src) :
    ∃ u ∈ joinedDirichletEnergy test (joinedPhysicalModalTrace hab),
      ‖u‖ ≤ K / (c - δ) * ‖f‖ ∧ ∀ q, lhs q u + P₀ q u = rhs q f := by
  set C := K / (c - δ)
  have hsol : ∀ i, ∃ u : Energy, u ∈ joinedDirichletEnergy test (joinedPhysicalModalTrace hab) ∧
      ‖u‖ ≤ C * ‖f‖ ∧ ∀ q, lhs q u + rhs q (B i u) = rhs q f := fun i ↦ by
    obtain ⟨H, hH, heq⟩ := exists_joinedSmoothedSolution_of_pairedEnergy hab test lhs rhs pair
      G h₀ (B i) hcoer hK (hB i) hδ hδc zero_le_one le_rfl
    exact ⟨H f, (H f).2, (H.le_opNorm f).trans (mul_le_mul_of_nonneg_right hH (norm_nonneg f)),
      fun q ↦ by simpa only [one_mul] using heq f q⟩
  choose u hV hu heq using hsol
  obtain ⟨g, x, hg, hgl, hx, hconv⟩ :=
    exists_weak_limit_of_eventually_norm_le (l := l) (Eventually.of_forall hu)
  have := hg
  refine ⟨x, mem_joinedDirichletEnergy_of_tendsto_weak test _ hconv (Eventually.of_forall hV),
    hx, fun q ↦ ?_⟩
  have hL := tendsto_apply_of_tendsto_weak hconv (lhs q)
  have hP0 := tendsto_apply_of_tendsto_weak hconv (P₀ q)
  have hdiff : Tendsto (fun i ↦ rhs q (B i (u i)) - P₀ q (u i)) g (𝓝 0) := by
    have hn : Tendsto (fun i ↦ ‖(rhs q).comp (B i) - P₀ q‖ * (C * ‖f‖)) g (𝓝 0) := by
      simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp (hlim q)).mono_left hgl).mul_const
        (C * ‖f‖)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun i ↦ ?_) hn
    calc ‖rhs q (B i (u i)) - P₀ q (u i)‖ = ‖((rhs q).comp (B i) - P₀ q) (u i)‖ := rfl
      _ ≤ ‖(rhs q).comp (B i) - P₀ q‖ * ‖u i‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hu i) (norm_nonneg _)
  have hsum : Tendsto (fun i ↦ lhs q (u i) + rhs q (B i (u i))) g
      (𝓝 (lhs q x + P₀ q x)) := by
    have h2 := hL.add (hdiff.add hP0)
    simpa only [sub_add_cancel, zero_add] using h2
  exact tendsto_nhds_unique (hsum.congr fun i ↦ heq i q) tendsto_const_nhds

end Joined

end NLW
