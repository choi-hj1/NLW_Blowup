module

public import NLW.Acoustic.OuterFlatCauchyApproximate
public import NLW.Acoustic.OuterFlatCauchyLimit

import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Solutions of symmetric systems on the flat torus

Appendix B.2: the limit of the approximating sequence solves the system. The spatial derivatives of
all orders of the solution and of its time derivative are continuous.
-/

public section

namespace NLW

open Set Filter
open scoped Topology ContDiff

variable {A : Type*} [Fintype A]

/-- A solution with time derivative `q` on the times `I`; all spatial
derivatives are continuous in time and space. -/
structure IsFlatSolution (S : FlatSystem A) (I : Set ℝ) (u q : ℝ → A → FlatPoint → ℝ) : Prop where
  flat_u : ∀ t ∈ I, ∀ a, IsFlat (u t a)
  flat_q : ∀ t ∈ I, ∀ a, IsFlat (q t a)
  cont_u : ∀ (w : List BootLetter) a,
    ContinuousOn (fun p : ℝ × FlatPoint ↦ flatWord w (u p.1 a) p.2) (I ×ˢ univ)
  cont_q : ∀ (w : List BootLetter) a,
    ContinuousOn (fun p : ℝ × FlatPoint ↦ flatWord w (q p.1 a) p.2) (I ×ˢ univ)
  deriv : ∀ t ∈ I, ∀ (w : List BootLetter) a x,
    HasDerivAt (fun s ↦ flatWord w (u s a) x) (flatWord w (q t a) x) t
  eq : ∀ t ∈ I, ∀ a x, S.defect t (u t) (q t) a x = 0

variable {S : FlatSystem A} {c : ℝ}

private theorem tendsto_of_le {f : ℕ → ℝ} {y : ℝ} {F : ℕ → ℝ} (hF : Tendsto F atTop (𝓝 0))
    (h : ∀ N, |f N - y| ≤ F N) : Tendsto f atTop (𝓝 y) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun N ↦ (Real.dist_eq _ _).trans_le (h N)) hF

private theorem tendstoUniformlyOn_of_le {X : Type*} {s : Set X} {f : ℕ → X → ℝ} {g : X → ℝ}
    {F : ℕ → ℝ} (hF : Tendsto F atTop (𝓝 0)) (h : ∀ N, ∀ x ∈ s, |f N x - g x| ≤ F N) :
    TendstoUniformlyOn f g atTop s := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [hF.eventually_lt_const hε] with N hN x hx
  rw [dist_comm, Real.dist_eq]
  exact (h N x hx).trans_lt hN

/-- The limit of the approximations. -/
theorem IsFlatApproximation.exists_solution [DecidableEq A] (hS : S.IsRegular c) {t₀ δ M : ℝ}
    (hδ : 0 < δ) {u₀ : A → FlatPoint → ℝ} {u q : ℕ → ℝ → A → FlatPoint → ℝ}
    (h : IsFlatApproximation S t₀ δ M u₀ u q) :
    ∃ v p, IsFlatSolution S {t | |t - t₀| < δ} v p ∧ v t₀ = u₀ ∧
      ∀ t, |t - t₀| < δ → ∀ a x, |p t a x| ≤ M := by
  have fu (N : ℕ) (t : ℝ) (a : A) : IsFlat (u N t a) :=
    (isFlatTrial_trig _).flat _ ((h.trial N).mem_u t a)
  have fq (N : ℕ) (t : ℝ) (a : A) : IsFlat (q N t a) :=
    (isFlatTrial_trig _).flat _ ((h.trial N).mem_q t a)
  obtain ⟨v, hv, hvF⟩ := exists_flat_limit (T := ℝ × A) (I := {s | |s.1 - t₀| < δ})
    (f := fun N s ↦ u N s.1 s.2) (fun N s ↦ fu N s.1 s.2) fun k ↦ by
      obtain ⟨F, hF, hc⟩ := h.cauchy_u k
      exact ⟨F, hF, fun N m hN s hs ↦ hc N m hN s.1 hs s.2⟩
  obtain ⟨p, hp, hpF⟩ := exists_flat_limit (T := ℝ × A) (I := {s | |s.1 - t₀| < δ})
    (f := fun N s ↦ q N s.1 s.2) (fun N s ↦ fq N s.1 s.2) fun k ↦ by
      obtain ⟨F, hF, hc⟩ := h.cauchy_q k
      exact ⟨F, hF, fun N m hN s hs ↦ hc N m hN s.1 hs s.2⟩
  have hI : IsOpen {t | |t - t₀| < δ} := isOpen_lt (by fun_prop) continuous_const
  have hsub : {t | |t - t₀| < δ} ×ˢ (univ : Set FlatPoint) ⊆ {t | |t - t₀| ≤ δ} ×ˢ univ :=
    prod_mono (fun t (h : |t - t₀| < δ) ↦ h.le) Subset.rfl
  have ptu (w : List BootLetter) (t : ℝ) (ht : |t - t₀| < δ) (a : A) (x : FlatPoint) :
      Tendsto (fun N ↦ flatWord w (u N t a) x) atTop (𝓝 (flatWord w (v (t, a)) x)) := by
    obtain ⟨F, hF, hle⟩ := hvF w
    exact tendsto_of_le hF fun N ↦ hle N (t, a) ht x
  have ptq (w : List BootLetter) (t : ℝ) (ht : |t - t₀| < δ) (a : A) (x : FlatPoint) :
      Tendsto (fun N ↦ flatWord w (q N t a) x) atTop (𝓝 (flatWord w (p (t, a)) x)) := by
    obtain ⟨F, hF, hle⟩ := hpF w
    exact tendsto_of_le hF fun N ↦ hle N (t, a) ht x
  refine ⟨fun t a ↦ v (t, a), fun t a ↦ p (t, a), ⟨fun t ht a ↦ hv (t, a) ht,
    fun t ht a ↦ hp (t, a) ht, fun w a ↦ ?_, fun w a ↦ ?_, fun t ht w a x ↦ ?_, fun t ht a x ↦ ?_⟩,
    ?_, fun t ht a x ↦ ?_⟩
  · obtain ⟨F, hF, hle⟩ := hvF w
    exact (tendstoUniformlyOn_of_le (s := {t | |t - t₀| < δ} ×ˢ univ)
      (f := fun N (z : ℝ × FlatPoint) ↦ flatWord w (u N z.1 a) z.2)
      (g := fun z ↦ flatWord w (v (z.1, a)) z.2) hF
      fun N z hz ↦ hle N (z.1, a) hz.1 z.2).continuousOn
        (Frequently.of_forall fun N ↦ ((h.trial N).cont_u w a).mono hsub)
  · obtain ⟨F, hF, hle⟩ := hpF w
    exact (tendstoUniformlyOn_of_le (s := {t | |t - t₀| < δ} ×ˢ univ)
      (f := fun N (z : ℝ × FlatPoint) ↦ flatWord w (q N z.1 a) z.2)
      (g := fun z ↦ flatWord w (p (z.1, a)) z.2) hF
      fun N z hz ↦ hle N (z.1, a) hz.1 z.2).continuousOn
        (Frequently.of_forall fun N ↦ ((h.trial N).cont_q w a).mono hsub)
  · obtain ⟨F, hF, hle⟩ := hpF w
    exact hasDerivAt_of_tendstoUniformlyOn (f := fun N s ↦ flatWord w (u N s a) x)
      (f' := fun N s ↦ flatWord w (q N s a) x) (g' := fun s ↦ flatWord w (p (s, a)) x) hI
      (tendstoUniformlyOn_of_le hF fun N s hs ↦ hle N (s, a) hs x)
      (Eventually.of_forall fun N s hs ↦ (h.trial N).deriv s (le_of_lt hs) w a x)
      (fun s hs ↦ ptu w s hs a x) ht
  · -- The equation in the limit.
    obtain ⟨F, hF, hle⟩ := h.defect
    have h₀ : Tendsto (fun N ↦ S.defect t (u N t) (q N t) a x) atTop (𝓝 0) :=
      tendsto_of_le hF fun N ↦ by
        rw [sub_zero]
        exact hle N t (le_of_lt ht) a x
    refine tendsto_nhds_unique ?_ h₀
    have hsubst {Φ : ℝ × FlatPoint × (A → ℝ) → ℝ} (hΦ : IsFlatCoefficient Φ) :
        Tendsto (fun N ↦ flatSubst Φ t (u N t) x) atTop
          (𝓝 (flatSubst Φ t (fun a ↦ v (t, a)) x)) :=
      (hΦ.smooth.continuous.tendsto _).comp (tendsto_const_nhds.prodMk_nhds
        (tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.mpr fun b ↦ ptu [] t ht b x)))
    exact ((hsubst (hS.mass a)).mul (ptq [] t ht a x)).sub ((hsubst (hS.source a)).sub
      (tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun b _ ↦
        (hsubst (hS.flux i a b)).mul (ptu [i] t ht b x)))
  · funext a x
    obtain ⟨F, hF, hle⟩ := h.initial
    exact tendsto_nhds_unique (ptu [] t₀ (by rw [sub_self, abs_zero]; exact hδ) a x)
      (tendsto_of_le hF fun N ↦ hle N a x)
  · exact le_of_tendsto (ptq [] t ht a x).abs
      (Eventually.of_forall fun N ↦ (h.bound N t (le_of_lt ht) a x).2)

/-- Appendix B.2: local existence for a symmetric system with time matrix depending on the unknown.
The length `δ` of the interval and the bound `M` of the time derivative depend on the data only
through the bound `K` of the derivatives of order at most nine. -/
theorem FlatSystem.IsRegular.exists_local_solution [DecidableEq A] (hS : S.IsRegular c)
    (α β K : ℝ) :
    ∃ δ > (0 : ℝ), δ ≤ 1 ∧ ∃ M : ℝ, ∀ t₀ ∈ Icc α β, ∀ u₀ : A → FlatPoint → ℝ, (∀ a, IsFlat (u₀ a)) →
      (∀ a, FlatSup 9 (u₀ a) K) → ∃ u q, IsFlatSolution S {t | |t - t₀| < δ} u q ∧ u t₀ = u₀ ∧
        ∀ t, |t - t₀| < δ → ∀ a x, |q t a x| ≤ M := by
  obtain ⟨δ, hδ, hδ₁, M, h⟩ := hS.exists_approximation α β K
  refine ⟨δ, hδ, hδ₁, M, fun t₀ ht₀ u₀ hu₀ hK ↦ ?_⟩
  obtain ⟨u, q, huq⟩ := h t₀ ht₀ u₀ hu₀ hK
  exact huq.exists_solution hS hδ

end NLW
