module

public import NLW.Acoustic.SeedTrialOpDamping
import all NLW.Radial.JoinedRegularizationCompact
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Smoothness of the coefficients of the ball operator

Proof of Lemma 6.2 in the ball. For a smooth trial field the coefficients of the operator in the
global frame of the ball, and those of the damping term, are smooth near every point where the
denominators on the trial segment are nondegenerate.
-/

public section

open Filter Finset Set
open scoped BigOperators ContDiff RealInnerProductSpace Topology

namespace NLW

local notation "Angles" => ℝ × ℝ
local notation "ST" => ℝ × Space
local notation "Slow" => Angles × Space

private theorem cast_le_infty (n : ℕ) : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top

section General

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

/-- A smooth function has bounded jets at a point. -/
private theorem eventually_jet {f : E → ℝ} {x : E} (hf : ContDiffAt ℝ ∞ f x) (m : ℕ) :
    ∀ᶠ Λ : ℝ in atTop, SeedTrialOpJet m f x (Λ ^ 1) := by
  have h : ∀ i ∈ range (m + 1), ∀ᶠ Λ : ℝ in atTop, ‖iteratedFDeriv ℝ i f x‖ ≤ Λ :=
    fun i _ => eventually_ge_atTop _
  filter_upwards [(Filter.eventually_all_finset _).2 h] with Λ hΛ
  rw [pow_one]
  exact .of_forall_le (hf.of_le (cast_le_infty m)) fun i hi => hΛ i (mem_range.2 (Nat.lt_succ_iff.2 hi))

variable {α ε : ℝ} {p v q : E → SeedFirstJet n} {H K : E → SeedHessianJet n} {x : E}

/-- Smooth jets satisfy the bounds of the coefficient estimates with a large constant. -/
private theorem eventually_bounds (hα : 0 ≤ α) (hα₁ : α ≤ 1) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hp : ContDiffAt ℝ ∞ p x) (hv : ContDiffAt ℝ ∞ v x) (hq : ContDiffAt ℝ ∞ q x)
    (hH : ContDiffAt ℝ ∞ H x) (hK : ContDiffAt ℝ ∞ K x) (hW : seedSpacelike (p x) ≠ 0) (m : ℕ) :
    ∀ᶠ Λ : ℝ in atTop, SeedTrialOpScale m n Λ 0 α ε ∧ SeedTrialOpBase m 1 Λ α p H x ∧
      SeedTrialOpFirst m Λ 0 1 v v x ∧ SeedTrialOpTest m 1 Λ q K x := by
  have hp₂ (i : Fin n) : ContDiffAt ℝ ∞ (fun y => (p y).2 i) x := contDiffAt_pi.1 hp.snd i
  have hv₂ (i : Fin n) : ContDiffAt ℝ ∞ (fun y => (v y).2 i) x := contDiffAt_pi.1 hv.snd i
  have hq₂ (i : Fin n) : ContDiffAt ℝ ∞ (fun y => (q y).2 i) x := contDiffAt_pi.1 hq.snd i
  have hs {J : E → SeedHessianJet n} (hJ : ContDiffAt ℝ ∞ J x) (i j : Fin n) :
      ContDiffAt ℝ ∞ (fun y => (J y).1 i j) x := contDiffAt_pi.1 (contDiffAt_pi.1 hJ.fst i) j
  have hm {J : E → SeedHessianJet n} (hJ : ContDiffAt ℝ ∞ J x) (i : Fin n) :
      ContDiffAt ℝ ∞ (fun y => (J y).2.1 i) x := contDiffAt_pi.1 hJ.snd.fst i
  have hW' : ContDiffAt ℝ ∞ (fun y => seedSpacelike (p y)) x := by
    unfold seedSpacelike
    exact contDiffAt_const.sub (ContDiffAt.sum fun i _ => (hp₂ i).pow 2)
  have hJ : ContDiffAt ℝ ∞ (fun y => (∑ i, ∑ j, (H y).1 i j * ((p y).2 i * (p y).2 j)) /
      seedSpacelike (p y)) x :=
    ContDiffAt.div (ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ =>
      (hs hH i j).mul ((hp₂ i).mul (hp₂ j))) hW' hW
  have all {ι : Type} [Fintype ι] {f : ι → E → ℝ} (h : ∀ i, ContDiffAt ℝ ∞ (f i) x) :
      ∀ᶠ Λ : ℝ in atTop, ∀ i, SeedTrialOpJet m (f i) x (Λ ^ 1) :=
    eventually_all.2 fun i => eventually_jet (h i) m
  filter_upwards [eventually_ge_atTop (seedTrialOpThreshold m), eventually_ge_atTop (n : ℝ),
    eventually_ge_atTop (0 : ℝ), eventually_jet hp.fst m, all hp₂,
    all fun a : Fin n × Fin n => hs hH a.1 a.2, all (hm hH), eventually_jet hH.snd.snd m,
    eventually_jet (contDiffAt_const.div hW' hW) m, eventually_jet hJ m, eventually_jet hv.fst m,
    all hv₂, eventually_jet hq.fst m, all hq₂, all fun a : Fin n × Fin n => hs hK a.1 a.2,
    all (hm hK), eventually_jet hK.snd.snd m] with Λ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄
      h₁₅ h₁₆ h₁₇
  exact ⟨⟨h₁, h₂, le_rfl, hα, hα₁, hε, hε₁⟩,
    ⟨h₄, h₅, fun i j => h₆ (i, j), h₇, h₈, h₉, h₁₀, hW⟩,
    ⟨SeedTrialOpPair.same h₁₁ h₃ le_rfl, fun i => SeedTrialOpPair.same (h₁₂ i) h₃ le_rfl⟩,
    ⟨h₁₃, h₁₄, fun i j => h₁₅ (i, j), h₁₆, h₁₇⟩⟩

/-- The operator of smooth jets is smooth where the denominators are nondegenerate. -/
theorem contDiffAt_seedTrialOperator (hα : 0 ≤ α) (hα₁ : α ≤ 1) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hp : ContDiffAt ℝ ∞ p x) (hv : ContDiffAt ℝ ∞ v x) (hq : ContDiffAt ℝ ∞ q x)
    (hH : ContDiffAt ℝ ∞ H x) (hK : ContDiffAt ℝ ∞ K x) (hW : seedSpacelike (p x) ≠ 0)
    (hgap : ∀ t ∈ Icc (0 : ℝ) 1, SeedTrialOpGap α (α * ε / 2) (p x) (v x) t) :
    ContDiffAt ℝ ∞ (fun y => seedTrialOperator α (α * ε / 2) (p y) (v y) (q y) (H y) (K y)) x := by
  refine contDiffAt_infty.2 fun m => ?_
  obtain ⟨N, hN⟩ := exists_seedTrialOperator_pair (n := n) (E := E) m 1
  obtain ⟨Λ, hs, hP, hV, hT⟩ := (eventually_bounds hα hα₁ hε hε₁ hp hv hq hH hK hW m).exists
  exact (hN hs hP hV hgap hgap hT).left.smooth

/-- The damping term of smooth jets is smooth where the denominators are nondegenerate. -/
theorem contDiffAt_interiorSeedChirpCoefficient (hα : 0 ≤ α) (hα₁ : α ≤ 1) (hε : 0 ≤ ε)
    (hε₁ : ε ≤ 1) (hp : ContDiffAt ℝ ∞ p x) (hv : ContDiffAt ℝ ∞ v x) (hq : ContDiffAt ℝ ∞ q x)
    (hW : seedSpacelike (p x) ≠ 0)
    (hgap : ∀ t ∈ Icc (0 : ℝ) 1, SeedTrialOpGap α (α * ε / 2) (p x) (v x) t) :
    ContDiffAt ℝ ∞ (fun y =>
      seedChirpCoefficient (interiorSeedChirp α) (α * ε / 2) 1 1 (p y) (v y) (q y)) x := by
  refine contDiffAt_infty.2 fun m => ?_
  obtain ⟨N, hN⟩ := exists_interiorSeedChirpCoefficient_pair (n := n) (E := E) m 1
  obtain ⟨Λ, hs, hP, hV, hT⟩ := (eventually_bounds (H := fun _ => 0) (K := fun _ => 0) hα hα₁ hε hε₁
    hp hv hq contDiffAt_const contDiffAt_const hW m).exists
  exact (hN hs hP hV hgap hgap hT).left.smooth

end General

section Frame

variable (ε : ℝ) (Ω : Angles) (b : OrthonormalBasis (Fin 3) ℝ Space)

theorem contDiff_seedTrialOpCoordinate (k : Fin 3) : ContDiff ℝ ∞ (seedTrialOpCoordinate b k) := by
  have hT : ContDiff ℝ ∞ joinedHyperboloidTime := by
    unfold joinedHyperboloidTime
    exact (contDiff_const.add (contDiff_id.norm_sq ℝ)).sqrt fun y => by positivity
  refine ContDiff.div (contDiff_id.inner ℝ contDiff_const) (contDiff_const.add hT) fun x => ?_
  have h : 0 ≤ joinedHyperboloidTime x := Real.sqrt_nonneg _
  positivity

theorem contDiff_seedTrialOpVector (k : Option (Fin 3)) :
    ContDiff ℝ ∞ (seedTrialOpVector ε Ω b k) := by
  cases k with
  | none => exact contDiff_const
  | some i =>
    have h : (fun x => interiorHyperbolicFrameMap x (b i)) =
        fun x => b i + seedTrialOpCoordinate b i x • x :=
      funext fun x => interiorHyperbolicFrameMap_apply x (b i)
    refine contDiff_const.prodMk (ContDiff.comp (g := fun x => interiorHyperbolicFrameMap x (b i))
      ?_ contDiff_snd)
    rw [h]
    exact contDiff_const.add ((contDiff_seedTrialOpCoordinate b i).smul contDiff_id)

/-- The derivatives along the frame of a smooth function are smooth. -/
theorem contDiff_seedTrialOpDeriv (k : Option (Fin 3)) {u : Slow → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (seedTrialOpDeriv ε Ω b k u) :=
  (hu.fderiv_right (m := ∞) (by simp)).clm_apply (contDiff_seedTrialOpVector ε Ω b k)

theorem contDiff_seedTrialOpBallFirst {u : Slow → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (seedTrialOpBallFirst ε Ω b u) := by
  have h := funext (seedTrialOpBallFirst_eq ε Ω b (hu.of_le (by simp)))
  rw [h]
  exact (contDiff_seedTrialOpDeriv ε Ω b none hu).prodMk
    (contDiff_pi.2 fun i => contDiff_seedTrialOpDeriv ε Ω b (some i) hu)

theorem contDiff_seedTrialOpBallSecond {u : Slow → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (seedTrialOpBallSecond ε Ω b u) := by
  have h := funext (seedTrialOpBallSecond_eq ε Ω b (hu.of_le (cast_le_infty 2)))
  rw [h]
  have hd (k : Option (Fin 3)) := contDiff_seedTrialOpDeriv ε Ω b k hu
  have hy (k : Fin 3) : ContDiff ℝ ∞ fun z : Slow => seedTrialOpCoordinate b k z.2 :=
    (contDiff_seedTrialOpCoordinate b k).comp contDiff_snd
  refine (contDiff_pi.2 fun i => contDiff_pi.2 fun j => ?_).prodMk ((contDiff_pi.2 fun i =>
    contDiff_seedTrialOpDeriv ε Ω b none (hd (some i))).prodMk
      (contDiff_seedTrialOpDeriv ε Ω b none (hd none)))
  refine ((contDiff_seedTrialOpDeriv ε Ω b (some i) (hd (some j))).sub ((hy j).mul
    (hd (some i)))).add ?_
  split_ifs
  · exact ContDiff.sum fun k _ => (hy k).mul (hd (some k))
  · exact contDiff_const

variable {ε Ω b}

private theorem contDiff_reference {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hge : Function.Even g) :
    ContDiff ℝ ∞ fun z : Slow => hyperboloidReferenceHeight g z.2 :=
  (contDiff_hyperboloidReferenceHeight hg hge).comp contDiff_snd

theorem contDiff_seedTrialOpBallBase {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hge : Function.Even g) :
    ContDiff ℝ ∞ (seedTrialOpBallBase g b) :=
  contDiff_seedTrialOpBallFirst 0 0 b (contDiff_reference hg hge)

theorem contDiff_seedTrialOpBallHessian {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hge : Function.Even g) : ContDiff ℝ ∞ (seedTrialOpBallHessian g b) :=
  contDiff_seedTrialOpBallSecond 0 0 b (contDiff_reference hg hge)

variable {α : ℝ} {g : ℝ → ℝ} {v : Slow → ℝ} {z : Slow}

/-- The coefficients of second order of the ball operator are smooth. -/
theorem contDiffAt_seedTrialOpBallCoeff₂ (hα : 0 ≤ α) (hα₁ : α ≤ 1) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hg : ContDiff ℝ ∞ g) (hge : Function.Even g) (hv : ContDiff ℝ ∞ v)
    (hW : seedSpacelike (seedTrialOpBallBase g b z) ≠ 0)
    (hgap : SeedTrialOpBallGap α ε Ω g b v z) (k l : Option (Fin 3)) :
    ContDiffAt ℝ ∞ (seedTrialOpBallCoeff₂ α ε Ω g b v k l) z :=
  contDiffAt_seedTrialOperator hα hα₁ hε hε₁ (contDiff_seedTrialOpBallBase hg hge).contDiffAt
    (contDiff_seedTrialOpBallFirst ε Ω b hv).contDiffAt contDiffAt_const
      (contDiff_seedTrialOpBallHessian hg hge).contDiffAt contDiffAt_const hW hgap

/-- The connection of the frame depends smoothly on the point. -/
theorem contDiff_seedTrialOpConnection (k : Option (Fin 3)) : ContDiff ℝ ∞ fun z : Slow =>
    seedTrialOpConnection (fun j => seedTrialOpCoordinate b j z.2) k := by
  have hy (k : Fin 3) : ContDiff ℝ ∞ fun z : Slow => seedTrialOpCoordinate b k z.2 :=
    (contDiff_seedTrialOpCoordinate b k).comp contDiff_snd
  have hif (P : Prop) [Decidable P] (j : Fin 3) : ContDiff ℝ ∞ fun z : Slow =>
      if P then seedTrialOpCoordinate b j z.2 else 0 := by
    split_ifs
    exacts [hy j, contDiff_const]
  cases k with
  | none => exact contDiff_const
  | some k => exact (contDiff_pi.2 fun i => contDiff_pi.2 fun j =>
      (hif (i = j) k).sub (hif (i = k) j)).prodMk contDiff_const

/-- The coefficients of first order of the ball operator are smooth. -/
theorem contDiffAt_seedTrialOpBallCoeff₁ (hα : 0 ≤ α) (hα₁ : α ≤ 1) (hε : 0 ≤ ε) (hε₁ : ε ≤ 1)
    (hg : ContDiff ℝ ∞ g) (hge : Function.Even g) (hv : ContDiff ℝ ∞ v)
    (hW : seedSpacelike (seedTrialOpBallBase g b z) ≠ 0)
    (hgap : SeedTrialOpBallGap α ε Ω g b v z) (k : Option (Fin 3)) :
    ContDiffAt ℝ ∞ (seedTrialOpBallCoeff₁ α ε Ω g b v k) z :=
  contDiffAt_seedTrialOperator hα hα₁ hε hε₁ (contDiff_seedTrialOpBallBase hg hge).contDiffAt
    (contDiff_seedTrialOpBallFirst ε Ω b hv).contDiffAt contDiffAt_const
      (contDiff_seedTrialOpBallHessian hg hge).contDiffAt
        (contDiff_seedTrialOpConnection k).contDiffAt hW hgap

end Frame

end NLW
