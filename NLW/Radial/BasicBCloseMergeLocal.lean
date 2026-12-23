module

public import NLW.Acoustic.ShiftedCloseSolverReadBasic
public import NLW.Radial.BasicBCloseMergeWeak

/-! # Order-indexed local periodic solvers from the smooth basic estimate

Section 5.6 (existence in Proposition 5.3) and Theorem 3(i). The basic estimate is used only for
finite sums of smooth jets that solve the regularized equations.
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace NLW

local notation "Order" => {n : ℕ // 3 ≤ n ∧ n ≤ 200}

variable {I : Type*} [Fintype I] (dirs : I → (ℝ × ℝ) × Space)
variable {R a b S R₀ ρ ε ε₀ α L δ : ℝ} {Ω : ℝ × ℝ} {H d : ℝ → ℝ}
variable {ρb : C(BallForcingDomain R, ℝ)}

local notation "E" => JoinedPhysicalModalL2 R a b S
local notation "Src" => JoinedL2Source R a b S ρb 1
local notation "Core" => periodicDirichletCore R₀
local notation "V" => (periodicDirichletEnergy dirs R₀ : Type _)
local notation "S₂" => Lp ℝ 2 (periodicEnergyMeasure R₀)
local notation "Kernels" => Order → ℝ → C(ℝ × (OuterTorus × UnitSphere), E →L[ℝ] ℝ)

/-- Theorem 3(i) and Section 5.6, with (5.40): `exists_shiftedLocalPeriodicSolvers_of_basicB` with
its estimate on the regularized radial solves deduced from the basic estimate for smooth solutions.
The paired tests of the radial solve are the forms `base n` and `rhs n` tested on the compatible
space. -/
theorem exists_shiftedLocalPeriodicSolvers_of_smooth_basicB
    {J : Type*} (hR : 0 < R) (hab : a < b)
    (hH : Continuous H) (hε : ε ∈ Ioo 0 ε₀) (hα : 0 < α) (hL : 0 < L) (hδ : 0 < δ)
    (hd : Continuous d) (hd₀ : ∀ r, d r ≠ 0) (Kb Kx : Kernels)
    (test : Order → J → E →L[ℝ] ℝ)
    (htest : ∀ n j (p : JoinedSmoothJetMode R a b), test n j (p.jet ε Ω S hR hab) = 0)
    (form : Order → E →L[ℝ] E →L[ℝ] ℝ) (load : Order → Src →L[ℝ] E →L[ℝ] ℝ)
    (G : Order → Src →L[ℝ] joinedCompatibleSpace ε Ω S hR hab)
    (hG : ∀ n g (z : joinedCompatibleSpace ε Ω S hR hab), form n (G n g) z = load n g z)
    (L₀ : Order → Core → E →L[ℝ] ℝ) (F₀ : Order → Core → Src →L[ℝ] ℝ)
    (hpairDense : ∀ n, ∀ v ∈ periodicLocalTests ρ R₀, (L₀ n v, F₀ n v) ∈
      (Submodule.span ℝ (range fun z : joinedCompatibleSpace ε Ω S hR hab ↦
        ((form n).flip z, (load n).flip z))).topologicalClosure)
    (Dsrc : Order → Set Src) (hDsrc : ∀ n, Dense (Dsrc n))
    (hjet : ∀ n, ∀ g ∈ Dsrc n, (G n g : E) ∈ Submodule.span ℝ
      (Set.range fun p : JoinedSmoothJetMode R a b => p.jet ε Ω S hR hab))
    (k r Cb : Order → ℝ) (hk : ∀ n, 0 ≤ k n) (hr : ∀ n, 0 < r n) (hCb : ∀ n, 0 ≤ Cb n)
    (hsmooth : ∀ n τ, 0 < τ → ∀ (f : Src) (u : joinedCompatibleSpace ε Ω S hR hab),
      (u : E) ∈ Submodule.span ℝ
        (Set.range fun p : JoinedSmoothJetMode R a b => p.jet ε Ω S hR hab) →
      (∀ z : joinedCompatibleSpace ε Ω S hR hab, form n u z + load n
        (shiftedOrderNativeRegularizer (Ω := Ω) ρb hH hε hα hL hδ hd hd₀ Kb Kx n τ u) z =
          load n f z) →
      ∃ E₀ Sb : ℝ, ε * (‖(u : E)‖ / r n) ^ 2 ≤ E₀ ∧ Sb ≤ ‖f.fst‖ ∧
        ε * ((Real.sqrt ε)⁻¹ * Real.sqrt E₀) ≤
          (k n * ‖joinedShellForcingStripIsometry a b S f.snd‖ + Cb n * Sb) / (1 / 32))
    (P₀ : Order → Core → E →L[ℝ] ℝ)
    (hP : ∀ n, ∀ v ∈ periodicLocalTests ρ R₀, Tendsto (fun τ : ℝ ↦ (F₀ n v).comp
      (shiftedOrderNativeRegularizer (Ω := Ω) ρb hH hε hα hL hδ hd hd₀ Kb Kx n τ))
      (𝓝[>] 0) (𝓝 (P₀ n v)))
    (A : Order → PeriodicEnergyCoefficients I R₀)
    (T : ∀ n, joinedDirichletEnergy (test n) (joinedPhysicalModalTrace hab) →L[ℝ] V)
    (Dread : ∀ n, Set (joinedDirichletEnergy (test n) (joinedPhysicalModalTrace hab)))
    (hDread : ∀ n, Dense (Dread n))
    (hform : ∀ n, ∀ v ∈ periodicLocalTests ρ R₀, ∀ u ∈ Dread n,
      periodicEnergyForm dirs R₀ (A n) (T n u) (periodicDirichletCoreInclusion dirs R₀ v) =
        (L₀ n v + P₀ n v) (u : E))
    (F : Order → S₂ →L[ℝ] Src)
    (hsource : ∀ n, ∀ v ∈ periodicLocalTests ρ R₀, ∀ f, F₀ n v (F n f) =
      periodicEnergySourceTest dirs R₀ f (periodicDirichletCoreInclusion dirs R₀ v)) :
    ∃ Gp : Order → S₂ →L[ℝ] V,
      (∀ n, ‖Gp n‖ ≤ ‖T n‖ * (r n * (32 * (k n + Cb n) / ε) * ‖F n‖)) ∧
      ∀ n f, ∀ v ∈ periodicLocalTests ρ R₀,
        periodicEnergyForm dirs R₀ (A n) (Gp n f) (periodicDirichletCoreInclusion dirs R₀ v) =
          periodicEnergySourceTest dirs R₀ f (periodicDirichletCoreInclusion dirs R₀ v) := by
  let i := (joinedCompatibleSpace ε Ω S hR hab).subtypeL
  obtain ⟨Gj, hGj, hbasicB⟩ := exists_joinedDirichlet_solves_basicB_of_smooth hR hab
    hH hε hα hL hδ hd hd₀ Kb Kx test htest (fun n => (form n).bilinearComp i i)
    (fun n => (load n).bilinearComp (ContinuousLinearMap.id ℝ Src) i) G
    (fun n g => ContinuousLinearMap.ext (hG n g)) Dsrc hjet k r Cb
    (fun n τ hτ f u hu h => hsmooth n τ hτ f u hu fun z => DFunLike.congr_fun h z)
  exact exists_shiftedLocalPeriodicSolvers_of_basicB dirs hab hH hε hα hL hδ hd hd₀ Kb Kx test
    (fun n (z : joinedCompatibleSpace ε Ω S hR hab) => (form n).flip z)
    (fun n z => (load n).flip z) Gj
    (fun n g z => by
      change form n (Gj n g : E) z = load n g z
      rw [hGj]
      exact hG n g z)
    L₀ F₀ hpairDense Dsrc hDsrc k r Cb hk hr hCb hbasicB P₀ hP A T Dread hDread hform F hsource

end NLW
