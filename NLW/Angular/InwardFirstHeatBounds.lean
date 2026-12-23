module

public import NLW.Angular.FirstHeatSolution

import NLW.Angular.UniformHeatJets
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Positivity

/-! # Uniform estimates for the first inward heat coefficient

The physical packet envelope gives the scale-one forcing bounds after
projection and tapering. The trace correction and all mixed derivative
estimates concern the same spherical solution.
-/

public section

open Function MeasureTheory Metric Set
open scoped ContDiff

namespace NLW

/-- A physical packet envelope and a cell-balanced physical target determine
the first inward heat solution. The constants depend on the frequency
parameters and the common physical derivative bounds. The forcing decays
rapidly on scale one. On scale `D₁²` only the undifferentiated heat coefficient
costs a factor `D₁²` in the time jet estimates. The normalized Laplacian
approximates the target at both matching times, and on the initial interval
through time two every positive time derivative has scale-one bounds with
fixed rotation words. -/
theorem exists_inward_first_heat_bounds {N Λ : ℕ}
    (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) (B : ℕ → ℝ) (hB : ∀ m, 0 ≤ B m) :
    ∃ a₀ : ℝ, 0 ≤ a₀ ∧ a₀ < 1 ∧
      ∃ A : ℕ → ℕ → ℕ → ℝ, (∀ L m j, 0 ≤ A L m j) ∧
      ∃ Ctrace : ℕ → ℝ, (∀ L, 0 ≤ Ctrace L) ∧
      ∃ Clap : ℕ → ℕ → ℝ, (∀ L j, 0 ≤ Clap L j) ∧
      ∃ Cjet : ℕ → ℕ → ℕ → ℝ, (∀ L m j, 0 ≤ Cjet L m j) ∧
      ∀ {ε J d c : ℝ}, 0 < ε → ε ≤ 1 → 1 ≤ d → 1 ≤ c →
        let D := ε ^ (-1 / 256 : ℝ)
        let D₁ := ε ^ (-1 / 128 : ℝ)
        let a := 1 - ε ^ (1 / 8 : ℝ)
        d ≤ D → 120 * D ≤ D₁ → D₁ ≤ J → a₀ ≤ a →
        ∀ {n : ℕ}, 0 < n →
          ∀ {p : Fin n → UnitSphere} {S : Fin n → Finset UnitSphere},
            AngularPacketGeometry (D / J) (d / J) p S →
              ∀ (hJ : 1 ≤ J) (hD : 1 ≤ D) {lam F : Space → ℝ},
                ContDiff ℝ ∞ lam → ContDiff ℝ ∞ F →
                (∀ x, lam x ∈ Icc 0 1) →
                (∀ x, (∀ i, ∀ q ∈ S i, d / 10 ≤ dist x (J • (q : Space))) → lam x = 0) →
                (∀ i, (∫ x : PhysicalSphere J in
                  angularCell (fun k => sphereDilation (zero_lt_one.trans_le hJ) (p k)) i,
                    F (x : Space) ∂physicalSphereProb (zero_lt_one.trans_le hJ)) = 0) →
                (∀ (m : ℕ) (x : Space),
                  ‖iteratedFDeriv ℝ m lam x‖ ≤ B m * (d⁻¹) ^ m ∧
                  ‖iteratedFDeriv ℝ m (fun y => c * F y) x‖ ≤ B m * (d⁻¹) ^ m) →
                let lamPlane := fun i => frameChartEnvelope (p i) J D lam
                let Funit := fun z : Space => F (J • z)
                let f := globalFirstHeatSource N Λ p lamPlane hJ hD
                (∀ (i : Fin n) (t : ℝ), a ≤ t →
                  ∀ (x : Space), dist x (p i : Space) ≤ 3 * D / J → ∀ phase : ℝ,
                    f t x = (1 / 4) * deriv (fun u : ℝ => u ^ 2 * angularMean
                      (fun θ => qIn N Λ (lamPlane i) u (frameProjection (p i) (J • x))
                        θ phase ^ 2)) t) ∧
                (∀ L m j (w : List (Fin 3 × Fin 3)), w.length ≤ L →
                  ∀ t ≥ a, ∀ y : UnitSphere,
                    |iteratedDerivWithin m (fun u => scaledSphereWord J w
                      (fun z => f u (z : Space)) y) (Ici a) t| ≤ A L m j * ((1 + t) ^ j)⁻¹) ∧
                ∃ Uₐ : Space → ℝ, ContDiff ℝ ∞ Uₐ ∧
                  (∀ y : UnitSphere, Uₐ (y : Space) =
                    angularHeatInverse (1 / (2 * J)) (D₁ ^ 2) a f a y) ∧
                  let H := angularHeatAdjusted J D₁ a f Funit Uₐ
                  (∀ Vₐ : Space → ℝ, ContDiff ℝ ∞ Vₐ →
                    (∀ y : UnitSphere, Vₐ (y : Space) =
                      angularHeatInverse (1 / (2 * J)) (D₁ ^ 2) a f a y) →
                    angularHeatAdjusted J D₁ a f Funit Vₐ = H) ∧
                  (∃ G : ℝ × Space → ℝ, ContDiffOn ℝ ∞ G (Ici a ×ˢ (univ : Set Space)) ∧
                    ∀ t ≥ a, ∀ y : UnitSphere, G (t, y) = H t y) ∧
                  (∀ t ≥ a, ∀ y : UnitSphere,
                    HasDerivWithinAt (fun u => H u y)
                      (f t (y : Space) + (1 / (2 * J)) ^ 2 * sphereLaplacian (H t) y)
                      (Ici a) t) ∧
                  (∀ L (w : List (Fin 3 × Fin 3)), w.length ≤ L → ∀ y : UnitSphere,
                    let E := fun t => scaledSphereWord J w
                      (fun z => Funit (z : Space) - (J ^ 2)⁻¹ * sphereLaplacian (H t) z) y
                    |E a| ≤ Ctrace L * ε ^ (1 / 256 : ℝ) ∧
                    |E 1| ≤ Ctrace L * ε ^ (1 / 256 : ℝ)) ∧
                  (∀ L j (w : List (Fin 3 × Fin 3)), w.length ≤ L → ∀ t ≥ a, ∀ y : UnitSphere,
                    |scaledSphereWord J w (fun z => (J ^ 2)⁻¹ * sphereLaplacian (H t) z) y| ≤
                      Clap L j * ((1 + t / D₁ ^ 2) ^ j)⁻¹) ∧
                  (∀ L m j (w : List (Fin 3 × Fin 3)), w.length ≤ L → ∀ t ≥ a, ∀ y : UnitSphere,
                    |scaledSphereWord J w (fun z => iteratedDerivWithin m
                      (fun u => H u z) (Ici a) t) y| ≤
                      Cjet L m j * (if m = 0 then D₁ ^ 2 else 1) * ((1 + t / D₁ ^ 2) ^ j)⁻¹) ∧
                  (∀ L k j (w : List (Fin 3 × Fin 3)), w.length ≤ L →
                    ∀ t ∈ Icc a 2, ∀ y : UnitSphere,
                      |scaledSphereWord J w (fun z => iteratedDerivWithin k
                        (derivWithin (fun u => H u z) (Ici a)) (Ici a) t) y| ≤
                        (3 : ℝ) ^ j * Cjet L (k + 1) 0 * ((1 + t) ^ j)⁻¹) := by
  obtain ⟨Bplane, P, hBplane, hP, hdata⟩ := exists_frameChartEnvelope_first_heat_data B hB
  have hN₁ : 1 ≤ N := (by decide : 1 ≤ 56033280).trans hN
  have hΛpos : 0 < Λ := (by decide : 0 < 4).trans_le hΛ
  obtain ⟨A, hA, hsource⟩ := exists_globalFirstHeatSource_derivative_bounds hN₁ hΛpos Bplane hBplane
  obtain ⟨a₀, ha₀, ha₀₁, Ctrace, hCtrace, Clap, hClap, _, _, hheat⟩ :=
    exists_globalFirstHeatSource_solution hN hΛ Bplane P hBplane hP
  obtain ⟨K, hK, hjets⟩ := exists_uniform_angularHeatAdjusted_jets
  let M (L m j : ℕ) := max (P (L + 2 * (m - 1))) (A (L + 2 * max 1 m) m (j + 2))
  have hM (L m j : ℕ) : 0 ≤ M L m j := (hP _).trans (le_max_left _ _)
  let Cjet (L m j : ℕ) := K m j * M L m j
  refine ⟨a₀, ha₀, ha₀₁, A, hA, Ctrace, hCtrace, Clap, hClap, Cjet,
    fun L m j => mul_nonneg (hK m j) (hM L m j), ?_⟩
  intro ε J d c hε hε₁ hd hc D D₁ a hdD hDD₁ hD₁J ha₀a n hn p S hgeom hJ hD lam F
    hlam hF hrange hfar hmean hphysical lamPlane Funit f
  obtain ⟨hlamPlane, hrangePlane, hplane, hFunit, hmeanUnit, hFword⟩ :=
    hdata hJ hd hdD (hDD₁.trans hD₁J) hc hgeom (zero_lt_one.trans_le hJ)
      hlam hF hrange hfar hmean hphysical
  obtain ⟨_, hDD₁', ha, ha₁, _⟩ := trace_scales_bounds hε hε₁
  have hD₁ : 1 ≤ D₁ := hD.trans hDD₁'
  have hf : ContDiff ℝ ∞ (uncurry f) := contDiff_globalFirstHeatSource hlamPlane hJ hD
  have hs := hsource hgeom hJ hD hlamPlane hplane a ha
  have hdec : HasScaledSphereSourceDecay J a 1 f := by
    intro w j
    refine ⟨A w.length 0 j, hA _ _ _, fun t ht y => ?_⟩
    simpa only [iteratedDerivWithin_zero, div_one] using hs t ht w.length 0 j 0 le_rfl w le_rfl y
  obtain ⟨hcore, Uₐ, hUₐ, hinit, _, hEq, _, _, htrace, hforward, _⟩ :=
    hheat hε hε₁ hDD₁ hD₁J hn hgeom hJ hD hlamPlane hrangePlane hplane hFunit hmeanUnit hFword
  obtain ⟨Vₐ, hVₐ, hVinit, G, hG, hGext, hjet⟩ :=
    hjets hJ hD₁ ha ha₁ hf hFunit hdec
  let H := angularHeatAdjusted J D₁ a f Funit Uₐ
  have hsame : angularHeatAdjusted J D₁ a f Funit Vₐ = H :=
    angularHeatAdjusted_congr_initial_extension hVₐ hUₐ (fun y => (hVinit y).trans (hinit y).symm)
  rw [hsame] at hGext hjet
  have hmix (L m j : ℕ) (w : List (Fin 3 × Fin 3)) (hw : w.length ≤ L)
      (t : ℝ) (ht : a ≤ t) (y : UnitSphere) :
      |scaledSphereWord J w (fun z => iteratedDerivWithin m (fun u => H u z) (Ici a) t) y| ≤
        Cjet L m j * (if m = 0 then D₁ ^ 2 else 1) * ((1 + t / D₁ ^ 2) ^ j)⁻¹ := by
    refine hjet m L j (M L m j) (hM L m j) ?_ ?_ w hw t ht y
    · intro v hv z
      exact (hFword _ v hv z).trans (le_max_left _ _)
    · intro k hk v hv s hst z
      exact (hs s hst _ _ _ k hk v hv z).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (inv_nonneg.mpr (pow_nonneg (add_nonneg zero_le_one (ha.trans hst)) _)))
  refine ⟨fun i t ht => hcore i t (ha₀a.trans ht), ?_, Uₐ, hUₐ, hinit,
    ?_, ⟨G, hG, hGext⟩, hEq, htrace, ?_, hmix, ?_⟩
  · intro L m j w hw t ht y
    exact hs t ht L m j m le_rfl w hw y
  · intro Wₐ hWₐ hWinit
    exact angularHeatAdjusted_congr_initial_extension hWₐ hUₐ
      (fun y => (hWinit y).trans (hinit y).symm)
  · intro L j w hw t ht y
    exact (hforward L j w hw t ht y).2
  · intro L k j w hw t ht y
    have hmix₀ := hmix L (k + 1) 0 w hw t ht.1 y
    simp only [iteratedDerivWithin_succ', Nat.add_one_ne_zero, ite_false, pow_zero,
      inv_one, mul_one] at hmix₀
    have ht₀ : 0 ≤ t := ha.trans ht.1
    have hbase : 0 < 1 + t := add_pos_of_pos_of_nonneg zero_lt_one ht₀
    have hpow : (1 + t) ^ j ≤ (3 : ℝ) ^ j :=
      pow_le_pow_left₀ hbase.le (by linarith only [ht.2]) j
    refine hmix₀.trans ?_
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hbase j), mul_comm ((3 : ℝ) ^ j)]
    exact mul_le_mul_of_nonneg_left hpow (mul_nonneg (hK _ _) (hM _ _ _))

end NLW
