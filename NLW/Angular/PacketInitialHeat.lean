module

public import NLW.Angular.FirstHeatSolution
public import NLW.Angular.FirstInwardCancellation

/-! # Initial joint cancellation for the packet heat solution

On each packet core the spherical source is the differentiated incident
square. The heat equation therefore cancels the order-two joint coefficient
after subtraction of the radial equation.
-/

public section

open Function MeasureTheory Metric Set
open scoped ContDiff

namespace NLW

/-- On a common closed slab, every solution with the global incident heat
source cancels the order-two joint coefficient for every initial profile
on each packet core. -/
theorem exists_spherical_joint_coefficient_eq_zero_on_packet_cores
    {N Λ : ℕ} (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ) :
    let labels := incidentLabels ((by decide : 0 < (56033280 : ℕ)).trans_le hN) hΛ
    ∃ a₀ : ℝ, 0 ≤ a₀ ∧ a₀ < 1 ∧
      ∀ {J D r : ℝ} {n : ℕ} {p : Fin n → UnitSphere} {S : Fin n → Finset UnitSphere},
        AngularPacketGeometry (D / J) r p S →
        ∀ (hJ : 1 ≤ J) (hD : 1 ≤ D) {lam : Fin n → ℝ × ℝ → ℝ},
          (∀ i, ContDiff ℝ ∞ (lam i)) → (∀ i y, lam i y ∈ Icc (0 : ℝ) 1) →
          ∀ {a : ℝ}, a₀ ≤ a → ∀ {H : ℝ → UnitSphere → ℝ},
            (∀ t ≥ a, ∀ y : UnitSphere,
              HasDerivWithinAt (fun s ↦ H s y)
                (globalFirstHeatSource N Λ p lam hJ hD t (y : Space) +
                  (1 / (2 * J)) ^ 2 * sphereLaplacian (H t) y) (Ici a) t) →
            ∀ (i : Fin n) (P : InitialProfile a labels (lam i)) {y : UnitSphere},
              dist (y : Space) (p i : Space) ≤ 3 * D / J → ∀ (t : ℝ) (ht : a ≤ t),
                SlowProfile.kappaDerivation a (SlowProfile.kappa a ^ 2 * P.qIn ^ 2)
                    ⟨(t, frameProjection (p i) (J • (y : Space))), ht, mem_univ _⟩ 0 / 2 +
                  (sphereLaplacian (H t) y : ℂ) / (2 * (J : ℂ) ^ 2) -
                  2 * Complex.ofReal (derivWithin (fun s ↦ H s y) (Ici a) t) = 0 := by
  intro labels
  obtain ⟨a₀, ha₀, ha₀₁, hcore⟩ := exists_globalFirstHeatSource_eq_incident_square_coefficient hN hΛ
  refine ⟨a₀, ha₀, ha₀₁, ?_⟩
  intro J D r n p S hgeom hJ hD lam hlam hrange a ha H hH i P y hy t ht
  exact P.spherical_joint_coefficient_eq_zero
    ⟨(t, frameProjection (p i) (J • (y : Space))), ht, mem_univ _⟩
    (zero_lt_one.trans_le hJ) y (hcore hgeom hJ hD hlam hrange ha i P hy t ht) (hH t ht y)

/-- The adjusted first heat solution for the given packet geometry and trace
target satisfies the heat equation, both endpoint trace estimates, the
forward and time derivative bounds, and the order-two joint cancellation
on every packet core. All conclusions use the same adjusted solution. -/
theorem exists_globalFirstHeatSource_solution_with_joint_cancellation {N Λ : ℕ}
    (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ)
    (B W : ℕ → ℝ) (hB : ∀ m, 0 ≤ B m) (hW : ∀ L, 0 ≤ W L) :
    ∃ a₀ : ℝ, 0 ≤ a₀ ∧ a₀ < 1 ∧
      ∃ Ctrace : ℕ → ℝ, (∀ L, 0 ≤ Ctrace L) ∧
      ∃ Cforward : ℕ → ℕ → ℝ, (∀ L j, 0 ≤ Cforward L j) ∧
      ∃ Ctime : ℕ → ℕ → ℕ → ℝ, (∀ L k j, 0 ≤ Ctime L k j) ∧
      ∀ {ε J r : ℝ}, 0 < ε → ε ≤ 1 →
        let D := ε ^ (-1 / 256 : ℝ)
        let D₁ := ε ^ (-1 / 128 : ℝ)
        let a := 1 - ε ^ (1 / 8 : ℝ)
        120 * D ≤ D₁ → D₁ ≤ J → a₀ ≤ a →
        ∀ {n : ℕ}, 0 < n → ∀ {p : Fin n → UnitSphere} {S : Fin n → Finset UnitSphere},
          AngularPacketGeometry (D / J) r p S →
          ∀ (hJ : 1 ≤ J) (hD : 1 ≤ D) {lam : Fin n → ℝ × ℝ → ℝ} {F : Space → ℝ},
            (∀ i, ContDiff ℝ ∞ (lam i)) → (∀ i z, lam i z ∈ Icc 0 1) →
            (∀ i m z, ‖iteratedFDeriv ℝ m (lam i) z‖ ≤ B m) →
            ContDiff ℝ ∞ F →
            (∀ i, (∫ z in angularCell p i, F (z : Space) ∂sphereProb) = 0) →
            (∀ L (w : List (Fin 3 × Fin 3)), w.length ≤ L → ∀ y : UnitSphere,
              |scaledSphereWord J w (fun z => F (z : Space)) y| ≤ W L) →
            let f := globalFirstHeatSource N Λ p lam hJ hD
            (∀ (i : Fin n) (t : ℝ), a₀ ≤ t → ∀ (x : Space), dist x (p i : Space) ≤ 3 * D / J →
              ∀ phase : ℝ, f t x = (1 / 4) * deriv (fun u : ℝ => u ^ 2 * angularMean
                (fun θ => qIn N Λ (lam i) u (frameProjection (p i) (J • x)) θ phase ^ 2)) t) ∧
            ∃ Uₐ : Space → ℝ, ContDiff ℝ ∞ Uₐ ∧
              (∀ z : UnitSphere, Uₐ (z : Space) =
                angularHeatInverse (1 / (2 * J)) (D₁ ^ 2) a f a z) ∧
              let H := angularHeatAdjusted J D₁ a f F Uₐ
              (∃ G : ℝ × Space → ℝ, ContDiffOn ℝ ∞ G (Ici a ×ˢ (univ : Set Space)) ∧
                ∀ t ≥ a, ∀ y : UnitSphere, G (t, y) = H t y) ∧
              (∀ t ≥ a, ∀ y : UnitSphere,
                HasDerivWithinAt (fun s => H s y)
                  (f t (y : Space) + (1 / (2 * J)) ^ 2 * sphereLaplacian (H t) y) (Ici a) t) ∧
              (∀ t ≥ a, HasScaledSphereWordRotation J (H t)) ∧
              (∀ (w : List (Fin 3 × Fin 3)) (y : UnitSphere),
                ContDiffOn ℝ ∞ (fun t => scaledSphereWord J w (H t) y) (Ici a)) ∧
              (∀ L (w : List (Fin 3 × Fin 3)), w.length ≤ L → ∀ y : UnitSphere,
                let E := fun t => scaledSphereWord J w
                  (fun z => F (z : Space) - (J ^ 2)⁻¹ * sphereLaplacian (H t) z) y
                |E a| ≤ Ctrace L * ε ^ (1 / 256 : ℝ) ∧ |E 1| ≤ Ctrace L * ε ^ (1 / 256 : ℝ)) ∧
              (∀ L j (w : List (Fin 3 × Fin 3)), w.length ≤ L → ∀ t ≥ a, ∀ y : UnitSphere,
                |scaledSphereWord J w (H t) y| ≤
                  Cforward L j * (D₁ ^ 2) * ((1 + t / (D₁ ^ 2)) ^ j)⁻¹ ∧
                |scaledSphereWord J w (fun z => (J ^ 2)⁻¹ * sphereLaplacian (H t) z) y| ≤
                  Cforward L j * ((1 + t / (D₁ ^ 2)) ^ j)⁻¹) ∧
              (∀ L k j (w : List (Fin 3 × Fin 3)), w.length ≤ L → ∀ t ≥ a, ∀ y : UnitSphere,
                |iteratedDerivWithin (k + 1) (fun s => scaledSphereWord J w (H s) y) (Ici a) t| ≤
                  Ctime L k j * ((1 + t / (D₁ ^ 2)) ^ j)⁻¹) ∧
              (∀ (i : Fin n) (P : InitialProfile a
                (incidentLabels ((by decide : 0 < (56033280 : ℕ)).trans_le hN) hΛ) (lam i)) {y : UnitSphere},
                dist (y : Space) (p i : Space) ≤ 3 * D / J → ∀ (t : ℝ) (ht : a ≤ t),
                  SlowProfile.kappaDerivation a (SlowProfile.kappa a ^ 2 * P.qIn ^ 2)
                      ⟨(t, frameProjection (p i) (J • (y : Space))), ht, mem_univ _⟩ 0 / 2 +
                    (sphereLaplacian (H t) y : ℂ) / (2 * (J : ℂ) ^ 2) -
                    2 * Complex.ofReal (derivWithin (fun s ↦ H s y) (Ici a) t) = 0) := by
  obtain ⟨aHeat, haHeat, haHeat₁, Ctrace, hCtrace, Cforward, hCforward, Ctime, hCtime, hheat⟩ :=
    exists_globalFirstHeatSource_solution hN hΛ B W hB hW
  obtain ⟨aJoint, _, haJoint₁, hjoint⟩ :=
    exists_spherical_joint_coefficient_eq_zero_on_packet_cores hN hΛ
  refine ⟨max aHeat aJoint, haHeat.trans (le_max_left _ _), max_lt_iff.mpr ⟨haHeat₁, haJoint₁⟩,
    Ctrace, hCtrace, Cforward, hCforward, Ctime, hCtime, ?_⟩
  intro ε J r hε hε₁ D D₁ a hDD₁ hD₁J ha n hn p S hgeom hJ hD lam F hlam hrange hjet hF hmean
    hword f
  obtain ⟨hcore, Uₐ, hUₐ, hinit, hExt, hEq, hrot, hsmooth, htrace, hforward, htime⟩ :=
    hheat hε hε₁ hDD₁ hD₁J hn hgeom hJ hD hlam hrange hjet hF hmean hword
  refine ⟨fun i t ht ↦ hcore i t ((le_max_left _ _).trans ht), Uₐ, hUₐ, hinit,
    hExt, hEq, hrot, hsmooth, htrace, hforward, htime, ?_⟩
  intro i P y hy t ht
  exact hjoint hgeom hJ hD hlam hrange ((le_max_right _ _).trans ha) hEq i P hy t ht

end NLW
