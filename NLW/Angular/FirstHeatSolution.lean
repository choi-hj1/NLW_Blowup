module

public import NLW.Angular.GlobalFirstSource
public import NLW.Angular.HeatEstimates
public import NLW.Angular.ChartEnvelope

import NLW.Angular.EnvelopeWords
import Mathlib.Tactic.NormNum

/-! # The first spherical heat solution for a fixed packet geometry -/

public section

open Function MeasureTheory Metric Set
open scoped ContDiff

namespace NLW

/-- Common bounds for plane-envelope jets give a uniform source bound through
any prescribed time order and angular word length, including at the initial
time of the closed half-line. -/
theorem exists_globalFirstHeatSource_derivative_bounds {N Λ : ℕ}
    (hN : 1 ≤ N) (hΛ : 0 < Λ) (B : ℕ → ℝ) (hB : ∀ m, 0 ≤ B m) :
    ∃ A : ℕ → ℕ → ℕ → ℝ, (∀ L T j, 0 ≤ A L T j) ∧
      ∀ {J D r : ℝ} {n : ℕ} {p : Fin n → UnitSphere} {S : Fin n → Finset UnitSphere},
        AngularPacketGeometry (D / J) r p S → ∀ (hJ : 1 ≤ J) (hD : 1 ≤ D)
          {lam : Fin n → ℝ × ℝ → ℝ}, (∀ i, ContDiff ℝ ∞ (lam i)) →
          (∀ i m y, ‖iteratedFDeriv ℝ m (lam i) y‖ ≤ B m) →
          ∀ a ≥ 0, ∀ t ≥ a, ∀ (L T j : ℕ) (m : ℕ), m ≤ T →
            ∀ (w : List (Fin 3 × Fin 3)), w.length ≤ L → ∀ y : UnitSphere,
              |iteratedDerivWithin m (fun u => scaledSphereWord J w
                (fun z => globalFirstHeatSource N Λ p lam hJ hD u (z : Space)) y) (Ici a) t| ≤
                  A L T j * ((1 + t) ^ j)⁻¹ := by
  let M (L T : ℕ) := ∑ k ∈ Finset.range (L + T + 2), B k
  have hM (L T : ℕ) : 0 ≤ M L T := Finset.sum_nonneg fun k _ => hB k
  choose A hA hbound using fun L T j =>
    exists_bound_iteratedDerivWithin_scaledSphereWord_globalFirstHeatSource hN hΛ L T j (hM L T)
  refine ⟨A, hA, ?_⟩
  intro J D r n p S hgeom hJ hD lam hlam hjet a ha t ht L T j m hm w hw y
  refine hbound L T j hgeom hJ hD hlam (fun i k hk z => (hjet i k z).trans ?_)
    a ha t ht m hm w hw y
  exact Finset.single_le_sum (fun l _ => hB l) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

/-- For the given packet geometry, solve the first heat equation with its
actual global incident source and a smooth cell-balanced trace target. The
constants are uniform over the geometry, scales, and data with the indicated
common jet and word bounds. The source agrees with the incident mean
throughout each core for all times in the common slab. -/
theorem exists_globalFirstHeatSource_solution {N Λ : ℕ}
    (hN : 56033280 ≤ N) (hΛ : 4 ≤ Λ)
    (B P : ℕ → ℝ) (hB : ∀ m, 0 ≤ B m) (hP : ∀ L, 0 ≤ P L) :
    ∃ a₀ : ℝ, 0 ≤ a₀ ∧ a₀ < 1 ∧
      ∃ Ctrace : ℕ → ℝ, (∀ L, 0 ≤ Ctrace L) ∧
      ∃ Cforward : ℕ → ℕ → ℝ, (∀ L j, 0 ≤ Cforward L j) ∧
      ∃ Ctime : ℕ → ℕ → ℕ → ℝ, (∀ L k j, 0 ≤ Ctime L k j) ∧
      ∀ {ε J r : ℝ}, 0 < ε → ε ≤ 1 →
        let D := ε ^ (-1 / 256 : ℝ)
        let D₁ := ε ^ (-1 / 128 : ℝ)
        let a := 1 - ε ^ (1 / 8 : ℝ)
        120 * D ≤ D₁ → D₁ ≤ J →
        ∀ {n : ℕ}, 0 < n → ∀ {p : Fin n → UnitSphere} {S : Fin n → Finset UnitSphere},
          AngularPacketGeometry (D / J) r p S →
          ∀ (hJ : 1 ≤ J) (hD : 1 ≤ D) {lam : Fin n → ℝ × ℝ → ℝ} {F : Space → ℝ},
            (∀ i, ContDiff ℝ ∞ (lam i)) → (∀ i z, lam i z ∈ Icc 0 1) →
            (∀ i m z, ‖iteratedFDeriv ℝ m (lam i) z‖ ≤ B m) →
            ContDiff ℝ ∞ F →
            (∀ i, (∫ z in angularCell p i, F (z : Space) ∂sphereProb) = 0) →
            (∀ L (w : List (Fin 3 × Fin 3)), w.length ≤ L → ∀ y : UnitSphere,
              |scaledSphereWord J w (fun z => F (z : Space)) y| ≤ P L) →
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
                  Ctime L k j * ((1 + t / (D₁ ^ 2)) ^ j)⁻¹) := by
  have hN₁ : 1 ≤ N := (by decide : 1 ≤ 56033280).trans hN
  have hΛpos : 0 < Λ := (by decide : 0 < 4).trans_le hΛ
  obtain ⟨a₀, ha₀, ha₀₁, hcore⟩ := exists_globalFirstHeatSource_eq_incident_mean_common_slab hN hΛ
  obtain ⟨A, hA, hsource⟩ := exists_globalFirstHeatSource_derivative_bounds hN₁ hΛpos B hB
  obtain ⟨K, hK, V, hV, T, hT, hheat⟩ := exists_angularHeatAdjusted_heat_estimates
  let Mtrace L := max (P (L + 2)) (A (L + 4) 0 2)
  let Mforward L j := max (P L) (A (L + 2) 0 (j + 2))
  let Mtime L k j := max (P (L + 2 * k)) (A (L + 2 * (k + 1)) (k + 1) (j + 2))
  have hMtrace L : 0 ≤ Mtrace L := (hP _).trans (le_max_left _ _)
  have hMforward L j : 0 ≤ Mforward L j := (hP _).trans (le_max_left _ _)
  refine ⟨a₀, ha₀, ha₀₁, fun L => K * Mtrace L, fun L => mul_nonneg hK.le (hMtrace L),
    fun L j => V j * Mforward L j, fun L j => mul_nonneg (hV j) (hMforward L j),
    fun L k j => T k j * Mtime L k j,
    fun L k j => mul_nonneg (hT k j) ((hP _).trans (le_max_left _ _)), ?_⟩
  intro ε J r hε hε₁ D D₁ a hDD₁ hD₁J n hn p S hgeom hJ hD lam F hlam hrange hjet hF hmean hword f
  obtain ⟨_, _, ha, _, _⟩ := trace_scales_bounds hε hε₁
  have hf : ContDiff ℝ ∞ (uncurry f) := contDiff_globalFirstHeatSource hlam hJ hD
  have hs := hsource hgeom hJ hD hlam hjet a ha
  have hbound (L j : ℕ) (t : ℝ) (ht : a ≤ t)
      (w : List (Fin 3 × Fin 3)) (hw : w.length ≤ L) (y : UnitSphere) :
      |scaledSphereWord J w (fun z => f t (z : Space)) y| ≤ A L 0 j * ((1 + t) ^ j)⁻¹ := by
    simpa only [iteratedDerivWithin_zero] using hs t ht L 0 j 0 le_rfl w hw y
  have hdec : HasScaledSphereSourceDecay J a 1 f := by
    intro w j
    exact ⟨A w.length 0 j, hA _ _ _, fun t ht y => by
      simpa only [div_one] using hbound w.length j t ht w le_rfl y⟩
  obtain ⟨Uₐ, hUₐ, hinit, _, hExt, hEq, hrot, hsmooth, htrace, hforward, htime⟩ :=
    hheat hε hε₁ hDD₁ hD₁J hn hgeom hf hF hdec hmean
  refine ⟨hcore hgeom hJ hD hlam hrange, Uₐ, hUₐ, hinit, hExt, hEq, hrot, hsmooth, ?_, ?_, ?_⟩
  · intro L w hw y
    exact htrace w (hMtrace L)
      (fun v hv z => (hword (L + 2) v (hv.trans (Nat.add_le_add_right hw 2)) z).trans
        (le_max_left _ _))
      (fun v hv t ht z =>
        (hbound (L + 4) 2 t ht v (hv.trans (Nat.add_le_add_right hw 4)) z).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (inv_nonneg.mpr (sq_nonneg _)))) y
  · intro L j w hw t ht y
    obtain ⟨hvalue, hlap, _⟩ := hforward j w (hMforward L j)
      (fun z => (hword L w hw z).trans (le_max_left _ _))
      (fun v hv s hs' z =>
        (hbound (L + 2) (j + 2) s hs' v (hv.trans (Nat.add_le_add_right hw 2)) z).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (inv_nonneg.mpr (pow_nonneg (add_nonneg zero_le_one (ha.trans hs')) _)))) t ht y
    refine ⟨?_, hlap⟩
    change _ ≤ (V j * Mforward L j) * (D₁ ^ 2) * ((1 + t / (D₁ ^ 2)) ^ j)⁻¹
    rw [mul_right_comm (V j) (Mforward L j) (D₁ ^ 2)]
    exact hvalue
  · intro L k j w hw t ht y
    exact htime k j w
      (fun v hv z => (hword (L + 2 * k) v (hv.trans (Nat.add_le_add_right hw _)) z).trans
        (le_max_left _ _))
      (fun m hm v hv s hs' z =>
        (hs s hs' (L + 2 * (k + 1)) (k + 1) (j + 2) m hm v
          (hv.trans (Nat.add_le_add_right hw _)) z).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _)
            (inv_nonneg.mpr (pow_nonneg (add_nonneg zero_le_one (ha.trans hs')) _)))) t ht y

/-- The smallness condition that puts the entire forward heat interval in
the common slab. -/
theorem le_first_heat_initial_time_of_le_pow {a₀ ε : ℝ} (ha₀ : a₀ < 1) (hε : 0 ≤ ε)
    (hsmall : ε ≤ (1 - a₀) ^ 8) :
    a₀ ≤ 1 - ε ^ (1 / 8 : ℝ) := by
  have hbase : 0 ≤ 1 - a₀ := sub_nonneg.mpr ha₀.le
  have hexp : ((8 : ℝ) * (1 / 8)) = 1 := by norm_num
  have hroot : ((1 - a₀) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) = 1 - a₀ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hbase, Nat.cast_ofNat, hexp, Real.rpow_one]
  apply le_sub_comm.mp
  exact (Real.rpow_le_rpow hε hsmall (by norm_num)).trans_eq hroot

/-- Physical packet data on a given geometry produce the plane envelopes and
the cell-balanced unit-sphere target used by the first heat solution.
Bounds for a physical correction multiplied by a scalar at least one
suffice for the word bounds on the unit-sphere target. -/
theorem exists_frameChartEnvelope_first_heat_data (B : ℕ → ℝ) (hB : ∀ m, 0 ≤ B m) :
    ∃ Bplane P : ℕ → ℝ, (∀ m, 0 ≤ Bplane m) ∧ (∀ L, 0 ≤ P L) ∧
      ∀ {J D d c : ℝ}, 1 ≤ J → 1 ≤ d → d ≤ D → 120 * D ≤ J → 1 ≤ c →
      ∀ {n : ℕ} {p : Fin n → UnitSphere} {S : Fin n → Finset UnitSphere},
        AngularPacketGeometry (D / J) (d / J) p S →
        ∀ (hJpos : 0 < J) {lam F : Space → ℝ}, ContDiff ℝ ∞ lam → ContDiff ℝ ∞ F →
          (∀ x, lam x ∈ Icc 0 1) →
          (∀ x, (∀ i, ∀ q ∈ S i, d / 10 ≤ dist x (J • (q : Space))) → lam x = 0) →
          (∀ i, (∫ x : PhysicalSphere J in angularCell (fun j => sphereDilation hJpos (p j)) i,
            F (x : Space) ∂physicalSphereProb hJpos) = 0) →
          (∀ (m : ℕ) (x : Space), ‖iteratedFDeriv ℝ m lam x‖ ≤ B m * (d⁻¹) ^ m ∧
            ‖iteratedFDeriv ℝ m (fun y => c * F y) x‖ ≤ B m * (d⁻¹) ^ m) →
          let lamPlane := fun i => frameChartEnvelope (p i) J D lam
          let Funit := fun z : Space => F (J • z)
          (∀ i, ContDiff ℝ ∞ (lamPlane i)) ∧
          (∀ i y, lamPlane i y ∈ Icc 0 1) ∧
          (∀ i m y, ‖iteratedFDeriv ℝ m (lamPlane i) y‖ ≤ Bplane m) ∧
          ContDiff ℝ ∞ Funit ∧
          (∀ i, (∫ z in angularCell p i, Funit (z : Space) ∂sphereProb) = 0) ∧
          (∀ L (w : List (Fin 3 × Fin 3)), w.length ≤ L → ∀ y : UnitSphere,
            |scaledSphereWord J w (fun z => Funit (z : Space)) y| ≤ P L) := by
  obtain ⟨Bplane, hBplane, hplane⟩ := exists_frameChartEnvelope_jet_bounds B hB
  choose P hP hword using fun L => exists_bound_scaledSphereWord_of_iteratedFDeriv_const_mul B L
  refine ⟨Bplane, P, hBplane, hP, ?_⟩
  intro J D d c hJ hd hdD hDJ hc n p S hgeom hJpos lam F hlam hF hrange hfar hmean hjet
    lamPlane Funit
  have hdpos := zero_lt_one.trans_le hd
  have hDpos := hdpos.trans_le hdD
  have hFunit : ContDiff ℝ ∞ Funit := hF.comp (contDiff_id.const_smul J)
  refine ⟨fun i => hgeom.contDiff_frameChartEnvelope (i := i) hDpos hdD hDJ hlam hfar,
    fun i => frameChartEnvelope_mem_Icc (p i) J D hrange,
    ?_, hFunit, ?_, ?_⟩
  · intro i m y
    refine (hplane hdpos hdD hDJ hgeom hlam hfar (fun k z => (hjet k z).1) i m y).trans ?_
    exact mul_le_of_le_one_right (hBplane m)
      (pow_le_one₀ (inv_nonneg.mpr hdpos.le) ((inv_le_one₀ hdpos).mpr hd))
  · intro i
    rw [← setIntegral_physicalSphereProb_angularCell hJpos p i hF.continuous]
    exact hmean i
  · intro L
    refine hword L hJ hd hc hFunit (fun m _ y => ?_)
    have hscaledF : ContDiff ℝ ∞ (fun z => c * F z) := contDiff_const.mul hF
    change ‖iteratedFDeriv ℝ m (fun z => (fun x => c * F x) (J • z)) (y : Space)‖ ≤ _
    rw [iteratedFDeriv_comp_const_smul J (hscaledF.of_le (by simp)), norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (pow_nonneg hJpos.le _)]
    calc
      _ ≤ J ^ m * (B m * (d⁻¹) ^ m) :=
        mul_le_mul_of_nonneg_left (hjet m (J • (y : Space))).2 (pow_nonneg hJpos.le _)
      _ = _ := by rw [inv_div, div_eq_mul_inv, mul_pow, mul_left_comm]

end NLW
