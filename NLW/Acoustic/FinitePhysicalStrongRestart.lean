module

public import NLW.Acoustic.FinitePhysicalStrongEvolution
import all NLW.Acoustic.FiniteNonlinearTopOrder
import all NLW.Acoustic.FiniteNonlinearGalerkin
import all NLW.Acoustic.ShiftedTorusContinuation

public section

namespace NLW

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff InnerProductSpace Matrix NNReal Topology

local notation "X" => OuterTorus × UnitSphere
local notation "H" => L2Array (Fin 6) outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter

theorem exists_finiteAcousticNonlinearLocalRestart_strong
    (m : ℕ) (hm : 10 ≤ m) (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ : ℝ) {J : ℝ} (Ω : ℝ × ℝ) (hJ : 4 ≤ J) (B : ℝ → C(X, FiniteAcousticBackground))
    (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (y : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), y) = F (t, (θ, y)))
    (a : ℝ) (g : C(X, Fin 6 → ℝ)) {Q : ℝ}
    (hg : FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 g) Q)
    (hD : ∀ x, (B a x, g x) ∈ finiteAcousticPointDomain mode ε α ℓ γ)
    {c : ℝ} (hc : 0 < c)
    (hM : ∀ x (z : Fin 6 → ℝ), c * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ (B a x, g x)).1 *ᵥ z)) :
    ∃ T > (0 : ℝ), ∃ R > (0 : ℝ),
      ∃ (G : List Letter → ℝ → C(X, Fin 6 → ℝ)) (V : ℝ → C(X, Fin 6 → ℝ)) (M : ℝ≥0),
        FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a (a + T) (c / 4) (m - 5) g G V ∧
        LipschitzOnWith M (G []) (Icc a (a + T)) ∧
        (∀ t ∈ Icc a (a + T), FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 (G [] t)) R) ∧
        ∃ y : ℝ → List Letter → H,
          (∀ t ∈ Icc a (a + T), ∀ w, w.length ≤ m →
            HasShiftedAcousticTangentialWord J w (shiftedAcousticArrayToL2 (G [] t)) (y t w)) ∧
          ∀ w, w.length ≤ m →
            ContinuousWithinAt (fun t => y t w) (Icc a (a + T)) a := by
  classical
  obtain ⟨d, hd, _⟩ := hg
  obtain ⟨hBt, hBc, hBd⟩ := finiteAcousticBackground_regular_of_ambient J B F hF hB
  let g₀ := shiftedAcousticArrayToL2 g
  have htrace := tendsto_shiftedAcousticArrayLift_trace (fun _ z => norm_shiftedAcousticTrialArrayLift_le hJ z)
    g d (fun w hw => hd w (hw.trans (by omega : 4 ≤ m)))
  obtain ⟨N₀, K₀, hK₀, hK₀U, hinit, hM₀⟩ :=
    exists_finiteAcousticInitialPointMargin_of_tendsto mode hε α ℓ δ γ B a g₀ g htrace hD hc hM
  have htame := finiteAcousticSpatialTame_of_continuous_background_words N₀ m hm mode hε α ℓ δ γ
    Ω hJ B a (half_pos (half_pos hc)) (fun w _ => hBc w) (fun t w j x _ => hBd t w j x 0)
  obtain ⟨T, hT, R, hR, _, _, M, L, hu⟩ :=
    exists_uniform_finiteAcousticNonlinear_of_tame_bounds N₀ m mode hε α ℓ δ γ J Ω hBt
      (half_pos hc) g₀ d hd hK₀ hK₀U hinit hM₀ htame
  rw [show c / 2 / 2 = c / 4 by ring] at htame
  let N (n : ℕ) := n + N₀
  have hN (n : ℕ) : N₀ ≤ N n := Nat.le_add_left _ _
  have hdeg : StrictMono N := fun _ _ h => Nat.add_lt_add_right h N₀
  choose u hu₀ huLip huWord hsol using fun n => hu (N n) (hN n)
  obtain ⟨S, hS, hST, K, hK, hKU, hPoint, hMass⟩ :=
    exists_finiteAcousticNonlinear_common_point_range mode hε α ℓ δ γ hBt.continuous hT
      (half_pos hc) u huLip hK₀ hK₀U (fun n x => by rw [hu₀ n]; exact hinit _ (hN n) x) hM₀
  let I := Icc a (a + S)
  have hI : I ⊆ Icc a (a + T) := fun _ ht => ⟨ht.1, ht.2.trans (add_le_add_right hST a)⟩
  have hL (n : ℕ) : LipschitzOnWith L (fun t => (u n t : H)) I := by
    simpa only [graphTangentialWord, ContinuousLinearMap.id_apply] using
      (huWord n [] (Nat.zero_le (m - 1))).mono hI
  have hc' : 0 < c / 4 := by positivity
  rw [show c / 2 / 2 = c / 4 by ring] at hMass
  obtain ⟨G, V, he, hLip, htop, hy⟩ :=
    exists_finiteAcousticLocalEvolution_strong_of_uniform_trials m hm mode hε α ℓ δ γ Ω hJ
      hBt hS hc' hR.le hdeg g u hu₀ hL (fun n => (huLip n).mono hI)
      (fun n t ht => (hsol n t (hI ht)).2.2.2.1.le)
      (fun n t ht => (hsol n t (hI ht)).2.1) (fun n t ht => (hsol n t (hI ht)).2.2.2.2.2)
      hK hKU hPoint hMass N₀ hN htame (fun n t ht => (hsol n t (hI ht)).1)
  exact ⟨S, hS, R, hR, G, V, M, he, hLip, htop, hy⟩

end NLW
