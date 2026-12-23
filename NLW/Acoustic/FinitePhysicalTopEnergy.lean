module

public import NLW.Acoustic.FinitePhysicalCapCoercivity
import all NLW.Acoustic.FinitePhysicalCapCoercivity
import NLW.Acoustic.FinitePhysicalStrongGalerkin
import all NLW.Acoustic.FiniteNonlinearTopOrder
import all NLW.Acoustic.FiniteNonlinearGalerkin
import all NLW.Acoustic.ShiftedTorusContinuation

/-! # Short-horizon top word energy for finite physical evolutions

We retain the affine energy estimate from the local Galerkin construction,
then transfer it to every evolution with the same initial data by uniqueness.
The resulting slope suffices to close the energy cap on a horizon within
that construction's lifespan. It is not an estimate depending only on the
compact state range and the low-order word threshold. -/

public section

namespace NLW

open Filter Set
open scoped BigOperators ContDiff Matrix NNReal Topology

local notation "X" => OuterTorus × UnitSphere
local notation "Vec" => Fin 6 → ℝ
local notation "H" => L2Array (Fin 6) outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter

/-- Appendix B.2: the Galerkin word-energy slope estimate passes to a local solution in the actual
mass. -/
theorem exists_finiteAcousticLocalEvolution_topEnergy_growth
    (m : ℕ) (hm : 10 ≤ m) (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ : ℝ) {J : ℝ} (Ω : ℝ × ℝ) (hJ : 4 ≤ J)
    (B : ℝ → C(X, FiniteAcousticBackground))
    (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (z : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), z) = F (t, (θ, z)))
    (a : ℝ) (g : C(X, Vec)) {Q : ℝ}
    (hg : FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 g) Q)
    (hD : ∀ x, (B a x, g x) ∈ finiteAcousticPointDomain mode ε α ℓ γ)
    {c : ℝ} (hc : 0 < c)
    (hM : ∀ x (z : Vec), c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ
      (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ (B a x, g x)).1 *ᵥ z)) :
    ∃ T > (0 : ℝ), ∃ C : ℝ, 0 ≤ C ∧
      ∃ (G : List Letter → ℝ → C(X, Vec)) (V : ℝ → C(X, Vec)),
        FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a (a + T) (c / 4) (m - 5) g G V ∧
        ∃ y : ℝ → List Letter → H,
          (∀ t ∈ Icc a (a + T), ∀ w, w.length ≤ m →
            HasShiftedAcousticTangentialWord J w (shiftedAcousticArrayToL2 (G [] t)) (y t w)) ∧
          ∀ t ∈ Icc a (a + T),
            finiteAcousticTopEnergy mode hε α ℓ δ γ ((B t).prodMk (G [] t)) m (y t) ≤
              finiteAcousticTopEnergy mode hε α ℓ δ γ ((B a).prodMk g) m (y a) + C * (t - a) := by
  obtain ⟨d, hd, _⟩ := hg
  obtain ⟨hBt, hBc, hBd⟩ := finiteAcousticBackground_regular_of_ambient J B F hF hB
  let g₀ := shiftedAcousticArrayToL2 g
  have htrace := tendsto_shiftedAcousticArrayLift_trace (fun _ z => norm_shiftedAcousticTrialArrayLift_le hJ z)
    g d (fun w hw => hd w (hw.trans (by omega : 4 ≤ m)))
  obtain ⟨N₀, K₀, hK₀, hK₀U, hinit, hM₀⟩ :=
    exists_finiteAcousticInitialPointMargin_of_tendsto mode hε α ℓ δ γ B a g₀ g htrace hD hc hM
  have htame := finiteAcousticSpatialTame_of_continuous_background_words N₀ m hm mode hε α ℓ δ γ
    Ω hJ B a (half_pos (half_pos hc)) (fun w _ => hBc w) (fun t w j x _ => hBd t w j x 0)
  obtain ⟨T, hT, R, hR, _, _, _, L, hu⟩ :=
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
  have hword n t (ht : t ∈ I) := (hsol n t (hI ht)).2.2.2.1.le
  have hderiv n t (ht : t ∈ I) := (hsol n t (hI ht)).2.1
  obtain ⟨G, V, he, _, ⟨φ, hφ, hφG⟩, _⟩ :=
    exists_finiteAcousticLocalEvolution_with_subsequence m hm mode hε α ℓ δ γ Ω hJ
      hBt hS hc' hR.le hdeg g u hu₀ hL (fun n => (huLip n).mono hI)
      hword hderiv (fun n t ht => (hsol n t (hI ht)).2.2.2.2.2) hK hKU hPoint hMass
  obtain ⟨hconv, _, y, hy⟩ := exists_finiteAcoustic_limit_words
    (fun n => u (φ n)) (G []) hφG (fun n t ht => hword (φ n) t ht)
  obtain ⟨C, hC⟩ := exists_finiteAcoustic_energy_growth N₀ m mode hε α ℓ δ γ J Ω B a
    (c / 4) htame hBt R S hR.le (hdeg.tendsto_atTop.comp hφ.tendsto_atTop)
    (fun n => hN (φ n)) (fun n => u (φ n)) (G []) hφG hK hKU
    (fun n t ht => hPoint (φ n) t ht) hMass hc'
    (fun n t ht => (hsol (φ n) t (hI ht)).1) (fun n t ht => hword (φ n) t ht)
    (fun n t ht => hderiv (φ n) t ht) g he.1 (fun n => hu₀ (φ n)) hconv y hy
  refine ⟨S, hS, max C 0, le_max_right _ _, G, V, he, y, hy, fun t ht => ?_⟩
  have hb := hC t ht
  change finiteAcousticTopEnergy mode hε α ℓ δ γ ((B t).prodMk (G [] t)) m (y t) ≤
    finiteAcousticTopEnergy mode hε α ℓ δ γ ((B a).prodMk (G [] a)) m (y a) + C * (t - a) at hb
  rw [he.1] at hb
  exact hb.trans (add_le_add_right (mul_le_mul_of_nonneg_right (le_max_left C 0)
    (sub_nonneg.mpr ht.1)) _)

/-- Appendix B.2: uniqueness transfers short-time affine energy growth to any actual evolution from
the same data, without requiring the competing evolution to come with Galerkin approximants. -/
theorem exists_finiteAcoustic_topEnergy_growth
    (m : ℕ) (hm : 10 ≤ m) (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ : ℝ) {J : ℝ} (Ω : ℝ × ℝ) (hJ : 4 ≤ J)
    (B : ℝ → C(X, FiniteAcousticBackground))
    (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (z : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), z) = F (t, (θ, z)))
    (a : ℝ) (g : C(X, Vec)) {Q : ℝ}
    (hg : FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 g) Q)
    (d₀ : List Letter → H) (hd₀ : ∀ w : List Letter, w.length ≤ m →
      HasShiftedAcousticTangentialWord J w (shiftedAcousticArrayToL2 g) (d₀ w))
    (hD : ∀ x, (B a x, g x) ∈ finiteAcousticPointDomain mode ε α ℓ γ)
    {c : ℝ} (hc : 0 < c)
    (hM : ∀ x (z : Vec), c * (∑ i, z i ^ 2) ≤ z ⬝ᵥ
      (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ (B a x, g x)).1 *ᵥ z)) :
    ∃ T > (0 : ℝ), ∃ C : ℝ, 0 ≤ C ∧
      ∀ {b : ℝ}, a < b →
        ∀ {G : List Letter → ℝ → C(X, Vec)} {V : ℝ → C(X, Vec)},
          FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b (c / 4) (m - 5) g G V →
          ∀ r ∈ Icc a (min b (a + T)), ∀ d : List Letter → H,
            (∀ w : List Letter, w.length ≤ m →
              HasShiftedAcousticTangentialWord J w (shiftedAcousticArrayToL2 (G [] r)) (d w)) →
            finiteAcousticTopEnergy mode hε α ℓ δ γ ((B r).prodMk (G [] r)) m d ≤
              finiteAcousticTopEnergy mode hε α ℓ δ γ ((B a).prodMk g) m d₀ + C * (r - a) := by
  obtain ⟨T, hT, C, hC, G₀, V₀, h₀, y, hy, hgrowth⟩ :=
    exists_finiteAcousticLocalEvolution_topEnergy_growth m hm mode hε α ℓ δ γ Ω hJ
      B F hF hB a g hg hD hc hM
  have haT : a < a + T := lt_add_of_pos_right _ hT
  have ha : a ∈ Icc a (a + T) := ⟨le_rfl, haT.le⟩
  have hk : 1 ≤ m - 5 := by omega
  have hc4 : 0 < c / 4 := by positivity
  refine ⟨T, hT, C, hC, ?_⟩
  intro b hab G V h r hr d hd
  have he := (FiniteAcousticLocalEvolution.agree_initial mode hε α ℓ δ γ J Ω
    (lt_min hab haT) hc4 hk F hF hB h h₀).1 [] (Nat.zero_le _) hr
  have hr' : r ∈ Icc a (a + T) := ⟨hr.1, hr.2.trans (min_le_right _ _)⟩
  have hd' : ∀ w ∈ graphWordsThrough Letter m, d w = y r w := by
    intro w hw
    have hw' := mem_graphWordsThrough.mp hw
    have hword := hd w hw'
    rw [he] at hword
    exact hword.unique (hy r hr' w hw')
  have hd₀' : ∀ w ∈ graphWordsThrough Letter m, y a w = d₀ w := by
    intro w hw
    have hw' := mem_graphWordsThrough.mp hw
    have hword := hy a ha w hw'
    rw [h₀.1] at hword
    exact hword.unique (hd₀ w hw')
  rw [he]
  have h1 : finiteAcousticTopEnergy mode hε α ℓ δ γ ((B r).prodMk (G₀ [] r)) m d =
      finiteAcousticTopEnergy mode hε α ℓ δ γ ((B r).prodMk (G₀ [] r)) m (y r) := by
    unfold finiteAcousticTopEnergy
    exact Finset.sum_congr rfl fun w hw => by rw [hd' w hw]
  have h2 : finiteAcousticTopEnergy mode hε α ℓ δ γ ((B a).prodMk g) m (y a) =
      finiteAcousticTopEnergy mode hε α ℓ δ γ ((B a).prodMk g) m d₀ := by
    unfold finiteAcousticTopEnergy
    exact Finset.sum_congr rfl fun w hw => by rw [hd₀' w hw]
  rw [h1, ← h2]
  exact hgrowth r hr'

/-- Lemma B.4(ii), continuation of the solution on a short horizon. A strict initial energy margin
allows the choice of horizon from the Galerkin slope and the velocity bound. The slope here is
controlled using the local construction's full word bound, not just by the low-word threshold. -/
theorem exists_finiteAcousticNonlinearEvolution_short_horizon
    (m n : ℕ) (hn : 1 ≤ n) (hnm : n + 9 ≤ m)
    (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ : ℝ) {J : ℝ} (Ω : ℝ × ℝ) (hJ : 4 ≤ J)
    (B : ℝ → C(X, FiniteAcousticBackground))
    (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (z : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), z) = F (t, (θ, z)))
    {c : ℝ} (hc : 0 < c) {K : Set FiniteAcousticPoint} (hK : IsCompact K)
    (hKU : K ⊆ finiteAcousticPointDomain mode ε α ℓ γ)
    (hMass : ∀ p ∈ K, ∀ z : Vec, c * (∑ i, z i ^ 2) ≤
      z ⬝ᵥ (Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).1 *ᵥ z))
    {a D₀ η E Q L : ℝ} (haD₀ : a < D₀) (hη : 0 < η) (g : C(X, Vec))
    (hg : FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 g) Q)
    (hQL : (536 * √(4 * Real.pi * J ^ 2)) * Q < L)
    (hEL : (536 * √(4 * Real.pi * J ^ 2)) * √(E / (c / 4)) < L)
    (hTube : ∀ r ∈ Icc a D₀, ∀ (x : X) (y : Vec), ‖y - g x‖ < η → (B r x, y) ∈ K)
    (d₀ : List Letter → H) (hd₀ : ∀ w : List Letter, w.length ≤ m →
      HasShiftedAcousticTangentialWord J w (shiftedAcousticArrayToL2 g) (d₀ w))
    (hGap : finiteAcousticTopEnergy mode hε α ℓ δ γ ((B a).prodMk g) m d₀ < E) :
    ∃ D ∈ Ioc a D₀, ∃ (G : List Letter → ℝ → C(X, Vec)) (V : ℝ → C(X, Vec)),
      FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a D c (m - 5) g G V ∧
      ∀ r ∈ Icc a D,
        FiniteAcousticWordBound J m (shiftedAcousticArrayToL2 (G [] r)) (√(E / (c / 4))) ∧
        ∀ x : X, (B r x, G [] r x) ∈ K := by
  have hStart (x : X) : (B a x, g x) ∈ K :=
    hTube a ⟨le_rfl, haD₀.le⟩ x (g x) (by simpa using hη)
  obtain ⟨T, hT, C, hC, hgrowth⟩ := exists_finiteAcoustic_topEnergy_growth m (by omega)
    mode hε α ℓ δ γ Ω hJ B F hF hB a g hg d₀ hd₀ (fun x => hKU (hStart x)) hc
    (fun x => hMass _ (hStart x))
  obtain ⟨M, hM, hH⟩ := exists_finiteAcousticNonlinearEvolution_of_topEnergy m n hn hnm
    mode hε α ℓ δ γ Ω hJ hc hK hKU hMass L
  let E₀ := finiteAcousticTopEnergy mode hε α ℓ δ γ ((B a).prodMk g) m d₀
  have hsmall : ∀ᶠ s : ℝ in 𝓝 0, M * s < η ∧ E₀ + C * s < E := by
    apply Filter.Eventually.and
    · exact (by fun_prop : Continuous (fun s : ℝ => M * s)).continuousAt.eventually_lt
        continuousAt_const (by simpa using hη)
    · exact (by fun_prop : Continuous (fun s : ℝ => E₀ + C * s)).continuousAt.eventually_lt
        continuousAt_const (by simpa using hGap)
  obtain ⟨δ, hδ, hδsmall⟩ := Metric.eventually_nhds_iff_ball.mp hsmall
  let τ := min (min T (D₀ - a)) (δ / 2)
  have hτ : 0 < τ := lt_min (lt_min hT (sub_pos.mpr haD₀)) (half_pos hδ)
  have hτT : τ ≤ T := (min_le_left _ _).trans (min_le_left _ _)
  have hτD : τ ≤ D₀ - a := (min_le_left _ _).trans (min_le_right _ _)
  have hτsmall : M * τ < η ∧ E₀ + C * τ < E := by
    apply hδsmall
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hτ]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ)
  let D := a + τ
  have haD : a < D := lt_add_of_pos_right _ hτ
  have hDD₀ : D ≤ D₀ := (le_sub_iff_add_le'.mp hτD)
  refine ⟨D, ⟨haD, hDD₀⟩, hH B F hF hB a D η E Q g haD ?_ hg hQL hEL ?_ ?_⟩
  · simpa only [D, add_sub_cancel_left] using hτsmall.1
  · exact fun r hr => hTube r ⟨hr.1, hr.2.trans hDD₀⟩
  · intro t hat htD G V he r hr _ _ d hd
    have hrT : r ≤ a + T := hr.2.trans (htD.trans (add_le_add_right hτT a))
    have hb := hgrowth hat he r ⟨hr.1, le_min hr.2 hrT⟩ d hd
    have htime : r - a ≤ τ := by
      have hrt := hr.2.trans htD
      change r ≤ a + τ at hrt
      linarith
    exact hb.trans ((add_le_add_right (mul_le_mul_of_nonneg_left htime hC) E₀).trans hτsmall.2.le)

end NLW
