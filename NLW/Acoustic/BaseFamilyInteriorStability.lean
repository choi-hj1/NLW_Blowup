module

public import NLW.Acoustic.BaseFamilyInteriorDamping
import all NLW.Acoustic.FiniteNonlinearGalerkin
import all NLW.Acoustic.FiniteNonlinearCompactness
import all NLW.Acoustic.FiniteNonlinearUniqueness
import all NLW.Acoustic.FinitePhysicalStability
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Uniform `L²` stability in the damping

Corollary 6.4, the limit `δ → 0`. Let `G δ`, `0 ≤ δ ≤ cap`, be outer evolutions on one slab `[a, b]`
with one smooth background and one lower bound `c > 0` of the mass. Assume that the pairs of
background and value stay in a compact subset `Q` of the admissible domain, and that the velocities
and the first tangential words are bounded by `M` in the supremum norm. Then the differences `G δ -
G 0` satisfy a Gronwall estimate with constants independent of `δ` and a source error linear in `δ`.
The assumptions on `Q` and `M` are hypotheses for the whole family; they are not derived here.
-/

public section

open Filter MeasureTheory Set
open scoped ContDiff Matrix NNReal Topology

namespace NLW

local notation "X" => OuterTorus × UnitSphere
local notation "H" => L2Array (Fin 6) outerTransverseMeasure
local notation "Letter" => ShiftedAcousticTangentialLetter
local notation "Vec" => Fin 6 → ℝ
local notation "lift" => shiftedAcousticArrayToL2
local notation "act" => acousticContinuousMatrixAction
local notation "flow" => finiteAcousticTangentialFlow

private noncomputable def lowerPart (mode : FiniteGraphNormalization) (ε α ℓ δ γ : ℝ)
    (p : FiniteAcousticPoint) : Vec :=
  Matrix.of (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).2.2.1 *ᵥ p.2 +
    (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).2.2.2

private theorem lowerPart_damping (mode : FiniteGraphNormalization) {ε α ℓ γ : ℝ} (δ : ℝ)
    {p : FiniteAcousticPoint} (hp : p ∈ finiteAcousticPointDomain mode ε α ℓ γ) :
    lowerPart mode ε α ℓ δ γ p - lowerPart mode ε α ℓ 0 γ p =
      δ • (lowerPart mode ε α ℓ 1 γ p - lowerPart mode ε α ℓ 0 γ p) := by
  obtain ⟨-, -, hM, hF⟩ := finiteAcousticPointCoefficients_damping mode δ hp
  dsimp only at hM hF
  funext i
  have hMi (j : Fin 6) := congrFun (congrFun hM i) j
  have hFi := congrFun hF i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hMi hFi
  simp only [lowerPart, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct, Matrix.of_apply, hMi, hFi, Fin.sum_univ_six]
  ring

private theorem lowerPart_continuousOn (mode : FiniteGraphNormalization) {ε : ℝ} (hε : ε ≠ 0)
    (α ℓ δ γ : ℝ) :
    ContinuousOn (lowerPart mode ε α ℓ δ γ) (finiteAcousticPointDomain mode ε α ℓ γ) := by
  have hC := (contDiffOn_finiteAcousticPointCoefficients mode hε α ℓ δ γ).continuousOn
  have hM := hC.snd.snd.fst
  have hF := hC.snd.snd.snd
  apply continuousOn_pi.mpr
  intro i
  apply ContinuousOn.add
  · change ContinuousOn (fun p : FiniteAcousticPoint ↦
      ∑ j, (finiteAcousticPointCoefficients mode ε α ℓ δ γ p).2.2.1 i j * p.2 j) _
    exact continuousOn_finsetSum _ fun j _ ↦
      (continuousOn_pi.mp (continuousOn_pi.mp hM i) j).mul
        ((continuous_apply j).comp continuous_snd).continuousOn
  · exact continuousOn_pi.mp hF i

/-- Corollary 6.4, the limit `δ → 0`: `L²` stability of a damping family, uniform in the damping `0
≤ δ ≤ cap` and in the time. The parameters `ε ≠ 0`, `α`, `ℓ`, `γ`, `J`, `Ω`, the slab `[a, b]`, the
smooth background, the lower bound `c` of the mass, the family of evolutions, its compact range `Q`
and the common bound `M` of the velocities and first tangential words are fixed first. The constants
`K`, `C₀`, `C` may depend on all of them, but not on `δ` or on the time. -/
theorem exists_finiteAcoustic_damping_l2_stability
    {mode : FiniteGraphNormalization} {ε : ℝ} (hε : ε ≠ 0)
    {α ℓ γ J a b c cap : ℝ} {Ω : ℝ × ℝ} {k : ℕ} (hk : 1 ≤ k) (hab : a ≤ b) (hc : 0 < c)
    (hcap : 0 ≤ cap) {B : ℝ → C(X, FiniteAcousticBackground)}
    (F : ℝ × ((ℝ × ℝ) × Space) → FiniteAcousticBackground) (hF : ContDiff ℝ ∞ F)
    (hB : ∀ (t : ℝ) (θ : ℝ × ℝ) (z : UnitSphere),
      B t (((θ.1 : UnitAddCircle), (θ.2 : UnitAddCircle)), z) = F (t, (θ, z)))
    {g : ℝ → C(X, Vec)} {G : ℝ → List Letter → ℝ → C(X, Vec)} {V : ℝ → ℝ → C(X, Vec)}
    (hev : ∀ δ ∈ Icc 0 cap,
      FiniteAcousticLocalEvolution mode hε α ℓ δ γ J Ω B a b c k (g δ) (G δ) (V δ))
    {Q : Set FiniteAcousticPoint} (hQ : IsCompact Q)
    (hQd : Q ⊆ finiteAcousticPointDomain mode ε α ℓ γ)
    (hmem : ∀ δ ∈ Icc 0 cap, ∀ t ∈ Icc a b, ∀ x, (B t x, G δ [] t x) ∈ Q)
    {M : ℝ} (hV : ∀ δ ∈ Icc 0 cap, ∀ t ∈ Icc a b, ‖V δ t‖ ≤ M)
    (hW : ∀ δ ∈ Icc 0 cap, ∀ t ∈ Icc a b, ∀ j, ‖G δ [j] t‖ ≤ M) :
    ∃ K C₀ C : ℝ, 0 ≤ K ∧ 0 ≤ C₀ ∧ 0 ≤ C ∧ ∀ δ ∈ Icc 0 cap, ∀ t ∈ Icc a b,
      ‖lift (G δ [] t - G 0 [] t)‖ ≤
        C₀ * Real.exp (K * (t - a)) * ‖lift (G δ [] a - G 0 [] a)‖ + C * δ := by
  let I := Icc a b
  have h0 : (0 : ℝ) ∈ Icc 0 cap := ⟨le_rfl, hcap⟩
  have hM : 0 ≤ M := (norm_nonneg _).trans (hV 0 h0 a (left_mem_Icc.mpr hab))
  have hnil : ([] : List Letter).length < k := hk
  have hBreg : ContDiff ℝ 1 B :=
    (finiteAcousticBackground_regular_of_ambient J B F hF hB).1.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)
  obtain ⟨Bx, hBxc, hBx⟩ := exists_finiteAcousticBackground_flow_words J B F hF hB
  let P (δ t : ℝ) := (B t).prodMk (G δ [] t)
  let C (δ t : ℝ) := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ δ γ (P δ t)
  have hdom (δ : ℝ) (hδ : δ ∈ Icc 0 cap) (t : ℝ) (ht : t ∈ I) (x : X) :
      P δ t x ∈ finiteAcousticPointDomain mode ε α ℓ γ := hQd (hmem δ hδ t ht x)
  have hread (η δ : ℝ) (hδ : δ ∈ Icc 0 cap) (t : ℝ) (ht : t ∈ I) (x : X) :=
    finiteAcousticSectionCoefficientsOfPoint_apply mode hε α ℓ η γ (P δ t) (hdom δ hδ t ht) x
  -- The undamped coefficients extend smoothly from the common compact set.
  obtain ⟨U, _, hQU, F₀, hF₀, hFU⟩ := exists_smooth_eqOn_open_near_compact
    (isOpen_finiteAcousticPointDomain mode hε α ℓ γ) hQ hQd
    (contDiffOn_finiteAcousticPointCoefficients mode hε α ℓ 0 γ)
  let E := expandAcousticPointCoefficients Ω ∘ F₀
  have hE : ContDiff ℝ 1 E :=
    (contDiff_expandAcousticPointCoefficients Ω).comp (hF₀.of_le (by simp))
  let C₀ (δ t : ℝ) := finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ 0 γ (P δ t)
  have hEr (δ : ℝ) (hδ : δ ∈ Icc 0 cap) (t : ℝ) (ht : t ∈ I) (x : X) :
      E (P δ t x) = ((C₀ δ t).1 x, fun j ↦ finiteAcousticGeneratorFlux Ω (C₀ δ t).2.1 j x,
        (C₀ δ t).2.2.1 x, (C₀ δ t).2.2.2 x) := by
    change expandAcousticPointCoefficients Ω (F₀ (P δ t x)) = _
    rw [show F₀ (P δ t x) = finiteAcousticPointCoefficients mode ε α ℓ 0 γ (P δ t x) from
      hFU (hQU (hmem δ hδ t ht x))]
    rw [show finiteAcousticPointCoefficients mode ε α ℓ 0 γ (P δ t x) = _ from
      (hread 0 δ hδ t ht x).symm]
    exact expandAcousticPointCoefficients_readback Ω (C₀ δ t) x
  -- One Lipschitz constant on the common compact set.
  let S : Set (FiniteAcousticPoint × (Vec × (Letter → Vec))) := Q ×ˢ Metric.closedBall 0 M
  have hS : IsCompact S := hQ.prod (isCompact_closedBall _ _)
  have hloc : LocallyLipschitzOn S (point_residual E) := by
    intro q _
    obtain ⟨L, s, hs, hl⟩ :=
      (contDiff_point_residual hE).contDiffAt (x := q) |>.exists_lipschitzOnWith
    exact ⟨L, s, mem_nhdsWithin_of_mem_nhds hs, hl⟩
  obtain ⟨L, hL⟩ := hloc.exists_lipschitzOnWith_of_compact hS
  -- One bound for the derivative in the damping on the common compact set.
  obtain ⟨N₁, hN₁⟩ := hQ.bddAbove_image
    (((lowerPart_continuousOn mode hε α ℓ 1 γ).sub
      (lowerPart_continuousOn mode hε α ℓ 0 γ)).mono hQd).norm
  let N := max N₁ 0
  have hN : 0 ≤ N := le_max_right _ _
  have hNb (q : FiniteAcousticPoint) (hq : q ∈ Q) :
      ‖lowerPart mode ε α ℓ 1 γ q - lowerPart mode ε α ℓ 0 γ q‖ ≤ N :=
    (hN₁ (mem_image_of_mem _ hq)).trans (le_max_left _ _)
  have hu := hev 0 h0
  have huc : ContinuousOn (G 0 []) I := hu.2.2.1 [] (Nat.zero_le k)
  let pt (t : ℝ) := (deriv B t).prodMk (V 0 t)
  let px (j : Letter) (t : ℝ) := (Bx j t).prodMk (G 0 [j] t)
  have hflow (δ : ℝ) (hδ : δ ∈ Icc 0 cap) (t : ℝ) (ht : t ∈ I) (j : Letter) :
      HasDerivAt (fun s ↦ (G δ [] t).comp (flow J j s)) (G δ [j] t) 0 := by
    simpa only [finiteAcousticTangentialFlow_zero, ContinuousMap.comp_id] using
      (hev δ hδ).2.2.2.1 t ht [] hnil j 0
  have hpt (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt (P 0) (pt t) t :=
    section_pair_derivative (hBreg.differentiable one_ne_zero t).hasDerivAt
      ((hu.2.2.2.2 t (Ioo_subset_Icc_self ht)).1.hasDerivAt (Icc_mem_nhds ht.1 ht.2))
  have hpx (t : ℝ) (ht : t ∈ I) (j : Letter) :
      HasDerivAt (fun s ↦ (P 0 t).comp (flow J j s)) (px j t) 0 :=
    section_pair_derivative (hBx t j) (hflow 0 h0 t ht j)
  obtain ⟨A, A', T, T', M₀, N₀, hA, hT, hAc, hAd, hTd, hM₀, hN₀, hAb, hTb⟩ :=
    coefficient_operators hE (section_pair_continuousOn hBreg.continuous.continuousOn huc) hpt hpx
      (section_pair_continuousOn (hBreg.continuous_deriv le_rfl).continuousOn hu.2.1)
      (fun j ↦ section_pair_continuousOn (hBxc j).continuousOn (hu.2.2.1 [j] hk))
      (fun t ht x ↦ congrArg Prod.fst (hEr 0 h0 t ht x))
      (fun t ht j x ↦ congrArg (fun z : GeneratorCoefficients ↦ z.2.1 j) (hEr 0 h0 t ht x))
  obtain ⟨Λ, hΛ, hAup⟩ := continuousOn_norm_bounded hAc
  have hcoer (t : ℝ) (ht : t ∈ I) (z : H) : c * ‖z‖ ^ 2 ≤ inner ℝ z (A t z) := by
    rw [hA t ht]
    apply finiteAcousticSectionCoefficientsOfPoint_coercive mode hε α ℓ 0 γ (P 0 t) (hdom 0 h0 t ht)
    intro x y
    rw [← congrArg Prod.fst (hread 0 0 h0 t ht x)]
    exact ((hu.2.2.2.2 t ht).2 x).2.1 y
  have hsym (t : ℝ) (ht : t ∈ I) :
      (A t : H →ₗ[ℝ] H).IsSymmetric ∧ ∀ j, (T j t : H →ₗ[ℝ] H).IsSymmetric := by
    have hh := actual_section_symmetry mode hε α ℓ 0 γ Ω (P 0 t) (hdom 0 h0 t ht)
    exact ⟨(hA t ht).symm ▸ hh.1, fun j ↦ (hT t ht j).symm ▸ hh.2 j⟩
  let lf := ‖(shiftedAcousticArrayToL2 : C(X, Vec) →L[ℝ] H)‖
  let L₀ := 6 * (6 * (L : ℝ))
  let D := (M₀ + 5 * N₀ + 2 * L₀ + 1) / c
  refine ⟨D / 2, Real.sqrt (Λ / c),
    Real.sqrt ((b - a) / c) * Real.exp ((D / 2) * (b - a)) * (lf * N),
    by positivity, by positivity, by positivity, ?_⟩
  intro δ hδ t ht
  have hv := hev δ hδ
  -- The source: the damping part of the lower terms at the damped solution.
  let h (t : ℝ) : C(X, Vec) := act (C δ t).2.2.1 (G δ [] t) + (C δ t).2.2.2 -
    (act (C₀ δ t).2.2.1 (G δ [] t) + (C₀ δ t).2.2.2)
  have hlow (η s : ℝ) (hs : s ∈ I) (x : X) :
      Matrix.of ((finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ η γ (P δ s)).2.2.1 x) *ᵥ
          G δ [] s x +
        (finiteAcousticSectionCoefficientsOfPoint mode hε α ℓ η γ (P δ s)).2.2.2 x =
        lowerPart mode ε α ℓ η γ (P δ s x) := by
    have hr := hread η δ hδ s hs x
    have h₁ := congrArg (fun q : Coefficients ↦ q.2.2.1) hr
    have h₂ := congrArg (fun q : Coefficients ↦ q.2.2.2) hr
    dsimp only at h₁ h₂
    rw [h₁, h₂]
    rfl
  have hhx (s : ℝ) (hs : s ∈ I) (x : X) : h s x =
      δ • (lowerPart mode ε α ℓ 1 γ (P δ s x) - lowerPart mode ε α ℓ 0 γ (P δ s x)) := by
    rw [← lowerPart_damping mode δ (hdom δ hδ s hs x), ← hlow δ s hs x, ← hlow 0 s hs x]
    rfl
  have hhb (s : ℝ) (hs : s ∈ I) : ‖lift (0 - h s)‖ ≤ lf * N * δ := by
    rw [zero_sub, map_neg, norm_neg]
    refine (shiftedAcousticArrayToL2.le_opNorm (h s)).trans ?_
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply (ContinuousMap.norm_le _ (mul_nonneg hN hδ.1)).mpr
    intro x
    rw [hhx s hs x, norm_smul, Real.norm_of_nonneg hδ.1, mul_comm]
    exact mul_le_mul_of_nonneg_right (hNb _ (hmem δ hδ s hs x)) hδ.1
  let r (t : ℝ) := act (C 0 t).2.2.1 (G 0 [] t) + (C 0 t).2.2.2 + h t -
    (act (C 0 t).1 (V δ t) +
      ∑ j, act (finiteAcousticGeneratorFlux Ω (C 0 t).2.1 j) (G δ [j] t))
  have hrx (s : ℝ) (hs : s ∈ I) (x : X) :
      r s x = point_residual E (P 0 s x, V δ s x, fun j ↦ G δ [j] s x) -
        point_residual E (P δ s x, V δ s x, fun j ↦ G δ [j] s x) := by
    have hrv : point_residual E (P δ s x, V δ s x, fun j ↦ G δ [j] s x) = -h s x := by
      unfold point_residual
      rw [hEr δ hδ s hs x]
      have hh := ((hv.2.2.2.2 s hs).2 x).2.2
      rw [sum_physicalFlux_eq_generator Ω _ (fun i ↦ G δ [i] s x) x] at hh
      obtain ⟨hm, hfl, -, -⟩ := finiteAcousticPointCoefficients_damping mode δ (hdom δ hδ s hs x)
      have hr₀ := hread 0 δ hδ s hs x
      have hrδ := hread δ δ hδ s hs x
      have hmass : (C δ s).1 x = (C₀ δ s).1 x :=
        (congrArg Prod.fst hrδ).trans (hm.trans (congrArg Prod.fst hr₀).symm)
      have hflux (i : Letter) : finiteAcousticGeneratorFlux Ω (C δ s).2.1 i x =
          finiteAcousticGeneratorFlux Ω (C₀ δ s).2.1 i x := by
        have he : (fun j ↦ (C δ s).2.1 j x) = fun j ↦ (C₀ δ s).2.1 j x :=
          (congrArg (fun q : Coefficients ↦ q.2.1) hrδ).trans
            (hfl.trans (congrArg (fun q : Coefficients ↦ q.2.1) hr₀).symm)
        have hmap (K : Fin 4 → C(X, Fin 6 → Fin 6 → ℝ)) :
            finiteAcousticGeneratorFlux Ω K i x =
              finiteAcousticGeneratorFlux Ω (fun j ↦ K j x) i :=
          map_finiteAcousticGeneratorFlux (ContinuousMap.evalCLM ℝ x).toLinearMap Ω K i
        rw [hmap, hmap, he]
      change Matrix.of ((C δ s).1 x) *ᵥ V δ s x +
        ∑ i, Matrix.of (finiteAcousticGeneratorFlux Ω (C δ s).2.1 i x) *ᵥ G δ [i] s x =
          Matrix.of ((C δ s).2.2.1 x) *ᵥ G δ [] s x + (C δ s).2.2.2 x at hh
      simp only [hmass, hflux] at hh
      dsimp only
      rw [hh]
      change Matrix.of ((C₀ δ s).2.2.1 x) *ᵥ G δ [] s x + (C₀ δ s).2.2.2 x -
        (Matrix.of ((C δ s).2.2.1 x) *ᵥ G δ [] s x + (C δ s).2.2.2 x) =
          -(Matrix.of ((C δ s).2.2.1 x) *ᵥ G δ [] s x + (C δ s).2.2.2 x -
            (Matrix.of ((C₀ δ s).2.2.1 x) *ᵥ G δ [] s x + (C₀ δ s).2.2.2 x))
      abel
    rw [hrv, sub_neg_eq_add]
    unfold point_residual
    rw [hEr 0 h0 s hs x]
    dsimp only [C₀, C, P]
    rw [show ((B s).prodMk (G 0 [] s) x).2 = G 0 [] s x from rfl]
    simp only [r, C, P, sub_apply, add_apply, sum_apply, acousticContinuousMatrixAction,
      ContinuousMap.coe_mk]
    abel
  have hrb (s : ℝ) (hs : s ∈ I) : ‖lift (r s)‖ ≤ L₀ * ‖lift (G 0 [] s - G δ [] s)‖ := by
    apply norm_lift_le_of_pointwise L.coe_nonneg
    intro x
    have hd : (V δ s x, fun j ↦ G δ [j] s x) ∈
        Metric.closedBall (0 : Vec × (Letter → Vec)) M := by
      rw [mem_closedBall_zero_iff]
      exact max_le (((V δ s).norm_coe_le_norm x).trans (hV δ hδ s hs))
        ((pi_norm_le_iff_of_nonneg hM).mpr fun j ↦
          ((G δ [j] s).norm_coe_le_norm x).trans (hW δ hδ s hs j))
    have hl := hL.dist_le_mul (x := (P 0 s x, V δ s x, fun j ↦ G δ [j] s x))
      (y := (P δ s x, V δ s x, fun j ↦ G δ [j] s x))
      ⟨hmem 0 h0 s hs x, hd⟩ ⟨hmem δ hδ s hs x, hd⟩
    rw [dist_eq_norm, ← hrx s hs x, Prod.dist_eq, dist_self, max_eq_left dist_nonneg] at hl
    change ‖r s x‖ ≤ L * dist (B s x, G 0 [] s x) (B s x, G δ [] s x) at hl
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm] at hl
    exact hl
  have heq (s : ℝ) (hs : s ∈ I) :
      A s (lift (V 0 s - V δ s)) + (∑ j, T j s (lift (G 0 [j] s - G δ [j] s))) =
        lift (r s) + lift (0 - h s) := by
    simp only [hA s hs, hT s hs]
    apply actual_pointwise_equation_difference_with_source (C := C₀ 0 s) Ω
    intro x
    have hh := ((hu.2.2.2.2 s hs).2 x).2.2
    rw [sum_physicalFlux_eq_generator Ω _ (fun i ↦ G 0 [i] s x) x] at hh
    rw [zero_apply, add_zero]
    exact hh
  have hw : ContinuousOn (fun s ↦ lift (G 0 [] s - G δ [] s)) I :=
    shiftedAcousticArrayToL2.continuous.comp_continuousOn
      (huc.sub (hv.2.2.1 [] (Nat.zero_le k)))
  have hwd (s : ℝ) (hs : s ∈ Ioo a b) :
      HasDerivAt (fun s ↦ lift (G 0 [] s - G δ [] s)) (lift (V 0 s - V δ s)) s :=
    shiftedAcousticArrayToL2.hasFDerivAt.comp_hasDerivAt s
      (((hu.2.2.2.2 s (Ioo_subset_Icc_self hs)).1.hasDerivAt (Icc_mem_nhds hs.1 hs.2)).sub
        ((hv.2.2.2.2 s (Ioo_subset_Icc_self hs)).1.hasDerivAt (Icc_mem_nhds hs.1 hs.2)))
  have hwdx (s : ℝ) (hs : s ∈ I) (j : Letter) :
      HasShiftedAcousticTangentialDeriv J j (lift (G 0 [] s - G δ [] s))
        (lift (G 0 [j] s - G δ [j] s)) :=
    strong_flow_derivative ((hflow 0 h0 s hs j).sub (hflow δ hδ s hs j))
  have hmain := shifted_acoustic_norm_le_of_forcing hab hc hΛ hM₀ hN₀
    (by positivity : 0 ≤ L₀) (by have := hδ.1; positivity : 0 ≤ lf * N * δ) hw hAc hwd hAd hcoer hAup
    (fun s hs ↦ (hsym s (Ioo_subset_Icc_self hs)).1)
    (fun s hs ↦ (hsym s (Ioo_subset_Icc_self hs)).2)
    (fun s hs ↦ hTd s (Ioo_subset_Icc_self hs))
    (fun s hs ↦ hwdx s (Ioo_subset_Icc_self hs))
    (fun s hs ↦ heq s (Ioo_subset_Icc_self hs))
    (fun s hs ↦ hAb s (Ioo_subset_Icc_self hs))
    (fun s hs ↦ hTb s (Ioo_subset_Icc_self hs))
    (fun s hs ↦ hrb s (Ioo_subset_Icc_self hs))
    (fun s hs ↦ hhb s (Ioo_subset_Icc_self hs)) t ht
  have hsw (s : ℝ) : ‖lift (G δ [] s - G 0 [] s)‖ = ‖lift (G 0 [] s - G δ [] s)‖ := by
    rw [map_sub, map_sub, norm_sub_rev]
  rw [hsw t, hsw a]
  refine hmain.trans_eq ?_
  ring

end NLW
